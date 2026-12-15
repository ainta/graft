// Independent check of the public key and every upper authentication path.
// Run from roots. Only public deterministic fixtures are read or produced.
// The leanSPHINCS branch follows the reference at ../upstream/current.
package main

import (
	"bytes"
	"crypto/sha3"
	"encoding/binary"
	"encoding/json"
	"fmt"
	x "golang.org/x/crypto/sha3"
	"hash"
	"os"
	"runtime"
	"strconv"
	"sync"
)

type label [21]byte
type params struct {
	A, H, Z, Base, Long, U, R int
	C                         []int
}
type cert struct {
	Params params
	Speeds struct{ Bytes, Labels int }
}
type entry struct {
	ID          int
	Certificate cert
}
type spec struct {
	params
	id, width, offset, length, height int
	pre                               [32]byte
	surrogate                         []byte
}

var seed [32]byte
var be = binary.BigEndian

func require(ok bool, what string) {
	if !ok {
		panic(what)
	}
}
func load(file string) []byte {
	d, e := os.ReadFile(file)
	if e != nil {
		panic(e)
	}
	return d
}
func (p spec) ls() bool { return p.id < 2 }

// For GRAFT the role's index is at offset 22. For the leanSPHINCS
// top layer the tree number is zero and bytes 30..33 identify the leaf.
func (p spec) address(prefix []byte, role, i, layer, digit, step int) []byte {
	if p.ls() {
		h := make([]byte, 42)
		copy(h, prefix)
		h[20] = 2
		h[29] = byte(role)
		if role == 2 {
			be.PutUint32(h[34:], uint32(layer))
			be.PutUint32(h[38:], uint32(i))
		} else {
			be.PutUint32(h[30:], uint32(i))
			h[37] = byte(digit)
			h[41] = byte(step)
		}
		return h
	}
	h := make([]byte, 32)
	h[0] = 0x85
	h[1] = byte(p.id)
	copy(h[2:21], prefix)
	h[21] = byte(role)
	be.PutUint32(h[22:], uint32(i))
	h[26] = byte(layer)
	h[27] = byte(digit)
	h[31] = byte(step)
	return h
}
func digest(msg []byte) []byte { h := x.NewLegacyKeccak256(); h.Write(msg); return h.Sum(nil) }
func (p *spec) prepare() {
	if p.ls() {
		tag := make([]byte, 42)
		copy(tag, "leanSPHINCS")
		tag[19] = byte(p.A)
		tag[29] = 9
		copy(p.pre[:20], sha3.SumSHAKE256(append(tag, seed[:]...), 52))
		if p.A != 20 {
			p.surrogate = sha3.SumSHAKE256(append(p.address(p.pre[:20], 8, 0, 0, 0, 0), seed[:]...), 20*(20-p.A))
		}
		return
	}
	copy(p.pre[:19], digest(append(p.address(nil, 1, 0, 0, 0, 0), seed[:]...)))
}
func (p spec) prefix() []byte {
	if p.ls() {
		return p.pre[:20]
	}
	return p.pre[:19]
}
func (p spec) truncate(d []byte) (v label) {
	copy(v[:p.width], d)
	v[20] &= 192
	return v
}

func (p spec) leaf(h hash.Hash, i int) label {
	prefix := p.prefix()
	expansion, walk, end := 20, 21, 22
	if p.ls() {
		expansion, walk, end = 5, 0, 1
	}
	raw := sha3.SumSHAKE256(append(p.address(prefix, expansion, i, 0, 0, 0), seed[:]...), p.width*p.Z)
	ctr := p.address(prefix, walk, i, 0, 0, 0)
	dpos := 27
	if p.ls() {
		dpos = 37
	}
	var buf [32]byte
	for k := 0; k < p.Z; k++ {
		cell := raw[k*p.width : (k+1)*p.width]
		if !p.ls() {
			cell[20] &= 192
		}
		ctr[dpos] = byte(k)
		n := p.Base - 1
		if k >= p.Z-p.Long {
			n++
		}
		for t := 0; t < n; t++ {
			ctr[len(ctr)-1] = byte(t)
			h.Reset()
			h.Write(ctr)
			h.Write(cell)
			copy(cell, h.Sum(buf[:0]))
			if !p.ls() {
				cell[20] &= 192
			}
		}
	}
	h.Reset()
	h.Write(p.address(prefix, end, i, 0, 0, 0))
	h.Write(raw)
	return p.truncate(h.Sum(buf[:0]))
}
func (p spec) parent(h hash.Hash, i, k int, l, r label) label {
	role := 24
	if p.ls() {
		role = 2
	}
	head := p.address(p.prefix(), role, i, k, 0, 0)
	if !p.ls() {
		head[26] = 0
		head[27] = byte(k)
	}
	h.Reset()
	h.Write(head)
	h.Write(l[:p.width])
	h.Write(r[:p.width])
	return p.truncate(h.Sum(nil))
}
func (p spec) pathIndex(record []byte) int {
	pk, m, sig := record[:40], record[40:80], record[80:]
	if p.ls() {
		h := x.NewLegacyKeccak256()
		h.Write(sig[:20])
		h.Write(pk)
		h.Write([]byte("\x00\x12leanSPHINCS:160-v1"))
		h.Write(m)
		d := h.Sum(nil)
		return int(be.Uint32(d[22:26])&0x1ffffff) >> 5
	}
	h := x.NewLegacyKeccak256()
	h.Write(p.address(pk[:19], 3, 0, 0, 0, 0))
	h.Write(pk[19:])
	h.Write(m)
	h.Write(sig[:28])
	return (int(be.Uint32(h.Sum(nil)[28:])) & ((1 << p.H) - 1)) >> (p.H - p.A)
}
func (p spec) readPath(record []byte, k int) (v label) {
	sig := record[80:]
	if p.ls() {
		copy(v[:20], sig[len(sig)-20*(20-k):])
		return v
	}
	start := 32*8 + 162*(p.offset+k)
	for j := 0; j < 162; j++ {
		pos := start + j
		v[j/8] |= (sig[pos/8] >> (7 - pos%8) & 1) << (7 - j%8)
	}
	return v
}
func parallel(n int, fn func(hash.Hash, int)) {
	var group sync.WaitGroup
	workers := min(n, runtime.GOMAXPROCS(0))
	for w := 0; w < workers; w++ {
		group.Go(func() {
			h := x.NewLegacyKeccak256()
			for j := w * n / workers; j < (w+1)*n/workers; j++ {
				fn(h, j)
			}
		})
	}
	group.Wait()
}
func (p spec) verify() {
	p.prepare()
	raw := load(fmt.Sprintf("../result/test-a/p%d.raw", p.id))
	size := p.length + 80
	require(len(raw) == 80*size, "record length")
	rows := make([][]byte, 80)
	idx := make([]int, 80)
	for i := range rows {
		rows[i] = raw[i*size : (i+1)*size]
		idx[i] = p.pathIndex(rows[i])
		require(idx[i] < (1<<p.A) && bytes.Equal(p.prefix(), rows[i][:len(p.prefix())]), "selector or prefix")
	}
	row := make([]label, 1<<p.A)
	parallel(len(row), func(h hash.Hash, i int) { row[i] = p.leaf(h, i) })
	for k := 0; k < p.height; k++ {
		if k >= p.A {
			row = append(row, p.truncate(p.surrogate[(k-p.A)*20:]))
		}
		for i, r := range rows {
			require(row[(idx[i]>>k)^1] == p.readPath(r, k), "authentication path")
		}
		next := make([]label, len(row)/2)
		parallel(len(next), func(h hash.Hash, i int) { next[i] = p.parent(h, i, k+1, row[2*i], row[2*i+1]) })
		row = next
	}
	require(len(row) == 1, "tree height")
	for _, r := range rows {
		require(bytes.Equal(row[0][:p.width], r[len(p.prefix()):40]), "root")
	}
	fmt.Printf("%2d  %x  %9d leaves  80 paths checked\n", p.id, raw[:40], 1<<p.A)
}
func main() {
	for i := range seed {
		seed[i] = byte(i)
	}
	profiles := map[int]spec{
		1: {id: 1, width: 20, length: 6772, height: 20, params: params{A: 10, Z: 40, Base: 16}},
		0: {id: 0, width: 20, length: 6772, height: 20, params: params{A: 20, Z: 40, Base: 16}},
	}
	for _, stem := range []string{"parameters", "wallet"} {
		var file struct{ Profiles []entry }
		e := json.Unmarshal(load("../result/"+stem+".json"), &file)
		if e != nil {
			panic(e)
		}
		for _, q := range file.Profiles {
			c := q.Certificate
			profiles[q.ID] = spec{id: q.ID, params: c.Params, height: c.Params.A, width: 21, length: c.Speeds.Bytes, offset: c.Speeds.Labels - c.Params.A}
		}
	}
	order := []int{1, 77, 71, 72, 0, 68, 61, 62, 63, 64, 65, 67}
	if len(os.Args) > 1 {
		order = nil
		for _, a := range os.Args[1:] {
			i, e := strconv.Atoi(a)
			if e != nil {
				panic(e)
			}
			order = append(order, i)
		}
	}
	for _, i := range order {
		p, ok := profiles[i]
		require(ok, "unknown profile")
		p.verify()
	}
}
