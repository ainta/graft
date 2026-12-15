module
public import Graft.Walk
@[expose] public section

/-!
# Integer transfer algorithm for one graph

The algorithms compute upper bounds. All divisions at the boundaries
of layers and at the initial owner choice round upward. Intermediate
outside-visit sums have no rounding at all. The state with count zero
is empty after one layer. Count nine represents any count above eight.
-/
namespace Graft.Lane

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => total f j + f j

def positiveSum (j : ℕ) (f : ℕ → ℕ) := total (fun i => f (i+1)) j

def movesSum (j : ℕ) (f : ℕ → ℕ → ℕ) :=
  positiveSum j fun i => total (f i) (j-i+1)

def up (a b : ℕ) := (a+(b-1))/b

structure Input where
  L : ℕ
  u : ℕ
  r : ℕ
  words : ℕ
  one : ℕ → ℕ → ℕ
  pair : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  root : ℕ → ℕ → ℕ → ℕ → ℕ

namespace Input

def t (P : Input) := 2^P.L
def o (P : Input) := 2^P.u
def den (P : Input) (k j : ℕ) := (P.t * P.words)^j * P.words^k

def row1 (P : Input) (j : ℕ) (f : ℕ → ℕ) :=
  positiveSum j fun i => P.one j i * f i

def diagonal (P : Input) (j : ℕ) (f : ℕ → ℕ) :=
  movesSum j fun a b => P.pair 2 0 j a b * f a

def split (P : Input) (d j : ℕ) (g : ℕ → ℕ → ℕ) :=
  movesSum j fun a b => if 0 < b then P.root d j a b * g a b else 0

def common (P : Input) (j k : ℕ) (f : ℕ → ℕ) :=
  positiveSum j fun a => positiveSum k fun b => P.one j a * P.one k b * f (a+b)

def separate (P : Input) (d j k : ℕ) (g : ℕ → ℕ → ℕ) :=
  movesSum j fun a b => movesSum k fun c e =>
    P.pair 1 d j a b * P.pair 1 d k c e * g (a+e) (b+c)

def byDepth (P : Input) (a : ℕ) (f : ℕ → ℕ) :=
  a + total (fun d => 2^(P.L-1-d) * f d) P.L

def row2 (P : Input) (j k : ℕ) (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ) :=
  if k = 0 then P.byDepth (P.diagonal j f) (fun d => P.split d j g)
  else P.byDepth (P.common j k f) (fun d => P.separate d j k g)

def cell (a b : ℕ) := 10*a+b
def sig (a b : ℕ) := 1 <<< (width * cell a b)
def packedRow (P : Input) (j k : ℕ) :=
  P.row2 j k (fun i => sig i 0) sig

def fast (P : Input) (j k : ℕ) (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ) :=
  let r := P.packedRow j k
  movesSum (j+k) fun a b => get r (cell a b) * (if b = 0 then f a else g a b)

def force (i : ℕ) (f : ℕ → ℕ) : ℕ := Nat.casesOn i (f 0) (fun k => f (k+1))

def upper (P : Input) (s x : ℕ) := up (v (walkV P.t x s) 0) (P.t^s)
def firstNext (P : Input) (s x j : ℕ) :=
  if j = 0 then 0 else if j ≤ 8 then
    up (P.row1 j (v (walkV P.t x (s-j)))) (P.den 1 j * P.t^(s-j))
  else P.upper s x

def first (P : Input) (s : ℕ) : ℕ → ℕ
  | 0 => writeV (fun _ => unitN)
  | d+1 => writeV (P.firstNext s (P.first s d))

def firstNum (P : Input) (s : ℕ) :=
  up (v (walkV P.o (P.first s P.r) s) 0) (P.o^s)

def small (P : Input) (s x y j k : ℕ) :=
  force j fun j => force k fun k => force (s-(j+k)) fun n =>
  up (P.fast j k (v (walkV P.t x n)) (m (walkM P.t y n)))
    (P.t * P.den 2 (j+k) * P.t^n)

def diagNext (P : Input) (s x y j : ℕ) :=
  if j = 0 then 0 else if j ≤ 8 then P.small s x y j 0 else P.upper s x

def mix (a b : ℕ) := up (min (4*(a+b)) (min (a+16*b) (b+16*a))) 8

def crossNext (P : Input) (s x y j k : ℕ) :=
  if j = 0 then 0 else if k = 0 then 0 else if j+k ≤ 8 then P.small s x y j k
  else mix (P.diagNext s x y j) (P.diagNext s x y k)

def next (P : Input) (s : ℕ) (z : ℕ × ℕ) :=
  (writeV (P.diagNext s z.1 z.2),writeM (P.crossNext s z.1 z.2))

def joint (P : Input) (s : ℕ) : ℕ → ℕ × ℕ
  | 0 => (writeV (fun _ => unitN),writeM (fun _ _ => unitN))
  | d+1 => P.next s (P.joint s d)

def jointNum (P : Input) (s : ℕ) :=
  let z := P.joint s P.r
  up ((P.o-1) * m (walkM P.o z.2 s) 0 0 + v (walkV P.o z.1 s) 0) (P.o^(s+1))

end Input
end Graft.Lane

