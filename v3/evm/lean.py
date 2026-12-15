"""Build the PR #90 reference and a local resolved-claim wrapper that reverts on rejection.
The wrapper preserves the generated verification body and changes both boundary checks.
"""
from pathlib import Path
import json,subprocess,shutil,os
ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'result/evm'
ORIG=ROOT/'upstream/evm'
def frame(s):
    s=s[s.index('        assembly {'):]
    s=s.replace('if iszero(eq(sig.length, 6772)) { mstore(0, 0) return(0, 32) }','''if iszero(eq(calldatasize(), 6876)) { revert(0,0) }
            calldatacopy(0,64,40)
            if iszero(eq(keccak256(0,40),calldataload(0))) { revert(0,0) }
            let P := shl(96,shr(96,calldataload(64)))
            let root := shl(96,shr(96,calldataload(84)))
            let m0 := calldataload(32)
            let m1 := 0''')
    s=s.replace('sig.offset','104').replace('mstore(0, 0) return(0, 32)','revert(0, 0)')
    s=s.replace('return(0, 32)','if iszero(mload(0)) { revert(0,0) }\n            stop()')
    assert 'return(' not in s and 'sig.' not in s
    return '''// SPDX-License-Identifier: MIT OR Apache-2.0
// Experimental claim boundary. Verification body from ethereum/lean-sphincs PR #90.
pragma solidity 0.8.39;
contract LeanFrame {
    fallback() external {
'''+s
def build():
    t=ROOT/'work/forge'
    t.mkdir(exist_ok=True,parents=True)
    (t/'src').mkdir(exist_ok=True)
    OUT.mkdir(exist_ok=True,parents=True)
    shutil.copy(ORIG/'foundry.toml',t/'foundry.toml')
    s=ORIG/'src/LeanSphincs.sol'
    shutil.copy(s,t/'src/LeanSphincs.sol')
    (t/'src/LeanFrame.sol').write_text(frame(s.read_text()))
    subprocess.run(['forge','build','--offline'],cwd=t,check=True)
    for name,d in [('LeanSphincs','reference'),('LeanFrame','p0')]:
        if name=='LeanFrame':
            # At 1,000,000 runs solc inlines the fallback to 27,989 bytes.
            # Use 100,000 runs to stay within EIP-170 for this wrapper only.
            subprocess.run(['forge','build','--offline','--optimizer-runs','100000'],cwd=t,check=True)
        j=json.load(open(t/f'out/{name}.sol/{name}.json'))
        code=j['deployedBytecode']['object'].removeprefix('0x')
        (OUT/(d+'.hex')).write_text(code+'\n')
        assert len(code)//2<=24576
        print(name,len(code)//2,'bytes')
if __name__=='__main__':build()
