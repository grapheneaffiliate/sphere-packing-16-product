"""Bind the product coefficient tables to their packed Lean expressions."""
from pathlib import Path
from hashlib import sha256
import json,sys
P=Path(__file__).resolve().parent
PROFILES=[(0,11),(1,10),(3,9),(5,8),(6,7),(8,6),(9,5),(11,4),(12,0)]
SHAPES=[(i,j,k,16-i-j-k) for i in range(16,-1,-1) for j in range(16-i,-1,-1) for k in range(16-i-j,-1,-1)]
def basename(a,b):return ('nopre' if (a,b)==(6,7) else 'candidate')+str(a)+'x'+str(b)+'.json'
def module(a,b):return 'TableP'+str(a)+'T'+str(b)
def req(x):
    if not x:raise ValueError("Invalid table binding")
def block(data,defv):
    return '(fun k => match k with\n'+''.join('      | '+str(i)+' => '+str(z)+'\n' for i,z in sorted(data.items()))+'      | _ => '+defv+')'
def encode(pairs):
    return '['+',\n          '.join('('+str(c)+','+str(k)+')' for c,k in pairs)+']'
def create(a,b,data):
    rows=json.loads(data)
    req(type(rows)==list)
    full=[];tw={};wt={};binary={};ternary={};keys=set()
    for row in rows:
        req(type(row)==list and len(row)==2)
        key,c=row
        req(type(c)==int)
        if type(key)==str:
            req(key[:2] in ('tw','wt') and key[2:] in {str(i) for i in range(17)})
            (tw if key[:2]=='tw' else wt)[int(key[2:])]=c
        else:
            req(type(key)==list and len(key) in (2,4) and all(type(i)==int for i in key[1:]) and c>=0)
            if len(key)==2:
                req(key[0]=='full' and 0<=key[1]<969)
                _,i,j,k=SHAPES[key[1]]
                full.append((c,4624-i-17*j-289*k))
            else:
                flag,s,i,j=key
                req(flag in ('binary','ternary') and 0<=i<=s<=16 and 0<=j<=16-s)
                (binary if flag=='binary' else ternary).setdefault(s,[]).append((c,272-i-17*j))
            key=tuple(key)
        req(key not in keys)
        keys.add(key)
    m=module(a,b)
    q='q'+m
    code="""import ScanProduct

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 40000000
noncomputable section
open Finset
open scoped Classical
namespace PhaseSix
"""
    code+='\ndef '+q+' : ProductPrice :=\n  ⟨'+str(2**a)+', '+str(3**b)+',\n    '
    code+=',\n    '.join([block(tw,'0'),block(wt,'0'),encode(full),block({i:encode(z) for i,z in binary.items()},'[]'),block({i:encode(z) for i,z in ternary.items()},'[]')])+'⟩\n'
    code+='\ntheorem '+q+'_weights : checkWeight '+q+'=true := by decide +kernel\n'
    for i in range(17):
        code+='\ntheorem '+q+'_block'+str(i)+' : checkBlock '+q+' '+str(i)+'=true := by decide +kernel\n'
    code+='\ntheorem '+q+'_all : negativeOn '+q+' := by\n  apply all_negative\n  intro i hi\n  interval_cases i\n'
    for i in range(17):code+='  · exact '+q+'_block'+str(i)+'\n'
    code+='\ntheorem exclude'+m+' : forbidden '+str(2**a)+' '+str(3**b)+' :=\n  rule_out '+q+' (weight_ok _ '+q+'_weights) '+q+'_all (by decide +kernel) (by decide +kernel)\n'
    return code+'\n'+''.join('#print axioms PhaseSix.'+s.split()[1]+'\n' for s in code.splitlines() if s.startswith('theorem '))
def main():
    for a,b in PROFILES:
        src=P/'tables'/basename(a,b)
        s=create(a,b,src.read_bytes())
        dest=P/'lean'/(module(a,b)+'.lean')
        if len(sys.argv)==2 and sys.argv[1]=='generate':
            req(not dest.exists())
            dest.write_text(s)
        req(s==dest.read_text())
        req(s.count('#print axioms ')==20)
        alt=json.loads(src.read_bytes())
        alt[0][-1]+=1
        req(create(a,b,json.dumps(alt))!=s)
        print('PASS checked table',a,b,sha256(s.encode()).hexdigest(),flush=True)
    print('REJECT nine table perturbations')
if __name__=='__main__':main()
