"""Construct the 104976-word equality witness from integer generators, without determinants."""
import itertools as it
from collections import Counter
from functools import reduce
from operator import xor
def ok(t):
    if not t:raise ArithmeticError("frame or code failed")
def fromframe():
    P=[14,9,5,13,3,11,7,15,1,6,10,2,12,4,8,0]
    W=[[1]]
    for _ in range(4):
        d=len(W)
        def block(i,j):
            if i<d:return W[i][j%d]
            if j<d:return -W[j][i-d]
            return W[j-d][i-d]
        W=[[block(i,j) for j in range(2*d)] for i in range(2*d)]
    B=[[k-4*(i==j) for j,k in enumerate(row)] for i,row in enumerate(W)]
    ok(all(sum(x*y for x,y in zip(a,b))==24*(i==j) for i,a in enumerate(B) for j,b in enumerate(B)))
    gen=list(zip(*B))
    for k in sorted(set(P)-{0,1,2,4,8}):
        a=[k]+[t for t in (1,2,4,8) if t&k]
        if len(a)%2:a.append(0)
        ok(reduce(xor,a)==0)
        c=[sum(x for y,x in zip(P,r) if y in a) for r in B]
        ok(all(v%2==0 for v in c))
        gen.append([v//2 for v in c])
    ok(all(sum(r)%4==0 for r in B))
    gen.append([sum(r)//4 for r in B])
    return gen
def reduced(g,q):
    piv={}
    def sub(a,c,b):return [(v-c*w)%q for v,w in zip(a,b)]
    for t in g:
        s=[v%q for v in t]
        for i in sorted(piv):
            s=sub(s,s[i],piv[i])
        if any(s):
            i=next(k for k,n in enumerate(s) if n)
            s=[n*pow(s[i],-1,q)%q for n in s]
            for j in piv:piv[j]=sub(piv[j],piv[j][i],s)
            piv[i]=s
    return [piv[i] for i in sorted(piv)]
def combo(G,p):
    v=[(0,)*16]
    for r in G:
        v=[tuple((x+m*y)%p for x,y in zip(a,r)) for a in v for m in range(p)]
    ok(len(set(v))==p**len(G))
    return sorted(v)
def check(C,D):
    ok(len(C)==4 and len(D)==8)
    cuts=Counter()
    for u,v in it.product(combo(C,2),combo(D,3)):
        x=[(3*a+4*b)%6 for a,b in zip(u,v)]
        s=sum(min(i,6-i)**2 for i in x)
        ok(s%12==0 and (s==0 or s>=24))
        cuts[s]+=1
    ok(cuts[0]==1 and sum(cuts.values())==104976)
    return cuts
if __name__=='__main__':
    G=fromframe()
    C,D=[reduced(G,q) for q in (2,3)]
    print('binary',C)
    print('ternary',D)
    ans=check(C,D)
    print('wrapped',sorted(ans.items()))
    for Z in (C,D):
        Z[0][-1]+=1
        try:check(C,D)
        except ArithmeticError:pass
        else:raise ArithmeticError('mutation accepted')
        Z[0][-1]-=1
    for r,p in [(C,2),(D,3)]:
        print('P',p,Counter(sum(x!=0 for x in a) for a in combo(r,p)))
    print('PASS equality frame projected and explicitly enumerated. REJECT two altered generators.')
