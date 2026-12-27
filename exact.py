"""Independent exact replay of the nine product inequalities.

No Lean encodings, imported character matrices, floating point, optimizer,
or source generator. Python 3.10 or later, standard library only.
"""
from collections import defaultdict
from functools import cache
import json
from pathlib import Path

P = Path(__file__).resolve().parent / "tables"
T = [(a,b,c,16-a-b-c) for a in range(16,-1,-1)
     for b in range(16-a,-1,-1) for c in range(16-a-b,-1,-1)]
Z = (0,0,0,0)
profiles = [(1,177147),(2,59049),(8,19683),(32,6561),(64,2187),
            (256,729),(512,243),(2048,81),(4096,1)]

def check(ok,why):
    if not ok:
        raise ValueError(why)

def ray(d,h):
    # Coefficients of 1,z when z^2=z-1. Sum over the actual residues of size h.
    tot = [0,0]
    for k in range(6):
        if min(k,6-k)==h:
            a,b=1,0
            for _ in range(k*d):
                a,b=-b,a+b
            tot[0]+=a
            tot[1]+=b
    check(tot[1]==0,"nonreal character sum")
    return tot[0]

M = [[ray(d,h) for h in range(4)] for d in range(4)]

def admissible(q,m):
    a,b,c,d=q
    if q==(16,0,0,0):
        return True
    return (b+4*c+9*d>=24 and b+d not in {1,2}
            and b+c not in range(1,6) and (b+c==0 or b+c>8 or 2**(a+d)>=m))

def tag(q):
    return q[1]+17*q[2]+289*q[3]

def polynomials():
    # Key is the exponent tuple in base 17. Coefficients are unbounded signed integers.
    cache = {Z:{0:1}}
    for n in range(1,17):
        nxt={}
        for a in range(n+1):
            for b in range(n-a+1):
                for c in range(n-a-b+1):
                    q=(a,b,c,n-a-b-c)
                    i=next(i for i,x in enumerate(q) if x)
                    v=list(q)
                    v[i]-=1
                    z=defaultdict(int)
                    for at,x in cache[tuple(v)].items():
                        if x:
                            z[at]+=x
                            z[at+1]+=x*M[i][1]
                            z[at+17]+=x*M[i][2]
                            z[at+289]+=x*M[i][3]
                    nxt[q]=z
        cache=nxt
    check(len(cache)==len(T)==969,"shape count")
    for shape,p in cache.items():
        check(sum(p.values())==(6**16 if shape==T[0] else 0),"character orthogonality")
        check(p[0]==1,"missing constant")
    return {q:dict(p) for q,p in cache.items() if admissible(q,1)}

@cache
def hamming(q,eq,ne):
    cells=[1]
    for c in [q-1]*eq+[-1]*ne:
        cells=[x+c*y for x,y in zip(cells+[0],[0]+cells)]
    return cells

def decode(data):
    rows=json.loads(data)
    check(type(rows)==list and rows,"table")
    used=set()
    tw=[0]*17
    wt=[0]*17
    full={}
    bit=[[] for _ in range(17)]
    tri=[[] for _ in range(17)]
    for r in rows:
        check(type(r)==list and len(r)==2,"row")
        key,weight=r
        check(type(weight)==int,"coefficient")
        if type(key)==str:
            check(key in {p+str(i) for p in ("tw","wt") for i in range(17)},"balance")
            (tw if key.startswith("tw") else wt)[int(key[2:])]=weight
        else:
            check(weight>=0 and type(key)==list and len(key) in {2,4}
                  and all(type(i)==int for i in key[1:]) and type(key[0])==str,"sign or key")
            if len(key)==2:
                check(key[0]=="full" and key[1] in range(969),"full")
                full[tag(T[key[1]])]=weight
            else:
                name,s,i,j=key
                check(name in {"binary","ternary"} and 0<=i<=s<=16 and 0<=j<=16-s,"slice")
                (bit if name=="binary" else tri)[s].append((i,j,weight))
            key=tuple(key)
        check(key not in used,"duplicate")
        used.add(key)
    return tw,wt,full,bit,tri

def grade(raw,p,m,n):
    tw,wt,full,bit,tri=decode(raw)
    summary=[]
    for a,b,c,d in T:
        shape=(a,b,c,d)
        if not admissible(shape,m):
            continue
        col=p[shape]
        value=sum(c0*col.get(t,0) for t,c0 in full.items())
        v,w=b+d,b+c
        value+=tw[w]*(1 if v else 1-m)+wt[v]*(1 if w else 1-n)
        for i,j,price in bit[w]:
            value+=price*hamming(2,c,b)[i]*hamming(2,a,d)[j]
        for i,j,price in tri[v]:
            value+=price*hamming(3,d,b)[i]*hamming(3,a,c)[j]
        check(value<0,"nonnegative price at "+str(shape))
        summary.append(value)
    check(summary,"empty test")
    return len(summary),max(summary)

def mutation(tryit):
    try:
        tryit()
    except ValueError:
        return
    raise RuntimeError("broken table accepted")

def main():
    p=polynomials()
    for m,n in profiles:
        a=next(i for i in range(17) if 2**i==m)
        b=next(i for i in range(17) if 3**i==n)
        path=P/(("nopre" if (m,n)==(64,2187) else "candidate")+str(a)+"x"+str(b)+".json")
        raw=path.read_bytes()
        s,maximum=grade(raw,p,m,n)
        print("PASS",m,n,"shapes",s,"largest price",maximum,flush=True)
        rows=json.loads(raw)
        mutation(lambda: grade(json.dumps(rows+[rows[0]]),p,m,n))
        mutation(lambda: grade(json.dumps([[k,0] for k,_ in rows]),p,m,n))
        wrong=[r for r in rows if r[0]!=["full",0]]+[[["full",0],10**150]]
        mutation(lambda: grade(json.dumps(wrong),p,m,n))
        mutation(lambda: grade(json.dumps([[["binary",0,0,0],-1]]),p,m,n))
    covered=lambda x,y:any(m<=x and n<=y for m,n in profiles)
    for a in range(17):
        for b in range(17):
            check(2**a*3**b<=104976 or covered(2**a,3**b),"uncovered powers")
    check(not covered(16,6561) and 16*6561==104976,"obstructed equality case")
    check(not covered(16,6562) and not covered(17,6176),"scope")
    print("PASS all 289 exponent pairs. REJECT 36 changed tables")
if __name__=="__main__":
    main()
