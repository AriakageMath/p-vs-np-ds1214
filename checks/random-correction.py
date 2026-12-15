"""Exercise the monic error-locator linear system on small corrupted words."""
from random import Random

def solve(rows,p):
    m=len(rows[0])-1
    piv=[]
    for c in range(m):
        i=len(piv)
        k=next((k for k in range(i,len(rows)) if rows[k][c]),None)
        if k is None: continue
        rows[i],rows[k]=rows[k],rows[i]
        inv=pow(rows[i][c],-1,p)
        rows[i]=[x*inv%p for x in rows[i]]
        for j,row in enumerate(rows):
            if j!=i:
                z=row[c]
                rows[j]=[(x-z*y)%p for x,y in zip(row,rows[i])]
        piv.append(c)
    assert all(any(row[:-1]) or not row[-1] for row in rows)
    ans=[0]*m
    for i,c in enumerate(piv): ans[c]=rows[i][-1]
    return ans

def evaluate(f,t,p):
    v=0
    for c in reversed(f): v=(v*t+c)%p
    return v

rng=Random(55)
p=101
cases=0
for n in range(1,14):
    q=2*n+3
    e=(q-n-1)//2
    for _ in range(40):
        f=[rng.randrange(p) for i in range(n+1)]
        bad=set(rng.sample(range(1,q+1),rng.randrange(e+1)))
        rows=[]
        for t in range(1,q+1):
            y=(evaluate(f,t,p)+(rng.randrange(1,p) if t in bad else 0))%p
            rows.append([pow(t,i,p) for i in range(n+e+1)]
                      +[(-y*pow(t,i,p))%p for i in range(e)]
                      +[y*pow(t,e,p)%p])
        sol=solve(rows,p)
        Q=sol[:n+e+1]
        D=sol[n+e+1:]+[1]
        g=[0]*(n+1)
        for j in range(n,-1,-1):
            g[j]=Q[j+e]
            for i,d in enumerate(D): Q[j+i]=(Q[j+i]-g[j]*d)%p
        assert all(x==0 for x in Q) and g==f
        cases+=1
print(f'{cases} corrupted words decoded correctly')
