import math,random,cmath
# Independent re-implementation of the Lean definitions (only the statement, not the proof).
def run(t,verts=None,flip=False):
    v=verts or [(s,s*s,s**3) for s in t]; n=len(v)-1
    d=lambda a,b: math.dist(a,b)
    def ang(p,q,r):
        a=[x-y for x,y in zip(p,q)]; b=[x-y for x,y in zip(r,q)]
        c=(a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]); return math.atan2(math.hypot(*c),sum(x*y for x,y in zip(a,b)))
    al=[0]*(n+1)
    for i in range(n-1,-1,-1): al[i]=al[i+1]+(ang(v[i],v[0],v[i+1]) if i>=1 else 0)
    be=[0]*(n+1)
    for i in range(1,n): be[i]=be[i-1]+ang(v[i-1],v[n],v[i])
    D=d(v[0],v[n]); P=[cmath.rect(d(v[0],v[i]),al[i]) if i else 0j for i in range(n+1)]
    Q=[D-cmath.rect(d(v[n],v[i]),be[i]) for i in range(n+1)]
    if flip: Q=[z.conjugate() for z in Q]
    scale=D
    ok=abs(P[0]-Q[0])<1e-9*scale and abs(P[n]-Q[n])<1e-9*scale
    for i in range(1,n): ok&=abs(abs(P[i]-P[i+1])-d(v[i],v[i+1]))<1e-7*scale
    for i in range(n-1): ok&=abs(abs(Q[i]-Q[i+1])-d(v[i],v[i+1]))<1e-7*scale
    T=[(P[0],P[i],P[i+1]) for i in range(1,n)]+[(Q[n],Q[i],Q[i+1]) for i in range(n-1)]
    # overlap area by polygon clipping, relative to the smaller triangle
    def area(p): return abs(sum((p[k].conjugate()*p[(k+1)%len(p)]).imag for k in range(len(p))))/2 if len(p)>2 else 0
    def clip(A,B):
        o=1 if ((B[1]-B[0]).conjugate()*(B[2]-B[0])).imag>0 else -1; poly=list(A)
        for k in range(3):
            a,b=B[k],B[(k+1)%3]; f=lambda z:o*((b-a).conjugate()*(z-a)).imag; out=[]
            for m in range(len(poly)):
                p,q=poly[m],poly[(m+1)%len(poly)]; fp,fq=f(p),f(q)
                if fp>=0: out.append(p)
                if fp*fq<0: out.append(p+(q-p)*fp/(fp-fq))
            poly=out
            if not poly: break
        return poly
    worst=0
    for i in range(len(T)):
        for j in range(i):
            m=min(area(T[i]),area(T[j]))
            if m>1e-9*scale**2: worst=max(worst,area(clip(T[i],T[j]))/m)
    return ok,worst,max(al[1],be[n-1])*180/math.pi
if __name__ == '__main__':
    random.seed(7); bad=0; used=0; mx=0; wo=0; N=1500
    for k in range(N):
        n=random.randint(3,14); m=random.choice([0,1,2])
        t=sorted([random.uniform(-3,3) for _ in range(n+1)] if m==0 else [random.gauss(0,1)*10**random.uniform(-1,1.2) for _ in range(n+1)] if m==1 else [-0.52]+[-.52+random.expovariate(1)*random.choice([.3,3,30]) for _ in range(n)])
        if min(b-a for a,b in zip(t,t[1:]))<1e-3: continue
        used+=1; ok,w,a=run(t); mx=max(mx,a); wo=max(wo,w); bad+= (not ok) or w>1e-6
    print('true curve:',used,'random cases, failures',bad,'max fan angle',round(mx,2),'max relative overlap',wo)

    print('control 1, known overlapping affine image:',run(None,[(0,0,0),(6,5,1),(3,2,0),(5,4,0)]))
    r=[run(sorted(random.uniform(-3,3) for _ in range(8)),flip=True)[1]>1e-3 for _ in range(200)]
    print('control 2, upper fan on the wrong side: overlap detected',sum(r),'of 200')
