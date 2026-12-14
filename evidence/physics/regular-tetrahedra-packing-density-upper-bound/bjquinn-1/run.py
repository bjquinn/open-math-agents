"""Rational certificate for empty volume in regular tetrahedron packings."""
import json
from functools import lru_cache
from fractions import Fraction as Q
from math import factorial, isqrt


def require(condition):
    if not condition:
        raise ArithmeticError("Certificate inequality failed")


A, B = Q("0.1959132"), Q("0.1959133")
P, U = Q("3.1415926535897"), Q("3.1415926535899")


def angles():
    def atan(x, n):
        return sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(n))

    def cos(x, n):
        return sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(n))

    # Alternating enclosures in Machin's formula and in cos.
    u, v = Q(1, 5), Q(1, 239)
    require(P < 16*atan(u, 12)-4*atan(v, 13))
    require(U > 16*atan(u, 13)-4*atan(v, 12))
    require(cos(2*U*A, 10) > Q(1, 3) > cos(2*P*B, 11))
    require(Q(578, 1000)**2 > Q(1, 3))
    require((6*U*Q(75, 1000))**2 < 2)


def three():
    # a cap and a centered wedge are extremal among the two neighbors.
    limit=(Q(1,2)+A)*2*(PI-1)
    require(2*A<Q(1,2) and Q(1,2)-2*B>Q('.108173'))
    def vol(a,b):
        return evaluate(-a,b,C,True)+200
    require(C%100==0)
    require(vol(0,C//10)+vol(0,4*C//10)<limit)
    # Two distant lines or caps, with at least 1/sqrt(3) total offset.
    require(577**2*3<1000**2)
    require(vol(0,C)+vol(577*C//1000,C)<limit)
    # d<=.1 and D>=4d imply y-a <= 1.5q.
    require(8/(9+6*Q(1,4)+9*Q(1,16))>Q('.85')**2)
    require(Q(8,9)+Q(5,6)**2<(Q(3,2)*Q('.85'))**2)
    # The retained segment is at most half a disk plus a narrow strip.
    require(Q(3,8)+Q(3,2)*Q('.1')/(Q('3.14')*Q('2.8'))<Q('.4'))
    require(Q('2.8')**2<8 and Q('3.14')<P)
    require(Q(3,2)*Q('.4')<Q(3,4)-Q('.1')**2/4)
    # For d>=.1 both line distances enter the bound.
    count=0
    stack=[([C//10,C//10,0],[C,C,C])]
    while stack:
        L,U=stack.pop()
        l,m,p=L
        h,k,r=U
        m=max(m,l)
        h=min(h,k)
        r=min(r,h)
        if l>h or m>k or p>r:
            continue
        count+=1
        b=min(h,divup(r+isqrt(8*(h*h-p*p))+1,3))
        # floor of the necessary sum of offsets
        w=isqrt((8*l*l*m*m)//(9*m*m+6*l*m+9*l*l))
        q=max(0,w-r)
        if vol(p,b)+vol(q,k)<limit:
            continue
        j=max(range(3),key=lambda i:U[i]-L[i])
        mid=(L[j]+U[j])//2
        require(U[j]-L[j]>=2 and count<=1000000)
        first=U.copy()
        second=L.copy()
        first[j]=mid
        second[j]=mid
        stack.extend([(L,first),(second,U)])
    print("Three-piece boxes and sharp deficit in millionths",count,int(10**6*(Q(1,2)-2*B)))


C=10**8
S=10**12
PI=3141592653590


def angle_table():
    tab=[]
    # Integer-scaled arctangent table for unit arguments in steps of 1/1024.
    for k in range(1025):
        z=Q(k,1024)
        base=0
        if z>Q(1,2):
            z=(z-1)/(1+z)
            base=Q(PI,4*S)
        a=sum((-1)**j*z**(2*j+1)/(2*j+1) for j in range(24))
        require(abs(z)**49*S<1)
        tab.append(int((a+base)*S))
    return tab

TAB=angle_table()
require(S < 5*1024**5)
S2=S*S
AT3=3*S2
PI2=PI//2
def atan_scaled(t):
    k=1024*t//S
    r=(1024*t-k*S)*S//(1024*S+k*t)
    return TAB[k]+r-r*r*r//AT3


@lru_cache(maxsize=65536)
def parts(n,m):
    # Reuse the square root in the angle and segment calculations.
    n2=n*n
    if n2>=m:
        v=PI if n<0 else 0
        return v,v
    if n==0:
        return PI2,PI2
    k=m-n2
    root=isqrt(k*S2)
    if k<=n2:
        a=atan_scaled(root//abs(n))
    else:
        a=PI2-atan_scaled(abs(n)*S2//root)
    if n<0:
        a=PI-a
    return a,a-n*root//m


def evaluate(x,y,r,solid):
    # Return 2*pi*S times either sphere fraction or unnormalized solid.
    if x<=-r or y<=-r:
        return 0
    if x>=r or y>=r:
        u=min(x,y,r)
        if not solid:
            return PI*(r+u)//r
        return PI*(2*r**3+3*u*r*r-u**3)//(2*C**3)
    H=r*r-x*x
    K=r*r-y*y
    a,b=parts(-x-3*y,8*H)
    c,d=parts(-y-3*x,8*K)
    g=parts(-r*r-3*x*y,9*H*K)[0]
    surf=PI-g+(x*a+y*c)//r
    if not solid:
        return surf
    return (2*r**3*surf+x*H*b+y*K*d)//(2*C**3)


def derivative(x0,x1,y0,y1,r,solid):
    # Range for the partial in x, with the 2*pi multiplier included.
    if x0>=r or x1<=-r:
        return 0,0
    if x0 < -r:x0=-r
    if x1 > r:x1=r
    left=x0*x0
    right=x1*x1
    if left>right:left,right=right,left
    H0=r*r-right
    H1=r*r-(0 if x0<=0<=x1 else left)
    lo=-x1-3*y1
    hi=-x0-3*y0
    a,b=parts(hi,8*(H0 if hi>=0 else H1))
    c,d=parts(lo,8*(H0 if lo<0 else H1))
    if solid:
        return ((b-100)*3*H0//(2*C*C) if b>100 else 0),(d+100)*3*H1//(2*C*C)+1
    return ((a-100)*C//r if H0 and a>100 else 0),(c+100)*C//r+1


W = 10**7


# Invert the two-radius separation bound at outer radius one.
def sharpen(a,q):
    s=a+q
    if 3*s*s>=C*C:
        return C
    d=divup(C*(3*s*s+isqrt(72*s*s*(C*C-s*s))+1),8*C*C-9*s*s)
    return min(C,divup(a+isqrt(8*(d*d-a*a))+1,3))


def region(h, g, low, high, atoms, bnd, delta, cap=False, ax=0, ay=0, T=C, deep=0, restrict=True, cut=None):
    # Line distance in [g,h], nearest distance in [low,high].
    H=h*C//1000
    G=g*C//1000
    mn=low*C//1000
    mx=high*C//1000
    require(0<=mn<mx<=H<=C and 0<=G<H)
    require(C%10000==0 and 1<=len(atoms)<=24)
    terms=[(abs(r)*C//10000,p,r<0) for r,p in atoms]
    require(all(0<r and (r<=C or not solid and r<=2*C) and p>0 for r,p,solid in terms))
    require(sum(p for r,p,solid in terms)<=64*W)
    count=0
    stack=[(-mx,0,2*C,2*C) if cap else (-mx,0,-mx,H)]
    if deep:
        require(not cap and 0<deep<1000)
        stack=[(-mx,-mn,deep*C//1000,C)]
    while stack:
        x0,x1,y0,y1=stack.pop()
        if cut is not None:
            y1=min(y1,sharpen(-x0,cut*C//1000))
        y0=max(y0,x0)
        x1=min(x1,y1)
        if x0>x1 or y0>y1:
            continue
        near_min=8*x1*x1+max(0,-x1-3*y1)**2
        near_max=8*x0*x0+max(0,-x0-3*y0)**2
        if near_min>8*mx*mx or near_max<8*mn*mn:
            continue
        if restrict and not cap and not deep:
            # The edge foot has squared norm x^2+(x+3y)^2/8.
            u=x0+3*y0
            v=x1+3*y1
            if 8*x1*x1+max(0,u,-v)**2>8*H*H:
                continue
            if 8*x0*x0+max(u*u,v*v)<8*G*G:
                continue
        x=(x0+x1)//2
        y=(y0+y1)//2
        val=evaluate(x,y,T,True)+40000
        z=max(mn,isqrt(near_min//8))
        for r,p,solid in terms:
            val-=p*evaluate(x,y,r,solid)//W
            if solid and delta:
                val-=p*2*(PI-1)*delta*min(z,r)**3//(W*10**6*C**3)
        z=ax*x+ay*y
        val-=(2*PI*z-2*abs(z))//(1000*W*C)
        count+=1
        for i,j,k,m,mid,L in ((x0,x1,y0,y1,x,ax),(y0,y1,x0,x1,y,ay)):
            if i==j:
                continue
            a,b=derivative(i,j,k,m,T,True)
            for r,p,solid in terms:
                c,d=derivative(i,j,k,m,r,solid)
                a-=p*d//W+1
                b-=p*c//W
            a-=2*(PI+1)*L//(1000*W)+1
            b-=2*(PI-1)*L//(1000*W)
            val+=max(a*(i-mid),b*(j-mid),0)//C+1
        if val*W<=2*(PI*bnd-abs(bnd)):
            continue
        if max(x1-x0,y1-y0)<4:
            print("Unresolved",h,g,low,high,bnd,x/C,y/C,val/(2*PI),flush=True)
            require(False)
        if x1-x0>=y1-y0:
            stack.extend([(x0,x,y0,y1),(x,x1,y0,y1)])
        else:
            stack.extend([(x0,x1,y0,y),(x0,x1,y,y1)])
    return count



CAPS = [([(10000, 14370412)], [-2137061, -757143, -626257, -162779]), ([(10000, 14596720)], [-815714, -2246297, -640720, -162800]), ([(10000, 13939166), (-3750, 2773752)], [-694717, -694716, -1918651, -146965]), ([(10000, 7511817), (-7500, 8374116), (-6000, 610811), (-5750, 56592)], [-204792, -204792, -182063, -529608])]


def bonus_value(z,r,rate=23000):
    # Units of 1/(4*10^6*C^3). Positive only for nonzero z.
    best=0
    for m in (1,2,3,4):
        t=min(r//m,z*1042//1000)
        e=max(t-z,0)
        best=max(best,m*t*(4*rate*t*t-3000000*e*e))
    return best


late_eval=lru_cache(maxsize=49152)(evaluate)
late_deriv=lru_cache(maxsize=65536)(derivative)


def reference_value(d,w):
    # C times G_{w/C}(d/C), rounded down.
    if d>=w:
        return isqrt(d*d//3)
    return isqrt(8*d*d*w*w//(9*w*w+6*w*d+9*d*d))


def joint_region(h, g, low, high, atoms, bnd, delta, cap=False, price=0, earn=0, slots=(), main=False,late=False, lines=(), line_slot=-1, refs=(),case=0,who=-1,rad=1000):
    ev=late_eval if late else evaluate
    df=late_deriv if late else derivative
    T=C*870//1000 if late else C
    cx,cy=1733,1733
    if refs:
        require(not late and not lines)
    if lines:
        require(late and not cap and not slots and not price and not earn)
        require(0<h<=540 and line_slot in (0,1))
        require(all(0<r<=10000 and p>0 for r,p in lines))
    if lines:
        refs=[(line_slot,r,p) for r,p in lines]
    restrict=True
    # Line distance in [g,h], nearest distance in [low,high].
    H=h*C//1000
    G=g*C//1000
    mn=low*C//1000
    mx=high*C//1000
    require(0<=mn<mx<=H<=C and 0<=G<H)
    require(C%10000==0 and 1<=len(atoms)+len(slots)<=24)
    terms=[(abs(r)*C//10000,p,r<0) for r,p in atoms]
    require(all(0<r<=C and p>0 for r,p,solid in terms))
    require(sum(p for r,p,solid in terms)<=64*W)
    # Section 4.5 has no direction tests. Use its actual total weight
    # and an upward rounded charge of 200 angular units per term.
    pad=40000
    if late:
        require(not slots and not main and not cap)
        pad=200+(200*sum(p for r,p,solid in terms)+W-1)//W
    count=0
    stack=[(-mx,0,C,C) if cap else (-mx,0,-mx,H)]
    if case:
        require(not cap and not late and who in (0,1,2))
        if who==0 and case==1:
            mn=max(mn,(rad//100)*C//1000)
        if who==0 and case==2:
            H=min(H,((rad*520+999)//1000)*C//1000)
        if who==1 and case==3:
            stack=[(-mx,0,-mx,min(H,11*C//1000))]
        if who==1 and case==4:
            G=max(G,(rad//10)*C//1000)
    mixed=[]
    for grid,p in slots:
        require(p>0 and len(grid)>=2 and all(0<r<=10000 for r in grid))
        require(all(a<b for a,b in zip(grid,grid[1:])))
        if main:
            terms.extend((r*C//10000,p,False) for r in grid)
            mixed.extend((a,b,-p,a*b*C//10000) for a,b in zip(grid,grid[1:]))
        else:
            mixed.append((grid[0],grid[-1],p,grid[0]*grid[-1]*C//10000))
    require(len(mixed)+len(terms)<=100)
    require(sum(p for r,p,m in terms)+sum(abs(p) for r,s,p,t in mixed)<=96*W)
    while stack:
        x0,x1,y0,y1=stack.pop()
        y0=max(y0,x0)
        x1=min(x1,y1)
        if x0>x1 or y0>y1:
            continue
        near_min=8*x1*x1+max(0,-x1-3*y1)**2
        near_max=8*x0*x0+max(0,-x0-3*y0)**2
        if near_min>8*mx*mx or near_max<8*mn*mn:
            continue
        if restrict and not cap:
            # The edge foot has squared norm x^2+(x+3y)^2/8.
            u=x0+3*y0
            v=x1+3*y1
            if 8*x1*x1+max(0,u,-v)**2>8*H*H:
                continue
            if 8*x0*x0+max(u*u,v*v)<8*G*G:
                continue
        x=(x0+x1)//2
        y=(y0+y1)//2
        val=ev(x,y,T,True)+pad
        z=max(mn,isqrt(near_min//8))
        for r,p,solid in terms:
            val-=p*ev(x,y,r,solid)//W
            if solid and delta:
                if late or delta==23000:
                    require((late and delta==23000 and r<=815*C//1000) or (not late and delta==23000 and r<=C))
                    val-=p*2*(PI-1)*bonus_value(z,r,delta)//(4*W*10**6*C**3)
                elif delta==108170:
                    rr=min(r,z*1276//1000)
                    lower=4*delta*rr**3-10**6*max(0,rr-z)**2*(2*rr+z)
                    lower=max(lower,4*delta*min(z,r)**3)
                    val-=p*2*(PI-1)*lower//(4*W*10**6*C**3)
                else:
                    val-=p*2*(PI-1)*delta*min(z,r)**3//(W*10**6*C**3)
        for r,s,p,t in mixed:
            val-=p*ev(x*s,min(y*r,y*s),t,False)//W
        active=price if cx*x+1000*y>0 else 0
        ax=cx*active+cy*earn
        ay=1000*active
        charge=0
        off=0
        if refs:
            if cap:
                lower=upper=first=C
            else:
                l=x0+3*y0
                h1=x1+3*y1
                lower=max(G,isqrt(x1*x1+max(l,-h1,0)**2//8))
                upper=min(H,isqrt(x0*x0+max(l*l,h1*h1)//8)+1)
                first=isqrt(x1*x1+max(0,l)**2//8)
            for side,rad,coef in refs:
                w=rad*(C//10000)
                if side==0:
                    # The first component uses the positive part of an
                    # affine lower bound. Interpolate along the distance axis.
                    f=1000*coef
                    v0=reference_value(first,w)
                    if cap:
                        if v0+x>0:
                            ax+=f
                            off+=f*v0
                        continue
                    z=max(x+3*y,0)
                    den=isqrt(8*(8*x*x+z*z))+1
                    end=min(upper,w) if first<w else upper
                    if end>first:
                        slope=f*(reference_value(end,w)-v0)//(end-first)
                        slope=min(slope,isqrt(8*f*f//9))
                        if upper>w:slope=min(slope,isqrt(f*f//3))
                    else:slope=0
                    U=f-((-slope*(8*x+z))//den)
                    V=slope*3*z//den
                    require(U>=0 and V>=0)
                    H0=f*v0-slope*first+min(0,y0)
                    if U*x+V*y+H0>0:
                        ax+=U
                        ay+=V
                        off+=H0
                else:
                    ax+=1000*coef
                    if lower<w:
                        charge-=coef*max(0,reference_value(min(upper,w),w)+1-isqrt(lower*lower//3))
        z=ax*x+ay*y+1000*charge+off
        val-=(2*PI*z-2*abs(z))//(1000*W*C)
        count+=1
        for i,j,k,m,mid,L,horiz in ((x0,x1,y0,y1,x,ax,True),(y0,y1,x0,x1,y,ay,False)):
            if i==j:
                continue
            a,b=df(i,j,k,m,T,True)
            for r,p,solid in terms:
                c,d=df(i,j,k,m,r,solid)
                a-=p*d//W+1
                b-=p*c//W
            for r,s,p,t in mixed:
                if horiz:
                    c,d=df(i*s,j*s,min(k*r,k*s),min(m*r,m*s),t,False)
                    c*=s
                    d*=s
                else:
                    c,d=df(min(i*r,i*s),min(j*r,j*s),k*s,m*s,t,False)
                    c*=s if j<=0 else r
                    d*=r if i>=0 else s
                if p<0:
                    c,d=d,c
                a-=p*d//W+1
                b-=p*c//W
            a-=2*(PI+1)*L//(1000*W)+1
            b-=2*(PI-1)*L//(1000*W)
            val+=max(a*(i-mid),b*(j-mid),0)//C+1
        if val*W<=2*(PI*bnd-abs(bnd)):
            continue
        if max(x1-x0,y1-y0)<4:
            print("Unresolved",h,g,low,high,bnd,x/C,y/C,val/(2*PI),flush=True)
            require(False)
        if x1-x0>=y1-y0:
            stack.extend([(x0,x,y0,y1),(x,x1,y0,y1)])
        else:
            stack.extend([(x0,x1,y0,y),(x0,x1,y,y1)])
    return count




def ranks(e):
    if e==2600:
        return [100,153,244]
    require(e==23000)
    # Two axial balls, formula (A4), with nominal radius .5.
    require(2*Q('.10817')*Q('.5')**3-Q(3,4)*Q('.073')**2>Q(e,10**6))
    require(306**3*804000>=10**9*e and 423**3*304000>=10**9*e)
    return [306,423,427]


def verify(e,j,k,box,data,case=0):
    g,h,u,v,l,w=box
    require(j in (0,1,2) and (k==-1 or k in (0,1,2) and k!=j))
    if data[0]=="circle":
        require(case==0 and len(data)==2 and len(data[1])==4)
        require(j==2 and k==1 and h<1000 and 29<=w<=80)
        rad=max(950,(v*1000+419)//420,(w*1000+79)//80)
        factor=Q(rad,1000)
        require(factor*Q('.52')<=Q((rad*520+999)//1000,1000))
        require(factor*Q('.01')>=Q(rad//100,1000))
        require(factor*Q('.10')>=Q(rad//10,1000))
        require(Q(g,1000)>=factor*Q('.81') and Q(v,1000)<=factor*Q('.42'))
        require(Q(w,1000)<=factor*Q('.08') and factor*Q('.01')<=Q('.011'))
        require(factor*Q('.81')<=1)
        checks=[verify(e,j,k,box,node,t)for t,node in enumerate(data[1],1)]
        return sum(x for x,y in checks),min(y for x,y in checks)
    atoms,slots,pen,bounds,orders=data
    require(len(pen)==len(bounds)==3 and all(0<=p<=W for p in pen))
    require(all((r>0 or -r<=10000) and r!=0 for r,p in atoms))
    if k<0:require(pen[2]==0)
    count=0
    pairs=[(i,j) for i in range(3) if i!=j]
    if k>=0:
        pairs.append((k,3-j-k))
    for i,(t,bnd) in enumerate(zip(ranks(e),bounds)):
        cap=h
        if j==2 and i==k:
            cap=min(cap,(3466*w+999)//1000)
        price=sum(p for p,(a,b) in zip(pen,pairs) if a==i)
        earn=sum(p for p,(a,b) in zip(pen,pairs) if b==i)
        refs=[]
        for idx,rad,coef in orders:
            require(0<=idx<len(pairs) and 0<rad<=10000 and coef>0)
            pair=pairs[idx]
            if i in pair:
                refs.append((pair.index(i),rad,coef))
        hi=min(t,cap,v,w if i<2 else 1000)
        lo=u if i==2 else l if i==1 else 0
        for iscap in ([False,True] if cap==1000 else [False]):
            count+=joint_region(cap,g if i==j else 0,lo,hi,atoms,bnd,108170 if i==2 else 0,
                          iscap,price,earn,slots,i==j,refs=refs,case=case,who=i,rad=max(950,(v*1000+419)//420,(w*1000+79)//80))
    K=1-sum(Q(p,W)*(1 if r>0 else Q(-r,10000)**3) for r,p in atoms)-sum(Q(p,W) for grid,p in slots)
    val=(1-(B if K>=0 else A))*K-Q(sum(bounds),W)
    require(val>Q(e,10**6))
    return count,val

def proof(e,trees):
    three()
    require(A<B<Q('.195914') and abs(PI-S*P)<1 and abs(PI-S*U)<1)
    require(C==10**8 and W==10**7 and Q('1.733')**2>3)
    ranks0=ranks(e)
    require(e>20000 and ranks0[0]<ranks0[1]<ranks0[2]<1000)
    count=tests=angular=0
    best=Q(1)
    def visit(q,j,k,box):
        nonlocal count,tests,angular,best
        g,h,u,v,l,w=box
        if q is None:
            require(l>=v or l>=h or u>=h)
            return
        require(l<v and l<h and u<h)
        if isinstance(q[0],int):
            axis,mid,c,d=q
            require(0<=axis<=3)
            if axis==3:
                require(k<0 and mid==0)
                a,b=[i for i in range(3) if i!=j]
                visit(c,j,a,box)
                visit(d,j,b,box)
            else:
                a=2*axis
                require(box[a]<mid<box[a+1])
                left=box[:];right=box[:]
                left[a+1]=mid
                right[a]=mid
                visit(c,j,k,left)
                visit(d,j,k,right)
            return
        n,r=verify(e,j,k,box,q)
        best=min(best,r)
        count+=n;tests+=1
        angular+=int(bool(q[1]))
    require(len(trees)==3)
    for j,q in enumerate(trees):
        visit(q,j,-1,[0,1000,0,ranks0[2],0,ranks0[1]])
        print('Through slot, tests, directional, boxes',j+1,tests,angular,count,flush=True)
    print('Minimum certified in billionths',int(best*10**9))
    print('Four-piece lower millionths',e)

def start(e,d):
    require(e==2600 and d==23000)
    return [0,436,0,244,0,540]


def threshold(j,v):
    ds=[0,Q('.804'),Q('.304'),Q('.10817'),Q(23000,10**6),0]
    n=5-j
    x=Q(v,1000)
    r=x/(1-2*ds[j]/n)
    require(0<x<r<1)
    L=(1-r)/2
    m=L//x
    b=L-m*x
    require(m>=0 and 0<=b<x and r+2*(m*x+b)==1)
    both=min(ds[5-a]+ds[j+a] for a in range(n+1))
    value=ds[j]*r**3-n*(r-x)**2*(2*r+x)/4+both*(m*x**3+b**3)
    if j==4 and x<=Q('.5'):
        value=max(value,ds[j]/4-Q('.75')*(Q('.5')-x)**2)
    return value

def check_circle():
    R,a,d,u,y,q,D,z=map(Q,('.52','.01','.10','.08','.01','.42','.81','.1144'))
    require(z==Q('.22')*R and R<D<=1)
    # Broad neighbors are on the positive branch of their line formulas.
    require(3*a*a<R*R and 3*q*q<D*D)
    require(Q(8,9)*(R*R-a*a)>q*q and d<q)
    require(Q(8,9)*(D*D-q*q)>R*R)
    # Horizontal projection of the first broad normal.
    t=a/R
    require(Q('.999')**2<1-t*t)
    require(2*(1-Q('.9998'))<=Q('.02')**2 and Q('.9998')**2<1-t*t)
    require(-(Q(1,3)+Q('.02'))/Q('.999')>-Q('.36'))
    # A ball inside the narrow wedge. Its center lies at radius <= R-r.
    r=Q('.153')
    require(R-r-d>0 and (R-r-d)**2>=3*r*r)
    require(1-(2*r-a)**2/(2*(R-r)**2)+Q('.02')<Q('.70'))
    # Distance to either end of the line segment. Bound the tilt.
    l=Q('.510')-Q('.00001')
    require(l*l<R*R-d*d)
    require(Q('1.77')**2>2/(1-Q('.36')) and Q('.714')**2<1-Q('.70')**2)
    tilt=d/l*Q('1.77')+(a/l+(1+d/l)*Q('.02'))/Q('.714')
    require(tilt<Q('.41') and 1-Q('.41')**2>Q('.91')**2)
    # Arc estimates. All cos lower bounds use the series through -x^10/10!.
    def coslo(x):
        require(0<=x<=2)
        return sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(6))
    rho=Q('.507')
    require(rho*rho<R*R-z*z)
    require(y>=0)
    require(coslo(Q('1.23'))>Q(1,3))
    require(coslo(Q('3.09')/2)>(a+z*t)/(Q('.999')*rho))
    # For the other cap the largest threshold occurs at an endpoint.
    c=q/D
    w=coslo(Q('1.17')/2)*rho
    require(w>q and 0<q-z*c and w*w*(1-c*c)>(q-z*c)**2)
    # Half-arc from each plane of the narrow wedge.
    require(Q('.28')-Q('.28')**3/6>(u+z*Q('.41'))/(Q('.91')*rho))
    require(Q('1.155')**2>Q(4,3))
    require(u-y+Q('1.155')*z*Q('.41')<u+z*Q('.41'))
    require(coslo(Q('1.10'))>1-(Q(4,3)*Q('.91')**2-Q('.09')**2)/2)
    total=sum(map(Q,['1.23','3.09','1.17','1.10','-.28']))
    require(total>Q(44,7))
    print('Circle lower length in radians',total,'full circle less than 44/7')
    print('Upper tilt in millionths',-(-tilt*10**6//1))


def verify5(b,data,gain,e):
    l,h,u,v,g,H=b
    atoms,pen,bounds,refs=data
    require(all(0<r<=10000 and p>0 for r,p in refs))
    require(len(bounds)==4 and 0<=pen<=W)
    r=min(h,v,start(e,gain)[3],ranks(e)[1])
    boxes=0
    for i,(cap,low,high) in enumerate([(min(H,(3466*r+999)//1000),0,r),(H,0,r),(540,u,min(v,h)),(540,l,h)]):
        boxes+=joint_region(cap,g if i==1 else 0,low,min(high,cap),atoms,bounds[i],
            gain if i==3 else 0,False,pen if i==0 else 0,pen if i==1 else 0,refs=[(i,r,p) for r,p in refs] if i<2 else [])
    K=1-sum(Q(p,W)*(1 if r>0 else Q(-r,10000)**3) for r,p in atoms)
    val=(1-(B if K>=0 else A))*K-Q(sum(bounds),W)
    require(val>Q(e,10**6))
    return boxes,val

def five(e,gain,tree):
    require(e==2600 and gain==23000)
    root=start(e,gain)
    require(len(CAPS)==4 and all(len(bds)==4 for _,bds in CAPS))
    H=Q(540,1000)
    require(H**3*gain>e)
    top=Q(1)
    boxes=tests=0
    for j,(atoms,bounds) in enumerate(CAPS):
        for i,(t,bd) in enumerate(zip(ranks(e)+[root[1]],bounds)):
            for cap in ([True] if i==j else [False,True]):
                boxes+=joint_region(1000,0,0,divup(1000*t,540),atoms,bd,gain if i==3 else 0,cap)
        K=1-sum(Q(p,W)*(1 if r>0 else Q(-r,10000)**3) for r,p in atoms)
        val=H**3*((1-(B if K>=0 else A))*K-Q(sum(bounds),W))
        require(val>Q(e,10**6))
        top=min(top,val)
        tests+=1
    def visit(b,q):
        nonlocal top,boxes,tests
        l,h,u,v,g,H=b
        if q is None:
            require(u>=h)
            return
        require(u<h)
        if len(q)==4 and isinstance(q[0],int):
            axis,mid,left,right=q
            require(axis in (0,1,2))
            i=2*axis
            require(b[i]<mid<b[i+1])
            a=b[:];c=b[:]
            a[i+1]=mid
            c[i]=mid
            visit(a,left)
            visit(c,right)
            return
        n,v=verify5(b,q,gain,e)
        tests+=1
        boxes+=n
        top=min(top,v)
    visit(root,tree)
    print('Five-piece tests, boxes and minimum billionths',tests,boxes,int(10**9*top))
    print('Five-piece lower millionths',e)


FOUR = [(0, 500, ([(5250, 6566362), (3500, 41884), (3250, 75146), (-3750, 1341340), (-3500, 1257065)], [], [0, 0, 0], [783228, 781356, 768048], [(1, 5500, 51516)]), (0, 750, (1, 213, (0, 625, ([(6000, 6500481), (5750, 2128712), (-2000, 6373714)], [], [0, 0, 0], [202840, 312474, 312474], []), ([(7250, 6878298), (6250, 37654), (6000, 3096060)], [], [0, 0, 0], [-266700, 13423, 13423], [])), (2, 211, (0, 625, ([(6250, 5667912), (6000, 1493856), (-5500, 3682151)], [], [0, 0, 0], [605653, 472067, 479433], [(0, 4000, 265455), (0, 5500, 291979)]), ([(7250, 6357811), (6000, 2794985)], [], [0, 0, 0], [134330, 180927, 134958], [(0, 6500, 455309)])), (0, 625, ([(6250, 7298907), (4750, 258965)], [], [0, 0, 0], [746175, 491819, 493028], [(0, 5500, 467438), (1, 5500, 414000)]), ([(7500, 5133991), (6750, 327251), (6000, 3516105), (6875, 190300)], [], [0, 0, 0], [130763, 152703, 153522], [(1, 5500, 160422)])))), (0, 875, (1, 213, (1, 106, (0, 812, ([(7250, 7933403), (7875, 3116064)], [], [0, 0, 0], [-725342, -175097, -175097], []), ([(8500, 3124830), (7750, 8699172)], [], [0, 0, 0], [-1023558, -337003, -337003], [])), (2, 106, (0, 812, ([(7250, 7564212), (7875, 2938134)], [], [0, 0, 0], [-468778, -77703, -88849], [(0, 7500, 245482)]), ([(8500, 2861387), (7750, 8297691)], [], [0, 0, 0], [-711535, -219485, -231494], [(0, 8000, 276362)])), ([(8250, 1229804), (7250, 7436283), (8300, 209856), (8350, 108240), (8700, 1746088)], [], [0, 0, 0], [-511041, -153126, -153126], []))), (2, 211, (1, 320, (2, 105, (0, 812, ([(7250, 7244264), (7875, 2596838)], [], [0, 0, 0], [-155641, 54395, -2558], [(0, 7500, 498318)]), ([(8500, 2155718), (8250, 291887), (7750, 7827380), (8300, 78187)], [], [0, 0, 0], [-329518, -60358, -124702], [(0, 8000, 563650)])), ([(8500, 160664), (8250, 2045885), (7250, 6826897), (8300, 256804), (8350, 267819), (8450, 414974), (8550, 23507)], [], [0, 0, 0], [-174588, -2156, -50977], [(0, 7500, 281158)])), ([(8500, 7028), (8250, 1903368), (7250, 5878684), (8150, 24818), (8200, 139345), (8300, 243778), (8350, 248694), (8450, 391008), (8700, 466771)], [], [0, 0, 0], [180430, 143289, 5869], [(0, 7500, 833107)])), ([(8250, 3146974), (7250, 6643567)], [], [0, 0, 0], [-67512, 2593, 1923], [(0, 7500, 145634), (1, 7500, 90406)]))), (1, 213, (1, 106, (0, 937, ([(9000, 50652), (8750, 107592), (8250, 8545814), (8625, 52670), (8875, 87473), (9125, 2038544), (8300, 25804), (8550, 798015), (8650, 123321), (8700, 146195), (8800, 165108), (8850, 164635), (8900, 229997), (8950, 59074)], [], [0, 0, 0], [-1337892, -489676, -489676], []), ([(10000, 377400), (9750, 322973), (9500, 501574), (9250, 291544), (9685, 455501), (9375, 229601), (8850, 11218955)], [], [0, 0, 0], [-1683102, -639941, -639941], [])), (2, 106, (0, 937, ([(9000, 80282), (8750, 60818), (8500, 98009), (8250, 7958566), (9125, 1540304), (8300, 116192), (8350, 143123), (8400, 80333), (8450, 119598), (8550, 154632), (8600, 191574), (8650, 51322), (8700, 92436), (8800, 92602), (8850, 998143), (8900, 33400)], [], [0, 0, 0], [-970021, -352023, -364620], [(0, 8500, 302469)]), ([(10000, 638733), (9750, 221727), (9500, 324410), (9685, 68641), (9375, 914226), (8850, 10931879)], [], [0, 0, 0], [-1544593, -602041, -576079], [(0, 9000, 136440)])), (0, 937, ([(8500, 58384), (8250, 8084237), (8300, 224732), (8350, 179163), (8400, 47098), (8450, 75125), (8550, 83244), (8600, 56431), (8650, 94878), (8800, 517471), (8850, 2312262)], [], [0, 0, 0], [-944211, -340110, -340110], [(0, 8500, 32834), (1, 8500, 32834)]), ([(10000, 440877), (9750, 629886), (9500, 279551), (9250, 131251), (9375, 725509), (8850, 10173608)], [], [0, 0, 0], [-1183600, -480566, -480566], [(0, 9000, 241749), (1, 9000, 241749)])))), (2, 211, (1, 320, (2, 105, (0, 937, ([(8750, 60818), (8500, 53635), (8250, 7184245), (8625, 15174), (8300, 221082), (8350, 188838), (8400, 59195), (8450, 87225), (8550, 86513), (8600, 56494), (8650, 58276), (8700, 92436), (8800, 92602), (8850, 2410641), (8950, 195730)], [], [0, 0, 0], [-519511, -167038, -237438], [(0, 8500, 617673)]), (1, 266, (2, 52, (3, 0, (0, 968, ([(9125, 1986302), (8850, 9912732)], [], [0, 0, 0], [-993248, -362824, -401541], [(0, 9000, 483516)]), ([(10000, 625787), (9250, 4304568), (9125, 8694755)], [], [0, 0, 0], [-1805199, -702851, -637351], [(0, 9500, 82481)])), (0, 968, ([(9125, 1986302), (8850, 9912732)], [], [0, 0, 0], [-993248, -362824, -401541], [(0, 9000, 483516)]), ([(10000, 625787), (9250, 4304568), (9125, 8694755)], [], [0, 0, 0], [-1805199, -702851, -637351], [(0, 9500, 82481)]))), (3, 0, (0, 968, ([(9125, 1945200), (8850, 10238588)], [], [0, 0, 0], [-1133301, -421662, -431798], [(0, 9000, 315154)]), ([(10000, 841510), (9250, 2966208), (9125, 9438200)], [], [18080, 0, 0], [-1614842, -633877, -591830], [(0, 9500, 144754)])), (0, 968, ([(9125, 1945200), (8850, 10238588)], [], [0, 0, 0], [-1133301, -421662, -431798], [(0, 9000, 315154)]), ([(10000, 841510), (9250, 2966208), (9125, 9438200)], [], [18080, 0, 0], [-1614842, -633877, -591830], [(0, 9500, 144754)])))), (2, 52, (3, 0, (0, 968, ([(9125, 1927982), (8850, 8999802)], [], [167851, 0, 0], [-511325, -174497, -290689], [(0, 9000, 614663)]), (1, 293, ([(10000, 625787), (9250, 4304568), (9125, 8694755)], [], [0, 0, 0], [-1810432, -708084, -626533], [(0, 9500, 82481)]), (2, 26, (0, 984, ([(9250, 2488355), (9125, 8534248)], [], [171807, 0, 0], [-539297, -190262, -323384], [(0, 9500, 679647)]), ([(9250, 3884583), (9375, 7302828)], [], [0, 0, 0], [-590523, -229447, -365028], [(0, 9500, 897552)])), ([(10000, 608537), (9250, 4411585), (9125, 6064378)], [], [0, 0, 0], [-539730, -218531, -343943], [(0, 9500, 1481384)])))), (0, 968, ([(9125, 1927982), (8850, 8999802)], [], [167851, 0, 0], [-511325, -174497, -290689], [(0, 9000, 614663)]), (1, 293, ([(10000, 625787), (9250, 4304568), (9125, 8694755)], [], [0, 0, 0], [-1810432, -708084, -626533], [(0, 9500, 82481)]), (2, 26, (0, 984, ([(9250, 2488355), (9125, 8534248)], [], [171807, 0, 0], [-539297, -190262, -323384], [(0, 9500, 679647)]), ([(9250, 3884583), (9375, 7302828)], [], [0, 0, 0], [-590523, -229447, -365028], [(0, 9500, 897552)])), ([(10000, 608537), (9250, 4411585), (9125, 6064378)], [], [0, 0, 0], [-539730, -218531, -343943], [(0, 9500, 1481384)]))))), (3, 0, (0, 968, ([(9125, 1948858), (8850, 8979415)], [], [0, 0, 0], [-507257, -183124, -286793], [(0, 9000, 983733)]), ([(10000, 407284), (9250, 5660168), (9125, 5164569)], [], [0, 0, 0], [-611390, -252454, -357121], [(0, 9500, 1379344)])), (0, 968, ([(9125, 1948858), (8850, 8979415)], [], [0, 0, 0], [-507257, -183124, -286793], [(0, 9000, 983733)]), ([(10000, 407284), (9250, 5660168), (9125, 5164569)], [], [0, 0, 0], [-611390, -252454, -357121], [(0, 9500, 1379344)])))))), (0, 937, ([(8250, 7303021), (8375, 16970), (8300, 227170), (8350, 63216), (8400, 43840), (8450, 90991), (8800, 2657004), (8850, 454476)], [], [0, 0, 0], [-511182, -180444, -227919], [(0, 8500, 539133)]), ([(10000, 841510), (9375, 1424012), (8850, 9172993)], [], [0, 0, 0], [-718914, -308236, -359565], [(0, 9000, 884674), (1, 9000, 119368)]))), (2, 105, (0, 937, ([(8250, 6305196), (8300, 258101), (8350, 13730), (8400, 107710), (8450, 13137), (8800, 3155233)], [], [168490, 0, 0], [-14234, 34603, -132650], [(0, 8500, 789708)]), (1, 373, (2, 52, (3, 0, (0, 968, ([(9125, 1968009), (8850, 8288677)], [], [197553, 0, 0], [-174289, -41533, -221168], [(0, 9000, 809692)]), ([(10000, 841510), (9250, 2966208), (9125, 6696624)], [], [158999, 0, 0], [-251645, -98281, -285645], [(0, 9500, 893055)])), (0, 968, ([(9125, 1968009), (8850, 8288677)], [], [197553, 0, 0], [-174289, -41533, -221168], [(0, 9000, 809692)]), ([(10000, 841510), (9250, 2966208), (9125, 6696624)], [], [158999, 0, 0], [-251645, -98281, -285645], [(0, 9500, 893055)]))), (3, 0, (0, 968, ([(9125, 1988889), (8850, 8268215)], [], [0, 0, 0], [-168846, -52915, -215925], [(0, 9000, 1363606)]), ([(10000, 407284), (9250, 5660168), (9125, 4434815)], [], [0, 0, 0], [-244498, -110658, -279160], [(0, 9500, 1779210)])), (0, 968, ([(9125, 1988889), (8850, 8268215)], [], [0, 0, 0], [-168846, -52915, -215925], [(0, 9000, 1363606)]), ([(10000, 407284), (9250, 5660168), (9125, 4434815)], [], [0, 0, 0], [-244498, -110658, -279160], [(0, 9500, 1779210)])))), (2, 52, (3, 0, (0, 968, ([(9125, 2004454), (8850, 7641186)], [], [219460, 0, 0], [135780, 82726, -164469], [(0, 9000, 998215)]), ([(10000, 841510), (9250, 2966208), (9125, 6037519)], [], [227977, 0, 0], [82208, 35147, -223240], [(0, 9500, 1034351)])), (0, 968, ([(9125, 2004454), (8850, 7641186)], [], [219460, 0, 0], [135780, 82726, -164469], [(0, 9000, 998215)]), ([(10000, 841510), (9250, 2966208), (9125, 6037519)], [], [227977, 0, 0], [82208, 35147, -223240], [(0, 9500, 1034351)]))), ([(10000, 381190), (9750, 290178), (9500, 476803), (9250, 354080), (9685, 495218), (9125, 107421), (9375, 257022), (8850, 7355162)], [], [0, 0, 0], [146993, 39941, -189811], [(0, 9000, 2083629)])))), (0, 937, ([(8250, 6288442), (8375, 18433), (8300, 242921), (8350, 57741), (8400, 43840), (8450, 90991), (8800, 2657004), (8850, 454476)], [], [0, 0, 0], [-4354, 13791, -122977], [(0, 8500, 1146945)]), ([(10000, 163841), (9750, 1080735), (9500, 405915), (9250, 392805), (9125, 83449), (9375, 210349), (8850, 7953228)], [], [0, 0, 0], [-139415, -90407, -234012], [(0, 9000, 1674504)])))), (1, 320, ([(10000, 841510), (9000, 275614), (8250, 1765452), (9375, 1483544), (9125, 222494), (8300, 6039590), (8800, 132820), (8850, 193051), (8900, 74043)], [], [0, 0, 0], [-511372, -272753, -272753], [(0, 8500, 548004), (1, 8500, 285663)]), ([(10000, 841510), (9000, 275614), (8250, 2839222), (9375, 1483544), (9125, 222494), (8300, 4070446), (8850, 193051), (8900, 74043)], [], [0, 0, 0], [9423, -77638, -162360], [(0, 9000, 1422288)]))))))), (0, 500, ([(5250, 6566362), (3500, 82184), (3250, 41246), (-3750, 841554), (-3500, 2473107)], [], [0, 0, 0], [763590, 779687, 763590], []), (0, 750, (1, 213, (0, 625, ([(6000, 6500481), (5750, 2128712), (-2000, 6373714)], [], [0, 0, 0], [312474, 202840, 312474], []), ([(7250, 6878298), (6250, 37654), (6000, 3096060)], [], [0, 0, 0], [13423, -266700, 13423], [])), (2, 211, (0, 625, ([(6250, 5667912), (6000, 1493856), (-5500, 3682151)], [], [0, 0, 0], [472067, 605653, 479433], [(0, 4000, 265455), (0, 5500, 291979)]), ([(7250, 6357811), (6000, 2794985)], [], [0, 0, 0], [180927, 134330, 134958], [(0, 6500, 455309)])), (0, 625, ([(6250, 7980149)], [], [0, 0, 0], [596591, 389566, 405746], []), (1, 320, ([(7250, 1895384), (7000, 7581974)], [], [0, 0, 0], [223907, -95317, 61011], []), ([(7250, 478116), (7000, 8149611)], [], [0, 0, 0], [486209, 214680, 171102], [(0, 7500, 124956)]))))), (0, 875, (1, 213, (1, 106, (0, 812, ([(7250, 7933403), (7875, 3116064)], [], [0, 0, 0], [-175097, -725342, -175097], []), ([(8500, 3124830), (7750, 8699172)], [], [0, 0, 0], [-337003, -1023558, -337003], [])), (2, 106, (0, 812, ([(7250, 7564212), (7875, 2938134)], [], [0, 0, 0], [-77703, -468778, -88849], [(0, 7500, 245482)]), ([(8500, 2861387), (7750, 8297691)], [], [0, 0, 0], [-219485, -711535, -231494], [(0, 8000, 276362)])), (0, 812, ([(7500, 7609626), (8050, 3198155)], [], [0, 0, 0], [-145878, -572746, -161469], [(0, 7500, 237885)]), ([(8500, 211014), (8000, 8160750), (8625, 189866), (8450, 9696), (8550, 178270), (8600, 267113), (8700, 2465780)], [], [0, 0, 0], [-282749, -839851, -299659], [(0, 8000, 265378)])))), (2, 211, (1, 320, (2, 105, (0, 812, ([(7250, 7244264), (7875, 2596838)], [], [0, 0, 0], [54395, -155641, -2558], [(0, 7500, 498318)]), ([(8500, 2155718), (8250, 291887), (7750, 7827380), (8300, 78187)], [], [0, 0, 0], [-60358, -329518, -124702], [(0, 8000, 563650)])), (0, 812, ([(7500, 7388441), (8050, 2686437)], [], [0, 0, 0], [2113, -234950, -58506], [(0, 7500, 533385)]), ([(8500, 102496), (8000, 7914439), (8550, 379500), (8700, 2208278)], [], [0, 0, 0], [-107674, -434142, -175156], [(0, 8000, 594796)]))), ([(8500, 7028), (8250, 1903368), (7250, 5878684), (8150, 24818), (8200, 139345), (8300, 243778), (8350, 248694), (8450, 391008), (8700, 466771)], [], [0, 0, 0], [143289, 180430, 5869], [(0, 7500, 833107)])), (1, 320, (0, 812, ([(7500, 5424943), (8120, 4792059)], [], [0, 0, 0], [55303, -364900, -95536], [(0, 8000, 211530)]), ([(8750, 3642451), (8100, 7052252), (8300, 37904), (8350, 26766)], [], [0, 0, 0], [-84002, -547086, -210049], [(0, 8500, 392022)])), ([(8500, 3295735), (7500, 4943404), (8450, 1209116)], [], [0, 0, 0], [221429, 25072, -33578], [(0, 8500, 579111)])))), (1, 213, (1, 106, (0, 937, ([(9000, 50652), (8750, 107592), (8250, 8545814), (8625, 52670), (8875, 87473), (9125, 2038544), (8300, 25804), (8550, 798015), (8650, 123321), (8700, 146195), (8800, 165108), (8850, 164635), (8900, 229997), (8950, 59074)], [], [0, 0, 0], [-489676, -1337892, -489676], []), ([(10000, 377400), (9750, 322973), (9500, 501574), (9250, 291544), (9685, 455501), (9375, 229601), (8850, 11218955)], [], [0, 0, 0], [-639941, -1683102, -639941], [])), (2, 106, (0, 937, ([(9000, 80282), (8750, 60818), (8500, 98009), (8250, 7958566), (9125, 1540304), (8300, 116192), (8350, 143123), (8400, 80333), (8450, 119598), (8550, 154632), (8600, 191574), (8650, 51322), (8700, 92436), (8800, 92602), (8850, 998143), (8900, 33400)], [], [0, 0, 0], [-352023, -970021, -364620], [(0, 8500, 302469)]), ([(10000, 638733), (9750, 221727), (9500, 324410), (9685, 68641), (9375, 914226), (8850, 10931879)], [], [0, 0, 0], [-602041, -1544593, -576079], [(0, 9000, 136440)])), (0, 937, ([(9250, 2316849), (9000, 152529), (8750, 88145), (9060, 89517), (8875, 39058), (8550, 8821296), (8700, 371421), (8800, 141945), (8850, 68543), (8900, 55393)], [], [0, 0, 0], [-413899, -1113418, -427572], [(0, 9000, 308403)]), ([(10000, 403848), (9500, 233585), (9250, 1209857), (9685, 878018), (9125, 10072466)], [], [0, 0, 0], [-532415, -1402704, -545595], [(0, 9000, 336449)])))), (2, 211, (1, 320, (2, 105, (0, 937, ([(8750, 60818), (8500, 53635), (8250, 7184245), (8625, 15174), (8300, 221082), (8350, 188838), (8400, 59195), (8450, 87225), (8550, 86513), (8600, 56494), (8650, 58276), (8700, 92436), (8800, 92602), (8850, 2410641), (8950, 195730)], [], [0, 0, 0], [-167038, -519511, -237438], [(0, 8500, 617673)]), (1, 266, (2, 52, (3, 0, (0, 968, ([(9125, 1986302), (8850, 9912732)], [], [0, 0, 0], [-362824, -993248, -401541], [(0, 9000, 483516)]), ([(10000, 625787), (9250, 4304568), (9125, 8694755)], [], [0, 0, 0], [-702851, -1805199, -637351], [(0, 9500, 82481)])), (0, 968, ([(9125, 1986302), (8850, 9912732)], [], [0, 0, 0], [-362824, -993248, -401541], [(0, 9000, 483516)]), ([(10000, 625787), (9250, 4304568), (9125, 8694755)], [], [0, 0, 0], [-702851, -1805199, -637351], [(0, 9500, 82481)]))), ([(10000, 436173), (9500, 592071), (9250, 432517), (9000, 9458282), (9370, 52423), (9685, 712804)], [], [0, 0, 0], [-324767, -859345, -400539], [(0, 9000, 648141)])), (2, 52, (3, 0, (0, 968, ([(9125, 1927982), (8850, 8999802)], [], [167851, 0, 0], [-174497, -511325, -290689], [(0, 9000, 614663)]), (1, 293, ([(10000, 625787), (9250, 4304568), (9125, 8694755)], [], [0, 0, 0], [-708084, -1810432, -626533], [(0, 9500, 82481)]), (2, 26, (0, 984, ([(9250, 2488355), (9125, 8534248)], [], [171807, 0, 0], [-190262, -539297, -323384], [(0, 9500, 679647)]), ([(9250, 3884583), (9375, 7302828)], [], [0, 0, 0], [-229447, -590523, -365028], [(0, 9500, 897552)])), ([(10000, 600376), (9250, 10287561)], [], [0, 0, 0], [-166864, -454010, -323585], [(0, 9500, 978227)])))), (0, 968, ([(9125, 1927982), (8850, 8999802)], [], [167851, 0, 0], [-174497, -511325, -290689], [(0, 9000, 614663)]), (1, 293, ([(10000, 625787), (9250, 4304568), (9125, 8694755)], [], [0, 0, 0], [-708084, -1810432, -626533], [(0, 9500, 82481)]), (2, 26, (0, 984, ([(9250, 2488355), (9125, 8534248)], [], [171807, 0, 0], [-190262, -539297, -323384], [(0, 9500, 679647)]), ([(9250, 3884583), (9375, 7302828)], [], [0, 0, 0], [-229447, -590523, -365028], [(0, 9500, 897552)])), ([(10000, 600376), (9250, 10287561)], [], [0, 0, 0], [-166864, -454010, -323585], [(0, 9500, 978227)]))))), ([(10000, 436173), (9500, 592071), (9250, 448342), (9000, 8818022), (9370, 52423), (9685, 712804)], [], [0, 0, 0], [-201946, -553757, -326882], [(0, 9000, 858449)])))), (0, 937, ([(9000, 98589), (9125, 2005262), (8550, 8399681), (8800, 47761), (8850, 303922), (8900, 236300), (8950, 37144)], [], [0, 0, 0], [-209901, -645450, -282948], [(0, 8500, 645355)]), ([(10000, 405733), (9750, 17256), (9500, 266019), (9250, 766634), (9685, 845708), (9125, 9387756)], [], [0, 0, 0], [-317051, -877079, -394995], [(0, 9500, 683890)]))), (2, 105, (0, 937, ([(8250, 6305196), (8300, 258101), (8350, 13730), (8400, 107710), (8450, 13137), (8800, 3155233)], [], [168490, 0, 0], [34603, -14234, -132650], [(0, 8500, 789708)]), (1, 373, (2, 52, (3, 0, (0, 968, ([(9125, 1968009), (8850, 8288677)], [], [197553, 0, 0], [-41533, -174289, -221168], [(0, 9000, 809692)]), ([(10000, 841510), (9250, 2966208), (9125, 6696624)], [], [158999, 0, 0], [-98281, -251645, -285645], [(0, 9500, 893055)])), (0, 968, ([(9125, 1968009), (8850, 8288677)], [], [197553, 0, 0], [-41533, -174289, -221168], [(0, 9000, 809692)]), ([(10000, 841510), (9250, 2966208), (9125, 6696624)], [], [158999, 0, 0], [-98281, -251645, -285645], [(0, 9500, 893055)]))), ([(10000, 436173), (9500, 592071), (9250, 464382), (9000, 8169072), (9370, 52423), (9685, 712804)], [], [0, 0, 0], [-74259, -240501, -259159], [(0, 9000, 1077799)])), (2, 52, (3, 0, (0, 968, ([(9125, 2004454), (8850, 7641186)], [], [219460, 0, 0], [82726, 135780, -164469], [(0, 9000, 998215)]), ([(10000, 841510), (9250, 2966208), (9125, 6037519)], [], [227977, 0, 0], [35147, 82208, -223240], [(0, 9500, 1034351)])), (0, 968, ([(9125, 2004454), (8850, 7641186)], [], [219460, 0, 0], [82726, 135780, -164469], [(0, 9000, 998215)]), ([(10000, 841510), (9250, 2966208), (9125, 6037519)], [], [227977, 0, 0], [35147, 82208, -223240], [(0, 9500, 1034351)]))), ([(10000, 424317), (9500, 524187), (9250, 130683), (9000, 7857344), (9685, 761836), (9375, 80638)], [], [0, 0, 0], [59314, 82627, -195325], [(0, 9500, 1289036)])))), ([(10000, 295164), (9750, 780372), (9500, 637286), (9250, 292447), (9000, 197557), (9375, 208068), (9125, 394371), (8550, 7327305)], [], [0, 0, 0], [-16532, -126979, -193725], [(0, 8500, 55163), (0, 9000, 986276)]))), (1, 320, ([(10000, 1493), (9750, 1383889), (9500, 210704), (9250, 323376), (8750, 1905732), (9375, 345461), (9125, 125090), (8700, 6931547), (8850, 120360)], [], [0, 0, 0], [-231879, -753407, -329023], [(0, 9000, 574344)]), ([(8750, 1253999), (9375, 2927065), (8700, 6021285)], [], [0, 0, 0], [12077, -214810, -191853], [(0, 9000, 980061)]))))))), (0, 500, ([(5250, 6545232), (3500, 24283), (-3750, 4336703)], [], [0, 0, 0], [771686, 784403, 784403], [(0, 2500, 60345)]), (0, 750, (1, 213, (0, 625, ([(6250, 4265030), (5750, 1542908), (-2500, 2582258), (-2250, 4731717), (-2000, 1494404), (5625, 2686490)], [], [0, 0, 0], [328561, 328561, 234455], []), ([(7250, 6850578), (6000, 3037787), (-2250, 3830843)], [], [0, 0, 0], [27189, 27189, -229928], [])), (2, 211, (0, 625, ([(6500, 1142862), (6250, 6287160), (-4750, 6852560), (-4500, 986510), (-4250, 600272)], [], [0, 0, 0], [382894, 382894, 368934], []), (1, 320, (2, 105, (3, 0, (0, 687, ([(6750, 6027747), (-3750, 4072640), (-3500, 4099477), (6870, 2992876)], [], [0, 0, 27892], [133100, 138576, -29393], [(2, 2500, 18163)]), ([(7500, 2779916), (7250, 4695933)], [((7000, 8000, 9000, 10000), 3202229)], [0, 0, 0], [-106300, 1101, -670365], [(2, 4000, 502815)])), (0, 687, ([(6750, 6027747), (-3750, 4072640), (-3500, 4099477), (6870, 2992876)], [], [0, 0, 27892], [138576, 133100, -29393], [(2, 2500, 18163)]), ([(7500, 2779916), (7250, 4695933)], [((7000, 8000, 9000, 10000), 3202229)], [0, 0, 0], [1101, -106300, -670365], [(2, 4000, 502815)]))), (3, 0, ([(7250, 2398554), (7000, 7174162)], [], [0, 0, 0], [85915, 160049, -132541], [(2, 2500, 417715), (2, 4000, 134246)]), (0, 687, ([(6750, 6775371), (6870, 2413596)], [], [0, 0, 0], [278648, 169202, -27042], [(2, 2500, 524707), (2, 4000, 134142)]), ([(7500, 2611428), (7250, 5524448)], [((7000, 8000, 9000, 10000), 2392104)], [0, 0, 28266], [18077, -84875, -588073], [(2, 2500, 85397), (2, 4000, 359417)])))), (2, 105, (3, 0, (0, 687, ([(6750, 1971633), (-4750, 5113307), (-4500, 2979454), (6870, 6171778)], [], [0, 0, 0], [218340, 252208, 132332], [(2, 2500, 23869), (2, 4000, 134742)]), (1, 373, ([(7500, 4768259), (7250, 3584606)], [((7000, 8000, 9000, 10000), 1440351)], [0, 0, 0], [42363, 237872, -344089], [(2, 4000, 1007618)]), ([(7500, 5463145), (7250, 2138865)], [((7000, 8000, 9000, 10000), 1608289)], [0, 0, 0], [156364, 466656, -218145], [(2, 4000, 1483392)]))), (0, 687, ([(6750, 1971633), (-4750, 5113307), (-4500, 2979454), (6870, 6171778)], [], [0, 0, 0], [252208, 218340, 132332], [(2, 2500, 23869), (2, 4000, 134742)]), (1, 373, ([(7500, 4768259), (7250, 3584606)], [((7000, 8000, 9000, 10000), 1440351)], [0, 0, 0], [237872, 42363, -344089], [(2, 4000, 1007618)]), ([(7500, 5463145), (7250, 2138865)], [((7000, 8000, 9000, 10000), 1608289)], [0, 0, 0], [466656, 156364, -218145], [(2, 4000, 1483392)])))), (3, 0, ([(7250, 7076635), (7000, 1716336)], [], [0, 0, 0], [242588, 451409, 46144], [(2, 2500, 64696), (2, 4000, 964186)]), (0, 687, ([(6750, 2480213), (6870, 5741610)], [], [0, 0, 0], [634167, 351284, 213056], [(2, 4000, 1294961)]), ([(7500, 3501547), (7250, 5469440)], [], [0, 0, 0], [459221, 184731, -46692], [(2, 4000, 1296460)])))))), (0, 625, ([(6250, 7780916), (-5500, 1034324)], [], [0, 0, 0], [590312, 419453, 404018], []), (1, 320, ([(7250, 2071580), (7000, 7425717)], [], [0, 0, 0], [218015, 57864, -102298], []), ([(7500, 278887), (7250, 8933224)], [], [0, 0, 0], [353935, 111926, -62620], []))))), (0, 875, (1, 213, (1, 106, ([(8500, 2572689), (8250, 739719), (8000, 481907), (7750, 352163), (7250, 1356920), (7625, 205686), (7875, 280345), (8100, 31422), (8150, 61971), (8200, 71782)], [((7000, 8000, 9000, 10000), 6452456)], [0, 0, 0], [-437873, -437873, -1451116], []), (2, 106, ([(7500, 3645780)], [((7000, 8000, 9000, 10000), 3035242), ((8000, 9000, 10000), 6219130)], [0, 0, 0], [-497548, -497548, -1567110], []), (0, 812, ([(7500, 7656567), (8050, 2403527)], [((8000, 9000, 10000), 847566)], [0, 0, 0], [-166539, -173325, -620543], [(0, 7500, 267891)]), ([(8500, 51824), (8000, 5941310), (8625, 265915), (8550, 332756), (8600, 90604), (8650, 8386), (8700, 2274404)], [((8000, 9000, 10000), 2885810)], [0, 0, 0], [-342691, -342691, -1033292], [(0, 8000, 290100)])))), (2, 211, (1, 320, (2, 105, (3, 0, (0, 812, (1, 266, ([(7500, 4432598)], [((7000, 8000, 9000, 10000), 3823556), ((8000, 9000, 10000), 4407542)], [0, 0, 0], [-448127, -448077, -1476321], [(2, 2500, 290)]), (2, 52, ([(7625, 5796586)], [((7000, 8000, 9000, 10000), 1905776), ((8000, 9000, 10000), 4239425)], [0, 0, 0], [-355971, -277794, -1157912], [(2, 2500, 470154)]), ([(7750, 6371998), (7625, 1761935)], [((8000, 9000, 10000), 3124121)], [0, 0, 0], [-236649, -151977, -853200], [(2, 2500, 239212), (2, 4000, 236711)]))), ([(8650, 1265998), (8700, 1274797)], [((8000, 9000, 10000), 10921331)], [0, 0, 0], [-614321, -572991, -1827057], [(2, 4000, 204922)])), (0, 812, (1, 266, ([(7500, 4432598)], [((7000, 8000, 9000, 10000), 3823556), ((8000, 9000, 10000), 4407542)], [0, 0, 0], [-448077, -448127, -1476321], [(2, 2500, 290)]), (2, 52, ([(7625, 5796586)], [((7000, 8000, 9000, 10000), 1905776), ((8000, 9000, 10000), 4239425)], [0, 0, 0], [-277794, -355971, -1157912], [(2, 2500, 470154)]), (0, 781, ([(7750, 4745059), (7655, 5082391)], [((7000, 8000, 9000, 10000), 977671)], [0, 0, 0], [-60893, -152827, -663960], [(2, 2500, 720592)]), ([(7810, 4812494)], [((8000, 9000, 10000), 7840255)], [0, 0, 0], [-433954, -473258, -1456413], [(2, 2500, 195743), (2, 4000, 33419)])))), ([(8650, 1265998), (8700, 1274797)], [((8000, 9000, 10000), 10921331)], [0, 0, 0], [-572991, -614321, -1827057], [(2, 4000, 204922)]))), (3, 0, (0, 812, ([(7500, 5765285), (8120, 3760115)], [((8000, 9000, 10000), 1088134)], [0, 0, 0], [-116250, -22075, -585278], [(2, 2500, 171585), (2, 4000, 411704)]), ([(8750, 845491), (8500, 177363), (8250, 148166), (8435, 43443), (8625, 129129), (8100, 3828567), (8200, 71312), (8300, 104602), (8350, 168229), (8400, 114669), (8450, 130323), (8550, 211011), (8600, 212080), (8650, 125287), (8700, 1346710)], [((8000, 9000, 10000), 4177709)], [0, 0, 0], [-345712, -231875, -1127548], [(2, 2500, 78897), (2, 4000, 140927), (2, 7500, 293772)])), (0, 812, (1, 266, ([(7750, 523481), (7500, 2872025), (7810, 5877937)], [((8000, 9000, 10000), 1821696)], [0, 0, 0], [-153499, -210291, -747109], [(0, 7500, 98614), (2, 2500, 325787)]), (2, 158, (0, 781, ([(7750, 4998734), (7655, 5350546)], [], [0, 0, 251651], [59845, -78379, -492693], [(2, 4000, 437373)]), ([(7965, 2102232), (7875, 4236396)], [((8000, 9000, 10000), 5582482)], [0, 0, 130151], [-255217, -347295, -1172691], [(2, 2500, 11418), (2, 4000, 286357)])), ([(7810, 7276180), (7875, 3461498)], [], [0, 0, 386302], [-44545, -173389, -605532], [(2, 4000, 2755)]))), (1, 266, ([(8250, 83538), (8120, 5543135), (8375, 89649), (8150, 28739), (8200, 139527), (8300, 140909), (8350, 64777), (8400, 6497), (8700, 3411081)], [((8000, 9000, 10000), 2307687)], [0, 0, 0], [-304065, -349927, -1036041], [(0, 8500, 179863), (2, 2500, 276506)]), (2, 158, ([(8435, 6563632), (8400, 141329)], [((8000, 9000, 10000), 5580413)], [0, 0, 0], [-321164, -425380, -1321234], [(2, 2500, 126880), (2, 4000, 437340)]), ([(8120, 1558572), (8375, 9774046)], [], [0, 0, 399048], [-155719, -294890, -851130], [(0, 8500, 31701), (2, 4000, 34642)])))))), (2, 105, (3, 0, (0, 812, (1, 373, (2, 52, (0, 781, ([(7750, 6710723), (7810, 551244)], [((7000, 8000, 9000, 10000), 3326697)], [0, 0, 0], [-105253, 95929, -694024], [(2, 4000, 1032037)]), ([(7810, 1244883)], [((8000, 9000, 10000), 11441664)], [0, 0, 0], [-489224, -333364, -1568047], [(2, 4000, 651029)])), ([(7750, 3167651), (7810, 4562798)], [((8000, 9000, 10000), 2824460)], [0, 0, 0], [-106178, 74310, -644396], [(2, 4000, 830282)])), (2, 52, (0, 781, (1, 400, (2, 26, ([(7750, 3171769), (7810, 1605311)], [((7000, 8000, 9000, 10000), 6078569)], [0, 0, 0], [-153198, 110466, -875330], [(2, 4000, 927666)]), ([(7750, 6190679), (7810, 2588080)], [((7000, 8000, 9000, 10000), 1034738)], [0, 0, 0], [39503, 274777, -394516], [(2, 4000, 878734)])), (2, 26, (0, 765, ([(7650, 7333084)], [((7000, 8000, 9000, 10000), 2143500)], [0, 0, 0], [104358, 436662, -350273], [(2, 4000, 1556951)]), ([(7750, 6240618)], [((7000, 8000, 9000, 10000), 567836), ((8000, 9000, 10000), 3158018)], [0, 0, 0], [7784, 338942, -549798], [(2, 4000, 1548910)])), ([(7750, 5314965), (7810, 3683075)], [((7000, 8000, 9000, 10000), 358630)], [0, 0, 0], [129482, 412654, -255077], [(2, 4000, 990087)]))), (1, 400, ([(7875, 2632848)], [((8000, 9000, 10000), 9141341)], [0, 0, 0], [-324702, -93891, -1238150], [(2, 4000, 1015049)]), (2, 26, ([], [((8000, 9000, 10000), 11955629)], [0, 0, 0], [-364924, -46704, -1391082], [(2, 4000, 809734), (2, 5500, 295451)]), ([(8000, 2464624), (8050, 4947064)], [((8000, 9000, 10000), 2664546)], [0, 0, 0], [-11469, 289591, -569594], [(2, 4000, 1060266)])))), ([(7810, 5483534), (7875, 1739929)], [((8000, 9000, 10000), 2791341)], [0, 0, 0], [-2693, 272715, -511941], [(2, 4000, 1138758)]))), (1, 373, (2, 52, ([(8750, 53937), (8700, 1346378)], [((8000, 9000, 10000), 11535353)], [0, 0, 0], [-537958, -394054, -1658917], [(2, 4000, 609502)]), ([(8435, 1501148), (8450, 5943364)], [((8000, 9000, 10000), 4111620)], [0, 0, 0], [-293493, -132543, -1055407], [(2, 2500, 35208), (2, 4000, 715480)])), (2, 52, (0, 843, (1, 400, ([(8450, 848977)], [((8000, 9000, 10000), 11708352)], [0, 0, 0], [-467756, -270014, -1548704], [(2, 4000, 791023)]), (2, 26, ([], [((8000, 9000, 10000), 12288798)], [0, 0, 0], [-428709, -158138, -1483782], [(2, 4000, 962408)]), ([(8375, 1291781), (8350, 6117900)], [((8000, 9000, 10000), 3197098)], [0, 0, 0], [-114494, 166019, -769541], [(2, 4000, 994213)]))), (1, 400, ([(8650, 1040632), (8700, 199352)], [((8000, 9000, 10000), 11343385)], [0, 0, 0], [-475045, -284120, -1548197], [(2, 4000, 790024)]), (2, 26, ([], [((8000, 9000, 10000), 12214758)], [0, 0, 0], [-414963, -133902, -1462198], [(2, 4000, 1000076)]), ([(8625, 3391643), (8600, 4894278)], [((8000, 9000, 10000), 2571560)], [0, 0, 0], [-165455, 99838, -853993], [(2, 4000, 942822)])))), ([(8500, 349338), (8450, 7449808)], [((8000, 9000, 10000), 3035558)], [0, 0, 0], [-161792, 86299, -825756], [(2, 4000, 1053399)])))), (0, 812, (1, 373, (2, 52, (0, 781, ([(7750, 6710723), (7810, 551244)], [((7000, 8000, 9000, 10000), 3326697)], [0, 0, 0], [95929, -105253, -694024], [(2, 4000, 1032037)]), ([(7810, 1244883)], [((8000, 9000, 10000), 11441664)], [0, 0, 0], [-333364, -489224, -1568047], [(2, 4000, 651029)])), (0, 781, (1, 346, ([(7750, 6933688), (7655, 2054018)], [((7000, 8000, 9000, 10000), 1474073)], [0, 0, 0], [70581, -87942, -584084], [(2, 4000, 864580)]), ([(7750, 8422551), (7810, 221806)], [((7000, 8000, 9000, 10000), 1440095)], [0, 0, 0], [202636, -17530, -483018], [(2, 4000, 1149925)])), (1, 346, ([(7875, 4751061)], [((8000, 9000, 10000), 7459190)], [0, 0, 0], [-301288, -396460, -1309758], [(2, 4000, 499050)]), (2, 78, ([(7875, 3909761)], [((8000, 9000, 10000), 8091540)], [0, 0, 0], [-212086, -362315, -1264975], [(2, 4000, 728381)]), (0, 796, ([(7885, 5962713), (7960, 1828112)], [((8000, 9000, 10000), 2814410)], [0, 0, 0], [97626, -115833, -698611], [(2, 4000, 1132541)]), ([(8125, 4150902)], [((8000, 9000, 10000), 7973847)], [0, 0, 0], [-237718, -378657, -1322293], [(2, 4000, 702415)])))))), (2, 52, (0, 781, (1, 400, (2, 26, ([(7750, 3171769), (7810, 1605311)], [((7000, 8000, 9000, 10000), 6078569)], [0, 0, 0], [110466, -153198, -875330], [(2, 4000, 927666)]), (0, 765, ([(7650, 7836035)], [((7000, 8000, 9000, 10000), 1774660)], [0, 0, 0], [370109, 77600, -364810], [(2, 4000, 1469929)]), ([(7750, 6359185), (7810, 817975)], [((8000, 9000, 10000), 2953280)], [0, 0, 0], [246843, -25704, -556064], [(2, 4000, 1455230)]))), (2, 26, (0, 765, ([(7650, 7333084)], [((7000, 8000, 9000, 10000), 2143500)], [0, 0, 0], [436662, 104358, -350273], [(2, 4000, 1556951)]), ([(7750, 6240618)], [((7000, 8000, 9000, 10000), 567836), ((8000, 9000, 10000), 3158018)], [0, 0, 0], [338942, 7784, -549798], [(2, 4000, 1548910)])), (0, 765, ([(7650, 8306424)], [((7000, 8000, 9000, 10000), 971382)], [0, 0, 0], [458281, 140085, -247795], [(2, 4000, 1638332)]), ([(7750, 6288802), (7810, 380486)], [((8000, 9000, 10000), 3210524)], [0, 0, 0], [349783, 23102, -506273], [(2, 4000, 1611754)])))), (1, 400, ([(7875, 2632848)], [((8000, 9000, 10000), 9141341)], [0, 0, 0], [-93891, -324702, -1238150], [(2, 4000, 1015049)]), (2, 26, ([], [((8000, 9000, 10000), 11955629)], [0, 0, 0], [-46704, -364924, -1391082], [(2, 4000, 809734), (2, 5500, 295451)]), (0, 796, ([(7875, 5169498)], [((8000, 9000, 10000), 5188744)], [0, 0, 0], [272898, -63512, -727530], [(2, 4000, 1495219), (2, 5500, 53830)]), ([(8150, 1027325)], [((8000, 9000, 10000), 10633054)], [0, 0, 0], [15366, -298842, -1281736], [(2, 4000, 865213), (2, 5500, 318014)]))))), (0, 781, (1, 400, (2, 78, (0, 765, ([(7650, 9306735)], [], [0, 0, 0], [406516, 128721, -208010], [(2, 4000, 1563678)]), ([(7750, 712129), (7810, 8906272)], [], [0, 0, 0], [325888, 65828, -314948], [(2, 4000, 1487097)])), ([(7750, 8787013), (7810, 684764)], [], [0, 0, 0], [367962, 89551, -262867], [(2, 4000, 1496594)])), ([(7750, 5575947), (7810, 3718097)], [], [0, 0, 0], [436388, 127686, -226475], [(2, 4000, 1665202)])), (1, 400, (2, 78, (0, 796, ([(7885, 4896317), (7960, 2048448)], [((8000, 9000, 10000), 3398944)], [0, 0, 0], [212169, -64957, -653661], [(2, 4000, 1453428)]), ([(8150, 2496875)], [((8000, 9000, 10000), 9461495)], [0, 0, 0], [-133850, -349565, -1321386], [(2, 4000, 984935)])), (0, 796, ([(7885, 2931706), (7960, 5713536)], [((8000, 9000, 10000), 1398820)], [0, 0, 0], [251705, -15697, -501526], [(2, 4000, 1422717)]), ([(8120, 2857883), (8100, 4934140)], [((8000, 9000, 10000), 2671160)], [0, 0, 0], [175956, -91811, -686628], [(2, 4000, 1405873)]))), (2, 78, (0, 796, ([(7885, 3990040), (7960, 2989234)], [((8000, 9000, 10000), 3006257)], [0, 0, 0], [330537, 1935, -550896], [(2, 4000, 1418835), (2, 5500, 185955)]), ([(8125, 5967432)], [((8000, 9000, 10000), 4446439)], [0, 0, 0], [257058, -75747, -744116], [(2, 4000, 1280108), (2, 5500, 276705)])), (0, 796, ([(7885, 609847), (7960, 8841256)], [], [0, 0, 0], [420412, 92513, -301685], [(2, 4000, 1752781)]), ([(8120, 4189271), (8100, 3417082)], [((8000, 9000, 10000), 2521040)], [0, 0, 0], [293155, -28314, -597288], [(2, 4000, 1553788), (2, 5500, 74906)]))))))), (1, 373, (2, 52, ([(8750, 53937), (8700, 1346378)], [((8000, 9000, 10000), 11535353)], [0, 0, 0], [-394054, -537958, -1658917], [(2, 4000, 609502)]), (0, 843, (1, 346, ([(8430, 3277764)], [((8000, 9000, 10000), 9808426)], [0, 0, 0], [-488320, -551646, -1671937], [(2, 4000, 320666)]), (2, 78, ([(8450, 3140125)], [((8000, 9000, 10000), 9532908)], [0, 0, 0], [-360912, -485764, -1532863], [(2, 4000, 587151)]), (0, 827, ([(8250, 6611838), (8200, 1397722)], [((8000, 9000, 10000), 3133905)], [0, 0, 0], [-25877, -220284, -903390], [(2, 4000, 1056321)]), ([(8375, 5334745), (8400, 2813092)], [((8000, 9000, 10000), 3371627)], [0, 0, 0], [-126336, -292740, -1032774], [(2, 4000, 927178)])))), (1, 346, ([(8625, 2664882), (8650, 780507)], [((8000, 9000, 10000), 9667444)], [0, 0, 0], [-491576, -560299, -1681302], [(2, 4000, 350730)]), (2, 78, ([(8650, 2202016), (8700, 193824)], [((8000, 9000, 10000), 10450301)], [0, 0, 0], [-391034, -516428, -1611162], [(2, 4000, 570756)]), (0, 859, ([(8510, 4486253), (8550, 4002953)], [((8000, 9000, 10000), 3095966)], [0, 0, 0], [-133318, -307548, -1063813], [(2, 4000, 978811)]), ([(8670, 9334470), (8700, 964444)], [((8000, 9000, 10000), 1340122)], [0, 0, 0], [-162532, -326376, -1059146], [(2, 4000, 982860)])))))), (2, 52, (0, 843, (1, 400, ([(8450, 848977)], [((8000, 9000, 10000), 11708352)], [0, 0, 0], [-270014, -467756, -1548704], [(2, 4000, 791023)]), (2, 26, ([], [((8000, 9000, 10000), 12288798)], [0, 0, 0], [-158138, -428709, -1483782], [(2, 4000, 962408)]), (0, 827, ([(8300, 4400520)], [((8000, 9000, 10000), 6542623)], [0, 0, 0], [152453, -174821, -966011], [(2, 4000, 1085856), (2, 5500, 347629)]), (1, 413, ([(8450, 1231538)], [((8000, 9000, 10000), 10914497)], [0, 0, 0], [-147328, -393210, -1415089], [(2, 4000, 996507)]), (2, 39, ([], [((8000, 9000, 10000), 12044922)], [0, 0, 0], [-79085, -376740, -1418536], [(2, 4000, 928610), (2, 5500, 137716)]), (0, 835, ('circle', [([(8350, 5515486), (8375, 1939679)], [((8000, 9000, 10000), 2970247)], [0, 0, 0], [235212, -82742, -724572], [(2, 4000, 1170484)]), ([(8375, 1460052)], [((8000, 9000, 10000), 9808401)], [0, 0, 0], [133023, -225769, -1157260], [(2, 4000, 1306142)]), ([], [((8000, 9000, 10000), 12036307)], [0, 0, 0], [-70659, -384602, -1412537], []), ([(8310, 705046), (8350, 9177467)], [], [0, 0, 0], [354111, -6507, -483580], [(2, 4000, 1895634)])]), ('circle', [([(8430, 6983925), (8450, 574137)], [((8000, 9000, 10000), 2985660)], [0, 0, 0], [204569, -105816, -765976], [(2, 4000, 1080500), (2, 5500, 48871)]), ([(8450, 2746888)], [((8000, 9000, 10000), 8416885)], [0, 0, 0], [135137, -211112, -1089819], [(2, 4000, 1361212)]), ([], [((8000, 9000, 10000), 11958504)], [0, 0, 0], [-44878, -370657, -1389665], []), ([(8430, 7669292), (8400, 2451225)], [], [0, 0, 0], [284715, -52977, -559098], [(2, 4000, 1834521)])]))))))), (1, 400, ([(8650, 1040632), (8700, 199352)], [((8000, 9000, 10000), 11343385)], [0, 0, 0], [-284120, -475045, -1548197], [(2, 4000, 790024)]), (2, 26, ([], [((8000, 9000, 10000), 12214758)], [0, 0, 0], [-133902, -414963, -1462198], [(2, 4000, 1000076)]), (0, 859, (1, 413, (2, 39, ([(8625, 145041)], [((8000, 9000, 10000), 12400755)], [0, 0, 0], [-247770, -471195, -1558228], [(2, 4000, 819233)]), (0, 851, ([(8550, 2382857)], [((8000, 9000, 10000), 9635785)], [0, 0, 0], [-131262, -373325, -1348580], [(2, 4000, 1060312)]), ('circle', [([(8550, 2585431), (8590, 5225414)], [((8000, 9000, 10000), 3050830)], [0, 0, 0], [116320, -167785, -871424], [(2, 4000, 1078503)]), ([(8600, 2546290)], [((8000, 9000, 10000), 8934354)], [0, 0, 0], [41430, -270358, -1191684], [(2, 4000, 1228533)]), ([], [((8000, 9000, 10000), 12059710)], [0, 0, 0], [-78708, -389020, -1418878], []), ([(8550, 4216710), (8590, 6335096)], [], [0, 0, 0], [163607, -135745, -702001], [(2, 4000, 1734591)])]))), (2, 39, ([(8625, 346220), (8600, 530118)], [((8000, 9000, 10000), 11168711)], [0, 0, 0], [-101122, -379571, -1393740], [(2, 4000, 1067757)]), (0, 851, (1, 420, ('circle', [([(8500, 4273866), (8510, 3434191)], [((8000, 9000, 10000), 2955495)], [0, 0, 0], [172298, -129252, -806624], [(2, 4000, 1103622)]), ([(8550, 3072117)], [((8000, 9000, 10000), 2818751)], [0, 0, 0], [1850602, 799976, 423375], [(2, 4000, 3137934)]), ([], [((8000, 9000, 10000), 12038747)], [0, 0, 0], [-71763, -385473, -1412497], []), ([(8500, 10128227), (8470, 65102)], [], [0, 0, 0], [274939, -67169, -593680], [(2, 4000, 1858450)])]), ('circle', [([(8500, 3129338), (8510, 4486466)], [((8000, 9000, 10000), 2981199)], [0, 0, 0], [196986, -116292, -790761], [(2, 4000, 1123201), (2, 5500, 12294)]), ([(8550, 2935728)], [], [0, 0, 0], [2842347, 1371074, 1236520], [(2, 4000, 4226745)]), ([], [((8000, 9000, 10000), 11879678)], [0, 0, 0], [-18491, -356375, -1366923], []), ([(8500, 7766411), (8510, 2218137)], [], [0, 0, 0], [351039, -27509, -541590], [(2, 4000, 1970162)])])), (1, 420, ('circle', [([(8550, 2432577), (8590, 5452957)], [((8000, 9000, 10000), 2945028)], [0, 0, 0], [124079, -161715, -860239], [(2, 4000, 1057402)]), ([(8625, 3645983)], [((8000, 9000, 10000), 3419149)], [0, 0, 0], [1458863, 571190, 99746], [(2, 4000, 2772320)]), ([(8625, 80454)], [((8000, 9000, 10000), 11963488)], [0, 0, 0], [-75820, -386725, -1411352], []), ([(8550, 3989563), (8590, 6419699)], [], [0, 0, 0], [214324, -109223, -664662], [(2, 4000, 1810324)])]), ('circle', [([(8550, 2021285), (8590, 5680407)], [((8000, 9000, 10000), 2984445)], [0, 0, 0], [176826, -133684, -824881], [(2, 4000, 1125454)]), ([(8625, 2933499)], [], [0, 0, 0], [2846140, 1370133, 1235550], [(2, 4000, 4238870)]), ([], [((8000, 9000, 10000), 12038747)], [0, 0, 0], [-72581, -386192, -1410910], []), ([(8550, 3345194), (8590, 6883610)], [], [0, 0, 0], [279265, -74904, -618847], [(2, 4000, 1904725)])]))))), (1, 413, ('circle', [([(8670, 3645118), (8700, 4405432)], [((8000, 9000, 10000), 3022024)], [0, 0, 0], [58161, -209089, -941533], [(2, 4000, 1020784)]), ([(8670, 2022343)], [((8000, 9000, 10000), 9649201)], [0, 0, 0], [-6109, -305272, -1262717], [(2, 4000, 1168381)]), ([], [((8000, 9000, 10000), 12168489)], [0, 0, 0], [-115311, -408871, -1449892], []), ([(8670, 4702643), (8700, 6024099)], [], [0, 0, 0], [125340, -170623, -769511], [(2, 4000, 1733731)])]), (2, 39, ([(8625, 757898)], [((8000, 9000, 10000), 11273084)], [0, 0, 0], [-93205, -376641, -1393274], [(2, 4000, 1082056)]), (0, 867, (1, 420, ('circle', [([(8670, 1298330), (8650, 6587217)], [((8000, 9000, 10000), 2974883)], [0, 0, 0], [126302, -167307, -880906], [(2, 4000, 1076993)]), ([(8670, 2615856), (8700, 1926405)], [((8000, 9000, 10000), 3746113)], [0, 0, 0], [1044694, 332932, -231395], [(2, 4000, 2377022)]), ([], [((8000, 9000, 10000), 12038747)], [0, 0, 0], [-72031, -385697, -1411989], []), ([(8670, 1257274), (8650, 9217119)], [], [0, 0, 0], [207916, -122132, -697751], [(2, 4000, 1840423)])]), ('circle', [([(8670, 2055421), (8650, 6958394)], [((8000, 9000, 10000), 1636290)], [0, 0, 0], [169135, -129244, -792676], [(2, 4000, 1058119)]), ([(8700, 3439282)], [], [0, 0, 0], [2671297, 1270685, 1103227], [(2, 4000, 4029428)]), ([], [((8000, 9000, 10000), 11984615)], [0, 0, 0], [-54294, -376078, -1395785], []), ([(8670, 2267934), (8650, 8025126)], [], [0, 0, 0], [272976, -87673, -651489], [(2, 4000, 1933117)])])), (1, 420, ('circle', [([(8750, 3200043), (8710, 5072669)], [((8000, 9000, 10000), 2796949)], [0, 0, 0], [60037, -207778, -942436], [(2, 4000, 971470)]), ([(8750, 3716888), (8710, 1575765)], [((8000, 9000, 10000), 3878616)], [0, 0, 0], [746522, 160915, -471121], [(2, 4000, 2123423)]), ([(8700, 509504)], [((8000, 9000, 10000), 11566226)], [0, 0, 0], [-96167, -393230, -1410061], []), ([(8750, 4713080), (8710, 5853497)], [], [0, 0, 0], [191389, -140038, -737482], [(2, 4000, 1850827)])]), ('circle', [([(8750, 3480773), (8710, 4656974)], [((8000, 9000, 10000), 2703218)], [0, 0, 0], [138587, -163645, -881225], [(2, 4000, 1068482)]), ([(8750, 747421), (8800, 2680319)], [((8000, 9000, 10000), 3468878)], [0, 0, 0], [1541835, 604289, 119145], [(2, 4000, 2879677)]), ([], [((8000, 9000, 10000), 11908561)], [0, 0, 0], [-28389, -361814, -1374806], []), ([(8750, 5055950), (8710, 5474200)], [], [0, 0, 0], [204960, -133508, -728317], [(2, 4000, 1873953)])]))))))))), (0, 843, (1, 400, (2, 78, (0, 827, ('circle', [([(8250, 6023898), (8270, 1684027)], [((8000, 9000, 10000), 3008487)], [0, 0, 0], [116407, -138419, -784104], [(2, 4000, 1000546)]), ([(8300, 4714074)], [((8000, 9000, 10000), 6411751)], [0, 0, 0], [79002, -204193, -1010090], [(2, 4000, 1322361)]), ([(8300, 777715)], [((8000, 9000, 10000), 11137312)], [0, 0, 0], [-51348, -360106, -1359029], []), ([(8270, 5879645)], [((8000, 9000, 10000), 5341299)], [0, 0, 0], [12270, -227986, -996042], [(2, 4000, 1273285)])]), (1, 386, ([(8430, 3929572)], [((8000, 9000, 10000), 8255572)], [0, 0, 0], [-229639, -399998, -1357455], [(2, 4000, 842567)]), (2, 65, ([(8450, 3434337)], [((8000, 9000, 10000), 8540860)], [0, 0, 0], [-148995, -363345, -1305913], [(2, 4000, 1030866)]), (0, 835, (1, 393, ([(8350, 6864596)], [((8000, 9000, 10000), 4465215)], [0, 0, 0], [-39902, -252160, -1007237], [(2, 4000, 1156494)]), (2, 71, ([(8375, 4524503)], [((8000, 9000, 10000), 7131033)], [0, 0, 0], [-79798, -305453, -1175947], [(2, 4000, 1143211)]), (0, 831, ('circle', [([(8310, 7483067), (8350, 2769708)], [], [0, 0, 0], [205019, -60489, -577886], [(2, 4000, 1009128)]), ([(8310, 3920670), (8350, 3728825)], [((8000, 9000, 10000), 2959652)], [0, 0, 0], [167951, -119967, -767804], [(2, 4000, 1542109)]), ([(8310, 1177838), (8350, 4741022)], [((8000, 9000, 10000), 4953983)], [0, 0, 0], [143451, -183667, -892250], []), ([(8310, 7557075), (8350, 2725484)], [], [0, 0, 0], [199988, -71065, -586186], [(2, 4000, 1564930)])]), ('circle', [([(8350, 7581598), (8375, 2814842)], [], [0, 0, 0], [162014, -88292, -622602], [(2, 4000, 954030)]), ([(8350, 3857859), (8375, 4083130)], [((8000, 9000, 10000), 2670794)], [0, 0, 0], [164292, -121834, -764390], [(2, 4000, 1557889)]), ([(8375, 5520914)], [((8000, 9000, 10000), 5444172)], [0, 0, 0], [128306, -200010, -934920], []), ([(8350, 7317349), (8375, 2992161)], [], [0, 0, 0], [198200, -76443, -600694], [(2, 4000, 1587778)])])))), (1, 393, (2, 71, ([(8450, 3896327)], [((8000, 9000, 10000), 8199423)], [0, 0, 0], [-198848, -385702, -1330649], [(2, 4000, 936432)]), (0, 839, ([(8390, 4183774), (8400, 4516937)], [((8000, 9000, 10000), 2237320)], [0, 0, 0], [44742, -186488, -842537], [(2, 4000, 1314720)]), ([(8430, 6200391), (8450, 2104198)], [((8000, 9000, 10000), 2729805)], [0, 0, 0], [30330, -203135, -888955], [(2, 4000, 1317728)]))), (2, 71, ('circle', [([(8430, 6350513), (8400, 4084268)], [], [0, 0, 0], [160578, -95457, -644790], [(2, 4000, 978460)]), ([(8450, 4362381)], [((8000, 9000, 10000), 6843313)], [0, 0, 0], [74073, -219418, -1054170], [(2, 4000, 1298028)]), ([(8450, 4410535)], [((8000, 9000, 10000), 6802935)], [0, 0, 0], [83732, -242362, -1047638], []), ([(8430, 5873183), (8400, 4487362)], [], [0, 0, 0], [193025, -88374, -624648], [(2, 4000, 1639926)])]), (0, 839, (1, 396, ([(8390, 2679964), (8400, 5611642)], [((8000, 9000, 10000), 2721971)], [0, 0, 0], [31075, -199138, -876951], [(2, 4000, 1297883)]), ('circle', [([(8390, 6291587), (8400, 4133752)], [], [0, 0, 0], [159598, -93941, -637782], [(2, 4000, 962540)]), ([(8390, 893623), (8400, 7066666)], [((8000, 9000, 10000), 2682821)], [0, 0, 0], [159290, -128002, -778408], [(2, 4000, 1562708)]), ([(8390, 4619271), (8400, 5296056)], [], [0, 0, 0], [355014, -21184, -496355], []), ([(8390, 6026924), (8400, 4309587)], [], [0, 0, 0], [196434, -81831, -615257], [(2, 4000, 1610523)])])), (1, 396, ([(8430, 6013898), (8450, 2347521)], [((8000, 9000, 10000), 2661825)], [0, 0, 0], [32403, -201405, -883780], [(2, 4000, 1321543)]), (2, 74, ('circle', [([(8430, 8912088), (8450, 1544475)], [], [0, 0, 0], [156864, -100222, -653879], [(2, 4000, 988814)]), ([(8430, 107526), (8450, 7624453)], [], [0, 0, 0], [1102668, 425346, 65555], [(2, 4000, 2498726)]), ([(8430, 7681157), (8450, 2258730)], [], [0, 0, 0], [354450, -26466, -510252], []), ([(8430, 9150608), (8450, 1217662)], [], [0, 0, 0], [193454, -88644, -631019], [(2, 4000, 1642978)])]), ('circle', [([(8430, 8912088), (8450, 1544475)], [], [0, 0, 0], [157000, -100565, -653685], [(2, 4000, 982333)]), ([(8430, 9150608), (8450, 1217662)], [], [0, 0, 0], [192233, -86208, -632157], [(2, 4000, 1628983)]), ([(8430, 7681157), (8450, 2258730)], [], [0, 0, 0], [355083, -27774, -509620], []), ([(8430, 9150608), (8450, 1217662)], [], [0, 0, 0], [193223, -88166, -631250], [(2, 4000, 1630579)])])))))))))), (0, 827, (1, 386, ([(8250, 7577043), (8200, 348472)], [((8000, 9000, 10000), 2912095)], [0, 0, 0], [73664, -163598, -813607], [(2, 4000, 1264996)]), (2, 91, (0, 819, ([(8200, 8334042)], [((8000, 9000, 10000), 2059285)], [0, 0, 0], [197561, -81408, -662466], [(2, 4000, 1520618)]), ([(8270, 8657684)], [((8000, 9000, 10000), 1861482)], [0, 0, 0], [159076, -107145, -699392], [(2, 4000, 1466291)])), (0, 819, ([(8190, 7789755), (8200, 2321093)], [], [0, 0, 0], [233850, -37308, -515742], [(2, 4000, 1496941)]), ([(8250, 2508145), (8270, 7766502)], [], [0, 0, 0], [190952, -69534, -572310], [(2, 4000, 1449722)])))), (1, 386, (2, 91, (0, 835, ([(8310, 826532), (8350, 6582288)], [((8000, 9000, 10000), 3964885)], [0, 0, 0], [-68254, -261960, -1004413], [(2, 4000, 1055032)]), ([(8430, 5069932), (8400, 4243149)], [((8000, 9000, 10000), 1672754)], [0, 0, 0], [17824, -198336, -842226], [(2, 4000, 1229065)])), (0, 835, ([(8310, 3568141), (8350, 7043403)], [], [0, 0, 0], [89253, -134658, -676398], [(2, 4000, 1281338)]), ([(8430, 4955153), (8400, 5724218)], [], [0, 0, 0], [81625, -148028, -709949], [(2, 4000, 1313956)]))), (2, 91, (0, 835, (1, 393, ([(8310, 1160111), (8350, 7172786)], [((8000, 9000, 10000), 2625968)], [0, 0, 0], [39104, -188822, -851304], [(2, 4000, 1258432)]), (2, 84, (0, 831, ([(8310, 7496337), (8350, 2761779)], [], [0, 0, 0], [208070, -65089, -580545], [(2, 4000, 1570982)]), ([(8350, 7464551), (8375, 2893384)], [], [0, 0, 0], [180405, -84391, -613850], [(2, 4000, 1528796)])), ([(8310, 2218946), (8350, 8115602)], [], [0, 0, 0], [185354, -80779, -603605], [(2, 4000, 1100468)]))), (1, 393, (2, 84, (0, 839, ([(8390, 7896614), (8400, 2518995)], [], [0, 0, 0], [167795, -95566, -636448], [(2, 4000, 1524916)]), ([(8410, 12279), (8430, 10691337)], [], [0, 0, 0], [75974, -151127, -720655], [(2, 4000, 1341018)])), ([(8430, 5529452), (8400, 5152344)], [], [0, 0, 0], [80413, -147984, -710683], [(2, 4000, 933125)])), (2, 84, (0, 839, ([(8390, 6091024), (8400, 4294904)], [], [0, 0, 0], [178339, -89914, -628775], [(2, 4000, 1550190)]), ([(8430, 8775056), (8450, 1641307)], [], [0, 0, 0], [175768, -95937, -644656], [(2, 4000, 1571778)])), ([(8430, 6150760), (8400, 4242549)], [], [0, 0, 0], [180563, -92475, -634369], [(2, 4000, 1120566)])))), (0, 835, ([(8310, 2267680), (8350, 8066584)], [], [0, 0, 0], [185776, -81488, -603113], [(2, 4000, 1488181)]), ([(8430, 6332337), (8400, 4119562)], [], [0, 0, 0], [160717, -104591, -649540], [(2, 4000, 1485347)])))))), (2, 78, (0, 827, (1, 413, ('circle', [([(8250, 3747600), (8270, 3810198)], [((8000, 9000, 10000), 2963743)], [0, 0, 0], [185361, -101452, -733308], [(2, 4000, 1116213)]), ([(8270, 5182080), (8300, 1253316)], [((8000, 9000, 10000), 2976401)], [0, 0, 0], [582577, 111492, -451127], [(2, 4000, 1911263)]), ([], [((8000, 9000, 10000), 11865354)], [0, 0, 0], [-10546, -351178, -1368754], []), ([(8250, 8508815), (8200, 1195257)], [((8000, 9000, 10000), 368129)], [0, 0, 0], [268548, -29750, -526867], [(2, 4000, 1695315)])]), (2, 65, (0, 819, ([(8200, 6570576)], [((8000, 9000, 10000), 3774734)], [0, 0, 0], [270229, -66370, -711534], [(2, 4000, 1410394), (2, 5500, 214305)]), (1, 420, ('circle', [([(8270, 3769868), (8300, 3626765)], [((8000, 9000, 10000), 2977219)], [0, 0, 0], [243043, -72396, -701315], [(2, 4000, 1185673)]), ([(8300, 5295660)], [], [0, 0, 0], [1969299, 907639, 675372], [(2, 4000, 3361972)]), ([(8300, 223147)], [((8000, 9000, 10000), 11584466)], [0, 0, 0], [1398, -341520, -1343895], []), ([(8270, 9582513), (8300, 283062)], [], [0, 0, 0], [340845, 4026, -467026], [(2, 4000, 1833837)])]), (2, 58, (0, 823, ([(8250, 6519288)], [((8000, 9000, 10000), 3861882)], [0, 0, 0], [267396, -73632, -730269], [(2, 4000, 1364385), (2, 5500, 268744)]), (1, 423, ('circle', [([(8270, 201013), (8300, 7271976)], [((8000, 9000, 10000), 2858525)], [0, 0, 0], [257256, -64559, -689330], [(2, 4000, 1212507)]), ([(8300, 3660864)], [], [0, 0, 0], [2569492, 1231976, 1064956], [(2, 4000, 4024824)]), ([], [((8000, 9000, 10000), 11865354)], [0, 0, 0], [-11291, -351879, -1367257], []), ([(8270, 3142671), (8300, 6648466)], [], [0, 0, 0], [374016, 15512, -451954], [(2, 4000, 1894842)])]), (2, 55, (0, 825, ([(8300, 5695981)], [((8000, 9000, 10000), 4854663)], [0, 0, 0], [243831, -103826, -812775], [(2, 4000, 1083333), (2, 5500, 484545)]), ('circle', [([(8270, 131881), (8300, 9407211)], [], [0, 0, 0], [456828, 80790, -397086], [(2, 4000, 966545), (2, 5500, 350014)]), ([(8300, 69725)], [], [0, 0, 0], [3884403, 1933376, 1936053], [(2, 4000, 2238148), (2, 5500, 3039573)]), ([(8300, 2044777)], [((8000, 9000, 10000), 9023999)], [0, 0, 0], [194107, -209153, -1074853], []), ([(8300, 9654370)], [], [0, 0, 0], [427208, 40154, -419895], [(2, 4000, 1973842)])])), (0, 825, (1, 425, ('circle', [([(8250, 2484384), (8300, 7053825)], [], [0, 0, 0], [454567, 80554, -393890], [(2, 4000, 998090), (2, 5500, 315019)]), ([(8300, 88203)], [], [0, 0, 0], [3878972, 1928968, 1930949], [(2, 4000, 1597046), (2, 5500, 3681632)]), ([(8300, 2194522)], [((8000, 9000, 10000), 8857644)], [0, 0, 0], [195131, -206385, -1065313], []), ([(8250, 2679457), (8300, 6971697)], [], [0, 0, 0], [424531, 42337, -416761], [(2, 4000, 1961113)])]), (2, 56, ([(8300, 5936885)], [((8000, 9000, 10000), 4568881)], [0, 0, 0], [251316, -95976, -792023], [(2, 4000, 1126525), (2, 5500, 460086)]), (0, 824, ([(8250, 6833063)], [((8000, 9000, 10000), 3373940)], [0, 0, 0], [315830, -41856, -670426], [(2, 4000, 1202102), (2, 5500, 474787)]), ('circle', [([(8250, 1645537), (8300, 7899132)], [], [0, 0, 0], [453475, 79238, -396694], [(2, 4000, 1006269), (2, 5500, 314846)]), ([(8300, 81705)], [], [0, 0, 0], [3888212, 1932501, 1923229], [(2, 4000, 1644643), (2, 5500, 3644619)]), ([(8250, 1143440), (8300, 8055408)], [], [0, 0, 0], [598007, 121534, -305931], []), ([(8300, 9631761)], [], [0, 0, 0], [434983, 45977, -415270], [(2, 4000, 1985779)])])))), ('circle', [([(8270, 131881), (8300, 9407211)], [], [0, 0, 0], [457046, 80355, -396883], [(2, 4000, 968025), (2, 5500, 350014)]), ([(8300, 81349)], [], [0, 0, 0], [3883709, 1928312, 1932511], [(2, 4000, 1666324), (2, 5500, 3623062)]), ([(8300, 9426263)], [], [0, 0, 0], [513009, 80610, -362818], []), ([(8300, 9654370)], [], [0, 0, 0], [426490, 41638, -420613], [(2, 4000, 1970976)])]))))), (0, 823, ([(8250, 7199508)], [((8000, 9000, 10000), 3024510)], [0, 0, 0], [298074, -45963, -662245], [(2, 4000, 1426301), (2, 5500, 259834)]), (1, 423, ('circle', [([(8270, 3012678), (8300, 6730641)], [], [0, 0, 0], [380388, 40331, -444415], [(2, 4000, 1256037)]), ([(8300, 4935196)], [], [0, 0, 0], [2112175, 980653, 749018], [(2, 4000, 3556109)]), ([(8270, 2123469), (8300, 7292756)], [], [0, 0, 0], [515811, 80242, -357218], []), ([(8270, 2932812), (8300, 6781129)], [], [0, 0, 0], [400831, 33471, -434555], [(2, 4000, 1931429)])]), (2, 61, (0, 825, (1, 425, ('circle', [([(8250, 2484384), (8300, 7053825)], [], [0, 0, 0], [454805, 80101, -393688], [(2, 4000, 1001706), (2, 5500, 315019)]), ([(8300, 99248)], [], [0, 0, 0], [3878346, 1924086, 1927619], [(2, 4000, 1112392), (2, 5500, 4177968)]), ([(8250, 1887867), (8300, 7304967)], [], [0, 0, 0], [599573, 121335, -302475], []), ([(8250, 2679457), (8300, 6971697)], [], [0, 0, 0], [423855, 43734, -417437], [(2, 4000, 1958844)])]), (2, 59, (0, 824, (1, 426, ('circle', [([(8250, 9493088)], [], [0, 0, 0], [463791, 88996, -375300], [(2, 4000, 1034164), (2, 5500, 301030)]), ([(8300, 88918)], [], [0, 0, 0], [3885684, 1931037, 1921366], [(2, 4000, 1434064), (2, 5500, 3853715)]), ([(8250, 9144409)], [], [0, 0, 0], [609378, 131167, -283202], []), ([(8250, 3636859), (8300, 6015641)], [], [0, 0, 0], [422842, 42734, -416544], [(2, 4000, 1955473)])]), ([(8250, 9495147)], [], [0, 0, 0], [468590, 84926, -377581], [(2, 4000, 1445982), (2, 5500, 492454)])), ('circle', [([(8250, 1645537), (8300, 7899132)], [], [0, 0, 0], [453715, 78855, -396559], [(2, 4000, 1016761), (2, 5500, 314846)]), ([(8300, 85365)], [], [0, 0, 0], [3888066, 1930751, 1922192], [(2, 4000, 1468037), (2, 5500, 3825131)]), ([(8250, 1143440), (8300, 8055408)], [], [0, 0, 0], [598516, 120482, -305422], []), ([(8300, 9671872)], [], [0, 0, 0], [419899, 38821, -425267], [(2, 4000, 1960942)])])), (0, 824, ([(8250, 9495147)], [], [0, 0, 0], [468592, 84702, -377359], [(2, 4000, 1445344), (2, 5500, 492454)]), ('circle', [([(8250, 1645537), (8300, 7899132)], [], [0, 0, 0], [453708, 78790, -396492], [(2, 4000, 1009391), (2, 5500, 314846)]), ([(8300, 92061)], [], [0, 0, 0], [3887673, 1927810, 1920168], [(2, 4000, 1154231), (2, 5500, 4146886)]), ([(8250, 1143440), (8300, 8055408)], [], [0, 0, 0], [598771, 119956, -305168], []), ([(8300, 9671872)], [], [0, 0, 0], [419451, 39747, -425715], [(2, 4000, 1959497)])])))), ('circle', [([(8270, 131881), (8300, 9407211)], [], [0, 0, 0], [457285, 79899, -396680], [(2, 4000, 971576), (2, 5500, 350014)]), ([(8300, 91693)], [], [0, 0, 0], [3883166, 1923651, 1929434], [(2, 4000, 1176612), (2, 5500, 4124635)]), ([(8300, 9187778)], [], [0, 0, 0], [603817, 122084, -303403], []), ([(8300, 9654370)], [], [0, 0, 0], [425810, 43044, -421293], [(2, 4000, 1968678)])])), (0, 825, (1, 425, ('circle', [([(8250, 2484384), (8300, 7053825)], [], [0, 0, 0], [454957, 79737, -393490], [(2, 4000, 997079), (2, 5500, 315019)]), ([(8300, 113852)], [], [0, 0, 0], [3877506, 1917655, 1923203], [(2, 4000, 662320), (2, 5500, 4659878)]), ([(8250, 1887867), (8300, 7304967)], [], [0, 0, 0], [600336, 119757, -301712], []), ([(8250, 2679457), (8300, 6971697)], [], [0, 0, 0], [423024, 45452, -418268], [(2, 4000, 1863770), (2, 5500, 83477)])]), ([(8250, 2431745), (8300, 7132855)], [], [0, 0, 0], [451176, 70898, -401988], [(2, 4000, 1443751), (2, 5500, 484542)])), ('circle', [([(8270, 131881), (8300, 9407211)], [], [0, 0, 0], [457438, 79531, -396479], [(2, 4000, 966825), (2, 5500, 350014)]), ([(8300, 103447)], [], [0, 0, 0], [3882512, 1918432, 1925901], [(2, 5500, 5241702)]), ([(8300, 9187778)], [], [0, 0, 0], [604584, 120499, -302636], []), ([(8270, 358758), (8300, 9293952)], [], [0, 0, 0], [425342, 45096, -421486], [(2, 4000, 1871502), (2, 5500, 85679)])])))))))), (0, 819, ([(8200, 7449572)], [((8000, 9000, 10000), 2758949)], [0, 0, 0], [286760, -43376, -641063], [(2, 4000, 1573115), (2, 5500, 97082)]), (1, 420, ('circle', [([(8270, 9811912), (8300, 109084)], [], [0, 0, 0], [311365, 5076, -483008], [(2, 4000, 1126443)]), ([(8300, 6391595)], [], [0, 0, 0], [1580578, 690580, 399948], [(2, 4000, 3012357)]), ([(8270, 7615096), (8300, 1775171)], [], [0, 0, 0], [522575, 80367, -343300], []), ([(8270, 9433419), (8300, 396137)], [], [0, 0, 0], [351693, 15539, -460277], [(2, 4000, 1841693)])]), (2, 71, (0, 823, ([(8250, 9573335)], [], [0, 0, 0], [439692, 68956, -395589], [(2, 4000, 1642039), (2, 5500, 280907)]), (1, 423, ('circle', [([(8270, 3012678), (8300, 6730641)], [], [0, 0, 0], [380953, 39310, -443988], [(2, 4000, 1269712)]), ([(8300, 5572315)], [], [0, 0, 0], [1884540, 854090, 590971], [(2, 4000, 3347790)]), ([(8270, 1482925), (8300, 7697678)], [], [0, 0, 0], [607005, 118710, -297553], []), ([(8270, 2736426), (8300, 6905274)], [], [0, 0, 0], [426217, 49674, -417981], [(2, 4000, 1703608), (2, 5500, 226958)])]), ([(8270, 2313118), (8300, 7269158)], [], [0, 0, 0], [445926, 66836, -406896], [(2, 4000, 1473048), (2, 5500, 452830)]))), ([(8270, 7443779), (8300, 2103150)], [], [0, 0, 0], [455621, 72220, -393563], [(2, 4000, 1380096), (2, 5500, 533898)])))))), (1, 413, (2, 65, (0, 835, ('circle', [([(8350, 6146774), (8375, 1429973)], [((8000, 9000, 10000), 3009420)], [0, 0, 0], [178740, -113989, -766117], [(2, 4000, 1124514)]), ([(8375, 4038590)], [((8000, 9000, 10000), 7025170)], [0, 0, 0], [125115, -192703, -1017799], [(2, 4000, 1361997)]), ([(8375, 805629)], [((8000, 9000, 10000), 11036079)], [0, 0, 0], [-27959, -348865, -1334582], []), ([(8310, 1473247), (8350, 8726691)], [], [0, 0, 0], [236209, -60624, -566550], [(2, 4000, 1717547)])]), (1, 406, ('circle', [([(8430, 6664927), (8400, 1111607)], [((8000, 9000, 10000), 3025272)], [0, 0, 0], [113527, -155765, -832523], [(2, 4000, 1047288)]), ([(8450, 5564241)], [((8000, 9000, 10000), 3158069)], [0, 0, 0], [843984, 246781, -293461], [(2, 4000, 2151429)]), ([(8450, 261349)], [((8000, 9000, 10000), 11886810)], [0, 0, 0], [-114610, -403537, -1439656], []), ([(8430, 6504404), (8400, 3785444)], [], [0, 0, 0], [219757, -77706, -605294], [(2, 4000, 1733132)])]), ('circle', [([(8430, 6989607), (8400, 813275)], [((8000, 9000, 10000), 2994600)], [0, 0, 0], [114133, -155203, -830199], [(2, 4000, 1041804)]), ([(8450, 4851708)], [((8000, 9000, 10000), 2753052)], [0, 0, 0], [1230933, 463216, 1746], [(2, 4000, 2554710)]), ([(8450, 551998)], [((8000, 9000, 10000), 11280300)], [0, 0, 0], [-16852, -347595, -1339346], []), ([(8430, 7406931), (8400, 2886193)], [], [0, 0, 0], [219571, -79100, -606377], [(2, 4000, 1733614)])]))), (0, 835, (1, 406, ('circle', [([(8310, 1113772), (8350, 8354534)], [((8000, 9000, 10000), 887815)], [0, 0, 0], [198226, -77086, -637552], [(2, 4000, 1076679)]), ([(8375, 6155721)], [((8000, 9000, 10000), 2634946)], [0, 0, 0], [800947, 230825, -289413], [(2, 4000, 2129694)]), ([(8375, 3656929)], [((8000, 9000, 10000), 7496053)], [0, 0, 0], [119573, -229507, -1047723], []), ([(8310, 1708760), (8350, 8539301)], [], [0, 0, 0], [216651, -64935, -581220], [(2, 4000, 1624263)])]), ('circle', [([(8310, 1226841), (8350, 8958263)], [], [0, 0, 0], [233467, -47241, -565127], [(2, 4000, 1087530)]), ([(8375, 6714375)], [], [0, 0, 0], [1463557, 625403, 322784], [(2, 4000, 2866302)]), ([(8375, 5213220)], [((8000, 9000, 10000), 5563843)], [0, 0, 0], [199780, -164440, -890730], []), ([(8310, 1451122), (8350, 8635096)], [], [0, 0, 0], [274433, -34135, -539684], [(2, 4000, 1767086)])])), (1, 406, ('circle', [([(8430, 6892779), (8400, 3467458)], [], [0, 0, 0], [187252, -81349, -625626], [(2, 4000, 1040185)]), ([(8430, 3986699), (8450, 2643570)], [((8000, 9000, 10000), 2741231)], [0, 0, 0], [608902, 117719, -451269], [(2, 4000, 1969070)]), ([(8430, 2604191), (8450, 2679044)], [((8000, 9000, 10000), 5724154)], [0, 0, 0], [127349, -206820, -961088], []), ([(8430, 6787145), (8400, 3558959)], [], [0, 0, 0], [197987, -84214, -622117], [(2, 4000, 1633931)])]), ('circle', [([(8430, 7020771), (8400, 3218214)], [], [0, 0, 0], [230072, -57922, -594379], [(2, 4000, 1106532)]), ([(8450, 6738798)], [], [0, 0, 0], [1464307, 619784, 308062], [(2, 4000, 2885011)]), ([(8430, 7355713), (8400, 2565973)], [], [0, 0, 0], [357455, -19376, -505648], []), ([(8430, 7079377), (8400, 3104090)], [], [0, 0, 0], [256012, -53397, -580195], [(2, 4000, 1781203)])])))), (2, 65, (0, 835, ('circle', [([(8350, 8987109)], [((8000, 9000, 10000), 1227994)], [0, 0, 0], [257787, -46814, -613971], [(2, 4000, 1111983)]), ([(8375, 5166916)], [((8000, 9000, 10000), 3150879)], [0, 0, 0], [997696, 324596, -199689], [(2, 4000, 2334609)]), ([(8375, 2885090)], [((8000, 9000, 10000), 8189556)], [0, 0, 0], [168510, -212126, -1050958], []), ([(8310, 963324), (8350, 9081811)], [], [0, 0, 0], [292467, -31740, -527270], [(2, 4000, 1800853)])]), (1, 420, ('circle', [([(8430, 7541424), (8400, 144171)], [((8000, 9000, 10000), 2878237)], [0, 0, 0], [193938, -109882, -767457], [(2, 4000, 1112363)]), ([(8450, 5312849)], [], [0, 0, 0], [1977359, 901956, 659314], [(2, 4000, 3399874)]), ([(8450, 551998)], [((8000, 9000, 10000), 11280300)], [0, 0, 0], [-17264, -348007, -1338494], []), ([(8430, 7647415), (8400, 2493954)], [], [0, 0, 0], [274063, -50480, -567500], [(2, 4000, 1813454)])]), ('circle', [([(8430, 8277309), (8400, 1747081)], [], [0, 0, 0], [305908, -13581, -541982], [(2, 4000, 1146452)]), ([(8450, 5132449)], [], [0, 0, 0], [2058071, 939010, 686460], [(2, 4000, 3488973)]), ([(8450, 4758852)], [((8000, 9000, 10000), 6105918)], [0, 0, 0], [189973, -177061, -938698], []), ([(8430, 8331741), (8400, 1640483)], [], [0, 0, 0], [335848, -18142, -525641], [(2, 4000, 1906146)])]))), ('circle', [([(8375, 2941368), (8400, 7177975)], [], [0, 0, 0], [265128, -34782, -556331], [(2, 4000, 1097224)]), ([(8430, 7052245)], [], [0, 0, 0], [1368443, 556793, 214986], [(2, 4000, 2805902)]), ([(8375, 1128888), (8400, 8526448)], [], [0, 0, 0], [449538, 29075, -432016], []), ([(8375, 2855128), (8400, 7242137)], [], [0, 0, 0], [280513, -38228, -550533], [(2, 4000, 1801825)])])))), (0, 827, (1, 413, (2, 91, (0, 819, ([(8190, 5780894), (8200, 3999057)], [((8000, 9000, 10000), 191635)], [0, 0, 0], [288977, -8485, -487687], [(2, 4000, 1660172)]), (1, 406, (2, 84, (0, 823, ([(8250, 6710915), (8230, 3263936)], [], [0, 0, 0], [292194, -9976, -492027], [(2, 4000, 1718339)]), ([(8270, 5909951), (8300, 4199694)], [], [0, 0, 0], [252557, -36276, -534466], [(2, 4000, 1651507)])), ([(8250, 1926937), (8270, 8153597)], [], [0, 0, 0], [259550, -31417, -522916], [(2, 4000, 1635847)])), (2, 84, (0, 823, ([(8250, 7519438), (8230, 2457837)], [], [0, 0, 0], [291782, -10341, -493206], [(2, 4000, 1718258)]), ([(8270, 5028694), (8300, 4977631)], [], [0, 0, 0], [289749, -16283, -508581], [(2, 4000, 1743522)])), ([(8250, 902339), (8270, 9079033)], [], [0, 0, 0], [295245, -12175, -498129], [(2, 4000, 1275250)])))), (0, 819, ([(8190, 6389911), (8200, 3540445)], [], [0, 0, 0], [298117, -2406, -469786], [(2, 4000, 1637900)]), ([(8250, 1837067), (8270, 8213452)], [], [0, 0, 0], [270555, -26346, -514880], [(2, 4000, 1628195)]))), (2, 91, (0, 819, ([(8190, 239289), (8200, 9388946)], [], [0, 0, 0], [408749, 56979, -396854], [(2, 4000, 1877441)]), ([(8270, 9553118), (8300, 305356)], [], [0, 0, 0], [340179, 12132, -468535], [(2, 4000, 1817716)])), ([(8250, 8611690), (8270, 895664)], [], [0, 0, 0], [464791, 76443, -375132], [(2, 4000, 1346252), (2, 5500, 547991)]))), (1, 413, (2, 91, (0, 835, (1, 406, (2, 84, (0, 831, ([(8310, 7270411), (8350, 2896780)], [], [0, 0, 0], [240291, -47642, -557100], [(2, 4000, 1649918)]), ([(8350, 6461780), (8375, 3787203)], [], [0, 0, 0], [219321, -63555, -585986], [(2, 4000, 1625935)])), ([(8310, 1708760), (8350, 8539301)], [], [0, 0, 0], [216307, -64223, -581564], [(2, 4000, 1589259)])), (2, 84, (0, 831, ([(8310, 6656400), (8350, 3457702)], [], [0, 0, 0], [259635, -37398, -544001], [(2, 4000, 1698017)]), ([(8350, 6174211), (8375, 3979366)], [], [0, 0, 0], [253239, -45163, -561583], [(2, 4000, 1708717)])), ([(8310, 1520798), (8350, 8609189)], [], [0, 0, 0], [258366, -41518, -551391], [(2, 4000, 1481164)]))), (1, 406, (2, 84, (0, 839, ([(8390, 4297507), (8400, 6002722)], [], [0, 0, 0], [208933, -73550, -606813], [(2, 4000, 1627094)]), ([(8430, 8001479), (8450, 2417104)], [], [0, 0, 0], [175209, -96460, -645353], [(2, 4000, 1571720)])), ([(8430, 6854666), (8400, 3541675)], [], [0, 0, 0], [179878, -93111, -635483], [(2, 4000, 1120148)])), (2, 84, (0, 839, ([(8390, 3859763), (8400, 6353849)], [], [0, 0, 0], [239642, -56892, -584533], [(2, 4000, 1702300)]), ([(8430, 7503823), (8450, 2767515)], [], [0, 0, 0], [227415, -68194, -607422], [(2, 4000, 1700647)])), ([(8430, 7009392), (8400, 3240373)], [], [0, 0, 0], [231901, -64938, -597814], [(2, 4000, 1215032)])))), (0, 835, ([(8310, 1239072), (8350, 8979684)], [], [0, 0, 0], [227379, -59372, -573945], [(2, 4000, 1584145)]), ([(8430, 7449387), (8400, 2880733)], [], [0, 0, 0], [204005, -81206, -618286], [(2, 4000, 1582049)]))), (2, 91, (0, 835, (1, 420, (2, 84, (0, 831, ([(8310, 5932601), (8350, 4104770)], [], [0, 0, 0], [287470, -22468, -525081], [(2, 4000, 1768104)]), ([(8350, 5146659), (8375, 4913169)], [], [0, 0, 0], [287090, -26950, -538278], [(2, 4000, 1788751)])), ([(8310, 948861), (8350, 9087167)], [], [0, 0, 0], [292280, -23129, -528157], [(2, 4000, 1297892)])), ([(8350, 9646671), (8375, 38950)], [], [0, 0, 0], [420729, 44187, -442181], [(2, 4000, 1482850), (2, 5500, 423376)])), (1, 420, (2, 84, (0, 839, ([(8390, 1679940), (8400, 8402379)], [], [0, 0, 0], [286742, -31435, -551532], [(2, 4000, 1806950)]), ([(8430, 6095537), (8450, 4014032)], [], [0, 0, 0], [285361, -36900, -566597], [(2, 4000, 1825375)])), ([(8430, 7704174), (8400, 2383094)], [], [0, 0, 0], [290164, -33445, -556923], [(2, 4000, 1321366)])), ([(8430, 8557440), (8400, 1198478)], [], [0, 0, 0], [411277, 30057, -475114], [(2, 4000, 1481355), (2, 5500, 447552)]))), (0, 835, ([(8310, 948861), (8350, 9087167)], [], [0, 0, 0], [292617, -23826, -527819], [(2, 4000, 1729597)]), ([(8430, 7704174), (8400, 2383094)], [], [0, 0, 0], [290504, -34148, -556583], [(2, 4000, 1776169)]))))))), (1, 400, (2, 78, (0, 859, (1, 386, (2, 65, ([(8600, 2134441)], [((8000, 9000, 10000), 10450567)], [0, 0, 0], [-305167, -472193, -1531327], [(2, 4000, 768641)]), (0, 851, ([(8500, 6571318), (8470, 551769)], [((8000, 9000, 10000), 4387333)], [0, 0, 0], [-84163, -287820, -1072571], [(2, 4000, 1119491)]), ([(8550, 4426786), (8590, 4034123)], [((8000, 9000, 10000), 3006755)], [0, 0, 0], [-90222, -285564, -1034387], [(2, 4000, 1119454)]))), (2, 65, ('circle', [([(8510, 2273877), (8550, 5893756)], [((8000, 9000, 10000), 3048975)], [0, 0, 0], [-13630, -236593, -958048], [(2, 4000, 890392)]), ([(8590, 2242972), (8550, 950307)], [((8000, 9000, 10000), 8340922)], [0, 0, 0], [4852, -278869, -1189624], [(2, 4000, 1186276)]), ([(8600, 1842608)], [((8000, 9000, 10000), 10101786)], [0, 0, 0], [-84688, -370046, -1339198], []), ([(8510, 4797210), (8550, 5809295)], [], [0, 0, 0], [130939, -139032, -709694], [(2, 4000, 1587559)])]), (0, 851, (1, 393, (2, 71, ([(8510, 4290278)], [((8000, 9000, 10000), 7824153)], [0, 0, 0], [-209944, -391195, -1329060], [(2, 4000, 918318)]), (0, 847, ([(8470, 9528221)], [((8000, 9000, 10000), 1467750)], [0, 0, 0], [18618, -200965, -848529], [(2, 4000, 1278241)]), ([(8500, 2149237), (8510, 8621950)], [], [0, 0, 0], [68367, -163621, -754886], [(2, 4000, 1386130)]))), (2, 71, ('circle', [([(8500, 8833661), (8470, 1699040)], [], [0, 0, 0], [142293, -114507, -686203], [(2, 4000, 975399)]), ([(8500, 653662), (8510, 4575801)], [((8000, 9000, 10000), 5933926)], [0, 0, 0], [71918, -215583, -1021813], [(2, 4000, 1345339)]), ([(8510, 5003490)], [((8000, 9000, 10000), 6310684)], [0, 0, 0], [39943, -262179, -1064981], []), ([(8500, 8833661), (8470, 1699040)], [], [0, 0, 0], [149173, -121696, -685914], [(2, 4000, 1589100)])]), (0, 847, (1, 396, ([(8450, 47488), (8470, 10520767)], [], [0, 0, 0], [130371, -124390, -692917], [(2, 4000, 1507411)]), ('circle', [([(8500, 499681), (8470, 9987045)], [], [0, 0, 0], [154094, -105947, -669644], [(2, 4000, 979369)]), ([(8500, 210231), (8470, 10213809)], [], [0, 0, 0], [180457, -96665, -654761], [(2, 4000, 1628399)]), ([(8500, 653505), (8470, 9529905)], [], [0, 0, 0], [274753, -70711, -582120], []), ([(8500, 554663), (8470, 9901884)], [], [0, 0, 0], [170573, -105290, -662464], [(2, 4000, 1603860)])])), ([(8500, 512640), (8510, 10087436)], [], [0, 0, 0], [127416, -130736, -709208], [(2, 4000, 1528704)])))), (1, 393, ([(8550, 3943976), (8590, 4376388)], [((8000, 9000, 10000), 2990740)], [0, 0, 0], [-37688, -256007, -990555], [(2, 4000, 1239490)]), (2, 71, (0, 855, ('circle', [([(8530, 1025966), (8550, 9717199)], [], [0, 0, 0], [80692, -154728, -753656], [(2, 4000, 898228)]), ([(8550, 7746755)], [((8000, 9000, 10000), 3154312)], [0, 0, 0], [103292, -176147, -881706], [(2, 4000, 1506911)]), ([(8550, 5893043)], [((8000, 9000, 10000), 5236796)], [0, 0, 0], [83001, -231117, -990881], []), ([(8530, 774192), (8550, 9809394)], [], [0, 0, 0], [142959, -131293, -711062], [(2, 4000, 1611997)])]), ([(8570, 1447608), (8590, 9231157)], [], [0, 0, 0], [115770, -145147, -746420], [(2, 4000, 1576354)])), (0, 855, ([(8530, 875657), (8550, 9772239)], [], [0, 0, 0], [118880, -140103, -729771], [(2, 4000, 1535100)]), ([(8570, 1700268), (8590, 9138562)], [], [0, 0, 0], [60971, -176970, -788540], [(2, 4000, 1424701)]))))))), (1, 386, ([(8670, 6305295), (8700, 2252227)], [((8000, 9000, 10000), 3075049)], [0, 0, 0], [-128402, -317923, -1096441], [(2, 4000, 1092567)]), (2, 65, (0, 867, ('circle', [([(8630, 477924), (8650, 7852123)], [((8000, 9000, 10000), 2944525)], [0, 0, 0], [-18014, -247376, -989567], [(2, 4000, 915813)]), ([(8670, 745597), (8650, 4223725)], [((8000, 9000, 10000), 6440806)], [0, 0, 0], [12394, -262591, -1113691], [(2, 4000, 1293023)]), ([(8670, 905453), (8650, 522649)], [((8000, 9000, 10000), 10789361)], [0, 0, 0], [-163508, -418728, -1431261], []), ([(8630, 2279379), (8650, 8454986)], [], [0, 0, 0], [111340, -163004, -769047], [(2, 4000, 1622082)])]), ([(8750, 2241223), (8710, 5459876)], [((8000, 9000, 10000), 3800684)], [0, 0, 0], [-63609, -290320, -1083667], [(2, 4000, 1303911)])), (0, 867, ([(8630, 790264), (8650, 10020799)], [], [0, 0, 0], [82400, -170977, -793595], [(2, 4000, 1521238)]), ([(8750, 3854695), (8710, 7091484)], [], [0, 0, 0], [51651, -197079, -845434], [(2, 4000, 1499738)]))))), (0, 859, (1, 386, (2, 91, (0, 851, ([(8500, 7493796), (8470, 3251684)], [], [0, 0, 0], [73941, -159761, -743662], [(2, 4000, 1365462)]), ([(8550, 6584153), (8590, 4508657)], [], [0, 0, 0], [-28337, -226772, -853676], [(2, 4000, 1196209)])), ([(8510, 6214314), (8550, 4819856)], [], [0, 0, 0], [-16822, -217857, -826910], [(2, 4000, 1184231)])), (2, 91, (0, 851, ([(8500, 8795723), (8470, 1783017)], [], [0, 0, 0], [131802, -127804, -699365], [(2, 4000, 1500325)]), ([(8550, 5115263), (8590, 5562860)], [], [0, 0, 0], [113055, -147228, -741130], [(2, 4000, 1223494)])), (0, 851, ([(8500, 8805962), (8470, 1760353)], [], [0, 0, 0], [136851, -126915, -695361], [(2, 4000, 1484439)]), ([(8550, 5332790), (8590, 5481111)], [], [0, 0, 0], [66714, -174766, -776477], [(2, 4000, 1381118)])))), (1, 386, ([(8670, 8312041), (8700, 2893610)], [], [0, 0, 0], [-44843, -249368, -905289], [(2, 4000, 1220102)]), ([(8670, 6008576), (8700, 4914187)], [], [0, 0, 0], [51077, -195028, -828039], [(2, 4000, 1423109)])))), (2, 78, (0, 859, (1, 413, (2, 65, (0, 851, (1, 406, ('circle', [([(8500, 7841712), (8510, 181248)], [((8000, 9000, 10000), 3000224)], [0, 0, 0], [46611, -198775, -900604], [(2, 4000, 958963)]), ([(8510, 5552597), (8550, 653957)], [((8000, 9000, 10000), 3238456)], [0, 0, 0], [603045, 105771, -492593], [(2, 4000, 1948807)]), ([(8550, 1190450)], [((8000, 9000, 10000), 10695459)], [0, 0, 0], [-50539, -358430, -1337928], []), ([(8500, 8956634), (8470, 1426843)], [], [0, 0, 0], [202861, -96170, -645234], [(2, 4000, 1747803)])]), ('circle', [([(8500, 8086157), (8510, 815439)], [((8000, 9000, 10000), 1694075)], [0, 0, 0], [163645, -120284, -752357], [(2, 4000, 1093434)]), ([(8510, 2355658), (8550, 3085166)], [((8000, 9000, 10000), 3175705)], [0, 0, 0], [896511, 266760, -280884], [(2, 4000, 2232517)]), ([(8550, 1190450)], [((8000, 9000, 10000), 10695459)], [0, 0, 0], [-50938, -358830, -1337102], []), ([(8500, 9683979), (8470, 702076)], [], [0, 0, 0], [202852, -97408, -646091], [(2, 4000, 1748231)])])), (1, 406, ('circle', [([(8550, 3145058), (8590, 4953820)], [((8000, 9000, 10000), 2945406)], [0, 0, 0], [49666, -203282, -916126], [(2, 4000, 997264)]), ([(8550, 848023), (8590, 5503016)], [((8000, 9000, 10000), 3350001)], [0, 0, 0], [525518, 56082, -571231], [(2, 4000, 1890460)]), ([(8600, 1842608)], [((8000, 9000, 10000), 10101786)], [0, 0, 0], [-85037, -370396, -1338476], []), ([(8550, 4797855), (8590, 5682145)], [], [0, 0, 0], [184832, -115107, -685899], [(2, 4000, 1759262)])]), ('circle', [([(8550, 4168934), (8590, 6352891)], [], [0, 0, 0], [161522, -110941, -700211], [(2, 4000, 1042324)]), ([(8590, 5931491)], [((8000, 9000, 10000), 3323536)], [0, 0, 0], [684459, 142576, -458037], [(2, 4000, 2051836)]), ([(8625, 942511)], [((8000, 9000, 10000), 10932472)], [0, 0, 0], [-39562, -356818, -1341689], []), ([(8550, 4461410), (8590, 6012166)], [], [0, 0, 0], [187820, -114593, -684269], [(2, 4000, 1763568)])]))), (0, 851, (1, 406, (2, 71, ('circle', [([(8500, 9339836), (8470, 1157244)], [], [0, 0, 0], [154894, -107673, -676994], [(2, 4000, 995177)]), ([(8510, 7952199), (8550, 11257)], [], [0, 0, 0], [1037342, 380193, -10037], [(2, 4000, 2473458)]), ([(8510, 5191247)], [((8000, 9000, 10000), 5910942)], [0, 0, 0], [105723, -224653, -997830], []), ([(8500, 8941441), (8470, 1460472)], [], [0, 0, 0], [195147, -97187, -651248], [(2, 4000, 1705222)])]), ('circle', [([(8500, 9339836), (8470, 1157244)], [], [0, 0, 0], [155232, -108422, -676609], [(2, 4000, 989982)]), ([(8500, 3842099), (8510, 4779223)], [], [0, 0, 0], [811712, 250749, -183902], [(2, 4000, 2284234)]), ([(8500, 9300792), (8470, 665055)], [], [0, 0, 0], [358605, -32447, -529296], []), ([(8500, 8926850), (8470, 1492769)], [], [0, 0, 0], [188060, -98722, -656803], [(2, 4000, 1665175)])])), ('circle', [([(8500, 9949433), (8470, 463493)], [], [0, 0, 0], [185038, -91682, -655458], [(2, 4000, 1062207)]), ([(8510, 5641792), (8550, 1843785)], [], [0, 0, 0], [1213008, 473497, 105215], [(2, 4000, 2650029)]), ([(8500, 9773316), (8470, 194624)], [], [0, 0, 0], [357210, -29175, -532793], []), ([(8500, 9880433), (8470, 525508)], [], [0, 0, 0], [193580, -96370, -653690], [(2, 4000, 1680268)])])), (1, 406, (2, 71, ('circle', [([(8550, 4636561), (8590, 5946631)], [], [0, 0, 0], [140510, -124344, -715199], [(2, 4000, 997453)]), ([(8550, 819951), (8590, 7177080)], [], [0, 0, 0], [1036791, 373158, -29427], [(2, 4000, 2492766)]), ([(8550, 4409301), (8590, 5828167)], [], [0, 0, 0], [275255, -79554, -617154], []), ([(8550, 4844316), (8590, 5664685)], [], [0, 0, 0], [173490, -118105, -694798], [(2, 4000, 1708774)])]), ('circle', [([(8550, 4636561), (8590, 5946631)], [], [0, 0, 0], [140852, -125101, -714810], [(2, 4000, 992135)]), ([(8550, 2602586), (8590, 6507148)], [], [0, 0, 0], [655051, 156011, -325220], [(2, 4000, 2168528)]), ([(8550, 4409301), (8590, 5828167)], [], [0, 0, 0], [276654, -82447, -615755], []), ([(8550, 4636561), (8590, 5946631)], [], [0, 0, 0], [146923, -130379, -715553], [(2, 4000, 1619924)])])), ('circle', [([(8550, 4168934), (8590, 6352891)], [], [0, 0, 0], [162431, -112731, -699386], [(2, 4000, 1051729)]), ([(8590, 6189332), (8600, 1322700)], [], [0, 0, 0], [1213794, 467857, 88818], [(2, 4000, 2668491)]), ([(8550, 3721227), (8590, 6289117)], [], [0, 0, 0], [357991, -38214, -558631], []), ([(8550, 4436489), (8590, 6021491)], [], [0, 0, 0], [190890, -106662, -682568], [(2, 4000, 1728033)])])))), (2, 65, (0, 851, (1, 420, ('circle', [([(8500, 10054178), (8470, 230099)], [], [0, 0, 0], [228599, -64155, -623068], [(2, 4000, 1062357)]), ([(8550, 5570783)], [], [0, 0, 0], [1896069, 850970, 584249], [(2, 4000, 3304082)]), ([(8510, 202519), (8550, 2636479)], [((8000, 9000, 10000), 8439068)], [0, 0, 0], [110773, -250671, -1118190], []), ([(8500, 10118118), (8470, 87627)], [], [0, 0, 0], [267549, -63412, -599829], [(2, 4000, 1844401)])]), ('circle', [([(8500, 8283056), (8510, 1790584)], [], [0, 0, 0], [304472, -23277, -570457], [(2, 4000, 1165877)]), ([(8550, 5143347)], [], [0, 0, 0], [2063667, 935833, 675339], [(2, 4000, 3512767)]), ([(8510, 6186532)], [((8000, 9000, 10000), 4340412)], [0, 0, 0], [271495, -118162, -807455], []), ([(8500, 8988923), (8510, 1206438)], [], [0, 0, 0], [271903, -61632, -597640], [(2, 4000, 1850055)])])), (1, 420, ('circle', [([(8550, 3872170), (8590, 6463423)], [], [0, 0, 0], [226180, -74137, -651944], [(2, 4000, 1080585)]), ([(8625, 5877923)], [], [0, 0, 0], [1796485, 790018, 497867], [(2, 4000, 3230851)]), ([(8550, 662038), (8590, 4013254)], [((8000, 9000, 10000), 6434870)], [0, 0, 0], [122510, -223107, -1022471], []), ([(8550, 3788833), (8590, 6652017)], [], [0, 0, 0], [200305, -109103, -675959], [(2, 4000, 1784123)])]), ('circle', [([(8550, 3518141), (8590, 6819457)], [], [0, 0, 0], [225892, -74390, -653024], [(2, 4000, 1080397)]), ([(8625, 5152293)], [], [0, 0, 0], [2067317, 933174, 667208], [(2, 4000, 3529884)]), ([(8550, 3004608), (8590, 7009947)], [], [0, 0, 0], [355086, -31144, -566048], []), ([(8550, 3368526), (8590, 6874955)], [], [0, 0, 0], [270878, -71301, -625657], [(2, 4000, 1886749)])]))), (0, 851, ('circle', [([(8500, 9780128), (8510, 505855)], [], [0, 0, 0], [229176, -66331, -622896], [(2, 4000, 1076273)]), ([(8510, 7050358), (8550, 986137)], [], [0, 0, 0], [1032880, 364882, -48949], [(2, 4000, 2533219)]), ([(8500, 7706572), (8510, 2030007)], [], [0, 0, 0], [443107, 13142, -475020], []), ([(8500, 10099304), (8470, 129549)], [], [0, 0, 0], [257131, -63316, -607939], [(2, 4000, 1822911)])]), (1, 420, ('circle', [([(8550, 3872170), (8590, 6463423)], [], [0, 0, 0], [227152, -75988, -651120], [(2, 4000, 1095351)]), ([(8625, 1724387), (8600, 4944859)], [], [0, 0, 0], [1519468, 633530, 295029], [(2, 4000, 2987363)]), ([(8550, 3357291), (8590, 6655192)], [], [0, 0, 0], [358185, -37966, -560838], []), ([(8550, 3930318), (8590, 6441765)], [], [0, 0, 0], [222094, -90872, -660520], [(2, 4000, 1809118)])]), ('circle', [([(8550, 3518141), (8590, 6819457)], [], [0, 0, 0], [226863, -76241, -652200], [(2, 4000, 1095147)]), ([(8625, 3301242), (8600, 3238639)], [], [0, 0, 0], [1578369, 660068, 313504], [(2, 4000, 3058893)]), ([(8550, 2623899), (8590, 7151168)], [], [0, 0, 0], [446445, 5609, -501824], []), ([(8550, 3368526), (8590, 6874955)], [], [0, 0, 0], [268408, -66194, -628127], [(2, 4000, 1876439)])]))))), (1, 413, (2, 65, (0, 867, (1, 406, ('circle', [([(8630, 122939), (8650, 10694451)], [], [0, 0, 0], [74626, -167849, -794101], [(2, 4000, 939162)]), ([(8670, 1928645), (8650, 5005637)], [((8000, 9000, 10000), 3239526)], [0, 0, 0], [369691, -36156, -703311], [(2, 4000, 1775643)]), ([(8670, 819100), (8650, 791178)], [((8000, 9000, 10000), 10325808)], [0, 0, 0], [-74741, -368737, -1343745], []), ([(8630, 258264), (8650, 10320159)], [], [0, 0, 0], [166787, -134276, -727856], [(2, 4000, 1772786)])]), ('circle', [([(8670, 683104), (8650, 9931390)], [], [0, 0, 0], [145116, -128658, -740634], [(2, 4000, 1042096)]), ([(8670, 3278456), (8650, 2986289)], [((8000, 9000, 10000), 3388629)], [0, 0, 0], [556147, 65119, -572563], [(2, 4000, 1951512)]), ([(8670, 220945), (8650, 1386542)], [((8000, 9000, 10000), 10327103)], [0, 0, 0], [-74818, -368843, -1342333], []), ([(8670, 369538), (8650, 10210367)], [], [0, 0, 0], [167027, -135287, -728312], [(2, 4000, 1772985)])])), ('circle', [([(8750, 4588784), (8710, 6185817)], [], [0, 0, 0], [105211, -159420, -798739], [(2, 4000, 1007379)]), ([(8750, 3056559), (8710, 5057944)], [((8000, 9000, 10000), 2919344)], [0, 0, 0], [79692, -203533, -937473], [(2, 4000, 1579071)]), ([(8700, 2276309)], [((8000, 9000, 10000), 9477760)], [0, 0, 0], [-27800, -337010, -1276037], []), ([(8750, 4013792), (8710, 6670317)], [], [0, 0, 0], [146136, -155524, -771000], [(2, 4000, 1775953)])])), (0, 867, (1, 406, (2, 71, ('circle', [([(8630, 122939), (8650, 10694451)], [], [0, 0, 0], [75317, -169425, -793272], [(2, 4000, 923829)]), ([(8670, 3532001), (8650, 5190247)], [], [0, 0, 0], [799263, 232140, -234017], [(2, 4000, 2306053)]), ([(8670, 360352), (8650, 9927281)], [], [0, 0, 0], [273886, -89818, -645873], []), ([(8670, 131591), (8650, 10566503)], [], [0, 0, 0], [124022, -154279, -761235], [(2, 4000, 1638866)])]), ([(8670, 92927), (8650, 10624372)], [], [0, 0, 0], [115392, -153950, -768246], [(2, 4000, 1600434)])), ('circle', [([(8670, 683104), (8650, 9931390)], [], [0, 0, 0], [146030, -130461, -739801], [(2, 4000, 1051119)]), ([(8670, 4963599), (8650, 3334418)], [], [0, 0, 0], [952454, 314614, -128587], [(2, 4000, 2460318)]), ([(8670, 954559), (8650, 9334765)], [], [0, 0, 0], [273964, -89703, -647455], []), ([(8670, 354207), (8650, 10233313)], [], [0, 0, 0], [161910, -131658, -732780], [(2, 4000, 1712997)])])), ([(8750, 4588784), (8710, 6185817)], [], [0, 0, 0], [111057, -164275, -799666], [(2, 4000, 1645670)]))), (2, 65, (0, 867, (1, 420, ('circle', [([(8670, 1725158), (8650, 8840916)], [], [0, 0, 0], [161473, -118567, -728162], [(2, 4000, 1014598)]), ([(8670, 5483492), (8700, 1468581)], [], [0, 0, 0], [1428521, 579850, 212327], [(2, 4000, 2893236)]), ([(8670, 1016667), (8650, 2565790)], [((8000, 9000, 10000), 7716085)], [0, 0, 0], [92170, -256193, -1110518], []), ([(8670, 1174640), (8650, 9341072)], [], [0, 0, 0], [190207, -123664, -711530], [(2, 4000, 1806863)])]), ('circle', [([(8670, 2074265), (8650, 8316209)], [], [0, 0, 0], [223484, -84467, -683083], [(2, 4000, 1098683)]), ([(8700, 5416033)], [], [0, 0, 0], [1981191, 881320, 593165], [(2, 4000, 3424421)]), ([(8670, 2735241), (8650, 7322765)], [], [0, 0, 0], [356033, -39991, -593102], []), ([(8670, 1946733), (8650, 8507889)], [], [0, 0, 0], [212427, -112294, -696016], [(2, 4000, 1841082)])])), (1, 420, ('circle', [([(8750, 4858002), (8710, 5799664)], [], [0, 0, 0], [144961, -136007, -767895], [(2, 4000, 1013484)]), ([(8750, 6859915), (8710, 113690)], [], [0, 0, 0], [1430285, 575259, 197858], [(2, 4000, 2910869)]), ([(8750, 1738097), (8710, 3882019)], [((8000, 9000, 10000), 5546181)], [0, 0, 0], [96071, -235629, -1028661], []), ([(8750, 4674143), (8710, 5957601)], [], [0, 0, 0], [165520, -146182, -757660], [(2, 4000, 1808978)])]), ('circle', [([(8750, 5036257), (8710, 5527090)], [], [0, 0, 0], [178312, -117744, -743669], [(2, 4000, 1058521)]), ([(8750, 2757919), (8800, 3011357)], [], [0, 0, 0], [1865418, 811447, 494815], [(2, 4000, 3337963)]), ([(8750, 5312901), (8710, 4784113)], [], [0, 0, 0], [358131, -47969, -618603], []), ([(8750, 5036257), (8710, 5527090)], [], [0, 0, 0], [190018, -133327, -740037], [(2, 4000, 1845288)])]))), (0, 867, (1, 420, ('circle', [([(8670, 1725158), (8650, 8840916)], [], [0, 0, 0], [162411, -120393, -727332], [(2, 4000, 1025380)]), ([(8670, 4976894), (8700, 1856386)], [], [0, 0, 0], [1470859, 601234, 244065], [(2, 4000, 2929277)]), ([(8670, 2093726), (8650, 7962424)], [], [0, 0, 0], [359057, -47049, -587752], []), ([(8670, 1174640), (8650, 9341072)], [], [0, 0, 0], [187700, -118480, -714038], [(2, 4000, 1776789)])]), ('circle', [([(8670, 2074265), (8650, 8316209)], [], [0, 0, 0], [224471, -86343, -682251], [(2, 4000, 1114111)]), ([(8670, 3210570), (8700, 3351562)], [], [0, 0, 0], [1579358, 655151, 299569], [(2, 4000, 3075721)]), ([(8670, 3224065), (8650, 6588064)], [], [0, 0, 0], [449576, -2351, -526803], []), ([(8670, 1946733), (8650, 8507889)], [], [0, 0, 0], [209912, -107094, -698531], [(2, 4000, 1830398)])])), ([(8750, 4696798), (8710, 5897031)], [], [0, 0, 0], [174221, -129498, -752252], [(2, 4000, 1803028)]))))), (0, 859, (1, 413, (2, 91, (0, 851, (1, 406, (2, 84, (0, 847, ([(8500, 1150373), (8470, 9297788)], [], [0, 0, 0], [172907, -102258, -661043], [(2, 4000, 1593590)]), ([(8510, 10075039), (8550, 401739)], [], [0, 0, 0], [170871, -107838, -676446], [(2, 4000, 1615746)])), ([(8500, 9207223), (8470, 1247033)], [], [0, 0, 0], [175544, -104491, -666350], [(2, 4000, 1140672)])), (2, 84, (0, 847, ([(8500, 1953519), (8470, 8403640)], [], [0, 0, 0], [205511, -84858, -637866], [(2, 4000, 1675793)]), ([(8510, 9389658), (8550, 1022604)], [], [0, 0, 0], [194100, -95544, -660085], [(2, 4000, 1675051)])), ([(8500, 9949433), (8470, 463493)], [], [0, 0, 0], [190608, -96595, -656073], [(2, 4000, 1637457)]))), ([(8550, 4216710), (8590, 6335096)], [], [0, 0, 0], [157421, -122968, -708175], [(2, 4000, 1612418)])), (0, 851, ([(8500, 9925372), (8470, 517105)], [], [0, 0, 0], [180473, -103064, -663256], [(2, 4000, 1579264)]), ([(8550, 4717634), (8590, 5791613)], [], [0, 0, 0], [172333, -116082, -695803], [(2, 4000, 1608519)]))), (2, 91, (0, 851, ([(8500, 10068856), (8470, 197392)], [], [0, 0, 0], [242440, -67627, -618910], [(2, 4000, 1760797)]), ([(8550, 3935760), (8590, 6439738)], [], [0, 0, 0], [219634, -88948, -662646], [(2, 4000, 1758981)])), ([(8510, 2343553), (8550, 7990942)], [], [0, 0, 0], [226755, -83228, -642493], [(2, 4000, 1712727)]))), (1, 413, (2, 91, (0, 867, ([(8650, 10627522)], [], [0, 0, 0], [146947, -137814, -743777], [(2, 4000, 1639234)]), ([(8750, 4588784), (8710, 6185817)], [], [0, 0, 0], [111979, -166074, -798846], [(2, 4000, 1610217)])), ([(8670, 4266013), (8700, 6496290)], [], [0, 0, 0], [107750, -165879, -784878], [(2, 4000, 1547021)])), (2, 91, (0, 867, ([(8670, 2419137), (8650, 8113202)], [], [0, 0, 0], [181189, -119463, -719838], [(2, 4000, 1722807)]), ([(8750, 5082515), (8710, 5541469)], [], [0, 0, 0], [164612, -136984, -759467], [(2, 4000, 1732153)])), ([(8670, 3440307), (8700, 7126340)], [], [0, 0, 0], [176157, -127956, -733892], [(2, 4000, 1694606)]))))))))))), (3, 0, (0, 812, ([(7810, 1994243), (7875, 7766361)], [], [0, 0, 0], [51171, 235779, -324744], [(2, 2500, 328507), (2, 4000, 651550)]), ([(8435, 1610446), (8400, 6956152)], [((8000, 9000, 10000), 2354064)], [0, 0, 0], [-175157, 13447, -808936], [(2, 2500, 352579), (2, 4000, 601020)])), (0, 812, (1, 373, (2, 158, (0, 781, ([(7750, 9351152), (7655, 638480)], [], [0, 0, 0], [184095, -13192, -392742], [(2, 4000, 1059065)]), (1, 346, ([(7965, 6165655), (7875, 871574)], [((8000, 9000, 10000), 4494883)], [0, 0, 0], [-156937, -284608, -1020621], [(2, 4000, 661279)]), (2, 131, (0, 796, ([(7885, 3063901), (7960, 7001480)], [], [0, 0, 0], [198346, -28066, -453055], [(2, 4000, 929836)]), ([(8050, 1203347), (8100, 6667933)], [((8000, 9000, 10000), 3199161)], [0, 0, 0], [-20943, -204449, -865498], [(2, 4000, 809911)])), ([(8000, 5630253), (8050, 4673836)], [], [0, 0, 0], [132421, -81701, -525367], [(2, 4000, 1124643)])))), (0, 781, ([(7750, 9351152), (7655, 638480)], [], [0, 0, 256931], [188278, -21840, -388559], [(2, 4000, 614826)]), ([(8000, 6416775), (8050, 4092896)], [], [0, 0, 330593], [64838, -128325, -576651], [(2, 4000, 430443)]))), (2, 158, (0, 781, ([(7750, 8381024), (7810, 992600)], [], [0, 0, 0], [405044, 105539, -237074], [(2, 4000, 1494347)]), (1, 400, (2, 131, (0, 796, ([(7885, 2525977), (7960, 7210305)], [], [0, 0, 0], [314437, 34861, -367409], [(2, 4000, 1461068)]), ([(8050, 655499), (8100, 9432528)], [], [0, 0, 0], [221942, -35093, -487718], [(2, 4000, 1371471)])), ([(8000, 2440394), (8050, 7590783)], [], [0, 0, 0], [229239, -29057, -455328], [(2, 4000, 1319429)])), (2, 131, (0, 796, ([(7885, 609847), (7960, 8841256)], [], [0, 0, 194693], [421489, 90287, -300608], [(2, 4000, 1393966)]), ([(8120, 168700), (8100, 9585263)], [], [0, 0, 0], [342138, 29647, -404053], [(2, 4000, 1292572)])), ([(8000, 359877), (8050, 9331214)], [], [0, 0, 0], [353819, 37179, -372706], [(2, 4000, 1463823), (2, 5500, 93355)])))), (0, 781, ([(7750, 8381024), (7810, 992600)], [], [0, 0, 0], [410516, 96859, -234069], [(2, 4000, 859890), (2, 5500, 238617)]), ([(8000, 3623648), (8050, 6155954)], [], [0, 0, 0], [318875, 15085, -386916], [(2, 4000, 1118888)])))), (1, 373, (2, 158, (0, 843, (1, 346, ([(8300, 4351491), (8350, 2680569)], [((8000, 9000, 10000), 4952664)], [0, 0, 8273], [-249382, -370741, -1205975], [(2, 4000, 620476)]), (2, 131, (0, 827, ([(8250, 5923992), (8200, 4593340)], [], [0, 0, 0], [100544, -118389, -628251], [(2, 4000, 854679)]), ([(8350, 785574), (8375, 10102533)], [], [0, 0, 0], [3748, -190852, -757128], [(2, 4000, 717869)])), ([(8275, 152541), (8300, 10623755)], [], [0, 0, 0], [26737, -175958, -705090], [(2, 4000, 1083610)]))), (1, 346, ([(8590, 5746316), (8550, 1467032)], [((8000, 9000, 10000), 5095604)], [0, 0, 28510], [-321633, -434180, -1330956], [(2, 4000, 553052)]), (2, 131, (0, 859, ([(8510, 7389999), (8550, 3637711)], [], [0, 0, 0], [-13639, -218167, -824714], [(2, 4000, 747794)]), ([(8670, 10492328), (8700, 946442)], [], [0, 0, 0], [-120124, -297264, -969742], [(2, 4000, 593506)])), ([(8590, 8364841), (8550, 2932814)], [], [0, 0, 12127], [-91733, -278004, -903880], [(2, 4000, 998842)])))), (0, 843, ([(8275, 1531005), (8300, 9489121)], [], [0, 0, 389755], [-51497, -230862, -768220], [(2, 4000, 267929)]), ([(8590, 8322666), (8550, 2994078)], [], [0, 0, 410649], [-94536, -288840, -905819], [(2, 4000, 307779)]))), (2, 158, (0, 843, (1, 400, (2, 131, (0, 827, ([(8250, 8192780), (8200, 2101757)], [], [0, 0, 0], [179043, -76248, -569686], [(2, 4000, 1374047)]), ([(8375, 6215429), (8400, 4303474)], [], [0, 0, 258576], [130768, -120652, -657402], [(2, 4000, 984620)])), (0, 827, ([(8250, 8192780), (8200, 2101757)], [], [0, 0, 0], [180857, -80000, -567871], [(2, 4000, 1339979)]), ([(8375, 6215429), (8400, 4303474)], [], [0, 0, 0], [132717, -124682, -655452], [(2, 4000, 1331266)]))), (2, 131, (0, 827, ([(8250, 8540539), (8200, 1419666)], [], [0, 0, 0], [297910, -11525, -484452], [(2, 4000, 1260572)]), ([(8375, 4851454), (8400, 5321652)], [], [0, 0, 0], [252430, -53705, -567950], [(2, 4000, 1613710)])), (0, 827, ([(8250, 8540539), (8200, 1419666)], [], [0, 0, 0], [299400, -14606, -482962], [(2, 4000, 1570822)]), ([(8375, 4851454), (8400, 5321652)], [], [0, 0, 0], [255678, -58853, -566169], [(2, 4000, 1329627), (2, 5500, 217612)])))), (1, 400, (2, 131, (0, 859, ([(8510, 4369732), (8550, 6389434)], [], [0, 0, 277240], [78113, -167408, -751216], [(2, 4000, 940122)]), ([(8670, 6124425), (8700, 4839305)], [], [0, 0, 0], [38931, -206866, -837124], [(2, 4000, 921891)])), ([(8590, 4643907), (8600, 6272936)], [], [0, 0, 0], [37099, -204812, -799596], [(2, 4000, 1271011)])), (2, 131, (0, 859, ([(8510, 1997875), (8550, 8467317)], [], [0, 0, 275647], [181491, -110831, -674774], [(2, 4000, 1147841)]), ([(8670, 5121625), (8700, 5487496)], [], [0, 0, 0], [161260, -138643, -742513], [(2, 4000, 1162083)])), ([(8625, 263511), (8600, 10241948)], [], [0, 0, 0], [180084, -124942, -691622], [(2, 4000, 958457), (2, 5500, 97412)])))), (0, 843, ([(8300, 7686055), (8350, 2549560)], [], [0, 0, 0], [215625, -77078, -558132], [(2, 4000, 988438)]), ([(8625, 1559395), (8600, 9200995)], [], [0, 0, 0], [93622, -180970, -754284], [(2, 4000, 816484)])))))))), (1, 320, (0, 812, ([(7500, 5397591), (8120, 4833523)], [], [0, 0, 0], [52858, -97312, -372009], [(0, 8000, 204847)]), ([(8750, 3649063), (8250, 25692), (8100, 6971675), (8300, 128906)], [], [0, 0, 0], [-85660, -212030, -556263], [(0, 8500, 380733)])), (2, 317, (3, 0, ([(8050, 5022395), (8100, 5168385)], [], [0, 0, 0], [11758, 51687, -446955], [(2, 10000, 504941)]), (0, 812, ([(8000, 4593155), (7875, 5592024)], [], [0, 0, 0], [158029, -92517, -444777], []), ([(8435, 9075512), (8400, 1823244)], [], [0, 0, 539047], [15793, -238931, -729966], []))), ([(8050, 5658078), (8100, 3909931)], [], [0, 0, 0], [282494, -49729, -116780], [(0, 8500, 381989)]))))), (1, 213, (1, 106, (0, 937, ([(9000, 214047), (8500, 154099), (9060, 76868), (9125, 483011), (8550, 57121), (8600, 130269), (8650, 53140), (8800, 611755), (8850, 1483778)], [((8000, 9000, 10000), 10511555)], [0, 0, 0], [-657741, -657741, -1951658], []), ([(10000, 377400), (9750, 322973), (9500, 501574), (9250, 291544), (9685, 455501), (9375, 229601), (8850, 11218955)], [], [0, 0, 0], [-639941, -639941, -1683102], [])), (2, 106, ([(10000, 199587), (9750, 589578), (9500, 768622), (9250, 259304), (9000, 106559), (9375, 166722), (9125, 500118), (8550, 591134), (8700, 705217)], [((8000, 9000, 10000), 9989021)], [0, 0, 0], [-689685, -689685, -1967709], []), (0, 937, ([(9250, 2316849), (9000, 152529), (8750, 88145), (9060, 89517), (8875, 39058), (8550, 8821296), (8700, 371421), (8800, 141945), (8850, 68543), (8900, 55393)], [], [0, 0, 0], [-413899, -427572, -1113418], [(0, 9000, 308403)]), ([(10000, 403848), (9500, 233585), (9250, 1209857), (9685, 878018), (9125, 10072466)], [], [0, 0, 0], [-532415, -545595, -1402704], [(0, 9000, 336449)])))), (2, 211, (1, 320, (2, 105, ([(9000, 32931), (9125, 720655)], [((8000, 9000, 10000), 13226829)], [0, 0, 0], [-696133, -696133, -2038652], []), (3, 0, ([(10000, 65200), (9750, 1264535), (9500, 270256), (9250, 308149), (9000, 291733), (8750, 616541), (9375, 342253), (8875, 109146), (9125, 306177), (8700, 8646111), (8900, 20350), (8950, 37317)], [], [0, 0, 0], [-432761, -403995, -1225081], [(0, 9000, 42776), (2, 10000, 262575)]), (0, 937, ([(9250, 354419), (9000, 64851), (8750, 406103), (9060, 174370), (9370, 1903425), (8875, 29078), (9125, 199291), (8700, 8830437), (8850, 74995), (8900, 115586), (8950, 97849)], [], [0, 0, 230943], [-347899, -455716, -1236102], [(2, 4000, 178422)]), ([(9250, 1334490), (9370, 11605913)], [], [0, 0, 108502], [-504661, -576397, -1514404], [(0, 9500, 139489), (2, 2500, 232869)])))), (2, 105, (3, 0, (0, 937, (1, 373, (2, 52, ([(8750, 1349187), (8800, 28059)], [((8000, 9000, 10000), 11576748)], [0, 0, 0], [-541216, -397946, -1666517], [(2, 4000, 607327)]), ([(8900, 7297202), (8950, 2014860)], [((8000, 9000, 10000), 2684390)], [0, 0, 0], [-382115, -240055, -1213653], [(2, 2500, 277319), (2, 4000, 442042)])), (2, 52, (0, 906, (1, 400, ([(8750, 2516100)], [((8000, 9000, 10000), 10001951)], [0, 0, 0], [-466777, -285081, -1503017], [(2, 4000, 834265)]), (2, 26, ([], [((8000, 9000, 10000), 12333450)], [0, 0, 0], [-437046, -172758, -1496745], [(2, 4000, 939498)]), ([(8875, 3784484), (8850, 4736329)], [((8000, 9000, 10000), 2636322)], [0, 0, 0], [-221264, 38774, -978253], [(2, 4000, 920527)]))), ([(9250, 2163977)], [((8000, 9000, 10000), 10023234)], [0, 0, 0], [-401301, -149814, -1437864], [(2, 4000, 1079305)])), ([(8900, 3702515), (8950, 4791975)], [((8000, 9000, 10000), 2969119)], [0, 0, 0], [-280010, -58449, -1068829], [(2, 4000, 973940)]))), ([(9500, 2890295), (9375, 6442873)], [((8000, 9000, 10000), 2943835)], [0, 0, 0], [-439210, -231993, -1390171], [(2, 4000, 1181649)])), (0, 937, (1, 373, (2, 52, ([(8750, 1349187), (8800, 28059)], [((8000, 9000, 10000), 11576748)], [0, 0, 0], [-397946, -541216, -1666517], [(2, 4000, 607327)]), (0, 906, ([(8800, 782375), (8850, 8425186)], [((8000, 9000, 10000), 2934952)], [0, 0, 0], [-272118, -415885, -1264916], [(2, 4000, 854148)]), ([(9215, 2601523), (9125, 6812071)], [((8000, 9000, 10000), 3008108)], [0, 0, 0], [-315050, -466409, -1396237], [(2, 4000, 901075)]))), (2, 52, (0, 906, (1, 400, ([(8750, 2516100)], [((8000, 9000, 10000), 10001951)], [0, 0, 0], [-285081, -466777, -1503017], [(2, 4000, 834265)]), ('circle', [([(8850, 7840926)], [((8000, 9000, 10000), 3366376)], [0, 0, 0], [42895, -233888, -1009846], [(2, 4000, 1047073)]), ([(8800, 5297513)], [((8000, 9000, 10000), 6030731)], [0, 0, 0], [50305, -251269, -1097079], [(2, 4000, 1449355)]), ([], [((8000, 9000, 10000), 12043147)], [0, 0, 0], [-73405, -386436, -1413418], []), ([(8875, 7493791), (8900, 3455223)], [], [0, 0, 0], [88621, -216890, -865312], [(2, 4000, 1784132)])])), ([(9250, 2163977)], [((8000, 9000, 10000), 10023234)], [0, 0, 0], [-149814, -401301, -1437864], [(2, 4000, 1079305)])), (0, 906, (1, 400, (2, 78, ('circle', [([(8800, 51232), (8850, 8467390)], [((8000, 9000, 10000), 3178129)], [0, 0, 0], [-127036, -328436, -1138971], [(2, 4000, 799106)]), ([(8875, 1231937), (8850, 7459097)], [((8000, 9000, 10000), 2897468)], [0, 0, 0], [-91083, -310919, -1105299], [(2, 4000, 1268523)]), ([(8750, 2136992), (8800, 176138)], [((8000, 9000, 10000), 9706105)], [0, 0, 0], [-113484, -384645, -1356000], []), ([(8875, 10264931), (8900, 1059961)], [], [0, 0, 0], [-46580, -274963, -973846], [(2, 4000, 1379310)])]), ([(8875, 8237270), (8850, 2017568)], [((8000, 9000, 10000), 1123158)], [0, 0, 0], [-47684, -278489, -1011868], [(2, 4000, 1327202)])), (2, 78, (0, 890, (1, 413, ([(8825, 6814776), (8800, 1645781)], [((8000, 9000, 10000), 2718698)], [0, 0, 0], [40814, -232438, -986621], [(2, 4000, 1560400)]), ('circle', [([(8825, 6676238), (8850, 4083420)], [], [0, 0, 0], [130779, -155898, -815842], [(2, 4000, 1018428)]), ([(8825, 6470713), (8800, 1649943)], [((8000, 9000, 10000), 2903903)], [0, 0, 0], [98008, -202088, -949768], [(2, 4000, 1645583)]), ([(8800, 6069352)], [((8000, 9000, 10000), 5111484)], [0, 0, 0], [91192, -239297, -1031831], []), ([(8825, 6676238), (8850, 4083420)], [], [0, 0, 0], [140232, -166367, -814891], [(2, 4000, 1792469)])])), ([(8980, 2427067), (8950, 5644066)], [((8000, 9000, 10000), 3256230)], [0, 0, 0], [21771, -258194, -1061017], [(2, 4000, 1577265)])), (0, 890, ([(8825, 8205431), (8850, 2616244)], [], [0, 0, 0], [116326, -175679, -831436], [(2, 4000, 1653964)]), ([(9000, 58696), (8980, 11047606)], [], [0, 0, 0], [49493, -230389, -938899], [(2, 4000, 1597931)])))), ([(9215, 3949448), (9125, 4864475)], [((8000, 9000, 10000), 2919644)], [0, 0, 0], [-90882, -337479, -1195784], [(2, 4000, 1359530)])))), ([(9500, 2890295), (9375, 6442873)], [((8000, 9000, 10000), 2943835)], [0, 0, 0], [-231993, -439210, -1390171], [(2, 4000, 1181649)]))), (3, 0, ([(8900, 327957), (8950, 9171394)], [((8000, 9000, 10000), 2253129)], [0, 0, 0], [-333986, -181347, -1124445], [(2, 2500, 455670), (2, 4000, 390616)]), (0, 937, (1, 373, ([(8900, 6667488), (8950, 5298120)], [], [0, 0, 0], [-247294, -403561, -1159742], [(2, 4000, 682283)]), (2, 158, (0, 906, ([(8875, 7592087), (8900, 3564222)], [], [0, 0, 0], [11321, -245703, -925457], [(2, 4000, 1381937)]), ([(9215, 4280533), (9125, 7283019)], [], [0, 0, 0], [-68312, -322384, -1096957], [(2, 4000, 1373528)])), ([(9000, 240563), (8950, 11132669)], [], [0, 0, 388577], [-45361, -302398, -986731], [(2, 4000, 636274)]))), ([(9500, 5866834), (9375, 6390151)], [], [0, 0, 237121], [-241404, -452760, -1351406], [(2, 4000, 734606)]))))), (1, 320, ([(10000, 1493), (9750, 1385928), (9500, 203036), (9250, 312624), (8750, 2189510), (9375, 356673), (8875, 16983), (9125, 143668), (8700, 6754871)], [], [0, 0, 0], [-233516, -331084, -763466], [(0, 9000, 561078)]), ([(8900, 2941884), (8950, 8231369)], [], [0, 0, 0], [-48752, -291619, -833592], [(0, 9500, 134395), (0, 10000, 60422)])))))))]
FIVE = (0, 218, ([(5500, 7977617), (-2000, 6959537)], 0, [388492, 388495, 389776, 388495], [(1250, 8)]), (0, 327, (1, 122, (0, 272, ([(5750, 8211621), (-2500, 2772852), (-2250, 5332521)], 0, [331916, 331908, 331908, 332523], []), ([(6250, 7868617), (2250, 15936), (2000, 5468), (-7000, 2057863), (-3000, 1504828), (-2750, 4876819)], 0, [248115, 248115, 248115, 244470], [])), (0, 272, ([(5750, 2089649), (5500, 5980760), (2000, 3418)], 0, [378501, 395234, 373419, 375561], [(1750, 92020), (2000, 65665)]), (1, 183, (0, 299, ([(6000, 8227913), (2250, 20555), (2000, 17920), (-6250, 641829), (-2750, 4550462)], 0, [291244, 297961, 289431, 287213], [(2000, 60292)]), ([(6500, 3215077), (6250, 4594389), (2250, 21707), (-7000, 2430998), (-3000, 5286701)], 0, [234256, 237114, 233644, 227654], [(2000, 7965), (2300, 15949)])), ([(6250, 574963), (6000, 7775686), (2750, 36503), (2500, 46269)], 63393, [308037, 344594, 291276, 289665], [(2300, 198236)])))), (1, 122, (0, 381, ([(6750, 4955217), (6500, 1815673), (2500, 1723), (2250, 15261), (-7750, 4632423), (-3000, 4361056)], 0, [184417, 184416, 184416, 175021], []), ([(7750, 5355782), (2750, 6574), (2500, 5549), (-8000, 8060968), (-3750, 255859), (-3500, 1293334)], 0, [86772, 86771, 86771, 64124], [])), (0, 381, (1, 183, ([(6750, 5191853), (6500, 1486880), (2500, 506), (2250, 14313), (-7750, 4875123), (-3000, 3642136)], 0, [184404, 186323, 184057, 174102], [(2300, 15484)]), ([(6750, 1980816), (6500, 4544460), (2750, 41303), (2500, 20035), (-8000, 4591142)], 24692, [208878, 228650, 200163, 190773], [(2300, 112366)])), ([(7750, 5482070), (2750, 3034), (2500, 1559), (-8000, 7813455), (-3750, 1736439), (-3500, 87134)], 0, [83103, 83792, 83095, 59664], [(2300, 3307), (2600, 1801)])))))
LATE = (3, 0, (0, 166, ([(10000, 52500), (5000, 3096547), (4750, 2240273), (-2000, 5907090)], [(1500, 546)], [226179, 226218, 226877, 226211], -1, 0), (0, 249, ([(10000, 52500), (5250, 3353649), (5000, 2124371), (-2250, 5988698), (-2000, 2915360)], [(1750, 113)], [189356, 189367, 189365, 188367], -1, 0), (1, 108, (0, 290, (1, 54, (0, 269, ([(10000, 52500), (5250, 4220332), (-2500, 7041621), (-2250, 936744), (5375, 1261237), (1875, 29322)], [], [176926, 176926, 176926, 175797], -1, 0), (1, 27, ([(10000, 52500), (5500, 793216), (-2500, 623975), (5375, 4417304), (-2575, 8230466), (-6050, 1406717)], [], [168898, 168898, 168898, 167108], -1, 0), (4, 190, (5, 190, ([(10000, 52500), (5750, 5711456), (-2250, 7534696), (1875, 141832)], [], [117276, 117276, 117276, 107397], -1, 0), ([(10000, 52500), (5500, 1716243), (2250, 3506), (1900, 31357), (2125, 8955), (5525, 3263500), (-2600, 4122405), (-6050, 2956134)], [], [153397, 151280, 153349, 152809], -1, 0)), ([(10000, 52500), (5500, 3386528), (2250, 3077), (1900, 28583), (2125, 8043), (5525, 1617690), (-2600, 4544643), (-6050, 2813497)], [], [154122, 154122, 152255, 153395], -1, 0)))), (2, 54, (0, 269, (1, 81, ([(10000, 52500), (5250, 3584435), (-2500, 8199622), (5375, 1912337), (1875, 22424)], [], [173811, 173811, 173917, 172395], -1, 0), (4, 190, ([(10000, 52500), (5250, 4052924), (-2500, 6861266), (5375, 1435992), (1875, 37865)], [(1125, 10252), (1250, 4981)], [176294, 177311, 176239, 174808], -1, 0), ([(10000, 52500), (5250, 5390026), (-2500, 4742000), (-5625, 559779), (1950, 37941), (1975, 5990)], [(1125, 16432), (1250, 16498)], [181241, 183415, 179823, 181321], -1, 0))), (1, 81, (4, 190, (5, 190, ([(10000, 52500), (-2250, 6771760), (1875, 12020), (1900, 124556), (5650, 5665000)], [(1000, 4637), (1125, 1120)], [128647, 128974, 128765, 121440], -1, 0), ([(10000, 52500), (2250, 5481), (-2625, 3185717), (1900, 37182), (1975, 268), (2125, 9819), (5525, 3971469), (5550, 972454), (-6050, 3169575)], [(2000, 2196)], [152382, 149994, 152166, 151834], -1, 0)), (2, 27, ([(10000, 52500), (1975, 22104), (5525, 2020638), (5550, 3017530), (-2575, 5564324), (-6050, 2782859)], [], [149221, 149221, 148809, 146808], -1, 0), (0, 279, ([(10000, 52500), (5500, 5077589), (5375, 85237), (1950, 3773), (1975, 22743), (-2575, 5669506), (-5850, 2328380)], [(1000, 321)], [153054, 153033, 152346, 151093], -1, 0), ([(10000, 52500), (2000, 21330), (-2625, 5295604), (1975, 5319), (5575, 5039358), (-6050, 2852011)], [], [144981, 144944, 144329, 142251], -1, 0)))), (4, 190, (5, 190, ([(10000, 52500), (-2250, 3695445), (1900, 136640), (5550, 5618141)], [(1250, 37481), (1375, 22783)], [144304, 148719, 144177, 136449], -1, 0), ([(10000, 52500), (2250, 10135), (1875, 36944), (1975, 4062), (2050, 3760), (2125, 4533), (5550, 3961217), (5575, 919643), (-2650, 1996706), (-6050, 3546568)], [(1750, 14760)], [150920, 149603, 150562, 149954], -1, 0)), (5, 190, (2, 27, (2, 13, (0, 279, (1, 94, ([(10000, 52500), (5500, 3910877), (5375, 1378907), (2050, 2301), (2100, 976), (-2575, 7943915), (-5850, 1557700)], [(1000, 5536), (1125, 1602)], [155201, 155606, 156236, 151923], -1, 0), (4, 211, ([(10000, 52500), (5500, 1283307), (-2500, 6323121), (5375, 4257363), (2100, 66638), (-2575, 504781)], [(1125, 2340), (1250, 26798)], [160227, 162282, 159935, 157288], -1, 0), ([(10000, 52500), (5500, 5134022), (2125, 30110), (-2575, 4635908), (-5850, 2511796)], [(1125, 2717), (1250, 22074)], [154090, 155832, 153139, 151399], -1, 0))), (1, 94, ([(10000, 52500), (2125, 2438), (5525, 5271515), (-6050, 1578014), (-2680, 8029105)], [(1000, 5429), (1125, 900)], [147866, 148220, 148914, 143942], 0, 0), (4, 211, ([(10000, 52500), (5500, 5268372), (2100, 34440), (2125, 52679), (5525, 312505), (-2575, 6561128)], [(1125, 3046), (1250, 27856)], [147451, 149629, 146967, 143181], -1, 0), ([(10000, 52500), (5625, 2298519), (-2625, 3878509), (2125, 27343), (5600, 2630055), (-6050, 3497490)], [(1125, 2444), (1250, 20406)], [143402, 145009, 142539, 139755], -1, 0)))), (0, 279, (1, 94, ([(10000, 52500), (5500, 5221628), (2000, 29651), (1975, 8291), (-5850, 2038999), (-2680, 4750558)], [(1000, 12066), (1125, 6553)], [151565, 152662, 150538, 149323], 8, 0), ([(10000, 52500), (5500, 5192542), (2000, 38275), (-5850, 2201373), (-2680, 4197082)], [(1125, 12229), (1250, 17151)], [152858, 154836, 151860, 150052], 2, 0)), (1, 94, ([(10000, 52500), (2025, 18829), (5550, 4326263), (5575, 860577), (-6050, 2084062), (-2680, 6572872)], [], [144947, 144947, 144912, 141620], 8, 0), (4, 211, ([(10000, 52500), (2100, 87808), (5525, 5592861), (-2680, 6172463)], [(1125, 11309), (1250, 21086)], [143661, 145862, 142766, 139441], 2, 0), ([(10000, 52500), (5625, 4627978), (2125, 36358), (5600, 290210), (-6050, 3588202), (-2680, 3102647)], [(1125, 7163), (1250, 19433)], [141802, 143642, 140225, 138449], 2, 0))))), (0, 279, ([(10000, 52500), (5500, 5219327), (2000, 36600), (-5850, 2067490), (-2680, 4597250)], [(1000, 1015), (1125, 21739)], [151746, 153196, 150747, 149148], 3, 0), (1, 94, ([(10000, 52500), (2025, 14992), (2050, 3924), (5550, 2319334), (5575, 2867428), (-6050, 2118191), (-2680, 6531711)], [], [143704, 143704, 143611, 140165], 9, 0), (4, 211, ([(10000, 52500), (2050, 131314), (2100, 66916), (5550, 5608376)], [(750, 4408), (1125, 48766), (1250, 31258)], [142301, 147560, 137911, 138068], -1, 0), ([(10000, 52500), (2250, 6351), (5625, 940047), (2125, 54546), (5650, 3887809), (-6050, 4079323), (-2680, 1121618)], [(1000, 4753), (1125, 31508)], [140876, 143067, 137887, 138363], 3, 0))))), ([(10000, 52500), (5250, 3671471), (2250, 80614), (5375, 1809478), (1875, 110103), (-6050, 4250)], [], [169813, 160259, 164272, 179122], -1, 0))))), (0, 269, (1, 81, ([(10000, 52500), (5250, 3859495), (-2500, 7816677), (5375, 1634113), (1875, 25879)], [], [175159, 174933, 174933, 173488], -1, 0), (4, 190, (5, 190, ([(10000, 52500), (5250, 2140606), (-2250, 5081094), (5375, 3382706), (1875, 82617)], [(1750, 14597)], [171252, 171614, 170038, 167767], -1, 0), ([(10000, 52500), (5250, 4939775), (5375, 344797), (-5625, 1271189), (1900, 53441), (2025, 44662), (2050, 1496)], [(2000, 6218)], [183250, 177398, 179512, 183411], -1, 0)), ([(10000, 52500), (5250, 5149315), (5375, 154174), (-5625, 1158052), (1950, 24903), (1975, 74063)], [(1750, 28637), (2000, 4294)], [181908, 183101, 176754, 183317], -1, 0))), (1, 81, (4, 190, (5, 190, ([(10000, 52500), (-2250, 6046485), (1875, 88327), (1900, 56160), (5650, 5665000)], [], [129169, 128652, 128652, 121633], -1, 0), ([(10000, 52500), (2000, 37474), (-2625, 490353), (1975, 18522), (5575, 4921070), (-2600, 2141346), (-6050, 3445747)], [], [146620, 144031, 146018, 145256], -1, 0)), ([(10000, 52500), (2000, 38604), (1975, 16172), (5575, 4921070), (-2600, 2676502), (-6050, 3445747)], [(3000, 1041)], [146737, 146238, 144256, 145244], -1, 0)), (4, 190, (5, 190, ([(10000, 52500), (-2250, 1141058), (1875, 174693), (5600, 5649862)], [(1750, 34788)], [137883, 138993, 135236, 128835], -1, 0), ([(10000, 52500), (2250, 1725), (5625, 3106941), (1900, 43678), (2125, 26618), (5650, 1662022), (-6050, 4342693)], [], [144839, 140579, 142220, 141390], -1, 0)), (5, 190, (2, 81, ([(10000, 52500), (2050, 27274), (5525, 3249720), (5550, 1954311), (-6050, 1991309), (-2680, 5694288)], [(1250, 1217), (1375, 11339)], [147430, 148238, 146844, 143724], 4, 0), ([(10000, 52500), (5625, 4108270), (2025, 80131), (5600, 733223), (-6050, 3974012)], [], [145733, 142307, 140450, 141334], -1, 0)), ([(10000, 52500), (5500, 650708), (5375, 4891031), (2125, 195441)], [], [158523, 150298, 150298, 162411], -1, 0))))))), (1, 54, (0, 311, ([(10000, 52500), (-6375, 3551571), (1875, 21873), (5675, 4803506), (-2680, 4960590)], [], [135761, 135761, 135761, 130895], -1, 0), ([(10000, 52500), (6000, 4352519), (-6500, 2141031), (-2875, 3479022), (-6625, 3271216), (1875, 16825)], [], [106456, 106456, 106456, 98030], -1, 0)), (2, 54, (0, 311, (1, 81, (4, 190, ([(10000, 52500), (-6375, 3436241), (1875, 21481), (5675, 4831856), (-2700, 4886982), (-2680, 211461)], [], [135174, 135174, 135273, 130266], -1, 0), ([(10000, 52500), (5750, 1320629), (2000, 4584), (-6375, 3676310), (2025, 19909), (5675, 3467436), (-2700, 4754416)], [], [132159, 132159, 131659, 128057], -1, 0)), (4, 190, (5, 190, ([(10000, 52500), (6125, 5836635), (1900, 253310), (1925, 22350)], [(1250, 33824), (1375, 75881)], [83198, 91569, 84215, 60926], -1, 0), ([(10000, 52500), (2250, 13973), (-6500, 3463973), (-6375, 792975), (1875, 6900), (1900, 22674), (1975, 1563), (2050, 3071), (2100, 784), (5675, 4584965), (-2700, 2323936)], [(1750, 11861)], [136489, 135571, 136273, 133535], -1, 0)), (5, 190, (2, 27, (2, 13, (0, 300, (1, 94, ([(10000, 52500), (2250, 1694), (-6125, 2607514), (2125, 874), (5675, 4988124), (-6150, 554921), (-2680, 6526080)], [(1000, 5478)], [134837, 135138, 135837, 129560], 0, 0), (4, 211, ([(10000, 52500), (5875, 5730432), (2125, 175899), (-2575, 6121201)], [(1250, 36703), (1375, 668)], [102383, 105053, 102726, 91438], -1, 0), ([(10000, 52500), (2250, 5534), (2125, 24405), (5675, 4837052), (-6200, 610360), (-6225, 3119275), (-2680, 3786959)], [(1125, 2028), (1250, 19720)], [136114, 137646, 135322, 131696], -1, 0))), ([(10000, 52500), (2250, 2869), (-6250, 3760382), (-2750, 5099916), (5875, 4711744), (-6375, 768432)], [(1125, 1329), (1250, 5026)], [116576, 117002, 117454, 109300], -1, 0)), (0, 300, (1, 94, ([(10000, 52500), (2250, 368), (2125, 2804), (5675, 5008368), (-6150, 1663790), (-6175, 1375919), (-2680, 6739954)], [], [133431, 133431, 134197, 128279], 8, 0), (4, 211, ([(10000, 52500), (5875, 5730432), (2125, 215188), (-2680, 3381105)], [(1125, 1108), (1250, 57356)], [102455, 106541, 100406, 92389], 2, 0), ([(10000, 52500), (5750, 329573), (2250, 6016), (-6250, 3859406), (2125, 29853), (5675, 4471330), (-2680, 3215527)], [(1125, 3190), (1250, 21815)], [135523, 137257, 134293, 131280], 2, 0))), ([(10000, 52500), (2250, 1245), (-6250, 2750773), (5875, 4616288), (-6375, 2136782), (2125, 13556), (-2680, 3908009)], [(1250, 11320), (1375, 3250)], [117805, 118853, 118056, 110811], 2, 0))), (0, 300, (1, 94, ([(10000, 52500), (2050, 14915), (2100, 4369), (5650, 1452378), (5675, 3506451), (-6200, 3197266), (-2680, 5540308)], [], [134626, 134626, 134543, 130109], 9, 0), (4, 211, ([(10000, 52500), (5875, 5732241), (2100, 248033), (2125, 23648)], [(750, 4264), (1125, 29812), (1250, 55328)], [103849, 109610, 99958, 93729], -1, 0), ([(10000, 52500), (5750, 857102), (2250, 6404), (-6250, 4028678), (2125, 35130), (5675, 3910467), (-2680, 2657423)], [(1000, 612), (1125, 17284), (1250, 9051)], [134968, 136741, 133340, 130974], 3, 0))), ([(10000, 52500), (-6250, 2447432), (5875, 4592404), (-6375, 2529308), (2050, 191), (2100, 23966), (-2680, 3229122)], [(1125, 1077), (1250, 11052)], [117910, 118770, 117588, 111242], 3, 0))), ([(10000, 52500), (2500, 26258), (2250, 35477), (-6500, 3474826), (5625, 595966), (1875, 74760), (5650, 4162320)], [], [134592, 129242, 131658, 136131], -1, 0)))), ([(10000, 52500), (2250, 1509), (-6500, 4147464), (6125, 4302964), (-2875, 3193954), (-6625, 1770815), (2125, 12209)], [(1250, 2594), (1375, 355)], [95537, 95753, 95593, 86063], -1, 0)), (0, 311, (1, 81, (4, 190, (5, 190, ([(10000, 52500), (6250, 5884877), (-2250, 3459730), (1875, 12297), (1900, 281152)], [], [64052, 63107, 63107, 44799], -1, 0), ([(10000, 52500), (5750, 1892876), (2000, 6684), (-6375, 3907584), (2025, 26251), (5675, 2845063), (-2700, 3943506)], [], [131842, 130789, 131647, 127927], -1, 0)), ([(10000, 52500), (5750, 1812346), (2000, 4979), (-6375, 3875298), (2025, 26466), (5675, 2932587), (-2700, 4056400)], [], [131981, 131788, 131003, 127947], -1, 0)), (4, 190, (5, 190, ([(10000, 52500), (6000, 5790197), (1925, 192737), (1950, 84737)], [(1750, 36342)], [93714, 94711, 90786, 76596], -1, 0), ([(10000, 52500), (5750, 4459881), (2250, 8567), (-6500, 2022519), (-6375, 3035294), (1900, 37915), (2125, 20501)], [], [131676, 127967, 129372, 126912], -1, 0)), (5, 190, (2, 81, ([(10000, 52500), (5750, 4417684), (-6375, 3777348), (2100, 16721), (2125, 2932), (5675, 378584), (-2680, 4877071)], [(1375, 2559)], [126567, 126651, 126365, 120889], 4, 0), ([(10000, 52500), (5750, 4544039), (-6500, 1432394), (-6375, 3321860), (2050, 70452), (2100, 5239)], [], [131289, 128279, 126665, 125627], -1, 0)), ([(10000, 52500), (2250, 225264), (-6500, 1286227), (5625, 5294904)], [], [131058, 123693, 123693, 133592], -1, 0)))), ([(10000, 52500), (2250, 529), (-6500, 3945641), (6125, 4307735), (-2875, 3206284), (-6625, 1948941), (2125, 13528)], [], [95368, 95219, 95219, 85717], -1, 0))))), (0, 290, (1, 162, (2, 68, (0, 269, ([(10000, 52500), (5250, 5355839), (-2500, 4478399), (-5625, 775680), (1875, 29310)], [(1375, 21322), (1500, 30453)], [184067, 188273, 183179, 181944], -1, 0), (1, 135, (4, 190, (5, 190, ([(10000, 52500), (5500, 5591290), (1900, 161510)], [(1250, 18706), (1375, 77716)], [152947, 160417, 150619, 145104], -1, 0), ([(10000, 52500), (2250, 18344), (1875, 53478), (5575, 1305508), (5600, 3482509), (-6050, 4103432)], [(1750, 35226)], [149823, 150765, 148544, 147320], -1, 0)), (2, 34, (0, 279, (1, 121, (4, 211, (5, 155, (2, 17, ([(10000, 52500), (5500, 1283307), (5375, 4257363), (2050, 3615), (2100, 55510), (-2575, 6553493)], [(1250, 2377), (1375, 35920)], [160818, 163798, 160378, 157182], -1, 0), ([(10000, 52500), (5500, 1283097), (5375, 4257570), (2050, 105128), (2100, 55834)], [(1125, 2311), (1250, 59533), (1375, 31831)], [162828, 169456, 158177, 159796], -1, 0)), ([(10000, 52500), (5500, 5221628), (2050, 33419), (2100, 1396), (-2575, 5026136), (-5850, 2038999)], [(1500, 30212)], [153221, 155533, 152800, 149438], -1, 0)), ([(10000, 52500), (5500, 4810074), (-2575, 2626906), (-5850, 4321486)], [(1250, 18885), (1375, 6603)], [159192, 160998, 157524, 157700], -1, 0)), ([(10000, 52500), (5500, 5100331), (2000, 1974), (2025, 23626), (-2575, 4008553), (-5850, 2700007)], [(1375, 35276), (1500, 5952)], [156277, 159521, 155491, 152205], -1, 0)), (1, 121, (4, 211, (5, 155, ([(10000, 52500), (5500, 5268372), (2100, 3379), (2125, 84421), (5525, 312505), (-2575, 6172282)], [(1250, 7205), (1375, 38389)], [148602, 152100, 148001, 143318], -1, 0), (2, 17, (0, 284, ([(10000, 52500), (2050, 9188), (2100, 28256), (5525, 2854967), (5550, 2327470), (-2600, 5125483), (-5925, 2205894)], [(1500, 25176)], [149628, 151550, 149383, 145697], -1, 0), ([(10000, 52500), (-2625, 4826722), (2050, 6406), (2100, 30844), (5575, 4463421), (5600, 633498), (-6050, 2566130)], [(1500, 24672)], [145525, 147411, 145292, 141194], -1, 0)), ([(10000, 52500), (5500, 170621), (2050, 63352), (2100, 90539), (5525, 5161735), (-6050, 1284002)], [(1500, 64767)], [149370, 153688, 145219, 146527], -1, 0))), (5, 155, (2, 17, (0, 284, ([(10000, 52500), (-2625, 4382387), (2125, 25661), (5550, 5063763), (-5925, 2888128)], [(1250, 11158), (1375, 16708)], [149508, 151604, 148722, 145916], -1, 0), (1, 114, ([(10000, 52500), (5625, 4080504), (2125, 24769), (5650, 839719), (-2650, 3844676), (-6050, 3575641)], [(1250, 14276), (1375, 11351)], [141878, 143776, 141110, 137689], -1, 0), ([(10000, 52500), (5625, 4175548), (2125, 23308), (5650, 747640), (-2650, 3894616), (-6050, 3560502)], [(1250, 5783), (1375, 21124)], [142058, 144118, 141355, 137661], -1, 0))), ([(10000, 52500), (2250, 8568), (2125, 59319), (5650, 1563792), (5675, 3201913), (-6050, 4439155)], [(1000, 3241), (1250, 44197)], [140281, 143513, 136758, 137244], -1, 0)), (2, 17, (0, 284, ([(10000, 52500), (-2625, 4739352), (2125, 22193), (5550, 5078262), (-5925, 2809753)], [(1500, 24733)], [149278, 151234, 148749, 145534], -1, 0), ([(10000, 52500), (5625, 4942384), (2125, 20622), (-2650, 4240286), (-6050, 3457426)], [(1500, 23287)], [142036, 143879, 141543, 137639], -1, 0)), ([(10000, 52500), (2250, 13305), (5625, 4832855), (2125, 62837), (-6050, 4025673)], [(1500, 46168)], [143487, 146691, 139622, 140983], -1, 0)))), (4, 211, (5, 155, ([(10000, 52500), (5500, 5268372), (2125, 118767), (5525, 312505)], [(1500, 230108)], [163325, 183678, 158946, 145886], -1, 0), (2, 17, ([(10000, 52500), (-2625, 736418), (2050, 6806), (2100, 24749), (5575, 5045015), (-2600, 3705893), (-6050, 2825614)], [(1500, 32001)], [147286, 149934, 146919, 142510], -1, 0), ([(10000, 52500), (2050, 43624), (2100, 72795), (5550, 4457348), (5575, 695827), (-6050, 2240884)], [(1500, 76833)], [150304, 156254, 146625, 145444], -1, 0))), (5, 155, ([(10000, 52500), (2250, 18381), (2125, 15865), (5650, 4818837), (-6050, 4147713)], [(1500, 129429)], [149135, 160582, 146119, 138178], -1, 0), ([(10000, 52500), (5625, 3321969), (-2625, 3838672), (2125, 22193), (5600, 1598436), (-6050, 3553509)], [(1500, 30049)], [143722, 146120, 143000, 139178], -1, 0))))), ([(10000, 52500), (5625, 3239971), (2025, 23740), (2050, 40104), (5650, 1568188), (-6050, 4166763)], [(750, 4821), (1250, 45695), (1375, 7625)], [144551, 148519, 142006, 140341], -1, 0))), ([(10000, 52500), (5625, 996098), (1875, 7782), (2125, 30198), (5650, 3764115), (-6050, 4422608)], [(1500, 105308)], [147972, 156610, 144636, 139983], -1, 0))), (0, 269, ([(10000, 52500), (5250, 5317259), (-5625, 1079106), (1900, 68854), (1925, 3950)], [(1750, 15643), (2000, 46780)], [188177, 191450, 183369, 183343], -1, 0), (1, 135, (4, 190, ([(10000, 52500), (5625, 4139013), (1925, 56090), (1950, 10149), (5600, 768562), (-6050, 3673000)], [(2250, 41613)], [147816, 149920, 144114, 139617], -1, 0), ([(10000, 52500), (5625, 3189707), (2050, 71456), (5650, 1660620), (-6050, 3978170)], [(1750, 11409), (2000, 20068)], [144289, 145272, 140220, 139186], -1, 0)), ([(10000, 52500), (2250, 88927), (5375, 5495028), (-6050, 251911)], [(1625, 70281), (1750, 33159), (2000, 75689)], [176643, 192092, 167484, 163743], -1, 0)))), ([(10000, 52500), (2500, 15105), (2250, 39571), (5375, 5255301), (-6050, 1358633)], [(2000, 187407)], [181035, 202848, 171006, 168301], -1, 0)), (1, 162, (2, 68, (0, 311, (1, 135, (4, 190, (5, 190, ([(10000, 52500), (6000, 1069243), (6125, 4759008), (1925, 271946)], [(1375, 104132), (1500, 9413)], [85551, 94566, 85734, 63788], -1, 0), ([(10000, 52500), (5750, 1584352), (2250, 18118), (-6500, 4897202), (1875, 46529), (5675, 2841704)], [(1750, 3319), (2000, 26735)], [136653, 137578, 135572, 132721], -1, 0)), (2, 34, (0, 300, (1, 121, (4, 211, ([(10000, 52500), (-6125, 990517), (2050, 13300), (2100, 38860), (5675, 4941312), (-2650, 3290215), (-6150, 2370227)], [(1250, 14290), (1375, 18071)], [136924, 139310, 136167, 131715], -1, 0), (5, 155, (2, 17, (0, 295, ([(10000, 52500), (-6125, 3880170), (2125, 22919), (5675, 4846137), (-2680, 3668377)], [(1250, 8810), (1375, 16502)], [137389, 139302, 136703, 132632], -1, 0), ([(10000, 52500), (5750, 4788883), (2250, 5685), (2125, 19846), (-2725, 3488015), (-6150, 1122006), (-6175, 3070669)], [(1250, 6072), (1375, 18396)], [130012, 131879, 129403, 124394], -1, 0)), ([(10000, 52500), (5750, 2761410), (2250, 9258), (-6250, 4820287), (2125, 54603), (5675, 1843244)], [(1000, 2146), (1250, 42094), (1375, 166)], [134647, 137684, 131407, 130965], -1, 0)), (2, 17, ([(10000, 52500), (5750, 399066), (2125, 19848), (5675, 4402064), (-6225, 3899863), (-2680, 3894950)], [(1500, 22555)], [136328, 138120, 135865, 131354], -1, 0), ([(10000, 52500), (5750, 2816242), (2250, 11818), (-6250, 4745165), (2125, 54819), (5675, 1807089)], [(1500, 40957)], [134073, 136935, 130735, 130452], -1, 0)))), (4, 211, ([(10000, 52500), (2050, 3897), (2100, 33477), (5675, 4884819), (-2675, 3341098), (-6150, 1854181), (-6175, 1737718)], [(1375, 30264), (1500, 8748)], [138314, 141409, 137637, 132413], -1, 0), ([(10000, 52500), (5750, 1327112), (2125, 22036), (5675, 3426544), (-6225, 4152098), (-2680, 3222020)], [(1375, 31265), (1500, 941)], [135816, 138326, 134964, 130466], -1, 0))), ([(10000, 52500), (-6250, 2515260), (-2750, 2576612), (5875, 4585819), (-6375, 2489117), (2100, 28390)], [(1250, 12985), (1375, 14340)], [118692, 120722, 118162, 111660], -1, 0)), (0, 300, (1, 121, (4, 211, ([(10000, 52500), (2050, 70624), (2100, 41762), (5650, 4974695), (-6225, 3041989)], [(1000, 11796), (1250, 53334)], [139522, 143806, 136530, 134504], -1, 0), ([(10000, 52500), (5750, 2379353), (2250, 22964), (-6250, 4509810), (2125, 48691), (5675, 2294064)], [(750, 8555), (1250, 43672)], [134542, 137966, 131120, 130458], -1, 0)), ([(10000, 52500), (5750, 3122593), (-6250, 4650783), (2050, 5568), (2100, 45703), (5675, 1527023)], [(750, 187), (1375, 3673), (1500, 69739)], [136474, 142470, 133816, 129178], -1, 0)), ([(10000, 52500), (-6250, 2171810), (-2750, 1291264), (5875, 4517641), (-6375, 3096210), (2050, 5854), (2100, 37054)], [(1000, 1958), (1250, 24478), (1375, 8026)], [120067, 122514, 118848, 113394], -1, 0)))), ([(10000, 52500), (5750, 4448320), (2250, 9649), (-6500, 2800504), (-6375, 2267828), (1875, 7728), (2125, 20184)], [(1625, 79824)], [135221, 142932, 132308, 126501], -1, 0)), ([(10000, 52500), (2250, 143), (-6500, 3205221), (6125, 4225184), (-2875, 2299010), (-6625, 2961392), (2125, 16393)], [(1500, 10160), (1625, 7858)], [97145, 98734, 96950, 87197], -1, 0)), (0, 311, (1, 135, (4, 190, ([(10000, 52500), (5750, 4614921), (2000, 19), (-6500, 1664500), (-6375, 2791899), (1975, 67022)], [(2250, 3397), (2500, 28197)], [133034, 134291, 129597, 124057], -1, 0), ([(10000, 52500), (5750, 4523382), (-6500, 3076955), (-6375, 1681302), (2050, 34851), (2100, 31643)], [(2000, 3132), (2250, 24137)], [130740, 131802, 127286, 124662], -1, 0)), ([(10000, 52500), (5750, 4638262), (2250, 54208), (-6500, 4227787)], [(1625, 1454), (2000, 74019), (2250, 25803)], [133588, 143417, 128956, 122120], -1, 0)), ([(10000, 52500), (-6500, 2655192), (6125, 4186074), (-2875, 1393900), (-6625, 3634547), (2100, 11124), (2125, 18041)], [(2000, 12066), (2250, 5469)], [98227, 99403, 97151, 87905], -1, 0))), ([(10000, 52500), (5750, 3648976), (2500, 8756), (2250, 23088), (-6875, 4912316), (5675, 575919)], [(1750, 122741)], [133409, 146235, 127708, 121149], -1, 0)))))), (0, 166, ([(10000, 52500), (5000, 3089694), (4750, 2247410), (-2000, 5723014)], [(750, 9955)], [226197, 226674, 226893, 226674], -1, 0), (0, 249, ([(10000, 52500), (5250, 3353649), (5000, 2124371), (-2250, 5988698), (-2000, 2915360)], [(1250, 184)], [189352, 189367, 189367, 188368], -1, 0), (1, 108, (0, 290, (1, 54, (0, 269, ([(10000, 52500), (5250, 4220332), (-2500, 7041621), (-2250, 936744), (5375, 1261237), (1875, 29322)], [], [176926, 176926, 176926, 175797], -1, 0), (1, 27, ([(10000, 52500), (5500, 793216), (-2500, 623975), (5375, 4417304), (-2575, 8230466), (-6050, 1406717)], [], [168898, 168898, 168898, 167108], -1, 0), (4, 190, (5, 190, ([(10000, 52500), (5750, 5711456), (-2250, 7534696), (1875, 141832)], [], [117276, 117276, 117276, 107397], -1, 0), ([(10000, 52500), (5500, 1716243), (2250, 3506), (1900, 31357), (2125, 8955), (5525, 3263500), (-2600, 4122405), (-6050, 2956134)], [], [153397, 151280, 153349, 152809], -1, 0)), ([(10000, 52500), (5500, 3386528), (2250, 3077), (1900, 28583), (2125, 8043), (5525, 1617690), (-2600, 4544643), (-6050, 2813497)], [], [154122, 154122, 152255, 153395], -1, 0)))), (2, 54, (0, 269, (1, 81, ([(10000, 52500), (5250, 3584435), (-2500, 8199622), (5375, 1912337), (1875, 22424)], [], [173811, 173811, 173917, 172395], -1, 0), (4, 190, ([(10000, 52500), (5250, 4052924), (-2500, 6861266), (5375, 1435992), (1875, 37865)], [(1125, 10252), (1250, 4981)], [176294, 177311, 176239, 174808], -1, 0), ([(10000, 52500), (5250, 5390026), (-2500, 4742000), (-5625, 559779), (1950, 37941), (1975, 5990)], [(1125, 16432), (1250, 16498)], [181241, 183415, 179823, 181321], -1, 0))), (1, 81, (4, 190, (5, 190, ([(10000, 52500), (-2250, 6771760), (1875, 12020), (1900, 124556), (5650, 5665000)], [(1000, 4637), (1125, 1120)], [128647, 128974, 128765, 121440], -1, 0), ([(10000, 52500), (2250, 5481), (-2625, 3185717), (1900, 37182), (1975, 268), (2125, 9819), (5525, 3971469), (5550, 972454), (-6050, 3169575)], [(2000, 2196)], [152382, 149994, 152166, 151834], -1, 0)), (2, 27, ([(10000, 52500), (1975, 22104), (5525, 2020638), (5550, 3017530), (-2575, 5564324), (-6050, 2782859)], [], [149221, 149221, 148809, 146808], -1, 0), (0, 279, ([(10000, 52500), (5500, 5151274), (1950, 3598), (1975, 24840), (-2575, 5421382), (-5850, 2398186)], [(750, 1255), (1000, 1289)], [152980, 153123, 152223, 151111], -1, 0), ([(10000, 52500), (2000, 23026), (-2625, 5176823), (1975, 4437), (5575, 5031980), (-6050, 2886163)], [(750, 985), (3000, 473)], [145162, 145263, 144529, 142475], -1, 0)))), (4, 190, (5, 190, ([(10000, 52500), (-2250, 3695445), (1900, 136640), (5550, 5618141)], [(1250, 37481), (1375, 22783)], [144304, 148719, 144177, 136449], -1, 0), ([(10000, 52500), (2250, 10135), (1875, 36944), (1975, 4062), (2050, 3760), (2125, 4533), (5550, 3961217), (5575, 919643), (-2650, 1996706), (-6050, 3546568)], [(1750, 14760)], [150920, 149603, 150562, 149954], -1, 0)), (5, 190, (1, 98, (2, 27, (0, 279, (2, 13, ([(10000, 52500), (5500, 4027910), (5375, 1252614), (2050, 2537), (2100, 1373), (-2575, 7796380), (-5850, 1617122)], [(1000, 1768), (1125, 6362)], [155042, 155535, 156069, 151718], -1, 0), (1, 89, ([(10000, 52500), (5500, 5100647), (2000, 17583), (1975, 23490), (-2575, 3933131), (-5850, 2681256)], [(1000, 16488)], [154199, 155124, 153007, 152525], -1, 0), (4, 211, ([(10000, 52500), (5500, 1283307), (-2500, 5274885), (5375, 4257363), (2050, 60153), (2100, 32876)], [(1000, 10760), (1125, 27762)], [159914, 162257, 158559, 157880], -1, 0), ([(10000, 52500), (5500, 5077265), (2125, 47264), (-2575, 3313961), (-5850, 2811995)], [(1000, 20887), (1125, 7590)], [154473, 156096, 152348, 153208], -1, 0)))), (2, 13, ([(10000, 52500), (2125, 2791), (5525, 3232365), (5550, 2027827), (-6050, 1666377), (-2680, 7884841)], [(1000, 1862), (1125, 5158)], [146714, 147135, 147747, 142666], 1, 0), (1, 89, (4, 211, ([(10000, 52500), (-2500, 5434185), (2050, 50194), (2100, 91152), (5600, 5623729)], [(1000, 24639)], [133795, 135150, 132242, 129770], -1, 0), ([(10000, 52500), (2250, 3485), (2125, 44580), (5575, 1140089), (5600, 3814556), (-6050, 3314019), (-2680, 3236012)], [(1000, 17897)], [143752, 144727, 141557, 142042], 7, 0)), (4, 211, ([(10000, 52500), (-2500, 5397168), (2050, 10907), (2100, 115282), (5550, 5601346)], [(1000, 10294), (1125, 27270)], [141190, 143479, 140006, 136940], -1, 0), ([(10000, 52500), (5625, 2752350), (2125, 42017), (5600, 2149732), (-6050, 3627279), (-2680, 2909809)], [(1000, 16567), (1125, 8678)], [142836, 144289, 140955, 140399], 7, 0))))), (2, 41, (0, 279, (1, 89, ([(10000, 52500), (5500, 5108400), (2000, 16147), (1975, 23567), (-2575, 4074084), (-5850, 2642985)], [(1000, 15460)], [153988, 154862, 152844, 152245], -1, 0), (4, 211, ([(10000, 52500), (5500, 1283307), (-2500, 4687949), (5375, 4257363), (2050, 75794), (2100, 26847)], [(1125, 26439), (1250, 13333)], [159795, 162326, 158047, 158088], -1, 0), ([(10000, 52500), (5500, 4958141), (2125, 82294), (-5850, 3478056)], [(1000, 310), (1125, 47220)], [155797, 158477, 151207, 156536], -1, 0))), (1, 89, (4, 211, ([(10000, 52500), (-2500, 5058552), (2050, 61305), (2100, 86244), (5600, 5623729)], [(1000, 26690)], [133709, 135175, 131900, 129904], -1, 0), ([(10000, 52500), (2250, 3649), (5625, 116640), (2125, 47504), (5600, 4814359), (-6050, 3445665), (-2680, 2895502)], [(1000, 18961)], [143341, 144375, 140933, 141788], 10, 0)), (4, 211, ([(10000, 52500), (-2500, 4856859), (2050, 16876), (2100, 122454), (5575, 5613907)], [(1125, 24705), (1250, 15490)], [137771, 140351, 136258, 133356], -1, 0), ([(10000, 52500), (5625, 4862586), (2125, 46825), (-6050, 3847737), (-2680, 2351695)], [(1125, 25651)], [142151, 143707, 139933, 139961], 10, 0)))), (0, 279, (1, 89, ([(10000, 52500), (5500, 5001459), (2000, 16059), (5375, 201850), (1975, 24128), (-5850, 2112444), (-2680, 4594784)], [(750, 741), (1000, 14412)], [152406, 153270, 151203, 150640], 6, 0), (4, 211, ([(10000, 52500), (5500, 1283307), (-2500, 4112073), (5375, 4257363), (2050, 91140), (2100, 20931)], [(1125, 30744), (1250, 12201)], [159669, 162397, 157547, 158295], -1, 0), ([(10000, 52500), (5375, 5099499), (2125, 96394), (-5850, 2394194)], [(1125, 54001)], [167760, 170939, 162384, 170408], -1, 0))), (1, 89, (4, 211, ([(10000, 52500), (-2500, 4868696), (2050, 67177), (2100, 83580), (5600, 5623729)], [(1000, 26930)], [133650, 135164, 131709, 129972], -1, 0), ([(10000, 52500), (2250, 3849), (5625, 2394506), (2125, 51918), (5600, 2505759), (-6050, 3629150), (-2680, 2421423)], [(1000, 17694)], [142269, 143354, 139531, 140966], 6, 0)), (4, 211, ([(10000, 52500), (-2500, 4204388), (2050, 32399), (2100, 117076), (5575, 5613907)], [(1125, 28014), (1250, 16973)], [137733, 140627, 135826, 133591], -1, 0), ([(10000, 52500), (2250, 1965), (5625, 4887964), (2125, 46938), (-6050, 3732047), (-2680, 2436723)], [(1125, 25324)], [141467, 143031, 139203, 139276], 6, 0)))))), (2, 27, (0, 279, (4, 211, ([(10000, 52500), (5500, 1283307), (-2500, 5962353), (5375, 4257363), (2050, 18272), (2100, 61835)], [(1125, 15756), (1250, 20937)], [160374, 162855, 159527, 157610], -1, 0), ([(10000, 52500), (5500, 5119144), (2125, 34041), (-2575, 4222922), (-5850, 2594910)], [(1125, 13040), (1250, 15600)], [154354, 156282, 153104, 151813], -1, 0)), (4, 211, ([(10000, 52500), (5500, 5268372), (2100, 58041), (2125, 34627), (5525, 312505), (-2575, 6178053)], [(1125, 9580), (1250, 26398)], [147641, 150118, 146938, 143328], -1, 0), (2, 13, ([(10000, 52500), (5625, 2298519), (-2625, 3878509), (2125, 27343), (5600, 2630055), (-6050, 3497490)], [(1125, 2444), (1250, 20406)], [143402, 145009, 142539, 139755], -1, 0), ([(10000, 52500), (5625, 4887964), (-2625, 1606338), (2125, 34035), (-2650, 1477816), (-6050, 3732047)], [(1125, 15982), (1250, 13980)], [142494, 144473, 141142, 139035], -1, 0)))), (2, 41, (0, 279, (4, 211, ([(10000, 52500), (5500, 1283097), (-2500, 4678976), (5375, 4257570), (2050, 50341), (2100, 47798)], [(1250, 37783), (1375, 11209)], [160663, 164087, 159165, 158078], -1, 0), ([(10000, 52500), (5500, 4968800), (2125, 78046), (-5850, 3434787)], [(1125, 13968), (1250, 42592)], [156200, 159662, 151910, 156056], -1, 0)), (4, 211, ([(10000, 52500), (-2500, 4716244), (2100, 126208), (5525, 5592541)], [(1250, 38206), (1375, 11458)], [144900, 148363, 143477, 140499], -1, 0), ([(10000, 52500), (2125, 47015), (5650, 4802813), (-2650, 1640103), (-6050, 4209743)], [(1250, 35024), (1375, 997)], [140952, 143341, 138698, 138061], -1, 0))), (0, 279, (4, 211, ([(10000, 52500), (5500, 1283307), (-2500, 2988255), (5375, 4257363), (2050, 92257), (2100, 29882)], [(1250, 43996), (1375, 22632)], [160998, 165622, 158623, 158690], -1, 0), ([(10000, 52500), (5375, 5097600), (2125, 90445), (-5850, 2404919)], [(1125, 12593), (1250, 48553)], [168839, 172904, 163906, 170427], -1, 0)), (4, 211, ([(10000, 52500), (-2500, 1970462), (2050, 69801), (2100, 94108), (5525, 5592541)], [(1250, 42701), (1375, 38252)], [145697, 151316, 142915, 141493], -1, 0), ([(10000, 52500), (2250, 954), (2125, 49387), (5650, 4813493), (-6050, 4162269), (-2680, 1502282)], [(1125, 66), (1250, 36940)], [140559, 143043, 138143, 137804], 6, 0)))))), ([(10000, 52500), (5250, 3671471), (2250, 80614), (5375, 1809478), (1875, 110103), (-6050, 4250)], [], [169813, 160259, 164272, 179122], -1, 0))))), (0, 269, (1, 81, ([(10000, 52500), (5250, 3859495), (-2500, 7816677), (5375, 1634113), (1875, 25879)], [], [174933, 175159, 174933, 173488], -1, 0), (4, 190, (5, 190, ([(10000, 52500), (5250, 2472762), (-2250, 5165002), (5375, 3044095), (1875, 78370)], [(1250, 32306)], [172312, 174832, 172104, 169254], -1, 0), ([(10000, 52500), (5250, 3403217), (2250, 6568), (5375, 1753829), (-5625, 1990721), (1875, 91312)], [(2000, 6625)], [180937, 178944, 180495, 184104], -1, 0)), ([(10000, 52500), (5250, 4407119), (5375, 808404), (-5625, 1739995), (1950, 84382)], [(1125, 28766), (1250, 12758)], [180481, 184034, 176910, 182836], -1, 0))), (1, 81, (4, 190, (5, 190, ([(10000, 52500), (-2250, 5993540), (1875, 95202), (1900, 49788), (5650, 5665000)], [(750, 6640)], [128661, 129208, 128670, 121648], -1, 0), ([(10000, 52500), (2250, 18552), (1875, 72796), (5550, 4839302), (-6050, 3733793)], [], [151754, 149426, 151755, 152384], -1, 0)), ([(10000, 52500), (2000, 38885), (1975, 15780), (5575, 4921070), (-2600, 2676502), (-6050, 3445747)], [], [146183, 146850, 144288, 145244], -1, 0)), (4, 190, (5, 190, ([(10000, 52500), (-2250, 1126076), (1875, 170504), (5600, 5645290)], [(1250, 56650), (1375, 15391)], [137853, 143586, 137219, 129464], -1, 0), ([(10000, 52500), (2250, 20393), (1875, 71039), (5525, 4832991), (-6050, 3659009)], [(2000, 1765)], [156307, 154562, 155934, 156831], -1, 0)), (5, 190, (2, 81, (0, 279, ([(10000, 52500), (5500, 4934608), (2000, 1856), (5375, 386880), (2025, 27057), (-5850, 1489188), (-2680, 5946738)], [(1250, 16329)], [150921, 152141, 150367, 147809], 5, 0), ([(10000, 52500), (2025, 9486), (2050, 18864), (5575, 42380), (5600, 5030082), (-6050, 2783950), (-2680, 4800970)], [(1125, 2044), (1250, 13318)], [141748, 142892, 141231, 137749], 5, 0)), ([(10000, 52500), (5625, 4108270), (2025, 80131), (5600, 733223), (-6050, 3974012)], [], [142307, 145733, 140450, 141334], -1, 0)), ([(10000, 52500), (5250, 3158993), (2250, 56987), (5375, 2220965), (1875, 94462), (-6050, 553205)], [(1750, 3294)], [172218, 169334, 168748, 178214], -1, 0))))))), (1, 54, (0, 311, ([(10000, 52500), (-6375, 3551571), (1875, 21873), (5675, 4803506), (-2680, 4960590)], [], [135761, 135761, 135761, 130895], -1, 0), ([(10000, 52500), (6000, 4352519), (-6500, 2141031), (-2875, 3479022), (-6625, 3271216), (1875, 16825)], [], [106456, 106456, 106456, 98030], -1, 0)), (2, 54, (0, 311, (1, 81, (4, 190, ([(10000, 52500), (-6375, 3436241), (1875, 21481), (5675, 4831856), (-2700, 4886982), (-2680, 211461)], [], [135174, 135174, 135273, 130266], -1, 0), ([(10000, 52500), (5750, 1320629), (2000, 4584), (-6375, 3676310), (2025, 19909), (5675, 3467436), (-2700, 4754416)], [], [132159, 132159, 131659, 128057], -1, 0)), (4, 190, (5, 190, ([(10000, 52500), (6125, 5836635), (1900, 253310), (1925, 22350)], [(1250, 33824), (1375, 75881)], [83198, 91569, 84215, 60926], -1, 0), ([(10000, 52500), (2250, 13973), (-6500, 3463973), (-6375, 792975), (1875, 6900), (1900, 22674), (1975, 1563), (2050, 3071), (2100, 784), (5675, 4584965), (-2700, 2323936)], [(1750, 11861)], [136489, 135571, 136273, 133535], -1, 0)), (5, 190, (1, 98, (2, 27, (0, 300, (2, 13, ([(10000, 52500), (2250, 1991), (-6125, 517807), (2125, 1015), (5675, 4994474), (-6150, 2600503), (-2680, 6533431)], [(1000, 3212), (1125, 2690)], [134322, 134663, 135317, 129006], 1, 0), (1, 89, ([(10000, 52500), (2025, 18866), (2050, 472), (5675, 4924638), (-6150, 955185), (-6175, 2454290), (-2680, 5271079)], [], [134752, 134752, 134608, 130488], 7, 0), (4, 211, ([(10000, 52500), (-2500, 4937283), (5875, 5723811), (2125, 210290)], [(1000, 19860), (1125, 20264)], [102337, 104708, 101229, 92985], -1, 0), ([(10000, 52500), (5750, 17666), (2250, 4705), (-6250, 4006610), (2125, 37160), (5675, 4745128), (-2680, 2820694)], [(1000, 7637), (1125, 14679)], [136230, 137565, 134571, 132952], 7, 0)))), ([(10000, 52500), (2250, 1906), (-6250, 3842692), (-2750, 5214136), (5875, 4722295), (-6375, 645690), (2125, 2247)], [(1000, 1752)], [116162, 116263, 116811, 109088], -1, 0)), (2, 41, (0, 300, (1, 89, (4, 211, ([(10000, 52500), (6000, 5783478), (-2500, 3987283), (2100, 251351)], [(1000, 34395)], [85588, 87443, 83521, 75632], -1, 0), ([(10000, 52500), (2250, 3583), (-6250, 4046610), (2125, 40623), (5675, 4752993), (-2680, 2793053)], [(1000, 15982)], [135919, 136800, 133919, 133249], 10, 0)), (4, 211, ([(10000, 52500), (-2500, 3405149), (5875, 5723811), (2100, 101311), (2125, 130944)], [(1125, 37109), (1250, 16796)], [102634, 105997, 100676, 93540], -1, 0), ([(10000, 52500), (5750, 424406), (2250, 4982), (-6250, 4126108), (2125, 40906), (5675, 4315185), (-2680, 2438959)], [(1125, 22920)], [135692, 137096, 133762, 132638], 10, 0))), ([(10000, 52500), (-6250, 3251482), (-2750, 3829591), (5875, 4647372), (-6375, 1523596), (2050, 11780), (2100, 8360)], [(1125, 4379)], [117095, 117377, 116921, 110644], -1, 0)), (0, 300, (1, 89, ([(10000, 52500), (2025, 22538), (5675, 4910788), (-6175, 2248141), (-6200, 1204983), (-2680, 4984347)], [(3000, 1325)], [134675, 134813, 134386, 130529], 6, 0), (4, 211, ([(10000, 52500), (-2500, 1275997), (5875, 5723811), (2100, 265040)], [(1125, 46262), (1250, 24255)], [102585, 106973, 99356, 94319], -1, 0), ([(10000, 52500), (5750, 697095), (2250, 4958), (-6250, 4132212), (2125, 41105), (5675, 4044267), (-2680, 2434780)], [(1000, 566), (1125, 21720)], [135038, 136421, 133081, 131968], 6, 0))), ([(10000, 52500), (-6250, 2884481), (5875, 4602463), (-6375, 2061660), (2050, 9991), (2100, 8232), (-2680, 3819791)], [(3000, 1950)], [117706, 117926, 117651, 111322], 6, 0)))), (2, 27, (0, 300, (4, 211, ([(10000, 52500), (5875, 5730432), (2125, 180534), (-2575, 5802936)], [(1125, 2244), (1250, 39626)], [102538, 105495, 102648, 91561], -1, 0), ([(10000, 52500), (5750, 259255), (2250, 5397), (2125, 27661), (5675, 4549448), (-6225, 3860093), (-2680, 3387363)], [(1125, 10860), (1250, 14052)], [136048, 137729, 135003, 131746], -1, 0)), ([(10000, 52500), (-6250, 2725301), (-2750, 2531816), (5875, 4582984), (-6375, 2295035), (2050, 9102), (2100, 22774)], [(1125, 7955), (1250, 14622)], [118554, 120093, 117991, 112022], -1, 0)), (2, 41, (0, 300, (4, 211, ([(10000, 52500), (5875, 5727835), (2125, 230840), (-2575, 2718211)], [(1250, 39333), (1375, 36890)], [103301, 108557, 101231, 93134], -1, 0), ([(10000, 52500), (5750, 1162828), (2250, 6257), (2125, 36132), (5675, 3586994), (-6225, 4159837), (-2680, 2398664)], [(1250, 24365), (1375, 5829)], [135255, 137346, 133620, 131309], -1, 0)), ([(10000, 52500), (-6250, 2658992), (-2750, 2815131), (5875, 4604414), (-6375, 2274088), (2050, 5158), (2100, 25050)], [(1250, 17080), (1375, 431)], [117804, 119037, 117255, 111318], -1, 0)), (0, 300, (4, 211, ([(10000, 52500), (5875, 5727835), (2100, 193288), (2125, 78158)], [(1250, 47862), (1375, 58609)], [104214, 111595, 100850, 94227], -1, 0), ([(10000, 52500), (5750, 1221941), (2250, 6486), (-6250, 4316706), (2125, 42243), (5675, 3482389), (-2680, 1778697)], [(1250, 30374), (1375, 3282)], [135349, 137650, 133303, 131770], 6, 0)), ([(10000, 52500), (-6250, 2423205), (5875, 4573909), (-6375, 2626834), (2050, 2107), (2100, 25674), (-2680, 2863695)], [(1250, 12716), (1375, 3142)], [118340, 119486, 117885, 111769], 6, 0))))), ([(10000, 52500), (2500, 26258), (2250, 35477), (-6500, 3474826), (5625, 595966), (1875, 74760), (5650, 4162320)], [], [134592, 129242, 131658, 136131], -1, 0)))), ([(10000, 52500), (2250, 1509), (-6500, 4147464), (6125, 4302964), (-2875, 3193954), (-6625, 1770815), (2125, 12209)], [(1250, 2594), (1375, 355)], [95537, 95753, 95593, 86063], -1, 0)), (0, 311, (1, 81, (4, 190, (5, 190, ([(10000, 52500), (6250, 5884877), (-2250, 3463603), (1875, 5559), (1900, 287465)], [(750, 12098)], [63189, 64181, 63201, 44800], -1, 0), ([(10000, 52500), (5750, 1377820), (2250, 15732), (-6500, 4901745), (1875, 58721), (5675, 3043723)], [], [135202, 133387, 135207, 133458], -1, 0)), ([(10000, 52500), (5750, 1798156), (2000, 4540), (-6375, 3869610), (2025, 26611), (5675, 2948008), (-2700, 4076291)], [(750, 2402)], [131820, 132015, 131050, 127951], -1, 0)), (4, 190, (5, 190, ([(10000, 52500), (6000, 2394692), (6125, 3422757), (1925, 278119)], [(1250, 38849), (1375, 44506)], [86352, 93344, 86245, 67420], -1, 0), ([(10000, 52500), (2250, 20484), (-6500, 4776558), (1875, 57708), (5675, 4433935)], [(2000, 453)], [138861, 137381, 138547, 137130], -1, 0)), (5, 190, (2, 81, (0, 300, ([(10000, 52500), (5750, 131587), (-6250, 3530697), (2050, 19970), (2100, 6387), (5675, 4742918), (-2680, 4308159)], [(1125, 521), (1250, 12740), (1375, 354)], [134709, 135741, 134296, 129852], 5, 0), ([(10000, 52500), (-6250, 2356798), (5875, 4595108), (-6375, 2606579), (2050, 881), (2100, 23571), (-2680, 3232537)], [(1125, 619), (1250, 10567)], [117736, 118584, 117395, 111087], 5, 0)), ([(10000, 52500), (5750, 4544031), (-6500, 1426201), (-6375, 3328373), (2050, 70443), (2100, 5240)], [], [128285, 131295, 126671, 125633], -1, 0)), ([(10000, 52500), (2500, 29441), (2250, 32520), (-6500, 3408494), (1875, 67471), (5650, 4777854)], [(1750, 8122)], [135121, 132953, 132860, 135292], -1, 0)))), ([(10000, 52500), (-6500, 3866056), (6125, 4298512), (-2875, 3061489), (-6625, 2059108), (2050, 3024), (2100, 12338)], [(1000, 1649), (1250, 1681)], [95408, 95692, 95464, 85909], -1, 0))))), (0, 290, (1, 162, (2, 68, (0, 269, ([(10000, 52500), (5250, 5355839), (-2500, 4478399), (-5625, 775680), (1875, 29310)], [(1375, 21322), (1500, 30453)], [184067, 188273, 183179, 181944], -1, 0), (1, 135, (4, 190, (5, 190, ([(10000, 52500), (5500, 5591290), (1900, 161510)], [(1250, 18706), (1375, 77716)], [152947, 160417, 150619, 145104], -1, 0), ([(10000, 52500), (2250, 18344), (1875, 53478), (5575, 1305508), (5600, 3482509), (-6050, 4103432)], [(1750, 35226)], [149823, 150765, 148544, 147320], -1, 0)), (2, 34, (0, 279, (1, 121, (4, 211, (5, 155, (2, 17, ([(10000, 52500), (5500, 1283307), (5375, 4257363), (2050, 3615), (2100, 55510), (-2575, 6553493)], [(1250, 2377), (1375, 35920)], [160818, 163798, 160378, 157182], -1, 0), ([(10000, 52500), (5500, 1283307), (5375, 4257363), (2050, 26517), (2100, 54417), (-2575, 5181887)], [(1250, 47932), (1375, 6752)], [161037, 164894, 159807, 157729], -1, 0)), ([(10000, 52500), (5500, 5221628), (2050, 33419), (2100, 1396), (-2575, 5026136), (-5850, 2038999)], [(1500, 30212)], [153221, 155533, 152800, 149438], -1, 0)), ([(10000, 52500), (5500, 4810074), (-2575, 2626906), (-5850, 4321486)], [(1250, 18885), (1375, 6603)], [159192, 160998, 157524, 157700], -1, 0)), ([(10000, 52500), (5500, 5100331), (2000, 1974), (2025, 23626), (-2575, 4008553), (-5850, 2700007)], [(1375, 35276), (1500, 5952)], [156277, 159521, 155491, 152205], -1, 0)), (1, 121, (4, 211, (5, 155, ([(10000, 52500), (5500, 5268372), (2100, 3379), (2125, 84421), (5525, 312505), (-2575, 6172282)], [(1250, 7205), (1375, 38389)], [148602, 152100, 148001, 143318], -1, 0), (2, 17, (0, 284, ([(10000, 52500), (2050, 9188), (2100, 28256), (5525, 2854967), (5550, 2327470), (-2600, 5125483), (-5925, 2205894)], [(1500, 25176)], [149628, 151550, 149383, 145697], -1, 0), ([(10000, 52500), (-2625, 4826722), (2050, 6406), (2100, 30844), (5575, 4463421), (5600, 633498), (-6050, 2566130)], [(1500, 24672)], [145525, 147411, 145292, 141194], -1, 0)), ([(10000, 52500), (2050, 33826), (2100, 33153), (5550, 5139309), (-2600, 3303179), (-6050, 2293819)], [(1500, 48948)], [148833, 152092, 147655, 144857], -1, 0))), (5, 155, (2, 17, (0, 284, ([(10000, 52500), (-2625, 4382387), (2125, 25661), (5550, 5063763), (-5925, 2888128)], [(1250, 11158), (1375, 16708)], [149508, 151604, 148722, 145916], -1, 0), (1, 114, ([(10000, 52500), (5625, 4080504), (2125, 24769), (5650, 839719), (-2650, 3844676), (-6050, 3575641)], [(1250, 14276), (1375, 11351)], [141878, 143776, 141110, 137689], -1, 0), ([(10000, 52500), (5625, 4175548), (2125, 23308), (5650, 747640), (-2650, 3894616), (-6050, 3560502)], [(1250, 5783), (1375, 21124)], [142058, 144118, 141355, 137661], -1, 0))), ([(10000, 52500), (5625, 3196230), (2125, 36214), (5650, 1666097), (-2650, 2587148), (-6050, 3880246)], [(1125, 4723), (1250, 32431)], [142280, 144814, 140713, 138575], -1, 0)), (2, 17, (0, 284, ([(10000, 52500), (-2625, 4739352), (2125, 22193), (5550, 5078262), (-5925, 2809753)], [(1500, 24733)], [149278, 151234, 148749, 145534], -1, 0), ([(10000, 52500), (5625, 4942384), (2125, 20622), (-2650, 4240286), (-6050, 3457426)], [(1500, 23287)], [142036, 143879, 141543, 137639], -1, 0)), ([(10000, 52500), (2125, 43457), (5650, 4801453), (-2650, 1668768), (-6050, 4216204)], [(1500, 46742)], [141526, 144369, 139447, 138083], -1, 0)))), (4, 211, (5, 155, ([(10000, 52500), (5500, 5268372), (2125, 118767), (5525, 312505)], [(1500, 230108)], [163325, 183678, 158946, 145886], -1, 0), (2, 17, ([(10000, 52500), (-2625, 736418), (2050, 6806), (2100, 24749), (5575, 5045015), (-2600, 3705893), (-6050, 2825614)], [(1500, 32001)], [147286, 149934, 146919, 142510], -1, 0), ([(10000, 52500), (2050, 35833), (2100, 59196), (5575, 5042041), (-6050, 2839449)], [(1500, 105352)], [149977, 157315, 146886, 144437], -1, 0))), (5, 155, ([(10000, 52500), (2250, 18381), (2125, 15865), (5650, 4818837), (-6050, 4147713)], [(1500, 129429)], [149135, 160582, 146119, 138178], -1, 0), ([(10000, 52500), (5625, 3321969), (-2625, 3838672), (2125, 22193), (5600, 1598436), (-6050, 3553509)], [(1500, 30049)], [143722, 146120, 143000, 139178], -1, 0))))), (0, 279, (1, 121, (4, 211, ([(10000, 52500), (5500, 2292059), (5375, 3124259), (2050, 99022), (2100, 41053), (-5850, 744583)], [(1375, 102488)], [161630, 169112, 157885, 158553], -1, 0), ([(10000, 52500), (5375, 5100367), (2125, 84851), (-5850, 2396342)], [(1250, 35354), (1375, 36679)], [169729, 174700, 165037, 170265], -1, 0)), ([(10000, 52500), (2000, 20945), (5375, 5085571), (2025, 33687), (-5850, 2490360)], [(1500, 28588), (1625, 83926)], [174725, 184236, 171524, 170303], -1, 0)), (1, 121, (4, 211, ([(10000, 52500), (2050, 85970), (2100, 47109), (5525, 3107512), (5550, 2123957), (-6050, 1804872)], [(1250, 25069), (1375, 58791)], [150194, 156169, 146899, 146664], -1, 0), ([(10000, 52500), (2125, 53352), (5675, 4723283), (-2675, 437730), (-6050, 4658359)], [(1250, 18760), (1375, 27857)], [140095, 143401, 137320, 137012], -1, 0)), ([(10000, 52500), (2050, 40546), (2100, 4966), (5675, 4740195), (-6050, 4585147)], [(1500, 20685), (1625, 59826)], [143005, 149844, 140762, 136693], -1, 0))))), ([(10000, 52500), (5625, 996098), (1875, 7782), (2125, 30198), (5650, 3764115), (-6050, 4422608)], [(1500, 105308)], [147972, 156610, 144636, 139983], -1, 0))), (0, 269, ([(10000, 52500), (5250, 4811258), (5375, 448502), (-5625, 1454757), (1875, 51070), (1900, 14151)], [(1375, 45825), (1500, 51072)], [185327, 193343, 183204, 183041], -1, 0), (1, 135, (4, 190, ([(10000, 52500), (1875, 24572), (1900, 50495), (5550, 572774), (5575, 4321465), (-6050, 3554606)], [(1375, 7081), (2000, 26537)], [151504, 156666, 150484, 147521], -1, 0), (2, 101, (0, 279, ([(10000, 52500), (2000, 40032), (5375, 5176447), (2025, 45408), (-5850, 2026106)], [(1375, 45871), (1500, 9049)], [168814, 174920, 165771, 168179], -1, 0), (1, 121, ([(10000, 52500), (2050, 71881), (5650, 1953734), (5675, 2861347), (-6050, 4208742)], [(1375, 18310)], [139321, 143318, 137086, 136188], -1, 0), ([(10000, 52500), (5625, 4868033), (2050, 15485), (2100, 45842), (-6050, 3870801)], [(1375, 24491), (1625, 62241)], [145649, 153233, 143119, 139985], -1, 0))), ([(10000, 52500), (5375, 5373294), (2100, 38103), (2125, 90730), (-6050, 797125)], [], [164671, 174737, 162999, 166277], -1, 0))), ([(10000, 52500), (5500, 5039119), (2250, 17991), (1875, 4195), (2125, 40743), (-6050, 2741468)], [(1750, 131675)], [160677, 173263, 156770, 153481], -1, 0)))), ([(10000, 52500), (2500, 15105), (2250, 39571), (5375, 5255301), (-6050, 1358633)], [(2000, 187407)], [181035, 202848, 171006, 168301], -1, 0)), (1, 162, (2, 68, (0, 311, (1, 135, (4, 190, (5, 190, ([(10000, 52500), (6000, 1069243), (6125, 4759008), (1925, 271946)], [(1375, 104132), (1500, 9413)], [85551, 94566, 85734, 63788], -1, 0), ([(10000, 52500), (5750, 1584352), (2250, 18118), (-6500, 4897202), (1875, 46529), (5675, 2841704)], [(1750, 3319), (2000, 26735)], [136653, 137578, 135572, 132721], -1, 0)), (2, 34, (0, 300, (1, 121, (4, 211, ([(10000, 52500), (-6125, 990517), (2050, 13300), (2100, 38860), (5675, 4941312), (-2650, 3290215), (-6150, 2370227)], [(1250, 14290), (1375, 18071)], [136924, 139310, 136167, 131715], -1, 0), (5, 155, (2, 17, (0, 295, ([(10000, 52500), (-6125, 3880170), (2125, 22919), (5675, 4846137), (-2680, 3668377)], [(1250, 8810), (1375, 16502)], [137389, 139302, 136703, 132632], -1, 0), ([(10000, 52500), (5750, 4788883), (2250, 5685), (2125, 19846), (-2725, 3488015), (-6150, 1122006), (-6175, 3070669)], [(1250, 6072), (1375, 18396)], [130012, 131879, 129403, 124394], -1, 0)), ([(10000, 52500), (5750, 1064676), (2250, 6668), (2125, 31862), (5675, 3700204), (-6225, 4090146), (-2680, 2594504)], [(1250, 35316)], [135615, 138060, 134208, 131129], -1, 0)), (2, 17, ([(10000, 52500), (5750, 399066), (2125, 19848), (5675, 4402064), (-6225, 3899863), (-2680, 3894950)], [(1500, 22555)], [136328, 138120, 135865, 131354], -1, 0), ([(10000, 52500), (5750, 674238), (2250, 3801), (2125, 26678), (5675, 4106205), (-6225, 4003123), (-2680, 3159304)], [(1500, 30648)], [136137, 138326, 135171, 131475], -1, 0)))), (4, 211, ([(10000, 52500), (2050, 3897), (2100, 33477), (5675, 4884819), (-2675, 3341098), (-6150, 1854181), (-6175, 1737718)], [(1375, 30264), (1500, 8748)], [138314, 141409, 137637, 132413], -1, 0), ([(10000, 52500), (5750, 1327112), (2125, 22036), (5675, 3426544), (-6225, 4152098), (-2680, 3222020)], [(1375, 31265), (1500, 941)], [135816, 138326, 134964, 130466], -1, 0))), ([(10000, 52500), (-6250, 2515260), (-2750, 2576612), (5875, 4585819), (-6375, 2489117), (2100, 28390)], [(1250, 12985), (1375, 14340)], [118692, 120722, 118162, 111660], -1, 0)), (0, 300, (1, 121, (4, 211, ([(10000, 52500), (2050, 65313), (2100, 45030), (5650, 1490378), (5675, 3478925), (-6150, 3203925)], [(1250, 16746), (1375, 53157)], [138394, 143449, 135816, 133474], -1, 0), ([(10000, 52500), (5750, 2430151), (2250, 8246), (2125, 46084), (5675, 2234534), (-6225, 4591215), (-2680, 928871)], [(1250, 13955), (1375, 29257)], [134659, 137772, 132249, 130783], -1, 0)), ([(10000, 52500), (5750, 3204712), (-6250, 4996088), (2050, 36483), (2100, 5364), (5675, 1363564)], [(1500, 18882), (1625, 55285)], [137383, 143703, 135351, 130706], -1, 0)), ([(10000, 52500), (-6250, 2357866), (-2750, 2067615), (5875, 4565456), (-6375, 2724583), (2050, 155), (2100, 34827)], [(1375, 19991), (1500, 9518)], [118990, 121325, 118205, 112144], -1, 0)))), ([(10000, 52500), (5750, 4448320), (2250, 9649), (-6500, 2800504), (-6375, 2267828), (1875, 7728), (2125, 20184)], [(1625, 79824)], [135221, 142932, 132308, 126501], -1, 0)), ([(10000, 52500), (2250, 143), (-6500, 3205221), (6125, 4225184), (-2875, 2299010), (-6625, 2961392), (2125, 16393)], [(1500, 10160), (1625, 7858)], [97145, 98734, 96950, 87197], -1, 0)), (0, 311, (1, 135, (4, 190, ([(10000, 52500), (5750, 3973088), (-6375, 4785043), (1900, 51843), (1925, 10437), (5675, 572306)], [(1375, 16980), (2500, 15083)], [133800, 138043, 132994, 128210], -1, 0), (2, 101, (0, 300, (1, 121, (4, 211, ([(10000, 52500), (-6250, 2400215), (5625, 3983003), (2050, 44390), (2100, 92677), (5650, 1116667)], [(1375, 31239)], [138474, 143684, 135685, 135029], -1, 0), ([(10000, 52500), (5750, 2801374), (2250, 25453), (-6250, 4469846), (2125, 50919), (5675, 1886438)], [(1375, 29923), (1500, 152)], [132168, 136138, 129066, 129190], -1, 0)), ([(10000, 52500), (5750, 3122593), (-6250, 4650783), (2050, 13001), (2100, 40557), (5675, 1527023)], [(1375, 19049), (1500, 4571), (1625, 51241)], [135525, 142073, 133355, 129150], -1, 0)), ([(10000, 52500), (-6250, 1368069), (5875, 4464059), (-6375, 4098995), (2050, 19212), (2100, 39059)], [(1375, 26567), (1500, 9611)], [119999, 123598, 118334, 114095], -1, 0)), ([(10000, 52500), (5750, 2331978), (2250, 21233), (-6500, 3921763), (2125, 72501), (5675, 2358656)], [], [129863, 136311, 128760, 126831], -1, 0))), ([(10000, 52500), (5750, 3380203), (2250, 32314), (-6500, 4459162), (1875, 4564), (2125, 16737), (5675, 1185723)], [(1750, 100593)], [134386, 144013, 131422, 125825], -1, 0)), ([(10000, 52500), (-6500, 3163063), (6125, 4220713), (-2875, 2239357), (-6625, 3018162), (2100, 1925), (2125, 15181)], [(1500, 10158), (1625, 7896)], [97214, 98844, 97000, 87282], -1, 0))), ([(10000, 52500), (5750, 3648976), (2500, 8756), (2250, 23088), (-6875, 4912316), (5675, 575919)], [(2000, 110234)], [133409, 146235, 127708, 121149], -1, 0)))))))
def local_bounds():
    require(1-B>=Q('.804') and Q(1,2)-B>=Q('.304'))
    check_circle()
    proof(23000,FOUR)
    for j,t in enumerate(ranks(2600)+[436],1):
        require(threshold(j,t)>Q('.0026'))
    five(2600,23000,FIVE)
    return [Q(d,10**6) for d in [804000,304000,108170,23000,2600]]


def fan_tips(k,d,t):
    require((k,d,t)==(Q('1.174'),Q('.359'),Q('.87')))
    # The spherical cone contains the entire central cap above .94282.
    require(Q('.94282')**2>Q(8,9) and Q('.81649')**2<Q(2,3))
    require((3*B-Q(1,2))/2<Q('.043871'))
    require(C==10**8)
    cap=Q(5250,10**6)
    def low(z):return Q(isqrt(z.numerator*C*C//z.denominator),C)
    def up(z):return low(z)+Q(1,C)
    worst=None
    for i in range(81500,87000,2):
        l,h=Q(i,100000),Q(i+2,100000)
        m=(k*k-h*h-d*d)/(2*d)
        require(0<m<h)
        tangent=up(h*h-m*m)
        total=0
        for g,mass in [(81649,15281),(94282,8590),(96000,10000),(98000,10000)]:
            y=Q(g,100000)
            u=max(Q(0),m*y-tangent*up(1-y*y))
            a=up(t*t-l*l+u*u)-u
            b=low(1-h*h+u*u)
            c=up(1-l*l+u*u)
            require(c>b>u)
            diff=a**3*c/(b-u)**2-cap
            # If the upper error is negative, use a *lower* area bound.
            excess=diff*((c-u)**2/b if diff>0 else (1-h)**2)
            if g==81649:excess=max(0,excess)
            total+=mass*excess
        require(total<0)
        if worst is None or total>worst:worst=total
    print("Cone excess upper trillionths",int(worst*10**6)+1,flush=True)


def tips(k,d,t):
    # Vertex distance in [l,h]. The axial direction and cone directions
    # have dot product at least sqrt(2/3). Bound the off-axis projection.
    require(k-d==Q('.815') and t==Q('.87'))
    require(Q('.816')**2<Q(2,3) and Q('.578')**2>Q(1,3))
    require(t<1 and k>d)
    def lo(x):
        require(x>=0)
        return Q(isqrt(x.numerator*C*C//x.denominator),C)
    def hi(x):return lo(x)+Q(1,C)
    top=Q(0)
    for i in range(8150,8700):
        l,h=Q(i,10000),Q(i+1,10000)
        m=(k*k-h*h-d*d)/(2*d)
        require(0<m<=h)
        u=max(Q(0),Q('.816')*m-Q('.578')*hi(h*h-m*m))
        a=hi(t*t-l*l+u*u)-u
        b=lo(1-h*h+u*u)-u
        require(b>0)
        cost=a**3*hi(1-l*l+u*u)/b**2
        top=max(top,cost)
    print('Apex cost in millionths',int(top*10**6)+1)
    require(top<Q('.0056'))


INNER = [
    ((0, 81, 99, 0, 18, 23300), [708, 1000, 302, 370, 0, 68], [([708, 744, 302, 370, 0, 68], ([(7260, 1205947), (7440, 7100284)], [((7000, 8000, 9000, 10000), 1501228)], [0, 0, 0], [42165, 242566, -363213], [(2, 4000, 1060836)])), ([744, 762, 302, 370, 0, 68], ([(7530, 447945), (7620, 8057501)], [((7000, 8000, 9000, 10000), 1532458)], [0, 0, 0], [-4822, 199123, -457956], [(2, 4000, 1099447)])), ([762, 781, 302, 370, 0, 68], ([(7750, 4125847), (7715, 3805202)], [((8000, 9000, 10000), 2590366)], [0, 0, 0], [-101871, 88762, -639175], [(2, 4000, 1057040)])), ([781, 854, 302, 370, 0, 68], ([(8250, 102893), (8200, 1229500)], [((8000, 9000, 10000), 11343707)], [0, 0, 0], [-484304, -327528, -1573061], [(2, 4000, 683652)])), ([854, 1000, 302, 370, 0, 68], ([(8750, 1476811), (8700, 357577)], [((8000, 9000, 10000), 11022762)], [0, 0, 0], [-520126, -380200, -1630198], [(2, 4000, 616160)]))]),
    ((1, 81, 99, 0, 18, 23300), [708, 1000, 302, 370, 0, 68], [([708, 744, 302, 370, 0, 68], ([(7260, 1205947), (7440, 7100284)], [((7000, 8000, 9000, 10000), 1501228)], [0, 0, 0], [242566, 42165, -363213], [(2, 4000, 1060836)])), ([744, 762, 302, 370, 0, 68], ([(7530, 447945), (7620, 8057501)], [((7000, 8000, 9000, 10000), 1532458)], [0, 0, 0], [199123, -4822, -457956], [(2, 4000, 1099447)])), ([762, 781, 302, 370, 0, 68], ([(7750, 4125847), (7715, 3805202)], [((8000, 9000, 10000), 2590366)], [0, 0, 0], [88762, -101871, -639175], [(2, 4000, 1057040)])), ([781, 854, 302, 370, 0, 68], ([(8250, 102893), (8200, 1229500)], [((8000, 9000, 10000), 11343707)], [0, 0, 0], [-327528, -484304, -1573061], [(2, 4000, 683652)])), ([854, 1000, 302, 370, 0, 68], ([(8750, 1476811), (8700, 357577)], [((8000, 9000, 10000), 11022762)], [0, 0, 0], [-380200, -520126, -1630198], [(2, 4000, 616160)]))]),
    ((0, 81, 108, 13, 27, 24300), [708, 1000, 302, 403, 48, 101], [([708, 744, 302, 403, 48, 101], ([(7260, 252732), (7440, 8171121)], [((7000, 8000, 9000, 10000), 1259405)], [0, 0, 0], [65782, 262400, -316747], [(2, 4000, 881739)])), ([744, 762, 302, 403, 48, 101], ([(7625, 9431127)], [((7000, 8000, 9000, 10000), 284211)], [0, 0, 0], [58316, 241409, -314006], [(2, 4000, 857969)])), ([762, 781, 302, 403, 48, 101], ([(7750, 6991937), (7810, 1110153)], [((8000, 9000, 10000), 2205828)], [0, 0, 0], [-59538, 133636, -564745], [(2, 4000, 873112)])), ([781, 799, 302, 403, 48, 101], ([(7900, 4898437), (7990, 2942870)], [((8000, 9000, 10000), 2749343)], [0, 0, 0], [-113089, 84716, -689678], [(2, 4000, 882544)])), ([799, 817, 302, 403, 48, 101], ([(8170, 484472), (8150, 7381426)], [((8000, 9000, 10000), 3014362)], [0, 0, 0], [-168731, 26657, -808862], [(2, 4000, 872311)])), ([817, 835, 302, 403, 48, 101], ([(8350, 2075499), (8300, 6147710)], [((8000, 9000, 10000), 2847378)], [0, 0, 0], [-207431, -20265, -876228], [(2, 4000, 848183)])), ([835, 854, 302, 403, 48, 101], ([(8500, 4854668), (8450, 3563667)], [((8000, 9000, 10000), 2882154)], [0, 0, 0], [-252515, -73000, -963258], [(2, 4000, 822966)])), ([854, 890, 302, 403, 48, 101], ([(8650, 1662367), (8700, 6793424)], [((8000, 9000, 10000), 3196116)], [0, 0, 0], [-320571, -154070, -1096668], [(2, 4000, 775967)])), ([890, 927, 302, 403, 48, 101], ([(9000, 8219976), (8950, 904672)], [((8000, 9000, 10000), 2860615)], [0, 0, 0], [-383182, -224344, -1232090], [(2, 2500, 78127), (2, 4000, 682090)])), ([927, 1000, 302, 403, 48, 101], ([(9500, 2454512), (9270, 7181265), (9375, 693820)], [((8000, 9000, 10000), 2042236)], [0, 0, 0], [-453907, -307362, -1389619], [(2, 2500, 235475), (2, 4000, 503611)]))]),
    ((0, 81, 108, 27, 81, 24900), [708, 1000, 302, 403, 100, 303], [([708, 744, 302, 403, 100, 303], ([(7260, 4496540), (7440, 4585019)], [], [0, 0, 0], [187778, 381109, -79912], [(2, 2500, 228740), (2, 4000, 751171)])), ([744, 781, 302, 403, 100, 303], ([(7750, 3864757), (7625, 5718674)], [], [0, 0, 0], [84553, 263299, -262094], [(2, 2500, 373452), (2, 4000, 575397)])), ([781, 817, 302, 403, 100, 303], ([(8000, 9868549), (7990, 224095)], [], [0, 0, 0], [-18106, 148779, -454172], [(2, 2500, 308074), (2, 4000, 442432), (2, 5500, 135256)])), ([817, 835, 302, 403, 100, 303], ([(8250, 4102704), (8260, 6366397)], [], [0, 0, 0], [-89243, 72556, -609692], [(2, 2500, 253161), (2, 4000, 335854), (2, 5500, 258613)])), ([835, 854, 302, 403, 100, 303], ([(8445, 6699962), (8400, 4043462)], [], [0, 0, 0], [-143111, 13460, -717299], [(2, 2500, 171442), (2, 4000, 261632), (2, 5500, 372249)])), ([854, 890, 302, 403, 100, 303], ([(8650, 10643932), (8700, 490123)], [], [0, 0, 0], [-221594, -74551, -864775], [(2, 2500, 95314), (2, 4000, 48566), (2, 5500, 586287)])), ([890, 927, 302, 403, 100, 303], ([(9000, 6464611), (8950, 5189233)], [], [0, 0, 0], [-319464, -180212, -1079466], [(2, 2500, 6100), (2, 5500, 190458), (2, 6500, 456585)])), ([927, 1000, 302, 403, 100, 303], ([(9270, 10194739), (9635, 2048251)], [], [0, 0, 0], [-417631, -310127, -1325510], [(2, 6500, 198753), (2, 7500, 345420)]))]),
    ((0, 81, 108, 54, 81, 27600), [708, 1000, 302, 403, 201, 303], [([708, 744, 302, 403, 201, 303], ([(7260, 4496540), (7440, 4585019)], [], [0, 0, 0], [216196, 328833, -82855], [(2, 2500, 492719), (2, 4000, 357207)])), ([744, 781, 302, 403, 201, 303], ([(7750, 3864757), (7625, 5718674)], [], [0, 0, 0], [120359, 202553, -264024], [(2, 2500, 518495), (2, 4000, 262845)])), ([781, 799, 302, 403, 201, 303], ([(7900, 7868778), (7990, 2070132)], [], [0, 0, 0], [30681, 148165, -405947], [(2, 6500, 563728), (2, 7500, 131275)])), ([799, 817, 302, 403, 201, 303], ([(8125, 9822180), (8150, 610960)], [], [0, 0, 0], [-45951, -2231, -576327], [(2, 10000, 481143)])), ([817, 854, 302, 403, 201, 303], ([(8300, 4682148), (8350, 5954041)], [], [0, 0, 0], [-89122, -37986, -660499], [(2, 10000, 509374)])), ([854, 890, 302, 403, 201, 303], ([(8650, 10562296), (8700, 544744)], [], [0, 0, 0], [-143137, -174787, -848463], [(0, 8500, 15797), (2, 10000, 362603)])), ([890, 927, 302, 403, 201, 303], ([(9000, 6429257), (8950, 5052022)], [], [0, 0, 0], [-223323, -253561, -990671], [(0, 9000, 96295), (2, 10000, 340414)])), ([927, 1000, 302, 403, 201, 303], ([(9270, 9954102), (9635, 1924283)], [], [0, 0, 0], [-312082, -334149, -1141011], [(0, 9500, 194126), (2, 10000, 320333)]))]),
    ((1, 81, 108, 54, 81, 25900), [708, 1000, 302, 403, 201, 303], [([708, 744, 302, 403, 201, 303], ([(7260, 1021826), (7440, 8455803)], [], [0, 0, 0], [296038, 61992, -197307], [(2, 4000, 279535)])), ([744, 781, 302, 403, 201, 303], ([(7750, 9307672), (7625, 674114)], [], [0, 0, 364903], [184485, -47399, -381486], [(2, 4000, 275976)])), ([781, 799, 302, 403, 201, 303], ([(7900, 2736900), (7990, 7472237)], [], [0, 0, 467509], [153834, -92442, -488708], [(2, 4000, 164221)])), ([799, 817, 302, 403, 201, 303], ([(8125, 6782306), (8150, 3696055)], [], [0, 0, 546689], [95676, -148257, -591213], [(2, 4000, 8962)])), ([817, 835, 302, 403, 201, 303], ([(8350, 110243), (8300, 10632274)], [], [0, 0, 536294], [39744, -202405, -693577], [])), ([835, 854, 302, 403, 201, 303], ([(8500, 4601506), (8450, 6415727)], [], [0, 0, 518371], [-18367, -257948, -800880], [])), ([854, 890, 302, 403, 201, 303], ([(8650, 6918851), (8700, 4332989)], [], [0, 0, 532042], [-59744, -306836, -899196], [])), ([890, 927, 302, 403, 201, 303], ([(9000, 6449886), (8950, 5132084)], [], [0, 0, 538755], [-121147, -369549, -1040835], [(0, 9000, 40107)])), ([927, 1000, 302, 403, 201, 303], ([(9270, 10062229), (9635, 1894014)], [], [0, 0, 495546], [-214785, -439049, -1179076], [(0, 9500, 107837), (0, 10000, 43404)]))]),
    ((1, 81, 108, 41, 81, 23600), [708, 1000, 302, 403, 152, 303], [([708, 744, 302, 403, 152, 303], ([(7260, 1615503), (7440, 7794455)], [], [0, 0, 0], [318422, 96267, -176632], [(2, 4000, 707708)])), ([744, 781, 302, 403, 152, 303], ([(7750, 9307672), (7625, 674114)], [], [0, 0, 0], [184356, -24132, -381615], [(2, 4000, 863238)])), ([781, 799, 302, 403, 152, 303], ([(7900, 2736900), (7990, 7472237)], [], [0, 0, 0], [153548, -68850, -488995], [(2, 4000, 916508)])), ([799, 817, 302, 403, 152, 303], ([(8125, 6782306), (8150, 3696055)], [], [0, 0, 0], [94928, -123711, -591960], [(2, 4000, 888442)])), ([817, 835, 302, 403, 152, 303], ([(8350, 110243), (8300, 10632274)], [], [0, 0, 0], [38370, -176487, -695023], [(2, 4000, 862646)])), ([835, 854, 302, 403, 152, 303], ([(8500, 4601506), (8450, 6415727)], [], [0, 0, 0], [-20084, -231399, -802596], [(2, 4000, 833160)])), ([854, 890, 302, 403, 152, 303], ([(8720, 1284134), (8700, 10202773)], [], [0, 0, 222463], [-132479, -325328, -973873], [(2, 4000, 372670)])), ([890, 927, 302, 403, 152, 303], ([(9000, 9170917), (9085, 2798095)], [], [0, 0, 289154], [-226376, -416137, -1177165], [(2, 4000, 232290)])), ([927, 1000, 302, 403, 152, 303], ([(9500, 3605607), (9270, 8272906), (9375, 452795)], [], [0, 0, 0], [-279129, -481808, -1350557], [(2, 4000, 741725)]))]),
    ((1, 81, 98, 9, 27, 23200), [708, 1000, 302, 366, 33, 101], [([708, 744, 302, 366, 33, 101], ([(7260, 1419110), (7440, 6970153)], [((7000, 8000, 9000, 10000), 1412345)], [0, 0, 0], [240433, 43535, -356782], [(2, 4000, 1019533)])), ([744, 762, 302, 366, 33, 101], ([(7530, 651978), (7620, 7903861)], [((7000, 8000, 9000, 10000), 1459178)], [0, 0, 0], [204484, -127, -448650], [(2, 4000, 1069470)])), ([762, 781, 302, 366, 33, 101], ([(7750, 3637734), (7715, 4281246)], [((8000, 9000, 10000), 2603082)], [0, 0, 0], [89293, -101353, -639788], [(2, 4000, 1023757)])), ([781, 799, 302, 366, 33, 101], ([(7900, 7450547)], [((8000, 9000, 10000), 3572901)], [0, 0, 0], [-22594, -192509, -839969], [(2, 4000, 919103)])), ([799, 817, 302, 366, 33, 101], ([(8200, 3880429)], [((8000, 9000, 10000), 8558517)], [0, 0, 0], [-321570, -436860, -1434909], [(2, 4000, 574204)])), ([817, 835, 302, 366, 33, 101], ([(8350, 4118157)], [((8000, 9000, 10000), 8456939)], [0, 0, 0], [-360484, -465863, -1476350], [(2, 4000, 535616)])), ([835, 854, 302, 366, 33, 101], ([(8500, 2680329), (8450, 5886421)], [((8000, 9000, 10000), 3049476)], [0, 0, 0], [-154189, -313931, -1063507], [(2, 4000, 911777)])), ([854, 872, 302, 366, 33, 101], ([(8630, 7303187), (8650, 1431985)], [((8000, 9000, 10000), 3187515)], [0, 0, 0], [-227266, -372370, -1178461], [(2, 4000, 846504)])), ([872, 890, 302, 366, 33, 101], ([(8750, 1539456), (8800, 7371447)], [((8000, 9000, 10000), 3213824)], [0, 0, 0], [-268979, -410535, -1261132], [(2, 4000, 835947)])), ([890, 927, 302, 366, 33, 101], ([(9000, 8818533), (9085, 258607)], [((8000, 9000, 10000), 3293575)], [0, 0, 0], [-317522, -457538, -1363445], [(2, 4000, 835417)])), ([927, 1000, 302, 366, 33, 101], ([(9270, 3721006), (9375, 6489002)], [((8000, 9000, 10000), 2694535)], [0, 0, 0], [-441844, -557809, -1568482], [(2, 2500, 180508), (2, 4000, 402940)]))]),
    ((0, 81, 98, 9, 27, 24500), [708, 1000, 302, 366, 33, 101], [([708, 744, 302, 366, 33, 101], ([(7260, 1493024), (7440, 6972949)], [((7000, 8000, 9000, 10000), 1319779)], [0, 0, 0], [46431, 229271, -348709], [(2, 4000, 815674)])), ([744, 762, 302, 366, 33, 101], ([(7530, 693549), (7620, 7929777)], [((7000, 8000, 9000, 10000), 1374450)], [0, 0, 0], [3446, 194032, -440872], [(2, 4000, 841721)])), ([762, 781, 302, 366, 33, 101], ([(7750, 5069893), (7715, 3011965)], [((8000, 9000, 10000), 2374653)], [0, 0, 0], [-88215, 90776, -614692], [(2, 4000, 802316)])), ([781, 799, 302, 366, 33, 101], ([(7900, 6897018), (7990, 1013274)], [((8000, 9000, 10000), 2944802)], [0, 0, 0], [-163147, 2791, -772351], [(2, 4000, 751175)])), ([799, 817, 302, 366, 33, 101], ([(8125, 4787789), (8150, 3172893)], [((8000, 9000, 10000), 3241497)], [0, 0, 0], [-229548, -72204, -910057], [(2, 4000, 717893)])), ([817, 835, 302, 366, 33, 101], ([(8350, 24956), (8300, 8082709)], [((8000, 9000, 10000), 3280665)], [0, 0, 0], [-266819, -110809, -983807], [(2, 4000, 713255)])), ([835, 854, 302, 366, 33, 101], ([(8500, 2827322), (8450, 5593547)], [((8000, 9000, 10000), 3124780)], [0, 0, 0], [-298873, -143863, -1045178], [(2, 4000, 712182)])), ([854, 890, 302, 366, 33, 101], ([(8650, 2516417), (8700, 5811972)], [((8000, 9000, 10000), 3537865)], [0, 0, 0], [-360376, -211748, -1173527], [(2, 2500, 32913), (2, 4000, 654232)])), ([890, 927, 302, 366, 33, 101], ([(9000, 8989895), (9085, 392394)], [((8000, 9000, 10000), 2897394)], [0, 0, 0], [-439732, -309438, -1329173], [(2, 2500, 229575), (2, 4000, 411226)])), ([927, 1000, 302, 366, 33, 101], ([(9270, 3585844), (9375, 6953282)], [((8000, 9000, 10000), 2130226)], [0, 0, 0], [-512211, -390019, -1489862], [(2, 2500, 358897), (2, 4000, 277938)]))]),
    ((0, 81, 98, 27, 54, 26200), [708, 1000, 302, 366, 100, 202], [([708, 744, 302, 366, 100, 202], ([(7260, 4670653), (7440, 4508596)], [], [0, 0, 0], [165303, 343736, -111390], [(2, 2500, 338413), (2, 4000, 593870)])), ([744, 762, 302, 366, 100, 202], ([(7530, 2788060), (7620, 6894427)], [], [0, 0, 0], [66552, 217669, -291208], [(2, 2500, 326957), (2, 4000, 513014)])), ([762, 781, 302, 366, 100, 202], ([(7750, 6686166), (7810, 3296487)], [], [0, 0, 0], [5840, 146708, -400766], [(2, 2500, 304485), (2, 4000, 501053)])), ([781, 799, 302, 366, 100, 202], ([(7900, 6159752), (7990, 2344007)], [((8000, 9000, 10000), 2123148)], [0, 0, 0], [-120189, 35322, -681392], [(2, 2500, 341843), (2, 4000, 476794)])), ([799, 817, 302, 366, 100, 202], ([(8125, 7103095), (8150, 1609867)], [((8000, 9000, 10000), 2191161)], [0, 0, 0], [-174150, -24205, -790823], [(2, 2500, 352399), (2, 4000, 450471)])), ([817, 835, 302, 366, 100, 202], ([(8260, 1152250), (8300, 7808400)], [((8000, 9000, 10000), 2174210)], [0, 0, 0], [-219794, -77249, -877637], [(2, 2500, 395163), (2, 4000, 390320)])), ([835, 854, 302, 366, 100, 202], ([(8500, 2435363), (8450, 6876236)], [((8000, 9000, 10000), 2058915)], [0, 0, 0], [-266200, -132800, -965169], [(2, 2500, 374380), (2, 4000, 381357)])), ([854, 890, 302, 366, 100, 202], ([(8650, 3926928), (8700, 5784845)], [((8000, 9000, 10000), 2013539)], [0, 0, 0], [-336592, -217829, -1094977], [(2, 2500, 406916), (2, 4000, 305451)])), ([890, 927, 302, 366, 100, 202], ([(9000, 10565042), (8950, 1445443)], [], [0, 0, 0], [-387335, -298374, -1193339], [(2, 2500, 522085), (2, 4000, 157936)])), ([927, 1000, 302, 366, 100, 202], ([(9500, 734270), (9270, 10044614), (9635, 1682445)], [], [0, 0, 0], [-467824, -379470, -1394800], [(2, 2500, 418960), (2, 4000, 248880)]))]),
    ((1, 81, 98, 27, 54, 23200), [708, 1000, 302, 366, 100, 202], [([708, 744, 302, 366, 100, 202], ([(7260, 2719574), (7440, 6809183)], [], [0, 0, 0], [273201, 83248, -209976], [(2, 4000, 974273)])), ([744, 781, 302, 366, 100, 202], ([(7750, 7265050), (7625, 2816851)], [], [0, 0, 0], [144865, -30911, -411855], [(2, 4000, 833088)])), ([781, 799, 302, 366, 100, 202], ([(7900, 7450547)], [((8000, 9000, 10000), 3572901)], [0, 0, 0], [-22505, -192694, -839880], [(2, 4000, 815881)])), ([799, 817, 302, 366, 100, 202], ([(8125, 3076845), (8150, 4311224)], [((8000, 9000, 10000), 4078175)], [0, 0, 0], [-123164, -276110, -1011869], [(2, 4000, 732021)])), ([817, 835, 302, 366, 100, 202], ([(8350, 595924), (8300, 6839171)], [((8000, 9000, 10000), 4328051)], [0, 0, 0], [-194962, -333814, -1121027], [(2, 4000, 663341)])), ([835, 854, 302, 366, 100, 202], ([(8500, 1490335), (8450, 9672514)], [], [0, 0, 0], [-72007, -243957, -851126], [(2, 4000, 907591)])), ([854, 872, 302, 366, 100, 202], ([(8630, 11349753), (8650, 88696)], [], [0, 0, 0], [-128460, -297568, -962782], [(2, 4000, 857931)])), ([872, 890, 302, 366, 100, 202], ([(8750, 466312), (8800, 11242796)], [], [0, 0, 0], [-183914, -349091, -1073558], [(2, 4000, 831801)])), ([890, 927, 302, 366, 100, 202], ([(9000, 11252686), (9085, 900819)], [], [0, 0, 0], [-288476, -434762, -1240704], [(2, 4000, 535242)])), ([927, 1000, 302, 366, 100, 202], ([(9270, 3518616), (9375, 9133492)], [], [0, 0, 0], [-380567, -525955, -1458827], [(2, 4000, 553163)]))]),
]


def inner_bounds():
    # Each restriction gives sharper four-piece numbers for one
    # concentric ball. The names for slots here follow entry order.
    tested=boxes=0
    for bounds,domain,rows in INNER:
        i,u,v,w,b,amount=bounds
        g,h,m,n,l,f=domain
        require(i in (0,1) and 23000<amount<108170)
        require(0<=g*268<=190000 and h==1000)
        require(0<=m*268<=1000*u<1000*v<=n*268 and n<=427)
        require(0<=l*268<=1000*w<1000*b<=f*268 and f<=306)
        require(b<=u<v and 3*v*v<268**2)
        last=g
        for box,certificate in rows:
            require(last==box[0]<box[1]<=h and box[2:]==domain[2:])
            count,value=verify(23000,2,i,box,certificate)
            require(value>Q(amount,10**6))
            boxes+=count
            tested+=1
            last=box[1]
        require(last==h)
    print('Concentric four-piece bounds, leaves, boxes',len(INNER),tested,boxes,flush=True)


def late_test(k,d,t,eps,ds):
    inner_bounds()
    tips(k,d,t)
    fan_tips(k,d,t)
    require(t==Q('.87') and ds[3]==Q('.023') and eps==Q('.001785'))
    require(k-d==Q('.815'))
    # Each late support misses one side of the axial row.
    for j,c in enumerate([89, 137, 217],1):
        n=5-j
        z=1-2*ds[j-1]/n
        s=Q(c,1000)
        r=s/z
        require(0<s<r<k-d)
        side=(k-d-r)/2
        h=side//s
        b=side-h*s
        require(0<=b<s and r+2*(h*s+b)==k-d)
        def minimum(i):
            return ds[i-1] if i<5 else Q(0)
        both=min(minimum(5-a)+minimum(j+a) for a in range(n+1))
        value=ds[j-1]*r**3-n*(r-s)**2*(2*r+s)/4+both*(h*s**3+b**3)
        require(value>eps)
    # Also used if a fifth non-tip piece has distance >= .702.
    q=Q('.351')
    require(2*q==Q('.702')<k-d)
    require(2*ds[3]*q**3-Q(3,2)*q*(q-Q('.332'))**2>eps)
    require(W==10**7 and C==10**8)
    count=leaves=0
    best=Q(1)
    def tree(node,box,idx,g3=0,h3=540,g2=0,h2=540):
        nonlocal count,leaves,best
        l,h,u,v,w,b=box
        if node is None:
            require(u>=h or w>=v or w>=h)
            return
        require(idx in [-1,0,1])
        if len(node)==4:
            axis,mid,low,high=node
            if axis==3:
                require(idx==-1 and mid==0)
                tree(low,box,0,g3,h3,g2,h2)
                tree(high,box,1,g3,h3,g2,h2)
            elif axis==5:
                require(g2<mid<h2)
                tree(low,box,idx,g3,h3,g2,mid)
                tree(high,box,idx,g3,h3,mid,h2)
            elif axis==4:
                require(g3<mid<h3)
                tree(low,box,idx,g3,mid,g2,h2)
                tree(high,box,idx,mid,h3,g2,h2)
            else:
                require(axis in [0,1,2])
                a=2*axis
                require(box[a]<mid<box[a+1])
                left,right=list(box),list(box)
                left[a+1]=right[a]=mid
                tree(low,left,idx,g3,h3,g2,h2)
                tree(high,right,idx,g3,h3,g2,h2)
            return
        require(len(node)==5 and u<h and w<v and w<h)
        atoms,lines,bounds,tag,unused=node
        require(unused==0 and -1<=tag<len(INNER))
        require(all(0<r<=10000 and p>0 for r,p in lines))
        require(len(bounds)==4 and atoms[0][0]==10000 and atoms[0][1]>=52500)
        r=min(b,v,h)
        first=[(0,r)]*2 if idx==-1 else [
            (0,min(89,r)) if i==idx else (w,r) for i in range(2)]
        slots=first+[(u,min(v,h)),(l,h)]
        for i,((mn,mx),bd) in enumerate(zip(slots,bounds)):
            upper,lower=[(h2,0),(h2,g2),(h3,g3),(540,0)][i]
            count+=joint_region(upper,lower,mn,min(mx,upper),atoms,bd,23000 if i==3 else 0,
                                late=True,lines=lines if i<2 else (),line_slot=i)
        K=t**3-sum(Q(p,W)*(1 if r>0 else Q(-r,10000)**3) for r,p in atoms)
        value=K*(1-(B if K>=0 else A))-Q(sum(bounds),W)
        if tag>=0:
            slot,s,t3,p,q,amount=INNER[tag][0]
            require(idx==slot and l>=268 and h2<=190<=g3)
            require(s<=u<v<=t3 and p<=w<r<=q)
            rate=sum(wt for rad,wt in atoms if rad==-2680)
            require(rate>0)
            value+=Q(rate,W)*Q(amount-23000,10**6)*Q(268,1000)**3
        require(value>eps)
        leaves+=1
        best=min(best,value)
    tree(LATE,[0, 332, 0, 217, 0, 137],-1)
    print('Late vertex tests, boxes and minimum in billionths',leaves,count,int(best*10**9),flush=True)


def spill_cost(q,h,u):
    # All arguments exact. Use L rounded down and M rounded up.
    def root(x):
        return Q(isqrt(x.numerator*C*C//x.denominator),C)
    require(0<=q<1 and 0<=h<1 and u>1)
    L=root(1-q*q)
    require(L>h)
    D=(q*L+root(h*h*(L*L+q*q-h*h))+Q(1,C))/(L*L-h*h)
    require(D*L>=q and (D*L-q)**2>=h*h*(1+D*D))
    c=1+L/(L+u)
    area=u*u-1
    return D*area*(root(area)+Q(1,C))/(6*P*u*L*L)*(1-4*c*area/(5*(2*L*L+c*area)))


def local_shell(scale):
    ds=local_bounds()
    ranks=[125,173,244,443,870]
    eps=Q('.001785')
    u=[Q(x,1000) for x in ranks]
    require(len(ds)==len(u)==5 and u==sorted(u))

    t=u[-1]
    require(Q(ds[-1])==Q('.002600'))
    d=Q('.359')
    k=1/scale
    require(k-d==Q('.815'))
    late_test(k,d,t,eps,ds)
    late_eval.cache_clear()
    late_deriv.cache_clear()
    # Edge nearest point. Check the vertices of the triangle (p,w).
    require(3*Q('1.155')**2>4)
    for p in [Q(0),t]:
        for w in [2*p/3,Q('1.155')*p]:
            require(p*p+d*w+d*d<k*k)
            require(p*p+Q(3,2)*(1-w/2)**2-2*d*(1-w)+d*d<k*k)

    def sep(a,b,c):
        return Q(3,2)*(a*a+b*b+c*c-a*(b+c)+b*c)-2*d*(-a+b+c)+d*d

    def exclude(lo,hi,B0,C0):
        require(0<=lo<hi<=t and hi/3<B0<=C0<=1)
        for a in [lo,hi]:
            for b in [a/3,B0]:
                for c in [a/3,C0]:
                    require(sep(a,b,c)<k*k)

    exclude(0,t,Q('.55'),Q('.55'))
    # In the first pass there is no assumed lower bound off-center.
    # The next six passes each use the preceding pass on either side.
    def plus_sides(value,r):
        require(0<r<k-d<t)
        a=(k-d-r)/(k-d+t)
        center=r+t*a
        require(0<a<1 and center+a<=1 and center+t*a<=t)
        require(k-center-d*(1-a)>=k*a)
        require(value>Q('.00159'))
        require(value+2*Q('.00159')*a**3>Q('.00171'))
        require(value+2*Q('.00171')*a**3>Q('.001735'))
        require(value+2*Q('.001735')*a**3>Q('.001738'))
        require(value+2*Q('.001738')*a**3>Q('.001752'))
        require(value+2*Q('.001752')*a**3>Q('.001765'))
        return value+2*Q('.001765')*a**3

    for data,v in zip(ds[:2],u[:2]):
        v*=Q('1.007')
        require(plus_sides(data*v**3,v)>eps)
    # Count by cones in the original .55 ball. A local cap
    # replacement can introduce at most one additional neighbor.
    v=u[2]*Q('1.0125')
    r=Q('.249')
    H=Q('.55')
    require(0<v<r<Q('.35')<H and A>Q('.195'))
    require(26*A*(H-r)**3>(1-A)*H**3)
    cost=26*(r-v)**2*(2*r+v)/4
    third=plus_sides(ds[2]*r**3-cost,r)
    require(third>eps)
    print('Third rank with thin caps, lower billionths',int(third*10**9))
    v=Q('.426')
    require(plus_sides(ds[3]*v**3,v)>eps and v<u[3])
    def total(atoms,bounds,vol):
        K=vol-sum(Q(p,W)*(1 if r>0 else Q(-r,10000)**3) for r,p in atoms)
        return (1-(B if K>=0 else A))*K-Q(sum(bounds),W)

    # Subball radius, cap distance interval, ordered final-slot table.
    tests=[
        (371, 0, 1, [(329, [(10000, 10023114), (12750, 4317438)], [-2164976, -845087, -845087]), (411, [(10000, 8843482), (12750, 2562538), (-3250, 23094684)], [-1099377, -427683, -581188]), (493, [(10000, 8166977), (12250, 1812213), (-4000, 19043224), (-2000, 104054)], [-595595, -230779, -476746]), (658, [(10000, 7233743), (11500, 1152474), (-4750, 15282171), (-2000, 6607204)], [-34647, -10671, -379491])]),
        (371, 1, 2, [(329, [(10000, 10042174), (12750, 4310800)], [-2172768, -846328, -846328]), (411, [(10000, 8858711), (12750, 2544288), (-3250, 22680716)], [-1091335, -423927, -579087]), (493, [(10000, 8169864), (12250, 1808735), (-4000, 18808267)], [-588205, -226876, -474916]), (658, [(10000, 7233733), (11250, 1139558), (-4750, 15204765), (-2000, 5579430)], [-21199, -3888, -374188])]),
        (371, 2, 3, [(329, [(10000, 10069179), (12750, 4304092)], [-2181253, -847555, -847555]), (411, [(10000, 8873212), (12750, 2526904)], [-710390, -261951, -493947]), (493, [(10000, 8172022), (12250, 1806464)], [1171, 19843, -344659]), (658, [(10000, 7233830), (11250, 1139499)], [800250, 337478, -193095])]),
        (372, 3, 4, [(328, [(10000, 10100733), (12750, 4299672)], [-2197057, -850941, -850941]), (410, [(10000, 8902902), (12750, 2509155)], [-722530, -258510, -494249]), (492, [(10000, 8184872), (12250, 1809473)], [-14727, 23496, -345997]), (656, [(10000, 7245549), (11250, 1146874)], [780646, 342256, -194632])]),
        (372, 4, 5, [(328, [(10000, 10100733), (12750, 4299672)], [-2197057, -850941, -850941]), (410, [(10000, 8902902), (12750, 2509155)], [-722717, -258510, -494249]), (492, [(10000, 8184872), (12250, 1809473)], [-14727, 23496, -345997]), (656, [(10000, 7245549), (11250, 1146874)], [780646, 342256, -194632])]),
        (373, 5, 6, [(327, [(10000, 10150905), (12750, 4287981)], [-2219874, -855456, -855456]), (409, [(10000, 8943030), (12750, 2478865)], [-733882, -252007, -494654]), (491, [(10000, 8196318), (12250, 1814344)], [-36128, 31509, -347412]), (655, [(10000, 7257243), (11250, 1151842)], [755584, 353808, -195712])]),
        (373, 6, 7, [(327, [(10000, 10150905), (12750, 4287981)], [-2219874, -855456, -855456]), (409, [(10000, 8943030), (12750, 2478865)], [-733882, -252007, -494654]), (491, [(10000, 8196318), (12250, 1814344)], [-36128, 31509, -347412]), (655, [(10000, 7257243), (11250, 1151842)], [755584, 353808, -195712])]),
        (373, 7, 8, [(327, [(10000, 10150905), (12750, 4287981)], [-2219874, -855456, -855456]), (409, [(10000, 8943030), (12750, 2478865)], [-733882, -252007, -494654]), (491, [(10000, 8196318), (12250, 1814344)], [-36128, 31509, -347412]), (655, [(10000, 7257243), (11250, 1151842)], [755584, 353808, -195712])]),
        (374, 8, 9, [(326, [(10000, 10185127), (12750, 4279126)], [-2238246, -858595, -858595]), (489, [(10000, 8969019), (12250, 2174340)], [-616317, -195144, -439701]), (653, [(10000, 7281280), (11250, 1160215)], [712847, 356994, -197822])]),
        (374, 9, 10, [(326, [(10000, 10185127), (12750, 4279126)], [-2238246, -858595, -858595]), (489, [(10000, 8969019), (12250, 2174340)], [-620286, -191894, -439701]), (653, [(10000, 7281280), (11250, 1160215)], [712847, 356994, -197822])]),
        (375, 10, 11, [(325, [(10000, 10270285), (12750, 4248027)], [-2268141, -864523, -864523]), (488, [(10000, 9018185), (12000, 2100167)], [-614134, -176896, -433970]), (651, [(10000, 7293046), (11250, 1167901)], [686663, 377544, -199391])]),
        (375, 11, 12, [(325, [(10000, 10270285), (12750, 4248027)], [-2268141, -864523, -864523]), (488, [(10000, 9018185), (12000, 2100167)], [-618103, -172927, -433970]), (651, [(10000, 7293046), (11250, 1167901)], [686663, 377544, -199391])]),
        (375, 12, 13, [(325, [(10000, 10270285), (12750, 4248027)], [-2268141, -864523, -864523]), (488, [(10000, 9018185), (12000, 2100167)], [-618103, -172927, -433970]), (651, [(10000, 7293046), (11250, 1167901)], [686663, 377544, -199391])]),
        (375, 13, 14, [(325, [(10000, 10270285), (12750, 4248027)], [-2268141, -864523, -864523]), (488, [(10000, 9018185), (12000, 2100167)], [-618103, -172927, -433970]), (651, [(10000, 7293046), (11250, 1167901)], [686663, 377544, -199391])]),
        (375, 14, 15, [(325, [(10000, 10270285), (12750, 4248027)], [-2268141, -864523, -864523]), (488, [(10000, 9018185), (12000, 2100167)], [-618103, -172927, -433970]), (651, [(10000, 7293046), (11250, 1167901)], [686663, 377544, -199391])]),
        (377, 15, 16, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-646557, -148060, -434735]), (648, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (377, 16, 17, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-650526, -144091, -434735]), (648, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (377, 17, 18, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-650526, -144091, -434735]), (648, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (377, 18, 19, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-650526, -144091, -434735]), (648, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (377, 19, 20, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-650526, -144091, -434735]), (648, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (377, 20, 21, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-650526, -144091, -434735]), (648, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (377, 21, 22, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-650526, -144091, -434735]), (648, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (377, 22, 23, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-650526, -144091, -434735]), (648, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (377, 23, 24, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-650526, -144091, -434735]), (648, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (377, 24, 25, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-650526, -144091, -434735]), (648, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (381, 25, 35, [(320, [(10000, 10571091), (12750, 4143049)], [-2389546, -888002, -888002]), (480, [(10000, 9136909), (11750, 2024514)], [-710811, -120629, -432432]), (641, [(10000, 7387434), (11250, 1209929)], [493317, 444320, -209038])]),
        (384, 35, 45, [(318, [(10000, 10721897), (12750, 4085163)], [-2441762, -897634, -897634]), (636, [(10000, 9157044), (10750, 1314291)], [-443981, 59477, -290912])]),
        (388, 45, 60, [(314, [(10000, 10915795), (12750, 3990989)], [-2499376, -910491, -910491]), (629, [(10000, 9197345), (10750, 1344127)], [-524949, 95794, -296949])]),
        (393, 60, 75, [(310, [(10000, 11098840), (12250, 3740214)], [-2471466, -892042, -892042]), (621, [(10000, 9237164), (10750, 1378898)], [-636018, 128961, -305851])]),
        (400, 75, 90, [(305, [(10000, 11262876), (12000, 3567870)], [-2466743, -887057, -887057]), (610, [(10000, 9287225), (10750, 1425567)], [-746495, 153248, -317897])]),
        (410, 90, 105, [(298, [(10000, 11404927), (12000, 3474067)], [-2483341, -895705, -895705]), (596, [(10000, 9356422), (10500, 1459375)], [-843729, 168855, -328344])]),
        (419, 105, 125, [(291, [(10000, 11568918), (11500, 3186645)], [-2405987, -873353, -873353]), (583, [(10000, 9425162), (10500, 1514149)], [-943517, 191265, -343190])]),
        (430, 125, 150, [(284, [(10000, 11720318), (11250, 2976412)], [-2349098, -864297, -864297]), (568, [(10000, 9493566), (10500, 1576188)], [-1051018, 212941, -359845])]),
        (443, 150, 190, [(275, [(10000, 11646063), (11000, 2655868), (3250, 113333)], [-2152428, -816322, -816322]), (551, [(10000, 9580716), (10250, 1620296)], [-1147981, 221201, -374180])]),
        (465, 190, 225, [(262, [(10000, 11201482), (10750, 2227465), (-4250, 2508110), (4250, 73364), (3750, 86429), (3250, 71327)], [-1845268, -717291, -717291]), (525, [(10000, 9705006), (10250, 1719413)], [-1276794, 143841, -402762])]),
        (484, 225, 244, [(253, [(10000, 10979291), (10500, 2030849), (-4500, 401645), (-3750, 592991), (4250, 259425), (3750, 59386), (3250, 145944), (2750, 48252)], [-1708134, -670884, -670884]), (507, [(10000, 9789944), (10250, 1790773)], [-1339586, 89718, -423375])]),
        (490, 244, 300, [(498, [(10000, 12392893), (-5000, 5873693)], [-1315498, -459271, -459271, -459271])]),
        (513, 300, 365, [(476, [(10000, 11976570), (5250, 104385), (-5250, 1860162), (-4750, 5876868)], [-1099334, -495476, -467991, -495476])]),
        (533, 365, 443, [(458, [(10000, 8514329), (7000, 324079), (6750, 156213), (6500, 224363), (6250, 186967), (6000, 188604), (5750, 178106), (5500, 167017), (5250, 154897), (5000, 142408), (4750, 129831), (4500, 117540), (4250, 102327), (4000, 90628), (3750, 82401), (3500, 53396), (3250, 16589), (3000, 19175), (2750, 14592), (2500, 12423), (-6750, 1378490), (-3500, 5204364)], [-513511, -279555, -267230, -279555])]),
    ]
    end=leaves=checks=0
    for radius,i,j,rows in tests:
        require(end==i<j<radius<=540 and radius>244)
        unit=Q(1016,10**6) if j<=75 else Q(10125,10**7)
        require(j<=75 or i>=75)
        require(unit>=Q(10125,10**7))
        r=radius*unit
        m=i*unit
        require(Q('.35')<r<=Q('.54') and Q('.9428091')**2>Q(8,9))
        rad=r*r-m*m
        den=Q(isqrt(rad.numerator*C*C//rad.denominator),C)
        require(den>0 and den**2<=rad)
        for a in (m,j*unit):
            bound=a/3+Q('.9428091')*(r*r-a*m)/den
            require(a/3<bound<=1)
            for b in (a/3,bound):
                for c in (a/3,Q(1)):
                    require(sep(a,b,c)<k*k)
        end=j
        if j<=244:
            steps=ranks[1:3]
        else:
            require(i>=244)
            steps=ranks[:3]
        lo=n=0
        best=1
        for hi,atoms,bounds in rows:
            require(lo<hi and len(bounds)==1+len(steps))
            cut=divup(1000*j,radius)
            n+=region(1000,0,1000*i//radius,cut,atoms,bounds[0],0,True)
            for m,step in enumerate(steps):
                cap=min(hi,divup(1000*step,radius))
                last=m+1==len(steps)
                n+=region(1000,0,lo if last else 0,cap,atoms,bounds[m+1],
                          108170 if last else 0,restrict=False,cut=cut)
            inside=[(l,p) for l,p in atoms if l<=10000]
            n+=region(1000,0,lo,900,inside,0,0,restrict=False,cut=cut)
            require(atoms[0][0]==10000 and Q(atoms[0][1],W)>=3*(1-Q('.9')**2))
            debit=0
            for l,p in atoms:
                if l>10000:
                    x=Q(l,10000)
                    require(x*r<=Q('.55'))
                    debit+=Q(p,W)*spill_cost(Q(cut,1000),Q(hi,1000),x)
            value=r**3*(total(atoms,bounds,Q(1))-debit)
            ext=plus_sides(value,r)
            if ext<=Q('.001790'):
                print('Tight cap and margin, billionths',radius,i,j,int(ext*10**9))
            require(ext>eps)
            best=min(best,value)
            leaves+=1
            lo=hi
        require(lo*radius>=244000)
        checks+=n
        print('Cap radius, rectangles and lower bound in billionths',
              radius,n,int(best*10**9),flush=True)
    require(end==443)
    print("Ordered cap checks",leaves,checks)

    atoms=[(10000,3197750),(5500,13645),(5250,474304),(4750,31440),
           (4500,21428),(4250,14645),(4000,11235),(3750,8110),
           (3500,6587),(3250,4902),(3000,4012),(2750,3037),
           (2500,2388),(2250,1804),(-7850,5054826),(-5850,4413651)]
    bounds=[-104460,-104410,-103060,-100950,-37941]
    early=bounds[:3]+[-98690,-41000]
    T=C*ranks[-1]//1000
    require(T==t*C and atoms[0][0]==10000)
    require(all(0<r<=5500 or -10000*t<=r<0 for r,p in atoms[1:]))
    require(sum(p for r,p in atoms if r<0)<=W)
    boxes=0
    require(all(Q(w,1000)>=Q('1.007')*r for w,r in zip([126,175],u[:2])))
    require(Q('.248')>=Q('1.0125')*u[2])
    for s,bnd in zip([126, 175, 248, 332],bounds[:4]):
        boxes+=region(540,0,0,s,atoms,bnd,0,T=T)
    boxes+=region(540,0,0,426,atoms,early[3],0,T=T)
    boxes+=region(540,0,0,443,atoms,early[4],2370,T=T)
    for cap in [False,True]:
        boxes+=region(1000,0,443,702,atoms,early[4],2370,cap,T=T)
        boxes+=region(1000,0,0,870,atoms,bounds[4],2370,cap,T=T)
    # The fifth piece may be cut by three planes.
    exclude(u[3],t,Q('.30'),1)
    # a, b, c are first offset and two remaining signed thresholds.
    # For each a and b interval lower bound c by convex corner tests.
    for i,j in [(443,451),(451,460),(460,500),(500,550),(550,600),(600,650),(650,702),(702,870)]:
        low=300
        for high in [400,500,600,650,680,700,720,730,740,750,*range(752,821,2),830,850,880,900,1000]:
            require(low<high)
            def safe(z):
                return all(sep(a,b,c)<k*k
                           for a in [Q(i,1000),Q(j,1000)]
                           for b in [a/3,Q(high,1000)]
                           for c in [a/3,Q(z,1000)])
            third,stop=low,1001
            while stop>third+1:
                mid=(third+stop)//2
                if safe(mid):
                    third=mid
                else:
                    stop=mid
            require(third==low or safe(third))
            # The two excluded sides cannot meet inside the ball if
            # b+c >= 1.2. In that case also debit missing outer volume.
            def allowance(left,right):
                cut=radial(-i*C//1000,left*C//1000,C,False)
                cost=divup(atoms[0][1]*((1000-i)*W//2000-cut),W)
                if right>=870:
                    return cost
                require(785<=right and low>=600 and left>=low)
                require(all(r>=-7850 for r,p in atoms))
                require(3*(left+low)**2>4*1000**2 and T==870*C//1000)
                cap=(2*870+j)*(870-j)**2*W//(4*10**9)
                pair=evaluate(-j*C//1000,right*C//1000,T,True)
                debit=cap-divup((pair+200)*W,2*(PI-1))
                return cost-max(0,debit)
            ends=[third]
            if low>=600 and third<840:
                ends+=list(range(max(785,third+3),843,3))
            ends+=[1000]
            loss=max(allowance(x,y) for x,y in zip(ends,ends[1:]))
            require(loss>=0)
            boxes+=region(1000,0,i,j,atoms,(early[4] if i<702 else bounds[4])-loss,2370,T=T,deep=low)
            low=high
        require(low==1000)
    require(bounds[4]+ds[-1]*sum(p*Q(-r,10000)**3 for r,p in atoms if r<0)<0)
    require(early[4]<=bounds[4])
    # A genuine fifth arrival in the far case has s >= .702.
    extra=(ds[-1]-Q('.00237'))*sum(
        Q(p,W)*min(Q(-r,10000),Q('.702'))**3 for r,p in atoms if r<0)
    result=min(total(atoms,bounds,t**3)+extra,total(atoms,early,t**3))
    print('Outer test rectangles and lower bound in billionths',boxes,int(10**9*result))
    require(result>eps)
    return eps,t


def divup(a,b):
    return -(-a//b)


def angle_only(n,m):
    # First component of parts, without allocating a cache entry
    # or evaluating the unused circular segment.
    n2=n*n
    if n2>=m:
        return PI if n<0 else 0
    if n==0:
        return PI2
    k=m-n2
    root=isqrt(k*S2)
    if k<=n2:
        a=atan_scaled(root//abs(n))
    else:
        a=PI2-atan_scaled(abs(n)*S2//root)
    return PI-a if n<0 else a


def priced_surface(x,y):
    # evaluate(x,y,C,False), at sorted thresholds x<=y and x<=0.
    if x<=-C:
        return 0
    if y>=C:
        return PI*(C+x)//C
    H=C*C-x*x
    K=C*C-y*y
    a=angle_only(-x-3*y,8*H)
    b=angle_only(-y-3*x,8*K)
    g=angle_only(-C*C-3*x*y,9*H*K)
    return PI-g+(x*a+y*b)//C


@lru_cache(maxsize=98304)
def radial(x,y,r,solid):
    # Sort before scaling, as both rounding maps are nondecreasing.
    if x>y:
        x,y=y,x
    require(x<=0)
    if solid:
        value=evaluate(-(-x*C//r),-(-y*C//r),C,True)
        return -(-(value+200)*W//(2*(PI-1)))
    value=priced_surface(x*C//r,y*C//r)
    return (value-200)*W//(2*(PI+1))


@lru_cache(maxsize=65536)
def surface(a,b,c,H):
    x,y,z=sorted((-a,b,c))
    if x<=-H:
        return 0
    def F(u,v):
        if min(u,v)>0:
            return radial(-u,-v,H,False)+W*(u+v)//(2*H)
        return radial(u,v,H,False)
    if z>=H:
        return F(x,y)
    t=x+y+z
    if 3*(x*x+y*y+z*z+t*t)<=4*H*H:
        return (F(x,y)+F(x,z)+F(y,z))//2-W//4-divup(W*t,6*H)
    if z+t<=0:
        return 0
    if y+t<=0:
        return F(x,y)
    v=F(x,y)+F(x,z)-divup(W*(H+x),2*H)
    if x+t>0:
        v+=F(-y,-z)
    return v


def halve(lo,hi):
    if len(lo)==1:
        require(hi[0]>lo[0]+1)
        v=(hi[0]+lo[0])//2
        return [(lo,[v]),([v],hi)]
    k=0
    if hi[1]-lo[1]>hi[0]-lo[0]:
        k=1
    if len(lo)==3:
        if hi[2]-lo[2]>hi[k]-lo[k]:
            k=2
    elif len(lo)!=2:
        k=max(range(len(lo)),key=lambda i:hi[i]-lo[i])
    require(hi[k]-lo[k]>1)
    m=(lo[k]+hi[k])//2
    return [(lo,hi[:k]+[m]+hi[k+1:]),(lo[:k]+[m]+lo[k+1:],hi)]


def occupied(price,a,b,c):
    return weighted(tuple(price),a,b,c)


@lru_cache(maxsize=32768)
def weighted(price,a,b,c):
    # Sort and form the common quantities once for all radii of this test.
    # Same three-plane branches, rounding, and prices as surface.
    x,y,z=(-a,b,c) if -a<=b<=c else sorted((-a,b,c))
    t=x+y+z
    dist=3*(x*x+y*y+z*z+t*t)
    value=0
    for H,k in price:
        if x<=-H:
            continue
        if z>=H:
            v=two_planes(x,y,H)
        elif dist<=4*H*H:
            v=(two_planes(x,y,H)+two_planes(x,z,H)+two_planes(y,z,H))//2-W//4-divup(W*t,6*H)
        elif z+t<=0:
            continue
        elif y+t<=0:
            v=two_planes(x,y,H)
        else:
            v=two_planes(x,y,H)+two_planes(x,z,H)-divup(W*(H+x),2*H)
            if x+t>0:
                v+=two_planes(-y,-z,H)
        value+=k*v
    return value


def two_planes(u,v,H):
    if u>0 and v>0:
        return radial(-u,-v,H,False)+W*(u+v)//(2*H)
    return radial(u,v,H,False)


@lru_cache(maxsize=32768)
def volume_cost(a,e,f,h,tight=False):
    if a>=h:
        return 0
    pair=radial(-a,e,h,True)
    e1,f1=max(0,e),max(0,f)
    r2=3*(e1**2+f1**2+(e1+f1)**2)
    v=min(pair,divup(43871*W*(h+isqrt(r2)//2+1)**3,10**6*h**3))
    # When the apex is nearest, every ray moves outward.
    t=-a+e+f
    if max(-a,e,f)+t<=0:
        m=max(0,4*h*h-3*(a*a+e*e+f*f+t*t))
        bound=isqrt(m)+1
        v=min(v,divup(43871*W*bound**3,10**6*(2*h)**3))
    # Inclusion-exclusion starts from the two-plane volume alone.
    if e>=0 and f>=0:
        v=min(v,pair+radial(-a,f,h,True)+radial(-e,-f,h,True)
              -(2*h**3-3*a*h*h+a**3)*W//(4*h**3))
    if tight:
        # A ball inside the first two halfspaces cut off by the third.
        cut=max(0,min((h-3*max(a,-e))//4,(h-f)//2))
        v=min(v,pair-W*cut**3//h**3)
    require(v>=0)
    return v


def other_bodies(price,h,pay,extra=0,small=0,broad=0,tight=False):
    if tight:
        require(not extra and price[-1][0]==240*C//100)
    H=price[-1][0]
    stack=[([0 if extra else 359*C//10566,-h,-h],[h,H,H])]
    count=0
    while stack:
        lo,hi=stack.pop()
        a,b,c=lo
        d,e,f=hi
        b=max(-d,b)
        c=max(b,c)
        if not extra and d*3522<359*C:
            e=min(e,d//3+1)
        if b>e or c>f or 8*a*a+max(0,a-3*e)**2>=8*h*h:
            continue
        # The foot for the two tightest thresholds is feasible
        # for the remaining planes and strictly inside the owner ball.
        if tight and 3*c>=d and 2*c>=d-b and (8*d*d+max(0,d-3*b)**2)*3522**2<8*(359*C)**2:
            continue
        count+=1
        bonus=extra*W
        # A broad face is certified throughout the box.
        if broad==-1:
            bonus-=wide_discount(d,b)*W
        elif broad and d<=11*C//100 and b>=215*C//1000:
            bonus-=broad*W
        if extra:
            q=max(0,b+c-d,a-e-f)
            xys=max(0,b,-e)**2+max(0,c,-f)**2
            if 3*(a*a+xys+q*q)*10000<=4*(76*C)**2:
                bonus+=105*W
            if 3*(a*a+xys+q*q)*10000>4*(144*C)**2:
                bonus=0
        need=pay*volume_cost(a,e,f,h,tight)+bonus
        if small:
            need+=small*volume_cost(a,e,f,C//4,tight)
        if occupied(price,d,b,c)>=need:
            continue
        require(count<=350000)
        stack.extend(halve(lo,hi))
    print('Nonedge checks',count,flush=True)


# A lower slope valid over a larger closed box. Bounds are in units W
# per unit (unscaled) change of a margin. No differentiability is needed
# at the endpoints of a sphere's support.
@lru_cache(maxsize=65536)
def arc_low(i,j,y,r):
    if i<=-r or j>=r:
        return 0
    n=-i-3*y
    t=max(-i,j) if n>=0 else max(i,-j,0)
    return max(0,angle_only(n,8*(r*r-t*t))-100)

def area_low(i,j,y,z,r):
    if i<=-r or j>=r:
        return 0
    a=arc_low(i,j,y,r)
    if not a:return 0
    b=arc_low(i,j,z,r)
    if not b:return 0
    length=max(0,2*(a+b-PI-1),min(2*a,2*b,a+b-divup(2*(PI+1),3)))
    return length*C*W//(4*(PI+1)*r)

def vol_low(i,j,y,r):
    if i<=-r or j>=r:return 0
    n=-i-3*y
    t=max(-i,j) if n>=0 else max(i,-j,0)
    seg=max(0,parts(n,8*(r*r-t*t))[1]-100)
    return 3*W*C*(r*r-max(i*i,j*j))*seg//(4*(PI+1)*r**3)

@lru_cache(maxsize=32768)
def joint_low(price,h,pay,small,x,X,y,Y,z,Z):
    a=b=c=0
    for r,k in price:
        a+=k*area_low(x,X,y,z,r)
        b+=k*area_low(y,Y,x,z,r)
        c+=k*area_low(z,Z,x,y,r)
    a=min(a,pay*vol_low(x,X,y,h)+small*vol_low(x,X,y,C//4))
    b=min(b,pay*vol_low(y,Y,x,h)+small*vol_low(y,Y,x,C//4))
    return a,b,c

def affected_edges(price,h,mt,pay,credit,extra=0,small=0,broad=0,whole=False):
    if whole:
        require((pay,credit,small,broad,extra,mt)==(21600,10010,1650,0,0,225*C//100))
    pkey=tuple(price)
    H=price[-1][0]
    require(all(r<=H for r,k in price))
    stack=[([-C,-C,0],[0,C,2*C])]
    count=0
    while stack:
        (x,y,w),(X,Y,L)=stack.pop()
        y=max(x,y)
        X=min(X,Y)
        # Minimum distance to the wedge and distance to the edge line.
        if x>X or y>Y or (not extra and (8*x*x+max(0,-x-3*y)**2)*3522**2<8*(359*C)**2):
            continue
        z2=8*X*X+max(0,x+3*y,-X-3*Y)**2
        if z2>=8*C*C:
            continue
        b=1+isqrt(C*C-z2//8)
        L=min(L,2*b)
        if w>L:
            continue
        count+=1
        Z=mt-b+w
        if extra:
            # The measured radius cannot exceed 43500/108595 of the end distance.
            need2=z2//8+max(0,w-b)**2
            Z=max(Z,w-b+108595*isqrt(need2)//43500)
            Z=max(Z,isqrt((108595**2-43500**2)*(z2//8+(108595**2-43500**2)*w*w//(4*108595**2)))//43500)
            # At the first contributing position from either end, either
            # the smaller ratio applies or the coordinate is at least 2.28.
            mid=min(228*C//100,587*190*isqrt(need2)//43500)
            Z=max(Z,w-b+mid)
        q=81649658*Z//100000000-divup(X+Y,2)
        v=radial(X,Y,h,True)
        need=pay*v+divup(credit*W*L,2*C)
        if broad==-1:
            need-=(wide_discount(-x,y)+(coverage(-x,y) if mt==185*C//100 else 0))*W
        elif broad and -x<=11*C//100 and y>=215*C//1000:
            need-=broad*W
        vs=radial(X,Y,C//4,True) if small and X>-C//4 else 0
        need+=small*vs
        if extra and Z<=144*C//100:
            need+=extra*W
        # Round only the lower bound for the third face toward minus
        # infinity. This shrinks the priced region. The coarser grid
        # allows different boxes to share their two-plane calculations.
        if not extra and not whole and credit==10000 and q<H:
            bits=max(0,max(X-x,Y-y).bit_length()-2)
            q=q>>bits<<bits
        slack=occupied(price,-x,y,min(q,H))-need
        if slack<0 and not extra and not whole and max(X-x,Y-y,L-w)<=C//8:
            d=C//32
            low=min(q,H)
            hi=min(H,low+divup(816*(L-w),1000))
            aa,bb,cc=joint_low(pkey,h,pay,small,x//d*d,divup(X,d)*d,
                      y//d*d,divup(Y,d)*d,low//d*d,divup(hi,d)*d)
            slack+=(aa*(X-x)+bb*(Y-y)+min(cc*816//1000,credit*W//2)*(L-w))//C
        if slack>=0:
            if not whole:
                continue
            # The upper endpoints for w and V_s minimize the full
            # high expression, including the negative terms in slack.
            if 20*slack+930*vs+10000*W*L//(2*C)>=10000*W:
                continue
            wide=(-x<=122*C//1000 and y>=275*C//1000)
            if 20*slack+(6250*W if wide else 0)>=divup(10000*W*L,2*C):
                continue
        require(count<=3200000)
        if q>=H:
            stack.extend([(l+[w],u+[L]) for l,u in halve([x,y],[X,Y])])
        elif broad==-1 and mt==185*C//100 and max(6*(X-x),3*(Y-y))>=L-w and max(X-x,Y-y)>1:
            if 2*(X-x)>=Y-y and X-x>1:
                m=(x+X)//2
                stack.extend([([x,y,w],[m,Y,L]),([m,y,w],[X,Y,L])])
            else:
                m=(y+Y)//2
                stack.extend([([x,y,w],[X,m,L]),([x,m,w],[X,Y,L])])
        else:
            stack.extend(halve([x,y,w],[X,Y,L]))
    print('Edges',count,flush=True)


def ends(price,h,pay,credit,extra,mt,weight,end):
    # Distances below are in units of rho. Only visit bodies with
    # positive length in the extra band near one endpoint.
    require(mt==122*C//100 and weight==210 and end==159)
    require(pay==3030 and credit==1911 and extra==50)
    n,d=435,1174
    require(2*n<d and (d-n)*mt>76*d*C//100)
    u,v=n*n,d*d
    stack=[([-C,-C,mt*(d-n)//d],[0,C,divup(end*C*(d+n),100*d)])]
    count=0
    while stack:
        (x,y,Z),(X,Y,U)=stack.pop()
        y=max(x,y)
        X=min(X,Y)
        if x>X or y>Y:
            continue
        z2=(8*X*X+max(0,x+3*y,-X-3*Y)**2)//8
        if z2*d*d>n*n*(end*C//100)**2:
            continue
        b=1+isqrt(C*C-z2)
        a=u*U*U-(v-u)*z2
        if a<0:
            continue
        r=d*(1+isqrt(a))
        left=max(mt,Z-b,(v*Z-r)//(v-u))
        right=min(U+b,divup(v*U+r,v-u))
        if left>=end*C//100 or right<=left:
            continue
        count+=1
        other=MAJOR_54*MAJOR_54*U*U-(MINOR_54*MINOR_54-MAJOR_54*MAJOR_54)*z2
        high=min(U+b,divup(MINOR_54*MINOR_54*U+MINOR_54*(1+isqrt(max(0,other))),MINOR_54*MINOR_54-MAJOR_54*MAJOR_54))
        loT,hiT=43500,587*190
        midEnd=min(U+b,divup(hiT**2*U+hiT*(1+isqrt(max(0,loT**2*U*U-(hiT**2-loT**2)*z2))),hiT**2-loT**2))
        w0=max(0,min(midEnd,MAIN_START_54)-210*C//100)+max(0,high-MAIN_START_54)
        w1=min(right,end*C//100)-left
        q=81649658*Z//100000000-divup(X+Y,2)
        vol=radial(X,Y,h,True)
        need=pay*vol+divup(credit*W*(1000*w0+weight*w1),2000*C)
        if Z<=144*C//100:
            need+=extra*W
        if occupied(price,-x,y,q)>=need:
            continue
        require(count<=350000)
        stack.extend(halve([x,y,Z],[X,Y,U]))
    print('Additional edges',mt,weight,count,flush=True)


def expanded_edges(H,mt,credit,weight,price):
    # Local units are the radius of the enlarged ball about a void point.
    def chord(x,X,y,Y,Z):
        if y>=C:
            return 0
        # Two terms of the squared line distance, each bounded separately.
        m=max(0,x,-X)
        d=8*m*m+max(0,x+3*y,-X-3*Y)**2
        if d>=8*C*C:
            return 0
        b=1+isqrt(C*C-d//8)
        if Z>=H:
            return 2*b
        q=2*Z+X+Y
        u=divup((1225 if q>=0 else 1224)*q,2000)
        w=max(0,min(2*b,u+b-mt))
        L=max(0,min(2*b,u+b-67*C//100))
        return w+divup(weight*(L-w),1000)
    require(1225**2*2>3*1000**2>1224**2*2 and mt>C)
    require(weight==55)
    stack=[([-C,-C,-C],[0,C,H])]
    count=0
    paid=0
    require(H==164*C//100 and credit==160 and mt==11666*C//10000)
    while stack:
        lo,hi=stack.pop()
        x,y,z=lo
        X,Y,Z=hi
        y=max(y,x)
        z=max(z,y)
        Y=min(Y,Z)
        X=min(X,Y)
        if x>X or y>Y or z>Z:
            continue
        w=chord(x,X,y,Y,Z)+chord(x,X,z,Z,Y)+chord(y,Y,z,Z,X)
        if w<=0:
            continue
        count+=1
        if 2000*C*surface(-x,y,z,H)>=credit*W*w:
            continue
        # Alternative: the same body's unused test II credit at this point.
        # The two large margins exclude all vertices and all but one edge.
        if 5*z>=4*C:
            x0,y0,z0=x*9//5,y*9//5,z*9//5
            x1,y1,z1=divup(X*9,5),divup(Y*9,5),divup(Z*9,5)
            r0=x1*x1+max(0,x0+3*y0,-x1-3*y1)**2//8
            if r0>=(C//4)**2:
                b=isqrt(C*C-r0)+1 if r0<C*C else 0
                slack=(occupied(price,-x0,y0,z0)-3030*volume_cost(-x1,y1,z1,80*C//100)
                       -divup(1911*W*b,C))
                if 100*credit*C*slack>=357*W*(credit*w-2000*C*surface(-x,y,z,H)//W):
                    paid+=1
                    continue
        require(count<=500000)
        stack.extend(halve(lo,hi))
    print("Enlarged ball checks and slack payments",count,paid,flush=True)


def owner(h,n=5000):
    # Upper bound at each inner shell, rounding D/3 upward.
    d=divup(359*C,3522)
    require(h%n==0)
    volume=0
    for j in range(n):
        r=j*(h//n)
        if r<=d:
            val=Q(1)
        else:
            x=-(d*C//r)
            # For an upper estimate round negative thresholds up,
            # and the positive term in the area identity up separately.
            pair=Q(evaluate(x,x,C,False)+200,2*(PI-1))
            if r>=3*d:
                val=3*pair/2-Q(1,4)+Q(d,r)
            else:
                val=3*pair-Q(1,2)+Q(3*d,2*r)
        volume+=val*(3*j*j+3*j+1)
    return volume/n**3


def numerator(spheres,pay):
    d=359*C//3522
    v1=owner(75*C//100)
    v0=sum(k*surface(-d,d,d,H)for H,k in spheres)
    require(v1<Q(".116260"))
    return sum(k for H,k in spheres)-Q(v0,W)-pay*(1-v1)


def corner_layer(price):
    bound=45*C//100
    stack=[([-bound]*3,[0,bound,bound])]
    count=0
    while stack:
        (a,b,c),(A,B,D)=stack.pop()
        b=max(b,a)
        c=max(c,b)
        B=min(B,D)
        A=min(A,B)
        if a>A or b>B or c>D:continue
        r2=sum(max(x,0,-y)**2 for x,y in [(a,A),(b,B),(c,D),(a+b+c,A+B+D)])
        if 3*r2>4*bound**2:continue
        count+=1
        need=3030*volume_cost(-A,B,D,80*C//100)+165*W
        if occupied(price,-a,b,c)>=need:continue
        require(count<60000)
        stack.extend(halve([a,b,c],[A,B,D]))
    print("Corner layer",count,flush=True)


def second_layer(price):
    # Distances are in rho units. The new length has three rates.
    cm=25
    ep=[(254,137),(349,19),(1000,19)]
    n,d=MAJOR_54,MINOR_54
    u,v=n*n,d*d
    cap=cm*C//100
    end=380*C//100
    m,l=580,1761
    g,h=m*m,l*l
    zs=[0,267*C//100,312*C//100,end]
    stack=[([-cap,-cap,a],[0,cap,b]) for a,b in zip(zs,zs[1:])]
    count=0
    while stack:
        (x,y,z),(X,Y,Z)=stack.pop()
        y=max(x,y)
        X=min(X,Y)
        if x>X or y>Y:continue
        r2=(8*X*X+max(0,x+3*y,-X-3*Y)**2)//8
        if r2>cap**2 or 8*r2>Z*Z:continue
        count+=1
        a1=g*Z*Z-(h-g)*r2
        if a1<0:continue
        R=l*(1+isqrt(a1))
        b1=1+isqrt(cap*cap-r2)
        i=max(z-b1,(h*z-R)//(h-g),0)
        j=min(Z+b1,divup(h*Z+R,h-g))
        if j<=i:continue
        w2=mx=0
        low=0
        for cut,rate in ep:
            hi=cut*C//100
            if hi>i:mx=max(mx,rate)
            w2+=rate*max(0,min(hi,j)-max(low,i))
            low=hi
        w2=min(w2,2*b1*mx)
        b=1+isqrt(C*C-r2)
        a=u*Z*Z-(v-u)*r2
        w=0
        if a>=0:
            r=d*(1+isqrt(a))
            left=max(z-b,(v*z-r)//(v-u))
            right=min(Z+b,divup(v*Z+r,v-u))
            w=4*max(0,right-max(left,MAIN_START_54))
            old=43500**2*Z*Z-((587*190)**2-43500**2)*r2
            if old>=0:
                rt=(587*190)*(1+isqrt(old))
                left=max(left,((587*190)**2*z-rt)//((587*190)**2-43500**2))
                right=min(right,divup((587*190)**2*Z+rt,(587*190)**2-43500**2))
                w+=4*max(0,min(right,MAIN_START_54)-max(left,210*C//100))
            old=435**2*Z*Z-(1174**2-435**2)*r2
            if old>=0:
                rt=1174*(1+isqrt(old))
                left=max(left,(1174**2*z-rt)//(1174**2-435**2))
                right=min(right,divup(1174**2*Z+rt,1174**2-435**2))
            else:left=right=0
            w+=max(0,min(right,159*C//100)-max(left,122*C//100))
            w=min(w,8*b)
        q=81649658*z//C-divup(X+Y,2)
        Q1=divup(81649659*Z,C)-(x+y)//2
        V=volume_cost(-X,Y,Q1,80*C//100)
        req=3030*V+divup(1911*W*w,8*C)
        if z*z+r2<=(143*C//100)**2:req+=50*W
        if z*z+r2<=(75*C//100)**2:req+=105*W
        req+=divup(W*w2,2*cap)
        if z*z+r2<=(45*C//100)**2:req+=10*W
        if occupied(price,-x,y,q)>=req:continue
        require(count<=350000)
        stack.extend(halve([x,y,z],[X,Y,Z]))
    print('Second layer boxes',count,flush=True)



def central_boxes(price2,mn,ax,sm,ppm,enlarged=False):
    # grid size C. z in units rho, nearest end. m distance from the side.
    k,n=(MAJOR_54,MINOR_54) if enlarged else (435,1174)
    right=80*C//100
    stack=[([mn,173205080*mn//C,0],[C,4*C,ax])]
    count=0
    while stack:
        lo,hi=stack.pop()
        m,z,a=lo
        M,Z,A=hi
        z=max(z,173205080*m//C)
        z=max(z,(2*sm-M)*C//173205081)
        if z>Z:continue
        count+=1
        y=94280904*m//C+a//3
        Y=divup(94280905*M,C)+divup(A,3)
        u=max(y,(81649658*z-47140453*M)//C+a//3)
        U=divup(81649659*Z-47140452*m,C)+divup(A,3)
        F=occupied(price2,A,y,u)
        V=volume_cost(a,Y,U,right)
        r=m*m+a*a
        w=0
        if r<C*C:
            b=1+isqrt(C*C-r)
            ds=k*k*Z*Z-(n*n-k*k)*r
            if ds>=0:
                root=n*(1+isqrt(ds))
                low=max(z-b,(n*n*z-root)//(n*n-k*k),210*C//100)
                high=min(Z+b,divup(n*n*Z+root,n*n-k*k))
                w=max(0,min(2*b,high-low))
                if enlarged:
                    bound=max(0,high-max(low,SS))
                    dd=43500
                    tt=587*190
                    ds0=dd*dd*Z*Z-(tt*tt-dd*dd)*r
                    if ds0>=0:
                        old=tt*(1+isqrt(ds0))
                        front=max(z-b,(tt*tt*z-old)//(tt*tt-dd*dd),210*C//100)
                        tail=min(SS,Z+b,divup(tt*tt*Z+old,tt*tt-dd*dd))
                        bound+=max(0,tail-front)
                    w=min(2*b,bound)
        net=F-3030*V-divup(1911*W*w,2*C)
        if net*100>=ppm*W:continue
        require(count<100000)
        stack.extend(halve(lo,hi))
    return count


def flat_credit(price,y,low,high,costs):
    # First margin -a. The other retained margins are at least y/1000.
    def cap(d,h):
        if d>=h:
            return 0
        return divup(W*(2*h**3-3*d*h*h+d**3),4*h**3)
    value=10**18
    for i in range(low,high):
        v=occupied(price,(i+1)*C//1000,y*C//1000,y*C//1000)
        value=min(value,v-sum(k*cap(i*C//1000,h*C//100) for k,h in costs))
    return Q(value,10000*W)


def corner_boxes(price,more,h,gain):
    # Shifted center within one scale of x, which projects at depth .066.
    # Use h as an upper bound on scale in units .001.
    p=66*C//h
    low=101*C//1000
    high=1001*C//1000
    # Variables height and nearest side distance.
    stack=[([low,p-C],[high,3*C])]
    count=0
    while stack:
        (a,m),(A,M)=stack.pop()
        count+=1
        b=94280904*m//C+a//3
        B=divup(94280905*M,C)+divup(A,3)
        # Projected second distance, from weighted sums.
        m2=m
        for i in range(1,12):
            m2=max(m2,(i+1)*p-i*M-isqrt((i*i-i+1)*C*C)-1)
        c=94280904*m2//C+a//3
        b=min(b,260*C//100)
        c=min(c,260*C//100)
        chord=1+isqrt(max(0,C*C-a*a-m*m)) if a*a+m*m<C*C else 0
        v=radial(-a,B,75*C//100,True) if a<75*C//100 else 0
        vs=radial(-a,B,C//4,True) if a<C//4 else 0
        if all(occupied(pr,A,b,c)-pay*v-small*vs-divup(W*10000*chord,C)>=gain*10*W
               for pr,pay,small in [(price,20060,1186),(more,21600,1650)]):
            continue
        require(count<10000)
        stack.extend(halve([a,m],[A,M]))
    print("Corner boxes",h,gain,count)


def cap_geometry():
    # With no shifted vertex within r, the ball of radius .6r
    # contains no three-plane pieces. Use units of that smaller ball.
    D=Q(359,1174)
    d=D*Q(5,3)
    k=Q(5,3)
    require(k-d>1 and Q('1.155')**2>Q(4,3))
    for p in [Q(0),Q(1)]:
        for w in [2*p/3,Q('1.155')*p]:
            require(p*p+d*w+d*d<k*k)
            require(p*p+Q(3,2)*(1-w/2)**2-2*d*(1-w)+d*d<k*k)
    for a in [Q(0),Q(1)]:
        for b in [a/3,Q(1)]:
            for c in [a/3,Q(1)]:
                g=Q(3,2)*(a*a+b*b+c*c-a*(b+c)+b*c)-2*d*(-a+b+c)+d*d
                require(g<k*k)
    # Use the first designated cap row in Section 4.3 after rescaling.
    require(Q('.0000105')*371<Q('.6')*Q('.019'))
    require(Q('.304')*Q(173,371)**3>Q('.0299'))
    require(Q('.10817')*Q(244,371)**3>Q('.0299'))


def central_gain(price,more,price2,rho,L,K,eps,t,scale):
    require(9*94280904**2<8*C*C<9*94280905**2)
    require(9*47140452**2<2*C*C<9*47140453**2)
    require(3*81649658**2<2*C*C<3*81649659**2)
    require(173205080**2<3*C*C and 173205081**2>3*C*C)
    require(eps==Q('.001559') and t==Q('.87') and scale==Q(500,587))
    require(Q('.06')<rho<Q('.0601') and 3*K/L<Q('.00145'))
    inset=Q('.066')
    height=Q('.0000005')
    top=height+Q('.00001')
    D=Q(359,1174)
    require(9*Q('.9428')**2<8 and D/3>Q('.101'))
    require(Q('.816')*4-Q('.472')>Q('2.68') and Q('.5')/rho>5)
    require(Q('.816')/(2*rho)-Q('.472')*5>Q('2.68'))
    require(2*Q('.838')>Q('1.44') and Q(435,1174)*Q('1.59')<Q('.838'))
    require(Q('.9428')*inset>Q('.038') and (1+D)*Q('.038')<inset)
    require(1+top/Q('.019')<Q('1.001') and 2*Q('.816')>1)
    require(Q('.816')>Q('.60') and 2*D*Q('.816')>D**2)
    require(4*Q('.0156')<Q('.816') and Q('.0156')<Q('.9428')*inset)
    cap_geometry()
    def net(micro):
        return Q(micro,10**6)/Q('1.303')-Q('.00145')
    require(flat_credit(price2,942,0,261,[(3030,80)])>Q('.046'))
    require((inset+Q('.05'))*Q('.9428')>Q('1.819')*rho and height<rho/1000)
    require(flat_credit(price2,1819,0,1,[(3030,80)])>Q('.32'))
    area=Q('.433')*(1-2*Q('1.733')*(inset+Q('.05')))**2
    require(1-2*Q('1.733')*(inset+Q('.05'))>0)
    prism=L*net(320000)*height*area/(Q(88,21)*eps)
    caps={}
    for j,m,a,sm,g in [(19,908,191,2006,46000),(26,838,261,1936,42500)]:
        radius=Q(3*j,5000)
        require(inset-radius>Q(m,1000)*rho and top+radius<Q(a,1000)*rho)
        require(2*inset-radius>Q(sm,1000)*rho and m>=838 and a<=261 and g<=46000)
        n=central_boxes(price2,m*C//1000,a*C//1000,sm*C//1000,g)
        caps[j]=L*net(g)*radius**3*Q('.0299')/eps
        print("Near-cap boxes and lower gain in trillionths",j,n,int(caps[j]*10**12))
    bands=[(19,24,1500),(24,26,1480),(26,27,1480),(27,30,1150),(30,32,970),
           (32,33,870),(33,34,680),(34,35,500),(35,36,330),(36,37,230),(37,38,50)]
    corner=tail=Q(0)
    last=19
    for l,h,g in bands:
        require(last==l<h<=38 and 50000000%1000==0)
        last=h
        corner_boxes(price,more,h,g)
        inc=Q(3,2)*scale**3*Q(g,1000)*(Q(h,1000)**4-Q(l,1000)**4)
        corner+=inc
        if l>=26:
            tail+=inc
    cases=[prism,corner,tail+caps[19],caps[26]]
    print("Prism, corner, mixed and large ball, lower trillionths",
          *[int(x*10**12) for x in cases])
    require(min(cases)>Q(1425500,10**12))
    return Q(4,5)*Q(1425500,10**12)


def projected_fan():
    # One link may only cover the inset in one direction.
    a,u,e,g0=Q('.288675'),Q('.075'),Q('.00000001'),Q('.219')
    A,B=Q('.0867'),Q('.150001')
    t=Q('.395')
    # T <= u+e - (a-u)*g*(1.732*(1-g^2/6)-g/2).
    require(2*(u+e)<B)
    require(2*(a-u)*(Q('1.732')*(1-g0**2/6)-g0/2)>t)
    # (A-t*g)*(.866-.28*g) - T has positive constant,
    # positive quadratic and positive combined linear + cubic terms.
    require(A>t*g0 and A*Q('.866')>u+e)
    require(t*Q('.28')>(a-u)/2)
    require((a-u)*Q('1.732')*(1-g0**2/6)>A*Q('.28')+t*Q('.866'))
    # Lower support increment up to .70, capped above that angle.
    r=Q('.205')
    b=Q('.70')
    cap=Q('.135')
    def poly(x):
        return a*(x-x**3/6)-r*x*x/2
    require(a*(1-b*b/2)-r*b>0 and poly(b)>cap)
    require(Q('.9428')**2<Q(8,9) and a*Q('.9428')-r*Q(2,3)>cap)
    require(Q('1.23')-Q('.13')-5*Q('.000021')>Q('1.099')>5*g0)
    tilt=Q('.000021')
    require((a-u)*(1+g0*(Q('1.732')*(1-g0*g0/6)-g0/2))>Q('.288676')+e)
    require(Q('.25')+g0/8<Q('.28') and Q('.866')>Q('.28')*g0)
    require(tilt*tilt<e and tilt/(1-tilt**2)<Q('.000022'))
    require(Q('.000043')/(1-tilt**2)<Q('.00005'))
    require(B+Q('.00005')<Q('.151') and Q('.152')<a)
    require(Q('.9428')*(a-Q('.152'))>Q('.0011'))
    require(Q('.707')**2<Q(1,2) and Q(3,8)<Q('.613')**2)
    require(Q('.289')**2>Q(1,12))
    budget=4*A+B
    error=5*(Q('.00005')+Q('.642')*tilt)
    arms=[Q(z,1000) for z in (642,428,385,29,0)]
    gaps=[]
    require(5*g0==Q(1095,1000))
    for i in range(1095):
        lo,hi=Q(i,1000),Q(i+1,1000)
        slide=budget-t*lo
        require(slide>0 and Q('.289')*hi<1)
        proj=min(1,(slide+error+(hi+5*tilt)/2)/(1-Q('.289')*hi))
        spin=sum(v*min(g0,max(0,hi-j*g0)) for j,v in enumerate(arms))
        dist=Q('.04537')+error+slide+proj*spin
        x=min(b,Q('1.099')-hi)
        support=max(Q('.408')+min(cap,poly(x)),Q('.707')-Q('.613')*(Q('.13')+hi+5*tilt))
        gaps.append(support-dist)
    print("Projected fan, 1095 lower margins, minimum in millionths",int(10**6*min(gaps)))
    require(min(gaps)>Q('.004'))
    # Same-body case. A return requires almost all of the slide budget.
    for m,c,s in [(3,-Q(1,2),Q(2)),(5,Q('.30902'),Q('.93'))]:
        require(m*m*(Q(1,3)-Q('.000021')-c)>(1-c)*s*s)
    require(3*(B+Q('.00006'))<Q('.408')*2)
    require(4*A+B+5*Q('.00006')-t*Q('.31')<Q('.408')*Q('.93'))
    # Composition close to identity cannot permute distinct vertices.
    err=5*Q('.000021')
    require(Q('.31')+err+Q('.13')<1)
    # Projected change in the normal plane to the ideal edge.
    require((Q('.31')**2/2+err)**2<2*(1-Q(241,243)))
    require(Q(12,5*3)==Q(4,5))
    print("Projected fan, return and failure-count tests passed")


def tracked_boxes(price,more,left,h,blocked,gain):
    # Shifted center from the first obstruction at scale blocked/1000.
    # An outward bound on the displacement at scales (left,h] in thousandths.
    p=75*C//h
    shift=(C*306*left+C*694*blocked+1000*left-1)//(1000*left)
    low=101*C//1000
    high=shift+2*C//1000
    # Variables height and nearest side distance.
    stack=[([low,min(3*C,p-shift)],[high,3*C])]
    count=0
    while stack:
        (a,m),(A,M)=stack.pop()
        count+=1
        b=94280904*m//C+a//3
        B=divup(94280905*M,C)+divup(A,3)
        # Projected second distance, from weighted sums.
        m2=m
        for i in range(1,12):
            m2=max(m2,(i+1)*p-i*M-isqrt((i*i-i+1)*shift*shift)-1)
        c=94280904*m2//C+a//3
        b=min(b,260*C//100)
        c=min(c,260*C//100)
        chord=1+isqrt(max(0,C*C-a*a-m*m)) if a*a+m*m<C*C else 0
        v=radial(-a,B,75*C//100,True) if a<75*C//100 else 0
        vs=radial(-a,B,C//4,True) if a<C//4 else 0
        if all(occupied(pr,A,b,c)-pay*v-small*vs-divup(W*10000*chord,C)>=gain*10*W
               for pr,pay,small in [(price,20060,1186),(more,21600,1650)]):
            continue
        require(count<7200)
        stack.extend(halve([a,m],[A,M]))
    return count


def tracked_gain(price,more,price2,rho,L,K,eps,t,scale):
    # Retain the geometry and rounding tests for the earlier two radii.
    require(central_gain(price,more,price2,rho,L,K,eps,t,scale)==Q(1140400,10**12))
    inset=Q('.075')
    height=Q('.000001')
    top=height+Q('.000020')
    D=Q(359,1174)
    require(D<Q('.306') and D/3>Q('.101') and C%1000==0)
    require(top/Q('.013')<Q('.002') and 371*top<Q('.6')*Q('.013'))
    require((1+D)*Q('.038')<inset and Q('.9428')*inset>Q('.038'))
    require(4*Q('.0198')<Q('.816') and 3*K/L<Q('.00145'))
    require(50000000%1000==0)
    def net(v):
        return v/Q('1.303')-Q('.00145')
    require(flat_credit(price2,942,0,331,[(3030,80)])>Q('.049'))
    require((inset+Q('.05'))*Q('.9428')>Q('1.819')*rho and height<rho/1000)
    area=Q('.433')*(1-2*Q('1.733')*(inset+Q('.05')))**2
    require(1-2*Q('1.733')*(inset+Q('.05'))>0)
    prism=L*net(Q('.32'))*height*area/(Q(88,21)*eps)
    # The largest clear ball covers all smaller parameter ranges.
    radius=Q('.0198')
    require(inset-radius>Q('.919')*rho and top+radius<Q('.331')*rho)
    require(2*inset-radius>Q('2.169')*rho)
    require(2*Q('2.169')-Q('.919')<4*Q('1.732'))
    central_boxes(price2,919*C//1000,331*C//1000,2169*C//1000,49000)
    table={
        13:[1698,1875,1992,2109,2187,2255,2206,2070,1875,1669,1464,1289,1210],
        14:[1698,1855,1982,2089,2167,2187,2109,1972,1747,1542,1357,1190],
        16:[1698,1845,1953,2050,2089,2070,1933,1718,1503,1328,1151],
        18:[1698,1825,1933,1982,1992,1904,1679,1474,1289,1122],
        20:[1698,1815,1865,1875,1865,1640,1435,1250,1093],
        22:[1679,1757,1786,1786,1601,1396,1220,1054],
        24:[1640,1679,1698,1562,1367,1190,1015],
        26:[1581,1601,1523,1328,1151,995],
        28:[1503,1484,1289,1112,956],
        30:[1435,1250,1083,927],
        32:[1220,1044,898],
        33:[1112,956,898],
    }
    cases=[prism]
    cap=Q(0)
    count=0
    for j in sorted(table):
        require(13<=j<=33)
        left=j
        saved=Q(0)
        for gain in table[j]:
            h=min(left+2,38)
            require(j<=left<h<=38 and gain>0)
            count+=tracked_boxes(price,more,left,h,j,gain)
            saved+=Q(3,2)*scale**3*Q(gain,1000)*(Q(h,1000)**4-Q(left,1000)**4)
            left=h
        require(left==38)
        cases.append(cap+saved)
        cap=L*net(Q('.049'))*Q(3*j,5000)**3*Q('.0299')/eps
    cases.append(cap)
    print("Tracked corner boxes",count)
    print("Prism, first obstruction and all clear, lower trillionths",
          *[int(x*10**12) for x in cases])
    require(min(cases)>Q(3203800,10**12))
    return Q(4,5)*Q(3203800,10**12)


def pair_boxes(price2,mn,ax,sm,ppm):
    # Two projected side distances. Above the chord cutoff the volume
    # cost can be bounded using the outside face alone.
    mx=divup(sm,2)
    require(C<=mn<=mx and sm<=3*C)
    r=80*C//100
    stack=[([mn,0],[mx,ax])]
    count=0
    while stack:
        (m,a),(M,A)=stack.pop()
        count+=1
        y=94280904*m//C+a//3
        u=94280904*max(m,sm-M)//C+a//3
        V=divup(W*(2*r**3-3*a*r*r+a**3),4*r**3) if a<r else 0
        if 100*(occupied(price2,A,y,u)-3030*V)>=ppm*W:continue
        require(count<50000)
        stack.extend(halve([m,a],[M,A]))
    return count

def curved_boxes(price,more,left,h,blocked,gain):
    p=75*C//h
    shift=(C*306*left+C*694*blocked+1000*left-1)//(1000*left)
    error=2*C//1000
    low=101*C//1000
    high=shift+error
    stack=[([low,min(3*C,p-shift)],[high,3*C])]
    count=0
    while stack:
        (a,m),(A,M)=stack.pop()
        count+=1
        # Planar motion is only the horizontal component.
        dist2=shift*shift-(a-error)**2
        require(dist2>=0)
        m=max(m,min(3*C,p-isqrt(dist2)-1))
        if m>M:continue
        b=94280904*m//C+a//3
        B=divup(94280905*M,C)+divup(A,3)
        m2=m
        for i in range(1,12):
            m2=max(m2,(i+1)*p-i*M-isqrt((i*i-i+1)*dist2)-1)
        c=94280904*m2//C+a//3
        b=min(b,260*C//100)
        c=min(c,260*C//100)
        chord=1+isqrt(max(0,C*C-a*a-m*m)) if a*a+m*m<C*C else 0
        v=radial(-a,B,75*C//100,True) if a<75*C//100 else 0
        vs=radial(-a,B,C//4,True) if a<C//4 else 0
        if all(occupied(pr,A,b,c)-pay*v-small*vs-divup(W*10000*chord,C)>=gain*10*W
               for pr,pay,small in [(price,20060,1186),(more,21600,1650)]):
            continue
        require(count<10000)
        stack.extend(halve([a,m],[A,M]))
    return count

def integrated_fan():
    # One link may only cover the inset in one direction.
    a,u,e,g0=Q('.288675'),Q('.079'),Q('.00000001'),Q('.236')
    A,B=Q('.0913'),Q('.158001')
    t=Q('.385')
    # T <= u+e - (a-u)*g*(1.732*(1-g^2/6)-g/2).
    require(2*(u+e)<B)
    require(2*(a-u)*(Q('1.732')*(1-g0**2/6)-g0/2)>t)
    # (A-t*g)*(.866-.28*g) - T has positive constant,
    # positive quadratic and positive combined linear + cubic terms.
    require(A>t*g0 and A*Q('.866')>u+e)
    require(t*Q('.28')>(a-u)/2)
    require((a-u)*Q('1.732')*(1-g0**2/6)>A*Q('.28')+t*Q('.866'))
    # Lower support increment up to .70, capped above that angle.
    r=Q('.205')
    b=Q('.70')
    cap=Q('.135')
    def poly(x):
        return a*(x-x**3/6)-r*x*x/2
    require(a*(1-b*b/2)-r*b>0 and poly(b)>cap)
    require(Q('.9428')**2<Q(8,9) and a*Q('.9428')-r*Q(2,3)>cap)
    require(Q('1.23')-Q('.13')-5*Q('.000021')>Q('1.099'))
    tilt=Q('.000021')
    require((a-u)*(1+g0*(Q('1.732')*(1-g0*g0/6)-g0/2))>Q('.288676')+e)
    require(Q('.25')+g0/8<Q('.28') and Q('.866')>Q('.28')*g0)
    require(tilt*tilt<e and tilt/(1-tilt**2)<Q('.000022'))
    require(Q('.000043')/(1-tilt**2)<Q('.00005'))
    require(B+Q('.00005')<Q('.159') and Q('.160')<a)
    require(Q('.9428')*(a-Q('.160'))>Q('.0011'))
    require(Q('.707')**2<Q(1,2) and Q(3,8)<Q('.613')**2)
    require(Q('.289')**2>Q(1,12))
    require(Q(".642")+B<Q(".81"))
    budget=4*A+B
    error=5*(Q('.00005')+Q('.81')*tilt)
    arms=[Q(z,1000) for z in (642,428,385,29,0)]
    gaps=[]
    require(5*g0==Q(1180,1000))
    for i in range(1180):
        lo,hi=Q(i,1000),Q(i+1,1000)
        slide=budget-t*lo
        require(slide>0 and Q('.289')*hi<1)
        proj=(slide+error+(hi+5*tilt)/2-Q('.289')*lo**2/4)/(1-Q('.289')*hi)
        require(proj>=hi/2)
        loss=max(0,1-proj**2)*max(0,2*A-t*hi)/3
        spin=0
        for j in range(4):
            w=min(hi,g0*(j+1))
            spin+=(arms[j]-arms[j+1])*(w*proj-w*w/4)
        dist=Q('.04537')+error+slide+spin-loss
        x=max(0,min(b,Q('1.099')-hi))
        support=max(Q('.408')+min(cap,poly(x)),Q('.707')-Q('.613')*(Q('.13')+hi+5*tilt))
        gaps.append(support-dist)
    print("Integrated fan, 1180 lower margins, minimum in millionths",int(10**6*min(gaps)))
    require(min(gaps)>Q('.004'))
    # Same-body case. A return requires almost all of the slide budget.
    for m,c,s in [(3,-Q(1,2),Q(2)),(5,Q('.30902'),Q('.93'))]:
        require(m*m*(Q(1,3)-Q('.000021')-c)>(1-c)*s*s)
    require(3*(B+Q('.00006'))<Q('.408')*2)
    require(4*A+B+5*Q('.00006')-t*Q('.38')<Q('.408')*Q('.93'))
    # Composition close to identity cannot permute distinct vertices.
    err=5*Q('.000021')
    require(Q('.38')+err+Q('.13')<1)
    # Projected change in the normal plane to the ideal edge.
    require((Q('.38')**2/2+err)**2<2*(1-Q(241,243)))
    require(Q(12,5*3)==Q(4,5))
    print("Integrated fan, return and failure-count tests passed")



def arc_boxes(price,more,left,h,blocked,gain):
    p=79*C//h
    shift=(C*306*left+C*694*blocked+1000*left-1)//(1000*left)
    error=2*C//1000
    low=101*C//1000
    high=shift+error
    stack=[([low,min(3*C,p-shift)],[high,3*C])]
    count=0
    while stack:
        (a,m),(A,M)=stack.pop()
        count+=1
        # Planar motion is only the horizontal component.
        dist2=shift*shift-(a-error)**2
        require(dist2>=0)
        m=max(m,min(3*C,p-isqrt(dist2)-1))
        if m>M:continue
        b=94280904*m//C+a//3
        B=divup(94280905*M,C)+divup(A,3)
        m2=m
        for i in range(1,12):
            m2=max(m2,(i+1)*p-i*M-isqrt((i*i-i+1)*dist2)-1)
        c=94280904*m2//C+a//3
        b=min(b,260*C//100)
        c=min(c,260*C//100)
        chord=1+isqrt(max(0,C*C-a*a-m*m)) if a*a+m*m<C*C else 0
        v=radial(-a,B,75*C//100,True) if a<75*C//100 else 0
        vs=radial(-a,B,C//4,True) if a<C//4 else 0
        if all(occupied(pr,A,b,c)-pay*v-small*vs-divup(W*10000*chord,C)>=gain*10*W
               for pr,pay,small in [(price,20060,1186),(more,21600,1650)]):
            continue
        require(count<10000)
        stack.extend(halve([a,m],[A,M]))
    return count

def deep_boxes(price,more,left,h,blocked,gain):
    p=85*C//h
    shift=(C*306*left+C*694*blocked+1000*left-1)//(1000*left)
    error=2*C//1000
    low=101*C//1000
    high=shift+error
    stack=[([low,min(3*C,p-shift)],[high,3*C])]
    count=0
    while stack:
        (a,m),(A,M)=stack.pop()
        count+=1
        # Planar motion is only the horizontal component.
        dist2=shift*shift-(a-error)**2
        require(dist2>=0)
        m=max(m,min(3*C,p-isqrt(dist2)-1))
        if m>M:continue
        b=94280904*m//C+a//3
        B=divup(94280905*M,C)+divup(A,3)
        m2=m
        for i in range(1,12):
            m2=max(m2,(i+1)*p-i*M-isqrt((i*i-i+1)*dist2)-1)
        c=94280904*m2//C+a//3
        b=min(b,260*C//100)
        c=min(c,260*C//100)
        chord=1+isqrt(max(0,C*C-a*a-m*m)) if a*a+m*m<C*C else 0
        v=radial(-a,B,75*C//100,True) if a<75*C//100 else 0
        vs=radial(-a,B,C//4,True) if a<C//4 else 0
        if all(occupied(pr,A,b,c)-pay*v-small*vs-divup(W*10000*chord,C)>=gain*10*W
               for pr,pay,small in [(price,20060,1186),(more,21600,1650)]):
            continue
        require(count<10000)
        stack.extend(halve([a,m],[A,M]))
    return count

def disk_clearance():
    # Section 5.27, units r for distances, R for the nearest-face boxes.
    D=Q(359,1174)
    R=Q('.694')
    require(R+D<1 and R<Q('.816'))
    require(Q('.000012')*371<R*Q('.010'))
    require(Q('1.155')**2>Q(4,3))
    for p in [0,R]:
        for w in [2*p/3,Q('1.155')*p]:
            require(p*p+D*w+D*D<1)
            require(p*p+Q(3,2)*(R-w/2)**2-2*D*(R-w)+D*D<1)
    # c at most 1 up to a=1/3, then use the first cap support.
    # If a<.57 the full first plane disk cannot fit.
    require((Q('.57')+Q('.003'))**2<Q(1,3))
    require(Q(1,371)<Q('.003'))
    peak=Q(0)
    for j in range(1000):
        x,X=Q(j,1000),Q(j+1,1000)
        u=Q(1)
        if j>=334:
            u=min(u,X/3+Q(1+isqrt(8*(1000000-j*j)),3000))
        ub=min(u,5*X/3+Q('.006')) if j<570 else u
        for a in [x,X]:
            for b in [x/3,ub]:
                for c in [x/3,u]:
                    g=Q(3,2)*R**2*(a*a+b*b+c*c-a*(b+c)+b*c)-2*D*R*(-a+b+c)+D**2
                    peak=max(peak,g)
    require(peak<1)
    print("Squared distance bound, nearest face, upper millionths",1+int(peak*10**6))


def late_face(after,u,block,left,h,gain):
    # Intervals of levels (left,h] in thousandths. block is first obstruction.
    p=u*C//h
    shift=divup(C*(306*left+694*block),1000*left)
    err=2*C//1000
    low=101*C//1000
    high=shift+err
    stack=[([low,p-shift,0],[high,3*C,2*C])]
    count=0
    while stack:
        (a,m,w),(A,M,W0)=stack.pop()
        count+=1
        dist2=shift*shift-(a-err)**2
        require(dist2>=0)
        m=max(m,p-isqrt(dist2)-1)
        if m>M:continue
        b=94280904*m//C+a//3
        B=divup(94280905*M,C)+divup(A,3)
        chord=1+isqrt(C*C-a*a-m*m) if a*a+m*m<C*C else 0
        W0=min(W0,2*chord)
        if w>W0:continue
        m2=m
        for i in range(1,9):
            m2=max(m2,(i+1)*p-i*M-isqrt((i*i-i+1)*dist2)-1)
        if w>0:
            m2=max(m2,((2*C-chord+w)*173205080//C-M)//2)
        c=94280904*m2//C+a//3
        v=radial(-a,B,75*C//100,True) if a<75*C//100 else 0
        vs=radial(-a,B,C//4,True) if a<C//4 else 0
        if occupied(after,A,b,c)-29850*v-1810*vs-divup(W*10000*W0,2*C)>=gain*10*W:
            continue
        require(count<35000)
        stack.extend(halve([a,m,w],[A,M,W0]))
    return count


def late_two(after,u,block,left,h,gain):
    # Intervals of levels (left,h] in thousandths. block is first obstruction.
    p=u*C//h
    shift=divup(C*(306*left+694*block),1000*left)
    err=2*C//1000
    low=359*C//3522
    high=shift+err
    stack=[([low,p-shift,0],[high,3*C,2*C])]
    count=0
    while stack:
        (a,m,w),(A,M,W0)=stack.pop()
        count+=1
        dist2=shift*shift-(a-err)**2
        require(dist2>=0)
        m=max(m,p-isqrt(dist2)-1)
        if m>M:continue
        b=94280904*m//C+a//3
        B=divup(94280905*M,C)+divup(A,3)
        chord=1+isqrt(C*C-a*a-m*m) if a*a+m*m<C*C else 0
        W0=min(W0,max(2*chord,min(18*C//100,4*chord)))
        if w>W0:continue
        m2=m
        for i in range(1,9):
            m2=max(m2,(i+1)*p-i*M-isqrt((i*i-i+1)*dist2)-1)
        if w>0:
            m2=max(m2,((190*C//100-chord+(w if w>18*C//100 else w//2))*173205080//C-M)//2)
        c=94280904*m2//C+a//3
        v=radial(-a,B,75*C//100,True) if a<75*C//100 else 0
        vs=radial(-a,B,C//4,True) if a<C//4 else 0
        if occupied(after,A,b,c)+wide_discount(A,min(b,c))*W-26671*v-1810*vs-divup(W*10000*W0,2*C)>=gain*10*W:
            continue
        require(count<35000)
        stack.extend(halve([a,m,w],[A,M,W0]))
    return count


def later_bands(after,scale,rows):
    # Same blocked vertex. The last test starts before .057.
    require(2801192<57*50000 and 50000*72<=4050000)
    require(3*Q('2.4')*Q('.072')<Q('.816'))
    require(Q('.306')+Q('.694')*Q(25,57)<Q('.611'))
    require(Q('.079')>Q('.072')*Q('.611'))
    require(Q('.9428')*Q('.079')>Q('.072'))
    require(Q('1.306')*Q('.025')<Q('.079'))
    require(Q('.000012')/Q('.057')<Q('.002'))
    require(2*Q('.816')>1 and Q('.072')*3<Q('.288675'))
    tests={}
    count=0
    require(Q(179,1000)<Q('.18') and 4*(1-Q(359,3522)**2)<Q('1.99')**2)
    require(Q('.611')**2+Q('.002')**2<1 and Q('.816')*Q('1.9')>Q('1.5'))
    for u,j,prices in rows:
        require(u in (79,85) and 11<=j<=25 and 1<=len(prices)<=5)
        bonus=Q(0)
        left=57
        for gain in prices:
            h=left+3
            require(h<=72 and gain>0)
            if left>=63:
                count+=late_two(new_price(),u,j,left,h,gain)
            else:
                require(h<=63)
                count+=late_face(after,u,j,left,h,gain)
            bonus+=Q(3,2)*scale**3*Q(gain,1000)*(Q(h,1000)**4-Q(left,1000)**4)
            left=h
        tests[u,j]=bonus
    print("Late face boxes",count)
    return tests


def more_faces(after,scale):
    rows=[
        (79,11,[290,191,122]),
        (79,13,[218,131,80,52]),
        (79,15,[178,111,66,43]),
        (79,17,[146,94,58,36]),
        (79,18,[125,85,49,29,10]),
        (79,19,[117,75,46,26,10]),
        (79,20,[105,70,45,18]),
        (79,21,[100,66,41]),
        (79,22,[90,60,34]),
        (79,23,[82,51]),
        (79,24,[75]),
        (79,25,[60]),
        (85,16,[265,190,115,74]),
        (85,19,[211,135,97]),
        (85,21,[195,141]),
        (85,23,[145]),
    ]
    return later_bands(after,scale,rows)


def face_radius(j):
    return Q(694*j,10**6)


def face_rate(j):
    return {11:112,13:109,14:107,15:106,16:104,17:102,18:101,19:99,20:98,21:96,
            22:95,23:93,24:92,25:90,26:89,27:87,28:86,29:84,30:83,31:81,32:80,
            33:78,34:75,35:68,36:62,37:56}[j]


def second_point(j,L,eps,scale):
    if j>29:
        return Q(0)
    b=Q({25:210,26:199,27:180,28:160,29:140}.get(j,220),10000)
    r=Q(j,1000)
    require(Q('.014')<=b<=Q('.022'))
    require(r+b+Q('.306')*abs(r-b)<Q('.048'))
    R=Q('.694')*b
    require(R<=Q('.0156') and Q('.025678')+R<Q('.048'))
    require(Q('.0000105')*371<R)
    clear=L*(Q('.0425')/Q('1.303')-Q('.00145'))*R**3*Q('.0299')/eps
    # corner_boxes in central_gain already checks each of these gains.
    bands=[(22,24,1500),(24,26,1480),(26,27,1480),(27,30,1150),(30,32,970),
           (32,33,870),(33,34,680),(34,35,500),(35,36,330),(36,37,230),(37,38,50)]
    blocked=sum(Q(3,2)*scale**3*Q(g,1000)*(Q(h,1000)**4-Q(l,1000)**4)
                for l,h,g in bands)
    require(blocked>Q(1308782,10**12))
    return min(blocked,clear)


def two_points(price,more,price2,rho,L,K,eps,t,scale,after):
    second_clear(price2,rho)
    disk_clearance()
    tests=more_faces(after,scale)
    paired=integrated_gain(price,more,price2,rho,L,K,eps,t,scale,tests)
    # Alternative 1. A point over the deeper triangle.
    rows={
        11:[1704,1811,1901,1979,2046,2105,2156,2202,2240,2271,2299,2322,2342,2360,2375,2389,2347,2338,2307,2267,2199,2096,2013,1916,1819,1736,1648,1565,1483,1403,1251,1166,1102,1041,979,921,866,813,763,718,677,639],
        13:[1704,1795,1875,1944,2006,2060,2109,2153,2192,2226,2255,2280,2302,2322,2300,2306,2276,2225,2160,2057,1971,1876,1784,1698,1615,1531,1449,1372,1218,1148,1080,1004,952,895,840,789,740,696,656,619],
        14:[1704,1789,1864,1930,1989,2041,2089,2131,2170,2205,2235,2261,2284,2284,2278,2256,2203,2142,2038,1951,1856,1767,1682,1599,1515,1432,1356,1204,1133,1065,1003,934,882,827,777,729,686,646,610],
        15:[1704,1784,1855,1918,1974,2024,2070,2112,2150,2185,2215,2242,2251,2256,2236,2183,2121,2053,1932,1838,1748,1659,1580,1499,1416,1340,1189,1117,1051,988,931,868,815,764,718,676,637,600],
        16:[1704,1779,1846,1906,1960,2009,2054,2094,2131,2166,2196,2216,2236,2217,2164,2103,2034,1913,1819,1729,1642,1563,1481,1397,1321,1173,1102,1036,974,917,861,803,752,707,665,627,591],
        17:[1704,1775,1839,1896,1948,1995,2038,2078,2114,2148,2177,2198,2195,2144,2085,2012,1893,1801,1711,1626,1541,1465,1383,1305,1157,1088,1022,960,901,848,784,741,693,652,617,582],
        18:[1704,1771,1832,1887,1937,1983,2024,2063,2098,2131,2158,2169,2123,2068,1991,1873,1782,1692,1611,1527,1443,1367,1287,1142,1073,1007,945,888,838,785,726,683,640,602,572],
        19:[1704,1768,1826,1879,1927,1971,2012,2049,2084,2116,2133,2104,2048,1972,1886,1763,1674,1595,1509,1425,1350,1271,1127,1059,994,933,875,822,773,727,670,631,593,559],
        20:[1704,1765,1820,1871,1918,1960,2000,2036,2070,2099,2077,2031,1955,1866,1745,1656,1572,1491,1410,1334,1256,1113,1045,980,918,861,808,761,712,675,619,583,547],
        21:[1704,1762,1815,1864,1909,1950,1989,2024,2058,2059,2014,1937,1847,1727,1637,1549,1469,1395,1318,1240,1098,1031,966,906,849,795,750,703,663,625,573,539],
        22:[1704,1760,1811,1858,1901,1941,1979,2013,2036,1995,1913,1831,1707,1617,1526,1452,1379,1302,1224,1081,1016,952,893,836,782,735,693,652,617,581,522],
        23:[1704,1757,1806,1852,1894,1933,1969,2003,1973,1896,1811,1718,1599,1510,1437,1359,1284,1208,1066,1002,939,879,823,770,721,683,640,606,573,506],
        24:[1704,1755,1802,1846,1887,1925,1960,1952,1879,1794,1700,1580,1492,1421,1343,1267,1194,1052,986,924,866,810,757,710,669,631,591,560,481],
        25:[1704,1753,1799,1841,1881,1918,1930,1859,1777,1681,1561,1476,1405,1326,1249,1178,1037,971,911,853,797,745,699,656,622,584,542,428],
        26:[1704,1751,1795,1836,1875,1902,1839,1759,1665,1543,1460,1386,1309,1235,1162,1022,956,897,839,785,733,686,646,606,569,499,379],
        27:[1704,1750,1792,1832,1869,1819,1742,1648,1553,1442,1370,1292,1218,1142,1007,943,882,826,772,721,676,635,595,556,446,333],
        28:[1704,1748,1789,1828,1798,1723,1630,1534,1423,1352,1275,1202,1124,992,928,868,813,759,710,665,624,585,514,395,293],
        29:[1704,1747,1787,1777,1700,1612,1518,1404,1330,1261,1185,1108,978,914,855,799,746,699,654,613,569,465,351,255],
        30:[1704,1745,1754,1679,1594,1500,1386,1313,1245,1167,1095,963,900,841,785,734,687,644,603,531,416,311,220],
        31:[1704,1727,1663,1576,1481,1399,1297,1228,1149,1080,948,886,827,772,721,675,633,584,481,373,274,187],
        32:[1704,1643,1559,1464,1379,1282,1212,1134,1066,934,872,814,759,708,664,622,547,434,332,239,155],
        33:[1623,1540,1447,1362,1268,1191,1118,1050,916,858,800,746,697,652,601,501,392,294,204,123],
        34:[1521,1430,1346,1253,1176,1102,1031,903,844,787,734,685,640,565,455,351,257,170,94],
        35:[1413,1326,1252,1162,1084,1015,890,830,774,721,673,619,522,412,311,220,138,65],
        36:[1309,1236,1146,1069,1000,876,817,760,708,662,585,476,371,277,187,109],
        37:[1216,1128,1053,983,862,799,747,696,640,542,432,331,238,155,80],
    }
    require(sorted(rows)==[11]+list(range(13,38)))
    cap=Q(0)
    old=Q(0)
    corners=0
    deep=[]
    for j in sorted(rows):
        saved=Q(0)
        left=j
        for gain in rows[j]:
            if left==41:left=42
            h=left+1
            require((j<=left<h<=41 or 42<=left<h<=54) and gain>51)
            corners+=deep_boxes(price,more,left,h,j,gain)
            residual=Q(gain,1000) if h<=38 else Q('.95')*Q(gain-51,1000)
            saved+=Q(3,2)*scale**3*residual*(Q(h,1000)**4-Q(left,1000)**4)
            left=h
        extra=max([Q(0)]+[v for (u,k),v in tests.items() if u==85 and k>=j])
        deep.append(cap+saved+extra)
        radius=face_radius(j)
        m=int(1000*(Q('.085')-radius)/rho)*C//1000
        sm=int(1000*(Q('.170')-radius)/rho)*C//1000
        ax=(1+int(1000*(Q('.000012')+radius)/rho))*C//1000
        require(m>838*C//1000 and ax<=429*C//1000 and 2*sm-m<4*173205080)
        pair_boxes(price2,max(C,m),ax,sm,face_rate(j)*1000)
        if m<C:central_boxes(price2,m,ax,sm,face_rate(j)*1000,True)
        v=Q(face_rate(j),1000)
        cap+=L*(v/Q('1.303')-Q('.00145'))*(radius**3-old**3)*Q('.0299')/eps
        old=radius
    deep.append(cap)
    print("Deeper boxes and minimum trillionths",corners,int(min(deep)*10**12))
    # Alternative 2. Mean of a height clipped at top.
    top=Q('.000008')
    inset=Q('.085')
    prev=mean=Q(0)
    for i in range(95,276,5):
        depth=Q(i,1000)
        y=int(1000*depth*Q('.9428')/rho)
        v=flat_credit(price2,y,0,1,[(3030,80)])
        rate=L*(v/Q('1.303')-Q('.00145'))/(Q(88,21)*eps)
        require(rate>=prev and depth>inset and top<rho/1000)
        area=Q('.433')*(1-Q('3.466')*depth)**2
        mean+=(rate-prev)*area*top/3
        prev=rate
    print("Mean profile lower trillionths",int(mean*10**12))
    # Alternative 3. A low face covers the deeper triangle.
    slope=Q('.000014')
    require(Q('.866')-3*inset>Q('.61') and top<Q('.61')*slope)
    require(top+2*Q('.006')*slope<Q('.0000105'))
    g=Q('.269')
    require((Q('.288675')-inset)*(1+g*(Q('1.732')*(1-g*g/6)-g/2))
            >Q('.28867601'))
    require(slope**2<Q('.00000001') and g+Q('.00001')<Q('.270'))
    sep=Q('.048')
    require(Q('.079')-Q('.27')*sep>Q('.066'))
    require(1-Q('3.466')*inset>Q('.70') and Q('.70')*Q('.96')>sep)
    require(1-Q('.27')**2/2>Q('.96'))
    require(sep==Q('.048'))
    vals=[min(deep),mean,paired]
    print("Three improved alternatives, lower trillionths",*[int(v*10**12) for v in vals])
    require(min(vals)>Q(10190000,10**12))
    return Q(4,5)*Q(10190000,10**12)


def integrated_gain(price,more,price2,rho,L,K,eps,t,scale,tests):
    require(layered_gain(price,more,price2,rho,L,K,eps,t,scale)==Q(4692000,10**12))
    integrated_fan()
    def net(v):
        return v/Q('1.303')-Q('.00145')
    inset=Q('.079')
    top=Q('.000012')
    # The altitude of the inset is sqrt(3)/2 - 3*inset.
    require(Q('.866')**2<Q(3,4)<Q('.8661')**2)
    require(Q('.866')-3*inset>Q('.628'))
    require(Q('.8661')-3*inset<Q('.630'))
    slope=Q('.000019')
    require(slope*Q('.630')<top<Q('.000020')*Q('.628'))
    require(top<rho/1000 and 3*K/L<Q('.00145'))
    # Thirty-seven disjoint height layers on shrinking central triangles.
    layers=Q(0)
    prev=inset
    for i in range(95,276,5):
        depth=Q(i,1000)
        y=int(1000*depth*Q('.9428')/rho)
        require(y>1000 and depth>rho and 1>Q('3.466')*depth)
        v=flat_credit(price2,y,0,1,[(3030,80)])
        require(net(v)>0)
        area=Q('.433')*(1-Q('3.466')*depth)**2
        layers+=L*net(v)*area*slope*(depth-prev)/(Q(88,21)*eps)
        prev=depth
    # Lower bounds for 1000*v, one entry per .001 interval,
    # omitting (.041,.042] in each row.
    table={
        11:[1704,1811,1901,1979,2046,2105,2156,2202,2240,2271,2299,2322,2342,2360,2372,2373,2321,2253,2183,2103,1999,1895,1788,1689,1598,1509,1422,1339,1257,1178,1032,967,906,848,794,743,698,656,617,582,549,517],
        13:[1704,1795,1875,1944,2006,2060,2109,2153,2192,2226,2255,2280,2299,2303,2278,2207,2142,2049,1948,1845,1741,1648,1557,1467,1383,1301,1219,1141,1002,935,875,818,764,716,672,631,594,559,525,497],
        14:[1704,1789,1864,1930,1989,2041,2089,2131,2170,2205,2235,2258,2275,2257,2187,2123,2030,1930,1827,1723,1631,1539,1450,1365,1283,1202,1126,987,921,861,805,752,705,661,622,584,549,517,484],
        15:[1704,1784,1855,1918,1974,2024,2070,2112,2150,2185,2214,2237,2231,2166,2103,2028,1910,1808,1705,1615,1519,1433,1349,1267,1186,1110,973,910,848,792,740,694,651,612,575,541,509,417],
        16:[1704,1779,1846,1906,1960,2009,2054,2094,2131,2166,2196,2214,2148,2089,2024,1911,1804,1702,1607,1515,1426,1342,1259,1179,1103,965,903,844,786,736,690,648,609,573,538,502,358],
        17:[1704,1775,1839,1896,1948,1995,2038,2078,2114,2148,2178,2129,2071,2005,1893,1786,1685,1590,1497,1409,1326,1243,1163,1088,952,890,831,776,724,679,638,600,564,530,430,306],
        18:[1704,1771,1832,1887,1937,1983,2024,2063,2098,2131,2109,2052,1987,1875,1768,1668,1573,1480,1392,1309,1226,1147,1073,938,876,818,764,715,669,628,590,555,514,370,261],
        19:[1704,1768,1826,1879,1927,1971,2012,2049,2084,2090,2035,1968,1865,1749,1650,1555,1462,1376,1293,1210,1132,1058,924,863,805,752,704,660,618,581,545,443,320,220],
        20:[1704,1765,1820,1871,1918,1960,2000,2036,2070,2017,1949,1847,1732,1632,1537,1445,1359,1277,1194,1116,1043,910,850,793,740,693,650,610,572,528,385,275,182],
        21:[1704,1762,1815,1864,1909,1950,1989,2024,1997,1928,1828,1714,1614,1520,1428,1343,1260,1178,1101,1028,897,837,780,728,682,640,600,560,460,335,234,147],
        22:[1704,1760,1811,1858,1901,1941,1979,1975,1909,1809,1697,1597,1502,1411,1326,1244,1162,1085,1014,883,823,767,717,671,630,591,546,402,290,196,114],
        23:[1704,1757,1806,1852,1894,1933,1952,1889,1791,1686,1580,1485,1395,1310,1227,1146,1070,999,870,810,755,706,661,620,581,479,352,249,161,83],
        24:[1704,1755,1802,1846,1887,1925,1870,1772,1669,1562,1467,1378,1293,1210,1130,1055,984,856,797,743,695,650,610,564,422,307,211,128,53],
        25:[1704,1753,1799,1841,1881,1850,1754,1651,1544,1450,1361,1277,1193,1114,1040,969,842,784,731,684,640,600,502,372,266,176,96],
        26:[1704,1751,1795,1836,1831,1735,1633,1525,1432,1344,1260,1177,1098,1024,955,829,771,719,673,630,582,445,327,228,142,66],
        27:[1704,1750,1792,1810,1716,1614,1508,1414,1326,1243,1161,1083,1009,940,815,758,708,662,619,521,395,285,192,111],
        28:[1704,1748,1789,1697,1595,1494,1397,1309,1225,1144,1067,994,926,802,746,696,651,600,466,349,247,158,80],
        29:[1704,1747,1679,1576,1476,1379,1292,1209,1128,1051,979,912,788,734,685,640,541,416,307,211,126,52],
        30:[1704,1641,1542,1445,1343,1262,1179,1099,1024,952,886,765,712,664,609,481,366,263,171,91],
        31:[1620,1524,1427,1320,1244,1163,1083,1007,937,871,751,700,652,557,432,324,226,139,62],
        32:[1504,1409,1317,1227,1146,1066,992,922,857,738,687,631,503,387,285,191,108],
        33:[1390,1300,1210,1128,1050,976,907,842,725,675,580,454,344,247,159,78],
        34:[1283,1191,1113,1034,960,892,828,712,654,526,409,305,211,127],
        35:[1174,1093,1018,945,877,813,700,606,478,366,268,177,95],
        36:[1077,1002,930,862,799,681,553,432,326,232,145,66],
        37:[986,914,848,785,634,504,390,289,198,114],
    }
    require(sorted(table)==[11]+list(range(13,38)))
    require(C%1000==0 and 50000000%1000==0)
    require(top/Q('.011')<Q('.002') and 371*top<Q('.6')*Q('.011'))
    require(Q('.9428')**2<Q(8,9))
    require(layers>Q(7515000,10**12))
    cases=[]
    require(face_radius(37)==Q('.025678') and 4*face_radius(37)<Q('.816'))
    require(Q('.9428')*inset>face_radius(37))
    cap=Q(0)
    oldradius=Q(0)
    corners=pairs=0
    for j in sorted(table):
        saved=Q(0)
        left=j
        for gain in table[j]:
            if left==41:left=42
            h=left+1
            require((j<=left<h<=41 or 42<=left<h<=54) and gain>51)
            corners+=arc_boxes(price,more,left,h,j,gain)
            residual=Q(gain,1000) if h<=38 else Q('.95')*Q(gain-51,1000)
            saved+=Q(3,2)*scale**3*residual*(Q(h,1000)**4-Q(left,1000)**4)
            left=h
        extra=max([Q(0)]+[v for (u,k),v in tests.items() if u==79 and k>=j])
        cases.append(cap+saved+extra+second_point(j,L,eps,scale))
        radius=face_radius(j)
        mn=int(1000*(inset-radius)/rho)*C//1000
        sm=int(1000*(2*inset-radius)/rho)*C//1000
        ax=(1+int(1000*(top+radius)/rho))*C//1000
        require(mn>838*C//1000 and ax<=429*C//1000 and 2*sm-mn<4*173205080)
        d={33:64,34:58,35:51,36:45,37:38}.get(j,face_rate(j))
        if oldradius:require(d<=previous)
        previous=d
        pairs+=pair_boxes(price2,max(C,mn),ax,sm,1000*d)
        if mn<C:
            pairs+=central_boxes(price2,mn,ax,sm,1000*d,True)
        # Summation by parts for nested lower bounds on void volumes.
        require(net(Q(d,1000))>0)
        cap+=L*net(Q(d,1000))*(radius**3-oldradius**3)*Q('.0299')/eps
        oldradius=radius
    cases.append(cap)
    print("Integrated checks, shifted and clear boxes",corners,pairs)
    print("Revised paired rows, lower trillionths",*[int(x*10**12) for x in cases])
    return min(cases)


def layered_gain(price,more,price2,rho,L,K,eps,t,scale):
    require(reserved_gain(price,more,price2,rho,L,K,eps,t,scale)==Q(3685600,10**12))
    def net(v):
        return v/Q('1.303')-Q('.00145')
    inset=Q('.075')
    top=Q('.000012')
    # The altitude of the inset is sqrt(3)/2 - 3*inset.
    require(Q('.866')**2<Q(3,4)<Q('.8661')**2)
    require(Q('.866')-3*inset>Q('.64'))
    require(Q('.8661')-3*inset<Q('.642'))
    slope=Q('.000018')
    require(slope*Q('.642')<top<Q('.000020')*Q('.64'))
    require(top<rho/1000 and 3*K/L<Q('.00145'))
    # Fifteen disjoint height layers on shrinking central triangles.
    layers=Q(0)
    prev=inset
    for i in range(105,246,10):
        depth=Q(i,1000)
        y=int(1000*depth*Q('.9428')/rho)
        require(y>1000 and depth>rho and 1>Q('3.466')*depth)
        v=flat_credit(price2,y,0,1,[(3030,80)])
        require(net(v)>0)
        area=Q('.433')*(1-Q('3.466')*depth)**2
        layers+=L*net(v)*area*slope*(depth-prev)/(Q(88,21)*eps)
        prev=depth
    # Lower bounds for 1000*v, one entry per .001 interval,
    # omitting (.041,.042] in each row.
    table={
        13:[1704,1795,1875,1944,2006,2060,2109,2153,2192,2226,2255,2273,2285,2230,2159,2091,1972,1865,1756,1657,1559,1465,1376,1290,1204,1123,1049,978,848,790,736,688,644,603,565,530,497,392,267,167],
        14:[1704,1789,1864,1930,1989,2041,2089,2131,2170,2205,2232,2250,2207,2138,2070,1952,1844,1736,1637,1541,1447,1359,1272,1187,1107,1033,963,832,776,724,676,633,593,555,521,476,330,220,129],
        15:[1704,1784,1855,1918,1974,2024,2070,2112,2150,2184,2211,2184,2118,2050,1933,1824,1717,1616,1521,1429,1342,1255,1170,1091,1017,948,823,762,712,665,622,583,546,512,403,278,177,94],
        16:[1704,1779,1846,1906,1960,2009,2054,2094,2131,2165,2166,2102,2043,1938,1827,1717,1615,1517,1423,1335,1247,1163,1085,1011,942,817,760,708,662,620,581,544,492,344,234,142,63],
        17:[1704,1775,1839,1896,1948,1995,2038,2078,2114,2145,2082,2024,1927,1807,1699,1597,1499,1405,1318,1230,1147,1069,996,928,803,748,697,651,610,571,535,418,293,192,107],
        18:[1704,1771,1832,1887,1937,1983,2024,2063,2098,2062,2005,1908,1788,1680,1579,1480,1388,1301,1213,1130,1053,981,913,790,735,687,641,600,561,505,359,247,154,73],
        19:[1704,1768,1826,1879,1927,1971,2012,2049,2043,1983,1890,1769,1662,1561,1462,1371,1283,1196,1114,1037,966,899,776,723,675,632,590,552,434,308,206,118],
        20:[1704,1765,1820,1871,1918,1960,2000,2024,1960,1870,1748,1643,1542,1444,1353,1266,1179,1098,1022,951,884,763,711,664,621,581,522,375,262,167,85],
        21:[1704,1762,1815,1864,1909,1950,1989,1936,1850,1738,1623,1523,1426,1336,1248,1162,1082,1006,936,870,751,700,654,611,571,452,324,220,132,53],
        22:[1704,1760,1811,1858,1901,1941,1914,1830,1719,1605,1505,1408,1318,1231,1145,1065,991,921,856,738,688,642,600,542,394,279,182,98],
        23:[1704,1757,1806,1852,1894,1892,1809,1700,1587,1486,1390,1301,1213,1128,1049,975,906,842,726,676,632,590,475,343,237,146,66],
        24:[1704,1755,1802,1846,1871,1790,1681,1569,1467,1372,1284,1195,1112,1033,960,891,827,714,665,621,562,417,298,198,112],
        25:[1704,1753,1799,1841,1770,1663,1555,1448,1355,1266,1178,1095,1017,944,877,813,702,654,610,497,366,256,162,80],
        26:[1704,1751,1795,1750,1644,1535,1430,1337,1248,1161,1078,1001,929,862,799,690,643,581,440,319,217,128],
        27:[1704,1750,1731,1624,1515,1411,1318,1230,1144,1062,985,914,848,785,678,631,518,389,277,180,96],
        28:[1704,1680,1584,1480,1366,1283,1195,1113,1032,957,887,821,760,655,590,455,337,232,140,59],
        29:[1659,1564,1459,1361,1259,1177,1094,1016,941,872,807,746,643,534,405,294,194,107],
        30:[1544,1438,1344,1242,1160,1076,999,925,856,792,733,612,477,359,254,159,76],
        31:[1420,1324,1226,1141,1060,983,909,841,777,719,557,428,316,216,125],
        32:[1306,1209,1123,1041,966,894,826,763,706,502,381,276,179,93],
        33:[1197,1105,1024,949,878,811,748,690,452,338,236,145,62],
        34:[1087,1009,933,862,796,734,661,406,297,200,112],
        35:[990,915,847,781,717,609,362,259,166,81],
    }
    require(sorted(table)==list(range(13,36)))
    require(C%1000==0 and 50000000%1000==0)
    require(top/Q('.013')<Q('.002') and 371*top<Q('.6')*Q('.013'))
    require(Q('.9428')**2<Q(8,9))
    cases=[layers]
    cap=Q(0)
    oldradius=Q(0)
    corners=pairs=0
    for j in sorted(table):
        saved=Q(0)
        left=j
        for gain in table[j]:
            if left==41:left=42
            h=left+1
            require((j<=left<h<=41 or 42<=left<h<=54) and gain>51)
            corners+=curved_boxes(price,more,left,h,j,gain)
            residual=Q(gain,1000) if h<=38 else Q('.95')*Q(gain-51,1000)
            saved+=Q(3,2)*scale**3*residual*(Q(h,1000)**4-Q(left,1000)**4)
            left=h
        cases.append(cap+saved)
        # First compute the lower credit throughout this ball.
        radius=Q(3*j,5000)
        mn=int(1000*(inset-radius)/rho)*C//1000
        sm=int(1000*(2*inset-radius)/rho)*C//1000
        ax=(1+int(1000*(top+radius)/rho))*C//1000
        require(mn>838*C//1000 and ax<371*C//1000 and 2*sm-mn<4*173205080)
        d=102-j-int(j==35)
        pairs+=pair_boxes(price2,max(C,mn),ax,sm,1000*d)
        if mn<C:
            pairs+=central_boxes(price2,mn,ax,sm,1000*d)
        # Summation by parts for nested lower bounds on void volumes.
        require(net(Q(d,1000))>0)
        cap+=L*net(Q(d,1000))*(radius**3-oldradius**3)*Q('.0299')/eps
        oldradius=radius
    cases.append(cap)
    print("Layered checks, shifted and clear boxes",corners,pairs)
    print("Layers, first obstruction and all clear, lower trillionths",*[int(x*10**12) for x in cases])
    require(min(cases)>Q(5865000,10**12))
    return Q(4,5)*Q(5865000,10**12)


def reserved_gain(price,more,price2,rho,L,K,eps,t,scale):
    require(tracked_gain(price,more,price2,rho,L,K,eps,t,scale)==Q(2563040,10**12))
    # Preserve the two alternatives for IA using .05 of a large remainder.
    require(Q('.001')>=max(Q('1.001'),Q('1.0008'))-1)
    require(20*Q('.05')==1 and Q('1.001')*20>1)
    require(1/Q('1.0008')>Q('.95') and 20/(20*Q('1.001')+1)>Q('.95'))
    require(41*50000<2055780<2065500<42*50000 and 54*50000<4050000)
    require(3*Q('2.6')*Q('.054')<Q('.816'))
    inset=Q('.075')
    height=Q('.00000164')
    slope=Q('.00001936')
    top=height+slope
    require(height<slope*Q('.085') and top==Q('.000021') and slope<Q('.000020'))
    D=Q(359,1174)
    require(D<Q('.306') and D/3>Q('.101') and C%1000==0)
    require(top/Q('.013')<Q('.002') and 371*top<Q('.6')*Q('.013'))
    require((1+D)*Q('.054')<inset and Q('.9428')*inset>Q('.054'))
    require(4*Q('.0222')<Q('.816') and 3*K/L<Q('.00145'))
    require(50000000%1000==0)
    def net(v):
        return v/Q('1.303')-Q('.00145')
    require(flat_credit(price2,942,0,371,[(3030,80)])>Q('.0495'))
    require((inset+Q('.085'))*Q('.9428')>Q('2.510')*rho and height<rho/1000)
    require(flat_credit(price2,2510,0,1,[(3030,80)])>Q('.49'))
    area=Q('.433')*(1-2*Q('1.733')*(inset+Q('.085')))**2
    require(1-2*Q('1.733')*(inset+Q('.085'))>0)
    prism=L*net(Q('.49'))*height*area/(Q(88,21)*eps)
    # The largest clear ball covers all smaller parameter ranges.
    radius=Q('.0222')
    require(inset-radius>Q('.879')*rho and top+radius<Q('.371')*rho)
    require(2*inset-radius>Q('2.129')*rho)
    require(2*Q('2.129')-Q('.879')<4*Q('1.732'))
    central_boxes(price2,879*C//1000,371*C//1000,2129*C//1000,49500)
    table={
        13:[1698,1875,1992,2109,2187,2255,2206,2070,1875,1669,1464,1289,1210],
        16:[1698,1845,1953,2050,2089,2070,1933,1718,1503,1328,1151],
        18:[1698,1825,1933,1982,1992,1904,1679,1474,1289,1122],
        20:[1698,1815,1865,1875,1865,1640,1435,1250,1093],
        22:[1679,1757,1786,1786,1601,1396,1220,1054],
        23:[1659,1718,1737,1679,1464,1289,1112,1054],
        24:[1640,1679,1698,1562,1367,1190,1015],
        25:[1601,1640,1640,1425,1250,1073,1015],
        26:[1581,1601,1523,1328,1151,995],
        27:[1542,1562,1406,1210,1054,976],
        28:[1503,1484,1289,1112,956],
        29:[1464,1367,1171,1015,956],
        30:[1435,1250,1083,927],
        31:[1328,1151,976,917],
        32:[1220,1044,898],
        33:[1112,956,898],
        34:[1015,859],
        35:[917,859],
        36:[839],
        37:[839],
    }
    tails={
        13:[1015,976,781,664,585,507,312,117],
        16:[976,937,742,625,546,390,156],
        18:[976,898,703,625,546,273,117],
        20:[937,859,703,585,429,195],
        22:[993,918,843,731,675,637,600,506,356,243,150,75],
        23:[975,900,843,712,675,618,581,431,318,206,112],
        24:[956,881,825,712,656,618,525,393,262,168,93],
        25:[937,881,806,693,656,600,468,337,225,131,56],
        26:[918,862,787,693,637,543,412,300,187,112],
        27:[918,843,787,675,637,487,356,243,150,75],
        28:[900,825,768,656,562,431,318,206,131],
        29:[881,825,750,656,506,393,281,187,93],
        30:[862,806,750,600,450,337,243,150,56],
        31:[862,787,731,543,412,300,206,112],
        32:[843,768,712,487,375,262,168,75],
        33:[825,768,712,431,318,225,131,56],
        34:[806,750,656,393,281,187,112],
        35:[703,585,195],
        36:[625,546,156],
        37:[585,468,156],
    }
    require(table.keys()==tails.keys())
    cases=[prism]
    cap=Q(0)
    count=0
    for j in sorted(table):
        require(13<=j<=37)
        left=j
        saved=Q(0)
        for gain in table[j]:
            h=min(left+2,38)
            require(j<=left<h<=38 and gain>0)
            count+=tracked_boxes(price,more,left,h,j,gain)
            saved+=Q(3,2)*scale**3*Q(gain,1000)*(Q(h,1000)**4-Q(left,1000)**4)
            left=h
        require(left==38)
        width=1 if 22<=j<=34 else 2
        for gain in tails[j]:
            if left==41:
                left=42
            h=41 if left==40 else left+width
            require((38<=left<h<=41 or 42<=left<h<=54) and gain>51)
            count+=tracked_boxes(price,more,left,h,j,gain)
            residual=Q('.95')*Q(gain-51,1000)
            saved+=Q(3,2)*scale**3*residual*(Q(h,1000)**4-Q(left,1000)**4)
            left=h
        cases.append(cap+saved)
        cap=L*net(Q('.0495'))*Q(3*j,5000)**3*Q('.0299')/eps
    cases.append(cap)
    print("Reserved corner boxes",count)
    print("Wider range, lower trillionths",*[int(x*10**12) for x in cases])
    require(min(cases)>Q(4607000,10**12))
    return Q(4,5)*Q(4607000,10**12)


def fan_check():
    # Inradius of a face lies between .288675 and .288676.
    u=Q('.066')
    er=Q('.00000001')
    require(12*Q('.288675')**2<1<12*Q('.288676')**2)
    require(2*(u+er)+Q('.0001')<Q('.133'))
    require(Q('.133')+Q('.002')<Q('.288675'))
    require(3*Q('.866')**2<Q('2.25') and Q('1.732')**2<3)
    b=Q('.183')
    g=Q('1.732')*(1-b*b/6)-b/2
    require((Q('.288675')-u)*(1+g*b)>Q('.288676')+er)
    require(Q('.25')+b/8<Q('.274'))
    require((Q('.288675')-u)*g>Q('.274')*Q('.0763')+Q('.866')*Q('.39'))
    require(Q('.866')*Q('.0763')>u+er and Q('.866')-Q('.274')*b>0)
    # .04537 separation and .13 relative angle of ideal initial and final bodies.
    require(2*Q(1,8)*(1-Q(241,243))<Q('.04537')**2)
    require(1-Q('.13')**2/2+Q('.13')**4/24<Q(241,243))
    p=[Q(1),-Q(1,3)]
    for i in range(3):
        p.append(2*p[-1]/3-p[-2])
    bounds=[Q(x,1000) for x in (0,385,642,428,29)]
    for x,bound in zip(p,bounds):
        require((1-x)**2<=12*bound**2)
        require(Q(1,8)+Q(1,12)-x/6<Q('.642')**2)
    # h(n) compared to support at the nearest outward normal.
    require(24*Q('.204')**2<1<24*Q('.205')**2)
    u=Q('.75')
    require(-Q('.205')*u**2/2+Q('.288675')*(u-u**3/6)>Q('.12'))
    require(-Q('.205')*2/3+Q('.288675')*Q('.9428')>Q('.12'))
    require(Q('.16')*u==Q('.12'))
    u=Q('1.23')
    require(1-u*u/2+u**4/24-u**6/720>Q(1,3))
    for a,y in [(Q(0),Q('.12')),(Q('.16'),Q('.16')*Q('1.099'))]:
        dist=Q('.04537')+5*(Q('.642')*Q('.00001')+Q('.00003')+Q('.0763'))
        dist+=sum(max(0,x+a-Q('.39'))*b for x in bounds)
        require(dist<Q('.408')+y)
    # Same body after five steps. cos(2*pi/5)=(sqrt(5)-1)/4.
    c=Q('.30902')
    require((4*c+1)**2>5)
    for n,x in [(3,-Q(1,2)),(5,c)]:
        require(Q('.408')**2*(Q(1,3)-Q('.00001')-x)>
                (1-x)*Q('.07634')**2)
    print("Central triangle and five-step fan constants checked")


def asymmetric_fan():
    # One link may only cover the inset in one direction.
    a,u,e,g0=Q('.288675'),Q('.066'),Q('.00000001'),Q('.183')
    A,B=Q('.0763'),Q('.132001')
    t=Q('.41')
    # T <= u+e - (a-u)*g*(1.732*(1-g^2/6)-g/2).
    require(2*(u+e)<B)
    require(2*(a-u)*(Q('1.732')*(1-g0**2/6)-g0/2)>t)
    # (A-t*g)*(.866-.274*g) - T has positive constant,
    # positive quadratic and positive combined linear + cubic terms.
    require(A>t*g0 and A*Q('.866')>u+e)
    require(t*Q('.274')>(a-u)/2)
    require((a-u)*Q('1.732')*(1-g0**2/6)>A*Q('.274')+t*Q('.866'))
    # Lower support increment up to .70, capped above that angle.
    r=Q('.205')
    b=Q('.70')
    cap=Q('.135')
    def poly(x):
        return a*(x-x**3/6)-r*x*x/2
    require(a*(1-b*b/2)-r*b>0 and poly(b)>cap)
    require(Q('.9428')**2<Q(8,9) and a*Q('.9428')-r*Q(2,3)>cap)
    require(Q('1.23')-Q('.13')-5*Q('.00001')>Q('1.099')>5*g0)
    arms=[Q(z,1000) for z in (0,385,642,428,29)]
    base=Q('.04537')+5*(Q('.642')*Q('.00001')+Q('.00003'))+4*A+B
    gaps=[]
    for mask in range(32):
        spins=[g0*((mask>>j)&1) for j in range(5)]
        x=min(b,Q('1.099')-sum(spins))
        distance=base+sum((v-t)*g for v,g in zip(arms,spins))
        gaps.append(Q('.408')+min(cap,poly(x))-distance)
    require(min(gaps)>Q('.0038'))
    print("One-way fan, 32 vertex tests, minimum center margin in millionths",int(10**6*min(gaps)))
    # Same-body case. A return requires almost all of the slide budget.
    for m,c,s in [(3,-Q(1,2),Q(2)),(5,Q('.30902'),Q('.93'))]:
        require(m*m*(Q(1,3)-Q('.00001')-c)>(1-c)*s*s)
    require(3*(B+Q('.00004'))<Q('.408')*2)
    require(4*A+B+5*Q('.00004')-t*Q('.15')<Q('.408')*Q('.93'))
    # Composition close to identity cannot permute distinct vertices.
    err=5*Q('.00001')
    require(Q('.15')+err+Q('.13')<1)
    # Projected change in the normal plane to the ideal edge.
    require((Q('.15')**2/2+err)**2<2*(1-Q(241,243)))
    require(Q(12,5*3)==Q(4,5))
    print("One-way fan, return and failure-count tests passed")


def paired_edge_boxes(price,amax,boost,ep):
    # Unit rho, first majorant with full chord, second with short weights.
    n,d=MAJOR_54,MINOR_54
    u,v=n*n,d*d
    m,l=580,1761
    g,h=m*m,l*l
    cap=C//4
    minz=76*C//100
    stack=[([-amax,-amax,minz],[0,amax,380*C//100])]
    count=0
    while stack:
        (x,y,z),(X,Y,Z)=stack.pop()
        y=max(x,y)
        X=min(X,Y)
        if x>X or y>Y:continue
        r2=(8*X*X+max(0,x+3*y,-X-3*Y)**2)//8
        if r2>=amax**2:continue
        a=u*Z*Z-(v-u)*r2
        if a<0:continue
        b=1+isqrt(C*C-r2)
        ba=1+isqrt(amax**2-r2)
        rr=d*(1+isqrt(a))
        s,t=(v*z-rr)//(v-u),divup(v*Z+rr,v-u)
        def span(k):
            left=max(z-k,s)
            right=min(Z+k,t)
            w=4*max(0,right-max(left,MAIN_START_54))
            old=43500**2*Z*Z-((587*190)**2-43500**2)*r2
            if old>=0:
                rt=(587*190)*(1+isqrt(old))
                left=max(left,((587*190)**2*z-rt)//((587*190)**2-43500**2))
                right=min(right,divup((587*190)**2*Z+rt,(587*190)**2-43500**2))
                w+=4*max(0,min(right,MAIN_START_54)-max(left,210*C//100))
            old=435**2*Z*Z-(1174**2-435**2)*r2
            if old>=0:
                rt=1174*(1+isqrt(old))
                left=max(left,(1174**2*z-rt)//(1174**2-435**2))
                right=min(right,divup(1174**2*Z+rt,1174**2-435**2))
            else:left=right=0
            w+=divup(210*max(0,min(right,159*C//100)-max(left,122*C//100)),250)
            return min(w,8*k)
        ww=span(ba)
        if not ww: continue
        # The total short measure determines a minimum displacement.
        # First test the permissible lengths without the displacement.
        raw=span(b)*10000
        w=raw+boost*ww
        w=min(w,8*b*10000-520*C)
        count+=1
        w2=0
        a1=g*Z*Z-(h-g)*r2
        if r2<cap**2 and a1>=0:
            R=l*(1+isqrt(a1))
            b1=1+isqrt(cap*cap-r2)
            i=max(z-b1,(h*z-R)//(h-g),0)
            j=min(Z+b1,divup(h*Z+R,h-g))
            if i<j:
                low=mx=0
                for cut,rate in ep:
                    hi=cut*C//100
                    if hi>i:mx=max(mx,rate)
                    w2+=rate*max(0,min(hi,j)-max(low,i))
                    low=hi
                w2=min(w2,2*b1*mx)
        q=81649658*z//C-divup(X+Y,2)
        Q1=divup(81649659*Z,C)-(x+y)//2
        V=volume_cost(-X,Y,Q1,80*C//100)
        req=3030*V+divup(1911*W*w,8*C*10000)+divup(W*w2,2*cap)
        if z*z+r2<=(143*C//100)**2:req+=50*W
        if occupied(price,-x,y,q)>=req:continue
        if z>210*C//100:
            # No short contribution from the band. A short main point
            # failed a vertex test since the trim is constant.
            A=1174**2-870**2-359**2
            B=359*815*amax
            disc=B**2+A*(815**2*amax**2-870**2*r2)
            high=0
            for j in range(8):
                xx=j*ww//64
                f=divup(B+1+isqrt(max(0,disc-A*870**2*xx*xx)),A)
                hh=1+isqrt(max(amax*amax,f*f)-r2)
                high=max(high,min(4*(b+hh)*10000,raw)+boost*divup((j+1)*ww,8))
                if high>=w:break
            if high<w and occupied(price,-x,y,q)>=req-divup(1911*W*w,8*C*10000)+divup(1911*W*high,8*C*10000):continue
        if max(X-x,Y-y,Z-z)<3 or count>1250000:
            raise ArithmeticError((x,y,z,X,Y,Z,count))
        stack.extend(halve([x,y,z],[X,Y,Z]))
    print("Full and short chord tests",count,flush=True)


def band_test(price,ep,amax,rows):
    # Unit rho, first majorant with full chord, second with short weights.
    end=rows[-1][0]*C//100
    n,d=MAJOR_54,MINOR_54
    u,v=n*n,d*d
    m,l=580,1761
    g,h=m*m,l*l
    cap=C//4
    minz=76*C//100
    stack=[([-amax,-amax,minz],[0,amax,end+amax])]
    count=0
    while stack:
        (x,y,z),(X,Y,Z)=stack.pop()
        y=max(x,y)
        X=min(X,Y)
        if x>X or y>Y:continue
        r2=(8*X*X+max(0,x+3*y,-X-3*Y)**2)//8
        if r2>=amax**2:continue
        a=u*Z*Z-(v-u)*r2
        if a<0:continue
        b=1+isqrt(C*C-r2)
        ba=1+isqrt(amax**2-r2)
        rr=d*(1+isqrt(a))
        s,t=(v*z-rr)//(v-u),divup(v*Z+rr,v-u)
        def span(k):
            left=max(z-k,s)
            right=min(Z+k,t)
            w=4*max(0,right-max(left,MAIN_START_54))
            old=43500**2*Z*Z-((587*190)**2-43500**2)*r2
            if old>=0:
                rt=(587*190)*(1+isqrt(old))
                left=max(left,((587*190)**2*z-rt)//((587*190)**2-43500**2))
                right=min(right,divup((587*190)**2*Z+rt,(587*190)**2-43500**2))
                w+=4*max(0,min(right,MAIN_START_54)-max(left,210*C//100))
            old=435**2*Z*Z-(1174**2-435**2)*r2
            if old>=0:
                rt=1174*(1+isqrt(old))
                left=max(left,(1174**2*z-rt)//(1174**2-435**2))
                right=min(right,divup(1174**2*Z+rt,1174**2-435**2))
            else:left=right=0
            w+=divup(210*max(0,min(right,159*C//100)-max(left,122*C//100)),250)
            return min(w,8*k)
        added=min(Z+ba,end)-max(z-ba,122*C//100)
        if added<=0: continue
        left=122*C//100
        w=span(b)*10000+143*span(1+isqrt((51*C//100)**2-r2))
        for stop,boost in rows:
            right=stop*C//100
            w+=4*boost*max(0,min(Z+ba,right)-max(z-ba,left))
            left=right
        count+=1
        w2=0
        a1=g*Z*Z-(h-g)*r2
        if r2<cap**2 and a1>=0:
            R=l*(1+isqrt(a1))
            b1=1+isqrt(cap*cap-r2)
            i=max(z-b1,(h*z-R)//(h-g),0)
            j=min(Z+b1,divup(h*Z+R,h-g))
            if i<j:
                low=mx=0
                for cut,rate in ep:
                    hi=cut*C//100
                    if hi>i:mx=max(mx,rate)
                    w2+=rate*max(0,min(hi,j)-max(low,i))
                    low=hi
                w2=min(w2,2*b1*mx)
        q=81649658*z//C-divup(X+Y,2)
        Q1=divup(81649659*Z,C)-(x+y)//2
        V=volume_cost(-X,Y,Q1,80*C//100)
        req=3030*V+divup(1911*W*w,8*C*10000)+divup(W*w2,2*cap)
        if z*z+r2<=(143*C//100)**2:req+=50*W
        if occupied(price,-x,y,q)>=req:continue
        if max(X-x,Y-y,Z-z)<3 or count>1250000:
            raise ArithmeticError((x,y,z,X,Y,Z,count))
        stack.extend(halve([x,y,z],[X,Y,Z]))
    print("Extra band boxes",count,flush=True)


def gap_test(price,ep,rows):
    # All gap radii contribute to the same pointwise cost.
    amax=28*C//100
    bands={}
    for left,right,r,k in rows:
        bands.setdefault(r*C//100,[]).append((left*C//100,right*C//100,k))
    bands=sorted(bands.items(),reverse=True)
    n,d=MAJOR_54,MINOR_54
    u,v=n*n,d*d
    m,l=580,1761
    g,h=m*m,l*l
    cap=C//4
    minz=178*C//100
    stack=[([-amax,-amax,minz],[0,amax,238*C//100])]
    count=0
    while stack:
        (x,y,z),(X,Y,Z)=stack.pop()
        y=max(x,y)
        X=min(X,Y)
        if x>X or y>Y:continue
        r2=(8*X*X+max(0,x+3*y,-X-3*Y)**2)//8
        if r2>=amax**2:continue
        a=u*Z*Z-(v-u)*r2
        if a<0:continue
        b=1+isqrt(C*C-r2)
        rr=d*(1+isqrt(a))
        s,t=(v*z-rr)//(v-u),divup(v*Z+rr,v-u)
        def span(k):
            left=max(z-k,s)
            right=min(Z+k,t)
            w=4*max(0,right-max(left,MAIN_START_54))
            old=43500**2*Z*Z-((587*190)**2-43500**2)*r2
            if old>=0:
                rt=(587*190)*(1+isqrt(old))
                left=max(left,((587*190)**2*z-rt)//((587*190)**2-43500**2))
                right=min(right,divup((587*190)**2*Z+rt,(587*190)**2-43500**2))
                w+=4*max(0,min(right,MAIN_START_54)-max(left,210*C//100))
            old=435**2*Z*Z-(1174**2-435**2)*r2
            if old>=0:
                rt=1174*(1+isqrt(old))
                left=max(left,(1174**2*z-rt)//(1174**2-435**2))
                right=min(right,divup(1174**2*Z+rt,1174**2-435**2))
            else:left=right=0
            w+=max(0,min(right,159*C//100)-max(left,122*C//100))
            return min(w,8*k)
        extra=0
        for radius,intervals in bands:
            if radius*radius<=r2:break
            width=1+isqrt(radius*radius-r2)
            lo=z-width
            hi=Z+width
            for left,right,rate in intervals:
                if lo<right and hi>left:
                    extra+=rate*(min(hi,right)-max(lo,left))
        if not extra:continue
        w=span(b)*10000+143*span(1+isqrt((51*C//100)**2-r2))+4*extra
        count+=1
        w2=0
        a1=g*Z*Z-(h-g)*r2
        if r2<cap**2 and a1>=0:
            R=l*(1+isqrt(a1))
            b1=1+isqrt(cap*cap-r2)
            i=max(z-b1,(h*z-R)//(h-g),0)
            j=min(Z+b1,divup(h*Z+R,h-g))
            if i<j:
                low=mx=0
                for cut,rate in ep:
                    hi=cut*C//100
                    if hi>i:mx=max(mx,rate)
                    w2+=rate*max(0,min(hi,j)-max(low,i))
                    low=hi
                w2=min(w2,2*b1*mx)
        q=81649658*z//C-divup(X+Y,2)
        Q1=divup(81649659*Z,C)-(x+y)//2
        V=volume_cost(-X,Y,Q1,80*C//100)
        req=3030*V+divup(1911*W*w,8*C*10000)+divup(W*w2,2*cap)
        if z*z+r2<=(143*C//100)**2:req+=50*W
        if occupied(price,-x,y,q)>=req:continue
        if max(X-x,Y-y,Z-z)<3 or count>950000:
            raise ArithmeticError((x,y,z,X,Y,Z,count))
        stack.extend(halve([x,y,z],[X,Y,Z]))
    print("Gap boxes",count,flush=True)


def opposed_chords(price,scale,t,rmax,rho,eps,L,lam2,penalty,cost,A0,A1,last,den,trim,a,b):
    # Nominal weights for the first family. Keep the old second family.
    lo=Q('.5076')
    hi=Q('.51')
    alpha=hi**3/lo**3
    require(1<alpha< Q('1.0143'))
    require(last==4050000 and den==50000000 and Q(last,den)==rmax)
    k1,k2=int(lo*last),int(hi*last)
    require(lo*last==k1 and hi*last==k2)
    require(Q('.038')*den<k1 and hi*rmax*2<trim)
    # A short measurement implies a missing part of the full chord.
    q=t*scale
    D=Q(359,1174)
    f=Q('.970')
    require(q==Q(435,587) and rho==q*rmax and f**2>2*hi**2)
    require(q*q+(D+(1-D)*hi/f)**2<1)
    require(1-f-2*hi*Q('.0143')>Q('.013'))
    require(1-hi**2>Q('.86')**2 and Q('1.59')+hi<=Q('2.1'))
    require(Q('.86')>Q('.013')+Q('1.0143')*Q('.37')/4)
    # Endpoint and sphere restrictions in the short chord test.
    require(Q('.578')**2>Q(1,3))
    require((Q('.866')-q/2)*Q('1.22')>hi)
    require((1-q/2)*Q('1.22')>Q('.76'))
    require(Q('.816')*Q('.76')>Q('.578')*hi)
    require((D+Q('.75'))*rmax<Q('1.43')*rho)
    require(Q('.816')*Q('3.8')-Q('.578')*hi>Q('2.68'))
    require(Q('3.8')*rho<Q('.5') and Q('2.8')*q/2>1)
    require(hi< b/(2*rmax) and hi<Q('.821'))
    # The sharper vertex accounting in packing covers the new rates.
    # The 3D endpoint tests are local to the part where the weight changes.
    paired_edge_boxes(price,51*C//100,143,[(250,137),(349,19),(1000,19)])
    # The survival envelope drops at least 8*A1/den per level in this
    # initial range, by monotonicity of the trim and of the mixed price.
    require(0<A1<A0)
    n=k1*(k1+1)//2
    m=(k2-1)*k2//2
    area=(alpha-1)*n*n+(k2-k1-1)*k2**3-(m*m-n*n)
    gain=area*(scale/den)**3*8*A1/den
    require(gain>Q(153800,10**12))
    print("Short radius increments, lower trillionths",int(10**12*gain))
    # Above the lower band endpoint the surviving-length envelope drops
    # an extra 6/den per level. Stop before the plateau in T.
    ia=int(a*den/2)
    require(k2*2<=b*den and k2<=trim*den/Q('2.25'))
    require(ia==1830779 and ia<k1<k2)
    first=ia*(ia+1)//2
    band=(alpha-1)*(n*n-first*first)*(scale/den)**3*6/den
    require(band>Q(8500,10**12))
    print("Band slope gain, lower trillionths",int(band*10**12))
    gain+=Q(21,25)*band
    return gain



MM=185
MAJOR_54,MINOR_54=43500,587*MM
SS=MAIN_START_54=228*C//100
# Five separate capacity-one tests, in thousandths. A body may pass several.
WIDE=[(110,215,60,6231,7821),(115,235,106,6514,7587),
      (120,262,55,6797,7334),(125,295,70,7081,7061),(130,337,63,7364,6765)]
CHARGES=[(x*C//1000,y*C//1000,k) for x,y,k,_,_ in WIDE]

def wide_discount(a,b):
    return sum(k for A,B,k in CHARGES if a<=A and b>=B)

def broad_checks():
    d=Q(359,3522)
    for x,y,k,u,v in WIDE:
        require(k>0 and 0<x<y<=337)
        require(0<u<10000 and v>0 and u*u+v*v<10**8)
        require(Q(x,1000)**2<3*d*d*Q(u,10000)**2)
        require(3*d*d<Q(y,1000)**2)
        require((2*Q('1.414')*v-u)*y>30000*x)
    require(Q('1.414')**2<2 and Q('.816')*Q('1.9')-1>Q('.337'))

def new_price():
    return [(r*C//100,divup(k*100170,100000)) for r,k in [
        (13,696),(48,4324),(55,174),(81,1066),(95,3157),(118,2282),
        (132,1249),(146,4479),(162,2726),(177,6044),(191,6167),
        (201,6833),(212,147),(222,24998),(232,14035),(240,1)]]

def multi(price,pay,small,broad,mt):
    H=price[-1][0]; h=75*C//100
    Min=81649658*mt//C-C
    Max=isqrt(4*C*C-mt*mt)//2+1
    stack=[([359*C//3522,Min,Min],[Max,H,H])]
    count=0
    while stack:
        lo,hi=stack.pop()
        a,b,c=lo
        d,e,f=hi
        c=max(b,c)
        if c>f:continue
        count+=1
        # For the two outer ends, separation <=2*sqrt(1-a*a).
        length=2*(1+isqrt(C*C-a*a))-mt
        # Project onto the angle bisector using the upper margins.
        axis=divup((3*e+3*f-2*a)*C,3*94280904)
        def allowed(g):
            return 4*max(0,86602540*g//C-axis)**2+g*g+4*a*a<=4*C*C
        if not allowed(mt):continue
        l,r=mt,mt+length
        for _ in range(18):
            mid=(l+r)//2
            if allowed(mid):l=mid
            else:r=mid
        length=r-mt
        need=pay*volume_cost(a,e,f,h,True)+small*volume_cost(a,e,f,C//4,True)+divup(10000*W*length,C)
        need-=(wide_discount(d,b)+(coverage(d,b) if mt==185*C//100 else 0))*W
        if occupied(price,d,b,c)>=need:continue
        require(count<60000)
        stack.extend(halve(lo,hi))
    print("Double-edge checks",count,flush=True)

def angle58(a,b):
    d=Q(359,3522)
    t=a/d
    r=a/b
    w=d/b
    require(1<t<=Q(8,5) and d<a<b and r<Q(3,5))
    # The four endpoint tests. The two mixed corners agree by symmetry.
    # Both at upper support. Compare the cosines of 2 alpha and theta.
    require(2*r*r-1 < -t*t/3+Q(3,4)*(t-1)**2)
    # Both at minimum. Compare 2 alpha and beta + theta/2.
    left=Q('.57735026')*w+1-2*r*r
    require(left>0 and 3*left**2>2*(1-w*w))
    # One of each. Compare 3 alpha-beta and theta. Round cosine upward.
    u=(1-r*r)*(1-w*w)
    m=isqrt(u.numerator*10**20//u.denominator)
    require(Q(m,10**10)**2<=u<Q(m+1,10**10)**2)
    upper=(4*r**3-3*r)*w+(4*r*r-1)*Q(m+(4*r*r>=1),10**10)
    require(upper < -t/3)


def joint_check():
    d=Q(359,3522)
    require(93*d*Q('.081')<Q('.816'))
    require(3*Q('.57735026')**2<1)
    require(Q('.816')*Q('1.85')-1>Q('.403'))
    for x,y,k in wide_rows():
        require(k>0 and y<=403)
        angle58(Q(x,1000),Q(y,1000))
    print('Support tests for wide faces',len(wide_rows()),flush=True)

def wide_rows():
    return [(106,191,63),(110,205,51),(115,221,64),(120,238,54),(125,255,106),(130,271,21),(135,288,44),(140,304,166)]

def prices59():
    return [(j*C//100,k) for j,k in [(48,5071),(55,1139),(64,1112),(81,1025),(95,3052),(118,1766),(132,1077),(146,3205),(162,6659),(177,4966),(191,8825),(201,4581),(222,38497),(240,1)]]

def probe_root(x):
    return Q(isqrt((x*10**18).__floor__()),10**9)
def probe_check(t,alpha,beta,hi):
    D=Q(359,3522)
    a,b,t,h=[Q(j,1000) for j in (alpha,beta,t,hi)]
    require(D<a<=Q('.15') and a/3<b)
    require(11*t*t<3*h*h)
    r=min(Q('.088'),Q('1.060')*(b-a/3))
    require(8*r*r<9*(b-a/3)**2 and r>0)
    # a point in the tangent disk cannot leave through another owner face
    require((D/3+D-r)**2>Q(8,9)*(a*a-D*D) and r<D)
    require(a+r<h)
    # Unknown angle delta between the cap axis and an incident normal.
    # a cos(delta)-r sin(delta)>=D implies sin(delta) is at most z.
    z=(a*(probe_root(a*a+r*r-D*D)+Q(1,10**9))-D*r)/(a*a+r*r)
    require(0<z<Q(1,2) and (D+r*z)**2>a*a*(1-z*z))
    c=probe_root(1-z*z)
    require(c*c<=1-z*z)
    require(t*(c-Q('1.633')*z)>a and Q('1.633')**2>Q(8,3))
    s=c+Q(1,10**9)
    require(t*(s/3+Q('.9428091')*z)<b and Q('.9428091')**2>Q(8,9))
    require(0<t<h<Q('.5') and c>Q('.5') and (c+Q(1,10**9))**2>1-z*z)


PROBE_ROWS=[
    (130,[(102,46),(103,52),(104,55),(105,58),(106,66),(107,77),(108,89),(110,116)],250,4),
    (150,[(102,52),(103,57),(104,61),(105,64),(106,67),(107,69),(108,71),(110,79),(112,95)],288,12),
    (200,[(102,69),(103,73),(104,77),(105,80),(106,83),(107,85),(108,87),(110,92),(112,95),(115,100),(120,108)],384,21),
]
PROBES=[(k,[(x*C//1000,y*C//1000)for x,y in table],hi*C//1000)
        for t,table,hi,k in PROBE_ROWS]

def probe_setup():
    require(C%1000==0 and Q('.816')*Q('1.85')-1>Q('.5'))
    for t,table,hi,k in PROBE_ROWS:
        require(k>0)
        for x,y in table:
            probe_check(t,x,y,hi)
    print('Three-point tests',len(PROBES),sum(len(rows) for _,rows,_ in PROBES),flush=True)

def coverage(a,b):
    if a>12*C//100 or b<46*C//1000:return 0
    return sum(k*(1+(b>=hi)) for k,table,hi in PROBES if any(a<=A and b>=B for A,B in table))

def final_extension(A4,vsmall,den,last,rho,scale):
    global CHARGES
    require(MM==185 and Q(SS,C)==Q('2.28'))
    require(Q('1.85')**2>3 and Q('.816')*Q('1.85')-1>Q('.403'))
    require(Q('1.85')>1+Q(359,1174) and Q('.081')*Q('5.55')<Q('.816'))
    require((Q('.866')-Q('.401'))*Q('1.22')>Q('.51'))
    joint_check()
    previous=CHARGES
    CHARGES=[(x*C//1000,y*C//1000,k) for x,y,k in wide_rows()]
    probe_setup()
    pay,sm=29716,1810
    p=prices59()
    mt=185*C//100
    require(0<pay<29850 and sm==1810 and mt==MM*C//100)
    require(p==sorted(p) and p[-1][0]==240*C//100 and all(k>0 and r>C*Q(359,3522) for r,k in p))
    multi(p,pay,sm,-1,mt)
    other_bodies(p,75*C//100,pay,small=sm,broad=-1,tight=True)
    affected_edges(p,75*C//100,mt,pay,10000,small=sm,broad=-1)
    A5=(numerator(p,pay)-sm*(1-vsmall)+sum(k for _,_,k in CHARGES)+3*sum(k for k,_,_ in PROBES))/10000
    # Finer upper sums for the two owner volumes in this test only.
    fine=owner(75*C//100,50000)
    fine_small=owner(C//4,50000)
    correction=pay*(owner(75*C//100)-fine)+sm*(vsmall-fine_small)
    require(correction>0)
    A5-=correction/10000
    print('Owner price improvement in trillionths',int(correction*10**8),flush=True)
    CHARGES=previous
    def moment(i):return i**4-(i*(i-1)//2)**2
    trim=Q(SS,C)*rho
    i=int(trim*den/Q('1.90'))
    j=int(trim*den/Q('1.85'))
    require(Q('.072')*den<i<j<last)
    require(190*i<=100*trim*den<190*(i+1))
    require(185*j<=100*trim*den<185*(j+1))
    raw=12*(scale/den)**3/den*(Q('1.90')*(moment(j)-moment(i))-trim*den*(j**3-i**3)+Q('.05')*(moment(last)-moment(j)))
    fee=8*(scale/den)**3/den*(A5-A4)*(moment(last)-moment(i))
    require(A4<A5 and raw>fee)
    print('Extra trim price upper billionths and split',int(A5*10**9)+1,i,j,flush=True)
    print('Extra length and charge in trillionths',int(raw*10**12),int(fee*10**12)+1,flush=True)
    return raw-fee

def longer(A3,vsmall,den,last,rho,scale,trim,add):
    require(den==50000000 and last==4050000 and trim==Q('2.1')*rho)
    require(Q(MAJOR_54,MINOR_54)==Q(435,587)/Q('1.85')==Q(43500,108595)<Q('.401'))
    require(2*MAJOR_54<MINOR_54 and Q('.816')*Q('1.90')-1>Q('.215'))
    require(Q('.86602540')**2<Q(3,4) and Q('.94280904')**2<Q(8,9))
    require(Q('1.90')**2>3 and Q('.081')*(1+Q('1.9')+Q('.2')+Q('2.40'))<Q('.816'))
    require((Q('.866')-Q('.391'))*Q('1.22')>Q('.51'))
    require(Q('1.90')>1+Q(359,1174))
    broad_checks()
    p=new_price()
    high,sm,bd=26671,1810,-1
    mt=190*C//100
    require(0<high<=29850 and sm==1810 and p[-1][0]==240*C//100)
    require(all(k>0 and r>Q(359,3522)*C for r,k in p))
    multi(p,high,sm,bd,mt)
    other_bodies(p,75*C//100,high,small=sm,broad=bd,tight=True)
    affected_edges(p,75*C//100,mt,high,10000,small=sm,broad=bd)
    a=(numerator(p,high)-sm*(1-vsmall)+sum(k for x,y,k in CHARGES))/10000
    require(Q('4.839426')<A3<a<Q('4.889880'))
    u=3150000
    require(Q(u,den)==Q('.063') and MAIN_START_54==228*C//100)
    first=int(trim*den/2)
    b=int(trim*den*10/19)
    require(u<=first<b<last and 2*first<=trim*den<2*(first+1))
    require(19*b<=10*trim*den<19*(b+1))
    require(Q(MAIN_START_54,C)*rho==Q('2.28')*rho and trim==Q('2.10')*rho)
    def moment(i):
        return i**4-(i*(i-1)//2)**2
    raw=12*(scale/den)**3/den*(2*(moment(b)-moment(first))-trim*den*(b**3-first**3)+Q(1,10)*(moment(last)-moment(b)))
    charge=8*(scale/den)**3/den*(a-A3)*(moment(last)-moment(u))
    lost=add*Q(4,25)
    require(raw>charge+lost)
    print('Five widths, upper billionths, levels and trim crossings',int(a*10**9)+1,last-u,first,b,flush=True)
    print('Extended edges, deletion, band discount in trillionths',int(raw*10**12),int(charge*10**12)+1,int(lost*10**12)+1,flush=True)
    return raw-charge-lost+final_extension(a,vsmall,den,last,rho,scale)


def second_clear(price,rho):
    # Payment on the ball about y. Verify the new cases after changing
    # the main interval. Historical comparisons alone do not imply this.
    rows=[(15268,845,255,1944,34000),(14350,860,240,1959,41500),
          (12000,899,201,1999,49500)]
    require(Q('.694')*Q('.022')==Q(15268,10**6))
    require(flat_credit(price,942,0,371,[(3030,80)])>Q('.0495'))
    count=0
    for w,m,a,s,g in rows:
        r=Q(w,10**6)
        require(Q('.066')-r>rho*m/1000 and Q('.132')-r>rho*s/1000)
        require(Q('.0000105')+r<rho*a/1000 and a<=371 and g<=49500)
        require(m>838 and 2*s-m<4*1732)
        count+=central_boxes(price,m*C//1000,a*C//1000,s*C//1000,g,True)
    require(34000*15268**3+7500*14350**3+8000*12000**3>42500*15268**3)
    require(Q(1,371)*Q(9716,10**6)>Q('.0000105'))
    print('Second point, three radii, enlarged interval',count,flush=True)

def packing():
    angles()
    scale=Q(500,587)
    improved,t=local_shell(scale)
    eps=Q('.001559')
    ratio=improved/eps
    kappa=Q('1.125')
    lift=Q('1.144876')
    require(1<kappa<=ratio and 1<lift<=ratio)
    require((lift+kappa)**2<=4*ratio*kappa)
    require(Q('.816')**2<Q(2,3))
    require(W==10**7 and C==10**8)
    require((3*B-Q(1,2))/2 < Q(".043871"))
    omega=(3*A-Q(1,2))/2
    # Regression case: the three-plane vertex is at the center.
    for h0 in (C//4,75*C//100,80*C//100):
        require(Q(volume_cost(0,0,0,h0),W)>=(3*B-Q(1,2))/2)
    # Test I about the shifted vertex.
    # At most one broad face per shifted vertex.
    d0=Q(359,3522)
    require(3*d0**2<Q('.215')**2)
    require(Q('.110')**2<3*d0**2*Q('.624')**2)
    require(Q('.781')**2+Q('.624')**2<1 and Q('1.414')**2<2)
    require((2*Q('1.414')*Q('.781')-Q('.624'))/3>Q(110,215))
    require(2*Q('.816')-1>Q('.215'))
    price=[(118*C//100,8920),(177*C//100,14525),(212*C//100,24197),(240*C//100,23480)]
    pay,small,credit,broad=20060,1186,10000,65
    H,h,mt=price[-1][0],75*C//100,2*C
    require(price==sorted(price) and all(k>0 and r>3*h//2 for r,k in price))
    other_bodies(price,h,pay,small=small,broad=broad)
    require(Q(".81649658")**2<Q(2,3))
    affected_edges(price,h,mt,pay,10008,small=small,broad=broad)
    # Test II at a void point. Use the same sign convention as test I.
    price2=[(r*C//100,k) for r,k in [(122,412),(160,1990),(188,1277),
            (215,3211),(236,1330),(251,3320),(268,1490)]]
    pay2,credit2,extra=3030,1911,50
    h2,mt2=80*C//100,210*C//100
    require(price2==sorted(price2) and all(k>0 and r>3*h2//2 for r,k in price2))
    require(sum(k for r,k in price2)==10000+pay2)
    other_bodies(price2,h2,pay2,extra)
    affected_edges(price2,h2,mt2,pay2,credit2,extra)
    ends(price2,h2,pay2,credit2,extra,122*C//100,210,159)
    # Test III for the convolution error. More than one edge can contribute.
    expanded_edges(164*C//100,11666*C//10000,160,55,price2)
    H,h,mt=Q(H,C),Q(h,C),Q(mt,C)
    lam,g=Q(pay,10000),Q(credit,10000)
    mt2,T,G=Q(mt2,C),Q(price2[-1][0],C),Q(credit2,10000)
    h2,lam2=Q(h2,C),Q(pay2,10000)
    D=Q(".359")*scale
    require(D==Q(359,1174))
    last,den=4050000,50000000
    rmax=Q(last,den)
    Rmax=scale*rmax
    rho=t*Rmax
    trim=mt2*rho
    a,b=Q('1.22')*rho,Q('1.59')*rho
    require(0<a<b<trim and Q('1.59')*rho*(1+Q(435,1174))+T*rho<Q(".816"))
    require(2*rho<Q(".7") and 2*b<1 and Q(".816")>Q(435,1174))
    require(Q(".25")*(b/(2*rmax))**3<Q(".055"))
    # Single-edge and single-end hypotheses, other-body reduction.
    for m,u,s in [(mt,H,rmax),(mt2,T,rho)]:
        require(m>=2 and u>1 and m*s<Q(1,2))
        require(2*(u+1)*s<Q(".816") and Q(".816")*m-1>D/3)
    require(0<h<H and 3*H*rmax<Q(".816") and H>3*h/2)
    outer=(1+h2)*rho
    require(3*T*rho<Q('.816') and 3*Q('1.64')*outer<Q('.816'))
    require(a>=Q('.67')*outer)
    require(trim>=Q('1.1666')*outer and outer>Rmax)
    require(D+1<mt and (H+D)*rmax<Q(".816"))
    vsmall=owner(C//4)
    print("Inner owner upper billionths",int(vsmall*10**9)+1)
    A0=(numerator(price,pay)-small*(1-vsmall)+broad)/10000
    require(A0>0)
    # Test IA applies to ordinary length with a longer trim.
    more=[(r*C//100,k) for r,k in [(13,1394),(70,5397),(177,7991),
           (212,14343),(240,38972),(260,5589)]]
    cut=Q(9,4)
    cap=Q(13,5)
    require(g==1 and mt==2 and cap==Q(more[-1][0],C))
    require(more==sorted(more) and all(k>0 and r>C*D for r,k in more[2:]))
    require(all(k>0 and r>C*D/3 for r,k in more))
    require(3*cap*rmax<Q(".816") and 2*(cap+1)*rmax<Q(".816"))
    require((cap+D)*rmax<Q(".816") and cut*rmax<Q(1,2))
    require(cut>mt and cut*C==225*C//100)
    high,inner=21600,1650
    require(0<pay<=high and 0<small<=inner)
    other_bodies(more,75*C//100,high,small=inner)
    affected_edges(more,75*C//100,225*C//100,high,10010,small=inner,whole=True)
    A1=(numerator(more,high)-inner*(1-vsmall))/10000
    require(0<A1<A0)
    print("Long trim cost, upper billionths",int(A1*10**9)+1)
    print("Upper cost in billionths",int(A0/g*10**9)+1)
    # Affine on either side of the trim crossing. For a - b*j,
    # sum (a-b*j)*(j^3-(j-1)^3) by telescoping the first moments.
    split=int(trim*den/mt)
    require(0<split<last and mt*split<=trim*den<mt*(split+1))
    require(0<scale<Q(".816")*mt and 4*Rmax<Q(".816"))
    require(6*(1-2*mt*rmax)-8*rmax*A0/g>0)
    def primitive(a,b,n):
        return a*n**3-b*(n**4-(n*(n-1)//2)**2)
    mid=8*A0/(g*den)
    end=mid+12*mt/den
    total=(scale/den)**3*(primitive(6-12*trim,mid,split)
            +primitive(6,end,last)-primitive(6,end,split))
    # A quarter of the length between a and b at each of 12 ends.
    i,j=int(a*den/2),int(b*den/2)
    require(0<i<j<split and 2*i<=a*den<2*(i+1) and 2*j<=b*den<2*(j+1))
    add=(scale/den)**3*(3*(b-a)*i**3
        +primitive(3*b,Q(6,den),j)-primitive(3*b,Q(6,den),i))
    print("Band indices and extra sum in trillionths",i,j,int(add*10**12))
    require(add>0)
    total+=add
    # The long trim covers all weight up to u. Up to v it covers
    # at least the main interval, so use 3/4 long and 1/4 ordinary.
    u,v=int(a*den/cut),int(trim*den/cut)
    require(0<u<v<split and cut*u<=a*den<cut*(u+1))
    require(cut*v<=trim*den<cut*(v+1))
    def moment(n):
        return n**4-(n*(n-1)//2)**2
    gain=(scale/den)**3*2*(A0-A1)/den*(moment(u)+3*moment(v))
    require(gain>0)
    print("Long trim indices and gain, lower trillionths",u,v,int(gain*10**12))
    total+=gain
    # The band is completely gone above j. The long trim still includes
    # all the main length through v. Use the cheaper test by itself.
    require(u<i<j<v and j==2386015 and v==2801192)
    rebate=(scale/den)**3*2*(A0-A1)/den*(moment(v)-moment(j))
    require(rebate>Q(69320,10**12))
    print("Inactive band levels and gain, lower trillionths",v-j,int(rebate*10**12))
    total+=rebate
    # Use the stronger bounds only above the last failed-face level.
    # The higher rates on the two volume terms already apply throughout.
    k0,k1,k2=1900000,2055780,2065500
    require(k0==Q('.038')*den and u<k0<k1<k2<j<v<last)
    require(Q(k1,last)==Q('.5076') and Q(k2,last)==Q('.51'))
    rate0=A0*Q(8,10008)
    rate1=A1*Q(10,10010)
    middle=(rate0+3*rate1)/4
    saving=8*(scale/den)**3/den*(
        middle*(Q(k2,k1)**3*(moment(k1)-moment(k0))+moment(j)-moment(k2))+
        rate1*(moment(v)-moment(j))+rate0*(moment(last)-moment(v)))
    require(saving>Q(613900,10**12))
    print("Vertex price saving in trillionths",int(saving*10**12))
    total+=saving
    # Count the bodies that satisfy the second alternative, as an integer.
    foot=Q(359,3522)
    require(3*foot**2<Q('.275')**2)
    require(Q('.122')**2<3*foot**2*Q('.692')**2)
    require(Q('.721')**2+Q('.692')**2<1)
    require((2*Q('1.414')*Q('.721')-Q('.692'))/3>Q(122,275))
    require(cut==Q('2.25') and cut*Q('.816')-1>Q('.75'))
    smallRad=Q(1,4)
    require(3*(smallRad-foot)**2*(2*smallRad+foot)<4*Q('.634')*smallRad**3)
    gainRate=Q('.00539')
    g1=Q('1.001')
    adjusted=A1/g1-gainRate
    increase=Q('1.052')
    require((20*A1+Q('4.625'))/(20*g1+1)<adjusted)
    require((20*A1-5+Q('.093')*Q('.634'))/(20*g1-1)<adjusted)
    require(20/(20*g1-1)<increase)
    # Only for the larger levels. For both types of void, test I
    # needs less than 93% of the old bound on the cost per level.
    ordinary=Q('.93')
    require(pay<=ordinary*high and small<=ordinary*inner)
    mix=(ordinary+3*increase)/4
    weighted=(mix*(Q(k2,k1)**3*(k1-k0)+j-k2)+increase*(v-j)+ordinary*(last-v))
    require(weighted<last-k0)
    # Thus even the uniform estimate of Sec. 5.6 suffices above k0.
    whole=8*(scale/den)**3/den*gainRate*(
        Q(3,4)*(Q(k2,k1)**3*(moment(k1)-moment(k0))+moment(j)-moment(k2))+
        moment(v)-moment(j))
    require(whole>Q(138000,10**12))
    print("Whole count gain in trillionths",int(whole*10**12))
    total+=whole
    print("Trim crossing and level count",split,last)
    print("Survival sum, lower trillionths",int(total*10**12))
    # Section 5.26 replaces the comparison of Section 5.25 on the same levels.
    require(v==2801192 and 54*50000<v and k2<j<v<last)
    require(2*Q(v+1,den)>b and mt==2 and g==1)
    after=[(r*C//100,k) for r,k in [(13,555),(15,757),(55,5970),(64,2744),
          (118,6780),(162,14447),(201,14450),(212,2001),(232,27120),(240,6849)]]
    pay3,small3,wide3=29850,1810,17
    require(after==sorted(after) and all(k>0 and r>D*C/3 for r,k in after))
    require(after[-1][0]==H*C and h==Q(3,4) and wide3>=0)
    other_bodies(after,75*C//100,pay3,small=small3,broad=wide3,tight=True)
    affected_edges(after,75*C//100,2*C,pay3,10000,small=small3,broad=wide3)
    A3=(numerator(after,pay3)-small3*(1-vsmall)+wide3)/10000
    # Distance from the true vertex in units of rmax. The small
    # ball can only reach the point on a subinterval of levels.
    a_out,b_out,c_in=D+h,D+Q('.25'),D-Q('.25')
    require(h==Q('.75') and 0<c_in<b_out<a_out)
    require(b_out*rmax==Q('.75')*rho and a_out*rmax<Q('1.44')*rho)
    require(k0==1900000 and k2==2065500 and k1==2055780)
    require(Q(k2,k1)**3<Q('1.0143') and Q('1.0143')*increase<Q('1.068'))
    require(high==21600 and inner==1650 and mix<=increase)
    bands=[(0,Q(k0,last),Q('1.0143')*high,Q('1.0143')*inner),
           (Q(k0,last),Q(v,last),Q('1.068')*high,Q('1.068')*inner),
           (Q(v,last),Q(1),pay3,small3)]
    common=eps*6*rmax*(scale/h)**3/10000
    def cap_sum(x,close):
        bill=0
        for lo,hi,large,tiny in bands:
            width=max(0,hi-max(x/a_out,lo))
            bill+=large*(width+Q(1,last))
            if close:
                span=max(0,min(hi,x/c_in)-max(lo,x/b_out))
                bill+=27*tiny*(span+Q(1,last))
        return common*bill
    cuts=sorted({z*r for z in (a_out,b_out,c_in) for r in [0,Q(k0,last),Q(v,last),1]})
    require(extra==50 and G==Q('.1911') and lam2==Q('.303'))
    for close,fund in [(False,50),(True,155)]:
        peak=max(cap_sum(x,close) for x in cuts if (x<=b_out if close else x>=b_out))
        budget=2*rho*fund/(10000*G*(1+lam2))
        require(peak<budget)
        print("Vertex cost and allowance in billionths",close,int(peak*10**9)+1,int(budget*10**9))
    require(0<A3<Q('4.839427'))
    # Boost the first-family rates. Very close vertices qualify for
    # an extra .0035, with room for a second measurement on one edge.
    hot=Q('.162')
    cuts=sorted(set(cuts+[hot]))
    require(0<hot<b_out<a_out)
    near=Q('.219')
    require(hot*rmax<near*rho and near<1)
    require(near+1<Q('1.22') and (near+T)*rho<Q('.816'))
    require((near+1)*rho<Q('.816') and near<Q('1.44'))
    require(2*near*rho<1 and near<Q('.75'))
    # Bound both charges using the same ray length excess s_h-h.
    require(h2==Q('.8') and all(Q(r,C)>h2 for r,k in price2))
    require(near==Q(219,1000) and h2>near)
    least=Q(1)
    for j in range(-219,219):
        lo,hi=Q(j,1000),Q(j+1,1000)
        Fmin=omega*sum(Q(k,10000)*(1+lo/Q(r,C))**2 for r,k in price2)
        Vmax=Q('.043871')*(1+hi/h2)**3
        margin=Fmin-lam2*Vmax
        require(margin>Q('.0137')+Q('.019')+Q('.001'))
        least=min(least,margin)
    print("Ray intervals and minimum margin in billionths",438,int(least*10**9))
    for lo,hi,close,fund in [(0,hot,True,190),(hot,b_out,True,155),
                             (b_out,a_out,False,50)]:
        peak=lift*max(cap_sum(x,close) for x in cuts if lo<=x<=hi)
        budget=2*rho*fund/(10000*G*(1+lam2))
        require(peak<budget)
        print("Lifted vertex cost and allowance in billionths",fund,
              int(peak*10**9)+1,int(budget*10**9))
    old=A0/Q('1.0008')
    require(old==A0-rate0 and A3<old)
    late_gain=8*(scale/den)**3*(old-A3)*(moment(last)-moment(v))/den
    require(late_gain>0)
    print("Last levels, price upper billionths, gain lower trillionths",
          last-v,int(A3*10**9)+1,int(late_gain*10**12))
    total+=late_gain
    total+=longer(A3,vsmall,den,last,rho,scale,trim,add)
    # An active vertex reserves extra area in test II.
    d=(h+D)*rmax
    require(2*d<1 and d+T*rho<Q(".816"))
    require(d+rho<Q(".816") and d<Q("1.44")*rho)
    bonus=Q(extra,10000)
    require(t*scale/2==Q(435,1174))
    area=sum(Q(k,10000)*omega*max(0,1-d/(Q(R,C)*rho))**2 for R,k in price2)
    require(area>bonus)
    L=2*rho/G
    penalty=eps*(scale/h)**3*2*Q(high,10000)/g*3*rmax
    allowance=L*bonus/(1+lam2)
    require(penalty<allowance)
    print("Cost and allowance, outward millionths",
          int(penalty*10**6)+1,int(allowance*10**6))
    # Additional vertex credit at the shorter distance.
    dsmall=(D+Q(1,4))*rmax
    require(dsmall==Q(3,4)*rho and mt2-1>Q(".76"))
    reserve=Q(105,10000)
    cone=sum(Q(k,10000)*omega*max(0,1-dsmall/(Q(R,C)*rho))**2 for R,k in price2)
    require(cone>bonus+reserve)
    cost=eps*(4*scale)**3*2*Q(inner,10000)/g*3*rmax
    allowed=L*reserve/(1+lam2)
    require(cost<allowed)
    print("Extra cost and allowance, outward millionths",
          int(cost*10**6)+1,int(allowed*10**6))
    require(outer==Q("1.8")*rho and Q("1.64")*outer>T*rho)
    require(Q(".8")*outer>max(d,dsmall,rho) and G==Q(".1911") and lam2==Q(".303"))
    cost_per_half=lam2*eps/(t*h2)**3*2*outer
    require(cost_per_half*(1+lam2)<Q(".00063")*L)
    require(kappa*cost_per_half*(1+lam2)<Q(".000714")*L)
    # At most three edges at one vertex. If the distance to that
    # vertex exceeds sqrt(3), one line is at least sqrt(3)/2 away.
    require(Q("1.733")**2>3 and Q(5,2)*kappa<3)
    require(3*(Q("1.733")+1-Q("1.1666")+Q(".055")*(Q("1.1666")-Q(".67")))<5)
    error=kappa*cost_per_half/Q(".160")
    require(error/L<Q(".00339"))
    print("Convolution error over L, upper millionths",int(error/L*10**6)+1)
    require(Q("1.414214")**2>2)
    # A second, smaller family of measuring balls on all six edges.
    require(last==4050000 and last%4==0 and scale==Q(500,587))
    n2=last//4
    r2=Q(n2,den)
    p2=rho/4
    require(p2==t*scale*r2 and cut==Q(9,4))
    k=Q(435,1174)
    k2=Q(580,1761)
    require(k2==t*scale/cut and 9*k2**2<1 and k< Q('.371'))
    require(Q('.060')<rho<Q('.0601') and p2<Q('.016'))
    require(Q('.866')**2<Q(3,4) and Q('.866')-Q('.371')>Q(1,4)/Q('1.22'))
    require(Q('.81649658')**2<Q(2,3)<Q('.81649659')**2)
    require(Q('.816')*Q('3.8')-Q('.25')>T and T==Q('2.68'))
    require(k*Q('2.8')>1 and Q('3.55')*k2>Q('.25'))
    require((D+h)*r2<Q('.45')*rho and (1-k)*Q('1.22')>Q('.45'))
    require(cut*r2<Q('2.01')*rho and Q('4.8')*rho<Q(1,2))
    corner_layer(price2)
    second_layer(price2)
    rate=Q(137,10000)
    base=(6*19+12*rho*(Q('2.01')*11+Q('2.50')*107))/10000
    slope=rate*(12*cut+8*A1)/den
    require(base>slope*n2)
    S2=(scale/den)**3*primitive(base,slope,n2)
    require(S2>0)
    factor=L/(2*p2*(1+lam2))
    charge=factor*rate*(penalty+cost)/4
    budget=L*Q('.001')/(1+lam2)
    require(lift*charge<budget)
    print("Second layer cost and allowance, outward billionths",
          int(charge*10**9)+1,int(budget*10**9))
    print("Second layer gain, lower trillionths",int(factor*S2*10**12))
    total+=factor*S2
    fan_check()
    asymmetric_fan()
    projected_fan()
    faces=two_points(price,more,price2,rho,L,cost_per_half,eps,t,scale,after)
    total+=opposed_chords(price2,scale,t,rmax,rho,eps,L,lam2,penalty,cost,A0,A1,last,den,trim,a,b)
    # Extra charge at a fixed maximum level on a subset of the end band.
    rates=[v-1100 for v in [4771,4583,4389,4189,3982,3770,3550,3363]]
    rows=[(124+2*i,v) for i,v in enumerate(rates)]
    J0=1620000
    require(J0*5==2*last and J0<=1627359 and J0<2055780)
    require(Q('2.25')*J0/den<=a and Q('.4')*rho<t*scale*rmax)
    require(Q('.4')<Q('1.22')*Q(435,1174))
    require(Q('1.38')+Q('.4')==Q('1.78'))
    require(Q('1.78')<Q('2.1') and Q('.4')<Q('.51'))
    require(Q('1.22')*(1-Q(435,1174))>Q('.76'))
    require((Q('.866')-Q(435,1174))*Q('1.22')>Q('.4'))
    require(Q('.816')*Q('.76')>Q('.578')*Q('.4'))
    require(Q('1.78')*rho<Q('.5') and Q('.91')**2<1-Q('.4')**2)
    require(Q('1.0143')*(1+Q('.37')/4)+Q('.48')*Q('.16')<2*Q('.91'))
    require(Q(138,100)*Q(435,1174)>Q('.51'))
    require(len(rows)==8 and rows[-1][0]==138)
    for endpt,amt in rows:
        require(0<amt<=4800 and Q(amt,10000)+Q(1,4)<=1)
        cap=Q(endpt,100)*Q(435,1174)
        mx=min((Q(5100,5076)*cap)**3,max(Q('.51'),cap)**3)
        require(mx/4+Q(amt,10000)*Q('.4')**3<Q('.055'))
    band_test(price2,[(250,137),(349,19),(1000,19)],40*C//100,rows)
    innerBand=12*Q('.02')*rho*Q(sum(rates),10000)*(scale*J0/den)**3
    require(innerBand>Q(381000,10**12))
    print("Extra band gain, lower trillionths",int(10**12*innerBand))
    total+=innerBand
    # Gap between the original end interval and the main part (Section 5.18).
    gaps=[
        (186,190,8,3890), (190,192,10,1170), (190,192,12,1400),
        (192,194,8,340), (192,194,14,290), (196,198,8,470),
        (198,200,8,1690), (200,202,8,1730), (200,202,10,600),
        (200,202,14,400), (202,204,8,2610), (202,204,10,1540),
        (202,204,12,1570), (202,204,14,1450), (202,204,16,550),
        (204,206,10,1560), (204,206,12,740), (204,206,14,1210),
        (204,206,16,1280), (204,206,18,1050), (204,206,20,1430),
        (204,206,22,190), (204,206,24,700), (206,208,14,440),
        (206,208,16,1360), (206,208,18,360), (206,208,20,1440),
        (206,208,22,150), (206,208,24,800), (206,208,28,3560),
        (208,210,8,360), (208,210,16,1120), (208,210,18,450),
        (208,210,20,1550), (208,210,22,840), (208,210,24,1610),
        (208,210,26,670), (208,210,28,1550),
    ]
    require(len(gaps)==38 and last%100==0 and last*28//100==1134000)
    require(1134000<1627359 and 1134000<2055780)
    require(Q('2.25')*1134000/den<Q('1.86')*rho)
    require(Q('.28')<Q('1.86')*Q(435,1174))
    require(Q('1.78')>Q('1.44') and Q('2.38')*rho<Q('.5'))
    require(Q('.816')*Q('1.78')-Q('.28')>0)
    require((Q('2.38')+Q('.28')+T)*rho<Q('.816'))
    for left,right,r,k in gaps:
        require(0<k<10000 and 0<r<=28 and 186<=left<right<=210)
        require(left-r>=178 and right+r<=238)
    for i in range(186,210):
        charge=sum(k for left,right,r,k in gaps if left<=i<right)
        require(charge<=10000)
    require(Q('.28')**3<Q('.055'))
    require(sum((right-left)*k for left,right,r,k in gaps)<100000)
    require(Q('.96')**2==1-Q('.28')**2)
    require(Q('1.0143')*(Q('.96')+Q('.28')+Q('.37')/4)+Q('.1')
            <2*Q('.96')-Q('.013'))
    gap_test(price2,[(201,137),(250,126),(349,19),(1000,19)],gaps)
    gapUnits=sum((right-left)*k*r**3 for left,right,r,k in gaps)
    require(gapUnits==545439200)
    gapGain=12*rho*(scale*rmax)**3*Q(gapUnits,10**12)
    require(gapGain>Q(129037,10**12))
    print("Gap gain, lower trillionths",int(10**12*gapGain))
    total+=gapGain
    require(faces==Q(8152000,10**12))
    print("Lifted survival sum before faces, lower trillionths",int(lift*total*10**12))
    total=lift*total+faces
    beta=total*(4*P/3)*eps*12/(Q("1.414214")*(L+error))
    print("Packing deficit in units of 1e-12, rounded down:",
          int(10**12*beta/(1+beta)))
    print("Reciprocal deficit, upper thousandths",int(1000*(1+beta)/beta)+1)
    ceiling=Q(14507,14508)
    require(1/(1+beta)<=ceiling)
    print(json.dumps({"interval":["4000/4671",str(ceiling)]}))


if __name__ == "__main__":
    packing()
