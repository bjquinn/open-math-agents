"""Rational certificate for empty volume in regular tetrahedron packings."""
import json
import base64
import bz2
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


def clipped_pair(z,y,r):
    # Relax the actual first plane to distance z, and use y as an
    # upper bound on the second signed threshold. Section 5.38.
    t=min(r//2,z*500//477)
    e=max(0,t-z)
    full=2*(4*23000*t**3-10**6*e*e*(3*t-e))
    if not e:return full
    disk2=e*(178*t-100*e)//100
    h=isqrt((max(0,3*y-z)**2)//8)+1
    if h*h>=disk2:return full
    q=disk2-h*h
    curve=49*(isqrt(disk2)-h)*q*isqrt(q)//440
    half=3*disk2*disk2//32
    saved=min(840*t**3,400000000*min(half,curve)//(89*t))
    return full+saved


def two_counts(z,r,rate,u):
    # Distances are grid integers. Volumes have denominator 4*10**6*C**3.
    best=bonus_value(z,r,rate)
    for a,d in ((z,rate),(u,108170)):
        for m in (1,2):
            t=min(r//m,a*10**6//(10**6-2*d))
            e=max(0,t-a)
            require(1000*e<=217*t)
            val=m*(4*d*t**3-10**6*e*e*(3*t-e))
            # The second estimate first deletes the fourth arrival.
            # In the first estimate m*t can exceed z by construction.
            if d==108170:
                f=max(m*t-z,0)
                val-=10**6*f*f*(3*m*t-f)
            best=max(best,val)
    return best


# First angular moment, with its sign reversed. Return its coefficients
# on the two unit outward normals in units of 1/(2*pi*S).
@lru_cache(maxsize=24000)
def firstmoment(x,y,r):
    if x<=-r or y<=-r or min(x,y)>=r:
        return 0,0
    H=r*r-x*x
    if y>=r:
        return H*PI//(2*r*r),0
    if x>=r:
        return 0,(r*r-y*y)*PI//(2*r*r)
    K=r*r-y*y
    a=parts(-x-3*y,8*H)[0]
    b=parts(-y-3*x,8*K)[0]
    z=isqrt(max(0,8*H-(x+3*y)**2)*S2)
    return (8*H*a+(x+3*y)*z)//(16*r*r),(8*K*b+(y+3*x)*z)//(16*r*r)


@lru_cache(maxsize=36000)
def momentgrad(i,j,k,l,r):
    if j<=-r or i>=r:
        return 0,0,0,0
    a,b=late_deriv(i,j,k,l,r,False)
    i=max(i,-r)
    j=min(j,r)
    p=i+3*k
    q=j+3*l
    lo=8*r*r-8*max(i*i,j*j)-max(p*p,q*q)
    hi=8*r*r-8*max(i,-j,0)**2-max(p,-q,0)**2
    u=isqrt(max(0,lo)*S2)*C//(8*r*r)
    v=(isqrt(max(0,hi)*S2)+1)*C//(8*r*r)+1
    return u-max(j*a,j*b)//r-1,v-min(i*a,i*b)//r+1,3*u,3*v


def cross_data(x0,x1,y0,y1,x,y,a,b,quadratic):
    # Intersection at radii a<b. Coordinates x<=0 and y possibly of either sign.
    # The normalized thresholds are x*b/t and min(y*a,y*b)/t in grid units.
    t=a*b*(C//10000)
    X=x*b
    Y=min(y*a,y*b)
    L=x0*b
    H=x1*b
    K=min(y0*a,y0*b)
    M=min(y1*a,y1*b)
    if quadratic:
        val=tensor_value(X,Y,t)
        dx=tensor_deriv(L,H,K,M,t)
        dy=rotated_bounds(*tensor_deriv(K,M,L,H,t))
    else:
        val=firstmoment(X,Y,t)
        u=momentgrad(L,H,K,M,t)
        v=momentgrad(K,M,L,H,t)
        dx=(u[:2],u[2:])
        dy=(v[:2],v[2:])
    lo=a if y1>0 else b
    hi=b if y0<0 else a
    if y0==y1==0:lo,hi=a,b
    return val,[(b*l,b*r) for l,r in dx],[(min(l*lo,l*hi),max(r*lo,r*hi)) for l,r in dy]

def momentcorners(x0,x1,y0,y1,x,y,ds,slot):
    out=[0,0,0,0]
    for a,b,c,m,who,weight in ds:
        l=h=0
        g=[0]*8
        if c==0:
            (p,q),dx,dy=cross_data(x0,x1,y0,y1,x,y,a,b,False)
            l,h=-p,-q
            for j,(u,v) in enumerate(dx+dy):g[2*j:2*j+2]=[-v,-u]
        for rr,t in (((a,m),(b,-8),(c,8-m)) if c else ((m,1),)):
            r=rr*(C//10000)
            p,q=firstmoment(x,y,r)
            l+=t*p
            h+=t*q
            for z,ix in ((momentgrad(x0,x1,y0,y1,r),0),(momentgrad(y0,y1,x0,x1,r),4)):
                for j in (0,2):
                    u,v=z[j:j+2]
                    g[ix+j]+=min(t*u,t*v)
                    g[ix+j+1]+=max(t*u,t*v)
        def square(a,b):
            return 3*(a*a+b*b)-2*a*b
        root=isqrt(3*square(l,h))
        for ix,(s,t) in enumerate(((x0-x,y0-y),(x0-x,y1-y),(x1-x,y0-y),(x1-x,y1-y))):
            i=l-1600+(min(g[0]*s,g[1]*s)+min(g[6]*t,g[7]*t))//C
            j=l+1601+(max(g[0]*s,g[1]*s)+max(g[6]*t,g[7]*t))//C
            k=h-1600+(min(g[2]*s,g[3]*s)+min(g[4]*t,g[5]*t))//C
            n=h+1601+(max(g[2]*s,g[3]*s)+max(g[4]*t,g[5]*t))//C
            if slot==who:
                # A single supporting functional for the full box.
                dot=min(i*(3*l-h),j*(3*l-h))+min(k*(3*h-l),n*(3*h-l))
                adj=-(dot//(root+(dot>=0))) if root else 0
            else:
                adj=isqrt(max(square(i,k),square(i,n),square(j,k),square(j,n))//3)+1
            out[ix]+=adj*weight//W+1
    return out


# Enclose the traceless second moment. See Section 5.40.
# Coordinates (Txx,Tyy,Txy/sqrt(8)), Tzz=-Txx-Tyy.
# 2*pi S multiplier as in firstmoment. Endpoints always rounded outward.
def tensor_rotate(x,y,z):
    return (x+8*y-16*z)//9,(8*x+y+16*z)//9,(-x+y+7*z)//9

@lru_cache(maxsize=30000)
def tensor_value(x,y,r):
    if x<=-r or y<=-r or min(x,y)>=r:return 0,0,0
    def arc(x,y):
        if abs(x)>=r:return 0,0,0
        H=r*r-x*x
        A=parts(-x-3*y,8*H)[0]
        d=isqrt(max(0,8*H-(x+3*y)**2)*S2)
        return ((-4*x*H*A)//(12*r**3),
            2*x*(8*H*A-(x+3*y)*d)//(96*r**3),
            (2*r*r-4*x*x)*d//(96*r**3))
    a=arc(x,y)
    b=tensor_rotate(*arc(y,x))
    return tuple(v+w for v,w in zip(a,b))

def rotated_bounds(ab,cd,ef):
    a,b=ab;c,d=cd;e,f=ef
    return (((a+8*c-16*f)//9,(b+8*d-16*e)//9+1),
            ((8*a+c+16*e)//9,(8*b+d+16*f)//9+1),
            ((-b+c+7*e)//9,(-a+d+7*f)//9+1))

@lru_cache(maxsize=34000)
def tensor_deriv(i,j,k,l,r):
    if j<=-r or i>=r or l<=-r:return ((0,0),)*3
    a,b=late_deriv(i,j,k,l,r,False)
    i=max(i,-r);j=min(j,r)
    e=min(max(i,-j,0)**2,r*r)
    f=max(i*i,j*j)
    p=i+3*k;q=j+3*l
    low=8*(r*r-f)-max(p*p,q*q)
    high=8*(r*r-e)-max(p,-q,0)**2
    u=isqrt(max(0,low)*S2)*C//(8*r*r)
    v=(isqrt(max(0,high)*S2)+1)*C//(8*r*r)+1
    # a..b encloses A*C/r, u..v encloses D*C/r^2.
    xx=((3*e-r*r)*(a if 3*e>=r*r else b)//(3*r*r),
        (3*f-r*r)*(b if 3*f>=r*r else a)//(3*r*r)+1)
    yy=(((r*r-3*f)*(a if r*r>=3*f else b)-3*r*max(q*u,q*v))//(6*r*r),
        ((r*r-3*e)*(b if r*r>=3*e else a)-3*r*min(p*u,p*v))//(6*r*r)+1)
    xy=(-max(j*u,j*v)//r,-min(i*u,i*v)//r+1)
    return xx,yy,xy

def tensor_corners(x0,x1,y0,y1,x,y,ds,slot):
    out=[0]*4
    for rec in ds:
        if len(rec)==3:
            who,weight,items=rec
            sign=c=1
        else:
            a,b,c,m,who,weight,sign=rec
            items=((a,m),(b,-8),(c,8-m)) if c else ((m,1),)
        g=[0]*12
        center=[0]*3
        if c==0:
            val,dx,dy=cross_data(x0,x1,y0,y1,x,y,a,b,True)
            coeff=-3*sign
            center=[coeff*d for d in val]
            for j,(u,v) in enumerate(dx+dy):
                g[2*j:2*j+2]=[min(coeff*u,coeff*v),max(coeff*u,coeff*v)]
        for rr,j in items:
            r=rr*(C//10000)
            coeff=sign*3*j
            for t,d in enumerate(tensor_value(x,y,r)):center[t]+=coeff*d
            for q,grad in ((0,tensor_deriv(x0,x1,y0,y1,r)),(6,rotated_bounds(*tensor_deriv(y0,y1,x0,x1,r)))):
                for t,(lo,hi) in enumerate(grad):
                    g[q+2*t]+=min(coeff*lo,coeff*hi)
                    g[q+2*t+1]+=max(coeff*lo,coeff*hi)
        u,v,w=center
        root=isqrt((u-v)**2+32*w*w)
        useZ=-3*(u+v)>root
        for ix,(s,t) in enumerate(((x0-x,y0-y),(x0-x,y1-y),(x1-x,y0-y),(x1-x,y1-y))):
            limits=[]
            for k,h in enumerate(center):
                a0,b0,c0,d0=g[2*k],g[2*k+1],g[6+2*k],g[7+2*k]
                limits.append((h-24000+(min(a0*s,b0*s)+min(c0*t,d0*t))//C,
                               h+24001+(max(a0*s,b0*s)+max(c0*t,d0*t))//C))
            (i,j),(k,l),(e,f)=limits
            if slot==who:
                if useZ:adj=j+l
                elif root==0:adj=-((i+k)//2)
                else:
                    # Dot over root is part of the supporting functional.
                    # Minimum over the off-diagonal variable and both diagonals.
                    val=min(32*w*e,32*w*f)
                    dot=val+(u-v)*(i-k)
                    adj=-((i+k+dot//(root+(dot>=0)))//2)
            else:
                adj=j+l
                for X in (i,j):
                    for Y in (k,l):
                        adj=max(adj,(isqrt((X-Y)**2+32*max(e*e,f*f))+1-X-Y)//2+1)
            out[ix]+=adj*weight//W+1
    return out

def witness(x,y,h,p,q):
    # Traceless symmetric matrix with planar entries (x,y,sqrt(8) h).
    # Linear vector (p,sqrt(8) q,0). All inputs integer, any common scale.
    z=-x-y
    # Start no higher than the unconstrained quadratic maximum.
    low=max(z,(x+y+isqrt((x-y)**2+32*h*h))//2)
    high=low+isqrt(p*p+8*q*q)+2
    def dual(t):
        a=t-x;b=t-y
        det=a*b-8*h*h
        v=b*p+8*h*q
        w=a*q+h*p
        return a>0 and b>0 and det>0 and v*v+8*w*w<=(2*det)**2
    require(dual(high))
    while high-low>1:
        mid=(low+high)//2
        if dual(mid):high=mid
        else:low=mid
    t=high
    a=t-x;b=t-y
    d=2*(a*b-8*h*h)
    v=b*p+8*h*q
    w=a*q+h*p
    rest=d*d-v*v-8*w*w
    # These conditions alone imply the support upper bound.
    require(t>=z and a>0 and d>0 and rest>=0)
    return t,d,v,w,rest

def mixed_charge(z,K,weight):
    a=1024+3*K*K
    b=2048+192*K
    return divup(weight*max(z*a,-z*b),8*(a+b))

def mix_corners(x0,x1,y0,y1,x,y,ds,slot):
    out=[0]*4
    for a,b,c,m,who,weight,sign,K in ds:
        p0=q0=0
        dvec=[0]*8
        g=[0]*12
        center=[0]*3
        for rr,j in ((a,m),(b,-8),(c,8-m)):
            r=rr*(C//10000)
            coeff=sign*48*j
            l0,h0=firstmoment(x,y,r)
            p0+=j*l0
            q0+=j*h0
            for z,ix in ((momentgrad(x0,x1,y0,y1,r),0),(momentgrad(y0,y1,x0,x1,r),4)):
                for n in (0,2):
                    u0,v0=z[n:n+2]
                    dvec[ix+n]+=min(j*u0,j*v0)
                    dvec[ix+n+1]+=max(j*u0,j*v0)
            for t,d in enumerate(tensor_value(x,y,r)):center[t]+=coeff*d
            for q,grad in ((0,tensor_deriv(x0,x1,y0,y1,r)),(6,rotated_bounds(*tensor_deriv(y0,y1,x0,x1,r)))):
                for t,(lo,hi) in enumerate(grad):
                    g[q+2*t]+=min(coeff*lo,coeff*hi)
                    g[q+2*t+1]+=max(coeff*lo,coeff*hi)
        U,V,H=center
        direction=1 if slot==who else -1
        tau,d,v,w,rest=witness(direction*U,direction*V,direction*H,K*(3*p0-q0),K*q0)
        den=W*(3072+3*K*K+192*K)
        for ix,(s,t) in enumerate(((x0-x,y0-y),(x0-x,y1-y),(x1-x,y0-y),(x1-x,y1-y))):
            limits=[]
            for k,h in enumerate(center):
                a0,b0,c0,d0=g[2*k],g[2*k+1],g[6+2*k],g[7+2*k]
                limits.append((h-384000+(min(a0*s,b0*s)+min(c0*t,d0*t))//C,
                               h+384001+(max(a0*s,b0*s)+max(c0*t,d0*t))//C))
            (i,j),(k,l),(e,f)=limits
            g0=dvec
            l0=p0-1600+(min(g0[0]*s,g0[1]*s)+min(g0[6]*t,g0[7]*t))//C
            l1=p0+1601+(max(g0[0]*s,g0[1]*s)+max(g0[6]*t,g0[7]*t))//C
            h0=q0-1600+(min(g0[2]*s,g0[3]*s)+min(g0[4]*t,g0[5]*t))//C
            h1=q0+1601+(max(g0[2]*s,g0[3]*s)+max(g0[4]*t,g0[5]*t))//C
            if slot==who:
                val=0
                for coeff,lo,hi in ((v*v-rest,i,j),(8*w*w-rest,k,l),(16*v*w,e,f),
                                     (3*v*K*d,l0,l1),((8*w-v)*K*d,h0,h1)):
                    val+=min(coeff*lo,coeff*hi)
                adj=-(val//(d*d))
            else:
                # Maximize the negated form. Invert the linear sign
                # freely through v -> -v. Use upper planar diagonals.
                xx=-i
                yy=-k
                hh=max(abs(e),abs(f))
                delta=max(j-i,l-k)+3*(f-e)+K*(3*(l1-l0)+4*(h1-h0))
                T=max(tau+delta//3,j+l,(xx+yy+isqrt((xx-yy)**2+32*hh*hh))//2+1+delta//4)
                A=T-xx
                B=T-yy
                adj=T
                for off in (-e,-f):
                    det=A*B-8*off*off
                    require(A>0 and det>0)
                    val=0
                    for L0 in (l0,l1):
                        for Y0 in (h0,h1):
                            P0=K*(3*L0-Y0)
                            Q0=K*Y0
                            val=max(val,B*P0*P0+16*off*P0*Q0+8*A*Q0*Q0)
                    adj=max(adj,T+val//(4*det)+1)
            out[ix]+=adj*weight*8//den+1
    return out

# A 1 requests an immediate subdivision. Both children are compulsory.
# Every leaf still undergoes a full bound comparison.
def read_splits():
    encoded=(
        b'LRx4!F+o`-Q(0+{4oU`)5?}y-|Ns5s7RO8HjAS%0fTgY*wqoCH?(OS$IZ?Ld_ujS5z18Kt?Wcp?d&At*BJRuU)%MS6n|9nt4FCYsuba*;$7f5V1=c$cIHPrEcPQT7?4UXhwYGcSR?h7{?e^ZQ@44T5eQNV}JGb0)6}Hp9dyig&vhw8>$zOG@!O5BJ+^9%L&Z_Ok9Jbr9t}E2^$bx5Z-Kj}PD7y-+RI7IPZ#J&k)isse<EMQZGuq)!fNFpW2U_;P)_^sjX^B7p0DU`bAWgSn+W>T>9W%Ff3MfIW5&(3zX6CmizJlri000BMfuL>o+snIwrdNIM1qVXC27m<ms;ngRb;;7c`+5|Qa^o$=-m{^$$Y=o%w%hMJp7vrryPQny0HN)XdIF8G$OS4|XaEWTPyhe}SF=T16{3!XYL{SY?Mey&r2+Rf4ud8@27qdS00wHlGY!`;Pyy3y8i*Zo4D1w;0000000000=nG{4kN^g?ueWso?DfD%015>t3JL%K00BS%0007j3OyQY)Y$X@J?4E_cYSG>Zs18EC;$OMng9XYa{3<n$KPQ<0YCr%Py<vA000sI003WY)?CAOv$@Lb007s7>$~prb*=#QCFWeN+EG<IxppnO-simA*{1fY&?;<ZO8|QL#`iOX+SyplK&b;$cW6G2-*;UHy5A`**L>U;GMw1x0O$#uk>6uo4ZYTThsEpLX3pEMcXuPD)*p7eXgN9_f#?pKXWJ&G9oA@e*I__?_6|OMxcjwS%VdBmKxhLKR2mI50NV!k9R{+iEEFoX)SwhyVt@buqNGq0s@0n<nP>s305s45C<C`}Xaxf%fVKg(lu(caq@hM^C@O#eQmCZ>007aYDj)y_00BU%3IIq2OF@>^hetrJlv0W)03@I&3IGP000e*v001Znr(7fy6+i$0F0cRrNwZLCsca2M1qx<kW}pp=YJy4uLDqpeSUTX9Ko=_127`3K2><{90#YadC;$Ke000UA3Mc?+pa1|AEvV?~tfp#)#u{Zn1yG;@fEG&BP-%o!Even47c7t@kN{SIX>GF96<cFkC8J5LEtQlFH%w3{I%)wGZK8?*0000LS`@Rk<fH<C000FkK%fNx00jU5C<0Zs6|`6_GjFZ{66)J*w%chns?nJmpsJxkYkLlkQrkcP0F!2=005w94FwK{H#*|z&O0>%fG7k&D@_aSkd<9+9(OY}HJ@$Rqd|a4'
        b'q(p>`O(&u>rkVtrDJD`fPfb+bB{N76l8}iSXqidmhJh!lQXqr`H3UWzQc)s^WY8G_f~KVrO;gI7N@<g5jRb)Mvz+Igo@J7v${WWFcRQtYk+uhqJ9lhgFykg$4roz$gt9*Qh2@G(MA^Bm)U!1aGQuK;rv`1YnqB?*)=4Ibe+h;I1>-{~p^OocV{eSRKq+gmr_a-ww3|j*WW`BFDV3HhSJ>$+KhoLyTN`*xD{cF>Ka*#Pk!;`8FzK24f&ZvK+@OA>{Kv8vLLX7X2-DH|kv_X`H3v(fQU4`P2*jYYQPM7yDMElx`5I5er^z_0ZTk&Om~O6IfvvJ+lLeU5C6$bbl_E_tsY)S%Nr@DNqL#L-lS@{GjG#%9+LqBxtPvy%#-`dWiyCMtl&q4;Hrg#?VNt1ymP<rpWvJ5GT&;A$ppNd=EMSbq`*-1M%S>A&R*go@K8bXiQ%W{4Xc&-Yk(L}uqP9yijflz#HrAxZlxa9_QFSYm-d!TVvfamRs*P5~4Cdm>sMRJ|3?*XTZLV2t;mJeyV}*)Ptk=BW`0UgDdD5m^O<1*Akg&^XEELTkMUgF6y`0dBOsv}O+m_t!(g`RnlW3z<%GNfbO*Rb(Xsk%KElVm8l^ZRK-*y`sMNBggkw#+PcWBhof~quR*=D6NMUz<3Vu;3OsZDGda=Oz*9IhgUq_$15l3OE9nGz#QDv4r(nuq^<@wRy@Y=I4lEo_yGQK-?jG-#<csL_pN(X9o9s>YB}seAXIlm83q&-(p&<}oZ1!Fz`Uyh!FLN&qxvQz+{lr+)b9U(RtX_8*ZdEbCR#DMXZIs!j$<dH-@4JfRxP7DToO%qiyBD?HN)u8kEY6e%HD4l|i*YYbKfGn-QLO`P@IUY_i;;nEmHivVZ6^&LH}3$4(7dk-XuDX5;XO79$sbn3kBH%pw{&6H6z$Z2s(g6kwG?g^=yk$v)W2b_-6H7wBswn`PDX3`<Ya(Q?u-LtS@cru_{V$#w~puO3v$z0jp7}7RMLQMb)Q)5-ltz6dHqAiP2wIQN1ZHS`W=H`xyL&&3CPmqt24KI?x*bD=KXcMlCG7M4*pmH)3cFFIxEtD^;md4!8^~Anr?gqf8kZDAiC=Vo8-Yz($N9UQ6L#F1L!&2aI;}k(bgpzfVOvM{!)CC)58)&*SnJeb0@4T&Qr0frKv{SdM5~x)%52$d;EKLePL2YW(DXU_(#?`PjplH2&?<}Gw'
        b'F_c=CH8P}8B$CxpOwTOCrrG2=R+5IIR9YzVGZX@j(yD6>EcYQ@XqyH4XWFaA)sQudY*?dFY4g?Dub%9v%!PwRs@W50#-?h<R{cP3gHb}F#TwA8DMk`8N@WpMqik%Nv|2W1+KVJnZ8p`iSf<q9Y|b^2Vq%%ANvMsBCV?%Y+AKk+8itD-Xt7knr7eoa+Gb3ax8ES<uWT!_R?4Nd7k5G-S&1uUX4Qr(8%tYELu(ekn(Z-cQClWM)>lCiP&A~pixUJ(6H-L4n=~;XAMSJ?<U9Y{@<G-}+X`RlTm8Im^Zs?Wn9!Dw=KTBK3Q?s#cx-(2jC5?^N;biu=QiXp?sVXCwoGdF)ZC)T$W|3rpIqz|V%4&bmo{1M?sb-HQAHJE$rKTa_nbA<yF)0PWt<7UPccw<m#LjPN=-IIL-k6P(`Ptr%2m3SXwb2diZ<(kb9SjRBz8%X#dByi66dFhGZOK-RqM5ONfIN*T&cNCCoU@!K^6*w1Vx?+hUqUepR41X=n-U6Eb>9pUiOwG;i02rG6t+TQJAIjt6fKqYf+;kB_=@{2Mre426{14mG`mcaWsn?N+hM46w0zuhvl4x&y#UAQ!;C0g3wh>D=u_c_0HZ=Qz>kfkxesD6^l}0nv(k1g_%l0$C)}v?>ycwfD(%$gs`&18-;x6j+HaV4o5hNj$y?`nu5T_5HWV+Ih@@aMKq_Ng(+%67$|7FIvLA_@8jEZs2MUMd90A_=S2XikkV4(SO$bDcYWL*NYw}2s9^W+hLlvQRPBJJP@q<f9gA67*@|IJlFeF#n01{pvk47YZCR;RvYC`^Xj4&{Od5>q1Fe}^jkQ)*2?}FVQC7BT1WlxCSrAedEfy*?DQia2it0*=Jy-{=gwl-|ssYurHQz1TgKV26Shf0X*-<~Fsl&$?%_U(o4`tBN)>#K~m_(V93Q*E?1JiaqgP0_IC%o_qSg3hPf!KAR8Ulj=>>*1^YG6t}*cT9}QUpOU2N_I@N=b-t?1d8BC{nY#oC()h>upZhR++Ztv7=BL+PX!lmaJ`U1g13_-<QXov5LZY${8eSKLz-g{Qp~e$NJbvFPUxB&4M&s<ryr}eK#T~#=P$@HFx#h3XqXE{Vo`ykyVn&L87aD+;Jyc`Tl=B^}Z*T+^Zs%ky;>=L|fYGnwhf5lTeYgM!$CCb$WM(GbZlhnONU$QKL~z+iZcgLNh$Lw%SqeJ}UA)bF_w$792=$'
        b'Osz#CMSE-zOsTTk;qU4-FIbc*pig%Ya}iRs%|yCq+XvY8Ufk50iym0=&j)_Ic|W9Mr5cQ^Acn6okaA?IG686^ICMs*Eq(VXTMw-w>r}0QX^|pGh&;xqZ!^2gJVw|eHy2x^nWG6=ZCSb7QVJlXDJgvOa^69dwC^ntl|a!->$(Ms+B8Qs%q{KT^(rhlo_y?a1P~S@0cU-*#at0HM9DISlp2dAwI;b%<}D&`w=;eFzUK9R54C%IJb1iU(CSX^r7599X)RP!KkD0l<H)qhYiRrTjwm1^nXU=Te|D?M$jeFlZY0m-aWPu8Z4#0B^T(SNqW`&_5lV=dlUk<6lG>RVrG{99g%WGV=>csV=~MK%BNBQ3aCFOl_DS*#N$VykVW5PHZA!|<R%S@dQ!=x17C+qzNO2^Efc}2geoyfHW9PpZebR7<m@Br5f`mF158rmW5=e>p+vFZCrnahNe{Lzz_W#qxGSe$Yv24>8eD@5XF=y=Q5PUl?7B$RetryE~NhqofFp#m0uV`+Rve~N?SLZidTCgRB4O<&he0Jo~QBr0WRZ2`*8(K_Nv00l@gh@@NW^5&s7_^DD|BZ7+M#ZvgL{wRkV8wnFe0kcE#Q_%A`fbWh7RJ@}E3C#P0@&97KhC_W+W|;IQu%Pn8ZsoIR9TvW#Hd=BMfnSuA}L@dB^a4VMP};lvCBx)M#LE_B@6AvSS=+Q-Y!PWpweQ!t$6WdzqS9_UNn@^vs9L&YDR4(5+yX6N@_N+8p>qQn?)(6%lw^%8b}f?7>g8%MvWOL)s3-PHjRijO^P;%){9FuqR@y%7AZ-7J9Mbg@z+^I(PYN2I^@k}zmDjZ6k8=5LS!Ri#e*b;L3;1^=UP#*h|ozGh)9MLDM*rLqb7oyL5Y<t!J8~7K_rquWQrqbA|jJf6-Blv%3_-pvW;4{tQEAzY$jPu8&O3G2+5it*xTH<L^Bv#iZ&q>B7;AFbAh-p%&HBIL&{ZOFLv{-CbLp%HL+1+QH5gz44kIxBEg(Oi8%*tftLrU^SRh`k%7^UXrHWye6xB7ftCwMX98p%tdd#V&V-aX2(CjXO%+W&1|@jfn3AR(L!@YF9S%uK8RCL!TzkAcdZ@8(yPM9rG}I82D@K4c%XwYYn<#9Z)w)VG2}Tf5CCJ{Fzgs4Sh*_2*ymPIN^9Co#j}nEa<*vQqy}eIP?I~%Uhkbgz*ma3MTJhpMjhQJ!W`w)5x@u-t'
        b'mPIJd45I>wh=fWTXw*<rQf$H~p%f5MHnL?(()G%20tr%<l?#F2E*m4sL==iaP*qtV(u6sc0B0M{z0!;RVLWEel4I6uQ!)2(JQ&U&UCG;8h4kuf^O}gV2rQCDX{Dnuc+B<B^}3yi!AK-hjM)46xamlug=Izavgr<$UqMoYl@Sy)CQ~$Q$s(j(+U(gyi6|nVF(G#8@?P@|Jt6fg=n05Kl2m9?g?e2xF)^tkK&5V6EpwJD51#h&XtN^p<r<|m8)%A6h}DgOktPzL=B_29Xtq++RASYQ_Uch-ES8O^#wg!Xx|%B}ShtRBiL^$fGhsy(8w6S^Emk#a+R>q=k)#M}MM@MXAE`sy0fZzL0Ty36!mLe3QK5Us4^;ckSnC353JO;qupQ0~tA=+~uZeqYyGUb5#-_vt2*8xGRe@GRZ5p*0)kafq7pOh)y262Wp7P8HCW)M-jGB}{um&0d@<U5pBqF^CfMpmEq=*QS31Wa|Ms`Io!}B;%JJ#<^=z^e_A|^rvmJ&&cStVp4f+!J#VB+4{M@B0(v_vg!Sk_vMwy?1@QnjeJam#6DETw|X)Jhb|6EjxPR8c2Rn$a>MqhQKOy!!LX6xy~}BxPr@(=l5sVQCu41U6uTl)+MB5eBiV#d9X2+uLqoWWv^sv{u$6imdzU+jC;d7L--jtF5+|M6p9rUn2(_49LNbr5rusO*Hkso~GYC&o76&e4G_v-oAMDhaNPkOG3;*R-%-p^Bx=1kU1nsJ-V40rWY-lgg6MaRP(m#l*vqKGP0HDbV%NJ8)&OUNsB5nv8cyq%e=9ywKRm3qKKBfJAH3B)*^~Vw3xP?w8SFFrzbZY&SxJmxD<N@xIA<+cYl1?Z*!U*0aQENJFE$M%*qTzOhAW`mP$gF>7nz^#C-L8)*y-Jn})JfmPRpPh$6&hDAL+R77NRnE_a8W^>Sm`45xW&d+iMD4_Rz25U^pl46;fvv{Jaa*maa@#I~q5opuPxm{br+n6M>L79-ku$6XDNa5|i{;ldo-uFl?<Oo%!aL_<qKp|)$x@JDMKjhH9ube@w&5LZ3C(-n}*V=Ag67_mTpnreBTZ*7x_Q<Iv-j1g8x7!{`Gb4_)$H7aK}FI%WZA&A5^Yh?0W_wU0`X?Vzv?|HM30Yx<o^6A5SEi}@13KN%`bmZrG$Z$CHLmZ1)AyO<LB@+xRl=Fu<v+H(roa9P+O-YMrIH`7&`QJwlJcUSj'
        b'yt%T`(g<c*Qa)!GX;YD4qG0megf`fW2Nc`Q<GOmgIc9X=8{TEmvx$sTI{Z$Lre0fMHp9E?PEQ`;Lc_4M1midwQnQB4)TG3nCdIsT9c+E&blJyElrsuCj70fKT!$s|xOCnpL5DIB%sFp6c!!M>l+I1=X~QnmN@q7FY1d)nYiCcLF*fxx>eqc)M46QK>AlV&gST*~Ilixay@$U#;IR11IL>drX~z?6$&oGe%aKoa=N=SkOil5@KA^89A_OT8VW?<YR<*&LO4eDmu&&M_CDcx_L32)FWH!BBpd4Z#3b0ZfU_ziYp>(rdWngmA)oQ4EfN3H{HQ2~l%-R!XD7C{FMr=1Fr3|NB<RESc3A;yKb-d&`ltffm#ROt9-ejV3o{WVNPFgWlSFRk`SS$%<-pu!&_qko$oVi7mN+pE7U8Hj6HL_GwOI~*dk2_6tcX=mH4LO#YLLq1tCM1}E>mgSKg>)vJjarJaWhmM<gK9RkLX-(c+ib>-Q5o4bXA0=WZJln_OBIZkC=~)|sy5ZJteH%0v9(dQv9>f@V;W0TQLz(MRK{6QI>FioAzc$PTG-3AfZE5X(xoHQw0K)*(P`uxa=EGNS2d=X8q`LUY$FT|Lu~b>pz9J8xR5j{h#{4Tk|6UA>CP=$#?_j2$R@<AYMqrKKr=mTG<SHeg<MQbkTyU_BQkVFk%9>*@<*gPRi>&7Agl{P;e96B;K*`9CS?-gxp1P<*#{%HObvi0PF*o*TaeaqRAH<}BHKF%HYkZX!P{yo^{YlLRV|wnFqcYTWF>)yYfnT>b}6<@@>{l6Y6VQRiK!A2QB+i>mm#oZHXQh28@6Q0Z3wibQqu}-_XTzqX!*JC6;reuUg<eW8vtu4%G9NrnrS8?rp=VrZA{Y?!xSUxOvFf$6C}v?#U#{>R5o=jsA&cWOG8UsLe8Fh-FjZidpvh`NJQ(Dtf8eTN(4?|9_%OuP^BQ&N!9^^Oy!(F)bTTEHYo)ajZmSaJJ)d<$ay6cAxQM6D#a^p;>Nu0MLKkH(pN`4ibFsFLIo`%l!~+&TV*6x+ish5B+Xb`YAKr0sHiJq*2$w*BrRmM8x^r4GTU^SU};pPP+y*Uyz@re7pc^sj36$81f#YnU12Is+$Ic73q73q&Mekiw5>DAy|&o%1u(6$!ZLYmbg_w!YTRuWEh=HBcPkXa`taPtvxs73kc6QKT8lb!a@?$YtnIe2p$~0W3qZD7'
        b'NwTuZZAG<dNhZ@9Atb3qG@4MUG{$L2%0(%l*wwElxicmzW}z%wXrT}po|V%KCy-`nLZYZ*Xkg7KCW=W}>$bXza@EsJP-R3$Lo*suOH7V#$^xJ?8YniX%~>qjgE2w|EU_bK+ALLzXm1Npl(Q;Q0#B~)gsGJrYa42UjYVj*RYu!ou(l%Di)PA|wIqIia8T$#L*%MyMGbtDps$(1Y6hs<jYXj&TSn2Uwp&wLOvu>^*(x@cprc6|Hj`S5V{M~RP|CK&V?~xFsMWMWuu+wouvV<vOGSkd$XP*Y44BcBfqHfmIT6tBQw2IMgQ&2TMG=$soJUPUq%1PXQv?)6d4qN^T7uhUHqmU!l4AuaOEU_c-J4oNDXe8Jw#Ka%z?YqMM%g0THY;dsD7JZ(M^@P@D^xKijT?B@sNAhtHEkCyzIbyRWs#9ustl}Wij75XR!u@_DeJCe5Zc>P5Nz>wwa%29OhO7EQEiJsVKH0Mw@MjFl7fvQW7l+6*3qD~7}%o8Nwq~3fYD7T3Fo{Z9U>^YUa+m1Kv30`#*(!)Wfa>LjZ6|XVp|kx00YTT!BU~uU(|Ue4Jqn%<~V(?esV*zoOYFpQ*DCLji>_mmpCs9U3qbZA!%Yn7@-DCNWJPYwnaP?^H`GvWLUc8leV*+IEiE#T}iZ^-KoZQw(f%L;g~Un$a>sE!fJJ>6-}xlW@xD;Hfm`qYByS^V+M%ADW-uYYB4HM0W{M@5dlhdS9v-?97JG4!@5a|cnzt`L`k(?yz*FO6V0;VNuxx&H)`n3(^h3RexS!G8L+IuOD&?+z3$f3(LLSAEo-hxr&?VhLSrg+p*Bq1o2e^ZEz7uv3fgPt?Z(umv1uh6Fk5Mu3|6s8A#LxsZMH#?K+%C%P8P&uL<8$I{J#4-kVz#_zg}R`uBi$ZXu<P1V3mPdKJ%A#VZ@bV78yuxQTNr!wHgA^6v-@Jc<o|HC{J;aqOuJsJ$XZ{;pnrtZu{bU4olz9JdtYFN-~jJXqZ_<X_jo5jd|L*nj0dbvdxjE5U;knQwCLxY$6e&*x0mH1V*+tEsbc=Y(<j_VJ6DSwT-okv4jFqLX@f%=KJJzKt!WL)h#IyRU&}LmMX`t;5IsmzE@4Aj9C<silc2BPixwF*exZgE8CeZQV+=K`DJc}63nGGqgGbl&ABjB3JPl2<(LQ7aW`WY#)S)OG)4fl(rgjiisUCbLeW8F%oPZwU}VCC-lzd^'
        b'+f+pru(frtQv$Z>w%x477_E^-g0x#DZH*?X6of^I9Io!gq|AqFArONkowe9#O%l>20~DB&DzQy=h|sR_bk1@%yhgCll*B}bot`2_l}%xnXp$I%8AaW6ksG=!+Av8GtWsM!t<bn-Iag?y$Wl^s649d4mLQsKM%cx*5ws0bGz|!aBT*E@9&y~85uGSfwMx*K-5O>pYN08jl43Lvp)krR-0sMvXr(VU)5nCy>Aa-LPZJc0Vu;W*rkDuVmu>}v8zv+bK`~3h?C2N*w#Y^)td(OSK@^m$#EF8bS)lB(Y%^GjBw8AkPa{xKY?{)WP;C=n)|S<<t!QkD*sEf#sBLX*1vO?h3@F*CDVVCOXj>?%+D6imn6-sw#bzkmD^ZwG#bhh*LRYww^K2_>3brQIwPwn~uxbj%YHgC4ing&)wR&#Q$*XK0XJ*P#Y^4o_HmX;egQWRCR)g~=qgeBHIZs5T5j3il(M<@H4L;=32$ZpUhd|MxbVqjPh@R|pNa!(&i28E0YLsLnBFv=PNW?Nk$)ehb)~Kq6!u0BDXk{^^(WHdZT4fb-xh0Z~PgZ8#W5{)@Qn!;a(h(%GQAbX;dC4~knzbh`6IEL?RT|K3v9)4=S_mS29&QjyaVL<yBDI*T#Ti;zt7B?5p?vMkVvMCTSEb8Fs~RYv3KE|SNz#-FA2-j&6g^awUoi>URI6z!+Dh#wN`)v4R1GB|NLRhSd@}tRC~^7QAf(Pxq`*QHC|D6d4HVlC?<wztK5X<S&~h1qKrCs6%eKig7%?fCn?_6^rn4ET2?Dn3v|8qaL9|AeO4*i|u4jn|^A3<AX-Yw(FqQD}7Bm!XXx7rh5hW}=wj8w5Mw`BQo?2Q`%I`bCkk_XIw3akPw%H>nYHgaf31u;>0acboX;W;hEgMT^e9A7$8z~zlHkDf|X2Vl9D{V}qwrme(z*ZYpI>4=r%4TZJ%bRg5Xt5$mQf+N(0TES3*DcbLdUShUdhb5@@;BLok+9{nt))X^sj-<wW7}<w+G{G*#DumDO_I#m)k<x#S*Rv&J8@C6Vun*ppO)7R6Mp@@dDNx4bmiIjTcScXl!w>XZ?~qwstl18h}bO^Mx$$LSk^^RLP?5}4Y9OqS~4xR#EjZjvr}lSnW!rT0a}VStQ#`6Y@{1jz*|dVwo)@nR<?^&wW2nVn>A=Ht5TPkbxFtG={7MC&?86-NwKQXn#r~EHPSI|Ym}xE)ckj3'
        b'mc_42nk}Ol6h<>y6lGaan++OU6|rq88x#swELzi9wHqkb2E{g{woJma4O?XrX|1rdB~)dM)otm+LSA=hlWEJgQ7xn>N#Z}*H<SBYb+l-T(@a`RQprMS!pUUGR!z1du^P2A1en=ap<6{&n|o&R%f+?&TZB|b#x^#TSKoVEc-*zr49!NwTSbj)R?MskHEpio>-BC@(g_rlnYA`3OG%2`&g&%+8x|=!yDV*uY8Dhyt3|bKBYm0HNs<<Zw5bYJ5fs@Lv9g-RHf5P(6cqJ#xZ3o&n?Z}GGbM={nNXUe+g+AJW@=4n#gN`La*dF&YEn=tE5_QnqJm2WwHDjST*fPAk1l3flO?I7k$K!PCfdAi%8as@4I;=1ggd)qV^-Sqt-4z!NvvvNh}hAZYeB566m45%i7+UmGs#s5k!b;4P?TvgB@HcuCf+FI()HIgPhG_uRB0+J8*PhLV=09~ShWUWNScyLv1HqAjFz%&79!0-lv)gwM1>-hsm|1*8ciT)rb@NrYBX%jh?uvRIS!~QlXHOB)b21RN@;p#wOm(S%tT%`?6EdvHlxkv?;;{nN>a&|B6n-a9y!!B5+z8XX>2OfC<PlaS*vDbh+!DahMFY`2sR2Ssgg=c*wSG`Gb=Z<4u)zPvlQDlrl7P*Rg+^|Y*nll*-SRAS++@7%~)j;)T*tMS~kJ7Z4|*ZB?<x|M5Rz@54poLBDHH+Z1&Ew3uv{gUi5YvHKuCY%43YhVy+iHR8)%?g9Zww_nQs-whA$X78D|sG$<5&y+ZU9-qQ+(nqZ8ZQIND7Y(-U8!9!{`GQ5mB#?_dtwX}n28b;Dc)Y(cJ5+q}{os~OfS|EuiD2-!GH37DoQq>jlE2JnYl93hjWi*O91I=%jQ|sTCn9WF3QevZR2C)(#i_NAAu|D$*HixG>cNxo9DF-n?Q%WgF`TN|wef+WfcyD`k=@#h}MWYoKuib6TjhdRtYGsCoVA(87HEi1o5*W&*F_o28!5Y$0W+N(1U^XhN1V-B{VvQzc0#KxzRx4uGD#b?8wo^r-+eX&WM$$n+OYMaEWFjI5pxb2F3`#Q5lXBadj8`q~t#aB8OEQlxO(h4N#XnOHwygQAa#Hy0=vgaP*;ukju~G$MOWT)?R}H*tsoWe}MU-EK)n~oY_H*O!GfAw@(@!{I7ERcRNfA6r3XmTm#Hy4pxCrl;BJ`s|8^d-^;49CbatKljNKr6>Ny}^6'
        b'-%WZ^nTSd@Fo}}GL{dhK4JI)#%%Lo87K>4ycDh=k*<Wssnb4t%qb=ucxiU70q<E{V=htfUXvLJ8Fp>q0XXmb3`CO~vw(fV^La>|>L!%+q9R?C^TzH4&km?wV5Q`-BhL_jh68jc-$=my2Zo|DXk}N)32ij66z0PTd?47MQ&A3zF*Ru|K_2xttPl+M?+OU(1Do8v+Q{AiiwSaoE@|5;f7E;xR#K@3W;_B>g__}HdNRJzKB>3>ce<&XZ`9AME<e!w-D5uga&AKXj-N|z67@|7Zf4f-41KUtw!2Xhn2ljb}3;Ri6qRYw;^-1R}I^K5!{CV?C&(a(|EaocCnjf3`WXir2sQWf+Pp=ALhHDf*Hj1MZQa@I~M6y!M5l|QTheA?r{`<&^O=TDY>scSWc~!OzvY*p?Y24)XfuYB@BZwf0n4&y0reri%PL!uT_nNhMOkmM1BW)#%QCQm)z=Hy4w`M9gHj-w>iLd9mUMrL(%a$Waqg>94yAH2=TWIq*8iIAPoJ2y2D5)^Wk}Q^lkzD3%+L@I_rdtWONK_!5SOHvFD$klx6Iw2_Ye=oA<?UWdU>XT9gEpgT3kqo&vXn~&B&3Q}@3!nEDp1&L*?HYbu&{<Tv4a#rt&;@6iH0K?lSxKtn8PDjLaPSGF<B~@8Kf)MoxDP(qAi~M^4>Li?to!Ph$u?CIVkHLu_X}_N$Uofn2c1RNSjYi_jS$Va`l6_!xJG)3_(QiMtY;IP=IKPWM-B`h!aIbM9qj%7KChN*Ikn`CYviTMYBbwVGL~n7%WIxq!|h-D<lR(SfrXpB@#$Y2^iL}gwsKPP7xTaM46)+Y|@a8CR)q}vR>8GK$RI&ML{O9txXjwOk%WI?(NjYQKLzyuWp63Nw%YAg(OfUz>P#ql)hObrEv*JrJ|X0noC7ZB4K4cE-X+iYc`r$dPc6J7cP@Vm}(*l*(lK_QKm3rmVugB+AI=K!z4;g6H08O3XQQ!V<{sstGkSXo_S>A2E~l{!0`hT04(LFmW33Q(=C)hl#<CYGE5T@4wd|Ob}5M}T2+}QESaHE8Z;KFH59iyH&_u%B4sw|-DKMZEW0isng~h?CW=KSCP@~hED4Iih@~QuvQj|;Ow%-N^sXjrD8VlsX$F)Tjg$#!(>5p!NhytyqZ0&Vg)wBLsS!hHh@fVZMpjxRmY-bW>~`I#tbhTdC~Y*N*@ous?$^h6NHIP_Vnm)Y6b2xP'
        b'YK*ovz?R(N6&oh9Xf$FASlePX7E4rXDX56q5Zb&OT`&-6+F*c#WY1lCc(6Bh>(3XHo!!VaDY6wnEKcjQ2(?FdVT_J-GZZBZ##1zE7Nb!lu_X|JjS$9ZEQli|L{cpQrWny7M5>C(G9-kRlt@NRGf5V%a@8AJDhU#u38kl?_a_wyQj&4i*@Vo|CV<vc*LC3OT0{VZn3hzKHY!OQ07fEFc-K5*T-lIGFy|UksA*WHMkv)9ES5ARZzZdk+hc5NMNwFdiZy#jTS<a~n4z0Wu}!Ac0gV`}P;Gt{a?nCiy`yh!yjQv2Zs=i|KtWZu5L#$fl~c`aG}9zo4(t}xYY=sWrU@k?B8Zq`MQBB76{+aPj8QF?(Ni-iqG*XMv7>8ER!CE3z?g`Kn9R_~RVNdemP&#pB{XbfNR*A<ca2dKMK)~BFr`vp+XhV}(y6LU*$71}q%vueO=VD%AcUEeB*7UBrbuXzDq2R9C7Co!o3WBcWRhe;h=@rFP|9OfHrbS*r6w{XMFb%>Bx#s}Wmd(om<2p=i~v(hY+HM3xvW%CsK$-Fb6C}lXwhmkmNaPCwvAM6LQ5kQlOkm>#i}iqFwsS*s7<Lfm5o_SV9;g=8CcaxjMG@Cdg|nxUOF_|=Soc!kwj}7QAA@KL9HZ_2n2z&T1;NLy2Nc`A(E+>wy|p_#fp-~MAfL(v9xWq8rm&UqgqRBVAdvT#?*yuXvAdEs*Ob&sL`|~V_2xuSlVW(Y}p$qwW(|~BNef<RBcq4t&O&$2HQr)D{3rSq^QQ*Rc0$T)C$b3V|i*DI?-0bY?W*l(%P1?D$7GCl4V$^&{bfnvF*CjtkexG*{Es-Y$}E;6wO$zwrs50MiR)1NS0!)GD>Q!rc-TAu|o<Cl+~;nwHs`fiqvdV@2hkr4GL8n64*7iEk&{wv}{GSi&)t<!Jsw+ZD^vbnkcHpQDbUNimXMglGJQOYbGtEjYirv1eGPGR-+`vHEm6bW=VwwY+|umn-pwTrqo!QMA;i#8xgRRV_90!uo1DfM%pCNYZYypnEaX5A1#dNRx+CwfM^J*Lt`sSttB7?Ev;H3Av0}ODng?(YD|Wrv~8nNwu&_yXh^CwRf5s2Nn(JRw3dyrt!<5MMzLxeK{i_w+P0%M(OXE<N-Ag-h(#+#WNTVlt41_i11TcXqFYG}fr2bhMwHntAgT#08Zt$yDkf?*siGuNixHxNv1HMRt&<c~VoHLo'
        b'0jy?JYK^jDqZ&<<MUAMfgJ{OKF$Ttsu~Cg|ZArBy2FZ&65RsT>L{$_k31+ly7FHESX&Y$4wuscwsFKu{$%w|1nW~LZt0lEYj7w}%m=wmA&8r%+w%ZVmHnD7$N=-#$CZy3C)+;GdtW<3UX4bG&n>4VjRx+B)8pcSd)f&b!ZERY!8!<Fwv{uCxtrbLTYR1vEv|24iVxfy<wn?&**(vi-c0(~(D`c}0+ZM65D%)8sXsm6GQ5w;-Mk{4Y1#MYtWg1w@z^tspP}?biYSD^qsf`YmS|R}glA1=4X%=X<G;M;YtZibAQMSWk+6Kz4irO1i)T&S`X01%Be3<FA45k*WYK<C`VuDHyNKs8T(Wud_B}pWtkYGy%6iCgY(YB3f$zvj9+S^G<tkY9TiD=q3D2SP&lD0~kK`p5u%E6UPp^SkMl{A*tX(-AKRHdw2Re0Nstk9_=Nwi67iyE?M(=e^F_l{U~?DChhlw@ksR*DLW$dHM)jEKmsA+-@mVl7h3B20};BGRI5Nn}$D%4pJP6r~X+Oo~a3Os3mVRvNUhR;Hm@uux>0ippggT9jd1Ygnurw#wL0+Kej_+cK~eHp(kADYj}9YGq+nwqs#i6|igzXj?X_n?kk{%%O@aR?MRshK;JIAl5apZLF1xRfO29NwzgbXpI#WjA~39L`8~<HE6VAv=mz!HK?*tv_+_+Yzd(aMxr*N&8Wh%l4>hqSW&5&Sw_{XNsLxxSSx0!B28)wMk7%g#BCc`sWcm8v5}i5DkRagMW~BKqZq9iqOwt<w3|_lSuJR>svy|1YX&kzY#I=@#F{j1V_38p!J}-Jjg1y4G)A_?wk&GKjk0YNY?d}MmNvzWqiQxyu~iZVB4n1LH4-xstWglf1iOr()lCgYSjN_ji)k8c27)%!5eA4XYfwf?)M-tqvI<=yF7ql0q%?RE4?+OZu|d2;6}IY~FwTnAL}@H*8K%azji9m{7d3Lm4P2{}HH&jwK^=~2;zp55MwW_bKqx^Pr4S-jL8T8RpsHOIVzH^Rn*xesG44zJY3^R?l57%eA2Cw5-`A2?Xd~UR?xh`+Uoue)N~jY9KzxV0B7s1(YqXWE4TjNdO{cinU84%jRbxK=<9mFcD&EIVu=CE+Vl`ogv{;n3Y}JgCNhobuDFVo9#TmD@!=k9wwroob$`z;|k<yK;HqRl`Rba3bYZJtz`0C1mRe~U5`I$X6U_M@q9*tCn'
        b'^5h*wP~gc}1G|v)_dm>#GcUKP^oFD9prOw0Kz-sczc;H8^u&K7$4xtcp_5ucRb%L-1=O5Q8%4P1w?yWimd)K7i1po`Dpp#1T)nh4;f7^~QP!mg*W#RazOd9Ul#W@#F(L>XHzXHQgFkIU9}bU4KWF2p8G{y7lk4Aq2=vSb&HsP%&lY-JMLz!_{Qh(O{`=97#r`w<Nyzq)DytvDAD8a>ifqF~q+yy*^t$zbUU{i8p^}=E%9}EUBsTQFzc*%rSFyWH(Njz+nQ87vbfaBmCT8=FT2huRDj23TjG9WRF{YX((9)5DiUmknv{FosNn>V7l8Zu#QAjq$V$&wYM$tjEYYf>ogwrEw5~5~O%%~(xOC({FGh@!XIlCKCsEtrsq@vJ82`1Hz6^v~Z(`^wOMm90DTGGQbC=kF*qS_-SixiqMS~MD&qN2zq(uuJf8jNZpj7n-TV%iF;{B3lksZA!!DAcAkjAilK>@yNJ%0(L~C$71pO&J!NW<XL(5TTn)B-CiJVoFJsks@xoxqv|_pwx{F#zmt!$pwfpje?k}GYKS2RLd4BF$tKFq}iCENR$AT5GqT%vPZeDYK<C=SkY09wHs*LM#ZtB!EBLB5QH)YrfnWNn*}hLkeQf?Bt%AuGMOCfyODwrRGOW;nxw><g0Z66wo#2tRx2xPtf02rWSb<|Y*lQjJ5_SlY^{kj$dUmm5=om<nF<Kl+ZNR($c&(pk(SdMWgy8~jaIRQt&I^8v|BR)7D~o7v1p36G*MPENkx*yY-><vmQ!ttD>ZD|NfN^gV{BEal*?>ZDmAoLS+<Q>jf+Ntjj<YwS}kHECW)+6C7`x8q#~?aMHWb6YZN81V@xe&D<vM5u2qUMN?T(aQ5GndnQao<ly;EV2fDq`-dh{X4C%2&HlS7;KQACU@&r6(UI-4pPe@N^N_snBaq0kaJ~9`=v;Dc}_sM2?ge+il6X%)R!p^cv)s$*ABtb<MDmE(?j8JKqqWNxX5m^Z}jjCjgLCdY1?T(FDO3{^+k1}Z*QG?l+qo|Ok`Tg<1eh&4~E3@0I_JMp!{Ww4F)D-@I{cAD*Kc24={RHfif7e|8T@<E%>s^Y#h^0glDbB=X6o^`X9joE56?<R1{wvd2n5Z_2O0r{O#<Xo1w%+@wgIT7i#-z#aTlQPT77*9U_VPXVlHM#*WGM<k(0rcrE+I-nlc7QXoyi4N=f1D@*RB1_rW-VfLMknp'
        b'PddLdYVn^7lSyE~mXoi%vryw-uI51z6huJ=C^4Fa7%I-IFYO9`+WvoZhH$^nmtu(-A@|m`*r(reM!)&SvwmOW^+Uz`m8_Tb{rb)WKTmSN=ktDqJ+7aVc$>)kKNECRS$;b@eoV>T`{-qSeKY#=U|1~TN|5a;Vf=PHgURTpV-qyPEhqH@q5Xx%<!;d`9=o$DQ#B)HG(kv_q{h*PRI<eg5wj~2VJL=^Hbk+sp+iJQn3A$3h_*vz5d%h(5@`&}bn2ejAgWT0x)Yko5k<UlBsChNRAjW%Wvs@N77Ec*HJP$#LX#TAn9*93YZj7<Wf?Zn7?jwlgi*0n8jXUKq^8og5k%W+8j8g<v8F1;p=L3%RFxI9ZM7J+8rn9B(i?0MP?HF>QEUdqwMjsmRBdcqS}j6M)U>kAN^MC6VJb>lAR3KZ5mvEe(Mm)b_iQF^2jkV^2@YHI3L#QO77UEhsWu3)jci)fl|ii=SuL=`QHrqvpeQXZ0k(!I0+EQJB%q}zSdm6dq{z}#%_*1|*(lpag)1tJAgbFaC9x_pVz7}Ki(^E}i&Hi&C15s+F}5P3MP?YKk}SlMTNx4<SjL7eMUb*ZkqW~mDKcpzB`IW-i$t3iO^8S>5s_rdZ3xm>#Tp{5meg$4wnY>gB$+g5HiXn=qb;E|Wib@QQ)6o;!z~I?ts5nxN=+FpQH>h~ux1l6StK&lq|sFwEm??}vYDE(S*a!x)w5PIfZDdh3dY476sFNjYAJ0Jjabb<(ruI)s3gW)Xl$ihR7+@)u}y;7jaY0`W|L}TF;vFbEsCbq8x-1<*;^9TjLjxAgHoEdD5logQ)ITPOKAgU$k{g9hNcXN3L2zPQb@@%N;acfHa5jn6%~z9V60@?*u^r;wvg5;4O&f6w${W^RBdcfRyNj5ZH#MWYD)&8lxEslwpBLD#>E>}%Ee@x>~z_W(yMbuv}{<7qP8{S(N|3{S~F!7*4st3poWxDr4;oG<Wihe!4w5;jdOERvQJ&Ba?@A}ENw|l$rz%+Ln$oGlSN5Irosg+Bx7r8$u^4(gl$UNlVz=q7P)l9V;f1ZlC>>G6{yv+SW{-n23E|>)u?9IbEZ-uA#7u4)SjFwO=A&hV_FPmvZWJdRD!J=3Y4V)g$k%p%pAMn+C*5pt#GkwO=6IWEQXnsX)8hzl!m0OR8X@a(td6!kfwuxuUJl4&v#b}F|Urgy)Es$gw29NREr|^%&Mrq'
        b'S{alRjGxVZ=|jFt(`bwJO2vZ3P#!dkB8}->sMJxWS>3laMzXQIM?NO$_nFb>a+r~n8ol>PBxo!aPqlQZF{Ie1omJau1wk`NCN(mQRBU4!h}sCSSfZ*+X)R*3!o^uwGMNx77L}1HR8drvW?LU_rYNd4L~9YY(OE54jjf`i8kja#F-?*wl-VUSMEAQ;Wo2yJD`G6AWYY~>Q&5(c1*+MUEi}b7Qxa0`mWSuN4?rq1EFYeCXA*KIG)Vif3NzCo`^qS=L;@$akx+l1ch@gJZ6W-`tXPz#rKElA3rkTIPon+1852k4w-QS-(X`jT*JTu@v{;ktxHgL@P@DDZyhbT<u3|}KY^OhODvEI^TF{b=P@cI#?F$g(NPbKxD63c%hrjz^d94ciPhF-;fmQvwA8VM@!!XdAq*^Tu5nkZ-@ezQFpwn!+FPjds$jU^@R%*p!ifXLYk1XU@ljMG;XQ<Q_vYS8Na@$1GD-X6g6<YV#NwhxyZt_5iDTvrA2tEeXQ6c@#Vw3Y}QkU;&jnww!{b%cYAaDoXz^Vv{pV9}|hri|LIDgj7BQ*<60aT4L#Ad=pHk6x25>qIplSxdZGGtL&K}Dp*)+<Gs6ip383>0d=9oCG~XroYuN)4$QsIt=7Hq&i<wOt}hWfp@N*r||GY8a;0q^dSeqBWW%i_x7>s$Gx+Kz#Mf(loG9g=Wnm+}*2IHEmF8NJg5XQmV`)Hl$h_3REP}TlFslw6OyRVRV}sX!m5OqEFgz6(r@R_Pf`1(91JWiUF+|qcKIYYD$uWYN9b{)fP6>HngNvLA4tdj8;iCi$z;yHrlpiM687+l-nd$phE^}rj<0<i&0i0OIRw1jT)m?#ab%HtW4C+B&FwFj0-FUGLlPU2vr!PSlY(eqO5FMiqJ+3SkYJ}Q6*w!39*V{8rs3Ftwy$uMz+be#>U%5v{e?7BWz0`u@z}8MXZ?AV@AnlRgF<=L~Ti;#*0eIp;?(&*;$1Gn`&UD#uCO*+Z3%$t7^?zLYa!#H8wJ_nyA?<kwa};H8Cxvq*mJnu~fFLtM3H3$tcFEh{Z;=v7*?mm9u3VR$!)~vW=LmlGz5+X;#qMZERnjrEw}TpsQ%LYBnN^N0)bx5Bc8Wg=7M<D#eizVha164JVr;{)<Q{4HYQR6sXdpLbXaiK_-BSLV#+UDA;V3ZL})2g(k~J(P=g9b6Uko8x@Ofe`(!WM5Ra#CW?z#t+I^O'
        b'n`ep1vexM00c2GmD0@Jllk8;<d(YBu^xuCT@1sF5i85lDP$4r?Muec4mMEFEQEFvlQ!5Qy1z@8qYQ(lA#I_OBlG?K=O3h4D2CcO+wylXaCaEH$MNy1YL<XwCtXiWQs~I-f15vi4ZAolc+BI1tW*Ll#Xa#9fklP?c!G6*YP2?4%NJTyU^E{URaof(wqQmVD=|&>$qQ|Z{u|bF^X3b-I?zJ+-6&l5x4JlG;22GmERU>}8aS);=il9k^zgTpK_x@s#_2=h}8}oyRKBaKNR6$An!=<2+j)(T`5D`Nq6rl%aC_>DXL`pQ$ME-l1o_4%#ff=WZwx)AeuPe9gxf&9`a-L;Kq4qMW+EES+v#lTK-2NG_q^K-bN1uEYGeqHK{Zgm8X`I~dmHBp%r$;05%;-&pB}}%>`I~lY4Jg=TV`9ZDCA+yO!@H!6B!WtYQdDReXi~CBYxOSEF~9TYyfm5$h)Ok4sKza<rj135M#&p!N@W<eM$EBfvSGi@)znKHC}}mLMxv1>k+hLUO>BT$6{w2TXslSZ6()_UG>I0*wj(AnWYWy7ie+V^6|qvFD6M5Esg^XDO_H-VlFT--swlRjW@y_*QMM~4!L2cv#Rk?U8Y)eS#xiYd8&(Nbu-Q#vY$n2Nn+X)G#;vlmWV2~%0XESZ#wjQ^+BJ<^X$&E@no}ynAljK^%%C-;P*76VWR;n#Eh&^XQiBz-M%AgXt%jD^Qz=!7$`c!F0a&YRCe%ivuOBkc)(;A3zJ9xb1|(8~li9UzzU@&(8WByHl9V-~Q&d<;qhiV{`EHDwR*^Qs4HE|1EgNEuvPpu<Xx2tXqN$}8%+?7Fsv#pWCT28=5iwegsRL~lTG+L=HmMsHgA_F#e!0lREd-K<Aw>}&nyUqpOj#q&-9!m8FsW3Th?pDpcEuJM0iz)k7|dAHDoDdtCR#$Nl-Wa8S{XlCK*~W9#6?Wdkt%E2uG9%df`&8tTHIvNx1HL?OA&@Boz~!4|Gm2bCRvgsO=ChNk)bw?2HG?UNvlXnMpFvJvuh?+%^;&z+S1m_!iUc3Y>OhXki|q&NNxJ-sMu!0Sc)>felOSi_w7ZEFw#*bl30>Vn6fk^ku0MqQDaIUZPR4h4I=%!cG{zBT4KQ^mYE^+<Yrh&qAZX_sJ1qwGEFlKMv_tuQMQ6M#-Q3ZB21!!(^V4H7NG?xHWMYLn>CbL#icZAixN?zTSQTa(5x#qD^`{i'
        b'qFW@|TNRUOmeCtPNv*XbWo=AWP$;IO3N})i{D$Oa%4XKIOxsg3ku7iPZf%I#$VgdCf@q&I86ZenifC4;p?S$Q5w()hqh^*!+x>qXZxLfCp`s|(Gfcx1QVPweHBlyIYSbbrsNWLZA&IdN%FpR-#ZsGJ>#k_1SvCoUikG)0G^ouK`|Zgzp@N7cS)vJ+Wd{3l3rUDbiXssVl_8Qzl7=_mU1mfiC6Y8t@3#`m)UJ|~Skhv?*EE|&@V7K${r!1)1d=GC+clFaENmN6QKV6*#G5llEKxBFWUC@tRMJ{WHI$8w8Z4IBqfxb^QLT!>j8=>o#?~~ItZh*i#!9iMv{=Q98q`#1sY#n?%_Cx)S`~>1mA0adO^{`_Ov0H)O%iO<&7~q}vYKUMS{Ki4$+lS8G@(T%OEzgU*K#e3Cc`vSO<+MOB}|I{`L^MTQpsgRu-MRQnraCnW@w=((pwoeF>NKHuX5^CNTu}bM9i}n_}54TkQ$3J-wTBmjFlM1s49(;Oa67xhQ&rTm9mXPRw=et*j6=?TlsdD#HOJ(nTSZV6ii6bZHoypHUmuAG?AesqAXbmic3if0w~OyAxkL<N<^WyO^DSN)J0^iLS)EfF$UPSN;C;JG@~IFEAZX<b5SyhBWXs-vo#YFG)qilF=W7JE3-oeQyC(pu_b8Qh{VmKN9+3P@_v2ykkNxtsYHU6nN2eaGKHjLWVBIMNToE`W6s@^Kwyl?5RvCsLpAig^LCX%8pKf)NG1uHsTp0|Z8J(riz7)5{C7weXi99EF#(km4JGTf!cx(_cIcr@#*{?_+9rZZH2rr)DT77@GNx2wDMo$u*qV|QZI~FehI(<xcIhET=G@J@t|i@eL}e`jnGAE08w^Y)K`@dL5=KD~i4-g<Nse-p8K9UXjKPvb#n2)y0>tQ=OaGYBrNJQ*XxJGv%M8?(lG4BrqFpOYN-;zl3{RPHrL2mv`EHf-KaCFJ$|9mDiV>K|YIj?cEMeWNq6wiS7Sd9Lm@^`wj8P9jdQ*VXh3{z=m%=&|%Qno}nlj2D#ZgF<rc$OQD+@3EZP=J9OkC-bq-|dc=45S6B1qn{Vi(*Y<e<_}ixNylqRgp?rRSbkfRqu48fKX)dUg28sk*~o?p%$C9GDbdvgt`gL5iSjQX?G1y*nf#f+{q|3#PicZhxJ0%tInEWQnF_Ed*#0sKt8icB5qhL(548IE6uCfW{u&=FA1TRE4jG'
        b'^H2V@%OQr1Ha@j0PKc{Rznr>CBqk+-VXG!&rBQ6t6lfzdB1(Q;l1y9Ww!0~R@!CT&14(4kXZ|-NN@{A9uLJ&mOn7)q)l?42mX@$$(;6uy7!g9nYAD5_q^7oF3WAGZpbDZbjiyG)a?V*Piz{nWCdjdr)tYFw4JBx3rL2*rW}3w#B}uWeV@4YqO=K+=`gF_HIc!@+iJFXS5*ssXNk-I?m{7$6iZ;sBqSj>+O^Hdfc;yuu#)}fcFhMgD5cbNY08)uY5EesV){3IklTD4CIy8+6P<a4x2!8TuN_VD%_*%SIla+2(#w!L0#87HY`R=Xp-E-3ODnV6EK}YvINW3KIJzdx~if~blAW#a)Mt0Cu3DU}WOU3T$=H%9=9PJUM%7~N;EtILFZIP5xi9(iG(Ts#sNl9iSDU(SxA)`f!gp*1zGZAY;CYF>&3ki}a14|E0)uCiHwki1<UneY~7MguX?nTugNHSjT>d{-4xY|mj149ea8UjS6m5Nq|ibWFGlqSit$)%zZNMvOeEmJi$VzwAVp~hJ<$r>*1Eo#iYIf_W77t?WzG?dXymFaZNX(Wk6&_>$Cm5M1A?#F7A-tQBnX|b`i%0>)m#zKrrG)ALTmXf4dH4urUQ&==&OBl&QElrfH%GlH*n3R-A8j7<ljIpRTwzY!RR$1>l`i{R7wo6nNnG;Ng6iSMXwo(>tC(PjkOi4;MF|lZ(WXPlxRL$MQ!c@~nD9i#xLdqIL6t9KROc5rQXrRMllT8&SL}`ViP?nP#Mp7okWXXXt3NuWxQcxk1)SF0?7}WzKV_OL=6_nP7h(y)4(uB)q5mc6wZH==q%*bfX641&pz`==8Xvz|-lL{?SYYL=d(P*}2l%ygW(#4e%R@jY;MJYzLi)~R>j26;MB+Q7+G^C|!`0f&tWTa6IO&9@~Qb@vvNRnAZZ7N2S6-Efi7^5QAEhQB7+g0hxPUsZ?twnah3X@if$}p-SiNrf5Bu!9NyPS1RMXXdrVG@%{<4zXEb;nq{h(^dE5lq<xshW%!hI+wK33;*R7X(ww!_E_83T+jmNRTOwYB8wTr4@*&B$(D@%GPD5i$>I1#<MAmmL{abEk@Xi(n`gmtw@!pyl*Fvw!&j=Hrb@6Ehff7HnNgxOl^cQwn(dDkeOJqRT!*BHKM4ku~mrLHpbNvttCc_Y?TqTCXEqDR6`KNf|P<K6w^(OkkEz%rKn{pN<t+I7-wTg'
        b'Sf*@(MwpBxV{VrysZwlK8KyQZS+y})TPbayV>vT#HI9Oe&D)jCC7Cv%vYC~e5~wRC*u`vEBWo0G5uyqxWfHQbDhf@ROESo6mL|0<$i<RO)th2Pvsi^~GHU}XVv1>~R8nIWn@JYS6lF7QlVXjNDWKX)#cUyrMHbgKy9NYOQ)!zTX3Z>XP!k}u%@om*s*SQ^5g6JgKxIggSxf>6V+g62JY?cKdABvOqGc(libM&iH6;<WMU6!m+KsUqvTa$LY!*$4BWYr^krgIWX2goKVoe($Ol_dGCe&&zilau^k*sPhh}vTm){818n>NWJ(=kb?+a!^#MOr|kTV#~fq(z9W8)O>QC1R+dTEW)kVi8h`#Z)n{R8vDln<=Kzw5Y;`W~{=owx-l<6|rrMTT3HgMB7DJ+Z$Fb8nvTJ4GT%OOChy{nW-aGHKdRfG_;CQGK(o_u?T8qMlA+0N?<9K3YJ=ATO@2l3rR_AY>jz$HliYwnnGk@Gedm4EU3oDSxGgU5Xze~Qf%Gaq_rg#1sO=AB>XthBNj_0#LESZi%}6^DFYRanWDxdq@rd@q@s-^k#CjLF71<<WwW~MVWSxc$r4d1q|kt3ge+^}-0V$7M$~3hBoM<%kx0>t86?t1#La}#Nu@@M6vAlOk(w$oW?kILOs1E4<>dsN>}bj;%y#pV*Kl<E^Lv!j6i0=sM5;o8Lx@!A<`J2yWZIln42jksCzd_#G???adk066EOb;s5VVB=Q+cx^J&-zie!H6r7p}q3NwWOx?1`xWgZ^MNEW}7MN))P%ZL8}Dy9I3qty>1wO>LW72Gv=l*^ErF7RcCD^Hoc+TPn5@u_-~47^5@GZHHO5ep@$23fpBehRVjuV;yItprJZIXov=t(1KE^CWNG-fbvZpvS|lLjcaX_2Vv9lJh}vkT434Gv><sZx}X-2f|*8;N~8y5Uoc&&n?TkrsM%Gf)uU8u%&Rk4v5FGaW*ZHb)iXmi6J(8zrHxHV8!50>6vn31#b(M@SE$~>(dM?Mi#BSCCXCWDq@p0ODY3TiI@`rm8Z|P*Q(-Kd8*QS@)kaX!RFs<3YBq|aV@5QBSVUyX6GU3kXjUsTYQU`089_lbYBd@)nMq`$Xc}WiF{rX@XslSMD60mH$SR8)GBZ-CD8aF|$rg#CiAJEw0i?7=jYU&1RGKmtq||89S_rEZh_<$bsMHk8RzRkfOhsi4MPjl^VG_j{hRDK9'
        b'QfQP(0-H%DWek}Rvk{GjHo9$ct#fTrQG^{Tv>FplAVCvSQqmO>Mz%^Vv9{RAG%FArCfKPp3AHm(rSD<Tt%R#GS+6@cS*WBb5ot<Qsz#J5A=t}XL~6#>6eh;SjFhICt&%{+YBr2jwn{QlQw(jSO3Ag7lB`(7Yb6ZDu`_7{Qkse&hLje?Ad_2aqD`_pjnT4-4x5RiV?!WKq_w3s+R3(%3eAN!F<G&w8C1b*8&*-Z7?F*oh?_NL6x&N;wrWwUR!bXM4U<_-k(F9xX-%so6(OXJuwbi6s>a(vVj_(e#gk(j8q`r0nI$F&wNY&$qAb!eBQb1%!4_*9Rk3VsY--vX4V2qr*rRHxR?;n|*(nH!B8>nMq>!ZrM6{H&lu!J^{vmonX%dtv0+x}6QKV=o6IRC9+fW8Vsk0Pg1XD#s$$M^Kf{pUFw+*8JSkPN)im0tdCTTKlZLn-u&@{p#lx#*&#fxp?=nwCbyH%}Jwv}vAu%_10w3f=2v_{bz6K#swBUZvjR*_hdLKem-P|#yc#x#~;XwhsM#hFwktU;?YGSpTKSv9nYSc_4xmMj*+TT!AkRhf$=8j{$sX(&S4esgYHWeUPtnzb^56{N;C4YsCjXwj{#Rb<;3td$Y9Ca4Xhn$nr1*=kR0-B}o*Ns`%3wkeELQiW#N+ALAAwk%Z`)~r>i*0mH-uof-08A)0VZ56iBtQ2iDvRYxRRiZY=sMZruq?So2WKpe)Q6`pIG)1YYsM?C4MwYOqiZV!)nV4k=M#eM-W~6EsOen#Y&6>>`8I>5+CZaX5g$oubHZ;iEEsZk1n~}0c+BVRe6hfBL7N$}fv1=kq7EH>q88Jzy+X)1Z9UEz8Eha5R8c33gilR*vZH)+Q!V*bM7{O2#1(ej0V#d+3GKOg^l7>TK%0Y&a7FtScC9O<|&5Wv&tZa%AqSY3*i(rkZDzR*B8nkGwq||M;G=|2(pkpA4A}VYY*r|reQH^6%l2mM%l*UmKK~$I+(QL~lDUGa~oTe~oFxvzgVM(-`8jDmM*HTCp2BT=CX=xNNQL(i$qR#Dbts6$8QCTslqN2&8QAMJ$uvW&{+eWpFl|^E~qZ?SM6Ij~}H;vdKL`7t@n(p0Xi8P^N%&bwSQiLTXZH-uqMXVH9*n%yJ(W2HPSt3A#YATBoV$o=%*oZ8VqeN*a!COTZ(P-3GiZqZCMrDf@O=2j6LTIGev}(q%8d8FYv0~A('
        b'XrR?GEg>Zq6sXixmNNrpm6EC}8)(pKv9wVd(qT=oQ4&nWM!=ZWizZE`QEiG%L8?h2O-W-IgoxTetwCxi$*qk=v5<^yCfS-vHrkD-*o$J5L9t^}8lu}8!#2QKEi)Q4YONblsx7S=wl>6SHpy7pD@L})(S&BmAeyN(TG1A)rZ8$YEf~RrQAK2;HZe_Rgl1VJmdb_$W@9iSWi^quO-x%DGLTG@S!k%EQHZEOiiEL&vIx~ijB1l?lw!rUXi-`qEL36&q#(tVN@S!MiouvsXo`(R8x%{oa;Pw6LQEy0BN&)cQ!JLWQzVNvQ8Q5?qb6ldCpu!np$ZJmpePBJjI>xvlPwb3D$6ScsL{2VtQOd{qGha9R7j}P79^}$nGLbAR*5%7aVpSKQp__5P%QySWHpLPFjSe76G=7z%Q7*sQG+l_O2}0dnnJ(^#baw0*w)4}RBe+Kr7JT{GLjNgL%Q80$zyC8Vlqb3SYevTnTd*MW@V|GjV0&e{e5}!@qB*!>K+4QC#f@1L?jV3luL=D3q>?X*lxDlWnruq+A2!KQK-qbqi9W7wTg|Y3qhhPnl)kKX6qHQjkOq6D#--QZ55+hX2g+38AT-tY*b)_NShRv#xYT-l&zU<6{{L7RU1aBVU|IVvSJD~A&N?qYKo}F(Ugd&D5<7J6stwCv5_Wi36iMPNf1`WL{wA}XxOH$SgdL_EVc^9D^mpxS+QB9)xGXDD2Ym>227L0S23uf(X?Z0n$Vk5BU_Xh61OpG<ub`e*GanU5hX>NEkbQFr4qr2sRTu31*%Obky1u5NJW7xV<yq0)L1qwk)+xxG(`qYjA<z~izd@Zwg`yZM#WH4Y;7h=3K9!OBWxNp!f2t4VAw2^3KK??dEG>_1tdXZEiBY%LP|-JXb>7rv8F`S8Kou-%Iwf+v1zFpWkQllY$j&k3$m38GZI9hrkP6?X^9z(l1NHsR7ADshbKiz3@H&TH60Eqr6j2(iGtWuZ3g>$JomU2g4XXj;?+{3$+vdtm<cK8a+EU4%G#BoZzRJoOcgh+pEe8GI9YkeXgxR|8Q#05z$FOpGJ3R~<seao86ynt8k1OzgL9HXAt?{J9Wf2&(?Jwz@6SB-WRqe;KU1QawJ)6P)x6T$xj|Uk3l@!{Xt5~;4dQGaWLQcnO%)a_Z5qt2qS0j3!$ne2SlKlLG)87JYAuAZR7{G>7E>igV2zt-q{+1wV1SsJWl5BQ'
        b'EdW8Zvk|DkOfgB6Mk-mU@4mdcN;D}|X=RH`7Sm+GH3=jjf(Rq0blv~N<U<YTcSH~Ioyh$A=bO_hN;WGEs|7JzW}zU|C`f9`G?=!qn?hF6O`8p*n#C!k!XR1#vr1INY-<=Ti6E-bQB@JN$g*t2+K7a$sg*{fXvvBaD+b9{jYfzy35bfZZLE?TNo<<2Xxf6PqZ%m1Vv39~u|-j~3{kXLwu&tkMz)O@+KOs6QH2F%W~^!nV3QQvZz8tas?C%Nrc`WER>fiiOe_q+u|sH8V%3XgXq3d;Bw+~>$wjsWq9AC-(=~#FD99!x7}5}Eg*J(I8<9gvnkbE<Mx$d`)~HNm!32sLETka9jLiX3X0{7PhDfN^ENw}F5gI^C7L?lBHBoJ##A{-z+BK-wjBTob)fOujHAdL2wkp;&YAsN08p&v~X_$yY#c2{X6&j5OMoF|-qC*=IMMbR}H5*nbTDB`Nt%_i!v4c!%Ho<0AH3=5B$VD2U*xHRzvNKrIHL<id(IF;+iZ*Ett4z$;lo@E*3rJdm%4<y8C`)MDXtW6<Bml{cwH7I;tkTSC1#G5PD>Q1sl1-^L#@MiJ6k25_w$fTnSjACj2^7>*3MrMSB*>PQN|2C@B3Q(s7D_b~Qe$Y-HKHR?qY)BP6q^*n#LT9_vo%GUT9|^G(>6w0BVwr0QED+vM9~yzs$^DDlqrR&Ns^NpWj4mhVw94zRutJ-BHLCh8DfS+Y>e3?(QSz>CMc6pvKB}Tl1!2mjV6f_K+?z~P-!$+)`>A|MG<X;jf$f{Mu@bSt*9i_ZIn<eZAD2&N+Tr$BWRLJjkKaAB9s=1HL00kNllv6+X&bYqZT$rD58x~r7~C|lWi8GX+{uQ!HuIuT8*q5MUpIRn251$V_2+NBVwj#v9Va%HnMDLj9O@ou|iZWG_;f&BsCQ&qJ%bOX-z8_h?;{*wG<I1N)3T6qQxbM%?mP;jTDi#lBGn=HcFESl+iM56wQiBXtZS}F$Ec+v1rgthEYZ^8cbBlGzdt;Nn%lkHcceTX`-Y|NV1mE3P2GSnP|m`!H|@yBU3evCZLLoXxSoWT4+)$Bu0xBq_Z}gF^o|t3Mfcnretgz5>#4^ttqV-u!WcwHKNjDOKCJ}q@cwmvM9r3jB2HkCdS1H6E=!U5R_z$ieRP*DN8abAsIn!fso2FB4Pr{BQ^$FRuf806jelMC`%=?MG_dx7?F^&QxugmBG)Ti'
        b'AjWBpcU+rl0)ntpFpFlPSYukr7}Qi0YSdN@5k;UO5>ONwYY_&ZX4^%vQdtbrnQDzdmKHMB2-z5@#4w1_i~<1EXxb@)6^*g8O(Z6gj79+ghL~8iXktdT4W!i(29maj)+#8h7}2XlQ!Q4C(i<TVNeW>}O-8FCV_G(isy0%MSdeN=3`H8>J;l9FXx31vy6W7cB*C>5)S8kZ3k=0Hl%Wa(GeT?;6vWY^8)=a+2*hm4OBJNE8v-?^Ga(a9idnH4iqV9mHfG6UQZa!`G+06Js^v8jLdzMHp&_t|vYH9y+$xnA$_M}b<nU`6(=B4P1+ga7Qczk<Oo~iVQdvyMvL;fEH7q8@tc=M<NU@D#r6`DviDPDlGXy0;FRrg|k6*u@{Of5eQd%uwlLn%rBQ(mHAQovA3nN7(u`^84X)MYtkwl~uAi%PlN+{JECX!=DKr(EBX^LnV(IQN#45X5R!U!cZ3Mgg>)e}%<Akij8nr1~9#?fe|vnbYyOj?O#Qc`L*Ev#c`i6OGHYQaTqlx1d?+Cpa7ZKSr6(qamYwt}G4X$=XYStycGl~fZ<rJ&g;EHbqkvsN^S5jN9IvQrwPRFO2GjY26hq-C<25=|9MNvWc++Gd$C0%SuhR0*O<BWTiUGbpr$i71FQkl90E#!S-4kr0qlA!1C*GMP#>C~6aISldx(ty@q;h@W|#6wFK^jbago*sN<QOw>SWkxVGcRw*k4RVK=zV-i%jpU*l92s`IIQ6(zOjVMeLDos+PH5N*ZFtC)ASiq*sD*HWqdFultk(yft1k6cgDIiHusUpQtibhj4YeZ>c(ruNdsSMI>6&8|78L_b%kugy*M6oCFxb@-(5=1nVk3p@{hM97%jY35Xq=6rQf8O=tzSGAKjT8|w%CJPNu9mr^ntOQjoS9O^m3c3(_wdua?F{nn{<Z&mo$u!<cA9GazOpH~I(_axx49U2!_oWayj|NYSseZ{V)Bt@P?8cV6%t{hVw5QfV>N`bQi)OnDKuhDiZz9bgGrjvqfxdqXgj)Dl0<6SHpK&E+J&-gR@)Y>R>WA0qETozs5Ui-*w~9$HmGK?ttC;Y)S5M7#FAAJL1hZDwlS(m(L%JFVxva1GD{e#B1mdwhNZR%V_Ia}43!k++blyGN-PaX%vBo^qZ)5rtFnxVm{_cufw3h@#jwKBvke+3F^VD+NhLEw&f+LmpczUelSHK=kw|HzHj3Ibfh?j{'
        b'NT#Jf$DTaXN$rYECAsssd*<O&A@>ghm|=pN&hIh_NkgefVEXgW969Cn&CdhAy7QVH|5@3$uaBQ9=4qvrh_Z_kYsFr?<ZX&1lA18ano>o`Q4#pl3Qk^OU@Qkvq8V~mS<y+X5u;Hh6sjRxO^q>XQqhV6K|p=(d-J*8Sl^U6yCP+wQ?rfeaH>2t$$|*Oa%SxjafNBjINigWaA;$Qoon9Sk4IiGwuiWsErv2-0fQhciYGo{gRKEV*l)@j41rj!skH)_rWFyD?Avh36-h?On{1S7EkLmnnm$N$pKNG=DHxFxDWaodlBi6jM9FHD)U1m=Ly=a0t?KvIZfP;1NFY#(WsIcMOrngHC5Xv^sfnqGl!^mmUpIGgs-DA$ni;z*ij|?5k*SoJ3Ts4?D<7Wx`uq3rz3HH2due`p<Gx!CKCb%QWI1exp;OJw1bsGiZTH7@Z+!i{hA7dbC`g7%g(<Nhrp-*$G9gh|qzR_hqAL_*M8!5J$YM1kW}8bgn@t!tv6)E{7PL^L(l#bhTV__HX{ALPi()J$L_%iTh_)iC6x&6#MFy$^64@-;u_TRYCYH3aswuN-#ECS3YG%=`ttGXKV;aVZ3dN|}i%^?t#?)(SFd;=VR%#?IY*saFmc;=^qfxS!lGI|h#w{BdsWEF3Y-<#n3QY#0GzA+JV4G}eH5QP`gla}&F+`(emW)$L3ZrD$*_pJ1Y)MI~Dw4%Dl+aP4i$zAoQ5cO`3sFW&icO@(t&q)Gip65KQndk5v9ww&R*VHj7%`({q}oi)RBcge#wsIdsWz1|#hB7+iZ)9|D;AQnNfZ#nM5KvGiLs=yq@q|9LL@Sg6v`oHGG(aR14Wo^jTJ1JGzyVSq()ejr87+0O^`N{QzfJ}W|*ScYeiVCiL%yW5wWz&#aOhGTGC?HD;r6sV4|vmutvp=8zPaCqhyS-iIpK3&>D@26KRcx3ly<t6lE=piY22MW@w2GCN`k4wI!%njM$A5%{16b3Pw_9S^+g`Wo0(3twv~rHEO_1Y;9VDV`A8o6#<gPCZa7Gh{S?SGSLRHrAe}i8bGsB#)=J)+QAt%iit+5Z7C>EdD&@akaeb3jhU2{3lTKf){7fyG*Xt5!!`o55D`$N1}7RK$&71loS2ft)uh_fbB#?EiJM8S6_Z;siYaAe5ff@;WK?3*6d<T7izF1R!izS^w4#x*QM90$rBY<HQMOGMOqzpjQCc+{79&!l'
        b'1QwBEqe?|amTMN-SlToQmJAeQ8jVv{#9=L|VKgk#(rQaaBQY#mF=Jp8EY*oNqL7J^jIzlxK#e9{+oT9oQKJe4Fo?~iXeyH_mO@n}GZ{2dVxg6#jine!DKuLdq3Z3!VjR~oVzHAm<_3tzMtm89@hGg*DU2d1=}h-;e~syaDQJiqLXnNFmP#2TRIFtdptg*)Ay&vtlM=0M6qeE?qLL)h1!T)bZ5l1HwkpM-qNE#AO{#4c#cZQ$O@vWf7PdAtWGyL!Y+GQG%?S!vZJDGjs9IWV$i{{!w2NrblSyW41&E=OQlN?oh`?eSW!%iET7r~e#ycqFPzF?@3+1HaIEc9bu)5O^{Qi0`H;e`g5w=n*1`0*fNldKTFwq#hxv?mumdawrB<02kn3^tEM)~fD(|$XYiIX&dG(l7!*S<KSkoWI#(&=dykg+r?Hl|ZiEZRj>l*p3BjiO5uZ4w$v17a#MiyI}8Z-;HEG*g#Rwjq|<Efu3$H5eldO%WD0%!!iQ7AX>=X-HXU*3G1CBut1>WsH(ht&?mUMPicLX4Md5ZJ{-2*x3!NTUs{8iouE|YR0u-wT-J93u9X*iqx2dwl$>EZAr9krWm5d76`0GjfqN3ZH-$qXsFbrQL`#$gC<}|(xPNDX_HwSYLPZV0W_vfB_w4siX?`Oh}MdYvj{edqik$#pxA{<gGnN3sj@>tv1Dl0w9P|S8nIgx%!*A}Scq9<m5NM-rkI4nQE9eOks2*RRgjSul5AqFBp6Mo*ovbSjFe(zDB2-dj8=vgn8eF8Ye-R~(=Y+7Mv5YVENV4lW~D@$VH!;VV@8QICef)h5M@lPDl~>Mw91OWNl1x`D2gF9iYPIy8fmO0V<kjV8yRJd1e+xkQL<?=S}O&K5{)i(7A%^{MpQu~8phOY!Yu~Ir7vr(?aG@nvP2dwM#kD0n^9C&X03^m&7)+|ZA=p>v9_f&jMWxOgCt3rW@)jMtZZnL8qE?YV<ej?Qd3ck*{mxVfQ-c&#u!wT%S1Cw*(pjxO^upOC5XjDQH>F5Ei|bJqe8-@lTb5lW)Uf}ZHh64DWX_RjFc-P#RN+-P}s345@vw3mPH!Hc)6^L*IXvb_c@vv2%&^xje{DBFlq=j5*kxkG>`>|prFR3HH=z9ip3T&BN8<g0VG;2tSU&OZLzLeD~YO1(nA_(mCbcYY8YqvmlVj-kElcUI?6Z=WY2xtH5v+ADjH=8L^9NY'
        b'GX#gu!Ns5q_B}_DO%iEH+xT0IWi1k9u~A~uQf-S-tRRI&l-o8NWZD=cQKTsv6lkar(Ipu+nQD!!l^P>Of;FQ>sx3i?){|6_ETai9rdCq6*sZlGsw)*CFe?;nSgJN=jZ-2h(pv;tD6~Wd*o#DzRBW0}i723<EEyFhX|yf0R-#E6G-%CiC8{XdO-l%r%*fMaAtK2`Qc)XCV$rP{iyKi<sMy9bmZZvNl+z@pv67iE!D=)_Xhv&BS&cJBET)X6FqH^t5T+zp&}61EQ)x&dF%%-m(Xq8cA|;a=lLce=bw*`L7$GG?P^4O6@z)ZFAtFf(QeqZHvk{R+Gh+!wDM6A9iM26BDVC(zqipzgN?ELdtW~6_M9GatRvNa-C~8rpD=9{nkgX$8SWuG`qO^%=B8fJPV+6q@V?mKpC8VQiN?2rxF#^V!GMEyHV9FXPN`$5J*ET6lqXZg_6Ei6yYH3P}MU-ny$VR~m7?x?KGi8#KMP^}=B80>hCM^;YlQd{F#)2kG8iL8THq=#$ElnvTX4#aX8H6m1qD+cOFj7QmB_swKn*_>L5hO$v2%r%#!BWXIZBb)ZFlq==DmKbWNJi48*-$3Z${B>1f6lnjq78_}qiD)u6DAOgGSXuZijlDtL5yuiDGD-3YXumfqBR>##iK+UNuo<KiZ(XHn5s;gnrjp$m}o$NmcFdIDAqKB>o+8_U}8a{$+u@oQ7ml~ENvAei!{hXLnc!U$u&mNe67o9+a<G86_tbaY&vEuNEL;w9^$(dW~!SNTT5wL#wsftNmd$3nT>44mTY-2&RLa=6;>r0W@bp3n1mzGJFLzmG%~X~!m%kR+fhxZb95<WvPLPB7}{jSnrNu*<bs-3Qlzk7)agMMqc+|ygq>}hu$6Y!NOl)$HkDO&C|gmnw1sU-m9p5H)0XK}YSLC_){VBYgo{Zgs>EY#YiQ9@WYQSgXl)d1l~yBFTB5{}wMDhH4W?-8mTvxbW_7hF8Cy0{s8(u~9@t8xqG~6s1s%Sv&f4#nobdbYc4>NDMNKG>iH(mV1=vh!Fq9N6Xn#@Bm9QikAgmc%DYmR-HVsVF*;uW%Wo<&kWkXpe+SbrEidULfNH(n!DU&I0j^fg6mfLS_ZMh}2M4FPuK<Lqpi6UA=*)S6&5MEkgf%hSyp&0D{BnS)8EK98<V{K7N2C5~NOX^V4jUuXf7<*_EiWEC$MYS<4BK+)jg%`H|t+$r4'
        b'TV__Z8*53jDMrPTs2N)NYPxDLnA3gr(2*rI`*&?qD;C)qv=TyXCNz-=i3VYn7E4X2Ofe;ugjTVPSvKBv#jwPr@yk$QDUyaXY-34`sRl7up{`MlA!JP0Y?g?#A|#u;l+COZSh8#>sFsxaZ?8Ie-K-mzrRE}x*LiikYJr+cX$Z_ltX6E&JFZB^#@W+$DK8q_vqZ8~no}DQMWdCwemiazjA>&mrjt?|olP1;6p;{Kn{K74VYZeK%#5D8>0y!-mdB^*<3X`W44}zWYkF&%kl3jt3QHIb0i{h)>qr!iR=HF)jV+?6=L-k6rAUe*ozN~YScRcQ6umB9Vr62&XUbxswdKBPht20WemnTWf(%6>hvAhzB%ZS0Ubl1QCya-hY3B8SiZa?L%xrM_(`Lj+|Bb|`uHU82O%jnQG6?^F``%66{rPs;V+HtJsYZ(-6vnJo*YAHld23QndB`aK)*Y6)xs;_eYB7^&%_#(hAHUyoR6z+sq!kD=*$949)|4M82jvN={Bzs8B<6Q_21p|qhPD@B`(8=Wd=mh%L1KhfrkPQxBU%(-m^86M(u|{g?%FB}%B*T?h*!6H2Q8Ay`*d9H!oOC@6a@rfhtum8Zb)37GI=&=UsMWnKTp-B5Z@?cOVl!p?$3-pA6~bn7M?iFtcgaSEnutjorFmjP5xkc2C8af`}buOk8CK&3JA!<x*o`DPkkz4(HUS__tz<9<=eEH4HS&U2~;L6>B=fLlsxOKY$gSj9V+EUNi<RycT;=rR8*UPw%oBA#f=R=g?4Z8yBgRDB@$8~{=cs`xA*be;F?VoXt72qESNPcF_O_hu&BkLku&eL(j<mdVv`bbxqEWkeYlzHuFXZ$)6S_iV$ofb5=2bJLNCKtN~nk|QARNkLa;(|Z_UT`=JF3JsHOr+6(|Nh#)he2yoXqG+<y|DYyCG_A!w3m1od}a-S)dp5k`?l(|GBPjlH^?PZ+_n#10~gkGa&JFRxruey_-I><7-KVyFs>5n=kFD2KE9^?q}VpVa(!+1_<IY+suFXA|DvJ^IP*AB{i9(*LI?uI>49RHo2c8EuP31*L^HlD^k^o1}~M^s!Yf-5U?-4g>Xc#@XApXI=oCVVN^egcX9u9%vR%g|r0h@bk_e={S6Se>5kiN#ZKg+Q~9*{mb*iLol@A$uc#6-s-@{6&6n@U&9NjRYgEz$imRRb*2z!bg>i=KODy==*~W4Ku}k+'
        b'vIk2+`Z1{{O&z}5ze&U0hT(tba14mj-<-qu=<E)J_0bV0%{NJT-GvwHP+)??BDJ88+kWlne|bpqQXj`Yu=UwB6S=#}ZQ+=Ie_1z$JP_=_Q1~C6lMmH8&A;aHJ-zRThR10Kg)OA%nr;ji(Q1CFJdQJ|mS4zF$1eK)PE*zM3*dcopA+~#P&>*We_jVPFE6`H8iJ7$EP{Y3Z_Fx1GTCgfSbtCNK6~6mRzXBXJf#wpsrYt0ZPod=?-CvB<)C;d!th#58Q`vM)!*NCeiMw3l=Qo;4v;s0S0bG^-%~K_%e5hM|GFCoSF|}1S40n@<^p^Y{O)O_Q0q;l1VIr?X@FG2M-_(F8KT6NG+JM63a;_kih!(Qq$CIYay8?$%+MM{L`f2~AKr9F>jqD`++X*{ov1!E83V=`nvx$AP&ksGi!&Or1{AW7P_ba3;X~?}7*yQAb=~2Pq8)>IoCMSq6f{M$Xkt)p*t`7J3i6*B(?ydqo>`eZv?q)O0b%$|?uW$KGhs@Fb-~+V6xLL1iDJ~J@#Y#1qfN>|1i<;Unf`yBhKn8z2O7ow+GPqS*{{CYBNZT^o_y?+`b+q=im-``@%r3F5q}xVPvbv#L=qI=t^K6q2xyStqYtMO^K2%e$NfJw{Nz3<zIyF5U&EhW(OA-KXo&kjr~LPldU(z-f`K(B>5vcFO+pbLsc=9gC{Q=^gYzf;;PCp*FDXBBl$k`C<GQgsx_#}~j7dr+Z`;51dH$D1d~`m#_*Lk}{u`b5*M0i({hUc+5=#V#iAS8^W=|<rO=x6>OsmRkjN(J|%Y`I@k%)8rC=kRKs0CpD{;<KDZniQAfUZz0Ju;0O8|9t#=M0s8mkTDgiv&a<C}3r4J<@2e=_&%AcVW8#Xn#bS3P_qAzw4YzSCD(}tIM3@Hig~O6CmE2_;{o1xXgO%kTlR0Ch5B*kr7k}zparHf9I`&BN2=0*s*(+`T6zXvl)_X6(vZKM3?ruX%xnb<14b;_1svb2%`p3KdI<Q{q-&gq_wk9k*Q1M?Ut>SPUE&7b#hUoWY{d0HW{T9mubsHQg!O`O+2>4l}MW!k|qR-Mp8>PrBce-5{I)6f`r;JwkpQas~c2SirmiikkJ%K(N9B(4u?ccQlkFXHSpZCO?z$3OH4#)#?+x**9=Of7BZu25mFSAXLnOsD@mx0v}(jblXF_vHE7zi4Hbqn3N}iUF{swD6&o8;Rfw@x+dbh?'
        b'(yF0d27;D`fN3U?DU&EhvW>D@hJq4H0R^yD+Q)g~FBH;6B+Q+Z6G}9pLWI;Iq+I0Hn-k}B(NaM}6`*D*OWResv10wZt%@o#Q5iJDG_5Pf`*^-xxzw;KYZF4%HJVDs!ai()5GYcsNT6TMfsefWx={O*UwgPs2+%1_1i?X3QCn}w?WEB^F55lsN|@Bk&d$>rMp3I6tm(Hxg{2=Q145>Z1XU9O=FR4%bR|;F!P(vOyd^pq{xOO2HgVT%k*S$mC?&O4N{XLdYpNARre+w;BBawPG+IhA1e<Kpm?{xzsx)Mi5>b?9*&h3HT)SggG|OW~)Ed%7CdCy&2?--JB$-NDi*@nacv++>2@_0Ns7*$xG+ozLzIwW%ESZL4lraiVQ*lI_Nw$kgtU*9h9Z6UtxKs7EC}J0_MlEG5QfnHSlWI-2WTMtfY9+B1TU4_VwAvD_gp16PvK^%>YSR_A*|LCT8z{nqHDfC?B&^ugf+A{(vaw-m(-PW)r894_TgoKL+b}ee$(t~$AU49b+8L1+kX2%!0J~k1ywG+<u&tFQ$s)T^PSA~_DtT%S(JXCh#f?cZ6(*u3t*dC&MGA(%MoQaLOei+2)XJ<gD;bK+*+M}kZIxPD%V?TL8jZ3>iKVM5lC6fVnnh;YY77(_O|Uhs@VJ=P+Ksc%&sT{ClS(NQB+;$i%-bbZ8ygiGz*^Ost7w&5Dk+<6Bv5H=)WMa5YPO^mvQpWsK(<86v|BR8R?u4-gG6bSnM`FfYG&9`A(=|eN^M(Vt7^<+QH+X8$ueR_Qq*d+YXG6Y+Gh60lQSzBnzI<zm9bkX8zE~-Z4#?kmeB^rw#gext4!Nqwh>yw*;Q(6%Y6Its=QX)L}~~OMlD4qGZPow>9tv!jawUSSes&-WoA<~FvVkHOIVi5*_Nq=D=RZ7Je{hGB4nAXW+=^+VoPIKwo1{o6%>&clp=-|BQ-^|ZEcOTS`2Jhgeug9j8ssS7>sNhDmKQ(*tBS(gA`j5XrpA?B}|J5MEdKbrqxMHVJ(za&5GL!&5AN=%+<9MB-X5k*2SR8C^A{A0;;hl!dX>~Mik9VQP$1TSki49SfWKF5iv&ENQp_BkjiQ!M5H23gqu<(C<JLCCdwHUz+~2$2&5EbiYbLbr7XTXb7ZL6DKTPG#_Xsm-61<jvk-Nq*;T9?7_nBAlTrz!St>}in{91uHb9#swv>}-4Pi>Q6<Y;UX(f1A-3-bp'
        b'w#7=BsjD<dG$<Xgict_ytV2q+ZA}bC2AW}-$ta2~|2Jle)vb-1j5bh4)!@0IC`h6jZ;tJ1Hl=&+YY=13xk#j|`|GHYDrkZm)4le(X`JN38Cw<A-BhqCH08)BOZw}cEnH-wnUNr}!h2uRW(?k&Q!x}q2m=H+Z*P|O?^C*^pvHjKGEo{e&2cyPIk1##{BlR9WPuHnefMkecO+(PRHf*;VcQ;BB`BbXHU6$4h~a=(9>_}R{+ox<sjEtKo#L=!58HOYxxl-oVJz=F$-gaBO2}26yRuDWHYu-%UENUu5Rzy$lNvv=$Je7B66{3is$(Sn`>>V1I^9JB6&{xsO4ck<e0|dmz8a4^-j6zFs6N{B$%7^McA0A>6(oZqGHhmsW|~ERkJpy|{H_}xw||~)lKxzuhZ;;sQX)obEX=0bDwNvAwnzgMx7yb<3WyfbMVg!W&DkxelW7HIB_aE4P_$IS(x>lcQX*vY$j$vY-q@qcbFoO0iEsDkV$3iG#e^ibvReH2O4~Ck4W_orei%!!7RJb?!(}#G5p0!gp|z%FMWWjVq`{byn{2kyir9%;Y_*6Dm9naAfm;U9Nw6CbYf)rOS|YI0#?gdGO*UyFu_T*OXl%ur%F5ZXQmvAWhCx}Y3fmR7Bo(rPOi(FVT8*}mwJ@fYrfWo?W=2Pys^zh&*;y*W(|2bpD5uHCIi^XThiJ_0qKx3|ZYL0VU@mPOlES!{i!V$6dA>Sv^Ujm^O3AUM4)X48F-XV_EreDo45;khb8;lL6xE$KMXac#sg}Z!_2-r5VzIHPp$I<v#o}rbl$k<WG)Y3yv7&*jBw9@dQLx5iHX#`?vT99JVn!pIS4vZJa+Oo1&fRi!IyI~k+8vWK0Z*Gm^N%>q4M9XwM9T#Eu?P2$eTYc+8(=iGOnB*tqS=#q*Azy=FVgH8woOH{goLnxN-3F$Xg1cy|0C3NG>_)Z1aFSIL^sm&&e)?NLKz_<g?rs@$rCg@?%g$VA_9W1;_70b8o>k`bCfjB*kW+pGl@<H*g1b4%r?<i8i1=QItMb05+;!k>Uu=&ov{MU#YMSSC(ml-u_9&j+j53zpgLDf_0`0K8!=?m8MAoR(r+B8nIL&!<tl2~X^O0^6B3!EYCk_-Z=YL=h-o%0eD`ch(`;fRS~6Qn8k8}TC`2lYWTYuaj!<T-${O+29d|=QjhKv>qNZBz-1=+r@zwY5=jXg$phr9Jy*1!W'
        b'r6Myaq=jSaxgsf^IF?X|kLl5oOl2BbMWp#}UU=~-BAF~j<hcyC0*!N<GNk7t5Yr`eu9b4+&g-PusG;4>CSSia-9eboP6_R-ND4?I3}C5REdw-7uj9W@DKc1%{*`i?SR`hIMw#{7sf<zyN>Z7r2-u&lUDYAup-n+zjY+=$K5sK^8!B(dbeJp@vtvkw{kYAuOY*u_OLLyvi+uC0XxL=fL{SIRZi_P4rW9ff6V)$`5h2v2`{seUX{nBTY(*bTJbXLh(_oME;pk16D%hFLEgjuTT{$IvEz8?(mX@MZ4{YnK<77~iR9vpiDO|czG=fA4Qc}oq*$yNsT3RCew@yEsF-h6Sm%EY}p!>5jlF9IO`?ltWjGMdX%HgEJHe#A8FlH@&mt@&be!I$(V`3tU-*=g~>8>zLGt0*X6kknoD8+vaI?3;E8Bs<?MtxdTqtbDiy|)n$%Rz{A!`k+*Cab*d;3UXaF!Jt$E$!HmuU+Zn?l&q<?uewI*Ne|OjYTmmk+M-TmHutwR2AARwJc%FL-2rBBWJ$XDI;ntV^&LKHpMU$3v3RCLTQO;g_cH5n6(v*B}~z_IdrKu$XMGYqK&^Rq|j!VYbj*N6p<*j4Al}aY!N9<X;-#)B-><B7!F#Z0{}rqoxILCg#t8yP^a7=x)2&be=@GIArn%yDu}QvVS>uhVw4otmTDA<R85;{V_GSufJrPsXenYm+Dg7~cSNm3f(;5Stdc=7w)wZ#^MfRmQ05b{Gn3Ype^0_>MMPvhQ`RoDQH;JjurS(@_19u3?&3<MV={uE#?+c*Z2_?nBxKQ(M#h4~O19Cpt&*)++Du|>qiGh^RkVn<5^WZ?YAU6*QBv5UD`F#RLiuW?OR@#FwX&$$Ole7b?Z~mUM%!B(7-cqA8e3tdv0GA@n6fNdj7BOeO*ImH^^<bqlhh^{Xca;srFIfaNR<=bacvScSw&VgB+asFn@nk<*-_^Y2Sp-NLZv8;3M@dVL<oflQRI$xF%H|diN<9H6^zxk!${j;t!=5KNgCMNv@E5YC8)-<WSOt05=6wm@4H(YRts0&>e{JIV5Y=vVwc;p?%Rk^MYXgmF|9@|@a0iRRyNUVV<Ad3kydR3b)qIC{`U2R&O$RbO|N~r5=kh-_3P`~a5_z80ac7fL{RdT?*92Xpeue{wP8{|ami?;B(0`y!HP<dD1L3*Qw=N>!KcdRUU$5_FZk_5fK5#pv4?3<'
        b'i+lIyJhH0C>Bwi&Eg}jlKFKUUrDa(7p2${Y5`TT%dCmWRzt4ADf6nPyf;3FZWLik5)HFgH58t;L-SpebKj&~!ATWtBlTuiw|4!jmv-v*FrJvq2)NH2Gh_qHxv`X0|STpCf+QiH)8bFq6+eK<71sfEiipIj3wrxQQ2CBTyU*6Ingvrc~f`TT>+clFkS!-Da(9~Fy`CYuXWUGi&K_rtQjTwS^?jo5`%9M#;EzCucqbtupK5tKLT%R{~Al~`$=ZAI56GbpuRVK9KVuFGhL-3IF=nBSbfUN*~fgT~4h^?J1BAr`uniQ0y8{@dm5Xcl$^BVno<El`Hh#d<>0Z_Jt)F_X)Wi42&DYT-Hd|h#7hN+ZSb=oAMC>s-|2#sWEB`4L=b3)^}MK)6&yt=%bO+?b4!s?98f>K#TN;OFlq|FhdX&C0ZV@QnD%LSuBlSxrA0VSrIgIKS9;@6RX*KP_Ri}^yREEMsqSg+r19(>QeFZRlZt0=|{NX8#OAM5AN1Ukqm6>@=1GX1#MDw>qdCWwva@7n&?;al5LL1mGP{B8+n>-+P0C5p}M__4lvag~UKk~K-PnPicyS4!$pe7!%vTahd2cCY$tjF^;&&{ho3I_48SEpV+Gq}fQ6{Hw=}jAEZ174z>yBuD0!MV&n}et7=3IbkZnL^VaMZ6+kNB4kRSCTTBg$J(zHUYk}*(rhy+7%D`CE1KmdM9c*>3=$$W@3>jAlEpw_Lm?^=DNM@|{+*t?vJhygd^(^a0-8F}qqcjojgi#EQHcl|gA&-JXv#ulU&`Gt?aZ21l%mn0qDo9A2?(xkrI3=0YGwpu8&OH7L{Hl4xlMh3JiN1WtkC*gnp+zsLl`PDl9Z=)|BCYxlC$#Ywrr8IWlbt9sQ%X7@Z*-Urd#VIota8~HP!Le`gk?#wWE*acA_#+`Mr7Ojfx6)T_~dQjZ9DRhZXm+N`)l|(@5}ce-7w(IX-rDO_CPXCAK3)ivc9H8xt)ink|!VYUQj{0Gf+dwxU}qt7r{~wnefQpsk3KFh9k%ZknqrN{E8~T%iEeT8$%Qz5RCH5G=GPMo|eBm5E@9nOSLy%~-zOvYC{{V`|K)8I2Ytv_)*Bwxp@CRBVuus2Z~jrr1?&u~;Fpl-pTJY=+RPwyN0KHD=N^sjxw^TUoVQG)*nGD}SYKgviXWp?+PZHTv#Ft)pt%XfQA3eqI>RP?`(+?a0@|mG#xhCXtx3'
        b'SHo{j;4DKURFN!2OtM~V|5ohaiaxp1YFIT5s|-<<SSl=3l(8y4=S?jjQk5Gt%MlhdSu|w=gGsS#ZH-Wp6l>FSWYDcy{w}`1e)v7m(iW1xmT_c=*sqqm0-F@c8Zu=xV@HmE4j7QWog|#=_2-@vXumz)`*dm|QnNNTsM9YTv0_BFEwQM!kygbh+HFmgHGxtU?{2Kh+sMZuO>g*)6HGLS89eL%e694ii%~{eXj&$bbB?nA9m%Myh!`T1q0+%i@?4NY%U5;ySBycXGDV|Q&1PuQQF+{2Wf_}nC1Y60itgA;g|~O(&M2~9hhux<=80Z*xZb;4ut-xVLPT3;2q+?CJ!4Dx^K(#q*9vWA3sI=88fK<r@!h1^mNk;WiA|)mWYTI}<CVicdg%Fe5w#^IBqc*KHd!rlyEcnqmdqIdM8Sm%Cc?~SXp~W;i6NMpOq3c@5lma$+k5iFMIylz+Ex#@m=-V?nw7rOXjY2EwsD43PpThE))-J<U2=?kb=0K>lNvIG5ZmLrm@)i!UfYyL^-Wxp3+udiCO1uXi)uBEs!gRL*uR;s8pgs&WY%U`rbeSwg|;fF)It(j3YqmTU=WE!r73?ArY40c6rrjFYJfccgD()xLr7AiK}d>T@Fs-|X$sn-WlGsd)&*N7Hns_}8&s=mMYhBgZLpBct(sb})M_x3Dnud;tOC$|><u8IQZ)>$gl#={NXAl%z8^~X^=_@T8e;C?E?qH()I;O0Ue~9IrnQncE|5YjfPw;<YW#NqynFlK6HUA_Om4Q=P@=X2QmKSnRK&w6MpjCy$&I!OOW(dcWJOY2Q&VYV#Tz0M3?(FYU2O?Ol#*LeG_~(DZPOAqz>y*(L-i=)S`vyY?p-gaaawVt9SK6x08*}<Gy^j$V%WxlkgpYT(wk8wV+Ny3@ZHak^Vae@F-;Kx?1vE~&&`|s**;@3YGrS1-7WEMO)UFxiM5oXe?8M_Y=t!06Df*ROet113{3)-X50I5$rsLY$gyembj4;WYOMP>S!nKV>zmn}A~&6`R7jGQPu+h{62GRd#NKtxSYpLdi77nw)m~ECHjrjCVkez$#Gs-~W^AD^Z`;n3Nf<_yOkLfAj5I1r`0K1Sl2Ni@q_Q%bBx1(2NW^8Luk}mgJj-B1EZO?*!7|D17eb0GP}bXIs)W;FjMB+SZCe$#+E~=ps41|dZ5vt%HR8H#V%jZ6Z`|nFOn&CaLsYd5loDfV'
        b'z>_djHm#br*=1v5+O|_Lg0|H%)zZ5Oy)N5P6VBy|3esPfOl@8_DvWDr)EiSPL~BW-QLJRrY`t^3=Qa3#7V?`$Hi&~sX+ow<)8%W3i8eL0qX|W*v|=)qM3PY>@3;L9f%=R<|8lwrmXwNvux@QwOd~5uvRX9T^ZWVYD88L4HAOI!S~iOP`>U4fY*C=r=Vc(JrHf+OnNddh?x_4L#o-O9z8|Xk^?089bXl>aOfZcP*PZ2!30F1JQ$%A)u5N5v<W=VKx=9am`EP!@f{Hc?E9<%mF&jik!o@P~cj{hf*lSqYF;%IWK}y>c%FNVOCHBrinuZF(AfiT-D5SQ_Q|D}UNj6W;>HcQss}xo>6k5fYBtc}EStv<m8YHwOwFrGe=nMG5nT4Vt_p(2$rE9@kohc|N(pzI_zI%7i+Y8k+QqqK<o#$j%q;N?DN@;s@8oF1h;|-H)L8yt6N}5Oc+UW_cCbSl)SkqZ$e77pTdz7E;y1n;6lSwj}DJ@2@LFrtIhVjx?X*{mnp+i<;SgB&xYRsnF4Xr7oDX^B)1cPlMQHxlysZH(DvoT=8QayJFqOcBbpQ+ImNwzUyOqz;Q7NV(`jBIaCn%&)Llw>4`DvR@CtM6n#J0GK9DSqS)BO(g1R8c9h6%`gOR3_0<hWM`PjjVvw{O4sWFY0ysTveeg-{K2^ZTt4?My)eiN`_SwSkPPa<@elap`oFO(n3av#v+QzAC+{Z+ONLkUF*%_#WQ0Xi8Aqe^QMY=y4|xNMFy0%NV7F-+l4nSAw<M(U7Af$hQHr-v_uqYWN60THx~F@-F4GZCc(BM(vX@%6`5J*zcu4+73Aq?sM;wA+ALaxd9oK-p(#rj&Id&$Ei}~_k2%x%I>{A_SXQDG^R3D<UEQ&yHO>`CXx3RNr?*#wbf$*J$uLpVwOqG%Xp*;K9)-K#dFNUpilW4kV&9gzwY=-J8%D{DQK;G|gcgE<`6HpFJiWs7DM|9_d5X4_8mU^!wo74biD{OI#Ra7@QArU-lC4J7h_P*oOBy!Gsx+c+8(h|-TNa@$S`D<#iZvPyC6dt@TDD}2tQK1+(u6e|X*E$vYOq=+D9I@;OxjJ85gSq_*rhRKrHn>tG-AY>P$;ryjYAPlC`oC8c<8Yjn3aQ8!iw11QELsX&{eWV(PLWM6&Tx5X)A0&SXL`3n$fhBDpD%aQi-!uY@-wu)KRi(H5RrcHZ`<WjY?K1)tJ<N'
        b'Smm&+rq<dt1W}7(t8Ep7Qc6Tc7RnW{6{G@9g{@Y~7PW1y5v?0UQ(0^b#>T=T+N!o$Y^1QXt(!|V3IegVjcubPqijYtlv-_)EV4kTsMe_1*eYaf$kwEdC5lp}NgF1qJvS+Zgs~E32#u*pl?52ujiRd+m{!<GFq3N7BU+<H8*3S5sKlC5jT*(aHri6P6C^g-tksRJn+1j|C8X7<HKy80swP&AS`@Hs)Y_O<3P@1RTWx6639Msiwl=FNRB9|yA(SgiWQ?T+5v`<+v9xU!Xxg<jV``*Y(luxn#M-KxMut{pNXC(?7|AO#*_MVeL}W^_wxrh8VwtIw+ZC}9O_FM8HAO~9At;p@wXsncHjQj;Z7H@ZY*SV%GFwrUY!peh*rlzDXtOb6EVh|g+M{DpQH_mE#gZvVWr}9Wv^3im8p@=L8p&C5xuh|ZES93wR?=%_4Wnd=*()1rDx#8`ZAPqCm~5dIjU;H;#%UV{MrM++u~@MPlw_H)Gg8vgO4*5KZEFe*O}34(sWnZQ$ZBTTq>V|4uvVsIqZZhzV2TK7iEU!B46#kMC~9L<GD>Ygr$B~bQe-J&27;DJ7?N8kkc$yoP$^=KC6;ZC8BC!=N-UNWN+pvPv1Ki_VvK7Qs!ME}6=8`eVlayhQEO=|OCnav$Y|7&qXkqNqe7V^lSD=cicOT7^xTxpBAW)-(x%0%X_kv()}v`Cs~ELoMN>@_6v+`qF`AQNC|hZk)K#-1G7%^<Ds0gsP$to_SZyVRP?k__<8+O*(k!OZW=Se35ty_ZMIlWn)TYr%Y!OyAv{<xhGD&P`(rQVWmdU7AB;LB*W-2g+B~d0Rl5CPf8qAYgpfxltQH--=C7CSL8Ccj1B^wz_RIx#^k}6Ebn;9}mM3##iA!Jb{n2D5BLljFIEM&4tl5LoZ$+IaoEe4^0u_TKmB!FVblE#`%Az6siYz8pR5wlFoV_3GatQgxBv_+`fNh!81iDo5O#U-*?nzmt8qM|Csj8tZA6sBRREul84nzo~8$lEbVwza6sVXT%lZ5Y**Y_>vMHdZSn!m(9Y+9@n%O(-)>vXxmADMErxwKF!f6qKmU6gF(FfuhE&8&n%>N@HzfV%nKeCatnjYG_%BMl&ptWWh<YZ3(EE8jXs;t%_i*QB7KnrBxMV*eWn$qDVt*Sq-CTv~3#EO=&FKSlTTuC6R3<Vw%L*i(@ucC79U7p&A(qF;p7_X_ZN;'
        b'O<OR{3_~_iEo~HqLfRrlA+VXI#-mo%w$uv3wlOBGHlkQsGgDE88n)8XZAG=3CdyT`))vU7tc?v@P$h*KNo!dxv1(S(3fWY)s%)Wc1#C2#EUmCw%xtW{g{)L1Ska?K#?)<LV^##H)tZe)*p|xL5)ES5+R;@;wQOq^(v@t3Wi6vwZ6#YMTU7?NTLNuu2yJC64M8olVzX_US}H3Qi)&1oX-3MiL|Yn^!J}3xlW5x}ElGr{Y*uWeDT<2Gq{_BYw4!TD)q<A7TT3L?8b%gCS*V+9Sqxg$jA}xy5X@RzGFaOcjhfaNqM4#*qcv=zgKBKlD=|XWH5l5)l8Y9`wxZ3GWm_q-maL0e0@)3XSus>?ku?)qU}nV{Xi8Kjjj?T##vvnZF@<cAi$xVttwdU)i!9a?SleXVB0*IQrf4ihlNDsdT9u4O(PY{z%xS2=Yh=Z?Wf7Wf8#7X3i%~%u3{hC9(I(c78A}$5N(wD9lW0q07SU{5V-!;wjkPJZrX*sv&5)?pl1Mhyiq#g27@=EMXtbEDR;`$&YAvj46GTa}XvJbmttE}3+a}v!#>H(VYOET@F{?!yp&-;&qit$tqN7IG*tUwcOCd&+Xts(pSS)C)TC_=I$ZTyUEsJW!twwA~LdqfvLlR-4u_;NmD_IKBwYD*~En>#ngGP$hqSTh7YQ}`yZJ@@BMUABttc7IT8*MfOt*Iq!RIR9OMO!Ux1yE`&q|GXgn=y?>HHyWw%UP=%M$*WZ#R&-owJj#Js7M1V8%?G%OG;%VL{O3=6;V{mjG+>mWipBi$tH$sERtZ+MxfgoHYzJ6WTPzB#*0vtQYBHg*s)X=N|PXyHHgN=SgN#?mNuB8MKeUrWi1OeHk!67YfucJ(-UhLi(?qklq(WqhM3fbjgb;Ekz-KO8J3ZwXw*>Hs8FLcVVW#SDN6_iA~FFM5{p5m$x=yZQ7KZ%DALALZ9xqh)NDzp#j#WvsZENkXecF-MoU>MSk_9>T8*PBGGaDkW@<2!YhpDf$}x?Mm<HJz(lZQO5fWyEl@bjzVOAuv(HN#QnMlhp+NNovZBis-8nTpQQkF=`QLt&7S}~2PHl)%q0}_!XDzvJUg)wa@F{P%nGK{96rrB)`lBU617O^&^Z6jpX+7dKYvQb21My#b%4HX*EMU6of8*FW3MmA<EL~6yVqNvu`)}l5|l+^~<+Zi+#lGU+VjA}N~EW%O>Y@=2!Rc511'
        b'*<zC>iVS085k;yBjcBlKGe(Nj4OUDBWNoOb(WtG9Xxn1bHH~14QEdf?i%`lWlEsa-Ew(7zY9h6<XpE*Pg0X7UnzUnD#YrKx0#y-4#b~t@X)Q)%*0xJACM|5)Mk``QEsaG*v{AO$(pn)Pv|9ldgCYQHX$YZ1MH3l@V{B~%OxU)uMOIoc+a-cDQDVg=DT+yrut})WP->#0v5GX!kZo14wnDX~HZ5qSvMSmpwI;MJSc@}OwxZFBEgMakqKXJM#;v1jikYg$+R0K4O+yN1iImliX)LB$lS;*lD@=_=vTO=ADWGaXqJ=7EBVsZpDWqh!NU$c!sc5N@6k5!}C}vh-jEJNnN{TGBm>X=<D8kB^(MgGlrLZ>CVysnEB2y_%BNW9bQx&nYn_Fx}wN}VBqSi>mYAa)Hi$Wx0Hm0*_Hqoq_#L<lw6lsLoWmd-9Moei<Or%AUwwf^*62z7&qiR_z4H}JNHL<O1k$|*Gw8mI~q_9zpRF<f$MogA17OiY;jTMVZ7B-`3*b2i?#cDFEHDa+$TNSiM!nUeSjL=rIR#s6X6|A(HZDC}}EgNm;T`es}P%RXRfV38qRHmkahRFpOlSQ=^Yc*`Fpp7)kQ6&uw+E~*>mRL;MGSpN|K~a`8l&IN;DjG6kQqr1;(`p$^tZ8FaY|?DX#%7X2wxq0-X$@H0V%tR)3TC3MqiD4j#wj+mRDx0vp{p9OQf*^fSv9q)u+-F0#?;$vRuU98RutG2$zq1BwKmbUwTi|FsM{5-SgRJJL7>>xL};oj8rrczNv(@xSk;YK+O@Hw3em7=+N^D=+BP;))R`Hh7TPRUOA!!TZAEJpMU=8^7}&|8i$xmIw8AQqv|@`!#YT-mY*vk8qQyv%RTirhVUm)WO-3kft1wnJqFIVdW>W=f#;vHRrp7k5#kGx!X38-{ZMMqP8KsidtVoK=O$iHVk&!i{D{L7k$jz*3h=XkvnPRFa(3LPMBBLv8P!%TGO|~h5nUSW3ptKm<7O6CAC2UyQj22@tRW!Dlk}|}YNF_!<s~UuhCXE`~QMN@kEk?>_DBEhxt+JBAOc=JtqS3V`)f-~btXmolv1-P(MYL9pWHqdtMWWU<pxZ?i8*IecHl)^5XqzU)t&(j>*#)spsaDG?ZAQsWYAHrbWd#hAHCU}iHo>;hZIPQ}QH@}=h@&J{U@4MeQj!vuVQSc=0-=Z#GNxlTp$kzO%2_d~s!VET'
        b')K+4%MYd(5TM?qN6E%%PF}8@?8cj)LM3UHulMzH{G7(0`i&3LS)-+N^tZPOon?w~QNrOdE7RIX-HmqrFMq-Vrt2Pa+Yit`fByFoo%9TthuvWFPAXcrbWil})#@b4l&7(54M#V|AYGIJXTS{gYLa~V?v?*qq#Tx~&v?ekcHcKNaWrB^WD;rU)S}HcQWUY!VM%yN+qgnz;v{sFyOsFbJvl~TYQ6(nH7`8PgEMnCgVz62^BLzib#aN=IRGK!3+a)$_mSQQJ7Lu{CwTh!-6bdD!B()~VXw^(J17xN%Y>-&Zkx^*afJm_zh_*vnDhfh|%8Z0aq7z2ZM$oabX0)jpOC_>fQ)+4(R%$3RLS)qujUgp1lFULSVXccZYAZ_8$*HlKwTjYVWo@P!S*2wwLrIvB#>p#TwX|v!NHn$zF-?`RT8%}rMIo%st&3tdq{Bl>CX+@PCXJgZD@C+aZEcAdOGz}+Q56!&nz2o(io`)7kj#@r(-MT0MyRy1nwD&uOwC1;F<Ge8%|;bNYe-DBCf16vw$ZjQjI|^bV{B<O%~p{q3dVxTv}+nG6j<265^6O`MI`}gWYomXNR%05&8XDVXw)_`G$Ir-#8?AE3KF3aDoG*@k~WkuV+_oUV$@PaB@vTFL~BMgB^Z#ZjjUTt)(mK<QpVOuQiVo{Ns!Q!Mv_`8k}5@#Su8Us6(t&r6{NO`tW}MvF=W`qi%0}(XtAvZ!don|$~I;w)kfIbLeOHiO`}@0R*O-n#gdB~MgeSSLuio!5R+&UU@auljR}AnCPWlQOAt1rMvM@eMAW1)A)_ivBC)ZwR!y{0Xw0FKZ3<In+ABpxuu3#(q?WN3GF6!tDA7%=VAzd{M#EuD+O>-tYekG2(ow8IWKtP2H5z3}wX|DnNv)EZ8k1<Yv51n{LL%DMsu68w*%maE+hRx!sM?cOOs1%VOw2^7Dps2{sRcF`sj!NfCdpw-V^t|+lBt<CEfBD5YBi;3+a{=@2C|}RCMZd(Y$(bpw4)^!F+xNM7Ky30nj+gRRB910v`DDiXrx6pLKbbbv}H`%i%~&FOEhH+SyNgqv8dXK0#ewtq;05X)+sAS(oBd}45U#O%Bht^Mln!QrZ(1$)tNMEG9oDmr4W-cS*Dnx0#h4Bl8iA}h@`BAv58D=q^lYk7EA<cWEqi}tdxwznuA1{n`$gkqLW3f6(q{W(H4zt0k$j#)Ei{ljFTloNv5%}'
        b'St!y4Mlj0Iv5`q?S!`7nwyWv2Yo<(_L}MvHnWz#r%W5%bwH8#UWK@zsTU!>!5}`9uhE$DFRt(xvv22tQV6160iDL}1)I_$MOEi)e7KvgiO`9}`r4cA7)FC9ZSd$bH0%Vy(AVn5SWG2iEu_c8fOvsSYv}q}ZrfO!!*rH@@VvS;>Sx5sKGD);sVI?a>Y*dCc+KR$uC|ONLB`RpzHa1IaTT!-47OD-gWHm)WQJ_mE(qO325hk=zXfdfP8pUEECQ+qEGb(KvOv-C)+fk-5LrRSr6G;movL%{JSkXpWAek(ZVX7KrDTzW>lNwsKQMCmW+QqO~s-U$`eQj<Trl>7o+Zr}8DU2i6Ymo`#Yjlk<4HkmY6*CqS12GKQlv+&~t(3BnRxE8yEeSHgi)N;cjZw60Y*I|yQ)VftD#<2l2sFj4jZ(H-K}L-eVN6yl6m4QnMOxa~jY=$N5m+sawWegCt+7OCS*X^DHls!o!HU{K#+fD~DKQk9ifOGBTOw*^YO+x+qgyd3k!G3+sS`+(W{pD?krp<Yf|_cWjfh%iZL=oXlu{DGt%)s-jbhD~h@zupHAzLJ+i0kpQp*-;Aln)(X;~<y$YRBfs}?I-ZB4YB85yRMkfdVP3Q}mPil(H@&9XG9D58oq8cL%UD8&(GQf)<%B-m(#RHBH}RVkxtGi_-lwowFID>a2lWoFA*wTWz2LrW2o)+EN*(y+@EYQeV2v29H&8yd_>C6hFzDUl?!Lc}6bLdmG1F|=yZOtj6Y$(0JGv8<B}w9_RP#?-S>S(qbMHYye}43#XSW}sy?Gf7q;s*6%<6$aZTv0DnoWhfb24MD2b(W7Y=sfsMIq{2*Xlp9I0rA)L6)k7;Q8&fces|}QsC6c7f7@;*rw#kiSV->W9$+U}F*)@%j+iYlTq|+-HqgIHGsELW9q=?BdF|=T!+R{^78&R>DwUbjCiz$gJ&4XHIHk7D|u}0Ch8LV20v2B*sip4WllVee^tTMJJGK(fwrluB@8Z=q4S(3(!NSf9x+Kpv3WouAuB-u6*l*0-e6k}G~OA@Ts+QG1!8rg{1TET5CTPOu#MrKGP*;_V<*h^GVwV^Gx#jRq|qiq{eQDafHq}ysX+D#UtRf;riqgFLz7OEt*8y3MEWDK-4QnaZ^BSI|;LQu_(24$$RQCmr)ZAnE`QK6YC1t5Y*WlffijbWLyCZkH)v}~1@TMdlRwUEnggvKf~'
        b'TVrUpi)zufFl4B;C02tPDlMa0O|htrs@S&JttO0WwT87tMxv~0AjX=FwxZgxZ5q~$h7dHHWQx`xt&1C0u_3gLh+9fl%W4&{+R~LVD;g5Qk)snVK&;tnTTEKg+eB*AQ&Mb%VofHZDvC9<RF=juQC2c)*ja+LZL)!ENM&GAtraGa16m?B(OX8wje}y*tdV0BqEy+jQ7sW;Xxb`Dj4K6UX^PUqn_5X~6s0Cm*+zwGD4;OewP~i5#Ke+Kv>_(dg*7&&#WQUp*4Q?UwxZgZQKYg}pxGNGh}JaN+a`@{Y6_cVp;T(t2wG(@nn<cPYR1uGu&XT0(W267WMM`jMARz9Z2?BLv}<ZgH4&{c)fOrv8)I7<C5qTdirB2u%&k~f+a(6pD#Zqi8&R!EtXef#sx($C$u&S@6()_N6*8k{7|K|-gBXz244`bYTNcS^(k(1ZgG8aABUDmo+7S{VG*OJRQH^AZO-#0%Vzg3LO(vqE%`J_Fg|>}|iZ;fm+i2E}RZX#pX%Go1S{T}x+i97xv1CZnkr;~>DlHVG&1M==k{cy7wHjm<jTMPD3fhWhRyL|IpscKx!j-mG6w1m|Z7d*-6v;9u1jQ8^G%-P`D79oN3XExHWid=pwXs@*G^W<nYRN&OWf8SAXcVZi5?L&vMl_6)BD84MjVUFfixy3&tunDDkV<4^l!;*4g(F197Brh6O^QV|lSvw8sHmifYMQ1=lN&`EDYVkGEi%GowV0OLnYNo^p*5+LAZ;08ts7Fsv}<WLQCdi*rKW>QW?LB9m1NZzQkq#aG>AeGGN_prT2gG($iOL?rKSrhnV2djC6f}wHHg*?MO11{V`8zbN+GLLSvG=JMg+(t5~!$?8etkuiop~`k}VOk*)c}RnXRJIV?h;-8%E8eMO4~R5DiI96@UvCu~sO?)JB$#7{r*$RI*89B@-cHT8Xq<LY9q1C{ozkD;A7qjhIo51tAfHs~D=utQd<7qRE<Qm{L&|*iEe(qZyG&wj&!vZ6g+?p$%j(YH6&Nl-o4g(H4w~m6L6x#?^{!+XhNx+6!QtQCkwT7HVy&vX!FIW}61uO)E^b6j-AXnP^i}M3$+nj4EYfWkqCF2n>eQ+R{@rS~V7p6*RF@jg_XF(W7h?RyAg1(PFY|G?;Cm)M}!WWS~V7V_PP%T8b#tMijI#gG|=TL8)XgNr<TuN)1YESsAQ}OsqsfLPk;~)+sC|(KKYT'
        b'5=}D25frkMDHx4JQW{HR6;URp%Ns@}Z6PrdKrymSrXr-xjWX2BN}`fB2GmSOM3%{GGKFkbnHrkP(E?bFWMsmyR#GKqNTxzXn5L47(g?<k!i}KPWipUh(wdA2Qd2ORfRrdB2`N~`kT$SW6C)y;#5Bxc+hoyb(pae`VV2TVYY71X5<#^ZHp*sb*3nuZwz5@<Sz8-u(G<xD(QFveSv49qHKeF!l8vDQ5=2!PBT^>GC8)Ndwv3WS*fF+gD6NWOnYC;!DKaf78zG{`X4uBTVv#Z%7`BoKU}&KwAW99BSfwLLjYwKHOB$J2$yQ5aZ5G9&RwE?_(Se&_Qx!8zsHik(gha|&l2Qag29%jGOk*X1O$Dfk(W6+ljSxkMv{;J8BxFgUX)8w5P+){%ws&$P6&gVx)-XU(gtP`r7_qR)t4!NTDm5fa0YWlqM2#{KEND#_fQd9wqe)S;R0X1=6D&oo7}_ff4I0UfYD`RxYbjbOGZ>h(*lo13*+x;3WXTarXo)pN8VIvf2}^BSN}z<*iWEalMp&ZDENMo_W=LY0n^6Ktw3Qmdjg18?)DenVqZOe|irCDH77UtXHf<4X8zD_Z#*&p0EKGvQN=nSLG&3@2wlNZzSuDx5u#0BJF_xJvv9)4ZEsG{)5(JXPHKazg6>TCdScz<@8xw6t6r*jnk(q?EQH3*0U`rLVRw=VmiUb&x6r@T~DWWErW=l1u(gCEcjhQW)S*b~hl~huqVB0jx8)zm?BUwpn8l{_QmJ>{=kP#XpF+*jsV9bRA$weA1wQM0V6H67SYTAlb3fM$4w%JV8i$yTY7Q|H>8%D9JNv1JI(vh*F7}X|irEQh0#;KWwtp$@t*rc^KS_?GGD>F&3MH-EZ2`P&PMX{o7D-sk?6|G4qvXPasP}wymOh`7#CL<(iDK^NFu_m#Q)@Ei*N>s+0Dq*8a6vIp?#>7y`q!4N}CS;Z^v9YMx1z{|-)HIuECADP>8p&C+QW-F&HYldHl(xiUOBj<fwQR+)v`MNgZGxgU3uvrqBHJdhs}Z$|)(Y6Iv28^K8)IUNQKMs9Nvch1HKSFNBQ|RW!3M+$P{^cBh_r1LO;pMhpv@X>kVIiMsM&3?K$_7;trjh@tkh7pkW|VgiAkDGDAcsmOog=DQlc_6r79Ve(nT~$nP}L8VHN_Jk~YTCstU}^tfZkD!6a=0lq5-%EHpMVCK6&ai!(+WHkwUFW~9p~'
        b'+ccvgp-qayMw$$ZDHP2~QKMQ!WSbQ-iy3K{L1Ln0T1jP+qacYxCNUU_Xp)4;pvb0%31-VA877f5q)A31H8M8EqiQUgHfu?y63MnrNdhvXDWZxJOw3WV)QwFhP*RK(+cLHa*;dk)%3BR&8!dsdS}O$tw$-wgs4HTjtXho;wYDO)5o#+%sR-L9DBC88w3@`3vYR$-veAj85+rLxM#jOYg(VtA2^pp&lF~Gl5|)`_q#<Kw#Fmy&q?s}iiz$Xp6j((R#FC~|l89RyB{Vg%B+a5*CX|S<#$yvCk+EfH2Fx2HAwq1?BN)WMOhqjwK$2{c77{fUD58@rsV!t8X3HrsB?gk#(X^P%)NCL^#Fp6$3T>oV3=kGnlxc(vn!qN-OEk!=vdWNVB%zaLB8fo}q?w446%3G6V@%Yd+G0%9)v06^gjp(OvT93X2)1k{3Nr|1Nw$rc*3oL%22jckO+{wwkkl!%u%>LSWD46QBAZH@(i=6DTGciyV6ACZ#<Xm0ZBdH_V{By93L~4hHORGWYN}?omfK0I8x*FHR&16A+gR0FD%nl71Z`1`m9mOv)vHiT1q`8uWoF95HVF-xXkxOP7%13Q%qwG2u&iLMirC5-nP|)_3{csq+ZC{^NUgS}DYTl!tfJZqHj!H_6x7vNMVTPcGFudEDY3I9w%JBCVL~bh*_%<T2Bw)Rs!+*on=2TsHDt0{g-sUHgCz|nqNO86GaAO#jkHy(Ml4ooSghK%)v(1gGKK?Swka)TD`_U$#Z9PNXsZ!c(P-Lal$!>~MTjhjSgTfws?cJIOJi(pNNOuawu*~n)KHQsRK<-+CblyXvV<}*6C){uN+3unsI?U$WRe+8O{pP4Sd678)+mb`L8DS_iDNTLN^M&+Y*tzrp;#zwm8&*T7POT$Ycj^9j8x2<GE!+2mTFcptj%K8lEXF&43lh(Hi)d6&}?f4mQ7@-YB8(FO{P*zSc#>Y8rZ?KZEV!inuNxcku++JW+szr(=k}mYht2fRV1TRDlw7^Hd#zUvr!FdX$YvI)LNOc%_StFB|{?#f(E9DfCMp77RIqgq9~zbWZ0HgmJ121Mz%F%+Ss<LrfjTcR&9#GA*(Yq+i49}HbN-MYD@}kwlzkwYKv@CRBdb}u(sI&vZ}U|YS~*x$t|s_n-qrCLt#eD%&cujVvNc*7_7}%iomQkY6DtrwQLb;*0HQ?Yg-ktRT#FE)uh%d5n9_D'
        b'U?xSA8zkCjsM#5%ib<4PP+JX+GFHk&*ew*>C?wQtEVF7d*|yOrQdy#`h|<WhVu-R$6DF|)X7uYaidGD)8&fl8rfjQipsN*9n6qI*V-i6I2sNO^vnE<26*QAJH7!PsCZ#cES|UXWV#%UFYiyeqj3%VmqYXAlBVd{-ioIRM87OAaEXH97nINRbQ3NbzG^Um*Ls4xSgJvXSM#j=s*rP=&G_2bSTMb%mu#;)1+cJPw)r<<vW~|051~oR>l-iiskfkvordk^nt7>JIiW_TcZEGU7A+fXq+Ert0g(6s}h$%45saj20nN6^hF=?3%C8;XZkx5L^U{I-)2}-iCv~5Wn7HG5-uu`T>Q%t2Tk}Q_NY6DajsVhlEC8I@<uv$wSDX}J!u_>%=2@z4Y#>UpMwHnx~8lgr}7^5>$TDE3O3{Yh@ZIz4?*%M}xlB}p&#8$@9YZR3fDKgY#4J2&JW-3UCn{7-r?ZT94YebfeShONcq7*hNEt*i7EhQ|bW=NC=jdM|Gq@tlDN=b#LrU;~xNv185iqW!d8&O&;n?<x#8nLRes;wJeZEgfHqLq*;mQq$WDi&L18U{vMlru4{j9W=+v?WZ`(#0Fej$1ViH4NGmsilo$RY4Uoh26R>q|`S$+6uC!+GLgupxbLe%V@?b%#AZflOdonTP%{064<elU(a-kLl}Z4B1w>;^(trP^>iSSDQMBEHd4uK8q%6IWeP|smAYqJGPH$lB~}QdYAtA}#ogN<YUElrvK1P^B^IF37Ap~oHj6NgKvbm-63A0Tl`x9ZVWh~VD1bH?*^3nfg=ErHCM_0YHj`^uTFfgLt+607sU))vTVpG1)v{X?T0>}*)~g#WZ6zBaGSHcp(p9l5T9nfm6-}ywhOEsXVzDV}Qi9eflG>H6Yc|nsvk@4CjVw^f6lAi6nMjZ%$(Ul&Qqq%SESV~cV##GSh_gW?q?Um#8&Q!<G?pO>kpoOL%FMKcKot-ulOmSYsMAYU%*>)SjYhGx8!|1cVJ6CKlNy1mY^KJeLRq$!DXE&Vt1~2`fhuNOS!AZ#wM#OLQv`}-5;bWX7MYcrjB3oSp=h=?kdYawk`^|D8)TH!q@qnTW-7KMt$<OIYD;Yp)ukCJre&i=nu(IOttMKCtR*UFu|yTJT4gAvQHaf%lNe@G8%EKwgGw=M)lo&Xn6^mNERADk%Nr~~6q#bt7Gjy2T4IV7ERszkNnuM&G+4yQ'
        b'(20<ZEZR0~l?y1+lA5ATv0A8xG?dn<kf>=yG%{t4ShgzG*xI%zrrRjYtO^@71qE9QZ56RmTSPM{ZJJbV7OXaDkha*yRjHba!h%GNC2ZB0wxp`I8p^SewrI9BA|g!LV%uXxwW}$UH6)TDrWK82D*_8kDA=OeWdmzlR2ERy)U>Qj#?vcFsA#DmwVG37V`#7`vnDV!ve~AIvZ55pF)>M#3}bASmYE5S8fisYNX4xsq_rm1O-YbuM%!joj0vRDW=ex5)sn3ut7ul%uu-f;*4U!UZ6#>iFxe|uh9<VytXkVqTWH!$qEitpAr-Arv`{Frn8}#bO`92Jnrlr1N+pFNNj4E8g(*m))+|{O7FyOzHiRfzUy>ra6cC6=niz(LB%)QbC{jkCGJ;HGl`6=!tj%puwjz^TWYreTrkW_E+F7-!w3At8EMzk_C6Y!_u#l{#sY(eOQKZ{NjB2RX#kGrTOr*4hRA~w@n`<_prqV+sv7tsxfh9v~gtbyzCQV|^BLQMEnxdM<ENK+Y5Tz}HN@`m)vXf04Wup-b7R^gmEJ~Xs$cYVF%7`Q;RUu(Qn5I>#P)$)vB^ygnXu@r@n#x%=ENq(^(2-MVwoO8kDpO4au?rTYZ5t)1kl3_Hlw)F1N*WoKh-lhYW|EYNic}j(gwd8tB*A4WLdJ__OC*gV5-`z8gcOZvWLiT_gr-tS5=3Jui!&O;k)Wd_##Jnm8KlOeZAxUtCSsbFMwUwvQdDfsvQ*0}B1jfeiLBFQ5}Bo<WHM%GV;YJRYG#_5mXljCnxqXH#Fi|?jBIU0n-Wq=EV7cxiIWXwvt~ll%21Om%!0#ZDXB65qKv{&8YXC>O(mKsw9%oIkkcTjv?a7fM%XIF8rDgbixkmIWXVN}iVG6N!Ll(7l$5D08cRuHX-3TkMS_UTHj+}rn8iglY*r|uqd^F=Wi~|E!wNyEN+FXBq%{=9C?aVR#<a2`D@<XuijtN@MJ<Fhq)MALW`&f>3e6;}MzJZSu}L=6HBgI1YE8C^lVmbUvTS5UZM3qjY$(-CEU3!FnX4O6psZ~mW+>K5i(^t*M5L1jg)EzG0%FF-OBzVAt*EJ#k+BU75v;OGWJF1+YRP7^7Rp#6B9lh8DKb%_*^I>yMKZGzD@KzROBTklqSdjg*sZZzN~EDRlO{_>k}51!8*N6}Hk6RlF=E)%LSojkRLzWQV@9IICNyB$gAp3U8$@hb86mW5'
        b'Y(}gWsWzyrB^7K{qhiIXf>CBkC8Ua!sI=Klw9K)onMF2JWSaz3X=+n3GAxSB%Q9nPnV2TVRhlA-+fk%Om5O8_k_?txQK~Aonqy(LMM5>1vs#*@vne)Yh)ZoGCQ?dirIn3EvTaz@ScRJzESi>ND<;xKi$<nuN)uu-RGBKmX*Nuel4!#zGRD*iMx#Y!WZ1}Qurg_plSZMkSfrv-#*L)47?GKYOs3i*fnzL<1Q{|6!A(X@Bne3oB?~Ds(^4{8%Mq56Or<G?j9@K<nHZrN7BrZosU;*R$t0lD6@a3o*sBy;ieyq|Q)IvrYf-JKsy5jz8#2bKMHCdH2H6Y^M8d-c#LbggprqL>&><y_Fbf!xjg73CjHJ~`q_CD6Y@~@rOrphNHYnOA1g4EcNkazFtW}b%l0-3PVwy38NV1WOMiPx18%s73CJGy688b{k6GW{939++Ckh3w0NFydBqKv3bL8i$z)RdOk#>ULDYX!Cp)Yy||NhF9wBxH$Zi9)oJ$e5rqO)R!pHIqa(lS4@+L8b&!H4POOlNgIaBU4F+Y6&D}N+l^G(4!I!0$A0S8zmHK#*ApHRLW+S4H=kI39On_DJDv0W+ACGY@{Z#Z8KwI6@ZdL+DRhGGHs%!(@CR7&0#DFvuY?(SY|df7KWQf#G!;X$+X6mgw{<ZiYN_CWRat6n9*X5pk!Flv9yF0gBprTDk#hvQrjzJsEJ@E$x>!C(%Nfn5tf2$YNAO<QKHQnri94@Fp3N$Z4_h@#L0_zx;Mh)hN3EHQBky-QyWGtB1|(Sn3*vOTPVb9GcrP$ZKS0TOcGj>$x2lWq>-j9ZK;^q1x>3+l1zhZBt)cYVv&uOmWhb0B%&%NF{3O{Y-?r}K~ba=A&Vs=6q3e5WeO&Yn6oV`iGnht4I@NaMKn^3MB2zvNlHm;CZ(~U#fp^6AT4O4QiY>NWhsiW8rn4`j1gl+s!~#;Op4OQD;2X8Wo?CKGPJB3lGcr?D7GU-k|GTQQ%o_TjKq>uZ3t?OuWGqtSjL1i5-JiwGXS$G69{Teg*B5*klC`+VQnfbrfL&vG*pG7N=iUzu)&5v$)X^T(Pn7UiZKP4vt|mGn2EKUN@bvAltKiwtg0=tmd1&Rf+iUy5Xnmxh^0nLH49OQC_<*8UY9b2T2Ro1L`w>pHf$(thD?;%kiv+YOlhPwH5sNwH7u>Di(0Y}RuQ7HRMN7_M6oFwGeBUGH5zG>'
        b'V`-4uA*fLarbL=cC8Am)8b~%~qQgkd2C<<m42#ay#HOVh#?X;TqQPQ-nS)6bVv0*aMOfMmtcKMXki=w-rc(%uG&F^3D`QrTYf-j}#<FTQj7bTTVi?#nMG1ulM%bjZR*X=UqH2YyED~)6BErEXMk*#jk_ggmA)&D{mMS)i)>c49HMGKLRFEYwv5^)T6lxI!qG*|E5KCgjq?=|~3NX#K#aPx@YZZfJ+G&VJMI~qqL9&rWjSVbGMo9}8h}k8C7ENS?L}HMLV`QxXG9=j6Ef!2fTL!_TqXf%IDFY%FK`CXD$d#n6Y>kA*rW%4wrZh`6qf0YXk!YGovPrZWOg0y_tCq!LrRQ!XqLXH54H%4VrLz)QLR5r>v#yj(R-&^t1p_4nEJ`y{5;vJs5*cYRsVua%D8`DkjFON^FtCJ$DvVS_jY=qLB4oChSp>|cY>6b%5;P`RjT%zZOJR|1wy~{iL}_Z-TC`Ma5ZG46$~7%0%}HiN%!Z=0u$p2l8dDY|+i0zswu?w=lCf(b6qIQsw2dvbVJ4v_B-BkaP+>AvRAL#kNtCR@n!ycN%(fQV%~B>T(@QnAw6-mxjL6E(L8+P=wvd~<s@j`Yu??a&%&OQ^S#1+(D`QxyRj?(pTVoiiiMG_nX02&j!nLf^1hTbj1lG+&R?U?ShSjWQ6}6(-V`f7pQm}$*Ni`ERV^Lx)ZKBqVwW`6S$`oZXSgIAa#DGn*qS2_$wpNW~nX+RgK}lsTJGqo?sM9H^scAN4NtVouENG1)w3O0BWeS=Zii%oFhSM=j0Mv;z%Eg(cOp+-<rcE)H8&caEEwxQrjI&JBG$IwNY?{kfF<TTxjFnSj)rFBIWFbltWJwxE#TK+`Fj&YlWlCn-Vl|4GR7!|7qK0c0l&G0xu^N)w8*Eh;*r;J9v;>u^OKLL2Vr^x#DVbYljcsK>X=$P|RVI?!(M6(c(^*?e8%UdJO=9!7D>6b@tyLzrg0QrvHmurP11)UOR#{~vEk=z|l_u6G+7i(%vXWb5Nw%$%WtePbnn;SQsHi1L5E!WoDW+7En{B31s3SzvQH{1M6KR@;%rz`zrZJitGG(b-7B--yj8UOUhMHuJqb0FvrrOb{nMFmKZ7|YnR0}9YMUh2{B`hOhiXu{tMvaU!B4lNuu#I5aAeu~!TLm$-i(-(;Qkcs{qg0CxRH#b{D-A}Z#j$K`w9M3o)lzJ%mdv9Swo7I;VOuiN'
        b'+f<fTV?{<`WSb<|*sY3&gjB>>(UNH<G9pD<H7O;LW=vJIp<57}YXHPjayM4Hw<0QyG|ObuXcS6@v0GG@Em;~_gBrk?B*_(4BP}+XNHrR<ZD}&3vMECuwXh@^DpPEtn3h#hTP+QuB1WO5l%|=jA}Wxjl*vhj0%ZuZG^s{~jLjN0jaf8XLp2K{W)*EwTN0XyHnduprK4KKjU^*37B!`tDN(5_Ov(wGRkFmjn5M|9ZJ9uljj>ZjYNW<#ki<rf8lqWfw$M<?l5Kpdxmz063s{Y`MH)4VipJ4Fw3K2<(vu=HHYO^X(px2@WvVL_VJMOc)RCacS~f#ML{J#mtt4AQYQ<)nEJ7q~Xp)(vtk9Oxio{X17~4r>ZHTDY*0we)Gbq@mQ6Xz)+DV0NHdZZG8L%qaC9x>mYc)}9t700(HX4Z5%OY(`%$5q&V$zwFsfr3}qcUW&YSpu7wiRmv*(lbFU{+L=U@KuQwidRnSv9gvg;q_i8z$O_izXJEYQb5G*_F1eHJEKRm83O`QMR%PL1@6rsg|^blGdYOwM#XMD2$ef%A%Qy!az_~YT1^SB1<A{)V5ZmZMI8mC927`#*-FHYD}{Xqd`?gv1}GCwk@M<LKO_qZK%>{+KSPtg^3AN7O2LG#uA%FZM03O7S$_QHdZz^tk`Q<t3qwEB$QihRk5^Mi&AV*q?ToDQntkjHleFBmW?c;u%MRPQK^hp3T&p$MKpqfjHc8ZYTFrWWeN&xQnqUwR;e~Ewv9BzloeSt6-A>)$qB5&nTR5aimYw1tywm-Y--ySVOp`PVUpQds|yC26w@ITqQymuWfh7QnnJTBnp+y8Hi(V3O|2}dDq%nnsZ7-?XxSyPnPe$y*(nIxS+Z(HwVJh)VAze7Q)D(RjU`nYlUYV++KsJ%*e#Z_wTW9LY}(k_Xw0>3i&R!MjRw(M8(KETs=>8IqT6CNl9VE}3Q~(jD?<?wr8cE()v}D$vlX_*0ZeT~7An-DZJ@@H6t!5?$pW@&YA{l>Vpx)!RtgH)Sz0VIENwEA8yb-eZBez5q*A3clqkZBMxxSM4I?T>V@77$!d0k?7%dUBSfbiy(=?KrEfNBZSgn;K5@;2+*(`0SRM<_GvaOpE*rw8L7Rs`=Wrm?`D`wFxSkzN&$c-{;NvPP;3bdAj*rQuxYh<vMXoA+ojctv!6&f{7qAZO}B-)0`+Ostovb8fcY_*L-TVjb6YBb6%'
        b'42u#|Ek>#~#*(ocSg9=pKv=RRNfo3EMMRrKTWHmdsVXSgir5WNqY`4p6}3jT)K;RcqQuHIv__<pY^@5zBpO1SYHe7}S+-Gy45rnYwP9MY#<dZ)*(+i#S}NGA!)nH(YBshps%DcyC6ii}ilE6Fg<)7ll2awHmJ-xSN^OlrVt~?U%-KvSKuacM(N-%_wTdL01~iLdlVu^cjiRQ7WYl3LB@$&(qOr7FV_FI-WJGIJP?nI%TNGO&YN9ou)=IHP+Qy?+#<8}ITV%2ksKQpXWUXqYrr6fOqLXbVO_NyCRDx_9TP0&D6l{db#acFt5oD<?VxrX=v7<6Ai4#$%lW2^~Nn(UepxTW_X;Eb|6_!|Hm9*1PTCzrnl>|0Owx-H8lp4~aYbx2W7P4%cDW=wKWM<5=YKXS7(5#gSlG1G^+GdcMwHcZ=qR?#{7L!WKZ5AR@h_KX&OqSM5WhrH2C6<iLMWDr`+GVz8XjrH#DPq#LEQt)-4Qy*{lu?v~)Kv)BP-2@=w#2F-N>~)cXx251lvG+6Q!))Q#;G=_t5i*r#?`ScRc12AgH<&&*ewigs8*&mWwx4)h*2|Tnrk&FF``+GOw?wY%NEmQ2G*dfHEgC$YN3&hHq^;Yj5Sr3#;a_av8htFEouy{qSnMH$}I}fYev#Y*=rWXMJr^su+-SCm4b}bn-XZ%wl=7?HE7xsWKFSBY9nk-Of=ONSg_Qf*p)ODENQWuEhVO8iA=O<Wlg4Q8yit-M$#i{Oo*tVSxGIKOcu2iA+2L(#3->@L8E50+i7gnqRE=1Q!znJs%DL-stSsR$u=RjX=2v3kk%V)HIid2R?1A1S(UMsu}zATMzn23jB6S;*u+~9RTC{(s*OZi(iLdXXxTQCYZj?C#0uKBS(2%=rplJZM2)qQ*(64ctZPwLM24Z2l-gSimP*J`3dJ_aYc!0OX_YH8Wg`tmMWjMnn-t8M8yg6w7}-R!3fiS&+FNC<vOp%9tz#vLXoQ-xYGn-?R9T}lS}8RYm6)3}+SHpPVwq}7Xxfmp#g=7KR8%tBG(~Nu8ngr`&^99_B$AdUW;Sg~%Ufz?8)|0Fk|<HO$}JhGM%K}QQAssS&{&b13Tsh>jV8)w#+E8f+N%|qQn9i?s%DyPStUfXO<2m<HEfY>EviDcl?Kr*p@N#W*j8#&D{Y#a4Wg*F6KiCMveJ#V+cg<knOIRxjI0vPjkRnmG?})bTFGfv'
        b'i(-)}O|ccV7~4@96|&etwFO&IR?u4kwK2AnF{ImOsw}02rfsQ4W+==nMU1j+re<cw%WA2uM#>_wsBKN9M%k5_i8e*66+}jowz0NYDX|eKSkRJcQj)a<+cjaeT4f4hCQBMyV%P$$sVf$=Z5W`@CAFe8ikezSowlwOv|AR9vr5LXSkbnU5XqTM6+xogTPn$IOl(SNX11kfGSEsiWihE~Gg)Dx+KSjEurRig+A_wr)|sss(Wu(g)--~o+hVBNqGM#H!Awk%Q$!}Qw6LwKYb2W1Ng`QdB48OI1))kBRMu3Q#<rM=qS%BoCdzFQVrJA4CRt3hT7uS$RyHW9OK6N~X3>pI)kQ|wHa3x!7D_765`~SLD2OX9CPLOC*3BsxR$)e2l(J<rNoEox)rhif6*OeYEM+vLr8Lx&Oo(jKF_?=h8jNbFnHDmI7E>TWMVX8k%+qB_wzA76rpA(Lf?Asvf)<wBYQb9?qZN}$QK)59n8gWdO|c?HjG8SJOrSJd7An;m*0h^dtjgM0*3xQbMuSpjv~6WG60A|JWiv|JHbiW;R%%AkW=)Y=tjVKR+Zt4j5vn$}Ad_oBvQ--x)~43jirIw>z_zf|MO!eeV{1)GL9G^|sMeDisKnKQMikp=QnI$Bn`0EMwXL;cn+8i5tk|Y(i#E$x*rO86%E+0sDNUN2Vv1&_Y}q4ilnhqVOtPwsG`7?Pn`+xBlnUBlw9TS5O)aF-(@e@STT2R+S!~FJM5a}nO2lI+nn{Z`TO~6Zq^U)iOldMnHp(fHsflLHvn{m*P?ZWYwkuNw1!FXpMW{9zG%H(DrdBr6X)!Fsvr{u#wkp~-WmIg8w5AG{*3mTEGicbf#j;fzlx3Ppl&qs#%G3#C8#LKzw93J%GYp!sY>-s3n$5HuM#Cu<Ek%+@*u*MrV_1_(hNPNG*-;geFxE08mJ?K#qAX0YV$x|XfYfRXG_csHQH`}Q09H*&kwr?ivKAyMiV|$4rb7gpBtvR4Xr{_zSdmQ$Oo~Q^WLZ>YDOs5oO&CySu_lcX8f5`Ygqt%|qM0)(Gea_MqKJ_YG}xlC6p0m;LTtjxX-!Qu7GaFjR+}QDTO}q9r6w56h_MPx&@kC1O{r$tK{Ya@)fuvq$(ciJDK?DEYBgxFvXP3yW{EUrO&c+=SvIDkDkh1dSt5#QiVdWtrpaQ)OobX{l3I<UVIx8mn<QqUO(R8ykfhBTN=-?unv)_E'
        b'4ABNDmTH-^CS<H8pp<4LqS9qbltPh_8kv+OloDwY*v2HIRBa?_5-Jl$HZ00i$)PY&qAMiENKuj`2{6o>3MmkZ0#iuLZHi$g#iFA{ts2-ilLd)_N=$6BC8jB)Y_hTj)M{jDB-+TU1x&Qfuro%~Lp3vPjBHSC1qKT<QnqENvqdP|O-zj%nL;#cNi^1yN|{*L)LAB`7{G{Pl5EXLr4&)6OB88_h^WP&v8pVYVn#HQk`P6-q|-1W*-G0QYiyRWOrjdFtTIf)R?%RPZAG<BsJ5v#W-Mw-SSU*-ku4Gu(J88BgH}q>wqy!eTUIHsrps(#w##WOvdSW}H58SK7TKh0WMa)*Cd8C&YQ#`Qwl%bsMk`7xGN4TpOBBj2h}xP-O4@<7AzND&X<(UEixx|4R;bxEMrPWm%!?JR7BLpKYgUa`#?p%_v8!cPvLUv_%WRWmw%Jo+wlQQ?HEjuO)fugdX`2Z$M5skb(?cRsDzQv}O{&0F$ZJtHh+7odZIJ?5i5iL)l(nS5)N2v75)hH8O=DuIAkt{rEfZ~;Em0v&Z7H-^GMiF{wgsC^t(vPVB-+>_)<QPMvTbWAp=Q=3ipnvoD=RY=Q$|%LwKk(9O%@{CHIcMZM$$7YR94ApHZy54OJc>8+KOzmMnp17GT9kM+S6Lu5{anWGiHrzEir*nD6vHuF|uqd(o+P6&6H*&#5Q9sr8JglRAy0$woyfsQff6BO_pj(3I#E(nK45wu`6ksu}x*GW*D+$8!@QaEvZdYBPk^mZ5l)jNenHEK$%N3By5&!)MV5)Fir2S%0?<oVxpr|8n9_fG*OtMn;^?nXxTMIO*E-dmL(X($h2)UGDRgeZK7<FM#O}qvdM_7*+P~zi)9$7r4nVPER<ChCNoTIMl{U9Q8L)6mWt9EGE*6;q-KervS=hUjS#U*B(WizQBs;2WJL^#vKZ48wvth$kW8~#6r{xwlA}^ARTM^8l){3Il+4B~Z-)dxW-BEol!<!n(FrD+QUtXd8YnClsMZQK1sh33TN;SeT2RzUnu262AjLG)fgu7&rcJ0;BpXmkYLuwRXspytL|Yh=G?P(-39^W+s7z)O6(p4=tf907n9OOZk%|mOvQ)v8B{8&OV-sx~Xp06}Cf3VYWSK;XB_uRTRUnwPqOluoM!^uJt)&$sYH7C3Oj8J%Cfg`fw2D(zttv(<5HhlAQ&=$*DYrK!)NK?|rUJ^%S(S*3'
        b'Oo(c>L~N$mOGTqh)Cx9K(5_mzB?%H@$p(W&R*J}`WF#yk*xC$M*|S<pSWMEamNl$Uge;mx6m1%&A!8dBBNznRG(@y0C4xrEWLat|%8;~Jp{S&!s~a^j8EKmsDKx}QlPpG(V`ds8riN)TBQk=}hD|}HCILzinIuA3OIU%KCQ4HTu(WE0CdO>dn^J9?N@7bQnPRai5k}FoNis6pQy5K3NwnH!lR=c*Nvv#W5V2&@rZZBMA!{mRwo65sS%svcrIJ!?Z5E15l0;&pZ4CyJ5wcNiSPM~2H8lpL%NT4?K}I$<G=PIrW@y<ISW5<JH5N@tC5a%TMX*%LL8ucn6DTT7MU6&@B&5`(q}CG5qRFA5jEy2~GBi|`1jR5-l$%ir0I<_BqZ$lW1SCnDB9gLYjg*#bv~3$kz|k5;2xbzBiL@!Pb5+?IHKP%k12Lj14Mv(treiE&Br>F<ML|N8rkZUTNi73WrB=qul-V@UjUonGO_L_f>#o?5ma&B~X(=WGQCMXRDvB+lttPTTF$%`0)TNoTBG%N*p!+kHOD##Im1wmj8Kn`K1sYQjrHdxU$wrZzGg4^VWP?daMoK9%N>fcVL`y_!DvDz?Qbie(Xu%Z`nY3ouBFSlMLNseaC1|lyXw0_4v2B|cHA_Menl#ZVQbx=}Fd0Ca0Vvv*Ng{-1f^12%Ss5BcS(LG+iYkgWDp1s^jY~-&Kt!VqqD-Y2ltD!rnWRCOtgc-&)<#%jQ4uV#nLwJQS*Y42m#*lxXiSz;V<~K!l0_0!-n)bhq7h=m!pmZUrchK=)|RG`DXc<C2&Pq`mL%CS(^DjA8JcM&778IY4MmGX4VY;d6EI0h8!)3nl4L-(B%@<uvXpFwHZi44Gh#|gG@4DIqZK0w1PEjqlOsrBO$Mehv?Q^Ct5hL9cOKn&@2?msSf(YiGf7RTMA@iRl(AM*62_(oifJjUQIjOGBvyjP#hQ5Al@e*Tl%`O<?nSbqB4Mm`^WMwn*H!LqV^oQ;TLdh!)RxFqtVwKbwrWFR8B<w6vSPC(rm85Gl*mSjY+0m*lNmCtCL*PkC8F4#`0CJ(T~gDRP+2BXjHYG+Qtsx#qNiQ9?z-t^ZB;2*f=ppsW~^<r$_mJpY*m^lZMC+^Hf;&96-?4LrL6|ZZLwLI7S)ZSVuKr1C2HFOwP|conOhZGD2ry)wo2Kw%9)LmO;*i@sj!PSnoVTeGMS2-B_Nuzku{|o'
        b'ZIY{FCfYR2!c$FbX_U6bhRIZwl2&E1iH(xdtrVLTvNX1hq$)Nvv9+{`ZEXgNXx7C{)>*P>+f*>swhdWA7RXj=XoZ@Ev9>hUD$Hyxgq9L&%?8TG*^(J8Xtj-~OogN()|*h&SlG7MHKS7vY>jOwq{CF3Y?W3ulQK}PMYKy(YKEY-XwYO5Y6@a&Nl8&cASfdl6l7#kle^xa^H*M7`R0;XnPFRN1RGWw+QcT-DN$<DR+P-lhQ$)Tub#ZJg|jx<O)@B&X;PVj$+0Dpo9DSgOj)8N&1hz>rLLBdO?Pn$5QNmg7`Bs11ek~j7;Kvx8pgClTSclhQfRHB%7P_r8zwDFX0456YBZ6pP||6%mX%D#Gh)rAEU1Iy-(F#pSgD$fszlATG}>*U8&Ouqtd$ta7HyGhQIy#>Wh-r(C9u&8YGY~$rL$@lOY-r&MM{eXt2Wr$V;YvVEvB`SUiHCjm&Q)AtkI)p&8-^Pwu@V7A~pq@$}MSAXw4g8T4imJ#kSRC0H$GP*+OetP*}FZSyc;bEL7H7MuS+=%?R3R)=d#(Ev(i{Sg6V-twy$^X=)2tY)fLAHkvlEL6)|gF=ST4$deU|8cAyyO9KsqWh-ivU`=YJZB-j=Yi7+wm7+q#Et;edWw6rAD5b4t+D)3FZ3<0|O3a&N+BIn=MI%^KYgB63vW%=`CTy&>#baew&1(e>O|;V4rnV(%EvXf;Vwn<?Xxk{-+iFaVOJ*o3Hk(=)G@BM!0<9IZRts6MYQVD%WV0!@vePxDrqEenw8o$`$+c@U8e~SKN>L_^ZMBxN$WulN*u;!wm6I)FQiY_oDm2E4D`u^QsDfpzH6@z07QtI81+^rZl2ci>rI{wxi7XQ)S*@j6wxbf7N@bBYqL{T445X=wWtQ4OAz>)lTFPyj#Yw2yt(wZVnX+ivHfd1`iESAzskBwL1jS8)t7$d`Y(Z;HmaV9@F;?3&)=f(+*;!<TjKapV8LBK;qBK)O6l4vQ%@R>rTPs>HEZMcH7G<Vo18jub7MV86gqCJ$ElDF3lWJ;arqGqMNwKRef{KFCC5mE=V%W4aO^aD&Fp#lPur-?nV<d^B#U@szWwBt2O*E-AB-xTuYDr>@Y-%(kWo9dCwrDMyz_pPXHA!WOh}BJ-MAK_kghH8WGMZY-Y-25`)r`rqizeAjQK>3~wPmCeWLcAH%%UYV37JuYDN<C@n<HtOQfRi5G77PyXd<S}'
        b'YFUWe6k1tE+hT)JC{UJ&lGdn}HkR79By3Y`O<2)WL8L{ZqAjSgwk?)uHpycIRNEpo7SmAEO(mK(EoHH>tr}#~Ro&8+wT&@NZB4Rc8q~uUQlu7YFj+Aa+Ss<xRNA6rZEb8!Y-|;?V>OgX5`;-sN+c<greq}6q_&JnqhnD-Ndy$41tLr=l_JYB$V?`&Wi4vhDYj}0L1tS;Rz;PuY_wsDjcY-+vLhm7#@elzTB9t>36|IsGf1?vRg@T-m9|W+WYP+?6quH4OF)}Ut%(T=qL@}{Wo$|#DYUUBQmwVLw2YWGqhzXCY&5jZQff9UV#!S{C{Z-UjIm{+OG<34Wio{sWNHc!%TWyq%5A328i}@swWUV0R?ON!Y>cceiVTe<8m)$_YGn&mVTEXB){9h>s3_JcF^TE8S|T*H6=IgLYbZ#jWi}0EHJdhBv82fvH3F%ow9KHhCd8DpMAE5DD3L8T+eV=<#73z!$c;@C28LO%#-<w)U_&KJ%%&8wObu+a7BgcBWQjE<v`LgT5*p7PX_90xp^XYNG?a*wG>RCpG>J-0Cdq`-G&Y%2Wu;JpX)93{%-V{OD9|NI87SG9B7(^!HAsyJ*))kH!c1B+k)+9uCJbqo3{kNuOjHVJWsL@v3N{p|v;!$1VlHk{Y^G)iQ3(M_V%P=|BAR4PH3KOIMl~kJsg~L^EriU*uxN^q(rS&gR#4c+#?h<Fb2XYPY-;CCjck<_Lo&5BWj1J$Qwqq9CX$euWZK&`n%2z8YSC+AwkvF77BP)j)+<SDZKD<$skK>6FpFYr8(S*1WNoySw#l$+%4XEeRxL27wkRmcHr9o$loG_XbH4iO(56id8WhyXHd{m`ji|J3SkY}wHneFrsVy5=iq<I6Sxsimr8coxuv<y99$jLrnXE)xB*cWG+e<gD>p&DzV-_tUv1ZK1F=b4VGi1fISkxPrLWr8ivK3LZqfF5@W>B@72`MJUMH9t##sebBXx0Rz!@Go)G};=HkxWVzBE-<rQDVk}Y-mkZiy1W<h%IQ<8iJEVCZlM=ZIaeDwHs7vNhvllC8Z5T=T_t(rLjv)l1wvKinlERY?ZJ}D!yKMuCIpCw&nt{QH_+)ZA>y2Y-W#3T&%IPCfg>eWn>haVT@`5+Vr_ILo}hKn^vaE5-pIj#Vn-CZAxm$%s|^_&7*3VXktmWux(=6Em}5NjilD7kdta`%P7+WEU2Rj7A=yLY?N&q'
        b'V9{wdHBFe=HZ&=a)Gd*$%vMrl8fmE7Y;3D!*pp%{Yic&gT7sh5HAQWrG;L{>M$tx^6cn3S$taYSnoP7sr7>j4malDZJnJ(_7DY8dWZ2lKrk1p7X|znKWYVb-G-^yHv1}TXNSb9PrU;b_RJ2OVWg)48)+(@BRAHG+*b-`!Rp)iiiAAzeY7L`Nu~CrOv5hUGWT@ELlm(MUii%2OO9pYfrn27qsq2d56w*^oL}W!3S$gdk3%NMzsFQ6i5-L>FOC^&jhRS7<i6xj>D5bI)lxsyB8j`aK7RE_p#8hpW8*`?jIb7ViD|3|SW{6rC**8oYGm<DHG@4SPvLuEino364jAFEHijOH>XI^>cGypP?j1}jd;}DW+8A&kABsMe=B(zZ?nQYru-uG_i<e_a8&0Eg)Zx)MXdt;$Of<YE-`DW`?Vz$%@NTdl5QjH2}N8AW>*SYf~Us#Cwt7TNS+J#=~Hm<WRv0`Ij)mFtVLljmkT1!3lxka&)M2(8J8p=&-R<c)Xv1?GpQ7wikB$ctHlohs6+LY8|Y6_u>#;Rae!zr3r6^xkMYPLnN*$HfH8y3_vG=jtmB`HZlv?9<|wAn`0M$l$Ova4lDu#03$Y^qs}Yif$Nt)xoU6s?LwY9mT34M0*^s|M5uh-y07(ze|&lO)<$h|HR6G?6PsQM4#qCe=*VlrgBS5oFk?+D6(4*eDp3q`-xxi3OU0NTw)CN47;;W|Kyilq9BPw2icqR9h99M$}QL6Ik0?#x^Z#NTRllU~JWxrZqMz3e}oN<h65c5nEug#H|`rG9sZOsK&%m8p&j|mS)L|Cc&5`A!yb>W+cHyMMYy+u@qxQtZMVS6?0nYm{q+uD-|}g8e%9*Eo)Xv(kNP6L{@>^cHT<evea#&kqt?Z#TgkzQ)G}fB9y3DY!PZRD1k;RL>Q`uMWmQbqZDccO^S<6D;pTfX-W#vpamLfBC{GyBE?Z_N&$mdilQ|d+LX4i63H<X%V{-?mPrd0sbXceF=o<8*0ET{15<5c4HFYmSQA=JM#iYNN|1|2sWDImG_jD@jkaQ2V%tP(MQEtDF}AU_n<ix1k~D0FQiDlKYA80eG?pQvnr2EiH5xN442oG|38a!tMySx#Y*1<nlNBbbN~#jWOA=xoZn9xjvRSJcs7ZoZlFTW#6jo^p+bNl<vnxicCbp()DYQ@$V{BH%TQV&S(?v2uBvhD%h>)XAj8tPV$%&Ln'
        b'O-f@!6D_t)GAky=q7sW!8H*IcHY`~vG@)x7VlxVeF<L5&R8|ujX2B7NttO({P_4FB3fpWFY&5cJGDe`#Ghhv2DzJrG5Sk9!N{WRkRHa#J0ID&KX*SWAXwX5lYY|2RYAZyBtg<GR<=B$TD-mt8QLla2u$c_alWYt|isrWAMJ?%dOihYuf{BGTEL1fXGLKzd3QaNyQz1)gjjWP0QEr^G?BOCx#9L}rMnM5Way&AIA*fDmgf!tw-c%Se1l1;$wn=LEx^4OIo+ItbSwk(gVMRn5fU3<^nX4?NK_b*`A*NPMqeU!2G-6^HwoRt%opmU&mTbncGfa?GDQ!z7n^vS!S)xcr$}v?XSuC+e!nP>J6xghdEnt~tNj8>2HZ_>il-OfP*p^I6RTYsYMpl#sGi@LuVQgbTqgInz@mrR~<+kqb6x2|Xn5Lki3K6A_GP`U=L@XVQF~?hlxoz8`D$2CdP=bj80)tCRq|Cu0K$@Z_cD6KbaS%{Yri~kI8Z=`XHpv=7B#Ja+7Rj-a4XH5(ZERa=qgAo0irW=Mu-Q#vY!$Lrv@M%$Es1SXO=?qOhS6(mMWv(|iyLX@bqA9LB5IIBr$j(>WYC%RYt99r>U`U_I{~Ds_YSBOSEN^H6>YGqU{tS}NnMq+NnUDEPQuta>z^zerZhaN=5B)<*x8P=Zn2*xQ`>CY9@&R}rypZFAm1>7q-g;42%RZ=!aeiexo0A=TO@C@Z&veLGvW+%iqI<gB4QPxD>j-nt8Jqi6-@#urA5&sf`-_tFRWEpXsLe;N!wsAXg!jl#EU?O$vnChMwA^UZy?*dhk~ZfTWyNKtY)mrVz$a`@*SY8Ru*A~NfacRtm~Z`c=}<IprwAcO1nCw`3um}%mpgap3dbrLFKk6HlSFd+haC~u&cCoNnM2O*SEW~a*05#3MW9g@}g@18?&nDJ)0sO0xL+jnG;k}4I&R?DMU+LNN6-JjRWX}ywW_?DRq?DRkaoMg6Tl@8UZ}KC4UkL(o^i0$x-N90C<4AKV*lv^VhC)tss1iLaXWpp<A*i5Skx*A<_yosha!E(|nJ7;pFRMI>D+90%<^_NMcGCpy?^-0Cb9bk0tUH@&!5(aRPB5Vg$vd*vCKzkn{^mdX)7kR4LmCIFi{wC;>Jy&^kv*TLmJTS{0#PdXTn7=1R6o*pltp7imV*-Bn&{lOicbkugfD#5E|G8VOpe&`TC6G_^$51(u>('
        b'(N$l$iVDdxn#(ATBp?D%PXGh||9}GyA@_OpDmMD;y}q;F4UMxmzP_(V+b(z9`uM#UrtggDSH9Z0qj$<Uq<wu`j_HKi+mI)t*EhM)_e`Jw0LkS_S8eytM~8cy_dcE8+wOa>It2oSY`3^Hs&-=Pm|f^P(>Dux;0gBnyLxreeca{jXw~)M*WY?QySu&jb>L_dQAP`DRhhEd8v1l8L|%r4dSF-Id>6D+p0FsB-GBfAKmh0f01`Xa^iU`-ri#`<0T6EcfB*n`C;$S50qZ~j04NHrWi_w4uUj2Rs2AJdJr_)0ecx^Gx$k@LoB%pd0#{R6M%w{=#_w702Igbew|8JN04N@`6J~F4IaLbe0BI7oz+YfAP#tKh3JNJr51;^cz}o=#U;qFQpa9SS004JxsH^I#+NA(dQX@tHQi6p50Q+|U00E4!DyX0~U;#CX00jU51poj9B0vBD0QcAc0nh;<KmY&$0ICWA000UAPyhe`00005DtmX?-Z4}MA@y&&uS0vsb?NNv_qzk4j#+{ad%l2u_8j{*)j$ho*li3ggDVROVj8KikZ2_(SGGye01rOe@&LUWDsIlA0_?V0v9__QXstxpX++lTiUB}S3!`C-NubqIAOeZL<EhgG%m-ZowkWHx2X<7X0;m+B4sETq8bMgYS~7to8)S`Dv@Nwp+JFE6002zYpeRrPEnol$l%U%p7RG@<QXmQdDM|_e00jU5Pyi5xDu5^e00014j8#O104Ov7Gynhv6aY}5000FPRcj>x0FVHnCZ$TMwyLXU0aaRUipyrJSO5@33d938YJdWTN~n>mFscAHZ3SgT8)X8UX%wh{03_Df(L+I?+AOL8S^xk6O#w<&%L28HfY1_TH8rVKN|JyAf~i4GYJz|S5Cd#$4Jb%5R3^<-*{Yx;ZA(T}6jFcypa7sLR4Rc$3KR+o6aWHZ($Lo1V=GH!N>bR;rm)*+tdx~0AV>fKtpwXzHnd6zW~$m)0$KnCuoMP^0!=~)iK!^UO%h2d38Vr{r4mEc1OiV~l8A{lPbdkgB@&*g>YkCbfm2dSA}V<xYLC0$IkE7@(;96yYSR{QDsq2+-S5K1>Yc@vFn^zcAiWm9;{Gdrn$#AyP>9wwv05aiO_orQ+a{T5F%>YTF(F#nLYgK@Vrp1eXtN`2r8Y&fN;FNYe<xUeS<@>GO_iCcwQSl<rctO`Y{IgZBuzSUhTi`>Rz6vqZ<fkv'
        b't1WF?C88E>M%yN_qeii)))_aQ?zcjlMkW>sHnA}c5|T|usx6B@xct8IK|?M)slwBv6YGt%qBn43oy@oU-%BdZG}7A?Z*}yi`y3oa2o)hoJwqP%+9$p3&JCM>rV7MEDYUYcmZgT8Hf^fOtYc~@Tidl65J?cUSa*K93Qw8Zp8CQpgi=63fUvzO0MEMeTVP7ab((tX&obukb#y^8rZy{Wnmv-fUw-(m$@558*|SDl3JG7l9`2UmG!_I5$pD@}m}#8W=BBQskhBe@>&m!ujl42Q2l7G&^T+RY;qf4iy=nD3Bv_-iRCT*5J9ls{(53sORkS3o$d%etw5rx9y4csQ4c2YsZM`j}q?MFL8aA?<Q*P_E8EPUb3dY5vHVWG_MT}ZA7>vB!S}{b3z^NjQOG?H<Ni@*HX_&-8rrTQcZf#>wro?P7%{wn;+LeB470laVMr}r|up~8Yp6*bgTME^hTOYBVY_03_)3(R*W;!!^%}lJreHi2mVl~Y#&)@mpzKd%XtZLPL$v<~zn60gqcG`<#HY#I(VY=FxBCxHttZE8+Gp&^^t745Il-VoGT-hy1XtA~c+ZxHX%qYgxnA(eDWVPf|zH_Y++N-iw%9Ap^f>dX$_X-eXfrxx){%R1PSVDxD!}Nn#`SkvagUsV8jL1!+<FqXctruZm3zAuG${%%;OwmT=+D!8s$x=OhYOSBPt~G!0(F^f}gS^))G6VfauC?psfz&3`JIk61YNi)7Q5mTt{qJMJ^@H|Yo4x7!o8|9w+q}9ry7j+WXw6b2J{_P`R!x20e?ISA7VVFcEEay;o@JsRGfAbTrGFjS=@v0l>AtcPBs9JCJ2eR!_WnPll{h@lU#8PPn>=}QXtRDswF+u!NT3#TT-q#3oa=qwX*LP&sG9ov(d%8hxBF1ve0|fTFQ^%k3JO9j2+m1h&i=SZQj99yQ61lJcIK{vjEq4>8)*bp->IV^f*Ve9_g^v16KnxU#z{<tDyPn2nR~#YQEWaYlN2>(RGVdBta{ngZ}CL-SG7&0v3cv8Z@)f#Ct%YXWF)j>RA?x*YwqFQ2D)n*C`L4GwdUBO5P)~vT2FsIN%I%;-x}~Y7q@55)ZM?HMVO;Py>lyco3C%Wi_ypzQy^7^_U)43q77TXU%l8;^edGBSt1B1GBQZ-a@Bd_1+-GKp%Ym&wwqGdrqQEr?)C8d>{{O|7RHy6oVh7V+f$}m$Lt<T@|@R8'
        b'>#NH4X@HgmCXpl*Nq)6-qO2)zE=Jo0v8xqUimWow+P0%=ZCf@_$^?w-S1?x6t);RlwF-XwtL6;)!M~Q@vo?Ael59MR*d1-Ou}0XUwlbBQ56QVRRBgYlwdMU<*Uf`v43jdRy%+{T8S?-m|17QscdU}a>Ow>9e_R5Y&p+R{({R0h%qQwc@vPqaNAH>f6qLy)Sr~yJERtA+3P2H2g&qA^VHT(<RY1$Uug&X4ecfj7eD(H3Z4tC%TQEkOQH;thMX0oul%Xuo+j#inZSgm*UOjU5x+yfK*4OyE3V;h)Z=Dv3<%<+*D;nKpZSdWu^ndCeN@1n8NYYS|5>kB&m5V#AT-x6#ZdOa%rRhz{(|ItaI@wQqq}G*el4})tigt<!;E0jk&A3g44si}4mc7}{Hp<%yJ%4%6WLm1n%HxIq+M}>GQ)OE#YiiRzjC3h2Ox1}~b&tuF?JC%nHc;5vwELxY1+~6b;eM@an`qXHe~)LHHj5Z7QC8AzV%DQsSu7<+Kjpb*(ri%Lo8haqDI~UL*2es5=C;LZHrSnYb8Kr}H5P+1>D2#?<wcFQO-8E$qNc*Fimhsmp|w`f(9*9v5*Sl&y~n;2uB{g+C=P@LZ6QWU-Bat{mdL~V?ZL;`n-((7=IJ9cVuBVfA<bl?DH{bw0o}q{I}+eBi;RxhVDmu9#WvHdGOr;<DG>n~1sAQQKD5#ux4*|fpQGvN_s_Z+$=LS0cO%+jg&Pbigb#X^L8bfGLe2AT)fs+G$qgti6&6%f(UWDf88sHvZEw}NSd7hN`L|8WkYL0*cYAvMzIpjC+)+<%PAd;f?|19+@ud3;6GCfbwjxENKp>i+HH%yEwQj}9a8-nRHNo>C*x&8g`9-B~qz*CKmFBd+Jq{KYz1x@+XYa1-+IQc5KXp@&(nkBSxuu8Bmid8sZRpWPke8WpEj`_DoX5>@TxjUBgwMza58<+Sp$iuj-}fCl%D}zZyQ}Z+`I~(Vgci0bvaz0L<R{nK@X~YULY#5#&la?$X6riqcXFg{B?!{`9-HyhK<@OJeZ2Qu#z|E`ah4>4iz3KXzpbNDwJEDgA+}>hEJF-v*vn!PrjlhaLq;?vtVnNt?{2!q3dquvxU)n8q*#1nr;?+ei?7Js)v9STMU0_FnK_(*=|o_A_pvvqgFC2t(fj1Mhd+N7Xd)z0W7ebv50V8JEo-9<8nL#D*2S@E#ws*xC0dO@hN!lIma<VZ'
        b'2CWp4i(!&#4Wnf@;_0Z{ByIBwfdvSNi4JGnQh2{p+;X5_7GZ}ZXX;TV>==<u)*WdbO~eXq{HBUo6;joOEJ{`WWyUHC7Ws5zGex4wiA+S&no&RyQAB|avXvzy=2THO<%XcFn|gCrv%crCW2S1|Dv&@%0>NSX-odR7WQdc^7<lW<Q=rPxBN(w(CD;x_l4f>AQ|lhHdX_Zq&TBn7DXFi{-6>U#Mf<?r4MtWXWoE^zEUb%dibzsa%>1x*g)y}@Y8_C<<k^+^&RWm>w<4ycELJ6InM8>-VQ0AL81<-+>btu^)%%Uf&F$&yMC(uT_fNe~nRJ#S#a^XQ?z%IdeRrQ7cc^h~ASkT{A;uKWcFS2{jd$0DNc0%?#$oF9JEy;|zt_b0<caNMG7wR|Wovc(rv0yL3OiE*W`;dLGO=XiV@RnM$zswIHT%Av-b(#)jWZlt0)=<oqJSwRQV`?|^(zY5Cd$cSCM3!fYTAXe6{5-%)GAp)j7crO7iAvk*W&B*wel(lSC@tA??zcJyUiTgqh$;O0{No(n-0CdW90qq^zVEuJ>2^4FBW*~3X|ZU?w5z*SNC>%8f*3GGDxryP%ABMBOM2Q=<IjN+sEYf`1L+M5Je)yK~)>g`q{s>^rb3$UHaS=Z`UY^ipUB<WDz8Z=N?ZdUXbvNMS~>uqvk5srb?Ql4tt@%I7<pqur{&;;y?vD0>n}Rsyem$wU!Y@B*qkiNtGy3J6z2?M{`VwwvBYvk{$<+vd-aCa91jBqG1v?lyR4Ay9<>%G-2e?Mj)Th+QIvLQ-bEf58Z&rbGiNJ=?tQxyWYEX53PuG0+nOnknOo4Tmp#Y0nu%~I|{18GdV2w_0`EL9^MNUA~G6;)XCjU2&gR{PQ9XxQ#XxW-P*FTY_hUYWoW#FutfqWK^YFR#O`h{X<3fq#MOc#$UK#L{oRt%K%j!b21HoS_T4+OnB|37ha;uy&tCuDIpd_hz4Cka2Kc{wr+3sZFZI}{Cz(b($zv1&WC7iBe1XMY$7~AsRr=H?B-E$vy?oouvFPe#eJwg*xT26T>}|uDq|Ib?8(LJofcESnYq9i!oAzzw=MJF1dHdDO_4KXK%c~Ed$BmiP;baE_6oh#UVe6o)l;Wklbk%TD*t73pc;n24Q61*_^}WkBISa3OYNOqN@^{{&?t$H6l(sHskpYuq#V~nx?9-*Eunbj;1fDe;O{$Lk+&yDyzdC6;(htog'
        b'C@R&5nU3iC&&KTw<p8_gr;cwkd^B|wsn)E>I^kcsY-#E#lbDPG+uYIOoLdaQ?;g1JJ#_O^<l|p47*@q)x|c9FiW`ip3OQ1cLkDzS@y|I%%qk&O<>iu~sEEW>c@|1Th++~>RzYB^iAtY1$Bk!FiuRkCkvOr5YJZFgvLz*locOjcT4K>v)A6)Psx>Dz#?{SK6=PM67~5FeV$`xiP~;X_3CP=AGXnw5B&utaUo(|;7+AdEOU%t30;n+<vI5BidxED3FRY@*c<V#0kvd80L&=muDpESluI|QxO*zvs^O4tc@kUgm7<1-VG3r=31I)rAB8*@)mM~T$7+K8S(zCk7!`h;ZQDQ7@V_!D8TKC+yg(>P}1!6wqDU{SIC?Zkq*yRMNqar(IJdPAx3fVH0B$_HKMqjTh*I231YA|7~bx&^QO7x|X5=Tvn%T=(fZ_n@EEh}T^-QI1#XAJk;&qgR#Zj5wk4O=S}wKW*%+_N{c_ws(-yfMAs8!i}gXmC!_2%!mSYG1zIc;`1prrLm(Q{BDl<SR+2*-ejF`g#cpAGYFZ%#&8q6@_Nl+SFFXQL$AUV#dVEqK#%&_uYAnQd>3}H5xUsR9g|OWlgq&P@0O{CXGZ^#h|vfMXd(KTPoT%4P-OwPKb81Cn1W^Sfwsznl&sXJG&?~F-?|RT^BpnJ$YrZTV37!nY}YB4_T<m5zWVO7B=cL`R{tu_UiF3Y_mlY$e4u8xnI53@JBfuWl+&uaw()vNj;dvDoG*c5IKMoFrOYS7$-8@O8mjJ!3Lt|3Mmm@ydb2^im_A_P*Ms=>WwDzMq%w;l}3XOYliyNQQ36E7@~00mKUi4Y{~+n=B5zV&&iW8d|WoA%1yedSEkW>HyLS=lPus*VjYxRESthi^gV9w!C6g7HkMiR-u5|E%DUn(a?K`)vTk5ee2Lv+%HBs|$mxo~AC~J@6|@@#ds`~I7qh;1QXfs6(<>^m7HU=nVp;2WnvWJO9o)$(+E}pGkw~yr7DMiCN9!LRxkFwctg7K1mtu%bJ~)?N_NZkZm6e2GR9TzUI!MDKXp*BOe#^fb?{h;%B1S7kpu|*bMzLBl8)XF=w%UX8G1fM!6}B{+NutI|D*3kGHrG7XB4uw1{B(WSH`6FJ8iYx6Ymsdh*Ej2H=|#SpK>N8$1eq42Y-);(Y>~>}zjvD6R{U*zj+Wms8n>4GMYR^Tiq<HzZ6jh?m87AoGK$%l'
        b'Y-*y^YTj#d)sn((1+rF%+KigfJFA5hnKrp{*u}J(NZS_087RfJNUa+tD-jhMHi*<oQdCAPZH-wqL|a5{wa#s*)u|hGn{W0GnpuxqH$QLF_v6d+?%Q)~%C2h3zH+os(`eYXDkIBuqA{eTOq*Rz%v%w!Hn|pzh2y!VO@k4QL{=+OX%*errmWJ~`e&ooZn|_iV784>SlT{SxHEZd<u(KILh2D<r!q<<MFY%`)-`6z%%;Zlb+JV#rB+dr43^m--3`dyLPwei*pdZ~f0;S9m_>wHCJPp#(TiBEXpOO>8!B51VOv`zEs<K$qiSl|s|+Y$tkr@-D#2T2YS`7b6}1hd$}pzN%4KbZ56PL+Duj$FpPuG=baYl_42uO6pj1j`$x$te+9PT;2H3TYq}Ih5S&A5}Q*D)vm5r!SQz?xs)Y^iWrJ1osY--XQ8jVGQHd6wO)tMzWRyLB2vTaeeHLV)L8nueFjfxaztkr_HDYmR?86lJ_Wh*GmsIOIu2Qs0UNQ%h{P|ks;>Pokn)!9aoH5pvjSIxMZV2KmSF!x@e?%g@M)=DJSs>?qkrb)dyVDnkp#@%5%w$xFHW=j$^0c$mdwQTf0a_1>+UTr4KO^8cFHZ5Y??(C(sS@PUbe8jsG<^!WOA!`&?#a1k98q&(zgJ^AR9?CV<+Y<S$b8Qu_Rcn~kn`FU8ilbPmF_RXyyxiMH+f!sp4NZ#8PfT=e>vg0JEx#05vD0m>7~P9{G3zyAjkRXgf~AaAF<WAdEwL<SqdgsLYOkA>iYnSZ&}VbIyP%{&rYJ8S?&$>&`P+BERy@N>QwjF;?-R-e^$7uSg~m`rlEq!`^ZU|Ak0;igER_RRH+7PCPm><D)7k-@eL~<$qg*>eET}+j4$rCM)lu@qqTI^CnYK~$poYW6rya`JLTD+}l@$A6@^GTYL0}n>HnMpnivZ}MnvJLs{I+}CRwz&kSBzs)n^Vo@s0u+qDh;e)qBg8X8Tm!nf%V3+5S?^z#Y~c0bX~9&ZIXyH$=I%!rj$e@22NztQUJ1Y1FEdgrVqW%wKAHqDKlcRl-oPAcdeX|Rk9>N>sS#MZBaXQ2RK|WYObXdO808!m^DUsTX5DsT-z3+sJ7l}xm!`THptiA(-sa_Wo+6@CRCdm=~p9cq-ZM}?yIXg7X^5n#JGti4pa`}0&{gC({@eP7iU{WhwnETmWtc+ldRF%bzgOHWW|0;#}T>*OjT`W'
        b'%~7V&^6aOs>Nc7ZB8`-!YVPes$z-kxtD8u7U1~tf8o6>vT0vzd=OSj3*)*CoV#c&>^4jI7(Xv$(Xf}*k&{)`u8phOKRdmE{Xx23tu~v%Ts;)e{NR}i^7Rf~g6-rt)2HFj@XsR}iQb4O((PAjc6@<3Z+M2S0k{Og{C9<<LMrx`GnNqY<s`qDu!^WFxv`NlU3;K%2O40b*^IPoSDn@NT%LDT>Jg6yJ_;7>N-0)%u%@rm#uitgA#eO$7zagVWJE`4_9HR`Cm5NBD6i}6uqOz?SCgdtX=`GWGv~7FcSDGUw1Z-M0OojJFb{F#w%9rQPugx~6&21HJ6=Pb{EYFtX2ui%Grja6Kz+xoGfsuZlVac4F<a_p_iJ4l?aReG7QbSRD^?LVlaI)4;x~8E+XIOHe+O;yZ7SL@_Sgl6ZHliyU3c*RNR8=OnHj5<{-F9r&qSR|+TNE4iW34S{SxQ0sJAU_i;zd=-z9F@hSD>nN#U6D*1k9)l8?4DP(9AJ)x|uqSOts6bX)Ao)DVk(#7t5NXZ<^e#%G;ZBdR61N*<4#yDYokeTPm@&R>rNeK}=;EDXEm&#wgk~7TPhaRbv*5Xj5ZlEvZXmVYRg_MK-i-)szOTY*QGajV(saTUN}V%~)+lD^+D}wP5rg$-QA%+AC<*jcjPB+iga~lVXZ$V^(2JwrVpdZ2HREXIl@){Q2f%>l9(A*#6m=>ulJg1#HS-SW9I}Y)zqCO09vJw%S38Q&CMyd$`H1wQN<g*;dL6U{=VjTD8Bogn(%zl43{&AX-Xf6j-X3#<grsqA#}V^W*vPb(MWyxkZT=-C_tE{r&u!I-XBL)?un(MnS!6!|piVB2)UBS}%MTm&NCPX_u^(;WINue{CxMg$rqQKJft=N;_u=|7k3L*HTG4yMIuvu}zB2l}5_JB!q&Hg2~Ba4}Wo6>(G*U2&7Z*%VUO8fM!=HpOhfuh^Kyf?{{rzu@P9l?ZrkUF&5Y5l&;X&`|EXk+^*TH4V2Vm!qj7IWU=Y1Yo=e0uQ(g=Tb9LaE?lCa&S7W`qgc_2F(X#Wu~LthY}lcw#guIl)>CD$GYzFRs6-VL9-XdX)=a%=!U~-SPHxSkP*RJ2cG~8PNl|NCRzLFORwz*#2{N`@Eu&>t%BAcM#MnSQ?Y3kDNtgmMLIRLH*Y1=7Yf~;ov@wLGNe7>P-Xj#y#oefOsgK`WUR`;{td_*mdj~NUnO4=Y'
        b'EsI#IC{P_|t+DMDwzAr`OEEH5X_0M^vMFYhX_GZ3$rfa3l%~pS5M<c4HYnJ^P-6*=s4R+#U`i+Jkp@Xh2*yN)%!WqB*2StTMvb;Htw~e)`_{GW+iCYm>q)Y<g|ShqZ+h=dm|8VOl#LgfnO<%Fd-?0~=VM~iEE>^9wGo-M8n!L6S|YKv8*MXIqT006QG+Fo5sb~Pjf&fmTbpRnP*QEE#i}Yc*2db4X2{tKV795O(^asgYz>7rpxUHt7Q|~MY%OMNrB*bVsKsVlCc;+KR?4etwgoR{-5;K~!RhS==+(AXHdZo?u%jJ1ZI!mpM(LPVV=FT~Goh7?-u&a$SlMlDBU*!EhSg1~jY%tPtZOEqYRr0KnYtLD-*;A~*p|lY4u(<Bc5B=pmiimhHI$o5vl$suSlBjZ+Z0&V$+pp2v7**eX4Dp&5=$FNqS{TUwXAKdnzU<eD8e?4BwE<E)NQe=QMQd~F<7Fp6AHsAwl!wd3Tn(PNLvl4wvwAAwJnsgv}{`zv5jnPQLSH&B|_GrTSc^+Rka4vM5x-vi$oTTR-(2wtW;Vy(GXU#t5K{YF$-!ND{7VOeAl+KT4iK5Hi$N&pd(gUHU`vI$!wOg+HDJAl-jnXRxv`cwHVcgYBILirfO=~DzKv#jjdueV_3CGDFs@M7SXniq^;?zb6Xlp7ReuT-JI2Smo}%fXsvCwtwtzQ6q8Ac3d}1RsaT~MTAK-DZKW$_(oKtGn+0sOsTFT$3|X6Ez-l!{!xUz%nzk!!Bpj8D>9R@@v~8?yV#TV)tQy+IqS-3aMmEu{po49S)kSS27&a?ZCfi`z)=gR}i)>Xu*o~C7t(!Its;gnKsw)+=R;mMSjkbnXMMW0?hz(-O%e$Tl4xoq&Mv4nvHM%Cjw|7{p*K#c8+opc?(o9C)6Y!YzoJU&}X_HD@dgcl?f~|v=u3Hu@MX|9>%dShcxW?3Kr0Lf;Xv?^{x9gb-gG?$EEJ!A)GYv+tno4HMqbSJ=ZAGg|2q@bn>26VXe){GrNd{3-tILsM#@j~Kq}vMU-5V`xG@D^YQ)O)!sw)~YV;8%1qAOUU+AXwOVzm`xM$%TrTVrY~VyN2|i)99{%??{DFru~;p`9>wiWEyxs8CQVDM4FNsVS9~NTFCu5o0AAL~9kd>fFYxC^=A!NK;53!Wnft$>Rd#ICiMWLjhV1Yxuvv-rMPZwXT{eu_Dq2+UBjzWGIbECZd8A'
        b'#!5EOStQ$1YQ<?H*x0$Kb+)3LZ}VS!jk_%RH?2dZu5B?aZuReMYj$>I+ALzyV%@aU-E`FFXx!G`7TDO@u~s#qnF@^rTCiD{HPdPm!A8kKt1^^o6vbxESQJsJi(3_qQwv&)V8ojXWVVI1Oxr_ZZ5c+b8%2_ms~Z^AB1NNWHpa148j9N%#KmUR+Dt1NMGT-;ZEJ0vbdbs^va?oWr}^g<K~0sJYZPr;ce`WJskUWf9XG7sYkB>b^PLjjs$l(_QI?c!>ocZ8&84!lD`G8*W>#WG#aaws<Cciu@7GoSu1~tuwJQ(qgYR=~EYGf7xfDpCe%f4CMc6;DA=D^~e{Gb4CjFtOWci#v7f`w|t2#=9-1Fw^M>SG$f|0F7wUJRl(olvVfA{#_@&U0wc|@_E3^#P39@onjO3xlRWYa<m{nvPG`$~x26TbNVbN%=1`^^@7eWs<sQ*4y5BLoEx>Xbn~|0nyQUsGg+P*Ms-f-qIx73N2hxxr|K4(V4!a6GM~xONzu0jws!k3C=WzpeRu`(Fgn=a~=LB=tm+ASn?Qixwu)Vw+91GMi`>L}JlK#@016Qqa+))@+KJSuvEN%`AjQg@B|{L|-W9au)AaTE!6rNYP}eB10L1W^I35grgRjvt?1J%2fsPSSYYPPkW|ScA!>nwM9o#h`qKsu^7!?^`=83Wn@3WEK6JVZbdaUDooVUcN|tuaZ1@iB38Me^BXqjPS}sSvt>qEB(JArN|0>EQtsfXL=u^y1{4!X6w-rDF{O~1G|`Muk_jlNgaE>nNhS(5F-Vk2sf~*mD;o(BTW?Gld7_|%5r>;w1%63UtuPWrjA)I&TXKzy?%TGAuPcbld5c=%Q}XKd`S-lxvnbYNntR^2v1y>h6=I78iU>}(-AV09$O!68hp%r^jFDOB(8(p0g$RmnefitvCSX$mGNOYejVUx~Gha6{mo?kds6A%Jvgcv<t|urBWrq?jPvYGul=O7#b6>I3{@g7a=S}xq(I!HOvb(n>l%!}>5it}@#*)d1v?fYq(MTjLg-p<B#$^!}8JI@c*^;E3-Iie%Pse1I`L)PRiY0#)a~f#L6^qKG+nUB@sEtJyilmCssEH7<Eel4IZLv~R%@ZvNBw`|sb8DqaZ4p#O7M5g1G@EFRp$VChi%c<%EtJR>DVUbVh}#ikzuw+dY-<xrEs&<ojgpZc)wxIU#NX#vU(37g-6*LnY?BdUN(^KZ'
        b'NRv`Xlx+f`8I(3GriRSGGAI&Ef{~D+A`DX*QJ}2>i7}!=DuQVxCeVf?lE&G0e<in!#iYI5P(=|%tjwIQWW|l;xs0ib$`jl@ZRor^TD{l0sF+cV(IXpRY*8~IG8!Zz3W_Yy(WusqF`=VnB29`6l?(<ZWK>H$`EN~Mz28mDyMB9kr6kdTC}|BDjHMwlrUOJ~kP<-x(<Ic>B_wDd#w5`d5|9bDG*M8^QKXX@WSE#mB*=-THlZ?9%)@LHr4)uLOJXWahC&LIre+dGOu>+qOE6H##wvZ?K35Q~T*o<4GbIlt)-<G52z!!>8?5pf6&av{VoXCa(+Y^tQz;~9DU%^!hK4LDG_q_{BFx!@SlEIG&MBwc*RNF+Z50^M(vo6b?((9hCK_x{)zJ}x0EtPZGYptUem;JE$+IRf_q)Ay6pfN-F=Wz>6L)u-+!vQr%wRDoQ{B?((9<GFP-k`5BIc7uGF{cwlPNO+CL#)wDGlc4#8IHc%O+Abh?10M8A=)xMva2ShP!oK%+?b{Ce)Y;WiL7{)#~pek|5a+`|Wk+D^RC%>)yMrk{U3|LNOK~vQd&uZflexi<ft9jYv^*b2N+*w2*54b=@u&O`<gsh{Tx0RT!})AIB)MSlc26i8NY_YiPBK$r2op3dt%!sGy<ic1?rw736`+g3PS7*vVK_7cjPh+1R?6j7<=1l%^#Zh@%>Fv9hcd+GabrXh^%aG7Bt;7(hf-j<|L~c0^8=IE$gQs}=|g3~8JDqvjNWmGY|Lv{G>kkc3rKT%($u<E_&*mAdT`{QG;xG+GF+o0}$;LX_H^?lIi!6=ewv@4MZ0OJCJqh73`lM78+cD#arsY(@=5v}y_}EMmoCOHpb=ZB3HelxoJK^WJ&WJN@H&n(~lSVu&VMDTdgSZOwBtQ@0&QHQN|m-Le+f;?=_j$zo_!P*}#cP3!j2>fYtKV^^DUG-@pyVzpwbDmEzFMHRInwML~jptX&%jIBn+YH#I@)iGIslo6>cMX|QUnW-X8jFv4LqO@&Asg)8~)-0MTG$Ls##e-@qQEDx+SjA$Y45qQ8TT!i|+BK-Ht7fdq*vVvpCMjD}VK$}r4rxu5Z56WFRWPkuv8jfv-8a{!P-#)MD>AcUwqe%6*4njEtZFnCjkc(*qitoGOv-GnnOMpVN-~=%Xws}u%}u!+wo7KLp<0@rhg)o{Wh5|G=B`FIHnkd!8Z{eG6_{2H7NoON'
        b'Wfs8JM#Zgdv_{Zc*2rSE*sR%2m9{C3LnCT7--}|~vuqa7meD0qtwRd2Fw+@i%%cfr)rA{Y6|*v%DVbYhu%RV3`sl3Hie_qNp^7l0YBp-ZwKmx*rZP;~({6=hQ&X&cuOhH0Rt0QGZ%z?a6{OLGNR5L=#;Q%D5+sEbny~;y5pA?>vQ%tamh!f|En`&ysf8BBq{L#Vgejp~i(?dRLJ<^HYew5-%&0A~Q6+5}(N;BMZKD~QqG3&x*)6tK#+9ag_YIznLRhA1$~CRBuv22OiZY7ZZA{8xTN_&uu~ZtOt0OcD#+1_9ENq}`#Msg#ZGfsYT1dkskWz$3O%YL58)({$Sk#pzg4Q%!Shm{<tfj2hOvP-P(eo>|Q2cSn*!PP8^2zh0jmbTnSXgY~t}`ZOWLYGd&{zVCJ_T!uMl7tsw1pBx8p1<C1Y=-{8j}p05=4-sHl-wENmR*@Z9+k_F_R=<sF5;3jLi{f(3s3J6H#M9DG8!vXwxi)f`|qzSjj4*Y+Gd#B!wcOpq7%0Qj}W}ij88jX)#n*h^S_YjZDb}W*SmMZ5lL~K#HKzlz<JW+ek$eQ7Nd{X2@EStXR}yiZ+=VENdlECXq@|O^n3E27yebX(kDx35Xbplz@O`28$s>ENQ061sK$rN-<HkDl1~ZMl}>{QK*w+NfISRw3;o9TA<NtQzUE~5u-$8DAp`u(WY3mZHS5}qiY)0EvVa3sWpwGV^U*eie+Y2+Kkj;TV-luTQOCtHp!yZk`|j{i)hibTB6p>$+T3=Xo{rSC@WE;V$nv?q{4=wTCqyZrq+U#f;Nq)){3I6RT?(YjZ#`R#jS%C7Sd8}VAf{Qs~c+?#?hgbL`6xlV2z5R#aj`!sH)MlL5-;`MyfS}0<2cX+AC6-24+};1~Vc}5;D<IqZLNfMzltaNm$WntVN?+8pcF4Yev|xQKK@}H5IXv#E-`%5^EGi8%?7#4YdR?fuR#9Qm85@jFlRKiX^r+*u}A}^3}>VlF=9-DlMSaC?gh)8kxH{18kZx_^n;;w>H@|bLRY8eU^=Awi424*3q`g+v{$FBsNyr*S{Pw^w_Lwu~?|vVU;#QOvFNLXw1Nrn$e73j#@C5O=2|#v9>5VZc$@e{7&msS~lBxUCvfkH%HdY<UKl3_i>fAGN2P`#>TayNFZAVs!?hrZH#PN1&u)#p*F_02{8g?g|UePGaD8L6&j7P0hGdG(Xu27Sg5g9'
        b'!!5D4)KP7Uq$!m~ESABtV`8S8O4&-;4WU~gt)aG~1*23|8y2x@BUu!z#+E2cEo@V5M6ha$Xtu;+sw&B8G+RYr+hVl=6-l<TRR&1g2Eitxhr4amv|Dnv<ys74v_WFgsw-n{nXLh$Q%D<{x?-Z#S|l=>EfQN9F}6sGD{NI7l&H4F7&a=xYK)R?iZvn_DmEg<loL_0sW!4Dix!GV)fF1p)f(0)p_>tHv5iKJij9*qQ4%IKi)>o3Y(~+F#x)yaHB8zl)(vV6Y+9IF4HndhL~LXV+A(ZfXxhfnsJ5u1R9jI}YAC8UfVL_KDB3EBw(Pd$W@M5!Oluh0$*MMu7^1{kDvFJ<lN%L_8BA!}i$>NhP;HFFNTP_M*^!MFs0~F$Nt8oq+EO*7)`Zw9gHo2GMQH-Xply}0R0?Y?iWRkDnkbTsY-nj%s0|TORBagADlMdt)ssYOHY*Xe7K*VJHKMH)YAVre6jEbYsJ1L@M$l2VNYP@(wk@%%5vv$0XbWjAV;YFDSv4ArV_2Awke13;Ry2&QTOqZIO;lp2sMckoYHdc+3KV(Wg>21Pi&cwcjBP+kYNKe?ZDtGZrFJIU6t*h+oso*7+DjUZuo{ZdwHlS0m{V2?!nWz3ejUDw+&jPQ+4L(su&mXyb*-zGxw%ocHG-o;Y=l_NStd8^H&vOkv9%SCe)b#I+OsPeMrvv^Sy7m^rpZ%kHi-Vc@0Z_qPVemhzkdT-AGXZO%~-4w(pI(&RxFVvMx$)D#WqMQGMbgP@88aOwtYwi7^)>_%h&O<>xbUe)Fh@;O)6$X^IJ`(Wo&%?y02us`^hWXrLkVfT-!x;?o-+<!z41+394<CnzqcQn5|+qZ4Ikrjj9_qfk#ZR-FF=;g&1K0Vj>ZaHLZ=N&6d!9?$Fv+!AeF}Z2m#XifY+fvH5Eg_4$Sb1i#bV3J$l5tVKrt?>?L<;+13TyY{{B?K#)h+GW<}jDD%V&bW}QCHJ|#nlWv+S1U>^^|;`aAS9wDT&hYa=W7{B=Xc=!eb)DLVZ!(NOdI~{XeyS`@si~>tyGst^vkc`51XV;bB18@>x?<he7V1QmU)%F2!=n?%TIi(ZHGN79A{sqJSszwR$jOZXE^IbzBSXvutq9_8{+J9jZymGd)543pmqEG@yeXhLHrbQECdn@w7XKq(P<^DLh`Kn+}?rnZR+>)cctZ2w4?HWgFIW!^wUzLf49zeYpQMOaVsjX'
        b'EVp<TT|-5ARA0~R=-yx7zj^oPH}m(&weyz?8OErnpF|Q0ldP|q=5oto#7(n|P~I<VT+nFy+POV^5o}MN)_L-Y@o@*|O?zGwB7GW2v(%|^YY_0S3?r%i=QeYZv1hn+&}(!Z!71Zjw2oxmb1l^`^HBx2da4vFdXxI7%+l|oW(639Y>Gi-V-4rWb|N9`w_UEZXJrvp4>v0U4!?ijaO<`k7KJX+I3pOc3jvWJ6#+#>%H=U6lO$~>$yzlGsEc{JObsN>8)cI$nwgN+ER=|)5ZFW6T^SOTQqxS(V@V2PMo6<FU{WJYsz@wte`bBV%d_40ud`&c6B`CL#id4VO@y0KnMw*Jr71|TZ6-F21+Z%yMynRssw*bYNoz=0s|={yU@V$7MXN0m)<Uz#$KD?;N1@A;E;ju8YvFGY7a-viQ2?{JGPC(?IxwxUrW6{6B*j}SQcaqM*0xPF)~sz&Vzwx@F<Qw~mWtA7(WudltrBBYZ5tJ2wR^hQ)<y%Ny2P<c6|-8{Wj1W2|5~c~m$5dZWZD}AEC{j^q?LdVB@fKIY*e>uoiDrXx0Q+@3o@pjb|F9Pzt~bPncaJYsZ%wOC?2S`TO}8Ia3(A>BnrqPsEUZAJGR;_zw@rw<6N<^DG<K*dd*uM4p{utI>X=WalBh=eop$pfS{+ulL&@~2KT$LWV`vsH80IrMj;U(+G-ftD_Ja|qe#bDWlSZJV20XcL=sv8s-o5To3q~?Y8h=Mvbn%X76>~lVn#8ybn4-?j9P5j>)8HX^hhKtQx&tcbZh<l&sIroO{%T3#jzU=@=F^LoPUIQ*qwq00W?N(7vvk?JB>REA6+IF7(v_DNj8ey)D@#l(O9EH3q(bRY-*N9B*jTzH&Bv*nre(`l9-~@Su|`@EuQVon*R4uAlOm~q(V?+lVp`FnUof(HnL5b3`L4Gn-L^f!DuMLS%xtoCQMO;EfyjTts83=jT)m|)yrauBWX>L#@jN{qgdHO(>0A1GZ|@6mMDm$YDn8rt!!AVH8#q^hL%=kqO%QDFs&HTsV!<Y*tNEeZLCJy7BNvpMlGn+YLKHeP?I%Q5=g2xv9VNJGK*r=TNx4wQfZXTQfi8XHZmX^Nwu+TmHT$&#xhZ{YZ{FkR+25SY+9nkV-}-qn^>$=Y->fbSfr?oRxDc@q$*8|L>9)_s}#yji8hmLQ50hon`qloV{)qI)KqO7QD`>C(P%9dqf=suL}h9c'
        b'$zfW8wo6vPtxZ+1)M{b9Y~+ZjB-q6k*tKHTjg^H+)T~ggj8?}(qBcg!wXj=BBVjG1H5r<i$~J9Hflaoh8$nw^Z34EW*(Ek6&}>D!h1iA6hg)hjXxnWhShQ;tn^>??)>O7bWSc}SV5LlDHrsvN8CzgcwyX_I#ci;vVAM9CR?T50w3||EY)z`zTOuoED9L6uQI&&gRxr|HgYV9I%u%yQR>c~HRFutGlnOIZX<;>rDJ*D;l)!3bTQ-W=n@HIuv>QVuY|_}Rvav?2QI)X88&#;*B&kTkCXF*hS}dDIM#Y52q^y>Wv~6PmY?4H2N+`yRZ6#vcB^6dSF|8C<BVwqvNhdXY-dkH|W!jiow3!iTteYlHv063?NY;&sW~{7gtUkW`o2EXMk6BAgBr_on2K55G?PUKLc`%^SDvX~#Wb+{<L1MsIPnl0yYjvQM*`UNthBixM5ok*msM<AElWl0VyuU8E)x9<%(o`0XM9u#Z>RT4kEK!uHR&5onO^a%5R>Dn*UeM5rF-e2m>m!|)23~MuNU5`E+BR(oZA3qD7UbTI)+wtsZMteCZnG)6%;^6XeqMn_mNC@sK!At<q+=kf76$QmueBo*nnuKH%GWm1Of5?ysMU>x*@cr)XtZiWNSc{Q1W}QRK`fHN6$2!(v7=G6kZ6jHuv=Or*wJ8CRaVs5MH!ZgGg}tLYbmp6%qgu3*fx`DR>Ih-{<7^GBHDtAF&6(Nt=l$~?Au)pZ_enblSxL!1r%2}N*baRR#`Cg$4#2GX5WzMs3k!VC)|6^Gx=_@K<@nT`u372qo&^;R~2GNT&@wu$Jbzw&hBvAR(QCP(|%lsvX@RZZ3rkMA)_bPV64}bQ((m*%8G9~DYQbOF}X0K{Ej?CgM3CR(xzD2%(7OaSy)!s-41td)<2eRN1D}9@3Ve;$E2-55rV7%5Pp`VY{k^o%~;xJ(zfBTf~c{Lk~BpPCNjy37B*l~Op?(Ri$qaqs%5dYix}068$pew&e;gjw9R7HH6^rYmS{Gm7@K2Ni&oKXQMRVUpb`jWwKZnhs{%}rR$9uY7O^+o(W@P%&P6K}SWkDG{9jEN-dx)iL>Sf$DI*k&Q#K6C6hducih~*pP|YUWM%gtK$kAgVsHoC1G(=f38%B)@v5gXI6^SIqOKLWtq_P?ijB6UA#=(kZ1}ZAlZHq!0nFLiCNrOo+Y)L6tO{lFUMX{qAjFm}Mjj|gggcd~9'
        b'1~mn2+M0%}%~-VxWGXEXAe2)HAz+3n2FS!9WJ_#q85(UEjbMt6Z5rB4nvGc2fQ_n6szS*X7@{zlkZfu)Sct~hh}tZhQMR<vTSH~EhRBt%Y?jrQ+Yybd6&n$0Em*czYRcO+prJ)F5tXY&ic46v2AQJ9sMTX?N;O7}SgkV!jBFbiw$f~E7LBY{6Kh7WQ5$5eQLtkh6;N%0+A0lHRyLv(C~Dhk&9xa>q8lo+Rbgl;jkPswssvb7wN}(t$TlXjD`Yl{RR+!7%ES<cqT5CcWZK23)-6Wap*0dQMKu{l$|<ysMy*V&Vucx5v00SUueTDtsM<C&D`479teY;uoaF<ZisQD`9K{Qa8bK>&7BvjmsL_m3vRJ_)YhsL18)P=ctrf9b6=cC%8jWbx8nRKg*x1@DCeUgtVv#D<8lz)I4F!ymqhbxTTNSaYR!ap1EmmwR3dDx2Wo2!ZipCYNrmWG8v{s6Yf^A?T7EoFeW~FURDUWw8rW<2wim_3(vTD(ar3DFND^q1wP-+U>M#NQE+X=C4V#P+QV--kSCXtpcq{Nsc3na{vRk9k47EPmSD;oZ;P-{i1G-(y9VEvdmDn(Tp{#A2rV$i7xQHp4RrpaI175De5_|;m-yAtf$Y(K@^veNmN^}m_&(f*o0=byXNrmjZcj#a<Kw&_{=x<gtSGL2J0Ng)bSvnZPlwkf5f6{3nF$%>7mRyDMmv_e*+R*H(TY+Gz&6)_;SCZIG{#bS*VNtr2wMzx5vMq?z&SQ1KtG*KFYXl;!OZIn%fpe+@t3X54H(X4G5F`%NcY?#{?)fIrnYBfY`k}AxQ6w=wLm6Vn$A+V^`Ns8FE$r#wSjkb!~tVXKQqSnPVqZ(O4nni83V<_5~tQ5_t(kR-S6xy)L6}4?bvtpF2VWUxFTSnNezwxaVu4qPNwu+N&ie{`;M2jmjhAFdCGgfIZk)u&<jkaO1iHJ3^ZIJ!vY$nxfBDRf{wJc3aC9(9)(pxpW=5@9D?YU8GQdDewu53k%V!=tRiyK-h4Nz*yvRX<uKkBz5Rw9jP)QMIrDPb!bG*JPnHL`4*TSY;vTN_ce6w4b-+R|Dq7`2VGZ5q`h5>jT(F=mpCY8qQ)hE~$Vioh%gA_@x>k|+$=eP1vS_xyj_e?P_hV-c}IMQG7#R%nqCMJ8rU)+#lmr6jaN31-6?5=|h8*37DlQB;FSu@$jnZH!crp)nQR+LFa=TTyJ5'
        b'ji|+9#YJqEGz%??#-g=JrJEI+wkokfSjudblSFN_%NooqYAP&SMWa<3v_+$6F|<~VjBHvf8rqGqV_1TeX&Sa|N=Q*zsfx^ND`_KJ7Bx|e6{0m<+Zwkb#A-?c#t5;rq|0M!HmWIwwkue)n`}{yV`wZ`*w)6h8mNlx-LYD+i)h-?S}mf*jX{%aQCc>VLt1UJ%3CtVmeIFNF4nSZErVjYy2m-&y2jQt7RhL>BMWLW+ECQW6^h!7vI;cKui~yvHY*y7MlGPUMyRb3qQSAFR5MuCh>UGfs!dZcP^O_<C@U!}QB8)8wv9%`R8|dW)-AHL5*b-3Y^I>BqN<IxuvXJHHAanWmMx288ZESHOAu>jS}lqzYD*ePL@G9-Afl+$V%p5BCK<Lhq|#$+NNko;sMf-UL~PVkR+hrkYEwZQ7_n}fn^`ujXqgs?D6OMdwu1(-s)*Q=Z5E9cMX0GFHY-uK#jP5RqN8gWEn=cIiVbTUXts^5gHtJ+DVnydpjs4av06>Em9ZwvEfzH!7B!8mnAMF%M%dQIjiMu3HE7aWii$J^Wg1!{ip^UIHc>$asAXb}8(5QUg+{iGSkb79MMkKF3Q&-&%55T)k+ijo8yiNe7Bw4fGf_oG+A$f1(XERZs?6DI1)AEY^SWCLWZEs27}Zi}tZkzkS#6lF#~|02|37}l>5`HxX`0PMWY^8sF{(6(%FNW8RA{2WMU0_;@4v78p6_jg3c*7mDyPUwh={^}#G_HF(OVm1U;aLnYv1QyZ%kGyBT0Sv+PyMF$&#5r-s+Y5>6IffnMz`87KGW9$ynNrVyN2H`rB)oO9hgs*2xjHZDgo`Gc~d^8%)w{%*{$tXYKXxGDQrfn8;QMF*8J3B*NIVY;8oADUqz0*wL|2HuC1mB@;^iHGS@kYKv<YG*(EXRtha<TVkp(YAT7PkQoW131MSI%uL3b0T`uM%C-2~{A<16bF6Kiw*3Bcc{3|&B9MMf*80HnBwW;zqJ~UsB@z!)B$*Z}Eo9L}iX_YssyV0r-LEM&ij7gC)Fw)qj4~1;jX*NVie@!TLe!f@RzF;$<~ehhExCSkw_r*(S(KRz-E%M`f`t}LC6=4G=|!TOt=4J|o`JQ3$tjYV0?*A^6d%;#hKWQ)GC)&aYqMH53o1g4*|j92Vwr?18U!T48Vt=muEcC<ps6NGG-g1+keV=wr5O}djMzvqni7E|QpJU&urQKhl*>&S'
        b'CX$qiGa^bTOBSGzBE~BsA|n<F7#H#W&77ibc=b&39(Qj~TlF_t=Ay-6&E?=3uwVhP?&@9D@}74|GGQzXO;M<WCMIo-L5s_9H_ypeq9iPhF)4&fSq1c~s7TV0Tk*EM+sO^T9+O?)H^Q(*o!8#!PcDp<QcOR$*RL{cVX~wfN={DbMv5B|lni4CMGR&cUEC7w+=9`QDM=_=Dk)`Pu@+&hXxc3rF&fFEEQv{gjKM(yl#+~@6q$idi!3OHi7=FyF_4nR#<B#dphTlGGZPX<B+WEYh>b!-q@gr|LRgfUHZ3wJ+A}6*NlCUbp`lTki5ZkkL~3u#t+@uuB{3L*0?7q5Y$=fzWi&-JqK1Nu(2S9+P!m_35ZNddixuZKixru*jcR3VN|}}-Z#rrWMYL3uAtdv(T8*tc6R?it1=1_)8<H6TN!Z)Fwl*stI7KVF&nrp*iQRFGK&Fz(q>)IfG$A4yS(s@iX{DlBu*x!+AW5{S%)w;LB(O*tX#ggf5lATokpfamG!&R^Bt?T50;U2agCdN>1)z<vR!JGEF`|NvL8Q@Qh|y3LVoj3;32c^&R`GXL-MUiU-KjLJM#ZB~otT-Gxm^k-RVEUPCP-g%bSX~eb);2LprXMLiGr~qlnH|%D2*X6?C7Mc`TJe3WQC0wq{>wk%ii|(1*F!B-;Ts4iBzPpW;7<hRm_BMcXo2y=D8Yq&0sbSrpYkKQItljy5f+U!Awd}Xq0T(hJ}f_%YH5h(qtitC-=3kl$yU4x)CJJ8TfYS$q*?hZ7fj|lu{)dAx1S7l2&LjluD%{riRgGpp<QzEhN%V7&Q|alTl?fQKH0I4VgkQlOj<Ovt-7Q#$y2tBx?kQL8g-+QH=~Dn6ir#ND(s(*%@X^QWFIlghdplWU$FCV$cGD!)V5mDTz@MY*bYmlT=A<6})$7(q!1pDH=;f39~I~Op#+o#w=o_EwQaeG?`6c(vc9FG)b|eNgGj0TSmDXZdek<nHfThoGnOfBx@y&ib5(Y6eY1zVG~h`f|52h7BQ^Yga2yJ|7Yv>VUSWHs}vO&u|acz5JxBdyUt(tyxShQ5fX{UD-k=l3lu_TR8nhyvpHk^v6;(d8+SV^WfixqV+D$4iN+?i5v)@hjUihFY>}d!+jeMTZM?Z&?!j6MZJJu1ol0tDY+D;+V%*&<m5Xf~T1#ybR)bbH*wi$bpfxsaK&C5el~*xsM%gB9Vl--^sY;`H'
        b'8JvbGwJ}+W*d?{vE3{3X!t6%W+Jj{q(_zzNtib7%TFr}UM$)HeV766kl3Q(x&4*2nMykxF6^iV2iPllriglM^TPt4dI@morG_jJcnz36}?mHH>ux(Vf*ft{CjYWz!sKzW+5vZv(P?pMNF(quLrZ+|kh{dsOw&t!?v9VBKNw%tLBvvTZwk>Q@Sh0dl5L(7HQEDq<Emt<J&5~hTV`iqUiZyIeAW4eNnANs4YS@h%C9G;I8nz55YC|$LMQS$N8nIT3MW~}#s~cj)7}ld&iyKl}G|VQ(jcjdg6=Nh(R8h9EMztGs+}PGDCW;v*G+Hz;sL`|$t0}D(#8!>6SSZ_A+S)2JHBq!$#)_jB^UiJ1^rI_atSOmHP_49B#Z4<>*x1n;h_R?KV$vBklEzBKzwvIGv8s(lMwG%vAz7<bO4W~}3N|_ww$_b}qKoCE)pErY%Vlh>nuTQwF)9k%D6G}7FKZoU*-X-6vl|r}DAB04#?=-!q#%?jh74e$j8+OjsgboJZK$HCZEiu<!&3zqrrRop*+#`MQL|8O^_c0D8!I*xY|1lgW|K9d+ACqQ8z^ixs@YMrs@pP#tZi5_wksJ~m4bqa1#K<1qgvF}5Tc0zAeOAHSYvIARw6*riZ--KXsFnvqN6G%qZ<KgqZXvrjkcpvM%c;}RxPo%BDEGVYf)<!jiR=VRAX#LAR?tP^KH^2V%)ac<|?d4i)*_(a|LKCwrz5au+2u)Q7LGs)njc&*wmF#O_5^xt;oq5^ILL_QMO_;ZHrrI*vi2}Dw(pIX$_jP#?_N!Ygo0CH5E~c#x-EpG;3)h*3puwN|>W$g&MXgSjA}7sMgagXxfb%Z50);!)UBpG+K(pY-l#tHrU$1qKjxvs}_w!RvH@?#jPeRY;0>r%{3uOU-;bGj9XP~6<DKb8BAp>4Ov*Wv=q#1Sc_=I6m1nn8*Ef<sK%n$tYq74X*DwmRFSc)MlBlAMyexY1&K9Qg0O1LYS?PnDw|d`qS&@Iii(XC8%CK*6m1ogShm<I!DDS2$%xQVwlx}xB8?K8SkW}nG{%fnWVBQpY$n*%5LFtY*s)Y?mSWKs)N5GTEgNKwt0A?EW^Ijw8p&HpV4}&bqiViun8_PsRHX%;>gI^rjfmN$qik)1Y+54A3c+MeB^wC_rS|EYk)vptsEee9a~RrXRA5SpHYkX(w32zsDrU1NvNA{vrDC*e6xmT|+A}sRY(kqx'
        b'ud54LuaOb7g2Iepl31vyRN721GCD1$te~N3RCSnjnvqt@Y>lN`6>TN5*eI=ynQaEL6j5wxEwXE1HH%=4jU`qsNv(}kR@jh2(pJ$~HHtMFh{YyBF<2;qM53&bjcStFDA=_SR!y{4j8sOX*ovaXlT{IeSPhMov9S>mv9%S76HpbSQC5v@8&L_PGZby6Uc0wfbd**XI*p=>YKxnk;*v?Wg2sy2teawsX*R%{7R@b%Dk_NBh&H6MX*M%9q$q?oz-Zbwh}JbmqRh2Lnp7CE5i?^O7_qiWF(t7<qeX=pSk)A0+DvLBP_$&)Eu(B~S|b%kjiRt>EgNH4wkB%DXxP!R$W@9qqe+O+V#N`H$zo<A$zrJ4n<TY}!4#TJEVYQVhAEY(rknZL>8O_8?vB?w$003PNwS4yY^=1{Db`{1+isb?Hp()REv=%q6xf>;TSXa`)Rxd~Eo5xiHmYov#&1S!>4KQW0*cLPL{ltmRAXxvqiCqq7>rpmB@v8NL_t}VGf`?1#@K|ljA|@uqhbjtu|a4wRg#2_vW1Ln(`d$nMU2A6+bM-8m5LgIwJRB0X=6(b8$}Ud+fkJwwvD2aR>QRJ<Cb8du})U58)*g;Efj__ZH(2FEeT|pR#8HYX0eEfNv4ubjbhe{#j$F|v}|K*QB{l~V_O>~QX0lfQLSaIbaJf9*{ESmtSOS!7T7IpT9n!h(`<xlHa3*1QJO6gMzO78*r3s>D<wo#C1EWUSlFbZ)MSa05v?0C3uwex)=HxV7{#L%5|&~zn@teNqAf5r>Q=gT?yF*{vPEnXy@}ebi!*u-nTlpuvs9L}Sf(*)M4LsWt!Zq^#aP)iTNN1~is@G|sM{3~5k;{^N-d31s%2P>j8tkdf+{d$Mk2yV79(QDD5%x9ITkgfu@FNDiYSsOf=!}~LNS|YsIiR}h{Y74V%keZW^Ia%tszEci7GNiGEx~qQ3;7D34$u5p@4={B+6k)ZABGoi$=DMShkI^izbaJg*6NnwrxWs3Sx{}3SzTXYL+&o3d%K#rpDD<2DP${h_#VonL>t9s*22|5n|aZOw}6FV-aB1HY^)sR!G`5*s3cUjTJ?)XrS2J6{#7is}-{pY*xiJFsl(nSlXjWsx(_t87l#eqKb+l%-D^Ji)>qL7)Y{FsE9O{v|7{>YX;IqwMnXtYAuXtDlJCAM%oRe+KR$P#iF9n8x$m!8y2K!VzH>(VoEWzmJDNS'
        b'VnVhfRwAfnq{&#SEf~qFD#5mmMNn!n7K02e7G}hh8qk_CM$9%TF>C~4C^TRrScyWmDkRj+Bo#y!EsFqZs%3483d6{Bq_nI>s!fbx5|S~fqZl+;$wY0jwwY}jF<AtX+BS?^A)`jpSlG21$ZZ*vgl21Ogr&4&Q5#Ve0$ME<qhh3rF=(|$jYf)!ErQs#DU}%3BD5ydB@q~sqQqlkXss0zV$owp!Ln;5Xw0^QWVSYpk!+h7O&d|PR>`YHh@%$CW@#kWBWg5li$qDQ7`BSW#j6`pL{W@e7}8O+WZDB@O+^L`qZTy<Sqx&bB}SsuSkz)RqOnv}8Vw~;sEbLoMT~137L7%wZ5oZTl^W5ps>&4>#h}KtYNFYaV%8&A+A<X;u}D;=A`GmSWm6TgLb~WEqer^BqB9cFwq#aJSkzKj)NDwa#Z8+f6&N&0v;f3H6D0y*h*H5uqKPsx#0DfvHZqz`mMEymX_+e;G_f&6fY}8SGJ;T3L9~ou0%)3(EFjX85JnprM1wNSnAsGJ7&9?KQJ_f3gEX*{L}X<kA*@RhXta$ZHZdD0NTXuJRFWl38cbADX2y*cG@DvT#baY_5k*97Y-ph|lQP9c1!^|dHMNUSR*8~SV$mX)#TCC?ts1e7jf)h9qiBK(Q$&!Fe7fD%u3KQSQ5LacOGcwctR<sHqLN6n7E+3<Q9%|mvGikz&Y97VOHY<M8cn)sG33Qx_q#<k?$xvSkK6B@>P9J=qQYA>4U{EJqGR?|#HkXBX;>{w254wTlT3ujK`_c_(HhAb4H8JDF*Rvql-bi`mRd;(SklWDZAKErlEoDj88HzW!LgDgl-m@<wxXkG*wSF6sEs8-ii~WP8j6!bRAWi0nz^l8mNBVjfT=VkQDCA<NJ`15#gl3%u$Ty}MVKay322j2RiAe#ii-xht#YE)hLcILQBg4iHmIu>#k5jFnv9sLHJOt$YACS8Ffg&CBCth`gJ{%M8qq=tV^LEr2E-c1(<>H)gJUMZWM!m{h@vSr#j&KZ6wD!tDA>_s84N)&OW${+NuKTA?x@iMNxegK$!2Iq^Ic+!$+DV-z1=9ZhO;del&OZ%X(^;^L~K-KqLW}V4HcSW8yd2eEX9R;x>^mYEm5tsZDuCXkrS6HD_GjmMPfFjtr`q$(hViHDjF7=N+}v6V`;NtmP-UyO$b=2BFa%wppqb>i%EzKMv@a_5Lq-8g2u*`B%)0uMp-Hm'
        b'L}b^ONgnFqq*Sz^93q0?LoOGsZ%Fq1qy1p>*p*g2=8mFPq%}5BkSPTLKvk0$?{y+1HYplqGBWbHN<d5q42>FOrZ&b=r9_cwnH1EPjg1>khDwVXC?JB^wIP|aB-BC`h|r}KA+|P3QiCI73JQ%QDoW|nN|Qx`gH&wICYvUV#A22unF(Y|Eiz)FjgushWS~Dkdi0_y0@Q7pNM;z+n<lhlS~u<8wNR2+wu&-Z+BVU&RY8e1HmVJ3EMhh`jWQz^Hr9<BTN`WXbV4p%!J<nVh>F1zBSEZbD_|<oY?>r15maUwn;I(uWW+&IWKr!m3lywLC2b<mb<4GLMiNrqZOSh0qij*4O;K8-S(|HPQHxYnVyN3NtRY0rTBea0#WK)aVyhIIqN*w}MkF;9SfZ^OjcB5iQKAb*)NP|l5E4>CWU9%dVxj;m0}v>+8(7waB(yTy8x}SysH!T_wn-$7hC>F8EgNXo*xOV^V`$WqEp0$kHm2Ch#Fnu})~Fh`D;l<H8nGK_qP3!<RiN5~RxL)hHrf)}!L1u=F=WM9)MH~*TNcHrsMxlmEfxyc)LT$nMB7o7k!(<qlN79&)Ke=_8%af|DAB0ZqS91jY-);A5v0~NiZq%wlWZC&j7-)tSqj+L+LF*qG*LzkfQXG1XpJ*kG$Tx+ETx3ah|@MrnHn^aw5GIHi&`{MNwHC8h9u0?YB5?2X|y6W5>!%!G9x9b4Y6w`*s6^MA+lLEDvgT4sAD#x6+{+`MMm2tjY%^^Kq9?%*EM5Uqgp8qlGZ6nB`i{GL|CZWV>T-#jkVI_rP$VtM#+sD*_Dk{%rk6NXx1@lHZo99W?Lm2M3}{*sI`qnpxUA<WSMOxHp(`OEQ?X2MWEVJr7)2Yl}y;wZ5swnMHG}3MNzbB8EPVAZ5sfF(X@rN5L+193s{Y@7-Cj}WoU|$(M+Prv}oBGqXlS71Y>Fw8zmbws3sXTMPkNCD;Cn5QDC7GnS&Lf7?h1ROGL=jWKvX2%}eJpLM)V2MpIE}kISwzX0Q>8MIst#)P=EDEwq-&tZPP$RFxRk!Hu>oR>`R?QK2MES&WkgM5qn6F<(mIsSPDkNYc>K*@paXS`$SYicNv02+^YvMlBeSttd=Xq}0T#3Mqv~$yJIH#?)1#M!`gpm9thTDAcS`rC799WR^=Nv0_tW8*LiVS~YA@5LU%W8)&mOjbhPi!j+1#ZHm!Yjj^aSTVUFwX`4|='
        b'VhJXetZEgrQ!<+xn3F4Qio~`tv}|asMMfZ!v7*@6wOFFiYAuSRDHTICji}MIR9ZGm8jTs0RBan-f}q-D!A6-PG$?5*Hj)iu)J3CeDmAkyEuyH#)*{KQMl7^8qf-*tv7*$5lConPK}1<GwkV2<q&9+*#73-RMH4Jz1~kp4Mxhc*45ZXrH4#f?8c5orqKji=P(fLmEfks!8Y*ottY)J`ZAB5HlCiXFByANUY*vJrTT!f0R!dP@HlW6&G?5Zekke@lV@YD87LwS}VzNzSSi>qbV`!}=#!ZW4wk=7v3MxR+j8HP5X3<ebvKlRdl4(I>Sc63%P!w83Gb>`HDlAZHkk%my4T}{iURNwz2ALtUjHt63)RrNNMAQikrV*wo0aG?M#!6<`q%o2dqe)RF#;DY4SXsY1<z81djikjx78NBl(g|&?TL?xgGg_G$iD)*BiU^8iWH3aDOtjL`iYUfoV>TjEg9a$DR9KrCnnNfJuIW0n85q^F&8XW+sMeYqEsSlAlC+glY{ODwjbfn4Z5A~KtZj=ML}E2YHMS}?ENIy@krZ1NqZ*)+#@5A+s}+d0jZoCeZHi)=u|;CBEs?0&Ek?GBQ5uxk)NE0WCb3d#DlBZ8i&90SOrqJAjF3jMShPi`f)utaXrT>7NR|=_nn<V(v{ai$+BTv}qedfWD6o=5R!RvXip<DVR+%PDWW|K6Qfy-unT$o56w47}C`o2$WRqmJ6KNvGNd`706E&kmZ6=~NEt0m1Qj1ZmB?Y7l32H)UP@6==iJ2jqlCuDUqD@$$v|AdQm7=8D!L}+RYZ#EMZLzhZ7}_IhEn`@y)K)gk*x1EXXvR$y8Z=neH5j6>Rxyge5ooB!(Wtb|Mvb;j8JUu1QwbEHO=QJJp|WO8QH)r`Nu*S@8jRVdNsAPiDA7u0%WTArVF<+5C76pgqN5QQnI%PIQbDn-MGaELsIXfES(vshG&ZqnX`>LBER$0rY)qy`8K})MhRlqj){A3kv9v)%TLv~GMP(*f)rl-v#bU9sX$p;4g4!!av}n;47_?hLsiPS}qNE}OD5Xf&Dk#xKCSyj7EMq1zWSK-J(UWZ(2{T#<u}p=H2$G_vLRp3)#Ttm%h%}U2Vx=g?GE~h!y=~1!L{$dDRfy7J(W+$@EfEA7O2*hDY)sQNC1{NphFPYivZB$nOf=gH(W??$V;U(VL75iD(aTpfM$uzqWYSs<qh*m}VNEpI'
        b'EFu<>r5b}u8!X0+7&1~@6-_M)L~1M%wG?J*1Spw6%M@xfR8l6`*rKCFkkNvh5WtxuNvktVqZJ}nB8`wrG?B7GX*R?K1j(}*nS&citM~V>+_%b04QQn$BNh_W?z=4!zgL&Li;;G0T-{5OFc5%ZhP~HS79$o)i%GFY&rXTm-N#f`t%?gZqS_Ni#?@rn(PIfsf0tEPHKP@QEs2&k_Mc4cZRqseu*%zc$2vJ{TEVuprUor-8p&-&HmuoO6_hhmVU&w&MHL{`s#=;xP>}u9e8Oxhy^@y1+iI1xqgx@igK8?t2Gx9@ddPp*n$@9o%I>DL&QnoGUh9<aH73}qQ(2(@Q_c}URXqD&)6LOi7B!P<En<c8=OcyX$~7?nl}W$e>J-^6V{NuJOJ>PthOk>gwu@}pMK&un3T#sf8k;L+F-2{K44|x{w#99wg){f_yk6nWnzvkAO)~yFHb{Q_y|ujB$Qm?8)QJU%f=JlaiqRU`D%vYWqZ*Bww3tzv(y^75hO*Mh2CP~rYD`!|Ge(<jQHqU0UEPpasx26s7OZWGwIpehZM4j6l$&N+HjQHxTCr6Y#i>a)Y|9ju1Z|p(sih`{p;|?oZH-n;7>#7o%@Gx5R<UN;NQG??V;eHY(rp@~$r~oxlSv(Rx&cJ=vi1_gN?SXA(B+w&n%<_-QA&rraWXxo!YDu1STZbyjik+{p)Dyam%Ckz$jzEUl*yV~_U+PUhS@gRDJnq{OM8xsC(XKRWqZ2*b<7lLnJKayxDZoq$l1|relRCvW7M2^v5}hoHm;iH+S|(X#e`ms1sTy{cPsBwL(y03ry;uIOEIy-zw!UwIr@B~ZHonqKQ-yfrr^a@nr4R*5Z0x8z2wR?mL7}L=-H-Mmn_RMHk8>N{S;(X5L8e-7_TF{RtH^fT#>TLs0&DJ#TUDYWvbeOjaiXa1(8(JO5EtA!(uc>Ld=^&#!WFwS+ywAmaIvsLd`NGN+!WAVWU}OrBX`6Z_j^ULGnG8yK&H&+eqQ;6q!U6`S?o7COTNPJ*)^|6&MJh#9}dsu@)|y?yhKzHYFpP4LOxSh<(7rF!NMR<r>#>AIMaY^u*6|d^jW$;<N=ORJ2=)M1n99Y+zSi9gDjirbZ=`l|vw?@8x!mg7@+^;Ww-#w*0Q_Xrfo!?XK}nzwceJgkN@aU%k)r^54k&5^PqcmYIe8T?onDb&G6sTc%11C$6n=-t*c^mK0HaN~#Jj'
        b'{?oYSX7wQr5Q<DND9>5AwUpN7nN9xtbJs+z&Td+Y&Gc{2I;2!d-rV6FB948I!eKgGujwN_Y2SZ+`@IrN)>QINhG9Tm>xObvSw49uwctcWfm<2LMxb=}bJm3ijWf*Q^Us(Z`I}=ldB1c}@`3h*FTZPE$jOWAu9XO(O9{8~4LBU{@!D58JI=@ZeLr+j@ZO4hJp+0UvRWbS90Q0(DxoV4S&(7<(#sJ9PtN_>zU5_<DQ;Ou47G<`KUX~189FA34q@c+fd!H%!~qgY!!ltqQ&K%OL!M=a9l+%tw+^(OYoakahP$b@O{Q=wdaUgizVB|g<?+Eax-J=&DHY`AvblYin-Lc5VSDvC4qh*~?bh+FyzZTk?Ng|0<!?K<JJL>xS?_Bf-7gHTb@u%AHt7zE>Bbab%N4k>Q{k(Y+ej?!U9T&7&wb47_KTf-malg*cB>gv;!ub58XwGt*M75Wf3_mtrbD2i^~^qJ1Qb_wE91`IRG%kmMhA@Om+<8h!<1IHmupv+b6+uHpdyH(M5<^gVlhBbVrt93d2cIR)fO8CY9TajVT7TQBSaEtl#oi;$`PpysEZ>vUfG4<(DSuuvLh=+rm~k=Gm%T`XS&ZZ5sM&$$;T+9^`+c-KYQcd_V_dsor4e+QD$sen``F2TGyq^nT*F%w2Z?1?%AZ%6G2AzTq!1e=0-}Y>8*6yHjKpDlxWNR>$NjzX`Ak@q|N6o<;gLzW^EBF?bm&H%a67h)pL;6sk)qmu=Se@?<l(ag8C;h+a8^m$W-X`A=?uPG2Mezdxp>SovGq1*cq&p*<|{BGabu)XM~-=Q2<3*(L>e~LyBv$zYlIygBBvA8jyM%SeBx<?CUaArbTv7EA<kxX$N(KC_}Q~{(g6vOI~!M%_Si#7?#$y)`MhUbPugw#Oqxe>$SL6RFs(+wGARMv}R*t6(J)Ls!X<7jc7I~MY78M>#a!#UD9k4z1HlJw3N*iB#fFH8x~Sx(neHb+e8(zR@5|?cI5_%ib`#1VwBiQW{oz@{O%<dW=u9D0!YL~+b6obFi@d^P(~viQPhWYFu>2OtRMoCrDOzAl0)X(Z!K%aX$n$ljZ#K2CfI^wWc*!YXxNQjZF4}Cf~R(_8L~2BlF^_TE&JC0@A=zXe61R)U#wk<KQ%<`sapuzBWP1#mdk3kw#Ka2{QTdyw))iDKejhi%wN5Yodl+1Ev>xQHmq%C8p%o&*=u67MI~a<'
        b'wT+FVZK}*!TUs`hW-DNt*wu++Wj114Y8I;rX_k$(7TGrZT&Rm<JF}Aot+g{6w$+I?P)%6bHow-Zn@MN&+OlmSn`IP*TWFZ9&|6kCYxQo8WF=UwqP8m=SN!X?G^VU;XvW$#7E4&Fj25Dy>9=WM!KEf+24;q&jijQ&%K>H-u^A#HgwTv;lP24f{yg=rYQ~?v%n*@cU`4336%<;6+Z*+8yZ=AKobPX&dp7DCNHT72Slbl_jkOk&R7s-IXvWmah}21GnwpBlqQ+AVMG2N$B&N-jwnVn2Y*DDT(QTxRT7zwBg0+op8)}PdBy3=!lqjamrV?U?+fWKB+Sxv9*}e10?4#IL+R;Q>HJNK{MH^~1(GfyxMNwGTqN2vzP-@uPHpZr7YxTKBqBWA)BVs`Jb&PXv)r)0})s}{R9Wkp3Y{Id!R<Z0|lB;DKD3;NwK+d-1n3gjr(hahP!!>P+GaFM3p^DpPDTPIisf?!COej_wn5rl>WU#DO+b|@xMYL9u`L%FjN(q3=M#e2hii*@(H@9uAZOce)7R6Yj7Q`Dxr8W0)R?)Rv8qFg%$hOiNn--gDQI)kewt=)wHL^^?t7_7aS&2;6v9`r(HrwpECf7E#(r7U#kZMBuZj&}<i%KPe6KP6JA{jCkL{wR!6jVwq)}=KXi3r-UL@L=$tzw#Npe3-N5@rP(ZB30uF>PqArctqtts5FOYS?12ior~2Y}K|EEt00z$|Gtf(k-o{VoKUd+6}gXwSg_Fm8?R|P})k&Yeg-iVwTF;Eum}+H5F_ciczw*0=71yMFLtiGho=OXsZ^nR<K5Ctwz<85Kiq})R8dREM{V{q|qB0HpOhF%qs*GYDq&V)ayE}hSUniYGY8QoyR6MR#LTWNKgu_k)v8F(H7Mhjir`Swy4^JX+^feTUA?04XRCOw#JEUM#W8&Wm4LWmeMvNwxLnB+KXz9w1!01jj@U=XxiE~EwG9<B+!_mP=!iHWhD(XYZ(ey6(voQhNL2bw%Uy?QHsG6d#<RNu-F7_%1Wq;L_~uvY*S?wnX4;C+ZHX2k(LS#q8Qm(sA^>xrYkm)t5(^SjYidl3TkbVVuoniqS`Ye%ObX_Y_eF@jglg$wT-k{H8PZqqAi0}OsWDlHpE!9M%2wyD59oYQkzLJ4Y8{RjS~vS8x5O8*jm+FY@=jNmc_DJmd43jQmthnOxU8@Ww2XGYArNovTZ4%+Gw?tDumK$'
        b'scOVTN}AEMShW>w5@L|p*3_CcQEMA*8kx0?jj(M6R-qxQV^d<b#WrPOL@Keii$GGAn#^LEG_^)Hv~3!#GicOeHq^^#kjb<X%F$@qOvu*Ev6E(N7D&?BstvST7>h=dz{awf>!UWNY^5{kZnoU)-Kd1Yy>^)7;<<Bdx!S99R5H1>&GS{cwgXg20!E86nM!JE*|lg@mX?Ynm+$9~Bqf??lK;==8nxslw#KVTnp&o%h)gP*8kx2z+iKecwo?HiSlG3TNQJhGMH-E4#Tjh~)u?GUtSOk)wq-CT+kYLftroVlY+BSosU(QTGCiV7ZmKA#tRTF;Tqav!t^O{JEM}(6RE*Town-|9G5)sN-6*8mq|s5fD;CiaZK$?3$_j|e%tVyd$u%;KirB~EZPsNmN?B=d_V+)1{x82Wg&HeN*wHjr>5OZdlQD@Ev0G~V{%h0N_j9)!OIeFEYa2y&ZP<imse@`Ml@^FC8&^408&RU7jT>8<cW*0}Hd9teH>c9PW#!V0-FHc@y115N#)&%Xwv}?YVHaJEbrRUIl1zNL7|f^hw`TdJ*BATUvS^hQytgEf$+AY1ezz`ek)v&(s}WksihwdvF)EVLv8oGrQEqAzY?_)`N{nWhN&kDB8ZlcBnr^MS%^1dth^@_bVKhjV-!;=^BH!xfij9SXQ1rI|mX^QSyUOn^=wAGHFFd$WqoyLlJG62vNrbO=d5ad`Im>S@T>>m(EY14Q9p^!ac;bbIC@&_A3^zG55TGKkoT*(KR#x6ob|79sE4cG`USh&3)rGsa-o5LRT+(1BOcGT|Mq=Zd3(TsQ?{u6&>(SF+Uc0)lG@B(eO(?c21fQ1`wx(O%pSJa+vmyI9t(Kuw$IG-;?#E^C^Y`zHvGVS53;CSIsK(kcVyv5gZ*_Q77SchAjRZ(q5K4uY-PwG)Nm&yFq9mfgQf&nZ6jH{FmXc{SmN(;W$A3M&O%!OvG=yqVw|7)(4T58S&Y!=1?R}WiEg)ex`n9@7&&#X3ns3E_pL9q@sMge2w$T>S)TU9eQ*4%^O|e+g*jq)K8pvB}+N@2A&9!VO)CO7&e>t}8Nrf7etj4U$Rx4pmvn;Cul5Cc(mYJruix#RZk!?n`7Q~xIC|cR5qg4voge|ix2(hg*WlL<VR-j2i6*g;3P}YjgMy>o?ahTRLQ?1<J_Ex!NHdFYstjwg#D^;cr=HUCQxX)!>o>LgjV{03>?%2hm'
        b'Vg@vtjkoIEHZA`@%lYq%6Z22DJ(Bj9Yin9&Xp+Xi{pn!|%%8|lCe~&EEKr%%&-*t>#@O1%+QMl|YBDLcVu+1VMYA^AHm9cUw^;wx)@Wk0+boeR`Rt2SYh<)rCQ{nbn$m@787-Q&WR`-As!zD-u|=hmJ{{erIyv39BEsL3J*wDRTBA}0H9y|k?WVS1whfC+*7IG8MVPOpu4Wr(Ni1lF=Bu`%q9YJmEKIUiHH%9LSY;H;B54?ni7~JZ6HH8+CZ@us!4y_av{o!club6nOd(Aut(zr;qSOUe+bG(Fu-aP?Yb#kM%GprRHCdZPWVBi~+R#vKij7-FS}ZErEUj8>Z5vIKXf}%4BU=>M$`)AJCMmMAk~WGoQMQvLq_C_T6iR5cVoN4NWuv<tOr0GInZcRMW+)}FWu+@=EX8cwH7jKqm9-lcn`=N;$}y`8W|oPpty&vWjjA(jn;}-kwy~nyWUD0>tZbVm$!#T+u|~BOw#Bh+XlZEDnyT9Z)`}IV4YG}yt1!mVOJuEJQL>d=0-IxMvoSQ;W~hs7T1u#`p|UoMYMUDnn=OG&l)<Yu+bO6kVy3puASoi7Y^_aAwHs>2RyL+&uu!IIHK^Mg8%1>6m8vSN8*LhF)tRWmEsRiFGew!LlUiw7v9_o-(G-^3D{UhbR&9#3(MGbxOldJ#C~7q^lucxw?uEA0s@bg;)?ryyvsPu?$0}tRiWsJr#bmeqL!i{4)D|k1+C-B^HniBZQyN;f3f5mG^KCn77k3HmYS>7{8iJabWQjFUBr{~Hv27Zf5^HieNogkAOKMuoSs2ue#j$G}TScozB-+M}sF9VlZLw_{lWHbttSM|8Y(|QsTB{368nD%sifX|jlFdz95oH)HX4<6@D%lHLRjSxcs54VpXxNQJk+hh_wTjrbD%iDR*2bk0i3riDDru@IEgA^fkigMYoJ(C}Hqlr_l7x!cSuH^b(km)L#$qPenS`=f0%C28{}(cCip?njg=n%VWvr7*D6eR^=DBjTYny&gHj`-xsM3$d+)SF3wv#M1si|XEcWP`Y3~3}yQdRSo&8=Zf65AG7DYw&hhE~aLvDVE@qcs^pY@*9kX4M-5`|dAjPR5WGwpKEXrq#7!sM<1Z8cm~Zn?MGd0|%NmTNp2$wlDo!OvwWa6d<NqVJljxn4+<*u+-FK+RDvIu{HuL3Z*HtQcT9iQo|{vnvJq(DwA4~qf};SMXO6%'
        b'6eYD9%}trKvT7RAY7J$wmSm$#ZH<4&21aU4SfI;hN-Bwy4UwdlYZT2Th}yAQQYM;`hOx5^NnehlVMGGWmO?RNOBx9cu^6c=%_XpvuioVmEfG^nNes&+20YhI6l{r8P>n>SQ&L$&DOjk|ZDUhSikXuriV{rLDGXT2OjB4{86h!HK}HhE8p(}ll_nLKP?{{IXw+{x94nAAL?cGgiV}#Ss7)qm8CZ)^W?KbK75{(FUMjyg_05NqD=TP5^|8}SS~kJ0kl560w5E+{vRh0VEYO%iDNI(y8D#-Vn`3H9UH$JX6eR%CS*4KEQE4qN{`GgUizTAXLueHxzxiF8U)JolGG=39BBY5nfMQ~j%S3HbW{OA!uhr7pjj^iAHm#^g%up$^hP929n^M*aY$dd6!E0k;rL$UXsgK0X&`_4bg>2GNm05`y>Cu)=d+u)<tum8JSz?$aYAZ=qCfM5A2*%SXu(lGmmejTzM#_z<Et^!?6|9>Iwn4CKNoxtQEXZw5lW8_KBV}x+!nR6nRcjSkC7QNY%$91{B*0KLHqDA-P>U&Lp=LHn%4Rf7krP%nBx74x#FePpqM+MsnVO+BGbWj;lWiMVjiYTE$y*hwHKRaS+J>UBTQwS~K$Zytu|;ZT)qz`TDTb;xv5Qq3YY_&BsM|%T*x4$gs~MQq6Xuhwt6?@OwxP8~%QlU%R-<c0qeY8Fv1&C`R7N(~Fj0t%P?VE4h_*CqV`!@uHZ@|}Em$?OYimhsMWYthD7B4)Hd#T16^x*)t*aWalPhCv*|4TEVzN}mrG{l2eGz7Ewq-D_t9!c?cXmr7Sp>F;m89BOkVUDrH8O=ZmMb(#vnr_CDzUc3MTshn88#%#Hcd&fwMmI>wxFdkLb8f&O<M}gp;~~gwU%omWTmQ`I>%cwA)GAEjb$rhG!}}ZVzMHTZKz3xEQwh%XtF_~vP2Y`#-y`0fhKH*U}{2>XrcUFOn@{=DAJI~mI#SWBy4T3`n7W;2{Q{MrqQvYl4|=anT4XoMU;sQ#+f8i*s*NV$yl{R0!B=QG;3oeSj9!QS}CHkVnRujvPnRpskLH_wyMEQmdP~#d2IcitzMK`qQ<B+Y*{sAwXZdE2G+%sQJIrQDA;Awl>2WAl*0un9z2zTvpMZMDUVwu%WE1`_bay9*4<?UfwfJMW&FSIrvJYR^>6d5npf_+-149X7fuv-lGuoh1t>~JEh}RhW`jh&?r6z3'
        b'cPN0O7Fh~F$r(awTSl!Gh_+=|G*(5kD58oLnvF(kYR1}4tVY{Kw3QlVYkYJwRxqGy+P2DODU6WSnp;-%-5NkpWeKvT#H(71VQo#7v|(Fg3SmrEYBN^K#;V4q3SmvP2BTJFVzE|=)G2HgC9$mqh{o8cwHDaeipHXnEu&)7G>FhqGZ-6MCYIDulUo+4BF0l~i&398=)rB9ovN8EW~|i31t`=@G`882*}jgmYg$_r6^Ws2R${h~8aC{+CHBRA)LzqAtGC-PXf}<Mwk;aO1W8u+v6olk@+%)qCW~g0q>`+&n~6n?*&rmEXvHCt6wE}5XqKdAL5VgRD9qWIq^PwKqNvegs?4O@L8#a&BWR@9Qn3ZJR@ssnKgmDqrZBJFz|3G$pa7yQL~V*?q_wndjiV;4lWHYG!n0yQ{jlj3sH7^3Z5Xwdn@zJ>DAp@#6hl&(6j~Wru^LM>F-55~Qdo*)WZFv`7}05~DY8+rMK&zOSwvb|W{XBhwPh1)U&h?oe_bn`4Wl+GnUt8Bpw={4B#epQzF2;AqL4&`<r0`dM6A%JTCFm|Sjxh&wKCS$F;<I3nYI&XBC<@eR92adSdFOKEvTr2N>+k4qf)b0Y_uy3v?x|q#cKtmwxX*^YBh`nlGI|xqN2f~jY(~hO+_*+!)qHQq_vAEYRM_K)tR*cM20rSiIp<O(rU(|Y*=VAvlPs!GObZc7Mn8zZK-P$EwMHmDgNDdsZFA-jBH}oHl|p%X0>AlS~e=lR7IlEB$2Gm8ws>+X3JtNEi^=hWhA9F1|v~}24yLuOGwtyP-`aEHnMH3%%lWqA~rWQbk>t=|7Rq%8yKu>f4$f&W!=BmD_4L>j4WggnNpgKuj62$CP9=UkWw0{Oz+V>=77>HWrS8+YNnsg<pYlG$M?LH%VT1aWYWoO$}N~$(+x$0*-FN?HKM~%+OrZA+f!{Vvb8p-(QR0?RfAe0EwF@wwv!L?+idG$7Tapl6vYfnRx(Dll2uSiY^I|cl8mXUF{-hm%SOowT9XB4%Eq)(5t7QxOHFOFCd6iyN=+==B_S*_jYT0w*u+y<K#fL8jafF^GbtIXGRkVr8A}@}gs0tA&9O*PwX{@L*tRIBv{Y1WptM^S)LR&+#?)=Jl^W5sM%pUav|3WuHj8B~g0Zq-%G6OHOKn-QwxCuKv{O?VYH2iTNs4O}t+Y%jzD|;9D@!pA8aB|Cv9!>%R1_N;O{`LF'
        b'WGz@r8yjsK8j34wDB6gS)s0}WiT|BfG?p!~tj)AkR<RT^*b)#n)KN0b)si%tsM{8es0wXG7*j}5RNAJ*7K++2kgRPbNm?>i#u_ATMX_o&l?nguc9~gQC8fXnHthv%R*gYzOtGwOC*rlu8%BP0b(O4!)MGL+wTvcaqevMnnJtP!L(W#6-I@uTN@A*Nv}~3sv0G)KiWRoag*A~QVumXPZAoQqQVgtWGb?SGlre=i4Yds0YBLprn<-SnY_^J3W>&VuwwnfG+Nm1}EYjNA+7+@%ma3U1)&h)JwxekphSb|Bvm%o-QH@I44TiNw)lFj9Rhk8A&0=k-n`<P66xnz0lGl;8#)>wzqgyj-NVZ!MY)WfJ(5+(F*2bcw%Er>zkZ*gvM4>j>wJga>*sRj6jg5*nrYS5nZ9`TSiqsmm)Y(icYBt)o0<n#2B^1_UB5iC^VM(H`jciq`M$pX$g={F=fm>>9rp!=~ZB3Sp+SMhJ*&}IfTG6PhMvY9PVKjwoGf}GAW{XP=QCnj)&7xqmYgp84R9i8Pwl>siv8HNEMVSPWS}{vnO^s-cMv^OHw#`gsVOfP+MXa$^jTS>~8cH@bYZ}>G6)lOHrqyf~m~Bf|meN~PZ6UQoS{o5<O_s>mTSZ$Hve>Oyt*Zipvq&p#m4cfn*-Tc!LRi|BO{KFf0?TDJmZF0xq-L$OfmyPJ32llnt&Lk2jjCyAO=fLv5GhTR&08}R#<h)$A!em(3A9l*TOzHLZ9!;etTk-Hvn0ZsZK$Tgu|^wHFep<~Hc_=;P{Oli8)ItIEk&&w*v4k1fQ1!GQJ|U|7TPtji7>3#rb}#*i$bX>lUfkOnwc0)gf=OgMK)Zn%94$26q{Pfh^aP1M%p$j8#JjHZKTaHR9eiFV%pKF3n8(zl_r>KOd6_<TFkW@ShhlvSlFz}%us6CnzqcKBx0~uZIszfl%}g_)NN@^lW5x(v7-@16vmrlNm(sxM#Z69Z6h?WD+*z<uvWsGWoinov59OeHbhz(S(IT~O@(7CGMHtms?Dg(OE%SkOj8?b!A-H0$}y{KTS087Z6LD6TSRRw8mw9<ELNjv)KqF^ZJSX_*vyb+ZJDX7EQqPJO--qRXjX)%kZM2@WVKANY-2)d4OEt()uOX2WelQN(%7ukwx-Rf8x(9)F-&D`m1#|~n`2OEp+-?g*4C{RYitb2+N7<OCA76PMo`&U${CW_DW$Dc*sEe~'
        b'BG|SSuvTo<l-WgQYBngsEgMaeY>kSxDq9fNs>M-O$*Ts{3T9Y~D@18BMo}%4$txOaEseEestZM?ZCKkyrLtyBLq?UEB2on#N}8zASkbg5)dngmlW5kAme|!|+O4*hZ9r2kH5#<BBH3FOT1Bx{wNY(NfehLsYBX$GG*zgqWvxY~L{TXkv9g;aTG}!+BN1(}8WO2NCM{-=6+v4yZGwYs6h$OzilbPo6^h2z!BT3CV#&7AZKAS9jkPI8psk|WBW<BuLfWNm6t)z~!9{FkF<7Nyuq$fOwHDE`ZIf+{Mk6NFP{LV8t*M%st!8POqN29NXi{u4LnbV<Ns|f|(jhjQDF~RcMnOwcD#V*fXpK~uu#uQFQKF&~2sBwp#-z(25<+50lEy}mVWz}}Lk!4~Xw+D=RSBvqMm07JRT$Y;B&1T*B~WUOv5Q3_A&V4bj6_iu)=dzG)`=~Oz>6ec!AxR7O{7hlAz*9`7D))fiY!=*Mu?+oNW^5ZZKPH!R2a38sx~ntQASOJR8g#GD2<FHghW#$f;Nf_7K=rKVN5BcQBp}rQ5q$XZBm+08Ihtv43xnWCK#g$Q8O0F21^ub3QSQ(iyIOfB?wH5G*c9VAhgm;F%vT-qC$dTNTx){NuyyPLINaG$Y3#yXo90rv`Lv!Y?g*rBWa?^l>st9NvP97DJaQFB4mb=8Ioa`q7ux+r4Y=9EE<|d8e>Gnjgq8*HY`?RV_O=v7_AYuH5w{{)JEA1W@8pb6JaWb3ACbEAqIj|H3SxdvINR3Xo!k6DJY>)G|a?769qN`P}^YCB0?50MYPN-EKJ!cD`<+wvL&=_0Tr_-X;d{cGKNW&sVq}bie)oVMrsP$v6ZCTHj!IFwNbSdvZltswv^b}Yz>rbt+oqlt4!MwXvVZgw2>H#TNSca(`icCBUuw<QWR8RD;ktd7|T&vw3>#d$r52k*lcL6nUO?FjbhlN5ojRMwl*S6qiC@jG9<u;Sxlh~v5iHjtVXm}i)h%`rfNbc*s3ZG45kdI+Y)U>V_31aDiYY+Y(ZqUjf-fi%rvoCwXD=_CMC8MEi{J0A!3RuEMr<^QHe$nhKpj@)MVDtts0{kHY-dq8Z?_U85<F(+a<P&wMrCdw%Upc3TkO#qC(7#sW!z$NgBkOCT0p%5v_`&Vv}SnR?%3hD{N~}qG+h1u~bo5#?gaO8)yo}V`?bHh@%x?+9Fd_%8E9{MX0Ja(P-3S'
        b'tr*y>TFHXgw9R6p6^#+Gi)ji>V@%sdkj1fVZ6%8vB?j0i#F#cVEsbMX+eBilR!y;r#iG(tY$lBcjgn18MO0d}ZKR+g)SBBGtYRRnZ6%44qE)q_A*Dtn7Hp|DOJvxl)hlMOHY-y^Y%3_#Q*E+<#x}95MYfHxRxMFxMUu4@6{dt()L5o%YKs=cQ59&#qhi&mny95>&?d2s1jdaaLP*k7%Qj<Xv20qR#e#xM7AVmgP_!n3#!ZTp)L4^bEgDkMut+purKsBsB{ETH%w$?nN~9=_u$7u4LJeBQsBFfIQHsP?HE7h9ELf5>X*Ef(VwBX(MX?EKqby*oRbs6M*w%_7(PmOvENGIX)KZ4U7L#Nm#iFFENSevE+Jv%L)KQATt*olsC{}4PNere1ZCI_8+JduID>g_Kv6R`UWidr<t5zsQwu~DXwWPMGEh0%HHrUxL%xfmrDvN0|XqvVt$`fiys7$OC8ABMg7RhU46j8MjZLwBk5hD#PGZfg9C@Tp_)Y`L2O{Quzn8wt~HIlMaM$xt-B$Q&cM%AL)s5LVcGOb|PBC(Ain{ADX+Z#o#jB8}lRjCbHAdPHl+9gvoO{zxJRkbRcL{`jdHZqvTs@O<X7SUS9(NRQMm7)Z(v{f>V6^*qNZHsM?Y8yzcn^sm)LQSzvwx$f0(rIQDiq*3PC<QiEY{_M9wFWG07P4C!EhfrTR7FOJuo|%yphS}ugvqKl&}uf@Mzm<HnOkgD(WxlNZH;IdCdC?BOInx|Wo#{pZARNB!EGwGCd$pMn-<ZwipjKFSSXWdwI!sBVxTc15w?vODlHmBjf_dPX4K6@O_a?n+Jjcc%TcwBSk<zY(rg=O*<~i9Gh{TDFq%qDlR{$2QLU3y#KjiHirNa%v}00fm5Rx+L{+k+N|R{VjU-VhsH+;rv}B0IFjm;C6vA4zr3D(O#j<FKwu4zKRBUY)*2HXWCfgdtjU{7k7RK33MUA6vj99jW+h$_2C5;xbsHrL_)+-xEi$>Oz(Y7i!jTCHKV``0vj8vN1H5Re7TVmQRlNha)sfx`?V3tu>EK*Tp7{(16DBEP(F|1ai(PnE#)-hXFQk8<UYBd2S)wXIWn<<oP6lED(ZI!YtQnM>+GFWQBttvvSn_%4K6=P|ZhFVIDQM61e0Tv3$v?ii5YQ>BiHH%s{sMMP>%1K1R14%+7N-{DiqA`s$u~D#OEoj!*)kd^!Z4t4y#xpfV'
        b'RyC?LR8}o%D_FKofGub-v|=k`NuyL-Mp0U@qbmrqT9}r~+BLRHN<^U1S(IBE#iK<jY(+&znVD%cmeVn+i$PH)*xMS>ShEVnNt9Vw+G15RMH^(Ov4S#Ksxd{2P)VejMHr&7V#HcaW?BH)qT0k!qO{Fe#iJIZR9cdXqi8~kDA*|0#w=8AQE04DwFH`mQbwf7wltNC8)<1a6p+di!cAK#s~c@bvm;d&VKOx(k|5P2(IZi@kt|}QX>2GJvbNL~u~yiLEuz~LR>rJUZAQ^isWC;W2%w{6%9a!qZEF>pmWxA4sHQ=v#-l|^sM<AQEsJ9tMlo2en44-e6o%VoQM77{QfQ`;MPSxQ+A9_|reuwcMxxtBv8-x~6bi~=K&;h;6_iYCQC3P}wk$!Us*_9-M4BdIl@QZIO@v4>L{TX=CYDK9v5dx~Y+0I;q>~$DG8C<iGTJdl(+Vm!HZYRQGf71fqO@eHG@~;qq(z#>ipJWDMzyHKZG?)9%$lU5Vu=b9R0w85fTdz1S~ZJ7w2@@fDAAy@R!dVUhS=DM%*7iT*o;sbj8;jSC?b<%5=mmwiY1C^2(hzf#KclDG>w$9DOw2GHB%}~L7<`;wvjSwG+@$T*wJb=8pex8qS1|u37Z25Y^h=(B+OBaLq<rXpc-LHN=$`71u~@A)-+5hW@AMNWh6<hVziSrZM1+$kp&x5D8-Wm7(fKlnz5+Hr3)+yDv2h6BxM#%T1;pZ$)Pg_NvzWq2|&e)%`<GwiVG2qwu+?0&7|0(+Xz-Ru*Q{;iKSAKQb@@(j9M&eWt&AL!ow_V(I!I3(@2!o64A6osWFzaBTb_)loVviHITGewrtW(F-&YzCNW5usInsoX(^<MWi(izqf{jlQ(<PJ(GwO}tfrG&7))$rrdnB|Q)UrpqQsFwA*k6(0@x}nmWphZtXhaG5(KiADVk}t6BMb5A)=X#1579>G-Vk!HZ*9}n29vfQL<Q)GHO&A7^IPemN6h^YE34Fl0>ml6vRYhRA`_82!ln9M9Q+pW?2deNhFd`q>CD9VnY@os!}Etkcg;BOu*DMVPeWmGa~~c$umJwVvxy$RA_>TCSznaNYR-=gG5O%S}`V6lv!q(QzFr5(=4o1%3)F(niDe1Ql!!p31V1jX31?NmQ2ir6^O(vQI?uUv=pY>Qca3wL<-m}n%Y>kWt7^sP|cL3BO6dlCeYZnRf@zVL~K?nizS0-+eXq+'
        b'ZBuDmXtY+vsf5hZvRe%?t)U5}7TSbLEVY(yx{XRwEVhtk6b&@ZC5=o-s$iC8MpA0i6pISRtWir_W~M1>EZHK;n6iyXV<T#!St7F7rZkwUCctebB4$%cZJR|64XCM_n9!M`wu=;OR9IyUqZVdkH3_JT5kyp3pd?YIZ3RV{h}4#trou5KK*&WFX`pJ-4KYO;HnDAtXv0QoD%5QaH5+2a#7Pn@V{H~SO+wA0$u`9rteR^zkrK3Iib6DKwlFP4X{=IeF@Zo<AljlarY53`CZlZ@X2UU5Y(~+sRHmCUMU!STRTeWK&8SN>VAeH)#ic_?G|efflv7O8L1i;3nr4j@RI?JnVTz+*n6#n+nvDUHG+8N<l(cIiOd?R(lu4UOVJc`Q(nUa)iHIUhqKOoOVMZlO6^g}UYNnLNXv8(7fFexVV@npx3Q94w+i0PNtrZ%L1(q5j8jQ*kDKQn8WDPc!MnuJ;nX_18&|wWT8fKU^5LrqlXo@LpWSEg+qKdK=grw1nMWrnfjisir*|dltB*c{&A(k>^Or<HKL2V_C1(|Ins}-YRn6f1)tW;E0CYiBjKoL-+%^?M%m^DnoBM6x-jAAM=Vm8eqGSWiIM6rlN8(9E~21W!R#tgDbqJqT2G(u5CL838OqAeQ6B(aTyM9qywMMgB1B9gHn&9McGMwu9mjf-PZT8h}Hjhiv7X0mF;NJPfAixr~KXoyxe#?oyKBGp){Y?jK{ZCQ$Ksj^B*hSHlV*tXiXgxW&d6JTvB*|4J8DA`oDg4Gr^wyhg&6=Pa8h=W=UQ5yla)-kBtTNE2r8&w-fGi_?X+hu0WLV--Jvr{UVpw*3*wrawg3NcI+%EMNnOjgAMD;XM#TM=zjD`?cn)-0{H2CcTr3T#%wg=H4SqT0sViyKr_8kQ&&%}OXLu|k7Vwhc&ailbCpSg@OFG**pRD`RUKsuIOw*w&4rtXQjKX*CKOu&tGaH54@p#Ti0I)vF5{%~`cJNfyPisMy+#gA_*EHceQz#ZeN5#i5wQRVG^!R*H=lBV$r(DA^2HHL<kGsMc*oWhBieLY6iwWmIi!TM=tkDzSpvHH%TAw5F_TWw914nKsoEEks}}8L%WujZvuD!ckF;8a5c!h@{D*Ojx2Siy^j?YD$FE7O`l?(WaTHC8W}5kkrzaHZ;b?vNW3*(Wz+Iqf$sI5eCXs$lDPWwF$D7R7Tqy4Mx(+r85dOX41w|'
        b'M9m~osy2;As0j!vVXP=+n`$*hQLAkmZDUmwZAQhmFl$Dji73#O6k3yGP$GzksH0#Nw8|~0Y!hlLVQd=G+hc5PQKC}B8pRbBi)uoM)N2%KNZKq^Z5tUjG?WCy(=?hb8x<8B8j7g4HKfr|s%2!vZ5E2uZK5?$QW&wKD;kZ1MP#J3YB6Y%#=%jsV`R}uu^UQKTSkjT8q#FcMU0jyBLW(ttW;R2Wk6PJ%_0a<84CuGKuwHggwcY5N{K3KHc>+>OJbOl6q+MVHH=Xf#%9_qTM}a|3~d`@N+zQkX3<(T35{c9lFXuHS`yS+i(^`4s2NNO#+j^X6JarctW?t!38=v)A&H|=8(^Y?Y|M?CO2M(BDumGxRA8nlAf+aeQWBKNNFxeO5k|^J(Wx>PO|elkMTnBj#%ZV`tePxXsM;tLp@7Or%q=!WEjG3>hLtu-Yb47utZK!g$r(#wV*~=wlxtFGnvJ$LMyVuFG>pVnD4L08$wN|8Gie&dv{Xt&5wJ|Dn*kP!BvE9vO(?RaX%U!B8#DqmCNwI>Ho|CRDN1A(hLtmBtg^`iHqmKDL8}{Rj0&x`l`%$^#Th0wS~O}j)><k|Nm$fa+LEA&B2ptFWSO*TsDjotS|KRgOEx8%nOTjfZCKex2H4t-Mw%@xg3O}QSc){V+Z33#jGByFMmEv4M$xr1QB)L3R8(4{BvM!_OvzEEfkYb^)M1ff3nsD{A}um0n=~w2Orp&z6m3S0kjax`OGRj~r4=OsYb2CR3nhY>5uqkVX^n_Yl#0<L$Vn8&Hi*$`H4MmE7OgZ)vPhz(sFX#PY?YLo2%@Zpuv!xqqatG)Y-%<PZHrVTCL>1JEt!mwWi(hz5wcWTjg-X-*_10XRg&357Ah-PN;buc0~BV3v5G8JqiSXiWQ$3PEhd7BOla0ISlFoAN{uYBqOnj=6q#8}nPSw<Lla4oF_=jP83<%lqRA>r7}`oqFsP{1#L-DC)NPFw1O!;q6s40<n-WIGjf*D5M%d9si)ot48bebwDJ4dYNNO>SL9}C3ZDSj3V`R1=no1=sRBDRJ2GLPLqhx}L43;T1CR0RMD<D{m$wN&lWhIac7{;We*tTYpiDYD=Mw=S3jS-5B2%BKZwTg`vHUhN}RxHe06v{TnQ3w=?F$yeZqO@a1O%_7QSjLS=nMkx~s4&Y+$+T#+mMu^lC9xD>#HNZgU;}7PVg)Txip;@SG+JghD^g^$'
        b'C?Yh82@1;8p=$~xvZTzL3@MXLl`>2e(*Y$JAqvG2MwvyR5Xn&@j1{KEF<Gk_TDB^(TLlDTA&S~DYedS%+9<6W(Po9QY?{S`Shk|kXtfqF&8VuxT2N4|p+?GPtV)E8A(bT-$~KDFO-YK{Sdlc4)v&Un(3qksSedXkF{rVvrqXPd$gPmpfwW6fO}1gJsHn7TmO`sanI_U>QH`}3n^wT2EX!1dn-n70qSXefu~rSSvm-GpT4ifeTTII~(N@gXF+&Ly%2sT&($$-6r5eWBEjBYOM6o4kwOVa8jjblpShQLqA~doojiSRgB&Lv|n?|(M#u!Yb$TlRYX=Jk~rWjH(MAT`qnV4v#Q5mAkDIye-G{~URRFX7irJ0jfU@W4IqKTR$5?E2IYMEHr%#F1c#Zg5Optji2STYe&RT@&URBBCQXpOO^7^I^cC@_$wv7)G|H5o0Diovb6#kRteX|^haWvI<$5ves}Y?zTWR24L+R$4Y?4Mu7Nu&gPXl+`suQnpd6YQ>OK62!5#O=D4FB4krclLa&~N`k1{7~3goVHPlIi*2lG%5ADO7O9&-V`EenEw(MNZETv%!5dQzttJN8(J4_eQK;KVw3{WOqEczCp^^$)V$ww>+G3kP*v%VEBBq&HDp{p0l1RvHnqwszEhQGjlxAwpjhkCcjY%@oO=f7Q#Yk<8Y=B!$EwN%nMA9QflObw~lxDz|ELIrGlr55_q()?x$wDh6XiYYXO%bF?l1OZmL`>6c*wShd8MFeiq=>fOUTb)jwu-D^v?jKVqS~S$%qvl~irJ-E8f=toZH=hdH4P~u&9qx(8!IW9ENUB3u%i-@wHVqa!8R>u*fx!-ZChg18n)VnHY+nEV{KAf6>Sk)B{qa>L}u97)+()oWR|oRtya?2ZL*n^Q(D4<X3{BC*%Df4OJQX+ty5W1vr{#!#cX2~Y*TGR3Ney4%GgUaZLO$VNgGsF!Zw2%BwAUEEkcN^4U}aAYHX>kw!&4KjkZxWnToZx32CC4EDCBW)-8pyn{5Sb){|I7H6+Ydt*};V6cYs2HY%G2&8?MfW|WO$lVsIFs~Z|3#U-{V+FK|YDru(MD;Bg`*-aE!+Xk&O8Zx%oOw`n2EW=jWRcKjDV{MIXC8;f`hO$|LX_d9CEn{Y^$}(eU+ALLw4Y9F}ShC9+g*L6INgzvRA}b}MZHpQ$M%Ghi);3bu3u+rg+Njv243!%a!A99e'
        b'QMC;~X<FE8TWF1%wks^nimev3XsR~Y*r?H>td`ieiw4#)Y7J%ulU6NQszNc1rDS5ov`MxqBW#+BQLT#`8WLp{j8%<nZHq>YGijKjG*;B0lqS|T)NK}`sI@_2)-9<dEugIy)rtx=3L8;{ZL*?cOKfP=YB3hYQB*~#1vN8KO^On&irA8iVwtN9)=Z4GshYG=s7bR{rZkPTj<#jZCZaWjsiAFAXrXPCwhGFvr8cc(TL@~6RMyOE8WS?KZAFrWDFv1_X(kojy3}gQ7Pi=;jV3Zpwyj01tkElFM##2NY@)1LD`>@ITNc(W8r728i7lf>)+<JVGE{8MWP*x~wHB;mqS;$*8!KgOs;ywy0c=*XZB{nS+eKq)ik8ueqFV}Vtjwb{fksv}Y}DIGD->$kHnDA!XtHZ$+L9|!+HEzFZM2OoL90?(t)Uub##S1#)=OcEthTl)w$jb9Oj-)q8I431Qa05ZX11DI)GIMtWv0>zF<Um0lUA9w+AL8OZ5GDcB9hgp%4Hd?2A0%iwH2~9rE3dmTLrUNDv37K+e>L|R$*8xMXXhgsWmfVtWmJaHCVD^8)QwkD-~$Av8dWB7`D-()LT)tCfGKTq%};XnN3J-MPiDLL|RRwXpM|ArplH^rpscsLsl&ow$ZkLs|m7WVwfcq292g`8dGLsv12lsU^ZlJO`6H6HbX|%jkQH-q!kic(QO$vrM5MTXt5Jwts11&vTbC>HX@s5wvDW9sL^dkqN_tAZDNu(glV-DRG?N?P_o-<h-DPaMY1iD*p!lK8(Au0LYkRDC2Gc_6cw=<SfOo^wIEDYtktPWnM+9)G`7-c*&!w}8cJeqjWX6XincWx$s19uQ9)~CZKG-{MH>-RXo}GpS*tQy)+Aah7Q#lPO_XNZHMD4y)R?qdf@0fENwlUY)niGtTFj{mY_ehnNhLKIEk-RC*xO>-DoLv`Lsp`g+OU$d49jhjqikB*N;P8I!7YuH*0rjQjbPZ8vbLp7Wj2dsskJ7-M$$Htt7gj94U1w{#h|r~qN34=s-s11V?~8BZD`iTiAvfnj8$TZmfAFGD^aybYhtL1(OM*;F}0$qi)l8RCYiP^Mlpq$wW75~v|5d;8*LkE$%?EgMmCMKRgz|=Fwm&8X-LYNRMaUJ%FQg=w!)fCwuEIdrbUUBn5~vrRHbE=7{Zp(w9TyBB`vb4tVAmy+GK53HnFKSGStnXEsc_i7^7C$'
        b'$^y|XtXOKan^`rB6{8Wg79(1*m5idWQz+H4ji{uyvovd1)L7WDXthO+ibiUUWg|v5v00X*XpN>y?&T3CsWnJUwkis-wUVrw*s6_Usw{1?TUHs2YO!e}VVP|zio#l%wr0k$mZ558qZEcyXu)FCSg=vHEu$LNjj5*Aj0%ORLn5fkD-&g`8pLZRrIsm_m6L3xZ6?+t+6t`9*`-LU6|80{gl1$+Qc9C!Y*d<NtXXJKtR_}vrpnUIiw49-#jPcxwHs?2VyzJsjFqCQHjTBhRyK($qZOj4(Xv|*VvA_8wNO@~p_53GB++YXWusX(O3c*A+KseCSlelqks(5@tX4}JS(?zTjj4$!YDi|5qa~^`YZf(|K(^GD+C?<eDL|^sOKq!Qp)66VO|)7y7TQfki5pg+6_}|jVMP{<EvhPlwi3pymXk)tvdY+^rJ=P2q}nuUmR2gp#TAXFYb2PaYQ=0Rlx9|DR?Muj#G7qRwulv&vKt!M+R$5Q(NRXxtePfOW^7R#MOdwgHjS}sMzLa(SgJNntqq3I);603wrZ_tt%%f98LES9Q4OfAwzEN7AlV{pDYIi_D8_1L+M1Nc3T(7tsj^!!wHdaiHdG}^fw0N~m`un9VFD&gDQSxvWSME1vIsJ2K+OrIDJZgK0%mB+GL&hhlNGjV4Yf8_OJ<;vt3kFbTA67z8&XkPF-+9RuvIlS+OnExD8|JasMdpQ&7z`<8ZDICEtJ^WEm3S$W@~7&W-Bt%Y|2vw84Ey3Sk^RYA}wO6Fj`=yjU^C9jgrQVqNt%n)KVKPHY(bTft5%oXbou?i&0uAsw+vP(<zoqBSi}-BTUpWP@6{C8L=cbZK%a)*x0IBqD)I{i5Ac;p-rW-t(CKBTEVDdt8C3!QnfP*VOg72HdawalV+@unrlV1C2VMG8${Ky0@@9WW|+*@vlD7qrA)R#vL&sQw$ZauFxa73v{W@QMJTFmLR4y?gKTZ9FxoO~Z5rBPr6h|nmZ-I}BUv>7rL0<FD`8op+9t|PsceSHCM_DKSkbFvOxsf{YRuJHieXKYNiwmN8Czu;B{tJpmW69XYMC2GDmIEXw$ZAKP{~D^SWT%4wK67K7A+dssw^zpgC?eln`up{s8Y<MTV|UgmfI}U$u_3JNg-Ovtk$-*Mrko7BxISaYME*h+hbVNYa1Fi+DTGN7SzpT%9(7Y(#mb7SW9Huu(GPzOBig{n-tcl*ru~f'
        b'F<C6rXxfIOXt2{`RA|~}BBa!5EfQ%gX%j|CjBROB%1bphWo=kODM2hG#-<i#($Q2%tX3N&lT<b~jWT60n?%hT!(^fpXpx%6q?r+G0i;bvNU=*q%u_Pj4NOus5)lYy4AmJ@q>{EaGMhz(q9I#gmI9eDXl<%CiqWd36lIo8ut}{_ZLLOV%N49uZ3|*%l4}whGTRixQL7s(X4Ke1&8eFuMQSmzv|3W6O|unQgpDDqWoES2TWuzm+JdnlC5%vwwUbnZMo}cnBoiYQrd6X_iDD$!q^3sNFF0D3P{|0jkyN2pCW0(2M6#I5WYc7}X4utQ#SxlOHiH^lAe%;J+EFzEv{+MRX2h|wQC7Aj(Q6eJO<2}uM#*Z?Vp|H^8dx;56^mJAg#~I0QdSbkt7#3CMX@2IHd`Pzu$n1Nh*YJGn--QuHBA`RNS2n(F|ssiA)1+K8)|0R7GyO|vYM%qlr(B8EYhh>W=XNEn#7ot$xyMCWZ7d_)@-z;qcIGOf||^>YGpBO)Ws~tLpGUFwkDR+Aw*HNC1@$I*_BBtriF^g%@MYZO@l)wvQ4&Sv81G{8l;63+ZnPX%*#y~rZmZ+Y*R6lOK&-`X4IBgw9=y5Evac1*c&9YOs3M5QZbn{v{{n|31*WuD-6l2M%cuW7LrCylA*0_2@-@!q|s#-+Cf2EH5IjNBA8WT#@eGcC5=*>8HTGwS~kODX=7~=*{qF?h}gD<*3h;~Lt|)JvZPB2*_O2sqcc+0%+hVPWh$kHuuZPpRXJ&?rZjA@HltH0LQGU>%-WPqV$^AyDq^Z5V_7X5YQ`%url_Q;4I0Z6P?}|>iLIuIOG`$mm|9Fz1xhwGQEj$Oim=kMQHrrfFk&RunUvCm6Jpj`W~@YsCYdV51cFMa(N>JHnk;H;mL_azr4U#c$dnXhO3a&3)tbsMY^Wld%+&_eVr-bKM%qneQ)Mh{Xl<~@qgfLe)rMBuOw3ylhGJ_ZB9$7`NLo}@En=xNC?iP(8j-QJDXkV%4BDcSjHM>VDkEsdF(%kZ7MY6KM6o4pD@sBsGFCRDQz%0whHV)%Y{^kJr9(u5ET(BGgqk);+9c3yXqmK0VwG%dqe~+bD#43oDw-9IHHwn9MAoHjrL!vqX3eRaGPP_;D%hrE+99;rS(_0X8p4}On^g;7q_ZJ4refMuHU+ezTWmDOwXv~lGc}5`#7T`(+cAc!w2MI)l@%o>m@_G8MzT?`'
        b'8Mab3v?ZF2nwqwjz^#(YDvhj`px8F8jkQ>?%|U6SOBIW3*4d_rVWP^mf=g+z$r~EeQ&CpT*xNy^qS)0YO|)uLWt3WGjG3^iLuiK3)kNDwnXH<`+XyK}(rk^j5t*Yfl5L7A#?s41jij1r*)o>VQMEM$R?OPcnz2J7nQa=>hE~F>F*U6=+iD9bDm0{o){4|@*nne5wym=ju^T4Rvqf!5BW)XOZIap~wu@@TZH-l8#v3-++cd(XL9`VXO|~>u8l^CjBFUwU0kW3TXiaN2Q#G`P$+T=}%PEwSN@gZTjkMVknTAbJgkiGLqA1a9v1?l~Hlu9`GHlSKtdJEpj8@58Qbw%8B_))^S+P{Yu%^kGOA|(5l%`B<+KH0MwM0flsg^cmZHh}om?1R6hEXu3lp={#nNcK6(ouv+iISsDQd3INu^Kj|gi*3$Ln0Q%2ALQc7{+BLO*2ap#Sv&(i!>IZlNw~9M3gkL7`6;zQy8H!Lkc03Y?Ua9L_}>S31uk}A(kx0#*Kq$O(;}j6wso~A~s7x)?{spv8rs%nkBTWFpO&1Cdv|RR4I}+%&C?{NtTGr+aXM&BTSUaRcUOQD<fjDqHT)WvLjiO7E;toTN;B~XtdNQ+B9oT29%nrHpYz`N*2c0jkFb#sWqt9k~LV^$Vp=)vSyal%(F5`Sr!%&Ss9wqt+9%kjf^bXX+~6yHpOVIP@)kk+O}2|v%9)yYYdGMZAMIEZIaqH*)^<f7E2Y2QEgT>qXw31O_sAO5)DR_sb!j_X4(m9GQp~il2qG9u^UMgYLi&iwo*pg%CjVqB{t1Qv|C2BCe&+a+BG2rQ7Uax2{UTNt(uJ0f<*$AirZy2YBiKL6I)i1S*lf;DYPkVBwEBXTPoT%D{9!pwFOx+LXAw(WW}n*wvAPcA!v{*6@wbq#j$KkB^9KMY+Dwh$&DtoS}{^lttMp=8I*0KYi4bjXw0bAq)JkaM%gT;jjA>ZjfkrV+Oex@3@E`y6jr8{B&L{@DoEJ{EUY#L!Y#H!*leY+SzB1zVS>h@q}tXaY$&2an_6WgYTGHc%Gp^atfs{np{1}<S&XflGOJ@1nX6Jn*rv^>vl*7lEZAznirQ&bQc?;G43f4snIzDrRs&J18$eqXWT6n%3~b3pnTn#=icrZATUgr^Y-FoNV_RceYZV5pK^U~rloKRO8yhnSWi~8PQLUp*s~D!Oi4vMokrqL=l}$j)B?>}R'
        b'Bx`JIX+sr8HK>V+iv?)blvzcwTM?3t7>%@S+JzNGw5lz!8$`=ZVJ0bxp;Cy5Q$~aYD3lSC18Syf3Y5iS)}|5}TNQ@NGi6~$%G*|DGf9L@rcr3Ewkon{+Zz#9jT)m-troGiqOofhD5#?im9e(c8%EODD=}<VwIgXv#>KH&wXB*XppCJbQH`q`Xx5^pZH-b*q}vG*nnH?8V;ZKTF=Ja8twpvq8ZA+yZ6Si&8W_~nHmuo7ZKamUG>cM*7Fkt|K~|u)TQwL^N?J-bTFpYrQ&=QZM8#~{w#i|#TSB&Mwj?%6ZA)rnNNlF9vbHFrZCQ&kT8mbUY->iw(W@0!lNGjQFs)1}jVWwssI85tHq>ntVm39SZ5X21+6{=Ug4<TqGK^5xhOEhD8YtTqHVR86w$WNOkWs0WWLQx{Qx#basI+Tj#w0^+7TY0`6k%AVR#Pizww04i+BT{!j20_m$Z9pIHnFP~!HSC7Hj1r^Z7jtGk&@Udw3Z`SqOx09v}ndQD{9!)n<|8}GDcc6DVtMlQ#P#C6vB;4(<+M5RyNwjnFVc)R8^BmY$ZvwXxd8}LsJPWY}J*UC>5=vRBeqiG+Rlv7_G8VXxP<atrn7^)-h42pv*|BVU&whShQ4F)}bP#v9fGQA&Q{28wH}aOBIc*%?7q)S~e4Hm`PO0mWxv@VI+;CMk=7&6{I6YlE$?XGR3iqEuz@Qv{G6$l^YSW3el|?+ZC~@HnC_Z!EKXjHrS1=7R*^BqQglMr9~1fNlmSdZ55)8tkP|bSYb`Fm4j0X)NK<)#T67%nrj*(WZ8yMft8F{!K_mz%vppCn31S6N`_G|Fd>RGq6#!*WSUWfQzok`Nu)JRs8c}E8n$W`wv5V3%4;)PErwRqOsvH#DUxO=$|X$((o|YCl+kTi){{o58Bwc7jAXGTsuh_*TM2DUscAy6Mw?42O^O0$!Kko?(wb^5DTYf1g@Te|S)~>+MUka4$znl;MHZuGTSZA)qS2_aqg1jaVz$K@LbYb5Rsyl9hS1eXsff}orIiV_u}K;$WU-Le*sE<Cq^n|6V%a6LStijVXtu1DD;sMjlUAk`H4LcHku^1BnpuIYRxzTYji@%ZEu$-D)tIKrVoYk(#!;y>YAKr5jg74qHE1<sSgRqe8zo~bqiY7y8jV;BMlFKa)-h<?8(^X}XvA7dO{_&xl8F*2q-bg~v8l6DQnr(9QbQYTjW)zujf)n='
        b'Y(~YkqOg%{M$}lv5wcn$prqC|u^6_KQd>;KZK^9`tW}L;MX{)i$}y~3gHjf;sx69)TR}#Mg3(yEgpEentQLrhWg1GOSlF$Yn$c~IQH_jk8*L@Dn?!1|R?%9Gv9>KT+hEjfjkYyKL>pk%DKu(HEfi~3HL<K{+SW0)q}VGY44|u2*{c*WMrzrsHl+=zvWnXjVWJaDR?#scrLtM6u|`_kY^1_j61LRaH5#K8WI=4Llqs5xwj$b1qKb=RBWVL-jiYKNlG-+uQbyR?D;5o!Q%Wrf1QQ~HCW);ywX&OKjhZq@)Y#S{NJf~d0h3J_CV>zLEXZh3NR*ZWgEBN^Yiw4<ShhBeM9qL%MG;FzMhS+-k{KqMV{MaS+hW=(+7oI<VvU;Esxq;PP-QHMY_)4OAzL*mF<To^XboW6+D&bZu@$sZZ5m@D+eVE=v8>IkmWvj*Ym;cJWVTA!q|8*Yt&ObHCc{XI8k)(WEXI+wt(3`Nrp;SWW~NZvYHe5)&1ssOY>~3I+OU&s+JK-M$k<hC%xYE*S+i1G32a8xtu$?IHIiFlS(IfdwpJRmQL>v9H3eqM%+xb#*b+7tYFk3sTO(qrw2HRblFX*8!i}nplq52?+Ksg`nW!r$W>YIMELN?vRuzp#YHUfQZK$l-L6t_@m6X+nnzdrsO{G@S*%-8oVO6X)D`+;UTMa@&BS_VQR#R=1DVm!ljZ7rjm6K|khE_FZGMTcKw#p5eOc_;;S*Wboqh)NYYHY2uMTHu+DK?F(ZJ8#bqbAd3ZHUIGqfw>}Yi4UKrqY>`EV7bptU+m@$grTG%WF1MYRxT@%8`p%63I!dZABX@Y{99RY7A2a1hZtUjFBZ3V74tLs*SaxtZky&HE4?3BG@RTwUc5blA^}6Xwgub#*(7cMX@H)3e8L+VOvX66|G6OD69z>Q&w$?HrlbaD;rIbR<v1?%UdB8jkeY;WD8)n%*jNRn`vwt4NF+Hl&!KVX0f&_Gg4}bS_(-Og4)KyXp1IIi&apTVyi;Mt+9y>iK@1vY@2E*p^|9LvNVk*VoZ>lg>70hR;3bUpslrLrr4tyEn&4Si)k3Nn?}|{F=CP{Dq5mOnXJiLY}R2@DAw4v#8y<=n4(D=6^%`j$dheSMyP@<Qd*+}RItky*s!%t8ImZIWQ?q{Ej1>iQ#8zzG9ePyTUutewyc`WjZ7&;7|k0tX>75Pi!&;1M$x6VvTGV_S}M~u'
        b'nVGRBOtD2-GiaJ&DXLjyTMV_0nq;z5OCnQArjQ$JRT`@inrxPe$kAp@vm;bi$yzlg(Y6$pGb<}*DB4WY$e3!%R!d<;Bq>^%R1&R<R?AI`LLn_HW+H4sHma7j6|%BgV#Y?O+Zd~3Sv5>TYg=0sh*Fv)lE&DosU<Bk7*tZit0>9^W>zZ|n^s{$i(4~gW>T741ygBdZH#EPv8KyL#fxdFv{unggK90IZEDeC*4Q<o%57|IqRL3kqS~Wd5wvYsii<HI#jI*7sLaWf+iDid#SN&`Qxw}PZ7qbGHn2=q+L^4DX^~{KQe@cCKvAkpY%Pi_R+9>8nzK=&YEv@IO|)#LQKrf%MT%)tET*NAYGpPW+D611N>O7?ZKk%3utw4r(N>h$wTW7jB~e*66_Peqn?_XDlG76k(iUlA(@`lJkj!mH$*f6|(w4%MSu-O>H7Q~-v@=npsSukBMF48dQze^GwKB1*HEc$dsjN&}V>Fu#k!=KRW~gMNXwP;{c9tczW>u*LvT2sggcnXrn!atXOl%QmwHUKS7C^FFWlDnDHj86aRb<tv3dyu=Sjk{b6(OrcCaNrLLXbpSDlLl{ENc`M7O}Q188)$77|F0`sM<){5)G_uXwj)PfYq_JW|gdonHw_5WWh*lY{IP@XqypM8nPlqM%cwHti;k=MWUvdlVM81Ql`Xg1*J)1QEi0VGTMVtjM`fms-&RPERCtP5w<8Y7?V&|i&AV+u#8AmYe6$6s${WENLx!aq}pXHD61J+h)Yaql#G?KY*|eJC6;WZh*Lon#FI3V)@7o}O)+XPgw%+#ZAFEWDr0G7VzEXFEww>nkf2hkm1>OvwFr|I!!)Kuv7{|Qs4-(^SW`yWXv;RGO%g(kQ6@|>DlHnLQBh@?s}h#6rejLkK%r@^DXkJ9n^`t3v2C)NO<Nj@qS_L+QK^)pC5@I<h9adl#Mw3tHd01R%w~y1TNz4Y4HhVkq-H}fBSIMpG=|M++g2@NwTx?2EZZ_`8r3sO7-KO>CTg1sGMY`aWkfd3w5HKnw#JyWjM&LY*3!+DwkXV$OjgBXMvT-dqf%6C6m3OnEgNE})=OfOWX-0atR<zTw3>p_v8j=mjbmzA6tf!)(l*j1wiIoOixz6wm6oX%vr=j>1z@N{RAOa@Rw^wjNuV?gBC%p-ii;a#V--|u7R=F$V?>onR+?xlZ6+upZ6ai)D9bX^NhupqY|TZrwA#cX'
        b'OBRYrh>Z%ymYN$<OESdCBAQY}sZ7&p5{z3!Xj??H7EPu}O-f2NM6_0-+ZHh_lu&5Iq|nVosfgMshMJ93%^DiTXpk*rlVYYzGDTRnHHoy!n3G9~F%V5KQmEOPHd>9dMNHa4n_`PrEkKf5EsI4;FoiXZQHq3;rW<K0%&nl?VW^~~1jR#96%DLuB^oNpZH;SU+Dl^CqSIoQ)KptTB->JGwt=M@HlWoO%57`|B$AmHiZ+c&jYMsgN@b<8!6ee!SfP}XtZhaWHZhiKV`?^$OxsPif}?DfvS8TKSt2$h327>uLl#=BS}m+LWg22>w$_b|DU6G2K&s5L%S}QGOEXcTOhF}+5vmOs$+2jt&6dQ|FxsN421`aww3f`E+h&%FRE>~iv4dKR7NcZ}v8zR+7NUz9HHykw#+0oL(j;YO%EDMGDAJl~s#7Vcl?F=KNs*~SnFV8G5*tOVn$fm`#*~Vr%P?iMS(;|iipm-p5vbIp(q<E7Al8kfq?%b)#ENB85eX5bwkAfcWTKm4MlngPnW<T*DYH?v7ED^Pn+9tMXj5p$WkzU|V#bvsrp-z-MU}LzvP^0TtSd!=*4miSsWy_+Eh3iInVD^iRBDW9wT-k^i&+E~NLZ4Z6v<+2%rhFr6KKOt8a1hzEh;lJEiFn+iv?mDH8L8N8xbj!SvDIjV{C?ziy2aum6U9mX=JFDWd>UqtWvUCEi#mtFk%KqS(c1iHqskqf?{hnDT6d^lA}@-5@iH3SdwN56E%q<Q3Z-1#Atx1vO=^el0g!fv6xI4GfHIEOpH~M%*3fS$V7rAu~5P+s8Y3|OGTJPi)Y;32+Bk%X)P?Rvdc=^S|V1ot7v8wwF0(Hq)l0=Xj5n@mY}J!Z6LM~Y*d!5Y67vMX|0V|GJ={Ys<uN`jTp8ymTOxI8LKS@5^9*Wg@%wdZE7`^(z6=2NXoIOqS`hEGP0Wnn`B!;t!B}z3~Ms8RF=t2XtvVJGf|6J%}THoQfwhwEu&hEwv1K{X)1{<noYG7i*2#1V`8*SwPf2Bky*5Y)n+McWh4n&+KHKLX(rhkqcp)SsT&hwrL?J)NwSnH4K-~GQU#c>s%5iDGNV-$S}7pd%r>^oRk1S4Ri%?w4NA;b#b%*l5saW!3fnfI(%9KpWv#SJ3dMyjsi>PM!m|q-Mx$+`8Z8+ULrPOqC8Va9YShYr#8S}3qcvr1GA5&1#%8o?6xwFW&6%vxtj%Sn'
        b'X;w5-L8De|wKP<1vMPg9BF#39H5(gP+gR0T+EO%8G%&Uiku902nkH*#){AY6QwE}n+fv!1S{WNfjk8rMX<;iiGbpoaXd6jPZ6wPQs;0$iF_Z~0Ew<Sf*sYlon^`S3pj287CRW94m8AsI#-nLAiDFvWBQ-)>Y?%{9jWH5z$+4<aD-uzX$+V`H**0RDv9+kxA(Lq&D6K<EYf*+xHiK$d)smzuHrXMmjYwpQGa+rHZ7HiQSc5X!2$MFMMApo-lCo_!+L@~&&9bvHjZ_rWYF5!(DvY*d%M@%aMr~1M6tQNhMQUY2W<x77$eM~^OwyqV4O&fTrHgG!M2RaEjWS4<ZJM^$6Ek70O=2ynEu$41Ya3vVNwn0aSSps)EZIPmf`pQ`)(IIfgwt(F8p@klv=++Qtt8Qmtid*0Wg6R9rV7P1MNJe4%T%J+sar~|V5?*{LbeuLDXVNzl_ZQz)Y7uqZHkE4$!!{=M$u|2Wvo^;G}bl-SgokG*)}zht)p3jNT$`JTWoEqm1Q!4Qq54N(v;YgvusM%wyb8O8&hD)#!w3^%Vw1VGeoVRD=Q^zm24|$8%<W0tc5XZDVmba8Cpab(M?S(Xw??hDW(ciL9|IS%&b*H(XCasv296NCQXf!R>7=6DY7M^sMge4)f;88CWe;St+vz^BWfnmP}P|jlL@0x*kf3uYALkV5{i>1luf9$8Wp0kv@NPOrpVd_YzrAITBxm5Nn=|Pv}|h|K~)<@+9q2?X*S7%$ysEyth7iQSep@Itsz+!6*6T6OtRZsEonB5ZH<j4O=&YU&6czhVKmyT(P^c$vsNov6xK~ii&`SFw%b&QrIfZbg{CIP)_{-|ZLL+CHK4Re+aY6VRLzMtQ3EoOYhy_(D;lO{w#}BMh>J^VEJ%taww7krqO8_IZAc}PMM`Bb%1KGJB~Zm<NK<B-u@>2ql(JI=V%RYTv0BkqTN$jYOKb`$X3d)llWn#&5n5uHDw&#zt&-WMLM;ZQ*e#_kMzos<R<f}*5^EJ8t+rOoixFahrM5JiSg5L-X(6O$+ht9gVr{Y}QcbptX)4++tZlJvSWQ$`3npfh7S$oK5)#dsOt!R|jS;k(jAKg*ktvj00aTW>(^g20ip<GVNU=?3nKqIl+Ge9$8&YjyjIk)Bs~bdZTQr5V)PyA=8!Am{Mm3U<)MPa#D@BxPD9I#}Mlv%gMN(#@(^MpcS_LglGYz&hY$QuY'
        b'VMLlKrLaY;HkC1?V68$nf{P`TDr+K1tckXQEXi3}D$%x6V`9l<X=7z3HfW6oDAk!zOEt1>fu^;TWU!W)vZ#$owxq-|woNvoTA8w$5VFfmlPp_p87S6hOiY_ehH9k2v0)_}64r$^qhhicDrB~7nWUD=Xsv2C4Wx-Sp{9teTTCseHj0Wi#Z04GNvhSE_jbsM8bq6EtW7jxO^U^8NVJmKva?u~tgTGewu4I`(w2#gTGFU(H4wF9X&BQ<LQI=#WVFp}si_di+icaC+8Wl;Rj?ZqRh6>LY&OE0V@9R5hG|+9teO-{8f97{*tE)%8yjrOWr~#AjV97eFiS|5A`?xOVv%b`n%1nvG-wlTXja;-YFZjbWSFMSY^@Sg7+OfRfm*SvZAnvG1qx=P6`0yBWm{58%O)brTGm)vlEDg$nItq@R#saqme|u~wu*?@u~@OHF^M)d6)|lR&1S7K*_uo#iDhbL)G}7F8)c$s%@VNIQAD<8sFfBbM%dO$)MUwM*iA)>u}syHN^ET=ZHmGwXp04;TNz-4v`MQ>gHtg;lQytTq{?lZ3oVAG!qZyDDVA9l&8mc3H3F*BGO>!-)W*~qlFCsg#bT+orrNby#;|PKEv2$-qgYnN)~c4&jiX^!!nRSPT1}a1HjPqi8aCS$mdY)nTWd*dt6{M-R>fm#EkUU*vTbV{M!;-~YK^U=Hr8y5DowV7S~jSxZKRE@va+_qwHs|%Wo8s9vsg`)Y$nvHtpeIxAx&9|)tefzS*tLnGMQU!rrQNETVqffs#eLes+$Q~(5<2omJ4W^NimH<1&tWVvPD6N%`u@O7_l<Z5p6}WSkh8h!HY!1QyMLc8)*n_7>sO<jH1YDK?pIVn;IC{!byP|gBdbKp_?$a0?B0BHKN54lR{cbFlw=qBDE&AGE&Q6t*d0V4WhP*v?k4>+ACo;D`42GT2-M@wMC<9&~36xB`YY@*=S-$3Z~S`ZBQDuqgqg52-+y7Y;7ePCR#O$4UMvkHKPed3RIg$1WZY>By3m;Hd4d|sDom$teXs=#D<wdQfPx3NU@C?R+23iG?8RR4W?NoL=;;E0JBD<!eB|FG9-;m$);jbYKvwh3K6AE0;HozW>ltvnvx?^Or}K@h|v_w28}i-jUtHzVT^^M#3dybAgI|JTBMaTDJ<J4mSZT{s;b!9BWfEZwPpphrYf<jO}5zB!D6J;7RK6&!L=K0B~~@I4Pc{a'
        b'wkX>{Xrob4qgtrRRB0wq%FQKAQKYe;)GAw58Z>PN)N5$fl+`kdjBOih5oBeIFxJ}|(W$K#qQ=Eq${QAD#>UzsQ9=P|qKcxdYZ|DnH5L}rK#1C9DUz9`OF<ahK+`6wS{9*_g2+oEW{PdLY-O<38D&~FrrDEPsMQ*vwTl)JsSQk&+9=RQ+R<QHGL~AaX4ODeY6PU(NJNRLBOux;HpQ(mHH}ixmTJpO8nRF=N^F{AT9G9tm8>lc#;DdUlUh`?5|Np-R0fGwwQY*FYy?v@RW?e6wINNSDywR$jHrbgR!K^+YJ{z&Nk9Bu$rRy2LfFS(Km'
    )
    data=bz2.decompress(base64.b85decode(encoded))
    require(len(data)==1646705 and max(data)<=1)
    return data


def joint_region(h, g, low, high, atoms, bnd, delta, cap=False, price=0, earn=0, slots=(), main=False,late=False, lines=(), line_slot=-1, refs=(),case=0,who=-1,rad=1000,third=None,dirs=(),tensors=(),pairs=(),masks=()):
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
    # Match each signed moment test to its ordinary sphere charges.
    # Round the scalar evaluation allowance upward separately.
    if dirs or tensors or pairs or masks:
        require(late and 0<=line_slot<4)
        due={}
        def add(r,v):due[r]=due.get(r,0)+v
        for a,b,c,t,who,p in dirs:
            require(0<a<b<c<=8150 and 0<t<8 and 0<=who<4 and p>0)
            for rr,d in ((a,t),(b,8),(c,8-t)):add(rr,p*d)
        for rec in tensors:
            if len(rec)==3:
                who,p,items=rec
                require(0<=who<4 and p>0 and len(items)==4)
                require(all(0<r<=8150 and d!=0 for r,d in items))
                require(all(r<h for (r,d),(h,t) in zip(items,items[1:])))
                require(sum(d for r,d in items)==0 and sum(abs(d) for r,d in items)<=16)
                for r,d in items:add(r,p*max(d,-2*d))
                continue
            a,b,c,t,who,p,sgn=rec
            require(0<a<b<c<=8150 and 0<t<8 and 0<=who<4 and p>0 and sgn in (-1,1))
            for rr,d in ((a,t),(b,-8),(c,8-t)):add(rr,p*max(d*sgn,-2*d*sgn))
        for a,b,c,t,who,p,sgn,K in pairs:
            require(0<a<b<c<=8150 and 0<t<8 and 0<=who<4 and p>0 and sgn in (-1,1) and 0<K<=32)
            for rr,z in ((a,t),(b,-8),(c,8-t)):add(rr,mixed_charge(sgn*z,K,p))
        for a,b,r,keep,j,k,p in masks:
            require(0<a<b<=8150 and r in (a,b) and 0<=keep<4 and 0<=j<4)
            require(k in (-1,0,1,2) and p>0)
            add(r,p*(1,2,3,3)[k+1])
        for rr,count in due.items():
            require(sum(p for r,p in atoms if r==rr)>=count)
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
    if masks:
        dirs=list(dirs)
        tensors=list(tensors)
        prices=dict(atoms)
        require(len(prices)==len(atoms))
        for a,b,r,keep,j,k,p in masks:
            sig=1 if keep==line_slot else -1
            u=a+b-r if sig==1 else r
            amt=(2 if k==2 else 1)*p
            prices[u]=prices.get(u,0)+sig*amt
            mixed.append((a,b,-sig*amt,a*b*(C//10000)))
            if k==0:dirs.append((a,b,0,u,j,p))
            if k in (1,2):tensors.append((a,b,0,u,j,p,sig*(3-2*k)))
        require(min(prices.values())>=0)
        terms=[(abs(r)*(C//10000),p,r<0) for r,p in prices.items() if p]
        pad=200+divup(200*(sum(p for r,p,m in terms)+sum(abs(p) for r,s,p,t in mixed)),W)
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
        count+=1
        cue=next(SPLITS,None)
        if cue:
            require(max(x1-x0,y1-y0)>=4)
            if x1-x0>=y1-y0:
                stack.extend([(x0,x,y0,y1),(x,x1,y0,y1)])
            else:
                stack.extend([(x0,x1,y0,y),(x0,x1,y,y1)])
            continue
        val=ev(x,y,T,True)+pad
        z=max(mn,isqrt(near_min//8))
        for r,p,solid in terms:
            val-=p*ev(x,y,r,solid)//W
            if solid and delta:
                if late or delta==23000:
                    require((late and delta==23000 and r<=815*C//1000) or (not late and delta==23000 and r<=C))
                    paid=bonus_value(z,r,delta)
                    if third is not None:
                        require(late and 0<=third<=218 and delta==23000)
                        paid=max(two_counts(z,r,delta,third*C//1000),clipped_pair(-x1,y1,r))
                    val-=p*2*(PI-1)*paid//(4*W*10**6*C**3)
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
        dx=dy=(0,0)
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
            if horiz:
                dx=(a*(i-mid)//C+1,b*(j-mid)//C+1)
            else:
                dy=(a*(i-mid)//C+1,b*(j-mid)//C+1)
        ex=momentcorners(x0,x1,y0,y1,x,y,dirs,line_slot) if dirs else (0,0,0,0)
        tx=tensor_corners(x0,x1,y0,y1,x,y,tensors,line_slot) if tensors else (0,0,0,0)
        fx=mix_corners(x0,x1,y0,y1,x,y,pairs,line_slot) if pairs else (0,0,0,0)
        val+=max(dx[i//2]+dy[i%2]+ex[i]+tx[i]+fx[i] for i in range(4))
        if val*W<=2*(PI*bnd-abs(bnd)):
            continue
        require(cue is None)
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
LATE = (3,0,(0,166,([(10000,52500),(5000,2940720),(4750,2402596),(-1775,6976145)],[],[226379,226379,226872,226379],[],[],[],[]),(0,249,(1,108,(0,220,([(10000,52500),(5250,1359931),(5000,4082923),(-2000,8595170)],[],[200753,200753,200753,199972],[],[],[],[]),(1,74,([(10000,52500),(5250,4222793),(5000,1110323),(-5250,629605),(-2250,6585393),(1975,1115),(1450,4872),(2100,29232),(3750,19488),(8150,19488)],[],[188284,188284,188284,187773],[(3,4872,((1450,1),(2100,-3),(3750,4),(8150,-2)))],[],[],[]),([(10000,52500),(5250,4503797),(-5250,2135151),(-2250,1228669),(1600,8877),(2300,53738),(4500,78684),(8150,53262),(1850,119),(4750,357),(7100,476),(2250,12815),(5350,89704),(2400,40422),(5100,133702),(6200,282950)],[(1375,11922),(1500,13627)],[186905,188963,186203,183805],[(3,8877,((1600,1),(2300,-3),(4500,5),(8150,-3))),(3,119,((1850,1),(2300,-2),(4750,3),(7100,-2)))],[],[(2250,4500,5350,1,3,136816,-1,12),(2400,5100,6200,1,3,457073,-1,24)],[]))),([(10000,52500),(5250,4013337),(5000,1299186),(-5250,523410),(-2250,3437267),(1850,814),(2300,3256),(4500,2035),(8150,2442),(1750,3718),(2400,38656),(4250,18590),(7100,38656),(1950,4087),(4750,12261)],[(1625,22672),(1750,49229)],[192357,199302,190446,187835],[(3,407,((1850,2),(2300,-4),(4500,5),(8150,-3))),(3,3718,((1750,1),(2400,-3),(4250,5),(7100,-3))),(3,4087,((1950,1),(2400,-2),(4750,3),(7100,-2)))],[],[],[])),(1,108,(0,290,(1,54,(0,269,([(10000,52500),(5250,3393462),(-2500,4770671),(5375,1761817),(-5625,1458299),(2025,206),(2050,11617),(1200,4615),(2000,36920),(4000,32305),(8150,36920)],[],[180539,180539,180539,180058],[(3,4615,((1200,1),(2000,-4),(4000,7),(8150,-4)))],[],[],[]),(1,27,([(10000,52500),(5500,2439918),(-2500,528882),(5375,2652666),(-6075,2089200),(-2525,7664490)],[],[164741,164741,164741,162564],[],[],[],[]),(4,190,(5,190,([(10000,52500),(5750,5711799),(1875,147389),(-2200,7467103)],[],[117203,117203,117203,107352],[],[],[],[]),([(10000,52500),(5500,4442939),(-6075,4246114),(1850,17551),(2400,105306),(4500,87755),(8150,105306)],[],[161408,158107,161211,161352],[(3,17551,((1850,1),(2400,-3),(4500,5),(8150,-3)))],[],[],[])),([(10000,52500),(5500,4431506),(-6075,4285775),(1850,17629),(2400,105774),(4500,88145),(8150,105774)],[(750,1469)],[161496,161555,158209,161737],[(3,17629,((1850,1),(2400,-3),(4500,5),(8150,-3)))],[],[],[])))),(2,54,(0,269,(1,81,([(10000,52500),(5250,433062),(5375,3965563),(-5625,3607156),(1450,6964),(2100,41784),(4250,34820),(8150,214386),(1950,1642),(2300,62460),(4500,4105),(4900,223568)],[(1000,6524),(1125,9825)],[176990,177976,177057,174848],[(3,6964,((1450,1),(2100,-3),(4250,5),(8150,-3))),(3,821,((1950,2),(2300,-4),(4500,5),(8150,-3)))],[(2300,4900,8150,2,3,27946)],[],[]),(4,190,([(10000,52500),(5250,2208608),(5375,2690338),(-5625,1995077),(1450,4566),(2100,27396),(4250,22830),(8150,120828),(1850,15572),(2400,93432),(4500,77860)],[(1125,42872),(1250,2812)],[179537,182502,178842,177119],[(3,4566,((1450,1),(2100,-3),(4250,5),(8150,-3))),(3,15572,((1850,1),(2400,-3),(4500,5),(8150,-3)))],[],[],[]),([(10000,52500),(5250,919993),(5375,3457218),(-5625,2923034),(1950,3648),(2200,10944),(4750,5472),(8150,50520),(1600,2331),(2400,97634),(4250,16317),(2050,8192),(4500,20480),(4900,184872),(5900,323526)],[(1250,32034),(1375,10941)],[178705,181746,177846,175798],[(3,1824,((1950,2),(2200,-3),(4750,3),(8150,-2))),(3,2331,((1600,1),(2400,-4),(4250,7),(8150,-4))),(3,4096,((2050,2),(2400,-4),(4500,5),(8150,-3))),(2400,4900,5900,1,3,23109,-1)],[],[],[]))),(1,81,(4,190,(5,190,([(10000,52500),(-2250,6733739),(1875,14174),(1900,122894),(5650,5664652)],[(1000,6049)],[128534,128873,128643,121324],[],[],[],[]),([(10000,52500),(5500,4489565),(2250,2689),(-6075,4112450),(1850,16631),(2400,99786),(4500,83155),(8150,99786)],[(2250,6846)],[160826,158316,160515,160188],[(3,16631,((1850,1),(2400,-3),(4500,5),(8150,-3)))],[],[],[])),(2,27,([(10000,52500),(5500,4227808),(5375,220400),(-6050,1357301),(-6075,2372838),(2150,473),(2500,141862),(4250,124011),(8150,141862),(1950,17378)],[(750,10269)],[162036,162441,159590,161676],[(3,473,((2150,1),(2500,-3),(4250,5),(8150,-3))),(3,17378,((1950,1),(2500,-4),(4250,7),(8150,-4)))],[],[],[]),(0,279,([(10000,52500),(5375,4808634),(-5850,2497177),(1950,18770),(2300,75080),(4500,90840),(8150,109008),(2150,8783),(2500,52698)],[(750,5679),(1000,7858),(1125,8002)],[170315,171304,166869,171534],[(3,9385,((1950,2),(2300,-4),(4500,5),(8150,-3))),(3,8783,((2150,1),(2500,-3),(4500,5),(8150,-3)))],[],[],[]),([(10000,52500),(5500,1638578),(5525,2854823),(-6075,3818241),(2150,3247),(2500,127476),(4500,106230),(8150,127476),(1950,17999)],[(750,5255),(3000,3694)],[157102,157453,153951,156718],[(3,3247,((2150,1),(2500,-3),(4500,5),(8150,-3))),(3,17999,((1950,1),(2500,-3),(4500,5),(8150,-3)))],[],[],[])))),(4,190,(5,190,([(10000,52500),(1925,123888),(5525,5443141),(1450,10496),(2100,62976),(4000,52480),(8150,62976)],[(1125,64038),(1250,14442)],[152404,157530,152599,143300],[(3,10496,((1450,1),(2100,-3),(4000,5),(8150,-3)))],[],[],[]),([(10000,52500),(5500,4526620),(-6075,4002544),(1850,15978),(2400,95868),(4500,79890),(8150,95868)],[(2000,5270),(2250,15700)],[161042,160614,160610,159218],[(3,15978,((1850,1),(2400,-3),(4500,5),(8150,-3)))],[],[],[])),(5,190,(2,27,(2,13,(0,279,(1,94,([(10000,52500),(5375,4697706),(-5850,2794366),(1950,20009),(2500,132150),(4500,100045),(8150,132150),(2150,2016),(4250,10080)],[(750,3293),(1000,30296)],[172242,173971,169447,172539],[(3,20009,((1950,1),(2500,-3),(4500,5),(8150,-3))),(3,2016,((2150,1),(2500,-3),(4250,5),(8150,-3)))],[],[],[]),(4,211,([(10000,52500),(5250,2764511),(5375,2314157),(1200,689),(2100,1378),(5500,689),(7100,1378),(1450,7199),(2300,57592),(4000,50393),(8150,180156),(2050,30641),(2400,122564),(4750,91923)],[(1000,7468),(1125,81415)],[178226,183639,177446,173245],[(1,689,((1200,1),(2100,-1),(5500,1),(7100,-1))),(3,7199,((1450,1),(2300,-4),(4000,7),(8150,-4))),(3,30641,((2050,1),(2400,-2),(4750,3),(8150,-2)))],[],[],[]),([(10000,52500),(5375,4474373),(-5850,3336319),(2050,8254),(2500,108916),(4750,155345),(8150,38434),(2150,3418),(1300,168),(2200,4352),(2250,272),(1450,1736),(7400,186684)],[(1125,13912),(1250,34238)],[172994,176107,172367,169705],[(3,4127,((2050,2),(2500,-4),(4750,5),(8150,-3))),(3,3418,((2150,1),(2500,-2),(4750,3),(8150,-2))),(1300,2200,2250,7,1,24,1),(1450,2200,2250,7,1,248,1),(2500,4750,7400,2,3,15557,-1)],[],[],[]))),(1,94,([(10000,52500),(5500,2702983),(5375,1488840),(-6075,3549397),(1850,10334),(2500,62004),(4500,92312),(8150,108452),(2050,5806),(2650,46448),(2400,3952),(4900,15808),(7800,142992),(2600,43712),(5100,174848)],[(750,5572),(1000,25461)],[164284,165895,162831,162482],[(3,10334,((1850,1),(2500,-3),(4500,5),(8150,-3))),(3,5806,((2050,1),(2650,-4),(4500,7),(8150,-4)))],[(2400,4900,7800,2,3,1976),(2600,5100,7800,2,3,21856)],[],[]),(4,211,([(10000,52500),(5600,5184727),(1950,58078),(2400,232312),(4500,145195),(8150,174234)],[(1125,4151),(1250,87280)],[144686,151157,143780,135206],[(3,29039,((1950,2),(2400,-4),(4500,5),(8150,-3)))],[],[],[]),([(10000,52500),(5500,2974841),(5375,1262026),(-6025,4071491),(2150,2275),(2500,78872),(4750,177924),(8150,46966),(2050,6311),(2650,37866),(1450,1827),(2300,4176),(2400,261),(7400,209316)],[(1125,11859),(1250,26003)],[164530,166922,164822,160125],[(3,2275,((2150,1),(2500,-2),(4750,3),(8150,-2))),(3,6311,((2050,1),(2650,-3),(4750,5),(8150,-3))),(1450,2300,2400,7,1,261,1),(2500,4750,7400,2,3,17443,-1)],[],[],[])))),(0,279,(1,94,([(10000,52500),(5375,4730633),(-5850,2757121),(2150,1213),(2400,4852),(4500,103309),(8150,124456),(1950,19934),(2500,119604)],[(1000,36590)],[171813,173872,168979,171607],[(3,1213,((2150,1),(2400,-2),(4500,3),(8150,-2))),(3,19934,((1950,1),(2500,-3),(4500,5),(8150,-3)))],[],[],[]),([(10000,52500),(5500,1238760),(5375,2843043),(-5850,3525346),(1950,8512),(2400,94738),(4750,32764),(8150,25536),(2150,3828),(2500,15312),(7100,15312),(4900,242760),(5900,424830)],[(1125,14428),(1250,25024)],[172763,175444,172368,169558],[(3,4256,((1950,2),(2400,-4),(4750,5),(8150,-3))),(3,3828,((2150,1),(2500,-2),(4750,3),(7100,-2))),(2400,4900,5900,1,3,30345,-1)],[],[],[])),(1,94,([(10000,52500),(5525,1194839),(5550,3190878),(-6075,4108006),(1950,15407),(2500,92442),(4500,77035),(8150,92442),(2400,19442),(4900,77768),(7800,58326)],[(1000,26425)],[155427,156916,153517,153183],[(3,15407,((1950,1),(2500,-3),(4500,5),(8150,-3)))],[(2400,4900,7800,2,3,9721)],[],[]),(4,211,([(10000,52500),(5550,5188937),(1950,55364),(2400,221456),(4500,138410),(8150,166092)],[(1125,56590),(1250,36309)],[149500,155580,148067,141203],[(3,27682,((1950,2),(2400,-4),(4500,5),(8150,-3)))],[],[],[]),([(10000,52500),(5500,2429751),(-6000,1908182),(5375,1453183),(-5975,1842107),(2150,16565),(2650,66260),(5000,49695),(7100,66260),(2600,66638),(5100,533104),(7800,199914)],[(1125,2091),(1250,34903)],[165884,168477,164842,162527],[(3,16565,((2150,1),(2650,-2),(5000,3),(7100,-2))),(2600,5100,7800,2,3,33319,1)],[],[],[]))))),(0,279,([(10000,52500),(5375,4796291),(-5850,2378657),(2150,3193),(2500,111622),(4750,24014),(7100,30094),(1950,19362),(4500,82375),(8150,98850),(2650,17322)],[(750,5775),(1000,12391),(1125,32169)],[171109,174101,168348,170028],[(3,3193,((2150,1),(2500,-2),(4750,3),(7100,-2))),(3,16475,((1950,1),(2500,-3),(4500,5),(8150,-3))),(3,2887,((1950,1),(2650,-3),(4750,5),(7100,-3)))],[],[],[]),(1,94,([(10000,52500),(5500,4587069),(-6075,3269085),(1950,7313),(2500,43878),(4500,36565),(8150,137142),(2050,15544),(2650,93264),(4750,77720)],[(750,9425),(1000,26104),(1125,941)],[157077,159020,154219,155302],[(3,7313,((1950,1),(2500,-3),(4500,5),(8150,-3))),(3,15544,((2050,1),(2650,-3),(4750,5),(8150,-3)))],[],[],[]),(4,211,([(10000,52500),(5575,5214054),(1950,55628),(2400,222512),(4750,139070),(8150,166884)],[(1000,8163),(1125,73582),(1250,6270)],[144050,149556,142982,135306],[(3,27814,((1950,2),(2400,-4),(4750,5),(8150,-3)))],[],[],[]),([(10000,52500),(5500,4654936),(-6075,2953645),(2150,26465),(2650,79286),(4750,40315),(8150,112428),(5000,76556),(7100,30908),(2800,64050)],[(750,11327),(1000,762),(1125,37829)],[153915,156867,149502,152681],[(3,8063,((2150,1),(2650,-3),(4750,5),(8150,-3))),(3,7727,((2150,1),(2650,-2),(5000,3),(7100,-2))),(3,10675,((2150,1),(2800,-3),(5000,5),(8150,-3)))],[],[],[]))))),([(10000,52500),(5250,3607410),(2250,73975),(5375,1854482),(1875,110575),(-6050,114720)],[],[169674,160505,164343,178702],[],[],[],[]))))),(0,269,(1,81,([(10000,52500),(5250,522979),(5375,4227095),(-5625,2970474),(1600,14505),(2300,116040),(4250,101535),(8150,116040)],[],[178425,177413,177413,176416],[(3,14505,((1600,1),(2300,-4),(4250,7),(8150,-4)))],[],[],[]),(4,190,(5,190,([(10000,52500),(5250,3357564),(5375,2027939),(1925,93728),(1450,8289),(2100,49734),(4250,41445),(8150,49734)],[(2000,34738)],[178604,179766,175918,174122],[(3,8289,((1450,1),(2100,-3),(4250,5),(8150,-3)))],[],[],[]),([(10000,52500),(5250,4893682),(5375,386156),(-5625,1301378),(1900,55134),(2025,34902),(2050,9261)],[(2000,5202)],[183047,177076,179298,183219],[],[],[],[])),([(10000,52500),(5250,4215855),(5375,877633),(-5625,1328135),(1950,27942),(2400,111768),(4750,69855),(8150,83826)],[(1750,10163),(2000,21272)],[179086,180218,173995,179259],[(3,13971,((1950,2),(2400,-4),(4750,5),(8150,-3)))],[],[],[]))),(1,81,(4,190,(5,190,([(10000,52500),(-2250,6029915),(1875,90495),(1900,54327),(5650,5664652)],[],[129035,128518,128518,121512],[],[],[],[]),([(10000,52500),(5500,2255033),(5375,2285948),(-6050,2818378),(2150,982),(2500,3928),(5000,2946),(8150,178080),(1950,21769),(2650,174152),(4500,152383)],[],[164420,159905,163256,163799],[(3,982,((2150,1),(2500,-2),(5000,3),(8150,-2))),(3,21769,((1950,1),(2650,-4),(4500,7),(8150,-4)))],[],[],[])),([(10000,52500),(5500,3977875),(5375,551144),(-6075,3631456),(2150,1673),(2500,125084),(5000,5019),(8150,125084),(1950,19732),(4500,98660)],[(3000,348)],[160392,159528,156435,159661],[(3,1673,((2150,1),(2500,-2),(5000,3),(8150,-2))),(3,19732,((1950,1),(2500,-3),(4500,5),(8150,-3)))],[],[],[])),(4,190,(5,190,([(10000,52500),(5500,2367521),(1925,146594),(5525,3151672),(1450,5881),(2100,35286),(4250,29405),(8150,35286)],[(1750,5685),(2000,33113)],[150714,152151,147868,142504],[(3,5881,((1450,1),(2100,-3),(4250,5),(8150,-3)))],[],[],[]),([(10000,52500),(5500,2656779),(2250,8417),(5375,1969807),(-6075,2871307),(1750,17714),(2650,141712),(4750,123998),(8150,141712)],[],[164670,160851,161509,160706],[(3,17714,((1750,1),(2650,-4),(4750,7),(8150,-4)))],[],[],[])),(5,190,(2,81,([(10000,52500),(5375,3483870),(-6075,2992423),(1950,8964),(2650,111288),(5000,44820),(8150,111288),(2050,9584),(4750,47920),(2750,49439),(5350,791024),(6200,346073)],[(1000,16530),(1250,9136)],[169081,169766,166518,165488],[(3,8964,((1950,1),(2650,-3),(5000,5),(8150,-3))),(3,9584,((2050,1),(2650,-3),(4750,5),(8150,-3))),(2750,5350,6200,1,3,49439,1)],[],[],[]),([(10000,52500),(5500,4757487),(2250,7643),(-6075,3371109),(1950,20520),(2400,82080),(4750,51300),(8150,61560)],[],[158780,155045,153065,154701],[(3,10260,((1950,2),(2400,-4),(4750,5),(8150,-3)))],[],[],[])),([(10000,52500),(5500,1368880),(2250,10574),(5375,4182216),(2125,188633)],[],[155690,147426,147426,159555],[],[],[],[]))))))),(1,54,(0,311,([(10000,52500),(5625,248833),(-6375,4313373),(5650,4062989),(-2725,1060822),(1200,3187),(2000,25496),(4000,22309),(8150,110560),(2150,10633),(2500,85064),(4250,74431)],[],[147172,147172,147172,143026],[(3,3187,((1200,1),(2000,-4),(4000,7),(8150,-4))),(3,10633,((2150,1),(2500,-4),(4250,7),(8150,-4)))],[],[],[]),([(10000,52500),(6000,4224701),(2500,4027),(2250,5780),(-6750,46034),(-2875,2979660),(-6625,5562422),(1450,2630),(2100,15780),(4250,13150),(8150,15780)],[],[107655,107655,107655,99344],[(3,2630,((1450,1),(2100,-3),(4250,5),(8150,-3)))],[],[],[])),(2,54,(0,311,(1,81,(4,190,([(10000,52500),(-6250,105774),(5625,4251524),(-6375,4304355),(-2725,186453),(1750,14481),(2500,115848),(4500,101367),(8150,125016),(1200,1146),(2000,9168),(4000,8022)],[(2000,9719)],[149223,149921,149149,145209],[(3,14481,((1750,1),(2500,-4),(4500,7),(8150,-4))),(3,1146,((1200,1),(2000,-4),(4000,7),(8150,-4)))],[],[],[]),([(10000,52500),(-6500,1392431),(5625,3477834),(-6375,2998245),(5600,719747),(2150,1883),(2500,11298),(4250,9415),(8150,143674),(1950,16547),(2650,132376),(4500,115829)],[(750,1014),(1000,10131)],[146060,146663,143407,144137],[(3,1883,((2150,1),(2500,-3),(4250,5),(8150,-3))),(3,16547,((1950,1),(2650,-4),(4500,7),(8150,-4)))],[],[],[])),(4,190,(5,190,([(10000,52500),(6125,5836636),(1900,261552),(1925,14785)],[(1250,39535),(1375,68793)],[82846,91065,83870,60707],[],[],[],[]),([(10000,52500),(2500,7253),(2250,5217),(-6500,4616186),(5625,2857316),(5650,1401456),(1850,14257),(2400,85542),(4500,71285),(8150,85542)],[(2250,18645)],[144541,144164,144135,141137],[(3,14257,((1850,1),(2400,-3),(4500,5),(8150,-3)))],[],[],[])),(5,190,(2,27,(2,13,(0,300,(1,94,([(10000,52500),(5575,3332905),(5600,1022729),(-6225,4034652),(2150,3506),(2650,143540),(4500,124721),(8150,143540),(1950,15313)],[(750,13097),(1000,15756)],[151495,152903,149334,149312],[(3,3506,((2150,1),(2650,-3),(4500,5),(8150,-3))),(3,15313,((1950,1),(2650,-4),(4500,7),(8150,-4)))],[],[],[]),(4,211,([(10000,52500),(6000,4964016),(2050,86738),(2400,346952),(4750,260214),(8150,346952)],[(1125,43042),(1250,35154)],[104063,109259,105730,86360],[(3,86738,((2050,1),(2400,-2),(4750,3),(8150,-2)))],[],[],[]),([(10000,52500),(-6125,2560460),(5600,3882299),(-6150,2652280),(2050,5404),(2650,32424),(4750,178308),(8150,32424),(2500,83007),(5350,58904),(6500,51541),(7400,226932)],[(1125,4935),(1250,12752)],[152141,153371,153106,146795],[(3,5404,((2050,1),(2650,-3),(4750,5),(8150,-3))),(2500,4750,7400,2,3,18911,-1)],[(2500,5350,6500,1,3,7363)],[],[]))),([(10000,52500),(5750,3586339),(-6375,5429396),(1950,9671),(2650,72354),(4750,48355),(8150,72354),(2150,2388),(4500,11940),(2500,4059),(5500,32472),(6800,281834),(2675,36203),(5700,289624)],[(1000,31221)],[132916,134848,131919,127166],[(3,9671,((1950,1),(2650,-3),(4750,5),(8150,-3))),(3,2388,((2150,1),(2650,-3),(4500,5),(8150,-3)))],[(2500,5500,6800,1,3,4059),(2675,5700,6800,1,3,36203)],[],[])),(0,300,(1,94,([(10000,52500),(-6250,677134),(5575,4386167),(-6225,3222565),(1950,13690),(2650,143762),(4500,95830),(8150,143762),(2150,5707),(4750,28535)],[(1000,28971)],[151400,153030,149220,148890],[(3,13690,((1950,1),(2650,-4),(4500,7),(8150,-4))),(3,5707,((2150,1),(2650,-3),(4750,5),(8150,-3)))],[],[],[]),(4,211,([(10000,52500),(5750,537746),(5875,4514134),(1950,73492),(2400,293968),(5000,220476),(8150,293968)],[(1125,44123),(1250,64720)],[117869,125243,120499,99035],[(3,73492,((1950,1),(2400,-2),(5000,3),(8150,-2)))],[],[],[]),([(10000,52500),(5525,1518923),(5550,1550257),(-6075,5254725),(2150,7327),(2800,43962),(5000,36635),(8150,373434),(2400,2658),(5100,21264),(6200,18606),(2750,109824),(5350,878592)],[(1125,9773)],[155668,156300,157290,149735],[(3,7327,((2150,1),(2800,-3),(5000,5),(8150,-3))),(2750,5350,8150,2,3,54912,1)],[(2400,5100,6200,1,3,2658)],[],[]))),([(10000,52500),(5750,4180011),(-6250,1037886),(-6375,3980307),(1950,11089),(2650,66534),(4750,55445),(8150,134022),(2150,4338),(2800,26028),(5000,21690),(2500,13820),(5100,55280)],[(1000,83),(1125,33609)],[133195,135334,131379,128053],[(3,11089,((1950,1),(2650,-3),(4750,5),(8150,-3))),(3,4338,((2150,1),(2800,-3),(5000,5),(8150,-3)))],[(2500,5100,8150,2,3,6910)],[],[]))),(0,300,(1,94,([(10000,52500),(5575,3649967),(5600,741140),(-6225,3889645),(1950,13922),(2650,144862),(4500,97454),(8150,144862),(2150,5581),(4750,27905)],[(750,7462),(1000,18784)],[150767,152108,148414,148166],[(3,13922,((1950,1),(2650,-4),(4500,7),(8150,-4))),(3,5581,((2150,1),(2650,-3),(4750,5),(8150,-3)))],[],[],[]),(4,211,([(10000,52500),(5875,5733174),(2100,244512),(2125,27851)],[(750,3084),(1125,38113),(1250,46715)],[103362,108965,99395,93445],[],[],[],[]),([(10000,52500),(5575,4509041),(-6200,1908416),(-6225,1596628),(2150,24391),(2800,146346),(5000,121955),(8150,146346)],[(750,9273),(1125,37795)],[145908,148701,141877,143593],[(3,24391,((2150,1),(2800,-3),(5000,5),(8150,-3)))],[],[],[]))),([(10000,52500),(5750,4298298),(-6250,1398534),(-6375,3313591),(1950,9879),(2650,59274),(4750,49395),(8150,119838),(2150,10094),(2800,60564),(5000,50470)],[(750,3318),(1000,13985),(1125,19296)],[132264,134423,130064,127295],[(3,9879,((1950,1),(2650,-3),(4750,5),(8150,-3))),(3,10094,((2150,1),(2800,-3),(5000,5),(8150,-3)))],[],[],[]))),([(10000,52500),(2500,21288),(2250,40373),(-6500,3546688),(5625,79727),(1875,72551),(5650,4663459)],[],[134011,128430,130945,135562],[],[],[],[])))),([(10000,52500),(6000,1274637),(6125,2567605),(-6625,6575154),(2150,571),(2650,79266),(4750,69215),(8150,79266),(1750,9480)],[(1000,9796),(1125,10442)],[105981,107172,106007,96977],[(3,571,((2150,1),(2650,-3),(4750,5),(8150,-3))),(3,9480,((1750,1),(2650,-4),(4750,7),(8150,-4)))],[],[],[])),(0,311,(1,81,(4,190,(5,190,([(10000,52500),(6250,5884880),(-2250,3419918),(1875,20284),(1900,273718)],[],[63862,62919,62919,44651],[],[],[],[]),([(10000,52500),(-6500,879948),(-6375,3210186),(5600,4269721),(2150,7708),(2650,148984),(4750,128434),(8150,148984),(1850,12842)],[],[146316,143089,145362,143688],[(3,7708,((2150,1),(2650,-3),(4750,5),(8150,-3))),(3,12842,((1850,1),(2650,-4),(4750,7),(8150,-4)))],[],[],[])),([(10000,52500),(-6500,993994),(-6375,3090519),(5600,4270109),(2150,7741),(2650,148854),(4750,128312),(8150,148854),(1850,12801)],[(3000,498)],[146239,145333,143036,143593],[(3,7741,((2150,1),(2650,-3),(4750,5),(8150,-3))),(3,12801,((1850,1),(2650,-4),(4750,7),(8150,-4)))],[],[],[])),(4,190,(5,190,([(10000,52500),(6000,5790196),(1925,192978),(1950,84580)],[(1750,36265)],[93482,94475,90558,76385],[],[],[],[]),([(10000,52500),(-6500,4079463),(5625,913403),(5600,3384511),(2150,6312),(2650,126600),(5500,18936),(8150,126600),(1750,12669),(4750,88683)],[],[145919,142529,143200,140388],[(3,6312,((2150,1),(2650,-2),(5500,3),(8150,-2))),(3,12669,((1750,1),(2650,-4),(4750,7),(8150,-4)))],[],[],[])),(5,190,(2,81,([(10000,52500),(-6250,60844),(-6375,4022355),(5575,3596090),(1950,8647),(2650,51882),(5000,72965),(8150,87558),(2150,5946),(2800,35676),(2675,70096),(5100,280384),(5900,490672)],[(750,9571),(1125,2860),(1250,2371)],[152829,153057,151171,148084],[(3,8647,((1950,1),(2650,-3),(5000,5),(8150,-3))),(3,5946,((2150,1),(2800,-3),(5000,5),(8150,-3))),(2675,5100,5900,1,3,35048,-1)],[],[],[]),([(10000,52500),(-6500,4093074),(5650,4441651),(1950,12212),(2400,48848),(4750,30530),(8150,75054),(2150,12806),(2650,51224),(5000,32015)],[],[140480,137119,135172,134852],[(3,6106,((1950,2),(2400,-4),(4750,5),(8150,-3))),(3,6403,((2150,2),(2650,-4),(5000,5),(8150,-3)))],[],[],[])),([(10000,52500),(2250,225346),(-6500,1283201),(5625,5295796)],[],[130833,123460,123460,133360],[],[],[],[])))),([(10000,52500),(6000,1038899),(6125,2791841),(-6625,6636507),(1750,9793),(2650,78344),(4750,68551),(8150,78344)],[],[106275,105261,105261,96467],[(3,9793,((1750,1),(2650,-4),(4750,7),(8150,-4)))],[],[],[]))))),(0,290,(1,162,(2,68,(0,269,([(10000,52500),(5250,2536893),(5375,2424134),(-5625,2485366),(1850,9281),(2300,64052),(4750,27843),(8150,64052),(1450,3659),(2100,586),(5500,293),(7100,586),(4000,23562),(1650,350),(2150,800),(2200,50)],[(1250,19514),(1375,60063)],[183022,188924,181392,179182],[(3,9281,((1850,1),(2300,-2),(4750,3),(8150,-2))),(1,293,((1450,1),(2100,-1),(5500,1),(7100,-1))),(3,3366,((1450,1),(2300,-4),(4000,7),(8150,-4))),(1650,2150,2200,7,1,50,1)],[],[],[]),(1,135,(4,190,(5,190,([(10000,52500),(5500,5470609),(1925,128388),(1450,5846),(2200,46768),(3750,40922),(8150,46768)],[(1250,79603),(1375,16151)],[155554,162486,154555,146630],[(3,5846,((1450,1),(2200,-4),(3750,7),(8150,-4)))],[],[],[]),([(10000,52500),(5500,4760185),(2100,37681),(-6075,3242709),(1750,11014),(2400,66084),(4500,55070),(8150,66084)],[(1750,39668)],[158667,160237,157368,155978],[(3,11014,((1750,1),(2400,-3),(4500,5),(8150,-3)))],[],[],[])),(2,34,(0,279,(1,121,(4,211,(5,155,(2,17,([(10000,52500),(5250,2396098),(5375,2700776),(1950,24158),(2400,96632),(5000,72474),(8150,173016),(1450,9548),(2300,76384),(4000,66836)],[(1125,74439),(1250,29153)],[179652,186499,180262,172060],[(3,24158,((1950,1),(2400,-2),(5000,3),(8150,-2))),(3,9548,((1450,1),(2300,-4),(4000,7),(8150,-4)))],[],[],[]),([(10000,52500),(5250,887721),(5375,4343537),(1950,41644),(2400,166576),(4750,104110),(8150,124932)],[(750,3582),(1125,19809),(1250,63650),(1375,2058)],[169356,175369,166552,164899],[(3,20822,((1950,2),(2400,-4),(4750,5),(8150,-3)))],[],[],[])),([(10000,52500),(5375,5051895),(-5850,1471896),(1450,6920),(2100,13840),(5500,6920),(7100,13840),(1950,26948),(2400,107792),(4500,67370),(8150,80844)],[(1500,71436)],[168863,171324,166655,167303],[(1,6920,((1450,1),(2100,-1),(5500,1),(7100,-1))),(3,13474,((1950,2),(2400,-4),(4500,5),(8150,-3)))],[],[],[])),([(10000,52500),(5375,4405472),(-5850,2919575),(2050,11550),(2500,46200),(4750,28875),(8150,34650),(1550,2758),(2250,6304),(2300,394),(2400,42716),(4900,170864),(5900,299012)],[(1250,7932),(1375,64976)],[176208,181430,174951,171933],[(3,5775,((2050,2),(2500,-4),(4750,5),(8150,-3))),(1550,2250,2300,7,1,394,1),(2400,4900,5900,1,3,21358,-1)],[],[],[])),([(10000,52500),(5375,4846811),(-5850,2694661),(1950,6452),(2400,25808),(4500,16130),(8150,78276),(1600,7365),(2500,58920),(4250,51555)],[(1250,9002),(1375,75003)],[176702,183024,174799,172010],[(3,3226,((1950,2),(2400,-4),(4500,5),(8150,-3))),(3,7365,((1600,1),(2500,-4),(4250,7),(8150,-4)))],[],[],[])),(1,121,(4,211,(5,155,([(10000,52500),(5600,5144639),(1450,2328),(2200,4656),(5500,2328),(7100,4656),(1950,54610),(2400,218440),(5000,163830),(8150,218440)],[(1250,112501)],[140909,148299,140960,129065],[(1,2328,((1450,1),(2200,-1),(5500,1),(7100,-1))),(3,54610,((1950,1),(2400,-2),(5000,3),(8150,-2)))],[],[],[]),(2,17,(0,284,([(10000,52500),(5375,5053828),(-5950,633411),(1450,13085),(2100,26170),(5500,13085),(7100,26170),(1950,42264),(2400,169056),(4500,105660),(8150,126792)],[(1500,3735)],[161596,154880,160515,166201],[(1,13085,((1450,1),(2100,-1),(5500,1),(7100,-1))),(3,21132,((1950,2),(2400,-4),(4500,5),(8150,-3)))],[],[],[]),([(10000,52500),(5500,4396135),(5375,517895),(-6050,1809406),(1450,11151),(2100,22302),(7100,22302),(1950,37326),(2400,149304),(4500,93315),(8150,111978)],[(1500,3155)],[151198,145361,150303,153832],[(1,11151,((1450,1),(2100,-1),(5500,1),(7100,-1))),(3,18663,((1950,2),(2400,-4),(4500,5),(8150,-3)))],[],[],[])),([(10000,52500),(5375,5045064),(-6075,301939),(1950,55700),(2400,222800),(4500,139250),(8150,167100)],[(1500,10354)],[163833,160617,161610,166684],[(3,27850,((1950,2),(2400,-4),(4500,5),(8150,-3)))],[],[],[]))),(5,155,(2,17,(0,284,([(10000,52500),(5500,4258519),(-5950,3904863),(2050,7792),(2500,77996),(4750,22108),(8150,26880),(2150,876),(1500,2135),(2250,4880),(2300,2721),(1450,1057),(2400,151),(5100,173296),(6200,303268)],[(1125,88),(1250,18218),(1375,50296)],[162318,167140,161752,156285],[(3,3896,((2050,2),(2500,-4),(4750,5),(8150,-3))),(3,876,((2150,1),(2500,-2),(4750,3),(8150,-2))),(1500,2250,2300,7,1,305,1),(1450,2300,2400,7,1,151,1),(2500,5100,6200,1,3,21662,-1)],[],[],[]),(1,114,([(10000,52500),(5500,3490754),(-6000,643390),(-5975,4261378),(2150,3948),(2400,11964),(5000,5922),(8150,7896),(1500,273),(2300,1920),(1450,567),(2500,93718),(5100,374872),(6200,656026)],[(1250,11389),(1375,16998)],[164056,166089,165608,158478],[(3,1974,((2150,2),(2400,-3),(5000,3),(8150,-2))),(1500,2300,2400,7,1,39,1),(1450,2300,2400,7,1,81,1),(2500,5100,6200,1,3,46859,-1)],[],[],[]),([(10000,52500),(5500,140692),(5525,4111069),(-6075,3731250),(2150,10570),(2650,42280),(5000,26425),(8150,31710),(1500,3108),(2400,7263),(2500,42802),(1450,1113),(2300,2544),(5100,169432),(6200,296506)],[(1000,563),(1250,17869),(1375,59907)],[158828,164228,157903,152179],[(3,5285,((2150,2),(2650,-4),(5000,5),(8150,-3))),(1500,2400,2500,7,1,444,1),(1450,2300,2400,7,1,159,1),(2500,5100,6200,1,3,21179,-1)],[],[],[]))),([(10000,52500),(5500,190415),(5525,4130764),(-6075,3673442),(2150,17413),(2650,69652),(5000,52239),(7100,69652),(1550,924),(2300,2112),(2400,132),(2500,31382),(5100,125528),(6200,219674)],[(1125,1692),(1250,15961),(1375,41927)],[156591,160990,154095,152290],[(3,17413,((2150,1),(2650,-2),(5000,3),(7100,-2))),(1550,2300,2400,7,1,132,1),(2500,5100,6200,1,3,15691,-1)],[],[],[])),(2,17,(0,284,([(10000,52500),(5500,1043054),(5375,3646378),(-5950,2673238),(1450,6945),(2200,13890),(7100,13890),(1600,16154),(2500,129232),(4250,113078),(8150,129232)],[(1500,19885)],[168327,165195,168688,168798],[(1,6945,((1450,1),(2200,-1),(5500,1),(7100,-1))),(3,16154,((1600,1),(2500,-4),(4250,7),(8150,-4)))],[],[],[]),([(10000,52500),(5525,4887107),(-6075,2340067),(1450,14094),(2200,4264),(5500,14094),(7100,28188),(2150,27576),(2650,110304),(5000,68940),(8150,82728),(2400,23924)],[(1500,46692)],[146511,145013,143044,147266],[(1,2132,((1450,1),(2200,-1),(5500,1),(7100,-1))),(3,13788,((2150,2),(2650,-4),(5000,5),(8150,-3))),(1,11962,((1450,1),(2400,-1),(5500,1),(7100,-1)))],[],[],[])),([(10000,52500),(5525,4750077),(-6075,3008773),(1600,956),(2200,1912),(5500,956),(7100,1912),(2150,33572),(2650,134288),(5000,83930),(8150,100716)],[(1500,22124)],[146956,146547,141523,149182],[(1,956,((1600,1),(2200,-1),(5500,1),(7100,-1))),(3,16786,((2150,2),(2650,-4),(5000,5),(8150,-3)))],[],[],[])))),(4,211,(5,155,([(10000,52500),(5600,5315459),(1450,6290),(2200,12580),(5500,6290),(7100,12580),(2050,41134),(2500,164536),(4750,102835),(8150,123402)],[(1375,44958),(1500,128421)],[146666,160243,144236,131204],[(1,6290,((1450,1),(2200,-1),(5500,1),(7100,-1))),(3,20567,((2050,2),(2500,-4),(4750,5),(8150,-3)))],[],[],[]),(2,17,([(10000,52500),(5375,5055386),(-6050,322992),(2150,26444),(2650,196628),(5000,66110),(8150,170184),(1950,15142),(4750,75710)],[(1500,95473)],[167669,175504,162769,163310],[(3,13222,((2150,2),(2650,-4),(5000,5),(8150,-3))),(3,15142,((1950,1),(2650,-3),(4750,5),(8150,-3)))],[],[],[]),([(10000,52500),(5525,4802270),(-6075,3038893),(1950,23462),(2400,93848),(4500,58655),(8150,70386)],[(1500,67907)],[157310,162462,155025,151993],[(3,11731,((1950,2),(2400,-4),(4500,5),(8150,-3)))],[],[],[]))),(5,155,([(10000,52500),(5550,4960067),(-6075,2703202),(2150,14038),(2650,56152),(5000,35095),(8150,42114),(1500,8456),(2400,19328),(2500,1208)],[(1375,111589),(1500,21811)],[154819,164018,151910,145946],[(3,7019,((2150,2),(2650,-4),(5000,5),(8150,-3))),(1500,2400,2500,7,1,1208,1)],[],[],[]),([(10000,52500),(5500,3842159),(-6050,3630225),(2050,8439),(2500,33756),(5000,25317),(8150,33756),(1650,3241),(2300,9072),(2400,567),(1850,728),(2675,40240),(5100,112670),(5900,281675),(2750,46803),(5350,131047),(6200,327617)],[(1500,76270)],[162968,169102,161711,156307],[(3,8439,((2050,1),(2500,-2),(5000,3),(8150,-2))),(1650,2300,2400,7,1,463,1),(1850,2300,2400,7,1,104,1)],[],[(2675,5100,5900,1,3,434583,-1,16),(2750,5350,6200,1,3,505465,-1,16)],[]))))),([(10000,52500),(5500,4689232),(-6075,2901651),(1950,13417),(2650,80502),(4750,107840),(8150,80502),(2150,8151),(2800,48906),(7100,48906)],[(750,5414),(1000,6518),(1125,6591),(1250,52181)],[157649,162420,154521,153777],[(3,13417,((1950,1),(2650,-3),(4750,5),(8150,-3))),(3,8151,((2150,1),(2800,-3),(4750,5),(7100,-3)))],[],[],[]))),([(10000,52500),(5550,4743691),(-6075,3635447),(1950,9169),(2400,36676),(4750,40392),(8150,52138),(1600,2219),(2300,4438),(5500,2219),(7100,4438),(2150,5154),(2650,20616)],[(1500,76587),(1625,13028)],[156053,163594,152974,149135],[(3,9169,((1950,1),(2400,-2),(4750,3),(8150,-2))),(1,2219,((1600,1),(2300,-1),(5500,1),(7100,-1))),(3,2577,((2150,2),(2650,-4),(4750,5),(8150,-3)))],[],[],[]))),(0,269,([(10000,52500),(5250,4379511),(5375,768009),(-5625,1371124),(1850,19324),(2300,77296),(4500,48310),(8150,57972)],[(1750,21686),(2000,37586)],[185668,188729,181049,180273],[(3,9662,((1850,2),(2300,-4),(4500,5),(8150,-3)))],[],[],[]),(1,135,(4,190,(2,102,([(10000,52500),(5500,3550572),(5375,1398113),(-6075,2082581),(1950,27476),(2400,109904),(4750,68690),(8150,82428)],[(2500,64779)],[162963,168334,159918,156317],[(3,13738,((1950,2),(2400,-4),(4750,5),(8150,-3)))],[],[],[]),([(10000,52500),(5500,5121154),(2025,10656),(2050,84203),(-6075,2313931)],[],[163436,154016,153693,151717],[],[],[],[])),(4,215,([(10000,52500),(5500,3288261),(5375,2042467),(1950,15756),(2400,63024),(4750,39390),(8150,92660),(2150,34044),(2500,113480),(4500,45392)],[(2000,8151),(2250,43099)],[158919,160246,151478,152458],[(3,7878,((1950,2),(2400,-4),(4750,5),(8150,-3))),(3,11348,((2150,3),(2500,-5),(4500,4),(8150,-2)))],[],[],[]),([(10000,52500),(5525,4892020),(-6075,3007898),(2150,26541),(2500,88470),(4500,35388),(8150,35388)],[(2000,2611),(2250,34375)],[154300,155627,148124,150863],[(3,8847,((2150,3),(2500,-5),(4500,4),(8150,-2)))],[],[],[]))),([(10000,52500),(2250,82314),(5375,5472438),(-6075,365819)],[(1375,38035),(1750,99319),(2000,46064)],[177108,192906,167913,163707],[],[],[],[])))),([(10000,52500),(2500,7776),(2250,46940),(5375,5242878),(-6075,1423229)],[(750,77007),(2000,121150)],[179695,200291,169998,167770],[],[],[],[])),(1,162,(2,68,(0,311,(1,135,(4,190,(5,190,([(10000,52500),(6000,1120140),(6125,4707696),(1925,271763)],[(1375,104737),(1500,8792)],[85451,94462,85627,63710],[],[],[],[]),([(10000,52500),(-6500,4493914),(2125,35733),(5650,463197),(5675,3934531),(1750,8629),(2400,51774),(4500,43145),(8150,51774)],[(1750,32764)],[139081,140425,138003,134526],[(3,8629,((1750,1),(2400,-3),(4500,5),(8150,-3)))],[],[],[])),(2,34,(0,300,(1,121,(4,211,([(10000,52500),(5525,4934192),(-6100,1615269),(1950,14832),(2400,59328),(4500,37080),(8150,129786),(2150,28430),(2650,113720),(5000,71075)],[(1250,73211)],[152394,157691,148381,148110],[(3,7416,((1950,2),(2400,-4),(4500,5),(8150,-3))),(3,14215,((2150,2),(2650,-4),(5000,5),(8150,-3)))],[],[],[]),(5,155,(2,17,(0,295,([(10000,52500),(-6125,3588901),(5575,3979715),(-6100,890037),(2150,5680),(2500,77196),(4750,17040),(8150,22720),(1500,3332),(2400,7706),(1450,630),(2300,1440),(5100,216000),(6200,378000)],[(1250,6695),(1375,59878)],[156064,160654,156469,148638],[(3,5680,((2150,1),(2500,-2),(4750,3),(8150,-2))),(1500,2400,2500,7,1,476,1),(1450,2300,2400,7,1,90,1),(2500,5100,6200,1,3,27000,-1)],[],[],[]),([(10000,52500),(5650,3859987),(-6175,4975723),(1950,4601),(2650,27606),(4750,23005),(8150,27606),(1500,3500),(2400,8000),(2500,500),(2600,54978),(5350,219912),(6500,384846)],[(1250,2939),(1375,59056)],[146294,150621,147019,137707],[(3,4601,((1950,1),(2650,-3),(4750,5),(8150,-3))),(1500,2400,2500,7,1,500,1),(2600,5350,6500,1,3,27489,-1)],[],[],[])),([(10000,52500),(5600,4195142),(-6225,4254134),(2150,15067),(2650,47608),(5000,45580),(8150,54696),(2800,18990),(1550,714),(2400,1632),(2500,30700),(5100,122392),(6200,214186)],[(1250,8831),(1375,44859)],[148859,152885,146893,143633],[(3,5951,((2150,2),(2650,-4),(5000,5),(8150,-3))),(3,3165,((2150,1),(2800,-3),(5000,5),(8150,-3))),(1550,2400,2500,7,1,102,1),(2500,5100,6200,1,3,15299,-1)],[],[],[])),(2,17,([(10000,52500),(-6250,3082260),(5625,640563),(5600,4087866),(2150,25292),(2650,101168),(5000,63230),(8150,75876),(1450,12402),(2400,24804),(5500,12402),(7100,24804)],[(1500,44221)],[139618,138519,136541,138980],[(3,12646,((2150,2),(2650,-4),(5000,5),(8150,-3))),(1,12402,((1450,1),(2400,-1),(5500,1),(7100,-1)))],[],[],[]),([(10000,52500),(-6250,3744904),(5625,3271642),(5600,1309063),(1450,1949),(2300,3898),(5500,1949),(7100,3898),(2150,30824),(2650,123296),(5000,77060),(8150,92472)],[(1500,14170)],[137672,136266,133031,139097],[(1,1949,((1450,1),(2300,-1),(5500,1),(7100,-1))),(3,15412,((2150,2),(2650,-4),(5000,5),(8150,-3)))],[],[],[])))),(4,211,([(10000,52500),(5525,362163),(5550,4492068),(-6175,2266338),(1950,11100),(2400,44400),(4500,27750),(8150,105468),(2150,24056),(2650,96224),(5000,60140)],[(1375,80992)],[152016,158445,148239,146339],[(3,5550,((1950,2),(2400,-4),(4500,5),(8150,-3))),(3,12028,((2150,2),(2650,-4),(5000,5),(8150,-3)))],[],[],[]),([(10000,52500),(5550,3501666),(-6175,1891848),(-6200,2368667),(2050,6572),(2500,26368),(5000,19716),(8150,26288),(1750,560),(2400,1682),(1550,119),(2300,6432),(1650,1547),(1850,1148),(2800,29782),(5350,293500),(6200,733748),(2750,75040)],[(1500,68212)],[156481,161961,155802,149182],[(3,6572,((2050,1),(2500,-2),(5000,3),(8150,-2))),(1750,2400,2500,7,1,80,1),(1550,2300,2400,7,1,17,1),(1650,2300,2400,7,1,221,1),(1850,2300,2400,7,1,164,1)],[],[(2800,5350,6200,1,3,321641,-1,16),(2750,5350,6200,1,3,810425,-1,16)],[]))),([(10000,52500),(5750,3556479),(-6250,1676127),(-6375,3553923),(2150,5265),(2650,52892),(5000,15795),(8150,52892),(1750,3979),(4500,27853),(2800,20750),(5350,83000),(6200,145250),(2750,22148),(5500,354368),(6500,155036)],[(1375,47471),(1500,8213)],[138528,142912,138281,130115],[(3,5265,((2150,1),(2650,-2),(5000,3),(8150,-2))),(3,3979,((1750,1),(2650,-4),(4500,7),(8150,-4))),(2800,5350,6200,1,3,10375,-1),(2750,5500,6500,1,3,22148,1)],[],[],[])),(0,300,(1,121,(4,211,([(10000,52500),(5500,3267836),(-6250,1315545),(5525,1693378),(1950,14728),(2400,58912),(4750,36820),(8150,135978),(2150,30598),(2650,122392),(5000,76495)],[(1000,7053),(1125,2327),(1250,63215)],[151851,156541,147572,147959],[(3,7364,((1950,2),(2400,-4),(4750,5),(8150,-3))),(3,15299,((2150,2),(2650,-4),(5000,5),(8150,-3)))],[],[],[]),([(10000,52500),(-6250,3541483),(5575,3753656),(5600,759352),(2150,22718),(2800,136308),(5000,113590),(8150,136308)],[(1000,6545),(1125,21651),(1250,27714)],[146214,149771,142431,142861],[(3,22718,((2150,1),(2800,-3),(5000,5),(8150,-3)))],[],[],[])),([(10000,52500),(-6250,3563521),(5625,3903222),(5650,776528),(1950,1679),(2400,6716),(5000,59557),(8150,72140),(2150,21808),(2650,87232)],[(1125,11898),(1250,3370),(1375,50102),(1500,16290)],[143799,149965,140242,137355],[(3,1679,((1950,1),(2400,-2),(5000,3),(8150,-2))),(3,10904,((2150,2),(2650,-4),(5000,5),(8150,-3)))],[],[],[])),([(10000,52500),(5750,4344426),(-6250,1291238),(-6375,3276406),(1950,4661),(2650,27966),(4750,23305),(8150,116034),(2150,14678),(2800,88068),(5000,73390)],[(1000,10832),(1250,37174),(1375,4353)],[132472,136038,130253,126166],[(3,4661,((1950,1),(2650,-3),(4750,5),(8150,-3))),(3,14678,((2150,1),(2800,-3),(5000,5),(8150,-3)))],[],[],[])))),([(10000,52500),(-6500,4417244),(5650,939587),(5675,3497568),(1950,5335),(2400,26076),(4750,36565),(8150,46012),(2150,8224),(2650,32896),(1650,1813),(2500,296),(1750,259)],[(750,10276),(1500,40914),(1625,35589)],[142029,149236,139182,133833],[(3,5335,((1950,1),(2400,-2),(4750,3),(8150,-2))),(3,4112,((2150,2),(2650,-4),(4750,5),(8150,-3))),(1650,2400,2500,7,1,259,1),(1750,2400,2500,7,1,37,1)],[],[],[])),([(10000,52500),(-6500,435934),(6125,3873885),(-6625,6298804),(1750,3834),(2650,30672),(4500,26838),(8150,60402),(2150,4955),(2800,29730),(5000,24775)],[(1375,23533),(1500,13987)],[103147,106119,102478,92801],[(3,3834,((1750,1),(2650,-4),(4500,7),(8150,-4))),(3,4955,((2150,1),(2800,-3),(5000,5),(8150,-3)))],[],[],[])),(0,311,(1,135,(4,190,(2,102,([(10000,52500),(-6500,3916805),(5625,116308),(5650,4389843),(1950,21500),(2400,86000),(4750,53750),(8150,64500)],[(2500,43681)],[142803,146088,140328,135151],[(3,10750,((1950,2),(2400,-4),(4750,5),(8150,-3)))],[],[],[]),([(10000,52500),(2500,90463),(2250,18865),(-6500,3825066),(5650,3387190),(5675,1133743),(1750,11761),(4750,58805),(8150,70566)],[(2500,1418)],[143577,137905,137556,133779],[(3,11761,((1750,1),(2500,-3),(4750,5),(8150,-3)))],[],[],[])),(4,215,([(10000,52500),(-6500,1651022),(5575,3838942),(5600,1031204),(1950,7568),(2400,30272),(4750,18920),(8150,137274),(2150,38190),(2650,152760),(5000,95475)],[(2500,12735),(3000,17652)],[145474,145188,138593,137906],[(3,3784,((1950,2),(2400,-4),(4750,5),(8150,-3))),(3,19095,((2150,2),(2650,-4),(5000,5),(8150,-3)))],[],[],[]),([(10000,52500),(-6500,4251503),(5650,1854399),(5675,2559965),(2150,21997),(2650,87988),(5500,65991),(8150,87988)],[(1250,8461),(3000,20688)],[135864,136666,130892,130139],[(3,21997,((2150,1),(2650,-2),(5500,3),(8150,-2)))],[],[],[]))),([(10000,52500),(5750,3939765),(2250,48112),(-6500,4329268),(5725,670505)],[(2000,75910),(2250,28552)],[134594,144949,130063,122796],[],[],[],[])),([(10000,52500),(6000,3994680),(-6750,2551391),(-6625,3509299),(2150,11678),(2650,46712),(5000,29195),(8150,51570),(1600,2067),(2500,16536),(4500,14469)],[(2000,28355)],[110751,112359,108655,100396],[(3,5839,((2150,2),(2650,-4),(5000,5),(8150,-3))),(3,2067,((1600,1),(2500,-4),(4500,7),(8150,-4)))],[],[],[]))),([(10000,52500),(5750,3686308),(2500,9352),(2250,27198),(5875,546496),(-6875,4926730)],[(2000,114368)],[129841,142051,124246,117779],[],[],[],[])))))),(0,166,([(10000,52500),(5000,2871089),(4750,2474665),(-1775,6546048)],[(750,7348)],[226190,226546,226698,226546],[],[],[],[]),(0,249,(1,108,(0,220,([(10000,52500),(5250,1359931),(5000,4082923),(-2000,8595170)],[],[200753,200753,200753,199972],[],[],[],[]),(1,74,([(10000,52500),(5250,4222793),(5000,1110323),(-5250,629605),(-2250,6585393),(1975,1115),(1450,4872),(2100,29232),(3750,19488),(8150,19488)],[],[188284,188284,188284,187773],[(3,4872,((1450,1),(2100,-3),(3750,4),(8150,-2)))],[],[],[]),([(10000,52500),(5250,4896158),(5000,185849),(-5250,2154004),(-2250,889154),(1850,3806),(2100,58638),(4500,5709),(7100,7612),(1450,7870),(4250,39350),(8150,47220)],[(1250,20567),(1375,15824)],[187881,190438,187289,186554],[(3,1903,((1850,2),(2100,-3),(4500,3),(7100,-2))),(3,7870,((1450,1),(2100,-3),(4250,5),(8150,-3)))],[],[],[]))),([(10000,52500),(5250,3995873),(5000,1305236),(-5750,989243),(-2250,4707184),(1875,14586)],[(1500,35023),(1625,15078)],[191156,195553,190287,188534],[],[],[],[])),(1,108,(0,290,(1,54,(0,269,([(10000,52500),(5250,3393462),(-2500,4770671),(5375,1761817),(-5625,1458299),(2025,206),(2050,11617),(1200,4615),(2000,36920),(4000,32305),(8150,36920)],[],[180539,180539,180539,180058],[(3,4615,((1200,1),(2000,-4),(4000,7),(8150,-4)))],[],[],[]),(1,27,([(10000,52500),(5500,2439918),(-2500,528882),(5375,2652666),(-6075,2089200),(-2525,7664490)],[],[164741,164741,164741,162564],[],[],[],[]),(4,190,(5,190,([(10000,52500),(5750,5711799),(1875,147389),(-2200,7467103)],[],[117203,117203,117203,107352],[],[],[],[]),([(10000,52500),(5500,4442939),(-6075,4246114),(1850,17551),(2400,105306),(4500,87755),(8150,105306)],[],[161408,158107,161211,161352],[(3,17551,((1850,1),(2400,-3),(4500,5),(8150,-3)))],[],[],[])),([(10000,52500),(5500,4431506),(-6075,4285775),(1850,17629),(2400,105774),(4500,88145),(8150,105774)],[(750,1469)],[161496,161555,158209,161737],[(3,17629,((1850,1),(2400,-3),(4500,5),(8150,-3)))],[],[],[])))),(2,54,(0,269,(1,81,([(10000,52500),(5250,433062),(5375,3965563),(-5625,3607156),(1450,6964),(2100,41784),(4250,34820),(8150,214386),(1950,1642),(2300,62460),(4500,4105),(4900,223568)],[(1000,6524),(1125,9825)],[176990,177976,177057,174848],[(3,6964,((1450,1),(2100,-3),(4250,5),(8150,-3))),(3,821,((1950,2),(2300,-4),(4500,5),(8150,-3)))],[(2300,4900,8150,2,3,27946)],[],[]),(4,190,([(10000,52500),(5250,2208608),(5375,2690338),(-5625,1995077),(1450,4566),(2100,27396),(4250,22830),(8150,120828),(1850,15572),(2400,93432),(4500,77860)],[(1125,42872),(1250,2812)],[179537,182502,178842,177119],[(3,4566,((1450,1),(2100,-3),(4250,5),(8150,-3))),(3,15572,((1850,1),(2400,-3),(4500,5),(8150,-3)))],[],[],[]),([(10000,52500),(5250,919993),(5375,3457218),(-5625,2923034),(1950,3648),(2200,10944),(4750,5472),(8150,50520),(1600,2331),(2400,97634),(4250,16317),(2050,8192),(4500,20480),(4900,184872),(5900,323526)],[(1250,32034),(1375,10941)],[178705,181746,177846,175798],[(3,1824,((1950,2),(2200,-3),(4750,3),(8150,-2))),(3,2331,((1600,1),(2400,-4),(4250,7),(8150,-4))),(3,4096,((2050,2),(2400,-4),(4500,5),(8150,-3))),(2400,4900,5900,1,3,23109,-1)],[],[],[]))),(1,81,(4,190,(5,190,([(10000,52500),(-2250,6733739),(1875,14174),(1900,122894),(5650,5664652)],[(1000,6049)],[128534,128873,128643,121324],[],[],[],[]),([(10000,52500),(5500,4489565),(2250,2689),(-6075,4112450),(1850,16631),(2400,99786),(4500,83155),(8150,99786)],[(2250,6846)],[160826,158316,160515,160188],[(3,16631,((1850,1),(2400,-3),(4500,5),(8150,-3)))],[],[],[])),(2,27,([(10000,52500),(5500,4227808),(5375,220400),(-6050,1357301),(-6075,2372838),(2150,473),(2500,141862),(4250,124011),(8150,141862),(1950,17378)],[(750,10269)],[162036,162441,159590,161676],[(3,473,((2150,1),(2500,-3),(4250,5),(8150,-3))),(3,17378,((1950,1),(2500,-4),(4250,7),(8150,-4)))],[],[],[]),(0,279,([(10000,52500),(5500,2298011),(5375,2272479),(-5850,3237552),(1950,19124),(2500,152992),(4250,133868),(8150,152992)],[(750,7233)],[167704,168102,164967,168052],[(3,19124,((1950,1),(2500,-4),(4250,7),(8150,-4)))],[],[],[]),([(10000,52500),(5525,4418163),(-6075,3964993),(2150,825),(2500,137894),(4500,4125),(8150,137894),(1950,16618),(4250,116326)],[(750,5297)],[159214,159527,156838,158549],[(3,825,((2150,1),(2500,-3),(4500,5),(8150,-3))),(3,16618,((1950,1),(2500,-4),(4250,7),(8150,-4)))],[],[],[])))),(4,190,(5,190,([(10000,52500),(1925,123888),(5525,5443141),(1450,10496),(2100,62976),(4000,52480),(8150,62976)],[(1125,64038),(1250,14442)],[152404,157530,152599,143300],[(3,10496,((1450,1),(2100,-3),(4000,5),(8150,-3)))],[],[],[]),([(10000,52500),(5500,4526620),(-6075,4002544),(1850,15978),(2400,95868),(4500,79890),(8150,95868)],[(2000,5270),(2250,15700)],[161042,160614,160610,159218],[(3,15978,((1850,1),(2400,-3),(4500,5),(8150,-3)))],[],[],[])),(5,190,(1,98,(2,27,(0,279,(2,13,([(10000,52500),(5375,4641068),(-5850,2917658),(1950,19037),(2500,114222),(4500,95185),(8150,114222),(2300,10546),(4750,42184),(7800,31638)],[(1000,40637)],[172495,174542,170067,172206],[(3,19037,((1950,1),(2500,-3),(4500,5),(8150,-3)))],[(2300,4750,7800,2,3,5273)],[],[]),(1,89,([(10000,52500),(5500,1726771),(5375,2889784),(-5850,3115730),(2150,1064),(2400,6384),(4250,123781),(8150,141768),(1950,16923),(2500,135384)],[(1000,25658)],[169951,171320,167909,169324],[(3,1064,((2150,1),(2400,-3),(4250,5),(8150,-3))),(3,16923,((1950,1),(2500,-4),(4250,7),(8150,-4)))],[],[],[]),(4,211,([(10000,52500),(5375,5071073),(2050,52650),(2400,210600),(4750,157950),(8150,210600)],[(1000,8536),(1125,54056)],[162652,166211,158798,160865],[(3,52650,((2050,1),(2400,-2),(4750,3),(8150,-2)))],[],[],[]),([(10000,52500),(5375,4734411),(-5850,2727805),(2150,6825),(2500,126804),(4750,20475),(8150,126804),(2050,16584),(4500,82920)],[(1000,39733),(1125,1207)],[170768,172905,167323,171298],[(3,6825,((2150,1),(2500,-2),(4750,3),(8150,-2))),(3,16584,((2050,1),(2500,-3),(4500,5),(8150,-3)))],[],[],[])))),(2,13,([(10000,52500),(-2750,1365635),(5525,3568657),(-5900,4609940),(1200,385),(2200,770),(5500,385),(7100,770),(2050,1060),(2400,4240),(4500,7565),(8150,285714),(1850,983),(2500,99767),(5350,13256),(6500,11599),(5100,737696)],[(1125,6587)],[161827,162173,164346,155994],[(1,385,((1200,1),(2200,-1),(5500,1),(7100,-1))),(3,530,((2050,2),(2400,-4),(4500,5),(8150,-3))),(3,983,((1850,1),(2500,-3),(4500,5),(8150,-3))),(2500,5100,8150,2,3,46106,1)],[(2500,5350,6500,1,3,1657)],[],[]),(1,89,(4,211,([(10000,52500),(5650,5026600),(1950,67977),(2300,271908),(4750,203931),(8150,271908)],[(1000,45483)],[135587,138039,136300,126378],[(3,67977,((1950,1),(2300,-2),(4750,3),(8150,-2)))],[],[],[]),([(10000,52500),(5500,2900247),(5375,1606182),(-6025,2896337),(2150,23489),(2650,187912),(4500,164423),(8150,187912)],[(750,5492),(1000,18853)],[162471,163622,159098,162746],[(3,23489,((2150,1),(2650,-4),(4500,7),(8150,-4)))],[],[],[])),(4,211,([(10000,52500),(5600,5058625),(1950,62777),(2300,251108),(4750,188331),(8150,251108)],[(1000,7374),(1125,52825)],[141359,144964,142499,131972],[(3,62777,((1950,1),(2300,-2),(4750,3),(8150,-2)))],[],[],[]),([(10000,52500),(5500,3097078),(5375,1405407),(-6050,3023816),(2150,21449),(2650,176960),(4500,154840),(8150,176960),(2050,671)],[(1000,18261),(1125,10999)],[162520,164073,159667,162240],[(3,21449,((2150,1),(2650,-4),(4500,7),(8150,-4))),(3,671,((2050,1),(2650,-4),(4500,7),(8150,-4)))],[],[],[]))))),(2,41,(0,279,(1,89,([(10000,52500),(5500,1785116),(5375,2823441),(-5850,3131681),(2150,812),(2400,3248),(4750,2436),(8150,144240),(1950,17624),(2500,140992),(4250,123368)],[(750,1717),(1000,16050)],[169473,170557,167248,169130],[(3,812,((2150,1),(2400,-2),(4750,3),(8150,-2))),(3,17624,((1950,1),(2500,-4),(4250,7),(8150,-4)))],[],[],[]),(4,211,([(10000,52500),(5375,5082229),(1950,972),(2400,208148),(4750,155625),(8150,207176),(2050,51065)],[(1000,5765),(1125,56023)],[162195,165780,158254,160416],[(3,486,((1950,2),(2400,-4),(4750,5),(8150,-3))),(3,51065,((2050,1),(2400,-2),(4750,3),(8150,-2)))],[],[],[]),([(10000,52500),(5375,4823441),(-5850,2294527),(2150,23218),(2500,128884),(4750,69654),(7100,92872),(2050,6002),(4500,30010),(8150,36012)],[(1000,11027),(1125,35730)],[169025,171614,164380,170415],[(3,23218,((2150,1),(2500,-2),(4750,3),(7100,-2))),(3,6002,((2050,1),(2500,-3),(4500,5),(8150,-3)))],[],[],[]))),(1,89,(4,211,([(10000,52500),(5650,5023852),(1950,68571),(2300,274284),(4750,205713),(8150,274284)],[(750,7112),(1000,32155)],[134764,136802,135171,126050],[(3,68571,((1950,1),(2300,-2),(4750,3),(8150,-2)))],[],[],[]),([(10000,52500),(5500,2898252),(5375,1607258),(-6025,2889094),(2150,23619),(2650,188952),(4500,165333),(8150,188952)],[(750,6450),(1000,15450)],[162357,163444,158938,162703],[(3,23619,((2150,1),(2650,-4),(4500,7),(8150,-4)))],[],[],[])),(4,211,([(10000,52500),(5600,5185206),(1950,60314),(2400,241256),(4750,150785),(8150,180942)],[(1000,8921),(1125,67038)],[139901,144356,138676,132614],[(3,30157,((1950,2),(2400,-4),(4750,5),(8150,-3)))],[],[],[]),([(10000,52500),(5500,3798998),(5375,791826),(-6050,3066842),(2150,25574),(2650,153444),(4750,127870),(8150,153444)],[(1000,14890),(1125,21265)],[157121,159089,153246,157076],[(3,25574,((2150,1),(2650,-3),(4750,5),(8150,-3)))],[],[],[])))),(0,279,(1,89,([(10000,52500),(5375,4695318),(-5850,2764762),(2150,1003),(2500,137362),(4750,3009),(7100,4012),(1950,22225),(4500,111125),(8150,133350)],[(1000,11952)],[170839,172005,167494,171963],[(3,1003,((2150,1),(2500,-2),(4750,3),(7100,-2))),(3,22225,((1950,1),(2500,-3),(4500,5),(8150,-3)))],[],[],[]),(4,211,([(10000,52500),(5250,1675669),(5375,3522028),(1950,44742),(2400,178968),(4750,111855),(8150,134226)],[(1125,68476)],[169323,173690,166131,167873],[(3,22371,((1950,2),(2400,-4),(4750,5),(8150,-3)))],[],[],[]),([(10000,52500),(5375,4873513),(-5850,2062016),(2150,32522),(2500,130088),(4750,97566),(7100,130088)],[(1125,38627)],[167556,170375,162250,169510],[(3,32522,((2150,1),(2500,-2),(4750,3),(7100,-2)))],[],[],[]))),(1,89,(4,211,([(10000,52500),(5650,5016653),(1950,69362),(2300,277448),(4750,208086),(8150,277448)],[(1000,23807)],[134303,136025,134548,126067],[(3,69362,((1950,1),(2300,-2),(4750,3),(8150,-2)))],[],[],[]),([(10000,52500),(5500,2509028),(5525,2098998),(-6075,3582498),(2150,29086),(2500,116344),(5000,87258),(8150,116344)],[],[151246,152096,146228,152845],[(3,29086,((2150,1),(2500,-2),(5000,3),(8150,-2)))],[],[],[])),(4,211,([(10000,52500),(5575,5183540),(1950,58946),(2400,235784),(4750,147365),(8150,176838)],[(1125,75488)],[143018,147609,141734,136073],[(3,29473,((1950,2),(2400,-4),(4750,5),(8150,-3)))],[],[],[]),([(10000,52500),(5500,3968897),(5375,624358),(-6050,3091922),(2150,25232),(2650,151392),(4750,126160),(8150,151392)],[(1125,29779)],[156738,158865,152955,156500],[(3,25232,((2150,1),(2650,-3),(4750,5),(8150,-3)))],[],[],[])))))),(2,27,(0,279,(4,211,([(10000,52500),(5250,3059818),(5375,2027569),(1450,4740),(2300,37920),(4000,33180),(8150,179588),(2050,35417),(2400,141668),(4750,106251)],[(1125,57758),(1250,29811)],[177658,183264,175827,173494],[(3,4740,((1450,1),(2300,-4),(4000,7),(8150,-4))),(3,35417,((2050,1),(2400,-2),(4750,3),(8150,-2)))],[],[],[]),([(10000,52500),(5500,901519),(5375,3094148),(-5850,3715165),(2050,10180),(2500,49224),(4750,31828),(8150,39044),(2150,2126),(1450,840),(2200,1920),(2250,120),(2600,64900),(5100,519200),(7800,194700)],[(1125,17958),(1250,25174)],[172338,175167,172081,168646],[(3,5090,((2050,2),(2500,-4),(4750,5),(8150,-3))),(3,2126,((2150,1),(2500,-2),(4750,3),(8150,-2))),(1450,2200,2250,7,1,120,1),(2600,5100,7800,2,3,32450,1)],[],[],[])),(4,211,([(10000,52500),(5600,5107588),(1950,59555),(2400,238220),(5000,178665),(8150,238220)],[(1125,89770)],[139288,145271,138962,129015],[(3,59555,((1950,1),(2400,-2),(5000,3),(8150,-2)))],[],[],[]),(2,13,([(10000,52500),(5500,2974841),(5375,1262026),(-6025,4071491),(2150,2275),(2500,78872),(4750,177924),(8150,46966),(2050,6311),(2650,37866),(1450,1827),(2300,4176),(2400,261),(7400,209316)],[(1125,11859),(1250,26003)],[164530,166922,164822,160125],[(3,2275,((2150,1),(2500,-2),(4750,3),(8150,-2))),(3,6311,((2050,1),(2650,-3),(4750,5),(8150,-3))),(1450,2300,2400,7,1,261,1),(2500,4750,7400,2,3,17443,-1)],[],[],[]),([(10000,52500),(5500,3007470),(5375,1231132),(-6025,3103392),(-6050,785431),(2050,1772),(2650,73698),(4750,189639),(8150,73698),(2150,10511),(2500,64112),(7100,192336)],[(1125,15902),(1250,14326)],[163743,165769,163200,160553],[(3,1772,((2050,1),(2650,-3),(4750,5),(8150,-3))),(3,10511,((2150,1),(2650,-3),(4750,5),(8150,-3))),(2500,4750,7100,2,3,16028,-1)],[],[],[])))),(2,41,(0,279,(4,211,([(10000,52500),(5375,5107993),(1850,192),(2300,768),(4500,140994),(8150,576),(2050,46838),(2400,187352),(7100,187352)],[(1250,80173),(1375,5559)],[168551,174200,164887,165680],[(3,96,((1850,2),(2300,-4),(4500,5),(8150,-3))),(3,46838,((2050,1),(2400,-2),(4500,3),(7100,-2)))],[],[],[]),([(10000,52500),(5375,4892906),(-5850,2098904),(2150,29601),(2500,118404),(4750,88803),(7100,118404)],[(1125,4857),(1250,61141)],[169146,173260,164425,169531],[(3,29601,((2150,1),(2500,-2),(4750,3),(7100,-2)))],[],[],[])),(4,211,([(10000,52500),(5575,5289803),(1850,14120),(2300,56480),(4500,35300),(8150,142208),(2150,49924),(2400,149772),(5000,74886)],[(1250,92597),(1375,3250)],[140967,147233,137357,134843],[(3,7060,((1850,2),(2300,-4),(4500,5),(8150,-3))),(3,24962,((2150,2),(2400,-3),(5000,3),(8150,-2)))],[],[],[]),([(10000,52500),(5500,3006586),(-6000,3186380),(5375,880634),(-5975,933311),(2150,7318),(2400,21954),(5000,10977),(8150,52526),(2050,6315),(2650,37890),(4750,31575),(2600,62412),(5100,499296),(7800,187236)],[(1250,27211)],[164857,166728,164346,161338],[(3,3659,((2150,2),(2400,-3),(5000,3),(8150,-2))),(3,6315,((2050,1),(2650,-3),(4750,5),(8150,-3))),(2600,5100,7800,2,3,31206,1)],[],[],[]))),(0,279,(4,211,([(10000,52500),(5250,1121026),(5375,4081591),(1950,7562),(2400,30248),(4750,113465),(8150,136158),(2050,37824),(2500,151296)],[(1125,21857),(1250,65721)],[167032,172645,162364,165564],[(3,3781,((1950,2),(2400,-4),(4750,5),(8150,-3))),(3,18912,((2050,2),(2500,-4),(4750,5),(8150,-3)))],[],[],[]),([(10000,52500),(5375,4899627),(-5850,2060525),(2150,29822),(2500,119288),(4750,89466),(7100,119288)],[(1125,5925),(1250,56893),(1375,1818)],[168769,172940,164047,169241],[(3,29822,((2150,1),(2500,-2),(4750,3),(7100,-2)))],[],[],[])),(4,211,([(10000,52500),(5575,1288477),(5600,4009213),(1850,14018),(2300,56072),(4500,35045),(8150,143810),(2150,50878),(2400,152634),(5000,76317)],[(1250,89485),(1375,4942)],[138195,144507,134593,131866],[(3,7009,((1850,2),(2300,-4),(4500,5),(8150,-3))),(3,25439,((2150,2),(2400,-3),(5000,3),(8150,-2)))],[],[],[]),([(10000,52500),(5375,2018010),(-5900,813140),(-5925,3289460),(2150,11692),(2400,35076),(5000,17538),(8150,33386),(2050,1667),(2650,10002),(4750,8335),(2750,111583),(5350,1785328),(6200,781081)],[(1250,19245)],[170405,171753,170221,166708],[(3,5846,((2150,2),(2400,-3),(5000,3),(8150,-2))),(3,1667,((2050,1),(2650,-3),(4750,5),(8150,-3))),(2750,5350,6200,1,3,111583,1)],[],[],[])))))),([(10000,52500),(5250,3607410),(2250,73975),(5375,1854482),(1875,110575),(-6050,114720)],[],[169674,160505,164343,178702],[],[],[],[]))))),(0,269,(1,81,([(10000,52500),(5250,522979),(5375,4227095),(-5625,2970474),(1600,14505),(2300,116040),(4250,101535),(8150,116040)],[],[177413,178425,177413,176416],[(3,14505,((1600,1),(2300,-4),(4250,7),(8150,-4)))],[],[],[]),(4,190,(5,190,([(10000,52500),(5250,4664441),(5375,652064),(1925,71760),(1450,11467),(2100,68802),(4250,57335),(8150,68802)],[(1125,284),(1250,53872)],[183619,188498,183711,179732],[(3,11467,((1450,1),(2100,-3),(4250,5),(8150,-3)))],[],[],[]),([(10000,52500),(5250,3493396),(2250,6928),(5375,1672121),(-5625,1940336),(1875,91662)],[(2000,6883)],[180738,178758,180289,183931],[],[],[],[])),([(10000,52500),(5250,4116614),(5375,969166),(-5625,1383429),(1950,27702),(2400,110808),(4750,69255),(8150,83106)],[(1125,17049),(1250,14215)],[177900,181645,174098,179244],[(3,13851,((1950,2),(2400,-4),(4750,5),(8150,-3)))],[],[],[]))),(1,81,(4,190,(5,190,([(10000,52500),(-2250,6056783),(1875,79514),(1900,64549),(5650,5664652)],[(750,6840)],[128619,129188,128634,121506],[],[],[],[]),([(10000,52500),(5500,2380690),(2250,3306),(5375,2167577),(-6075,3265033),(1750,16698),(2500,133584),(4500,116886),(8150,133584)],[],[166361,165236,166363,165348],[(3,16698,((1750,1),(2500,-4),(4500,7),(8150,-4)))],[],[],[])),([(10000,52500),(5500,2254988),(5375,2286003),(-6050,2818406),(2150,983),(2500,3932),(5000,2949),(8150,178076),(1950,21768),(2650,174144),(4500,152376)],[],[163255,164419,159904,163799],[(3,983,((2150,1),(2500,-2),(5000,3),(8150,-2))),(3,21768,((1950,1),(2650,-4),(4500,7),(8150,-4)))],[],[],[])),(4,190,(5,190,([(10000,52500),(5500,5499385),(1925,139977),(1450,6187),(2000,37122),(4000,30935),(8150,37122)],[(1125,8036),(1250,59299)],[153077,158581,152591,145807],[(3,6187,((1450,1),(2000,-3),(4000,5),(8150,-3)))],[],[],[]),([(10000,52500),(2250,19711),(1875,70869),(5525,4820250),(-6075,3678224)],[(2000,1560)],[155983,154243,155611,156479],[],[],[],[])),(5,190,(2,81,(0,279,([(10000,52500),(5375,3430795),(-5850,3079514),(2150,5627),(2500,80318),(4750,20281),(7100,80318),(1850,9635),(4500,48175),(2050,680),(2650,4080),(8150,4080),(2750,41188),(5350,659008),(6200,288316),(2600,29410),(4900,117640),(5700,205870)],[(1125,8808),(1250,20825)],[174651,176948,173934,172036],[(3,5627,((2150,1),(2500,-2),(4750,3),(7100,-2))),(3,9635,((1850,1),(2500,-3),(4500,5),(7100,-3))),(3,680,((2050,1),(2650,-3),(4750,5),(8150,-3))),(2750,5350,6200,1,3,41188,1),(2600,4900,5700,1,3,14705,-1)],[],[],[]),([(10000,52500),(5500,29430),(-6000,216523),(5375,3018422),(-6025,3122135),(1950,8840),(2650,99258),(4750,82715),(8150,99258),(2050,7703),(2750,66437),(5350,1062992),(6200,465059)],[(1125,13355),(1250,14503)],[169288,171469,168176,166299],[(3,8840,((1950,1),(2650,-3),(4750,5),(8150,-3))),(3,7703,((2050,1),(2650,-3),(4750,5),(8150,-3))),(2750,5350,6200,1,3,66437,1)],[],[],[])),([(10000,52500),(5500,4757487),(2250,7643),(-6075,3371109),(1950,20520),(2400,82080),(4750,51300),(8150,61560)],[],[155045,158780,153065,154701],[(3,10260,((1950,2),(2400,-4),(4750,5),(8150,-3)))],[],[],[])),([(10000,52500),(5250,3093869),(2250,54940),(5375,2275042),(1875,94793),(-6050,611503)],[(1750,1161)],[172000,169069,168576,177925],[],[],[],[]))))))),(1,54,(0,311,([(10000,52500),(5625,248833),(-6375,4313373),(5650,4062989),(-2725,1060822),(1200,3187),(2000,25496),(4000,22309),(8150,110560),(2150,10633),(2500,85064),(4250,74431)],[],[147172,147172,147172,143026],[(3,3187,((1200,1),(2000,-4),(4000,7),(8150,-4))),(3,10633,((2150,1),(2500,-4),(4250,7),(8150,-4)))],[],[],[]),([(10000,52500),(6000,4224701),(2500,4027),(2250,5780),(-6750,46034),(-2875,2979660),(-6625,5562422),(1450,2630),(2100,15780),(4250,13150),(8150,15780)],[],[107655,107655,107655,99344],[(3,2630,((1450,1),(2100,-3),(4250,5),(8150,-3)))],[],[],[])),(2,54,(0,311,(1,81,(4,190,([(10000,52500),(-6250,105774),(5625,4251524),(-6375,4304355),(-2725,186453),(1750,14481),(2500,115848),(4500,101367),(8150,125016),(1200,1146),(2000,9168),(4000,8022)],[(2000,9719)],[149223,149921,149149,145209],[(3,14481,((1750,1),(2500,-4),(4500,7),(8150,-4))),(3,1146,((1200,1),(2000,-4),(4000,7),(8150,-4)))],[],[],[]),([(10000,52500),(-6500,1392431),(5625,3477834),(-6375,2998245),(5600,719747),(2150,1883),(2500,11298),(4250,9415),(8150,143674),(1950,16547),(2650,132376),(4500,115829)],[(750,1014),(1000,10131)],[146060,146663,143407,144137],[(3,1883,((2150,1),(2500,-3),(4250,5),(8150,-3))),(3,16547,((1950,1),(2650,-4),(4500,7),(8150,-4)))],[],[],[])),(4,190,(5,190,([(10000,52500),(6125,5836636),(1900,261552),(1925,14785)],[(1250,39535),(1375,68793)],[82846,91065,83870,60707],[],[],[],[]),([(10000,52500),(2500,7253),(2250,5217),(-6500,4616186),(5625,2857316),(5650,1401456),(1850,14257),(2400,85542),(4500,71285),(8150,85542)],[(2250,18645)],[144541,144164,144135,141137],[(3,14257,((1850,1),(2400,-3),(4500,5),(8150,-3)))],[],[],[])),(5,190,(1,98,(2,27,(0,300,(2,13,([(10000,52500),(5575,4119607),(-6175,3260983),(-6200,928178),(2150,966),(2650,115388),(4500,100723),(8150,115388),(1950,13699),(2600,37030),(5100,148120),(7800,111090)],[(1000,30362)],[153148,154714,151798,150187],[(3,966,((2150,1),(2650,-3),(4500,5),(8150,-3))),(3,13699,((1950,1),(2650,-4),(4500,7),(8150,-4)))],[(2600,5100,7800,2,3,18515)],[],[]),(1,89,([(10000,52500),(5575,4357118),(-6200,2384810),(-6225,1534317),(1950,13715),(2650,153200),(4500,134050),(8150,153200),(2150,5435)],[(750,60),(1000,25076)],[152376,153706,150253,150158],[(3,13715,((1950,1),(2650,-4),(4500,7),(8150,-4))),(3,5435,((2150,1),(2650,-4),(4500,7),(8150,-4)))],[],[],[]),(4,211,([(10000,52500),(5875,5725151),(2125,206026),(-2525,5071326)],[(1000,21730),(1125,16612)],[101865,104118,100790,92546],[],[],[],[]),([(10000,52500),(5575,4342448),(-6200,795544),(-6225,3184838),(2150,19042),(2650,152336),(4500,133294),(8150,152336)],[(1000,15387),(1125,9492)],[151889,153240,149535,150137],[(3,19042,((2150,1),(2650,-4),(4500,7),(8150,-4)))],[],[],[])))),([(10000,52500),(5750,4186312),(-6375,5029584),(1950,9944),(2650,117988),(4500,69608),(8150,117988),(2150,6406),(4750,32030)],[(1000,15298),(1125,10289)],[135066,136493,133443,130609],[(3,9944,((1950,1),(2650,-4),(4500,7),(8150,-4))),(3,6406,((2150,1),(2650,-3),(4750,5),(8150,-3)))],[],[],[])),(2,41,(0,300,(1,89,(4,211,([(10000,52500),(6000,4831618),(-2500,4077219),(5875,939842),(2100,247006)],[(1000,33621)],[88347,90170,86353,78629],[],[],[],[]),([(10000,52500),(5525,354102),(5550,3971152),(-6225,3769353),(2150,21439),(2650,171512),(4500,150073),(8150,171512)],[(750,11555)],[153615,154117,150471,153213],[(3,21439,((2150,1),(2650,-4),(4500,7),(8150,-4)))],[],[],[])),(4,211,([(10000,52500),(5875,5725151),(2100,104485),(2125,124795),(-2525,3513975)],[(1125,40170),(1250,11724)],[102132,105339,100181,93126],[],[],[],[]),([(10000,52500),(-6250,76710),(5575,3661022),(5600,744279),(-6225,3877360),(2150,21408),(2650,137812),(4750,83630),(8150,137812),(4500,32774)],[(1000,11993),(1125,17771)],[148828,150488,145780,147275],[(3,16726,((2150,1),(2650,-3),(4750,5),(8150,-3))),(3,4682,((2150,1),(2650,-4),(4500,7),(8150,-4)))],[],[],[]))),([(10000,52500),(5750,4177696),(-6375,4730909),(1950,153),(2650,1224),(4500,1071),(8150,148648),(2050,18428),(2800,147424),(4750,128996)],[(1000,4724),(1125,25655)],[133876,135639,131899,129384],[(3,153,((1950,1),(2650,-4),(4500,7),(8150,-4))),(3,18428,((2050,1),(2800,-4),(4750,7),(8150,-4)))],[],[],[])),(0,300,(1,89,([(10000,52500),(5575,4344161),(-6200,2150625),(-6225,1805248),(1950,17190),(2650,156960),(4500,120330),(8150,156960),(2150,3240),(4750,16200)],[],[150848,151449,148120,149755],[(3,17190,((1950,1),(2650,-4),(4500,7),(8150,-4))),(3,3240,((2150,1),(2650,-3),(4750,5),(8150,-3)))],[],[],[]),(4,211,([(10000,52500),(5875,5723489),(2100,264348),(-2525,1293816)],[(1125,47847),(1250,22586)],[102444,106818,99220,94167],[],[],[],[]),([(10000,52500),(5575,3022215),(5600,1406062),(-6225,3941588),(2150,22267),(2650,133602),(4750,111335),(8150,133602)],[(1000,11299),(1125,18659)],[147416,149157,144125,145954],[(3,22267,((2150,1),(2650,-3),(4750,5),(8150,-3)))],[],[],[]))),([(10000,52500),(5750,4191627),(-6375,5018389),(1950,9727),(2650,117224),(4500,68089),(8150,117224),(2150,6568),(4750,32840)],[(1000,8261),(1125,16680)],[135062,136560,133426,130468],[(3,9727,((1950,1),(2650,-4),(4500,7),(8150,-4))),(3,6568,((2150,1),(2650,-3),(4750,5),(8150,-3)))],[],[],[])))),(2,27,(0,300,(4,211,([(10000,52500),(6000,22833),(5875,4960855),(2050,81104),(2500,324416),(5000,243312),(8150,324416)],[(1125,75218),(1250,27237)],[113487,120106,112268,98266],[(3,81104,((2050,1),(2500,-2),(5000,3),(8150,-2)))],[],[],[]),([(10000,52500),(5575,3994347),(-6150,591371),(-6175,4069563),(2050,10133),(2650,60798),(4750,142425),(8150,60798),(2500,58866),(5350,103888),(6500,90902),(7400,137640)],[(1125,18659),(1250,10121)],[152325,154226,151976,147688],[(3,10133,((2050,1),(2650,-3),(4750,5),(8150,-3))),(2500,4750,7400,2,3,11470,-1)],[(2500,5350,6500,1,3,12986)],[],[])),([(10000,52500),(5750,3701314),(-6250,1779912),(-6375,3450432),(1950,11925),(2650,71550),(4750,59625),(8150,71550),(2500,11671),(5500,300888),(6800,81697),(2675,25940),(6500,181580)],[(1125,5072),(1250,29256)],[134484,136762,133337,128720],[(3,11925,((1950,1),(2650,-3),(4750,5),(8150,-3)))],[(2500,5500,6800,1,3,11671),(2675,5500,6500,1,3,25940)],[],[])),(2,41,(0,300,(4,211,([(10000,52500),(5875,5037150),(1950,75433),(2400,301732),(5000,226299),(8150,301732)],[(1250,95332)],[116294,122928,118854,97702],[(3,75433,((1950,1),(2400,-2),(5000,3),(8150,-2)))],[],[],[]),([(10000,52500),(5550,3063882),(5575,929707),(-6150,1439637),(-6175,2895648),(2150,11339),(2650,68034),(4750,203983),(8150,68034),(2400,2413),(5100,19304),(6200,16891),(2500,2792),(5350,22336),(6500,19544),(2600,73644),(6800,220932)],[(1125,31),(1250,20510)],[155542,156973,155054,151551],[(3,11339,((2150,1),(2650,-3),(4750,5),(8150,-3))),(2600,4750,6800,2,3,18411,-1)],[(2400,5100,6200,1,3,2413),(2500,5350,6500,1,3,2792)],[],[])),([(10000,52500),(5750,3784210),(-6250,2227564),(-6375,2780516),(1950,9168),(2650,55008),(4750,45840),(8150,88332),(2150,5554),(2800,33324),(5000,27770),(2500,2755),(5500,267000),(6800,19285),(2675,30620),(6500,214340)],[(1250,37046),(1375,31)],[134243,136716,132771,128615],[(3,9168,((1950,1),(2650,-3),(4750,5),(8150,-3))),(3,5554,((2150,1),(2800,-3),(5000,5),(8150,-3)))],[(2500,5500,6800,1,3,2755),(2675,5500,6500,1,3,30620)],[],[])),(0,300,(4,211,([(10000,52500),(5875,5728553),(2100,193288),(2125,78636)],[(1250,51215),(1375,53267)],[103817,111069,100400,93971],[],[],[],[]),([(10000,52500),(5525,3295072),(-6075,4987598),(2150,10127),(2800,60762),(5000,50635),(8150,336888),(2400,2350),(5100,18800),(6200,16450),(2675,92042),(5350,736336)],[(1125,2183),(1250,744)],[156224,156414,156785,151146],[(3,10127,((2150,1),(2800,-3),(5000,5),(8150,-3))),(2675,5350,8150,2,3,46021,1)],[(2400,5100,6200,1,3,2350)],[],[])),([(10000,52500),(-6250,5480413),(-6375,293152),(5700,3123466),(1950,2922),(2650,17532),(4750,14610),(8150,327384),(2150,4553),(2800,27318),(5000,22765),(2750,94178),(5350,753424)],[],[143809,143809,144929,136197],[(3,2922,((1950,1),(2650,-3),(4750,5),(8150,-3))),(3,4553,((2150,1),(2800,-3),(5000,5),(8150,-3))),(2750,5350,8150,2,3,47089,1)],[],[],[]))))),([(10000,52500),(2500,21288),(2250,40373),(-6500,3546688),(5625,79727),(1875,72551),(5650,4663459)],[],[134011,128430,130945,135562],[],[],[],[])))),([(10000,52500),(6000,1274637),(6125,2567605),(-6625,6575154),(2150,571),(2650,79266),(4750,69215),(8150,79266),(1750,9480)],[(1000,9796),(1125,10442)],[105981,107172,106007,96977],[(3,571,((2150,1),(2650,-3),(4750,5),(8150,-3))),(3,9480,((1750,1),(2650,-4),(4750,7),(8150,-4)))],[],[],[])),(0,311,(1,81,(4,190,(5,190,([(10000,52500),(6250,5884880),(-2250,3484594),(1900,292632)],[(750,12225)],[63067,64073,63083,44636],[],[],[],[]),([(10000,52500),(2500,124413),(2250,3430),(-6500,4252477),(5625,1212948),(5600,3047625),(1750,14154),(4500,99078),(8150,113232)],[],[147038,146054,147040,144120],[(3,14154,((1750,1),(2500,-4),(4500,7),(8150,-4)))],[],[],[])),([(10000,52500),(-6500,978504),(-6375,3106527),(5600,4269672),(2150,7714),(2650,149060),(4750,128499),(8150,149060),(1850,12847)],[],[145283,146246,143011,143601],[(3,7714,((2150,1),(2650,-3),(4750,5),(8150,-3))),(3,12847,((1850,1),(2650,-4),(4750,7),(8150,-4)))],[],[],[])),(4,190,(5,190,([(10000,52500),(6000,2426512),(6125,3390686),(1925,279998)],[(1250,56824),(1375,22699)],[85823,92415,85658,67286],[],[],[],[]),([(10000,52500),(2250,21036),(-6500,4751643),(1875,57840),(5675,4440948)],[(2000,474)],[138527,137049,138209,136786],[],[],[],[])),(5,190,(2,81,(0,300,([(10000,52500),(-6125,1093227),(5550,3007903),(-6100,3572064),(1950,2539),(2650,76482),(4750,63735),(8150,76482),(2050,10208),(2675,60551),(5500,968816),(6500,423857)],[(1250,10462)],[153174,154529,152829,148076],[(3,2539,((1950,1),(2650,-3),(4750,5),(8150,-3))),(3,10208,((2050,1),(2650,-3),(4750,5),(8150,-3))),(2675,5500,6500,1,3,60551,1)],[],[],[]),([(10000,52500),(-6250,3718346),(-6375,1530377),(5725,3667186),(1950,4960),(2650,29760),(5000,68020),(8150,234864),(2150,8644),(2800,51864),(2750,51080),(5350,408640)],[(1125,5683),(1250,8179)],[138070,139255,137746,131815],[(3,4960,((1950,1),(2650,-3),(5000,5),(8150,-3))),(3,8644,((2150,1),(2800,-3),(5000,5),(8150,-3))),(2750,5350,8150,2,3,25540,1)],[],[],[])),([(10000,52500),(-6500,4093074),(5650,4441651),(1950,12212),(2400,48848),(4750,30530),(8150,75054),(2150,12806),(2650,51224),(5000,32015)],[],[137119,140480,135172,134852],[(3,6106,((1950,2),(2400,-4),(4750,5),(8150,-3))),(3,6403,((2150,2),(2650,-4),(5000,5),(8150,-3)))],[],[],[])),([(10000,52500),(2500,23577),(2250,38492),(-6500,3501011),(1875,63740),(5650,3850625),(5675,908163)],[(1750,844)],[134451,132342,132115,134518],[],[],[],[])))),([(10000,52500),(6000,1062141),(6125,2774944),(-6625,6622690),(1750,9655),(2650,77240),(4750,67585),(8150,77240)],[(1125,11567)],[105450,106658,105504,96440],[(3,9655,((1750,1),(2650,-4),(4750,7),(8150,-4)))],[],[],[]))))),(0,290,(1,162,(2,68,(0,269,([(10000,52500),(5250,2536893),(5375,2424134),(-5625,2485366),(1850,9281),(2300,64052),(4750,27843),(8150,64052),(1450,3659),(2100,586),(5500,293),(7100,586),(4000,23562),(1650,350),(2150,800),(2200,50)],[(1250,19514),(1375,60063)],[183022,188924,181392,179182],[(3,9281,((1850,1),(2300,-2),(4750,3),(8150,-2))),(1,293,((1450,1),(2100,-1),(5500,1),(7100,-1))),(3,3366,((1450,1),(2300,-4),(4000,7),(8150,-4))),(1650,2150,2200,7,1,50,1)],[],[],[]),(1,135,(4,190,(5,190,([(10000,52500),(5500,5470609),(1925,128388),(1450,5846),(2200,46768),(3750,40922),(8150,46768)],[(1250,79603),(1375,16151)],[155554,162486,154555,146630],[(3,5846,((1450,1),(2200,-4),(3750,7),(8150,-4)))],[],[],[]),([(10000,52500),(5500,4760185),(2100,37681),(-6075,3242709),(1750,11014),(2400,66084),(4500,55070),(8150,66084)],[(1750,39668)],[158667,160237,157368,155978],[(3,11014,((1750,1),(2400,-3),(4500,5),(8150,-3)))],[],[],[])),(2,34,(0,279,(1,121,(4,211,(5,155,(2,17,([(10000,52500),(5250,2396098),(5375,2700776),(1950,24158),(2400,96632),(5000,72474),(8150,173016),(1450,9548),(2300,76384),(4000,66836)],[(1125,74439),(1250,29153)],[179652,186499,180262,172060],[(3,24158,((1950,1),(2400,-2),(5000,3),(8150,-2))),(3,9548,((1450,1),(2300,-4),(4000,7),(8150,-4)))],[],[],[]),([(10000,52500),(5250,991589),(5375,4222033),(1850,612),(2300,2448),(4500,1530),(8150,132060),(2050,43408),(2500,173632),(4750,108520)],[(1125,52798),(1250,55495)],[167753,174423,162959,165160],[(3,306,((1850,2),(2300,-4),(4500,5),(8150,-3))),(3,21704,((2050,2),(2500,-4),(4750,5),(8150,-3)))],[],[],[])),([(10000,52500),(5375,5051895),(-5850,1471896),(1450,6920),(2100,13840),(5500,6920),(7100,13840),(1950,26948),(2400,107792),(4500,67370),(8150,80844)],[(1500,71436)],[168863,171324,166655,167303],[(1,6920,((1450,1),(2100,-1),(5500,1),(7100,-1))),(3,13474,((1950,2),(2400,-4),(4500,5),(8150,-3)))],[],[],[])),([(10000,52500),(5375,4405472),(-5850,2919575),(2050,11550),(2500,46200),(4750,28875),(8150,34650),(1550,2758),(2250,6304),(2300,394),(2400,42716),(4900,170864),(5900,299012)],[(1250,7932),(1375,64976)],[176208,181430,174951,171933],[(3,5775,((2050,2),(2500,-4),(4750,5),(8150,-3))),(1550,2250,2300,7,1,394,1),(2400,4900,5900,1,3,21358,-1)],[],[],[])),([(10000,52500),(5375,4846811),(-5850,2694661),(1950,6452),(2400,25808),(4500,16130),(8150,78276),(1600,7365),(2500,58920),(4250,51555)],[(1250,9002),(1375,75003)],[176702,183024,174799,172010],[(3,3226,((1950,2),(2400,-4),(4500,5),(8150,-3))),(3,7365,((1600,1),(2500,-4),(4250,7),(8150,-4)))],[],[],[])),(1,121,(4,211,(5,155,([(10000,52500),(5600,5144639),(1450,2328),(2200,4656),(5500,2328),(7100,4656),(1950,54610),(2400,218440),(5000,163830),(8150,218440)],[(1250,112501)],[140909,148299,140960,129065],[(1,2328,((1450,1),(2200,-1),(5500,1),(7100,-1))),(3,54610,((1950,1),(2400,-2),(5000,3),(8150,-2)))],[],[],[]),(2,17,(0,284,([(10000,52500),(5375,5053828),(-5950,633411),(1450,13085),(2100,26170),(5500,13085),(7100,26170),(1950,42264),(2400,169056),(4500,105660),(8150,126792)],[(1500,3735)],[161596,154880,160515,166201],[(1,13085,((1450,1),(2100,-1),(5500,1),(7100,-1))),(3,21132,((1950,2),(2400,-4),(4500,5),(8150,-3)))],[],[],[]),([(10000,52500),(5500,4396135),(5375,517895),(-6050,1809406),(1450,11151),(2100,22302),(7100,22302),(1950,37326),(2400,149304),(4500,93315),(8150,111978)],[(1500,3155)],[151198,145361,150303,153832],[(1,11151,((1450,1),(2100,-1),(5500,1),(7100,-1))),(3,18663,((1950,2),(2400,-4),(4500,5),(8150,-3)))],[],[],[])),([(10000,52500),(5500,487146),(5375,4679004),(1450,7546),(2100,15092),(7100,15092),(1950,21840),(2400,87360),(4500,54600),(8150,145206),(2150,26562),(2650,106248),(5000,66405)],[(1500,60772)],[160890,161510,157090,161624],[(1,7546,((1450,1),(2100,-1),(5500,1),(7100,-1))),(3,10920,((1950,2),(2400,-4),(4500,5),(8150,-3))),(3,13281,((2150,2),(2650,-4),(5000,5),(8150,-3)))],[],[],[]))),(5,155,(2,17,(0,284,([(10000,52500),(5500,4258519),(-5950,3904863),(2050,7792),(2500,77996),(4750,22108),(8150,26880),(2150,876),(1500,2135),(2250,4880),(2300,2721),(1450,1057),(2400,151),(5100,173296),(6200,303268)],[(1125,88),(1250,18218),(1375,50296)],[162318,167140,161752,156285],[(3,3896,((2050,2),(2500,-4),(4750,5),(8150,-3))),(3,876,((2150,1),(2500,-2),(4750,3),(8150,-2))),(1500,2250,2300,7,1,305,1),(1450,2300,2400,7,1,151,1),(2500,5100,6200,1,3,21662,-1)],[],[],[]),(1,114,([(10000,52500),(5500,3490754),(-6000,643390),(-5975,4261378),(2150,3948),(2400,11964),(5000,5922),(8150,7896),(1500,273),(2300,1920),(1450,567),(2500,93718),(5100,374872),(6200,656026)],[(1250,11389),(1375,16998)],[164056,166089,165608,158478],[(3,1974,((2150,2),(2400,-3),(5000,3),(8150,-2))),(1500,2300,2400,7,1,39,1),(1450,2300,2400,7,1,81,1),(2500,5100,6200,1,3,46859,-1)],[],[],[]),([(10000,52500),(5500,140692),(5525,4111069),(-6075,3731250),(2150,10570),(2650,42280),(5000,26425),(8150,31710),(1500,3108),(2400,7263),(2500,42802),(1450,1113),(2300,2544),(5100,169432),(6200,296506)],[(1000,563),(1250,17869),(1375,59907)],[158828,164228,157903,152179],[(3,5285,((2150,2),(2650,-4),(5000,5),(8150,-3))),(1500,2400,2500,7,1,444,1),(1450,2300,2400,7,1,159,1),(2500,5100,6200,1,3,21179,-1)],[],[],[]))),([(10000,52500),(5500,3489381),(-6050,3801733),(2150,2470),(2400,2873),(5000,1431),(8150,56490),(1950,7581),(2650,54582),(4750,45485),(1450,77),(2300,421),(2750,49666),(5350,794656),(6200,347662),(1500,1715),(2250,3920)],[(1250,7417),(1375,65874)],[163047,168447,162441,156733],[(3,477,((2150,2),(2400,-3),(5000,3),(8150,-2))),(3,7581,((1950,1),(2650,-3),(4750,5),(8150,-3))),(3,1516,((2150,1),(2650,-3),(4750,5),(8150,-3))),(1450,2300,2400,7,1,11,1),(2750,5350,6200,1,3,49666,1),(1500,2250,2300,7,1,245,1)],[],[],[])),(2,17,(0,284,([(10000,52500),(5500,1043054),(5375,3646378),(-5950,2673238),(1450,6945),(2200,13890),(7100,13890),(1600,16154),(2500,129232),(4250,113078),(8150,129232)],[(1500,19885)],[168327,165195,168688,168798],[(1,6945,((1450,1),(2200,-1),(5500,1),(7100,-1))),(3,16154,((1600,1),(2500,-4),(4250,7),(8150,-4)))],[],[],[]),([(10000,52500),(5525,4887107),(-6075,2340067),(1450,14094),(2200,4264),(5500,14094),(7100,28188),(2150,27576),(2650,110304),(5000,68940),(8150,82728),(2400,23924)],[(1500,46692)],[146511,145013,143044,147266],[(1,2132,((1450,1),(2200,-1),(5500,1),(7100,-1))),(3,13788,((2150,2),(2650,-4),(5000,5),(8150,-3))),(1,11962,((1450,1),(2400,-1),(5500,1),(7100,-1)))],[],[],[])),([(10000,52500),(5500,1871070),(5525,3101255),(-6075,2306321),(2050,20328),(2500,83865),(4750,50820),(8150,60984),(1500,17871),(2400,40848)],[(1500,55841)],[150869,149148,148845,150446],[(3,10164,((2050,2),(2500,-4),(4750,5),(8150,-3))),(1500,2400,2500,7,1,2553,1)],[],[],[])))),(4,211,(5,155,([(10000,52500),(5600,5315459),(1450,6290),(2200,12580),(5500,6290),(7100,12580),(2050,41134),(2500,164536),(4750,102835),(8150,123402)],[(1375,44958),(1500,128421)],[146666,160243,144236,131204],[(1,6290,((1450,1),(2200,-1),(5500,1),(7100,-1))),(3,20567,((2050,2),(2500,-4),(4750,5),(8150,-3)))],[],[],[]),(2,17,([(10000,52500),(5375,5055386),(-6050,322992),(2150,26444),(2650,196628),(5000,66110),(8150,170184),(1950,15142),(4750,75710)],[(1500,95473)],[167669,175504,162769,163310],[(3,13222,((2150,2),(2650,-4),(5000,5),(8150,-3))),(3,15142,((1950,1),(2650,-3),(4750,5),(8150,-3)))],[],[],[]),([(10000,52500),(5500,464760),(5375,4658847),(-6075,440928),(1950,14540),(2400,58160),(4500,36350),(8150,129804),(2150,28728),(2650,114912),(5000,71820)],[(1500,121307)],[167531,175587,162905,163500],[(3,7270,((1950,2),(2400,-4),(4500,5),(8150,-3))),(3,14364,((2150,2),(2650,-4),(5000,5),(8150,-3)))],[],[],[]))),(5,155,([(10000,52500),(5550,4960067),(-6075,2703202),(2150,14038),(2650,56152),(5000,35095),(8150,42114),(1500,8456),(2400,19328),(2500,1208)],[(1375,111589),(1500,21811)],[154819,164018,151910,145946],[(3,7019,((2150,2),(2650,-4),(5000,5),(8150,-3))),(1500,2400,2500,7,1,1208,1)],[],[],[]),([(10000,52500),(5500,3842159),(-6050,3630225),(2050,8439),(2500,33756),(5000,25317),(8150,33756),(1650,3241),(2300,9072),(2400,567),(1850,728),(2675,40240),(5100,112670),(5900,281675),(2750,46803),(5350,131047),(6200,327617)],[(1500,76270)],[162968,169102,161711,156307],[(3,8439,((2050,1),(2500,-2),(5000,3),(8150,-2))),(1650,2300,2400,7,1,463,1),(1850,2300,2400,7,1,104,1)],[],[(2675,5100,5900,1,3,434583,-1,16),(2750,5350,6200,1,3,505465,-1,16)],[]))))),(0,279,(1,121,(4,211,([(10000,52500),(5250,290454),(5375,4948341),(2150,26502),(2400,160254),(4750,100314),(7100,133752),(1950,20187)],[(1250,59204),(1375,39628)],[166832,173686,162304,164282],[(3,13251,((2150,2),(2400,-3),(4750,3),(7100,-2))),(3,20187,((1950,1),(2400,-2),(4750,3),(7100,-2)))],[],[],[]),([(10000,52500),(5375,4918487),(-5850,2079210),(2150,23437),(2500,110124),(4750,82593),(7100,110124),(2050,4094)],[(1250,28100),(1375,45606)],[169713,174905,165270,169047],[(3,23437,((2150,1),(2500,-2),(4750,3),(7100,-2))),(3,4094,((2050,1),(2500,-2),(4750,3),(7100,-2)))],[],[],[])),([(10000,52500),(5375,5005069),(-5850,1954033),(1600,1545),(2200,3090),(5500,1545),(7100,77270),(1950,1768),(2400,7072),(4500,4420),(8150,5304),(2050,18545),(2500,74180),(4750,55635)],[(1500,110774),(1625,3832)],[173311,182439,169627,168397],[(1,1545,((1600,1),(2200,-1),(5500,1),(7100,-1))),(3,884,((1950,2),(2400,-4),(4500,5),(8150,-3))),(3,18545,((2050,1),(2500,-2),(4750,3),(7100,-2)))],[],[],[])),(1,121,(4,211,([(10000,52500),(5500,254215),(5375,4917865),(1950,19936),(2400,79744),(4500,49840),(8150,146874),(2150,29022),(2650,116088),(5000,72555)],[(1250,75575),(1375,22154)],[165713,172513,160995,162787],[(3,9968,((1950,2),(2400,-4),(4500,5),(8150,-3))),(3,14511,((2150,2),(2650,-4),(5000,5),(8150,-3)))],[],[],[]),([(10000,52500),(5500,3587051),(5375,26110),(-6050,3349615),(2150,16207),(2650,64828),(5000,48621),(7100,64828),(1500,84),(2300,192),(2400,12),(2675,106313),(5100,297676),(5900,744189)],[(1375,22444),(1500,33244)],[163531,167904,161252,159887],[(3,16207,((2150,1),(2650,-2),(5000,3),(7100,-2))),(1500,2300,2400,7,1,12,1)],[],[(2675,5100,5900,1,3,1148176,-1,16)],[])),([(10000,52500),(5525,3671579),(5550,383469),(-6075,3281350),(1950,5418),(2400,23400),(4500,13545),(8150,47844),(2150,10530),(2650,42120),(5000,26325),(1650,756),(2500,108),(2675,69548),(5100,194733),(5900,486833)],[(1375,15213),(1500,22096),(1625,41755)],[160653,167207,158720,154745],[(3,2709,((1950,2),(2400,-4),(4500,5),(8150,-3))),(3,5265,((2150,2),(2650,-4),(5000,5),(8150,-3))),(1650,2400,2500,7,1,108,1)],[],[(2675,5100,5900,1,3,751113,-1,16)],[]))))),([(10000,52500),(5550,4743691),(-6075,3635447),(1950,9169),(2400,36676),(4750,40392),(8150,52138),(1600,2219),(2300,4438),(5500,2219),(7100,4438),(2150,5154),(2650,20616)],[(1500,76587),(1625,13028)],[156053,163594,152974,149135],[(3,9169,((1950,1),(2400,-2),(4750,3),(8150,-2))),(1,2219,((1600,1),(2300,-1),(5500,1),(7100,-1))),(3,2577,((2150,2),(2650,-4),(4750,5),(8150,-3)))],[],[],[]))),(0,269,([(10000,52500),(5250,4056167),(5375,1063895),(-5625,1570158),(1850,18558),(2300,74232),(4500,46395),(8150,55674)],[(1375,23018),(1500,61539)],[183332,191113,181130,180228],[(3,9279,((1850,2),(2300,-4),(4500,5),(8150,-3)))],[],[],[]),(1,135,(4,190,([(10000,52500),(5500,2024791),(5375,2851363),(-6075,2183047),(1600,2881),(2300,17286),(4500,14405),(8150,92088),(1950,24934),(2400,99736),(4750,62335)],[(750,13975),(1375,21377),(2000,26250)],[166600,172541,165240,163149],[(3,2881,((1600,1),(2300,-3),(4500,5),(8150,-3))),(3,12467,((1950,2),(2400,-4),(4750,5),(8150,-3)))],[],[],[]),(2,101,(0,279,(1,114,([(10000,52500),(5375,4951725),(-5850,2345875),(1950,23920),(2400,95680),(4750,59800),(8150,71760)],[],[167827,172047,165093,167992],[(3,11960,((1950,2),(2400,-4),(4750,5),(8150,-3)))],[],[],[]),([(10000,52500),(5375,5039232),(-5850,1956394),(1950,17106),(2400,68424),(4750,42765),(8150,62026),(2150,8031),(2500,26770),(4500,10708)],[(1375,40301),(1500,25938)],[168982,175510,165770,167358],[(3,8553,((1950,2),(2400,-4),(4750,5),(8150,-3))),(3,2677,((2150,3),(2500,-5),(4500,4),(8150,-2)))],[],[],[])),(1,121,(1,114,(4,216,([(10000,52500),(5500,4686930),(5375,616751),(1950,16880),(2400,67520),(4750,42200),(8150,104908),(2150,40701),(2500,135670),(4500,54268)],[(1000,599)],[149234,155069,144998,148578],[(3,8440,((1950,2),(2400,-4),(4750,5),(8150,-3))),(3,13567,((2150,3),(2500,-5),(4500,4),(8150,-2)))],[],[],[]),([(10000,52500),(5500,4803535),(-6075,2853056),(2150,29796),(2650,119184),(5000,74490),(8150,89388)],[],[151469,155710,146737,151869],[(3,14898,((2150,2),(2650,-4),(5000,5),(8150,-3)))],[],[],[])),(4,216,([(10000,52500),(5500,3123380),(5375,2182958),(1950,13102),(2400,52408),(4750,32755),(8150,93726),(2150,40815),(2500,136050),(4500,54420)],[(1375,30729),(1500,12808)],[156424,163639,152193,154760],[(3,6551,((1950,2),(2400,-4),(4750,5),(8150,-3))),(3,13605,((2150,3),(2500,-5),(4500,4),(8150,-2)))],[],[],[]),([(10000,52500),(5525,4801346),(-6075,3008940),(2150,27280),(2650,109120),(5000,68200),(8150,81840)],[(1375,33404)],[150329,155483,145890,148992],[(3,13640,((2150,2),(2650,-4),(5000,5),(8150,-3)))],[],[],[]))),([(10000,52500),(5500,1275830),(5525,3438929),(-6075,2886196),(2150,1248),(2650,4992),(5000,106320),(8150,127584),(2050,20640),(2800,123840)],[(1375,31877),(1500,50495),(1625,2431)],[153593,160625,150250,149038],[(3,624,((2150,2),(2650,-4),(5000,5),(8150,-3))),(3,20640,((2050,1),(2800,-3),(5000,5),(8150,-3)))],[],[],[]))),([(10000,52500),(5375,5393243),(2125,132740),(-6075,687958)],[],[164129,174367,162414,165802],[],[],[],[]))),([(10000,52500),(2250,26573),(1900,7056),(2125,30651),(5525,5015266),(-6075,2877902)],[(1750,121420)],[157483,169684,153645,150137],[],[],[],[])))),([(10000,52500),(2500,7776),(2250,46940),(5375,5242878),(-6075,1423229)],[(1625,195239)],[179695,200291,169998,167770],[],[],[],[])),(1,162,(2,68,(0,311,(1,135,(4,190,(5,190,([(10000,52500),(6000,1120140),(6125,4707696),(1925,271763)],[(1375,104737),(1500,8792)],[85451,94462,85627,63710],[],[],[],[]),([(10000,52500),(-6500,4493914),(2125,35733),(5650,463197),(5675,3934531),(1750,8629),(2400,51774),(4500,43145),(8150,51774)],[(1750,32764)],[139081,140425,138003,134526],[(3,8629,((1750,1),(2400,-3),(4500,5),(8150,-3)))],[],[],[])),(2,34,(0,300,(1,121,(4,211,([(10000,52500),(5525,4934192),(-6100,1615269),(1950,14832),(2400,59328),(4500,37080),(8150,129786),(2150,28430),(2650,113720),(5000,71075)],[(1250,73211)],[152394,157691,148381,148110],[(3,7416,((1950,2),(2400,-4),(4500,5),(8150,-3))),(3,14215,((2150,2),(2650,-4),(5000,5),(8150,-3)))],[],[],[]),(5,155,(2,17,(0,295,([(10000,52500),(-6125,3588901),(5575,3979715),(-6100,890037),(2150,5680),(2500,77196),(4750,17040),(8150,22720),(1500,3332),(2400,7706),(1450,630),(2300,1440),(5100,216000),(6200,378000)],[(1250,6695),(1375,59878)],[156064,160654,156469,148638],[(3,5680,((2150,1),(2500,-2),(4750,3),(8150,-2))),(1500,2400,2500,7,1,476,1),(1450,2300,2400,7,1,90,1),(2500,5100,6200,1,3,27000,-1)],[],[],[]),([(10000,52500),(5650,3859987),(-6175,4975723),(1950,4601),(2650,27606),(4750,23005),(8150,27606),(1500,3500),(2400,8000),(2500,500),(2600,54978),(5350,219912),(6500,384846)],[(1250,2939),(1375,59056)],[146294,150621,147019,137707],[(3,4601,((1950,1),(2650,-3),(4750,5),(8150,-3))),(1500,2400,2500,7,1,500,1),(2600,5350,6500,1,3,27489,-1)],[],[],[])),([(10000,52500),(5575,3169718),(-6175,1941505),(-6200,2332288),(1950,9432),(2650,56592),(4750,47160),(8150,56592),(1500,560),(2300,1280),(2400,80),(2800,57145),(5350,914320),(6200,400015)],[(1375,49989),(1500,16506)],[158049,163254,157942,150837],[(3,9432,((1950,1),(2650,-3),(4750,5),(8150,-3))),(1500,2300,2400,7,1,80,1),(2800,5350,6200,1,3,57145,1)],[],[],[])),(2,17,([(10000,52500),(-6250,3082260),(5625,640563),(5600,4087866),(2150,25292),(2650,101168),(5000,63230),(8150,75876),(1450,12402),(2400,24804),(5500,12402),(7100,24804)],[(1500,44221)],[139618,138519,136541,138980],[(3,12646,((2150,2),(2650,-4),(5000,5),(8150,-3))),(1,12402,((1450,1),(2400,-1),(5500,1),(7100,-1)))],[],[],[]),([(10000,52500),(-6250,2851865),(5600,4847503),(2050,19100),(2500,79710),(4750,47750),(8150,57300),(1500,23170),(2400,52960)],[(1500,20742)],[139427,133255,138087,140600],[(3,9550,((2050,2),(2500,-4),(4750,5),(8150,-3))),(1500,2400,2500,7,1,3310,1)],[],[],[])))),(4,211,([(10000,52500),(5525,362163),(5550,4492068),(-6175,2266338),(1950,11100),(2400,44400),(4500,27750),(8150,105468),(2150,24056),(2650,96224),(5000,60140)],[(1375,80992)],[152016,158445,148239,146339],[(3,5550,((1950,2),(2400,-4),(4500,5),(8150,-3))),(3,12028,((2150,2),(2650,-4),(5000,5),(8150,-3)))],[],[],[]),([(10000,52500),(5550,3501666),(-6175,1891848),(-6200,2368667),(2050,6572),(2500,26368),(5000,19716),(8150,26288),(1750,560),(2400,1682),(1550,119),(2300,6432),(1650,1547),(1850,1148),(2800,29782),(5350,293500),(6200,733748),(2750,75040)],[(1500,68212)],[156481,161961,155802,149182],[(3,6572,((2050,1),(2500,-2),(5000,3),(8150,-2))),(1750,2400,2500,7,1,80,1),(1550,2300,2400,7,1,17,1),(1650,2300,2400,7,1,221,1),(1850,2300,2400,7,1,164,1)],[],[(2800,5350,6200,1,3,321641,-1,16),(2750,5350,6200,1,3,810425,-1,16)],[]))),([(10000,52500),(5750,3556479),(-6250,1676127),(-6375,3553923),(2150,5265),(2650,52892),(5000,15795),(8150,52892),(1750,3979),(4500,27853),(2800,20750),(5350,83000),(6200,145250),(2750,22148),(5500,354368),(6500,155036)],[(1375,47471),(1500,8213)],[138528,142912,138281,130115],[(3,5265,((2150,1),(2650,-2),(5000,3),(8150,-2))),(3,3979,((1750,1),(2650,-4),(4500,7),(8150,-4))),(2800,5350,6200,1,3,10375,-1),(2750,5500,6500,1,3,22148,1)],[],[],[])),(0,300,(1,121,(4,211,([(10000,52500),(5500,4940193),(-6125,42031),(-6150,1334255),(1950,14198),(2400,56792),(5000,119474),(8150,149048),(2150,30752),(2650,123008)],[(1250,76284),(1375,2427)],[152572,157935,148545,148787],[(3,14198,((1950,1),(2400,-2),(5000,3),(8150,-2))),(3,15376,((2150,2),(2650,-4),(5000,5),(8150,-3)))],[],[],[]),([(10000,52500),(-6250,3936773),(5575,2136317),(5600,1410662),(2150,14718),(2650,58872),(5000,43366),(8150,4728),(7100,52568),(2675,97654),(5100,273429),(5900,683572)],[(1375,19097),(1500,31089)],[155871,159837,153848,151547],[(3,788,((2150,2),(2650,-4),(5000,5),(8150,-3))),(3,13142,((2150,1),(2650,-2),(5000,3),(7100,-2)))],[],[(2675,5100,5900,1,3,1054653,-1,16)],[])),([(10000,52500),(5575,3917126),(-6200,3756466),(1950,3792),(2400,17280),(4500,9480),(8150,47214),(2150,11946),(2650,47784),(5000,29865),(1650,812),(2500,132),(1750,112),(2675,5995),(5100,16785),(5900,41962),(2800,65821),(5350,184298),(6200,460743)],[(1375,15081),(1500,20291),(1625,38537)],[151947,158028,150117,145433],[(3,1896,((1950,2),(2400,-4),(4500,5),(8150,-3))),(3,5973,((2150,2),(2650,-4),(5000,5),(8150,-3))),(1650,2400,2500,7,1,116,1),(1750,2400,2500,7,1,16,1)],[],[(2675,5100,5900,1,3,64741,-1,16),(2800,5350,6200,1,3,710860,-1,16)],[])),([(10000,52500),(5750,3985406),(-6250,1638296),(-6375,3310029),(1950,4591),(2650,27546),(4750,22955),(8150,81348),(2150,8967),(2800,83378),(5000,44835),(5350,118304),(6200,207032)],[(1375,14224),(1500,35811)],[135258,139298,134048,128182],[(3,4591,((1950,1),(2650,-3),(4750,5),(8150,-3))),(3,8967,((2150,1),(2800,-3),(5000,5),(8150,-3))),(2800,5350,6200,1,3,14788,-1)],[],[],[])))),([(10000,52500),(-6500,4417244),(5650,939587),(5675,3497568),(1950,5335),(2400,26076),(4750,36565),(8150,46012),(2150,8224),(2650,32896),(1650,1813),(2500,296),(1750,259)],[(750,10276),(1500,40914),(1625,35589)],[142029,149236,139182,133833],[(3,5335,((1950,1),(2400,-2),(4750,3),(8150,-2))),(3,4112,((2150,2),(2650,-4),(4750,5),(8150,-3))),(1650,2400,2500,7,1,259,1),(1750,2400,2500,7,1,37,1)],[],[],[])),([(10000,52500),(-6500,435934),(6125,3873885),(-6625,6298804),(1750,3834),(2650,30672),(4500,26838),(8150,60402),(2150,4955),(2800,29730),(5000,24775)],[(1375,23533),(1500,13987)],[103147,106119,102478,92801],[(3,3834,((1750,1),(2650,-4),(4500,7),(8150,-4))),(3,4955,((2150,1),(2800,-3),(5000,5),(8150,-3)))],[],[],[])),(0,311,(1,135,(4,190,([(10000,52500),(-6500,3868702),(5625,3336243),(5600,1140107),(1600,1750),(2300,10500),(4500,8750),(8150,73344),(1950,20948),(2400,83792),(4750,52370)],[(750,6333),(1375,20561),(1500,6465),(3000,11543)],[144984,149575,143983,139758],[(3,1750,((1600,1),(2300,-3),(4500,5),(8150,-3))),(3,10474,((1950,2),(2400,-4),(4750,5),(8150,-3)))],[],[],[]),(2,101,(0,300,(1,121,(4,211,([(10000,52500),(5500,2198457),(-6250,695130),(5525,2946638),(1950,16862),(2400,67448),(4750,42155),(8150,102218),(2150,38724),(2500,129080),(4500,51632)],[(750,4233)],[149967,154916,146537,148799],[(3,8431,((1950,2),(2400,-4),(4750,5),(8150,-3))),(3,12908,((2150,3),(2500,-5),(4500,4),(8150,-2)))],[],[],[]),([(10000,52500),(-6250,4000835),(5650,4362084),(5675,230713),(2150,24192),(2650,96768),(5000,60480),(8150,72576)],[(1375,18047)],[138435,142686,134748,135638],[(3,12096,((2150,2),(2650,-4),(5000,5),(8150,-3)))],[],[],[])),([(10000,52500),(-6250,3734860),(5625,2652376),(5600,1891155),(2150,1184),(2650,4736),(5000,93640),(8150,112368),(2050,18136),(2800,108816)],[(1375,30083),(1500,43491)],[144313,150394,141411,138983],[(3,592,((2150,2),(2650,-4),(5000,5),(8150,-3))),(3,18136,((2050,1),(2800,-3),(5000,5),(8150,-3)))],[],[],[])),([(10000,52500),(5750,4333352),(-6250,705168),(-6375,3967647),(2050,18189),(2800,109134),(5000,90945),(8150,109134)],[(1375,33214)],[131362,135418,129087,125666],[(3,18189,((2050,1),(2800,-3),(5000,5),(8150,-3)))],[],[],[])),([(10000,52500),(2250,5816),(-6500,4147108),(2125,79114),(5700,860902),(5725,3778347)],[],[129461,135744,128433,126086],[],[],[],[]))),([(10000,52500),(2250,17596),(-6500,4783150),(5700,1351034),(5725,3066398),(1950,7263),(2400,29052),(4750,21789),(8150,29052)],[(1625,50918),(1750,34108)],[136173,144065,133560,127918],[(3,7263,((1950,1),(2400,-2),(4750,3),(8150,-2)))],[],[],[])),([(10000,52500),(6000,3949415),(-6750,1211301),(-6625,4836165),(1750,511),(2650,4088),(4750,3577),(8150,79592),(2050,12584),(2800,75504),(5000,62920)],[(1375,16985),(1500,29065)],[110744,114570,109697,101194],[(3,511,((1750,1),(2650,-4),(4750,7),(8150,-4))),(3,12584,((2050,1),(2800,-3),(5000,5),(8150,-3)))],[],[],[]))),([(10000,52500),(5750,3686308),(2500,9352),(2250,27198),(5875,546496),(-6875,4926730)],[(1750,112435)],[129841,142051,124246,117779],[],[],[],[])))))))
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


def late_test(k,d,t,eps,ds):
    # Two axial balls. Check the slope range, cubic surplus and disk constant.
    require(3*Q('.89')>2 and Q('.217')<Q('.22'))
    def rad(c):
        v=(1+2*c)/(1+c)
        return v,v*(1-c)/(1+c)
    x,y=rad(Q('.10'))
    require(y>=Q('.89') and Q(13,24)<Q(4,7))
    require(Q('.023')*(x**3+y**3-2)>Q('.00021'))
    x,y=rad(Q('.5'))
    require(y>Q('.217')/2)
    require(Q('.023')*(x**3+y**3-2)>Q('.00021')+Q('.217')**3/4)
    require(7*U<22)
    tips(k,d,t)
    fan_tips(k,d,t)
    require(t==Q('.87') and ds[3]==Q('.023') and eps==Q('.001852'))
    require(k-d==Q('.815'))
    # Each late support misses one side of the axial row.
    for j,c in enumerate([90, 137, 218],1):
        n=5-j
        z=1-2*ds[j-1]/n
        s=Q(c,1000)
        r=s/z
        require(0<s<r<k-d)
        side=(k-d-r)/2
        step=Q([98,150,227][j-1],1000)
        h=side//step
        b=side-h*step
        require(0<=b<=s<=step and r+2*(h*step+b)==k-d)
        def minimum(i):
            return ds[i-1] if i<5 else Q(0)
        both=min(minimum(5-a)+minimum(j+a) for a in range(n+1))
        value=ds[j-1]*r**3-n*(r-s)**2*(2*r+s)/4+both*(h*step**3+b**3)
        value-=h*n*(step-s)**2*(2*step+s)/4
        print('Entry rank, lower trillionths',j,int(10**12*value))
        require(value>eps)
    # Also used if a fifth non-tip piece has distance >= .702.
    # Retain the cubic correction in the two cap costs. When the
    # tilt exceeds 1/2 the larger ball alone pays for that correction.
    D=ds[3]
    s4=Q('.335')
    q=Q('.351')
    e=q-s4
    require(0<q and 2*q<=Q('.702')<k-d and 0<e<2*q/3)
    require(D*((4*q/3)**3-2*q**3)>e**3/2)
    fourth=2*D*q**3-Q(3,2)*q*e**2+e**3/2
    print('Fourth entry with caps, lower trillionths',int(fourth*10**12))
    require(fourth>eps)
    require(W==10**7 and C==10**8)
    global SPLITS
    SPLITS=iter(LATE_SPLITS)
    @lru_cache(maxsize=None)
    def cached_bound(up,lo,start,stop,atoms,bd,delta,prices,i,third,dirs,tensors,pairs,masks):
        return joint_region(up,lo,start,stop,atoms,bd,delta,late=True,
                            lines=prices,line_slot=i,third=third,dirs=dirs,tensors=tensors,pairs=pairs,masks=masks)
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
        require(len(node)==7 and u<h and w<v and w<h)
        atoms,lines,bounds,tensors,dirs,pairs,masks=node
        require(all(0<r<=10000 and p>0 for r,p in lines))
        require(len(bounds)==4 and atoms[0][0]==10000 and atoms[0][1]>=52500)
        r=min(b,v,h)
        first=[(0,r)]*2 if idx==-1 else [
            (0,min(90,r)) if i==idx else (w,r) for i in range(2)]
        slots=first+[(u,min(v,h)),(l,h)]
        for i,((mn,mx),bd) in enumerate(zip(slots,bounds)):
            upper,lower=[(h2,0),(h2,g2),(h3,g3),(540,0)][i]
            prices=tuple(lines) if i<2 else ()
            count+=cached_bound(upper,lower,mn,min(mx,upper),tuple(atoms),bd,23000 if i==3 else 0,
                        prices,i if dirs or tensors or pairs or masks or prices else -1,u if i==3 else 0,tuple(dirs),tuple(tensors),tuple(pairs),tuple(masks))
        K=t**3-sum(Q(p,W)*(1 if r>0 else Q(-r,10000)**3) for r,p in atoms)
        value=K*(1-(B if K>=0 else A))-Q(sum(bounds),W)
        require(value>eps)
        leaves+=1
        best=min(best,value)
    tree(LATE,[0, 335, 0, 218, 0, 137],-1)
    require(next(SPLITS,None) is None)
    print('Late slots, distinct and reused',cached_bound.cache_info().misses,cached_bound.cache_info().hits,flush=True)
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
    global SPLITS,LATE_SPLITS
    data=read_splits()
    SPLITS=iter(data[:850573])
    LATE_SPLITS=data[850573:]
    ds=local_bounds()
    require(next(SPLITS,None) is None)
    ranks=[125,173,244,443,870]
    eps=Q('.001852')
    u=[Q(x,1000) for x in ranks]
    require(len(ds)==len(u)==5 and u==sorted(u))

    t=u[-1]
    require(Q(ds[-1])==Q('.002600'))
    d=Q('.359')
    k=1/scale
    require(k-d==Q('.815'))
    late_test(k,d,t,eps,ds)
    firstmoment.cache_clear()
    tensor_value.cache_clear()
    tensor_deriv.cache_clear()
    momentgrad.cache_clear()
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
    # Each next pass uses the preceding pass on both sides.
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
        require(value+2*Q('.001765')*a**3>Q('.001785'))
        require(value+2*Q('.001785')*a**3>Q('.0017878'))
        require(value+2*Q('.0017878')*a**3>Q('.00178799'))
        require(value+2*Q('.00178799')*a**3>Q('.001794'))
        require(value+2*Q('.001794')*a**3>Q('.0017949'))
        require(value+2*Q('.0017949')*a**3>Q('.001808'))
        require(value+2*Q('.001808')*a**3>Q('.0018098'))
        require(value+2*Q('.0018098')*a**3>Q('.001816'))
        require(value+2*Q('.001816')*a**3>Q('.0018178'))
        require(value+2*Q('.0018178')*a**3>Q('.0018179'))
        require(value+2*Q('.0018179')*a**3>Q('.001818'))
        require(value+2*Q('.001818')*a**3>Q('.001822'))
        require(value+2*Q('.001822')*a**3>Q('.0018229'))
        require(value+2*Q('.0018229')*a**3>Q('.00182295'))
        require(value+2*Q('.00182295')*a**3>Q('.001834'))
        require(value+2*Q('.001834')*a**3>Q('.00183499'))
        require(value+2*Q('.00183499')*a**3>Q('.001835'))
        require(value+2*Q('.001835')*a**3>Q('.001850'))
        require(value+2*Q('.001850')*a**3>Q('.00185199'))
        return value+2*Q('.00185199')*a**3

    v=u[0]*Q('1.007')
    require(plus_sides(ds[0]*v**3,v)>eps)
    # A late wedge is charged for its surface on the larger sphere.
    # One cap may have been changed inside the smaller comparison ball.
    H=Q('.55')
    for i,vv,rr,p in [(1,304,342,21500),(2,450,464,5180)]:
        v,r=H*Q(vv,1000),H*Q(rr,1000)
        require(0<v<r<Q('.35')<H and p>0)
        require(C%1000==0)
        # A redundant second face can be placed at normalized offset one.
        count=region(1000,0,vv,rr,[(10000,p)],0,0,T=C*rr//1000,restrict=False)
        cost=H**3*Q(p,W)*(1-A)+(r-v)**2*(2*r+v)/4
        value=plus_sides(ds[i]*r**3-cost,r)
        print('Surface rank, rectangles and lower trillionths',i+1,count,int(value*10**12))
        require(value>eps)
    v=Q('.429')
    fourth=plus_sides(ds[3]*v**3,v)
    print('Fourth rank, lower trillionths',int(fourth*10**12))
    require(fourth>eps and v<u[3])
    def total(atoms,bounds,vol):
        K=vol-sum(Q(p,W)*(1 if r>0 else Q(-r,10000)**3) for r,p in atoms)
        return (1-(B if K>=0 else A))*K-Q(sum(bounds),W)

    # Subball radius, cap distance interval, ordered final-slot table.
    tests=[
        (3710, 0, 10, [(329, [(10000, 10023114), (12750, 4317438)], [-2164976, -845087, -845087]), (370, [(10000, 8842582), (13750, 5889421)], [-2365617, -925296, -925296]), (411, [(10000, 8540768), (13125, 2628609), (-3625, 20469347)], [-1071830, -419451, -588978]), (493, [(10000, 8166977), (12250, 1812213), (-4000, 19043224), (-2000, 104054)], [-599394, -234169, -476746]), (661, [(10000, 7233743), (11500, 1152474), (-4750, 15282171), (-2000, 6607204)], [-34647, -10671, -379491])]),
        (3713, 10, 20, [(329, [(10000, 10042174), (12750, 4310800)], [-2172768, -846328, -846328]), (370, [(10000, 8857811), (13625, 5839083)], [-2349919, -917020, -917020]), (411, [(10000, 8550448), (13125, 2616714), (-3625, 20191799)], [-1064588, -415981, -587078]), (493, [(10000, 8169864), (12250, 1808735), (-4000, 18808267)], [-592003, -230223, -474916]), (660, [(10000, 7233733), (11250, 1139558), (-4750, 15204765), (-2000, 5579430)], [-21199, -3888, -374188])]),
        (3713, 20, 30, [(329, [(10000, 10069179), (12750, 4304092)], [-2181253, -847555, -847555]), (370, [(10000, 8872312), (13625, 5838984)], [-2359869, -918452, -918452]), (411, [(10000, 8559433), (13125, 2605674)], [-593306, -217307, -482600]), (493, [(10000, 8172022), (12250, 1806464)], [-2625, 17404, -344659]), (660, [(10000, 7233830), (11250, 1139499)], [800250, 337478, -193095])]),
        (3720, 30, 40, [(328, [(10000, 10100733), (12750, 4299672)], [-2197057, -850941, -850941]), (410, [(10000, 8902902), (12750, 2509155)], [-722543, -264261, -497639]), (492, [(10000, 8184872), (12250, 1809473)], [-18523, 23496, -345997]), (659, [(10000, 7245549), (11250, 1146874)], [780646, 342256, -194632])]),
        (3720, 40, 50, [(328, [(10000, 10100733), (12750, 4299672)], [-2197057, -850941, -850941]), (410, [(10000, 8902902), (12750, 2509155)], [-726671, -260913, -497639]), (492, [(10000, 8184872), (12250, 1809473)], [-23859, 23496, -345997]), (659, [(10000, 7245549), (11250, 1146874)], [780646, 342256, -194632])]),
        (3730, 50, 60, [(327, [(10000, 10150905), (12750, 4287981)], [-2219874, -855456, -855456]), (409, [(10000, 8943030), (12750, 2478865)], [-737674, -259576, -494654]), (491, [(10000, 8196318), (12250, 1814344)], [-36128, 31509, -347412]), (657, [(10000, 7257243), (11250, 1151842)], [755584, 353808, -195712])]),
        (3730, 60, 70, [(327, [(10000, 10150905), (12750, 4287981)], [-2219874, -855456, -855456]), (409, [(10000, 8943030), (12750, 2478865)], [-743839, -252007, -494654]), (491, [(10000, 8196318), (12250, 1814344)], [-36128, 31509, -347412]), (657, [(10000, 7257243), (11250, 1151842)], [755584, 353808, -195712])]),
        (3730, 70, 80, [(327, [(10000, 10150905), (12750, 4287981)], [-2219874, -855456, -855456]), (409, [(10000, 8943030), (12750, 2478865)], [-747947, -252007, -494654]), (491, [(10000, 8196318), (12250, 1814344)], [-36128, 31509, -347412]), (657, [(10000, 7257243), (11250, 1151842)], [755584, 353808, -195712])]),
        (3742, 80, 85, [(326, [(10000, 10185127), (12750, 4279126)], [-2238246, -858595, -858595]), (407, [(10000, 8953300), (13000, 2527438)], [-783038, -264256, -508038]), (489, [(10000, 8217441), (12250, 1825022)], [-76398, 25156, -353241]), (655, [(10000, 7281280), (11250, 1160215)], [712847, 356994, -197822])]),
        (3742, 85, 90, [(326, [(10000, 10185127), (12750, 4279126)], [-2238246, -858595, -858595]), (407, [(10000, 8960840), (13000, 2518192)], [-784229, -261688, -507680]), (489, [(10000, 8217465), (12250, 1825014)], [-79049, 28044, -353243]), (655, [(10000, 7281280), (11250, 1160215)], [712847, 356994, -197822])]),
        (3740, 90, 100, [(326, [(10000, 10185127), (12750, 4279126)], [-2238246, -858595, -858595]), (407, [(10000, 8968119), (13000, 2509267)], [-787495, -259139, -507335]), (489, [(10000, 8217475), (12250, 1824955)], [-84310, 30936, -353237]), (656, [(10000, 7281280), (11250, 1160215)], [712847, 356994, -197822])]),
        (3750, 100, 110, [(325, [(10000, 10270285), (12750, 4248027)], [-2268141, -864523, -864523]), (406, [(10000, 8986134), (13000, 2504544)], [-798047, -258529, -508578]), (488, [(10000, 8228474), (12250, 1830291)], [-97561, 31915, -354673]), (654, [(10000, 7293046), (11250, 1167901)], [686663, 377544, -199391])]),
        (3750, 110, 120, [(325, [(10000, 10270285), (12750, 4248027)], [-2268141, -864523, -864523]), (488, [(10000, 9018185), (12000, 2100167)], [-620474, -182439, -433970]), (654, [(10000, 7293046), (11250, 1167901)], [686663, 377544, -199391])]),
        (3750, 120, 130, [(325, [(10000, 10270285), (12750, 4248027)], [-2268141, -864523, -864523]), (488, [(10000, 9018185), (12000, 2100167)], [-626800, -179013, -433970]), (654, [(10000, 7293046), (11250, 1167901)], [686663, 377544, -199391])]),
        (3750, 130, 140, [(325, [(10000, 10270285), (12750, 4248027)], [-2268141, -864523, -864523]), (488, [(10000, 9018185), (12000, 2100167)], [-631016, -172927, -433970]), (654, [(10000, 7293046), (11250, 1167901)], [686663, 377544, -199391])]),
        (3750, 140, 150, [(325, [(10000, 10270285), (12750, 4248027)], [-2268141, -864523, -864523]), (488, [(10000, 9018185), (12000, 2100167)], [-637335, -172927, -433970]), (654, [(10000, 7293046), (11250, 1167901)], [686663, 377544, -199391])]),
        (3770, 150, 160, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-646564, -172053, -434735]), (650, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (3770, 160, 170, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-652846, -164087, -434735]), (650, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (3770, 170, 180, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-659121, -160090, -434735]), (650, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (3770, 180, 190, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-663301, -144091, -434735]), (650, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (3770, 190, 200, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-669566, -144091, -434735]), (650, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (3770, 200, 210, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-674519, -144091, -434735]), (650, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (3770, 210, 220, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-674519, -144091, -434735]), (650, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (3770, 220, 230, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-674519, -144091, -434735]), (650, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (3770, 230, 240, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-674519, -144091, -434735]), (650, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (3770, 240, 250, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-674519, -144091, -434735]), (650, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (3810, 250, 350, [(320, [(10000, 10571091), (12750, 4143049)], [-2389546, -888002, -888002]), (480, [(10000, 9136909), (11750, 2024514)], [-710811, -120629, -432432]), (644, [(10000, 7387434), (11250, 1209929)], [493317, 444320, -209038])]),
        (3857, 350, 450, [(318, [(10000, 10721897), (12750, 4085163)], [-2441762, -897634, -897634]), (477, [(10000, 9156204), (11750, 2037770)], [-779713, -100428, -439141]), (636, [(10000, 7421786), (11125, 1222024)], [388708, 477027, -214347])]),
        (3880, 450, 600, [(314, [(10000, 10915795), (12750, 3990989)], [-2499376, -910491, -910491]), (632, [(10000, 9197345), (10750, 1344127)], [-528691, 92906, -296949])]),
        (3930, 600, 750, [(310, [(10000, 11098840), (12250, 3740214)], [-2471466, -892042, -892042]), (624, [(10000, 9237164), (10750, 1378898)], [-636018, 128961, -305851])]),
        (4000, 750, 900, [(305, [(10000, 11262876), (12000, 3567870)], [-2466743, -887057, -887057]), (613, [(10000, 9287225), (10750, 1425567)], [-746495, 153248, -317897])]),
        (4100, 900, 1050, [(298, [(10000, 11404927), (12000, 3474067)], [-2483341, -895705, -895705]), (598, [(10000, 9356422), (10500, 1459375)], [-843729, 168855, -328344])]),
        (4190, 1050, 1250, [(291, [(10000, 11568918), (11500, 3186645)], [-2405987, -873353, -873353]), (585, [(10000, 9425162), (10500, 1514149)], [-943517, 191265, -343190])]),
        (4290, 1250, 1500, [(285, [(10000, 11723318), (11250, 2976412)], [-2349098, -864297, -864297]), (572, [(10000, 9493566), (10500, 1576188)], [-1051018, 212941, -359845])]),
        (4420, 1500, 1900, [(276, [(10000, 11646063), (11000, 2655868), (3250, 113333)], [-2152428, -816322, -816322]), (555, [(10000, 9580716), (10250, 1620296)], [-1147981, 221201, -374180])]),
        (4630, 1900, 2250, [(264, [(10000, 11201482), (10750, 2227465), (-4250, 2508110), (4250, 73364), (3750, 86429), (3250, 71327)], [-1847024, -717291, -717291]), (530, [(10000, 9705006), (10250, 1719413)], [-1276794, 143841, -402762])]),
        (4830, 2250, 2450, [(254, [(10000, 10979291), (10500, 2030849), (-4500, 401645), (-3750, 592991), (4250, 259425), (3750, 59386), (3250, 145944), (2750, 48252)], [-1707315, -670884, -670884]), (509, [(10000, 9789944), (10250, 1790773)], [-1339586, 89718, -423375])]),
        (4900, 2450, 3000, [(500, [(10000, 12392893), (-5000, 5873693)], [-1315498, -459271, -459271, -459271])]),
        (5130, 3000, 3650, [(478, [(10000, 11976570), (5250, 104385), (-5250, 1860162), (-4750, 5876868)], [-1099334, -495476, -467991, -495476])]),
        (5310, 3650, 4430, [(462, [(10000, 8514329), (7000, 324079), (6750, 156213), (6500, 224363), (6250, 186967), (6000, 188604), (5750, 178106), (5500, 167017), (5250, 154897), (5000, 142408), (4750, 129831), (4500, 117540), (4250, 102327), (4000, 90628), (3750, 82401), (3500, 53396), (3250, 16589), (3000, 19175), (2750, 14592), (2500, 12423), (-6750, 1378490), (-3500, 5204364)], [-509474, -288768, -267230, -279555])]),
    ]
    end=leaves=checks=0
    for radius10,i10,j10,rows in tests:
        radius,i,j=Q(radius10,10),Q(i10,10),Q(j10,10)
        require(end==i<j<radius<=540 and radius>245)
        unit=Q(101606,10**8) if j<=10 else Q(1016,10**6)
        require(j<=10 or i>=10)
        require(unit>=Q(1016,10**6))
        require(Q('.125')*Q('1.007')<=125*unit)
        require(H*Q(304,1000)<=165*unit)
        require(H*Q(450,1000)<=244*unit)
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
        if j<=245:
            steps=[165,244]
        else:
            require(i>=245)
            steps=[125,165,244]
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
            if ext<=Q('.001820'):
                print('Tight cap and margin, trillionths',radius,i,j,int(ext*10**12))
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
    bounds=[-104593,-104593,-103161,-101108,-37941]
    early=bounds[:3]+[-98765,-41000]
    T=C*ranks[-1]//1000
    require(T==t*C and atoms[0][0]==10000)
    require(all(0<r<=5500 or -10000*t<=r<0 for r,p in atoms[1:]))
    require(sum(p for r,p in atoms if r<0)<=W)
    boxes=0
    require(all(Q(w,1000)>=Q(z,1000)*r for w,r,z in zip([126],u[:1],[1007])))
    require(H*Q(450,1000)<=Q('.248') and H*Q(304,1000)<=Q('.168'))
    for s,bnd in zip([126, 168, 248, 335],bounds[:4]):
        boxes+=region(540,0,0,s,atoms,bnd,0,T=T)
    boxes+=region(540,0,0,429,atoms,early[3],0,T=T)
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
    lift=Q('1.187084')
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
    ceiling=Q(13997,13998)
    require(1/(1+beta)<=ceiling)
    print(json.dumps({"interval":["4000/4671",str(ceiling)]}))


if __name__ == "__main__":
    packing()
