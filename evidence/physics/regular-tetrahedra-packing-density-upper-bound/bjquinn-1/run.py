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
        b'LRx4!F+o`-Q&~PK5-kRh5a0lR|Ns5s7AIx*h8h$tRs&Ax_3uPSeVz5QCd0cq_uIKPy>_c{KKHiM-ej&iXIkFJdoO9tUEC-Dkf09N&dF;Y1k=!++}o~@(%!Ar?)Pr%Zso=<+K|e-QF_2ScQ@OvUb~xjXHR3Gx@}wC(t8H<_T14{!@ATA?6NEc1zvJm>tS8o&$pA)W83a9T|K$gP!&g79csFu&Yf}Ay7tbKEWZ2RDf7!t?c9c%eFmrlO#?=NQ9x)m)t~?dg$ju(1+(qk?!W=ks_RLhXsT4E!Jr3Ct+wXtozDPp0q6h$T{K?7cfRr5!IfaxC?8cS005s=Z3Q|ywo-d<VO3a7&8c@_8ts~;6kdaR&b8USjk}9woxlngvqzu<K+phfU;t1600003R8uVtuniQ%kXuzK016a6%m8()DgmHk000MfN#4#Qq@;ipwga7kT>~HqIsj+@0002!01W_rm;j&v1FPijpjWf&fKUQ}000000006&3IGKF3IHB~eM<lUcg*!^&h#fN4x|8}1pz}!4FOxN%7-D*)d4^N0MGyhwtxTt82|tPBGY`b?KfMos{ne?a__8jyN`Ez?*O8$>#pt7QoA(WYKp6QXIr_I7MdE=hT2xaM&Ay1cQw0iQ*AePpj}{FVh36`t*W8dYkDZ&`*1$Yr?V(D6f|UHG**WTa~yp%yyot<y=vI%>4mnfgQJrz4uv;!j!5*u(WkF_#~PqL16(#cw^_FC;GjCaZiQ*B6;oqW0ZkO3i%AZ$sDV@?Z72qek|+QGr0t1H71r9(nJ(G@Y}y4n0O$n(L;|`x1iN4~pg|Q&ObJk+(p>;ufB*`hssI9j?X{^2r2tS+6a@eU03{$Uz-8N1gGQFaKvIAJ6rd;o03@IVNC4;n0075XKxv==000)+pa2Rjve>OAL8=uhC1Gn>Kqj`d4(tFr2>~@QF;bKY%MyiFjjbROPyhe`ih&@ZQ~&?~000003IGB?C;$MihJstUb|6GF#03IC0ZIVFX_>7HWQhi~TG2~b&?$%=uvOWjlFh52X+%PYLn&g=s!|0?MXv2B&|zzI000000A*22v9x4#02%-Q0YC`>KokHP0000DL=%-*)XdA<RU|KK&K(UaO=!@n%AlfvP$O+ovj6}A)>lISpy<+siUCG~+n5P+jTAMY3IK=-3L{~vF;U#)v?;y16|RDCNI?|T)SFXJPyiBX5)vj&CYVY_'
        b'fe9%PiIJ)3rcm_(C#q2)AeuCpNst88l{A{D(+FZ=FbbNKNJURfl=VFtO)?q~gH~p97b+zf+JSiJrd@53+DXWRk2YPz&@^L8q()jIZx|?(^_5;|N=-!BySrISGf@)~2#Ym1Gi{90@8`amB$_4rCKwDCjSQlOFh)g<uXbIa6t(oOzdt#fNwj5_OjML$w6eu&`i_#r_>K0qHt>)NSM4Z$;Z7kSlz%V?8c{wVAMy|PC?Cw9i1tG1L*_VP8hSqxC(mu>C^}sVkM}BQMj%C^j*)bsN)!Tr$kKhKJ}r3-xAHYIVY<0;2DZtPOcrBImR2(nDny!6sZA1qWW<U>(I#wU*(k!ut46IXOBA-Un_CEyVOtwfZIsxtO$9QQl5CT0qSiJQ8knhMv_>XcjV+bSS3uB7UEQo$!5NGB@7Zh1Olu?=SgoeNG&;_W*3HQ1(W^16*=$CN*(}O7BPb-cwI(S>nZt66sa&54bc-WqyN<Q0HrmAu=Hkkz+akbWCZ_Xj>8ocBN*}u%EK-1^Z!r1BMn725P?Ez)O<9nz$)vDTG=UaD6IYni3<MNHQZ2ILTz6>%lv8PJqOi1Pt*DbtgF+fB5;n<dSx|(i*=%1svNkk|m}Ejl8H;({qf<%>sIik}nv}&BO=CrhBN>*ZHLzvM>rD`HxQZH***3;WY>hT#NQ{~aO+`^)5B~QGofN25MN33VEI`XqsL{4GXsI=*(T!x$tp${WR!X9=J^H7K^gRqe?(-l~kp@H_l2By9hV3h51Ey6nj<MQz?~aS_N(jSHJV{lZHC+;vNk&?v;AE$N_Cp7hBUxg|mcaJHo$Z3Ny)c^S(NbYTk`<8SIhLldrrHW?E;417v%5{{>L|P>h+<-H0G_wV>FH=%+(XWxtPur@jLQVB@yI7i2W?IxT6D_=Q7p)5b=N5Mwz_-dy<U2n`t<td_36CFc@}7q+cc|4!5RcO?oT{dqgmK6Jmo;P#>+_r0KM2lh%~mv6p|5A5@-NYn-;DWwQ{v;BG|PXQW_&B*u@s-Hz?#<_FVFBTDPrP*$*Ux%%&T_*azL=Ck!+-Kzd<MJjwO%3Q_<*<Vs4c%zMBuuYJN4ic+cSO$ZZEde|feRC3B20V*VIBx%gNR?D)ez5BCkEn_OLdP@0_m9&9qKq(a{6{s$OF(STp0wn}=D)Tx79qrhZ5-Lry%G)L_qRpA2Y*^K7P&S|%&@#ODyvU@OOpH}5Q#6z_'
        b'B&M2zfKHTM0-oj4G|<$uHl;nCr5hEnD`06FWxcRxEX`XR`}^DO4`VV0v2BcK#-mdE>g=z+?5NCzgGIL1M6Ft}vsN;<%Nu7~GKv)!L#)<?Wo)Gtfg=>A0;v=!T3C=uQkG>xjU^P>RBer<sI+L;(zVr@7A7g1T1tr6vS@-WqS`D$s2YaGjkH**VN#aGwKA4#OMK)U%gYMwS7>&ER?P0^A{DTbu}sy5qSnc4OhUFbel^--XvGz>YhOEU%1srGrHd>~5iCtf5(k?!u?QdTbRXP1|J(3E(-S}y1b*OuzR&)DnOutnM1uWaueH%iG^f^?hu1K}hGRg;IS}AF%an>Xw7|&XRO5RiFR@E0q|r?KF^~!bCX}N1>uIldb=|vq<U|;@DJ6R64RtQi#S>X(kj{@Vtc$d~nB?M6Qzl{}4El8W<m;o8DOT|;_H}k_#OtmF&Dx~Mk<l_*=Ft4@T$hiJ5@sdg#0RW&yvoBDlf0{4aUE|Ck6gJq1wl|j5fh=#jg;nj*V1Fd+NBK*9{}1<Rv;oyNSK$o+G1-Jn=GuKaLy}MAxSe=MkXeh&^T(_AkT}TSp4q2?bA~hHFD}n39PBDV@Ryt$K-i7XOnd(D$>oQwwYQ5kxq12_0HZ=Rw=fTr50JJ4Pw-o(@j4+rL#7K9C?$Zj`Pjp_<=J+Kp8Wg<`LLYIO~IoSS51~F->8t3$&0f?rqzHXlg*lLV`#vijYWx!BkkvV7>hM&Ee7pp`v+|Q_Ich;0}h8mx*CQr+3xC<O~pfN2yTY_lKlaDwR3e((Dzr4Wg@+t4(I9HZo1CP?3(Crc*I3n-#W*HFCLaMXbv~TGrAQ!r4y1?2BNA+ht&rRvNaVts6)p)h4qvkd%ivEfzHyQDZ38s`1$AeBk==;(57p)E_(jd+R*>w=!5srLkCiu(6Rx{7RfWaeUHN6EOBJhK{ZRn?@L!l4(Op<O9=oJcF1dd?UQ_mX<0WQebu+bTtY&o4JbGwsN!;sr%8lBVw?TX&yUg46_j7*$N_5peUrHQmku8X<9HOplDi3LaLWYi73linzn4JMW|M9;`iApplLi|43M;+V*5ycpS`_n`tG!+-)!!tY!Ra8D3Z+|jmXq%&hI6z{`;X)5+?qa4Mh@zNu^4xp=VNsh?PD6m(8T$n8`(8f{aBON+i)1_`0P`*<?wmOl=s~_*{;!UEz$%cGMFCPt~Bj!K5fARc53@qES4sO0hxM'
        b'^i|M$#$+^&S@LJZ^RATBRrTGG9izu>VeiyxUa=@sN*>P1%^_@R#V0L&Ew|FWPhDaqP)Kx#Nx*N8IzJ?+X`yMdu!*YoosHSqRO}Z^lc#H1oVD}0O4xm3F0oQW0z{D{9%EEDncd}{BWw{4qb4FIN@^wPG9b@cLMWmNLXwxyH!b8DOHT6Sw5S>>U3WmSTSkFv3c}vp|J16(Q_rl!P(cA0k`(-Q(-m+;%@ZWb8W3j50z{fr(?UfP^=Y54N6|Wc-$-%k#}g3oS_s=g1Q;+|Vp^!JpZtUO9z~`|wuirYIG})vV6F+vAG=lL<Yuh@ZsJV;XyRhEYT6|u^XHE?D@FfvIwF-3F($CKmQ8A8VwM?V5)?_V8>9xbbEQw=azjL2{qpkP#gcr35_-vs7-%a<*sy5ZQEjO$wMMj3P`V7?^9BL(5i%F+?Vr*APtQNselYh*q9YJowG{<`V+jN8a^6g~kv}_pgT=Jg)l84q1<hW+;_*zh%NEA5Y||Ef_X<!Lv-xz0KAo3~8o8FVUv0T0qNp^&LdG_}OKXud+Qy=f&bM1yh9qS+P&GDEe0J$&3KG^9RZ2`*8(K_lY*uE}VG>hmnU)gCjBO%Yf5y3@qhi@LqAD!NuwuVuUtV^k*q|cX|7y8Oqgb^Rvlx^MV_W|J-n^>Y0Z2kp`f$k_G>Irx7G|KaDQq&@reuwkGHqm{kc!RqUA8%C8fe&qC1jy~II9Juqg%zu*_0YgSH-U$EKl)2?H*Yo%G$!y6|pNukx59hSt1l|D$J%!GiaqW+5ctOQKW$)(TK4~lxWeCjab_ilW5q3WZ0u<i)gg6+ARo#QDUM`?c0#7udZ`NETJt;dDkXw62GqKmK0kh8$x6wV#b3chQWK^`R7_uv53$?7>G!Q6DdfNW}_y8nn8)1EWw*BC_yBWKxB#|Xd)t$Q58kDDA8&ysM;$S*wseMR<;u?rVXf~goI?x5NvJoTcR0;p-Nf?fuNuK`<@4QNz<q;u8+=jSKaZv?UFT#VvVRNDGExN4mtIX@Cr%w1|jr^av-Tg);!wOXp=#sPOM}`Y%2iJsD|K*po*CC0#G&H3{WgsTbD5gH;vP6<=kY@%wioQOF-yyN>I-f6H?>d;p3I0p~lnL(F_GqQ4Fmb0MjkycT#MjvUgVMN;L^a5Ktw^e2x^Ng@{;|BDv1C_2vvp#xl_YL)(nExL(a?%eNT|m7s5ZYlG7Jldg!4DP|y='
        b'h8UrDUCx$fR+S={%?zZ#q9P#@nz3loZtf{GS*%53lvU@Qw}Ry_n{z<~qE)n*aqGSuBJ{>77AzG7RgjG+Lvo-D*PXp&qW^H6vu9!#r>u#~iXwVV<4qAIETPK_l}4x?CZ;$$N-Tm3u#z&ES~Cr>&pG~SS=2-nf(pD4@7poqNTF>C%EE3^Oh5yGt7$_;wjxs~%2>r4DYA+yA>+wY-u1m(&w9u@UzkJE(Ge(;N}fPz2DPHC8JRNFkswoS7Ko#0pMH3GENrA-9HR)aM)KLxvRhKN$`lzAVKotW)x_3|Wj3Q?*59X6jX_g3(TWN;<hq(QlqxmjmPDvEAx(u8P*f3E6k@Y&SkIFkHEPXRO;NU1VvYG=<(nuqE9=f+vu%mAWf~W}$&3~~GRf67!CfT)W3u--Rf%0T$cM7^ZMu<$G{S8*ATmOMDP+}wRt>aOsE7cu229ec$`r!DyH8nW1QST_Sj-2JhzubnfP9eB-09Oc-dk)O%{D5sLPjNuQJ5Lo6v#sa0-JY{=TR_;DJE)Gn=LfV%OtFXFhv2SL&@Om7$iCk3eqyc1d}ZY$uy~K)io@lGZfv`(`jZbrGm`VN)*WxGOePhqE4MPqGUxz!IYDE`PYgR+O}9EQLk0gF-EP0rCTCcMV6upQw2$gV+OIeisnm3tK)8AWWuWzqX5*EHp;-Fh^dt-H=CnvrO`CS4NuHq<6)(c+a1DD+973>bCX$foUTq|?cH%`#e*JR{5G6;(4{RaG=*v+HzAeBrdfbmNuYZzl$x@nDg&9u@~V^`*x?qDYRPEISH00AdEFaE#;P!swye!YJ3YJ0GK(!uAsa+VvF+#QmwVSbL~9(^OM15%1tOfB+{>>Lg&ho>-6kC0&RQ>PEiDk+WAzSlE@Md(l~kmIZIKZYp)Ale1ma%vu^%_DQ&TUe((%1ps!*bmk&}31gpf_PHW?~{SFAa{r7C)nP~4H8x}lu`;IT}jED+o<kr-tbE=yq@142Zy0>-kD0nn5fEX75EDu}Ty@}l{28y>Ri7qGc1+epiWyA7IQg$?2&U@0volScEmI_&O@V~v<6<_!6hMiCbJ?b$6E3R@5&h{h-^A9jPbcb)H6#Afr%(KNk7j9`keHjt@I%<FjX7L5w%^X1*z>Ti35(io!+t5ae^80=*Ab(-~8BskD*=32xFv9j7LT(WASg_b}X+N@7-fv;0k=wyNvVjB_$L6lJvhd5?h_`3_z'
        b'FC{7BYD`;VxT$u^dv)Q%k0DT<uM3+k8tDX5<$-(1Va9SS6)@M1X(3ry4Via%>8F=YS<|%S4Y??a+NPUyym&sfGDw0*884Vp@4h)Kp3>=j)c73ZPlt3Jj6ABAmgAB+%Yo}LIA|QVO_V6Of_W5lo?(sGnKwHZ3n{69i=!mw%XyX_I3`oGbmh8m+l54@d1mR`q(yF>)0qvG$X~_PJgA_>OzWbdY$Kv;rt0BU*SwgITfK#jM0nL}4ZN#ll+2VD#$Aefy<wu(LiW+Jg)HJOvP41^B&-cXS+dgGTp7fz8BBG{VUiI*a*4Q5Q8}W3W@cwL;6&OZ096zuoCGXgGv}Gop0+P4%Ax88fuJH(HQ2+<ZZkH3gBsZ42pR4yFs%^9oZXT`G*foEIy&BSh+si5Ow$ttZR?zoA0}}Wd5R*ob#P217D+l}GVRfBSxvenD3K<KI_Pt7$y*6&AcXGZ^I~saao(lVl4YdYOJde$W|^9rhf}pij*#g}6be+Knv#_&mSHFof`vL0Nk-ddjM1A(h*L-<Drn7Alqkd)+Qbo2Y;A3#ts2NJO|=0`qh&E!O516TA!>>?Gk6z`+m^njuQK!+@Q&cdvrDyr+QC4En#UJxcx?1lE`vy3A*4wrs#T;K5r#$~wtCPM99WR0#DSqqK@6=iRM2^sbmvuwC8e1$fmCTk3I))DEi3br7oK;mST%HXa)*i#kxU&Cl)(g)c_Y#t3e`19NY$Y*Zx4<Q*KQ19up<#O4Z`6?qG<;sw@lasbL)6@VA~<A;;6%87>d?*Kx|PHTGd$)pz%bu6b`J=wy`{!*{n?(Xs&M(W#<jDndG-@tkgiMmXS3nsiF-wxwmcI84ZU%89~A%BufD^6ji+IinbSGr!_t9Wh!j}<7(ttB{l%rqbpMy#gj>DP_~3wt&3R2Gf-OJ9!m2hsub7m?FrFdc1bFUs4dpTYdj2Wg`Rde8LsWPH>jh?;?_uzQs+S$*xD;rHq}YCi6Kx9(1tNdoU%+$9=6UQ$e{>SR?)mw@4k61b?Qt>u}TD#%2phPyyqsZ(XB)kO6cdY5Qu43C8bd*Kq*QTq9maflSpf7O|~l3TB5N~TN_|)ETd{j+FNR3f|5jH5@Jgu2&5nZ=QwMnsZKLfGz;KJIPzk5k~&X3=ZPaiJ)HT@EY@0*w9hQ|ZI3e+n`+FY7R0YDj+R)MxvO!sShU(<r*}0`LG#ynrtaLDTFVnDiM2(Y'
        b'Ik|3DJ=Svz3KG1^xLO6W(oL1CCABnGl1a42$Vn<uO(v8oO)-{JC{mG=TV73aW=v{kp)^}+5kO{o6HGE5L7AiqiU`p(FlLk!MI^R++g(L2TDob94A_XsW@40*(<7U*fT#^7iVdnWR!cTu%uz@fvc!suM%Fc6tCfpTG?O5V`tImTm_cb87^>B>wiU6On=3M~r3j@opbJ7EetQbN0#Je_ASDWi#qkeK8#p8?T^iWhB#N|JHBqB&kSVs<d1gAsDvHS~6KO4|HI1znqgAo3jFn{6jI7L-Bw||>tt!w`j6}f&F?8nzW*w$XjGz~eV3?RV9p%8M3yx7$$r5e<SE=UY)LT-r&8$|4q_XaDVpV|=sgoqe45cj0)b8x9q%xMorrOxr(Wt;)^RZ3kohh<~6m3Q}UD=JhSj!V-YDuV}k0seu);lD-T*tpv%7vCmj0;s8V{2Y5MO@lVNSaFZb1@BVwI&U`>$cKTX)y>WfNf&XSPCtA*6BkjGEieknD@FW*3qEb7}%uJB-m20)U87^->zoe2&lM((gi4#fE1%cTN+B#)S`?l8n7j@u`P<qFg=ELv7TFXvXNvqXLx4Lbzo-enJX5VXk{3=pbFmma&HW0x0{YB8S*hK6J=+M2frtGb{@k`p7qN)E~_V8vUOR`oJ6t=uE}YdoM&yfbQfm~!IM#t^ll_MO}2HZ1x=$nG|a>jQ)Z@;rlWPLb}(p+F-<fHGf|0BfC;9WAczW8fH>?^97JG4#O{(}o&#ySV?<V`x1B69iRRgGL`g|OU~@*<5PixZV1;ZbVOk<up7(2NYbUDbEo-?ZooRH135==M!fa;b-AP*MZe7GWqh^npy2WUVESR>|qT0;BMynb`+WFhHwo;{w4Hy-Kyv&Hmqz`=4;rHqtA`(GVFVC1XYpNZL4AFz*JaE(s(e<3VXuM%nSfVp5o0bC9r2!QfNRr0yj@OAGp*==IipVsf=XOnxgE@zLxG!3|Pk%h|DU8x9M57ue7HEw!&65$Y9jHwWk+E53$kK!@B{5C3V!|O9ts5G}qY)LcV@AfKY-2{)izO+dNwa9i+BU3ZX`~X0R7w<!x6dGALLgcYs#;PYrBE39u~t2I4vv=loVHn7no%Wc18o{*dY#yfMoVbdt#)l!<9fG^9Q;+{OHx}J##3Z~tluohS)8+m_qQhOV%X53ZDxqT7Me|hJC3+X&QP>aSu#yPY0;#4Oy}Fr0p~96'
        b'q@`SUE?Wg)OB+*RYiw2tVNERBLljFhtaTDeaz`t>v1v0Q+Q?KuERuH5I>oL{jcBZmbkYn{U7|EAyj?S#jjs_~OtfnlO<de2v09C;cIDf52_c9vlwH?J5xb<bXu%{#u}N&Kk#Nd#uF)}&q@?B+jTV%#1k-9Z#x1ClfYk`lh*C8XOhMh;7E8A_qih>u*InefOoj+bXr!2p1Sm{0ig!D*DH<tD&1jxHCO1vxCQ5jiq)QY=fu%ISM!dUlEEw4uC@O+tmx0;RkOr-gjTr3?x}c`jc{Q$}+bV;y#jwp{D1~AgkRL3Nwx+R7kZmH?s@k?1($<E?%VJi^R?uwLW+=v{VNIJ;YT1fmSjx??R&A)%X3aq?+9PEa)olc}DQpz^sTJl(y;v=jTT({VTUJrBjI7421!Gpl1kEZVMGYW%IXh{I5o)^K6@jvtV4<nD*-d?m`Fxk_r0uVhQ6?=`F;=X_8n@NASj|9Cmy>8((7GeLb5C|UA-f5Nkc692T2YXU#e}5VNYM<D2`Jl98r2n0*iK!kWYE(wq=eF1Wg59|No1oJlSsM~rO;DFJt&5WAc%_b%!uADTJxm0RJDwfD-fFo)V2+ZTMepN7Fm1UVOSJ;v)eb8ZKxF~q*N&LeDkEHnh2SY^*R!e8cJGLkfYHWPL#4*`QJXyiuY)u_n=PIQmux>HbUBqVNGqRwAvd4_D9YU9VtY4kP~TcLNQP@g9Z#EKr}kG1MeyCgD0Ck3He@H?55OM(+ihTw39JLB{F1LF_Q@?XcWma6jUpWn_)DO1uRKLBrzh)p+F~G&k~U;32FsB(__!B_ET0>6rxh84NVk7AatN&VTgf;dgSSeik1!As)(q3u-w&jv82Imq^%WVme|x`B8=6rC6ii;k+QJVGvsZZV`|tdHdbb8F{@){t(A&NM3p?TQ)28!(Gz5q%HnKlBuyogTWeS`6p)Joq@oCpv|c7{&sT{KoWqka<lSo7Ds04!nUq#Nwqtgh$y%6}Bw?s&4Y8_N*rwG~vw7DBqe+SxO(ef|*9{YYJ-zd(O6k*=XY99PLN=6#=jU(Ny^0FZWFu&bjf$gDt7=%*M%bYw#YqLRv{h)xZMGz4(zS|h63Mo#C@rB|RM}EnAvOfIs=-@fS(=JwH8PB>%+;}LY{aI>WQ^EWgo>1r19^v3oPBPSV-XBRHVW9QZDVRnZD`h)$y~-aEp;>{Y5R9%m5W}kXsZ-tQ5emn'
        b'7|<bF+N?%aH4PHBss$?%VKPOwHLRO$t5$5SCSsV|WoA&5EY{hYlGL(gYj0-_2=lusEtSsWQ7x*42|Shl<-A{|x@{ICY?f(@NwqALiK7c9$tAR#R7TN=)njck)vQ`JHc&RJ)whjaD&NA~BBG5HY-&+YR@|;y>IP<_#8!$eY;9<(WJ?yOcH8N^iIUWmWJ;`qP?AhjdEC+|O4^vD=Iq$oDB7heiXhQ8k-l3x$ud~9*=bQx2Fxhdl(cN7(T$mASj7cByIr;KT@<3BF?8l+v5{$&393G%%rR2Tgh&+9#GN6aHbTXzNkFKt8*1i)sV1syQMZobjfop~YsZzeiCHnElAd=ANvmErWky*{29ab0!X4eQu~n>LHIk&(Dq)jjMrpMg(W;A9TD6j^WwA@JD_V_;H!T+{rii0f44ZnRl+)gIl)dhvfmtC;qikxk5T+KA#;7w2l=Gc5k}^VA3QK0D!D1}b8Aha1i6B}L&eREr1)<Wq@?rrzZAOimkrNj4ofhFjUCu*eQ@F|<DW&P8K-3*~F%fv%vc%btqehlwNf9*Ew65;%#pI71>@)->rG>VMn@Osut!+ldwP?sg2*zYI*+PN})f8B?l%%bVCRPo#25Jh~?8ByJP;IHTQz;<R8%j15+hDdzHnxJ)tY)k-iD_)xG=`w8QK*q=mA0WRwql#=aLmB05fZfcMj=%xQbe0p!4@{+D|Ks8t8N>gZCtULG_YSjzI(5KzUvt^qZMr$EvhfK#cvqTt#+$iM8O#~qD`c#n%GrrfqKfTw2h*+mMogBlCo=Lip8`=izTvo-uc^QV5CbZqO%%ds13BzmZ-0(T+{_pP$IpsIziGRP#$fsi<9%`mzb6?R8nH2Z3d!=5Jl$G1z4Xsh8si2I=hVJt<-~<rKXfph4c8ic>4IU`S9NRcJ&){iXzdATl_7|QIWEyvRav8p_q-6WUYe~B->H55>l|j#@fV1w3Jzhl_sznqOBU%(QH_(n_4oNBBDvQP%ARAs8(tSvV|FxX02N#sHBOd_Q-s)5kwC|w#l+$QK2b_&^khz4G*akNtIbFZ!S$G2c5+}?T1=5^EGsd^6PS@n8w;QG>EZMCW{hZ9NsFpZRMR#<~XqtMfhD-d);T#A%^8xt*Y2r%qUHzc9_T{#&L;uQRY`!MY4TkUbs6{*#_fwPVFtX$H$x~6sXV?OobJA+g}@gHR_DaLQ%1VOqLoVk~CmxF^Ps{'
        b'392m>qde`>wINFPXf!5(p%AJ>p334VlW2n@#@%0j_OCXKSxKV_AXwIZ{ddE*`(7&XNk^;eAu9>ciXDuHY&!-LX_p=$@Q~>YBE|xeb%RUSz7qN@@sqdqVk?2lRMJhO$?-^@G6{^xVdbUB;eBwk&t8=o-tvYGi^hP)kItiLOIj*Ll077;6RTI^)&bo&l+(hk9NjKk^t{bS%d4Y*#nVtqMHd+?Q68|ueh@yx_&#qs?oWi+qN(nSGj58WZsfUjj98AgAG=tz2i2xY5AHDue$S3LqxY~wMAXO+>I<0xy>m8${C_NseylY6MRZ2aG(Q*g$%?0iDn6Ss)BNzJ44Bp`|6R~bMW5etiL*w`q(EQZ9SKRh_ufN8<l;cDEiL)m)~jT;asAug$GqhAfuYB@BZ`!nkuPrC(;=cRoheRy?=@=hn8Bi2M%pY}V%Vk_z?w^TVxx0WGQ~upu2(2amo^20AhMuTSL%|lR<_jJC`D<x-FE3HQ6&{784^X3(2^^h&6`s)sL4b~%(#<4m#hG5j5?TvyRQE|dFN6qYB_F{z%&wN25m;v6$(;J(jt>p5=4|k-fq;DDp1&LseJCF*jPgwSc7}rL?+u5W(gAtGcY95Q6^EOBUnh)VJa+EO5bhBG6LRv)#eDzMk_wLx*ELLilSHwD4{Cz87p=>wwT1TPp5tL^()2{h@hlJB+6dx#x(Tk_h+$&CR!T7MsB{Y-V8`UG(|EqOCm%GqM{;Z#3+i$*vreV$(a(HD=<Z~MW$g0v7#ddjD<}mlp4meLS!{bG%%n_Q6(}W+QJf=OZ_ep8)5@AV@;Y;QKXi$0c@WerHD%zsbZu}YRp+e64X(s)wS{4hK*v1N{ad1Yeh3!jAn^siY+p=gqcR(vPVMZ283x!2qSEf2}LxCglS&&#fliQwAxc;>MH6Bmq|ioF{F^%#>R}(CJa#6!j@|m1kxs9DA6pYWQ-~{r6kHp6jja{BK!O8UmJQ7{hGejcmlV_-<~_UMG`EsZ4{v?GRZW{F_LY~x9#VP#U&a>gKEr@G?}9+F{43iVvJ&my6tX41QbaGB@3f#4ueZB%hM7{Z4@yYQc;;DX-goO+9MH4L=}>f2oh$L(YNBbnXID(ymh1+P-Zq!gs9S+6f+V^VxglG1eqa9ER>p(MGc}O12kx$(<u`#tFEVN?Yk6dQ~=NrRHTqlH5D3m&QE>aAk%uQrL>POsN1C`!Z6l0z?R+I'
        b'CZlB5OlXKo*wsX82$MyuQW6LVnh2;9rF5B-Ld;~5L}1CD_pcfn?!EKRF6TLNvr80f6A)r|U6dngj_$)59O`B$N*Ro%ZHCyiNi0c3AY()^noA-G$x#%Ipfsi^F`|$xNwlJB2(hvhP*oCRu7O)@v|^doeOmGrMzX!SyCE`SBxX%!Z+pBQEu=spCMBCB2%@Bz*dj3!-Zjq{u58F8m~)LN)HJmkG-8UQMUz6rQ^c;CQKX>?K&5CJR?jSahmx9GZSAn=DUq#PAzNTEqZNt`uiQFiDO2YiZj|1`#C%Q+-gfFRh~-yHRg7AIQS(-4q9#bTcVkp*5_PQ^Ok`A&B%3DI#ci=`W+#iFmdj|<Gby5Ii7ZPRHni1bjHb<kLL<!P5}AuN1$j4Q*`Z0a$)jT$M4`E=;WSfb$)*&xM1nTKlSwqHYLhlX5lblynq-q%R3ykDCT0R)jD}MrG)NUKBT16XnkD0QGDyslOo&kt2_Z@uOlqdvGL#gg#zbhKgeJs|GZ0MMYZk<q1s-<@0H)1sZN4hGtZFFKXPsQw)+)qRiyEUzu>@$*wvB9ULQ5kQlOkm>#@iOl7-ba23YNsOTWZFLuxK*`46Id2Vr8*V_qEMJ%HBF+ib$Z<MG=f_meNTOfJhaJ#y7okXpO97G=kM(O|qLMie+L<X%lTxYhtl&Xw_pH(QIhelUo=yiJGyZ*$UXPh{>Z>8j3Yhqi9OT*s5u?%V@H-F+z=$%#n*(TAO0AQEO6TYZk0l#6xVMTC-xBn-aw}X3939mA2ZOYRba0fUSY#4bisMnM~S@DA-ypq^X;2Q5q6vtZNh++6!-5<jZ8X+DgY;Vbf-#6wFYqwx-k>Mg=y~#cj5%rm|{S+hVe4j26XgYicpEOxUffWm5?@%Gs5*qMxp|?36Sqsw^e2TTxbvNfy|(5o*RYMT2D4O^tx9XrkIp8Y;1BHDuV@u^VlYDm4)aw3xP%Dx*+IvRbrbT1!PmlT%`ul3_tx7_3&H3KXDFriGxT8dPZ(M#i<ODlJ<;Nm$!aRwRpPjf-s>ug>a%z396Nwo2L~Wj0o}#cX5>6=^9#ia{b!L@8lPB}+^iwvnq^*ork3qO58*qK!t{5;aA(3q@K>6a>w!Wo;WsHbressSS{t5hy7ZYC$LyO(H9Z*3wrln#r_lQKLn&GEmgBR%1X|k}&}qQi4rLH9<y;7>j8tDkfBIsiGuQY!)n5ES519W@{lq'
        b'P*H0$2C_hw4N<mCYB8kPv0}7TZ9%kSTNs05M%bvvwlzt$79`m=gCPVMf+UF5WYk(UnXOEWnxNQ{w$Na)wn(WNw1xsSC8VQiFlfY-%~V>AvRh#ywpKD(f{m4$#1=J0jcSb<MKz?hOD2<JQIe#hD%c7YnzFXk3c+h*OKK>^v8@Kh46#O}ny^x`N;6i)FjWgp87mdAZH=`>Q3Y&MY%67BWiptfP^vAG*(S<MVv}Swi*07o)}@<MH3b7!*_llnQLJi-Dxk*JgqW?XEo`GnnOGH+*lOE0Rsz(RQxB2W0VcIkwlx~Dw#JKNM%Xoq#cWZkH5+4S**2)!TPn7RwQPvkEZQq$5wc$vu3Hsov|6!RH6@BdOeUCUrk2J7QAKGsi3yTHfh-hJBP|w<Sk{V5851R2X(=t5YH2Yo8%D(u8Ja06lBSSLYDhAMWm70(K#0m^DJ`thQJ5{TrD&^F<8CukN`g(3Xxn1Ntd=auR@r;UEIRgiOWDfUjaZh8V`8!-B5g)wB%>uvNu^pwCYn+*H86`xiM1t>OfxB?NuW}cM42?AmS(M#ZL4CaH4?!?V^OxXMzu*;)NGiR!C9rUgK9BY+fzxiC<SesD6Gt;&8kK%6`-}MHluAu)LUW=M#@%WR?VfESjA+p)v(kuwgRa|GO*Ytvt?{4wObXmTF7mpv9Y3!jbj><1)(CwqK#TMBD7FZv=-E93Mj-{DlxVMgrdx}MX0KcY*whn77bKtjiXf?6-?EXmfH%<iG>>yV@bBjv|}2G#?c!_)+$W}Qdr2#OvOZ+Hi+7cRy7zcqZ%tE7`Ba3jkHCr7B;|aY?{H0krf7nEk>}FilVkF7G{f4v{>3Gj76%7u^NkL*fx_`(NSY!VU1C38pg@0HnAXLNs?NK)EOB`sG=c?33nM2ifC#&#x}HSD?&8b4F)SvL>eHmZ9y3|QA%w^QCoB~cf4adXI__xYTE&&Qh{gz;z0^WQ5q3XBgms_#EE9DWK%M$Ccs#{YUYd@xmPAbL!@-aW1FXADMBR!OG?ziSlYJCNMS~7-rE!!<rdhZYZ}pNsuW7|CHdpbyvl_4g)4me^r?BN3t(NHY37w3lwS3*vC9T6W}){to^vp*f{kJk2!&}HP@zhEmX|shR>G)f&#pJO$?~o2bmeQuicLnWFxHC_md%>cl1U{Et0f>=HWh3m%vITKwKh<#Y6z6mMJoKkqJd~dIs-{mGz}JmW8ye_'
        b'?X@~hcF7PFwsE3?mKtSP8P&uVVj4150Pf^Ee9!Jk74-C&f{$$l4}SL`dr<b%DM_2s#5-a?1Fo8LBEu%Mf~#zAqa};1;&C;PH#FH(F!AWD<l-VF-jynPwa3!sG2xX4Q>LL*8I9jC))$nHS;8@q1cfO`Ev1T|wxNX+O#Pp3K*3;ui1*9)Mb<GDQZxJd!x-vNSU%q&{Qh(QKYiq5@qdi|q}cY5Dylyyejj&5rpz=-Mj533*IwW2&ow4AGE-8Lrp%#94ZUCAo3hF);N7NZsZ1)FY4S&Oqg`btX7i3(QkE?$7^XCgno6lLN@$U2SxCV}0;DY3DJDgvv9lz}MM8;DNH)b{(<P0KMF!EfMr@lxX-L{c*qM~GDhU%3$rxnJvFBZfE4HGdDvDtunN*^rkZQt=7L3zv5gSG}F|=)IVVXq(6a<*987Q%nMk_&})XfzYAeES#5wWPov5GLJqZTcos=wP;N=lTnX=NIe#bX(LcDe>)V%daaWhD2mXwybTrkRiwk`SSm%p}xku~Je@tceqK)yx73O$MZBW-=`q&PXgljBLv_iG-3SDrJoo7=+A7(rnCZDH4DZq6JBJc4T~-<*}nts~RdXwxewuXxO$iSS^w%Vi1NvtsXj?1u&VAnV5+rL`I1+nH=l8fr1cLC2O}a%ThwAhKm`AYBd@*(W2WxTUgezR)hkT5zq#ZWttJ9Eixp4O(JBORHj0LHZ4ZANwO(|N|mOx7Oasaq+*3;s~AnJ8X_XGw9EuqD;U<rqAJ+YM%pq-MUus=MYRQFq{Aqz)w5|NOAMyen<-hVFl|k$*%s8(8Z}}zEgA|o#A+>Q+Qdjr6IiHAL9A;?Mzm_h7D!@i6eY1^Op{h-*(mj@=Bw4YMoCSqV`?JCi(cy4C9tElBWYD$v&<u*QRyk5XjX+p`MiMZ$Pn0)Oau&jW-t+%Y=;i1F%CUFDJ5x~V5Ja$PPzMHin&4}Vle|Ul-^TZ(ncyR6^SYeD6vtoShQk;OvM-5a<Ll7NvvyAB(YV-%0A>Y3lzYVlt-2t2AY8=bsHun7z-D_%`hKhuALIQJ#C(lFKnOcVE-*aPsjhQW<TG>3`F}Yy6(v*{<`P+bW)lA7P}RJ5lV<8Q=N#w&@#{Ks`_huU*Z21^wwrA1w|&Pf}>j&jT+nMc7UwYSge^oOMfc78W7jo`0%e=h<aKmh$3kULD2k9d6y8SAxY5a0DtDu6-vG92mUqg'
        b'{^ipRnnWQL7R;-&_azRS+-Q;^i6>$AeRh0<<Db9Ro@pdWDNIv0s_CI;O3V2|pO(KLnnO5W#uQLd79uO^kcEmz)v7E%`Auf~U%%B3*XB{Im+STBa2fU1WDb5WxQC&s;!F}^PX-;JsH|8%79Js4JHGi0SI4G({LBS{%}GRuX<38qn}MvvS!qR@VuBh^)TWc}MyEjJq6mB4nNpdl8!4g+M2#jkj54K`G=Up3u_h9TX)>fs8%h*3Ml{5gkt{{C4U{Ae8ca3KU7I{^4{VTCDMsB1%rO*DQ1zt9YBfbtV$)5Qvl=NZXsRk<w1tyGVo268Mvb)<v9eKSQ6*zh85F8viyDon)NC43lAAHMi)9qr*sB=WvTGYrin7^LTD1#8g)l2tz-=384O9g}Od`=JD`{pDDy?iQ7PB#}Xsrn|Qqsn;7Q{hVN|KgH6^h2xp_-amL`qd>>$^9e_<tXr@};kx-@TVDh|^@zsWu5UYR##bkX0E>(ru(Q7}kgl0YPbK4YV;p6fuetN(xeii4<hYWj0Mrxvr*UhBTThO3g%AH4zrYqimZ=QdEhG$dML}Vu%u=w96YCC5SB+F>GTND73)KB$jBAEfOXeY-2+fqR3ey$c15(6qz)Ul9aMaMWRiMCd4Ebh{&>KHiT&`VvP}2%W5`S+aih$5=@#j8$wz#(U#DgQkaTjDY0uN!!?C0RU0K@N=+FxQH>h~ux1l6tdbdOX)Hx-Nm~f8%FNU@tX67Cgtcw8ZL)&~tkhApB{o8~HlmiukkO4zwn#Mwt+vY5K-$=auqtg;RkZ_RG#Wu$8H%m8P-<*7q-`R$TM}%Pn$()rv_*>16+vprwHq3SYF5ozt7^ukV<Iz3*wIC?6l9qt8&RzmqiusxTNVvtGPcGFLd@2X)+!BJO;NVi#8FgM*r2R!teD#vt)micRw~i0ZHczZt+r6urZr-;m@#7879zFuxv1RQHtD7)H42ncw%RRP3c><0D5sFW5lV4W1W**Iu5N7>N$*v-X*AXXiyKi!3{haAl$K^p*x50(*g&O88)mj-n?;J*LuyvSZ6?O9T`?HOq}WMVm~7dxY+A~;ptXXwA`zyP1-1<XP)kK3jWx7Xp15jFVu-Y{tp+l(r4wdUf~^~CXi|_ukyI#V4qfnZrAT7Ct#Hw7n#M?qEQXnsX)8hzl!m0N5*B1SPsPPD6w|<0tS3WF=*g-IDLvx{kouk~CRl`WMUn2z'
        b'RY82VV<;xFe=_{i!>;A}z3CsnT#XotkDb;wBYKSiNKjHtHp`(YXjqVZM?NO$^~~t=xlBmPD<3<gk~9_zC+S@(OldYL=T&yvK~PN635`tHjT#6GL~R6EEK#kJ+DmOPv8b(COo$bWN@$d#u$37tkJG7&HpNjI#8Im>jAd-uTS#hP*;=(5X*6wPNgCM__q!VzS(_^eidIbnQzeR%Ce=(fv|AX+!jh>ecFRNY?!(X(64GC9kA6O(^v76+`p6iA<`ehWqLLv}KCCqb`ug8Kx3ArV{V}Ct5|);c_p*&GL{&bE@7Q31kGuyGOES^4*Ur~v8BM67OY^v_Swe*0$GyCf>fLx9YDqM$qU-y34tqG3Y>ZL|oS^kW#vF+cgD5DgSQUq_`hniGE8=<8Fe0b;(O*eeuoz|<6I6|*izy#U`rahrFC(pYZPNSfIx5J@%4|iksHnx0Y*pi33i5o9yKMPvd|N7lwo_;MoVL+4ie`~bpE=1C2kZIoBnYE18xW;^*KtIL?sF8Mi%OKgJ27s@*N^$v`tPI-k^5K`K@k(~f$SvD>$xdE%SEiiY+}$`8Ic*Vkxiv0(S(%BDP+=9DGZquR*;HhwJg+SHKi1aRg8>+jZslzX|z#Lgpg{JV;e0t!B%arrmLh$Y@<*_SlVP1nuaNDsJ1pr#A{(??A$OZb_5L%+I~57jS>M$fljrOuR7g~YR18-AsS&wfvr+4t2U;hhDo5e^DhLnu>(`tT_(nwzMY{HU%PcfNYhfjF7>Oj!fFvfEuxy4ElH9R)WKA&QK+nHMXf0n5>*)3HjGx1O{;7X0=8sCtca6Ewvvow(K2adsZEnwHLO(zHY$s4me`|e8mVYn#E7??<WmKd0ZgJw#h6wxiyLCw6|Dq8jg1z9Wf?Y%%_h-}lCid`ZJ42yB-yQOD`Q%Uv|ARDBUChlL~T%&MQoI6BSn(c8rC)<HjI(6RLM0^tTLF%8nX%llC6O&XiD1Iv}|mf6e*ad4O?R<+bG$5xRF_#R>fs)lvaq%t8J-`vb8?#wr2|xD5DCJn{BA0QL>q~rol}^Wg9U-%EfHkP-|mt79(r?HrtSu6lko3f`C9!6i`wI-QGMuopp;`tz58T$%;_=ZfslL?BC%!#>uHuH3~CPTV|%(s};8VBcUTGYBfaIY%1GmRc#VAr@eM#R-%b3X5Zpn%!))P4JL|<T8*@8Sk<-V9Gfj}jw}_mR>f!P91?tt'
        b'u;;A$P5)c#+3R&+sxeVSV=<;w2u#$Gp(rLLMkKb1+AL}+#bXUcHrlXLWo=BB#F-d0W+9|XVksIBrBx+SXxQ3~wHl<2jTJ^QQ4kud2C-_4ZEGdA0IXY4wxq0RirCT?t1fm9u*w-*B>}cTiGuscJr6?D5fTU~zSM>zJ?K$#ktneFL#-&pJ?@P9c<{wCh^EbBd);bfiYhgWHWZ~vs2MhEDO8R8cH&wjq74Cz1s}a7V19qvC>-C6DqoDiL_TG3!c;*?{Yj;uk&cJ&+LKZ&(Hl~{?b}k!$w3m0ERjFYa`Vo&jj$sCx-x{?L(UBTBSj@eepvYJ5kurkt7$|yGR~Sm>ACl2z9m6oq*tFj6f;EOW%{L0RMRObYCoOYMHJ}deodVTv1Eys*}r+WX0XzYhDJ6lQo>uil8igLA|^;A)H0K3p&6()kqZ7LcA1U;zrOI&XelBSTSXYQvYIs(DmF;Agr-r8RBX!@OC}rs_O7B>*+WUK8Z{J=ERCcn%&nM&6&lo<)KOT`Vxo<b#?=}`i(=amlVe4bSz8p!%SJ0=r9nj+%2Bc<5hfI}My6XOm}^+AMU!N$8q`}R!K!00MFzBN2xziYZ4_jv+SV&r+XAqr%UDwyv9)Hbtk%d|CA2MMYc@f#pxPpmjaD^{wX}v1+f6BzVUTT1vTHyZ(yMJuTFjD+)s}^$R?!-*K^mi57_F$SSWUG>L}O8+qZ?}hv~8_m+YwQ>kG9kEgTk6GkLS4rVihPUJ)2YYyHrs|gi~fDr44A7YKsXJY*|Hrmgvc)X%lQ9(J*bI*xEKW$tDXaqgfdmil&rXGgu@xsDzBfnV8ZfM8&lmQUy%bHCou(+Z$BWS`1K-ynkM9td_+z+Kog>s~W2jWXX#p@w$i-W-zI?OvFk7{JUa{41m#)iHv3}MQdVA8ksWE6-Fp&wk+56+g002O_D<~X*NxKRoa0luxMjH(yhi#3whmG$zm|Y6S~|BKl$6R5@neqB5M>PNf8OOXxkMU1f<4Ik}XB5H6^xbVufN>k)>uPMuZ|?TSZt|8%9GL5lJDp@!g`sG$n}9oA2uX&*$gG8yaDxqW!z679^7<D29ZRC6r|fENMgbZj~mmX&3X`ty^X+5^S`|57UvEVJ3*OK^mhKh^r)Inr0Y^NM<(Fk!%|UWY{S!6jcdeq{5h~MJX&MO-(jyDAtP_l+ju=WZ2cBq&2A96^&aFCa8lYWY#vu(rnGF'
        b'M$iyzT7xqvp^D1eWhi`%<ieDK#K9=7D1i|W59pmTwxta!NJXJ2x4n+jT3ZOltPySFl59q-mWvi?QbynJ`t!;n#!*6uqgcY3g{6s9YNKtSq}tJpX%R||^)~4YO^Ak8f2Fq-N^O6>xuT(D*d`V#UmTdyqbyVP+mdNR1rSKHL=!a42K_k&q{Jje5eSA&NMw>^p^f_Mwq!y=StCThUAUHB%IPUJjV3Gfxun`JrMY82^YgDDl0_6-WwJt|#=*5E8bub0FqJb#EKxF5np<R~$XP9sW{EZ^(W162S}L(tiouF4qXi|l8Cu5MBwHCZV^L_>#fuiyYZg(JVrXqevnn+v%3`RX+AX6p+a_U5qb7+qX=c)dq^U|~v8@a5w&dF^Y?@G_lO>xpneTEfizdS~Q%hh$DJ2xhum4+a7^N(hR7(nt1yf3rNV1z6N+~wPn-R8?XshJ9l@cj_I}tN1#s6CA0FnbyW?SiSqOp?3F;qcVsS^L4#38X!jcC}`HL<9+(X~;wni~GPxV9xWFh-#w6B>e)NYQPJ2{ASUOxZM%u#!<0EQCcRq=f+zMr6?nSx8D!B@MDvMX0E@z*{A%113U3C`zMQD9|L>(vv1ESM1&Uxu}^$k+h>^shWw2nkJ?(n6h9qmD!<#DU6kf(I(VtgA+9xKacg*<o*74kkOM-sfi^kGMZ*38A8%AvRX1#k||9#81uJe&=?~!L=t(`(9M1?Jl&;GMzIt{5;FwM)Qqm~HkqcARE;tl`tFc6Xi99Engc2(8ZUcXB`P<)x+qgIrih@MM6e|qe;v_E7}0@Dsg)RtQJ=266H-ErvjY~8&s=gHaU>|*+nKj@#JjG@jHRG6A&zn*VTpvuCK5s-NXQ})B87!XG0swBG!q1om@-J2w>GV36t*Ws(|_|CG`J)ni77#oOt8&KX)P?O{F`*GF(}PWgA?XlX>_$s_TBBzzdx^Q>%(+}i4~g}4NmKFWsEzubU`#C3u!4rOc{|-%!zLldQ*VXh3{z=m%=(zh8AVBMp=v)+Zqs=npDK4VWt1Z-Hf87#m<=ot&gj8T2{r8Z9C^@Cf`#Y!#taGZCKLFSxlz0QxQwN^1LLVjVl?3N}ip4vT81{*ZY?vbO)z{2h(@ATcVgM^~)w^CF`jn8X}`iV7hComgoKJreYZpiy<`3rJ#)hH5jjZT~V=7Uwzife2$9LEobWU=dTLg1gVd6$$!~2F;GcKEc(=~'
        b'Iv{f0{(Ej{nwd6HhOC*Al|{2mQJ{>-i7ETLB$&6`ZFW-s?b<^!14(4kXa3ugB{73&_P_f6ZoR#kfL89;Y;3U1T4O~dqXH;ctwk8LG?cc?K~Q4YC=68*Y+7V&mo;?KEmKz3rb9)xC|0uAkxOW3rrKnhW@)xEFjSixCMs$yn#fu$_~|cc%VOFK6EzsyDQjCYMQlkBP{jg~v2AF<Gg@p?T2Zp`u2gFpEL$m*r7~n5*c7BzmTHD-TBJ$<p$Lg3HgxFHG$}#khd_2Rr|~PH;zIs%JqHn_96;kn&_Nn88k2tg+TUGtUiW08NCAc~_TEcd%TYm~^><*}DZz=bhF43Bd)zfZ`_3lvv=r!+3fk66jV@TElnXY@w9##Vsv23WV#Z4?EVB`sWSa<M8Y*lgD8y*Bq-3I6Q5gymN(i!{=WSgX9(KI*grKM6%yP()X*+ErxffK`Qq-iLyNs>m&n9_WBn7q`ZxwS=+Y+f3#z{qKY)TVk*<_I|Xi1>R$}C!@RI3qdR>B?J(UlV>mdLxiETb~@$~2gz7vph@G@59pOD1bcBuXa5K{85Z6pMS<?Ns-?dD6{{Z8B(#SjIw%B^FIZQd(xFES50{nrW;WF(ryLm{yvUw9IWq6$sN3l0ztJrfLRQ+DltARWj3F_dg|b@^;xEVAPbQ256K<+L{V&C*0uzmQ5(Aii<^wlL}EqOu;f)N-;)Y69Ee-X@)6ZORT{XX|qKJ8j4LcR8k{MEgFQ{OlcWNn-P;H1js1OGQ~+ihD%ayB1~g!42_DYl4Tk+(9sB*w%SoGHnmCww3}>gnT9f0$|a$cW=0H1rdEoOq_ssbrdE|B7K=r*G^HUB)|(nsO|`KbQz(e6&08>`lvOs8%Or#|4Jj$AzPps9nJHo$G-L!65-_2XB$iPXl_N<-QGzlCD1mDf5d{ZnAZv<F=?JwI%*aCRPddd;B&s2a#5)clO$A%dan&^zu~89(N=!l+*6n9Uk1rUzh(^dE5lq<xreSq-vv}$gXT96rw(3FR@bi&2AkfrSlE{z@#kCs7(#4{PHYAwF#1ku7m7^NQ)K!YeW-?fskcL`~u@$K!Qz&GarSDepc&W9R+e)ZlnT4d-$VF_Vn<g!UF}6snV<b%4ELBD}h{o0`irW=fjiME>rDjN0Q*9wi*%N5UY*tN;w%Z!SP|;&#G$Da0Y8eWWmL;cMX70IljV8hg8e$0=w&l7gLR(R))<tbt'
        b'Xv;}uY^An+MsjA}7CH(uH*QyECALkdY^G%!6ct+}6{y;*5mqSLBSe^?DOwiLm0A;7EegVFRjFo1ERtnx+Y&XJ#8S4IHG!3}WhtemqKsnGX(HKTjHYX3*rR01Xf2YlZG<vK8*7%jgrG(el_jH0*-aYM1jsEjMKso<Y?#DGD>4HrM2)hT1QNy(s$*RP#CG#;BG}Zx(@_NmsSIi=Dk8?BjBQ5PjkK1n1(RY(+E}e5Mw2PCVn(dklSND=CM}?~Ce&&TVyMx!QZ<c5u^UW9HKNLirp>ZUT2hl0wvt<7hDxZTXT^skScyt%QIry^Fp;RDhn?C7Ta>L$2?U~|r5goCnnr}iX_bwVD{3{3YK>cB*sY6L+hZ2fWF>(UZ5pw*Hmq7TYeta<g{0dhklMm#YDlU=T9QCe(xsGTF|^IG2x?_UEe0`4U@4UfmRe+61Z+gJX(^V*$k(@Wv=UPZNHQ}rmG<nZQHp`3B-U&~%9>L|l_R^9mZZkPMp7uV_Hm*{ESn`n%9CSa)I?bzDFDT>vXMq8l9`E<HG>5jB*i|vrd`%fWtPr##s(rtGDa+>lR|-v2F1RP=*>k&)MB9^hFLN%)3Ku#F_TFJiIQkdB$`xgR$$SwBQ#WE%)DJDWYX_^yr7evjTuD|6>Q3h3zHD<Z)}BPD!MgLN~9^F5aLlfd4y&PrpuP)QA;z(K2IU<aiz9)z<DF3;#WmP5erCA1vi^AGuZ>K`Ld%+KwcS8&?UBCuFlA{Oe6kyb+)vS)<#i`_RQR?HrZIjwNjYdVyhvD*56IdQo*wrnP@GlTPhnUt+Q%2r3Oo2ro*h;9Rq$@w_5^(Q!8xQSP;<kg$dG>v?xR=Lon!3C_xiI(osX?8argt4v!kv+a@UNI({e1r5KT>h_y9idt)57%}k2W)q+)6%EfHoEDnvUZG^T_wJ?^$QyR9dL`tJ-W{Sqx(QPp{sz%LBZCSL2t*a!=${4KGKvq^)t7o>yN1Cx{*+yF!qEVVgMJ9_CBO<GwD|o7dMlCg1gqmA5W)+O06l#)_T7;<DEkR<&G?1DyG?Jo9GR9T~3e4KDD>Q~sP*zqe6_uLNCXrh}(;6|0MUu9P#fpN8uxQMJsM=<X)T&A_Y;CedqG+O6)EOW&mWZ*as%8q4Mncq@jT$RKim|Ll+gfIbO_0=-%~n9Bn<gV^Ls4k7l2}BsMj^5>3{q&6NdlWmCT4`05VH|QLYCb&xlHMT'
        b'g&5st+U_@6u!>=#qeVn$t&<wq+Of7W4GTmD$!t_vQex997rlo<j7o-y8?rh^f`Fk#r6^XZF;oezoi^IgYQ<_OO^S;WQkG`hB!P`;HjG<aB^fkS!xdyo$y*{-jg1z`p_sNMDG02kWTPWW3dJCcDvC<lQ<b@`qKd9n#+w@yP$sg;TCh!_tV3lg+L2pGn;~0mL9tfJTGTeJl+B3+Gg6I385S*MjY+Jgkxi>ijVZR+4M=Gs*f3S3)njd-u@Od#V#%?MjcO>0%#xD?ZLC@~kc?@hP>jYlkeDLPwQO4(TNSp7sYcQ$rp>9g$~M76WReU)6legAHj<Pv14}@E$sfFrNG&2#F>Gop4J~4#iZqtCHpZ<0WH!y1(PSc#iiwi=u3&<V_O`bTqX1aaM%JTku~ikQiJDB6ZLng=plO6fF|ip#MvZOa<OlhTbR^7EVzAncnv~j`1hZOUshFcvTL#$FR>`U|Xw;EtD<X!NV@$>*vkJyGg0ZGm32OnhnVD)fgBDGzB32^QYD*doVJ&FU8Y;}9$ws8MEE-A>to-d)O|(>PNsAcTEseC8#>kbeGS-U~Ya49_*v8UoBD9*Ijj1tdOww$%C$`&_t+7Cs$t!9z6x#}FR>~U|ixg~HjYhO>RyNksTUiaNfs~riR?<x&Z5wPeGRCoMTM@9^8lur9GYt|<K{AaRtcj(TO^vCkMHQmh5v8oAiYSpOGbm*UMxubs*&2k+3NU4+%9=Ecl^E0|V%r!{*rJnTOpT)0%&*5ZStyODqgoA$C{oe1hN+Z>td(R*Ldlt{22As-rJ|@vBy*!!#MY)uRum+piWQnD+Yp3kgp)GK77c)@ET*K?XsFp4hG{I4hC-ssL57hQT1smstxSl`jN4?}M#!NSDx$5UY!O;bZ5qX*tr{z7H5+Y>A+fM%DU5<B#?mwtsHuj@QHsW?5~E=vQyD}=6-j}O7MWzFF}0I&=9tBrVYUk}q|}x*7O6RIq=btDQM6KKmXSjdM#VDOnvI>-=CoQh8j8t{MHLoJ8j39yje@o|#@aTlWYram28>$8ku8m|!(KOFg%OI()SB+yvP7Ct&{>s=G|Etfq}yz2iXzc#A&V9ujj?SSEn+s3BnT@-v124!Es}}|gJg{wBT0-Ev{7vqjYVjpjD(RhMv9QEX$UkXicO7dYXPMwiZQW`qh!%RRK&D|lvq<ysHrSw2F)ub+ZByjnhjPqiX&P~DYgt^'
        b'Mq;C2OlroHCd{JS6q<tBB#AX8jA9ZaX#;IRYADIAjYYALjB6&Tnn^WUHlt!KjG788YC~*mV_0U`g2||jV`{Woji{7LL1|hk3RWO#N(83c8%7bEAcAV7(W^vOvY5fBv1rB&8j33=5wVJEEFzg?l3OYm4Vj8yM9OO-(rRMZ!InV@CfR7H#-kBXffk~HvIw<B7}X`RV-_rJji3!0(Fsv#f~gG{vn0w&L5Q>y2#t(mSfYt`?o|d1s7ZvhBx4gal*<;hQzT0^X_|=*88TGTbEY*7geWsMfS@K?GSOiyi$u1HvdY1#G?}ets=-XkT4td_h^W&W5^WY{Ls;0Ul~GB$ZMto-Mva+fT8h}H)sWUHD8W)@Oid$T46`E}6&N!Fq^yNeNg-eZVzIT0Y-?i_l^bM@N>Z~Zl$jZn(C)WMGFdH%%@L5amL$_z48*XZn`xCAV=KeoYnpGl+Ja~#jiVT%ZJ~@qC95egn$3!qt)f1r&Va46YRt`4Y@s7kQK-qbqi9Ol+QmlHg`m+DOss0Wn_HTVqPE3V5Ji#+n6@iM+GfO&Mj1sV2~<>IgGiecmc}trQJ8I5(N@u-#Zk0vmKkIj3nn0=QW&I-CaNl<8%9ziV4|j(6jN(Ov9XaRZ3&Z9Y9xp&VxlT42()cQjA}JwH7txP7_C?oH8#Z7LMr#J*wRW>ATu&g1#=pTEgMEHb6OK>WL0v(fi}5|S1FcCHo8sMV2LU;*|iC@&6G<BQX(Rvlvbp~qD4q!0uf+Mh{?2RH5LtvBx##QqeM_-wkatsizd@Z+Yu3M7EMr6Sk)zi31GBhDw9T-O%ySV6$X$YDAHG**jWUTC5*JpV?q*AOp?HW(rt}0CZNqJ0Nk$428$Xr)QqyBNhL8!nYYsHr9zCNNR%lVl(ABnk(ikzgr;RA*!SDbc!ri+Ni?!NZN()rRFcItK-3Z>KJO#E*jAM&NuKksCIp6!yQ`ry0!q7RA&6jLT2_U;lMKNyD;`>HEa<YqQOdLyDXmp{joU^=RYnSnyvgOH>y&{;6qS>`@#H>CN?SQ0A`+1Lk<$|1Z8Q-^k3DyINf9CuCVkF|%41P{=Ob@2Ist=Nv>G)UqOzMvm{T{4Y#k9XB{D^9SlHB7WmYwdC1i~oQe$jcEfQ)WnlfrJqQY3)6C$#Ol*zG}BWBtuGHpeeASNbRsUb)b&;|{qn2kmPVTw$lT7{_!zIW%2NUW%Vi!54Lwwopi'
        b's7Wh8V8M>fvhVw5CKO(6*uefC(mS<E%%v#UrfgQ)nUutdZL)=8S(L2O3YOWnD6OSUn$+5wz_o_f%FIQ!TEit(TM`wR!B~<CwG|{$twd`wESoVlq9H44Wl^ZwGGc^{V-%RRilb=6M$w3?7TUy;8%b=NRG8KyR8blz#bSz*7+9jH+Xg7wEL%kuilbXbjaw90t)jI?sEsBo8iHF1F-^AeD{Z=#+A1oUQL#l^6^IQmurmh54WL%hs>QQ3G{oB^K_Xcww!$qD3mDpFuux?g1jK~JGJ`}Zv{LRjF+)k3D2<|xM#izNP?*Vr2^2I@DF`s6%+M7optM*)Mzn27ffO1*OB$51TG6#bY^p15sjyZk+cj({XrorBgKSva8x=;_+S?mzXxgCGHIj-V$)PYw8yiw2YAPxtK|>_l8x|xmY*1@h+Qn>YBO6hzQMDGT7RC)RQKU4@V^EQ{wn8Y|Bo;NJY;26yHf5t!Z6ewvBSA)unnP;SGc;ueZ5ttJD?w#7rfn1@P;Inq2_p~#CM{^yjT*^nv8_g;jg5_{#;h48VyQG%#e%5OsgxGhkkplpVvA9zGEr#Nii*V=$x~@!G=dmJvSx)DF`|l0RA?yHB8wDY(rF4zQA{jM%2+mKsIyCHh$(F{$jd}(DvcEuqZ(o+h@(YQBWX;Mg)rKbnJF=rQ)tB)khDff)-^`7ZAG%1V$jPJG9sasB$_R;C8Wg?S~fz-fXO7uFv!qaM36MH2-F%)V_O)}RTzq+Y$2m#M#M!CXw@4U$+2y;QEiQ6#FR-yWTGStZ5brdjcG(mMJO#2Yg017lQwHpY$ISoj9A$eqKY*}no?LIlC)Zlr5HiAfZ8los4ZeP$r~FcBNc2~EsI4#V_G#8V%sLjYKod8Y*3XAO)V4}B#T9*G+_;yT2ji!A|;^GZAAnoN(%yQqee|eLlY^179@(&8kG|?*({hu(?rRzW^7VRMWZPw#1v+PXtZc1VrDUb(qg41SV06Ll!GYD8zl^-n#h=uWi??)0wShXF^IvCl&T|BHH?~qDlMaACR1jXMP!K4VzicK(`1;&B@mgC2_l+iM!~X4QEE1{rnF+h7GPM`jikhzX*6o2pv5J!D8pooYNe4T#flOpnvEt9mPp8^3SlCdjLgatG7D@BhEWKKhzlr;*coZ8CY2Z{$*qXcP?}3-j7Uk5X^Al~v1ClLNZhr}MWn4(TC=-yK|oe&1sSz!%!!(X'
        b'VXHGrF{r30)u^l*B8xymB%mlV)*^#YrrSlaQdtbrnQDzdmKrl{8I}erFfoKij9?H2qejt85Ug#DnrR_4lwvRl3^b)hqeBukux%!&h%}Y7MzK*vV8xAEBAK;XHDrx4LL($410`6aG^JQpD+Li0!$q*P!9-%W-*&HO4M`g}U2V!qgK8;hH6%tt!!em8r3|1mEJ?6LVG~A-YfL5y7>zQMMQJukup?SyG7&V*0+@`&Xu?t!$zoC{rWR<hgXe3SY9xl66v|ML*i&UR6U(j@N{nTP|J~&9YZ|6n#?=O~WZI2Ew3wJ<5k;cSGb3b4N;K54n-#J%B^i-p6{RSM#xN{w(8geb%BlIs&#!-<etE`8goQIzDT1+4k(y;pkpj&v4UwXf*qNqTG?r$IBvF)sfrf}?(u_vhN=(L#fMnSM(-hDuBuSKpX(XVH0D@A?#S}9HTN6-aAjm|S6w@I_F=(_z)@2&drZ%Ek6qK5ci)$F#B1pE4Y*yH<8phcTQ!0hDn`td3AgH#`YzD@WG$x4BDI`{atu18A5<y`rQKYRkV@QD$Z8Xai#;DaL4JeI6WJO4&vX)6B6-bj)MzX1s5E&558v;=zk+f*kQc-CQi73X3$W+ZnFw)485Rg(KVI`DhGL&qx&|4NZ#Sx8-Qza>Vb*@pSB?w^F1ek4NvnEh#Bn>o*VW_NWD<oAW&9Kpol`bdw^Kym`_~(iwrCE`s34%xnnw258O^q<Hr6m?HDYGj59{hW~43b7>s3<04ODRbTNl=qD2Gbc@EoH3{rHe_nR+^+UNmyx%Ng^|2WQvgrO(Im2`P_Q&6QPMI9)TP|QcP$HuoV$vu>@piub<X*@n1~u4`&FHBeSU@H0uzWNQp03U6P{^5-AWcPk-OBr(EiWcXxiZ{qA+w#!~Gx)%kqLrsU}P+<z}w7<R+M^Uqk`d7RSS{PWf84LL$dNR&jCiIKG$n?`F1vQmjs11U6O$+1Szu~2C<S}_`m#VrSSOC*sNwu+-`ZH;4M);8M}ji@%1sWyudlu9iI)dt3~8ygX82GtDKD@jypDoqx#Vo559ps-s;v5RDl6e~%#Dk?Rhl32y02?nNES*n6q)|r~2lA}3x%NiJrmVs#*5vZuf#wzt|r5O@pQCTz-VoI9Du!W;$MvWLTiXswHNrf*vh@rJWGL%G`B_$M!XlX(lMz)P5Qe_gdM1?=EJkK=JduKO|(!AO|WziW({E+w='
        b'3Mg#0w(^k3C>qFuhu(o@?B{N{8{K)98~Ck4+<c<Bl(JJqSw%swJGS?^6-0qe7-5=erpJn+Bk_|3Cf&hcC=O7f7?lv~Iw>`S8Y(gr61i!ZWWv;<SgRrez<$>ry}Hi1V|;;^X)>e;%~<A!5wYQJl?)isxiH<a7Z_HY%y{Nu&A8CV5jtzvSE1;2;|pkdi9*?onIIsj3ToPu=kLdh+l3w3@9&RD$`!RXtQ0j3NQ|emHwz?HCXIt_l8Z%+EX1adi4K$LjYt#>%Sg)!qN5UOnVGRn(84wiCf>@rP}ll<J@;1TlNuy~1VS{+8A+&_MHwnf5t9Q<(^C;46b8n=H+ONWp2Ml3o3gm6S{aENnMr_&5ky2#i|>8+*E&u?f~ygD$$h-zz1t2xUGs4X%VaeQo$g>Fc-e_>*By4ZzJ8uVCV<kB43z;vEvU9FtZQt|L~V*eX11a$6k^21HYmtqH6v!0&6!Q6j1{q&NfH*cP^8i}B%^C&HmKTZXvU(biiD96%+{k8jS*^D875XWD5k`-X>D6-EhLuAlVdViQC8ZSTA3n3OxtZuf><cZ3KYsIDhdkQVoO%V6>2pY5{gS$wlZwW(Q6eVZKG91V`#R~GE8exY-3TejY*4GqN8Y}j1-m)8Z-qP6kvw7H5!XSlL*B~$}~|hY?9H6X(4MRM$FAb#9EUjlUpT;sZ9kMD6~{;RS}5QkhK(KsHECWT7`_&n5<SSWh+opjg6wwVzgi?D8Y>zB_`5lRYuhotYV@zij!$mELj^SsH0@4iY!UAl0^goM5KvGhQ%d~CMAKeh@~PaltRp8%TcHerW&J0%O*_%kxZmUVp5dKX3}hdw33-MBvj2YM%h-1v8{&7S%@jAwWCnfB$hIXDXdmDlSmO-qZNWSENIyjjGG%IWrWQ#BNVeqWX4UVWs#FbELnvaOJgF5XvP_qB11`ysWfd#Y++(EVl+!M(_ttn8A+2CfK6DmWo@e~QJO3>R;&p&(^}ZIgJWY@lNAAy#U-LPi$r2UBr>pT8dQ}i#H0<HmNW!pt%5cxNUQ?IGRK(7F%L)@Nr5S5$daLAnrv%Djaf8hFl4aJfZAbFMYTbR#)z_FF<P7$l9rhbCf1vrYG~RfZ6#>dO>D|2rInCGO{tJJi%?L4q$-Of6x70tHp#T2k*L_(XeMb?nKg|?7A%;yOE9A=6}1Xcp;{QUixnDDDm1fLw#vrQphU1>qZrg`nzkbe'
        b'ZA%HEW|WmCq_ko)64=F!fJ~xl#!AshM8L*bWXzBwNtbr%0u>ZR0)b2-Gih1?mWxd)K_b?zETSw_GPJR@qX`8i2-6IBXB8n<lT9U4FL&F6MlsQz!!TYY6`Ex+A|lLWGu^%Yx26c7D2WONfhk3aiY7|Zv6NbYvua@qwnAjHOC?$nNo^uZDI(KE6_Xi8(W2Hi#aOfyRGVVinueyz*sN_sYG$Igv0GzfMnck<+A5%u%?X6qZ8C#lu(Y(<k&O&dX%^9=CX&ponh2qjQliBOj09t>yP1_MP*RLJY`Ka!iU5_AL435D%~5dxu)5O^{{Pq1eD?UX(UZHX8fdYml9{yHF)T(d?rcgaC9up`#GJUn6G|>uM*HrF(|+B}B4o=YSfHv8*S<KSkoWI*KxhgTs+D4CQL7e<6s2rpHcDoa#f?OkB-$jhP#Y0Zj9A$$i+wt_rb{TgaV#p<GMQPURBaMbh9-<yt%}=3$!&`iiBYtqEi`Lp(l(MNL@6@HNhsBmY=vUjvRg=6q6}3=*pjUk8zEa8TSn2MsG@=mtZJ-dRic8}qiY5#qZpE<D@aLWQf;w~8Y&3ZBV?$Qq%5&4&1sY<T2WhCEdi4-Bx$Ib4BBMYMOu+GgaS%r(o#lKD56Mf7NZuDvj{edqS(|{gJKmb4J3)CrpXNrqR7#ima$efSk!GrttggRScq9<m5NM-rkI4nQE6<WA~afr+ek=@Nj5Q7k_;x)RAX#oSfry9Ax6;(#xb=FEis9fXtt1}Nv2=}SdB%9pi3HySlOvjB`}R9fU%=RB?+`tmLd$POG2YaV;0d^2`LdVMFkL=#S|E}jWpI0v67-G4UDqJf=!Z&DA_4B6j}`klxcIcYAl+`MpQu~7R6}Ugjx-aN?#XS<CQjHSt1J-qhoCoM6@j{NX&xKGbEuC7SzH@Q)6vRQe~*JY#Aa<%QF*WDOlLiCN-KQP{v6%QlzG%8D_AoVgfT1YZze`N@b!Mrfig@A*RO7CX&QrqA13an5J0?Qj29xP?DN~meyesn<cT3#%WCw!enHjSr#ZFS(1juiAa+)1*Ebl)+@%Vi{9iDX8AZx3<OZZF^V)8)KP;`5Nt?kO39>zEJlKZ8kE*CtcEp4iX>u2qi6{t(QRQ;MHbr{<)XNiLS~W?r34yGw6zQ~{Y$Dwlzm7V{vCGB#ECLm`OeD46=-WU4Kj@jEH=cMHGTFDZ4QK<$D@q|lthq4FY>oZ'
        b'ibGK)C5np`B_^o0jB79gqe^O$BUrRC5;SQFMuiqC1T;xTHkqo5(P*)QMS?2DwHso^sH#X(#@k~_ZIf8h6;>l`Z5v2P1VxQTqLX6G*s5kI(rW~2D6~Wd#bVTGsWwVYMl?cLGAc7op>3kI5=hCTMr&qTq{hl>Xhce8WNEUHn6gmRQ5#Cdqgpi<Hlm|Zv5aLlq9KzhrcB7xWTs3gwv$9gf>5kwn6hGuVq+;qGf^67G?Gn=CQ4>xrqY-~F%%-m(Xq8cA|}a2NkLftol%)mMhG&Y8!U`jkFMxSAcTn|j8bA2Mzax-MKfZVMJYi^21L|rF-0ksq}bM<PT6L#ZHlqBOF||}*tHne#f@N~tlFz&g<_2)wn>yz6ePs5jFho0F-d6H!7(IbL6K4=qgGf_M3{kNOqomxM3RFsG*XobOYg31QkzByH5w*nQzV--(xQ=OiZzXhje-<0nrTZmY^5b7W?_;dgv1plH4+kxu?Cqm5hSBjm831Gwu=;0Qb{SQW|Sgk7C?<6l4WGUNU$avl@lpcQ6xka2q*+hF&iw&qej~pttCVi05UAfr4*2jrA@M+lWAosgqVNMxX_~sQ5LfbNhSdnW~9b4DoL>vL5QspL{XAMSSZGW1)_^4Ed?0SX*7~-!YHw$VrD8VnKd-lN)t>pAV5uDmR%9HEQ0GdB+@1ZAq9$(uFImLXxb=jZ5onAnq&rsOr{x<YK@}%Tb842CAEuDqg8#|4u&g8%##moj<&&D1#D$w3e?nUG`7mJl50~l7Fn_6!#QRZYM^Rr#%5-dCQDR#=XIIHCV)y1(giG06xPKS#a!JASu~M~WX3j`F(#TSJGmgHS)yq)FXnWtBGs9;@pd(?$~z%fZD>boouRc#tFobNji%KK*eNS3Vv^gY=^(6Rwpv?7wy}d7Bvn|^wl%2Hq@>d^w9wip**4oLSQt}OiUnrd6)7@SH6y<G5i~SX3bc%<*e$K+cF<^;P2;r}o95i+mmA{h`m)TC<Y1s7f})~KY<U<fr7@(!P*OFf{->5G1cM|SD>Y$krL+aKEtRzr*xHQ-+D)3IqZz!I<f_a{B7$OIhu+krOA;#jk=vOyswC8!G7Za@OR`v|&g|hT%0=zgnm5&swxOq-e|4GVjMbQ+VvVJ?Wu+KaMOA{6Llg4=Iu%s%a8cVsLeWbecM>M7ElW{;b~{3g$^63fB20<}A|y)`5LHEr#71Vd_|<gOVJOo5'
        b'cSIzV*Yn-AOxiZt8E7PgvSUdQn2?!<R9P)FTMWYzY}yfO#A8WOuR7w`VpBYGS`1{QCYZEiNr_ViBUiHAqejSC6E+r0L}`%{P2I|6tQ1(XY$;JKH2m|Yn@4R3rA<tVC@f)cq{c)|12mMRBQcG%R#e37X^Ik+u{ofK=^YG}ER`md#>7!*<!;}%ZNjmQEM=6_H6gjw(WEg+5e4gQ)U_-&(u6Z3C%tsA$qGuN*YNS6*rbLSGF2Mhv#d&m7FbIzaOicmbxqe;R&I>wD$Q9oQAapfJ~g>yNWQ(RylBX@D5965<>n?<EGBzX6%DT~?@Bzp%subAATVi-i1yTHj7zmAdv{(^cF1?8o$pKpQI^qJjT}An*|AUlJI3TT{uebUl!-}@NB)2FyqmlG^6I6G7wp{BqeYO4Vv9qcw*CF_n3DIdfk*0Nw9dC$A}p*{ttQq)EK~UXdFHA_+KkZ%6Dng84p|j6m$nMdWS|SFM2uum1x1K**>fK*$-?{zk|?0DSsM)o#-<w3#tDN(MNEyUD}3(R4Pv0%MTIs!ca2v~q|x==iyI|3`jyg?M4Vpz@y~b;==qZBs<54aLo4q5kf9gIFHRi5`Ig3GJ=k`Co##j`r>6{MWJ)ypWkFZ#%g+)>x^MLZ$Td?_AJ29uDe9hND98#3z-N>-47B*kSB-)isBf%jAR~<Ai7Jv(GZZCIn76J`QM94wU9qs37F2YrmMJ9BNL}4c^SMz{ZU2qAVAd>XY5rB&zw353*a;;PQXv07>&@}~{dW2$lSLXVQHo0@4NDAUv`{Q6F=!-Azg@18Br>BEn3I*u<Cfd>;%Au5#9eO5ol<JWqPr#}ie^L;e$8Dfq9CzRMkz|ssheJFzn7Q#_q|u3MpV&lqO6}z(XmrKYn(amKQf%3xx*1qltf8YUK^(`*Ok>MjYu)H-Y%Hhm(_w>+<0+=Wr!R_6(3Wo8u`o?A9vt5bph|B%vAwVVk|yjC@}PWc6pe^^n0&HXD%5a-<bX@8S3YryvgYwW}nx8mZP@McA^3dg2*eD*tB3;Xf=YrOTC+<i}rOfRW9i4Kh!u6z0(_KS8UFn0Ul)OddK1ll9@hv48Mxl2;tMcv+0(7zaPCJYe{vDw+~SzOs;z;&6x~gX~U9aYX0|D1~90ycS8M`UsnVwV#8h4-=93*N^icp0)hw5;gI{5Q@T_I1?ahu3do`NDOL+6j^9n+bm8j5aIf>K1_|90'
        b'%DDE=)6v8lGjL2|`GsR8@*;hUl>eNd!3BmQwXq&G`DN%oSxE9xA9wK1;#^}kuJRW!sy|<fSBDA>R1JrL_Oz({p{-p0E3EbIbm>%ah;~9qEORDaxKklqE&N~B6UpY{&eLqaAwwCG^Yd8`T!nBw=6o~c@&UO6@4ag*CQFfVX-I~Yr3!ZX<3M)K&J+9JFRzYbBC-l1Ddi}XrB9bI@yYeK+(>r$v<`)gF9oE*or>n&UHtW7?U>ShhPPQoHH-`A;!_(n&vgoD=a({&xc}J=gR9jJL{-rP+_`|B!e4H)O(KUfW=aTxB9_wtRO1-s?USucIk8%|*CwmJZsm%GVK9&%@yOSX(=%06kwHWRN*}-0Iivc6C)#n!|JZI-4|akA$aupOSO%fK^rVMFkHMbpq=HOm7rD&^1;r1wFfgKSU^}jq$7xBFDvKh;K|w=AU6Usc3vT0g{p^)_kI!85OVf{>^uHSe@gYD`ej~U((aAiS&}-u2^JHl9bXj97QlDMnpz1W-q!3IGZKTid_o!&C=&)UBukT~9Vm{Wtj_!tP5`jGWxKFxYn@~|;ih?uS@0k=w=DA7xXX@yJLYw*DsXa)Z5I%^89_}Z_u$qS-@%Go_A<#3rSTTp)uZ|UsC5;g$_*K{bzg}zc@xC)CZ)X1X!~b)8W=Z`+i#ArpX1~85+RyrrU!AGBN&B3n!jj%IxYWD1)6B$TN>DMM7ylDKDMgP|SITsOs}_CPTk4nA;qcWF1W-g|h>1kq(8f<Ose5GTPL8Vc9$h}6KdIbdQAor&{U{K`7o-BPe?ItN&9_?>k}N#xxxX8w8yoGN`0&I(i*(Y%Q&UT9QQ>a7-^4uC{zibK=i?`KS3~@gXelCScK<ojmE<1#<l|b@%1+pdnFjT*r;0y2lQHjHfu?||H%-|l$p#92|9*Ioe}4OsiHWa!G}odJzsH?RG|VQ!QdEf)Oux0$NU5Zw+Xi8Oji^dMiZEpp^*sq6#-+g&ma;Uu#0?Z)qbW3{1Z){X>^LbYVpv%$Y$2s0PTjjHM0M)&O+2>4kd(HpNlOAnBPk<UkWCv(M&7koHpN9oDvh*iFf@o#1tX>2vKk_Z8Y$(vYVmGKkf^`4&3!j4(_b5N64MbHF|{aHb;A;=qhl&9u^T3lncdX3O44INwvAXaT+GfxD`Q#}nj)5yN~FwcHLOKO#?+dzA)y6m8WB}1L8g+1fX10383~jlSw*r)RFwfF'
        b'un=1`ZLE9q#9k?+ib<I}ASRJ%0+y9*EnL;L%@SDJ)cM@9hD%XaqCuFYFO62_#f$mwwksJZjGAFFD@yUdPZ!&(oMwSjSeh24nj~u4wtL-#m?^f^fHbIA^{_GZpNpgqseZe-O(4x0)MHGsLWLV|#k*w;5%XnFHX@-0gu5nXQK4y}K%vmO3Ko=ng$)a?T~Y{5z3$I=+jD4*nZeoJ@yCRxNgteIJxV$dgIQ8FGbq)zmeoXs3-g-lg;8mlhBHX1G|EjDl8u5(Y|)r15oxM4WRnt6N;0V*J91pRV%RjxV@0Vgq>4)vRRkm?jLjspL=swVeQ@%!$yP*(rYxzI2Gp7^>#JXVT~QiLrejJ$OlEsG6jECyqfx0S(MSpwk}mdR`h&^o_t>U|f=VTtg`~42!quBCHd=#Xn<AS<OJyw7HbkpwD%z5pN-tPO&~`~%D%l9O0b5CJ6>T8elGfNMux+bWgEga58)h?9n-;l^wZ4_L<&{*x(n~3uFx3+6g>AGmBCQ}4sw))$>DFzOF-A76v9>(2leAH?lBcUwI})2p)+!AQSk@)ATWG@5QG~U%A!?0Q#@Y*P8jMyX5^UKdizZWKwN^E@g0hxOQ7y7lVrwm+Hi1^w!~&5YdqmQMKnp_m-;RhPqDoOn%#w|+?oit;QL<H9!CMk*R<PO|Q*D_>#SB(3#EK0qnuap4P@$TX+h)~B+90-TRH)dqO{m#a+OaKLVL_B_wkWK|R;`q#)Yxj;nV81gYBUy^GH7KrM%z}&SL3AfE7p;1P&P?TF(Xh=+Y;M06^R*afY{dBLu9JcHnys4BDICEHnD3pZ+|^1s_`YGBw&jhd)={;CW;@TF;Iw5tin)>N{W<iOi<Kg6`NvKwo6gArW)9>QC87a>xC$qCQB8CHpOC_8CKOLjkH!xtZfFxBu3DLLYjzWQEe96V`?>osIfu@+N3D7St>CY)EdUHV{C02D9~byVKyTbCZwq%!Vy0mB&D?_EE3sSS(ugu7*#ct%q4AR){<*%hSIHyC^A{8f~uJ;!6+@Zjaao8Hn%9-XsZ-Rq=F?B7Nm+&X45j3jfEgdVI`>(6aqAmlVuEwKoPAZkQ8Lm6vCj=mR~yN$*8EJR#aYFv?`0Z&6})jlFAOXJ1Vt<VYJv*t!&hSStXLBnoN-!YGXFk%x0znv6xl@u)|Ta9v02k%*tUyWi~2Q*;!j8*-eL?)ol?)Y?dvvHl~J1psA)A'
        b'tYs1*kN%yuV;QR2#kE^Th}4@`g5`vv3L&QY?%JZ%ubs_e3iGZ~GBa2A*I^Q-h#_9P=Ub(P-N}S97X&V)*~B|KD{Rz9>l*2I88kC8G7B2tuK$b1o6o0o@+7hgE$7|a?%zHgXG546&>K-nL89EQCjRF(6BhrjNcGtuLtx*o>wedAMrPADz0_oki<hq=2AU{|+0+JzWu$U{cHz;KQ84tKVJN{JZ^L<DT+q9@gP(rBIrHmcqBN$b-g6NP6(DB5op*Ia1V)<WbG6qm@M-4?Vj)T+Dk9qo#7FULR%-g|b|?|CgKu2MBk}vD4Zayid(MwI%&0!F%n((GKGq#gtdwk$45JkpW@H#5hwb}eKNuBR7vlc%Q4{XeeVVkGlSssj)LEHLv{fm!i)@$-Qs1SnXcZ7GqKjC!@7C=m#U-+BjS?k({n2bgDvN9QyIUl*d+pl(TyJbq<vG}*k|{U)>$I~B0kL5b5Tg*EeTgb&6&0b1fZvm5bPZcmGgEDp+JQ&|NP$9&NKC;Lr7F=<V9ZHOEG@ODt7%(owW?LH39%`(N<~$*jjI;gi(s~+NSN9p(VA>jW=w?A!jeeT$u^?XV>T(4R+i0>s@XxYTPDi3+fiDQ*sN`nY-<*xBO6;}t&OTIR+(BQ12RmHJ5|kNM$x1zQx3_BQ`BI_G|2??J4R<(h?Y>wTo9sbfVs4COA6v+8&gUA<?-2%oY8(E8djVl(<HlPF|46uU}B)121l$h1Vq&qHO;w9(2cSt%(fJVzIk3|D;pY$5QFvJFB4Fdq{<S}qDmHxjT8-GBGPCwjfOKBu?WeHlTvFXHY8#>wREL7HzW&_uHABUIyI~k+8x>2(5>dtJmb#I4M9XwM9T#Eu?PNR-(nIy#@P)mQypodf{mFsopBMf7x23VZIe-Kp)i&h7D&ou(OYX{e{t$KhLQYPpsDwaMHN4b&pTp_g$QJcr3(4F-I*z&=XU9<nJOqhj=dPCvsfU5ZgPg1)rKbx!#I@SZce|CeaD+M)_|&MItMb05+;!k)bxqlJ7OvssHLh*tCR1wa@dhF`|EOsXrMY*O!upa1~y{JXc=duG*4PWXrKe60~FO`X`5uDDPmJJH6Op{pHlnzxTqAB7QF7%Ahw!~6l#i1v53^6ib#ePqZ>&{rFVCZP?@%wLtZ+LyP=_tn2d~2P#BQ5SH>RQQ1#CHxSA^#yY=3+;tZuCGbyBnWAnKpG|wDOl!%Of'
        b'r$$9FlxbxalkL6p&n}usrb`idE<-JVqg>|9sX55RG|62nrChl((ul~QC@XDXj9;Gg-9b|s`0`(;GSpj1Owg60&@)8Z{=4{jNs`2G_N$pff<(~7Q+_v77^D)KQkkg;*q_HP>X7l#1cgx0QV~C2etDHCU?=U4Ocn}Rv7|)5w-nnnzje~FZgb;tZ@zWS8w{HWiXi-L(PXvjT{4<pQufgj9VIW%G!4s5Omov>DEPy-v#!pKf<Nnrf^5N7#34wGLiZ7OU6MYjx_aA_CMg!H*164fZ78WMMb4R+Wpe3A(g_e~SlMfi$Z;W3($Qa5>BseEDLXjw_i{rNA66z(Sw0INnRFE)lXu@&gGqvH#WfW$$|A?`yCo)5=e^}gv9S?F^SjL4bk`Ur8Ta2FL`UPEE|@=#*VAv;z45sdWljCsRHAV;GWO;X55qx-afhow!PR%2yabsF#vWbJWxhKUjeGB&PUCW;yP_#DYsKfCMxvOONT@M*x&FJpC1C9qT9z>7q4q#45hKeAf=1L<#;lgeZHbi|O|Uu{38p2Y7FiM{nspV7B}~y&a_LfSkg-&jiZ=b%NubRz)>6rkDI!s58LA{;*eObDO1?9>H@({uv3cD{SVb#+ch5dvSw?CFHh!iy>tU-6{jAx@MATA}qAbFj8B<19)J0KklUS&gOD%vcWie%z+hmffSlCP5q^skDx+Q8P5NJ_tWReCYx4V41fndQ!C1E=g98R)T{XYqaiipT{PO!OXf{LA66<BRZ{Ohq4cX1_BF_}S7V`@z@Hh|cOk}_z?qhmp0CAGC!&83?fnzFWSMPh?i3JpdSZJQ~vm9`OPz{zGaY*Q(Q+OZ4WlB!)|Y$&y@k+Rf9WU74Qr8O9=7;4zk8K}&b+Jz{ksi?7RSd3AsX{n{}&ewUjD?UxRrmeGLO-5lYEh1D;dBwC^H9<kEQeiEU)Y?%^7Qye9@_H!}nn5W9X+>f|3PeglT0m&>6FV4(ZQDekn<|?XZA5KQHHk&B656S>Cbnx<X04&IwF@bx$*MJDB+Gs{iAza8=esLvCfOf%6xo=iMkEAj1(*sic1vZ!C1DV@u|}*Et-h{;QWcG~TG-l+tWq7E2J1vjNB*|;gv%8a%&{r!S3*f9!}#~}_2;$mdE2T6WXOshQoY~a&BzGP8ZlrBh;o-nluD8|W_i`op{gh2ZrYe>Wr|DUG{<AmbN*Z;kS3;#X1>=ZJMZ}S-_G14'
        b'{<lfjxU4WyQ}%}^@=m7tkEts$1V6ppJlXx<-wF{=)uIuKqQOkcWLik5)HFgH5AoZK?)+`#pYymVkQoss$*C+=zmDpIYxiGEWY_YU>NZnpDNLh8Wg}`xuxH<EwTYNoG=VK<Y@-#n1q@P(DX@wZ2vW6G=5QayrBS5<TV~YR=8e%o7R*U&W{WLrEZD5XSf-?(-gffclWrkV1tv+5#*CtS+(j~>l_?Uw+n9?ZMpvGG{%>CzxjydfLB4bA&kpO9CW>J0xVNspI}(WVkK)<+dMaDng>)ZN8;E8iD`!hcr$Xo?s3Ij8-(ALNhC(BK_0Q|;%fe!B5xQ+k6&BE%g(ZDEM8=}1wkV_@S6rGZ!qG=}WeQU$*CD0|jbv#hC)Lt)l^V8!Q)MylmsgUrP|}~$?TpGJDJ+PZHB5-oWf7xk80NZTNQ~IYVA}>|8i}z1C8nB#Sg)Pp*M|SsT!~2jRmB)7+gPz*o~|AHXU>=Og+t3I#2D;GFWdP3|8LvnYw5IDGJ#5CFXxSNsi{oTQ4%J+{~fRGe#+k_q@*meF@M(OO3%OT&E~OLy}uSW&rUM1r6s8)VJt<al2*qfg&%KU-@B13@piBMHO5RzSi!6ro^{M7dacs5YLY{Rlu;Hw=xdCMEKqiZeD|S@5&ET(XC5;@8ve6(!c~HbtO&J=$r4%-G9^$8StGC1KBAu4npjI}w3Lh$A_`Y4l#(W3Wi<?vF|VD&O_Y`_1{5$7p%Rp)SdaGX_q!nmikH`NDoQD%tr|OLyBOIWOhr>nQU;*JwkaAikeL_xZPNbS$)?n$6^#uNWWr#OistHB5=<D>%m~IUMJAaMKbrxdljrTn3~LOPe8!0(X<<;t3XG(sDcyhVUSd*Ke(sBA$r~nA(kY@pR^9O9ma?HfnI!FNBJm0xQ2RKnHo^;6=_~~nBL}n2<fWvbwlM_-9S)`^^OF_zu}UQ+Ak#?jY<<IM4X&5Y*D0zrl{OM>h|yxeNi9ai%Son-WZRm#YZU+{qiWGwvTP^?W@e)W8!5KUK|vB(f&Ez9rm7S~L4TJhKs6Sk$k{KSowtTXl{5)NB#Ri62$_`Du&ghujabUUwly|XhHY7!BHI*frW&>eqZrk*Y}6HNQ&}d-Hf%~Yij+%W)hruPwhG#fC1qf&tgIy3v5i>U8j-EF8KXAVD}S}FgviXWp?>buO@AH8*4i~&N=XI&SMKn}f`rgt>$eSkIbWSzl4%)>'
        b'C4Dt|yauJ4VKkK_GNzZk+x<Jv43K*<h*~0*Qk5D&LY+ZtZES{vWUFtbb5K<kCPkWLScuV~2+BnimJO}8HHc6vJ)H@XSgl$8U41`(`M0_mHfEFe?Qx`t*sr#_hMJ6|iy1PSF{8&nrwFkb<3vPjPqt<#j1>2!<&;@ON>*h?)f#2vmMlwa4TNkhsa0$tHim>LQD_!{2%2U*&ZJ6rk&Z%$|A^v9l+jfZ^PlzMzb5iBipxz4MA9yHJNoWTMP#!?tnzNQk+<7!(w5DKb^9yEAkvJ5qQ=uTnWBm>JBv)CGi`*dYZ)<J+X=x7x7)P^EJxbI>rtel4#}zWwYvx*OrW%ryRwu-Ooy$d{CT;kJ~pbEMhb)`qiQtGOv3%UT`e-kvRE-R+Dk@FCZ*0fTr=;kkGD~cQc_VNDjAWpLR#f^Z5G2Vm@)u~poI%2!pvr9lu@LKA()y>lp0bINVmzh<dI`YGL?hr+zS{CO-kQMnF`TZmhW2e0{;5HvCVlJJ?oTX>#n6JG?=3(Q4?>j>R`w9-F$9QjqNpZOfSyy;F#St+AXNIHmNq0i(>yXTs4h^lF6*hvrLUfsg+T!u~Cz0vrxy>xsd{>QK9?Jn3@!!5U^ITReS!cw(?npjYiq1rZ!()nbT}ivushArfp1Om=(6oEMciwHD=nIC{|__S({N>nwgACY-JluQJO}eM3_>Tgb~{yv>#Z=0?8E&+CbWS-6I)FD*Apa>)Umz(WWl$0_D>fZA3o0<?(v)G}f|4<#d#USpfuwTE5QU7mr_^?KIoNB!=k9ZMLCB3>uY8Dq5rp8BG~clT}%aO0*P3=e{{eAc=`+X%y1ZijfFH5|TTvY^em4l3P{{E$y>y))hy086mPw`E1;_rcp(GOQrQL(~ThLN)~_uTW)Te0hyJtY-2)FqsVo#CMhFPELKn5EqeXz#KfY-P&yb<K^8N+VxQhmjx!L@l=%aqeG(X-b^@ifl+i!WblO`XO*TZzVwDpLQCc+&O#@3aZTjly$v$<{OteP&T(ugFqiPxpeJ-h{Q<m;^y;|y&o6grZFhr#V`HlM8ApJ;Yh&vi+YG`OE!cuwfZM>zlT0u-`f_c{Hlo}+)Wt1iH{Q1&pBM7pTUEP9=jSZ81b=DfmDA_R5S&2=OF=JXJVlvhK>3wIJwh}`usr+|fnPm8jp+y!bR@-FNLTR;HwUbD!ZCKTTCKT8$swmr7BA#`0*v7K9DBrtv'
        b'n<<aogQ_y6tdiIbimhN9NZP8}+ahIU7~06SQU)z;x>sUN>g}}=JnmS*tqA+$B`9?10-6yiVo;ehVyMt;YZ*2+Uh}%=HTyqh<0-UbXo)nMh7~eppKDx1Nl|LrFqCSIqY;#<B$A0AtpB*^ADF}s?pHw)(veVh4d!)WFpRAt$!MnEzxeX-qMw%`Oi^l*%&nAvJ=M!~HYm_*bFz?9(#5fC%&4P%_f&q$@pwaMpL>4+^T$Q&IH8u3D2}x?6GQm-ywXO5tD5O4qA`-rw_8&>NO`<DB&*_m+vmNaiZ%%=^STK!8$?LMV>0e{@h>!NHLO-Ks>Q4t(Hm+i3f3~QFROCfVvVwcVvMwlMoUSwQ5w@1&f2?5O_TGwf2q3I)KRMxQ#7*#h%A#UB?&B}DJE2~ep$N3{PSmNwIqFaX8x}&vE@eVks_$9ky=uZjPH-W0P2F4fh7EIJ0kBI-Af`RD4!hK>0ZwmY?je6VkSu{Qa|r)(h|k8Ye8y>V`ie6A9m<I`=Vdwar3!VC6ZdEN=s3!5PGgfLwM>&vR)m!ZL4gf5@kya)-|JTv};n9B`pbUFi16|HZiLk7L>ADLZG239(Mwb8UfAI_?;1|OJf!U$*83<YAsB}V`F_fYj<^~QIL@+C-Ue&UE05%>-xK`8-ALuX^{r46iRGjqS0e&p)DGeH`RA+TVx9#opy-R{4Rdes9=_F>IYR-xAWVXOv_o4sAkxr#)99&m+8$kG&C_9NKJ^wB8z0J?*=4^SL<k_dB;ORGSwhSmy6#zP*dBj+cG3jX-#B}GS<F0Q*z=IOh)C|q}2%(|DD>=5R!nIX{G7ZKI2X?i3%dvHo>%{CXmHuYdrboc-uvJI#G;lZ4`uUA)yGLHbUz(4Fh8M;B-<I7{OYV=Ul&a%_cQ7Y+{0*b-6}MyS6Nbxx%Rn6_!eA@zvnnDWq80CJH)stCsHV5?1UZ(Qf(PdDe)csIeqj58h1z_A*r|OA}26AxcnDNG$~e@gt$7JiWs7DM|5ky(kobt0*B71VV<|O=PsoL}G%{nI#g%WQHqaQku5fh_Rz=nxjf4@wLrrD`M0ot3kGzu|}gor8Jr&D^apWRtqhZX-ZVe+a$t?Fx5;ZD9I@;OxjJ85f!9Ou}WgeOBjsOXvK*%piyMa8ipd8P?FOG@zG*6F)6mn+9<7!r53VnW>itMShlvsMmE%KC2fFK6^hDcv~48{l!~;JqHNULD8&Ue'
        b'DmG0<qgKR*#<q&EQmK`)uxdXna@bQ*wX{$XMmEN+wu-@`N<>8#%EcRPsUXJ9O_Ie7$rU3uk*GE_nwTwZTTsl|SdFHYi7J?DY?j8wQCPN%TSiMp*o;<DX|_nR$pWIHwxeLFk!D8Pk~Ee!Ql?28CaFDcQwo`4B+3yRQj;nQF|8G-F<8ZB63v25sM~7HqQw<#WtECDX-X`OO|@a7F-u8P3pCa>wrmy{td^42q}H2hCa9TOD$u2Z);7hqHmH+PwybMrTB3nA#w!-a+i6W>QECY>sM2JNrC~&yWRw-Mwou9pSz5GaY>}EKF<8Qk6xy*{3udrQXxUO)&829|LlHz!%CWYj+Oe}%C~TuFip-N!BvDb2Av8#_l~hzl4MnZ8n`2hRXw+*ZwHa8!M3^#6+M7X4#-){}RyL^AYAP|YshHU#N<%DDHcg?Wv0<#LNZOLKa=E4!OtM;yQMIJj$`y)|HnFLg+fh{%l(y7Wjj4vp5vZgzY-2RW!I7Dy);2AQh+=5TnXxkyCRWzOtz?YKwnecP(rK+WV>44W#UyG>MS`_6CNXV_rU;;hn3mQn5|#^WMOfO|B{rZ_t%qriYZZxXqPDWlESAb7BE%VuwkD#nEV9_trclF5ES3{WB_=gvQEiy5nN3Zo!bZ~ChNz^9wN?>fqAjFtCX|h%L8DSeiXy5FQK3wbNunbJMw4YGy>3co5lw}fvJ(o+Or|R~D>SIJj8$UBsiukwWQd}e%}KEoEws&AD%p{l0#IgZY@$Y>O`~G4+Di(dETG%PbhVmd%34gx6%>ffS`8wQrj%_dXwq8*YQ?sTMw29##*HPUnVD>wg<?(bTa3j<5TvRk#WGEjNJCkYYg7fMhPEiiX|a;bmQ+SoHUkMp#!}TRP;6w1lQE{oOp;M1(PLybMG{$vnMFh~M6sfyCdnpAwqh$L%%rhsDi{kBBv~OO0~SP<G^ElMn2k2TV+_$7G|aX&i)$Lejj>xqT2|R4TWV}eF)G^%OKCN%TGbm-u@z%RDl;~VDVS<YXp?H0X2k_1ZLLJJYTFwq%+yV)Z6b}bwPPqXu>le)QWUWY($J|wQYDPZ89}C&%2A~)QiTMYY8kblq*OKv*lm<;wndFvsfANEMX1eKrp2wPCT*ogsi9^ijAl|rl7mT7RufT7jiXdXn^qNpTTxkBn`vOI&}<rrF;OH)TN*;Kv}!9Bvsz0FR9Ql{Op{7&rLv1PBNoKj'
        b'tSrXG7KCVIH5Q<-MwzNjvTdxxG%*a>MAq6cg`sT`l$fwdF*Ir@+L%*fmA0*nNvj#F5Y-7*#;rl4Vv5O@O^a;QskGLMU@fH9)s2m6HH%RunPk<X3d{_w8Cz_vm9dIy+6{`D($-rgR$)c8w%ZhKVxX-WBF4p5#MP0tMz+;9O`xrkwzR6kf`eqX*_2^rHc?j88zW@4EoriqY(m)()}>a(O`?-!D`s11O`}+aY^a)Pnk|i6Ow6f9!&)edM#RGfim|FqqirorNFpd@8!IxlDl1u}Y*R6`u!wBQYiT8tTP%z$fZ3>(ZD7XMtYX;<Z4k;+Rx(&@R&AQlVz!_dq7kJAl%Szer51*5s4cN*#?~~NixopLMy%AuZIm)B*(}>_6^&Gpwl>I`CbYyeVvRH<DrutFw#lOqk!>-C)=W{TqT3dzjjA+RWw4sGn_&!Xu*}N^h|*%Ln2S=eh}tZhMVXY+v7t8EBU>_v%{I)`n4;8Jv7p5kiyJ1^ij=WvvQSa9%_gBX#x0`Qw#K51LqM$*i%1a+NVFm}ET~pwl2sVgF<7iILbj~YX)#!>M#W~R+OcR&5hgNd#bAj6A{tVKVijtdT2vC+s|K-SZABKLB&gM*+SJM{RA}297SUG8WGK>Y7STqF1&tMpR*5W`4UMG5v9_#jY9_>#ETSN$7?TZRQpvV0v{|YIrB$GzX+WVul7&JoNvbxiXiHUKjTViKWfZK2(J7+Qs%cANMQtKh%B5^Z(zYvPwzL&Nw!&tb(_xLHQB^Z*HDhSnG^Di}lBB9^Ov^GMAPm|zn@TArrcBZxp%D~D)fUFdOd?W}lN5z%ni*)aL{L~Z3fQ!3B}qg!B~)m^SV}a8)LN-FHlV3CBq=IOZAws~s|HAuR>mliOwlu0OG3>}rmc#a)B!=JCe|?)#wgLDhS5PmMA-(J6l`G{Mj*wSW@f~T8quU|Ss5uzkj)hmG}3?*A`~?;F=#Z|DoC`kq(T(QD<-WPw5Cyt5>qP`lodq@HCVBtC<Q3cm1MTER?$`?V>D#MY{tygVJ2v(wGnBXD8@E2U>js>Nis#Kh?6v=prTBfSym*n&|@IbW=2_ts#8lFTNRNb7}b=c8kDj|Hp#O!Xv9?&qO@euWUQ8w#@k>Tv07V7O`2M1O@(ZuY6=XXR@iDb$zZG%wiSU}X3{pwl+kNsv7#|zwq;Wd6&le+jX@O~Y;9vkHfAeCYQ<Y)R-;;owi;@U'
        b'v9xH#sJ68xH5RH(s)&tX)ryQ-U~44OY_Um`1tkO#8%Ct72CPMZsg|h_)f$spO9E?3F-@^sP${;fD`IHTw3}3cZ5kkxMGDZXK}d;3DkTcgluA%!g4o)%CaoB&VzNk9j2fA-ixEcH)f7@~qiEVqs!g$owo2Jn#kE$%wyl6@v=TvRwgN2%L;$wLZ5cG7qKS;dBWzkiCRA-$q77{=CL3h55k&>0qBLU4NusevqZNZ#+KppH5EW{QqKRfBTDGHLHnu97$~BU;WE8em&8pg478s*M8)I!^wlx~kR&63%GPaPyv7$9KWX+3Ktu?aL*kNX-X^nwJMKlXYR8XeO#B4@H#Vj&L(o`~&Wum4;mMvys6f-L^MItE-Nl;X@z*S8$j4Y-!nK7b8Q)~-rF}90su_+cYq}HO;S}a=9*`y6yV6C=GV@RcKM%KpAgkv_QvuQTbteV8h7}13k!fh~StfOUV63a}qN>e3mG-4o1lWj)SvQ`=@HjHaxwX!Ax(I(RwVj!fjQH)kfsH{dznA$C^Y;BDdi%J$YqiEQwHCU@rji@z^MMl<*sM}_uhEQ6-)v(Djva+(UQDjM`&{;MsVzp-ToJ^RdMJ7=eq_Isch?zA}OKAeL5@@!QTG=B}Mz)hJq)iPB+Gx{6mRS;;Mr}nzz*J?8B`P*yiiV7tB{gD3jay>2OB!2bhD&QJ7|f)Q*3_EGMvyYHflacCYNFOF8x5mcHpYybS}I6OAqrzw!KAIKO>MEYWYkfZX=0l)jG=<1tu2(;Y!=l~u(npvP%~2%m04A_V5MaR8nL!jWfI#p4O<bmt7Ac^+AJD1RyAtc3mYkFOp`QX+KMeDh=A7Giq<t2H7R7UV`C<xV#eAwm_<@nh>Jy0qflEK(X3QhsS-`Gs<A6GB_%SNj8it$*eDd*u|%^Jmdv0lCfX_`MJh3|wQOryZB1xJX;By&hBY)Xnv|s&mQ<BCQd*R=EftE%ks~5%#;C+?qgj?Mu||Zcfl(D1EvT)qm9%S0!kZeHDVZ#lZA#b})--KWQLJrZ#@MN*O_^GSHKR!}piCqaVvr)NR3uapii)<$sy3pj4UMSUD@CgowSu;ZHL;MkCeqm1Eo!S_vYQd0+ZwEER9i)8)<as!v|2S|S`D;OQMTI?Xxb*Sn?%_*l(vbmt1>OB7S(MFXscw!g=|Q(GR0{t6+j6REe#43(zQw<6v~>6YX+=E6p>kgrb&fLNJ>=0'
        b'Rk4~C3_zKcGa0oAT8P_3(yfHmVz$K<Xx5FkX4;aX*^?_32}ar?EsG>=C6-AgVu~Ulq9X=EG;C<LjT+daL|aDMDVt=CNo0b>V{BPA%RrF<NGMP(AdNJt)n&CInHppk6}Af2tx2^+XsFbdHZ`Es%*w>gYK@AMXsD7h7>%^1VPv*3B+EjUX{=b(YACcMnF>uwWM!sUD5SQ=(Y7^;#-i4Yma(GLRY|suX$d0HYZZ+$(rQVw6^h2hnADiXu~KassM?EI*o_4i#cWYiG*N6uvQuWMM8-2JDic_-qgpn_h@uu+QcF@)n?<y2!eDHa##JO1n<ApoVj+=YG*KGNH6=+*p|YbP5-J&^Xrji2jf*v<NYtffY+Dv8*w!ev)Rh@4L}N%vOJuVWB32u0S(>z&31Zr{n^>((EUmQ4%+?X2Y8p%+$z)qJHc%8xV@SfVOK7zriqu;qQX0(K*tR2TOekqY(rCjZ(X(YHsJ4oYt+7JEX(pQ@lqodY#c10~1cpMHCW)pYX$4_Snk-veNlMmgN=sO%)+-xW)~GhkYg<ENOv)OARul-$Qb9&G#*<98)QO}k8Ve<3Sg}~5#>D_hXtgC2lm^ntsfm>$Xfnx_Qp-i5Ng{wkhFFad8W>QO2#Hcj5Nb%;P{kO)nlXz}NfelgG*m@s#)P983aHw}u~RjXDk>~(WQ8bHXoQ&!2$MvaXsSr57D;5WGcZk(jbg=VHqou3tXoBsV-_tS2DXbD&{!)=EV7N6iZxNTHjuO}M$*|$jI7j9Rx4yhjiUgzG$FJ|fY1pxfhGddO(@Wq17?yzDoTk4)M(Ly6G)nw84?;Yq@pVu8%1Q>MJ9=oV2z;?l(ve|QEU>88fhk|(H1hBEvU&&tzg*=l0`9C%}mUpl+?ynR+~~$svx0ALPVgm8qzI_En=;it(C24wy{QOSgA^E%oQ6<G);+Q3RO{+v1Zy#(^QabreY?^jH?xtwzCu!uv(_VtqC?r$~LAEZ6upfm5UgWW*ZudX|)?<)f7P1MJ!WPRF*4LR*E)F6l9{tC`f@K(KOo2DNVH1Mxho9M2fa;rid-3(KcIcl9i#YvlK#`C7LpZriGbC)q_Q_fhlZSQa02xYZR5EStdqS45lclv<pEcD^{UYLMGbLnzJU@%terjQ3*38nrVt4B_h)-${=E~5>jm;tZ7VY$+nGwnlOY~U}i>UvQje=Y7G)*ZK$zEicJ=@RFf+kL|Qel'
        b'2H3D0P;HZHGE9{W($TS5DAEN+FePYM$fV4&Z9zuZep?yQEiIBUl%PqdM3A;^MQJK3%}T=~Vq|Tti(^>{lEevR7NV>fX-3A`F^UZ)#U_z7VWlZau+~dvNs9?(iqs_2MXHFQC@9oq8A~)&5rY^^l9on5D6(rJ4IpKSEHWl!q$t`nl*3ahX2#f}Nj9-XMv9GOfH9*cO2xJkQq)C8$YV`twq{d8%4#twRh6=~t&(Obw6+S6QlnICYXVs<6j7ppi8Z4ZiZvx;ShPeW%}R?*)Y>r2%4=+^Nu~-LDl}+KBrJl+mT5JyMHy&<WU@(xsA-ZjBvgVmSdF7w6-64Nsi+F37tU<m5iwP(2H4TDiA-U=?Q$VJTHPZ|LdMWqBBo<PU}hwlvnaHhF<U8RBCJ^2nNY@PF>KV)v8pzWjf#_1qisgpYBCy0s~V&<#aWHA+cjfEMu}}k)=fs%T2mCpXw9@(*+#^SRt;lVt*J6lTG*mAjh2nHMyM##Y9m`nSkoDZ%1lKjqfIKsvL&W9Sty$tqf~1mVir=NWf3%qHfv>Vg%KMTnGt4|%xWQ1YM9$46vUNL8pUWSvuKiyNwQjv2FY!rqH0S`mNrUa*wJfEQATW$ixw?dv9`3@mZM3rk(&xi3QWbU8JVQ1MPgK$nYKoiB@|JR(WKgo8ZktcWhS&(Nj4fFRHBH}RWl@QM%LDnTV)VMva?yDTTsetSdfvF*2OfYEn5<iRB2dgVvVTS1+A&EWtz65M3QM}i!BngmaUayq7aQm0c~WOT1!w&%|fZHR!x?enKW9WO-9o&MOfI{5foVlN}5q-iUv~5(p89~TN<R+Dh*L+q_I(3Mu@F#LpF^XG>x=vD2<jWG7^olvr`Qw#+5X%QB>GcQj1D}Of(>+6eT3M!YHtsqg6?)Y;CBuwl#>`T0>aWTG%5(rcEhW*sDflZAA=C6(nOM#7#k>i&m2>V`?@tHnM71)LBePR%{y5V_AiymI}tOn#pQ5qN_Hh%4V%B*{cjunN5|Alvy&h4798=vYOgfWU->sCbf$*ZIfzNHKI0E8%EV6ZBbh`H8v#4QK=&pip_w{t&2u2WVSZZQEH0Vp|Gv6rYmD9Sya}b#<qmkjcsFXSk#4PQx&xeR;{RHjf%x=BsC4IDVnjVnrm4#M3ti218jvAjS;phMYUsE#<6Izv7pSVEL3f2G;OIYR?y6vfk+}GhH7loS}lpDO`?=i*wV7g'
        b'XxgmMwUKNx(XwL|8ZEK3TSc{K+ZZxbT9T_ljTIKrttDcy8y4GG+iX^oM64)mt&FXjrV84HZK9(FG^pEZBWj|yHKN+lNDu~-RFPv+rLe4HNX<r3nwmBgZ3(iH*)?jjYY|~ADH<^d)UAzeF)(GRnJSd3H4{>7ghCXR5mZraqhU70V^LNzR@g17h-$P6l+{~euqe!>CXfSKAlpT48yYqZi$!EKVuY!)V^J*;u~7+Vw3Qm8ZH;N0V<y<PWRn7#Qf8Yd(zO&)7?zc-G}y5+5=7RGNmOeTZHq;=HEokhY;0Asv5EzuO)Qo&t7<Au1Zx^t+a`@{Y6_cVp;TL1Hn2j{5lNy&R@*fS8$`<64K;}qV`F66WMM@j$k9z$#;pO3w%a5|qithiqA02>V#X~SYBf<=H5xWHqgs;&wk@K9#;jVTtZNq7)e)>wv~0;X#0HH?qiCaMYBa+eGexupG8<6L3YKlLwoOKnX`*BlN*I8RQB1L@L`a5eF_vmEw2@M3LfUIZv`}r6C8DCrYa0y<Z5t63ZH-a3(XAS)n_`8eKqRGTV`^h<re-lwWJsn!Vhd5F8LZ1Fl0}MXYBb3<icMsa+hZ9ht46JjwM9{iNre>ISW_!%ZKbe)jTFf;C<Mi0L@a7eTQJocu~yM)HYi%ytwEZ^&5Fj58YWO`nY0R2Scxo_P^89@lOigO8Z|{BlC&7AD@@iT(g{qAl94RJ)Fe?chSF?-HYplX%OxafhS;=HL^VxQB*|E$$}N^gRMD&^O=c|{Yi&ZL38|DIZ5d&$8&buzYiTx7T1;lr(?O*(HH>V{SuI8s(w1gskqm`0sF@a8Qf$=7z$uxfrVA;VnAA)xkqRcDOKpP2qPB?<hT1W+OJ!0tm=hq7N~1($Od^9~utgDMi$qkmNK9;*me|`GlNt!DXxcVy8Y-sJh=6KJXsiHOwToDyjkIE$V#bphN|s41WTIwbT9Q`6n?|CPDQs;OipFT!g&4_<L5wEWDza817_iJ)Gffi;N+VkdYeun+Bx2M=S|ZXhY8s4NA%jy*WVEK)rM7~xky5g4w9HnqOABDd39&J$wrbmAuqBGcO*Bka)Ye;7p`?tH6vB*}OGT!MD@!!CHr8xvS`<XgsitNXR?LeO%EdCWgiS(5%F|6~(Y6Y!8nZHJwI;JkhT08Aswp-~5g3yjY?{W^6&8rXmWB}pOxDey)Up&wh^Z1xCZ#M`8B~c(tVBUV'
        b'MpBblq_CBVqa~1%X_hF6rIeXS#A+gt$*f~)i8V1x6^u;ULSiOh7}`r@w8?8~YfM^X6eL;()J#T1g|b@4tTm-#%^Dy}5v-dnwxCrMiA|DIAr!4dnn<G%Ml@3lZ3dGwDT2n7)L=r%nS|5?p+ymdl&oUN8(1lf%QZI3G|2|lCW}VNMM*M-R+D2`#0Z2*2B_H8DVY|<Z4y?pZK9S%Y;B^5rUYo!1`4FHqho4HhEh?qAW<eUwG<Ij8zgFrYAa~TBr6k2$q_VCQmqKI2udcRX^?FpV@0u1C}^RQg+yCP1TZvEl7J)-Y?{R>Qeq8~DlAy68pchumZ+*N7O@#HYA`aW6r!eSn;6)QfXI?rkxY|G5djHFG|W>N$)Xg{T8jmX7R6|&ii<&FHj@;IO$}69jRX>j8)tQJg2fn!wFH4h8yEvdHZ~b6X_cguQK=@tQyDa(VwngQG$o8cM4BksDlHoUXxPzWHBpVCu&~;b8q}DX6|AMGq|9WIX|T0rmdY}XBFT~>meCSb6lfyWHBu(n$p)!X#YU7vN;GAPEX1*;8zGq?8JV>ZB#TK=tSH#fWtxI9OEHb8Wk#adrf8^UnG<HjTLnc*iHb^8M6oa|l%&*2W@u#-M%g1W7E3Y>gjm?Ewk<M4Hm#D$Y*}o|B-=?WP_&ClvkJ^@ksD@E#?%98RkgJU+8Wf7t!=ez6|+lVOKQPPtjroV){|AVZAGmZlNn|*m4*{7Cbrv2ip`lLX&PBAR<mtHDPXo~nFh2;EQ-oYSk)}sOt6tMrb0w&NQ_c8YBX4k$WjXh6lm7Q)hcR~vTYdKM#T_RZBm<U7A;X&wlx%5nXMaRV_4QTMAI0fX-L?sZIx`%Y8nk}HET4GSu|~oC8@HD31u@jnWJQiH73P`l*3hNSXNTlqJ^VS24O7GHkGJU8znL%8)TCZk)))xB1XiT#zR?|nK3D8nk>Uclrs%5qZ<)LGHC=FjR~Z&ZH<ja#ZjtFGR0XfvPrR`ENdlZ%}8XznAoBkY*{T*)nwIaHq>Kl7RJ#gsIj&Rh}bnoqOqilY?{WbM%Fc~6|q}mYK@9E#>E=ZqhoEP)h61FXsXGPl`*I`2qMG@p^-?N5v*+%rrR?LL7Ft%F-8)$n%fi!trTsjv2BfJqJ^}Ar6`z`nWWN<OHDM$TTQhpBO^*>Lo%93rin8x8xTw=&>50NwlzUnnU$23BG@F2pi+d1GKGeQ#$>`wMv-P{'
        b'!)DV-sLa%vWgBLcWHcKUgpD*A8z~gcNl~KOL}Z&4GK(2$m_cHqWLimOlA|DrLnbj8ifEFA$e_rkh6!P1k_?kbnoyFAL~SytvNAPAlSa*HG?Ge^*wJDH#8H{3(2`~pSg|WpNtJ~wY!qzP$ZaaNl(r?X)`7HW+Qqa{s*O}_CZLK63nNn$sWWX#%t*Brqf~@#lN4=}OH(D9l2jrV)(F%zf<%pIh}hUQ5Tv6>p(tsIB(#l^qEgc=RGL`Xu_mEq3Q1s$S*979iwL5al2nx@P%Vv;g$-<pGSekVr6MdWqY{)zu}!csfh1!jvKWPl7{(?76lJ7>NwP#(NT{(!ib!m!Euxr2&6ZMNN)08gqiD&JqM-s7B(}j}O|**vf&$8tjWB_dunDSJWQxly*#=P(K*_TaM4*V$Oo);igpgE4Gf1Y(Qd-4~EP}9$OBS0;5^Y+jwroj)jKUd`ZKGrrv~61k){9hP+eXETu5`7HMmD2rEv*c;#ch(bR@y?evjmEo(rqhfR<cpFTN@VD7_e3<lTav*Zrsk4X4DLjCADl~l+p^#lESvxsK!#5)h(zf+Of1zt790|Eh^b7X&VsPAgb9zEeud#R>mo|6lSI|M!`yKtk|uFWvzg%irWE3)Wo%B)KYAgwKa+c(ko#rYgQ39k+R8>&9PV+qg5KxTWuQJ#<8g*X0|JBN)}o}Hmu4SCe5{Bt0j^UvYR5SB?~g6Qkcav8jDsfqiWWOv1yU0wT)q-m9R-$BHD^t$yU)!)TYulCe5WyrJB~HuvCOtgt8%{TCE#xwFWdyDvM)mg|;=cR9hya2_lt>YBeO9*vv(gGLeXxjHDJ(Adpj0VuB`1NM$uPq=g97GL)lOqAYC&jU~1u*v%;^wFcW2l$&ZbZLx~lEmX{qZEG^dq>ODdCd`zYMJ1Y*j9VtLRg%Lt3k;Ik7;O<*D?zcEO*FGeK}yw<HKLOR3>sOXt&E1zXjrl#Qq_^AEUYNjrIN!fX#}%s6t!ZKQK^*}$pxD%ra@V#hP4R@sI0XTnX=6#B%&olBMFQRO%R9(Vxl!gv8+WDENq(+%F@L(OBq0x*&(%N3O33amA1uUK+<fjjKx+%YR1S!Q%y-Mz@{mZ3d2^$t+JafvZ^*pwUsK^8!CfZh}uOqQLskUR>~2w6|z>cYYMHZ+Jd&K8&<Mx%Lr{KrqOF{wQSVQOd=UAl*&|FTVkk5l_oYxwAk8&tu?h|vS!L='
        b'D-EqprZlA+OJg$F8r5yGMO!jv+et!^HnPf<lAARYMw2W`O=1Ym>$bE}8rx#6RGV3|QdyZy*-B=hMX5B36Bv>RFhOkwEt#39j8xJ|v8ie_X*DTE$!LibGR2c*1#Od2Xu@huiZG_kf+`83n5)aUqa_U57GhxtnINWPD1sI<CX~{}C|WI}P;A7EXxP~-+fi9SwXtfMl+CqmqH3%&Q%Kt~v4s+ip<76;r7eV3#G;#Q6@xUkP;5!5vX;fBTWv-*Ei}q238QOS6|@bFl~p#NwxX#D17l(!(=g4cT1`ealL|IkW<`{>CfcNmDVi(_A+%d$Lq$_Ivo*CdMWE8cQqdz#GfG<|Xp-1VP!&O{lWIySHjNr(g3?&oO^Ga)#HC`ekrfu$s+C58C{~bYLJDRjX&XozQL!s(LfDmB#HQ7fB*hXNSdCbywUbFxNj9L!6h_RX#Yqq{)kSL0U9lR;nMpFSV$g{)h)~$5+ccpvT1<*lGbBm_#<{54DJY8xB2r8(H84dal1(wTOlwBTv=-4?ENY`rZKBm<ZK$Jdt%~2Kw@f1&Hkef`q^wxj7HzVP0+E)b49sg|YbB|bA!`;^DBetRVwpoxrLv;4OBk)FBBn6Aw?(v?hUZ&FSyNhMmJ2~`tph7WNw$=+CW|D70~NB#DFH2tjFSI7(kTpSNs?^MRNo=HefP`DGbGiDYQltBCe>MyWiu;kNGYPZTbpV!Y+6mWf+*UJS}HMjcE{;ljiS~=V^}g#Z3T@*Vj_)2m_?zLDMLiE6wxJ2BD9!kGAX4H2E!XMVxW+$no5MlqRiE@TQgM4Y%6R?45~>Z4O?R?Y}K+xG@D>kMwHYkvQcdW%Sg6MGTKn4Voc36z*QQlip8`|Y87o%rL90MVhOb>EvkiEQni}FX12^kVuX>D#A#wmGHi$xQZf=`%rR*xX-To0CQVUnSuCYuEYL|QCeS6LYBDLaNn#MG5K)#hY|V<3Y$aCP7P2;LLeWaaYRqj$%!?AiYhtmbnW)XHP&I6Xvu!L>R>rDhDH=AZmbBSsk*bU(vs$f!O-!Ojtu2_Ats2I)VysxSYa2<FWu`!A+6-G0N|ctCO>Jt;n39YIF(xFo8EqO-k)~y%MVg6|TUJe`DMqOfv{<6Tnp-UqMWVEZS(zgv6volCXu+izwp(mbZ6+;}Di%huvu28xAc{<}Xp1pS%`Gud)Uru5#FD~VVWP$+Mubd+X=c&0WYjF9'
        b'N|6O6wyeQgtyv<>Ooc+0A)#h0TE(*x8$?#suq~-As->{DP;5!Gme5I=D`}Nh#x12bjHPX$vu4bps<5DuBTHtc%&m+H*p_Q)wyKeo(1?j+Ws4g$NSc{hsWN2?Fsy4CSQS$x8rqE7QDWBCX2PRITLofdYFgEcS(4N=RFGAcQ)6Rj&?#w?7#dk@(?)FAg)&S`Qe?si+a;#cAu*#(DBDU#Hnf6FO9I5TRjn&+wV;d%rfD%MM7FY3rMA?d$|aa>A+t$aYiQQeZAG&UlUl?vG#eJgD`YK;S*vR-+9iY|ZB-SGqLD?E#!SYcvtovtX{|JaN+pFckv0(`ffh+ctXQ%lEVWwAVrsJ4Hml|k?G&wPWu>IlF+{6oP^~7}XtgC)lL%Q%&1*IS+LTLesM=UlYeZQ^64^Dg6KO2gTAGM6HYJi2qhTRwO;VO5Y*r&}7BOwHs}|NxYfQ;$4OCJTXhUsg)D*0P62^rYG6a<ksx4GoCMqn_Fcu>rswu2u#*s|X3R2h#Q&Vix%1bnDmW)I!TQxS>K`LyP$cb##mQ+D#SgJy8LYS;oqAF#yQ$(X_stp)Tt0uE7n;RBND#AdvTWK;Rp%z(Gnvr7EjbllwBsMJ)CNZ%n$`OWU(G43-Or)hEVwDEcVKilw(IyKsVGSBBl`N7p!bTb?GbWL(42wi*u$0P3i7^<>F=WQEBxoqfF_lXsl+t5p+ftb^NtmXkk)@KvRFxYuY?U&~$dUz=qH8qSM5bwInGBhl7}2PqHl}H*nQ1n~vl*&D(X2^g%t*$@)Jd@=B%;eHESQ-v)>}4YEi9!8GR(*<Hd30CAPOTPC=C-dQ6-Yi6xwLe%1CLDY+4f8G!+|U+eH@ENtKNh(Mq7nMT(0CiDF>VD27T(RF;h;q_H%kW`iSOqB9L;HYCO>DYIgzqN70wvSl_z*ux4zsY)S}45T#_#V8_a62`Q$A}dT`qR6Q!WJFTfLs2OWwT)#>8pTnpiCB$dP?p6c+fda_s8NYF%4CG8B(|2uL{KG_YhgyJ*fcGpQdY*c#>G*!vO?CPvq)2F#F{A*CJhQ$HK?jcv9XfIk}O+lH8V*Y5YWO_X{3uvQj)~QlUbOyQo#`vnl-VqX(-Wb#KjR2Nw#7|XwqWIV`~~Jwj*su+KiTIWTl!~M44G73Tg`5Vz$!R5ep?2EsBUtYPL$5v5MHysIf_n7&SqNjbaU=HY|*gsKvI#YQd_KwHAb;'
        b't%|g4Shm<D7G#)YwFreW+AXpzZS9WCqLx!+n*>y8YEqg~EQ-v_GGk(ym@{JrvXoJ5R!UYzqSBB_21_*}ZDUlnW?3nfVW6v9S*R+@WV0zYQV^E3lO&QXvT2klw6UvUSt41mMJA=03dv}QqiEF1l7!eJCdrd+38dL6B1vO1nU*%9NYrSojGBW@fs;&(nka0RDKRNyMP#)Y8B9t_ZK5fIMpTUi86+8CrlTg436dcwMJXX^vNBrB5tfokhM9p=0WFebVuWN^(qfsiN=Q+W6dGc%6v~rhRx!4j6q%ISFi9r08rqtpZIaQmELx;dK}{Gckc_lUEQ}Q-&5*3YNs3D}3?#9j3mB4(i&-)Zq^griu$Csxl#wW@lvu1r#T!Jxl+mbZC}7$(in3LbNQNxTQ${d}7E&>2!cn7RX=cJC!9#4LCSqiOCW%@I6JutQg_%YvAdHxjiZY=!2Ad??Qc_!E8yhmotQy!eQ({e-5=ewXMo5-ulr2e?M8yG;Ql(R3*(i}|G&GWA8el~uP|;Den8aEU8k$Tpppr&pqEeDA3NawiC5>5OvQb8?XvT|WOr~jI(V2xXn#rX?l4esgGDxX3Y@{Z#T4u(^D*+^iv?P&anKsc=X{6DkX0VnaHf==;OAL*T1)-+VvSkben#r`rm4wz!C5;pYrZPyQY?#qvji6*$(XnX=D+Vk{qKb+$29&nS*(xGf39?j`t2CPpHp*>CRV>&kNk~zm%^IeJ$pbKo3?yw7WD>;5i+Z{@(&UDsHX=h7jikt!+A(PoVVNw%$%s<fMk861B`Jlmv9e_WFl4nR$x2lWq>-hgZA`|<Ds5Usl4KgPL`p`cDHzhy(J>W-lto0wG-iqojcmfGDm0A9WYSVGOqMbeC{ZZMjVWnlOc9kBX&NHZDWa0KDQwcBi4i2tELO&Y7AjLLfVHBHN*0Y7l%^`gZM14l7$U}vs!~#;Op3;$F<508SjBA2r5dP3ZdF{iqeihBEQCRzYH5ZvF_@A{jiC!-)L6DLp$x=|i6j#+3o?-?LsD!rSv1KFn=LjL(xS>{p*EvMNLn<cqy~!&20<Aph$JYpG-*W;L8dI(gHqEGHnV9=w1Xs|K$ex2MYdB^U@0JJC}fmFB{M1_l^HD5Hlq<5pkb>*ZAs2m8&H(6*_pFpLt!SFDH=i;Q4?v3X$?(AX^~A!C{~MFvJh4h$~6U+$)ZweB2Z?4!6Irj(<H{zA+$qK'
        b'q7zJsG?q(5v_v$JY|9wXG>p(|8WO<Bz3p5|YEi6O5-BuMh_SF4n2JcF6jE9WHqo?2Y=N~#BrzC`qL@Tkp`<HOYZ%Hl#SKQIOBJ%UBoLCsF|cNe5Mh}cVv^Cel7y`jR4qwFC18<cY!YfQQ8Emeizd<<8xtvFqiC&VWCUYdOeTd%0%T!hA~Z56)FKH)(V4V}7R8B4Hq6izVV0^jVyU56tQ#iNOhPg#D@bA!Wg?3j8d#Eyk{U4)vP%don#nN{icCWrCfLwZB2A5A(PI%7!LVqGFif<Pk(m&*szlRCr6VL}(`~9TsfD1EDUA}%XwuBpBw8e7izJ&tq{Cr+TDfdiDqeQtS}7`KfYFG?+FLaw(MeJg7S6g+VKGLviYqiy**3EcOgEWR5>qJ?NJKD@v=o{u(q@&E(=C>!EN!)rlUYhAY9eIYOe}(CQ#M4BXo(sVEXIu~X{E5p*4tRv%&ko$L}9dzwym*M8n#l>jMSE7Ovq|0O9`eT!KE=`O}2v8X4)+ws!GMIfKpMWNs_W{jZ#>tElFZcGf-hEHnzq}wY8CyroytpY*CE178ZgnO=Qzen`GFwiY-QMMPqHFTPniDu<fXzC?Z8#L0XsvwG&!x3uIQtv?*4@ZIo<cl@`HR#%k7-R1!qcGS#A4vr96lt(ypKRkdpwg=<S_(_>(=W>x_zNU=*>Qz@j)vYC`N8kM9_mR8!CCQz(0Ol1PL)~v0vVKG^$DY2H2swB}fyQ>z~HI|c6QqpWDq?XK!ENI4&S}CNAW|cHE6`M(DZ6+y#Fw}`OCedbDlO&BOG?rPjO|vbbWwcFNBWr7DYi5O^MQxKsshFn8tYnpflCZKQtcA5JX*5Y}k+4vjDlk~cGi6F<HMSzu!lNw)v{21r(w2#uOA)l2Y-*!aTVkSNCbR}h)g)HUX&9SYwnZ~5FxF<M4VIQ8B~nsWv_(YOrn6OwP})S>LTyhwf}16YVw9;hv=xP=ZL?NwEWwo{Xe%shOIeg<i8j<zN(mBb#+faqlToZ&HKj1v%QTpcR%%LwnvjDP1(eckl$ExUjYSBWCYp?EV_4H!Qqb85+E~e^XokpA+G@t5YD|VG(J7QPr7|{Vj9XJIwla#vD4|UjDq&34s6~{GjWT0n5|&A*V?<3UHjRymCS**E+8YS08%AR!f=a;>3fQ(OL?&#eGf{@Hl(k@{q^d~Tv2Bto8)VZhYZ9%2EtE-_TMFAG%xVfY'
        b'L}n$C877Mvg_3NOV`AGDnh~i4SkaPcBw|Fy+Koy<q*;>|)|54{C0hW(iFB>TcW#uRtg_Ow(^!c_v^9#_q_JwqvdAd3l3+}cRbwkFG?1mLHLWI8mPIIIHns$UN|f6urX`zgirHvw5fU{GETt$lq+?WtEYl{F0|c2&S(;R%LdIr|8phg97SPItk+PLwqiWG&lEzaOqS;ogY-ucvv{=@dCdyQ5O4BnzGf1q|nK4a~R?V78TWS_o*h!4jAw)$QHAJ&$+i1|ql5KspT-L=_h}%SH(X3QfHi`|TqY_4xnGu<>F;v!)**1}ysMaxrqDU)JMuR4_Y=wk~pfRygY>{mVwu-`<EJ7q$(IqoUS)nbX6^Ns1F}9M%8(USevPQ*hQrQ);ZCb`*8rHC_rp1d@hHO<eqMJmvij7*$5p64J4Pdq#YRR^iSesI_C4#jWw5DZhYKsQdrKBk-7`BbDmcv%VYAbB4#cIX{VMa(XYih=mZE0<67O^d+v{q|bmZLE?O4%!7TMd@Un_|g|Ls+#Mwm~!&iV2%pn%YYxtwzLJq-C`zrDTOGSj7QYMYhJVtW{x=C6Y~=v}#tx8o=7wDXm7vn6g_&vSpZM8Vyw&V_3mOs*70Khzf>iHq>b}ZAEC+Ld1ls3shr8v5RWORN8@Tg|wS1YNnfFG-9QVDJn$)Lu%PJ#TwHpFr_B6ZA4p9Qf-a2YedS)qZ+CSZM7Ph#bBn&Y}8XoC@V6XQ*7F@w#J#X7B<G(h^?$us*_^2(Tvj)QfkF%G!;doM#+TMVN8IDLa~*#0=CAM%&mfkrV7-}S+-UMtktrxuu2rrF-oIqEhaXK(raR|YZZu#8nSI^Wl>WK0D-1ywF=s1q|0MlHdIVv%qnY1wPl+`$_pB{Rcr%fji%KrG}bK8$}2|NEwQ$ut&-Ag#cV4{M6)TIDVdbj6^&y-v{uH}jj^h=QwqglOe-{*Sld>%jct=A*s@7&8lpCv7Sx*(whGw{&4$|AD%7G?gBn7KhT2S!D`uvn1uHXF)v`@V7RIVJ#bZf^MvbOfF|nyK7_COEg(8(Hq^680v}!DqDuk^GrmbsZNwAh9Mhir38YI@4swFIHBpQ=bHiWH6)(T;yz@rUJYTB{0WUZ*S7R78bwrayR*-TQkGi0%-tTshiX|a=P)*!1%Xf~qTV%uV&Ewn^d#@Z}xY->?bqBhD?O`~eHhR9nHw5e@Xvtbz9MM<`zh@!-4'
        b'lv){Rl4dH6R9g~j7%O7ZY7!8!WKBtJB@so6C}z-YSgl1Rq@uMJ(W4SkprY2biJCUrDoHleQ$n?&YgM#1NZ5;J)l^$z)LRv;i(?uws*FXdlC~n%qOFR|7}P0>8&;+*Z7ih{$*oGoP{lG^D>9giB&JI-EG4vwZK<NsK@^%ZHc-Nv0$DR98nLxT)+mxi8j-3QHU_k98kmu3H5f@n5@x8;v~3#L+d)N4h>dEB64Dtqu|=|)*o|mHL<2!WEg?uPD?qfXX%>}=)hyVittQM1O|h+l#U-?vHcewlSp?WNwoRic6l{deV6|ezSuB>ZQ5w{0#8FJ!7^*Q*8J3d82%AB%SlY5yvY86YEsRjvWwj-3MzU-~DhO=bZ5vT60-J2jBWfy4(rU(IRK(WIYfY(b6H6M&P?aS{vTdem36`TXMX1zb*xD^7m7>{AL{&{<CWg{&B`mf~mQ-e9H880*X0}P8v8XL6v9zs=B11NVZHlT)Q7IDHSVS8YnwxEjRFp|#Sz{)~q}nqwXxJEOh_XgaQf*PNDVbG`sj^yDY*sRvmNl`ek*1?Hn_E;Su~w;BvXO;qDg_o}OtfWc);87yXqsh}jTWg!!Ai`wqb5PNu(r0S)(t}2SS=ei8qGFV7}}YNts6z7Ax2Qjw$#j_By6_DQL!Z2O`B~N)Co$o3epV}M5O|a3KLaE%2o{~q|{AJG>XDaX3~RVRI#a|&5YVwOH9m(nP}N%O{Qxb5vnanw20c7krA|(CQWT-Vv3e)SlLkuER~T4jizK`LsG1btrW^;)wV6FWkqPVHZ~h1)MH_o(`h8u**3wpO=hx2R+%QNZAAuF6{A%tl8Vzd(X?A8gxg}0ii;a!X0?sBEfH%-YiKN4EhSjhB-)j>D6Fgot+rDcK+TfHQ7ED{ZHrBnq>vQasfJ0dSqel}DQtyO!zGqxrDWMi!%=9Ah)T_kGbTkC*{Mj`M3YgljZKqnCA5~?WsoLhu_Dl|woua0rnF{TMiWv~D+wl9CfiYJ%_`Ons~Un?W>qCcl-kBCZ5wI=1~w+dWXU9@LS_w1QwXfoP}Z%Dsu4`BV`#0kSOpqMSeZpe23S*Sj3r63nX#p4O{)=Twy2A1Nw&dTEVeX|q}a8UvnXQ~uxe#CZLv%kR=}oVskRg~Hq2G4XxkfMEm@Ieq-nNMwrs3ypr*!F2%8N?!KsC2md4eB(<YEhVv!{_!B(Q#YZRrlqFYr>giVSX'
        b'!j{OY*_PHD0kyINX%^Bd+O=sdqiUF@XtAShSvIj+){R((rplnK44`DQCAQIR8cMB;WsNNn5+P$kNvTaHwGp+ojjLgrjgwZBWSMIwu~Y%JwI<lMqOpqwsUtF|)GV1R&f6VUG*uRhW|c)^qiZH$OIj?WQnHNOOw!vHHYC!^TAGAqpp<CJV^Y#XV#uMjqKjiF#WPuzjHcFGN|P&S#x^!K+ck|KsWoF*+M;7*rGrSAh-ie<6xfy(m9>&h6G)RSq?WO)n>MV<YHZd@O>LIb5jByJhDEkk+9JfwskBQK6vk5&GPN4EqJ&MAESeNn)h6171S&Q~Et3|s0)~y5SrAr9G8VBGnWaMt%qYt;mQ1E;EW%<-Sc@g8qLN8vqR5dJSd!HgB333NO{8U`7OEmFWeO~&K!S@i7%`e_Xi2kKG_f@aSWzuai$P_m3c*_%l2dBPn2;r@MM;RZB$F00XtZKw1TCX!u~lp&wWyOYTWZOvGBgz?Yev>nLWxqEL}p}^N?3tuDJ=%n*=e<G#4MUqHrUdnR2rjeVhJ^9R?@<S6k^8OlxD)VYz4Gttz=-L)XcRe4YXQ~QLQF6+HGN(Qo^=oij|a5mct6eQ!N=<n$~7wn`LU1wJBo6TR~e=wSyvIm4TJ1nz6HFv9?yG7_3TURI0I!CfJZD$`zYdOcJ5B8roY)rKXvbVwzZ0sJ3K6B8yp*BUEE4l#>=z)=FkINm7e3CN!BOnx@4vH8Cu+EX{37mdMJDXtpe4RYusxY?fA)ZB~|4#>JRvG_a7ZWZ4rou~x%oN{y+knA2l2mO*P}Vwq`dn?}W?)|HZ4BSmSJniZlX8d)Wp8A*W)QJ7L{#<D?D$t^b0Z5s@wi&3PKHYkNntZNBmwOEqLY$-)0Xx1_$SW>a1wGoVyELhZ8HG@&8Fw(<fp++jx5Cm%`q|+23l`2|-*x5Fetigg!Bq3@tSf<Kk+7V3wOo~Me$k|k7DOs5oO&CySu_lcX8f5`QB-xs!6v;A^G&3gJD3U}-ro|PAq)4o)Xr|08%SvifL1q}uHEFUcHL_A*+EQVR$}C8v$_5)G$+axiD2b_-OJuUh+7V1P!jiE}#-nP8ic*YQ36><#HZ*CCg2}Zt5wSE)63G-(NHA?BEjCSy88Q@UmPxf5$zdZx6q_UiV<wTJ!jPoR8cIz`w3|th35IBc6wNJ}vl)WYCc!AoNkyc}l_-THAT={6ODH7SEs8NE'
        b'7Ncn*kt1O=V`9w8nKULy#)zzw86ieUkR-!0XegvYC`nBNF}5j$n-+?V7PM<%+DZ#3B&5d6B3fdaM$0Q8ZAPX>l1;3NuvE)T+XFOhL^D%0qfw2D4WOXGW^F5EwH9cl8)>PLqf;nGjcA%{M3pkJv8b|5Ofi8F#U$C9kxD3|N|q?o4G~d`L1R=|GQ^B&B_tq=X-TGFLuie)Wt(Yi(wRgxVN9Wk8x3nJO4z2swHs`0X*8u4B12mRWQk-;C89*6QUy|2D#&d_TQMdvHc=U<Hk#XISZy@XN;RfYBT-<o#<esymei40W~wEqVnq~NN-8qImL{7Sg*K%bWRZ%^w$yCct%ZrUXd1SmEZU07*4UzrQJJk$R9e`~wwqF0O`B|nr7eURl}2oV3YbZoHl|k1EwWhBV_4fPvZ<+|TV+j}&8EyG$tJ~6ZH#HH8(VCQs+pB4sceR{lWG#yl(q$_w#jWttWi@TnW9=Ph_f|`37Dx(V`8Zw(pcFo5~^s}Q3`8nn_6L%D6DAPYT0JfDVnL0Z5Uf)NR6?zSlcp@W~vJnwkpx1YieyaplPDmt0gSWO*O33Yb7LYA(=`Nl}c2J0)kQ|mMmz}n^8@cXvl_0WwJ7jTT0f*$|j?1&6+K&w8jNQqQw+s#>ul~2}}|jHc^&LLuNACQ%Po(Mwz1%SxH4Eq^Q(oHd(1CC>lYnnOcovwrQywD#oJCF>6LFnI)LiY?jofsgabDiZ+cg0}?|EV$dd1%*hy}vu2``P^bxf>#~uGlNhL|)dt!PDMpGj6jijU(+bMkSWvRaSTe+;7@4$cCT2*|Q)O72B$2Tp6H6pTX37+?tXn9?qLfLNn6gn+RG7^%8c3;`f~1pbHf5r;hK$NfO(J7N&{;GR8b*j%rIJ{X%TZFA8DvEaiBcHT6xNbarjSgsvMEW85t5@)EL9XnRHQ<U8YMF^iyP^|5E+WeNu?rQ_UMF@O(_Cajg1r*3sh?b8iI|aqAiU?YAq;gB+WrG6_8?@YCw>}NTy2AtVk_ECbm-*A){%imWZ}7Bxxq26ei0gR#d|ogq0+fCfZQiLQG~f)X2pKBH1cn$`YA2j7(xxi)f1>jV9R}MVd=R8cdQ(Xq2i!F;<I2TWTSxN?9{xP?Tks+gP<5RHbCCSlCRIM#k2aBNd1lSv4uF7>ShIyRkN+(o$(Q0MV>#MM`Ovl-okgr6$U4gtS^L%|N4NO$z3#f@n<?n6g2j'
        b'(TdR(kxa-)SV^(87`3xzw3e`xjM~X!t%?~7CXrEC)iDbg*wIA*kg}3m6cWKBWil+a6d@{QGOSS|TUe>7h|Q!V(FG=$iLzybNinkx5>rDom>HB7gfeOkF)#{HgvlZj!fj#(WSJ>U6GG9d6qOB`vuaJVX-r9EQ!G{`A~aF4vq=cBi%~2@mdj+CSQ$;Un#RV4g^MPQF`AnjDny}aG;A47YfO_7q*6?q6^j~86p&+66%7WG5wcOO0ct5`rl8cBqYD&JQH_d_5LA;iRE$_s!J17)lB7+Eg&HlBQzkV6W`bn~$%wJBl#)cT7Rfe~RElWO(28P_HkleKN`hjTCdx|DB0wySGZrym#b99~OxYBblPqkc(-f%MD-|TsjUxmz2}MNO6xg|{?2Q`Hh|GbQ(G>=xO(fGXmN1eTQc<Fyp-NDun?@NWplUR#*x6E>B{U;QftHhG$!1-3)Dkmjwn$SJl9FI08p9}IS}mfjCbB^>3dX3^h-qd5Wu!utJ;Gv0f@HF2v|5r3(umB0jVXv}V##A<qe#t}shT#~AktD1lLaP8N>fb{644rpqL`W~B8<r>po)mh+B0ksWVE%R6l+2yXt7dg%(lX@ZI&!*mV_ZRX<}KjM$AJXGJ!M#QMD|RMF`CV*pp?lGBk-S%2?Ay6-65rC~8#3rKCWBiAEVjnMyGzf{HaWNQz>zxpdQ68DWV*63Ypc2B}tRHi>7w(QME{T2f>+lTu7kCZ_keK*}N!v0_roVuCD`6%{ii7D`2$l_ZrYv|1Tr6J*OxOp&B!X+laY6k#k{G+GokVWeVAh?0^vVMc`{$OW+_8ygnNQDiZ(jVePnB&5cZNwkF+sTfEgLm<I36oe_Dsf=w2EMQjE2v2*Dj=cHTiV9XKiEND0Q)*I{)+!PuqRL`e)qxRBB{ga^w3AXvS_>5xY2$81C6?I|Wn%Za7Rrc;hOyVrdmn!A_>HRxOKLW%RMSjmQMMA<nM@4Uw#Kzu7HHK?Ek?ANV4|g^G7+L%7HJ`5#!Rb8i%Tj?MX^3{)u9}^rKc{SvP`2HOw0tO-OYnQx!Z2%II^~?m8b-p0<pDh4G~qcQf$?+mesbDHX~-m8zm}cp|vexMXd_hOE${cn_4oBn^tUMC1Hq_w3`WLHj1`|7Se1owKaydw1qU#rY50NHd;*7s+(bJY&6?MrJ88lY@1rbRT^P1l+$gEGM3n~(pv?jZ6&ir#>r`G7RHII'
        b'HkFn&8dMdKt(!=jR?uj+jabD@)>*W&wqlzavj(Q7g{VTaRwCOZHda-%(q(M38w+VIWm?l^v5_s1OIa&fnzKmStXif^DJixpv|=hY+Z!6AX@#~$wv{FuQd?;S3{z=oBC#7OvnB<zY>PBurqXH(tt`nInlVCDWX*{qB8;8h@`JftyL0ilh>Qe-0Ijux4XX`pWT_ib0@b3lre<U|D3$qr_2r_b)`1gRR#M9$7O+`1B(hU|_b5q=G-^vtma)XnOq5yN<w%H4OaY5&G>}P%fPq6~*x1%Jq7>OoD+IEQl+dbDHdfNq#M&ECrDC#4ZDOcWX|!5unHbHBHkh+wPp_SMgqp=n)Mcp?DB7hqn`mQeQEMjAiXzRlvoUQIWNf2L28ji2u}y7TVMwVBNUbc)eBB)su+a^JRhw*WGD)edtrkL5Pce~71oX(_Mv{hrio~`?(QKh>O@V7#Y$dH#HjQY_Wi1xM!xr0Bme>l}gxhGT8If6vjWbkclVeLPZ8q9lS*-@ziEAQ6G8Sp2GNvLZ+g90=X|)BmR7+x!QB4+VB#pAlTDFwM2%5?=u`6bgEi(yVSXRwO#bHd@LpG4YfmmvqYS}hYRkD^Q*0EX@fo54-TC+i@tqcV<n6<L3)U0H*N+oToSPC0fDY9iOX%^LmZ4%g$ZCh4Mwk)<wHl?v4O|^z9#)?Q3mJ1r2R4pc0rV(QmgtXe*TEh(?mRoEKTDCNegEAJZGbNU(wpnSJMJqHGSSFa%2DY0T%*L4!Xr&1jsjFEuDXp^!C7WW)B!Wz=LS?2QMXM=5T8LT}){T^qRyJ)#Y=|wDv<0%1W?N%RW~G@X)rl+?$(CztAS+=hq-!GEQCL-|uw^A!R@PWZBu!E)Yhy&(H3?&5BPNMvHI~M)mR7RGGgX;JroyJi(TzYhO4_Ph0JB!jTTw>Um=;;2(@ix@nnOxiH8C}!qeN($Ml@s%l$#`5HrZOrfk@f4supCil-oAMOJby&%|cC+G-``cidtn9H8zAan^Re)N-7HyY?Q{Rs|^!TR#{9WEL3a@O@gtBqG>Tnn%P;k1X5|GNuo_QWR#kcSjILr4K=iFsM_0Ui)NTDWT`A9))<YpY_v@_VQN!gw8dz$W{qvBn$&8>WZ9z0wo;5zNm5az5KWObO{+DjNU>7ZRA9<fl{BWv+GdoREu_jwRgD`#X|o!ZV;030mPBo~G#ZIQgtSE_P_eeMZH=ibYBt)9'
        b'SkY5Kp^c)VEvVLwWtv3WC5R(aY>3obO+!sImT1`4md3`kX_H7hxe>EgO=iWmmZ6rWWt%ENRw~ssHl{Yp(%Gs-v2A9;HM3&Ht3?)M(<Gs?k{U%OqS7X0BsSQ|Z5T=_X2qi^Mzv|C*+SbkX0)klmTFj;ji{{IsL^3IShBJqt(LP4N;R!*vuUWvnK8D8YQ=2UsLNsq(JHk`tXh^RVq~qdZAr9khA5V#)?~`rZEU6}NLs9A8ktN&n`pKK)=i8xfn>#*GNvnO1k-A=#i1sm#?~~H(`iD9rYuur(=tqpXw{=pXst9g0YVvSGeWYoSj%N?VQrFHt&=F)*(w_&D+_H{WN9eXVWAPMZID}QF-vWjmeQoA!9|S}n8fv5D-|myG&K_<%-E?YwUpR3lq)t=vtvxj88riJ(#DH3AhRaIQp*!cr7)sIwA*bOgvh}fq|+ibG)x*9X2TkoY(<F-n=3MyQpqqavdn1Bj21|fQEd`s6Hy^q<E=7Gh7>WOMrM+c5@wM@7ABD?Nu=2@l#LChRM}}%Aeu_lMYA@dqzW_%Qbd$&%o0#ZN@=P@SVc*ol3^w-8A#G(#*z$amJDdvl%^^XO#*1JX|SVVN{d1=nFA4Xa+75tm?21z6qYTB7(|L`ku=l{q!}30n;NEDXw0?~GaA8SDrJ*YZKAS?X{Dtp4hu|-lnT-s!(&?|MNw-;ENHf}h^d8SMwUrXnF+MnrqaQcw6T@5Y6Ug1jYctR6^&AB8)(U@LfB}wgKVtYn-s>a4Ynn1mVmalk+n>;+f-X+1sNb(7O9jHG_luyx!6{yw6d(Mvc;uX(1=O1QE8g9B4srjD3OU`n#MNTD5Ggg&6Sk3ip7IgO__M+p{CYqQk9a_l_G7lvwPiW0*xjyV^S*?Y|LX8RMKfnMzmPe8<#?en#QsfQM98>(oLC^D$N9xlVYNY;=5u4BFSjh1f;{eghI<@Sdl2TBCJA<4J8&VXex>mZK$!6QK*8}jZvuzO%Q4}j3(JNV{1{hMwF6*#z{3OYA-ssAq6#xT4a)BX0IB9RY=5(R6`(qUCD#or7O$@Vxt==pxT&ZHf&~(TDe)Y#kOTsn!vJE3`U?WuU95$W<^;vD^_I*7RXs-M9DUjYExE3&^5DW(X~uV2uZfEZDVY#%&n%BX)_d+BxSQKqfCP=sG|xNEs~lxN-Y&eG+IrKQph$^u%<$=wnnouR#Id#%QaDAqiQo&GgA#F'
        b'#ciaP6+*Kqir8vaRx;35$_+FqDK@c^Q7J1lnP|qPH6}#0d~12<S(-?)DO46sjg3Vq8CbH}TF{zV1ft4PV62rvsWeHLWZ8ly!lGp(OGLJc)iY39rcqeKGMTbXsg|!hu5?N*l8aDn8jXsILuSS_){T;)qKah!WTQnzOle@wH*~gJ=XE{fT!NNLQ&AZRpwrv3om0A8byQ0>jHICpESgN2NNlEAD3WZYl8Rd)nMSlxv8gLCk!)m^EJa4yk+(W(3eaiMqAku-p_(CRV`SbkxpwU&BQ%;*MPx|~NhnPs*eJoZ8)T^RmDY9Vo?}3Ql!RcfJntBUO+zUr8HACspxGqKDJZnEtuLE94kD123K6HblJPNYuWWQEP)H)pzbxFrsM{4rk*aF=+QqfnkF84en|)`kNWQd)_nQG*Y=vHEZCz_Ev0`IkpjO6NsaQ~Cn)%t$O{+@+jit7h8AeM4w#Qu>wKEk&v6!ThF{ISRF-B@uD>H3aRbv#yu|sVwMr^EUU{*5IRc2~!ST<HEm4zBjYg1;HX3H&+u$v`Y7SL=HV4FlX5o}bpsZ!diTUe5|z^2T^vt}uch*3d64Jxz|DvL<35Dhw0MJuHOAtotEl!7UfOJ<TKv~7yQg|b$un$m_f6`-<gRBa<{Xd`1liAqSM6e}BAp_ExuDBgEbp_^GO)<|kdwWTX;Mno#nwTdkkD`RN3v9($;v1?LA6|%EdHfqdKnub;st+H3*w&v9u(OU(EiCQ$KWJN+nQH_YAHIm6_vo<kg*fRvAEf&ZO#F!|ks0NXtqJo-5rR|zs0OD9`-mX?EZDusYP?l`gtgA?&X>Ac&!Q6JQC2rYjHql6iq{w27jL}rtBn^nADi#|AT8K(W6k@bNil}5-Ntl~PqNGD(QK_Y4Q9_ytHKC#*qfI1MRG1qZTL3|}F}4jxwu@M^D%k>AGe((hCb5%AA!4;Li7l}jZKb4XVz$jpP$<+^Ewg5g6B5QY1lE&LWYs0HsR*=HCMp1?mNFXAw#-XxTWF1FtrZr=HnDAEX33c?Ng6goDX?iWnu-mr4JL?arkRqBjYf>i0Tj~25=kV)T8c2#Y*1<nlNBbWKvbHnnv}#k<yr++$!3z93eA$t)DqhyVOtoYw$)gns~M`XsLd>FlE%bj3ZrXNBSSQ@Qy__pAqx>9MwJ-UQA$!{GKn)%V?z@*+a{SCNwH`X8m2P^FpCC_B?go>v9=>HsDm2O'
        b'RAQpAnA0jF5NcK_u|h`50}^eenzWi0Mod&125bRrCe@Q$V${WX+^~kMZM17qY5>(3#<Z5vm{DMZXxkBt1*o=(7Bte8JatT(Xc29*6`wn+Y9yptX|xd*E1KJd8b<YXOg1T|3MLfTu~5`l%02DSq|+dUG8DC?8%t4|i*)4QQ-p~t5pAlfTOmgIua7wLJ&p6;%=PiZcq+83N~r|03d}+ti$eVQ-4DAINkAkl)f6dJja3D(TG<$dQ5K_V4KlJ?G*ZM17?_4FlWDr=T}muvn=!0R(-2iDY)vM%%t|EIQc9F6F+z}{G}LXiMQGSzLn|XoSSDFgTVqP4v8=|FrA%y%iDbqQQA$fn(UDa}t+POpC>q8zSkQ<>iO@Kj0J>Lgm7t&^C_;uIN)e@wGP`U=M2sDbFksVwoJ(eyDhh>}6+uLRfkCCD1WZgMNE1{<?$*YQ&LN{oY-q8z(MF78MN=b5i6V^@V%at_LA53z&8>~Lsw-O>t7#iTTMd-f7QtIAOEy-jWiu!?X*M+m+Ki^eT3SJfjkcY&Aao%}nxqiv(GVROG$wtT^MPnOpEm7|z-cPI$*OE^ytdfu0~JFQ#u)i#Y;-F#G33VB-3?5*#(fYYp#}r0u#SNce2Pl#4%IJuTV7xl=1RNfFng3VAm15RLeK%~K{`_RkbC3axf2jl6r@1=h47wb6VWJu`3i9g(3P7_8r8PZjR1~>6wo5*k_1C+h?mv@+NCeEQ9ErBd204RClW0v9};<Vh%G2OK^}k?YzF~Sqe`eyfKoZDGMJ&OGst#=u~}0F7?LPSF|6kB$>Y-uN`jU0)T^_qPl#TYfS3wZr9GXEr(`{7O@k|H$s=k_0tSWBq8e0m$A^}ilu89?Q91?3l@nM1-JMrK?AZ|LQCd~J!kVg7q!H|8D2Z!{4F-kLpnVXD&<oZ|msnc{$gix6)++a|fKM+8U$mlhl=~&}RC*SKCI}8$=wNi4&Sa?~kUL5w06j`HfL(z&gwXrh4v;Ars~Y;|>Apw4aPo9!bRAL9CWHz!h9snV4w9aQQ$VM<@?RuRArqw+5GN7_AWT|ajC25b4@xwrsZUasLY=UKi7kNwkP~Aq1Eq8&uu!R>DHf4+>Q<3Xn+nWU%+9)PoiVjHupUD+4UBCwW`Th-8VN8msI66H62+w^mO^U+%Mx0`s=u=o6_RB&lVvOiAT@i&00;m500tRx^zpvmN8O)&yLhzYZ6S8{'
        b'`&O<u*|>Xd@3+}L-uKrm*87;3KHFrlYOtGiyBho19`tS)==5s300Gi_ySA#`yXU>sn`yna)adTcY-v<acQ-O^b8*_*FMaUxdlg#Om_F}wdp&v%w0pv<uWz3_zThvr91`nR?YCle0#>xxYW1Rukx46~eYb}P0r$Ir>E&zy9)JJ^000ZSi)TW*$bDMO*0GHYhd=-T=ul7vbOT6=000UEC93PD&#?qRSPn;6d&k}GuHA272TB35Ni4}4+N(7ZF8l9ZU{r-r0+cVds3=J**^n-=TVWl6x?+t3R1yM%=mST+fcgLj&;SO29))xO05)%=`)wFiYeP*)W-w`M0iuNfRR91cFbxV&+W-j^1pojP002lt000FA>;Py06o{Y#iUa5X14;k@P!B)=Gynhq057&*H+wu*fcXylzV!{-O?f@uA}Y1lJB5aM3IO-q<t<<>V#_TUnw6TgYFfY)R8dQ9z1%55zTb8L4}99$Pr0MBQLIZXnnkl^vQY&Q6aWB;^fH~TwUHpxQ2-TRS}s@;00NW%q=i(46jcBOX=54&TUMhsAxgH|F}B%&2~>ap00jVwKneu_kN^rO7Ry+~08knlkOcyO0000000Kn-0)PMj09BURi(t?dN{|2m1pqVv00000wiQvV00Mvjt%U-$t7=*sO{Q$iWdl(mMzly<G*m!nG!zO1n%coYD`qJO5hxHLHK?jk18uB;swiq~h@yc&016aTt+tr9t*{yawoyVsK`BrIr~np*0U+6=4TeUR#ci=Qm@-u;G}^+cN{9*pDl{}jK}7%nQ7WJ)17-jfwNojnVQrNtRkdo75ro>w3IRz9P!TCmB~SxnRAev;XaF#jp+c|{X&{7>lT0MhB%)K%O#voUDK#cSFq73Jlu4;i(wGxcN+Lu66*VOhDTpFtcdK@E_JUhlNkh50Xfc3+{`>d%*S=Vn+kjSB&qS2=S^9xYWQX^ZQ%L~%3duOgLV(3(sx~b|jVU(9&|_%Yiv<?dMl_Vs8j_~QQf8Jl5t4?Xw6x7eS^LH~sg&37otEp8uCgs<Y?f%)t%GZ1w8Wy)pkXTaU30Qk$KJuV>$cl#p$M*2!?!5YTZ2uiim29Og?7}_WYKC^(MAZ9Qdrp9rgt+NCh9x6wCvYvphsemGD%RK*On^*h)62H?U&Yhd9ZD1W#4--+El*c*V6{YwHVr>+Bcf6me?{eX%fpO^3}EeHN4X4DoBO3hWG1n'
        b'uJK{~m~zMwU@WucJm%Z2+^z~!%_yZM?ykT0`|nBfU4+XN7Md=|s@g{_nq{AN@5|o3-6P94?Xl61wlk*P8#g{&4o*Pcc+jpk?kCJ7Igl0!#UTTD?(Wn%k`C_fx&Aafa>{ugK@?S3{!)?<>oz<mnIH#Mq#rB_{kH2i1vcAiz{=0uN`28)Y?rb_?y8Qor=|(_u*b9ylaN-~+~-f0W_VW93t5wT&D&E*jLNWEMUulcG>zS^5wVQMY9dfnqM~V*1fhtCTDJ1m=B@jywOb9TTSaR~{KV{05E)oyRc)IojV$>KrVMRTXthSz)?L+qb2B%UX4tGLpME<x?{1*^0qbp!n=+3{V^oIgRT>Sgi)w>oV;fOe+BU3fo3h*fEzP8(WT};?)TTBRH4&p3N{eGAiyA1&Y->_h#tH+|4c5xQ>!!n5ZL*_3zxj;uWCNWMLIz<E-}b;bO}3e6TkrYq%hHyytha9543S9|OOx4#E2N&eo3bjd?Ex4W_AmRvX0-nm-yPeGwx57upUsV#w&HB4c39#JONMro51(Tux!j-LYliuGy*qCAQi-%i3XBjz7a}<F0)Y}n6V!K}hWgl~cd(f}cQ<Ix8Hs@Orx}6@!HD)ekej;bMfIVQ-^n3OWjC*e+swR?tSo^zswoBtkwp-nQ^FI5a-hf-h}gsAHWy#I*B$jFVvA8$D@xD1bMu=_nZ5hHCS&#W+u5iIoZ)Zha%nYl*Y4jc3Qeh|1raJ&ThLxo*2msZc@&XU3AIhAwhMPj`DJT;{&eg<>9;MnO(nJYR_4<*Y-A}m*)uI{R+qa8u9}lvDkBh*ZaIa5lgd!@Q+wuMha+;V%O$(rfs!*Vli?Lepeh?WF(zWl#4QVwf+WcW$z~||rRro|S`ED$K3`uwnsR$2iV+zFB6A8UA#v^@$v)oD<Ju9#4y_&U06Oi|*pm<?)#n^IiM~lBP+}=2B;pig6bu~V?qQg@k{mqN8L(p#p-DDbV`)nm(@JG3E99Mt$9aOvX~7COduhv!g#%D(8B9|JGd@GBTNPU6%wV>n*wL#*CdIUc_bR7pY^qnXACPCPqiy(~9od_DZA>Y(Hf3zWrI?e}-4SM|=Io34qIFoWmR)__e(Ls1^9g_5b0@mt`M)(@z_p_?+w*(+|I7FN|2yN>O<<OPgmXXdDPA0qBEkpVV9FY>D&N}fanjW5tLjO=oj;wpE!8u^0Yc&y9=fe^+Ve%t39^xt'
        b'qg5IOBN+vX5a8AXnUNXY+2c_6q|MUeLrP7vO13Tjtl#p_pMLnND-M;}Ib*GkhUn5d-DMlr-5Q%UV@Xl8Z3$5%YW}_L+my|!sW}2d^(uoWTDz<;gn;#u0a*eF$pK_AgoO|*b?tevly0{Fvv;>X&C*P&D6EhX+e|RN&^s1%7>xhcNJ&s6MHvc)RxPwtQC3>3`P_*%6|ox9**;|aY&WA*d^+vYwq-D^zdLQ#l$n*9wl=MTm?WqgqiEDx#@MaD;J0kiv_)zoYelVIoG$L>+%;X6l%rxD)y$^3v7*sf6`Gi=s@as)vbGc`(%Fh1`Z^LdH8m_{sYOYNl@Yhkm!J99-*Q_G1T`qgF-0L5!~ND1FfV)k|9pGBzN0|LyS?Qj{W`ems|E~936SjQc4RfV76HLq6$28Xx$fT06^*FdC1Tk$PVet|>%ydwM82Y4anP9Yzoy2Qxbe#)n%*Zi7n{QmI2wi}j*B^9PNK-a`PIV>^6bi3m9p5>vNDmRLnC6Ve;w|(AQlmdkzrTN#UiMQ(BAi>NwO|ymwWSkLgh^>6wvtZC?=AzNux%aNXiRQv{AN-z@&um)Dx@&kWOEkz|y3>j(IshZZfJO#v>u~>~LV;ZeMQce!dLw?%xnL+!}QTu=`LeV<N*iyU<QG^DkeU;X61)@@7aep8|cMRf__?#FSU1R<KcFGhMg<8es-77DWjZB2MzD53ZZuvK_^jihlMqkxmuY#L=BdO33Qf1w;|kB9jCIywT;oEfUEq+R2y#_+?0ZGC)Q!n?+EYR9i8zieW6xDX}dxQk685Fcd%r5~S6NN{^ULe(tnyL+6$IExy^CO(9lcSRXK`9$_p|keghBF-vF(>Ozr<F$3ls?_y($v)Hq}w?<MW1sKK(9C?;+cNq-Ir16r!e(jB{Xe~z38q{rSP$*FoWn(BM6J=_~v__1Tv8>A2v2FKOMF2#LAq9ZEXu)EN9q#T{Z|CQ`-tF1#BiiU!saGWwN%?4@nr1hZ?(Mgxw56^66EGK*#UjRSzl*6hip3<FmP#bhY?y>5EJR``iV%m*Wa@1;z~(k=AvT*7rkixvm0p<{x8{Og#EZA_HS~Z-W6AU6p3#ZLYqtrkSxSB9>h(eP=vZk_-BGQ`jkL-rtV8+SqiQr&QM7Afvo_e6QK$)1S}Se7TVt#grp;S1Ow9jNZobDY|G%z!QYtc8TAN9gvXT4u!`JWb-f9V~vmVEF$c^qF'
        b'dm-iCy-eC>ZGHEDv~F+95R5@%7cDaQYa1~B>fuMy1=Jx#BvpvW2^YUM79NW^G1Q~dtiGDfK@<UGjJ4W`p5y259p%~`izSN#l676@yh5^+MMRQsk8bfA?ygFivO!dVV#TW)Kb@`n?)i<4vRX=_s4B*2lAA>-jTCB(${8^&l(SCV*{zGqzP%aKL!FDm4DO>KUi$SKAFT)EKM#>8bcfqbIKI7ty$`~$3e2iog|9cdZPxb$tQHZB7DQkpB#$>WgxQqd6ZdBIHj5G<f{GfRhP0&{1sJwdJCn3SoWNND5CxJ)O!A%3StA2&qZDT@=(F+nf#Vipvev?+hnbiG-Cd^&h`R`)2&q))TA2h^NHFWON}lfg@!%huOJ^l$>1pBNMjMT8sA&biP%{8hA|gSVq*!uO44$@q?fmPt(D^7Zt?z4Yrj>#)Ml0r1dZ30=_XS+ZEaZh$g2j-ENRFnaGfAFPtUB*}I{`#uAfp+k!AQTDz^errTQEGBSh{vLp~+ocii?}AG}yK=M%qyoh`~u&F`~?G%Z!|t+vCUIPrNjo#+rOPcMXI((TaiOl#FMe9__5Kc~G?uy6H0wDO*bKtn=?xN|a%11lK=x0e)d7WG2)or19o-N*ZfEPIJ|VhInUB9$TaK>uwa4y^pLRcD=+Ax4zj1PLSifx-9g9+9N7t^OKEd!|~r{)u?;}KJL17ivYgy#Nd$&&$T(DYOb`$6v%zAKHc0zU0~Y_+I!m%Edr}NPbwl0+q=kn9vSI7TTga}g%2`@&&@PzZ6B|m<{22O2hU+tZyH6@ErZxGUe*yRXWV-Qf(h~!HyH9`d}+K30H#g$$KO*kTPq*0$55}Qe&2ND`|5KyTdi7ISiF@!wmz_16(^mo7`ohpse@A%gd6g^^7i+OJS~2$9zAb;FJ<Kfdv+^FwJ`7d$KLyWbqxaQOQe-Y=BquV!w7z$5oSU`NC$P0>S=?nE!Kr;!>d_0qHuF>I5^-Jm571LSQN&y+}<Q`>*rmYc%5v|lWNDTqb0Oj#<dnr6+w$_im@O9@<5$po@SGik{U#eQqtrlBF;e@Gt9UYq6L$eIo-}CE~1U7Ew`>Mc+%Bf3{-aRf!T`!lODv(NuOZ+uOv$+%W#ip8A_S=b?ffw<Al52bf_SpqAw*@Ab^msO>@=G{k_Ouwka@3v0#G*2^1u4Av(AQ_pd0vqrSP7$lw!{b=E?xv^iBxI(B=WeCNe1irA)8'
        b'7DXgTyJWbn^}2&wRO*qA8*@>kY*iT6l>fA~+haa8&6Y5)xptPy8zr*XZCeW1wxeiUMPF}BxgB=h%BX{crCbGCxf~8!1r4h<vU2S?)0~QTyL#EL<6Cddw)Pe_#TyZ65}~P^R@kk!OIBjAOEyZfY^Jq+_g<C=tYotpMomW8#?e|L*i|zvVMfg+P$i_wt+1`Bm6)b#7_E%6?68F47(iP)cZ^Q}P+E<|HMvn(*=97n*>`SvqSsb<QB7LsJ8X2@QL~|UTuDn8n|77#tFybN#t11ij3TAEx25lU%&zw7*%7TK;DI7Ojj&F}4!dGu2(TO7rxBSc#<EsuAC{zG8&4~sg+?=u)$;Op@_V&ttn{(*o^t0KAcvi$7@;`dUKE5f0mxNSv&`g7+sSi!DvN$~Upmlff2(<4yQ2^mK}kdwcJ(s@m`GHSlw?<O-7&L#*PC9(lMIk($c#U|$Zp>C>1OVoU9_#M4bjk}Wi@8qZJlPV8vDB5V%p}787QJ=u2sn2Hn~RI8y5QecD<&`bDJ@4b+L*ziyM9Gyx%UB<B|D$fY-S>T*N5lQ5R@%vfE{33MgSyItoRCWObNw!B;Dk$92h!n@O=$R0UB~YX;Vhw9U5Vj-|6x9c@g0e_r>?Fyz~&-?ln4-<;hScHUK$A?dv;9c(&OfklHDD#<??4q#+G^Qyl#`ivw3a_yNFv5iq+v~BL~ZRWCUVyt6Yw>4tM3ZU59+cKpZwl-5?EUeXrtaXlR#<W#LT8OsMw#MA9R_5HrXxOl0Vzr7eQ#BbuOspxj6jDg4jkIeKwz08lGb+l=OI0yhwo#j{iW`2jvb_+oZMj>PG|i~hjTXG}yo%RO7UhyQx)(dUag8W2QCQlI%Ij(p(%H2g+^w|k3Up^i-yY^}nY@j*_qmMd%1tY3Y)ZB%vbGax^Y`oDe*Jc0!cL`>)IWHjWC2Jhpg^r?v>L4yYB6M>+Ql1NV#dZQ*sDcotyaZbL1rr25o;3Kini6Z%51HLFs3NMS+-URDwuqZw)<_%FjbpI(X26$YiQP_#x=BT2GyfgqO5Azt3geQW+||tirJctlqHI0s-`VqtX5XcHWtNO4A9z2*)}bSMyf5bjiQZhWVIVmO4%ydrLZ=YwKfIrtf^T<D`{j0r3sU}^LLs~O;%A<i>*XrL$1_1$zX^hsoPxLqeQmfyO>zil%};#Yop{3k-klv<+8I@(i*h_lG*OZ6`f%f^R{|r'
        b'lPK1+*RGq^B55Sq_pQ0^a$hob8r!{kdm%ejYnsJonIbmWw#BqoG}>&oOJPl9n@W4#uU+ouH5HpZZL+f~IyD59wkX*(io%r|wkpJJh>cl=GvqVV%9y6imUq$89=6S^W;wkbt7dw}D`u5u)rgyIOcL8<wzL}>IacX}wNpK$MQErR!U~iwJnN^p0P`CrAnPUk!2EvydKxFR>wpy`iU^EY{~zIr9yb-7g9Vc^F}Gq>p0a;^@45i}xS)!oN<9u_=0%W-bFMzLd99SFYeeyQf@V_DEV%W<+0Y?~g7u)o&7Qu}neucGTNG_tSk8>2Wo@X+6x&k^ZAE5L(5z>!PjQ?~!b-@xBmsjUou&fgELR0UQBG`NNv-M?6BU=bxqGqJ#**&4V?~>5MKu{Ml4q_!t(i>JR*;obHY9CXvY8KXee*jsNed>eSIN_=`|IA^vzKEO+H;!#sM8Weg))@&v#pBQdd%w^YZ}I~7MZOqDT%d0UAu6sC97#>tuh~Oh;vtrE;QEKL0c@^z{4Vlvr5R;-<-!5me{^>=F;TaG}dXUSzy+)RBef}&`}b~*=N|~*3Yj0J+$Qz7j6ik(7Q`$N|A6$tmMKdH3HB=0E*`cuIraWC2R$vv8dLk?yj2=qgqHJX0)3Y$zsN=YBtG=$!u-;x6K|zqReA$nrPJ<Q4t!AwvCF^$k?l5M6%gv(<afeZB2_}Y&DEi8jUYTbT(EpN|-1}pt4B~)X4;;57Ww7H>~`%7{MX0cIvNxovvHyeF&K(g}k?vcexk%>e6`}lBQEr4o2l=NSc79^3prkN2ndHAg?S;$g87TWKm4E-kWc}>vLDi^Om0La43wLjfpC;t50g}L9Cljz^=w;YnG{IfriH8x`{%|28jhKOp>8(nMN5hW>se<Ysnf+jV*cETdt1oyHf;9&fM0wk+fD#y{6eJwQ}9vw%v)eT7r#>RBFYdELJI%Xwj(BW@)9ZM%7;}`E9&3mic~O29iw<g;i6OnbdN*u0g@chN?({C-1#`yL8Y+)SBW8pw!M(*PN#|A_A(kV%M7JWVXRu2H2r7t)msS6jqB{QE1y5HL+AtZAnJaix#%5R@-c#Wj4%FO|=!IZA)ovErP9qHlu2!*p;ztm9!g5t)zU&UeK>)Eux!Jwk5PvWm^?CsB9&+$`fQXF;2G4*4U$E8x+GRwvtxCZ7Ej5Y?U?!Q)4w71!hwfwxvp~o!u7O2E{f?rerIy'
        b'TK(<<NMVqIlbJtL3<X442DZ~{Vzwy%KbJNh*0<Jr#?+F2qROwR+}c|o*Sa0fsSf_c3LX8QV}U-}8hM1gRvJqIM6|S8In2R^g7x92S@qbeh=!262zEy!j%BjJ-W5pz^^i0qlXGe{tc*(0i&IUl7Pd5RI!o`TwzcK9N;Gn=L+Fv{Bsl5HsGUL`)^hTPQpQ3o6hEwiL{RbtPBy_ecE(HcZJncMS>K%K)=5IF8)FA|RL!jwv8fCj6-L^A_q}L{X3-I;B&4X)V=6<JHnkR`Z4tJOR9jjqHYy8RG;M5)B-BR5@bPzVEjBY1CbES^8ok^X<+-)?ZjjB3SC-wH%VLxkCTgtftWt&>l^U?N7d1+@HXl6Ydh3hOz^E03nN&)Lgu1A0TS#Ty+2Z16izU--(puARTW?IyO|e6*PO(O6mc7R7dJcwk>vv9Ua%w9w+8afP$)H7pVr3*CiHT$;mdUd$n@p0$SgRI`7~2JjlA<6)Xqh8LG7K;*six6mTNR|$v9l`*blo$dw?@TQ2hVq^%(b6mt)9`^(#ant=N-K_q+1DFL|TlWuDfhag>0J3V_Ra4p{*lowURX~(HN2~sI*$jGPO3WR;(*FP|9OQwTg{vV`FPYie|D6gpIQ(#?;JHGD68)Hk(u%M5|((Dk@MUhcZ-$E^N$%77`dyAXsX`n`+ri)tGu<-EIDE(Q7JuyJD?mzGrJ$A>v3uKr0AsO6DJohC)e^jcW!pS)pxA+eWt6&2Cw3RGT)oC9ySyY=bm5q{}wi*L5AJY*p<WB0CG%mt|LHYiYBxdsnuyZDwTHNE$?;XwkG=1|+Q(HlnqPwN{`+S}QTNGb?7MButVGR8_HUjbtshQz@vz&^2rdZL1lp4OnEcwkXD+)XkNcrfS0|Qz*@=_Uf=@BxP-aieXxtY*q>=5~km_Z0l^)64WKONUf_4sk2jMF_O(_w#BPVEsc?hMvYKgMY5YvZMLGVjiYU;nnFcv3KGR_irZN<YZ}JIt*lxxYf)8ONZ5^SVrwST?ni1=S}3itY;9>xw%DlB3d#fP+n(*c4;7ld8m7kEVv03f)~?MI7D_E8v9_^T)o9V8HKta{vKtYxwM~gzRaILJEwM)4w#;<GOc!%(?L|ViVp)YY+L*}|iZyIY8BMh{HqAz*W>HOwO9fz~3RcmyR>ra$MYLL@ZH(28wGAP)4Oz08sBCL!i)h-^6$Ofl@g)_v9gaCc$YsE_'
        b't><aWw%&ZbQZ|da>_M};T)#C@s?I`6CW$PTg?Y{`NgG(&ENvFivJBTZ&q!)jrd1Ce^LbIP&Qw%Uidkbs5mZu;wW~Kyg<`c0zQOfvy_;gp+KmuK-bUr4P*GG-l9^z!Xeta<MWaP)Z!N9E7RD%3YHcAct!$RX3T#tqEk@B`i$$o|iZdiAR@qF|v8c+;TU3m#f%XSkMpkO)b*k326|ox|B~=EZHH#HtWHxF-v}|aZDNMgN2-H+tSc6yQ*Y=;!ar~dmw%>~i6x&O8I68HkDUvkAqZT!!wPQi3Lef~aDT+mCwx(5Ws3gp!j481ud~0V-y=HM$X1wF2Vx)?o#ctWLikER%)~;5rrh{mzBV>)X#=nPlR>ZP}GAhlrHqBcUZAP_<!6w#?v{A7_wWVe)jgr_b(`wme6;M@)mLiBqnXzpog%D`9i)x~_#kHetjilc$nz5qRgA*-nSX#=(V<^<$&(EIN_+%hXOek;mUSAV7qzH8&D8UK5wYbeP+A1-q+e%hO+O=%WMD@*R|0mmgnes2L#3XqmjyKm}`N-QSq1JJxVNfb1L3TumzgIWpTXb>&lmwfX&X(yA>uDj=zpq~Rd;Ol<M_3?FQm@3_^S#ZE`(Nq)SU+NJ_Q-n4nfzw8FI>;eJE?7<)4Vub-0COwljqoM{{Ls}*_poz>aW8KBp8x$KiNoq^zdiTcO)f92*KnMvTVa6aIr;V9?}|-K4DiyF_?;?0xJ{+6^n^J!_@Qm{xZY$ldO;Rt<-3diZTYM&9R$VpQi1$1+r0~jj^b)R!eAUl8CZOYC$zbrqUWC8ygs8%4Fue@g|05h}I00Sd;}4sMKh*g(hT4te7yS-<xkO;k*8Q?~wz&f5VTBA@1CCiuFH+s=0{OLdr!#&`?zw`K|T)@%Q8Br3QC3pshziQ?4cp1DxhfGVZ|kQ8PlNmPn<2*HBX-i4<!K5=k@&WWa?PlO}2;(Ik{&GD0wzh!E0Egfd1WB+_FB5Q0%@F&hO*B$_crVL&$i_ewYGwcP3$h)6MHixvl(GH-2~D4#VH&m$%@a@e-z7Q^S4x%>CN`d!;x(;fG(W%9a9C6*bSiXy1FKaP+)Lgn>&IPJlmcKDkd2O48_%Z4yQnicDQ`@tF-K-n>-#MFqnL>-+)%E<1)9FI7hal|r$j1iH04z1FoGS!q3wP?{x7L;<`y*iFvCdX3M!pAo-W&%d0iBe(>7@~+|G9t#K1jMBw'
        b'BP19qG}*Nn*{H)vV#z*j$x=nHrzFcIOwiG`W~-SsMY;q=nTsa0kz+<NSd5UeqUPJ0*tUqMjYMM+waVnCHcJ&`(g`FQ(G?~u8zqYtY@|%eS&AUmWfZ#WU6`RQGK&$cYDG&jqLNzDvHZ5|`22I;<E)`gDn>#~nUrd5$&ncuG@#HTGLn!5F@#~03TY%zr3qqTmMURbHVl+wFc2ciG$M+Wu*_JfG(<)*X*2oU$y+8&-M^mmNhMN>GR8=d#)7<~aw*p3UcKvj?$I>HnW>sKDAd*sOq7ukM3E3{7}c6-XjK@}n6VUy6q-2hG@Ej|l453y^76bccW29cZ<k0zNSUH3GLTIS$tg@A&_ELkMAXRAQc;W%Xw@@dNYqAVQ6pFxqM`<otjiiI2(nl)Vo73HX2e8POcq%bQYt1@DUyb4Tg!!&^SE8z%dUl%k-Cwe*UtGenJHorV?r)=n+&!rn>I*|Bt+6iO`sx%Mv+QG88jx0T(@^_M18xpjF_rfsIo!k)y)P|C}>kKtRNCJ1k7XiYoc$y?-XebDL(DqpL@;XNWz*Rnji}(kp&ppJGzS|D6yks<-)#enIUG27@*0gb@#j3*vcfLlA4IK-M9i->$w{yD5^G$QcO&ln3PP-jUl88EK4zBf=n6{X(R#y#=Td!YV%@9){S$QKdYPX?_Yr?0!k5-Xh_5a`>siWeccixB5jlI;vnU&5k^yFq_LpGHVjds#8jk4LNSsyN}`QPu~CB50-I7<Jm7THIJWCja6{ZY6<jW>8;CBFVFrq?$YkBNVuNL@TGd2qSX$k;WE56pkra|sNZXq`vslJ9ip8%upYc~xGd^6tbV?LR3*B6W1zcN_qA`gnV5J!^N3}_lvM8RcpodcJE1IcRL~l8WdpnmWGx_b}*rFytOU}?*O&ad%O=Dj!uUtezgXX$dZD+-`=M73C(O*q-QHGkNjTd*lT}mX@4H*Q2QxUXOTQm()%NnURjk0-jM49dHRpgp6lW55)io>I&VyLWk?u!m}u2*F&q^Q&t5t6f6V#%2))<U4977-nwZD%`{8{8L3h*~K%8YMQ`Osdin#-$lp2{tK;Y^KJojGD3t+OcXTSfI3Gg47gSV75?YppBrDRBB8?V@9B@qgE<5!Bm(6i&i5V*tXL_w2hM4R?Vo|mdR{JjY$z(MXMIrjg4kaVQfoSTT(Wnwu;*|Wiu6<6k~jb^vz9&uvW^Ak!*&+v{uI2'
        b')}VuEv{uogsIASl%No^!HDcJsysgUD20F~9DTNfu1hX=jQHsV^!D))yNNS?iMrOv+t&y-yVoJcK2BC`EEo`RQO;NUH+N5A@fia}AGEKCyv0GY5tSDAvX+^Xxt(7fhuxmoCl{P}z6|AVX5wRA^t&NqMm2C!Q#?6}`jiVK@wIvlLq&AAeRTiQW$q9-KXwgJuBE_PuihHW;g0V#n)^cTSww9>`(OOF|sE{KCsL`r5CX+#mOl$_mtXSH{#)8<}XttwbipJ7gYBgxq(XE+`eSOj%%V2FOw2hkyYYn!F*ftwWV`zD*x~$19Nl<DqXv9^EMFzr!6HIA^P;FFT(WuyxHKN8M)nc`hHnBxw+Z0rqsIPo1lBQ5ogqYH*EjBPgV!$@EQEfk+TZ<A;o0^)-3SlHnNLjH-s8}?{mWn8ehFM8yu%QUaB4b4wlM-YL5Yd>EY9fr&Bxu1&gpo{&A%;**1Sy$8NfyyrG)cBgP|R8?QHe>mlSPuVLWsddvY4pRv7<pow3JE_l1O3(F{rE=lw|;;5>XLRr7ATR3X^PO0U0t-M%5ZLS~ZQ5wn{8S3>g$<BNj|zlQR*pVv|xdB9kEqi6H<YM#iI1l0<AtCW<wvsJ13d+7JpQn<m8=lVUMUqGd&5#)DX@iyLDgC{d}QGeH(AD;6l)Ni0!CMgdKV#bHL(g=VbG4XVjjHEkHE(W(u!ZHU^9MT;6tDYG`B)M_+sqN8ZmD`K@3izG%(wl;*e$y8%%6qafmRy7Qwip2<s*s+bVpr|Vrh@(+PHBl9!&{~4jRGPHPs4SaCn93^AP^F9%YS`6cD-}X)nvJO{F^!^B+hR=n+p(lAFs-WhI%wL(Wr;BqO3j$mg%-pXO%!SkMFf;vC8C6l88*f%GQ}04G@BKOij!cr(27RVYMEt)C8Hx!Lq?fIkimpSjUr(!5k{z@jiW}j7{yUVNeL2IqAXfV7T#;Uml~ql#w*mvEmfI8Af}PDwo0^WjBSf*EwQu~iq*86Z7H&QQm(<Vv6@efuF^<kC1}{FAgHZDq{(8~)knLijgpG6V`CMKqiWIe>#nt2w#ALv9IHu+CRA+}Dvgb?t&M2aCW3@zqShu_Ek@LpLR5x{DvZoXRA4Md$QIn)H3^ZX(X7nVQdwKOsG?g61!khjt5PMk5?TN#pwgR0psk8Aw%cg6YbMGHY?B&>Dw>;1Z9uJ+kz|S_RT{9YNGLRwm5B)(Dy6Za'
        b'EsI59tW>74e-v$QQ9)ucgtSH(NEXH|wu;3@twzzIQ{COiCbZXcay4u#6fkUS87-KVrdYPvsx^XA+Ax(ev`}c<7`Bpt$Zd)+L{wH7#7t_&Hpz&wTM4MBtXpGk7O0aNqKs`sYel0PWsNgXB1N%Tn^Z-$7TPpzM#eN-8lp=W+KQsoY?hg^jZq1(Y-$aoTN*92Yf)N_Vv^XkqiQv=qgWs+i&(U5QH@5iRPEKfO$AXwVyM*3iZ+UkSfgqv(XePD#>s7ns~SvVtr3H0O;H%CDvh)$VrHbwr8SLG8&PNzViQrd2H3QTwq%B}gJ7|-trRA-XvWhbjYdS#v_)7o5wVO`HBq!$q7Ak-#8xdCM$}Ns%~;7cl(scNv5guwDA8IeHZ?}oij5SNjb$P>*w%olHBnhj7}RSPF(xxKQAH+`Sk;pSXwkJ5jjU8`Z54|%YE7uIR*Y?Yozw=V=*`mySZ=YYirG}7D>js}v8yyg6x;G=Rj`q(D`7=3Orl$DA*82S*3W$1x0ZPGJ>ye6)R#4ltt1$=vCYk68iQj68kEE&id$+{%-4Q<4_ccQgt4--XJW3>t)gvFwIgU|t14|<Z)>JvhDoqiJ@@Bz`_`{t3SV#=RczS}q?=O;C1e$f3Z-l%fO*hz0?7$;>rl5a^xppWz4aj^enUSd6c(|cer|qSK3Pq)Rs(8{Sk{YQHnqyzFPvvhSk;<?EI^=EY*CaH*`%XkOnStq5lAxO+>^a$nP0dpi53dXnAj{9#2aX+ELJs0ZDVb3>u#1UqhgFvL`3L^GbVQ>fvsh{y~^y`C81a-;mfU`<t*C%_l9gOr8Z1Co?c`BIIapXks0ma$CKV@ry3X7>D;)ixQ4U!D9(b!uL>d*r>}+@_flic6cEZePI&pgZ<t|~NX}}PMi^+osdMd{H#P6>A07r^()oJLci%kbziV69zjQyJjee^=e<CFK{w#sB-;ZDxCDtw&*_n9FI$^6}jyB*pHyqpfmnG3k!v%)D^Se~)Q0&2wmr|LzAhnoB^*8S_{_aE3>Xdis-8}hPlxL4qecLK?ZA8Fm%kA~<`JOEgp7t^1y74fD{HLB<^k;T_&%5!OZ#r&!o=(bptG(0MftWW?lm#bKIpu-scQDAgZ9`1YzUO}S^q=l|44*RY&S#lVe%1;*r`Td|TswC==I7|nN5dfdn$?AtJmIe+Hct^~lL~6s__~Mh*YE4B=1<<<xF~8<EsTnI'
        b'qv(wc6!9{do@o2c1Yc<Bz%d}Tl6Yzz$YkB3$TpB$GYMdJ%LP0g>I}sE?9ITDr@L>_(|A4ay?R9@sIjA4Lp9BHm&)aYj9X;H(y?WXHi9)2W>qNC$!q}z2-8WKtdn_gO{FG;reyyW*^@|uicFFzHcJ2bw<-DAh6K@WyROK&+vV=P%|(%sB&uKMI<!{JL6q20K`h#WTWV0WKQ7Z#D`?inqPFF^QKMBxjq<sw4YehtshcvWfYE6RlU6Dy&&_oknLp?5G@`IjJB~vnIL)U98W2&49Jo=9w%RJIa@&wmK&4?!wAf8%6^&apGQL3NjF#C<tu2blY*jW$p_FPXVv1u>DYCE?u|sMzQ$20@ivD7+nyryFuH9j464})43dSksc|3!~WE3+YRTM;#h>C~(PSiR4?fFYeJv0Oa^+qS*O!`-Z%So*yg2*utL^{F-^(b|f$eF{5#jy1@<&qrk+Q>fq*JqHbR*W8>FHI3^rx?4sLJWna1|(1Gu|`OH+jW!}q6A}6v5@yqy?I2#*MWM1sj5ts9k3XTU{aDPEewarEi04qy6!N00oN8mF_2NsjV7J^_Pmp7HZ^)|sr@}xZSLmFcV|cScBnF&Ns)tWZHmc%jkVOM`L1n_(VP1%i3P)z526`#{_6;u{$l1Wugxp5Z5Q{aGHoo>fm$e<NE*u~WWXC0{9J^S7^X!PiZw9S4H&jI#ikqm?pcYH0VF0MDn!y$hM6$5nktCcF}D5OW<_YSAz?CXWWffEMv)Y#(HgXEP*y8>Ym{vni9+tx$|S6bqNLc9V=RnXO`^#)Dv~yX8&N^FrpZe+F<FYNqho5UR;x*Eup0r5s13BH6I;t}%MGNlvolK-N(mOW(qThUOtM(kD5$YeP+ByV8(6eo@wkZwvS^L0ZH=}{+KdSisz}z!wlP@LY*|X8Et6~;MWWjkv|3G~&}(Rj)xK+*H5!PqY*k}PqNv$6HpQ}3RyGS3jcl66(Y2z~RwOpqD`47E*sE5xskGUvW~Bu(My6KV4zrfnkgZ!QGPPl-+hIvjZ3?!6t7xXxDYT<#*=<TT3uvg>J5+9)baV#jlWn?Et0}cLHpL24Qj}vUvolzwY?JSG3firLTP>+<jjL#Eq}mqIM#WQYLkbM6+Z4^Rm{!bc%vRZy#Uu?`lx?b_wxpXQWmnyOu&-iGHZWC<gs8+DS}kfzWPsI;lO-fuMYgJCFe?gGY*xxLjHa!zS+>Qd'
        b'f623_+ipoHlO<GD8#2j8qz$ZV8%b=IN+C8QV@R;dY^*2|3Zk~HSU&Oi_gMAPgJoyP&eqgZIS!dj)v-;KWj3nW?_IlR7R56|^W3Xi?MqlcQR-0}XV@QMon<yzST>9;Fr+HQlNPqEtzs>MYMjwsm*%dqvujCz>sB#c3sV|KwImAK8qrOJ*;_!`ecfB|+{WJbdj;LMD5AEuEN!Y5!EI1%CH>@=U~D$8Lv@*3D`!o~$fg}`v0453%%Q2G-)7A_lESzCOS5V%i)gHAG|iG$)IU4k+x9cdGPNsarj`|BQKZCZzpIHBEI`c2CSr>e%*s%ZEJ9+9S~fKStZl6@QbnfOC6i*drZQV>QJU6mCMmWgGfP@AsH+&&tW_Guv~B*`wbEi$OxQoJShYbWN<uf!d$k)0C1RRPmQsya9<y@IqE^~~N?j($)FcJK7p>QIL2!T`GuH=MV&WqqZIFXKb%84n2(py2iLNoVh^S(u6ljeFtA&&xHF-C>=1IT4dtO|KiS00%v8T<G=18)m!C?K{K5A@27R3rAQ*5S6w)<hw>t;SC^@<y&<6JZk_wU}mnQAThriyEGvn7y%zOL(S{9AWUqO3-ut$%-ASCJYNXj2(8ML?pA2ul!XOJgR8*$qS#DXlRr8jEC1mW^inwOo^FO(eCZb&e^aB#jE%O{&<|(QPrAB@EL^l-n|l)Hdmkg&2C+<T$qN8ceBX{keUc;`KxbT9z3s8z|C^p)8aHY*DR}Hcdqa%&4k~F_>tBXtK><sL`ne)LA1EMP&sNYGN%~vL;5UBHA=Yf+(#T!m@<2iV|U|sgi2cC{T$KXvrWEG>n@?8ly&`D`?s_iqa7kks~u%F|}iC6}Bx!ZH<czV$Gu=v}u+|kU}<5Nk}GQ)N3I`7K)>7jT$P%VyMxmqAJF;$e^tig0(Xgg#|E56oY7>Ni0%hV5=IolG_z%+NHA;+Z5Pk1!k<mTO!qCMv}&~WVMZ`qD>VdVv9klEk=kbn<=#l#RX|%wxNx!6jc;NM%0GY7}iS|twpvHwH7rM8(6kBsv@Ikw$fW-Hj1NILfWFX#YT;(Wix8ZGNp_w0ZQ4mT8h?0*jozPN!negjDllpMUzF1YZXRIB`ro%6vYZ<Hl?Fj&}&6x)=d#qQUzk0D^}Z9HgoaA*2QgT*rLXxYiP#FUTZU5)^)kfQd?0{1~nT7HpJPq%VSY&ZAL1H#Rk?W+BVddv~4D&*s-iz'
        b'Mv9`Swn(b84~uS!%RrD-Fs)@VtVW}G(_*5dCd}B@+}l?%txSzXbAoMR#kQh0pth*VwzkaLEX+byv9eoo*EOQ58~rZUiIte9NX27n)ND}78&=J$3e8G0VMjW)jkcq0^KmOPODSa=SVL@O6Gq9gp|+zfWVX`6f{m57Xqj1+nvAO7w#;)(rdHoNTCrGIMzd0lV_RSCv--30+v3_(+Y$<C`_8BlD=G)(8RdX+l6>)t0T2XBNszRWLPA><r83586v)9PtXh%;)S{TOCbBFj%Gr_y1c_l-C0HocsJ1N<w4|CatZGwQjUvfRQkjrNsDo<-n<9-xhFJ|*l1e1Dk_g)rXtGwIsWlrKnPS>y8ZDD(#x<giXx25c8*LjUrrRWCtW{bHgjO3C)V8W?M$2LquvN2TYDlWURx53ln`L7gYZ0QgjaaDI#b~T+Z5q*AVG`Ols5aU*+YHf-5k@xAsI*%mGO*gV%Grf%k(!z?ZLzB<ltPlpTNG_ghsy447Qou7*lR5?`x@QU+SZ{+dClw4svv_{&{`=r*(^j_!fGNah^m%Y+Zx4^DAY#VL8yw-U_>-YM$%A5#Tde|m76POt&#~VGPX-o6s2KnOJPGR8%jxRlQU6@HnPo<*-S!0exEDcnt$QLCO}yfilG)R)@(Fs0g_Whs~V_`S|V9&(8O6Hpxa{+wG<68nQDr~R9QC0F}AsF*;HyVvo)f$Qz99*jkYvITQ*c}Z5F^4tVXO=R8T7$QL8aqYB8mo3fP+xwUsu7Z8i;sW+}F&6-||qL2T4%Rumddl&aXQ+KjVUqiQvbR-~#UZIldcv}+ZaVK&i5jkH>m7TGjvv{hKe5wj|rD=LhpRuv$l3v6pBw#bbZW@y806<xC1vsPxYtZK=|?oAc27NSiCsEbl<W=h(o#M5n7F>INWWCLQf6;f7#GSZDkwHn2?EgGQOEhSQHX*C*6tXeS}Sg~Zbpfv{8#>I+|w3}ucQ$+=|V`?iUV$fnWY+F)QnWEU*(54g>g0QAjHD=VT!(xOfF;rV<#3mw!t&}Sjnzj;USuGKw+BIfawi1(CDyC6dF-5e?Z5wQBY+y@8V^_<z1*lC$QYD18*wM6Y6-A1RSg6}Z#-h<<QEJ8|2Ca%VqbQ&%n=5L{!%GTkkWsN%X>A(OMYL+7!fmA^8&gXgDYX_fQbmois~Z-gqfv;~(P@+#G#X~c$+Z=T$W0KE#fs5l*)@%mOva-d'
        b'MU4?@lTBFL8*LV%v8|1=Z5qa-MU6@}B-y2_WnnE_3fo1tD;q_u7Sd~Cq|qA{8$@hslWnqCEv#yd8)(r>Qqm818jTh-Vo9kfoBZw;JlkBuO`^$)f};@BqhIge?R|gW_V_N}itWG3*j$JjOi8c`i{JORl3R4UBV5|)6_^&&Gb=Cq+gyoD6i@th{9SvxgGHkjn?zBfDve*7xfQ6jua&v6CMz0?VNDvMOJy-_lVXZtqDaQXo|^3uA_D*xA|Zk#(iV{-(YA{6+nYgbS`l*Gs5C&yzu)h#BCnSZCtFKnep@#aWeO-uYAVLDtW-g^5hH1l8wx?NArM1AqEeeJCQ2#`Xo~a5XV*rGMUopp+A7Efov=29(%L_Ac5Pn8ep)WW)>|u@-j^?$*T~1sT#}1aSkXp;S+T5Q$s1V4(eqp^M#YRqqhn)HHX4)-8aCH^@4m5UXYqU8eB9r;<KAsXpqc_?NW@^Ek}_0bB%2wrWX6r7Z60l3nmy;vyjwt^)>annF|JDFqXo@CaK#{&uo;GEf`%BG3Qc2ZQ)Dp{BnT+Lm=jV`HfV%NWTgsC?uzId1%iet8K9t;5=bP>V@-(?5Rj7!0U3;mC@m5rA(kU3nHXacq_LDz29$3&(tZAao#pj)L9gom(!^WMd9N9ILMEe8jZC6>&>Cp|_bgY<bEda4VIyyv<|2s9ij0<Kw3X|+#8I(^F=|?AW~QcCHt%-cR=nM>uIQU{(YWmAC^-cVRYc<7y5z~3Wfdf%B#>fQ#NM3-nwp|Q7&Mv%h^UTTG7TFFQH&HQqHP;A)flu|jZ!Aa#!NFYsRT1bkg~wCP@@)!85E>2&@F&6Lk2|1sM93DGR%~+1SZ0b3Mpu#M#w5K&5Felk(3aaq_Qz6nr1YJG?+}%jYcI9!8F8X3AB<(Y9yLaWQL4JkfISXAvC5_HZiNqa-&K`Mv9AQjTJ(gJGrs5EfJ{N2njGIQng3lP&q0nRui0&*w)xu+QK4<Gv==O(NJS(%#4_zVWlaMVTO|tY9y7KS(y+cH4<c$HVGpQ85pGtOc<gV86}8g7_kX~L@_Zf2+2l4Gf0~wbk}TC1Yj`9Od$a+7^^Z1MoSe4S}bjhq->iQ(QM5dCdC#kUw2lGsFVHfd7^?wBv~0a!mvgx5sHnHX|>mOM7ASExyt2#8*;p2Ha0>nh#<>MSW?Rw8I;NrmG^b@<5yDbZku#$MTPFJL#R<n78>%09Rx^{'
        b'3JW&LDC1oukuwbhnUiKhB8#l-iAiBp5kx4lxk263z1xk7O`}GLgDjOSV5jA|ifGd`(HKaefEtLJG}1=3%axME!eq_A=XU!p1TtYvB|%7nLYYZLCXGgB%}JJx8Zo13Qn9Q`je#N?48tuLf}><MYDFQl2+9hLHX~4xrj$t(Y|LsljIwD75@u<VL`H>_5*SU0G@2$-5-81#l`|kiFp@#GjiVbhvPBp$2ALM3FcFQ4#YWri>qQ$TqGBwRY|UF6Dg9i`O;BuD+KR=XjZkTkBrJ)MYQO5+nj(`hv@>a&6&ivljg5>ZsU*zRh_IGqSc)P=21X*k9lvGNr7T#)K~flUj>zHvBgaAKz3gQLFq1C8rV&-cTM{C<{XrA~`dYjLYP41&wlyZ%FEWIwMv~oT)MBD+2@P$3TZy((x0{+7ByCB%w^VCXpc_nPWtF8&%E@QTJ55+nAImoD2{Bk!#@a(sjHVkF(XlgI6Jl&ODf2p((9LMZwkva%HrsNl>9#1trpH@W1siI`6>O{KiFPTmUcnudO-9?Tw_23S86zugnCNWi>oC-9w?-c44ZQ^ogRE^&Se6d4t2XJg*Sl6Ni%C=)V`(TY7TS$swPRR|6>2unSvG>vu$slBwTo-bwQ{7`p*FRRu48U$)SGN-8kx4BsWzgsH8e$%h}EeqZH=r}i&Il%vYSzrif33+x>GjMYAsQu*vYMpv}qecwvD1}HmNpSCbr2*i)uBaY?jtdgsqjBkQCamp_Q{zO|ctgG*;6?MHQ&ATSn1hsMx|<i&iy7XsenxW{Z_`QL(IA5~Q^nv065ygIgvgX_&TuSw~_v4XD^`nAKxO+AEuFu53}XRTd&NZ5tA67BOa6nk|~PQ)wMx)>Az*rj%?^iyA4EWk1wyTDsdZg&C+TW}!u`vY1k~+Jv?%ZCF0&>nUo*SgdW3*(_~PQL`<IHqc`f0b^ner5Pg4HVCvNRTjxZD<zp`ZLLvT8yi^IrnN1VO4!;hl2*a8s%%BFsMxC5Hk#E%C^E6N2GxeushWVQ3s@^=%T2bUWn~#Hf`Y46HDZ($%*$h0EviZ|Z3VVXsx?N6je?7O*EL4Pv@}#rlOrmNR-(2LG@6ZT32KeDjg5+{%Fu1M3W<rd%~5TsgxZG1w7r*R%VT45*EK>`B({uZQL2kcs*R|&u@oDAZdjvjJ-WMB%pLcs)@h_|ZArBTnX76AWd_P)Br#cR))O=>q_&D|'
        b'Q)IT<H5SlmOB)rjSlW$i8)H$ZHlo<Aj98?r8Z1_#wlT78v1-gDwlT47i)h3ZqR|$~R3_M{D$%X6Ya3f8vX+cy5^V;oZHm!qi(?c~V?=Fgf{jc|Hlu7-VOT3xwoS3BEu&TvqKjhNV{MCVNNQ%=87-4oqZW$Ajcid-MU5udjf!SgVwtEiu}qT1VxwCdQz)pT6<D-ZibAm)7R9V+)uO6RV%jvCG=?omYAsVRVv=TQ8)Bl!)K(gWZI!f{SuL>zVm2y`trcLa8*3VoBW+Bvs}|ccTEVsHw`R0x(rQeWESBd)){w<wHmK2=sMYqB(u-qV8cdhF%@$Hkv__+8Mp)5kWX(}TlxdN+4N0h#EXgYvjZvwa2HmtSR_*53d26P{Dl`KtM6N19Dq^+@WgBWXk(!ppVz#tv8$qcplCf%KYAXt2iWY=~n6Va%7TX%oR28NX7NCkX7LB6Sf~crWrq~i9j8&saR92$Y%VM#u8pg@15w^*qiYVH~EfpA`#=)s0NgAS!MzLhuR8}@KBWR49Ou}j`VVbd2ZKBjvNo*#q8p&)`FvVhx8lg&=sH|E{QMD09BE&*86BybJ1}Y;`V_4eQjTSadjBHetnAnR&v9>E1B&tefMJBLo83L0@Xqs(el0!(Cwn~kRZ5pD{q_h^1Ak~VS8nL9>LbDSZFb2d?R9GWn8n&Xbt8G}-i2ioR$>`btes<4BR;H?pRtL$Bvum=d`>H!z3cZN6h_*>>LfVV8Ev=~+WUYy`wxedX4V6~VZ56TwM%z)g#Tt_Zq76m00$|pSsI+P-D3XYcfRh?a8%3zmJ=ZmhQAR|vRS}Je2-KD`K^jX$ks2h%q|u{B0~F1%w3w<kjKw2CCbbsExy+cYh}tcnv1qGil7_5m#!^Nu=FOd@d2Q`2;YQS%63T2_Vkk9iOsOqQlUhj0Pc6w(TCsvHwHm0}*sY?A6^j)X)MF&YR=}fH+bdv}WvydYHZ3%xY-NR$5o1VLX2B#R*{PVR6->%wRtnioq$?(^6(zPH+DeRA)-@%xS|)5`8)(8wYAq#WS_(}T8euafG?WIjE3P|6=IqIBsuO67WL30M)+t*y+A&*gSleWcp)|CULMv>_N{Y5DTQewXOB-rZtx>i$qiY)?OxI1hv|=@6)iBtKqY`AbCdQ}=HIo{OqzfgiV;VIY*w!%tsga`5g4i*cNlA?q2x6p?#<8?*sIeL}B?d8uYJxPw8!)j_'
        b'L^NW95m`u(#Huw-5+x-PBuN%BhFYU*Gf-?++cO5M1)|o}7$vsGQ&!BSVXGRp6bfy&(qgH$tgV??)N4kpTN_&zBF3oERxM^G#-nTzV@9-CtqGG!tz&IQ#<8umn@}hzw$#NoP*#;#)LKf7QEUWjY!$H@jF{R9D^yy<7NRJqDAHQAV%jwZ#8$CUXvuAj8)%^0Ow?OxOjb;78j2t`sMJJSqiq(X+Y%bulSbGoHlr3b7L~B9Efm>6qbXQwlCg@UB8{L*l4zNg8)&T(QdWYHwkj+VY*1jqi%Cc(vn-L4VNtatl_hL#7{o<cHZ*G#Mx#O$XtGp9M3tfnB&!u;V@A|UCL>W$T8)fJQCck<MY0qIELbdJO_GfU)-{b#QKm!%jiV-u5Ei1*v{eP8QAuF6qhhRBwWbt?qb3N86jW+0GiFj?(W6opEQN|OZIVr*vPOz47_@CPiJJzJD2q|FZ6=C}gxWSEQLPrDjZw5}qS)9lXxhxdqeW>pO|)ATQCQO{sLEoRlv8A}MFLhMQEY6(K$TInYb6mzqiR`@s)3ao1!%EaEk@YIshWh<6*CnT0j;9eCPt{nwk=~?Dh(RRgHe-FTP3VTXt2#uwdXCQq_)M~+L;9=ibRc~HehW9kfUO-XkoM=6jT`4%)vm-M3AMTFi}aF1rk`3Ff@@G6AYn%ieyH_RD~fl(-M{?k{bx5DVS!FB*e-P$|Zy*nHflBA(+%cRFIhf%*2FPG&F^j45m<+nrP8w7E5IyN;JfTl9D!3Vp0;6tZA%fpjJ{vR%JG{(nM<^T0*lD+ht~IWg7~av1k;O$*79PHH%S6wo1}enKL3kows?lTrHz)V-+T`V^LAFV+y+~nkuqa%V_6V)Wg#&ZRpyLwQO|RMpyWn``dbT%WjrVK&)0}ZMBfJ%+<9ruu&rgqNvoGD4A4gkf9_DiX$+VCP*ldvT2yxUrk!&dhN<fG+RlfO;*OB&~1s8C8!L<K&BeSR3%ViHj5<@v~4D#A`@yfQJF`Zbmps@Y71nkHj+(~Q6-B>wjn6RB^aVINw$(QP*~BiqM+J}G#eWgV^(5=NNi|}Ek@fBMWjtakX02BmLQWUw3#52V-XN-8ybYPL~KUJjYOE#DQMcp#9<VnN(ziviIE6JMq!e{K^q{DY>Z17*&|>RP2G1lNrrarF<6<B8O7H*x@cobnpK8G8Ho{MB&3WcvRF2hDw9;0ttpEbrlAR1ERz(;'
        b'tWk=~B*`l(d%HtzTV)w!$(`IoXw_(=QMIDeLdMiujZ&46$QY(<nvJ~dn3|HXn26Cb)-{M}Y??O4OHq`QCMdMcvt(l-vqnH`xy?xhMAWS3J6NW+Bl>z-g(&B@$k8bUJKTZT^pzlkSkWetD5TItP#RgZiY847F&bn^V#);-C{z?}8i6#j3t^NJ!!p$=GfcArf+E?Pl2c}tKvGGjmz#9inJjJdTled>`He<2RT~saWpdpnV<eQ)#X_c8CI-={NR*9=Vq50v_gw*hs^+#R*_8KkvRa9i6&NVg%xKl70<&$tT@o!~jf&e<Ha4KqN>F1ZtXi>Xs){gecU;mVCA7pLBuzFHmd3<tHL_DP0XE50Q6?;;4K|XKN)R(+5@M2rN?6e<TK+i!jLHm`b<rMIl)SrkST!?k%H<}CC@V}gsy4B0sWpt2v8zR~s){UPnWQS(D6KIvQE3q<peooc8ltpnG+?oYYiw95H5zGZqQ)YGNug~FOhqB6(TvPmOj^ln7)xqqrmd6;RwyfMD7K=kprsO-LA2CkZMG^c8y1XMttPWkn-zvA$fc?*Z9`Vu6@_Lgg&SovYB8&6W+WQ3VzF4JQ4zFgDmA2|ZBba&1+_)3ji{mxv~7!Rj1iM#Y=*RJ8)IoU)YK)lVuXq{Y|1DrX(^;_jf#^QGHBK+O-9MA0kRuKh_YIY6l`gcrd1lo)g&O<7EC6oEgIHJHZ>MDD#q9>w9%|=ZGxGNL~901QMNYHZ4_1A+a@%c(OQiqteay|v14Ot6B;O}*s3hiw|2JSsY@CesIiwW$QU&eTN^UTvSVGPTY#lOqgIw>ZIl{Y3Mr`4%Ft9MH5QDO6cw~<6{3q4q&G{MHep$8lBCd7Xh<rHVvE-pt+J)5jYVu$Bw-ea)SDK?qAeOktXSAfM%FcpMHyzMFtJ#R6^)=$G?q1!Sgb`wjUy`>B4HLSqQ;^F5^WVm%4<bvA&C}@Sr`dSnF}LgtR*DO$tPJx2*hI~ZLy0Wu-_PlT^N|njA}NESuK-mCecw)8)B1Ds}*G`F>Q-bR-;BF#?)A06&kWpjgwKNqZ>g;q=-O*8x%|TTH+CHB9ay(7MY-lB&jJ)MGUsls~c+;HImR-Ewlxwv{AHd6&52vQ5Go-T9S%NhBBrlsIjP`ilo~cXvQ{;QC2piY*~~TwxZaqYKYZ})SGEG)=iB;sx=fcwHVbHu_cQ|V_K-KteQ5_VzH5%MvbDh'
        b'TH6|=jcD4%sH1HKS|Zd`TVPsc6a<Rcq?Ifxi76;ag(8Aflu1%*K+#6l#sbMm)JdWWZB!MQgxHu0*enGyVi83eB&<=iShh_ju@y#*f~q3INmNNG8j_?ovKG;?L81tx+ZM%<5T&zfDkzIon9OFPqGU!ftZl58jab^zSOR2eD8g(cvt*hW#@RNcqXCU!wJ}ImD-<T9Rw^uLsHSZulF^Ewr7aN@RxDz|NwSm{O`ys~BGUvl6-APbQd=mbYKu{8n%vViVQfnkMzNDMhRji*Nsy8@Qem4iD?((pH7T@`!qpn16lMFjHKGFi+_DByBTUwkmT1um%3&r}h^$K^YAl-wSVEIv%_%jch-SdZsx2m2A*3{IFT0YNn^CQe7R5%=Xw;iUh{=tjrk149t&CNoAfrnNp@zXGqZZUw60xGuwoQW?HpR4QHDs(%76jVGsgzlP8#W7TVY0228&cR=whbChNf_AHjkIiRZDOorL2POY)MF%RD;U}$(+x&LSuKPqF=JCUDnwGo&|u8AO_HD>(<~uHq^b!fSkzj@qK#RyHY!R?h!z9`G^0si*w#p8lGwCaD6y~=gIL)RO-89n3Tk2v6_Z%fhRI2wG9giHMNHJ2W>9F>ptdqpZDKYGLq!^mDW+0JjgtkW+BAlXWR0mU7O71Zz?R9eV%RMuRADuZNK#uAu}Y@YQI(9W)C92@Hpx*XV_4C)VY4G+M9pN@jT>P#v7=2HnAB3TWeAF8D5#i{j98h7(Mgesrqg7`(@INaGC`A6R8<NEtVKvQCNgN7HkG2n1&G9A#*HzFXw|04rY%O4nTr)Mm5fAbnv!7=F*S=OmIjF|k)Wd#mSo7a7LBN*YX&xrNs=ink&Uou)K-e3(X|yAwGmjTwIyt@TPWC#q?1u5n`SnOHp@k!B@r~HSfa^_HjSdh8Z}C6no^lFSqedgGbW0}6bXw&MT#KS#Awt3sVx<Xv5GN8wl$1x87helMOdvAY^54P#ThbMSen7AYE)SxM$~B{H6#q9DMn=#lSa(eje{D40gY^slxQ&)iyH+^CRtMvL8hf-jYh&osG&81mJ*C<m@%|PjfB!frp1b2TL_vlQfUy;nXyr0XxBFEqD{2Yv6)7wpxZ``k!A$2&hD)tJFAS8T8(L-hL($O`TKg_w3p3Zn{VrOKINDslOr`rl*OXa8*6ael<v1MYR00mV_?x_O|=_s7O2X=tlE;bvz+X$*=*#*'
        b'L~v}l%Y#L&B!_KnmjGDW)kdt@Xf0MTwlP|mqbabXYBp??lA$d_P}Qq#``n@ZcWm0TVYd0Ix?5P*#;vrKMS?&Sl6sOBFgMK_4Bq_a%`vSFGZRdl=C7D&;;NAq_Rj|u#b;9$Iyv6?^W<7mTESVCeRHxz>@MCAI*R(Fg?8V0ab1+w{pSSOt&=irEtNK#Ov=jHs1(Xp3e2skt2GswOe->lGJ#pKwToz*_4jWy)kRBSl2^`+En?a&l8G%sL7|DGYK^c~HjSvPqiGGPEtJfPm`Peo7RIdDnn^0i!b4UpwAj(KvRh$#>g>xU1#Dv$)M&L*Xx7AIWX3ksnlfaqMHQn_w%IMQn6oyD6k9B5sj?EGOw`(D&}&*Ulv^lUC1Y4jZL-phffCAVXw@YpwoQXkB^D&7S8+CvkI%ZZoTsh};*OHCX4Y7-m8VjXYqbrA-GtIG5=8_*;#dqzMjJ~qX&Qz@CYESSl+(*|V--fpd%7}gM2T0Mn{tkuM#6V>5@>-Ugt1X5Y*usm+uP1zb8-BN+_h%30t^sxht`HYWMe8vC9dqFlC)`mj@6|<J6FBNo-pz#usSLHju=prmavY-IAil#ddc#$lt#>o48metHYl$Cb-0Xpql|ByleQ_hbNxXm3Xa&8$+Vg)MTT24u}!I9nu64WDG^E}+G(<A(WM!hgH+Pf5se};(`Z<!vQuGM1rS7dqd6S1V-`$-iz#Ga9Y87)rMDV^-Dt$}z=laEY^kuyiA50J@AJRD-)2FK*0$)!OOX$F6z;5$<)@d#tTF|2*IF-f9=x(9^8z_5D%lEDKP`GuqSF~qP1ViAG@ZKPlGv#Z#rehlem8C9Ujy8eX207Bxb%j_5>yx<B(}xw=y$sGX{{Aev1HOpiej>uOMQ&zo1CJ=yG7k8XqhbNdd=$!DAtX!wH8>@r~F#4MqB3TuwP}&md3J8JzI|4?8t(wIdv3rBZsaTSN1z@QK$2dA&&LJu}ApQELpn-^X-4Hx@u%m^{>6iB8lxZGnwq3{kyH;J-KC0z%8Fyh6=E;l>uYztVklrEEFK9qb^}T{``4(8<XD{dp3H7Bk&(E5h2=!R(<riRz)uA{V83qg|nZE1wXxi2o(uC+GU(q$&8HjES{mUDt!dBSJ8$bq~8t{^6BZ*I-(}2jV;rl;IuaoS#4D4muaUoIx|?iE#9H;wAVdw%GKhR4{vkWn#-Y0dDt($UBndN(^L0+fsyt0'
        b's6AGyPO-`3Rprds9nqhR-h>?+OdMtT`TIo;62KD1pUuuQ8rsOe_MXJ^kxffVJfk_%1F(+&YJO(c9pyYtO-&|i>9tIvr|zODDeZAK7XpjK?>EirE*IR_*~RQoL`FdnR8@^_$rPDNiAk_Vf?*&mQDMejxMmd0I-Oyp#MQ7p$=MYaaj0@05JCL1utt4gvXi|0?G0YuIUjn@ekAao>QT2Fm^3oG>|=E{9@yKXfkZ7^w{F5rqa{O!N??B#!%r=@Y|>V|xmz^0h=X76b~$coq(Hhmn?$nAYwYPJldtohE@;^(Ou0eX;Gf-o2<VEBB&aB$6@j4nFCUMjUlz|~DWu5kT7%{lf|)QqBo~@RCB3;0+!iT@hek|PZBwrj!_&Ro!r}!HQ^oU3aLL>9&WX|PJA@)dfTE*o{cc<3U8Gkzv1HU2@@?6QEZ^^Ripfm=t<9HQN=BfxL}gPYBK}+w$!eCNCfg~bC|09bgIc7G`|iD1wa<5}#8V&^BFxfkGbK|sL{v;tk+EY8iz%iE#Hni<H8LfOXvq9WQ7vlGrC7685*Wf#GtQ>NVv>rpEwXD=*kve`L_}=WW{iPhq)>?>(JwBUVx=QU6pv2jahNxK>(SF(lMR%~`L|-~?ca8-xo9HAYK>U8yRB^&ysMCw$1AtaV`iwf8M0{#iHw};Zf>@X1-#cN+}h^3&6HCtQALnZ5n?`jWIygdvJx8^18Zp7D`X|Kq}dB#jYiukmLq?^lm7m7@Y(hnhSVR<-I=MfnJQ(in<&V(!J}-#NjBCk32jEUnQY5RF__vl8&;OWjIE5U%~_Pqsfjk$El_L**s-*hHrXwsV`EWjEmW0~Hnuj{Q!!atsI7?<Rw_Tdu32sE71~XejEze|wxdL7($-N@44^4C#ZxV78aAlb#)?ZUyRKmp2_ln!vvNkkv22h^T2n|WWSeuUV$un`zwPeWwwRJ^7SUA^s`&i#UBB;r|EqobtL1T;_jbi8shY8>WD-~eF;<gllw?}W+P0+z%FJw2Z9pZ2wPL0F&Ra<}m9VXZ)-;$Jv*oty0xgc6HZxlrQLSjz5wWU^XsR|NYgQ{3&}>!>6^Mk{jA}~FZCJ&veHqgVV`?__v!-lOlE${wQrOw7wi4J^WpgUFh}fpl7Qs?BDz;LL*_NAZrfj7f6fss!i)|Lgj8#diVz<j~mQ0evDAg543riG>+l{u)Ov=eCC{{L`U%z*Gq_!r-s|M9e'
        b'NX@kj(qy#-6_jSm&7C^iF<7SA5ly9T<E^$Ibls&o-Jz2$qwF}EiwY^Jkw(TevW$^Mn-w!dEh{$JG?r<srfs4nCNiiEiL$Y^6^tp8#${oehBanng>2hWvo@>^iWb!sv|ABXwMuL@WoBZE*|t+^V3Qiyn^w?^WR}7<m1`8)RkEqH*=!?PhGeFZu#u^=TEkY&7PMxuwKf*WY&O`oQM9IQs!N)=Y+5m;F_~1R5~D`dk(Q06BWTjv*<WL<+ZD448%r@vYa3Q05@@VyHAdFb*eh%)lv8agY$&WNVk>D)ppBF(TFphK)wasbnt`dCEhrj*D6FG0X%iKa)wMGy*r^*LnvyF;kz&$nHiWAphN)$gv}!a<H3}`WD>b0RqS*qJn{3G?n$|68O=eqF28(SN*4V}?Qw>`-w8TSG6}GJ!vuZV>Y^KzjYHUokvQ3F4g%ZZBX=Jfz);6>nD`ME%nrbUaw#M5VW-!>rRGUc2OqSU;O{mdoqR?!bimYncnk^bNsMf}#T8&#9NwzjkjZsNKq}8KfNXAVYMH;Nkrr4u3Hnf6mBBrR?3nr2+XtpTTs7+C7EmUaO)-?%gVMeTJW>T@0nOTh~nQaxZv|32nO`2AtT8*}i8Je+e7L6FTO=wGOYHX^+DNNc^MWvL@C9*YbEXzX>Xw{lCYZ|tTYjUm9nKUdl4U}rqy{;L{1FULftsOTZTPtm(+D&O|GFc&_YBe#XDWr^MNf~Uc&7)OM$M?;ijj6Htv5t#cQp`<ATF_X8)<$Y$YBe)vkgO6jYef-O+KV!_O{kh9Ek@NqtQDEIt(q)okegE(q+q6|Wj3w0+Ob-eHnb1tV{T(##_6Jj(H}dnYqOe?yC%?W6`2lzbRx<XRayQ_&Bd`6O{fY&+KXF7NLrfOTGloxTS4qsX7Bgu;;cbWG#)SR#+I<8SO_GG1m7cdvcywj)@)NWr}f>8*rrt2(pjR`k!ek7TM|@MTN_2JP+3ZYSv=oLh|y=g>vGas#w@1Kac&8XMny++wp!An>A9;#pXJItvHm=hUTd>fGL}2L|67~=S4qC^RGN({ScbzBN;FE!&09z)&09O2lxocyBAQt>My$(6O}9!bFvOZDp_G);$r5d`v5jL*U*5U3l#@YYCdEmb!eW$xiyBR<%HeEnDYVE}I%W#NfPY5w+Vv|j)*B^@6d3I#s1(rTc3r5lgOPSnI94@XC*4N5Xhrq)=*bsasxl%o'
        b'-_*tn2WfYbqskOSKuo+`jVxT`FtL)eC5gv<UX(6eKQ|Wl5J(FNh9yo~H>YAu(eB;9p6l<|k3w(MqB8=t7K)M}s*SUEWZfZSNQg4XS`lBxwbomCw`yqxw>NAVHo``%S~Z4IqZNut_g7)G1%pUQB@%>@sL4+1xQ2vgK^3B78I2IyAhK;lrBO|!iXhDxDJ%9{k|bQZVxuNx(rl!dn7_{JGb3jG+%SU}(|_k}xkZiWr5!1#%GhZQs~L$%TE%U&R@F?jCb6|Pma!WtY$38uh5M-Nn`Y9jV`>X+QL7|v5sEgc1gTps0xg?G7#T*8w$fTQ$rfy;(fw+!%9d7@Hf&hKWQMHN*sWV)(IYBZt!ztH$|=8_Tm1R|-ec{GR*JS3G`6!FQGVTAKRLU5Lza3@+~rbXTD4=H&8D>(6KN$Z-#F~7)PJPVnJC*%9EsOr)=5(sowdk8E2Yi0Hi{z|pZRxKirBDPHEcx~+hWyQY6Oh_`O4V&IX2YWe)ZcMLPGysXvVgZ#f$4qEG1KOYAjlrsz}-yGBs3a)LO>YG;LcZ+b`xTv1>gq&Bw9Mx~iM7wtgq6B4sh{9j&T_y5+W1lOhu}W}zl)f5p0%(ODxvn#|CaX=)yaEh0#ysv<&3gD4=|78E8LgGqe5Ql^w_L};u3a^<6J0h1{d(WWe0R5pWRt*UKEwj(s6G)Ah5$+bqsirNg+GfJ|IRwyzSZB4R`CTmJ*HU%>Z*%fTshFZeWmbS`P$g!B4V6sY^Vm3so6G&;LHd3=j&#j%cZL4CK*=PuxGgic!u(sN4s<t+eYShCMG_`6*(JL^U4YgV;V^c7uC9x!>BNU*U6qcsUEU4Nl+KsJSRN4tN+f{8+qS!#%mRdHdjL{a<irB0Qv^G&zO2vt`twwCBi)FP;!lPu`t72NjmeE^8mc-dx46<S@VJ2dV1#OzLjB8D($HlsDA<J!)%&Zl%nWWn#ED~)-%9&F&Ra*lxwuZ}OwV_(Z)st%2wT&Yx)*7)yMOiB`CTy*W#*-Q>H@`bG$jq#*v1PK_nzLeEhcMceu^U24G$m*vO|haZRxPPznx$bTNG7Xn#fh-hV4GLOuvOKeY{JR47^bE&n^R(&BW+mP$uYUvD3d7~)hyWxHImX+B1~<xrfS1l43^DEn6lbND>96%ppt^tQzf)&#>us_HmJs^sIgY9O_FS_nt`GX63YyxY^vH!6m3Zjs3oxynIfsPR&84a'
        b'Hlo<plW8`lQDBNSqQ=%rH5qK6)*b%uRp_$D(pHTLvPQ<qM#hT?RFhLlwSY}oO2*kFGc}4z7Di;X32!;V<mzb!ZTDR_-n(Sk3N|!kTJY7)va-}tp>3vO#MH6~QJ7JQD(3#R<+PU3qimKn3ruBYY$Q`FVOuJg$zamWLbWq14E{#@HuTbLDO+kaHd4llu^6ixS}Kfc(Wu77RBHsVLQ+{#AIaIK3;gS9>4+>9e@=3O(k-x)X#~{NRV2x6HI+a%nxjfah9yZ5u@a=Lkz};9R%tekWsR|{mXyjgwkT|yOsv}_DonPMZK6dHwvtL~MB6OdQc}VxW@aQUCX;IxvdM&|EK@=uskEk9i7`o(5)7$C#fn))7?Qy<ilofd`MRcvj2mRiVxwX)e_b<6D3}`>rLjeeV<D?V2B?cfTNo&)v9VB<qec6_;`W%tjLc}UiXu#AK$z5R8)BGgEYzbAVuX;XOhjL$bV)>`6j4SfkZe?7#L-A;Hlra_X$pP)_o~PIcM@u2f4e$UWL8GX+hmzoMWmxtrKOb<MwXD)CP+eyBUr6XDQT3`OIXztGg%UoLo^h?tf>)<WOts)hJZwoSP3T@=5N>icdVL=M2Qsy6vC5H3<(KrCf0-@iGy0kwPI6LTH6&-7RK8K%+|Fs+Njd4X4x%@Y{_iewooOrP|<CgiD0bC+ajh*8&qvyn_MxJ&>L$e#EnI)+iDUp(rrwkAQiJKWg9Ct%S}|PWosn1Q(6mQS)m5eSlY#F8#8T+v0D*MSepvi4XtX}p|z%LHA`ryB#Nv|ZHBQX(ra5uiA!diVH0H*wKkM&wuPBXYBZZ<tVN2_YBnOZCTTKTDOsAbhP90*iK_yERAp@zZA6=CLTqbeR!d?{Y*kTgYSe2KTN*YsW@;^n!phODqe#nRRg%`0YQs^sqbS80Oi_};f|52VEwZsnHB#FZv9>7N6j8CWNZK}ySuKr?QDaGEH3ekbV{I1OX-d>>s7q39nAC#CX^l~BQDW5^V?;}6EU7kI6KXAD*;duqr)1g}-OIa^8d%n08ph1p(N}fW*u*BWqN8e(ENU!PYgx5skZK7Pl*v+?C7DAuD`_?@wHBJwZ6cdx0SGN^wKTM<wo%Z|k|fPc=9@Y*RbZ@9vMpqbHE62|O){He!Gjpon2oe-lxk44!HJ^FF(g?iqREM$?{vW+v}R*5gA@qROoJL?W@sxU6-pxn!(>cWBDe14ueQxx'
        b'X^pUGsRI%kNR3gnvsl|hM3mG<nW)IkL9s@~qf*69jiNJIgrc-<w#G448j6zJKj-p$THae5Y*tGcYS^Mo5-nt?R;HGb8}7TceAF9B176<$dgNyKLblFYWrBA*w;8$Ju2E4M+K9E3X&9J6L|}RJ-oy&Xh(=<`NY65MGicOER+0OzF76N(w4yC#Ws(vQ%UP+cm6^7)Hpx~fv=L&hC9$;;1s090R>rn9f=Jk-8aAUvqC;v5%~;Jw&0A$*SvHhrC(L!5Mrm71Wwb`d%2l;hZEQ<qwu4QxGK?j&DYBF`Hq_Q6+iEqmYZU}-suZlvsx6~!Vp1)P6-YMuaEURAZAR4=OK6JJ!%VTZii~BEA+bh^Ze3$yi&3o>#<8?&#YRI?S~lBkVnr)fWj3KhX&Tcc94(8vRb<D=C>*kufYn^qxs9=+wPeIb+rF1qEj@OKO=g;HlCh%^w6iq<NtlYoDohL!giML0QYMtil0g>9l1We{Su|p((O}xB+gS>YWT><OQMRyCDq@%W{Pq9exwKfVsS%SkW@;;I7PD*_DT`KvV`EWiMMPn;YNHyGn5{LKi6UE6poNJT(3%4!8JdcXnX#i7(laKEMzOOC4XP$k5fEsm62YW}V`7pFm{F#~G^LWtt+RcOM4|h++KHA}qejIR-gKEZV#&0I)<)7TjT0%f+LmTZ3NvamRF#-k$sjR7V<yR?YKsg_in452sMU?4lT>R)+Ob&Gqf$W{qQ<Dju_Rk)jaD@&v9%V)Btp_rjiyvdwwM;SWUQ)^v1qIsfTE(&ZIfEXv9bo$5wu#ytw@y`jBQ1eXsAslvTa71Qbx2kCe&8ZvoczvYG^4Yktr3ZC{tQA8)IoJVnU5pW-+#rhOt#e1|YSQRLPZ$OBk(d3X)qj3Th~lRHB<pNERU}gl#Hh4YH9bero1~*s)QJic>`_N>gUljYifrsJ4Q(Oi;)&Pz0NIb+l?tZ`L!WeB*?ht+we&QdtctsK!m2Su1&4p8eOQk}Lb})Bh&iZ8a*}ES73D^_N3zm5fnkGLtNfmX^g!F<TUt(kR;!Y@<^(HlrwFn{1}F6&pnw)NQe<4Tyx>`rB6Nqij|tRid^nSv9FGtfsV-ZDQCAMzU2!8bsAh63JF$R--70iHSC9A*!Oq7!=ilP_)?zDp@wkZHo~yYDEPkqcWN{&{{S&*o3w%7PD(DWmyVS7B!;VVyzo!sG`~nNl=>=Y{@MewlxOY'
        b'3s7pZV+p9MF)gxESX#|3wPvy?6{}Fx7K|!dZKjDZQVK-EvnvF!{IixwC5nkCt&-X{m{kC1$+1LYDk~ZU*4W!owu@10TG6Ir*r-it)(aFBBnHgPt+5rUgD9;eY@11~io{zqlG_?9Q5#~5Xw+!7s4Qz1#ROuu$z;hTv9@KgwwP?2Oeot!Hh=MQmWs1BEdT$l(`c-17}XYGQMSHZ+Z6tFT#79qn{63Pfum{?u+6Oz8)>0q8zDtdqEZ1HR2f)Gm=vWp*cFyrX31<(u%kA`3NtfS*eEkmwi{O2ut=pPvaP1b*-L5?W|qt-(#%>`*vzIiF(4$_sjyXPW>y(lt8I~N*jCiG*#)t*8q-+Xq$IXB#$~D~t&O!BD_FI*C?g|HwtBm6Qff9fu~Dt6EuoN+Dv>Q)D6GP^*wWdGVzOHrl+8g+q}x*qR<VYrHLS%36;W*#vQ3m$(5bLnY-((@1!kiwHpLn(h_J1;tjw&!jhLXU$~79cD`gVFMQyfLmP=(}XvV1)vjw%KrHUC%hE`K4nKatSti?7OlF4X|TWzh8OlVluv0GBn6|^NqX@=CA5g{Um+Db~sp@pS3YR!_$%Q9@MYO^h&u^S+4B~7ByOpRJL+YxPIg|M3h+O4WhWm`zvOw8L@wHryaYNFaQvTS8zP%Bm|W~LQN+Z#z^TVj(bYBthFw%S;x+SxW~GKE$OY>OF18(C!nvsMZzm4b%K*sN_sYORu%!7ZZNn>JfQR@5bJTN?qfTN=qtini7^Hrp90#b~yJYgmf4Hr0&9Y-Uw9WipHk8LKvJD#C$VYTGR&*-FaVgqWtqY*Ce}jcr8}HrSb?NvvieDYh##*t8hTuoWeg#k3HHt4K{P6_UxVlG!lROf<}CZL2F9uu+;JSk<vBGX{zhHrB?X#cKvlv8dL7woFtNlT^yUtZj*5MyyuZN^P;I+S-k+6{BR-Qzasl6wRr&QkbEMYc|O?QrOx{SrM|5+SF?W8r2%sv9_>;X3AFCA+=CeRupZkDqBi6ingj-39+mu*kdRP+iWWX6`M)0t%9~T(ikO}YRs(0i5A&LqPA9Sqh%OND=`T&D@KUcOGO%yHlo-~No|c{v|CuwY7=8@Z56hoYF5PAQM4w=m9;6h%Gqg#R@S!4GMH8|SjnQ+GN!1tux%E$v`98lZ7SNMXibRPky{z7HDa??7_GLZC}lRPW@R?Qq`;;FHnpIuCasGhYEvOlnurrp'
        b'K~YAiqA{#hv9&~0T8tI76w)b4jHMwZ4Wz88tjt=IOsr!?sIgfwq9}_NqK%7ETSc*~Rf;VnXx60G$*fvSArxapY*DRP+f|K=R+?<g8lzQ<TNX4)V;MGsRBcAq#>I%ER*kg?&8<mQg=U~?&8rH^+bNV}vnobN+g3GZp|t`A+LIQeMYb(Twy4b2n99Z!OEFk%tTreuP?f7Bn6;?eXf*{0wJ6kWMx`wkirJc)AXaUwWie>2qgbjo*-epYQ3E6uEXkr2sWwtrnKlWii4$11Qxr2s*wjRnqGeGvj8-X_G%;w&G7zDxVwjT!B*d7CEi#0xT1~VigGEqgHpM|^+C+;WmNbNx$rh#*jVx)2G8vf#WYuIXqimXpq|u`lBW4MiOreyG8YJ0>rKU{@6caMYGh)<jfTL)zhN#mb)N5w7ijAnE#?fIaH5IfPqhQlDl&Dh_7`6?VnAi<4*%Bn8HZ>8oGK$4&AYn4d#F{Y+2*zk>V41TcB^8h@6lwuN5U5BJGbyq$ks(TGk|?HtMpCAv#9<5;ER+OUKr~>91d~K1Xs9b1j8c|D#-l<^DIlgwQZ!LRDooI3$&rz06G}9qFocsaqGB@|WKk6ahRWKRVn}Lb7?D`Wu~?%NYBn)iG#WNE1e8)^V_2n|O_a%oNi=GVY^0e?m;n<B5*adSlNKgYSc46!L@d%%O)(jjOA{IikwvyDEk#Dy*tBa=7TGE)qiV6ML|}|y(N$YfsM}C#Y}7J=Mm1wrQvq8HRxKH;C95ko)YzkAQL$y31x7848%S+QijvlpjLKsbwiTMuN-IbdrmZZN(q<%7v9Q|FDN(92B+0W#nhm1Z#iEFaszM_|%34YSC{s!*HVkc&#bZUWXsJRqMx@5p3n)pDfg?ngibTmp8)VxS5Ht+fG*r!MEowAcDk`Abp*4+S#k5pb*v8sTR91qh#T1$?jbyQ=!Zih=f{N1BLYhNRD`r+{HJPMY7Boz;iVS0E3}D)^qBhAIHq{VTX0Vx+5|yJy)f!A_jYbWUq^Od$8lekXEwoz3gxg{%Eu%qM3v5i<DmEmRD8#Z`2~`4HXrp6B+6s-VrLm}}O{m#6v1HcCwvD2!kZnmu(Xd$zR)W-8D+L=cEQz5ij9A9eNod6-jT>znY;7A^Ek@Q;SfIw)jMNlNtXSJs8fmIF+BHS2QKGR$QAHS;OeHL>wQZElRyJzGP*yb>RK*f%%GhHCYhtymYeuYF'
        b'Vy&5ol*DSr+Dy{6jctu>qZutFlGPEmHq>it8lz=m*)gKU5=e+7qK!1f*|ReVl_+T{(vu{UVJ(dzumV7s%*07zii1on1f<JEW|?D1gxWE)O=z<rH85$Jp@z{!Y#^qYYNCr8nu&tZTN(=4EkzMxptDGgl+jGsr46xI*w&+J#>tU1nu`G%#bl#Yl^Z3KC75ldYRW`d(YCfzV?b>hwxo@yiYc~BR@qvav1y9f4Q*n!im|GLTN*5ui)vGAXxhlliJ+7w+BBJ(X2#WxS|ez*hMOo>SfqrKs$#a=Nw$KiFg6revX(Z+tZEZfN@_7olEo&`Qd&(F0!0SVS(Yj?Vu>b3#;Ss<jas8(!L+7|wvCNr5wk2?6&Bi!QL(5RNhw=1QwrG1!jocblD0{!L@laBm5ptxHDV&gtZQwJjAaR%8pfhAOg6xcq&8N`wI<7C*|9ceD{V^IO|qGdMzq3>WK(9zw2hNy!EH-wjYirk*xEEHC8WlwnkpipHX|EGD4AMKV<t3cnXMaR8*J5?CN*rLg)mcWrYmb9rG~89vs%gxsgx^bR&BKzRKiB132j)=%N1xg$w*1H8aC8OP-Lqb5}>v<u^Nr2wzODM*s6*(V{BVfDvM(lriP7J)S<DdDhmOFP|HOop+z<#qfltA39Av1jU-}=Xwq#|*?^HuvSd>bt7B9q3N?z+tw!5YYS5b4+ATzFw4@aj8quiL8)UY{stS!P%~@F0nOIiJY*x(8qft?bEk@X=D#p=d(pwv1j9W&=wu@sHu~b^oqBX2-lU9wHw%Zj(Hqoep(OVWalEsRHM#fEJXr$DU00yzG8yL2OS~V1GXxQ4(wPR};Y@0SVC9$+yBG_vIwoRfosx+k*+Z$?%qfuzonvBb6#YL!P5N$@-tYZpR3c*PQ1zDD&iW5>|Vwsh&tfg%#D-mF_5)_%Cq!NfI#bT7w*%m7)SQHd7Sj|{aD>f?%*^^sELQ#^jQd>c!ipJQ~SjB9G7||No#?f0LwHqk}Xo`$m8*3$_R0&%qwoQsP6j~~a7^KCiDJ`Q~lS4|{BG6R=SyW-GA*y8*Xsm`Riz%%JDM=v>AyP)5iUhD5GLYGdVz8l1k(IMaS)$b#*xMDY6dItIrL#6EHpZ-`3N#fZwt^_6u~DrhlC2txRBelFV{J^<jYXqqDB3K@$*DFZHo_62i(=GR+Km-#niZQRt87+Mu|Y;!Xwj@=ZAoiL7Nn@E64c6>'
        b'6k}zZMx?Q#v8pi4mMYX@(NSz>&8-?uu|-sCQ!qt{v>O`6(rtpQ8&R=qVm8sXG;JEzD-{^l(P*}eYhzI+4QZxKikdW~QLs{3f`*z{Ofao62Ff)XO)+E$l(O42$+5PIg^*a1TUbcUO`~99+QC@W2G-ctnFVGUHI20vELt(75}?~*mLQ-ch{$M!gGSmYl+bOW$t7b^S}lmI6^M!g#=%HXnvE2UprqIhB$|wr8krg~Dq9t!ZAPMtFiT@mqZW%AEJ<ojqhn$<M#P##EQK<}49JT^C13+0WZ4X3CX%B`XpNdpnWZ9<k+!fVwWCx@Y-&xhv_wIK%?!-hS~O&%Nn|xCMM0#|vcyR-r860W7Fr~x(J4)&WGK@b%_NmZtx1U6AW>Q^XtI{sibX_}0T7Z=sKN|UY-rPJERrzD*{out5K~6VEl6og0u<7cY}P9qNuyX+NisDHDOlNM4FMTSTSX;In`xRbnKhXv6KN>0q+r`BVP%aNw9Q5!jTFO0q()kZO+^%1jFybbku*_YW-((lB(al5YKj=zG+3afMheEMNP`%N$w9GXib`cBBG_h|D-z1YhN+0sQj()$%-JCdF_5U($yzdjAY>q-MA|lpgG$mOhR~qc&6Fsl2{S1|Vu~v!NHvi_VwBL-Qc6}NjizfM7|f*DGf9=2Nn{ezY{L{}V$qC-q_KsQLSqq>H8QD@YZYXXiY-dk4Oy(p6EbZS5oM!ODAu!SY{^SmD%nY6Ss2RGG|be~N=8kTmYT_Bwl#<flBg<@gKHY9W`ik;!nVn#wVIlYi6x{=F|#I9DW;_)u~2ETOHeY}WhT;EODx5)V9b=siiT*krrLzbwT-qdtk|tGV-qmOZ7rrzsx3x^l5EzZ+BVX$MABrLMlm*}Mk3k@n-swaYevboH8Rp@uxMgZ7{p2;V$m}eHq6vfwv?k0Q!SKHC}hndM9nr@R?srrC9GCiNn+N;lqjezpt3AmQAJ6nz@(OtjWM>QOIVv(5lIvXrK-)d22EpTG*UquGE9(?lT$2PM#@D@#iLY7NR(_vQEE2HA(1T1N@~euN?S1^rpBn+rDkZfD5epV(L|PsCP<`-QBa#IXxkLTLm06VQ#2_XB&s$BV@(B-l8{C+6-AaCB0)i-R1q^I)>0!QDPd|&MxxtgkOhpBS!S4|ipnu6nr3YTwTg<-fh~<{G+4&X3rULvjDs^MrjklDO(A3nptLlTA(WJjG=!#1'
        b'h*DWBY6_Dkq*N#yL>RUx*`_pVj5ApZF-1W!BT=MKr65T{(?CoM8fJ@N(u8T4(X~afX_QdN$*eMsu_RhSnh=yEHZ&TL(_?JfQ(-oWjY?6mq+vvcG*ucDSX2@QN|7cd7Kk${A(<k^j9N^ZiY*luHkeimW<?Z*NuWs5Sdf_}(J53!n;TfMNvbHB7K&{$+ZHJrBWR6ewMkf+q?E0+l|^D$tY%isD*>&nTB<g+21?sT$t7kovoljMN;NYXs8zKkR>?-wV%uWa*sYaqRT~wwOJQu5#8rYy%^=%W3{w<UR*YIL8ls5SqiY*!qAixxY(~b*Xl&Nn8k)A)tj&}uu~~{!R>ZK?u^_EjOH~@OEu&OzuvKE(Em20;)(vXKsI^$ERf|~LLTyE;t)p#?Nl~^fwnc?)vZTVcqf=v6TNc7=QLt@IqiwbZ%`y!eMu^cHZ3(n(LsVweTWH&8+7e9$lSN|HjiU*RC1YblYelmV+9Pe4+ZxmxSlYzOqb#HYYP6#i#??)lf{j~hY^=t%HIr>Aq}rHTD#c>4gKH%cNtmJ(X)I{lV`EVf7BLc-QE0}XqZVUSYe}S7R>`#{lVYP<EJilTGzM4`7GpGR112_<Q7NW0%LyXHwUCx7%EgNo6xyR=$*XAAqiv&FDmG2EW}>q-V4|3zMJTAE3L^z-GFYZ;reSRqn^@MPV_Rx7HEhbkSk;W7OsvUJM20piCW;Ki6+)R!R+(v*%$5qxlxD0e8L6{S%}gjP)XgTvqgsnbsL>`%8jWUaMWbpqjZzXDX*HrSnl&L-ENYlqEk-p^Q5C5R8X_^I(U~Q-jae;=6|oqsYep+2wl*qDY=u%tRuU{!V{BE8jTI%Rl+;whv7sW&)-4t*XbpncEf8#EVoW9?gA_%Q2q`SnC@fhsMK!3^MPw}{2^lg*+G8<MjTIJz)LN1xqLPHR5j7f=trdukv=)<5qQ;^U(h?=IY?#!VQp5{1L@80U5s5KuT8XkMl4YYoi%^UvXp)eoO))8?O(~I)MG{&xR3@=ekuu7oR2Cx98zeI<X4Y9{O3}57Vwz~n8pe>4qSZ)}VU%oTreR`DSlF^HjkIXU+DxTnX$mCGYNn`*EQDGpSuAZb#fn7}D4CR4BLXbOgo|jRnJCdFrUuDM8da8Pv9VY-HIXJVNdpF&EX_7qwnWhysads)RBKr_q8W{g8JQ@IYbK#8u&l9-8p({B#?+D#N@)p+1}P+}'
        b'i&`vg8Y0@ou>@^nZ9!4AgqsvL6|7Tfu(p+LD70H@DAi)J6hh6E$yzEc8!<JiBNmfvS}hT%*3@ibjT*#iCTb>YCbXEQYeHx&n9w9^GStGfY67+~lnk0RL|`PMF-fYEWKsiSq%j&z6l`pfY9cYAq?oZJn-Xn|(v34V6((3Mq?9F+O*SDWnP#Sn6KYcyhE)lpQIs&GYBdC#8&qo%sExBKqhz*&MWEY3uxy(JQL2q&MOe|aXxP~zv9eYZYet}hXswNGnJCz;1X37{rejH3k{M7%QKHdcj2I%tlVGum%+WN8jL_LbYcmGYX{BZqnWIUhnAs8(Lt7GQWfWqvSwcdJOwElcLJ_b@gk%<Jrl~Tc8cdc7(+VP~4OCH$jTX>aLfR{0j9XExQ4wrd!9bZYsH{>_YK&<nMu`hD(qkq|C8HZm*v2%ZS)`G%q|#O_R8dh$stZPBB@-rXpo<V>M3mMIC8&V0v_-U5jZv``2Eq}vSu`dkvsf)jL4#t(O4!7jGihrARy0_$Z9)drY?>mY8zfc@h{Y6EZ6j$YwkkA<MiMqGNsY2mjiD+HqD^K|qf98u1!T1vjT%f$ieg5In9#ta)@aKbqQR1~St>SZTVb*-rpas;$!u+qt(rigC1FO?tXi!^R;baoDl}+}n_4Q3QC7yu5KtjYV#d<aTNGF<My#@`D`FCjl-ZU{!pVv&8n#ij8L5J>YE5iv(Xef$nl-B>h^ZSWR%DqLrWKf@V^-F(Ybt2l0$QxHh9b;mH8#|iHLSwcNXpx0iyB5*WTlv@ZCWjavQ*5YHc+8jR?}u|TQxP2TS1I#ZKBMzn37h?Dv1d)iAiOsrkQ01RyJ*hOA2I?HbspYDKlnGF=)ymNs^f%l+s3uSxp#9jcf$cNYok#M3Sp)X_ZW=8M8LUsY6y}NNX0g6qYuNY-B1+VyTfD*tRrOjLDG{%xI|6RsvSqHmKUGCe1d+O`(+0O^j%bg0Zwwu~D*_mXNWqYSf!*Hpb01Dm94<MzS+hTVrC2MWbk}ZIa2fnWku3lR;5YtP*V`YB5BWYRRo^QfnH<#j!A~rlV+>rfF7UlG$06gC&_Q5@;$ag4$|DQCVm#mIkQ88qg_LV=0xC(M)AFqf=##Ng+*>S}-9+k~K2S85>5yEH<_xDK$!3Dj_TsY{ZJF)XHShW{R1#)TJzl#MBfaY-H5flW3BgQjAtLmP;nd84yxZY_y=JWlJG6u_DAv'
        b'G;C<K6&l&)+L=|cu$yh8B1}n3SlYsDYY~!VsH`QZwM7-SqRB>+EM<#EwT-q`C9^FvODVQ&tQtzj+eWn;8x$7NLWb1Uii+B{hRP<$wnEl36cw>sX>6f|H8T~M($uPBP*V~cF(v}51~#U~X{9z4&9vECX0mBkV@n04ppB_g*pXWZ+SzR^Q&!4lF)Sq6S%o&htW985SpiHdWm>WsiL3=|GA*{OMX+kyP|Zz7R#Q_jt!pKTVW^WR+P0GmSSZ4?R${X%TUIKHwkd2%)<v?Y%u?9U)u?KVBpF$ywj|1Iwyg{(rJHRUtXmdsL1~KBg4WHb%T0-?W+PzM2GXsit+O^HnyM|BtkE_tt+bd{S*<3*rqs5JFxgZ_)Rh&D31GBqBR1M5R>+2|Wnrr;GPPwk6A_DRSv6}$HB~mzVJwzyl47>SZHi)<t8Im?n20FNTLoJ(O>K&()(slM8(^)YSuJ9=s@bhYup45fk!Dn4P*`kgHf3yBqR~d#Dnd&eQdNy(ZAqxsENLXD)fTM~2HO^j*wlq%OKm1gZIz@c5mB<(*jBLFYZhoW8#YrZflY}Pn-awhWs2D*6vm-U*0GhgX4N6Akegd5ZCKl4hSatOv`uR4itSCcYO_qs8*3Gfg(Yhn7RK8Ujjc&qirW>9QjM&|vuP$;gryT!Hl>z#J63C2hTS&kk&M=&Y)zC_#Mm~5(6TIB8rlnNTSm61#?c#Eiexa@wG~mUMirY=8nLSiQHsr)%P}n4jI5zqmA2ZH7~2}y*1}lYHI&-2Rc$84O@(U_wKk=&))lr>8j@j6l)}?iWg1&*Y|w_u5v{h$s@1HTwE<>UnkicvYi%t?qh>-B+F7$zkg}1nXkxaIR@tetg0QA3u_HBRWf@k6QIrZAlGr6pnxfQgTVh2vr3{wEtZHng6|!3;nHC9QO0kSqlSZ_r#k6A5qZX;CsuUz@#ITmOG@EQ%jb>3sqAIbi0J7GNNlB?AC9z7AG!-Uh#=&HnsWDo%S*>VD+KiE;tQN4Kv}I#cYSptUlF*w$Y$d5EWR_5wij88RWiuG0vuUd>n`FssXsbo7k_g#K(<>oVYQ$NsNwFfWirXkjn4*+I8e42@S}hf##x~Km(P}o+DlAeJMMlGENwB51Wk#%RZ5W}Ap_Zv-wAh-mnXQzTuxd4^*3veyn`YV?ro?S#)QeKYg*CR(l?0a4HDhfiwvD9KOtfN+s>a(IDlBaoGHAtE'
        b'tZPN1MKJ{1OJdfti5n79sf4WA7S>XlvbN1EC>lm0Y?QQ>Nw&~h%-W5p#jTMwSlTT`v}|i)lUj|nMUAO6Yf^1!*ff?aNn={kteas*Y^|GRBm$catSxAxG&Z4ZHY-|I)j_D()-Y<5YZ^3LM$xqulUi7ss0&oqWSF6qwyd?bDuo*pV%jmWv9^+w*h!LAtXQ=gEk@HcOl&QppwiPC*x1@FY->rgQz*q_D=|#jO{&CMWQ`j(klCcP(gdunq-ktXl-Q=!Vz#kGm70p%XhoLTSq)i&+Qw*`HD(s6sZ1kHRH(Kfr6wwx(XnN-CWAqlS~Oa*sVyehlUkJ6w$Zl6t*mLbCXI@*K@x3aWUCTe5k;eI8%3;DGO=y3P;IeBgxh0S*4WlG2vM1_v{5aEtX45BYHV6sOErkwVwZNVC8a5Z6^&?_8)HzRMXg0x)JEGHjbm+%TP9&z#gN+;nrW(QWtB;6S+unhYh=vYEgG?DGz!^9tj$I!f?8ux3oAoH%VJp8Wok^OizP!XnheolD49l?YekJ&n6aX(3KL|i8&v`^7-f|x%tfg*S(X-4MP#h7P?SQFWj3Oy)j$!lkVes9qAjdjXt74NjYc*$v>RHY(raST8$qmMh}sG@MYhGFv}$INpqfP{m7y)MX-O<5Hltf4S(er|(i<AZEwyD~EE38#YQ-5%XxnU9HKH{sNl9Z_n$3$$8x?G0Z5GXmTNWy|3N1#oV^%C}MyRZ663~^6ilWhtZH+`)(jlm-qgxs^LAGY3wwPN)YfYe5rpgNwWg950SvHW9NC{?E8&hf$X^Syhvn^w4HpNyeRTOH1vMI5vMok&E$ZbnuTME`j%4|VxV2fFaqisz!MvzddVv1RswkX+5)FRp?wN})&No^vw0YhfhwGB+v#@i^vQq^N@Sgov9+M>i|Gb0m25{XF)QDY-E6loI3qGnRS%ow80hSM`hL>S76iVU%|QLVL$V_HpO))tD|(;BfLmf5W~4XCSPsHK)87O|=_ZH=PAwI;=rMktJ$sx`5-HpY!fV#a37nUh8;HH`+;V$x)jW|2^Bh{R~Ijj>6MV#I12DNAa}8!!tJq}3xDq=?i;#b~K55@Q<%Wu%d8mP*93u_BscqHU~d#;KDsnGCkGY-uWN7Qn5jt!ro$pw+g@8k9)QsjyK-*;{O-kjZ4RTTP2gTN`SzQMQUk#WrlUMHpg~4Aiuc(<HHqw3gJ=$}<?$)})rC'
        b'YXvhX*{IUZHCdEQOBN{1i)@zGl*XA!87NVN7O5)|*_0WpD;Se%%G(vPhT0)nvRf+(G`1^dkws?GY70$RlM_a*vY2HWTWxCu$Yn&0vr$?r8)`}=HAN`arm-c4CdF)4jMTQ$rrC-kG|CNZnM+2+wFas!n3asBsM|@Rw#B5@5jCl1lEtiTBv^$>Y^^qm#kI0QEL7C6(HL4NqEa%pDYFtZCTV6RvTHQ7w6j(USd3VcQMO7m6q{NZXsa7WV<M=^8w$%2Eke^IH4#;^3MFA_H5rpeW@bz)G^~}ADorvhlu<0JF-&VfOw%Ayh*E8)X-Z|YF+gFa(o<ytTUe_m!LWv`RkgDt7;M^&YZaxLl+dzSr7SgKX|}~R4V8vbwKg>vHEoGY3KH1bvlQDaX4GM2MKP9{X_~ODEwyc^%S^4C31($lixS#_S*C@i#RUeFY>R6e4XBADX@V&>6HRFgYMUWw(lcz$s5GW#GDT4~u%@YGiyBpps<cxT7?`!PDQzUh1v0Z5flZmEl-VO%+FLe|mTESj+hWU6t1UEaHZ?4^t*v6VP$<hvU^SA_t+P{YCS{XNK(>=)l!dfGZL3Q(s|i%t(M=Og5viKc)M~|zWwNtujJBanXht=&EtXWuX;B&~sR%_OSW%%ZC8<hjvqLhN$`EZJvel`R7Fjh*X=6g$WXWblGHi`yHnEFJB$`c9YEx<^6h>=OELfWo*tJGh#cEYCOrpwSlV+M&WXVvAW@wVeky5dmfh?OU7M8|IWLi?8MAK4c#S=)WGd4p-Q5vM!jZB(tO_gTZv{p$h(`KQnX4=NqkTt9ow3|t)YEc%V(wairq}FYajW)zBD<(=cR$;b{X|gK;wvj^$X%<@At%X}8ZEC`r$cM3E$y%kDJu4e_nu^A=S`x&eF(VZTY=X91HWpcnO`686Hc5)cvrN-%lA@^8D>b1NRchK3M9~mdWuYv#kt)=f6a_Y{v1GQu6DcItWQhwlS|pU3qBPk_HM3%7+R>6}5EQ72CTUX|OfnQ~q=qR%w6UrssiQ#AM%b2;8jXn7iZzTNjilQxWVYKuYRr`_m7)nyrdDc}3NtArvMr$4k}Z-%Wuk1d#j@F2w%S-oh-yq4nWoz`wux+swu~jFDX|u0jH0!Ytfs|ni)Ly_*-erJgtHRFvL>yyWRyWoCRuDsV<CuTCWr_v8Ipn)#FS|e)Xhz5l1(u*(MDB9vlCiLC@n^;O`%e@'
        b'2F$cn*+SZtqS`4eZEdD)V%D@^tg@;#iEL~YYeK7Hwnc0qEu&?u5v-!IEs;Xng(TUF60(&GYAGXZZL4cFifNk2B#nzK*w%ukY_zp0V4{s%GgB#)HdQdDrXp&r1vbSSY6Wc57M9yhnktB_mb7hSL~CPHQ8o){n#R;y8lc$LqZ?}?X<?GV8ktd)OldYkNs7s`OKDb?X|f77ji%9RHkw4Gn;MO@nHw!7V$mtI&1_2;*2z&@C8|v{NlPuY8K#1bsI&`3qL9|w#<OCIK#5k0n<zHg(N-%)w!uucX4)zWD8;mG7S>_5A)2<vt85}xjTS~qENY64lWba&v9?G=5M&}*m1aiUMubMD$`-VR3TjhIlT5)Hi)on|L8wzxX30%78%DEjt0io0lqpjsLZeMGR56mQ7PdCn*u(^BV{9>$WsOLwiy+98L`EWnsKQycEWoDL5J=i6#bio0lGJUQF(k~Gk~GUSU}h53*qLP$87V}QN?6R;w!=!W(l&--G@)uMDH3Sd(=?4HZ5w7oMw1qcC|L=ljWh!Zp{NrZArhseh_(pXQe+7bvtW}Mvt-RFDh-QdO(dc;$)gN3#A!1!HJbzxY*v$Orm3{d){?<3g=RG}vsi}I*b8bkh}y|*vS_Ml7K{lRFqKL{Nt$F9Y*s}!#@3Bu(Q1^bmfIRAsIbh^$t|iHTPd?sG%VDnOA#7oYAa}qQq8tCWU+0uT3Mu(iqje_6`KrdCd{Qk%B)sPMzm{b6iUQpFhZ>vEE{C47Vhp>QrVhHlU8j~ZL46QR@p3}O<QJZG=W)^D-y<vjk8Tl4O3-ln^Y!CCYvd!%ULGbSTb0vVzy0?%q@{@+LGFhtXT+2m;@tPmKzIOYA}!$v01XQsJ2Z)HKdbiP|Hn{!6_QDD%hb-ky4qPQnpr<iV7%*Q#CT%EHxI{HAqE9EhgF&)kzy9Xsp7;LKdSHv~30~Xts-KGHXzwqH9^T62)f2R>0W{X)9u;)HbBmB2Y-lvr^F&2AfqYG$z4qM$tB+!)r#h1&lKos}`u!Wo?>NZ7qdt6_}>9lWHp23fiG<6)mVn#cB*~X{D1XEY%jpttlGRqe8(n&{$2QMyWK6Gcpkx*dVDRRy2vDZ79;jn+1~FA%hhZR-<CT6eU#@MXOP*Ce<m5GcqzZHZ2+{W~`>#B^7~18x+{gq$@}=sT)Zv04ZRYkwnmoXtpVv7%N3dXxn2XrZ&cwYZk&=MI}MB'
        b'QH^Q|i)NXVTNF)HrBIq?*=aSCCe+!K*^>eqVPeLZ+Z$R6%2+ZR0kMl|HLPu_Z3x<JDY0!^6tf0uO3bFp*{EwwR>G8OHjPnL7}8qBir6u=i$<s_ENf!1v}lNxS%qc_*i$PpsjO{{Q$b+D*_tsM5kZosTTxYsH4tkmlG6;*SkP)VBW9&YOJxOYlU53CsL@5NR>W<pEwojQv9%`KHH9q2rob9)QD_ZS8#8Lu0kwl*(?*u2QfnYmnz2}#Mry`2Y+$CvR#weeH5jdhGbxJAO_j1Xv8_R^tZ6YujcB7AQCQUiCAN)hTN_eswl=Y~7RHN3P*JwAYK@A?Y#UZIfl-ZHMkv)9+eX?b)NHJwTM86nvufB@YcXPtv9y}T*rL|STLfuLMXXh*#3hZjMoVI-*-Ff<jjR=oqhn~aZH-u<t+G`H$`u;LXtkiNjcD0InTksa1r>@bQz#W!mMaQuk*TX`A_|R(HCi^Pii28KHDxlG#W78VZJ~(-v8b%fiq>kwR@)}1*tA4gHfFZQ(=Dw5TQ;;5VzH@`*cGu_jGI}7h}&#yMWQ0fXfd`-W?3Q;BEvCM7D(ANRBdK!8fa`)8*FOE(G{awDAZV@sMywtB-S$|#Y~N{Z8H_1+KiTnsW!<*qAHnU#k5JZn@NphSjDK>4N<9<jA(?$#>I`Xu~DKZ+hbV9sy4|mt(K;u(IQc6BG9zSQ6+}eV2ahTtgW`zg=SHd4XK!+iqvf;jEyv6X|gf4Hj*+1Ych!}YZ^mSWulRhgg{d!l-gL6G9ihRLS>eU+D67U!&u6!ZM3DTD{Q42WwtF0wuq3T8wS+~ZMH1|qD^9=#9GCwq>_sk3l@uOV{KL~vTc&hL4sOoXtZgP7G<R-r7B3K6vGfn1g6ZzG^sHlnADntqY<FBjabzhvTbOpST@^etZHVXR<UW8kZDC_wu!4XGMH9s%&lmpHic}a!6~&GO|>zUV@NWn&1*E0GfQd;*({>731(`hQ)WonMpiW%wood8s~V|F!IWZ~V^w2XEsJ8tklHFWqRB?ZvPn^_6-1eu6ri;-v21GvL{w=hBCu&Ti&2d;CbU(9V{Dqm2GSOzV^*Tu7B;eCOGb>E+a{A@)}l7lC5;tE(X%!LqJ*~5QL7-3wA9qKwkrx7R@H*DC{|?+Sk|^RZHj6(G(~1rgBmrlQf(2TDmA3rSleW_*wJjwSk!3P+O(Ce1!#?^)L7NBYSAQEwu=Rg'
        b'v_+z}(G+UQskUhr)Ydj8)l*tgu|=7hg0h=YidJJH$(58VWn$4xwYF@S29S-C4YeCswM}g@))7T)R+}hRY?f_GHD=PJ)MaQ>GDM0&swBlg(^6WoOC?A$&4LuAF-FvpO+-vWnVF`FA+i)kl@*I(wH7vwsWee!sf?7R6exunSsAu0GL$K$OsTaSBVyQ<Yb0hPSy81Z3Sp@!6_ZO_WVS6<7S>ZWV@oy?GDQud#ZoOTwo52zmYJliY@xMf8#1-B)~HG~L|P5AAgs+M**2n+ZHrqaYD*Z^n_(@mEiqW3TQae-wke7*B_?e~HX>}wHZp~#+bo+^46UHHq*~QguxyKB6=A4sqa@pEF<WhG2CUdovW%?6wv`R5G}Waxkl8h<Y>L>MY_<)HSlXgejcppMV>E`z38uD18*1AM&6X{;DVU~YwxBg^v?A0{*;%BlNW!yWVzm~l0h>_KZCNU1HqAybP%5@06<cblYZEO^gBA_8M%HX>Vk1*3$!#*xS**lZu&AQ8mXeXRmepX^CA5ar)<v{yOJ*|JHWo3p8(P&7v=+5ZqP8q(vkb=CTGnkLshcR-AtPmJVWlZ)X3`oEC2chmR8(3_8)(EPteB8WTUI1&mc&hzt3hn4*;>ZKVpi1Hqgp1_RcvZnsLU;6S+NuvQnia(sST!WU}DOqtdPZ;TSnSVwvD3L4Aq-fv`SemL{wU&vQje<MXXf90;(p>ShlK@6}HBhR?IbQD>6naHkMlo*(nBDq^lcBETYXM8&Q*O8yiJdC8JS`QH+%vS*5gDYy^a=(1^;d1(|DYB9M)uD79v0YC{;27TaZQO@&hxturju1v1-Vn_|k*wry<_S)|1yU@J1lH8hJBTVgDUGA*PFCbAi<Wu*|ZG#O)3Xj*8@l+>-8Z5lS#R@kg*nh{8)8zi<fO%W+(#M)3&(Nt{NX-XwD!jei+Vl8Y1wXiDMt7NNWYMCJ0G+~irXxd9rqimZRjkb!(6=PLcwKmdf4W+S6DM~VhYX-%vT4h^ULupN*)_`SM8)cTOOC_e;7T74ZXw0(Bv>7P^jj^`0$W28OMUuwFv1qYv2H2w5vnV4apsi6Q7_CLMGK$(vYQ<t}7^PydrfsxE7NXS{t&43K%G+X)w$-q#8iHF!3br<kq}i=)88MBd)Xfo~qg!KCw9;9%YRye1rWDwqHJKKJSus*&wA7_SN<u~xRGUbfQKK_JR?5~yYTCA@DTyN6'
        b'NhubaEhMueQiO`lV!;Zu6tvV>YAiKvrM9C<5hl@Ej9W^PCK9%_A#AKI6qMOO(G-;pw3)P7rjt_*LX9>?v{;!*wh~R5SdzwBWQ!DLDN$_5u|<kvEVkJzY->fWCe<OJsGDK7##AY#qeiht(PgQkHIUG<v}+heTPC6wErqh%7Pb~m6xB&nN*WVnm{GQAq_MRX8j?0KwvAZUshb9@MWVDxteaTWM3$2U7^21`#@huLqKj-<Esbc@ZDOe^#kB^&!pR!Y6c*HKB(WONS}Rn|irN`SXo#sLk~2|jX4ctiP*9bUjHMNp(kz<EFe-?{ASsyHDXDBBB$O?ZuvTTJ*;-bXrIOKvjbm+%S`5QeRMcxGXcTNo8wRRn1*o9gP;8c&iD_(XEsc?xZB40`wHnY(LqN?+P#P_Qvq>yWVpB4iG*Be87@9)Nz*b3yw5hR1G|bkUW)`uus~M{W8cHQ5ZDUrp(?ZmX6&R@55Zf81(SWgrXxa*5V@k#wFx4tVfRPBY*+yE{*($<WAsJgOWT8t5rpntC$qHh#6^ONFD6HC&+Zrv4Mv5)4lxtKQ8pCR0*%n%9QYsXSB1W+zDKipDvdpS#Y9doXW*JOYR@-J`qMFPrSh6Z5VkJtZl(vkPZG>%_qftiDscJ@yvc_pmwu>@KF{Bl;jYd^c)|o{mV@B3M+i4?Ivqsw#ip{mLSdiLgsf<%>rjr=9Dwe2}wIfKR+DyiwU{tcu+L5%IV?ff$O_h^cGb$=5&6Ws~OBEQgw3J}hv9(6V#BCN*)SFDS6_aZw(KMxsW|YkqvTTZ*LMl>XW=Rubpo+>^kqR_eO@_&t3T9E5XsHVuSTk7C%^N19#%-D@rr2uHY9lrlRLC@<iz%c{qGnrCS#1_rS)~@D(AqUgVWq8<Y{tgOO2&$4Hchc+&84#qNYqA{N{bs(V_J&T7RI#_LIGgaGX*BB%`(}V#2Y~x*wrl=lm<1LsTG?`CdD+cD+JnuT480SV$zt}vn^!SEm5@75Sgqk8%C*;REZmAqNWyQESN%DX$4_S)wWd2EhSrN3JPl#nJ`ebMx$hj4A8A9G6}M?SfWPCG=hz_6ta{^6C-Na+a{vSQ*135)fUB87E&T?Nux%nF{Dgb)-__KER<4g7LqMkwP2Y<l2*yENm?l^Z4)BEV6Bm<nS>^6Rx4tvHmKB5R7MJl#T1BZ5wVjLT9l$R$&pcGV{EOIVw$l=B-W83YFVi^'
        b'G?8SnMT-%ru_#R00x?O7HAdLfXw^oH(@Ch&MJb^g$|a=RVlgCBLXb(Y*$u2!2v(TDshepnlWP=hR9aS1tXfSinwFT+VVH{4(_xfY(qu|z#7Nm`8jDRfjgu=CTPd>!#Im(pGRDZ&Hm!*Y6j?JUG}Recpw%E+Y)frhR?^K9W|U0XG)Yk=Vpwd+nm}ck29so=W?Exrvk@_hn@ZHim~A#qQl+dS3X?>#ieoLIvc`srLP%ypNhM<zHZ_up(uF2lDrS<=V;dPT5K}T56DCB6n#oE`MPpHlEfh%#Hj<198d)hCBC|~d(t}2-Se8|S5T;s8nG}WzNvNYphSjXGZ1*}^+QGFNQ4*-psk2zNZDLl^+DdH_Y)NdPZIz{(*_c`|%G+$F1ti){plni2YD8@+va=YiwwWcdl3K$RrL$(ht&3<`m2DL^TV_zjEf$%xR;VS5FtxKaX|!1z6_trqtr*FuizO;Hg4o*0wMN@fYBjb@lvYd|WW^0+tsyC9QkqSK3T7Ei8EGV~jcjcgtZZvi8ZE3~8C9}2DY9z~WNaHYt3|O!s~FT)sM}V>jhh=*%xbNv7SbCMtbuHnv~8_Y+OuV4EQD<_w5n@c8y1m;jHRPiqS^$dvkNRD*eRJoLW0uOwA$Nklv==6*`(QprqQ$$Xlh`rWfiG{ve6Bd5UDb=GR&=Jn5?v;49T%(CbG*_vTH3{L_*UOYKE*4nq<=>X3c1=Ov)`R(<356(rj#7XscqB(^*OsXjY(QvnbnYv5Kt0Qd3)FSs_}ofm9Z>%_RhtsWrBfA`z$}+NP$fBF(6oh@_1%Q)RV{Z55eYVO4`#p^7D%L9C-SHqy4VnQW$@DYX=k6-{7PT9pdhRalHsGGz^6Hlr;@*0E|UV%E_X0-~!HTUf|eEs|oi)wLQZv8`G*#cMEH(8_C5Vy#SNHEfL3X_jQIiegz(AtFYp4V0~x)Rxh$5?e|nwp!a7g4qU>OiZzjDPowilPRKUNl6y6#FVzS6wH#_D<!QaWkOobM#xKTXtJ4RQd1KxFs-#ROlcaD5JXCdRNHFXQLTY0ih!lFR*j8{3slI|*(TZ=nQa<b8JVKnCbqO%D`?V&ip{36Oxn{VETEXI!)0u3TVrH{P-3%ekx31z&@4e!O`B9vZG<fvpxD(#lGLS&lWSvbWY#vqZLEnBG^UkpCe&@UTPoG7Eel{;+XR)d6Ezi#q-|0yl2X`;nJt-HEVjY1'
        b'Es1R@nv&Tv%C-$+*(}YCMrz7}r3jTq*wteq%S@sh4BBO_GFd}yNdqd|63EKUsFkv-O;(z%h%s4Bfmqs_nM*dT7Q)sjNhY;Mf~c05)TYqTu)^5dNNZuWtj5~5!D_*3)Dlv*WR;CUs~Uz$O-d5li7aicvr#p)%0kMd(kX2zs3lFT&8>|#N>FT@3@I#F(x}@NjFD`~sZx<in^78zOH7HTv9%=IV^Omivcxo&#iGh>5o<=0rdF|0n`Wy;ix}DsiYOMM!x~b{DB81VQHxNNLe|F3EM-lUq}wcsh|0yb(vuBIn=)App<;<CN=Y&>lxt>Lv_Ok&R>?CqR5G-sM#XH!1ZvrAhM{a(QJXcE%#ErmM%FD@v8a^`Xv|8atdk9~Z4*|?lC~n*EDC8tXjqn}3T>-uSe8hZD^(`jQ)>_{X^mrPZHO^yG;NB>Yi)}aMM_w<*s+;nF<P;U8a4#j#TynXp)gWNn3P3pDlIED1*U6CnyhSX6*f~_XxfsSS+Pvi!&yUEAuWkEtwPlrO;k*wV6s?}6BrY0HVkI0WihbIvX<ItlBt?z$zvs?jkHo!&`nfGBC-NyCd|yV*=rLmOr)uj%~mp0*=U(bm>Mxbl`At+RwHUQM%hKSTP$S6+ZKhbwPHb9vVxl^rn4raY?f*w+eFNvMJp_s2$86mSxZz&XcY!(u$E;e#U@i(p%iL_(L@s3nVN!|P_q<k5?MAX!CNV`&1`5klVe=A;%b!DOEPU@0x1?+wW(z-w#_Cp0b53<rD-ZklS(YJWd*X9$keeS87-KtrlCz`wuYuzY+A*wVOUcZ%?Yas0c&P!7HG1YS*;P1Hny>B(KJmekfvp=lUb&=*%nq7Su{&j#I{Q&lPxxr5F)0M8mx_qNQr9NHfBp~Yb0e+nPs&ym9-mbSlSs=M#~XnR+X}>tud7?v5O#TZDVTIA(qN%EX@`g&8%xi#cF1;Y}sO?Dptv2#)_kB5hjh2%*AZfO-pJ`nvJcCMO!AVf})ACHZ_w*M5Uy*Y%JRqNi$Y0jiQo`jY?Z&rlP{pRHDrqN|I|ZEXy{^YOq996lFDR#@bOZu~yYk(^j<2p*65;8!WR}jiohhgsn17nww=~Y*AY=DJiuLX+>rwnU$Do*|M8cD8z$NrJ1W4TWyVvMQGLv+A*muSp_!9X3a%ywpDG46hl@uMl~C3R*h6`YBdxq6xg8DZHfk?1vVv{YAYmcp<8O%l5MG}'
        b'g<}b3B~7&k(pwd5shT#bTOhWC+KFo`WVVHDrpgT)YQ|P&4T>?EjM}iQ7*iB%RvQ(wDYnIC$}4Oswo?k*H5A6lG_@HfluC^xw#0_Tf+9kZr8Z~<vTYWNVoeh?mWnE5X-$hp*(6ych>bNRAyUj##7#^x#)!=lkStP?np+XHZ4ne&D*>r7tZhk+l8kF;(j_n>GBj*h)fJM(Y->`+%FI!*Mrznmu#-_qMkI-$wMGq9jB2r}A*Prn)njDaQ)#fZV`>{Ml^apB0VNd46qSmQnu=>?5-AxrjA)XWMoJ_qO^X^R!bXxR1dXF<rj2N*0%VYbVMPQ6#*vJoLXe>b#)fGlWC1azh!RFgNXB58qZx%pVq}q`B1tJGDpFfT23Q3(B@~2UEXawHr2<WvnImmQqQWcy6ox3nGZr<4g_58XN-Y|+Ye?2?lQfJ<ifyRPq|DlzGPcwylG(KlsKquYY88!^hOAa>t*aSK%G7O4YSe1MTM4aES}Pk^+DueMtdx{QM3ozD8l!DRkx5|{qKR!trI4D|D;TRx)`FDLqNJ>aQ7NjCpioIf*^_Lxqa>;on^OdZQM6G~GSO(;Y*w+hjZJ3MjWLTO6v{JfrlFftB(gHK8B<guXqc6R($iy1t&p2R8j7^FCS@5mT1~C7X_lB)CdQ)08xb0|nX+b*Ol-E*7Fdi+BWO{KMM+x5qfscESxB*Mn3`JKLdj~gBxJH=(rn8x)-4s8Y|K(3No`fMtSF|H4{C)|uu!hjqU?g%DvgOI%1SngRBaNbkP$Ixpkq-Kzxcb7DZ+$;PzNDE'
    )
    data=bz2.decompress(base64.b85decode(encoded))
    require(len(data)==1592378 and max(data)<=1)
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
LATE = (3, 0, (0, 166, ([(10000, 52500), (5000, 2873416), (4750, 2472262), (-1775, 6735062)], [], [226258, 226258, 226788, 226258], [], [], [], []), (0, 249, (1, 108, (0, 220, ([(10000, 52500), (5250, 1360090), (5000, 4082758), (-2000, 8595493)], [], [200829, 200829, 200829, 200047], [], [], [], []), ([(10000, 52500), (5250, 3680338), (5000, 1749497), (-2250, 8044508), (1850, 385), (2300, 1540), (4750, 1155), (7100, 16320), (1750, 3695), (2200, 14780), (4500, 11085)], [], [189049, 189049, 189049, 188106], [(3, 385, ((1850, 1), (2300, -2), (4750, 3), (7100, -2))), (3, 3695, ((1750, 1), (2200, -2), (4500, 3), (7100, -2)))], [], [], [])), ([(10000, 52500), (5250, 3600239), (5000, 1826687), (-5250, 240513), (-2250, 5605080), (1875, 1897), (1750, 4100), (2000, 12300), (4250, 6150), (7100, 8200)], [(1625, 2254), (1750, 38364)], [191268, 195227, 190133, 188415], [(3, 2050, ((1750, 2), (2000, -3), (4250, 3), (7100, -2)))], [], [], [])), (1, 108, (0, 290, (1, 54, (0, 269, ([(10000, 52500), (5250, 3393462), (-2500, 4770671), (5375, 1761817), (-5625, 1458299), (2025, 206), (2050, 11617), (1200, 4615), (2000, 36920), (4000, 32305), (8150, 36920)], [], [180577, 180577, 180577, 180096], [(3, 4615, ((1200, 1), (2000, -4), (4000, 7), (8150, -4)))], [], [], []), (1, 27, ([(10000, 52500), (5500, 2439918), (-2500, 528882), (5375, 2652666), (-6075, 2089200), (-2525, 7664490)], [], [164778, 164778, 164778, 162601], [], [], [], []), (4, 190, (5, 190, ([(10000, 52500), (5750, 5711799), (1875, 147389), (-2200, 7467103)], [], [117203, 117203, 117203, 107352], [], [], [], []), ([(10000, 52500), (5500, 4442939), (-6075, 4246114), (1850, 17551), (2400, 105306), (4500, 87755), (8150, 105306)], [], [161445, 158144, 161249, 161390], [(3, 17551, ((1850, 1), (2400, -3), (4500, 5), (8150, -3)))], [], [], [])), ([(10000, 52500), (5500, 4431506), (-6075, 4285775), (1850, 17629), (2400, 105774), (4500, 88145), (8150, 105774)], [(750, 1469)], [161534, 161593, 158247, 161775], [(3, 17629, ((1850, 1), (2400, -3), (4500, 5), (8150, -3)))], [], [], [])))), (2, 54, (0, 269, (1, 81, ([(10000, 52500), (5250, 1068693), (5375, 3751522), (-5625, 2579658), (1450, 7327), (2100, 43962), (4250, 86745), (8150, 114298), (1950, 132), (2300, 528), (4500, 330), (2150, 10022), (2400, 60132), (1200, 1226), (2000, 9808), (4000, 8582)], [(1000, 25289)], [178407, 179834, 178370, 176821], [(3, 7327, ((1450, 1), (2100, -3), (4250, 5), (8150, -3))), (3, 66, ((1950, 2), (2300, -4), (4500, 5), (8150, -3))), (3, 10022, ((2150, 1), (2400, -3), (4250, 5), (8150, -3))), (3, 1226, ((1200, 1), (2000, -4), (4000, 7), (8150, -4)))], [], [], []), (4, 190, ([(10000, 52500), (5250, 2507733), (5375, 2464808), (-5625, 2095940), (1450, 6516), (2100, 39096), (4250, 32580), (8150, 80640), (1850, 13848), (2300, 55392), (4500, 34620)], [(1125, 40393), (1250, 8531)], [181181, 184348, 180326, 178950], [(3, 6516, ((1450, 1), (2100, -3), (4250, 5), (8150, -3))), (3, 6924, ((1850, 2), (2300, -4), (4500, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (5250, 1800719), (5375, 3085435), (-5625, 2271243), (1600, 9733), (2400, 113944), (4250, 68131), (8150, 104924), (2050, 9020), (4500, 22550)], [(1000, 6887), (1125, 42834)], [179125, 182175, 177649, 177483], [(3, 9733, ((1600, 1), (2400, -4), (4250, 7), (8150, -4))), (3, 4510, ((2050, 2), (2400, -4), (4500, 5), (8150, -3)))], [], [], []))), (1, 81, (4, 190, (5, 190, ([(10000, 52500), (-2250, 6733739), (1875, 14174), (1900, 122894), (5650, 5664652)], [(1000, 6049)], [128572, 128910, 128681, 121361], [], [], [], []), ([(10000, 52500), (5500, 4489565), (2250, 2689), (-6075, 4112450), (1850, 16631), (2400, 99786), (4500, 83155), (8150, 99786)], [(2250, 6846)], [160864, 158353, 160552, 160226], [(3, 16631, ((1850, 1), (2400, -3), (4500, 5), (8150, -3)))], [], [], [])), (2, 27, ([(10000, 52500), (5500, 4227808), (5375, 220400), (-6050, 1357301), (-6075, 2372838), (2150, 473), (2500, 141862), (4250, 124011), (8150, 141862), (1950, 17378)], [(750, 10269)], [162074, 162479, 159627, 161714], [(3, 473, ((2150, 1), (2500, -3), (4250, 5), (8150, -3))), (3, 17378, ((1950, 1), (2500, -4), (4250, 7), (8150, -4)))], [], [], []), (0, 279, ([(10000, 52500), (5375, 4822506), (-5850, 2944728), (1950, 23848), (2300, 95392), (4500, 59620), (8150, 71544)], [(750, 10516), (1000, 1774), (1500, 2243), (1625, 5767)], [170541, 171474, 166816, 172397], [(3, 11924, ((1950, 2), (2300, -4), (4500, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (5500, 4597895), (-6075, 3367632), (1950, 11762), (2300, 47048), (4500, 99170), (8150, 119004), (2150, 13953), (2500, 83718)], [(750, 3733), (1125, 9402), (1250, 1716)], [157851, 158521, 155053, 157441], [(3, 5881, ((1950, 2), (2300, -4), (4500, 5), (8150, -3))), (3, 13953, ((2150, 1), (2500, -3), (4500, 5), (8150, -3)))], [], [], [])))), (4, 190, (5, 190, ([(10000, 52500), (1925, 123888), (5525, 5443141), (1450, 10496), (2100, 62976), (4000, 52480), (8150, 62976)], [(1125, 64038), (1250, 14442)], [152441, 157568, 152637, 143338], [(3, 10496, ((1450, 1), (2100, -3), (4000, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (5500, 4526620), (-6075, 4002544), (1850, 15978), (2400, 95868), (4500, 79890), (8150, 95868)], [(2000, 5270), (2250, 15700)], [161079, 160651, 160647, 159255], [(3, 15978, ((1850, 1), (2400, -3), (4500, 5), (8150, -3)))], [], [], [])), (5, 190, (2, 27, (2, 13, (0, 279, (1, 94, ([(10000, 52500), (5375, 4699781), (-5850, 2867349), (2150, 910), (2400, 3640), (4500, 105295), (8150, 126718), (1950, 20513), (2500, 123078)], [(750, 2214), (1000, 30323)], [172201, 173935, 169354, 172545], [(3, 910, ((2150, 1), (2400, -2), (4500, 3), (8150, -2))), (3, 20513, ((1950, 1), (2500, -3), (4500, 5), (8150, -3)))], [], [], []), (4, 211, ([(10000, 52500), (5250, 2764511), (5375, 2314157), (1200, 689), (2100, 1378), (5500, 689), (7100, 1378), (1450, 7199), (2300, 57592), (4000, 50393), (8150, 180156), (2050, 30641), (2400, 122564), (4750, 91923)], [(1000, 7468), (1125, 81415)], [178263, 183677, 177484, 173283], [(1, 689, ((1200, 1), (2100, -1), (5500, 1), (7100, -1))), (3, 7199, ((1450, 1), (2300, -4), (4000, 7), (8150, -4))), (3, 30641, ((2050, 1), (2400, -2), (4750, 3), (8150, -2)))], [], [], []), ([(10000, 52500), (5375, 4835208), (-5850, 2442496), (2150, 23701), (2500, 94804), (4750, 71103), (8150, 112196), (1450, 2174), (2300, 17392), (4000, 15218)], [(1000, 66526)], [170820, 174593, 167377, 169801], [(3, 23701, ((2150, 1), (2500, -2), (4750, 3), (8150, -2))), (3, 2174, ((1450, 1), (2300, -4), (4000, 7), (8150, -4)))], [], [], []))), (1, 94, ([(10000, 52500), (5500, 4517731), (-6050, 3482543), (1850, 8302), (2500, 49812), (4500, 123242), (8150, 143220), (2050, 11676), (2650, 93408)], [(750, 12214), (1000, 21252)], [159517, 161163, 157322, 158104], [(3, 8302, ((1850, 1), (2500, -3), (4500, 5), (8150, -3))), (3, 11676, ((2050, 1), (2650, -4), (4500, 7), (8150, -4)))], [], [], []), (4, 211, ([(10000, 52500), (5600, 5184727), (1950, 58078), (2400, 232312), (4500, 145195), (8150, 174234)], [(1125, 4151), (1250, 87280)], [144723, 151195, 143817, 135243], [(3, 29039, ((1950, 2), (2400, -4), (4500, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (5500, 4294832), (-6050, 3506312), (2150, 1764), (2500, 27562), (4750, 73972), (8150, 89472), (2050, 13736), (2650, 82416), (2400, 3163), (5100, 25304), (6200, 22141), (5350, 164048), (6500, 143542), (1300, 2548), (2250, 5824), (2300, 364)], [(1125, 54696)], [157818, 161032, 155874, 154511], [(3, 1764, ((2150, 1), (2500, -2), (4750, 3), (8150, -2))), (3, 13736, ((2050, 1), (2650, -3), (4750, 5), (8150, -3))), (1300, 2250, 2300, 7, 1, 364, 1)], [(2400, 5100, 6200, 1, 3, 3163), (2500, 5350, 6500, 1, 3, 20506)], [], [])))), (0, 279, (1, 94, ([(10000, 52500), (5375, 4730633), (-5850, 2757121), (2150, 1213), (2400, 4852), (4500, 103309), (8150, 124456), (1950, 19934), (2500, 119604)], [(1000, 36590)], [171851, 173910, 169017, 171644], [(3, 1213, ((2150, 1), (2400, -2), (4500, 3), (8150, -2))), (3, 19934, ((1950, 1), (2500, -3), (4500, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (5375, 4785697), (-5850, 2607267), (2150, 2712), (2500, 116094), (4500, 94485), (8150, 113382), (1950, 17541)], [(1125, 32466), (1250, 20352)], [172592, 176087, 170062, 170989], [(3, 1356, ((2150, 2), (2500, -4), (4500, 5), (8150, -3))), (3, 17541, ((1950, 1), (2500, -3), (4500, 5), (8150, -3)))], [], [], [])), (1, 94, ([(10000, 52500), (5525, 4539318), (-6075, 3720340), (1950, 14926), (2500, 89556), (4500, 74630), (8150, 120672), (2150, 5186), (2650, 31116), (4750, 25930)], [(1000, 30873)], [156241, 157978, 153892, 154435], [(3, 14926, ((1950, 1), (2500, -3), (4500, 5), (8150, -3))), (3, 5186, ((2150, 1), (2650, -3), (4750, 5), (8150, -3)))], [], [], []), (4, 211, ([(10000, 52500), (5550, 5188937), (1950, 55364), (2400, 221456), (4500, 138410), (8150, 166092)], [(1125, 56590), (1250, 36309)], [149537, 155617, 148105, 141241], [(3, 27682, ((1950, 2), (2400, -4), (4500, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (5525, 4613347), (-6075, 3425081), (2050, 5149), (2650, 121992), (4750, 76250), (8150, 91500), (2150, 17724), (5000, 22869), (7100, 30492)], [(1125, 25876), (1250, 20195)], [153901, 156924, 150222, 152025], [(3, 5149, ((2050, 1), (2650, -3), (4750, 5), (8150, -3))), (3, 10101, ((2150, 1), (2650, -3), (4750, 5), (8150, -3))), (3, 7623, ((2150, 1), (2650, -2), (5000, 3), (7100, -2)))], [], [], []))))), (0, 279, ([(10000, 52500), (5375, 4791110), (-5850, 2457727), (2150, 3512), (2500, 124892), (4750, 10536), (7100, 14048), (1950, 18474), (4500, 92370), (8150, 110844)], [(750, 5605), (1000, 7408), (1125, 36440)], [171466, 174444, 168797, 170240], [(3, 3512, ((2150, 1), (2500, -2), (4750, 3), (7100, -2))), (3, 18474, ((1950, 1), (2500, -3), (4500, 5), (8150, -3)))], [], [], []), (1, 94, ([(10000, 52500), (5550, 4432392), (5575, 114745), (-6075, 3918295), (2150, 4734), (2500, 108132), (5000, 14202), (8150, 108132), (1950, 14866), (4500, 74330)], [(750, 1840), (1125, 21276), (1250, 6986)], [153364, 155176, 151024, 151261], [(3, 4734, ((2150, 1), (2500, -2), (5000, 3), (8150, -2))), (3, 14866, ((1950, 1), (2500, -3), (4500, 5), (8150, -3)))], [], [], []), (4, 211, ([(10000, 52500), (5575, 5214054), (1950, 55628), (2400, 222512), (4750, 139070), (8150, 166884)], [(1000, 8163), (1125, 73582), (1250, 6270)], [144087, 149594, 143019, 135343], [(3, 27814, ((1950, 2), (2400, -4), (4750, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (5500, 2710942), (5525, 1885070), (-6075, 3313908), (2150, 22287), (2650, 133722), (4750, 111435), (8150, 133722)], [(750, 3554), (1125, 34295), (1250, 6657)], [155316, 158058, 151990, 153377], [(3, 22287, ((2150, 1), (2650, -3), (4750, 5), (8150, -3)))], [], [], []))))), ([(10000, 52500), (5250, 3657041), (2250, 76951), (5375, 1815625), (1875, 110502), (-6050, 55079)], [], [169712, 160347, 164267, 178890], [], [], [], []))))), (0, 269, (1, 81, ([(10000, 52500), (5250, 522979), (5375, 4227095), (-5625, 2970474), (1600, 14505), (2300, 116040), (4250, 101535), (8150, 116040)], [], [178463, 177451, 177451, 176453], [(3, 14505, ((1600, 1), (2300, -4), (4250, 7), (8150, -4)))], [], [], []), (4, 190, (5, 190, ([(10000, 52500), (5250, 3357564), (5375, 2027939), (1925, 93728), (1450, 8289), (2100, 49734), (4250, 41445), (8150, 49734)], [(2000, 34738)], [178642, 179804, 175955, 174159], [(3, 8289, ((1450, 1), (2100, -3), (4250, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (5250, 4893682), (5375, 386156), (-5625, 1301378), (1900, 55134), (2025, 34902), (2050, 9261)], [(2000, 5202)], [183084, 177113, 179335, 183256], [], [], [], [])), ([(10000, 52500), (5250, 4215855), (5375, 877633), (-5625, 1328135), (1950, 27942), (2400, 111768), (4750, 69855), (8150, 83826)], [(1750, 10163), (2000, 21272)], [179124, 180255, 174032, 179296], [(3, 13971, ((1950, 2), (2400, -4), (4750, 5), (8150, -3)))], [], [], []))), (1, 81, (4, 190, (5, 190, ([(10000, 52500), (-2250, 6029915), (1875, 90495), (1900, 54327), (5650, 5664652)], [], [129073, 128555, 128555, 121549], [], [], [], []), ([(10000, 52500), (2250, 2126), (5525, 844685), (5550, 3791842), (-6075, 3936838), (1950, 22802), (2400, 91208), (4750, 57005), (8150, 68406)], [], [152154, 147600, 150999, 151459], [(3, 11401, ((1950, 2), (2400, -4), (4750, 5), (8150, -3)))], [], [], [])), ([(10000, 52500), (2250, 1412), (5525, 872823), (5550, 3763327), (-6075, 3936558), (1950, 22854), (2400, 91416), (4750, 57135), (8150, 68562)], [(3000, 795)], [152262, 151174, 147788, 151477], [(3, 11427, ((1950, 2), (2400, -4), (4750, 5), (8150, -3)))], [], [], [])), (4, 190, (5, 190, ([(10000, 52500), (5500, 2367521), (1925, 146594), (5525, 3151672), (1450, 5881), (2100, 35286), (4250, 29405), (8150, 35286)], [(1750, 5685), (2000, 33113)], [150751, 152188, 147905, 142542], [(3, 5881, ((1450, 1), (2100, -3), (4250, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (5525, 1435943), (5550, 3243622), (-6075, 3743511), (1950, 22400), (2400, 89600), (4750, 56000), (8150, 67200)], [], [154641, 150145, 151753, 151018], [(3, 11200, ((1950, 2), (2400, -4), (4750, 5), (8150, -3)))], [], [], [])), (5, 190, (2, 81, ([(10000, 52500), (5500, 3582520), (5375, 1090571), (-6050, 2924973), (1950, 17751), (2650, 136374), (5000, 88755), (8150, 136374), (2050, 4978), (4750, 24890)], [(1375, 5231), (1500, 31162)], [157516, 159540, 154352, 155581], [(3, 17751, ((1950, 1), (2650, -3), (5000, 5), (8150, -3))), (3, 4978, ((2050, 1), (2650, -3), (4750, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (5500, 4757487), (2250, 7643), (-6075, 3371109), (1950, 20520), (2400, 82080), (4750, 51300), (8150, 61560)], [], [158818, 155082, 153102, 154739], [(3, 10260, ((1950, 2), (2400, -4), (4750, 5), (8150, -3)))], [], [], [])), ([(10000, 52500), (5500, 918301), (5375, 4628912), (2125, 195907)], [], [157209, 148962, 148962, 161108], [], [], [], []))))))), (1, 54, (0, 311, ([(10000, 52500), (5625, 248833), (-6375, 4313373), (5650, 4062989), (-2725, 1060822), (1200, 3187), (2000, 25496), (4000, 22309), (8150, 110560), (2150, 10633), (2500, 85064), (4250, 74431)], [], [147209, 147209, 147209, 143063], [(3, 3187, ((1200, 1), (2000, -4), (4000, 7), (8150, -4))), (3, 10633, ((2150, 1), (2500, -4), (4250, 7), (8150, -4)))], [], [], []), ([(10000, 52500), (-6500, 3159045), (6125, 4259015), (-2875, 3031155), (-6625, 2851646), (1875, 7614), (1900, 7393)], [], [96192, 96192, 96192, 86816], [], [], [], [])), (2, 54, (0, 311, (1, 81, (4, 190, ([(10000, 52500), (-6250, 1956251), (5625, 4280797), (-6375, 2293704), (-2725, 241262), (1750, 17172), (2500, 137376), (4500, 120204), (8150, 137376)], [(1500, 7126), (1625, 3668)], [149565, 150281, 149509, 145658], [(3, 17172, ((1750, 1), (2500, -4), (4500, 7), (8150, -4)))], [], [], []), ([(10000, 52500), (-6500, 1392431), (5625, 3477834), (-6375, 2998245), (5600, 719747), (2150, 1883), (2500, 11298), (4250, 9415), (8150, 143674), (1950, 16547), (2650, 132376), (4500, 115829)], [(750, 1014), (1000, 10131)], [146098, 146700, 143445, 144175], [(3, 1883, ((2150, 1), (2500, -3), (4250, 5), (8150, -3))), (3, 16547, ((1950, 1), (2650, -4), (4500, 7), (8150, -4)))], [], [], [])), (4, 190, (5, 190, ([(10000, 52500), (6125, 5836636), (1900, 266736), (1925, 8907)], [(1250, 33432), (1375, 75899)], [83075, 91413, 84129, 60799], [], [], [], []), ([(10000, 52500), (2500, 7253), (2250, 5217), (-6500, 4616186), (5625, 2857316), (5650, 1401456), (1850, 14257), (2400, 85542), (4500, 71285), (8150, 85542)], [(2250, 18645)], [144578, 144201, 144172, 141174], [(3, 14257, ((1850, 1), (2400, -3), (4500, 5), (8150, -3)))], [], [], [])), (5, 190, (2, 27, (2, 13, (0, 300, (1, 94, ([(10000, 52500), (5575, 3332905), (5600, 1022729), (-6225, 4034652), (2150, 3506), (2650, 143540), (4500, 124721), (8150, 143540), (1950, 15313)], [(750, 13097), (1000, 15756)], [151533, 152940, 149371, 149349], [(3, 3506, ((2150, 1), (2650, -3), (4500, 5), (8150, -3))), (3, 15313, ((1950, 1), (2650, -4), (4500, 7), (8150, -4)))], [], [], []), (4, 211, ([(10000, 52500), (5875, 5711446), (2125, 180937), (-2550, 4125106), (1450, 6396), (2100, 12792), (5500, 6396), (7100, 12792)], [(1125, 30094), (1250, 45958)], [104570, 109042, 104726, 92150], [(1, 6396, ((1450, 1), (2100, -1), (5500, 1), (7100, -1)))], [], [], []), ([(10000, 52500), (5600, 4060995), (-6175, 2770046), (-6200, 1590457), (2050, 15694), (2650, 94164), (4750, 78470), (8150, 94164), (2500, 25162), (5350, 201296), (6500, 176134)], [(1125, 12624), (1250, 20272)], [147980, 150252, 145924, 144705], [(3, 15694, ((2050, 1), (2650, -3), (4750, 5), (8150, -3)))], [(2500, 5350, 6500, 1, 3, 25162)], [], []))), ([(10000, 52500), (5750, 4247479), (-6375, 5008936), (1950, 10999), (2650, 99756), (4750, 54995), (8150, 99756), (2150, 5627), (4500, 28135), (1200, 373), (2400, 746), (5500, 373), (7100, 746)], [(1000, 40854)], [134405, 136691, 132730, 129251], [(3, 10999, ((1950, 1), (2650, -3), (4750, 5), (8150, -3))), (3, 5627, ((2150, 1), (2650, -3), (4500, 5), (8150, -3))), (1, 373, ((1200, 1), (2400, -1), (5500, 1), (7100, -1)))], [], [], [])), (0, 300, (1, 94, ([(10000, 52500), (-6250, 1092439), (5600, 4371132), (-6225, 3078232), (2150, 2803), (2500, 11212), (4750, 8409), (8150, 130244), (1950, 14879), (2650, 119032), (4500, 104153)], [(1000, 28319)], [149298, 150896, 147155, 146511], [(3, 2803, ((2150, 1), (2500, -2), (4750, 3), (8150, -2))), (3, 14879, ((1950, 1), (2650, -4), (4500, 7), (8150, -4)))], [], [], []), (4, 211, ([(10000, 52500), (5875, 5728553), (2100, 228018), (2125, 46887)], [(1125, 10658), (1250, 74344)], [103738, 109540, 99766, 93981], [], [], [], []), ([(10000, 52500), (5575, 4290911), (5600, 207281), (-6200, 3600691), (2150, 23901), (2800, 143406), (5000, 119505), (8150, 143406)], [(1125, 32524), (1250, 11423)], [146201, 149007, 142187, 144056], [(3, 23901, ((2150, 1), (2800, -3), (5000, 5), (8150, -3)))], [], [], []))), ([(10000, 52500), (5750, 4282605), (-6250, 1160016), (-6375, 3664417), (1950, 10746), (2650, 64476), (4750, 53730), (8150, 113190), (2150, 8119), (2800, 48714), (5000, 40595)], [(1000, 4936), (1125, 31312)], [132846, 135111, 130759, 127876], [(3, 10746, ((1950, 1), (2650, -3), (4750, 5), (8150, -3))), (3, 8119, ((2150, 1), (2800, -3), (5000, 5), (8150, -3)))], [], [], []))), (0, 300, (1, 94, ([(10000, 52500), (5575, 187145), (5600, 4202977), (-6225, 4091400), (2150, 4249), (2500, 16996), (5000, 12747), (8150, 132324), (1950, 14416), (2650, 115328), (4500, 100912)], [(1125, 15310), (1250, 11050)], [148695, 150298, 146473, 146046], [(3, 4249, ((2150, 1), (2500, -2), (5000, 3), (8150, -2))), (3, 14416, ((1950, 1), (2650, -4), (4500, 7), (8150, -4)))], [], [], []), (4, 211, ([(10000, 52500), (5875, 5733174), (2100, 244512), (2125, 27851)], [(750, 3084), (1125, 38113), (1250, 46715)], [103399, 109002, 99432, 93482], [], [], [], []), ([(10000, 52500), (5575, 4509041), (-6200, 1908416), (-6225, 1596628), (2150, 24391), (2800, 146346), (5000, 121955), (8150, 146346)], [(750, 9273), (1125, 37795)], [145945, 148739, 141914, 143630], [(3, 24391, ((2150, 1), (2800, -3), (5000, 5), (8150, -3)))], [], [], []))), ([(10000, 52500), (5750, 4272200), (-6500, 36972), (-6375, 5004348), (2150, 4857), (2500, 19428), (5000, 14571), (8150, 91920), (1950, 12082), (2650, 72492), (4750, 60410)], [(750, 2922), (1000, 11993), (1125, 19247)], [132919, 134950, 130876, 127943], [(3, 4857, ((2150, 1), (2500, -2), (5000, 3), (8150, -2))), (3, 12082, ((1950, 1), (2650, -3), (4750, 5), (8150, -3)))], [], [], []))), ([(10000, 52500), (2500, 20955), (2250, 40478), (-6500, 3558023), (1875, 72363), (5650, 4740590)], [], [134084, 128508, 131021, 135623], [], [], [], [])))), ([(10000, 52500), (-6500, 1298954), (6125, 3996555), (-2875, 1212749), (-6625, 5248705), (1750, 6380), (2500, 38280), (4750, 31900), (8150, 38280)], [(1000, 3521), (1125, 10051)], [99943, 100783, 100023, 90467], [(3, 6380, ((1750, 1), (2500, -3), (4750, 5), (8150, -3)))], [], [], [])), (0, 311, (1, 81, (4, 190, (5, 190, ([(10000, 52500), (6250, 5884880), (-2250, 3419918), (1875, 20284), (1900, 273718)], [], [63862, 62919, 62919, 44651], [], [], [], []), ([(10000, 52500), (-6500, 335630), (5625, 4379304), (-6375, 3719854), (1950, 12294), (2400, 49176), (4750, 98605), (8150, 118326), (2150, 13574), (2650, 81444)], [], [142740, 138783, 141692, 140451], [(3, 6147, ((1950, 2), (2400, -4), (4750, 5), (8150, -3))), (3, 13574, ((2150, 1), (2650, -3), (4750, 5), (8150, -3)))], [], [], [])), ([(10000, 52500), (-6500, 335619), (5625, 4379303), (-6375, 3719866), (1950, 12294), (2400, 49176), (4750, 98605), (8150, 118326), (2150, 13574), (2650, 81444)], [(3000, 1333)], [142640, 141790, 138784, 140452], [(3, 6147, ((1950, 2), (2400, -4), (4750, 5), (8150, -3))), (3, 13574, ((2150, 1), (2650, -3), (4750, 5), (8150, -3)))], [], [], [])), (4, 190, (5, 190, ([(10000, 52500), (6000, 5643813), (6125, 147562), (1925, 187933), (1950, 90636)], [(1750, 35919)], [93123, 94094, 90215, 76077], [], [], [], []), ([(10000, 52500), (-6500, 4821219), (5675, 3491625), (5700, 823209), (1950, 18450), (2400, 73800), (4750, 46125), (8150, 55350)], [], [138910, 135216, 136500, 133810], [(3, 9225, ((1950, 2), (2400, -4), (4750, 5), (8150, -3)))], [], [], [])), (5, 190, (2, 81, ([(10000, 52500), (-6500, 327112), (-6375, 3886185), (5650, 4365725), (1950, 14815), (2650, 88890), (5000, 99765), (8150, 119718), (2150, 5138), (2800, 30828)], [(750, 14170), (1125, 16769)], [139783, 141015, 137028, 135488], [(3, 14815, ((1950, 1), (2650, -3), (5000, 5), (8150, -3))), (3, 5138, ((2150, 1), (2800, -3), (5000, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (2250, 10136), (-6500, 4780464), (5675, 905737), (5700, 3449398), (1950, 15698), (2400, 62792), (4750, 39245), (8150, 47094)], [], [137365, 134404, 132890, 131440], [(3, 7849, ((1950, 2), (2400, -4), (4750, 5), (8150, -3)))], [], [], [])), ([(10000, 52500), (2250, 225318), (-6500, 1283857), (5625, 5295635)], [], [130928, 123554, 123554, 133454], [], [], [], [])))), ([(10000, 52500), (6000, 1973342), (6125, 1871087), (-6625, 6520297), (1750, 10135), (2650, 81080), (4750, 70945), (8150, 81080)], [], [108677, 107627, 107627, 99045], [(3, 10135, ((1750, 1), (2650, -4), (4750, 7), (8150, -4)))], [], [], []))))), (0, 290, (1, 162, (2, 68, (0, 269, ([(10000, 52500), (5250, 2540934), (5375, 2417500), (-5625, 2447350), (1850, 9624), (2300, 68488), (4750, 28872), (8150, 68488), (1450, 3749), (4000, 26243)], [(1250, 18296), (1375, 59779)], [182864, 188703, 181294, 179014], [(3, 9624, ((1850, 1), (2300, -2), (4750, 3), (8150, -2))), (3, 3749, ((1450, 1), (2300, -4), (4000, 7), (8150, -4)))], [], [], []), (1, 135, (4, 190, (5, 190, ([(10000, 52500), (5500, 5594433), (-2250, 3558112), (1900, 124862)], [(1250, 5028), (1375, 62311)], [151478, 156747, 151164, 143535], [], [], [], []), ([(10000, 52500), (5500, 4760185), (2100, 37681), (-6075, 3242709), (1750, 11014), (2400, 66084), (4500, 55070), (8150, 66084)], [(1750, 39668)], [158705, 160274, 157405, 156016], [(3, 11014, ((1750, 1), (2400, -3), (4500, 5), (8150, -3)))], [], [], [])), (2, 34, (0, 279, (1, 121, (4, 211, (5, 155, (2, 17, ([(10000, 52500), (5250, 395821), (5375, 4903578), (1450, 15659), (2100, 31318), (5500, 15659), (7100, 31318), (1950, 22438), (2400, 89752), (5000, 67314), (8150, 89752)], [(1000, 10849), (1125, 36498), (1250, 108647)], [170499, 179358, 169880, 161369], [(1, 15659, ((1450, 1), (2100, -1), (5500, 1), (7100, -1))), (3, 22438, ((1950, 1), (2400, -2), (5000, 3), (8150, -2)))], [], [], []), ([(10000, 52500), (5250, 887721), (5375, 4343537), (1950, 41644), (2400, 166576), (4750, 104110), (8150, 124932)], [(750, 3582), (1125, 19809), (1250, 63650), (1375, 2058)], [169394, 175406, 166589, 164936], [(3, 20822, ((1950, 2), (2400, -4), (4750, 5), (8150, -3)))], [], [], [])), ([(10000, 52500), (5375, 5051895), (-5850, 1471896), (1450, 6920), (2100, 13840), (5500, 6920), (7100, 13840), (1950, 26948), (2400, 107792), (4500, 67370), (8150, 80844)], [(1500, 71436)], [168900, 171361, 166692, 167340], [(1, 6920, ((1450, 1), (2100, -1), (5500, 1), (7100, -1))), (3, 13474, ((1950, 2), (2400, -4), (4500, 5), (8150, -3)))], [], [], [])), ([(10000, 52500), (5375, 4960774), (-5850, 2201327), (2050, 8320), (2500, 84636), (4750, 59317), (8150, 76316), (1450, 1223), (2200, 8414), (5500, 1223), (7100, 2446), (2150, 12839), (1375, 2611), (2250, 373)], [(1250, 83850)], [171134, 176516, 167655, 168559], [(3, 4160, ((2050, 2), (2500, -4), (4750, 5), (8150, -3))), (1, 1223, ((1450, 1), (2200, -1), (5500, 1), (7100, -1))), (3, 12839, ((2150, 1), (2500, -2), (4750, 3), (8150, -2))), (1375, 2200, 2250, 7, 1, 373, 1)], [], [], [])), ([(10000, 52500), (5375, 4993368), (-5850, 2341916), (1600, 2680), (2200, 10108), (5500, 5054), (7100, 10108), (1950, 14496), (2400, 57984), (4500, 36240), (8150, 43488), (1450, 2374)], [(1250, 109007)], [173985, 180918, 171047, 169518], [(1, 2680, ((1600, 1), (2200, -1), (5500, 1), (7100, -1))), (3, 7248, ((1950, 2), (2400, -4), (4500, 5), (8150, -3))), (1, 2374, ((1450, 1), (2200, -1), (5500, 1), (7100, -1)))], [], [], [])), (1, 121, (4, 211, (5, 155, ([(10000, 52500), (5600, 5144639), (1450, 2328), (2200, 4656), (5500, 2328), (7100, 4656), (1950, 54610), (2400, 218440), (5000, 163830), (8150, 218440)], [(1250, 112501)], [140947, 148336, 140997, 129102], [(1, 2328, ((1450, 1), (2200, -1), (5500, 1), (7100, -1))), (3, 54610, ((1950, 1), (2400, -2), (5000, 3), (8150, -2)))], [], [], []), (2, 17, (0, 284, ([(10000, 52500), (5375, 5053828), (-5950, 633411), (1450, 13085), (2100, 26170), (5500, 13085), (7100, 26170), (1950, 42264), (2400, 169056), (4500, 105660), (8150, 126792)], [(1500, 3735)], [161633, 154918, 160552, 166239], [(1, 13085, ((1450, 1), (2100, -1), (5500, 1), (7100, -1))), (3, 21132, ((1950, 2), (2400, -4), (4500, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (5500, 4396135), (5375, 517895), (-6050, 1809406), (1450, 11151), (2100, 22302), (7100, 22302), (1950, 37326), (2400, 149304), (4500, 93315), (8150, 111978)], [(1500, 3155)], [151235, 145398, 150341, 153869], [(1, 11151, ((1450, 1), (2100, -1), (5500, 1), (7100, -1))), (3, 18663, ((1950, 2), (2400, -4), (4500, 5), (8150, -3)))], [], [], [])), ([(10000, 52500), (5375, 5045064), (-6075, 301939), (1950, 55700), (2400, 222800), (4500, 139250), (8150, 167100)], [(1500, 10354)], [163871, 160654, 161647, 166722], [(3, 27850, ((1950, 2), (2400, -4), (4500, 5), (8150, -3)))], [], [], []))), (5, 155, (2, 17, (0, 284, ([(10000, 52500), (5500, 4798706), (-5950, 3169763), (2150, 13658), (2500, 78080), (4750, 40974), (8150, 78080), (1600, 2931), (4250, 20517), (1375, 4039), (2300, 9232), (2400, 577)], [(1125, 26322), (1250, 54623)], [160298, 165278, 158373, 155463], [(3, 13658, ((2150, 1), (2500, -2), (4750, 3), (8150, -2))), (3, 2931, ((1600, 1), (2500, -4), (4250, 7), (8150, -4))), (1375, 2300, 2400, 7, 1, 577, 1)], [], [], []), (1, 114, ([(10000, 52500), (5525, 4428624), (-6075, 3880734), (2150, 11402), (2500, 45608), (4750, 126150), (8150, 45608), (1500, 3360), (2300, 7680), (2400, 480), (2600, 45972), (7100, 137916)], [(1125, 149), (1250, 33557), (1375, 30489)], [158681, 163044, 157842, 153096], [(3, 11402, ((2150, 1), (2500, -2), (4750, 3), (8150, -2))), (1500, 2300, 2400, 7, 1, 480, 1), (2600, 4750, 7100, 2, 3, 11493, -1)], [], [], []), ([(10000, 52500), (5550, 1544010), (5575, 3446994), (-6075, 2630702), (2150, 12246), (2650, 48984), (5000, 30615), (8150, 36738), (1500, 12866), (2400, 29408), (2500, 1838)], [(1125, 9666), (1250, 82536), (1375, 44288)], [152665, 160866, 150629, 143870], [(3, 6123, ((2150, 2), (2650, -4), (5000, 5), (8150, -3))), (1500, 2400, 2500, 7, 1, 1838, 1)], [], [], []))), ([(10000, 52500), (5550, 4263935), (5575, 437263), (-6075, 3334290), (2150, 26428), (2650, 105712), (5000, 79284), (7100, 105712)], [(1125, 17312), (1250, 40814)], [150256, 154148, 145463, 148200], [(3, 26428, ((2150, 1), (2650, -2), (5000, 3), (7100, -2)))], [], [], [])), (2, 17, (0, 284, ([(10000, 52500), (5500, 4961499), (-5950, 2776050), (1450, 12602), (2200, 30484), (7100, 65188), (1600, 2640), (2150, 17352), (2400, 52056), (4750, 26028)], [(1500, 49931)], [153036, 152733, 150295, 152667], [(1, 12602, ((1450, 1), (2200, -1), (5500, 1), (7100, -1))), (1, 2640, ((1600, 1), (2200, -1), (5500, 1), (7100, -1))), (3, 8676, ((2150, 2), (2400, -3), (4750, 3), (7100, -2)))], [], [], []), ([(10000, 52500), (5550, 4784089), (-6075, 3170759), (1450, 11621), (2200, 23242), (5500, 11621), (7100, 23242), (2150, 21228), (2650, 84912), (5000, 53070), (8150, 63684)], [(1500, 38443)], [146142, 144990, 142957, 146508], [(1, 11621, ((1450, 1), (2200, -1), (5500, 1), (7100, -1))), (3, 10614, ((2150, 2), (2650, -4), (5000, 5), (8150, -3)))], [], [], [])), ([(10000, 52500), (5525, 4750077), (-6075, 3008773), (1600, 956), (2200, 1912), (5500, 956), (7100, 1912), (2150, 33572), (2650, 134288), (5000, 83930), (8150, 100716)], [(1500, 22124)], [146994, 146584, 141560, 149219], [(1, 956, ((1600, 1), (2200, -1), (5500, 1), (7100, -1))), (3, 16786, ((2150, 2), (2650, -4), (5000, 5), (8150, -3)))], [], [], [])))), (4, 211, (5, 155, ([(10000, 52500), (5500, 644341), (2125, 113969), (5525, 4934325), (1450, 9583), (2200, 19166), (7100, 19166)], [(1375, 19318), (1500, 165840)], [155250, 169438, 151991, 141745], [(1, 9583, ((1450, 1), (2200, -1), (5500, 1), (7100, -1)))], [], [], []), (2, 17, ([(10000, 52500), (5500, 864329), (5375, 4251821), (-6050, 530280), (1950, 14514), (2400, 58056), (4500, 36285), (8150, 128418), (2150, 28292), (2650, 113168), (5000, 70730)], [(1500, 94235)], [166521, 174257, 161696, 162190], [(3, 7257, ((1950, 2), (2400, -4), (4500, 5), (8150, -3))), (3, 14146, ((2150, 2), (2650, -4), (5000, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (5525, 4802270), (-6075, 3038893), (1950, 23462), (2400, 93848), (4500, 58655), (8150, 70386)], [(1500, 67907)], [157347, 162499, 155062, 152030], [(3, 11731, ((1950, 2), (2400, -4), (4500, 5), (8150, -3)))], [], [], []))), (5, 155, ([(10000, 52500), (5575, 4818754), (-6075, 3348047), (2150, 14938), (2650, 59752), (5000, 37345), (8150, 44814), (1450, 5824), (2300, 11648), (5500, 5824), (7100, 11648)], [(1375, 103910)], [151182, 158331, 148071, 144262], [(3, 7469, ((2150, 2), (2650, -4), (5000, 5), (8150, -3))), (1, 5824, ((1450, 1), (2300, -1), (5500, 1), (7100, -1)))], [], [], []), ([(10000, 52500), (5575, 4728609), (-6075, 3723714), (2050, 13508), (2500, 54032), (5000, 40524), (8150, 54032), (1450, 2029), (2300, 11778), (5500, 5889), (7100, 11778), (1600, 3860)], [(1500, 90512)], [151211, 156763, 148765, 145348], [(3, 13508, ((2050, 1), (2500, -2), (5000, 3), (8150, -2))), (1, 2029, ((1450, 1), (2300, -1), (5500, 1), (7100, -1))), (1, 3860, ((1600, 1), (2300, -1), (5500, 1), (7100, -1)))], [], [], []))))), ([(10000, 52500), (5500, 4728252), (-6075, 3010436), (2150, 8332), (2650, 113662), (5000, 20830), (8150, 105330), (1950, 13389), (4750, 66945)], [(1000, 11480), (1125, 7609), (1250, 51844)], [156963, 161761, 153779, 153061], [(3, 4166, ((2150, 2), (2650, -4), (5000, 5), (8150, -3))), (3, 13389, ((1950, 1), (2650, -3), (4750, 5), (8150, -3)))], [], [], []))), ([(10000, 52500), (5575, 4672402), (-6075, 4124456), (1950, 12240), (2400, 48960), (4750, 36720), (8150, 48960)], [(1375, 16431), (1625, 65096)], [154551, 161959, 151803, 147355], [(3, 12240, ((1950, 1), (2400, -2), (4750, 3), (8150, -2)))], [], [], []))), (0, 269, ([(10000, 52500), (5250, 4379511), (5375, 768009), (-5625, 1371124), (1850, 19324), (2300, 77296), (4500, 48310), (8150, 57972)], [(1750, 21686), (2000, 37586)], [185705, 188766, 181086, 180310], [(3, 9662, ((1850, 2), (2300, -4), (4500, 5), (8150, -3)))], [], [], []), (1, 135, (4, 190, (2, 102, ([(10000, 52500), (5500, 3550572), (5375, 1398113), (-6075, 2082581), (1950, 27476), (2400, 109904), (4750, 68690), (8150, 82428)], [(2500, 64779)], [163001, 168371, 159955, 156354], [(3, 13738, ((1950, 2), (2400, -4), (4750, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (5500, 5121154), (2025, 10656), (2050, 84203), (-6075, 2313931)], [], [163474, 154054, 153730, 151755], [], [], [], [])), (4, 215, ([(10000, 52500), (5500, 3057689), (2250, 51534), (5375, 2158381), (-6075, 788972), (1950, 26490), (2400, 105960), (4750, 66225), (8150, 79470)], [(2500, 41277)], [161218, 161913, 155183, 154520], [(3, 13245, ((1950, 2), (2400, -4), (4750, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (5525, 4892020), (-6075, 3007898), (2150, 26541), (2500, 88470), (4500, 35388), (8150, 35388)], [(2000, 2611), (2250, 34375)], [154337, 155665, 148162, 150901], [(3, 8847, ((2150, 3), (2500, -5), (4500, 4), (8150, -2)))], [], [], []))), ([(10000, 52500), (2250, 82314), (5375, 5472438), (-6075, 365819)], [(1375, 38035), (1750, 99319), (2000, 46064)], [177145, 192943, 167950, 163744], [], [], [], [])))), ([(10000, 52500), (2500, 7776), (2250, 46940), (5375, 5242878), (-6075, 1423229)], [(750, 77007), (2000, 121150)], [179733, 200328, 170036, 167808], [], [], [], [])), (1, 162, (2, 68, (0, 311, (1, 135, (4, 190, (5, 190, ([(10000, 52500), (6000, 1071431), (6125, 4756801), (1925, 271938)], [(1375, 104074), (1500, 9468)], [85432, 94446, 85614, 63669], [], [], [], []), ([(10000, 52500), (-6500, 4493914), (2125, 35733), (5650, 463197), (5675, 3934531), (1750, 8629), (2400, 51774), (4500, 43145), (8150, 51774)], [(1750, 32764)], [139118, 140462, 138040, 134563], [(3, 8629, ((1750, 1), (2400, -3), (4500, 5), (8150, -3)))], [], [], [])), (2, 34, (0, 300, (1, 121, (4, 211, ([(10000, 52500), (5525, 4934192), (-6100, 1615269), (1950, 14832), (2400, 59328), (4500, 37080), (8150, 129786), (2150, 28430), (2650, 113720), (5000, 71075)], [(1250, 73211)], [152431, 157729, 148418, 148148], [(3, 7416, ((1950, 2), (2400, -4), (4500, 5), (8150, -3))), (3, 14215, ((2150, 2), (2650, -4), (5000, 5), (8150, -3)))], [], [], []), (5, 155, (2, 17, (0, 295, ([(10000, 52500), (-6125, 3508595), (5575, 1066630), (5600, 3334371), (-6100, 707129), (2150, 11201), (2500, 45273), (4750, 114891), (8150, 44804), (1500, 3283), (2400, 7504), (2600, 40644), (7100, 121932)], [(750, 1795), (1250, 21098), (1375, 41903)], [151931, 156385, 151166, 145536], [(3, 11201, ((2150, 1), (2500, -2), (4750, 3), (8150, -2))), (1500, 2400, 2500, 7, 1, 469, 1), (2600, 4750, 7100, 2, 3, 10161, -1)], [], [], []), ([(10000, 52500), (-6175, 2135897), (-6200, 2408585), (5700, 4370575), (1450, 497), (2300, 994), (5500, 70937), (7100, 994), (1950, 12071), (2650, 72426), (4750, 60355), (8150, 72426), (2500, 9185), (6800, 61635), (1375, 2660), (2400, 6080)], [(1125, 3256), (1250, 62429)], [140064, 144222, 139027, 133041], [(1, 497, ((1450, 1), (2300, -1), (5500, 1), (7100, -1))), (3, 12071, ((1950, 1), (2650, -3), (4750, 5), (8150, -3))), (1375, 2400, 2500, 7, 1, 380, 1)], [(2500, 5500, 6800, 1, 3, 8805)], [], [])), ([(10000, 52500), (5600, 4506888), (-6200, 2950131), (-6225, 810398), (2150, 21536), (2800, 129216), (5000, 107680), (8150, 129216)], [(1125, 2480), (1250, 42514), (1375, 7636)], [144918, 148569, 141244, 141438], [(3, 21536, ((2150, 1), (2800, -3), (5000, 5), (8150, -3)))], [], [], [])), (2, 17, ([(10000, 52500), (-6250, 3883257), (5625, 1605835), (5650, 2984050), (1450, 11952), (2200, 23904), (5500, 11952), (7100, 23904), (2150, 22636), (2650, 90544), (5000, 56590), (8150, 67908)], [(1500, 8986)], [134487, 130135, 131539, 136408], [(1, 11952, ((1450, 1), (2200, -1), (5500, 1), (7100, -1))), (3, 11318, ((2150, 2), (2650, -4), (5000, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (-6250, 3744904), (5625, 3271642), (5600, 1309063), (1450, 1949), (2300, 3898), (5500, 1949), (7100, 3898), (2150, 30824), (2650, 123296), (5000, 77060), (8150, 92472)], [(1500, 14170)], [137709, 136303, 133068, 139134], [(1, 1949, ((1450, 1), (2300, -1), (5500, 1), (7100, -1))), (3, 15412, ((2150, 2), (2650, -4), (5000, 5), (8150, -3)))], [], [], [])))), (4, 211, ([(10000, 52500), (5525, 362163), (5550, 4492068), (-6175, 2266338), (1950, 11100), (2400, 44400), (4500, 27750), (8150, 105468), (2150, 24056), (2650, 96224), (5000, 60140)], [(1375, 80992)], [152054, 158482, 148276, 146376], [(3, 5550, ((1950, 2), (2400, -4), (4500, 5), (8150, -3))), (3, 12028, ((2150, 2), (2650, -4), (5000, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (-6250, 4412895), (5650, 2125906), (5675, 2437161), (2050, 12030), (2500, 48200), (5000, 36090), (8150, 48120), (1450, 1443), (2300, 8806), (5500, 1443), (7100, 2886), (1750, 560), (2400, 1650), (1550, 2590)], [(1250, 75982), (1375, 4963)], [142711, 147918, 140605, 136000], [(3, 12030, ((2050, 1), (2500, -2), (5000, 3), (8150, -2))), (1, 1443, ((1450, 1), (2300, -1), (5500, 1), (7100, -1))), (1750, 2400, 2500, 7, 1, 80, 1), (1550, 2300, 2400, 7, 1, 370, 1)], [], [], []))), ([(10000, 52500), (5750, 4017092), (-6250, 936968), (-6375, 4288615), (2150, 5538), (2650, 62024), (5000, 16614), (8150, 134582), (1750, 4984), (4500, 34888), (2750, 24186), (5350, 193488)], [(1250, 14582), (1375, 41601)], [137082, 141343, 136568, 128909], [(3, 5538, ((2150, 1), (2650, -2), (5000, 3), (8150, -2))), (3, 4984, ((1750, 1), (2650, -4), (4500, 7), (8150, -4))), (2750, 5350, 8150, 2, 3, 12093, 1)], [], [], [])), (0, 300, (1, 121, (4, 211, ([(10000, 52500), (-6250, 3197186), (5625, 2531602), (2125, 58074), (5650, 2303502), (1950, 13018), (2400, 52072), (4750, 32545), (8150, 39054)], [(750, 3428), (1125, 28424), (1250, 31601)], [141546, 145640, 138740, 136315], [(3, 6509, ((1950, 2), (2400, -4), (4750, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (-6250, 4035911), (5625, 1284850), (5650, 3297642), (2150, 23660), (2650, 94640), (5000, 59150), (8150, 70980)], [(1000, 7208), (1125, 34310), (1250, 11854)], [140416, 143721, 136281, 137137], [(3, 11830, ((2150, 2), (2650, -4), (5000, 5), (8150, -3)))], [], [], [])), ([(10000, 52500), (-6250, 4711549), (5675, 2296683), (5700, 2211409), (1950, 13061), (2400, 52244), (5000, 39183), (8150, 52244)], [(1000, 5801), (1250, 8616), (1375, 30436), (1500, 21726)], [140615, 145759, 138742, 133375], [(3, 13061, ((1950, 1), (2400, -2), (5000, 3), (8150, -2)))], [], [], [])), ([(10000, 52500), (5750, 4366343), (-6500, 366296), (-6375, 4404037), (2150, 10506), (2650, 87972), (5000, 26265), (8150, 77466), (1950, 7658), (4750, 38290)], [(750, 2555), (1000, 4057), (1125, 10860), (1250, 26453), (1375, 8686)], [132596, 136189, 130247, 126479], [(3, 5253, ((2150, 2), (2650, -4), (5000, 5), (8150, -3))), (3, 7658, ((1950, 1), (2650, -3), (4750, 5), (8150, -3)))], [], [], [])))), ([(10000, 52500), (-6500, 4619114), (5675, 3226330), (5700, 1168157), (1750, 1126), (2300, 4330), (5500, 2165), (7100, 4330), (1950, 6470), (2400, 25880), (4750, 33995), (8150, 43382), (1600, 1039), (2150, 5834), (2650, 23336)], [(1375, 36316), (1500, 22267), (1625, 26138)], [140650, 147353, 137994, 132663], [(1, 1126, ((1750, 1), (2300, -1), (5500, 1), (7100, -1))), (3, 6470, ((1950, 1), (2400, -2), (4750, 3), (8150, -2))), (1, 1039, ((1600, 1), (2300, -1), (5500, 1), (7100, -1))), (3, 2917, ((2150, 2), (2650, -4), (4750, 5), (8150, -3)))], [], [], [])), ([(10000, 52500), (-6500, 1725221), (6125, 4106121), (-2875, 1541244), (-6625, 4588290), (1750, 881), (2200, 3524), (4750, 2643), (8150, 23042), (2150, 6506), (2650, 26024), (5000, 16265)], [(1500, 19380), (1625, 6607)], [98593, 100799, 98153, 88490], [(3, 881, ((1750, 1), (2200, -2), (4750, 3), (8150, -2))), (3, 3253, ((2150, 2), (2650, -4), (5000, 5), (8150, -3)))], [], [], [])), (0, 311, (1, 135, (4, 190, (2, 102, ([(10000, 52500), (-6500, 3916805), (5625, 116308), (5650, 4389843), (1950, 21500), (2400, 86000), (4750, 53750), (8150, 64500)], [(2500, 43681)], [142840, 146126, 140366, 135188], [(3, 10750, ((1950, 2), (2400, -4), (4750, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (-6500, 4131998), (2050, 29245), (2100, 49228), (5700, 1551249), (5725, 3089324)], [], [138426, 131292, 131047, 126597], [], [], [], [])), (4, 215, ([(10000, 52500), (2250, 82698), (-6500, 2581509), (5675, 4546430), (5700, 355216), (1950, 15010), (2400, 60040), (4750, 37525), (8150, 45030)], [(2500, 33946)], [135642, 136225, 130201, 127639], [(3, 7505, ((1950, 2), (2400, -4), (4750, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (-6500, 4251503), (5650, 1854399), (5675, 2559965), (2150, 21997), (2650, 87988), (5500, 65991), (8150, 87988)], [(1250, 8461), (3000, 20688)], [135901, 136703, 130930, 130177], [(3, 21997, ((2150, 1), (2650, -2), (5500, 3), (8150, -2)))], [], [], []))), ([(10000, 52500), (5750, 3939765), (2250, 48112), (-6500, 4329268), (5725, 670505)], [(2000, 75910), (2250, 28552)], [134631, 144986, 130101, 122833], [], [], [], [])), ([(10000, 52500), (-6500, 1314804), (6125, 3996073), (-6625, 5220322), (1750, 1912), (2200, 7648), (4750, 5736), (8150, 42268), (2150, 11540), (2650, 46160), (5000, 28850)], [(1750, 9365), (2000, 16926)], [101372, 102928, 99569, 90490], [(3, 1912, ((1750, 1), (2200, -2), (4750, 3), (8150, -2))), (3, 5770, ((2150, 2), (2650, -4), (5000, 5), (8150, -3)))], [], [], []))), ([(10000, 52500), (5750, 3945814), (2500, 8918), (2250, 27373), (5875, 291766), (-6875, 4900863)], [(2000, 114899)], [130644, 142914, 125028, 118605], [], [], [], [])))))), (0, 166, ([(10000, 52500), (5000, 2872137), (4750, 2473587), (-1775, 6544922)], [(750, 7504)], [226286, 226651, 226792, 226651], [], [], [], []), (0, 249, (1, 108, (0, 220, ([(10000, 52500), (5250, 1360090), (5000, 4082758), (-2000, 8595493)], [], [200829, 200829, 200829, 200047], [], [], [], []), ([(10000, 52500), (5250, 3680308), (5000, 1749540), (-2250, 8044385), (1850, 374), (2300, 1496), (4750, 1122), (7100, 16316), (1750, 3705), (2200, 14820), (4500, 11115)], [(750, 1012)], [189049, 189049, 189049, 188106], [(3, 374, ((1850, 1), (2300, -2), (4750, 3), (7100, -2))), (3, 3705, ((1750, 1), (2200, -2), (4500, 3), (7100, -2)))], [], [], [])), ([(10000, 52500), (5250, 3995873), (5000, 1305236), (-5750, 989243), (-2250, 4707184), (1875, 14586)], [(1500, 35023), (1625, 15078)], [191194, 195590, 190324, 188571], [], [], [], [])), (1, 108, (0, 290, (1, 54, (0, 269, ([(10000, 52500), (5250, 3393462), (-2500, 4770671), (5375, 1761817), (-5625, 1458299), (2025, 206), (2050, 11617), (1200, 4615), (2000, 36920), (4000, 32305), (8150, 36920)], [], [180577, 180577, 180577, 180096], [(3, 4615, ((1200, 1), (2000, -4), (4000, 7), (8150, -4)))], [], [], []), (1, 27, ([(10000, 52500), (5500, 2439918), (-2500, 528882), (5375, 2652666), (-6075, 2089200), (-2525, 7664490)], [], [164778, 164778, 164778, 162601], [], [], [], []), (4, 190, (5, 190, ([(10000, 52500), (5750, 5711799), (1875, 147389), (-2200, 7467103)], [], [117203, 117203, 117203, 107352], [], [], [], []), ([(10000, 52500), (5500, 4442939), (-6075, 4246114), (1850, 17551), (2400, 105306), (4500, 87755), (8150, 105306)], [], [161445, 158144, 161249, 161390], [(3, 17551, ((1850, 1), (2400, -3), (4500, 5), (8150, -3)))], [], [], [])), ([(10000, 52500), (5500, 4431506), (-6075, 4285775), (1850, 17629), (2400, 105774), (4500, 88145), (8150, 105774)], [(750, 1469)], [161534, 161593, 158247, 161775], [(3, 17629, ((1850, 1), (2400, -3), (4500, 5), (8150, -3)))], [], [], [])))), (2, 54, (0, 269, (1, 81, ([(10000, 52500), (5250, 1068693), (5375, 3751522), (-5625, 2579658), (1450, 7327), (2100, 43962), (4250, 86745), (8150, 114298), (1950, 132), (2300, 528), (4500, 330), (2150, 10022), (2400, 60132), (1200, 1226), (2000, 9808), (4000, 8582)], [(1000, 25289)], [178407, 179834, 178370, 176821], [(3, 7327, ((1450, 1), (2100, -3), (4250, 5), (8150, -3))), (3, 66, ((1950, 2), (2300, -4), (4500, 5), (8150, -3))), (3, 10022, ((2150, 1), (2400, -3), (4250, 5), (8150, -3))), (3, 1226, ((1200, 1), (2000, -4), (4000, 7), (8150, -4)))], [], [], []), (4, 190, ([(10000, 52500), (5250, 2507733), (5375, 2464808), (-5625, 2095940), (1450, 6516), (2100, 39096), (4250, 32580), (8150, 80640), (1850, 13848), (2300, 55392), (4500, 34620)], [(1125, 40393), (1250, 8531)], [181181, 184348, 180326, 178950], [(3, 6516, ((1450, 1), (2100, -3), (4250, 5), (8150, -3))), (3, 6924, ((1850, 2), (2300, -4), (4500, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (5250, 1800719), (5375, 3085435), (-5625, 2271243), (1600, 9733), (2400, 113944), (4250, 68131), (8150, 104924), (2050, 9020), (4500, 22550)], [(1000, 6887), (1125, 42834)], [179125, 182175, 177649, 177483], [(3, 9733, ((1600, 1), (2400, -4), (4250, 7), (8150, -4))), (3, 4510, ((2050, 2), (2400, -4), (4500, 5), (8150, -3)))], [], [], []))), (1, 81, (4, 190, (5, 190, ([(10000, 52500), (-2250, 6733739), (1875, 14174), (1900, 122894), (5650, 5664652)], [(1000, 6049)], [128572, 128910, 128681, 121361], [], [], [], []), ([(10000, 52500), (5500, 4489565), (2250, 2689), (-6075, 4112450), (1850, 16631), (2400, 99786), (4500, 83155), (8150, 99786)], [(2250, 6846)], [160864, 158353, 160552, 160226], [(3, 16631, ((1850, 1), (2400, -3), (4500, 5), (8150, -3)))], [], [], [])), (2, 27, ([(10000, 52500), (5500, 4227808), (5375, 220400), (-6050, 1357301), (-6075, 2372838), (2150, 473), (2500, 141862), (4250, 124011), (8150, 141862), (1950, 17378)], [(750, 10269)], [162074, 162479, 159627, 161714], [(3, 473, ((2150, 1), (2500, -3), (4250, 5), (8150, -3))), (3, 17378, ((1950, 1), (2500, -4), (4250, 7), (8150, -4)))], [], [], []), (0, 279, ([(10000, 52500), (5375, 4815156), (-5850, 2939489), (1950, 24952), (2300, 99808), (4500, 62380), (8150, 74856)], [(750, 15852)], [169852, 170558, 165867, 172394], [(3, 12476, ((1950, 2), (2300, -4), (4500, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (5500, 4593145), (-6075, 3389194), (1950, 12594), (2300, 50376), (4500, 99195), (8150, 119034), (2150, 13542), (2500, 81252)], [(750, 13941)], [157468, 158139, 154589, 157531], [(3, 6297, ((1950, 2), (2300, -4), (4500, 5), (8150, -3))), (3, 13542, ((2150, 1), (2500, -3), (4500, 5), (8150, -3)))], [], [], [])))), (4, 190, (5, 190, ([(10000, 52500), (1925, 123888), (5525, 5443141), (1450, 10496), (2100, 62976), (4000, 52480), (8150, 62976)], [(1125, 64038), (1250, 14442)], [152441, 157568, 152637, 143338], [(3, 10496, ((1450, 1), (2100, -3), (4000, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (5500, 4526620), (-6075, 4002544), (1850, 15978), (2400, 95868), (4500, 79890), (8150, 95868)], [(2000, 5270), (2250, 15700)], [161079, 160651, 160647, 159255], [(3, 15978, ((1850, 1), (2400, -3), (4500, 5), (8150, -3)))], [], [], [])), (5, 190, (1, 98, (2, 27, (0, 279, (2, 13, ([(10000, 52500), (5375, 4713258), (-5850, 2744834), (2150, 2749), (2500, 129786), (4250, 13745), (8150, 129786), (1950, 18882), (4500, 94410)], [(1000, 42476)], [172544, 174700, 169953, 172334], [(3, 2749, ((2150, 1), (2500, -3), (4250, 5), (8150, -3))), (3, 18882, ((1950, 1), (2500, -3), (4500, 5), (8150, -3)))], [], [], []), (1, 89, ([(10000, 52500), (5500, 1726771), (5375, 2889784), (-5850, 3115730), (2150, 1064), (2400, 6384), (4250, 123781), (8150, 141768), (1950, 16923), (2500, 135384)], [(1000, 25658)], [169988, 171357, 167947, 169362], [(3, 1064, ((2150, 1), (2400, -3), (4250, 5), (8150, -3))), (3, 16923, ((1950, 1), (2500, -4), (4250, 7), (8150, -4)))], [], [], []), (4, 211, ([(10000, 52500), (5250, 2317975), (5375, 2868719), (1950, 44726), (2400, 178904), (4750, 111815), (8150, 134178)], [(1000, 77747)], [171640, 175651, 168266, 170605], [(3, 22363, ((1950, 2), (2400, -4), (4750, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (5375, 4830958), (-5850, 2358538), (2050, 617), (2400, 2468), (4750, 93660), (8150, 124880), (2150, 30603), (2500, 122412)], [(1000, 9676), (1125, 37602)], [167514, 170170, 162604, 168617], [(3, 617, ((2050, 1), (2400, -2), (4750, 3), (8150, -2))), (3, 30603, ((2150, 1), (2500, -2), (4750, 3), (8150, -2)))], [], [], [])))), (2, 13, ([(10000, 52500), (5525, 541721), (5550, 3809033), (-6075, 4218113), (1850, 12669), (2500, 80506), (4500, 63345), (8150, 80506), (2150, 1123), (4750, 3369), (2400, 24884), (4900, 99536), (7800, 74652)], [(1000, 29817), (1125, 5693)], [155882, 157812, 154454, 153118], [(3, 12669, ((1850, 1), (2500, -3), (4500, 5), (8150, -3))), (3, 1123, ((2150, 1), (2500, -2), (4750, 3), (8150, -2)))], [(2400, 4900, 7800, 2, 3, 12442)], [], []), (1, 89, (4, 211, ([(10000, 52500), (5625, 401653), (2125, 125573), (5650, 2757150), (2200, 311446), (4750, 1245784), (8150, 934338)], [], [149760, 149760, 154027, 136300], [], [(2200, 4750, 8150, 2, 3, 155723)], [], []), ([(10000, 52500), (5550, 4563527), (-6075, 4081572), (2150, 23603), (2400, 94412), (4750, 70809), (8150, 94412)], [(750, 15136), (1000, 9858)], [151040, 152114, 147316, 150825], [(3, 23603, ((2150, 1), (2400, -2), (4750, 3), (8150, -2)))], [], [], [])), (4, 211, ([(10000, 52500), (5600, 5058625), (1950, 62777), (2300, 251108), (4750, 188331), (8150, 251108)], [(1000, 7374), (1125, 52825)], [141396, 145001, 142537, 132009], [(3, 62777, ((1950, 1), (2300, -2), (4750, 3), (8150, -2)))], [], [], []), ([(10000, 52500), (5500, 3137737), (5375, 1367936), (-6050, 3025311), (2150, 21973), (2650, 175784), (4500, 153811), (8150, 175784)], [(1000, 11958), (1125, 18678)], [162555, 164227, 159743, 162130], [(3, 21973, ((2150, 1), (2650, -4), (4500, 7), (8150, -4)))], [], [], []))))), (2, 41, (0, 279, (1, 89, ([(10000, 52500), (5500, 2862203), (2000, 2591), (-5750, 2877632), (5375, 809765), (-5625, 1667478), (1975, 25595), (2400, 23714), (5350, 189712), (6500, 165998), (2300, 62722), (4900, 501776), (8150, 188166)], [], [168388, 168388, 168867, 164664], [(2300, 4900, 8150, 2, 3, 31361, 1)], [(2400, 5350, 6500, 1, 3, 23714)], [], []), (4, 211, ([(10000, 52500), (5250, 1918631), (5375, 3275548), (1950, 44644), (2400, 178576), (4750, 111610), (8150, 133932)], [(1000, 9183), (1125, 65302)], [170289, 174567, 167041, 168932], [(3, 22322, ((1950, 2), (2400, -4), (4750, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (5375, 4806084), (-5850, 2888311), (2050, 23496), (2400, 93984), (4750, 70488), (8150, 93984)], [(1000, 7570), (1125, 36523)], [169714, 172264, 165980, 170201], [(3, 23496, ((2050, 1), (2400, -2), (4750, 3), (8150, -2)))], [], [], []))), (1, 89, (4, 211, ([(10000, 52500), (2125, 136263), (5650, 3245452), (2200, 298304), (4750, 1193216), (8150, 894912)], [], [151520, 151520, 155332, 137813], [], [(2200, 4750, 8150, 2, 3, 149152)], [], []), ([(10000, 52500), (5550, 4567909), (-6075, 4077322), (2150, 23209), (2400, 92836), (4750, 69627), (8150, 92836)], [(750, 1830), (1000, 23262)], [151275, 152558, 147685, 150821], [(3, 23209, ((2150, 1), (2400, -2), (4750, 3), (8150, -2)))], [], [], [])), (4, 211, ([(10000, 52500), (5600, 5185206), (1950, 60314), (2400, 241256), (4750, 150785), (8150, 180942)], [(1000, 8921), (1125, 67038)], [139938, 144394, 138714, 132651], [(3, 30157, ((1950, 2), (2400, -4), (4750, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (5500, 3798998), (5375, 791826), (-6050, 3066842), (2150, 25574), (2650, 153444), (4750, 127870), (8150, 153444)], [(1000, 14890), (1125, 21265)], [157158, 159126, 153284, 157113], [(3, 25574, ((2150, 1), (2650, -3), (4750, 5), (8150, -3)))], [], [], [])))), (0, 279, (1, 89, ([(10000, 52500), (5375, 4695318), (-5850, 2764762), (2150, 1003), (2500, 137362), (4750, 3009), (7100, 4012), (1950, 22225), (4500, 111125), (8150, 133350)], [(1000, 11952)], [170877, 172043, 167531, 172001], [(3, 1003, ((2150, 1), (2500, -2), (4750, 3), (7100, -2))), (3, 22225, ((1950, 1), (2500, -3), (4500, 5), (8150, -3)))], [], [], []), (4, 211, ([(10000, 52500), (5250, 1675669), (5375, 3522028), (1950, 44742), (2400, 178968), (4750, 111855), (8150, 134226)], [(1125, 68476)], [169361, 173728, 166168, 167911], [(3, 22371, ((1950, 2), (2400, -4), (4750, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (5375, 5004800), (-5850, 2121097), (2150, 34350), (2400, 103050), (5000, 51525), (8150, 68700)], [(1125, 42750)], [165492, 168531, 159720, 167698], [(3, 17175, ((2150, 2), (2400, -3), (5000, 3), (8150, -2)))], [], [], []))), (1, 89, (4, 211, ([(10000, 52500), (2125, 141027), (5575, 3426353), (2200, 271462), (4750, 1085848), (8150, 814386)], [], [157359, 157359, 160003, 144910], [], [(2200, 4750, 8150, 2, 3, 135731)], [], []), ([(10000, 52500), (5500, 2509028), (5525, 2098998), (-6075, 3582498), (2150, 29086), (2500, 116344), (5000, 87258), (8150, 116344)], [], [151283, 152133, 146265, 152883], [(3, 29086, ((2150, 1), (2500, -2), (5000, 3), (8150, -2)))], [], [], [])), (4, 211, ([(10000, 52500), (5575, 5183540), (1950, 58946), (2400, 235784), (4750, 147365), (8150, 176838)], [(1125, 75488)], [143055, 147646, 141772, 136111], [(3, 29473, ((1950, 2), (2400, -4), (4750, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (5500, 3968897), (5375, 624358), (-6050, 3091922), (2150, 25232), (2650, 151392), (4750, 126160), (8150, 151392)], [(1125, 29779)], [156775, 158903, 152992, 156537], [(3, 25232, ((2150, 1), (2650, -3), (4750, 5), (8150, -3)))], [], [], [])))))), (2, 27, (0, 279, (4, 211, ([(10000, 52500), (5250, 3059818), (5375, 2027569), (1450, 4740), (2300, 37920), (4000, 33180), (8150, 179588), (2050, 35417), (2400, 141668), (4750, 106251)], [(1125, 57758), (1250, 29811)], [177695, 183302, 175865, 173531], [(3, 4740, ((1450, 1), (2300, -4), (4000, 7), (8150, -4))), (3, 35417, ((2050, 1), (2400, -2), (4750, 3), (8150, -2)))], [], [], []), ([(10000, 52500), (5375, 4832046), (-5850, 2472261), (2150, 22220), (2500, 88880), (4750, 66660), (8150, 110304), (1450, 2678), (2300, 21424), (4000, 18746)], [(1125, 63100)], [171384, 175232, 168191, 170098], [(3, 22220, ((2150, 1), (2500, -2), (4750, 3), (8150, -2))), (3, 2678, ((1450, 1), (2300, -4), (4000, 7), (8150, -4)))], [], [], [])), (4, 211, ([(10000, 52500), (5600, 5107588), (1950, 59555), (2400, 238220), (5000, 178665), (8150, 238220)], [(1125, 89770)], [139325, 145309, 139000, 129053], [(3, 59555, ((1950, 1), (2400, -2), (5000, 3), (8150, -2)))], [], [], []), (2, 13, ([(10000, 52500), (5500, 4294832), (-6050, 3506312), (2150, 1764), (2500, 27562), (4750, 73972), (8150, 89472), (2050, 13736), (2650, 82416), (2400, 3163), (5100, 25304), (6200, 22141), (5350, 164048), (6500, 143542), (1300, 2548), (2250, 5824), (2300, 364)], [(1125, 54696)], [157818, 161032, 155874, 154511], [(3, 1764, ((2150, 1), (2500, -2), (4750, 3), (8150, -2))), (3, 13736, ((2050, 1), (2650, -3), (4750, 5), (8150, -3))), (1300, 2250, 2300, 7, 1, 364, 1)], [(2400, 5100, 6200, 1, 3, 3163), (2500, 5350, 6500, 1, 3, 20506)], [], []), ([(10000, 52500), (5500, 3136211), (5525, 1200092), (-6075, 3560658), (2050, 14011), (2650, 108738), (4750, 90615), (8150, 108738), (2150, 4112), (2400, 16728), (5100, 133824), (6200, 117096)], [(1125, 27570), (1250, 22778)], [157502, 160522, 154865, 155279], [(3, 14011, ((2050, 1), (2650, -3), (4750, 5), (8150, -3))), (3, 4112, ((2150, 1), (2650, -3), (4750, 5), (8150, -3)))], [(2400, 5100, 6200, 1, 3, 16728)], [], [])))), (2, 41, (0, 279, (4, 211, ([(10000, 52500), (5250, 770254), (5375, 4488650), (1850, 18816), (2300, 75264), (4500, 47040), (8150, 56448), (2150, 28904), (2400, 86712), (4750, 43356), (7100, 57808)], [(1125, 38176), (1250, 49364)], [168224, 173670, 164238, 166420], [(3, 9408, ((1850, 2), (2300, -4), (4500, 5), (8150, -3))), (3, 14452, ((2150, 2), (2400, -3), (4750, 3), (7100, -2)))], [], [], []), ([(10000, 52500), (5375, 4892906), (-5850, 2098904), (2150, 29601), (2500, 118404), (4750, 88803), (7100, 118404)], [(1125, 4857), (1250, 61141)], [169184, 173297, 164463, 169569], [(3, 29601, ((2150, 1), (2500, -2), (4750, 3), (7100, -2)))], [], [], [])), (4, 211, ([(10000, 52500), (5575, 5289803), (1850, 14120), (2300, 56480), (4500, 35300), (8150, 142208), (2150, 49924), (2400, 149772), (5000, 74886)], [(1250, 92597), (1375, 3250)], [141004, 147270, 137394, 134881], [(3, 7060, ((1850, 2), (2300, -4), (4500, 5), (8150, -3))), (3, 24962, ((2150, 2), (2400, -3), (5000, 3), (8150, -2)))], [], [], []), ([(10000, 52500), (5500, 2542785), (5525, 2043324), (-6075, 3422035), (2050, 4382), (2650, 127854), (4750, 106545), (8150, 127854), (2150, 16927)], [(1250, 47206), (1375, 3435)], [155783, 159061, 152721, 153826], [(3, 4382, ((2050, 1), (2650, -3), (4750, 5), (8150, -3))), (3, 16927, ((2150, 1), (2650, -3), (4750, 5), (8150, -3)))], [], [], []))), (0, 279, (4, 211, ([(10000, 52500), (5250, 1376880), (5375, 3837607), (1950, 42952), (2400, 171808), (4750, 107380), (8150, 128856)], [(1125, 12775), (1250, 74802)], [169668, 175351, 166959, 166810], [(3, 21476, ((1950, 2), (2400, -4), (4750, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (5375, 4899627), (-5850, 2060525), (2150, 29822), (2500, 119288), (4750, 89466), (7100, 119288)], [(1125, 5925), (1250, 56893), (1375, 1818)], [168807, 172978, 164085, 169279], [(3, 29822, ((2150, 1), (2500, -2), (4750, 3), (7100, -2)))], [], [], [])), (4, 211, ([(10000, 52500), (5575, 1288477), (5600, 4009213), (1850, 14018), (2300, 56072), (4500, 35045), (8150, 143810), (2150, 50878), (2400, 152634), (5000, 76317)], [(1250, 89485), (1375, 4942)], [138233, 144544, 134631, 131903], [(3, 7009, ((1850, 2), (2300, -4), (4500, 5), (8150, -3))), (3, 25439, ((2150, 2), (2400, -3), (5000, 3), (8150, -2)))], [], [], []), ([(10000, 52500), (5500, 2372426), (5525, 2213286), (-6075, 3424156), (2150, 16876), (2650, 128112), (4750, 106760), (8150, 128112), (2050, 4476)], [(1125, 443), (1250, 45020), (1375, 3484)], [155603, 158865, 152548, 153687], [(3, 16876, ((2150, 1), (2650, -3), (4750, 5), (8150, -3))), (3, 4476, ((2050, 1), (2650, -3), (4750, 5), (8150, -3)))], [], [], [])))))), ([(10000, 52500), (5250, 3657041), (2250, 76951), (5375, 1815625), (1875, 110502), (-6050, 55079)], [], [169712, 160347, 164267, 178890], [], [], [], []))))), (0, 269, (1, 81, ([(10000, 52500), (5250, 522979), (5375, 4227095), (-5625, 2970474), (1600, 14505), (2300, 116040), (4250, 101535), (8150, 116040)], [], [177451, 178463, 177451, 176453], [(3, 14505, ((1600, 1), (2300, -4), (4250, 7), (8150, -4)))], [], [], []), (4, 190, (5, 190, ([(10000, 52500), (5250, 4664441), (5375, 652064), (1925, 71760), (1450, 11467), (2100, 68802), (4250, 57335), (8150, 68802)], [(1125, 284), (1250, 53872)], [183657, 188535, 183749, 179769], [(3, 11467, ((1450, 1), (2100, -3), (4250, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (5250, 3493396), (2250, 6928), (5375, 1672121), (-5625, 1940336), (1875, 91662)], [(2000, 6883)], [180738, 178758, 180289, 183931], [], [], [], [])), ([(10000, 52500), (5250, 4116614), (5375, 969166), (-5625, 1383429), (1950, 27702), (2400, 110808), (4750, 69255), (8150, 83106)], [(1125, 17049), (1250, 14215)], [177937, 181682, 174136, 179281], [(3, 13851, ((1950, 2), (2400, -4), (4750, 5), (8150, -3)))], [], [], []))), (1, 81, (4, 190, (5, 190, ([(10000, 52500), (-2250, 6056783), (1875, 79514), (1900, 64549), (5650, 5664652)], [(750, 6840)], [128657, 129225, 128671, 121543], [], [], [], []), ([(10000, 52500), (2250, 18735), (1875, 72807), (5550, 4830877), (-6075, 3729297)], [], [151419, 149085, 151421, 152037], [], [], [], [])), ([(10000, 52500), (2250, 2126), (5525, 844685), (5550, 3791842), (-6075, 3936838), (1950, 22802), (2400, 91208), (4750, 57005), (8150, 68406)], [], [150999, 152154, 147600, 151459], [(3, 11401, ((1950, 2), (2400, -4), (4750, 5), (8150, -3)))], [], [], [])), (4, 190, (5, 190, ([(10000, 52500), (-2250, 1138698), (1875, 170181), (5600, 5645271)], [(1250, 52018), (1375, 19445)], [137767, 143536, 137143, 129337], [], [], [], []), ([(10000, 52500), (2250, 19711), (1875, 70869), (5525, 4820250), (-6075, 3678224)], [(2000, 1560)], [156020, 154280, 155648, 156516], [], [], [], [])), (5, 190, (2, 81, (0, 279, ([(10000, 52500), (5375, 4788506), (-5850, 2281696), (1850, 12025), (2500, 72150), (4500, 60125), (7100, 72150), (2050, 11054), (2650, 66324), (4750, 55270), (8150, 66324)], [(1125, 15514), (1250, 14969)], [170626, 173871, 167883, 170255], [(3, 12025, ((1850, 1), (2500, -3), (4500, 5), (7100, -3))), (3, 11054, ((2050, 1), (2650, -3), (4750, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (5500, 2946758), (5375, 1129221), (-6050, 3803109), (1950, 7469), (2650, 85968), (4750, 71640), (8150, 85968), (2050, 6859), (2500, 43934), (5100, 175736), (6200, 307538)], [(1125, 7019), (1250, 21626)], [162729, 164894, 161526, 159275], [(3, 7469, ((1950, 1), (2650, -3), (4750, 5), (8150, -3))), (3, 6859, ((2050, 1), (2650, -3), (4750, 5), (8150, -3))), (2500, 5100, 6200, 1, 3, 21967, -1)], [], [], [])), ([(10000, 52500), (5500, 4757487), (2250, 7643), (-6075, 3371109), (1950, 20520), (2400, 82080), (4750, 51300), (8150, 61560)], [], [155082, 158818, 153102, 154739], [(3, 10260, ((1950, 2), (2400, -4), (4750, 5), (8150, -3)))], [], [], [])), ([(10000, 52500), (5250, 3130148), (2250, 57388), (5375, 2247037), (1875, 94209), (-6050, 565306)], [(1750, 874)], [172106, 169185, 168628, 178095], [], [], [], []))))))), (1, 54, (0, 311, ([(10000, 52500), (5625, 248833), (-6375, 4313373), (5650, 4062989), (-2725, 1060822), (1200, 3187), (2000, 25496), (4000, 22309), (8150, 110560), (2150, 10633), (2500, 85064), (4250, 74431)], [], [147209, 147209, 147209, 143063], [(3, 3187, ((1200, 1), (2000, -4), (4000, 7), (8150, -4))), (3, 10633, ((2150, 1), (2500, -4), (4250, 7), (8150, -4)))], [], [], []), ([(10000, 52500), (-6500, 3159045), (6125, 4259015), (-2875, 3031155), (-6625, 2851646), (1875, 7614), (1900, 7393)], [], [96192, 96192, 96192, 86816], [], [], [], [])), (2, 54, (0, 311, (1, 81, (4, 190, ([(10000, 52500), (-6250, 1956251), (5625, 4280797), (-6375, 2293704), (-2725, 241262), (1750, 17172), (2500, 137376), (4500, 120204), (8150, 137376)], [(1500, 7126), (1625, 3668)], [149565, 150281, 149509, 145658], [(3, 17172, ((1750, 1), (2500, -4), (4500, 7), (8150, -4)))], [], [], []), ([(10000, 52500), (-6500, 1392431), (5625, 3477834), (-6375, 2998245), (5600, 719747), (2150, 1883), (2500, 11298), (4250, 9415), (8150, 143674), (1950, 16547), (2650, 132376), (4500, 115829)], [(750, 1014), (1000, 10131)], [146098, 146700, 143445, 144175], [(3, 1883, ((2150, 1), (2500, -3), (4250, 5), (8150, -3))), (3, 16547, ((1950, 1), (2650, -4), (4500, 7), (8150, -4)))], [], [], [])), (4, 190, (5, 190, ([(10000, 52500), (6125, 5836636), (1900, 266736), (1925, 8907)], [(1250, 33432), (1375, 75899)], [83075, 91413, 84129, 60799], [], [], [], []), ([(10000, 52500), (2500, 7253), (2250, 5217), (-6500, 4616186), (5625, 2857316), (5650, 1401456), (1850, 14257), (2400, 85542), (4500, 71285), (8150, 85542)], [(2250, 18645)], [144578, 144201, 144172, 141174], [(3, 14257, ((1850, 1), (2400, -3), (4500, 5), (8150, -3)))], [], [], [])), (5, 190, (1, 98, (2, 27, (0, 300, (2, 13, ([(10000, 52500), (5600, 4369489), (-6200, 3465175), (-6225, 665255), (2150, 4234), (2650, 136916), (4500, 118743), (8150, 136916), (1950, 13939)], [(750, 4085), (1000, 30796)], [150118, 151893, 148191, 147327], [(3, 4234, ((2150, 1), (2650, -3), (4500, 5), (8150, -3))), (3, 13939, ((1950, 1), (2650, -4), (4500, 7), (8150, -4)))], [], [], []), (1, 89, ([(10000, 52500), (-6250, 4088046), (5575, 4324236), (5600, 10026), (2150, 1734), (2500, 6936), (4750, 5202), (8150, 142448), (1950, 16939), (2650, 135512), (4500, 118573)], [(750, 14866), (1000, 7567)], [151564, 152563, 149074, 149855], [(3, 1734, ((2150, 1), (2500, -2), (4750, 3), (8150, -2))), (3, 16939, ((1950, 1), (2650, -4), (4500, 7), (8150, -4)))], [], [], []), (4, 211, ([(10000, 52500), (5875, 5725151), (2125, 206026), (-2525, 5071326)], [(1000, 21730), (1125, 16612)], [101903, 104155, 100828, 92583], [], [], [], []), ([(10000, 52500), (5575, 3945156), (5600, 473348), (-6225, 3954624), (2150, 22412), (2650, 134472), (4750, 112060), (8150, 134472)], [(1000, 20153), (1125, 10704)], [148274, 149853, 144939, 146971], [(3, 22412, ((2150, 1), (2650, -3), (4750, 5), (8150, -3)))], [], [], [])))), ([(10000, 52500), (5750, 4168977), (-6375, 5111130), (1950, 14371), (2650, 114968), (4500, 100597), (8150, 114968)], [(1000, 15619), (1125, 9760)], [136154, 137591, 134830, 131426], [(3, 14371, ((1950, 1), (2650, -4), (4500, 7), (8150, -4)))], [], [], [])), (2, 41, (0, 300, (1, 89, (4, 211, ([(10000, 52500), (6000, 4831618), (-2500, 4077219), (5875, 939842), (2100, 247006)], [(1000, 33621)], [88384, 90207, 86391, 78667], [], [], [], []), ([(10000, 52500), (-6250, 4336528), (5625, 2358534), (5600, 2096995), (2150, 24232), (2500, 96928), (5000, 72696), (8150, 96928)], [(750, 9739), (1000, 16331)], [142573, 143806, 138528, 141668], [(3, 24232, ((2150, 1), (2500, -2), (5000, 3), (8150, -2)))], [], [], [])), (4, 211, ([(10000, 52500), (5875, 5725151), (2100, 104485), (2125, 124795), (-2525, 3513975)], [(1125, 40170), (1250, 11724)], [102170, 105377, 100218, 93163], [], [], [], []), ([(10000, 52500), (-6250, 728597), (5575, 4418094), (-6225, 3210103), (2150, 22469), (2650, 134814), (4750, 112345), (8150, 134814)], [(1000, 18952), (1125, 10842)], [148473, 150078, 145150, 147217], [(3, 22469, ((2150, 1), (2650, -3), (4750, 5), (8150, -3)))], [], [], []))), ([(10000, 52500), (5750, 4191627), (-6375, 5018389), (2150, 6568), (2650, 117224), (4750, 32840), (8150, 117224), (1950, 9727), (4500, 68089)], [(1000, 9301), (1125, 16680)], [135094, 136599, 133465, 130507], [(3, 6568, ((2150, 1), (2650, -3), (4750, 5), (8150, -3))), (3, 9727, ((1950, 1), (2650, -4), (4500, 7), (8150, -4)))], [], [], [])), (0, 300, (1, 89, ([(10000, 52500), (-6250, 456164), (5575, 4335551), (-6225, 3573053), (2150, 2201), (2500, 8804), (5000, 6603), (8150, 151524), (1950, 17840), (2650, 142720), (4500, 124880)], [], [150814, 151375, 148056, 149813], [(3, 2201, ((2150, 1), (2500, -2), (5000, 3), (8150, -2))), (3, 17840, ((1950, 1), (2650, -4), (4500, 7), (8150, -4)))], [], [], []), (4, 211, ([(10000, 52500), (5875, 5723489), (2100, 264348), (-2525, 1293816)], [(1125, 47847), (1250, 22586)], [102482, 106855, 99258, 94205], [], [], [], []), ([(10000, 52500), (5575, 3022215), (5600, 1406062), (-6225, 3941588), (2150, 22267), (2650, 133602), (4750, 111335), (8150, 133602)], [(1000, 11299), (1125, 18659)], [147453, 149195, 144162, 145991], [(3, 22267, ((2150, 1), (2650, -3), (4750, 5), (8150, -3)))], [], [], []))), ([(10000, 52500), (5750, 4181529), (-6375, 5134339), (2150, 3692), (2500, 14768), (5000, 11076), (8150, 110936), (1950, 12021), (2650, 96168), (4500, 84147)], [(1000, 14697), (1125, 3793)], [134891, 136033, 133122, 130756], [(3, 3692, ((2150, 1), (2500, -2), (5000, 3), (8150, -2))), (3, 12021, ((1950, 1), (2650, -4), (4500, 7), (8150, -4)))], [], [], [])))), (2, 27, (0, 300, (4, 211, ([(10000, 52500), (6000, 22833), (5875, 4960855), (2050, 81104), (2500, 324416), (5000, 243312), (8150, 324416)], [(1125, 75218), (1250, 27237)], [113487, 120106, 112268, 98266], [(3, 81104, ((2050, 1), (2500, -2), (5000, 3), (8150, -2)))], [], [], []), ([(10000, 52500), (5600, 4060995), (-6175, 2770046), (-6200, 1590457), (2050, 15694), (2650, 94164), (4750, 78470), (8150, 94164), (2500, 25162), (5350, 201296), (6500, 176134)], [(1125, 39505)], [147980, 150252, 145924, 144705], [(3, 15694, ((2050, 1), (2650, -3), (4750, 5), (8150, -3)))], [(2500, 5350, 6500, 1, 3, 25162)], [], [])), ([(10000, 52500), (5750, 4254581), (-6375, 5059272), (1950, 15609), (2650, 93654), (4750, 78045), (8150, 93654), (1200, 100), (2400, 200), (5500, 100), (7100, 200)], [(1125, 41943)], [134360, 136926, 132794, 128840], [(3, 15609, ((1950, 1), (2650, -3), (4750, 5), (8150, -3))), (1, 100, ((1200, 1), (2400, -1), (5500, 1), (7100, -1)))], [], [], [])), (2, 41, (0, 300, (4, 211, ([(10000, 52500), (5875, 5728553), (2100, 23935), (2125, 212745), (-2550, 2363280)], [(1250, 39210), (1375, 41455)], [103285, 108836, 101044, 93085], [], [], [], []), ([(10000, 52500), (5625, 675389), (5600, 3761226), (-6225, 4115774), (2150, 19691), (2650, 118146), (4750, 98455), (8150, 118146)], [(1125, 3636), (1250, 38826)], [146601, 149317, 143869, 143830], [(3, 19691, ((2150, 1), (2650, -3), (4750, 5), (8150, -3)))], [], [], [])), ([(10000, 52500), (5750, 4282072), (-6250, 877748), (-6375, 3997829), (1950, 9784), (2650, 58704), (4750, 48920), (8150, 107052), (2150, 8058), (2800, 48348), (5000, 40290)], [(1125, 9749), (1250, 32503)], [133076, 135817, 131028, 127866], [(3, 9784, ((1950, 1), (2650, -3), (4750, 5), (8150, -3))), (3, 8058, ((2150, 1), (2800, -3), (5000, 5), (8150, -3)))], [], [], [])), (0, 300, (4, 211, ([(10000, 52500), (5875, 5728553), (2100, 193288), (2125, 78636)], [(1250, 51215), (1375, 53267)], [103854, 111107, 100437, 94009], [], [], [], []), ([(10000, 52500), (5600, 4494371), (-6175, 3761446), (2150, 23119), (2800, 138714), (5000, 115595), (8150, 138714)], [(1125, 4795), (1250, 45240)], [144137, 147355, 140424, 141809], [(3, 23119, ((2150, 1), (2800, -3), (5000, 5), (8150, -3)))], [], [], [])), ([(10000, 52500), (5750, 4282500), (-6250, 870878), (-6375, 4004603), (1950, 9785), (2650, 58710), (4750, 48925), (8150, 106842), (2150, 8022), (2800, 48132), (5000, 40110)], [(1125, 7860), (1250, 33777)], [133102, 135863, 131059, 127863], [(3, 9785, ((1950, 1), (2650, -3), (4750, 5), (8150, -3))), (3, 8022, ((2150, 1), (2800, -3), (5000, 5), (8150, -3)))], [], [], []))))), ([(10000, 52500), (2500, 20955), (2250, 40478), (-6500, 3558023), (1875, 72363), (5650, 4740590)], [], [134084, 128508, 131021, 135623], [], [], [], [])))), ([(10000, 52500), (-6500, 1298954), (6125, 3996555), (-2875, 1212749), (-6625, 5248705), (1750, 6380), (2500, 38280), (4750, 31900), (8150, 38280)], [(1000, 3521), (1125, 10051)], [99943, 100783, 100023, 90467], [(3, 6380, ((1750, 1), (2500, -3), (4750, 5), (8150, -3)))], [], [], [])), (0, 311, (1, 81, (4, 190, (5, 190, ([(10000, 52500), (6250, 5884880), (-2250, 3484594), (1900, 292632)], [(750, 12225)], [63067, 64073, 63083, 44636], [], [], [], []), ([(10000, 52500), (2250, 17490), (-6500, 4819504), (1875, 59595), (5700, 4446611)], [], [134060, 132126, 134061, 132396], [], [], [], [])), ([(10000, 52500), (-6500, 338502), (5625, 4379536), (-6375, 3716395), (1950, 12238), (2400, 48952), (4750, 98560), (8150, 118272), (2150, 13593), (2650, 81558)], [], [141714, 142781, 138820, 140448], [(3, 6119, ((1950, 2), (2400, -4), (4750, 5), (8150, -3))), (3, 13593, ((2150, 1), (2650, -3), (4750, 5), (8150, -3)))], [], [], [])), (4, 190, (5, 190, ([(10000, 52500), (6000, 3036872), (6125, 2775386), (1925, 276481)], [(1250, 49471), (1375, 33212)], [87553, 94380, 87368, 69049], [], [], [], []), ([(10000, 52500), (2250, 21036), (-6500, 4751643), (1875, 57840), (5675, 4440948)], [(2000, 474)], [138564, 137087, 138247, 136823], [], [], [], [])), (5, 190, (2, 81, (0, 300, ([(10000, 52500), (-6125, 3440256), (5575, 3875798), (-6150, 1143080), (1950, 3978), (2650, 87294), (4750, 72745), (8150, 228852), (2050, 10571), (2675, 47186), (5350, 377488)], [(1125, 12359), (1250, 1489)], [151563, 152743, 150938, 147306], [(3, 3978, ((1950, 1), (2650, -3), (4750, 5), (8150, -3))), (3, 10571, ((2050, 1), (2650, -3), (4750, 5), (8150, -3))), (2675, 5350, 8150, 2, 3, 23593, 1)], [], [], []), ([(10000, 52500), (5750, 4291699), (-6250, 1441645), (-6375, 3311599), (1950, 9690), (2650, 58140), (5000, 100310), (8150, 120372), (2150, 10372), (2800, 62232)], [(1125, 6949), (1250, 11410)], [131084, 133265, 129037, 126790], [(3, 9690, ((1950, 1), (2650, -3), (5000, 5), (8150, -3))), (3, 10372, ((2150, 1), (2800, -3), (5000, 5), (8150, -3)))], [], [], [])), ([(10000, 52500), (2250, 10136), (-6500, 4780464), (5675, 905737), (5700, 3449398), (1950, 15698), (2400, 62792), (4750, 39245), (8150, 47094)], [], [134404, 137365, 132890, 131440], [(3, 7849, ((1950, 2), (2400, -4), (4750, 5), (8150, -3)))], [], [], [])), ([(10000, 52500), (2500, 23577), (2250, 38492), (-6500, 3501011), (1875, 63740), (5650, 3850625), (5675, 908163)], [(1750, 844)], [134451, 132342, 132115, 134518], [], [], [], [])))), ([(10000, 52500), (-6500, 1091808), (6125, 3937693), (-2875, 682701), (-6625, 5577126), (1750, 7921), (2500, 47526), (4750, 39605), (8150, 47526)], [(1000, 2196), (1125, 8658)], [100915, 101852, 100974, 91584], [(3, 7921, ((1750, 1), (2500, -3), (4750, 5), (8150, -3)))], [], [], []))))), (0, 290, (1, 162, (2, 68, (0, 269, ([(10000, 52500), (5250, 2540934), (5375, 2417500), (-5625, 2447350), (1850, 9624), (2300, 68488), (4750, 28872), (8150, 68488), (1450, 3749), (4000, 26243)], [(1250, 18296), (1375, 59779)], [182864, 188703, 181294, 179014], [(3, 9624, ((1850, 1), (2300, -2), (4750, 3), (8150, -2))), (3, 3749, ((1450, 1), (2300, -4), (4000, 7), (8150, -4)))], [], [], []), (1, 135, (4, 190, (5, 190, ([(10000, 52500), (5500, 5594433), (-2250, 3558112), (1900, 124862)], [(1250, 5028), (1375, 62311)], [151478, 156747, 151164, 143535], [], [], [], []), ([(10000, 52500), (5500, 4760185), (2100, 37681), (-6075, 3242709), (1750, 11014), (2400, 66084), (4500, 55070), (8150, 66084)], [(1750, 39668)], [158705, 160274, 157405, 156016], [(3, 11014, ((1750, 1), (2400, -3), (4500, 5), (8150, -3)))], [], [], [])), (2, 34, (0, 279, (1, 121, (4, 211, (5, 155, (2, 17, ([(10000, 52500), (5250, 395821), (5375, 4903578), (1450, 15659), (2100, 31318), (5500, 15659), (7100, 31318), (1950, 22438), (2400, 89752), (5000, 67314), (8150, 89752)], [(1000, 10849), (1125, 36498), (1250, 108647)], [170499, 179358, 169880, 161369], [(1, 15659, ((1450, 1), (2100, -1), (5500, 1), (7100, -1))), (3, 22438, ((1950, 1), (2400, -2), (5000, 3), (8150, -2)))], [], [], []), ([(10000, 52500), (5250, 991589), (5375, 4222033), (1850, 612), (2300, 2448), (4500, 1530), (8150, 132060), (2050, 43408), (2500, 173632), (4750, 108520)], [(1125, 52798), (1250, 55495)], [167790, 174460, 162997, 165197], [(3, 306, ((1850, 2), (2300, -4), (4500, 5), (8150, -3))), (3, 21704, ((2050, 2), (2500, -4), (4750, 5), (8150, -3)))], [], [], [])), ([(10000, 52500), (5375, 5051895), (-5850, 1471896), (1450, 6920), (2100, 13840), (5500, 6920), (7100, 13840), (1950, 26948), (2400, 107792), (4500, 67370), (8150, 80844)], [(1500, 71436)], [168900, 171361, 166692, 167340], [(1, 6920, ((1450, 1), (2100, -1), (5500, 1), (7100, -1))), (3, 13474, ((1950, 2), (2400, -4), (4500, 5), (8150, -3)))], [], [], [])), ([(10000, 52500), (5375, 4960774), (-5850, 2201327), (2050, 8320), (2500, 84636), (4750, 59317), (8150, 76316), (1450, 1223), (2200, 8414), (5500, 1223), (7100, 2446), (2150, 12839), (1375, 2611), (2250, 373)], [(1250, 83850)], [171134, 176516, 167655, 168559], [(3, 4160, ((2050, 2), (2500, -4), (4750, 5), (8150, -3))), (1, 1223, ((1450, 1), (2200, -1), (5500, 1), (7100, -1))), (3, 12839, ((2150, 1), (2500, -2), (4750, 3), (8150, -2))), (1375, 2200, 2250, 7, 1, 373, 1)], [], [], [])), ([(10000, 52500), (5375, 4993368), (-5850, 2341916), (1600, 2680), (2200, 10108), (5500, 5054), (7100, 10108), (1950, 14496), (2400, 57984), (4500, 36240), (8150, 43488), (1450, 2374)], [(1250, 109007)], [173985, 180918, 171047, 169518], [(1, 2680, ((1600, 1), (2200, -1), (5500, 1), (7100, -1))), (3, 7248, ((1950, 2), (2400, -4), (4500, 5), (8150, -3))), (1, 2374, ((1450, 1), (2200, -1), (5500, 1), (7100, -1)))], [], [], [])), (1, 121, (4, 211, (5, 155, ([(10000, 52500), (5600, 5144639), (1450, 2328), (2200, 4656), (5500, 2328), (7100, 4656), (1950, 54610), (2400, 218440), (5000, 163830), (8150, 218440)], [(1250, 112501)], [140947, 148336, 140997, 129102], [(1, 2328, ((1450, 1), (2200, -1), (5500, 1), (7100, -1))), (3, 54610, ((1950, 1), (2400, -2), (5000, 3), (8150, -2)))], [], [], []), (2, 17, (0, 284, ([(10000, 52500), (5375, 5053828), (-5950, 633411), (1450, 13085), (2100, 26170), (5500, 13085), (7100, 26170), (1950, 42264), (2400, 169056), (4500, 105660), (8150, 126792)], [(1500, 3735)], [161633, 154918, 160552, 166239], [(1, 13085, ((1450, 1), (2100, -1), (5500, 1), (7100, -1))), (3, 21132, ((1950, 2), (2400, -4), (4500, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (5500, 4396135), (5375, 517895), (-6050, 1809406), (1450, 11151), (2100, 22302), (7100, 22302), (1950, 37326), (2400, 149304), (4500, 93315), (8150, 111978)], [(1500, 3155)], [151235, 145398, 150341, 153869], [(1, 11151, ((1450, 1), (2100, -1), (5500, 1), (7100, -1))), (3, 18663, ((1950, 2), (2400, -4), (4500, 5), (8150, -3)))], [], [], [])), ([(10000, 52500), (5500, 3644074), (5375, 1285729), (-6050, 1751323), (1450, 4317), (2100, 8634), (7100, 8634), (1950, 37420), (2400, 149680), (4500, 93550), (8150, 112260)], [(1500, 33760)], [156983, 156412, 155264, 156543], [(1, 4317, ((1450, 1), (2100, -1), (5500, 1), (7100, -1))), (3, 18710, ((1950, 2), (2400, -4), (4500, 5), (8150, -3)))], [], [], []))), (5, 155, (2, 17, (0, 284, ([(10000, 52500), (5500, 4798706), (-5950, 3169763), (2150, 13658), (2500, 78080), (4750, 40974), (8150, 78080), (1600, 2931), (4250, 20517), (1375, 4039), (2300, 9232), (2400, 577)], [(1125, 26322), (1250, 54623)], [160298, 165278, 158373, 155463], [(3, 13658, ((2150, 1), (2500, -2), (4750, 3), (8150, -2))), (3, 2931, ((1600, 1), (2500, -4), (4250, 7), (8150, -4))), (1375, 2300, 2400, 7, 1, 577, 1)], [], [], []), (1, 114, ([(10000, 52500), (5525, 4428624), (-6075, 3880734), (2150, 11402), (2500, 45608), (4750, 126150), (8150, 45608), (1500, 3360), (2300, 7680), (2400, 480), (2600, 45972), (7100, 137916)], [(1125, 149), (1250, 33557), (1375, 30489)], [158681, 163044, 157842, 153096], [(3, 11402, ((2150, 1), (2500, -2), (4750, 3), (8150, -2))), (1500, 2300, 2400, 7, 1, 480, 1), (2600, 4750, 7100, 2, 3, 11493, -1)], [], [], []), ([(10000, 52500), (5550, 1544010), (5575, 3446994), (-6075, 2630702), (2150, 12246), (2650, 48984), (5000, 30615), (8150, 36738), (1500, 12866), (2400, 29408), (2500, 1838)], [(1125, 9666), (1250, 82536), (1375, 44288)], [152665, 160866, 150629, 143870], [(3, 6123, ((2150, 2), (2650, -4), (5000, 5), (8150, -3))), (1500, 2400, 2500, 7, 1, 1838, 1)], [], [], []))), ([(10000, 52500), (5500, 1595727), (5525, 2702547), (-6075, 3799626), (1950, 4704), (2650, 72810), (4750, 60675), (8150, 72810), (2150, 7431), (1450, 1568), (2300, 3584), (2400, 224), (2500, 28932), (5100, 115728), (6200, 202524)], [(1250, 7620), (1375, 55778)], [159011, 163598, 157841, 153601], [(3, 4704, ((1950, 1), (2650, -3), (4750, 5), (8150, -3))), (3, 7431, ((2150, 1), (2650, -3), (4750, 5), (8150, -3))), (1450, 2300, 2400, 7, 1, 224, 1), (2500, 5100, 6200, 1, 3, 14466, -1)], [], [], [])), (2, 17, (0, 284, ([(10000, 52500), (5500, 4961499), (-5950, 2776050), (1450, 12602), (2200, 30484), (7100, 65188), (1600, 2640), (2150, 17352), (2400, 52056), (4750, 26028)], [(1500, 49931)], [153036, 152733, 150295, 152667], [(1, 12602, ((1450, 1), (2200, -1), (5500, 1), (7100, -1))), (1, 2640, ((1600, 1), (2200, -1), (5500, 1), (7100, -1))), (3, 8676, ((2150, 2), (2400, -3), (4750, 3), (7100, -2)))], [], [], []), ([(10000, 52500), (5550, 4784089), (-6075, 3170759), (1450, 11621), (2200, 23242), (5500, 11621), (7100, 23242), (2150, 21228), (2650, 84912), (5000, 53070), (8150, 63684)], [(1500, 38443)], [146142, 144990, 142957, 146508], [(1, 11621, ((1450, 1), (2200, -1), (5500, 1), (7100, -1))), (3, 10614, ((2150, 2), (2650, -4), (5000, 5), (8150, -3)))], [], [], [])), ([(10000, 52500), (5550, 4775827), (-6075, 3290219), (2050, 19176), (2500, 76704), (4750, 47940), (8150, 57528), (1450, 9435), (2300, 18870), (5500, 9435), (7100, 18870)], [(1500, 48950)], [149294, 149622, 146905, 147763], [(3, 9588, ((2050, 2), (2500, -4), (4750, 5), (8150, -3))), (1, 9435, ((1450, 1), (2300, -1), (5500, 1), (7100, -1)))], [], [], [])))), (4, 211, (5, 155, ([(10000, 52500), (5500, 644341), (2125, 113969), (5525, 4934325), (1450, 9583), (2200, 19166), (7100, 19166)], [(1375, 19318), (1500, 165840)], [155250, 169438, 151991, 141745], [(1, 9583, ((1450, 1), (2200, -1), (5500, 1), (7100, -1)))], [], [], []), (2, 17, ([(10000, 52500), (5500, 864329), (5375, 4251821), (-6050, 530280), (1950, 14514), (2400, 58056), (4500, 36285), (8150, 128418), (2150, 28292), (2650, 113168), (5000, 70730)], [(1500, 94235)], [166521, 174257, 161696, 162190], [(3, 7257, ((1950, 2), (2400, -4), (4500, 5), (8150, -3))), (3, 14146, ((2150, 2), (2650, -4), (5000, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (5525, 639398), (5550, 4140731), (-6075, 3195558), (1950, 23164), (2400, 92656), (4500, 57910), (8150, 69492)], [(1500, 79182)], [155255, 160772, 153209, 149803], [(3, 11582, ((1950, 2), (2400, -4), (4500, 5), (8150, -3)))], [], [], []))), (5, 155, ([(10000, 52500), (5575, 4818754), (-6075, 3348047), (2150, 14938), (2650, 59752), (5000, 37345), (8150, 44814), (1450, 5824), (2300, 11648), (5500, 5824), (7100, 11648)], [(1375, 103910)], [151182, 158331, 148071, 144262], [(3, 7469, ((2150, 2), (2650, -4), (5000, 5), (8150, -3))), (1, 5824, ((1450, 1), (2300, -1), (5500, 1), (7100, -1)))], [], [], []), ([(10000, 52500), (5575, 4728609), (-6075, 3723714), (2050, 13508), (2500, 54032), (5000, 40524), (8150, 54032), (1450, 2029), (2300, 11778), (5500, 5889), (7100, 11778), (1600, 3860)], [(1500, 90512)], [151211, 156763, 148765, 145348], [(3, 13508, ((2050, 1), (2500, -2), (5000, 3), (8150, -2))), (1, 2029, ((1450, 1), (2300, -1), (5500, 1), (7100, -1))), (1, 3860, ((1600, 1), (2300, -1), (5500, 1), (7100, -1)))], [], [], []))))), (0, 279, (1, 121, (4, 211, ([(10000, 52500), (5250, 1265060), (5375, 3994039), (-5850, 41048), (1850, 15840), (2300, 63360), (4500, 39600), (8150, 47520), (2150, 29742), (2400, 89226), (4750, 44613), (7100, 59484)], [(1250, 78080), (1375, 17768)], [171418, 178053, 167528, 168849], [(3, 7920, ((1850, 2), (2300, -4), (4500, 5), (8150, -3))), (3, 14871, ((2150, 2), (2400, -3), (4750, 3), (7100, -2)))], [], [], []), ([(10000, 52500), (5375, 4921876), (-5850, 2031689), (2150, 28098), (2500, 112392), (4750, 84294), (7100, 112392)], [(1250, 22344), (1375, 51852)], [169600, 174846, 165119, 168975], [(3, 28098, ((2150, 1), (2500, -2), (4750, 3), (7100, -2)))], [], [], [])), ([(10000, 52500), (5375, 5000649), (-5850, 2329149), (1600, 2008), (2200, 4016), (5500, 2008), (7100, 4016), (1950, 15604), (2400, 62416), (4500, 39010), (8150, 46812)], [(1375, 16316), (1500, 91290)], [174148, 182636, 171050, 169159], [(1, 2008, ((1600, 1), (2200, -1), (5500, 1), (7100, -1))), (3, 7802, ((1950, 2), (2400, -4), (4500, 5), (8150, -3)))], [], [], [])), (1, 121, (4, 211, ([(10000, 52500), (5500, 254215), (5375, 4917865), (1950, 19936), (2400, 79744), (4500, 49840), (8150, 146874), (2150, 29022), (2650, 116088), (5000, 72555)], [(1250, 75575), (1375, 22154)], [165751, 172551, 161032, 162825], [(3, 9968, ((1950, 2), (2400, -4), (4500, 5), (8150, -3))), (3, 14511, ((2150, 2), (2650, -4), (5000, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (5550, 4049680), (5575, 620150), (-6075, 3469039), (2050, 4234), (2650, 104932), (4750, 21170), (8150, 25404), (2150, 19882), (5000, 59646), (7100, 79528)], [(1250, 32592), (1375, 29270)], [150737, 155054, 146634, 148468], [(3, 4234, ((2050, 1), (2650, -3), (4750, 5), (8150, -3))), (3, 19882, ((2150, 1), (2650, -2), (5000, 3), (7100, -2)))], [], [], [])), ([(10000, 52500), (5575, 4749471), (-6075, 3629451), (1950, 8014), (2400, 32056), (4500, 20035), (8150, 53502), (2150, 9820), (2650, 39280), (5000, 24550), (1600, 1055), (2300, 2110), (5500, 1055), (7100, 2110)], [(1375, 9041), (1500, 78127)], [151786, 158674, 148941, 145998], [(3, 4007, ((1950, 2), (2400, -4), (4500, 5), (8150, -3))), (3, 4910, ((2150, 2), (2650, -4), (5000, 5), (8150, -3))), (1, 1055, ((1600, 1), (2300, -1), (5500, 1), (7100, -1)))], [], [], []))))), ([(10000, 52500), (5575, 4672402), (-6075, 4124456), (1950, 12240), (2400, 48960), (4750, 36720), (8150, 48960)], [(1375, 16431), (1625, 65096)], [154551, 161959, 151803, 147355], [(3, 12240, ((1950, 1), (2400, -2), (4750, 3), (8150, -2)))], [], [], []))), (0, 269, ([(10000, 52500), (5250, 4056167), (5375, 1063895), (-5625, 1570158), (1850, 18558), (2300, 74232), (4500, 46395), (8150, 55674)], [(1375, 23018), (1500, 61539)], [183370, 191151, 181167, 180265], [(3, 9279, ((1850, 2), (2300, -4), (4500, 5), (8150, -3)))], [], [], []), (1, 135, (4, 190, ([(10000, 52500), (5500, 2024791), (5375, 2851363), (-6075, 2183047), (1600, 2881), (2300, 17286), (4500, 14405), (8150, 92088), (1950, 24934), (2400, 99736), (4750, 62335)], [(750, 13975), (1375, 21377), (2000, 26250)], [166637, 172579, 165278, 163186], [(3, 2881, ((1600, 1), (2300, -3), (4500, 5), (8150, -3))), (3, 12467, ((1950, 2), (2400, -4), (4750, 5), (8150, -3)))], [], [], []), (2, 101, (0, 279, (1, 114, ([(10000, 52500), (5375, 4951725), (-5850, 2345875), (1950, 23920), (2400, 95680), (4750, 59800), (8150, 71760)], [], [167865, 172084, 165131, 168029], [(3, 11960, ((1950, 2), (2400, -4), (4750, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (5375, 4978817), (-5850, 2309835), (1950, 21046), (2400, 84184), (4750, 52615), (8150, 63138)], [(1375, 39716), (1500, 23720)], [169975, 176149, 167284, 167989], [(3, 10523, ((1950, 2), (2400, -4), (4750, 5), (8150, -3)))], [], [], [])), (1, 121, (1, 114, (4, 216, ([(10000, 52500), (5500, 4975079), (2250, 14157), (-6075, 1845952), (1950, 32830), (2400, 131320), (4750, 82075), (8150, 98490)], [(750, 4489)], [153103, 157630, 151411, 150438], [(3, 16415, ((1950, 2), (2400, -4), (4750, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (5525, 4866178), (-6075, 3084744), (2150, 28923), (2500, 96410), (4500, 38564), (8150, 38564)], [], [150586, 154562, 146120, 151319], [(3, 9641, ((2150, 3), (2500, -5), (4500, 4), (8150, -2)))], [], [], [])), (4, 216, ([(10000, 52500), (5500, 3391990), (2250, 48491), (5525, 1679872), (-6075, 1714927), (1950, 23284), (2400, 93136), (4750, 58210), (8150, 69852)], [(1375, 29521), (1500, 24352)], [152768, 159182, 150217, 149217], [(3, 11642, ((1950, 2), (2400, -4), (4750, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (5550, 4849728), (-6075, 3278164), (2150, 25788), (2500, 85960), (4500, 34384), (8150, 34384)], [(1375, 32933), (1500, 8222)], [149728, 154797, 145618, 148456], [(3, 8596, ((2150, 3), (2500, -5), (4500, 4), (8150, -2)))], [], [], []))), ([(10000, 52500), (5550, 4832292), (-6075, 2927973), (1950, 5142), (2400, 20568), (4500, 12855), (8150, 77442), (2150, 20672), (2650, 82688), (5000, 51680)], [(1375, 32137), (1500, 40462), (1625, 13755)], [150931, 158146, 147571, 146312], [(3, 2571, ((1950, 2), (2400, -4), (4500, 5), (8150, -3))), (3, 10336, ((2150, 2), (2650, -4), (5000, 5), (8150, -3)))], [], [], []))), ([(10000, 52500), (5375, 5393243), (2125, 132740), (-6075, 687958)], [], [164166, 174404, 162451, 165840], [], [], [], []))), ([(10000, 52500), (2250, 26573), (1900, 7056), (2125, 30651), (5525, 5015266), (-6075, 2877902)], [(1750, 121420)], [157520, 169721, 153683, 150174], [], [], [], [])))), ([(10000, 52500), (2500, 7776), (2250, 46940), (5375, 5242878), (-6075, 1423229)], [(1625, 195239)], [179733, 200328, 170036, 167808], [], [], [], [])), (1, 162, (2, 68, (0, 311, (1, 135, (4, 190, (5, 190, ([(10000, 52500), (6000, 1071431), (6125, 4756801), (1925, 271938)], [(1375, 104074), (1500, 9468)], [85432, 94446, 85614, 63669], [], [], [], []), ([(10000, 52500), (-6500, 4493914), (2125, 35733), (5650, 463197), (5675, 3934531), (1750, 8629), (2400, 51774), (4500, 43145), (8150, 51774)], [(1750, 32764)], [139118, 140462, 138040, 134563], [(3, 8629, ((1750, 1), (2400, -3), (4500, 5), (8150, -3)))], [], [], [])), (2, 34, (0, 300, (1, 121, (4, 211, ([(10000, 52500), (5525, 4934192), (-6100, 1615269), (1950, 14832), (2400, 59328), (4500, 37080), (8150, 129786), (2150, 28430), (2650, 113720), (5000, 71075)], [(1250, 73211)], [152431, 157729, 148418, 148148], [(3, 7416, ((1950, 2), (2400, -4), (4500, 5), (8150, -3))), (3, 14215, ((2150, 2), (2650, -4), (5000, 5), (8150, -3)))], [], [], []), (5, 155, (2, 17, (0, 295, ([(10000, 52500), (-6125, 3508595), (5575, 1066630), (5600, 3334371), (-6100, 707129), (2150, 11201), (2500, 45273), (4750, 114891), (8150, 44804), (1500, 3283), (2400, 7504), (2600, 40644), (7100, 121932)], [(750, 1795), (1250, 21098), (1375, 41903)], [151931, 156385, 151166, 145536], [(3, 11201, ((2150, 1), (2500, -2), (4750, 3), (8150, -2))), (1500, 2400, 2500, 7, 1, 469, 1), (2600, 4750, 7100, 2, 3, 10161, -1)], [], [], []), ([(10000, 52500), (-6175, 2135897), (-6200, 2408585), (5700, 4370575), (1450, 497), (2300, 994), (5500, 70937), (7100, 994), (1950, 12071), (2650, 72426), (4750, 60355), (8150, 72426), (2500, 9185), (6800, 61635), (1375, 2660), (2400, 6080)], [(1125, 3256), (1250, 62429)], [140064, 144222, 139027, 133041], [(1, 497, ((1450, 1), (2300, -1), (5500, 1), (7100, -1))), (3, 12071, ((1950, 1), (2650, -3), (4750, 5), (8150, -3))), (1375, 2400, 2500, 7, 1, 380, 1)], [(2500, 5500, 6800, 1, 3, 8805)], [], [])), ([(10000, 52500), (5625, 492696), (5600, 3653295), (-6225, 4458548), (1950, 3427), (2650, 62892), (4750, 52410), (8150, 62892), (2150, 7055), (1450, 1211), (2300, 2768), (2400, 173), (2500, 29080), (5100, 116320), (6200, 203560)], [(1250, 7665), (1375, 49437)], [150758, 154937, 149861, 144615], [(3, 3427, ((1950, 1), (2650, -3), (4750, 5), (8150, -3))), (3, 7055, ((2150, 1), (2650, -3), (4750, 5), (8150, -3))), (1450, 2300, 2400, 7, 1, 173, 1), (2500, 5100, 6200, 1, 3, 14540, -1)], [], [], [])), (2, 17, ([(10000, 52500), (-6250, 3883257), (5625, 1605835), (5650, 2984050), (1450, 11952), (2200, 23904), (5500, 11952), (7100, 23904), (2150, 22636), (2650, 90544), (5000, 56590), (8150, 67908)], [(1500, 8986)], [134487, 130135, 131539, 136408], [(1, 11952, ((1450, 1), (2200, -1), (5500, 1), (7100, -1))), (3, 11318, ((2150, 2), (2650, -4), (5000, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (-6250, 4232126), (5650, 1411075), (5675, 3162725), (2050, 16400), (2500, 65600), (4750, 41000), (8150, 49200), (1450, 8179), (2300, 16358), (5500, 8179), (7100, 16358)], [(1500, 41251)], [138138, 138380, 136157, 135203], [(3, 8200, ((2050, 2), (2500, -4), (4750, 5), (8150, -3))), (1, 8179, ((1450, 1), (2300, -1), (5500, 1), (7100, -1)))], [], [], [])))), (4, 211, ([(10000, 52500), (5525, 362163), (5550, 4492068), (-6175, 2266338), (1950, 11100), (2400, 44400), (4500, 27750), (8150, 105468), (2150, 24056), (2650, 96224), (5000, 60140)], [(1375, 80992)], [152054, 158482, 148276, 146376], [(3, 5550, ((1950, 2), (2400, -4), (4500, 5), (8150, -3))), (3, 12028, ((2150, 2), (2650, -4), (5000, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (-6250, 4412895), (5650, 2125906), (5675, 2437161), (2050, 12030), (2500, 48200), (5000, 36090), (8150, 48120), (1450, 1443), (2300, 8806), (5500, 1443), (7100, 2886), (1750, 560), (2400, 1650), (1550, 2590)], [(1250, 75982), (1375, 4963)], [142711, 147918, 140605, 136000], [(3, 12030, ((2050, 1), (2500, -2), (5000, 3), (8150, -2))), (1, 1443, ((1450, 1), (2300, -1), (5500, 1), (7100, -1))), (1750, 2400, 2500, 7, 1, 80, 1), (1550, 2300, 2400, 7, 1, 370, 1)], [], [], []))), ([(10000, 52500), (5750, 4017092), (-6250, 936968), (-6375, 4288615), (2150, 5538), (2650, 62024), (5000, 16614), (8150, 134582), (1750, 4984), (4500, 34888), (2750, 24186), (5350, 193488)], [(1250, 14582), (1375, 41601)], [137082, 141343, 136568, 128909], [(3, 5538, ((2150, 1), (2650, -2), (5000, 3), (8150, -2))), (3, 4984, ((1750, 1), (2650, -4), (4500, 7), (8150, -4))), (2750, 5350, 8150, 2, 3, 12093, 1)], [], [], [])), (0, 300, (1, 121, (4, 211, ([(10000, 52500), (5500, 4940193), (-6125, 42031), (-6150, 1334255), (1950, 14198), (2400, 56792), (5000, 119474), (8150, 149048), (2150, 30752), (2650, 123008)], [(1250, 76284), (1375, 2427)], [152610, 157972, 148583, 148824], [(3, 14198, ((1950, 1), (2400, -2), (5000, 3), (8150, -2))), (3, 15376, ((2150, 2), (2650, -4), (5000, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (5600, 4507117), (-6200, 3784323), (2150, 21487), (2800, 124770), (5000, 106051), (8150, 124770), (2650, 2768), (7100, 2768)], [(1250, 13323), (1375, 45075)], [144989, 149149, 141525, 141711], [(3, 20795, ((2150, 1), (2800, -3), (5000, 5), (8150, -3))), (3, 692, ((2150, 1), (2650, -2), (5000, 3), (7100, -2)))], [], [], [])), ([(10000, 52500), (-6250, 4051714), (5650, 3790915), (5675, 828474), (1950, 6240), (2400, 28592), (4500, 15600), (8150, 54222), (2150, 11834), (2650, 47336), (5000, 29585), (1550, 1589), (2500, 227)], [(1375, 42419), (1500, 35896)], [142634, 148563, 139991, 136407], [(3, 3120, ((1950, 2), (2400, -4), (4500, 5), (8150, -3))), (3, 5917, ((2150, 2), (2650, -4), (5000, 5), (8150, -3))), (1550, 2400, 2500, 7, 1, 227, 1)], [], [], [])), ([(10000, 52500), (5750, 4303224), (-6250, 575798), (-6375, 4284774), (1950, 7613), (2650, 45678), (4750, 38065), (8150, 98832), (2150, 8859), (2800, 53154), (5000, 44295)], [(1250, 3793), (1375, 47902)], [133577, 137431, 131664, 127439], [(3, 7613, ((1950, 1), (2650, -3), (4750, 5), (8150, -3))), (3, 8859, ((2150, 1), (2800, -3), (5000, 5), (8150, -3)))], [], [], [])))), ([(10000, 52500), (-6500, 4619114), (5675, 3226330), (5700, 1168157), (1750, 1126), (2300, 4330), (5500, 2165), (7100, 4330), (1950, 6470), (2400, 25880), (4750, 33995), (8150, 43382), (1600, 1039), (2150, 5834), (2650, 23336)], [(1375, 36316), (1500, 22267), (1625, 26138)], [140650, 147353, 137994, 132663], [(1, 1126, ((1750, 1), (2300, -1), (5500, 1), (7100, -1))), (3, 6470, ((1950, 1), (2400, -2), (4750, 3), (8150, -2))), (1, 1039, ((1600, 1), (2300, -1), (5500, 1), (7100, -1))), (3, 2917, ((2150, 2), (2650, -4), (4750, 5), (8150, -3)))], [], [], [])), ([(10000, 52500), (-6500, 1725221), (6125, 4106121), (-2875, 1541244), (-6625, 4588290), (1750, 881), (2200, 3524), (4750, 2643), (8150, 23042), (2150, 6506), (2650, 26024), (5000, 16265)], [(1500, 19380), (1625, 6607)], [98593, 100799, 98153, 88490], [(3, 881, ((1750, 1), (2200, -2), (4750, 3), (8150, -2))), (3, 3253, ((2150, 2), (2650, -4), (5000, 5), (8150, -3)))], [], [], [])), (0, 311, (1, 135, (4, 190, ([(10000, 52500), (-6500, 3868702), (5625, 3336243), (5600, 1140107), (1600, 1750), (2300, 10500), (4500, 8750), (8150, 73344), (1950, 20948), (2400, 83792), (4750, 52370)], [(750, 6333), (1375, 20561), (1500, 6465), (3000, 11543)], [145022, 149612, 144020, 139796], [(3, 1750, ((1600, 1), (2300, -3), (4500, 5), (8150, -3))), (3, 10474, ((1950, 2), (2400, -4), (4750, 5), (8150, -3)))], [], [], []), (2, 101, (0, 300, (1, 121, (4, 211, ([(10000, 52500), (-6250, 3112073), (5600, 4715674), (1950, 30020), (2400, 120080), (4750, 75050), (8150, 90060)], [(750, 5372)], [144892, 148526, 143804, 140905], [(3, 15010, ((1950, 2), (2400, -4), (4750, 5), (8150, -3)))], [], [], []), ([(10000, 52500), (-6250, 4000835), (5650, 4362084), (5675, 230713), (2150, 24192), (2650, 96768), (5000, 60480), (8150, 72576)], [(1375, 18047)], [138472, 142724, 134786, 135676], [(3, 12096, ((2150, 2), (2650, -4), (5000, 5), (8150, -3)))], [], [], [])), ([(10000, 52500), (-6250, 3601355), (5625, 2983120), (5650, 1688041), (1950, 3096), (2400, 12384), (4500, 7740), (8150, 72372), (2150, 21028), (2650, 84112), (5000, 52570)], [(1375, 28706), (1500, 33899), (1625, 15916)], [142370, 148950, 139333, 137008], [(3, 1548, ((1950, 2), (2400, -4), (4500, 5), (8150, -3))), (3, 10514, ((2150, 2), (2650, -4), (5000, 5), (8150, -3)))], [], [], [])), ([(10000, 52500), (5750, 4365306), (-6500, 373713), (-6375, 4384067), (2150, 10280), (2650, 89768), (5000, 25700), (8150, 79488), (1950, 8108), (4750, 40540)], [(1375, 33589)], [132034, 136015, 129892, 126329], [(3, 5140, ((2150, 2), (2650, -4), (5000, 5), (8150, -3))), (3, 8108, ((1950, 1), (2650, -3), (4750, 5), (8150, -3)))], [], [], [])), ([(10000, 52500), (2250, 5816), (-6500, 4147108), (2125, 79114), (5700, 860902), (5725, 3778347)], [], [129499, 135781, 128470, 126124], [], [], [], []))), ([(10000, 52500), (2250, 17596), (-6500, 4783150), (5700, 1351034), (5725, 3066398), (1950, 7263), (2400, 29052), (4750, 21789), (8150, 29052)], [(1625, 50918), (1750, 34108)], [136210, 144102, 133597, 127955], [(3, 7263, ((1950, 1), (2400, -2), (4750, 3), (8150, -2)))], [], [], [])), ([(10000, 52500), (-6500, 1136830), (6125, 3976658), (-6625, 5478450), (1750, 2139), (2200, 8556), (4750, 6417), (8150, 39828), (2150, 10424), (2650, 41696), (5000, 26060)], [(1375, 9361), (1500, 24663), (1625, 5631)], [100917, 104262, 100043, 90936], [(3, 2139, ((1750, 1), (2200, -2), (4750, 3), (8150, -2))), (3, 5212, ((2150, 2), (2650, -4), (5000, 5), (8150, -3)))], [], [], []))), ([(10000, 52500), (5750, 3945814), (2500, 8918), (2250, 27373), (5875, 291766), (-6875, 4900863)], [(2000, 122732)], [130644, 142914, 125028, 118605], [], [], [], [])))))))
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
    require(t==Q('.87') and ds[3]==Q('.023') and eps==Q('.001835'))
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
    s4=Q('.334')
    q=s4/(1-2*D)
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
    tree(LATE,[0, 334, 0, 218, 0, 137],-1)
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
    eps=Q('.001835')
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
        return value+2*Q('.00183499')*a**3

    v=u[0]*Q('1.007')
    require(plus_sides(ds[0]*v**3,v)>eps)
    H=Q('.55')
    require(A>Q('.1959') and 3*(4*A*Q('.74'))**2>1)
    for i,v,r,u0,n0 in [(1,Q('.1717'),Q('.181'),Q('.402'),11),
                        (2,Q('.2489'),Q('.2518'),Q('.3369'),18)]:
        require(0<v<r<Q('.35')<H)
        require(u0**2+2*r*Q('.74')*u0+r*r<H*H)
        require(n0*A*u0**3>(1-A)*H**3)
        cost=n0*(r-v)**2*(2*r+v)/4
        value=plus_sides(ds[i]*r**3-cost,r)
        require(value>eps)
        print('Thin cap rank and lower trillionths',i+1,int(value*10**12))
    v=Q('.428')
    fourth=plus_sides(ds[3]*v**3,v)
    print('Fourth rank, lower trillionths',int(fourth*10**12))
    require(fourth>eps and v<u[3])
    def total(atoms,bounds,vol):
        K=vol-sum(Q(p,W)*(1 if r>0 else Q(-r,10000)**3) for r,p in atoms)
        return (1-(B if K>=0 else A))*K-Q(sum(bounds),W)

    # Subball radius, cap distance interval, ordered final-slot table.
    tests=[
        (3710, 0, 10, [(329, [(10000, 10023114), (12750, 4317438)], [-2164976, -845087, -845087]), (370, [(10000, 8842582), (13750, 5889421)], [-2365617, -925296, -925296]), (411, [(10000, 8540768), (13125, 2628609), (-3625, 20469347)], [-1071830, -419451, -588978]), (493, [(10000, 8166977), (12250, 1812213), (-4000, 19043224), (-2000, 104054)], [-599394, -234169, -476746]), (661, [(10000, 7233743), (11500, 1152474), (-4750, 15282171), (-2000, 6607204)], [-34647, -10671, -379491])]),
        (3713, 10, 20, [(329, [(10000, 10042174), (12750, 4310800)], [-2172768, -846328, -846328]), (370, [(10000, 8857811), (13625, 5839083)], [-2349919, -917020, -917020]), (411, [(10000, 8550448), (13125, 2616714), (-3625, 20191799)], [-1064588, -415981, -587078]), (493, [(10000, 8169864), (12250, 1808735), (-4000, 18808267)], [-592003, -226876, -474916]), (660, [(10000, 7233733), (11250, 1139558), (-4750, 15204765), (-2000, 5579430)], [-21199, -3888, -374188])]),
        (3713, 20, 30, [(329, [(10000, 10069179), (12750, 4304092)], [-2181253, -847555, -847555]), (411, [(10000, 8872312), (13125, 2585921)], [-739509, -275474, -508951]), (493, [(10000, 8172022), (12250, 1806464)], [-2625, 19843, -344659]), (660, [(10000, 7233830), (11250, 1139499)], [800250, 337478, -193095])]),
        (3720, 30, 40, [(328, [(10000, 10100733), (12750, 4299672)], [-2197057, -850941, -850941]), (410, [(10000, 8902902), (12750, 2509155)], [-722543, -264261, -497639]), (492, [(10000, 8184872), (12250, 1809473)], [-14727, 23496, -345997]), (659, [(10000, 7245549), (11250, 1146874)], [780646, 342256, -194632])]),
        (3720, 40, 50, [(328, [(10000, 10100733), (12750, 4299672)], [-2197057, -850941, -850941]), (410, [(10000, 8902902), (12750, 2509155)], [-726671, -260913, -494249]), (492, [(10000, 8184872), (12250, 1809473)], [-14727, 23496, -345997]), (659, [(10000, 7245549), (11250, 1146874)], [780646, 342256, -194632])]),
        (3730, 50, 60, [(327, [(10000, 10150905), (12750, 4287981)], [-2219874, -855456, -855456]), (409, [(10000, 8943030), (12750, 2478865)], [-737674, -259576, -494654]), (491, [(10000, 8196318), (12250, 1814344)], [-36128, 31509, -347412]), (657, [(10000, 7257243), (11250, 1151842)], [755584, 353808, -195712])]),
        (3730, 60, 70, [(327, [(10000, 10150905), (12750, 4287981)], [-2219874, -855456, -855456]), (409, [(10000, 8943030), (12750, 2478865)], [-743839, -252007, -494654]), (491, [(10000, 8196318), (12250, 1814344)], [-36128, 31509, -347412]), (657, [(10000, 7257243), (11250, 1151842)], [755584, 353808, -195712])]),
        (3730, 70, 80, [(327, [(10000, 10150905), (12750, 4287981)], [-2219874, -855456, -855456]), (409, [(10000, 8943030), (12750, 2478865)], [-747947, -252007, -494654]), (491, [(10000, 8196318), (12250, 1814344)], [-36128, 31509, -347412]), (657, [(10000, 7257243), (11250, 1151842)], [755584, 353808, -195712])]),
        (3742, 80, 85, [(326, [(10000, 10185127), (12750, 4279126)], [-2238246, -858595, -858595]), (407, [(10000, 8953300), (13000, 2527438)], [-783038, -264256, -508038]), (489, [(10000, 8217441), (12250, 1825022)], [-76398, 25156, -353241]), (655, [(10000, 7281280), (11250, 1160215)], [712847, 356994, -197822])]),
        (3742, 85, 90, [(326, [(10000, 10185127), (12750, 4279126)], [-2238246, -858595, -858595]), (407, [(10000, 8960840), (13000, 2518192)], [-784229, -261688, -507680]), (489, [(10000, 8217465), (12250, 1825014)], [-79049, 28044, -353243]), (655, [(10000, 7281280), (11250, 1160215)], [712847, 356994, -197822])]),
        (3740, 90, 100, [(326, [(10000, 10185127), (12750, 4279126)], [-2238246, -858595, -858595]), (407, [(10000, 8968119), (13000, 2509267)], [-787495, -259139, -507335]), (489, [(10000, 8217475), (12250, 1824955)], [-84310, 30936, -353237]), (656, [(10000, 7281280), (11250, 1160215)], [712847, 356994, -197822])]),
        (3750, 100, 110, [(325, [(10000, 10270285), (12750, 4248027)], [-2268141, -864523, -864523]), (488, [(10000, 9018185), (12000, 2100167)], [-614142, -184720, -433970]), (654, [(10000, 7293046), (11250, 1167901)], [686663, 377544, -199391])]),
        (3750, 110, 120, [(325, [(10000, 10270285), (12750, 4248027)], [-2268141, -864523, -864523]), (488, [(10000, 9018185), (12000, 2100167)], [-620474, -182439, -433970]), (654, [(10000, 7293046), (11250, 1167901)], [686663, 377544, -199391])]),
        (3750, 120, 130, [(325, [(10000, 10270285), (12750, 4248027)], [-2268141, -864523, -864523]), (488, [(10000, 9018185), (12000, 2100167)], [-626097, -172927, -433970]), (654, [(10000, 7293046), (11250, 1167901)], [686663, 377544, -199391])]),
        (3750, 130, 140, [(325, [(10000, 10270285), (12750, 4248027)], [-2268141, -864523, -864523]), (488, [(10000, 9018185), (12000, 2100167)], [-631016, -172927, -433970]), (654, [(10000, 7293046), (11250, 1167901)], [686663, 377544, -199391])]),
        (3750, 140, 150, [(325, [(10000, 10270285), (12750, 4248027)], [-2268141, -864523, -864523]), (488, [(10000, 9018185), (12000, 2100167)], [-637335, -172927, -433970]), (654, [(10000, 7293046), (11250, 1167901)], [686663, 377544, -199391])]),
        (3770, 150, 160, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-646563, -156054, -434735]), (650, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (3770, 160, 170, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-652846, -164087, -434735]), (650, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (3770, 170, 180, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-658520, -144091, -434735]), (650, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (3770, 180, 190, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-658520, -144091, -434735]), (650, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (3770, 190, 200, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-658520, -144091, -434735]), (650, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (3770, 200, 210, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-658520, -144091, -434735]), (650, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (3770, 210, 220, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-658520, -144091, -434735]), (650, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (3770, 220, 230, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-658520, -144091, -434735]), (650, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (3770, 230, 240, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-658520, -144091, -434735]), (650, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (3770, 240, 250, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-658520, -144091, -434735]), (650, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (3810, 250, 350, [(320, [(10000, 10571091), (12750, 4143049)], [-2389546, -888002, -888002]), (480, [(10000, 9136909), (11750, 2024514)], [-710811, -120629, -432432]), (644, [(10000, 7387434), (11250, 1209929)], [493317, 444320, -209038])]),
        (3857, 350, 450, [(318, [(10000, 10721897), (12750, 4085163)], [-2441762, -897634, -897634]), (477, [(10000, 9156204), (11750, 2037770)], [-779713, -100428, -439141]), (636, [(10000, 7421786), (11125, 1222024)], [388708, 477027, -214347])]),
        (3880, 450, 600, [(314, [(10000, 10915795), (12750, 3990989)], [-2499376, -910491, -910491]), (632, [(10000, 9197345), (10750, 1344127)], [-528691, 92906, -296949])]),
        (3930, 600, 750, [(310, [(10000, 11098840), (12250, 3740214)], [-2471466, -892042, -892042]), (624, [(10000, 9237164), (10750, 1378898)], [-636018, 128961, -305851])]),
        (4000, 750, 900, [(305, [(10000, 11262876), (12000, 3567870)], [-2466743, -887057, -887057]), (613, [(10000, 9287225), (10750, 1425567)], [-746495, 153248, -317897])]),
        (4100, 900, 1050, [(298, [(10000, 11404927), (12000, 3474067)], [-2483341, -895705, -895705]), (598, [(10000, 9356422), (10500, 1459375)], [-843729, 168855, -328344])]),
        (4190, 1050, 1250, [(291, [(10000, 11568918), (11500, 3186645)], [-2405987, -873353, -873353]), (585, [(10000, 9425162), (10500, 1514149)], [-943517, 191265, -343190])]),
        (4290, 1250, 1500, [(285, [(10000, 11723318), (11250, 2976412)], [-2349098, -864297, -864297]), (572, [(10000, 9493566), (10500, 1576188)], [-1051018, 212941, -359845])]),
        (4420, 1500, 1900, [(276, [(10000, 11646063), (11000, 2655868), (3250, 113333)], [-2152428, -816322, -816322]), (555, [(10000, 9580716), (10250, 1620296)], [-1147981, 221201, -374180])]),
        (4630, 1900, 2250, [(264, [(10000, 11201482), (10750, 2227465), (-4250, 2508110), (4250, 73364), (3750, 86429), (3250, 71327)], [-1845268, -717291, -717291]), (530, [(10000, 9705006), (10250, 1719413)], [-1276794, 143841, -402762])]),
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
        require(Q('.1717')<=169*unit)
        require(Q('.2489')<=245*unit)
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
            steps=[169,245]
        else:
            require(i>=245)
            steps=[125,169,245]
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
        require(lo*radius>=245000)
        checks+=n
        print('Cap radius, rectangles and lower bound in billionths',
              radius,n,int(best*10**9),flush=True)
    require(end==443)
    print("Ordered cap checks",leaves,checks)

    atoms=[(10000,3197750),(5500,13645),(5250,474304),(4750,31440),
           (4500,21428),(4250,14645),(4000,11235),(3750,8110),
           (3500,6587),(3250,4902),(3000,4012),(2750,3037),
           (2500,2388),(2250,1804),(-7850,5054826),(-5850,4413651)]
    bounds=[-104550,-104520,-103130,-101080,-37941]
    early=bounds[:3]+[-98790,-41000]
    T=C*ranks[-1]//1000
    require(T==t*C and atoms[0][0]==10000)
    require(all(0<r<=5500 or -10000*t<=r<0 for r,p in atoms[1:]))
    require(sum(p for r,p in atoms if r<0)<=W)
    boxes=0
    require(all(Q(w,1000)>=Q(z,1000)*r for w,r,z in zip([126,175],u[:2],[1007,1010])))
    require(Q('.249')>=Q('.2489') and Q('.1717')<Q('.175'))
    for s,bnd in zip([126, 175, 249, 334],bounds[:4]):
        boxes+=region(540,0,0,s,atoms,bnd,0,T=T)
    boxes+=region(540,0,0,428,atoms,early[3],0,T=T)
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
    lift=Q('1.176448')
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
    ceiling=Q(14122,14123)
    require(1/(1+beta)<=ceiling)
    print(json.dumps({"interval":["4000/4671",str(ceiling)]}))


if __name__ == "__main__":
    packing()
