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
    for a,b,c,m,who,weight,sign in ds:
        g=[0]*12
        center=[0]*3
        if c==0:
            val,dx,dy=cross_data(x0,x1,y0,y1,x,y,a,b,True)
            coeff=-3*sign
            center=[coeff*d for d in val]
            for j,(u,v) in enumerate(dx+dy):
                g[2*j:2*j+2]=[min(coeff*u,coeff*v),max(coeff*u,coeff*v)]
        for rr,j in (((a,m),(b,-8),(c,8-m)) if c else ((m,1),)):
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
        b'LRx4!F+o`-Q(1Y1aKr|W-e3TK|Ns5s6{l^!cbqyENI(x{>g}7X`@OmETTPJ7Z=Z8*)_c1%6ldJ$r<1PFy_3&lJFU6v!tZeC1t=&1Zgxx9+;#7IYLmO3-oCs#SI1(;w_~rMSEiU7UEbQx;k{vbwrbaHa>{SJC>?hVddIbcR_V$sn^nz0*HsNL6cL`IUiV6;w)W}D8>@T0?|MAz+#RqvD@_GastoIGs&?MpvF~qLUgs3SUq;&wl=J`qwg*Rc2DAXkD4+lXM*D4<w%b)pLm2>RMOL)!qy&PkFem|~*}2PHo6nLw=m0$cp;V%Q_W92@+#Oxe+!P*#bQ%B?;-e~>Ji1YDt-xD8T`jVvO%B^efPEP4ZTE50?9p>qu9>g`s(pjqiUL3YNgx0u6azp28Ud;)m!oza4yull3et@Y015*T08-ch0aO4012MghPGlJXG|&|l3Q#*>I?+@B015yA4FCWDearwT008Q$fNSpDfVKc=000000000szzP5W0HpvLG~T@24?qTO)3x07rn$@&^w1Qb02C?YGywN!R5tsMb_D<m00001UZ@%X02ELF07YzHcPjPk-oe#i8UnugW8U`Xd)?>&ceign>8-Q?uI${~VD|L&Z*0>qQX1B5T8jZ)@ZIT?ySFs0-Q5@?usZE`8WeB7;<P$_K8U&Xf!ppI-M!<{K|m$0>?o}V*S9_6&nEYGcIRsC?(XD$J?jjb0qas^05Qux*>^WmyJP5kwe3^^L028FzL~^RY@lmw(4Y)T>8C(w0MIRjhnoekHC5TyREZQxKmY(JsT81qvt*iRphTdSfHD99HZlPqf+(N~NKrP`2?B_X02aU%Ky{$I007V%Z5j%o6i`qCg#Zew01^U$t7gVhifxrZ+XFyoG-wR~00xNw8(=g8KmY)ZW{nh}tr`FT7Qg@lRH$N1+QlkBswH6+t$-%Q25bNTkRU*{g-{i?kwseuDrgM=C;$LdK%h_n000000)arGKmY(J0028;LCR}uK*%bz00!6q00FYoSxps&VAD%#P-{zV7TTa14QLr6*wh6HuxTkKt7f#C2HDuaB<-nDs|{NK000^Q03wrRTWn=VMwBQ300e+20YCr&KmY&%Q&~#p?YRqWZQN>5yKdm_G}4=DTMV{YgKa7WQJ63y0003iO*+5>S`;J&Hq_8q4P48&1VEqw1prk5t+17~DV@gKTBeN}6j(w{Bq1OWQh8Go'
        b'2{ejonl#ZhPttg%k)VW<i4tm_WTu9I2|ZF$Aq3H&r5>X|nv$l9MAHBffE6_;h@wUahoopE2ppT<`rPX*l@?Ie+%Ywr)pSVP1E+kt)r<xkWXoZ_1&g#Lk@I+7u}P?#H#NGJW}+roL|ALk&9*a3zdl@Kl59)rm|!qnv@(hq!5J1d^vkLNOI<>p{&|&?Xw8;PRFq<wGR1299VLhRM*K`|;V`YY^K5@fv&6`@Z|e*?W`09|NPV&a?!&@xNh(0>m_|Y@#PGpCUAMDA(&$uw;#AO#LJLJ5BI!buC<OnQ(ti@4l5tbF@+~r9y18-&w#kxA7Gq47Rx%<~i8Q9!lu8CnNTe+iX2wefFxgv0s!b(A+RAM(i6B<g#Wv8`v1Wpjm6BN|+eX$l6&jeSWVA*mT8%B5<*TF`2=47-#t6(`&wk5Zw8f;2v}|nC^A5A7bj`@<(q@Tfnruai*(}O7BPb-+!@0`QSuU$|Q;6w&)09#y*KyXhMYgd>&RdeosM{jIVJjB)+U1tc9F#ws94u0WX1(n9$7Y}7ohoIt)r(Zw2r{OU!A#NwSrXNI+06*8GP7&DZd-G^NF=H)lW3z<%GNfbO*Rb(Xsk%KElVm8l^ZRK>$?q&BBmJ-kw#+P?$N2G1ypFsvdv0SMUz<3Vu;3O)TXu!xm{_Z4p$LFQd=h2$t{tl%!v_`K}o2pELH#Ky=|`}Z9s;^mbOiz)M_+sjT$OVYBXb6G;2Ua5mbak0YWJ2l<l8m!4LPW%yQZ-qWd=%-YngvY@l??rcu^APX2i5U(=jRJ%hBBQ;k<bQi&+bRGSQx>;1@J?u2VBSrXVDu%}wER&}gWY0%=K;|3JcpC{*S9+Rp=r{}a?=+xhQ#o^_adN@M}kzfhtyN-_*hSummUqjMF6x2spC3l>td1}4fZkIW^n<%1bkkV3>1=A!b>jctfm@k`~$nSC0JJDu|O|Vh{LcwSd<GDTL3g=+J^N>Q=#>+_(0{3>S(z&y^jVerpnn0?EwyZkCIyS<T+L;?t8Y3pyig#>ta*m1<#A}H3iRc!D^e}cu6cNF&58K3?kkZvq{9#XfC)cl-t)efQEvDSf^Mv=@3TEEf)-ozRus-tf;<2=tT1Z`;O<-nhxEtCEF+@fZMrHF#ir7%t8%VaO(*>YRN&(%Fhy@)gy*fl4@z{_k6{=`hU=|6Y*|M4%BE}<XHEUwlR@s>;11rya%!^u<ppvOkrcz{*'
        b'N)bjx=m0c|e2~(V(9}qaMLoA^Sx%Xa(-_hTli5`aLX7~Q)cX8{JpwURBS^FbG=(gFV9XzzFci!S292uO6I)ubt&O&g^4Yd@!ip6g*yz@UZK+HW*ix8P8x$3=YSC!fnzUL?7Hp{2jijiyE%vQ-W=1hFOx2{Qjf*CMEuz{iQ5u1$XwkNd6-J;Sm7ro&m?B~l{K_ksJW8gO3IPXfAp|s_Nm!$53|2OiV%4phko`%LXj%$Ih!f^lK@wGCX=7U^Qf!!MExvaW$c!L;vZVc_zwPia#1V@mR1@Wa`%Guo^<<eA3W){%U)QbCN;Ie5jKlAEVY4y7N;biu=Jj$Ib2w~1YcE>9?H=q>%4sxHA53HdfeEE3K3GyuI~zImqKXwkNfZ$k=Up4MOSCaW)>*O{!@MdElI~-ZX-ShaDMT6e;i<oep2n@{&x;0Snk-{gMx2zH5;`VJT-pspx$)?Unri992e6ryhA%<7qZ%f3X3R~cHVTTt1Vx(@Hkuvm``)oG;R+;Ou&KfdUGG81LekHInp#jqrp;w(_Ex(@ZBe5sGGi^49_)h$MrtVtzk43eBqD@6+&q#dvaGZ;if!zE$B~t`$Fp%2Lne(ZEd&-tI^{Kdy6xhIqgy3pQ%uwb(W*>oLr=tHW>S!G?42Zcy}Z6an2m=@WWkqv_2K!W6W6XTyK9nrA103w6g?sxUfsR8wiMEy1+;7}ETV%GccMQZ&+Feluyl11`s|7Md*OgIG?ctc3eeQ<{n+62j8E=FFnz)31xlq(*$Mzk1!+-qEG10Ure>yTW|pBQ9bwinEtpj+Wn(K2vD(G0osnInEs5HS?Ip6SY!)`DDmJWGp_Q^#DO8o2q=Lv;sMuTBbrK0c(O0k<FPTH{adkMcHS!nlU@ytQe&Z6c3_?Ya_d>*qKZ#Sb#}~a4u$hO2(0IK#KT__DF*77mhLhw2({?^V%o08)z2GTgq2(qAX6vD-QOw=UR@JksMoIkZHsowp5-lUgY~c0-lZbHag%K)H6jD*CRyCwFtr<d4G%Y0|RZix$NgAeYSlYB~5}7PQQvBEmf`O#wK*K9U^gfwCpR0FI)ua%5vNnSm6-9#F<q}zs%W^du_j>lO|6S0j2@`+uaMV#KG@4L=L=|Tx3liDm@3!nZ6B1EaB`qR|ic2Y5e4HU>%OXueMPfDlu18nLc*bPi+*2zX^yL(4DVW77wiPY0<;Awrk9qM|k@KCTG>uvE'
        b'XT<Zal+#uBWP&?KowbL*xYWI3P^N)C&SEM?l_`s%KEl6X^j>KcNT9&Y*$ptz7pyQ(k&p_MYR0T0+OK)o-JO+A!F0PfH%S|^e6fy$?Xzbsn5JU0O>9dfk9pM%?C$lRBWw{4qb4FIN@^fvL7im?qKGL9N?&_(pB39qZusQ1s2V9<cR@&@Ah1zu3c}u;|J16(N#EXK@k&%=)NjYTnGaHCCSqj`05fEip@?*;ri6tV<5=-L;o;SsKAw={(~c$~#b`^rh>I+!$!emTf7Bn$c@~)>+CKf`#SoQCSAfeS^3`>g5hBCApotFXP)I9Qp%Rh%^T(SNqW`&_5+O=jlFTiplC3f^OAN6I3MAK?qz1HerBC5<MkM$A_TJh2J5BLjHTBx)vc)YUSTt>@qb0Lqv6Y*nwf?x~&taVb{Pkzy|A)>WeRjjyCWJ;HxoRp3uRx*v?$<&|5J&4jC3uz@LejroMasTE>&j)OR*hoWrY!t-44^S*^63zMotKs><t=ExEx9D4R2pF+V-~)pwaA)U#-vyA&DPee32mvejM|gqw@WBcmawv_Qew#3(=n@Jvo@m$lABD-u$D|?X%gH1wapb97Rjv<QD#Mh75G*6?zEOP1Z`jKw<$DR5vu(6OEHN+wl?4U|8?rEuoQ$PFT;jN(MXbov1V!u5|+a?YG#ny7Ll}yB}z5F4%>9fG|{mJO36a~II9Juqg%_7vnVu}ucp_YT2J#o?H*Yo%G$zAR>YaKlt`4)X(>@_A#A2iGO<c&Xa1dq8b}f?7>g8%MvWOL)s3-PHjRijO^P;%+eM|8(P%`7qQMe>J-G_X`_5>klqIWIy5!Aee~##u6k8=5LS!Ri#)6VVV7_<!_gYc0h|ozGh)9MLDM*rLqb7oyL5Z4{V9lCE2qcn743R`_1VmC=BB-{-8ZAY&8%1Lq8mQT-*2tN%m^Pw{5JpVV2FBk~-4M)SZ5tJe#W()_@0IV9UT!Jc=>6waeqS5TWQ}4>C{WN8l`<T2^BwA1N%;mL_>QfCmj{UNnaFUF1A-1{PrQdZrvT_J1+Y1ROh<Giv!`1aQA1M0T)Bubyxlh5yNsF`n1?{n&^jEFlrzNy)VTY2^OdBb#?#o*Bn44XOsyIK(=F=mq}fAc?yb^Ms7f$`kV}$%9H~OYEK3nw=UaUC3{Qkjg$qv&b>~L%@jE(+w=W6K&R~5NzS{H2JsUDp3n)oB(`IR{Dn%)oW>R2L'
        b'7>GorShP|?RSb<34FnX2c3!B~H|yKHh$Tu|Oq}aRq9FIoRxB1pK}AwQ!om*o5KxTU&YodK|1h01Q=tlOg;5i?JZy9cWjSGTwPfS16h)9hKmnR*Xv`UW_vdFuB^W3ODX|Y-<~u1CC{|P_zrOg&+t?4KMp}xrvn-}IWNb;LHc^PFBkzp2-Rb!cdkqIjK0*kDNGEL;Hqos{a_pIENRTO5>$;-Fu>5z&ri(H!Zi>PtQy*sOM7E_2Yz&DpCdTtu6Iv~V#bscB7ZF<}w3}+xG;fmXXsn@P-g88Ws5K!?kz$Gsh>J*84Oq{U9W`prSWQ-Kl-R7_kU1MDHE+MaJW*n08AgTcFqqC+WZ#%(?EotxtB+;wZ~|$z0Y3=)3z8~okQ+*f3nYmmRFz^Hux+HasEbr(Ak8YhP^J_LZ8?@=gcC&0sbap2OOPPYr=&Eu34jOE8{2Jz%xQ&Wgp6BSgD^9)DTWz=6K^tcP(&KmWolT`%Qc2rWofD?QG;N?FGHnT7FZyX&5c>6Hm1!}QpzJSP2F8KmSW0SEX_orOp!A+Z52flbm^@VA}Tfvq?_NLdWAJxEmV|NdmU`WGK^YAl4_K*1QgQ+Nr*%m#@<&lYBt|Xa|<RcWno)3Qblab`0bl?D-wkk5WV&9cXu}A#zl)fN*G#2k%FVDTs*>>G+=b?GV__s*{giFqk<8aon03)vkgTcECm2TWLp}xx2|Eqw00A41Pku@9M6v31=6~Tp`fKY98#GnjV4x5-tGw-&Kprx5SXIdMWWX2%jxemW|*>SOjJabA1{7*-o~_1NY;}U-*)IqT0TEL*-bmj7)%`o9X#H{4r}+l6J2KX9064EI_l1*(1q&ewJunqA|nV4j8GH?R!wUu-JUw<7=oQ!iCLuG8dDUSMowNQuI|{k*JcvuHg(S~OnD)c=Iu{8LpTR{Y%NM0mV?o_Sd(I!!E6JhX_6KjPPvjEOybWfRuZU-5$`p7%@c9vX`D-L&B$+8PNy!oY{4Cpj3H4-EU6l+R9q}BG`LpF26xrX+02-X77B{8XXCeGvQnsoNtni;x|>bsdgZchsk3m<#t4d$#sHLd=UQlvhM|)5<*=Zrq(o3yC@NzBfl@*U(J!0LPSbe>*15eya!8`bR5PoiIkeHDao*FIZ6<Gdy-POJWePbPNeaPWK`59w$xgU$dY;<U;WxOH?KG1X(9^k_RLxSE>wTO!ypUNAmwL@wmZE5a'
        b'DVadMWH8!pEEPAQX@MfZZqsvh>D@bB9+}5^hX`w#F0&Zzbo6NU%d2P>(B8V)v$vR9Ad`V?j*#$hV@~lMJ&e48vA0;{-yqMKy*8F;HssWyMbZrQX0q(uz2?p?w)fU=m~58nNH}WVa+^c8iM?e_YnKf&?M70wFzMM86gYZxVr}U&JLWmnlw`(s;gr%9GQ7B;=WjZ@C!FJg!_zl1ZtJ~bTTID8du7lm<>nqMN??od%ZooEk3z(urF4fu>F{iAwZtDMSe$Wtth|Fub|c-k!9;xVNr`)7=I&F)5(QC0ufh%OPraQZ^JKkaY^on1X-Y_h3LSPb7BexW=+7Fp#LCZcaB;JPsQJC5fa!{ES2ovM*HTmvP-22HjNRS^5KhY~qMEggMWM_K2rMMx2J52T=*iKedKN}wE7dD0_TlxrIB?0UCdD*MA3Kxg(;bcJ(Wqt`3TQ}^Q*9|ETGq%^;&W}!Ij<`g)fKU3nl{lEqhX<1NxBPdgGCZ-#?oR7a<v+_E`)7tmW@~-tgI_BwK7^QS+y8bZK<^hV68;3QB7G4RWX)S4wzfHCLvukrtB?iMN74S+RX?WY<RZEjh>37&}d7@Xi`b4fuR~yp%|)UVjE!VOKcomKuoxhG%1M)VG1UxJ(qOnE=rn<M>}BJnT2fKY!C&21Xu^JJJB^BbER|@aWODwyAvg7^3#pPSx;=<LDH=?GEg-kCh@P<4!gU9pz^H5cOK($ipJhj&F#E+Q#}0MI<Re&)^Su}v5Z4lgF7HLD2c6VtcXx~1f@+ew>E{fi1KH7H5`^EYb?i`$ueGwq|4IXva?bOnQ0`{rlyEAQ%jd%$ZR?Bgd8G5M6fMsN|b?3p4c~N-!9Q=*z-|amP#!ICZ#57qcdivnn{SMvt<#KCP|=}N>TYHVkHVHX_ma(k%WYyUh~~|b8ym32G2Vj4EJrpy&GrI#@i$!b;?!>*;@*x3PA!TN*AO$1}E}B^gZ(fiPL#aB*>%`Sb(4sq&Dj23$EVUh>F6PNn0scaRA+e5`JuTqvsi<4v&G^L^@$xRvReHtjg4urZKUKvTCDLTG+P6(X<-at+HsS+KigAZHyF@v`pSv+f1x%pxAp@HjUG%ng#GkVnB~h+1`QB``qy)Fc5k(^B5##o6W~$&a>Dv%oJj<rlwW|o|H5|HAJ*&2U3(YB!twK+7g+S`QvjA&K6A5Q)sm<flYGjblq&P8E|D=Ri)-t!q6?U'
        b'W@^M)lx(9UlG$mp6D3M1q|${+vl&WhLX@&wYtvkrlLFQ%Swj?NtjyHSv}1XznP#`ec4Jf`hKZqrG@zO(Ce!C_brj{RrA$y|q9Y+Q6r`I>j&8~Vpfs8&HmJ>6EVRLxp#v6Jkx{6vjkHgbjifUI4E*ltDuAdY5uj;WgBxPi8nkO|iyKyr3uPA6qS*uP_0(6aiYOWR-T4l(trjX`jj5E9vlPoiD5?c)C>s<76xEVYqev9R2Bs)6O{S%>TQ)Uhqiu@OqN7_F+QhU)66<$Jt~ccH^INd(xq@O~;X2EKS7pa2uqud%hyG`>_3n8l*-@s2iqR5HJ=bQSw%JW;W@MPbl(NjrPVUQCwvftOAt`N9YR0yWMFzdsAwX#~P^B#eA}U>lQObr`w#q9@D6N>h?a+e~X#q51U!8yzCL$D>fvsq)TW=_|TIQtI6G^X&l*TgKZApT!b=tC0X)y>WfNf&XSWH^@t<r{4Qcz;ZnEBlr)wF0WjBHTSBw<R!QCfkX*xPNnVzIW-s-spkR<cH>rD`@Mjavk^QzeN?fE_3miYi1t-#?uAl%im=9GmYnb=3|qO=--Pi%hgKjBJTp?;C@&-q()p?Z-5w6hp9KN?b}bb@Le8A|4d>u_n^$vUSTRRh;R>OCZYZmYHeBb++z;?BSR-H5qT6q8@1+8q}hu-HjB?#1d0xrjn+kdbK+kG)56kGzl|NiBf<GrkWs#3RQ$S>`+G$77;vmB*i=i({{!v+OMAWSY;F2Wx%DClw8}jE}X-Cu*V*Aa?GZ|TV^$Fn50=PUfGtC2;w!N6KIJnBw`|j##HU0HZyW=q^)xfji{>uOC|BnQKE(#X_H!`YPB-~wKCfpl`@|*kys!o4-y&&K;lQ=nmyls97Kr{DunUV<<Wtem?#Sf#VB`X7&Vf#cbmH2;Z=(arupuvwoC=0nI((9ov$qg3FKrbtb<0*`lREdvhyajtP@RL5%cr!B{7;sXq00_!pb8|vt-0;-K(N#Y>ka&n<GpisVR*%qQ=4@6{4ciSfdu$v8+~ziZzI`5fv?M1!GaRtZG)-5w)zI@6WZmR!Xs|4MH&`3V_G%%~<(>xxqyKMjFi+vMD1QV{IBs;%wC{$Q0A*#0N>F57g;DR_Q`p1){}cM%qn{rKCocJ`!LbnZ(_UTN+d?tkD<((@BgG+~g;mp=hA8W@-kFMXsDuo%mn_ac!uID#@{C1PVo36bYLZg0?9v'
        b'+E^4xv!pcyL`8`luI|O8%qMFB5`!e2wb*D)64E6D6rD7K6xV2t3hyqN&PLafRYhYF7U*20n#HvnT<tdQ5<?JUDK6?Rk|TEHskC5{BUq%{Es(fnIk#w-$Wl^s649e+OAt*qqikZ@h}x_gv1?JLqA7?wyOUxwr3zN5S{ttN=43EJQ$-}iXdyyjlvBCgkx0=>UfWMROm3Uh%#`wCkt|Uf29(nQ8ui<OV8+Rapr%IN4X*8o83SyDVw%ZTFq9J#uMj2*rC_A&v1~I~nj~5pfFDMrfM{5S8U<R+)Yz8N+On8SVOg<Rip){AttQx^vRi5uTL{`VqP7j8Z9=MzwKmwMVNBSp)lFE9m8^|un-vz-RM|=N(u(s$UaXa|7Re)JCev!B#cYYRwnW)WZ8@4m0+dpgl%e!wsfdQ#de>`a$fDSxHkCyn1X5!TlkqxcfqW{(gy6tgGF4c_V{Juaej4W5u}c@DK-PiN9ow3FvC$0-v3YJ0wHl=v2+UcOmXj1iButcA(IpU}9*<8_)O#5SVoH(}X(2S0nMGXJB-bt=rjHPU=?<4oG*jCm(YA?7WRa1I=H}PBO61vF86*=MRcvjsS~C@})Y~YmC<;7T<(HvWgi@LYln~LrXH7JjGc9~v+BI0wQMNS|<&RjlOJ7d=KF&({t&~gNpdBKh8|~btjS2xkA)y^R6f;V*R#8~I@6X3)>&@ByKH+F6`}1gcAWRrAQl$#xU_Y5pyczb-LVkmg%n}6+BMX;XB+O$HnI^_Gkc>9WWN9V_w(GQH(nJv{MI<o-%!2fDJuN1SQe#^e%-XNFkz+wdwvBBpF%r#J#?^GoB&@f6dtPM7Y_9isBsKBE)Rr`0)nu&}(YDP)5-E*9B-UA4u-L0&TT;E^F49)WXv~(`iW#V8YBg-Fty<Ego@I6h)hOB}b*qU{u^>sbl~&da3j#$J1xZ8^9W-60YUi8D4qIW#m~tIaAzN%Jg+VDQlhTMehDoM`A`4oA+AUy|+gc5QZE6B$_ii;7Oi;>cA@0Dckz+n=(}*C28Z|6^B%vW2N<;Jc?fUuK2GL^@5S0<JQEXZ@wxx|^RTLzcwn&Y!Xxj=UTQ($S(yLghF%rnyu%J_6TUOajYa}g#s<u^D)vy-Pw#7C!v>24x43jeoV3AUSB`;vnNyqPWn;45mwTo+EHZ58b*)(hMH#RYjYjrS|)AsJkHHyA2QC2c2jAqg(&5dbMmKvK;'
        b'ZHs9`Vu(_)u$dy;6|9x26*h{slVJt4TTN-E0?Z^pkkbl}irSKhj@v|=PMx+XHVs8ddRP0J^8GgDqeNAjV^VEPGKA5FlVp;#n%IkCD`K^gEp20HsM$c)$Hljmd5d0F{uc0xlNK?tw4|q&+^$;cL79qbQIuB3pw!u<)N8vp+jym=go;X7Rv21Lnxk)bSu8|USfu9csI?nd(v?LJWlf}SlRC*VLe^!iQUn@OipHfjjY@44EW<L>K~xuv7^OWLKXy<ky*ZgIW-BtGHAj~0vKuo}ZH!qf&0M2tQ&SNlsvpO3?Y26~K_!CPireJZHEJ!gyz1HpYD{S)r@MwE+gF>iqb#NaNU{Q94(`{NHY&A>O^qd_)-}!8WZ2P~R*h)YMU5g`0*b>tm}HHpt+y&JS4|Zauw>im&CVp#-gUL_brrCzkgQ1B*tRyQjHVTN$t-P%%t}PrGHpi5w#KT&ma=RXBF#aRYFY{+P-sUxPy%T*uDvl8uQsDb%*ct2Ugt%)1yXKs8ycO)Q0W~nO(F*s*K-jUn|4^6G8AlRl%PQoG}ZI9bsp_}ksfoQpoFPmTS&`B+iY!ZsMxC7LKsFfA*RX{5N%XZV#y^WjM8jvshPEA_Ski{GPcar#RXF-All5;v_{06Y>Q|n*2dW-V>N7L64Gqhq%pQF8&W~2wkk^1s9y7?W<yrBhS!$5!Y!sqlWJu!tj+D4cu8+7F<9G$%kZm~CQURK&%dv8-|O9!lNG3Jtfs=Bm&<F)Gw)q(tCWd?GHpa#Bnnmnvok0+mciCGtxPK|G_cx6mI#Ulg(#t+A_hBqu#apZ5|c#~YZ_sw4YbroDEf}EMOIU0+urS+LK0LBHuac~d&44$7Ak<Cjw&|LYZA&w*Ur5LU*q1qdk5<8yWKxFuAv;o0Zj;{4A;AoVdqUgbY59zkzqtoSfmy$MXUTZxg%w!vRav8p_n#H5vx|Bq}x@Xi&l#jY!PiG7Gg-PWZP|`*fv3J7R9X@SW7A-vtqHRY89+%l(DgGXtiS-NrGsl`pABmNTLUz+ho}>D3*+uHMyw8a<8Rpn$Tp1^5oJ`dE8U-Vb)fB);TKp?C4o2t+KIXp<<*;#!KnV=BtIg*B5rqwunSgewS6A_gn3`@%MS6X)~13*32Twtwc&liPA_^fch~2hK&REN+Yr^l_>*pyC-&+U!R`gK%qu}qGSTL^KE@C`D@~g%tBGIgiMwiB9b&<X)%e0'
        b'WeHj~ji}Fdx@}RcSKC3MGzB1qP$c$O63~^1kn@W-<L7Gj(TgcGVI&J0&)=^4zCEk(zAr3NROgmSj3+`UbTS<<=om??raNKqkm49ci3KF)4LOgt68Kr$Cr|ufXF=8wF^8*Q_>_sH(dMM)Wy7u0N1omoZuj1Fj22Hx1FJ)(eq~rm(+ZJ7Js~Ko@oGTjD(apJ#hDe|Z_4&+KUY^w-}Q9V8A(OPOB6?#VLuQ($ME^P=TJTqLV~H?7G~Xy?Yn_;=!{f#u==%(P&{fz3=iT_ApXv<!Tr#rQDxnO{IYes4l?hVKk?VwW;6PR9~Ns0rrIBu`pJsDl&JXGmdEwkh72()6u;MW6A@?k+@fsJvndE4-6cpYE_~*sQfnx{7h1^sTe_{VZIu2umYlM~bRv?RmJ*05Ga_Fu+|wbVx^$&E_1@L1#KsL0(l*hpMX^jVkWCwQVxw}=GRDmc<#L3%a>Q9FI$afiSap5c+efp3s3%()(omvGDoipYizT5XS2>$Dre#rRO=f_^8brQfU2%s~5fQP!tao)HwxgEmOannC5N6bEL19WpRHYKhStLnBJ?8C65Q?@NDqmgHn+phIYa|$=3v6i236l#FVkDH2CJ~U0p)qZuHZetHtYBs$Z;vkmQqdbn*RI!=zIR9_n-La<^QMn3z1+}BXni?|NX95KNwxF3`nu-w<}a?^_0~)c60t%zeO<gTgabrVBQ&xkK$<EdCTv28*vxEY>#oU|5}PY9MYBbwV=#?kA`29T%Os*Ljby+`T9RmBVo8M1QMF+SO(p)DghtqcXvUUlNk)=d$&sxG(~@jLSTd%Kn3l%1G*qcEiqWy3S65SQ7^KT6`OY$u%uywkX(*v41ZpB+rS+0J7ci72H5AR=+Dk=EB4K5G>x~5nv9V^-n=go~s4iV5W@95pNVS6zlPtvsG^v;wvWrQv4A~6AVAzzVlwl;8wJ9c2bBz{?#6>#l$+k@bdSG;cj3kRUXrhWrX_m?$N=(@$GR$O}{3^e1d3lp&#kQFwQfZ;6qQ-+&MxvJIX6pheWK5>rJFGelEW0g?6(ogFRM9gjF_|XRrGYW57>a2UYbJ;wWXm%~-<5GQSw;zY){tpInAt=oqe-zulq9A$CX7rHQbeXpB_*U3Hi(QvG-%ajqDxx(=NDtTYf)JM14dBVX-3lvo4dDb?{`QsK7hoDJYk}j5JWMgRyM$v+~S&zlUXsMAlk)LMxx1T'
        b'jiok##+DmbmfWbu(*%(bqb7Xo<H(`6b@Sf$bLYFum6(<dVL%j4>#`B5_^Ri-u*OF^nTisIV=0>(3u93vu_X|JjS$9ZEQli|L{cpQr7=iUX#-Mf6irDQHbGjli3eR~R?5wmn`ha%Ru!d)^~Y$b651*aWWIM^?zz&mhy*0Wvt)rqNh4s0#7(@nJjHWnK_tVRX-1)@u|<qgRA{nT*&}*Z{I{6ZMyT42QLReY`(v%8fk8}GV`we55Yb|a#tpC8S1klDzOG5g)yn(6uHK20F^MJ%&9%2E*4upJv0_E8=XuT3u1A+Lv{^DpNtR8mi(6v0#GYLQwp&J-GMXlclVyz?T57UTrp<^<L`Ip5H3f9tlV*h`(<Y6KX%dBU+Tk=)X2zIPY>-<9O)^<j)h29&B9>AaG|48is7a7QNtg+OG8s&e(I8Z`jV4PnXqTI@l15~bWI~9DNeWQPV^ucUl%S<1G9yI<AvPpwn1W`uv24r&k9P<Fp=D95ZN8eWRTUIkF{5KyHKL1X(P}iBF&Z>&i&{3JC6S6rkusQLRTj$_Xrk0qCe)fr#;m1#w+#khft8A>L$;Y30<UD!7g|VNW@rjY?yehHtWg-o!L}@tL?99dDl8Ei`QI0lL~UaslBrEwR%JAW3dEYUl4B|+#kEq|Q)M<AEt1w-7&VESv9%#v7BL!GSSu7(3d-41H4Td`8IiQwwyl=J*eNxsnlW1&MMkxx#;j_zW<|D*j9Y3pD^i<LO{+C!ZL*sb1p>CpFs#AWV|9!xHq{lhHYK*o*)3q3RkC6<CT6IkSkP*+YQ2t@jaW2{%4R9CS(UM}HmVlEtfthPR<v0tw#KqX!BkkQ8L?Q~6e+b(Wn(K=YAN^H-I9idEu%teg|@{BV<=L#ZA_r1lT>Kf4Yi_+X*5w|R%J4Rm6fqTr8e0$C8We_CM~3jsMHc{me!1GNm?ve+e&6hg#~P4v0Aef6|-pCwkF9oM%Ko`MP&-ZWmPK_GKQp-H7T1`AF;Zl<(p?)VzHXGR?R|HhjX^nVOd#(nVFQLRJ38MRVA^RQK(F6D@NKi6{3ws+7dR!Y!;2GOB4jnq^PzlZLzJZY6iqjsJ5-4n`o`6c5P17t7RKhY(}*UE^eDf(QQUFTMU$vvr5ILF$OaX$_Ob#NNj^t5+#cmD`KK%jBTl+By4CjSlb&W#tN})7=s!aZS^YLEsV{I#T7wCMl_UBV`FM9VA?UQj6t!Z'
        b'Y*a<IH6^66Y*HH~8Xy?0YKbXKYBGY;3s`NS(URL6TNW^ETM<$zR7q-0vSUWcqQ<N%Y?jPcrdHUKGL3B-+ZAI*wT-BfS+x~HSSdC&6qb^R+gL3cjj^_hs$^SQS(UXLD=jrNgqc7n$!iwat5Q}7#+X>GCQ-F&%*w))8Cy}cY+5b0i$$ocR0XnIB-*65MO!G^HkQUVgGQ*-nTf59tT9^+TNy@HRvT*~u@IGwQ58^P+d^uiV@%pLlUqirjT+TqMJN?06=))25Gg>@t%8zl6`4a*HDxxeHo<Ib8(5=MRBer*W~NpO!%<m`QMGCke3<FA45m{Wg0i(HqL@jDrcq5cqKicpq_jygNH8UWiX>&C(QO*hlEy^ITWuyyW}2EzO`~Yoq9SIBBGML0q}Y<HMQYHQLlOi=RHW9kNk&j>Wi6C2@iVJhn#*LGMx$!lhLcI9L0e_-9I)%+@jfn!($rZt(PFYB#%)HBO{on`w3b3OQ)bAMDq$9t6KYE$m}XN(lR%{?i85(Km26fv+ZM?KY9tC!tXA6vZH1d+(Wx<t+Z9Q%ini6TplZgfNX(`MZHiD(B2tRgDMC_(Qle90wkQ?0*+HtCY^H52C}N7()D2k5ZMMWkv2BZ1!C0+W)NQFXji{{_H5+46VAL}fHYm2EQ5LZpHpZ<MX&XfvqZXkO60xjBXtu_-D%4D{Yf^1RqgusSqD`x1U@I~v6wD=*lWdwOBWR68S~js#XeyINMr$P%88llFYB8~mL>8hfQE4nyjbbcORts$v8lWmDlUOm5BVf>m+X-l@Hj86up$i(Kv7*sLVlB2SV`8+CX)P33*_9cX#@N=1(Xwqpwuu5DnI%ygjEux;B#B~z3U?VpifC#&#x}C#TjJZJO@PovwFE(;3mUW$lT{W|XrQ2_=tOsA5j2!K@JKzSQ(<iu(OXqLSSw-J+|^p;8(66{YZ;}Dtr~)$EL_#i7&UUO6C*>UbjM?vIFX=Q1g5R1Qng@K#b#`lFs*@2jC*ZGR&-IdZB%TQ(N%1zE6gv~9%bgJC%r0G`h4^XuQt_rpq-_&<ilf=ZG>AXpObm#1{5nsodSeNv<OnAQ|W1&t(Z}Yrf1K*Z*P<0t?gX7s`9*}Rv2qViA!e7Xvrj!hSidgEUFl+&AqlA6<Mon*pqB!Vv=pYZ0SbS&7MQ7QAm_q+3r6hllZ+(lT?ub((5b4pgS#hVZ<%Cf-@0K7aWmb4bzb0'
        b'f6Gu0623f1i1g4<>nslU&r#_Pw;N+82f*v5on%nStsttF*7hvOx|KC@!zX65Hoe>pT~u4ePB(scZmXIzhN~?ehpeH1!%e&9j6&{_%Qi+NL4j>j3v98E)u>@dOg@L#sS1jsD9FTLF0<ViSj1wf8TtKSW~BuWPhk7|-{;qsMm{gwKN4(wk_A;q*$;=iqJv~KN=6x^{?}hG_3vs-Y%)-(NwUnLNe#X)_s(RfK2+qHC<rI+&;-Ih<abIn)>39~oO05Xv1w4nF{DyyDx}3JqE;GGFi}9M3pR>Lk*O?f$udz;qEu21u~@W(v9V~N+BK1zCeWH>Z6Z`m%2|~JiHT&4GG<u!U7W7glA<+1YLbgV6eOEf6@wcYrrIJljBI0Q+S0<76bN7>#k6Fi#!VQl77eCo)NF!kVp=0(QH?}Vg)v&1n<|0-HqJzZM6|MvN@B1^UyiP(Viw9qDpF6Kb4HpnEi}x4q>zL|Hke7M(PE^enOPDh>#LXq5}FN2(9C37Oy?vPAjURJHHn0hCMso(6&QrfNYZS~P^3x#N{A6BcWEi{9X712RyAc2jkOzS+eXE)qQPvDOAv%I1!(iBuu}<{37LqJL_}zlDUr^*xfme^$)h`S9JM4ROf*|#6vb*ZZKFk216szljj?Tt!#6?J&20jb%St2yQY4cql*mv<#@Mw|Y>Y5TNXuobBuQx)p+?57Qq7G-L{>JLfQu%vjci&Xt&J3Iqa>7BELO(ag0fL+v{9_KZ6t|dl-iA3F=(}Iip55@ipw_9s}Zqi&{4J{QENr4M1;{biiETqV%kDAV^%1#Llan`EsGXnTFkX3kBzIA(Tt2WV-}(;QESRIts2$0Fg7Zy%=1Wg5$jgTv^9#%XYK4fy^MRUo5CJnws^?KBO$Yv7_Oc&6A)w5A<%yvb^kXhk61${>;?jF2~@ygSRx}7Rx1)z8yYNBY*sB4V6!n}@Z79Mq(n&4Au$lp1~yguDrs1z1f-&UlTIWwqX*vIL!yiXW7qF6A4fRoOm#ffo*-V5e;gmXP*damwV3{VP{dCPqhcaIbg${rN@w_5>{bLtDj<<gb|V5tY5jFyZEvOiAN5~tW@BX7q}3&hR7SS??ywb_Z55Lz)VK1h!$KPTFQ=pHy*Bd2Ns=`f9S7w1vf>n^DLPai`Rx%^t-bZt{~Gzfxpc#3k%S_oEWvhv!6<a!V?>b*NjneM%(F;sueUQGh>9X0gA^Fe'
        b'Aw~+bip%naK3e$sq%)$Q7*Rn)SctEbge*`WEm2|rbkjBJ{e9D=`IW4f@B7|t8TZV{8~nb)9t}>?V3Qd;7<7W82eOqrLlPZdY=$e_#(j5~3k8}<Sq_q>BKpgunnM-X%*_!@G@slifd2$)bPmxfA3LFyDVmY8njoY}G?>~j%9>cA0ybr0OeGM~X2_N{lqhJ3vl3QBu@=Z|pn;=FiLPqqTc=d^$puoBZP1*<5kW<~;$$@%qf}zkO_sA7Flen9rdX0?l+a}{CN+$dXthSvY;2k|g%p-bqA)3J!ZnhpHjRTRQp;&ZB8h^VYF5<IYZ%)`(6bR{R8(!Y#x~m<8)*${0-+`mXr!t(EviZc+M>3`wWDehW~HT#VlAm4tR+cHC4#Y7*ow7_CW=xbHTv$>_s>Vab{iqPeTc%OiYyrsg1|;ZMT~1=)}*QpQEY7{)=<=AS|Bt91xYOdwuUJJh9ZQLg9=cnkw#3Urjm+ereIN|qSUQ5D5VMt2{Kvs<k2A;VInme#Tb)OYGoTqP!^4iie|84(G+T6Ws)q!l5G+uOv7Uu7_}Bc$reN_449<Jq>PlMl2R=aY*{uTAlf4$$&}g=q_K)LYT0c@%WGs(P-v25(V*HBQJY3vLTgH5DTt+uSt=Q{DMr*;EfP{_$yFH9P+JCJGZm6UElieDl*FpAMVl1N)r!qYFqW;FnU##gRa+Y(Z4#S8TPT*m7Gz0mkZh#d3o<RCY^rUrY?jd>w1T$G)NPb)Skek?%vGYcNw8CDjioDPu_ZRl(lbj9O4^K|rDbf&3am3VC=}YULs45{ku?ma$z^6%jFTjzYBi$NZLn%Bv0$uZ+iYV=W@|{ZP^xB23fpGXqJo;(psa1InA;ewqY?v9$}?>&+bWFJwlZ49v3y-MYQ?rHH5kT{+VbYtHtA**jYDNES_QQww#BhYw2Rh{ri)&UBBN|;o0S?#^S0MEn!r(GYAC^qEEF=5%*iZln5@`Bf>?@HieyHGAPQ7pY=}||N~=ip<K}czO#v3dO2o!7jiS<Ojay`mir8jqP;I=rP^f4%YZ%%pOXG&5)-e{AHK5GO%9Kr+Qc4+3n=55D6^*e?X!hOsy~}B0?zO{3uvRb>QDijCqe)s2jHERsV2fsI^Iyx+nv5O_`ONZa*T)@EO3%)5?B6GfiIyQ94K4Yes+vDrJvb9kKJxog&Us72Xp7#Jiv^0HSIvf&ihTxvq$nvS8)eoN'
        b'ww5=D=fvGU^Ey24QzWevYWnVyNYGd;pQUuEF{Ie1x~sO*3W8>kN;L^$G+2nVM$koq#TwZyq_)!w8ZEY>(wl5*WNAo>HAzI4$LZ9?8)B%9Vm8_<C0fz7v}o0<Y}u69Q)G%UC2ZCw+XWz{C<8*lG*H6|=-Ak)DJ@jPYeuo7O#+if-Q7{Q<L%b+p*Apmb<Itr+)QYZ^3(wk?FswJD6mFIEC`-7ii7#(?{|N;ko<{Kq}nz%HNN|{(Xfzjsr&ncSx@OVQc0~cwpsJDv>8ip%UsbVcX3#<g$REiJ9+WvrI#w^B$h_XU(aCYv$R>Xw6lKv;`_&F_);GR6cG_xz^pv~Y?;!~uWx*zn?nBG2kWk5Qw+mGYLzl+Z4$o6-QrFX@;WZ<x?i1#O=X!#wxwpFL}JOTRpz>A^UtQ|;cZ_^k*F(WZJ+ZwZK7!u%}Og@U38m6_5Amw2%|9@5T$+Ba7|zByCYxAn`qO!VmB=FQ~G|dh#LX-uquKgC(;L@CV!5ySbnXF9+(wHNfsyywT#G&s7R*LlW4+9WfZb$DU^mxibhJ5T1-u1v{{iwX4)i3D5^@t(y@v*5F~^)q||J*+XmWguftW+B(`YO5gQdU3Qa>4wWzi>Oq5WpQb)pdNQrh8bO+{Mvr@rZVNA^|e7UV!vc|!wAsT9lN~<t|Eh5m+QlTb;YyC^XEh<)5y4#xWxr^=E5jFd_R4KDleJ`G?vdq*XfNMo8B({r5sUX{I5NlN0uu#a9DpiGSQBjL#WY#vSl-px#N>VhalSQ_YjAl`#G?7HjjBTT1Rf;PS6l)c>EvVYYtR$OEvSl7!jRK5iA*CoyqX<UWu^LFIv28`Rpol23qQyZo5?TmmnQUT^Y_?T4+EH6cY;1<IhK-8ajj?GGBC(i|%@M6hZKR`78a8H)v|DUO*$s`eBA}%yf}1IuD{Uh+Hr0Zg3SqHW+Z3%$t7^?zLYazS)C{eSL8(-#X(<tDMuaFxBu5&k+S_Qciq_L*B?h2YiUb-Jq@kgtQk5N9shesksBEKVC^k)7V`8?%ZGVQU;#6YEfDvF27Da-Bz&U$wPgC!l#SJJL8m5*ah${O!QkUBc{HIviH7aJIL8}{6ZB>o>M?zZ_jaw<RR@$=)qXLZ0q^HT#W~CvkUu$peJ=;nYsR5;B3T7*8tj$2)qmh=kM-VG&t+J2e99jKV<9yGw*YUo3d95rJMk1(;MkyGS2u#$Gp(rLL'
        b'j6t^8*wj^vM%zWIiwZKftV?29nmTe#S)wCYwH2zxv1r)ZjkOx2jg1vXF;Ng2s|K-ZjBTqWwgA$b6xflZ)rt)*ty0ENG@`TvOSVvng8vYYL(sIukt`H@_`-Bg_`#mZ7&ZPC_wwnH^SU$b=ZsS*voN&#WJ!{OfTU<;sbH#2K*_UNN~CY&w-ZnzD5^*?0r#Y=51-u>hg;(%O8!;pUzXdfv?Ut<EpuX;$CGs-DXgVzM|SOrtqFo98fhX6mgP_*Da*E`Iji^ecK#P5LO+~2l_H0MDy^ju=w+N}{>{&3YuPFaYgR|6#{~<cI9Yw^Q_h-YCp)G4-J~he$o=ljtWAhYnQfc*n|5mxN;Vl7*s)6qZthAj?&yd~1e*+`+APLx2GSv4>RqN|fBXD*jV6M|61I#%Yh^TQENV7LwuGipi&SjO7E2}@|8}mTSlL5Ktr|5Hgwi!gQAt}cHY-u8l8s|Vip5E^TVqI(Y;Ca_F`~(>8&PVq(TdoqP*Fx`iXk*<FqSQus!K51wHTo$tZKnqBvz^tjK(N6s9~bXsEw;ukyuu3l-nz23c`(~#RX>6HltR>txTrXHbtzBX2>=c*3=_OMYWA$t+a*^+f6BzVUTT1vTH`Fvmo0RrfW$RtZ9*G)wD+1)LM;fV^*V8XY%UR8pIln6&TvE8&ryo3q>t2uhg^q!Qz@P*ZS_vX=chPzPptEd$6L4$ck*ll%cH?HARGqHY}pQ%XDPYw28J5XqYz9sM<7JB$yg3tkSfsP+1h(BSJ%Jh)B#ynT;YuOj}X4AXX|ZwQO43C8|Y>L5eWE{d;v}wkf96Y9dWo)mSu=V#z$+L}4aGDqALENq~PYsG`FlEMy{M8H*Ikq}5s@D-$gtRf2}CwKbpHwjHu1w34FK$!#q84%7)nf`&8wD{eAqTiw-+mLi5Ioa+&1|9f@<N?DR5O=5^dkkFe(gIKCG2}zBlwu@A14Q$fUZIf8mHq4n=)f;_xC1GS%G8m$Wq>$VA?xLZTCWA#7Utfpu|31EySki`)pRT`eU6v%1CM+~0ku0MqQDaITS51=8L{cy3w_3K$Xe6@JBtK3@WrUg{$pmVRu~uP{X_#UuB{5cn)fR%-*(og)RWiv*g)vf!X)G3&EVi>nZIo!Tg0hk;C}nJwHY+hkYg#cTsEq}r)-8=vY|U7*Z3tk+t5RyTirZqDl%{;08AWDnrfnof+fy)-OyA*dn2~ECC6g(e'
        b'B5$3mwAz-!D6JX{YkA2n5p4#eMw)6!+x`Du^$}wzp<;~{j47CESes*88*K$9){J726JveNx?zd25Y1=$TX9sT*Zb?5DjO!jFtMq9IWeV1Xs7G0Nu>-$5GGloB4wFDU#B3nltM&N5Qt>dg(gXohBxc3*^vneWQ`L2cH=a@O6e&zjV3qgb4j#cZMjB&&(B_hNfc3Sn#q+GHVvsL(kQfJC8lV_iY6l4OBzySER!WH(J82`tgLD%QL=`hrooCT#tkL5O<NVHjj@wfH5Q8)v0~bdv9g+G+A~Pnjg5q;)Ric0jTVixOt#6GMr9c&lV+A$XiXszYc*z6{O!71X{bvSDAHuJW|Ka5BG|HQGetDp0trbfNU#4JZWyI3mQ-bi#)7G)z>#KbP?T9Ji8dnIF|=#yT}p`*zb?c~%Q1iEx<Dj=)NIRrt`t@>SjH-h8pTML{q4|(#YQ%xV_KCd3Iu5tq)93t>jtD@DX?Oh5Qd<z#Elx*u_VT92AQ&HBEm^TSh5immXZ_%QJFMCmQoUwi9=a67^*F(!K{_25|bg2h%Jp|qQH}5N-|?&zh!ss=AvXok+h>^)XhZGG)+unF=W7JE3-oeQyDFS#FmRis4+65NAdo;y+41hy$uwajZ8@?S(MW;D9RR*jgrw8vPCIPhCSP|XbcgM$i#cAp_=@!dv=vU6^O)9k(efCq-A$;w9P3hB9W#;e_hfAni88POCVs9Rh0LeszfV$+m)3J#+ETa+9rW0)A;U+X`@C4nNun;6r(>~b|$2S8)gPAA)g#vhi;M-Zf(rly5e2eWJXfZ8IZ?05wOI<WD^M?5hP?02$4d<q?qR^F`5a2NX!`|Oxv4QmlU=qMAKFOxY4D-Ap}Tl44P$zYD-CJWmo2xO4AaI$)LphE;PDYrTce$xcqzi^?mr=AtFU)#zRxO+?itz?OhN}2!h&5P?H8^YBMq<^asT_4JcoBk!gHvbS4;9Y|R;Fh{o8Vrc$OQD+6Bb|JL5bqNK&nnnG5`+d9^jv1D3zy_}nUnD%Vc#+F(r)X@tOrSE#YB?M_$%w~qhSJJ|$<4C`3mJ!4brUe&_x^=oKg0GHQGa_Fdk`baRG{y_2y18zD?z(0nkr=WQOv+ja&`QN>&wDsl)F}M!Y^TWRDWE1#-QPTLQ=wv^KF=lp%UrS)(WcGy#@O7D<-7d$+|epz*+v?&W=d5S%`rxTGa@9X?(C9c--g=krT_8T'
        b'Lox$NWWgB!Y^aJL#fq{Eq50sZnlXS@X|b}wi%e*wlu#mtiquhyLrG1xQ3XMZV4w=3ErU}dWVx%Rk!o1ksgq<|GPbQ{u_9X*O)X@LGc?;4MoN=oX=)IrlW9{azivrAJC?<?SedBC*(}YiC04|is4113Y6TUuVS_Vm6C}$h*?F#1YZ@$DFv?RhWVgGmv};(f5Hy8BtrbP0B1ui1Iy5aJP<jA6`M~AAEdIM&v&y$B#fpkBMT}9YH}BnR@8$1Y-3^EdsiXd}$Ft~CT4$j7cVOBn!HKYjS4d_)?3G0+^9Cxu9HVk=Q;VIVHP>n}C>C2YQYhPH3t>w(jATr<ODH8NAw(ggMW$smVl-P)jE0t!MHob}Bxb|1hW+gk6(?;$OX$M_MCd<0?QeG6+ZzS~K}meOrct>wt7L+kX}6H*M$ND`#6tWoX*Q%(wwBXNCS@XmBxM#XEeL8hp<6ZN*K<Z%X{5GOyQ!GWzMRD*Qj7H5V$CHqQzervq>?2PqAeO)NYqgReUQyj?Z;{u2!fQ^#FS%3G89oLv8bv`OsH8k5Q(Ll!J`sb#!4l$*`}o`#X>2GNTzBGja17c8nG>#TES~&p3YbBj=rv}nj#TtB4imvv9_fJ4W#@|5GhGYEgKe!CQOYYij=`JY^4~ZFbG6LWet$UEA4fdB26qbP+_r28KTihjWD!o64GNx%0$?VnJ^|nMroERN(3@mlW7uT6+p<?*2I%2(WX_DsY@GdicGd)6-j9-qS=^ZC5)n48AfDa#F1#q5~55fwM1A|BNmHAvoxh45Z0C~sFv2mY+5NwHLPuFinL&=EQ=(jMrI09Q&oNUGLmGb#42dW2`Q2=p^_w)Q5BUVNs6NcWDHRv)-5Fz`P)_T;D0iuX{)<|G(D^pIFhJ_ClKrgBuxcdxyMx0TE#?05hx5w<4#7!bn(+h#3N)7h^B0UQ!u)^S-k2KXU7knxf@Di_g#4I6JRN5tr|punAW1Pw6SQ>B}B}|*(Oz}lW5v1D#c+jn55ZBsW8h?wj#A8YC?ucF_+G*<>gJR#@cPOK`?BVkd3UQn<gs=V{DOIV+2gvELBD;5k<6B6}Bx{jiYRBQ5w=zXtv2w8p3F?WGXhnQLSkzwur<|yR~#7fhlSjN`{ss=v~Gc?zwf6lVF66D2*j!ZkH(8QfyWkrZz3LC`?jPlt4da3`j3iA)uo(cI9?rTV&dX%4Uk%ilEv{V->Mrim^t~'
        b'8YIODO=V3g43#pIEE=VWT9#yD$ul)(*paN(AzMtEz{=R7nrc*1V-}l97RwZ7Wo(-iY?)04(pD>B43R~(&92FT6qKnkie;41sw+TDg3~lpO4MzW7>LDYKxIggSxf>6V+h)1&n<dh@15R`>!hWl2^FeC8j{6CSkzICsM`^1C0jvc*pfDz6{LvLWj1U;t2QLjQwbYrElIT+i(;tJwrLv1qS%e5Bk5hO8f_Czn`D@@r6!|nl2a&Ts*2d%W2qv<NfsisRx%B0lCeb)tzh!pt*Hp4qJ=3&!BI^O48bg>G*pJQMUAnoQEO}(#cW!}sxfUeje!$w6=Q5|ShQ-^jVLrNCfO{8))O;RBB%ziWRMgz)M9C7V$9T9Aq`BZ#h}J1NCKHqsb!``voR*jS!pRPjggA^cQ&LVl$3)bDTW*H?9_`G*rk+`*|7;0YGp}g?zur!nAkLBBN~3rG)Tpg$x$<8v0~IjSptwTSkxN{nTe8GBGDvQ-(8n>lak7(b=cDplLV0(6rnU30~8ibeVx%Y6&q2Cgn}4pG6@<e*r1b18xuAeq>U;xT42$!BQ#WE%<kz)OqiR!>(ml=ZfJ&zGbe9yTJK(Ozn%8l=0N#4R)bNBwR&pTo7t)@GXa`pQea+$K1WOKfrwMKN6@-nAaqng5VVCLQ+s9>dnoer^5)G#^~^fLS(ooOWJOpb{c!7TYe|~RVw*Ecv9?fUU`4BKs5BUgsHzIr#krd{vr5IaD`i7sHW9TOTU8P;reo~cj+-0y&AQAK#->v?%529?<%(yKnuLu^tleW}HpX<y$|-#gj@UG#qs?n=mj`9j`98Wti75(Tf`*kn3I-;Tnwl#{)MBVLHrY+7hD&8;)tHlQsKqwev7&^njLM@_Xwj->wj)W6TE%N(teXuj5df5ev=J#vw5n4|Gy+mmR}eh_X*q_0EK4nm6iPD^Gf9du7D<V=?{#lAP-0C?u+*^|Cfgdd7PL@NYD!INEsDn2DlB72CP)NQW)j3~%3!8bX4Ju1q%wknvawjKtk#J%irNO4(Tr*=m9$nYR1{T%Mr0L5reh;zQc;6rZIUe$MG}ock^@O-iyDfiV5u}@ElH@+qO=iKHpVTjq)4=FB{N#c6w=9(D=2C<jii#oA)<^!WME>GM50I(+DS7gNs&U#MH>ojbgj*{x<Lv8g-1xOu$pNC2$<2aMMP0;lNC{IqO@ch7KjZ=wl<4OTNbfczIGil'
        b'n=3S_w3^47+}0?l*0wf{sM-x;N~UYxyU?pz4OrTugxILmNu?~!Y?1~mQM6-L*(k}PrWo5um6Fy()r%T6lEX2!CQ=c!(-w^yOwxj}NFvIjlUpOZH%7`RIvq)>ny|o?lC3GNtZlMuZHsIxHVVy@0=6=<Y*hfPWiX{}O|e@xt%@+F)tf6}rLsX=R#6tBjbyP{wnC(=CY7UNv1wTl+DU5J4JIuX3>9fLSlehUL{XyHvTS2xT8bjGB&5L`ZHr_gO*D)nF;s;xMViY7)Y`LcO}0^mGgS$zY;A23w%VwzirEk%A}G)S8flhWMo87QH~O=GHg6`)S(IfMR#3Hy#TrXn8)H_0G8WC4pvXluR7wl!xq=Ey@V2)NqX1aaZM8<*8)`I6(q!9PVliVt(+I^eu^3@S)p>N<+x{z8Dotf<Rk9|^jje{lt65gnn=58k*{Xt#MwSs&QfRc8)D=b)G)6ScVoNaEHa3E>rd0{GfVG*KZ5u(0CfbUTD-mioOBM}bD$$}eYBtQpl8s4hSTvL&wtjlIO|(>MlNK?wZHm%k8wDWJqcDj{NFzWED@|5Ph_;hd2DFxBTGDK_C$l;dt%WwyWSXp7RBf$Bf+{xBZLwI`qhi!(wI<rJZEXdu4J>NdvniEet4PgQVz$<>vT1CRjKozM(WuE#q>@7^D9Sdntu!UIVPX>&#>T`WO{}GgF@#D?%?zOk)J6j{WNI3P7&B?JQ$~gjMmB`DHL-;ajTD;}WNjA4Wqw<cvSikh+6|2mrL=~rl!dHqWJyBFn9W#>n52Tywh{>q8)-zvq{gV!ktGqLw3|^v6%dj_SdD{VDoZJ;iMD3u+}Rn1X)Kb4Lt@H7hLILpN^2&yOo+{l*2%3JMF`PqjjA@*ErK?rt)pnDt4502O-9>eNNj8x35<d?MNNX5ikNJb7_4fMHjR=cF_c6>RG1jCX_iV;M%GI6l*TBThS)Y?Noh7U6{$I0NtqS~qiE7Jw2Bxg*wr$juIB4vnOLk*rK=QC7EKz8EftM|wl>DvHmqdZ6^jOpTE@tmV%QjOH(`*XF<F{4nsau^88%>8*_DbZl%WYpwW8Ekj8to2qhiJiHKMd=)ri_mNDx+wV#Jx2i)7e{ERmx`X(++9qKjy>YAZ=a7(z(c(P=e{5NJ&ln;5l?U^Jx#5wVIaY?>%FOiiRDqQaFLijziQY|^rAu~^$igH?^9h}M$|RR$tn?#xtd35{6N'
        b'Qf$gCu}P>cl1P%Iv5Z1QZ6Iq<T8c7jV^M5k2*%P?Gf5`aqiQxHi$+TcMMk78M%FckZIH5TZH=nYYAr;fQVUAaNK&x_N>C*>*xE3R*#r|+CW^F1t0{~cjf+MwVAN4rD2<F$Swb@`l1pVn0kbho2$@Y}QDn5mv4bfBGD~HnQH@3dp#n7}j2W^Btwk8MCMzZ}V#e64g&NXAY;6=8q%nxdGcr;PMWA6sRw9auD6ubR6+we45MeC|1Yl;8nPS$8WSFyNnW&JllP0E<od~e7g$8EO6a>pgS}Z2Wv`c8KEUXl38ZBm91-30{nQIjl5-K#si7OUnLb0({i8HR-blYN$8#2t+irA>tkk%<E!BS>SO(LKSvm+Z77&8Q<tc6iYAz%Yyv9*hAYhxKIDv~KmR%V+fMoMURTcnvRZHUbgNNP$D%VZ*AXq7Nw1|(P_XQSi1>xVt>X)*$m(#ObkD#<b>t0`cbHY-}yv`5*qqc%~Qs<EP^wj#!(C0aIw+QqC?ZAe-T5md^?)#+<<QM6Xrt*9c&1k741MyS&^B#JP~DJV^`QGyL3Y*Jeo#-mY8Hmq%J8Z1>B#?-LOAjnxU1sagWBy5`0RYo?9q(;F;rkNB|R*Pd}B23y7C8*R%5LU%RR8$dY+KU*}YR1@_ZB%O1V%tW=X4Kh~634vZM3HTf88S}_<~0;rHjG;4v?kQZw&sHZZF3f`Q!LFJT_)?WM3owBwF$J%luHs6B)}1<$~M%RV3AT7z?h2yY(`C^NvSLw7D&=<6&Q%1$+TH1D;7<rkyJ!R+ALavlA~;7Fkv8~#Tcqh8eue2jAI3ZNCHt(Yu(f}BP2;<Ei%T0B&3-kK!DP1jWQ;n%`lK|S7w7o#ipcXl?q8IvSV+x+ET)dB#A>KGL|%^i5a3yk`kGelVS7a)p-pvsIpBqNqM(LB{Ec!#KE*FR3Epay|N7m%<kMxR7{k+Ju?9%J=~^?D=TAcS-mD1f?%nSn-{EoGm@z7T}Q>h`_B2@G?b7@Lwx$@^|1Z<gfS*1WbeFsA52PHJ55Pw)%t65C7(N(!Y*GvcX^T`6e3hVBSA<l7tCp`?JZXm2H3P3H5$gUnt?XOThiNA$Wv-a**1$7H5Qq*qik6=$r?7nilWJ=O-#{~X*EJvswPEc3n`OhFh<L0DKc$Em>?!5S*bFRC7=j4mSQy+35F>$Qnd?G#q+;>az$lC%of&`ShTTiHcS&xk|6{T'
        b'K^-}!>Ha5C3^%S}pnf6ullAwx@Ff%!q7(|WjUtlRsV%fvv8gJ=Z6?J_Y}6YR!&akFvq;5kB4)HP6>LaTX@apN8m$G3Y(~=}$+Ht`A`-TyRT_<>CMZa%HcG5*6i`(W6=JQhW*bRtm8iy|!BkNuiZNKCq9zt7)f-^N8%2v~qR~`qXwj=;hOL=K6|qdBv8W}0h(d*4f|Yehq{vVN)f*I5u~>l93j;80P}&xmwxd;wrckCP*&+!N$wjsWq9J1&Ox6kvqac`&mMIekh*M~nak&&UnWBi=DAY#Av8_;;$$|+KG+9VNg&CRxrBoJ+3Mj=zM#j{b5unlnSlUw7(X~da1uJc<4YIQoWfhI6*jC2a3sFU}V$^Dlt75j+4Wn5#8zz~80>!k68jD4vK|?ZY8Ysw7Q59@$VzxCAji}bB+KW{SV+NSinhi5p)Ff?fkcu{-u~cn}k($Mss}_lE5)q)HjhaZ>w9L&CgElrovTZ?SHKuJ8CfX{ouq2E?3P`r2Z5lO`TWGCDEMsV>sJ1qXV5HLxP-wM_1xAWBG9=qtO3AH?Ek>ZpM$u^2jbb!Z%9hQIAcg@fX&40?6%>@1sL++7B1$O1WTYuEMVM?%r7RmVsIyAb5K^?wk(!9qRT?TSMk$DzB8?SHi(^U@!qlY6NsO|VDh-g-M3Jm&jcC<MZH=LpC}c&6O_EI(*pkv>i7gu;WX24VOp=C1lTsvsrI1FT(pW51YBXj=M%pnOQLJQ*ii#`|8Zoq$M#ZvhrMA&VqiQXTNkt_X$wW*m5=pVED2Yg=1)@!AW>^wt%W7?eYzR?{8zPiZMyS$~V2qWGQM987DB8hj*v73vw!x}Mv9e+@TN>0`6^liZ*s-;ZqejwMHAbe0+Y}{2(@RAK5*m$4Xu=yZ+EYm_7>JuevQ~-+Oq3e}T8kMq6r^HhlEI@SYe`a~W}79G2$az>R3>J|l3FbpNktG*nj0341kDo+n86xN6*5Z_2qrYmN-1e5WYbv_5-g=yX#hl2%SJI6G7^<UYG&BVZ3I+XM#yGUW|l={h|yxSmS)nXF^oz;O#(uiW=6rWC6X;h)|A$aSVGJT8)({0No^*LRFoK`wnZ3hk&RTcB-pV+MJcHnNrWLLk}@fS8G<RBGZ{2QGDx<-$r(f<CLk=LGhk(<VKmb)QB@J3p)|{8jS?9lQ6dtfGXhGJ3uV#~L{lWvY+#5&m0HbMC@~W?VzAYjqA{qb'
        b'DAlN}8X}88LL{IlGS(suLYr+C#Yto{N@c1w0$6CxSt>;p7zPm<F^~`jqejt85Ug#DnrR_4lwvRl3^c;UqeBukux%!&h%}Y7MzK*vV8)HCYKWvQR*KL`q==0(LV0l{Sf(_kOjap{Z4x%d*jhkhF|GLStJ9hyH~emWwaquntz4v-Hlmi3Qc(z4W;01j89-)eN`f(&lSYh8+L%m)j76DAqO_Jqz>R5)$VAgN6vSZ_qX|e`C6g%_%q-Di2fL*d)JX~@jLJ}uG$~~?6W4I8sK!wL{obA%MX8#yTA<c4ZAPH9n3+Kah}g23kz{107HU{FO>B(Jqa<u&Z7D=W7@`(7Vi?Q;jRO64`uu$UzHhH}w3?|k7O+Wz(NTzInNuVJ%`FQfMJ2JBrfD>mWfn-HQU(PLl-f}hWTcU!AQ?7Lw8b<Ei4tXy%1J0J2*D|sY*5S*tV2*`AjC<LrkNu~F|=(I)>4gVQx&3F6qK5ci)$F#B1pE4Y>l-US*vPfg3wCaBW;q>VhW2<wu%jdQKU2`iDaTlMpP?HM9LB>nxtZ}tyt0^MB7a>V=<~VNl4QP8ikQkGTBQcnktx+Q$=B_WW)wUGRDB05=j+}8jO@$Lt;uXMzU<pV8dmRA|W88Lc=Cel*&=FO2JfYhS=D~#Zx6TzWUcFq?njM+X6!kv8+~8451A&DTPL<D<oAW&9Km7N|y!w^P#2={O5`xrCE`s34x_as#J#AHZ;P*Qc+_9n=@DJeENLf10<1|Y!nkQC6uIvB?^+(DuhxpnWkkXmMtdPT56EZCedQjNQ~InqNGBSkrpKXTaTVl=xAvkfgC|nOjHUi1w>e^K^YUzuYBXNe5YLh7Zi~lok<a=ScK9<Nqlk2)-j6&ibM<(zt^FsI^_)VyT7e|w>i%lOSIEh+3k@{$-~=m`FW9tlMcu4eq!rZSh6|wlNWT0C_#fDi2}CN%@ZSPH8zaa63I#>NDQRWi8d(O7Ag%UR*f2p###>UmPsNi+BTzWZH;4FXsm5Pw53MTVls(EpxU6=)+1wLEo!ZWTFpjCD-<P^F=9z7h@h}rMzM;djT9?MwkkAhLnN_^k|qmGu(MkPv8^&y49bR1U9!XolO>>5Mq;3-ijx?r^R0BEkuwd7$)XlQN;IsN#D$|~MvWLTiX@pOl1d)yh@onLWhjX>N=hjdk)@E@D`?VHCW=Oqjgg<%y}g?x)rBS!-1W>n-ms~V`G->z'
        b'dNg3Bnayt?l$1EiLkGUV(XL**)^r^2j`yJF`Sa*|_w&KlizG@@MQzsUyxZrw6-HzkV+={AkYrp!qCPTUq}#YG1p&(nCFRLZw{%il1~h6UC?#=wuWwz;rP(Z~)W44Np1GXejrBu%)QOgbPEEIgvZ(CSlLQfl<jvY5;|kNPI&R_C+-PHnoNLZr4+l=zTSLgo7KSom0gGa`r1|{#@q2KiyFLDR^q89)6^f{>Vp6nxR@^d0QfQ#tWYK8YwUCt2`61GN*u@}HkqS)ACZbBD%-ES`5l~TQsB$XL@p`@Wo2-_stsxL7MJZz`H4`YKB}rm3U}=*KlBn%~>}&IPcN(eeI+_`~D~eSXWY!t9%9C0mMMd_$+Vgx(!Gfz1cFBErw_RHez1?@LLT=d&Aychp0zI~3Tjm*yd6UVQ<E^@6n#zT0*_3K*)L{^%8i`v$l%q`;(J@VmG8m1KvrVO$O{R<+Sj?n}3tA{rX&Vw_T1^_%n5vDYn;5aSF<~T036|7Fu2(T?npVl0m8qF5#D!p{NgB+PVwp4(MO$MUme!ie2GVUv))Q#ivqc#Sqgpj!Ep3YxS|ChORw|7pGioN)i5Vusn^qKTrKK^oM%c#DQHqlrSc0Qyq_9$GHH`sA#TY5AjYgu-WWp**n9)R|WR{FmNe#4{6*D%G7K+GeEwWgqr8E?pD6~{;RS}5V$Z9r<GDQ;EENa;d)tIbSD`<>W6&o8xqQz*yR8fN(HcCyT%-dmDDUDi%D`g36g{CZ-YAD$#qKY*o6(pFTgea7eDG;cNO^Goqg2H4{krc`yW-?~fY6EFQRA{uaWY8%T%0y-*DNLqTO^`N{Qzc}Q%+nNGEvT)FY&KfVLN+#;Sgjitl1kb#V%94alF1p7s-i0dY*^8<DH$p@NXsB*q{S4?8yHH=SYj$EV$3MYTNxBhqZnpri47(;q|vn{XjqKcjS|f?*h&gUQf68KEn?B4)M&+P2s2i!2{zT4wG=g0#>S-4CMp9ZicLgqCZiaTl0z#7v873}jVS|WrHz6kCffvTRLHCr$jy&=*=c8xb(V~+qSZu-g_238#<W<~lSWfyu`^&cm{f(CR7NKnBFT(vQ<D)&Qy`HjldVWeN>MVA2+V{*rcp&Ktb!tKOo360P*8(X8)C@?H87&hvTZ1&RBUZ1CTUceHHtAs7ED4$6lG$zq>5G{Fk;dyRB1@4(#vAoD;q|E62XFuV^OMV*o-B$'
        b'EGCAUYbK<$VlxwHj991yB@)^str|#)hBC_}$pSQ#ySGdTQ5sVqpi>Bp+E#+8GMQv0Qd2RLMJ0-cR+cuDVIZWW)(o=wb#qYWxr+vAnd<{U#yT13Oc!ZIW{jpXA~VvN?%#in@q#I6iD(K0p>}AZWVI_9MW`D#rX@()RJ4|)Gi4HOB1$PDO%PUCWo@)*tZIv5tXc{xO|@)hp{cUAD;rSSn<*Pu)v>XnLeiMAV_O84Xh=&9MKejVp=oKeBNiB<(l*hfCX;4XO$2CWYE&%+L`YNY?{{{MXeh*=CvN30B?ZN~75m)Y+t`)l78hD!{(Nv=x1<ILsExKnMhpuYX(^jcqYV*@yH_O?64|91F()`MMAD0u(Z3zh8gJXVNSPsmAVm;W56)qNivygwjFlr`s9Q}6+bNRTi%ihPWTsJ)#fun{#G6ExN&{jlF^d}|k#DzcsWelUQMQCCv9%VXXn>fSF=Ez>S~8nSwM|5%D`ZNUXx7c7Z6r*HQe#$<MGDxH6_jdiLR&~$q6#&v%T!cshP4*fi(^DqG-wM(*sZZu0c~iY)+n@96k4MYn#s118EQ7MiZoOaY(~Ull%zEk8*Q0rsM(mKW>YA|CSXX@Vq`OElUW;Tku;G2k|s?hBxN#+B!<|=qhn&Cvl2sSsx6I*&}>XuB|)T-G}PH4p|n{VGcwjgRvNKe6wHcEG-^m$WR;3cg{GK<!cl1zlw?MWP@8E95ospID$+rOwHp*|j8-W$Vq`RJBuip3tqd(OiI!-sB2lE%FafM$#)zOx8jV=lsZk{`G?WF68ZuCuMM<F`%_*rCjUkL}M$i&cB4UaPAvVPn7}kw6))KLjqA3lGvc`f<l8PwFNo0tqv=kyyrOw5RCbChL5J<+csv~9*Xf`z|zL#6+%9|x*h%8!-jkGZ~*sRT46DFHdXtt&qGMgJ}Su)gVHVly_WtpbNQn9h3Olveqp^TDjrAbYQ##yW@7=Vn$8paq@l*>djOxY<)LrsmEO(lrML{W_;F-)=&r4^Mnp(Ql~HLSuVHcMiRW|Yw^CPqpXkz#@+nJ8>nl!-GyT1z60V!YdNUpnD7UsC31U`U~aV;crF6kys66k<b4R!t-!Vl-ld8kE*CY=$b0j7Y?dMxZ2%MYXCDQCJn7GLEFgwWNuPL`vqmq|^<TpXvisBT7Fc4Sy!Gj%tRIO#1EAYBNe}H4QS25X({oNmRd`hnqkd>|&XTG^B0)'
        b'EzHoRM42p9Sg9!@*w%wtf)yH5MY9V<jiG>%Mv$avQKMi&#FS%cny9ss#tjw-)s3|knXsBFi$;?QjfrL{m5NpkO2Uj(gutv+Slb%KQ!%4Swg}WwXv6_jSg4|)vQi~X#*L9I85J3((k--BqDdJvXw7WRsxf6XEC`g$$kSybBv~kGD2=6J(XASb8&OfH*v2xJq6tZq(;`Z0DKyEEM$~9AplPsZ%OhYTO)RF#v__GHq>@<BiA-ds(vT5|p%zAsjj9n5HcV8S4P*LsMrBDDAk9NlOlE11rs7gT2@**Zl$eE)ti)tunX#EgDM6A9iL6>;ic>WjlVY^`b}40G)nuqdlD0O{t%|X26|ik3V`43mO38s)Oi+^&D{PdpB*smkvJgx{Ml>0S(j}uCWR_w`lMpl-NtD2rB$OH|)kH$1PrT?+5vB+=8YX5_C~9d+ibWEOXu?Lof{BdNO)S~4%1SLW43QKDAgM8^kd$W02AI%9lC+wnt&K%dXt9k&B!=0Pp&6K2D6%OesUnf6C}^cbB`S<b5d}gh1WYhlWd@8^qZ??V3qVPYi)9p$#?r*pY^W64X-Z)xANQ^_D4?`POKG8zBp{0^sWFU-l59l~VAT{w1sNnYf{aj@H5*BbMu@1=Xp<S5D6wopWVT98O)ZKOOf(=sO<$WXicMn3F0*n<Obko`q}#Kk#))HSp|Px5Nfv348W}Q}wWOG>l>D2Zt+cZ>F<DGMEr&xDq}WlU4{eT^DT0hCl-aVjV-^irHjQDTOvbHgWXySHGnQp+1yze?re+CZVqy@Fd%80?k<#ilu4;{vOjWT)*sGhNOD2*rOqj){Oi8ASjm{(#(z2ROkYDCBQm{=3E5)UV(4(LgcGgIC7i4Uzs_g)yY8A1uOlB)9W|MVpl}4>5(>AniwTux`Myke*u~v;5OqxZg)>X2K5@D%ZX2CWjjcjVRp|s5%ajoCK8J#sK&9xeZ3RY(GxPq({VxuvjDVMk3G-M?&c}2gT+qIL~#R;ONOF7*3aJwmuCPIRNtq=N+kfjxfGFxoQHD=X}pc=JRHdetcme$E^kk%s-Hr1`=tE3vXj7ntDH|KJ(Ev1a3GvwQDl58m~ODkHpPMqf~kgU$`h*~KZw_0mA+Z}C8)6U=BF`h$e!wSY$6|z{_B#bL)s+dw~qW#FGkySkydm2Qdkq+3Y5k;mdn*Ho?3NLN^Md%cmR0>o`kctVVqP8hZS)aBX'
        b'v09{7Pvf};Os2n{?W$&?+aorDNJ~kLBtl|Am}NziQYfO(m|{wsLMpKsvR3z92H2RCo^rGTX_HKA7}8=?!HCuJYnm~#7DUSnC8HW-M3Z-NnN|ucSvC}?mYRNj+w=3M&f)aBIyyO`f|)lMdJw9al9Y*<wTjJ}ZtIdQ8)r?}q`cPUnkAB?(wNwaEgY@e_U*V<F{O;MnoCG-bu?)VQba*~ZMv4FhT2euWMui*OAL^twmv_Hnkp$Flo=|GZ;f)&V`8L`DJ)<#wWUo^>qr!jD_p7?#+K1kbA^NHiBcknr!)(U79nU+MK24Nc$ii!CVHkS8m{f@Mjo}j?Dyxs6cA!84|Y`bX(x8x`_{A7CrpQ0G<B{p5m{{&n9;+&<Fdsc<8hT0fqx5{luAUT$RqxL_uJdM`}Nypj2G;=sU&E!5lmvx=k33Lo@OMzb<(KcrK`1$w^|}BtX8ci)<h&I{(pVVQ3Rz3kievT_bUE68>&g}gu|`o8?sI6>eOKbScb0_{kw0D|8(;dR@&K1C{_j*Duoy`A)<^_$klzTJGMhu#)EAZ5p9OOZh$c<5ZBXTv9eYE=1PP?Mi@NH%`DxJxSg3hOw9}0flcSr>eC2osseLTIG$PQhY!~?j4xl8uPd7_oqtYHe_ngiNlsh;P&|WGH8KAE*;z^X&B=|iNmKCLoAl;)U&psEUD889v-Q_0W$U+TG#V)xiV~<yZSm5JM$(76>l+DyX4gu&V<eg>3%jYlyOk9N-|@FB8pVwbKc#kW{N0VLP)R6~kq7+$Uf)me@3+}Bnkdm?j8a)JYFJ|>qJd$k#h{Th_1ftYLn<*zi8)-poVMSm6Fzm>l6l_h?ZaGj;qKQ>B+Mck_G;->5e1Ts5Ml^0k%<h2@Zs^dP}NlyATXg)glY@@;lvcPdJSRE=O5{{?SHpsSs`eWXpfg&IsE?mcp{WbB^9#X+=|+l?SdMPF@t4@97Po$#OhAoZv}_j@*6n;>xr1E0;0rNeo&M{!};Cyy|R0DYc!nRV7_hjn@#t;@8fwq(e!Ef@7<{Fq1~u}gCMdB#M>5(3rz)NuhQ$}-6VZoOjS#|I}h3&1K#P4vzKhnJpq<(Ls>DWgcX9u9kK<J!rB6P9i8{1_?kXHU-gijWSyd|JhDto>)gM3G8n?sqp31Aez#TzFsQP5P`<1#w*)F<X1lM-_t$QkAC9{s5I%K=L+G-dQlKa=T^h&+l67c%l&b}k'
        b'qs?A#bm;Q1+%MlS3=-(seXb|3--e)WCtM;jebYAY-s_%NUmE_kL4pemL|WL6zHV?oxk&C(9llz3xjJHVHLg=vW?}RF_tf7G%nqgkhp>F=Og`zxYX6zqdGUKYGY*mtid#vxU}({%SB0<klc?i5OtSoi407wQ$+~ydGobd~{U_P#$<5ID;A;&gTivD<p%EgGPz8;A!k}fc*<?SL@$vZGL{>pYBAwESN>ur7T6WX#SKr*b%LBdNH`}cNMHLIswiq))xvQnu@0y<pwnwUQb9oJ*XJ4y`rrYt9#vOLKmO|tG;WiGhD0LB6L=NT51oS2K%+aDKZzg1*h$1O%Fa=IAj$YY1)We%rH}8X0->bN4sAdx+2mNw2=V_UsSTZP)ND5EeVxMSOc*~0axN9nhrh)>5>4qkdhNBnKY1<~9$Z`DHy=^c_jN<t?C@3y4ccumvo0tykr7=X7h1SL_VxXX;Q5#`lgrM7)T>rUXuG7XjGAx+Nc|#dGv?ojj0YQD!Fh7Xoo=j*p`Eh$>X!Pi^#%iTK{IJk<8g5buCI_a{XXoc3qRxv!#<72vnL>%_ufAp^VvK@=JNvj#q`x-svZ9JHi2C}tiX-!7kY}qsIEXM7KUes}X$>S6Lt>0Q+-JqGnnQo9>rc)@fW_*T2r&9<+EgOJ5-b!@`aq}sd64bfHp3`yX8!iW{wDU=llw!7nL-O7{-}6i{6kLGER<~;dL{}aic4PZH8*!B-*#d#B`HQT#r`IIr4~G*y{W_vShL-gzI48OhlZ$(7>L3mB@=f;89P%__Q}$n9aZf5>G=u$PU8xcL=fxnphFN|AQWKy_rnC+O=~F-6&--n`kcW_PvqP6+F@7lxs3^1Nn**ZMS7aGp6N0!U+Q84o%LavWR)k-!l6kML%038(v|5x_u<C1sg#|%M94SBzTQ#!?lT`c<P9_hOr3V@lVpgf{C|Dmj9L5UWFj#bytXV|h<kOcSs1e<*eXhqB8e~UbkZq}7v5K8xAELsHAuR<B7bwxk^Jgh5lL$!OKpf6D85EgX-Wv#GKJW1Qd5&)vRK$=l!-fa*-1&)tI0I-+YUlf+OZ)pBvLYxHJJp_vL$WpgRQj+#cB!~u}zh*rYPNQ-#Z;8EY%y!bk*g#CPJeA*EROsvrT<A<|U>gG-GN|uIq*+Qi~Z;TM@Ep6Fa(_WUVDdv}(bU;v#4Sr3PW7W@wsNfTm+nwy_l(8&Yb-SvGB?'
        b'4YHYCXIhGC8nnq144OhUlv^g$Nl+3?0R^#WkG}FR6w*xu%$<=_N;Dxtgw!FY4a%}vh4Zn+No}ZNq#24*`fat%ix>0VSgd5CGHHawtt-v?d43(a)X*wh6GF8$l$DK^&wIAgFs8zT7x%c+`0e?0ukKIZcL}9R5h7?N3Tg_9+kVGwCW-rY+3#{yhM_LWnLue;K?+R^prL6;&>^H#Mgl5{fcDMpO6f{yCgAMu{O=GwB!8S@50aV3U9wv!*;^<iDv4B7{PnJ=RTi0;V=Ri3Or+6iD6mPbnoNSB7Mi0*Niii9q{^UucI3Hs#@Q*B#*L{pq>4(6RS^jZBQqqKN?MC`_uF{WNNNO4F|%aUT9ZS$#(r_al|-~kwGmK}ljPh{Cem7plVUIyK|vQdVfMpLHN4CgC`1yrtzy{B)}^#FVn)R(wzjEe6JjH3Rj`qI#5M|cm9<hWpet&Y!mWU9No#Br+N#v0hH8yVQyHpF8r+s`zSwUHKw7HGCanpnNSACYZK0V3XjA}-fOP8yred=jQJZXeZLzvAtQkOKc!t}o*0EOBELj-ZCbq4#VX3H$&26bRsMTz1KxR<eY^+EmHpyvgEuzGmZIz9bXqsAzYi%lQ8p~u2gjKb&QV0|R{f$J@suZVxj_IOE$)yyNGEEk{xsk1`M$t=U7O)nzZ5veBR>4~X5-GMzHmox%VM4Q3W;RxkV`*ucD_cQqYD}04wpe9s#?`Z8wxbzAN@9T3wF4TkWnx<_U<hS4#cf5kU+rsrYVz33P|VWJMKMO(5~WJkqS%47*4U$H5Y147N(vDwBn>cMKRF7k$clu?gBYlbMv|75pTgv(+bs$kQH0h@X*QB=L2W{{vm}jM2&-nMky)8R<mHr!L|Y}BQ(;URm@N`EtkTS_l|qRK)S(2KEdvd)Z53^esL?XU#35Fs#T6DQH55iI1+l2cHpbDSivdMqN-S)fNvR`ZLMP>PlB~i~1h!E|*q|w}tkTV`Y}lldF{G`VQ!8SM%*h386<J#m3Is_-Dy1OMg*pY&R?)SJBvL^W6h)~bB_TC3VYF;10!s-kNSL4zq=cI&WJG`>jZ#JmGEqe^sG~|*efJY&+AS1l(5IEzs4I6OPSGsU4z#-lwN;y9#@dw0w1Qa{N|dr%(v`NYwhA!WS+JWxZ3R}vRk13YNn^qrrp8v)l+CqlDpU(YK*WPef!heBP|z(bRZQBLh3@TxO)$-2M27$L'
        b'>da#*wy~<MpsG!);JINaLWpU;`+-{#^SawoRC&&cT2@%s_t#LwsiFv1#otcSQZDXHAx&7_O}Sx7F78B_OZ|4|n@MvFnnp}yNGxl9o&Q%f-urhiG_{af9)4ZFE%W9mb1JoEemj=NO(w>?t|tEHHWM2E&Pe#|kRhoe`tH~5cIeE}6B38c*D@=YeC`bq6veTZ476z?3Uzk}{9f?sY({6Ab0Aonm&1CnE@)lbi7e*&$*(O`O2}25vcyIaMN%R$eY)=IhzvzF-PCrv<^9gTKUZE#?oG@QMnV3&s7-ITSw$n8n-&eeIg<kR`(=pR*_3tGaPMr&gXS576j&$h-K5&Z8zh0UY-O2@7>XZHt`p+|t0MTnStyC_)O{W_n3G6}8K|=|n`o+2YZlos8Yyqm*E9-^16nAxi+=sLY?~CDWY#oDl>OZn#4@od{MnR<m_6;L|0W006dhtfl#xll-(97cU=521No{1t-@kOEW?I(R*|y4kSWC32v9y%hHVvC?6{;<*h^d*8QCkH`L70M&iwfG*LormML4igZm@r#y7OQI!Y+G9zDhpaRM8%?wp^2kWn2?%mpp8tEYArT0)LK}vTCtc(nY9Hr)v-*<R&82FprDXZM%1Mg&9sfHVNEMc+KE8SgnO-AtZ4&D6(CGICMc?3k%Jl2BvkY}MrUmlX9r`BPgpCpM<lRq#Ksqe|97nF({EjHpQ=_(Mw$Eb826{CWeXbvG*l31GjBT5Oi^P_>vEGrY?U(DQXf6)_Gq>?H54HS>%6?0grz2EO+|?)St!`ip{yioOqoW*8I0J3W@BX3nx@2zM>ej?Qn|Szr%Ro><mhy3SS7SOvzVv~eVp@;c4%mVh@^>#Dx)^h539_hAe>8Vm628^UQCfivnKakOpTboh1fG}nu}!#gs_36jLHoa-OlU3;`&}#*8W|J8}F`>4f$U8Y-q?(hC+!Ts6IGzF)~%#IFQp22!gM@(q#132q4>=p`$rriL-FdlAQ+FW9!VrZHtXSRf`Nk%%cQ}q(l3Iq)yq}5m3#jR&+XFosOGQQq%LBpk|5#rF74oTu3pq7EM8$KG(*tCivw{MOEgi=!J_++DbB(B{B-YUvBfH?{cULtPvu}Wu#GBYZO}<HHfsK83+*D7RgA;?yh;t8JlU8HR*J9-3<(E#AL+<0f`G`dtvL8Jl|bhO$x=W{ddN^f|R6@nN1`sAD-llQ#|5YP>7H8=*Xrr'
        b'jVz+lejDe#?v#;CmLl}I47LJ|bDJ|#bCHN?lDbz)xpHSxh{&KQD{WwmU!JsUNGfAHdS9n9)LThR(3PUlGep|{yZCyOC5YecS2Icp6G9_5<+_w&kV<JoGg1+;KaO41A?HI)L1K+bzhA$%vuztHZ`-*rSqfRPq(c7OX4$3tuA4z_bLqIZ<DGLx!zRKah(9g5B9hm}x@9ywrRkz1IF!FT&>G84COP9`DE7mrqn#Wz1b>bliK&9Eh(gGWL%WE(u980Kx_oWPlN5^&Z0oG!WKfe*op!WXWpe3A(g_e~XxW}SA;g7COGSR|(~s)RQg(FH#~_guJZQ#2k%vQ1mP&%5jGMn5UK&gjW+{r8W+P+xTuHH%`uX0eHZ~$CzMS@MI%|v*4E%S~(GmG`%cdX0Uu%B8chhnv$|0YtN|l>UCO4+w2|pSPV(o{P?detC?c^e4D;Qq8pv!$aGBxw(y*rJ{j_!z)2E4uQqftyvk}66sFZG4mR29`NvedDL?GJPUu@XD&a*``WY+A`|hS-^!1-1u6AvDCaLdzmV<}F2I2~#vx9J*ASWGrox(M7*?(r7bGEtIlk3P_Y%25N~IHUlY5X;;%blYH*jlT+Qqsj5*M@4mhC@{MV=RkUAT5!e>i#Xj9q=~9tmA|pyx#<d$+mQpgBh^iwdnPjc3w1a9hHkx2Ht!W{pi1yM|`N7>1wGfCjD7Lam1jgI*Z`St)NhzVyKZIk6%$0wy!eWYu$a0**<)R8LBLfYoAD+7rM|TocBN>zx1~#PABWMkXi6bVAnl>~RDokvwX3{ogOKdAMR$!(TnX@ZlSk0<mo!XYk0=5>_C>uzI(KaNTNH2D&9gAT$wX<agHmq%mHYBFX$hBo7<;rTzR?UM^nwHyXDvgMuV#u*-8fYjA6p}(n`ST{_#Sh6{G}?yJQ(~IaV5?<R*|d_<B}Dg}TSSdbQCmi&X0mFVOlFO>Ug62nNR-e4NK&dX3gVdAPi%JXau-~A-5}d+3t?4l0L)06DNSHjwpMF4qhwavYQ_@OYQ{;L{J4@PCI9QYRkaXk{J5>KX*R~Kn^<Ux_U${i>S`*K*|MZ+!Ajfhx(X#mt+JT3p-ME7R&4`yq9!l=?eiM#^sa<vY@1Akl1+!cyYn;~OtOHg#v>vqcS`kt=BBa|-?uGTRF9l;S}6%BW^TcXN{}djHtnf~mRL0WKAvUsy?XzzY6J<XqY)$3Dlu<f`qy?<'
        b'S^Bt!JVm5IMQ5azA3_yl+IYgIAcy(Y!@W=QU-Rnf#s7Pz(7_reWil-!RB9R_4Tt#c#&>>Ode8gZ6i5srOC_Y(s(RW2tcP^sNQ^uo4G@r0L_#eUl&uoBNfr$JcDq=ag`-Fk%GS|ss*@DhQi>_C*sZZys;k+^e=(#LrA0ZE(oh5wWo&6wv7*ab$&I4Ou_yUmy>7{FXhUKQl*nU7Q9gGON>nn8q)PlZF&0LQuY33Q`1)$({9V|CeRJ>LJFZZgDTBDwKC$x6B?KLV`IP-$T4IUyfUN+1kscwKh^?J1BAmA6G$|=YH{WrZA&`jQj=Fzee!MoNy(@Cqiioy^)F_X)Wi3LpQ(}ri_jSdV8m3ZLcW9`KMQ2UPNprQ0Hk;|@ywJGrQB9P`&s|=dO+!k5OSVZYMo>i}B^suY8cd=zZ6h4FOlc9CG?oppWTt5-njj>!(@<*__1<dnfAg+Hq<<>njThm}Vg4^NoqErm7y8PFc2S5T0*eHFd;Yz8`qsYNK~QA^lrsK!*CAppG>S#M{=J{(e=)vTtP3oPFZ|r8E%^R=-pxk0$K_*u^y4cETGCYnwuw_oRbj~DCHZ@QpH7sI)!M)K*BLP>P+B0Sd#+(8#<`^0h}9;{jKl1PILM;K2b3${wT3W9?v_Mm-JzeFf4Qw#O0ZE?fGG&F2!$n~6CzasGf7;(O1{)z8rDrxY%?@4REQ~2Ng_-MLZo4gYwNgZ&6LX)fXJbchQcK&nPNZNr_SgC4HYl9MM+VM&Ro6Sz3#g1*5f1?m_XDRmc=7RQWGNoD|ElNGHJCbMWaJRnJ}0nBDuPjLQNRd%n31zQAwsmPv+{mO@4oGUb8IF{H{$cjgp~^0<=hoyPx$QYDA5HOSLw(lD3wF(uk=3ExX~zEo7{pStRP#nlISn?;q`TN$iPQzo^JjOu>F0?h0B+n`01AQFcvCPx;A%_pwTql+9YRcy~Xc-45p`&d!Cjl{OM>h|yxeNi9ai%Son-WZRm#YZYy_+iNRet%6$tvXoJ>w%auY1W9HG_O{mLf})}zzsr;$8j7Px*)OlpZQ@0nGzm#kO3K8rM8>s+GM4+ar2v#ENR0|qN{BULEs!=vRc2CF*0m*VQmv6TN*c&k(N(oj#*o#sNsXF}HD=Z*sUt<UiI&FOT8uMgVudSVl-a1?@nexPGb|`yyR_3^$8s%JD_cpJU*&%96q*VXL4S_jR(-lZc<CjQwW*|i'
        b'hsEGpSy)Xaq9K%Mp0oYiv64@wHAvAQ4JtH@D`jG++cQ-*pd~Dl7E0PHeXErgqeu%hvk@9Bm`p(+lw`46ZH-Ww4HX)J85S%(+VJ$;lVSu$MPm`~VNE1P#eKEZiklR|28@|XgC2AGaKxMR>G^b?b^LqYB+-8T-+j6^A|{oSQME>ydCL|gO=DKtje)f#TOy-q+M%-qm1$}3ZlfiuZ!E_kQ-9@kCNdgOGJCK7`nTzCCMc}5(6mh==VQOOavBOqfr2SIT`Uy8lH`GG*mqyLy)YrBG8T&^CPrkXprf{-CJJU%iCES$V!O5y;ceafdx}XB{8*s*S<ur5WYqg3hAB*-w3*%6N+~l}*IYLJ{&%t~@!U#nWeZWL+Kn?)F#Wq-HfD`vuwhEcXvw71xyLJpemda%I)c=cn2?nTkzu5@%Iw+=VV2Ap07StG7EOhi%+Zulq=_MznoN`$QV~eE)Z21Mv7}z>ntq=>T*yp%HNSD(n#DmIK9iu2_k;T!*MmpSxkf(v>QaMAjg%;c-+k1<2ld^3Hz>yWO<a=;^WJz&Zkp>B)N315n@UBozs%PSV__t+Ycnj<BT=elY+{sHfTAHKkg1=N=1Lc2t75O+T*-@Q+R<RFH9#Kz!!HocLr7AiK}bzx8|PEB+5*{Cu{KFt1ZxVW*3er`kk~DVZAn{fHbmHoTE;SsrKrs&)Y+DsBw&<+ZIv27dkTV5Bt-#MnJTT9y~$d%MGv>^ef7IrYAnIs#9X>#4XB6TI((kqODxSLZk(x_wjm*wucufA+t1#*O&Ys0ND`zV3KUQVs#R<v!7D|g%GSvNs1#CO{pX2_QzY22Sv0hwq(d;m86&#uXp*TSNJ~Pk2oXM&S4b5QZGj?0NQd<(;#v}lEB7v!<T$Hm8bQ#MEhq&F>BN)_$*q}eV?tlUbNzn)^?j=4r8S~Wpv=^1e+}IIfA5>i%cB^p^)~`ijNi9)KjM$hGZ4^}`(-Ml;W`+fwgRQKl+i!eblO`XO*TZzVwDpOBHA?!G)XkktA8AFwey{<lO+2(*ixZVRS(#}Nf2y1SbYhqQg3#-u^|&pu>ULjc{lde*p=?Niwsz*F(oU#kT@YqS_&q9?2`rS3`t`YNs48ZCHDV5=`@jqX{L+2uu+i|#V6ygu+~XN$%c~1l-VN|HKIl%Enn3yy!0)C12L5!!>E~L`bE&9ixf7t*(#wl*k!DmMQxh4$^uL)8wxF~5nfkK'
        b'jB7=x+Wn(KukKLNv?)<EDwF~R3`;iKQMRmN(W#Y!#<eJB0k+zqD!Nx<Wqe&$h@S3Ppth6ubkw2KrD>!Rgo#37N)VbVHj^fz%jY|;b6>OeUS&3nRt%LUic%_M%RdWTL`ku0V@9^Igo>iEh{{zNB%(*_KlqM;{YD^vxm^THN<~4~H?r!&VHsLQlF?1SfAQ_)QGQ)CQB+e2D@9_z$9B1HrpAp1w>va~mX<AxW@e&|`0l9vmF40aQ+>aR_vLv$y1Fc=vSeWzAIH1e62eu@bd=E;(rcTW7P%FBdb&vuseT*l=V~ahNnf7mB*bkPk)@2wx!=USqhYOMXvj4)RT)YdOs366VqasHGinu^Hm#|W3MAT0tx7c-)cM;Tl1j_-+`ss@HMDG2G*OFKvjm7X36+xxETdGDDp)^e&i=gF+HFZ6d$qr(nzi9uohc|N+M{SXvi0p?7^otN7C>R}>BvbjB<g7qDMb2nYo&aiVX|#ZY$VAgN=N?fav>We*;HbtqO@x#<+=~Ya+Ch9ude74X(m%8C8*X2J}Z$>FFH!iD}y=}rAif`A`+rPWM<TBZ5E=mrZSreZ7@hSq&6|NiyJAjX_W*eBi+EGSO+&x;&eq)TNv0AC8CtYsMRwOjg9u{t=-m{MnXiOpUa^AcWVB7uj=lo+w|3QOo%GcMpI%oHd9fBC9<&<Z>MmqYXZmTuF)8u;dAz#p_L}L^wnGgZ}Ho<i&_%2l?>YySkPPea{W1`hM%783`UX@Vljx(wn+We(`2f>+>5??^2IX2sFOFB&vda*ms_+lBv5HhWQ{V`zMLt!aSA3Qa_rJ-gg5=}+eAU5W)?BGn~M8f-F4GZCc#t|l!Ve4tjf#ZUe}h<y*h0h8$}@-MT&tUJ+c>Br73AFUz`q#N^y!yV{I$lxqj|xF=?A)6cqPu$}(Nuv9cED4YDSR%Oy1Wb$D)+j5an&g9lF4a^2mcO5KEf7VGQ1?zBY}MTsKCzjnD>d#=!J8zwPEp-KuV1)!jRBy=>VuduxvD?cwSytWmF+d+w8EYY@;SuHZr7@)MKN+~3<i8X3AtVNBsDJ*E)CaBVhyxQezHL+?E)u7u<*rQRUStgT2Wop@yGO$@}qe@b&P}0~@CKxRf6l9c^rfnw4h>fWeY*LuAQ&AbD(TfskK%&W-H4H^Gp(UmX=S7Ir&1BnUY^p0`X+^b}A*_bQwAe#xwrneDYcpyEVOXrDYev#g'
        b'q)HhgDQ#lgMQSRG6-LRZ)K#$}Y-?z%7=ux0w%RN5)zfN?8*ObA5fozB*0#}DHAxbbqMJoVw%ZhpX3bfW+L+lQq-NUDw5m;N+J<9eWQdBRX{OO8*@dl>SlFs77SU^H$+T^V#?p&TQbm?X6&ps@qh!>`vm;uPG?pn!nIvqQpuQ`V!pyM}WeAO_Nt%L;ZAPlbs>N-E8xp|Pt1wGq+iX^-(M7e4vazWmBC?HJZ9$^gQppXrYc|-{*|1n*vRN!*S(e&_mK3yQ4GLpHYZk?<Yhxuw1ZWmyLaHHYr72nk7_(L>ipgUr(qxRK1rphkP*%!i45p=Jvt|_*u^O;c*)-U!)YT&zTPV!QW?M4Q(L_<TQf;hNji}76h>FIOQzeCBvIY}GsLO4Nh{089Gi?#1Y7ItKD`Hzwm9qsB&9)@Xsj_L9sb<z?VznC@ii~K~%vmCohFGR-n?p^bLs_axG;1Yg&b4HzrKXb=g&Cv>t7UB^ZHn6z3M5-?MzmU(X+kv=hK-D7k+5PJno7pT(TX7wj8U1fGZO|%R?JDWYgkqqu-aHQV>44W#UyG>MS`_6CNXV_rU;;hn3mQn5|#^WMOfQfMK+*QqaC9)tWcK9D{Cy$$!x5UixFB&R82)<S!J=QOreI9Su7@$N=#LYDYnL;L0A%IlUCVQqENxMQ&p7Bl4?yU7L5jtNg6O!L8>$<l1Vf~V2ILei8b-LDVRkp8pf41QKo7wjkQM7Xxhdqv7>C$MFlcMQA}o}*oqd~X4;c&W=3QQL7Azti5h`6jf%r*EGmSug0DA9vq-X=Ntq%nNQ}jx(kz8EqSBU(mcbQcYQ>_-B%5PKlG04fwn~L!P4lhBVxtIBRT5&ECdnirY{@mM15-k(F`8^rX^_&O%ErK9DA>wcrHT!Vky2(f*vXPgB-%DMLu64Un8eB|A&Mo96&Wmvl5LoZ$+IaeZ3ROCVo4TANdU!>C5<eaLurW9Yz8qiL~PSC*w!tqYX&yPwv1YfX(cw)*p^~cVM!WBY8s<zHX^KO#YSe)N@g00u$xrPw$y4QZIn`NwW>1MZ6y`9jabSyTOlkOnN1*3v2CK!Vk~A#6d9?sMPy8+3JEsVvo^K1q*OKvV>VFRWL0AYY6`ZL#cLZD)Xj-4ZIc$JhRjManMoE*6wQ**nu(E$3JqHnZA>YsrlhTssx^|MVAMg1i6W5NG=-yBsMalOGA50b%GzX_R@p4mHHoO!'
        b'N^I68n5d%AjSPmOs4NktYLjf0tiv=h4B14jv|$Z}v_@$PgoGnwXvW6d6;V`eT9U{%lNPgWM#UONscNRxik88v5^Su)Q&Ex{wG@*I&1+CnMXZxDuu~XiZH%B+6`O3JDTbCMlmgQ;Wo88wZ9=PTtfexUK}^wLp|q=JrHZRXv9ls87RK7PiWbOKv>QRSCeqe6lC6@G){3p7n-m*mt2S2JSZq@nlru|8qZ-DwrcE}6Hdc&Aqh^>aTSc;M8)U_(u!|{~O|p!wii+07p^D66S(_z<LuN|WiDZ?QMixL+)JoQ{V%4l`A*)0(Ha1Gus-?0MG%DF`5|*QFV%X8D*sNNyv8_REjYc)Gq_K^$SXSDzP*&Mlh=WMN#?h@w8)IbDiDNaU25eELgr=rwtXpK!h)At5hT2R<(MT1rrEDmsn$1$iMPSC;45nBtMw1m}#9Eb%M$u&2EX<l(FqKk9v}$D$npHDtF-54OMuQY>8x<v5F^r{+qLPA(Or+E$v5mA_7TDB^V^OxHX4QnY6^*H|m12yNN~YT>jI2;%g>6QQNs7g4+hlE2R<Wo}5hasGD-vzBC5@unCAPthh{*ueS*uo4Vu}ihHY(9=YGtCMM%dW4indE3Mw4i^iZoa(XslYaNo2@uZ6+;^s>Q8D*ph{mL=?jkVXS2-HAc0SS(SjTSXK%)R;C37Y*jH^8nUIasMvrg*s)nfEg@NwEvc}mwo)r;Qno{4#kQ;)V--?nn$p0<qQ=%`S*sgH(WND^Qz}ZP#K~qvBmtX6X44rZOqmi3B1n@OsH!oFBr!8dOvMGLu*!=h%tpjo3aHduC1j&EYhuRON+}A(Z5wFCMN>5<$skOsF(s9aK*<tn*=i{$wUo7*CRElfmNubgDuXCAh?cR4wlNxLS~6(UNGS{(42X&;V>3}BMyMhoqQWysNM?yNq)5=jC;-UFSfw^C2Ad^GSw)c<BC|DUwu>6dTGDJqMmEJzV^b>Fuu&2+D8;mqwPd!%Sh2KbjF^p>*_w<pO>9P_*+wz3lK|TzT16ylM3~8wOv$Jii3rrznW8FM3Nj5QWM!C9t(m5cwM<CHHDxHqr7VbK+Z!`&Mk8%T)MU0w$Z2I@Rt;FKEu}59OHFLqM${FCP$=13MQv3zp|my?Y@usOqC;a_Ml~fE#TGRdrd2S}QLPkM)Dcm(#?~}rW@5BPtYd9yw$+-p#VFBXK|w_}p@lZAP{gwcjbfv0'
        b'S}ia&jWo+FQb|TAB8`n|BU>8<rfsn?g;7-{5N1Zz8)}VW#;Pq?teT3+Z5v>*Ry08-Dl21cu|>AUsEut#ts6lpjSyBXT9a0cR@l^%7Nm(Sj8bZCsG>}k+J>skNG&$mK&C4-1#HSIZLy-zB?Y3`2(%dx0@{qBMH3l@MM-Gb0%oF(s}x0REf{K(P)5d$8Z<_wAlTL|ivh7~8z@qhn_`U08ny{GDVj|{%FT@|%`GjOEDXxU6_m=^ZE7j0Rkp0fF{z7N6l_ysM6+czV+z|MWh-o^Y81;OO2)HVWg8{2P$<-CplU*+0-G~NHYk!xDWQW&Br4G%GKHlmmdwl|hGk_GWJMtoR8%z}EwfCc3pB=zrX`A{uq;}m6x7%$5}K8g*i#jnZM15{maVaEq_(m`T8*uZp&1ya)Yfe#+BK6{nlYmaDTLZ(wy|xaCN#}VCL+mOO&E*`Qfkq)ES899sI+5S6<Z;Iv`MtaSb(IkQH)fZY*r&COj<Uov9{Dz8Y>o*ENw>7u~cZ(F<Q1NvsNfpGPWs=sAXVQ&5F&nHZ+q_qeT|j(@8A0YMPmkImwe1qLwI#s;tpun2Q!w5{Y1=Qf#Klrdt(?Ei9&6LSdnsO%`a9iLjZpWvHl_3XHL&iBYl`sA$QOQ)skQYi(O%u~am+X>6<!Q!5#gNNTj2$wrXdM%xzJD6msC6}F9{*s3vt){2mlkf|1?ZB$8&NX@9(Sw&-ErLvoBrYK;nYZlaOHbt_wQ8rsf)f-sVMYUEfMuS1If|ZmMYR1~O3Q<B@*wu|&ZG%Cz7K2M+t7bM(p%xNJYbJ|YF=;GBgj;P!)r(_kOC^IF87el4(X_%UlC(xPjj^LpTN=?=sIgKc8pWF^pvg&0t*FH_ZCRUEYRuG2F-dI7z^!a*B}FVzt!!&p*rsfw1vR$YMQw|1QJ~n(MJ!P)*)~{NElOFNQEU=pG}}d^V-c!L8)jIx#TpW(1w>S2*3qkGYSFb~*wn#H$uz5KP*oJD+N7e<lW5wFjkH*qYfUYrrb9%SWF)AhBHAqp8Y2{HwgiT)S*42DrdAc3DWp>wLs7C+mfKb>ZJR4Lp-L5+vLh30ZKG(=YK>Mksx6|lYay*<+ASKftp?gCsM}*}6^gb^Y*w+R(5;GXNZLZ$Q)H_&)GJ~|n9-=IHj1LHC2Ux>qZ?q=sTsC47`6>qiZVrJ0+}WiDIqCl7OjlXsA2@nshG{ELexcQnp<eJ'
        b'Ce@2=iY=(ti)_l!mZL_-*^?_935#frV@#<nD2YgH5=6=k5n#wg7A#vvHL*bvYQ-k8i%F;;(X3k;u~o8~)oev<rqYdxs+ny|8Ii0(F-?MIYLjY>8&fEwR%B)~Xql~1Vx+8UWf%-aSxkn;v57Kk3TdUWqN3QSNXSXDX&Gsnf{m&wjZv&^8j7r7t&J9=ZIf*qQGl6PwM8>&H6+=Mj8--@lxj%E*r_WUY*iZ@V`CH>5Ugq_TFNUGTO?aWEW}KLijt_bRf`lUSqo*Bmc*J`Mw?lLz}YE`sz^09MMk2;48@3wBH0a0#gdt!vr&+V786BdM#-ULV$Bswk*PM5V%V`(#<4}Vq|{{95se`wEs~}o60$bfvo_SNESjaJMUbY12`O1XVn!;&)GU}miy*C=RAy?xqCuswRtjvbsKsh6k|_pOX4b{A8&Y9IN+y#=877UJDK$m3RBf$_8V#mPHe*T@np(!%HqwD1kj#@r(-N5~Rus!3#4V+@OBIsUTPD=ln-yDZCTkc<O<F3()s3-)W~m^tjj^QDEwv<?O%;s=NwiipZ4_A8z!GXIl8Q<K(#ffbl_F4OlQx3dX{e&mqD2UW3RFgj4GbtsghZ(%h$$m!Lm0*xqZrzXNTkF`qM~NT)L1A=F(FkOShks10;6M5wUQK}QKAxLG$NBsmWrf`kz|%j49x>%qfw)3OK95BRxM)5v5OXv0^3E6Xf_HfEV9ZrW+>H0*xEwSVA@%$F_dLyQz)idqQ=pHTN)7BBtT3OZ30XMq?%EoFa**{2x7@%2GnTLf)hxZnFtWkl_e2a*xD;5+9)&=C?jZ7N>+-|QEU>88fhh{(IuIwwAmR+wXF?^+EO-!V>L4}n-tW>R#LM`MX?yd$U<2bnVQ5~B3j7W&1|h=+AL!!v{a=wW(tj(+e%wfQ*DTVtrbR-Z6;E*7G`25$*HPr1z}7Usj!GuHcKe2i(=YSNha84Dm4(X8ybq!YBtHLD1liNu}x7%OBJduqKcx7lvu?H5F}bAmf5nD+e{UTm0+|;sM~93ifp#FnWJjbX|{&8$|$0-ixLRRW~POiM%9WmAWJQaN=Dj-ZDNwNZ6wHs#)ByoMPSoynN*P&#X*Tv8*4^d%$s8*iy;)E5@t&@(-c5TM$xcQ3~LcaNYsU?W;W7oVu)oJA~i5GBQsek8HqIpgtefoYHBMemQyl`CRR3xv}<4uv0@FVDwAq5OqC4M(Xm-5'
        b'(gj8|30fN(Q7kN*P*XM^vl-PS$ykhKC=zN0QAVb;R*gp1Y}jOIjFej27R6I0Wr&2*lBlZ%G-6S)woF(k*(sVtv4)meNwSS2N=XWhSt6k#OEyx1nj<JE)JVx0sz{+D48u($AQWg#WG0X@#FiNuGE)jRjVVZKWlY%H6iFLcqgbfcNCO%qlCf=sl-h{2Y=$Yd2D37hEX_tGDrnj^Dow46WZPIZM#k8v)&$UP6m1j)NwpZ%QK=1Csg$KjYY?nNEu$%!O>LW6O)-iZRA|u6BrL^|EYfPlDMnf#nJkiFsv2a8h^ZDeSQBX56i`uH1gWcSwN}FU!){WR$dzEKG;Cs16gSS-BL|w>q-ls~+9PR}DVWfh8AK_wD72a}TPbBCtXSHUP>j%G*{P#rRBam@6(v@UYBjc^LrFDbREC(VF}7=Ftddb0C8{f8(Y2a_p_*-Cl9;g~D-moJZ8IeXirOm{G-k_2+DvMcqe)UlZ5tY5n2e;vGNVm4*rHOzrZkF8lx;$i#4M$4niR59TUoSNDu|O7ifbUXVwG81n6%9l6DGA1Z3a<oW~CG>8j2Flg+$t$G;EV4u|*ox+A&I)%xqY-V#c+lsa8#lic?8KX%uR~nWl=CD=j8dHptSXqKYt3X*P<B8Zn|aWiqr_WSb2TjTuD|rM6~B+KRShO|(*}O`}<?$zyG%YC~k&i#20qX;q9;k+f))n=DbQ6;f<lQ%c6gWh9$3DN1HyNmxdPRM|BeBxaJ+C9z3s6=52-(kf)pBCuM;Y^e~6v9Y5gM9Bt9no(tn25F{gEn*XGjj1h-f~renTSkbswxOoRjTVt=n2e$+Bp8Y|v9{JtYQqdr%WPn_qeiWbwNRys*3%<w+ZYs3nyLa>t7_X7jkOxFvO`$dwXulMsbteDB}UqeM$}=6qf!wvVo|h(5v^${t&OPI%-YGRjYX8im1e=MCMzjun+36~CfO~bv|DMhM%cBCnzex|VphV~i)zbDX4NJ}t4519D>7KoX%QyVG@8+D)s1CF(nV&V!kZbDnTlp=0%}88lGIxpTOgZT6(-SbMYKsoYi)~A39O}C6|{?H%WY(>iZ)iI0HK<;R#wGqQz=<kqh(-FqcpLrZM9`KQE1A>t%8KsO^sLzq$?)YBW!K9lW8`#HH$@!ixI5_HDZmD%G(mfV67GzlTaxH5<@jMRxDc*nGK^#DQs&NSxu-~4J_GPQB7jlOk$%(+Z#o+'
        b'TUL#+gC$0(Dzq5UQEeL1SkY*T)v;}{T1>2?ZIzo<fkLrZR>q?VMJhI}8r6!?wzOn0Mw4ujwXl__Q8tCKZLl_>u@$sgTVqyJGb<|*3sS{cOA1DeOln#!Mz)xmTA7n<rDIVwCdo=vvO<&;R&1drL}JlaGHTd0YKp8u1uJY;1sRkjlAtxB4YXR(v7=zvv{nlku$4A!Y9`SZDkEsrnu}4bim;ZWCdpB3$tDFfq|G)_WNoOVGB#GU(?nusQ6$!jNo-phDz+uGO`z7S$+fg?4Oyv_&1(`Rl4ey1QIlddidfqwjcjTPn`EI>ZEFNAB{3|?qBb?HirXn@wi;@QmLiKJn=&Yo85=fRMYe#&s;MNP*xPJuSTR`9ZHpQuv^FZ(YYS>y2DNRmQED`7TE(>`v00kYQexQK6m1q{l|XD_lSNW&%|?_l0b<zLBN8&y(8(gw&1_pHqe!&TGYq0o&=IOiWsO2HA`*>^WtxneL{e&Hvcj_~C4`9z6|_YgBSPCo#6=rpRBg0tMyjUR!qOlTQnWF(F}Bk)MUu#oOo%ZCqeT>>HJDgTg+(;A8e|(rlABpzY+E*p*$rf?X+;{7YK(28RBanYwo6nIqM0T|0GNwLj5JzGwn)_*Sv9nwS(ULu*2QWJ(3!OwvQTK5L8@lZDX6g$SuCMOG>noXT1^$A%#&(OsI4<mu_lm8WMq_yVK$*6jK&*DvIN+qX*9A@Mwx7EQbaXPQzXf3QIuOOjH@waT3Ky_Sd2ESZDpyHAZ;07R*k7*+BLMBD6J%B($hhuGb<T3X4*|rLkd#KnWSNpOsXbDmXw<{GB65eX=#GWW@a@L637^oOlXSKTV&f6w8T?w7_&=dQYuUdkVqv_r6U?)6q^--D2pUoBWAK>#>ts&qf%o*6^$E4&7(zB+EEY<Nlg`i3l*`b+Zr)s)*@|;X)%<kWRk{88I(&=D`87Uqe>LEHjQGjk&T#9MU*KB!fj()L1_$_u*_LAO%n=ABDD#&qfvy3BO0QJ)EbeCQpPsOVARuDEh)BXYQb2@saZ8x#<s?6tQ1)(t7gjB+Kr0LB-u+$&0;D`G}tv{6{KOREfix+v|3b2wJg(GrAeu1QKn@~m|CbUnJiN)BvUIWMARa-jIzwEt+h}wt1~8xQfoArZJ^X@qLXC95s5La8k1~mQBkOjDQIDcvo*5NYFP>s1xS)<H7R1q%A`tVVjw6;%2HY=q_CSr(UQnX'
        b'G|Lo3Qp!xEVl@#&MI~g_M4Fo{Z5Wxfgv3mMV`Q61)RSXOwKCGEq>Dh>iHOLMjcGF5Xj!e5lT$1j*o|b_0)bkzN^F*vl_fQ((nT18F=CiOXf&CbOcfeaQGp61%)(j%P@s$?rDGOA+QCeWN^Lg4l!!LjD6~>Z7LsNewKHPb1VSW(YAqI}Gb~lDg|k>QC9I9BOpS%Mh^7Q=ZG#c4n;R5kQK>BqqKd*Hf=oqGf+|AEqSRYaTSiGEY?#|LlLm^YwXwBKiKv;839=drHHgeAC{WmoX&{CMiV|oH#TeNwjg+Y|8zHEwY7z?48ckR$ZA`0dOv!_2!ZU0NVy0=E8i>?W5=^C;B{CueDI!xbOk*X1N)4!k7Bz~oQ5uSZ#8hNV(5S^|sx}CcQKqTgbPQsm2-P73k&Qt{3MwN=$*WAQB&f8LU@1mTD3P-v0>*^c!~{vAijz@j*b7CC79(nmZ5qPEZ6+&HVq{xcWvHagV=<{38*MDsQJOL=nIb7|5hYPZf;O^kQYP5RptUMk)KZ9PGa4yTMVeUBjgZWc*+^|f2_n*1jbTQ{gDlh$idjZAr8X_2O);n>(;;E88(^`iQ87tMh?XS+$x2GdmSZSpNut#y7O8C}w6kD{+ZD4GnIjukC6dC(*+iRZBx=gEi%FXbz%5x+TMCVkR<mS+MrO)v+a%jGh7!y}QMR!ZYi%W4XxfU}F(xUdX{^f0t+vuYNo!MKteVSNwqiD#qF}W&%?-4&D=95wRI_a|!c!_`07*(Hkwa#pg2)ugqE%#yD=6Bt5Q0l3MmEv0L=_dOO|_!dH56KzttQym+BJ<*O)-i#l#Pm$YOQUNwt$otmYJ1JEgNE)YHXsxWhqUjXxSo-M#YgOn6Q|Us8ZOhNYn*rq*<bBYg0+GQbds3B$$MaB_`PtHYC<E8qCbel2cPOS%!@$W*T8eHX?>iAcIk%G?p!~v8dPz!dYpkX*SYJYRXF*$yu{f88D_cD3cpn)U7IO1#2a2*fQAKB()Yc!BHCpSgdIx+a|HA5v_{W3fQf&T1{xQQMNWH!m_rlwo3^%D>AUsNT#MWA+SNQ0%&AXCd67cilw$v6v3J_+c8EGwwqfN39S}3v{=<MSk`JNZDbWGM8u@cC6sDfX{JKjZK+Wi8dEA6l+r~sNtv{4K`_OD%#tY8ilD5_%F0R+tQ3*73Q&<IP_WS0%$P}t(k#swY}#ox8Jd$UqioWQhJ#|T'
        b'k*0$v*+`~pN{t%QBP7_VlvvA5!V47>BGOANl^Fy|88L{&Q$&;|MFvGQFiSRBAjvd|r6iJ!L{?>J)LTW9M$Kt7vS7(<n#BT4sLUv-iI_#Eq-tqmf|Ova*_1I%t7MkaTMcRrifk>2)+p6R)NPHTpv7p~npQQ95Sq5cYf%=Wv{fM*$)b&9ptO~VGi5B<ZJLWTf<%pysEF9uD-0zvkwR&pl3HU)Q8cv68j_YRF|t}&Oj1h(V$CqgsIZDDi6u!=ObcUVriQjenOS7gkro>xB+LyI)&+!6nrJMdMlp$in;B^$NwP#(NT{(!jS)*KOIZk+vdT;eL1eYGZ5YKxLIf;Kw!vXdw2J|P0?Lw&FoBasz$T+onn<j&$kGhNgGn1P6iNt<CTSBUK-46IXtOkmY_$_LHELM}VHS|I+FFv>!Y!K#f{I}cX)Ut0ip`W8N}Cm!HCVBuTbrh=Y?{%v7OM?4QMQRFtdwIVfg!S4wQN&tNXFHgHY;sWixF70CZJU-t=p{RtTwH%O9Yyku}WzLX31e&Y}K&JGewxCD-ByHtZiDg1h7$x%oH-SZG~*A2E?V9RkGPss@YMnrL?Bdt7N5YrEC=~XtPpmh}xAls~VdbEm^f2Hj`>#3N~Vyq6us%l3|sq64rv+QM7GVwXvA3qS>^v&0rf%s#?_)ZMKcJjV6;6s9Q=5l+sjGq(zyHMyn>uGc_<NSw@znVzo9+l}gznR?xPEEoQ>DX0?G@hNf1mZAy$=Z5Ej&C4*8CVhbW07OK&0w#BW0#TiRt*u`d6BB<8N6xvv#q?AEou_-mNn2RV)BN&)vFlj`BK}|)ds#3`$%%-N)kf5wpp-MH1BF4~Y)Rk#0*wU3Yt%lgFsQ|1tQCl-w(o%s~#ipu=qBS!nrb<mBlFdrSHHkHgR!a=nEHftA7;O=>nxNR*CYDWPskSk>ZkEiXnA1U}ni{c0M$xUaQ%Y<_8dgNnsx_EdEsV6Fmd#kDs|2MQnNf_8S+dGPRavNpwKRlOQEDM(%QTddh?NYCCNND+5C9>PqAiVMSc)iE*)}DWrGnKa#W75lHLPV}Of_R|S+*+!OA08U%vEGHSlI}&n<TSpDT>5`nVOp@%BF3Ww6+yn1y;(NO{guDl-elREtH!It7#ia8&R?%Y>8}?*hRHct%$2=W>suaHYQ?)Gi_OwK(&mP$~2p7t&CG@2`bQ*t)z`*3du!_QCdX8+9KIDnrcNh'
        b'l{0N2TT^Lk8D`sQr3yr5no_c9rlN?lX|XXHl}gd?8#*alC^pI=8wSvA4V7B6YSnDQV-i6I2sY4S*$QT&F;hu2*wnQeG@6vgnOKPwY*{ptAlBI`H5g4vu|*8oAc}~ZDHVF|D5RmALd;Ad6C@O-GKe8#F{L!Ir42>2Y7Ll?jT;t{w#6DPvnxz3Yev~xZLq1Vwl$<nV5@3Kwn%L%hSX8Dt!+)Au~|k*wKCC7n5Au2nq?J)Z4zs0HLZ<{TWzAMv22Bqv0@@AOfzCBEN!b`+SJoBERz<Qi72AhQ%F&TqN+qJZA{x@O>IokXe`=RNM@O(Es`{auv&oDFl|y*88lK_G-g>XC5@EXB+^?Fn?}%)6>SZw*e0}FBVlY-t(mPR(whafD%y>Zt&B8{ie}p+%o4?Dts7cM$&8_^5mq*hS(;|e8B}6GqBdnPf~1HUTVrao=WWQgOwA<9#fw5Dr4XS}QLNI5GFlQAX_=BHfb(3`YZR14gpnyGZ8b1OB1tsGvSPGsn?+dKg2GispsO2eM%AqrzfHFcO%^7y1yagQV#Pydwoy!(8ER0>qgxfSTA5N6v1HU%^3~GX#?oyHSxpAjp(<kwyL4@&)HgcXHDyg{l2|GVwV-9FjGEIi6jDf73~gnZDFH2wjFSI7(kTpSNs?)ri+wGwFUMa`8!|$LHDOs6OKnxQMAXc!sUW6Sb(^eY$zszgutgT4){2Z>-Ld*tBGIcMQLGYCwFZqvut`RvW)WCTl%b+*g)~W12(2a>OoJ&z0kFo*Sg0f`CX%5sWi_pvNwusk1}khx45~>jgI3te+cg?ljU!-1v}s#0wGEodn<&d!TLQ6(4AVy2YNJ(QLsmAEHWbV<SlcjG*pgUk*|n%fFp-uih@&N%7Bs|zGG-XGl(eMS&66c)wk(!Xu@-0~l#<XTqiQlKMKqQn3Xujf$(v?uRGVQnZMG_DRk5Z}t+h1_+L@UaC=zC{wTf*>+LYL8wUE}bnzl7;WR;W)TQb_g85?Y2HEe4Ytdv?QD;X`URZ*;KRyM}Pg3)YaWTp(%$O|UWVyKj<No3PDWNgHhfGJI+)Rx+;+eXSW8fI-8EYy=Bv89Vq6@{r&MT#oXWVFgrN>PkunUXNbW-A*;j22R2*{!ig+Duy{R4k2SX3ZNcK@^!{(H3HsW|o+!RIwz|B$f+IG+4;Ogu#%FEZR+*C77~{DKe=fYRnX?Q%JK5N`R$^Xk=Kc'
        b'7RJ`L#;C2UWTw$AlqS+mh^!kmEn_Oy4XZLEM$NX+S+iS4tQw<Kl17oWV`Vb|K_=GFDl93XR)~`}ShH%%N@%oZq>)0*D;mWs0;*)ATTz=zD%#B0RI-J(rKMtK8EDBeY7*63HIZ#hEfyh7OqjsZ%VwH0X2dCyVq%jf7>%<wmYE5S6w-@nNos6JOJYD+ma4U++ic2_fi#*-N|7rxhEa+(DJ<C9TMXDuZG>AQ)+=F~YPFTI3{AG!+A6C?wWCqAnMBh>u!L&WMPq2BQDrfV#-bZGGi91<O#;d#g(Q(S5h8^tNf>6PrjjDaizS;vD`WE5$6F07QH)4ZMxlyPDmGB5GZ{f3$pRWunXP8Rro>WKwK7;%+R<c4qR7)*TAIk#W-L+}n-a-QDVqrkN@|p-kzl6Hs%<uHBWP<x*h?8JA*zhbXhUsg)D*0Q(?x{@nF30NsI>;IlF4is+APvA79$~4QrM!#kxbDFX>0{F)V675C7LRg7>HQgH7jV_A+?gyl$B#NDNzy@Dv+?DOi@`@h^Z?@D3on2L9m+IO=ej(ENqr7p(3Sb*)1s|r8Lk>5V2}T(WKQ98y1NZ7}%Q`M9|FIA){%u%1UHRX;5t@6GmAQjF>FSk~TD2DYD5UOeA7rlQE=gLn6}+HWHah5hf!UOj$9kNfZ=fTC@{MBFSpSY$DXfCSsbFMwUwvQdDfsvQ*18kt7Q#MAm7tiA>VbG8r>8F^xqDwKGjj%Sl+;n9WiKjbcj{Vn#MLqD_e@B^FspWW>pave~mCw6c^W%O*i#vXs=B08tqUKxmnwh%}aHrqf1-QbSCGV$hn=iyKgC#T9ImHH#F{O;M7I8j1}P#KdYwBxIzeNodkqOBtmanhc8t5tvD|rHL_$idbw_6jW#-7EGqdn;2n8H7P_gVU&iWOj3d-kt}OVA|kZL8Z3&EmPAD@gf$Y7wy~_KqS&@5l2#*Fl+{}llWju=*r=^ZYeqFD$Visb*vN{(EUQc_Wm96xn5IZ-Hr2HSV`&AgMQx-hwPH;aQb~hCmP*!38a6Um(qhGE+iYygNZ5vk60=JrT2hpjCN!GN#j=)2h@`Pw6jD*5*@=oEicMxRHloRkC5qV5RkGOHvu#F5(j_d?(kZl1kx^o(+iEt+w4{ZT7A=a1Ojg!PnX!u4(WtRWjT9Q7#740Ov9V?|A+%d;MXVaBHmI~E6>L?bV#eCUN-W7HGFq7srdvg}TF_e3'
        b'DP=ZEuti3er87!Jky)8!nAoOf39*A&N(@^Sl9iFDw4@S2lFd|OYAvlzF|jJp)@I77Y+00>G8ju#jFgg^Qp-g~*)>^98X{S+St?nXSvHJC7L!n#lR|1EB}tQ36G^gUi6+KnCTQA;BT=JS88rr*116anEJI|mWW=S78%b&?hG~gOO=yY+jM*9pGGrOD6x3-nl1yYtp=OgUHbzTXVlvYt(up+0(wL32CPpYpkz+}UN|PxeL?nt((;C20Qfz9*Ev7{#Wj0I^Cbb&cn^9Vl(X%XCq-epV7&fFz6^Vt04T+l}S){U5mS_-?#+U^Wi742ulOW1XwoN99EHv3k5{j8cio|SDv`h(28itaF4Wn4qlB|+MF=k?#F@#9aq+-#LDABRBu`D7?6gJ8-W|)8`iCPE}qh^wYnT%3F88IakWkPBVHc7Umq_)O3Hd4u~8rU;aVojM6NQ6R0NS0`nHAyUqiUTC2md&XsgvygcOp_qf0x24Xij8E(BG8D`(qWYZk~1X|l#yseVnLuw8nVM=qK#P5jT*|COrc=WOv0E=WYVEYGHIEZhNRK5kebP~&5ev!0!a&LB#R`;wu+lgCXE|4gs>*fsG&))$k@<Y8f_aSp`<aan@nk}CbCjk(L`-Al0<Ej8Z1$?42v2zH3Suaix{GciZce3w#wNmB3KEsRV|rV+Gz=(i(=N=Yha}%Ax4WdYMK)y48kZdk+e~eOA{t7<<Y*^BsCGT292?4GML&iX%b<kQp`-4g)Nj~HJLJIWNl2;notu2mXc{v5LKc{Sz@-unArtQt4NYegKZ>YQZ+G1#+I8z#8whf6%!cInkY6kvkIW7(la1gDHx=dDF~rNqb4-VOCn&5sKZFn6_8m(j6~YVQAtWj%`8^NgBB`NEP%D5jY<}c8I-0f#9L_8nlMRYM%5`PQKm-GsEtKyMQGbp7|Kzqgt6qqrWDnfjT<2lSQ?sPjSOZoNl~;RYAvG0v515-5-JiwGXS$G69{TehHEC7Aya14VQnfbrfL&vG*rUTr6nLVSYQ$oWTGID#>~-5D8w2?n=n+g#7(T)Q!NuDpg@+Dl}5Hw)-q7g$tZ?ONvMicWV2AM7>KnBKy9?msXXSW+L0+?vn5T13YeoaG}(~Ch?`7PNNQ>`O(?N6RAn<7RH`jWqOqvirDc?fVp29{fWabaG}9!;(;>7&P@)q|i8Pi=M6^USkZj7014zmZV!~J%7uRay'
        b'Q&Nqwv?Nk!)Ef~1GYLr)Vv0*aM%p%mXw@31f+R5%V`wRaMoFQiTEdvB#;j!xifp4zvT8PrNd`(H7}zsK5@j^V+Z2|Kv{03zYK5sO63|G|HVG_a6%!*R5oD}}hQx_W6&posG;Dy3YiWegw1Q$`V<IfbqM$?)iK1nsLM@GnNjA)&D8Z_uRyNHF#bDVsk(h=uDJw`~4U~#3XlY_fGDv8|MM*XgSv8VkBNUj1Hcdrh84_%37LARIVAw2_P)cniqzs5fN~BFRmQpfCZ7XVwYGJ4(%40;cS~RmYNfwEuizJ&tq{Cr-Hm+M0ikG`_EfkwGL>e&|+e>C7vWW?@RNChvmZKDFSfaB)Ld2srAtQS#VoG5mYZ7UbYAaSy$!jf<GcA^;OB-!uB-T=j8i<)KrWQdnGd4t$Xo(sVEXIu~X{&8klx?$7hElRdiLly6+g8}EsBIG>wTfAhGa;z0EGC$X29(8#DzUYhwu?w=lCf(b6qIR^lCo`$Qdp@iNn%YiP+>A#TNs9H(zHg}qOz+MvXaGEW*W6^GRsXUS~iPn*)2<A+7Y!%v9cChyRlJ|YS>WQG?u|Ns@kJrR>rcVt7HphNn2ZL&}?RAtrB8MWlYSPB#E0ag>7tz*ljh8&8a1{X;Ea;Gd6*hNi0&<R%#N>wouA7YQ`~9sM|);YAQ9gYgHQ!R?%R^ZB1)1Wuz*JG)(U6M%u-)(=`<>Cd}GNY{;`wL}?YGnn;YHsi87fT1`V~F-!o|i8RfzW>Y3f8c=C0*|SZtS{7SEtfg$xZEceXMT*ok(Q0NZGAv~)F)Is1m5^*k$wbmkq^+o?XsE$sAkCF2mfI0jg+#O((L$QVr8N^YmLk$t#kCtzwT(j}O=t-#RGQJMGFh}J%0)11SgAIZtxy(PXpEYqq}5n~OKU9Bwq#YZQf!H_d%CFFlG0Q_8f>cBR%+NL$ktF++QijHnzJTtqiQs%D`JaH2`MXMAktK9q^g?JB2kuEn8mi01%hfqgB1moq^L|)w3KQ{u{6|T+Zv|RHWozG*vVwD*fUmILmNhAGL2}-MH&=grkY5xqAiO}Hr9%aQdC(>8d+v*RAFY3QfaYc6EsUGu@abzMHM77NSTbZHbhitBT+DtNXewwh?zFAY)}SGl*UCyYcoq$45>E8WLD8ujbhl+%UZ;!!7Y?YnOh1|Sd`kUVp_0Otg&V+S~CkI*(HrdY*f&Sn2Q=RO(cj?Hq>fU'
        b'CXr@LTCAb9fhyPr6icOUGrM%91!b0-OG`v3n!{Mu)g_BoV@oh>YD}0DByDX0EjF4+Em5s$GNiI8Lm9QOBob7n*+nrd*4VX{hS3otP}0g%OxBU2)P*deB_<jK%3{pYr5YO<nlx(~vS_x3R4k2@+ggpb*xO|_5^Z9(Vw#IqENLkjsIjdq*-DK`T4qp8(klv+Em3VKTWZ9Ou~S8Aq{eBG#v+XxqFJ<SXpAytCfDJ%<!oAtsKsnWSdAJrqOr74Z6z3zG^ET%X2iu)T1#ZKjH-=dj3y+4wIpaVTSmzm5-~tyV%kF560BBfqQoLaMuetmD>R917_3DbQH`{gHrP<Dsk3U>pvrBEWfhFc8rHC_rpm>ohHVu#6t*Oq)@ntvt)L~g%3`9;GRT`!vq`FqR;ER*7_~)%OjgOLmPnG+Wo?9vYHV#yl-Q!S0az<Stj5Y~QLSmVC9F!CK#-)1Qq8JcH3~JT+R?T&YcRCdR*<$WM%u_Gg3*DR*`pNFX)_cmuu9fyqXcBAjMla-Nwu-Hi&{~nMv^vaTP;zD)}+>oYf-VR*-Kfh!zj>dsJ1PGMPSykZA1k_G#hF(nl_@eYN296RRyXrwyR~e6KE}fTNO4|Ha4uV)v>KYYM~^Q!CPjatjgH6iYg*mm9a`0LQSM)6`4y$mR77Q32n6+n8gB{DYH>cAfT;{qhf}_mSoy&menn-kv0;oV`43)S+%oTinN*vqS2#d$*jVe0TfhKVznD;$+e?uqiq(dF{>48NNj41EE%&+0MTZmqSR_iEsd!wWV9Pau`6XMSR`zk3Kpn<LuQ$+Hq=y;8%1o;)MhOsBBg08m0MQUOx2let%GE$wgV{I)S8<!F<LZQv9`q)woRn1sM@1rMzm}VrCU>E*=@0HM#Q!?VAVz|6lRgCnM~UiXw+KSGHr`8O|)B5wrb5rYT1h0Vt}GrgrjXziM0kag%b>GMWoiotXQp7M$AhRQ)<CXR>~wQ$kDXRCN?!AF>OZHLrA4cX(^)$EgFkSSTu~O6r(cQ$!%h&jTkKvtXPeymco`b5;Yo)p(|2Mm9bM=Ra-?(l5A`WHmKIIRyCt+)MYlnYGR5TBsCP<GA5Rl88+In1zJl%wHB&2whc&?XoFRaKol~CWhJ(v(KKo*)*BIQqhyO_#Tk~2n^aL0R9a;bv^9%MTNI`g6iC!o+ZK}1Bn68iRGVmmEft9^2HQobs!fd+)K-ldn9*Xj'
        b'wTjbI8ibN&g=WN=lTD$tM#5VqTTyKrC9zadqZOzvwoPnBjG?s})iJ136^*MZshU$nQdwmYtQ%HIt8Akp%UZKmt%QL#O(xj1S||-BjLnq7lmxP7Llt9cjjT~5jT(_fu*tABqiCt5YE4ENC^05g8a9oiTN=<&Qz9c;qJ-K)O{`IDrM4ql3rV($D%jL*Y-<%_wXkWFYB2;WS*)sC6fG?qQMSt|HqvC-HH{@mCc$fDtYspNkeRd_YX*#2ES9lR7O0~p)Rbf`jYinau^MHhu|g)$Y*sZ`kj(`(iYm)stk|Kl%M{kJ189hBwX{`IZ3f6KsS?(eZM2%xTBd2Jsxxabn<b5CwzANynjtinjilR3X$ebFnPX})R7TOXmS&pDYKmZ4sM3~IvRf%jD;YG@NtuY)P}wP!WSSZ(4MHiAwKSxwTPlsH2^3N$mdXgTZAR6LSk)HWYD7~SB(TzqVx+c6OlY(uU~4H^XqFNMYzj6=+g25&tlJhe8mSs;&9$i7#YRxVHMB~?)f)^@GiJ>-nwgUuYZX?}G|MX*ERr-ah_be8G=pt1ZEaDlhM{esSzAJ^)>~UDQx>#?D{EQ{6lGPWHlo&zNe!D=+ZGaACA4g&WiqxD*_2A#V{JyNgH1MzCet-U)Wb-&Gg-8t*^^;nrj0f;Qqo#Xktv#sEUC23V`FM9N;Z)jQe;G%MTsW1vY4W!HLPsZ3M`4Vuvn?BEwXK(X`-~15knP)8LMK}Ru#4?H3-sXqA<;+WRqKD+a#LFt!53gQdzc$)o9j@YAj5_S|e>5#?iLMqQ#)mX)Q6U1!9VAlBUWst0lFp(k%sGmfDq!*|D@1)QZ_lV6BBq6}Gh|fi@CkvskvGtdeY2*tQC*Nu(-3tdzDw*<q5(nNqTB*%($THbf?~V@%1CY;37W*+j{#ZBnrb4K1=wf@xA#lG0@?V``0~Z6;=Dvc_h#VKpTtvm#M7BQluP7TDBgtWu_$Ads!CY}BmVC5-_JEQ=A6l1WQdEo#~_G;GDKu-izXTQRLMs8P07RVpY+w8}LU(_u=~VJc0O&5bQWYgmm%YK1mruvIfnHlj+2W|-BmVwsIht(k(eDX>bds%=VDuvM_OV`|K7P&I18n_6XTwN;whX>ElY0+z`wn^R*eF(VDN0<%jqV^LORq>~bB8c8K#w#LY8i)~~k(Arg2!dB5%!bPzOwL;Tvq+zL~!)h#ou~<!OYEaopuq$A;'
        b'QjDdxjj?SrGZr*jqK0B^D6N$?1-8j0u~ODcSr*c^HI$nTFr}jrB!!I$C8a4btwF6@8rH<jXsE)Nkdn~S+g24-S(=iuRThkBG)b#yjiXadq<gB@3bbvFMYBy~Sg5wikkV#TM$l;5w#})QOKM|elS?aVYGW+~qefF2mXb!&!)rwv)+}wcj2SJ7Y%<2S)|nQ~n+nV<)sm=7W~|g=jBJ#sHblg2w53ZcY?`A+%_NFVl9DwnL`(xDf;5E+P|~9*Q%2U-#7z@qCS*;NWLXKDR@yCPWLCyg6`4j>qgK>Vi(pMGsL^05(Y6YTkhV;1Xax-$G-*vyq?VO4QkiQa7*=6MS(LJ6Gf8G-NgHU3Ce*}I2{b~QQc{{~Nt9H`#KdV?O-3zLOp6&piz$#G%q+}c#%7xuM7A}POA}C*u%cRwQXsO`w%V{uGf^VYW?GX~CNV=TNvb4FSt&GHF*8B3+BTa~t7S=R5=_WUX<}MaRS71_*`h*gMmDU>(^id=tZ2odTQf^+wVJVrT4^@c*s`Qh8x<DXEr=wwpxHK}qZ-uOwiS%Rn-~_>8nu?pD@<C_(quJbRBek{GQ&pIvm^pktwxfSwqT|;ZIy~;V{M8F3{i}k4TOfswlK`LZAQvlNhPd8+Np|ZCPh_KZHf&b&0yMA#jtHw25OC|nKdTKmRixaqRFZlvujFJr5T%PX;_FdnMsscvsfvZ)h4ADVJb|LOJxx<H8m!hn$~PW$_mV*D;BCPjAbR2px9*4!(u6eNu<P#OEqmKZDOsXW+67CEK@4Apqg!&Sg5f~TPE1ln^LfoQ50<nqZ-k)ma(%<nww0l8ly1Ds~X7$ro^eWCeg6Mnk`0>NZ6v7skMz^ESfd8i7b}Fnkg$rv5_LfO;TEtEXk#d8yL`QBw95F8dz*pD8|~97=vjoCYYfN)Tyc}gJhyo%orrnNQTr&qLnF)u!?9(WfYSj%!?|Fr7JTc%+ZAgYZ7SD5vEWSWR){iqM0)(Gea_MqKJ_aGh&LwQX#CWMA?Osiz%s^VP+W0YSUy?TV$lcw4}oslvsr%C>U&$Ce*U1$}>|mmZFk1B`Jon4JNZOLAJ)lno)|vLd2Q|G*rgHWZIgDsG25;WQr-FL9~>#*(xk#$Wf+QC8(^H6B-bt*&-VRnnfE5LXfhuM6oPMk|dQa89@dqg)K^G%$X!sM6?o#i747kscA$h83Cy>gtCH7Nwy;rQK~kQDH1d#'
        b'7}&EircDWujS*QUGD3`zAW4Q~(3Dak6eQC~%x#KcCdHzoMXegxHj;wG!6ha(SrXF}(l%LH18OxhNhF%lWL1KuT4vZ8qS_&rnOhjCC^mwF1(~y3C8)DSDBDd;jT)IkG;2iC)M84RSlHBACZ-s`h+;{zH6oNzMwKj4rWzun7J|m8vSo=F(n?4{7SfYUz>8%oY+0?cR??YS4OmcQvtg}eNk&s)F+oFXS!kxDl9mc6mRT%IM42d*teQ&()`+aZsSPZ)HEhi^+bIUqO%$VA#S%3Z3oV+}X4=VPB^zy6icD>)HAXc`Dl)*9CYCX)VYRTb*0n2Q4Wfx#3lnV94OpQp+Kecowk4@8f|x5Nl{Tcd*==gnGO26<w9Sw#RKi%<wKBG8Y_+1+3ra0A+iA4Q)-*P()tcK>mXd9#3u4ulH5+ZE77IvN8LWo26JV2MmbJ2GwyKkBNwjFQA(Im&MzI>ANK!UaSlFsaG@3R`MAc0eMI=*ORNB)sC{nX%!ELn4W~yYHMry*LifxdJ#Ttq>+R9NPjAEIwWfNqw+9=hqn=H*sD_N%2N=Vv9Q*BWjQfo$SGZd_Bnp0{ivdtz$GD9$=QzZbTptUejAxg}x7S>v00-{l3iZWwl*|L(DBsOfLDItSqGOVQ~mQ@s_sz!<_M6n@Qq9rWUloSjNY|Uya(@K(Tt&K&RV%CgVG?vz^R?=)l5i3NBG;JDU1|)_RMW9Tk%*h)in>7@g$cQEN*JUFWCNWV_sv}knDMVt7#woO_CKZ*mu%Ts;u~}kKqZ2lbWipa9l-X7$$s}w@W|K=KMPagqENd3ZF|kS{%S>4)swzxnnAnPx%o`@yi!#w#Lq<wVW|5jEg2|we(lkQFERw{AYeh<EW|0~h6Hyq`6sX%IqfI0xS!A*)NsSSbqf#twiX$ph3Nd9fF^e1R!4MgW$w_4*UpsU{Nv4#6Ek?$Q3k7O5f{j5&(oq)1qBRzjH4<i^nIf_cnrc9h!bqk{jiFeOT7pWcr9xy)jftX(sEx6*Mv_`EVK!Pdl?F2+P}GuCnzDw{5@Ru@rbZ|+7R;%GC`x47F)@i&Eut(K(rYscjWn7zDJdigO%jzzCN*fZMr=^3QpuYlgsjUZ+Qccb5Rf%(Qqn3mHEB{YScGP>YExJ-6DhYhCe&(5hFSp8Y->fOEXvAi!p2f;rBIfOMwzG-Y}uh)wQx-`1jUjK28h;*$jW3SEF{>h7`3xz'
        b'w3e`vGgeC$)+m_^CXuMDYM6zLY-q*-HB6+Ig#@rj*-VQdV`WHMEe)cQlB`*&h|5Ywh$%G0O_MAdNsX9jlA0!IFf%AE2xQb6Vh{}|LS&H%VJ%_?QcRSl3884!3QdO0*|jFww5BAoDV8e|krZtfX(XoErZOg_B-(8ylR=c*Nvv#WP}s6)(;16u5SCT4(<P$JtTO}+EK4TFqRFJ8AjL?iXf%+Gl8a_+2B|5grl7Q$qYD&JQH`<!3X*1vBNiE8%>|=mq>`dxMvbX9LP2OuuuP!YD8-GVM42fyDYTZ!W>I9&(2T|;O`%BARFPnqrU|l=v_e2k5;V+c#)B1s2@+<=q^y}^W|GWPQM6h%Gel_^A(%=kCeWtE%~xb-){J8^24h528jUoQOvYHkNM%Vzih_kHO*Gmt$t?p>rB=qul-Vhv8bl1Vn<h&$uDe8x+e9giq@<V$M#YJgFs&BRt4XYoOhU1$H7TOiXj&A^p!+kHRTiaW(P*_K8Kn`K1sYQjrHzut$wrZzGgBxnV@U>*lNl)~5=lx;G(<~8YAT8n#UxRgCJYf#8Jk9Jf-IJnv?7gYM6DJoO&ONhRxPtdjZ)BrCXF;rn<QeGhCpQkXau8bStN=PnhCKc&16$Zi!zop(M3^4#Y!5LF==TKAR<wQQ6^H1O%PE=rfCsOR#z^XYcZA>kr<k6CQursS*Y42pF5)2L>5wHu~KSDBuOQv`P?EIL{P<x5|&#O5oDmK)XbQ&QY_S|B&kKB(8~f@GSI1#G>pwO$)M0sL1S3imV_!{q(o8)DI;bSQ7MxERw7Eq#bqe67}&;@A)69OjV7726k?=dAs|B_!7?<2p@`JRHiVlP8nr?b=W+Dw-(7ivm5O3pBQ%uSl&0FnLPW%@rX`J75fsu>Rx3+MH6)dwv9V^JZP28$+agS%d)%_wQ4uiKI{EKo^WGm8%|R(G0@W2ILkJ>Lq69*zO;u>kwG3rVWdg~lttMC~scB4vXqLsANLewHD$+q|Xi1dXm(H#-rF7vk>C_fUlw&EGfRwwruxP2*ZM&|znl=PR*4jqFS(>)nY_v+YN=C7&loTziVz$OLw#5>rX&X}3q%CMx(w1$NvP{&rh;1b+OiV?J4Xt9f!nPY_Hc+iJgn+><BMdYlC{t}AX4RzDg;Q*%u(3@^OKT#tZ6TT<qQYP^O{{5|ZHp>RV_6$XMW&3wWVG7RBq^xLSq)nySXND24JjG2'
        b't5DQp)@iM!l-N)!VNHrQ+bE`lXjZIN(G4tC&6T0D$y%AQZ5wJ!QfQ_LZB$EIOIoum$u`8xYe}L+YQ`xgtQ#8J8&PSIs*!D>vTBvKkR`KaW|By(NVXEiRj4glGz%4_jj>u;k|t47RAj}XS!kE@es&ApuHN1K`=TO36@_iA78_O?+R0Kjq7=qak!xDgt*E4azd7SYO|2M-t!gP{kW(;OHYRB)za7dFV%AcU)@7`5Gm|A2cW#9YAk@GZwv$N&n1~1%Y?~Vz#<G;A%3)X~l-Wu$nNmcpqh!UYY__qqi$;<ysuY@S7Mo^9Gh)rAEZCFp>#t!Zu~Rh}RElQWl-gFpHL*!%OA^$RLq(#tEmJ95Dl=IXw9{y;#k8SYV`jfEFCx=KST;1<QKXfNWMwp#&7R``G@<d4#4RNuKuai=M$v3S)>|QKSQfOYvaHFr6{6T#O2M|8fZ0m28Md`j)wEW&rr4U;rnIT7w2cO_i!mc=)@sIPipGqQXwuYCTVrjgtlENY3Qee#D6*NTlG(BrtdzxUt636au`@|6V+mkcsM?sy39(VNYgDUX+M{f(6J={viq^G}K?XxLtg%a4%qG>Kz^$gkD-B{Q(q=_5R3)q_gt4iVrX<X^v9gOXS(#XD)hwB9mRM>HwiTqdrlVFiDU_B=Y6xJY%M@bEW+WC%WEPpQ(%TkFQ*COhS(_=bGZqa^w$g2xtu-pb6tg2qv=&<w+S4?Kpf$AE#inCSh$;e_6D@_7vdB|L!6de9S#3%|CRQw&CM}h<jg5_4F=bNBw$dip(px245Ej8nm=xBtQf!uLRwS@nCRw3mZKbf4w25NKf{J36kqwk=QdGo+lW7D*)h$BU(QT~7NgEqAvsqhdn<b5tVNF6!ByFW=wkoJw4XhfQ0=5(kt+pnz*{fjKw$yBamKxhEvu3i)X{L)bwH7Fi3^d9>*-4`&jWA_RDyt$hZ7i0oqOrDWW@A*0tV>v1RFXxM#cDB0GO~u2%9~j&i&><UR2vdlrZq;|8YabAWiXJjQLrr}(+b8UW|I_|wx-av1X5|Hq_HNOGD=NJEMg6%wzMr_TE?SQVq%L~D#>9cg{e#}rb(vEHA0pxF<LB{rGqVIDVnvVv{OrM5n72PC95qgEUY5UHH~I5DX2-BFl8b_XttHI)<m+KC8Y&e(O4@i#-*5xVv9>C+iYkx5`_t9icG^>WZN53R@7T+HnF0ngFw|0wxdN+'
        b'RI@@=C5R(aY>3obO+!sImT1_vmdk3)thBO2yOCoxWY%p>vSS+5!xm{$3bNY-S(dGq#H`j8Hm258BU?5qHLV!42ALG8Nez)nuv%!Dkd3NKXu?raY*bRPrKTFT$i`%~T2-c2TUna}Sd(Pcs<K(EteP6xX_&=A$g?)q)Wl4KZDut#Em4t7L1Nni+ZtOYAkrAt&1@>oVoa75YAFpY)|QQ?(<sUk)MBj$(X3XHO{lS<EheK1rpc3PS{kEd+bp&kYGqPtDl212rk0c_l+<R)q$HUZ(W^$IQMEKH1`x|pnrkUmS))-l)lHcS&0}j@B~6(bSV2v(8cH=mp+>Q`L2a$EX4a*d2^K1-)-;&J_}n!WD<wjql`_RiM%Ghc)>B!tWt$pIk&{q1%{5G>EXlBxvc)v2Qwk(YO}5dfOpHWolT3)z(J*Lbn+$4Uu@*@Tnw6PMDP))$*`_pR#!8YT)Rm%4p{S6o^Q|&Wh7>WOMrM+c5@wM@7ABD?Nu=2@nHn2Rsj||jK{S=9i$ybPDnO$^l_Zi;voR4tl%}XjVG(4|NidTZjHGEYV@Md&EEuFLN>ddGriN%JG^kOqrA48FQjjoQ+@#q^Oc10<3QHEm3?fA|$jvlRGLU3rQfz9OZKE>SOw4Nrk}77CYBteXLt`5oMz2$utkGLzS2}EKWT>hwXv0=hW{DMSD<aJzO17C~Ya30Z&59PWm1|<QEo@^^jB3SWR7S0`wKYgvV@0$ZWg}%)(AA-~(pK4O1)`a?8J3%Bi(-PSVq0x!MVf+4mOAg_orPhhW`>P4)W};(l2DU2qSkF&WI}~)vWXa$C={k;6j7o^SqLE-28O9pC7A0-t1X(uMY3BG5|eDK-#e`UQAvzgtct~&nHa^DDJ3>cYes_5Ze0oqtZOi;jinl9iL)jJY|u$bHYzBdS8PCJSuGmCl$dvLlBG6<q@+_4hNPAzg_4UFG!>$RwP>-EQK*8}jZvuzN)io5q>LunEn>E#YK<u+28>B%4Mpy)$U#b?mXb*_G_~f{a5a+)R6{HIcP0<Al&+ep27)oNnhmLjLd}fP@uxzF(I8e<&1tl%3APwvs13F8a%P5ULrW?#traCTBSh0^h9=T&N@~c>16ww28&rnOB->avu~sZ)38ie4VM$U(TUlikz{@HrFri}EDMragqiQjt(o}6rGc_hP3T76D*&58nWhQ29vuhSMEk?1kH8$BS#RQVVs8+>n'
        b'Q*D&2re&-s)K)YoDK@c^Q7J1lnP`nlQL<!9SJPYG>oZ9fMKwWW*x1xk%Cu@}v}SCwX;g}6*)Ucug3~M#noXD^HibhpjWq^sV^u>eVhvQvqYTPrNs7Xl^SRe46xu~GRj|}-RAe@6V@+t;DmFG{0gRMrsL`0vYMWEBBM;4j_NCEO!vrOYQA#SB_1Z2Ma&f?<*2>W$rA;)lSu{vRrjbb|iKJ0BLo$tMqhnH5VItVcELe()rbgW9sEr1l8Y0}_dKscdhBi&ou3fuH2+bx_MPx|=i6soATLl=c8)T^UcT&#1?_$hiB{EDE?{}DiH4LPfW*H5Q2FWDBNkyjC*)O(s97O>v6eCY>L&U*3UfAeRppZqIe%ZR!Sgo}MWUMTFwrXtaX8SPmSKE0Fv+Oaq%TO6qz^$7e#?*3IR?B9#t+s(%8EmBmX2hEL+0jj_NrH{2C5+P8OJUbWty!^ElEI2eLsgB6v1&G~V@B4jW-AJ;GO?wYR&A>pqS{TdTEuG8G#0E|Y>L{0X;RqQO_Ny7TU2WlTTO|v8&O*;W=joB%|W#QQJX1^jX=vuD-0;6#>CX6Y*kwbs@rPVErCQriqfmZ15T9DO6WkA$!3s>i%TG~B`avwHH8ag+Nqk-hBXzSvTRgZ5o!q0phTucm5q(9m~CmIZAQJ_sAa60CbC0QBUY5Hu^49BirB`hO|-V#HEI%OB%+O#nzlApGMh4)m4y`AN9~<sNt(9GtQAcN(WNsYDiSJ;Y(){QmP<)yY+}i<W(i1IEsz<BFi}xaSk^2>7~5lO-PpG(-7^if@p7?KYcZxGgtKcgp^}Q3Hd2h%oyTLuZrZ||D3q0nY8ay<D77{u4Tz;S1%|;Eqa_FmF<KzSR5C3j!df<sq{x*OCZuN3V+lZQLjW<RnH8HR5m8%Y2rZaxgHf%irL};WCW>XW&0{l2g^JX%CblA0izaC$WYkvFZMKVS*+zzmsMs~5QDW3v6(JUiq{ToK(#AttHra`7i)|6D6{4cp#kP%D)@+%Q)RCiR8A=T%Q&B-%NYM=x(=t)9sL`2VNTr5|B$7#p)f6=w6dHo0#Yw4<6(*}Dq_sBZLpIp9QxsuMvRQ<TlQB%S8Y+`wtXkSOg4-KKv1=yU(wilSlN)1IrbJBBMKTDHsR&q!3Q8Lo)MGTsqGb|hrei}Am1<2gHj`seCM`^63SkyC8cHKd7O}P?C{#g;(Ntohu$a>-BN;74'
        b'qS}g$Z7qa~+iVhTq}a<u(qy8cGz{1PtR}@a$pK7Sk1lGJW>8|)7N82F7}k>7GYU-v8%41gz*>!Hkz-7z&pM=<SlUx<twp}OijqlXlGqU%E1KJyDX)vFVX;jxQ81>(iiV=bQS-M#lT3mX$Wq#(wn(jFo0mg<w^W))sZFq|OsG-5Yvay5k7IoIvpsxv*7ZSyAWEdtw#=4~g`t05?q}_qB%l%&kSHo3)CEzhwryo93Rcu@A*NPMV@8%BSj5CJY@1EjI_gnlEZL1>W|)GhOKMpxw$&iXWfDR*QHlztqGdM1n5-C9*sP6fSSDF%W~PE|S*<jsDp97QSu#YEK^2I~(txIIqN<dNfG8+wM2QoiaVT9Yw|22bNfx5Xwu@NVdgXT5iirxQ4#pTTX~0e`yK^W|%Oq6=5&{JVmX%42w3?;~19rAFZVW^e(zG-*s#7#$8aB+01|~%ql8sVqWP@r<V9MJQFswGL6`N`elohi}W~MT;5@S<UGMSX5n$b<78%45Ktk!B(0tppkwxAA#DHBv89XcWdqb7vU(_Y|O4yW68$6z#-Uu4xFiu9@)6i_OSiZ){(A(-e>8IL6rorSVG>z?fsu}xR4s|e^(2hbvhk#q`tgrm?5_G~-yarVsX4SsVDw$y-pgie&c;2!+@u0+HXg)Oa5nLM-868B<M^Cjxg*h<Z&jcVIy#(@Vy3TZ&?WtA(tg+=pJs_aT%^CFI^K~E5UBom1ifKSOibO0?NIuRa(7i<RsP@_gNm@77F%%&@Btj{IPtszNI5_ByBy=nRHhd-<Aof--?`q?V%>XY&pp`n=yRi!?iiX8&IAT0{WRcMj5M#@)V+LF6ec1Mp|Zc!;kpcLpw9;lkY2JGs(52nZ`Knl>U?1QSH8WbMJQiztgkkDvd9UJ1=o<nae4CR?Xt$_O~od_QzLMN{hzr-SRl>H_2sPruWJV0Ha*&+5l^XEDSfj=V>fFC4UMY{rVDW&_e9UxFKQjPZxhvXjY2Tq1(LDd}@*20}*mR4^d=_%<zbP9csOX(BPiPDRR6Nv*5CM_n$IuJb%N;HSbPm+~Fov?$6ErbG)&gX4R=sMYV6`MK~4Uya48$$JkTSaV%cI^waqiN=<uUe$YB%?^0DOF_*6q>5CQCh0dOBSk4EJW5-F*eMWFhBlcg0f7evah;NY6v}pzySaM_yEI7`_t)Hn|p5ewVn&g(%Y|PUaaiyzT1yJ?A~vB'
        b'9=H*E#rK`s?p>nw8zCPy`)Tw$f!kNtsyYCXOSeVpvEKIk<9uR0XVFK<>*!lGTHMVMUABhlx*_v#F?p_y6iBXyk0W-Bi(AjW_4Tk9UD*m()N3|lVj6dG(2{}@zHJvwt=qo7^M<?7-r5GK=l}o!00Te;HqTY2(+OW$6|mbiYQtRvKm(vO0-+)b1puG`J=oT}Js$78J2cw>zB<tGQ||k{&!;_j08l7>gxRXn6}ufl1$H-HFJ6Y$00Tmr8c|zlh=2tFAw7Ym6(A^8Iss0AI(zIi1JD2fbN~lH000BTsq$*IiUO#m2FwZo+fXV=P)R~S000BnFajW<b$}YmLW%%T0YCr%JMQ41001ZkKmY?&9&7<X6ath2r~m)}00000pa1{>3Ko^VK(<juXcyl%1E(&i_SaLRBD%5K_q;vm0NXFNL|O%FV=YZvU^Z4YwHR5n(^MH4X{)h-pnZ0%bSd^e?Iz9jn=lFhN(I`6*`b)#tOHguKmZ<v4&zOODmKaz00OJ+l5!1eM5wP?001qGbN~R=DeJnlO-)v6S*W&vs%(PDt!fQ2Qh)-000Fk30*$Z++JFMqQ8X2aC;(AP00000000000007j04M+e01H5{XaayqM1TbV0)Qw000Mvj8(>7)f{IW80#eyjHLBXiwFIrTHJe$rlBx!pTWX6eDv>mz*+PqKN>H_es)9+ZRMx5~Kq$5WsuU;{tty(;6et4IArvS805-!$MXaP$Pyi~aRc(@yC{aX$5K>maVyd73RK-@xYc;BgB`8Q#sY*nlAgTZW6es{Fq(CSD000G000z|1sYr^Dr6$3pHpbPEHL9wB2`B&*RZ5hb05WS>AO_d~YJgEC8KEYU2!#~&LqR5qB%~2Q&`Fe{gwkjl1fHoRq)i1N1k{p<siB|%si`FrYMMvtfL5-rUF4os$g!F+vbVo=^X~b)uep`BQ~hQ9;`VF{OwEmo+GZ__YZPkQi&Gj{p|p&pH6~3h2Bj5>ZS{_uQIu)>?)LQDtXibntZky!8BDR68dtjG2`%Qfw&=?lsEbPrNinKe)tNzW->$D@#YEC0MzC5+6{(W6%&aM>pU*nb^2&-=$x(_prH}=Wr*Xj|e=M7Olazp<ERc#rts&X<o0cf7TV<bqzs|jDZGC2Dq}qcTu+eI^v23V6EX|!Ll6^>bNxT$BPYqH+9Ad;o)dh*G8*Sx#8z4{J(?m*HT7{6cX{<hfoZEiP'
        b'#NZr|pw3TEeD_W>v@IzK{xV6dYkTgxR?lRQ%?qn2_M1|6mln%6+7N~^aU|GdNJ(AiE~ezogf`1V<gKM<ALB$kJXi>dND*OtqyROix!zJm06b)azdY;Msk@HSq_0_2?4+x=+=sWcN!puN&0VE!4`qvP9o$Y^s7<V<rr9vbps3Y|u|aHVi(<ysG+X*@%=@}yB$OzzMwynHLXyQcnV8ya6p3bPQX<05wQFN(K5C0<?MBYM#JegzjSDtxq_)aq6l(Rl8NF_)oo&lex-+IUnft%Ke0-y^SKUjt#9KYxZLn<{XZab@nYXw3_dSiX>WVW`v}>>3x*FKGqyz;<jZE8CYRvYSb@@3_LYr1)1u<!wu~<<}O&FxCn^@GEG;L_wVQobAl|OQ;?yC8ZVk@%3YTIgyKii}2MJCR+#rMU-)Cg%kVKkDYlZ;pbtO#WH&hna;R#CmjtGm=>k7s{Qnf{C3gehlF4#|J#VE02{em-$WEmFq6co`CNSR*$|X$6BV_?g{iAj?*$e3)Ub;b)hdx^a!QVr-^)h>AuqL`4K-VLLk$TZhEgTKeS4$vA{g+=VsF3zS5hA3{W?#4yG0h#G2MG?&R_in9A;j7*U;FS_69d17e33M?qXjVHc$N0D_POA-qr(|;P_q-j~HYwY>AiHVr77Cf_$9YGX#K<b~}o^xv?Pzu1PD#IL~MB}0JhaoY6P?A>kI@r|z3vB6%#*io@@U?QJ){2TM3O3m_v|C0`%WlFw+^lVlhijxbx9;PD-zk&^?E~79#8M*!8CY{Dn<$pbF-4CsZozo(w{g;_XWhyXNd<7m$tx*(d)x<(%dsn#C?;1fwOcugDFGmW#P-#KWZ!Ac0knz`SR)ZXYdB;%1z)=Jm`anO*BkSdeBAkrm*+#%Zp}1{OwgK{DYjv#uY0~+wZ87%>3@$!iqk7mZ5vwr+idl-(Ur4NEZD3ms8d!Sv9qIXN)!^>vlX<W*cIAN%06jLrC+%Mu!r6Ix*3FkvI3BSy2wl*8nT$CW}>#NYQ~qQb)wrJmesc0nMkNTZ$`dju&UeUzW(*=6>AsfL-QnWl%h|4rmt|AKY!QHlbqBfiwRi+{KFVP0|WJFU(FZ^OI3*tW<8ztC%ZZv?!~cHx;Zroni)$rHHku~*2dJ#q*x$?DVVlN4G_0Y&Q=OzB2}?(>0@nNqOhczjL6%5YOaB{zbf3LZM2(XC8F5SY(3g#yEfEgYfQzH'
        b'7TC6;sMJw5r2hJsT8HK(cAqS|-Ipl*+i;Cnth-9Q*KHEkT9RQUY~Rjt=iYfKR&~~ql-o5m4Na>lq|Kkn@(t@S+O1YOWp114oQ<hi)Mc%keFs_Ae-qZ0tgVe(8B8k;A*9-~7DZ~sV3ydf=WUiMw$y5~4FGMM?yk#~&5gHMOwd8OZL(I4L82^FT6b38>8<A2+QzI&VX3QQS+sf%m725ut;z2N^H-ah1rZ_=3JVDoFuT@))RP@Q$ARe|d{)VzvVG#=1Zsph$GT2}Nl-rO9FP@7P_`#;-H-2~kyxH;fjY{c-aETG?8%NwCvJmC-!Kboo7QN3sqV?m?69kK0r2Bb*OB5VD0t}+N!D<t^KjIp$yQ?6teCJF5|S3wYVp@?8k&Wa7~79*axqkhqrlnyJ>7%c;j=-w&F11@vP~+AD+E?7Qp~}%8ZaWkQIlc;4dFo)9qO!xuJCtZoA-OS#O}1@zC&@!MV!~qPEACgUi&X%O5e|j3EhCj6V8D7|DLaQ#r9J{rKx%btx+w6Ge21laT7|7PRN@WlWEJa4(@}?f)slk*Sy_+R=-iJ=Bt`UQIzj>(Mwe+x2}+Fm`G+oqvjQ>a=$KHG>aO@S~OLQN)*^wfRh?FDTFjeMhHxnM2G}o6!hqA0b$2e%|N|VtS6E)*rYW|wvpCuvpVQq!d4W~C+#I(mP5=kA6gtM7$E(fZH_LEo1-0Lt*WwtSY>R~+OmeVnOTW3LsLspA!#hd3rNjkqAf(0prqC|f<*!|>qS&?MUm-Bf$^>=l+H}QT6L3z5d+9)FIa6sN;GTk-BevBAk&r6iBiN@&DDy4nL<j$6fhGADA_HNtw#PWa@Uy;&E&S5Nj8?02vz~+MZpwF6=BKWSWlTdc*Sx}8TFI|1_-GGQinAWg!!Jq>!dNMQVKzBs!WiU>?7H*TT)v#l-4b#w5zqSi(ona_^*w5mSWn?vslqdq%A_fIw>3Y*TxI_lI}lTaI<e;wrM}du`j+aU^z65L3-8*<q9JjecjiISevZU_ieaEzb(17lE_9$kp$*6Pc$oCn10-eiFW@iv$zvo#kr#-A!fPzzCFT{`E>29Vsbk{rk?8NjSGcS3y-9g*%UypJ5gpD7A+eWE?O$u>@E4K^H{WPh}t!>Y*LjQ5oEL(H7L_)!4YJ%nk+(zi8egxy6)4Ote9Q8xaWpw!(v+Rbn};luL3CN4yWI*iPSjidf!78Y29Vh+JD@4'
        b'bo@aS`|-QGW^bG1!Wo1VL==cpI{`1-+8#R4!_36+D#b=MM5*6)1Wv7%4I3!{^(hSVA%o7P<W3SIG8V|sJ&rXRUevUxiHps33M3RcfK-aQBvi_qAT$?<K$|&3r?~BBo8Fg~4icfuEF5j8d6Pg<)l?|=-s6+|?WZ3lG(|wHlt?PbEJPN0YB5Ecn!^+e-d#;FvA(|dcuo@_{oAR9q%er03GZ3&xo^(uC%?Vq$t<mviBL+05+22hLFct8p7-6+K_BDy=z>N}$(r4ASIx`b??wC_9D<EhdYOx(6^XW-&IF1qQHlc^=TTmh?!GR@IWOp#_q5(PU{pcEqN80y-msA5QAz4=bS7zMCqK2`)7(903=^$XY454;Q^f}VY|z7gJ=$tRRLrRLD?4RQY^xA9AuL6Nicx@83nUd`d$>0F_VbK**n2TMteE5G`ujGP6k~1khP0*<MK;&8=yN5is@lT0tepjjany}GG`8UO!iu<_f&&0=u62-}p4>j{9Q)Na(9d0N#>d{h;X=`;*R?vp_^)^79GMH&??GgjzVtV}6nI_&_Xe{v?91Wvfs7HJiV99KreD6!v$yf#`@y~2JNZr&@n?j5Zl`k6gDyRR={(KgYUcRar(EW7iOF?c?2$>YT<J}-k5H;J)Gm^oVdbW|D2d)man=;5t-pQyuX*`W2=Iy2uD3kSm$PZQZs8H1T3S~%H8PmnE}~Qp{l^;3&Bl8l)i3k3SfQZ=s8aVckz&c?1tBG1X}Kc`mhVdA)Y{NN5xzZ2Zp~{%vKa*e%)M`himxdrv3$VHSh5~FPCCj3WHiWB<)neTV2qe<hrRD==-*f$Ov-Jj!|9JY9E+zUQZ|W}l7wI?a#$Mm%DEpHpo;fyUR`9iG=!l+Bh3`*6-8$S5+!DS@lC*a({(Z#Gk_6dvGP#xg@_`;*p{SKLC(Q>_8qQQy9)PmT;6YOjicvG8x##fs@RDYTT}$D6a~WCOIj$lrRBYPJD+#wlq2Ksuy}PjMMdySEk>I*6o)6f-sH({{$IP_10{{IY!V`=ZO#;8=7V2ii1T_?NGbJ&fE{ciFoyOpBA&8V0s?@r`+ElwM|(mUkTs-O1S*?Q%4)`a_xhe6K_;-K?lr~%>OzRbHLHlAv5$^rfmZ|}f<-X6GuDaHk5iW<%4!8;ZjH#Ix!UD6rL%0?0@|r-QZ@w|v0D4zdwne-woQv;Y*bpZY)mZ?RxypSwy4`+*fA9q'
        b'5N%SJmL;TCWn*NGm1ogiU}N{RQCE}9%=Fe5S=zyhusYsA&S4^e3lRrD(qWkD65CK;JtT;)P&pzngu)8|G@F&q>$NG72fMS#>P~Bb(86M)X^V3080R!nYBou&jkT;-@?OPfsgfxL4FFGO%%K(xnUrKj5C$P{c5ha`{=3~%>r+c68i}YBTT7M`2uYa*`IUK>H7Ag}s|gUriR?&d@{!~W^Nxg|WadfPu&7l8`GB&w%KZJ_R@LESQ7xF!O(~XNmAdC_P2F_03TdW8j4K8SmRC$FKqk<H(<Fym_1pN}4Sq)5-D>3&${CV2i(f58w;2h(ZGHFN)}v17)M#d%T~jt?QM43fKH=SOVNzI`Y3A#fV+xSkVqZHYCNWEizMGu6C#@Bl{JUvy&2!}a+tw0Hk)~OhQdJf)Vg^+SEsEG$(rl&fxTkK(efxay`G(5cTN_pLE3kUsboHj0E&20n$eO~6ELtmT<#}g!HF<!Lq}ei&qgdLLTM<!3x0{u<?YlbfG$t9$DmkGKTNEUPV$5wO)~YqOHlmFhlNc)s!m&q8-34Py7}=3yRyGK+vPPmwK*q#TSlcp$*tLzQF<7A67B-U_gKZJEjAK}`YBo)+a^y&A4OzCzZ2NjF{(JN3eV7jjF#w)BLqHZmA22H=Nm?+!b*rnpicl6bTBA;KK+vR_2}wrLGMi_9Jb3gv5_PuS8CJEoEv{=tMP1d{#*i@-$}c-^w#v+^Gd`J}Hj>z)lB`l}n{8uj5TLRU7Dz(w%cUxku!Uy~IiB6T)fJ*OirR?Q*xO{8(bhImsfBD&sg@?n+LprEDYX@{Ye`v^w5^FtVA{1|O<0Q+sM?LSMT**r#>Ul)P*ht*i&}NterUYeq^wBHtd?pCrKT}SRBJ}jsMJ{1WX9OGh}%ZS(X3IiM%x=!jjdxAD>GW7S}4#{Vzz3Dwxd&RK~`BH)wbJ9Y}SbetZEWTnN6vb!A7Q23fkD##@MWyqZXky)r&D%TWY~uV@nOa+>7oC;i-_}tRc^9m`obvSu`^{7Nk<fJEy%~nJ8N4SFCfb(I}O-L$;TrrGff^dW%>iB#Q<4keP-bw#2J!>Wxaxsr&1&dfP%}7_7x<(B|Ik+@&*#zvTZdx5cDCExYmA)Uc-2gzL5_-qz@Brfktx)HSRNRBfYL*xJQxQAVw}>uokRQrYY-$#$i&>`&uW=J=Y3r6MAdiZQeypsj3e&NFKiTI**aN+{V)'
        b'wQ3UBmdhawaYAxVVS8yLKa7w($vmElkIQ9jA5D(GY!9vO;~i|E+D(<2m8inD)Y#M?mTp+j%a++`sLZ#Wsob`(+hQFMoWYJd6y^($w#+|q^+R(*Q!*$b2*@mpB5$?Q8~E}1``a5F!L`PFJRAt5nw$z}Ylp9QZb)VlcfW4?)Kcr$o;+6Bl0kIl4}y)ujUb_pjRNJ(dh(mWk<YfU9GGHUZ}x50C~D7s_Vu>KVzikA6r0vT)<fh|wT|`7Q9Y}uckd^)elXkSQ>_nn&B?O0wp`u!bF%k$te-OG8x3M<x6_kW$_m|2xIGqnZ+oqkvfJG1ZD`p|sNLLjI?Q_O8&GP}ZK%Sw6}1CtF}vL>$)jx5Tiwm?dgi>v-FwzH^Vw0|T^mMiMiL^$6&j>1V^OudSlg*)*-Rqoou<W8K3lAq(X5sB?o$S&jVyvLWTauJP!{a2m0`_d!@bd4%|=TVnW)6sqgZCBxA@)pU0B*w)U#<|s}?Dw)-6j$Ya0t$6pCB-an^d>mif)e?rmm`ozz^qVyVX!%21uhEzZe@b<qhGM$%MBW<|7EDlt-Pb8S(&BzJDbV=0xk)F?}6irOP+#>HFs+V1CZT&~C>B1~!x7{qO&v7*t4)fTZyq}8+_OH*lPr3<;YTNSnmZMIO^RLW&yX+Li9fA#CdNLzokx)m(ei(i{u*p_Bj;BV*peZ6;GVo2L2h}gEJify=;8DkqC^2bG@P5EbA=u>{%eQG|gSIa@XDK;!cC5lOFQ&_Eqv9eX`D(pUFtCdERTU1~w%q@({yx%eDFo*_CCUZXTebs%v-MfmuTo}N@#tmNQTa-b|iA{uGb=f8xD?Mdw&a+AM*mTNmMu?4Kwq=7wjY&mOiqW)atq@fdV$xcvHjP1OgG?h;kn9?EG0DlNW!p)LCrDXpqWiY6E)E=N!i(Yr3JR;;lH{gWI|C{EyHfM9^Q9U#HjI-+ecj!1NX>QIi7KMBMy~F6bSZ#Z&AP6ZkGq>ZhIDO}lStV%qS|aWQ!`^>ZCgg##ba6{TM@BiZGdf68v|(;)YvN78r3Ugwj{Pf*hb1LWR0P0LupmA3fkJ0pvv1&D{3`t%B?M%6_m=YjZLczR%IEFqL*gWTL-^)MSD=#Ev2+8WG$_sZB<QS7Sm#twHqa{*fx^dM$MZVgK2Cer5U!YZI-N(+S?ULMH^w7+BK~cZJ9t;Vy^!@2c`%1hiYFk+8vFmn<87kpF4hP'
        b'`&|z(56btvU~r>UDETQnr@0gu8!dw<l>YX^3M2Q{CMvRXEWrv^?=$)G`XaF~`O<oU;v2I|NvB_mix$41Fdm3wIRF`oGD^TjZ^!2R=fS>$aySJ?ug?UZq$EejN<<nHNNq(zZ5Y*P*0HsI28R>3!Peo{`Hd!2D$X1$grAo+i4L3S+j<nf?z_7(O;N2)V%}Wb+PR`FWRYkl-fq^YEv#y=S&>nyDmASeW@-Y+*^6kcqb9YBSSuR*xwn<h`t7e|kyw)$$+5iLWhti3Tf4AU2)Va&vWRJ$MlFpZX(?c)t(2i6nd_D+iok-!0EAM0!<^O%3?yPj9m-7Fu%TNrL-y2ueV$(HV~pZ6w;_$-bv<Y%D903G>Q1}07L!s@jg43;DH!zGxnY&EvDS5rt%*O_H=ucDtlCHAovkZkOxd7dq@kH<rfMo6*wRsB7LutUHko3RTY1H@0Tfh%lxRYhO^voKV%XKIGMcp-w$DAsqq~i(V@k22)x6w|i)!Jkv^L@VZ;@_l`C`V6sts7%RfL;r*viH$7+R)_8YtRB8Y@&*0yIsftu2H2?$(v82C%DbsVhZ{K~Y;{Y?`Gi+LSh%N*hSpMzWT$m1`E((OX*zY%66;Wlf<iswU8_sM<+wne;Em8`B$exk}BqST|aWSq1NOy@j-v&egTsWrDG50UC|9QMT0;wT)|=ZC5dqLP-@G#@kZ1qPD_@%%-5MV#^`1G}AEJRPEVHwq{#K#9M4e)HbHx*JPrUNg1M~*_enmsy5m+tXZaPs!W)u){5BLEw->mOEYOis$`Y6DTJFVVuG_)i)Cy}XxUM)6|zmFZ8o-vZ4IOwDw{;MsMZ$6SI@jl*r{zQZ3S&uWeVGDrp@#n7@(so6}Ba-87!uWSwm9-hQ)10%F=B{iL#ZOQjLW&m{!>>S~X~(v29j1+9PaGt(aCdV3y6bFj0+7l2bJpR>GT0X2om)AVZqS?TxD25@1}4<g_;0p=(CeHj81jQZ`D_ZM17*qR?#?v9xOz!djrzCbci#_Nl$r#>J?DX>CQUTCI8OG3J%1rDjmY3|4GyYBgfpMkI{H*0E6*+M>~D+S<iMtYX?Vu_db**3q<UVzh0oC9$@PYZ|tTYb+>%OEfZta`|=VaWB2(^{UjO-F7|Pqb0J16cbS!dmXjbuPWsX16TEZ+B2<plv{h+cbj6_O+;%(Nkq14+h;-6!C9+OSg>TWxofjOcWA9;D^a%d'
        b'sm-6xtCzXjC^QsBXw+6JHj`r|7{&7CT8hTTB-?pwq?`Enx|3!@Dl5&(Jl!zaDn(f)>A4DRsj#dvwiMJAn4wLyvbHN4S+=3%_q%PPt(0Ph*;_SXSPI#_W^S8M$}Ca8ozjymCdRQws<DlV!M<ANuv<iG*vc%0VM^5063P~}rW!4yXr-Eh)LZ7ow3Q3g2v!kDZlPeTlm3|Rd%_e()nITkJ$dG6r~-tAXJWzAqkj?9dyckRky2|dV_J~fH6U$CtZj=Gl}%VFwsc|9O;|rI(Y<5wJyUI@YCHMC=^?1w#k5Vi6vosj)Yz#o+A(db`c}Ij){U)%*;Q;t(%Kspv`x0DicD6GvTbDAi)#nvu0~9nvTb6kMYRRB7|)iiw@sv0*;^D=DTQsQD`7=o)tXJHCeg8zCef{^wk?ZjsYk5F>l9YmEwoC^n%dM^y9;+Ke*E!X$k<Q1zjP)*g2)AA`3$Z}l6YzJ!d>2TZNK$?p;X&?$JTljBH5bJg4s)A)fOtRCRDMD02H25_R9#WjGw7$Z6^@h=~W_Hug$moTHM?3t_`>?R;*}sSQHo8&sD^1^N7ugvj&C@sbImM=X>2JmIER%5mHMTov2E|U+4F-z1QCyanr&h>9Sa%FhE%UyM)lJ@qte%X{$0x;KNz#Olh+(H?p6y?jHI5%(wIBrDcCxo>^1REW{ZYkX2u-DhnyUchu2*{`~Su#3WcKF&KcGJ+gS>$-{PDxu`@t0*X{9s;WhTk!NRenP;bTd!Fy_LyVBXWEL_al+=_<MV6&oERwNmirM{`cHi>ODzIWG!v+`)5lanYP?qy>8JS6F#6*3?%#5VWF`+3UW)#S!5k`%%h}J1WD6$F$k+os;b*kv1fu3D6kc;z0^`q8Yy|Bbg%8?L3qV(J-$@-e<eCGY{dQ8klg)G~cdczS!MT*6ml&jk>?&ys~KsGit^Ia^kjg}Re1`-IODI~;<G6EuFMNFEL5u}DqDUm3kw8{+xZ6-q$g%nVGdD`@#n-}rfhDNcdj6@Y=<n}BSsdb`AvLhkvJH6Q3d)?{Zz2S*UVi=?m1Ql0WJm&!2OSLE)+bN}ret90H8c0ln2_+GlM2t{2H61#{>mq`qoFGgjie`^|yk9JmBV{yiy17pfx|st;p&&IR%8Do{21XfDXvkqPV$c*(CQ6BvNuwbp8YrNNks}kkd3qyBbh)EpJG$P7HRmvhtYpk5?)R$Yqif-)qTNKu'
        b'Xw;Edw#jW4BrKHDY_?4rjTNJ28cR`&6hvt)xvQ9oBLq=n5mbaw1~giWW-!)}+boz38Dc=#v1ZCG&Dd;MsZlm5G@D>(vc2{1GBpw;XbnvzjF63!NfEOpG!aJ0jhLD=k&>BaGboK9vJxnpOw|NzNC+k|k^)T@W{eSvzc))7j8Te@sd6CIjFUGn&F0M5fTan9g`>@KioCgME$bflwU{Lok!>VsWFnx^kRkwRD415Egqe&}Y8j?bk`&P_S^*<y_PTr8^)auy>JXBPXp)LRk|If&nIf1<g$gE&iD*g~T1*y-iY#QZYD8LD4J9Q>mO^SFM6C?ar36utMnodZ7|ocZ$w7lmB+wv+K5KmPk~fy=YWME)LM&|>HjNU1Sd_sMVMQpU#)~#lY*1=!u=BaOUrl~nd4j2>L`2ONq%=mRWXVWO!HYB?_uao=a?GKA{nzQP?yr(4WTHm15lKwVM9j$dbU<uHH58%<-r5SX+9v84V3A;ep)|4PJlCZOL5z}MrfHfBA&9aV(8F@Bg+UcCh_*BuG+xV<5?k|;MvY_T_qylL6f{YqNdp2QUpBiLL<U*Q<?Rc7-+H;F^Kc<2%H|EA_jG|++ZckAML;ITkV-ayv2BV?YDF}fO^_m!YKo?9L|Ql7x-@Kum2#xSQ<qHoVDkx;p5(L5>22DPL}126f~g}fE!Cp2t!~Sq82+4$uieQtFPiB{lw>3|H6FJ*Rf|qkX`_|h(&0!ds1)mv&0s0~oj5-2O4EDFzcwi{gm2@qqC-Ajc_T6V<oDgXUt?mUMPioH#iJ=*W3t<$cYIUbH<_PzR7D!2NmLOUAq6FiCiSy*nuf7$sbf(^klHPaV@x)vF-0~sy6a;gq#Lf0R3;TV43nIWRr71pXve#;lM%Zv>27?kshFfx3l#Oc3X{>%rKm4+c100ENd;J>mxV4Pwv8xgd9ORNMHyPNNwz53v6Y!d%_bCO23AqBn8ZxlD$%dYRoE0-jf+JZ+9-{XOjSXtHH>1kV`Q{yix|{nXtOG))+pL7sMgpD*|lsG3e2L7sYZ}en`Ji2p+WR+vbMF#*C^UCqS&p2V^vfNVzw2rS+y}tRqhJxlG?qh*-q6?%AJVN$~ILoLuqCxDp`v~u~cnhwvCGOQMW3MwHrpF)MDB;sx6GlYSlw^hbDENn0iwv#EnYS6|pUiTQ^%eY@n<$O<QzlO{mRERxPB}7AZ7Qw3{1L%}taFD>lV!'
        b'me^KHVN2TVi)fXaRj{@wsx_Kws8bS2vKA?Y8j?2DRVK-ev|2VbT8(1GirU0zHnC{7#)>Ut8pe%ijfSnULa|$Hrpjj2WRR_qv~5t>O{;1q%QdAVR9c8kmbOTM(OM|9R%QgGjcsDA&0P+jsaQOQ-d2<wMU<Ih&}?f7VyJ2q6rd?vWn(Frp|n=WwwK0sqh+jH75k0QX*C&DjaIko^NpUGrEE>9TN=w^Z8lcIR8^yG8)(?nSfa7D7DEyh32H4P6l9QCrbNn%X(}MasM{47u|!E&)r%FftRz!f8b-=(Ov1L?7_9}PK~|6THuS5@`cJ567!y{LOre{Yt0afyfn7{W+AL}`)=MljP(Ugeh@~jZ)X_qU5D5)2qS`_k8BCb68YPsF2@#e;5>cfwG=WHIEN023MoeU+!z84Hg&R{6DAI{olO(1!iY#h0YX*ufGAN@_Z5V{r5Rn8G5LBCJNP?0=jaW++6k^F^K*-WWmMqeu#i-O!S~iNZSTtC~n>4A3SzwW%lL$s;#wsM%X%S-)6l9sUqgdK0Efzy#MPRW}MPn3dHpZ<Qjg3jPTM?)W5Frs3sHmva1eq#JQ%{-|*sYC;TT5BAEv9R1T8*f!QB*=$+BImkq^LF$wlx)?v}lS@WvJFI7^21#Xx27~EJ$l;wMI6KTWKiTHjRy9D`2+KY+FS|XrhXWuxmw8s|8})1r$kRY}CZDM2)L86xz0BEt6U`0kuUNV?<b})@CuNw$Zhs+Ob<iYZlfvv8b(A&2*9iv5_pM649}=QG&1(W>}#TG-*Ry8%1oxY;6?HQBrGCNl{o$VzIV}*v8n~CL>aXq{S5(O#y~dvOrd*#R7-o+_co04WcSGO2&<2XepW}^3R@gP_31kgt4D!-5a!LSfeQ;Rx4td^v%$d87;7_wQN}^TH83E&(~((LsK<n3emM#kxjJH$&w9G6&A@xsFNYD%~v)wHlS9jGx9nbLu%X89c`A5?n#|vdd7Ox#bH}ZHc%*26^g}XP&Un?+Zv#vv__*CtZj^GN{zH=q)Nsrm{iGm+GI?&#<nXIM3$o4MzI@4lA_x)QV>zGZ6#YJZKBp~Llk1EimgqO$|%h>S~D^Rux+-Akg{!!XsFhSD;q}CZD`b+MXP+<m5sD&HANd5zlt{6`R0-fQy{j?)+=f?8&QI>t7B^$6$X-xVvAp!S18m}t(4EpIR$LVY*x)fR?RUQHpaG1Vkp%bFheBK'
        b'Odyc9v5OeAW-_r>En=~&MNvl5$&_OeXpK=tklHI6q{0j;OeKv$w$?0aqSRtY+BPd2M%x<Lixg<ISuGZzsI*mtHAQIFBASh9skT~b1th|a0a(;%ilm67HAbp2V%0FCVyM(?RWglKW(L^O5u)0RQcw)2ptMwLMYUkGL~4zSkt&Nt5vew&By3o=HL<lpYcpzQ#;Rc(7Nm;BQDU}~tZPi5EgMF}P-=|LRxN0?8j`eN#>E>N#@j}S+Zwhk%~7KzMzK*QOHsC<v5h5*Sk^3R4N)46V@51iF<9Cvjkd}~YB6kDBC=SlTNWxRN~T(kt%C+RmCK2kth&$776UFe%eEPn)^?4PXxJ-g*4kQXDx%tqShbBp7TZSEjjWZdS|~P(jjbCMQdlj%vu<tqu2EmTb#slnjUW@TloVa0+Hg)Z-FHYP(X>=z*wKW>ZL3#muGEdCvJI11BDRf;TCkRlwT)=CsbOWdcD8P|RsyyKQ9I-BeE0F|>|V5$^Hmnjgj*=KlG+Wf?eqJ6zN-78TTZVR>@*}l)=B086d~P7CFj~mc_nO{QEY6REu}2P-nt!>n+90eRkSN+(N@T|ji9!pV(e1wEt=eO)nl>099*fDn*)Rt%a;r`tWc)eN-<kz`suS2Ac&%Z#RYg~wXJ!q4I#XqPi}AZ>GDAX-qRs&_3x>99`#OVkk3|~S)5EZE1zoj939{9jtFK*D0h<B`G;%58Y2uQ{xuK1EG;~7T`6ws({*_3*fy7>3M1A~;#mfONU;x34{-!(-Aqe!-{0d$HeS<teqY#*Z!a~5%OB?QY5Bt_Q!{hS=y+xh2R`^`@gdiJ$9PJ~M;(JUi!Rj1Qrk;m{q^c>V|weayD78{Gk8TPj#@3VhE?-h(R7?LW12Orw_EY|oUfS%3UbO`q$3$HxaSo#-wzy<lqTIBzMMyjA@|>D$Ek*~@NtR0`iC6<zs~o)J5zhP>-VP3zFZPlBTO<x7#elnS!{gYx;Aau!rfeFoz`KNVmYih;|(2Ndz;@u@;X$}uW&O{sqEd^-Fk+F5sxh!Leq24B(fM`Ebw4zGA7My=bWBzhh%Shx#zwazRR@0G)+3X^3=5R^WG`R%|Oz3!^^H18ybciw|dM^xh{^irn#*S<*xtdm_C0R$rc~h5>yn4uY9z8Gi;Gb>KvkD5EVixGc$D#igG^K_iWoQQX2LIVlWn4H~Q|dH5y3OvoWJ+QG#uatdXNsM3s%1'
        b'i!^3|X%jG4ouLz<L{hPDgn<PC5pbe45=?4>goqdOw?O&V)T+giK>=6;-qXwpIZy(5s;)-beceE_D9}_^jBR4YY?ic^Efu1(HG-tYM%da-6jDY1or$p`{(SdO_}>MaVAf3Ce9>v*tcw<?wuxtU>SdJ_IcD4T*dDgnrlFZcn5~*vl-Agz5(>;IOxN;Vxm!}(Weip`_HER&YS>mKvPK#!M%qnS+AWQU(Wz|ID`g((#>=}BD{M*2ZjD7NHrla9VocleB<)SBXr{rkyHl}jlLkU8kVHeDebnKj)+j|Fq(%d~A|(Zhj{BRPJB&%mS5u}EOUvu+-+NC+<ib|9j*ZJ$+ARs7kc!;fx6ZN!84d)Js~|gQp`s`mF9~2&qXiLw9kHa9$)TF(V9+3lDm^Sk<o6&U+zDc-Z3Im&8Ij&)I@qG9t$o&X>E#paP+VK*-46e_G>k!EA`FpV%eAQ0vHNaK_=j6%8ktR%x^0}BDBayGD_~h6)FokngZQ#m7$}O2Cj73oq3aT(TEe!{+j-8}G*!*6TNt%3cB`nEOl37GY?@7%yK)mw?Qo>lvPGjwk!2fVq}s#~z(Wa=h=qy*Oxi3aq@p&WD+3UV8yf>CD5W9;5mO}4W-^T#HY!M<#w?o})f-^gtA9;g(PF6CDI*kOBGGKjBvh29siIg=#6?6@LTNU&V@B4Jj9AsNi$=**SW1Mp!&4h8ZJ(DdOv<B1x6V{+dhXVZ88NA)qLwRAZDK1iO&HZ0jUYCS6lyWDS_+LA*3qU)QWcEKqZZiPXtf(uVA?cQiqW-=gKU*Xv}0C~)XLbRjH6bp5^4%GSk^WTM#j_@OEX5%S(Yj_8qyU;ilb~%VA~dog2jp}5NRuFEuxKJtzs6-ZK7<WD^YC|Hpxj%StIKioo7vy-8NE+rqzWulGe<iQJGD)rcs$gVOgnzQyE%;wO~_WN@m8U+cmX7*iDLEq${;8qBe=vovBTQJ5@Fn*xPNfZ5G=W14cHBV7AGEvY4%fHqBY6!CN+EGJ{hxn%3J2*j7{8meCd3R?BN(vp{QOD`3y2&DH{&QyWtyY?jMpOK7Uu6|_yT!m|~&%$8PBnOkDEjkOlkTC`}Q&}>AO+C@ntYS|MpOlsMhvlMA;)|)G0u%TO3V_Q^P6op2BtR$tjD1_5AnUq#BYyq{3nUaiAV#I|;+K9H<En>-{#)_6|*j8_S$Ejvfvas5Tw#La=L1jf^sWo2b'
        b'9hT8+xVsIC%}%~`wQCBjgjf=!kWm<PZmch*0<n$!Z>Fo4FMmDlwH1p%hT0I-7EIBLM$Hn$EXG=<n25=!+Sa31HqAvd=<973Z7u5^GyW#?ZF}pkCPdm9U@DUQ%-QLice^m@oouC3?(Hf!MK0a<b!^p`)YvO#qivGP238uj*i$GdVzy9iMjBbD)ru=sNRqb9{;k@ymcoW_k=J8wV#Qe7{Btt?I!j3AxsyRgsY@1<Nin5tR)WT91!UN?Suvp~(GiVN6v|3A)NGVxHH~aqgBuiTDWsO!l+@q#_YYe(T438_V`?o>n`$=EwOF<jWwlb<{dYt9YFBAZn+0u^odcHHTRn2dP)jNKmTrqIDN1Zp6jo7LTW9igRcwhYtUs1<ukEdWOIp7-$kh^KY?`2oNHJ+;Km&}Tu;=!M^+1&-xdoC9{O-zI6>rM-y3xri4aFK+g$GqMW>i1dv_^LAWJ55lh%p6a|8-{aMsKKL_h38>2k&irTBbCS5ENKxnLBSxg%fR*rpCt9nl!DZ(Xu}@civZF^2F^cx6kF=tIzNEOt!vU#)`(o(VJ4RqOzaF^`1gng)@F~3qX;R7^$SpV`31khBFjeO(ly&XxcUnL~Am}lST|siHjj>O{_-I6H{ffY*~WXD)u9?Y-y6#NwqPQVOg~mmKzGz6?)UK>m}A!*_Hm-<?p@ilEfyU#FlBMWKwC0O+}emnnH$cCbb2NGBj*$WVI4nkhE1A%-a%CB$&0BhK;H!FqC6NM#%xIMomOot;)J-H6awTNRgQts7NV_XiCCbHL<i6q_ksL*%?@<s*1*nimer5$t;ba3`9{7f`rCaU^1BqGDwqaBx4pbTNcKs*sWr!D`?uqlUqe(Xqy@_V3}G;rim<C#bVf`w#8#xD;p@;K&`R0Y|NsV)r}iblW8ksRy9Uuqikv{nu{a}8qsK?u~{)1)f$UN#iLPU8%8Y@YB6e~WE56bD`hfU8nCRww1rsFRxD_Z8Y0F`7}bng#iGV4je`w}t7#h*Y;28WM!~g`i&~9sv8dZ<)j_t6ZHq=WEk@eKuDh^nY+8vmV@9#DsQ}idCN|lc*sVnvsWzplsKZIN-kWu+Gf+|+Y*vkpqK%5KS0e9rytas~jiS-55onT>H8mKODqCSqwpP*uKw2oQZ5GBXZH=+4RiN69R24}=CW};7!A7-4+54^2AXQDG+R{Z5%=$St?&S#4QWlM9v~3ASvQXMp'
        b'w9QLuRj@6KX%seA%(61ps%(hL#afCr{yGT57D~aW$`sj_O<IP>pw5k^l5Ly#TRO{3QJHVvXG{{T!}$usrlJ2d-EFH93bQe25i3}bh{n-k(1is?+ZC}IC^e=<MTCN}Z5E9aQH@4Foyr1{ea_oeBvWkvxX1f3>rls7{?9+XotCU`+a3P#%F{RRc4`;xvyIKJ!%!3nqh*nz*wIYHZ6p*#MUqI-i(4CND8;l^O@l_oY|u)G#?=vENNJg@Z5CrPRx1Xijf)u;kXDebK^9C~1cnMN7>gP)69}!N8)PdQ#>EEMnngvZH5rkOjaDpLEuxGT15s-gSwSe;OChRC*|TWWQDUOjipG+nDrVb6t+1@XrmVq5P};E-uxn6SHE6b(ZD`SID`R6;(W0?dHL<l7ZH-2ZST#jkNNSBmNwzA`Yf-d>ZLDfd6^e~$wTpioOKqaH6{{Mk*bS(yipJWeP?jn*8ybsR|8(gTHm1c5x?__yQ*5GzZ5Jmksi>@K#!#X~MXMUd)Fn{~wy~pZYci8jYAZxkn%ZSat5Ks?VL_v4wFya$QH@zBGFFI!n3a~JRGVUkP*Y_#lN2nQQ)00~w!ujZJMWlkYBO(#nGnbo5+IQx#TqLbie}NKrpY3L1RG?CqBhw}St!{{F-k40MxbUbMQs+<1V+$F2C=G=#ibI8EvS^W8Uod##kPxRwLzjZTFNq5OBGFuH58JR+eM99O{`kcT7fiFShk4O8Y@P$RU2%H2ByTDR>Z9VLus~(gJVS&qKyR=B&IgjHiKfJN-IV!7TF7As*00Eurq8ZX>FCUTQ*i|V@qUfQMDUjs!Uim(#F8HQLAk#WpNqPoyBEh(A<sI-D>Em2B1)DM#ZtV%2txnNwy<aLfacdDoUU<Z4g!{sMU?6v{9pItrnv}v|5PR){-c(wM9m(Y-<MAOJt^Ps4W$!+B8M2f-6C^RTU&{79$$Qt&-TRQ*4zAWi+s++OuTZji}MAY9mEaX*S5sQME;FjYcAoEMkpl*)*j_vTST^sKu&E)NK<jjY3*B*%GsA%&nPND8kUKOoL*kV{Il1(MeiSTV$E4g0ZMjp_0a}8pg$<HAGg%Dh)=qii<&5qZZo*tW~uuXl+|5Y!=jJ4Mc4kw3?F}Vk24!D;6!IZ5qK+R268&szNOq*wGrvsxvI2YAB-?(QIvtCXK8SMP_Qo)f-wZlGH}FBWSiYjjA!V8n!6L);5ULZD|Uz'
        b'ih|g*n%ZWfO+l>Cn?bQ{8%DymQzL6LZT~Lp+}oODD3X$frcJ0dH!fO?8ck%jqKZWRQqPPv_dzlwgUe#5AOgd7mA5rU*s3yb&XNsxRl_2aVVQrvIVBhU>g3qlW~wing_A->f}>fM(X<A!wurTguv;22u~?$UiyDY1(NNO{#fmI!TNLTKnMg2(V@#4V%mQZH%~v+Y)LAT){H{r3W@U!P-tH~^O>RbwYCxtHn^qF7m9{G@1keeX(j>zaC~YwbEWuk}HHv?}*8VH_wfP_)Az1_B@u!?1atB)iD%6EqP2Skr71?la%Q<i^5k;7YjT$W#V-_kjhRq6!GFC`6CWtoI@qSf!bWPpdwlqnmQj&9YL_!ikn1v(}fTEFLvQ&^$ecE)THLy9a6W#A!D6dUqu?cOH21Q1Oln_#hvqhzaQH>F%88ITju}V^gnr1-Eq>`k;K*kagO_ere#EfNzl*F=)G(uwrLm`9^1Wb@qCP`lIie|z_l0r!>te5Xf=+X>`h%h+R76K|p{x&t!Vo0!6-PXoS-N`AinG<Ge3{pmkOl#}y$ATI*F(YB4TrGCX3>cR+b=Tgc+4a?YBjK!EBEL6eYt7h_M1o+*ie{KlXl?tt5+fK{Qf$i@2^kW~U!C)jvY0HJQey<osx6rlP}z!!qa_*%5t0lhQw<2op^Y?U7DT9|vSdbtlv;`*M2!<b!HSuLX{MTJVAO1ET1=W5W@!kFVPKeM%>8q#nq(nTQ!%788X~008c-BOnS%@(Y$8pKwl(J}NJ!g8Gc^{Hv~32q17ljrlA8^tG}KHbN>eq97_$;kngm-FwdJ>)9N>_caB<M1#fddWQ58vwz206ZQ7Ds0(;<wS5F<v#6J~}&D2M`7#*kScLoCu{q|6yiSS%QuG_;g4NTkd&G?2kZyKxjTM)SF@21Ln8Ln$c65Q;G-im0?&Wt6CsL}L+SXvQ@r!L}<JO|=oC)NP7piY!>##i{k%`}b2C`>qto(PI`{cYgNVi!wHbYZPcrie#I4M!AjUVvKT%Xwizs%*M<qF(e7BXep3ICQOy0yRMO8@4J_96*9GvL=_<BdrHUG8-~S3!dD`<BxMw4h~<6m)*y;f^5P{jiX<eGzcu;d9s92|V@vMl{hU%`WiQRmnXJo3)K%TVQ%841l*}Z6B49?`xHZn)joKz8F&0gyw|aT*xQZyMB4n8@r84ua3}v9uSdhUZ6H@?-QIG{KGZ`XN'
        b'MKP3CS|u8@X{3^6hzdhk)KMCZjiRFrU`0s`CPpH`s6;6gB9N%GXr$UQLR3_ksEZmICIkx@3kH*5ii=UCno&t?CN+wZOc6{Z)M=JdjaZCmlTnHv-&<UxMUS`5-dKvMNZBPovc**tY+5QTYADCMqSRI_V@8aV0f`BS*r?f>Die5V+*2lFrs=FngA&b{Y>hDzG?3I2WN4Tal?@osrDT`>ncw37-*u@mtbwtlMJB>+C7*Aby{uWK7KTijtVAJ!B{r<1Z`HQg>9(wD5`Oy~ZA6w{&QPY!S)T38)Ccy)dU*xD?Yd`V>a|xcXtfk=QEiB^wlx^m$*r-Cv{NlnXtuP}*j5&$vDPyk8&I*f+9;}m^5vPfHKSIgYzk#IGPO~&Nw#?z(YK}!nu=;>5;X<1if!!|XxdiQvaOJ=)hBA%Np=aei?KGNlN~Wl(;a5U(%oj=GF>sq6}I#pY|2TNhUYYFSgdL`D$%yRD`a%Wrp&B8ZH~9B>59sXg{X}NjiYQ9Eo;r43I$VWwhCdXf|9n1*i&J!t*Xq}Y%6LC+Es-mi@0^MAzanDTN;YYv~7(gi!)X&V%wJlwxY2mYZWF6q^Q{1ts7eft1MAQD`gp2tZGoCVk~IZv7=G7V6CHUTEtZquu*JnXpM@oOsy88h)pF}+Q!-~q}3E#Ceg8tAyHzAHHwW!+DlyCMYpEIyLWcmmFC>AXu(FJ#?Vo*sMd>Z=DE$y8zrRArp~d7A5N94GMd2}*89(T#wj)^)g^p!43lk4D{V<LOKMiKR%K%qi%`l8fulfc6j-$;ii;-LqAiJ-w9QGT37_igb4L74o1<#X${6*son>H*ZRO2H8)IsU#YMDKYBsP$k)bqIbh<K;X)*cdbn=$LOvw=$sM$+KOF^+jky}7$s~MFg6HOW@*eH_~AyK5stX4LpsL@&@GaEu1Kx9o=+iYsIV%4veZLY;u!nUZJY=_*D+LG*Toi+*-&9c@}lu@f@rl!iwqf2Zk)G3;cL{*B7t%B56i$<eui*1cjR7FOywHsj7MQEtoRFxE%Ho%rE5sg|3Ha4O|R+DY0t3q03nMT{@+_Y_@8Zb$%2~#M_lvbjErfOp-+KOXj$wg2a#)_kD7K?2a88)b-sv{O6FcNLIEyALTlT^(Z$uLOTG}#=tHmiQ_w$V|w<!)~Z<$^Y+S8Cjn#*(9K6jd8UV5qjDjg5%fqf}ziv}Dv<6&9e;Mxz@sHRkm4'
        b'(wZ@{YZ{Bqmt`ALt!YNeTNcPGYT1>rmaJ;q3d2!^wlTC@8Zt)Ftrj(u#F90pt(ve<v})Cesy4-qXdv2+t)mu<CMeQcqP8l=$wrfF0$Ph=sx?WdErit@2$3mC6{a$=wksOO(HSkI)=dQ##i}$`jZDy#mXl1avPPnc3Mi~mwv|Pw)wV2AirX5nYEY^&S&9{fVNI)Q*j6Pb#b%)@Vp|lZmS)u$v}DA{*sN-Tqf;s^C5s4}K@g<YW>6^GR?69^p_EqCWU@tUqbN$OY(cFSHY+T~trpa%kWz&)r7gCW8nLPh#*IOvYb8=`ib^#@B(VvTP-xm_s~XldMG+fDqgdKXlNCW^r8Gqv#T#VNjYYJPv_{s&qLD(qVCAJ=nCYs5N@iNZnMwsLS)|^v!m*&O6lF1^V!|PcO%b+^%4enG&7It}6e*rNy4lv+nN3ZejnheDG|G)~>7vsOqK1l*Mnh~7V54J9qhv9PVUV^phDe&DVJn#1FGp3-b8%>r^2csPh@&fI84zmKvFkIUOxak<8&ztJwH7wiZ2*Oeixx=PEKyWRqfu;?iy1a5h}hK`ENsN0nX4u(Kx&FCS}bTOHAci%lGxb-izIATHorAowW6Xn#TqI~#A=E|8qpC&K?RMmSg=r8C^TX$MU>Q;F$qRC#YLnlHq=^;5w)Vxs!g#}V@AxVH5x2vs(ZF(>D!LRjnkUta~g>?CXG?3+eB1Fj$KMqCefnQnl>?Q8)7RYZ51K1W?C&K(iV$gj3JFhu@);8q@>yi+ZK&Prr4xoF}6)(X(}|9BW7Beixwiqu~P!DXoO|4v|x)xF{N0vnr6_HS|pN<MMkJJlu{A_V$rN)OpO&uv8Z*|HA^L+)RdbPL}5#4ixw>uXr$6&NXCgaWMgc`7&K8urYTCqXb2jUW-83uG-)U;{yIXMjBhS#ENvmD23I2EqFfl~8ynX)c7<$jN@TOv<&>bT*&}SNu%k6>tOXB1>ujx>jjLs5r)X0SO!b>|H3e)In8=w!Z(T8^EGaFv%3)YlwHq57V$o4iMxcttxm=Bijkh-<w3QK7<#NWOM3|t-il7Y}77QAVk_t8gOj~5Mltfh<CA4WHM$s75nGn*#F^b3(6@t?-8ityPxwlOP6dK8~P^4=cVxko&qG=6~hKkhLOY-eTp_!IN0z!<Usc58(S!z;L%&ax@nX{m*lWAt$hgnKUr6Nh9Qw5UKM7*v^TN;{bG+I+^'
        b'n<;INoHa($l3OJetZR8z+^l4cYhy``XxfdVRf5v_)}pr9*4i<vP&C#xEToc_D5QxbD=M~7qbRn)v}|g{Y-35J(8{I(f=v{gOvb`QRF+E7K^n*l5k@7T#@qS+cHY3m(|;W?H2_c)#>xsd)XlXf(ri_*n>MIh0%}OonxRdNBSbc(ZCe#+t&M2fv5AF>G-GWQ5HnLU5oocaMX_Qn5k(p(+KHvHGMQ{qRARJLSv49ph(OdqL8yu~GK?77h%WB#?Fm|nHtDx2io`{<hA7CGCQ~5{QYfN|B$N<hDiYRY8D%9H6wGY2N>pu)whe-<h}jm%mde^xZB%Wss<dlHHDb|iAgrb-sLCs2Q)bd^C~7jBDVmL1jg_`pw!v7{h>ffiZDwfOR>Xppu`Q{JkgR29P@@#vR%vY1&8sk5M%!anpw=~G6{w3C(Q6i?W=zSe6jmrQXx2706-ZH3Rx29V3q=r?qg9PnN@R*9k`gO#?CG^;EmCY+(P)a$TN(pf5n#!!MNv_xsM?KTk!u#CXsFPJHVR^uvbL;Im4!7kN{F=>qO?)6Y-qGaq>ZL%(;%j5HjyI+v62X*Y=xk#Y>BAGsM`#r(Ig3N5QfD@iyIY+im|I>S~ZG|ByE7$D+!IH$wXC2MWUl*BSg(;){2crBSno_ENy^{lu<>hDlxVTXrmJ-iZoGbDYA@K%}lDyrYK@YtZFrjMvWSyNMbZoG&0bJ%2>f@%&in+0>;`kj9QFVGEuRp)N319(GrD<Hpyzn*tRx}i(?crjFpW=Y)Oi-qhN}n(n+<5ptdy_+9JhCji}Zu6EaxU36i3yHfFR@6%n#pF{&*k8*G*}qR3>`Ce+G{Q5#H4AuUoA$*ioPqbo8}Shh6Ev_`Z^TNGnhu~{TFqNIw(j1<EfiYUg#qiHn^+Z!b_8)VxXSkb5qRy3s2i)6DBW|V@Mh{;W6Vlj&$Y*5)C2$2aQWYLn6VGxRnqB2n?lSC1W8zU+tixU$Pj7X5MBoUfWLYp#*fI!TqfnyRP&6G1SCZj=$G)a>HMllhMNNkXr5jG}M5;kK|2@4<;B2f{bBp@XkU;={(h?^*z7@Ct<)KRgqSu7<KnlOZF5(`@z$yFg}#kGSPDv~sqsVXfSVANtD*s*LyML{MkRVhLJIHfa1lWj)GL~TV$Mx$d<sFI5{ER0ObA)8#)^7r-Fs=BkZAV_nzowp_-09+mAzlzxd5R*u!sUTF_1#Gb3'
        b'z{ba{^m_7Y+O}j&qhc(@VKHM=jWtFrRA@AoNU;)F(2!(|no6X_Vu;ExA*fVfq>?bE5+Y?V%P3}zng&d2=KRj#o>})DDXPV7N*0N&wMNmbQdqKLEs;dq7RJS5AlV9}qZC6eiIh@lBE=C@8Vz0dd9}(DTHPuPSjN(pWh8B;V9FYzO=Bgbi!w13Rwy<kvmz?eY)MAi#K;(oVhW;?(q&Xuiijwq5ooMfjgv@5B()NhY;2l<(wK=8Mx-(%V`$i@jD$?qEfpD&k_d?i#6>2POtH3ElNiC8RBTj8W(s0bEJ#pVK(rd7ieW~Hia{9w#WEujODtlEK_N<Jv8)vrQyj)4L4qhHA|*<rV#OO4HIrnrQLK?@i>BmlgJ7(d8d0*tZ!O){;hCWpS~Qx`Hen>9vHkttS|cTmVv>!vC>6A;-Po_s@17>HS+f*vMu^ojR9U4JCW_4>!e$fqaM>^sGA3v?9o$PS4PwyEu@YlYR)Qg$1%!h@1|YGB*tA&|RAMSI6Hvz4kwjt)YX}Q5nPld>LegTIHftIJpp8gGh{T^J?jgEnI3_qav)eE8%aaOwl2kvP!|uMQ%+!8ZL5*qw<3%wj#9+`&q_4Y_+U~fF%1x9+rbbFtGUnVZ5=pUXHcDZcQ3PnLV8jNZF_T=Yn@SQUGZ**QDAb!+v5b@x8K!L%k)@MNSh8#p8cP04@8>@0G@BF|FafLO*f7fylQv^WW(FdXlO>rZ#FkV<5Krr_WoV;hqDYyfHqk~&EEO84)W&N@%nfZtsMxG*R2xX8jaD^Lh^iur){AUxl$k3u$%A7}D8Wpq)`F<ok~T>bV?=BKmJ+C@Y}tcGB1gM%LeWKnWRg=dW>IJH+skyZq>_;<=JOtH5v0~A+exvutc<K`z@m(;lv5g;SecA%Nd{&kLA0AtD`it@W>zgFAW&$uSut&+5QYe>m0=AU*w)dlh$|Mc8)&H2v14k<t4l;;p-Hx>n_EVrN{HCep)Is+TWH8_Rw}WZ4W(NPVA-`)*ftYr*rl*rLbjU|X0u_Y%~)0nDBDu8MKf7wsMx_;lTjLtL28nS+a<A$RE0$wM$w?!#c3)lC9Gn`B-o2lSqxSP*&?Qz3~Ef+TEZ4IXqB59G!z!LN`kSbEXx~E4VhxH7O}8~iyElgV^Sreg4rZCEoM=u+A2yyA!Q3#wW&sEg%TCEV*q6(CQ2hw7Bxv4Et6I?j7eiuRg%>eh{;G%wj{Bl'
        b'q83&t(pr)&ijpHRgJVzyM36?Pu?C}LtjMC!QE0X*lTo0vHAO~@Yelshqiq^BNua3GYz8FM6j<6QOKBjfVGyNi6`Hmws3f%@uuT})r7IdJ#k6c?6s%-K+i5ix#-g%qMxtf2DuG6Am~Y~%nkpeEilRiQHmD7ap(aew12smdsLdd;S(2KK5m6DbsM<0n#)!qXW;AUErk0}=qh&Q>TCpKPDk6y)BWT4@v~1ZX%4&=#QyR#{yRF)if|gNPtM%_5v}+<tYeH54(IrKSHY&3#V$ns6V^%1ONsVeORBec+mWq=`ixiAy5sjG^Es8cVNXXR929^BoO(L<WH8Cn>jg5s4a-X}Aech6=jY(w<C80E=(-uv!ip3Hp#?)BbV^I}MEg5J~qJptlR>f$fs6^PP!ZH@yD{QSw!qJH`m4vixRy1mhT1!!}wTdmVwxd;(VvVG&v1>F<ptjXA!Bt~e#>Sbd#x1J_7%ih}Wf>Dutr*oN(MC3nh}exqsH|Fu*x1x86hxFWDAc7T8jVp#sHrkUTS*3_+R9rIlCidvRLw(Vn%Xr}F&Z|5X*6hyEN0P!w3|gqsKpypXeim5uo7sou`G;~Vu+F`#%$79N+}W|jYVXL%0{Flqgj=vB>>Sk$8B8FsI+ZkC1Yl5MI>Wu8%3=qi$zS@Ns~+)8c0GjBNinr%SnpG5oA#?n;U3QV$`IhtZg!j38^$hktL*{jB6W4#*K|)OhqO_jiS*)L|H6kq?-+bEL0m2sfnP)vP2X{D>8vegi37|DHMx+4RZ#QW|XptFtbgzHp#LKNkoYm5*Zo-Oc*wew3|?40cKGafVL<IEG3H?B#I+RK#{1ZmMxeqNm_$rMH+|!g-Av;QAI|gEXe|iN+wYg69U3!iG*5XEUGCsW=UyDawDq|GZbRhHAbXJp{Z?*&7!ENv__($H4z1qSWQW>L8^_l6@o%aiqukSD^aA>TS;SR){+xsvnr&<Hrh6$XvIYpM$v6X#<ij;43b+$(Y1}JDJ@vFkfO1ov5JjRVAfEBY!GZR(F9Z&*qE}hnu9EADuTgkOi;orCZe$xnX$1l#YINaP$(wMv22kEl-5%-R8~Tz3I!=jjcCz}C5X{Rq|+fPWZ1zQDmF??*<xhYRFOu}q>WONCS^cqktmY26i`i?k^@wQF(A=mGDaf^C9#r9CTKM*(Y7qcZH<jl6^%y5(v)pX*`!)67K;&MY+Dv(lVe8P6&qA*'
        b'7NFY|qSXSnDw#u5D`Jf!Qy_vEu^UCUjaaD~A+ZsoDXK`ujj>pew3Z7bS*9{2V$_B)lNw6V2BHlGhEb)J6*9AI(rDO(2BOf|k*14LWUP}gYeYt(EhY>_Nd+0UY{G(zNm#WdMTrtD8YrU{Xw8Wjrb`tQDnk^QB5V^@HAcqR)+-cIXxkN})fP3QM$~FHHlqn^7Bo?f7B(w3YfO!?MU{$HqOp+Kh{BB$Qf6X}XbLqOMMzpwATu&Tnjq9cNSYZ*jYLKeK`|B#Sc-y>EXdligBHa}Rxwz{M71W-1xca}7zng7nSwS@uxwbVnr6ij7ED;9A*4_;NsSPU4H~2@VoVyv7SSYWH56#r(o<y1VY6n9DA>~^jT*%i$uwyqqA|2&$Yj~G4Tji=kW7)F);7^XMhPk+3~I?ynpoCElV%}ASWFR$Bp{<kiHOD&(PC0*NRTo#QzE`xqZ-{!cG@+eFs4$9XQQben|JN^ooz`O6BJ@Zi>9|RnHs>;R2ySP#jAXiS}nO7S(I8WLAH&Jv8tf8Sg;W^)+8%N=EqFhBi7AEaw@UEi{|^K^Ic?DX>aS)4%D`(TN4tKW>Xr2ElV1d*^TL&QMXDZnzJ=;xy?+rKQ(oMw2IkQz_vD`Owu;gGP5bPwrXht+hbVKV`?JN{Bqih;bRGZiEzWuj=Vcry*1C1j!gT16YjJ=UTAk@)O89fx!a6Y6*4h3XsFr~FTP!^=E{GaReQbdQy?)$(P=i;i+Nk6W@|;Z#iJIZMvWM?pw@)eqQ=>kM$xFPVzI5F(PTAaXxN{w+{W0|6=VsKLdZTZX+l9s1=fhj=!GHtNIJ}2*xdEZl8@!HmfI+(+gUARQCQk(YZ0Sriqx?tR8^AMlVHS(YT1&@6I7LgnkkG-*_bpUv`w>7sM<7OP^@E78Z=Z|G*oS()LJVhHMe&EejBEyv{q#@f|{8rZBeP3#iK^j6|uENv|DD<hE`^gtkOwF5<@h$5-qARsV$Ubj4Kq>OG#22R%odU6-?OM8jUF>7Kow(u@1KXo8jq8Vc(pH4^ETOF7Bga?%a&LyD2Quq{Bo^keMlBS&MgeX_{n{G-e?pi&yvEl8rKE(QM6(nJG4dNhJNHN!pG6Jhz&z_qT>^e<s~CDKvy2q%jE*ggA<ou=@rwdgx$~u_%V|pRw*J5S%Uy37L@c+;-9m1(t)2d2GWusi<#v9wl8;`JLvwZ?-4%rg1zEp7>-Tt<wi9'
        b'z2q>uEwdBS)lx{#+c}+{<8&e_qQ)Q)Cdrd~z1?@5y5`4jKJ{`+U-`so4WyD4icM@%W+hW9WVEt0iLx(u5Yt9uMrb23BPNZbM%db7R7pe{&5e~9r7T#>7LPcn?m`y{oG6W34jqNsUES&hx0k4yd2>=m?Bn&`!XI)~Utij~5tC6eBNZJ>rvw-(cV9oZWZ`Q*zWC6j+&6KoDjNLZf$O$iYxm34?28EW<5%6y-Ce9vvKA4Q>DwTp0>EG9mrupbH(=zB+JeSr63qmD;`gq;>T%kQd#Oo_3$5CJ-YGa1%7~)F)b|~I7K@7huB&ud#)Nsj-ReGTvTx&~|94TUF{s9(G8;qpRmqT=U~SUfl7$S2mf!dL&Fy7hZsV=jrHdVFkSK{WP&uFPj?iBg24=jYYH10JdIr0>hV!I=q?!<L!wi!N<_@`eEP}yiGD?F6v__1zh=o0K=83D^DdvPL6&QF*NWmEe6w~d21}r%7E9y?9?c~XOnB#NvW|I4bzIR`2z70QXd^f9jzilDvX`-0OR#etHIM$19j<OcjpV|Gs)O^Diy@t-PHyAr$EG4G*H84Y3Mbz!9|C#ep`-efxCyXF0MC@fXOC25wxa5YD-Wic$qs|v5_e{CXDSJ8pm(EUeqI~N8k7Au@e_uGg;dVFVdSyrNHLA#{kwG7KIQzwnO*?naS;}*q-Pxy`*{vDO8zoL|skAiFP4xS@DtG1Ihmba|uACMu!8yMPg6fwoVo%oZXP<YPnQ}hQG3Xz9A6x6M=f8J>lR*3kQx;>I*J&_I>npV8LohxTy!u`n;f4hT@u${K^4~T69~b+HHWYt{ZOx=mPG6q$xFNl3esof#V#X0cR3yX!qY<RiX#*vU5nq@;v5AEJsPOD}cg*Aa`|P}tr7bMiRg}`viSL5s{qL0AWZIPebv@hBS;Y^(XmlX5BA#rGWH-xf<%txfD^YAyRBzhurUVv$uXnD6YUUJ6W`4%pv_nW%t-OGogO`3%cUHiePPUYCaVaPwGpR&TA`w`@Z*H6!#JbFt%>BKOl4Q;pvSJ&1U*@RzJI@N7h3uM9WrVz0#~cx}3W>;$P6{m(t#D-+I+eUn)4S1NPc10+m=^Wg$zd`pLN8NkD7T;Ox1a`yq^K#DShSY4pGQSy+&U&pF`6?iG_kQjTWj-HxoVSYENsJ739+j1uCbb&wbN5>U6rsxWX#6eB&LR_)RHXQMlF$=L?wze$cg%O'
        b'A!end!o@5@OH6}hFvyWGuXhq8C_+t`#>Ew~%A}1}W4oEA5Rz22q){+JCTztlq+?4MnlhxtAVCmfFr`uY%;r9{qE6I60Y!v@$Y)y_^lw76>vOo|)J<4PqK%P!>S0BK#^2)HjeP03u2N}Bo1|<oR+Lu$M<43Wg>9Lu8z@QhQkzmcQm@R5mK~vT*`>5?Y+GX0x10)#T2{$I+CSHA(`Kd$+j`qF?qbxIcLSp`vYEAG6-;C)TV$?urb%X8+|{CHwq*)bW$?Rf%B>p~z?)H3tZLRa+Om>mplaJ%DuApgD`73R$~9vY%t@MAsH^<u&dFQrV|1ZJCM8j{k+U>yiloM^V%lBR(l$+&wQOum#@wyLShYp0Mxe25RGJcHJFcRP#t4cUL{X`fN@S)D{r2a(aZ3HyXfpGxBNDNo*2b_!6hvC0jd@Z3J9drgRo7jtX%Q<kYanlQu8VD`HZ81aRQZ)Fnk!<gZMKSwV`FVt(ov;`)w3yrw$fu#jYXqbHDhSj#B5qB*jqugYej8F(zTmIWfTmi*+o(Pw*FtTTOU{y#ce^PF<RCuC}kT{8k-8n)ru90ZGzNQ8sD1c4Ml8}$}~_#5l=eCYh|GG2PJC7ZJQ~YwmoMm&8pZM(k-KEm9;^zw!$#lv9PV18z{g@kt=4_wJB_>ir7txY^vBy!(uCGCe5~%!lc%*MOEgxfh^N98pCR7MQkmhY>l=}tZNk(G+31}MJ(UP@9B5jSjrizQLAR71z_5&$Sq|`*p}36Hchs{w$Zk&8qrou0k)%6sM^MZQ3*3!Sgp6^$u_xG-4U|Q7BR3zk^<35MvN9nGchSif+ZkfCPdLprmUH!w54W7kke_IX&9)Cm=so$)}Tm}Y$#?cZIvt)f-Q<GU~Hte2~Da|v^FU=6xxeqhSb=tie{j~vt=@kvWYf=*)|hmn+mp6nXGD!Sk~JW8jQwbN`Tt2wxev#t&43MG*VG*7TPta#1<s9TFA6zH4RKF4I-sQK|rKhi$SQ{MN?{(vI}Ih+>Xg?TU9LmvmF(bDW$2hvWB%LWZJ212Fk6Jmcgu0D{N2<qeZZivu0Mx&5~v*g0NNrTNzj>wksJ_#cWYnu^Nk65wc?>m6B#*3nnsHsSwE;#v>5Qq+-|%Evib>O=y-ejM|BqtYNlMw$wE?QI&;k)G@GD)Ed#Uwl*tiHd@r#TLxto+Y;5Hn#vSWji|JRsz|hLp=MCkvr>vH2{kh-'
        b'HZ3znZ5oSX5uuu;jEccgXxk+i+Oe!uwv}uXV5@0cD`8tPts0{nSSl@Pm`ZHXLRA_Ri!qkau&Ie;tXm|k%55x!Fq>kwv_{sWYR0IN%&gUk0+>@`vu38-FrzZfmZ_U!wWDe%sM{9OltxsxiI`IsEu&i+jIvp1+OiN)6&lFg*Hw**lG-a;D`48uWVWfP2^m(bwI#5Ra^$u)_c~Rz?Hyn?Ha5+gTN<&J*=lTx%2fnuEri*XDN(d-Mk{QUB1L9~f~2(@Y;Bt~p`?=<whBnvwu@*cS}Ru4tz}I9L!)IdRw&t&8n#f|MQT->DU=dr6@>|5RMoaJwi^{JWU|)QZK(~VCdsx{6wKG$%B*#<S*ZEWtwU#^-E7LEVOZ2`n8nK6)TY(48mTi7P)lK?6_EnVRWRBsRGFADYe{XaTCo5;#UNpZMVcm7VVioGSYJN<?~=BOX=eC}IS7iTYBLpv`tQ~A&QWP?TO~zllWp|J7AZp6MAE3SvRfM+n_RSplVXic-B(O&d1y`Y^wD~2oUXamgBws)UqZQ*q8Gi@dyefgXpYO88tH$<yuY_#CZRT~^J?$ibik4SR^Zf@XsI+oiXP*v9o59q1ZqUD{}6Ojdc&=^<Q->SNYzb~GT7JgRoO`vNZ6u{sy2wFG*`_bwQ|W8q|vmIj7GwkfZ2p-X3;dH7u~lp7Bn}`v}jT)#bZSq1xjCb=*+QycU`F?Z$CNm-ZCO;uu6(FL$IOFAp}!W8y2~>|5~m??%Mep(nUZ<L5b*{6%;+ay&ni1HQ{w4W|XoIg}muAlvvOZ)UdO=Gq^71Jd)P3X=Px{#hf`x#Cke6Rzxofa4I-ln|`Epx77dFZqwg;%z<M?6j2){jBSf0At|KW%bW75<>zkKc4`b|6s+EZ_s*x?!pfDR*(8~7*LJj<8paEXbuB5VjIxYc18S1J+`F!%*^(xN+9J)7WK@tzs!d`n1p+owi&QVSH!UT19U*8%ZAwUqVxppElqsMfiT6*v*REo+Druz@tXQgx`pSpnw@frJVsMCzEY{K~NGXDvn`*|E1#HHu+OrB2##-2|jZC4n5=j;N+<Fdag|#KJEvB;87RcDCMH;khV%r54$whu{j8G#{C6ZcOTLQI3qSYHR+ift_4T-dEv}i+AYJ%COts7XQYS~yzDn%5`tbOlz%B_`Hf48gL>kZb}ShgzIN8DFqEj5)}DYay+i)5p1p^|N-O;JU$7K0k2'
        b'Cbjy_Yjqh{yMMms)v&BoCW^LJ(h+3Lf$009RTyzVvLhHe6tdl%xh=AVtamNC?a3oWBN~m9YvtKdSNm(4^5#;pSzq_Hu4$y1u)kA}_%&n>w1F3!`hXQ6q$TQ1Feuc*Eli<GW?I!)i!}>dQL7;lGFXc>6I&56N>em{I_X(88nH~T+B0)vwcW+Bw8Uo7teTRwjfmPS7R9h_M$EG;Y_yK4Y|E9}%K5xasM<8f*WFz;7L6HAWem*26w^tgW~P}EQ*3M+gv~eOwZ@u4->OBrZHrPXJG*3-lRoYwfn_CX08nVQLo#Tzl+goEb=Zm$3k3vaH54|Mvu0ULqLV=uu*!l^(o}}SNepI;vr0@@+iR7pqcoIkG^<9mn`2S6StDW%h{>&LHchftim+K2Mzt)Y*h?{ygKd*!S+17kF`I0Lw%CfIh|#vRWfd)`8A~SBwHmTUv}Vd;n`We$mRKpVA**b(sD?>Kjgo1sRyIpY#j7a`TW%4I>o#iJW{@p5mSL%dX%be<R>}ot*-Tb#lol<qEF#&PNHr*HLnxxtGJ{H+Wok4-NNF^(yS3a|D=nK=*x4$kZAj3qgIjB3TGnleHp<zpVWvu{ZAdF@*sM{M8z{;YDXBIsw%Sc<pleXJq?LfCY?{*ACS@yZrook@T2R`sR;{wJA)754(OR<+Y{smum9sHQ%E4PPBMP;Ru~@do*w!{JXsbrHN-VN1iLBUk$h%W8Hijv%P-2QU)G2FXOsQd8Hb~5@DAcNDTNa|mh?82-V@ax-m2JQ7HzAdRvl@((8d;4@+D4T&t+P`r4VH-oQ%I~R%{44ZELM_Ot+3XxOB*$|BUpObea_mE+9~V}q}ptTVP<T$qS&lTq_k~~MMbom^0}>zZ6?>tS2it0n1WJNl9d&#Yckk0RT{))ZGy8JTT>L&7PggWF=J{iv21O%7R73<g;pzVSj|HbsSUM~wgs}bNo?AsnA(#pC9;i06sD%yTVhSIXtk2mTTvB_shW#ojbm9YQkj-W$dw{%8)DRA)JkZjnscnwH5A!swI#Axt(I(CMH4MavK9?vN<^B76KvBND`N(;W~DNlMoUQzE}OAaw^?^+v|DqMQkx-YzxN&Yr&!GzyN+vM&05K*W)zkx#d%jv7Rjv}OK7Ilt)$p(^CIjkW))0jV=a)Z(lWMFWf_vjmd08N3fV?h)Y8nYvW8X}TLoqn7K=iJTS1i!r4nm1HyzDl#cL&^'
        b'ss8#MOZgm(%Gy?f*(+MsTC+m3#MPh2G1khHQq6@;v`J%P+Ki;uGNLh=Xxfb0HftIhikYJZn^}~Rsy5nEA_`b4N~S|p(=gJ5C?jCAEND%mRT?FlOEg3pS~8Ob7ATOY)+$Dr(M1U*je{YKM3Xj#M1f(Lv{<0fNE1z_2CT@`VrfJe3TBLk{nu+mi9{k6Mn!BzV51r_sWvp2)-=?KG=J6AHp!HzMl?*>GSWnZW>iTU#A61`hQXPMtjwaADI;g?cIrt<hLV}FlnJUx+8`{7pw8X-VWm}$yuuhT+awNAvneWOHpQtn(P<gBm>8^J(?eyjT8xN{tre1_EKG<ZjYv_dij-=TV}JJG7{!R<6j-cCe{BIsoaafXYC&Ywpvm)HNPX{A-~E3*ex>iH{JniDF`w(MY*0j$QJX3fnwuilNf|0O3256!+i22T7Aj#jN^DJ~TPd|^kK;sjg>AD|*eDgTMpoNM!j#puGDB8X0Y=JyZJe_!Z9^2LTE?OqV%rg|6{y7;jKZ~BF<2DUvYAw6X4sPzvbLJctj${rW}vN0Xswbqsccr!w#halRij&2+hWvK)NGZ5XsESfQ*Et^gBaDdX-&2=X0cF_Nn&lSXxf5}MWYaEHETwSnlm&>O2MtPC88Lth+@RSZ5c|&qP7VN*-TR?wAihHsJ1m@WQ?ZNYi$;4O0#OUR0x8xlr);wirX@aTE;9|G)bbdY-*6UB&{G?(Q8GcO$v>-rnb3~whGz}sM#A8R>fOIuqdsRVzPp;mSTpfn2m`ArHGBF){2u<YBXviV_1zEH7%=RM#(5;W+-ZADN$n4YZ%)_7Mf(j&1l%$MNt;iS~Qx;Sk`8X6^$E3l1-CaC1Q=YmA2)m*tW42%V@7hQ(esEwkTF?k(3&lLrBysGbr8Nnl_eg6>UthtVOM4jA+`?i&SBzs~a1eS1L6Itd~mLT(xA4jkIE{TVqO062fasB{W$~l$%C2W{gmgtQAC9N{WiuvV_Y<i$oS?l2VeQNLXfyW=ycng(D>tlxtV~Rm&vImP`zk&1U}B4ZhB7Qb|-4MzGBRs3Rsf{~V1<zUt;pV{B?FDlsx;7EPmV6|q)oSg6ub7{#%)`>j>YSlHWRQL$SZ|BY8R*w)3PDWuskL0c(VwFxUSgDoLojf`6)Z*S?FyL3hGC$@P_Wpg%`&E!jA-OSQzT@$s+<hyl2T-#_i${Qk&@AiMs>)q>z3O@bamkI~a'
        b'?Z4&it26s;#fYTRqa~FlpXK|t<SX4>3QQzyWTgU3)-5EfG}e=CLYov*DALLlX$fSc7MZB5GK`{|DHaGcPyN+x%UU+uV_K3iYSL?H*sN6=#;j9f)@&nU4P~-c)NEC4B`avHt(!#HHc^{aEs8X1HnA14Xw{0W#MrTIq_I>+wFOifO<1&QrcBI0w#7!%G^VOH*eyX(twz#JLfbJ5H|K3eqexc8Wn)k^Hrlo|XwpX26-8<_v1ka<Ybwh{Z6jlL;jJjysx=hFELEEQzk7VPD8B2Z+~a*WYea$;rL;{TRH{^rVjyW?rLvWclTl)eVzOB(BG!{z6q!iX8%E5wYKAD(mQq-@xBC76$A{HzvSl`vsLL&xTQZDOVj+t|1Zs_27`2I3QAGlUsg<^|77;a~Ew(j{l9pvm#6_ss*xCfi7%D0?8CpQ1G_97{#3CkCYS~)0rZ?wqVoN`Ha}v`CT4^+ht^KtYmPGsiPx=1XfAVpG{k9@^f6e#s@SQ*ENm|CLN~0jsG*MwPENM2TkZLxjRU2h(sMT-!)zd{HhNQ;SnM+Y-T2QPe+X+dvi(_mC$wsVJH5SpdYZXOQRgI%jY*DmrMWWS<Rxzs<#cXXwv14sUv<0SZsIe3k8o_L98Ys3l+eWrEv<9frtWs+mCb3xqM$Ii7Y+8aUX10@BW{I<CF^g=PiZ+tenAU>W))F;}iyFnTT0+ri+i0sZRBKi=MX&nS*9yki)r@4Z6+&3dt(!K+5|U=9$jf6=V1fyWgGxzlMo_jbtX4{j3ZiI`G_j)^i&ypjb?Ri+Xv#Jcjrn$wwIn9o)oxIhqM2C8mLKJtv=aC4J>AP%L?sy+6kSpSXS{!ZONYA-u~0~(DBCJF#;@;WmnjO-pv@~Lh_$H2n9~-GWYk+5RU1@RF^y>3ZL2dVD6Eq;VOuGcwvDKhNwuVkFb1U3+h(@OErV%mA+?Mdw#L*&K^CbhEt#o`jYvdDl-5i}B-&=ljS;k1u~eH;8DN^lsu89kl8LoNQEJl+Ns6c?DVB>?HL5aV$)wv8EXicj#!a$TMwTeXnM6gDk~RsECf3HvG^SFt$(t#&QB0FoHmKI9u~1PZv1rw!Rfw`$h{oFyRw|9GTCs>Wq@=`cv7*)^Y-E#3YLbdst5I5r*@R>alNkh?HHoB|782T-Y->i@l$$0In`$khl(scRiyIqen6;qR#jIM5s}_x;M%0GUVoXsitfZQfrev5)'
        b'Y(b5%YZj8lCA5_wzrD*<6|j?0ifp4OV{BVdjS^cEO^pg|Xo@s!XxS~lw<e7+sVG(w5+CPoR&7$-VhtNfzxcM_{;xEZjX}1girXlZ86vh!TN_y&hvtVfB5HwfD;C7*(wL$xb6bVBR?(_tl}lwCBt~T>%B`7M5?UxyS&B9iZJ2eCuEHy7g4PvLts+ENqioV@+SY2pSTjVHwz0K>#cWoQEp3@XjMcW<vjrF=rY)+fX=5nZrour*w4(~f+KefrZCR@n)EfniS_@QZEm3UBwoOL1Hnz!t8f{PO-X6iQEvj0@wN<puN{CIhX*Lb2HKN-UwA9)yfp+Uerqorksj`z|%tqBwwIbM6v?;3%sj{14ZLL^~0+>yPwX)h96m1i2WLC|nR@JtlS&1^RQL+ZLGb*cEtYkJ+kw(U%lUmK8Xdt#NqithtR7TZGSVl2HMrzE}g>15G6xxJUizP<Jpt1?6RyAx<K|&^`%3_SH+bM#Y+BGmxSqoXH*2#^mXtvgkSk{>snWI`Yg4s)CQ&={(qFWPL7SU!l6|q|xHH_Md%#ozqR%Hg;SggZhjfl23lW5r*vrx%xjaXLAwGD|V${T9hgCwoCGgjEF%4r*ILj_i5C^Zs|g<C?l6>Qk8g|UX%tZkx=v};6FQEHaeg=SEuX$(@frr5G6G>XwogAz@Q+BJ$clVe(<gH;xbZ5pw$wvD3Eq>N)xs*NN@#iG=0Mops|Ni>uprlx4cV?mj<sTsC0v~8Is8HJgdK?cUrwUnZ*k)&d<R?5X`C0N-_h>cn;q>ZC!+hU4AWtxmrW-Dc8%`6qR*2QB{psh$nv9V$-ZDOh|Q6y$!v8`(q+EmypWmdJaEtEB83SgrsEoNmf)B>{!X30pcwQQ}03u+q@){wSs4U=jb#I{1%Es|_h+DmE{)FreNZD_5e*$ZkLBrSt!D%m!wwo=&IA+utQingko6kAoZ8i1vywY6p_(#F&**u|uh#>Fa<n$lv?79&PAjcD4E)nFC1R${V-+ObWrt(#J@vY6W_%}h0^1u}*!HEpYGp`>MHY>h>&M$%ANwT){V616F_QyQ}xuoBGLg<C;eBH9}p6;-r0jie+tRvB0on4@Nmjbf}@Y+|U<MQX(vs~M|iHDe@gSw(45L0N?xMMltQ)LR9ytytASTE(MnjWnA8NkYX&7@EvWV`7t9G?hhIwSuEYEod#Vsx7UGuvUiF$k-~@1+rCaCSo?I'
        b'+hbc$V{BN|Z5XJnqiuwg*0e}QC@3{%t(z&aSXLBj*of7YnL<@qDvYg+T8*%4V%juRY*^bx7OXQxwj*O$vTRz}MrzEH1yI$qVyzikO{pr3Y-?*28(T@WSjDv#HjPqjZM0OQVw)>sBP}a3hDn97wy~^Pl+9$stYp+Nk&{L;nvF_Xq9mqG44|516j4f=i%88GB#p7LQKl9NqGlPS$yrEIMHI}N6B34IXp)JRG-4(iBDOJGC8;)<DA7?tWn!^l#ZjotB+^s`GR7klB{8IuD6L~+C@rYLq}Z5)Ou-{16eN(s5MdG&(`=SCGKn_GZH=@-MA})DH414Jgoq|oL>SR(gtRo%GL<aUSO|=2kioJVjD!|6QbtJ7TNWveii$}kGa6!+T2!V0qJ<`g0GcMsN@kji5=v1)B@H5rGcZXS5>RQDfEZI#N@FHvOp+5A$c#p&*xF4@*o_-zW)d?s2^vhK%MhCsl!YONGKw(7K@bF`Foq0cNod5BV^Et`h>KX;MvZ9=Vl@`pHpQsK28t?;grh_dMMjH87z`xZP|>nsqehWPNfAmg)`TX6no~g(A)+u-N=UV_V;ZAS8){{2m92`}EutW*OKT?Bw#JP{qLWyP)(mTC*0!QsD`HmErovlAwXoJ>5;05))r%oUR@J1|j7e=ls0g;$sbf*LtT97VW|orEDAbX*ELBE~SlbyUY@2LtMyR&5YE59MsT(A*6&l5gl9*H&Wk|6QBv^=|0BDJjnl>_H8ly$FNQjD!v|!a0Mxw+PM8y<^QEY8wWKl^KTLGq8D<&;Qv4a*WO|^}&V#Qh{)fS3OG>cknGErpG6j;<6EvVYFY7t0kF;<q5Y?3V-Xvt$FR?(EwQHt7(Z6#t86r`0J+A20oSg19PQMDAsYgMwFK-g@Jrp2)<O9~~Fti>BvVw7SM(QK8OV_4S2TSF^iG*l+VG9y%NVv7;BEEv^dqS9i<!Wtt*Mv|%$(==kSsL^bRlW2%BV6c&ju~bxTjTQ|>iVE1pXx28^);6TUVv37aieZGcC5;iNs>Y<%iqvCT!qT>tu_nV|EtNKu+6ARag)=I)#cj4$X0f)56m3OmHL5IZY=)5{(6y^2jYi7Zv`n;VrnMH)s}Zf4ZK&F@wuD+rO-ZE$n3<ZG6e5L+RboiCOGT)RVkE}aHX^W^8G?-&8KDNvQMAY-NoX=u(JiFJ6q^(<i)>pJtZ3H8Xv0RuSg6!(MHOh$'
        b'YD*f~EJn$;D2m!KY*dytP?d`&#3;jJv=v4*vQ-qOEL51*DAB5uN@Fo3)v7d5Z5B4$WoFuqXu(XQD+?`6TN29=wAd?YRk5_T1xr#`MVU=mMpoF&qD`u1gvD6c)`}?98ygzY7Nb<GrY$6_$_m)hVOwOeDr8$JYa2$Wu^UQEsIjza%1F%=RBV+YuxysbwTjWPR<xK@(!^PrEY^)op)AU3&8rwzDvgxYj8-kB8&I|tHbS<lO{yr$+bC9MR@hSvqXM?ss~MDFR@tj0VOfNQ3Yu!g32G}~t+QmSZ59*-D`HF(DT-{_RKl2QHDhU8R>EyVY8KS3qS#YqX2oWqk`&ZsZCg>RQe#H5G-%sKi$P;ah_oiv6&o{BQHYCJ3fV2HHql#SD>GAVLuze6mKBwX!h=?9rENoOQK_|LTB0>kwNYyr+BBG|iYh8KqflxMjT;gxY^{ZDvepeIWn|je+gXw+tZI`MEKz8q8qo&SqD8hTBNmHdQe<OE8%Y(SEf$Kgww5I#49%pFMwxA4Llse0i(5&tv8zV3Q!0yWVyM(=EwOE}YRR=4uo{Y!YZx_+MT*#sNkL(oY(~XnSk$Fri$!8JCbU`&ii~PP3QblmqN1^^R*kl1)}oTtMzxKi+9NWVCfidKDU#YvLs@8}TE>eNMU6(r*u_P$wSu%(HLT5zv{s94C9!KkRxORK5^RZz*{QKjva(weR@zF76iKy;#iFKdl38fg6(O`FSka6|q=ZC`l+9UEG=f;9)<}e?$dnk^(<=e7DMdsUHnphLwlQr*teX+78WU_4B5IjzQAJc(*1}k%q@p&XSlTF|nz3lwN~~-VVxo;RW@?K?QMH8Hh_;JtZH=ozS}K^y4WeeEm}_FzB&{K&$rz1;Y*DBzYY~mA#@fZPqOonDi(=X>qZ-I<8n%N`jY(K#sM;$QO&Uu~(OA?Lq}r1)DU_J3mc?UMvno?t5X)$+X*SWZnWzCOjHV*iBGnMgYBr-(n`tV7O&e&Uh&4u{$*fgIqN8jUDv*eaXrpTuN=nu?HZ3N!QkdAIMH(?if{Rh36l*0>V$rpeL8#j^B!mH2v9^HQQH^NPRw|QGYA|AoqeWRZ!Ld~vT1!SPV-*@JQED}4+ZKRT09dd|K}KS+kTew$38O;6vm-4DYE2l?m}Y3!lTjEfQe#X~iv*}67AT4&vT8;cwSt5qEn+b?5k|^Jl-M-Yi)hs{lA=h{R6`I<Ye}nP'
        b'P-@1ljaiklY?@g`4AwOgMTD_sGziO7ZA{GBQjIfc)J&OVs4+>T(TajJXsHcBjT%Ul(Hco0(Mho;gve}BvSf(Zq_Sg7Flhi2DYXk3s~U~0ZABGitU*SD6htPlQ9-mJnP{V0G+Hf4B^HvRh@==n8%dKWr5Tv1DGHH8SkZzoO#>uFWTs(CEg(`_jZBEipqUaf5wWpK8YXPTwUVuiS~W?uL`I<4H58i(8cHS=8KoplM3JL5X4xtv+9@K!G9rzlG^Gdw8Z<>Tp#`ESSqYh8swrT_ni9$xqZ*j0DVl7Vn-NnhXo#u`7-+P@wq>j+(=-yHN)|y4jiA|~Nu?U2Su&I+N^H#-krp*XV!;|Ph|+3pGz$TyDJ3wnM4D}oRTNm-Oft!1G8U6%EeOJf%&@dXX_O-<X$35#K*M7#7(~)!RBUWx6d0LkshdP-EFl>UCPOktM5Iztvn*pQHl}G(X38>+B{YRKlEzBNz?ep|8!4<wp){tY3nirtLuOJ_Bw{lJM2(V3M$FKOHjSfEXtbt?Q)Xnf5u#<HQK2$z43&*Zk`X4&je&_Q#Y~|nG8PIfVwBi12E_(LVq}wP3Lz$zNkt4SrG%owSp|w=u}Ij+G@(+FkOD$ROr)DgY9!V`*pf||5t*!5prn~VV-jU8j9A$U60oVVQf(y#ixy2#Qki1Ri%4kLH6+N$#3X3j6_adiS}2Oy3f4t7Wf}=(vs+9_wWDlBSuL?vS+TJzDWtM(ver{nqcWDzHY{v|Qf)02M#jd_RK{yXhFT^YSgkbH(x%$Rt&=ECEf!6*M$FR@O;M7QMMaF8P?{51(wQS6qLQ(in#rb_BnoAvn$lv{MGD1j7Q{`NU<#CFM%gGf%uS0@7Lx;Niv<Owvav{_l!d0rv8gDOrI3uK!o_JT7E(%*%+wHM$$_a1w8)7HnMztPz@uV<iov!TOe0K6fX0b565AG$4U1|cND|ptQMER$Diw;&8$}s{tXpXrX0Z}th*~sM!9-0Wm>X1~k}?}oQra@sNVI5ynFMKtwn~K5Y=sr3RGP6C*wK<jqcF;wBB&~vMWtZW!YQVjEf&g)N^ERcqcRE+p#p+|jEvJUHX|7uMWwSaGN8<9iK1vs(+Vw_A_)vqjWATDh-xOrn9`F(OsG(dDrBOvR7RO<&4et&6oM^jNH#@i#;im(XxcW$tXXV}2r06QG_j2`5`s3sW|G7-pxF~dnMo3iWfV-aHpNWD'
        b'3mHk4pfIMQ2`n>7L9}HmFd?C`Vwx#vlNh9f8ZC@jB4rxb+M_0<lVY|lQbDycQIuFlNE;d?#wAA0Ou%efnP{~{u{A?b(M4$0jZ<MoAc?G@B{0@1G-%q!&~1W>lEiAopwVhgCdMc>jTJ?tqb4!1TNPt!jaaE;D@#VKQIcy#v8iKGA*2yZqEfAEVl9;>(yf-WGK$!2mTJt~Q&wyWVU>YQ*eh*{*_E+OQ*BJFP{OliFjiJ<s;r|^8BA$xHBcnR#cT><O@&~l#I|Owl*-wZQG#153Smu@3ra1CwGE}UR>iPwu^U<~peZEQBE_R^v~8*}v|CYaV;0hD6<F1cX%RJ1YetQ>EwQv~6k8H&NwpTWF-oG?u~@L1SWQ@>NT%9@O0y_SVNJC*ii#{0Xx5`qh{2-NZGyELjT=P_*{V}2jci0|D8v~omdO-t8(6Guv|AR!WUYf#l&fUXqQ;{IY_YMmMH-@_N+_!vMOeiwNKF`-w%FM!)P|}x8*EzEP}YW;*xJU?S}_}9jkRJeg=|X-)S#hRqRf~U*sTeTSkb6Wlol4$mY|}UVV0o6ijvf86k??_Y-$Zfq_k^Bz-lZO)FvdPvoVuI$kAxXn^Cb+NlBDOMmA=`QG{5iZ51ZW31TUr)*^wG7Rxb2l-0DeHDgOLsI6I))sh03P}+>GQ3jC=jUw2_v{p=n$%L>hRxP$REm={vmSVQsRuzn<VpP&bnQa)XZDPfvWf>M!Xc9=VNNAf@jkOhvS}j&K#??qh3qpjmD-_K}R%IJdpraJqD{2bLQLxz6MlFibhysnEBGxq}jf&bN+9@kAwHP#Pnu8@8$r~07l^WR%v9Uo0jjU9bqZCwakgRGpjFm}~VyMJbgC>eB7%<Yz7*hz4nABLti)L0f185SU*ut$AiqWXrHlj8*gr?YQNfZ>#h}eck#<5XJj7+gcN?D^xi6(4hh-TX>X);!rme#Ua78EA3O`8@fG*D|56^KbTi5aw}ixf#47E2OFF;OzuiX#-V+Df68h@uHBXr#>0k%I*$+A1heGBDH<RADk|H5N!QG_e*~K`hjnS&JAcEfQM=7KtWkRs^DwnA<64rcF_;BW5y8N~AWFl5H)tnKaDJDJ_c_RRa|*WT?!PlopK`Ns5i6!2(unSu`3Z)M+XzQ$-X~$r5By8&fEhNrFt2Rtc0rQe$M%St?Sd7!rmWi7|~an^9~Dv_`~H5=3RDX3T-IV#yMV'
        b'HdPiV(FUezXjaCn6|rno8pWzDWUCuuB~4<<vQsHFipDWwm;)%XYQ_q*QBk1Q**1->M%i0X!nVShnzFNEvsTpx)Qkj*q%DX_Dm6wiShQHQYAqTnBO+L+tXoN9vSV5-Y+9pY$!s%4Vxt>m$)YqEtXhboilY@4*xMN-HH^wJwAm6_B4wi#k+CI4lWAtOn^8odY(~+gmWnBoSgnHu(`dm)vY4Wz5QxnwqAb~_BT0#siKU3OMGce&#>Js2nWd9s2yA0j7^t%?i$<}AV`CUG8jYkYV3fhCHHg(PtXfK_t)pOzXrma$+dx{yjj={BK~R)wHnCP^BnGK8YROU<3eicnB8wH0pf)k6nMMmHl!7)&f@q3KODNegFq)N(OvXlmRAHtK5m}K?ZGggLOoJeltfeS2kk*+|gwhn7A*o6%QB6%kn<UgFi!G?jST-#r%8Dx**sYC>&9+UUD->A9!kZYP*x3@v5wU35EQE!UGMO@M7E+@W7R-#x2sT?GWtfOE7Kx>jL7Nm(MG&T@5n7F)#?n+!Xp0#!tVYmQh^%O&C@GqQ8v{y74TD&wjTE*<GA*F339TSlf&&vZ5Na(XYD%IuHjQFUX)PGiR1vUKGL)pv35zDdX^|ljYa=63rYTq?gF_QW2--1CBT_~bjiX~)K!#O8p*E2rCTt|w#f@pPup2dlXl5y}wW`*l+bE_9OIFo_LWZrjGGatcvTbCFD@NNhRBbe^jiT5s6{t$km8Bw+YKu{sv{<y76w@*`l4+)pHi)95WYn}|mZGsynPk|QNvt%QDrFMcLorOOw2)9!GJ>`#O^aAo+epf0Wo9c3YGY*^8n#t4G{rXA5^UPBRxM>V)nMAvS~6{G6l_@5lWSW>wAf9HSWSy%Rj`U}l3=54Z6a#SrfSU8Fr>C3*wWb`qa~u2h>XN$(#UAGnIjOQB@jggAxvsgR7z2iG|VZMWg!?;Wtu6Wgv@NU7!t^|X_~`BZAz3ROITK7jj=^4TSA7`jbg@&Y*B3$jD@37SxPp>rfo%INu?Qpl!hslRGLz1Xl=CtMrtiHO$y6eRHCNFnTDfMn`pLWtWrkNwn|e)nhMFGnoT99t);SslG183H3?&5Sg6L5O)WNK4M=K)jg5rHsZ2$UN@E&IZ6;BxEU400DInOEZHUrj7zI^Q%1Ej;tx2{pTWo5yn;NW{Em$>;YFOEono5+D87hsjlF5r^QkJxuCM??~l#Plu'
        b'vdv8~S(IUgEix?F*d&Z?F)A=pV>4nVv9X(4QiDS=vYL&iBO5lP+D$5Gn`V?O(ixegv?M7_kj#{3n=oe4Q)pyjGbt?FB&h&OGhmWS0idfDB!z=)W=6(r)Xb?Bv1*;r+_u3M+hrSDLYcHlZ9-atg(xaTHrAVJnJm$@P#bD7nYE>?Qzck7R@qq86xg9#P%BwwP;Fam%4W<K+BK>xRBd9TZL)1FC9$$w5jLS_rpTINA*dC#tTvNVTG*p2ZM3#1+YMM&A{f~SHEmkhQq-&~R#m3isaqN#Hmn;I%(Vrwt*UGbRw`>zw56Isjay?;lx9hVg@rR}+bOFVM!{=kl`^*3M#h$9kR)JM7Pd8EwK9r`%$935fQqI`V$rpWZHn5nG`3}6kfzN>YTB6D3fd}ct)$sj!kW~UVN|r#(xx)8vRX7%v}*>^n@y2xO=w!16^*M?6f-QbWWbe;sEw&CVB2ksZJ3(`wkv3C8Hm}nTGce#lT5NvWf`fO+YqB-%NtW|TN28Wvu#*Wu|QU)R>rK&TWypDZMCM#+Jy{DHmnxa7RakcgEX?#wppTVthKO^Dp`d!B@`72s}`|Z#G7KVD%n_5W}^`b3e}X#NTR{4#WfbPQewrmC1xgw)S*R+G!$sIiyKx=MvbX9)-*+}C5;w}$+Zz_m8@)Su@=THV_J&IW~Mf+MG8}F$h1sqHCZ+!rmRtv*+Gi2T8viIR2v$aZKBGcme!kMB{mhdrYmX|U}i4JuG3kxEo&QXnki#uwLz^zYZ}D1%&cU@*;-9CTMHs(4B0GgW>H2XY@(YqifXizNWzjcB-u!?%FUXFP$h$8*c&Ob*|aT<hRbMH%Gg#b2{uVg)wZNdG-@EQVlowDX)MqwrrJwk3ba_Z7@Ee$${S6gYfXV|i%UY4g>5X<YS|#PTWZSKR>iDKVYN+$Ha4^v)`HrI)-6z4BHIQO+QyBF4Y6x2n@eR;O|n}JBOy^)GR)PLWu+x-CT&=3Qdyx$wwl^n&9N&IZCXrhP-|>hs>aNQS~D%R8)Vf{v~5!rjg;9;%`BrURtg1Xp-k0<qhhmaX2!PBsx7q|DAZAHirTYMLR&?$f`W=_Y-3bWq@!y_*)2w?HDge$+bLTV64VsYXtu`DqP9zG7_k~6i&>_|F^V)=EksK&GiH^sRyL@%#TL~YXxiEnQK+;QqZ-Mp1_+4N8pRPzh@uqA5v>#?B-=|_Y%Qu;iLkYin9NbO'
        b'WumCH7_tzolx-%|i!9P;+hb9!N>tU0F_pF`GL5wup=t><GexPU)M|}eWVT7Mnv7Wrqhidmn<W{kL1fyf)G@HMES8I8+Y;5WZHr|ZLu^`1(rvU+Dr$|bGc_nGu|;MIDWx+lYBjKIlod?2X3Cn{$~GvbR?0H4TFhqBie*u)F*Z%Hwou3=Hdc~Ni$g83wvw`1O|VuB!zS8O6cWW{Hb|l@Y*|f;t%<S?g0__vu}ftt+CykIRkW*O*wwbw$!)a(SW#P0Q)5`HYAVsI6&fw5*s)}dwH2mGT8&Y*#e%5XgKZmPq62Fdv6z`jHV~|pjYu+vQ6f#X6iKDASw_|^BQ>(Ikts!@u`Q`vC{qO*nAFtGLSov+t75Dg)@YhcP|U41Qj`j@w%EqX!m(H=Yg=rJR?1qNWKv@mEX=4y455n5tktb8rG>FjwqhoVSkTg%ZLwOCEt+aIGSY30Z8JfsD7B@s)=gzCsZE1sj8-F2s!fu#YGi7$GSo)4jjU^FHj73!t(#Ii4$-k&LuEELNSkX0+hVku64o}T#-iE-QEL@qv8pj>+hb~zQKVrTYBd@&Sl3u}i)m?=VXIhVt7>A?H5*n63rsaZX{yAtY82CIiIRyZin47<MPw?08#bnh#W0rA7L}DlMzT{D#?h@&kiw>+Xvr;%7RIS%B}~$6)>6{eG|Or>$rj16M3%<JqZ?W+V_K1-nW>e9Fs!V_Gb?J1L~6#>lGZH<rrI%4wu@RUZIam_Xo_PjQ41KXk!uyG(rPxLTLeb3Y*w_Y+8bKIYgw$)O`));wW!+~j8tugmSv%;OCpxBTV|sWs4Eqkn99^@1!)^lQL8kus|jtjZ9<ufX*H7CjcUfR8ltfz6l|q6EiBf_8p<<lR81QywxdO{Yh`0lrm<}lZDU&!WT7fH(pvyZOvOpHux+tHSj|{TwWBFbENK|n)rmri(Nvn)))Q=PCbl)SQD~_dwo0mIX4W)p7SwH-Nog@rsW546javz<8&z3~##Y;6Aj)iJt(COc4WijCgxaZX4TT#kV>VM^skLEQvYTSns>N2ZX$cr&gb@&lDS(AAg9;{Q#4${vLupMFvm;WCWMUdZXd^U6jV2bAB{DSz+S<?xW~|zY0+!YkstU%Dlxl-mv9(B36xgDgTWT7NNMW>V8q|@3#?)xRwn>DjD{V>?6`5H~LR%V=)-ATltk}_{#f`DBrl~Qc)L79}nl+--QHYajGHB2n'
        b'1x1rILu^!2EQFg-B^D}d(T!@$EM!qNCbc70mdy!Klr?OVD`JF&F<Om6p{+EVB`l#Wu(E8M7F8`&TACuwl#4YhSiq)jsA7uPrZ%RaWo)bpHpsS3g4nHPO_j8ZX*MlYW{Vchs9>zcHKR*R+KP%Q8L3641PUo;+hc9Agfc>=V_I#D7*S19Dvd>C%FMMvwOTc-2^EsSS(^nLFsjm;#?dQE#5A=sK&&+@8&=u11*XW2sf{9=ODkx$D`;C4ts`k|Hip%T*_1@eF(o#%rbcBfR>h*$v~5~u+LCIN5vrCH*{Bq2D7MOLG@EQjtk@<|m77plgIcE5nPL!8O_MCxvZAvwtz$D9v7*yuqK&gPq}tOpQMOrGCSqx88ra%2R<<iv5)r6PWYD%tLAK4MQIOWjt4y_<H3ef^QEiPH#aJwmiyG0b8!VWnX{APrHcFXNYBZQJM3TZ<*w{2i)-2W~v5JKyFk&_lHqxTAL=0lgp=m;xl4cP$!B~{SlGu}M&6*ogCQ`FSDgl-SDVZqNK`SCjFo0$Zl!Tf@t%_noMU_ipn$~42ZJQfgY#6L+qiT|>nVAS?%~7JzX#!JPqgJRHY=*5SincAX&{H)qH5ieJQ6XhELba4_2GUKevdq;%CW^(hMzK_Fw%DstGHO=XW>T_f(PE<_V$qFTVzH`-v9uDDY@0QkYZX#u5@@utD@`qC6=qqCEfms}#+YSI7K)W)ZB;glVJvB^VI(%01)vf$TO}1%DAlrtHI_AGw8+~;#7$_%jay=<NsyauLK9IfnMN%dgtijWD$z!xQK_b}5V1^JG*d-pkg{ruCYq#^6HR4^(6$j;Mv<u+n<H%_Or~XQ)`V4=5TcB!s|==^l}j}Zkv26ZjhhsdX40mWnwdn+kwqj{jS`z>no?zxYGtU~Ds71)Wty;!3N}?~F)?P;MH;rOYZi+YMKGgnDT3I_$c&mBWigprDj7=B&4AH}#H7T;gt9iGvdOkBMvYS{G+N0e6|-Q?X{J<ZnQCaXfwMHqOD3^dF<U0KN+VDdk}Qdev6VA1Q3aGT(=#!WwTRhmC9Kv}inPtJhG|4-(XA6L0w$JAYgW;$TA5IhnXHmpDBD=Mw&bvivXQluTN@iCqR3{ZD{RXq!WPJ=HrvX#HMJJakjlkdM0!RzOIFotvcd{2l-9~gNif*UGaDw7X4x5OmSt>38X}`>Q%bFd(Xv|1VQpHmY(;6Ijj?8xnrb#G'
        b'h^=XBC}X2Drf6GjD>PP=rYI9e%%;$(G8C{|NVT>rOJ-SB5|c=omS}7w14d?>L`jhvR%(>6C`&O$$f09UmXV`VD`cqFi)^gfOfqGyDQQVIDP)?96l_v9MOKW93lXAA2_;5~62)njQ&`&;MAnuhgJfwfC8IJ!MA=#viEN~?T2#yoWYmaQi(@3Ejj|OP1kwhJT1yp5ZCKb#1x1?*NU>TqO(@y1H5oJ}Kt-C!2$78nMoPt!*r|X@87NGFMB1XIB%%b{M$$x5X`34+%%f=2Hq~v7jat%4B2^aEwk?g4%52RLZ7rCQSy7u+Qrlo#MJs7QwTYU9skUa54YH`n(WsLv6l`d+%C=<%t*mXfqib5wsG2PZp=MfJ1%#resU)_;OBBOaQ&S|yDXmt`SfQlY+L1)qQ)<~+izy;DMrlN;Vlk<jYii207KT!`Rt1fys)(j0wRyT|G8CCA6rm$(W{M#gTV}BnNmz}d$t4SAtuoC_B#|t()tY4$jew>_lVe7WM57@ZEky{Xt)U|(s}`|ZnkDY*XbmKlYReN6#0WL0+EtZVjI3gft87-qWSdl4fZD4?C{?CykVe!PwumZ?v8hs2NX8(<$ds!xOKqBFn^C2ek|L%lWg={mqft{y08J?=WX7o`n5@aIv0GxQO{tZ$5|cFpNEunMTUf@ZQKF`83q=-^(oGbCW=P4S1V+g=l9-aQnMET6n9Zg$7_|#DY+{oV8zwADShR^DLqtT(C2VOyiL}_+v0$@8EgEP+5jKX3#0i-xH5N^%v6&ev5wMbj1!ff4C5ez?G!hv^(<v#YN|}V%B(X*rOpIx1GK?6^)FTTGHYQ@4Oem0TjKZ?gXlqt0XsR(v%&D}6u$wBawoQc+#T2Vms1j=whN6U;Sb-Wu+gRGo3mVwgv9^;fnN=E$k!@pW+epwVD@jzbF}B9kTV|vYwl>-@*e0>G*=3rwq}Z7>)@h>A0?Q`JGR3MgQk6pzrIu4BSlHHP+fs!?QfyYawav9FVzW`Dm{F)@lWNtQWQ<l7n<!H<jj*(a*g~mkwTY~awurVGR`S;7*&<DCsM<Ehv8gmxGGNuIr5jcW0-7Ug)tN;Nt!-w}u{EhHX*QH$O@Ua<t&B+7u|sW&D*()yrnQO^OBJgYsxey>l+6W<R$(-@&84*oD`JIWu}wy-CN;2P*b7G5#j!|5tto6#N^2ENTWMyq0=CUch*6_LWki!w$W}2%YBObK'
        b'Q)Z)4w2akFwPBM{1*o>PZLDl+qPD=yp^T$!$u??cX$r`rXtZi8T4b3RR-;O4DI;wZY-%>3A~i{+F%(p6n<la(%|=UTjG~p2YTILI+i5IqZDcmkY^4^Mlt606h}$KxZ5FmRv>MutA{DWcrpnCCp=4>aF)5m64K&*oMT#a?#<ZIns1UJMWMZ+TF=&9QHVhPMjg~bjr5k97rj1deH71d&X3<y@jhbf3lnXSF#DptjRgI`4Ml2vuXuy>kBDN~li(5suu@)<8HiKIgv1%+#G%|}+mb6<K)s0bAsWfb4Ek@f`)s?VT%D|v2VzyDMXsbpIs%)|&G+Aj_p;(}-YBo_UXx1#%EGil@R8(q~*+$llBNSqW(l(}w+ZC~kMFp)))-9%{Sp~Ao0i>%Mjg4yBw%W4^Y6`%tOB!g}HDs+NV$3zMsM`vmEwg1YSYcRYZMHVCZB{n6F;rDa7RF+V##3rzD5}QPD;mlzmA2BYp|Dof8yi8fL~V*KNm?SALr~OZY-wSV6s*)`3dU9nD^qGVp-jaVHa5|*wk&LG8a61RjB41eqBRj3+X@94N^MF+BsDafV_Hob*v8nlqOC^7v}<C;jiy?t*2RlP&08|IQK-dZC}kS80a;k7VNBJuO4`=Kw%DvuidM!bP>RhPS|ejtF>RvTMvbJhTUs{78mOSH6`8gvwPPs7W@<K5RT4pyMvYlE#j&<FwoQ|3WYvoXjA}Gl6H!uP15r{2CMC6vY9ktEsHu=r%7UdN%^*z`jZKuwRE-+3wHcO-iZf``iL`4)7NRk25sOizv{abc4WdY^5vav7vsN{2O+!(X$_gZgEsSj&Vl@$}F=JGggf*IE+K9H6nyi|%jf)u3v_z<+sS4WKuq$k3W)c(yZHm}!O<Ojl7)x2RSk$JP%#CAe6s07RY)VNMGGi%BilR$IGe*H7B+O|-AlWd+8ziPNq7cEFjDj{|NXa#o2rC+GCe<|xvc<MZl)|xEj3UUEg&Sq5nJuuP6BU@LW@5EvF<Dx$lMJo3f{R70%B0lMv8A&%(PXs1+XiWvX|%?SS_(!;8c7ySl%hsx*|7<g5p0$$l+CPb7NoW)tZIo1OIBtp6w1x3V2fdj#bJ?ZF-Wr`15Jj}TShdMqbN{RpkboS)r!rPfVHG+B7(Awnp<iyN?HkRlW5UVwv$HIqQy$qw1A-|lQT<fRcvh~Y^Knb$l6t~)vbzJY+GYiF{&uDBWotm'
        b'Noc6HHI1=tC~XR32qlYYB-EQlQIg38qgxg$Ce<{yEo@q`QAR5kF>1tW(W4rwO|6YaF}Bg7(V2~@HLMJxO%Y;^sj^I=YcQ>fRbx|0Mv<tYEY*o@NHuM#vV~zxl>$bTQAP@^TWU?IAhn8PD`QsLS(L>Jt(h!rskB-`);6g%5g0WXt+QonD-;_=MzU3F8)IlTHDhYD$x%YenJtit#H(VPMOuwmOpH}PP=yH^EGA1^X4;9E%E^?P!%<^xMywXVXs9;WtfLfKG>vJMiVDUwg+`=EqK!2STGXkilA1F>n+h6~(WM}fOGe2|EF~KvRFay;3>3nV7(o%Wi)<RCh_xlLiyBKQX3T0akYg;08G}ruCddsWq=A-AMJcN$Fl$t6ZK)Qf$%?I$TB8Xx+8L@fM$~FeqElg84MxO;GgC~~6I)Eyike!&TSVJYt7gqrhSiiQlw#J)TBb(I!z47etP3S=NLx0B)h(dfqS+<13t1&r!q{ramdK^Gv9X#P32jqkR>q-<)Mmvot7h7PA+&7PRk9mZTTsm<Y%;Lgwl=KTtkh(+H5SROvMp&1sJ10+rDick){U(jTQZTB+BT3@ZK<<rHYiYPGPc&TSYm}X%W1IG88wKlY?Nr&wQQP=t*H`GwFRIlq+2Y-F_grcQ&t+*W{YJQ*r~LsY#UV-ZBeyFZH-wVYQ(X$K}OXZC5CAOVW!oRw9$=f#iUy@Y*u7Vs%kNrwn?!zsJ5FkL9tUL*wSWf7}V0F+QGKPF{y<Nt(jQV+a;M)RisMAg0fo1K+P?hvr(%gQB9=8X{stJ#>Eyj5p5(YO{+<pP*x}sV`*(om0N8rtwRZHG)yZ=X_nS$Gi9b4t7KTPNwsL&qSRWojb?2{vO`T`%V;x7S+iRpR;FpAWi~-Vg(Gc>!Yq+QvYQpOHl(71P@1A9Mzt8WD7H!~ZLw=ujhbw1p|+qkY$>u-$+jeIYAuQ_7SS-92C!NswMLRLl$6-oF+!TQDUC&9TWw;SV`$YTBG#6bSw*uUqZ-CZrqgLyw8<GThSb)HHDJc8Mzc0FCdOvcTPBTdqiv+yVw$lKrfOPBuu+LgLXDNSCMm79gp8|b(6X6Oh8j{?qNZ&ONs)@Erdu{?MoOl|CbWxbNCX%}#<MdeD>a)k&5CO>S}>Nx%2Q<pHA^xo5k_r>NiteXCZZ{16eQDFt+FCpMKmdF!iL*c%%;>?l}WZ}kii;?(YCBB6>CTm'
        b'6eXIOwvDwjVrmw(88+DpG+5ZgZ50?JGf`PKmJ>G0*ubpKqH3cfTVhR;#*M86kz*EZXsc{Zk*u1dKo(N67Ak^964*(ls*5JZsS4G!*|yD*w3gO27G@S(8q`&qWR{Grip^r%R?5tvp_+}AnW##JNo7XWw6>rq$zp<uODk5BY{?T@G*;A>HrpjqQ6Xz-hAV0|lVeGhn>AH4Bn4v@&09=ui)k@hGiGg>DNRsQN;KLcYBq`@v}_cSiy*Yh*-K*9EJU=WreGMBX-cHo5XjY()N5vHD$L0W7@EY2WP-GkHpZc0u$IWOYAH%1Ds0m;Lt0x%n3_?gCembRY?zHm$)%cA0@0Xkf@w7*RLvz788)*j4MiG7L=rHn*|M`~1zAm-Hq_E-7A;X^*s)sHWd&^_Ce^T`CK_UuMN>5*m|pYSTg@dAq|C^K-@5HeGL&W;L?yIDl%+*z+f1=y+KNc5ShbB<)-|$YOtO@0Vm380lWbZ@s5PTi7K>sNVAO3E)LU90!Lf~uVl`?u+AS8_8n!X3MQIX~7L!|KO-9x=Ak`FQY>;b3WlEA(ZHrnmVk{)p8MIWGRxHuB#cdf8rpZ%mh^d<xwTeq1*{w{`1*(myl19|a7Aln4TPV<M(%4~(YE1<hlBO#gQ7tq@6wF2}YR0880a0cmQ6`YmX)=tKX-y_JD#@hDV{H;!GL)&3&17PrmSwUvW|K=&KvQi4HW(?3R$4K()WbzFteR}1Qe>LSV#-k|Q6+<EmP$o4G-WB1A|)D0851;_rHf>?psb2nZIws_Z2=N%NNie-qSnY;Cecx8D#p-QDl<yjWmOHEQwwdVs!cM+)Qd%w$*Gy7Xe`Z=Nq|yi6vY^zlO=+UNwXq?%~iCDHb$|fhHXaCwL(x9Vi97EQmLrOf~Lb(n9NzJDJ7WHYDs9?vK1ICv6M<?ZMHOPSgmO)ixpT}GcvYjtZf@;qhL0&Z3fkgCTeJjlFEq-H8D+Dk~S+)n;R2DXw4&KBCM9CVx<C^8x^K$DN&+OBN~iYwOb=5QxUCIsiP#3pfOn}+GUxcBUDL^7J@@Y*tE)u%%dACX*R5C1hkuFQI&-X)gZJh5)@jpV$*2_Vk$DN4IwPkBGXKYg)3r<V^XlR%V^V5AdF2iWRj&#G@#aPlCx}R%w~xYnXxumB&MjdEsG^+rXsRyDQKEzGTBw4ifNNd7&b`;#7wejv8c+}rmR~VN|>Rh6Ju=*NNO6G'
        b'sEXSXike22q?VG&BO*+u7}g4#H7TWoM$=MeMH)uY5on_tw3Z<dNVT#yL2QYvXsl$cRA}2YjkanLGcgj9W|rBeYAsP>jkU3Dfe4su5kz7WYBnuq##pvC)-kOjMw((~l*JKLNMemCvuT<MX0efyvo^_X8j3BVk*$_M(<<1bG8<*JjiRWuWRxj1hAD}aMA|lKjan)r2y0l=CP++yvWnYUO<Ic@qiHtOXr^GOsw*ZfAX7<A8#6>2WfsLsM%c7kEhZ!?+B8~}nP|2(1}#RTQHo1xOpL^8Wok8JV<yq7M%pPfYKk^U$fnptS(94H8lseoZ6u{6h_cyB08-M)7B-DC#KB7#OeO$~TSZZ=0K_ULAsJZ&%4DHs7E3Y`#G6AflUZcRQ4pronkGe3RBW1&n^=uZwPR$m%9BQoiKb*)AfT~949RQ}WQ@s?f=IN>GD@3MVq(OyL77WzkjrQiVvMpA7&Rhov8|?B#>KR4u}zA}DrHk5gh?eaNNQS5G6^Oqn#OAi%B04YX*7{yLurwX8zr%1r4mq6QpAZikkqD@%nMQ?iIq0UVrJTbQkyUm%}W+oH3XAPX{ZrQShGzEDkz%L%Fq%tk{L-RN<g%24GJY?8VM;Zl_?<w8bcW*$r+}T15!wZMq<T_LPTw&WrEV1DKZ*`Lc#`U$q36LHK7t~NRmX6Dl{8PV@6>LMk-PwvLT9$8e~GX4d$<&-fpy7lFX7Vk`~Iwt($B%t5Q<hfn+sm1!lmkY)E9WOBAhyR%oiG)G1p{jHRVTvlVEx4XL#l+O`Q{XknB~P}>yEi&8B{+JQ?|jJ8#!nY6PbX<BTiC6*#&S&9)hDA}l_n{5h4v_z7&jMXB9w#!KxCMc^!N|s`hjUsHD6|8EpYBp0cMOh%q%-Yt}EoRAW8q-3SNi$Kbn_|Y+Q)sYMYi+Su7R{D56v;MiKr3LZ*)^?LwPI{$(pomk(KSkKiZt768pfk0ptD(Q*-`~%GSe#>n$v1ECdk&K4NTdj*u`rjLs%`X5nByLS)*#niLyyF)Tx$HDrC)VLnt*eHmYlvTG&!-Y#J*{YLdyKWoDI@3u>8?31MNj(v6rzmMtx^P;ARf5=zQeY7I@R1R+gnV<S?jt1zvxWmH>eX(p=>#x=33sMSMBsy5O}n?-{)q=somveP2cvmq>NBWVLz#f_>$+Nfn_qhf$l3S`zTHlkv-jBHjmWkQQv8)=(KZDmGMwWMPW'
        b'G)XlkXjIj)2&9-=$zy9+)mXHeHqo&*EofwIrkiGFwFpVAV5VbJBw;HtLs7CzH3V%UTQo}xHfe3Kp|nj}q_!$-p&He)nwhq?HY*G@v?@iW)iX?^2}m-AOieUONl4O~iEW}ytY*cvj3%)Lv89$%7S$##ZH*0B*(TbX5;khvRw&jYHJX|VwG>rGwl<SwG-j!_M#-#HC7NX#YSFf}wQNjU1!SbK)TM1fZK6R`#c10#mb7Zv#WK=qwu)O5B8y^Fwwn-ZP}UntwrUCuLA5fHY}K(fBD6H7Y^|GGBF4o@Z4s~=Y*@B5ZLDf#VxwDF+Zdx-#M!lKTB=!+%(F;liY=;!P;6Sv7>H96+huJiv9mH*(>0dOO;xg_EflSa+ZLN`LnzIPq^X$OB50FYG@%mBv6z}n(llE!nzAui(<I6vVrZ7tn_7ly+Zr(z%Oo>Vg*6InqO!6k%EroVg)AkBlF|}rhLdfSP^>JOGSxJhY_OXtw6-la%28V)n^}uCRf^iNnO3yO(k-!JHf>`o5Xn|zwpQAcZBcC)(NYx|q{IfPwH7iG)h1eHw2Ye-GRA6aQL4mjgjBZ51T?cywW&>3OvWj-C0NXq(WY5g$!r9+Q&nc$Ygt7@MYNdKX0$+UV_M5CZG^H~HDVRE*+m*LVo2J88$~9KQfZYa%+@Weu(CxYgivZ0)NENM5|u?1$%#ygjZ&6ICN*s}F^s8cG?dw)Bq?N*Z4{YQicMLJCQT&ODXeJPO<FCMD>lmo6xN2MNQr5YTG-l+6bnrnOA#A2CTmiKw3<So#c4HcS|C<zrj}Y{6x70~*<!`2EgG8yR;1fyW`?AbF>6a>7%a(Xt)db(#<qwxirT3*tkThvB{tOAsG^fuXfn2}BSwr^j7G|oY-OghYckZDvoW+=Y-ue_OK239(i>vbTBIXX(@hwI8Z2t0w#KooQI@9D4U<zE8(K9+jT8{mSW67pRHlTbDl0ZogvCtJmXwigF<6<XXjGe2WhO|bG+P;oHo{{iX3b?r$+a?RQ!v<8HqlIxl#&#%qzRPGGEoI4DYiD+8AOduT3MrQmIl?NEXrk*MQldeEgKlNq?<CCBv`GLkyWu(ipJSll*&+=D>STFBQcVi)h0A+C8!f*W;Pm1QmL}bR1(G#)MYkOvYA6|Ce|q_BC8fQirB3!nk<&eGKy@FRg+pxGNmP}N`jyvNkKqbu}!VBQKp)<DJEKNHdAOMS!-ll'
        b'DNAe;Yg8oEvtdP+SfXZylTssX8n$SgV{KMd4OpzGW@{^GS!UEqYcnj`Q&?t`R?^msMu>}MNQyCH*=CDIlS@j)h?7!S12(B_X`;2Xn;BRZDYm4xtTv`7)|s`o(2*LciJB&&6`4xdwnJ)?*_O3xD5jelnWUpY+EpPDP|Z}9lT$UJHHu3VW~Rj$v>B8^8YwDE8(D!%YBe^L5~$dXnQd&^Bxah6OJzk(ltw7Z(8Fp=Q7cMTHf6F=Y-2Gr1~yH#G}RQzt2VQ0AXaTG%9*6rX{v%M3c^}VY#C{_YT72oZ9vGemW&iKvl@n`8n$LBwQR#H7BpzB8k1C1V{NF`){{tKHKSB(MzyvfwKht&TPm%Rt$-D_H5k>6Y->iNYSK)gmSEMk)wUIq+L)TfQAI>!MUxh&tkBw$*rR1u(Xv|#R@JnPq8mvYO_ft<TP3o#idNRNLe`bF17l$}ift8LsTX2fKwDB<BCTk)qPCFMOHr*D)~1kDY|xgBQ6|wzipf%;B+6r0+KXb)Ln8$-OcoOxM%02e11SvHrhqa^NGT~wB8>`Bg0yWVMzLtNfUF6v6>2t(qM+LdB~hZ-wk?ZlG(|AbSjDVrHnFuyX*Mmk!CO&QsWFYTYbyn9n6$#8M5S6bv?-QNky}}9n#mg#u}oB!G$CX*q{*5lH6c`3qR{}cn$%IK8L(oKq}DW)z%7j>Mu^%h#Y{3XHkj4~QCdljBT0;rnWGa6A%Z0_vKACnG?JB=l#)WRv`AzIMVN@dY*J=gSw$*jF;s1`YEh#`ftZp|7@!$oh!ayqQC1pjQ!^y0jAGkjv6)I{tTML2QZTJX(``nm(Y0dR2CW(^6Dw-T6|)oy&5FekGNROKLb0)|CA4d418OX7qKc|Ch9HbmYZj!`RKg=hqzgr{t(j77j9STx(Y7s(6_UxIwF@zdHc2A_Y?P+9*s-x>F{@HoWugrfM$D+zlUUluq`{`qwPk><mVs>1vXqt*)-^(Eu~A~wWGOaHR28E}D<!Eiqhgk%i$$@M6_mz{Mihi<!m`%WShbe6C9Nw8(i==hwQVxPM%yb&q}8@9gDXbB8%s9UQnON^Hn!1Z(k7}V(IZyMY*9fChQ_qWuuZh2X-T5WWXm>$tkPp`5S1$^wp%7d34>ckOGOmQs@PRssYtHSDpuCgTM$axRH?Kp1Q^)OHd|qWXlxeA5r6S_BvXY63Qc@t&;'
    )
    data=bz2.decompress(base64.b85decode(encoded))
    require(len(data)==1586573 and max(data)<=1)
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
        for a,b,c,t,who,p,sgn in tensors:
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
                        require(late and 0<=third<=217 and delta==23000)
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
LATE = (3, 0, (0, 166, ([(10000, 52500), (5000, 2873416), (4750, 2472262), (-1775, 6735062)], [], [226258, 226258, 226788, 226258], [], [], [], []), (0, 249, (1, 108, (0, 220, ([(10000, 52500), (5250, 1360090), (5000, 4082758), (-2000, 8595493)], [], [200829, 200829, 200829, 200047], [], [], [], []), ([(10000, 52500), (5250, 3630156), (5000, 1831711), (-2250, 8190209), (2675, 166), (5100, 548), (5900, 1158), (1850, 6102), (1750, 4620)], [], [189661, 189633, 189633, 188598], [], [], [(2675, 5100, 5900, 1, 3, 1870, -1, 24)], [(1750, 1850, 1850, 2, 2, 1, 1017), (1750, 1850, 1850, 1, 1, 1, 1017), (1650, 1750, 1750, 2, 2, 1, 770), (1650, 1750, 1750, 1, 1, 1, 770)])), ([(10000, 52500), (5250, 3473585), (5000, 1998443), (-2250, 8228041), (1875, 149)], [(1750, 10029)], [190052, 191040, 189804, 188088], [], [], [], [])), (1, 108, (0, 290, (1, 54, (0, 269, ([(10000, 52500), (-2250, 1063420), (5375, 4490078), (-5625, 3605283), (-2450, 479780), (1200, 1362), (1300, 3632), (1375, 2270), (2025, 59908), (4500, 239632), (8150, 179724)], [], [175892, 175894, 175892, 173746], [], [(1200, 1300, 1375, 3, 2, 227), (1200, 1300, 1375, 3, 0, 227), (2025, 4500, 8150, 2, 3, 29954)], [], []), (1, 27, ([(10000, 52500), (5500, 2251668), (5375, 2872662), (-6050, 1948446), (-2525, 4365402), (-2550, 3934633)], [], [165065, 165065, 165065, 162903], [], [], [], []), (4, 190, (5, 190, ([(10000, 52500), (5750, 5711030), (1875, 147408), (-2200, 7474335)], [], [117404, 117404, 117404, 107509], [], [], [], []), ([(10000, 52500), (5500, 4262667), (2250, 16169), (1900, 27750), (2125, 4772), (-2700, 254718), (-6025, 829384), (-6050, 3180683), (2300, 23476), (4750, 46952), (8150, 160926), (2100, 30166), (4500, 241328)], [], [162939, 161419, 162939, 159837], [(2300, 4750, 8150, 2, 3, 5869, -1), (2100, 4500, 8150, 2, 3, 15083, 1)], [], [], [])), ([(10000, 52500), (5500, 1960404), (5375, 2425402), (1900, 5000), (2125, 4103), (-6075, 3872958), (2300, 100680), (4750, 127344), (8150, 191016), (1950, 16191), (2400, 2313)], [], [163783, 163783, 160507, 162445], [(2300, 4750, 8150, 2, 3, 15918, -1), (1950, 2300, 2400, 7, 2, 2313, 1)], [], [], [])))), (2, 54, (0, 269, (1, 81, ([(10000, 52500), (-2500, 1162561), (5375, 4137003), (-5625, 3598685), (1600, 6406), (1650, 7196), (1750, 2178), (1550, 1388), (2150, 17329), (5100, 138632), (6500, 121303), (2200, 45248), (4750, 361984), (8150, 135744)], [], [176992, 176992, 177580, 173358], [(2200, 4750, 8150, 2, 3, 22624, 1)], [(1600, 1650, 1750, 5, 2, 726), (1550, 1600, 1650, 4, 2, 347), (2150, 5100, 6500, 1, 3, 17329)], [], []), (4, 190, ([(10000, 52500), (5250, 1294459), (5375, 2430980), (-5625, 2640596), (1875, 5776), (1900, 49015), (2400, 57591), (4900, 11056), (5900, 19348), (5100, 877232), (6200, 383789)], [(1375, 47581)], [183254, 187010, 183496, 178467], [(2400, 4900, 5900, 1, 3, 1382, -1), (2400, 5100, 6200, 1, 3, 54827, 1)], [], [], []), ([(10000, 52500), (5250, 805757), (2000, 29228), (5375, 3432196), (-5625, 3209701), (1975, 9558), (2400, 64114), (4900, 256456), (5900, 448798)], [(1250, 3296), (1375, 37386)], [179524, 182615, 178965, 176504], [(2400, 4900, 5900, 1, 3, 32057, -1)], [], [], []))), (1, 81, (4, 190, (5, 190, ([(10000, 52500), (-2250, 6737784), (1875, 12025), (1900, 125107), (5650, 5664221)], [(1000, 4742), (1125, 1333)], [128661, 129008, 128775, 121443], [], [], [], []), ([(10000, 52500), (1875, 41260), (5525, 4253206), (-6075, 4421948), (2300, 54640), (4750, 218560), (8150, 163920)], [(1750, 3515), (2000, 8091)], [158858, 157566, 159036, 157170], [], [(2300, 4750, 8150, 2, 3, 27320)], [], [])), (2, 27, ([(10000, 52500), (5500, 1465025), (5375, 2420446), (1925, 34065), (-6075, 3952582), (-2450, 1051609), (2250, 16358), (4750, 65432), (8150, 330870), (2675, 93932), (5350, 375728)], [(750, 5012)], [162593, 162809, 161701, 161278], [], [(2250, 4750, 8150, 2, 3, 8179), (2675, 5350, 8150, 2, 3, 46966)], [], []), (0, 279, ([(10000, 52500), (5500, 1056541), (5375, 3218942), (1900, 21098), (-5850, 4073230), (2200, 69990), (4750, 279960), (8150, 209970)], [(3000, 7862)], [168826, 169365, 167141, 168364], [], [(2200, 4750, 8150, 2, 3, 34995)], [], []), ([(10000, 52500), (5500, 3588213), (5375, 349150), (1925, 40573), (-6075, 4337438), (2250, 25572), (4750, 102288), (8150, 292410), (2675, 71898), (5350, 287592)], [(3000, 5817)], [157478, 157828, 155882, 155718], [], [(2250, 4750, 8150, 2, 3, 12786), (2675, 5350, 8150, 2, 3, 35949)], [], [])))), (4, 190, (5, 190, ([(10000, 52500), (-2250, 3637142), (1900, 137748), (5550, 5617382)], [(1250, 42207), (1375, 18218)], [144268, 148664, 144117, 136463], [], [], [], []), ([(10000, 52500), (1875, 38271), (5575, 4493540), (-6075, 4304316), (2300, 30630), (4750, 122520), (8150, 92725), (1850, 5845), (2100, 6680)], [(1750, 10596), (2000, 16391)], [152357, 152649, 152114, 149614], [], [(2300, 4750, 8150, 2, 3, 15315), (1850, 2100, 8150, 7, 1, 835)], [], [])), (5, 190, (2, 27, (2, 13, (0, 279, (1, 94, ([(10000, 52500), (5500, 3898128), (-5750, 4477697), (2100, 1107), (2125, 1122), (-2650, 1488928), (1200, 511), (1950, 2352), (2025, 73), (1450, 518), (2200, 74), (2300, 74460), (4900, 595680), (8150, 223380)], [(1000, 3812), (1125, 5068)], [168071, 168499, 170631, 162988], [(1200, 1950, 2025, 7, 1, 73, 1), (1450, 1950, 2200, 7, 1, 74, 1), (2300, 4900, 8150, 2, 3, 37230, 1)], [], [], []), (4, 211, ([(10000, 52500), (5250, 4267097), (2200, 78458), (5100, 627664), (6500, 549206), (1375, 3493), (2100, 62784), (2150, 3924), (1650, 23975)], [(1000, 7184), (1125, 81382), (1250, 35888)], [179617, 185880, 180766, 171975], [(1375, 2100, 2150, 7, 1, 499, 1), (1650, 2100, 2150, 7, 1, 3425, 1)], [(2200, 5100, 6500, 1, 3, 78458)], [], []), ([(10000, 52500), (5500, 3353455), (5375, 916052), (-5850, 4338607), (1500, 3885), (2150, 11888), (2200, 743), (1750, 1316), (2400, 84740), (4500, 169480), (6800, 254220)], [(1000, 407), (1125, 13719), (1250, 25679)], [170239, 172511, 171711, 165372], [(1500, 2150, 2200, 7, 1, 555, 1), (1750, 2150, 2200, 7, 1, 188, 1), (2400, 4500, 6800, 2, 3, 21185, -1)], [], [], []))), (1, 94, ([(10000, 52500), (-2750, 1811471), (2100, 376), (2125, 743), (5525, 3518991), (-5900, 4541107), (1200, 315), (1950, 784), (2025, 49), (1375, 28), (2500, 101424), (5100, 811392), (8150, 304272)], [(750, 1291)], [161902, 161919, 164641, 155681], [(1200, 1950, 2025, 7, 1, 45, 1), (1375, 1950, 2025, 7, 1, 4, 1), (2500, 5100, 8150, 2, 3, 50712, 1)], [], [], []), (4, 211, ([(10000, 52500), (2125, 91438), (2200, 353782), (5100, 2830256), (6500, 2476474)], [(1000, 704)], [153703, 153765, 164356, 137507], [], [(2200, 5100, 6500, 1, 3, 353782)], [], []), ([(10000, 52500), (5500, 3766370), (2250, 467), (-5950, 297364), (-5975, 4446423), (1500, 4718), (2150, 13712), (2200, 857), (1750, 1281), (2500, 74032), (5100, 592256), (8150, 222096)], [(1125, 12641), (1250, 30041)], [165839, 168239, 167896, 159686], [(1500, 2150, 2200, 7, 1, 674, 1), (1750, 2150, 2200, 7, 1, 183, 1), (2500, 5100, 8150, 2, 3, 37016, 1)], [], [], [])))), (0, 279, (1, 94, ([(10000, 52500), (5500, 1229234), (5375, 2654155), (1925, 2596), (1950, 21024), (-5850, 4259339), (2400, 32434), (5350, 259472), (6500, 227038), (2300, 65436), (4500, 130872), (7100, 196308)], [(750, 302), (1000, 947)], [169081, 169150, 169428, 166553], [(2300, 4500, 7100, 2, 3, 16359, -1)], [(2400, 5350, 6500, 1, 3, 32434)], [], []), ([(10000, 52500), (5500, 2771005), (5375, 1004300), (2100, 6605), (-5850, 4180459), (1750, 4452), (2025, 10176), (2400, 85518), (4900, 342072), (5900, 598626)], [(1250, 28829), (1375, 7221)], [171172, 173596, 172211, 166589], [(1750, 2025, 2100, 7, 1, 636, 1), (2400, 4900, 5900, 1, 3, 42759, -1)], [], [], [])), (1, 94, ([(10000, 52500), (5500, 3743256), (5375, 183213), (1925, 3207), (1950, 676), (-5925, 226890), (-5950, 5179170), (2400, 24160), (6800, 169120), (2300, 75296), (4750, 150592), (7800, 225888)], [], [160795, 160795, 162425, 156253], [(2300, 4750, 7800, 2, 3, 18824, -1)], [(2400, 5500, 6800, 1, 3, 24160)], [], []), (4, 211, ([(10000, 52500), (5500, 1792108), (2125, 110731), (2200, 242418), (5100, 1939344), (6500, 1696926)], [(750, 7841), (1375, 17146)], [147681, 149431, 152434, 136018], [], [(2200, 5100, 6500, 1, 3, 242418)], [], []), ([(10000, 52500), (5500, 3587953), (2125, 27336), (-5950, 2933640), (-5975, 1291734), (2150, 3384), (2200, 6768), (2250, 3384), (2675, 96994), (5100, 775952), (7400, 290982)], [(1125, 4675), (1250, 25943)], [165934, 168084, 166288, 161932], [(2675, 5100, 7400, 2, 3, 48497, 1)], [(2150, 2200, 2250, 4, 2, 846)], [], []))))), (0, 279, ([(10000, 52500), (5375, 2363717), (2025, 36761), (2050, 8316), (-5850, 3422814), (2675, 44874), (5100, 717984), (5900, 314118), (2750, 60775), (5350, 972400), (6200, 425425)], [(1125, 7663), (1250, 26692)], [177314, 179716, 177310, 173417], [(2675, 5100, 5900, 1, 3, 44874, 1), (2750, 5350, 6200, 1, 3, 60775, 1)], [], [], []), (1, 94, ([(10000, 52500), (5500, 3545075), (2000, 27145), (2025, 3517), (-5900, 4554115), (-5925, 158329), (2400, 11668), (5350, 93344), (6500, 81676), (2500, 80906), (5100, 647248), (8150, 242718)], [(750, 257)], [163523, 163537, 164002, 158794], [(2500, 5100, 8150, 2, 3, 40453, 1)], [(2400, 5350, 6500, 1, 3, 11668)], [], []), (4, 211, ([(10000, 52500), (5500, 2948343), (2125, 139815), (5525, 664352), (2200, 127574), (5100, 1020592), (6500, 893018)], [(750, 18671), (1250, 23891), (1375, 15091)], [145053, 148802, 144417, 137510], [], [(2200, 5100, 6500, 1, 3, 127574)], [], []), ([(10000, 52500), (-6000, 3779206), (5375, 2286321), (2025, 7666), (2150, 19904), (2200, 22998), (2750, 104828), (5350, 1677248), (6200, 733796)], [(1000, 5531), (1125, 8029), (1250, 14714)], [169582, 171465, 168834, 166176], [(2025, 2150, 2200, 2, 2, 1726, -1), (2025, 2150, 2200, 2, 2, 381, 1), (2750, 5350, 6200, 1, 3, 104828, 1)], [], [], []))))), ([(10000, 52500), (5250, 3657041), (2250, 76951), (5375, 1815625), (1875, 110502), (-6050, 55079)], [], [169712, 160347, 164267, 178890], [], [], [], []))))), (0, 269, (1, 81, ([(10000, 52500), (5375, 4093368), (-5625, 3744938), (1875, 9335), (1600, 4910), (1650, 7856), (1750, 2946), (2300, 32716), (5100, 261728), (6200, 229012), (2250, 54192), (4500, 108384), (7100, 162576)], [], [177077, 176952, 176952, 173619], [(2250, 4500, 7100, 2, 3, 13548, -1)], [(1600, 1650, 1750, 5, 2, 491), (2300, 5100, 6200, 1, 3, 32716), (1600, 1650, 1750, 5, 1, 491)], [], []), (4, 190, (5, 190, ([(10000, 52500), (5250, 4397111), (5375, 369614), (1900, 108752), (2200, 60078), (4750, 240312), (5900, 420546), (1650, 980), (1750, 1960), (1850, 2940)], [(1500, 6642), (1625, 11396)], [184617, 184206, 182257, 178676], [(2200, 4750, 5900, 1, 3, 30039, -1), (1650, 1750, 1850, 2, 1, 245, -1)], [], [], []), ([(10000, 52500), (5250, 4732922), (2000, 4212), (5375, 526919), (-5625, 1435591), (1900, 54759), (2025, 36750)], [(2000, 4659)], [183047, 177117, 179344, 183179], [], [], [], [])), ([(10000, 52500), (5250, 3448060), (5375, 1374233), (-5625, 1801579), (2400, 32576), (4900, 130304), (5900, 228032), (2100, 82065)], [(1750, 15092), (2000, 11449)], [180952, 181936, 175763, 180134], [(2400, 4900, 5900, 1, 3, 16288, -1)], [], [], [(1950, 2100, 2100, 2, 2, 1, 27355)]))), (1, 81, (4, 190, (5, 190, ([(10000, 52500), (-2250, 5971490), (1875, 100207), (1900, 45531), (5650, 5664221)], [], [129125, 128606, 128606, 121647], [], [], [], []), ([(10000, 52500), (5500, 3553299), (5375, 241768), (1925, 21223), (1950, 28130), (-6075, 4174297), (2250, 17846), (5350, 478704), (6800, 124922), (2500, 41992), (6500, 293944)], [], [156926, 153864, 155789, 154255], [], [(2250, 5350, 6800, 1, 3, 17846), (2500, 5350, 6500, 1, 3, 41992)], [], [])), ([(10000, 52500), (5500, 2619745), (5375, 1038150), (1950, 48010), (1975, 7607), (-6075, 3906337), (2500, 70979), (5350, 567832), (6500, 496853)], [], [159465, 158282, 156246, 157079], [], [(2500, 5350, 6500, 1, 3, 70979)], [], [])), (4, 190, (5, 190, ([(10000, 52500), (1900, 164095), (5525, 5064713), (2025, 35127), (5100, 281016), (6800, 245889)], [(1750, 11221), (2000, 19047)], [147562, 148057, 144735, 137785], [], [(2025, 5100, 6800, 1, 3, 35127)], [], []), ([(10000, 52500), (5500, 3655184), (1900, 6006), (1975, 2612), (-6075, 3664652), (2400, 31123), (5100, 316491), (6200, 217859), (1950, 6109), (2025, 27923), (2150, 3665), (2675, 76267), (5900, 533865)], [(2250, 13728)], [165084, 164070, 163306, 159722], [], [], [(2400, 5100, 6200, 1, 3, 351925, -1, 24), (1950, 2025, 2150, 5, 1, 37696, 1, 16), (2675, 5100, 5900, 1, 3, 823676, -1, 16)], [])), (5, 190, (2, 81, ([(10000, 52500), (2000, 4027), (5375, 3435267), (1975, 22710), (-6050, 4192228), (2500, 99443), (5350, 336181), (6500, 696099), (2800, 20622), (6200, 144352)], [(3000, 13265)], [166563, 167451, 165594, 161969], [], [], [(2500, 5350, 6500, 1, 3, 1073981, -1, 16), (2800, 5350, 6200, 1, 3, 222713, -1, 16)], []), ([(10000, 52500), (5550, 252408), (5575, 3879061), (-6075, 3742966), (2750, 29929), (5350, 478864), (6200, 209503), (2100, 65784), (2150, 10026)], [], [153377, 149936, 147721, 148078], [(2750, 5350, 6200, 1, 3, 29929, 1)], [], [], [(2025, 2100, 2100, 2, 2, 1, 21928), (2025, 2150, 2150, 2, 2, 1, 3342)])), ([(10000, 52500), (5500, 918301), (5375, 4628912), (2125, 195907)], [], [157209, 148962, 148962, 161108], [], [], [], []))))))), (1, 54, (0, 311, ([(10000, 52500), (-6375, 5170251), (5650, 1525849), (5675, 2419855), (-2450, 1156067), (1300, 1688), (1375, 3376), (1450, 1688), (2200, 61704), (4750, 246816), (8150, 185112)], [], [143406, 143406, 143409, 138454], [], [(1300, 1375, 1450, 4, 0, 211), (1300, 1375, 1450, 4, 1, 211), (2200, 4750, 8150, 2, 3, 30852)], [], []), ([(10000, 52500), (-6500, 3459568), (6125, 4268171), (-2875, 3005961), (-6625, 2539125), (1875, 15725)], [], [96029, 96029, 96029, 86705], [], [], [], [])), (2, 54, (0, 311, (1, 81, (4, 190, ([(10000, 52500), (-6250, 3804638), (-2500, 1197085), (-6375, 843897), (1875, 10916), (5600, 3707689), (-2525, 113976), (1600, 4805), (1650, 7688), (1750, 2883), (2300, 11326), (4900, 45304), (8150, 330186), (2675, 98736), (5350, 394944)], [], [147382, 147382, 147782, 142254], [], [(1600, 1650, 1750, 5, 2, 961), (2300, 4900, 8150, 2, 3, 5663), (2675, 5350, 8150, 2, 3, 49368)], [], []), ([(10000, 52500), (-6250, 205994), (-6375, 4776568), (1925, 13970), (1950, 23853), (5600, 3714257), (2300, 18176), (4900, 72704), (8150, 281070), (2675, 75514), (5350, 302056)], [(750, 5351), (1000, 68), (1125, 4149)], [145760, 146323, 144529, 142643], [], [(2300, 4900, 8150, 2, 3, 9088), (2675, 5350, 8150, 2, 3, 37757)], [], [])), (4, 190, (5, 190, ([(10000, 52500), (6125, 5836636), (1900, 266736), (1925, 8907)], [(1250, 33432), (1375, 75899)], [83075, 91413, 84129, 60799], [], [], [], []), ([(10000, 52500), (-6500, 3070456), (-6375, 1738413), (1875, 22571), (5650, 4130239), (2400, 41674), (4900, 166696), (8150, 125022), (1850, 10836), (2025, 12384), (4750, 1548)], [(1750, 13937), (2000, 10507)], [142688, 143017, 142686, 138667], [], [(2400, 4900, 8150, 2, 3, 20837), (1850, 2025, 4750, 7, 1, 1548)], [], [])), (5, 190, (2, 27, (2, 13, (0, 300, (1, 94, ([(10000, 52500), (-6125, 5753675), (5575, 3267467), (5600, 276007), (-6150, 82638), (2675, 25330), (5350, 101320), (8150, 275538), (2400, 17042), (5500, 136336), (6800, 119294), (2300, 66516), (4750, 133032)], [], [151831, 151831, 153767, 146054], [(2300, 4750, 8150, 2, 3, 16629, -1)], [(2675, 5350, 8150, 2, 3, 12665), (2400, 5500, 6800, 1, 3, 17042)], [], []), (4, 211, ([(10000, 52500), (5875, 5729751), (2125, 176592), (-2575, 6098282)], [(1250, 37430)], [102360, 105029, 102692, 91433], [], [], [], []), ([(10000, 52500), (-6125, 71207), (5650, 3685121), (-6100, 5608082), (2675, 14140), (5500, 117440), (6500, 98980), (2400, 540), (6800, 3780), (1300, 14), (2150, 4016), (2200, 251), (2500, 92832), (4750, 185664), (7400, 278496), (1650, 1743)], [(1125, 2081), (1250, 12325)], [149139, 150028, 151165, 142705], [(1300, 2150, 2200, 7, 1, 2, 1), (2500, 4750, 7400, 2, 3, 23208, -1), (1650, 2150, 2200, 7, 1, 249, 1)], [(2675, 5500, 6500, 1, 3, 14140), (2400, 5500, 6800, 1, 3, 540)], [], []))), ([(10000, 52500), (5750, 3424530), (-6250, 4090346), (-6375, 2344579), (2500, 86141), (5700, 143800), (7100, 1267), (2750, 17794), (6800, 124558), (1375, 14), (2100, 32), (2150, 2), (4900, 171920), (7800, 257880)], [(1250, 4549)], [137100, 137428, 139315, 129509], [(1375, 2100, 2150, 7, 1, 2, 1), (2500, 4900, 7800, 2, 3, 21490, -1)], [(2500, 5700, 7100, 1, 3, 181), (2750, 5700, 6800, 1, 3, 17794)], [], [])), (0, 300, (1, 94, ([(10000, 52500), (-6125, 5793281), (5550, 815589), (5575, 2475186), (-6150, 42684), (2400, 13395), (5500, 362608), (6800, 93765), (2675, 31931), (6500, 223517), (1375, 259), (1950, 592), (2025, 37), (2300, 66152), (4750, 132304), (8150, 198456)], [(750, 774)], [152743, 152758, 154551, 146914], [(1375, 1950, 2025, 7, 1, 37, 1), (2300, 4750, 8150, 2, 3, 16538, -1)], [(2400, 5500, 6800, 1, 3, 13395), (2675, 5500, 6500, 1, 3, 31931)], [], []), (4, 211, ([(10000, 52500), (5875, 5729751), (2100, 229351), (2125, 45408)], [(1125, 12580), (1250, 71956)], [103569, 109324, 99566, 93871], [], [], [], []), ([(10000, 52500), (5575, 2946929), (-6075, 5733251), (2150, 3676), (2200, 7352), (2250, 3676), (2500, 1664), (5350, 993200), (6500, 11648), (2675, 122486), (8150, 367458)], [(1250, 5731)], [154994, 155407, 157658, 148120], [(2675, 5350, 8150, 2, 3, 61243, 1)], [(2150, 2200, 2250, 4, 2, 919), (2500, 5350, 6500, 1, 3, 1664)], [], []))), ([(10000, 52500), (5750, 214930), (2250, 5288), (-6250, 6208197), (5725, 2639894), (1500, 1015), (2100, 2320), (2150, 145), (2675, 118592), (5350, 948736), (8150, 355776)], [(750, 1613), (1250, 5295)], [143567, 143932, 146427, 134936], [(1500, 2100, 2150, 7, 1, 145, 1), (2675, 5350, 8150, 2, 3, 59296, 1)], [], [], []))), (0, 300, (1, 94, ([(10000, 52500), (2025, 27289), (5550, 1854051), (5575, 1405453), (-6075, 1152191), (-6100, 3831970), (2675, 17067), (5500, 189064), (6500, 119469), (2400, 6566), (6800, 45962), (2500, 78854), (5100, 630832), (8150, 236562)], [], [156192, 156192, 156796, 150324], [(2500, 5100, 8150, 2, 3, 39427, 1)], [(2675, 5500, 6500, 1, 3, 17067), (2400, 5500, 6800, 1, 3, 6566)], [], []), (4, 211, ([(10000, 52500), (5875, 5731798), (2100, 242539), (2125, 30068)], [(1000, 2338), (1125, 37526), (1250, 48459)], [103648, 109295, 99712, 93677], [], [], [], []), ([(10000, 52500), (2125, 1179), (5575, 2931542), (-6075, 4985949), (2150, 7764), (2200, 15528), (2250, 7764), (2500, 3303), (5350, 725096), (6500, 23121), (2800, 87334), (7800, 262002), (2675, 46202), (5100, 184808), (5900, 323414)], [(3000, 16)], [156488, 156490, 157338, 151190], [(2800, 5350, 7800, 2, 3, 43667, 1), (2675, 5100, 5900, 1, 3, 23101, -1)], [(2150, 2200, 2250, 4, 2, 1941), (2500, 5350, 6500, 1, 3, 3303)], [], []))), ([(10000, 52500), (5750, 3158692), (-6250, 5325148), (-6375, 662716), (2100, 4785), (2125, 18168), (2500, 2208), (5700, 17664), (7100, 15456), (2675, 94476), (5350, 755808), (8150, 283428)], [], [139832, 139832, 141158, 131831], [(2675, 5350, 8150, 2, 3, 47238, 1)], [(2500, 5700, 7100, 1, 3, 2208)], [], []))), ([(10000, 52500), (2500, 20955), (2250, 40478), (-6500, 3558023), (1875, 72363), (5650, 4740590)], [], [134084, 128508, 131021, 135623], [], [], [], [])))), ([(10000, 52500), (-6500, 4256706), (-2750, 1328123), (6125, 3413964), (-6625, 2484057), (1950, 11277), (1975, 1233), (2750, 42496), (5900, 339968), (7100, 297472)], [(1375, 9205)], [99610, 100332, 99817, 89801], [], [(2750, 5900, 7100, 1, 3, 42496)], [], [])), (0, 311, (1, 81, (4, 190, (5, 190, ([(10000, 52500), (6250, 5884880), (-2250, 3419918), (1875, 20284), (1900, 273718)], [], [63862, 62919, 62919, 44651], [], [], [], []), ([(10000, 52500), (-6250, 488245), (-6375, 4560821), (1925, 32806), (1950, 632), (5600, 3217481), (2250, 25907), (5350, 207256), (6800, 181349), (2675, 51816), (5500, 414528), (6500, 362712)], [(2000, 3302)], [145360, 143694, 144632, 140827], [], [(2250, 5350, 6800, 1, 3, 25907), (2675, 5500, 6500, 1, 3, 51816)], [], [])), ([(10000, 52500), (-6250, 433270), (-6375, 4632907), (1925, 29008), (1950, 4424), (5600, 3215006), (2250, 25835), (5350, 206680), (6800, 180845), (2675, 51668), (5500, 413344), (6500, 361676)], [], [145766, 144782, 143564, 141002], [], [(2250, 5350, 6800, 1, 3, 25835), (2675, 5500, 6500, 1, 3, 51668)], [], [])), (4, 190, (5, 190, ([(10000, 52500), (6000, 5643813), (6125, 147562), (1925, 187933), (1950, 90636)], [(1750, 35919)], [93123, 94094, 90215, 76077], [], [], [], []), ([(10000, 52500), (-6250, 404737), (-6375, 4282255), (2025, 33852), (2050, 4974), (5575, 3501230), (2500, 46376), (5350, 153397), (6500, 654490), (2750, 47123), (5500, 131944)], [(2250, 15214)], [148422, 148270, 147165, 141638], [], [], [(2500, 5350, 6500, 1, 3, 524401, -1, 24), (2750, 5500, 6500, 1, 3, 508926, -1, 16)], [])), (5, 190, (2, 81, ([(10000, 52500), (-6375, 5293750), (1950, 1653), (1975, 15919), (5550, 2594397), (5575, 733958), (2500, 98327), (5350, 263168), (6500, 688285)], [(3000, 7686)], [150868, 151266, 150292, 144694], [], [], [(2500, 5350, 6500, 1, 3, 1049779, -1, 12)], []), ([(10000, 52500), (-6500, 400957), (5625, 3790506), (-6375, 4390292), (2050, 39322), (2100, 6204), (2500, 66433), (5350, 186011), (6500, 465028)], [], [145694, 143268, 142502, 138411], [], [], [(2500, 5350, 6500, 1, 3, 717471, -1, 16)], [])), ([(10000, 52500), (2250, 225318), (-6500, 1283857), (5625, 5295635)], [], [130928, 123554, 123554, 133454], [], [], [], [])))), ([(10000, 52500), (-6500, 4070846), (6125, 3360797), (-6625, 2901872), (2100, 22558), (2125, 5078), (2900, 52968), (5500, 423744), (8150, 158904)], [], [108689, 107802, 107802, 97090], [(2900, 5500, 8150, 2, 3, 26484, 1)], [], [], []))))), (0, 290, (1, 162, (2, 68, (0, 269, ([(10000, 52500), (5250, 3443040), (5375, 1431020), (-5625, 2292814), (1500, 371), (2025, 28172), (2100, 296), (1600, 630), (1850, 6729), (1550, 1071), (2400, 24517), (5100, 65618), (6200, 171616), (1750, 6579)], [(1375, 12753), (1500, 82842)], [185112, 192715, 182943, 180695], [(1500, 2025, 2100, 7, 1, 53, 1), (1600, 1850, 2100, 7, 1, 90, 1), (1550, 1850, 2100, 7, 1, 153, 1)], [], [(2400, 5100, 6200, 1, 3, 261750, -1, 12)], [(1750, 2025, 1750, 2, 1, 2, 1554), (1650, 1750, 1750, 1, 1, 1, 219), (1750, 1850, 1750, 2, 1, 2, 420), (1850, 2025, 2025, 2, 2, 1, 9108), (1650, 1850, 1850, 1, 1, 1, 902), (1850, 1950, 1850, 2, 1, 2, 45)]), (1, 135, (4, 190, (5, 190, ([(10000, 52500), (5500, 5594422), (-2250, 3555352), (1900, 124893)], [(1250, 5227), (1375, 62143)], [151518, 156788, 151202, 143574], [], [], [], []), ([(10000, 52500), (5550, 1723677), (5575, 3012406), (-6075, 3648594), (1850, 29724), (2025, 20736), (2300, 18666), (1950, 6688), (2400, 7771), (5100, 62168), (6200, 54397), (1750, 1906)], [(1750, 45851)], [152177, 153955, 150559, 149309], [(1750, 1850, 2300, 1, 2, 953, -1)], [(1850, 2025, 2300, 7, 1, 2062), (1850, 1950, 2300, 6, 1, 836), (1850, 2025, 2300, 5, 1, 530), (2400, 5100, 6200, 1, 3, 7771)], [], [])), (2, 34, (0, 279, (1, 121, (4, 211, (5, 155, (2, 17, ([(10000, 52500), (5500, 1788849), (5375, 3760643), (1450, 31262), (2150, 71456), (2200, 4466)], [(750, 19904), (1000, 6036), (1125, 71951), (1250, 130703)], [171717, 183546, 172923, 157781], [(1450, 2150, 2200, 7, 1, 4466, 1)], [], [], []), ([(10000, 52500), (5250, 939562), (5375, 3848363), (2100, 52623), (2125, 60330), (1650, 10423), (2150, 1489), (2400, 60502), (4900, 242008), (5900, 423514)], [(1250, 10567), (1375, 104193)], [175204, 183224, 174081, 167828], [(1650, 2100, 2150, 7, 1, 1489, 1), (2400, 4900, 5900, 1, 3, 30251, -1)], [], [], [])), ([(10000, 52500), (5375, 4131917), (2050, 19300), (2100, 43834), (-5850, 2175433), (1550, 2688), (2150, 807), (1500, 2961), (2600, 81956), (4900, 327824), (5700, 573692)], [(1500, 65820)], [178758, 182778, 178468, 175073], [(1550, 2100, 2150, 7, 1, 384, 1), (1500, 2100, 2150, 7, 1, 423, 1), (2600, 4900, 5700, 1, 3, 40978, -1)], [], [], [])), ([(10000, 52500), (5375, 4407631), (-5850, 2975574), (1650, 5425), (2150, 29648), (2200, 7243), (2400, 48646), (4900, 194584), (5900, 340522), (2025, 2156)], [(1250, 33274), (1375, 43470)], [176574, 181856, 175423, 172335], [(1650, 2150, 2200, 7, 1, 775, 1), (2400, 4900, 5900, 1, 3, 24323, -1), (2025, 2150, 2200, 2, 2, 1078, 1)], [], [], [])), ([(10000, 52500), (5375, 4455214), (2050, 11072), (2100, 11860), (-5850, 3185639), (1600, 756), (2200, 1728), (2250, 108), (1950, 640), (2025, 2560), (2300, 4480), (1750, 3962), (2150, 710), (1550, 1008), (2500, 41998), (5100, 167992), (6200, 293986)], [(1375, 25833), (1500, 58864)], [175717, 182261, 174586, 170197], [(1600, 2200, 2250, 7, 1, 108, 1), (1950, 2025, 2300, 1, 2, 320, -1), (1750, 2100, 2150, 7, 1, 566, 1), (1550, 2100, 2150, 7, 1, 144, 1), (2500, 5100, 6200, 1, 3, 20999, -1)], [], [], [])), (1, 121, (4, 211, (5, 155, ([(10000, 52500), (5500, 5228232), (2125, 131168), (1450, 4480), (2150, 10711), (2200, 640), (1550, 3297), (2100, 7536), (2500, 58792), (4750, 117584), (7100, 176376)], [(1250, 5887), (1375, 117322)], [155582, 164143, 154663, 145554], [(1450, 2150, 2200, 7, 1, 640, 1), (1550, 2100, 2150, 7, 1, 471, 1), (2500, 4750, 7100, 2, 3, 14698, -1)], [], [], []), (2, 17, (0, 284, ([(10000, 52500), (5500, 154996), (5375, 3789894), (-5950, 3238974), (1500, 15491), (2150, 36292), (2200, 2213), (1850, 646), (1950, 8772), (2500, 82424), (2100, 16874), (5100, 322528), (6200, 564424)], [(1500, 1584)], [168069, 163152, 170351, 168240], [(1500, 2150, 2200, 7, 1, 2213, 1), (1850, 1950, 2500, 1, 2, 128, -1), (1850, 1950, 2100, 1, 2, 195, -1), (1950, 2100, 2150, 7, 2, 884, 1), (2500, 5100, 6200, 1, 3, 40316, -1)], [], [], []), ([(10000, 52500), (5500, 1329013), (5375, 2529307), (2050, 14270), (2100, 3697), (-6025, 3414326), (1500, 14294), (2150, 32672), (2200, 2042), (1850, 1304), (1950, 5216), (2400, 9128), (2500, 83934), (5100, 335736), (6200, 587538)], [], [164535, 159857, 166793, 164094], [(1500, 2150, 2200, 7, 1, 2042, 1), (1850, 1950, 2400, 1, 2, 652, -1), (2500, 5100, 6200, 1, 3, 41967, -1)], [], [], [])), ([(10000, 52500), (2025, 55631), (2050, 38998), (5550, 3377951), (5575, 1717987), (-6075, 2502436), (1500, 12124), (2150, 27712), (2200, 1732)], [(1500, 24210)], [145003, 142382, 143343, 145502], [(1500, 2150, 2200, 7, 1, 1732, 1)], [], [], []))), (5, 155, (2, 17, (0, 284, ([(10000, 52500), (5500, 3675154), (5375, 368905), (-5950, 4062547), (1450, 1127), (2200, 2576), (2250, 14881), (1550, 6440), (2300, 920), (2500, 63536), (5100, 254144), (6200, 444752)], [(1125, 3489), (1250, 15117), (1375, 61813)], [165536, 170774, 166493, 157884], [(1450, 2200, 2250, 7, 1, 161, 1), (1550, 2250, 2300, 7, 1, 920, 1), (2500, 5100, 6200, 1, 3, 31768, -1)], [], [], []), (1, 114, ([(10000, 52500), (5500, 1075121), (5375, 1226312), (-5950, 2843061), (-5975, 2453982), (1450, 455), (2150, 3856), (2200, 241), (1600, 1232), (2500, 93322), (5350, 1493152), (6500, 653254)], [(1250, 5754), (1375, 21912)], [169324, 171282, 172438, 162784], [(1450, 2150, 2200, 7, 1, 65, 1), (1600, 2150, 2200, 7, 1, 176, 1), (2500, 5350, 6500, 1, 3, 93322, 1)], [], [], []), ([(10000, 52500), (5525, 2704463), (5550, 1343944), (-6075, 4237432), (1500, 5964), (2250, 13632), (2300, 4884), (2500, 57084), (5100, 228336), (6200, 399588), (1600, 1764), (2400, 252)], [(1125, 1745), (1250, 14033), (1375, 68899)], [161263, 166789, 162150, 152987], [(1500, 2250, 2300, 7, 1, 852, 1), (2500, 5100, 6200, 1, 3, 28542, -1), (1600, 2300, 2400, 7, 1, 252, 1)], [], [], []))), ([(10000, 52500), (5500, 727892), (5525, 2517327), (-6075, 3793965), (2150, 8804), (2200, 25540), (2250, 2579), (2100, 3708), (1850, 8337), (2800, 65249), (5350, 1043984), (6200, 456743)], [(1375, 52873), (1500, 15925)], [161045, 166057, 160205, 155198], [(1850, 2200, 2250, 7, 1, 1191, 1), (2800, 5350, 6200, 1, 3, 65249, 1)], [(2150, 2200, 2250, 4, 2, 347), (2100, 2150, 2200, 4, 2, 927)], [], [])), (2, 17, (0, 284, ([(10000, 52500), (5500, 5072831), (2125, 47398), (-5950, 2720443), (1450, 13254), (2200, 50736), (2250, 1274), (1500, 17344)], [], [148640, 140292, 147909, 153327], [(1450, 2200, 2250, 7, 1, 1274, 1), (1450, 1500, 2200, 1, 1, 2168, -1)], [], [], []), ([(10000, 52500), (5500, 5055630), (-6075, 2593542), (2100, 6764), (2150, 13528), (2200, 83852), (1500, 33726), (2250, 4818)], [(1500, 4)], [148053, 137747, 147580, 153557], [(1500, 2200, 2250, 7, 1, 4818, 1)], [(2100, 2150, 2200, 4, 2, 1691)], [], [])), ([(10000, 52500), (5525, 5082927), (-6075, 2556425), (2150, 31240), (2200, 19460), (2250, 39856), (2100, 14340), (1500, 16317), (2300, 2331)], [(1500, 33623)], [147825, 145418, 144885, 148972], [(1500, 2250, 2300, 7, 1, 2331, 1)], [(2150, 2200, 2250, 4, 2, 640), (2100, 2150, 2200, 4, 2, 3585)], [], [])))), (4, 211, (5, 155, ([(10000, 52500), (2125, 97861), (5525, 5596534), (1500, 10738), (2150, 24544), (2200, 1534)], [(1375, 13794), (1500, 187595)], [157159, 172732, 154255, 141864], [(1500, 2150, 2200, 7, 1, 1534, 1)], [], [], []), (2, 17, ([(10000, 52500), (5500, 3773692), (5375, 762676), (-6050, 2592701), (1600, 973), (2150, 4585), (2200, 239), (1750, 5327), (2100, 26918), (1550, 700), (2500, 42510), (5100, 170040), (6200, 297570), (2400, 44630)], [(1500, 98021)], [162445, 169905, 159758, 155829], [(1600, 2150, 2200, 7, 1, 139, 1), (1750, 2100, 2150, 7, 1, 761, 1), (1550, 2150, 2200, 7, 1, 100, 1), (2500, 5100, 6200, 1, 3, 21255, -1)], [], [], [(2100, 2400, 2400, 2, 2, 0, 22315), (2100, 2675, 2100, 2, 1, 2, 4914)]), ([(10000, 52500), (2125, 68493), (5550, 5169142), (-6075, 2130486), (1500, 560), (2150, 9308), (2200, 580), (1550, 3500), (1750, 196), (2100, 448), (2400, 27426), (1950, 5811)], [(1500, 96094)], [150799, 157914, 146375, 145323], [(1500, 2150, 2200, 7, 1, 80, 1), (1550, 2150, 2200, 7, 1, 500, 1), (1750, 2100, 2150, 7, 1, 28, 1)], [], [], [(1950, 2400, 2400, 2, 2, 0, 13713), (1950, 2500, 1950, 2, 1, 2, 1937)]))), (5, 155, ([(10000, 52500), (5575, 4945601), (-6075, 3337738), (1500, 140), (2250, 16445), (2300, 956), (1550, 6552), (1850, 8043), (2200, 18384)], [(1125, 6911), (1375, 65042), (1500, 65999)], [154464, 164294, 152087, 144577], [(1500, 2250, 2300, 7, 1, 20, 1), (1550, 2250, 2300, 7, 1, 936, 1), (1850, 2200, 2250, 7, 1, 1149, 1)], [], [], []), ([(10000, 52500), (5575, 4284345), (-6075, 3818110), (1500, 1232), (2250, 10019), (2300, 568), (1650, 2744), (1850, 6517), (2200, 14896), (2750, 23213), (5500, 371408), (6500, 162491), (2400, 5390), (2150, 15909)], [(1500, 95912)], [152439, 159003, 150220, 145472], [(1500, 2250, 2300, 7, 1, 176, 1), (1650, 2250, 2300, 7, 1, 392, 1), (1850, 2200, 2250, 7, 1, 931, 1), (2750, 5500, 6500, 1, 3, 23213, 1)], [], [], [(2150, 2400, 2400, 2, 2, 0, 2695), (2150, 2600, 2150, 2, 1, 2, 5303)]))))), ([(10000, 52500), (5500, 721695), (2050, 21706), (2100, 16695), (5525, 3272702), (-6075, 3772616), (1650, 980), (2150, 2240), (2200, 140), (2500, 34307), (5350, 96059), (6500, 240147), (2675, 43261), (5100, 121131), (5900, 302827)], [(750, 7194), (1250, 1001), (1375, 5727), (1500, 51675)], [159292, 164598, 158170, 153256], [(1650, 2150, 2200, 7, 1, 140, 1)], [], [(2500, 5350, 6500, 1, 3, 370512, -1, 16), (2675, 5100, 5900, 1, 3, 467218, -1, 16)], []))), ([(10000, 52500), (5575, 4902670), (-6075, 3519720), (2150, 3752), (2200, 7504), (2250, 9240), (1750, 2212), (2300, 343), (2025, 1004), (2100, 4016), (2400, 7036), (1650, 189), (1950, 19734)], [(1625, 84509), (1750, 34155)], [154001, 164203, 149474, 145829], [(1750, 2250, 2300, 7, 1, 316, 1), (2025, 2100, 2400, 1, 2, 502, -1), (1650, 2250, 2300, 7, 1, 27, 1)], [(2150, 2200, 2250, 4, 2, 938)], [], [(1950, 2400, 2400, 2, 2, 0, 4), (1950, 2600, 1950, 2, 1, 2, 6578)]))), (0, 269, ([(10000, 52500), (5250, 5329500), (-5625, 1007640), (1875, 2741), (1950, 52374), (1850, 15717)], [(1750, 9583), (2000, 60681)], [188692, 192318, 183957, 182966], [], [], [], [(1850, 1950, 1950, 1, 1, 1, 17458), (1750, 1850, 1850, 1, 1, 1, 5239)]), (1, 135, (4, 190, (2, 102, ([(10000, 52500), (5500, 4078259), (1925, 7916), (-6075, 2718461), (1850, 8959), (2025, 33244), (2100, 893), (1950, 10832), (2400, 20897), (5100, 254521), (6200, 146278), (2675, 66214), (5900, 463498)], [(2250, 22710), (2500, 33261)], [163927, 168926, 161642, 155877], [(1850, 2025, 2100, 7, 2, 893, 1), (1850, 1950, 2025, 1, 2, 1354, -1)], [], [(2400, 5100, 6200, 1, 3, 236294, -1, 24), (2675, 5100, 5900, 1, 3, 715111, -1, 16)], []), ([(10000, 52500), (5500, 5145380), (2050, 78164), (2100, 21589), (-6075, 2189353)], [], [163403, 153781, 153451, 151527], [], [], [], [])), (4, 215, ([(10000, 52500), (5500, 4675756), (5375, 669767), (-6050, 39289), (2400, 9233), (5100, 67769), (6200, 64631), (2675, 11256), (5900, 78787), (2150, 172575)], [(2500, 53506)], [154086, 156328, 146094, 147651], [], [], [(2400, 5100, 6200, 1, 3, 104403, -1, 24), (2675, 5100, 5900, 1, 3, 127270, -1, 24)], [(2025, 2150, 2150, 2, 2, 1, 15775), (2100, 2150, 2150, 2, 2, 1, 41750)]), ([(10000, 52500), (5575, 4965896), (-6075, 3247963), (2150, 23116), (2200, 46232), (2250, 23116)], [(2000, 4176), (2250, 30718)], [147529, 148673, 141316, 144051], [], [(2150, 2200, 2250, 4, 2, 5779)], [], []))), ([(10000, 52500), (2250, 78532), (5375, 5461292), (-6075, 423863)], [(2000, 104188), (2250, 81939)], [176186, 195089, 168390, 163877], [], [], [], [])))), ([(10000, 52500), (2500, 7336), (2250, 38494), (5375, 5205557), (-6075, 1613870)], [(2000, 196943)], [180465, 201495, 170764, 168187], [], [], [], [])), (1, 162, (2, 68, (0, 311, (1, 135, (4, 190, (5, 190, ([(10000, 52500), (6000, 1071431), (6125, 4756801), (1925, 271938)], [(1375, 104074), (1500, 9468)], [85432, 94446, 85614, 63669], [], [], [], []), ([(10000, 52500), (-6500, 4366034), (5625, 3644947), (5650, 662314), (1850, 13314), (2400, 3552), (2500, 222), (1950, 6272), (2300, 10976), (2025, 23296), (2100, 1456), (2675, 38484), (4900, 76968), (7100, 115452)], [(2000, 42350)], [144375, 147059, 143377, 138921], [(1850, 2400, 2500, 7, 2, 222, 1), (1850, 1950, 2300, 1, 2, 784, -1), (1850, 2025, 2100, 7, 1, 1456, 1), (2675, 4900, 7100, 2, 3, 9621, -1)], [], [], [])), (2, 34, (0, 300, (1, 121, (4, 211, ([(10000, 52500), (2100, 7207), (2125, 50787), (5550, 2774823), (-6075, 4193901), (2750, 82321), (5500, 1317136), (6500, 576247)], [(1375, 22973), (1500, 29305)], [153624, 157895, 154369, 146027], [(2750, 5500, 6500, 1, 3, 82321, 1)], [], [], []), (5, 155, (2, 17, (0, 295, ([(10000, 52500), (5575, 2851531), (5600, 1093743), (-6150, 4667176), (1500, 4732), (2200, 10816), (2250, 676), (1450, 1344), (2300, 3072), (2400, 192), (2500, 56840), (5100, 227360), (6200, 397880)], [(1250, 14526), (1375, 60421)], [156570, 161525, 157551, 148317], [(1500, 2200, 2250, 7, 1, 676, 1), (1450, 2300, 2400, 7, 1, 192, 1), (2500, 5100, 6200, 1, 3, 28420, -1)], [], [], []), ([(10000, 52500), (5675, 3981378), (-6175, 2013880), (-6200, 3031522), (1500, 7371), (2250, 16848), (2300, 1053), (2750, 48388), (5350, 387104), (8150, 145164)], [(1000, 15442), (1375, 66813)], [146734, 152073, 147745, 137071], [(1500, 2250, 2300, 7, 1, 1053, 1), (2750, 5350, 8150, 2, 3, 24194, 1)], [], [], [])), ([(10000, 52500), (5600, 3040340), (-6175, 297311), (-6200, 3899656), (2150, 3000), (2200, 28128), (2250, 4383), (1950, 9681), (2800, 68913), (5350, 1102608), (6200, 482391)], [(1375, 28319), (1500, 35532)], [155548, 160405, 155009, 148972], [(1950, 2200, 2250, 7, 1, 1383, 1), (2800, 5350, 6200, 1, 3, 68913, 1)], [(2150, 2200, 2250, 4, 2, 750)], [], [])), (2, 17, ([(10000, 52500), (-6250, 3737479), (5650, 1704354), (5675, 3114466), (2150, 7580), (2200, 15160), (2250, 74444), (1500, 29253), (2300, 4179)], [(1500, 2752)], [131888, 122973, 131495, 134570], [(1500, 2250, 2300, 7, 1, 4179, 1)], [(2150, 2200, 2250, 4, 2, 1895)], [], []), ([(10000, 52500), (-6250, 3896810), (5675, 119648), (5700, 4685985), (2150, 15172), (2200, 30344), (2250, 46084), (1500, 13524), (2300, 1932)], [(1500, 19746), (1625, 8213)], [131237, 129323, 128841, 129867], [(1500, 2250, 2300, 7, 1, 1932, 1)], [(2150, 2200, 2250, 4, 2, 3793)], [], [])))), (4, 211, ([(10000, 52500), (2125, 30564), (5600, 4393084), (-6200, 3477155), (-6225, 115050), (1650, 770), (2200, 1848), (2250, 110), (1600, 616), (2150, 1408), (2500, 56698), (5100, 147184), (6200, 257572), (2100, 1434), (2025, 15885)], [(1375, 29738), (1500, 51585)], [150736, 157161, 148678, 143434], [(1650, 2200, 2250, 7, 1, 110, 1), (1600, 2150, 2200, 7, 1, 88, 1), (2500, 5100, 6200, 1, 3, 18398, -1)], [], [], [(2100, 2500, 2500, 2, 2, 0, 9951), (2100, 2500, 2100, 2, 1, 2, 478), (2025, 2200, 2025, 2, 1, 2, 5295)]), ([(10000, 52500), (5575, 3504738), (-6175, 1600203), (-6200, 2717571), (1550, 21), (2250, 12028), (2300, 3987), (1750, 5054), (2100, 466), (2150, 4855), (2200, 7454), (2750, 109452), (5350, 306466), (6200, 766164)], [(1500, 45530), (1625, 22013)], [154367, 159787, 153568, 147176], [(1550, 2250, 2300, 7, 1, 3, 1), (1750, 2250, 2300, 7, 1, 722, 1), (2100, 2150, 2300, 1, 2, 233, -1)], [], [(2150, 2200, 2250, 7, 1, 10871, 1, 1), (2750, 5350, 6200, 1, 3, 1182081, -1, 16)], []))), ([(10000, 52500), (-6250, 3598757), (5875, 3819462), (-6375, 2416176), (2100, 11201), (2600, 45012), (5350, 180048), (6500, 315084), (1750, 441), (2150, 1008), (2200, 10339), (2025, 1468)], [(1500, 33024), (1625, 11135)], [126175, 129906, 126268, 117134], [(2600, 5350, 6500, 1, 3, 22506, -1), (1750, 2150, 2200, 7, 1, 63, 1), (2025, 2100, 2200, 1, 1, 734, -1)], [], [], [])), (0, 300, (1, 121, (4, 211, ([(10000, 52500), (-6125, 906290), (2100, 63851), (5575, 3986211), (-6150, 2037167), (2750, 41943), (5500, 671088), (6500, 293601), (2025, 7181), (2150, 403), (2200, 30520)], [(750, 2228), (1375, 53463), (2500, 9496)], [148101, 153272, 146150, 141797], [(2750, 5500, 6500, 1, 3, 41943, 1), (2025, 2100, 2150, 7, 2, 403, 1), (2025, 2100, 2200, 1, 2, 2180, -1)], [], [], []), ([(10000, 52500), (-6250, 4168507), (5625, 3949958), (5650, 38915), (2750, 30180), (5500, 482880), (6500, 211260), (2300, 68604)], [(1125, 11017), (1250, 18615), (1375, 12358), (1500, 15386)], [143740, 148053, 140289, 139082], [(2750, 5500, 6500, 1, 3, 30180, 1)], [], [], [(2150, 2300, 2300, 2, 2, 1, 22868)])), ([(10000, 52500), (-6250, 4329942), (5700, 4549498), (1850, 3710), (2200, 25909), (2250, 4031), (1950, 6902), (2150, 15776), (2750, 6650), (5500, 106400), (6500, 46550)], [(1250, 1466), (1375, 27440), (1500, 49445), (1625, 6646)], [139135, 145720, 136590, 131201], [(1850, 2200, 2250, 7, 1, 530, 1), (1950, 2150, 2200, 7, 1, 986, 1), (2750, 5500, 6500, 1, 3, 6650, 1)], [], [], [(2025, 2200, 2200, 2, 2, 1, 5481), (2100, 2250, 2250, 2, 2, 1, 1167)])), ([(10000, 52500), (5750, 3578111), (-6250, 2030773), (-6375, 3265169), (2125, 29666), (1750, 826), (2100, 1888), (2150, 118), (2750, 82598), (5500, 231274), (6500, 578184)], [(1375, 6586), (1500, 22790), (1625, 19868)], [134976, 139153, 134371, 126526], [(1750, 2100, 2150, 7, 1, 118, 1)], [], [(2750, 5500, 6500, 1, 3, 892055, -1, 16)], [])))), ([(10000, 52500), (-6500, 4320721), (-6375, 67614), (5650, 4081181), (2150, 5968), (2200, 12960), (2250, 6032), (1750, 1316), (2300, 3008), (2400, 2802), (2025, 34), (2100, 584), (2750, 43376), (5350, 116093), (6200, 303626), (1950, 11511)], [(1625, 43940), (1750, 44324)], [145013, 152894, 142391, 136427], [(1750, 2300, 2400, 7, 1, 188, 1), (2025, 2100, 2400, 1, 2, 17, -1), (2100, 2200, 2250, 7, 2, 64, 1)], [(2150, 2200, 2250, 4, 2, 1492)], [(2750, 5350, 6200, 1, 3, 463093, -1, 12)], [(1950, 2400, 2400, 2, 2, 0, 1188), (1950, 2500, 1950, 2, 1, 2, 3837)])), ([(10000, 52500), (2250, 6881), (-6500, 2760884), (6125, 3541746), (-6625, 4282095), (2125, 9110), (1750, 28), (2025, 1232), (2400, 77), (1850, 511), (2800, 36960), (5700, 147840), (6800, 258720)], [(1625, 6253), (1750, 28229)], [103196, 106500, 103110, 91948], [(1750, 2025, 2400, 7, 1, 4, 1), (1850, 2025, 2400, 7, 1, 73, 1), (2800, 5700, 6800, 1, 3, 18480, -1)], [], [], [])), (0, 311, (1, 135, (4, 190, (2, 102, ([(10000, 52500), (2000, 14178), (-6250, 346973), (-6375, 3207844), (5575, 3506845), (1950, 12642), (2100, 28896), (2150, 1806), (2500, 13594), (5350, 374689), (6500, 95156), (2750, 99685), (6200, 697790)], [(2500, 51121)], [151831, 156930, 150144, 143138], [(1950, 2100, 2150, 7, 2, 1806, 1)], [], [(2500, 5350, 6500, 1, 3, 153713, -1, 24), (2750, 5350, 6200, 1, 3, 1127198, -1, 24)], []), ([(10000, 52500), (-6500, 4137363), (2050, 26572), (2100, 51537), (5700, 1363040), (5725, 3276861)], [], [138437, 131238, 130991, 126496], [], [], [], [])), (4, 215, ([(10000, 52500), (-6500, 679335), (-6375, 1440978), (5675, 4758445), (2800, 34125), (5350, 112875), (6200, 238874), (2150, 69993), (2250, 77622)], [(2500, 38666)], [135664, 137037, 128756, 127630], [], [], [(2800, 5350, 6200, 1, 3, 385872, -1, 24)], [(2025, 2150, 2150, 2, 2, 1, 23331), (2150, 2250, 2250, 2, 2, 1, 25874)]), ([(10000, 52500), (2250, 67927), (-6500, 4345673), (5675, 2969961), (5700, 1323029), (2600, 25423), (5350, 84090), (6500, 177958)], [(2250, 573), (2500, 31094)], [136828, 138234, 131824, 130253], [], [], [(2600, 5350, 6500, 1, 3, 287470, -1, 24)], [(2200, 2250, 2250, 2, 2, 1, 20447)]))), ([(10000, 52500), (5750, 4068209), (2250, 48891), (-6500, 4312792), (5725, 546685)], [(2000, 73690), (2250, 30679)], [134474, 144829, 129944, 122703], [], [], [], [])), ([(10000, 52500), (-6500, 1768741), (6125, 3780833), (-6625, 5056141), (2125, 30394), (2800, 20762), (5700, 83048), (6800, 145334)], [(1750, 489), (2000, 21818)], [102119, 103450, 100605, 90659], [(2800, 5700, 6800, 1, 3, 10381, -1)], [], [], []))), ([(10000, 52500), (5750, 4241780), (2500, 9280), (2250, 23764), (-2500, 600951), (-6875, 4831742), (5725, 12514)], [(1625, 104727)], [130596, 141512, 125752, 119117], [], [], [], [])))))), (0, 166, ([(10000, 52500), (5000, 2872137), (4750, 2473587), (-1775, 6544922)], [(750, 7504)], [226286, 226651, 226792, 226651], [], [], [], []), (0, 249, (1, 108, (0, 220, ([(10000, 52500), (5250, 1360090), (5000, 4082758), (-2000, 8595493)], [], [200829, 200829, 200829, 200047], [], [], [], []), ([(10000, 52500), (5250, 3631379), (5000, 1832341), (-2250, 8218499), (1850, 8451), (1750, 1947)], [(1125, 915)], [189576, 189685, 189681, 188598], [], [], [], [(1750, 1850, 1850, 0, 0, 1, 2569), (1650, 1750, 1750, 0, 0, 1, 649), (1750, 1850, 1850, 2, 2, 1, 248)])), ([(10000, 52500), (5250, 3973085), (5000, 1334052), (-5750, 955867), (-2250, 4740607), (1875, 14781)], [(1500, 36391), (1625, 13281)], [191168, 195513, 190293, 188604], [], [], [], [])), (1, 108, (0, 290, (1, 54, (0, 269, ([(10000, 52500), (-2250, 1063420), (5375, 4490078), (-5625, 3605283), (-2450, 479780), (1200, 1362), (1300, 3632), (1375, 2270), (2025, 59908), (4500, 239632), (8150, 179724)], [], [175892, 175894, 175892, 173746], [], [(1200, 1300, 1375, 3, 2, 227), (1200, 1300, 1375, 3, 0, 227), (2025, 4500, 8150, 2, 3, 29954)], [], []), (1, 27, ([(10000, 52500), (5500, 2251668), (5375, 2872662), (-6050, 1948446), (-2525, 4365402), (-2550, 3934633)], [], [165065, 165065, 165065, 162903], [], [], [], []), (4, 190, (5, 190, ([(10000, 52500), (5750, 5711030), (1875, 147408), (-2200, 7474335)], [], [117404, 117404, 117404, 107509], [], [], [], []), ([(10000, 52500), (5500, 4262667), (2250, 16169), (1900, 27750), (2125, 4772), (-2700, 254718), (-6025, 829384), (-6050, 3180683), (2300, 23476), (4750, 46952), (8150, 160926), (2100, 30166), (4500, 241328)], [], [162939, 161419, 162939, 159837], [(2300, 4750, 8150, 2, 3, 5869, -1), (2100, 4500, 8150, 2, 3, 15083, 1)], [], [], [])), ([(10000, 52500), (5500, 1960404), (5375, 2425402), (1900, 5000), (2125, 4103), (-6075, 3872958), (2300, 100680), (4750, 127344), (8150, 191016), (1950, 16191), (2400, 2313)], [], [163783, 163783, 160507, 162445], [(2300, 4750, 8150, 2, 3, 15918, -1), (1950, 2300, 2400, 7, 2, 2313, 1)], [], [], [])))), (2, 54, (0, 269, (1, 81, ([(10000, 52500), (-2500, 1162561), (5375, 4137003), (-5625, 3598685), (1600, 6406), (1650, 7196), (1750, 2178), (1550, 1388), (2150, 17329), (5100, 138632), (6500, 121303), (2200, 45248), (4750, 361984), (8150, 135744)], [], [176992, 176992, 177580, 173358], [(2200, 4750, 8150, 2, 3, 22624, 1)], [(1600, 1650, 1750, 5, 2, 726), (1550, 1600, 1650, 4, 2, 347), (2150, 5100, 6500, 1, 3, 17329)], [], []), (4, 190, ([(10000, 52500), (5250, 1294459), (5375, 2430980), (-5625, 2640596), (1875, 5776), (1900, 49015), (2400, 57591), (4900, 11056), (5900, 19348), (5100, 877232), (6200, 383789)], [(1375, 47581)], [183254, 187010, 183496, 178467], [(2400, 4900, 5900, 1, 3, 1382, -1), (2400, 5100, 6200, 1, 3, 54827, 1)], [], [], []), ([(10000, 52500), (5250, 805757), (2000, 29228), (5375, 3432196), (-5625, 3209701), (1975, 9558), (2400, 64114), (4900, 256456), (5900, 448798)], [(1250, 3296), (1375, 37386)], [179524, 182615, 178965, 176504], [(2400, 4900, 5900, 1, 3, 32057, -1)], [], [], []))), (1, 81, (4, 190, (5, 190, ([(10000, 52500), (-2250, 6737784), (1875, 12025), (1900, 125107), (5650, 5664221)], [(1000, 4742), (1125, 1333)], [128661, 129008, 128775, 121443], [], [], [], []), ([(10000, 52500), (1875, 41260), (5525, 4253206), (-6075, 4421948), (2300, 54640), (4750, 218560), (8150, 163920)], [(1750, 3515), (2000, 8091)], [158858, 157566, 159036, 157170], [], [(2300, 4750, 8150, 2, 3, 27320)], [], [])), (2, 27, ([(10000, 52500), (5500, 1465025), (5375, 2420446), (1925, 34065), (-6075, 3952582), (-2450, 1051609), (2250, 16358), (4750, 65432), (8150, 330870), (2675, 93932), (5350, 375728)], [(750, 5012)], [162593, 162809, 161701, 161278], [], [(2250, 4750, 8150, 2, 3, 8179), (2675, 5350, 8150, 2, 3, 46966)], [], []), (0, 279, ([(10000, 52500), (5500, 340421), (5375, 4054582), (1900, 33566), (-5850, 3746429), (2200, 60612), (4750, 242448), (8150, 181836)], [(750, 3706), (1000, 6515)], [170366, 171120, 168373, 170644], [], [(2200, 4750, 8150, 2, 3, 30306)], [], []), ([(10000, 52500), (5500, 3965436), (1925, 34759), (1950, 6791), (-6050, 3410393), (-6075, 963946), (2250, 24928), (4750, 99712), (8150, 283086), (2675, 69434), (5350, 277736)], [(1000, 5996)], [156787, 157349, 155268, 155047], [], [(2250, 4750, 8150, 2, 3, 12464), (2675, 5350, 8150, 2, 3, 34717)], [], [])))), (4, 190, (5, 190, ([(10000, 52500), (-2250, 3637142), (1900, 137748), (5550, 5617382)], [(1250, 42207), (1375, 18218)], [144268, 148664, 144117, 136463], [], [], [], []), ([(10000, 52500), (1875, 38271), (5575, 4493540), (-6075, 4304316), (2300, 30630), (4750, 122520), (8150, 92725), (1850, 5845), (2100, 6680)], [(1750, 10596), (2000, 16391)], [152357, 152649, 152114, 149614], [], [(2300, 4750, 8150, 2, 3, 15315), (1850, 2100, 8150, 7, 1, 835)], [], [])), (5, 190, (1, 98, (2, 27, (0, 279, (2, 13, ([(10000, 52500), (5500, 3942452), (-5750, 5071958), (2050, 382), (2400, 17417), (5350, 139336), (6500, 121919), (1500, 1155), (1950, 2640), (2025, 165), (2300, 82276), (4500, 164552), (7100, 246828)], [(1000, 1078), (1125, 8740)], [166572, 167115, 168521, 162301], [(1500, 1950, 2025, 7, 1, 165, 1), (2300, 4500, 7100, 2, 3, 20569, -1)], [(2400, 5350, 6500, 1, 3, 17417)], [], []), (1, 89, ([(10000, 52500), (5375, 3638630), (-5850, 4424652), (-2450, 842108), (2150, 54782), (5100, 438256), (6500, 383474), (2675, 31614), (5350, 126456), (8150, 94842)], [(1000, 5225), (1125, 1633)], [169870, 170322, 169435, 168663], [], [(2150, 5100, 6500, 1, 3, 54782), (2675, 5350, 8150, 2, 3, 15807)], [], []), (4, 211, ([(10000, 52500), (5375, 3986915), (-5625, 1543948), (2100, 71693), (2200, 168220), (4750, 672880), (8150, 504660)], [(1250, 14537)], [167451, 168634, 168446, 163421], [], [(2200, 4750, 8150, 2, 3, 84110)], [], []), ([(10000, 52500), (5375, 3599705), (-5850, 5026870), (2250, 67231), (5350, 537848), (6800, 470617)], [(1125, 16157)], [166816, 167697, 165449, 165875], [], [(2250, 5350, 6800, 1, 3, 67231)], [], [])))), (2, 13, ([(10000, 52500), (-2750, 1750090), (2125, 1937), (5525, 3555086), (-5900, 4572967), (1200, 231), (1950, 784), (2025, 49), (1300, 112), (2500, 97830), (5100, 782640), (8150, 293490)], [(1125, 3037)], [162001, 162137, 164867, 155936], [(1200, 1950, 2025, 7, 1, 33, 1), (1300, 1950, 2025, 7, 1, 16, 1), (2500, 5100, 8150, 2, 3, 48915, 1)], [], [], []), (1, 89, (4, 211, ([(10000, 52500), (5625, 401653), (2125, 125573), (5650, 2757150), (2200, 311446), (4750, 1245784), (8150, 934338)], [], [149760, 149760, 154027, 136300], [], [(2200, 4750, 8150, 2, 3, 155723)], [], []), ([(10000, 52500), (5575, 4007936), (-6075, 5369940), (2250, 68528), (4750, 274112), (8150, 205584)], [(750, 1021), (1000, 3222)], [151487, 151813, 149553, 149969], [], [(2250, 4750, 8150, 2, 3, 34264)], [], [])), (4, 211, ([(10000, 52500), (2125, 120898), (5550, 714138), (5575, 2544004), (2200, 297038), (4750, 1188152), (8150, 891114)], [], [153319, 153319, 158735, 141272], [], [(2200, 4750, 8150, 2, 3, 148519)], [], []), ([(10000, 52500), (5500, 2171720), (5375, 1488321), (-6025, 5122116), (2250, 33607), (5350, 268856), (6800, 258629), (2400, 64324), (4750, 121968), (7400, 182952)], [], [161311, 161311, 161613, 158336], [(2400, 4750, 7400, 2, 3, 15246, -1)], [(2250, 5350, 6800, 1, 3, 33607), (2400, 5500, 6800, 1, 3, 3340)], [], []))))), (2, 41, (0, 279, (1, 89, ([(10000, 52500), (5500, 2862203), (2000, 2591), (-5750, 2877632), (5375, 809765), (-5625, 1667478), (1975, 25595), (2400, 23714), (5350, 189712), (6500, 165998), (2300, 62722), (4900, 501776), (8150, 188166)], [], [168388, 168388, 168867, 164664], [(2300, 4900, 8150, 2, 3, 31361, 1)], [(2400, 5350, 6500, 1, 3, 23714)], [], []), (4, 211, ([(10000, 52500), (5250, 2825976), (-5625, 840135), (2125, 90792), (2150, 163039), (5100, 1304312), (6500, 1141273)], [(1250, 11334)], [168502, 169888, 169008, 163874], [], [(2150, 5100, 6500, 1, 3, 163039)], [], []), ([(10000, 52500), (5500, 915646), (5375, 2673486), (-5850, 4680297), (2150, 40072), (5100, 573136), (6500, 280504), (2400, 31570), (6200, 220990)], [(1000, 1884), (1125, 15006)], [168674, 169582, 166883, 168206], [], [(2150, 5100, 6500, 1, 3, 40072), (2400, 5100, 6200, 1, 3, 31570)], [], []))), (1, 89, (4, 211, ([(10000, 52500), (2125, 136263), (5650, 3245452), (2200, 298304), (4750, 1193216), (8150, 894912)], [], [151520, 151520, 155332, 137813], [], [(2200, 4750, 8150, 2, 3, 149152)], [], []), ([(10000, 52500), (5575, 4017415), (-6075, 5349001), (2250, 67830), (4750, 271320), (8150, 203490)], [(1000, 8911)], [151671, 152113, 149769, 149917], [], [(2250, 4750, 8150, 2, 3, 33915)], [], [])), (4, 211, ([(10000, 52500), (5500, 3861722), (2125, 135597), (2200, 217804), (4750, 871216), (8150, 653412)], [(1375, 16332)], [155997, 157659, 158440, 147129], [], [(2200, 4750, 8150, 2, 3, 108902)], [], []), ([(10000, 52500), (5500, 3635712), (2125, 28245), (-5900, 3897285), (-5925, 905867), (2150, 840), (2200, 1680), (2250, 840), (2400, 9724), (6800, 68068), (2500, 80926), (5100, 647408), (8150, 242778)], [(1125, 2438)], [162657, 162813, 163012, 158580], [(2500, 5100, 8150, 2, 3, 40463, 1)], [(2150, 2200, 2250, 4, 2, 210), (2400, 5500, 6800, 1, 3, 9724)], [], [])))), (0, 279, (1, 89, ([(10000, 52500), (5500, 2584178), (2000, 6152), (-5750, 3583887), (5375, 1116202), (-5625, 891305), (1975, 24351), (2400, 25378), (5350, 203024), (6500, 177646), (2300, 57950), (4900, 463600), (8150, 173850)], [(1125, 313)], [169226, 169245, 169399, 165506], [(2300, 4900, 8150, 2, 3, 28975, 1)], [(2400, 5350, 6500, 1, 3, 25378)], [], []), (4, 211, ([(10000, 52500), (5250, 3206804), (2100, 117056), (2150, 147510), (5100, 1180080), (6500, 1032570)], [(1250, 8102)], [166640, 168547, 166052, 162735], [], [(2150, 5100, 6500, 1, 3, 147510)], [], []), ([(10000, 52500), (5375, 3759433), (-5850, 4572811), (2200, 62281), (5100, 498248), (6500, 435967)], [(1125, 4450)], [168886, 169724, 166697, 168839], [], [(2200, 5100, 6500, 1, 3, 62281)], [], []))), (1, 89, (4, 211, ([(10000, 52500), (2125, 141027), (5575, 3426353), (2200, 271462), (4750, 1085848), (8150, 814386)], [], [157359, 157359, 160003, 144910], [], [(2200, 4750, 8150, 2, 3, 135731)], [], []), ([(10000, 52500), (2125, 22426), (5575, 4114180), (-6075, 4980342), (2300, 63872), (4900, 255488), (8150, 191616)], [(1000, 2203), (1125, 2820)], [150642, 151376, 148408, 149123], [], [(2300, 4900, 8150, 2, 3, 31936)], [], [])), (4, 211, ([(10000, 52500), (2125, 150713), (5525, 4201830), (2200, 177208), (4750, 708832), (8150, 531624)], [(1250, 8457)], [149928, 151665, 150280, 142778], [], [(2200, 4750, 8150, 2, 3, 88604)], [], []), ([(10000, 52500), (5500, 3606218), (2125, 29667), (-5925, 4638050), (-5950, 86775), (2150, 1280), (2200, 2560), (2250, 1280), (2400, 10407), (5350, 83256), (6500, 72849), (2500, 75984), (5100, 607872), (8150, 227952)], [(1125, 2587)], [163272, 163438, 163248, 159286], [(2500, 5100, 8150, 2, 3, 37992, 1)], [(2150, 2200, 2250, 4, 2, 320), (2400, 5350, 6500, 1, 3, 10407)], [], [])))))), (2, 27, (0, 279, (4, 211, ([(10000, 52500), (5250, 1858624), (5375, 2221589), (2125, 120218), (1600, 3584), (2100, 8192), (2150, 512), (2400, 117760), (4900, 471040), (5900, 824320)], [(1125, 1052), (1250, 65699)], [177834, 182282, 178136, 172493], [(1600, 2100, 2150, 7, 1, 512, 1), (2400, 4900, 5900, 1, 3, 58880, -1)], [], [], []), ([(10000, 52500), (5500, 926334), (2250, 4116), (5375, 2972725), (2125, 33951), (-5850, 3814256), (1650, 1372), (2150, 3136), (2200, 196), (2600, 78906), (5100, 631248), (7800, 236718)], [(1125, 7896), (1250, 30463)], [172608, 175180, 172739, 168994], [(1650, 2150, 2200, 7, 1, 196, 1), (2600, 5100, 7800, 2, 3, 39453, 1)], [], [], [])), (4, 211, ([(10000, 52500), (5500, 1567367), (2125, 118687), (2200, 254545), (5100, 2036360), (6500, 1781815)], [(1375, 23579)], [152146, 154056, 158123, 139606], [], [(2200, 5100, 6500, 1, 3, 254545)], [], []), (2, 13, ([(10000, 52500), (5500, 3766370), (2250, 467), (-5950, 297364), (-5975, 4446423), (1500, 4718), (2150, 13712), (2200, 857), (1750, 1281), (2500, 74032), (5100, 592256), (8150, 222096)], [(1125, 12641), (1250, 30041)], [165839, 168239, 167896, 159686], [(1500, 2150, 2200, 7, 1, 674, 1), (1750, 2150, 2200, 7, 1, 183, 1), (2500, 5100, 8150, 2, 3, 37016, 1)], [], [], []), ([(10000, 52500), (5500, 766922), (-6000, 4234637), (5375, 2888686), (2100, 10244), (2150, 20488), (2200, 10244), (2675, 89218), (5350, 713744), (8150, 267654)], [(1125, 4419), (1250, 25933)], [166785, 168918, 167156, 162899], [(2675, 5350, 8150, 2, 3, 44609, 1)], [(2100, 2150, 2200, 4, 2, 2561)], [], [])))), (2, 41, (0, 279, (4, 211, ([(10000, 52500), (5250, 1454956), (5375, 2447759), (2125, 138458), (2400, 132684), (4900, 530736), (5900, 928788)], [(1250, 15454), (1375, 31780)], [176480, 179997, 176816, 171453], [(2400, 4900, 5900, 1, 3, 66342, -1)], [], [], []), ([(10000, 52500), (5250, 1420676), (5375, 1579031), (2125, 37708), (-5850, 4081667), (2500, 74585), (5350, 1193360), (6500, 522095)], [(1250, 21725)], [174303, 175824, 174365, 171229], [(2500, 5350, 6500, 1, 3, 74585, 1)], [], [], [])), (4, 211, ([(10000, 52500), (5500, 1162202), (2125, 102015), (2300, 275979), (5100, 2207832), (6200, 1931853), (1375, 2429), (2150, 5552), (2200, 347)], [(1250, 25843), (1375, 1581)], [165884, 167439, 169780, 157539], [(1375, 2150, 2200, 7, 1, 347, 1)], [(2300, 5100, 6200, 1, 3, 275979)], [], []), ([(10000, 52500), (5375, 2497779), (2125, 22485), (-5925, 4677145), (2150, 1604), (2200, 3208), (2250, 1604), (2500, 90463), (5350, 1447408), (6500, 633241)], [(1250, 6974)], [169372, 169867, 170441, 165108], [(2500, 5350, 6500, 1, 3, 90463, 1)], [(2150, 2200, 2250, 4, 2, 401)], [], []))), (0, 279, (4, 211, ([(10000, 52500), (5250, 1832125), (5375, 2245248), (2100, 48444), (2125, 88028), (2400, 117942), (4900, 471768), (5900, 825594)], [(1250, 6281), (1375, 47168)], [177311, 181339, 177068, 172448], [(2400, 4900, 5900, 1, 3, 58971, -1)], [], [], []), ([(10000, 52500), (5375, 2835260), (2125, 39657), (-5850, 3640675), (2025, 336), (2150, 2688), (2200, 1008), (2750, 61347), (5350, 981552), (6200, 429429), (2600, 46768), (4900, 187072), (5700, 327376)], [(1250, 20902), (1375, 4375)], [174929, 176713, 174249, 172410], [(2025, 2150, 2200, 2, 2, 168, 1), (2750, 5350, 6200, 1, 3, 61347, 1), (2600, 4900, 5700, 1, 3, 23384, -1)], [], [], [])), (4, 211, ([(10000, 52500), (5500, 4643889), (2125, 182062), (2500, 153908), (4750, 307816), (7100, 461724)], [(1250, 33617)], [153921, 156293, 154682, 146565], [(2500, 4750, 7100, 2, 3, 38477, -1)], [], [], []), ([(10000, 52500), (5375, 2744154), (-5975, 4410411), (2100, 8800), (2150, 17600), (2200, 8800), (2600, 4294), (4900, 17176), (5700, 30058), (2500, 79018), (5350, 1264288), (6500, 553126)], [(1250, 12723)], [169900, 170802, 170268, 165834], [(2600, 4900, 5700, 1, 3, 2147, -1), (2500, 5350, 6500, 1, 3, 79018, 1)], [(2100, 2150, 2200, 4, 2, 2200)], [], [])))))), ([(10000, 52500), (5250, 3657041), (2250, 76951), (5375, 1815625), (1875, 110502), (-6050, 55079)], [], [169712, 160347, 164267, 178890], [], [], [], []))))), (0, 269, (1, 81, ([(10000, 52500), (5375, 4093368), (-5625, 3744938), (1875, 9336), (1600, 4900), (1650, 7840), (1750, 2940), (2300, 32716), (5100, 261728), (6200, 229012), (2250, 54192), (4500, 108384), (7100, 162576)], [(1000, 74)], [176956, 177088, 176961, 173619], [(2250, 4500, 7100, 2, 3, 13548, -1)], [(1600, 1650, 1750, 5, 0, 980), (2300, 5100, 6200, 1, 3, 32716)], [], []), (4, 190, (5, 190, ([(10000, 52500), (5250, 4433124), (5375, 354477), (1900, 112013), (2150, 58248), (4750, 232992), (5900, 407736)], [(1250, 22306), (1375, 26401)], [183288, 187369, 183110, 178896], [(2150, 4750, 5900, 1, 3, 29124, -1)], [], [], []), ([(10000, 52500), (5250, 3504489), (2250, 7890), (5375, 1664551), (-5625, 1911841), (1875, 92014)], [(2000, 7126)], [180835, 178846, 180388, 184054], [], [], [], [])), ([(10000, 52500), (5250, 612554), (2000, 27308), (5375, 3638211), (-5625, 2448875), (1975, 25318), (2500, 72124), (4750, 288496), (5500, 504868)], [(1250, 14035), (1375, 26543)], [181828, 185184, 180555, 180210], [(2500, 4750, 5500, 1, 3, 36062, -1)], [], [], []))), (1, 81, (4, 190, (5, 190, ([(10000, 52500), (-2250, 6028252), (1875, 84446), (1900, 60204), (5650, 5664221)], [(750, 6778)], [128710, 129272, 128723, 121634], [], [], [], []), ([(10000, 52500), (2250, 17126), (1875, 73325), (5550, 4835117), (-6075, 3726615)], [], [150948, 148548, 150949, 151618], [], [], [], [])), ([(10000, 52500), (5500, 3783000), (1925, 27954), (1950, 21197), (-6075, 4140940), (2200, 12744), (5100, 101952), (6500, 426909), (2500, 48243), (5350, 385944)], [], [156060, 157200, 154094, 154577], [], [(2200, 5100, 6500, 1, 3, 12744), (2500, 5350, 6500, 1, 3, 48243)], [], [])), (4, 190, (5, 190, ([(10000, 52500), (-2250, 1071770), (1875, 171319), (5600, 5643964)], [(1250, 54792), (1375, 17891)], [137984, 143784, 137354, 129559], [], [], [], []), ([(10000, 52500), (2250, 18784), (1875, 70645), (5525, 4811349), (-6075, 3717675)], [(2000, 1204)], [156294, 154546, 155922, 156779], [], [], [], [])), (5, 190, (2, 81, (0, 279, ([(10000, 52500), (5375, 4309789), (2025, 37661), (-5850, 3680277), (2400, 8641), (4900, 14291), (8150, 323311), (2500, 99130), (5100, 138782)], [(750, 2064), (1375, 22513)], [169608, 171770, 169060, 166162], [], [], [(2400, 4900, 8150, 2, 3, 48852, -1, 24), (2500, 5100, 8150, 2, 3, 535299, -1, 16)], []), ([(10000, 52500), (5500, 1559371), (5375, 2089018), (2025, 30081), (2050, 3342), (-6050, 4266034), (2500, 101274), (5350, 271055), (6500, 708913)], [(1250, 11389), (1375, 10512)], [161936, 163834, 161467, 157669], [], [], [(2500, 5350, 6500, 1, 3, 1081241, -1, 12)], [])), ([(10000, 52500), (5550, 252408), (5575, 3879061), (-6075, 3742966), (2750, 29929), (5350, 478864), (6200, 209503), (2100, 65784), (2150, 10026)], [], [149936, 153377, 147721, 148078], [(2750, 5350, 6200, 1, 3, 29929, 1)], [], [], [(2025, 2100, 2100, 2, 2, 1, 21928), (2025, 2150, 2150, 2, 2, 1, 3342)])), ([(10000, 52500), (5250, 3130148), (2250, 57388), (5375, 2247037), (1875, 94209), (-6050, 565306)], [(1750, 874)], [172106, 169185, 168628, 178095], [], [], [], []))))))), (1, 54, (0, 311, ([(10000, 52500), (-6375, 5170251), (5650, 1525849), (5675, 2419855), (-2450, 1156067), (1300, 1688), (1375, 3376), (1450, 1688), (2200, 61704), (4750, 246816), (8150, 185112)], [], [143406, 143406, 143409, 138454], [], [(1300, 1375, 1450, 4, 0, 211), (1300, 1375, 1450, 4, 1, 211), (2200, 4750, 8150, 2, 3, 30852)], [], []), ([(10000, 52500), (-6500, 3459568), (6125, 4268171), (-2875, 3005961), (-6625, 2539125), (1875, 15725)], [], [96029, 96029, 96029, 86705], [], [], [], [])), (2, 54, (0, 311, (1, 81, (4, 190, ([(10000, 52500), (-6250, 3804638), (-2500, 1197085), (-6375, 843897), (1875, 10916), (5600, 3707689), (-2525, 113976), (1600, 4805), (1650, 7688), (1750, 2883), (2300, 11326), (4900, 45304), (8150, 330186), (2675, 98736), (5350, 394944)], [], [147382, 147382, 147782, 142254], [], [(1600, 1650, 1750, 5, 2, 961), (2300, 4900, 8150, 2, 3, 5663), (2675, 5350, 8150, 2, 3, 49368)], [], []), ([(10000, 52500), (-6250, 205994), (-6375, 4776568), (1925, 13970), (1950, 23853), (5600, 3714257), (2300, 18176), (4900, 72704), (8150, 281070), (2675, 75514), (5350, 302056)], [(750, 5351), (1000, 68), (1125, 4149)], [145760, 146323, 144529, 142643], [], [(2300, 4900, 8150, 2, 3, 9088), (2675, 5350, 8150, 2, 3, 37757)], [], [])), (4, 190, (5, 190, ([(10000, 52500), (6125, 5836636), (1900, 266736), (1925, 8907)], [(1250, 33432), (1375, 75899)], [83075, 91413, 84129, 60799], [], [], [], []), ([(10000, 52500), (-6500, 3070456), (-6375, 1738413), (1875, 22571), (5650, 4130239), (2400, 41674), (4900, 166696), (8150, 125022), (1850, 10836), (2025, 12384), (4750, 1548)], [(1750, 13937), (2000, 10507)], [142688, 143017, 142686, 138667], [], [(2400, 4900, 8150, 2, 3, 20837), (1850, 2025, 4750, 7, 1, 1548)], [], [])), (5, 190, (1, 98, (2, 27, (0, 300, (2, 13, ([(10000, 52500), (-2875, 1482659), (5650, 3414329), (-6100, 5061349), (1200, 112), (1950, 592), (2025, 37), (1300, 147), (2500, 97192), (5100, 777536), (8150, 291576)], [(750, 902)], [150728, 150739, 153456, 143489], [(1200, 1950, 2025, 7, 1, 16, 1), (1300, 1950, 2025, 7, 1, 21, 1), (2500, 5100, 8150, 2, 3, 48596, 1)], [], [], []), (1, 89, ([(10000, 52500), (1950, 2503), (5525, 918474), (5550, 2573315), (-6150, 5693455), (2675, 18326), (5350, 73304), (8150, 235350), (2400, 26387), (5500, 211096), (6800, 184709), (2250, 60124), (4750, 120248), (1200, 84), (2025, 12)], [(750, 404)], [154063, 154072, 155583, 148563], [(2250, 4750, 8150, 2, 3, 15031, -1), (1200, 1950, 2025, 7, 1, 12, 1)], [(2675, 5350, 8150, 2, 3, 9163), (2400, 5500, 6800, 1, 3, 26387)], [], []), (4, 211, ([(10000, 52500), (5875, 5725397), (2125, 206282), (-2525, 5025545)], [(1000, 19387), (1125, 20137)], [101973, 104309, 100886, 92595], [], [], [], []), ([(10000, 52500), (-6125, 5344868), (2125, 6130), (5550, 469263), (5575, 2937860), (-6150, 181071), (2675, 22614), (5500, 294416), (6500, 158298), (2400, 94212), (6800, 99316), (4750, 160048), (7400, 240072)], [], [153167, 153167, 154516, 148046], [(2400, 4750, 7400, 2, 3, 20006, -1)], [(2675, 5500, 6500, 1, 3, 22614), (2400, 5500, 6800, 1, 3, 14188)], [], [])))), ([(10000, 52500), (-6250, 2805298), (-6375, 3584311), (5700, 3575956), (2675, 10902), (5350, 43608), (8150, 250554), (2500, 13742), (7100, 96194), (2400, 72616), (4900, 145232)], [], [139554, 139554, 141317, 132312], [(2400, 4900, 8150, 2, 3, 18154, -1)], [(2675, 5350, 8150, 2, 3, 5451), (2500, 5700, 7100, 1, 3, 13742)], [], [])), (2, 41, (0, 300, (1, 89, (4, 211, ([(10000, 52500), (6000, 4515571), (-2500, 4149881), (5875, 1254322), (2100, 243996)], [(1000, 33191)], [89115, 90916, 87151, 79454], [], [], [], []), ([(10000, 52500), (-6250, 5869210), (5650, 1128640), (5675, 2673121), (2300, 70732), (4900, 282928), (8150, 212196)], [(1000, 1402), (1125, 2230)], [143577, 143974, 142225, 140546], [], [(2300, 4900, 8150, 2, 3, 35366)], [], [])), (4, 211, ([(10000, 52500), (5875, 5725397), (2100, 93699), (2125, 133084), (-2525, 3671421)], [(1125, 39461), (1250, 10917)], [102148, 105269, 100287, 93101], [], [], [], []), ([(10000, 52500), (5625, 13704), (2125, 5920), (5650, 3521997), (-6075, 3956157), (-6100, 1328246), (2150, 6496), (2200, 12992), (2250, 6496), (2500, 84262), (5100, 674096), (8150, 252786)], [(1125, 1737)], [150534, 150646, 151023, 144944], [(2500, 5100, 8150, 2, 3, 42131, 1)], [(2150, 2200, 2250, 4, 2, 1624)], [], []))), ([(10000, 52500), (5750, 3258969), (-6375, 5670355), (2050, 10479), (2100, 12438), (2675, 15688), (5350, 62752), (8150, 283482), (2500, 78806), (5100, 630448)], [], [139833, 139833, 140884, 132405], [(2500, 5100, 8150, 2, 3, 39403, 1)], [(2675, 5350, 8150, 2, 3, 7844)], [], [])), (0, 300, (1, 89, ([(10000, 52500), (5625, 3528846), (2050, 13382), (2100, 20063), (-6075, 4671215), (-6100, 399399), (2675, 38), (5350, 152), (8150, 264252), (2500, 88046), (5100, 704368)], [], [152787, 152788, 153115, 146565], [(2500, 5100, 8150, 2, 3, 44023, 1)], [(2675, 5350, 8150, 2, 3, 19)], [], []), (4, 211, ([(10000, 52500), (5875, 5725397), (2100, 262678), (-2525, 1358747)], [(1125, 44785), (1250, 25029)], [102255, 106599, 99051, 93968], [], [], [], []), ([(10000, 52500), (5500, 3230513), (-6075, 2936073), (-6100, 2011846), (2150, 9764), (2200, 19528), (2250, 9764), (2675, 111924), (5350, 895392), (8150, 335772)], [], [158529, 158530, 158880, 153067], [(2675, 5350, 8150, 2, 3, 55962, 1)], [(2150, 2200, 2250, 4, 2, 2441)], [], []))), ([(10000, 52500), (2250, 3450), (-6250, 4262996), (5625, 3097201), (-6375, 1160195), (2125, 28197), (2675, 109204), (5350, 873632), (8150, 327612)], [], [148237, 148237, 149144, 140696], [(2675, 5350, 8150, 2, 3, 54602, 1)], [], [], [])))), (2, 27, (0, 300, (4, 211, ([(10000, 52500), (5875, 5729751), (2125, 181073), (-2575, 5789982)], [(1125, 2861), (1250, 38978)], [102512, 105461, 102619, 91553], [], [], [], []), ([(10000, 52500), (5575, 2968850), (-6075, 5729525), (2150, 3780), (2200, 7560), (2250, 3780), (2675, 122904), (5350, 983232), (8150, 368712)], [(1250, 6166)], [154996, 155441, 157642, 148142], [(2675, 5350, 8150, 2, 3, 61452, 1)], [(2150, 2200, 2250, 4, 2, 945)], [], [])), ([(10000, 52500), (2250, 4452), (-6250, 6210186), (5725, 2851696), (2500, 427), (5700, 3416), (7100, 2989), (1550, 1169), (2100, 2672), (2150, 167), (2675, 118242), (5350, 945936), (8150, 354726)], [(750, 1604), (1250, 5175)], [143632, 143986, 146487, 135014], [(1550, 2100, 2150, 7, 1, 167, 1), (2675, 5350, 8150, 2, 3, 59121, 1)], [(2500, 5700, 7100, 1, 3, 427)], [], [])), (2, 41, (0, 300, (4, 211, ([(10000, 52500), (5875, 5729751), (2125, 232055), (-2550, 2706781)], [(1250, 44312), (1375, 31101)], [102900, 108057, 100775, 92843], [], [], [], []), ([(10000, 52500), (5525, 2893891), (-6075, 5166679), (2150, 7952), (2200, 15904), (2250, 7952), (2800, 137072), (5350, 1096576), (7800, 411216)], [], [158014, 158014, 159449, 152376], [(2800, 5350, 7800, 2, 3, 68536, 1)], [(2150, 2200, 2250, 4, 2, 1988)], [], [])), ([(10000, 52500), (2250, 1780), (-6250, 5828473), (-6375, 236016), (2125, 13284), (5700, 2918437), (2500, 164), (7100, 1148), (2675, 114836), (5350, 918688), (8150, 344508)], [], [144764, 144764, 147017, 136639], [(2675, 5350, 8150, 2, 3, 57418, 1)], [(2500, 5700, 7100, 1, 3, 164)], [], [])), (0, 300, (4, 211, ([(10000, 52500), (5875, 5729751), (2100, 198256), (2125, 72284)], [(1250, 44804), (1375, 61512)], [103909, 111327, 100539, 93887], [], [], [], []), ([(10000, 52500), (5550, 3008335), (-6075, 5188364), (2150, 9792), (2200, 15456), (2250, 7040), (2100, 1376), (2800, 127660), (5350, 1021280), (7800, 382980)], [], [156487, 156487, 157494, 150843], [(2800, 5350, 7800, 2, 3, 63830, 1)], [(2150, 2200, 2250, 4, 2, 1760), (2100, 2150, 2200, 4, 2, 344)], [], [])), ([(10000, 52500), (2250, 3974), (-6250, 5764993), (2125, 22517), (5725, 2909218), (2800, 121476), (5350, 971808), (7800, 364428)], [], [144122, 144122, 145511, 136234], [(2800, 5350, 7800, 2, 3, 60738, 1)], [], [], []))))), ([(10000, 52500), (2500, 20955), (2250, 40478), (-6500, 3558023), (1875, 72363), (5650, 4740590)], [], [134084, 128508, 131021, 135623], [], [], [], [])))), ([(10000, 52500), (-6500, 4256706), (-2750, 1328123), (6125, 3413964), (-6625, 2484057), (1950, 11277), (1975, 1233), (2750, 42496), (5900, 339968), (7100, 297472)], [(1375, 9205)], [99610, 100332, 99817, 89801], [], [(2750, 5900, 7100, 1, 3, 42496)], [], [])), (0, 311, (1, 81, (4, 190, (5, 190, ([(10000, 52500), (6250, 5884880), (-2250, 3484594), (1900, 292632)], [(750, 12225)], [63067, 64073, 63083, 44636], [], [], [], []), ([(10000, 52500), (2250, 17243), (-6500, 4832890), (1875, 59408), (5675, 288963), (5700, 4152372)], [], [134503, 132597, 134503, 132825], [], [], [], [])), ([(10000, 52500), (5625, 1475093), (-6375, 4932601), (1925, 14335), (1950, 28619), (5650, 2077678), (2250, 7268), (5350, 466088), (6800, 50876), (2500, 50993), (6500, 356951)], [(1125, 2403)], [142448, 143456, 140816, 139320], [], [(2250, 5350, 6800, 1, 3, 7268), (2500, 5350, 6500, 1, 3, 50993)], [], [])), (4, 190, (5, 190, ([(10000, 52500), (6000, 3036872), (6125, 2775386), (1925, 276481)], [(1250, 49471), (1375, 33212)], [87553, 94380, 87368, 69049], [], [], [], []), ([(10000, 52500), (2250, 19512), (-6500, 4804042), (1875, 57528), (5675, 3618196), (5700, 812617)], [(2000, 613)], [138116, 136657, 137805, 136304], [], [], [], [])), (5, 190, (2, 81, (0, 300, ([(10000, 52500), (2000, 13110), (1975, 12988), (5550, 3567476), (-6200, 3205841), (-6225, 1769528), (2500, 90068), (5350, 252189), (6500, 630473)], [(1250, 1844), (1375, 17644)], [152219, 153935, 151759, 147227], [], [], [(2500, 5350, 6500, 1, 3, 972729, -1, 16)], []), ([(10000, 52500), (5750, 2179040), (2250, 1426), (-6250, 6232064), (2125, 24201), (2750, 88677), (5700, 1418832), (6800, 620739)], [], [133814, 133814, 134376, 125021], [(2750, 5700, 6800, 1, 3, 88677, 1)], [], [], [])), ([(10000, 52500), (-6500, 400957), (5625, 3790506), (-6375, 4390292), (2050, 39322), (2100, 6204), (2500, 66433), (5350, 186011), (6500, 465028)], [], [143268, 145694, 142502, 138411], [], [], [(2500, 5350, 6500, 1, 3, 717471, -1, 16)], [])), ([(10000, 52500), (2500, 25783), (2250, 36060), (-6500, 3459267), (1875, 65359), (5650, 4369122), (5675, 398428)], [(1750, 650)], [134761, 132618, 132449, 134870], [], [], [], [])))), ([(10000, 52500), (-6500, 3828445), (6125, 3436821), (-6625, 3154501), (2100, 12454), (2125, 11479), (1750, 2870), (2150, 410), (2675, 7664), (5100, 15328), (7800, 22992), (2900, 42620), (5500, 340960), (8150, 127860)], [(750, 11076)], [106772, 107852, 107008, 96295], [(1750, 2100, 2150, 7, 0, 410, 1), (2675, 5100, 7800, 2, 3, 1916, -1), (2900, 5500, 8150, 2, 3, 21310, 1)], [], [], []))))), (0, 290, (1, 162, (2, 68, (0, 269, ([(10000, 52500), (5250, 3443040), (5375, 1431020), (-5625, 2292814), (1500, 371), (2025, 28172), (2100, 296), (1600, 630), (1850, 6729), (1550, 1071), (2400, 24517), (5100, 65618), (6200, 171616), (1750, 6579)], [(1375, 12753), (1500, 82842)], [185112, 192715, 182943, 180695], [(1500, 2025, 2100, 7, 1, 53, 1), (1600, 1850, 2100, 7, 1, 90, 1), (1550, 1850, 2100, 7, 1, 153, 1)], [], [(2400, 5100, 6200, 1, 3, 261750, -1, 12)], [(1750, 2025, 1750, 2, 1, 2, 1554), (1650, 1750, 1750, 1, 1, 1, 219), (1750, 1850, 1750, 2, 1, 2, 420), (1850, 2025, 2025, 2, 2, 1, 9108), (1650, 1850, 1850, 1, 1, 1, 902), (1850, 1950, 1850, 2, 1, 2, 45)]), (1, 135, (4, 190, (5, 190, ([(10000, 52500), (5500, 5594422), (-2250, 3555352), (1900, 124893)], [(1250, 5227), (1375, 62143)], [151518, 156788, 151202, 143574], [], [], [], []), ([(10000, 52500), (5550, 1723677), (5575, 3012406), (-6075, 3648594), (1850, 29724), (2025, 20736), (2300, 18666), (1950, 6688), (2400, 7771), (5100, 62168), (6200, 54397), (1750, 1906)], [(1750, 45851)], [152177, 153955, 150559, 149309], [(1750, 1850, 2300, 1, 2, 953, -1)], [(1850, 2025, 2300, 7, 1, 2062), (1850, 1950, 2300, 6, 1, 836), (1850, 2025, 2300, 5, 1, 530), (2400, 5100, 6200, 1, 3, 7771)], [], [])), (2, 34, (0, 279, (1, 121, (4, 211, (5, 155, (2, 17, ([(10000, 52500), (5500, 1788849), (5375, 3760643), (1450, 31262), (2150, 71456), (2200, 4466)], [(750, 19904), (1000, 6036), (1125, 71951), (1250, 130703)], [171717, 183546, 172923, 157781], [(1450, 2150, 2200, 7, 1, 4466, 1)], [], [], []), ([(10000, 52500), (5250, 1513254), (5375, 3178682), (2100, 28231), (2125, 87095), (1450, 1729), (2150, 813), (1550, 3962), (2400, 67800), (4900, 271200), (5900, 474600)], [(1250, 5978), (1375, 109201)], [177363, 185637, 176500, 170090], [(1450, 2100, 2150, 7, 1, 247, 1), (1550, 2100, 2150, 7, 1, 566, 1), (2400, 4900, 5900, 1, 3, 33900, -1)], [], [], [])), ([(10000, 52500), (5375, 4131917), (2050, 19300), (2100, 43834), (-5850, 2175433), (1550, 2688), (2150, 807), (1500, 2961), (2600, 81956), (4900, 327824), (5700, 573692)], [(1500, 65820)], [178758, 182778, 178468, 175073], [(1550, 2100, 2150, 7, 1, 384, 1), (1500, 2100, 2150, 7, 1, 423, 1), (2600, 4900, 5700, 1, 3, 40978, -1)], [], [], [])), ([(10000, 52500), (5375, 4407631), (-5850, 2975574), (1650, 5425), (2150, 29648), (2200, 7243), (2400, 48646), (4900, 194584), (5900, 340522), (2025, 2156)], [(1250, 33274), (1375, 43470)], [176574, 181856, 175423, 172335], [(1650, 2150, 2200, 7, 1, 775, 1), (2400, 4900, 5900, 1, 3, 24323, -1), (2025, 2150, 2200, 2, 2, 1078, 1)], [], [], [])), ([(10000, 52500), (5375, 4455214), (2050, 11072), (2100, 11860), (-5850, 3185639), (1600, 756), (2200, 1728), (2250, 108), (1950, 640), (2025, 2560), (2300, 4480), (1750, 3962), (2150, 710), (1550, 1008), (2500, 41998), (5100, 167992), (6200, 293986)], [(1375, 25833), (1500, 58864)], [175717, 182261, 174586, 170197], [(1600, 2200, 2250, 7, 1, 108, 1), (1950, 2025, 2300, 1, 2, 320, -1), (1750, 2100, 2150, 7, 1, 566, 1), (1550, 2100, 2150, 7, 1, 144, 1), (2500, 5100, 6200, 1, 3, 20999, -1)], [], [], [])), (1, 121, (4, 211, (5, 155, ([(10000, 52500), (5500, 5228232), (2125, 131168), (1450, 4480), (2150, 10711), (2200, 640), (1550, 3297), (2100, 7536), (2500, 58792), (4750, 117584), (7100, 176376)], [(1250, 5887), (1375, 117322)], [155582, 164143, 154663, 145554], [(1450, 2150, 2200, 7, 1, 640, 1), (1550, 2100, 2150, 7, 1, 471, 1), (2500, 4750, 7100, 2, 3, 14698, -1)], [], [], []), (2, 17, (0, 284, ([(10000, 52500), (5500, 154996), (5375, 3789894), (-5950, 3238974), (1500, 15491), (2150, 36292), (2200, 2213), (1850, 646), (1950, 8772), (2500, 82424), (2100, 16874), (5100, 322528), (6200, 564424)], [(1500, 1584)], [168069, 163152, 170351, 168240], [(1500, 2150, 2200, 7, 1, 2213, 1), (1850, 1950, 2500, 1, 2, 128, -1), (1850, 1950, 2100, 1, 2, 195, -1), (1950, 2100, 2150, 7, 2, 884, 1), (2500, 5100, 6200, 1, 3, 40316, -1)], [], [], []), ([(10000, 52500), (5500, 1329013), (5375, 2529307), (2050, 14270), (2100, 3697), (-6025, 3414326), (1500, 14294), (2150, 32672), (2200, 2042), (1850, 1304), (1950, 5216), (2400, 9128), (2500, 83934), (5100, 335736), (6200, 587538)], [], [164535, 159857, 166793, 164094], [(1500, 2150, 2200, 7, 1, 2042, 1), (1850, 1950, 2400, 1, 2, 652, -1), (2500, 5100, 6200, 1, 3, 41967, -1)], [], [], [])), ([(10000, 52500), (5500, 2087961), (5375, 1614991), (2100, 31264), (2125, 15134), (-6050, 3056348), (1650, 1295), (2150, 2054), (1600, 315), (2600, 8326), (4900, 33304), (5700, 58282), (1550, 798), (2200, 114), (2675, 94536), (5100, 378144), (5900, 661752)], [(1500, 63406)], [169964, 174864, 170009, 164401], [(1650, 2100, 2150, 7, 1, 185, 1), (1600, 2100, 2150, 7, 1, 45, 1), (2600, 4900, 5700, 1, 3, 4163, -1), (1550, 2150, 2200, 7, 1, 114, 1), (2675, 5100, 5900, 1, 3, 47268, -1)], [], [], []))), (5, 155, (2, 17, (0, 284, ([(10000, 52500), (5500, 3675154), (5375, 368905), (-5950, 4062547), (1450, 1127), (2200, 2576), (2250, 14881), (1550, 6440), (2300, 920), (2500, 63536), (5100, 254144), (6200, 444752)], [(1125, 3489), (1250, 15117), (1375, 61813)], [165536, 170774, 166493, 157884], [(1450, 2200, 2250, 7, 1, 161, 1), (1550, 2250, 2300, 7, 1, 920, 1), (2500, 5100, 6200, 1, 3, 31768, -1)], [], [], []), (1, 114, ([(10000, 52500), (5500, 1075121), (5375, 1226312), (-5950, 2843061), (-5975, 2453982), (1450, 455), (2150, 3856), (2200, 241), (1600, 1232), (2500, 93322), (5350, 1493152), (6500, 653254)], [(1250, 5754), (1375, 21912)], [169324, 171282, 172438, 162784], [(1450, 2150, 2200, 7, 1, 65, 1), (1600, 2150, 2200, 7, 1, 176, 1), (2500, 5350, 6500, 1, 3, 93322, 1)], [], [], []), ([(10000, 52500), (5525, 2704463), (5550, 1343944), (-6075, 4237432), (1500, 5964), (2250, 13632), (2300, 4884), (2500, 57084), (5100, 228336), (6200, 399588), (1600, 1764), (2400, 252)], [(1125, 1745), (1250, 14033), (1375, 68899)], [161263, 166789, 162150, 152987], [(1500, 2250, 2300, 7, 1, 852, 1), (2500, 5100, 6200, 1, 3, 28542, -1), (1600, 2300, 2400, 7, 1, 252, 1)], [], [], []))), ([(10000, 52500), (5500, 1390206), (5525, 1715628), (-6075, 3985892), (2150, 15020), (2200, 12574), (2250, 2247), (1650, 3213), (2100, 4962), (2750, 69292), (5350, 1108672), (6200, 485044)], [(1375, 42372), (1500, 32228)], [162981, 168685, 162662, 156440], [(1650, 2200, 2250, 7, 1, 459, 1), (2100, 2150, 2200, 6, 1, 827, 1), (2750, 5350, 6200, 1, 3, 69292, 1)], [(2150, 2200, 2250, 4, 2, 447)], [], [])), (2, 17, (0, 284, ([(10000, 52500), (5500, 5072831), (2125, 47398), (-5950, 2720443), (1450, 13254), (2200, 50736), (2250, 1274), (1500, 17344)], [], [148640, 140292, 147909, 153327], [(1450, 2200, 2250, 7, 1, 1274, 1), (1450, 1500, 2200, 1, 1, 2168, -1)], [], [], []), ([(10000, 52500), (5500, 5055630), (-6075, 2593542), (2100, 6764), (2150, 13528), (2200, 83852), (1500, 33726), (2250, 4818)], [(1500, 4)], [148053, 137747, 147580, 153557], [(1500, 2200, 2250, 7, 1, 4818, 1)], [(2100, 2150, 2200, 4, 2, 1691)], [], [])), ([(10000, 52500), (2125, 29307), (5575, 5028006), (-6075, 2902184), (1450, 9443), (2200, 21584), (2250, 54117), (1550, 23086), (2300, 3298)], [], [140386, 131386, 139439, 143844], [(1450, 2200, 2250, 7, 1, 1349, 1), (1550, 2250, 2300, 7, 1, 3298, 1)], [], [], [])))), (4, 211, (5, 155, ([(10000, 52500), (2125, 97861), (5525, 5596534), (1500, 10738), (2150, 24544), (2200, 1534)], [(1375, 13794), (1500, 187595)], [157159, 172732, 154255, 141864], [(1500, 2150, 2200, 7, 1, 1534, 1)], [], [], []), (2, 17, ([(10000, 52500), (5500, 3773692), (5375, 762676), (-6050, 2592701), (1600, 973), (2150, 4585), (2200, 239), (1750, 5327), (2100, 26918), (1550, 700), (2500, 42510), (5100, 170040), (6200, 297570), (2400, 44630)], [(1500, 98021)], [162445, 169905, 159758, 155829], [(1600, 2150, 2200, 7, 1, 139, 1), (1750, 2100, 2150, 7, 1, 761, 1), (1550, 2150, 2200, 7, 1, 100, 1), (2500, 5100, 6200, 1, 3, 21255, -1)], [], [], [(2100, 2400, 2400, 2, 2, 0, 22315), (2100, 2675, 2100, 2, 1, 2, 4914)]), ([(10000, 52500), (5500, 3956755), (2125, 21532), (-6075, 3529733), (1650, 749), (2100, 11144), (2150, 471), (1850, 455), (1600, 679), (2025, 902), (2200, 6314), (1750, 1414), (2675, 74722), (5100, 298888), (5900, 523054)], [(1500, 49628), (1625, 26537)], [165301, 171525, 164749, 158880], [(1650, 2100, 2150, 7, 1, 107, 1), (1850, 2100, 2150, 7, 1, 65, 1), (1600, 2100, 2150, 7, 1, 97, 1), (2025, 2100, 2200, 1, 2, 451, -1), (1750, 2100, 2150, 7, 1, 202, 1), (2675, 5100, 5900, 1, 3, 37361, -1)], [], [], []))), (5, 155, ([(10000, 52500), (5575, 4945601), (-6075, 3337738), (1500, 140), (2250, 16445), (2300, 956), (1550, 6552), (1850, 8043), (2200, 18384)], [(1125, 6911), (1375, 65042), (1500, 65999)], [154464, 164294, 152087, 144577], [(1500, 2250, 2300, 7, 1, 20, 1), (1550, 2250, 2300, 7, 1, 936, 1), (1850, 2200, 2250, 7, 1, 1149, 1)], [], [], []), ([(10000, 52500), (5575, 4284345), (-6075, 3818110), (1500, 1232), (2250, 10019), (2300, 568), (1650, 2744), (1850, 6517), (2200, 14896), (2750, 23213), (5500, 371408), (6500, 162491), (2400, 5390), (2150, 15909)], [(1500, 95912)], [152439, 159003, 150220, 145472], [(1500, 2250, 2300, 7, 1, 176, 1), (1650, 2250, 2300, 7, 1, 392, 1), (1850, 2200, 2250, 7, 1, 931, 1), (2750, 5500, 6500, 1, 3, 23213, 1)], [], [], [(2150, 2400, 2400, 2, 2, 0, 2695), (2150, 2600, 2150, 2, 1, 2, 5303)]))))), (0, 279, (1, 121, (4, 211, ([(10000, 52500), (5375, 4255561), (2050, 19165), (2100, 65871), (-5850, 1917358), (2300, 82611), (5100, 273251), (6200, 578276)], [(1375, 13987), (1500, 48519)], [171132, 176434, 169953, 166920], [], [], [(2300, 5100, 6200, 1, 3, 934137, -1, 24)], []), ([(10000, 52500), (5375, 4400321), (-5850, 2240722), (1600, 273), (2150, 1776), (2200, 25572), (1375, 49), (2600, 59572), (4900, 238288), (5700, 417004), (1500, 455), (2250, 44730)], [(1375, 28249), (1500, 43516)], [175483, 181133, 172318, 173194], [(1600, 2150, 2200, 7, 1, 39, 1), (1375, 2150, 2200, 7, 1, 7, 1), (2600, 4900, 5700, 1, 3, 29786, -1), (1500, 2150, 2200, 7, 1, 65, 1)], [], [], [(2150, 2200, 2200, 2, 2, 1, 8487), (2150, 2250, 2250, 2, 2, 1, 14910)])), ([(10000, 52500), (5375, 5009754), (2025, 26994), (2050, 20252), (-5850, 2298499), (1750, 833), (2100, 8816), (2150, 551), (1550, 1309), (2600, 9030), (4900, 36120), (5700, 63210), (1650, 1113), (1600, 602)], [(1375, 10755), (1500, 97809)], [174833, 183392, 171976, 170226], [(1750, 2100, 2150, 7, 1, 119, 1), (1550, 2100, 2150, 7, 1, 187, 1), (2600, 4900, 5700, 1, 3, 4515, -1), (1650, 2100, 2150, 7, 1, 159, 1), (1600, 2100, 2150, 7, 1, 86, 1)], [], [], [])), (1, 121, (4, 211, ([(10000, 52500), (5500, 1117114), (-6000, 2033106), (5375, 2238724), (2050, 44182), (2100, 34848), (2675, 164930), (5100, 461804), (5900, 1154509)], [(1375, 26972), (1500, 28385)], [171956, 176510, 171190, 167458], [], [], [(2675, 5100, 5900, 1, 3, 1781241, -1, 16)], []), ([(10000, 52500), (5550, 3511503), (-6075, 3815510), (2100, 10500), (2150, 21000), (2200, 10852), (1500, 154), (2250, 22), (2675, 120443), (5100, 337240), (5900, 843099)], [(1375, 10009), (1500, 37072), (1625, 1316)], [161143, 165042, 159720, 157042], [(1500, 2200, 2250, 7, 1, 22, 1)], [(2100, 2150, 2200, 4, 2, 2625)], [(2675, 5100, 5900, 1, 3, 1300781, -1, 16)], [])), ([(10000, 52500), (2050, 784), (5550, 3813878), (-6075, 3682171), (1750, 3003), (2150, 34588), (2200, 429), (1650, 301), (2100, 1237), (2675, 75472), (5100, 211320), (5900, 528299), (2750, 20059), (5350, 56164), (6200, 140410)], [(1500, 7268), (1625, 70974)], [160869, 167598, 159561, 153908], [(1750, 2150, 2200, 7, 1, 429, 1), (1650, 2100, 2150, 7, 1, 43, 1)], [], [(2675, 5100, 5900, 1, 3, 815089, -1, 16), (2750, 5350, 6200, 1, 3, 216632, -1, 16)], [(2100, 2150, 2150, 2, 2, 1, 9227), (2025, 2100, 2100, 2, 2, 1, 183)]))))), ([(10000, 52500), (5575, 4902670), (-6075, 3519720), (2150, 3752), (2200, 7504), (2250, 9240), (1750, 2212), (2300, 343), (2025, 1004), (2100, 4016), (2400, 7036), (1650, 189), (1950, 19734)], [(1625, 84509), (1750, 34155)], [154001, 164203, 149474, 145829], [(1750, 2250, 2300, 7, 1, 316, 1), (2025, 2100, 2400, 1, 2, 502, -1), (1650, 2250, 2300, 7, 1, 27, 1)], [(2150, 2200, 2250, 4, 2, 938)], [], [(1950, 2400, 2400, 2, 2, 0, 4), (1950, 2600, 1950, 2, 1, 2, 6578)]))), (0, 269, ([(10000, 52500), (5250, 3819620), (5375, 1149117), (-5625, 2026392), (1900, 12333), (1925, 18952), (1500, 1254), (1850, 6048), (2100, 925), (1600, 1067), (2400, 19071), (5100, 53397), (6200, 133492), (1950, 10749)], [(1375, 23319), (1500, 68508)], [185030, 192706, 183207, 181360], [(1500, 1850, 2100, 6, 1, 209, 1), (1600, 1850, 2100, 5, 1, 169, 1)], [], [(2400, 5100, 6200, 1, 3, 205959, -1, 16)], [(1550, 1600, 1600, 1, 1, 1, 74), (1850, 1950, 1950, 2, 2, 1, 3583)]), (1, 135, (4, 190, ([(10000, 52500), (5500, 2030034), (5375, 1788890), (-6050, 2783173), (2675, 109155), (5100, 292148), (5900, 764080), (2025, 56154), (2100, 2256)], [(1500, 11857), (1625, 49238)], [171199, 177240, 170166, 165511], [], [], [(2675, 5100, 5900, 1, 3, 1165381, -1, 12)], [(1950, 2025, 2025, 2, 2, 1, 18718), (1950, 2100, 2100, 2, 2, 1, 752)]), (2, 101, (0, 279, (1, 114, ([(10000, 52500), (5500, 862992), (2000, 39037), (5375, 2507775), (-5850, 3292505), (2675, 132535), (5100, 409314), (5900, 927742), (2400, 13649), (6200, 95541)], [(1375, 27950), (1500, 3736)], [173529, 176446, 172823, 170386], [], [], [(2675, 5100, 5900, 1, 3, 1431373, -1, 16), (2400, 5100, 6200, 1, 3, 147406, -1, 16)], []), ([(10000, 52500), (5375, 3998854), (2050, 33883), (-5850, 2734825), (2400, 20748), (5100, 277962), (6200, 145230), (2675, 74763), (5900, 523339), (2150, 603), (2100, 6660)], [(1500, 18805), (1625, 63068)], [176880, 184197, 175585, 171155], [], [], [(2400, 5100, 6200, 1, 3, 234602, -1, 24), (2675, 5100, 5900, 1, 3, 807437, -1, 16)], [(1600, 2150, 2150, 1, 1, 1, 201), (1650, 2100, 2100, 1, 1, 1, 978), (1750, 2100, 2100, 1, 1, 1, 1242)])), (1, 121, (1, 114, (4, 216, ([(10000, 52500), (5500, 1457789), (5375, 3176637), (2100, 112586), (2125, 1074), (-6050, 1409264), (2500, 115885), (4750, 162239), (7100, 347654)], [(1250, 8260), (1375, 18599)], [165833, 169653, 164427, 162586], [], [], [(2500, 4750, 7100, 2, 3, 625777, -1, 16)], []), ([(10000, 52500), (5575, 5026750), (-6075, 2935198), (2300, 119793)], [], [141957, 146046, 135703, 143337], [], [], [], [(2200, 2300, 2300, 2, 2, 1, 39931)])), (4, 216, ([(10000, 52500), (5500, 741977), (-6000, 1762600), (5375, 2616932), (2100, 62155), (2125, 23053), (2675, 169191), (5100, 473735), (5900, 1184336)], [(1500, 47674)], [172512, 177581, 171573, 168040], [], [], [(2675, 5100, 5900, 1, 3, 1827260, -1, 16)], []), ([(10000, 52500), (5575, 5009404), (-6075, 3016249), (2300, 107751)], [(1375, 50350), (1500, 8268)], [144248, 149645, 138489, 143685], [], [], [], [(2200, 2300, 2300, 2, 2, 1, 35917)]))), ([(10000, 52500), (2100, 22701), (2125, 14452), (5575, 3827885), (5600, 75252), (-6075, 3714977), (1650, 1085), (2150, 2671), (2200, 155), (1750, 1337), (2675, 87246), (5100, 244289), (5900, 610721)], [(1500, 13050), (1625, 60805)], [158994, 165615, 157725, 152201], [(1650, 2150, 2200, 7, 1, 155, 1), (1750, 2100, 2150, 7, 1, 191, 1)], [], [(2675, 5100, 5900, 1, 3, 942255, -1, 16)], []))), ([(10000, 52500), (5375, 5388296), (2125, 130742), (-6075, 712915)], [], [164481, 174920, 162821, 165944], [], [], [], []))), ([(10000, 52500), (2250, 15475), (1875, 3783), (2125, 41679), (5525, 5002986), (-6075, 2947707)], [(1750, 127309)], [157538, 169713, 153724, 150208], [], [], [], [])))), ([(10000, 52500), (2500, 7336), (2250, 38494), (5375, 5205557), (-6075, 1613870)], [(1500, 224609)], [180465, 201495, 170764, 168187], [], [], [], [])), (1, 162, (2, 68, (0, 311, (1, 135, (4, 190, (5, 190, ([(10000, 52500), (6000, 1071431), (6125, 4756801), (1925, 271938)], [(1375, 104074), (1500, 9468)], [85432, 94446, 85614, 63669], [], [], [], []), ([(10000, 52500), (-6500, 4366034), (5625, 3644947), (5650, 662314), (1850, 13314), (2400, 3552), (2500, 222), (1950, 6272), (2300, 10976), (2025, 23296), (2100, 1456), (2675, 38484), (4900, 76968), (7100, 115452)], [(2000, 42350)], [144375, 147059, 143377, 138921], [(1850, 2400, 2500, 7, 2, 222, 1), (1850, 1950, 2300, 1, 2, 784, -1), (1850, 2025, 2100, 7, 1, 1456, 1), (2675, 4900, 7100, 2, 3, 9621, -1)], [], [], [])), (2, 34, (0, 300, (1, 121, (4, 211, ([(10000, 52500), (2100, 7207), (2125, 50787), (5550, 2774823), (-6075, 4193901), (2750, 82321), (5500, 1317136), (6500, 576247)], [(1375, 22973), (1500, 29305)], [153624, 157895, 154369, 146027], [(2750, 5500, 6500, 1, 3, 82321, 1)], [], [], []), (5, 155, (2, 17, (0, 295, ([(10000, 52500), (5575, 2851531), (5600, 1093743), (-6150, 4667176), (1500, 4732), (2200, 10816), (2250, 676), (1450, 1344), (2300, 3072), (2400, 192), (2500, 56840), (5100, 227360), (6200, 397880)], [(1250, 14526), (1375, 60421)], [156570, 161525, 157551, 148317], [(1500, 2200, 2250, 7, 1, 676, 1), (1450, 2300, 2400, 7, 1, 192, 1), (2500, 5100, 6200, 1, 3, 28420, -1)], [], [], []), ([(10000, 52500), (5675, 3981378), (-6175, 2013880), (-6200, 3031522), (1500, 7371), (2250, 16848), (2300, 1053), (2750, 48388), (5350, 387104), (8150, 145164)], [(1000, 15442), (1375, 66813)], [146734, 152073, 147745, 137071], [(1500, 2250, 2300, 7, 1, 1053, 1), (2750, 5350, 8150, 2, 3, 24194, 1)], [], [], [])), ([(10000, 52500), (-6125, 344291), (5600, 3188178), (-6150, 4382073), (2150, 4676), (2200, 20824), (2250, 5393), (1850, 5019), (2750, 60034), (5500, 960544), (6500, 420238)], [(1375, 29181), (1500, 33875)], [150728, 155611, 150600, 143313], [(1850, 2200, 2250, 7, 1, 717, 1), (2750, 5500, 6500, 1, 3, 60034, 1)], [(2150, 2200, 2250, 4, 2, 1169)], [], [])), (2, 17, ([(10000, 52500), (-6250, 3737479), (5650, 1704354), (5675, 3114466), (2150, 7580), (2200, 15160), (2250, 74444), (1500, 29253), (2300, 4179)], [(1500, 2752)], [131888, 122973, 131495, 134570], [(1500, 2250, 2300, 7, 1, 4179, 1)], [(2150, 2200, 2250, 4, 2, 1895)], [], []), ([(10000, 52500), (-6250, 3874563), (5675, 2030903), (5700, 2772802), (2100, 9560), (2150, 19120), (2200, 9560), (1500, 24339), (2250, 55632), (2300, 3477)], [], [130107, 122956, 129001, 131327], [(1500, 2250, 2300, 7, 1, 3477, 1)], [(2100, 2150, 2200, 4, 2, 2390)], [], [])))), (4, 211, ([(10000, 52500), (2125, 30564), (5600, 4393084), (-6200, 3477155), (-6225, 115050), (1650, 770), (2200, 1848), (2250, 110), (1600, 616), (2150, 1408), (2500, 56698), (5100, 147184), (6200, 257572), (2100, 1434), (2025, 15885)], [(1375, 29738), (1500, 51585)], [150736, 157161, 148678, 143434], [(1650, 2200, 2250, 7, 1, 110, 1), (1600, 2150, 2200, 7, 1, 88, 1), (2500, 5100, 6200, 1, 3, 18398, -1)], [], [], [(2100, 2500, 2500, 2, 2, 0, 9951), (2100, 2500, 2100, 2, 1, 2, 478), (2025, 2200, 2025, 2, 1, 2, 5295)]), ([(10000, 52500), (5575, 3504738), (-6175, 1600203), (-6200, 2717571), (1550, 21), (2250, 12028), (2300, 3987), (1750, 5054), (2100, 466), (2150, 4855), (2200, 7454), (2750, 109452), (5350, 306466), (6200, 766164)], [(1500, 45530), (1625, 22013)], [154367, 159787, 153568, 147176], [(1550, 2250, 2300, 7, 1, 3, 1), (1750, 2250, 2300, 7, 1, 722, 1), (2100, 2150, 2300, 1, 2, 233, -1)], [], [(2150, 2200, 2250, 7, 1, 10871, 1, 1), (2750, 5350, 6200, 1, 3, 1182081, -1, 16)], []))), ([(10000, 52500), (-6250, 3598757), (5875, 3819462), (-6375, 2416176), (2100, 11201), (2600, 45012), (5350, 180048), (6500, 315084), (1750, 441), (2150, 1008), (2200, 10339), (2025, 1468)], [(1500, 33024), (1625, 11135)], [126175, 129906, 126268, 117134], [(2600, 5350, 6500, 1, 3, 22506, -1), (1750, 2150, 2200, 7, 1, 63, 1), (2025, 2100, 2200, 1, 1, 734, -1)], [], [], [])), (0, 300, (1, 121, (4, 211, ([(10000, 52500), (5575, 4642486), (-6075, 160398), (-6100, 1457751), (2675, 51442), (5100, 205768), (5900, 360094), (2150, 31854), (2250, 114165)], [(1375, 27401), (1500, 48164)], [148969, 155046, 144578, 144156], [(2675, 5100, 5900, 1, 3, 25721, -1)], [], [], [(1950, 2150, 2150, 2, 2, 1, 10618), (2100, 2250, 2250, 2, 2, 1, 38055)]), ([(10000, 52500), (-6125, 4301179), (5550, 3289841), (-6150, 539655), (2100, 7604), (2150, 15208), (2200, 8052), (1500, 196), (2250, 28), (2750, 123807), (5500, 346658), (6500, 866644)], [(1375, 2766), (1500, 26321)], [149279, 151966, 148453, 143673], [(1500, 2200, 2250, 7, 1, 28, 1)], [(2100, 2150, 2200, 4, 2, 1901)], [(2750, 5500, 6500, 1, 3, 1337107, -1, 16)], [])), ([(10000, 52500), (2250, 2995), (2125, 10714), (5600, 3580563), (-6175, 3334921), (-6200, 1021982), (1750, 1351), (2150, 3952), (2200, 8890), (1650, 378), (1850, 1407), (2100, 3216), (2300, 201), (2750, 75635), (5350, 288567), (6200, 721416), (2800, 27425)], [(1625, 54619), (1750, 13947)], [152258, 158344, 151331, 144613], [(1750, 2150, 2200, 7, 1, 193, 1), (1650, 2150, 2200, 7, 1, 54, 1), (1850, 2100, 2300, 7, 1, 201, 1)], [], [(2750, 5350, 6200, 1, 3, 816855, -1, 16), (2800, 5350, 6200, 1, 3, 296184, -1, 16)], [(2150, 2200, 2200, 2, 2, 1, 2881)])), ([(10000, 52500), (5750, 3447361), (-6250, 2512723), (-6375, 3013158), (2050, 1096), (2100, 22875), (1650, 475), (2300, 285), (2750, 90432), (5500, 210177), (6500, 538584), (5350, 36106), (6200, 94430)], [(1625, 26415), (1750, 17209)], [136644, 140660, 136574, 127982], [(1650, 2100, 2300, 5, 1, 95, 1)], [], [(2750, 5500, 6500, 1, 3, 168484, -1, 16), (2750, 5500, 6500, 1, 3, 657215, -1, 8), (2750, 5350, 6200, 1, 3, 144025, -1, 12)], [])))), ([(10000, 52500), (-6500, 4320721), (-6375, 67614), (5650, 4081181), (2150, 5968), (2200, 12960), (2250, 6032), (1750, 1316), (2300, 3008), (2400, 2802), (2025, 34), (2100, 584), (2750, 43376), (5350, 116093), (6200, 303626), (1950, 11511)], [(1625, 43940), (1750, 44324)], [145013, 152894, 142391, 136427], [(1750, 2300, 2400, 7, 1, 188, 1), (2025, 2100, 2400, 1, 2, 17, -1), (2100, 2200, 2250, 7, 2, 64, 1)], [(2150, 2200, 2250, 4, 2, 1492)], [(2750, 5350, 6200, 1, 3, 463093, -1, 12)], [(1950, 2400, 2400, 2, 2, 0, 1188), (1950, 2500, 1950, 2, 1, 2, 3837)])), ([(10000, 52500), (2250, 6881), (-6500, 2760884), (6125, 3541746), (-6625, 4282095), (2125, 9110), (1750, 28), (2025, 1232), (2400, 77), (1850, 511), (2800, 36960), (5700, 147840), (6800, 258720)], [(1625, 6253), (1750, 28229)], [103196, 106500, 103110, 91948], [(1750, 2025, 2400, 7, 1, 4, 1), (1850, 2025, 2400, 7, 1, 73, 1), (2800, 5700, 6800, 1, 3, 18480, -1)], [], [], [])), (0, 311, (1, 135, (4, 190, ([(10000, 52500), (-6250, 1218487), (-6375, 2932698), (1950, 20517), (5600, 3520462), (2750, 104981), (5350, 293946), (6200, 734863), (2200, 28410)], [(1625, 40876), (1750, 7608), (2500, 4173)], [151461, 156790, 150388, 143905], [], [], [(2750, 5350, 6200, 1, 3, 1133788, -1, 16)], [(1950, 2200, 2200, 2, 2, 1, 9470)]), (2, 101, (0, 300, (1, 121, (4, 211, ([(10000, 52500), (5625, 5213390), (2125, 107589), (-6225, 1897704), (2150, 48069)], [(1375, 39190)], [137755, 143462, 133725, 134260], [], [], [], [(1950, 2150, 2150, 2, 2, 1, 16023)]), ([(10000, 52500), (-6125, 4295646), (5550, 3291009), (-6150, 542690), (2100, 8108), (2150, 16216), (2200, 8108), (2750, 123744), (5500, 346483), (6500, 866206)], [(1500, 20748)], [149008, 151529, 148143, 143670], [], [(2100, 2150, 2200, 4, 2, 2027)], [(2750, 5500, 6500, 1, 3, 1336432, -1, 16)], [])), ([(10000, 52500), (2100, 9549), (2125, 26745), (5600, 3749130), (-6200, 4179747), (1650, 847), (2200, 1961), (2250, 121), (1750, 1365), (2150, 595), (1600, 175), (2800, 90217), (5350, 252606), (6200, 631515)], [(1500, 14865), (1625, 53481)], [151132, 157229, 149945, 143844], [(1650, 2200, 2250, 7, 1, 121, 1), (1750, 2100, 2150, 7, 1, 195, 1), (1600, 2150, 2200, 7, 1, 25, 1)], [], [(2800, 5350, 6200, 1, 3, 974336, -1, 16)], [])), ([(10000, 52500), (5750, 3575789), (-6250, 2820144), (-6375, 2746185), (2050, 25019), (2100, 6143), (2750, 79335), (5700, 222136), (6800, 555340)], [(1500, 8863), (1625, 28165), (1750, 1452)], [131087, 134709, 130831, 122860], [], [], [(2750, 5700, 6800, 1, 3, 856810, -1, 16)], [])), ([(10000, 52500), (2250, 11653), (-6500, 4074014), (2125, 75446), (5700, 1305445), (5725, 3350807)], [], [129661, 136144, 128635, 126264], [], [], [], []))), ([(10000, 52500), (2250, 28782), (-6500, 4510815), (1875, 4856), (2125, 17767), (5725, 4549253)], [(1750, 99509)], [135251, 144789, 132346, 126687], [], [], [], [])), ([(10000, 52500), (2250, 4529), (-6500, 2553891), (6125, 3588077), (-6625, 4457479), (2125, 15806), (2800, 33494), (5700, 133976), (6800, 234458)], [(1375, 1298), (1625, 7428), (1750, 24635)], [102915, 106181, 102706, 91841], [(2800, 5700, 6800, 1, 3, 16747, -1)], [], [], []))), ([(10000, 52500), (5750, 4241780), (2500, 9280), (2250, 23764), (-2500, 600951), (-6875, 4831742), (5725, 12514)], [(2000, 107389)], [130596, 141512, 125752, 119117], [], [], [], [])))))))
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
    require(t==Q('.87') and ds[3]==Q('.023') and eps==Q('.00182295'))
    require(k-d==Q('.815'))
    # Each late support misses one side of the axial row.
    for j,c in enumerate([90, 137, 217],1):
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
    s4=Q('.333')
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
    tree(LATE,[0, 333, 0, 217, 0, 137],-1)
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
    eps=Q('.00182295')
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
        return value+2*Q('.0018229')*a**3

    v=u[0]*Q('1.007')
    require(plus_sides(ds[0]*v**3,v)>eps)
    H=Q('.55')
    u0=Q('.33765')
    require(A>Q('.1959') and 3*(4*A*Q('.74'))**2>1)
    for i,v,r in [(1,u[1]*Q('1.010'),Q('.175')),(2,u[2]*Q('1.018'),Q('.251'))]:
        require(0<v<r<Q('.35')<H)
        require(u0**2+2*r*Q('.74')*u0+r*r<H*H)
        require(18*A*u0**3>(1-A)*H**3)
        cost=18*(r-v)**2*(2*r+v)/4
        value=plus_sides(ds[i]*r**3-cost,r)
        require(value>eps)
        print('Thin cap rank and lower trillionths',i+1,int(value*10**12))
    v=Q('.426')
    fourth=plus_sides(ds[3]*v**3,v)
    print('Fourth rank, lower trillionths',int(fourth*10**12))
    require(fourth>eps and v<u[3])
    def total(atoms,bounds,vol):
        K=vol-sum(Q(p,W)*(1 if r>0 else Q(-r,10000)**3) for r,p in atoms)
        return (1-(B if K>=0 else A))*K-Q(sum(bounds),W)

    # Subball radius, cap distance interval, ordered final-slot table.
    tests=[
        (3710, 0, 10, [(329, [(10000, 10023114), (12750, 4317438)], [-2164976, -845087, -845087]), (411, [(10000, 8842582), (13125, 2622582), (-3250, 23158862)], [-1129697, -442074, -596062]), (493, [(10000, 8166977), (12250, 1812213), (-4000, 19043224), (-2000, 104054)], [-599393, -230779, -476746]), (661, [(10000, 7233743), (11500, 1152474), (-4750, 15282171), (-2000, 6607204)], [-34647, -10671, -379491])]),
        (3713, 10, 20, [(329, [(10000, 10042174), (12750, 4310800)], [-2172768, -846328, -846328]), (411, [(10000, 8857811), (13125, 2603778), (-3250, 22757635)], [-1121575, -438150, -593822]), (493, [(10000, 8169864), (12250, 1808735), (-4000, 18808267)], [-592003, -226876, -474916]), (660, [(10000, 7233733), (11250, 1139558), (-4750, 15204765), (-2000, 5579430)], [-21199, -3888, -374188])]),
        (3713, 20, 30, [(329, [(10000, 10069179), (12750, 4304092)], [-2181253, -847555, -847555]), (411, [(10000, 8872312), (13125, 2585921)], [-739125, -275474, -508608]), (493, [(10000, 8172022), (12250, 1806464)], [1171, 19843, -344659]), (660, [(10000, 7233830), (11250, 1139499)], [800250, 337478, -193095])]),
        (3720, 30, 40, [(328, [(10000, 10100733), (12750, 4299672)], [-2197057, -850941, -850941]), (410, [(10000, 8902902), (12750, 2509155)], [-722542, -262507, -494249]), (492, [(10000, 8184872), (12250, 1809473)], [-14727, 23496, -345997]), (659, [(10000, 7245549), (11250, 1146874)], [780646, 342256, -194632])]),
        (3720, 40, 50, [(328, [(10000, 10100733), (12750, 4299672)], [-2197057, -850941, -850941]), (410, [(10000, 8902902), (12750, 2509155)], [-726671, -258510, -494249]), (492, [(10000, 8184872), (12250, 1809473)], [-14727, 23496, -345997]), (659, [(10000, 7245549), (11250, 1146874)], [780646, 342256, -194632])]),
        (3730, 50, 60, [(327, [(10000, 10150905), (12750, 4287981)], [-2219874, -855456, -855456]), (409, [(10000, 8943030), (12750, 2478865)], [-737674, -259576, -494654]), (491, [(10000, 8196318), (12250, 1814344)], [-36128, 31509, -347412]), (657, [(10000, 7257243), (11250, 1151842)], [755584, 353808, -195712])]),
        (3730, 60, 70, [(327, [(10000, 10150905), (12750, 4287981)], [-2219874, -855456, -855456]), (409, [(10000, 8943030), (12750, 2478865)], [-743839, -252007, -494654]), (491, [(10000, 8196318), (12250, 1814344)], [-36128, 31509, -347412]), (657, [(10000, 7257243), (11250, 1151842)], [755584, 353808, -195712])]),
        (3730, 70, 80, [(327, [(10000, 10150905), (12750, 4287981)], [-2219874, -855456, -855456]), (409, [(10000, 8943030), (12750, 2478865)], [-747947, -252007, -494654]), (491, [(10000, 8196318), (12250, 1814344)], [-36128, 31509, -347412]), (657, [(10000, 7257243), (11250, 1151842)], [755584, 353808, -195712])]),
        (3742, 80, 85, [(326, [(10000, 10185127), (12750, 4279126)], [-2238246, -858595, -858595]), (489, [(10000, 8969019), (12250, 2174340)], [-616343, -197448, -441969]), (655, [(10000, 7281280), (11250, 1160215)], [712847, 356994, -197822])]),
        (3742, 85, 90, [(326, [(10000, 10185127), (12750, 4279126)], [-2238246, -858595, -858595]), (489, [(10000, 8969019), (12250, 2174340)], [-618468, -195154, -441969]), (655, [(10000, 7281280), (11250, 1160215)], [712847, 356994, -197822])]),
        (3740, 90, 100, [(326, [(10000, 10185127), (12750, 4279126)], [-2238246, -858595, -858595]), (489, [(10000, 8969019), (12250, 2174340)], [-622716, -192861, -441969]), (656, [(10000, 7281280), (11250, 1160215)], [712847, 356994, -197822])]),
        (3750, 100, 110, [(325, [(10000, 10270285), (12750, 4248027)], [-2268141, -864523, -864523]), (488, [(10000, 9018185), (12000, 2100167)], [-614142, -184720, -433970]), (654, [(10000, 7293046), (11250, 1167901)], [686663, 377544, -199391])]),
        (3750, 110, 120, [(325, [(10000, 10270285), (12750, 4248027)], [-2268141, -864523, -864523]), (488, [(10000, 9018185), (12000, 2100167)], [-620473, -176924, -433970]), (654, [(10000, 7293046), (11250, 1167901)], [686663, 377544, -199391])]),
        (3750, 120, 130, [(325, [(10000, 10270285), (12750, 4248027)], [-2268141, -864523, -864523]), (488, [(10000, 9018185), (12000, 2100167)], [-626097, -172927, -433970]), (654, [(10000, 7293046), (11250, 1167901)], [686663, 377544, -199391])]),
        (3750, 130, 140, [(325, [(10000, 10270285), (12750, 4248027)], [-2268141, -864523, -864523]), (488, [(10000, 9018185), (12000, 2100167)], [-626097, -172927, -433970]), (654, [(10000, 7293046), (11250, 1167901)], [686663, 377544, -199391])]),
        (3750, 140, 150, [(325, [(10000, 10270285), (12750, 4248027)], [-2268141, -864523, -864523]), (488, [(10000, 9018185), (12000, 2100167)], [-626097, -172927, -433970]), (654, [(10000, 7293046), (11250, 1167901)], [686663, 377544, -199391])]),
        (3770, 150, 160, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-646563, -156054, -434735]), (650, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (3770, 160, 170, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-652845, -148088, -434735]), (650, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (3770, 170, 180, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-658520, -144091, -434735]), (650, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (3770, 180, 190, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-658520, -144091, -434735]), (650, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (3770, 190, 200, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-658520, -144091, -434735]), (650, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (3770, 200, 210, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-658520, -144091, -434735]), (650, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (3770, 210, 220, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-658520, -144091, -434735]), (650, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (3770, 220, 230, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-658520, -144091, -434735]), (650, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (3770, 230, 240, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-658520, -144091, -434735]), (650, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (3770, 240, 250, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-658520, -144091, -434735]), (650, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (3810, 250, 350, [(320, [(10000, 10571091), (12750, 4143049)], [-2389546, -888002, -888002]), (480, [(10000, 9136909), (11750, 2024514)], [-710811, -120629, -432432]), (644, [(10000, 7387434), (11250, 1209929)], [493317, 444320, -209038])]),
        (3857, 350, 450, [(318, [(10000, 10721897), (12750, 4085163)], [-2441762, -897634, -897634]), (636, [(10000, 9157044), (10750, 1314291)], [-441761, 57344, -292342])]),
        (3880, 450, 600, [(314, [(10000, 10915795), (12750, 3990989)], [-2499376, -910491, -910491]), (632, [(10000, 9197345), (10750, 1344127)], [-528690, 95794, -296949])]),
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
        (5310, 3650, 4430, [(462, [(10000, 8514329), (7000, 324079), (6750, 156213), (6500, 224363), (6250, 186967), (6000, 188604), (5750, 178106), (5500, 167017), (5250, 154897), (5000, 142408), (4750, 129831), (4500, 117540), (4250, 102327), (4000, 90628), (3750, 82401), (3500, 53396), (3250, 16589), (3000, 19175), (2750, 14592), (2500, 12423), (-6750, 1378490), (-3500, 5204364)], [-509473, -283552, -267230, -279555])]),
    ]
    end=leaves=checks=0
    for radius10,i10,j10,rows in tests:
        radius,i,j=Q(radius10,10),Q(i10,10),Q(j10,10)
        require(end==i<j<radius<=540 and radius>245)
        unit=Q(101606,10**8) if j<=10 else Q(1016,10**6)
        require(j<=10 or i>=10)
        require(unit>=Q(1016,10**6))
        require(Q('.125')*Q('1.007')<=125*unit)
        require(Q('.173')*Q('1.010')<=172*unit)
        require(Q('.244')*Q('1.018')<=245*unit)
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
            steps=[172,245]
        else:
            require(i>=245)
            steps=[125,172,245]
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
    require(Q('.249')>=Q('1.018')*u[2])
    for s,bnd in zip([126, 175, 249, 333],bounds[:4]):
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
    lift=Q('1.168879')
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
    ceiling=Q(14212,14213)
    require(1/(1+beta)<=ceiling)
    print(json.dumps({"interval":["4000/4671",str(ceiling)]}))


if __name__ == "__main__":
    packing()
