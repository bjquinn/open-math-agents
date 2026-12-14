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


def momentcorners(x0,x1,y0,y1,x,y,ds,slot):
    out=[0,0,0,0]
    for a,b,c,m,who,weight in ds:
        l=h=0
        g=[0]*8
        for rr,t in ((a,m),(b,-8),(c,8-m)):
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
        for rr,j in ((a,m),(b,-8),(c,8-m)):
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
        b'LRx4!F+o`-Q(5UFnlT2Ci{Jo%|Ns5s7iUZFzBqI>rK<ooyc&)>U3<OM+Zz^IeLh`hx)*WJrQ^LXE>e{1op%-2Qe#-v03<X4-8kbSty^}gJDJ<rdwQteGg;9_mGlIKJqLT3<=ywa_V?Gb?047Q_h#Mqb+1qz*5iHMS0H-tzWd56&5h=eZqV1$fS~Q#k=Jjd-M72B_i<f8c4tO<=MAeVsD%pAtp;_wYP-9=r*|thZtISiVyjNZl+YRg6b_DnC}=VYIsgDDQrh*ZRZ2*?gFz)7Whn&!ZMN<VfEssaZOzv$;6As9paDPt`UZiwmpuB^m%Yqz0CiVj00EDyP*&`9(oVf{2eWsZskW`8Xj4N#dNozMy_?Hsg_yOR>;R%dxf%mOpa4h!097ae000KA%$;t>b^rjS0<x+VKmw>WT{;0y%m4vY0)PX#$Gv6V_o?loKo3o5HQ9kKgAg5HfB;Yc005u>00*;B1pom`GupZZeYemJ>;cz60)S8e0000K000yK3IGQ{zTa-(dH^}L+s<c0Q`mJ>peUfA3L0ntDa^_Z>^cP~0)PMj09T+I000yePyh|L*G}b^Z@Z^WRbU-;M{VC%cYA2;i~&i`JKpWE32NPQyK3g__S{9ZpyUH)Wox$pr_A!s!cD7fsZcgxZrtqA)fbjEq1Tfnk3E6cPOp|76cjXN>yg_PLv76W9rZPPo0~^x(>}+mta$(qtD)A1LYr%6+bvB&qo=QVuVVHCB|SlU_A>TOlAs%E4Gx2@l}!N9006y*L9+>%HB_3y*wIBA8UO$!t5_&1ve>n)ZJ+^EDpUbLPy->L6b-cjYzC{K1}X@Hp|)9o7QhCAsz9Is04;+db$}?K005$>2}lT(DM0INVo;%>plARM0+a;+00&J_0PTPPpa1|STSGvgD4+lVAOHbLwp&4CBTA4cB`~u}07z&%yMR$tC>sV1jY^;lu~4gE#Xt&B00C42x(7kk00000001Ze0YN|%0iXZ?29#~qu3`}imVg0>00jyL+8}6ZqEIE*cA%&bN~i?^y8=#Kt*TK<Bo!-WGO1fsbadeq2^CR8SWSQc0000D6;W-o7HtL+3IG5AC<1^K000yKPyh)lY%66l8p*f0l%gx%=$s{_nqw<$+h{6)6sE~)rpy2U0V{1PfCpMBN>Bn#1-9<G+Zbm|hO`1eHq;4F7q*I{ston%?%P_(qPllYh7xHJ5+OAhf{cMF'
        b'=#ff2H6tT6Jw`x6N<<|*CW4-n5rm$pM2MOx>5xg3XcJONQApYdzyJ!GltfVk$*43m#32K-oadaLWs;)G8^;Vyx!YYNZGq#?-P;%pILVg7niek*mPh9@ys=5Bn>RJOmS&<RP()a3!JBMmmw%r+$t2j9@R(pQUNka_7{M79Hu%f50+zc9em@+_$+Tw6CMrrXOqpV}eU7S3e^}p%jl3<28xPlt{WM;*wPJqlQm)cp5D)nW`zRl&KN0MO(ud4&$~5$TAy1y$%usZ?6(8<Y(2PP0MI9pPLX;>3|FNX|N_<J=Hs8Rs$%g9X$Qs)wNibQBGFe#2iBcrfO|vMJ449EfS|rVknh2q@Yeu$BD{5O=O{NhfWg4-mwo_uonhHu*No1RC8(7#>YGS35(HNO(G`4G&u7RMA?$#_|jK%zS?6u{lHj@>jMN(fdnoS|496_LB5rUDdwj#xBmSr0eloB?=O3_&-RCH5_>3qwiQY_bT+O<Zuu}IEqlFF#6MS#LqE#}$NR?ZxhKbssZQiW!`$>$ju{o_SKOAR443P?eg(pV{)K#L+$Rpv}E5K{?Aw#$ievk($R7Rj_xs%2{%Q6`%PgfvzpTNb622uh8X#q+xjjUuKQ5Rpb=-gju!(t@fiWZ7n=D5A-%Xt72ynQBv823)SR(FZGtp{XsCY-E<m(`H17$)KdvRTe7$@19$0#BHb$*pk-Cv|5cujj^LeNv%eVYbK1!rioO|Afr<E?>}w+7t|m6`0hgz!7LZJa7)CFVw9kC%BE4)J5K(1>0i^FMjC<YO04Tu(J4ffWvWgFN_qcs7(AgG%N9ho2i6qxY!#kqgx5xjlL{1&tcMxQwKaw-0~yV!d8W>L++Lq7v*_szB1M2F&GtHcS{Anu_o1v21&WD{21#~hL!kq<rxC3>WrBi<CKZBGl?B#FQQQ+#HG=%)=0~2J%y*Gyh)uIfv@8~Z4m*?26Qy;Xg9FYK3t+~}K@te}WDX$G+fhkU#LYxnKm{qWs^M1GEw-qOV$^L&XpEa;Dc!Nn$~hLj7d)4%Yt?LPdbD}Q<rBlWZ?~&F$kkNeG>PY!e!b-iP*dC^S)1NeeQX$3Hulc8#i~7wKJxM6gqT`LULH-r%bYVqoIyq?BnY5L`(tGc3I^J?+fXf{ZED?x)(5@GtdevJ^yv_Hr(!^)Rw`*2ZMBriwwozs5wT-xHI1tQr9jH_-t!{0Em)GNQKnL4l1vIU'
        b'XOJCc&z3sbMKwvYYE#>GlvAuTb+L^m(<in-OiGOipTzlmLLNYjRY=WjRAW)H`|9kkzU-*XiK?=&Z7DX)YT2mSN6E8iK%#|3iZ!8IYEguYQkYd@j3_B$K`2UDl?qZIp_WpOq^R2#`fFWTkz!(*t4XMhizb9EqS`ECEd<mwShkIgvj`xCpkh>*B4QHw$}5>YS+lLNM#k>uBFflFSfgqTP})N+TG^`~vSgYTf{|hb^_9>>lnrexYh=nzlMN+Ty~I%xA^y&X`-gx3zXY8GMJrH8^(p<`Kl%P;d8DX>uj79oec?tdWBBm2`tp?FYe68%g8{tRaHnrh2P2oQUiObW6tbF46vwj}0H8u?N)J{PlgDFcK3XWEs1%Vw5nl6#?NaRwQ8kun4C(F_2U7B5lZi=_GbuzF`*7LL8#@}ek)I0&WtuEwRYshF42c~RC9Z7-qFnXjQ#94nhz~HCm4+`M-BH#PE|o6WVX;`KAdFeym~k|D$@}HnauA|L;|iUCwuf8Bkr_SOiD@h>n>CfE$Y(WTtXeE(CQN0r!_Mtkc{^0BSMl8Uw=7Cy&N@i8vaGZ;io^CgVz$`%4lJq}HL^iyDyEcN=&|w6-ceR71dS-P%|L4!q{S#{^t)M#QVu-H(nopb@q9p-wjC*w%0#>F6Om>*m^h__GMr$hqQfl$uz`!4n{wdVNLE8ZBo;*w5+I<eD9T{Ietu^11|gAt`PrYBzZ@MkWo_bU$ufmoy#6kDdm2)I5ZxL+@$4~eu)W-^s+QC?5!y1bWl=LUwrOUqLQFaivtn7Ws#eNoRvj~%TWnI;g|wZKU8J_FYAv;BENxO$TVmQaC}!45r7cOU%_J5=qN8JHy{;y$6^MJ)RC&1wcXV+=jToRC-*;qvWdr15R;XeHp+4|t8ZX>v`aah$%_U(o52EO3>nwv(kr>7ZvISwN6By++42UqAGdDn45~1ZL2VvHLXbKFS0(S_lt7le>llp14<ZM<FEhEQl;g)i4ZtPN9WeO=MzyxbZX<BlGplDg6P!+XwjZ-UF+O%vEnAtTJzIR$EtHpC&qzp2&pJMu#`~G(IkLO_^zB1bdn*?aNa)~U(_-;m{UU!$8yZY{hNJyLh*9}D!6-g36KnxX6w+0B={eQncd9RZ3ZibXhlv0#QqBi)trA*mmNvKGyNk1{7uz7B#nTgv_ObtI)sK%n1ZBc`2gto68O}0gQ*T{IUj+rXSSl7jl'
        b'36-d%NUv>z36(ZmT1@{5R^B>oMk`-U*&(cLqbG)an{Tn~y}7A17Ciab_RmLtc=12F*macJnwYF2+OIK?a%8G90cf%~bVLqG^2Rz3w#}S|D`O_MBLqY?l~Oxp&1}IfpouD$9VE>dO3iA`&f1X@jYf^V_q^HbU9{%!T$YssMJul87At7c9M?77_VGXVl~`(f`^=ib1O<q|S>{^A9#Uo|X`5FyS)HcQWhRw0(2+#_T4(Fg^n1^v^?gC^_;~Snuc6eP-AYqU3esYV&Hu{}<~)l`k!>G-@#2!CW;~|tpXI~W?PZOAyQxh6k;KJn)FM(Z-<<Pev|sZxqA5`m5^Gf1VpgU`DPfi&Aw-(-x<FQrbgBEUNW`9huQSVi?33gelh#a7!$AoYjZ#t}N(mAw6e?0W49ES!g*=o@gns_n{h$3mJbxb_GJnW?A}tl?bf}>6*^leqb>zz=Pn`Od;#g&>5)Z5tXb&&)=q$9&Xx1&7V$Z(elm;yR9U>3QvhiZBQr3&`+mcEugG?kWV%N#Gx>Cy;u|<Cz-EC?DK`O@ESc!bQbh3pBYX*T5)Y6TXwGF7&wnh;pHkp}WESSZlOK<kqG*oO`CbUIGnHCIF@2dLqttE;AD_`ZeDKuLfSK{uLV-kUETYt~_*OgmfDF{kmZW$uRM3gm)Gf-HRwi&IdnnPtuO{|ns5m~<Lw$AHF(?-M@D<uo^;;a^ui*FYrW>9G{UmIRLSugE>`zywhnl`YL6|pN!kx3<%OC&;>rKz-9S!mQrrJwS46lowx+A$U>5{()%QL7tbvTYj>Y?~Bq5p5QhTScQH5k-npU$<_R8a}ax3M8e8q&pfWMi0)#6@?bbM$nlE*s-9=A+TQe`tz+Q*u-cgj6@_u36!KsGf|U4O(4Y0OE6~5B7_o2BnC*LD+EMRS|X^n#TqR|wHrla8ycwDs@B3~l)<$WP=YdMh&DF)Ezu0d7SXX-tWtlkvqLmtjH(TdL)uke9up}9O=3(aQ&6m{Sn=lh&plZd4B`|?$UAHdxIIUm&cmdL9T0Ow{p364ItPJhErHw$VmzR^_`LK(gT!i08fmI&>BO%aQxa6kh;$7N1EI+&Lp)GTOOJPlj#iR~8&6{<l>{Wp(Vz`7-dA-d${QzjZjy~cQG^tNT#f4UZ5GLFn<R2sTX&qmqc|dR6fHk3b?*)B>U!!4w=YTGT%&=+V0DH#h~SKjl)}s;oats$T2zWr'
        b'mSq?eMo5H8ZKG(?`P@n@)*`V=FmBK>QnbG9%>)vqEhYzi(?ERTMMlF!6{lUbJ@dr@8Lv9`3NQS^c+H*&Q<N-3_~4ir&OHWA+R01m^3+8s1q!UwOGaRYec$H;h9N{20!|2g`tH3LX^1rFUpouZAbJXfCKQ`lOqLYLv1K+<iY!<nE@5PLn$1a@NTG-m+(em?Hfn6F#cQW&WvL=SrLos`+~&n)_1?T$O=(YViozySA7<%Pnuyy*z{rylRBssSS(Mr=D=1|d{9Hk_mP**cV|y;sMP&;X@y!w?L8%ICjfyBXA}tz?RgGHswQy;qX#yINQiTdf;uNJQgo1!Y7r!}z&9)}dlxSZw35avKFrO*M2_->fl;x8$PzYB$w$=AOn{Lt=vW8SDASe<UEVP=j3b3uRSj8yCXtC$6tLJo23I*DCDT^Q`iJYa3nv`U)1iMA{S7UlzRX)mnp;h8wR!B(2w4tpU-OaO_YfYKgd#vSIB1>3|jV!ZRWrkLowX#iJ)q-A=NCgWl5J@u943k?H))pp;R<#!HIc%AWDPXfT5`{8E%o`{uq`7j;rKKoV#APJjemwGpDz;c8P~OefF-)w*q-d5AGXxaO6(kUdHH%&=nJpE*EzD(;4XqZVYiN+x)AQR~a-$N3A*iVDUE6IgiKZxOexnB)5oBPf>qifmQ%yb7*QvM9Gt1;(l(WNw2+PkjZgVWz$g%>!SON<o*w(kq-j}CHbRdB8>SSh_aZARx0b+{YE!8QKn9^lsE6(7Nyj(WLswERcLZu2BJzJz%CWa-ZHX=%oe11H<_pWjySmvnP+FVE}6y)aSQ%8wHj>9K6Lk@5A%?<8zL!c{`e9JuYhnj>ha>qMTNh224p-pa^&w1yG`)@cfVxnhrbga~rh%rGJBE)K9j!S72oVk#>^M{@Ja%0&Hr+I38?F{S>a@bmn3kIRB!bD+ewQ+Y1(WppRZ93ynF(E+=R9F(IixS^!?J^r4=ChrqThpOCwAW{EO_W5^QIZvavZQL&i-ngta(TQm&RALRw>+}$lVXG#bGz~8^A(bXsKrGQ1}s=VZJM5EyW2_3zHe|&hgiW8Qe^;oVP`Jxn#COrN%7s<>S8uRix9nPwQ@*78Z!LmY2eOe4c_x-BqE|L9g)l8Qt943dUrDOr2)40aDmQBLP|I_vO#205K1N)WT%}u&7XU-q~{`2)YO@_<%6o1oWl+J=ci7uNo@(@^D|1z'
        b'MA8VRWdiw-!->eSRK??R1XvkzTg~ITdvxUvyWBeiTyis07`S~s>3wD8w1q>v%{Y4Z3KX3SnI*eIhDuvzl*VN!8342`#*D~38$M=oriUFiSu9;aJj{;`GI+f@yT`l8P^okmFgBYfJ2;1i3CWVZl+w*2Bp~Id9U`ph^}`vZ;%D8i`9iBEGuI5Jp<KOjW0TjuUK8hf;IR5<CQfg;sco5(g8Iv`PnWo8wUDtN3kGo)Qba-(0IUpT)@WK=N;oo{$!bQ9Lb{erE(R%$f^CvOQ8}W*jG1Z6m_tPv0;r)R;Dyr7+X|57qph~c6NnLDMIs`GyBTa|WYW$tZN$n?ab^~lOj*s)4H5>GX6<urb-d)2no^*GsE9CUE@UX0)6$$w5ldweXm<%o1%#YH-E&GgmT84FSr}HR_LN0kENZf`NJL~%MJY&a!gAfRx|bPQNan^ilGv)5l9@Ggwhk@9Sb66&%VlO2nOPE2r4$K5G=Nf8hQYRU$(u=uQ$U3P?TDzQXf}w{ZDJxcT8&k)w3$p>V_KrEjbOB!Y-41$#TyyC3&!orzBKo=#4Dm=IW1_bmVuR&3vFVM3d>Ul+G%Vt6+o;j0oWBQG{CmSShboO$!B))*45K^ULjj@!=}zctbn3w2t3QWbBhraG)&_yQL!r6os}xs3u>?Y<zu_Wb`^0kFoC3kK^7s1mTRd^7p-p<c-v-R(X=!nG>>6zlo6<CW;lsywo(fRWQmd1vC~R`VP`Iwv@M}4TvZrsVzCq&&d805B5Pe$#wfkUb(zw(Hs;W`xH1=z9!F+VAq5gJ&2;r9PcmyJc`e&3H6W>$Ni0Q+DOHxvw(Yx)$8&c0<~K7YOAxiCDpN}K9isacIjQ;F(owgxjjm}Tpc7Jzs*I-1O*E4cQ)bF*Hl}HcWuUdaYqAYdnWkFs=qZ|_3WK`rYdoYtZ1hBc+`?tDP@0lMQj$y&0R)aHrCJh^3Zz%<uqY7%%oGC|CyWCUXKaQiua2bHq!wx|TbA&A^QF$-vS}+87)e_xLCLc7xfJWCElTL%?1CBuDJVorQA&1+F{@%NWZPqFQCk!mDhk-v#<oosv6E(&6bedFX5L$N(5-?{D35D9M(NbeBKQ!FJf*gxYavk?yORb95D?U}+EU4uY_!GfzR<5Kwxw*c2+8HK(#E9K);Ctl8WKWkOKmArD0=YR!?TMjTFVy7Vr?k1r#CIlmGdqPt7@{o%DOGI3bJNu'
        b'#95SVqb!nJ7}*IWN-3n$g-K?u5fLbemTd87OIk5gHiXe@QEg*t){`5?*D}qoRoSCdB8Dc04AO#Vq?=EBYpAC!T`FROEfE<Bn587N$mZ;zDg#NPgKCV`lFLjPiV!hni5nV?tZkxuINKU9pwF)Ek*Fb2plDDkg2lBfX$I7m#9Jthkb(K^q8$o?QmP*t9}pS}ET*Bg8*Ex6jcR41VOdp-qiSul6v0I`WR<mMmI}gyRu!`fGHO|sv69LKVMe7|X%-@2f|%Nz;H;;_T)5=GCmTemMw#Nu5qL`2E*BC>xBOnGn&h_9$+F6rtr1CO-0cdc+eFy4nI<SQl(Px6?(C}*C0ZsWQ8N{Wtl3!<74KcKS2f7Cjfyt5QtYCRWuaLJ27;K9f`LNp=|ExuN~03`>?$c~R$~KJ(O9<LHH}=fmW0w*tC@^us<fCY^RC-TWYS_16hJD)ps<+HuT{EG%1o3PvL-$5imkV*w%pKL7}%o8WUWyetVS?bXo1;Q%9{geHd{8bMl3}d+LKl_s!f#1W>#Q%Y%7whY<0N8EKpeto%1y3Xmx|S=1Rq;TMGvk7-G)SP|+=$DMiB+L`DfxlMoF(>M^!KJQVX-lc{xCI^~n9&UE4>kY#pDN?LK9ZM&emIA#+~MqAazL&)UTpj9@gi!%^OO`4iYnvK<|*ukPOifN!pnv6=608KQ}1VB=pp~qsF;v;DU@a`FkcnzuTh{n}>=aVKGMDuL86tc35w%x5evzTwNV~fjX=wVry)waTsVp_fI%Si-rYf6PXL`h*I5fmmer)?5!X5`&Tt#r2z;vJ~jr_I}{HKHuCQf6yyX)qS1RYt{Ss~<aYwun&mW31g~<R{;B`+oX$5MYs1C&yoxObpDyKv+g8L)$RHtd*n8<<p#nRtsJ(x4qRXGXZF(Nn-Dfh9rW7`56i;AknkmDLU!tdy{u?O<++)-*XWLEMSWWD1nU=3n+~;&65$YJ6A-|*&7v>Y>hC6q^301j8q~KS~VL*V?=GSV%W7BO%}viDM}J-+ZM5Hu~sV0m8jXJ=YIGcnJj8zsR|Y(rBE39ux+e*z+7OHeXg3#7_uoN8)Iz~5#(DnOER>cP9X#44Gh8aE}~X1C3FoX08&JX(1SoYlK}e8ChTI^(xGi;h`<(_OkkepAw1;^MGKBCDU|6huRA$R^Ygs!!0s)z5k*-xEeZuHtttj&t%YnhwUt`MR?T3jA|fnE<#%>1'
        b'CSf~R2$XaKl1|#}G$x5@5`l`>O(4ZB+9N`{#nU;++VPF8ipCP$<s{ZCQMJyqZs8;`1~QWF$#jt$xW!GQ1d$fSC9<%QaLRIxc8QFIB_}X78a9-%1k-9Z#x1Cgs==!kwIpgHn1j2yHX}MvrD~O%U3ZI_kiiK}6q6C4g$agHPUm(-BSk5Bww^pDH%;X;B|J=0C5j_J(wbl+UR}5r3~ZQ+3S@2NS9a*u9o>n_)!A1&6ihsJ1cIqp@-+FDErx3mM2ocB1?=Ub*w&iGHbJ&+lFcHFOJPREZG{b?Y}Sglsx~UEpxSC-O{tiy6|*a21u#|&rWmHuYTGuggu-n}EvkzBSS5XuFIh`z7RYQ;n@KjCLfI{nn>Hxf7S)-um26u^#YMet(8;#j2aARkCe=Z)C~Qfz3u^TG*gt!G$K&mf8pfi5_#r5Xq$?PVTTxiwg>!9MHeT{_A&U^miEN;`Y$_lLid4=KwHBor2+UcOnvy7nNSP?BMH;mlsBA9lwJel0o6P2tC6Z;Lhmq1pPDN^Xl@~~Kx@n@Ggbf0eNdieGNs8smUUZi2n^?q^twtMG+g4>@rW&+cHdMB+S$jva8zF4iGzf+Boix)-Ou~6O5|FW@QMNS|?5oDntuMa&{dP0#ZJF}G+pU`iee=V4IsscT-geF8*rA$LnzDs}+vkOcrc_Dx^^g=4?=4Ay#4upWG^>k1edRsyXU(33`7bqgQ&d>93zu6Y%wrOnCZif;BMQt}q>w9ayGGYElx-2Elp`=BNzu&l2@+BSO(~1q+gH=XSkO^hMz)qMN=;$yu;r$bG~M&e^3=#|uJgPJ4SL~fOByv+8cb7VY*uDg86vhd0G3%5k}`o<%FKMW%<CASRy7%tZG{Zf+cQ%rQbxl!vpU;tTVb^}W0BN_2_i{pHMZMDYQYh$WflcVL=hcmyiD7lIg%Yo0IN0}hg3<cV-;D9%F3baY;Mz8R;DB*3l`E=)~qJh)M|j4yzR!K$%+|GB>mdBSjY39E`kU#V$qxJ4k(I>QY1egj^CeqV74|QLMkI-#j&(n+LkquR8W#Zw3J5Jv{uwo8*36XX<B7VG)pYnn5-1dSjyVA%G+fCND|D2O^|I{0c{%<p_^LUVJWg1BW4srMM?;iyuqTAkFC;dVkD&ofL5kjKuU;Ml=vq?5uMv^rW0Cz-Pt9vSF4n3MHv)EGielMY^ci(O3|&0X+vU&Qn9d<k+q7}O}56h'
        b'ks!)rZIop+nrWJ_36zOK8f8)Pwxp&bwn|GibGRs$(i9}|AL%DY)CQ2HrD+K!go#2Fp)_HnsWMiRTM@P*);6prwP>|s(NUNxq+0S<pgIS>a6fo_sH75&iYhG<lAgA%Zd;U~W@;=(v{7wiTSnQW)GJ-V`EL}ou#rSfRf|cJRBh*VlEgr*T8VYLLV}n?6jG~1+D7{`tdk@yW?EE*DOnLsks7fU(MHU(HZeg@Zmx~5S1+e+5k=&=nJi>hWki~z#k(wq%+!{~ES2L|DA@}Zr6mHQylsxMilmyUu}0n_t(cXwUOQ_@%}I?Ul=HY^O|^L4l^JC)8by#32zPe8T-e&RlA}p!HH~w26q_0|O{mt53S&r-g0h&;CK)YkTWfAqT&|iiMz#!#<)>MQW6Wu9HlU#bk{}I1wXtk%QyEMuB(b(5F)0&Z$*mhE+ZwA9TFJ0ji!}yOiL9iXH4WzOtk~;14!vZnUN)mf%*csGuQ}BYs4A0lfY{XTGKWa%dQG)lYp&)ZFB^7Pn=%wwr7$Fjnrip8bslwlDDlpuSRpkmD`^>MwNzHyQL$FqLKsFfA*RX{5L&3BBAFzlt&JwxO^nLT?Xc@%m9;UNm{l5*s%tY=!Zwm^uv-Fbt+vT48LJGUT1MM6RgJK0Z5Bv17RJd)AxZT(W@J_fiCR1(60MZkB3o+4p^sy43rXP&RyN^s`&G>oAx$cK_vg9q_wFeziqtk%Q(-T+#@C87>s@WDnM@IrYNWPHHl;8q%*qYrny$(=Y%67&YZPl!S{RB3g(#t+A_hBo*+;e-iAkc0HH|RT2HIp>3O=K(QB{;?+uq|=K$4(se9TAQVUa|O6+lo%DmKt-63R!<dh!gv>(4AUhpu++GnTF?31TP<6eNPlH}K?`eDSC2OWQ2eSWy-V3PD;?{K)8vSqT_~CK{5a)muraM#d;eV<kyy(PM33jkJ_miIY-W0ix7xv2C`B(X@=p!bL=u+Z5SM)Foq7rHzW#jaDeyOca#T`(!?7go+?~4Yo~_5{(H=Mv>AK&}n^0nnhKT8_SbPLFaK#%VE|Ve9c`U^6I%$NZ8v(rkINrB5fHjj&B;S7Vw&ll+wWr5KvzsYLm^U+*5~nn<l1qnt8(rvTnpmNQvVDbjJ2MGaWiN+bKNbZnnt)xLmNzs1@_g!T>CgiUN#nQEwY-;@^h7QJIKJHZX~j!$eX>j149+FwCJgqiEWU^R?2jQYCw|'
        b'8WTWLpj84-Wpvn*u@WA4EZ=_iuQrTXNuvoMSk`{J@0j<`6@9Ki)ROj}7))V25ktX{@rQuIP0C}&AC!ks!YoKBCva&_pLk2~q3b7)`e0{)<`6N5)v$ggB4*N`Hcr-`dGB^%_0NVJ&wcYo3Qwj$Q0qU&YDM=ZhL)1|1CLu*<7h*(yvNZ|)|^Be57cuZUq%c}|B;CbrU;_CT+tW4IDc>-a{Zs3>%Ktzrjb<pMVYr_J>9^$bVe#WWdF^kXb-DHB!~AHgukQXjxXya1r}adKh=}YP+p;V+@JXG?#yTQhM$c2#-r7P_rJ+{tK`Ou>d$Q7&&kJ4c-+N*UC>NLpWkwcvqH=fP#5=yLQ-!2yU1vKoJbYrrN29R)ohl|Kf8O__ne-vG(7veHzFmiDLr=UEh@@7bfr1-yw$71V+M(78)(*|*rpi3nl|jkM&%kNSlOXmu27dQ4HPj2I$afi7<GHv+eeweif(sZx=IvDMM;K4kz}+aisv(C)Xb`(CPrW}29YmVS6pG##3kK#`0LL)ky}yAbfy8IlQ3q~Z9%Z5BPvLw)U1*uq8{^hq=iZw4Vy2W)SC+kQMG~$Q3bXr%m|oSFe!;9Oi7evh^!_yqShj#6jn{5gk(goUN0gkv`Ms|Cc0Ypx<M&KMWB1{my~+z-#p$l6B5skViG9HDWr)`+tH0Z2AVx*xWf|$iCCjIe7krsgabrVBQ&xkK$<EdCTv28*vxEY<=14)2~CxlBH5zTFvy77NQ@g28zK@=Ya2wEDGOsH(7?t?i8K^#SVB`te@$?R+Yu8+G_y)dG>cg<)hEX!v_e=irj3y;jcRDAQezs?qdr|-O|)W@6j#o=v`JcuCWc6&(<@j?Vv1iZk<ht>r5ZwlV{Xz~Drpl7E8e)!lnWM{N?Ce}x`O4>WXxv9Le>mXjWop~V+u9~Y{g`-C6LNQOh%C<DWw!FV{BzJGLxJXY7CgX^2x?c27NF*U}8xk&RQs-pvq~M${<QivPx#mWSaYJzi&KVGEp`yw8<jDO$vz7pw&^06LYh5ffTYPQ*NEtXGdE$?%CI2rl6sTG^C<rmZdBSjYS3{O(IPiOqei0lPt{}eig*cWf&#ntsv5aF|ve`qe-!XN)suKiK7z)QbL+bB_^a4Hi(Q2(W6G0Ni#mKx}B@JW+>BC14dBVX`^X}H+OE=-#qeWmi8RBE#sL(ktU{*Sla?ybBxq%n#o3pg4QacH5yA)'
        b'R#K$K6g96J<}_4eX@WvRf+lCZ>%mCZQ*$!hxs<3z3`Q!#Dn%9wJFdt^tHoD5?!y@z>SicP8H}cER5r$<Nn%PN0~#TW(pe-ClA<XVfYO-K6%>KAn@T36jT<V8)KM%t=oD<Vw$HY5tSdBn<Fu&~#TJzYvKPJHBc*AG1SG_>WPwFNBVdTcOL*5jV!5**l3~s?qR`W9V-#wQ7E2o>Zzijls*6#z8)C5-lRiVOq`^T<R%2-z+Xz!N7_3lje#*IMAt;mLEpuMWqGZZUOdlI-Zeq!{w)c+4ikPO^-JKf59bqYgNJxkz%O=*w*4VYNCySt#%V^UkQ$*23n=EMB(^Zlb*{~)eBTU7bg1T<WvqF<;lSalgi9)$r;WSfb#+XxVk=@3yWYSA2nxxH;gi^{wCYdDGRS7Z(NizX3Mnfr*8YBvqk)+9HO%n0D86;*&CPXNRgpj2SrZrP-nMw*$V<I$ALK9*}nTRH9YZlDF6CQU60HJ2KExtC~swy@u7}2q;m15c`wHiwq4H_+t8){9cNn~P@WK5<Q+M?NG4HR06gxZryShbX<4F+I=m5Qk+wkAe^tIV20>q#lB%`Bvzb+~Gxh{h^pYe^(R0U%<c$V6AZ`MgaLwTy;Jr7LV|$!OTrmNF)_qibTaRSFbn29>0wNRer(Y)sXSsS4P!h@{b~jYS%$(X=IFSk`E?Gb+%~P=QDZ5}`6ujjLq}DA<;)YBnk{ZKGov+KP)>N{q}EhNBgmYGn;ss}+@76<2DLv{u1v7Q$9xTQr+hVw)t)DNH72sUuj>TTyJ4Ubk6kwP4cQVw(yXM!~4I#<gu0*)_Ekk)a}iMv{eA6x&wJR>s7dw$(wEwkb+64E*(O$wNYwq}WZU11L$eQjN6*WhhFqqM$Xc6m4YDMOLFLW|mQu3RX6gC8;7SCM~3mRB8z}O16wvlWHtzHq=_tFrclBQ!7?tjf&N5QCk(PYhpGwtx-{`+5#;a)M~_$Rv>Lme$48RlWm<gC}yVAH3?Q7&TU%-Wn&W6t!RouX0=$!Nwza8HiX4RXxl}jYBXv#(2=$)V6;}Gu}Z0HWQA?3HrrNgPz5NXK&1r&%|e9&X{2<3r6{oir5bSqYg)io+Kg!13Q9$$meUkL7%`xkiA|EE8laT1qXkrGiJCEOO%WqwL88X7vRJ{Z8)AlIMk=7TCJM}~Bq&y_mQh(ID@N80qZ-)68yYsnL{_6@)SE`d2FZ&M'
        b'2w|a;BUO!2S(RyqEL#SM$!loAV%UvMH4;@O*&#BuBuSdEp`<Zdwou7z3T>3zY8tYe3X?W%M%gSBl^Tqil8Du?RBA0o)NQswjY%;=vr9IiX{ge)RYe&#wk@%$#26yYG-TQ<V->9$qBW})+Qp-5XtY|2#XwsnvQ3nh#H(o=MzyVsYXu2uEt4@dv9nVZgI2~!DwT%XSy)yS#V8e8wq;8Jv8HVmlD3UwTE>lPYT2@lvbNi5B$EmU%XGm>3@c)WqiV`*Xxjy`wl=XwsMy;ZD>iCnV5~J1GZmXwrDUHbI&DKKl*XW~lTuVrNr=-lQ%zBrS}azQqDhiLfh-hJBP|w-Xx5CDGA2uHw3#)UYH2Yo8%D(u6Esm4khFqZQbCo2Dq1SkK#0nen$~G3%o^EB(W_PD)y87YDlv_dXxhfbtd=Z=QMR7-bk%d!;XPdyrr0!_Xw+6j%w=e#610Y?mO?dCWsxRoVHTAWYD*%RW>ZF!K&2>&GHFDb)-{c`#;CMnwG@`vjf+KO&^D5@4W+TH+S-+E8nHudTMA~{noXHNCfeF4t!S%kZ5EBFH5Ia3O4zM~U|R*Y#>H)`8%tt_D6Gvvs8pm9g;k=87L+JT5ZH>wt*%>!(QS&8Sgjjq(NVTFCJRA}7AUJm#8rbvv8|&`BWR;kV#ctE3253QYBjO8#<s;`F=7@qY@;aEnW$>imfH$!h!of*l$LEu%F`IyBBCuDSgAA>NuwhwlNA{>Y*>w`jfyo8ZA54_l8udM)-+MJgKeUss0~FDYX&kzY#I=@!fH0g(QIr{Qc+^mRy1uCMHt&`Rf`tJ!d6Q~7LAKVFvYQIEkUy}sI7?tAehRcDl#)9S~enBpqFu!IHrc9tYd3Nqh77LG}sLUYfwZQAhA}0GHRmAZAEQc9@Qs%s!OqU`mnu#Rz;gA#WB21u|d^twX0mB+Z!c~VwzF5qKiaq1&f-wqXw>3(K0kTM@)7(gNYger3z}=g)3GCt%@^bvtli(jkeW#*r3-a*2cvfC9tZtDJ$%k^T*kJq7(6=mA_Z#&{ci5KGY{^Gvvc#mfK+#D1J@nowmZ2XwYd?B2}dlfhwORp}IB|wknyQKJmT2PnB<F%bKqh;*D5gtrjIMn>C{(l1dv^N<gw!*j8rV#yTpiHDhc@s3k2FEAu9b1)&t^4I+w2DBZI#@iHGytgI@qL=2SNuTqeBS}z!N3vM8c#I~ATaz%hQT!&l#'
        b'ECb?W@#;)R#)5|oupe<9Lw6fu3phWK*G)N*LngF>t7!OHk##1imME{`six!h<jb|4#Rq;aSA9L{&T*`0oW2ish69Lk%6GbB3))94;TVwxU`bkFrI|6s_hJ?fl=mN8Fp7f4FcBX)e}r9Q5sD}?{(pEGsX~M8`49K~^Z$SO@yy?i{?Gk~#`uIZRTt(j>H2#V*$onrk(y8Kb?yCm=A^}jN_{HoO_pT}NNw?des0YQ`Wv*(6)A;NEk2}oN;TF}W^Xv<krPuPR-)CCw6Z}aDNPcv(vgCS1xQ)6QcR6WV`fQ`iiHxQkZp>^q$Q1wK|!=@4B0k>(<5mUVrEjzs3c5FBw>>>$DMX^y0n!Mtp%z|Ed)@KRZ&<Xqcqz@M$wIoZ5v~2EGc0?h5}4$MoKJX(T!-ZYG#c_$R?&H#B6FYsERQusKtwDDzEgl(?lXAlSN`JS*n$%-d#+@jZlPRWioo`(WZ=xO*0@VBq2jKm`SM7Vx***SrR7etC$25nhi+M%w$?KoRC<97}+$oCK5=Psg^WUViPeVNwYCRkthKwAXJxk86x>Bmd1@mtZ1ml+Kserqhi?6V5^qt6tM_HAXbkZO@f$A$V|*ck|HBSnM{s#-N?ZRHcg$n)zcDGhSg;)t5Iq-8aC0Qs{oT^n+>F`r6+2x)MHknO)?~aN<@-nQke<}*xMGWO_7EPDH&}sq@<ZEQBhk~Fq+udh>FJ3FcD<dF|CV4Rk5Oqv64zGmNl`eiv?mU22ok7X3|KO8BL30R;E)eu~?|q(OG8NHDWd`8VWYVYAtBBh>)5lu~3$SY;B|>tXoAENMc(QC9z_dnzJ^^qt>gM(M3qZRxxTK#TLD*WR}E^&^9Wo?O$X!Lv7`inwx6H7|+Ytd3yv6j3mHdW8(~DMk67^v@ulM)P%tXJ~AFp>EA!sB{A~|WaWUtK6pELP1Z?NqM1gdlom=XRBTo)6kxM4W9_+EjYvtXR;EfC0LI9^<TQ&Ez?76nnKb4@N-%rubq<V3Q+$72!F`VPbcJ_5do$*NJSKhGKh%gR_Wz`EzaMNJ5%{Vs#6|w&U&V?DCj7!=tO$x!K_Z;&MiCKAH|qiJN7R0A@(*&e1pyYtCaElHqZYBgcW4UDHj2rU<hP&4Rp`)$zSp-E>v1njOA`@DQVxUSd(60nDGE-N2mbbmszvWuKe;^L+`3`2NWu|OY|44t^fCr9>QrEf5rZu!Uzuj1#=n1j'
        b'^CXm$-Z-@uw?{0h-)eXD20yD`kLwBEjDGmV1rba|Usy!VE%mh&pZv#@=i7e2jC@z+)|Y=D-?_kN@41jU{x8^v!Kvy@5@RQQEGi0&A4*nwh9o?{c??(Ato}XB1%k~<Sq~DXBK>95nuZ`+SjH(CV_(y2n|`In<!;d`9`{2kQ#B)HG(kxunoMmNWlbzlfg3WhCK8BgGh|B}N)$9iS&1tmSc_yfP(ab7#Md=;Z1K2nJG7wMF7Fn+%Oph>@x;h#HAPXZ(`Bs2j2bIO%%a0An+iruYY|3`YBr*x$zw=SlS!$Xh`^@Vgj*%C5vZs#loo7_s!>g<i)>?J$*UNxsg*QRwveGr3e|!tD#%+<6$vnnppaJ7*hs3D!i}|Nv~5C6)U>f|MX@DH!c>&9SSuBcsY4A6NkIftO)u8S_naSpoSuaF-TJb+TM?$oqf%@UV;b1CsVak1TN_EWlr<REhz$WjQcFN>p^8AEh@m8)!jvpXqLV2pq@tNAm=sb`wpLh*4UK5FlG1DG(_}&mVIneE)+mWJ8m3XHlwyLiXrpWqs3_FH%OqKeB-$iQm_uV47_}Bc$reN_449<Jq>PlMl2R=aY*{uTAlf4$$&}g=q_K)LTG?$z&0A!Ylo}+NG-x)2v}Vzk(3@#YMKKiEwUc3+LX=vKlF=n5jFzayje^)S37D*s8ER=XL0Ul8r7LPSwT(uyNrbf<QL?ja8k<mULt{~lrp(G_#>xOt&097~QZ`oGC>q-;wu-iqM#>GUCdEc&Y}7P@jLcPSip1GUZ3fDfwAhnsMU!gDwPH3aMyQNx(^A?}O|6lz+HFR_QkL2+q_MRWWSJ!!QLPrDstS#^EES3)TVokEWweH|P;F^7M%!BvMyR#1L0H>aF}5+SqY_nEt3_yQA#Jr&VyUrg`rT-&6;V;PHn-aKSiEU8!lhWKM2HPpnN-SPMvzm;Um}s>k|_#SlUtgNB=@%0Ej56m#?(=e#TE(~NoHi4HcVD*AX8+Gu^Fvqi&bnR?&?<3HbJp_S4>7RQfwrwOk)_bvr7saWVSMfW@=Kkw>cFGP*tpBXsIt8DotY%X=2(8nOGv0)`Y4VO`9mywiL~=TS|`yeEfUmnKe6^(W7jYj1h_~hMAOUD?$;JhNP?!Y{Wd1@o`LrG@J!{!gMs=j2KZG`|GRKzBiDWNs`v(7Dvl5RTTEwjG&r<{__5*XMC5Zy(9J4AkmU4K6hByjp*oB'
        b'D6F*CcHLoEOB=*<;%=XLogQ~7i5W#>=X8=rg280`tEEYeCdEAJuG>f|37SDDv?YkqVk1!-K^6-XTE<GUTWN)j8*QkxrrR2s8d4&SQc)$b`E@ZxQB+2;7+WT=rL_xVVr(K?W)#^ht%Q_q7WcTU%%%-ZqA5)@+hq#cs!B~&Fxt_qXwyKXV6t04Sv>1Whzg902kXx4;y#$`5Z_y%4kzXZ`s`6j5~U!=)rO$Ie_P|$_5D~++Zq6gN>gK7>$=)D5)JZxyy}$Eex~Y4HKta}K6ZAB(Fg5rY)M_*ZHp*Shwtxi7q2{XPKR2OO)F@h+pu%l#irU?M*aE4_m0u<js2cGBt=?7N%jA%ynI#-eBVCsa+M#=fc&~KsfJ;pHAu9wnk9XYyTqI&<aAxzbiX?*mT9dLn-Q#3RAS1_Sn|$UUQdzj`7=HvP*Rks{l+C=h9IFBf`L6_Nwhyd$9W({8Hm`0E7)yRNPkn9r2JY`rTN*5c7D8n!};G(9)Q024M7nR`hfco_x-%*Yy0lSe#*Fov5JFO%!tZ_icwONXu?Wm6tZb4l!i=-D@Z7`n3~0Cvm%MDvWSpTwl#^Sv5i6!LA51D%Swv|+HJ44tE5S6(WoLURLChc3{zI3*r_&%w!<gIx~wwuwho8qZPsd7CACJaWUJ$>#w}xD)R2ueM5R@jN^EOl)D);mpxXUQ!7VI6!Ps2ab<AH*(21|pbwZmpH^uLjc3GN)Pz`9MnJY%5)R1kq2&@|#i)uEqkx-bm8yYr@W|K*^HVC%bwq!)CR7s-SNk%g$r7039nNf<^qiq_|R76p%R@k<p);7?Lsg@FH=Ut7En<9|YDnzVi5o~CS8pRt_ZBZL)2!j?hQBX|8m5G#_7^F5eR@-SMZAG!LGgR4ZY*seWY{OC{QK+Sp8ANMRR?<<lMva-Zh^t~XNKq9`lTd9&Wn*P4X4Q(pSSZyMZE7{GsEk`18pe>OVwg1pDTb}KRbxil*tRu-+ALC<*28UEVMZ}bQCgX{TS8D`#<d!ttytS)jW$KFjfGa#wA!NC5GhnjR9YGlXr(_g0jPx((gv-JR@IbNAA9$B@_)Yf6e}PVBCJ^v5fE3b(v&`Ir}9RSQW`1|peaG6MulpWenJfa5``$!l-a9oS%p(zQJJ)x;^l1{MMxWH+P;>#SN5IOlqpgJNur|Gqin3rTVe8M_>UH4qoa##)eTUk2h;`$KP2Gy@!!OG{oCv9'
        b'eS7Jkm=a{gGN3|cq>TwdF)U&V+AWmI#SKEX*-R9|jT;)1YE5e^mq}w<A~lOqtyV3IM#j`zQL0GT(Ntp<5do^OYZj=*YRPSYH5Ssg#En^4pwimaE_TC8D?l{6VF;Kn`3Uqq3rs^2!AGBLCq)0u8SIgYPs|@)-7-DyjQV)+#WIUFTN~c$(=<_0tXZ(xN|R7BY}Qh#8~5$Rv`H0E48UKkIz#&Y@j`m@@y?BYAmTr5w=~L;S^g~RY9g^bjwqHWWTKQH*~$>i5g`(dERhAxa;OoM<=avm)%x<ge(RB;AI4u^azziwl~&nAI5N((f1`8s&3#IOn$?lx`RJi^XG<^fN}nmFQc~G|_h|}razA^sDU)I(rdwwHO}jOQlx#9Fv0|1I-Q1L6-O&(|2{shcTN-0E1*Ag1sdkx-|DS!~q|j)D+R+%RWi)CmYBor=gr-r8RBX!@OC}rscCMmW*+WUK8Z8ur(-z5%88$Vf3q`dW#b~2g(P}D97TD4xTNc=ilxVVRM$}p|(TdoqP*Fx`iV-NJfi^Xntd?P|V_J=pN-D)vY-tMxQyGj<ZLq^dlA^V0$!(ifY@-6UD;hyTshd{H3av^Rt1zvk*2#*hjkFfTQc-QAShlv1!W(I&GORKUsg_M>)mCI1V${uPBDIY&EfsAMnTo=Vt5z{aHT|y4D_Db3qN5cW+5>3RgGdyu6a_Dr%(L}_!kRCi*K&Zws!&pUHlyvb1qB5lifqJ`p{)}&MTCkrETX@|bY#-BiM9}Em^RV0Rw%YfFq$l^(zL8lSrppH!690RNX$u@jUq%$ZK&FiD@C@gi(6#1NU>-!LPGKR^L1plDW=qFB28G;STvGi$vkeNFq0w`Et4@Mz(0pnQDKl983>rhV#PA4D%Fe-lM)q5w1Y~}$@<C$SxK@;Qx=nC*Tr3^5{m^4XY{SO$)RsMs~Id}hA5ot5oiAP;sQ!pk|a%Hh(wUkn?{RcY-j?L6k1u7!m(AGS!}ElH8wWPnW)tpeC|rZ$gE&7qY+6Vx9{Dep_&rK6lVGN``_#5#TGQ7q^IYu%&{byF=3%3iDel=iyBbnblBPmibec(>sHx|1eRK4hvCS~u#-etAdRsW#aRrKOv4dLDT`VQQBZ3eB_*PbQ!JF2QxzztlVLJyX|q{HShS{%v7$-}Hnd|%R-<Zy+eNWLZA4iuCb3j)lVvqvHH0u~+LKz*VzVm+H7I{eGm)BrQMQ(d'
        b'X#-O*l$pQE-DMH0AtjS3n+d(`U8S+5u#8oMMz@YhXo|2@Sf-mvjla+H=afZ^qK1tWRx?b)QpC13v9{1sZD_?5h|P`lEz=B5h>4od>21YQn_uUyXsB5>35APG<C7XxWr}`#a!n{;q6Et{K{Cvs*X778Qc)5_Q4t~;DnlfbB@A!RU9%z*63H4R`R&G8dn=@*)-;&kmCYv6eKzG8{=Xf01d=GC+clC@SlBkCqe!CBjBPVUEKxBHqe-hGR4QpLB$~=aiY!>wiYhg<ZK$dUqO?#_Yh<;twM11JHDgh<SjCGLs4YNgN@m(KNZO67YgnvFqM)LM4MtmJ%rTipN+j8(mRV9LL|WTcWlzo>EwaYRr3wt0EZL;bdgNOcO@?TsWl$s}k`|PI{@Zn0h?+$qDPggos%fza7G;VOizcX(V@0%Lv9FTqR7j=xb|Pk3i~cpz0g?kzW?SiSqOp?3F;rsM)QNw--3V+{V_GUTjkIbu+BUW|riH)5sTRbgLKMtl3qi2NjTKR3WW?AFGi1_5gp!D{WFjdoBq#`@GH8V?q$Md5hO$&eXx5?)WUWGE$YdgeSk_7`2{tsNCN?YfSALw-ObC)Tlx&)rsG3tm)W$OwOa^khG%#f`lUOK{+BU(7l^Q>P@2koB`PY!KNvPDsl9icFGYT?=q+?{XM%GBBDX_<#x|2X)#%4xH^Q)nn{4YG+rr08}7>Xoj37M%GUEFOmN=-ykG{|q~x<Io+Q)I!Q45=hEUiREFl^fpO6e*a~V-yO+&?Opv{n1S{Xu#7dWkw>DXXmcO)R3cWz{R99*G0&7=^;ku+|9eLCEa#JWi0`j40Dki3`{0LFp?1xMnMpX6f7!9j&hS3pqM0#!GuK<E|d{)mM28gSN|hMZPe7H(XcXUmKmueh)7@$l3goIN;4*h6XlYXlCmnt>fI~me;OUdltn~Q6`L6iOS;^dV-D?I5KRbz+DcH924s+;W+;cCJt@FxLie<bOX0E5m|<pFl9*(onpUW3l&OhIz$xPY*4|=KQex*!l_P5UYnhR;WLkH<oSS`^_H5L~mRUuj%PL|tyz|QNN(e|AV5Ul*oqe)uF0j}8E=b}BCIuI)x>8X=ilA#!BN-C)*&!MtqfB7BYpa&${OhJ-84-&iG|Z)-jRG|o*S)T&*c5(uHdEwuR-tP@i_f0CD`;4#PjktC_Du{_5>iV(wA&k!9Jhat+nOazn<&FpOvy^3'
        b'*`_GaMr1^k{W~O>x7%%YQvdPVLox$NWYTB;HzZ192GQ+*^Z2^<_GSTDrpC(#Eis~!Q9z0oHK?N&hLW3Xq6&i+!9ayk7Qv~JvRt*(NVP0%#ig{RwvCL8+LDsg(WO};%*{5%BPB_(vSOu1lGzQS--k&(uH~_97A9&jwo5Z>Nk-I@3Zl`iv9`q<TR{e9(P)s9ETd)PT&UJGShitGQ!-??oz=8ev1AfiBG79^QEEx1*LLRU(6os`<cr^XDMP2oOZAlXd7l+-RgD`IV2c=|Qg7FFZ+oY`T?&W+3}57N0P@oYgVo)GXr~4y!WgTT>Gj>DBHQb?M0(Cqxi+cA&e0lb<dT7AvnZyDsS2T`n`0D-l`_mpWh|1UG+4CE%@~apXk@a|h@%LaNRv&6ooeYMHMXRs=)(d<roJS1E|sOD0U)HkyQ@WRTH|RUTWvP-9SbtHf~sPbeVr26lqSit$)&9jpotkpi&V;$Vzvb{Tgk5K$SAbSC7Leo%*JK$%u+=tzYWGL$re#*G_=_yl!`<}qh+LxMG~9d)z~k4%g!v=qief#&|^k26j3O#sVb7t6$>V!5j3+{G-68_lTtDkSc#gMQbbZ^CWfkIk(M<E*38seWuDGg>N@(nWSW*!B9wzDmMYSMhSGh`gbGqbqS3KvqGZUX3Mx{9W?4!|D9i&QFtDLg7^QtKvjj<|%@i1HQe!MyDG{a?jY3*XX&FeH5tAka$SBP+#YsShOHyqjOk->ejg4$cGL0H#SxS_#w#cN*W)W1DlWmJ;VPvriC83mNMhr-%R*H}$!i!Wzge7WaGOd}VDF}sVY*|q@&8b^cD2S}hM#6?x3ZlreNJBCTQd3oZcQTS>ro=TP82}|RMieqclFA~oq-il!V2pu^BwEF!qMr4&dhoa3ZKIKQawe0tikwMQLlcO0Vmey6iXG>huLcvH2`;sY0}{B?k+EGobkVgH6sRE)OxXmcVRgD$F`%f(?W?q`f(WKknQgUEP!zOQjUqtIZKSp<6_pyqM#(Z!wrLY$fkiU5P^_(rS*4i9Dh8y(Ek@Xi)RAcm43Lmddbf+kO{}ABHrb$<jg+i}ZDl0cF>E15*&^1)2${54s*G5%7}koSw#BOvv~7*5BU(z07TGEy*i9BP8j7UYt7z8Nh`>&FW1~3A+N6sTnzokSHM`5K-PbzFNwES(ltm@4S2proqTafs*sL^@OAx6jOj1&mN}lBmnYXp9'
        b'bQET8+^)<?vTZ|UGbq@gs@W#hs<tc<wt|hKDkQ}TrDdj-0#wRO*wrjb)UzWNNi$Y$i5ksf6|~IO23Exs(^8_77_{0*wpgPxD`eQCWXfnZlCfI|WQr}W?$NI8(7=jHRF)~0VWU)5fSCoRXr`5@+a@s)ip+q@ks`8~1QNy(X_q`&@?Lkn-bZ!CEf`4FsSIjLNVG+ZMHt$RQ5$JBtp$@}NZME{NfD&VY}kQTY)PYL5;o9UlWHmhSgJH_l#OFiY(~=&@m;MJY9^aD$u%+}Sgo{@8AByh7TYAIr6MdvXsSZYBx)-pD?swxtfWemAjL&WHVTSpXl5muMT(HtsIjbTR9jXnMx#ZxEn`~|i)o~62%BiD8)It4qgJ$OL7{0j$z(RLnVOO+foz6J0Z7wPAkxgmnN&g=nNniVV;WNdOce>HT2pIENLyPZC9$$Gdv`XZB9xSaB9y|L?b)d%jBHIQC9`4^7Fn8;X70H`RG8Q(r6U$!vf|Jq7E2{W%_fbC(Gpn#kTF==BVjW!GG?(G5=DJ=*>`C<EZaM-#$yDS$q}JS6GH<O8yfmMqcs&9QHq3u7-=#I8Zl9VO(bkg*qNk_Dl}SP(Xk^mRAS8T=}AnOo4oS!f==zt0<ch6#B9om3x+ehddOBHwc%=kDv+g6;!!$zlqm_Cs$|*41u`c{o};DnVA9O<yB^GSw}{;;M4MJ9D_-|$wY=c+^YZM?Swi*9I>Jqt?`LF1S&09R9g{OzOtD*4CbrcJV4~Y)F}B54LlLTqrr58v?8YWp3u3LRs<n-)Y}$>fSY(VSGwe1x*l*ir=mi<6m9uSaDP5<swpXy4!rH5}5|shaiqI64P@YbX*)&L0*tNFMp_T<_jMor?Fi;GpHa6F)wR1tXu@t4FY6VbgHp;_fwo$RIlWMW8u~CW>YZ<Bv3d(B2(Y0+RHlsGI$rZCxQd<h!Y@oJA)lH*dwi_+IV)m-#d6qScHYV7pqEVJBSuHH3G?8p~oNpr(X*Dv#Qo%)%+i2F&V4|rhHK?{L7R92*G=gX$6q5-=hENo08){&z(iuTPSy-%AR%=9>MQsC2SjIILO4=(HDhevWqc94h(=nQrNk$Egwn(&QiX|F@BnFbv7Bv-2!BS|*T9Z+uMQ9?dYZ%*GNRhEcl9@)fkSV2;6l*AIOGTuT!X=6^4UvJ0O%jP9Q)wj3pps-l%tkg8+Ud2$6G%D)bOit|fm+a-YgDAe'
        b'M#U8oMYc>^MxxtB+A<9dq5{fdg<_;-tX40a$4yP6Sqo`3j~d+8D5%=i2!$y^wMx>IvnO@Ak=BD&HmIRCH5P#~mS(m|0~M&+F>P#FD9NIx7~4pdlGa447BpKXhGM8?AqJ&}q@prSC@mC~DWIZFvOMhF8z`XWt|g6)7!cY`wJB*fhO!N)t7I$elDi<(+hVIW)qzaP!Bw>z6^*FM*eR8^!doe7HY$kN)KRRKHAS)-O`=ms%B>S3l-pQ}kkVqJ!Gf(Os~c?vh>A2@7EO$7Yf(g2WR#d9+hW-aNv4s6W-5`BRVl31gKBMCHlebZD`u4n*|wu>mJBJgQ34_&jQ|m*lF+3EL@g~3{gL}f^dizFZAG+JP_>H18zrrcv8zBC3uevr-D4pXj8se)H!wj-_O`bTqX1bnn{83H#;q8cq{*#qf{HW^C`LuAYEcyw*z$7CxBep?32m`k3eB2>YEx<fBWAS5Q#Pu?jZL(wEs9MVk}3^p6f_vqD8!awSjNy+G|HhZU@K;3T8*H^lG=@tD-mioOBM}bHneDs6=q_|Mx?eZ8cGnx)9<Tv+eJpHF=G~rqgqU3U}alDnoDJ}lWL~JX3Zr;ZKTx!ttOcku{K(kY7(Orf=rfem5foCtg29<q+*#uvbLrxDT>%?#?35E0ZnMNwo<W`fvL2cS#2yNrp-kKFj^$Aq?t1@6{Bl1mTZ)5O-hSVwlIx0vYIHsB2s2h$`Fl2U^6yGp{Qd9Z8mCX(7{oSLR%Wx!i9~BO^Y%%i(@js4al-%S}mZcq7=4})iRK+jjV|%Su+{6d{-kS6p>MC5(x_xWRWpxF{&uiM3hF0X*EU=sDzUVU@RK}QdvzxR%Y?HHb!BZOC+I?*s_peq(zpJn#r|OA~RzxvTH_>LNsclRbtp8w3W1MtX9~pt(h!P6_TxugFwbX6h)f_HY#DVRAX4xB5fNaN@FO9f~hbuVzVriGaFee$0>|iOe%wB6qb_4qg4UQ>QZD_8jYfnrKC{7qhnOfMV;2>)LJzfiph;d6&6hziY*n5g0?os+BU3Y+ZBrjj9SK#2-Yoz8^-Jq(G*rv(rdeR$r&u6ShFhzG|Etfq_v}JHAX56SSZnB1s07(Xwj<?Y>^;AZ5G9eBGFWv5e1SoXvUKmHndS~7L7${qKqLVY-p)A#fUT|icO4dqgV|oK}I$)MU9h11yd7g2`I3oMxvzAm>V>#l~GvRMuSz2qKLMW'
        b'3T=aU<Vl%|je#+%8cI!>MYbt51+qyJRF*M_NR4C-Y70?DO>Al{jD%xpHq6pVwW!*Sh@#Pw!cnoQ3ZrWp!#2oSG^W(UDT-p7GO@L7sA@LJSlTN_w#LzfX2>9#sWerhHCaqhYBntx!Glpo(oq{2rm}=)StORqN*E29ieN;_Ya-HGV%Wiym`sw{XsI!%z*HbbMT`xQMQS!Ns!Uc)V#eDjQLQEuVz5wZk}-(LGbt$sBG57|5vYnbD58mZoK*%4s6=5c2?Stfl9^)Gie!`)Y|}Lo7BXbi(sQ8}77(D!+5&)?Xv;-}vMmzYD$6SdsL^XO*e$VZM9WyHsF6}>jfpE3W<s&CR*5U7+oszTXvH$j){5Au)sWUSlwhedCP}1h0hVNAVxtCNl$DUGDI_caY*se0ZH;VWB}Gz2DN4-KNl3*sJFU`8mNvv@h@>?o2xYPnF*HhrHKrC=B4^R~_dMy}#q}l;Nm?-CLd9VwM73ogO&b(iDWX2xXH0CY%+*H95;Tf687k4VCahY;M#QO=SxREjs}B=5ST>5=6}1FeAeoJ#v{sq1BvFP@NkUZ>7$DLn#U-(fYAYF(ZCJM2G+4D8M%iJOL6EXy3N;~$OG&jwRAXq$L~ImlX^}-Xv|Ae)5@yhuDvd;u1#DDBML`ygsIj9_s~Xg@*ee*VO|rHtHmo#jCa-$x#U!TL0h1)~ZevkJqiDw0HK8`9MYk*%6Kj~-xlFStt<r9~f+VQZX0#^LHc>1AWRL+SqbRLOrU?}xj0uRaCdM*t8cjumV#yXwqN5QM87mq}O2w0Dq*W0Swu=^^q^L_om@tr3V75&fVKh>VV+Df90%)>p&g&Ud5=53V(=2F0N=cGv5E@OfrbN^krV<Ux?9gb~wA75Up(K%NC8f97*%MSzA|(vdDPu}vMo}h72~5gKu=m@l@eMMHX)Kyk%WhF3(h^Ke8$z0;zMii=?$*Y!w9VdklLBUqySGfhNl!bJ(Pd?9ZHs5Eb(u_|6PAv&>1Becm1rZWRbIyJqXa<_R74e<%%0j#^2iinNm)DJ9z*2BrL&SkAt?{3H!@l8a~MU--=2ByX(qKIq463D0cgErN<5N*q9%=EuxPYf8p>)!(WNMF6KpzETV$1qY^{qLjiolUYZgsXMvGEWY*{r7w96SblGG)NqGXknET&D2!5b~0q{+1wV1SsJW~9nMmVhAIS%}nNCK#m3BN1v?zIX4ANT#Tn'
        b'ifqZ2Ei7A2lLXWxm8BqpI(J8OH}eUIQ=IKI4~IK&`F7pul%lp`m=xN!WoB8epxCJ`qAMoUCfdyrTT+`gmcccOwvyD=nYB@=LfTD@V+PSA8nqQ6qiu|BGAx@hHliUlwKAyGZ5c5_M%dXkv~3uIun|@@Xw_*XHj>#ZQM6PQM#N~N6^be%VPcI@whU3UShk8S6-Ks=8nz5twq+Pr#Wt*J2{4fg6?zI))gqLI089lbMOzh!4KT1X2E`4bs>N0fqGbwVZIcj4ni7j_3q(T3Hkqsx8Ad@dFv}E_8X--hUB={4(q@VyXroc6);84%MobV$p`yw{3@FUd6*ky5jSNwZ8ZBhOG#Wrl64j_%2E{hnux$votwm^})s41|wu~EMhSb!>VOtwe+OuIytp=l6Dl}4Qn28G-#gQXXu~^Vh$txNt$WgHyYa3XtjYMN=HL5nE)k4_8rYcJYnXGCOD{YX9D?wt^ZHq|FV@%q`qFY3SXe?2)NgGy~nW9i-MM!NWs4S+m&7y?cMz)IrNihH^BHD^8MvY{uv2BYR7}_-!(=8gol1iZ1*2RLcMlC5U6lRc?*;<&bL6VGA8*Ez^4W<<}n;Jk1Bne`g5kzckQAv$Pfi}cNMHn=eLX#9z3llPy4VhF~rqsj~tuth1(Gg;((NStKOhnNXXsTpu8c?Pdr6x*DWt6d_P?cholCxG7nOGsVEex?kA}lc3B+<6SmXj1ouxy6Oj2R@EB@B%vNRkGYK^lWeu$n7IB+S~Q5o#+EMT&|lB2z?dB~ekVk)v(2QL(7hRT#ukC5&XEhDD-DHZ`RYDHNczNv%xF0!-O$O|XrD3Nd43Qi>?m8d69jCb6nElwkx$)(b|)HEIf@NkOVev9e+!i)oc;+ZBz2MU6#`ji|J3lVfTvG)CB=DjJ$vC@7G$RHlp}vo_M2Rx(6N!Ln6~2uze40&Pabl@yVQn<j%sNR3idsHSPMRG37jiISkEY*J;S(Uh2?3Nu4u(Lpm&G9wrhNku|Qu!0OUrj%)8B@HsoWK2l1m0_d-5mPM~(HJrrN}@KItYp*?QEeMA%%;sOipde8#c3?c&6vh9D4?hk6w@*`4T&l(M%I+pj95aZ1&wJfCM33#Myg5-Qd=U7Hb};*SrTkmp(9FaM5MzBvPMNP5P~U{GAP6iA|l%ZBxMkYn1Hf~&4HGcgwl!%Dxx$LAxySt(IFX8B4)-iB-t`|ZF0zwnqytu'
        b'NX0hVvsMaY5i?d%TC8hXBN~c=jarJqqA0WkB1!^-Hn9+D6x(RFDoY`nQ!P=b6Jet@WT_aa!G;kUF@QiCjT=QULb0|sX{3bGQH)>^7->rujSNWE!L*v9AktRR8pTBwgBmumY(*hzv{sUmlMxzZGYU#-HmrzRjYX;{N-eP3P+~k>w)=By$;=Ua|6ROj(|dKRl#>RuQqpQjge)@|q@@g?Gc+YZ7}GLn(TSC&69kM#NtBu^Nu+ED)|kwMO*3IkMq;#KDGOw=l#FF4vqgj+_PI?&klAB0lq4)EWi%7ZxNVgf${+uClfkqxXlXF2H4-whRLWvxOoE8mvYC-&NlGl#uxx8&W@Q;7qZ?^TA~B4T#>m4NfGq<2_WAek^X>D_zBaCvQdTWslLn%rAk8wSNClc&76yt-VrH47(pi*jkw#JmL1Cg(XkseKNh3x;GHk<RF--$eB23hVQb|E!1Q5)^iWxx`#MBu`GDMjcX_6?$Ef$JvGK*+a6{1-bl$wo;YZ%%hNVbgHjkOtBt8E~(#HMOi$!ReKMQs!t1xAq2nkABnB^gylW>V2oP*_UTYRy>EAVk|sGR9+6YLb>xMxkU>jJ8tACXJ0uNvWe*v}uzN84$}B1lXEM6^$B<lv+Z>lw%snQz}h@hL%K#go2R^4JK&HWhmLEpvKtIwlx^os$``vuC>ZGVqp-h2?}kEVzQWK5Yr-<Y-*CSMN(|r4F-~>#QwZ=l)>I}#S&7i$kK$tB~ogYA+}A8FtC)ASiq*ttM)zk_g;ocBQn@1CSpq|Nev{ZNt%MDiCQ+Y)`-%@q}wY^QW>P$D72CzH5(C9BvNEegrBX)uM|2O8b_c<5LA;I0>yx+ixr3?BlGzDXI=~Po@DxblSz5ojU~;_mbs*we0Z^li;gY{ied#5+uzBjdDs`k-TLePw>#g?QtdR={XXPVa&-M}Kg-;VJYnhmdiv_~%;uKw*F9da(}5&`h(lXyW{Hut8k<II31p=cQUfV8Voi!Rg^Ghom7_+Yv6h3orIJiVTSl~7ZLzFtZ555EHk7E^EJjf%v>Q|#8pLdDMXgn^t68YY1!9D<hAc@XQ4|&nXtps_kwps9ZHkQ=(8(-fq=^QmSXr%tSk{>;hGjxd?wd9sM42rDurn1E7}%p@)m<c`B2yzq(3%FsnwrLqLK{ZNMvWLTiUKJtl2JVCh@rJWGL%G`B_=5pn9|5?6|`w8lSLy*M##_S'
        b'&o`N}O|YcGTc2IS=Qj$O57ay{Ii{E?tnTw5l$1KkLkHhL(|dgPbHMMtdCd<0zn??jzn%`XM2Sjht-9SejlJ`cYAnbwG+|`Y3{jDB3W)x4V5Hl)ECm6|IUY`tb9X3~YEqi9L?|V3dDolExpccFl^P(PrF-YMyqM20IlGvaK#APrIvgU84Q^2caNC!52(`j6<v7i!HseDaMC)Gm^m;n+g|t3KP_!{75EwE7$gw%~h7Pm^3t_)hJ*BAF*xP8T!j+@e*5Q&WlSYCn$zri%W|G;{^2e5c8gj6$lFXK7iis+dGf^2d!ZaA9*RrmZHT^xF`)hMajTs<;LMclbNvN4c87fN=lLJhcu@M0j3rhKOGYYFRlB`lO=WV(bMVU2*Z8D_RfkaS?_kQ>1I-G+ARwD6|{d>oJwj6!C?&1@c$Z8cl+`vcH%u9Y@om<~OPa%U#p&}V70-6CP*xIqS*-D7oDG{cvqAL_*M8!5J$Wav|W}8bgn@t!tv6)E{7PL^L(l#W-$u`LXwpndjny{rXk^&PosEb7y+h#*hDO$E<w%S;%6w+kcWSbe2LdM%z#*&juW(8rihSi$2Y$(JVV^mteR<<@a+K3YrTE(%Xrfo*sRwTrXDYXS=%34bsR9hI@HZf9TYZV(CMJ9rh!D!GFY*B)m*wkt*223Q`CSox}qhywhQ%MVHENW(LAhc>tB$cvQn@VUYG*PrvY*i7WHDoG^GE_-ymNjgKYRpzE6|$ohMMlQaXt7!_6%=5`jgpgTGd9?*MXMO7jiRL5RLd4k1r@Z4D59Ango%m>LWxNdkqU^U*vW}x784?rh^A2z%w)}|)CRJJj8s^(vSiRH6v{+qB`Hj%R!xvLNfwhNkhPYgn?owBTVb-+ViB>l%VN}2QAsk}NfxnK+Dj2bBC3fi1XNhjQYjfR7}+B%#FI3bqM4&&gxX@m1w|}bg&9j@B8jwP49gKAq{h^g8&YkESd7?>63sN&N(x3&W?BI?V$q{gvbAlRAkA8^B->MMv9^O_V%U=v0g}ZgqAew(7?4Q}tQy9ZCdxFV3pFfQ2&AooHY#LR3uKvN%w(C9q|%g=0#d;+$to5}CYu(~V{ImkrlhemU^bXqLd^vnw>nF+oa?K0a#1Z1)uh_fbB#?KM9rkFl-A6midk6%MB15%RAST=AhZV9vO!HuD6?#vN+}f^8%hb9RVGcbMku1mlBBk%ts0Gs5vfsw7Lj73'
        b'N<~JNYa48=Z5jki1`08aMyab}FqYJ?ni^?Fq|}y-Mq+IdixmKrqFY23#)?RZn8sOTnIJ}!F70%{hNDc7P$`6!t&x>MEf$(of<rNrMHVU)tt@RQ!a+$%tdz6ab`3)0D;5f|lQZiBK^W-Ip)g)06`Ex+f+EahEX=+7yoe&mq9CkMlm(Ph(qc7erYfzii&7G{LS&eOHc=+YNfb#*Wh#v|S~XbFwToh`S^}9ZwK1B8rpnl?ZCh&<qK&L-*x1rYT2mS<YhaSi2???*Ga^|~w6xin#fB)fi)hi4NwX^@h|tNYQL#czM)$XS=bm!sD5%4Xw<x2Cpbd<o3+<%VY6!Iem`!0%&)cG$-XJ34t|KJbCYmg1q^4~)j3|s<+PNs8mMT(>7?YeBB56r-x;Ni+Mw|BTQYK9_m10m=_4VcCOCNsso?CR(!l5+KtjgGIWUYdYNle6+ELg;rB-$jhP#Y0Zj9A$$i+ww7Nur#(im=VA8qu{DhzW_K8yjs#QqoqYqEZ#IB}}wyX3{p2CPWEot4Sh-F)S*LS&B<pn^ZwXt1`748zHvFw$Z9IZH*L?V^+<m6+<gAMOJELwu&uLh@{j>j8!1YqP8N9jiNEEM#NDmNK{y=rdl?QnG|fwWd=;Zk)?@{&8AIcR;e;2k{}X9$)u!=rcp$Ywq;_$QCW!w(NtR-7SL=$r9q^TG}PH4p|n{VGcwi&tTke`DVY?SXw;}#WR;3cg{GK<!cl1zlw?MWP@8E95ospID$+rOwHp}Q7`7=iVq`RJBuKPIHlc;4F*3~-q$tv9m=HCLSfVHr#-mm?YE(%~4J9xvXwi~{+A2*DL7G!iEgC}@){USfq(sFO6hd1RP-9v&(^yKzN{FO3GRqnXHcBX?WYS4!+6@SlX>+2*lUXRrh$LfJ)e%z&v=thZzB=C=sj^l`g2kxV+d~so6`8AIWYV;nEvb={DX~_OMrw^F!IC7*vozSsRyH(Ajb@1yF_KM`sVT7-%Qb~#5D}Q8Si=gEnP`S-n<XhoX|c0Oq_G&NiZP_7DV9Q1qS;eaB&MKKYRn>2WVR?Vno~runHeZnMT!WPWTCNQQY6g*X)KC0it)DMz3YV8e3vsr10seIjBFUxQG(E5u_2`^CXxs&MvPEnQkupski}84i5L;6*a;%i+ciQ;D+05oQPh}B(nQ4~C39U;Y7|R9#Asqhlzm7V`<lSHstDAS`P-<}W>Z<HX_RP1'
        b'HWsAP8-4lK@^Y)Uopff2G^B0(t<y9qsFNj%ixnj#YZ}mNFhZkBY?{m}HY*H7iZq2IM59K)g^4J}(<-BF31bC|1X{+`6`E)?T8&k-l@=K+6l%&=4OCi+#YjvIqZ<}B#@N;~F|nl92()4?7=Vd3Dk~IJY?PHV8YD{wMMi0~OKlaXl15D$Gg~QIjBKW*gi1`n(`6wd$wN^@Z7UXyXw+ERij79bF_g6dGG#Q#ifS@xlOm0%&_;ok2F6(yK#MT4n<a}8q+q0xV@V}3lAB6EMk0h+8a6hlL`11EQcznT%c?UfNWlr3glw`iG{?npDI_5xNeohA7DlrXk&0zR$|*_-Ajp=*rYNN{(Wy2zr^jTam4j-@P>CgMYeuRoMQGN+w3UsCHj-N<s}+>R2{9}yNScx;lTt((gcA^vjRr(n5~A8!fQc~!NNFZh0z^qDGR*}kP!ztp=EW(rV8N)-Gc-h1vdbY^D=8FKB*7a34HFrrl`Pq?r6m@bh6sui5LB4dNJ=wgg3M~ENiDKLCdFe>MG;9MtjbV~%q*0WWKv18Mv;w!Lq?Snl&Uc#L=_025ir4JnKm?SQHrBtAgCfp*xM+ihBlFAq}fm@w6c`KOh4aTXi-72j8&A#k`P6jYD{Ayq-;eHVA?GtP*IXY7J`gWVANVnS~Oy#Nuo?s3{kPHNK#uRCZ?5$p)|un1O(OivgoF37D08Jl2Tw}Fb0!u&W%LTv{2aAH6)8H$PEmcOfw|48%X$vO46|+G$Bby2gIOgVzjWyVD>Yuw$#B(R9ZEyqSi66YRR-&wp&`v+DTbrSF%#(NVQc1Q)?NSO_Gx&gn8$5W^n_dLXk9qOB7hEVvVs^H$s+8Bx0E{i%gi4O%)vCLM)9IOK4x-bgi^U&f^Ex>}y?=c9B<YWkayL2GLbrqN%kT8z8NQF<C=Nx^7rjGFvSzqN`&8Qbx67M%dd?qe+uV7}{uU6jWF>DBEDIsU;g$8x<)sRy8BP<^)X*6bP**Dk>tiyzaCbCKGt=iI>;$nq(y}a>ahEmM~393Iar_QqFfhoL+X$b(|=y)uH`INK%T#0Ffw(N>Vz8Rs&X`)rx9unN34cn`=heq^!noCOILtv|>{xQr~^Xq}erP8J{NGbdbd*iDhe6>C>F$l|r*Sx*=$!UPhQ<eaL8NMms;jASXg0m5i(_WR0>(7*j=5AW;l4eMqL2RXmJ6jSQt`JnmG8qSnPzU%WL0'
        b'1qI~&Li8$32-2!jES4n}tfd)BS~K>;rlSc)m*sF$N^AJ;+NNqPvNKpDgxN8qh)iTAVU-q5NYQL27?P&Yi)|5&Cbyk*6+;q}$2Fi5%$j1+izX#VD2-mtb44YREQyvDO`{rQM3Z-NnN|ucSvC{_M1u$1v)!Y%lUXWaVq{T3&3Bhu#;6&jr7<%WwF4}Zv7#tSR>bClBc$B3M6y(xQyURQqk!k_msAZjkkbqjOoUYPsiR0@k|GP%+o@_;ZKVilNXhSAEHXlp*!BCoXsD!yQiedR-r3V6t*EkMvgZz#t(7%HtpO4gj)61*O=C-FsyV{J@vX}uMDBrcg2XF96jJoLd5MK$!!MXsLu1K2X-_-OaP{9*fP;v*9+^|=B=;@%-Q4=5@sRUPJl?PoS#1@{!Kb#@a$=A8%H&0GQ_@7i2#6wyB4Vho@Be)BxAVqU8ex9V+2c}3(PSc+#X}sQdyHa;n@S)HJ|qhm6_tq*Wn#5y1(6FB{=dhbV1{iLw53*GFJ5i8+u7cAC*cW&^M>imB<7b|B!VnMZB}~ge7pFUnu<2fqFC6}FxrNS36RmTjWSDD(zCl|3Zp@`i<QMYyJh9N0K}w2Ud@Ka$yf6$plG8E9_8+qZpd6uSv{GW7up3mpTqTOgg43pcVWi6SLL5fJU`EKtSvln>C(n5eys&p>#pJ=AhbX10CWJ=4G4ZVN(v+E=a-4{4K%dSL<RCrr`FWlAAWRku?Woq&(B<?mzQqRXf#t9iV~<yZR@2PjinDd>l+DyX4gu&V<eg>3%jYlcPc6hzte75HH#V=e=6+X@w*#XK$1}<A`kWbdA>ituHQt`Xro1nF-c^>sbP$kiUozE7J@|2&ugSf45-B>B;|7W<+l8|neH<&7hAArRGP7ByCx)vvj~R$nz~g)L1eT+ic?!M*P8F$<^6l!tI#7Tl7&iCr`{a@H*#iaX7whp=eYe!a(`Ge3`Igw5hX?AobLXAeLSp+Q7n{J%X@MwYTNC^)jV^K?WAr>RQhFDdiR(tKX2$bb_3^AF;oRbh_L?@B@p<3Uf-^9C*P*`c$~CfoPM*3&v~Byd6VKlO`q}K_i8(6eYFq}WEN;;wk;SInhm6{%In#XL|;y&RY|%#husbX?KG^J*|G0;pdj-nOV&RSRFui{$YuOipeKi?zUloYpP%#o@)N9+)K#a;B*f1>y%+1k;ans-bPJ4MeKl|^ghd1A2K-69jZ{<w'
        b'(#f&&9qTxfUnycJAbi|1AHiijr9e<$JU1X3lgsW0@L^U9CuY6hwBhB3;eX$73=*5h<S*UC=hyS_<POB=NQ|GlXC67vY%il<^RyTsu*6ojF@IFO5AP`-B_aGj6W&SUqIWlWO}sM?@9!q?_tQhkprQ01os$pUI?ccHJ}1}J^z_U;NIFv5PBSK(1?g!2be=~U)XOjAC}Wp>{mxV0DV_)4IrN{w^-11P{d6;Q`%T;RvBt_oG^GGjYwgC6?Sp3t{r^4ozI|wll%isfoNA0`N9OAfT7LHaKLdC$J>h<P&Cn>Kp?nsSj%cmftG~~8K8eRM@eZx!!-yBh@hU0C{&JYZp4`hJasRmugR9ych^wLpu*(5Fi9Gh{rYLgdxd9MFqik>$9Ag~4vURD4HY*$J%HikX=av-=!V*A#w<MipnUboKS|Ood>o|+}!C~=~#eeP_l|$*EfT28LiKqs#V?MVO<0iah!|`R-)*!-`QR9;o6dFMGg$hJA(05%SR7{;+>xqoQiY!UpuGg08TbNw`%&=E!`Nt+jlNnEzV<(n`@qnNxFQl|QrNPUDA`$S>*)YX5l^Y^hwJH30hJ&cna*#nVJnS<3e0L2OI7kg+i}#SQA=r6q>${<vAt)!$<8c0?es;Z+qKYCS`+mEcBK+qmKWzQ3h$Jb$Tl<rV4M-^t3NZXQ&&{x!hd<5w*Y%L;DEsTQroWdz3zdx}jS;_?41d2|KR2oMB2W*I{}O@yL*$_o`j-SEQY8a_7(Wt!?hg-~(&f%``JAN6B+omm5!~zT*@(oHqGtX(|5u;obZ6H?@z=NyDW~;1-&o&Xarm_nB*aAsh?L#X)=z0vtTQPw35klkX1LBIKWw;CNGTPFbN&<vVhhv)j34Lk3=?fNv5-b6D>8vl`J7Y~wERuJdrUxm<is%okqrz$bc>+DI@9-un(h8aKvDDYle-{je?*!J7@8fw&UGNVhjYUU)~sY1Z4pKytkz#o6n;C5$Gvg}ngXUyGnk2DD4;9j`P~sT|6co=5}7ge-Hd#d`uq38W-}z%DoT+ei7)MR(kYD>(*|LF`%sjD6ky6H?s^hF_}i%(bG3_b=~#*JcGDY0F6!;6=Ub@JvTPPh8w}EsCudBh66dqTvhlX7rAV6^k|qR-Mp8zzAeuImjlF1fwxL3`1r1oH%GgsBZnp28j*^yYR`PCG@oq_wsK2$%eK#!AUmJ50(-9gmwJ2A0!xE`Q'
        b'jHuegY??-AcT;SYq}ba=tQjtATIE_TS(_U~%uH;RCSy^yu@xH|QdNktTWy0|R*kCGIj&-h6=O`8l*yzcSw*sILqdrqfP&eyN54Ep;+jdInX}Hu&Y7u-Y+A2uJg{#QQHAq|6(zQzib+;tl)Y7MY*@dJ>c-KMh{>iC611-y^6`DUbE%@BC1{eRSr{TxmXz~hVnhlQ3RFV=ER20;;^|+ge?EETu4=`t7^YE$3O3&`Wr<*qn<{y+6#z6P*)wJ}8ip%6+jLWEHul&wifF(^Q8M|nd8u6~MG7&%%Px7EAu)n}sYY=j3Kg;>YHgL8u$I+Cg$wtsbwa4L%)=RERGMWbi%CX|Nn0aHkW@&t)fzHMi73iUsv+~YCCj!gl9_C1wI;NYNl}fBL_$JH%*iHFnxfr(cHSCk4M2&eHdLiTYLi9Xb!+drl@X-PGZdkTCF<m;q_#<)Q0PgbENv8>>g)U~+IYUa<i@g^DK(9mlC)c9HEUrdR?1nbHU(DE?NIC#uF@M-Cuv(rO=?stHro`;tipgRY{^#J8i5ftT4J$mTC{-@QaUJA_adAV600>*M3B=g)TB$c6}HgKrrL(VD!_E>2Bz4o)NBZ^V5efMSqj*qr>v!RNwO)lq}pt@#fpixt8E$@nuun$#F$naR%KHeTQ=J(5(#5$s!Lf2nIJVYWf~@yqLQtKpi3(Ntj&chH83kPRed)T8*QlC^Y!PGOq63KD5Pa1(QCVzjbyd4n{B1BvPCgLu&si&#==E5$u`s(m4b%F1!ko!n#8EuS(eLNL2PPD1huiXu~s1!v9&2|R@TE}sj-^dRf?-cNwkb4LnIU#Os$)Lshis#L71RZSyt6s0b12mt!PHt+hWLVTNPC-!CK1=i4BpfMf3B_1IbDxOkj*!O`{|e4SrWGK-PseYB8FdDYm9&rp=T#C1^`!7=f*eCN-@ZuNO-hO)0WjwG2=in+a^yvQ?t6R8mAnq(cyaji6;wwu@_HS~N3aq7d5DhAoVmiX$5aH4#{&Y;77S&_xx5!DD3BOGz6N5kC%+Q);ATRGV8?(kozX6>UvoW>G05m}yqcsg<!sY}p{Kf~!`^ZG@VX!y2(_E1O%1i)|ZNqD3STF-2)38A+CzDOlK21eOw7kug9cNeMPk$cX?&8l;RAW@3tAQ5sUq>B+KcEfi?dYTnh%t+uUq6i&ifk{FQEEJC!c4FHf#N<;~ySt?1S%!u0-trfN#'
        b'DX`5<1!mYOfmp$-W@EzJI@o1ws{yquX12ky+M2@JrFq?JXvW2CmMW%gO9?gtnqiv4i4Fh9R%0z;vrro=32b>&rl}zcA*TB7s*R~%JDXxcyz7*ViDO^iU7-@Dh#_9C`0XVk?&QK0)X-p;NJ$YJXo#jMkKT34xw>nNlp`iGBo-0+xA_`L?{?ACF(d&b9r0)4-#%(8>p_ht+nUBrCdRyLiNCqcgvP()l09}v5UC62cJY4Ko1-$oVe56L%$j1I8@8$fB8awd*>M!8C@3gYXn#&%=!F@d6Sx(F8L59Q<$-fTo3|2K-g&zpma0aS)cek2Bx$NxnLXIs06`dvYrC*^y5;@OzaK8VX6{YMBN+$v-GtkHF0&dGR9H6k%wj(e(|J3;7o9uiboY$PgYyi*iYyg=n*?Mck+Mh|CdOHrreeS2_wwJq4N}+Rf9E)e{aP=zsUm2JAc+~Mvof1#s#9wg*_aCyx8-Y^1xCYd6k5f<UAI{_DK^QhXpt%UbXyS0#kKppHj-s~@6PjI-NyN1k1klGNkq5$=V@jb17gAxEv%T^^zO3TGbs(Gw#t5S7hqc(DNUxuY?jh3lC6zwMNG_!jYg~$CJe*|WMd0j)LONu8cbkQZL*rMF-^8s!)B~2V`|bBMk`ZEF{p~diK3%2NJ~wW7^#wNMW)7BrYu;kLm5qtrHtCMRy74<C>5oen^wfO)KOaz6l&WgY;93uw93&a8IdE-+PPSwv7{|bw|2T9x5d@hS1<-M5?Yor+KO32DTW5L7dDPbVB3j|FH8S<zB+O9&XfGovTSK*zgWkfPf*GhHbzP+3DRVF){<h28h2MBlS0`xWw4|@^UCumwl*~sAqVHYUM8U_NtzQ;VoDZDHZ*8!2^y0oQLx5iHX#`?vT93HVn!pIS7j+&+>obBox0@cbZb~8v^%r16&v2&yxn`}V#K0GlQbfX+eAOr?op6VrL+pjs}n6uMHbAP&bX2`V*S@(&9Z7OlqM3w1tc>iQc!KJjs3@{=xHCtnhLkqT_PLsyz{m+WGF)<h+wEaICC*FRogg_(+~;@zNV$mEO0>vOUN2t!zysvUL-ghFt4uKY?!r(3b?pbGGwC!iKIjK2SS~*wj!aKl^W$-pM9&A#EF;RTa+_J0n)l>y<A8!vldN3n>USIo5w0-imS$|=!K1@R!TCKB{M?-e*Mm;oRvUTV2lNj%VbdvHHs~an#63OjFAErMY2*%'
        b'uIlHGP?@%wLtaaxuIOlEW+Nm}P#BQ5SJa<fq4S=3aWqyfZ_f3v5NS$EMrAaRtbRL^F{XIpYEX!e>Cur)Wg1yUr2B7t^Ujo!OqL?@T!vc#M!C(IsX55RG|62nrChl)sYGN@6cx6xMlb8lH&9f@dh%bFGSpj1Owg60&@)8Z{(JX%Ns`2G@~fGqf<(}W&G>Gm7^D)KQJI>Mjfwm6?x_zQ1dys43PLCA{&UQ!O94M^se;NBvtvks{kYAuOZ2*J1-Z|S#lHF1G;A_#A}E9K+oCj<y=$gY3GFY95h2v2{c}LvwA9BwHX@I#JbXLh(_oME;pm$%Rj~+J5sL2OF6*R^s&1aP<jIOu!`nLRIN1~=)Tdmum}PS5NYV)qXlTs5c0-8@mX?b8w@yEcF-h6ak?!P%C_b!Aq_TV#KQib9WXZeltHGqfHe#5lLopUVb=f0EQ|G<qNwKjJMe)xwanoE-Oe5vvf{HJ#aVW)q2z4jTyk$itnhE}PG->r7M_c0D1V6h3%=p*myKf~|dE3M>G8K$3F6c7f9T^(;-#neh<wti!NrPT5JnA(R#MvaN8ah9GZ&9SY#@X64C#{3;0BNP4J6xoS(OVl?Es)zHWuRMNbTSi6OGGTPX*OciRxp(_MN!M8Nwz}9*)0@X^tw$3X@#<uOo2%fi$Kj$BL=`_DXl8_&g9LuMG=7Isvs}~6j|HM<A_p&RI5UtP=e_IX;J)2Yo$sR5f~{=wl%2PnPnlVsEVR&n#Gc-Wq?*~Yg0`Cl0qQT#Cf!pd~kO}twf>?3N5UXK{2-Y+vj<~k{SvFIA?(?Q@0}iAEH$i5zIRd(pd(G$uKb5k@)Me6nAkYQZbo9P-ALMGB$wNh>|jB$)jUMH7PN&hHWj1ZLw0xTPD$40@_t=RSRkjK~ntgHc^dO4T@^Y*hH4G0=A(Ir9)&3@nT15Y@=<hh_<4wjazLbZKFzKM6ZsCu~yV7n<cb0h+4{xh|w`*Sk{Uo6lo-ol09Cat;>o}Qn+EDR}yN?g`lmoX(gmeiSIbJi5jhnZIy{iwUboZV>E4tzFVurYepotf@>jK%8P64u6JEycIUgTWl3xmTSytIn>7q+V`9ansM?K+tftM9)K!d=HTZEPO-cV9*;`QtkIRb28cngQX4a{xO8ecHaN@-TTU$bnSSds7=qQx~N|Ykfg(%R)S+ot-q{;uC-#XWCis(jW$+XBxB-nob{y#o@Ul*Oa'
        b'pk_^x9@4&F^|NvUGuDh!2*{|1C{dY2sUv1*on0ClqThYqcNt@5$kXj}FFsxV-s%J>kdm5VzA>U}e0}`$=Q^qWcR|;<tT0hi_J=3xpv5=LeM6^^L*vA!%X8y>_&~)!5)NRfDvN^5%4AwdsMIt<8xQ*J#&>=jd1w3X3M2**C6cmiRlk1fgKPA@mdUT-S?V@ZX(>#jL}epsNU&$$Yqg1(S~P(yY}rADF-?UiqPAf|l?oQByv_sf8c`7D2U$TD*;^XanWD>D%NELNEJ^+sZ!Os^%?NBkCYcOq$|t?VQk4v&DH6Whn2RGuSDt>nn(={A@U|$cIbP;1r9n}GgB5KmlUi}HV4#Lj{3JbgMaY}iRC257t#2inBzJCXYiq@~DWOS9F}}Nu(F}w}`|GFk_2uB&mhx8Ru@wqzsbZp)^z9QH8pW|iFnwKdWreAfmEG1VBGIhrxhXDov8K~}c-M^!j^z~DOnc?k<l1T)Q~6y|Nn;eC#4!?$Q%H>_Y(|ZwW1Dowkr|^&VA}>|A)<+*0!vLb2C-i|#;-U1^~jWu;apLo`)Q`H&%MXT+jr+1{GA8RaWF*E(HbZ1`~QEp?e(pFHiKZw1u0V>jY*&h2qs8^n5pm1Pv*a6Z;eF-mPU*IH!4ki{~foQ#b);XSl>N3%EFeCOH`XF4Uz?8T`Q?c_VxYyT!~+W+Q03tGGbF;v`G}tI_463u4yr9HA%B0F#RjXiipOaU0nQrxG{o1x>*>Uc!qzCf4tqWm0+T)sx4z_BPF2|B2@~OvPVziA7Y-_npjI}W@uok5K_caOiaL2QZU6D`P?=p%1w<F21N{nHW4XI%Oro7PkW&W4HY-jssbP>qpcb{XS*2L9ZW?Sm_XDRmc=7RQWGNo3v|D?GHJCbMWaJRnJ}0nBDuPjLnRp0%m~IUMJAadi|}AH5`6u*;h1Er<}^tPY?_8JRAnV8PV4^_<|QR(>C{^`NWL}GDsRJbi~m;YKbvm-IOVLAPppzLOv45Cg9pwJ#nmU7619HgY9lhAcfNU}V@aoV(uxbRYGOZGFnw%Np-DnC(7qQ>>~}-C$@8<KY>>98O|cp*SP3Pl*qLcG(QKP@S1n?o1k_<$6Jk}g4V0y|7S!3OD+rRz5AkiArm6)*L4QtAfNCm@BV@jQJ8uaVY|teTk}|O@5jM+MR%+V&cFJXJEs<>&+Qmt$L2V7S8wxhnn=z#!n5{5Xtwh*17S$He'
        b'Mzuv%w$f8tO@m^Iu~my!#v@WjwTYI-+SRa?vZPxpV{2rMl(x39Tm3b3CPrn23-s+Q*YDhoRgJZ@!3+9dr-dehgwS8#ZW{V>za3nXX&H+peJb^M3rjVG(pn-JMK$ZU^zS<A8v457txE>2vsTO~)k3HnFk2N=hM5*kts!mn*5=fd1lgu0A}nb&B^Z&EWU*Uqi%^LbB`qNX0Zk|B*R$>CFN}swnUnR}<4F-wUrlu*X2mijXvvhQG2@@hixftDX!_9{Y52^=5rUs~_R1=VnpRDXsx-^TELgR*lVWU5imj<C*n-n+3T;^1RtmuqscG+St%+)H%iA&H6kGhq5~Crd11Ft-@0GqS;?z;AO$$WQE_OTpyOU8_A%ZD7T`Uy866AswTDCvsUN9l1G8T&)Ox9+NiZ45hOrtYxgsf{BD6Z{<xLbFA-f>2ge$I;YXG1{;WYqbQ!xaR<R3b69#1K$MFgaxzKKA5A4=qxgSwhrmHlobb%s+0|O_`%vEErO<S~6)hE^*4?pM7wBx`eeQB@z;$GAy!M<#uf)u*+r)fFfXp3ns$MW@ySN(nOHVO(seWDF~!n<lAtFrKE~G8cXW)gEA8yMz_>=Cb3XP&ysWz{NVm-(sfc-y>4UcuB9k6nAt*zZS~zu5Pv<_#^o5^(^n+KeD1oUX~damP^4)<iK3K?V*e9dHI0Ol$*jz?OpQjVm9b-MVxn4D%G)#Xj%BosVKzTZ=1f~g){6ye1y{e-cHT*wX|lExYT6qWvNjaoo-WgBg4j)}D`1-{t6BotwF_yq8!0W4R@*|0SW?)U&7x~Y(w1bkf}Px>YyW!cDP>tAp_@n>PkW?eDJXrvWAClmwks`8?xi|%(+#MH*Id3YUM8B>NZh(qgjoRuhFZT);1`d7o$)l=!z9M*HWVnJ4N6j&MS@aMXo}X!0jLyGUj65ZkrtBLnvE=4QBon8VGNPob+lxvNRmy9XsbrsCiDZWDo1x2EX<RB+czblD5Acl()x!LY~x5e60MD@i*3!*Kr;rmX4uArzjo*K`t!>ARm)0iM4MGi$Wlk%cD}#!$D^YZ)gkmws)!(_e%m+qFUJ{)Xi9vvDyi{fk@n#eW{W9*p5?T*LYi!el*KAD4I<h#3^YnvQn9~1T^RY!O)N?Fb+JP#%B{Z67Fs)-y5{z02$u7+rlo|kss0!C@i+F>*p=s8#fGM!tw|E|-ebaSp+!vJUD^_!y2zR$'
        b'i7}aF34K4uohFhnjVviH?!iU{BT4tySZgGsWWz~hN^Fsf8qp&WmapcQ)_DtHfXrn_?&>C4J|gH*MT!-+*(#wl*kd%ZQC7vYZMIFSD%vQvutvOB64OYOAwd13K(ExGVic)r&9a$=ZG?;p*ebP5+B90L8){I@16yHh4o7OVdpWU6UUy9>Eu{T**xI~qRT$e*sEw(X(OM%L8%dJUQum$LIj`CKFBzuMior8dQA$NjnWx&<5fW@_*wJmQVKG!~7>uF?F%bn3Us?ZSpnhWzKe=5}Y;7T4b$6N7gu*hkizTB?zhCv{@f2T&O)`y9OeDpq+AIFMwaaxjD9~$jvdAfEV%XLhnidN@v<3P@6BI>|8Q1V0>4@^}(PqVyBM8v_{O>d+gsYnADWWl?*EcFHa@U*6=_Ec&?Y?{3iYyXW<GKkk8%88zXw18v`^(K64Qm@lHrg#<tqK`Nrp-lSUu@-@Vp`j3HZ3O9Y?{ev#FWr8N35ZeB1V*toumDSN-?8Y(MC&Hvjm7L36+xxETcr0gsMJZ9r?nUm7*Z`vOlY!6RHQDDJUqdM$vut@4we=UJ8mOr3pV9&cd%s;F2h!3W@Q}u9fWZhRL-tP?IE;DIfE-!V=m|u~3Fo(%LnX^4$mLbW8s;kDbsY(oCjGOHphPdagx7c<C!No>y*LV{IDP)Ru(Q&0|_CZ5qY2q)Kchw80?Skl4j+SgA`Ul(Z0($DP6`wgJu4_ni@HO|gxLOqz;Q7Nb<mMm9Iornhz0nMOiHilY2js`}Xv#>eQ`3SX%MNiadSqKQpLiyDg?RSC3Ip}woSqSipM`0KPrC;cvd)3h?A*8W<nfNlR>y0L3QR+CW8u|<sqzjrUonrLWfVl<GO5sXHP$seV3*)6x{xfgro;>9w-sFOE~-#S>Qw{6-ONTAZ1$r@&@d~l}a#3-1J%d<(U5Z~{*tV9|%VPhM3+(q=cy6dK*N`q`gr6DwiD>Ab4=au5xH<P8KV`!u!Xt7agFMG8-?qg`!)2H8+xf(VxNwzl9yzR^M=93#tsxd)NI^3fr-P;u*Zg8qZ(OG1spB-Ke(vgP7$uMB)+OAu>v`JgAk43uq-g(xDqNuSXShwk}Yi~O32GO!(6lyk#3PETnABi0eDdp}Lp-NAS*!C*fP-#lmRjii6(^)Mt(HNk#rb;O!v57TmHmqXC+Z2{GZIe`KMBX;JT8(U4gtcfk(>5s7Xf&3SL}hB('
        b'k}|MaY@;F}XsagG6qc(6qGF7alGM$l*)b8dB5jIO7D{R(G@3DDO(+yuGe)6^rj#VK!8~+WjZ95pm9UbwHYm2U6g806%4%$FAfZ~e#WGtqpjH)%%4W1}B?^S0k|LJYEwommsIgRRnvF)Si4Bcy6=M);Ef(8Fej2)MQKGeN76^(lY;CsMD;0#4h>9(gDBEpGU^Z&Zmed<0RI@gcY>G`~vKftyqD5>{Y&I;hZEFnMP}YsMDvHIlZEYDX8)7lEqSI`VWs(M>(Q47KRLHX;+LAPuDN30nY?`3;T+<_FScJ+Li&B#+3Nf`TRy9^DY%69YF{?2pv2C_1R8dCS##yXtNQkVXR@+c$wiL2L)is-JYi!soF<BWbVp*2jgq9SvWh+9M&|1Y});8FrsH<45nXN#ZV;e=WwVExpVwj>sDAHuJD<~+IY?8LsvYA6HlCs&eDMhSCtR*(Kt+83CsSMI(ZJClZ*_MThB8^oh+QqDDHmw^{nl)sxXf;O0K%q2cNt<nrL}0XJwzervWUOsi+Kg7jwxcN6D3fimCXJ%mW^GoOGgD%%jg(YlMW$lO6r?i6Gi2HtRx~x5q?1OnR$S&Zg_A6nqNujX7>c%5(o<rFP$?xg+Kp(nFw%r-DGeJK%_CsQ%+gjiHjHVIiK2ruVrC|)(Ms8gHf?JP!&5URsk0fHnYJk-QerF>shKg0Y-<^UC?TdLwTi^1#9Lx2)wX1m+JR1tc8u1sTPD#)%{7xrv}rXdsYXS%CZe${ve>Cip@x)MEGCpnOl_@}tR&iOHWh10tgVDhNkauvm03*LCZy7lXwYcXk)sBx4N;*?l1ZW?1V)o(CcSP-W)VvTv5<jTYZThCirFHDF;$HfO*BwbBt;a)YE6itw$m-CHr8ZjK$IDkHc=x`Ceg82Z6$?JmQYpWbgMLrDYTiABE*QyS`8yeQ%Wr<sL5;*RyC|vERsQNXwq6qnU={=tVzA=ahRyW6qQCyQzY3Wge{pSwLnzTDx(%@u}P*wN`osKAYmxj%37t04UCaeW;EEzl1e1BY;1*+Q6-upWfc&`62^^;mPE-m%td6`l$I?8Ljht*7D!0|#gQeAESf`Uh|;JGVrGchre(3LTUgc%ZHn3=)lHH`wx-0h5~B)8(lb`rD`K{#4Ov=&nY2=whN7${)iT>^H4-+>6q{|eMq3SHDVr-(GP7l}64|nvG?v&ZHMCkRM#f|+DzwvRipZHt'
        b'6dKUjk(h02+Ywc=q$?Y2iyF043ao64QLJohQz|6d+a@hd4KhkGnM7jAg9)UxWYkQJMyM*WYAv=lD6ti?RYtN@Y#N9$Q6xxKEQO<Lg&MYNGSgMFC{`v#k+zc9rm;4SvQuWzvlSFt5uuVcHjRS88fB?1lUmF(LlDiBOKqbFSX)G8A*hon7B-A*YNKs{qcJ9|Y^|Es7KYWf)K)`Om@SP$YGqc+5;C!kO)M)iwye}<V#cVGOwwA>twj|}Wm4K3D%gdvHl;PCthQ|fG9uc6vNo|%7SW<ADm6x|Cfb>_sj`hjGL2hWZEa1XWfItnY87oEvMs5tHYHmTOIa$mDs2#Lme?(Zu!`8DD8`dXSw^9<($=6cvuzYbqNXMb6{Ol*D{U=IO9+a_R@rS9%C^<BCTS~SBUup{nMP$Ml5I4tQ&1Z<6Kd8Y7Oi7h4B1MwP@@vtZHhL{X%%d?i&iUYjgx7xO|^}-jf-jxtYbzssI;=RVN4aaqf=@chAC~N)vCo~YLYg_#>kd4T3}|y8fZ#X%@vDmlwuM!rZC${7_?Eg#ac0~MHX3XCaoo6F}A}qG!`RCin3xhrDGAaSvHF^8f;-TvSV5`GKkGBOthGy)KQ~BjT=VB$*V!6%2>2gP*JqXO+s53+eNW$jYSr$R@jYfYLjY;+ho|N){;mqwu@M-R%R$x)M&JrtX4MKja3^~H3_05vSn&DBpD{Hl-o!OtZY@Jw%cemjf-k1suE2_wHDT<S}HVcjf-fjWU>@#Hj8MZMS{kP#j8Y?OoqnEYHda}V-&WeiiC)Qm|{#djHQ!oY-vkkm=vQag>AC6Yzhk4s$#Y^WlJ{NF%)cAsM3mUA+*GrMyz9H7}%|bD>lZ~EmeZ3qgy6vtt<>$ELO~`HDhSnG^DmFWlXAUOqOIqKpC`cHkipOW@IpwNg^>?ilU5Cgi9$Ylu&I(hE$eGm@I7tsw*1FtdwPz*wku-(MW3+sxfHVnG~B65t*!G5jAOJP%=cCjcO?+Gepg0Eeka^nzkxyP{AlPh?cR4wg`<hH4<p1k)~0I*%)YuqLwg~5;R(fp`yZ?WJqbEqDGVq0Ayq_vYH~$X|hz6mMIZT)tV+{Hd9*76EcM=#x+GyVzVn)iv<MIHZf}^wUVlfMrg^1*^QZ~!z8VUqe-%iV`C-(RE=qhP}+#1Orc3ei6qF>)|o`5OF@i~(q@sCVMexQnl{xjBN)|`qZ*X5MoqD^'
        b'Hq>G^sM?A&St};eXxnURtZFiBiECtOq+1hVw57B*Dw`!Wp|UopHKJQK%(khLjAD%y7`A0o4HX*EMU6of8*FW3MmA<EL~6#Zv9(dORiZ7F)fP)e*wMB&)l?OV7?TA`jY787v|3<mDKx~g#Uzwq(qfH^R2JB%Ei-M9t&LeR24q^JYf)nxShmrlQ#CUiNopxIL8EILAd;hPirW-wv_-YCXfl}51!HQc)=OG3wXsr2T8a~5(G*y!iYi!BRy2%AEjHO%wJjFKXx5^Qw#JJ_5(`DJ5oj_X2DKESMH3l@MM-GX1kFXYjS;re(T3S95vZ}E#)#TeCdSdMYz2*2*kwdfwOS~)Lt$35s@7X5t)Voq(n#7Y+hZ#gsi~r~W+<@+*tWE7MO7OVGFdH|Sy;lh$XYSBl5HuLMwN|ZZA^`l*r*h2Q$VbRMFN{L#B4@H#WW}_B$W)Lsc5N@6k5!}C}vh-jEJNnWl3qQfVRsrj7utGMJ7p&Q)~+mR;`+|1tM0|td_#kwk?9%O<+xm*%q@_NG(Rz#?Xlv&8e)~O|)w!u{2{wGKyg<Gh0~OXvvK;QwfN&R?|izfhtQ{Hl>o$4T_6IYhu;17z;$3Ol61)O@fSKq}yV#88Twgt46K1C@Uz`$f>Jhwi^{js}*W7wFa@MrDH2%gK8OD1z=WdMz+PZWKBkm6l+l?NQhx&q$HF>v4}}RvWZY>N&?bpHA-qwQZ$;_)}+}@lT6k&j9OVts~IrR&8CYqNkp)jv}LHMm<o)sq=`|o7^rB;l2d53QnOgqqM+MJttOJ9wn~|_W@M5zZ6#!*NNUF07TPGVQ#BQ~jiXq#7^Kyrq$H#vLbkyqY$dZbY|6?jHVq?I*_35A1u|Gr)wZnJK-#jKR@IHD!Ksm;&}?d=G*uOfw$x!tD3)!j8jRa&RtD5+4H~N(ZCgb~%4(8EXrpaLEhUJMi*2aZv21Em$zaCDN{wQ)Z7_<Ytr;;`sx)c~VyL3AQEC#FQ))KKC^Ax0D{3)V+fz2Jn4=P6iDoG+nOGIJ)wLl>VvSp4TE@jQWf&>7w%RRN*0mZ78K|X-C6-N=7E4l=X4*B3n95s0Y9cDevn*R;jR{i%qAD_NXxR+PTLrXJX;rkAvO=OZf{jsHlSQK%*s)eDOt!_EY+D(UjS^@`NwQKBR>h$)p)rjXtwkG2Rcuoz3dL+~OvxpMvI}Tzt(CN`YO7(ejblN!HCWcDwu;fL'
        b'hP9Juv}(q*8)%}Y4T-fjQLLuYn<mJr*wi-E&9bo7m{wS*+LD^oqL`M-3K=bISldyJuvUuJMs1BoErV7fjFDM@rb&fLNJ?3SR>l-67=be?W;1FKwGmn-n`;TJV%uVh)LTWiX0!&_*r?WI&0}FPwusg=nv&9pn<k=2nS{|A41`f)#@aD!6k;_MXr!z~q}U*_tZj`&YEaVJjj>GBHq<t%%Qm!<)W%yDs@M&d%-dwOMvBukSgSHK8MI8+sMx7Bi$f^H7>j94g+*f%B-RwOOJa(Ru~8&sB-u2K+GfE;wH1n^SgdL)v6EXGEk@fWv}%k5kx`AP)+v^gQcalDV{8^Qn--EWY*dwvQK~k@SlGrfV_4fo6*Ea<pf;0Dl}j-bBVy838dGHiwxWnti!CjPvL#}Tv>`AyN@FUL4NZ|zsIdbg#A1lsAw`nXQ#3YeG7%!eXtpS*(Ae0sMN*_{Hj`r5ur{pJQ*209mK3d71eB^vF$k5I*2S3EjG9=st!CCMQwu9>wOKWhVrmvmBr$1JZDVC%Q6SRHD+M-I#S~(jNkppAnYFQOM%0ujX++X!!z9tOWhSV$ii>Mvg$B|~HU^p$nrg<{HqwD1kj#@r(-N5~jZtZ(H8yOU38=DdQLI)rv9(Zbn$lKTn3FPwt+7U}v4m!+AhC_Hq|++2iKHtU4U(dbV@A<Mjf?>%qNymPpernzn3+-~23a#~Z9<leZ3-l4L?~v&Xn@edgs4PKNhCo@8%h|)FwGdnXrzivM4BokD`JB}QHctu+QqcZU;|Nvqfu)lDMF(}B*<t)nq=B4k}5@#Su8UshRK4_v8^SvYiQMqv1HiAi%0=&qQ<mF!ECb2DA|~!RU2bz3qgx)n?|*0){9ZJV;UeVZ5Rcyp$(!$1cZ}l5@0PP(v1m#8c77A$zlf7XwiZbNSc`lkkOWsh^%aF6_afg8VQs{Z49!O(ON1kf>EMO$tEi)O=}vOM$pYl!Ll1wBWYVyn^h*zwzO!CX)Ie1VMsz*7MWzVv|DRQt%;GTHj8T*%54=XO__qDX13Cn)Rdyz5EZ1`6q{)?O{geSFr~DyVQm7irVCWqL@Jvlg&S7FERtHoHjP9qM#iIRZARHOMG#G7QpGh!q_L|}S}3ehl8YFjA_R*>(%UShHq#Vp5n!}Ps8(#%wY1a}BP_6qNQn?gl_Kb@qK#UZkVaNDG^Vsx#-g+!N?R6`jkOHg#U*IkWXOeL'
        b'GLb}UCT+7SfQ(|G#Hnj&%~_JD%tc5=D1@1k%{0Xj5|LQgD1{cpVv;o>YH5wMm5RoK8Ab?=Obp1()=EZU6HsWAGN{`{g0hKaGbl-D)v}bsTL5i~7&f4)O{mFCl?>9+u~{h61x7GQS{oS@nx>Y(P+?5{n9it{mdaL{N(7pLlx>#Lts08ivWzntP?AeqV%Xa<T1XPjXsZP_lx%I2778{>W|1*Q8fi*OhO$-?O_5mAW~8YsvXp_EB2ZDNn8_wvBxoeam}#V$0HVTcAvA%OB(TWIl9*AnX_SVgDrUymqDb1s6&flvl0*z>k%_F!Y>6pqBGIxKrqmlu%3-0Jj7n74+A1nbZH=;RtQw-msIgcQ!DynQfQdGv7K$|`V_39AB+D65Qk6E0re!s@TGDBZP|~6?p_)ipiy~R1)rv|o(FDn4lMPVQBuqs}(W=0kM%cD0iZ%&TP!(GX=VNY&n^84jsx)k3QxrG7u0{_U+oWlTXw*e!Sf*n_U}X@cOrp_cYBq_YP}J42AyG3yi)N;cjZw60Y(%!$ti@*7q^l&csH8N;ti@AXHL_6_Nwr4SHj7yn3ruF3v7(sC5>hJ#uxi?7N(~ikXe>4wi)k`ynMRXRMQs}zV<Qoin2D7dX;wC*O-Qw5qFYAVHjJ2yBH6W-6G)S0wo!!<CM^`!S*=*5O>8V{38IoEYBXCK(W0_7D3GC8ODIb=P^GbLWeF`!t1B58(Wb~^#fw%fYOz|DrrJ%6jHZ%<NikLmQdrcY*=aJFwnmjD6j4QuCef&|qZ%TnQ#PW)NwCof(Ue%zYBrN3ZAGn_6Kxc#Q)t#(GHBantVl@8%QBitiwOdXT2N9olTldI2?}gkX052wl1ZtXDN0f#mcwC6n<k?|ZCNI5Ce%rhqQcEvBvhKFO%f{uEgMY16=I^HqL5^%8AX;T8K%tBD#S%pYLi&lDx|hGv}lcMY81xNqiGhXQi-UMQblak8%s5149y#CV78-1t&3`*OBSu9jk9cEQ9)rqOEqm<VzIWPQ#O#+H5#@E(5Yn8Hpx-8q9bY{iK9|PNiixb6k}S_Q(GHRv6;1#Qx=OUi7L&5T1;yxXqF>rstC4CQEe95Y-4O%#!4p0R>-ZQ+6!vSOJP=-8m$^OY*u8kqRC4$R@Sy@W<`lJZ9<KcXjN>Ymdcg1Z5EBTO-O4JZLw{#39YfIHj8R4Nn$p(#i*^dqZ*?dYeqCBwG~Fn)T0Fq'
        b')v~gJvnbM5Rw!i~6x$><HrleADVm!k!C5R;(XD{0La=JYRT|Zj(W*63tXeE=XfrUTp<8U0R@jiBQB@4ds1$+;A)7Qx#)`vCn?)$4v8_!kTN);9SvIU%X>2AjQKM~*qS`I1M%cn6D+vZwYRVMZO^IVgqAOO#w#8{QVz$~gu-d5EDmKwkLSo8|R*Kb%(YCZ?Fh-KuBWotM60I9sTWXfdw%8j`*dt+0k+rQFEh$nGYBVK<BSt1QEwQbpCYGjTs#3A2nv-NA6G;{#sH0m&Nm?<AkkzG)s<UB1s1Q<ZsMS$g(NbvuHKGl)TG6qiVA!-)F|mphX3dI;Xp0pQv}#R8)N5l}X4GWXEtxW4Qp!xzWfd)Gq%hf9(@Km;N+Kn(YYn4n*la6mji@CvSc=BBqfxChQAx6DO=+0g4M^E6MX{xgvS`-EpsBV>6-BLJg`}n>nJG3cwTo?()LRWTnW8adlV(N~QZ`w(ilb`*ja5=;sMS$o#A2~Uwlrw8Yhtw;$!!+VMy!}3+ZLk5jTX_hNvv%fY-3op6lyHYnxHgdlSb5R&7({)GeuFb7?dqaQ%0sUTNcTv(k(Ph#>AnZBUGC-(Wpd7kt$4OnvEMmiDJ`a6`4eZG?LU*Y^AZV(6-UB5k}b68*LiVs;Raxw8R2RR)#jFHri%UV#tw9h%phU(M2fDW)>46QB5sInFg^&(MoN$H5j#{R?^!F3e?eHtxc7MG+H&XTA+;-$ucMrF|24IV`(jHg{rpMsLI%(YhsEF(5-DotdtriQHxVHfl7-JC6dY%V@SyYD@KiC#WGE)Hlno6MTs<mQzIm#O9iM>D9mBBrpOawk)+EdBx#n$qLLx1YMCZVqKu;0(zGoy!ey0EC7Ww(R3^1DgbkxCDAgNM#k6Z_Hc?tg$~IbPG^S-^8#1hxqYN<8$(f{3$xNyyMV6GCH8L;?W@%}H%4TLY69lqGB@-4gYKo~firQi+wv1V&vZ)m&1jr;3lCh+WX@pX2RtTajkywqI$&(u<X10w<jRaOSZ5uX?6;o+MKs6;aRsbwo#w?p+jBP|sv5h7&l`N82$wM;|)Js@W(P+|zEsdjCtYl+mMHsURLNJ!t*3fMclNK3^CTXH!NknR)Hnf_>5=J#fBT#BaElojeh7C<MlG2-In{5WMkyBYV+B8<Nn<1(SNU3NRm0D366=~SksEW|anYJRavrU59O*N!bR9YxxXqim1l45Ht'
        b'!o;yKQB2aNOv0(Pq?2Klie+U8nuJ!-mRixHY!y~DW@OQ7O=gn~v>J_6Qf!z+VoYtLQfnJjY-%G4S{Pz9&1|$9mO_NVQY4y9N?5TB)gn_WD2NIYGL)8#Qdmu*Xvt(Gnq`V2DP<;7F&c=V*()ZhB-GhsXvEE=CL%}%Hc7O_q?;OLsg{*RBvNP_Q85`43uLvFZM4f}WYo(Bvb8eNVA`o#kt=MGOoWRuStz3rMl@zbZ3dGfWiV7}O-2MUlQRiu2}1;7B`X-R2G$B@nrkYNG9apwipG;hq?v|RnX#;bAre8g8j7VeD6OK}GFxVCq^lINwl!l!Gcbs;whTqGY-~}ZT1tjdVz9unNfEX%MM!BQR9jJ7MoA-VnA<eTMT=}&*xIH<w3z~IhK(CzK!IYK8xd_J5WvwwO#n=kV`R20rliKCOjc7+mfEz2kfUk?Xw@>&GbRf~2+go5ikYTZHZf5kiImeIrbIx2qQuiNOk*X2Qi8NWjf-NeSc;1Uh^WajSZvabXxkY8Nr=j)Iw0C0#;E{|V$qWY7KqX^Ri;*wR9Z=}6vj;`k+UHJ#)Pqm2$Mw>CZf@>7K;>EjjA!URu&r4VznkFM%v0+icH2c8k-GmEVfaUWLYvqQraR)qKyPb#c0~3O|g?fRH?D3(uipkQA-qAiBY8+A(<hwNLGjvMM))y))Z`LGR;94rJ6CVDX~&j8D=#TG{{(NMNn*1sF<XsL`xEZWTht3C74jmO%+KL!fcjgt%58WM#ZK}VYLZqVPwprTWutbCbWsHg<DdEt066^QM9UB*2M<2q+1AD(n$;@n57Cf)S|G|t0k?pZAEPulN8f5Ow`t(TFrt>TAK}JlSzhcY*|q-ZA~*nZ6YLAQd-8TX4++hrc}x_S)z#;8#N^XqzsUx8cHg%vueyj2%18*ZI!V^6&qBh+R<woiY-jmlWc5l8pf!aV-#&E8x<v}&8)4nTV!pSDQiJw(Y7fqO_W$Hrc-H}Hb|pVY*`Xh784|_Xq!>0LW%;lsV%IfiLo$ROr%IPNhTp9NlCUujfpjkhO;v=VpC9>EW<{WGYv4K8xcb$kU?nBnoAbgsMKs#8l=-KRg&8zn;Ig<vQ})=hD<4qiY1!~TAK|mwj?sO32akp*-BcA8(^r7g4!z@NVdtWZDKaDTESZtwk>GXQMNWHwHh`nXt0*ptjfbnB@-<cNNf;nK$;m8iLn-qqN#0^g)nA~Hq23k'
        b'*3#Qzfi}@b+KU>dYZ}c(4Os<BQ86hqNo5+AnrV=>n`%@>MwHD%GMY%Hi7A$ih$awN49O#HilD5_%F0R+tP)1hDMCb<Lc>F2GGQhoNV7CyvuUK%W@=2bjk8KJV?nW4NYg=)vXM;Gl^QjqMoF<#D6y8Agcd3$MWmKlDl!O^GGh^lrimy_iVTWqV3usML6T_`N=YRch}LG*YBr+DqhxJKr6w|MipB(zh|DP2jHyDiQZZ!IRTX9mV`XiHY!qfz%&oMIwyZT7Oje*)#chhkK}OVTO)DD4h)TA^Yf%=Wv}%xzVKh;!m@OvJCTyjfDyE{EK_W$pq9bEqtT2?yMG2;YNog8NiKV7k)ReJP8zrTb#U!vsEYl2{iwL5al2nx>z_vC@XlrCimVu<wkro>;V=^$&O<-6>2?`?35;2TS1hJNqB%35fgo=w4SkO|+lGZ{dY_gLAP+2W)8%8lvP=N~*EwETqZ6d&6fU=~cOdw>@unAGAO(a%XWN8LsNNEa~iX{X_lQfBwA{vB{Ry55bn=MJTiyD?eSVg2QHkKsXv_-RFFi}h)nI_scQCmjaSq)k(sI_9oQ*NA@s}jtnD8{QGQME{>(koV$V3D%chQ(|Ztx7gaYPO?PV`D{QRGNWAb9U=FDUGPuND^ve6sC|?Y?c%oP|T*yCA9=<v9wXOv5ZwDt6^JIt7xr}DO&|L)rQ3|wAfZtW(6`fidz)f6>OBPky}Yp))r)%!i}V+)Kc1&tlEu*R?<ym*a5XkTSco4YF5Rp3fhpCwF_uXhSh5}GgDT@DutGoz*bh+mfG7E+BBL>Xl#R8P-LWJsHsSeGZu=hTSnEaYN{hf(qc6-n^S2eZ4oPETNIYDRj@WCnN@9UrqgOMwlS@=T4a=#3XqEsSrD;mts2{GMXiW3Q7LR&7_7>~QCYHuHkK<YNkkS6NhY>45oHFEj7&0^ETTamrlQnQ6C{zcnwwHWg0M1_qgbLWZ3c}=rbycwQl`{xf{l%pl`Jxivr$IPYe`DRvn*6a5viFqGE!+2mTFcpSd&<_WU$SG!!m7=hS3(2R2v&)(#foqDvCEXbk#DFV@(E@Xl-I7#?fuFQ%Y<_8dgNng&NedTN!CVBWlG;HBw47GNTzFvt^WosMaY~V#!j46vZlL%QTddh?NYCCNND+5C9=1L|Yohu^K2?*)}DkCaP+aVzX&uNwGm&4O?c^+hTyy%&kR=w$W9P)njBL'
        b'%50?81z|>(+O`_AD>76Wt21S0rUh&=n+=sVn*_FzRj>`J7SdZ4v^FGLA+V!rs*Ry7g*Fu%Nj4E{M#D6#X(_b@Ha3N*+Nc(>lG#kHOa*O%8B$|pm6|FvifUsS47IdXwu@rRHi|PgDz>X+)@WG+RE>&FW|mU2Q%yw?WTwQ)Sb{Tq*0stYwxlhTBWP^~(`dF;DT-<sOkzkN!3Nq4TQZrbj8xK1HZ?6qjU}Zqr8S6=M#Ym!A`06Hv8cjoO^PUH!31nX(MYSyxT2DVZ3{6nArmANrZR{jV=<*Pv1JWKv}z5Qk&PP`lD5SfD`r-hTUL#-mJM4Ptwd-wl1pkT+9@rPmdP6sjiQTTO>1gxD6OcCsV$34)wL0^X{J$FM$sm=qit+#YO83iu~k^MLdaOL5fr8wu^LMj)v#@9WtkR9i%i6nQD~}Z3NW-)NQR2jEwGx}nWE7aZ7q@+W@$@gic4U%0jy9~q^%_smW>&fOG#s8Hc2d&#HC|sNQ!}4S^!!Up;}a-3WAx|Cc$i?*(TLi$r}noY>;IQwn?xgC6u&k(nd^X8nG79tZK}&HdvKKB#==XGLVqjA{5%#ty%AF$kt5DB+A8$LL|x|Ls3z-X+mV$NLglPNR|V}x@s*HltqM*DJDjyrU;}-CYZKNR*NRls~Z(fQo%y28nLpQV@0pZtAU6`iL8NCvXfY`VY0SSOqm&KP|VS-jck^tYC_g6CQ-bY<ZY{Dwp3e1q^oF3n8NPe8)-ES&TOn`O_q{sp;TikGSo&5w8BjknGJx&wpk@0C9$!RU*oz(A&n_AO*2t%i)**ve0ZyAENV1bjVYwt3v7#O*_E{<6w1z-(P+tH(<-n<7NcuPQAOR`AC+<~6=XIwf=wGxXw+?jWfqGtjbS!YhKaHi(IreGw3ul!Ln%Z7u*S?-s3a>UlA&hO+GayqGb+s~TMEg8Dw0cJ)wVLW%|?@BNthN}MwD!ASlO(xva>B^Fe_#yu+vxtR@$kG+bNq!Y%69NEt_Tv86>vZSgDANP?452#8HyU8Z^X$WXv&XDQQWun<h=Dwl+&CSc^0gN=axE(X|;A#Wa>73XugFWY}glt5|KUP;6$_kkpD(YRYD9Ow5ZE31d-`&6TmWY&B+tvu!L>R>rN2w4#A%+HBKgRx3smZDUxiVkwkJ)uh>|3e83_wj)NxqggRhQw23L0?D)(swFikEiARQt2SavU=*g(Vok8kv}~g>'
        b'W@gc%)+Dr<jVxM-tSw5JO+_}M$!V0LnMN^|W=O*+Ol=!Rj2cp6*{!ig+Duy{R4k2SX3ZNcK@^!{(H3Hq%`Gud)UhPeB$f+IG+4;PLSV>7mTe}@lFV5}N=(%fYa15ZVi>YhTBbswOAye=v9*ZWh-?zJt)iPmwyL9QCdyj^Own6rr5RdMu-Ua(EZJK|tQIIFNYZVovny?YrX`x%+iHsnXjF)nHdvcuM2jhvtV&T!Fsy49Rs~eaMz*D`kwa#*DicLU#LBTV8%(VwrHYdV)>4}mi$#nnP?H!MS!~lrY}kb|OiWT_!x6S+rKUn-MrkW-iCUWy64;OyBLgxv+cKnJO(v5FN=9i6pi;4lOA0ljmeXXK+eBL;)@nA)EhepqXv=M}v}<js*0gFilPHwYEFl|fRBaTBET%D-)I()PY_m;ipjkw)q>?7WBxq8Uk)>-EEQpIOYbBdPD`WCw9T?K4*@+5B)r?UpHc+W-##Rzlq@fKd6DwJ;sj*QbH8NOM+R<c4qSI++)}^vFnTr&LX2jVkr88k6X-!g<5-b&pHDbmswk@(%v8`#DD<QVVLmCrpX4Dj{gH0O>GGqxV8lu!Dt%;UPV8un6Mgw9p8l<MNixx#QL@A}R1u3a)(#lITRVpzMv9@Yj(QF3ROG;8|#<HRk5*8|un^r3*qQfFKO=zVgqiMAU!dlX6GRd)G$z<79lp|YdG9;lES_xtnElAolnxaEu(IR6T6Jscv8Jk2jZ8nsorbNb-2GU_PWssvL3o@jQjT=QaStMzZBNG&vjU!qa7MPlBB{GsCOhz)8vSV1u6cl8b%B7M@X)&nUr7~iZF-=P&OC^Y@DmG@>DrJ?CBnv4-)@ibdOw!RZ1eux`#-fDUnWm;?q_)EuszA}KNn*@M#>Ui1u_Yv;%PB0FnK0H{He@!IQiPdg$SgKenv)<3BOxe5M5P4~X)MuAri~1whM5M%p({leEktc#p|qB>Q&D9W6iBNT6dEOoiZvq|8bpXmm6BwdwUI*5WLPMS!y8IilNhL_g+)<CMuHJZCR1chj4-4cl%g3h%0p3RDM1rRmNli35n5vn7DY)*A|jT;8i`14tZOQ0wl>D8Bx-C^QY;%$CAKQTY-%eKW>%psrAZ~UjL1={lS3_0v=wQgwIL!@q*j)IDMg3^W{}oOjj^dLqEbnNLY7TiCdG}6mNb~LRidU+M#MBQm6~ZH(v+mJF{IXJEtIlE'
        b'MJA1GVv>y(%uG=PQdVOlYBo&MT5L_0%8imXLuy*vNl2Q>lSx>iBBI4nw#8O9$+V<~lNKy$Dj_jjSt@46D@LP5qQxdOVATd9HHbBhi!qrEqT6JwYOE62R?3k>Y8o~yYS@WInIs!Y42V-LqT4NLwXGCQCdoDksM6G?X^~`WGc1!E6v$wk7&Vlj#j$LZtc^vbAd?15HBqr@Ev-#4u{PAwT4v2uwo5XTW<x?+q-3O&(w15=qg0x#rHv4?Vl<U3%&eP6BSxguCZwS(MomdcwuG{5l#wK{l%&lYQ6(CU6_JxrX|OVBk&?tJOBPBcB8?kKYAA+jiAhSa6b%_<XduauWrCWGCXzuJ5@=bZ%Sw@w)>w?R$t<ZUiL*$8*^?s_B*?L(#U)88Aw~dFhM3j@ij!kjF>NyxnUvWuM4HrVYF3SEOGeDGT9HKtl$b3@U~3Wuh7F0EAz5V7YD+W-Nn=a_nlU9C8(A|MNmVA3M3x$Cq=`jLqQzo1DB30jrj0{ELk7{TYROhfA{etVO&G!?Xi_m~$dqW<+E`dbm?&+OWX&-EO%k*aB}UC93o{s`f-+)CD9VJ?8f=qoNl9&tY;2~4)(vbKsj()^i6lZHBP2^SN*1J+M8yG;Qp;x4ltN`mp{7ZYX@L}tLq$bWV-aXXYH2Xaf=L;YiAqScA~7J)C5>5OvQb8?XvT|WOr}t<XtOY;6InE<QcRi|nUWflM#@5KCet=HF<1#CEu@kxlP20KZ8VxRY}OLMn>M0_B|{@)L1<~TY?6f`jbz$mOJOS|C5kAGrZPy4vSUSxHi402M#i9mun}S?qN0q!r7g0yN{EeBOKAyg%Er@3O#+)!Hp?~&Qc@IXvqq_*GC<5Cg9#f&83eI1V%{!|^tmCZih(vYMWm%Mv|`dE!!pY;GGY|AQHa)L##19ynv+TbV3O39LX@f*Nh3{0+L?`zRNAzOB*-nKj7mnPDU4}pu|&jH5>XWs7}1(2HZ`*fps3O_B3UUIq?RcNp+uu5G|NjOV2r54NYNFMO%#=>OJ<c6NQowCVzx9Gu~M022DXYdC~X=uDNI#}w$Z6HV3}h^)hQ{c(<0HRjYc+6lrdWjr5dYgW16d*R9Lnm#gK?J4NWk{hBFx?sMZj*7SUqZq9jDjNT^8!%mU1$Od+W@8LXOQk+Wr{!rBUGw91ynWeBO2kd%PYVSq?Ul8Ays1(~A~iZKR}X3P~WF%xSxl*>sn'
        b'N(2dMSyXFfHrSIup^{Mynq;VoRAjSItr&>410j{P&8a!cqO>I}He}hbp-_xznWoH!6hzu$nnP1jnrTIn$`zv4tb`SWvW+zxG_10bEJ{Yq&=^S*QKp$DHkl2g8if#=WJ#p5S|y?(q=RNuXqrY)YZel~$i8*1B{e9vHiU{z8i=ug84^-O7^0HUQMQes+A57yK@u2^7}^S95t3+W8LBlwCdykVt%bEV8p_zVWRPT{A&rAHQIaJIBWzMyHqk;>iK-T)q)R~~MA#(3j8sgDN+V>}LqlRjrHYNBwU$bd5shsynih~uOe|zYnG{qAf>AU~w1{JDR7y#<WdTMCsx4z|(5zMslW7@<V<MAULl`zvD6yfY#FS)^(TI(bY#_30B*aE3F$`>)ipFF~v8-A)HZ6l-vQa@Pw33mT5Q>#ZnrSSgWQ^KdYK&@Os3gi`M6+5nvo%Q;iKL4pn?a<*VSH^|wks7cJ8?FOO_`z%7>sSDvl3ZEgxM->bCF9?iZ!fJS)!K7wU}yaJ?*vAMp{g2OD!#mF`}&|X<17$*|jlaZLEZv%27j66D735$R=iH$dXMFBSK}E(WNak+YF7S%|;nY$r>$#X&Y@e)NEC<mXv0svm$0gQCe6{F%}IeiwOp;n%3D&m0=@OGyzFQnI=lfwlzs&q_ri9G|fST$!%<68M8{!8&wq5OK8DZs|>?iS#2`QO+k}tY@)LxDAXE^L8Xad+cX6+04*XdOomow(iNGhn60F3uv7)HDO+u;A+;2nHDtt+Xl6}hn`V`xZI!jPA+XwO8HH<FEs~<ire<veDoHgHG*&iEZM0RRYPDi9p_R5%C5jYmOJ-`@LYpiW#TrPqtuj;;mQvSuGKSRJWU)eGY|Tk6l#41Y5u{d%X(B15riNm&(rOkon5F<~M4Dx>Q#8qmico1Rvu2xWGNzj<#)#S~+8P8R#cCR8wPO{wM9h;iRuUwvg|#bb5@{yVR@758RA8}?X3CVyZHUz&Q7s0vP^PhIO+?Klh_sg2+fiyOV^GMGS}Kw-mStgDOxhG>N-b5Hs7qvKs3OZ&QnZ3ZuxivPZDpD^MO!5;nk>}wxGOT6lA-|9Wl^eRZCh;(Wd&-;)mtp4YcP#aX;N0j7L)|Zqgpg2HIj^^)lIa)V=U7#i)|_k1hj<)Dhnw|Qe-x^l8Pja63s?7*tIP((6SbmGFdSVgDT5NnWdvx)+#blMuikMQzThU5o}s%'
        b'wzO1Yii<R{rbRPapvyK!#+D5fN?0Y7Q4*MqqKME#GA3g!4Va3J1ZpNiNg0~RM8UO-Vws~R%`uRh8LY}$uxLq&T2^eVWoD+;lPzl!qXf25Ety*i8e1`_D`rF(mRlv3#bYqCO_FHTR>r1;RK!@(l4&L(NZV1VOqxZRF}1X13s@4ZfMiiFmAKCB(v%gJT5T;Y5h#{4HH~djShZ#}vI;9DCIrb9Z4%RIq=MBN){`nrB9t+kTLM8P8dGedn3h{?YRf}th>@siWhtg>NTX^(mQa$D3Ixhx%+jSA8x+kNHj2?Ejc8>;$k|O+#kSO28*HYc3fQ2lF-u0P7BrNM)L7P*Y^I}9R+*F&G>X<GrWDx~X2ztgwF^aRq{eBG#6=o4M6+nt(HLaRn_q3WHnD0gQEH5BqBLmMipJ4Fw3sm@X-SxkYie48%#&#{OH3;<MiUtztw|aTn$fZr5{RHNv8^F(3AT#OG+2a4sL+(nCbLME(Tc=TwHVt;V{M42*sW}BMOKR1i$;@XYg;6nYAnjdrG{*%TS!f7H6~D2&9s|kF-WsavKGW^Nve!irbVq7v{O}M6|!n2k|c^Uw!%!KGO?ReWi~33%mr<<n_+8e#*o#FniaI0S}c`PY)P1#Y$nz!qgsuv8)HVZ4W_edLs+#NZ51Gz3q}TOW?Is0n_7*6)gv{N7{*IRGi_{YlD5XyEonxP8b~s<X;#vWYK^uO)<#(|Ye|-2lxQtfZH-`~Y-?Dyq5`3s4Ye9g8&O&{P&7zNptVLcZ5lS!i)zL;6gE+fO_V4!)iYyOgw=$}MO7BIHpt3smMc_5vna||*%c<KHj2iyOstwQg<&nWqf;2H6xmIhifIJ}F-@tBwQY>F+M2Mfu}T@MGYM@qwvC!%GHYoxMNw$cvSij_On{0iDzzA<#<jC4u&uJND@|C{T1t&kiD1nv&@(Bu8lzHUSgj_-XsjC18%83NTP1BQsw!bX5VD$8n`$;mi$z&tQKKY{Op{X9O}3V6G7`~kirZ~Q3Mj(1keb%DW>y-utQDE1q$Dv-k)uUut8I%^RyB<VN(H47m81cxP$>#TYHcN=*4Wn3wXj90Ev(iS(Y3KQrpY!XY%y3AP*jQ-idmI0q$rqUZ5EQ-8nJ3@6r*BTlABfvVzrGXhEbzwl$hAmjK#GZSqeoeQ%Ox2QE1d!O2MRMODN3NvRc@zXpI;x5v*9zswPzumNq16F<UA|B-0Aa'
        b'X&Y@#w$WC_M%ctvqiV&hVOwhzqT5-vQxsM<NNOnAks4*SX*R~KR5DDeVzvs#)mtSaWh$7|C<@yZipo$#T9(SeEGrFbHdZ#QHddxKwV6b=6i}k0X_hQ#W~NGQMYS5mC1Q<iT1`Zl3l>DFEu@1{u||n22CEvWHZ*HdwHhK!XwkK8inU^88m&S}4GP(bY{@ld)w62Mqh$@0VOff8Lu^$T(T!>gZIfFOX_PjjTBbD$VzV^0VyT)-7^JewBUBcdEvqt^izKYlF(6HoWZM-aS||!l8Jd*BlmxO<B^6_8jjT~5jT(`)449x=jiRLkQfe@ggA!#?qiEVF)s1K<sgV(FQ9@cmO>9wY(_0a(1*F?WincWxwl$5kR<;c@8jVQ?R**8bHp!D}HVqV&WXZB?8cmQ*g0{)DWg?A`nP@d^XvLDrYZV5pVu~`GP*IS!BUr3sVlyoziV{tr*sN_>kj)fXsG+8-QMR<xQdMJOCa^<h+R<vQWDSs81eUQ@+exTmS%yL+X_RJ}Vi=T&*08iICWuKS)NLl(Q%FqOjLREQXf+#T(z2SPObwbOr7YW7EtI8}#!75SnTXg>*(sW`O$`+Wr6{zmiy}idg0@Hj6G2Q8#HA|)iqb6rw1_1uN~#e}Gf7M=G@^<sOJgQ9Y=&W_5v4OVNwr0_7TYM<EZb00T2YL#t+rJoTTt57vskFg7%MhXFttX&qGro9(@QfOYe3qgOtP_}!JAVv3fPFOYczvqm5gnvqMKEQD$8RC)>CG%i&HXHXxW*CiZX^;wku|%R?<mEYR1^ul5Hl<Z5GtFQHt9#l4EKyOchkpv9eZ6Q8g%O8$^v|Wd_8lVy2BYFievrq@-HeO*Ac*Ya1I;YGm3(ZAp<4tZ0&JYcmv7&0?(^HU%0HHkJz;HKv5Is;r7^sbvgMQr0U>(Y7^4#h{qU3W&ohZ6uo8CfN<KW@|_+NujAsWno)t6C`RY5vv<U(YB&CfYDf)s>P}`7}~NH(W(PUvKq;)8wqWzP|DS^SW$&Bu~~{{t&L1GWU{JCrc7CEYf)B7H5*$N$yI4IiBbm9OJp|743=q|O=Q`!Fw|N$L?*LhnUf=9X0nk|l36tvpqiT|+EX;M1lFkxlO?TUn`qlfnVKxInXMF>kgU-urL3(nl*Y0#sLfcVO*Np9t*nirD{UIIK?*br5tAg6CQ@3}v}9`rrYV?|HLGong-p_$R94zF5TcT8GR3h?'
        b'EGb%yCZyR+*wbnyv8u656sF9U3Z`kM)Jah+*4ryE#TaVEZLkzEs8%)w2GpfnQd>ycrolFnTSBJETOw?$Xw4~_*``&n)vzj?8I;+S%VA4mtzxTbRT~D$sLiVdtVu0N8nQ_$!)=9IRW_(w3ffUNq^Y$+Y@uwUT9q~_hSa5&+Nfr%DuXiE6|yU0TQzE?$*{3Z#f=+OYi!F{t*u2GjB2AZD{ZkYi8jhwHcM*6RV+m|iXs&?Wl1JPNM%utt7_P0G+5OJsVXK`$+j(^4Qo<bHBnf`gG8HaL~R<HZ6nUMjZz6p(iDu4v@Ib@u*g$0DWcG5+P2G6ESl8D$tIL$)~2R1&`LCAF{x=Gw6LwMmc(r+*$o!bTMV(GEUlv$sI602(h8Gn8phQV7D`w)M9Euhh)rzTSXNfnNi>>7m6p;=O_o?~O_bDatf-o1wv36QY=w-AY^EY18*1A`G-*Y(qSR|fv|_QbMWr^<CYvfTV<y`b8(`R}3uL0UfM{iHWn@@ZNir6(7MjS06_`<$Wh|LY(pi}jMOcd^sfeT!XoWPSr8Lx&D5;T&h_bUa7`0I{EM*ETra*%QnT#0B(`Ay4t2DA|ShTf;64YXm1(u*I1e-M^rd4Q|mI-4NGSr%)L@bn+Ef|@gO%}z9)kRjcn%dT7wwA1#h{&*1NwT(RijkG6jcZvmM#)w*YGp>-SgSKwW+7>%Hf^gRD5*B8+AWAA+R&RNXxPSLGip(r3d~?zOlsCx!m`xNu`MNSm4$7ot8Hsm8aAe6fJ&nl$VS@LM%9gI)LKlyt+r|jV-<rTY}iX1B4aj|R;`+bRx>hNHp;<@$xM``QMM}$BQijvD+<}Rt3jHhYGYW|HJV~owkf5BTAJCB2#U)p%SyySl*&m(n>B)&jZ$h+W)h^Nl3OT=k*SGgi!)nNro~aM8&Qp_i(?r?(Un_OrIiN7m}xYyk%?xlnXO301#4iNQI;u{No}=_8H*|`QyXO48k1U938;!TnWGxfw3e~6O`4lbtQw;*$*UU42ByTRwKHhgLYgf`l1SLmn5ngmVJw<8wuvm3!kQ^7MzN71!kVPDBw3S77B(@WD+yTC7-?a#P@@}aP+|?Fw3=dsGg79g)dfkSQp^}8X(0<nqGpOzrZ&PUp(&b5Nswkml}1vPnUQ8_!h<!5G-!y^C=!g5W@?mECS@jQW=*tF5+X)yQCNyZjb%`qFtSlnnwh2+VT`33)Y%ml'
        b'*(oq>DKN%m79mLr1{);FwJfzL%}mg3WQ{>H4PqKf%*G9@YAjTV7_1~LNkF4UrZx*E)YL|zXqqLG3{ygbX(?&4R9MN7qfD|(QEZzD8W5z}BMpL0B8`P2Qd35flTvC;Nl1jlC?Lf$%F>oI86-xaOF<}@l8Z@|H7JE5kQ$kkC6p3sOJXr48l!0<kt0G;jf*oXWYC!mXo|@(k`!c#0!%X|grLZTP?F6fF}5j$n-+?V7PM<%+D!$F!6ha(SrXF}(l%LH18OxhNhv1QMywSw(>B1(8qo~2%Gkw;C^mwF1(~yLlGItElx?P_MvY9N8a1M6YB42DtZZs5lT!>}L@<)t)+G@|6_A>W#u_4{7J|m8vSo=F(n?4{7SfYUz>8%oY*}rxR>;~kt1KuoOv75rl7^<jwH0b+nTrxg%~Z+>Ws)R`Z6c9orjrKNnQXyi+eVhGR@QAc%0aZ#MJU#>M2$s)$(q#GHj`G7Ova@WQ!!Xpt%#v5R6<zIEM`$`MOmb^D`f`4irA|w1j#jRSe9*Bg$ZU>wXi0tjWZT2S`%U<t+q;A5H^UgYihRAt!YHerLwjru(hJr3o)|GDNRiYZIx_jYc|46w1!nR32Mu1rrT{OfoOyVOKr56n*^ImTG6W`X0=ONv7*d|NXZS2sEbh`q->_Ku~d+0G;JnQ1(c#uAx&*i%|y1gQ$<z{Eu`CFCevo7EW(<BDo|5uVWeoXlUo?3Y*|EQqT1E6u#q*aMVX@6q)A&PYfXhH$!t+<i%5-ITF8u|*=Ca>86lY3MrhkwTDBQP)NPrwMYWcgz^Ig1qKuf?Hf+*U1cuF&WhNLlV+M$oWYAF&RJKJFqF9iuQ4pHMiYO2@vrTF$(@K(Tt&K&RV%CgVGD|V2*)6F}Q%K55m}uHGh!~O>RThCVn=>SAmTc5y)<gupbF@k*OID#mu%%-|N>Lc2F^X)1Em5On)fF_-rlTxMG-77atfo>%lAAWsHc2C5Ln=)yk&4Zfidfbylw)F)NtT$hQB+iz%Q3MPG|U?&*t0Daq%>rt)@d1{Xe^ou4I@M>QpqexX0%kMhFKAzku?#GF-nT0lxd`d%PgBBl$g;ODm5Y~+Z0ArrW9hzW@8pN(}Ex~6_S%mM7{0N2_~9S1lo;_6c!59YXusDjijP2jYMiKC~73lK{7>T8#L5`A%u}kl^a5_AhiUVsY-~<Ha01uiKvaSvPP0xFkv=SMP)&Z!6qe1'
        b'B}rCL+CofbG}Oq&1|r!?m@<T>O`{VSnz3yWV8)YdnW!nGq}ZgSkR>!qRUnwFM$sDDje;hdTS_WMw9?x(B8EkY16I{7B9toDl_M3223AW-YX%}^Hs<8ojY+JDu|OIvjcC-SnY5;?ESX8Nn_(>$jWbXv*|S2qs^FRs$%`Z!4G~%^BQ(fJSV^(87~0vhT1!}D(^g9rY*8{6O(RiQ)iDbg*wGjS+L|dX3JGA5vY8f2tXZiGMWM7(QdNsJF&Sw{(FG=$iLz$Fq?p->qDp9HlLIn>(1uMxrXc{*geFN4mJ-$=W=WEi!89!zp-HheX3eQK&80CVkxa2zl!&8f*`$({O)-Sjq?=8ovS>1!X*G?D3L6$p8e=s!p$L>z%B)(*vnveA3pOTAjiSk<qDV1PDjE$WBV?m!%-9W5Q%y}lsWV0vD4?SoWCjY7Wr~rD31H17qhzF#qClfY)Eb!}v?f?4P-v48VzHu3l$w;<OJuVsvRG(FVu=%I%#9^U772=An<+Leh)4-UjWZfCpv7Q9M47TFD<)XkNoLDN(P-Gs5u{*-VJN7ZLYo&gU6G?&F^tF=jS*04G}28o8Dj|{l_eS~3KXR@(`dsav<*g;TN^4<WTu2^5HiwinJmt_>k>0<5T-Vgl3*npC5mMXD@C+w(rY9W5UgsANo1O>3rwwr3J<e6Xeo(g(P*_K8Kn`K1sYQjrHz8d$wrZzGg4_SV@!idMlw-Il1fr(q9R%&QB+WtDI$!?D8UsGnY3ouBFSlMLMYaRO3`AZ(V1<9V%s!W)h!4@XwyWqWQ<b~$PA!O0F+jiNg{-1f^12%SrpPD%%zPoiV7=g5mq5;*)k9yB2k7>CQ^(|CJHFj%_1p^%H`8dWf@_K5s9I&nLuilW}|49d)*ewAhMG)MM<e7kupt9?{I;XQHCs7l(N{MizNj{rewvFNV8I;lBE`lLo71MmW51_q-JTPnhga67B!8TXhNnMMhzg6k~U#Q5|o$%u@X^IY*tc>A&rb_QW>!%n9^yRK}IS@5)uRi7$!v_C}JvO8$wNt4Xsdw_qh1$&z*S15va8$(zTK;h>L90DJ3jQ%3@g6feI{<V-=;OnvzP;SlF{q8*-veHqw&Os@J{CEtL@y4P&pK_CG!1`8KgsiLqM*G%U5LY?7^DR?}^>N*fB5O=SYfiZWViqJ+|!2+=KzG?21mCRL<@(#n$2Y)_nZXh$xoY0IcAlPJbh'
        b'GXW`gb70X^uG@EAbu_lBl&za-FcjIV7;7mFq)oMpRMA6iwT+`@(yH2`shCZLtqGECirC1pMr%P>ZK;^WmNp{9nA*^$*=+!}s<v#bsjC|%no|~K8*H@`G_zpVqbVaTsi`S7ky*BpjLM>rm<-cf8f7i9Wl5}SBWaXcXv}Pkjj4()3O1FN*-fnlWYoh-TNtdxQih`zvrTO*qYBh&*sX<airKcx%4kM~YQ&9LTG36G*wa|6F|jCQu$ED*Hd7liSkhB8$l9@~X|pAinp+mER){r<jctu++G$KB2CHdmm4vWMHp<N;kywqDwq#(CTC!@BXqHP_Y&I)dk|t=WDl%ro*jO1nzGVk;xpwFH+(bqKL4YU&g2QUVTUjbh)IylbGA(ObR4Al=zd7SYEty)Bvm%M6l_{7@Cd8(ZGky0cNsBa8ma{EmiJX}zv%7MjLJJvyF>NN22{8~5FxfUXHH~PJn<<50mQk{r5>l<BWW}j$wz0H}Mv^tE6q;=on`TBcV$G&3*put$USTG&Q#Bb<QEO~Pve~Lg*rjGm6)j6m4G|TEHd|~_n@W>rQ(IPI(=km<Hnuix_;|cxr4eA-v<lfItVWEclFZL}g-THL$l^wlgrFsqN@HlYA!|*LwXCAnrDEAEY&B_Z8)<7(RRbs+DOQ6v)>O4^6}Bz1HL*=;Q(0vi4PzE+BWbqHSj^E_)X5fwv{ALOwP@OHL9LY%sL0r+jjU2lZIHDRwkefqqP8iPG?LaZlLfY_Hlt#U+P2KpOE6KTnL}x&(`9Q_LZM|b8J00Eq_Z0nGTNoFn%b(3n$*pqtVLQ$kw~^u&4puX#Eg?N+S#(JMQkOsqHV0PX<1~*+SFv57At0~qC}RK%G+CDQpJj4Yi1~IV$qrvO=T>ys%=$EGif#^w6JNAwi?-%(A6p?wWy{bn%Jh+nW$+2rcJ9gtysv#M3ll})iljCu_>*LB$I86ETt1QV#$(X%~@*NfVDIkW<{;6R?#h#t)T_9q?wSWvNp0>!)0q(RjH+u8EP8ETG-4)vX;dbp^9y`jjcq5QdH9wlGK#2nA;@PhNjhPD`N&sg^iNN$*`qJW|>xNMrvTF#?}o@fmw=em9VO7D`u^UZE7}%Z8eh1EZMZP8fl_5ByEcnMur+?AZ(>&QdwD}Xw7T{Y}(bT(PmQEgxHm`5pAWY+GMph5@gL9qLVR6GO~uI(1w$0#%U!R7}%1<F{(C=VWMnR'
        b'mQx7}6&nJwW`eUZF*KN@%~aYOP)3tYDoYtDvm~U{lExyU&|7IOirO}U*{s6WO0rB+%9xE**=U+<!l+c#%T{GHizvog*i$i?Hc@2TDU4D{Qe#OqOKDAMtZOleO`$V1V5KTbmQ!SHGfGVs(qx3I8a9Hm%xYPPwkWi+jkd;vQ7BNBh@{LlwoS3MC2dCAQCk`+XfzE`8)`IF6-zW#31SG;+afg<(@@h*C7L!ZrLnQC8f4N_yO9jllUcECrKn}9$!3)x)s3}dZI)VuR%=69Y8J({l?c|&mMAL%ifdJ6r4Wij$fVdUD49q_s!gcI5{-?Djg+>nGe)hlF_|o_D#lh@S!xYNNZF_&3o;f~L^Nwzir8ULi$;c;(zR(|j7qa@OIFIYR#p{O6xJ<EP&UmrD$Qa{kW$oIOp{rYEwb5Y+LEJD7R79%QId;dnzB+7sKTkTWZIU6QL=58n^l%A1hGPmt0Y*op+u&mHccTU$hM7IH5*3M(Ao?klC_y=)rF>8D{BjEl7(imwXKq-%#5rpwFX9#jaC{IYi8L6wr#0fF*eeqrol#yMw1jzTZW>hvQ#P=Q#4eRZDlqMWi^{NS+S(a88riJ($vhwnKlxZY-W{8VMK{(w%Robk%)~_X^|S5CJhX;VU0{SBFvD<sacf5mPvuFnqx+6WT_%eNm?Yz8i|Exj<m@#7*NKA8JbE&Nt#6rSeitoCX-~sWN2+NrprrEf@v#J7K&!nRDni;DoG@xW?+g5Ow|c2A}o{=OeDplDH=?e(grlk1}O^?l*K|Rp_&Q}DimxfQD_iKVFLxt%1xR>FhY?aDJ)wMFo_h?BAQT8GLU3rQfz9OZKE>SOw4NrnH4ihts7{pp|OpPqgRyXYcy8a)y|t5*(xfFS}|iOvqXxv6_GZPC0k6IG&ZwKF_Oks&8XP5v5iJCs}+q>RyNAi)gc>J%tS2Bvas1zv^8jLu`6t_3ux7`YSS&S&8aGbYE8DZBF$JylE+>AbBwDPO${1psgTjOREeoItW!0ywv^bhZK8_IOBBU6rEJP5tkBkM)TOLeG!<momyTkrwrdd<$uS`*HpQFX>p&DzV-_nSv1X=5F=a|gO_LhYptKv8LV{}=%qpX4Mwy~)$$?um5>icyiYJQghzyG*qgWD?4(<|E(`Z^sMKLI9Nn&VOD6wNfwG=YdqQ*@|q6=CzMx-eyNHrRgFq>rB#@3^1jVUDs7?R2wi_Wdc'
        b'K}w>VNhFyXTJc)A7RW19Lo4xjCJ%Cyu9~U_iZQa94XK7g&5Y6O9U3)~*i%-`X|$>mwi*D`1zXk0ni-`HHdJF;DoR>oMAKMeZ6?&FtcjpoX3dqbkhMu|nyA`_tjsD|7L#pJAttohmT0C1Sy4t5ESAYhTS%->)K*g@D`LwfNmx@TZ3|>;GZmDXnPru+V`Efn6}73h$u=k@RfSNdD>Q3u5u<BN)fI{~(4eH+#z{n^tkPwnScs;Ul$iNu^UiBoB(gNs1(Rc7*wae1YH74)Y_e%oifGv=HImphGQlaNse&@F)H6uZ(JNxrLo`?|Q!0!zDVrpdR9d|5xzQ-LN-aUOYBnk|8#Xbfv}~0d8!~{&l8qG<8H+3##_pQSeD0^bR}2$MQfeZIpwrv3om0A9T&g9TMp96PmQ5y>i3qgPDJ0P}iYCZrQEe1#YD&x`TNx#b5mBmSZO)pA=``rk7Uv_-%@DLPvTmBWcI_l1G?_{(B1jq}lroWQ6k@b(lB3G*rJZ@_n6ns(NJ)ac^SojN+8IeO%rYAq3nY^TB^H|7YF{>X97O>v6eCY>A>v@RSGGD7C?#8Hvv1osST!4BsM0k}UmIAqxv=|$4vP0Z04eTN1@$y4p>2?>?MBtsvfCCWHVp-AWwMkNn-Xj1XGIN~&}<tGX;WHNtt#f_V->9tq}r`Sk|u`HY^!BWt(MXj)YwWgmA1thX_+mum?>?jwvwpYi)==%GeJqTY^b(~wl+r8)-x@tHG*4BsM?0Yt);OWB5bJI17$_ENi_p4B&;x?+Y;HBrp=hDD{YhoCAMv-4-nP5+0wS%FqX+?mLj6k$SjFVGMiRtp=_H~Gg?r_qO=xGii<)jf;4CmDq@CKmXKMf6p|?iwm@a9mRlq?G?A-HR@li3ZK&49Ef(0@ZDCX?n39S%R%$b446U;$WnoQ0E&DL#jB3W!1(hpCl+1{zNUAZh6h^XHEhU+;izdOCB_U|mKxQPtqN1X)tXPVsfC@*pXmqKGnt*(bB2?PUX^5dL)tJ!8RxK@}D_M@?hlt&^h_;GEjY*Kj85u=WVnEo6Q(#zZ5o$6~0*o6`1}dSEX(kfUsMbglqNLhJZ5lAmfZBu*gBod(Sr$x<jcts;g4qqQYBg#pOKSl#G*d06YZ;nEO-3f9vuaconn@a1rr4uwph7DuDPY(&qfuj2TNNP|jZ$Ku3Ta~@ts88_w#BxH){4<lY-3wS+BKUd'
        b'WVIw{*$kxylPRd6s*Pl5hKgyKDA?3!%&-wn4G>8rlM$*YYBne}1xbpNQy?l#0}>GkORQANv<yPfp<8T`gsHMd6@ymUjT>aB+eNCuR!vq+%!nyjC2gw&n`Na#G|^0g5gL;avPmIDl^E1xG^E7JB+W^U3{2Zpnq+Mz#b8Won9LNyELhS}CX_W}Y(`M1gB7Bv#YJH;rdmqXq{XIFVuc$h6m5b{w3``dnpT#fRM0bE4X~R9wv$_7i&5n4sZo>~uu~NRsKzy<+KgrtY!Gc0#A5+!Hqj!+nN6NLq?%aTQrlXMzBo}yB#K!rff1s)t-5HYy<JlcifMw0g*GfyH5M|Ddvqx@$RSLHD^ym=7S<)Yaz5LHi6}+3s;Mxj3KNmxlrarLb8I1}3PNB3gCI(z(zeW&ualPFzWL_2+qEpAlWM|>h%u_5)(x$iAyh`xZ6T&sO=CuuAXvo2F>ISn*E;G^V=UQ?YFf)us3L4lCbEr*21_WC5weU>NXjjg7@({eR@khJ%+*UxGHVu9EsbV0r7B{kqFFLRO&U?DS~4oAwYF#okN}{ep%NrcfyAM7uG=OksUp-_HqmPvFD~15*ouh?rVhp!FloR}CC@U246<UVD3A~+G_<NrWu(<GNnPhVu3hDHlw)jIv2CLoF^wB$MuQU~j7dhRHZnoACMYvoV`{>%+OSq_s|}PDvq;*Q%FIYLWm79=R@o-8Q)q_DY*ni@n#RH`+iB-@2a^=p)ngt~q99^eRE3=@xDqI0&9^Nwj<T!mol_0BkY`Ps3Z}xbu*b=nj)i7sJdC0al_?h(&!QA`2*7n#ld?*EqARjHQGPVGzRC>tY&-IC_H5~mesd0+Py^J8bfxbKcgMYQCLp9KNYwn~`p+>h#i*(FOV)<ctlDVSt+tG5Ky)Ccffq|GG2Pp2Z2L9`LmB+cM^uQXgdWKh;zghn;!iG+n<{oB_LO&ZUaM?I)TOaiwG(8vD`>V$*vzdVNly}VEdsr1_2;9Xo7|lm3N`bxRoT@i#4kfbFchmwdpi_51$qQp6_B8%BV;y`yH$3SuF5+#;pL{`5`|h+PLy%wMAiT|XI0R9Hc>hRR*`Qqj;fStP<t6lB3j}@L7{YMKNgbqsP;i!WVV%U6?>2#kq=R!6U)L^?FgMEKFOMaCM1dhFhFw8g9E9&=1PQN4~WE|2dEa2Zor&MX?^U6NE8fIqkF@l^#`4h>C!CdI-{dHVNS8j'
        b'D>sqswtGQ#qWtUZeUkf0dr0JGiw;I|>pPtC*n2mY%~<&x<+7`6^SO=7F6;^f*vm?214>&3BAP;g3WsmTs@WH^m9$pKmu|s!lx;rMRqaw~MHFch2&%M(i6#arD^*&eSg}c^q)lR`ST;$RANFE`vP`D3r*R4*2W-B;0RR8^0K+nSeUvwHyW82myf#&*-&fw1ciYFdS8tnNS$k{AsVmQYaaNipwdm2k?{~iW_k2Ok)2BYpy6uOy#2w>ZHdkEHT-N$)+dH?{zTaO~!OvQ|b;_aExUE_*dF-b#d)cm=U^m^zqtF`Kwq);o+`iD!_g&gLlA*1(CKzg=7q_JV1s=V&P3PXeAzuR!1rz`P00003(5Ag;t@dr15D{x4Q98f?000MBG%^4H3IHia)6)++KDO<F*7zS!q>=ZoEY3g#_B0f+A}|~5HFly@kB!hfSQG?=K~jq#+W^x|DMctsf)FT@ASCwtv?)RK0)PMj000001FlboG(walY{4~^N&%1!3IdfvAOHXaYXB5g1gHU{K|lZi0000xFabaS0ADZw15}Wz02BZK02BZK0000000000041|a?%Y5DPJ%kr3d?%Uh20pGZLf9h*vB9WB2gd*(G8G=im=)+Xf#_XB~7+v-M|2A+wRZ+eSJ!)Q>K+jQB~Pg5;d(V)np2-G5`P+^lsR)XscODqJ;@-r$`~weT@nmFabclX;1-007~_hR<%V7V`u@A8EY{%1sb*h001Zopa}p05kR4A&?eZ8nV<|R1pz@N0000000002iWC3<000!jY6?&q0MJzc3IG5pAOHXW00N3YfRdCF00gbEqT4oFVQAG7B$k+&WKx3Kfo9Os*a4~plBrcwY$O0e1eBFT0aI92ND88=sgSJ-04*yfz|bfF63`f{S_s$xH6S7l0gwPT!Accvptc$)pbcWMY)frHCAKM5RYZ$ekyN#))=H2H018l`3Ic&ZC;$KeP!mQ{TWK|<l}l|KWi5#`s;LwLsFXke6eU#%sYy`PU<#lEYzj~mFiEH)O%z2K5@?c%HBVA87)hihCaQTFKoWYSlt@6N&=XQgMFfvX0I8`ckg9vpC^T)io73@k)zp_cStBSiEMYlerHN;*CkVw>5`S1qie^nEnyIU7LToItSk~JXqO(b6iDt;m)M`aW6Jr|F-EM8BR&;hJ$91%pl-a46NkxH4=62~4y)Cu3QjMjIN=>xW8(L*qHqo^!'
        b'o}Oh)s6@fG4HPPo4N+`uW%}~TW&79Cd6g+t2~=Z@Vo0PtPKFR<7{U=@D#IHvSRkmvMEU19CZAx<TDG;eD5expOI0jQ3LyNpGog=JoiK=uAfuk#D>vK4!HP^<Jh=iNr7Zg`^SV75+QHjedgVo>V9^DZSpYQKZ+~CD#6GYmk`O19k04ly>S%PJ(;f%z&Ao4_x%&IzsHWR1Y&9(ANh<)|_qgS~^|Of<5Q4%QFp?*3;Y*~OxNW-8>l;n1rkzWwBvlAONQ~Q?un#g2oz#!EK1$d}b==L3TWn_XGOMywwv_E7vJ+z3`(JEtlWkeI$3vwh^O)$$m|G)8pwv;Qv~6lNr_N>*B8@W|V^V~{Vw5CIY}O(Wl9MuGQ&MHNtY0<Kua&9W*KU;iMA{E&X3Zg5w!>4b&AmM{rtK(YF+z&@&fD{M6cw?gG4s1-jf&c)&)oH7mF*|)6R~;j+`e}OW|n-JRII|8tp>wtYg6qi=1rExvS~)yHa4^t*piabYb=$mDXnWP!L$pt`J}z7>)iv{RkIoymfz*OKNeXeD{!LE83<?U^@NH-9YvBVl24L;n>5ul7%2f2St6VC8T#zPO;Y8%;m@1Y;{;|z>fIfpsdVLJ;*SM9oPx-yhN6<&6cq(z_UnerVfB|!ephN5&lbXoU)SERVUkF)lUVNDmG#~Y-t)}t$>dm18f@!=PaCcf;uCny&@S#`3)e98CKk_oX-xyJ;0CwlqQfB&zdiTW^2HAYC1hIII)#YLJ(t^vEQDA_HKR5uN}7euyz_po_qstC3JZ>~u}2;-<NWP#7!sKZwQTu&?>ET7LHJpj(@|PIcUH!u8)DH$);6&albH(@f<*}}#v%7!FycN!&zERf{QG%22i<EHL1wJ8A+uu}$h%YplzUreM|85kTxJ}=qDY*UYb017J57f&!gCr}2+q#y-Mtm*-OCXa&8DSfAT0_Kq$0s19du+nP`b#Wo>h}e7D-X+Q5$6wlAtO|lx9sxsglOUlYJx(EvyatC(U4y5ac0Mffg>!Mq}mBD6NXBXtu!Czb4!IdA2o0V`A3Ej8SZ*vX!wLLT#{{MK9wiKK=XBi{9d|YDUP~lCx^qDA`R|D9dQpwUXO>H~VU@O=TIezZXqk8+}6$<?^rH*3Vg$+QvRvjWMJ6l7zS7AHAtN^N-5iZh{ih1q*NXJ!amvGfVz1%f9>47M9++|39tYQezZ3*liZTMl7j>#wgk$'
        b'lor%kMyCDSJ0`WU^=Hm2v7RjlCHg(qatc9%0E&5ngbNudQ(?44x64(-WX9F-bZV`!q{<O(l9B!SyK9?ySuIA!HKMUHzF&Vmd+Y6VmeQ?-u%)nV7SOgWWZE+}9J8wzvgKmbSlY3uzZUz~NWSgLF>QaREvp!<UyaR>)nPT1D{ZqWwrOX}9Wy9p1^BAm+xXk&-fVB=ja=Je#Woab8nad!n-s#U7DBd5ZIy*La^UT1rnQY)HYn5@(|&cso2ItxB{WAlxwb8|%VMOgQCQs@f7srPP||H$*sU9Awi{`0HMka|{9{jW%)HZZL|DZc2ntQi_~cMnq}Mp&AlZ?JhzzlC7T{%55Jti?+R2E(Q2p01QVOyloXTX(@$!c%CtDGLI@Bt#q$>FPvC`-F=g$+LoY-}4-zj=HdvIQ7T{7G9TE22=6jKe0G)QTsD$TP!-LXhmi6M~Mqg$OTORKHfT+GoJiZ$-3&tnH}G1{|2!Y8hjWdTVV4BC@M6Esd`WE6xeARQ03P+>ctFB(JFzrHcS`PyRbzNrts(`MT#-<Pz^6vIQ-!)@zr``t5fk3xHUjt_~<&upe3+cjNU`x@Qfy=NyHgz_Wzu9Yltr~d8A+wrYihJ^JutjJnyux6sjD7+|4$V!6*Odzn_>_JPl`yQ9Oo;IYMAz2`xd7f%4gvkoQ)GMe$(UP_1=4rD`$Rv`XG7%y&Q)Em9U@VZ+LXgy)%;LaB211R-ri)~Tl_YBB<!#PrHiUSslN<32i#w<vF-~e{;(jwpF+oMKTj_s(?d59dWQNIR)vFqUrI|(*3P!e!RAkmkEwKu0mNp8a#;ByUgj%oHXuRv9hEV-&$Ij<|*A`?kORmrqk;OgME@TwzO8RQ)-P^kD7A_=-G|3i~1;3@m8Wc^2Wf3GnKr%4KB1n*G8b<n??|XVOWfsu%N{k?DAyGmogk$0ccC8?!!H0`w^)M2&e=IjEJe4X1L0FLzPdBaB6YH2G1tQ2Vn)lt}Lr7w_Wn)WYOEqDV)s3STx9f9lsExM8S7Kd)wf}t|jp>HAYPOp|h^j0BhiVie!G}D(Qz{RGW8h>POSie+U9jb90$VKMDFu^~T<REle)oHfGTTy?Hj063WSqvMV@9-=2*o2OnwMxLU2toKh;O&?;T*pFoE`E(XRg$?h>8f2V5%~0d#>@kc5@C=kSi33j@U4$gi&M_A*8Rnw3`Wvg!J7VIv}hD+^bVHt_2o^'
        b')s1Q~v9zT{Nk*|`*|f&N8zh#4Sr!x)y6*0}<-U4~H5RI~6#LF<<$R~M-VyIK!2nUioaMDf2G{t*qIKcgodMpq4Zhu%%MF6S7pf*s?3y_xWP-#+6o_;iB9KNy-qYtmvUOxt5ql+qhNVc9vdaQy2CadZ17Y-An5qb&G4}=MwJm8>MJ%Hpb$>r@<z9JLOCNQ_!7$cj_gRd}h=kpA3qp^{x4lo^K0`sQMZbN|!@bg~6zUjRb|wAajO~DoA|zNrMN&NF+9?d5E|?<_)SypxrWn+#L#f6WfXGuKsaE-Md*_}$^RZ<}P?iXbB6X>4kwQ0o)znXY!@5tAf{6mk9FnIciO_1A;m9zryS>p}?|Vs8X3-mHnXJ(nhpE_A=XpEc^cGH3xAoDA<B$PCVY%gy((7Hj#=6$+n}o&)y3|pr+q$f6JGj_FhgFx&ual(Xl`;9<wkZ1<)@^7k<xR*U-I~;AaNRfCtmR(T2U^N1(e%=~vh&{UypTJmV64b(7Q*!l>M&6{B?Qw{wpviMRG?rk!)cU}w1nebUVCI57Dn4!!<i}ry8ic`_q9cV{OrEeuiYFh$Zes|y3F07qXX;GI)?lmn6$$Kz03_R&R#;+hL%u)#euDuHSRh@*spZ%qii+3X*p=vE+!tzWQJY!KDi$y_<X?bna^9ykW7AdIZ&x>C&s=?`4OU}ed_6Gww%u);M=K=TTxf>h9e#II{cdsXr84*)Tb1!qvXzPEfZTBX1b@;m>p9zOhbmpT8Ln^_L3hG0CFgE1u-0toQ9g=$i1<Z2E=ELT#IdGG71vKb9mCG?I{ar9m;2O2-+~@#W!2zH%93Be3@HiZMMdW+Dk{ux4MVDsM>bz?K5R^+1<SmBvA-1bKP`=*4gbTGkx7MU@$U`DPB6uHw>6Hjig~%bA_}~d%Isb5hYIJv6B>Fs(RQw_DeY%W?Bq_hBQlVf)Fm(cYW_9_ikNK8jXsL6|2g*V_PquKVJ9h<oC<uR9ki^DkB4Sm=qO*BRkj_jPXPkDQZ$B_4aIvKy3=hvzcOoIs3I9YSh{ucI?e5@YGXv&XI^A<gijGLWxpE0@@y-xeCZIg=H2*lxVS()tkQato4<FTNSp-q!vI}MFIjOJG@+gEGDs!GlyBbbeg52VzD{Fa<$E>EgKtBf@T~#YMT_on|j{83e81xsmzOGNQqHaHrTc`S~e?av9%_mv};@ST*S*7qBg~<DvH>wEKRhv'
        b'Y*9g5Hjt)MX%Z&XY#Ocd+lDHV+Zd5n5D|bzOQi|SHL{8Ax2+{X0ZJmm5~L!cP1<ON=7&S0#b(v+-i?nerl(t_MQtcbtwcr*rPpaf(pC(T20@Xsx0Tg$=#e+I#?x%sTSRt_)l0jT-%|Fy7b+d9<tq(DS@U0yo8p+o1Zfh%-+gzyb^7!~>bKT=P*^=`bR-yxj7<l)zWcOo^~-M8HFXv=hPT#3Sr&JDZi@oMMC2r_7TRx?G8K{%u!5{37G@4;=~Odh$gj@cMe!@<p1SM_v9XtTR{pz%m480H=|)pEY|hKC-n%wOv>(0CX;s-F^{5`($qL8{YT0B_Nh=S`vurbO;?KVx)$>+0%FjC#%HYVTz+j3HM2EI_3=~EhpM2wD&g<`T?o5*!Ag_0wZ2PZ{i6vMi3RwgXHG$n`Qkm~@<&wTzlij$|G_xx}sVzl~qgzG_(XCwFqhVd5_g=kKZ4b>qGJ8m@TXS5(Q5vs{-Hu*}Fk>JJNvRD>Z(hQ55m>Qg%2BeIwT-GOEK#o{sRKqyh;k6^p;ARq4pbp*8zX47s#{ZFZ7SHPwxYJ8v0Db)Ox89vjf<Sti(^{Fl(xcDY;8nFsKpVj5`<B0q$t`715{YHkhKC>tYXm?i6qz*#GPjAY88bsOp{j1#@SR4JrUP^mb*OL;K;C0A=Xfe7n&W`F@({KU~=@wWz(&#Y7|pvtm4tB3@p?eSgP`^!+$dCdc&f%ZJfCsV?8}LM^tEwWYJ_~RB9;F&cgdou|Bk_+C75orm|`p(UcgbQwOR8q=$D4qy;AqLoq(%b0DD<0;x@f45rk^>tn29w#920)MBt(QHxtft%59CqgAm<wzko2Mnp42%&e`pp_+`LjjUR+v|24<(QQS(?_S@M`Nn*Nio}B{sZC9wNZV0VZ5GK`(P*g9%B*W**2G|~QEDx0TWrMIWtp)SwlrEcs~Rgz+hbTuXvH?n*pp=@Xxb^P8zgNNS}4}VQLJsYHnB?yZK;&mshd%hW~Rkx)E20;RiwqXjke9S64F)%8AeIV*ls2g0x$BL9kT;OSe|9(pe$k{M2XA_CS`^iK-8$Ew^FfKiCuB5WR}>h_1mQ-%Nv>wDQDIJ%+E#{%#sQa_Uqk{nbz8tTWK39g>6v}oXZpo7_bWvMjcBtEwZsmnH{WZGO(p6Y^*hGQ);1+w#i1cn`o%ojg%I#iUnY;s5iTEnOikx<$>!RVM9GND`7;NRI@g$'
        b'uitV*D3oZ~D_GSgsWfk!ZSvj+UC05<4P*mTP%9^G%25~*eT6#J?&|wQdo7gKs@f&21+^O8lkHDhmaMiZ25D_6YTFoWSWY#BQ=e;(5~y@$L>k%8C+g%)+LeS*M1qk(P*FT#u0zc3c8*Ch*DIxmaupdS?zeJ0;nMR%GAOc)l6>1Ry0IS~?B|)gcGeU`6be{nmzki+<R-EnY93^&j8GX2)%evG*w*Hv*ss0X)p@MVW}{SYZOE)T?d5oTwhj=;S1_6&D#elrz>Ks7me4xb3$?>gsxVk`5{x3iL?Q^m<lzaKC1ozg+3zT#V|QzFD|@cgYE8AS?wvPS%D|@COjgyfux(P<TFEtD*Ctz27BtjLd2P()+g;nVcV}(OGu>J@C<G-njkb!nW@hBTvz+TIH+Nu`(6NNm_p5Z*+qzPVNn>okDPYJjH40Q*^V#c+F(;lw6EyQ%vuN1Njiy#Ilv^dVQ{DbOc~|4fXxXS)krdm}ofM6gX0WDEkpxy+eV8gnO?+u6nu`>G(`@b}>B=>@S2IBF?U>H)lMJ?!j_!#z$@$%A*OuwAjjnBOk)<k)sF|oSL}@Z@QL7cSMQGb!vgNWc%2aC`L>Sn{){A2sV$~#6me|!B2CQ0*ilbO5C+f^@m{FRIt7Ko!Ge6Px;fDYigisbDKv*4Qo+T0*D-o$P$(M?@e&Z4%vJs<MHu-IKAsXL)b<aT95-7GN5v|Rq-CXH%qgR?u29ly-Bqph{mej3*Z3fh>s#_Lq68_g)Bt?352`L3~pPjDq>j7T&_paE*6f;ikbkp;?M50X1b6nass~&@N%063W+_9CErmbvjn!%{4G;KvCw$Ze0f=rTTV%m!u+j8@3d2Mr8O2*u&IJ)T$M(C44vebm6!Y)@bLLshQv|V=~UERI+Y3+7rn_P=Zrf+q0M9r>uE4JphHrT7_xr;1@WcAlpXxQwRVM}FO4XUwXwuvIPD@KUaZ8ZW#VW?t8D;s(<wMw?3v>OU-3f88@sM$@F+O}yiOl(jMfwDGKc5O*_^TaE$T8(JgG!+`#Vv|v9Y-$Bzt7Tx?n;Yylb+%R>nUAiV8`d_Ut($EU*e$5GA*_^b39{H$(OU&=O08r~WTk8|Ml{wkv9?QPW}{WBK+#amm6@w-()X|T`#{J5PckeGy^4}lgq*@7B$8j0OG5cYZ5_IUY4mIkFbyox!K%=<mUdw^NWyN4)9KSwOMg|e_0-D7h0&QX'
        b'gX;^7`h2I|+8C#&<0M8Z85CFQPPe*Rid}zR>tOy>w%PoQ?Neo9nW9i_Sk%;-^51_w?V0k%t%!;rJZwQ!OYMY3$7^mYQJO0iV-`K#QMR$QVyosiS@P{GWzpFP%j9>ivV85iS1n@NFD_{+HrhmlOg4>R4Pk_eB;2{SsM^*_8DnjeRivz&OetkXF<PTqppim2X(z3U5oGSD$$<rg6^bh&l_9dttIf9=sL;zMz?G7XCYEX{O2(5KHRaUCqKi?gR?U%5-`>8qVrH8@WZD@`t6}|{a%ykO@7JX~*%alEY4(q4J8aEr(`vcyo??hx+(Bz0QhiR=MFBvZ$;=x`t6o~SD{3QR*Dc!GCeQOo?6#9wmdp2DnNm?T1xiz9WhT+0#+g6_8Y)7v5(a>xlLfTa85#s?)s&<ttWiTLw1jP<(PXu+_OJK%Z;^}jwzn~rrLm|#cgmUTGoYj8>u9wVz4M#jzIBzUq{6TpBt?rxtut*{(N(OQ6%4Q@#?~U*ji^|rrf!=z`8_ZxRM|{oilVKH8x@MuB}PrQD{LstqZq7H874NYHEIl24I!CLwE(QfQL`0|if^-K{IzDTj1^CFhg%M_X6q=~QhR#~*)62K?yaY4_9Ymkl~}<*R&I@sTD1{TA#7I0ENIoH4Wzb}R>DhRmTaYEDk-tO+{P)S+cn(VXM4F(s~WMT&XSrK*piJAFxE6}v|_fRse>g-qLd=GC=*n+QbrX(qiSqxN}^P0DVjzrYHUfFT2R@t+BR)MwxX8En^S03+a+sM*%fSC17l*PY$xujy298cv@N2otjLdP**05S3fOFD)ufqK77V0lwvD!;wXAJyhT1bCqgz5nt%}-++BVf2V%jwXYP3~j5vbK@+6^|!Y-JcL8kkmAY8f>}wk<_LY;9_dw!pilu+EI8#c39sCA760M$xq!Xxgk6+QnNaQ)aEUmfKJjgp8F1HYn7^Y$>f7r_N)~a8^q)swFX~B*9oqFzJUVsamqDY%R9N)wF4lTUe?iYKp2gL~L!1qiu?|*)2t=t41}kR*kh|YX)Tu)rQv8wnD6BY^AF~V!?LR6^I^6gifGqj3XAt{BvI~3)LA$ytlnpHp;OTN#j^97X-YSB<_@x(#57$B&KU#?!}{98rC(eXsZ@8G&R><WrGxw3nY4kr~-u6te+BPb)s$AV8(>8VlfI>v9U%mNsMYL)LRuAHj3$As`5=mUyXAyF`zAtgbRG#'
        b'kwk1*Agzkq7R6P|2HRZKqiq)0voW-6QL0T8YQ<u;7L8cbom&>r2H4iy7TC2LXsZ=OZ5vqH-fFp4#@05B2C^ml#k&PjNkmnO)+(Z{L2Vo6=G0j<M%Kl>-4?EHYSS=`HIr0YGQ(ptYkbmMA-6WNf{+xKsVNYjrtQF<D0ZqL)Y|jS^eY;Tip5vmb+<KN#B0X&*EWI(!em0N5Lz`f#TFS<%*>X=TOqR9TP3u1pIh0M+cQ+}=dI<EjcE;{*h9SF@?n&fX$5VuMzLDfwN0UHwgX~qCT*x@tr4WrZ8A$#k*Li<O<NVROxsadEoN5Dt92%H6@ptU1x2=uRxMGnRby%*)M%o@SdCN~sH`<@Q&@dsPQ|h|kF@Qr{4xb1EQC@E0NY9L6eclsfdk9~;E>cL4P{AEaM7N<8#3qX|9{=Mp$X#wV4)|hpHmr$0bu2^EFv_pqiy@8o3*nDp4BP$+LFXo7Ag9MzNeX1%Ys7;k|F?o>m-$s=a>{}YS@rjZGf^rnM`1b9bs8!4F$mMalg;0iia#nC?Jw;k93lv|0~wlIh?t7fv7HgN{UHwRf6q2?n$STpiqg8NTkj1Z5-OGhWY!<&IiQ%?OoU3>qpQ}EA3P67NY$7L@bOL3`P9FM1G&YSI^XK^FL7_YXm`vhz#$-lWl^I80=uD_xq=aD$J?`85Kc8!)~S2^uKalp6{D8$}!rODkzgMnr5KGT5CdPHJg9u6403=S}MyDilT_dFeGDQ%4-EkV@6D-jfyr{#UJy!6s8GO%_>b14Mk&A7}Q!I#q}<h7-e9fsyNMtG8C;qRf?oo#Py=cu$24?8?8}2wi#(rV`_St=1sSDXEha8E)<=1=lY%ZawS1iN-Lf7a!Dxx6s$p`C^RDmFkHBi36RjBNYZ4IDT%T~fhG_kkg`Bnidmw9qYyIzj8PIjUKgv-23ck)qihKjm_qY!o>$G!xz)=X7KbNSDK@>`881H<u%#mrP*fHy-P;d6i>(65s`~rZGCb`xsaK}tq$3cM3JnrTm3!}clAYIVY!gUKUoT$Wpra(vh>o)A?`z!TV60cns)#8B3|0#znW7;~l?JjhnNmVbiJL~Il@Vl$W{{I5l-Z2SzUuYLcSUmLMhM&N+s$5rqKTRE<Q6rG`J-stnrRy8xK}x7#)}%!sMKpFqdnb58%R-T)kcUkV_BGrESRY+?(0aHHD)1ViZpGcBSyqpG6qsa(2`j+Y->g('
        b'F*~^;MJ7TrND-*WT4871w|CdJyt2YsnPX8i6xfnvG|X8hhM0`NnWZuo0+Iw|X3A_Dq|C^gAVmy}iX^EtMA9vzVzE^BS2i}l&TpO>g%}zl8j|x|wt~d&P<r>afM&F0#VQ*zl_WGqL=lY8ZJBIQiJ_>WDA_V3mNd&W)M$+fYWD6<_iM&%jWm@;HcVp3!(}osOl;CgF_PG3Ek>qnLSTs@ECy`YWN8x0Xv#88M9rumMA1ZK%!weQLWzwsO&KhqNr5IB-!061+~(;USI$Km*DhKzV<<#W(4s<;cX5hsBO=iTWvGfM=Ecen#dA@%X4xWu#f_jgfT56MeK%2tO?PxnL}E%xUyfglT!w2B5hzMYS&bzcG`VxS<bqn~66aWw0awnvx+gB&uCQqlnJ+h+(%DNGHpPuVMHw<=qVD5J!1Cs@Yzef9u2(X3-HK9?D*1CnY~FGS^7nP_a%~L)fgvxw#p#I_1R81cb3rMkhQvTZXvWu<5=})#sUm`npIznZ6&eV|7L!{>*_oC}VpdF5V{Odtsf81^q*w^RQYtW24bt~sX7=GnlYHlLXbF=NY-o~XT-=isiZ!CtYS%8zZ`Js`BPD&^l938bNHg=j?aw#7o2E;;>5U0gwq2p^+yw^eW$|f^lU0JjF(Ul!`wQ65&b=>tw-FL)cjWiozOQe)j8a%D1sevmRf`CqDu9C^ZSs=p!gFFH8pexah_p>MO-dEF*yLq3VQC3K6&l7hiZ+;Q6v~YS0w}k)Z1+7&1tH9ZNn=$_5v1m?EqD=QL{T3%OXca;t978#(kV$6SiL#1M4K4eH8GxQprE9J#T1c!ylw&0Vp!<+bFS+qG+RcEMXD`g%VM@EPm?o~V^NCC%A(muv9{FMEtB(4+^=E_R92=WY+5#%8nIN2%(1PFW@(z*D#cV3N|^PT(SnVuV^FPwHEnG+M#Qh)>teN<HMzGmYBt!aG+PELER`E#)+mcsHqo{sw%JXULQJMT8J%M{M$WU-G_!TF>t^W2pcb%dqeY_@qQ#1e)LRv;%G|N4VW}-+7Nczmu}0b|*tMdf+0e>uz3#%ZP$Vl>mMdXK%A$gdk+CgXZL1m99d)-x%1CJ|8j?_;lVw&`(h9>?X<>>h7^Y)&nbE3-rfo*WY{?B<P*%!TGSw6sgiB1TMH0ysg4-IPsHCG}#f^&=)NQscV^M5I#@3?IXthzaQIi(Ym}*OG6e~7Kwkedx)LTu3'
        b'u{Kq*tF$_`9XBnRTVl3W6|rcMNUe=BGFsT8DAq!ftXPc9Y*bo}w$W0yYHaD5>j$h+SfOiHtxBw;BGrX4AeJ_*nOMr$P|9tUhvMiPMH^cYwk@z#u_e8h+_p8bv~7(=QMRK}Hfn8(D^jtQS&djxjkTiMGGx?b){9bW5^Y4LK_v`q1r$+1v5F&Nv9@K68%rr!SuLrBGb;)OQL>EG*eR)sQnnw*`9R@;$b3)8n3xgNhA?J^MZ%OTRU37;HE11e(Z5GDY^<9IOo>dfp^QSBh$)DXq=1r1ttm|~%&842r4m4)l4QnY%%Opk5QY&%V-2Q;LXs&<3S^8_8ygzN)Rx5-G{p*xmQc2gT9Z*wXvK}S7Rj`bST#h=p&}@%ER_WrLWs75MX1!u#9B>Jv}{!yV5r(PVrJ0EktU%jk%=*lWSb^gA%Pgk%>YJ?qZ>@ojj^p7ji|9iY+5Lz7_^wQRyK=8sx?NUijc8cD6C@@VANux<++GW8*QSfwz09O)e)m@wk@L-s*S8|V_7yMNkOA%+d-nyK}9A318qgE8jTj!6wFxIts11%Y+Gd5BUsT$YZXS@1ysl_M$r*em8@)0wk@%XQfpKdY--U_w#jNWlD09UXs{Y9Mq#!qXw??mV%m%Gw&g~}TN_g%H5S``Ht2&QWK_r_Nn**ZjkL`em{>~~+SsJl4U)Dspv&F2HDcQujb84tqfw(`qDY|D4WcSd5uymGn*m1H*rLYUNot<ErqqRFV;HF`Mv$c3{<G^}V`Z}0b|+|kX?CYtS1LBLStC)bZHi4r>9<0g>e$Xq5@v~#Hc)CZwydnI!iw7@&1}jxEL2*_Tjg>ws|Jik6^bhxmCaOY`>v$Dm3C7y))v(EI~FLm#<Eq4+BPj@!D1{`n4&c`MYa;rv9%jUv}!aPN@8Xz_gxzk4U-ABA*dQU<Wj3pDuG*S7_15_6v`ynrp043R>4|{DAbZ{YQ?P^LA8yx(W142wkXK~wTv3JHp*!$M$~IYg2fitwhJ46GrH6jqhvHuNfoqeF>R=*+J<VNHKN-V(Gb&FHjTC@jf+HVL{<2=OBU8;qT5EK)WXrKHqmBk5;3q^Lt{~ihBh@usM>_0j6`E?qBTZ~RGNci4Mn2H$tJP2CMqaIN+~NCw#GGLtXjs4RE0&UEMpOi7Rg%{C^n;Q6k}N0F>GksD;0<hMyT6KS~ZJo$gyh{WmHziLbfq#HrTDC*rLX$O{k5u'
        b'7L5@>6eeb)MVYA8iZYf>7?VYrZ5vc;QMQd08&FnN3fZJq$`m3dlCfCZMNz2Qf{bFQ(P)YzX_kV~R9M!6+JxGrD+Y=ZB!Qb7MUzIcv}+pCMlEATjiR(#O;k}8qhnMRiqRUyV%tWGC9-XkQLJNXjjWh8h_qTY88$0LV_3FIkDB4Fjf-0*ErcU&MP$_)Hj5g?qiEVwMY2>yirBPmmaJcUITYyYk=*Rr)^3@$oz=bj#@Cxh*bQq&&}^8|RLa^d7_An^H)d^>u&l(5t6@y6%4LfiZ2PTWmR@Mv@y!}Q``5gd*OVIE+eAh-<+m!_+UDlCY7MbtDMK>a+V0@3tzh;dyDD1=w$!XB%~%zbD<rE#^C{LQ$|l6`ecHd)`5QuCnM-9hkZi4rTQ0u8KKKQMlXL`a`*%tZg+dDykl%;5uVDMQeU<E0)={vw+w=2^UbV3`_kLk7Ww5N!%QYETQw3}*Hr1J^+Of4Y7_GH7^^A1NTb{a)8<!@#w=7u_YON;Qe|wD5&5xh1^a%z@MHB>2b#)Lfho<)L+rWH5knb4WJ={M#-td$R*TZccC50SYgYGfk>(rjTfEXY}4!BcYu@)>Yw1`l%6fM86d0FW^J>9b%-Nks%Cuv&r0~r<CT{aZ9kt_3goyUfk6vFI7YS@lFz1&?-#M^&bI`%Vx^7&=#@K>fB`#dIjrOx;5!u_J2o}{S@-SxnoSvz3$wc^-zE8I9`+!taRtTam(^KJ<Byi&dzKGxjoT5|;MVm48n@y;JAPm)~)9e&C(EwiEOk2}9R&)+^eI>Qy0Y{9~XMpJ3#di&1C`)&6bFDhm=_scJI`;zYdIa#l-wRg^z^bY%2vjLG38vO42R^3(A%+8#~sOKo$s3KA=d1pCU(C5BQv*7=Br)q+{=ftV5&*_DmQKFKcx_#dvWabishqOaMk(qsRYp~oj=X~i$?s;KBfnu?=e98C8!-u<HXy^!=`uF747nMq7eoIRVE0K@prkyz2-=~y-|7?(`hzY+C=M!5(QcdY{kr)WVdqoS%=JJh}C+jHlxWuUo>9YhxVH9Gk7Ko!R{&$+2Nf`~bER7`^nTe60+QMSk+B8-urj(Xxftj*qQ*SOJZf>$@e>-)gO(=JD5|qJ36hvbEd!4T_kJZxAGLnl1+dC;cRaVF59rkl((`BrhK@qkqQKM@Xv9WAzM$xfjModv?h_ekvXZ-Bwwu!wv_1Nn~trbDESMj&I'
        b'U%uTp#$?K5$YPX+ZP#5|-^RBw8n(*9n=*`3C>3OFWtfv=Ul(O1ZA%+a+4(l<wMMNL8K{k>YK>7zw#8#;jjU{AN$z(y*|z9=xt-i&uDiQ3lx>xUpcH2G+w8}n%Go1gn@|+bO!vEOYYQz{DFuYqv)8Gv3m8QR#t4yNt*odtN-<NC>+boqpDE_VJgQuEQkW4Fn}>a~(AIk-DgXfzQ)1ZLB~fIe%uPZ@w>5CT8(h`(Hr%T+l-j;s^Qeu}qHX5fwXU*94#R`Gj|8BDZB9<XV@AMt+H!1SrxYmG`vUKr$gx%nZfy;P?gbGa+cWo0>r3FLAl+S}wo+({{&xo0+eY70M%OV>wFQFEy6vrTw(jc63Ntvf{O@mOr7d-v@8>!tpCMZ%g*wiw9_MQ&v{t9PRmlwrjV3f;O|nv1JhxKL?Z}LkMQmvZ+9{ICF<7WIqG<@Gqe#S<(F80QvS8S=5jMuy!UT|;7@{m>#wH?ZAfk|@k{L23BStZ3v~5_lYe}(Neyd#8G8Q7yXv~nwv_wXe87PVplTC@4ir<ZLiy9@iC4#dJTDDfjGK$+!D-@~&R@l_pwKl6{*!y!EOJcQ#%+kw3){0G_wGkGEQAMemB}!W}8&GJmjVWl=jX^|1HpVJu$km$_g$gZgt4m_Gz-(fP6B>$(Ca6qWh}eyzQE1ZlbjH}!TVU2G!c|71#k3U~OG&J4qQw}EMmDfYXpM?AR8(p$EM;RTZCRDESxvE9RB2MOZBeaY#<3|IC91}?zEzFQqBR>Pvr#RwjIF5Jn_`<{u#Kvvv|B1wvJ%*Butv2i*reF4p-o~^+M=tps_jFtowh2v#Wz`vP1ek&9I2~eSZQKeTD5IKO^raN!DOYaHVUnTTFlf_X<pIVN?TUbXp-3rYKiuWc13KFvW2s1*lldoHWW5fV`{}?VvN;Bt(lZ+D9R`@fkk40sj{}&S+xvS)-|G|TQb<9v8bbCYZ|qR#<dl#MMYpSgBx7kOj1#;2_&K#F=G*|ZD`39!p4kki$>N;t&NE)tG(NvZF6wNsx(@vG#JY)TY0T>2DdAisWGlvb|vd<p3wG(=Bn&h^=bL7pzx`PU!_2$BA{X&Ni<+cwDV!o?Wl`rQK2%ENhK`C1jgDdrj4Siv0Blq6}2-JnYO&!p}gjzg4ZitzFd<cYF64V!P<?eme6)C(%R74^A6uVsHn7Bv{kWHTFF+?8HAe(+BOoPYQWE1Znl#v'
        b'8}e<{492u;Yt6O&OZ8t_8&Rqo3K!0~#WAZZVu$mct@AjWC?k1YENY64qe+r!wlx;TqfIKIGXq*-i4BWGGy$<@rqtSlP@tC5%~@HRvued`rr4G;hEcUf*tUaI8&w+7sH+=lQ7qd_ZMAHm)XbnQNvPU3jkd-8($_N*sXW%WYCdyOV{2cIrBJm^K>PX3^|$VFZK!QqQ)xw+Xv%AyvD$r(n^xHRj-<t6_d3|4^PQ@*?{XO;k|_jj?ImR9WwPL64#o<WA){=_VL-Pem_{`R&fLL7%Cv@#8Lcy7dyG0mk__K{wbkqmEwYr21&ym@*(TNbsQz+$N%mFN8!mo-cUR4P*Gp_z)KNl=B(b%BZMnDfHTv7llP09A5J4EpnHG=`&{zXl#h7H<BvF$|XxP+REoC;1iYOB%D79dtSxPNmowpX6m=t==x;CR}NvJDHu?@D3hRSUgVm+5u*~>GQDXI4T+wGb1BvQ1^Nv2{-i&)l8Z4hYDw$W`EjTIJvsMyJwY6Sv{F%hjA4Q&)sSg6Gjgwa)#8Ym-esJ7)@HbzQGLQ^A2DKjQgiV_OKnOjLlBuX@qY;B0fip91o7}(XZYZMlu#5FA>m}P+)iAn^BY>NcJ4A54H)-6VhL})RiQ571rRxP$F#FngDY!cBFl|*8ND77VxjZwC=WZJQkY*R9uHq<di6i}gAwpPVfrX&i+)-9scY?#_DO8_>bRx(DlMWYstjYYOK8quwdv`J`-CX(3EMH;MYS}R7{En^BROJ$*0twjYC*sY4jmIYR3lChe$#a71Jn@A|8!%(e_{<W?Zi(_qK+A1v@YLfKaGDU5JYK@Cgu|%e=8i>|SGPX9!sw{=Ewlr$gY?jHRXxjyBTG^kgYPq9SYSFB!6dH4zp|qJ&#VN6|M!~dTv8a+YVie3!Q)=5aDveAjt5B>8R&6FE)Yz<ItroFVXpB`d%0>f|sbyxSYBW?<D`M8H)Wo(jg0N*2+iDwD!BJ*Pt!72BO`~Wvhz%*N6>BiDTU!-2CD@au-@O$5+iX{vR@H3}VsrDSZK^g+Xw+#f`<rwsOGmq{jY%68fW?Z9STa;b$!uy0sw)iI(niIStX4G^teQ5_shW+fXx7;>%kH{1#u6$mSNx_Q?Y8u$%!^AmO`j*Em5KgqtZhH4;^Ep?T5U4OizzaIv{ryMl8j=LB4cY6qf}dCTSZ7{DmJq~(P=fbk^@5uQCcE`i9)2*Y*a;N'
        b'NrsX$C1Yxmu~5uWSir(I&}^D3Xxk8KB()YSM$M3+S|dthRZ~(-6v|?WO0hvfVl_n-MH;0I7A%%1*3q;ZDOk3}up1&)%3DQN+e>IRpsk|Owu;*oM$}e_*(x=QSlHT&Z5pw(TPQUvR>n|j*-FMMDXoka#BGTS8pf#Fkg=>=8mvi1sK(kcK|-}Q{#~tDWig7`Noy5gqT5lT!9^7rHa0C{)&5hG8%C@nQHt9)TODaJMk{J2#8lg-Xt9iHO>6(X#j$8DM%bfKwy7pq)*`5?#@MV8wHhefCbXuYR$3I0*+W{IF|1mXV^mhjjkYaW6pdqTsI_9ov8k1^$kJ_;R@kg-<Ndd{@A)|TkM94se~4ddyJkuw8Y(I+8kt~%XpojIMT)4XwlOnF8)`N+6}1(ysM^K~icK)qDuN`Hu$F076rze&86k=`md#4qu&qT=Xf>#SlF4YPGKMQ)rpi`HSZWh&R8g&qY(~~9jT*FSO`~jRrlzRXSlHIZB^oL*ts6m&WejS?qA1!zq}f9Sw#lkCu|~nMY?2#e4N?gb+bUS1vuu`YyD`?%F<Bv4k*LjT!rFyu5@U;O<;l9mC~nAcH)!ii4N7Wgw#6EwYH74>C8lkSSc=#+6lQG|hFLWl(W0~)M$lR!qiEF?v7*ryi)L+&v}<D6jX@Mui$x(;#YWU^Vm6~~l-i9&tfE0FF-2jh%#$gyYR1|%V#&1>nz3wJG*ufW*#avTG?u9?i&`;J2~s5%*fy+|+CtXCnuew*te{e)YGtNS+FFdP#?)4*t7dFk5(<qOO>BZ%G$xI$6k}Of)L~h%O_a(uqOd5^3d2^)+O|l=Y%5}wn-VgDww5SSV_O=@S|(buZL~(gYAG?TjiYNpsMx5ev1p3SvqZHK6{5vsYBZWE!J`<gRgJ1OC9z{z)y;A=T9aBbR<TrV8)DWmv7>Bj8lu?R$ZHzWV+d+Ut(j{S(%BOln5GokOlsLvWvf~b_H~%FN@X-{BANf3wNE!SMFtI%MztFd{OhlOzANuPoFS?(HKZw~5m97d9x#CuXIh4mwo{+4Z&A_O(^^(A{_HFl^X_C&Mr{frK^2nARA~lc#fpnbtw>^u!Bt&nS=P=>QCOzNi$xVCW<zRH$)iyTqK&uZ+!|Q0j9L;DGbyZXdTm@1#TATX)T3ae5lw`d*GK6awYF_Su_|JlL})4~N)ibeniC^MNNGhA8f}fK`nI7hwI4oq8>I)y'
        b'+W9dy-fey_zWdc2u^U%4sZ15VZLU;n5vn#eB&HAq5ll9SsWb_+YM}e>o87C*=_ZWWXvqdBF=i+lF=3SuCA5`=Ntq&*meg|uOyvJ8zWct)>4LemQz*>QqS%s3Vl^qCqRELR7G2!65J6<XF)Wm1K*};QKqLwy5S5A(7>Hz1qLLAlG({LdW=ye|Nih+K3=)Y#f>B=XNTy84l)?!VD_7zh4s0+Ak6HrORv7~t?&^o@u!u?<V%~0%2GRFj3S&{Fnv`W^h_B1-)p;gL{}&+?YC>-kw<elJi6<?7q9HCl)QP%lz1H`)Mt=96O*Ap02o=q7C6gAEY!MMtNi@icBoZl;K;>OBAY&!5qb8!L#i;{ICSj<dVHPYvgo;vGqK07;HO+MsX=R}!CPEmAVwr)Mj7&`+lOYX@DTzqLV`EB2#$kw>14BkKX^_aWo*P_(2{s~WpvZ{AmIRbg(IzF55oEPS-tFAx#Ks$Fjfm83ii+6Sv8bwyX2P<GvS3;bh@i<Bl*wqZTHM;W8*U}djP&aFZnR?c+|8xk%_3~OuE<oTl9DDe8j>K`iYZBuoZVnik)bA1LJ}!TP*jRa5Qxf2D4_~6VFd{&l+prb3qaEgM6u^)7>t%7njpodRg+p1S~fN{jF`5FizH(fixgB*qeY`yO|fGoQf(i{VQiR^F=ePWEJ#pPY4>!bts3U9m%F*6Rp!?QNYNUSf{QR_${Lh45f(_QL%QiKZ12ZjqnBjO3;66$am;HQC5>oEY^L1Td+%Gqi9=-tB$+7Eito$b$1TW={B<H{Zo62d$%6IWQKpg=MzNch8c~53SxiH_pkU_RvM@`#r@iccFS0R=$kh6~n9^)UqS+re2^Ka|WpiC2nI_9YlN6?d5JniXqiCu^RMHV9iz1O!sKB&rtOUWPQxddgnkb_dr5MUx+>J><lO(f4M$v^RV-rP<XweKdjZE0GNlOYzBP2wc4JOKLQK?L&tYap#5{)!~iZLY`N=*e5EEG{%Hp%npt><r>-q<Z>8zvM9wT)<`qeU}GqS9i?CFbVXwFboolPu7T)=fcdYs^<6D4C&lJ9MTbV-%VrQJ9pdGSVt#BLzm73N~3$U(M6M`|i=STS*da|IMaIF^Dn^pRT9z;GDq)U@8ofQ#O+j2L3g}S~a)s26SYwQ&y4hH%&=vNvE#ZI?VSw8cp5IDVuX@?9r<9jdHf;xK`N4jaZ`8mfIMr^H(bZ+8Wyn'
        b'SgP6@$S>~;vuO>Xu_nXX?MazN(`81&mcrVU*&kYy*-P0*tyFCZY$|MrwQYx4CN^|4b%M6X$+J2K%Nu-~6xq7Lskf}uP--@MVVnNWo<y}9Q*V~swG?f%TQZ`>MzNrgTC)!<9o)l~+g2+xdd7Oqy=F@_6cQGhs<sNnHp;=Z0=CUfv0EEP)SGQZ8&n%&ENe#DB*u-a&8_C!%FlM&a_@JcwvA%OD`?oSHw~$qMzI=0V`$Zi8iKNnQMT2JZI!lDF-aR~HjRx&v1=wIqXn_DZCe$MY-%=4WfUu8NTV{bsfv;mR>sD*4XD_(Q3YVsn<c2L6=>Ft8_llwYlTTkRAyE+ji{qo(Xefy?$+kgR{u(?cAMpnT8*ilG1Dt;MPsZw6_VPR^|@_ALp5kBqAMF3DA5{7GE`tv#x{d(8fAuRD;Co=LpBlvMvZFP)%$M2eQ4~d)>kyy3fMgbY^-{E%FWhiOjc&5%4DchXW5-H(`1bp+ha+oO&{%B&z#rN(Y0u-hD>DJ7O`lkHpaA85V5rsU^X^11rbI|8yJ{vMm3G3+d(Cw6Ba=v)Z3;G(8X-WMsyXcVv5Sf#Wu=X8CkPZm1_ik;-25SO1{Nau{E}9LQE;B5^bw(EUN+=ZHsM<wkpxIRyMXa#?_-})giSQ$+T^h%EGf&$`m%HYHX&8BBNO?jV9Vn6&kWaiYUbuwot`XYevzsNno)i*OklWxmc|fYB3d~Me}gfD=Dy$D>f(+R@yB^teG)Zjbm+#C8*ZLl8B~lx6Qer)XQSQOvXO$*(fBpyLFRQMYc4SqP8m=70YkJmfl#6v+rKjys}n^)e%%_kywPpY?N)Zn{65(ts2J0#YII%+wSPIGIG4HP^`;h(W7mxiM1xcwve_ZZ9`zTqhVIkO{uX~!)TiYwkZo0jcif25~&i#wHq5^rb)In6$Pyt#9IMt8nz;>6+}e^sx~xgO=>Kg8)zzuv{n;rSqo!oG-%n8My6>rXsRt_)fzS+(UVx2wFb2!Y-&piY|NU;wxtTiQAWiz0<{@gwHAps+eX-^+i0+AEwoidkkMNf(=|~T$rhPWS}a8x5({FY#B4<pX(}~9sziyDkSh&Xp;=n7ZAq&J+eM9HqJcDPMXZ|8n`0YPQL1TFZL~>)QKBMAEvSmv+f;_IST;>Wm19iWji{m`j3YFdlR+D54YX~sw#I_7NCcE<v_>;ED3cN;6pB_WGO~uo$!#X6#@5DV'
        b'8(iACY;$e7t0oO?jTlQ2rdeBVn{-nvY?f3)Qc<FfMk3K?Zc8%fxZ;*89*!<9yPa7{G@C)T^KMXT3Q9FJ+X-UW$&o2(5ipX`wq+Y)D3)3%*@cLx#-jphOGOEAn)R1AN?m6~r1P7ia)eP-+Jy=mODi!(R${iovueRuG_<L<(xj-^!j+Rnv8p09L>P^V)JCvP2%w-vEfz{E6&kT(+A*lb7}_*5V@4^P8&)+&+A5;NAtu=<*wrOQqeRN1TNG`IqJr5mqA7@4D9{#2O@a-qMYKR#F||b{wl*wVAehux-fhQj+{WvtcXeE{QK!1DV^$+-F+~MIDW*uKD5*4REg0Kr3QHP|MiWsbv_(cz(PKtSMH(YvEsPaLio_ANDlJAW6GW8SEGU|aiqRVzX_XseWUw01kfM`g07<r4sFNBDSgcT`qC&=uV-c~a)NEpiv}Gwbb=2M4lu?Y*Gb)g@^t(o~#>S&#NrJF#8YswU&{--rCTM0sBG44ZSduYCBqLKcqe2LhD6+OwSvI47_5D3sPn^avXrZeg-sw|RhWi7pTCm@^H|jU6XX0fsySdtFHWb?xnM_dBX4RWkQ!A_;rLgQLX|(MQv3oJqHEgV{u|^`>RvRR?B&}H0QMNQzG)CHp+VbWMQ!TDo+jeVQwaptC#SyU-nK4F78ygx8lSLMSjFA*oCdMSuwFa{_88T6+n?w;|M8+{tL5+&UlqO|Kq_8QnMk<qNwI(u#6g7>bStA-S#foUMRf^1Hn;RQRnY3FHYAZ&IP*oLXQ5Awsww~iUY->z8D_11aM9O3)Hpa=cH{G`&HrU3cOA!{DS|Z7|kCzJ@5@R&j)Rmd2t(uz^lGrFIqgdM&v8^V>QIgu1*9S#xP-dc()NNZUY*S?z)TWa&Nun9FWX8s^sK(mH*$YuoRTeB*stTgTjg3SV5{hdYq_MFYh77@`8!(Np`meXHcI#YAPUh*T7^b5djavmUt+fSg%%x*yO;#;|u~D|MYe`|6DzJ*%8ks_yZ6Hw9sS%Bcv~7wqVVa1HZH;2s#-h|wQ5!~$7BNP}6%nGCTE>d9YDlq*36P~Iq{IM`ipJ1nsI+J{JGXOOjY*4a?%LgyMUAmp5=^5h3Js)2EixiN#8H$KiCRF?g(5OkWFeU-ShFpSt+Z=wNe0T6(3?SR1#LEyWNi_(7}%|-);86#twyRVV{NF|(QQOBv{A5|QLtF7V{FZ|Sw&McjHXc3'
        b'6-65opwL<^GL5TaR>fMyM#)jD6{xgYHYmy>Y*>?R7A$13Ot5Vg6<ZjMV4$N|#f`KUu~a5XjX|(h!nRSBu|kx@w6@e#QdKh%wMI5djj1BqD;sFj14SVlQLSTD7TAi|+Kr0HZILx&Sv5hjZHX%rCXr(UG-8VsktQ){+aOvf)kzv77D6p!8xon4RBba<R*IRTBO1m8sx`Iv+k{pq*o?}>h@gXH&{)Jt8ZotsD?zr#D2=peiZ+tk2{y?kMPdl1R*IyoYQ~6)lSYkb)M(npP*I|>w$xF!j2Z~mh|wEl%-Bm3NLYx*gH|LW(Q6wT6B}s)#?=*K$+kAhtZlIyV!>lp6KH`gV`FMDY*hm?8ch|kjab;KM5x%tg0T{8MH-UPswk5X8pVRe0a0T@Z5vWawlzg)wFRm)S~fE^VANwq)L7WDGL2&iv9VaFw!~2tqg5M37Nm`|QIk|aWXWQppo>yQVJV6+QCk%yi&93^lvu{2Xvt7i8)H&TwvuLqijpEEF(WM)#F3*SZ50uvre&Fcl*vSri83WvG)&1MOk|T8j96KcN(5BKL6lQWl0*%d$%QgvNU+0G6G?>7f*2AiGEhWeB(abNRFZ=%nu5}0fCLOdN+TN-FlLnlN+M*@hBC66lN7O7h_;C<Nwj1@jAEj;!K)T66k5fxswj+Vj7b=2DP)5tsVf0wEl@_rktrhyl1PJMGc=mXV$f_-QAL2PMHQ1piAJV?O9t}Xw&hjH5UiDeq>Zs)RFF~}A>B!lw@#=z8~1OkD+;~Y`QCdv-nQPG(c0@An`fho6l}$?l}0TyMUzPd8VZ?{SQL%4lu{BK5dwxIF(|-f2%|uNY{3|_7J?FCh@)%rQQqrn>9^gkhLK{RsVQY!MPm`E8e*nUZBc|JG-)a%jX^}q2R5#z#LY%5XshKwRc@OZnAAa%0FbH~XxP||Mk$pf879qOrckETP}Z`HQLRjd2-IzornQSvgfT(3D;padB+OM3B&8-JMw4I>5YeR6Skwuk#S{R-C^n5GghZGOlo4c;OxT%?u}lgy7EEZdgIR_^lR#2iCX%rfkx64ol9EFjAu&cMkW7*&nIa^j$dr<Vyt`<zMlrEy*RvhhPV7Y(qBK%QV?@@H3u9U;O=u0duA0eXMolb@ODtYjFif%wDwAzCNi@Z``S-muMWazxHltOIu~jIBreEjptJKiiOID3+S~OLOG-^npHANXiNthwN>zSh%'
        b'f|SK#%?M^THfGq38qp?FjWVR93}PrWQH@3h8jS`Fu*FcOG8g?_3q}&kNX?hH=XVn=Q%zY`+E_sXF$c-Z;uVF{Y)YXKJ44p&I`Z>rOf@I@XWw&EK0hi!NGlM6Fjz7??4gPrx>71rUw0IYp)|-7Ooe2uMk)fdRx(B-Fr!5wMPk8XO`}GWd2Uu<5X7jXCfYWV!!%H(qfCtnDTJWe5=-T;ru*HWc9JA0!AVM0^K}u4lPG-GGC`4sEgELT35Y5sMj#pb+|8+)EXx>3OERokBNI)wEizKtH4NKr8ls~z#fg?HY9fr5#TcV)V$p0{6^s$8Wd$=E6qu04EgNFS#)#NcL~BMgZ4tJDO9UGXsg!|51vEoq#F0oyBnFXa`BBLsMHY+mxgB|)?V^(#WY)=B7NUSFGb;r!NvfKZiX&{zTS8H_2}GGH43(_P+A)+X8)`ICnN1{wn`+pq5(+3KlqjVsf|50Dr5j?g8yYq>Xw|e>SjiSqv8}S3SgMMXSc^e}B?YTiHAZIC8mfxHs>Y35M%cEhW~L|=vt*>D7%bW~v9fCz)s1R2ZAGbtHj=QTC{UwqSz}<TN-RQ_jk0Z16KIVQQL#aps*R#5(NRV*B}Nlsqh^$1G*MzS6&R+HCXFN;QG*F=Z5fn6MUz!b(OOAkXt9YEnMIH-Q5J&QD#fv^mcf9uYD#8{Vl5iQAxWcX#f@Z>X-yi~sWnAJU{XwjNRlEGWZNdjk_=g9wHp<a7RbukTO^YuiY1m>SYo2El?AYoV;VNGpox^2+ZAI`qRFgAG%}L0tZNmqt&Oo27A>T!8x)n3V`C&@$wb3tGHjMj8$q@-#h3)42q@9D7^+Gv7Nn-YlEWypMUb^+AdR*SMMaB2sx^xhjX_1E$rgywZIntV+X<+uj9QG!jBP|?Xq1p;8c8(}rZj3w(O{`Glrl?3pukcyC7FWm=0?;}vQ=WJj8<kU4MfqR7%L@;#i22*$}twvFqUCpjR>dXh>!~wnJ?Sjd6i6y1`>-#BVyJysM;$P6h?@wYhuN=h=|iQCdP>^V$q^yB0y~xjgqu$@mC^grIiV>B~1+hT4F{&98b>dY70Q3XehCaX-PtpY!Rp^A)7(0XtYIQ&}u0yjTK3YMueGZHZ7BBEEb~CqAbNWN)pkuX=J9hjT>OqlQCN<OxlGFs#%o9HVUv?MYhJtQE7x#M%dJr%-TxZV`3uO*xHSWKsJdj8&S2iQKMQd'
        b'XrQe|sMf?$WZOousI3-?02tOn7HrJX8$lvl5w(qtGg~7{Ek?F2M%fEtQ)wbC6-L%e6=qRwnpT;tn$Z?0+KW<Xv1%mR2&jn3v~4s~V-_PuGFXO~#TqnXlE$%Qs4-Z|Ns!u_K?a#jYb7IFMWbU$lMq<6Scu6+(ONWYTUglCmL#Ocg29;u2_jgNQfdt|12JKgP|CAHM%a*{W@;^iY-q3$hQlpEwG|X>Y#SvTK@@E)*tDA&CX#9~w3K6HlTv<nR+APJGPGeN#*(o`HTGSsV#vlCY^0&4iMGbsC|DXXqzNPy86>JLqALhgV8%)@M$lto#*HXbN+V)QX<(vB3r3<?wr!-_QKLj+ro^#m#YLkAF^d??%27!vgxQ25A{b1|C87a~QAw$?Xo)7}+KHuVHbYTSO*Bg@Mwzu5jcC<GSjCNvBqWij+R3)X7DN(?D#fO1D#fU=MJBLG7A-*$MT&`-+es0&F=;g>)=DjlV-__V7^7`tR*J<5MT*6uO%~YN6Ju;!Xx2527RJ#<XxcPX(j?SuQBsy>M2uQwNHk1E8Dwb4QKU7aA&`q3Ng$fVAx6ccQAJ{kOBQBCF_~II43SY_l-i1svm`;3p*2RdR7SD}nI?)GFo`IL0g{Hz6*iVljfkWfjg2yrO^k`Cks#VChy-bf$r~F=Q%smDB(Xy+0j3saq}bL?5|u@Y*(_MBWKyJ!O)_FMm9a^xi$=!DMH^#i)LOBuZH=)}XtA_a8jU8{*$rsaT9a8L0f@FO8ltu~#;|B+lLi7ADN(dpHKL6sv1u$>5r~$e)D#;Tnl*CWF{%xUW`jxzQBs=AO&E<rm`O&`(=^gHjYhDBOi8v&QB;hC(j_W3X@+68Q*2t2ps<F;B}q|?lxcyeqAX+zASr1{Ya3E%#YQZeD4{mSjcBTh#fpnyv|1w8BGi?O6^ceFtXec0#fvS8Yaz81QozI}2&|@!jj=>gtOcOcLWC&_Qz?rELNJWc8$@a(l1hwYMHa*uv@)pGCe}7hV`8+GlN6f8Su9D4D;A`Y2{C1sBNSrBq>P$~)S5JGQ83MhW=$3(kcg~pBvNRtip4=uv_z#uiZdk1sZpj$QCKr1Btjywkv3CFqDv%XiC}Gtku1$74Y8=Gh}hOmjTova0x1fLMI=~J2GC<<h>c@O3_wI#LrD`fk$|hyaxu2;-Db5FlWb^-n)2K^%E#~Ly|2c(7@?Cl<ksmVYFQ&S7|E|T'
        b'It|NiheEThsMOk0*i%s6_cq>*wWDH{SqO?ELe(30b*hWav_Mm-Oaw@HG={-C!q_b0NhvW#R;<h<X04RQ%3+kkAgz)Xw#sd_Gi|wTv0Az?BNT0@+g~hnW%~Vl)V67Du}zvxC@UK&t7T@%GL5J!HA$-!rnG9>HpR9)=0})EH!$t@s&}o$ubxge_CFt=D?y5iiRJP0bj-VAj)_95AgqaMi)j*T?}M%7Kep_xy?-a_W9C~c1vb>h3fV%jeC@iEBxNvBwPveZDYi&U6jNebYg+?aic3~4GiZ!#hSeJ>e-_)CDohA$TVKX<UU@3gTFi?dZn}rNTHgHa^0eOVZW=0t#cLLgY*w+gM$sv(RG77+XlMjcYAr!Ah)G7HQLQ3og@oHgY>B3m2FVE4jA)k2QEN6@B(!XrW~er_ZBevV#<%v}f1Ot=8pr}_&=O--lUhoRq%{$?qiYt@R*fnYCebA^sR^W_NKnE<6h(?Pk)$g&Rij3bNH)=Gic?cIHk7rJlmM)o@mx}(#P`<o#k3BxprF8FO=z+$?)i9*Zj&^lWRah})|5=L%4W~b;!GxyGbU-0Sem!-axzq=ijAU(#f>Bhgl7ERw_5*S<?n5uf1SN4xAeJS$Y~Ueiz6Z+914_68V!3&5T0i&Rm~w^z(S0W4AMAgp=`n#A*HfE&UO{87juml*1cyN!^*q%zg^XS`LpBIPu}%1i`vN`vQd;?h$lI;(CMyWBi&4z@NDa7jTTTcM2Kt=OpKY>UDuqAV3A8ib}Ge;P+DYcSyL^F)SEL&S(`GJl_bFvMCVLXW{OFXGR>kkqS9?6O-+*-MrKk=W+9}CQ&K|R-1l^(5|tkBcdL5J#begwO}S^CC}lGViz%lR(=>6rxg?q_V-=3lVKM`JzMhosy9<7QpTAp8qWx`u&n{e9z~$b&^K2;&^VXTJ0l81j=e}7y?Eoq;5J8_3N?@>Qf@OMkG&#CWi+`Tp-{0Kg*ap3<V-;B#i2o^DVcIn)1=?i<u(?9CSxC3}g^H+ky~eIcF#b|j0Gi7c6s;nhm2z+TyF!(sq@toUnAP@Z>OrDJ1=m}owxo<c^(I7%v{<mMrAR9Zl~Cp%sn0Z^Us4r{5LE#{%E1|JiwG)#NDdIg0QXM23CMGkBq~OffmRJ~?J%E-F0k+AqD9&K_h`xHL5Q&w)L2jvj09F^%P>|bdG)0B(66w$>tcviv{i1-^J_dTcBZ~~T!Ji8'
        b'En<djSt+!nuPw~lZ8ECp9$e(({<?f*G(qYD$rTQ1WsJOy<WDfVe$nm+ji1W+S`r>J#0qmh6m0)9K;z}S%mrCT#Cu!j$$hGF-gkDNm%k4_x;WI<dv8*yquFfD9nZNm#&tT7QDTM}L$LQ7s@}fw@t!x1a{{66JJ(*?Q^@H(t;ag#9PRg`bPKO5tcLcx7inULE{@k*6w0QHu($fkcqX4cDA8Xn8!Y)gWAYgLq3>CZ9^HvD2ZSkwnHhI2lJ@LH7O0dSiYM?+%5>2p9c3{m)w?gtxKVW<kyT<N6n@cB5lAYrH$Gx>GQ|0r^QT2%sKzO)2?Pk4F=lL0o@Ev)#T7#QpjCMdYGx*$-8b7Ucjs_0YB1w;56UjpXfQlOtVbWd@UIt_2434SaoUDe9rX=X+AZ;Yd$cUJ&#|1dQr06ryOTSu*-}~5>KF=S{r9!AJtc<gIcBAnWMufrWQJg)KgE<lsfH5~&84mj+qUf)zkio&%*~{+j`FAX^E~KWO0&$quu|m|C|r9|${m3WhN*3qODF|LYY5qucAb&-r1d-^;Z*aELiW3HJueQjLe4+K;|E`tJ5?rF3m7q2dF6Q<V!ztpgqYD3Ng-merJ6}noAI^Hi2QB6?#X5{iY!euY7~?!QB9hRp^^nOM*6nskmzdcqH3{7JFZGrD<GL5DotP_mK0*6VF|LVMMhIg2~j4QM*8m1%PL8+n#@Ba(K8jj?|3PsWQC9jnHi}THK}IQn_6V|T(c>N)U~8hB*Z2}LZ(S`aB6I5n9U|7FiedzDKjVYtCbV-SDVdDWR1GUK3jPk{!d;gL^i=j6Hum1#=jSAnJh&WzuM`ql{)JYiJ3^$l3<toS8M-`&1yE=3TMb}v9Y?@j?up@nBvUJWd%0P?&j2{R9i*=zs_f@*;^U%2BURJtZYiLs-rY!mRndLLenmrmeezAC7EntLkhzww1pJSl-ad5%wXC`*3njrV?|ij*xJcjHCl+&ZCWw3TNaJ|tzEL(lG28)17yl5D3w={+GP|ww-}}?2{Bt0wV{=nMHOQji7~d4!!b<>1Y}M6?sxiEQe>ok+T$sOG9rp^@4GC-z1)Pu3XN2yB_)v9)-4u{Xib0De?OP4{BMjjZ#l9?4HnU@8ZDb`QK+*@wzNgGRyAlgwFwr{t7#3Wt*mQn8iKaOMk{PujSxa&v8^WBqed;XTVgF%F&h-EmujinO{mygZ8TM}V;gOYNut=T'
        b'jFziL#iXjgTIB?7pu!ljfK5FvF-BV&)-7*hcC6bXwWS$@X*SzxjgqTOBUq~0LA16r8%j2zHVa`?n+P@{D{Ev*TPjUuQJYp8wl=LmOJy5$U5H4c)E3bzYf-CWvKFARjftkay3x1i^6vkBXQXW=!BjA<lrqrUDuy*+QA0?k&098>#?%Vhn>JCDN{w1pvo$f4KEsPT&7G}e(@Yq~q$6ZgM%2w48yZYnO(smnHeoErXq3&dW(<v4l>}7G+G5fz6hu-g8mk(ZQJGt9Oc`1mNwA{WY*N;#8o--GirPZh*;`d?g|V_WR5ld0O4>r!jfSi>Hfm-mn`&$%C^oBNYz>sHX%)4#TMaBLVXI<DqScC0t7x`1*wq_rA+ch`s11v3YgEW1NvuT*7G}oSHiKxfYiPt-m6;OCpZm7{HuF^*YA~x}jgrl=e&V}TY@2M-##U1mnM&G4Y!#bgR>W+IYej6Wq}eu`O4)2st)m-awUiqwHlmvnwp7@v*jCcm*2!qKjF#FpXsjBtNi>wCZ88j)n1dQi8ydhNQkqI6wIZ|_&1)LPM38GTv`qq0G*&PLWt0r8%3(&z&9a*|QyWoZXtp#-wT-GxZH!xDD#fg&wXr5Ok~YTHG8T+m8#7j;X*QX*Ev#9V4O%Udg48I4Rw&lVlCi8xTSn3wAzN0_va2++Y-)=$V`$q&wSuCI6J?VLM%aXnnQYmOu|~;FOG&F1B{H^Iv07nln^kNZNVW>usMUc@tr=M%m9kb#QLT-mS~f9Q#iEU^VxqAdVA_i?rXt#{8B9pbtR!k?8fmo=Nufg<Y-<|WnoP7~No|70+amPb%EcLIR?@>O45JiLiKVTkm7>h1&6d_^!zi|+ZLDpK)U0YtHfpgoHA$?I87-705`?j<GL5JeilR1~$7`~gVJ)Dq@ml22veQM4SZc&uWo<OotRZNurjoUinf#g7rEOJPQf&ihTQ&)`LoKvo*_z0Owkb8LZMIO5W9_$XR>UnWgsp<MugtyO-gdRJ+gLr^kzUa3rqpd)Evd4$f4psOn6*S~8&YjWv1yjpEQMoQWhG*=6|7lnP}VBgOJZAXNArbNQu4D#Q(0}%*8b9~1`JUH;bW48qLriy+h(C}yPbA>*7AgTT&fD26KL9`OewUMZHh51MT(PRix(?$ESR9Jb5}!A<zg$F8>ZaLyPHWxvTbCw=GR7Sz3!gj*L9TGL;ZH=y6DiZZWz#8yL49H'
        b'Hm>(>%%o!dZj{?7vR9jQ(42L;Om22j6l|u|8*iI!&AG(ZOj`-6>1&pfjf+MiDJvQ^jTM=VdTfyvu9()6+Ca-TW`>3mu@xef86ct~GKx$^3Q-DCv1=BEHVu<gUENHZ8~Js_PD)#4bIhyA&=#^(7DKIq={7?bO~@>5dB5_vKd0i{ff6eLRsvSV^5m*a>p`sK<ElilC1*3b=Id4^l!HozBQo5?yMJu09F&YY^AjYp(jyL+({A0@Nj2%q>TTi_Mtqh9h;i82BM1LR#C_Kb16mOn+6{<}h}4;+Ynz4m)xJgR?&$4y?6d|3krlpcbd8B+F{aUi8DC43n`G8Bg%o35rP^vJw8~K<Mn(~$)FO9XD74b<<cgWJ2Fjbea<Qt2h6)6f%x#~$t=Sy7(lX5>8IvYsEsPZsm?a`v`1{l6p1M$0L}pOZQjB0n`s(F!-6mJ&&HokX*)%H~RT~!C0>!nBR?$&b6GfSAsEW0l2Ey2_jjFar#*+~S-jZ#0qS`H}t*S9-$}*b*wKgbKDuY(0jTB5WWYmirRu!6oEw*K0HCkIKvsJ9rQxu^V#;uH2jaY+fO{_$18qqWSzj8snW>aD-AjND&TSh8rv8GnVY*AZQ6_vJXB4TN>(=}{_ZTxd-HpYrwZrf|9n*3k+uQjYf%9OTB18Ro!H`TnptsflalUj-5bF}T(GTU=*y4-dolTgSd6^g|+tkQ4xH&3zBwye{Cyf-5IXK8D3#XI`oaKMH^WJN>1(n*;G2(m)<@wTEPP^D(l)v_jQMo9VGnoTmXXoVwapqZqW{atO1V6bAnmaAO?v02@>Y}K)-#RV}`P$inhC3fFCH*Z%vsjSzs-h(QOeB8#AvD|jH$c3p|MJ%<F2&87EG7MmAMzI$A*~OyNeZ@nNR@oNo9kmtm&M{;uR4X&x$QmfLkjVm)kr>89Qz(gruq`!a#+V4QmI|;IGYnv|7^G;-WKANNm5ReGve8UxHmpl(%xh{aM%kNfQ52OyRw~7zLl&u~qh^_<lp@-ZX6vr8gvqvq$}<(U15#=x+P2!WCee+In#o$URxP%TMX{p6SjsB}p=z2@scC4a+Y%d1Wu|JntwOsLY)P`Fuq#+3!b}v*t+v{*%CR=ewXoHOOKeuzN-=3>1(_zzhTA2wn^n5haw}NcwvgLa#!F#Xty^H*X#-*=)h63)NgB$qZJM(MFx8tWvW#t1R@JK-fKj%r)mvnY0<$)1'
        b'HY+BDmZNPdDon;Gt!Ofe*{f+_*;%!0mQvJgtkF|u%B_$#*p}MB*$mMwgxc0h+9g{AnANt{wxgB@RA#Edshc7;5-V-Awp6w&YKSFGwx%VpNYrYmwk(?(i8iep4V5WnhxTmcn^CJ}Hf3P7l^V)xQ#QqH7S(OG+J?(g#R{acifN&wO__sjqPDcnwoS29VQHSNq^|77`)#q)6-KNnv1rLNC2L|qOKlrL8)Bl=TNP4o%XDp6%Eng2Syg092`RC**x8oG#T!wogqF&!V%iOhXx42u5vZ}Y62Wa7R9kEm$l8l&+H9?x1z5GM8)I8+Sdz7)T9PQ**{0GpZK6mk3dSXgY*v;cGP4RAnL$XZG?v(6R#OmKAgaV$7E>mgRGJ}WqNSE9D;i}O+hsPQBUsdtK^lW1VoixQDU@wRukE(&H8C?t*sO%6YkpC8T;_y|I^=#wXj;l?S@@fB*s`X=)iP6Jl)uLzDP*%#KK%E4ZP2Z>n<8UY)}oCj+AM5V#jI+ut7B<KrW<P_+E&D^Eo~L3*xHEFZK%<;Y+GomEk?$Wu&A2ZwM0cFnn>x!?zz^jjV7R`)vvA$;$*W`vSpJg6^XG*n-*(k38N;>l^arOlWRtlYfTgti)4#aM#U=@FsU?}Af~Jo$hIoe3ne7l%*~;pGd3xrEh(g^B(X*-QIw>niG*oVpXY9oMWl%_wF*T>1%(kAu!Cttv68W(#WJ!)mSlpFjTSbf(He^xjSLZ}OjyR$ViLm>V*!$?5-k|UqP8MxMHtwbs3r+yuuCN=L@{9^VWVWxteTT%DAOXA#*}468oZZujA2ZXnOTUUsR}iUDnk>0uKZinZ+|;in|#+csK%2PWo(+0Ya*JmXsk@x3S(j@g0&Kf77E#ESt=xkYBoz*G?|jLl579YyC?|rUAF&@V^{ZQBSwON#v+VX2%{Evv{c{saAqIO`+X`TrGI^L!HgvlQ)QWiY_c}6(PLsIqeif5+9EBCR%N!MVOo@CtX4G9{F$?(8z$0CY71*+tf{mukg=>{q}Il*8&MltLY1(lDX~Q*S(U8{8mkImtd>@+Nt%sVDYhxKF-B&gWZJc8)s0EEjBRXK)LOGiw5_N$rLk-cqFTx}C1zI0*iE(@8&y`Ojcu%yTWeY(Nwi=}NU+;gqOr6xgAq-JwW6q`B@rwdMYf`#)w3C^W}#M0Nkwg<$)q)l8myHT%&9G+q!T8#sM1)~BP_5gSkl`z'
        b')u<F&ij!<xW?GRp(WXtcGf-JjmTsC`Hs~70)iw&&QEVE?W>i)+V4+z;vP`U1G@D3lP)b7>Q50KQG;1VV5mId$q%9^XvYQIVQHdEwB^nDB(XFIS8e<KrA}d8vM$#J=#icf^YH2NPSR^ZB`7m{{i&SbV9&T*e-L24y*ppLM)l9`OqZGomM$@{vgBF=++iH!C7Oe<sBDIaGA!V%_8#}dJ+A9U3*6giv+9jJMCW*4P39V>SO{p+r8I&cB7>zR~h@uNcv21M?uwy2)Mw4Yk*cB<Fp`?~rOj)GNV#t+`^2b>$qKYjcEvq8Q{dY}YQruFb0hG|0EeWv@TmCw1w9z54YZVqsP%TD_Xx58qsYx3YXfN~o_pE9wZ5c^zm71AbH}+;aDAH80p+;40K&+M&Voe2-Esdn2Pu=~dN?F&nd0v)m<Ta%BYfXyHv%77Ixl-vJuA7<NZgL?>ArT~uAOD~CxEKmQ^`M;!hvw}RRgzhvWtwe4qD6ZC{jUbQu4KhgfS3sps}ZzWvV|)(VwlAigf^1|l2$5AiMB1Gh^?s6Xw^u{D=RPiz;(7}rrB63wly<W%E3aKnpuj?O-+KZYG%~JrL$#fZB4K#n5HWVre$riwrT}trC_Ej8AO$fM$xSr)?!r~XxP}OwxTx0Y-1R$qST2oVXbCtrK&cxlxiv{ji}U`pink75AT;da$8W@HHoq|R?>*t#@5<28%0>H8&wg6#<dou3u{I#7?vf45(RA3%}QogRgx<s0w+$%s7+|ZWo-&d{K<JFvo@nFqb#6lLfL64W-?|a4Na1fRIt`H6-LI?8Z{}gTV)Yy*p_9d|6_l?<Pxn#k}I4|rr+0Z`To0W=~fMBY;7@(vYTr~sw-g_s3Q_JNw%@ABupkrWR0|HEW~Q8Sdv;zEYx9JYQ$L?mXjM%QE1rIX(G~UH5P56Ok-tHma(HU&1S}mOG6WFZ{u5uDg7;Vq%@-vW`@z`1h7uFejm^CL;U}A^CCn)dMC0Pf8-q%v00>&%T{YFWlL(zDw_(%ks+&WO2(LJF{?6DRyNFyM5I=eYbLZ<(HhiaRBeq>M%pWA){SD(6q_Ze)v>nGiqUH&M#ijFWVMZx88wSqG;Kz#7Ah)@qS0zK8n!CfF;s1gY;C4(WRf<UHK^8z*_P32jj@Ai31t*XqP8N@v9zYzEk$UoTPBTTSkh}usMfMuOtl*gOHGMpQL7bLQ9@Y8EL4^<R>G#E'
        b'X-Z{gWRlTPY+?i|G^SFu8HrSDXxL2_3u7^v76pqNLAH?+rZS3*5})m^g{hmBZObWRSh0ypExx95WcT;abB@|+G$}Pmkr^<f{QRHMtoKR86@vvB3j$(?>uXx;B}~>vmeqr88(KCAq*$$uT8&D=si@m4Y^D@rP?H*sRMoVVf~c0lL4w6eY8kb(YQ><zn#D{iw%J*#&`Skt29jDMV*-hrNtt6LT4jjEv}!g@Myye!Nto1@*l8w#CMByCwIFDcHmM>ttR~u}Hl`Y(Hfc0v6^lucmQ5+7#e~5Ym^M-@)xZ5)S7gOf%$k{I#+e&wHE7z@XsE%BsIhEq8pf!sg^8MtR2H#VqO4nNmZHGJRRy$~l#!&^tu=%D6`P}K*%gZgG=&yyW>T{W6c$XHsVr=3V%e0NCM20`YelqBmZIBM#U(*mw1%RCRuZ<xiXx3rn?{)$B!I>yZK^hmR+Ci3wHqZxCfL$#pXXf?G+M+)qSS3;Y9O}7v9!v@npr}TD^n<>*s4=)|9ijJaxp@gi)@;ZEwL%BMvbwxq}7ZYfARnGYs#f7S)~SL7SR=rtj&Wzw?(<qjhAlC(2FZ2x*csTvNKRxlVY1Gipp$O*v*vHX*FYQjW$-8%u)@C&6_9<Mqo>AwhfXtrBiC6S*?_fi&nz5Yz&c&sapkYBDH9XYhx8g+O*ARV;Go=Giwr5n`qj}OJ-=(1!Gc1*+UhyTE?iVEsBkzDmKxwlG&)$n<OL(ZMLN;Z0q^$dTU118Z29FgH~d+n`$v7rp=PrR#RcJEt^zZYeiLT6w;K^VUpRDY*r1TO(xrH1+}qMG?g`!*|e3mt%6AmC~Z}<QE1sVDm9IxT9Vo=uu-Lemen<lt1*cUK}^coY_n8FW+>EVklRwQEuz^<La?o@ZA~oNHl((q$+0xGEn>~9WTX@n){4ee15viMBUWvwMU70#Q*5EOP{osFY*y3>Q#MfBP}QlkWi4#YjGD1nv{=?Gvs-H;WER0&TD1*|*vMf_#R_F?R%WKu%#&uIRush)&9<ckt7a9p#S&~wW@b^gD`Oi;SjN?{ShbSS+A7x8s7qj0!M4@2MxwM)qSh>Jwl$#JMzmTrv29~SYh>A`Ns+Z0LqjHsqg58zwy_o?S~j+j+ZZ;*Y9k4ZQfym6wv5QyOlk^QCNdjIttP=KimDcCCN{-H%R@AhNNBNHBDADdsMSWS7K$<&wk@$^MYf_X8jYhCi&|95'
        b'5>V8p+On~V8L618+b9$mkfJTM7~2$@%q(i8*tW%Js%Fa>YD-3jR--`8NgHIgYG4wq%3!9gwrXtJnX6$cC>E8Pg&0z{*{c-6M#7D#rV7RywhgN@TT*PS($$FCQL-v*D`0F<TP<W;Dz<GXt%jyGU`VXZsAjT&NVc(UMp7dbVzC-xO$|b}TGXPj)UA-VMYN@DB-uvEu^UnwDOSNYn$WgUA|<v>t46V?+ZCv(HZ6^{MzUm$jg7G;+KQm91*~nhHnm3D%S3G?Y=+cZTPlr<VykG{sclKKWKF0wrfO`|t%}8F#SCgTG?lSJ2_R}Ds$`Y1whJX|V%AXGY|)uQU<FyBQ#5N9%&m>KHH0i}5w_UXjbj?IV`|3HsG!3&K@x0jVz$&<QMT5MT98n!nOTb46;x2v#4)32tZhc3stkozk`iT#+Z!gW8Y^hE8%2vos*1&9Sg~r^HHB>xVzy0<k!-3evovc_sMaeRMQvd%lC7w%ikmFL8&ufDu|Z9ZN^DkaQyUcpXswFI)K)AON;cY!jjB?kWicAjt%!}WRYjtt$!QrhBo<*AG=@@37G#RaiBS;{QcV#yYRscyD@0MUMJ7dsn2Tc#jFvMfOoT+SB1~AZNlA=aqS`j7vKt|&g`t*;n#N5LB%5rSqGmQgvPqah8*G{}P--^W2(uED#stL_luSmHF(WCaV`5UVSkzHQHjNmKQdTsjn?}`*q_k}YnWjl4WU2tw5sFHgixicU8xg3>FoYIT(G<xvXx1?;6$qM4B%)JNMhP*bp-9-Z28au6mIOl-DM7J{NRdd{nkHg4MG2Z|kY$9Wib|T$Xu?x1H3%vg*kNTXMieUrA{2%~BSsM<i3uSoNQyL?j0l!AQjwIgK-IL3s7o~sMy#uBQEZUSMX<4z4T*@@QpIJ2jL`}vvn&)gK!U^w%%O=y($b8Qg)(IXi73>WC^U&CttG6KY-q7<OpUcsw%E4JF>Gy(v093#*tM#KRw%}xR>o>HnXuJjsI`r48rZhQjf)Jew%UnFloAvutpsScD5*7~D?zcU#kICAlTmGqlv^7nHlslll@>KbRTU9YZAD{N*rbA@*p?PHGFmo>F=-i)VG$${v|yN$j7(-R1+qq>jYSyIqf|sxY9lhTk+M{4L{MsEQiNMX4K1{&R;Cq#fm>=BB`Cz3WdyQ~EtJh_X4s=zDnO{TRTiZYiA2o?Dm5mG5;iuCMzt1_HVkU9G|7^p'
        b'%-Sg0jFnlK)FrlxjiS-D7&K~0n8w<Tv7*J2H56<H){|<ns*Py1Cb3}D6^SY}h&7_IYK>7=#?(=^ih#6QjZ~G8wjkSMSgjf?m^G4(qK&j@)s3;D3lT=6T8hb7+Df7-iZ%^IRx}$WV`?fk64;2^ELM$1D?zcbjg74vSb;@qVzQK0mf5ICWd#zZD=|vVS*r@g3KZDYu+kf9DYDQb8(7-Wk~L9VXx6J5i)$FIqZ%t3(O{{R!pXH!wOE@Cwj(N;EwZ*#DU73HtQA61K@$L^WXfdCENoiDWW|$IXrRhygp8V^p*0wzB#}{@DK!>`A(Emo0ZmPd7?O-c$}(xFWUXYav9uIzN?4RgHEo)<QxqdLCb5}PYZf&TYKvH{vTYeEEKCxltR}K#ts0|6QKH#08iGt%*2ZZOiXecNQ!5sR+DsLw)D4i@M%1lYR@P}&G>VH<Ya4B&ZL(^y8YI?Avn*oRs}_xIOtP3#)uSnjD-_f#3dOMzw#}0jEK+Mlw3Vz|7SXntkrriQ+AR@S)JdiljTR`yttm*6g3~c$XwxHYv|83Rqgupl$s%R8qhzg$jfFL%ZKF1=jID)XS(L?PDNU<pP*%aKV`8=#kQ*f{Wk}c+uvXGq+S-e2MHVFsL}E=?mZJ?uOE#j0t+i}WWiw)oRw&z6ZCOHuv9(~;n-t9^)D+Ze*o#&)TVrcuRw{~(im_BtM!{IyMzKbMO{6STTPCzy0=6q@7HKPEVOG&?YFU(QqZPEa1sbz88#NnIlx1wxWdg89wI<exvSVsZu|Z;psx(<7qDyGnHKwu_!fiupO|7k^u(67wlCW5{7R@#`#-mB2S^*hGBV%HyvRW-^W@(~hXrmJbAfTeEh>ep)j2l?htZ23<w#llQXhbxWm5PgFRf^T1wv$#dM%0>(QEZz;ZDO=kVoe)h+AS0X6^#*M#jsX_(F(&W3e8QFGEyiq(*+b_n=2}|L{_ZI*-e^TY6)hbprJ;p#bzkf*;$DaVMSUt*tBb7WYk+0q{gEunOkLIhSiE$HmEFZu|~0BHA#zU5UMS*YK^p(F}5%kLWt2!4YMjMMMQ05Y-<)WQKLyD6$Y?ul$!ylFh+_~6Eq}7i6|>#wrU${#Tm5%m{D1^YiQCI#?)#tRw_+~Z9*1_3fQA!DK^>-ts4SSSkRU=v{j90ts7X_)K=LoP_mh{Nv#P{wH1q4!Ket@X0fQ&f}qu+wTl%NHBm{8VzI0-'
        b'MP^nNOx2o3r8dB5$&I#%)M~+4)XNr$HY`?>tjQUpWX6kPilDWzTSG0e4AzTA#<5gpYD|W-GPXlt+ARf;w#BtAnL|mkSXOE_tgW(}6s@wbQ!;{y6i{tbN|M?&pu}w&(H6vN#b#C@p(=`{BvM#b)Woty43VP{R>p%&+QmkQ+Kp&2i&RN#C8<keYZ}IlY;9=UVi8ejOF^PbMGVb}Nk|M0GD?|9q9Tl%H4{XlD5VIs7K;i}N*h8^6GfS#HfD?lu$Z)B6G<}IXp;b9QzRiaG}~gVZ6$%4B4(C~AsSE=Z4qsvHC8H!#?e&G6^%1s!Du#(MHz<48e%qMQL#~~F-a7PRAfw%jiVMcSjiMrVA&a@#baYsQK>12!75W0h_ee~f-Eyq2}njGFoh{ijS#7;BvflfqP8(aVxva0B{8&7utq4Xn-z_*C5bFZX_9Ezq%ejkBoQQoNlh|ECP2xV1c)V=g+xfm8A@7Bj8T!2K+`Fh6D2YzV3^BROIsDFtZ39ECN?P6jTFjh2uW$6jA|(<6GJ7kk|m;yRM{4yNv4#`6jltFN?A~u8e-TpP?<8#7)h3vjIx_3WU@u1+N4C(Y*7r+ji|I#8(E4>vodCAOqnKSB51}dG{s9Sqf}I7BV`#ZY^W1dMFzzbl4#2{G_X*#nIxvr5oIQYSffQUCLtlFg2hD2hBi$_4JIlE4AC_ip$MikQGu2;h$14`)+DKoEk?A;DM+di%&{n9#THUcG^#Y&7Gi8`NC;GkF@%w{QH=y?G*T6k(uR>nnXyD<VuArgm{AELi7dsjszTVYij5*u1dyf)uqHIfG*L(*nTj<{77{TsMhO~=Lm0_~l5ECCiXy0`Dq$F9j8a9BnT?dNl%~j13Q;u1QAtKY7}%6FNiniEP&6?x7)&(MlNp;yQ36;>MA2$t0i=}L5fervF`yDHMAE@B(Wy2xWRlb-RGKu>Hkg_<7MWy_Aev=SXw+?sQ!Q+y#!#${Yily5hNjV0!L2E6ir8$?VQHm}8&uS7GSu2@U}`jy#>+`sF;TQuWX-iCtkjcgWj0MPnQYccnPnTzaJI^6kZOd{v}{3I8Ko;4Y?PprMw3{k%R@6}B%q2mCR&oLD3+rFRZyZ*#EqqyAsU#?LP*<VKuKuRCW?WP6ojQq5os}?##9W+4N{a^DoYdvGK^rQDKOGzk(!MfB-xQMB8?RmFjT^WX|jt!DKa8SHU%g$(Q6DfSk(s6'
        b'X$^~PZKA2B(ONdhf~}Edn6y%9CXG;0Os3MyGO-q>NNAX9R>N$~MvSpYWFs2MSlCk0t1_XRSv3(>5?VnjV^nPwO-ZbjfQc+<#>BRg$xO7NMHrE05+O{8A!u2$LSaa>X=0g8GE@~Ppp+>DY|>b?#x@EmQyDC&q{_-7RKcS`V=<tLnAoscC^aV4mH?$PXrxh%W@{`986g!#Y*{h3qgrN~fwn-%ixQJ%7E>WuNQsPTi4amofrb+agc6M-7HVTqm`g1(1j(uqEhIu@)@YkUL^5V25VJ(6sb(@8M%YRtShQ+1ZK5MV2C-PyjiA<shHRr^NMeSH%)@3=5E_EeYekZyRAMG28zG^UY-KP6Ng=dJB}u5+G*}IoSdC)I8rcY=R>`zcY+~506qb^(QA#kWSs7L-vS}tDw$PPnmdzR?K}?ypwMN@xMk>{fnx(ARs#^lKMQs|=YQT+(R?%#YrCTMnQ)&saCd!*L8*Hr8SyN>jB-*xC!EGkWZ3;CEtW!`cQA)v55=Nq;t)SR3CZx@Z%qtkI+iC@1tRmZJ(T!Ca)K!gRTG*|zv{=boMX0MuSgmc1MmEu?wWPHY7}ko>s>a)FC8HIolvElmRBFcBlVed?gvDw_vWjd`S(G&vDm8%AWX6)Vh^oj|gKQ;iXf`!PMv}?`jisv++Cf^Btr|9sCL?Jvv9m3yEfE?68*3FwvQ|vZhRK$SvQdJfv5ir&CX%sKYO%J9A)``aqDx~#MYbr~DlM`#7Pc!)qBf0a#>I-Vq{b;0%&m&8YT6aFTL!d7Wo=As)mVtuHIj=Kl-pS>TP38V+hbc9O(<%jj2lH!whe|UEDfqG8(1_&gxe7dV!@)>F*1^CCMr#6wlrEcHYznn(O9x#MTrzx#KPF3$jmTO5h%2j%?%~8qD_qiN`V@tV+FE<Q(Dw1n6;Uen?})NMFm??RyCrCjR>KeELw{iqKhmPmP&wI87ipTZIZPWXtp*jMy#5Rw!<xe+M<ZI#1lXhETL-Frjn~!jX*0gi)<xPsy3r-v}|idvZ=O^YGSsm#WIUVl7nE>T8l=hn<XWwD;pTqMll+(Y>e7AN;L+IR3&LFY(;DqilQ}>ZHj|zWT?TYv{Y({%QiMOq_q@8NkxnZ(Ueh>VltG`v>1|riXx2`F`~*rQc%(~+R{}RqK!r^gGMzJMvY}<Y*1vWD6m-A&}b|~GL~qICL*H*noUhCD$8b;(!!J|6iW<b'
        b'wT+TCgv6B15hgTaCfG3=N{V3!QG&^m#-fs>kx<%%W;Kf&Vj`0!g2@|738;w*Stba`B5EZpR*DQ+B#lXyNoYkPl8kLd1VMq88YEINGHWwaW>B$eiL#Lj$dyS=n{61>L{Lizwj_~>qgxgvY*Px2jg*+tC72k9O(vmZNlb-lG@DtB*@#*aQrO9&)Wr=Luv0dY(nd&`Y-pf>ODJZ>QB9T#$U|m|G*yZV6c|HBRD~lf!%?xaDUoV3F^V>sDUyw-#bA(@T9BzlwMA@1w5kn;S&@ut#+jsu%0}9aYDG}OLe|=imA0$}Gbyta&8sm<2&Jn?wwhKpVQ8vNil%L`P!wp2!IG*iV<xe!ixrJn+GVhs2&j#U#*IZ}ts0`SsJ2ZSEse5UA}Jd|qZ(-@D1j{|(PKmrtkTUYEsBjrG!WJ%X*AHI1|wqyjiX{iG`6CRh6W)<5h*P#FvTdEh?-Oy)MQej3X&>JY|K%zQdF8P8qv09#*K?fXe~vEttOdjB*BfWR)n-#O<Fd^ilWBGO2ud?D7KABu_a0fmZNNzv1p>v7=onKR8eC{8IdKi8%B#72#r~#6lB>V3N{K^38cmn!J{;k#!RG%G&PG8Mn*Q$DH90@(qjoxVvUj^WiYXZ1j#DNv5N_dGBz-#QnYIuMyS~`QkzN=iBuXWs4$iiw#BAvMYNj6tW;xS*sL<KVm3{P!Dd=zBx#l^HZvm>noSnQ0;VM_+G(MtB#|u?nJmF1EM`JL!l>J1DA)~SP+E;e5n`ycYXv4|Dm61jDWNeNX_=Wxnkdwwz^w_YG+H!NGLbV&MG>)R)RJ38jV6kq#<E&w#8`=&7}Q0Xl#u~TM#)lW#hC<JjL^|cWSKHSl9-XB7BMp>Qi_Za#G_d;v}~Fv#FmOR8z#aMQq5vfv28UQXxWq`+f!OGK$S3yMHY(~)lz0y)+<J~#S>C0rUjzL#;m5XCN_&?tYcO+v9^m)Nmx;_LY1<bSw)&t3Z&9ur~_iDSXPSA!ZkA`vt*(w)}^Zo+XAVCfg=<$j8-Jtip2|C3d~}&VMA<FY$(lJ1x%Twgw3mL)M2Y?tl1$XMkv{<V^-U0Q&!rBQCYC9jUx(erpZkf&{i!}ZMBIlr7f(RMX1zbjiQmMC=iTPrexY_XpJz4(@{+j$Pz6oEe6PvP|8@O8IdGOshLSknH0!lHd-`Bgwjf~V@4{nQdp}KQJPtdkcc9Rvo$EJp<6OmD5N%v'
        b'S(w%+*tAh%GHjtT0vim9Nf8QcRY;`Fp_;ba6|uI)wk;8;w#3?NMW$Lzh@=|HtZkx_%#wv{s>Dp2O{Rj4Ya1q_sI-|)L1@*B7|gPXsRG1eutf%{WR{db*`pe0EedKR(8@$2#ItOf5;7ZB*-es5Nwp|!tfGyrVO4^#6joN+j8u)1%&nR!ro@O17{M7WM$$#3+Z!^%ZKB#tO2ceS)Wl4IZ7kH%sgz|lYDp6<l*N$AQUq*9WSS{Pij6gBX3WM&nY2l^5*ckKq@tl_Axy=ZX;Tp-SZt{%n95>HAeEA)*%_kACY7dBQ6#B}un{uISgRW(QIxD^8xvus4U}1%V@9@jb4j(fO>1DJ$)Yu5RWvkI5f;XS8)AwpWf`#+t4$*m*sP;yw%KT`N|f6&uq$II*xJQrS~e?VYZW$VwX0(*Hf0nx%B<Tf7^xPuHVWE8)>7I=WfW^|irCeSl&xsgY;9OmH8D)uieSxKWKFOOQ8uBO42`QYwWBtojg@O*f|%8XsBDV1wkv5<OeM5iF+zsQ%)*#z!n0zGMzbg@1ct3!VwlZAs|AQDir7)LVwSX;!L?g!0&Fb77S)R|O`xr$tdvnm#G7SpET(E~)Ml-g(zTY-vsBoPqFWPU8$j5q+ACz*O3ez)GRdhESxZ_rv9`3DYcW{VDVjrSWfBcdOvNy*nzn6Q8AA$cX^pCljf#s{O-Rd2WE)D@s%(v=Ya<&GM$An{(<v&<woMkS8)I#>YSC?sR+!d?#TzJU*ie;inueAeP|^xzW)-rGqhhmdO{lEFY=WCLV#{R#5te~PV3yjVF=8x%w#jW#NwUpr8wS<1t)pPtjgppFqO@aKnu5`6lFBVctX8C?3`Ir)q|j)KXw+>{1`wkpQz+R~t+u8l0h>~7sMd>WBW)E^Hq9*5Hla<4Z7RW8wI<b;ZM1EYMs14~B~~q{DB8xg7S$0DYbC6fHq5g%YAH3gBW10Ip^0qkFzDGVZ9*khQy?VUSSxL*HLV(pY^^bE7}=$@DP<!<n=?k%GD)#mtz%5orpap?S}<+2wxOwtlVK*=tuqydqPEH!v6YI$NXj;wTNR^fO&c1rZI(vSV**BsDGIT+451P-vs%EBskD)8sI9V%sBEG`YT2@lYi4UnsHoc#GPWXVX|YX<WR|rnX_##rO)7$_D;rqRtWs+l*w%{#%|$Y1+hrM{RZM9Ht%Yr&VUuY!iL3@zvZFAiVKT_EG?r{D'
        b'Hm$U!n$XEMlQUI9TBBhiG!UAqO^vjg)fm{V8cn5JEs$##!)mK(O^np7md0W>qh&?0Y};Ck7NXItCZ=r_8rn@PL^W+$s}{1bR>d;1m@Q#g)wMGznyo>qD;q||tQI!bHDZcO27?+(*t1PV7&RLjqeN82BucECH5*W@%52oyjH7BTAy_ss7~2{w8j^`L%TY<RP*X}_V3lT)irApa)rGB!k~TFov|Ad*6lrQw)Kw*$5*Q6^Y712$v9oJzYK@I*HMTXjEfq*siH1W)vdvi5Dvh<VtW!o*R;I+OYfMC0vVzDKOKDcf*jr*-VQs2pr4=<<L7*#S&9;pVwPLlQTNbv>sM(nTjTK3yDK%_WkSt<`Y>;TyYNJ`DiBYQ3Z5cL-gEeI}nAqCW8KT&<lMEQ8N}{BbZDh95Y@1?aYSFf%WZIOYMv$$xh_(}It)OfxZHTsl$_&yBtlLqtjLlk^lxk%P+L=Kuw$wJQt&O8bO>ApoqZ-(%*;^>sYScCjt1>n#Ek#mnCbbx1LlVf!v5Q5qqgxscwGv4ftwyo7ESAY7Y*NL9WY*D18pg(|jgoC!ZAN6ZGPV_%Ds5<`6Gav!F-&brQ%SLnQL=4l)@2(+TFjxPio%VSRW`JdX0r)eVJ)(;Ent~R6Bf;BMy0GxlPqIIqRm*=qS(tejZE5QQMSb?u$soTjGIYqR9M=Hv_olzteVNRQ3REvV%Vl_q|vKmYROhBVl`yjZ4nx=YB5n_#x|(7D5h)`8j9N%*w!tKT8*H#qiQXgwvA}oi&0}}tw!3C*`|@3Z7PKcAq8fUt*lFBlGL$98Z=WXBWjH)w3w{cwi+p{WTcg0OEt1X6D2Ha#YV|vQfmN`r5c+nV;gKyNu<z4Sw^!dM$xu5wjfMOnww3H87-wUV@hnzHH%8AnzWUpM!`ghwze#Z7?!Nnlu)M1V=Dy=p^0LewX7AHS*kUbG*TcLA+ZM1nAVL{Xw1f}YY|YZCRsMhB&7niBr;S|LkhsE#wD>8Bt~Tx%+$@BB-0`@QK)E4OBJ(I1rjVGY*?*hYBjWMR#2_B%2t-mAXdiGYE~7AZ6r!2jVQLsvTAKDMYI%YLu*70Yi%MTm8F8QSkzK$R7oa~v|5d^rkS%=6^5;br5amgji!ndV$>Q#ZAENWHrhauSgd7M#H2{fwzDOgji|+}R8(vhHIgd`fu*+6Rw7evwn1vaTSzv7*wL6)4BEEMq%}6wH8$AW'
        b'TG}erCYX~$B0^}%jSD2qWhn|sMVUaf%Sc;O3T#-@6hcc08Z2qFB$6zc%FL0lpjMzwV$jr(rmI<{nOh@jHqvVrv_-8!w$ZkYsV%6DZG&uVS`D;Y8p&9uTVq-^8rv4zCbEkLLP{}FWere~h}%VDWT4pEjiQ-tG>n-vQf(VDWtp~0%uN-Iq@dJoBF&;Ls+wC<O^6#7#7VXlC1|ybTT?PwnzCfrY|*Huk}{B$8qu1Wv}{=#lFgciTP>)9siB5YR@-XAm})g+3e3f2HpOfx)mWBnq>ET;+ig~s$c0#=8&=q+!7R;^%(jXw42vSNGb&1$My-vjHW{$k(ruciFqUeTq|{)m8j{wqZHrqPEJ;B`%1H{DZ3$}4BGGJ72&RKo6(y=R6w1^Uwl!^qC?YitTWv;G$_+-A#)+}Du~|0OD_Gh!v_*?pq_$>FNfK<$8yd3BMPp)&lWi@uv_>l!rl#0ySk)HAqOofeHWFJKSg5vY6EdQ(R>USXqgG|I6=GJhC6%m3iCIRL&6%j$#@S}k6jn8(R$5_Lnqo?e1sP1J%4V9zwoDmh+G&);+P2zc6(wfU+Y-#0HDwf0l+2*4+NFvbSs`T2DKbEkEw-B|qKg$JLYo<ZQ7oE`t&0_+u`4oZFw!*AR1-uNiyE>t1xX;9n=)maF(Sy!rm2|5Cc#WA8pcg1Yc#-`${Qw-$k8#7DAZ)OW<&;>N=*!sn44I}+hb50EJ&z}Wi&}c0!vIwVMZmk*%X5;+hQ!KDXVQP305*n+DvN3vI!YmRw$sXHq;EXZ7j^Kf?EZ#O^G&{wxmSL!nSEGY^Ky@Y|TS6Wwne_R*i~{6ohRW)kf7Cg3&>yXwqqHsI_FRiH&9z15H_msZBC1mS$vSSqh3}WMyn^rIC_KDQaX?C9nfFZ52$-m9|Ngl#66#8%8QgG*PW;D-tG@g>2PiR!bFvv6izdY?j+0Ygp83*+NWH8i^rUqR~Z~NR3S)W^D}75w$X-B_a(IQDKc~jR>|HYGk&|Miio~%9M*1k)%<vQLv)30;aUtsbYgcY?=~<q@>MEY}u)@V<}T=%Gj3G78W9iTPqn2R8&!mDrB`N$ZFY@T3A_>Of6extQOd!#<W>T)+W+S%L=4Ks{m4|rA9GDl3A3RZKg|1+MsNfC96|ql!%y$)@h|R8f4m#Z6!!qDP)O|Q!KMhG>X(}HcX@%CSuxDW-S`aCYr=zTN2Dtj8T%?MQSZ3'
        b'qZ4UFX=Is}j7w52BGt6WGHPZCn$lw%YAc%DriP7Kq-vtjTV&cZMOz7Fg<4|Oij!7_dr)zisZVNlyHs(unh0RlRW>%3Wf?HdLdix=B{Niv+EWOXu|`d!ZLwQpZKRbeV@%sd*=DIQrqY&LHde~bt68SfJ0WusX<0QuQB=&ukq8pYX{E9?m6-`^N*W_o2Bwr|OAu73!oZY^A{n%rNwOx9jhkshX^kYs8zVx&QBcxjXtbM5)-?vK#!+n<Wwcn9Q7RDDMI&ocVWF^Wg^?t*RFx*Q%-LABA`v#m&4MOU#?optN>-HHMro97B}77F5t(R<V^q^(Hkpi(Bxwt6C5@>|S~Vu1)MbcF*sU6-Xf&vnLr_TsLYm1)kYi0Kq_!dxXvU00$s!<@YHFiWS(X`u*2ap-R$64DA`4p&w!u}}lWkjK2C{1ivl|&`#;sdnMF_Upt21JoHjr$l!zkM@rprM!rpXGnOB$Bew6$htnkGdy%Ervnl~&PIlN3stESfU1C9rL)8&RsLtp&El7~3LQ3|3amu_a}(p^&weZDSM*ELPcQmdj&dY%Pkmw#}H9EizezHj6-PP{506Y7$YlH8Uu*ViRelvqr3K7|K%E*qLP0OA)YCRMSk>F|^5OtuSWWQy?v|t7(B$k(su(jbhCtt0`KVHDHi3vu38rO{|*5tr;sM!)t1dn=Pp}rX<GHRVKw16ll~@u_T0x6lM^FiiTFq)l$+~s|L)`vP`B%M#-3LY@%VJS&&A>q|(W?ty5;BH4Kv!D;mmR)JjyNRYGe4OiV1Skw_u5Qy9xekOC&MVj5=DGKN7W$VNcPLPlw**)j~#B@#AT4U&wY6jV~8Hn3$Wsf~@IK|*C_j0#Akp;9YE$jGo}YZ)w&B$1M3GG>gFV3KIf8cJ9In<mCKW|=9H%*>(^CRvnVixirrLq<y(k(x}2vqnrc1f-RXMVM<MjVi3Rti=Va1z{~MnMT-Bi8it*tfE?&T1sg%WFW}RjA9uTh_usTY)01Bvr{nJYBmVTR?$+DQDoMeF>Pa8DpM$|%F(u&XttwmV?`j!Qd?p)rph&xw2&c`EX+x?ZDTV@YBNfdtkV->qgvA{S|r%D^0&>eH5H<&jap@~h}%mNY$V%OVNBYXQ&VMZmfB>?WN9)LqKsCH2(ihBYf46CF-1nySu0}2V#$gtP@`p)XqlAM)>zafsI8f`rZOViRyAx@GE-<%Vk=oht75Bc'
        b'g%GoCMF^TUwTiN_s4Hq}YQ&V0tp?2`*wQ978)+o8k*$+65w?XZMJXFvEu^f4q%3WXsW!06qM1RYh@%@!nz5}`6IRHZWlEM2G?Y}<YBni~7@$xxu&mgrX3be8HZ`Es)s&-RO`2JaOjZE3Hnu^urLwBnY^98|YB6nNZJ8+r7}hq>kcmW5V`_-0Hl(zKR49~fP;5rDR@7p~tyEi4Xf?A7Nk)kiNvaYfS`Do;2GCZ~wWC#ysHF|GTPd{7Di#7Z6r{}4M4~F93u9D}YZi$usM{3TQ#4SN2GnXIv{nsNDA__t8)DSasMU&!Old`98j6jfK-4j;%4RIBsM?HJjHNBB8nUpXVvU%gTQ)X|jYU|i6p^UgELtUnGin;Lf`wtIP|HB2HmyvStx5t7tYWstHpRArqOBIxme$ByT1=*75wv0hMH+)tTBNm$MzLy(Sf<%cm}F?%8pWz%VxwbGV{Jy(jbm*V#Z?t(+B90)HZ6)-EY+GsV#OP3rrAxlkXFW4G9av?q)TZHwJ2p_TWz%sM!`ngQH`iIZLvhg*wkq(Z5qbbjg;2bAgyC!BW#+j8)H=lv{e;i+9I%RwHl4FZA4T_V`_~W)S9eDG-@iMtW~3Eu+rMtt&?DFDYa}HY!M|ID^Ub(v{tdSR@9m`w3^vA$sw_|QEM8CNYq-?Rfx7WB(0*+7NZ!{RyAVTEfr#mV_QiZMFp{K8)}Vc)v>XY5p5Nq+61kQQMF>lYKqvbR$_$+Wf>(En571+6}2+aifmSFjT+Hx%^1~U(W7Hk7NbViENvBv$+BoMR-<j8#Yv4-11dI%tZfluG?f-iXxJ#*B1|^e$w->9wlqbuXeo+CQd&*4&9#lPSq-AaL{w~63q)3ww#00jBPB#@Mzot6%qcWcj8?@ZOrp_@$l6HTV_O?0#<3|xY)M2$qgp7~W{pr*h)WpTGisKatQD-)7{=I%sf{I=w6$Yv8lqKgOK7c;TFJ2%)Efp?YB5YGZDgfoZ4)%M$y7-)fig-lEYXumv}+d0qN1b?B}_mhv=kCDB2z$&Qv@{_%0h@yrYzDU4YF%xhNWR-jZrlw(PL`asUpo8V`|bih}&%yC6j2{jj+sCtXfT|#bHe<Z7r3xmdq<*Euz+qX)Q^UF>KZbmYHOW2^kWhrfHOuY=%rqh?tR5NkFDSn?*&jqS0+snL|~juqX<^mf0&>Oi_^wVwE*aX2oG9$`xB`ETUry&=sbF'
        b'+LE=Vw96*ZNmh-im5qYhGeXf>Es1TbWnhq|3fhe_3ba`*S~je08%0P}wl>mQw#Bqb78IjJjjUS6#xz>NXrpM2SdA%KHH}8BR7RF$l(vmzwhfA9Y88Tt(j=^E+9oS%Y(}uQ*lQ)RZM3PetZ1=pZDR(ZD7KA@XxP+gD-pD4im?=%Qf);WY;CM<jZpzm(?+7SY9P^)*-f^V+JzaUQHr&SWTg#_Y*KBZEoipNRbyJzMWY(AV%W8#M$0Ow+Gf&YCbVs}CdDzeVNF|XR%X<(U^c4Bs~U>2wYDtHlwwMa6w=dXjY&q<jjblETV^e>1~nEoF*e$>6v8%IB%4T@tu~8VOjV7wjM^<FHjSd0iyKCxX)#6-LqV!7RMS#mW|YuTX*P&4jTWMr1tE(t)M$dy37Mu@qF@rJ)NQPl6-Lxrjk1)b8KV-?Y*d3}X`+ybZ7?LJBP^9ETNWc$D@B`9n^h*v){Lyo#?VH_+RIIaEn?a$6w<J)D`Be`lO=-I$xv#Pu}oB~jjC9z3SmJ;GJ`8-Ru#6hYB5s_WNbFJO|7KUNt+d#nVC(tDX7XD6JWKHTLo-ITM%r9(oD3gFiT|$+RZJqRZXaDqiJg<(%4Ov7PV2ZHK;a*$+WGBTPDJ`t!Y+a6|_;UV_J)BMJ2Y4R>DkEV^-OznOJK?g`;IQP!*`nm723PZKW)1P{on3rWKi*O4MmFtynB;Y;CboGTJq&ENrtut5LSmXpmD-t+tjcHc63fv1t~`8x>n66|u0JN;R>zi&Rt^wHsI~D9Rg6ZK<-djbc_<n%J^!Ad6_*Z7U?&l(kD{rm-wa0$9yitqh{JWQ`PAr6RLhH5pjOQyEQ#8CzDykyx#<MAj=v#c5_`VvVHR6|}O_(y+4H8f`@>v>Rxs+Zw30i$;r9HDhf|)`-nbwKk^3H3g;;2GJOjO>I_|)G=wct(a{@SlEjtwWCB^Y(Tc!mSJWqNwt>MwP9earV`sV1+A?{i(=5)+M{b0#*$?itW_40+BFj`ixnbcYeAGY#x0{(wvDzjL=2M^n>7qmY|5c6jca5ZMzCm^Q7W{}l1)jqi$)7nZH={3Y^F@6*;E89#ifg6)Y!8VSqZY!X=4?N6*X#86BHG)g9WT@wlx+gsMxhLDVeJZ!zdC{GFh~2l0`<*TS#q1skV`pB+F*WrmdwETF9wo8%)$TO(-L3EM%KP$V+0{T2--PSuC0cP?TFGDq2=qH8j&`'
        b'HI}wDMB2vIX^|<hvau;7%(RM2Sg4q+NU{};Xr#8bnObdyZLp>?j482bHA!s5nF=+HY*h&oYSLK^w%E~IMX0r)RIRC-MPnN##ak<CGL2HfBU>1(n=06bu{M-bS`#fYqD_hl%t)aoR7$f<%!x#pvfCwVMzGM0s!fRvvr}l*8(7;#Nv)EkirX3}h$~ZVnHJeCm6020vWcwKwjva*MFnitn#qk8l8v_1&7){dtYp@sB-yNMMw1(DiqM$b5wW9fqNq)yEo6X{nTtUzQ)W^NZ6>s8Wfm$mwu>pYP{n4&n5ng3lD3SDN@|%Yrm|^~B-BI;Pz7kQv}6pG8$=a?l{T`)6&a@1nPsN1vewAL)~aILY>Xw9wK1a2D5^DLShkF!Y!#)mES0T7*2_&I*o>x24WyC;Q)wc@CZ(2D4WdgJ4U=LZ4GK~i*(PeqX_b<NmRPo>uvw&A6>Y61$kS+TV=SpGTVlrASrctdXjvIqwP9@*nWZLDDbCrsB_c$V7?Qs0wpde1v8W{0jZBS=YGyHNi(qDxYSe8^#iLa;L0D5@+ZK!wQK~g$HnjppD>AUGGL+P;RT`M4Wj2#FVOu0NjcP4O%%(PovQ@E@Sgnm9)fBdfX0%bJnvty3TG6D|OxldrEJ3BRS*oJZB#Ih~HI!;8OjeDtQ4HBKrKHu0Q7Fk{QEfz3f+E^xi)k#j%$Tx~uqkSajFPmFloS-1H6*OHj8PS{DrJb#P>H0O4B2FWjIkLbXxkNuq*|g&7E&gaEVD8}n?psTX44TAk+x=1w#A~_lVljoRbpt?#@2w^391VrMvRy?#G61<NTMXvCQ6Aknq;Jmia{jAh(Z8TYBr>^Xe}Dir8Z-088nQ@TO^UH4I6B2w5E!Z)<~>vje^h^ut{ow*s7-0g`tHulUmzK*-TApmNb(wCem4e8JNOmiAEIBphXQPElC=*W@_28+AC!UF{@;#iAsv3n$3kYHnf>cO-wYb)l5~gF@}t$Xp=3mZADR0Ygj6XsI7@$l5DlHMQREfi4@sdq}I_vnkLo-l-aCXV%3>ul^G(4v`A@ztuty8r4m^t+GQm+!bGMqtytA;w#{Y=&9OvUY*A#}8fL`8)-Y-l7@4M4ii;Uc%N8QZw3`;OYbJ|YD@L(sGHs-zRAvmVCfS=w6*QSyWW@<)kt|k~mW*m;sWynVBC^t=rkhcvOkqf(j6*b=EHg?Z)@)f#WuqjPN+6WcGbV=G'
        b'FcqU}He#}tHd3UfnI>(T+KnltEU<*41xgl%N@cSfRB4&EQxwpWlF3PBY)P6njcB$dD$^KgEhe&)QesBTjU<*!M$o1TS(vEC&8eaiq8UUa1|qd4io%s8TMQ#vnAS+!C1lZJHI{9&Qbn1GWUPp`YPOSNhG}diY;0(;Ce%<-21?OZD=e)6i$!Bw8&d>~rio<9n2QxjOr~mWnrbFXHI0I8m}&~qv|24Pn6zq@A*8CtG`4NDY+|%%(*-I_RLNRxjgv;TCdr{oTN+ZC5=%lWX3UnsLX_F5TO|g?v8-&&S}_)qEi!{x+94v?+f0omwT-GVh}KDl#aP5`5n`f@hP5Qj#5QEg#X)0HsH|g2qfxdjRBaMi+aat~6&hu+qMAikG;IJ8wV_KPB-GU;QZq_4BWnRBB$(1jLWMRfVzIV}nV}7eOreoe6ohH928~c`Ml7U_Wl3nmX4J`v7E-YqDpIyAn{5_NHW;lNG}3JrW|J7o6+s#($%GP!jiX5=O-9WVMS^I=7SU$2Dl17;HZxmAshbg^q{(fIZ6&DN8)!9R)N0Xcn3HLS!xof~OvV!wO{NiPLsWwsG-<TSDW)+=Xp*rMV^N8gixyHwf}1qLX)0+=W<hFTvo$RkEQ)HQN;1t%gHuwoNNNPkG}tMj6Dg53GHXg!fKf>yq-jkgREt=m%C%_ID2PiCMH)g3WP>E8$YL8Xh}4oaY;7c47LAySno^T9WLQx$OvN)PBAEu%2-`wH4Wk&aZ2=OIjgVoBG9-#DSrav>Cfn<|GHT4JiLpY_N)#4twkXY-ie?&Fn^4%0$qN$`X+qW|8zO~mtksIJB#DDl64<SV)Y`C9OKg#|Vv1J5t0Ey=S~P0g7LAC>SxakUYHhM+8&PbHNwK80VJ%}u+fY@a*%hFqO3EhNTB->GYH3zU4M}ATM$%}tv9%c5#c3@Sv_ox`jV8rbGMHA9)--~RWTGirNY$E+TM~`65|tV>ZMCst46STvwT9JJ(x%Z2EXr-GGg(MhHMXl_B8@d|2H8m34Os%#$|<od%Gg$t*2QAXvs7a=wlJ*IWD2V(iLI<!W}|JPnUyhSnq@UI25q)X8cLC1XWXN<n$*}eXxVIPX{MuC%-W?47POm0WNoZjHKA-))rx5X*`<-9+hUEYG}xmiCdS%pK}NRIZM6$2ZG|F+6|+)XO-V5=m1<~OXqjPTv|9@`CMsDnMx|pWvnVxVR>rGEsIj$0'
        b'w%Kj9p)@Ntjj~%vgI1#1mS(CplV;Fb)DaR(RIIT=5kYK;Yb~I%ZL3ACBw~!4Q#K_ftq_t%w1m?UXr^jfB9k_16^gT1m6%zYn<~WC))8je8%1Qanj1;8TB}W%t&A3pCMz3jEHcFnrq(J=27=9%gJ@Y3B*ivKv{|iDEw(6&QAMeWf|46xt%}$d(#f)GR%<M_#G7huiy)?@X0>3{wv8)PWZKbN8xg3J8Ya_QOf^Q6D9s8`MAE`-AXZw-7A<Q<Ya&gHWgAg!&8?zlnX@SwEk?@}QlzsPm9WJW+ObWQL2R2fqhdC+*@o3+Hcd^m*2Sh<MH<jXh)ZPJ#;FagTQgv^8(SM}Z5oQAwT#)S)wG4M%(Dt+RT9}M*48Oiv{J0b$k>gBwWiTb+BT9%O%XPtnpiZMD;n9Av};goD-zn)#9CV<SrQGV*r+K<DWy!3+AWJ%){L~9Ow5YN(-A8qZB=G9Gi6PR!rN%oM%KlRP;Dk=sW!%_(PYVOqS>XIur;x3MXburjVWPGODrL)WeGEDTDD4UQ7sL#YHS-usMBm~O+tiaOxseySes>}wiT4ZnUWQvH8x9WV`$i>qZMk+MAfB<Gc_eN)NG}rHd@848#NkMHa3f5q?=hVthCf6VG7n#n@b3YnHe@UiqcxDlUT7<+XhW3R8-Q~4N+TS#SEm?sgY*Ju-YoxD#%#K8pW|0StP3^2!lno%9SKh5kW?XYM``iq|(^b(wI<5Wi6RfNE>ZUO^PO^r6$Ib)`+r9RzXWzY(!=(O{tX@$+pHTEmE-x63Yu{v0#=Am5q}|GNVc;(q$DSX4tk^%SA<-HIUJ^N~}{FmdP_@)@InO#im6hTCh`U!y>gzWnnf#TQMTrRhEicHrR}8Ya47D#*o;pv0G+KV?~J-BA6=_R%;QWiLt9<SfvupXt5M1i)hKTTSm4v)e&Ucluc;`u~Q>#YMMsdCMwEo%p%m5(H5&CYG|;_B$}BiYes`cA(qLeCWRQKmL$zATN7q9l$H&fC@n=4HYP=;noSmpqEk#!WmrL~OwDBkwrp&M*^<K0(!)(-Z5m?ANYcch3QWlWP-L*Ime{IIp)8q8YGi2Dn@Bd*A!b@BHZ7#aptXvk8ltme+i1qwG^WvQqir=5W|G*=OK8y{W<v{W8z5~PX*A4CLZxQSA*H5kTNq1hp+#m^)mWgRSs<vZNuwsJOlwUeC1Tjd+7hXan^Brsn>AW!uvmjM'
        b'+iF`H%UU+2Ol^>~%FVH8wp$TxWn$5&Lp7zeEVj`LYRJe$($<EJwA&U`WSXN|)>K%StfN@1W{r~8O=g;GjU=?2V$_svF_oE-Y{_CQQKF$Os*uc5%AqYX#0y$&i&;k5m5r(uio#UNY-+5<qcx3DR83f*tXmZmP#I|0t+6eNOKi%@+hVj*6q;d6L}+SN87e@nlW8*&ip;E1M#c(LRxFxIWSJ@|p`o)eLdBGlW~{8Wv9+2bO_rgo**2PK4AN{xOj<H+Dze!~vr8)qNRX|WOChATCN`y{*%;I|Qf$j5v1}<@YDt!X8roXc&5feW#ci~*v4u+pMy<Al)M`qiwIFScQBiDSBWoC~jV89F!zrZ7Vz#D}C^Z7wtQw;Rtr*zWjTKuI)rQ3~whGM3GO=4`+Odi@tO^ZHvb2qrg$r4;C<+Q}R%&Wun`W%Svu2>7vuPU=Hla4Emcnf%6bUwJ3NtjDFs#Y8$+cR_t+r5YNwA?=ifl5rGPVS^%%*D^wxZfGs~}q$q|vCxWN5`EiXhpAA|okmZAOh~iZdaKXtD;RwnS{pMq@@&G?+9LlQb|kAwr8q77S`Aux+HZlCh%Ls*u_(8iLeDHpOFT%+|)$CNZTd*sEfVv~7!RVA+by+Ot;FF-+RATLi5}Xt5$@D@0b5hGs>!tO;6HrUhkXQd%)VtW_ZvV#3j_6%|G#B-N7}2HHbfHX|jXqhc*ZDH24OOwx=AC}|{-CXJ1zC6vX27>trluxT=iYAKAc&5C5kWSXM}*d>K1)d3VHi%U`lhO%v>sx1s`Qp8Yc0LWQGF)cByR>3r@O*DqqiY-x$wyL&6XscsdlVNN&Hr24oW~^leW>aNWQEe5hYej1tV^N^2R7Qx1jiR;_SlT0N5w#U-8Vg3WXt7wyfXS^AVu;&PYB5n-inLk{L9}U_j9P}Kj1-7u3IxWXirZGLOr{bVvPx#rGOW#_vS^~kR9T4?ElC+|6}63lO_Mc>*j5_0%41T>!IH+J3u6|FsJ1b-Wm8O(Nfg$FHYnOmFhYt=j9V#8*eyx2S{hnegh;H31*1iiYh|&TYGMhkqT4N`YD;ZnQJC6@+Zt)BV$9l>N@EmMmd43wgtXeiL0Yy6wA57u8j@Jl%5147(K3i=V@S%RW@{A@GRtCH4YM;bkVe*x65Cd+t+vq$39^!vvXY|!qL^q^Rh9s2Qc-{SyOJrwgoF?Mi;w'
    )
    data=bz2.decompress(base64.b85decode(encoded))
    require(len(data)==1566842 and max(data)<=1)
    return data


def joint_region(h, g, low, high, atoms, bnd, delta, cap=False, price=0, earn=0, slots=(), main=False,late=False, lines=(), line_slot=-1, refs=(),case=0,who=-1,rad=1000,third=None,dirs=(),tensors=(),pairs=()):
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
    if dirs or tensors or pairs:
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
LATE = (3, 0, (0, 166, ([(10000, 52500), (5000, 2873416), (4750, 2472262), (-1775, 6735062)], [], [226258, 226258, 226788, 226258], [], [], []), (0, 249, (1, 108, (0, 220, ([(10000, 52500), (5250, 1360090), (5000, 4082758), (-2000, 8595493)], [], [200829, 200829, 200829, 200047], [], [], []), ([(10000, 52500), (5250, 3603572), (5000, 1861660), (-2250, 8160710), (1650, 1672), (1750, 6688), (1850, 1672)], [], [189542, 189540, 189540, 188572], [(1650, 1750, 1850, 4, 1, 209, 1), (1650, 1750, 1850, 4, 2, 209, 1)], [], [])), ([(10000, 52500), (5250, 3479050), (5000, 1992702), (-2250, 8257309), (1875, 100)], [(1750, 9598)], [190072, 191019, 189835, 188094], [], [], [])), (1, 108, (0, 290, (1, 54, (0, 269, ([(10000, 52500), (-2250, 1579821), (5375, 4489899), (-5625, 3437317), (1200, 2064), (1300, 5504), (1375, 3440), (2100, 62962), (4500, 251848), (7800, 188886)], [(2500, 4)], [176519, 176520, 176522, 174445], [], [(1200, 1300, 1375, 3, 1, 320), (1200, 1300, 1375, 3, 0, 368), (2100, 4500, 7800, 2, 3, 31481)], []), (1, 27, ([(10000, 52500), (5500, 1574015), (5375, 3599901), (-2575, 1714401), (-6050, 1653526), (-2550, 6897275)], [], [166581, 166581, 166581, 164584], [], [], []), (4, 190, (5, 190, ([(10000, 52500), (5750, 5711030), (1875, 147408), (-2200, 7474335)], [], [117404, 117404, 117404, 107509], [], [], []), ([(10000, 52500), (5500, 4262667), (2250, 16169), (1900, 27750), (2125, 4772), (-2700, 254718), (-6025, 829384), (-6050, 3180683), (2300, 23476), (4750, 46952), (8150, 160926), (2100, 30166), (4500, 241328)], [], [162939, 161419, 162939, 159837], [(2300, 4750, 8150, 2, 3, 5869, -1), (2100, 4500, 8150, 2, 3, 15083, 1)], [], [])), ([(10000, 52500), (5500, 1960404), (5375, 2425402), (1900, 5000), (2125, 4103), (-6075, 3872958), (2300, 100680), (4750, 127344), (8150, 191016), (1950, 16191), (2400, 2313)], [], [163783, 163783, 160507, 162445], [(2300, 4750, 8150, 2, 3, 15918, -1), (1950, 2300, 2400, 7, 2, 2313, 1)], [], [])))), (2, 54, (0, 269, (1, 81, ([(10000, 52500), (-5500, 92930), (5375, 4224803), (-5625, 3528599), (1875, 11089), (-2475, 1032636), (1600, 5190), (1650, 8304), (1750, 3146), (1200, 14), (1850, 2), (2300, 59888), (4900, 479104), (8150, 179664)], [], [177536, 177538, 178102, 174045], [(1200, 1750, 1850, 7, 1, 2, 1), (2300, 4900, 8150, 2, 3, 29944, 1)], [(1600, 1650, 1750, 5, 0, 1038)], []), (4, 190, ([(10000, 52500), (5250, 1294459), (5375, 2430980), (-5625, 2640596), (1875, 5776), (1900, 49015), (2400, 57591), (4900, 11056), (5900, 19348), (5100, 877232), (6200, 383789)], [(1375, 47581)], [183254, 187010, 183496, 178467], [(2400, 4900, 5900, 1, 3, 1382, -1), (2400, 5100, 6200, 1, 3, 54827, 1)], [], []), ([(10000, 52500), (5250, 693121), (2000, 38263), (5375, 3520091), (-5625, 3246924), (2400, 65684), (4900, 262736), (5900, 459788)], [(1250, 916), (1375, 39036)], [179515, 182571, 179028, 176378], [(2400, 4900, 5900, 1, 3, 32842, -1)], [], []))), (1, 81, (4, 190, (5, 190, ([(10000, 52500), (-2250, 6861034), (1875, 6051), (1900, 130143), (5650, 5663830)], [(1000, 4472), (1125, 294)], [128682, 128949, 128820, 121490], [], [], []), ([(10000, 52500), (1875, 41049), (5525, 4240729), (-6075, 4453553), (2300, 55228), (4750, 220912), (8150, 165684)], [(2000, 10277)], [159076, 157638, 159280, 157473], [], [(2300, 4750, 8150, 2, 3, 27614)], [])), (2, 27, ([(10000, 52500), (5500, 1465025), (5375, 2420446), (1925, 34065), (-6075, 3952582), (-2450, 1051609), (2250, 16358), (4750, 65432), (8150, 330870), (2675, 93932), (5350, 375728)], [(750, 5012)], [162593, 162809, 161701, 161278], [], [(2250, 4750, 8150, 2, 3, 8179), (2675, 5350, 8150, 2, 3, 46966)], []), (0, 279, ([(10000, 52500), (5500, 669448), (5375, 3661001), (1900, 30791), (-5850, 3821885), (2250, 67776), (4750, 271104), (8150, 203328)], [(3000, 7115)], [169583, 169967, 167481, 169425], [], [(2250, 4750, 8150, 2, 3, 33888)], []), ([(10000, 52500), (5500, 3374439), (5375, 569747), (1925, 32626), (1950, 10391), (-6075, 4241699), (2250, 23650), (4750, 94600), (8150, 296712), (2675, 75254), (5350, 301016)], [(3000, 6426)], [157608, 158015, 155968, 155942], [], [(2250, 4750, 8150, 2, 3, 11825), (2675, 5350, 8150, 2, 3, 37627)], [])))), (4, 190, (5, 190, ([(10000, 52500), (-2250, 3628953), (1900, 137877), (5550, 5616815)], [(1250, 40463), (1375, 20221)], [144383, 148811, 144241, 136547], [], [], []), ([(10000, 52500), (1875, 40241), (5575, 4494233), (-6075, 4322608), (2300, 30052), (4750, 120208), (8150, 90156), (1850, 4781), (2100, 5464), (7800, 683)], [(1750, 7668), (2000, 18922)], [152425, 152708, 152176, 149703], [], [(2300, 4750, 8150, 2, 3, 15026), (1850, 2100, 7800, 7, 1, 683)], [])), (5, 190, (2, 27, (2, 13, (0, 279, (1, 94, ([(10000, 52500), (5500, 3898128), (-5750, 4477697), (2100, 1107), (2125, 1122), (-2650, 1488928), (1200, 511), (1950, 2352), (2025, 73), (1450, 518), (2200, 74), (2300, 74460), (4900, 595680), (8150, 223380)], [(1000, 3812), (1125, 5068)], [168071, 168499, 170631, 162988], [(1200, 1950, 2025, 7, 1, 73, 1), (1450, 1950, 2200, 7, 1, 74, 1), (2300, 4900, 8150, 2, 3, 37230, 1)], [], []), (4, 211, ([(10000, 52500), (5250, 4267097), (2200, 78458), (5100, 627664), (6500, 549206), (1375, 3493), (2100, 62784), (2150, 3924), (1650, 23975)], [(1000, 7184), (1125, 81382), (1250, 35888)], [179617, 185880, 180766, 171975], [(1375, 2100, 2150, 7, 1, 499, 1), (1650, 2100, 2150, 7, 1, 3425, 1)], [(2200, 5100, 6500, 1, 3, 78458)], []), ([(10000, 52500), (5500, 3353455), (5375, 916052), (-5850, 4338607), (1500, 3885), (2150, 11888), (2200, 743), (1750, 1316), (2400, 84740), (4500, 169480), (6800, 254220)], [(1000, 407), (1125, 13719), (1250, 25679)], [170239, 172511, 171711, 165372], [(1500, 2150, 2200, 7, 1, 555, 1), (1750, 2150, 2200, 7, 1, 188, 1), (2400, 4500, 6800, 2, 3, 21185, -1)], [], []))), (1, 94, ([(10000, 52500), (-2750, 1811471), (2100, 376), (2125, 743), (5525, 3518991), (-5900, 4541107), (1200, 315), (1950, 784), (2025, 49), (1375, 28), (2500, 101424), (5100, 811392), (8150, 304272)], [(750, 1291)], [161902, 161919, 164641, 155681], [(1200, 1950, 2025, 7, 1, 45, 1), (1375, 1950, 2025, 7, 1, 4, 1), (2500, 5100, 8150, 2, 3, 50712, 1)], [], []), (4, 211, ([(10000, 52500), (2125, 93065), (2200, 353505), (5100, 2828040), (6500, 2474535)], [(750, 902)], [154278, 154357, 165007, 138060], [], [(2200, 5100, 6500, 1, 3, 353505)], []), ([(10000, 52500), (5500, 3765105), (-5950, 201499), (-5975, 4549905), (1500, 4823), (2150, 13808), (2200, 863), (1750, 1218), (2500, 74026), (5100, 592208), (8150, 222078)], [(1125, 14836), (1250, 27636)], [165826, 168193, 167885, 159693], [(1500, 2150, 2200, 7, 1, 689, 1), (1750, 2150, 2200, 7, 1, 174, 1), (2500, 5100, 8150, 2, 3, 37013, 1)], [], [])))), (0, 279, (1, 94, ([(10000, 52500), (5500, 3900997), (2000, 26828), (-5750, 4666348), (1975, 3120), (2300, 72034), (4900, 576272), (8150, 216102)], [(750, 360), (1000, 650)], [166952, 167008, 167849, 163502], [(2300, 4900, 8150, 2, 3, 36017, 1)], [], []), ([(10000, 52500), (5500, 2861556), (5375, 910664), (2100, 3930), (-5850, 4236261), (1750, 4837), (2025, 11056), (2400, 84992), (4900, 339968), (5900, 594944)], [(1250, 29492), (1375, 6756)], [171114, 173532, 172192, 166481], [(1750, 2025, 2100, 7, 1, 691, 1), (2400, 4900, 5900, 1, 3, 42496, -1)], [], [])), (1, 94, ([(10000, 52500), (5500, 3743256), (5375, 183213), (1925, 3207), (1950, 676), (-5925, 226890), (-5950, 5179170), (2400, 24160), (6800, 169120), (2300, 75296), (4750, 150592), (7800, 225888)], [], [160795, 160795, 162425, 156253], [(2300, 4750, 7800, 2, 3, 18824, -1)], [(2400, 5500, 6800, 1, 3, 24160)], []), (4, 211, ([(10000, 52500), (5500, 1790819), (2125, 109896), (2200, 242632), (5100, 1941056), (6500, 1698424)], [(750, 7232), (1375, 17678)], [147457, 149199, 152178, 135798], [], [(2200, 5100, 6500, 1, 3, 242632)], []), ([(10000, 52500), (5500, 3587953), (2125, 27336), (-5950, 2933640), (-5975, 1291734), (2150, 3384), (2200, 6768), (2250, 3384), (2675, 96994), (5100, 775952), (7400, 290982)], [(1125, 4675), (1250, 25943)], [165934, 168084, 166288, 161932], [(2675, 5100, 7400, 2, 3, 48497, 1)], [(2150, 2200, 2250, 4, 2, 846)], []))))), (0, 279, ([(10000, 52500), (5375, 2384040), (2025, 24699), (2050, 22197), (-5850, 3367424), (2675, 45834), (5100, 733344), (5900, 320838), (2750, 59336), (5350, 949376), (6200, 415352)], [(1125, 9049), (1250, 26042)], [177408, 179854, 177363, 173533], [(2675, 5100, 5900, 1, 3, 45834, 1), (2750, 5350, 6200, 1, 3, 59336, 1)], [], []), (1, 94, ([(10000, 52500), (5500, 958701), (-5875, 212623), (2025, 32093), (5525, 2675861), (-5900, 4583873), (2250, 3063), (5350, 24504), (6800, 21441), (2500, 83878), (5100, 671024), (8150, 251634)], [], [162530, 162530, 163000, 157733], [(2500, 5100, 8150, 2, 3, 41939, 1)], [(2250, 5350, 6800, 1, 3, 3063)], []), (4, 211, ([(10000, 52500), (5500, 466377), (2125, 145368), (5525, 3213955), (2200, 123318), (5100, 986544), (6500, 863226)], [(750, 18973), (1250, 26172), (1375, 13536)], [144067, 147882, 143347, 136505], [], [(2200, 5100, 6500, 1, 3, 123318)], []), ([(10000, 52500), (-6000, 3779206), (5375, 2286321), (2025, 7666), (2150, 19904), (2200, 22998), (2750, 104828), (5350, 1677248), (6200, 733796)], [(1000, 5531), (1125, 8029), (1250, 14714)], [169582, 171465, 168834, 166176], [(2025, 2150, 2200, 2, 2, 1726, -1), (2025, 2150, 2200, 2, 2, 381, 1), (2750, 5350, 6200, 1, 3, 104828, 1)], [], []))))), ([(10000, 52500), (5250, 3657041), (2250, 76951), (5375, 1815625), (1875, 110502), (-6050, 55079)], [], [169712, 160347, 164267, 178890], [], [], []))))), (0, 269, (1, 81, ([(10000, 52500), (5500, 57201), (5375, 4056618), (-5625, 3765109), (1875, 10527), (1600, 4580), (1650, 7328), (1750, 2748), (2300, 30964), (5100, 247712), (6200, 216748), (2250, 54828), (4500, 109656), (7100, 164484)], [], [177126, 176970, 176970, 173607], [(2250, 4500, 7100, 2, 3, 13707, -1)], [(1600, 1650, 1750, 5, 1, 458), (2300, 5100, 6200, 1, 3, 30964), (1600, 1650, 1750, 5, 2, 458)], []), (4, 190, (5, 190, ([(10000, 52500), (5250, 4397111), (5375, 369614), (1900, 108752), (2200, 60078), (4750, 240312), (5900, 420546), (1650, 980), (1750, 1960), (1850, 2940)], [(1500, 6642), (1625, 11396)], [184617, 184206, 182257, 178676], [(2200, 4750, 5900, 1, 3, 30039, -1), (1650, 1750, 1850, 2, 1, 245, -1)], [], []), ([(10000, 52500), (5250, 4732922), (2000, 4212), (5375, 526919), (-5625, 1435591), (1900, 54759), (2025, 36750)], [(2000, 4659)], [183047, 177117, 179344, 183179], [], [], [])), ([(10000, 52500), (5250, 2749819), (5375, 1964227), (-5625, 2323287), (1975, 64515), (2400, 35160), (4900, 140640), (5900, 246120)], [(1500, 412), (1625, 24933)], [181160, 181953, 177799, 179479], [(2400, 4900, 5900, 1, 3, 17580, -1)], [], []))), (1, 81, (4, 190, (5, 190, ([(10000, 52500), (-2250, 5995040), (1875, 94168), (1900, 51363), (5650, 5663830)], [], [129228, 128707, 128707, 121721], [], [], []), ([(10000, 52500), (5500, 2335686), (2000, 31992), (-6000, 606281), (5375, 1656099), (2025, 22648), (-6025, 3360081), (2500, 64542), (5100, 516336), (8150, 193626)], [(2250, 2423)], [166818, 165372, 166462, 163203], [(2500, 5100, 8150, 2, 3, 32271, 1)], [], [])), ([(10000, 52500), (5500, 2335686), (2000, 24105), (-6000, 606281), (5375, 1656099), (2025, 30593), (-6025, 3360081), (2500, 64542), (5100, 516336), (8150, 193626)], [], [167021, 166447, 165138, 163203], [(2500, 5100, 8150, 2, 3, 32271, 1)], [], [])), (4, 190, (5, 190, ([(10000, 52500), (1900, 164095), (5525, 5064713), (2025, 35127), (5100, 281016), (6800, 245889)], [(1750, 11221), (2000, 19047)], [147562, 148057, 144735, 137785], [], [(2025, 5100, 6800, 1, 3, 35127)], []), ([(10000, 52500), (5500, 3759456), (2025, 25917), (2050, 35533), (-6075, 3643529), (2675, 46266), (5100, 185064), (5900, 323862), (2750, 21804), (5350, 348864), (6200, 152628)], [], [162108, 158739, 159699, 157596], [(2675, 5100, 5900, 1, 3, 23133, -1), (2750, 5350, 6200, 1, 3, 21804, 1)], [], [])), (5, 190, (2, 81, ([(10000, 52500), (2000, 4027), (5375, 3435267), (1975, 22710), (-6050, 4192228), (2500, 99443), (5350, 336181), (6500, 696099), (2800, 20622), (6200, 144352)], [(3000, 13265)], [166563, 167451, 165594, 161969], [], [], [(2500, 5350, 6500, 1, 3, 1073981, -1, 16), (2800, 5350, 6200, 1, 3, 222713, -1, 16)]), ([(10000, 52500), (2050, 59699), (2100, 14727), (5550, 3952144), (-6075, 3618463), (2750, 37965), (5350, 607440), (6200, 265755)], [], [156478, 152981, 151597, 150774], [(2750, 5350, 6200, 1, 3, 37965, 1)], [], [])), ([(10000, 52500), (5500, 918301), (5375, 4628912), (2125, 195907)], [], [157209, 148962, 148962, 161108], [], [], []))))))), (1, 54, (0, 311, ([(10000, 52500), (-6375, 5170251), (5650, 1525849), (5675, 2419855), (-2450, 1156067), (1300, 1688), (1375, 3376), (1450, 1688), (2200, 61704), (4750, 246816), (8150, 185112)], [], [143406, 143406, 143409, 138454], [], [(1300, 1375, 1450, 4, 0, 211), (1300, 1375, 1450, 4, 1, 211), (2200, 4750, 8150, 2, 3, 30852)], []), ([(10000, 52500), (-6500, 3459568), (6125, 4268171), (-2875, 3005961), (-6625, 2539125), (1875, 15725)], [], [96029, 96029, 96029, 86705], [], [], [])), (2, 54, (0, 311, (1, 81, (4, 190, ([(10000, 52500), (2000, 14423), (-6250, 3605211), (-2875, 1422477), (2025, 26692), (5675, 4072456), (-6225, 494214), (2250, 53568), (4750, 428544), (8150, 160704)], [], [146315, 146315, 146827, 139735], [(2250, 4750, 8150, 2, 3, 26784, 1)], [], []), ([(10000, 52500), (-6375, 4995012), (1925, 21385), (1950, 15374), (5600, 3717949), (2300, 20896), (4900, 83584), (8150, 277716), (2675, 71676), (5350, 286704)], [(750, 2605), (1000, 1488), (1125, 4772), (3000, 140)], [145772, 146321, 144541, 142675], [], [(2300, 4900, 8150, 2, 3, 10448), (2675, 5350, 8150, 2, 3, 35838)], [])), (4, 190, (5, 190, ([(10000, 52500), (6125, 5836636), (1900, 266736), (1925, 8907)], [(1250, 33432), (1375, 75899)], [83075, 91413, 84129, 60799], [], [], []), ([(10000, 52500), (-6500, 3194684), (-6375, 1566130), (1875, 36610), (5650, 4149127), (2400, 42735), (4900, 163608), (8150, 122706), (1850, 3055), (2025, 4888)], [(1750, 1121), (2000, 24171)], [142456, 143186, 142348, 138118], [], [(2400, 4900, 8150, 2, 3, 20451), (1850, 2025, 2400, 5, 1, 611)], [])), (5, 190, (2, 27, (2, 13, (0, 300, (1, 94, ([(10000, 52500), (-6125, 1582700), (5600, 3584772), (-6100, 4271527), (2300, 66178), (4900, 8856), (8150, 365658), (2675, 55708), (5350, 222832), (1200, 42), (1950, 96), (2025, 6), (4750, 127928)], [(750, 152)], [150652, 150653, 152677, 144714], [(1200, 1950, 2025, 7, 1, 6, 1), (2300, 4750, 8150, 2, 3, 15991, -1)], [(2300, 4900, 8150, 2, 3, 1107), (2675, 5350, 8150, 2, 3, 27854)], []), (4, 211, ([(10000, 52500), (5875, 5729751), (2125, 176567), (-2575, 6099975)], [(1250, 37413)], [102370, 105038, 102704, 91443], [], [], []), ([(10000, 52500), (-6125, 71207), (5650, 3685121), (-6100, 5608082), (2675, 14140), (5500, 117440), (6500, 98980), (2400, 540), (6800, 3780), (1300, 14), (2150, 4016), (2200, 251), (2500, 92832), (4750, 185664), (7400, 278496), (1650, 1743)], [(1125, 2081), (1250, 12325)], [149139, 150028, 151165, 142705], [(1300, 2150, 2200, 7, 1, 2, 1), (2500, 4750, 7400, 2, 3, 23208, -1), (1650, 2150, 2200, 7, 1, 249, 1)], [(2675, 5500, 6500, 1, 3, 14140), (2400, 5500, 6800, 1, 3, 540)], []))), ([(10000, 52500), (5750, 3411922), (-6250, 4085458), (-6375, 2358402), (2500, 85620), (5700, 151904), (7100, 4872), (2750, 18292), (6800, 128044), (1375, 28), (2100, 64), (2150, 4), (4900, 169848), (7800, 254772)], [(1250, 4584)], [137163, 137490, 139374, 129584], [(1375, 2100, 2150, 7, 1, 4, 1), (2500, 4900, 7800, 2, 3, 21231, -1)], [(2500, 5700, 7100, 1, 3, 696), (2750, 5700, 6800, 1, 3, 18292)], [])), (0, 300, (1, 94, ([(10000, 52500), (-6125, 4074055), (2050, 4031), (5600, 3626418), (-6100, 1635231), (2300, 69406), (4900, 26552), (8150, 168018), (2675, 49368), (5350, 197472), (4750, 125536), (7800, 188304)], [], [151254, 151254, 152871, 145675], [(2300, 4750, 7800, 2, 3, 15692, -1)], [(2300, 4900, 8150, 2, 3, 3319), (2675, 5350, 8150, 2, 3, 24684)], []), (4, 211, ([(10000, 52500), (5875, 5729751), (2100, 229351), (2125, 45408)], [(1125, 12580), (1250, 71956)], [103569, 109324, 99566, 93871], [], [], []), ([(10000, 52500), (5575, 2946929), (-6075, 5733251), (2150, 3676), (2200, 7352), (2250, 3676), (2500, 1664), (5350, 993200), (6500, 11648), (2675, 122486), (8150, 367458)], [(1250, 5731)], [154994, 155407, 157658, 148120], [(2675, 5350, 8150, 2, 3, 61243, 1)], [(2150, 2200, 2250, 4, 2, 919), (2500, 5350, 6500, 1, 3, 1664)], []))), ([(10000, 52500), (5750, 214930), (2250, 5288), (-6250, 6208197), (5725, 2639894), (1500, 1015), (2100, 2320), (2150, 145), (2675, 118592), (5350, 948736), (8150, 355776)], [(750, 1613), (1250, 5295)], [143567, 143932, 146427, 134936], [(1500, 2100, 2150, 7, 1, 145, 1), (2675, 5350, 8150, 2, 3, 59296, 1)], [], []))), (0, 300, (1, 94, ([(10000, 52500), (5625, 2833222), (2050, 24720), (2100, 6411), (5650, 713154), (-6075, 2581869), (-6100, 2587617), (2500, 84600), (5100, 676800), (8150, 253800)], [], [152341, 152341, 152874, 146279], [(2500, 5100, 8150, 2, 3, 42300, 1)], [], []), (4, 211, ([(10000, 52500), (5875, 5732657), (2100, 248481), (2125, 23152)], [(1000, 3136), (1125, 32022), (1250, 54106)], [103699, 109443, 99796, 93600], [], [], []), ([(10000, 52500), (2125, 1179), (5575, 2931542), (-6075, 4985949), (2150, 7764), (2200, 15528), (2250, 7764), (2500, 3303), (5350, 725096), (6500, 23121), (2800, 87334), (7800, 262002), (2675, 46202), (5100, 184808), (5900, 323414)], [(3000, 16)], [156488, 156490, 157338, 151190], [(2800, 5350, 7800, 2, 3, 43667, 1), (2675, 5100, 5900, 1, 3, 23101, -1)], [(2150, 2200, 2250, 4, 2, 1941), (2500, 5350, 6500, 1, 3, 3303)], []))), ([(10000, 52500), (5750, 3177235), (2250, 1705), (-6250, 5275320), (-6375, 689977), (2125, 22749), (2675, 96060), (5350, 768480), (8150, 288180)], [], [140129, 140128, 141450, 132169], [(2675, 5350, 8150, 2, 3, 48030, 1)], [], []))), ([(10000, 52500), (2500, 20955), (2250, 40478), (-6500, 3558023), (1875, 72363), (5650, 4740590)], [], [134084, 128508, 131021, 135623], [], [], [])))), ([(10000, 52500), (6000, 3494841), (2250, 2931), (-6500, 2398581), (-6625, 4541831), (2125, 10880), (2675, 77636), (5100, 155272), (7800, 232908)], [], [114086, 114086, 114735, 104203], [(2675, 5100, 7800, 2, 3, 19409, -1)], [], [])), (0, 311, (1, 81, (4, 190, (5, 190, ([(10000, 52500), (6250, 5884880), (-2250, 3419918), (1875, 20284), (1900, 273718)], [], [63862, 62919, 62919, 44651], [], [], []), ([(10000, 52500), (5625, 1594084), (-6375, 4915608), (1925, 12226), (1950, 31330), (5650, 1957147), (2250, 6287), (5350, 468576), (6800, 44009), (2500, 52285), (6500, 365995)], [], [143534, 140879, 142531, 139435], [], [(2250, 5350, 6800, 1, 3, 6287), (2500, 5350, 6500, 1, 3, 52285)], [])), ([(10000, 52500), (5625, 1594084), (-6375, 4915608), (1925, 12239), (1950, 31324), (5650, 1957147), (2250, 6287), (5350, 468576), (6800, 44009), (2500, 52285), (6500, 365995)], [], [143531, 142529, 140877, 139435], [], [(2250, 5350, 6800, 1, 3, 6287), (2500, 5350, 6500, 1, 3, 52285)], [])), (4, 190, (5, 190, ([(10000, 52500), (6000, 5643813), (6125, 147562), (1925, 187933), (1950, 90636)], [(1750, 35919)], [93123, 94094, 90215, 76077], [], [], []), ([(10000, 52500), (-6375, 4526818), (2050, 15966), (2100, 34650), (5650, 2465383), (5675, 1156865), (2750, 1957), (5500, 31312), (6500, 13699), (2675, 74268), (5100, 297072), (5900, 519876)], [], [148554, 146086, 146671, 142480], [(2750, 5500, 6500, 1, 3, 1957, 1), (2675, 5100, 5900, 1, 3, 37134, -1)], [], [])), (5, 190, (2, 81, ([(10000, 52500), (-6375, 5293750), (1950, 1653), (1975, 15919), (5550, 2594397), (5575, 733958), (2500, 98327), (5350, 263168), (6500, 688285)], [(3000, 7686)], [150868, 151266, 150292, 144694], [], [], [(2500, 5350, 6500, 1, 3, 1049779, -1, 12)]), ([(10000, 52500), (5625, 3500726), (-6375, 4530269), (2050, 21033), (2100, 41040), (2750, 44313), (5500, 709008), (6500, 310191)], [], [145975, 143325, 142431, 139066], [(2750, 5500, 6500, 1, 3, 44313, 1)], [], [])), ([(10000, 52500), (2250, 225318), (-6500, 1283857), (5625, 5295635)], [], [130928, 123554, 123554, 133454], [], [], [])))), ([(10000, 52500), (-6500, 4070846), (6125, 3360797), (-6625, 2901872), (2100, 22558), (2125, 5078), (2900, 52968), (5500, 423744), (8150, 158904)], [], [108689, 107802, 107802, 97090], [(2900, 5500, 8150, 2, 3, 26484, 1)], [], []))))), (0, 290, (1, 162, (2, 68, (0, 269, ([(10000, 52500), (5250, 4216128), (5375, 842378), (-5625, 1650372), (1900, 14101), (1925, 10734), (-2450, 2736570), (1550, 1400), (1850, 3200), (2100, 200), (2400, 15848), (5100, 42416), (6200, 110933)], [(1375, 9418), (1500, 49070), (1625, 7735)], [184404, 189839, 183471, 180925], [(1550, 1850, 2100, 7, 1, 200, 1)], [], [(2400, 5100, 6200, 1, 3, 169195, -1, 12)]), (1, 135, (4, 190, (5, 190, ([(10000, 52500), (5500, 5594422), (-2250, 3555352), (1900, 124893)], [(1250, 5227), (1375, 62143)], [151518, 156788, 151202, 143574], [], [], []), ([(10000, 52500), (2250, 3211), (2125, 13), (5550, 914855), (5575, 3812437), (-6075, 3970848), (2400, 12817), (5350, 32936), (6800, 28819), (1850, 26100), (2025, 34800)], [(1750, 40527)], [152156, 153258, 150930, 149628], [], [(2400, 5350, 6800, 1, 3, 4117), (1850, 2025, 2400, 6, 1, 4350)], [])), (2, 34, (0, 279, (1, 121, (4, 211, (5, 155, (2, 17, ([(10000, 52500), (5500, 1941637), (5375, 3610492), (1450, 31311), (2150, 71568), (2200, 4473)], [(1000, 66374), (1125, 31405), (1250, 131273)], [171195, 183046, 172404, 157180], [(1450, 2150, 2200, 7, 1, 4473, 1)], [], []), ([(10000, 52500), (5375, 5050017), (2100, 67877), (2125, 37322), (2200, 31617), (5100, 252936), (6500, 221319), (1500, 11781), (2150, 1683)], [(1250, 80127), (1375, 61668)], [168163, 177270, 166380, 159858], [(1500, 2100, 2150, 7, 1, 1683, 1)], [(2200, 5100, 6500, 1, 3, 31617)], [])), ([(10000, 52500), (5375, 4105616), (2050, 17666), (2100, 49335), (-5850, 2081373), (1500, 4774), (2150, 682), (2600, 85514), (4900, 342056), (5700, 598598)], [(1500, 64027)], [178684, 182705, 178387, 174998], [(1500, 2100, 2150, 7, 1, 682, 1), (2600, 4900, 5700, 1, 3, 42757, -1)], [], [])), ([(10000, 52500), (5375, 4395072), (2125, 22974), (-5850, 3047315), (1650, 5299), (2150, 12112), (2200, 757), (2400, 48732), (4900, 194928), (5900, 341124)], [(1250, 28417), (1375, 47672)], [176681, 181949, 175607, 172392], [(1650, 2150, 2200, 7, 1, 757, 1), (2400, 4900, 5900, 1, 3, 24366, -1)], [], [])), ([(10000, 52500), (5375, 4445611), (-5850, 3150112), (1600, 1351), (2200, 3293), (2250, 1957), (1750, 2961), (2100, 6768), (2150, 13461), (2500, 43378), (5100, 173512), (6200, 303646), (1850, 840), (1950, 1646), (2025, 6584), (1550, 595)], [(1375, 14615), (1500, 70969)], [175649, 182337, 174504, 169980], [(1600, 2200, 2250, 7, 1, 193, 1), (1750, 2100, 2150, 7, 1, 423, 1), (2500, 5100, 6200, 1, 3, 21689, -1), (1850, 2150, 2200, 7, 1, 120, 1), (1950, 2025, 2250, 1, 2, 126, -1), (1550, 2150, 2200, 7, 1, 85, 1), (1950, 2025, 2150, 1, 2, 697, -1)], [], [])), (1, 121, (4, 211, (5, 155, ([(10000, 52500), (5500, 5231697), (2125, 130460), (1450, 4585), (2150, 10951), (2200, 655), (1550, 3297), (2100, 7536), (2500, 58376), (4750, 116752), (7100, 175128)], [(1250, 7499), (1375, 115958)], [155472, 164027, 154531, 145457], [(1450, 2150, 2200, 7, 1, 655, 1), (1550, 2100, 2150, 7, 1, 471, 1), (2500, 4750, 7100, 2, 3, 14594, -1)], [], []), (2, 17, (0, 284, ([(10000, 52500), (5500, 154996), (5375, 3789894), (-5950, 3238974), (1500, 15491), (2150, 36292), (2200, 2213), (1850, 646), (1950, 8772), (2500, 82424), (2100, 16874), (5100, 322528), (6200, 564424)], [(1500, 1584)], [168069, 163152, 170351, 168240], [(1500, 2150, 2200, 7, 1, 2213, 1), (1850, 1950, 2500, 1, 2, 128, -1), (1850, 1950, 2100, 1, 2, 195, -1), (1950, 2100, 2150, 7, 2, 884, 1), (2500, 5100, 6200, 1, 3, 40316, -1)], [], []), ([(10000, 52500), (5500, 1329013), (5375, 2529307), (2050, 14270), (2100, 3697), (-6025, 3414326), (1500, 14294), (2150, 32672), (2200, 2042), (1850, 1304), (1950, 5216), (2400, 9128), (2500, 83934), (5100, 335736), (6200, 587538)], [], [164535, 159857, 166793, 164094], [(1500, 2150, 2200, 7, 1, 2042, 1), (1850, 1950, 2400, 1, 2, 652, -1), (2500, 5100, 6200, 1, 3, 41967, -1)], [], [])), ([(10000, 52500), (2025, 50600), (2050, 48935), (5550, 4451687), (5575, 669834), (-6075, 2365055), (1500, 12215), (2150, 27920), (2200, 1745)], [(1500, 23349)], [145008, 142172, 143300, 145795], [(1500, 2150, 2200, 7, 1, 1745, 1)], [], []))), (5, 155, (2, 17, (0, 284, ([(10000, 52500), (5500, 3675154), (5375, 368905), (-5950, 4062547), (1450, 1127), (2200, 2576), (2250, 14881), (1550, 6440), (2300, 920), (2500, 63536), (5100, 254144), (6200, 444752)], [(1125, 3489), (1250, 15117), (1375, 61813)], [165536, 170774, 166493, 157884], [(1450, 2200, 2250, 7, 1, 161, 1), (1550, 2250, 2300, 7, 1, 920, 1), (2500, 5100, 6200, 1, 3, 31768, -1)], [], []), (1, 114, ([(10000, 52500), (5500, 4332383), (-6050, 4029560), (1500, 8148), (2250, 18624), (2300, 1164), (2600, 75020), (4900, 150040), (7400, 225060)], [(1125, 3683), (1250, 39811), (1375, 37636)], [162649, 167625, 163859, 154849], [(1500, 2250, 2300, 7, 1, 1164, 1), (2600, 4900, 7400, 2, 3, 18755, -1)], [], []), ([(10000, 52500), (5525, 2704463), (5550, 1343944), (-6075, 4237432), (1500, 5964), (2250, 13632), (2300, 4884), (2500, 57084), (5100, 228336), (6200, 399588), (1600, 1764), (2400, 252)], [(1125, 1745), (1250, 14033), (1375, 68899)], [161263, 166789, 162150, 152987], [(1500, 2250, 2300, 7, 1, 852, 1), (2500, 5100, 6200, 1, 3, 28542, -1), (1600, 2300, 2400, 7, 1, 252, 1)], [], []))), ([(10000, 52500), (5500, 144259), (5525, 3098640), (-6075, 3870497), (2100, 4948), (2150, 9896), (2200, 23012), (1850, 7903), (2250, 1129), (2800, 64747), (5350, 1035952), (6200, 453229)], [(1375, 48870), (1500, 19028)], [160917, 165901, 160108, 155051], [(1850, 2200, 2250, 7, 1, 1129, 1), (2800, 5350, 6200, 1, 3, 64747, 1)], [(2100, 2150, 2200, 4, 2, 1237)], [])), (2, 17, (0, 284, ([(10000, 52500), (5500, 5072831), (2125, 47398), (-5950, 2720443), (1450, 13254), (2200, 50736), (2250, 1274), (1500, 17344)], [], [148640, 140292, 147909, 153327], [(1450, 2200, 2250, 7, 1, 1274, 1), (1450, 1500, 2200, 1, 1, 2168, -1)], [], []), ([(10000, 52500), (5500, 5057781), (-6075, 2585116), (2100, 6848), (2150, 13696), (2200, 83648), (1500, 33600), (2250, 4800)], [(1500, 764)], [148042, 137819, 147546, 153512], [(1500, 2200, 2250, 7, 1, 4800, 1)], [(2100, 2150, 2200, 4, 2, 1712)], [])), ([(10000, 52500), (5525, 5082279), (-6075, 2560927), (2150, 30564), (2200, 18180), (2250, 39740), (2100, 14316), (1500, 16541), (2300, 2363)], [(1500, 21391), (1625, 14181)], [148149, 145990, 145277, 148986], [(1500, 2250, 2300, 7, 1, 2363, 1)], [(2150, 2200, 2250, 4, 2, 483), (2100, 2150, 2200, 4, 2, 3579)], [])))), (4, 211, (5, 155, ([(10000, 52500), (5500, 3871681), (2125, 117629), (5525, 1713474)], [(1500, 234563)], [162626, 183364, 158269, 144715], [], [], []), (2, 17, ([(10000, 52500), (2125, 4817), (5525, 3598347), (5550, 435101), (-6075, 4466802), (1600, 511), (2150, 1168), (2200, 13529), (2500, 53788), (5100, 215152), (6200, 376516), (1850, 5887), (2250, 841)], [(1500, 50710), (1625, 12825)], [161760, 166876, 161868, 154991], [(1600, 2150, 2200, 7, 1, 73, 1), (2500, 5100, 6200, 1, 3, 26894, -1), (1850, 2200, 2250, 7, 1, 841, 1)], [], []), ([(10000, 52500), (5575, 5043262), (-6075, 2805148), (1500, 1932), (2150, 20416), (2200, 1276), (1550, 777), (1650, 3374), (1950, 3338), (2025, 15374), (2300, 23366), (1850, 2849), (2100, 8088), (2400, 14154)], [(1500, 95918)], [150004, 156937, 146303, 144002], [(1500, 2150, 2200, 7, 1, 276, 1), (1550, 2150, 2200, 7, 1, 111, 1), (1650, 2150, 2200, 7, 1, 482, 1), (1950, 2025, 2300, 1, 2, 1669, -1), (1850, 2150, 2200, 7, 1, 407, 1), (2025, 2100, 2400, 1, 2, 1011, -1)], [], []))), (5, 155, ([(10000, 52500), (5575, 4961580), (-6075, 3261265), (2150, 5088), (2200, 10176), (2250, 26320), (1550, 9289), (2300, 1327)], [(750, 7239), (1375, 56277), (1500, 76309)], [154367, 164517, 151888, 144285], [(1550, 2250, 2300, 7, 1, 1327, 1)], [(2150, 2200, 2250, 4, 2, 1272)], []), ([(10000, 52500), (5550, 1155587), (5575, 3140315), (-6075, 4262420), (2150, 1503), (2200, 22824), (2250, 3399), (1500, 266), (2300, 119), (1850, 9506), (2100, 136), (2400, 952), (2600, 37074), (5100, 148296), (6200, 259518), (1600, 567)], [(1500, 78291)], [156164, 161795, 155110, 149441], [(1500, 2250, 2300, 7, 1, 38, 1), (1850, 2200, 2250, 7, 1, 1358, 1), (2100, 2150, 2400, 1, 2, 68, -1), (2600, 5100, 6200, 1, 3, 18537, -1), (1600, 2250, 2300, 7, 1, 81, 1)], [(2150, 2200, 2250, 7, 1, 137)], []))))), ([(10000, 52500), (5500, 893932), (2050, 26614), (2100, 10155), (5525, 3090260), (-6075, 3853622), (1600, 721), (2200, 1648), (2250, 103), (2500, 37673), (5350, 105483), (6500, 263707), (2675, 39370), (5100, 110234), (5900, 275585)], [(1250, 3899), (1375, 8794), (1500, 42946), (1625, 9175)], [159346, 164670, 158292, 153231], [(1600, 2200, 2250, 7, 1, 103, 1)], [], [(2500, 5350, 6500, 1, 3, 406861, -1, 16), (2675, 5100, 5900, 1, 3, 425188, -1, 16)]))), ([(10000, 52500), (2125, 1287), (5525, 1905331), (5550, 3111682), (-2725, 2699152), (-6075, 2853647), (1750, 2261), (2250, 10901), (2300, 323), (1950, 3025), (2200, 6160), (2025, 3656), (1650, 434), (2100, 2400), (2400, 4200)], [(1500, 4629), (1625, 70618)], [154131, 160545, 151946, 147553], [(1750, 2250, 2300, 7, 1, 323, 1), (1950, 2200, 2250, 7, 1, 323, 1), (1950, 2025, 2250, 1, 2, 382, -1), (1650, 2200, 2250, 7, 1, 62, 1), (2025, 2100, 2400, 1, 2, 300, -1)], [], []))), (0, 269, ([(10000, 52500), (5250, 5334357), (-5625, 983796), (1875, 21442), (1750, 9744), (1950, 32960), (2025, 2060), (1850, 4676)], [(1750, 896), (2000, 68032)], [188682, 192166, 183798, 182798], [(1750, 1950, 2025, 7, 1, 1392, 1), (1850, 1950, 2025, 7, 1, 668, 1)], [], []), (1, 135, (4, 190, (2, 102, ([(10000, 52500), (5500, 4100803), (1925, 6071), (-6075, 2694130), (1850, 9734), (2025, 35468), (2100, 990), (1950, 11216), (2400, 18891), (5100, 249004), (6200, 132235), (2675, 66614), (5900, 466298)], [(2250, 27231), (2500, 28641)], [163879, 168815, 161527, 155907], [(1850, 2025, 2100, 7, 2, 990, 1), (1850, 1950, 2025, 1, 2, 1402, -1)], [], [(2400, 5100, 6200, 1, 3, 213609, -1, 24), (2675, 5100, 5900, 1, 3, 719430, -1, 16)]), ([(10000, 52500), (5500, 5140484), (2050, 81927), (2100, 16543), (-6075, 2215420)], [], [163515, 153885, 153554, 151591], [], [], [])), (4, 215, ([(10000, 52500), (5500, 4931391), (2050, 6868), (2100, 129814), (-6075, 1032413), (2675, 31718), (5100, 104911), (5900, 222021), (2800, 7874), (5350, 26044), (6200, 55116)], [(2250, 14768), (2500, 33528)], [155949, 157933, 150153, 149218], [], [], [(2675, 5100, 5900, 1, 3, 358648, -1, 24), (2800, 5350, 6200, 1, 3, 89033, -1, 24)]), ([(10000, 52500), (2250, 23101), (5575, 4964128), (-6075, 3254942), (2150, 23084), (2200, 46168)], [(750, 11820), (2000, 10531), (2250, 12323)], [147859, 148484, 141399, 144123], [], [(2150, 2200, 2250, 4, 2, 5771)], []))), ([(10000, 52500), (2250, 78532), (5375, 5461292), (-6075, 423863)], [(2000, 104188), (2250, 81939)], [176186, 195089, 168390, 163877], [], [], [])))), ([(10000, 52500), (2500, 7336), (2250, 38494), (5375, 5205557), (-6075, 1613870)], [(2000, 196943)], [180465, 201495, 170764, 168187], [], [], [])), (1, 162, (2, 68, (0, 311, (1, 135, (4, 190, (5, 190, ([(10000, 52500), (6000, 1071431), (6125, 4756801), (1925, 271938)], [(1375, 104074), (1500, 9468)], [85432, 94446, 85614, 63669], [], [], []), ([(10000, 52500), (-6500, 2058462), (-6375, 2468314), (5675, 4333121), (1850, 20735), (2100, 10328), (2400, 3765), (1950, 17952), (2250, 2784), (2025, 376), (2500, 13623), (5500, 108984), (6800, 95361), (1750, 340), (2300, 11928)], [(1750, 42013)], [138857, 140821, 137554, 134190], [(1750, 1850, 2400, 1, 2, 170, -1), (1850, 1950, 2300, 1, 2, 852, -1)], [(1850, 2100, 2400, 7, 1, 1291), (1850, 1950, 2250, 6, 1, 1392), (1850, 2025, 2400, 6, 1, 47), (2500, 5500, 6800, 1, 3, 13623)], [])), (2, 34, (0, 300, (1, 121, (4, 211, ([(10000, 52500), (2100, 6433), (2125, 52453), (5550, 2793007), (-6075, 4174422), (2750, 81694), (5500, 1307104), (6500, 571858)], [(1375, 14133), (1500, 37848)], [153701, 157998, 154421, 146111], [(2750, 5500, 6500, 1, 3, 81694, 1)], [], []), (5, 155, (2, 17, (0, 295, ([(10000, 52500), (-6125, 4358255), (5600, 4088945), (-6100, 310695), (1500, 7714), (2200, 17632), (2250, 1102), (2750, 46836), (5350, 374688), (8150, 140508)], [(750, 16566), (1375, 70528)], [153501, 159210, 154287, 144486], [(1500, 2200, 2250, 7, 1, 1102, 1), (2750, 5350, 8150, 2, 3, 23418, 1)], [], []), ([(10000, 52500), (5675, 3978008), (-6175, 1834985), (-6200, 3222862), (1500, 7322), (2250, 16736), (2300, 1046), (2750, 48350), (5350, 386800), (8150, 145050)], [(1125, 14937), (1375, 67135)], [146846, 152178, 147866, 137190], [(1500, 2250, 2300, 7, 1, 1046, 1), (2750, 5350, 8150, 2, 3, 24175, 1)], [], [])), ([(10000, 52500), (5600, 3027167), (-6175, 639262), (-6200, 3546657), (2150, 2864), (2200, 28112), (2250, 4263), (1950, 9793), (2800, 69627), (5350, 1114032), (6200, 487389)], [(1375, 27979), (1500, 36030)], [155523, 160392, 154995, 148917], [(1950, 2200, 2250, 7, 1, 1399, 1), (2800, 5350, 6200, 1, 3, 69627, 1)], [(2150, 2200, 2250, 4, 2, 716)], [])), (2, 17, ([(10000, 52500), (-6250, 3566972), (5650, 3437007), (5675, 1414918), (2150, 8848), (2200, 17696), (2250, 76560), (1500, 29624), (2300, 4232)], [(1500, 1934)], [132353, 123252, 131888, 135300], [(1500, 2250, 2300, 7, 1, 4232, 1)], [(2150, 2200, 2250, 4, 2, 2212)], []), ([(10000, 52500), (-6250, 3896810), (5675, 119648), (5700, 4685985), (2150, 15172), (2200, 30344), (2250, 46084), (1500, 13524), (2300, 1932)], [(1500, 19746), (1625, 8213)], [131237, 129323, 128841, 129867], [(1500, 2250, 2300, 7, 1, 1932, 1)], [(2150, 2200, 2250, 4, 2, 3793)], [])))), (4, 211, ([(10000, 52500), (-6125, 4129858), (2125, 17421), (5575, 3478851), (-6100, 7362), (1950, 1120), (2025, 4480), (2400, 7840), (1750, 2450), (2150, 6584), (2200, 350), (2100, 246), (2500, 1722), (2750, 118810), (5350, 317989), (6200, 831664)], [(1500, 23629), (1625, 43818)], [155325, 161187, 154787, 147599], [(1950, 2025, 2400, 1, 2, 560, -1), (1750, 2150, 2200, 7, 1, 350, 1), (2100, 2150, 2500, 1, 2, 123, -1)], [], [(2750, 5350, 6200, 1, 3, 1268461, -1, 12)]), ([(10000, 52500), (5575, 3504738), (-6175, 1600203), (-6200, 2717571), (1550, 21), (2250, 12028), (2300, 3987), (1750, 5054), (2100, 466), (2150, 4855), (2200, 7454), (2750, 109452), (5350, 306466), (6200, 766164)], [(1500, 45530), (1625, 22013)], [154367, 159787, 153568, 147176], [(1550, 2250, 2300, 7, 1, 3, 1), (1750, 2250, 2300, 7, 1, 722, 1), (2100, 2150, 2300, 1, 2, 233, -1)], [], [(2150, 2200, 2250, 7, 1, 10871, 1, 1), (2750, 5350, 6200, 1, 3, 1182081, -1, 16)]))), ([(10000, 52500), (5750, 3468552), (-6250, 3198963), (-6375, 2460517), (2750, 78106), (5500, 312424), (6500, 546742), (2025, 6216), (2250, 14208), (2300, 888)], [(1500, 36378), (1625, 8508)], [134629, 138303, 135104, 126098], [(2750, 5500, 6500, 1, 3, 39053, -1), (2025, 2250, 2300, 7, 1, 888, 1)], [], [])), (0, 300, (1, 121, (4, 211, ([(10000, 52500), (-6125, 1252676), (2050, 8435), (2100, 68469), (5575, 3911450), (-6150, 1841621), (2025, 2420), (2250, 16940), (2750, 43755), (5500, 700080), (6500, 306285)], [(1000, 4206), (1500, 52555), (1625, 7052)], [148671, 153795, 146972, 142223], [(2025, 2100, 2250, 1, 2, 1210, -1), (2750, 5500, 6500, 1, 3, 43755, 1)], [], []), ([(10000, 52500), (5625, 3860136), (-6200, 2015607), (-6225, 2284243), (2150, 18800), (2200, 25936), (2250, 11024), (2100, 3888), (2750, 34994), (5500, 559904), (6500, 244958)], [(1125, 12801), (1250, 14172), (1375, 25562), (1500, 5423)], [145320, 149655, 143296, 139758], [(2750, 5500, 6500, 1, 3, 34994, 1)], [(2150, 2200, 2250, 4, 2, 2756), (2100, 2150, 2200, 4, 2, 972)], [])), ([(10000, 52500), (-6250, 4347852), (2100, 12203), (2125, 2192), (5675, 4320635), (2750, 15508), (5500, 248128), (6500, 108556), (1950, 11347), (2150, 25936), (2200, 1621)], [(1250, 6894), (1375, 22919), (1500, 47907), (1625, 871)], [142067, 148108, 140130, 134387], [(2750, 5500, 6500, 1, 3, 15508, 1), (1950, 2150, 2200, 7, 1, 1621, 1)], [], [])), ([(10000, 52500), (-6250, 3780277), (5875, 3828879), (-6375, 2081648), (2125, 23169), (2750, 47976), (5500, 191904), (6500, 335832), (2100, 1460), (2150, 5840), (2200, 1460)], [(1250, 4694), (1375, 8488), (1500, 23668), (1625, 2269)], [124331, 127560, 123793, 115726], [(2750, 5500, 6500, 1, 3, 23988, -1), (2100, 2150, 2200, 4, 2, 365, 1)], [], [])))), ([(10000, 52500), (-6500, 4127343), (-2750, 2150723), (2125, 3909), (5700, 4590349), (5725, 39828), (2150, 144), (2200, 3728), (2250, 1943), (1750, 1806), (2300, 5299), (2400, 7227), (1650, 119), (1850, 1505), (2025, 2029), (2100, 3944)], [(1625, 62092), (1750, 1963)], [135705, 141195, 133837, 127897], [(1750, 2300, 2400, 7, 1, 258, 1), (1650, 2250, 2300, 7, 1, 17, 1), (1850, 2200, 2250, 7, 1, 215, 1), (2025, 2100, 2400, 1, 2, 493, -1), (2025, 2300, 2400, 7, 2, 67, 1), (2025, 2250, 2300, 7, 1, 82, 1)], [(2150, 2200, 2250, 4, 2, 36)], [])), ([(10000, 52500), (2250, 8923), (-6500, 2711423), (6125, 3553577), (-6625, 4325379), (2125, 5430), (1750, 441), (2025, 2560), (2400, 63), (1850, 582), (2300, 194), (2800, 36014), (5700, 144056), (6800, 252098)], [(1625, 13824), (1750, 21155)], [103255, 106545, 103153, 91975], [(1750, 2025, 2400, 7, 1, 63, 1), (1850, 2025, 2300, 6, 1, 97, 1), (2800, 5700, 6800, 1, 3, 18007, -1)], [], [])), (0, 311, (1, 135, (4, 190, (2, 102, ([(10000, 52500), (2000, 14355), (-6250, 320695), (-6375, 3239440), (5575, 3507178), (1950, 12635), (2100, 28880), (2150, 1805), (2500, 12592), (5350, 373914), (6500, 88138), (2750, 100453), (6200, 703167)], [(2250, 519), (2500, 50352)], [151925, 156984, 150232, 143262], [(1950, 2100, 2150, 7, 2, 1805, 1)], [], [(2500, 5350, 6500, 1, 3, 142376, -1, 24), (2750, 5350, 6200, 1, 3, 1135885, -1, 24)]), ([(10000, 52500), (-6500, 4137363), (2050, 26572), (2100, 51537), (5700, 1363040), (5725, 3276861)], [], [138437, 131238, 130991, 126496], [], [], [])), (4, 215, ([(10000, 52500), (-6375, 2923684), (2100, 17424), (2125, 92708), (5650, 480327), (5675, 3889367), (2800, 52750), (5350, 174481), (6200, 369250)], [(2500, 29747)], [139164, 139519, 134281, 130686], [], [], [(2800, 5350, 6200, 1, 3, 596480, -1, 24)]), ([(10000, 52500), (5750, 1488300), (2250, 35270), (-6500, 4483752), (5725, 3073813), (2150, 14576), (2200, 29152)], [(2000, 8321), (2250, 20913)], [130431, 131452, 125431, 125244], [], [(2150, 2200, 2250, 4, 2, 3644)], []))), ([(10000, 52500), (5750, 3848695), (2250, 48980), (-6500, 4311336), (5725, 765768)], [(2000, 34479), (2250, 69507)], [134471, 145163, 130123, 122905], [], [], [])), ([(10000, 52500), (-6500, 1790658), (6125, 3773188), (-6625, 5048133), (2125, 29870), (2800, 21078), (5700, 84312), (6800, 147546)], [(2000, 22057), (2250, 174)], [102265, 103605, 100768, 90791], [(2800, 5700, 6800, 1, 3, 10539, -1)], [], []))), ([(10000, 52500), (5750, 4229142), (2500, 8713), (2250, 25193), (-6875, 4914243)], [(2000, 108283)], [131972, 144544, 126318, 119782], [], [], [])))))), (0, 166, ([(10000, 52500), (5000, 2872137), (4750, 2473587), (-1775, 6544922)], [(750, 7504)], [226286, 226651, 226792, 226651], [], [], []), (0, 249, (1, 108, (0, 220, ([(10000, 52500), (5250, 1360090), (5000, 4082758), (-2000, 8595493)], [], [200829, 200829, 200829, 200047], [], [], []), ([(10000, 52500), (5250, 3607839), (5000, 1857162), (-2250, 8270575), (1650, 1556), (1750, 3632), (1850, 3500)], [(1000, 232)], [189618, 189643, 189643, 188551], [(1650, 1750, 1850, 1, 0, 108, -1), (1650, 1750, 1850, 4, 2, 92, 1), (1650, 1750, 1850, 3, 0, 162, -1)], [], [])), ([(10000, 52500), (5250, 3999039), (5000, 1301123), (-5750, 994633), (-2250, 4713520), (1875, 14725)], [(1500, 35182), (1625, 14296)], [191192, 195522, 190332, 188621], [], [], [])), (1, 108, (0, 290, (1, 54, (0, 269, ([(10000, 52500), (-2250, 1579821), (5375, 4489899), (-5625, 3437317), (1200, 2064), (1300, 5504), (1375, 3440), (2100, 62962), (4500, 251848), (7800, 188886)], [(2500, 4)], [176519, 176520, 176522, 174445], [], [(1200, 1300, 1375, 3, 1, 320), (1200, 1300, 1375, 3, 0, 368), (2100, 4500, 7800, 2, 3, 31481)], []), (1, 27, ([(10000, 52500), (5500, 1574015), (5375, 3599901), (-2575, 1714401), (-6050, 1653526), (-2550, 6897275)], [], [166581, 166581, 166581, 164584], [], [], []), (4, 190, (5, 190, ([(10000, 52500), (5750, 5711030), (1875, 147408), (-2200, 7474335)], [], [117404, 117404, 117404, 107509], [], [], []), ([(10000, 52500), (5500, 4262667), (2250, 16169), (1900, 27750), (2125, 4772), (-2700, 254718), (-6025, 829384), (-6050, 3180683), (2300, 23476), (4750, 46952), (8150, 160926), (2100, 30166), (4500, 241328)], [], [162939, 161419, 162939, 159837], [(2300, 4750, 8150, 2, 3, 5869, -1), (2100, 4500, 8150, 2, 3, 15083, 1)], [], [])), ([(10000, 52500), (5500, 1960404), (5375, 2425402), (1900, 5000), (2125, 4103), (-6075, 3872958), (2300, 100680), (4750, 127344), (8150, 191016), (1950, 16191), (2400, 2313)], [], [163783, 163783, 160507, 162445], [(2300, 4750, 8150, 2, 3, 15918, -1), (1950, 2300, 2400, 7, 2, 2313, 1)], [], [])))), (2, 54, (0, 269, (1, 81, ([(10000, 52500), (-5500, 92930), (5375, 4224803), (-5625, 3528599), (1875, 11089), (-2475, 1032636), (1600, 5190), (1650, 8304), (1750, 3146), (1200, 14), (1850, 2), (2300, 59888), (4900, 479104), (8150, 179664)], [], [177536, 177538, 178102, 174045], [(1200, 1750, 1850, 7, 1, 2, 1), (2300, 4900, 8150, 2, 3, 29944, 1)], [(1600, 1650, 1750, 5, 0, 1038)], []), (4, 190, ([(10000, 52500), (5250, 1294459), (5375, 2430980), (-5625, 2640596), (1875, 5776), (1900, 49015), (2400, 57591), (4900, 11056), (5900, 19348), (5100, 877232), (6200, 383789)], [(1375, 47581)], [183254, 187010, 183496, 178467], [(2400, 4900, 5900, 1, 3, 1382, -1), (2400, 5100, 6200, 1, 3, 54827, 1)], [], []), ([(10000, 52500), (5250, 693121), (2000, 38263), (5375, 3520091), (-5625, 3246924), (2400, 65684), (4900, 262736), (5900, 459788)], [(1250, 916), (1375, 39036)], [179515, 182571, 179028, 176378], [(2400, 4900, 5900, 1, 3, 32842, -1)], [], []))), (1, 81, (4, 190, (5, 190, ([(10000, 52500), (-2250, 6861034), (1875, 6051), (1900, 130143), (5650, 5663830)], [(1000, 4472), (1125, 294)], [128682, 128949, 128820, 121490], [], [], []), ([(10000, 52500), (1875, 41049), (5525, 4240729), (-6075, 4453553), (2300, 55228), (4750, 220912), (8150, 165684)], [(2000, 10277)], [159076, 157638, 159280, 157473], [], [(2300, 4750, 8150, 2, 3, 27614)], [])), (2, 27, ([(10000, 52500), (5500, 1465025), (5375, 2420446), (1925, 34065), (-6075, 3952582), (-2450, 1051609), (2250, 16358), (4750, 65432), (8150, 330870), (2675, 93932), (5350, 375728)], [(750, 5012)], [162593, 162809, 161701, 161278], [], [(2250, 4750, 8150, 2, 3, 8179), (2675, 5350, 8150, 2, 3, 46966)], []), (0, 279, ([(10000, 52500), (5500, 266913), (5375, 4126131), (1900, 37009), (-5850, 3643497), (2250, 63068), (4750, 252272), (8150, 189204)], [(750, 6225), (1000, 6302)], [170297, 171046, 168165, 170620], [], [(2250, 4750, 8150, 2, 3, 31534)], []), ([(10000, 52500), (5500, 3887476), (5375, 73405), (1925, 32213), (1950, 10143), (-6050, 4353953), (2250, 23868), (4750, 95472), (8150, 287052), (2675, 71816), (5350, 287264)], [(750, 4153), (1000, 2173)], [156867, 157399, 155322, 155183], [], [(2250, 4750, 8150, 2, 3, 11934), (2675, 5350, 8150, 2, 3, 35908)], [])))), (4, 190, (5, 190, ([(10000, 52500), (-2250, 3628953), (1900, 137877), (5550, 5616815)], [(1250, 40463), (1375, 20221)], [144383, 148811, 144241, 136547], [], [], []), ([(10000, 52500), (1875, 40241), (5575, 4494233), (-6075, 4322608), (2300, 30052), (4750, 120208), (8150, 90156), (1850, 4781), (2100, 5464), (7800, 683)], [(1750, 7668), (2000, 18922)], [152425, 152708, 152176, 149703], [], [(2300, 4750, 8150, 2, 3, 15026), (1850, 2100, 7800, 7, 1, 683)], [])), (5, 190, (1, 98, (2, 27, (0, 279, (2, 13, ([(10000, 52500), (5500, 4214426), (-5750, 4891828), (2050, 662), (2100, 604), (-2600, 499399), (1500, 630), (1950, 1440), (2025, 90), (2300, 87748), (4500, 175496), (7100, 263244)], [(1000, 425), (1125, 7920)], [166646, 167136, 168611, 162433], [(1500, 1950, 2025, 7, 1, 90, 1), (2300, 4500, 7100, 2, 3, 21937, -1)], [], []), (1, 89, ([(10000, 52500), (5500, 112857), (5375, 3732608), (-5850, 4346538), (-2450, 1032702), (2500, 55184), (5100, 467744), (7800, 165552), (2025, 30876), (6800, 216132)], [(1000, 3936), (1125, 3103)], [169865, 170283, 169684, 168458], [], [(2500, 5100, 7800, 2, 3, 27592), (2025, 5100, 6800, 1, 3, 30876)], []), (4, 211, ([(10000, 52500), (5375, 3986915), (-5625, 1543948), (2100, 71693), (2200, 168220), (4750, 672880), (8150, 504660)], [(1250, 14537)], [167451, 168634, 168446, 163421], [], [(2200, 4750, 8150, 2, 3, 84110)], []), ([(10000, 52500), (5375, 3599705), (-5850, 5026870), (2250, 67231), (5350, 537848), (6800, 470617)], [(1125, 16157)], [166816, 167697, 165449, 165875], [], [(2250, 5350, 6800, 1, 3, 67231)], [])))), (2, 13, ([(10000, 52500), (-2750, 1750090), (2125, 1937), (5525, 3555086), (-5900, 4572967), (1200, 231), (1950, 784), (2025, 49), (1300, 112), (2500, 97830), (5100, 782640), (8150, 293490)], [(1125, 3037)], [162001, 162137, 164867, 155936], [(1200, 1950, 2025, 7, 1, 33, 1), (1300, 1950, 2025, 7, 1, 16, 1), (2500, 5100, 8150, 2, 3, 48915, 1)], [], []), (1, 89, (4, 211, ([(10000, 52500), (5625, 401653), (2125, 125573), (5650, 2757150), (2200, 311446), (4750, 1245784), (8150, 934338)], [], [149760, 149760, 154027, 136300], [], [(2200, 4750, 8150, 2, 3, 155723)], []), ([(10000, 52500), (5575, 4009311), (-6075, 5362226), (2250, 68628), (4750, 274512), (8150, 205884)], [(750, 688), (1000, 3573)], [151410, 151742, 149469, 149887], [], [(2250, 4750, 8150, 2, 3, 34314)], [])), (4, 211, ([(10000, 52500), (2125, 120898), (5550, 714138), (5575, 2544004), (2200, 297038), (4750, 1188152), (8150, 891114)], [], [153319, 153319, 158735, 141272], [], [(2200, 4750, 8150, 2, 3, 148519)], []), ([(10000, 52500), (5525, 1359484), (5550, 2144133), (-6075, 5596631), (2675, 10182), (5350, 500920), (8150, 30546), (2250, 57524), (6800, 402668)], [(1125, 13432)], [151416, 152118, 150196, 149049], [], [(2675, 5350, 8150, 2, 3, 5091), (2250, 5350, 6800, 1, 3, 57524)], []))))), (2, 41, (0, 279, (1, 89, ([(10000, 52500), (5375, 3362477), (1900, 2520), (-5850, 4794201), (2100, 41655), (5100, 333240), (6500, 586999), (2400, 42202), (5350, 337616)], [(1000, 6684), (1125, 1446)], [169845, 170256, 169021, 169013], [], [(2100, 5100, 6500, 1, 3, 41655), (2400, 5350, 6500, 1, 3, 42202)], []), (4, 211, ([(10000, 52500), (5375, 4027194), (-5625, 1485311), (2100, 77514), (2200, 163314), (4750, 653256), (8150, 489942)], [(750, 16996), (1250, 5676)], [168250, 169422, 169019, 164162], [], [(2200, 4750, 8150, 2, 3, 81657)], []), ([(10000, 52500), (5500, 64659), (5375, 3705830), (-5850, 4591059), (2200, 61229), (5100, 489832), (6500, 428603)], [(1125, 13654)], [169307, 170296, 167215, 169078], [], [(2200, 5100, 6500, 1, 3, 61229)], []))), (1, 89, (4, 211, ([(10000, 52500), (2125, 136263), (5650, 3245452), (2200, 298304), (4750, 1193216), (8150, 894912)], [], [151520, 151520, 155332, 137813], [], [(2200, 4750, 8150, 2, 3, 149152)], []), ([(10000, 52500), (5575, 4018660), (-6075, 5341709), (2250, 67936), (4750, 271744), (8150, 203808)], [(750, 9453)], [151592, 152037, 149682, 149835], [], [(2250, 4750, 8150, 2, 3, 33968)], [])), (4, 211, ([(10000, 52500), (5500, 3861722), (2125, 135597), (2200, 217804), (4750, 871216), (8150, 653412)], [(1375, 16332)], [155997, 157659, 158440, 147129], [], [(2200, 4750, 8150, 2, 3, 108902)], []), ([(10000, 52500), (5500, 3635712), (2125, 28245), (-5900, 3897285), (-5925, 905867), (2150, 840), (2200, 1680), (2250, 840), (2400, 9724), (6800, 68068), (2500, 80926), (5100, 647408), (8150, 242778)], [(1125, 2438)], [162657, 162813, 163012, 158580], [(2500, 5100, 8150, 2, 3, 40463, 1)], [(2150, 2200, 2250, 4, 2, 210), (2400, 5500, 6800, 1, 3, 9724)], [])))), (0, 279, (1, 89, ([(10000, 52500), (5500, 3774681), (2000, 34241), (-5750, 4266434), (5375, 207881), (-5625, 321482), (1975, 212), (2300, 66016), (4900, 528128), (8150, 198048)], [], [168211, 168211, 168310, 164563], [(2300, 4900, 8150, 2, 3, 33008, 1)], [], []), (4, 211, ([(10000, 52500), (5250, 3212969), (2100, 117978), (2150, 146996), (5100, 1175968), (6500, 1028972)], [(1250, 7945)], [166891, 168780, 166301, 163030], [], [(2150, 5100, 6500, 1, 3, 146996)], []), ([(10000, 52500), (5375, 3758723), (-5850, 4585100), (2200, 62119), (5100, 496952), (6500, 434833)], [(1125, 5147)], [169064, 169898, 166892, 169012], [], [(2200, 5100, 6500, 1, 3, 62119)], []))), (1, 89, (4, 211, ([(10000, 52500), (2125, 141027), (5575, 3426353), (2200, 271462), (4750, 1085848), (8150, 814386)], [], [157359, 157359, 160003, 144910], [], [(2200, 4750, 8150, 2, 3, 135731)], []), ([(10000, 52500), (2125, 22384), (5575, 4113342), (-6075, 4984468), (2300, 63834), (4900, 255336), (8150, 191502)], [(1000, 8925), (1125, 2849)], [150704, 151438, 148476, 149182], [], [(2300, 4900, 8150, 2, 3, 31917)], [])), (4, 211, ([(10000, 52500), (2125, 151866), (5525, 4204078), (2200, 176644), (4750, 706576), (8150, 529932)], [(1250, 8304)], [150174, 151893, 150528, 143065], [], [(2200, 4750, 8150, 2, 3, 88322)], []), ([(10000, 52500), (5500, 3726584), (2125, 25846), (-5925, 3689269), (-5950, 924598), (2150, 3644), (2200, 7288), (2250, 3941), (5350, 2376), (6800, 2079), (2500, 80724), (5100, 645792), (8150, 242172)], [(1125, 3509)], [163229, 163452, 163053, 159419], [(2500, 5100, 8150, 2, 3, 40362, 1)], [(2150, 2200, 2250, 4, 2, 911), (2250, 5350, 6800, 1, 3, 297)], [])))))), (2, 27, (0, 279, (4, 211, ([(10000, 52500), (5250, 4281543), (2125, 1092), (-5850, 58943), (2200, 77588), (5100, 620704), (6500, 543116), (1550, 13951), (2100, 58448), (2150, 3653), (1850, 11620)], [(1000, 10291), (1125, 41904), (1250, 72096)], [178291, 185032, 178555, 170833], [(1550, 2100, 2150, 7, 1, 1993, 1), (1850, 2100, 2150, 7, 1, 1660, 1)], [(2200, 5100, 6500, 1, 3, 77588)], []), ([(10000, 52500), (5500, 926334), (2250, 4116), (5375, 2972725), (2125, 33951), (-5850, 3814256), (1650, 1372), (2150, 3136), (2200, 196), (2600, 78906), (5100, 631248), (7800, 236718)], [(1125, 7896), (1250, 30463)], [172608, 175180, 172739, 168994], [(1650, 2150, 2200, 7, 1, 196, 1), (2600, 5100, 7800, 2, 3, 39453, 1)], [], [])), (4, 211, ([(10000, 52500), (5500, 1567367), (2125, 118687), (2200, 254545), (5100, 2036360), (6500, 1781815)], [(1375, 23579)], [152146, 154056, 158123, 139606], [], [(2200, 5100, 6500, 1, 3, 254545)], []), (2, 13, ([(10000, 52500), (5500, 3765105), (-5950, 201499), (-5975, 4549905), (1500, 4823), (2150, 13808), (2200, 863), (1750, 1218), (2500, 74026), (5100, 592208), (8150, 222078)], [(1125, 14836), (1250, 27636)], [165826, 168193, 167885, 159693], [(1500, 2150, 2200, 7, 1, 689, 1), (1750, 2150, 2200, 7, 1, 174, 1), (2500, 5100, 8150, 2, 3, 37013, 1)], [], []), ([(10000, 52500), (5500, 766922), (-6000, 4234637), (5375, 2888686), (2100, 10244), (2150, 20488), (2200, 10244), (2675, 89218), (5350, 713744), (8150, 267654)], [(1125, 4419), (1250, 25933)], [166785, 168918, 167156, 162899], [(2675, 5350, 8150, 2, 3, 44609, 1)], [(2100, 2150, 2200, 4, 2, 2561)], [])))), (2, 41, (0, 279, (4, 211, ([(10000, 52500), (5250, 1454956), (5375, 2447759), (2125, 138458), (2400, 132684), (4900, 530736), (5900, 928788)], [(1250, 15454), (1375, 31780)], [176480, 179997, 176816, 171453], [(2400, 4900, 5900, 1, 3, 66342, -1)], [], []), ([(10000, 52500), (5250, 1420676), (5375, 1579031), (2125, 37708), (-5850, 4081667), (2500, 74585), (5350, 1193360), (6500, 522095)], [(1250, 21725)], [174303, 175824, 174365, 171229], [(2500, 5350, 6500, 1, 3, 74585, 1)], [], [])), (4, 211, ([(10000, 52500), (5500, 1125587), (2125, 99691), (2300, 278449), (5100, 2227592), (6200, 1949143), (1375, 2583), (2150, 5904), (2200, 369)], [(1000, 525), (1250, 26243)], [165691, 167160, 169630, 157314], [(1375, 2150, 2200, 7, 1, 369, 1)], [(2300, 5100, 6200, 1, 3, 278449)], []), ([(10000, 52500), (5375, 2497779), (2125, 22485), (-5925, 4677145), (2150, 1604), (2200, 3208), (2250, 1604), (2500, 90463), (5350, 1447408), (6500, 633241)], [(1250, 6974)], [169372, 169867, 170441, 165108], [(2500, 5350, 6500, 1, 3, 90463, 1)], [(2150, 2200, 2250, 4, 2, 401)], []))), (0, 279, (4, 211, ([(10000, 52500), (5250, 1832125), (5375, 2245248), (2100, 48444), (2125, 88028), (2400, 117942), (4900, 471768), (5900, 825594)], [(1250, 6281), (1375, 47168)], [177311, 181339, 177068, 172448], [(2400, 4900, 5900, 1, 3, 58971, -1)], [], []), ([(10000, 52500), (5500, 1872684), (5375, 2073984), (2125, 4933), (-5850, 3810522), (2400, 75742), (4900, 302968), (5900, 530194), (2025, 2956), (2150, 23648), (2200, 8868)], [(1250, 20868), (1375, 855)], [171515, 173043, 170818, 168919], [(2400, 4900, 5900, 1, 3, 37871, -1), (2025, 2150, 2200, 2, 2, 1478, 1)], [], [])), (4, 211, ([(10000, 52500), (5500, 4643889), (2125, 182062), (2500, 153908), (4750, 307816), (7100, 461724)], [(1250, 33617)], [153921, 156293, 154682, 146565], [(2500, 4750, 7100, 2, 3, 38477, -1)], [], []), ([(10000, 52500), (5375, 2665537), (-5950, 2619885), (-5975, 1914621), (2100, 8348), (2150, 16696), (2200, 8348), (2500, 83743), (5350, 1339888), (6500, 586201)], [(1250, 9899)], [169761, 170463, 170300, 165575], [(2500, 5350, 6500, 1, 3, 83743, 1)], [(2100, 2150, 2200, 4, 2, 2087)], [])))))), ([(10000, 52500), (5250, 3657041), (2250, 76951), (5375, 1815625), (1875, 110502), (-6050, 55079)], [], [169712, 160347, 164267, 178890], [], [], []))))), (0, 269, (1, 81, ([(10000, 52500), (5500, 57201), (5375, 4056618), (-5625, 3765109), (1875, 10490), (1600, 4585), (1650, 7336), (1750, 2751), (2300, 30964), (5100, 247712), (6200, 216748), (2250, 54828), (4500, 109656), (7100, 164484)], [(750, 61)], [176973, 177133, 176977, 173608], [(2250, 4500, 7100, 2, 3, 13707, -1)], [(1600, 1650, 1750, 5, 0, 917), (2300, 5100, 6200, 1, 3, 30964)], []), (4, 190, (5, 190, ([(10000, 52500), (5250, 4630923), (1875, 79257), (2100, 54216), (5100, 220088), (6500, 192577), (1600, 3447), (1750, 9192), (1850, 5745), (4750, 213640), (5900, 186935)], [(1250, 17226), (1375, 50819)], [183421, 189098, 183095, 179207], [], [(2100, 5100, 6500, 1, 3, 27511), (1600, 1750, 1850, 3, 1, 1149), (2100, 4750, 5900, 1, 3, 26705)], []), ([(10000, 52500), (5250, 3504489), (2250, 7890), (5375, 1664551), (-5625, 1911841), (1875, 92014)], [(2000, 7126)], [180835, 178846, 180388, 184054], [], [], [])), ([(10000, 52500), (5250, 632237), (2000, 39406), (5375, 3622534), (-5625, 2413611), (1975, 14645), (2500, 72182), (4750, 288728), (5500, 505274)], [(1250, 15667), (1375, 25364)], [181865, 185233, 180575, 180268], [(2500, 4750, 5500, 1, 3, 36091, -1)], [], []))), (1, 81, (4, 190, (5, 190, ([(10000, 52500), (-2250, 5990852), (1875, 90772), (1900, 54538), (5650, 5663830)], [(750, 6748)], [128763, 129320, 128773, 121723], [], [], []), ([(10000, 52500), (2250, 17126), (1875, 73325), (5550, 4835117), (-6075, 3726615)], [], [150948, 148548, 150949, 151618], [], [], [])), ([(10000, 52500), (5500, 2335686), (2000, 24105), (-6000, 606281), (5375, 1656099), (2025, 30593), (-6025, 3360081), (2500, 64542), (5100, 516336), (8150, 193626)], [], [166447, 167021, 165138, 163203], [(2500, 5100, 8150, 2, 3, 32271, 1)], [], [])), (4, 190, (5, 190, ([(10000, 52500), (-2250, 1071770), (1875, 171319), (5600, 5643964)], [(1250, 54792), (1375, 17891)], [137984, 143784, 137354, 129559], [], [], []), ([(10000, 52500), (2250, 16652), (1875, 70601), (5525, 4809525), (-6075, 3741811)], [(2000, 2139)], [156031, 154320, 155670, 156499], [], [], [])), (5, 190, (2, 81, (0, 279, ([(10000, 52500), (5375, 4309789), (2025, 37661), (-5850, 3680277), (2400, 8641), (4900, 14291), (8150, 323311), (2500, 99130), (5100, 138782)], [(750, 2064), (1375, 22513)], [169608, 171770, 169060, 166162], [], [], [(2400, 4900, 8150, 2, 3, 48852, -1, 24), (2500, 5100, 8150, 2, 3, 535299, -1, 16)]), ([(10000, 52500), (5500, 4116661), (2000, 16159), (1975, 14596), (-6075, 4515416), (2750, 1908), (5350, 30528), (6200, 13356), (2500, 92423), (5100, 152854), (8150, 277269)], [(1250, 3441), (1375, 13549)], [157833, 159697, 157277, 153785], [(2750, 5350, 6200, 1, 3, 1908, 1)], [], [(2500, 5100, 8150, 2, 3, 522544, -1, 24)])), ([(10000, 52500), (2050, 59699), (2100, 14727), (5550, 3952144), (-6075, 3618463), (2750, 37965), (5350, 607440), (6200, 265755)], [], [152981, 156478, 151597, 150774], [(2750, 5350, 6200, 1, 3, 37965, 1)], [], [])), ([(10000, 52500), (5250, 3130148), (2250, 57388), (5375, 2247037), (1875, 94209), (-6050, 565306)], [(1750, 874)], [172106, 169185, 168628, 178095], [], [], []))))))), (1, 54, (0, 311, ([(10000, 52500), (-6375, 5170251), (5650, 1525849), (5675, 2419855), (-2450, 1156067), (1300, 1688), (1375, 3376), (1450, 1688), (2200, 61704), (4750, 246816), (8150, 185112)], [], [143406, 143406, 143409, 138454], [], [(1300, 1375, 1450, 4, 0, 211), (1300, 1375, 1450, 4, 1, 211), (2200, 4750, 8150, 2, 3, 30852)], []), ([(10000, 52500), (-6500, 3459568), (6125, 4268171), (-2875, 3005961), (-6625, 2539125), (1875, 15725)], [], [96029, 96029, 96029, 86705], [], [], [])), (2, 54, (0, 311, (1, 81, (4, 190, ([(10000, 52500), (2000, 14423), (-6250, 3605211), (-2875, 1422477), (2025, 26692), (5675, 4072456), (-6225, 494214), (2250, 53568), (4750, 428544), (8150, 160704)], [], [146315, 146315, 146827, 139735], [(2250, 4750, 8150, 2, 3, 26784, 1)], [], []), ([(10000, 52500), (-6375, 4995012), (1925, 21385), (1950, 15374), (5600, 3717949), (2300, 20896), (4900, 83584), (8150, 277716), (2675, 71676), (5350, 286704)], [(750, 2605), (1000, 1488), (1125, 4772), (3000, 140)], [145772, 146321, 144541, 142675], [], [(2300, 4900, 8150, 2, 3, 10448), (2675, 5350, 8150, 2, 3, 35838)], [])), (4, 190, (5, 190, ([(10000, 52500), (6125, 5836636), (1900, 266736), (1925, 8907)], [(1250, 33432), (1375, 75899)], [83075, 91413, 84129, 60799], [], [], []), ([(10000, 52500), (-6500, 3194684), (-6375, 1566130), (1875, 36610), (5650, 4149127), (2400, 42735), (4900, 163608), (8150, 122706), (1850, 3055), (2025, 4888)], [(1750, 1121), (2000, 24171)], [142456, 143186, 142348, 138118], [], [(2400, 4900, 8150, 2, 3, 20451), (1850, 2025, 2400, 5, 1, 611)], [])), (5, 190, (1, 98, (2, 27, (0, 300, (2, 13, ([(10000, 52500), (-2875, 1482659), (5650, 3414329), (-6100, 5061349), (1200, 112), (1950, 592), (2025, 37), (1300, 147), (2500, 97192), (5100, 777536), (8150, 291576)], [(750, 902)], [150728, 150739, 153456, 143489], [(1200, 1950, 2025, 7, 1, 16, 1), (1300, 1950, 2025, 7, 1, 21, 1), (2500, 5100, 8150, 2, 3, 48596, 1)], [], []), (1, 89, ([(10000, 52500), (-2500, 946860), (5600, 3574936), (-6175, 3448087), (-6200, 2074544), (2675, 49016), (5350, 447624), (8150, 147048), (2100, 31445), (7100, 220115)], [(1000, 2058), (1125, 1676)], [145375, 145599, 145376, 141468], [], [(2675, 5350, 8150, 2, 3, 24508), (2100, 5350, 7100, 1, 3, 31445)], []), (4, 211, ([(10000, 52500), (5875, 5724609), (2125, 206052), (-2525, 5101170)], [(1000, 23756), (1125, 13693)], [101966, 104156, 100901, 92695], [], [], []), ([(10000, 52500), (-6250, 604964), (5625, 3413059), (-6225, 5330741), (2250, 50755), (5350, 475160), (6800, 355285), (2675, 17280), (8150, 51840)], [(1125, 11700)], [144216, 144831, 143178, 141013], [], [(2250, 5350, 6800, 1, 3, 50755), (2675, 5350, 8150, 2, 3, 8640)], [])))), ([(10000, 52500), (-6250, 3501240), (-6375, 2853431), (2125, 726), (5725, 3501119), (2400, 70186), (4900, 142096), (8150, 325794), (2675, 38412), (5350, 153648)], [], [138847, 138847, 140636, 131531], [(2400, 4900, 8150, 2, 3, 17331, -1)], [(2400, 4900, 8150, 2, 3, 431), (2675, 5350, 8150, 2, 3, 19206)], [])), (2, 41, (0, 300, (1, 89, (4, 211, ([(10000, 52500), (6000, 4515571), (-2500, 4149881), (5875, 1254322), (2100, 243996)], [(1000, 33191)], [89115, 90916, 87151, 79454], [], [], []), ([(10000, 52500), (-6250, 5867952), (5650, 1150001), (5675, 2651823), (2300, 70762), (4900, 283048), (8150, 212286)], [(1000, 2462), (1125, 1243)], [143589, 143986, 142235, 140559], [], [(2300, 4900, 8150, 2, 3, 35381)], [])), (4, 211, ([(10000, 52500), (5875, 5724609), (2100, 100444), (2125, 128622), (-2525, 3524837)], [(1125, 38634), (1250, 13595)], [102338, 105582, 100413, 93282], [], [], []), ([(10000, 52500), (5625, 13704), (2125, 5920), (5650, 3521997), (-6075, 3956157), (-6100, 1328246), (2150, 6496), (2200, 12992), (2250, 6496), (2500, 84262), (5100, 674096), (8150, 252786)], [(1125, 1737)], [150534, 150646, 151023, 144944], [(2500, 5100, 8150, 2, 3, 42131, 1)], [(2150, 2200, 2250, 4, 2, 1624)], []))), ([(10000, 52500), (5750, 3258969), (-6375, 5670355), (2050, 10479), (2100, 12438), (2675, 15688), (5350, 62752), (8150, 283482), (2500, 78806), (5100, 630448)], [], [139833, 139833, 140884, 132405], [(2500, 5100, 8150, 2, 3, 39403, 1)], [(2675, 5350, 8150, 2, 3, 7844)], [])), (0, 300, (1, 89, ([(10000, 52500), (5625, 3528846), (2050, 13382), (2100, 20063), (-6075, 4671215), (-6100, 399399), (2675, 38), (5350, 152), (8150, 264252), (2500, 88046), (5100, 704368)], [], [152787, 152788, 153115, 146565], [(2500, 5100, 8150, 2, 3, 44023, 1)], [(2675, 5350, 8150, 2, 3, 19)], []), (4, 211, ([(10000, 52500), (5875, 5724609), (2100, 263368), (-2525, 1331931)], [(1125, 44646), (1250, 25389)], [102386, 106745, 99176, 94106], [], [], []), ([(10000, 52500), (5500, 3230513), (-6075, 2936073), (-6100, 2011846), (2150, 9764), (2200, 19528), (2250, 9764), (2675, 111924), (5350, 895392), (8150, 335772)], [], [158529, 158530, 158880, 153067], [(2675, 5350, 8150, 2, 3, 55962, 1)], [(2150, 2200, 2250, 4, 2, 2441)], []))), ([(10000, 52500), (2250, 3450), (-6250, 4262996), (5625, 3097201), (-6375, 1160195), (2125, 28197), (2675, 109204), (5350, 873632), (8150, 327612)], [], [148237, 148237, 149144, 140696], [(2675, 5350, 8150, 2, 3, 54602, 1)], [], [])))), (2, 27, (0, 300, (4, 211, ([(10000, 52500), (5875, 5729751), (2125, 181111), (-2575, 5790503)], [(1125, 3196), (1250, 38564)], [102514, 105455, 102619, 91563], [], [], []), ([(10000, 52500), (5575, 2991830), (-6075, 5717008), (2150, 3960), (2200, 7920), (2250, 3960), (2675, 121114), (5350, 968912), (8150, 363342)], [(1250, 7207)], [155122, 155641, 157715, 148328], [(2675, 5350, 8150, 2, 3, 60557, 1)], [(2150, 2200, 2250, 4, 2, 990)], [])), ([(10000, 52500), (2250, 4452), (-6250, 6210186), (5725, 2851696), (2500, 427), (5700, 3416), (7100, 2989), (1550, 1169), (2100, 2672), (2150, 167), (2675, 118242), (5350, 945936), (8150, 354726)], [(750, 1604), (1250, 5175)], [143632, 143986, 146487, 135014], [(1550, 2100, 2150, 7, 1, 167, 1), (2675, 5350, 8150, 2, 3, 59121, 1)], [(2500, 5700, 7100, 1, 3, 427)], [])), (2, 41, (0, 300, (4, 211, ([(10000, 52500), (5875, 5729751), (2125, 232055), (-2550, 2706781)], [(1250, 44312), (1375, 31101)], [102900, 108057, 100775, 92843], [], [], []), ([(10000, 52500), (5525, 2893937), (-6075, 5162178), (2150, 7976), (2200, 15952), (2250, 7976), (2800, 137166), (5350, 1097328), (7800, 411498)], [], [157988, 157988, 159421, 152359], [(2800, 5350, 7800, 2, 3, 68583, 1)], [(2150, 2200, 2250, 4, 2, 1994)], [])), ([(10000, 52500), (2250, 1780), (-6250, 5828473), (-6375, 236016), (2125, 13284), (5700, 2918437), (2500, 164), (7100, 1148), (2675, 114836), (5350, 918688), (8150, 344508)], [], [144764, 144764, 147017, 136639], [(2675, 5350, 8150, 2, 3, 57418, 1)], [(2500, 5700, 7100, 1, 3, 164)], [])), (0, 300, (4, 211, ([(10000, 52500), (5875, 5730345), (2100, 201470), (2125, 68054)], [(1250, 39162), (1375, 68859)], [104014, 111572, 100687, 93843], [], [], []), ([(10000, 52500), (5550, 3008335), (-6075, 5188364), (2150, 9792), (2200, 15456), (2250, 7040), (2100, 1376), (2800, 127660), (5350, 1021280), (7800, 382980)], [], [156487, 156487, 157494, 150843], [(2800, 5350, 7800, 2, 3, 63830, 1)], [(2150, 2200, 2250, 4, 2, 1760), (2100, 2150, 2200, 4, 2, 344)], [])), ([(10000, 52500), (5750, 3693263), (-6250, 3680237), (-6375, 2372030), (2050, 15561), (2500, 9067), (5700, 72536), (7100, 63469), (2600, 80888), (5100, 161776), (7800, 242664)], [], [133780, 133780, 134523, 126684], [(2600, 5100, 7800, 2, 3, 20222, -1)], [(2500, 5700, 7100, 1, 3, 9067)], []))))), ([(10000, 52500), (2500, 20955), (2250, 40478), (-6500, 3558023), (1875, 72363), (5650, 4740590)], [], [134084, 128508, 131021, 135623], [], [], [])))), ([(10000, 52500), (6000, 3494841), (2250, 2931), (-6500, 2398581), (-6625, 4541831), (2125, 10880), (2675, 77636), (5100, 155272), (7800, 232908)], [], [114086, 114086, 114735, 104203], [(2675, 5100, 7800, 2, 3, 19409, -1)], [], [])), (0, 311, (1, 81, (4, 190, (5, 190, ([(10000, 52500), (6250, 5884880), (-2250, 3484594), (1900, 292632)], [(750, 12225)], [63067, 64073, 63083, 44636], [], [], []), ([(10000, 52500), (2250, 17243), (-6500, 4832890), (1875, 59408), (5675, 288963), (5700, 4152372)], [], [134503, 132597, 134503, 132825], [], [], [])), ([(10000, 52500), (5625, 1596112), (-6375, 4939104), (1925, 16694), (1950, 25657), (5650, 1947241), (2250, 7445), (5350, 469976), (6800, 52115), (2500, 51302), (6500, 359114)], [(1125, 4166)], [142571, 143590, 140962, 139412], [], [(2250, 5350, 6800, 1, 3, 7445), (2500, 5350, 6500, 1, 3, 51302)], [])), (4, 190, (5, 190, ([(10000, 52500), (6000, 3036872), (6125, 2775386), (1925, 276481)], [(1250, 49471), (1375, 33212)], [87553, 94380, 87368, 69049], [], [], []), ([(10000, 52500), (2250, 21627), (-6500, 4727181), (1875, 57943), (5675, 4447825)], [(2000, 970)], [138441, 136973, 138128, 136713], [], [], [])), (5, 190, (2, 81, (0, 300, ([(10000, 52500), (-6125, 2503504), (2050, 13457), (2100, 32451), (5600, 2929720), (-6100, 2268093), (2675, 23284), (5100, 93136), (5900, 162988), (2750, 59136), (5500, 946176), (6500, 413952)], [(1250, 9244)], [150879, 152220, 150712, 145654], [(2675, 5100, 5900, 1, 3, 11642, -1), (2750, 5500, 6500, 1, 3, 59136, 1)], [], []), ([(10000, 52500), (5750, 2179040), (2250, 1426), (-6250, 6232064), (2125, 24201), (2750, 88677), (5700, 1418832), (6800, 620739)], [], [133814, 133814, 134376, 125021], [(2750, 5700, 6800, 1, 3, 88677, 1)], [], [])), ([(10000, 52500), (5625, 3500726), (-6375, 4530269), (2050, 21033), (2100, 41040), (2750, 44313), (5500, 709008), (6500, 310191)], [], [143325, 145975, 142431, 139066], [(2750, 5500, 6500, 1, 3, 44313, 1)], [], [])), ([(10000, 52500), (2500, 25783), (2250, 36060), (-6500, 3459267), (1875, 65359), (5650, 4369122), (5675, 398428)], [(1750, 650)], [134761, 132618, 132449, 134870], [], [], [])))), ([(10000, 52500), (-6500, 3828445), (6125, 3436821), (-6625, 3154501), (2100, 12454), (2125, 11479), (1750, 2870), (2150, 410), (2675, 7664), (5100, 15328), (7800, 22992), (2900, 42620), (5500, 340960), (8150, 127860)], [(750, 11076)], [106772, 107852, 107008, 96295], [(1750, 2100, 2150, 7, 0, 410, 1), (2675, 5100, 7800, 2, 3, 1916, -1), (2900, 5500, 8150, 2, 3, 21310, 1)], [], []))))), (0, 290, (1, 162, (2, 68, (0, 269, ([(10000, 52500), (5250, 4216128), (5375, 842378), (-5625, 1650372), (1900, 14101), (1925, 10734), (-2450, 2736570), (1550, 1400), (1850, 3200), (2100, 200), (2400, 15848), (5100, 42416), (6200, 110933)], [(1375, 9418), (1500, 49070), (1625, 7735)], [184404, 189839, 183471, 180925], [(1550, 1850, 2100, 7, 1, 200, 1)], [], [(2400, 5100, 6200, 1, 3, 169195, -1, 12)]), (1, 135, (4, 190, (5, 190, ([(10000, 52500), (5500, 5594422), (-2250, 3555352), (1900, 124893)], [(1250, 5227), (1375, 62143)], [151518, 156788, 151202, 143574], [], [], []), ([(10000, 52500), (2250, 3211), (2125, 13), (5550, 914855), (5575, 3812437), (-6075, 3970848), (2400, 12817), (5350, 32936), (6800, 28819), (1850, 26100), (2025, 34800)], [(1750, 40527)], [152156, 153258, 150930, 149628], [], [(2400, 5350, 6800, 1, 3, 4117), (1850, 2025, 2400, 6, 1, 4350)], [])), (2, 34, (0, 279, (1, 121, (4, 211, (5, 155, (2, 17, ([(10000, 52500), (5500, 1941637), (5375, 3610492), (1450, 31311), (2150, 71568), (2200, 4473)], [(1000, 66374), (1125, 31405), (1250, 131273)], [171195, 183046, 172404, 157180], [(1450, 2150, 2200, 7, 1, 4473, 1)], [], []), ([(10000, 52500), (5250, 1513254), (5375, 3178682), (2100, 28231), (2125, 87095), (1450, 1729), (2150, 813), (1550, 3962), (2400, 67800), (4900, 271200), (5900, 474600)], [(1250, 5978), (1375, 109201)], [177363, 185637, 176500, 170090], [(1450, 2100, 2150, 7, 1, 247, 1), (1550, 2100, 2150, 7, 1, 566, 1), (2400, 4900, 5900, 1, 3, 33900, -1)], [], [])), ([(10000, 52500), (5375, 4105616), (2050, 17666), (2100, 49335), (-5850, 2081373), (1500, 4774), (2150, 682), (2600, 85514), (4900, 342056), (5700, 598598)], [(1500, 64027)], [178684, 182705, 178387, 174998], [(1500, 2100, 2150, 7, 1, 682, 1), (2600, 4900, 5700, 1, 3, 42757, -1)], [], [])), ([(10000, 52500), (5375, 4395072), (2125, 22974), (-5850, 3047315), (1650, 5299), (2150, 12112), (2200, 757), (2400, 48732), (4900, 194928), (5900, 341124)], [(1250, 28417), (1375, 47672)], [176681, 181949, 175607, 172392], [(1650, 2150, 2200, 7, 1, 757, 1), (2400, 4900, 5900, 1, 3, 24366, -1)], [], [])), ([(10000, 52500), (5375, 4445611), (-5850, 3150112), (1600, 1351), (2200, 3293), (2250, 1957), (1750, 2961), (2100, 6768), (2150, 13461), (2500, 43378), (5100, 173512), (6200, 303646), (1850, 840), (1950, 1646), (2025, 6584), (1550, 595)], [(1375, 14615), (1500, 70969)], [175649, 182337, 174504, 169980], [(1600, 2200, 2250, 7, 1, 193, 1), (1750, 2100, 2150, 7, 1, 423, 1), (2500, 5100, 6200, 1, 3, 21689, -1), (1850, 2150, 2200, 7, 1, 120, 1), (1950, 2025, 2250, 1, 2, 126, -1), (1550, 2150, 2200, 7, 1, 85, 1), (1950, 2025, 2150, 1, 2, 697, -1)], [], [])), (1, 121, (4, 211, (5, 155, ([(10000, 52500), (5500, 5231697), (2125, 130460), (1450, 4585), (2150, 10951), (2200, 655), (1550, 3297), (2100, 7536), (2500, 58376), (4750, 116752), (7100, 175128)], [(1250, 7499), (1375, 115958)], [155472, 164027, 154531, 145457], [(1450, 2150, 2200, 7, 1, 655, 1), (1550, 2100, 2150, 7, 1, 471, 1), (2500, 4750, 7100, 2, 3, 14594, -1)], [], []), (2, 17, (0, 284, ([(10000, 52500), (5500, 154996), (5375, 3789894), (-5950, 3238974), (1500, 15491), (2150, 36292), (2200, 2213), (1850, 646), (1950, 8772), (2500, 82424), (2100, 16874), (5100, 322528), (6200, 564424)], [(1500, 1584)], [168069, 163152, 170351, 168240], [(1500, 2150, 2200, 7, 1, 2213, 1), (1850, 1950, 2500, 1, 2, 128, -1), (1850, 1950, 2100, 1, 2, 195, -1), (1950, 2100, 2150, 7, 2, 884, 1), (2500, 5100, 6200, 1, 3, 40316, -1)], [], []), ([(10000, 52500), (5500, 1329013), (5375, 2529307), (2050, 14270), (2100, 3697), (-6025, 3414326), (1500, 14294), (2150, 32672), (2200, 2042), (1850, 1304), (1950, 5216), (2400, 9128), (2500, 83934), (5100, 335736), (6200, 587538)], [], [164535, 159857, 166793, 164094], [(1500, 2150, 2200, 7, 1, 2042, 1), (1850, 1950, 2400, 1, 2, 652, -1), (2500, 5100, 6200, 1, 3, 41967, -1)], [], [])), ([(10000, 52500), (5500, 3783609), (2100, 31956), (2125, 20656), (-6050, 3081061), (1500, 546), (2150, 217), (1600, 973), (2600, 95400), (4900, 381600), (5700, 667800)], [(1500, 60678)], [170016, 174756, 170065, 164480], [(1500, 2100, 2150, 7, 1, 78, 1), (1600, 2100, 2150, 7, 1, 139, 1), (2600, 4900, 5700, 1, 3, 47700, -1)], [], []))), (5, 155, (2, 17, (0, 284, ([(10000, 52500), (5500, 3675154), (5375, 368905), (-5950, 4062547), (1450, 1127), (2200, 2576), (2250, 14881), (1550, 6440), (2300, 920), (2500, 63536), (5100, 254144), (6200, 444752)], [(1125, 3489), (1250, 15117), (1375, 61813)], [165536, 170774, 166493, 157884], [(1450, 2200, 2250, 7, 1, 161, 1), (1550, 2250, 2300, 7, 1, 920, 1), (2500, 5100, 6200, 1, 3, 31768, -1)], [], []), (1, 114, ([(10000, 52500), (5500, 4332383), (-6050, 4029560), (1500, 8148), (2250, 18624), (2300, 1164), (2600, 75020), (4900, 150040), (7400, 225060)], [(1125, 3683), (1250, 39811), (1375, 37636)], [162649, 167625, 163859, 154849], [(1500, 2250, 2300, 7, 1, 1164, 1), (2600, 4900, 7400, 2, 3, 18755, -1)], [], []), ([(10000, 52500), (5525, 2704463), (5550, 1343944), (-6075, 4237432), (1500, 5964), (2250, 13632), (2300, 4884), (2500, 57084), (5100, 228336), (6200, 399588), (1600, 1764), (2400, 252)], [(1125, 1745), (1250, 14033), (1375, 68899)], [161263, 166789, 162150, 152987], [(1500, 2250, 2300, 7, 1, 852, 1), (2500, 5100, 6200, 1, 3, 28542, -1), (1600, 2300, 2400, 7, 1, 252, 1)], [], []))), ([(10000, 52500), (5500, 1870480), (5525, 1230186), (-6075, 3957152), (2150, 14228), (2200, 13930), (2250, 3023), (1650, 3213), (2100, 4374), (2750, 69676), (5350, 1114816), (6200, 487732)], [(1375, 41845), (1500, 33107)], [163313, 169054, 162994, 156774], [(1650, 2200, 2250, 7, 1, 459, 1), (2100, 2150, 2200, 6, 1, 729, 1), (2750, 5350, 6200, 1, 3, 69676, 1)], [(2150, 2200, 2250, 4, 2, 641)], [])), (2, 17, (0, 284, ([(10000, 52500), (5500, 5072831), (2125, 47398), (-5950, 2720443), (1450, 13254), (2200, 50736), (2250, 1274), (1500, 17344)], [], [148640, 140292, 147909, 153327], [(1450, 2200, 2250, 7, 1, 1274, 1), (1450, 1500, 2200, 1, 1, 2168, -1)], [], []), ([(10000, 52500), (5500, 5057781), (-6075, 2585116), (2100, 6848), (2150, 13696), (2200, 83648), (1500, 33600), (2250, 4800)], [(1500, 764)], [148042, 137819, 147546, 153512], [(1500, 2200, 2250, 7, 1, 4800, 1)], [(2100, 2150, 2200, 4, 2, 1712)], [])), ([(10000, 52500), (2125, 40295), (5575, 5060696), (-6075, 2733349), (1450, 12761), (2200, 29168), (2250, 1823), (1550, 18865), (2300, 43120), (2400, 2695)], [], [139861, 130734, 138835, 143480], [(1450, 2200, 2250, 7, 1, 1823, 1), (1550, 2300, 2400, 7, 1, 2695, 1)], [], [])))), (4, 211, (5, 155, ([(10000, 52500), (5500, 3871681), (2125, 117629), (5525, 1713474)], [(1500, 234563)], [162626, 183364, 158269, 144715], [], [], []), (2, 17, ([(10000, 52500), (2125, 4817), (5525, 3598347), (5550, 435101), (-6075, 4466802), (1600, 511), (2150, 1168), (2200, 13529), (2500, 53788), (5100, 215152), (6200, 376516), (1850, 5887), (2250, 841)], [(1500, 50710), (1625, 12825)], [161760, 166876, 161868, 154991], [(1600, 2150, 2200, 7, 1, 73, 1), (2500, 5100, 6200, 1, 3, 26894, -1), (1850, 2200, 2250, 7, 1, 841, 1)], [], []), ([(10000, 52500), (5500, 3940680), (2125, 29498), (-6050, 3507410), (1550, 56), (2150, 1897), (2200, 96), (1650, 735), (2100, 6888), (1850, 392), (1750, 1400), (2675, 77254), (5100, 309016), (5900, 540778), (1600, 616), (2025, 278), (2300, 1946)], [(1500, 49635), (1625, 25757)], [165357, 171509, 164865, 158948], [(1550, 2150, 2200, 7, 1, 8, 1), (1650, 2100, 2150, 7, 1, 105, 1), (1850, 2100, 2150, 7, 1, 56, 1), (1750, 2100, 2150, 7, 1, 200, 1), (2675, 5100, 5900, 1, 3, 38627, -1), (1600, 2150, 2200, 7, 1, 88, 1), (2025, 2100, 2300, 1, 2, 139, -1)], [], []))), (5, 155, ([(10000, 52500), (5575, 4961580), (-6075, 3261265), (2150, 5088), (2200, 10176), (2250, 26320), (1550, 9289), (2300, 1327)], [(750, 7239), (1375, 56277), (1500, 76309)], [154367, 164517, 151888, 144285], [(1550, 2250, 2300, 7, 1, 1327, 1)], [(2150, 2200, 2250, 4, 2, 1272)], []), ([(10000, 52500), (5550, 1155587), (5575, 3140315), (-6075, 4262420), (2150, 1503), (2200, 22824), (2250, 3399), (1500, 266), (2300, 119), (1850, 9506), (2100, 136), (2400, 952), (2600, 37074), (5100, 148296), (6200, 259518), (1600, 567)], [(1500, 78291)], [156164, 161795, 155110, 149441], [(1500, 2250, 2300, 7, 1, 38, 1), (1850, 2200, 2250, 7, 1, 1358, 1), (2100, 2150, 2400, 1, 2, 68, -1), (2600, 5100, 6200, 1, 3, 18537, -1), (1600, 2250, 2300, 7, 1, 81, 1)], [(2150, 2200, 2250, 7, 1, 137)], []))))), (0, 279, (1, 121, (4, 211, ([(10000, 52500), (5375, 4419604), (2050, 32379), (2100, 71342), (-5850, 1098607), (2600, 74530), (4900, 298120), (5700, 521710)], [(1375, 38310), (1500, 40572)], [175181, 181455, 173461, 171286], [(2600, 4900, 5700, 1, 3, 37265, -1)], [], []), ([(10000, 52500), (5375, 4344345), (2125, 38202), (-5850, 2660686), (1500, 259), (2150, 12352), (2200, 4447), (2600, 58152), (4900, 232608), (5700, 407064), (2025, 1470)], [(1375, 28876), (1500, 37376)], [176422, 181665, 174131, 174027], [(1500, 2150, 2200, 7, 1, 37, 1), (2600, 4900, 5700, 1, 3, 29076, -1), (2025, 2150, 2200, 2, 2, 735, 1)], [], [])), ([(10000, 52500), (5375, 5002128), (2025, 6021), (2050, 43185), (-5850, 2225521), (1650, 2156), (2100, 8624), (2150, 539), (2600, 10758), (4900, 43032), (5700, 75306), (1550, 1239), (1750, 378)], [(1375, 4669), (1500, 105279)], [174802, 183504, 171932, 170095], [(1650, 2100, 2150, 7, 1, 308, 1), (2600, 4900, 5700, 1, 3, 5379, -1), (1550, 2100, 2150, 7, 1, 177, 1), (1750, 2100, 2150, 7, 1, 54, 1)], [], [])), (1, 121, (4, 211, ([(10000, 52500), (5500, 2386662), (5375, 1549343), (2050, 69211), (-6050, 2852611), (2400, 92944), (5100, 307428), (6200, 650603)], [(1375, 14044), (1500, 30896)], [165607, 169706, 165079, 160551], [], [], [(2400, 5100, 6200, 1, 3, 1050973, -1, 24)]), ([(10000, 52500), (5550, 3511503), (-6075, 3815510), (2100, 10500), (2150, 21000), (2200, 10852), (1500, 154), (2250, 22), (2675, 120443), (5100, 337240), (5900, 843099)], [(1375, 10009), (1500, 37072), (1625, 1316)], [161143, 165042, 159720, 157042], [(1500, 2200, 2250, 7, 1, 22, 1)], [(2100, 2150, 2200, 4, 2, 2625)], [(2675, 5100, 5900, 1, 3, 1300781, -1, 16)])), ([(10000, 52500), (2100, 24831), (2125, 12572), (5550, 19303), (5575, 3870165), (-6075, 3791854), (1750, 1589), (2150, 365), (1650, 966), (2675, 86871), (5100, 243239), (5900, 608097)], [(1500, 15113), (1625, 61462)], [159518, 166082, 158308, 152712], [(1750, 2100, 2150, 7, 1, 227, 1), (1650, 2100, 2150, 7, 1, 138, 1)], [], [(2675, 5100, 5900, 1, 3, 938206, -1, 16)]))))), ([(10000, 52500), (2125, 1287), (5525, 1905331), (5550, 3111682), (-2725, 2699152), (-6075, 2853647), (1750, 2261), (2250, 10901), (2300, 323), (1950, 3025), (2200, 6160), (2025, 3656), (1650, 434), (2100, 2400), (2400, 4200)], [(1500, 4629), (1625, 70618)], [154131, 160545, 151946, 147553], [(1750, 2250, 2300, 7, 1, 323, 1), (1950, 2200, 2250, 7, 1, 323, 1), (1950, 2025, 2250, 1, 2, 382, -1), (1650, 2200, 2250, 7, 1, 62, 1), (2025, 2100, 2400, 1, 2, 300, -1)], [], []))), (0, 269, ([(10000, 52500), (5250, 3633991), (5375, 1223137), (-5625, 2146240), (1900, 40770), (1925, 2776), (1550, 560), (1850, 1856), (2100, 336), (1500, 20), (2025, 12), (2400, 28016), (5100, 78444), (6200, 196110)], [(1375, 3599), (1500, 61285), (1625, 27138)], [184720, 192738, 183167, 180651], [(1550, 1850, 2100, 5, 1, 112, 1), (1500, 1850, 2025, 5, 1, 4, 1)], [], [(2400, 5100, 6200, 1, 3, 302569, -1, 16)]), (1, 135, (4, 190, ([(10000, 52500), (5500, 2848341), (2000, 35982), (5375, 953385), (1975, 12321), (-6050, 3176302), (1850, 96), (1950, 384), (2100, 672), (2675, 104379), (5100, 279367), (5900, 730653)], [(1500, 19077), (1625, 41032)], [169175, 174969, 168560, 163469], [(1850, 1950, 2100, 1, 2, 48, -1)], [], [(2675, 5100, 5900, 1, 3, 1114398, -1, 12)]), (2, 101, (0, 279, (1, 114, ([(10000, 52500), (5500, 862992), (2000, 39037), (5375, 2507775), (-5850, 3292505), (2675, 132535), (5100, 409314), (5900, 927742), (2400, 13649), (6200, 95541)], [(1375, 27950), (1500, 3736)], [173529, 176446, 172823, 170386], [], [], [(2675, 5100, 5900, 1, 3, 1431373, -1, 16), (2400, 5100, 6200, 1, 3, 147406, -1, 16)]), ([(10000, 52500), (5375, 4352463), (2025, 50119), (2050, 1967), (-5850, 2633163), (2400, 20077), (5100, 191385), (6200, 140539), (2675, 44635), (5900, 312440)], [(1500, 47268), (1625, 30709)], [174441, 181365, 172629, 170397], [], [], [(2400, 5100, 6200, 1, 3, 227024, -1, 24), (2675, 5100, 5900, 1, 3, 482050, -1, 16)])), (1, 121, (1, 114, (4, 216, ([(10000, 52500), (5500, 1457789), (5375, 3176637), (2100, 112586), (2125, 1074), (-6050, 1409264), (2500, 115885), (4750, 162239), (7100, 347654)], [(1250, 8260), (1375, 18599)], [165833, 169653, 164427, 162586], [], [], [(2500, 4750, 7100, 2, 3, 625777, -1, 16)]), ([(10000, 52500), (5600, 4920321), (-6075, 3519022), (2150, 24216), (2200, 48432), (2250, 24216)], [], [141559, 145367, 137196, 141738], [], [(2150, 2200, 2250, 4, 2, 6054)], [])), (4, 216, ([(10000, 52500), (5500, 741977), (-6000, 1762600), (5375, 2616932), (2100, 62155), (2125, 23053), (2675, 169191), (5100, 473735), (5900, 1184336)], [(1500, 47674)], [172512, 177581, 171573, 168040], [], [], [(2675, 5100, 5900, 1, 3, 1827260, -1, 16)]), ([(10000, 52500), (5600, 4913780), (-6075, 3551911), (2150, 22052), (2200, 44104), (2250, 22052)], [(1375, 11649), (1500, 13293)], [143182, 148084, 139063, 141826], [], [(2150, 2200, 2250, 4, 2, 5513)], []))), ([(10000, 52500), (2100, 16492), (2125, 22332), (5575, 3568604), (5600, 359163), (-6075, 3660793), (1650, 1204), (2150, 2936), (2200, 172), (1750, 1288), (2675, 86192), (5100, 241337), (5900, 603342)], [(1500, 19517), (1625, 55236)], [158380, 165012, 157047, 151616], [(1650, 2150, 2200, 7, 1, 172, 1), (1750, 2100, 2150, 7, 1, 184, 1)], [], [(2675, 5100, 5900, 1, 3, 930869, -1, 16)]))), ([(10000, 52500), (5375, 5388296), (2125, 130742), (-6075, 712915)], [], [164481, 174920, 162821, 165944], [], [], []))), ([(10000, 52500), (2250, 12055), (1875, 3871), (2125, 42460), (5525, 4989122), (-6075, 3017167)], [(1750, 126505)], [157751, 169832, 153971, 150420], [], [], [])))), ([(10000, 52500), (2500, 7336), (2250, 38494), (5375, 5205557), (-6075, 1613870)], [(1500, 224609)], [180465, 201495, 170764, 168187], [], [], [])), (1, 162, (2, 68, (0, 311, (1, 135, (4, 190, (5, 190, ([(10000, 52500), (6000, 1071431), (6125, 4756801), (1925, 271938)], [(1375, 104074), (1500, 9468)], [85432, 94446, 85614, 63669], [], [], []), ([(10000, 52500), (-6500, 2058462), (-6375, 2468314), (5675, 4333121), (1850, 20735), (2100, 10328), (2400, 3765), (1950, 17952), (2250, 2784), (2025, 376), (2500, 13623), (5500, 108984), (6800, 95361), (1750, 340), (2300, 11928)], [(1750, 42013)], [138857, 140821, 137554, 134190], [(1750, 1850, 2400, 1, 2, 170, -1), (1850, 1950, 2300, 1, 2, 852, -1)], [(1850, 2100, 2400, 7, 1, 1291), (1850, 1950, 2250, 6, 1, 1392), (1850, 2025, 2400, 6, 1, 47), (2500, 5500, 6800, 1, 3, 13623)], [])), (2, 34, (0, 300, (1, 121, (4, 211, ([(10000, 52500), (2100, 6433), (2125, 52453), (5550, 2793007), (-6075, 4174422), (2750, 81694), (5500, 1307104), (6500, 571858)], [(1375, 14133), (1500, 37848)], [153701, 157998, 154421, 146111], [(2750, 5500, 6500, 1, 3, 81694, 1)], [], []), (5, 155, (2, 17, (0, 295, ([(10000, 52500), (-6125, 4358255), (5600, 4088945), (-6100, 310695), (1500, 7714), (2200, 17632), (2250, 1102), (2750, 46836), (5350, 374688), (8150, 140508)], [(750, 16566), (1375, 70528)], [153501, 159210, 154287, 144486], [(1500, 2200, 2250, 7, 1, 1102, 1), (2750, 5350, 8150, 2, 3, 23418, 1)], [], []), ([(10000, 52500), (5675, 3978008), (-6175, 1834985), (-6200, 3222862), (1500, 7322), (2250, 16736), (2300, 1046), (2750, 48350), (5350, 386800), (8150, 145050)], [(1125, 14937), (1375, 67135)], [146846, 152178, 147866, 137190], [(1500, 2250, 2300, 7, 1, 1046, 1), (2750, 5350, 8150, 2, 3, 24175, 1)], [], [])), ([(10000, 52500), (5600, 2826584), (-6175, 3129227), (-6200, 1201602), (2150, 5372), (2200, 21368), (2250, 6036), (1850, 4648), (2800, 76763), (5350, 1228208), (6200, 537341)], [(1375, 23848), (1500, 43941)], [157343, 162688, 157254, 150216], [(1850, 2200, 2250, 7, 1, 664, 1), (2800, 5350, 6200, 1, 3, 76763, 1)], [(2150, 2200, 2250, 4, 2, 1343)], [])), (2, 17, ([(10000, 52500), (-6250, 3566972), (5650, 3437007), (5675, 1414918), (2150, 8848), (2200, 17696), (2250, 76560), (1500, 29624), (2300, 4232)], [(1500, 1934)], [132353, 123252, 131888, 135300], [(1500, 2250, 2300, 7, 1, 4232, 1)], [(2150, 2200, 2250, 4, 2, 2212)], []), ([(10000, 52500), (-6250, 3873477), (5675, 1661770), (5700, 3143566), (2100, 9476), (2150, 18952), (2200, 9476), (1500, 24402), (2250, 55776), (2300, 3486)], [], [129879, 122758, 128774, 131022], [(1500, 2250, 2300, 7, 1, 3486, 1)], [(2100, 2150, 2200, 4, 2, 2369)], [])))), (4, 211, ([(10000, 52500), (-6125, 4129858), (2125, 17421), (5575, 3478851), (-6100, 7362), (1950, 1120), (2025, 4480), (2400, 7840), (1750, 2450), (2150, 6584), (2200, 350), (2100, 246), (2500, 1722), (2750, 118810), (5350, 317989), (6200, 831664)], [(1500, 23629), (1625, 43818)], [155325, 161187, 154787, 147599], [(1950, 2025, 2400, 1, 2, 560, -1), (1750, 2150, 2200, 7, 1, 350, 1), (2100, 2150, 2500, 1, 2, 123, -1)], [], [(2750, 5350, 6200, 1, 3, 1268461, -1, 12)]), ([(10000, 52500), (5575, 3504738), (-6175, 1600203), (-6200, 2717571), (1550, 21), (2250, 12028), (2300, 3987), (1750, 5054), (2100, 466), (2150, 4855), (2200, 7454), (2750, 109452), (5350, 306466), (6200, 766164)], [(1500, 45530), (1625, 22013)], [154367, 159787, 153568, 147176], [(1550, 2250, 2300, 7, 1, 3, 1), (1750, 2250, 2300, 7, 1, 722, 1), (2100, 2150, 2300, 1, 2, 233, -1)], [], [(2150, 2200, 2250, 7, 1, 10871, 1, 1), (2750, 5350, 6200, 1, 3, 1182081, -1, 16)]))), ([(10000, 52500), (5750, 3468552), (-6250, 3198963), (-6375, 2460517), (2750, 78106), (5500, 312424), (6500, 546742), (2025, 6216), (2250, 14208), (2300, 888)], [(1500, 36378), (1625, 8508)], [134629, 138303, 135104, 126098], [(2750, 5500, 6500, 1, 3, 39053, -1), (2025, 2250, 2300, 7, 1, 888, 1)], [], [])), (0, 300, (1, 121, (4, 211, ([(10000, 52500), (2050, 5001), (2100, 79767), (5600, 4190331), (-6150, 366597), (-6175, 2848241), (2675, 60652), (5100, 242608), (5900, 424564)], [(1250, 5667), (1375, 21544), (1500, 28791)], [151515, 156083, 150306, 146014], [(2675, 5100, 5900, 1, 3, 30326, -1)], [], []), ([(10000, 52500), (-6125, 4301179), (5550, 3289841), (-6150, 539655), (2100, 7604), (2150, 15208), (2200, 8052), (1500, 196), (2250, 28), (2750, 123807), (5500, 346658), (6500, 866644)], [(1375, 2766), (1500, 26321)], [149279, 151966, 148453, 143673], [(1500, 2200, 2250, 7, 1, 28, 1)], [(2100, 2150, 2200, 4, 2, 1901)], [(2750, 5500, 6500, 1, 3, 1337107, -1, 16)])), ([(10000, 52500), (2250, 6148), (2125, 18340), (5600, 3667186), (-6200, 4322035), (1650, 63), (2300, 9), (1750, 2954), (2100, 6752), (2150, 422), (2400, 2148), (5100, 7105), (6200, 664807), (2750, 92825), (5350, 259909)], [(1625, 68394)], [151607, 157566, 150611, 144198], [(1650, 2250, 2300, 7, 1, 9, 1), (1750, 2100, 2150, 7, 1, 422, 1)], [], [(2400, 5100, 6200, 1, 3, 24287, -1, 24), (2750, 5350, 6200, 1, 3, 1002505, -1, 16)])), ([(10000, 52500), (5750, 3458887), (-6250, 2709618), (-6375, 2836103), (2100, 8890), (2125, 11730), (1650, 105), (2025, 240), (2300, 1113), (1750, 1830), (2750, 89387), (5500, 239625), (6500, 614414), (5350, 4315), (6200, 11285)], [(1625, 38805), (1750, 6078)], [136285, 140308, 136231, 127311], [(1650, 2025, 2300, 7, 1, 15, 1), (1750, 2100, 2300, 5, 1, 366, 1)], [], [(2750, 5500, 6500, 1, 3, 174167, -1, 16), (2750, 5500, 6500, 1, 3, 767642, -1, 8), (2750, 5350, 6200, 1, 3, 17211, -1, 12)])))), ([(10000, 52500), (-6500, 4127343), (-2750, 2150723), (2125, 3909), (5700, 4590349), (5725, 39828), (2150, 144), (2200, 3728), (2250, 1943), (1750, 1806), (2300, 5299), (2400, 7227), (1650, 119), (1850, 1505), (2025, 2029), (2100, 3944)], [(1625, 62092), (1750, 1963)], [135705, 141195, 133837, 127897], [(1750, 2300, 2400, 7, 1, 258, 1), (1650, 2250, 2300, 7, 1, 17, 1), (1850, 2200, 2250, 7, 1, 215, 1), (2025, 2100, 2400, 1, 2, 493, -1), (2025, 2300, 2400, 7, 2, 67, 1), (2025, 2250, 2300, 7, 1, 82, 1)], [(2150, 2200, 2250, 4, 2, 36)], [])), ([(10000, 52500), (2250, 8923), (-6500, 2711423), (6125, 3553577), (-6625, 4325379), (2125, 5430), (1750, 441), (2025, 2560), (2400, 63), (1850, 582), (2300, 194), (2800, 36014), (5700, 144056), (6800, 252098)], [(1625, 13824), (1750, 21155)], [103255, 106545, 103153, 91975], [(1750, 2025, 2400, 7, 1, 63, 1), (1850, 2025, 2300, 6, 1, 97, 1), (2800, 5700, 6800, 1, 3, 18007, -1)], [], [])), (0, 311, (1, 135, (4, 190, ([(10000, 52500), (2000, 23563), (-6250, 158374), (-6375, 4010728), (5600, 3619464), (1950, 7686), (2100, 17568), (2150, 1098), (2800, 11362), (5350, 262543), (6200, 659864), (2750, 82905)], [(1500, 12784), (1625, 5918), (1750, 34385)], [150608, 155890, 149855, 143539], [(1950, 2100, 2150, 7, 2, 1098, 1)], [], [(2800, 5350, 6200, 1, 3, 121306, -1, 12), (2750, 5350, 6200, 1, 3, 895365, -1, 16)]), (2, 101, (0, 300, (1, 121, (4, 211, ([(10000, 52500), (5625, 1062751), (2050, 26451), (2100, 96767), (5600, 3264838), (-6200, 2559485), (3100, 30621), (5500, 489936), (6200, 214347)], [(1375, 50543)], [143932, 149234, 141670, 139430], [(3100, 5500, 6200, 1, 3, 30621, 1)], [], []), ([(10000, 52500), (-6125, 4295646), (5550, 3291009), (-6150, 542690), (2100, 8108), (2150, 16216), (2200, 8108), (2750, 123744), (5500, 346483), (6500, 866206)], [(1500, 20748)], [149008, 151529, 148143, 143670], [], [(2100, 2150, 2200, 4, 2, 2027)], [(2750, 5500, 6500, 1, 3, 1336432, -1, 16)])), ([(10000, 52500), (5625, 1253039), (2100, 19161), (2125, 14800), (5600, 2518229), (-6200, 4192842), (1650, 1169), (2150, 5120), (2200, 320), (1750, 1071), (2800, 88352), (5350, 247384), (6200, 618460)], [(1500, 19587), (1625, 48697)], [150070, 156110, 148839, 142817], [(1650, 2150, 2200, 7, 1, 167, 1), (1750, 2150, 2200, 7, 1, 153, 1)], [], [(2800, 5350, 6200, 1, 3, 954194, -1, 16)])), ([(10000, 52500), (5750, 3572994), (-6250, 2813747), (-6375, 2766987), (2050, 25101), (2100, 5746), (2750, 79205), (5700, 221772), (6800, 554430)], [(1500, 6867), (1625, 24614), (1750, 2858)], [131240, 134846, 130984, 122997], [], [], [(2750, 5700, 6800, 1, 3, 855405, -1, 16)])), ([(10000, 52500), (2250, 9935), (-6500, 4109029), (2125, 75408), (5700, 1067981), (5725, 3580208)], [], [129738, 136283, 128742, 126218], [], [], []))), ([(10000, 52500), (2250, 28782), (-6500, 4510815), (1875, 4856), (2125, 17767), (5725, 4549253)], [(1750, 99509)], [135251, 144789, 132346, 126687], [], [], [])), ([(10000, 52500), (2250, 3610), (-6500, 2501918), (6125, 3591785), (-6625, 4507582), (2125, 16716), (2800, 33200), (5700, 132800), (6800, 232400)], [(1625, 10229), (1750, 23184)], [102829, 106087, 102613, 91782], [(2800, 5700, 6800, 1, 3, 16600, -1)], [], []))), ([(10000, 52500), (5750, 4229142), (2500, 8713), (2250, 25193), (-6875, 4914243)], [(1250, 86035), (2000, 46202)], [131971, 144544, 126318, 119782], [], [], [])))))))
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
    require(t==Q('.87') and ds[3]==Q('.023') and eps==Q('.001818'))
    require(k-d==Q('.815'))
    # Each late support misses one side of the axial row.
    for j,c in enumerate([89, 137, 217],1):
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
    q=Q('.351')
    require(2*q==Q('.702')<k-d)
    require(2*ds[3]*q**3-Q(3,2)*q*(q-Q('.333'))**2>eps)
    require(W==10**7 and C==10**8)
    global SPLITS
    SPLITS=iter(LATE_SPLITS)
    @lru_cache(maxsize=None)
    def cached_bound(up,lo,start,stop,atoms,bd,delta,prices,i,third,dirs,tensors,pairs):
        return joint_region(up,lo,start,stop,atoms,bd,delta,late=True,
                            lines=prices,line_slot=i,third=third,dirs=dirs,tensors=tensors,pairs=pairs)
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
        require(len(node)==6 and u<h and w<v and w<h)
        atoms,lines,bounds,tensors,dirs,pairs=node
        require(all(0<r<=10000 and p>0 for r,p in lines))
        require(len(bounds)==4 and atoms[0][0]==10000 and atoms[0][1]>=52500)
        r=min(b,v,h)
        first=[(0,r)]*2 if idx==-1 else [
            (0,min(89,r)) if i==idx else (w,r) for i in range(2)]
        slots=first+[(u,min(v,h)),(l,h)]
        for i,((mn,mx),bd) in enumerate(zip(slots,bounds)):
            upper,lower=[(h2,0),(h2,g2),(h3,g3),(540,0)][i]
            prices=tuple(lines) if i<2 else ()
            count+=cached_bound(upper,lower,mn,min(mx,upper),tuple(atoms),bd,23000 if i==3 else 0,
                        prices,i if dirs or tensors or pairs or prices else -1,u if i==3 else 0,tuple(dirs),tuple(tensors),tuple(pairs))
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
    eps=Q('.001818')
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
        return value+2*Q('.0018179')*a**3

    for data,v in zip(ds[:2],u[:2]):
        v*=Q('1.007') if v==Q('.125') else Q('1.010')
        require(plus_sides(data*v**3,v)>eps)
    # Count by cones in the original .55 ball. A local cap
    # replacement can introduce at most one additional neighbor.
    v=u[2]*Q('1.017')
    r=Q('.251')
    H=Q('.55')
    require(0<v<r<Q('.35')<H and A>Q('.195'))
    # The mean inward direction has length at most .74.
    require(A>Q('.1959') and 3*(4*A*Q('.74'))**2>1)
    u0=Q('.33765')
    require(u0**2+2*r*Q('.74')*u0+r*r<H*H)
    require(18*A*u0**3>(1-A)*H**3)
    cost=18*(r-v)**2*(2*r+v)/4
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
        (3710, 0, 10, [(329, [(10000, 10023114), (12750, 4317438)], [-2164976, -845087, -845087]), (411, [(10000, 8843482), (12750, 2562538), (-3250, 23094684)], [-1099407, -430368, -583810]), (493, [(10000, 8166977), (12250, 1812213), (-4000, 19043224), (-2000, 104054)], [-599393, -230779, -476746]), (661, [(10000, 7233743), (11500, 1152474), (-4750, 15282171), (-2000, 6607204)], [-34647, -10671, -379491])]),
        (3713, 10, 20, [(329, [(10000, 10042174), (12750, 4310800)], [-2172768, -846328, -846328]), (411, [(10000, 8858711), (12750, 2544288), (-3250, 22680716)], [-1091343, -426461, -581625]), (493, [(10000, 8169864), (12250, 1808735), (-4000, 18808267)], [-588205, -226876, -474916]), (660, [(10000, 7233733), (11250, 1139558), (-4750, 15204765), (-2000, 5579430)], [-21199, -3888, -374188])]),
        (3713, 20, 30, [(329, [(10000, 10069179), (12750, 4304092)], [-2181253, -847555, -847555]), (411, [(10000, 8873212), (12750, 2526904)], [-710418, -264118, -496788]), (493, [(10000, 8172022), (12250, 1806464)], [1171, 19843, -344659]), (660, [(10000, 7233830), (11250, 1139499)], [800250, 337478, -193095])]),
        (3720, 30, 40, [(328, [(10000, 10100733), (12750, 4299672)], [-2197057, -850941, -850941]), (410, [(10000, 8902902), (12750, 2509155)], [-722542, -262507, -494249]), (492, [(10000, 8184872), (12250, 1809473)], [-14727, 23496, -345997]), (659, [(10000, 7245549), (11250, 1146874)], [780646, 342256, -194632])]),
        (3720, 40, 50, [(328, [(10000, 10100733), (12750, 4299672)], [-2197057, -850941, -850941]), (410, [(10000, 8902902), (12750, 2509155)], [-726671, -258510, -494249]), (492, [(10000, 8184872), (12250, 1809473)], [-14727, 23496, -345997]), (659, [(10000, 7245549), (11250, 1146874)], [780646, 342256, -194632])]),
        (3730, 50, 60, [(327, [(10000, 10150905), (12750, 4287981)], [-2219874, -855456, -855456]), (409, [(10000, 8943030), (12750, 2478865)], [-737674, -252007, -494654]), (491, [(10000, 8196318), (12250, 1814344)], [-36128, 31509, -347412]), (657, [(10000, 7257243), (11250, 1151842)], [755584, 353808, -195712])]),
        (3730, 60, 70, [(327, [(10000, 10150905), (12750, 4287981)], [-2219874, -855456, -855456]), (409, [(10000, 8943030), (12750, 2478865)], [-737879, -252007, -494654]), (491, [(10000, 8196318), (12250, 1814344)], [-36128, 31509, -347412]), (657, [(10000, 7257243), (11250, 1151842)], [755584, 353808, -195712])]),
        (3730, 70, 80, [(327, [(10000, 10150905), (12750, 4287981)], [-2219874, -855456, -855456]), (409, [(10000, 8943030), (12750, 2478865)], [-737879, -252007, -494654]), (491, [(10000, 8196318), (12250, 1814344)], [-36128, 31509, -347412]), (657, [(10000, 7257243), (11250, 1151842)], [755584, 353808, -195712])]),
        (3742, 80, 85, [(326, [(10000, 10185127), (12750, 4279126)], [-2238246, -858595, -858595]), (489, [(10000, 8969019), (12250, 2174340)], [-616343, -197448, -441969]), (655, [(10000, 7281280), (11250, 1160215)], [712847, 356994, -197822])]),
        (3742, 85, 90, [(326, [(10000, 10185127), (12750, 4279126)], [-2238246, -858595, -858595]), (489, [(10000, 8969019), (12250, 2174340)], [-618468, -195154, -441969]), (655, [(10000, 7281280), (11250, 1160215)], [712847, 356994, -197822])]),
        (3740, 90, 100, [(326, [(10000, 10185127), (12750, 4279126)], [-2238246, -858595, -858595]), (489, [(10000, 8969019), (12250, 2174340)], [-622715, -192860, -439701]), (656, [(10000, 7281280), (11250, 1160215)], [712847, 356994, -197822])]),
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
        require(Q('.244')*Q('1.017')<=245*unit)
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
    require(Q('.249')>=Q('1.017')*u[2])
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
    lift=Q('1.165762')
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
    ceiling=Q(14250,14251)
    require(1/(1+beta)<=ceiling)
    print(json.dumps({"interval":["4000/4671",str(ceiling)]}))


if __name__ == "__main__":
    packing()
