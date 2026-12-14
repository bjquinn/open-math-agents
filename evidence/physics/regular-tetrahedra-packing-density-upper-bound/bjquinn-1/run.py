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
                for lo,hi in grad:
                    if coeff<0:lo,hi=hi,lo
                    g[q]+=coeff*lo
                    g[q+1]+=coeff*hi
                    q+=2
        u,v,w=center
        root=isqrt((u-v)**2+32*w*w)
        useZ=-3*(u+v)>root
        for ix,(s,t) in enumerate(((x0-x,y0-y),(x0-x,y1-y),(x1-x,y0-y),(x1-x,y1-y))):
            limits=[]
            for k,h in enumerate(center):
                a0,b0,c0,d0=g[2*k],g[2*k+1],g[6+2*k],g[7+2*k]
                if s<0:a0,b0=b0,a0
                if t<0:c0,d0=d0,c0
                limits.append((h-24000+(a0*s+c0*t)//C,
                               h+24001+(b0*s+d0*t)//C))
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
                # The radical is 1-Lipschitz in either diagonal.
                # Subtracting both diagonals gives a decreasing function.
                adj=max(j+l,(isqrt((i-k)**2+32*max(e*e,f*f))+1-i-k)//2+1)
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
                for lo,hi in grad:
                    if coeff<0:lo,hi=hi,lo
                    g[q]+=coeff*lo
                    g[q+1]+=coeff*hi
                    q+=2
        U,V,H=center
        direction=1 if slot==who else -1
        tau,d,v,w,rest=witness(direction*U,direction*V,direction*H,K*(3*p0-q0),K*q0)
        den=W*(3072+3*K*K+192*K)
        for ix,(s,t) in enumerate(((x0-x,y0-y),(x0-x,y1-y),(x1-x,y0-y),(x1-x,y1-y))):
            limits=[]
            for k,h in enumerate(center):
                a0,b0,c0,d0=g[2*k],g[2*k+1],g[6+2*k],g[7+2*k]
                if s<0:a0,b0=b0,a0
                if t<0:c0,d0=d0,c0
                limits.append((h-384000+(a0*s+c0*t)//C,
                               h+384001+(b0*s+d0*t)//C))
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


# The encoded constants contain JSON arrays of proof data only.
def unpack_rows(data):
    def freeze(a):
        return tuple(map(freeze,a)) if isinstance(a,list) else a
    return freeze(json.loads(bz2.decompress(base64.b85decode(data))))


FOUR = unpack_rows((
    b'LRx4!F+o`-Q&|Gx6t)14l3Rd(@DK)n-~b8=BoF{#d*3%wNJL7T-#{7w0002(@4MOT_Fzwd05>}T00Za)K%fV9kn}OtQAjF5Dv}j=-&_mcpJ&olD!#Q}O;+8`fN5>rv;YdD9F=$1y#N3J+wUF^y?_7;v_$*Yc~sW+9SQ|drk_nZdIiWG!JstT8VYF9ROo9<MO65Ca+KIS8avo+s*b2+0ZIa=Bi?xQM&5>wt%lj%jFf4bka+H$Xc`J!FwpDJ6`{eD@1ASh4@|piDv!SBYb5o$X(}AP4L<wtkFB-0-C!Md&XgKxH0KMz004RbAAQ|@^s0%pZ*x){sLyu{ZaR}OpsR$ccmR~Do|>8-h|n6ICW4Yuq3Q!8Kx%kEq?IP7hK!7XCXo=PsYLYv01|qtMA`z713(0b5G1Ka(haCH_(B)-k_G+$>-j(6v;2Qa0xS9`K!CWv@w~1eNdB0RFa1an)PWh!tw(th{A634&-}`1Gy5}2b~0D@F2}pB45)KS8FG^x4tHU*m)5OJd5;vXBW#AD%~TgDso?4uBC}~-<~-b}xUzY{wb#vQB<?DXgi$nLuAMiqY2|Qe#wLTSb@h4X_9;|C&9K*4$~vXaMzlk{RcdM8u-^%79lY}N22|)UuE!wS6<uJBTZC9kX&_*oLc!a&LU&=PQnIvX9eqUh6T}$TU|Kk5Zf)r8=EVf)n9fX-)@M%ORwq+4c172Fw;lCZEKL<A%VLpLA>)CrR&r>}8^npMoEwjZ1T$up*~!%2E4OWTQ9C+LK!O<F<5LbU6!`PSQdSXhs+*lqcML59k{I6X8`(>Uu|mm5hhp6BVxA}0xSg4#xr>Eds@`(;QBJx|_4?Lsu1`i=BC;}XJg+EV-M-Q`GzI84#7Nq^5(>PJaSOKaEAe+nF^eZO!P&LBs~DkcA%}4Az9RHntt?4-wU$d{=0zk*w#RKFqx|l^=bu!g$0cHNPA0t$U>8F4!=VZv5yIXgHyv88U5&?ZSEz^533WnJ1twrFvT_7TL!YeFx-u<Vh$K!}GSHpfdX7~(m^JZQj-1=Q$ss)wM&Z?Ab>K}QknTmZZ;qt7jjW8yE}|PNMp%7<a@mZ-G%<ZEft7XHBHi1;ud}Z)WXDJ}?ryqn!#b{YXgY05$sVrcaZbC+z6K1eT)~vy#hVy8Z=LQJYpUWSjgH5)rzz)RsO4~@e9>e*QUsZ@5Lm$+7?LPtlSG;zNuvTn6hcS{$U|g<TWz)CYg(_9Ci5!d<Be$Bi6WCJLWF8@J!cT%>=107`jVWaD+sMi7E5pQB~M!GC1ho^NFqdHj6g<sl9-f#sbe1->nStqgy;49Xj)N3N$=Fod4?gzN!B0C`7~snz}g&SI+)J07<%zo3TTk2JzyOEu%AE4P<B`q1(L8>6hQnkRANW!R?^6P;u+;N3Hn5au<&ul0gUmIA2W7=`qLE%EP~G%6_Xf4`H-w8Gv*kHNYMiae4l1J^UNY_H&>8nJ2pM@Cy9b25MX@S8TqhD>nO;t>njBm`T|4r4pMOP|1y3;dM6kxg@|9*j20fIwG3p$A?qTLK9UL_HX8cCZIH(X$t{!na904nlHr+{tb#a{>wUCaY!*nd+DlS}N|9x>E3PB`xiKO#y$eSvV_^Ac&QcZ#'
    b'#ye%>f2=GK7{q3cPvk2ww-{d7V<sYuf0;#J2`v?$%qp|<SQ?(DN5q=r1sR)iHo;AkaKl;i0r;RA&0#7nLy12#!bezsm$<V2vs@Fzos%rfd|~G);9*uwBl*S2dvgWU!UqCCB^U$*K2A0G&fnYQA{ZQ?dWXCTLr~N;*&+yb=Pv~BXRaMiqz>EI^~M^BwjUv*s=<5Pto}<Ai9eqjz~coWUa;#S`)o0QkBvlB@rN^UOirL{A@d~@g9%nUXkvUwWthoE5pASDvV_@;3M7SOsVYK&tPNuP%4YWI14exHF@~{3^7zPgH3JahL118>jN=1c2XD!fL^MMV^O{3ZLSreGLpTK?h<t?Mr7NhbOJP`cL4nlcIQ9MIhBG~+pSWrn7JlUe%_tR;i6`^x0MwJmNGB%JO8#X*K?IXf>n9NP<A_c$>O)wf{zDiZq&lB=hlqqpK4%!GezSXISr%3k?%Ap0NEho5aPCX<eNRv;B$bd{P6;a{&+7seF$q3|PtcCC3TjQtPvjO!^CaLT)<|&xz!733L^zUZ?ZhS_#&LiUH347;URnm)PC`0qK$w7afT0XdvQ!b`pb<d)!m&YQC+4aK+CtLE5~ZJH=bh*LMbBWL^X>@$uBa!h|AiANhzb8%9o?|Oma0CrORv)!i2rT~5CQy*(&4}1#`lp>9vb8RNBNP1{7dUFHqMZ1{RaU31*2l+|Fqxxe+b{sV99m;C-#X>L{kAMb^a8>SNjx7eTtvg@@TnZpUad)kAh3-Nl<1DYOVzZ)t(D8{bxNt&Qty{+~M3;6;)MLbU)-woj26hcg~^zTlg6VyK&)kn6yF9_&>Zb-`-JPANbe&JtbbXAHsS2Wsm8o<%>;KU5JOy@+(BWf4d_`2*n3KVuk#`AWLS3V?7Z<Z%*?r8UEv8yoHx2aAeMZu55w6aBioXf4Os}hb)kZFIO&J(Ty-qOin&|$%+))XA;Lr7?O;@2Y?>|U-)0@ALIfe<G-R(ND!BY>xE4wX~#jH7{+K|n(7V;K`Bg6qJ(u}5;2Prt3QFk!eN$<Qk;Kpr~LdO$7=T21e2D)|57rs|0q}d5AlD~U#RUkUiY|S0>g5Xy`lcuO-Kug!D)ZkQMlM^F_T#jy2>IHX0@myL1L5qdY8{I>IdWPz`nK|LqFQ7sn6WFBMODL^IXD{8qbqhPtQ<-o%+h1d`#OhO@{hD@79G)8(`X7V|LQ~GB!e6V`!s9BN^;~okZ^EdaprEbV!S1-5-h8y7j*MR=QWIx5dVmw%Wg)zUqpiG!}}oktA5ysH+rMv}+nDHAz%zij5W`&|;*q6oDF(M1_)OG?Oul88TF9D-$ucW{RT5$+8-PDluUKN=htj5f)7(WFoX$ER~W?L1IYSG-8ynYBoz6rkXTs8jM;>Hkp#Bv4bE{3oL9#2&s`8hzx9Ckjg+svS>_%S({W_Nvva1nA)PCt3_z2jf+O4p*D*lg0ZOCHjT7cjg3^6DABgXk~C<@L1a=Q0x<u05FxAm-}n{(S;}Aa-2ZTxv?Plw{WS-E|1HbSNLtaWD}`EjlQg0cMK0r_w-xp6%}OcROsvzy*C&9@M=Zm5R=4COrXofFl97l=327w)h!Fh=B#?SYKtGW676<c))GYmFQV5d~Wk@43'
    b'icpHDP@)ISFKm_|vZS$r(;7r;3=tTWmyL;nbZ|1KE-F;2AQcCf5d_5sACSaQiPpfzj0IJMHk*=Sb(Myph*uJ!P?*5TAbwzC0E~pjF^Ix`Z#k0293PM{<&l3fV=;tn4rPJsjGSh$SVR$1mZ7c0vd`)mFcHKwxf*27P~1wes>QUU5+W+prpqtXrfwBHW<GNhA<8t=#GR#1G``aWo-m;ie_7^!OjL4{nV(Z#x6~{IRi9cTgJ)?$8iFtu+xdndD#j>_w5L*#Mg683D9VbWi#`&f<tYV48n#sm^Bl=M(t?W-53Sa*WD!!ew#=qrvc|u%hV7VQA13WxxXeWU@|;4hlydsaw{zdd_{}R+6&_hw;!?jk7(Y|ziCqCjw8SzBh`3x#8HJW+m=|_nu{Em&5YMu`wcC~z5rFrdHXH2n<Wp?J4qV1<EK!wPou(TVl|Ue$4JaQ}L8KgSJxofA%w>6MR|70DsKXH{e_Q3(EqRieyH6JI)>P(RLC-m}c3g9pdrP*`!3#`tXjdtNhXa^%cMo7?oEg`+DY+GmqZ><5;G4AL#9)jSTZeh2<f5)2qnsPc981!4!QL3GDeJynobb5AE?k^zS!33Yt0;^Ymok{%=4LYLH^2^9<qcj~Zy~vo&a_;-Z-R6tN(v@2aWPLB$P6;TLQTseASMJX?<hGYX3KII$^sQ6By{ew#NDG%ZP9Ek3QB4cb8xN!K?ZFgSdw8yKUz3;mIH^)5%XYV8O(EHA~8RTaC^eTp5Bj}L5iS|ARa)2T*zCH<JqN*i;O0!VB2C3BnQNXrr~VTKy<{dlT#TqkV?gi1%tFO8HgD|%`BjCq8k2${sc)jb0pFXDZ*qBHYtb@ffv(W@u~MFb|fG_m4g{OY#4Te$Z-mj(Fs`;tOBNqmW!^8hmRRJyJ`zQ5V>UWfWI){@hnLyjQR9(m&En((vum%1@K~p5)ohmFeWhK#t_C6c9U3dXi*}-MAlD4I_eV)qL{3OFWuNan^QWAMHf2E8<v^T?<!?4f)+iOFsE%XUmMLqm>!n$+@*pjBGR1Ynl3FbS|TrqSGJ4WCvsn@DZ-auZciDiQ9VKO+`Q-6NW^YeX|L2-ohnaZ7L&*uq#8u{Hj4=_63{_go`8U&6c4H(I{YK|BsSF~Apn6b`!TS0bINR;V7`1`GmPxZj)GFliH+&2C<1&KH))Xy1YIu%IH5O?!vKXmj0ps)^my!3R_HT?Dq%vwB8o^Kb;e|&1EragW>8!przv*3m@M%q=3$uG1!M>V^~Ei@O%DQwy0P(@2j{s=Lb+uT;Ke}%WK>~oMnlpTAXpF~wD^GlWRz&zSlY5Bv9-KT>s=<S3Q4H~75SFZuo-HRVM<;JD~!fcmWZ%Km6#;NDMG|sEfS0<GlpTNfyOH08sJHUvgO7_1WG`FFbcpFL_{J1TmbMM7Dn@E?Yr#Y$^$q-+EaNm#t{SIdz3Z8eK6D=o1M4@W8rIH;&Lc8V0w8jOP19nL2ttdTS!t#PfQ{M>{WcIQ>Z+;Ze*c`c%wR^Az6d4ZSDdqZeRpGY-xdts}>|ZtZ`S>ccs8``LWO@VM2kNSrFp`Ns8NBwzmz25T?LE4ej0VJR0|ClJstYfR)AynQOu{YtwLYyT&m#46QSCW6a%H'
    b'_uSsWY;`|px`oTmhV}=-jbyc%Z(#+zD%h1lNzI0mx5*CO=J!ROOpGUzm_mDDX$+3aTDAx#yPzH90E)q(W(s%Xb7kFV3o_x&)ndkq7sCC$eO}-YFay9Lvk;*x!qLc=VC+uDQaNyl0Udk}$=5v<c1{7i*SDhkgjrf}V)f}8LxxZq<yh<CBV?+YRO8d7it;o^5rj?Q*yV7|?@HHmPMCe^N`@`L4K%JjgNnpfC>24JGrMG@^MJ8p(Jz7E@tx6N#0GadxiqSkGqua;#w0`uXA0~XJAC#_iio?xo4G{}!4ty)!KW}WHj!M=HyJ8+=y(FoV%u*4;Y#s=EM?O>qCm#51uN%oh)Xezl)72oLx_}UE1C-<X7-jIOC8GrkI8ny$%cn$v0N^l^cbR7JzEpII85!V<_@qusC(6S%}!ZME(>bG!h`^b`;gE$1OvCGTt<rzb~C<wFz1NunBi}__NbS7te-yJyhIJbtEpJKv({3ArD((_PKBl?aO)ILEDRdG$`Vu>tmuJL3fOO?$*;Srlpv7Ix!VV?z-O1dyoQh?3%O4<!?QK_U@{8Ukyb{U8O(PMV1j#ElPLlZpqpN-hmh9}aH{hb5HOR%dksso>`Qw4A)Ru>HPq(l6^gf&Tw@{?9|wqZfSnN87^9;~uVvX2nvWKMWO<NVoF?@UE%$H~@DV{kh!VsNOTpe+o%4IOuDDyNm?+-&8DU(<0*%cU6Qyt4K`u!I5k(drb;FqGK(2E*B+ju~ObG&bF2G`{=#o?p?m?U*Iagz^UwNE<7knRkRu@1aB~2L>PT(NwVJS^6Fi;R=aFeu%fkSxjf+89TVQLlbXRfr|V%99qcB__*>$SI}a3yV5k-mmI9gt4!z{J5vvqfd(J{%BW3?r&NH=PFaY2XABNOo%l88)23E;uaMnS(Lp7f{qTBQ(6pfP>n^^Er~VW#;RLy0pdX$UAqHRswgM2Bfe#x&sKKFH{=zTp^}62Kz*^9hNMv4yr1MQ_e_j-!@irhEbMO^&m;GEi{4}MYJ{~AT_G#-S;$v0Cj-2#9JhNbm5~JBT={~Otm*fbg0pk>!ckkkEV-1WbXU#9QftA2Hy}~E(8(aaxlSaOefFv853scK&7LLlPcF2X69Z<mz7%0u8qp<?XJ<;1)f?i_=Hzg=b>_*G8pA9qRf~V16#PKPUBrA1~6u4Z)Y}08Ep04Etzm)H9SG16-MT2(SxUs+RFBM<CfhoJifbq&N}YVlS<%hxo2lhA?@4hApmjAV6!gsa9um8r1Kg{69(#l*9phApAD6&d1q)m4-jV;GnB?Ns?Ha;*6$Z|_YE%eXQ>;g6S!%t6FIDV&_)O0=^Y+3z+Iv2AW<ImbqIXOur-8}5dLSw&nZOrtnoQATAj*}CKMDd<4p_-3nWe3>~P8;=MOzS#p!sJ{(Tv=rj%mQm9}NfV&b)`rHrCi5W?K%?z@&Hwz%9+9k}VW=DjsUTFtep<$p<f_cvPI64K%5CC@%Sobz+7Cfw$z%Zq67G-Y$|G9hJSGIYs#Gb21RWP5bF@tUz8JBYkW%w}f$HAe86YUjv>EfUhNp7*y_`PqheAGY75Zw5H)os+)suvp7_e0<(3tda)Ftd&f7;tl;GRDB5Ckock^Row+vPHS(E'
    b'JzDh^BnwRo_MpO28_MW%74ifjryP#uN+{@4Zk~3C#XX8Te0RMiCOkQs@ibQ;yAqR}uX<vl4Qo-v?c%mIgsnnjP0^Ahd=uVA7Mtm1E6EJQ^c%bm-RCxSsig;>o}9Ve#ObY1wZE{w!u4!9;gl%{MlGA>@3W#^m?qSreqnAaJvC@4eiPEyGMJ;FLLFeDAv%kvmInLPFsSRdwie2QPDOaBuImXaa=J+Pb@t8D)dp2`d6u0CdtvC;m=zY_!F6ZJM~F3bBMaz4?!BBNUVh2@ixb{t<WsD*yDWVuIybWJo93qS_an?T!REyoW<qUiI@2Q}?TB=~d&u53R0n|s0r%gQq2(=t5#3dNClH8BLn?2ni(F$)^JO}7{Hymt>*%xWg>mZNvYFN`y$(EF%RSlGEoxG)vR!_KY+WA(E#PaIv96345)}uq@)`BJ&$NUT(rpQP_phQz+;zanefu{4xcf0Zm5Wd!>X)LEDvPkbE+p0$!Qp;rrt+EZ>z1Xl-cR={KaT=M-l1=QXuBE<M7(D~zNG~7Uly4pdPOB?)8WV&48>`<#F51x;6vdS$<tHbRGhYPBka3pqu%$mzMy@Kd@2R@tCi*%QGXryyKbTtjMP9nCLpgBtCGEw-&3ADbA;AU4milk^&;b4XIbrD<4s(XOy%26#gb1Od}>@W<6<B=VLsjCu2DThVhBMDHCMJSML`qU6F}%Y0<Hd-IN=10DKF#f-{d!I@*++)eEDW~SMbbxydcZ3bjc}rXU~Ie{9`8H<DZAy$uCC!{A>Ep(SInY)4syv9muIFvrMk8?>X*B@|Ck~72d9fgL7Fs6d6~-N-L|VU{tP;LToLFRH*3|d0V2nCD`Q#sWjJ~!ArN@_-*@}4zYd&Q2_j!`$wvVrSouu4-qF?2K(EIx~-1F45;hi^D`x(Zzz`QF<3JEh=@NGv0|o*cQ2^lyzg6|8iFUp3TtQE=FC~;X2)9IxAgW}Z{IiAzP%bbaoD=azh|Wr<$tCdwU-el!<BOHFhs$HRb2X>&$PdriOM4Wqj_J4;iBW??dRr^u%AVG#8M~jvMu#Kg?5}#$nuPieRJ`w|3HVg%@<|%7MiRLcCu!x4qwai)cKA=4SuN-nq4ZOVjj6iG+!evMy7vTmU1tT$ML;CdWgO*z^@eN@ZWsW=|iH@D2gc=t<(3&NR_;7#cOLdsO0%g4KgL=_-f^*r(S<_yXrukCx18VPs_0b9}MUQ)HTyx;mj<35&Sa{AL02eZ`@D8)`{bv<M!e$kXjAkr`spsMczh#%()hvjDx~=Z<VUEY{u9^RX3HDRMZI*R(5;1*}ZaWS1c?c3~u1l8Oqb7_-cKRU-r*y<Dzgp6AY30e8%a%`OeH34v>EIYH~$#uf<_vzmZev=Ib=5YL3XflcJSqEFPlo)6QYuPhCBaiHF}k^_ffQrw?%NGc1G6%7eGk@l&nmpOSQUSxG6|)9*uFlR<afQ_`%vsQd2^_k|OIjgqyV1P;`G9uun6#B@tR6=!44FTQh;X2MKgh;ImUsw4~{?_$aIWwyJccRG(EG<)3=YE3R^rF!q@@Rycqtlwqw3Y?!1)$<I#@zSK-o@+%D?ra_PvLzX&OvSh5W^&WMOK#S6fyEz)-<?vSxt`Xihl{Mn'
    b'%ex-ci{AG6mlgztDM47C1_luwt(ZH~xdd5UGZj)G%WTzbw)67&b{n{dO*O^y-u$=Koe>0D)OiNMPjdV`U3wfw6xv6j{qqrw&kK&jrni_db*Xn7-dIi+;?Q#FNpMVMRXZ;!h{8F=I9y*-E24RRUsbn0<(gT@z>1zaR%J(AhPeC1v&Kixzck4BD-SvG^X;biGr=MRCEUaa-OVpp{`NB3hv(`!e_GQz!kMg!8eL?Y?Rsjtf{0M^sygnS??ojrnBrPjj<MD(Q_c|xOOdOpXRb~eS~4cwl<~@A8S&!#7G5S+n<vgT{LY+)Vkx!?n;Tx)%eJEn84&JWqHp2^Jw!*1c<^6)R6`S&nI}B=6@+`5BcXGo^IGgO8F=GZOMMPKvdn!p(?QT@Ml++Uaw`JG+Ubz+o3&ig;NA_F4c`p)*xchS)*z&~7(G4N$FoNYr+&|M!UpmJ2nQhQ%H6}=cL!Rli9T7;C1tMD*{7tY`p(}ATjOFet!mYH)yAOPR{>R{wH=}k!%6AkgjJ=&Qex9}0;(3USu74KSREDGX@PUe;S%NLZ=Q=rDtB=U3ik3)yuMWB0>cxpZQcKqoo@7x<930=9P|1&PF_a?+dH#<8@6&`GTv`2f!Au-GD{872ZFxcXi&j09@W=V0DP;ACi<>XTiKKF!aM`q0Bd~Y6bKl=I?w_Gvs6%$Mwm*3^@PLg3E$unAR!SD_vZNRS7v!q1j-XY#)(2d1RCEzBK`Nve|yEZw_U4zud|OPJ=6&lB%^nlp`i$(l_mqw+Cqa3`|<v#f2+TSY(;XVvM?gfbNL>fr5%@Cl+JFhl8!=R2b_<oF^_D@T4SwG-azWh_Q>?D+NE@#5vs|u%b2MA>OLda-rMt+FQ_EPrAezxxr5Vo&rr^=T8%9>`6+wgO=cFBBwH7132FP{{BvG>VKuA~mo|!-FZ9U%H87J?N9Ps(1Vo#Go>`L}sJC*P(P=Y@8l<D1qTG$|k(gc49J5(YDEfzMX?h_|9u!EmE>^QVCx|gV?W(^;i$8m_YCMOsC++OtQ}%1?gA$~om^N;CdBg=2r9^*v@+#fw1iQP%tBZ7>XN{snA*Pv{BeST$w7($#5ZA|=4CLu8ofY;_5?w21q*sh4u?eEOG|2F^ux_WX1oEOzIqAa1^uyKm#=<<iLF|c{l~h5BRt1AnExuk)D`r+8_p6EMUr~-*uYnVOMbDFyUJaWvn6GD=y4^19yQ@abysM?Qd$nPrM^z-ZS5U8vL){VPu?lZ9>g{!U6+E(q;Ziy06wffZ&i%WiLBYAK*;TOUhmF?F&vK4hC&RsI(}^D~@=HTAkqw1XROB@#noDGQg{EHZLeb-wQ6qJmH5j&bO-}Ch+h>Q|gd?*@WEx(+yQ^%^t&9?9d#_ZDldxxb%71sz?29P>W(>s9Uo%3j%;fy4HOm%(>csZ>AyW>XV|~~P_$6Cpl~?KcEm^%SR9yY;wO!x2WQdtWj{`fKJ5xy{itr`ro}}%e#3IJC-8|@@F=F+-$)i}BGOU=-9^xC=Xy1A7(b;o_GklsHQ-J#xz^7!Q7(uRwYlC-d;Dpqt&|l6^gh7-t{_41$%|JmNJH7Ve>btI;`}nSgN?OFxO^F6h#tKr>N}Dod1@y5Ndq7ZS289Gr'
    b'Vlay-Og`9qmJ^1uh7{*qW)IP-pv1~wEgtR|RDz-QpB#t5DyF963aF%QS9hF_7C4|wyM`_r^LHL~H)$2bechftgmaAfSxd&3o@hx_&4ER(`fqhMC&>wIJLq%Nuh7})d}Q~RklwuENa=KIA(`{r*3DZ0CzMT9$E_A|jzcL=SrYc@ocr%x3fyatBI$z-!pHB!_aEpwYzL^`+J3B#mbAl@tzxkI?|a<B(tyNe3xHLBUjj$lF;ZpyCted2Au3`C#qO%r@VcVrEhgV%$_&G9>TGfBtqElKLPFU2P(9uo$vh%%L|BJv8i~%nMTD^iK%_*$8qsE|A__;_?p;_>mB;r9uzCw-Ui##BSD78&$ID`BCe<l+hWq0a;0+hvj99(%En$ADk7$(RN1|iSnG51cg6n-=b?{2T>)#|@J~axT9m_|&I_T74&r@{`87h)XdOO?dC9dxfWKhn*ogSZQ;%l4a#`%d6c+%nrPY(U&LJO3qDTz-E&))J4zgBlD<Vl#0|7ycHa3_$FTam=^9z(WL;hNn~TfnsUFj`8iCrC#_ee8d|R*klNzGcK0-aSOk4@6Y-g?UytK@h(z^X=V5qC#-XH_7fT1d+U$%qaL5O7eNbQga?_<OQTpF4HfPy<HY^OH@A`W7oB~;`F^#apdB9OD~(HLxaOzb!@J$zBuB|k-p=pjl^E;e8I2B9;WzMeu5T)^D16kSbMgrXsBxLOX~B&zNlmq9rG8$+BS>yWHPL8LH8|pd8yMg8A(>%(Ybpv0WDlln#Dbf^A}{H(y~oceBhdwJ&Z)<Drw8eQddgj<54;DR^;XH1Xrwht^M`-H_E1n-sX+{LPKy&s$vkx^S+trx|$Q|U2n0wq^0>-VUfF$77xNU$M^9qt<HMkHDQVf6<oH(g9Ku)kC=rCFdoCj<^{bfCgN@S_bP^ta8OK2fOH;(<MP$G??~5^EKu3X9?eeGTM-4iJ2Lt=&2XV6zbmZScNqta8v($w7a_!9qACJXsyljuI5wkLVB#YzLo7g83RYOYOLJ{P4SIwFn$dfcK#3Wdx~r9*Pzt@Zs-b*|>${4$120b&=2oF+s2rJBX?c!^h4xs-1edvT=+{B0i>r9h&=z5)M9$9F(pw`gP~O8d^X^tM>AI`XRz-B-!6Hz)s>FPfH<x<RaU7x~+&a`8$(()SVlZ4P13ri$O@^3i?|$cf;r8?E<))piY0XS2XaZsa7^4BO0ez^MK4!h?Eh@hIy;c}DCMqML!bAgjG7`MG)#uLC`QIDW)$u8n5A3r{g-%5}eNBpHC>MM4k~)uvh!uQ4IF#}c&rQvDyPSsl^|iU8JXxQwyRC1_sB>Qo_`jk%n!%bK6_0L+)IQhKd*f_!<%L)jcXXX+_<AV%?os*57JFtiov3TT5FRf9>l3<#oLa<1`*-g~rt&R%TKryOs-7V&9=KxlK0URx(C%70s@m;q)Lp_%EuImoi-~_z4$<{|GdtN^+?=we)xR=b41YrHaD4iH9^#~U_m<70+M^KZFIKSQrq`0{-T2YN$v4I_aeo95*{q+uhuK$OzOhohw!WtlIjP52!4a(`v+sM>D*6k$6R55^W(pJe<K~spG+NI2zLQd>Im~-=8|{;I*i6uoREH@uyw(t6v2D)o'
    b'VjfWUy1d#NzAWp$rm&4=?$<o;J-3I1WtJW(A@kK#ldBc8^kH#E(5#(zm%_GM$6`RSsYYA#TLsLl!S)|)9VstWmkxo**_nBNbDOEDudvxqYSaB6BHkHLLFt4a-Im!o5kz>G<grRg)tV<O=E43|IEr|t$--qIl9QWl_nsQX>0ZW{OBS`E_tH;N@2~E0SCr{0bG|CE8J{&q`E8x;1`SnmWVgY4*k+>pBB<p1R(n=D^V`|I4Of-5Bqd#aP+NQXjhASKVV3VCxPs3Q9!E0;O-ISgt-O9c50UBfF%r~}g02nqn3{D*#hzx6+BkP=ha;4u&<T|ekwV2gi}#WiHJX!O-BzTcDou~7k*hXs34EPEdabQH<V$s9(8~SJGMf=la|(KG<;rwr5uJCTJD6TcpRj9^{oIl0^&98<nBSrslVuuZN=RZTsCgNz(aD_04i?zNfbW`Sz6%{1-wcj>q!-Bbwp12igd3wb0+o5-@VF3X&a1lB`X9wrSC1`S*AD8w?nWwp-rcnERFbvR@;lsG{LrI#-3i}%4|e3~<ZZo&F)L-!u|occcR}~-DCwcIi{G@DBYjybiI*1(>4d&jLJ)@Kf$NdyV&L$tF<F@6*K=1U{F0W{kH0NhdtLG?ROS4OooSBaL<-}q^EP$vsl9Z=ha-A#M)G@#Z^I#UROa1wLTN&X7+<5GIAdc5HG0M;5p@$$wl1T#C(`YQzB2?aanfNWM{S96cbF$IFg{r)^H6?azt#}`-NL&u#^kM@@E9k=hm)_*R=!U&R0n1iIrDhJU+*?gy(_58Ph6JYA5HwGc0!U~1)$Y1b$b1#o84Zy=f^%bDVb#xHB4wHt9q@*p06xRL_R03lwXmsrNuc@Dub6R6m*wHq$rQ7Y<CrVNFZwNiq-66=j<I|-ru9oU@M>?<Ph5;NYfSeEI){O>x9dXOz!Zg%T~&~$>bB62YMZB&HHL)=&dK;NtrDlTdOj1-n$U?hkB*Oij|HUk<A+qx}_a52s@$kwI2=&bX-pKamrVDI&m!P%w!g^wrZL4=^n0DMf8z|VP%D=d6l;c^tu{)C1E#Zkb1Q*PD#;aWeMl6e2=hyR1iwVm#x~G_I<W`CY5Dxz3?9ohWp}S#F5)B$V<T#Wj2L#-f?p~+9S_S8Zqg`&8nqK1k>AMN%V<`_;<>%j-3u;vW#n+^TU*JGZ7OUbiJAEh~F-cscV-o?S1!>8Sr$(#4u$Tvs&^=wN|0z^z`2*k+lz%2+g><j{ADVAbR@9#7ekWoME~AJX5^L{Vq7EY&hOYp`C@Y7cGekU<t#XfcX2H72<_v0~l=DvsEPld8Q570E5%qE7U{G)@(sQA=6{C!758lh}QCyp6?X2*u?ESMbL=wt(tuX8^S6E;G8>ebYQqJ9h-N$xD$-f&X`^mh6&wSlBU+=)<N5`r$zwqUJDSBctpV*2SV*@cZVF-xGa5PZEEfguQ|})9QE>Ru+3enkmrKqnuU(b@#ynS;A=Ls1kuv@@(VWWy83K6-EU4>-4W>KE;<qWXHDpAVtZT9I6k`CZ0QQBY7J?|apD!G5U{D8kyPN`wIGu61Mh&EX1CbtJrC;p#rT%{%Z;Z31*;ZZdwFwLI8|X?xLL$O5@2EQrGKI$g+fP&cS|iL'
    b'HpoFbH_K!Asqra{r{5v8CgW^jp1W(kN8SWJqOfyv=hU?xoDI9mtMU^6LF#1KF&k``VQ-?ad~o&=^lAm*=(jJJH_H&bmKY72**vLEU5Y=a_uIm56=i)d)fuaI^l!pHG~-c*kq>2xD^w!~*VRb$za_<<FQ0O(<o4I9WjJNBtI>ZSRj0%?9#_ngRgjCi@Uq!5Lhdyy*=%@g`f_;3N_L%UwZ|hBQwfbm)aCWrD0jUzS;&)p!>b*9QV`AYK8901c&YjlRvxV^TqYP>5=4n)V}ASRj?XW9XEe`Nw$T$;8iyHM<A=3I;<?rS)F$J_c`xg_s+sx+Jvws`rCGMMuHv&YwX$@=xl~STYv}f;u+1v5a}DmpFs^*ZvarEr(;QCn;g&~=Zt_DdK9q6b_eXnMx87EES7#CvruR8h)uT;z<iW!-LNb#e;OnyIfX+gXyibw|=}bgqPjzdi?rJ_A?cj3s9q+l*FwX6r`ErwTK1g$rwU((U=K3{abk8@Fdj0T+ICm+f6tWY%tk}(d2S=S>edxcgt*Qs;FylRKYU47PU(T<j$`LCH!WK{558vO}_OS6P`F#JJE4`k9=C|=+&C*Cf%iKj?N?dx|OJZAX^5;}Uu?%0L;E5?nw)*BTc4BU~+zlnC$>d^_>=r4bpWGt6dTKg$NP9zG?S1xbW(CKruM>XfN@dI|Tog_*1f4~Ub1O#SW$N@TJDcW#rsYv;&GK)V89@mZXKx1Z>F~2W^Jp|p4c7gUS{!zg&L}+H+3QeZ@bLHdzMpqAkMQR$YNWLHo$?u)X`jcwsU;fiCfj0C5~*@6VzT!0?8hEGrl!$qaay|e?PID@#fRDR=6zkQ`1+J8`YMbx)AKK7UaQC?`{$0*{H&DJJbUfDVZBalWrfdUFMW?*Sw`3TsQ0y@c2ndn5W#Hppu&Ya6$>Ox^gUg@$~Ck~c!5VxzJY?ZXR3+hAZcBkgy~G+R#2(-?Ph-5BVIv}H>+$i7NG(Xrnl63E9O@;oL!2GLK$h6{Ql&myng$`1*OZ&5%gy9DtR5|P-xQC246`f&fL1mEF$sDW9^<}J<KnLO?^WWK|S&&VmV)gFMkMk_XFI!*O`cL=zyh6iB0;zgaG3OOlAA8dG9XuxneYuxnZuK%}ASxpC6dGU2DR__^p1%BcH!rV9U0H2ow8{of>cN0n^0p*VpCr(EYDhzeHhQOj_4<8$`^L4+@mci*q5iq!!$=Im+>d^v6rG4*Rg3yn;-5z!TI%<nTfruFbp4bo^$OGLpE8nbbGY);4iiCKBK+NY(c;wVfD~1H7F~2*oGd@4P&H*S}lku}}5AHX}S{qTk8quSYuHO4B-c^!Y`lguMB@#QBuQB|-f{kcMY0iM`cAFAZvl5hPD1NVW9|HC6s`pTa|e+tdLH^9Sa8s?peyj8%vk?qiOgm$7vV#Y(x(`e4FsKC04t3l}3jyZBP!QLu0s^7wVKouPBmV8*jkrIyInq$Zw+v}qis>W9iv&ubo4vy~-qIW3UO)Rf`!;#5SdCM=Qe^+<2*+KcO_OD<VM_+KI2@3GtuA7+&!!DQItb0K-GXC2|a;JM}lfpP2w(RMI!zfVDw2^QFVHefwi!}RDZSc7jN5%;PEz!k$hm=^#$qJ;q{Iie+C'
    b')+0-|Ov!GvN(x^NLog7BbFJ7l+VmU_EYe`Y!nKkh-V8yC6*3#yo6;&<mvH5oBXU(S-GG96V|ko}5uNo}5uB5p0|IPnuUH+ii&eNC@V%<*TbWpK3~af#am~>O2W6RjDvGP=IFrwAt4w2)5_U1c>sst@x7j+|z)lSA=-4=jnQmt)X^!62!OdrP6h|{McHdaDOK+XNIx!iI5uRpDReqsTLbv9O@tsTtOtc$HF;+(|drf!GG~ULeXx}!?h}83*a#kKCIpTOTc#@|e)q>ZyzTHJ}31uE80(KOwP7w_#3sj3zhJujg5pJ&bUW>jI^=@1o*&t%&nrm2@!<7^?-qyxMh~#}KwDWt;nmaV-4CY#tW;%Lcs)Ez6Kn@>JkSYscj#mfn1O!-m>LqxBuxFN+X&I_9>jZde8x$uJe$oo(Q0JS2$Xa~e&6qp5U~)Damd{PQy8~G8$pK+_;GTYX&>^Xk#M|?jbs^})Sj4(a(HV3RlJbY8TEPMtfj*{_r<T7ah?tb_8D1u5rdNaIvEXfmZM41O?23ZbT64l<fJ`@p7;wPIM!cg*2h=@c{VL#*3N5pNi?Bd#(S?%=OD?cu2!(`ds?D{r;@iE+>UtfC<Vl(yb4}-*>8v$5j<__-a;`Bm4a}Uu=5Fz~E0Z$paMMgr2ZF?l!<a58a|%{qtGzODuJEUaEJwOnGnpHe&D_ywTPkR6D_LNdHz~GjJAhp|$04AII+(;kgc_7L>O>3HQP*zhZMxo^`Dy3m`r=Gqv^lojzP2OJ5gTQ)X_V5)&T}O-9ea<lD{Xq!IRg^!e@vcbd#zkbvZmdabM5NOrX+8yTdBs@jCSSb+^*gqnxpF})W#QMiWVQJOtc=8QgDiU`JNjPYEVpUs6JNs&<3NrQ@#C0oS}QH^>gcws&w~ZgYTQhRry^v8vLGR?n_uL+94(clV7{s=Kaa-*v=NC-o)Wz2;~#*##e5N`F_Fb%l896PoRAAV}}jyb$!KjT*gl@K`9=klij|?3Wjj8mfC1#YTv(s!O;PMKF~i!($@ZGI6L4B-E2AshXPFn)6<Y)n%hlQFCTn1!A1zrsQT{-c(YHF2{TW>W$xjDR)ueq*X@;{vCxWXR?6$S9X?2JWw^~RN#A!c<10j8PgdOby`Hr%#qqFA^6;5fy4jhN4R!BRn+#iHHhs(LRUIRq%S;a6!F)t!e;z$ZY3Xz}Wj^rL$8oK&Hs7SaA$>KRA#pu`#wWoIA9E~c8XYg@qF;qXty^YMLhz!(_4#Zqnz{L_7w7{xvc`N_7xLhJP+Sk_siaNd`Q8P{b8p++K3Y<x$e{zAhAw?P?`pi+Nh8p3+7L_^>b*Vp-dcHna{kZStxbY=GU`Cra$QWd)T#s36&57gviy)FEXNyF57Vb)OE4~^wo=_LrXZtsJ@yeldumBqRNj~+l);7@>~q2_rR66+mZhudc;wwAE~^fgwJ$VZGA=VtkCnOILm-3QrF7vk9WMpOepVb*KG&<!Iht}skU`-@E{2QVOz&JVhNI8CfJq*t0LFx;om1{-s8t$kDQwQmN{vQMg%_prA_n`N6YM@buv&R`-{y9Mvm#I-5u1iNhQD3r{E>-R^D)ooYvEU@R;Zkal1YX1%T)vW1!AOXbxKA@Ov5H>'
    b'Ta|1>-**f=L(HrPYD(Q0Y@g9t?LZJf;)gzEiXjzdh3+OH&yB<RHmBK`ZtpvV@hnZ=_CYRp^Kbe7C!Vpqkx|r0msNDnk!WT<aZ?PM3zFg*-cPvNO2KMbast(t7YBx^HOL=PdsAB8g{D{3+}<NJXB)05u>h{NPS`CNtxbu3bF@%YPG-{HE#ijJEmEO6?U5GD!Jva1?5Dx5Vg73t<vCrgI}4QF;wDke%-E(AMPHIAW!r7C%Y{`<!H({Y)3FpaRV{Hb_>nR*zImR7KJR@j$&lIQg>M|{<lc`0`zh1R-7eByIajVTj1iQ=+I6GN{14r=S-7H4H_K1-rndzBZf5b6R4le=V8F7J_-=%}h^Lk=a5cGXj;W`8@d;^{I+wGPiGua{_qG<7=Z3h~`iJTD{do|MCDeAF)PE7>5Su+QQV~?x?<;n(!RQ8mI#IpZLT}R_xC|`K0@n?tL4CckjU`fwjku9hOL1O`_?^OVb<)$e8J+@$hoa6(D8kKaxL8S)#a4o$YN_KjK>OuShF$l8nooI~HGMV7&t9WGqFuPPsykacK8IKprg(=gC+*|C&kHE2r!QtSFRml0Wj^$(mU7~yvgWhW>Pxpqt?!j#epjlp{qBdg^v-KS<ZYsPE>VnCiRjBLw=cU5q2zw~HD^~!Dq*fhLE@4rAtI&;Tb85s^>jKVpJ!c5v3fF{k-K;-5#Dwc2k8Y%;V@a23Otfm%Zj!VQnTh{q7(Jhuvab(-Y{=5uOS6ucA*k2Qv0smo~ccuZ#Bo6skb;iyd1+Y%F52m#h7#u2n2gQ$8eCtR;BUFK6kd9iH;I_4zzJ$cc2r!2wa_2W&;KZvTM$WxQ0>F2CIN7&g`4cP}C7?w{_{|x*VxpY42Ukhi{o+W9UT?T+<logy=le+{lWuvn{h2Runs(t2rvoYU^f?5PSp~;maZ=FnD_b=3h4LJBAeOo982SxGNYt6JsZvLOdhC5HrU+_Vtx~e-)X$)Y^=Q51N=)zq)CB^-!;lkr2MEWk*N0g+>O8m)F~fI=6k}cb+uux1H$AFPySYpPAkdP@-g1m+X9jm+Peczo<7pL{T<7vi^Qw4sNdgz5PFHDd@|P#V=~PJ2Pxf#9iQo)9i5WV$HNZb)mJZScTR1moTKsYN0yrG_hLiIw=YosLPjqQdgpWRu?`U<C*D670v0Y$#Nnhr?DQ++`g#Wv%XD3ENR0cpxk`<QiT@>6B#0u>3yO0e060U7&p!rNIjifj}ZMNs9C|7kRbM~`MCcn2ZpvU@H*VCo$CgyZ`yKwM4Ojpa=A@>zWfrOg$lGpYqUSw@t`xl7Mp4q5HRWr`39n^eLEn0eL8Qvu8%NX?9Hw_?2}5IU0md{0;sW>3G`mhe)}dYz)#!fnf9mo7e_^55z_fVYXN<1^On<h2#3~NIZ^SO^pkPWo%auaP1;pl88lXC<(xp1x4CQfTgbmFH?;FVrUu@G^G|lo?0lG;Y~t0p>i6P@OkuJXkxM6jm>G-vsj@Znz(KN}XRYxxw7zI{ABR{qStGji)jRjKlsD0O8?D9Wx;JlCG@%k!qB%cR{<^wKBPS%R%ygCe!^_FufP09A#nZ#6i*Z{YT58(I#9B+%Z&nF(%halyTGq2-Y7u8%OjAMx<2@ln'
    b'El{W=+og;2uo?B9WuJihh^UL}7=s<zilkq2vs`AVcD;UH^+d!vnUBs&%MP&q7v$u}FW}Xb{E*0m;al?0AHR@x+tJ<GVO{1MeL*N@!~_krHi5LhlNo`ja`Wc3f=;EMn98S3xEf=#<#*SJQ)|WL*&U^E7b_Obq0B;{$;~|vFAKjja>+G!AbKq>MmxDwk~isU#wusRXK#xZoeIC1#@1Jn6R=qk1$Cy)mM5<$SS^H`TvBxJ2e+h?d}vOW&w8cT4<EmDfLKaDz7w0bJ09<OrQdXCHX^fi2dpCf!TC%sS;ZhzUXo9pg@bx!ns2avsKvP)c41;31g6-8$V<J+a>{X=W9pQ#%JnVwbwMFECmzio-1I`0c7I?NHe>g63x4)tqaci5@*ke)he+G5u1|F!gvm2k3w%61;x-j{V%TfcykS?qvYrb}oZ{j&4!G$125yuV))8)w)iY~hY9*ffV5#@tZdCW!dgf5$xrHC)r9l(Z^bJNKmjW0S-0fGAPYQb@z(y~+M}ah`A3mA^*FJxC`nVQ#F)?4hz5@6`197hC$Gi#f&%UhYe34fzbqagj$c5%Oim9WA%*JLA<a&~(zJXGYINkQ1?CRsatWP%A-a~}*o>oDV;p^^!HXqN`ALNm%vh|pAf4>eAAZ7gJHKiYT`HrU@qlYi$okxkX5oE?z6{lEycPj)8syvbDf)LOU85>?-ry?QVG9*g7q^h)@CPyq}Nga;PYQd_@?nu2^fgmowR-&BLg3z$L1s}i)$#dMWjb9X1obYdCt~r8b&)e|vtDSIIxxW`zRjp5^1}0V}Mv@`4onKLzM>$Z+;sahszkETO?2LIBo8?3s7iYGe)%z{+@yio&s*8lIG};-|uvjI#6T<+pvS@ZIa23tiQ*l;qt~evB!z;CwEF1B|2OF2Ulnn{9O(hkqV}*%qQmV<h(8G1W+>aya-Pi6Gbl-AJuA!pB746Li#)DR!O@XnYE__1KYrGF*N~|@L5P&}Ayabh^#_P8-ZmgY%UoDx05;J+LPQvcDW@MTg?Y@}88I`4u3RVuQgSs%W<I%Krl(x@IX93>!ZU%w}XJ;i-tUY+(a`e>&b>|{ct{^}(rq<cM2Ns8@=2s}fk4||;5I(CObHtws<ve}k+}`8w505-ql&YQu`Kp%+ZK&;nmi>~HWiblGXv*8N<Gtag4v6Jqwyj#)TPgOMB#`s`fE_>2PkX*7^GTM{Qa_A^F$uA4{V`axUN9VEcGjMI65L}T9DMNTYoF@<i}!tff)ki?DksD)D4s_5k2kgVFJX!iB8McJRJO$@s=|@)DFz{}{x@l(=hIP1-!jcj^X2{@jV<?Xsv8*Pdp-8vlhY~QEKx0=hlL+}JnkhNaOt;W9FHA$5Q+(``H>IUz$u?N>=E~M;3UfY|90=g=&AF$xdL4CX=S1IGb5uBWuAUv-=F3yM!hq6MnTu<*H=#02tr8C6x=Nly$cnYiwh;Q_r9L9*5u;FOpL8Hi;oJcR<4UY+^J*o^z`3a2G7%R%ssVRm4?nve9?S^xofE^DKcli`|qUQk#5Mpu6%p2F5blVG<4)LmM+N3olxtDMe{?-iJ_Wx)9cPX%?{0pZ6rfkTzR$*u2|VZpr}3*Gk+{58@-uW88hSQH@-0r'
    b'pQUk4!$rAA*)8#!@p1m?qgSMNP38(W6|l+Z`M6hetV>!#I<i%hjAWpMx;V|`?5(EXOJBYAW$md|@{8q3anjR$(RW?4BtNT;`hN8ei)e&eP`s@(H1IxJszIHZZ`by5V>QG3eWiHFM7GLp+Oq#?H6oE}IryN!yWxX2t?2$})ch&0YdbZ{6bYDIHnb-^b*zf)>5kqlk6Zid=}Hki){@3PTTZjLLzZ96T#H`p-<7v7kDCb;cwodoen7S`_`W|0E6v5$*XunT?>pTUBZVlej1W{rMHFKdXIjMw&U=Oe8)to@yGn7V#uUNC@yD^VZY1nURSp)Y^M*qM5Y5~jq~nZ4{sa72t0F1_1yb^e&|h#vq?7CHTO!&%7oh~Z)I;4BaZb!%knJsfK8`gYmzA~ZN3O7R_>5aYy;e{coLZP@?9-!d%WgVPL?Y5YkIZ8%!1J>`t}QY?m5o@Y`dzDh<y&y6VIlpJhR@ZSl&>W#Vz*pq#H6u%d3RLKH?-Hg-p{Qf2BF)b^{!OAPXs-6+itm$$-PB-^83n#gm;-{TM1_P?~a%EgpY~In7c=KfcEMUc!VvsCD&3gxw=x7>2!?l)i80ADg&>yoKYbcF6#C^jO4UpodwZgkJ4Z0IS=spV$Q-wAlZ;0&xXTQEXNAG-j-iQdM>MpjQq@!vF`ak_a{%*Q<zOx+@*Rv^=@74>~?VPl1dEMW>my(V^zD;+2P~ni<&0}FX@&`_WZ(+$T^bqzRl@ROMOL%ohi;IB0#v82ZW4fY$V*MSe1feYgz#`F6FK1;ZhPrOvJ4ZwSxtr_3@`1xW<8r54;YCz{zk?HM+&*(yhrwE37*(<(lw_nvprDm)L@0N+f#*Ra3oEy509ba!6(+xjQiz^<vWl4uw-G17vFz@YCbqy}bj-=#U1^b>lPm$Db)Da<snI{-tw}S>04w%5NQKOH6}|&AmkE_fEA<R4g+{=@yqX%f3PBU8UE&XPc&?{?CRR2y6KV_b1b9;bv+@<>z)gkUy^oaS~n$yjmJus-xUX7xETn83z3tkE)}KEAV&<Se6e##6i}2c5<N8Zh`p^b$wD1<!Gfzt#S*}(y=s;WpdKhayr8kd+8Ayl_`{{sw75nuhnJ~j5Y|_YSu3q0c|14EjYWqL4ai3i<!Yv+nUtO3vWFXwSt5iM+dep<nR_Ng&|w+lqz=YtWuVj0<x<nm&a~qs>%v#fW<&qS{RdcspM?t=P(_uy#zEWk4Cb&8fP6E$yQdg*Hz-sG5fA|C?{xuf(_ZAH4UM1Ujcp9aOlyaBX`1IDvvF-U91TeTNw^>Te+}cNZxpDJ)xaSMnBB>eVBQ+###Fqw|>6OuQaZDUZ=U2kZxo~HT7-Z5-(=wY?TnzhqC)B%|1?;cWlf_m}X_zyRF4xFH*$$n5GWASqw~UV@<YbNV?T5&6gWF$GX~th2!+5klHr3V=*L@R@kadB}FA{l$JG8Z=Sj&&tH{K80>IndoEB<kxeZfA5kp9REU2tX-^{vV^(atp#?8H8kmF_k*cNV+3ulw?!o6#IyYL+HQ3!anvbiQ=-+Bk=Df?fMIzQt$hH><>lNp@xmT%DUtk>tNo1=X2lIX~*`{Ae58#dBs056L!1XkVV7^Gn8N_k#MBO>PZS`oI'
    b'uXl#!WD5OS9~K1ruP-vhE2}Y)Gc{XFc;j*=#}_5re35prT0zyLlJsl!an+tavW}_MuVN5ACu{kLLg`?B)tB_X{h8~e$<G;O1xIxK_kx*$^WRd>&j$G-KG179qiID1cRK#3z+N^mi5Ah9z}(!i+24Th(#Y=aiB46dDYlR_747AX8Pe&v$bvDtv*QHmtSU5C7Qz0was8<va=w|_?~R9%`7{kN4Ymn3r#qbI-*x?~l=;OI23YpWy?u6(@O(B5V_**tQA81`a|iD5{=dN7gQfnmWx<O$HkBapaklhUh6N_}4EN4rsfQ>OnixWpC-;YdS}pyreYsPAA1E;2)u&QvAG|gs*tm_miWZZc=8wX8-X|5C@wp#<<=Txix<z#QtYtaYO>4IqXkQ>-nAnEW8%BeJrY3@?jlOy-^fb?hQrV0B&N7GIL+^<5p=GMqkKOqipB*a;{RRE^0pu?$-oM!=CB@KoDE0Ipo*}Ksn*5(KR$~=tvoCD1Cj2N3_RoPO_orLrQMv8#b@ADk!PxVNP3lYDd0N=VzD%r=6xftu^%gMA7HA0XlKk5mZHcs-Olxy-DD-J>dF^(6pA4Hb^0&5~iksh$kDn4I(~RYrK4m=#!_^gW4Ie;g0F>I^tNPY>YN#o+JIN$T!?8&nEMZMl?E(Y+&miFtj<1f1DlAV%-ex@V^jzHG>v8SiF@3U=a?cHteA?H~n)ah&OO7`ZIJmAbWn4hW8%d088})ni{rl4#K2sZWe>gs7!o;h{K4~KSemD9XW7JvC)HAR{&%S?rem(o#8PmxTE#HUv-rd8=n0~>^bzw<XJ?i+$sM1ndHce{x@z=*MJ$<3=W)Il1IgOQq6Hcz!rjrb(>UrCF#vYq0)_(NmZW(*g+0CHx0ZTOy<L<}V>^b%4x1xpZn>1+4iJJQ!?>DPk(^oM#m&o|`WO}{Wii7K;7PIJlQ{P7SKR=JYA2^BiFXF^bpz+z8GTMGmhZDVRD6KZ?ey;$RcDwEbM(cjz*yKmjb9&a$c^{h?G|-z6#+GZC*me#MB5DUeR&Wh|KCH3^Kfcb_EY1$sSJ|t!hXa>!_+HvMv#C9#F90WV(&eZ*$GxE%-jCeQ{e4&OM7n9>y39piq<^F5Y+jpcQ71N|P5K<%)xV7TYlfMm7k%#A<guix=dV6KUOs*`e|jj5z1984aZwWQkB>=mHi%49S}WPPiH1MOg_1T7U6b8yu#{oWTm1h@Oc?MBzeDws?9HOE-n=~Fnlt1F=7M+ksp)k;dAsxH<S|%jeFcU^>y=nxJ^4O=*}l|o+fb&cM8yz(c?D_@5R`7~1QRZlLHW+O2f_pM5<F2yk9sfT9hrAVr$1D$U_E)?GwIHz#AW-+*7|;thFsM9TASJv;izYMDlX$YHsnyx6G+-zJux~(qpbF%h=OWOxT4+5=TDLf*7UD#KBB|f(r8w5%?F_mOdGf8+`Ky1)j<cIp50sJri$NB(Ss)Ji1mA%efCy}iHY>4#0!gS&l0K46|B^-7GRvK>Y|g-XglN~k@I6!>D>==3USDJ6;*z}Pm*vfEQXx&v#@b0RULEIIR2A&v3iDP4dALx&_)C-<O`6v2$$aBI@8V`tm_7ksIB8vAe1HSTozdu^jKmP0sx<54lM%M'
    b'^@W85vj=VP)hk@5SRUYxVVupky?EbQsUjBluJEbaDzKTu94YS%-68ies3D@oJFia~BXNR*iHvMk!W;-*Ozj!ElCGDtaBr{E2Q~zR5c7)Z4Gnz-F*+vmog(fgUkI3yTFcs`L1Lz?wMOr8Z$ngyI~!=Z>qOb;@=I*PR2{Tx_|=W;5>%#l&o`7E?BKR0(aW*e0=-chec37X=5>VTuTl1U$aw%jnXGRF-W)G{r81OR3}=ZjMGQa|v2H%E9k|-O+O=NWAd@KBBTN`J+iA34L*F<Y_w0ycu2ol}-%UPIPw|S-U3q9mmM+$r);A+dETpeQUN(egyheP}H=jNHcoMNAyP^;y(=PtySnMZOm04qNW)`4h*pT=-)uBSH;%=+;(}^<g9t-%&y@PB&T>~>WW0molYMrhsRx(;|$H=Kd;~F`Lc4u87c@ECL%G6cFi6!$$5LjL8wm+?Nmlt10k5wCHpLF!$FM;Pg#d-{<e`X#%@8gx3^j7<@X8foqK(#+qFWfW765^=Dmi27Tf^r<9L(^iqFkj)D%eo2)BsFh4%w>$vQ7W&#$v1gfE~!KAWvm??-^w2jn(l9LURiy{U%6wY(zM0pO_M`VP{KdGOujxo`l50h&%1B?_-$KbfVSuFYR&5eP3(0nx)?4`dn2)3i$NJDMepUh&gRA8LRmZTm0UP%!2VZPGc!lcz%9`e*_%=H?e=QpYUii~`)E<K8*5--eKF}02$!C*-44|ghBcmZA15IbcEQZa!YY!x<ra%_lc!!FLR5R3f>%pJl#)>*=CE!#V-oJIq2<>PC2iFiZ%vyy_rbpley>Nt_C{@Ry@ZU)(Gnw}p7SG83r?buG)zNJuAJS87?D~bHe^{IuB)k@9xW)i7DZ~JZ(PAaSZ|Z$Lhe&{3h5$cEbVNkTH5kzXS^l(Q`i*d@!<-*i5$nuQw82az8J0NYfqIaXqK7Y!JM*D*~uT24W0A4<wzN#<&iO~Wh0=YrmM^|t;ER+Ph#<MS8(nwu_N*fhs1W*Eey^LE4s$AbQ-xz-q~VaNqi(UHXzP>#;zyc*Ei{zC7w4Mdy$1D#3E@YrMTf%y7S9>kkq(&R&z^ufwhLoqVIDxmhlCw)eJYyje9k3L(1xVrsDT$SnQ9^-Ew`uWMb#;#<bY`^q+&iuFqVZt9j7gi5E0sA{eG6WqKNu#+O!AGe$U>@GsMB1K-r^MtLtMnQ(V8_HuuO<v+i*BoUMf(Gx#dz3V&A^Qzsl=YeFtT!Ejb=^%IPrFeD2<AQPOUx?IAbX8(qC?{1i;MlY8iUh+2tdrj#GuF<=W0N}4{tI=vT=f|Cj9bv2<T>6U>eA8gnvBeLGvpmdb#-*pUk&H#ZOSBClooz*L2{iYnKPfU`<<=u+Os9rCHnqt<ha(0d(_{bE8!+`%nJ%|HTL_L_CH?gXMKx(gA=iKu)6vVbt9(g#$wTi%%SUjbCvode#wEeW=9xYtQ|~-OCz9Z9nDm+nx~z**#-NmxS5NTOnpC)&wkGM0w|I5O{%()^bqB~v%n(PfgUI)&wpc+qggS;Pw#X^hE=yJ3sV%eG$C9(&8&R%4&I$yz0&<u?a;DvG7a0*?=<5nvZ*m?j%@a>p+;<K@{T{!YW*F1F9TVaOeLy9WXPG2'
    b'H`Y=SAnRLbx+Zndyr{~#h64Sm%V&=JWp9s98Cf%G>rKG*WAIH4UPCuOeNZjjr`;mm*JR3<%UV>YOkJp#c%s2;3}1exOL0k1pT68vDj2B{VnROK7$T7y{rx9Ct?Lcan04m@SlbdtpLvJWdvn@2EY9hSbF>USh@f<HK*^&9Z-0RRy!YjjPGE}^?QpO@zzP#wt5;tQl@@OHUvC%N)o|l@>f`G@yrTq~yXj<TBDXaR>#9omJqwOOcbdV1VT6f&$|ZdaH=H*Cpw!9Qvcjzb@(2)e`FT;~CFr++`3jgTPI9@`lQipEeX+gA++Q}Wd)lq4VU0<tthJh(YfDpYO4L%UwxzXbG}UFc);6@Uj8;~gZBj|LEw-_&RTOC>2F9X`RyMO*qN{B)Yb9nfCNo)EDI$tVVw)(jsYueyZIsE07D_cGgvy$dXcF4nBFJr+W=2xjlFCekW?D#@WZ1E0CQQYMjbfBiDm4X7O%01_tq}xFwj?Pd3~EbC+YPl7V`zp_(lTnJEEP$uB`G9kMM;uu$Vo&}S~QA77}Ux&7}2dIlO<w7vTUS{A#F;u)f8--YEW7=nU$m|O<M#^sVI|bDKe5`veZ*+OxdZmG_|r+TT^P&e+{j-8m!i>QmWLOStPcLYON~Pt2L&pZ^GKOeXUxhUZjJKAT{v`M8F>~?7=KaOZkEJ6%(y;uCUixtD@K0YwI@J`fsw{eke;OjLjyAq9mjcfigBqi6SJ_kZ3Uxk&H~Fk_3zh#xbFyKushOltfL4lA<jk8z$0ek+6}r17m1Rlo3T^MXVIlVJt}zY9gW{FhPq_TA7Sk*orNTn3Be2Nkx<*gfz^|(k&*=*=u)N-n`d5?X}@=Esd)3-@t?rQ3Mbs(#&B$B!&Y6e*5pMaf9pV7kat&l7^karnaf#8t3I#5-*QQ>SJ@=y=#spzMQT0H*wx~$ZZycz6MmL)vgx2%UtH#+^uV}tE=1-YREZ6P>Curl*feO!Q1o|M~X9^$}b1DAw(R$6Fd)~!;+^6O<=%%*ep`ETGciAjo4VJS(nE0X5Llx-U)S@FEc1YLk}}EUSQo@uoO^&y!1=03dpTE9p84?mn=9eP8+qw6$HHXduw)t;Jke}3VO#6K{!&tuoyzzVe3LGi%`2^$!{$LHsIKv+-w_MvdOFJ%)z-Z9o%M9^Wmu4V28imZVb;#2u;x7d4i|c>_bA>hUk<>(uI^6eE2!XEWkEyh@;hjszBBB$$j+0nfKfBs57DUh4v;Gizd*RHvA`I6ftQU^T<h*g`wUlX1rnVG9aGYTDVxU_LH%D7|91!YTFAmaBl~66gSXHt_(hXb0FVZBEzk*m^5ALz0N}5ym?*eM04gVhQV_M&v3>^H?X)MrFz2c-iA@dg=mo4RaP{N;aC{fNRT*!5g|-VziH@S3ZRE*sGXO!%i%dE3Z!w1V++%iN=ERLnXRkA42|nRX^f!emeXWgux@Jbtp?z}ZIzFNPL#FD(&B2A7ILW!B&brYWOt3h&;oE@oo<1r0`39`!3%Fy`ue;g@8UwK{&28oqTG=M2w-qfph8t#bI@9XcRkNc-650S+rxsE6JoACaUi5-?zA1aU<8L-#GtyTRi)ccB4E@*XKjaMNn-i%Ym#s)%j=9M-05Ev'
    b'i??7?GVS#8z2RskEeq{(xW#U8ic!F3bw1ad3c-7C(CDga_U)OeiJ(3awM#E5Q*CrcLqYd=%OYLjmA6XPB4E3rtB!ddxrR#RJGX2*yQD}a@2_<yM)2IB#}sVt@VcWaT8es6cKT*7eEPoZq0#NUQ3pXUu03-G>>Kpadq)7-j2RA0?C}|b*^pYjwk+80oLHSVomP!CIZ>&YcbARfy>C@H5LAmiB$D|y4Wu@h2mmb2XP%iG?UQrpsIO~$-!+8vFI^qRh&<h8pnP+6-etR**@bp)ROV*Mq9d42<C~&Pf^5EtAqH!;*zW6Ov@VUBySwZkc0x0+EX)$Q1j4Qq%MfN(<(#y{y_bk9<pj-jmt!nm-e?$tzVMcJSmC{As`D2NR5~eFbv8Zg%+s;%WjxqSRjYff;InYnUB+GCG>UK<OE&tLWZZ*hsX@e=Jb5ja#aU;ox3`XWo#~>~Y|BxqhFaac?_ReC6I>*^4xFgx2AXXk+2c!E)b9^O=(?)#!SF+1&lGb%znp^6;;D_dW_&-<Pcn+Ib?xPTxBBbTs}7!+$`sD-MbVtMGUCO;D+Y+V?n?H=N4s#{UrFrgb56eO?1NE?Eq!?_S(byi;M*@vW<T!$KhI30VB1S3GL0K!V<1UHky(`_Wr2!~ghb3r*(DPe5~SM(0~p#!s|S6Z@*+<9S9Ji(!y*OhyITnS9ZbGDI`<G@UXfuW2Il(*aR*5Tlr9BXq*gq*DLar_&`e1ob=AXfuR#&iiwz9s*~EJ_=F6#k8g+8=jjq+NCcfOwi<Xc#lf4;^;pi()T_L986`|$>xVvGy<fTz;`)6lz#-pLt#G;RG^=nsw^1STCE@;gx^V1;=?p?Kl10h#Yo2nKo1RU`8)vrEUriSl*9}y-T^*izP*aoV^7?(KRbV&Na6kluq3qHZ4nw>Rs7GbZiS57b4cHHpbY>?Toz}R?55KjBP_m#xnT8GyL6T020dXYOYx7v-B@-KH=n_LVuS-o^&s#<wn0)i0%fzS{L9R`Ny!&sM+_)W*6?K&M(s_KJ|RxEebIA0dbvjywyh7P;uAymj?k5{h_E!EYmY%$+$)5Y4luGDgN9D;dIQMlb^f=L>vTH5S)lTB&8&Wi_ByuH0$v?MWZdUH8lVtKO|)SA6FZq^hlNR*TyO6O3~$$cT=Eg?aJ5OWPNa8P1{BVKk-x9j6Aa{KClfmgUBJec`o+PTB7?a1t5Uk%%P_iB|YM;l|iuEW^4xXt0-O;zP<o7KIBvyF$=H=t|FuXkXzvL4b#^s&cChwB~R9sb1iuDM^e9-==TN@y+Jt&;FnfYG^--pm^33)|qk4|IEL{e9p(KmG4kzwN7E?X_$E+O_|Sxgwk>NC9w)TL1'
))
FIVE = (0, 218, ([(5500, 7977617), (-2000, 6959537)], 0, [388492, 388495, 389776, 388495], [(1250, 8)]), (0, 327, (1, 122, (0, 272, ([(5750, 8211621), (-2500, 2772852), (-2250, 5332521)], 0, [331916, 331908, 331908, 332523], []), ([(6250, 7868617), (2250, 15936), (2000, 5468), (-7000, 2057863), (-3000, 1504828), (-2750, 4876819)], 0, [248115, 248115, 248115, 244470], [])), (0, 272, ([(5750, 2089649), (5500, 5980760), (2000, 3418)], 0, [378501, 395234, 373419, 375561], [(1750, 92020), (2000, 65665)]), (1, 183, (0, 299, ([(6000, 8227913), (2250, 20555), (2000, 17920), (-6250, 641829), (-2750, 4550462)], 0, [291244, 297961, 289431, 287213], [(2000, 60292)]), ([(6500, 3215077), (6250, 4594389), (2250, 21707), (-7000, 2430998), (-3000, 5286701)], 0, [234256, 237114, 233644, 227654], [(2000, 7965), (2300, 15949)])), ([(6250, 574963), (6000, 7775686), (2750, 36503), (2500, 46269)], 63393, [308037, 344594, 291276, 289665], [(2300, 198236)])))), (1, 122, (0, 381, ([(6750, 4955217), (6500, 1815673), (2500, 1723), (2250, 15261), (-7750, 4632423), (-3000, 4361056)], 0, [184417, 184416, 184416, 175021], []), ([(7750, 5355782), (2750, 6574), (2500, 5549), (-8000, 8060968), (-3750, 255859), (-3500, 1293334)], 0, [86772, 86771, 86771, 64124], [])), (0, 381, (1, 183, ([(6750, 5191853), (6500, 1486880), (2500, 506), (2250, 14313), (-7750, 4875123), (-3000, 3642136)], 0, [184404, 186323, 184057, 174102], [(2300, 15484)]), ([(6750, 1980816), (6500, 4544460), (2750, 41303), (2500, 20035), (-8000, 4591142)], 24692, [208878, 228650, 200163, 190773], [(2300, 112366)])), ([(7750, 5482070), (2750, 3034), (2500, 1559), (-8000, 7813455), (-3750, 1736439), (-3500, 87134)], 0, [83103, 83792, 83095, 59664], [(2300, 3307), (2600, 1801)])))))
LATE = unpack_rows((
    b'LRx4!F+o`-Q(5}sj|2de4%z^G000Jm-~b9>cV7G3Ov~1_QudL}v(fQvpa1|BK)zkEzI>B!PkbZ*y0Fjy0002&dh>m&Oxo$+F7fS;UV8ewX0pDy9MxufwcEY9cy)ZY*Vdw5_WRg(ZtXYU19H7u#>w`5+8bw09*)`G%%>~>?;meFzWMd``rrYkgKg>GA2%uV7RITpl>6u3dWgP&zMkQp%2tnVb5^#Mdpom}z3%tGZ+H*B_~D9`Cv3Y>wC}51d+!6+PL7Xk4Kxy$Kn~a)<mbKU9wjTSrjk=;gpNL5qwB}XPgwyIwloZj*ga9zHpJMi*wE`u9oQ5F9{2;u1;?Ji>qkN><!;%v^{wx=`tkQ}-+1?L8S(b$>lb$WxDb@k1d>!3B{XOxl>iA$LK0K}B=t!pKu`dMA~ZruMhOTZB&alhJ_x9P)dhZkkKfg`L%ce3JM1uw1g*V4@AzivHt=EoGicC2AxjcbAtX^qxb;M0wZR&qq<~A7Nm?<L#AHPDT8N0&MAmB)t>ef$klEQdG)JQ(k<apUbgUwzHO6t6(=kE1!$i6xB;>mzR>A|_;=0}xItV<|jTDCD+=fn|f?_%$(dBWrQ%zv1k;p}MK#7GSMuc-+1XUHFh!}$e2t-j8<-``Vk}V_{+Bc9zI%vjWacQ!dnUc<4nt7P@^@hl;_2{nXvom4r-5`ExS?r}x-CWNj2*$U{I8UCS%o$l@I<Z%_3uM_^a2wU?C#F=7ImW1*Q{~QO4=B6LR-8#Md6630k4DHK#|EzOj*Rl{2Z6k!Eg1=H8&0Cbm)lB)sHx}4MqudGX^dp0H=Cv#xOUf#r#O*Bo_fY&FC^t^AB1SfbtI|~W+KUA6|%&8V-)1(S1@-cp9n)K)u^H{>+m@9CNM_trIp>DaHrnUjI+%#xvmi%Ra`fRv&P_!zd|7>Tlb4^z8!V(qdin;`&@92Ygn%tbA-CQJy;vl9#++wJrI>Sm8ffxRx6|0jkInxZJOJ84Z)ao>Z>_{Ua-!3MB7Mr9OI6RB1MT0sh^`?3`FaaO^_i66;%y0B5*1g`m#pnbh*|$IwY(0Y{_PxGdEfIOy-lS3ySxz#!=MIf-FRq?Z*ya%GDW(?LjxDxx^Y}@@^&Mbj`{1=rc(;a%rv8g97|{$fb0aV=*Be+BdT~HmXtKG}NAKWSclA?yk9uM~QbN!xDxn#HXrrdWV)>+vBAkXp6JC$44C7-P}z9!7Y3@(QQQL!))t#OL%(|_lBm;w!5)-W<1!&D}~teP0C@bjVe%<E>VIy4x>~*7YITWS}gXK(pYlAi4fEXUcyl~Zg<?ik6c{g0+YgM%o&Bq$aBRn8hP)ZUW0Iv4iM7lveq@@kRVwW_c?RJ4R@9pWMRS>QVEEP7fy!#kgJtZ2H5~(OBhCZsMa>5J5Zs+v@^!6G?Zz>5D93|fbAYMg^ai)3N(Q`<I-d>$~B%W^5?5g?X-ToUESA1MV)r(TrQP&b12`{Z9S)z{ZC8NTt1ph&t2C8U7GIga;}>CSEcV=6vn|ih*|0DI`ZblAmEt615jpUXADgfqR1$)z{xO&A=IGpH>4LW=8E+<o?6`4i*u*3b=Rl8)p~hb(%Z9K#)AkrJ0oVz#zrDxP&64fVP|beB<9gkAWSE9'
    b'-Pd8U$~HPz*L7pf-P-A5OO@HRw)K427Fe-TM4Kd1QKwqGLiu)EocdS1<E0ifGTXbfS9fEs?arDy>2}7tT{m}K5{e@p?jz1bW2Mr?^)EM>O_DK5w@Z{3Ij$s-%w{Cz)F~O=xJ;|*tIN|-Ou60FaV~dVxo<g1OnU3rx{Q_AbxK8g>!7u?nMf_l?(URpmWB0o?df*sJGu)I6&6jBM|INDj7_<Abh=p5k*n!)z5Be2B%1Q>x*;gjE%e@0_g3Z6E0DXiyLRU3sNR+3ykRC}?#XhJNZLuH?(43Lmn)$~Uasj3(2`!4Ogp-4*12<)uFXcIzsp-{a`i0fb-G-xbhWu>@qUu~@0jJ%>2${C-Ig`k*{)o-HOk#LGrCCKLb~q7&2`n<i)*JhD~XQNTHAA`uI}3DZtjpPCoK?n)-Oc$5fwmuEm|<fUEWsZdR8;K6LiRIM@xob?1o(iVl+FlF`hxJFbuM9JvGf+cP`P*%DG(C(&jNmj&w@BEz@sJlU?1<Jgd!b%DoHC7||88yNRxq8cnTVWy*`or?1kYpKlfOS1l&S#kWm%MWVfXtI~kkE4#MgT?nqe!Go%eXve!mQ|XvpV-jR!g~Aw3bkLDWMNR<0sG-MpI%<X?TcN5F68cDmNmcY@5mOV2uyEzVY4$ZcZPY(RK|k5iqr?1Y!}$4z|JCXJuFUB|he%zWBs<Kzl4#b4@e7iKA$-sxDpZ(&NA@$JVSvezrtCGNK?;g7;rFfX58#N8pVxgGAMIfg{tbpGpr;R^(WgYj8Vtg~(eBM=76ypY8g8bn!2Xdz55!>x5DXF;00b}Nr~ErD2n)P4!~UNX9y7CA%^dzTv?zju!!uRcd$J>kBN@6(EuJ89Fo^cx6K8~PB;=QycdzfeD(PbiIN9`98)du~t?7)MzA#Xw_1{@fdT!<4XHiVvHaso7ap^@KFEKilrvsv?MNQ5tJTpk~?OEeTO3r%R*{pwWJ<h=pxLqPPx!)j{Q_3x{*23I^t*A<6$fcOK%DnlR>2-PC<q~af@1*LoXC|hM>|GLQ#%y!Q+w3Q1vMWuu>+buqA0zS@n@u**fd>QUG=#wc?>kj=4fsq!&dDUdouprmu_MRv4VMS~cg5NK93<i(sEyb2FpO1AP>&f|1iA_n<v}pzidCk>9-r>B`o_`+7)Z~YZC+(bpg<us?-EHuJiZjNMG+B%_Lx+EMjG^oW)Yd7!xI3v($>inC8XOJk&10dnj<DsizcB-EK_FGV@XW1NobQ1BvNTAB8X#V2HRT)|11AV5hMZ-5M%&`6c=JDAE0081U*Rzkc6P1n;IgBqGr-o5eZu*MXWZoQrVizRf@%|TG}m|s!3WyDJrCeYi6;vVT&SESqNnbrexVMN)sV-nG~5ylO>vLlp<_qiLe?nW;8J*kwGTB?9&Y_izpX2NtAWmnrS!tcCKc4?#UVdlXirQo2F|f{nutDO(aQ%Bq#eEl4!n`U7E%2H~p;Af5yu}=yqON1xOHtV44!uPK1oeqS2IZ45*;yWX$VEo$T3r9l<>`<;XOt@)OE|)-Q#{S8Vu4kY8I8^Kxta>#-@Bv-IM{U(Bu&Z!Oalm?nf{03@(RGe#*AeRo-?wGkOMWs=)Tt7MZ;uJF<d?*Vc7=7iHT'
    b'MKx5!m8LQi2*gc>B_d4U+~y>bP@5V|NAm3v7}iMI2^7;tOeE3~ES9p9DI+Dlb=9LZnPyW<Wj1Ui%Iiw$NlKX387`{sV=`A;t;S8%=qw=_8tb~FGd8x}w(ZDGnu{Q=wcU&}B*dkFNib3=qM5WpWJXBJ6Ew*Yu@N&Q4AhF63{oXDW)jL!nAsCVn`D~>B&Nc|q9SM^GZIM>ffFT+l4Y?bV<>{DB9cl*Hflp<B$`T%mc~Rer70^S!XQnA$tKznrfHKT(M*iei3yC*OEF{&nq<W-Gfdb`f+;A$ETUqvNg@eKNhy+IO(_zTlSGn?$$}w3$uvf6QjILhn39yV!qJ(fEMPWCN`H4<QL|~8sF_TXH71fql!#2ovW&@u$jU;5Ff=rhqBCOHHrWV@Q#8^@voj>vQY9$FY|%<k7>OonBE-@r(UpozNhxJwX$liEnlX@(DNIpBATr4@l9zvdUM5K;F%v3m$zZ=Lkklgn+oUpJmQ2WEV-zWWy|1aDBr;?(5>aq=c>CgBiZ>pWGRWA;B*6Ah2}1-_J#=z#h{7?hgJywn;Pr+iVT+7Gffx}o#(;MkjTsnH#@P)K4Gcweb6Qvkz_Se)!I)_VA_$0J+Xf>LmZ%~kDQWKqqm`|Dw<Ba=#x+Q_6dW565wW&2f;=Ik-teHyX$*aW;V*J1%!GxIX>q+1qk~;~+p+MGHtMYIV@56<qQ;|2a$QNtXkzk%kkb+bjwUq|vO>8Gx6xp<!<)*;CLu=DP}fHyRwLT`rJ7CIC7~iwR)?}%G|g9*Qg~8UvLSNsub7uJ6x>}C$j(%HXo<C4N~)le(^-RQQazmI;i2B{2De2jF<i^oX9hEYhl{S#CLxs3rNYZ<3P^}i(u!s6v~v_NVhSDG8yG@$ki!CsEKyTR42*b&G?9uamnPZ0UVK`dIkD`?q?{vUdN6wr1-EU`CDyxEG<37Rm@@~gjP>oyjVgz!Es!B%t%F6I7|vNuO?xs{vm{D{l1a4M0q*S>@r;&G8ev_nF>S!%uFWS_=X2z~9vn1qmMfk{hPyDqjI*#@XvQnPPF)?{q_}RJHc0@9?CC<{V`ZU@v5<#%OJvA0u)4&NLOF5@5fgIOld*4Imsw~PB20m6_4K}NGR+oBB%+KON?BrAu}v(JG^VfAjEGyLmduf5mWFK^vjYw`xMnOywnY1Cqs{lX&VyFUsFH`=aKjccj75kY8Lf~PL@_~Nu9qHjlQc#9W^xe03~BVfSo5%`&@0=fwGcuTB#}Z8fl*9mNtFvbW>i5Wp`pQ#(on6hX_R<mO!dQqEs-$H??wfp!oqTn)zFHEhZlzqWg(5taE;i;kVM3U-KddlmnE(UjE+-6u?Te2O;C$h2MbN*kwPOaSOCz)O-7_j)*{mxm6uHv7sR!?Z(UuzFPD`EcT?8h>LHD$Aq*<2f*~`eXpTZI^F7m@Eti`NVrd>G`t-d$93#?b>W>+kMU_obpGh9IHvNr1ThQTXh=AAX73oQLNS8(ttnRY8X3@_?AsE2|EaM~=9<*IaW6>-;@$-(@!#%gmXQPc&u7?c}?%Y|_)U6vrbB!#3TX1G`zj);wJA+HH%^WEnZr>g(%T!+AJN3X-G9<QxiLt?GB20}r&PQ)TejT^eTvL#Snc=f('
    b'n33OMHu3fl5-M(RbGmU-J&DqVZHZxR!xvRkeWZ>pXzQy+n`G(7a&q%$o^MwgL&l=}XAF_3%9e6pD#~1Ox3?|ZTZSlZ!%g3AMOUMFYiElf`fnRq+t@70(-%xL9(caG=X_el%{}cL=Q>qI)npkt98_W1BJlXOEjQX)$BVeqvPm?Ok8QbP?V?Y0-IT_niK&~YpHAD(>E)(HmePXy@vPb<KHe2h7glxEMh>}an|+dIK4Tn<IK1-H+ZH3%%JF9KAwZ0f!a*Wdq@tlHN)z8r9($d_$ijm2PgIzC^G-PqSm3c~WOBOOVh2ppSp~e)1=M6R$e%FKP8w$zQhpRL(>f%1n0jwcGCw!X;f?!@+}|B>OG%QA>vHJ9h>;sONa3j#ikV*ZjR_N$-?B8WEZHhYwm3?mX2jyOr>?uio3<Cc?aDfB*P^{;%?>2fV_Q@1OJ4}5?$}X<^PM(EnN4I7y^}oHcLl2`>ocCFvkfB)Fy*uyqBwzysbZE_NnPB9dh57H9zSOELeZzq?@FV(PC60YF<Q1Wa&gVU+4-XOG{Q*`fpa8W+x8izdrV3U-B!GKP+~Ncvi0=dGWTAE*93~zKq4rs&MRgz<>x$#$-TaE*S3#rr>0bSC9ToeF5JDMX7%q#iK?t0OV?S(Q9GudWZs%xEx9{h7Apu`?e_+<wKEG^P4O^jXLoinpnf`KiB}%-E>=$(Ds#kYZ!^Xn)rIQmq~^U!ccxi=>)%l@GD0+wt%HtidF<(ltg7NTa*S(&qUeK5=Ny-BOT$v(<482ue3<=b4;y6fiAOcDX7Q(YQF?64k9h*Y;qo~()R!QHHf?z5#@`)q_NHP<9S(B(B^c@?o2$Dcn$EvzYm04+&k7oJl(3n|Oh8e#daF4?Y(j(Oz`?IHkVXJegju}EN7znEPgtDKEg<mg711xSV|p=CeOxlto#5}r$<+FndA`PaHfN_8GHkNycAMhI#Z_?~W%{9cMIFb7OEAT8#QCwh?6bxB+dI=+yT;(Wxg_3u+(XFvUQV`jZ$}XVJ%^6<ZgTo-l}8Fr5n_Dd*%#){AK*yD4ulA1bFg3KlwG(Pd~fYPNmEcupMEFVr4(`TG-Z8fHx&9@868FO!S<V@hnJ}PaeRJZxcD)CFZYkd5>&+)AWf-<1OOB)ERrO5fNZ%Re;sBS=b&H?%sALV<6M+MCVoZKe$x!9AGnTqgRZ=ev`HkOXx{xi%*gajh%&HGq?oxS&M#iKiRUuvQ*w3Jb>8*YvRT(I>2|cbIf+J$_=u_X?o;1Sd->9Rx;cPh5hnebbumc$=z@@9H8;KVlY@@WJs6r%_-52TKM@B>5m|JRjTA94fe#;LwHzi3LmwYpKD#b&tK-)xg-)^#Bqc*<@5H!1%=3#wLZ6Z<wAo@}Q4o%4^6*dfpA_od5uC{MmO3&q=ygRI%>DU+LdY^8P-tE)13n-{_<^S_o8)0O#E38F7$86+G+<%^#MwO?hFy$j*9FZYV>GiV7xZ5=n@go1NcbOOrm%b1XvQ{vAc^`1%q)8<P*~E&PLT1iF_E`l42d0T*kRH!N5xtcSGC+ygkK0t=H&O|(O&>56H1^!I?T!XfwSSylLA{`LE!}m#Ek2Kj2)35Gd`*jV;RVa+kU0<6r1{L<Xgt)'
    b'Zf<qgQbi`vfx-vsig3a{9bwCm*mFWe9gII$H*mHig+U9a2^byG&O2yM{-p(mxA)9{eb~u=zB|d;j{BaHUB&t0FHlEur<!xNO{%M08RHI^3HWf~1SZC^irvJG{Cw#a{(qYM(GJFZeM03$MOjLjY`F|{(Hd0Nk|O&?QGRHRwlq7sRYV8x%k!h3Iy4R(pPDP;B^p#r@9bRF!=+fd^`m}*KMgJ9TxxiTr9g^#FMgTqc6>TC@}TM*nS|)z;DhgmR8ZMcqM@!%b#(n9JbLM6tgEXe`Aq4YbeY-YkDr)$lu(;K%kU}k4aW@ggIWk5Y>OzQ6eb!I736T%;6BO7)CV|YqBg~t0YM)4N=jT*=H}o6SOD5j<L+|>gIn>Z@7z1#6;lLD8G%RNH=|~*7LCW)Fr5$?4{~$AhLG+9k{p^`(etAU2}~R;WH&p9gv|avKC?~{(FdRD?j)bxFIv9GJR9a^Xn2AmAV~;FN=chVl1yUKRr715u2&5eCNye7YT8suGHED{1`@e;6Cw*%GD#yQHbJOKsSufDph>3g?L-)<HbSOgLc=k$EBxBp`V#}K^S2_Fk7NQ%T<IyX<a4eY8E1AHlBv#Ns+vCh`Ft;jMtnGFr0+1I3ua()=#5Hqy`F4(h9Nz(g^U<G+W2#Rk-VDm#_*UXM-8boMy;@T43vD~b;D;-?W0Z|^kbr0D_qgCSYDDO*fEWb(@MB~e@qR2gv`c+%*1)|&0k^diU_{jBBJXvXWxF&%olkQv7vLPj><i&I{ur-N)Wktdn(J8`zyIxwu8My?;ijNrefg(fJPpKDnswt$%X-NASN*yOFpyg#ORtb##(yBaise@v>Az(UPi4JNl9Gv`}EI;M(48V%xL>3wxhmgh@glm^8qk<(dM-vZd&{1FT_xT<Q9xWrg1Rn)D!Oe*=^wjCTg;M!W3A@Hnob6dYeBpMuySZ6FCX#s>WRd$fHf%gK4m19?v>qrR{tirXO*K&y8NQAeMq1N5+8`dSqh6Hzqz`JFtXB9!2AA(MEkZCL1N#_<|}*=}4x;%p8@7h!;MB$4AC4L>e%!pqJxdA8^mQBT@j>4S=<yijPuyK~YhDv-NSzaalJDR?s)#{wci?NQ^|GGD+#Q6d=)ew+y%tgb27CMV83l8}lYX3JcPp{NGKR9oc=S@#cm3WL18YS+ND=TpG_CMl;MN+{}ukgNqe?1a<uqLiu}El?r)UX${CJy3LH?fHx8vqDUaJp!tq*qFtRdWN%-_;PI?$0Z!D2LzPBvTNp!u37rWy#8~h&q$9<2SH0un_g|+G?4=b?S~-$=lfAb5Urrt+_fH$@EXShw0QrJngfx!P4@2=rF#Yajs{J-dB?ZHYoI=y>mN;J!_=V>jOv*DT;9;4&8xct_7Nx!se>r9^u841tIpfi#8qZtvCu$A_@s=-yZJjXFs>xqL>GemwZ1Y$mj@#|5nJRla1yN-hd4tQ@;twV`L5BD{Of8!&z-wz!M~xz_g<BAc^E99ZWV$*H2n;?e(6lb&voJE5Jx!V(-@+M<`S%yZneoMVuA92>GfkfyW5J&TH2v`};(MEZ@Hxcvw^mlJa?9!@y-$P7npSk=#5oyvXTC`<y?l1NCP|2@po%GCpD-3I{1wCyH}9k3'
    b'kDee?_<|D@N{_@u`)SH3PDCo<ny~QxMjRtf9@6pe0r{DP4e|jWAd<`=gXcb@(ky}O#o`LM**j((eIt3*``NsuKy<34K?T7rRSkiGj3tIGV_{&%VT8}YJb{nG55Y3w2OLoO`a48f@zjDG*x=b{Fh_hoo#C=7vm}Zw%ZpY|t>G0Zyd(>Sh^BXhN2FXT53c=Ud}BYW@sJsMb0=)raMwDbi_=aSF|tgeDz%VrW)(7_8|TYWUBi)d&~qa58(bR?fM)c3-)@iIve;%4B*-9h=~=@R&2W4}^^j`VeqXQdAFns*FOe>zJ@3XJl1U~s2?IH2rFU_wb@6q9@kB}FrY;9mG$1V=Bjaz3g1dZ%laaHsWXx|pdUav7Zpo)lhC{ef@%bb)#54Gxw{d*SXG--W@?zY&73qiZGZkc3J%#=)d!EmKA2;Kko#&W#Zd2*{a$gbyRZtX!L=%iT`%ihFO!?>HJm)eu(TT0(^DTBEwT)2>-Ln6osNH8WSqEol&}@i<YH}pn?4l?rgKI2!H$2QS;f6p0VE~R;5_<_Gh#;q^F;UKNoik;Sf`2)$V`gV8xz~(oD`4SBk}YB=L>l5dpv)lYD;*-{J|Ahj(&9347>SpUL?J69w3==-aw0rwb>2N~iXvjRbfS*-czg2r0Aj&}49tcZ49#PqAd$tzedFi8vB&w?`$*lki#%Dd;yh18R|vvQ$M(2aSX+}O`YWG{$W(j8Rvz|L5-51z3Zj-zgnOFi;pvJqpm7nGl|-yZw@E~L#qL+vdiV}6OXe4RZO3ip;l1)UIO&a1@}4CXQAszVn3$b2GrwNNS;wqp^kLo&3q`~cDiA9jB_Ql%L^4>m#hY%%%uGU*F`BjASgH**hE%kRVGxq2-igTTuGu9d{QesHUrnCvFOH-+*)oP9CP+-W5@fhK$+6lP>@Ji|r(treh?X&oh+~j0s*!G3;c_xYta6=@iYhKqaoEdhG?8qkI6=x+9b2eEP!N!^3=oCpGp?Ua*Sft_y*J&})6>7(3Ll_i0Er*Kk`9DaHXfVr9tF-(@82sv{p2DmRggsfW3DLs;m=!#o7VXz3BJcSDzuu@=Vwg)*^yb{$Hy}1ZjZ3@9U31Yp579}R->C07xzD?<1dS^`SbH9CZ#sGoOfx?`2H9_1qf5)hxQGx84Va`$`kj-7O#I&H_+W!p4k-1WAO4n0TB?g=KnY}P%~J*Uo!+ooDYxL-5wD91tWiG_9%A`*2A+%5SbxG(msRkwEcW2q10;`uWRy_#^N|`=y$0Mmkdp7h!oLGw>J$mK!gkU9I~c84kd{B6VnAAPLcLbpO28kK4WZp8bm?P9{q%=6I92IKM`mWB_)_UH%o(lLqax(VR`+QF2&7|c&V%Gg}%d{sE)`(okqo<Ff(7cR^K>E;l=JS_A)WZcVW*xvghOM9;}1LcxoHeGqO5IXzjwup$JW>r0-FrR1}&sF+SmI3xC3b2R>DfIENk29*RY*e)rxC)6C+9)rjqO?5}XGoV4wZR#lY~mf4f!ZtmR<``w_t4k$&tkuFxz4&#c0%a0RAC!yI_o(7PC%FhtR2-Za-8_pSS$x;@+(&^o?%1%R*1Y>x{>LNNL<aiZfj=nYy?@+l2xF2>JoD~-@h1M@oSEpc$'
    b'H?o2iz=Y?lmz;TX*N?=hdX1er?XP=LVOVha6Wyk1BK4klJTa1IxUG9#e>yj;Pd=V8ygt*S&M}b2Me)?kGh{_W!LVsLZklM~kmJsSaPm>@Yi3|ZXKu#%-ZG4mrNsjF*ph<@m-tynGn>eLOKnCsVr;GfkF;JrSfYc_q}^a|JXIZ7{-Pl2d`+hrhr0N9TKr~5hmu6^N|;S$6gg&!HOkn{XAUwMhI}G;_Az>d%`oRPk&bk#vvRIlpDY_U1tpEXdU4$fxV(G2uK>(J;_EQ{G5A1`eiMF8353uXyNKVqFEDsq{mp)Yy(W!ykCW8>hL4YmpJ?o7C*gWg_ocdvfO4G5=)Q5`$NIWk+(u8yyPRu5wEmpxE1}0#q(v$igm`TS>}g^KjX*TWFGdQ2;z@+EXpM|QGc!;Wn2bizv6s7ZCYiCBv8c3L8vfgIjT;sa+E&6133;F+1E<TL_w4VblkD8=zNS1goXsph62cXDUy=eflPL|Pfc;fpiuiD`gjB^5-r4cy8G<6!3-{bt!f`!m4lNH(kLqeE<#?Q-mi4TI$AvUnFu~7o^oS$S)F$#Aq|Zx*mWS8(M|9goT7mMozEm+R@%F=g28bdK_W9A*vB-i;C|kDU^iCRKmZ0^dJ;o;C<)94_FzOqymNfMl!tSqS?HA&^J+}0hC&kmNMOpQo_Y}t&@zUXxpT?e(yWG$siR+;bm`@($o~aJ_a=P}O(#yh0cc;xIq3?1Vt<NX-j~m0a-Nb2~1k!FgB%VY2Aj64+39=a!VCP5}jaM&8s+1Wnjifw2L}zS~!`bZ3MA0dkCFs0@X(N+B<fEXEUSulKTKA0_)+6VZphmx^sAmtSaDP#)P8-Q2_6&H>x<Q|5^!Fddvi;NPaXU)c$XQZ@ZJbN2yY*3R=$tx<5e7Z^%Di_G<x+#Lc^X3@I4^qrzE)zFe->PMR35lJmV?Fj8qwBd$%`%E(>z0*W-D3nX;kCrLbTU{n;AumEz-`?v#g6RO0Me?nS&#)w5?UwBfq_ELUT_+hnUO4WZkMdmYhpqqo|{tN>TSpq+D#$331n)@n?@4AtGAq#2amgX2p?)(dx@`uHFF7B0+}nWji&AgpP^i%<~@@at{V_yUZ1CMzr?KIS-TzMh@+UJ3xerJz2_nsJsL@h`6k>8B?~C6lIf2E!&Tnd}D{?eL?8<{K=dVc=cAhnbXvE>-aWNJM)_qP?0=r@anlObx%Iiky@V0JJ&QJc|KXP*LPl59Ue3#JQ_$#N@81wIHzhhmrW=lIm~e6w|6C%nWOPg-r&s!n9c8ftKSh>FxonwW;vGHby?k1LF27HqpP5vHPoF3HJax`pz+bjxp*FigPe2RXBc)}vF^?sl1d}H2-af}6q6GuNZZP8=X0T#a+2Y8?v2#uQrziihfB7{F2Ke%hB2?eJ?Ggd9eLz1wd@L5S+m-6D$X!SW;S?75&5~%u^4B09tEBEVQJpZFip$dT2=QyDN!7FRp^IOXSAEW^g9t`)enc*h)3a;gIFZ#MNF8zjnj1NM#r~^B@(>u-lz5HgmyFgEfMF*i1m<ZD@!Fp?+0ILAue$Rc&~Ux5^aTxFsgx3>mre7yJqd~nf9Mb__wU$Hv)VJ`DBMMmF(;#vS7;<TH=NeI~1Gp'
    b'I3R|cC2Fsc_PTX2_|q7wvb*EUa}yw>s$V(H$!ff?h4If-9OIZ^<TUyHnLA{{EfGaN)_boaj;g%QIC8yjV>z5}ZppbXec|W5SKTj-PI0#7TJF<sXu-(0@Ymw^&RIG;tskB@CBHKRG#WU})KP|6$XsoGlFCdS9}LFA9ATSk9=lG{zS(@v%TFjlYinz7OUJIhXertZ(~HPEb~(+JkzWH0&4u*DGo^}CEcKlRWLfNj3A?*5#u2k|gdAt^jzr4zl0UoDWZV`v@XXI;6j?wF|1qG0sBy&uqe<60;$83EDQe1Bm+hmsTM@hyB$5}5Rk@wmlmss2<c2{d63_@9N_-Xm4}O_s_~|sViO)1Y);vS0IFM!xyxNLlB)l$|?MVMp?^Z#SDK#8*9?LLiJECrz=i@P~vJ`0$vU!vpX~3As-zMjNtfA&&rQvsp#^DIIvleMF2+=^Z9C{%1m|$g_#fh(4Mvn!-5LCYuZkN_JA`5+|ZsKf<N37SDA<DZQ8m8B4-qPPHc&be#p>h;Ub6O(0ILG(4C{f8l-n{h9y`2P!cT~oGBPpKdJdeBBcD#QybDQy!<}w{`GwhM2B}E8lBx(v+>4;X(Aoxb~_fDSG2i=`h1=l;lCaH~Gb{hxG%*~n!T5w0-9IM3y-_UzvC_+;Hg80%1MID(18ze^K(SFqKFCTq-@c1d42dsK>A86Qbia5j&ywc~1dGt}Ms6r7tMkz8HZ^u@M>%$H~q>@5VCJ|}x5f?J7)1rBdd$Q5*nHCBf&vRBQsGa#rv@2V{yT$rTXdH_uo37)^<V~}vvBM`WPVj{^P~`M{@j+E46gc~ExqOFuT2~O}Qai+!Rq@1-;O5m!H$#?Gl6aSw6})G7>JlSnMTG=7v0RRCE@=@2kc5QBcX|&`wN2Rboiu4@j8Jw)LAQpEbFWM}?+(lg1$6*FL__QVhEYr89rL{xG-u7@<QR%5pOf7`A?SgeL+OmnGwg>%R-9cCIyjOt7ZZOdlo^W%FCPrG!7_d2%$RT9zZZz4*p*F`MnNOF%S<QC3fbX0zC89yDu^3qIFg3b%cPVbuNF)d=xzn2@wLH>$TdqYn3#!ML4_BYeyuQQ5R|EcygMAJEaTcqM}+955M#BdE008t`OepwhKA9jo#;yQaQeD>Nf|Vcf@j_)?z#*wu(+Ny>xx3qx<E;;B(F0fOQWJNKA~q(x^o_P;vxu&Ovq%(0}IQ@-#Za;FXDc*RuCR6e3{}dm_kq2Cr7osUGezN9I`y9xyKXVF<trK!f>O_HWty@hFI=N<FwQXaVJZ;WKmE#L!CZ*Ea$}r^+wu#I}J2W>9fY_zWdKh;)b6J?Kelq!-R%(f{M{Nn*9VGFhw0jCVvkAvRW^Te$(zV;{#Uwc=3wlaBpnh=#6oCtS{7b%lw1zn+^9{&(O;~y1!~qVr<gLpiGDQtJ#h6ogrS1{&&}CQ+bG@oe2t$8`42cZsawjQH4o{4p{{r+9MrV+BmmD$EJMtO_v^n6&<N$vvzO7$e#VMnl~>8H!Q&m4{n%kyU})f7F|4^F?B>i9ky|+O(UbRQ}$8arA27t^|SF<Op~_x0%tKi+Iu<-EXz8lZaTk)Fi%E3C<B+f;!%kKjU=U>UNzpg?5a-pP2hx1Z>=M@'
    b'U94lJi2+6_%t*?|HF(lbY*<03W#JBFE?0Oio%jgvVm-b#jv(~#<KAJD(rD{*ddRKp_RkZXrR8joy!`5nG-j1_Q)*}M5FZRa9iDTpx{jEOL19ZJG{kwCRewLYKJ|$lTzwS@PBtWA^dZw!ZY2`q*^g7oPr%(W<=k?jSe-l=p6pkK7+SRP-sTpgj>r)b9THBHZK^+CueSR$BPEMQriw*OWJ+QXWwK;IlEjn{WF#`gM5#2O3o*1%l4eGkOx8_g(jY@D%SEyqWH6O9u#ssLq-@xkD3X)=zn@;FEAHT%`oAr}S?1Q_%eGtn-PzG)Axmn~aEm?UIoRzC5C~C#6_i2&4rerZXm6H5GBUe+9r!>xLpPbZSsGTIF`lI5f+55<BsP_hm&2x7hRTqeVQxv*`p+F_IMxeAY*r|b5U*Rt!xQ5qi6P1~obi>12<fP;PL9NG4I>na?Cu>NU54wtB*jTnEOI=zNWsX4Vpzw=k>J`*F)^OJTsJs!88C8HgVgYo5tV?M39?2`!a*(=<Z_;BF_Y>m6^US(#N(d0*Sv>QMa`L{!w%tx398Zp)CeP+K-mzr{QLEFD(ifUN@Cr8(&cm0=Dj+)w>@_5i*)VUB2MkoP3b1P-O6I`Z=_z<^i2PgU>cTUu0cL@S+4VAu_`pVj8@U%bVe8%CVVnbj_Nsx7|xJF45JN$d)HYRA<i0vRv0F!J=;o=E(n5W1yw9#Fob~{Q*Im)47_*Bmzcb1HNp-tn6`MhpB#CELrj2hpiP1X3M7NQl?|)2g>wnHR#lH=vkbi(VTgmrcaGa;LSu+&qe*3K9_Y|UI6e^Ys|9aaFt}~<vTmKybBY`(Swta?N)$*$8yN7RzinaK)~$w^?Fh0Gr7OpFt2jdU!^k0<O&FDyau89~qj*bJ@nFH!Fyw~8s7J_ckg|rWVM4g_1{Dn;mSdNUaKw>z<;dG;vC^UNhD6w@sR_GSV}|!RcI9bJ2pUZQ#v!yZrqW|T*m6~o<e4+pcc2q@xI)G=gi|nX!9sV1WYH2As?0=M^D)d8DZ$m;8aByTlRWKWwHEkKf--t#mjVS8JKK{moE#@F%xG0cOB!xYGS-z))&m+EV?$&kEt=!*gvEjydeS+Af|-?liwGxu%MM2tY)UsKN>Z*DUVNA1u^3szKM$H|%bc`PMbxfLtD<z-m8l^SBdFUVEmVkd`Em>2Zt}a|FKg2H7rooxPm2qY(*%T+c5#_+36e``+XT;vR^9tQOY-?9W|x;*Y1dD#_2>!_QxO$4DK;iWDh`=y>JU*tV~9dUjIkubSc|1%q*)1Qg^ar)P()0!Lc~I?gB!6#>X~R2UD9kCr4%e=OhO1s9B@=rQXRY1rR%qKI+8P0I_s0N?F)rll;apO%Z=L|{{j*^bCZ||UyFz^{Sp#N#&&t;(8%2wN^tp-=UA9`ClcZEAC)H+6;wV|Dt|wC(#UAh4!dZ+A-d_w>fCZxwo#<{-u6f{(}FBSr9C>#lJ21t*rdzo`*h#0xM+ETy)@N0p6kX;W0`$vH+n~*$7+9D&&dn&5ZYb+5x-ee?;pMK`K;bgK(exT(0VUzQQ>MS79eoo+d@TGhbA4l{Z~n8oGL{25cujTT6OA_xW{8HG09`c?2Sl|hOS#w<UP7f'
    b'#W3w}e#m$|lK3QnRkgiW+-0<q9P5z>%w()~9cbC}sR~e{K8NuD69)uTJ{OZ~rsh!1ClEq5OFw;>QpE9=U)P2wG<Rm&+ou%>NN?{Mjs5p}lQ}cLYC>~9eQL4Jz1I}m!)ek*n1q8m2rT-hi1W6Thu3sQz}7A~{Ni>b>v^u(4Cpl3Z+O~L{_o7phG8&)F(*jnd^%Cyqr=osuvk~T!!XIx_WVOf6%7ZdZ>G<;hhob=Z?MfCtEMvy9|3WqKU6x@Y0HNfM2`5GO!eF~N<jM_EzL5oDY5jy>GNdb`LPF4@|yd8)`O_+V26XMO=Ss0j&bUA)+mBt_o@;vv9eV8^TUa6aJR`C<{;GdKK2~zXKg`DXyqd`8yj0R20%i@XVCyYr7+tqA0BbnDiD2Cc~Oo_m3OSn*-~ZtU+OM+@pl<ZC>DI|^YS#3zGiD3LO`5-N6?-`FNMR3AwPXG$r^ACy?JM~y^|#V<{x$vmACtJ%&plf^5-4lbF;1~pp}{8ChDU;W@ht~Vf4wvw6{3~L5J`%VFCmu2R{~39zS#v6A<U;EPoc*iWMTBe_Pxe=3%stErdT7YCj$<FWs6wUyqjlLDK%+_>3h${UtLb^5$XfMW{#7aZA*_C6qK*3}H93g|E-v9JfSSUGIS`mWgrFSZozMLD3&&8S-+z;|}omXTa_DH5u|$<t5?>AghQpj9(^ZIha3bhNHC2C(5zM@gKPl!%$&%e!4Ui*znEIgkNl7JW<}Nflj$tCQiA!$U#pVlP2N2cVy;4S~&x=$DH6<9eqWxgRgVCU*KkvOl$i2DKstvGw+ViSH17#jp>TaAIgYAGsb1^5smC!J-@e+Yaa521Sxl!`1d|)<EVLqii5!40r>)&B=eEH{HyjSjJTp18k)V2*tY~<i7gT`i&?}rc)BGZ)haiuL6nch*XD_VWYGkR*krF22&g<cru`MQMU@56n5E$n?k@9)Cu(~0YRk?natN$Sth&10d(F36RW;d6JyusIYm%0hW0^{f){+`+_43JqL;pYFr^nOpxOg9liHm%qEAPJoJgxv4o0;31cT7jGq4&e^-rur!#L-?HN!no~p+-~eb6w)1Ov`@BEc2s_XB*Bt(#JAY=Js^z9h*h2tc)*Bw$Wv)+!3sdz9Gkhma?gn*h{?LrrrxKy)WM9Uh7Q0vx_jnB4~DWZ2Qkdin2s!s@Z<jtd9(l7~P8r+HRn(D>ojWg7YxJ>!^3bRE|K_oU#<w6a-Zyvc-lm{6C1MWON^gvCTN)FF1(7&(?k<swr%rlTX7xNcGk%CKjJj3}f0V`Iszyb~{bdQKyL|n(T;dqsXb#hlj*33^P`Vy_k4%eg~y`@-KW_yUpYmi(Bk3dX4eh8!cXz_8C>7Jp^%uvWz<p$SZpb6g1x*hs;bDKN#)lvZPv08h&92NFSQ^1e@axA*~fZc<@l)9&oV^e$S-Q=H^9Fa8`WO5?VN62gi?`j7Nn&)1-(V4fVI)rj4AEP27Jhvs}=_ZTvGg=071M2w@?FJ{j#iSE%rhhqD1|!A8USzmLfiy@y%zE9xleJxeHv-JaruM)L|HSIjVqjLg7@C(%#DpS!SI`SZBH#L8&<N5nv>R^()ybE7b$OhAz-{|Us%Z#Qll*iwn&?3s7<'
    b'MZch$cZkx7ypa)jW7)Q2nW*n0^pEjWizIyqVwTOp&PM$tX<3O5+=`+igi}}6drsE5G%T_z&fMQ*K#82^x1^V}bJbJ}^8-n30_Zy^J~iL<9<}q9|Ap3%sCG%SI%nu(D{l{s>g&A1%*q^8wv>n9N`xcj#TLz7!u_-DG85`_aL{2d#NfB)7pIvs<0pmIFv0g>qc{_O-IGQ*k9w{q<}70*8}RO`uM05T`+7!SjBUv5Vv&m~5qw<a$WD`*dm;&h4id&-;F84V7~)9{5=<l#nHeTd5_+fK%u@pxn?h}}?E8FrIxW*A{`42woHAo$jy-;>PV7XsD0npO<dx$Kd-I2cMn%JM&ijU*j8x=V<L1p-lxiQy(LcR5+(#-Da*oB94xJYLBIS#5-_T8*M@qp(Yqe*LS}SLIBFr<1#_&T)7I(J{VjCPt!B4{omXCb@9yoxrh&?Ac8M4vG!IG>+-=)1$Tb%>=MRtz`q(Jf`4(gMIr;kA<kp;g-kck}gVa60WL*K6Q&9#vAn_hfvb(V5fr(?`%o;NJldTNu>pLXYkeIb=T%!-N<8NB?*@c46uUZ_G65Rd{#ehl4^ly;Inlf<F?ezWpkT~V7<*(D*Qtq#V?mGGU!RcNM2nC{2oc5i)WX#E%9*}aq?{F6?@c+*IX9UU@T{iE!~Y$H)+bjRfAyg2N8`;NJU=$eJbborq<6q$AD-JitUB8MoCM#FfRK961a`iUgr%V@mAAefQe#}|(EP7wBQsGaEIxaTm_I#&{$Ic@QPyj2nI9Saaivfbd%B0Xe+5QK3|=_5!dWaY~b4$cxwhWNbIBcAb@--pUehpAepw6Auz3Bl$%RxKrmjx`=Vv_=~w7*S8?oWA025aI2VUn_Uor!JsUDznEDVdLCj%pgUBG=n;+ds(}&GF`%Zyvi(@!%tUhH-~bikB0rlzC9jRG0``Z-Er?}$kOKnvnoz7tz(hKO-#BpW!_+Anyl1L(S%Frw$+<GxN*tRMpbENvkE-za_uX+7@4xEl6X#wz3ZW9rh56-A$UD@G494?$*#+^cyg++n`3eGaqzl<K#6we+}Ab^%>n!aHc>QxcWd<?*rLs>`QoA>-bXVrQ03eeyOBd>(<V{1OrA2hsIzlQECd@D%Z=7q)jfQU=PesIv-I5y(3R;7C$lpAYI|lyNswQ~>ML*4r5Iy}6P?`dCz_*e?_<SwgMJjvc;1z0(>AnmiaqnWe9AaX!=)J;ui5t?Ur%|}8zSnKWWHEeY{<G<kE=PDvmC3(_q~-Vf25Efn3F^!ck3MUzo_i-#Ez3?OF^VT1yGBJnte^$tDX%vi!*SE#<Ikqqd1!SNb;boGAxYEG`wZGy1mm}?2T;;<sLjpjW66S=M!r7Ldo!JxY%eQ$AOw9{C1bRiqA(CN1kRq3ANuT4o*q!GR!Zcb>uW13dDnIFDN1f<KCqeUa}TM?VgI6qa%lW!mFY^g1jDhhF+4G*&w46xebknZtnMN=Tma64+{{+RWUNB<Kji^lJXIS5;T#Nte9<^b-LW_Rvd7stJt)9-*67`1Q{{S)Idmy_Px&*O*u3y6tNHQbepFarNV;M5f9_EhUq*<!?2q2eoWq<81M)t0wL5ji#FvrdvPHL50=lC?C!%nJC%3q'
    b'9bu&7C3J^$h5O8lq-Bft_W`zia5Ha$4u@l`5%Cy#7B3OXMFu0HNFuM>_ik6x-TXNu-8Sh;d%5~_BlGvG&FTBDH=Q-~<oCOJ_Y|9LLB&u>jtbPPbTdRSi6kN83fP1(r>0U=#9~cg%aWO6iH;P?Xh>?ht1c_61c7=ry@p<C;!nrSAg+lVDmYt|qeQtXF~N#5NG&1}1lqBLLkxrwjSz62D5+GUjgmlcNg8bhEO9eSAZvz_R9%_}JJuGAGi7YeDy3DtG6H0w2-XZs6AHIObn%~lEM~QKd3Wm0o1c8*rMc?#4aLr5jwE8T2TVy(9<xQ$Sv?zU^F>3B<a&fTcy*5??4I=<Ip=<Y>D-4V$KuNJJ!*V$eY<%scHw48r-DxE$0^01WsVvPxR6t)WBZAXHs?^vI!~9JdpyXthnIpqXC0+`2IfqRO@%x1I?q%Z?R-Qv1&39ca{_bHbCbm3LWh_fPeD|=ih9_i7rk!N;&5_T#K*n0CUV%dX*5-}_S_F!GY6OnVWQYP5aWnLp6?P6KHrv(X{6POoSrm+N$9lDad6OVahsk*cV%UD>9@Meq*<PO1^SMFi$5O-!loiFV{$&5T}PU5S>HaMJ4NX-ce3r$JXL##&M^9fX^qE&QB(`k*FC-Ayefqg5_)KGqrxduXNq)P*V7E)ye`IIr5p_6+i<^5x*{@@>hYtz6nMOz61E;-7G{n=u=ILdvRw7K8x!HtZ=~7YqOkGj9iJ)$JiU*HpU6cKz9iCocU{5SnlQ;mTCWFAn~*{&&CKTEVY3g<W!5&FoTn#LtGaWV7ahDgP+M_38>Lx#Qj0KE1?MAR(Z><A6kguDJPs(nD6Xs_)@Eb#)4r5On0J6+(~Fgd(*5CmFnzjcyyU%ViRVmZRnHY2lS$8?MwF1-s+K0Mw&j<Lteh6-HQ7o=daI$-U}>pTIFpPuDVb&$?j}`Z&31CE;`YZ7ia5fe#e<P-{M)4+7gKcBZgEL+Yd6hDn}%TmEeQ!bi2(@4!Zaq)8D$?$A?>q!^x5g%#m|L!tWedRN_yi>>bbi!JE(T7IQv>7(HY&5s!753Zn;$HN2lKHD@XPe+<Q*bxat{gj;nC-1tRWAC&vz2s7>PxAd<AQh%~Dp_m3fmB*OVU47}z^SL`CsuZJwX)Xp6;h(T3D$JO})5=;azFeaES{pYHFvTN>1S!U)*6|@wJK3H7~mYW?5j3j@k>_?23L-_X!B^j1Thc1fDDlE~@BKEh=?X2pG_iW7Fo~oNxx+q3ZrZsn4IR&*c8{&vQ;okgJ4;AY?c@&R{YKQwU$T2-@v4+gM$3bTKwVCfl<D%W_3MUU<l?SZmb%oayb&VRlEy}bpmzO<8Rr2uk`IpSC7%n{ZvjctF@^#D4d}OX%wN3BT>+3@;)`6p0Y3PVA-RSRoI|qE<L>jzpSG1BnBe$YPwP`p_n;0B#uAKKg9J|;fnq+f_CyzvtLd&l4s7+!ph$y8IcezK$N-E9y)kc$I+S=;9TR%#tR@u7y@1p49osuykNdyc8vK<@r$;qn9O(qpLA?CVAx#a8P3o-ezd@jsBBgqAQZ|P?{F(D)9CG*ktA4Fd8<eg`nQ}-guo$4Z^>IvdaG+OExvN}ncqhT#imC=EeS2+4X85`Pd'
    b'-i11{$_;YhN`<cZ#&nnHsmXG1!aX6eK03XwVbP*}eMB<s$ZoRR({%9!&8}tR(Ny<#d$!Wc(3sP6oHUml%QVZikaIrnvCgW|(hOs>EZy&Bfn$Q8fF)&mUyY$<5M?D^mXnok6)7t{7(u>iEc0uQEu@R0+DwDJPlUuGy`CO=+K8jL?=_TDkCoO>rhKvwGjUE<y0hpztmW~tb;TQ-f1F%=Q0%=+y!gapF@?4)gA?n0+EwJWrc;k1AX$)*tk^weV@WHb&Jp8k$(l=dY+&_8i@~*Bl*db$bkPfsB8k?w*dx%}1ob_cd*Hac*xHnGH)|J&BL~v>u{jE9PD12lh{7eFUA~st4sr~I{BmIq41W$@ueoK<v6W$(Ol@hV(xbL_OeI>j+RA4g)oTZ8EbFqKN1_RWsEVmmy?0VR<Hfy*?ZTdH+JSAqLAoS%Mo^C8i#1T!vvBtYRNqx`I&ns0+q;R}%g56zL^~V0FEBGtV4UHcbIHK1TRk)i?;9)3siT(7`zqlZbyHiXacIZGM}tn6&L%`}xNL3~I=Q}#+tTZ=jKXOd#GMvdmz2oWx0+<-C*GwU&pl?Bhf!C&BW!)vM>>Z(T$gJu6rCf*s?>9|!KNL!VDBq7-Z~uAQlcK9gLcg1a%q(gW8&f0tmSqjLv)p#etsqSmsWFx;m~j=jvUM&G!PUtO&U>g2TK&(_f^}5x_Z2%Tcma&2@<^L+*>|9^T5CYF1dib2j&ypnCPS<2E?6`FAgs*`L6|dT=#VInP{(JK9eHdPEtXa?So_657CmdoX9*zD=pdj<E>7XbtAB|bICqaMem?RVd*<9$&WeizZD!?mQkhWII`<(#)V?NhJEpM>$#maIwbd>FCvLI+*tlo4JR19dZdTHYphJz_j%HKSu(S)5#@8YW%IHZj}vl_81>$&mU`1@^7UBqShJv5IK3(l74Jxla`W1Qh@CXZJzWE4q&X$kBIBr;KGtL~u&*k3x!xaVd)GBE_>&e#RPpyou^T?~;=SKw(Wg}w{8_n<Pl~u4lg?W3=ShB&N<Afx_KI^>w|cwAzT#}o^=%l`&u@>8+;LZZjGbXy1v8KzOmW^WFylPurvAS?f;l^=+3dosd}o+>ko(Cw)VMp!vK`Z8FuROHJB;z*Ho4?i(_T77d3~J3o_T$$%Q*H}{Y5F92{8}uo+x;=*C?_Jm*k-_(TFo_@$OrlPF8PLf)m0Vsy8~EQ8z6SM&2E$0pS1yN|6Zg*AJP^Z12wQI8gp{eVpczd1tuN;xc;lymp4NO3KQeXbO^`Nsi--Dc26$;SP@$YwxgFLgj^U;qOR<(Wt`+aYt_sLMn+ioVb#BiO*+i_8LRaX%9}SNTXj3DYFH1^mDBo;xN*0-JYV`wkG^5nxsD)(09GhW*i!eGY-NZCP*re52>ddC1farV&cnLP&u*Uwji+=#80@Qcbh1px=InDIM8eth4w|ueUfO0x$7&lx9vPp+U5e5;T|u>79ltz-o-ub;%W3n=`Jbu_*ve+L)Ae=Q>eE%>6Vpt;>&`n_<|zs$T=#-nnA^sM-}4{<Ws$xBhlOG<><P><BrTOEFWRAE?m;u8#6Cl=snb(9`_wtYf6t5PU3dt>v~Ab!Q4hT`5Z;(V6jH0v(G;Bqja3{'
    b'CLoKG#*v0`eXKzKTp={iX7#>0DfhKtYkT94VW*F6qLpWm&uJ$JOy?Cv7&!1dQ55}RhQcp9u%u~1D)_Zo+mA;)3U4kVXt=1X$LHDVG1^pBOV)NBG_y<~$)L*Rh@yHCg&9jK<AFX$8<)MkWtk!JK!JW3A&dsWrZIs{k*$hpGbE6RtXVZxrD;VZOi2l4W^9E8BT}Z#D=^rNB4|Sf%^L+1ZIW4tC}SoW5UnQFn%Zq@Wr{;ateO)j6H{c?w5nR9v9`28S#35$C6ilbw53h8X0=Oct!CA*U^Lkz3?M|TAOwPti7Jo;G73bYNW`cUA|oV<gtZ#j+d?U#+ZMG_DO%E6|L*27FiK`5l39f!O(aq%ib%wa2}LGSC?R7e7EEFiG*p@<1X3)Lq}d}F%###YlSrWkqREmCGf^o;N(RL+ZLMm{YHgrW5m1FeK>va$8|TBr-_E0=KfitxPSK<fXY|&IJHdUX2!jiAJ84$h)YY`GyS>8qha^P7cKro&LB$B1>V#Jvdt=zOX<{KxW9cu^gxRF^*z;CdBcRiHT$$p6eR{O$k)az<)@?s;y^|}{Y2{|JBX({129-C1ZY-C3Tvdmu7RzGNh`cicwJBNfBw>GN4vwdu>)OnIWOt9d=Y0F>dHTosT$_EC<zhU1EjabJ&-2d^{vi2gIf9!YP$*KaKCSM>+UVZ%d?U%w$Uw{EFwq(DN7nvIsd#+R#98sOIq=Q$7)WmfA0HwNCJ$XC2tne4$Ky|msyHM<`z|HE@Q}$cnE{el!iB$SB}NVM7<xVR8jYD8-@iP2GiR^assZet%hy}dQX)Zy(ThYsA67GHfvAtUzS|oF!buH3#SpQI6lq2@4T&*;c)tCyedUKAZ^CVY$~$XWzD$t95YXGj_|wFaBZ#Q*C)UEJjy@q1nrQvo-yS4IbLF2O7x#`0ue?=`vE|1ovtMlz)M9nUmyOu@R}bgbRx@)Cc4eGN?K^x~M7ddSHCx2@U3FW$<JHEL{BGIi7=~<w+RHH?8v?ug=P-hwzVe-ysUKPjd?B!n%N|a+7GD6)t4c=6*QQ|wNkvi-(~)@iaS5N8etn$BFiB5Lxw&ht^0SV$#hjLKqq^ToCX%M=I`a0mRbVQrBuyMm4@r{sPf}0XdARo3!I=<XiW$Ys;NgsDl^TMLi7S12R+Sce48q)jPv3J4cw(1_Xz}q~0-~m)oThPpb!HMahn4{n0u(?(ENA9O<ko94;lT`;GU{4tugtRo7EJafsV@xAYZ1Cx`kw`yV{GqhCSFt=qI@xepyO0T0Kz;)Zq!uR_Hy)l_dAU8o8C3vK^Ts^t{iJfZ$~W0NcfbUGKYgW+OiN}<Mmz{RU#+e?`*rIY2<p4Bxo@WAUxIZ$bDCtSN2=P?z3;1kiN(A$BL{pG0@G8S2>-L4^6u2@3!EFyO^0Ct!|sjZmjXL{>nR@?imX=S?F{obJ%1I#dg%GvDJ=j`s11BX0Oo|#F9bNuS+~|(E;GkCk$96rD26DL=!9#5++a(pu*K&RK7vwkqO9QZmp2E6nsS$u2Dv*A31PV5Zn0akWz**qDiGTnHv~sDi+jKl2PewglW)1mC|R>y2R}~C5*D|s&t$wT<ov8gu(NWILx+nfSAOoW8AxSOVFoD`J5FD'
    b'VAeAw8HCA7QpC!Uw%JC?WWf_BRV8l8IHTePoNaH+qr-Pet6Cy^w{JASbVErJL>~v$`}OI63crN2W|biZM39S03nWFwB~p~yqF6C`nm4*hdoooz@&StO!PjA}l@PaR?lLspT~88V@$K_vPgO{`pu1)Iq*JEGO-5V|0`ta&2Be<D*Lc$yn9{2Rp$4>IV^C<eaiazYMgT#naN8lqsjMUoXx%;Q#y(j>ZE=#P29B_-c%MD&+hcd_un~O8E}`7@F<Il<B`KRWL1i=@-2|zSjYeIR`%J;s@Fq1JH0^EYEhW>}-7zMon`aIeF=i-6efrqtSvcIf@I-t>AAuX9-_#uqL50Ol2A@mm+hQMkA-iGdjTm9sFeD)gD}W060v%-$9%g!G70bEJ*|H<i_7;o~GAd~#De8(1U!+&-Id6=k(BU($EgCoiJIyegg|0Nr?_BVYDQ<??VPrXFijl0mPt1#jx=8TTfi^?TAkK87Ek+F&2r;pT=4vFP#U5qHh|LCO8{`atthL4X*rQ%Q+cWeC)03Utx?~meOcj3eJ3L|TCQ)4K?D3mBUi5dKiAjaJt(TXkZXF_Cmh9kuGsPJj=|;^=XvvY;g_Ys!H;uVjB$HBXWV^$tr|h1t&DCZWdn<a=EiZAE?Z%p)<^~y_xZ&@QL8ZDZoT|#gYOUPKE1)Yy@!&v^lQIyAMwH7lCW=j!A*y9$ptY=(Vzw=^Y->dtwNV(W8cL|LS!*CcDG(4r5e>hd`f}B?MrXbkR_6Wo+xqX-?9K5rebyqU3`A~`B#$HS!LH8Vix~YX4&VnV@V0m54Wde(f$9^Q59m6h!R4n`R?bhflM~#Vg_2vHWjsQIh+1`vz)W3MlHA=~EPS__clK-T?scur@n?uHT*on}_no2^`?kJo{iL<!wYAbpY>Xo^QTH5Q)AWml_FMX&E+IUS()cEImu*R`o^8sKWO178Zrw31yNFH5r}T`uiNq76?lFm0h)V5}{8^Pmy7y@8r1uLl;VOkpRA5!R8O0QDxxZ1RA-ayod`5C(NoahAr+gqpS-GX<mS&Gd&amaZ_uqYee$>!W6A=|P5ERKn44R@!iZmLLk`ppEPZjoQ#!cDrwe!;EshgtHG>GibLhmo7y45=?mb%gSLO^~<!GjsVqZuWLE29hu(70qYCW)6{*S#t3x28*7-IsJbw=X>}M_nb_ZkLX`m!qZC()TXuy-Typ$lIHt_Nz_vPS(A3={IH4Oc#B}dg|l4b#PFLtFGnF>#m);T_;-Yc5bpsZdbi_<>eYJ?smmN8&p5=yOJrwgooE0cpv'
))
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
        if not next(BISECT):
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
            require(False)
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
        count+=1
        if not next(BISECT):
            raw=span(b)*10000
            w=raw+boost*ww
            w=min(w,8*b*10000-520*C)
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
            require(False)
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
        count+=1
        if not next(BISECT):
            left=122*C//100
            w=span(b)*10000+143*span(1+isqrt((51*C//100)**2-r2))
            for stop,boost in rows:
                right=stop*C//100
                w+=4*boost*max(0,min(Z+ba,right)-max(z-ba,left))
                left=right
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
            require(False)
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
        count+=1
        if not next(BISECT):
            w=span(b)*10000+143*span(1+isqrt((51*C//100)**2-r2))+4*extra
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
            require(False)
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

# The bisection stream schedules subdivision, never acceptance.
# For a zero the original test must succeed. For a one the stack
# receives both children of the original split.
def read_bisections():
    data=bz2.decompress(base64.b85decode((
    b'LRx4!F+o`-Q(2xyJvs)II^Y0*|NMYqKQ{Y#GAn&`J7?0HggV2kJ=Z+mZ0{X=?cE7Et+RIS`#$@(9s}mzd+qL7cJI91roFb-?(3;gDxKebefA$5+ugdYSxwm2yE}QkzWaB(yU6v^wpM#}8`Vtf-0|&)*_%azw)YO~FF^ZuI5(rIr?&gK-#zRcr?I1@OktkD2O&E&2dxJew$l-|?cJ4=ZHsMNWCVq_HIk}Z0NYKeN}*M3(bFIStpHF{K+1p;L$EXePyhe`0Q+v#ZLHB*1+W7)v|tSY8U(78RR9ZE000UAC>8Hk0B8UJ0n^(7LV%zE5-2H30MN)n2^16n6aWAU6*e}^qA5xNttbMD*0jg~0003%3IG5A0k?8p01iRebzBu9t86MvY-rK0uG#=It7b*8V{0{PScU?C##;!@tz|T6N^ERKQjh^`VxRyNwSWLnqKBun?gi~_1+|vhgsPEaYSA<rwH0Qy3L<T_R?)QB%xP%BDoYhxR+&(sp|+)~Ygz$Fg=iWAsHrO0&<Zq}U{!5_VvSU4nhF3m)R3whVG*EE(JfYh01dS$TC62ZfEu6*Y{EbQQAz~>005-`P@n>h4VIwD#xS!*wj@ZTs)m`G%AvH@4XmXWphy)#R4RcW005bWjc9{msjaPO)n-*wQk10tpi?QVG*KW_n#Qu4Yi&x_Rc0DcqClFhBEf*ofNI&P04M+pSjfo?+e{XvMK;PBfmKQ<8r4%_p#Uu~3P9K!0U-oLNva;E2{cJWDr%ml07%qArm6a%03`KFAw?&mjDSr^L`t4hK*$A6Q3@qbQ%n;X2u@Gi+8%uvh(;q8Z@rHs@&_my@yxKX^-fG>=f^2#ijww1$J2*um1509cFrBKcD~_Ki#w&tGR+hg1P2?|SE?N^cI&F#wHn$rqJqYx)~st;G;C{VD^!}J8rH_LZ5g7{HAQI9VwtKdCe@8?rfH2WL8VC50Ls}dT1_NnwMDi<#-g?>Y*?|Dw1Zk^)Y+L$woqh@YN)Mf#<6T<nrl%iR+=Q(sjZ`E+hnknENab0$)uH0ST1gwO-$R7!82BpnoL<sDAnrMHM2FKY@pW7x%;<JSr60+2y+i0NhI?;fF>iduKeXw<)HIcYS_C#A5sR4o=E|Gz=4?-NflvtvAYB7du>>up7);n&9-3kdBmtfJMT;z-?)vI{2>YT00^R~Wm;9D29%Uq3u4`zTMAgPwPlLR6qF&9*0jnCZOy*6m&aA#ywVW!1%!%0Ko(ziDoHYf`>toRWoC)z?B{fmYf6x;L!N&-jBduwi8jaVGjYFZQUFK;M8$0(Q-^ZwLP5-l8t=SjJ)4gGar5$bxUzejZA@%$$+J*yTW(Pwd*@8txyi->Bm^$BfB@QvvkkitkX(r*Yu}%q{qvq&WaqBZvOTsN*sRpdP}Q3mse-bz8xGhgPcT}*!U&M_A-uKQ`+mF9SJADdl*zG8NXl-#d*{1&cUH|S8Z#1vH8WaB%(1mgESaWQ(j;KQR7Dn(V#6{uqd*0cpJ;MI2TX;?at-@}c?`T*T881q<Psi?h$5!97Cq{IC&BL{RRQ=!y4i>*fU6Ok=S)3a?l|E@R6&5Cs)(sEibNrt%0dT(1h8UDHIEipUgy6!zkNPVLKEvGGD?y4'
    b'D<C5ljLDK#@wL<~?1J&Se*XLK&yh)rHfEHkf1kScqg&BpwHYNT5eU^5trTrqjjU{L?x?7#n_Fd@GP6<1y|&nPFrz7(M%EzP*0pX{#<Xl!w6LQ#qcV+^hOLU(w~!Dj0R<$HK@jijpK5!nZ5a<HOIiyFm}C?K9&#3+uYC7neZ<QvT5Ck}S7ciiTVZCULTK8un`D4c`G~tIY-}dTtz`Ffwc>H6$~LVCwUwGhvdCp@W%ZeQrC-hu&;9eXp5gLC1ctzrp;KICu<x~?lVy>k!IO?!RSe5EtXTA#+`5Uj#;hI0?@D$bi%QzP-*tPF#gx6pJaSZXieewV(*)!oDFq-AVH7-Q88ivjfhI{92#6@o#UKKj6RM7olo%nZ{Cx5r^N9h*sGBOKu}zfO2GLtZuov&nl6l=uR@k+oO^TydG)+}ON;0+>thE)aZKA|thLVb!8Eh4{l4g-evQuhNHc19dF*86Y#gZX~l9iI~&{G;*^7FBho2*r$M<2(nZ@)Wli<^c}Se3OKR)*4ampdPR@t=4G2-_6LpCs#gT<Sg&qt7P%eF$krn?<RVrIVK2u?WUk8YGJ)u8J`>lW8D^n-MwfD6S`PK6_L@k6HWMXYWteazNaq^ZtLAk>>hgzqF#Y&`tHAY(T3%;waYz$U<nB1SB*nS#ZPI_m*R_8zkU((h^$IK$}Qy31)0ZoAMErq6E~<?3Sa%oN0|y37K-us4Kd{Uup@KT-#XDc?`$7yH)8u@5cuW6932BxFm$$*R1~^1P|mE0I~`SK}a+7`TgS`Y}&e62i?WLVNdnz<;tj~N^GiQp}7eeMSCe<CmJcC?aRApx2z2QykgiJv*!;MllEU%lwmyO9*)axx~m8~i>#9ylvHjO-GF?ywJcn}cY24FM=JU$Ubj}13eQV?Ut^}uol~2cz=gGcUv3drm1XO&r*WIcq;gwDnmml8GiCQJB!sPkI>e*$5)<_RfPTEdkQ0+!L-Ur9wpwM~k~yoXvP*?z?QA;&7q`0)Z!?5EC{+l%xgM})xsL+U2Pj2Mx<txwpdHj6^3|mGKoLw>(l)<BzAt9yORKKgmv-n&j#a5pN;I{xTG2`>QOu4d6>O%0ke+9I?~Y)Ka-UMqd^f#&VPYH5Axhr)ki?r>a$PY3XoGgn?(XKzGQR0uElsJKgo=ux1&}0>HTQAJCE~<o>xbU@{CodCe&df`G5Bs&<?1%Bw2I$d+2)>2l-o-aEkzk7wkfS#{rvOu-SJUvfZDz{jjwlpZU@YpRH?DDEr{CMH5ru2WhtZ`=P}8bd9q&VRDSd|+mQFqo3G!zI;Y>W8*Mb!ebwt(<w?E4asuD?XuWOYZ#ew+G2yzEQ!GL$Z6xG`lB72<-M}%43s{mOO3TE_2^&(V{!l29&(C0e{4ms$a^o@`-EN9A$dWeFtJ)sfMQKcB#b=@f%PQ*CMl$^73h`#b171rW2s?@bxDCVOMsqTmCo;;k=@peI74?~BNQovKPOcSZRE)BaD`Eq_^LU`waulUd1pq>t`wyJ8qF$Y6tn<>%YTA1Ipg~o=l8LKnGYZRieO@a-zIk$m(Vv&q!C?=SglIG&O5+>Kj&s;>I8&+#@LEx?)H4{s!CMYyOD#DIVr;v@>_xG$THaFA2rM}f'
    b'%7Ggm`^ROqUbV}ehsL$JR-<gAw&k`I9?iEUYTB?-TWlLdwwp_0s%-&m+Z$ACMyM=RMzLF)rRoy}3kie~7zsB2{WOwm_4&a1#cbNvO{opD+o`K|r5kNz9{zag<z8{hGE`3R`sIuWGkn`i_R^+VHsi6te7a{`_s-EQweP*F#*0|k8Mcj7ZHgmUv1*dq3j_pYfU-#eKo&#W@6L|xAZKr$`*sCeHi}Z%sJ4@8QC8Z<Dkv*PHrpC93NtCI6`N^OGd-Ia&?FC74<5HNlq|3dZB&2?!E#h5uitcm{}z$?e9Fv$l72M+`toil9K-b__ozwnDo6`67N2*jJ5w?3f!Wx_ZIsGwLO~WmF(D9ddzPz9OD(YrZ2Z>(3P`G|3mjj%=AwwgTSnVk%jb_Hcb&Oyer<5oh^?|}sM}~OR$!KDF<WE$nYQGn8Y5W9nF~R!sw--(q_zggn<&`>YBqq%+bayF+P0$tjf2M8<&CvQiqk7htN~4%0c=v)TTr&Cuq3rIjHW22D_~P$tWs^VqhdQLY)`*D*NfFP6l)fu(NsBeuB)2VwuMR{1X)=9paGEjgycDsdu-2jg>6{W$`$qPyK;Mb?^9v2+H1NUYu$ENVJ_2RTWzvbQ)OYcDVmhpjbx%tgGRBosw+a3u;=f3DAkJZ9K%+o*`o&A2CBxjil}83GgJ{6+EUv^V<xL(D5*9LLnWHCRu#1|v{u?S*2V~<8lp87lFXsDP*5vi+_u9xFsxG=gGpO8Nm-Q2&6R+yn^4T6wrbdFCACXnp;*<EEYvk@rV86hwx%hwYADs1Ry7ryV^TtySyqi|(Y0G**3pfKD<&%_!kV#^YGSii*lSIuO@4D*{VvKX#bvc@rhV)#8IIdFXE!N2w>09oIn$D@3nrUtGBMBJIOkDVEVjitwiJv3rgz)!_0#K*vHw1L-+J})YN~BDTMdcNZGZ)|l0_?EktMUOMYU%iJI?kzs80#rK-UWT;8{ZKDk#pD$A@{!U?mKR25FOdym8e_k$$qY@#m2s2kWXR=L&v(pU-x=Z4p(eH-6^Fbwx6>DIldaU}K^YqBN<2RM5O-uWHxvuRhH<9Rv-Fu%?S-`A3vmH3DrF0KKfM8xv@L-_3>KnI4QF(+1mNB`yd_sq28~A{OVn&gqYWWx*l<17Z+}LIN9Ek5UtUUQK))g>_Satpz0h{h_^B%APjcF`5~O0>FX^5JB7XjzJkazU>=qIE%I{#bu(V%++RF7O+;0G}<y{HYhc$+1{iMyGUqm?j5XmrX?Ap1lWesNNETRIW_jjI@}iU+SfqFH}>}qn}&WbA6~=K(v-4+6rILe6tFj!->$#s@AvoF`Y-dY%4L|%QAjKTF+wZ}{PFpDHu_#Wu9x<kRIIb*DP%r8{=Pf2U23YG!J!eP#(_ctfU*k!faB*IAD=z*#@jxnZPoFZS&0#%49$wy>)iF$227wh$OdI(Uw2eAIDg#=5lEpT$s}6IZBbiAX3#YzVK7Bf5y9;w!Yq&!-hZ4dgymHj)`M-Rt*!qS;bMf!i2z2KdAQ`6l*dW@e%#|R);@7XWn-0Me;G@-s)MaRJBI&sIp8!slt~xgJyO`lgJO!`>D}+n?^dJBD6863T-K=CDOqtgszNC8yJSPA;6oia'
    b'o2c<PI`g|>r8dBc2J^S)4OqDePSk2$dO)mp@9Z7{YuI|k_U>BK8#}v)m=OG-w@%uEn9j4C4#;w(V{MI~PWBHW2lgIi*Jtl>uY)b@mACO)#zdR=zzkye#?i%)$W!Z_Fl+-FMzJQ+Y!hg<cfT-Gx|}9{v}5wg1%z2WmFws0j+nmr^EhkNW2Rl5rq5+MV`FL3QA7B#K;&;@-tk-8ik#;qN}^iw<oz!3SBedOKJR$l&dAb2212evI6EMjQBNM(ncKi)XXC)EBY8W0bYwo{Ry5oA&&ml`HTHN>50RZ_J=>FkzvtnEewJ3q)t=65J;pX|0jJkXfU8e2ZbifLy4ssq@o~3T+g0V3#*)zmio-Mkl8b1nqgd9WfLJir!l6+}3qG@sEQjg=<+Ti^YR0U^8iop{)`X~wTB4-e8%EZ~7TYDY7SK~^Q)L#xCh`8Vk_?RFF_V(nDph$@JkX#9tx=%G5fMcU*NbnmT#9`=?=#DO$FZw+OL8ATQ9?2zgDMq2e)|K$cc`Vfw3rPE<zu2X!l89rp}GWUZ~0u=$H(s5^0DRIF6)z>TWnPor?z9Tb{e-J<(jJut-Jr-Pc+sQvNlG>)Qe=zZ3VGymXDj<e9`7RKQZokt)8VhXCSSyLsc^}hNBHkY7AD!+Ob<!R%I1}nMTEIt&O|*oW@uIlwaCo(%0e@hmuc?WF%OjMP*}C8kt7doZPceqgb}Fv|24iSk^V8ZHjDGNXiDK2IcLKYB#r#dFLBuJ+|9s(yXCDZM0Hdh1jiyd5G-1+}f?;w=m2YAxjEdL<-uQ1*0o%m9=7<6lG&kR4CX{nVD3nYetByZ2(411qP<9YBHs<ww5(8Q*14$*-ExUWF@lN8xmH^7Q<*;MY6S;WHf=K6->|13%|d1ozEZ2@h?QgoxvhhQ#M(-^UocmbDTLg@T5>HMrJmItr(MPlScLqS*cB%M8$1difx42EgCk(dEG&SSka`~#9AWOO<Q9dTLq0q#YwbSHE6VI+KDzH3A=)jiZsBi^9`#w`@^Uh#tZk7T>-6SxzptP;^U+sfC@nCA#v-7#;O}9U|5!p*&1z#Ok|5BNfZ<besR&{<-1$zdykK8qKrtYn%Y3d+H6MQzcVg59Ev9MMFnISFW&lliQzjoO#5dRNGR=N@5{Ll3KEo1C1eGVKR#a-e7mh1MzK^@r*{)=zV~hRRdZ2RtYp?SZ3Jry+KSArg>AJMQK$@RgHcq8tZJ=|wxTAs$Xi9VMrvy|O_om==BS*`t%d>;paiUg2#>?Qc*BtNo?r(sAW2EE(?VZqKYdr(IdY_};s(+ZDk##0ZZ6$lGOW{rTLnnQO93Vd_n50lG7!xH#*^y}=F{hU(KG;>72D?Rkh`JP5P{nB-S*SR@7>I2mTii~C}m<m6bab*e(Yl#@wzCCF9lh@3D=Cc$;4?@d2|~0mrH@kG=`)&HE$YY%94T`30-O}ahmY|lJeuFgSxt$th;4U%c$F9c3h9;?b}&8)*FIB0Og}pe%Oz-5t@L8yk=v9O}2+JJ+0$Vjs`bth>aS1kcnw%s=MKsABiM0n5sXm291@rs5GK06&kFm7XE~xs`>oiccPG7SIn5dW;`NnwL~0+I;q>-ExW3vjRKZ49HK{zJe{CZ)>cNG'
    b'x-|r5qf0xvE^jt!GiDvgVZ~6~F7EN)aCV^rJybg>rzK`Wn6>$7B$iOQP4R|~<@%-K6JDDUsi4;0QN=I&;2cYJAMTrHzye(<TWx-%Pn>;pF*9`GcJ=NVjB83}<|422Tw6ccJxr*GDBzHvKRS4QvPB^z)G3xk@@>s}kZgRN?WzmfE3Tv?D~SFeK$8QEqb4XwJRVdVepy}EXBibdLKB2R0;*CHNhCBA%k52a=WNuMmY%`dkDP&`b{h?P%<2(j?By=VH=5D_ssRy=wh0PI0;wSxD<LiSX~<I0QYk9SCD8^(r%upTpd8W=?=FLwjIL9}helaxLz}0dRgUU&NgxPUuw)1TSdy$r$*emRMnXWhDO|SM<<-+#Le`}Y_jx?cdWEZ5y_~@$;k`9XLB=)>$WGb5bei3hM7Ujax?^G+5ZhxIHX$}7mKZW26$qL;u*OQ|(|TpngDvVw07<zOGl_#`Uzvl%aA{9idVAM62Zq`pvf5OMaX^#hf!rsN6=Nia%4QHS#Y=h<%m{N6rZ9-|jym5W*fPrXm@xCTS=dyQ%tLtk)>TQ&3FHAb0$PzXu9Yd15o(*PlNjaWMGW7{!P$ZV>r^sSl=)WDGW?KpaU=jHz*x|e8WIw=-_-b=C{zpG-(H@6>!Oep8&b8oY;Ghu^RAU+R@#8EKq9OZBou|~I_YMUqTV^Xh@r}BwUh;tC<26Wb$2l2x26s5z3#`M+;$~>I$YYqhlHWhjGVyEMF^xLS=Gi-faXwAF-feFR!ENrM(Gg09yk=@Ll)lmj|Yc$k5h495(tV*YAtIP+BIaL(>AeV0$Q1?F&^`Am5o%#J)gg|S0j5-rJ(Jo=;gt@u*R|GOG9SHFqHlE^T2a^mj<V<=4NrlzqrBfwfo)ja?e;>LdB5=MHWacqSFOYM42@aO^hQ$B^sqBM%pb#HiE{s$U&nrF@lLkYQ>{k#>tQru||wm#xz(Bq|p|%)HcK+mPDJWbf<F8?;h|}!n}dTgDt(WxQD&1&<#nIqh=CMXE<;U?b&ARGsh5NbQFgwhnp`R1RJ7qsirc48&R}Jw4zSDd&_-+dJ&QLA}w!lw`_o^hK#3fj?%M}9$LGmF(SlXhWYui@ufaP;;RXQFei2h$=+5ADyah%df~X!h^K(0jiFrDobB@)_t<^IlrmRV{#^Xyz2Vensjh*f1d%qdt;J+>{KNfkVV*+|yMam*CLrYR!7#r(hDl*Z!d%KAnj`r`LFZHcc)e_dZI}0NiLzhIRgjSW?U&CC$WgX+*r@aGE1h|6=&nv!Kd3g7X4K6&MN+(U;=rdR4p`baE(vB{?UEa*+;-i=24b`No^pgvvRB=*ZPrJaUSgAKo6c0b8!IyuR;JP!sfrHTUsi`{xt{JEs&Fn*szNWVO}J)YX-u~SYj>)t>)K!^9_HsSE``0WvSd-TAdOSu^St&fH;!`%R5x+CA-lG^o9AvyRYuwiQL8Hz>u#hi8pRgTY`wzlO_fu%S75EMlT{lsnTablR@kj7w3KSarbr}OVL&S}Nl{n~Vzw+AqiWhV)uOO%WYMN*vrSmGwT+8r1(LO~nKp*27^a3bqeil1qZILRz9El$*>~Na7AbwQCzE#?3js++TGUF#3Iaek%LB%wwM6%>U%PZ$'
    b'>v1u(SI?JEmdMX_3<J+NREZKojTsA1nqDm$%7jI&sv?O<DwaTMY5--kBG_7$MXE{y7QKzm%<f6f3|!|cy6#-N;<tFYBQz+j`EsN-+gFXaCb3%^Vv|<UwvASc3e-rfBN+T&y}FjcNt2nP(@_Dch}g7Wo7H%>(PL<XyxqLbtx>JEsfAiLjjbAz4WnYTTS2i|g&P?rV^cFFNl`|lQc?4(s_y8EV$r@ea@Hv}*s3wBB^JgjY*S@zv-UlYc({4@dJWraL7=ojTB|{}ttMHvQ$*Ve&8P|*fTK{#+ZkI>rW%!*l0rox-_}S`2ln+fpS0Z%xO%QVz1xKXP_%(Ps0Kh36-a%ufj3`ufwdtr3Pl170bnC0sy*$@%@z!RuvE$lBV?&HqOaZBi)<8aqSo6+nNf{nQCc-(r8a_%jgwJrv9>m;O|@XuZCQa^3|7M_va<|OGgd7&vIVHyOlwkWBy6Ry*|k`-n^QJsiqO)gWGE6yl9Dw>)|P2aw%ARkYepnZwl>>EZJ{<ujEoAVMzK<DtW~XJM$v7w%BC2NL8#WMEvUBCZHj^|wv1@CsJ78o+ZeWpEESTqim_`OZArE&F^bWvSlWveTUgX>pxUufq>WhBip5yiv}lsrENzWOD@jQmM87x3WQAmcD1fmB-WnmKgCcj&7jVr&kpYI@z~6Y_>1}mxa@8lUY)sZFHcF!tNfe_-qgCS9HDgg(HL<iB!f4hlQEjuACW7DD*p!r()#q`p{jt2Y(#41(fvtg92isxHoRWNGgsRA7DhRRL?{q`sDI$Yqt5PJwvtquv-aead!ZlH?VyiXdx2}<68%EJ<Vl`t{gI0(tEg2&i@0V&rT`~8M&b=Yz`EqH%$r4FdzW0cRMzNyC8I6%IJC*Ns?_8+VUzX`0`RBg-Yt?kop)o9(W{MWs%ac_mv13MebUC+8MvD~RJ$2+HMopr{WeQTU8j}>wB}RiRGd3xa5I~4Eiz#ixC1fgM4`0p>qVf<hDb{+u>P)*X>F&1dViJW|h{c8K7*=w2sIa?_m(bU|<@cX5&ufj^C_=`zNR52$(^`_zQwS*vA_OG_)M%?;eLcPR$51rxs^CHmWF?H6#YT!Gv{V(1B?4fmEU_k3vsTSa)YKd6z3%RJr!!Huti>w{6cw?lwGFil>~h#v*(w?}7D^0cAnxi+6n<%TCbhL}Q{6s%xOtAtYP_?y&Lb-_wk3_LF-@y&5o==DsMd;%RBLZC?5kwD_oVAok2Gv4nuBW_QLSjTWY&r!QDW65+d;8aieB|v<|k&`a>{Jlg&3gPu=3x_X6zb;Y-(mJY(D21nMS5l6_vIq8e1B(2F9#aShCGyD3Vy!2wH%(qik4aq%@mk4WmU>6=F1PQV5$8ZCg>bTTOztp=q(Qn5>{yYS}|FnTXqH);6fsqZo}wtg;`E-D0QLT?~>eB$<I5WLOfxAx*Vx8ks=avthEOtQOMVeeijevf3?-O{pwJK6bcl6knTsYs{4_R>GTNO3YSiX%yK>D3)wcP}EZ^XtkoOY(~*ov8}2|pslM`%1dlAgEcnB)fKUANo;|(%9hk7vMSjM*%M(~OJz-&nyYO}&5AV!)s2NSHq>I6RthOvj8wIts*F=K8xmVswy+juu+|#VBU@oM'
    b'Hq^>(t79lBvn5g$n@s|1V?}MWCbfvcDUC)oQEE2W)fUARg+*13Y(_B@Y-4DfVuD)*6}Bp<H8r5ND{3an)<tYa#>mFjLkX<R$O}<aMK-L|*{e~pEZL}Lp{r!uV`A6Y$jXy${p~yY{&~KAH;wa*>{i<%%E3*t%C<}0F3pC~ZB3|GX)BvrDvGhQJFd3STDLuQ45d3~D_XIr&2i0`{JRcYV~U3JyvBKNELL_LO=QuEG;CuQv21A7;@ag!wlzkzMQm&YBv{iF(Hmlli$u)^$We;M!dQyMnSxAW%!(>3TB6o4Mx@rp){9!PM#^G?Sffcvi)c$?(@LThM#|cSV9E*_jAbxZ#bTRfVzpx_wIgCRs4cWsAkvm$q9mlFQLVB?jT>nOk+CIY!J}y?HI0q7O;N0E2wN3N7Rf<Pg>1~G8&<<86J<%Vp|md3WiH8CrK(MfNsYA|8y1a8s<j5x8Cz=9V`XMz3KcE0Hlt8xpcL7gQwrI(qivOdQiW`4+9|auwNqeQ5LVJLTDB_~qcbQBQI>6sXxjL#%Sc$zM%87dtSyX~Dr%`UY?cF78B0tq+-<95sj{);;$~JAi&$kdW7`~9+Qn8P+A>;1#9}2BmQa#JMy$%sTVRbW)+$XZZKBl}GO3j%tQ5krMk^~c#Wu1^q6o~%VxS@|C9+J@1!T2jV%fE0DYYosO_)%o)HbVRTPd_E*)4=yMr~H0+BV8q+GeROV{L<2lUr<SSgJ8-s5Kg`39M-~GT62;sM^Nbl1-GQn#D%3t&Ce@+Qq6c%WRpNj3KaVMTshniZU9tjcPTEVlinp*0HQrY*y5pT8vo=v}m@n4Ye7H2BT&vsKsQ|HdVBen*(7>X|k-8i)>p4lWNA%jae$2Y&HnCqOFptvZ=BgB5Q1xwKGQ6%54p7t*c>Kw6?;6gqnzpV_9WUY;BO+M%pBXQp-qXY)Z2&V^GN{LnAU|G*fLs7KIB&v9N865n7`)C~Pe?H3cy$Y$;T2Sg5watZI!xtr{w^wTcMZqS`G+HrlaGg*H|xMyAb`v9V@GCR<2tv27a3L=qWj!KtxXl}yDkT8wO(DvZizl&!I?8q+asV`FS$HBm;?RxP%oH5QFV3u4<E(P}ovt47A!sI`ejD+(I0D-|FsHf<YfHDhfR6^$ENEgKoAY8s7|s}u^-qJS;3YR1JCMvE4}D`uiwVvVSl(#=Z6vaO`rDB4S9Q)O!mZ5pVGi$!B?7K?0XqgE<0im|Ik)ry5NSW=s66v+uPm8@2yRs&;HQKH6*wl%C(j8-Vvq_ksdHBqQbC5%;#s5EU076&%fl2%9vAjNOa=yy+@rLF3sNCej0E#mRL$hlN&S9QrHCXHCLDGi#jzVm~&wDX*;G>Nqv3S_n%=QAs9N@^q&5o0pRs}+kG^QyUQ2HRRT$kH-s+hoZlswl0LwR3IRwSp{C6=Ew<MYUkEppvl+mP;iY6`++BjW*G&mMw_MZMHQ<qZFy8Z5kx08iNADW~DGtwGp&gD6%HCBx^>rnkyxW#f=+ORrR+GMHZ0JZM}4vr65wj>9;mX18SB<ShP$u%w!^pHpZxsJ|`rQ`h=BG12Wc-;SQyO@!M#{R*IuhwPZ%ky9X1umU#~$)wbo9sFv0=Rk5iyEg?*)'
    b'Y-`Tz8kI3dpp07;v2FS1mqyl&wStOGUmJAWQMGIHZMlgk!A${MGRkIU<FptfAsWhU1tv)#O-&$!zINV92$T>ch~3vueeXA1`FCyb_jo9yC8ID%qee>27#l661%`t{OvAP~$bz!5TT-{&<(h4aXxONUmNuqiVls&d2nY=fOE%`YRYe;`B^EJ@Xxc4;#YT;^nVO7R!HiiANn&QAlCYM+wIQfwjEIb_TW6f(OJ-)pV{01Gw$x)<i)t(5UFUSG8Z{AWBW*_R=}19I1u9Q4DoK;~?!uzZp(^Pm7SV$uk|h>YOiMJ(%|(l7#jI-@O&Sadwau<t#T6K}MO0g2*xE5zqK%^4=XSK6b=soT7R&R+;!G+e$R@FBHbtgOYn*ahO(K-qD<cmkW12Ho!iuepLn~_7Qvw(*lB&=|l2T1JVwsIvvVoP9+J>OgNuy%M+Ng?%+DVa%SkzQjEv*`~Z6%P1%2pYuwu&@T6-BnTjjdxEjbbz+NK#{E4WQ9lv9>KKNkyW@$r>c2v5|!lV@9!7k=?Fu-@f~M@uKFjNXk>D=C1ws_qRTLUCp(}v$Saqu~Hc<V<wGCMXEKjGrO@>8(NsEl0_0WR!x#cl$g@OCe^l}qOG>FHbEp!SwS+U44S57gv^UcZERX9-mP6{mcw>tbry|SP^`vk%t@Omu~?z2D8(_TY8j}-ZLucD<(tWv^3)%;!<KKL@-uy96<KY5WbGRtGA_~;vWZ(Q8qsV;V`8jU(G{__v})QmO8C{S%La)ph>IHjtCo#pL~K~Lzu(TcivGDjopiMptZky&jKVFfXslaBC2SOEt+q63jf&A$3vESOEkRf-R?S-*S_%zVgwbss+TCP?RZ?0iEkR5vFinw?6hJana@R4LmHAyFNn+F?sil}}QH&uKsL^J`#UyR5sSswUwy41&Xsr}jt%9mGv68CE1(Hn!n$bpRiiU+TnKat5TCQzywHT?HcW#BK+hbVU7SXn(jcCY>TE#}$nnsqS*i=T+tXeHvP{!28D;k?tZAFT~w%aN}A|oc!qe@mav9=6pR2bOXYKWr6Nii%MBO)_eNJ>LeQjCmgV?|8FNk-BeKoLTs)D476YLzmgsMM0f8Ay{dS*(;%Yc@)lh_cx<1dP<hK^X~2u^SeR0uh=SGDBlzYei#d+Zx(TQWQ!k4UhVBN+iI<(KU!=jTID{Mnz<bO?s`!B@L5lWf?JIv62kN5iCNAj8QW|no<-3VlgJ644V*yX=GrMHjSZ4vr#rvQ%uZKNt#63Sk%^AZJQF)NHZkBY+(_KB&jhGM%E=Lr9etVpoG*EOvW}gn^sY>(wShf8LBo?n#r_+Vri|Q*fLEv%qG~NWSOQ}w#BrY2r~(0W-*e{w26wASY$?u!&H*S7Nw@kY-ufu*sN-4kkl5C*o{^q)-c0Z+Ks5HjZ|i8HpFR4Dl%D^f?~9u-Ei3cyJ~yqd2PQfblYteXxm2D&g!g2K{7>>qG!vVUGv+#bxQ+ctY%bOR*<%Wir9-(YAv=(+hb}oEo3CdX87;(&wTe{q87o7C6O6E^=!nlLN*fLD6vVSZ22a6wPfFV@+?qI?=JfOcg>#0)tHlNH5+6rL{Y7@TWcn*g4(5QRk9Yurp=3OmXs7Wtke~X*xIm{'
    b'x|P~f%@@q8w3oOoq)-)2xopCXuz5Ci$1G(q&&zF?a%~FL8d9Z@6<E~N3N>uoNm)dgqN8oJ7>j7yD@$Unm26Fh%BwV6DApM!+c8*H3Tz$cHYqluY)fQo-d(ENi)yBARI!j~pi~hU%`_-vgw#qYBV%g_q@bYHwvn=fTB$7}l%rVGXe(Rq?z~%K*pg7tn_Cu*TN_Xov8z}jtwxQlMQoF5+fj;Up+}Q#jwUr>lxr0gCf3?2);6(f*e2DjB{rbiRj}Ar(YDo1g4kOq*jp4vwG~lqt&Oc@gGSNwym(S=NJ&;U#;6pvXttUy8JeLifMk@IlM-5KNub6GG^WWSY*iXaW<?BXCcw64OEQ}+sZDK=B4)}5CpAS4TPlDUicJWSts28aA>!$oH+OeeBTyzxlzv_<yfj8_8_z!ZUgfB^F{%oDb2heNYBU=bCKVRj8+}^cffb`;R!x&L3Tb43$hBi?DmAH_09q^*S}<u%t%%i-qKOzrteFXxM7NGn7RK7ev1=N{SlEJ-Y*1Q_X`!@ROJ%gG+D5}=DYTnX+J@4tl3z7DB%1?jU{+?;f{nKz<&?#!*eNV+Z7`7wSj-ihDveo++c8@+kUJ4ODh|r6t7_RJVoD6A6}HO8VyTTxP;FZ<tjfTxv0D@<REDE!Y%2|0V{KSuZHg;Vw#iJ^v{V?hg)?d;Hqo|?7PhQf(W6+k45-+RZCKQ8N=rhMX-$J|Sk`GmYz0Q!M#PxKRAkmRD6LJJqiPbHDvMbo8Awn@ri_@7+DSF6T(;)6Hev`>;@e!RV@lV9R^~0g?aDH;#cY+au+}NGjgs2Q8JRRDqgjDbSeZacEUhN0(qw3sNRcp9NX?XyGbBh&LQ<MalSQ(bLlnuFn-xif#F>+1(kWvBpp?uYh>1l>nixV8O-9tqA{I(9v{6!1Dl8T<QW}G3s!GhLw8}|LDP=a&VrppEtftnIu@wfjjYTyqP#TJC5^QQV%}uH@TTokUXsTwgQMRm6R8_XLY;6csHX9+R)&jg-`}51qd)>5bTWKpBDY20wR*ErFB{VS*(z8rin^94#Lus*56&Bhu7BaTV#>H(wt+KG%jfSHXW-AR;*sR)8YGRB@Mz%FZwl!-}wNaI|8#bY8Lsk^TmZaNQji{p4ki`^`rqZJ|XF0&4m~swA%TqQnXxW6Cr5i@Zw2`r`jkJMfNUWuTn<U0dW~XN(WzWuztdS8)YY1vdVp6GvQqU=YqZUm;8$^`^YB38<P_2_@RF#;ZrphY{*`(5I8yjm0ZHkLgZADoo*`jE+QMMFmZB3esQL<>;H7S8wTO<iAwkX?dQLU*hlw(9TSc)_<86_lCY71zwuoy%I25bXq4YXRpWYm_dZDNZQ%7QHsSranUTPD_Jg3xSP6iXEeB}rm7vYSb^BGX|-jj@uZm07Gwgw&BF8Z1p}imGI7B+Z*@l8rXDNU||StWqjALeyz0uxVD?D`q7jqDe&>u#JMYtzylMhK-OmjhLWqTWVD?EtZ(9veB?=EkvZywnZgPwj$WtLt3#^RijNdWdsBn3kJndG$g1jqR}OYTA4FNHcL{<WTw>2%$A^&Y*S6PDl}ONOlq-OEo@mdQduRIg&7)bB5fNc)D+2+L@A`8t3_oL%|ND2qD>H3'
    b'wqqDtDhy$zLoG>y(MTzZG|d}fG$dlIYeqF14Xsl(ji|9eWQ{}`G+P=fO2tSTjg1>Ys5a76YO$?r6^m^Vs>P_Ws3IcR!HR=OM%IL^n<UU6)nihXFpCz5#)yn<G|Yz4wUV@K$WgLY7TQu|S&XV88M7iRXry9eVl5`s7>X(@2G|0PlGZFzZB%V&5ZOeqky#^F63weAwXAGxK^myh7Npc_VQ7q+F;TQx8f7DF8j56^qQxPyZ4^a~8(Ao^sV!qstXpE)HAPhxDu~$77B(|Biy9)u7O2@Gv4o>&sV!KFjbx3ev1rn2HCQkjWd@@ai&&#%ER`9Nqh#2@h}DB;Oxt`_+EZC1O)65*V@6CUkgY~bOD2^lSSn<sn37b}Wo9yJH4_V9$!SvvC^C~0$q}}V6iY>+2#8fOpq6Zjr6mZ+$&rf@tW_29T#=?ttkR~I(Ys3IDwAfKB}6N21ZvH#6tN~-C8RddvPG)+<PBKEzpTR|shaX#V5U`6EdKJAF$w$sr3-+;A+SD~6@T3ERkoFH*@V7ZG=e2->u$zehSY{-MIBG9R>auarbe3v&y3xHjdF>xT6x)c*?HFDO3mYR*xHhtY-&ww38=-j8x<CYW@I(AM$}2R5Th~8x@fGH(3?n_nWGkoGHN7<i3*Dw7{Z{_1!#&;+Dk=@CdN&zQHyMAOii>#v5PF4Yf-7CnX$HmL9`X3%`I+mHnUho3T#Z;HN0B2%6{tls}Ac1IVw!aQlyymfN{Ny@@>tTwMhlEQKcfIM%#GT3l`Bv&}lUmirCv@6q1<OqS2a|VKXsl8D)}<ODaQR$jfGJ7Bwceuu@RMYK@H*NvM#hqRIk6tZYP5l|?a|My44wk)nvQ#ezf<5hBY`4XA}7rb<gAA{mfMh*cUXGfbL|B-$)kM5buTv5O4Un-&TU7?PT3N|HbsDUywnHK4{NHnb)LOl_j9nSxb~qKMIr8)g#-DUD<-(@JEG5uu7mjWIEhNl`IU6$=X~B#D`fX(+LZp-qy4DmH~ISjHn^kdslgW<{wfHW0>YF=DA(Mm1v=v|9pD5Fxaw29hZ;jhQydtt&<%h=oSf$&^EFi)uD4g#@<IRS6ij!dnGVw#-{vB-OB%8iKZ_ph--XG8rZ+i)={5no=xOY|AuNqiQQH2GZF}ZIunA8(T=zY*LKMY^=<cU|QI*V{NfU*vLh)Sld{(F={P~SuGV6A*~w5wo7V>HUgB}C1S=BC=IF<(H5<W(OX4PSS^U!qBhWoNSdQmX*Q#2nAVt65{;%&Mza%AXwhP^Dp1*IG8CfA5T-3{A%rRjBN2)=h{9l~(W6m~i)?H_09rN-Xv*4P!h#tV8zhx7qC&GPWmZJRX468NMuZ{-2^0+xg)EBzmNrBhlxTv?Nku56lGK_pMhLAjmMx8J%w$<&4FpjM7!z$q(rvaY8!2reVu>usqiD4njciquVvJCh7PT2BDO5{oF-5EmsM?K<v22MLt)$XuiD4+wBP|t}GH8TpA+m!;qfE_MsEQGaGff*xEJTV+MZ52t!xz2VGLmM=q+3Nvv7~00Vv5BwwON);K^q7&Qz%TsO#*<@nlQs;g4Cl7*wCS+7^D*#Wr)#f2#rS4v8xdVv8cqGYE5F)ZA6yEv8zUAv_)z*'
    b'44V{1tW;ZAsM<CvGKw(O8VzbARgIvi(W@I9V-{sw7RJ$~D@CBTjg5^Oi&Iq?rdBpqVOYg%#bq|ak{V3ZYQ`$H5SWd&G**(N*0B{cMzO0#FlseXilo#)(8Q*-VyZQZYQ?it3dU5VYBtTQF_lKKila%aWU*sWjbe-%HCVN@Sz)y`qf&{qtXmsmBtk7%wW&2pl(B+k7L6vPl8D<ekqS)~Y&DH&Rc6^ugtKL4rex7;DMCS#wu@4ju~ve{f|EsRHmIbq)Xb(CS(S}Ks@BD0YP41@iZ;cxXtWim#?=<pf~++#%Cu&Pwy;Rrvl5n&)}}E?)+`ZflTmAF4H`3SYHf@~ZIZ@Kv70RtRv{p&wksCe#kFHqNd^jxwHqS9#x;`7qhvK`)LSUYMq3HCHmp#UV^v6&#i}aSD;0*uDM+NoF-s(rrU=C*tYa25M#xs$HEAd-Zq*WYB~6s7wo_|cQB<0yqhoDaHfS?#wlNcFuwjUeM%gl2!DC^QDp{t6sZ`r$s%tev1!=O@jZv#M#bq`PO@e}(0<#j@Op{Q_NlRIUDwf3C1gRB5(ql|Q(WJ{wlF_vqG%1yUvIQcESg6vKi8e6IjH0YqsHRj~8jVeru%bmaYSh~{Rw=e3WgAv)QyCN@+Ej^^vRgHZ*3w~ERvA>=Q)b$m6i}LqD{N$`Fa?C$7Bw2SD@LPgHnzY~5wuWhiZvw_wl<B8VglBUqN@hRC}m={qhnh}jarKpGe*?5GL2ZFOl+pwO}1*ltj5yY3e>3zD<!neS(YnErYgm>Y9!f9L9Icw&9G?=YWl5QwPR!^v6Dx3*0s|Zt(ffM1#Mcjq9tlY0a&qAZA3v((YDb~8>4MSh}f(#sH&7h7Hm@mn+izS#1^mPa>msnP;6MSMYPH+hA>GHtz^nplN2enZCF1coJI>+BW)TnZIUKblMQ5uB-RUL1c=FKW=OR(f=nYxvNl;?=Y8{%8YC#C83-g$h$50@K-z4JELkQ)5Sa}jvW<y?kxDU<NtFU@ZBbp?>0@I_V+ACcrGi@~EJI->iyLUwKuA`I(rXnK$*9<|2^5$zTN)!8(G*!C#YU`ZlW5hV(ohkhjInAqA{e7;Wj3vf8Cup*sI?X<#RZHMLA04QQMM|LgJRgSYST5M4W$y)Rf|~Kvo@0(QCnEn#@4}OM#i*8)CEx%B8o8pni8riB_yLwNYGWWRS~ctmP&|}1X|UxYYCH9sMy<TMr|2VqhiUjR9Gmin6`|YM5(Pw8cfF7wV5VkD;mi}rYk~h6F_Wch%(ips|B$|qKXZXAz5Zfrr6qx4AwOj7@CqylF?R^NtmF~VMwIgB(zqIqLhG}3XNMNrp(($*-A@eYBo)1*)5r9lC;v6Yi%196lm5e(I9P+r5eUDsUv9C*w&f}lNQ@(sWMuVYQ!*#F{5i@v=m9Av{{PTTD5JpGFWJgtQyi(YK^ud2FbRuVA`UxZDUq7MzJ!sBWO)BW)RU#F^HLqXtAqiWF(m~+ZHngDYnA43Mj=(ZL<cfX*MjIRkalw+hW+3#R|=ZYT31HRt+soDXUi4qhPFM4NWG{+hJ`5vfA1vvQ4VARba6et)ns{4KP}hA|@;qqGZ{mGYrOzfQv;`SgKZ41XyJ&2{55b8ruS`scg)v'
    b'Vm72!n6@ghu@Gw&wGAvx+Y*rtp(&<m5Ta6w!n0z~)M8kzYi(JWRRJtzF{^F03~jZEnAnPoR*h*bw!)hmP-SLQ8%e1qt*J(>u%<G$8k=P{QIy*&0*V_H8n&fvjT*60YK>ysV!&;-qZSQ8w#8{NZDQL|RBW3T#k6K^v29sVBDEy2p{0dvkfyb(MzIwpBV$IfY*y3}OhhD_L8TKS5=53&Hr2AT3SzLPBr+QdK-OgvDO6Sn(XFZ}hSeKb!zh~1xZKLbu}K?Htq8(eHmqvAaxHxBf9Gy!F^NSaHE7Y37}&IGpp8*zh$9%*l8s1OHl);Su(mB56-y~8GfZn5qeyMBqiHP4pt2gqu$W{~8a1OV)}oD~uz*#HD$Gk@(X?v8Cebz{WUZC7wkff-5u(Pev=Ob7ZDNg5Y;9W+Y-(b*R;JBBnAodDwvA{i(FW0KqSn~OG!lfyvZHDg79>*?+f5oQs%&c*)fm_fq9bjh*v7WhmZ>ZzHqne!YAvHCG-!iTZ5gv^6^V+HH71RdYAX@6R?NX@w3`x4D7B*nHe(V@6Cx3)X-KVvrbUgSj8rVeG>Z+aTScg`wt}LfqQ+sPGSJvb3KR<2SX)ME6rn+F1+2=fZLOKLQ5H3|iWH1gnyA)|U^Hz|TG-nfv{50b+7+{EGgDD4s$*86nl+@1RBc$cv0AZhVp41-%3Ee8#a6>=gH=f=Xw_o2#tcYmtWyjrX^K*c8bq5VvTT?@+SV<g)ooiFQ);#=V6A~htW;5%Og6Dtwo0KTO}3KJV-_geK01WejELD-)g-Z~)U0X>BwE&##;nr9v0DUfyZiq9^)qZ%NVbe)K@qhYU-#RllTAsLjY4TGSp!(3L8=lW*(wuRC`(4t6((krB5NCLTNIRP#Zj1s#U`<0)rzRmZ56hoRcNiWYJ$XKHp?+hBGIjq3X5w=7OfghgKH%l5w<mDF{Le15m+{ju~i1fu^VWuVyLwmqgz02SlW$iQd$zhtZb304Hb<*T8m>FNi^D`Vxwryk}+V^YX-$wrdBLkOq6U)v2CESA!6E%TTy5=MMk!Yv}o01Xxhfcq@ftf)X0d`r5h$PP(>Jx6jWOq8bXMSZ3tQ;2BgLc%&crhk}GJ_EE{A<qfmvh8jXf+k}_a~ih`v!EX|P$jD*b_7_w^=YicOPwxXhn#-fvJCZxvE5s0!{4YiG8+Z1ZFY(~bS*tMBS1V*CRv{XroHh|dM7NW7Xii~K)YJ+OhSlLFInxzXHTTxin+BD6jlqAzqY-Glakr>9L8YPILHkoOQ5^7CsO*V^dQAr@Qk+vx`RT-5{TSZF7gu_!|EwLnR1+ZAqVVI*5q)dp>MyVvMWY&yEi42h1mc@xAj3r}ICX&C#<Y=*tG{Bn~3P^)c+GI4t8K#YCiLxYOQxPc}BO^(Y(^Q7Y!Zy^%i8P2&rWm1;#T!P;D4SJ4*pxO+2GIpcgox6`GFfU^RGUP~ZA=)lQffs4wvB2`TE#_@jZGxjswhe<0z*uiB%o?#kfhexA&Hw7H6)a5YZi*dZIIDou_aj9C^VX2Xxl{uk(ilNM#ZF3#(<?VMr2HuL{Vs<NMy4Vw6kMWw1!GHVHqS^jjBZkF+@f~GQgTmG^wJJBF2qE!I}nS8Z=WVQ$+%5'
    b'jkOwSn<9#uL<N&cnP|~u#fW4KQ!+qdvnDANA)whJ#DomN8buO_nAprpT0tlbZKG{KWC=D*kd`P6DVP|d7Fi;Jg(*=2hD0=I)Xk-aM8ROuKvNWAgD?>m$yP8Xv954~1PvsD2t**+BAJAO%2^FX41k%MNXk%<%0;oFQqVGuDM7L@43Ui(u`?+VCMafz#h^f?qKGDvM*eo{D4@kgu@w=bkdZ_}*tRQ1s~c)87O_#anHZ?FYho#sXxO!jQC1lrt4C@!DQzayjjF9?Y@liskf~*5#B#D55d8DUSJ>X{*+tiCAc`!2w9Ji$+BBt%lTeXjj71wGX)%o&AwWwg(vVPXV|A6(eRo>Jm{mf!{HEsarXEFvQJehT>*NM9GTUeF+PSM*6eOc0g|Th2mF^OD{bRB7d%Ux>%WhFcsKvI5!D7fIlSZtY6d55)L{e&LNQo#VYt^?6RFXDH5HkcCjL|g|Z5Tz8OG`Adw39_j8f3{9qB5k$P=jbBn-r4M5mHg5EQ-oVu@Z#Ig)j?6Ax14EQE1xGYD*T(+AC0+6ByC9-XPT*6&B{nVAPUoW;Ti{FU{mHzV@}_aJk#(?>%R*q^PROC@P5yTT^01ZL48eQMQq7W?I+Qw=|o(jgU_o)NOLwqZP5N?ssjk&8|kFG-%k8qBgWzEKx;R+hbb>DvGoTVxlp!o8H|F`qwmH#mf5O`SWQLzFzB|aK!6H76`?PB1Fk6OEQYv6^*>M8<B-zs@Y7eD>6-trW8{ewrMj{V=1+5LbVFarZHGHt+A^arlhTw!A*;0DehL)UgHkgvva&sw(L`4n`LHJn@U}+t7u;2mzq_+aTC?H?Xwgwd9k?xTWT7zQEY7+WZOw-)*{7?sy5VZY#UZAmZ-Lbw~5=dTU1se(+y%IsAS5<u}DPNrVz2CX%lKAZERanYADUCD`8Etnt-EXibjexqQSP>ELO5)*ohjpC|204W}|8`l*G2xg&3{13T&*@+Qe#&SlenXtZj<ITE>kQ#w=Df8o<*QF;x{CQMK`{b7-P5BC(aFku!2L+p=0o29qU?qIq{&i&1M>)f8=tVvJBV4NTRQqAHEFZDVRRsJ5d+AL|Edmeeb1ro&n-l~JmOQ)y)aipnI}ilnqAOKqguHchQXWDOeHinLIcts2<HwG|r1tZW*@m9dLdZK*AcTE$UdBE)KBvni`$n3EYrZ4)yZV`?zXTYnX{<!H8LDVl<?r7JO{MA)sdNj6Xv#+KPzQ)(+ktqEgDTNR258feiO6BQArn@r7OZB??0*-5eusj^LlTWqa_t%8-bt*c~hBG|UAg4mYIiLq^IMGDxgEgH*7AwX4pYjE2}Ws1hyH5#Kv+ANG@F_C6fjkb!l8qu-_wk@e4l4NWfN;aXalW3)FO|7j_w$`*!wl;%UlF36N!BaM&F|8Cu39(T|HrUi+)q=*hrC_a+!huFBW~?z4QL$}ev|CYV$yn8_SlZf4Yi$&nHjy-iuvW<xR>q>qL=@Ru5v{aMlGvKnHkA=ZsihPlsT7P+Q4~>xLQjb+b7lC^p8M=P2hotpgw&<H?bcadD~S*uY0RlBL>33ea|y;{7^gEAFC(1E$A&zzwrbd`LPI1pq@)uXxw-J?W7{0Ww3SL$mN0;_Kv<}*'
    b'#gl4=n2gb&%1vcWwggUEx<!DP(nw{2YhzH7)V3nnsF<k6dbz2l1YnCY$qOSaX_}%+xoce%AX-S!*tCWzC7Tm9rpjR;H6~iiMrEO6FtM^=q)|#j5u(~OQe#O7jF}0DTgKcrr8YH+kk~9zn!~$tHK@dEMK;vR!h+I9(%TBdNm~>Y#WifqtSfD^X$^$g3u5z9U6NL@M#7B6Y&9sX*ve)a)S}p5a(0&0R?xPTTUaY?7L8dGSgp1#8nZPD)l6(DSTieQWi>GD&P|UksLj|=eW~V#)V^nGzTmH)Iak~-zVvyQ+)HIEXS=aI)CXw`J7MJ6*vBN$ZK<h-Rx*N^qhhlPYR$HjYSh|_1{7_IX4sH665DN?3QF1mHmZh9TWKv=s}@aIEo^LR8){>1SuDbg3KGRDY$-skjj1f#6x%jYlr~X?GPca7twU{CVw(!a+^{)qhqf8W8Q8@elV(1KeKT#`rqnBGEtFQkCdB!nU5#Zmn^S02u}az$TPoVNiL#p#OJyY6R?%${MYhJHXvHSLv?|b%wFt8^tu1X-Sk^F%W~~&JQEi(os@YYvC9};5*p|k`t*Q;8wp%H(Y^JklX3as0+g8n#C|0T)17eoK*;Q<9R5n7HSZvg6)v=nflrs}*EmkeI!GeuyyjHg`R?VuJOl53V%u%woCPuPV8pfh6t)p$Rs@T=OHn~RIM!;IpTWS&%DX>#E#TyK*TMemgQLwh!DQys~fm=mwBDO7*t)#Y!TPDD^g|#bW4Wno?R>GS#7_EhEiptEPOxl96SQHsR+KS9-U@5lLt&LR8BW%>gGMg)GDYm0xgAKJrTUgREG+5gkD9EZUSgX~zc-wPZbDKa`v8{^Hv>RfG*xM1dHj=bbY-%xR)r(QA%9Ps$jDjRuCM6;kHrFkykrp=Re>%3gvPBW7*e#-?Rf(0eT470~lPOeX5w?vIR;D)1Q)W`5N=(%hT0t_bNed)RixNR5OABK{(TRpO2(*b(28(2*rY$4J+|`S0$q+J%HpLCHTEr<yK?^Kpl3}(6X=6oe6k5c#g4;B0RBS@Fl-ef2HmcaIhS6HmrEFDf*#^YBF4EaerLjiIV<^gIs@SH}O+_;rvu0wp%%Y4_Y?juw5|+l>QVVJuNNW+S%V;*Jqiv!!s)cM&Wer0$V^cJmjIF3v!nS7BvqzD~dv(@|Z75PH5>1p=)mu>v?Spb*t1+2It*T6#v|=Mg8&p(Ajf`y?DG1U;Bx;2sst9P3BR1HJX|hSOir5=%RLxSB#G6Q~V6C==ZM79mkwICuR>4fx(@{jWsx^wH#@0-0XxnWPB&LY4rDEBNVOwf6+8a{Ytu2&nTEwlSP{ypqY}r(x*+8nL6Kxo%+BFHN(ru#}Ha4-eQzdNG6hzcB6^)d`ZCaaUF^RU(RU2zXQHVoYuv#jLj9A8s*tJH+p|pn7+NHHN4Ww<cZMBWIv1GQuG_*#nCdAFCsKn4vkSPN}s>351i%g<6u|;Dt!p31)l**!&kYdv|kYa|lM%Ic9rij}#qCWlec*_;Gic>aFqc*CnQ)L+}6lxV3*Usu<3R?;&V@a|mjU_VLi)t%xZMP=bOrvFG0*PvD%kQ1$&?SjO*IzpS^6_awn^=U#$+2vsDMBl2St~wr6?UU#'
    b'RkCa$t%^1@w$+7f5;06DQ&w$Q+Etq?V52K$)YX&}+Kd&As1(~q+JdpIv9*n(NLXVC+LUaTz$LY1l^ZCk*cQ;+YMV)HHdVIDt(2{4Cdk-{O@!FiEsc#9vo(rBErdgCYgAPhEty8lNZUn&BMpjTlxeaxS({c;ma`}n4O?pqZHn2MLkh;DDYa@gv|DW%G+Pn0ZDQL5DV0Xl+OTA>#Tce-rK?so0HU^&6lz;$VlA{{+iX@UBU?)vfMsK5qh>V<%~+v|1#E3blWkP2khGwgv09C58jEcjqOrAN#BEryLqwJ~A{tG!V#YR;YeuxC6on?%Lt@CYRija&jS*<6Hmee7jkYWjV^}p>Ew+f-jj{!D=!8bt(W0?tsM?wn7&L0k0?g5jk`~6TMyfX2jBQYDtwyb4*)}%RWX7RDw1(Eks~Z~CtZNd+62@gV*`y*XW~ETsRk2O2n-sC8)N4qwYic!<MYR^NTSRRZ#f_|OCao1vMQJf;F<CVx(XFv<Gi^0vZB?*SV^9KsP^x0K%|<9wV-~Y*Sj?ct)v&EhODU@nvTT6`ZH<DptR^*;g0R-Im?4u^ZJMAMQ*Bzs8&wq*M%pYvRAXA$)o5X3QM6h#l@`Pi8)DWql1n6o7O}C6ZDu76DvhI7D<+Mo+Zu{YR0NS*1(~5tY(<%Bkj$k4G_u&%D%jg5shWtkXryXpkjWUJ*Zz6ejm@^@wW8K7j9RosT8OocMzN!9gs9rdwlIv16^*JbMQmEt6eT9c1lBB687)~gXtf%~(rjx$n_|>ev1>-m)fO>SRxO#aRU2)rYQ{FGtWmZ#t+A|aNt;tLji?x=%+<4MmNwC9H3_yV(Ta%CWPvI>x~&GR!m+U>Y^?nK<1yPCRs|U$SeDebMYKh2L2W}~t21J&Rwya9)NDx0YHM19RBf>kl0~t!Y#NOvsSRR{8qs4@AdMxXYbKLx8&u0xlMqx@v1ryUSlZUbwhL8E&}~e%EgI7-&7)H^md4ann`%v{uwurj+gRIEW~wPD(UF#nSk{WvZ5Fj9V_GQKhEc3VMXEJ2)-kF!+GaKgqiQXzSTvY5v1$#d+LL2Os`sv>B12RbHL<msU;ApeHESczs^)=6l))d>(wkhlL}^VzHLsrbyjG)FDx+dH$y8R=im8AW7xk_zvsO%`dBcLFg?kyxHu$=1MztC$*)3>|Ft*t(s}|X?sm|LXM6^?4QG_Cz8s@qx*EZ(X*u_>YtZY)2#Ti9dMG}_AqO)aez=*5~qa~<`7({DSTWFx#u!fCMSjLE`+LG8Yv{9)dt&-GONU}&*w>!g>Yg4cDwc)9nM3J&)Susc(GLpr;?hMab+>)?S?c69zHs3pS1XC6Ft^}46Gx^(BX||bGW|QYO*H}~^<#qL>+j_x9#4s9cLnWb-L|Y*U5lq>>cWOi?GH=)X|37{CeWMdfMQ8bbyNv&*Kfh|b;);K+xRN5C)X&#WkkPpcV9v5(kf3efZmk%|%ahm()GSnUv39PWrYpMf>p2fu3Epf_IwHn?v{{-Kg!+>p(y|?!g`%kxQYvN*QqfszL`Krtu_lvBEMpl>WVI$LFPER^mFoU`{JsBQD~YC>0Qa#Gqjx-bDk90E(YDqt5jL8Oa@&oSlWL+WEhfg=*dnc>'
    b')~GfL3dE$MMxuh5n5NrSqiGeiQ)<;?S}ol=#+zFjD$%hKQ$%dqHqecR!cCM_Y?~xD!)gtNRy8uP6vnNzZERXi6m4RPLujh1CK7G7Z9vA<W^B|Im@90+t+PvPlQt`6b{l6bD5?#s8Mf4FF_hW0Vf$>{wxHFflCNyca?B`}VU=rbK*ls%MXjT2Y+BKzs@rK1wN$HMD`c&T86wKtP-@g_+ZoGe6ErQG0yZR~+M<hM4O*tV=Xti<Ce)hM3`kmyv8dXaDq%)Vt!=AmZBj#PVz#841dnjc<*>?awUD(4s%@28$)y#T76b}rQmt0oRi;}jGcc&yP)(HDwy2$<w50v_BBJv{Vz6muHYgZVY%-e+Q!{GJM9q(EVaqe<9JiKd7_DuE8MOw?tgIPLsZ2Et#?;NLWet>DC9zt<whFD14QQ3MLsqsn6Kbu1tTrnJ8yQB-iCL``TU0wqcBQn3`T4`m0VWk$EvdCN6^*rKq^*RNu~TF#U|UMiW)#L@N|t8S1q{?SrX<-_i86&&*tRO!EsbI$GHp>Up-pNg)ljyDZ4jF(uj50qd8KxdO{uckEt71l3tMfq4XXuXDNIaO)NQsYLrJPWIf}((qej&cv{p*zOE5xTd$iV#XxO6GjA+uxt75h_iEP@~R&A0aLX3+DvnjBwR#O=bjcB&kgJ!Ze4UL_)<fbXTxf|H_+0@mgnAW3Y#Rjx(jkcn!Oi`4nZNF|`bCh{)orB9W%P^y3Q)=^vFf~ZUZJM&OS+>PBVMeX7OfZU4pw=oXph`B{Ehddh74LR6YBngA&vZK4)vZtOqn_$rw8HLlPxiVPBE0Ilk(wffxp5N~l++qBJGSPsV`LKBDM=efkhIM1?GUI*A*wYLS~jd>Yb2!-SO}{YwSt?L*nUS#R>qK)_BPy7YS31M)uJ@@+AV66ZCF!kZR8os6Eh^tEt1&UQrMddU|T9xs|?SqGnUMy+PiJmF`H2Y+LE@7kTs>TErDARTR>YN!&N1%w${L<Y=Bz|vdLAcRsyyP+h$f)tR=R>+EPt}YHcXBnYF5_7^Y&F(HUE2R>M}oYSc#CZLw;i(Aq6)7S!8Xn#GJosHE03)FrhAY^nx~O50^vwYK$bcF~MzTLq-lHMO%FQGi98B*e2)V$rQpMWV5>G>KbKD+M!aDmK*FSY-gF+XXU;!DzI~#-nP&w!>2l)tZ@<WU;bYjjbB1V5ZrtDzs~2u>@mdY9hsBYOST3fo%<0wn>^sD3fNhTO}=xCL2+)ifk)x%yKc36-6;okOM8LH7T)1u~?&K%|UHmcUx7UqQ#?QWK9}ok_#JDph+pU6s?U~uj`Btd%}n9fyIMXY?8B6VzU*pZLv*~zGGq9wwo$%y$#65wqm!}YAG~OMWW1EDbK#|W6NzOtdh1XMSf&EHmfw+8D`eC4Qj?zl43!vX4_LUP-@0uTN@U#ro`D+)K&{jZCZ?E5L(r?tV?FKW{sHE!K$jkrlqB}no%;wtXhD{u`QX3+ih7)6_vJ7)l^o+8Vp+%1j<WVOs2?~u^LlVMp>kaw1~*DQAtJ%YRX$At7xNbqE^63T5Mw|VXJJ>3TCD?B&Ny*nNw}Hg|%xHZAi9j1#E_!R;e3AF|DZ8q{3LF5^Tk(gj*_DtieNS'
    b'Y~`Es+xoNeX7sUITQasOu}fGy=QiKk;{Ef7Su)9$O@xZ8RufsRBy6OWY^KFFCjZ>Itk%(OtrFNwz|CURj6?-2n$al(1f<Z4X4#`rwN#@il+c(dWKltDD>PZK8iP{<6c$FSVm8oip=D~uD`^VG#*B$;7TQJ(n5~K#Eb`n~+N5l(HrldmKX|UuR<W#o?o(sVen)Fyw8l^sS%6W3C23a1G9tBREk$W1sYFF-3eAc|VOtt27}GS(DKg5In<%6+My*<eu~y9!Xe>%r#f`LENsX-*sy4NXi+`rp;A?2cO;NJTX=O<>Oi>hDC}^lsqiaQ(q{?k!B0{#?VXBR=s@bGu(OVI%uv)RUDAqB8u>J2gZCT#&hb-ESs|MLEq)BF#sfM#erc*^|wQZ=yj&oF1V_Be4wyj%`2P$TkZM21zSvG@7s}jm%R@n^|5vD>>w#6F~HCt0<HrTB!uX4Y7PcRLeC9;1RPQW&PyQ;0BHm$9aUv=gsUSncuM!}ZaF|Ao6T1~7)i$=|a2EtUERkaaSTP$s8)RC}l1+{3kTUOLY#FlECLe@=-Wwo10u@=gbKq#%NGelO~7Rjj5ts23#7R@bUWQ@uMp)xU67@;v*#@kV>TBM6?*)}C@Erqm_*lemnux+-++BK|N#bT(fMOup11cMtwR<<UhEHX+dB?`?-F)Y*xD^oJil@_+lqN)P5jLTXqMztE1wKSO3nS`?`Ln~&+v}(n*jF3_qgIKmzGTSnvX`(jSl|_=ptkI3JL`IWrXoSoeD7C7^YLhcYu)`~CQkhMrsUn$bB*4~-Nf_2jwFQh;H5*vTh>&TfTCqlIS`t#xO{uckA%NL3SkzTAn-(TZZIZE3ZHqEZrVA}<F`G~tWwvdam}0RYMAaJ7NrfUSN@kL4CdQ<tX4Gt&WNk!S6j3I`)Uq-r(pc7P)uI+il8jqw60wC_L91GYmb7hcQ4v(h6iaQ938b@IP}Uo1pjx#Rg0TuRnJUW4+cl$Ngq5*cEv%bc6%#RLS&<~6pvH}qQj-!w)T3f8m8dHitx7i4Y^{perL+rV*fx}E7%13PVTx^vHmw^b%V`x`5o~OgtY#BxEgHt8+GS%_O|_`nLQEA~ZL2Z1pv0|e*flf_ZKGpbYep(IO_s=QN~>f{Ygz~_R;aO9+iFH=w2Io2MYh#ViZ-JP!)VnNV$^L$v13WI7HYsrnX5_w%_NNswoMTgGO}qjXpyGS8i|ELu|}Z9w8En*8IwRJ)K(~}#fmYCNYs)gv~6gjnQfH_q*hBX+XgUVR2eBNTSlvDVVasuD`eKp)XlJrZIKul(k3yg#L8`<nOKW0jV)@jR>s)HW)uyTvV#@2D+=2twpMIQQ&t6LpsiA=n6}IcHp&d95m=*2M%IRtCdk>f8i=tVn@L+yTC$r_wuzOCRBG7TfvFWOA*Cv86gHC9ZDg}rV^-Oy!$_)ai4|j5#=)al+ACX0WWlskW?EZ7)w3H^wh?1(j4=@s#VpiOwP@6(AZAo-!m+l+8(_@>(wbXJHEK1sBMmjEwUpSgsx6~hN~1*)WX4Mx#jKi*2$-nG$kAdctk#=lW@>7qOHj&e8dYXSt*oI|EwUQ2V{1yq2_`WzmNJ;hDij!|lWdl1DAgLWXqdGU%7rs!'
    b'3PD)46k`&E#z`W`h9suNjG{GC*=kL(Sk<kH*)u9s5hAv!78Oz!wupo%#R^#4N)@)o)SFOh+LjYk5>QEoO{I*owk=jh(_?K0#bP69D;rs5QM79&i)&G~!%anM#cORAv566i&9JO$tjTO*vbL;kYhu<b8%EWlnW(8|(KR+Hs8Ly}v_YzcR@7pQ%FIxs8%l#l+SuAF7O2~8SrXbUYh<d8TM>&`+Zx*v*sZq8%}tajrcoj_M%x(LDx%vq2yIQ3O{KDk(^0lo*d~_CXtuVLwvgBc#?@IhV{Bm(HMT0E);8Nl)NP`)ZEHXl*3@b>wlN`SG;3Q$tx>jRF-)w@La<g#G_j&INtlH(1ZA+wG+H&H)(X<iv{@q>v7=QQG*&ePYD+~)Yg#mHTV#@`#jvR;(Tfp9QALf3G-ZU+QMQe>5v`1CZIfFOYeZHxCahLAtrnD{V%98UMH(u~6vkE>jMO!hw$f@VMvbk4#8If&ftc0^w8$dSt&3RJ*s)t#qO%s&5o1=3TDDVKi(_E6iq<8vN;P7w8aC7z)M%o`0bvUpYTD7XZD}o9Y@2GyO^8<3(N@7VhRE7Utw<)ct7;nsX2DoxV9E_9DU{e{X2wurwrXsXO9s_jR@9qFY)WhfYGSo94Mnz%CfY2UQL0FoW=P9Lwy4^g(WXYVqS1{bEZJsLRyDL3l{D1IgHch7T56=Ns3RK{Y?(Avm4j0)u%J@es70)%#cYj@teD!fP;IMFRYA5ku~x?0S_>A@ZB-V*O_d^BDx_^@ZAPqX7Ok<QEgM$KQe}Zat*ZqLtt(;;ky}D-M%1;I+RaI=Ky71GYa3Mt)-|hG)wa=SD@G#Bq}aAeO)|?U#A_uGS~N{FY?@6muxm!t%}B_ovrTP~)omD=QHm<tNG6R%YKTd+Y*nyZP}tS2GP6}yNwST#GDR{$vo&T&C0lK!nW!rjw#}5r*jCCl4YpHk#T6xNgJRW;(whdwM#75N6ofRC)F>9R(jlpZW(`;vrpXj5VXGTfX4$CPvlVSojG8iSi)%%rZH-x|Hls^g%3@ilR%#})TN_a|lGv8Usx7uw6^*EB!)B~j+EfZHsVG9xtul>8tZlUvZKBa*Efls(MH^}?QBh>0X*QEtw$v+XgJRYTYS@;=vo&K_v8as7*t0Tiv_WfaM$L<9tctdcqGr~kTE&gAWgv@Ks*6@MT9atSvPPn<m1@LD(za_9Qfa2FBU;3jkw)5KqZU#vB%)D8V5tIPjZ-4ACP<{BW~rN0X-bGD6{3t)l45B}HrpDcHk5>#ZH!i-Lp3!msS9GnR@yYBAVWf8DJ>LO0YV1aHq^1UGAwNYkY<JyQ3Y8<jSCnOQ6nrOX*7f+qa}=Ljij+g6Ic+GlE`S(Y!$RZZL*MU0Ys*@O{hwXRy1u4lEq_8vKEb^nX#y?jLSyaNVH={B-vP{Dl`frB~ez{F|{hiux%!rDO*OhCdQdtQH)zMja16mv>G+En;Rjd)f7~1t0vgmi)JWnqZFoPGc|3PttGN4i(3}jQ8GoX8&OhP&6;YXV^%hp+Ll(VjMlM|%oH0Hg%ymUu#qecVw+M}$zn(*wV6`QX{uB-YbeGREZL1r#@j0~O|6pISTd0&V;W3~gxG1QlTo7+MAX2om4ccr'
    b'7E4hS39P0=H8zY))ujbx8jWd*HlSA0*wL!CEn?WTY?&0cP^2-ojja_MZAP@DnM*{CQKMT})f*;^8(|s=B`ZNFMy+fsVy%{9EsbPNVzy~!*{G#sVM4`9V^p;XV@#<u!IT?CAS6*1O@=a~SfZ+k)TYUrwjwZ<4JOet#G27nv0G7WZGw%fG>jz0U^O-|EMTl{m8%&|vn8^y*-fdEVvNaPrB>B#7L7EGq^73KNs*-%V-%%?jYc(M*xMCG#cX1zF-$a3i)dEOwylV^sZE1ovug&5i*2#Bwj|p{u^U*mvo@mIBGzpLqP8~LNfKy`grGB96jNeM)N0gQ1*%P^wl%e^Gh)Fdg_P8)XfV>78B<1SF<F@{irQASS&U^SXxg^WXfrCtjgShpqO(O5#G1k+#Wqc(kcwoCkx6Y#whBp6Y-?I+W*ChEj8P=DY88u0A~Kj(Dp5&jg|<bMDN&*kD9~$CQjuCrrHe#UMA5aOsYojoQ&P5tu|+W$rV=wNW{H%k1q@SWtlG3<ZKB#WCIr@4)mu|j3~fxB!qnDk%S8(|Nj92=3ak_rMjHk!Y>RDXHnnYRQKd6zs~a}P6D%tgt2GT}8k-QC7TTq<n#@EEsx6Bo%xguXX^}-y5gG#}u`@v`B~qfz8!BX4tX4I$ZKGBVhMO{!G{S&DAxVuS!81`ALSmY!Ld6M1CX!~VM2!S$Z6U3LZB%G1)X>aQsVJ#}W?2$hQV64LR7qmdnW3~PnGCXF5|YiC31u-x)NO4fiAji~8j`7)jab<+NLnJ)N@bCQ1d?JYm9p6x6KI6SvZg~Y(TzeN8f@BDYH1@zqElLJgH5G~p+jaxiXuRy%CuICRxKMwt2R{_APmVVSk)}Hn;B~<W)(JrWDRCe*-SMtwyY}Dwy`5*qgs<pwvDZ%)qo*pQkhManI&y1*h?gqv7)ll43@=ZmeVZQq>8Z+LY7*jX>C!mnT2Ao6`NwUMzq+mnT$eFj7-!iqL9(C6j_v(#U_a+ZKG_|)~3}+C1}w|Z6hjX)-0N3n6{wQ$!R5+G;L^YYg1^e8e2wc8&su1SfY%fwP-Dy5^XjVTT;ziBGx9=v28UQ6@_hSkxFcdWLp+fB&8Z{K_QSeqaqZfMT&%?X=vKWRT#BXGDb?XGHPK(ltr6WsM^uBfof2pSiwxiNS3K3t7NgYFsxc)kXFoUNRrY<q_S;gtZf;n3fpFot)wC~N(D06CACQvCMZaoBTZ~;VyOzut0uM~Z6!8=O`@AyRjf9JwQMO{CA3R2DYb1X#;Zo!(;~*u!qHgCZ5r6Em6)<<+SH)22-UDyHME$ew2ehXtQ!+aY?N%GOxZIuRy7K=wn~F*L|LYUZA{q8nM~0&qQxy(##C6FP}-Jkw3VR}#0F(zDlHMJO{PrJ+a}VsDWRx~L8@A7O${NHi&~Zw1q&ldR!oYGV<R?_C@otW+ZC;<gHvT1vueW>Gb>?|HmW5m6bwitViLxyL~XX3n3S=#h_uaFHDubfgA;2e#Zg-t(YC`R4Wdl8Q%!`{#DIn(C`qX;MzscJlQxY^O+^&T6`~}>mNrCMG|iNnNVKddgsG}Bks}EZ!V5)ZZK;Atw#`kmX$+7A%wlDt(OVlx(^VFxtSvO8+NA?bm9WW;Rc%FW'
    b'O{&?j8&M^gt(z+f+XQCXnS~fDD8i|+N+POFZL?J+Mx@(d(rBVHHH=1*+iewAHcB?dv?ke2Srcp_RVA!zO_M@eF$`K}*wtAO$_C11D_RR!Z9^%F)tFICD{QS>1vV`OMYfi0M$=NuY&B$=wiy{9kknemP*sf>)h5vu7{&}yq{gKrv9{7%1*F<7MyWQ;+CtMb4Fua8Xe&lh4Mwvy5vb5xCId}|v72I4%|?-$G?=2%v=LaX2^(VCjFn?sQEj7Z7TX%yX&`B`qS%dC+Ksj~Q#Qdx1xZ#-qa_s;V`3{~V2P%T78#*S6qw1a7}U*d$(Um)HKSHDBUT_WXw;h<V-|uarm70XV@qV1)=L76qGZfsjI@lAp=pwuN@+4#F{4SbP|1=O3JX!Fl4>@snvJVw!i*6WNYOJzK}^&}qe-MRSf*5{l18?ffYoA|MzS`R5oAqUN*gL<8f1(!CILvsg0z;lqiItXRNF-x27^Q}rJA&mRhf+#nK5b#ElF%cLWvSh8Dvs~%3#wfG-9wLF``o}TG~q_(QU1yB_kwin?`2JXlatwYHV3anM*<#n<Zf}S!knU8rCdZ8rq|1)f%x_#A^)7RT4~1Cet-RSt?U8ltM(A2sB2<N~1}pC8XOdHM1!VB^oOlY$&9}K^VqnOwpl1Ft((TrJ9Xurj3azODRDMNP^Q0R-)FV#TlDQYZ#M8Hi|=OF;ZZt+a`^hGb~y$NgF|8DAY*VXiZE)h}yCgn5rm^ix!DN2`o`<Hls!hVQqqwL1Pv&6q${(AePdlBWX~U#5Tn;qGpjqY(!}aYE1(~Y9@mWW@#iC(voOs#Suh<ByBL!DIz6E#Y9_UL`2JL8Z|05i$Y988c1Zu!6wnHQL<nPO-&LNQkk(P$`!IBY-<vYD5GpyHIl;6qgzQB*)672Y;9KCQqe^uYQs@LkZQnMG}&O<DJo+zv1yT}SvJ<mwvq}mm4exkCaEOBFsKoxS*0?YMx@r%R*j<CO{`I|sxoF|Hk8R^vYIWj5Stqor8T2gF=j(5l+@CauuZ9A!Ky5n)-`EKn;U5;q>`y&NHvOMD`gWl)rB)GEvCjz2vI32$}DWuqHAcPn<9-ewz6ziw4zp{8*MRSP>CBUGAm6o5W%RL(XiOE+e|`il`&LRrip6J6|t7oGB#-`B+Qh-GSq5qHK^7~#<8+uXqd7oVp3vJwveJSDFoS?+J<dYCMH@<l5Hkb#xSNvP>GbWt&JKZLnuha8(6lcRGKz6#Kb6OlQNAKvTVZGtZ3Aw2HM8jtVXbmX-y=QktHKZh|+9qZLmqHrpi#&jFOGDWd^LJFs#!wAq?2mrZK41F|cHcCM*#dGDMn-MJQ@0)omh4qP7}ST3MoNB5NBPDY6R~hGdE`nAF)ckk-izpffEf8m%VQHKv+LLeXkXwS!w4rHrV?wy4<KM#iybtSPG^mJ$VOvNVOX8p*UxZIsMyYX;J`royXYYb6HK*d*GD&6Lbhg=%7&nWofhM#kGC7F$*-go_lGWU(T(P_2p-+Z$xDrAq~-GQ~!;RRv>WwHC3pVyKfw*4txk8)ynLnl_>>tXQgMwk=7cV$f{{w$xQop_#JQjbm+FB{o$XR9jR^%$p*sSrsPIt1@dL4QX3Ztce>Gnud`v'
    b'Gf|0=vl>leMq({XD3fX}X+n}vzy$_K#c4G&Q6|dUH8v||+f@~k2Byrc%&nADY^63+HdZwl)Y}TRWfW|Jwm>ze$|bh36>Swwwu!J?6>V%Sh+AxxHU`nL0Lev-6{|#Qim|jB);8N3jZv&?QK~kv8)=EQ#?ft<L{YYx8(K;znnsfr*xPKT#>qAfsGBKmvW=>>m1-!>TLMLGn4@W9X3b5qn@twfjYCLk+iMoKlG?`5T4s<I3lz<>D=M1;v8u}zw$$5fQXy0_$*9>|Gb)XWHl_+}mTjb@kj$Dbv{huSnFVUtHY(bKOf9ObVYN2Of`vu3F<Um4+Y~l1K&DNrM%7}m8Z2W78K5IJwvsKTltpQpF-FB8Z53!{Y7MfCX$_<{%%uUEOi)#ADm84Z$s~x{**1}wEfl3_)nM4Q5opA1t6~kYv7oADlF^AZg4T()p^9xPrKK|z!A-WNY6VjxSlY2cvYS}dvq-8c#Y6>Ywl=hDQE1r4#wgU4T9P)#)NQD=k!)%;NLt%6g=)d87%Lh^Q8kN2iqT^cw#AK1twoB(7_G5t#kMxunpuhpGK$GoD=|h;D+O#(iBT%rt3g(yYAYL2sH14x5T<2qEGb)7Widvw2^EWMV_Rs|sI5wE6k>r}G+P>(sfsom8dim(s#_#!V`RxTi8N}7h_Xuws#L`qjTAC7M8Ke{5o0uswvD7V)K-j}Dz>JyCAAHNY^!Q31y(CXVlB2bR#_pFP@844K+tTW)=dqSgtCQ8Y}&TU6s$JYvnW$-O^Q(46sfdLqiS0sn@y_PBG`)98z|YeBW1N~N<p$((NvZ(wyj{RYgM#Ft%|9Zp$lqJYc{N9Y-%u4nX!~BWJ#n}TN<+32G&&DHK3-*kk&TX)@>EFR>+%dni)d2p|)0GZ31kSRg(hMq*U6rR86+RinPUSD6NudZMNF8R>Xi+G_jg2*;`^;1u<2chNi8XC9_agV;Y97Oe<zWvRbIBHrTB+AlQYnwW)0jWGdKNvdpDw5*i4gsx7RMt)jA9Xw{<;BvF9bs<jMLW>&>y(TZXtQMRJgZM2mZHrmNav22TBRN9+T8rwD%v|A?IQLvWQ%9Pk8ZB=Ydfkm<w(F<CXO16TQ!YOQxs)<`#Vy%|LWK&^VLfC3!X>4jRu^U!fXjIgYip90ID-pJgR+^f~qP8dn1#Dqj5}PEZ(l)A#SSpKRY)y@d+JxCqW-DZ~Gi75@g=`cyR&A?eXxeJRwp1f%Dz;K>vKu1UlW5G5txSwzNi$~Jg=W+!+gPT>Qr23+OK6)CwhfBeTT^1Kt7ID~HDy~;wnJpKsY_t<NiMSrV=FR)CMl~^8I6sLV`FL)V5qBTt5%k*)Dp_YHWbrL17lSb%_L+CQ!Pfeq?l-#8X>Z2l+9AuT2U+}R3#e}YcSNAjTx{@Xx6l(rp-o06qGTwG`7e_4Mr%mMMNPO+huLAp=)Z)*+8b%lCldXD{P9ZNF}x?N{d>PO^DWH%w@918AU@)3IR!))iX@mT5B3B8f7DCNvV-U(zYZFn2TbPHj2e&jFDo~QB6pgtTQnJO^u4$v1*kxic2)AAx20cEjEdoG(a^msVWUhWrCHq$x_=0TVo}*H5wC9sI?_+7$~M1v{q)+N?S8oBG^k*Rc#j7'
    b'+R_-ZTN@K2OtdQzVkByW#74D6t5IxiwoNF;nJuxT)S`s}TCEuxX4(j?NmQbyVA~anQBrMStp$roB(#<)HjSC3OeUd_(xC#G4PiwiOA$1R6vHq<7#b)cLt+G2n3Ew;)fO$QW~@k7vIS;_nWk$Mre;)awu>4`q*iLgg%z5!Bo>BIn`GH7Mxr&A*_&FBnxkqpDXp6%(QOt>Xxd99WSK}<v?eVxC8k0qGiK9SXsrd5VX#VBG$h2>X@emZSv4BQHi~UvtY)H^rc+5-5@m_BNl;m}qMKVbCR)ulB}&GM#U_TDOjSmUCfZFCOi-rGXwtGPHIiwYYfY`B0|h2h$WnzC#+jOAki%vYDHBk(W|6YYQKBM5k%>bgQ&KV%(wQ;|qErPXC^IHZkt{^S(nO-nXj2O@saBg*&6+U~qzNVyF#rsr1sOtSl*S2>A(jjRm=Kf_Flb<!M43V)nif(>A~G0BU}+{L5FsW^21$&PqF9A81S155W(gq^N+csv(nJ{qkTRHKFx4%Hkf0HW!YK$cWwo)INmfl_she7wDQz1<dDYsnkdo0TrE6J@w$yDbl$#jJ+Z$FhY}To3GD!?jEtG9rB`Q|iQmSl0u!w6yY}&T1sMey$HrO>r*(x^MN+6b*wPZ4sB$cvi#?+fuixruTTWnHkSr(Q?jG{!WnJXo%(Si!XAxmv)#wAj)*=kv4M50LAnK6-SO$3_MtrFV_hFWa2(l#X8hPG`jH3ey7R#QUOZDP@5EY)dJ8z$RQ$+WX+v6ZGqjjLL$lComj38alFRWik!G?^8kip8O{v?*#eL}?162$XAM0jPpXsVymrTFkT>m{!@PloHuSm9?{NS)wJetWeuiHVKiHfmk-xu*y-e6f<U~Q!{C%HEhkZQy8?y#6-5KQnn&y*0W8ZmesJUYTGoavdv0pi6w1`n_{s-R%BU7whI=-##=1IO|03qjA)fLY-H7o8q}J$YFaa86m1z2Hp?c|r8Em=OEHkqXq7Q-Ow?&0jN4OYR@qrB)MRO?wpy`E5=%oYS*f#R*+wfS+F`A&G|C%786r_yTQtjQZLMvH$Z3rz38fWdZJD91O;*!vn?<mtnx<u_tz>Do*rM7{jWW=hOcZTHHdf8BtSHsAR>s(p)f-W?S`xOV#jKXp4VyyPDx+<UV<}^5N{GoO*0Hf-(nyBb(oq`FNSdPolVsB?8(5`gB(1jDBTS4@imH^M7RjokV-ss6YRVc`%8N|evlOHeC{b;VwxcPgViOx#l~%)LY*yPXlG<$`D`2GBt&uiW4U$&Ut!&VRtb|yTH3eqH4NMhGD{2bcYRsi<mZ_S=)>5X(sjNj>$qBWvCAQYlX_D2JOJo~Twid{?RkLYZYTIQtHf1HX4M9w^L@l6}$y-gNY*n)|uo|{j#Wrfd$r#Er32ln1V`3;Mv@pS&0X1xG7SS@>Y@<_Urov)2n%e{x)LKAhnnI$52CHVWjiT7pS}CMiW=xvMQL+Z6D@z4RnAs{UMN(qaXsb;$CbXosOGFgXl4+?}TDC@r(!@oUOJpgTGBYg1ZJSjxEtIWAjBSlkw6jD|L_rZImd$Hy%~q|IG+5Ha)J8-|mQ!s;6)emqqhlIkkP=E7vsT8UnUuA#R@TgIB&jsTW~9_i'
    b'wkWZxNTzBbDQTqAt45}xnKX%{QVFKQNocH_WYaWJ8bLIr2y8~om19(jC5<6UMImfPrdAkigc-16GGM`)EvUAzXtuOe)|h2x)>|xUF(x8KO==NqMVOGurqr0VG-_>=ZILMi%t*G;ZA{k1OB!scYL>=J3?ZhP6ii6PD9IR;3n*b2pv_T}Ms2dKFp`a`41u;Nvj~VKtSqW&sJ4n*B8(=QgvC{vsTSFxHB%C{QCP;(+i7C0Wo#y}ZCc4DvbHM5Eu}4_Es1L-TE??L&0|m`F-&T-mfG1{1{zqlmZmkf3sY&PvZ$?Swv<JSBQYwP#TlqHn@|~8hH0%~t4l`P7TC5Lg*2LJwAyW&GPY?<CRPy1Q8bHaiLq>y%W1aA%%q!WqSI4s%5AZ>X3dLQS`^h8lU8M#%`;YJQwnWNkdrDl*2Q2bwl>kUmWb9P1+5ig&|__q+hU_;RhhIxm5nB<6^M<S6@`Hek|hx(sHROJWlI%hDWV2!Ry37p+iHVbC9zakv?;7bmS&AuQz;c~wHcDlMQm20g=WeTY%xN%mKw!q!dWbv5gHR}D@9{Lv2CgfsfLOqsheojTT!IaSkw_{(rDRc4N+<^YDzL%DlA$oLR)ENw3gbNBsH>4n>IvEg@Gp3nQLN`D7I^6%Nm1AB-tj7Gi{AbR#GLcZL)<JX)r7kMiiin22zV^tkXrCHJdi3wX#%M5vv%9q-v5h*lDzB6}Gfm(WclM#iccol_r@<XxQ5(%2qX1j40GeO<A)@+M6;$hSaR0(nerel(PU<+iaOtB-p0gNtL3_NtLpuLs(K^R><0zGgDzoVnmeMiCbeOY;BFROCc$0D`K=%RkVvW0f|kTYA{qQD`l;$R@)|M!ey-+V_O!%wM{77ERxu^#=|X^Y;9!HWfV53n*|$ND%rHNESj3KYDuL4l5IvdTO}r%X^oj`HkC^Y2+dhr2FlwTQyNU6p@oY`XsvA+wX9KFCe%}Ewu0DJ$y*Jp6wJ2MGQ`5QlUQ1t7M5C7W?F(xGc3rn5e-Z%wG^!egKVb8#9Cm|Rw}lQwW&2^G{~rpVvVfXk!+?}u~~}Rw$jzGDWn-v%WEYvSqUa;){9l3%LbI%ky_MDv}VO)QEeq#7{=7KW>K*vHfCt4irRvd)+sY6%&oRbwP;qQ3M`vaNVLlkFgB)aQwdfxR&1?`WNox+Nh1PlRBKfh8jPmev5Lmj+M6kqwjpgxWo(k039T)IVy%N@wU)KDErVp(V{NQ$ShWSMWVYBfMl4%VsI`FFG-@VB#bGU?(P~MfO)X+fRz+e17?#-D#F``u6sD%tls2@nDYlB4ts2p6VUd<wOpT)=(-hSjEwvRGkSjG{)oHZE+bCOUkcn9=meU!kNSif66KS-vf>{hEHnhxELp38RvcgQ+wxxzj%1buE6iYJG3rTG#loo8Dmf3Bz#+a~HlxA8=B8nDLG-gcAjM*gCTWLs=u@pk4Muv>q&1|VM!Vx0Y+BKn-wIo*1Ns0zg$|-EwEk-LA)R{Gi*^?sFkx7avgvd>>i7eD?TNavRZMHVH(kQ0Xn>4A2B-NBtMTIkLOp>f^jaY=*OvKryl|*5!MOA97+f^}5j3u@$qCt~V%4G^>Q!!gIw%Z#>QL@=hlv>nVY(XZV'
    b'+iEu1SfW(L5=&~@D%n=SwGi4hswt~#89|iHO9Dk<Efr|3wl<AMw%D;-BMQu|vYD|$%GqfevlQD_3T0y}7F$*ora_I1Xlad#qeZc86hVrmDzQ>+u`^5!Xf>@GwX~+yi&e6~R?RK7HqxM=5;C@;NX)9*MB26l+CyqpS~OE+wxzKnV%igAQZ|ZJTNcqvG81Vnq?oj+Y^1G`DVC_Jt*JH&O@Uc!MKfYGNwyI-ping}jfpj4trS}uOrtS0(n%=FDM?Bs*)_Bp(Y0e)A~R{Ul4(sMu|#0XEMU=7N|9w|+CgJr%S94vG+9kzXs}4xK|^a;(o||Bp)3}m8)~hzp(PcWs|MAq4Wim$n?$xNCNTxEs}`CP%Oti^Z7FRe6pAc1lAyBKL8?}xYKCI8RjHVXO&b}OsxexVQL9WM28tC6YNaie3Peg~O__#imNL|96wHj$7EH4nB{in4jjbt-QBk(iV?tF46r_Tb#SD_MMvG!Bl*I}#MWY23K|(eyiELS!Wvwel8fBP9wNq<k#bu?jO))TRwM`^bZDVFFMxdhxqA1xlL@b+7+KD!-W|@%I%-d@fmQ-0*i&`2BRtsq?HLa4$*+phhTBgRWnG0)JmeM9>)f%SFnrj<kq?*KQA{tFhv{uBL#<2>MHd&NW6*3q#87wkYO>GjD8yS>QnV42hTN=wH7{XG^X3a20B+3~G(59Gev1z6dqf9``M!`}LZJSbU4T3htv9OZb!)>u!GE&23jAdrnjfNvrX{MCQQqr<2(Gx|YF=8nw$(m$<Wg<}#GLQ|K2E>F(OCX~%O-Q8~O-dqJ1cNf0TPtjeVhm7_OC=agu^M3mDGEpl7SmM;5Ts^?l%rzGG*d+*CN@N~FewsDVJb3)FhP_wj2ke-0x>gDB(X`DQISR>DJCe`$)rXyLNFr~WP}vL2&Bm)NJt>aLJ^E(FwHU&63LSaGiHh<42c!BjVV@W#I0?FuvRrz%4@N5h&Bzj%r>NzYc{J(2GrXXnpu<?nM$^TQyW;;s3h8yfuX5lOGz+Uwm}uB){RRtD;7#yZDTOn3X^1oTO>l-pw?NnS~gm?4OVE{F;)dlsT9iDX=PxN+h!@NMMgr)F<Qm8G{}&)w5HlNO$tf2$t|=ktg9^6B}|Q^(=4fxZ5m4&)~pLg(`k&+Xk{(68)IpkT1~5CQMFbytz%<o6G<(l2|;W~n`Nw~n#wj-F{PAbTVqz1z?uxU#KPFx3l=7rRx%dWEZ9;krL5GeHptqR(KUw218UY<WJX%8Vk2R+RcjSBv<)*_)V9%<p(qOhn%XsCO-NW<P)%B<Fcr0}v8ps|luWkS8*EV0j4LZJ(hZwN&17QM!dj_oG>XG*4K__SqBWwcF<7fLr6#nkF_~h?Aj>l>QYvFnqSDPKi!`96Ce}ttEriCTwI*oLOEX&{*t0Ye$iqz21csGh%}TbW&8f9DqR?0cn_6bEOtNW7meH`5wKWSvG{(wSiETn<W-8k=ScGY|8nLReQB05;TN`UzZLnIh+Lmces;#9E!m`Fuv1Hjcl(wz26-xv%#-^EA(-xX2f|Zq_lvdj$YR!sfZIMD`7F89nM73nl)hujVZK;t-jH=i+R>Ng7LYS6Nt8Hl(r6kza!c=V83L34JH7$u{'
    b'v89!@qO{3vRul;}qRj;g%rsb*ke1Ag65A9S)v_wpWo#syLJhSwR)$c@+Ek`(m72C=FtoH}S(902m6FVaBGfBQV%El*iL*qSim;j?X$e+rwh=a_rj-n}QMIUsGiJ4H#MLkg+hWwqD2i)JO|=^nSV<CW5}45<0T5djwoGKSmc>bGG)72DCSw$qBFTi?Gg&l9!VIz~YzEt7ZDplWQZ**Vie@uP#k5)_np<09%55YmYb+S3){UcM8&qnOR+g-g&19MsD4SaplNQOe79&<nl+#peNTQ2uwxbqhrkIpXv4)J&Yz8EVq>Wh#ESaQ`q>^PVTEf{tn_97LVM=I-nS`~Cvo@1yDrPEDWg0C8DOg&GX0f6mtwmH(w6!$@RBWu-Wr9jI8%+&HRVs^Uu}D#<#HNh0tWd;ASd~&5h%#sjBVt-xNG*(2MnhSs(M71#8VIXJf{RjWB$75$YiP1Tjarb^WUaBYGFwTu(6*#uY|=p4P-L;SwQNLfSlbe9vr)BdD`v%P%BB^HZIf2Tu@$UhqK#J3Az8L7HrjxtGPccI8x&h?ZB$y?D_FEv1shfwS*uf0O4w?^Hmy=<)EiV*F>PYT)EP7xmfI9tTEv>#HWXV*MYhmeY+EWUNwuw*qhm-=)q=J)8AhfnHr0g;C{r4#O|h$1#V}J6Q)K|G+igtRwvcLUQzmLPSfbHmZKD;m6j6#}R$;4b%&oR!g&Is&Gf|i+u}zGl3N~h@#W5^a)lHjf*p(Po#z+;iwQ6i)suI+e+ALI7h}oK|i4#$bgF{e_VJI0P4UHrbV`8LDqQ=@wWRloTjGIXn7K<82G9-w$(XAE)tx>eakjM<eM2WExA!b!T%@vucHiC>A3nq#r#Ty#I8qtzi!x}Uc11Tm+vKtAlwQZV|6cPmtmekm_Vm64`vX<2&TFf@ev9hpMVOh4+#TA7$V5~N(*sP-p*xOd4SgM0-Vxnf-M%K23Xt4xFk|K*>iZ-H%(WKN-F`-0QiqV0nrlK*Z(xtYPYet$QHI&5~(?+D)DIqN;X=5`QB2j3pVobA1GB(j#Ac{0hGF29WA*gDSL~8|X)w2{68jY+}V%D*?%33zY*us*Ch5}~E8d}*CYDrpVP|C$%qDI1-D>kO1D{94Ht+7BUwko#9t+J@vn=2ZzTWq5%3|1J_Y6{p^)tRZbWelt}Q!=qzY};xLOjB(@Dz;Lsh^?z)Hk2D66iq6q*4V}>i)9fpwGk1kMm4qtVoNoOEf|wTS+gvf0W&HpOC_vU(rg;B8ws`nsMgU|OHx|H17u-{)s05eO(qp;mbGgZHf6RbHrN|bn?y?5rAof{2`Oxg-AI*osca~&)eh7QArQ=oQr42HZ7Na!%urTIl-70vIjq4_xOe~`|Nj6Ocvan)srK)?iUQaG2dy6LA9{VekGH=2<F|M`)mv|!cilSQLHA&9UB}dHd)_7U&#!rt?rjEysZCa^p8LFCcfHrS^1j%8_dD+%>*F;(`+-0Kq3ARK02>$p000F503IMRP;b6kHtScrd5>$l$zI;>^UbXF=e}(Cby~I$J@vcqr=I$=c1P7UcXy9^X_(&boHVw!?t6EqtF3L3wz_Jik9+BXF9Yhqb~&}{wZol&r4ByzxwV<h*U$jjcK`q@'
    b'){z2()|5W8U|ELQtpEiIYiMe%Xh=ywD_Q^olt=&y7uE$8Kmcjz00W><0lVvg^ber#U><^d<-n=|KmY&%KmY&$PypzCZkW@y3KReUstSs`SOS5ffG7)QMN)tT1r!2+C;$KebuXYD0)PMj0003H000000000U*cG4vG$4Ql0H9KU08jv`0)PRbpa2vA2`B{s001bU8UO$Q00003KmZZ|002+`00000A3y~@fB+f*4O49)^bbC@8(;ubN&`&*kN{WL(ux7l0)l|^Z8fj1rzKXIw%RPrikiR*02)cA%LWR~hzg)kqFQ9yzyKy;HqxX4KvA{@1$qD)bTvUh0rBGdy?d|#1EZiCA2uT;nXPP7LQ2h%TV|D(%-cXE^bG)^K&9F2+-oY$ngAFn5{8z|Ya7-I?ATyvsbB#>1yQwOwqV8qG^+qMj3{UT7=S1!1rz|GC0g5HQig+8*#M-QH33RPW~rb60i;z$m;*{A2!TKV00001Km>&gV?`7cpalUy1pz<`000001rz`Z1poj51!ll&QCKrn*^*mk#-u1ILrf?(11Kw2&1F_&00KgRKqvqO00jU500000003KAq5?n#qXJX`pfn1yYAZCbpeTqG8U~GwPynG2NQf#4RYH{_fkJ=*0G5<k05T{50062e2?_uKYz9b*5>sndYgMoTrABNBLV*e>1tb6f00p*&lx?)DTR;E<KmZB~qibnE4Q*>$0c^=w1e!^rg$YwY5@?czCZse0CXqElsM>%8o~bBN3P@<sO-Usb)P|Tw3YwHenw0d^G-M=@y-udY6-hsOnS#PpMPZs)jA;s@qeies08kf_6_XL3Z`2Jk%F5Mbku9j&QB`ffnv79Jjr?r9wU5nWqGqYS_IRUhe_2>zK5JiP^Cm|xZx-UZS2gjO%HYV}ZNWkc43tC^#UpPkb7D=gT`jqd0)|OZ833sQXFpRWPR*C&w@vZ&%uVsqWXUA5_&<vC4sTUcHD9c(USOf*!X9QxCSag>@&;f9U>wL5h94v>`y1Jt+dZ-2Y^>5Lyzao;oU6`5y4$AKqikd9xq#b96Iy_>0V2jZ+T4LAvP16bySXN@d$<*BouHkgF(YQC*+8wmj)rYi#%4$(42)5RG^(PuEexX36)@N_YAV!QMWV%6+gRG5)>P9|1sRpKF{rGp+KgmPjM^<4%_7z!){QZZ2%^PAY#P|KYz-u7DG@QW*$m4vibXR`jTB21Y*vulPyvHhY}%6(HnzlVs|erkU4dki7{=JzHqxj{F=@3$lr)vA3fl_ItSOa>t)*;9Y+DjG6>V0{wo4U8*)vl^GD=9J6e%?;>enrUNeNuxO+^$|G+T1zYBtr1WRa9&jbKjh1}HRb2j1es3k6bz7=vmmnTo8GPcDguD;T0+$u%ag<8ZNJqiQz(I7Z3@p%n#+(W7X_HE4}%<6Pal>h)h&N)kSG*%?zpHZ&$AtU<NT%^Mi1G+HAjW-LT)L{bHeRy9esGEixoT6}JK*(sG;H8(p(qS)0M(OD`rM%xi%ZKDLy5>2$0+_wuGR9JvYlJzBXAXY{ZKw(hwNs*|CK^dcMWP+1Gmc(rq!ZxawwY05`v_xq(s3eFhV_M2RHFEzJ)zXa<BWToOv}ldCF}Bf6wM81l'
    b'$U+cu)dhj4>SFDS->f+gIhB4I<xXP2SriY63$vuG%z<y}>Mdj9xKS0~p7d|5TO}JBx7OV>P?3$VH#N>{%Wg%ZXxRMQo9kTBt8e%BRp!Yhv94}GjYU4L+R+A0qKihi^~p?_p+sVV_ua|ykn=i{1ws-P9$6byx92GQ#UEi`V_JJ9w43bbApq1OfU*#PcY-zt71Wg^gg<=H;GcW!yoZeE8deP{!;Emx<k;D2vr|^0ip(C%`)k>6&bq9{sbar4=8GHM(tE1vDjLlMmQZ4e6;z7>l6*)`@`Q)x0X^CPYalye8<;5tDq(3}clnbOskW*xf+B~$SWH4JkO$?|F@)tP09Tv4l1eKigP*QLSfEWp2N^N4NwZ{VnWQ5tHt4~W8$7dYpI^QWn0W$28|~6m=>U;surcgkXK~;Q_ex7?L-R+mPg+;E+U$%;4tr~~IS4{cwn()CW+Nv(9<wGI1c6bLcsl)L`i5|Bgy|&R=MPfNZ)jhZaXGs?x+D&;0AnIj%`KU2F|d)SWU@+ZLbg*@qgoWLgJlx1JX<`8(oqs*HY%)uC<8T?9&NRD6e3ugG*c4$?_SoHR5djUiX%yzG)?uoUTdjM8KY`IvM5TUL_}bt5^5;YOpMX3gIAx<|1SITfvhBz2<;$aok|$V6eVKHzyU~NYDtVdfkcZSC^L1*=Z9E*#O^7J<xL`WB;+xyC~lw2k~(`k=0%8-d4Zk0Tqif}AMf*-q%XFHXVgdxtqJsjzb{@nFn1mG3+;v=eC2Y7^VGwcOo5Nf_Nx$#7DfUf#y}KHzH!hd_A;o=B|PN(tM9HT#fwI$fU*zgN&feyaQSn$gVr0(Gy0u?3hO84ACNdn!a%wHVs~C-kP#$4-puy6U%7<VLs9Aw)=n6#Uv|vS@wy&y6g8r;BFk(<QG*ar(GyWJjZ|o*B;%0lWw;vyVS%e>%Z7RW=$($X3}UQUvJU4o*lG$&GD3jBLdt5zwUlL|j8jlll^BMZB$!q8qkUf$y|SmbX(_jsdjZgXS-ngY!do*a{#ZH{gpF=>%_M0;un|~@R*dEpR59sF%59G(|53KyN>EE1L{+GwvQ<V&n`Ac4Yhv1#(3=vrY_=N<6{(d}Xxfb$Hi|YhMIvoxl9ttsZE7MY(X>X^qBf#{%36bCYZ?;_(gli2uwpe!GHV*7$*dS4#6DX*ft*?f)O~Xd$b%JSn5@)!I&5Bcp+VA{Z5q^DVk$O^L0K|wjTVz+rfg$I#?(?p5hg5}G+3aqAwi-fiqUOFGS7E=tC5hXg0xuFm@^72A<ogx_`3INsiP54MM+*@RLELcX;o!FtO;2Pi`if00IViHU><py>HAB*b2!2R^hvFdD+xv-NUBMDw2*b><-CCM#-kOnO|>@4!Zx>?nks-PAkl+-T&)$h#<^VCHHyYW(JS3skp*bfV-+cgM3aLY!r-tz-eFP>r4L^6nm+f>SM%#zzjSS*MPe#8(W6t>avPhSz^+!3x|p77PPo9t7gF2gf#1FPhMnkJ5lhVG5S|$bqJkiz{^bl2U+!m)(oGnMf|)j!Qd*~fUOcgyu#q+zjg?C#*((~Xk@el$=A#%BV<jJ6zrUY7^G4S;-(^XxeOBxvSSr5#>~EK>z`=iRzqIg8wE1ibw8n-+'
    b'MPSH9kwFlu^~0+_WAF2DEF#Gb0fP;s2}FR-+A=X#XP4&yEu@%cHVY57cl(zo2Uhfi@&WTT-+OrW1raxFo!YXvTg@aY>P~jJH~{QWJ<u|B%03;yu&IQ!dqcq>vI2)$?NT3J-b<pvGrWn~4bb?>z+{2u2bow_5GB^%_3O%ONb?4@TC`1)*;%i#PRiO%pjE6^#Xog+vnJYUsv}0pWTP8Nl3wmsN{z8<X<KcpWK39^(j~DplS?TPVp+B=G`5hIqJV@dN&EE;JSeAGj$~3&cI%_i(UTYlY&(Cx&u{ML9wZdn>x7>kz3nIbkT}g`QH)d0urTP<7$GsF8)dbl8vFCS(U<+zt8;8t&vxvRU)~+KhK%#)&)$98*aZ;JxrZ-YZO-xAn$ti&B+Py}IH%5-bT`{BNb9l=VqCPtTbaOyX4~tq#geA|``ZpA6+`L*G7J)Z#T~SE&;wBt6j-rg21Lb`Mkqm21>~Up4`}Na3PC}*zQ4IPNu}l#uheKz?%eiYyWc6M(EXno{cHp1%(m;h?DWePVoUYLV7Z;oFxt)f(C)(!N1h2Lp^3&<KHcwgS*>Zt6WqRJlZ=o=fExKL5eOKPMF3bukOSH0-uGT{KYXX(ZbCu(k!P}sdj01O<pl&0r8V5WF6Vz5898_GLZQU`z>#DOcdYTz7@jCe+KIx3p0Z4T9tQ}R;OIhe2msa}uRh!7q>@g~Cs~pwH$%5DxzN+x!?&iu-89KB3Jswj=5yO2b@tY}nWas%j9>vdL%Vy~Yce=J{lgJBs@-liY3x6}+t+1_4(+ULuWUJ<Z(6_Zp2w-CR!IDE1-!&{y&<&^@eIS=xSN_8;!s8AcJu6z<=!sl!-5>m96^=rR%EO<Z|4;SRNm0n`w0wX%=5?!5D)4EfK%fgy)WE2nn)zz(o0p#@xw24hsH~q8)s8Pm81t4@_W!5W8~tvm_zdk*g258&z`#Mog|mJp0kF!h8hJ+#+u0ssA+c(?<^z3?KOUA?c_vB;1J&2{plfj`Fv)Hg@m+cx904}o`g+*o&RV<i`46IE?eq1t{l8#hs$=gXJ%uCAL~qpq?g@A;g7A(aNZ}5S<lquHqaBVS<hEVAyAY0z^VD6b_H#lQDa+PN+FoBVFiRl1%gP41Nh=@?q#7OGAJ)v@2_+zN7R`;0Bk0B^E2VOqp%Hc?3p&^@V5f@ncJ84a!Dr`iLnSqsOHA#$ukzD%avT!vUl%#25g&3DU``&meixq&#yPDBhJp0+iLpDwyXxqHiK!kO`84EVP4=A`jaYo<eX$d_=LW&1sIHAffBGpmJICN-L<zl(VO>oH{~(m3#oeBOVzcET;!<<CSU^)0xtFF$e!)@whVSV4Awc#l66oVq>{+OC?FxQNy=(u2GSQOXKm_Atns;Pi&!S_-(C4rv+g)mv-fJrRk3U`V=ZB2vlQ7DvP)L5iY$|dEyg_NK+6AFD+%ZCwvLBZ!tUm!K3?s~Xe=usJ1Lt(I-C~NwX;7q#Nm-Hb_GyHsKl1ojMT;givv>f)I_;MQ`(qT%F<;GLDA$q(Nyv}Z0ly-GMLH(uamvnqK)-Ma*b>`+hb9UNu1*5tCpaGySmtmYu@RxSk!7}XSO=pvjsJbP+CmQQMFs*w`GO2?GMaH@3>!D'
    b'wvDHE8(Rdn6<8XXwHr~fLl)XBNsX*+psiMtv}!C-u|;YPwy|Ss)E2=NMXN^ID`RMj8$qp%R?%YG!L3c4l=ZWjtOg=6b*h1>?eTYHJgfx^-nvBJbTS0<QXW9a1X#$@Wqj@Dym*^emOWY)W}_5V>E3r+kgPq9nwh*}+Ss;@qWIu!%w#s6xRZ9NvP`1p*#nFwB_1*o6$$TbYx?Xv^(#26ELb8(SswlCz9IEw0lj3b4`l}llt-L8_`uzA1|lTlB1j|v<`Cy=B+JY4*RO~k$4nU_#gLx{3k4#`OjgBdD9sTxEinZZfm0=d5aA@13R$ip%&0@zJ*89aUi*<RY8LyFyG6IQ?)yuyR@DO9TS9wMyK7X~1+<G|t7Nto)wad9Hlu4%s>UdcMYL^HQLU{Nv9+;^O%#MskzfF!Bt{v_)^pytRT0h2j8hp*QW{GPL6R&KU-@g+S;O-gHnP2HX7vrtlaK|KrKL!sBFM2|wW)&Cg>1^8%4hOA5m96fLsK1;sxq{tp;<((<&wo7b9?7`xA9zv$_bs<4PI}axXx}2BxpCBC`uqrM#hV5UT=H0N{nEn*Vjb&+nTOi(8^+2rXh<Fkf9YtjD?L9NSb}_|Ha=9>b6l9F;O2{BDz`vr<!QcWzP3p9&#*yJB5Ng=8c0s_e&8<7^GyBB26)1lp-u7W>G~S^QJOA*se-%s=0HbX_G&D_p5w9_T~sNQBjRva?y%5jcHAbZHr*1&b7_B>g;W_R<Ue`i8W%j#*MZuRARO?n-OB$L2aX2EwpX1ReV<SZ#LMrD@CZS6^gM*Xx23mqeZB+RgH~gqNZxmW@A{YHHfXEts7XX+9OykV`9u>R?SQlX4J+CVwJqy)dtn0RT{8VTNRCs8c4>CsM|)>iqvCP(W17C35#GT+eX2)Myp2E6>Mu1nzowArp0X|WH#81ipHuo&|=TswXJm6D;j<6s^*Q0MPf-p#*GwQx>1d>WMY~brZ$Eb&fr_>xT6<3jYVx3i&_-Xi)xHowyE-V&5A2+gHvh^ERg$mmD^v&-+kFJCMcqeYGtuw8ZaS<+LDwaS%OA<Tw+;eqt21O_fa%})NE>v-#zSCz1O2gkMYLdYUQ;v6p>aoCw0mZn6@-0cIl>SR8gYTn;DjhDg-PMxw?gNzWb^&#H>f|__uqOY@vk7J>4m`gI6ucWfL_le|vNi#1dF6#zxdo#Dc~Gio}@4*pomIK*btoyT11%g2Ks^xyVr^s~V{yvm}KE#Mwzg(Wu3wtW`5;v<BHK0$GhFjg3^93Nj`(W`z`L5+fv-WC@7UWbWxAYQ`~EnSu-r5Z0?0VugstO^7Q^62T^_O|7Fv87PBdZEYcJTWvN!tp(bRV`><zZCcP`s?mvKBH2iR6E!NeX-QgHYOF?!YZKmMl47eBHAI?ONoEEq1c=)xMf18NMhLcs8jY(VtwoKf#iWW0d%80zH@mTOb5I)8Vu;0KSj9G!%)$mys7TP6N{G-ZvXeGx1j5RivrQo~jJvonf}}t}v5}HYuxQ$ere+GpVm2&-v>xsnWph_!;_0HqQIZVIvs)A_`PQzej4)}GU<|TE+K9e5P-4XfqgdFYs*R0oRyL&AqS(=u8Y(unjkRW(Ol2uH%*28tW-y3|G^E-y'
    b'6Eua4grQ(fK|*PyNGfE83u|bL0kbt2)-9rp1-8YiWo?a$wH2a^Y+}S>#kCc+LTI&(tZj=Cg0Yauqck!q6Im=YX=Z97#Y84FnV7cG6^cp?kkN^xV+jGVS~O)eRBB2KAtY*TZBQabl&MIX42-l%Rw<^@B#SI!lFBh9EHOmUtc{}0q_GIL3~ER<u^2J3YK;>cShkGVMxv6EDwL*@BM8VFS|ymHHm$K(R#bojRT$XSBt??YVhXDU+9Om}G?7VS*wu?9z+}oyQ#6$_qfxPv(W5g6P?$j(L{eDUL?Eb&D6=avi)L8T1~pqHCfTb?R@m4!iYc0qv@)cnjIm<`P*|d>G-M(oLrF&1f`rmSC|f0w3t=<_+Lo$_qJk)jg3Kdng|k{~ZHr{ljiY4HlomFV7LAx~WDP)An6_55Qc%Q8S}PG+3WyY=NhVOl1yNfX))h9%7L>J(i)>OtVA5K}Vv80iNHr2_HX&-L*#7$VysX!JxJa-@3NIy#A3h&+3A6ownz4Sf$cClcBQQ69re^$Eg$B3Jxa@k&hKc8sOzSHnD^y8JLY9e=P|>2T8e<Bvi4>%eWg4Z4B~Nk7oKhu1Sr>NeV`BplZ*skMyhV3Yt{b~9xs;JHN@;J4ro>QQblc+G*(9keY!K$%V&3lKxe&^Ea+6G~tfJP^*%DU$?{xd`UMYo~uvc}RoYG0Cl$ySCwXZeC#m(A8&_(6BB4~v%Mp(+d-LbVBRFc)U89-AtZM@@!Y7MoD$e7D{%<jK>>F%zK(PM0ApiL?*RYkOFEgG4kL|H_l%PS=;nKq!LGBa#!YbZ)>WYlbGBPoqBaxG9zOCXglwR+(hPvz5+B8jY}q#2Yi$GXo?96%K+VC|WZyo8dtSqbx-^|RkRe)tg6SazsB$)7L8!G3s)CLnzX0}S~<qM^k@SQpJB4$5-zz71y*D6%6IMhZxy1Y+AIwl;Pp)Yp3a^e3mIrl*^Z%l@~FuFofE>yY#f_6AQRD-eqcT*D9Rzn{YFe*MddWp4emwtF=?6hQkDM2r|CB1U-A=gj_ku5*14NQSMXY|c`am#rq#6GPCMpMBm(iIjkf43N||sMoUPbP3&b)R5U`wwqoEfNis7Mj)b*N7fjf@{2F)I|-#M9kkMwL{m9nu>}PZ3S<tpLkt06($F>T+mQ@qGa>F4P9+fb8p#wzivteN{Ck_@e8rB-&hF=Vq=K7Dnn^arjAq8RWX1w4v?&x)akxgLf&a9VG-jWi$@??G))(8Ro7n&xNctYFwdUX!xUXqrJBf%u$5|8#{&Ltu23BCnM#ODJtXpiBlSM^JMQs+a7}hM!O{Vqp>+<$x%ys^{zVFjSrVW(a1Xu#XQ}Pa&gkRL6@!E)*mz{TM#`>PnMNc+LsEC5o1!kdr_QA%sQr~cQb`J-U1Y$55cZK<s%%w-S^Y!4}%q#K}-vE^;+eId^vTdwuBAXiCgS_ATyT2M8EbyYaU%a7-Purfa+x_i)N_G0O7)BOx@%?TiskN-O(Vk?d<_}%(y`X(bC1DSCKfSw>rB_aroc82+wnJ0mNOx!X?zBceyOdFJ#Qt9fTTXop&fFt1kUoe)p)+<b&YaEeyVdRa+J=62pKb$AL2+{14N2Y~ok?@&z2l=J@i}fm+I02b'
    b'&nfq7H(QEzf>}l=Bv=Heabmhkr#-3E9x7xCFa#4=Rz0I{i|VJ`H@#Oot}Q)r=}sAHe|ac;O*ic-WT~WKE;l+(Tz7U(?=@FX)w4WJS#2ndV%V{^lWHK?*rJV9gI2{Q7L6E*LJAR1va_7YnW<ZH1f2g8Lzw_N#=#c$ZqShPBFHg8N|l{$)*Ds=n`$&l*<#wHEk&&xTN_&uwl+0UsK%o*n=x9gm5Z_E?wCC8w_5ov@JlTZUgM#PnbPPL1tnyaC1jFRL*=4yhV_PXLs)r(6t-eiF(eZh8F6pTvU?tZgOSq_6%1M-J|JAOgENOT=FE6^zkSbk0?#C(Dx)5|xNNt8V9iBNS}H^SWU-487&WwLw9QsE2HRqlu-4mPue*llRoQHjwF_afv{u^)*|n@G`KodA0(sUG$O{Qs6j&@-<`7jFz4Na>zwf<Q>9QLX88q%U=Dabjs4cO!)}pnIn^wZLHc+P8nOic3P-<+-GK`|O&C_gkwF*4)<$lA}k8Qe1pOYELQ(&!|WeRPID>jieguR#MS*UwcvZ|}IX0>Gopq2{5b(?4PZRN7rY)fiWVr<yjjg6F}65BnD=|;=A&n9mssRBl^L`kC7O{`Wm7?V+38BJR#3fNg<vJBNhTG6esw$w$nuuEvB#I}UCs@kHPD8*t%%Er>ltP(cVD5k7s6}C$X*;rP|6fIU1*rsJRrdC#L)M^b)S&2y@sMVR2roy(YO{#q6I&<SoDCgLsMrF1vPHHv^A`1jjbtfi5b)hS22I^0LhVgeZNNPEm9quB6fWSgK-f6(=I7jm(fTTePvSTG+ePk%TWkLdqLMXu}y<o8KA%Yl>GYuEDTEkinmKYRc1QdXnq1TS$m77siJ)K9s@!-3i+X;N`l&wXyglMaHJ&Ie`HU({8x_d8cYFjKawu;HLZLwPx(#*fD^<GpgX%bCZh|JMo$rK>4fW(oAe)G@vf9t*5%nB-~A}7l%Q`T+>>#13h7myZ4A`s(&{o{?;(s+pL4(vqG=_R3$^WClS&>koNq>NQRzMX;I<J@EY)3hoR{e9T&@w`KR`R{j$w_d}<#94w)n`rDp$cSqy0I`UP1t6=+N@bE%6i`vhaW8lIw^4!LH`Zf}CbZLR=J4R09L$DRbE+4P(8qo4(aqE!`1f-Heb$T}qf}bH_SY`?-hsn*B#C5Jp0{>`av!stXpWciV-<3p2{*eiCy^v#BLPSuxx^~C1@(SWwYhDr`V82$qM|fVg}<wAUmtyb_Sff{Lq@MQw>-Aoqh#i<ilbMtHC9rGzr5XM-b~8a#Wvcqv5Hcp!J#UItZk~zO<PJ?wKgfXP+ss{+a?Pbs}-YdGPM;OQE1x6*p*oeZFh9+sZa}PddXB#nAYts*cLrXrOw*gMWo8aNWBm1;x@`3?(Y(+pXSSimO21*kUg1$feB;=DJSH=c7{UBc(+E4gshfrTGlaC3T)EKH55@)$kaq*Mj*5)qa@ERrEAzdar8KZAa$|{`#yN@97EP^vjBR+<+4q|JxW)dlh6<@Z>roK@gPADXzmkSV0?S}?`ZwXVdN4*A27_eMI_F9yQb*JX~1?YEYGRv8{sY_5lK9M4WIyWK}jT)Av~QzLMV0`hne?#%RcCQhSP~tK1fN!C$AAX'
    b'Cg%C>7JEH}Hy%dYg1LR;z~P_nn)J8HY_TBuF+|D#W^V$9KOdQO=90(<<eGNFdUJB(DI~Y$u}-t*7~mt#EpMA-0jBN_R!Py<nwO~U#KYv_CyLK_HsGI$1Gdmp&f~5n_}C_C*}vKmKxOOLBcvb>IV(zB#FIW|VktKpE^gF*eD!)stfgMN+mp9&*QBEUl0a-U)Anv!hq{pJc(*;5Njk#T7D$t`zsu*FB$5Jw0a(Rm6`4k5Y+m+r?Y~>^+rgTEGG6@R8KYRAE=lgR5=`Vxr&BXbN9~-XkXQnJWd(c2$|zU}SrAfHw+Uk;BM}H|EQ9M}3`GQps>5#MSLS2)nK(R8xlRq|qQ(pyER}`x2lwkaCa})?B=O&z%+o;Q=?Ivavd%{+CKz*)0ay}0m`xvh-1QTM$4TL3`OZ!C>{1AP_r37v4IXaiB<mr3ci1^a&@i-?zjJ^lZyP$4-M%HZ5-{L}i6eM$cFT0uAAWek9AWA0r~UVy+P?GwU?`+KVC^mk83iN_#OwEEH}#o2=d`9$jmrvsu2s#p>RjU;b|z-OoF0eU^RD@K%CkR7)<~fW{%%$aB%DAYP!F8RW6bC~EeoM3P~>OtcE7w`XI)=hXbEX{!uv~dT9>2^_IaM(w<p_i@dWV9w;pvY|DAS75LqCyNfsGRir8Ad*Ed?vk2iRCZe%XsHpdv>ZWofIj1JpMft)N*7%C{OX>60`xeEkS`LN=|M$eAbH~QD@_0kdYsa)kmO--s;DV}FHEq%DY+{0NRf{8|IerGW2Gan~+Zb~YnX@0rd!V4nFKQdMd?K=FwvwbJ*<B~Piayf_2PIq^h$v1RQmxi$CQ*5{heCKv>GUgxl9Qm9zJSiZF*UcIE{_uG7$A`5O6|H2<gaT9sOea2i%oKC)J-s2;D0?_LFc>1jEF@HdqcN#FZPCIC+acY!R+?)ilxZSf@x$kjuew9!F`%1St}f51_LT9)`Nz(-6rIBL?r8wI;W?FO<k$<}wr7R*<~SFuhciX$RAMMBSOHiSZ9^5d?#gWGr*P;gnM2wbPn^-b?n2L<10nC*fp|mWECE6vxbm_2w4bkX?vHhMdi;o+*w41oG4o=%y|}zUIAV}l4ju25-`9s(#|%_k^O$@%9^C%kKmL0T@V@?2KU)4RajgCP!INKq<<MrGx9eg1<>xt<t+|;NeZ9|G7<<5GZWlEcao|XP_mk(L?Xsv*wKgRxro-oZ)a|VN)cf9goyOAKLoq+r{`}zIUdcQ#<;;c%BNf(_m4&pG`a>7F_J=U=Lgp0bjFBB|k;RSn?ufx{mGTh~&f}9k;&yKGSJY_Jtg6pM2d*`pxJ+_87>CDfl+trFJl}2Y#1A3TS^|Mi8x~0YM(!Tp^A1E_FT|{-Tv4BSVw<Qmbuspz^Rh<~Nn%DBJN~%-aGt?!(Zz%M%a`@0HG|%6@N$)l6E_sAZlAUf>+doa{l-Rwg*B(ZNb@tc&Pb=3=0N-~l6@HfSpu-%w6B?uIey_YD^haYYgPueWmn_T=n%|+vSW$?AY=$lWK-UuJ-B4C<^^VS3<Sam3XBA*dYOfYZ8eeGBvY+93J5cj9OM?cY%W{Po3dg+#$|-MMN|=OOvqalz1F!33KX?1F6`}1Lo8EelUB@?iqx9}'
    b'X|&j-8Cc3X=SsudXOKR7*_pmg?4@HBj8kl}LPh1<Ne!mV+BRz`CNyd+fkulo6xtZ5tZP`c?&YG^DjPD?h^$Z{wUwDgMYTq(%+a;2i8EtNWY#U3YLiBrCTT4hD6>$=)J&rk%~_d6GK#>hsMTml6}2%~%9V|3G@9BnRA8|PV5}A>D0{7?7Xgj5NdY;m7<W(NXl=iJ@TM*H`Jk%7KrN(HLz+K*vjP*n*p;5^GII|QM1l%JW?e(ciKrD9i^;XHdgG``%vLf7wls$$*8;LE<MxI;cA7<l5lImgpCWSg+BEmSyUF4O-R3V$xJ48+0WT@2U}Znm(N9Q{H>@!vPnV9jlfQp`;S>dd6cyVmti*D*hT92<EPm^8{`R*@u$lv8qiEXuE^8Orc57w^qP_RGrrQ{-{ngC{p6`#1uaeBhGKgZ(TE^PTowoY8-#hcrEu&crU+VidO8zS4t@-pyuvJk+Ph<Sas=F%?B~SIb$M^jA##0}1TCEa{`P|yGc<$RqvRKw5V`!sbl(7_<GMgh!VvA9t#lAJzW>IWfi!!wqrgJyzuF|uJAb*SrDvSvjAfO@x5(1ElCU20gVRyDvYVEO1$}0-mnv6?o+hVu#=U#1SjaVtOQ6`P{4SC;w`|q`=W97EgV<^R9t7t~Wn3HO3TTQ95MpkV=reRpgX4;IfAuA-zBn}W(m%UDK$!!9C+}ant%516YHriIp`ojIf0d*^%aVmfdBo+h|kk*ij#ZT{BrHvJWOeq>RHG@&GV%jTL#colyj8Ujav9%i5)rk}}v{khQVAWBLZ2jCanwv7U45MvZR>@;2v03w2&VfqIQ&!rWOKqZCB{l-sRc!>?*xK5oV$rHKSlY#iv~7!P1Y20FR+A>sQ5eOuF|kx?EgKaZVr8^r31W~E!J}+NRyMXi_fczNjjA;j8)`~RMzmVn2HP72kfT`1BwJ9CS*fyZD`b_jg??mC&6`^VQW`XCC1TkN8Y@I?h}&4Utfd$=U=68TQmbHW*x9l+sM~86*tKk0fU429#74<!HmXW3Y-%yFwl$)$q%9b+R8h7q8l!6%)fezzebc);n@gLZ$0v7XMFa0_NJL>4K?HeH+BOA9iN4}yELerzxCM|Cj-gK4Lmv<C^MjADhuhuC57hP@O#9oAe&>Go$pl74i_9qz0Rf9GDQz(<Q+@7Qti-XAATfj%Kv+&mdiY)0m4#u5W(FVDgvt4nFj%BANeaaw6l$V0g=1L$_ivrS6ow1)`Fgr78y51qQ#{=bWoiu?RF#lfD;=_P1;K!_PC%&%=UNqc;LsKU_4i(nw#vdv=vxU;L>3)vo&<=o3|!p}8n24x(QKA0PVKo#sy0j%QLJrZ)p<}*P|kMSsl%iovJxthWLTn+Rb@(cFO!(avO)%XH}W5rd|AFltWwt1mvOg1yyMF^k<r!^DJ?^+>OS{G(3CZ@O@qDf%Y0)h8W{<Kl+Wt(YVz6h<kLfhD5DI(JmgVDmCVB;i6sh(UC!O^y7;b!{<m(}6hPOkF$!)>6y>mQF>}^Hxq<TUo!f5+#gd2da|!|}V8A4=pT7F{b?}MTtG{!vl2E+nh5PS&Z83u^i8Q9Al-6u5l7mEoL9A#=5@|E)xZ78n?IDmTpv^LqV=~%^umWnu'
    b'i3$mlTlw5nRBa}s7|cZy#SGC9S~OHql2R%yB^wl$WMYLPghNRfvSNgZn>4ZuNwF6<D88-yYi~+@Y~$v}X%Qz@XB(XHt=$RSayeBXimJd{Z{L(L7nad?dA+l#kIy@v%R2@LprS@87&0Ovs*HjNB0-Fuc+mH8O3Xt|;_mmD@|CS7_BzCB%|gXCjcB$sn4;P&YN*zjY|>Y|aVUb8VG^`$i&vJerK3zqySfy|J8PFn);6qI+Z#r)Mxr9v3XP)CvrVjO$g?DDYNlAE$!y6ntx;CdV^I|rEN!$}j8>uusw+l~iqQ!rtcKB~)KP?>qNe%Ry>~8FEsC}+h_qCeG|HoMn`pHgV`65uDkB;UXvW$ol#6U^SdB);zb;rTSv0<POc<#N`?^IK){=>dStyDzl74R3h)8~RG)5+DRS}K1)~n60BNc9LRp#8r#*)~o#kEDK*wGtC+Mvo>OA9FyC@U$uyJMS%+xPdYcxr;!+X00jvO!WL=g4^|=<A57y_hTWv%B`#+w-u7$!OY&ua(yGocm)P2Cb>GN^C1JgacGtMl4W_jiScZD#bD_kcLSX*sYalY9G|iw@pmgtktnaQAf|8Jj0;grDF<d3d2(eo!ez&DuSeFilQxxYKWxDZ3aP0MH(p4w#E>s)`;5}#8}v?8&Rnlv__h0jU}<MSkbCwqR~c4B9hpWqeW4*h}eq7ih?Xgs>;Dz6e+T^RupQ+Ojy>&jbmEoxxRNDE0#Akqiu3FE&O&8<<oy%sMal1R*Y8vT(-uj)`+6D{;q^TkyL7mDkQ5L6-8o<S}jG20`-*keBsIJRCktP2r(cEDJBB9-|xL@Hqus$Xo$g?Sw?EuRvL<JEYxYMYDp!KV##AB#A_5*C=?=1v{8##VMz?Fnwu+X8K|cDZ+-4>l+?>8YZPsZTYsyYRRbuXvn@u}!L(6rv`V8=49aA&mQt~#sS|CG#8DcyEe6O|)Gd)srAuYBD;rvkYelFr6}OvfmbEi01v0B(r4no_X4OVkOJYGoZCfPUYed>qwgPODwp47|vl^(|M#j`ZlEX@hF>Q@WGOZSZ){2d_5=PP(wI!Iy+f-GeBNY{*#-PbGwwO_5O2uT<rqvr*X4Z<^R9jXxjblv;HrY0VVphp3EiGwQ%57*?&02(;DHbJ$pslMbD{LvKD`<kUA)+m|BBN3iR!wNpsHn+m$wF$4ipI26qeWP@vIenYht9RivRfM1sM`hR<!y{jmceYM#Vu)5H7%7YtYKRU##1_dyopdXv9*o1_jcOGApcd$Dx+;BsEV<%L|a8hBDPCtwnepUkFry=+iN9)D(5M8XIyJ+(f&HyK69I(>9((J(V1IQZKW$}OKfXrcPnD87&WkKBvNXbp6-K4vA^EG*Y&;gTk5X_H+6Ea-CT-{MX@M|SlS~JK`{tTv8@({QDCeQX*3!TBSBcGu`wiy*$kG+XeuF+Vo92<GA&rxwlo?|wxZCQiYTbsLsV8!wHl^vNLEZ(FvvuVB^rwnqZUdH8yQH^5L5|9Eo^8FV%o8+RBalKL28>6DT-lA8k;Drt+vsPv~6gt%^IqLj8z)38jM!PsMwN{#-nP+wlQcaF=W#*M#UO7HARb7EfpGtVvS8o%%X)bpk%EU(MB=0OCgI='
    b'V-#Z+twkEz#kFdgCACXpY;90mLbeNKL~XS+jLc;qjbye~)G4UVEtIU-6x%kfpzi2e)NK-NNo-q8ZCXsG#I_Wow%aIW0<%_76xATDvW>Q)g=1|@%Ed9Mn^t7CEn`;AO4}H$V`?Eaii!y}5wU8m8p)Ij#ucj?jj5GGVXRs$g4V?qT8kRmy&GpuM%G5jkj+Na#sg^88)+ijMxw1639(yN)mL@JY$ndvHLz{8YAr_EHlt!F*)^!fta)bL1r$jwi&bE#)foziqN60CteQ{~j8YiMqfxb)V`?b1ixx=H8zOCr(N&XHOJpb%6|re8t1`AIWhmI9f`&}CR#v7cR@97b7O4zIW_MP(triic5GEiC7`3R|Y+9z9DQz1?V%nlM%*b0wv9Vf<YJ*jXwW%vu*-ebB6e)_@u~?y6TV%5<Y@&><gIYCf6jW==w9-jIQz<C6*xN=itVR=SC@9Jl+D(ORTPrrxV%TjgAZ?0>q|q{v)uE-b8#5Y++9ab|3XM^sg2+~}YBtmqZLJo|3u3ft18qhlRBUZqB~~_rR*ICwTScr^)EG8ls53Sz7^)3wEu^iA*ez^pMzm@zR7DgD*^(5&Mp0U}(N?2X8*L`W#A30nRkcl$jfh(tRJK&MOl^%+YK^GTincYVv0G=`H%gMQ)MT4g0I_UXfU#nVGH8QiWVC9HXxk-J8k1=;GiWW6)P~GSloX>4N^B*u8jWHp3ma5xV^t=KBV$$}Vu6w@Yeg2?NiAfo$%3&|Q)ZT<YZfwX6(l9LnYCkEVKiET(Q2g02nkh<w!)Udt%%y9s!b&k1#D`IS|dq~WQwXVNw(2MTUgkQsv}TZDAkQ>EwpP!woGCJB@r4()+}rW)D#*qY-*^*v=&n~D5YT8S+avx!fPfgMkt~vLnT<WR8;}03Zq1Zs3@?IrY#vNH7P9GBO7Rvk`rqiP?Z%?f>MlzF{n#XTTyI*QEf8TEsBz+F{!Yo6lyDG)YK@{Wo%Z%Qz%m_6`N6+1*o>hnTuGWqD0umicAqyQM43RDmH0aX|x)wZD_R1Xo$5KWNk9k(U^;A36`vu(HmISEm<{a3X5wSQd)}|*xC(~DXkbxQe@N-7Bmr!GeMcCtYWkV+G8pU7>iid6ljBLEuzt_MHWk7h|!3~qBc!XmZa8_N-=C!Ek?AIZ5m2~N)r%TDuX6S+eJpkBT=kk)KRomCfG5yF@r*5BuTX`Swf22YS@zr5i*n-jiT7twvDK@CNWfyZ4?_sn;K1ug()}2*GkHe6r^pjuv8c^iil!jDw3+%S|w+91dh6FoyTq7Z{|3cZ+|V`O0LBukyH>!qNRsIzRvsGdp0Y4j<(WkM#UD5ii*BBe|ovGQDP0W51%{5tWrkIqZ0_%Ey0pp#<{-tK`(W})@Sk5WNXuFm8jK^t<7Sn_ipHJ-QAlSijA&aEsSE<D7QJv(MC*IjVm`y&Whi?)x5p@_rq$`VlB4D(O0_dim#4iy6s%JhO0zXji{*G7Pd?kSV~DWRxCsXMQF_|RumF3S*f*UTFs53)NK~g6>P~Mg0jkNtf*L4#b&2>0ws+~OGa%*t$`@oHH<-8DB7%TtY5pVV2Gk=Rt8B4V5uubqO4R=wM1gjYK@JmEk&bk8%Y#c-tM+3BSEyx'
    b'Bj;<T$uPofifIf7{nsE$Nj^A<MiV6Z>HT!mKXuu$Vj{+Zpw8{Y(Itu_B$XBnV*0xjvjrdLz3gC-qXbe4Vv06X5=jP%F<>PV3;W#$^5KfeNQTj6At{?lWU&PrkgD(dt*=E2BW<8DZSvxo`h<ZUU~>(uIgt=E1L|Q+*du*c2*omEEJRtD64%w(%NUKdzrVV^9kPByf*p0A>zGlBN-|NBd5|&HdB4@SktL-Vm}Did-P?Zq-dp<DE10-KXr=yl1U3vX#!MEkoyid|_pWdC#fmAB`MFYP+5*WHg0!VfLqTZKX)ta3xEUY}(wZ#{WT%^vZtfC0x@I;<_}nBLSfZ9?P_Z;k6j50S)gg+>MHs;{z+)CD#TGGZ8y2HbQ!8w35o!%lsM|$iv8+@{tYWbliZa3lf{MXdjSy^55u%Mov9Y$Xv9wWW(reCRQe#HN7_1p96l#hsuZ_ylK@wVuP0L-TUPkZH`Tg;|e0L{z3T;JTr8O*SHK^7qBb!`Z*sG@hz2AOysAf$Nv6dx?jWSY50zc)^?&bbBdG+1u@JcXRNi9iH5f+4x`FH!=*=+$$eO1dD5oRbsZ51TZLTyE+Q5ua~B-BXCOHo-0HA*8uMKLnTQYKQ3qLdLNutvoNv~5yaf=P)X5lF*H5g8ezkFDFCT-P=f-@4*4{C)RgPF1-msZ$?&{B7kC02z!+Neq%^#ysgdbw@dD?zy!U6q_4l&{W7#lx&d+wHS>cQbD$4u?VzKpqPo6i)#XfXt8M!jIk0$k{(G>V`vL2e`Zc`r^W;hVH5%x3CWOBWkBa9`@U*ySiS3(w5GLKQq=`mNfrX0wl>y99_unHC}tHw5(vWuVy181u6*6pL_WJHlC+rnHFRZ>Ok+hBj9XYLv9YC?hE`P5D+(kPs5!OFYf>Retv`MB;%!U|SlTgUs7fM`&5;%~SZqzLT2pMvu^UudLd2-3N(w}@l^81tTWus87LytctrTiz#;BnsHqvU!MhX!MGDVH1F%w0k%QTEO5=9D!b*>vU(hx-$tXfS}X;`Mlp{oM6)v~r_1xkd*!H7diMvTm8v1XXVBOna6D2X&gT4f~|*)nFx3?vyNMJA(YtpiOZsI`kiXf=(^)Y?hODom2j@0>_-pt20|*!s=4t~yC#@7$V;H_jzg>TK<l^D2xb8cl-%QC-~3sKG3mW+NqxXvV^0<A$+OQ9)uUEg3e8L}@gdH6<lRg(%1+P-xMiOxdY4h(xGKhN&`a(@*#L?RcQF6rmdtX$+BRee82!qBK@0|2@{PGRtD^S7dkZPcp92U)D?8WEm4uQT=VyWfct41}2&-MvP+BzPQbTlWmQ$q7zA|$w6u~TK=w??%SJ18<p{RYKv>?zAfh46cJ->zcs%9-M1{iFuyfhQ)R53kK8?|`vhLewHLH1*+XhuQd<qOw!wYo&AJN0TPtDE1S$}R)FvXGyM!y`=*5b#icQP?b6N(a_|TIO6Uj*=g!MZE?CG;UFOiQ4Nj8>hD6JNZSg4ZLF|sm>Hrh5ejB1PWwapYrZ4qQFBrwz#jbSlujYiQ%BW#7Qjk&1Bj9W#B*iDkfjU=L4EhQCS7nrv5V^LdEW}rxsWtG>l?DZ9~m{eAc7&VJk=CZRr^M_k(=%HGLt+i~1'
    b'#U&DHnyLzhR?|r_tt4v}#)`&G8iQ!tVoelLlToOWHcGKtEwNNvV^}R4Xx1^KSqjmj(MH(V#?h>ru@)_~ZK-wI<y!jU|CQ0ShM8z2VIfLcEn^#3`r6!}u|kiNb+HslB_eAil(sTbY;CBu5u-+nMwpcmsIjqDVkRRJSlKGZjV9R{vJHsMmMSqA5ucrjtV&RkOvKF5jUlwcG+1deY?(%g!3x1lWC{DLn#S2Nu|`DDSfVJ~8be|*O%$Oul#3V!MJ6C*Xfd!9VKy-tO_mLb4H8tACWK8zl)_B0O-#cHv>7(YXtqGqN<|pb8ZtDDS|pInqG71BF{5K_Sfgkblw~!PW`wBL#Z*BE4J9zxWdsEkF-!)Q4U%OMnuyG3B*~+HJEDa|HkleI74F?kEMO)z&27v~4U<KQi4sMS(rS%j(Xq5zeO;n9HAQ4g6l)l<Bt{XSiG>vysFP7Fs6!D51dWt56DEUX1&N3lWX3@<XeKC9#TLm7n<Pe{HdJLusTCG1v{q86v9KYA#f)NtOHGQ+qT5NBt(6-y5wwjX11d^Q1qLA`ir9rqL`Ewi5t5T6%xO`gh%{(KG|d^3EXKr|Hkn~mqhn<(Ry0JTF&Zk0O{ldNO?h%8upvRTVM<H|8yYQ=lVZ$?V#^~$n2e1TBQV8ivr92#*2SdJqQe?w#SDZ@OcGitv`M2zipHp`7_@CfB?Qc7O%%*zS_?%QEmkmSDI-akvW$dU8Bs#EG_bJAr5ck)Xpk9*jD&<06_yC0B-BttOcO?Cq{WQMMp`O1Vq|F)%$j5-lC*%EGEy{Hv0+U_l$J<hQf6$nSb;Q=sL8U(P&AU1B@_m!rD>%m)NBPMjTCGfXw*^_6rmJsrol#<6cn*Y(8ds@ShQ`Tkg-}NHY803#z?ebq|uX1QIiIWjiLytkwv7~#A-s(v8dE-qcd!2NoGi((Mg!gNmDJfRU~S(+fhcvsv5G0g0>34O_?^0q{WSmCaBplVlZnJ6*7pTqfpaCY(+#`j9M#3lVcjDY-u8msIgl}l^R0IN>d`mu@Pb-jT**+$);^lwMfXK)K!dRm`xawqiC^%Vxl&z!idmgV$rnBhN)&UQDTiWBN>A!i2{)|7S=Ttv20sWv_(F;(L`QuZ9_F0*46V;ovE{6*|N(vN^FMOtX7Sp(W@J56&TtQKi1|pBFxBBHi((NzSCaW0Bsu^Sc71;)h11~jjI|ctV}1)tM1uiEFvYlDT{K7ii+fwO!v<8*uq%azP8oK%`)3s+crwt6@7y2QrR7uv!G>WDUC&D+M1X)Dwk?@sccKyPt6gs_Ec<*g4nLhZTC`pM#3#^8rn5%R8q!3qiCA<ZF2&(jgs4AS}jp)6q-$|NTQlHHj@QqYHY;~m1`=PqimR~7SUT^sM}+0jcprf(FM<YvI$hAiC*fEX-nH0al5%Kfo5qW5rJ6_TDBAv%~&Yam9(_2X8YTr1yc=06hv0@Zfe+{dbdHCs3ufcj7G6(D;s87jcpaQg&K<*qNX)Q8A)lNi)@vRY*bm@&9*F|TKmq5ro@@3$qLFNCL>!Bwu&gDV#SMNYa3YGSjn-1Ew(L;n_Cg1Xx24Bk}M>Zqa>7~MKcm=-cNn)k7XFD&8XT#%Q&l9rZtTX5Nwqgnr$+K'
    b'k`0?mOiEKMV;E4VV<ix5V@PQYvo^+(i5ievi$qXLV_Hhlu|<tWjGJR>EtrPcBGI-e*dn78ZAfC;LsVo77B#i|xD`F!%aO5sYnwrh1|)<)(KJZX&3Ue0JF{SDh*@NBcOokl7NbU^SgkOatW3zjhQ_vxnM#XuT`_%jO`0NLh{2$;(QH*gt41_pv}#I<v8^*wY#6rE6$*xnOvaN)qZE-f6iFmT(rFE`8x&cwB*w~X7&2;ZnU%IW!Azz}t8GMrGH4LmsI?~8)J0~YL{yeyu}Y>I)KfHQ*kH37O(t1ojLk9|B#Ti6k_?(mkeG~UptMX%Dh+GzcG!Yb39*6zOe~nnYBpMmDHO?UwL&VRH8T`3HY-@$S}Pk^)ftqPBAZJpu%TEeZCKRVX<KbWR;{&&GJzJB+bC8gm{v7xR%&8f8aA=CV%RK|k(xct(upd=R@<gJ6k@Y&jkZd(QYA*%)-@W<s*R~t>`Ssf)dyIuhuZ_KhAF76u%jJj=-88GEn;fIZL*tGwziFCSTt2dpsh?yXiZqDHnFT360~B)ZAPftBT;N(F)=BYQj{&UYiTH=AxPD$Vzv#bH7T~HY!!(aqGD>uCe@9!RF*MpMrdhE8pg)f4W!#xi&)yxTNbv8)fU@m);21Q8a9H)&8pf<V_>$}*qan)nE|3I)-AMJsHiQpZDVRFD5Azqv1%<AqN0q*$)i;k(i)RuiYpp5qWLzp*{U|$R9O*iZ_QQEqiu{@C}C+$8l<A55w#XJwV6z<_Bte{NX;su*os3`XtfyHD_GdrsI`+x8ZPdzRw&k^MPkXVj8S1CwymYLF-D-EP?IULn^79l(<Vrmh9+7BsK_S48$l*ml&wf+Z6zd|B2<w{m^OmRX)zlUN+yM|7Q~QP+DJr}VxUT+7)_wY)kZ^Dtp+ut7Bv;ADlHWzjg4&utO{&KtZYha6&fVQjX`St8=|Wvip^LQ31d*I(N(fhQ6j{QMm14r)uJ^KjO*umed^|_HmpX>q7sdhShQ%^sMaG(Ol)HeGi8c3u||lbOw39~wS?IywrCqlG}zYBg4#7$jcXOQHE6c0P|7lasf9IcRuZ+Awi?!A*)6T2Eo9gYi&0iJwL!9Jw5DiHnX@$p6ojKut754OR3uiQR@qI2u~-yZ4O<kWWo2VlYD7^MrkWZQnlTb$i&{3LUz)YUTNc_e7HAsLRVIyN9$cnY*+mKoR@r^-nOZE!n;Q_*Zd`+6%-Tw#K_W#oH44I&rYy;^TS_TOQK}I|3L!9=m5q&xF{@CuilAFGHH9`cFpAOyV^KvKHHkveGh()^C4*?u6&BePEtx@x+Kj6f%qcblY;8u+n;NWZ7RH*3CKOw2YK+ZIDGZ@i7^abmBug5`jAI)m6{bn3tjiRY8ltThiVd-1Lll}LX(-f5YZlf^MzU;LY}Jw}hz3B!vl}T>EmBe<Wj3R1Su~-t7?{nBlABg6wiL<+YNKt6TG}<M8i>^tl>}@fQyWxirl__nOp7v&WRxOFBC%%0Dx(`D(5W=YjT+gKQex4uV%V`{qKHgI1vZw=OjB8{vRg!@MFdSnqKMLBY7sJNr6MIv(^V{?rnbpz0ktOB+RUjjY6^;4ESUtYmZ3I{l-R0MZAoTeqD=<TQ!OPav_xRW'
    b'i%pu*tp%fC#Y-$~!zPB7H6#(UHY-W0#;uhpELt|mn2eE<O^}VDD=A?hlS?%lQdAh*28&T>sx~xPiD=p_wk-v+g$k@vvm|OOHZ?Y=sY0Qav9y~TM20O1QDab8A}ppg8wn(6)d`GaV`ADY8%S(aQX3kkShgxC%0$hXq|G)ehzbpCYK?7*OGIiljcAIb)wGd>+EOi&kjWHLQK~eB6m6}9t&rHG7B<O9BUV1niDpQqrbS6jEJGVg6Dlf#+aYN&ZH*c>EvV3AWU*Tq)f-hMTQablL`I0!6k}rs+ZK(P6;W2jkg>I-v5aFFOi*J+*s&T#GYbV6OjtIInK7|UiipOEHZh`tHrU%@qS)G#QA$Cqg&3+31&XAbMp}%)i6V*(q77pfjZvjGT12A;G)R?`8X_Suk{C>FK$0z^BGP7|pu-x$FrsWV4I4&`jA|ljqeQA{ibRo$qEymGY-J)dB+*f{2u&tT%L5W&M5Ts6Nl}WVsI*Bj5X~lnv6zyUB1x<oErKY?V=yS1M9K)1%qeCJ4AhaLNfKiwkq}6w5n@dn6&i?vHZ>+d$s#EU7RHUEA(2GGV`5ZnqNXEZCQ)NSHkvS@R%BTO*v3%B1%F!U4<yO4|86pgB8m6r1Fa_^UT0^<<~J^%Kl8TcBs7!c?Sd%8QBhI@_h9qUlpOaI=H7I5BFKDZdf8r0ihqx{8$M2XkzV(Bcep<M?+jLpM>hb?PU;7|RJO#8v_WFQVN$VQT-qwaZGRTzBSxlz5v*1)V?k>su|&uusZ5#^MI;C%MvWw`7A+RHmfX@9(rU4_v`|(wXtu0nELx)*Oqi)sFq9&wvPn#~j8T*bsFI-D1!&fi4Wj^4Q@fbT#)Qf;gp$;xA+*?qL{nguMkv^<LHW}kTXfq}SjntWfYOvp7y%RtiZ*Q1WZ23BDK&uDxBRWmqOBHR?{fh8-@o4XuD%L1fWmE8)~e<blq)qE`^RjQ{p@|4%>|M$Z>@9R^S1R-p)coN_5Af+Hpv@OVX<EujLayMNTWg{MJSMH#M2`&qhvy1nKnqR8nkRoXsRP)7TDNQe(Q5&qZKyDw)bw>*wYgP&83AH+Qf#@F>M+of}+$&Et?t)Wj1V4sMQ86P5!$^vtY_heRYz|t@(CrNsz|Tu~K3Tl}WHzv8@CGL@<)DOuwDg5EijfQAAN_*eZy$X(=*BiZqd^tN7K^Xe?2JzIRZTEEXu*A(}QeF@c!IB-vntOB9TWr#o4T88oA1B$={-1T$imjkHz;v{<6nOBpiQked-$v9_e5#@0(EWW-psQCn#-Sf!0+FvgjSQIlf`n?+J=i89hv6^l?415~CNM%2xqBSeX{V^Kw7!fQfR5o$q6icyrMf|N30WN6IRrW#Qi#>AFH#XwY9F$AE*qSHlLX-t$A2*X5FQ5aJegd)UhF&1W!LfElr$%wU$LRhQ>5}Hv(qb8XVMIc?=%!Lfeq{LvX8JIPT8jYygD4C6-jYVu$Hq=<Q#vt0L(X5eJ)d*_E8pTCMtZhcdu^SpJXe?sJpwMG#i$$XeMFkd$v7<Id!L=JkD?kiVwW79-wvtVawG7n^?%kTwq!MFcNqz0iM#(EhYi4Qg+%}2`)M&QFSjMO#l4)qP!4pxEq@viyh}t&ViWMy?'
    b'Lj2}uSgcmerp>6^D^S9-D`jS_p7(4@n-tosQcbdgjI5IbO$=!ZCH?n#n`u}rSu|*|s*M)KY|}=}+Xm5OHqng{SPNrg4W^4^AhK%3L5!4Y#SEf^Dln4%{`aIRVrq=hi$p}*FwJb5HmNHSsi0eJB~*z67$GxMMwwJ%sI8hzMo=Lp0cljTOe-{mL1ZFe)M&IOB4lXTjiYQNQ54Mu6i~>dBUX^wDB3MWlF72A4H2b=WeKrkVogLC)YPSlfU{F2i(_LIMkX1OSjeQ8Hxp)?8pVEB6JsRH1WX9l#)BIXwn=R%q7<5jh}lvL3<ZswK&)iUiIXv4)N3h*78sGNfQ+U@1VkE4Riuj{lTlDxVpeK2T3EzMFln=9X(~!WXrRR<5)h>(U?m2X8fc<QG+5gy2BrxSV<0ABAT(?gqZqL$s4_+}V`7xZnk6YHlNu^4$kvD`l8F)#rb=oi)(D|Z1ky4~ES4fHN+lYEVMc=)nS?1bFu;)7Xp%{$O(_tew2=sELrH=efec{DEJZYyVnomdL`bj{Wkrf8Ae3w&CTtBFF_xOr(P<H3MAJ&d*nyIXuoR4<F)T$igrqhm8WSYRO$L);ETF;(28vrsHZ)UA*_uItK|;(>nIvf=V4$Q^2}El%BndM~BNUkerkRPPG$EA;rY0;>XoidvB+5k#2Fa!)01Ff`sZyGQBSs+1D8|D{HZmnLSXeQmERkd+*)gn|GDOG$Y-p@&8zBgVMU=KpfT+l74MH%+GLsZUB`7wE3IL%g4Iu?7Xru~_Ll87sGZN8YHZ=s>1!nuzxEd<Oki|g}iZs+|Nsaw;QfQh{jAS%y8J10BMpBHG8W;&gZIpsFqbal+qM)=0%4Mk5F|kD&Ov6H=w%H2SEo(I`n+s(tWfioolA8uoV`U|ZY|O2w%}Y~i2*$?Rk~1x;+AT)5Hqu&+Vzg)oG(|y}G>BP{*3qpXYfK_)Ye`v+wU*07Vv7+fW~zuajTFlnD6y1kktL&2QH7I96qZ%2K_aNpw$?V#8YtF+Ha4+D)<v|HwALlH8pVB<<%4Z9n5i^Tq_m@LnpBLNDmFEv8pepxs!&LjXo?Ypth8xNVvRK|B9ySo%`%cHC5vLoNmDay8BB<2q}DdkEVP!?YYIasf=QWenIla~lSVKy0@6gYODw333N#jqQxz2zrecsZ5@|G+EF_rQZ|j;iAG?r=206Hel@ln1s((7SMA!>Oh_)&=q&74fiWI2Sq*793*xE590)s^vV^-0%6cVPa3O1%wHCAmKM%Ie4t+6HzRT|N@D@bh?LJb2nB?V(9O-V(pTN`RhHlhV3n?|J8X4G3zvuX)rR@=$2=xSiCva1<QSgfL(WI<abCAQT>Owg+{Q(}h62Ewwi+g3Kz*0frpX=;d;GK7?qRbUmdt&O7CGFw3!vVdW!ZIe_RS_nimNoz)^qRl2N1ydp+4HHa&Yc$I&WMyL%ZAOtR8)DFDm8pqiK(xw+Yf>d8lt7CHQ)6V*Rw^)Jh}wt^8ltp?C8)L;ppux_gqGSSX;6wnA~Yz8HVLw$O4>H91}#RSf;6NlQdAbTnWZw6w2GNZV+A&*$lFC@Y*hqpiX^toW)#LSQLP0tX*Q_RMWowf7R9Lzk%Sv6QMMaq6KR8LG&T%u'
    b'nk*KJQL9F^tZPOhkT#;wMWZA}v9w5~h8kH&O)EyNCe<mRm_lu=YO_|&Dim!?Afsx+vqhs@7@`ePu^QT=TWlLM7Ncq_TNG^;HDV}@R>fG`YZYSKV8oHML9l8zv}mkVjci3S!HO|x8ATH?Sg}S6MHUS(+Kg)2SfWJ|%(bYBDmIO_#V8eQf)=8zMH^_g3QHSSO@m0any{uaf`w|VF|j5rTC5tziVT=BqK2uBtw!2S5mZ5{Ekq_uEUHZ!jSy5Y+BT@6DoIGyjf&ezqiEGZqS6{j*&7*K8&!>qZDQ5}BWc~!8j}XmjU_OIOkWzmk7EHfDUB4#2n*+1wbxwHR*j0Jv8gqUFvUjxb=y!vnkb?Bub#Oil#G;O!)r#=8U`lCu|W}H!I>aY8p&XpY;6Xqnk}d_L{x^fSj|#3jgxIfMAHi*%qqoF#U_(&n%YdQg*Gc}OpAAI*%GZbQr0#}2GmiCqYPFeEK)_97K&>LBNS1wVNgXPT8i0bvv*dw&5KaY5K*>K2x7*vXsSh_VhBbyX+HM~X0j)jWs)*xh!`srga4(&&2VH<q{WhHp=wQhT+$>)sHh^7WPs6F!f6Q6nQ0<~)EcuAh|&X4R>eq~#@Uc$+LI(nVzm-5mQu4(2^N!9tVyzCWTMoRSlW*#TN<J@P?i<3RFFeOwlSpGEom%Z(TWYIiWQlJs0pY{vJtaDT8$Ppi$xL)uqKq&G+P*pSleuCQC7u7ri_uJZJ^Z^MXbV^RBXhPSgjRNVzOgQ))PiHr3%>9l*-vmRti-SwHk^vX_T80sH959(QH~~O;KqkL|ajfu}raB6+w+uu_7uhv1rv8$VC)cGLcDAK}}^wlGw#jTSkz!#c0Jw#RO!FL3ec$R3RD~N(PKZkW8QpZ4^e<6K#quqfw|+QU;7zHI=L-sMU>C8pV@h(NM86OA8u9Otp%&5=pUHF-40e3rZ!isx_=hY-%EtCQE5RrfpKKk+HCug4)_^Cd+1Mv9z0H){L65r8H4ejEKpsC8k;vB1FiHn-GS{WCX=z(Lqr#(Nvluwo$bLvrA-|MH;heY?#EF4HnX4D;sFEwxqPn7@-Y?HG-)oWkm*>#?^$P*rb^iMu^Fy6q{N#5f(PZsv0V+n`23Bqfw2uqDx5|LK%?^ixCz!HYzrXG@3BXLrJx5ptM?<wv8l4tq~<f8n%kWnlvS7O|oh#q_Lu`V^&HkNhpnrLQI2cD2*D`WUB>6jYMG88Z%~zDI}uC+AM9O6^m$$RFNc6XxQ3~sEZn!L=;;PMMkzZHIhpfma5gULn~oeRwaa3G%(RgWg88Gn*&BLRFY8|L?Y3#ji{qm1TiL%O@h=|ESnNaWX#ynv21Ngs!B9rlo4i0Vlq-j)hQ|(wqlyttXS4f6lo(Cgw&-O3kHz25wWpr6||Vfs~MUyV_OBWh}weDQe$mnMM;P#*%L<C)rgH6(U_Rq5lpKIQH`yPGbYd*MkvLj2F8jp8zmanN;b4>MHOmPDoss8D8m%RV^+;gw6jwyD9JLJSi@^r)s3r0Et0WOtYX@WTVjoDTN=_>wy0*xGgcI81p=B_)@>S0m^RHOnraNR6k|!Dn%YQai*NlmG?>T~YbCT=qg2VWSu$YRfQp(VsEI=qYZ@p_Y;02{'
    b'EuyheZKG_XO^UP@NX3n)l2D2)F-=liH8Dmu$&#8T(>3vSBoky>rb@yhilqvO(O(t2DJ`gk!&556wML+o8fzAl6pb206opb~6KK^NY?!oYw>8XSNhVZDBu$NC)R~3}Lo+f+qK%B0w6igbWGxxBF-3(yX&Qur1tpYQ7FrtxBN=T1h+r%+T0+gEXjF-`+eBMMqzzF-SYu&|qGKSVGchAVSh5I;k|~lCV$nv)TN@N;qhczOirOf(jf+uei3w&Pq*Pg&2#m0$NFtfC7?_oS!Hq$p(xQ=~n-P;G%IuS7Sffy*G>MV7)o``5LZpG1(UK}CnO03vNg$dnV51NcBG|UTi)4Wl6BKDOR>fk93tBRXLSrPDp-nWIO--~>OaiTzsY#=11)y4p(8-bRxguoSMT$nTVuGU0NBZY7D`K`SsjAtegl%Bf(HgXBO-QYqGBypYD9CM%sU}NQYKs{pZLzFvYfCdm(o;1Q6G?0<H4HSVBqACkBoIbuELzdAM$r|GMQlbjS}3toG+Pyf#*-DOsK(X`#kMOjt*nHW*%k#MGN{!?#kMxa)`}?!Le&<dSgJNPwMpf=8IemYXvrAL63JMqn6PQATT5!gV%aT}%2>@b8e1~5W+WSFv8_e6HK{7FGeVNfHKQ9Wro|Hlu|;IIGGV5SmKsQk#j&d)CfM3GHKtgNm}&&nQ%0IJZHppk#;Rs!ELvn)n<-MpW+H-Mv8a=5qC{;IC87wc7MVzh$yo@KU?xUpktVZf)f7pMCKZg;h^i3AESS+`zy`8gXvwjoXj5Xa%^6lxYiO)SuvQB}LYgF!Noq={wvAXZWGRA}tz_1=K-FVa8m7%fQDab=DB4C9u}NgwMs19tieY96h=fE#8YxCf87Y+1h7fHfQkucF6$BW`5gLn4HKQSnfkhTJv}mZ<i8ThOv0}z8lD62zv5mBCY)0Bm1}vC~BSzb7kzxyMVvJ%_G{n<X&9>27V$rc%Mm9BK+KohQ7>bxd8pP3{qO#V8gGEW2GEBxaZML>GsM~0ZXxkX0Sxm+ev_=@nOwuAsO*3dVVo6aJ)R@I38Z9MCX`wQWq@z((m?((a!IIHx63G=oOpPRMFqw^r(VCRWOroe#gxFPyfJ-(_5`i|;R!Sg>F^M&_n55M+5)^F`L?uQ`CV_;N42>0$fwL19Ws;4QjHLxbM8?G?NKr|FA%jq2V`P(K8Z$})RTC>3iA5Mhm@K4$sM3in%*BeTHHgM4Bm@YWWT_hzh>@7YQpQA4HZu(wA_kd#?u=?}ZBmqoMWM3DnKL#`kU}X243-5NXww#EQEF30+A4{YC77&jMygE)Ye=kZqQw&>kxImvF*HrAW-2wJv|`#y%}r>VO;IvY2GvlbZA&z>3JtYp*)59MA%#h_VnbAGVj7J>jUlwv62??A)|zI_jT8i;l8afG){Umd$V8xtjWj7qMTv-_G8CF^mYJpqEf!5hSdykPnI%#iC{kNu){UsvEYhMBwzOMl(HdDaiYCTnCd8SkDrBh&FtMg-8wg=&#L}i_!Xg<&n#mSRC7GFmvY9dwpfGJEf`)?v2BIlRlxkuLhDOUV0umIM#HEA<N@_^iqbXxT85%|#MVL%LHcbMNC1}|(R;E)V79&X!Sf*)a+g1`G'
    b'S`<lGQdCeDv67-qVy$Cnt%}tfSuB>Zv5O>8V@xnjfuu5+(oq{I6{M`fiINE;6HO4Jl1d825>%Fq$dc176JZgM!y-&XQV5FD2_z+^jhTs>i8U#j8!;3_)hZ)K84<HlnIuFlj6)`dV-bkVm|_YdL`>4sgxWDB0xXo6WhPBnsVrj=kkJH~5}8;MN-?mdG^}chF>D2s7K+LuS~Z0XC?-WBLXEKrP-vn`B8y<LMU0aqG|MH7nWeF|D@Bb;DWgLnv5gu_6GTZ#v~1HPWC$e5No0~)v{aFp+R=op&7^G!nWWZCGfg2%v};mJRvR#5P}(4*TO~y`rpAmK#X_TLQi2MNWYCmF5sHf#mL-bSh?z~b21$kH+{$Pq8M0v5VX{$ZF|kG|n39TYky27k7BMnusMJIgA}ES!7-(ZdEXy%55@6DyDAkrpB9JCzh8Ah0P*W7bG^B`R8G~d<${G={#!-}EG_cZ%RK}x3$f=ZQ1gL_uEt^D<mP;{Wn6OzUGi0fz$|kiER49XF#x#tijb>9S%oH*tS&6kMh*3<6#Z3Ui0AN|AlB~qcp-2eY3~Y^QL9-he#6d}onk}%(ZI%i$nrRV)nAxPtB?V@YsEZ(lt47Hd$+cqHH4qpKQEZ}YMncd8jMy}05+InsOv4$nS|DtRBti_@VuUs!n8{6)FOC6(u`L;6Hb@O67-WoPAr&KL7}+f{Qq0>038QGXl4#V*DA6>8!4zo{W~P*q1*FqVWhpeNrexVEWw9EJP$I-en<gq~VlixLsMayDVGRuk0uvekcIYUSGRZWO1|l{Ql+seli3x*BNU#xR31q0&VT@vmOvy7^R+>;+p_IbeF^M9^HX}mHGa!)6p_3xRHG+|1vrw{u4WmY&lBP^HLlj9Aw5Y6BiZ-KT8mO9BlOr@pu*y=DWXe?1(XxmeVnR(tq$LE{BEv9k780;x#<F13B#jbCYATFaq_jv>jKyPOWnwWDn6?cYGQ`^35s3^yN%^}-V;2?favXTDQrjhp3|?>`SH0U_Y?#9n7?M#+Eb+UPT<N=Y-W)_DQ4pv_MYLK%#)|aaq=vF4F#%G{<<?1%nPv&8B{Yc<EgI2Of<TZMHKH>KqfE3hNkb560+R@$q^OKZM}OT{kdT`pMl1}02_(cZ7`}DQ42eueihS;(%#%c!7>J*;sgV}9zdgyuFnM87Sru`?BKLM8O`Ga<)8`i{l!_WIT%t&tFeSXOV!=g>Xj%%z6z#jL54OZI`FCMP<=?x77B6+&;xUYmu9A#vC9Fdb*&rv^#q33Y_T+y%qf!MI<+@N`y16LKXvStFkWB=|f`bz#Qi4dBDUix2WSFS`TISzc=G#W2MX%#-X?f9@$fFH1quq9k3|{xP^o*bR*Gv`e;}%U4gf$oCa3VjQe4a+kl1&gsW}iCU-MA1P-M%Z4sL`aMB%szKGZ?W(wHi$s7Dy66p(08?J8CUjBW7&NL28R?HKNpPRbybPHAP9IMMPxOY!X^CLq?$qB50IS_sj3TH~g!w^~#V*Hijmd5Z>Or4_fP&CJ3<+K|vUz#*>@g>{<&JiVGAaJ=N1|_^YOXCWsiUZLu1}ZM7E0ji|L0TN?(}l8TII!HuLtVoVZ1q?w9SBSlFiMv6^kK|;(jNXrS0'
    b'MuG}iqQyp|N+@RAEg6LbnG%f{(;;l6(W#ik8jYyJZ;Ixzf=vE(?{QRNp^_MwXwL4~t-iN0P-A0EB1Ec_V-{mVD+NZ$qBN5XP{>w7C>)=e%|PVxNqc+aZOoM#*wiC5Yt6Y=$@|z1!+nb)gfj`Q!j;X`7D0uJB+#&yBSxZt%|_q%bW?fAM5rn>p#>r`N|1-MxK<Hk!{da*&LNShWu=Nf+GrIa3Xnz-VTju{F^227sI3_=g+yW@-FfACGVP&K86>F@BA=UDY8DJ(3dtpuY0N8<y9FgeMlBeNNk+0IjT)4s3Jtl`N>4Xtq#-m{r$k40VXt>KN>f<aK0bSdX_vk4QStiWI7>VwWLOpNx)`XV-DW3s+`5`e5xI2l-t?7`v=bM*sdpvRhL{orWTb^kLq-uPhJ=)As~X1ED61P7#fd1yMk5xBGQz~7HneTs+ZwftZDP?FteXWkWoDtYrD}kzODsZ-O+rVrI@OBXTir!ns2zb_l3vkO*wTJW=X||QB<<a1p{psIjjnBLMYfMCk*WRdT+y<d6xCApZcVjfg*NsFD#5nIS~jXR2DXc1L~R8WRs^l16}3jRh|)>_znwkJ-Nwxd%$n4;soKApdlj%YJ-?VQSjxo-WVZVorb(Gp(#e4^Ns(!hSgooxqJ~(jZ5pD*t&JO1NhZyk2F5YAELz6cwly0V&=O-wMrgA|8){91Y-A!zrct(GnrMV7G)An=qRm0Con1|<d9CH-RgFcAV%XT*8Z`!uP;3TD1hEuBYBr=T&GBo@8vZ$2DzPFZGE-5l8&qOMwG}pOi5Rg-Dn`W18iQ($V`9e1wWDIHinb`NqSh!wTWHi<C9NX1R?SSTBvT4zqM+I<YBsU86|ilMCdzEAt(r+I6x#|mNwZTnR+cMbfVA4Bu%e>bSZdoS+O{adNl+TaqS0z)B^zT!iJDD<Ef%P@Hpp1i6|&N;2$_*2m8@$Sn=@!-w3;@wY-4Rjj9Q8;8c7g}$r@(Gl*UpJ(X~(|8ZA~USgdPUv9{4gv9>j984Xz0Er`@bjj<NdY+FV(M%s;xnu;uz#!Xt36jfUlwA*MV%1xrnGgi@SVvHKFhQ`rq!M4WRL8+#!lxibMjAFJmY$#Tx6|j<;3XM^eBBG@<W`>~%i!)FfvQlI;z(XK{S|T=JzPh6oGL(Z5ScnNGi76MF=Af(UxwT-lQAArCVlA>Jvo(^m6&qyHq=ZQVEMiQ=OlcUFwHDD7M3yp5TPaveRi-Gc+bc6=P*B3Q!l_0kMv5(pW}?(a(3@F7Ha3YW#!5&?u$m1rgxHco3{j#WG$fkD$fS_c6%iXjsv~MPHbJGVkyK*Eg0Zy>sKHRm!bU6<Rf`)?Y+{2+NeNpPixn8gjhT=!sx(GRM3s{o$rM=Bl9h}VMYbbjQeu>`iYS6LC8Hv0OB7a$(Nt-Ym5rknV^$!kY)~~avuZM^QwqdlHHs*<BUp_<OTVrLCj?alWSGfDRuoiNl$1(HNl2P2mh9h{R78sisRSg{v^!USz1Rc&victe+$NEONTo6$OG>D<+;utG&B?p@?_oq$%_R!h`J&-q47+(JPFme@1+tFopk3XOF)&D7*K7FUy~k|Xp*reiy4l^wIXjtdQtqyfbulcoYEZ1C6&S0m'
    b'mNUr-QUlgj{I@7lMj+V)LIW|evXoJu_gcEr)N0=rx@wy!*wKSRN<o@6l94oGnoUYyTIe#y$U(8RTT?S6@ALP3)$&U-ER6fy)kdaE0)kUDHc|zUV<}1&TEa4g8j7+|RxyG_sHTdRC7OHL(<x+xZ5EU$$y8-AQ%qHx4JJs?CMd#eTTG;>sW6Kcl8Q|!6k1K@`}ePseCwJHa`?RS7?uT$$~6oi*sYDDOS^6pDqOcY(S~fL1XPtFMmlzBC=*&J)CG$)Q%tgA#i%X0ZkuTW#U@Dl)va*GqiupMwMCziofVa~YB7>aduBQ|u5UKAYtk%HwlPIoEMpb%ZMm!!tYp-dtwpR@#!AW%ZDSQ!wk<(u*s(^ztwpSDv_*|pjkS$i8x^r)GK$Tmva?po!6Ow&EwNh?S~inl)RC$v*rcSj`D(WM+Z$WMRAW}rtIF?pD5xxC!j>_M8)UT`MYS7Iw!&4Sim|Ap7Bx^tu~D`tqN7!6Ed*m52HLq>ZPNv4*2HbLQ)rtBZ3}5jVJUW!p6;Kyc9pDN(Jz@h-2=;JJe248+vH)q$YoTNtWqTyAxhC|*wu>LB3m|9w3f+iD`GXHG-`}8sM|#aXsxlTjkJVpYB8kSYb0wgj?T7c-#L51>}^UBWiUqCi*Lh!zUxLUv8ps`Y}jo!1h%S8S}WQWucH3^>uq_pu4=_Wpp6C-tNRZyhNMV=4e>}!U<!&VwT-J$wH0XF8)I0r*mbj08kMnIQCX?6HnugkEkaD&1X#3EYSp!7YQXypZidBW8z|bC3Ra<&m6d^ISG%Z7YC>%`Q)+#QF3>iKZ6y0h*%P+4R(Tb+!#V|HQCk(Zmc;?9W?@VkhAUvKt&>^>Y}!<8iftQJm78rqDBCp|O|VvGz*{R>wN;kZ8pN$(sf}3ox<FHAP_2^9iZ!E2SWSyYu~m&*B5K<uwxP8Yrr1+uDJ_j_C6$!aBsNi_YMWM8)(phiM$}EJroz}ZHnxJ<8&=9w2&Qd{QdJpZ+KsKK7_F4b%GyI^Hdbufs<x$DN;X2a4Tzd;5ww|=h_PCN1lZcOVw)>9F{?19#H_WG7}XnC(*oNe8iP<<eQV=d@|GK7wk>EhX)P9wRE1UxSj47NY^512NM$zFLfCC9F|;-|hRL+8s<w@2hQ(V*+8Y+dwNzF#7^sNb8(`Fogqo40+SOAwflO+q3c|Az*rO?_O3jKiw#2EiOw?4Gwi4Pcwv8KGYYAwms}?m;s}_<1)<bG7X)3X*jR|XJZHkL%G}x>)8Cb<^t(I8IY#O6mYKqaes|9G*(OI)oV=Eehn`+x-Bx+)nwo$2>O_^ITpxUjZOKO(FwUJh_1#D{61u-VZt(us{TEa}Sf)QmQHjHAVnAp<PYZ{?8z(%AYDni>C_oMo~H^OdA6Kj~?#a<e%2DMLh(yUt9EgM=b1v5sZ+hc7-8(7sF7~2t&DveZXC@L`)!faJPow3m`<A2_|W=g?>Y4YwtQlDGuxn6CtQfLhXYckpkV`PmQtW{-{3KEf<R%i0vX4<I6EgKlvt5R8`W>oiXDH5Y%MpUG=iZ+2%iK$~LnzXRBCM6<<8Z{dmVl0$RH5wqTMOf0IqKGv`sM9o+WSCG)7}QBZip51@iYW$cXbj9nwH7fH*`WbK'
    b'h`}=$)Fx@58pVh<VU|lJBx$7#qimF>X2on#p6cAuv7*r?P14sWwTK_jxFq(9Y=yN{)~eZTTWdyr>uyH3mb}&AMM<IxFczrQeO$gdqc(%tQQDTsY*Md(I;DF>vM*&{V6SCMYF5o!Q6)y&qS^|@MX{*b)Je5Qv=-V!Xtl9et&(j@!kAVvhRV{ms~Z@qjbh2REn=ceNvbx3GBRm}qNQcDlG+t*0c|R_B&uUJreie(lx(bQtYu)WnX0yG%%D>?qBdJmZL%$4uobecvudKSz1)V)cU`-yb}fj_vk)lTGc0YZV^td4Ce>nQq}v2+R<c#iZMAM~MynQ!ZHz?7s46zvjjU1vL=3DHVz8`JHpLXh87UiTV+w7B6}C{+3c*`#v0E8iHY;GDD^ZeV25Q=vF)S-;z?Llnwr!|vprJ*Lv{Y+YqP8~47&8>jSV@^!C~73sRjf^fwp2~3D`G~$v|CiR4T{>8wNf@H#YWW?jf`!!sI{@S6k?6FVX};^m76H7s|99>OSt8=NK<Ue+X-PsHc_=^DUDP`h^uJUr~?{l7=p>LMX?l>7OE>o*u@)UpvKT?l@UhR*tSI?#?oNeM8%}osJ6z|!fH*KRwG#=v}mgp7Bm!#NQ@$Zkp+@tLSqFAD>9o@ip64DNr@X4D<l}3Go6(p|0WKw+w$A0P|DkC50h2P5(Pzs+ZCcVSw@R%BvKf*Ajx0VS5hgO#)24RHqu0x(G*EGFak1c#WAv2s7+&N*h3o%YE7|0ptg)-15H2`uv0dm#V6adVQWI8NvJDoD;m+Yv7>BjQCn(55v>NK)o6`2iB%S~SlbrLMy*9_28yjl&>D<eRH%`P#?);=5vbBZ79wG6V;f1Lq#}Z4324O@#;Ge*YM{k}jiVt^M21sUC`(qw1{F-gm}<>{r7L4vO0ku-RxN_8Yg-y4ZK$<lTPtBLq>E)+QZ_Auwu&~Qs10b;1+ZEwi$$?p6;Z9G1|>kOw2FaEg&8KA*j8+!hEa;zwrxdbO`}#dqZ>q4MJr<!qeZN0Q)sOkwl)nm!qZi3*)|JmZAG%17{xXy+ht{KYi2Q2P`0g*)|Sz;Xxc4`7?z_}wl%SeqfrrS8*EzG)N5=;whGt{wJ91ZqeW=jQD$pFXx7FO!xoY@G{!15jf+Jkwq;o@vj71JGEiuyMx#~~0<jcnl?hRz+9<4BV@A<L%95jPqAO!qwMM2zWh_M@m}V%N$ceSFQMD9n7DXz#aWW}D%A;C}qgpLuMiP~=6*E?dG?bef8Mn;bs$)cDu}!4V%~qphZ8nNaMzm~UA|o`~XqqELqGF>Ym1a<~+HF#;sB9&$Y}v53wSzJxur>>28zr%Xu~buFt+r)im4c13n94A$+fs&Bs?D}7iip}mGE`d8Y=+j9stGY;T8*YwnY5);Rw&y_QH-#dX%UuYgHaM`O+vFNm6eLEvnvG+Oen;*!4}HO8nU*nn=DIWwv^b4YgMu)$_r~1iyIo&Hlo_aqL$gIg$iYrR%#lUO2(q2Xrm;Wq6ERQqgahalG!n~(Xa|?NwHO$SuLfoSSHe2W^Jt{YSB?9OeT?AY^{QdY5=U&v8bvkjif2Ef}1j!RA~g;VvVdtV-dBaiXg@`CM~g~q}78)O0r_bQEXZ>5tL$$'
    b'qgzPAF|2DymNYS;Y*NjlsMVs>SgR4NT1b&*EY(nGj1fvOV^WNW*v2hxb88w6s>ZgHZ5E*|V*$1`qiv&VMAe&ZCZkhqtSe<<jbmyxV#c-zu@=&0G-(qS!Ggu6R>f-?j8=-$6hxYc#woFxB$Fwkh^%W_f>cyvZH;YgZKBnUV`(ZiwvDK$sJ77sjfs(JDA?46VB1E*jM}zSZH*u)A!x?dk~OSt06~*&pwwcJ+Z1a?#<q&ZqN5cvMl&{~t87-<HEdSVY&I&JMH@ug+S#jRVp)?G1vOH$Q)t#SYe7-8YX8Nx$h2&28X`?-HA7PXnvE8dMl4%m*s3<gtQM_`wk%sl4Qy0e+Zwf`*eNSwu^O>t)fCOMDA8hIrin$XXttwM5^BLr%4UtVMvYd3M#&|#TNa9qV?`R#V_J$zwk<}nZHgIK#w!*o#X(gXwv9%N7Nny^OxqPkjB28i*xPIyO9dNN3fV@iD+(<}l48k`BSs?yk?!|qbr<~Dw;PZ~#0?c#2*EeIs5`DT=RNQD-y8F>f(?rnOquhzRw9@*=IQmh_1PGxv}0o>tZ$87FTU?K0_Q<7q`AOTN+4oQk)e?pq=3XU*-8wMVUj2N-M@EAFOIb)(H7s9=Gd>D=JB?TytcV&v9%g88yh7BMI$3hL~R=pQ3kXENzb0^C7Cks-o2DGkcp`R#-e1fh|x)_e*4<n%Uf8*wZ5)lSfHtCP!v-(suZF$-PO$v`?n~O^XI&ww9T7QtPBjw8)hjIn^}W4n701e9hIzKVfOP$V^L_<sH-L`7SLAI177!ds}{`AX`;|m7B#km7K<`9qAH@%YK#`zHlu4AHnO&@vVu&k)k1#p+9Wo?M#&;Hd~L}zW<@rNvsXiPj8U;$VNH!_+ARi>F&KcFO-yaJD^hBU7}}FYVG*{{X#-<u)I<_iij5f7jhwEHf{}c7CSTv5JJ-pwBE^;_^BgH{5R@xzZ!SJgtoiRAL8DA5D5gTpud8w>HPc*;5E@MPYU%6V_nV_sRU>R`476K+-#xdf8%d<XSH;m6F0b!g$k^D8ytz?Q8ZCokY-^QwoLd<xDI}tV_i++Mh|yzWG-IEe#2RPy#>Em;h9*p=zjsL^P;CY<88m3vqQ)&6EL3lfSc`JkCS<i0HIzzZ7FjHYW(_HVFTHWGqN5R)&bWR5JI%Hz#Fn%e!arzO!C|K6L>ZKCa{1$M$1SUN$V@^Xw^up0p1tpK^yAL(f(JSOUuO~Dhz@I#asEGkqy?2;WfyF$k^(S*s50>2|EwJiD<w~C{<o+d+ahyOEu$2AmSg3UKsk1<g1XLJ{=Ro?_w&5g9vG&SptICkcGz>-hFUhSnTV#PR8?6PCbSh8c4jcPi8-PWQ^*yq;a+b{R9j=`bQD!2t4Nf!Y42=uEFzXIgu-PhY-zA>z1B5fCGj~9NF-P<o$GBl2Q&-q-Sb^(US-FeRd$m$#Q_otwxB9D{W_NOyS2+uW{gavOC~joM5%?M#^3z?+tMUunJ=Ad>&-wL^P~VK%PK6frc`8Mi7_#gCS@{H6(&;hzw_4{M3XIzlSWKhG#CV=qK!<6kp(1ZOB2n}MgONKyIo9VN{eD;h%92wGUqRL=_zVU6c%1xN>nBdK(ew@mMDTW1ZIq_Bt-?V'
    b'nUYpWF^njNiH4}g0wTa9GbBW6jTFpmV_2+d5@KlB(IvJvq>E!%)fJ0HS~kV1Ewp0EtWj1r#=<7)u2Eavc7of^ZH<g%P}PMgie)w{D9Xs&CfZ}V<}4M1VzH9g)uA?n8Z2yRqLWDp6g%|(d*&j%w=Aal`t#<elCvQ*0T2ct&rnix3(A9IMHEt4fhjR$sH!%|h>{a#XdC@*rYpkNDkw~9WFH(RMH{>Q_Wrk-HpN9+jkThwHs99>HZ59;Wo%m(+Q!sT`Es_>V;ZXgjFlFm!J;;e8jTu28GctWJncjiF-fACOsrNY6x7tlu~uYaqJp&3n(Q=cFE^fB>vAbD!t(j+h83A;jL?%NG;OkKC^Vubv1rt7ZLiB**3#GY$7xTrA=(tSQl#1qrB$>osr#Ly*uA!%!l-@sn{AY>hnCq*L0DF?5w^B17Qe>0Z5G;PqS`7WRYjsOiHvQGQIKJyYAG${xuTm>YQlr%*G7D^`D5EFQ)LtxOxRGSQx7cJ*3_a|od$ff%VyjAhR&j`Xl+W^n_EyeZ3e=<yGoLFlBKk-Wk<DAnvIkwH@0kaGf|3aZCFvMLsKzZVyHE?$fdBAv=eQOq}r5gR@RMb(W_%6u#vKniz&9OYS_`NYAaD@DYh$C!h<VfO-+i}*r{!bFjEz?H3d|)VX$pm8#Y`0ck>I`Hc_=Im4$36f@o818)+<REm5_iEsa4#3fogtZHjDG#TzR~vnfr2wyR@mwiR0=3t|ezw#JR3jQ`(mRxN0f*reG=tQ2b{1~xX<D$%xt){RALO@mohv_-U*$k?_vQEXcq_}b<owOb{yTSa4IMYWBMtx>d9wHl)<Rush;)XlXqlx-EUV%37QNfE74txbf|Z}Yi{%Zs|dp1V}jHlY**Wl0u{MH^q0%GirWwQ4oCjYhC3va?lTDFq5pQCm|PBSaJ_t4XqgC8X90*|IA|CW}TbQZYj`efO)<mXHH~*L1^WHEl&UqiJAMVPi&5cLZ%3)+<|4tzTm8+JSbJvaN|NsVVt}%66$uhRRmbqh%XrQMGJpqO%IdZAN8k#kH}kMQSR=g2s)ptQ$tOR-&NVpwvyMR&7RYSe9Ca7Aq{3Sk%YM4zjc7I<smTLli40(!!ajDXU1U7XQxNZAOxd-PTI@=icnqwpPd69J5PiqbRK#H7ZqRL9k7x$Xh8!s-ZGt6;Wsr_rIRqAtIYmWTOQ(z|^M1gBbZUW@jTYiUn+yRM<;nXeQfBHEm6pp;*~lNT#M{(sbF#R!Lham6$SFLA9(SwGiV<4TWt=8k+_vQ(;>LZG{Fli&Pl4i)<TfMy$<@U-+wB*tKm1HWgyYsLI&e3S$bwOe-akTNO>IB-lc>ifkyYV_O!~7^Jo>wk>GcB&68I7S`62TQs!{tSL+~n>H&kv01X#D5jv)Vz!nw6vnb`HWap^n-Wc=*%7sfqfw()wknKkS*vWJSk-~3Q*EnYO;tsiV8+p;)~sz-HVZUOqR4Ggqee;djzx{4f-&)~yQ_U$USuqrC4{4GfMtys*kCe8?zo$4QE1xK()U--a@L~Q)=XBcV`D{&8ltwQVzI1IYQ{@!MHOPvSlY|F;`{F2#v+q#S+>=HkjlzYzmVj`Z>Z^%Z@tP>D{5)o&5QST#=kbM'
    b'RT4y66j?WDXKW==hXw(RsgL}h)<R=RZ_RUC{cdaW*Cf%l6H%}JHDBXbn^!reMl4vUqYT!?NSotaO&jZLlt!th)Haz49~Vh9%>jX`lWn77C@PB-M9CJjQyQ4GXxNaUTPWI@SU0d?)@+Sp)NO4gilbs?*f!KvteV>Ym1~xw&~34b#BYtr$x}2C%EgMdNY<lmqej*?O%&Mauj2Ro><W_=v{ohOE#-798Au?aA~CB`RGQeWM8d*RVv5@)v^HpwH5jRul}N=gs|{lFp57ZpWhrE7vV@iyhyY2LGKx0D)uhr(eRE+fzICg7TW=FtD#U66MnqAPlCmZyiXySs9a|JNGgTT)Q2X4Gjj?TQ8zwf58Y^jJnJ|{4Sg5TQrkG1>X?*Q=Yhuxljd38N$QDT@4K%K9k;{~AUwg7=#n#NCB&5YDtzv}6tXomGi&(8eYa9LFJnb!%D;Z5jP(?)96C3{P@4D`;m_py)-Heut7uMG`{&!SFK}ceTrD5{f&?|dwpT2QP8*KZ!Y;X6k-*yVCY5w$7?G?1OVuG!ZHmWhTXxn30)~L7c>qW9*KMj8syh12#Lm#%$fQ*947C}iC1<uO0n@O@SvYm-GRW=(I&63!L&5GG<EY)VVqf_s0QJ~d9iazt_c;)Agk+QmGa>mEJ?UF<`tQXGRGgD<N63bYoO0Dm8YMVBpnIO$9RZXasv`cD@k!+E(WHD)2)GbusAD!{*weNJc+M{i4v{@jwDzUW@u?E{wTCix^5)FM_DY2=UTLQ4HmA2Scq}I}HvTa3;wFM!yn@|)fv01XKH89yKn<mM$ji@b<n_EqrLR#0^+gfcl2FO;+VzEZiR<UhaBSzTTjLIufwGEW46l!H=P|^<PE_Wr8mVrhaTPWIWEoy~JX*PhBw#`|AWRTie&09#8%~+!<SghR#Ew-%NGL>60v6_Qw!A2`yan_nun<)~_nv#MswkoqW)TIHlRyM7Iw$!sifKW1-iq)~UWd<pmRzfJ$+ZwTyt+i$isYW7Eny^zg3e7>bNt;t)qG3$h*4V9Df-SMA#I`cAvbAlAtTM2WYQ+tx*;%V4u*$%ei%}VtS)ihkDHt*+t+Ym}Hj0^RMl_LP*)5VG6y~`kkzipj=XO@HZH=*7D`>Q0sM>=;Y|~n#n5k&3fTq@@B^K1#Hc3+=C_rOHCQXVgR9G!A#;Pl5-^th84w%}uRvy`~<dluHwyYG}Vzp)|jYN`5XtQl2R*{*cRs^aoB^FIZv=)*qLRN}44Hhb*vjI%ltSw+xsE<2ti#x6krL{kIER}<5B8`fpEVebVwl%b30f@{dn8dMbCX-mSn^c;J*2P*ATQge;t!n0)7igBOrL{`fCc|klVyG-?wh9!DtCe#>tZf?FD$#8P7TRqUtb=UQTT5eP+AXOj3nsxJGEBinCedoqWUYxbZL4D&Vl73iSlbC}Vxv~ZsTRuiUAuOXTS->RLfL}S6|riH+eNEXF`H~`${1r+qZ*WED_X2zDx}t|8zgz(omow)7RgPMWwkAf+rORGC9th&vbCvgu`P&fTO_T5Z5GziR>`ofsHSB$*{QO#6_tu*0P`dzXJ7Lq3`AndKC(koBM@bos4FRo#;j#Aw%UMAsap{$+ErTAR>Zcgjgx9N'
    b'mF)oRs@r0=2Gtu?CeT|bwpPU(6<cjp`GmVsHKSsR+h|tRL9{6?kgck+jM8m|X38{%w9EfFou#a7B-s|QKboDC+Sro9VzrI6VzE`Zt<AAbLnsYEQ##uzyC&2=+qGLUlr@$msY5GRRM|G8WKF3m*r}qbtZLdVV-X}okjgNc+Z0q=RBdfkGyn+Jh7}sE7C^v^W=j<&wH0Gxu~QYAu#-z0D8*%F6js`dY*14Oj75g6g0h*lZHfhEDYol$*-W*JrdA5uP*&MS%A*p)t%pojZjbxCt6`GHt%@6JGO3NLVyd>2VK$JqlDjE8AzQrc&9UZKYBdD{vl~|1D8jJG3T;d)ZChie=vHR`EC*SoflSsYY(-mJD7KctY*T96YBu>gP%CO}u|O;q(za})YLeMDRqZL-7S&rTWNcQ#R-m@6LV~c7MpkOrrAdk^5;RzfHfgM4%Mfg!(Gd_rk`hM3Mwy~g8Imj-D;hPUQKZ<#KtZEu#<dZQVnZlF0F4OANMy|lXlRm|jYLMmX$uU}SuGmI)NE8}+M5xJ88b$+O38{eXoA`^DH*ni){z!yj9UeaX*8LECXA@XlO~O&pg^UdWX&+CVzNOZn-t0vrW<JsY?LKbfug9j8jBdMQM7Ag6{{7EZH=}K6A=Ki!b=)W7&9XjY?jO{nq?;1D2<B&v9xH=ZDiOjMQAk@7^u`Gsy4O~NUBRF#*M5|Si(W1$!u*4DGM4J+F&#!G$b)mux%o3prlE$Y?A~6WYJlr32384Qrc=Jn^s}AD`jO2q%~1ii&)zmXx287se+876--kKqOwVpMzLc>v8yvtY?_k>C@qSKsfn=0)LRm3A)web7Pi(lDywQOsRY`V)S#PY%rdsvY8i^cu~lm%HmYn}LQ7=XEv=<1X3EX7nwXGQ3RW>|6&qSLqhiUlTN>Ie7TU3_g|$r8RAk02Z;o45iZ<BMMxfMH7OYU488*``qiQN;Z6?&Vjgx5Ka4ySfRLa3jRw%_ADVny}Nm({wMU=Lzn_|=&(TgRvL`;@~hRv95OJ>H@O`&Y7Vm75)Al5bp(_(E+YBpO<lG-I~Hk%EDWHwc>Y;Co)Y*4nOwvCF}TPar5m9k2<fU9AKQIu@ewh9!|Q#RDYD+)=rYBg4DR?Vw1s8%sUFjZ4ATL@7_8rv2FTT!-+GgYf()f%${C18tV6lx<RB5f9o8pUEQi(-rk3I;ZlXtZNu)M_nO3sI^yV`?%=6jq~c5?aQon%IJ|v9+xh)L4r}Yf+;{#kSE{+hWv}NGmo_tZFh?+S6^awrbgm%%Zj{HlqsIwh~)Xrpk?zX|=L#3fRgkX2op9GewFk8!Ki|)HZEFnnp2YNn1h|#Zzjk+8YxxhRUs*Ns1Y(Y$z7gR?u5SZB?+XsJ2?sZLDijRBR-XwnEJ$*(wc^C`Ka;!A*@x8yjq!XxOU3RbbJQMG=CH5JMD5Ou)?)#8j|_jU^3@v9wymX_BNVB^acZKv*zkv{Xd`G{qEJN>sE2YZ{QTGf5jkV$@qDVoVmcD;m^R*+ykzfm*Q2%*xwVjfGn+qh+!yV6CECVz8o$su)&LS+cWWtTMK0S!Tf1n+n>t%w=jRiptn1GD=YvF{q4UHG-<KCWy8w3~Z&gHZ6-rtZlZ7YQj}w'
    b'w$yBBDw9M}wy|4bHrArE7;4N=5>ryPr38{Q83a;kMUg~=CX;5Fq*6@GVWn*v3r3RKBQ`BfEf&_I0@W7UHnuIc)LPXFO`%h0OJugB+Er|}GJ#Z>O|*kc5kweCAq-I^g_((%2}aCJrL5SZXvVZwmJz6_rl3_a5K>X7O=y{=mW(qJgCS%o5rUa9iEL^t%v76W8pg;;v7&+{B4LRUAw)_rQ6QqyM#)OiR*k5%O%Wv8EJ;|6qgdG4HqvT>vWqIjP-+^Du?og9rZ%Vy8ihr+HByy|v|5tJ#8HYuidxi}6i|vbuxzb1*0!>3MzXOriDjWkQ)b$;6x%7X+M`IxC6Q_hH8qlB8UjljQ#PWcn7~655oEClGZCbQ$fy*^td_(yro$0xG!&Gknr22zBot;5q@yH~Rt<>;VkFRJMx#)WRu)Q0V<?(2qXTHr7;Fi#s}Yk?nnpBML_{T}Wm_8A8f>#EwqmOhptTXAF}5*c(PYu0kl3?XOvxJsX(-mJEZ9uLU~NUPjkcuLHAPXY6_G;H)|oVIjcANXNYYtin5`|9LrZ3AV9ALrB}qxN5HU(hQ)0%^Y$c{_p$Stc+Zu~mDVog8NJ|F6MxzxQMHv{GD1=Q00cE3XY?(DMjBO%Ol4NR2W;Ug^HqsU<HjSZ0n%JXKYBtr4XwX>Im6e*CQ*5k|D+*>+5mB+K7;6$n(I!C@h&Gahv5Jk0MFmNtMHx#;qM)`ZvYH?g+ij{w#I-FNg%V2{njqNP4G@%)MUh4=q@fTPqe#jM(Tie>VT{^}t$?7>XtGqBV`?>R8c{76#+kAyBvE2oVvS;=u?eWy*3?B?8kuZSw3^0)Vxp{VXvGmEk&29JEk?E|*(^v~MikoyijcBMV!=k$u|p|9prJ;J#@Nz9qOnHU&~3JoG?qlsi%Mo_u@*|v8Ih3Iip5f3)|9~pD`_!O6%{7gm4PjSm4R7XD{VtlY^_4Ff{jhHP}ti>)r(@$R9ZHT6|uG|HKR~tSR-03ur?^g2HLW=#c5!zri!#isTsD4BVv<P8nBj2G_zYlSlL51s+$`o!8L_!qho0b%1MgbGgEA=)M~<$G*+WyNXe5miY+lst7=VzYZbCqwKhf+$!(icVMPgPYM|1DYZL*hi&{jfn`so%NNWblShX5VR8$cd*fz9mYKl!HMu@h|En+I8QL9pDNY#x<YKXKDZD~rREu&jSQLJrPnW!kNODPd4GOCLiLqRl52vMn9MN~y<D$%j58Z8B7C0iA?D{8?^P|3E9Cc_yPiY+p%87*Sf2FA2%%wZHov}+pDR20fKD%h-+qgFIxwHS+9EN!BOQ*EuPu$I*}q}Yv^)nv7z#j9YpnXQdzq}GkJR+DB$iX>$Pkd2MC8m($Ajkd<NOKlriwoN6r%uNQxC9KJs4OD2gwk>F~j4Nuwg%s6=VVPRk*0$7ZRR#i!Shcc>Y}J@jhM-mo*s!*i*0iR>SlE@UTSkI0Z5Gyo)NP=sflZo?MPQ<~QLAl~Hq_Ww)XEz*V8t~G#@j_DMzNwQjR~|{6^g;4wl*x9BU&}FMH>-OShZsn8)(`rSejzmHpaDrlGr4qt*Mo5W<`RbiA^@rjG9%Uh^lOoSvJiIt&L)|Y_n4nRitLD!idq5v{YJEfonAx'
    b'Of?BBV`-~Kq}s(6O+}+(**3PtinRrbGc6V|w%J>4STLp;TWMCUsf?|eMpI@|v5cXqg(#wu#;C20S}l!YO|(_EHZhH>7>ibm42iH?OkzuGYNKVes>KQkWsymcD={lr*eQ)FY*u2n#D<D38a9opG^7=ctrj&Eg)<eIENM|&Hi|;qRWi_4G{}-NDUefEv8c6>EMUx{#bVG^M$w~fS~j(UO|htzO(CNbETxTNlz|~Ni&1N6m{~QgCZekrGz$?$wouWFA*QGpN~V~Us9MZZRwxyTOA$sJZM0Qu1#3ptOvP(SD9XZ?6GV)`sMuBtZL?~@O|V;Rp=~8twV<|&$r`O1#<d2~7TGn5EwY;{Qv$FG#Hei4+ZwPGFxs1HV+k^htf58~OqRyVHfq9#)KRr#5^GXRX2nWu3azHeYfD)TsJ2B0#@iaA)f%YLB~(_#ZLw`?VF{?!6jsbu!i82=)HbX&WsQw(8(@O9V;aWW8)^ou!i2U~D6G|`tZPO!1(da;Y9^7kEu&i%L~2SlQpu_bv2Co{TTr%bErD$$YRYX<Yeuwa#EDxWu~0@U2!^7A7>Xus8zzb=rj;<G8KTKpu+T+DDpaV+Dl{>p7K<AtGgcy$nV{N{nMtWi%810&Eh0sxjGBgQCV^!#5N2kXQ%qYLv~3kaOifIv#Zem?v}+k<Z4w643uxG_GibE5r5LEJA^@yHg#|>RZH82tOeM5QMPf3FNMdOjh|tW_V*pW6N-(NLvuIOBr6yo#ji#x!6_KbSn8h0vWhNzK6{OLStRk8jCdOn%lTolTNr^FvQd&zTps{KQ)XB2hOqF3+ma=V`Lb0+&!fK;iB86y+YATJkHpbCv3fQ)Sv{Y)Wre$MD&6Fr8)ta^_5;mf+sD(*Hw%a7xO3h6|n2@coNSehFDT$RLU||}Wq*kL8)MA>kSs2ERs!LN7QW`B#B-M&mHDIh1GMQRP+N@hewo@{SBNdISV2sSENdc&=&=r~~Em5hPV%tX1rX`APsA>unWSW7sTEkY<!mP_+i!{v%vuX=rwJT#*)uPL0O$IVpCT!M>T8vvVn6jp+X%vhaYF3S?r41WVDG4)akYvV_Swh&cv}|aFg)oF>)KnBkSxpNn1&YlvC8WtoqeYQ1sI?|7K~bXEwxX&nVzn4Dfon9%(xj6FjT*MbiYq0x45Lv^i7R1Hv9{RSizQk$wHmBz8)C++6l-eJ4XhTi1!SbLRM||+O^Vr(w$Or>su?n+B$O0OY*x`)HAdDLsM9lS*%GR3vqVL#S#3qMOi`q!B#jEt%Ci(TFlB5t7*h=mV#TW2q-+IkVzow#8ZEIF)Rx*QN-SixfT}ELlWmGM8)h1r8ra&Bqa>!-tz_Fpsg|=6Hf5xZV`U`UBS=J9Vzd#qR$`5m!7LS<D+*@X)@myjrHxo9Dn>GxWo@!R(kp5eHL9#KtXi>bjg}^wvTRndP^Fn|Nt0TGC6ZFvWfLv4OG?_!X2z2wnXH>pv5lgQ8rnA2B(}E3u$vaKD5l722`Xi#T8l8&mX%6YEgEGL5iLO`vrVlil378dG)lI{%UHDrpslQsS&+#>m9mYk8Z9!-nl{UAEL2sEsHoQ1h>b-inpVh|t70)~BU+7Y8cayCBC%Am&5dN3)og4O'
    b'w$QdH(AHvUGHA6K64GfRp+%WADlM2TMX+mSO`}Gm5unj&G+|RwM2!fhLuMlkf+DPy8fa-G7G$#!G&X>yOtMj8(nL&ABvy@$s+z`XQB+elW@5=~GDreNC1Xai5uuYzg<_EziBmSlpiE+Bv{horQVpX~5n5=J&>1wfqiRhy);4O5lB$gm!oX2z(wHJajYAfe4NzK`Y(qp<LaP>~Q4);R7?UX*QDYkzrA<VjQL&j?O%h2U$r5U%BSw}<q_mMu2BeB<G^M1dhBPTA$&xlKlw(Q_C;@?*sxVCng_P1%g`yOuhLakiqS{K(CSu81MGDInC1f$8w3{fjv`nItWuY?0WiXbFu#-z>iI$d{6llpdiW?M`kkp$K2uo0+Q!_?n5ZQug(weL+#72u2%+aXW+hbK0F^fs5l#Mi)$}(+HsT9Q6G|^c!8(_3zVTjnpqLWa;2@Rsn0?8#=Hp-Ne%NC-GHjOk{tST`;YevNw#A;Gh&8o3R%ri{c8w)J9jT8|ks5C?nShgz+Z3!(kg<4irm{!fPl*MhV7TDWGMI>!(&9GZ+n_C9V(Nu^rn^|N<lub#s6j~9OHj>e?ZAP^kqOnn9Z6j=Ds%aJqq+payu(U>4P?pkLQMQ;GNw9?i)~2c?tuO@{fT9XYO$D%+GTU0lDy1l+L`Aj(TWHV}XsFo6w1u|Ov}&q?#j9eOSZc#qjH7F5l2a+QGi3!DnwY4zA!;_6Vr(%a$h4%QSd?RAgu^K%HKSNlV5mVW8Z9M8#;8qJDAki`M#F8jtd`oC(hAs?Rv9BvG}{`{Xss};Y?Vx-W=Sl@L`E@<8)7RXDA}foOlI0^5iJC1D8{j5)uN*fEU=X}r7K}fkytjwwozu-5v@~eWUREBnvp@IEu(1LZL&ofG*~f4nXRK6TVksviZ&=B$fay*pq8|)QfW0Ysfe=$D;ruW#?fPCO|wMC+Zvg+Hq;t6jkSvuZHrneN(7W`MU@g_EU8LLO;}mA2(cAKjjBr$43<d2VT~~vqZY-fnhKay(v*cU34>U{D6GoJQAL)j*#$y|Y-revELtfcHJP!oMQUb@Mv@YvV#+2aGcY7lZL)?nHnB$0qiu>Pq_jqjjY&quXtJ2t)rtybs8%Z(D3b~sLd}~Nrp;^xV@0v8HjzfnEoiJ-#cLL<ZLqT%m{!|03T157n^A2NV8mM*z|oX6QACo6X{w6Jp_+;{sUXx<u~yS)BMmUANu;So5wW(S*wV~oYKqZ87Kqf4#G*!`F|`%3Y|Rvzme|@&M%u*^YKk;$*+yW7HkPrCkut>^tr0D>ZLvvMts8BM)}v-^1zDEH#gUM*n-nRi!h)76L`+o4Hj0Wg%1b0PS({=ujYSl+0>&+vL=BQDSPfG)r6eP0!LvY78%+di#T6AauvSWg4A88$OtRQEHjNsD+M`<3ZM9;Af;9@;C0HU>!)nZxHUSkz)KRU5X{AxLlAA`OC7NQ3Q&dqvwMLDMV6z0F5vIYd8)C(=X#h-BK}msOm@pv8fGpEdv`n;Z87UKC5Q@ZPp^3GS*vuv*m?Wsdilq`Z3vCpsMk^_1Z9-;|qSP5Gi30_*HY&#38d_^bW>XTzkhBWflE$G*rk2Y=si{c<30p?AYej8}sMa+}QCen`TE<Br'
    b'qiHFcf(^BTu~JZ4v9wz-)NE~rAkB<et)p$RlA~=Q8X=Y{G@4}^)WRb&iVT%8Q!6$~h_JPyA}Cg)6g0NmWiuM8(XA#lj3EmeO%+8JG=V@GiAaeNBM}H}C21&)VA!BSiYSUPqeW=8#j#YH#!OhVDH=9ZQYHwAEi+(>BSe`k7}ld}Y+@+IpvE>fiw3o*sIg&$Rz)lnqEU>EDoO@OGf_s`N|ji}6{Mj>Bq)f%rbfw3Wt5X>Ov@!jqZTHGq9oC!Ax48UD;ok;u~ZvlX_XchVic8|A{1nkSc?TkV*ydBqhhE_Y*rIVP+DwgGEA7p#;pXBOEIcO87+Y*6BLk=LqiPE#z9f6DF~&sBMoMhND?+BNt&6h8Ksz#B7~wsrY32NY6>JmNJ2CMRHkU6WM(F@MlfkMklRRXkhVe#CP>0zK|&CkHkuGJl*u%J%xDQxTM{P45RE}*SZ32@3X>B8jUkxOk(4GTSQL`VOlX5d&?b!r4Inlc#i6O0OhmDTlOtq|2#F*^U@!?Hipipk&5fgKC=HT?gpELyMMQ;=pv=o9N);j$G?G{_Xxb)XOKLPsqhhfp8Ys&RN&#sZEW{udO)R3s%$rIL7_n<fi!u^eWQ~zDV$7o26sWK>8%a<lCW<W@NitR=D76UGYXz((D6OL#7R@G%u}s*FXo8IvX-hGZQYfre(I!o@g^Ep45@I$4v_{6M18CT^ZCDIRi&RFLteKQ*OJhc%Sk<<as0zZ3Sk!3CL=Z}ei)vD)WRplzXkw&W1X-qK35=N1M9_^*l8}`JYHG~X)K+4Q7%{CHG*n5c4Qv^Kl#@l2!$V-BQc?z!5LU^yF%d?<lOl~qv7(}~(=^IZBw0+9YZENfOv_6~uq4eE#>U1bM3W*cS|X&#V3{&zDA=|(DlAlnl8Y9F8q;KLsf=Y-*`}sZvNBr?3sG7&)&a6+ZH;PG7FJS|QKTwHQf3fM1PXUubFwDdOBOc9#<CHqq)D`96q3d*B+FQ%5<=NjqP8WZ#)`0)HtJ2PMJfpl%~+&1Wwatw3uf7wsSK+TsWL`1q$N~Z$Q7nhU}`F9MTs^k1z4joYcfqyC8Z|RqBd$}0)nKrfk9SM$zmqRZHqF&V;0FMmPQ24OerZ1MH^#kY8p1!p)(Scwk@L-XibJ#Ou{ym8nQ-<NY#cWHp-~lHHh0&R7^oDB5GN)W>~TqEJJ8$rlyGt7SlzEwA4#&V%8+K#<5x{O(xjXZM0TnHcdk*tXZhm(NS2U4WXL`7L-i_($Z2<O^j@ov{<BIQc<F!vp{77O|?i0TGDM)ZMH3=5f-VKBUD<WVxdr_G*UEan@y5Zseo7lM1*Z5B+*(+Axx@^87MUhZHA<!8)>3#w3}j;F+(hDmNv+yY;4UN8x@U7SxOqwlN!d$Mu7ubF{Py-DJEGMrlz8in<a^hO%%m6(AiNMVA2wqQw=cEYLWv*79`seRKUToY!ybfv0@2DV@(@q)RbFeYelPAwk=wc**1(@Yel1N8Z>CzMvBF;T8&Xbs>WJY3No`uV^uXpjawNlDGaHWD^(QOD>YWjWSa^W(J8QOsWzatRN6L+X|byepv3`MirBPKfm>8)wl$57tYcKuQDin57BQ`iTVjo<)s3uT+9O4aXtko+fk`Qe'
    b'V`QnDQ5Y??8$x1@U?8NjWrWEnOf+akjFvW{u$73|#LXs(lEo&*$yC`kmeLz2O_VlmMYfA;Xg1ZcM$pV!+iDnAv}mzWN<mD?icJavQ%z`O(lkVws5Y%Fk|mX!C^WKKw$#CtH8W8_QnfIxm5r+zLq(%n*)6m~KvQg(s;a`I#b(V|7_FEVO09(pVG`L}3fiX4g>5BU5p6|mlVu}lOKA$&O_j9SEo56#*tSVFDwfq7AePA46KXA@+6|RWq-|E%qiY*Q8&PDoDoWa;Sk}d8(Wu7MMHN!Avl&Tkn5;6k%_f=+sx2i*QEXzZY7ENQH8PuNHq4Znt1B9e3514L*2d9Twya{-i$#G=WVM5A#4Vt<q^*%`7R1<vQxwgLD_X{;D-A#?lvXLRt8COZQxu|#jM8OeR>ihW5^AGXDrA<?s3Al{Qh`(}NwyZUj6_h{nAL)tDV9d1YS^}@+Oci6i$xj>Nn2u#wXs39BBo`6G`34-lC^Cr*sQ{a3shSat*TbQs<tHBgHmmZ(uOwLHDb{cw#}7|i5iN<BH5DL2@R;)u&mftD>hM$l5HCnYHU>5HY(b)Em%s{jkIX16%_%f*)5`|GDf7R(Tx?2tZlK9v5KQ$F=<M+DVr6WHDZQrlSM>r8phc%i(tv5q*GR9Y+{+U2Gxv~%3)bqm76s)D`_Q!sy5m!jZvuzHpaAAv}m=9RwC3|+A*yrq}vo^#k55mY-HOSi*0OCjT*65HMJ(y6{}{ZDA=G;vbGi^CM;5;5N$NHijzqMkrkQ}+BFsu!UQF(iDbkWP}&qos}_w$(n$!E!6jn_MQyRPZEa~|H8xWe46Mr8s|pRU%M}*dDyXs>7TXZoB-vIYT1g2Qidrb4N)i?-w#cQD#@aPuHLVeuY+FsCsx3v5*zV~zG*&ehszYih#-zogQewj@N{dixH56k}8wA>kHJd_K#5N-BT+t?yEgCVSTSZZ_n{1ZYqBPC2RikLj3c{OdGKw0Rifm$-B-uq~R%+FoD`v%N%&cZpWo?F`ie@RTHD)Vfm?^6^rp#4Z(nf-{9Jer<B4DbuHl|i20hDap6gFxxu|buYMk@syVzy>0D2ocKMKdU+R!AFdLA7kAHB$pMF|#!oW+=v{V=F;6s<xnQwq<M;u}NiPQe;dvn{AV8ShWdiEm<H+)l*=kiddS(jTMwAV6}=g8)YI&$y(YqwW5nwHrAsXGit@Cq)I4@L~CS>YZ@|<w#j1@*&7y2Orp?Wq^1<wiZwGCL5kUxv6Y%zD-4irt1+^+)vRLHq?EKW8MU-ovQ0&5H<8m(MH+_2t+o}hSO%=j6<EM!ZMGD_K}{uW+beCP4Om*L6j4I4LV(iSVzq55ZK!4|5>_>fY7<!4)MG`pD_~Nwu_{vv*fn7)Z8kQkwJMt^*eF_KVOg*%Gb=K)WU#VRVKtSu(OS@KC9IheMYS5SV`4V3t5FSUg<#5TQ^}na)k!xdbX8?$8jMyIvn`_91#FXQm9ZtWYStNPwkRTtR@kh=YME*^7S?7h7{ra3)QH(*LnxDMR9LO5)@EX`QzeX6(kY6zji}W|qZP1PqgahhDOpMiGPZ2g%|xxWv_-1Hw$?4FEp8o(t);R`+6|V%wk0j9O`^4pp|DoUwg%Z5ifS=f'
    b'YAYzp*z$C3Of_t+ws{>Dh843lF{s+LFrl)>ss#{{tZfn!Z6ullCPOAeBoNG+fhsBt6(E+915hT$lSC!6Mx@I~p(4pi14e+LhGmMznUvcFNo5d$K-nphK^h2@8WPeGqZ=y{(Ina|mMbGML8A$=8K`ZVMmC^km||prLlP2_%Q0gW8pgpzie!WuG-eq?L8UST1dyatCL>X-h6yYc4KSN*SgT^TOER-H6cp6OZI!4fZ9`VsNhpP3WfNG{sI1C0Xs}Uji!h?av7=d|EvS$wq(v>2rBSfS1k%D%Q4>;FO*Ya|w33xYrqzU5qLFNf%xh7G3lf@|nJP62hD%XlDp@wPS|p?zXk|sT1&GRE6CjeCMNuR&k|PE!7?{Y=Wicemh|nR3#8$?}wkVo`t7BGWEp3{OShQ?fjifaesKRYjRg#SnvR0s`B8(8WNH#Dj1q3o!*_&yTBEuMBk|@<0DANfdGf^0%p%!CgsE}o7#+1pUDQy{%s~Ia%h_nQi2CP`MGLnLpr3G4ogqT|ptg9lmt)!`jHIW+;QK>bts*049B-&|dObi<-jcBcin$t9yZ6z}ilUglRg4-pjmZEA6HpZzoSlYyu24)b=lFgB^QKMqiMp-trYZTE?MvX?=i&Z39Wwjb+(Q47Q0-+GIF{@^gvJ{z3lFJI1TVl4O6=5y5(Y3K#C9NcA5eX#KNl~Gb8Z8uPsH|-vv|CuwWKE1)63G@TFfkQsQ*Eu2R5BryS!F;(WosK~kw~SJMX1)GfkkFSRU}$!YHgH;k)~QTM8bxQ$WgXRrfr#2O=vA_YQr_C*sMfpW-+T9B^t${3XEk2nKGE9l_N0Cl&qT~Bx6XLTNNgm3{X^1MVVAW5=EMfO^Q*LL5L=RWhf$qv7*gHWNAhwN(ji!EHg4Jl*CAcV2sVIOqwP{VH;~8q@sk45|LveOrlWKOe#nb2&xj*X(U-pHKHpaP@^c-6^%u)sx@GRhT6t0A+{<jQM449i56J_BFLu9+_y}c65ACeiXoV+LQRE538JXkSz~0$31lWVq^O8#2H3WU(KORc(kf{)RyCB?(?v{SO=htcrm<^C+^(BRpxTT@R!w5iTHM^ljH?>0lUqemV%V!=P#ZFB4K;?uDGEr*MMTYPmccSAW{50FMH-UA$jdM_Xt4&&Q8F;YDqA&-rZk$FL8yU7F==T*RBdTwQJQLDGe*+Pu(UEvCSqcuirY|WDvcFs4I3s(EwE9HMrE@~VTnzPNk(j=Qq62yHpa%SM%yz@m1bEin9_)vSu<oXRMoR0VrGW6rc`DUnrxXwveOxb6lIi@B(qS$Atsi{N^ERK&07s^Ng8HLXeii|WF~BCEoN4uZH=KcSxuCnlM$FnrJ_+ynImLOY(`?pd#;tD!x>T<HKHp<&`4y&L`fK@mtlybA|nx!DoX_sQAtroQ)MzoHs&iO7{pRmq#+V8(4hrh?{|5Y2$qZ*n_FnsY?ESUkp>eO0JAJ=Hc2RoDWWlCk+7sBnG*~VOp^-Cu_PkcgJzW@Q8R4`Or)`FZAK=|L1xlcXhy{bq)H?-3JNP4Dr}-iBT2EMjjUqPtp!6ehD5YvqgxvlW>^xagF`lEEsd&Ss%C;q3AAF^RK|m3ElA63RTg1wCfZF}*tRuf'
    b't%``ok%X2t6@{2X7RIHlN{WgrM$&DBsy5ojHfDq<qKanGqP7i<6E-Rcv4W!1n*>o4Hlr9xBO!*GMj|$=ZBeSWF%TkRH5Q6Q+f1u0j7HK{H4<tvfilu%CKO)k<Z6OQ$tW3y$ux+fNdU})W^E~wDPfd~m>Ozih@cRND+Pvaqe)Ssq03h+ib`Ncgh-(UTO~%+RBFcB$+5I;gh;Ygv9%S9T9RdsT-HNsF(8{-n^t3OTQgG?f|v}o6}1hmjf&PGZ5GHzt+1O>ZKG>a$bl^&TM;J3RJMq!*qX*EKq|1NP^uNS${S^Dn#F1;qbyR{nqo4`DKZMtRkUkul*}fIDy*o>WwT5~WRhwM3bxX%EU<<(qS|dusMT9CjMg(S*#%KaR5HX(u`#h`N-0LcNf=2iP%%w4NlMXbA~r^nh$O>pnnub>AS)TRFsfTh%V<(VS}RK_EM^U`F(#xol%^AGHIfZYnMBaG*`<WVt+g_UP`0L6RMf?=rlDDBO(xV?r3@1YAu>u*SraNLCNn73(JZo*s!XA3i7~OZ1t^jrwoMS4*()GHl*uzl8jEQtgsBNDCXyLw#7Lq=GLj8LNQp^WHm2JPGLo31R*+;PWu;M3sx7QlqA|4<42d?ewNX){R*P8JO|c~<WC<-Tt5q3W6|%4^X05g<m~1F)O4>G**dt+6SSqt9*rOShgJV-{%2OLQ)|OFaWeE+6OJ>GY%Vla%DVbWasWU*6Y+0G5D=iyRNm?yfu^QGBG}bMs){U%EZB{E5jbxfugK3$iGiI!sQ)O+jtckR3RVl2tDVS?(8jXuuD`=|~hG{Hi2Fk-~8!HCN!&WsmDS;+zlQj&=+O3VYv8@%UBQZp_n?|&1n3StqO@wB%Vnme75ww(>V`e6zwyBK>#-^$*O<2*gv1=j?rrS`BRyKyKBC{DW7TDEB4Qy?s2|$x-ZAg|SO(ip7n%J$4qPDS7MX5tnTSl=-sR)La){Iz+(iCl3s92Jz7;TW6W>RZxS~XErwnbYZR<uoMHcMKlv1vA@Nu;rhZAp=)w1KQ`Fx1AFqOENh*_4S;RY|lo#WIT!6j~A{6fF@T(oI8QEf%91X3IsSnVFI@#@Lk@niVOQgvK^yvKo!Dj4M{GR>n}wtYvIbs>NGkm{w7e+BUJEibFLOtZK1qQ83x9j2kG#(^Ru%n<kW#S}ajwg2oyGGBG5ZBTEP{$s_`lMhuBe5s6eys8$IvXr`^REV9<yVuG+%j9N{$#e$`%*+8L2QAG;M+hA=;Cd8XiNwq-Pw3{{-*3w484W(0N8&fb=Y7DZ1vXv`rqZ?9~%&n<LGDcX|t+XuJQZ!aHQLLy@W>Z;`7Pi@GDFvF$nwes#q{XRhY>QPJMv{zeS1!Ufwvekv+fbE2TN#^dQL=%yrfiW$R?Ny-Y(|Z?qZ<{AMQTl@VzrBCt%a;gHi~SOuol#-Wmd?WY;8uuP*GbpH8TpsYTIhe*jB+t#Mr8BRaVe!N^KRaTO?a1$y+V7VzL%eQCYG~)KNu}%S{_JSjCN|Bx*{NV$C6<HrTb0BP5xdG}9!dNoEk!5@l#=NTnMg5mGB_8CJG{YRU^q3TZaQHdZS^v{aHsXtlL6sU<Oqstt-@vK6Cj$`oZ-G*twc+Qy?`$+0yW'
    b'(N(EL!WCO4$+kAxO$BHojTVeFZAQawMwGTKi&)q-lPs$<5^6TA(po4DRg%pmmc^jbsU#Sp8rH>OkVs~jlA|#N3<DCCO=Q+f43f%8ip{7pv5L!SS(PTE6x78sq!vuAAfy>lMM_Fcpo<w~+Z$q<49dpTjMbvlT1!PS7@AQsEVd1zF{q@eDG?PIY^iNf4BBloQL0oWsZAz{C{`lWX_F;sCR)oCC8i2k7G-QhDX7I8R$`e{Nwq|%tY&CxjYiE%HcF-l*exZLMHVQT88CwyMWU>vHf=J<Q#NBtX)Pse6^&v^F|rd_O@>vAVQUtRZD`20qh_dvTGDG8#-OZfNQ$#dZLwmpqQ=Eivu$E3jkXI(v|CZJl8Uy)wG@SeQCPM%qS>gzBVk4;*i_q8fXt0$t8I#lT8(YCD{X}uSz3_`6A7ZMtZQP{i#0$i1kp7$MwN|~35~GIl-R-|Y-(88#T6{twrrLS7|l&>Dz&MG*eg)1O|&AVrq(Ts2rN~$WU{C>tgW)sRutK_8nCQt*_MeI%%p8gO)^N-YBZ9SVm7AHShQp|GZ8IJ#E2SXQM883BGIOn%VN<*mSt^}7K=nCs2D{inN1R*p`xNdlTd3FjY3*28c0Z*T0$(c#BCZ2B}K7~vq^}c77{kaV{BS9%t%6&CW<V<3ejd_p)oWRENKy<1)?fM7KBhTFven22{T5*mW)XvGf63e$q8DbjaDj(nYJ~fBsC11D5Y%FTE$v1i%MxQYC#o+S+v%s%A{B-r6ML-7}jMnYG$OiR@q|HM2e9zn4;KJLYgC5NTM`FiK0xDNKCC7HIYSRj3l&dRwU9!6|-vFD;TCxCfSN<Dnmt<tjLKFwz9=Fwry&SBMMssVL~lqDvbt~iy1=`P}atlHnV2Q8%=F0vna-EEoj?GreM@;RjD*(n3W95HrBDNirZUdW?>|itSboEHmn$?%G+k3#H(tE&048cWZOpDNoH8qS&K!r3u9@jEMsaRXtp-VCd+FQY9^AbP$f3dsHl{J%Or%9P?KWCLe>zn**26(N}>rRvSwvwiH)XgTWU>ap<`IWl2salfJr8;5u!3xOi>!hYBeUCS_aE#*33l7S}jdNt&OUxEt#xnri5xx)ta^|8I;Q*MM-3dn@nif+g3578#2XB8&+bgY8hFIX0?hMT1JZ!)GQ@oSur$$Y9^U%vf5TnO|`TsHdu|VVJ$YTl-j~-VPqCe)WsCav=*{jjjURj%9gZSKtZN$MWwMMWLju8wV0`7TQ<}-rnF^+qexpa#*(6D+ibIGrArKpEv;cqiWQo+wh=QkO)5>J6K1MoH4Tlan24ojL>5*ts!ggkNRwL@v8dFh)fytrK@u&p#MLo2u^UYc*@UA|YK<DPvqZLyu_?AKu&l#Y(%4pN*x5r?(Tx_gGRE6$2B|jLO<1+GTTO(9Hj7xTYzZ+V8Cw#qMx$-5MH^VHwi3~_Oe-=g8kuE{Wg}3^CALtI6<LxB%T1a=N>+jvAyP?VDJhAe87ZSh1W|()K*o_tOEo62RLQ29v?*A%jF_UdiDr~$qhJjt$&D~EQH;u#O(dygY*-~TXvW$$#bnlvv{s;DQE9PFqA9g#4NPG&ZKEnN6=PvcS+H9g+HEYFih?Uyvs7biVrgX4'
    b'WoB8X(FtgZ*{m$VYZ{FkVv@!*wKa;G*hH9=*v(00Dpah=tU_Z+sKtv(5+*dtvXP5KWwBtbnMQ3wERthwhS@4g2_&hBGB$%kvkMiWnl&h+RF$EDwKl~W6E?=OshUluYG{K(Q*3Q0BCN@bRAFYcZK;tW%^H-(%7|M<fn^F}WKn4*L8A<;5u;RUD_CZfwNzrUl8v^bWHl9uY|Sz%OKUYTK~$xQX{C_R&7#_kqhg7ZN`abaDAAJ}GR2b{D2)*UDlr8uw#i1eq)kTJuxwSLRbwk{iWoFawyN17TNJIcV60XdmbTeR5SwK)GPZ4%j5RY_U@5l6rlxI51#Oy!psZ0?+iKexTN`RC2Fk{5EsD*O6@_NinOd6)Y$=$g$_=zs3T0LppvzL*6^vsuR;096qiQXzWh9MFD2o(Hs>Zgc3~j4bHf<`*H4RB@Es0H%sj{e5vIfbpGPcbjOfpz%8AjQeL0N@1!&ccXv4*8pv@NZhNM;trtw;)CwpA&aO|*kkZtl&BZGyJS+N&EHnt@EL)WYuA4z_AG%~`rSQkxBs+Jj_UDr;G_SlUu$B%?K~%xNZSP}37Eu^A|&6`I;M)>K+;MQLa$2#Z@4W@B4P8mXF17{gfD)K+3-lWAy@EWpfKEmeb5QB`EoL8=Xsqgp8_wAqVg7=e_@YBEODvNIbRl#@uB%+(qwwu%i!LAEjtw3Z`jO|Z6V4I08iQb27cQd%H}YE7EWNn$D$X&E(1vqCMBw%H3}A!v<j4Q*LOY+G4o#RZvLV7AnzGi+;OnHnlFSWwl9){Oy6HE7t@(YB*OwX~tERBI6ysI|7#h>DbK$%_ivmX<b?Hd|4nESgD-Boie-noUNc!%bTvYh=<i#cMRuRx4Q2jM_+OrJ1w<3dS-hrDC-h#jTB_Y=Tl!iG-_UjG!qg6C^UwQ&KijG)B}$$*N-*B~3w0O;NLDn#RTo6jafYNvLKKS}B`JCaQ}t%?&0bW<sRel*x^(WV13=i6I$aqSGpkCdFWi#@d34HHjjkwi{IqHjJYS8cdObq{7hJF|3FHi&CR&OAx3k8D*1Ltk|r?n@KW&#Zp=}6w#6`7~2fk+BURMsLhia5vyXLOqAP8XtvQ*Xw;i#h}5;LEL53D6j^N4YgRN+i)KJkq=4GAnv9!dpwYICTNa|NMz+|aYhpIEX4uIh1x2wclEJoWv9^h3)f$Xc(wb`~OB%~Y(XB>mL1k?~D`6z6Xqu8{(o-ZNsbsb`lPC!@Qd?q3(`>bf*sZau(M41gLu?{pn@Z6Z8!{_RDHJjirCDuE!3tC@T3aZ!n^p#OyzU2*%tb6~6{0PcGZe{Ek!ej~HKr|@M3UA`l2BNgkP8z<Gby1U85lxR){byUF^NScq-e=mNlg)}B{LK@Sw<q7GcquSl1V8;3YDUXschLHw3=xev9v~#maLQ-EW(*e%(R556q7WY6dPojW~^#9*fAwBv}UqFWkzbvXlhVnHf5=)nUqG2wrf!;SU{zOCR!HFN>!Q@O{SV;V8Y2EDHzI&M41f}A!KU_nHp45z-FQ{%2teGj95f4Wu&51%F>kqS+f*TGA2@!7?_h~NK;B$Nli>zNXA-<QrVPd3JppKQqr0OO^LB6VKUiN*qa!PW=diyi4;Mk'
    b'XjGLM0Fz{BrV@i8W&%`_5YlW*CUWN1+GLd34I*r6<#IHNZFgL<M!+K6u0|+CK(v63nIk}$#@G#w9Njh{16d-N(Mqt0P*&Pil(D6;TPt9&5nC-|Wi^(HuqLruNHP_gN*RosA~KDQs4axiQM;>#DWMsnG|9HvmZVWO(PK!a!!|5xB9fYjlF=(@fWiwDMpDUQF`_Fbv?a8rHi=f&$+pI}${9_Vt&D00D{RcB$t6Pykt)nZve^>Nd$(0oiKcC%GB%j8Ce31MQHVCy)FMH%Y^==1VOf|8+9PF*vsjv$Wn#puGQuTmNuoweWlKv)n%JvpEsZve#gbS^7PO{;Eex2lBDJ*CnHt(Hrc9`jN+>C<kp_~5vRcJyQpzc*mNKJRW;ASUjkTInYcoW$W{QeiB(1Wtqiv|x+ZwbK#xa{sgi?^m85ON78Cz_K4I^P$u~OS*8knHd3RW7hvZ{i~j8kHwgHfz$mMvl}BvNf-Qd-#5tTxrQ6m3IdvXqlX(Xm#gBx@QJWUR9@8l!C(Nwo&0FxDw(nWDCmHb#ur)|qA&3PhV0)X}S9piPpoTPteQF^R22)U??q)iSn-)uPo#1y!;|R<zkeK+Rcd){7G|n%hBbs%axu+K}4T%@G@HG>q0%(-zv+Wu_#>qhu6TVQpI*H6+-qj7Ec4fts0FmRl=oQEjE7TQwM)D;cRNiEC!4P?4HO2_>;oZK<|NhLW}l#bULzTG~q%nVPY(u|}q9+JQ}*RBa1oN^L1t!Xs5_v2AFOZ8XaoT5V017NQADY%6MFZCO^-u{8=Mv9nFFXrxP6tZ3HSfs<@yQ)JM@gc~T0Dv>HslWfW)pqgPKHl{%qnJpS)RH%?<Ss0s1WPrv@gi<n%jTIuq(M*)43PvLkMHoqCP>}{Uh_be%8bMIDn<kQyjcB4oB}|HDStPV1n5{`zvqG(nGg!uIkxf>lX2C$M7Fk)AAh20fl7^~8NwtlQtlMo(U~4SW+SszzwxFyOnJ`;fm9m3oTWXD#n6Y7Ev?!*-TEkeR)nwUJO<Jhf5p5(`TG?%iv88P#v@IhhqS-}>GFnS!%@bowY|6HXtw9iIw%VGSOBJyN8K%)nVP;K}W+-AN+F7ZnVzIU&volDw1&x`a#cXQIsftq?W^AK1pp#i;vWh5HSwg7FHMSYHm1MToN)TzbEmcvpY(=(68MckAR?%7mQDbV>nucm^sA8ton@u)S*r^pMv>|M;YTIo^4TTcIwl!_F4TWHuY*Nh%RGTu}TUH4*mS(gOF<EVuicFTtiLH`S8e2hHBua@C7KYNyrkdK;#9M74TDHZO%_3MbhASnrGgCIkt4!2vNJ+J8T8t|im{Th;OvX^mNrp0pZ9v-#A}q+WOv!1rHe^Z&(WHqfO&cbfZDom5MNDGbK%urOh7lCf#$^c^6l*qGO`2_+NvjssmaIZ%WfieOg|)RSMv*YpHDcCOtQ#9!Ak@a0si~Q0wWOg<jG;_I0xM|IwHVDtrkb@PZ3J6LMU7dhmdr^N8)7nqRF#m8DH~HwMFnFfR!oMpOp!`c5@TAlZLw{v(32=wsx7e=hS)7p3Zl|!7F$x$TFW6q%8X<+sA#QewM@;bG=pX%Dzc)a+S0PI48$5OjMi;h+Dj3wmLeNO'
    b')@*BOD3)4dHAJ%63sPH5HjGU*7K<Be&76^IB3W%lD7Cb+WwAw)m60<j*0d{41Ofs?g)<oz63ZzPL^f$G#-b!Z4AC^ki%2vCqe^Kcf~cm3f@*7GvQ{>!sWiw@u?EEyQewrif<&qyBHEI(X4(czBHJ>VmMo;k+B9oWQ)nA9Y_$av7Obl!Ak`T*X|P)njblqTvYJyyrfo);n!_?krpVT8lqQPBtW?d4D;i8jrjnIuX4_20qK!tzrfUc`YNJNR$unv#7ReS;+ES3QAxyDRNk+vcB#dlWGz1YFB!Om{kTW$YFd7MpHbQ{NNl7UbXrUS_Sk}T(2DEKsFsN)58Vp52GAd<|EMhTeqbAX$tea6JS`1o^wl!m9rcz@T4UCXQkfu>!w96?dQ&L1KiWotQ2BZ`*381lonJ^58b=j6(-DpzV5h)~T7(tXWL264d*)?f4HnCfqRyN$*8%m>O)`=lajj)uFm5s7gTJG)L(W_8xieOeXY}nmw*wi};TU8d)ZAGzbZ0*@7)+)9tw!mu|v6F0KB7tg|Z7im>nGtG)*eqaDqeYpc8x|tOXy&&JY(|Z0HbSJR+~jDBMvGdpYeuoFQL3?9XvKsQrL;+`TN_nY&5f4EixmNq$yOq*7R9vzwuvgET8(QZjT%d3Hj%Q-HL0~rX4E3K*wIN9VAUGiU}z$0G;3`YtXeGrsy4K<1Z`NbTWyV4+YLhnX4<i`g;ASjWi~|GrCU@hVHVL#ZLF1JY>|saijA7e+FLVFBnr)%wJSEtXfd{oZM2YRv_Y++#;S_YZK{o;(Q9l1Os3kIO}0}pKvv0ZsMae)LP1s=0#%qrg0{@84MuEM3ffl5vRc8kirE&`3d~bg3ntXrTQ(`MHUm~7rkc^K8)Vi-(QJmzs#_&n5p0_%(P-6JH6<3PrX+2uF|3*~tx^cYgAyiERA9`Ok{X~Hi743H8#a_7OhAewX)T#5EhYm>R8e9zgsLktWJZe++DS&iCT3uUO=DwdKxJX3)=j9Y#??hhY>AhbLuDdmi9ESGw&jWqX^}{>5*dt<CW{1$Y??%jrHx{wqYR*=kcg=@8pLXiCNZdsGDx71h{$RR$)HUXRHdmCV`F42lS6GACPcPbs7Yo^N}CNt8!}}Gv7<zVlE&2<(ONYY*xO=@V`436h}hOBtXQ&Q(OVm0v83Bd0YZ&KHDJ+W6}6%<w%IC6ZD=)$(XA#zHnAIE(LsxBYP49O#cd|q*wM8XsI5keV-_lcqiT$rlNvP}U@D3%)S$7pjf&B<k+qGJYBePl28xoP*tHdn5@xc(5Rx!p*wrxt#<U9~Ac+!263U{qVvAzgF;qpi8HS}8QDQXODVkZbYBdHnlS)xcHW{W;C5>r@#Kn?>Ow@^@p^HK*5)u$bOhu11a*~lSQxj4}GD$Mq0T#fU8f6+#YDAeqNZ6@ns4`7rZK9@ZNTyW^%0fg|YhtklS~i1hYZ}pNOJh|bw#6G7qiTURG*VPZ4Uw_388K@W6pTpG2_#UHL<2#KDoCmrYY}3$Lc~(UjUvh$P*ZGcYJ|Z?s0!6ZYbmy-pw*d_!z*I2f?(F8MXd(L(XD8<gH@6>i(^`f7|UXdK~<AvG*D4vYAJ1yt6*(bVl|6s*dn&two#3W%}uo$'
    b'g$UTKqOF$IR>4h?ZLz4eVzEZrjf#w0MT``oL91xCN+weYg{=}wVk>CPrBP`j&0|_kn$4ABlo}|i8n&#XZChmwRt0Tr!4lDCBoU@<jE07r5SXJ$WXMWkn9O9T1cpo*t3@)_N*NP2BF5Gz)|HDCW?5NFNv%SF(85w$5X6wnNwUbWNm#72Bw&O@ridWLgc-1zHX~VRv1v`JF>P%dS}atUG-|fPOp|30D<xY)VzyIM+E=@Vu-erY*gAK1*E_pJRYF^BMjDtEw#`PN%e3omuHB1mcIBFe$Qx5>OJ*@mLnzFu*@`t_&7)gvSjAY|THNJCY-vs1!Q{=;DO$4>#%vo>t(wtn5v(I>Z7XJA^4&6qQQg?pv9)Dv#^sA`&C6W2%*3WPHO36-MHJebQ#st*p}H$kOxU2=K}^cpnOMTMG^s|WYTAINrZ&x6YTXWkwJ@ehwpMI1nX4Ep0!G_rt*}wDhF00A#cb8KQIs(2b(pFh8+0?LS5DfoS(Ia}>uLd6wyau%hdCVXx-DC1?&_*7lD431p;xl@Rqa)@B{G{7*rRNw9cJjJR&|G46l8*#TPJbW5vny~1ezS}CdSh$)}jirp)^&ZE6r|fGbk%DO!8;tvE`e|S-RL(DC=&Hvpc!b*LQA;Rx3rUSmkYUoaE70Iao57t+g=OSZdOyOxTxdi>}7|${w|Mbe__7t7U90j@_bdA*#wNWOh3XWhT#PPQ+VDY>LEys?{bC8mlT*HdO=u7@(|^DXfMG!ft^`<gfrg|M&nfH&33|-tRrR-7~9uj-rdUZdt9Z)Tt>e>+iPvZgqD1J>K)s6u#PswBzh*(_dX>_0J%_w?d>)NKjMjHZ;+Yr76iHMLBAK0024Jpw7Uc3Rcv>015yVKmv*sC;$aj0)POZ6i^fZkPNg60YC~Xwmolc0)bUj0?{<m!6j7*8W`JqfY6kVgwRkl0!G#f)tFEP00O802>_CS03;|f3JX+?wrt8Kv9!$^00Bl+p;U~`R>rYZEkkC+4F=GVLWLzflh7p6At;J80!EZd8jKJm^+`mOdJ&K&q@qa}5Cu(2B9LSRZk?$_kxWw>vk5aan-wc2$|!BIN&zzjY;3V&w%YQmd2L=~umA%-hFKaA0iIe_A`k-P*;{j2+j5&_re+!}Y^k)TWj1d+vM(B%-dJ8*kwQrbh|16;DiGpHKHXscbMe){AO!WvG0_46*I$^Bw=~dZ50h$8HEn}?8#$t_mS*z9qfdC|h_qI=M5G8c2-c%)T)wZKz0Y3z`|Y@wj6qs=q>eXIY+*Ym@||=m6m+yc1HeMkvH+sUi8C`KP=bnO35NK%L2hONCfgux7D=p!%t|XnmOfsepXc1I|98G$Us&7Tdd^*^jjlFJC89NMIW1Cm4z_-6jCG%`{dnDAP;ZgYYBp0gred+RB#}s^>*oR=%31Y!gy|9_5hEfnQhybdSTW~bVJ*U(z1n5uoY$8q*f<fPG*_9qb3k88`K$scrx_g_m5R#7e_CYFs5V)5+G)I;l0fMrlc-j8y|&|{Z$vgBCG6WPWd_9-v6h-ei(1(;NVZ0l)uURQ4PYS^ND&zT&hLi@Hc6W9x&+_|Ar=f^l0b`*&1p~XdAd@_aWJ$xz>1=PfGaa-)|Or8xROD+'
    b'2v5`O_Up_nuA<2UndT5}FsCpG8-L9&ASdfg|7|rlI;nCi3;Ca&7ClRVI!fekWoV&30T<X!i9Do~zII~D$ctI7{vb$OF3EsM%R~||)?)*XD|FcrkC2w*p(80xyA*<Mmzztp(dQveLCr2r8$))#?qVx$b%6I0D;Jx5(je<*5n!uT)~>UXF6{&q&LTD92D|O>&`8nr@#Bor#8)yT1zAk3^(k+gHt0-`73>L4?(9(T0}Gb`8}n;T4YIM8fOme^vEln)eYk{k8%#_DC8@u12ABjTpe+*xRE+N@G8o~U!bz1h(vUCS*#B(i@XT#J2^K6Me2XC<C;)*BSxZKnY?&)9S!J}#BWt%TR>NwcvXX5Z1YTdhR?5BeiuTjp%QZ51k7nQ0dPS>w!*9LcU~TP)LVh)bJb}*GRtA3P>y)XXz>N*ixuD4djF~C<@85EL;4y@U%ED`HZH)I)k=T{84{}lU${M092nuR(sU-Oz2C_qKfHu2~%sFb<qZHfZJ6j;HJ?frlZLuk`rF`9>tgW%Orphszimg58OhG|k&So5>a?UW)man_sFDXg}h#X;ggEmP51|nb!nh|Zaod`tU8f2MTY!dfOk|Hk2B8vnKtb_=2wJaicr#XNznX2v6LTW^48yDxZxZ<vDq}n01eqAawV~n_3ib?gRZ%#J{fi1LOP^vghIRhaJE<K?mglj<1+myxt<qF8MD+RsjcHrSSl)qqP`e^-fCdhr1XVPLQ$fOX@xy+VY5-4g7LP%EmKp@s`<{2@oTL%^#;b$HEuiilE1Ag=1Z36>!cd)Dx&#de^D6v?O0w_o-lZF-TC1+?AXWAhe?=lI|p(3xVfc|v*`J%5s*RG`>gL~)^f=Agg_R3_faSDFYN_V(_*H8SK`?f&)RSiV0|8;kT+7&-<->f01RG;Y~h$^2m?$wIf8TzWW##}-<AQ9t8OMZqQyp-$b!pN``ghU9ij=EpY<~v5@!GkUc)s&(ynm5w&y`yQPNm8Oxh059=m+VQz3dJNMz&5R-sy4us_i<W_7&Z%JD*SbIdAhrkv|Bc!BvP;qU}GXNMWRN`m-E>2ebe2ewp`{{KD;q)L8>gEqfwN`rrL(ZZGjminuUx}L(C2{iO<Was0$%}G-`twlGJlt+cRRaEtH#3wW^JiXf1Cwe8uKI`BmC%Z4Ye(?QKfcv9)c6p-n|JfvYyQs5Yvb64@oOZAjQLSki5%R@%0sE||Z6uj>r`)38u-%X>2{B@q#Rq_Kd``PYH6TVLK?_TpWtM#jpt(ac;y!uy$rzr4&j9hFfDxI!U3RI!Bqx7MJuyQeVc4cZ^R&2gFsAq5#BU8_IcDS^w}Ka3}!%+s&>9}j%h8&}q;npl<@Z#K7D)-{Q-U4-mZyHl*%(W@&BK&-8eS+ZZ}zaCw_Vlx~`_21rUqC-W+w=7p|?!C%25R*GHm-XggxEPH)W{(m`9c-lW`zyNO2o`Mn&IREEk4Yt^mva}%0(s_k8V|c=z*K`7Sx}nCoZ*4$KrbW#utFALN77EwEY$R|UB|ZpGtXbWf#A3lt8o;>dV$vxNpnG&+in6>tyfcHEggj<SGIeB2fz@<xBS#&dM;p}VrMh|!d(}jA&dv*ppvo1Ya1@Sr6MVqzLOA!9n>o8'
    b'`BEXz5XRf0?uoS~Zo@ehLnoc)fhQ1vph8{W%rj&?MAm7~EbF5sjmZ_RFECIu6Lc@W7UU%S>R(5y;b*unF?9_{QTLnctky}HpB7P59p$3*76g3&mbcD*t;*i#Ta&ytdA2?Y2zg;GwqyY%7v0}J@Z~HI8eFkv_Gq=vNmi1naO!UjJj`ZBbRi^}Yy4$o77<|ik+#RHv3Bc0?an~Y{SaLQOxR7{xw(@JTOjDCXl*k3)8|K!$3dLn^X<<P2gD?i10nBydz;UY4+4U~QG%_d7DqDV&S|<kGrfK9c@qS@B0^?wmiStUkc`xX2TfjYTrR?2GZ*(Xs75eCSF#-AY_UYx$jJWpyEU$lXzgvo=wkrItuOQ2{l1D~qsY9@ggqn>+Bui<%IllBn-_rsuZD3|w$rO}d>&SAz2t#Axxe#){6&EUgoIfDJ;ReCDRH=cv@wq1Yk@DfbrIT8mCKGwC+9yN-u^7>0=64S%+-c!WRpotD;2Y9HKQg)nUfluVF{I?sS;9RYbKRzDr0QQF;=oLffN)%Nt<fhko>YqP=Su+a)m+#4(~GR*3*PG=@;Br@3Vu#82U(WvigPZAYq8GD8Y(?q{?bgOEOrkm9;ZbNhYQsb$OWwco=7GU?aw`7nW0e(n}RdiX>9g0&N(r6-KqAYh>8kHZxN;NQ*5t)kO`G89=PfO<9y1Q)ISnt%W{ynEgu$7ZOxfF+f-m8fL6zHqDeWv4t}zTU!uqQ)(vFO_8)#!L<WcY${Bw>u1@U$*3p*grd-Gl8VI=+O{<TMk$IZk}0&?YEx)yDr^?WZBu5_rnFYbTO_uUY@(YA6wOUWZAxvaOcQA!Yy-w+0tCOmCRdls$s3fGB&toChvLUn-t)6%ZCKx1L~U}2jQ%>?%Dk#Aqiq_Ei~fFf>G8&zL};E}6o+gqOv5c7Y|;@OOA#6R=2MI-1?pG~RthqvGxHAjL;1Ds@RDA4etXQmcU;|MghFf<ijuOUK%tfylVr&tpt2CnCMcCF<EF-`Fqx)`OC-%BB3UM6Ea`QPdClwdzBSPxuG<IfoZ#EE-^cmD_jZ}@Hzssw1kbIkHR4o_$iiHnZgBx`aMp8|jtUVDG)M|U3>hR)RGV6g#acz12F9(DD^pRjjM-S#nJiN(wvAh3WUN*xG5}R%wlzf<64MzNkr&Rj%8j0OvF5q4iIh?SQK2%GC8K1LG`1T_-gxu7aMY&NTMED|j7CLK8&GJpRHhn6tip>**(@lm7^Vtl@@93jWoFun#8%kaqNLiRRyNxavYMiej9Xzz5{iQs3X4%&6l)cvwT-cjt1E3yvs%oLZWNNSMxiaGDIMI~MYTk2tZf>LShh`*8rrO32BghtF=~n+#*;-xvTb8)MYf9@Rt;Jxt46V5Ed<_fipGeoipnWjO_sA6K&GJDw!>;-hE~dEDM;8zwze%s+i2RhD={H5RS|0yT8)i_wy6!YY*tOITQEqWOo6C1sL`se0jjVzbZ)Y|?lMDBl+Ag;Zko}JsMyu4m89Psv7!)2h%9O~8x&S8jBN(gRbtghRTfZ_NvyFEA~4JbjR_c{LnhNC2%#xh$~7}6wT)Stm@P#iMQm!=wvD3LsVLfwjcGvJLTWW^#?qS&ifsxuRU1gM+gPeKZ56XD'
    b'Z5b%Rn{1|LtZj->Sf<sIZCh<4RcsV(K$C3CNj8czQMDT-Hj8DoR-<fIHHeF7DB3A8Nwr040^3nm#T060s~b_YYR1+et0sju%FLmfjLlh!Q()UzU{;N7jjLj<v9%L6(@hF(B8j%zD%j9#CbFAFEu=P!X;U`ZiZyK;Rbtr+Hrh6gv|B_L#cdT)wl>iPfY{X=RwydjEd?;jHdffm+Zv^cX4;B2HD<~chE^mhgh7jFwk(!4iZxMMf{kJ$Y-l#7ZB-bkwNY51EgKriM#i?WRyGPPk%o<{6-yM!1vOHduvQc?v_-L4h_q`)qeY`)#FUyflB*G|QDXvzQIsfZ(iNFaqgbj+&}?m}DmJoMv|1>$J)OVPt7NqXd$z5y)ip6qt9*veu%el4p<>$<Mx$(2v0EA<h{dB(Nm3!3yS>FuH!KQ9BCIin=HPQEpo0WaQag3G4*!=9N{keMpa_g~5~O6Lw9J|bD!#bb4Fx96q|GH7{Wl^8(#TCoAz4^M5S1rVvmI0%wH1lp>-L>M-+Kkby4XSrENgsMHlrC$v}~JVF=ED~q9oX;EweK!EgKmsv}(|6B?M72u|rTODVm!~jYgA6NRfz)QAWwM2+ajW7}nU;qiu^=)&kM8mNttOgH&cKRw<g4P?pX2-yRtzHqum9Wg3b!ZAR88DAlp72H4t-QL8XDnzL%Q4UKADp)S-NmGeaN3Y#jf#CEEiTS`rgM%9yTMY3(8+N#zBiqtg&QiW}b)LPiEmJPLtHDb|9HlU$dieXIErK?6lu~i9;Q#Qbr0ai!~8f<9*Fd%9xY*Dtwu|^{iwLu!Ots15l$uS8an<9-!%}j)*QAXQDnLq?htXVW0B}NI7Mky0iT9Bxz1j%bgv21O!ZK;^sCfL-0jYhGgAhn{w6%`v)ZDONrplT9BGgN5A8Y+`hWR_g$P(h1OSulo+V!^75RYuzpirCOrD++BUjfTh)qYzlwtVxuqp|+HxD;rT!Mk{EUHjPC##A_BdiZW4YDKu7Q$w8@UK-xqaLeOe9i(=a)YZ0_<jTKniV?<)2+ZNcx8jDF7vSgY?8zjwO)JBbLL?D)^t+BOZTE(<t(G?3SjT$JUC7BVeB{Y*rlqD=cnuysklvf%esv>7L{^`OxSxCENl|?Wz7ZGk*gbk(I1xW=7BFMIzO{&;ziELkuDcTfO8rvHYwv$n+Ha6888lcsUlSa{1jja%z5<75Xl(|g8im+KN{H0C0nfh;@?(K6`A#6pp@wW?V@~f8GOlUSOM4AdqY?{U<Bu2Fw+Zv*pTTLZ|(-x%I(V13Q8x|S1q$t|fD`=s$TS2mI4W(NZuvWurwh^$V#I>6i&8?KOjA>-FsfyGnP)5}Tvl<x^(^5&0+6`lAGDVUx7Ai6kvSNaXq_ZT6lu?ZeVvTAv7D^<rXxPzMwv$wC6;h%}VytQ^(pwC+m~Dz>Y*evWpjO(mS_+FMh>0y02)CVKfYV8mmWe7W7Q~t@5w>Ma*wR*%F{2Vx$kvL%u^QDIQK&ZBEu^$;RTkDIEMbv~sHSL%GaAyCF)gEQpurW2)f;WID{Z2R+AUa(uxn#R*w)c)sJ4x36=*SP%Gs!5vO`N|lQOnyh^RHF(YCB>8)%{vS&?Yg)=U-?MzI?-v9%3b'
    b'H4LmZWSX&KTL@zsjTp5XMk=j~Wot<`NwkK=TM<T<X4QbEWo&91w#v3GlC6l?rqNcy+DM6I3T14jY6{ymZK;X{F{sovX4QeUrGp}3D;C8TttGP(D76_YLTec@Lk)uwBx4peQEiQqB9TfXYGyLQrIM0plw_ecDk&m1F&Ih;GR>kaY+9ogjcCJ4k`{v07Q%@vXxm27t(j_#u^Uq$q}i~nnnk1$K!rxw+eB@k*w)I-+eIL4L|VoIBE)JfwI#5Y#X(v%B*jT$$k7Fjl}QMcg;=px4O)%0qcYYtXxcGk!d0<qv9`&JM%pbKXsU~2QIevKv9?QXO(3Gi+X-W0tXPuCB^ym9q9mDuw!*e%Sq(<jv1k#bsI^F9*x59tWTp(I6wMh4vTZhuDO9B-Lej-ik|m9kD-3E1DK(>6Dp@IFs7TnN*u|w7mNi9$N;CpmRVIX!VP%vuHAos{MpH$xXf>)(pwv-fq>WgOMx$#?(+we7D<-sTXxNaVpw>-A7L6>yhHM42RxOETLA8w-#TcfhP*Jp!Hmp&t0!gK8Y*bW9v1rw$uu-<6n`#usNXlWANmw>b0chBuvY8`TlMs}l0G22s0?BF%QbiZ?>oV9gQi#;nY{=1BsWw?M$V*AK1`|_RO=Q7HArYpORTZeHWhEO~OqRtJL4=ILi`{(n!L@2=hO{hJY|6qGnX;DAXjDwJk)dzXb7M)3kK?-gE1Mckl(bqRv7;?OstrRzv8rq>S}n0dHA-m&NldMkX)Ljl!ZM6e7A;YM7|@{ErpcOZESAQSWvdecX#qCVYOu;SqiSrRpsdu&#cdU8Hls$`4HQ_`HbmAS$WWGz0yQ$0%_C&dtZ3E<sWU`|n9LdlrDUm<feP6yBuS-h5}{c}tQgy4Vkp*4uiCm%lR+>j)KRM`2?J@RsL7}hrZpO6B^gZ{O$C-Qtf7-JDy1p1TQv<#DX}6VNktPynX4wCjZv`Kiy4y{re-S@V2cK*#g-_UpeCk_R9guoSW6NKr6|KmrkOy6D+tyMQA-d}DpZLum?Tg|h?T7y8f|Q}M$#%JAqq@_Q7Sd22u)IHvkY1qA*LCP8Db%+hJm7lX-v|=A(d#<GL;HhvQ%Oi#fpWrB8nSesI*3;sZFBA092Hk7|5|CF`1=}Qc)X8CX{GRqN6f2%1~-TifU3xF_pH=)wURoT9RQYZDU0-g&QfOD5lFHX<Jihve`wcB8;}k*ol)RRViyLVw-J1h;5aED8(vB#<EGYRGAWDV$_Pm7{*alu#ptPO=yi8#E7w|ikb|hrFpq9G)M_pvL<bsR#QndX(-k)CeYBLZCggQT7jt9O<OZoY*r<#rA20KsHrW8ux&<7qZ&4oNK{11ijb(*Ek#5cq||L&5o(sBSj-heDm2XvF<T*)f{|pF*2HZ#+A*@k*_vXcBMlQIwUi*DjcOxpjg4ubhFOhDW+KV828(I7ji{q-Y-q|+wHB?Sv}mo8k%_TbX{efEN)5JYGb<F9GDM6j76w$+GRYKd(>5k;28ANFN>d4<N|4sHY+8wy#bT{RsIjWXh}tczO^VG$X4xjJ%t+F$7Nc5CZ4)t77%0??u*^iwG)zVlNfQw@wl>je3shCDuitgFMk>b8Rkn>i-7Q$#M%yGB(N#&K'
    b'K}3|uD7K1bjHPJC+Kp;9GL;w$778lRSu$;zzg^76G*+xdjfGZZjLO*9t&LRJqQelPsMa;HsM?ES(N-8SlTjs=L1MIRMy+cWELCG<s4<&WQwqYHVzF6<rqr>Gu~J1vFv+N`jbw^VqRLWj7RIb$F||h8Hq{lBLSjf&ts6!v+HAoHM93);X3GeOO9I)Vqh>%!sy2WoR?%p-HneSMwo0sHMQTYCEoQ7MR&2@{sMN?dv7)1FTH7T?MA{<>XxPT0tW^=ECMKF;EX}eSi)PDc+a{|P(QO#j8aC8uv29XTHG^AYSgI>*ZBWdb(Wtd1jaZCPjR9jDMO!kpijAp2tea@n6;xW81Zx`_nqrM(8j?XajLd~lVxcPu6|tjjL@iAkqDwJb8j3Y2YTB7p(o-=;WSJJRwxHUg*ez6A(Y7d{wN^IO1u(TyVkn|2GE{8Ph$=CPNXE2Ti9~3%7K+%76Eh<yYC@wWtt@1jNTXuWnpB%<nnILT$zo<<GAULiEJ7ABtrcJ>t*C7aVz#O)YDUDiqPD8pHc;B5Wj2&HD3Z}y$e>M{4K^f_%4KGf(nOZpRz|_3ripDB#Tqu50L_(>RK!Y?L|^T4!J?BD8jX`{Nko>6ShYs8D+a~3*sWtmwvDl?MXf_E7KtpRiHimT#gy9{MxiQ_Sc#OHS(=Q|6lyl2O%}5>Oo)UNL5nd)(TpigQMCpWX{#xg#8YN1l%W_+TQg|cEE{CBX`5CwR<UC&#j#b4kfw;HNd%cH&E3YD(!|;+Ws4G)HcY0)noP4ogGwoaDU7QUEeR`S15rd&hNLEqMv`PrfHN_cY?W!H8&X*dL}?00Xl!6uTL!c>G}Q}9W;HNsO(mwrw3KU7MHa=ep*3QP*s2+@sWMGyGHhmwDWWk(4UM+2Wh`uLnWaopmc(YpsIZ2tnvmNYYh+4IqgaMXurk>zV_Fkx*|M0dG?=Q@q+w05sv@yTps{E$R*hJrVxtz=t3?%KYAq3BpfYU~Y-t|(?<*87ZSA*Aq_9w>4@UUDH`TALYZj2!i6pcV3k=$%9I%R8WSn8d3}7INWi3%AR!~zEZR}fyu|*Xbwq?%L&U4M*o%7#vz4gkTnBdAZ0!%2%DOie<o0)aEyH25d{CUP+EQYq6$Xlu1HYafG>h*cN)Xj>!w=Jy+V%0(np^|3B6-<>YZL-j9Erm8jTF~vaRqmO~TJu`A#jJ+KQEOr|D=?s?22g6vsfyOHlxWms)rl;dMywH8X{e;N6`>ZIGHOk&Vl10%%3(=Z%(nX0xwKSmf~3?&(NSowTGvc%7}%{EtX875nxh)V+R=>|sbgg+wF0#aqhhd7+g6KWh&3~8QLLE~*xPC~R8}<>G+JqtHmWv_wu*yMiU<rEO>K&cMzxt~k+ox3tZPxW#>oY!O^DQ#MMk!bYAu<w43bGPLbhrJVoYsYMN(A}V`8vsHDt0(l^K<rR@hd>VL+vfCL)rAqBLTp+C`BiP>`%ptW#`OlNv|~83GBTSfHg0P};UNOEqfL%F$yMBT{WfLt6o;j5Jdu!(&!76&l7#H5(X2wxTGlku^mPHpQ`^+S)W|u^Uwu#?)I98)_|MQENsu=L!n3V%OxkK^Ux2_}i#$TE(n|GBj!{QK;6&sI+WRt8C1*'
    b'vr@LrSPC^HwhLq{V6Bv@+FtwKZh-t-Z0WYgkY!U=#cIr=fUGNFSl-U=ZMw{sD9Qs-n^wkWlWaEa6it#+U6obZq}eHK3bs_0vJ}}-TT0s16>LRD(ru$fM#ZyiwylauY?{g&Dq9k4q^+exVH;9av0FiurYi)tYgH|_7^6*=(Xk6<HKdzVHk(RD)Ku2CvqeK>*+^EDrA)z<nVGd2jasp{{Z+dymQ)6|h>cjb$wjas2%<?gjfIP9HKNvyZH=)BQe$muv6ERA1q9NFOk|mp8%CxSMzm$LnVCRssKS`6Wvwa-1!H9mw3?EwirOtv8c`_H8ZgpnphA&J3mV#pnOak3)Z1pEma}R$P*5!z&|-^5+AV_H5o0JYkxbRLR@+fQR-zKv)NE?ltZZ7+W}{KHGMiS)%~`U5vuKT?HM1zTu~b&9MOK4rMW{8cg4=6jMT&|lrfs&3v5i5tW{rfkV^LO(t&LO)#-OZiTTrEJD`PcnMk@@}QZYj)#J0f&8WP$qh-tM&wTocPi&HcjqiQvxw8{$6s!BDeHi*X7VX;=kR=}G{ZL&61h)J3mg3(5`6qd%Qv_)+uv>Q=uTH6*jv}|lvF)*x=wu&vWu|;Urv1GD_*n&-z+cJvUnX;Q?u+381nzJix)JVZhYA~$ZH5Qe&)rKmD+J&)GX|zVcY&KC_OKoa`+OdtbjT;+OVzyRiw#M76V=FQ8dFLNzNBiZ^tSTe(rV2Ko#T=zo{x%lZdAOTRl{O_>#UyNmi&#yPg|MXB2->BvRBT1E-)_6QN!w*pTB))&t)|KP)hMg5rqGS57Qq796KWEhM7AqwO@iBClD0~tWLqeP$y-&mD6OC^Y&8tU6-qV=GbxSb&dF^yNwTR{!)DZ=ZAymK2(~3vY;3Al!i|EdwNbQ^rM==w*-f_DNZGd1J0f-}rT5<lmdq;|vr#R!H8V?Q0<#Ro3@dFxt3kCDvcEZ0yDE{erCP=c#%3u^l%pust1C5Tqi6AK$5~BAWdlabYKpCiwM*;s$$5hM)a;e_z@3yT-`D%$Uo}X*)eVJw!kvh%s#elg(y9%$M%zWUjj>cUpqAPYZAzlr0+!0!A+Q@H*|LhZwu%zi8zBvXA+RZ1BHAjglVMF|O4%c1BHE)?wT*0>WQ=QLZ6cP7Yf-JKB-LUe0BwqF)tIe;tkP;pRH!wJYZ0wt+N@fQ7SXY2wF#^xiq=Yzk%(=IlSw6GV$8B@8yU0&Z5pj)D`>5f)NP|<A&rX^sTL|onQIg@w3bb^4Js`Kw%I7rT8)w-wp5Z^DAkgJ(o{wiqS&%($XboIsKsVhrj;8O#-hfyqbUGcl^P2e+en&F)>C6qtt3Hh8(J-~vrVZhV5?xZi(;!}tkp)finBDJRBdFVZBezVDAZFmu~2BEVzNY*#!A((ZDO{uYa3KsBQ0q*+9NR;q{$YODj?BCH6=x(ZA>+=7NU){6%`R|XcHkMY*dA7CfYVN7Lu{HB8_8hRW_k)8!Ku>w3f)5NNlyLlGz(d*hIFGwToh{7SM$znHiXwRA|MjnX$4N3atr^wJ0frL5ZMdCA84n8k-o48dSoOQ!=WRv|AyyBDO7!n5AV6sL5@%s>4yMSk^LIYeuU~n<gtp#@It-)f&OJNjAkAO-#k0'
    b'ErU|fGD_1EHYmu=N|lY0QZr;z1vH8_*i#x6t0<A0vokAgnyF2I)v>E;DBEbNi5p<rmYOzDYa1(SO^agM)fzP$8qv0hwW7A#Et6>rWG2Xsqiw2ItlLC_ETw|BnwC)!L6w-QH36w=YR#H$uxi$gYPK;HR<ewg)EbDjsW#giRBK|S!CJ<W17ebC4Q!i67L+Y&(Q4Yn%~+620VQTNDA|<SLabXzYeW{?V{KGwHnA455i~&1ZIaqhutw2ZO=PAT7LgXns|=RX38v9g0@&Kc8%UCfSgMU`%_zhaYh!3CF%n{;)S5!Y8MP+KHpR7#X*32xwliAODkLLDRgzN0i$!V@6G$qdlxamQ2$OA%l1&tuw$fUGHfV{MvSVnq7KxcdVm2)nWg51FWVBf}HA%IKwH1s^qDab`G>w{xlV;UXw1`t%HpWY46v)(3ZA?vCqgFAhWX+^D!J;&6t&MDLqA{%-Y?h>{Au?FoX*Nt-8mQZ7jcSb*jg6@&Dlrg7257d?Y_im3Q)1fKuvXSKNZFdA)+&lj*=7t>VKRcE*`cOoDM-^9p%G+ZS%qw5)*80PsH)htMQE&RTN@ZrgxQpA)io)lEV9_FCXGaGY-3|+sLZBgXt0{C7S$3_TN=f&QL$=`wTokI6EP;(wW%vgF_8>Jv|A-ZC5@~WN>GLrO-+SHqe3ZAvJ)DjiYjDn5mBlH$kSl8q}I@gwAGDbBUYrb7`CD;RBc-owIpqm3}}LbMr9bXD#o!yYA_bIDmKNop;4MdO*3r^5sYQ5mNgiX*_4!_iJKUc7}d6n6w*ZvskSH*ji}OXmPT6HqT1F|K}6MpDNV98n6inKS+z99V{M{~V%9@t6hbYD3~HjPD5^GMEJOvRjRj+BG+M^mtZQwtYGNg%l%x<fCWdI*h}kVcA%aRwNlB?SV;0FpiV7u(Ayz6#pr|&A%-W*SqY_(eQf;=SF-%h{CYaiRM6#+_rrSy*V5FL9C5%%s5+$@-B$~uQ8l|)nDNM<z(IuMJP&G706`HK5V`Vd27B(@IX;_Ml5W=i&v}}~ksEo|1kf=eM8pgGaV>C5|Z4{LjFqtJ5P?=znEfI~hLnv(~VNte<#XzJeYbGkijg2Un$Ym*(N;Fd~8I*}8qc$}qn3f_;Nn)T<DnQ8=qN1S1jF!bF(qy(YQDikmj8bILib4b%MXe;GD5A9$tzxAy1q{-qjRxAqtXmrq8nIe1voW;VQBAR$Y-BKI*dmD`X47hInoQc%YevdhNM@Cgp-G~Zq*^qBvK5vyR@7qDm~BQ#32SVbY*sN_GRC%8rrJ>^V=|(ll1jkAmeSH%5;Z{<(XdIgO$J(RO_Itr1teC=!mw<ut7U8zwxLamp-q}qsEZiEL})`qsYsf}j1rnQj7+N%NsStYlOkroTB5dy)Rv;sCRsBPl%gWFwWzhWiV<w8+Nj#41+q%nBW0^f*-30B&@G@tRAM%w);7dy(W<02uxcvWCZ&yyi)w0PB{db2Z7jyyGTTwL2CcDFMTMh4qgKJSvTdTItsq-y(X7L0RIQaZCeUp~ZBUH`Qc-P-Vz42xgtoPajca1jwu&?xV`8+M7%Nz<8ras=6|5Squ^QWAtX8NX+D(jYMzv5yYgCpks+Pvl7TZBKO{A-1'
    b'6_~B6nV8kFirTdpO12@jEu|$bsTA6#(il|?)XkK}*{f_4Y(m;ev9$%XluKnTl~US5t)vTO1zIvIHY*Bd%G)T^VM`W^WXQ>8tr0BJEfTh6vRas+OC%|@Z4?C+7?Vk@gBC2N*{W!^qP1#Ggl(F$6l_Xbjg%{GL28RonoA0el1(Eu6&jOc76l{>kk(dO+iOV%)e&1J$X01-F^tu=7^!B(VyLFd#->QD+bG)<Y7w<2rWTN4n^ldhZBUwRg-q3{MwV=5nq-t&5@|JMC9zT=X;ijT5hQ5X*$YvE(WKS{sIpRMgczE_wl-?1O{&(kMF^&X+O@W=w#vpR#Td<4Q*D_-gIX+`R*9ObTT-o~7}l8@Vq+<7MPWg;OJhkh7L05)EwxgbtVNS+QEj$1wu;FWlG!0+F{rG`X|$q+77ehrsI69`Xj;`xpxH(;u*R&|tY#|!)v;?+Vm6YtR5lZ2t7-z-vuIJZTCJ2;(P)~a*2P&iwX$nS48{!FZMCczl}%FH8WzQhWYx6W6_|}S%2sI_*wM6YY{e=ysWDcIOwmzDP$jb@ky&C|LejCewW7wf%Gk{dSzA!rinbQi)GH`R%^6y139YPJ)s3vite}j;CMcwnO{SYR(kW8S8iQEGK{nGhX=Kesv05u^+D10gOx8^{$r`p&jRmwtnM)>AD>liIBN?e0YM{mqMH^96TSUWR)-kFw#W7=SR@7+J5KN;QqT4n`$(ogosw}29B*Rk1G?7V~iAjS-scp1uR;<e?RH|$mskF8tS+Q(r+ahIZEvU7$W@VOb6{^N9C4{U@YHg)7($dp5jiW`B(X?0=wp&|R5^ao#rqY^aWt&+lk*3>ewwBQ-HmhwG)DcEaiI%pDC2XY$rIyrK6J-gt7_(TVv=+@HOi64lt(mNwNQI*%n+n@$N;b`F3r5jxZ7ecuO_@ewTQOA(3u&pdQrJssO)|4JlUbog#-fVKYD~)5+Sz1+wlcF|rpW;nWMYeLCaqyq4I0MOZG&5BD;m|7TNbQourw5zqhirO0kI%OMxd0&k|l*L2GzEjWwhHssgx>dt(Xl`Gi^qhwo1iXF{G;o(=l6ZLPCjbTC!@=+bj!PHkA<@WXRg0V@gsQXhyJ>O9e|J+hs7bSx~iX%Pp}g*{qb=OfXi)%&Zg}1!FZOTPjm%7R6gqind7&s#eqyvXVAZwJi;8RyHWL1ZpVTEm@k)Au~~?%}SM}u_m>QZ4HRqYNirWv07S8B`~95GfAs$8*H}BpxR>1Gg+0Ygo`1FCWxaVnMDOK+hv9}YN$4Vn-o^Uwl%E8gw-2mlLKWo!4ZZlG8r_WtZNCZ)FoJDTTE>UHYq4;OHDDAHCWqiG{!477R^e+RShD|OAss>5u(XiL0K_s1{#c&X(enGY^haXTWySuhDx@oS*bLtMQE)MZCf!RHicFRGRm`7T5Tk>SQ{eSNH#Tu*{m&FYG!2Av6E8BY*fKTt6^=Vnp#vg7(%SUYe|WtWm8F{nUot;s%)E36{Uk>ODQy_Xv~9KX2nU3N?KWrRLZ3cfk=!?D%)7rn$u)fX^kaOwMJORR9QBeV`z&}n?&1bYE723Wh#=!gtV5DmPFGeMo@~$wOed$8*5Nj+f;3|wo+EXZ3VQGX4_LMY--rp'
    b'l8m60F{sT(%|&L$plZgTRij!HWZH_cTU!>`+LX2hvaO=pirAYikhXx@Esd3HB`amIYz>jH*qcjfu(qpd4XZ|yBEp6&X2?-vY)n-ZC8Jh0GzldYiW3Ev8VyFm8&DAjrcI)(z{F}TL5Rgh4Vh@9*n-+3+AUzM7OjfbP%9f#3e?7GW~|t&TMZCK)K-Q>QL%!iEwo{#Em0I`*rI~6Mk6L<$s=tLG(wh{hT4s)O=}j#Y*kckMPh?gXfp)cYg(mSBV=t>#G+Q&30P{Xt(zk@!+Bt+>`1E7R4KHoRe$2{NT&)C7^7FJ00'
)))
    require(len(data)==2174516 and max(data)==1)
    return iter(data)


def packing():
    global BISECT
    BISECT=read_bisections()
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
    require(next(BISECT,None) is None)
    ceiling=Q(13997,13998)
    require(1/(1+beta)<=ceiling)
    print(json.dumps({"interval":["4000/4671",str(ceiling)]}))


if __name__ == "__main__":
    packing()
