"""Rational certificate for empty volume in regular tetrahedron packings."""
import json
import base64
import bz2
import lzma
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
    k,z=divmod(1024*t,S)
    r=z*S//(1024*S+k*t)
    return TAB[k]+r-r*r*r//AT3


@lru_cache(maxsize=256)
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
        if next(CAP_STEPS):
            count+=1
            require(max(x1-x0,y1-y0)>=4)
            if x1-x0>=y1-y0:
                stack.extend([(x0,x,y0,y1),(x,x1,y0,y1)])
            else:
                stack.extend([(x0,x1,y0,y),(x0,x1,y,y1)])
            continue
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
        require(val*W<=2*(PI*bnd-abs(bnd)))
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


late_eval=lru_cache(maxsize=256)(evaluate)
late_deriv=lru_cache(maxsize=768)(derivative)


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
@lru_cache(maxsize=512)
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


@lru_cache(maxsize=512)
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

@lru_cache(maxsize=256)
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

@lru_cache(maxsize=384)
def tensor_deriv(i,j,k,l,r):
    if j<=-r or i>=r or l<=-r:return ((0,0),)*3
    a,b=late_deriv(i,j,k,l,r,False)
    i=max(i,-r);j=min(j,r)
    require(i<=j and k<=l)
    rr=r*r
    e=i*i if i>0 else j*j if j<0 else 0
    f=i*i if -i>=j else j*j
    p=i+3*k;q=j+3*l
    low=8*(rr-f)-(p*p if -p>=q else q*q)
    high=8*(rr-e)-(p*p if p>0 else q*q if q<0 else 0)
    u=isqrt(low*S2)*C//(8*rr) if low>0 else 0
    v=((isqrt(high*S2) if high>0 else 0)+1)*C//(8*rr)+1
    # a..b encloses A*C/r, u..v encloses D*C/r^2.
    xx=((3*e-rr)*(a if 3*e>=rr else b)//(3*rr),
        (3*f-rr)*(b if 3*f>=rr else a)//(3*rr)+1)
    yy=(((rr-3*f)*(a if rr>=3*f else b)-3*r*max(q*u,q*v))//(6*rr),
        ((rr-3*e)*(b if rr>=3*e else a)-3*r*min(p*u,p*v))//(6*rr)+1)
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

def angle_price(p,q):
    if q>0 and abs(p)<2*q:
        return divup(4*q*q+3*p*p,12*q)
    return divup(3*abs(p)-2*q,3)

def mix_corners(x0,x1,y0,y1,x,y,ds,slot):
    out=[0]*4
    for rec in ds:
        if len(rec)==2:
            who,parts=rec
            K=weight=1
            den=24*W
            terms=[(r,p,3*q) for r,p,q in parts]
        else:
            a,b,c,m,who,weight,sign,K=rec
            den=W*(3072+3*K*K+192*K)
            terms=[(rr,j,sign*48*j) for rr,j in ((a,m),(b,-8),(c,8-m))]
        linear=100*sum(abs(j) for rr,j,d in terms)
        square=500*sum(abs(d) for rr,j,d in terms)
        p0=q0=0
        dvec=[0]*8
        g=[0]*12
        center=[0]*3
        for rr,j,coeff in terms:
            r=rr*(C//10000)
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
        for ix,(s,t) in enumerate(((x0-x,y0-y),(x0-x,y1-y),(x1-x,y0-y),(x1-x,y1-y))):
            limits=[]
            for k,h in enumerate(center):
                a0,b0,c0,d0=g[2*k],g[2*k+1],g[6+2*k],g[7+2*k]
                if s<0:a0,b0=b0,a0
                if t<0:c0,d0=d0,c0
                limits.append((h-square+(a0*s+c0*t)//C,
                               h+square+1+(b0*s+d0*t)//C))
            (i,j),(k,l),(e,f)=limits
            g0=dvec
            l0=p0-linear+(min(g0[0]*s,g0[1]*s)+min(g0[6]*t,g0[7]*t))//C
            l1=p0+linear+1+(max(g0[0]*s,g0[1]*s)+max(g0[6]*t,g0[7]*t))//C
            h0=q0-linear+(min(g0[2]*s,g0[3]*s)+min(g0[4]*t,g0[5]*t))//C
            h1=q0+linear+1+(max(g0[2]*s,g0[3]*s)+max(g0[4]*t,g0[5]*t))//C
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
    b'LRx4!F+o`-Q(3Y?(2E9;L0|xX|Ns5s6;;`M?|t9^^#}p&@0`6mdhPQ@b4(%=-j~-Gx3f6)eb<@oA+NLO?|Zf1d%E|&?|m|K!hlkM0N2^HTN_n(bf%W|%kN!?qu+ezvz>0)(@`jp86(%O?C-tP-sJW@&%5iszK*)Wg4JWKS8NS#J<g7@>wMR+adz^nfCEYOEqi?(B=+~-4wtGHdU4YXv<je6KEd>Ko|e>?x67qI&3de-hr4^T-QMF$XaE9$dNcv(P&5>!3IG8jPpP#PHpp#&1u2o1+KMPbh$sLpjMT8adZT~<IsgZtWEt;!%NROuk$?|DYybdj;g$>_X`;Hwr#9l(yLBc(q>2g@RqIQ!rp;2cdNJ4mMHMXo000dU0000e00003MwHOd08+lY%mLy7Kmw>4dUOTZ_h0}Dr2q#&H@&+W_Uchm08j$Cur)x)1yBG0000050000!#sE+N0Z(^2fSO<t0D8~>pimS50007j6aWr@8c+bDjYxFp0^<wn?x1lE4^06;015->00+?TVcqu@z)%8!005u>0)PMj0)PNs+8MH*`@Ht1m<3QP-x*!3`<b8~y&dC2Kq>0xZE70ruHD%v^-rKvD!XpJx`L~i(^@vNt+krSDuC3@LFoH!HKEtGX`$Y*DwTY|9S>{<-p=G+$Dnwt(D<v1Y>C@3G>G=Zfyt4r01Ix8iRpxc*LI=k0)tm8H`5|}WfTgK0rjLx(WwO}1E4gj53H(bsHCQ~D2UOjp&$SRijYV}3u@6c(L$<?4O;*J02-q~LqL@PPzJOB*`y+piW?XKvj7wUK+pgH5)6ZE04OK`6aWcPN{WpDGH7TT1sMW>0H9KUpa1|;fB`^g0000CWvHTn00jU7*fanFTFYrQM5Q&MR5h^8HozHZ1VCs20@Sb+#jOENwXhnt3{(M100004Kv7hs00jU50000AC;$Ke00jjLV^YS#fwmULr~o9O1t<e*YiblVQ)Yu}HB=2{6;{lp02+`qlWjtPq(rG~ZEJ0{WkR$XstT<IiM2{*umAu600F9Pjke9BZK?nY000G06rcbA04M;U01AXHOGsAQFR`h1Hrpz!g3Af4O>MCX(V!Zl%C@Anr~m*HY$;F$0)PMnfF`IiYXG273IMf$&<3I^O7tDauxr@e?(3}k8j3<qBq1OnG|DNH2{cJWik_hLJwcEHOsOWKVN=?t=Bj#t0#8(wh(R<0Qzk%~l8B-p0G^?MRMes(QhF5i85#hR5I#?P-+eyoB}J4w&N6oS)#)Q_4xRGvd&t0HjG1XSprY*wKz!e;)+sd;X6Cn2%4#BHf+EA84C`Y!z5RXo$t2+~@R-2Ce9+WT%n^}eOZ5xX0+zk5zdxR4(>9E<$&#d_6=`LP)%H5lWBQHwnVZWIV6C_Iwm;fz@iHx&{6h|iL!=4&L-@!C(+`B;l2n1(VG<d46XiBNd0j$>9i-bE%eExOY*Dqf=0{?-D{7bRuFLhs_-oMHe<M>S8>^QfYiyY$!DckcWn&^GNXex&OwkMqOiURIM46&8X(KipS~aq4n#9?n*|kbZt&D2Mv|3YQ#hMCAR!Oo=wu@NURBB?SlF=BMYBZ>_xmxHIA&a}TR9L|oi}~-_Yu1?7Olpl56#Ta4xwXpMrE;=r%$mbXVl-AYNoG;889^qssUnnF9meGsQ(T`}bczPd?ylK|HqAv^>vc2=5-bK1v2SgzSlaDfkUzDK7AZorUh{k7vs?XhrA)S(v1*$wstlS-1v5(oSrXNI+06)~$!6Df+_vX-kV!>0mdQq`m8@+<nrs>n(O8jeT9#BHDmGge*LE8kMNBggkw#+P?$N2G1ypFsvdv0jizcyR#Sx6lQkvK@<#ncrIb1~zNo<>AB(_GIG9*S#1ty}Xu~+|n>uq@zXb{+v*2%P5jYf^JqeV%rMvQAFjc6>S8nPe?5l397Y4$uAf6lWYQIQ5jzRktAi#KUoC>=7XlqUs}_JT$Ch!Mv~9;u~wY_ADQB%>`-cr>Tq@1cj(BUxg|mcaeupL)Sr_l!<>XsIzmk`<8KH<qTDVz4or)l0n^o9~#sJhIP62w@T|0X)}n(c;jxxQBd(m?H&>jLil~dQgzaK-R3IbDNp6iYA#2F1qC(6iPjW<lMo3UY@}F(duqQprZoY6aZNw4M+l*+8ugiCU90D+|~{uwz)+aaEXH`ZN2WbdTX0Ih|-}c2{clwkrvgl-g9hu1|ChEi(_gwq%=lNu@qXhl?AA<Ia9UanSnV7EDl;c>~%Ha+&A0Ro@8pRzG$BN$LaT#Yz6ldXES~2Po2QnFLLb_pE~VdH4nVrURw%(U9y2bpPRP$Topa$D8&XyO35qpl|^i&8&KF5#A@DRy286D-g)5G5_X~Hb|mjz)(YEZ(Wa=(+E&(D6H`Rg*+ANc8qhMl?|kfvNov~E6Hz8oV97GZB^9;iw%o0+rCio1u$66yzAngwQ)wz|CYHU)ORXic+W!sl_*~Zb+QnG|SleS`8jYvptFpfx*-@Db28<g~B(P&p)H0jcV|B3ixS>%pn_3jbD8fc5OfK!yY*Q7qv6Zrft5J$HiY=zvZ6!squeR0Innj6<Woj&y5wT>_Gi@5NVhuplG+4Ha7N!vsYBaXXT3SrMIf2?f{cz7Mu}sG9<|55o2`d$|Rv4kQhFX%gYRB^3EVVYGjis^ow%roKv9z&mlPNY#G?w2xv1HX>_}s7AZvXqgnXfWNu%-Cm^6}r#?PGH;6%z~feSBRCLlOJqWBomhc-g>|ZG%DH>!FXE;o$V!ahJMIxeK$gIFWL8MSv7AId&90F|gyUMQe1<QAJp!iU@+gJ>#BB)G~?8v!OA<_R7Kf-7}LMoJ%GKV2Fc0#L?5<I%-w6_AKF{V<HMPr4?J7wMmg9=Jm;v*PB78mpt-J#Jt@q`P#cS%O}R~3)7|U`Exh2Fw)5@^U`-?roKz}+j>ZKJ4sS3_(7tlHfd*tDDFE)S-GvVSz3KnuB7vp)NA_g%_d4R*=2cHGrDvuu#dGJS{w+tQ$6FQqH8KGV@oR!=dL`4&wTB?EUIQr8b(?*G7`wAuh+VpUoN|RC~7sbRz)<;Kx-AG#grial9Dk9uq8UfFjse8lYkhDB7j&~Li-b<F!RoXl(1&LR21O~$YhW&U3%fPkgSJ6Bo;+TG9aL+#hGRlUcP;1wgy89`K%%J?-T;0SS*-Gg2F{2vgeJ(G?FO3Bq2kTG{{2RVR_wF!CO$;iQ1-<G)=8W#;DO-Cb5l6-c@;}d4*cSZ6e!khRn(u(<+R~Hf*fUwhp$%HfE-5DzcbMD`OiP8MTtBO;DAYq=QIoZ5A~e3anO0y-86=))VG1no*+`6V}N6WrVg#rI}lQc<l;b>U8@2yq~;E$u>Vl;Nj+2Mx`P#j1goC!;mIpsmN%8Ny2XE3nDb$Y_x9X>!GMo!*?-TR?e*%Pv*03Ol2`5(mZy~8D}Qu?!_gxP^D!!6Rxq=+MH#u>9u8Q0=BM^YGtby+d(O-6vy}b=Z!@gv(huNHD~r8XKz1s;y-j@2h!P~bF!$oQgVn(F@9T-sMovKwRiaLg-A%7{}&BK5`#&k2n0b^a!{)h+4%l<ts7z{B%*0V$wpF%G)CV`s%*`cM4E(+qBZ?4M_0#q#$?^xQ!5+v<vrV)inJQG(xVkDXIwy)olgqnJxdV+A`xNahlJIrrcAGN3WB_otxZPf+Do?>b)q$|wYwxOjjU36YwZAhLy_i@M2ZXykk63dH`}8A(^|P3V_G#vWKj9nV|I2`I|b70+}$K@$@0{$!|p=s0<_U<O>0-YN}1}{I&Hx!1WhSo5gg%RD>bV(J8DEr8%B-2_q-Re+b3JSx=e*tlt*3AELPE?I%}Hl{5}8G!(5-A&c`5%AS^}#&$`wkxDjU7WtgtYnXXt`$6<DgK@?|=V?5d5%^z0yhTbk*OhfW6r0(icnrK#&1sh-aw%^)3i%gcbkH2{FL?vr40oKo!SEpFXmmc&8nD;^niq)t@q<;MI=EZ2g`7@#^Q4<ntRM~ATWub~#Wr#>oCcNDsEu!Vpr|!8U5_|r8Z*2Y@YkM5C=Qk;)qGYVqSw<<dB-;u$P;_>`=Z<XkfeI{-<JF&o{|}r#`t66ZO$dxZa@kf;d2Gk^-gV?DWU_wt`3H+>t*V(H&MDCL|BJ}9##W7D*`_S~cMPC0XY%O~ew~+_mCanGtrz9DB$QPKm`GU0*VNXz6HTmYDE)Q0vlgmLV%bdFQhavg(NR)nsi8_tSrxRHt75Y@qX?3lOw6cDCNf$?w*QTDMMlN4TSQb@kzmDs6@B})CdPn`wf>uOlEtxC#ja^)F(?+rZ~Omx^;XylLK2t943VQEN*2YLs4Plb469Qz6)I${lN5v+-%bm;LRMK@QmaVRp?+Ldg3?i~<;dBT8cbKx*PdA~^1t~j%_TH#VJ0hLR+%D_kz{EpXsv+OQzp#XDNQW@v#_H{0!5<{Vv#7(qa_-#wksuLVhxjGjiNTuY_n|^ghD8>N=y0e(xXS;U1bwS$&Fs?lQot7yP{Z8wn{dH$VSDB21yNq`QPu|X-38)K_p`kkqjnMktEGVO$9WA6E!Tsn=~jvB$7a6iX&(uB9l=SMYbr>YAvYRD;U_-M$J~X6D+0;sG@`slQcoGx76FB8IujPY*sajZ~N?MGeZnzP;6=)*;RUWOt4ZTS*a>5u~B1Dp_;vWdgbXB4DuErdJkIzHx~T$E%~|}BtYQDG$n@le$$XT3t+S-Fe!|AVI`e9*uiLONUW7B6j5=!uA6UN#!U>@OLDQXWQIwg$SE0x1}h~#ymYcfF}GdK?zuFmAtq}^fHcc`yQwx%sXME7N;L^aL>dz0T==_M<-$Zs5s?vevbOuEQJf<>6fHg)>E_LH@jG<H)iaRiZtyn)j4?5fMH*65BFrS+-7L(lHbp2VhG@(bModB_HnC`>-OQRcYAB%;5Lg>+BCM@1=Uu>pU0H{E!ftimjS+Y;1qG2%RapT+r3iM~z!2x}#r7z_+Y{?LeGsPXQpP85S}CHk(Uh~949c>?+b6{5wM2E0ptS)&g<%=T7L36Q-uL?6(~%HZ43tB!S&s@zQP%4>uQ=XYHuzLDQp&c<X^f;)MKfkGSxBQxBi9V(P1K7rPpCt{A|<q;w$ZVz8q{GjWvL=SrEj&tn?>bvx7T$0bA%L(`DM*AR2Be(0YHi=Dk8DAHU>nPN{gDfn$c{g)M&A*Z_|mZ7PgQpNkwnO;>y-gvA3MGjHopshQmb^8w6S^EvT)rrhJ&`t5#~lYO`#t#bM@tAWVcrk_!Nf48NYoB}C|SFkYPI$;6G{G;TuJ+C#eAV_7zok_BUIgsdmQ@<60TVx=b2WPqq+37Sn}vk+>*wu@?r)kPtbo)vv%F+jaf)}|mRoF;sn$GYoIRjagK<#sl_Eg|H_+sNC>#*9`-NW?X@Ow`Xh7aD5SD`@WVo@EMOI=W2Mtu|U|gKcHDu{289(dQgRH?hzwHMB*Rnk;KAPc4qx!o<-^(M7!DmdUM5rGm`VN)*WxGTPTTRT?De(^@7(RBRbZH@`mh3Rc@J5-8Wm>lmh1!qPNLYQ$K<1v3d!Vi5+hx0TGAim#=)iDbiTMyT6XB#Uhpwl*}Os7l>)l}^$oMKZh9AmK(`oH5f!4)CUp8OzpjGWFJPth0T&og5fMFMN2_l<1+71xT_AF<>qcZ{Hp8^qv6J3-Gx#XC8YT&0#JBMYnsZ^-5%>G?`gS_jE|!?l#eFL`g*$%FK3?+q|~RElnXUlu;QMvwt^YwG>!ItSH;^(=rPpo}TTi*Ug1^mrq^{d%v%6r+m%mIRRE2<($$$yk;&?twtjek^>_a0>PCgYbc#N+Yl7zDdzaMRHi8@8JooF?&}(E<^|67b<XZgc_EbM?N2#-X1alpQW~7oK@G7ZnlYA(7K3RaT-AwfP;GT{Iv1UeEb_|~kg5o=9`WwvnvXJZH*U?yZ&#k5FT;u~=p`(HSp}6NXu6DL+T&u_!JnOGltv2`6=CMaD=AH}1O&)2XYT8h?)%>@1)gepdK|_Gs|{ox?&sc@)M#=Zr7eZwlu<zuV!>je2nt9+8YT01YtB-<(KoH{LE=cFoYrr*8}Hf2K{|X)LHo4v^_ws_-WFKks{mLm2qhB?vQw^&?^D}aoF?`vQ>4;NTSE}K%BEpTdh@Ri9C%70J6+t>V@q^FDhaHqAI%Itv(aFqGP~H^1XvpBZ1;KYKUa@a&wQT<XR&!R5y$O3J+kW9U9w^qU1-_gFu<_n8pyh{gGyF$vo$Q50cq{I=scEw_IT(X<E9EPAdl^pz&`QgbLf-S;zHBb`|a`{T6&GK)*mk2Q?973D>Dtckr~6*%uQXUds^$ODv2>WaLc4B<HrHOz20?o4>`tQj6F3sXS?z4_gU6h_55bhXX^dO3t0-N{U|fYr!qujkzi&Vhf7OoTq9+^W%FH&H1%veNgYJ?stT#@787qbNOFh*tWpv_C|)e?varZ|QOei^Jdz6{Bm%mYL8XYTVa|!AD`~<+ibiZZ7M4t>yP*RdB6nVG9v*L>WSC53!oIrb3%l#<=H8P0-MJBcIK+|B^V;obw%=?W&kIp3s9G3uB8ZBrSz`*-7_vx+sDdEF(va@xde(cc_}4Bp%8YF#WHqu<Y{{$RwhvczW>vYi=FzoLS}dg+vSSq*v4F~P4sxv`sFE@^ELz4E)f;P<LMvG{8(0HW+OuO*DAI_g+J-4>8&RU8Y9OSolSa!K%BE$N1LFs*nF{cm1+9y<F^XYLf@e{|sOYW4Roj~8r_Ef}mSAg9Myy)PD<z%V&TMPTrAFN~Tx{(VTWKPXdArMY<<yflW_8pPX)4;JJ5_!B`|9+4zAM33CQU0O;Xo1yv4ut3T}o)aHN4vMRVEpuVNi^hi}lZ5>%oxd5uD2txa}?|v}dAv0Q7xtjv!M{UNX?OF%6+qjKo4Nn^prbqFTD@t~OBj8B8gerqMQPd0VSBEUdE}-btnI7Ri^TyJcpi6*FlQ5n{?!WwWihoyTLjyL#g{Y{`<^7PO^GCdEbWN^>X8%qljwoR@0WWuOg|WmIPS>vpD^NrI-$l-6xb(-gwRZT7ch8lue8HohyGMhO)Son>fXj6k+&X^1N}w+DQb_IU2>kcrnRTPq6LSlLFQhj&(GW^~)+$B8q1!Ww5!Te3|>fT9A)AyQ)V-j_PBi&0~3A*@E*vu!+xaHP$U?zRpmTab<n5(OqKZEHr_(OM+N*xC}=t7a=2nMD;@wK1BNthN@`VrvbJjfSdHO0aon3pHlUrp(8?IJVI_3aT+-Cj%iV%vpNP(|hlm#gjrkocYcy)<qUf@*d5x<_Q*?YGR8B$>p)q#-vwR-CHS(O{N-mS1lB67uU<ZmhRk|TFI8$wkFjUbmrx`vb|-&m2Fn5+^dD4TV%}Dh_fi!MoUR-wAn&QQi^Fbp{Xp!Gi5ZSQj;k*+Vs~ZWX8<e62{u1tyX69S2E4ME3+D*6fra~Ya*#-5?QZ%XB1sA%FIw@q9Y+Q6r`I>j&8~Vpfs8&HmJ>6EUAMrLIy0cF;S?hiqJkzHH$K~vweHlm4<C-+Ni8*)EQ!%6^s<dR?U<fDPkqGsr-ECSDL9Uk+D?#pOeUlu~rqEQz}Z#wyS7twhd%$5^NhN*;`>Pt0b&e$zZLts>P_=Ya3YDr6iEpv4X2fq}7cTqgd89#x-QjrinSYx{liXEV?ql7Wvpr%qEB3a8t$3qjzjblW+RIC##EXH5)A1iqRC7UE8&{yyY8cj51`H!Aerh%};k`){3-EzV}6$?A>D(wyZTQ1>JVVsEcT*(QULut9!tmSXNdR&6?G1D-818ZH*%`oQK~Xvlz;>(`_igwP>}kE^WDMhOlfVlW&Weh*hgeg4eq3w3#+cVFeIMv1lwND|~IbP|8e{7_uflcSW`}s?ng;7}%o8Nv%;DtV3W|y1OV3mYt<+OK1(OQMR&1H5k~fsMV_iTPqT5tiblzblBmU3?x!0O*`)Bd*vbXx!P7On%RpO+JLc$DSm6B&A6_co7-}7$RLRjWP-y80p3e(36719rW`<)42(&UfXu@vmO+)-Ei%)L?QPu!*~2hn3%1?$?w6F+)y@EPZLX=?ovjqANVc+RDrz@cr(*_)!YQVKCTcM%Pysa4L=gc>cB|LAGkQy_2Nw~DvjJ+$B8n_n0ow@%Q9ZU?2{dS@R_vVRjjbC#+c4s6*inK=iDf<R*42?cU3ARnNom%XNKlx{ov6vNo2?ds5X2x!N-JzG&L0{MwTQCOC92v?2CEcRo9Aw7Y|#qY>c>X;Hs}M^X!m`%aS&q>f~hBZp>7zYSq3c*tiuMdD@V-T*7iz>f{R}2zI(MTjRb8PWR@=aY%wGhCy|h%q!ejqeQN+t#`&k-*iK4<kA7^3F=GZOK}8tRFtUi#EU7Ujz1p~z8zQ4wX2{b*7Lu5uYBX3xBWfx(h_quATSbkH6=KD)7D`h;UD9mWq^+oB8kty8Ov+OYUib6Ow;?UItSW^vMP_49Zq;+=3OtedIU35;(vn6jYa3{@d#mDmuvS7%GO<k|MnF4cuQb^^Lrf8hR;KrzS*tZ=ZIT1=XIpqo8bcipAU9TrJcwwMU}>_605g{q0&|+c?rUIVW4d&;sx+N!=A(7&4)Ii?D6AAU0fIwqlrRo<6vA6&6{)hek+zW&Y^Wk4FymWmoQ82{2PV{;R%x$yJ=QI9Y->eiYo?H5n(YyxUFFj`$lCHXwksHtu5Oc9+iRVs-NHy>3}qK}(nN0KQ)s~?MzKk3tcKx~=G~%WAxTNhEgCH;VhN_yZH!w{8&!i=EowD{jFs<t^*Juw+KsSni(Pk@Ga-T!nkgnDK?)NLqMgp{ibjf3_S$*kV|3o6$xkLJ62%dqX-zN@uU)tn3~ZW|RTh=EhVI>Lu;aTEhC4=e+KO$f(`|JI*+#wFCtYSbVryc<RlYZDnL#bKQMT2#WP*ypEw-jIvkIo$Qdxx=Hjvs$u-b~*8&tMK3NWk<t8G<^8)`PKscj*$scb6PMSd_!_XNDMmee}}J5e^8ZIszt4Oq=Z45HSpwX9gJd~VS)R@(=gn5H&UY{5-fY_!=}{q_BRcBhDKu16YKwZNPh3L+}WBo-qU)K)j)u3KwH$@H#7T97HV(NE>>vylKuqO27d+eK20gl3B}lW8Lm%!!hdR*2hFR-v=Ix4P|1B?~nuvO=;<v{AY`OKBCUc;hwAZ5q7Wn8a^2YUHw#OEHaea@*Y{yJf6olC`j9Ho}2MR>HQ-t+P>CL6x2?^3CO&Y6dY?u~na*+{QE#W^H_2+BI0wXg0>8`8M-t(%0v|AG@kwbrF2TCu%kdrDh7-3f*IL%%d7qWrC4HJa11*!^0&HXKaF#o25;_Ll8k2%eK)$@a%WMw^438Uz+x=%{4_BvkRA7GG-{Cl*ug=LS-$O!!t>Q*4=iEu4yp|QABBE+RUqOJ)6^0ENYUAY+o}~eXk=?prx}bHceKgCb0I{a??btw|#qFWXM@v?(j%k<D_KOC5sp<X*EWyTN;KXl*X-rYa-N4i)gKzDz^ERPQbRQuw`wwD>12!nweWtlBG*v6}1#z>2?OnsZChh6}DrObs<eesVqsb%}td`#b(->);SVh+^>_*d(Y=SO#3q&jfX6BTEi0C8I(!An_<l{wrwj}TEZ=btr1vFt*ER7&F<W4ESRB`(of-QhKawoZ=UK>-6+(v)g=}pqJ%*e@4GzFWL2#Rk|NO?7L!zJD{V~%vMP-UBqgNEf|)^-O18{PY}!>UR%on&Oi(GaQIu^#u}0X%Fep$BlWS^Q5;GL7Z59=%HWWk+M7Cb>)n||Ad1rHyYR1&Y)h(#Zq?S#u#Md#3=G{ysY5R9%n#FI6=emtp$f7ZnXpmzn%8b|*Hlte`X+vUxO=7}ijjUT+DQgk2EtM^$W`ZrLY_+DEMq^r*n#@Vkpy8rR-P$DDbn3+*mMBT$KkT!_{#ff3wH9fMNorX%CX6(jB$m=^Vk;3<rf99RHmyY)M#Yp3t?{kpUR8Ok_*=p%4HRr`D5d7NE0(&DW>z*awu&~}8)_|Vl?JDF+wES7lL-`*uxiATVw=w9jS(9bDLK0=ZH=hgC505K(QPJ^Z<9L7VJ$OlG7_Q%G;O6T8!1@E%(E<Ff}bweM%T{W8LSw(b23<wX_X18KTUR74VkGc7}&5|&0M2oELxP53X1b>T+u-#g4&AP(say3&DUp^?U^YRlGUV=p6(cvZC-B5idjqskz@qI9o?}}TGmZuw3@|CF&i2)O3KWv6vmMt6p>74STaV{n>Ond>p5jK$VFJh4r?peqXe|96nfPnwHiu`Mz+S)n95<PHa5YSQYA@AwH8fkHMWZ~)=h%MS*S9NNlH;B%-XTGy}OFqxvp)w@sn1(+Kn4CA}HlIDpb;-tBaZfiFLx-yxQj8V_L2&uI3^yHtg7&G8-B+rbLkwO-)KWtI|B@O&SPFma8^WqGe{=QCJyU8%RS4#$+_vLV^vp#wdzQNg_tolB{g3-po2+Rtn9w)l8(Y(iCRZjMZ7Pm}bqOwXKw!B(|+)uojkO1!Az0u@I&!X=5>4e=W^xM%pBTo~x}PZ5Fj_M#yHXOea!~A&s%O3!Ct(nlmO@RQdPkx$pSy%1dmlp|Y~AsxQOowdTfs>$O_qm?IIDlG#<8RW=G{GPXCC!PYjdg$qqo#?mrvvSP7q5n|G9FL%#&+BVpfnkb`K(+xmvmPBHYsOuC}Wiht%tc5~CR1U5B=0Bds1V#d=3rUKNv>L>+k@fShL5I#<6I45Mmsri(xTGbBpe#}n3KL%LNr#;@`O$f0G>Zx%f{SRzt^JzZk+P<<EljY=wW@@glo^V|hB8D|Xwj=+i)kpc5>1m>3ZkkFsI6KyD>RLi+C@Z`ZA{A8ts7{l);7v$*xPFrqZN|{jBWRpzd5NAx0tHMVjYaQ7bB!J;9Q|5`5D$_R!G~+lSx76aZkyISy}T~<f-x5(6Uyov}$P)Vx&sOOX<tVbxq}+PV6|EB8&98tm{&IN_hG0#N^*B<L`_`le!{OML#XGt&QyDW_7wZec>i)0xXi^>kXt|ziG@M3nU_dt41h!ZJ#6d&tkQ$N|81&iIT%aQbvpoCNVI~p*2R)YBSxsm{w(dx;ke<n+l^X=WV)HO`<G^yH{_=&eiRs7E)-!NES7pzg_j!eixdtfLFwYVKyR%21ATE3?$ZEc89`4h+!5X6qA@V=e0URJS@gepY?&Ahgd+y9;smXl!)q@Jk*@6J&yT?&s*@refQP~EIl$q@oK_Nu&luNO)G?6>*kXOAnElL-7})I+xb1#CH!&4Z}^<CREbH(OB6?}FrS78xc(2DzH|q|Y6_>iEZulR^Sev0F^Z2iAMtA#pnjU?4i6~_hw${_!Tf^RMc0TQHagvh8@^=!$6s{BKWJ$9p{y#KXnrs40~PFLN5;&w{Pt4@7?p}2i$zh0v;6lcn>1|7LZ|!da)QF|>vBaWGK>LvtdIFy>aDPAN0#o6?PJ6lO&#kR5J4Q}N$a;+X;x9okr!V(%wxpH4HD8e(XB<XOfjHM7VO1F<zi(<riQs(p)OpgizOSHq*VHiFLcz2)1b<Ori(%-Xp)MP3Ph1)+7e>9%-OXwDvM0kX51kr!X7Pvo)M+Uh?HMZ&P0mZj$5TL4Fs8kHlu0_3Q|njN+p6x5>XF%yHtopTUE1V_1#IZu!R+|pv4etXU^s`0wzTiVUkHPCQ@Z0ii9;-X;EWYEr86BYwO=Vd<tqJ*!bI;zIQ?hOEMzRK6TW2-tK8cl+)>4(9A|CG?kwheO<X8Zf~yM_0~+-m5L>I)!V}eU>YKs8KsdT1kq6uGh!4)q*P_=w`9zTO_i7;*`m`hgluRGL1IYLNlOJ|Ss;lLw35R#37RCJ(Ti&cN@<t)YlKGFiDMdBr6x3sSs__ImBg?n#VTmgB5NAd(Nj`mEXu|4#}iOdEvWg<%#v$SVrWtkqSGr_NtA8z+Fo05v~6OsVV8GlEgLk6g_ZNJEK*3ZY_up@UlDF)1<SHyNEjfkg2oKkm>|WQLYiwOfi%L9lxUh$C?ORVlBFc2Bq*ro43Tx!lWdv<^uXx@BMBnSwK}v=T1sh_${<T7Ss|IGGEH-vZ`-`Q$x@`+(<F^1Xlf$JXf141wG!6l*{BGmkusZgcXu_)=E}Ra>7f{7V4;nan3*QjrGY4@!HA_I4P?X+B*K|vZ_2ottfK_H>qs=9%xs`dL}@lKDTI{9#IcEhGbmCb$w{dMLuiP^Ge(LHGLcOCy6SeW+p$KPpc*oU(@PXUVx?ua!{)|FL}xH4!VJaR6?CMq(%9PqTXT%mY?{fE#8Hc4*s6%s8fM!D(v>7qVA{O4<)X6$gc`{c=X_=gg{N(;ZLq4qV-_P7WQn4P&g-%mtw(oZjE;3P6eSGCQ#C@8(WsJGl88XYh+{OHBOw_oB9XKPl*K`8QUw&0S)x>tqNF1fX$`Zxn{8RL*20ZXvC4wBN3J^|Gb%`k)@Ad%!=-5u2uX=%$pb}6BVdTcOL?w&issCMNryPoMxmyt#wf<o8Z4SMAsf?M^P9|CD+)4<qf(gr4z`mNRTiSHY=)z1!WglQV+PmktCoTjM17(1A9uZ<UCC3+lG4i4R_NPqV`{7Gow!Dfq#W;d<<6DoS~8oLN>q|0%N94b!=`PhZBq7fsWzKMOqop+L`h|m#@3pwkfzOnF%cSOEYuq5yC%&FO{Ps77}6yT&CRe)6xp$+A_*$9DzvgoAh4Efgd&zw88pczvZzUrLP?Y)!5IvuNNA8MT1JwR%$g<fyBQ>ANhU-nh=h=(45l?xZJA06Qez@CP(l-8Mwy5vV{2HpW&x+1AOf0gv2FI-a@eS&QHnM-lB`=r6{A68QKHeSV`>sv7^ImKDTXakY_W!lEk#0YNu;c5%2Nh|FhI)1RFS1MjY9d_=HC^@n_TIQib&XvV@0t<V;csvl0+a91!Bz8B*pWqw3KaHR7(h(H4Q9QC`)S6mSIb~X5D73m`bcxqeirr*ukt!)s3kN*s(-p(W;F_8mQ5<C1TjLG_01&+g6~hlohc}vQ3LwN;acVrZPoswQOX9wu;6!)f*dFsVXtG8(SK*R@mCb8)BlWo@A$J8z|b9Z5GOnMJCjhtwd-_X4WHPZKP`tbG2rsz}Zb@Er8f;O_Z&bY#T_~O|*enqiGhh(O5>LjRmn=7TS$kqT6DMYBg3dOv=<^i|<zKlr$--EGDpOv{ajG5mv@EVA@KGDk?A)trS~HqKd3xSkkPl*-A53B+4|1)h0I5MO11DHbJ#BR-+|_H59F}Ovx~yt&CPHR$`5cZ5vj^*(S)^*w~GPu~Dkp0xTMhSgRP7jY>8@W_4Ne*|Vm_8*NO~C0KVkifq=iR!wb5s>asaQ5ZsI)~sVmv}S8bqfxP}ZKF|b7&eWxBvlo#S}bj{SfD0tCd6ACL9#1o4S_a^wQP*lwkeLa20F}XY}s8oR_50&sK$z+lS0!n6=YNdA&e2FFiB~GsUl4Vh{0PM6Dl>Sq9hhE28g3*sVrdDjBOhcjRuXZ8jTs6jZw6en5d%3v7*Ij+QGD9+ZcmmM%dJ1wlx+LR8U2eQ3M7=$pm9#TSZb@WwkPjpra<#Yg87|8k%hxk!+PojTTBuHA>i~$zv2zXjaUTw#KU#qPB};QKM^Oq84jL(pf1sEfiy9%2vj#)F{+tHWr&TDvGRWmNt^nw#LMk+Zxt_F{!4En?-C{EsEOOQf(VT*%s2;R@B<9wk?v`Cc!PDLv6BDL1S$sF)K!+YZXS@ZDi3KV%XIYtwBYt395~aGia=s%D}9w!&cd{wgjq;lnOpWroxij1z{@1tZ240ZGzaWZDO`nvbGx*)Eg?cD`3%0j8<)0wv*(?O{isBEm*A<lA?l0LYgSDH5FK*jF6<3Nd`eI6j38B7L8cejFvJcOKr57D>T&7Vr?5mMG+G;6s?k`kV|SvGPc_SWei9W8B&vNW|EAc*2-%}tyh}kH8j*lq}DZ2Vl8CQX{;-3z2lZ0dpxD>xmlBH(poi&g0dtcT8KzeHl#M9%p%n+vLww+BGRH!RF*|B%%+Vdfl5&lWYkhknzK^{1shW}R*{NRP_4EKW>6)WLa{AM*eh)#QyDF>Mk@hXENrX=Y}*PeS}nH0v|2SlYg$&=qbataYTIQ~Nt-FMwi3*tirRxwvbHr0qXMZcDB89*ma$s1D7KO|$*gLPsL`ULsMMG?2(e;{qT3r0S_&%~)MVQcYAD+RVK&UPMX1&-v~6rrQIlacQKF4Ot7ff91}ickjjd8iCff$Vjfm9|SlY!&pxY*ljKwC3icJ-Wi%}Mhqb8_|HIqiHQM6QI+A(WJ#;5~g$!r+O5wKW8ZG@<;qf%)!T8vqk(H4p*qZ?Zmu~DlfvQ{E37Ahq%tXomCTN>DqA~Pv1L~0OBNwi~0WK&mq?W@s?3(mUka^!7D(@;i&HK-yD5Ll~088)b-jI5%ESk2z{Gdjm!kn>Y&s%(~FHVeyCt*OH0s@E~A6k<$PGfFFHwhf3ZT-D7OHFB;@tXrDg%iVh`(`dD&l*+|w)v#I&(qL0&H8Jccs?LhoR&85rV5-<jUh1A-<ELrvNmaCF6^)-QhA+>)X4pML*+}go`GpnM1zDxEzZmn*4XRC%wcE8Vh}MS8$~LX-wQZdYD`8Y@`S+`QeJ`QDE0-%?ZF&Z*FxHC_md%vQQIbg|4XY&}Sq*KAMQd-0)y)NCZCI+-O>J5%8*Td?DB7BXJcn6S6uLCiq_SyerWIHs1{R!4A{s4N8f(T?afXIUz#VHL#Qw4dJ-bXnM~wvw<6u7CX&7tQIhHbXKLdL4kD3Y^b4V(we?>H1)XAF0v_j6EO=(4!dQg3{#nsbRZiqi9gOP83W0GG|I?oY_5JK8PT9z~YYc%R)%9wwr#>it3NTT(;`bE<isHijh`^k%>prrNkAJ68$@B3#__`k+~QffUU3W}ioq4<5B3Ji#vB_fHMPx89?e~)`oV#6kyl$A9ygwjZD@qeFg%_y&-yG+qim{l^<>PK{=U1cU__Z+mPELv1COlcW3l~X9CEK0*lMhYkuA!gA@GA$*InI=jq6iSLgwksByEL3VJHjQDMCeWH>Z6Z`m%2}F%M8vX288a+<uCtuV(X>X?g{n#|1W=M~RBec~W}9e;+A*<>qSlra(4-K+NsUt@CW{#~V{IBEQ#5KSLQ0vFVm37tY7H1uQHvJPRbT0=p^#ZoESf73YBgnRedDQ22-PqQY^0w$=8ZIDT4|X9Ng)auw8BkBixnj#%E*y7U0lE*l+bEMhGQbpoaBPU7{<(@Y)mAPF;gsPsKh2>Mw4b@g(6S_R6waN?#Ulgxm0M>YQ~Ki#acGewvCHpMS|HPmLUja4QTVJuu}<{37LqJL_}zlDUr^*xfme^$+Ndwx?)O#wPiJHQED|BHqoNnKx<8sY&I&ks!r8il*R&0G9-XXM3QAvnGFO*jj^hv*%a6$q*HA%q@-gdYBjZE30oTx5v*-90TxZ88rZZ&TN)_aMoB2LSgnn<1!SUzQCX{I(nyvWO{mq3S}iuzY89I((_3WKh}g7fDBBUJwW8J{LTH-BLRt%A)MO&GZK8`LOif~h+ZHm&wVA0X_}1lU*vO@9V$?;7EqO+g+KB8UT9sG1?n=DHJk(CjlVI8s{Ob2r=JzFZWF`a*{YjY|*s>lzSY~<ngfSq9Dm^k6ss6XG-sWKSge^-0aGyLocv;q3R-(36YDfh}EL3b(Ef~S3L2tuyu@;b%SlXsZWtvWR8BgSXSn}DWYhtp5-GxfPtmy(!woDTS0>{7BU?)d7=uC7TI%kL%q@Ux1{Ivx?AOE$O|9=!Q6X8^BL`V5b{j^X)kIL6#up%i@1d4O984!%w{dHe$c~{eaXZ%;j#>~Z}*re8zVyZM+#=g6#3e7f($&&h-_w(Cd281>EUmlOH^tYBQnIlmGR6etHl8GR&78xW7{k23@TYKxP{k8LdnRLTukqAXavnlSc-fdoI+T_w%G~LwW=2@gR*V~zpL`4x0L5d7#NJFx&?OlE$AB_C|MmgZWuLw|47a}YAjAF`X^-3;3+;r}}uiw;kzcRIw{r>ySgFfD6BF+9Uu!n<Fw3sB$S=h-?RABa4cFblZ>ic9dUej#)?=Th%G?Jt`N|-*gSv1T@<<l{mSl_dMg|98?ak;lN(JCK1vno?HBV{x}NisB;+AzwRSkeS+%EXvTA*9WbENv)I(GjH*Rz%o~WHwMh(WJv%)!DPn!+X0*4WjPy*RshGMZDrjYAr^nEt+h#n9-ufv{{=>vS^5;i()aNDx%gcB^qf)Q)tvi6x%T(u*EXAs?ie2O4vmfw#BStQDoM|6=P^wj225q#kH{(sx21M6;KrkFpEVNHI0i}l7Tf*8x^c-+BVRW3YL~Nh_)oDSW1$XNEM1U)S-x^MhXZjqKgkL'
    b'gw0@k_hGVMUEjTzHpFSNXw;hoSjM(C+LLS=DvM&WRZ1F+YZ{0P0YPbK4YV;#VMxSiNhm2w8yOT*Wg!a*shU$V3{q&dD>fj;3k9gPjY(-L0~LluS~Y~kK~c3bjY+5rMHE(x5opnD!ZOT@F-VY=5+Ddz#)d6Lkg`RQ3d1HTGHD|vDP)w3M4J{(h)69Fkz~qk2+~-^8a1|CQL}4ol9Zs)B*~*ev?il18McJ2DTt;bmMvu1X3(aMsEbLoNlBw6RAWZLY#D^iZ6t=6iDfFVv{PauGPN6Rqfx9$YLgbRYd}>^hQ%9HQ)*J#DQr}>r5hwkv=-1?ZLCviO{%8bC2XKJplw90q_vY_QnuQQVAYsv*|lQ|${DC;X&I!(r8R6;6s$FEt*TOOY#S!kZ5F^*rK=lQqS`hwl4O)^MYL5Bw!u-Yje}UpwXuwrX4*qos5NOdM%!BvMNw;Fg0Z%;V{Br!j7e&-R*KfzS+-R+$}<&=t&~eMH5p1}G>I~`1u;*vYTK4tjYYIkHrpu7s@X$kp|jgJ<feG35UAT4=H)@8pF39Ovsel&ZABO`V!;r~OEV<VvSPDg0+y03L}s;%X|^qGiqu<JwN!0#x?(YlNwAW!F^pqqwI-;x+Kp<~No`OoX;f_4P~F!mDW-z9vPRKTd~mdy#Sv*@+6pqVr4_ZIDuz~VvbIpg4Yd|!dv5$*=CrYQTH&#_O|g*07DG(RG?k$U%0p6C2)1UgHT=C9iE3{JeC?i1TKMCo6s-H#SH-@Y(3!GY+_AIq+rW=@hBAU_llhnCmUF3iYKXqnsH9mnKAmEWM)<B&YADl9cWu@b+F0HrpA&TZ%;@vEOi0QrA3KssSya%newEUs#*<>6>aN>JDhZlFF{zapv7(5yMPQ2siZ<CQ&26&PH8n8GWI(K18d4&QQdpU+U#C+g8)B%9Vm8_<CADbQEv98Qk+dpXMA=r=HLGCOY;0Cq_qno5YK)^I%2742)wMMVXw_2<tro^9pk&dvcSxk`jV2%}GAtimb5m(I6B;CZunIG@hwCV@V2LCX#*tV*k1u<>{WOQ-B|s67Sr$ZLIc$VkgoAxg-`!;>e*ISxOESvYXU@*nQ4?;ntfaqtt1)E?6Mr8&dz-0pu3|}KU66Oo07ry^tZa^4Z(k5S!D1VU4}&Nut5_9>pYqAptwO!OKYd=bOZ>VYrOaw!m}piKifOB8mG(aG5^$H5b33-={C2CFVr`=-u^QAnxK~cLlPGy-BD|k1?fGq;Y<xzbt(4jR^Oo8sN-bofwe{CYSbo2r^nny+BVrV<#dircf2Qn-J{rJ_Cw9bcS>~tg{NE5ZLHDpKf+8o<2caf^U1YHQ+Y}<Aq>CDYux3P4WJslDCeehH$|+>hQz;CY6jqRmWVI~RWi_P~vlceSK*6JIXrgIo(V3z{Bo?A8Wo<IqMNrn+_QR5-wrJEC#-h_8q|`A@w!dYy&9PE#5v`G_e0J)AOxpLh&DJP>cHL~GmcooFnWR2*cCA>(!D%5HYKcmst4t*}HL+riwKd9j_3qhCjgqpx*4)>1$S=2OMAz=zD$8pYzH^?~>O$5kRRG&TmSWUYl4?k{*do!kF||^ds7qr-M$wJ2Cb71vQ*DcCWt608Q6`IRCX8S)hQgC&F^bWvGBmKNNUgPO6xgh4EDYJ3CXqeYVnA7;BAG=cV=$^QqNv)Utw9(uv7#yolu1~bNvNYpTU!N<TQ=IUm70K-D9RIBqiEEL8)2jrMWWj#){_+xqRCqp)+1DuXxcQ$)E13xNUT#aNoLiItP0pAZLLLXY9kiL#<8NL%uvRx+Z0s;Q*4siZ4tDa6|8E+t7O=~pxTPqD{Y$8M2e!@Vl-CU6j~}av~8PKV5Xt6wq`3~m5Oben<UgWp<1?oiJPHGQH=#vimgV(QEU$$^|y2R&SHgR0;E-n0wRbt_T3cT_YeBJv9fAZ%|eXSHm2IE8}yEZwkevnQ)aETHWf@2jA~<BGh*7tq%E(tZT?f;Qh^CoSuCMU#ch;krfmF9TClacIG9$|TNEB3P)YJKhWVdqukpTmd95rJMk+~@MKe$#Gg3x`pqQA&5N#D$v8WoEL91Y_6lDrzwxqVQxpqyBXo%J=Mq#P7Vz#Y{8CXd|XsR)ah=A2tHI1q<wyc)e15vi3ttDz|+L+SX)h>3!qcseTw(jjxWj}VU<-E2qNwNxS)gg>$wF@%AD6siMnv`NK^SU$b=ZsS*jM=Pjoz|vkqN7-|VWlcfK*_UNN~CY&w-Zq&AljUme{rV==a^7Db@Rz5<;Mg)U9@GPDA)IEn-rr`^4v|4W{BFA-Mea8l$r>XX{3q$`<K6N*PCEQQ_HjlHG%JeXTnriDlg1V@}yAt7*$(JA+eTmqy8Gt8K<<UELKN<I}|fQY@vSaspT|fB`rnmu@PMzto@AWO^B8)ZMDDJZP~0eqhXPaixjYy?&PBm?vf%&1eO_~tZ5mv8%ZHw#Jfz!|JUQZSu`3jnyh0R8pWzo#-hffWQ%A@Wf-+a%&}y$VZZNc>L$j@8ck@?Xrv~TYaydETQLozT8Py~ipGs&7Lto>X%a1p*o>MqSuLY#HH}&^TNNq_D9sUAmZZX1w93h58n!D@Qdu-sim0@f4QY(VC@WAQqfnZSMl_7tjg(+h6wNFvD;0|ssJ1PQkc!n6sMd<Cmf113+ZxdrtVJaoYZ}I_w1yDdEQ>=`rB=nJmSq8%psFoQ){-k&(;~_?%2Al6D6HDG3{j0E3dLnAnOQ=$X0RJYTUemlBT=`XhRp7Ug^E3WW&sF{Bor1LEm`I3QAHXNO_-9DHKJ;2iwP8LSw(+#=*gzEiDID!iGytxi(^HyNrK8~)<#C6sihXowjx6ssDzBfnV8ZfM8>rnQUz$X)v;S_TBSvx#RNB>*SBqw*ruCNsEIXWRbn)fV#z$+L<uq>QrR;RFgNn!MHU$WqahO*!ZtL`sWqy_rKU=QZH;Vgi#7dr)ppW@WXNVMCdsd*U8oX^1q^TT)yrsP(6_s*87xK^qI0YvXa4(k0W!>yB339wnG`0`q^dO<1f<3`O=z`7q}I(X7E01v6^*i!D;lD&uH>vNjikt8jS)#9xAEPvu+0f#G-mvNAMNjj8yaDxqBO~3Nit%?LP-+JGKPy9Q2jSeji97o&u-gPZEH+eB-v?_ABQ6{!c7rmf;OVqwvfp*%rO*_CQVu>)fEL}WTdoFs%4Us3S=UPlT@^sWwn|sFtnzN8pQ;fiq<HNwl=XAtdU8!BS~2`i(-wErfQ^(pd`%1wrrw?rZqDuO#f?Rs@T~>X=FofS+JF+&-Axj6rrU_2(&6U&ehshmclWs1~t6onlWQpEgCe^$&J6)_1f|*WfY1dMzNY^7M4hDjZ{@&q}tJnG>FYa`?}pBiLnsPv-~Z%s#9zIb<GtECc!YVseL&yp|P4N`s<QuLj@2jXpBs=C^zZIEhIujQ4ok^)P*FIB@A!ZU1mfiC6Y8t_1lT1@>fYotZ6a7OPWf>_S>2>{r-CN5=f$pY}QFpV_@2njUtUkF=?7HVu^@rCfY>Qu{4&H)>153(W0WXP;6GwwxZaG$&F~ilWLP~V_Jx|GHS-6(PJAHD#o!<QL>XQqG)YJvo<v)l#ODFjijumwoJmAMhr=_OD!}>MU<g6jc8wv+mmduvROiml$LDLXU^nX7EOj&rj~(;Nh(q+|E;$SQkF|9C5FWXQ%gxCS(Yr6B$nEe6_nX6ls+dCi4?ys#7xUEf7ZG{B!IM8mit^NtXV8kjcEe0QYHU7>>*K6jjU8{h_-^ou~izzwT)?^uj{LeQ7K`RrXUSLLlQJqMTsURz-gN$k}M>YMT;R3NogTKMH!PsDP=H}q)HV@VlAU<8wS#Cs7#p&3_-Rvl8pjQjVQ@Qiv63vcPwIM5=PRElSIu##LW{^7|dBP8OrR?!IZ{JVJMQQ+Jh4{6n`J@wdwo)ccG&uqf-J(R%JBID9RR*jgrwttPzx@Lmutangax8QZh%nx*4y^_qS<k2&_dBM2x{RH6ts#jiza&)QHkZ-`8}3Q$kY7h@di}P|<wtaFn!fow_JfF{Kee+9iP~v-s|cQwEF*WlX5VQjGm|*qV|QZI~FehJ10zcIhET=G@J@t|i@eL}e`jnGAE08w^Y)K`@dL5=KD~i4-g<Nse-p8K9UXjKPvb&AGK}Zq(_yF{l5%a^~GlN=+LBCYfQHlG0jPRr#B9Y-HNZ3WXV~B`YOlRgbH5SFHNba~4qu5-T=Lg{9qYOtC||S4jlWh%Kb02{2|xp_vliYWmvtu54d>tlEdE<+H|u*4DDL)+8}hSZp+<OiES=%75**VqmE;bEZm_Y<-Tkr5R<CwC|mqw%=v1gI2vYxmL{6DB3KMQxT=!^>`$pjVl>OFjiwL>cXsXq+jDDgmD9N0>|5T%dOE&6?}5ZnHhX`NJfaMG{y_2y18zD-nwQXkr=WQOv+ja&?8Zb`P%J9#YKKQt(5s46{uRz<>${{6}rMy*V}tf{x!=Xg^f0Et~SQxhb`aVw&sabCdx3?lQL4MwrPqq5tN9MpS!Y2i+&qxvX}p^(ixB%OD2;)^xTmtj2lPF|MU5}`FxpxYb@B=VKHfq6q1Yxp<=ZZn6xyM*2sdQF>DkBRS|4jWNeo;bkZ$NjhM8ynp;st8K&AzCa7rBZ6umzX>3w6Dou@(6)hVjvPRKw%d%f9=Xq>fM#QG03e6K*Wnht85=Dh;RBf@NZM2jbn$QACn<&}7HOh@+MUAqAMXfC@z3#!$xow)Zm5U524QQ$@Ni^E-+=WWQERay<26GD;1NdPp12vE7ZPUwJmMmKsqi8ayq*$u~8SQT414+$Ra+*vTkwsO?<=>QWaA?D%JsxrjMbJZ-!EL0`9xei?ZtV|GamqI))i~#9jVk0)AX#c=rAFHZvNYMOV!)8HVv@{KOvx)Sv7)7vn-pV3XsszUw4y>ViHM4t7rNHznGJVwMP6>RYEDsp8+=>Oma&5YAenmZ){iTBYsS)58%CpPZRK36yIXeI8)FQHGHgl{WZ7l3wW3i}O3_VBEeOge+FMby-5ZRFlSt8bb6VA{dvg?#Qj7B3QD%~wDU!*W(n%7DV2!g<Nob-|eC=I`zIE%|RM?HCl4cBO#zKrrEJa4yEhV93v565h(^(A|lEx&VjZ;$1Ow?3tR3l7EQ!!15wV7pz%Nm)nGg`rElDD^hqp#K3rKwdGnPo6#M6zwEMH#H0iEx2RN>Q{HEfi*D3Py^Sa_D9TX-Y9hU<8RFW`&V4O8Z@A2$M@RP+(Z3(?+6^8ewR(CemX_%0$?VnJ^|nMroERN(3@mlW7uT8(?H?Yhp>1XwxdnRHco!MJ8J?ilnrgY;Bo_hFHoap_E}G1|(Aqp(-T8i&R>|60vBsTQf>h5e;c$P^8VZD{5sC6`82nMOrXhNU}&srW$EBYNy+oNitHzH8f-dl*t%S$rB}%M$)8dF;rlTfrA=i)-5Fz`PS9(;?KgiIS+f)u5!KSLv+wfCg^H3IK+atIirf@MqyDBBn(NXZ4<0!7mp4(N>Nd4f)NzWkV<A3S3)y16;y-Pok=JnnKK7fM!-@v6{5(HGaA%u8%9K15vY=4u_+On(-gGYwkT>evc#52sW8h?wj$LMV^c~P(@3Yzt>xuSv`lTL+cah@WVD2BWhAtitRaoEMOzp#Gib3@7`7uCu~b&rs>E#@V`_-jlA}eoN{Fl`(U8<uO&OT1*{MZpT<*tAag+rekQKtt(BK%1>L%Gin;?;<BTY4px?G~llVY&VF|k#Zrb(c-u)gYDX&yV3wN}w5Ia~_KW=*RCw#sHvwG~0Mn`0W-utls<v_^?BLTpW?N@@uWrp=O@8l{O^mSkednVPd~Nt(@K8ro#m23E!jX{o5A7_{0*wpgN>m9lJ6Qe`w_X)6`5hDf5?=B~-0Xwp)o+^$)hG_kEfOoG!iX{Bm5$&5r}X|e+<M2({<fI%!_6*A|Qy*In(cd^}Zn?xj4sSIi?R7H(N7}|}o8luT+&{;MlisiV9D@hTg%2~3KD$R*BRKi9!&{~sfEf&R5qio4FjYY8=OhIN=mW3>~w$ep1BASh|No_@1K%%zE3lS+zN;0<6m9`QvVu-PoS2sqbN)bgxN-7G96f`EyN`-AIW>#XeR$*C;R*Pb`MAeII7~2~)BVa_^Mx$(PjjI-oTG6J1Leg!L$ZcU1w2@RKD-@CfhLtv1n9!KEAq`B_V$fq0rUOi<RI<||*&||NhNPsnHb%X7HlPYpX@eq}l;4isWkxkDq?;COLR8Z>N}Icsnxw|TjHGO7`#8}f7E2{W%_T<0)I?MTAY!p-*i4w2CA3ANOk>h4m4s&|ahfc<IYki{Bt?l$CW(PY0>-}1=$eX((TaqE8BEe-NYRTKGHD}XX2NMBN{tqnG;B!C6&SNSu4K&3F88lcNzTTM#Tky?<h9<s-+w#pwakg~aIFTTTUVyrmA98=S(*&jb<wh`%~#WTx4qe<XOpd-*}5Jk-6}*Rivd6uJ#1kas6#d1TO^UyZ!Sk=TFGzEPFZHyHGbSW+geC#CM!0_wl?KPwu@^<w#req#a2TQ8!Fpsn=;zS%S5)L?wzEj#M&DvwL@w<y4tC06<Y;%q^{CW&JNMGpw!CSHc(@x^2KAzDXcA%u@=e|+M6w#9Xm<N2@Ry{EY$=Yuuk+&o=uW9XtJ8N7KSS&wy|XrHlo@!h}zh#w1(LuR?SAzF-FR25n7{T6eim;sJ1j)Oxs{BjaG|R#@b4;YDmjQ*sKc8mV&m`qo&uzS1Z|K(X(NyD9STP%_b<RBsSN3t9hz}My6P5Y?UU~u}q?<pphoUVzyIi*wKw3n+S~3VKhmZKv1JLtP0H`loS<}ip6DSv`M5^&@{%3V^L(SqOoG2qO2M-AgU;{D9uWwqXx#?Bw8klB^rYy29nVhH5E+3QfSCplTo8ZXd<j@5w&dzsHkR{Yn5xE6w=9v+ECPO7LrQ{mMFwFMg}RRM50I(+DS4+5=@E~Vll9$*Jh5hZMqaQbYV@aRuLFz*rQ@7*2#-(YOz)_4GTmClCD=Mu^NQ6GL0WuS9fh(*wGcT7SdZi+T7MCsH&N3XxcW|HH%RtyWQ!vZ3e7uQ9^7~Y-FW0&1{keHq5q-qZ?~vqa_tE#@a-zmZMT7Y;0(@N*Riwlt>notWlAr1)`BkXegF!v(7h0$|yOv6Jny10#-{}X|<-v)==6?wiK<3wxU}VTLRl)S*mQR*;_#@%+$);Y)Pq<*-9-Y#kMeMD=DNxwW4HFm8@e^3nndt1zJs3Hrfjj6lk_An;6*EqKK@?DKJG<8)PvWX%r(dRD{76Yina{TWo6DA`OFDTS#p{t(CHkAs~bdQJ?}e(#u7)W{r)H+b8Rj%}KIFXsRr2F=eb)DAHCnv~7yC0g$$A%2?77O%)Rbj1XA-Ev>_7z!o$SwNzC`wGl%!nKstgjA+m_!Xg+WVlsv(u=_bMf4pO?OJ*pbP;FQ%45enE#F?75wv9&GgH#sDYZ7XTN;M@LL26=#jAG2ui7dlt+BSmN(<+3mh@)#WGio-27EQL1D-micOBM}bEvV6r8nZEEqf%QI4J8O`KRs>JZ50}%#f)tmV-=*vHVUmY%&ewnh&2|rR-;LxHl)=7ttOco*)6E0n#%<OOqSV-Rx2{A79yi;YSFZ8QL(lvHpVMfHmzeuDrJqaRf=U5VAZ15jcZZ1O|wfTq>Z-3RyB>HOG1exjKPg<88ouVqN%B<G;0RX3Y%F=6k-u6Gbm*UM$w=%Dn%L_AjS-|Wt%i;QdDD5mMm*y3KlgKn;K+o7RF_MR^^g3T8n5lD2AHS8m3Yjv8y6V7EH}pGGdcaR3s7@)|P0jnAH^|NkxsQ#jyz*h)FXxDA+avq_UMIV`#LD!!(vjLm{!UkWkVh%SlaS)~S&hv72m`v80qDjkYbV7Qq`*R?%3rZK%<;q||Dt(i<BFfsBGEikk&CDq*r}F|2BlH5QU3F_K~;3Z%fsi)EW748?4l>CG{VGYzp7Fr>7b8jWf>T}efOsM;wST15;LY+9L7XLj7R6^%xsvSU$2MUzINi$!B#t&Op^jjI_p#baR6irB1)S&~}}H=D3Rh>fyonoW0ZvSLjrY+0Jc6v|M9q}HQt8)%IdD`42sVhNhjS~P0JYa~bzRf}T8k!Y$zVj!|cjS*zV3vCozMWaz#D55ANgJVX?Sg3<QnkhClV^|F-K}1whtZbSnDwvx{NkxS!H5Da{z}cp<RYhZM8Vy!9iX&P~DYgtmjKxO4nAMFYO)`U96q<unl0=myjA9ZaX#(1U)KQaL8jE8g7}`y<G?G@-ZAQdf88jL;H6fzWwT)qwNft|DHCUr!n=+WJD{RWf)wUy1wo1m)S}nFVj3YKd1l38SZH=NeSxPW!ELt&x2BM8*qBb#2WeCi&NiCF6z--KB1Wcx~Hj`5p#tfta$u*XZMl~3XLIhegVg|sAR8nH8Et43rw#aC$5eZ_^6l#$%izNv%QVd106u^x}BVxrx6ic^qs4!(hOeLWs7@4G|Shb>=A!f+T)JSNg$%`W=I%81SLW47C3Ib)LEfy1GS|zkqmR1c>qSj`xTVmFUma$P$BBaub5^WY{Lb0f;M4P2oO|~epvn<O|TNN6z8pS0TDon|Vq-+6}WMg8Z24Iwxkg6#pECd@BjjUT^TNuevwn(KZS(;L0WTuC8x=E78*fPXqF=U}BtcGG#hHFfypqYIh{p+oq_r2jrkgXVPg^H092`yPj#kGc1wKPZDZ0j3k8JeisLPn((iqghb%8*kjwxL@PS`86Y%EqhG*5;#Vt+865izE{<v{sF2n-WDBWfYVpu~C8zB5YDy7{x}SW-VCNSkYpr+BVA!vJ8cj5K*ZNQdFB%RYo?9q(;F-rkNB{+KQuNB23y7CaBa&5LU%RR8$dY+KU*}YQ<t{uvRfzm@90fWiX~Cubo}7vPx}`88S}|%xWmKZ5Z0-v?kQZ*5!i&TXPn!Q!JJ?x=q(uB29x$mZ3J8vWa3c6rv+hlt!veD3MYaz>yXNv5cEWlTl#UvPP1zQKJ+YDlxKBYZgtWk+vct+BP)CS_(@=P+-DAQeul_v8EG63}Xd@NCHu$-tL8%B*d07(v~zKB_zo-2n{CK(;{jN(wRZIU78IRG|e?5EYv9^rpb-I*I7#wWJwZ+n9QY(DUwEPNhE}(WhB`7^7g!jl(v#-W#zb}q?;tMFl$s;P4@PA?{*4eifc!C-k1|KZQWfn0VO@$ri&{pV{BVKHP&UBLq5BXt9Dui4ohKPqE&m%)d`hV5JOwQ?$UF1K%)vWMj6aBlUA0?yLMQUDWA(XM4I=y)Jk;s=bn19NMxCxlcKiPC)aLOy{5Hrg0U72Rx34TiIR{|-YtgdwG=68NW~`D*s4oR+R<pTYC}b-F}5t0gw|ylEf&IAHpIxRp{Y!p8G<%yDvC_asIvqF#LFs7qzPyO4W*ckMgn1tCQ%rsQ$)0UzkG5<Wkd|IH8N^!ww9_`sU&1XOV{6C`v2N)A%?fiGzazOL%wDPi3Jo;2r-zfD+1FpjG-->wPui1w#{2M#RE}Ui)L2ZO;lMeLA0jZGghSv(rjB8Hi;z)tr4|ER%BT=Vr@i1R@BO)QM6>m2^$)XNwuSBqF`fUQYyu5V8~WWWZI)+P-==JMHsA6Q4B0mRBeM4Z5Az}izq8LR#rBmnzm&aQIu0F8iH6P#Wvf>t+wj3WeN*IwxWj8u>qzQ24L8sv@2+~v9@L?Qxj~F1c_uZZG>tFfukEt)(Q-xAeew;(hz8cHi>r|l2FoSiX&*FQHnK<YJ|p25J;h-%0dh@W@rkNHrO_e3`rF-+a?ALASI1uH5Sm?skY67X(HN{u|*cOKwA`R7A-|m&6=>%z@};fs422)Dory4kz;KlMx$eFXfVkwjT#Wf#73yqM%F81Q5f2dYK^G1P_{5>jX^+Zn?)LgjkQt{M${H6jj^&bSko(F(6)&P&{0OsA+>3lnk5A_8zEUML1i_jZ4@Q3Rf_^h%^(ItTSaV9teUG9jiRz*(OB9_(rU(LOckK3MT1z;sg_NQkd`$P*sN7)6|k+1v7=O)nvAie5X6kJkwZp{48<~&6&edntVN3ySRsj|DJm(2iJ40V%(WJ2wJ`-XrfiJVM#WKLqSRwdM9`wLg3`7`MMbJ&6D1}x%0|%^5Y$AGtZI#D)k<xROomvYkro-UNuzCvEhZ?E(Xtju43bQeCSu8CNdrqDjX|WWZK92;D2gqi3mZj)7{#MhY;BavFs+Ix+Ottf6pay*frX?blVaLY5|K&^M4Hshuq4fz)Y}Ny5Th10MJS?;QBs7EMoUGDQM987BGxF>XxiAV6{5jZkz-`WBHArxYZi))Mw3jmMvG|L$)dDW(HmlfsA_3wprS)jQkpP^%&jS9V-XV2QdW%wCQ1teT8$DGGBV8BDmEmIV$xbvW?8aXFo{hQB|(|7Ni7zPq{c`n%?*mif@KWUV*#Yb%#y%JWHlv9G$@jc%QV{}Vnvjz3P2GWiI$9FFk~evh}6wvCZLLoXxR*=n>5lZBu0xBq_Z`fF^pnRC4nUr(=s*+i7G8d)|A$aSVGJT8qsMnCA69~Qcz-&*%V>2Mm18%lVZVyjLk(RQ3+&>jWAOQB{InvG87ir84RN$CLk=LGhk(<VKm5K(Nz(kp){7w8xj%}sF5L2NXcZAyISbNOwx^aT+L|OsMac#wo#i!vrw!xW@#%;ML|ZbMPShsS^^Oz0YR3r5NZ_LXtpX#A(~SyQK%BbMrzE)k&28U!Xm~n2m?{0Xr>5OHpa~~keW&{7z73yVPesti5l28lT<_+O4=h>sG_iAMy(M{)mk-0A)tuKLQv9Dv9!{a8BC)TA}GqmW~K@vi*G+3>u*kC*V4LT(|YZ$X(kO(6x5oMB0|G4no3a#KxSx7gow<^qedj!nG*&^BTS^xT1z8fMzqFcB59Ush_e>4grqH!#HAR(S)#%ZcIgz<Ooo;-DMCWRmQz7JcMD}kGKK&5dU$OVTA5ZgXe${DQAWXOF)}no6&op;7DSY>q-?NkZDuni86t?IT2hFJsFpTtF&L@{tWZ@|PVC#weBr#|kcAa#Ef%mzgBFU64AUxRKrGVGvtpA}S(;{(NwX-aBSfYKQKJo%+F~lnNh3x;GHjt~ifAcOB23a5NhJorAe78BP|OijO+l1{7?UGrl!lCA*tBM|D7J+$Y9$gWDK#4w)-kk1k!>2<jkOs{%~(h+VOH5oSuG|YsI_3&DmFsGXqHMCl8maQM6^tyBB`p;ipH^xA_Pse(=28+MyV;K5vW>5q-C;}Ni=GaCZ>yJV@#NkG9i{M31UejXwj(2MWifAL{YX%nI>j7DA3Z#kr0qlAz>kuWipglX{a`$#@M1Uv07xMH+8O9(*p=pSP_vd+Qzb(p-Kjs6vJY(DJvwENwU~z*(zL5@9oMmz4-R@O&e^?)v;)@62cO#w6?6Uu#}Woz^25hSLpfl`Mw58BQn@1CSpq|Nf}8h5@w*OiAv2(*36}3)X8n5EGTA@qZTbBh|P_NsSu>dn<l@vdiwdbc@_<gZ!24+4Kn3jMWG-Sh$A9-^ZU*_9}}!Et761VvaFKk=Sy7DO+KD`mnKxOL<|$#{q$(&`9nIo*WRD^S<ZZAE~%qS^7oNVWa0Cye@`+n>4#_Qeq!rZSh6|wlgHOs-L*8Vnysd2nHy25v}UlDN>Mc+GLuF!Y-p@3R2EFF8Z{cmnuPA@WRfDH*;dFKCd69}irZq;sM;(>Q7E(<R2v$^Y-~lW8&oq`ttcxLC6$d$NhO6T1wm~VqZ?$=QA1iyv1rk)43fqwNRV1(g__tUjcG|#GE`?bY_SY!Eeu*lV`$im7|he>Rm7trOen0H2E>&s7Qz;dnHn@`D8&pRB$AeBo^mKwpczUcOA?bCB9PNaZBeqaK`f$HNRXHL^TQ%UO)#XwTb{Xxo7NRFA28@Qh8Qf<Ij!Upl7|{Y2fo13u3o#=bR6%Cz34gl&B-;+unNW?!3GK`5L%6S&AxXitYVbYMi|pfHaxD9e?H!eeD9u(MdsbzT`S9yy3UGCVj{+7jD-ZQFLmwfxpcY;P#=4bJ##s`8|sGjsS_;<oSSb0Wl{0Ym_ZnJo4Sa(g=u`AZ)4qYp^hSPtIlNL@O15kwjM;GXl6|yFk}UQu|5079%u>{!@qobTNR4MGb>_@R7Q`AtA>&)l8u7aN-<4Mw3g1FmOQihr%+aCXsS#lj98G-X)>DvX@r&{nQxP8vWCCI<oWW}=93yEf&~bsSjtUA$|%WFSd5q&WWbVCio33UJKp!M4eqxTS)T2;La4JQv11^_1YrdfMF_sv+g@*pxG+^>F4-@x_Uo%*x4W+OjE3!y(iJ+^U?baRCB9*px0oJGfk{~l5(#F8qZ?{AjjI*5Wkd|IMv=2sqZ>sS(J@MjG8l@HQ%cJzO{R<$v6)E{7P5+oWT8nFjid@zrj{t!+A(1yf<k87L|YM6EZWA_BL>t~3M*u&+hWp5w8<=(Nufs8*r@`Etw>u1R<TWn&84+%A*^bRwi4THRTZpZn55b*i(_Qe&8V%5C7DbWnwYHFOG#>F7RD_b7^yL>jf+OnNuZ>#S~LY46kw%PYBd&!$%JY~QKE@P$t@VBk{YsXS(&tgsVOZ|Selg3QKE}QM#WJWi&+YyjFl9dNvi^8pvufvD;2Vps0xjZqS0csU@9oVjTI#((q?N>wMDBKsEwke+EmLHM4F>TNvMh{OJtHLAtH%M5|IswB-pZ1EP}!!l!&HL3o(-|Mx+c>!&GS5WXYgu6v{+qB`Hj#teYThB&KPshRo9xTQz8_7T9dHn1obYGO?=~l1jA9TE$~&G#Vl*s49XsENoguBPPbl8L~?zD5Nn-h{9H4#KEyk7GXwG*vO(<F@|P{kkVqT%NtT#5V0At8YP-(u#^;xq|CGeYShZgZCP53(FSVOf=g^wY7LD>u_h`5C5lZ%T2oON$T1As5Y{xQDp92%Yc(ur!Lnmp1Z-54YX!0-S$ylX$!|5TX_cd9U`bH1O*S>6#@bC8O_IdQfZAYT6*d$h2$35R6E1=gVXH~Crso=(Hi?@_wj)s`wq+Dj%E%%n)X0X>Y6=)CVYV!gQ&S2o+a}VAMx$eCK{HCE$*gN77EG0r+M={-HY`S^MhGn;#YU8kMwV+9*;v{%2$l>KV;YT9R>WZ~sbMG@X=ybjqY;>z#w=_CY@%(VO{k<XFe5CoOpqf<mv*{AA)`j2K&BBHw5<hFWirT0q^4sgiY!zzw6V0K2?Zq@##!>}=Aq4V77A_ee)Kvc9vS-?h4N8Z#-W%Zt32B6?|0wr-&shgkg*mvqitkjhE1th!xo@y+L)CMrAtX_M9q;BY?P5ilonE`(`l8PD=P&yp{bQc35L{@YMVu|TTt01ve8D?Eo^L9$XZht)L@xrgoLsyGbCA1w6xigjSNv~8)&G>q_Zmqh@q2Gpo$8Jz**K_+f=PVN-*;ssd*?Ykzc*d?Y)w`gR{M<hyTAE7kb+Pf-xIt42%?u1_?~sZ5UA)yScF_q?XEKMkM9N2%1>AT^sS;5vBWgDHA4HHDW<jKODma76&<S#!A6t0Z<V%DB8ADR!O#zSdwN<iyDb6Nwi61pf)0-7_qWh7W;KtO&W6QEuos$HKM56B8*H;7}09dmXg|<iAZZ2q)M4+*3G1CBut1>WsH(hwUXF2i(-=2CR(BlY-&p}LbjC{qim)tMPkJfwTiZatroGYP-_;&u|=u_MJ1zFOERdnL{Xz)#<3PGN>XB|%+<3k6$Yk77MZ3{WYYphl_bb!(i2%4wIUiq0VOhNDI+PAQ6w#cRxOImAlfxXsMxIr#41!8NfOOXk{TODk)tyisA|JjD`J_ENv4cMEV4?)CPLFpLSZPhwJ6Aq7NIuM5+c$~j8&wA32GxmR*Y*InlUmIZ6r-%F<KZ}V-qaVRzi&?nSc#qG-!<iSk!99%}R+WLNt*9V@8QICecz@Ak8$|QE1W_#?)2<N<<7%K}068MFuUSO*Mq9WT=WmV=S?tlVqZbHcCuZHi*!PMwdFtV#%zOWkeD&i$>IJ!Yu~Ir7xw{`gEzXrDTXKnxkWF3{9#lGgidOLbR4Gsf3wLinKJDRB1L0ktSuCrAAV*v7$_CG)SS0l5C|(O-3@!VOYcjW+>J$!lb5JA)02%N>UnZY|?2gMk*qVYDK8D(xf7d35t@Ypk-SyiA|GOpv9U~M6j6|C{{&^2$p1_v0_pr%>ijFiZzP!ZN>Ah6J_-|nivS7gqWhxV^Ky8K?S6eG^J$HLKY%|gBq09F=-<kQKE?$k*L@SBBMsy!lp)xZH;o#TuoADkVceB<#Dl4vd#V1ESkpF`dYt>&f48Yq|dJEH5d|>&AG;zMunRTV97{r`1e<{mgT1RchtF>B+?{p{Vm2bBF1J*6&5WeB~hwFS%4aiDYg=1RU1PDiZq2ILq?5(4H8j`%(lgBYBmcN3|hrhZH<kwtctSPi2}AODOt8wtVYEZAuuhCqRh4}jk3&9q_zmuQD}$_Mv9_}jgpg5ix^7=MMh~@TWGCBk}_z~n%S19#Y$>eMABwPn<)tvN*anIX;`#tMxw^lRBARcjHa}ilPRW3Q&EzcGBLF#f;0;@##tIDrWGl(H6f-TOk`|n43x@brqYpuF%%-m(Xq8cF%rztsW59F)2cHnNWlcujZGq^FSW$5LPVJgDKQHpS%}ESnW&jXDM2I|6Kyd?DGgF=R-bO!WoAaPtw~UcCfM37qguwaXsZQe);0>sq^z4o8lzHLl8tE-Qbs8)0kUA2k};sj*%MJ}SrHOq1&t#qfh<b~Y|%<oB`?QZ*wULu2sIieQz<iMnp9FOqg0e(BVdILWtvHrQI=&T8qC8aMufx_C5uD^qcsp|lED&8Rg}eMD>X8TZA6lb22zA(VPvC7q_R^ZNTLmer9`DIh{TZ)R3d;zVS`f1EEbDc#k4_2!I+U^sYN6sX{l7HB-&X@VJ08*t~4lvCWwmDD9D)r#hIxwibY7+iXg@<qZla3A!8UUVuFKFw3xJ-BGOqTshFg(VxmlKnUhmZVuaHT2oMuf^KQB*sx*S@Hzd+Yfr$iZHtf18CW^%rv9xMQ7HN<g88Vn=NvbxB@V7NZ%U4aaQx%ni^4N3>Ln}*UwUu7vyAs$-WUFaxHDZm8SvJtpOtTubrIE4ZV>xD40aapVGczoiGFF$*p7XN0ZE~#^*EL4Sk!xa$Vy<qHOD2*rOqj;gCM45EPI5s_HI&j>Q~PVRu+^I=Jhx+7?L)B@cGd{(7i4S|S7imUwKZmJR@h>)vnpG3I#n99n@rZxt*l^+ByCnSZHsC&X);-u*=1WOt)+ufm@uPKMzs}fsBJSxTx)ml*0#A7ZLwIW*fzHJb)e8OQJJzSuj6#HnKoapU)3dy6QqH56DyS!97P=@4<OMw*rJVHH~F4erUZi|R?4NZY#R#M0@|svwh3)EQ))w6lWl8at#2(|Ahl?QnKG7s9JWgmZMOL~+oYQcOA^tLZd|%uq}bNGwbe3`FK)EazS!xgY3FbHAU5)Cq|K7XD<Z1cQfaFnoeQ!B?z(y1qT1S(x1HKV)WsxUy^bM8?Z3yI6wI}ZD>EguqAL{0NeyfA)pXi0n6mvY1eDkF-D;Uww#drCBqfs+kuwr0hE!~tg{Vw4OtWZ4+eBkYt?syHu!2%~&1jHHWYZOlQesqt5o_ePDA8mriI|~ev__c`B;DMmYQaURrL{yUGB4MizkTKJc4~EeUc^zF?_F;ykWD2hq*|G%(6T$7WRojw>AMt{n%uKQvQ(N=8xcjLmAii3w+hBIv6fRwsSVDijUkFih%b$|Qq-{9N)XJ9pE~Jbk`$K5$MEw(u}KV|$y956YnqVQrkGY-;n3@B>YJ{xtlb&Pp{!|b6-PK&KAPOJD2jaGE?}_>LW(JV7hh!6iwT~oi@F=fE$c=ewY}{3=e`sWVl0QdDtc=P-M7B=to2FLA=Zr@Ym5X|TSaCxOg*$}YAFBK;#5{obgrcmkts3=|9|`S?cM%;cG+VE`*%jA8Z3lU7^t=NJ+789L`_nN0+Yr8K_Oktr8Lo~#!a(IRMcPB^UpO>BU3UXWS(1N<ox%P#FO0#uC`oKO=U!oMTl<M@qB!5j`chgR@%*EnOL<-Y8b#UXsFqnQdax!*+|xdZ59;R_~v<P>9CF$x|~s1SMDvc>^Vmq9`l+tHK_}U+b44~L3^N6dGz|U!W!zqGl*q;XQmuKJj0AFJ8;HUM59lqC_k?~=_IEu|B9>1tQIX_&vuF@<GD#%DK=rhN~rkelZ66hRL`tPCQcTxj)O%bF+x=di+pm5jinED);1FY&0Q+xjFM=iF7BrNcPc7PzuRtDHH#V=e@g7%^}8Eb2_+IzApd{k+v)y(`+bv1qKy_P#U+yl'
    b'rG_$EC>9!wS_u<BU9OQNGNTljla<Tq%We8_G3r>xBb>uZtSZr{y26YSW<(@EX0DY{5LpFfYG|;Q+S5GF{`Zgd?|UAB8B;~Jin27BD)P8>yM6onHodR)-Ag1b5=}8aUDtQ(+o?oRq*1iqbjM}e!vbe;h%016LMW;Fbg=2~cq~4jfZ50oTujAK6&51H?u4QqALn=0_Q}_N-C@hVT5ma$w{NW4cdB>(cay|@Hh*1zEk{<*W}*TNf`%Dwi$(>d1!S+%?~>F+Q{B>Hs$FPx5Ah9y?Q~;o<<*(TU^=kIOlk0fuvo*qfn@kwKu(U%`_cX;kB`suAvno9MO!?wOib(Czj`tl!qaBt$kqRKrGbnpEQmhtE+ncd1D9tM7pJMs!36Y+F+l_8SY$qnDb*?hf}M18=bPd{QYd{Cs|5p-)4hA9&ua}~f1JQDVN2Jq*M{I=o8b{B;+eF%^1_Sx$_x-#Vk=u1kJY;m-cmnukoxw$?oN?8n%3#7voQVpWbEG$$A-hXpiuS?ok@q)IL%+~c%I(Zv$HViAn3B%O|vFl8IZ3FUusUHjN)aNp8<iVSAG4>)6S`#2e$X(eIBSB-G|Q)WZr}CIi9VUT0s&ig#cY%{3H%mtr+w9&wp<mL{~vXMLVSul&SRGPTQFNGW&>5p7lWJQHIQHFlR!z<EyXNH$BsAk5u@(+8#jPf2)yCH~7~i_vPBax&HbZgQevS#8uFN>|DT4LSJ0X8X||Z+E7Fh6t<WJOf+<w*k_ElXB~Iz)x+PHy|F48gvpRU<B><5re=WCK_nCr1N^7b84np|EB`RoRS!)DK<S1ik_IQFDhAk7-LoyMV8WJB_{$U&9abOVOc<*6z@5)sc$;@uDYFVFu_w;gYs8@2v3LG!1$v+3oitf9Dfwn(`)E#>3IfC3GXv6O8IYwyy*N6y5l&@B$d)Zif1liNJdHb22qp)uQfK%4<TNaHG#qOe^-5(5C#Jsnn30Mk6cfL@g!)VKYdBVwA|gJ%vjq|PvdA;lo}5G&3m>cdVYDHp2E`bAxF^N1nnQn^>rc)@gx`+4OxN`1<-=IgSkW8$QAhdZlecW!2q+UtKG^{MGHH+zKW+#RFuMZdKTv$Q|44Lt*>MEFWzj7fO<wLbF75XAVlhNP1sKnZ|5HCnMUN=2bm9h#Z|S+;uDkW~*Ye^`2_;FSiB7%2P(LYDn%HE9Osm#&nY4%7E)<dqMMO9KC=kRKj3It|@Zg<SO_0c$UO-OubReKD_-B57%$0u&hRL;}#gkwpP{3ttJ<?=X_LTun`mn<&1xfTUs4NkROMiJQAi6`D*@bz=Z8vvhOoM!D?d2by>QVEqK+`}}mrdCw$qED4=P?n7>zR-iBN2<sV#U~(@A&!SW-}z%DoT+ei7)cHX%xnb?<=y~`0gzlq+MOLukhYlU&kADBTja)w_J@%Ungv}Y@&A^v3bj+qejWFSuAWbN<v+(S|X=juO!pUY&i%`jY$&%MI$LAS&&T|N=DxrtD9n?(Y6~4YHcRbTNSi+JLfBsWY!~jZkoKeB%~@Y^0}|J<(gaRw=pd-5u%NaWeV=NVpS-yl^a-%lS(FcbvDUbOKLS>$#YuQEn?WUW>~gi3M`c-V^LbfR2vnoQ)_9mRclCWh({}!)L5$;W=2ycP>p34$!!e^nrx{~<<fok({B~4B^I@wcH12rRutH^TO9(8w<e~+KAV<MlWHo|NHY|Z<QuK2sr~uEO{++yXwwO$X<l#B%kb^arh!v6EVX7V(Ji%NwtL(Xk_<vYKmlYR3-@S5^3I%Oo;CXSy=$7WYep%WC{U%g{f^pA6ZY-1-sF_Vre1R9No<=Y)K=57uGO&C&F#|)&7C+(Qr6!0Yu=y=$Shbf!K^O7UKmWlKgyJSGdSzEOKQ!jiZwQnqa{YC=dE=@sI<((8Ipvu(JZD&tg1*MqbN2JX;f@vlM+!%GPIAb+?Oucwn}E$(X}PCkx5aCpoD~xnUYMUHA!y1`)?X)3W7w_8zP{ws3n!VoKSvTLbYVHGZds_44)-&N80JMj8Kuu#iA%yYRP-!ukPO-bMLsu-)*{>#U|0SHLO<9&5&Cp+J#oovk9>kTNMl32GS>M6|iijHmow6W)w1vD*&T1RLaaX0wQXQ3KkZvY)dJ(LtAe(wdy9@W(JKc%&lsKw(jk=ySi&eZAJpsU^;c1Wo2f?18T!Eywwx5qgaN~DxO(Gt+7VMZH-$6tYJ-AL9w(-)or5<p{R+B*tEii+OsN+vo$h7EZb#KEo36vTVbf%DA6>vWh9dgS+thGHX&BYtx~P3KKE-@ts7onzqy&3O(>*H$y*n9Y&C(k16ZQgTSBuiR>4fogo-muHls5r6e~4tvX~WuD`vDxHW{YEEw+tfMrsrpTQ=COhF05aVX+HiYE-SDn@W+A(lTj@N}{c!TCenG_Q#esVvU)k*+D}ktV&k0rpgA>TWW^b38IQ^m6@?7Y>io;Uyp67uOiY+j1iL9q=}S9{Z5-znNdZwQMGK1s)e#!3t&~WwxngG)N4}<V%XTVvbNq%)gsy^O9dEHZB4c*u#vTFk(A1o$w?8ggc6klHjRy}TH6(3fY{i=6&l+iVzH#C#A2Y@HpVKAM#hZ+V_1@+q_#~-77&T~>!hV&DKM(pSy<Suf}0UpEoNHUiHWUQ4XuV&#TAB2HDFa%C7Pt9+ie=Ltrs<J7~5hti)f-nAQ3TRYDlFfR%Izz*ir<R5?YZlKqE;BHc-f<1~sIN6lBCx3WG{nefKI$6&n<2$d{Y5Xer%Wvf8R>D`70c9cgu;tQ%DpHq@k+m?e@~DrJ_lTH4yHVxZU(Z2`8#RcuvTD5<d}d00AWZMG?r8I>x{sjD=bDX{anY^p0ZlT!v3riAY1#Z55HVo^%B{M(qdYSEiD4YMf7+Pp4kl7uM3P50fl#i?Ii&0-4oT%=@87y0X<iBm)n-xqy$x@n!=C_<ZCskPN4)0~LHU*oQMw&0UPGa^A_TlL@ZF@rOWsfehI5C#m+n>uFp6|Pm*gBk+Z$w{%UR}+7k%7oFc`s9y}$pRZ8`fK*Rx-gY9X-CD^&gOPeayny?xMyX-#ok+k(SG@%HR(FZSTT>wbzofBU0O{}x8AiA)!{B}${X*uWR)62BVTB!1r$_4LBxdEi9W_Xd>wjAbGla`pvgbSbs}2(?OljsqZYn7j7R1Cd$M)x$~x;fceZ6g^9;d?ppUBxBqC8{kV-L8mSr@gq5OV0Z@vVs%k%uV1W%?%*_R0ACXo^|QD$W}(Nw0^EwdmJDR0u(Gzy9pV@0f6_v>|&V@Yh9qeO|Qi((mUZLi_kvP(yw)a`$V8`~6lTb+tTMJE3Jc9vm)HY_0|O=*7a>sHyBP;E7~C+9}avl_OhV^C^svWzONu|~|MMx$ziq`{bym~1O+QMGGQ8cLL#5VlI2Axml!W~!n#g4G&C#>8z6ELhCaLTR#+D>7EaGTOAuOBO3u*usjcHpbCwV%r%j8%DBfHY%bqjjgg)#<dnTrfo!^W=K8Nu5B7NjUlRKyS34+^xaFP%*r|3O-W}|idqgu!6fP6E^3YeVO&gMcwhOwbm-gHTqow0lTnLz;*Pp^6wbiKY$_@akg>e$GLs`kjdNV4Xl;_FTM9$xy<W|YqhnD*5PrMM$*4+FWeKR!CWWH0K-Lm9CQ4DT#$z@i88NbIO;ch<Bb!%BQ*&}aq+-(vAV_C80UeMl7IRU)cS*gv`R>Jq5;U2zoz(&#%f3QkJ4&{Y6>@Q$p+&PM_gqA5#r!V8n`G2mC`d~P6p@)BlqzVvr-a~{alTt9E4zqA4f$U8Y-1rp86hY~jT#3doGZ%E;GBpG3cnX7pSG|;6m8z2#`$5B$6R`p@O2EY@$+M?6?0G(V#6UUWFnf^HLLtLn%BFxcSu>7sMjjw{C2Ke5++}cw<u<c1EqA&om@yUvldN3n>U)fCi9gs6<3<8q82MNXei29l+7bi`~H39`0d3&(rPV!JGBzD)-+WVmc(jMjD!ekjk0Mhqs~xf+GPtP*K{;7vk{XNREY~hy|DGmC!6c5iJ@4vzFjcIR#K8iWi*hietVK4ndcIv2#Eg<jEZ9@(#kC-;l6v`=}8pHVlPXO%U~$iIkPHGay2T;NaS)II$G{>TTmz~ZD5RFp0sO7Ga1{0c-ABW+Dc}GtrmfrCfD`f!_=89M*m8=O(-Ny2#nvB>SGjwQj{|_AsZ9;<=s*qbSbDTQK>iU_xAQ}qh(F|cS(ZCQq7Gb2l;WEW|!`|RxQqbHx~SJu4vd~*kUM!`)$f;Gut_6vVQZwE+o&fOY^+}thCZ&o;D(nY&v>5(Zf(j%fr-8w*^}vh{)tBQA!~deJ#t|ZkCp!Qx9zE)^V~ZNvTeb%T=SNB26HX28NBBdiQGd)HGQXN5<nR_SlOIp-nt;2@ylajAR)YbTs*7s-ne+%TBN;(qNl0OjMzmiWz?kvm`Q~Upv(%#>7Pz*LSmVbk`IU4E%S~(GmG`iAF2#hZ#K8+bSr?k)NANm3K}}e!D@R%Rz{Fhw9KUkS?<#gv=`#dhUZQ^z2C2&z|(|H!3^2B%*?kIqvE;6vVPd$&1Z@k9X4L51cNfvyT)X4gzu}d{~e~U5KrXtd_`aiJKc)-CLGwV<yD5Y}S)zEk$DqQ#4f^x>TEFiyLILQE%OJnhetoWh|Kjk|h>_nxaMxf+Z=fD*9(~Z=Kr`YJ0knn2J{W-#qzw6}D;xHh(7By4!4~H}{5e#7$bMO05$GFe_|ZQZksO1uID`+F1nIwQZ{!)~1@w64Jvp32%FvACFhOl|ok4i)&{)O#z8*>fY|KED|WPRuiEy#O6xB<N018CfDCze!Jb$h(-n*Qa?R*BS&`<RU;Xc6$Un>(<5jNh>0U6jG8ty79v$vDu%RF*=;qT+LK~SWl*+6Y}SQTwhD=|0c{dCBwpI6uCx`gZBeytqz!CYOlY3-vuU!nqh%FMk!vYLwkk;2n6ir%V^ONqHI{29znz`t+^qRCnrhj$B-M<{4WyQqsZl-W7SSVA6x%BjwYH5@X^NUPN6%Z@@=a*QrLs}13ffU^d!^3ntao$H<hI7jZGx}_v5ir-)LU9nF|~_Ug_)+ACaATHlP&piBupp#_hoHF8b2;8ZHAC$p|zn)?b&y2#3&-#+7#N1Qk(4PD3uzv$!lY3D`P<&oUHSbW`FCu>#cQ=jLnm2NJ%8oUwrS(&}}lx0;?E|h@sUh-T!sH^Ag{;Em%~KoN`(z3P#M&b#!QIi+(%3++~fMBTvKXd6VMx@A&r7Bm~sKV#XaZtXtQ<w0C7ypPPtd#9BlYR(eTc^fHSRwDAg<f*;<q6TMIFzulCR_h`Z~R9Gm+AjDfq6&i+!Lt*{9ah>0m-n0I91rh@YlN6em)Hn6qDz<;L`!<$;c+XL?t&$?qSxV6>WRYOc$7{8Tm|8S}EVZ_aGZf5HiYsliVzU%#s`s}K>glkcZRIT8Y6!L!jIuV1Eo&g!EK3q!-FEf6C0s*d1k9NVG-eWf?jo5`&6J5>hUOy3(UtFh{@))>T%Ltx6?cj6oLVFm94I+fiJRM>F4R#Tas5pFz1pR{xK}k_YgY8LGDmji#<sk+<uoZNMmOJaO%TXLZ^vBzzWsP@OL|u2u^NRoVrmpe+p?CdP*Z9sm0w)yXsZiF9o>}53l*I$)XSZ$X|&%@HRgrKa*AxGK6>i(+HDOf{Vv#&f()e6f>CM+jV5S~8%W13(;7r(#gd{n!Hk+Hn1GVgO+l<z*LiEz|DCxJ1Yd+Ig27Ij#ftp$;n%GB(SK~HcV!rYqC{t}f6uR52yu{7D#ZepW&H83RW&J^N-&$>+qM2z?5*_FL1mGP{<kSC{QmuqHHyvc`mw%xag@a^WRw!xEi{st<Z&bL`2RmQB3I>hul#F_n3U8S!Ibx1Fq7ifW}?xmO__<Gy1esbj8pHcpP%2W$RqblBAa&1{AvB>wP7m3MOFZ|u~{)Cp%Wri0X333{zL3j*ljE&wOY_HYD5&&X(UDs3W0<{udd-uB&68X0SXxjP=zT>u^;Kv=XOF36)(3%Nl}Z=T)o}B?z-;Q;!GHjfv7Ppibjm2CPn?$>3^3pX|*XuqeDcQFqja<b9F3$n8v1HMlotBG{}kk-B&5E&+Y5hQq2#_<kHyLDj312%4AAYy8qI>iAh=eyB5uoHcY8xQiXn-cf*ca$s(=wl1|o$zhOg^J=|6ru!7b5O94fQiaj4a>NY4dy6Ht1n&Tz?yJ$aDC>UHQY`IOi6nljrQPTSDa+;$|sj!o5MvE2#NoqDGT1_-tCfwD_Sf~Lt7S@fnw6g^UWd^2f)D#h9)+(zSw*H%Ia>1ymh%fHt2nM3mQZ{Av`R%+!iz;YDq7qS~5@8T)O<O20w=$b*Wno#eu}!K>C}UPa)s-!j3f4lF%G!+DRM-U>EMrSH4MwG7X>6<jwY4j4nOj>GztXp4$jq>ze(utm{yULsu~oDTMGO0{-Qy;LgwS8(w<BL}SLdseO(QX6ueRS8fvIJ%X);Q+wVvI-)!uWmKDatqHEo)+VOtej8#a{`Ef(KvZfh1|EYe~lMU0q+nlf0mw#L|z5{-?Ol^ECb=iU2!_TMvBN|}@Q?Qvv?ELYmyq-j}_G-S$X%qa7p(}pBd#)yd4p81%fFjLyy*+l_GG`42NYBbBvSg|5(*e1}eiA|{}*=((-P}y4rTH1SVtjgQS$4ZKC`mUs=8c;HOul@SB?A}`xR$6F8O(N$rzt42BMv}6TuPx1#ZTM~4QrWQXzh!xdG{!>Fs%En^XrlLVX_RJdu$7HtCM&yPE*9P2x45Fnp3H9qNt8pDCEZxo5k*0i7Ls>%Qi@E~_1xR}`QD{|JD_IPP_-J3sIxUQBlbA1mS&A)uwqkbEg3YLmpJ8c&&O_$!>A3ZDKQ}`8IiKdYn9owTMV{f$O0w^P_k?+#%75{8c32EiKNLvr6ClHeNDGCkz+``*EIb;db=<=I!V7t&SGI)mAY}oMEis7T-TzHowq3a>#0f&CNyOVA-CUkFp>RtUrOePzEf8u!u<E16C0+xMYR^iYE7jg*uT8j4P#*>vTHLe(<4!;Lbgi<3Q3mMD%SZ9*4Rm{jehHyF}97Z77Er1J^x2-;%ijZiW^Z|V<>OE7h=|`7SOhAl-efM2DL$LY$>uEOK950#Zk6wlVd0n)MljGlFdf4Dc#i@ew(!@lNyFrK-zrnk&LAkeZMOE`EIJTX^Xpnxpc-ODOcWf`8{4sEX^fuvyf5|WCRi#)&0GIzJ7mQ^*HO}12;{ut*NNM)T&_+B~_%fT9avDY6S$JKK**qkR+QHD<+ndY=}saB_wxUZ3q%lNo`wWOM7hFbQMQ;86mPw`)u5{rc#yshePGJb-C6zOs3U=O}AU7fM#X3EsSZJE6TZPO;IMXjY*~ZH*@d){N7#=xK#tOG^pXu^sM=D>B7jGnOoauR``y#k@n#eW{QdZ`=-*_3Td(?QxvF}Q%16AH4GyXmZ1J|%G2jLWVH&X+13)M)`o*$ZZ$NO-EQYw;@4E9&o#>w5Xz_aU*Y7h@YUFr?zxK$SgJ8HOV4?a39_?Fq7_BwHzc6ZCNnIdFQ@bFlSvq3N*eC$6k(xKSKnP>tdfnB4JDB&vPLXxMn)qoU+S0Mdo_eZHf;VosF`H?MbM&)6g9TlHBg#tF`8K=V`?&(Bx0K~ip<c8d#k3#Euz$F{hZrv`zGscsLGbC*sR-X0+}NMnYA_+TPdqCv{`~}wyB$LmDple#oE+F_j1JrqSAi-b~dj!DvVmuuv(d_H#NDVQM6>UHeWg2bCJJi?ANKZV^}28T2d-x%|8oVL`kC-*3pE;sI+1-l}1S{Nd0#I#pQ3x>0A9a+@#prLcP`A&a5U8m84lVif#M<Z(c<c^W80Cm`QE-EzP38w{^>PHY{j0x!Fi5X=2#6W^7TtXbb5KOi@sSIQxfsF%%I<%xFxEBSZN6?`;WJHPVYITC!Qz>8Rg4;qLV0h<umfzP@&%iv*SV?t)B3VkC*0GcM<U684RTX04U0ZIsO|icrcDGf`NV+j83n<ZYSO#jT1ZvP`W?%(XuD$7GFZetVbxEz4RlY+4Ig(*%etlQo%{ETcq>scn=$mf7Fqn>$UZBky)^>E_zJirnc*K}M3>6%^{r*K{T-ELbdn!{V1sgp(O=rjZhweL1z#zE3dOBT-WtiIPf`kNei_gw+~LXe&^$60*&H8=(B|iGRG~=W?n`B(z#omZMl8_^w8wyy+`4ULCr@Sky91l$mQaY}K~eK}JQCMYTw?1cPcrV-}65v1KVN%RoX>J=_X5fOB;ICq!*YY-3<dnu=2vqSVYrHaFX*w|81)83_`Ce=dXd-K+WTzstB*-^&h~(v?Ffq(ntyQDWO+D-|ejy6)K8$QD06c8JsaE`HOfWJ@>sfz?$H@!Oe9%UP1BX4s;}g5SfJ>CGr;Xks*wro>|rilmR-T{M>4_1ufTdh*3HV5pLt%jddir^~I@Qbh)o)=Wlbt$jFCa^e(BM&;S0)d>~;`?k>-DA|=5+s(!=wawREH4<zUL|Rf4NMf@sm!DqOEuy_TS}jE(8%31Bj_R;HY`ZSQ73l_%Otl!JYL)J}e(r3T)Xh<f3VW@}GF{!Vq&3bPWGrn9B`o@Ncy5%?*x4ouI(Dm;?(Gs*>?7c}eRsXqh@z;mBv`lZ*EYAh?FP}ZV-#vOiX&FV6~7H`SlameTX}66`FU;Su&g%PGZMm0l&otdrdlHu7L>_FB$hOqwH2&J#@iH)SwSo-B9`*m(TX;fp)Fbsw9Se&8VxC=(HUB{WQ?p9TPb8jH5+L*sHC-6EfW-El$NGeO_LEDQYP4?F=VEqGfATsB+`LJlQe1=ifKYiOcTzF5vhq;wpPT7+O3dVS%Fs4ipIrTY*b@yMWn5<1z}jMrfWvhP^n0(NlGToO|pzoQ&C3AsMKoMkl5DIRy8V_My$r8_QxX?l-X?>0w~7VtyU`AMQWxbq(o6{p+;?~Rhu?up`_J8vPDa5HI=bNHLGYd8yhKG8#ZMq)N3r%lNPAkOEn4#H4Q^6GggyE*o;<Dw5mw5$pMrpn60GCN^44NNi>!+nwcbQm8AIGrW-QECQyjhl$lUbji}n7)LRv{Hq|9&5^Y(w)tFI5HfqyNj7-v$XslafZKW$wGD6!em15e>g2NT0$zu}Cw#!QjL}d)9nyH$Cn`#9lD^{_KS({V|Y-4DO$%cz<Or|Kb+bcAUBPl^dgGpFcYGq`$iCJvcVo_@mt4OsQY^>DGqf=D28bK|#)XiyTZ4(%xFwM5o1vXaNMy6KAQIOHLlEq0{Dl-U5B}~n>#YAA%Hrbm~D+spRQx%HXmegfzVks+asV!_;#+i+YWvtDjwHq3Wj99eHSt68%Sf*^7LrTVrG!jXP8gzA%rk0vaP*BNjLq$fdq^4>WT3cd)M2VYL*ll8sQwu0Yqey6|#%UV{NtvXqY-<}65h%ekVrC#om9?=eS|c>AiEK@X(%U7evl*J1wkac0Vk{M@nK6r0RVX5Y8e&^mtV&om*of7cshK4<tQ6}p+HIz4Hcg_9nrkMKu}C7sTGF-@u|}lRO^V883^dWQSWPIBT86C_*lNWEZG^FjG*yNqp+QuoR#P@fqLRu+(V)?(BSs3SHAaOpNhXMlL}N*^lV2N>nTbWUQL7;^thI^?%qY?;HmyOasf#S2DUu?JV>KqkP}^ynYBttnW<VtdWlfYw)Csg~Ruz)Ms7oj|^14>dBEvS5GDSv_8H+)rWGST@l(b~F2(^o7s~bfil3N-qnv!N_*(w!@H_o>iii{yiR7r|tn<S8ivn1B23Yr^KV@)<PY{_Lom5qSHQL&V@OB5R!3rU#MV<t%`lCfh@g_2;B%tXp6A&Mo98yPH#l5LblWZ9IP7J{LGu_VQk5<oFzNn=YUklJE2+X0L-L~PSC*w!tqYX)0tHd2_T$s*fUGEIuAW+@{}8&=FKGPWaDG-9JNuw^q1MmC`~sg~8FXvo_rq%~Ej$gDM!Vz$wW*+$D`B*Rdqk&4=yv1rn4W=$wFOJyl!TPZ?<O|@e-wXsO37*^SvD>mCA#;sD-1zSpD+hb!<ZJDtq+SxHw(9#J;Gbtj;gGr>;B-B$QQB+%OYKv`)6jVmmN~o<H1w<IAk`Ogzs@Xz?Hl}MbO<_hUlqN}~F(%cl)i#S_Y}OWIV-|#HWGXF0R1v0aNo<vD!!$7r*+kW7v{EI7v_@G9grZYo%GI?3fk8$qZJJF+WoFe_T5XgSvlWFgEhf||SZu6IGP7lkSlY&-w98{uYKb*fG@BJbk(!%hVwhzOs0~0-jV4Pg7+P#>pbAk<L0F`Qtdh2&L0HinR$C#qip6VDv{p6}N^CYFTUAY}m2DBSl^Q~Z6wJ()Y%4LXP@5H7S#6PR8p##246N8BNljQ&Hd<QRQL}9rjYW*63XNrLrLuxrn3filY^*gITNM?oEo^0G*|dy{Y|O08l4&ip(zRAVY}88Du^8KJjcr9_H5S;0V#RGGt+rYg!c5AQvuL$tHl)q5MXh3r+ZHXTHj835F>Q)UiyK9%i$ST1GMf=Gq-NPnp{+?9V_6c$DXlO}sH05@O_b4Cw#lOql50$1t&$^AMQuQ>SSdv`)@qhAS%iaahGu9iMw1m}#8nws#BCN$qRhsX7?Rs2DyCSB(`sfmN+`7&D9~d?V`>u3m60_vi4{dLl$M0s7~4g$ZH+|?YBtoY+OUy|&9;)1Ye^&<YR0ysQMR=LnMR9Aip6T%Vt|^qH3_05vS`M!C03Hg(QT7kV8+I^B~@58ix$*Twjm_eDq9Izm9<+fhQ`rsp)7?OO`_T;(O|Knv9_q%B(h{SHj@^`wPMzyY)M095d|TMFt#NrCR-J(#ARb`N>&tNvo$0diqdUH)r|?Qwup*0rlv&^rACVi!kK7^Y*JR#rEEshRjpN~Y#U;WR3>R^Y$Br-8*C-4)s3TQ(wS6fDrHk*WV0d@0A`~bO3f6Krc99rK@lbmXw+L8F_a=oN=#5~Nnx6cB$z1H3fR<EO&UrvrBSvtZ9-_I3tEkfQc0xPq!5(b5siwmZAG@(ES5HyqD3=A&1EeMH8z^IDr-=QptBQLwhTqEMH(>3v}B@%37TaTS|r9IH8wLXBE_i5Lqcd$Gek2*8xs+vN-zc}6oP7I3qhvIQxda9krPCXV;Zz=X-!%xNYSGkMyQNb%WE161(BgP(rva)TLngF$%xsFnW(}^t%$UnD8@E2U>js>NTkt46^My3GbN%yBvh*rQ)n@nG?|f>VXB&Gqis?oV;ZuQV^Wq##@N)#+A)f>YeqD(Mw3?3$^y1*tX55tHLRItsJ5cEEn_ma#bZ-y+bb&rP&8J>Y;9X)w#KT2G*-;E$wdY<ZHk#x!$n54QDaa=M%x=$(>60UrM0q~0kD?Bwu;JXjj^^dYAtO>qiwQPv8<96MXXj0ObuluO)RlVB^ae6MHn`yHL*p4Hf3ySMGCe^pv=XpB(0{*$k{EV*tLeyt*b$`jSxYsXswN_Gf_s{Q5x38pplYj3dXBaTG5KODoG8fq^w4oY*j@WG;3C5sf4h!)v=Tcz&4FzZABYxjTVSVEf&B<pvZt4w3blOM8;u}X)IO=n;UBsR<hBC*(?!^Vl5gpX-P3ytZEBv5n`hzHMK>Gt&9n6l-iA?%*w#h#?rxL*|C%@R;;F0%VioYm@195&21Y}RYt9~Y}%VNi5n@XFm0tR6jh8(r83Ag+ZC3XX_2Vg6(FLbng*mQC~31Xjfj&a8fipgvPFhzH7yk~AhA(uW)VX&ve8CFQwWn%S&XGf4Yp~NVP=@olMszk(Lmc#im_Ix(vhf*Gir@dsIjvtnpnjfD+LUrH8o_`vS_sywkrrmGiqx#lWiKwtW6lvMG7f|+Gg8Wt)nJ3W~3>IvR2bZBS4yyZAR3xRvHUNu@>02wnG7ElWB~x0ZFh?jA~03u~>|mD6wN|*2Phxv1vla)NLCTMynNSF|`JpD{8hSv0EV7OJb81R+6Jeie_bOW|=KEu(E0c&T?dBYbvaYQyDfiX)UESECmgS)r)FNDY0ZL7REM~Q#PVZiiTEb(?ph7OxiNkR7?d%Skh@xvKXjn$%#scwkfnL8q{hnWZOxtNvV~JW=RWJ+R<q%1sX!EZLzk|MS_`V*0fqJjbj>3s}&%Wgi0l~gJjulQfma*O^vH%64p%3BUag!u|@?NTWT7%)NH24)tN$=Hl_^*gJV?@qNuEGiWJ)ltfE6|#;uz&*4c{6OJcUAWo9*I8x4(=+LB6{qZZmRY?dM*wOTc-ZG|kB3~Xem+6vK%m_<@nh{n;jG-?ZC+AC0|p(!XU2BMhBNld1r6gJhEDVZkJOEF1o$^wn6YC@^8M%vM~jcXekWf@CV7GP=^)sj}RB2tP?G=;QFVkWfNO^qfpmZH&WF^yQGW>~hx8WN@jL{w>P$!2O5BV}Q=W>aFdMXe=(*ewMbqiso|*xO@b)MT>=t4%9rW<x}nNJ+7oR0_pOSs__Xu%julMyRw{w%FR+7TP4)n`o<6HnFlAjZso)w#89v8%Bd{TCuHBZ55+g4QnRRXx7G-+Y4&it%G81O^DVdW+{rzS+QFhwq=o7g=X6;Gf{;#ineM>Xri?-EtC{8O3bD#Yf+7`YSfI|8jNcOtVJ0jvjI$#3Y3tPvkKP4CPJZz6Edb_HlYhq8&Nd2*h;KxY*DtNjZwDD+fky~36{p8F={A_V@#<mq>QMrXo)arjRrzASkbK}EwMymHrUoIQf(w^OC}8#jbg^krL`+zYa1x7p|ulgHByUeSj>%W1QoUl*07ce%3>uHte|G5Q#OiaYKs*lYBeyVF%@Mp8j8jwlGsGkO=60ZY*ZwY5^S1ARLz4%+KXb?wksNn(Q6qf+eI5uRVK8S(h_YOY*Q^WQcalDn?Puk#Yq^V(OEXdwkkD6nYK0~6k^!5ixo3P6%nkOY^qsAW=6znOJc^fZ5lQ)p|r~+n2?hz6vR}t6(up7WQerc8x@NXAr>M`RUx#MCYeKJMnWW6f|@ppD+?PIYf6!5iJJ`Awk%b#tWj;LDl%$_#*mVmWU~;7SX*Muwxwxg)Y!{xqed#CXxlATO=M`6g_4*kvLkB}t)i+?Akx?<6g6yCtjOCWQX0(K*tR2TOekqY(rCjZ(X(YHsM|$FTViNSNi5k0P^7ZfHJPZ}N(6>OGEEaqN@*&KQE6p0Hf)<SQD$nRSkq}XsatF&X^j%Kq_b8kv9>Ub)g%;SY-u#hR*@+qXwYdk#bZXXMU9F8lTlQZQcxC_O-yD~i9wc3wM{jlM2!g{l+2lkW`Hy>p(+s)q>>=nBWXhvV+^RqEkz_!VkFT~8&O7tqX>mmZDVaSY$l@?Hj7yyN);L*CPP9>G?LL&ky0#^LRe;CStzL3+LGEWv{j2}vTS0-qyXD!v8@=`G*($<nl@%A)kfIbLeOHiO`}@0T8mL=*`_RQ7zMGR4WdK@f@aVpz*<SA8WRAG5&=@15)G))qXZ_AH8Lh7G-XK<6^)IevTdT1Ns|Q4p$bykD@8`wA&Lz&wW8T=GYe_87*lIlHj%YNY^z~Sr6$v4v}n<7B^JaKN<t7|(QL~lZKA7bEwW}tq_l0UV=1&$r8Z^?jg?kX+LD#1fZC0zD#?`EgA$oyOKBCB7SnA)g0>4(*hD1FEsD*n1(1n0%q<!*F<{u#ZA)m|CaBQ@vMFMkqRC>lMQG7jqa_wGLPQA`iDuSWN^PbMqNOO-%%q`hwpm)XOG_A)wI;I*Z3fg(QIgFWOw`b`D_a_iQXooO7L<*(4BEvdXxd4Um4hi1MYC<0R77JH1uA0J(UoD7Y-C2rMJR-slFc;55E7ASvQZ3HA}KbIwJAkeHqoJ)FcDcm%#6)sq-G?v8YIlyQDTi0nk{IlCRR3xv}<7m+ZG_&gKV2o2r^VG($TS5DAEN+FebE183m-aESpeKwjZ+@)~S-Q7|Kv2)CikptrZobY}y$XB#m2Q*sO%iu?b>EsM{7WW~Cbz$%-&Vqe-Mo7->pmvso>YlPn~$B?&aqDMW~x3N<k$CYnl;FhwF{QxY-|QDoLcnn24ESY%0=NKv$DDGf}in;T+@q?=fySg6)W0~#cgXtu&iZALaWLlmtWOv+eUO-3auSlTu<C9REQu~k8~ENYF7piL&RMxubkn^BEL8k1PoEfEPavZE%HskAAXO>LEE(*+GGG-ypEEX9#5(rU#NWugg^$tD`1rc6^Lgi%;%vsP_EMPNfww%97C*KMuHl+^~-4Y8wR5|m-ScDaa8EpCyfA+cyR8%(1_n1*5*Qz*2WF<U8RBCJ^2lA#%(#@VT(V$^LL6%{3|v0G{+G?P{;kkb~jGc}d7YY~WzEm3MM7LBab&4z4>qR~YxSdkjRY;CP2B?WDaV?xS^wurSD(Mf2rZKSBv85oSD#3e;E)e*KyH6vA$l5L{ZGZ506+agL*+C-Z*vbJJ~mKKWCvSLz9q@e=RsVJnx)kJL@7R8%PmZF7YQ9@a=u}f-dXtGRgjT*GnQJXNqq_Jwo#<iuXR!xkEmRTs$F{=eKH3-N{TF^?!NTR5tVlrBb7%@qWnL%1CNhZTY3Y1x7Wg62~#V}e@+bESOv}-kqvS{0BnvmK|Rz^^avo)kxwUnD#Z6b`OrV`pF#YCo1qgv8vlS@QJnG#AW6%47eYA7Q#mYHd?lG9Wc$}=@BB4ndg38>m;2&*Q=Lcx$^sihWaG$SdqG|0Ayja1QVCdRO94U=HmZES058EB0bk!^}%DY2x+2})YUwI#Ns+SX!hZLxydiyF2ys+nU|v_{!fSq8-ksx`JTtZY@IR@kg++DNuGEo>2?vq`2_Ha65mZA39DDhQIvFvW<}Y*A{`Q$<+Xjf~B#nwZpCOi5O38q!HwO`=$%Xt7B)rYOqWWF)lOwra_2H8#{6R%+NOiq^DKOGY(mk*d*R&5F#HG+IQ~v1VGyYF15Rjg<{#*p(YfQMIgFWYmV($y#Mmtx^eFV`NQQHqo)GRBDa2S}Rd)8(TzJO|)$kRiHJkinWbKhAD~_l*-sEY}K~OHi|adELt^+v9^t>i7Q6h18jk`P;E*TqPEgZv~9LEi$#r%24QSisI{cgR+5di49QR_1QJ6vHft0b!%Ukpi#922OJZe~(Xp#S)*~!iVKIu07TDS?qS~}=j2S95NmZc6ii>F0lCiW#)ofdAR+C08TSn2f3e_7LjjUP(!8IDK7ONJqt7ynzjU}lgR={epR?}e{NZLrYM7E}_R%Es;C50nKCN(vgwl>;gS!!lYvXzq2H73YL6G>4OMH<=!f|O99t4lW3Mhexo$^@;nv6X>FWmK9#4QPXH6-BI6XxKFtjj@Xu(2TU%u~9aN*tAwEN{y)2#c7*kCb4YECIu-;n=wi>)}o3-64PqaOBk9#B%0BxK~1QpqgFDuHj!&F7LBb&+cQz1ux+U$WNel(tW#rbnk})YDs7UHwkvA{EhRB5l9N`kYh^7PVM4JpMJA+;nG`8XMU<O1v1*Ng#kSif#*GzJSlBVDHL+qNV%juqvQ;IGv1%<$w3sVo+A1nETVmRhv1qNMRASMlNvZ;kr4vS|shW#2EKJd@0f-q|X-$foHL+}(jUv-T%vh8(1XVE85~EOvkqJ^`EYxV)F-d8b$%@#bTO^jrGPa8`u+X;Au@Oet)f;UZ(N?jmEk%W-KqRGTV`^h<rezx&B$%c^Vv3a1X+~=@C}SWjQ%g~%M$tvECfj2gF{?(_#;ryaQ%QwmRusx=)te<$1XNQb$|z7wRx}G5lN#1TZ5G<p#W6zG#cB-DnXy{3P-vM!YG%+fDl9~nODIu|BP58nipJ3!6*DHNGE*%@X_myAK`D`vQYC`aBv4FYw5G@tVv$T)DI-j_HYp++rm2!-#-fa(+G$!AirT_t*22)sEvDG0O=@Kb8i>mcXxf%7qgzR`iqj)CEi@WaGO>-BTPCQ&no`M`q{w6@RTCo1N==%X7zHylw83RFGa8A7lNqrpBDTq_R?{SDRxxIl%A{E^CP5&TMMPswgi>r)2%;>JXpNf5jBJ^jqgxbdF`$aZjiYAKqN;5uhz6vliogYnSgRCcY9yOu8cby>StPNNl4LP0M6HD_8j4WT*wZXlHiI;5!i-qSP?Z+ZwMN*A!GN&LSu;%&3Q8iXM75%^izH)IL|O|-#i^*OLlLQ_vRYGY(%VKgjEa?$YBt!S*2GH-V4|5~)neAMTT<H=j75rNMYWRCY6i_V3t1&%q-LnJQIyhJO{S7c(ut+8*sLK~nNeA4p=5}HskV)#YE4C>QE0JJmMT%Qw9{HNZGx)Ctjv_dYE5R74YV4KR8nl15fP-u+cQ|LM#Z3vDQIB^nQfMXQpiyz3XvqB)TN6fF=-N+Sd0Y;jHM>ANntA!MoS?i(=1UDODQsuh}1<SQ!5y%i8VG@+A%X}35b~h'
    b'w3BI#q|J>o)XPeuk|QPt)J#T1%Vf2fHrixrYbzzT(!^^l$%SBxQX#D+i%OD~w3;Zy5sevzj8qy-%%m1HrlSHBl+6jKLQugNq?D{;$QszCl%|zJm=J4Z(W4b6h_Xsynxxp(BoL7jL8>fUDVc3b)=O(xmcv+ER+tTFqBOxHMX+Kv$+4oM)Rhd;qi8_Hkrtx_RE3ioqS}huGD#a`#@VElm8i9`ZA^)2On}lFG*uc%qLM)<*rM7<A%UWVlmx{aG^}iivSU&kMH(tiMlfp0ZADRNwTPt38jK981u;^ZX2#M*iHMm^nI$oVKopZR6w!?(0+tG~28$MonP{<+ptNZtOt6VfBTz-C+KL83B5j<z5L8MS+Ytm2B^rp5#v;T}%2lRqq?(G7Yy~LEr4lqU5G-g*7=Vd1XsI<8ih!(GqQq@cjiRuy+LDUYn3)x9rm>=vF^LwN4YrnRD9SP{nIcMSL`hUpppC7OHpWObN|q`qL^RZ8iY(J(N;X3>LNaAhfh1Z=jbUP<!Io+W#WgXFsZEN}rctoX2^q6uEr8T&R7_G*q9uueWTho!votcx6_Z91k`|iM%EJhZ#bXq;vRRF*64GMJW>GD+l1!m%MWvX<7~3^!BG{B{g0{0#4QNo<m1`nvRaLB2v1=Pu6^zmilw~%`)TT1bWh)G2WY*hhBFxN|%`DO-s?#>26);w5ls3`|MP((dnx&g*mJu^5W+;-%CNT}0V#;C^LNydtR@+u$5YaTYRyNVGL=_uUrqvoY+A9{uqKi{1HI1>cv}+opG{z{bq-<>p!kWg7v;?h)mYI}UG;NAYQ)E;YQzp|in<P=Gn+Ay`F<~+-jftuwQAI^n8HBS$w5^LxnQ1hUAloFEgpDO8*%CG+)-oE*%*lyOM9mgqqe>Zum{E<0p_51;)KHpAi)?IaHY$r!X_hL<ZIVrm5o1|3n>8Vm3S(l4X2MpbYRRpsD$$LsTN^~1QDbZs5wLAzSkgtdO=DIgYZa^&v0GzpMHFp~iY-Qsjcq2WHK^8#teGZk%+wnM8xSUjMv*Ea(X>@9vmr>qnk?HfGBB3ZY}(kMO=zQSMT=}}H54kyDrrQ-q|Hc*#LFzSsj}M;rDSPLsAf}16wxMSV`2$}SPaP`);6H5%*x725o{7h&?!PhnL@)uV=`eTBS^C}VY6wZ)Mjc-vW>G!G8zqv!bX}5gGxm+QdDTxkr^h%OrpkGW)N7YnHG{+WT?m@P|1u&BAO(jGAJ@Bp@Lbm$p%TJO(;pD5gSa~6^&73v9n^?G^E)!#>5E}Lo8{UOoVGSBU4Kh6r%+hval-^Y*N^4O{%q^ZAEPnjZ|&1v{V?jHBB{(QG~U&BW*-ljcBSuHIl^|$wXR9V<a|G&6{l0nrQ@y6=EY}VA>RvX%r?|Qb{saNKz(RY6(jgT1!hPQcDD4%3+eC!YHOBl_g0GLfF|Up{<c7YcxrvA~qW_M9fgpO|lG93M9=0Wr-OviGn7Kw2>s)BNYi17AT^S%PLD*2${0VObJ1xwX|&*#YVyeEJ<yUu%_BYfWZM}Nn=bPWUK;el+z-z%PfO2BqEunNTN_gX(kkyR560lr8J6cwI<dqVrf)rl*v;qlTce2k!;vZ6lM_2lWiL^&6P}TRM@StBV{!i*DPuknM_kQRiv{ORvAUIYbLd^jcuf>F<UBH%4||>Esdb7F=8tlWYiLf=IzULR?W3DVpt^Aw%DaKg0p0>rZ%malxB-E2(61H8)InEwy}&2Xl*63qS~Y?whC683O3j)8wxX4Y$*!1C2UHTXq!@vl}fdn2FX>llUTK?16VOxTVz?Kvm)6hYGxI-He`XT8)`LTsx>m!H5*{8(<Zjt1Z0i2)Y~g1lG+xg$PARSR8*vFQkdE{HDgfOl&qskO2ur|nvJ$A17eICsA8}vWucm|D{Q7UHp!`yQdlZs79lK%Xw|Dm*4l#<N?R3F7O+-qp-rWVYLZf#rlV3xt&GH3KxASj8Ays!K#)rm#RN>2kjiRpNT{kc45cX6D2p3Gqf%9*+Saf$Y+BaSRRyq>vdtu|t%7E02CZgT)R>BylV(XQlu4{cty!engGq*LMTSYXMjJ#{O3-X=1(r=@sj4xlm6=H}Q8cqdTNo-aTV|$|s7f@fiK7Z_YFRAIw4jzX3NfmZQK^*}$pxD%Eg@N`hP5<=R90A}Oxd$ZK`5Cj85m4S15-o*2u7kd#<8{|MGG4y#Im%oSW8+qv9^<FwOcCKY!uj5z*e+dQr0%wLe-6sij=gH3uac?Oi+<bplW8cTWuh1DmHAXvQ4QL#0JWw*;Q;MZ4%iV6cw-~Y^Jg$R@AmpZAG+gTMWpxrL_pPw#88l)R@^O(?-HlGc6`nv})T%v13?fYBnt-!Bv%sX<3-rt8J8xi7PbHn#oHo6h^@)nKg(lneQU)TU%5%s%<GYAj-kDW)$0HYOS(?3{t}hj7bD02sNO^vnFaI6*QAJH7!PsCZ#cBXo(ahizdkpZG_m=VKpYj5H#5!je=;TRqME;B@EgYVkQuYk_t>^5JN^$N@-%0EgNXm8!;mqHa3#mVu}r_Wod<LTPj-(T5YsRv8*JvC0jyU6;iE{TNGBwlGwD$+fj{;rkO=xtSKzmp|+(8Hrr(tSfbeqLdA%Jj5A^~Sk<kP+fo*^rjoRqYLY0XXwZUzXx7MujZ-$Tm9;ZPptD(|kxer+wn(yVgK7e(DmAigNkt~nqfIQ9lEq4FNu=5(EsdcfDk`I6H4IZV8CkUrOhssxW(t;VBVwCo$|<lVh?!_)m87j|nW{FZ){>IUGF2HMq>Y)R#-xZ+wMNxp^Qzr5G^EPKi$WyIAw<~JYc!!UY>7)LnUW?0&2rJSQc+NnB_z$JrU;}-CX{WH6{5+sZKGNy!Lqj4TPj-?!Aoj>imn)uVr?+0SxK~5*jZLlK_q3VhGsNvqiZFpl_6^zCZe~SS535P#iZH^mT6-a+JhA_h26R~(rO!>YZbDlw9J+Yj2ha|GSozsWg|wCLV(4#S(1<wY;0tg_wJEMV@gbuOw?`kt9AJAr<+!jV`$N;ET)p!Eu}1K(Xk~_Xx!H2wHY=oCfh+2R*PCnj9uMP`d1>cYay|$87SKZ#YV7EM$u*ws7jR3(JX~DNmB@|CK^nNQiua#jhL}eNLEcHLT#nA%to|kRhd$@6|J^v!wRI5Y&C6+p|-`WRMwQL%`HuABxEStHIr=CvWygLOBtrN0;npsD{P^(nkw3gmbFkVX(}@Xt76q8mb7bZ#6}?^Xr>~JmPHLEB0@}=hB2~I(vxK}$&*xD7E38ui!>5SNvIOhwHXxIq_GH8h%uHkY|V<3R3_V7Vy2r~#-lQlEvdC^g3P6`OIDW2T5Co%q_)u(*2XPu7L_Kp$*8flV`$pcMIc%+Yinp(C>5%ewraqUOrl1uEZCB<m70ud%&n=YqgKfZGgB}ojiAM`DXCi1GSeBg61A;>HdUpGHp*?IN+B9kEg4NRmX;NbvRf@gR#G91rlOXkWVFgrOrsH-GbCd%iej;}Xu+izwr#d3wv!uViiMG^Y>hOVEI|~RV$l|2lQgu&LdIB<X%b5XrW!0^O$eC?(#@l0$!S%QMIuy!lG#kap^B24)iN4|D29cRXtj%CwzkH$wG<^bQEZ_$l5Hl++Cw#_#Vs(}vm#|^gGSga*{!2(2B@k^Nu;F>TV__-fl6&G(UP{T$!#&3wQCV&Wm?KiELt;CNQh~LV_3?-s+lO()J>%uTUnb5mQdQXw5(=hQ!7bnqNIasDNT)yqQIuYOkindsiutCQ3_<3n54;uBPOzKEiw}tDWw+3m8)h+l44jEC8|uw+ic2_fi#*-QY9vBEM;YE)EP+_jcSRlu?u8c#cdh3WZJO|O}5zDD%zsk6}F9}%1KN_*g`hesM;wMSxjWiYDUe88fm7q&@`f0QY1};NTEtnMKe=VA|lIL$!ySy*!+WMO|xW~Az4EdO0#7O+D67!5)6{1Sr%orn+;8f(pK3uMYBX%MH1OHvlhu&thBL^%-EYIX-2|BQkFK9(oAfXjLT@Ti(3_AZDU%~GFn3084VOkYi86Gtb<JyD9Ml{s9K`iV#Ts!V$CBVVltIQEr>K}6wMJSmcgYpEt*+LX2#jHVj*JLX=2)qvKp{jQj=>fWkrOAiliW|s|l!PBVer*qEWQf29pVGq}FAVV#cJ=wp5fYmfB2-C`Fb8u?rTYRy3NTLt@b(jBH9WhK6Ng8a9@hNlHYbl?KvbG-Z<sg3PIgjTX(8Ng7a*g%p{MBU%|2h|^&yN=S(!QyHc#nARkX1sNtXsbrFxOlmEuOqit1Q&Py%$zm!>jhVJenPp^20?JV}nrxy|G_*{HOw9~qQ9^A@(^E3iYi2W4fumTG#h8(eji{4iN=ZeQQdu!FVXU@n$XZ!S5@nRgEH+Y_lOPHsAt((KG*Kp!%_TOPG>oK$nS)}`n^0KVlWi1g*(O#rQ$;P4CW{pm8YPK>$iy;IQlzwLEhUMi8#Eaf3L`MqQpA|WMK)|z6jW#-7EGqdn;2n8H7P_gVU&iVnJGaNNR~CFkr7&B4Wv|*vLY#LA*hsvZH;A38jE7tBx+h}MU!e0+ZABd8jWgAZ5oqgGD)&+SrI^%RjkDtt2G&ATNR0H)s3ra3TDy^T8cD<HmpgaktATyrIM`$NMmCqjU-ss)NG|BY(ql{S*DULDN0Kd8ck+m*-HdOQfRG>87R?g#KjOrA*qQQQKZF^#cXJ;Y-+YOwkt`jniAP0q_kQ}6x0+MTWK;Rt4WI+VxkijYb8wB#<nzSEK*}e4NzhuSc6#DvNA%^t+1?Wt%SA|%8^5A7*tr=*d-QZkZmMHLYZwA*=t!WTG2(an<UsGqf1jUnq*lOnU-XuVwspFMpc?3ifvh>MwN<WAd(E0S~k(5)NQt=nAlpQOH(RaWwB;dwuvZ~NX2B9qDW~=D;6!1)rtsNuxTn;nOQc7jTMbd)RZQ~5^R|&!cuIKM3Y8kCRo~uG-@<$BPO8JU}V!HB@o#xQeslkVzOF{6DVR*QraScv6e=H43Z486x3w0NR)(0LMcg>l_Mpru^F^UGcyvR3uKuTQ6$Kq(qfXNlz`aCl7meez)@0cZKE4$kx7~@rK*&cVzXij1g#q~#;QdSX+{lFBxRyuVS{33$*jRi8cQ??Nn=13F(n%ovSu=qRVI@{SZT77B^5G@6^PiQXqXb3H4P;U8%D8KO0r21#hHp|#t|aQMlBdhG;D1w*hH8pZIooqF#t^xv=AkYnoKOrVv-2Si72Bg6HsZgO|>N@wlT4@ESkZsgEclJ*^wlOL?mR1W{E>;Nn}h=86_;XZAnBeCWewsgG>mdY8omwlNgIaBU4F+R1!$cluA-Xp++Pc1hK0uHcBYfjTq5vsg%tu8Y!4l39On_DJD!aGZ<8wHc}GVEi+?d6@ZdL+DRhGGHs%zW|KyZn!;EUX4Fumu*lfZS{iK|GEk&6YbMhgYYAC2mN7t7#z_=aCM;N^Xc-nXY;7S0V8ul#MMW8dN?T=Yl@Tli*(yz~7Pe_NMJ-BInYLN5Qj(CPMVd8D36ch36c|X_D99y=lNR#m-)oW@h^b7Ljgpk3Xp2ab49ucpWW*_KqY<o;n9RdkOo{?vlGK(;QmADljVd<O%xr?D)uc%#L9LP^M2$>S7}C<wF%^WAMMTClQpE<wwqaBi6pY9gN=7LqjE0Iu6A_adWu=iYMpR*>XpKmwicyH0SqdpBNiAg5wlox2sZ6p0)`~SKS}4q=F;*hmMl6~zNn=K>D5XZ3Et1766^v1oVOY$OSSm`|Em5ObjTS;6plWG`G%=WxN{yinv90vp_h_+L#Rz63R3w6C0cKJr5Y(Ft)=e@(&6b-BX;Eb}P@7Srq)SGWlz`D;fKX(jAdtq)(Ml-98zRk^EiEw<Yc`b2M9Cz90$NsTjZ~#lF`<%C43x~pL{g(AnuVyuMW|t|Osyw5sw+ZMMg^HRR47@5r6o3GFrp^Y6w(@+jMGXiO&b|Z#+53KQfRDIG}>86ni5hrW`M#-nvFEcF|^2S5Y#Ay(;`hJlF=;@4I~>gQL{+R2C`^N10wfo;!{$KV$hLEqfr)snFS<KiYYAx8)(`MVzH>TlM)z=M$t?nETN>WMz%F*+gggTSlUfS(TtFUXofZn(L!YjBWzMyHquba(KSNUl!>$uB*MWaO&HWnjFJ&#+CxKPQkE(<iq=M?1Y=uFCWS<TW)?Cc%!)M#f>AVPREQSEiAgG%fGEQ%+AAz86@z5jS%_mIlUhi`8z~f6(9*<|WRTH_jgnYFWY$T7F-Z{&Y?_M1$daR2v{;CXVAy7gFig~vkTM}fpp>%7WJ=Ojwn2)<rW%7LQyL|f(WRNHNVH8PStQyECL0UsYUQz5se88*Xwp>80izL$ve}6&qC#wyHo3^AsKpxA3N@5XrL$VBS+9F+<&!NYH6@mo#Te06lQh~>OxrC?SleqMCbE=hY9eH|m{|nO%-Ir2q9kZcvl=ocSvIRm#x|{(%GHx?ZC0!*HIQs8V`UnalxC!}B4$HTT3Agn77Zzj5^c0r%-cnzHAz^tkP1pP(ppBA+OU&QlM-sinW!+CDylII*`~6T*im4xrrQ$>P+AE~Q&}|DHrY0yrYP2%QCO{`YbwUcvUhW7Y}Qn4s;!x#wiMQz6xgcR))7^(RkTsClD6AcgJM!_&1*ptO>K;|5hmL!2{Tr<qBga$RAkwkY9+L3QDD+$YBL5@l4>O^Z6?WWwu&{V+O=3QV`QxxWT>dySuL5UP+L@tqHV2-TO`Viw1rV7iJQBv8n!i+lTlLAY$l}3W|3uzB+@HIG?5vlO$?&4(rqgyDS;M|CYg+ES(;?TjVLswmTc2(R)))HBUYm<Wi=YC)oj^KEv-Wo*%7ris%%QaWt5SnO^Dejl#^*IYAKdBFj&b9*;1LUu^UBzsFs6TC}y!~N{O0F5veV)ZL12#p%o>WRY@3Y3fZkA6Kht)re$U_B~TVxXpEIfNw%~`(KczU+OmeSCA6ind%CErCel<y5vI^n7L;bx+f^GChRSBvRT^r{nYJ`mkij8a6jLHZ(#E1iw9;!+T41qDG{}n4t(zMtNT~=2)FqlyY|XaPQDDZzrlS_vwpL|BQzKHwO(vEM+M1(UHlh-WG$_MLVIs+*HpQl!YevLrDlEfkn3C2uv?FCBQKrVl5RrshQAQ;z7Agp4Mr387MkH$yv`aQf#bBi-)-8%+nVTt$6Jut@nN6z(RGP^fYAv#CY+D*yYgm;SBx)s_D8(~LnA8+(i(?YV(#eX9!$~$oY*?*}O$e!ov7;o?Od^qNRw7F!HKnM`ijAO~YXHKDbgjmBZklK-EVSBMRso5qYcjT}ENxkfEQ3a*ObL=Uwu3dBO(cb?HLWu(GRUP2X4b%vNku8PQA|rV+Z9sK+9D)s8f>L0O=*a#LY7k{CKL&j#hIl_G)ozpG-`^nXw`;l6iC@iZB#a<P>4#B*{Iqmwi>KxvQkX6Sk{(orADN!Gbko$jb^0Hg*HW7V54G^w$v=GYNW<SWHAv&i%~4vEm+XWiM9A`xwVR|5mq9N7SUMRC^nLeNg7gQMrOptQ(8-8)Qr}mv7-rzAl9Uf21>@F(i;g8Kx1QCLv0CGD=28O2$4~tDVj>n32hjxMH^9#w3Y*FYPL2JwJn6URJN^IA!u!+kjiRhvJlOxs%=3tS)whKZ9taBt+gUF%OcxSvn7JH7__EkYGQ(#jjKybG?bGYP-|mrQZ;5}8yc8XWf-Eh8xoC*wV_sHYMX0Q1hCs_Hndqb)KXJOW|L)BvR2ev4VKB6iki)-4Pw-rYao;xMj@4{O4>^%twzDBnrjh^WT=d*R8=O{#<n$SMIuchvaK0aw1%-wXr{C_nqyl@mSL1=DyZ8Pg2vTBtwaSwG#hF(nl_@eYN296RRyXsqfte+v9_#Q*3dIlwra&Orlp#(m6-`>Hla-=7TX%OHkK5`u_B@+nOhX2QK>dIHqosUHj_p)P)lv7)W#?j*-e^?X$1utO{g}~+ZmX)TUBf;YibtJYzmWN+i0^)QfUpXCWO@%jT<E;vkGPcB?=8#D>0;OrfjClF}01Ysg-2JuuUdYL6N4Y)f$X#8l<X?pxT*@qKsQ)t)-fxrW64UnVV9g+ZIf-HH%rM$Vx3CZM98mEi`7WV%jTc4GpaUM3^fi$gOJHwwbD%Lt!;y)}poyqK#PAh_<bZR8}>O2GLs^S~kY2!D@=hvr9FmPzf6=0<|_QnJO(su^U+0D_Gfz+hVXQYS^h{whBrn)ELqfOg7PJn{7i=R=}-TDA_DYR>rC-jiV+R8aA0pjg3f#D^azO(kW7!N@&81MxxSf29cVPN;554GFr4oj24Kov7<)R%VsH2u_BEclW1jXOEplcwiT?UTOhVkvbK!IHBoJ1HKNuvO-5~PrW%;7O_?leD9o&Ei!{q>(%WNJsu?B**rMBFrfpcEHq=EnL{Qb0vYC~bp;=nCA}qF631*-uYHZbp%GH^*tjf~G0#OuHY|R=r8Bs{Uti=T+YTAvcNtH+oC6OvkX#&x-5vrM$n3gLmVL>8LlxW7=ZH-#dGZn1WYg)w0)+K8NnAn>`Y8xoRw#99$1!mbnMP+JiNw(59s#6$Mu~~(y6&9kcjTBWgNuZ!Kvk|lwtd`WxMnqPUf?Ej`n<bNMTNa7}lSXExF)2VxCK6G#jfHH~Qb`e1B?T>ILey;)G{&-OFp`LgGN{p5+AXoI1r;(PHL55}NJ+JdEtHC}8qjMd+9=hrsMWEoZKGP*DGX{bm2DX-TB)?#6|iWe+ewpT)-;-sO@nJ1*((`Hqh=E}lWN9@vRN%+pf=dn#)?WcMrPQlF+@gXq_ILK&}>#VtcGZomeVY$TM1>AtczI4&7>yHTSbd%lWT2^MYNJy)NQdfrm>o7F*UOq(^#!&n6}i+i4v0=6_af<NKCaEnk_{Zh}tzw(_>0%ieOobDQ4QqY^5yQ88&R8nTWGBCYi00nieVzN?6&giz6YL!CMx#Oi?Lhtyo0E6`GqCnXr_lWPvOSXvQiE%##{68xqWr%QT|Ym5R(1Y?d~xC8ilOL8_6at(#f3inAzStl6MpwxdxJftxmIY_!RtHMYcUS!SA*Xs{D$3bR(i$*onkjJAbFnA(N5fn{viYbmnWMX8vo(X%sRQ&hGnWUZ9Up(Liwwk<})jilMFqOBH<sy5q17K>`dwHC!{4Pw$sv{*F;sG68rtZ1^c7L*kdlTfmYYS5V`TGCP(sM5-sEX`wN+KW>fksDHEL}Oz_lUrF#QByUFv~1YIixrk4jhfQiCA1XM+GQ1LHpQx$qg0m0#>CkrjA5FaNhY?*wr1Hitl2iiw3ZuDt7u}Hn`%o?)D$SDQnX^&+Y>6Ww#A}0w1u?>jgZzdTShffHl+-$Sf*jCZCf=Bm5q&(#UxadO3hh{#*$4YZB3*zC6csA8)BPeqghchS!PtMn<<PfCb6>+n`K6slO;`xmduTmOrcv<RLf}%EwV!k7F32y64thnXk~4Z(xS~7n$bz9qil&QQDv&r8AfX+%(P)zj4ZP%lA^OVv5Re^Z9qbTz}SqGBugPu)}d@hg=}m}$swAyHX&-oHm1Zy0HTs>Ga88*u%^`*N==l_j7?&~YR20UXw^}TYe{W_)|%T<B}B7LN*PSs4YpCTlVP&9f-7pOT4oJc*eeWHHEPt%#cH;SqioH#$VR26F|$(wu-H~+P*hAyVy$XWwx-dvRcsBm*w#(8sg#)sD-?)C+N(7-Rx-0}6x%Y&sJ02RjfTV))D~@Q%Bsf3wQOl(TOmQSWRkX_R?S#e!(@tPW-Ms6V%tepHrp&_D`hsxF)9jd6`7eMC7UQHkZnz-qLmR6NLbL4Z7EV2R1K+(sSu`?3Ra}nEr2byq^xaGSjK|Hm8}J0rk0WJtz0&=TNR6DmW{D!t&(DfOv-4~Q5q{5O|cCu#j9#dEn3-=QyFN)qefE&OG&jcwk5S~32g>TYAvmrY=pC0Mln&gsjO)QNwtk*YKe;_EE+_{Hri69m9|S!qh^v>no3C1W=WQ_O0A7(v2A98&8*pKQps#W853nTh_N$jY^1cKRid<QXvJe<F%uOmniaKeYcWAnQL-}GF>Rnl4I4FC5LQVt7O@tYr6UT=D9bXIOr~ip%!xH(ESpmil1ZZ}r6nn*q?w|oMkXUl%+zC5L`96DMU==8QD$QXGc?&`v9wKV7D_~x6iXJ=%B4(gwl>(UVn~{$l42lQ)S^;iO^FnX5@@K#Gc*L+Hk(qbVI{1jnTl*$(P=dik)Y9%Yev>n39T5~(W#lH){T<eCXGWjwT(uzHH})B(<(;V+Xj^+ux*XC8qoxmqS_6T)K#-+tOnN96>K7^#=}u$Y$dgn%&{V?8nCUk8%t3}$+jfSt+ORc)ro8^F|ei;EvOBVR%)%Htz@N^g3Uo|R9do#+Kr*Dq}tnKYPL2(sh~>3OKiy-Q#CS}P_P-RVzXqhmQ1qSQDnlcMYAFn(OT1F$kiCiWhP?H5~F0MQEEz*Ss6A=l1iq*X;`%;vQ29?A!Tez(P}ZRQB=^zY?fAoVUt5z+M1?Swvx!JSu0sKl4jPWY&Kvf)Mb@26t=Ztn6@;_Q)vZaMp>k>O3M~yvudj{n;By(7HSEqGYp!swn#NBN`};yjfPW3v}q)bjA2u28p2sERwS}(3Q?r38pcG63Tl$nMU;(;8(`ZZsMHu~VX;u76={fotd%90p$ycisY;5*lG2u#Fl5p~7NSiWY^E&|DPSp)NTHb)RT)ZFW<`@m6d9~ZqeMoTK+TeD%~FbFnMs-%lWi19A|z(T6^Nurtg1xWg_6>ml+qSqjHazNMMkztOdAxW!x@rAh*D((4U%NqmS`$bnuLs+EF>08m~EJ(sLaJhXxNiVMm2<*B%?}A7Gj{XZB0a2nkI>4gA}tA8%a&3$zsMzWg2CYXtpZ}8W5z}F-nNiD6pg~lSYz~(rYH9q(W$Bh%rn`ZIraeOw=VoD3K+LNeY&fLXnXglPF6lB(iG}i73?;l1fC238NbpW>m>xC?iBxNsN%AAs|VHWYAD#LMTa1BQdrqgqs$MjTW?PVA@Ix69kl)*<?#hQ%KomWDTg)%@Rqqk+p)RT4vZ8qgo-FnN=9tC^mwF1(~UBnQAQ2N;cC|BSxlBjT+H3){;t@SlHBACZ-s`h+|1MW~5SzDAJ{hG{ZzxV$fLC7EG}t8c9hABHB`Em=M}5+g4e&lQgDL4NQ$_t+179v8kF8HqvY?%El#@il(GVQ&d#VG!{)MnnJ|WY(Y^QT1{eLq_vq?rolA9ZHTs|rkb>)TE!AI773xHs%EW{G-RVzD_cQHjcrD##?+*!rl3m_hQ?(U#G2DdD^aUsX(F~N%E2{DVK$pJrrNO8u|=Yot!Q9nF=JZMVliuFRikYN)Qd{7wxw$VHd|V4M$*QUWVYEEvdF4wHHzCR#?a8%NtTsb3uMNdXtlP<2~{@LU@K%bq?<@Bs+%gZmf0g)C1Q=443;HhSc;-d2^A@<Y*i#0N;XSGs+ugKLYms3v@<C~S%s0MvNqaU(S+8Oq?!>_R<>q^6D778Lsku0AY|2+%GoVs8%1d{%+%R!Wj3;DD%mM%g0mzNO{J){iyBjEDYDHO5XlN#BPiQiTDCJNnvJtIXsczWFe)V*6j75KCd!nQ!6CC{8Ius%jH@Y0Wld3;MG~@#G@6peEg73E)RYtoMz&>YD$`1lvuhfQG{vnLvSv+~)NGcbw5CgDMp8;5HjN?%B!(45piHHik~T{=YBFkA34L|hNX1EvYAQ8JSgaaSjTB}wOKDZ66_vEGp=FSW%My%YWus}CLPaGuZK7<FM#O}ZOC}<-WeQl<EtF!>N+ioe7D_cmNsQAQ5mPe-M%dY#M9WedGHjNbM8=7rvS=hUjS#U*B(WiyqNOx5NhG0>HcV-XYe^`xNG4fX6r{xwjYgzcswj-9N@&Tlgv?^b`*1`CVzN?cNSDst5Rz%7AWKoPqJqI{jbNitQM8mrv8atjr42-xs3t<P43yJS1cnktGFF9TksDA+TOw3x4I4{FS|ZrlBS|$Fp*Cz|QlQ3RGNh8E+e#ZqNsPvtnHZqNTP8HYlqE5=Vq+6)8nG4(X)6_p7D<()Nhu=ANwz^TYeix$wI;z8M9q;xQI=RNSgcZ-lWnwYCQ2g4)|Dd_h?!Y6DXbWYl-rx6+KR@C0MV>#Mx`??DXR-gO_bXSXtZgXfkw)j70p)!(=jG2kZ3eTsH}|4goTMF#?WZm+S<&P%~DBdX*FP@MF|Tfkx^LHF$);j#8H4sriqg(K`pkVjg-i;QB4RcBG9x_Qf;EmOk*u3#1xuhCdrlyB*x4%NlgsWU}jKS5Xq=C!vLiSOp+liC9FWqlO-vFY%Ln0NwGFfn^J9?N@7bQnPRath@)t!q>2?vV+pBAHkFxV&}BB#Ya1FAELk*ZjMUhvQwl|-)=bk{Hr8SmY?6~>QDzjG6G4+wDjE$WB&jId8Us{QOHDyiW{fORK}IZD0S2U*V#vjWux5i%vTTxUNEB$Sl`=tS4A>-~*_ewkv}lthCZ#PVvRFzini>(2NR^oyDoTQ4m?p|isDyx7jWZfCpv7QeB23v7m6I%Nq|;?a(X4Du5u{*-VJN7ZLYo&gU6G?&F&U6E8X}<7X{4HFGR6`^DoQj|6e&t+rqPs=&@~!WY;37bl9~~uK+8$8WQ{YfyF`rJL@A3&NiY(M#L5^}i)gD!tdLAq8nCQH)wQ8$R?WWmG@43cSu|QLNd{>|WFVtTVid7tv9eL5X3W%@O;pG<lo67o#HBRTL`GU8QB+eIqLL`gl8g~i8Jk9Jf-IJnv?7gYM6D%?lSXB>6^m@KV^p*u38PICiDZqKhCpQkXau8bStN=Pnh8-R&17k&BFv?YSw#gEwFs*awQQJ@1O!Sj$|TBBiJ}T9)XgF(ipu5FO=dE~5=feCCQvg}t2G-$v*&bMEW*l6Otwu)B8fJc@xlgZp%yGkS!_^Llob^-CJQE!W~E6bN-Y+KSWS~HH8Mt#nWl+Ff`Vm>MlA|d!$^S0jFgeH3Mf*O02aiXM#W_)vKZLLl_8Z9WTQ#4Z3P&q7)T&OL6n&kg(y&JV;e$C7#iB43G=x6b?>gcpr)}*OJrt}m8B_dV^EluhEoz{ZKw!}X(_8x($Y;yC1@;cS*M$DQdw=0CQ!ZZMY61jm}?z;_p$l!4~W`=QreBGl{D5iWo+0;W>!^N%-dEml{J(LCM#M@uu)RdnF!G>i!_k3V<uIk#8k4Rv|AJFj;#pg)h#)71(IbL%4T3CF79j@Lg#I}oZ@QQs#3EApf;hfs%EXWEp1|(4P_NJ&8rF-TCm!-DyC^06|7LTr7fabw6-a>VYHF5q^+%3F%v5`tjvg}!iLR;)LNq(HCauIWt$eJ#%oqg(qJ`4O9`thM9U(8mTc9Qu%elSrh#i3Q!TM#Y?{fenQ4~FGaDtPtrV6kWNB?1Otfriu~lSB*3fKiqgt7)vt?yA6|kYT7&R5NB-Gl2Wj4}Q+BO?3mX>907R0rwYb~P`TP)d<+Y%~8NX=N8ZDv%{CegL1*tXcIm13%8VI`X(EmE+PG_zu}NhDS**;{5z!e-ePYhchxsFiHfGD$N<Nl^)#6K254_Wjfz)z_~6dkBcYNH7JGI3U_sYilJ-ZD`a&n94HCTGo{cDIc%Sc+pd9Od`ulDP@p}Fj+PxRGM$ca)g+(DM@QGEO9fFB^Gx$D2O#M1}&u0K_(*s0}Yd7V_4RTl-W!x1hS2k(2|%fjb_DRq->hnTP<muYbL0anr#-9OpIp5n@m};1^4yWu#;HS%|>dGGi^$3HnJ$&VvVJWQ6!og%UX<~X-imBHK}Z+Y-zBgTWC<)*x6=&US35?lTw(_DYc}mOpK<Q)GvDFO{sij>nho7Y-1~FR>;~dkXp-VEo5zyX3E88mKA2nvaxEFgIg@9GZxBKk*!G?kxh!W*3Bu6Ax&kfG#bX1XicS6u`Lr?ErcvtD`c&SVzouBMP;Zhvjq~^vNkEBYYc*IZ8l()f-H$KSh1wFtYIt*H8#{{QyWueX&W_c(gibWnF?!cq^lDtqOgsMwi;P%rL7xlHERGXDlur()+1X<GAM0AR<$OhV%pkPw3aaz%PDN4+EF&yV##HTT8!AD+L$)6QA$Ll)NPpCR$!9bSjjdN%2tvz#jI_%NZDjDs{<`%Hfb6JO}0wQZ7j<ns##*zQ9%UD6w6jBt2SFRS(wuzW{r_4p&}}#nWZe2(-NyND=gNun=4HuwKW?tv9YUWG^%XOHEdRGm5f%{4MDN3Hp5Apt+feZSdzhPnP!!dY}&RGnntpw*rL?MEv*){5*uS#vuu{6(!ye<)s(hVYPFTIp_5Rv8p~r%np9z;+Y3>)D%33-Mm20POfs>y$rROXMX1_=mMvpVF{P}HDPtODEktZl8X}e|s<w$TT7qF=SS$j~n_8hZNts(VY*d0+l5Gl-C9F!(jcPMCixpzoskX^%YRxGq*epr0W=&FB!$jDtEW(6^ij9G6HVVm_OARJOwU~`lWm1V{kdqTrB&5`m#x%{1L|GQmTN;e36BSvOwo+=DWr>KYn=KPfm}->Rw8dz$W{qmoHK^5$$+C+k*-T=Rkd~~piZt04WZJV>iA_RG*nrAZl{BWv+GdoREu_f>SkY(<Y_l4cQ5MA(mQl9YpwvnfC88-a3mB_p)?{r-TTxq4YZ@wOGz!VF7SwA-vdsmuSs^j0wnS<zrlF>qOEhe2L9w*hY_nNwE4!^)6J)bnQ*4;4OfhDaAd_m7Xl07cqf*0FZLN!IDkN)W#f`P2MVU0nrlllhkx5wEVnZPnshd%ZiAKathSi&8C7LZ;S{TfUlM8DTQr4pi&6=}B7Gx}}h-+o7g)<dvYO^v1ZEY)7mV{$rYK)A6%?-6}u!3tAm8urXRwkuwlPNZowgeQ?T9a9mCev$WHc*L`Mkp(7El8zk+a{#Z3t?o^*qKmPBokX|vc;?<DXF%smRW3yibabQvT2e`i)huOQK;KZ3WEq`sU&G^EwaUxid$t_nF`HgGZwbOSvEFRlG+uil8sXu6l-SL1Qyt<W+t?$DX>wrQez9)>ajvJwG|3l7O<%(wUpR3l-6w7X2z2wWYi5)OH(rzWV9tL(VA5$g%TyE+i27#7>Ly-nGva?V9?7p7}TM$7D<VdWoA<fStbUyS&bR7mRTZZqO?g$8i@+eI@2V`VM7`eW@#xACTSEgVrdeTnoW}lk)gE8n=LAY6G>W#wr12+fkuHUNRo}2j71SjW~mXdjgpxplMI-&Wg|(G8cZ0|EEuC=Qkba9Xl9KDl?pZ%R9YCy2pN|vl$$A&1St{&Nn+Rr5h9voW}1PNgCiP~V^qs+8J5CkV^}mrNLejL+AAn*V`FI5>T@-kD{N}#O^s}oAf{z%YRYWUB9jWpjUtj%BSLLvXp*(1OIodATU!ybHbBH!#x-KGwI;DvDK$t~G+8#)nVDNPV4y?_t%Yrhwwnf}Fj1LnZK~GAVMa@BtqWAj!dR9%@8>%T)TT`h8fj=qR+}_PwYF+44Ox+GO<OXF7?G=Hsx@OMtfNG;X40EjtY|f4*_WKvR!r6+Es|nFQf-qr&g(!FX)%i$kyx^&BN($&CX}>QiyDJ+=uk~#SqiAyQKo2{GEmyh1eB9vqKV~p#0Eu@(X0tchj$4oX|y#ZBAApml@mirMT;5>VuY&EV<n?e1+5yRP*P}%M$tlTlGdYQj8;UEBASxK4Mpy)$VQsQEg;D-n!MFq4P@5AEQ@c$-q%;#XxnoESg6LzXf~!93pOZd__fN-rZ(A{sfA!^Erv0u4Yl!dW`=1)ODZf?ib%FiWN4(y*ozugu>)<DHjS!F3`sWD4XkaV)uUyRtd*)HB-WcU$|-@CR8fTs7RgFYl8Z&MXtbLerprlKnq)N#WNR}Ol$i{&%Gj~7wl#{{#<tRHQMN$U1x0Aujjf_ITGKYh(MFmS6q{JdD3q0&Oxhz-CM=l~8*iq!z1C)uEQ(bHlVf6{g)O66G*eBYX3Hj;q*Fynf}=@Mg3?(^VUnf@SX43uX=oO)s-|iURLUzDW>Yps)TXQ5*E%H@$wjC(jYh>rLuSS_){T;+*x8f?l8qG<W=dEyjomet`tGOBE2a#hnrcYMkwVMYXt-U;$5lkLXv#_uvdN^<(IqrmX(CBwER<5&49Yd5M#iMJVItVcELe(&wq$M2nuz6da^#)u)x5J4ShDWdd6mnzX(1V;r8X-fNMcE(q+1#=ZARFr^((CF-u5&i45mg3_q)tNB||AD8H9$$f~1mQq@vSpwl?|QyRFhSHWjm0^S!q55p1t)bSO|rBF(>S-D<2>+JdrKR#(hTqU=w&SDM=Uo@E*K%+0=9fXY_eVeD;3GcB=VV_?-*#Vng!Rcx%xlV3YJDYX*7'
    b'tZ8ke4J;DIbm-Jp%vBQEn52@X%|Rn8V^W&4W>y6;R546i!&Yoipk*6K#TykBsg@$v#<8tyM#jZzOEVE|WY(=Fi)@>1MieV!RvS}n)WA^ND{Ny>GS*33Y#T{zQC767t&y-2w$WLdn{7!Mwx$md)N^Z*w&to!Nw!LqGbWo&Bu%K+EeaONwNo{whBXzSvTRgsBU%WtV38?EGT7L)vkkQrpjs<?yHL%nmTeS}lVp=tl&!HuDYm0l3~L(LwWzJN7}&L`B8u8Iing(uhAV7V6rh&<u-!3&%9W!{Ga@PyDvWGJ5v-O=NoH(f$*^V#NLn?J8Hq4aQBhddEJYZti(c-<xvg}}D&H3?6*jXPVkl*nvl<kXYGm3XwXp6xZxOp|GPcSjhNQ@1jEthGu^?<ll-L#<FpE){L<%vetU-#XWNjqES}Pj}iBYJu(y_8(n*>&c0MVwBD=ILtt7Hg`VU<Cs+iFtU#1hGxG^Mnf#!Dg=D^kfOmd#4DX(VZ4nTlblwrrzA8K|&pMx$ia8)Bp)(W*>T0ZlAqHKT2qme{t@8quv48)F+*n<iwnBxu<Tr3RBJsG>Erq|pr&(=t&}sL`2VB8jHN5=4^`sx&nl6dHu7F;Z$|1xc#OsWztExlL?hTWZEBwo7az#Eptnwo<liHLBXC!LT;bk{e57El^UjT9m_MTN>JAR5MK!$Rb6Mg_0yFp{T`1GfbG7M3mIbXktrjZD};f+D(gKOl?9lDHOsiSlK8vp|y&lGYW_?trbQpHH5~QQ50iQQI)h-)ohbwY?P~5HrA~avl$~%6$3T^wi8;(t+8riyzLSev9{5wi%<nojB81@jKYfq8%D7dU@b<pNU@})Pdj9qXtq;ZT8ciqsMwh@!L|fOisfy{D5kzHsfNWg!9>D^ixmw;ic#~oLX%8_6v!rqD`t|6)LW-4`#4D?YEx_gZ7M5$XVvbn4`Y1yvpsxp-U_0tN~r|0HquOdT{ivq&n$hrQpy=NtSG31P!(CKw$@3ARS{}7kkczAqefVPv5AOc**2T5b=0F{EZL1>W|)ZEMA({5WoE)rCW;afw4#a%B?UGrVz$+=!kZP5rK}Syw6-9dR%=#7Le$cmB(e}AM#?KIMnzQ?w#o#F4N;=TnJmvEa@f4K-QC%!p(R?26k3Z|*?R4_cXWi-Ly;K>CqOzKtvLl9mC2GSf{6hFgG)-J##&8N1e?9i>z8|Ulu>MG(N&EaF^wByG?|eaOBmSHn;9V5lMrUs#cNbnwlz~w*d?&on#pZNZ564uR;pzTre<jv)Y-P9D{Mujq!@^8r=8V@mc?duSjU#>A>{1oojw)p5-4SzZnV@2!B^r+s6;%<muU*N*;Q=<mGeSZV`&n+)gqm$Y>v9;%M|S?s`G8QovJDBB(BKq74sI?x*=ZZtG^oM_a)jU{Bk=+)mO}=<}LT6^YiasW^yYPvPS!6^=~w6_=23sZ9(pftqrBOH)ctesUl1UkjBJ@Hj%<?$9D$I`v7&b8U3M~sy1h+`mvrS+Khf#?d6QxnB5yUmK%3)@Ko8T8AVprCdq88VQiO}<{JTEvkWsNP?Bb|-Q!Qk;|!Go=jXda-MDM;w(`Z9QMSg<uQ^T7c{3|EY6XfdqBaw1RoOdHS7AFf?d{gQW>L1SvpkKt?Mqh!wUtvL@U(ztNeL8^Jzz?z%+;9QbGA}jSBo7THtEp$VqR(<X-RdG+N#)9_agHpeAi_!ceWp{CFWZ`*!7YV5=DSa5FE3?fyCDLlCnhy<mG_*Y}DIcah@i0-+Qs;g&I`Nedg<Lk?)*5of(}6RCH%pDb_h<ZM=^qv&{wCi|)P0x>vf3%_FR5iw;I|>u%>fwjSB#vr&B1`HO9$^SGy3Zs@CEuIr7J**i;jR>-?6YBq;&nO4ZW$yU)@5?#9@?8emIz<CVOurajFnv|-oA*6|cpp~kuB(Y?ZOH@r@S!6OzfdBc53du5>%^JFq-~%kL00aO3(1Q<@p78nu-n*T*alPvWho>F6^*-BI!@XOBWUrv{_rCUBvzAKw#V+#un_J#o-rruMzJ1y^vA(-?XKa0jbgI#<vrQ;eM@Pqv9>Cpb3Z-q=2S>f`ee8EId_t|V&80@$me}WQhkNXFUq;_^b~W}5FSn(AHRx#Tw5m4M_m=y<>YqVwP7CbN^F+{!TWVHDrJGa*><p-HW1)JsNc(SSO3-fKAQeu404Nj<0CWui0=+$S=mdo?tqo&iC{2OgfB*mrssI;Zpfm$Y000y_ZjHCO@3FnE;5@dfQMd=8=h*K}zWce$x#+uS0*a*o6+V`XWQ*1$r0WF@nd|SnZ!Z7<02=xRs+kQ@MFPCo01^_Ql-K~!q=2dcLX-hU>;QY&pdUa!gP;Ha=m7K&ZO{M)fDW1hK9y!{1pr$D&5!^+nn6?m8Z-q0fB>K(Pyh;bq3rIh04Qhx4Fv!I0004d?hb$e000NwZh!y)0aO40P*4D%0Fa;n0)P|}00C4000001)`?fwy!(g9prsqJ(C-r{D#q0o#ioyRrYo-RdYlQW3IO?x(`?8SHH@~{&25SWY*NEiwrD1>q^gA#O4~<mFSl`qwMDk>chzVQ3WA{&pa1|qja02|lF(~f$yU|?XxM200IHx6gkuIRw3^UR6j4{!Q0<jd(*%He(O$GPdLBoh0+b$xg%*)yA+uX8sZ&irHmz#~5=NqBY|&^GESo?8005u~wt!UvfC>}}P}!&iYguBH0)l`56aWAK0000000000k)YK8000000%QiD0;m8;0000003-r{000003IJ6A0U#Ez6aZ9=%8PB27S^H^EsRu1loDE_AtFO;Hq9CmQ$WxpHVssYwwM)K05cka5CoC{BwE!&O4R@qP$(5ePyhg^%wnn)5KsUOvV{dIsE`V4Kmv*agxf#?txy50U{y2?TWWv+#K;OZ+G$ftYg;VaL`d0<Wfdg=g;5C*R2l#@00N4(G^$Vl015yCf`tH}3JL(s(_yNpEe%qsAd_rsNfR4I3W!ob3ATj*C;>#+8WaX>RaD7<s-*xBlmJOVv<Wnjf+8w@sevYmB@$|y00}gO5g|aygr2D-6a;}lCZwTB5r_aPYEcp@coZ5k5>r?yG#TfazOdTFWI+)DB8*7F#(7xRXj2r(O3dMDv(6XhSNPw~m&;1oV=wDnnYC;DYxrwb<YpM8lEthVF>MMOP&JCdTLvh#v8!yD+BTGE${S`BjB04i8$uCLR>ZNEhO}!;Ep$0(sMxl$ZM7Dy7}_l~YGS0)&6KfV#A4sVt+wS<nVUs5AtGgyQKHQZn5$&kipJX%#b#b|%_*!{rVLWW8qBpM8XHi|g_x#HYh!9PDXo)6v}z}279OxRkx7i3sVv#;3>b+a0U~#s0y`H;Z0<TL$ps>W0c6u9vq|!r&<F}b3?Iavb<x7#u6$)+9z#Dil#6JZjZslSYnI?dNZ8pD#*wNjt>w1cj7^=cwFV4HExkFi2#_XZAfk{v&#TD-ey!giSheqNMJB4<P16vF($O*%zg4%plq9|sAO(yG14MdZMR?5@gOY50d!VvHbFCzYm`F}YK<c!fwn7U6vOj&dR{eAq5=DU)5(m`~Mu2y*+Ns}Td)nUrU5=~oj8bD8TFdUcxT9NJzU|Y>AFWQsS7jAe%9oh~uvXh<B$2aqvrv05&n&B3W#%Wiywhi7yLq7LvSdk`#@kF{d#je47z+_tv}_up+ZNRknM7=}LQ7(ZjWWeGG0tewVWko@lwnIOsAwSBCM#BpYcpv!ioVs%O4=uCRof|JbQ$v4ZRM7gnW=_aZA@+Q!N|p;Oh^}VbW*agmdukWyRPVBwC)8qZic2abUJRf+nCelLc@LE-Dd0vK+uFZgzG36g*7(cmqRMc6w1sgsfyIb-(x+q$l6(1Lbg)aqgc_k6w_{&-I2B<By3v|sL&HMCA4a6s)K0S!Bra@RYaRnKWwhX!nTX^BJ2&D2(Y4=qObG)=6%+d%ztSDRGwP`F_VZwR0SkH{IJqPR4Of_<MMpbr#Dz5BM=mX!Js`${L2hvf-)#?Y5tvOowv!sHGSpxts3LILp#xgcK<n`&DnxxQk$o4B8IbrY83!?ex^X`(xpRVTF!}$V9uE{0B17A1_&QK!e@Q&c|*%E%S+YmJ?lJdXtE|6NQjCGEL>!(0j-19Y1w+WJLP9Wi7wLRvU%^!K1~_8dK|Rcd3D{EfOhN10G-`)*@UiYkK_ZzvG04l`JFroN{7EL$Sf3wHj%VO6Xq5p5;yYlp%mdr)}gN(nLQHyS40=5@UIK;x658tO&O@#G}My=P44|#`1;&v(Ndv1iqGBWt|rYCq!PFCxvZ558a68CGc)*aUF^(~7Apk>0xE}g`=hQMpKJQ<^nOJ$n_9&bZM85}knx0-&T}LUAp=a3Q4|$NK35(2-x7JoK25BY6s$_gZLt-DZ5vt>ySVpvs0#%_1d>XGZl^Oto4s@y{!(mN4??98iY!Jlhs@AM2DT;o+)*Vu%)<!8ZuO5*a+K`G-L=rd69Xb7Mns5(EQMyo=Y<Ypy3DqdBxcGwI;Ck9np-H2eU95an<7PM+sn$aV{ZwIyKmK3E%-j3`?rmuOhuGZU%hr(i%3$<Yuh>xpFH;Uip^g&(I%AwM4M_>k+#O#(NUtK8ycw8TG5XtB;1ExY|6}**j7y{*tLy`U7e)7$aWUY%Ek(2bRA)jmS%hJH?Z26{%x>yXTG|zv&hX@QL$N+0<|`*+1<I4+h@s+jaxNoluUaLy}u{RdmB*`V>%tq&ZXBS=UGXyfEt^y+CYcYFDno@hpan8`gzpJ7wbNc8MZ)?WF$L43Ni!~k%9B;qlu}#7v@TU?uC<yMo%w#w`8`X0dkm+w9$yg7C}jqYBSBkle?NWja3-1q!^G4`?t>2IshJ)g{0ZQb5kXjLmu5_7^yPREd*_8C7Wp5MZCGJTA@ldjX|~ZZc|~B!)sWeDX~%+6|IW2MOEv4WY%Lnd&>akL}xKb5p-Kx^IF##ug`Q|?C8~tWLDX%vr)AJTEj_<re!x;jNJ&0WR}$Xb)!?-kz^J_B9OYu)>ULgQDIVN2b-E8MG<X;3WQP>>00-9+jovx8;MS9ZNH>!<*OSeji@zAY|XM1sT)zY(IyLQV`Qk6x4${$+X~whHWUp*R@5CRa;DoW1fQJdW!<ZJYAx?~HBb8L{!woc4JJ{vwiGI43fo~@HleX!)|}O?SLPj?RkAiFi(49$Z>t>^%PVUvmewtT)J3tYM$}an(uUe>^H*lcs~X*<8i)<9Z8I9lwkWoeqgiH4B&%3ZoSep^QHaS_ji}UPMm0sT5v-Qkkz}H@mZ>u`4GfHtCRV9rsg<My*Jl5YJ2$`0O^Yn`vaFWYLJCO*08kbS4evyz9A)J+VCL?P0g^cQ%i2xqb0J0%DVi~YeM08a52^v^7M7Nf8%Z+(o8Ug-q6Z=@gChtrfSqI3E})pbw=drvX8lDSGP>PiSW-h&wrzdpb(+3TzR!8ys+`5ti&+#A1w>XQ<BkokfXjU;O_X_LyVcEk*B)MTcyCzcLeG=Iy|&v)@<k*>5c<wwWJM15v3ZUYOtz)0Yi&$ZRJ6^4RBF+z75KRuUK$J(rW7l>6^OHHj^JZG?>*i`_Id7UeawfRbHnRS(NagrDvKbE8&S5o*2x;hM%JK*3Aa$X*nNpSAeO?Oe4b{>e|Olk=m?UPzSk;NpBm$93d3uZ=W^xC&fD&4)|uo2^IadE-3|7^_pbW9<b}*U)H7OpN^;_1e6Zwlz~xMz#sbRH7NuyPB<x9IuMc#)C;9iOziW{`*2LBd*{7bT`K0}t!gF=T)z{x$C#5Vaz_QrVOv)w#Tl4Oqt<UT7$$=A$SQ}?%20}`nU@C$tD%{!JXw1-Bg9h74Q9}r*)Fgr$YGh=PiIW0sU`ZhkEzR9YYEe!z&aWN@S<^NqksZC8;vYSBiXw_Nq4MfRZ^-#8XOnqnR4K@Pk8P@GsIf^qsBA#<i>Vtz`9kF-eeM!VbC<sBd96~GKU_A7pizXeLYju5s|}+X(PLGJwUnzHV!^fou~Jl2TGCV-35yj(Z3R?XDlq~(LYmbe9yCTH8K_S#^P^~05jpHtL1{#6w!rIJP?DtEd#>92W(bWW*o#R@O|LjcS{bk`)D1>uWTr@3RVE<Xwa=S%kj8Rw$;nyJ1`$kJLXnnri`^G!ylmL8wpO(^dXR=VGm&9q+wPNONY+tNQ50Di?@NV|GEtK11#}WaGP_SVVeWHVQZ->SRaVA}FiTr0u*9nx-!WO*t6^1kL$s-|8Gml5<s&I7jLfC9RKsof==}YEnsD!6(E{C}v_F#6U1#3?>$TmzX~u5;Z2jZ!q^ML86uz+D>KZ$rGcu;D#=~>t?#}i14E9Qb&l#(WpL(usd0U$^V>4(b$}MP$4JgW4jK+NQgF1d}hWyj+F9i}ZL0{V?SZS$|n|r?>li_~1wzw39NfrnSaL`DMk&26^PH%~+dCm$di5LoKV~<{*YUZe@`Ce^#1&Fpbu5Gz&zV4276^PMBl9OV_G-}CWv8@(~rp%3vi9*J-Y|4xjNfqi*f~nM&b)zDXFqGDn{PD?x`o638c9U{DxkNGrNiVORH;8G`o#wr=u->8L;1=HVeC|BklTMvs;*Cfb59`yu+G@1*D&yCDcimW=Atgja5*3tSO6ErIoekP{ZuPkI;YCqV5v3wpY-qzMjHLWsrhtkh7C~S=U}B^@a{1Q^XdJ;LZdM$WVbai9QpFfFQM}868VonCzHL!jP4{xb>BU7ZoL0t2v0xocsCCD1HyuvhD6+E}4zaB?^Vg>V-S^ygg=mP~9iL)?IDpGT%$$cXiwBad#~J2);MlQ4wZJ{TIkxRGwtKQsiQMmqq!41p2*|<hq`~q+v}dLFuDQ1`M4Dl+P^yY0EhKt@eB4Q>h%E0eo&d%wii)po0JjQiRP~<IYKh;BH$M9PY^Pg14L04=wCG^A7rn={?zeYp^6@CeQG;lNmt@gCzMnm=`usf#!98eJtT@$Ob%81<MFoM)oRo~oTFZqx-R`emmFQ}AQf0<-qU#$-srBUKdcbx3Oq@MR#D21oWLPW|fGHxygEzY4ps}epwY2YW#U7KWW-At!B40$p+OKv@TU38OJ-T4EmO%BD%WJie?wR7=A}E1h5=9Lt`smF4(|CL9OvU-G7%yGA2ySUJ1_89}0mZ`3G0B*W&)RU9@k^MqIZj$?dctpMVS6*&HTIfcZYRAOpPG=UUK=@eZcH4;b;49^Evr=p7Sb3fDFoK*MK5Oin|q$U;irkbW<ET)N_R|w=JAWxn33yC=Z!nZpCDorvyjg0qWJY{Wr^WUFl%MD>UQiKSPP%Mp5i{&xYnMtU%2Owwoj?nhrYf}>J~BE>}QWtTUm_M5U;zj?%8@L{6FXU-S2(ofx~(0q0%ARO1WhbN6UTL3^GmD9!Pl!JKF>XB$su>=+Wm8T}Z^Oi<?huqN3;9xjiwn<8oE77N9jLXp2Y{IAKj#=Psk8^=`I&joLPKm7NcJm(J^K{dYDL+JRWqY^>FXuuy#F`5s-va>sVAwBBymF|naOv8lRs&2pIDTkF>%*(o-(Y4E_1lxvK8-ir3Sm+JX@V}`4kG@#V-2AL&dooKS94fkBU_qt6oiW4WByQ}AvjW^x5TN1<WE{1@OnwVx%63a<*y1L{~;+@-_Em4A57?2hf0-&&h$a#`XW_p6#Wp}A`dn~gy)?cmWg&R<n2iIuXDeG9Zm13+4Rtf^qiPl{g9l_PSFccRhK$VuIG$@w}-G#MnmLe%OvWyUt+7V<WDQEV=$ro8UCS^+d6f|NpnPiGWZm<cR8*QUT)-h<UV`8b4AD<TC<&xV;rK*wguFl=sG|QIY`O<s3yPaIIlAxg{G7z}!FfL21s|P01K(lR)up1Uj&2tv0%+QuZjZwL4n?-A4tXR>@Zf)0HZABDn#kB^;(OX7JBBHZ0l}4;uiX^ol7Br^SC8V*fs4a@d+BU4sS~i1gQHZQ<qfw1*41O>!DuORsm=eoywnC&U3M^VNtwpQLmbtjx&fB7G^K=C&bdV8k_K;FZ%9Ao^+Zz=hb$3&glV>Y}YHC!*1kEuJl2sJgF{}zU$to;Z2#Bd8099)hwvA(IjZwb;pL@@=FG_rmzUnu=b(%DEI@YDLqE-tcJe}D!Z|1~JYOyI*Rg8N5YT(F9kdIP`B7%lIfxfemM?jX+oFKU}APh1QYVyx^x2Dlihr4b0oTwuueG#lzGFH{eMI63b_Sc-)lPQ@saw4u@owd^%M)!6UgGTe7KKAs(mpAa|-MW%ek()8QwQ{19VzIR=Q#V0d3drfXwYhWNxY2n-3f->l(3I3_h@)d{nR~5wowlQ&+ShM(xpvD2F_gKvw_6CR0;s26`<m{;wUvh1!qctm73fwVtPz9q*lM%uE8f{&+F}l}w5+HqfWW$#h#MtT#;(dI>s$=7{9i8&Cc;*VD8-<Pi)|X)Gg~UyKaalfr@B|zyH>`mErlgWR3V;N7|9OPXc)pqEKpY~^SFwe+of!TjjH9f&0osADmR$gcX1{K6hvD^d0Un%6h#`Y5H+$KkTBaH6vBur6p->t?iFiGX2UVHv9wzat7?YGt)W{*Y&C_qcS<UaY-HO;F7B~wM#i%(MyQJ!ENpEuvAJ}vR9luLv22k>*_%<YTVm0sMNy*|+Q!;8D6E#Kj7G7xh{IN_Q)8xQTPtd2ZiAw+vW}Z5zb{@_X};Thjg)ffLEd(Gpp`LLsy0oU1eFkLn&Bn1*UqsLQIcka+BN2@r544mUr!Ro3Ou&?SBo{VtKHOEHa1A8wl>j9*=Qw>w(BGn(a5TDxnkB&E#+QY<*S<Wa@ftOu~;iG_H6gZ7_C`sRj``G_X}c|WLIikw)0EZZd%@#o@(^QjA{|&Iu(uOw_6V_jm4W$m9|hfmfbQ&t(A&33ayP%wu;+D7Ah##HdfSaEv;y_4T@I6TS7KUY?9el%GfQHY*TH88i4qYo5<U&r88!2lHA(mWW=CF7SdKLVzw!@F<FW<g=%I|nzGWED9lh*R!eBxR8noRV$^N61u3&u8iv(O)E0u8i%hmH11+Ou+6u87XtuGfqf}Nl#;qESSi!0+ZALMyYDG3|*w`A?tt(<%4T82dR#s}oHfaW+rrNVcBD8A}woPh{Xxg@~Q|E<HRg;QP1%XO)bwz-7z0{*2Q55^E#8G3`6^jsTS9dluY=gUuefL+?zNwAVw(Db}(kjv@R!GtnfUv9~cv?<mlOPkB-Bgo#s)|a+k~Y&dwtc$kw5e-*#s@{syx7`}x32AsiK7~(ZDU?-ytkU2F1)f{YNPChdTVWHZB}7yB-W~Jw5wrxtE(FcSwWt{g>|=EdE<#?Y@1};MkV>(D%B)gXxkzyYBmqwF4Z4u`#Uc%rpi0#YtF{mUQBM8LwB5}9$RV@4M44HVWg(aqiV)TqcvxfF70{SI%82xP{jsUiaO}A-f_N7zp%ugA<0Jk1y(sSd^z8DPKVs4Zc%o^utbs~q!uz|@#}F;fpP4+LhTDi?WQ0jH=888++MD_VULYKLFbbefhljXqrPxpZ9%aon{7eU?%=O8p}UPCnK^+l^9fMQIif77Q3W3-1E#~tu=3k#H6+_s0x^+F&zvC?kn3jDiWzEB)}GCTsRe*2<hIa))&XTKlR1>3NSI39Zl7~!e9{XPk`gwPD-xcaw(D(m%jCZH+=$*?X2ydjovDY@mMh+KayIF*m{D0xviFXR>u#AzVbPnW%|@mbvr(0sD;6M?lEH*v3=K;n$cS~?#n%{BD<XN`Y;QNK<<%sjEz60vv0Ak}^~L5!(QJm&vI;XR8s2ks+pNcv&3Vq)tx?^v))hW>=|-ejqDq>ZVSKkyU!5Dv&D+zkW`<88G(+`0s9tP_V#p&FMXrYx8=UNkZ_aMkChpknWc;>vQnp^$<Xa(ZzdN&0yqkTq_Xn#GrDoNQnA<jr{8r>-!z%teYrlHzNeg#4iWQbrk74Edd%*lkA(VxNtqV&~l~OFKw%)qecTu-B%I@H!QX?i~6S}#r{I$~3k1i0Rv9a#z#F4aU+ObTwEuyqkn^I{FiVIAt^48>)jcPW=*s-b&p=vb_>$s+sW?I=1Oc}9RDB3E~Z6=D-Ew(8$5Q4=Ppi0^)6@?1HOxsq?M%uDPivS|X57xr$vSU4$yLoQdTkKor+T}8`A+%QfR{UG*#W@I(P*BKJ=45TJAabyTnkqJm^IGhRgrvEVH$Cp&VzTbtH9{t3CP6?@@<7SvN`i;(*yge*PsLxadx|0oHZg4_XxiGQ#QV-t^Cr{x$6^~LX4Z<)ZH=O>7PX2uoY&4$MAMssQ{8hwO(hEI9>*HgDhD-CTWi$lA_`;8F4w;G;`-9^={796#HFQVnuBE<Y6nJ_D6DNsSv8{CHl`TXEvXApjjYJUg7c*tG}Te6-!C??t$C8fByG!Eff<I9j&#myq4NS%MG>^~IV;LDdtpIi?&3($nPWHI`R)tnWiDHWuq=gCem^~2gH0t$Y-+_=B-B?frHdDucD9S$b5^viiEJZiMQX&9SjNy5jiR=s$~9#Mme^{|v0GxPEu~uxr8X6`S%})Upw(DvYzoF!!nSOn)v%*6t2WPL4bY}LQg#Nxu{I{kwk@i~8!Hu=s{o;jW>F2Qmc?u>iEM=T6Sc8JYTGq1qZ(K-OxasyZ9`Dh1r1v^R@kEpSZ%3BqbLnb+Z$r76}C3p2yLp1P@?lGc8<q;yJW4SVm7TBw!x^>+hUtj&h00B@!_&m^DAO@wwIr`FK2bxDek5*TO0kiLR(YW*V~gmKg*zL1HDs7cIl{Xk~Y3`nV{*oWxrX%^8>xrr8X-psTiw`wLI{ZtWqaX^W|0Gp;|evWA<rXzhBd3N0Ki%T(K!j1z^I~`I9m8!MC$){Y=`MQkyh~SaJ|jLJI*wvYq%f^5*Qq1ie5@OM6TtS|qEQtYZ}nwxmR84Y9BI)yUBr{attOc}-d6uyui36|$aBvbObK&whH*DXeK<cTlVtjve!!ULaO##;vs?C9O$YO{j`!g%oYCI#1)ck%FU_Gi1tAz27ZfNShUFY$Ix|ro&+^Yf-AB7B!=9%{Q<@uf=@SZJDtshS!%gh-&+;LdKdlSgJRc=**NAbnK#%gwSO*8A^c+TScQ$wHrl7+Sx6NTS6_befoGUSk^1mgDqoq?Bn>p`HjtN_W2q>u!a7Z&?+8x7Ew~`A&@un%@Z7!e3O(y3ncwym6z8dD3MKBiX_CO!`Rz*ot<WDSjx<;T92^KfU-7?1*I{XDFPaUO)_Yrj5K8#BLgXwCQ2g-v{_1^sVrIu3aF_VO`ur3=)s|8D<DQuB5NxvY@;hOjfxeTn4k?WwE8Dbi?blGP#}zvWRMmOs=2)03BO&3D!E?Mn2e@1kCyXGHS*so?(XjYdvuzcP^{InQ)(JPK%u3hR9QCKDB8$d7_A#^=GCrkVy#iA)&T;^j7G&;Ek=S(jiN0{ZIm@>Em2sCS)jJtWVTCXS(UJDwkvFGBWO!#qPEN$m9}LoY$znzsg<)>R?}rol`W8)NUfwck!>iyF@0(y&0m(UvHSCt^@TQzYV1?&s#_(r1u)dYu=zc*@x^L21u|Khl%pg8?8Z84Yky5^vJ47iTN_5$w8{!A4U{VzR?MbqG?=W~v4u8dRT8mHm6d3$Q#Mm<_A?zbVzc6JlN4-ulV{sLUd26_)k;aBbBdBJ8w}Pc*(o)#RT|jZOl`Dn8)DR32~sv|Qq3_;tgW`DY*S%I$}+T+60#d;t*mI<Sk};%DKu3@qQ$Xd+Qedvre>zbrphvmD-EKX5;jq=Q)o+Q(YDl4SlTu<qgusV6bjn5+J?oUEwH9-tb{h$v8psh6=*DM%4SO{nM%!-u$365C6vMT+0jk4WoE@IMQa;IEu@WG6)0fUiZHC%EwZz0s?3mWOJiyq3uxHbrpnnvF)5anwQUyEZ6?Y!V=FLKFjlO}+D6pH6}4*FLn*hAXH9~bP#x2r$7HLMf#r=Ysv|wzlWQf78n9xTu%M=8X3bi%ip`A;tw!4+Z5vcoMz+k=S|Z+SP3E0;SGrwh$c?oamdYy%X41{I45XQdi#pD-PPVNpH7eFCU~HzuTU9ojO|}u3)uOg7V$~Z(t&Opon`J8{q);f$TMBGg+SuB%TVmT9sI?GkrfN1Q%&ewuMm1%v7PQTh)MC`MLt@sZQTyBL*GRoMXvA9lR^hWWSIb;YBf8wNu}GhuuU?vMib+Xa>@!{aoo>%9UY^RltZ9=C6l|$Rwc*sWHo>fIWYvpBqP2~!8jEQrRKeZZMzvZfI&PaI-sn|kB0&L#)X^6(3x<L()SSS~kr5jh#bXs3F@j4QGMAl2L5)V*#jI?8es=Q}5nS5gi#w}@8eVRwFjwN&BvO(DGMY<G-(BgN=IpVwZErQXw$ZJq*7B}u&|)%UQ7kCgMP^oN+L@^7x-zy|4I?ORTAMKzts7|6TSbc7MyzSIX4EKZZL15H9?j*;K5v=3t+wW7v}&VmXo@XwHswWZZ5B4#B*a;!v94V<i)hnhGXf}x*xK_|a?x19YBtnDDB2N7EQBjk2ytPPIpWfEe7tsx%24D*fu<uC1T>Q6F3QwNViOsSD#oPNEwKWc$yzLJL15a#YBE^Zv}n~7TWm6h${WX)=ZQsOMlDvTyyl}C$f2rDUpCyW@-3Na<YKL{YKn_!tj1=T+A>wXZMkl1nwf1dj8c?iYhzl9)s|wJO@(GFD{9Qul+4tvsy5izt7TQNTLPJtm6=(dXgM-WR@#MZHa1f=HJZvcqS~s6$rZH`v5Jbu(X|TOC{q;KK~&9>R?MMIx0Y^+OKr$>kT9%P!dqg@+M6_1G+pxTYt2TYs-taV%xx2sQLyOfD?InPWZvq2dF0z4Axu_PW>#Xc*CwpQuu+wiqf>26)Z1^2l^}FTR%;|H6hGhdw9-Y3BJ}@_;r~l~t>vhrV{ID6V=_#Brf-$+X3r)b)KgkgizfqL8y~FMCP}cc7-Ho@j!AcpNpkEqQ%IE-^!#mmTB~2$SZ1UQOctb~lkqjK>wC}5kUBxnZ#5#w8slfw?`4y1hzuFHTyjbIOC{BZZjlx9RvrvKzo+w#b?<jPwUdchgc<UHr9j3QUw?Wo<RsX|Ml@)MVqdp&bi2L0_xQK1^J3j#Op_wq=qM@YFu~!h4L#}k_4jbz`u%pM;B7od|B9|wiZI1RjD-KD-_MR|qeD%KYSESyQxMoKX3SXC|E{JiqZEyh(UTDk?&L{qrZyu+Sc`wgyASiZFk%9XgaH{VCdrcs{@b+{jRhDDu?D~p7Dh5==>yf()v72QK&U8~#k@Fi`NqW*HHJ9I#6@Df+{9=BEI&K6*u-sja8DP=VIqo(YBs$}>1f953S-HJ3XD)H(4#~weR^WS)%SE_yzJk1VOW|Pl%mMeGE$JFMFN&-UyX3XCRrr(yG0WuiWT|Wk(x=FicFdYQH%!2h>DGk8343e6Gn<ni*@<QuL~0(%a=A1q&DTbs`=k8ExvNSmo%Fe!Km9M+MC*$UZu?~u!^s!R7Hr2U|9leDUv(Be*X3Ntpdm8r96GH)<Tw&hbJbGMP6v<J0d2GvVjXhsFVb2_LbY`BTUgm-<^W;m0M*wLA0$^6s)SobTnuz-+uSM9GE`tNcnU|G4rybh)k9=nkJG^Ns%f_5|Jr3gD|lGOp=I5OtDOAF-jRKB$UJu$qCDmz1JwN?#W5N6~Ncgi@O%Un*pCS&0ns{N>URvgo{R`&9A$n(>BD|mn!6;Qf&=3#TwHsqAiJ%VMQQmjg3svMMWAcT9ZYjF`z<b(rJdtv{{IgK&ZyCsR+@Gk|wAz8pV=#T%rpWU~FxE_1Ma0jg}Oe5wuZ_kKglkdP$2Kkr-&rD@y>R#ITWwGAx~;NWG=($%ZQgK@qT&Vn)S9u|%+>G6NDUiY7%yGBYHiX`vGsB2Y-uGFc@m3T0t3Q$)-H$U=#eB$GBoFv=rE!r#sA&}hL@N{4!~V-M>K7(_^ki7OCfl^_IPo&5K$?3XKr7FfiWH({u;SlHO1eXF_Kt~E@V7?dcDMrOvs(TvHOj6)ctB-S=Uv5g}}mcd1kq_H5(CX*&;ZbGsmU$D6_Sy3uHWemX>l9)u8lub4?&1Q-wjL=3*rjjfJAgO?A6CxP0OEQ!bK`dmpWJXE~7>vn`(wH*HL}JOBn*@w3iEWLHVhtEEW)@(IMzXS$#EhaWV`d^k7}GJPNur37<*(s+qz&Y=OHdXpa==*wewG@Xl8S*q12Bm))ADp=DlrI@LQRltD8mI5P??lqkTE1Xy8o``OBdg6t$9VUTQVbKOiSnL^0ACjQBf8n0z{akG@?Ny$JS9m^F(5dT<x8uOI1N)GbylUBsCKngJxcEh}c7UyPXL^K}sOek)Cl^@!dq{NgyavB-UxLZ+C5gB8w4Oq#6@w$%aZ=Di{!BecP66{}%B|-lSC+u^NCX<v#0qq@$NM^Icurz0~W9Qj0TakTHC&L_+(%SBd0wUUbKsv}j65#AxSDqeY_;u~DfuC?-@vv9NA#XtZh#uxx8as~XZpsMMQc3bdFi>`oTtxkX0blbL@uv#qK4pFAR$9Am9M@!E53qJonMu}MXYnj{drj*XRBvWIsq6<I`C&a?}<;}%(%+}#xA$-VB!iy7B;PVSWF5rHFZMMN>8FJCBZXZ4a_J?!+<(d97x+tR-mNHGB4cM2=c-nJISmCUm;irR29bH%zuV#z3C7pAV2m~4?+Wl?K$g%Kt!RPFN~&bad1P)MO!idLFRfh?446-iqWQ$mv1)ePD(YBs_pCXE#lwvva>r?)PVje^%@=C`EHuQ?$m+DO?gf-sn_>!O7jxvkeOnmM{c*{A`fO5EJnn`@L-ES^rT#>8aSjTXes1);m@0_|MVZy(=w^Yz<2l%c7qvW&_x_1&qfH3ltgQ(~H$wkX?aNZ8iJS~iVhBVsDCX-%eJ(GeQP(QH&3L{e;Nn;OxhVk;V>YQ`;O#>uGGwou768!KX~8knTB8$`;3Y*cGT$*V=Ns!eSh7S<{@nT@hi*-WB_YBgq7)Wrt1OKW6XLTyL8U|nk21!fZ4Y66*x!l=aB*x1z;v9%YcEJoUfQx%0P1*}%hm4nLztktQMC~a7*We$UNvlW_KV_IUBm{xSn))^4W*s9cRrHT!dHlt|GEtMw9OJJ13n`+ri+O|+>42x+pM#ZfP0UAjew31Ls2Gnh`6^KYSHMK^nqgE}f!i}wh+M?MlU|TJyYfYlCEoEhF#b%;{n=54+w%b!s6xfp#C<-lMO}fXE%QjYRMP}5SC5pVZu92-!Oo-A&ii2t`v9cI8GL2hm!24m<3eBi$XPw(yeA{koP=F;C(2*LEg^h@)+9@xUT(K6#Ml~9-ZAoe|wHl(av13GA6_Zxg{r4L+ZM76-H3EiG$WX1eRtg&w%vQw|)U9RiCurGMWV;EqR%J$`TT!rW%G~918a9m^M%pxLD$y~f$`)CRV4$F^L<WS>L>R`_HH=bh$|g}ptQN+sYf)@QCTwkESkbFgZLz4ZXk|b~5c2@3B^M0?B9qy<5o^40-P?F~9i^E}DAKLdZ|0sUM$%eXjS|8_%0Vg!#KfkIELjr_NQH!D?zy&_Qj7snjY${`k)s%*!5cxKvqohDQW^~!LPQwJhC#BLkszi;iIoCKfXr-ajcfo`QiEbh+m^X##jO^k*ozj8Vu;aEwkXpHOBy!J+6-(W11OD)OvRG~lp#@yftEInYDlr7ks?TqZ5u|7uxw(c6@aQXWXl^CO+i8;K^T%vm^7A1k|dCs1fdFwqBb=q#A-AfQMHU!iIN5)(PE;3BMDm?i)tyB*w#}T#Tx+?B^8pZ>2eJbu|~-dlt!_!MXD{MZDQ3XqM|XeTN@F!v~5)ti&`{oXtAn_HpFPg+QkNDY6j7*guxVA#9JF?QK;IY)M}E&prEu-wT%{wYHg*oLW<g&v8X69wl+4&sMUzHQ4y(IZ9<9^)hraWQ)3vbB~iAGjZ~IPY&2zJu`QWGwKG#w61Agf+BHO5T8P-&M#h>|vRI5%Yf-I5=DLd+Nut4-M$wIAjAKSBHpQshB~vl9M%kNMX2Gh8qiHJ`+eJ~e7QwM%#fps^Vxv)7HH`@rVu~c$K+;x1v}*<;#9Kzz4N<6~)TCI1)J&sTEJiA%)rhQEvVLck<d)PFnl+<Y?bWvAZF0G_-PVXJWwmB%+L`{&p7Vt@X)#$%g{*B0Xts@E-+p+L-IWooir6;RHlno}#uI6jRxLr9q7c+=8j~7`(WwhjYLYD!TWF1916DL?B9z*;X)yL@FSTlx!>xg|Y-rJ9(PB+SYBt7=RBc7EW?LA=w8dIfMW8k<1){N0MPo)al2Vf<X0)XmG(u}eENpG0G#b%H$Q7*?EsGm%GOQA5HY%fINl~y_G{(iVSt{8}WNamD5Za4t7POkhwlZ3vwxo+|VzEYxK~^@lD<M=x'
    b'5Y4rcv}0<GSi!cVYa2y~HpOFXY+6l<#TGVAsw)^a3X0jLv5iJeS|ZwwV-;x8Sk~CKGFZUw(cbNHtZfovpw=-yL!#DfQ#O`X6`G}^QX2)LtU;qiNks-EENzWqENdDeZCh&DL0bhHrGlBFHHwX+1%fKkj9N&FF}5|KD%h%xpxVV-8a1NH6lkp#8(KEDH5H1Duxi1hY*AS@G*~rbQEM2ql3F&bYSL;kv8xuuRR%4H+iXFqOl_pvHpG^w$r!dxMH-}{#DthF7^w{<6ck!3M%F1JDI&pb8(Jc^nT=6clr)hRjaDcPjT$U#QL$h)jTpw!v5m1~Y_nq2(xkygi((8^ri!r@8&RWcNsXx3#Uv4^g0U203ZzYAV-!`A(qn8}WW`3&SgI^pl@vt<QEXblRU29=F>F+888*qWL~Kc-kzrWWtWl+zSfw(eHpOZxj1d~J%VTV4HHwP`MXD=fMz%`PtXM6LSh8Cc6=OxB)LJo#3X;V}MHCKUwG|VxQe-L+m5^NBVbG&(RBi3Hb&AHUsI3-_f`Zm7Vzw+cwu;)P+DBqGR>IjAs;+HgSv9d}t%F+{#@0=(jcoy|<;`stno?d{ZOYj;#j;RTTSknFNb9CkVusSpt-IfR$GVM%v{PVPTE((WlE&0(EwQbQVyLq<qe!HJz#uG&q!vH}=C|)yiOvnaPUmcrgJ(^YX3E+_R>cKuQ#EX?VokH(eOwcSkc%W17nE(LWjgedW*KfFAZ$R7<thQaWH}+MSqT}Hjg&L|k6_+dD{a1c*xp&Pw#=;BAuN#0lVveYvYAHNS*Y1tG3Ag7gjfn5F!Olh{Rn4L%B)g@V`j2KjYYJU#-uh?F<Wg-vWBc>HleC3WT=S5LRwwl-@Eep^O~bf!*Y{V`kTjLkK2QPc`hGwp+8{B+sSZL;SyIDW(sUONxu(M@jc!(Z&+|W6YW}JmTEfNZC6pIO|6#C-@GqSo@C4<P=b$+E;~{uFD9RByKic7$FT8?g=bq_rS;&}ahY#Dqt)kP`}^;FkJIE9Mm3braoIVl+Xs`>=zDe-(zHEg7J00DEHuf4TLW@*){6O}=CSO^nPPVPh4uXK=W=+ec;5Qfb?)a(IcW?*7{BiJDifwe-EVxbbq<jB<8=P_cSv6}2Q<80`Y&KAT(@asJ9a6fwPHFn-*U{o_dVakm%d*)W}djgwYETG0ByuEjiE$~sr$>$<(Tt^7J`z|Pu^W>>6G;h8>7Qo)jlFUGrxP9_V(vTvqkLWnufJLxiUz=LpQM8JMc~UrULpiw-IwHxh$+Gco~>H^9(0$`tu=&XK9Dw@0R(SWcHL@Q=NSBebfz2*#muHr2QI0>URZX?mSD{2~f*!^uSHe9se2A*IjZ4_k2V$%MeeyKX=rdI22ZIMmC5G?L7O+{n5jsbeo;UNTQ<&76_lWocU=JCoG<84xJ3%0*@;}V54kp3USt8)2LyL?)TT;{Q0}_7?O)b&9p|0n7&%!%X4Civ}}=1>bXM8L|V*E30avc4Hio*jIdOhktU?Wd26jGmNP{DyVJy$VhFN+_S>mb2$yxpGYbk>u|<KIFc`EutED8H_B*%lZj){F=s$_t+DsJNWoE@Pn^sg*R3#Bx7%LW|ZK$>S*5PATjYS#|l8VS;lCe=yu@=Ob*+XdtSic(VJGe1pb2Twlf`k+WA?{Fk>Mv+*sTm@OF=b?<3em5&;|tbc^V_YvbWY0Jr1uf_67v)m*RtDRX7P+^UYlEVqcYWE!ELD4HkqoywT)F2Y>}%PrfV3{wHs|&lnEJFR@u{6WNt-)P=u+}*n|~GJ!@GARBe{CY?W+kVBRL^6^x;)Qxw>(iZLc_Mj9f;X*Cs!)MYmOeqP0#(>2*P?XpNUDPti-iXsA9Rf?#(XEolNT9pxY&K&sWx7RZ2Q9yI&yo1sjH3<eV5fY-j+|*kdxvKqnu~t|UPp}wZffR?rW<l0SpicNKfq{a;CbEf{DjzaYp0pJaVu}n@B<TywQbymII&qGyC?cdIM!|B$DeeYgt3#$07?|uq6*Drls94z0VUnVW3rc<6PVda#{Id@j9^iI+n{DGK+zLr8G>vFp?xHR3zjwY~VJ>jCO^Pk%;a|IT*pp2`_H;bw4czZ8M3q&ZTIT7wlXI3j?lv`Um8+FeBw8%lXwhvHCe;=;G-AM1S@&(o-P?=Sc^*b6%Sz9l^ZR?=O3Hn($tIEOU>HEGtnFrJ%h=FUHs+6&&hD{enz^zT#x}JYu<~b!9$zPkpFQEJYh=|J*c8TzBO@f;-LhIWgII}#A!1EQMIP=WSff)7CQNEHijoE-(WpekVl|moC4*8$k_5=I5^W-BHe?eis2CVf#7LPam13gN5GesH+exA{O)&)#R8b)qgw0DdvV~z=WniYDRcbadVna|>CKFK_D8;N+D+&cP(iH^-CZy0}PM1MKw|6qKw5Xz#1sO%QHAanFWQh$?wL%rPp+yO7Q))9QnUZa`ijAyAL`KZ9wILd)BUR<MHLh*u#=OgIt2U-dr6$R2Rw!uGHI0iK7O1wyjbmz*XtbnN1~$e`7>J6fqiBs!&fGKx)+|*-Rk5ZKuvHY5prX-@ts2EtP(~_C8ydzcHj75u4WmUxq>UOPsMJ{v6kx?z#?oyjtZN#hRBd^=XtY*LXx5^}HL-1rXtZjG$w9GEgxh0i+ZGbot6#$1n!hY=ieqGet%Ys1po?PEX*FWnjiRwwCK|0_LYpfoSSxI{K|;35*kx?hjKyOrg<BNbO{CaWY)01Awly;`EMTl=OB)24nW<Tn!0T?YTV$D*(Jh6rb``Bdw$-h&MUv5DV{M|ugh*+VWo<)hn@ZLe(uHhFwxY9JC9+dmg|LmHwu-fqHYKr5mbD`$6`6vzP}^2EYHVb%R%WcGC5+meDOrt7t+KN)RGF2tHDwL4q7vAsv|`b=#cC{+R*H;kOtFSW)TSwhtlMP*sj{hsF|vg)YBnm8HB%%=QDBH9(Y7rZ#i64qnoN;n5u<92Sfdz>SfG<)$dNHwBV{z3YwtGQH3c;b1qG4_!DJy>UbjyylT%m<HYv8MF-%dY+KMJ;O}d+9jV8=(6v(l&D$Lr9RTiY$VYL>Gu~BSUEx#6xyxT>8PmxS}W>ke_y5-#L{h{;U&kAMTw&>ffOm5cYA2q{L$~FLrnHdUXK}JmkOxUdwDYX`;1r1GD6lT;l1Ig>IENgmg3Nt3y)f%y}jB6;+Lu)3ZZH#LpF-+Tgb+K4h%A$?gbs;8dZCIvktQE6ULu7+!8&q3Twy4^vlxEkw+0m)D>JGP@>?j*()n-`Q6eA`h8ckT*AdFfnjcSZ+Ce}!_T8npeZ5FYt&9q|J)XFv~q+lu}_3qZc7sS+Bl7*p0))j@OQ)?u%ep`@JYM{15WYMThYE7b~#;C0cjYcuQmesD(#YTw57An}-+KDx}ZOdxLt)h)uHHgJyY*N^bm9k3MHU`vNQr6Fq>6(gDD6Hhpw%;trO-eOvqFWV@NM{upQM32ns=T%<Vu~$^ENoGd-@@iiib_TsLL`USp_m_@pb*Ig2nTw|Wk#`NkfPF+WUN*+#1{q_kTDdBvT*>!hsQ^@LWnFTusok`vsqUuQV~UxGkht45!RjrwH(?t-`hqV{J>!pVxWvV8qbcq?7(xQBnmuDDY-Lz;O%KpU~?da&e^CkDu5<ZC2CeBwosv^iDH$s{BSyLOcZKrte6P*Z)~Z+b0`sF!YooL0ZHkrwJvL$JFZk?VxxIoKPIDow%&oF6sm?~lTl<%fY{inO$d}MW{4!vYKk#RMPD_|Vks!1i&|s_X_2s!l5ANc6dKVM#)>VOv`I{j2@$m%yBRP|RyAU_*s7v7(X?%%v27U)U}7LB%B))2#;jPjQ7S7?RU1X4V_$xD-ffdomV`C0^SJ!$tp?N@$&%VEYel03Rx%W^AXn#eT1|x0ES5q{n;NkujGG$8q}bF@TGLBRsx^xnL{l>jvrUsmkd2L!)Ja&TRT615&9Y+FhE_^8(M3kZ6_Pe1Xtl9w4Qv<VkeIZ{go;Gc7dfLM1hZtB5m1|0*s6`TDuX4h8Z=Rjiq#bsErVFA8nGK&5^1muhQ`4fF%vA1qL@u(BQgxc#i-Pq2HG}?#=!+xuQtamYOpOSS+bZ(EWxCJ7|2Z)#b`COHj89d#Vwl@wy8@^tea{LYKlun*tW52My$xOv05oMnM!SF)`~H)k~Z2aVzG)gi)=-#Z6&n^+ZK(8(WDKjDA8E8qQ$YSXstz9gJ~$yqH4<7l}4t@!h(`BO<^{Q!K+1VZHn6)P^>FuW>&@&B&@BrphnwcFeIv}Eu`C3Hd2C`g0&RN86z6ls}{B`SjiPwwGpDEqeW2!ZG%{}M$p(cOwEg7wAk9Mt*Ex6YMV)Hs@PY)xv<`3)q=EDjbl{>qN+<<7B+*|y4>3HCQY<!QAxHkRTC_wijA>t7@&=#RGVuSO<F8fV^Ok-QAX6&vwyQWwxW$=Y|Lz0qNuEj%FU8&k(RX?m9UYfQ$FW%(vm4ChOtq#8}8!fu5Dt;Bvl&N+KiS1TA;CFjTTJQ)|3{u6sBsxrUKM$sMa>x#-kOqY9h8HR8<=PJDNa}#Kp8~jbyNyEv#CC8I(~Zlr~E?-c7TtWW<uA{cWwvHZ2yhW=7c7#9A%3jj!#w5?cAjY9np68sEj8nkI+$*K9~uppr_mk+EV(t)?47V^V7-(X41KQEDx%6h_*EV`#>|sO6Q7m9=8lH5=`n6|pv`v_Pnp8etgGuqgoiN#(OXP!E2(!DLl}FbFD>KR?E4ilkH92j|T!ko08QMT0+6&pQ>OSc>?mx^9`*^%woG4Q!^fQZ!U1(typOjEyFf7E2{bGDJ0FRFy?hBw~q7P?-{oYcpyh&6uRt#Yq^Awjnk(uu=bw*^QEwF^a6VR3d0LWC^s*1rRoBji|O#0g|AbZ5EkW8c|k*S_(~RGHr_3WlXloqiqo;%r=Zz)<mpgHmWORsL_ig%VOG#Y+8#&8wIg5TQ*82)-{Z6M%qd<B8oL)wHs?zHro`+0Zpq@VuftYCRS`#D8*pZ)o4+s&{oE+7TX#&sM|%2Yes;Ii%F`nXweqYY{<9twaud%ijAV$ij4$TDBEimh_x0gW}{J`wX>sTVl9uc)}v50Wfh8SQK-~Z)v;RHOJ#s+NZPrqknK+FIQN}xerefXmN_v^V`S7a3}nevQAM;`v9>K@(p43)tWp0PrlT2_ELt#?qfxBNv00?kZ6%_lLrGF>ZKe?#jToaA)X6e}B9^vhsWmW?i8k7qmbS_i!fRR}XtE${A&qK_YZlszEn6BwSxl8|C6ub#u%=ND&-u^oOZ?^YZwdVRC-cf|pN}9hp0XcO0AzwOkrdFyG}<+y(WsL$qgZC9!jMx&4Wf+|V%AF{YzEfRj1(1_s7zF1wnD~(2C+qHrHvYjHpaA8h-}pcEgNiB*eyhxV%3bAsKrLugIX$#ShgZ8TVqmGYJ+OhYevzwHj`@+Z5E7Hv8x+V8ZAcAtZit<D^azCqRF&k+ZL&niq(?J6v`7O!m?`wV_G!@ih{<ri!&H04Wn<ntWl(dv=b=U+M^ncEeVyOnyNHw5m?#@DuN{<M%smJ)uo$LWHqZ6i&3`5)f-kdA!cHYMvY>PXtB0pjHWDBYBsFYYRRCZB*U_9nZ+O1d1F?}6|*MIHDhd6$W}E^=IwKAYZ|Zf_`Ay#fMQC;VxwZk5N)uORFFz+mTV(Yv}_pKHlo`b8(51p+AXo8Vv2~ijAmlhBu1#wL}{ATY$RI6jkYM%YYa;@VN}g56jDvKWoW9621>EDnYIg2nOQ?oq}xkYC~C!GHa3FBjFvG)5vqzyV%o(<4W!mWn=zqEY=MT+tx{&nHX~Y%6&qt}4Y6!k)Ed;5lGzA_HZ>--n3$tQjijn7z#7r2HnuBR)Uz@%MKBRrZQ@+9wk?8<qM|~UvnvXcwiSxlQ&FR9L~K<RppAl~V--<WBSEriHj0YHu}~XAlMS+MNvet>ipJ4nXsa7kV4#qqSWs$grpj7bkx(0G+a}sJ#U#yRY?TqTVu;MB+evAfj8$!wip3g&MWom^iZ&xywoMk$ic)M*Nno^U$!%jvstjgr7J@2EV_GRS8aCE7sM<D@MWb0ZjbgQv6-_H+XvwNHY*{F=qQ#42Mx?}1RxKMc+RUvpV#d}jpopyjtW}M)g|W6ZWR0?IWT@K34AL65$Y<wr$X35sHCoo!yRt9kc7(+V6sA=gY^5}cEM+W2QC{n}`0tx-$bi<0OKL+_W&ntyj69(!z5jC`>r0qy1r=i1v9PUW8!fBdOSDaqU&Cvb(Q8Gwmk`zsMSpF-m2YTb*ERUBDTd9a|K8~C+qSS)TK@97(-yp=by&1nu(YKX8Bzszb$vOe#x;njNH)f15n4Ab%NdxpOtpyB7NXWMm}Jrw-0M}yfU#1RsL>f9VH+D8X^<L9O)?E*87$wEc9CTSK+8mABqI!AD`d1kj@r6d&{zjjs>VQ60aUhLwYI@$cSy=+-E4HG6f#&#QL2n&w1PxHq-lr|n959$l2S5ER6+sCi1y@>REIKZLJ9(+-dh&sqfu4Fs_8s;HO^aKjaBnTqV(40$2p>sixF*d;8a5`8a6SbSk^U6hH5MbQIlvfYZPN+MH-4yi)L(9T(*7Fy53IXmftVE#VFWOgvNc`OElDA#L1S65vn%dEzPSSQBm0ECsqqmsHr`uM^b$_8@qKG63A%$%X3yFnvmF$u!2aIDvcCjHDhT342Cm9O^IeCk}$}{B^pW=Sd$cmktEYhl*y86K%g=jXq3RhNRdgDN=zamg*2ihOGHMjG?9u-ZEZhpJ?ywLG9k92FvpDLb8PP3VJYsW`>p3UD+HmL5JrO$dC$erWuT*Ir8Wv93`jK*uU&OU6iJpMqLO7IBO_=eqhX?eMTAyFG31pAtOb*kn29h$aH5FUJn}hRuI<x75;2qAb-S)qP%34kbEHBBNJ*JZ6i_6Lq-zp{Xwj)KB}l@f6*C$j)NN5{W|<0x3Su@G#K}u2n<yhj6s*b$0aGR<QMD#ZoUyS)WR#5&B+Eq=k`$pJ$tJLaLq!cJq*`L7GEl_PY(b+zV%W%q6A4i%3=C#wDK^gzv{^D@h}Z*3sibJ3guA&!OtMC03`jAoG(^%w1R<psDx$@rijAo+b-N}EbBhqvY*~l~%r-Hgs>K@E*u_yB8pWzo&{At9BW6%aMhq;-h>Tc}?%W{6AS@+9uoZ2wr6pAJ4%b9&lKHm-<-TjmemMu{Zoa#PLtZ;{g2ap&MvFEUjgZkI840P*rlB=7O%^6n3}r+KB_<@9pd^Npj8P(jU=Ybj2o#LaQZg!7$SkD5Ad-+X88i(Nn=+$gXsEGh&_zbkv|2WjnPL-0sHiA|T4fQaq|}v>rME+@rdFV=CB9sgubqT4QB0PwU`$Ijbgoy;xL_g>1{-KEDmLYf<y=k9(PE+~v}{sYn*$m)Ql9Iif{Gyz<GVCjkz`^@>#mk;mKjOz>dHaxaKP=5+ajuouCf*DRS-mi=ap`?X7+Iqm54go_B_)v6xlFDk_>?o2^gW6Z#dJ0P-*RBGD@Gmzb$>&4WcMW8>QPaMp+H0iZKd7p%XVZQDZSFW`<0fNw3wvbA6Qiv}K@7kf+^p(f2o0?$*U%%0Z}<i6GKRnPyCrNXY|0jDt~FnwX4A6l*1vD5GYDBmzZKQdtoskts5nB?yreRADNFrfp<WH6}8Wl3|q6rcq>#EQ3%KQ!*AYQAB90Qn4`*CXHf>!bzE=n2{wG5jKJdAdOK;V4w()$w?GyVo+2CMmENxqfl&>7S*#lt4-$|-Yj(J#i40Mv70mztZIx{sKv1fSiy{K5u~WrDwIv5GRRq*GLuO~5>Ya=MYLeHLd2AeN|AxFA#7@jEsc|7WZm5nVm1npppeFrqCDKdP)J5ALd1;(RtU;sh>VPaqedc-W@V%zk_t-#L9uAjB_t%FQdy#nFUozwgZ;n1rt(dU0bmHMSfLbDgq1QWF-ASyl9Lty*s#MImXsP-Kj-!R^W$f$WU*CO-gTDNS|}<0cH~94R^~RfxoxP`T(zTUtp95AyvKFPicG?3z1V`$TCYFXkyedWe6`Y}YBtQtiqP4Tsyy5M_iaR&+Ks5RTPCQq$kr&f*fej;yPI;q#@k#fEsbj%MMf}DvVeV<$5<q7irX5PtlF`(vl1ngWo(u!8nRW(ISeU^Fj2OhpuNiTLTsr#)kSuxD-;#8>M%XF9$B_4WgBf<Y^>BZYB50eH&|Vi+1QHOLcG#;hShdvrrV)Prg>qy6i}wtt72?yHdSmE%VJF3-L<MTZCIeuSjLNOd9k&NZF014O1eGWHY(f5%G+-s@@%7OR&7{ND>f9vQ9!0-nLya9So0&ZVzr3#DD7RV%JXO_w3}GAuv0NoS}g{oC@rG3qib3$8x}1Z)-8&~Xs9%8QBky3NRvg2OiOK|k~Xnzqhhuy#;h7PqiQOPShmTkBBIGfjg72rqDnT!qhV}q4WntXHXACuv3S>;8n?T4CwA9M86?qKHj1Q^Mz*}xxnQZ0MzOS8Y|6~579yfFRgD%)V{JuaYP~k;v1~<Rd#)Oy)+=LUZ56RtHH%3_v5cBDXx5Wt+K3s5*3pVBj1d%CEqPpuO_M}KP;C~H-!|o|Z!1>=F)IFTOUqQRF|loIn_EORVz$;>QxtCQtkeoMw>85=R9MBPR>?c_bH=(*me|`#Z9%AwjTobC6&qs4(Nz(O+Db|SqM2wY44Vd`Gz~QyB*ds@(+##PX*63=RZOxr)B?8DY88#Lt2WaGwKj*FtRnYGc3VoVrFMg`jiA|4Hm$9Sux*Oiu~cnn)-|n*TA7sCtgIBmw#98mR%+X21#Obqlw}1mErFOd5kv(Vh_OXcXvIWZGT70gsx~T3sH7w#Xxg#08pbq6v}%o$6jq9(XsR)j7{*AHqgkdcv|7cjinSUw1(L?esi8$oD6CPfW+fzTQL1~jw&7w(+f-J@u~iUr?{$iTip3a|&|zM^?dGjwwv1G0-gmCr^sV8jq}`U~RwS`f7NVmV)+sa=HZ`c)rfrC#v{6{v(TzsfQZ`K{ENHM&7f`W=WKj}B%no6h0L5m?V-(p<Sz8T2D{RFzF{@&MEXu~MA|kP}5m8ZNQKE&dLa{8S%4$(fs3|POu}0ODY^Eu(Ll)6gT8$c`8yLy8l8vkz8nSCaS}a;i8Ve*<qZXo#jZ~p(Dn=n#)+=L4wo0PbHL+}45hlTDB5GI9UF2-kWo%O^w$+NG8rm(a%Ba|_7`8^zH5sT@tYtQ#m6XLsHluBgqS#8>H7Si)(FB`emZI3$*wmUUM#UMCu@pvTut-%gHMTa`twzzbTCuBW+R{N<jabB1iz7m!v9^s=V#He*p&*M}1+;1^HpQgHwv25?W+PNnBPQ6HsI+3tDWwEh*vUq<7~3YOsMKiIjYhOd8jD#ih>DX{5^6Sz)MB8vHpY!nqgxwe1*$S=kz^4TNGy|(hmgmp2Wq1j!KlW?7PsSe8%8L!lzQ%Ap)G@7i(IxNCZxdwGXjz<md3GancdsDcI9@_)H|IMB6SM7MOfK1mMmz|SSc)Qn?xdO1r?a7jhLEEDQYxm)MO~4G-TE-5on^N2+>T`Yumcm$9XbqwRuMK-PHG0!aC|Mxu9udR%K|Yw$VkR#@Yzl)w5+4TQw4Gq&A>dL25R!8)(!O5v0^@8pfoc*w!sU6l+G&Y+A*!YE2~@1Zzf<XwkNU#!3uPZ3(J8t;kKWv4J9s1xCTP(P~W<VJi_#N`X>KYRMZ!#aJz)ZAFPTQ)r4XXtu^NnGl4KTN(>dY+D;tnxayuAln;g*xP;GUTcG#`P*b9P448;TE(MOT1$6zjf#z=(QRVXYetgT#>E)5i)>T{DOyWO7_iH1S_>%>RS~o^79!MRSlTjVDA<aUl2b*BD28fHvQ%m<MzLVj5=BL9X)0t?QD~AIHG@I2mL^6h+BS+XRBaJa5v)dwCdN%61YOr!f=N>*jj<xKsI4OH+aKNLP*9Xuv|9nRQ4x~GqiRE9p(!j{4WTGOhMA&Cnl>f|q?R@|qhK*?kW!FlVlbI9#-x$-)y-(DKI-lNU0gOvp{TKy=UndM>8@*YVyl-cL~LZ(vbHIi`5iHun^KvowxHU!Y6@d&*@Bong=%K&1!GX6nORLhw$ZCbk|M2*w$W<F#i+$;EwolmCbl-(Hc%<3t(Aus>uRhewXel?MPk}h4BAA{Q6$Qctdv-ZhD`w?B~hZWC2S%gYC}|8MHVQF6&p}Nu?C}NL5me&qe?<DBE>MY5n{1o4UIC5iYc2GkcgBKBFSVFqhQ-c)LE6X8*FVGY?4@wvQ)-K#cER;G?iG?Z5k~_Vzw<CT8vw4SlY(2$Rw&^qBfAlV-}268p4ER+98A`B$|+osG~G2Y7MseTIRJTicLkZ!n7F7q46%LsV%ZwZ9^0(l+00@TUIn%Xw;Rc+A54sige6vXsx2ytrn=N#@GtkZEF>5rrSnV7G%vCDrUt66dH{Yicu|1m9U^w5@~5-#YUi#v~7~bB2^WQ7_?%=MFz!*B&<dxWr*4+Ei%SzNkqzqixg&-yt;zY_xW@Px}_ONkgVms>Q6PGStS~?1p%mLR>sr{Hr1J=S~VnR^9{Nww##6Rr7bbFWxm%;ny}cm(qz*#qcVogEwPP)wkFEhwyl=YvNej5qhnbMN@&)NzZ|e+g#ucsOsr~ZmMLl|f;C2q8z#XOB3d>rtXU}0nTuqgB%&ySjTD-pBAKyJRx}$0qgd9$Rw_0$Vm37!Y=w=KpxGrYHZu^^Ng)}EN;FZmFid8^ySb3cl(tK3ZERa?ZK$!fv6(?zNv*3JXx1pzwvB2nv1*MNsLCs5DV2pYD-Bz0+9Oq>(OVWO*w{>)QH_Wp3X4X>!q}=PEmBn*CJMxDL~1HEv|7e3lWdz~Ov7Ysi)x!ive>pIvQ}+qwy4Bd)r(SN8)DR0G+4=v8&qhcP-`0ov{Du_QEeL(R*Oc_YKv(k+BFf4QfMP>XsR}niZxW2s*4&e6k}qb(PKnw7TC2Rwu+=NV3Sy)tjuj1qiY5<M$}lS*0HFp87jqS)f-V!R1s~6*eWeiu~bo_NZ2f9gkpnM8zP9>lA^_^sfN*MBHA=qwpms&XwqpcVm8qwpf*Di7>$h<sED$eO2ut{_;rdTYGq<nDM5(Tks(toV`(&+DvVVcHDpT~v7<?`v{YiTv~85z5fmCQY{>&uYND~Cu~^$i$x(#TGR><RiUOFmwyjNtY^J7LMo~5~sH_I0*s&!PL|G~}jZqpTrfAj>(2*L&Sk_Agqzf7=L5oyrEs7}HP;IPiZ6?Dl8&ffjv_*+4Vv(ASv{4$gn$TG+Z5WGTH5N2%RTxVY&08jAixs0msI;2c3sFU=Hi<SZV$rb@T1#U_)L=F&Xw+D-jiW_lV@0do*g&jFQE1jQ8q{NLic=K~#Y9AHV`EV!$*7_=V%aF#D2=oR%_6a^YbMdMlo5@iSt?CT#TJW04K$cbD1rivkeV`5WTQ=%LZrfNjR}DuNDU~2BN8Gh1(|~tCMcO=Ndrb^n<6$MqLDQu)WiTrF@YhH#W5xVDFp^I5u-#bjLIn!B_bOznKNM|#jzR^F_@AB5haqqqCqn(CdFYGBxR<U*#uBR3`zx&6iQK&niNcynJSYS#aPyoWKpq=DXbA$ENt0~8)Dds#kEDOZ5rDajf)u3tP~Vzrc7j7$vxG<CR;*Qieyov1x8I2i6kPCT;N2es)*EBg(F)tX*C%r(X$pZQd1NfHQ8=x+Pt`$irA_(%Nn_+SCyQysN2O(Op%}D$63EqJ|Gp7MofiKC&x-39cHwzwRN8cXErP=ddjR)5@JbNASoavWZ5+lF{Nn6HY`!1v9%InumGD1Spg(4lQ0n#5W*;u6Jp8|n8r<L+nl_;d$#4Z$tg%{H6vL|LK`KD%EFRML=r~HXweqYsI+M`&68{uA&hO3N<$=C-dmG0g%<3c`ReA|%G+}!8kk`ezV6AHlUo)v7!8Ou8e(HcsEj6%N}>!|ri@`LL|95@i%85=YKs<&V-#jAV`z<Fl2D{uXvLz|iXhb*O^m?Fsskj=qbaD^s!b$GnM~0}Qox%iYZ68%DpOIU*tRl+fuy2J!DA5>7^1~N8!3YbQKHFA3Yk%8)-;i$0Z>vJOA%x=Q6g<Aq(a3O!H~#k3L%EV88FOjlDxMv?%j$4Bn?Ptb<?|98Ca5vB_4KZsYKbDHIl{&nkJiONL4J@+9<@4f)q;?CdD#@(#?}WXtN>|#f_syPzGg57L^%DMlB{xn`1_((rJ`1l1QeReecV?vA(c^VyzXdYiwGKs9!D8#3b+U?_VlfEm|$HMyNK?qO7r|!!5B2ButOq;f>wPcXAM9*d(*^?Z#{@$rxoNV$z#vw3-SrA!#WwipDfx4J2$-CbDWv6qS_9l*ug?F*XFV5gUBygiGD>@Nd^ifiViCSS$rnGDLzS`@fvJ+ak+fitDJ9e_1kqyXM1Zw7a<{xu*HV&W?{Xcl_kTNXNXV#@nndY@HoRL-|0wi%KTg%tVNyD3%hFQN5Ydko)IZI_f2pO&F6fnhI3gO)^_Xi$RJC(<@09Dol|UixisB%QY>gYNo`7XsiisDUj6|qL?(&VzI08>gyVyjR+P9v?EbbF{K!aiISv(#t4~H5@u`-8IVkVtMOiumMca@I&y;x5{ok0G%(Z`sjih4v8^O*YZl0DY*lEc8xU<lt*mV(#wgV?j7G_-(rZTBL}ezCfZ8pRlQO6_lWi4^qS37tBxYk|jKdO<DQwF{EXD}hDov5P?OmH@Vp5RJF%nT-J7pUi7Rjsew&;aPv8yv0QV7v%D{Nav#;Dphsy5jTNo*#vNodB}HE5{Xi8C}~TWniH8Br#gw6j>zs=*>rw93?N8x&aESldxaMPk^+Xu=7#nW(`UjZkVLX2q;*RTZ$H%T#JBVyG)t3dtdjQLrl}%|)%FV{JvWYY|0B8qCqE#?iLbV^VD?XsFv!twt<cEZJCUQyQ4m*p|XuZHsIhQEVEGwT**Xmd!<MDYi>uLsrUD3|mpQjbx*2YRX2@u~^$i*x0Hf$*V@#woQ!{5v*dQ*2b9|YXz85YNHyc){3weD<(?RQAHa@nW(cOGE!|Aq}odrq_)K=RE1+=#YB{BR*j(6OG1VclxUE~%Ly7XOxlcV6cBB!RyNWWBC)VwF-lsE8j6!K8e*no#=)ecZ6>uE#?ge(nhGK<f~3aDv8fG>ipIjrQ4==Nu~8T+Y+{nrEFl^sjbzcNi8K^i4Y9F|Y+GVLp@eL*q9bEWv}n?76`8R@YR1N<3RM=QwUDOESxs0JZ59;NNDUSXFxX`pjg6=cqK!q3MPphGMWQtp#YwA1$ZQ&bFwCN%q|s=}u#v460wY0a(P*L&g)1rDxmwmbZPv>ZY6Xb4ilY{0$+Z!sCTwbpNwixeT1eDmVk}s#7}Sv1GT70g(P*NC)Ikd)WXU0B6a|fwDUE2uHfdp+Qw2<hRK`hBp_O8b7_~{Lv5R2TY*7`W(?S_-C5mB4QBzDN--_l*2^K7yB{8!b62FyPqeeieG*L4a{Z{60rF5o>%!(lr#<3#JO{Il4%EGq9sUn)#+Njvoi$$@qM!~3LNvPH_v7$6sEHcz+#YswGD-#6R+AH1GjWZ;arAV2T-Oxsj7J#ymuoyOyl+huC$`wfv%*i&AO3-T2tz#IVwu+*tpxBE@&9q}iG-^#ov0A?xxfs#0wvwX>qg4hCsL_*DZLC&{Y!qsVC^bf_Ced2OV{B-)!K+5ttj)HIZ5EACw$+0xFiT}?7O5m^lNn4DZAR6U*;G?SV-;e?#chpPqOom=u}zs|Oa^TPTPE8fnN(>tQDQ8Hv9%ON(P~R<CXypyqJ?F&#V9LMw#oxiM$r~1lV}nvA*^aNMzmToGa935DoEBSqBAsUN-;@5Y;7>MF%u}oGa73wShP{L#)BnMY-3m`$d(Zzl?{ShBBN1@7TDV+jcJ7&Bqc;>wHnD$Q3TCJV$xD=8WhlBmN9~`XfdRUEMZL=Fq$aQhHW8KGd84@YBdurfYe(S#F&{BQBf6&OBTR}%#&!wnoP1(nq?II?Zz0&WVSJiLWz+X5{7J&2{kH`ii~3>Eu(2M217{F#TG2kv|<QIv4~?SvWcva7Lc`Uph>bVEK-$Bn2fM&R0taqNTUG^qKs@~NvLF72EdR|Vo8=5l>t;(ut^mb?(CEyWRxgOZe3IrpxT0LlVMoJv{+4zqAY4Gp<pa+6_JTx+A?Gf-LB0si6TriB`HM7Nk+uhQH6b*qC**j&a11U*J_oD*i$PSOKCzwQ&`EZnW>tJv}z>UGc1y95w<dfY*veGNg-@#wl<4JV%afcXrQYUXfQG~SP;hAgHc$GqiY*R+C?bEZL*b$HD)Lj6m3dmirG!1C@XAKZH<do3|P@xH4&pxMW|+s&7)C60;t<YqfsRVMX{z*8wo}uSh0;#Vu_Z?sM^U$QE0MBjWUf{iLs4}u@Q*Iv1pA!Q7l<ZB&nq{FsQN_BUEf`P>4lJQdC<SgF&oDENozkFi953BBGg^C6Q#bSw$)_Gf7ynL7=ED1Zawif{bD@S(vsqjikY<ip0p+Ahi|{qe6v5Ovob=CSz)5#Avi^j3T0jtk#T{Y8snrP@vILMWUk`pe=~9w$+7VSZZx1Rx50lMvbFHRf>xmD@CkW+L?`l#SyWpElgolmeHjdO$baFQ&Me4jg7EnifE-O5~V99+A}e-L}Mn)3?`ulR%B?lP>f83(Irf%jigG<HKS6IA~iIY2u&%HnoT6N7%7;nV^K_s#-m0kl!~KKQdVtZQCb6PDI_$_V`2(6F%<<QVwsqkq|%hyWN68%OpzdJTVxtFxAe7iwl#_@Y$XP!RyKoUL|Qh3V;e;qYBts^RxP7Ok}5H=Nr-8-l7kwO3Q<U{GAc_Esbd+8LR8B{R>>IDS~NtJCedi2WtwQ(Dnw?ZCL<dG7{URltZb!4kgdAz)L5}tqS+|XMm7zI62(-OVFspcMNv{qF&QKzwkkF;Sq+pB#?rBxKsM20Y}vMktVYmd7^sFujKMZdMWaSGC__bK7ReE@MNF|oYZRLx7+WPW!y1ali3ygCg4&GC%@rES7~2G<z-<=Hr2{5xD3H*FBtiuh7K&M*jiND<WWkdO3TRaUXr-Bk&|)MiO-V#VMJAHUQHWC#%%zc~8d7DLkR%E+A*8IDDZk#h7X0e!#?uBDHtSlLmMUSQ#-cyxZe>s2C#VL-NzW?;LUf@*3k8xZEr=s%qZZMvzn0$j5fz$-QB8^!l&ac6ua?!jy4<$H%mGZ*219B!T2i;0mZMlUu#u?GcBI)g=~t%JjTI~u*PqvTJfhC6Y?CRB+^}x8*w%rl$`llpHrTa`MQm(rTUOXYT1KJP!PcNw>3rwe?5(`{-t20NU#)c7)-|!QT57flY)aW(qIOedO>EIbk!|MY)-ht$6{yGp#CVwRK-nuJ(oeh5ipEdPeq^4qH9XeKTPk~BxhUt)NT%&Dx!JK+3t3fDZ*!Zg)TpAWf&hpS1c{xop!&?=5vU3amW*n?a+8s+QBsAqim28$)S_$*O_@b&6}F9v$PrPkVuI1Jt%R{g)NN@s6|rWf$_muYMHP*{N4w6&5(O)23anbhw$c(`*S$}6im25aLpwW4Au)33zqe=Y)oyJ?vna7MMQ%mXes`w4jTJIwQ#Ce_$}w4#Q&Fjrqf|!Bsg~565o=`IR4m&WH5H;PZJDD;*rRMknoQK0ER$$7X||xWwT+BvMVnxN(Hm(f+ACt!8p4S(ShZ3~BV>vhu}rL6MvB@kvRfLXR8>Zlk|m<eg4EkatSZ|^Rtmvdlu?ysG^U{1sWz3MVJRxHL}J?|lEw`cDN&m=m4ii#8Zn~;86t`;jY53N#wBmdwmCWWn+&CZmc50X>amovim*mGcXjUlUwvIn$wb*OnQUrIsi|WBS7wr$WYN6oDXFk!Lk2}Q8BAKpbaPovQ%75LB-*wU7}%uAMTDrMB+X*K3;F%}_%^Sa<woY_47-PR1dByRgA$vZS(2k|w>jIN-(J;h^~y|wj0&h#UTZ$GKn{LGj<G7xMp31zY0tS#CYVu`gA&VXqQe&3Wm>*mB@o1VvaU1-R#=(Yu757)opg)Zdf&Ri>r=fLi|5}uHS8$!@~{*lpB_Ek!*?4CBTV;BV-_+B0j$0L*gL14M){_@yE2QnIctq3QIlqhDTvx)Hk%rlLYXxiIiEYO?ky%MKq;ufkNDUiu?1piHAZDJrp9KminK{-m9nzU1eCH&q>VF03{eRNBQhkU*Djb!V_49Zvdbi+GQ$K(n+YvVsKkpH3Xy<>IQ_F9aAWR@u&`V1_qiF0l9O3uXKl>N>I$I6jk3Si0a+$JM(eR{NGL$9GFT*F$gvbvI>U~5n~X}(L7dy4d3nosz3*kI%F>4r;9+}8`46wJe>cGc#5|idJ`aa?=S(L|'
    b'&u+}AbD`a<w%AiO8=5&qWD>vK2xKB=rK;=BWaOe2nL{Z}5mO=a>(|dh$SGZDrdI2umbDpJ3nr|F?IN!=#%e7YFLiU>)kdPsr5^pg_IylNI&<c)QJWeFiZ+T8qouaej8I4-7*Udf11Fr2%n1<|B6f!Hl$DXXE-(a7ET%o1DUrBrj_R^jb#+;HTX44JrZQ2ZSw6b-w!O~1e_gJgZ5YudzE<Q?NEJbg3eGblEtZE)LnNLuRNk<M%;>?2|2s?yC9OlQ1rw5;Jth$8C5vKS&a9ftuh(Atn_gvdyL>Z(YhH~s`khNhR5ZhZaD=!pt&=9hSNGPtHRjdKkYxiKobyJ#8L8if6S>9_7pQSzG##K6=Lk+K0A9S<V0t?cUS~Y!S#1u<;y-U-9wZh?SKX>vno*sl-PV3|&4#~D+VVvFz2>D^7xU*8IULi%WO)6-N9(U);EvzJrq|)41#K-e^KvHIs%O7@XCPEsTUMR&nz9a-`co6(zkTrB^*h9N${w*98$Zlv-TTK({%QHC_nd88wK0Epu}9B5Z<(7;v^;0b`*6m5tmMo-8TPq{b{_?>w|?%jxMO5ksv|DkMfl6Tww~`@r|YwQ<KNBsk)ip>=g+$~aAuPymUx2Pvhw0A)uMmTGAaIgd*z>nu|e*J{B(l;Qf7Wn$qoVu(7A@VY&*Vjy*K$aEtV|Q{K`zVKoMCMG23}H_c}j*b-?NOgL*eT&vmGxz*xpWw1~~9vLzXYkgFJoD8zz{Vuvizg=KnF;vG&m-_L$>eqj40DfQ7)Huj@tF^b87X2aSYn@&5cfV1?51XOu}U9GH{EcxBG`yB+H-Dy~nvqAfJCAqH4D;ma(f{d(l=Z^}vE1haTCOS2|w%p0In_{|F=Aj4GF4{^vt=BPg2+aGn%|b8~1`6aG+E>goUK(Vg<nY!Rm5V-2W*>@H_c~-zM_ElfTACzP$frhy5@$q=x~mzJ6Z@_c*+T;|CC9fv%2Swr&yI4*@YT$ci3J#xr5k&=1321mQh<pRL^CBtNQ{dE@vnOAlVpg4CIe7phDC!VD9VIsRprti>t{k0mKCL_s#Yx|hPK5;X&GZ;ipx_ZXSU-dW4m3tLe`QgV*a}5)J0+$p@3r+EX_5MBuo^nO)YEGw`jC!F=c+;xiN^7Vl+`E%w|btL4d^@C9-n5^5l|9gqo_cmdI+_TVYWb-mTd(NUfogDGeqGOo-7*1gM)Sf|N;?VNw@e+Yw}0l+2+SO;TL0VNtK!x|46Xd#?9vZCJ6k)Ky=tb869VH!7~}c3?u9YHJ9FG?h%UBlq*$(%Oqe7L(<=B(wy~nX*XC*sJ<oqgzE{jcC>y!i}nXm0g|PEupLl`pTW8USua=n%2cjV$rc#NVcj>n_FMv8#*>0VVyFWt8GI{wxewMX4|Z4Vu}fCROB(|j-zOdA!x>msM}1o$+T+bx`KtVXxmX%+eF#17S^;?tWj)}YhtL{Dlt}!X`xmv8~j|=qhhs;ZLi+wHDcQ<GMLF$C}nL}ti@|$*{quttTs%-wn?>(sisY6)}d*(h^>;vl{C|TJ=!*mny}58w5HXvio%tIK|?6jf=tTPYRp<{#;mu)x|FIU(-9dGV{hKNQLj#8BxEHMLr~q;^J~n__~enPl$MDKsMC7ulvXupwv7^oqZqYBR@l`U-;eX_rF_{F7}+G)w<BwEO|onwC`)S85@yv+({7kiNXpAWt868)rD;oIc23bM*%f_~c2jCAVw*x{1$l~Hg<DH)v2C$Yw5HLEWi=KiTR_&8Z58>bs_O}CD;Zl}TviQtZ0N$NA**7WD+O$<p{-+OF(Xk*YS^YI!n0*z8&QhVMZMg4a*IhDR2yQ5u)`&Y(X5PO%`KTDGgC~nWo9LtEmqRT!)R=&vP@|f*sRN2WW~0ki$;oUDAh{ItfHG|TW4z;Y%5@v#Mw})*(oikk(%3ON;aZf1zN>Tg)NCz+SOY`d7;>t*tKkGqhg4)i&)!ja;`}t!zdupqS`eHYRVOqBHPYvZ0j}~T0>;9q_J#8n@Tp&+bs7{c80}f7PD$v+KokRl-MYi4Aj|Ww3QTVM$~B7*)+=x)nwFELA8q7jcPX5#Y-aFZ6?LBXvw0hA}O|0WV1DGk92!@mTP&n%7awQq@y+zRVJ@3xkVW<OiH6z3oz81P#Pr6!dT5Hl*X9^rfNhrpoUZkV`*ZNnuHq~v4y5dwu-c~Sld+A*pZcirkL4Hsfsj=s-moGZH<Vnv=rJB+EUq8#4U=pwo$Wfs1>DvQHo)<qiW1*ZL0+<R?OK<Vk2xzV^wXd4Mxh@AXQDG*h^$4(X~r$WeANdt(4R?6}Bm}YA}}BMirZDO{-$HU|Jgp+N#=CvthJ}vQ{;<Bw9Anv|_Qgh}O}n(i;q;CaW6ImZL_}Y*vG7O_s(etXhhS$)jSeM3##~MP{K`Q)v~lwiGg%F>Gs>Lq^jUAex$N!i=G*nW$>ow%UZHF}96pu^VGXkxGh<W>p&5ENHc&psFyY*;y>vLlW32n-;{I3t(*%WD?nhrL`EXj8&+h+ii_%D#fXot87@=Ek(A#GMckfW~#wPZ9_{;#<4{hgKZmV+Kr;NjFnPKEM{XRw8bHf477&DNttFTQz(gBy1QbTvu$9sTUVOnNs*M=g$OB3)M{pGHr0ie%&b-@%_C;4tj$4NF-@4JqFXamwxZZIg4#B!){JE&BpQmvX=11}ZA3w=V{M4FirBW6SjA9A+eKKmBV$;LSSuRL7GkKzrfVB)RTLX-Mr4MnGSF5PwzS5kpe44^SlKN_MyzW_#bS*`u|$=PY-uXRV`?bdQAR{Xs7i#Q+eo6a$wdUzt)^sKWUQhXQlzqNN@HwVP}R0lwo#>u8I&ouES5EmOf3~+)SFnAX%w}wTWT7$eM2`zv9?PZ!WC(l%3A^@k`ruH7=+e?R>rhjG^I6+Vv82pEfx(%lUpX%Mk#2qZCIjBO2uR>P+H0%t455a4X>uI*v8j6qTI1vBV%i7Www)AEv(6lGP5R%g4VQFrjm_Bj&~KXoz1#z)HGvkR5Xs3xnT)5wh&QNBq&n0D`l!FO^TydBWh;G)KO)VER00ji58NU#r~*vETYo~$+mTrh$zui+DK8R%O=SclN!{vjiYFrD`c#~*eye9*{f|J+E|LoX|gRQDB6=nrG*hxM2%Wo1qLf@rBt>ytxbtG($8VK&4!_<)NNaBie_mWz2`&1rq2Cszb<n`7A%C4j9DR4Nftl|*3oLkY-FP(YjWgcQH5r#5>P7ASw@tKD@AFfL}J@eYhu*E)@Yh2wy~OHWhInE!nWILY}J_Tn1y9o8C8Oa!E=<)Sy{SPFk2<2X0%w<GMQ1eqS6v}(iP9bP@KTAg2jhWtVEb@xkxCbAtYL=%|$g7-_JP^R%#xjbz8~#9zd+BQCns2Z0Wbi<y)G$t>(qG%NW`wRugIxz?x>$O&aFpd%tDxyN+&*UCGp>lIM2ov1Z)cvN4L<D|39;n?!7h48W}T>oAfrMV(5lISeyQl$b0^SgK#slD3VutWV<YskLTT*mNg5acZ_PsfMvrG|4u`(X_Iqiup0gDH%pqDkey1$fm<E0!ubYG^L{%KNZA-X-#=oNj5hs>5Cf~OllTn=W^0Sttr1q@n@Q+?#G8I^Ra%RS^L?>Wnrr<h>;j9N9%Hk$*ErJn&0F3eciVqcV%trWTe%KCAWe<T;Yfu^uBV<oLW>TRICw2T&iYi3mL);1j9jO=AGP*P(+nD>&S`>$zpO!!*w$mnN(IJ&G^^7&~&9UDrB2K5Ud7PEGoFd(6I#5le<DJ>4_s{DAYw86^e}<h9nJZtOXHGp;SrD9~umiMl4BQToj#MTc_tK=L?d+L+A}RS(vH_fTA`ru~^nIeVd7jq>~ks28&}*kQj`gO?46=Y{tfeQe!4FF$qLeQzbH)i4$dt{A;oK?_N=2Sw<E~MnJKya<WMkB@^$@UVYu&(wUP{hN#pUO)Xnm->WxI_Rh3J>s$G_mc;+7dn-S7Zb?sh!e*_tYzbjms~NPb6wOLYZIooNp<82C1sXsV8Z|{y#A9J9BSdsjsBx&tVzVgCO%~X#7K$3C#TK=Vt)kmnDp|FStdecA1*}$DY$!~k*sZZ^MOG;_2%AQWMXj-I5^X>lqbX{kD-@GfOJPdIVz$x*v6ZzNlCW)~8%4BYgJDGqX-9Fo+azs6{f~6sM)?k~6}H03s|6T;7IbQCmf2XVOv-CmO0X=ODNT~qu`E*%rW+e<&9D4w*DXp+#U=h_zty*!TAD5YZp5Lq_f@W8Q*HgXz17+iVr|DAcIR{pt;(ymExQ-}@tjiv_Ha`vl4=8KH5Spe=QS4CtcoI)Q7jWAN<7vasjD0JGjwl@b8Jz4?%LjMMYS5mv7sd`sI?kmZBYRg8<o2;SfsDzw>A@P{i~{GgqYOK%Vv;9+9L+P)pD9LWj4(GcB0X2QfP?VC+(U^Y_7_(YBn=XRAWnM#I0s(OlxXp)KRM&Cb1gPMM1R&nHIsbBCRIcEN{iNbd5|j6qFS-y+)F5DPvKh#;c8;zb?5`6HKg_za@>h)YTRX3AQ#POwd>A;u;e~wKP&#+RGyYSuD#<EXtsmrcJ3fOoa+&kIioF%U2}JEgNFc$~FyYNw+q+sT#(`B_)kUOJS9nQbTEDE9SXW$Vnv{N=*?K%PL8j#g>&e%SN=ADx>&aHVu-L#7LGTnHtS3n-PgIv8#OBTl-emjhjiV$z`hA*rl3`%VkSp5RwUvTN_&&Sk{e=sw+m=){_<_O&ZkAnTlbO$eJp|g-VS!wUSJ;DYGkVC0VhtQC5wT#)^$?8nSCO60p+Rnno)$ObpSnV`(N;wHs|ws*<IXY>RAJY$Ytzv}(cS(MoA+B?=_03`uTln_|qST1G@<R(9repy}P4nT@*J6(p^KY*x(4Q)N}H7Sm#xw3^m7S_LqsZK9gk)f8>Ag|!yNTTKICY?j8hWfin+O@(Y$rZl!Bim_<bl-n|~irS4prmZy1szjR;Y-3wwA#9~pwAcx-Z8j;jY+Fr=(>7`Zm}4t2OJ)?d&}gR3wHVmZwyLphg&JEm7{wcE$ug*+l+~Gv*|jm6vo=atqh$dI!iJGeTM00&vVmEtw#wTTAzL+VOjc86YBd?eH)5M2wkexfZBt^Z+AyjZmN8pqRbeW?OH!IKVzs2$uwgL}*tN8x*43J5EHr}IEsB?#E3FZ-%|)$LHEgWZGve90##Uy@8Y!waBHzpI>us+!Y*b>4Wg^$=x<fX`)LR(R*kp{gkx@p)B%|ltmffT<@@f>5QJGf6YAT~aT8l}x(8!kBwX77`DQKCtk+qB|Wf`R~*rQcsHd9(rv0DRSTUNtmH8fjRt(vyVVMf#nV{NNqHVvw_B5G}rt5a&Rtzgx&Eu^fGiUJC;sM2cLEuxD?+Kppc(QR1TF;XdF%1Fw_*(*_Pn53AkB$R6<nwGJ)gsC<xl!l{NijB0!T4u&n#2Gb2TAFGsYZ)<FQ4%DGD`GTl7A+8KMW$NZ;i@Tu#hWs+Xr$QA&hG6t+)8$Yg)&)3-g31oEhx!hHY|^`b2Dh$6=|upB}}ByMwGnf#X}9RhQF1sDxx*CZD_Uz(X(K-Ua?17rn03mv`wm88kw{A|2xTwX)>57w8WZ5mNjiGkwICSLRFZFw$+-nTWw5#=W%OnmS&VBO37vkG{)JL{Ata(w<UkOx!h)XW6en^re&IP9idvK{C8~CvW(ISF&H%3OBSZG)Y?m9X0&FM7D&`ZrkX8GwW6$=tW#<tZKT+$VYHJPLoAghjU>`3nWR)(3X(Pvv}+Vrqf|^%kwvJ3TP8A=kt$0jn6a588Z!XMRT?cDN|~u*8dTJ48)A^u7BehZ+Z6Kcizd;HV?c=%7R9PSh?y3WBUSwO7)>P>C`&eMhK$14(h_WH3XK}YQB+ve$~6WnG_=h&h)kwPq%viO5=p2?*&!@Q$Yc}=D^Xi2)e06oE(*pry-SS7Q&FiYG=y5&G>DQ)w#S{x5@jJZ{oT^AXy@(!9rxW%irZx}iDhj*M-`jA;a+XD#MOx{B$&o#L@?DQtZY&mqNyn&!ZD^b6f;c}Ydg0>Vo9bi^Z&cXX;MonT5O7%*?qdXRB1*;L{gvgw%n0szQ6bHt$mDwUwZ$)Z<dIX5Yi?R6*fYanQe(tG>E{=$wd#;H(M!+DYk1vQnNCf6_vA5q*~ZoX=X&K0V6WAP{n52N^Hq(g$=baQo^>{jbgJksJ5(WnA(kI8jTt<X*QEvD2B2#SvFZhkWmU&teaTaHD)Pj+BLClsL~47*;^7ZZER6RY*Q7nN^DleVvMa#x)^nvYHU*!*sX;q)U6h^R<PDY*sYW{inXCu)v%4JHj`E@Yhg8`X|+YQNZ1i<O}3USG$=`}TE!WgXtk{sqb9;&sL2pBRkCYpHcMMTz^$;BnXGD|Hj7#<Q3lbiM%jsLV_O=HLnxVS6@@a^kShsF*4UvyRD)A6t+j1swk3fqRbfggio%*(BsS4e2G+@H2;^$htdm-mva4XW2GnK}5;m=<Q*5IticyPNjg648ikMZ5ZLLkH%52rKO^8@gL0dLf##X{Yn^P+pAtGu@u^Se#YBtpxHpMVAVX;(HV_?L#CABB%VqKzJHbu6w#@_A9<+{Xekg6oxMkK<uW=WLAV->4v$u{?P4N140w#L>qMQGY0suZmrXyvUNY-p=dv;|4Fqhi{PY+3_JRBECvQD&x=V^t_)TNSaHYa7|M%V@U7mTaboQL8l@DO*Y@WHbnZl12#HqA8U@t%{751x7U*q_#sal1LdvMn$BlB&5v}6&nyecHFgJ>ut)RreQ&%6G@P36H!UE_LW@7TOpH5ZJAgi0vfi@Ci!QPYZh2aTTmv#%p^#=t|g;FYJ*f!tVK43Os)UTw`QQylE%cMK^bEjHhf0MOlk#UOw;;yHtTI08rYyUv{uH7+xTmnA*n5FYLjCdK+|ZlmJ3FUA9#s3Do*bP?=mH5vB#4I4vx0eNgHVj(e9&lZ3ioJrH+S8&Y4+Q)NAdWozB|--}-0!SZ_p(V8{pp5IeM;A!MG`-7?D}#iWWgVOmX7DkB4GOs~4-ii$H0C1#Rl8Zy)>v9{E#$uU?c#bQlFu^Nk5tXego)s1M?u|Zai7K<gVstau!ZKF}HR@Ke6BWzS{Cd8UDXw{^xjZj5xQ$u8I+h8@M+7xXI-L}U}Y7ElBMp23y6<I448)C7tM#W=ASWInFRxKK%Z5vUDs|svVnwdokRuqX?#)`3GsM85TQpT-{#7&5p(qbsBWWX$9Z9zqpt$yvDC{`(%MyATySfaB6l%~lx#En8*1kIGRAg!{Xh$$zKo^t{zsYMEG>pk<j#?F)#w%SoD$*Lep=J=%S&u6~f9_h!i4X$Th9J{-%8%s@zY@2^>(E*~3FV{%cnXHyI6&o@$_0<Yiip3jbELw`hR*KqSTTxN6Yekb(l1WXPn+X|fZCWg{&;I_O-#hzzzCh7vvlQE9Hr1;Jio;nln>NL@lNQWGDJw;`i%D6VEVii45@J?mirQwx!%0Rdij5Ri7Q-ag$*4*wh8Wu#jIs)wQe=@+HYk%e*py`&N+Tv^q_)-lF5KL?)-g*NvNBBxY;C2l_lZa&5s*eO8BTw=bkE*TJA^7pjde5?l(m{oN-&EROw?kAEv(yCVzw(YCb4Tq#Zj>Ykx_#cC1RMEvKlpFG*nhGRyLzp*tHoktxTp<Y^oV7Q&Sp*O=2r0sv<ONMyRPaEtRs_R?}j(C1wjFZHrV?ZDNhBjamx|+g57LvW%u`63t8!S~amo)+$zQv~4A%sL5LYjjg}WbjwVGQLtE*DAp`$DVoJ8s!M3vg4SQ_ysgY_Qf(2k*;ci+Hbt;zlx$i?WXo$18l<C1Z8WnCYBXv!1%e_isK!#X6)84Uni4FG(IG~Aj?ziYdf1AhF^I&~8nIe7wk%{LXx0oAn%gpyR8%an8$@Z5V<xerx8SRCsAyJ7$rjXC`z}e6ju^3DZB>jBJU)AVne?>jedR89CvjF06oVuX@=}pvgemGuFu9j@;*(S+Wn|ThZHoz_HcM!tji}pIB3jt2Y;0>3R!d^7Mz+;8ZHmm)$`UDAs1Z<Y1*oDlTD2zFDK^*xYLcyrOC@auNYicQ%L4=x2*y-O5)hGS%4$l)sM1UtB8^e0n_417V=<~NsAXB15-6)=%&k;LEfKb)(rZN;*xHcVtW_HkF)~_~X%@zqq}q&VT2v&GDN9C?D8nYjXxh{@l(v|qY>0w^YMc4HChK*xRW)M`qZ+JRQL(IST2L)T7L91O*e#50QCkybGO~pkBC>)+w#JNFHI&xTXof-&w2`*dN1K~#8(7+GOwmltQpznd#**B&=}=$$|J}CsG_q?J{iV8UAh3me+UBh#Qd$~NMrOsVTPbT3GM3V|gvO1iD7M8$tXA19T1=M2YQ>a-e%;Jijj~0yi(^|QwM9W#kdg|GiZ+u)up3gg%5ABbmT7DfGO}n$qM}Gb--}x8q_!-ZWGahftqCJV85=@tV`9`>B~h&rV`U=$jcVzPXw;i(S+=dIsj2qax{vRj0Vzo&%?8?k_jXy4Mz&_DgckmsqM;zcsHDi1B!x3fv85^#VzyY?vYQgyWiqg;Vw*M=t86P+TMeaaOtOO#vbD8PWVXdKXtr%yMpmZPv5Lh7GO<ml7S#=*8(F4dNoy3gn-JJSt7NFHwWzjM%4Q*Kwx-6?B%o}d$}?8VWnipE*s9fHgGIK*uvLp|Y%tqQ7*bfO%{HXXSwNv#t1_B`TWv~WmL;qt!C511K_Dn)V`|xGH5sbPn<aumwp!Y;wx-Cbtd^>oj0vPoCfj~C<~5BXYR0l{qeZr{qf%Bj*tWnys-m@xS}NNX*u_S*5o=>xSZzewjgjY`c!jH0U`uSK0!@i+u~-Ra6wFgFrlw_MW~Nj`wxZUPT8%|us1sXRV`&wO83ijAmA2H`TS9FmvJIxxwk?ZdF|`(q%~LjnHL+t_ixIX>XvJDJV{2;_Wn*GZsjZf)7?id`wiUK&4MrqjL={%WwU(MpX2i5YNrjoKDUD6CtX9CSirB1ywTn@$MUAl&2$nTs0~KTpl@w|)t+s1QRtm<_ifbt~jjJ-zifpLblT!sLwkp#U#bst{GbOeuvW6rfV4|r?wi8)fD`;C4vMr*Gv0GZjW~{|wx?`<I#b&13StUiNmTF{x4T@!=wAfhI(hUrRn%i4#sKS|9MoFnjtrasHSlDSsvSuP|XsRgNB~;Bwl?zI0ZEQ1HHCV>fVziWNK^WT=1*p+l^4q4yv8pAS)-h3}H4$W4qS!V~MzYGeyCZE$wl!j;+NNzAF`GmMQB-P6V;0(qg4!0zwAQB9&5&(Uv1UsoD+W;6vQ>uG0cNRf8&X!qwAQNGwN|VpfvDN3l+4P>V69QDVzfb8Hr0p}Q*5M+RxwzqP?}R^D%r9PrL$zV2C&&$MoVl^DY07=Z5E)VC7BZ`u@#w(8!1JxRyM}Ai(_cD7O|siMYNj6sKtt-M$}j|S~VJF8y1ahRLc@sEWk!&OBpqZV<lT+Mk%GXszIwJqDx9*kg5$^DPfk@EwQ6U(P*)>nVTCFYPA~Lix}G!kyz5oV%7yPtlLqVjMcDeY*TAR4ArY@qiD7^HEe4Z#;Q#fV`FU^iZMY^GHjw+Otjdk4Aj&%Q%DjGwx%@!S+!$o+iX#qn{7-|(=w7Oj9X2VwieS^D_KpUY_lm_H8xhkS(v89Y^hrY#cc~}OKK}(*#l}O$}OTzl1-(uR?!u(Hd`faCdyXQTVb_ktSLZH+g25u1#DVTv00jpK-yKCMpGfQFxyG18n!DoV$y13QA7wzvo=7L5+y>`+Oeo5q>45&Y*me|5^bqA)XQbGZ6vm#vW=ptw5eDq+Kf;&ZMLDQwo^4_Y|3F+C~a6PZ5tM<Es6|A)TY}~t(0t5%%)+ft1+k<MiexKYHTZNF^bG3vsTSpD`K!v*;$nptZf#fRYux2*rOCy!fQ#fTFIK$iW@4Vwz8F!$%wLPluV+?YehvHQL$S^tp<};Em~1TWFr|xqQaGwBUVgpqNFw}OsLw8i&(K@ENelmV{MI8n?}})Ycirz+M!zpva4h^+OsBYQEG_QV%j#bMFz5FmWraVR@l)-trZ#q*xHJ;QfU&6MQas7ts89>wlzhKwzdY-SenMoiDr$2)@2kLvny?s*+VL@P?Ac^K&6qW%q5w!R>@0cHcGZ4ZAG-%Eu&ht3uPADB$=W$q{&RGHmqpUMzn3Rn`WTJ31*`;Y*tFf(4?}XBNZ|Y5+oTZGfFU~(P&L5$V8(-5|IT;W{Q%S%N3-oSWU5wQ!JZCj7WxNC5e<Il*$3Hg()FKl4BY(4Nzr53_%ndMQj$av9_9KnPP)MvuZ6dm7^M=ENewYlSWZZpq3GaTVrZAv05mx5otAvWYYv1HWJB}1(2E<GYlppMhy|DEe6q|$&I6Gn`$bev05Ok%NoU^D@AM-3Sh<wBSnzW5shpSq_Q-|0*DI8%8Z({h)CNMf*3?4gG`DTkwrw1YDm(S#x0X(A+bpqWgv<fCRrn5h=!4qVx*9h1p!Q?$rOgfg+!RKFwtUWDM6%0G(s4ZS*a<TQexRQnXMFH3|cf9qZvt>WJzqM(o#w$lLjJ^k}VOKU;@}QDAP%?i3ljs88#%8F^#G!BsF3}Yc&eR6||ZtqOAp@jRvwtENImx(V0mGqDG~R6llgVkY$VpQ%1&tM8d)t)EfvIB^J<#l_`Q6Oq4{mMI;6yf(%<|wlxV+MX|DI)fs`c1!^s|CN-qijZsXi1&c;4v1*FgG%IaQKvr$F16JD=g0l*2H88Z>P|0mZR>avWVw($M*oMuOMPq6xj8a5mpxD}!%59=64Mu7xWg7*xSlY(aMG2!30Yw>2Nf_HjVl5C_Ef%P?S~k>@!WL-~kfg<<8YHG^D-#+cMzTpV%NryZBPJ73S~O&%QL&<;+9J|yR9eQ25n-EXq^*l%Q3kaZP-SW|wQSVYvnW#rwj$Xi)f*a%7O}NZRx1i>X=Iv3EeWW_jj~w6qDF&iK*mcOXtY~msFKlZMPiLW38MfaYKo&q)N5vKkl3vew#L!1qM{2x%$OOqMT;6Ou@<q7fYys<scKL%u%M>JX4Q!rHY{2)n`p8XVx+b)QK}J^i$=C84HRgIjZteFG+Hf2+ALtk(P=G3u?dY86%<ynu_oFmjFm<UMzIqMMQmFUVks@77Lt<@vo?s^MyV=_ux*PLHcb>_i&iXDZ4_HZqik&!+Zfv$7SXCA*w~|5ip7efQL$r5p<;y$su-p<Fv)C9TVqxtDBDtPMzm^+T8#xpjB9IYBWSI(Su_^bWk`%d*2c6&0EEg7s}-WwpwhJ4Qz@%rjIF2&YBtGGM%qo3wh5{z);0u8Ns~!rqzaa!TNYpzGFl@=8jP8c8HU<GHDx4{OByWF8deKMgJWpM(qh3jZ5Bglf{CcI$jwH@HB}7~qeWPYNsD6HHL_a8NwiXHCXAI4v_Wl2VI><=H4R%@Y$nBRGSY2Cmc^1-YH6{PYBd_fY*bMZQ%hpBmV;Jist}7stwz<0M#UQ?Xi5l{(AuilO^amNY*n?Yf`eAfR@qx(O_jD#Br>yQVI><WnMG_^+LF;iV;Pv+8!d%u$uUOC#I_MAF)InOg{n(N#fuwhG?f%a(pF)zsM3^M4WzXijF#Cov~49C*tHflMwHZvP(`t<R+DNhmMV>nQB0!7icMLFB^8J)%}J~kCJHS^16I*k)-7#{f~`dx88KMRMpG2kO(IIdnub=)D+*&#nzm}p6f&BPs|`j~1{B2`QkKY#s%;wrTL#%i#bzkks4_|^Ng5E+CW@J;lT?<%nwYFBVOwEX#bZ<^%Gj-wWK(U5TU55IX>8eBBCV(`fY^;2DXnT1lr?5$Hp&v%#8gqN6-l<EQBjPRDvXp?HmInoHpbdDMT#s@RTZ(dip^P?hOBE^CMB6hv7)hIO)}O%sx`L8v4d@G7SwA+qirP^ZAmh-Wg4=!Nrh(8D8{Ix5}J*q)e;yiY68WqZCc4~qN0s#RBF+USh1sMtjuYeHlrBU!5EpcP--w)H5Dlpu|~;gEJ14+iwUzR+eJ)~6I){<iZziiX^|#LK^2W^WuStwm9tRAZL+mB8&eZh&8-w>ZDVMRS~l3$)(y3@Fjh517POIzOf6B3Ge{+ki%}XVtZPZJuxuJA#f_;e5*tw#DmF}QwHAtOp)6`Ksak-w8$oKLRTkLVBGxp`XrR`{w!~~|D6o|>iqueR7~5isi)gAWYZZePV%o7mp*2OQji}ZvTGVZ(YeAyMwu@#qTWn~?)r%F4qLPSZl1-yVgqtlvFr!*F!D==(${P_BV^NKu#fpt%RAX#tqik&&MrzTG8zz$mp|YVcVIyRUL6n*;8a61XwGkNBjBOU!+SsgG+ZCubEwpIb#w}>pG+4E<R9i;YEwq|LRTUa7C0Mp#RyDCwg-Ir}HY}SOv{9=SY+DU6ZKAOhn@co`P$*QDwpL=xVz!cLk(w<<trAgU)RL88#f(!8qircsv{7tE(pa=blNK^+GEFuOX)O{4EE`c9YZ@yS!D|+iSg4ZQ8jMs$7}!ZPnvF7zR93WYGf`AV**2uxNhPErux+$z#8k#qR7ydp(N##8+i2L^W}4WuO_Nco3l=PGsEsHVjS-Sa)g?<bm4dN`QCf)66-l<DO>K>hM#M>~DABB%#w6QCsWzg*ShmTHMkLXa#kMx1X(^gOD5{Mp1x7Z5YBZ6sYB5-hM%E~{BD7kfii}z+jhP_LV6lxwAZ%^1SlF^sY-<|E*v5=WstpmeL{S<w6k}r1woPcGNvvWmj73mdqivwnn;N2|)f%GF7{<(qtZkE6#blzg#TLxkW{eXynS*Eym?|PNk(xw^p^yQRQAlbPC5oA|22r9-Axxr;42=aajgly|O<2a*(n)M>6&RFL1V%QB(NU94nAVCkS&&Vtgoren8Jj3sC=jqSRyM4b#jRqoR7JBfXv7r~ShXZnQIyc6G}<E;ip5E^f+!ZoG*U$tjfBAz3AAFSVUkufM%j@@in1jXCMYHZVK$6ngs9kIgGQnmNF>U|NhqeQV?}Ih6&9lwC}c%oq_JYGSg9&Zn+C>8j8tIMSh8#cm4cAWB22`=C5#bCia}-(WSbVi!6HJ4F(wj<nIg&<iL54y(3pk{%Md||Gy_4cq^+@P(pEM!V`!+h$t6H(3{Yef22m1hv`Lw@L`73Vi~>?7X2VL8QK=atN*GO(L8enANr-05iL4e;WR)r;vc+PX5lN)QsIf+?F)dPQFa@HqYi2ejOd3$IjLgv{ETTkc!HW`EilbPGq*O6O7;M!n(Gh6VMpI);X@LqV5RqacBE~jRQdCPtje}|f0Z~X~r6WkKl!=k16KL5fkdV?s8B<7T*)0{6$!5t>S_?+hA*j)eNEt~niKH<TY*D01nlvI9g*L`0f&|o+B3gkM!IW%PO^p(56%j~OVIwvq0U1O@g_y~NB1M}j5^82_$(BhbG-4?W0%+L68zG}nNuZ#~At5FM5fv1XAQDnGW=kSTF)XDT63HeSF^Q8YNungO*((sHjcGJdvn*;$85JZfMHm>QQUub?LnbycWT+aHZHh*d1Th+9Su$8OMkNT6W=v$0Xp)L4re@S?29i;rsR=Qn4TU01$)g4fLuf*&5|(OV7RX7eH4&(!(nJ$R(g9+VVqv5;28@(Kl7>WN+ES{eF{!D6TMEr3MB54|X^AFl5k|DlOf6!?v062zYf@_(rfqGLOpU3gg(*>EW~@ZCjcBVFO<E~v&8ouK+NQ>`X>4X$h}o4u(^6wnYAT~(w5G+j&8FLEti-ZIW|FBEZMIpUHBd8AtX7dV45mhHi6t1cWHed`DI^HiNoj0Fg#{@oF<WhbZ6u+K45G_4Z5AjhSeDk26j2#N2AOQrO|h~=G{#|;n2RZBHWJE=qL`a$l|)l0q$wgpNo0maLlKllqKwTEvRRmENfcsIjWY>FU{Ey4Ghu{-7{*P2n`;J>NR=CGYAQ5s6c$u1s4GQdLA08wlNixjEmJL-OGKFq36#v)OsX{|$i&MwCZtSNMlxz9$T3)`nxd7WqiKUCfX1=3Y7G=<*r?P(XtA;ulCiOh#>OT#N@6rtN@F8cB^stSEL2R{r7>u>Yay&9LWIy3LRd`+l4Q|J7_=5<jT;EcGZRd)Lky9Ti%E%TgCb>&q{5REAgsb5#)~$f2vTB6vLdDvOJ-@aDVZTCrYjpoRVYld#*MH|Vzf04rIOl++hL}XtZfyF(W6uZXrvPgMKse)!vU!VMVU=Bk{~9e$uWY`krauM6wr!LmL!RkR6?dK8!!mMH6d*&i!iYn2(dFv$}+JbqQfji$_fOLLrh9iVoO1`G#bgZw3aBwq}IV&HpZhdW;7c}%s>WdF*2G>C5kIX(Nt0<+Cd7S*hMVLjUi(tRK|%l83l}*EEyD#i)u6t8ElqKVv7c~7_^aO!dTcWMxw>BOtfnilVsE;HH6d~L}NtF79&`Iv8brAV-+bHHI0ojvr&z-Q2^9him|peNv)Ew%NnwpDy%VEWenPw%~^`rT4b5Fv?#2Ys@O?uO0B51k+M;23bv%$s@W;BA+oBaW@1J}%$91|irZ>qWVESUGgD~@jawO81!`)|SxthoW>JZ4u%l&TYHHY)7O_pRqbY?pNwSp9L8vP-wx+6T#!$^csg&DQFr#flQw43BLnUm@MX_lr#f`0vwINI^ZB4YYv0GLO%*j=aTQbpuSlTV3*s3+6v7<)CY?M@EZDU$BC9$;@jBI4tk+fMcwGwSn7A#n{#ba326<EY-8K{hvAzKNoRyL^CD2)~>Hj>4t(Q1gcG+PB$DK(13n;0V+ny@QlZ6q48wxdKsffW^^+ZLqBsMa!SB*9Ts+Z$1~HlUW$+D0u|l*(+?u_lWZMyS+mG(^TVwpMJVY}&SLTFg+|fi<II+R|9oHAHGHjYVNBWT>r;rkYa8YQcgmk+zbg(GfCHidrp2jcjcaS}4ZDAZ*GlK|)buV@lWv#aOXewhgdG*xF4RHZqem$deVBlSLJ!gbgvHCc{>2lvG$5jgv)y)-kkd&}w9DDXp<pP*%!gZK^A1sM{DdQkDx;RUxrR8KTJ{TCx;qn-n!NS*eUkMxm>0DYGkJT8m?3jiNMKEn*~UiWnrRV$H3wwzkD;EK#c!8pRsewl+2`gJ{xilNN~4jTqEz7)?=ai&-(FQKnXdY+5Tu(W*-tDu^{2)N30?#?i5>8pf<pXxcHW306xc+XkWySk)F2Nwk#~%(g9qSldx!Z5k+}6qcD$TNa{C1t!s;rdcB}2%1VL)RJPMG*MuQn@O=Hl3}wGVHz;ln^?BgWZOn8RFqQ-6&8$?#582sjBI4tC^T3iG)ZbIL?dmA3aGIbBC)nKZ4_;REecyQ)B&W@6%iQF7-mU^wn>p8tTQCSjVPr=8pa8vK!IW?ux&DC*i0Id!J^WLX(CA?SVc@yv0%h0Oxj4G#w{|brr6lbO_EC(3^K-|reM(}5w?a<Y!!<|u|_mwNr_7`Vo9RHqb$aiDNQRHEn?8vVv^C3OH7!XZ8XwEC<_M2)L|x(Z5An{z?iYE5VkdoV#y(h2!t8}V%mVF(3(;kLP{iJEfHwNgvFy`D5$K>ki$r@7%`1TsIv%?Mv+BG#4ybwixX*#qb#V^L{f&MGB9B=MucR<%0iJUS}bM}V_-Cl!jWRtjkd<d(X3#`r8Q`^K^7`0WX)*CnMsmL#7v?zYBdJRTMSrXm9kc%q9t0kSx_m3Eo@K~wpL{ss0z%W*;$NbQEilLsMaxKX=qkysj@L`8&S0tV^N}j*wk7!#<MbNqAg<7YMD_M%+O-QRU~5?G*)SXGa|78ijv07lx>94g|TK;jf|5bLqSkjvQ{(|Xb7}wRM^`nkrOLRC|b%ykx*EKvm+#94A6!nC1YVE+Y({|luSs{OsuA6X(k#{G%(vmNoJTx#8HaI!6pqFm}oY}D;1MeRS8-)*r?MXHAzOST1=6#S~0O~V#TJ0qSX~eV$mBKH5w?kG?f;qn^CCSV@4xm8znG;sSTvI4T!XAHY$@w(Xdfqv9W9+wlQfckj&U-i!zHPq=O|Eh{aN5(rCt-Q!N%P31ONH*rPNOCQ_4ZStuc7k!=cUFd8)!B*~K#M3zm1St&Mvkj%p*Wf;_oX30{sC^88~&}J6URxyZ^ShXcknhimsqS)3m3~Xx}jZ|%7ENI&p*@a<cL{>J$$)%YAM42`*sEvTepo%Ia$q7-S#6>cqN|_XhSc#$-qQRCSsERRBX^~@M3XD<+$w`$Nr88<PMWr(~h@%@)MxelA#8OPH7NXeLLkVgu%7ajnB@szdnG+EPD6=CbO_~}57QkrInlVsihRLWkL~07m(ruF1tZbA>iKvP!X-d*k%xX%enzCbP*xD$>lmwL+$wZnqq@pt-%+hRC84}U5n-NGOG?=u>BSKLSY!w*E'
    b'QK+*rlSLF&lFb;=sK$b_md3HRG|Jc_$*VHkCZjcy#-UVdY*C3eD+sJ>WU*5QZ5ou+r4bZsMzm<OrI{Hujf%orgIgOF8&R4`v5jcaV^)ebilQ@38Z9(IHj0)bT3HQ*3o$k{mQ5Q-%8^QqtdRkUrix9njHaZ_QbyL(HK??0TNc<V(M2hdGMj9bSgdHVW^J@&+fq%oYGX2n+bUCAWR*s=Vxp*FqgzI*qfxdgwxocF)|E`zTQqBAqf}9~Fqy1vSk{AML29VAqit=AHj0#Liy@7ymNizzi)ATF+M^MRGR-YRX*N=$Mk0w!+a|HBVoFnC6EvDg)R8D?H4u@D37ZIGL{dXCL@_a$QYgz9$eKa5MTo65Q5BJznPODUDUli^j5QcCt%}ysu`_6;B7oW~Z9!~OiA0gHTB0pU6-A8}NR-r&QAX4nD5#RysM%Ny6qOnzl`&bhVNB9!#ci`FWerBuqiRtsO9Yv=TNS1wW{PDtlQdD3EG2ByXrpM!6$HZ5N|@S4!J}+yw56$=Vu-aQY?Mi(Cb6_3sI4Jr+eJx6!KPzIHlro1$W%zglCm&F4AH7qSkh*hlSnc|Y}m5cmPFRkB3eOcswlRFYbv&hW>v6jO|vy^M#PP%Rw_(uMxffHBCVT3n;T6^QD#XN#YAnBWT@7gB@HSYS~kfRiD|Ypp+W_s*-VzDGFh2sO(+@|lCU%aifs|GnW?6-SjIvon-s)}5?Ik_wl=m3#8yH|BveaElTjj~5^5<dVM|0t2AT^=NoE+TlG<h@Wr7lENvWYynH3a-&5})+)@e-8m?KhZOp-EKvch8~v|v$F7>fxNnp$B1(?d-~O{F40iMC2h7y)IN%A`{oVwsUlQK>8fHVtHxR8>VAMYI;wZK_R7MKQIq#SJDD)sbauSga+rV<j6##FdhZOw^2~h{a+fY*wI=S_)KJ#WNL~B$bmjR#M1f+X-!IDyV`@wzD;DjZ|!GMyRS8R!yoh87Y~T#cXS8t%X&YC9+D`t(6&(vKuKjl~uB~6{ediC2KayZ6*}d+ZK(Qvr&buvRO?<P-7{ZN*hZ|QYO@@+Elh}Q~^>9R#4C=(lRlvmYPzwlG&NGNZBaZlGu{As#UPHs!X)mQp-_hn@yl?DVnn>uu_o*ifY*y+R<iOr4rcM6KxvSYa*>`F=-~%Y=X;KR>fgLjAa>%Nn--iZLDadw1u@M%qg0UtZiBf(psseOl`7)nOh`MM%s-@ZJ3r4VXHRE%%&-VjjGm)wxqU}#$wD3VXG;um29N5OJZ9Ml-g?(Wi5kXvn`^V7F9OXVM8gl)wUIkv8YXw+NqUAwkrm~h|Lzl&9F;hv{q=_Y*vuAEs8b@EheaFvlL}k#bznBZMKnuMA)??g-o$*YiwYqHmxkJvVl#uQ#CfqZHi!~QMRp%LV~sorfD-m*|J+G)YdAqHl((o)NM0rG;Oi9jBG`*v~7)Ot(4Y+v{Y)*8&RzkY-3t0XsES|Y&4{`1)8$9QnP4<1X7m7R)Q>R8nI&$jiy-9ts0G_qN7o$+fY<mh^=DOZIUdEuuLtDs!dr;Z6#VLO|eA<U{=Z$*rb+()(YCD!fY0?Y}!gK6}C00jVn-<MiWs{wX|wAjTW)38&p;;qQz-VVI?&b(<a)4(Nfr!R@Sz`WNk(%uu_eiQd=u9qL!M9+a`*}RxF}hV+x~f6{xaXMy+6`TSAqS7L-YlnpKn)8pWlhk}@SSgxh4WG~IWeh@!%QY-?h%S}bg7DJU(fX2D9^T4t7r){GR}ZB3Y_Vz4L_6}FQVRhekE#)+2Fn;K<oZ5vdPNllE@Lo&+5NR^V%n25!;#VAW`t+5e>0#P<33No`RYQnQ+Y*RL^g+|&fwv%m*Nwk|qLn~8lCWuh2EuuD1)r_sOQpUB7q}qbB7KJNfRfVCF%t*xzMK;y3D%q6UhASIuEZDYMhP8moVQ6F-lWMk@rnH!;n#65eO*UYawkniLHZoa+m9r9)RU|aFX)?1(m9ns))mvmjmW10?7B<?&wTn`161EkXY}l63TPj;NnQdrIs~WOav9*n{Sdp}?lxsFCYFi?<TO?Ivux+U=KwBD;u~scbwhd!gwT*3qV;T)bMOjP~7Ah^P7_8NkSz9eJ77E)|#SCi9l_<)rp{a~&(Tx)`Ga%3u7PT7+Mzn1h+Qqi9XoAMct&32bV{D~_YeYuaB8x?eH8#ph*lOBZmLe62fmOCCgs>|Ww3(FJnu=B^q%ERm${8w}TN@FyrHe?-TSXSMQBpxLtZPQmp-L$=8k;hjgDF^1W+}3kV%e!xTPbYI1dR>0l4+W<Mpb0mGZu;>$%>S%tQy*7MU85)Q!+><+ZC~BNQ`PyDI+r#Gi0r@$+1?-%S;utYYnQVr2-afQCn#;io!NcNvx5J8xfL7V=0m{Yck7Xv)!&nHZ_f7NwrB;7)(X6TS=%Aw#BS$YNKk=ZL+1ZlC7lKQ)o%FQE8b)Y|1lMU{<ZNnz6BMqOFa#g4o)UAd)p2*xPJqu~bxQwhg9Oi&{2Tv0EE9Et07*YZPdWw$Y1YSjM7*V`8YPHqmO9VziLUB_^s&6jW`gny6MXwkert%vNeOM#kG3j9}W6ZHm!MqehU8i!!FNk~JnxlG%nVX)21^lBCusu^Sq(7MZNgv89Vk6Kq;-nQaANO*X=t3L?u%g_=cES`3+{Gd7e1Z5GK}6-jN1*r>>xDY3PzR>d|2F<ES+sxh%vD8||=GS(!mirCt*tX7Owv0~MY5<#pc(QK;Nwx-i<SW<1NHK^JRXts+9QBYXhMGT~?8pK+RR-m?{L};{alWc5j8l!6#G+L;!Vx-m~hO}+5w8F(oWwUD<#<o>9O-9s-Z5qbavlW{(wyC3KLI{;Mv1Z98#YQ5HYD-frn?`1+)eKo0%Lp~7+OeX=CbmSPVw*B-wVAaVi)s|2nP$r-D#qB&jSZBgi%hmgwUZk%){JDfjfysE6lGy8Lbl4)v0G-KYTC9_DU@Xxl3ON_+Zr`VY(<M}NvJVOQKpQs0ybL(sM@1M38b}?YQ=11B@B}`l+i}blGwIuQEXDiW+Jvm(OFHYg=%Fs2{9=ZizJe)Rx4nZ*iAOsM#TzZw2ZBaP${&EHDfCZV656(R>V@wTBc-%Q)<nXO^OVL$)zz^jj?2{H73-o%4!oyVN6j)CNnLh)kd;e3r5VKt(mJCO^VgDTT?|LYZi-DipGt!VyLt;R>if8V^tc_YBGwEM#>QiQL?ro*j8m>BWl93(AB6ku}!kJ%~+9Hlwz2YY6>!0HHffiq6t<?ZIs4HRwcBs(Hl{<VxqMgw#M2+O4yWbO{p!Wz-*zl4NMB#Q*A>@Mr^H_vRhRpZEQ+xOJijdEm3R{wMyG)iK{iXVho~4$SETRM!`u;iLsfJ5+Wo*l3_w5X2M3rBvVa-GHn%9(!!REwo<VeD2y9POo5guD6)!Ti%iDaG-z#6wKheWO4&wZYN)d;W{^fmHANb+q}fwy+8ajD+H92Cg2Y8)wHDNtqQ<6drl86xnzI#(0?{OlV--xIHZ+<eQdvmWBGeU)A*@>wiVZT25Ne}Qnju9-GGk<^N~F;lF^M)brKpOCwzibo(=w4Ygr;b!610tMS_@IO$r_CbNky!b#+623*_$d1m?YR~HZ7D{rjul*Vv|aWTSnO0D;g>>V%Rn$NhvByShcpR7RuTMu^QDWu&ZRPp))qNs#`;Cg=-|E6e_l1OcdF*Hm#^NGbp2JHfl8Uw=UMsnvAR{WfW2gD`l%jjX}2CVyhUoqQcWH8Y&7gWKorct0knOlV~!t3@R4YEZbtGiwsSa(^!*isz@~1Sq)OsnxG;pY>|?!VoOF%Os!EyEfY~0wl+4YHElAmq>^IEvRJDWs8ckRO_au_YRyIp#cV0CrpZVZn^9VZr5H$Nw8auBn5NnZm8_P@sWqsJXxO7LN+m6{Yg-zPShmEKilbTyO;NK5Q9~pa%T2K|)L5B~GTMw=WSW{Sq{h^-tut0kRBckRu~`x=7}2)TY}+l0O4}NlG})TdO-m%xY&4>5vq`bEYAVsFHEBS!T9!m5vlMMfW>yl^lPIPrB-28KwvAb$$)wXuO<1;O6wK66scHhFYMWrnY(~&pwOchcW@NKk!3$+<skK?H8&D;tZH*~n)KwapqeO&bYBfn1qiK*0DArL7(;_O=nrTr{sx2*mXeluhF^y$mGebitRf|~$Dl}-wRvKzd$&6H(&_ZlsG}O|FD;mW%GEkE%D9x%gQ6m_MwxVpAjG?niV#ZAvYf&jPL@6dnHnPb`)+`$q(#EFEEwqX#Q9`mUOpu~j+L+45YR#FX39&(2Mz%_-Bt#{QtR*vSWGpGQv_maMwz5Xe1lpKZwXL>LD;g}VnI>(ERSQ`Z)wQXbOJuE*Hri`#Olb<COiN~3*{B(-P;8rGO|caz7HwNFQCJj~rV3?Qn`207K^jce6wS2-W>X5xD`2w9TFjON0z?T(Q4rQGP+MbdW;GiI%`sXMtX7PbCZh?cq{?QQv?ij4Q)4EKi&il;ro&}Qt(y%d%(B@dO{meMYBr=&&9>4ahN9GCV^LM0mc+J(+bxP##VakVM%ar<tZi7;DYdB$DT!gI%2uY>k($wl7-^=h8IwxMGfAOHQL?iYM%AgYOchxcsMazOWVTCU%P@*7D#JxI*kzd6HA5|iiA)no3@s$4!qXPUrHZt(CfSoxGB%}@FqCUX(PY%iNtujOV@Vc9L`@RJww7%*CT7{Drpj6}G)6{DS!t=W4VgAnl%TdOlTxEGkeVen%Qle_OHG!hY+DE<m7=$%tC2w>+cj0IDvXfCiYUNRYg06qRH|cXB#TX$+Y@D?+ES*)8&R7!O|eLeX`+}}ENd-oi!6y{MAXJg31ZYmRhC4i(Xpbmlno4<RMSZYmRlNVFiS9Lh*_;Rq{XIV5|quT+Kp<8EK@Tr6sfkDDVkBRGiI1nt0u8(D{5AwDAL5XkQFL1G?q5WDVl30F&f2KwHleRSddLNmeeeWw8%8gqS&IfixpCpu+1d}WKC$<qb!g!2#l*ni)zNzY}+<Xt7{djQ7r>hSg>wQw+JDoh}5=gY>}dbk~3vugGDtc6eW^sQwb@vNKLlcl~YSughn-{kr2y9Oj#Q=ibbPQq{T)On9QSOm1^^CodIGpR5e*>wM8bCC8i~21Vm(1t01;oYi(H5A`@CDCW1u5NZO>MYLK>?QItU#1fw#Tky%BQp(dJ&X_=Bqu-cUcpxLyRLqr9bsEWoiX4YofEp4LOn>C`dF-Ed8LYl^DqS0hARi>7r%`+P*A}bJEX-hUrQEU<>q$CnDQ9@c{CfY4!GK8!tRFtI1z)UI)7RK1yMj=eYNhlj_rfSqvO-$Nlnk<q@l1Zs6No3R^jG3b?6kvo>OaZoJYGZ80nUpCpp^TWNk(LO=WQfegDX|zbw#AK1%9@fys>uY)GA#;h%`~P-U=0zO1shRqGSNw;QnuJ)vbN2nGL4qAW-~QRY7Ju5QC8U1LuS$%wxU?stunU3Mm09In>J7iZA{8$C0hY4w#961nLyf=vVhoBwl%WFj8?T<5}3<V64p>nl}yyF<#Z!UVHBGthE&vMEfQ3UP_(JFjj;yRWVCB)iqt@DqAhHtY|72GV+tz;QMF?!kt)+x8VyrK(5l)qT4pJ>qKt_q7~4&jHHz4*7}X(0t(CTx%#fh8$faVEN=8JIM%GBiDJZhGwxH7$tu2Ux+G>JEnk+I@TWOI}sHlxhWipMRs!5d^QpVFYWScUSF-D5SG&Qv|T8eqtz*TBWLR&Ry6_jFCwV7E)kv1kYjA0v7R%xPJW~@*YV?=CGNoLktZ6Ky<Q*B9Ys|jT`$!5)yBwDmFHKDe_MT*g*YbG_B83vMs#4IURQ(G3Xs#KAN+6rN$4W!X#OwA%}vl_Djh61u<WX4H0lCf=MMk_M0nOjMvV^cP1qHHA1W}>Z0kt(EE%&J;}BHC(EiDGFZKp7%3sT(P6BQzMaNfnt;m|~kKRLID~NhG5)1WlAlizyI<3L+yWnI>p9AhEIxv8=_IW=OPT&6Ofn6iu0FDkzg<Aq2%Rtd$v>N@0m%g3+YKA`IArF_K~w*nka<CYnV_0f@nr)Y5<x7BP`13P@0x*t1cg5=u&BrlAP5qNKD`ZHz`V*{v+Cq}ZckTShchWun^^hHA#88LeW9!r2LiNSR|nDXo%QG@3}vX^jmS1eB9$WVT|{Wf@yGQ$b0#EU=XlicFe@N~X<5ES0F*F>U8I)-|akV`!rqO%{fXWhUB_S~ZF!nG#lw4G=A1ET+vyYAb0A6rres8bwPLX{k+!8byf46rh<YW^F~S8yb>|X0tI;!e%9{q84LVmcnaDR*fdr8fFNrv8iOLV%FN4f`W|3(QK4av{uHpEn?dnR*O+)ZL(@LqKzS8Ow`R{&17k8Ehx6EnU+&+MTVHQCW)YiwA)iiBCVS!GMJl2#A^y#GDT@Iq_RvYu~`<y14_2aH5*B&)+&mz8z@Ljji@VF+ewpZBCSN5S~06)G;3)siyKtMY)soIF)fTmh?uMeF{ouW+cKK4+G!hWYfUY%!3!G3q=3;@jB3WM6>L^E%-JJYqZ=A2HlmYgt*l!bW}{SXBAaN%iW0^(QHsfFHK5U%8z`EhjkS%bn-<YV*rL#CiAzFSN{bm12{lc&D`>5%$+Cf|kr_o8vdDuNjU|~zX|}B!YNEA8wz0O@jcQ94*vX??4T@}v+D5^#n__I%DAuuPwu@PoststS3r&VrGi_O#vl5`2D-$hD*w&!cNkxkW+K8D+W*X7837TwHi(_ocFv$wgZHhKaGN{%yV^mOV8xc%4)s1Z%TG5kMHAdS_D6G;pCNefmSrACpHmp`OR?)4EV$^Moji8fBiX_C+4JmB0V@kxxW@2R~jIBkAiY!_LDuZa5Cb3bp6^(4kQyRcjNl~PjVz8DgOA4tPSWudjMk%VBTO?{@XvC3fHX55IFw-owl1y0*HpVQ>R-lbWsG8LoDQ0R6%G+fzlCcJ(Xw^ldYD^}?6|t(u#@l2yu~ix?8*Em_(QImpDw2y7R*H%>C9-X(3bbo%Rc(ni7%I_PjL}&Irbdk$MxxOb5w@df*2dN}k*Kk@6I3RslCrW`$pw-sN-$*GLR46?Yh*Q8(=}9;8*5^=*fVKUWn$Ep3Rr7Vw#L@Rts08P4O%s*su7w@(1M#*#6>Vx2$?OgqPE1dFiU1yEu<}^TMK1vQ)F8z(4}i)Q*3RbwlzkE+bd$4m{ws-QmbQ1jTW{xF>Q*X+Dj-_Dveqy#<7jHk~YT1#YI~(tX3mqQLPn5+SD5qZ3U!?#?)%1Eu(5IYgjT?jjUB<&?Ta_ie`;!LdCI-jZ#fDRBExTMHPz1v}+c{Qfo#w#?)xrMYI*8MvEG;Yhu!9wknD&7L8G?8yjNS)D|lgY;94JwMDfi#LZ(B7_`l4F|oFdinc9{8(NAjlG;V4TUwKCk~SM7YQ>`#*fo&aLaHWK#U++oVJvC_g&@`~q}teJiX&8O8BM8;O-8CH!ipNQiip}ZCR1Qajg%n9q^3!>#w;>RRR-EIshBA?DycOFW;I1dsx)mT#kPxCl}4z<k*u2}S^%*ogxNI^Y-ouzZABFnLRvAXqAiUPwv$FJixEX*MvEBO*)59+B|&YCvQW)MM%codO+{$5S~O}hXw@3Vvj`1_!&x?rn$}6Qi)v|YWSOz4MTUY5*x4~QDYT_*t%O?|$}NQrlnOIyV`|D8Dq0OHNZ4pKNvRU3k|IQ6!(>)5q)jqR&9RxWVp2rI3}$A`Nun{55h+7r%&AKmv?3ykY?2CTiWxPrR*cq}Z8aLxCA3;%BV}P)hS`)A4J;W=OsHf<FpFVCO)|F1%Gq0O7OWP~N)lEyN@FDk+SsVtqJ*Nx7`7`iY_?k}8${N&8b(ak3T&F9qDm}LDXJxtX;UQAG9wa1(M(9CG@B-9VlvT`iy@OrCZlPXwT-rov|2-Gh_hhZV#R8Tv{=+_V`FO!t)v*0ZK!K2Nn){(v}0>yX(=s6$Y|RV#%+`+&8rM$D`il!wF_p+Z4+2lVk~PETBU{~YBtHEB+V_eP-!xmOi{9p3Q@MKM%pz=ZH>0XTNKpBQMRUHwly15MzNu?(Ugi!YAayHv8|IOCblgm0~=XPNoXxew9S(?SxtzxD@?*<#hGZSDlBV7V?>sq%56p?TSn6jYe5lIQ6;vESSpRJL~5Y6*)*ZEHAHF(khTq(R8^xzCZwpqWU4h(Y;Cm_6lm5c)ilPmQBqWGYAsPhRt;dbqM|mUvRJXU#UZLG4YXTgl8tO@Nvu(9Y*scZ+Z$9^v21OzZ5oSOWumlET8*(arLfyrY}vD9O@P{3!(`Zo(v_@RSz@h*#BEU7Yf{*@OtiL>Hq>lu7TaTOAk8F&8lp^%CfQ3C#R+8F3N@QnO3`amB$EYgl)|MmMWRNURU1iT8Y;$2k)vX?Sd$GAZJ8~k)P)-wG?Ah;k}ObDQ&N>{2GFK#BNZcNsezEhRGCQGF=C1sNhC@ZGB!|TM4%BVvW5VlQkYcPBAJv08ktR$+F@oe)L6uk1(ZgTHkyh_l$vNZMrvv+8U%=`mZ-)lWvp8zZCQ|QEu>pgNlmPhTUHucv5L)<8H})nNv1~CBr{gZ%V;f?Z5vj^R?xPTY)KVSV^#`~+f1ew*)|BMt60^lHDQWksg+rqQ*A<pF%xKlX4GX(84<FSl!`T@YelqZQi~fXG9yW{fS^{UR@-AyZCKjH8jYhxV9XT8P)VA#W;BMTDTK1NR>GB(%xb`_MKP&nDAtW)n^L81u&iZlWvmpYky)~gD9X&H%4%avW|p;8tfjOqk+iLYX>1#6Gge@%*(NDlYRyJcwH1b~wxeQ(OBB>vHnkB}!LeFRwu38dqY74STM}goY)dmOlABd6qhwaXt6_;|$u?>kCS_ELQ)@#uw#L;-L2YEL(=ry(EsI*4G|^3J7Q<+*Vy&ueDQyX{nMt(;i)&b{TWG5&%Vw=5WW|(LFs-#?YBrIZQ&SY#S+i3G3ZPA^YAV{I+J@5B7SgIKYzUiEX4=NnEU6-ys{&gkkX4H;Q!-f%Y_w*ZHq>okwTo37WFu>0)Rw_kQx;}rix$jMHf2Ic%2REzO{*JL##1#47O<=}ZDc5|l)}punW)=p*xHR*B3LHd4BJaJ5^GRnZ5mM4qM2J8V%XIhs5X{ln-tZkYgj97wE~7vtZhw7+cKG&vto$0u~`}|CNj3zmL{dOvuI6(HZ8T1*&1nqN@_;QGboZ~%Vnxk+GxVtMU7Y$n2ec5V_HIMN=s#ImcdPw(!oa3V60}Xj7tWfrfLjRVOEJ-5mqgwqiVHV8w|B#uu!$Orl|_T6=16>*tSeGlGvEdilW6B+a}nwlxneQg)>r{YR#2}lM2yH(I!n&nwgogQ(0;?Fv4X<&17k#Sc;O=Ya1qpR2xyYO95!wirHDH$z~|oTV}{bv~5k8X^}OlHKho&logvK3dJQ08Eq*=7_8E5kd0)LiJA%~f>Od_B8n|cERnKXW}0Lc(JUb~q}pOMn%1msG|E$GnW)+`B~4mYV^Oxrt1VHeOw2)vWRxo?YDpTAWhIJg%^N1!n3=JxhSDaKnUu^;O;+0#8kH=irfVfNFd)ffG)1wh3dW5}S(T`?nvjCoELx3iMj3?3Z35FW)>hkAQi5An$u(>&wP9IUtc8&Twwn!EwlcQEX)`MZw9?k4wiTHnhTBSn8A>Wqv}j8;YGp7`YD$e*NRfuqY-<>_TWuO-ZCNr}Agor!CADVTQIu@THlmUZOxBw$fTL>JTWuzx6KQR$2&+b|iqUGLV+pm37|h#ZOEXoC6^mNN)@f>Gi8W~3WWt+KjkOWAlG@N>*t8loKx)QIY*5K;)K=I~D>k4dw$_an4H%-7&9RG2v?h|HRU#Q#QwEA^jh1X|mRYunij5*t87vynOqS9rwiP9&BF3R;f=s5i^4ZGOWuq2|N-%|HNs=omEg6eY%1N5GptU11+M^`XAgac+v8YCvEn%}GY!*gMG)qe|7F$-ZR?rgKWuYymX_=)eM#RvJZH*~VB`RSvHJcJ?Wf_`@Or~K{F%l|`6j7#ADk#+&)R@*ZY%Q4DEvYuzD`cUyHI&+;VQSXP8nuW^GQ_D3q}ED`*{P{BCR+kXZH%R&nMI9h2~CX}MA@S$A*pTUT(+M6UF;RWwyv5;n-rCcKw4<gwFWIDmV;=rnIu^j&|0Hn)JCj{tZk!FwWC`lMPv;|ia<3;Y7L~-493Q^SvI8A8%Enkf=V{jMMl~-f+%K;($T1?rJGjOO{kHXXw6t?+B8KbO_Yi@DAuVqwrPpBi%?;s2C*Ar$x}^%A}y#bAfQmHZ4t7QFs!vkqiaMPOv2KrwxZb4Vrht(md%Q!EvVY2YedbnV>TljDkR#bf`T$xNXD$xii#*B8d8wdWVQ`7sFI^hNVdkIDJYDB%L^$oXw0ERVg?g26BKPmu~eqmv_{PhlA}P{Y-zETjh1agV3Qh}iZxRRgGQt<nkY)bX_c|9iq$l<QpTB@VMb7D(P34jwP2)BqD0KBkx_zCmWxIbvn*x|Z8i#FQbR0Eu_mKdno(?_YhsF0&`psP(K4h(rZa6bCXKc%qitD{L=hBFRx;UE+Gf&OlC^@dqS&^wnAB|su&Bnt6tF8Pq{V3pK}`*ojRi8s8e)PY1Z^c^#>y~OH4T+yt!By_S~awoL1a;}jf!SywKkF(BofsuDXEq#MHWVawybK=N&*ua7^Ra7A|<koO`3&aM2(AP*x4;(YY8Ngs*>AdV$71ZWsFrtMP#KcB5D+@TTKy_u{BgxMzM;bKnkT9vq(!=vQ?xu%2X+_psYo<SO}97Qp*{sBNb}HEE{FCS!}e}s*N^_ND)zJP%{%6g(%pxZ8KXHHfWe>WtxVHijAVGO=zv7XxO5`jiRwsZKhB&YD!H_EfBKSA(cssN?S(DN+wyRhEWD2plDQ@*|f~ESuKf#!x^NTCc`wO%@kBjwlpm!&}oxWSVW}?WN3*jGKmPtjWkObsv26OW@eJqX(^;y3}$RXX=a&XWs59U#U|D@MQat65t&Rz%4|iFkxI#=tY$2gQ$)t1ZK&I1)(EMh5v*#)jYQd)HKtf4F>6elSz1eMW=3qL(onV`BuyB$h>Fpq!e+IJ5Q`|3kdaCz6Hr7IYD&>#WJ--vZDPnN1ez_RtriPKvPgv+XsFsLF|oANjV7q0Xq!mOH4!RerEL{NjT=$5jcrkAwv8CA0jm;ih*L<Wjbw<hiBVcHs~AdD!Ln-=q*H8FMk*96$Oy*J780O}l+!9rLur*Ym1eP&w#F?6)&(0SODI@VS}jJjYQ~CNHKSA^s49(&R4FW*OJ$9;O^7VmZBbFJQbCkxN|Ls)*{IoDVP%BFS~aM$XxhmeP{R^g4PiFMnI_mPNwk&<0Li2@8*CPhsxlhJRK{tvV^qT$i)pZuv8<6ns}_+)OKR4I3d-9OWU`3Xj22T8T4@m#7LrPA)P=S!QyCVlMrnx#(`;5)A|e^7nN(Vgj6#x@L=s|IOw!Dtqf-`CK{O>GQZpHwMzJQDR8g#wNm$ZoRE8mhMq0}<%$CKX#8}oU$!u7qHM3@|K$=Z!V;drBW{W1+)}Y#HsI3td8%0_*LpEaqsVO5x5gLk1QZqEMn;Dp?rb!x0Sz#u!l+lZ5!IZ;l#;KbsZJLBys3|mRGMi*1tR<4Pn5`6+qgd3MtWs*mqGn{UvS~(4fQ1$`M%axegD9Dx&{o7urA<i2*`{q8T7oFdtZgD}nk<Q_B&#hMrYO>FA}Y;FY{5xJ+9@npf?5{EmZaHbYc!^_RU&Cd3uH*Ll^Y63D1?(DBEnG`kj6-}FhXKknlYJJ%BGtnD>NaZD3SvPiZw+LL@j8lrEG;65o<K5W@##kCK_lFghXgcW)_tr5u;?HhCxJ{$TC!EMU14Hg3~rcP{jcT(rqL)8p;F-F|ugWF-fMBXuy<-gA*(kLllz<DA2+w3mOe6n^iL-Tbrm%tQgvwZ8RdbHmhdIm4Sk#YZPoowN0a1DJ`TnR<Sc#7A9s^V>E%Xv9n^ajjK~(v0Dm?w20eO%0_K%u~?|aqEiN~TTztMpphclY{pX2RgHwKEgD&7n^tN|MV49%VY1p*ijA<%AzCd;X2i;7)sn1jYZ}%q7SWk0w6ti<nlh|vqSGeGrAtArgo`T6STdxUS+uhh#+DRORj_TM(pqNPg(bGJtytNsH40^^Y}JgkShguNXccBM)};zFEZW&ZnwuL|Z6?YZNQP~)Wm8dEW{noqY)q|%HrkD~8!H82l4WMfp@?j04MS;_tkTV;X3`@h%GOD?i*2<8lqpS=k+P|VrbR;}X%Z+3+OamqhRV^Z+eNiWv26+swVNu+VAZUet%GY?jkYK;wklIwVvA7C42xw6q@|S!jKpm<HI1!}h?rv(Mzx#n?)SA@%V|cDq-ssIWmXj3!?9~3YRI;UH7QDB*lbBqwKS`3q$x7gHqx~=Ww8m7O#;~?RkKqzf-RWHH5ydRYelt-TNb8~X4Dp~s~cz;CbW{XGiy>|t1^)_7&5T5L2FBGWg^xqWVTw%4J|B+mWi5%Z7pS*Mp|Of7A=&RwY3b&&9xX-*+ycpCb6Wgnn_z?m{pd{7S$26OpsQoO`4+HQE1YHXttXe(-jt`nA;j{n5~-A232Ua8jY)BjYNis)l6$pNlaNqX$`W>vr#1~EJcm7jHcQ_S(;-@BEpQVww0Qc)rQ*!Q(GEDl|>aJYKmBxY_`-ewzjq@En+KaQ*6nr6|qd38&N4pAXysFi7A?6BSRUoLt(VjVq0KJsgov(wn`baGK~>wY*SGds=-zamc@;cmRnG4%N0POY!b?4EVZIhwKi#Ji%^-WLM3dNk}b0;mI<~d%36~_wHA_U*v73!qP7;IwoOf2Z5kD}+CnDQi)^z}ET(M2)&RAWTE?qPq>~l47^bXRY6~qgn@dr#Xx1Rp4Y6sIV`$ly#=%=9vde8EttFJkP{j>RvRb0RTFh-qRk5u$P}q{$DOI!<)JC!;u`Q}w5p7MCM!`k38%b>lS+usPH8x3;OBJSOOv$xYP|^akQ*5oWjM^1VF|8$7#7b=0wkl0BMKGI4R<>&iStMCzMU^a?HK`?Q8yQxOSZzye)YMF6DXN)mh|*IHtW~zg*(TK3!M4$C%|^C0v{Gs+Hj8A!jGCC0O-+kt+AW!_DWwe-+Lp>oR@j<T6@;RV1T{smV=bb}g4K&vNr+)BtP)nSNo|zdYGX*)k(6yLOEPOkWf)d%sfL2hqR^WgHKissCem!w)vTt>sivecqiSZ+wG~LMDXg1OlGAKtN@i9GZ8EhO+h~kbQL>uQqD@RwG_zJ4VYb?gXh|p|SVYtn1qG7ZVunGjqioTvEXK6kQB5q?Y9+FXZ8nvXAX7AiXktv1r6s8iD7K?A(vgj3X3ZL-X2~>~t%l7JZ8e&*$)u8v2x+n+sH$o#&~2zesgr6`Ftlje)V7v}sIyvFps-U>tZi#0M#W=f#Fmq6#u`>Mq{VE)v5}U^rpPv%BWX6aH7aWeq7rJ<L~XRqrA?H^Nt<fg%L0Q&sItb(N=%gmM6wwbkhW5`8&Iu@w4-Bcn{66oW}3v9wkv4c6=@VJLd2U=TWT{X!B#0XMr|=hQyL+Wsx=tanXQ_Zs4cQunPS9gnIsm;lWC^3n`tQ9VA_;srkg1ek+O=-Oft6GkXsu_7Se4D#b~z4T1=Q(sw~nnRIIjTO-*E)Hb_V^!$pFWqN%JhMy7-bl8jk41hllYn$lWCS*AkSrezVKHd3}|rInUSjcP@MMS{^uOtjd=Wkoj3V{IzXXf>H*SSl%*BO#Rm6$sI^V`Q{u(@9}8Sxk}}MX<G{MH_8|)SAg+Hqcsx(G;54WfWPfG;Ow-vKl5@O)0X8s-)WyMvSb?Qca-7WobgOQ7I(aZLEokp({jcHH?}T$kfbL7OjfWwl=|HlVZ~<G%1QKQLL108j8hQNZ7R`MYc^Q(TJrmC1|3tX-KgsTVl&((z3%9VQXTH(PK8FV%9aSDN|`Rn{7tMjVv_CHV8J!X4<Bz5>r^pG|bA_YAjZ*3l_rFlVsAGm7*$UOEXN%O=*_OY(&E)vs+kMZK*A0HncLOP;Hq_kycAa+c2tzY_mzRZ7FG+L8?+CP-!WejiDnEY=Fxxvc-xft7<l@Vv`w3s6$%XD$%VqpqV2h394+EwMNp$R@f12s@kch)kRgYvCYg_(=m~z*wkzqS)|n&Or|DL7KxhKrK1~7BWo1Wv}!gW+N7!sLJ>nmX||ygLaSJftun2IN=TqgS~glVl`6w&vL;Ba2@;CQQpF9d%Ce1RHHwm=#ZwbT(X%xgOIVqt+9@_<n>J0hV_1mT1%(>O*`pLy6{xUPkqtstSw<^uteek#FEXh%k`~O>Mrp7uShkIlt%lVmD`7@uVzA9kvqrTV*4dj{N`#8Ww#Kkkh@!@$S}e_2iWwHhwo6(qv0|%iSxhC0Hq}%aMrCc4jbmCY%}8w#V{IBTtX9TWV5-K-YQaJqY9mIYS~XaWSuJEMX3EqWjkZ%Nn5+%0iqUGQ+BIxwteBV-8AhpWD`RTgYS~!I+huLBOvM73jUzClWw0AmO`9ufTS-loEu~c1Hi;VvTWrSEW>(rjR?Ny7s|7IHm^CP2td&DmGQ$=&q$t)34H76MX$mGVSfg!<#)_20K#`(Rq{XReBO7UvV^|Ea6D%Pt1p!H<Op!>5vO;74gKShAVyLu*7NSihV^kERWU{fTu`E$cDU_JCgBCX0ENp5tQq8CeW>(o$Fsf#(6k6INRy9&+)-{V#QHf&}v8f<gODiQaMHZ`3VvV6Tqe^R4LAEs7D76u`qX8nwq)RF`r8c5arij|e6&h1yuuC;2qGm~(CZd{a6h?|fv8+Okfd(c-n;67VBPL{Ijj?3es7R5bO2&v2M%bnnOEigr2%ywiLPnaK3sDvXW?0fQXbnu#MKuYr8H)y_X2qhkQzE4z*_cMskRh5a7*NrQF{4qlYQ)QG3W_Aw&8dZAjG|bqW|j&wQH3(LYQ=4ZVOuG)R#O$RsLEoBWv!T^hAT3Rs>QWN(X7J6Sg>0eEgHo_ZD`mlZHg;NCdC+~QE8&ZHq;^(GE~T_G=Z%}R-;L@Nkt*FS+tg$77Wa$mTE1mQCm@H*tJ26QL<JF$Zd^ADA=_XL0U>iv1rp;u~in?nKg@9TMHT!SfnDwsx@M&Hi|WblW3_m8ZlH=qiu_5nvICmVn(J_Bw8snnt)2!DVW-dr5jB|VwpBpjFAe(8LU>(t%^-zO4*gQ8j}=BYRqZ^wo0-aGD%|=O{9$zO0@(<mc)>=6r@T9rfOodWo?p3S`wRSBG}r|Z7ofV%S@VV*n*i@tr*il*`#Eel4h``N)<JxnOM}#Ftli@EsIb{i%OGOvlC^Fv6|JjYDG<jQxjOKp+?$+4VAWRD`A-OV0I{~ZA2?+N_MJIT_sfpm8Al;EfFhPRHOfkxgwk>NMq@Fm4E'
)
    data=bz2.decompress(base64.b85decode(encoded))
    require(len(data)==1691047 and max(data)<=1)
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
        for rec in pairs:
            if len(rec)==2:
                who,row=rec
                require(0<=who<4 and 2<=len(row)<=15)
                require(sum(p for r,p,q in row)==0 and sum(q for r,p,q in row)==0)
                prev=0
                for r,p,q in row:
                    require(prev<r<=8150 and (p or q))
                    add(r,angle_price(p,q))
                    prev=r
                continue
            a,b,c,t,who,p,sgn,K=rec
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
                        require(late and 0<=third<=220 and delta==23000)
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
    return freeze(json.loads(lzma.decompress(base64.b85decode(data))))


FOUR = unpack_rows((
    b'{Wp48S^xk9=GL@E0stWa761SMbT8$j;Y#RE3S9s#;JjEkd$^F&Gv%PZ#oBrBQt&<P$XWfE3ll4`0B{#q&OYSpx>c?PBsJr!`bvBEP=KQA9hhU&76yU)P|kjiwM&Gz6XhT=w-ZIlq!A<2>jzM<ES#2#_fMNBPG!^rQ<5F|vcp3oN%OjtuGD`(+Zj+BB38u>6kF982^?)AehWAuHr^*w?q(nYy#e^zpP4d8gst1DZf1}ohhhQNEwV}GZ390ScT<G}S@mAZK8=*f3gtOe27?BrUWxsG$$a+Yc8gWpVjb;&k;yHF5ul&2;kJcSl`H<K9T4yWCjSaMZ(O>8vfjb$QRA-(z$9LuAwd?VO@XLZBsm#D55rviV(v-8y(yV%^B#%N+Ax|8Tzmw@Heo(O_w?Zxj*e$stk8L<dUA+loU4(Jl8-c!Oz=r_#~TP_%GUFtjdvfLlb@pgAj4}*Zp$gN{(0Lvo>tiH<)1;V=mbH4JU|RULS4}rzORAHZg&_Quf<N@P>unFn*U_NZFWjiE|UZ@k^$ikZeA}1{k)X>l8iy91II7j9K6q;G@s$+$AZPrT@)Qn{)TWu_x)=#>yRW|>dM`vh_n^g$GWXGMLFUm?*Lh|VPMI`0_PsCH`fw;FH8~wOf^kAv{gU}d><QxUg5ZIX#O+agx@Q>8MX?NqGfGRItub?Rl$ry2Ff<m*0|A2%ZI{inicif>S>Oue?S#m0Ax!R9}e}`n9qs40l_XuU4`-bT2(ur@324VV}?fWKs|T_D^csFn5~=lU+=!tf(f!aL{N;!MX@FidvmHLe!>aQ*rd&R3rVBJcnJlC*rLD|Eu_CrM9yeFw?|MUL_(vV2yADh@rw<Vjp`EfF4vp~V8oWO(L9mB>Ig&~=)(4+yX(Q8&bodib2rlAj?sMm^{?L0#}bY5Fb%+p?~Cy#6=NyKLAFYjRJFj{bB#OK9B|PD(k@9`tj1}~)ji1}7JTcKKmyNAvU4|!e^4uPcjlGF)AU4xdLXNC|97xD3!N^qG#L!85!1+)!$OaG=z<Qs=1Rmyml3<J{K$*{$qeB=x9do;D;KONzz~Am9F*+v^*WG{zHs%zCwQOzhb-hMlnS|RY@+KuqD+c}Vwv%|nFVgXeHAh4Ch4)XP<fx(7nTl|+|OJ7@-9xm{O$c>-Xvw(eogb1ka8|3&fX0m#J7%_l#bs4gN9ZOjgOvS5VD&yfC*PGn@)}~r2x4|6zn+<lkO`}n()kmN3=E{A1Dj_$O~+O^<~qGpdp$m6k{3wBW-G%9dQq<>nTOh_pqrH>UA&mjo;$rsw`*NVZ0=&XCi;?dozc%?i2vb&7Glr{nMm#dm6xJ%pgx%+m~tj+l|E#L=5qTPGi2#r!wJWkPnV(p><vRJE6FeKT}kwa{RBj0mlhbtxyBpB!st3VawUU%|>m-SPPt;f&O(rc|QR_6(^lvlW|%GAVY~dnQJ~udv;Wqq*EkMPpD0BKTL<5P!U@z%38}%IM&<dzu3xiVH>heEQx1L16~Al&qzo=ydw{_u5{FuZb!1pm$Rt@oF|PRs?+9t=r1UVx>Y->kVus}JNdXOQ<rcNiyh~Y!R}qpGYZ$uo95??s%!kl?<)#C6tK-am5U=&3l5f^6Q0*U4@@_>Q*_Fog=;l2pW0SnH!x}f|NYUE3GQ;O*6r8=t~8hPWDq^UsG8D<tvYaEdoV<Ha8PDc=d9h2?@oKk%1_S4r9d91ttiO{AJ=il+l$m0QZm}C+iBoHO(m&$Bu98+6IBZAG8y9HD7ZDusF#Rs92vb5b%FoCXOezW5X@#HkF+&=Nm$dV^KgN$FYAK_+#nQ*w<APSvGv5YsL+yRJ~DyHa-kNGi1klE)XCeQEgr~oa~p)?gmk26g8{Y970MJb0kafAB*7o;#KRzN74dkHx{9f!)lnpUK}CO{ltH}MJT@xfH0P{OLDf%vF}5vd#-YtT*k1#GNFiB)yY@FDJ@Q$|I;BiefuRD+5>VzPIswW>gQ;#LT+8vByLSO84D)VNp(RLm=a{n!x5g*9VD6)765r4|{F7lYWwiZ@nFe5uLNih8K5hYLnhtdM2>1NIavfT~MF_f;2bI&O9?$kPg9(+}=v*@_4~MO+csaJ3Kh2@e-EV6264f*?t!^k;6TUX=#>i$_?Ce^J*qI;ZE++J40@D@Nan2n%xmQgp0Ej74I+iu;wtOW>_J)R-uIHFapRLQwS=3I}_VU`SS%UVEuRBrF(R?iVH&T$TXP|yPx>JiP&)w^+P!BkO98sS#@)i$TU~w@&iR!T@c64nAgKJe+Dc3!DOa?$}mJ%keH-4LS#VwM^S3aQYvW`#b?pDC3>@_ep%1H%m2f^=x0m}_t62`QDRclv!Q;+A&{ol#1ODUA0lY1U-5+hl~-)34?Oqq^Kx`j%w(nd`emxGvJx!_~Ul@l>h%vs?)I#d3K1J?3K_OW_@BdUz~;^1#?Qetel?c^(h5OWEvj$AOS0MZGWZhC4Z1zQp;;~RuVSNBDDg#)20FJ~-J%=_x_Mh?=Jyj=+9)&OPhx#apnj1VRW&kjxCFS+ijF3i}8Q2CwW;+eLW+j-<^_ZX^fQMBtCHgO<DD!VoCR`v-~HBw}u?+$70YO*2?v_SyLMMNb!rymy_49ZA|0k7JOo-d4{OTW^|ZeI!0<Mp!Q2UJWA%OFHb&w0q-cXETc4)2LMXB!u=Nt?}M)}pCj!k24C%o+~pHc6zcofg7bAM<;A%eHigLBU6`?nrF%BtrHVzr{P<X@6osU83RN>c0!u3m<(_SQ}Aan)@5F9SRLk{gzW2_j9iWYwseTsDQFFR0D?q_FljcI-{L!Z9H;D(i%GqWch=1FbFF9OpYh{)Qjg`<4Zw`yQN0b2ZEEp2A|bzxFX_@QaRsn3}qN}F*q~O4$snpEgkI>Tn<I|UKQvmQYc5NtW<mLr&0AR8x?!`#-|rRaLn2Cf8X{Izk^bN%$|?)LIBR_2ui3|phd`?XE4W9ZHL^*l|>>3Ua_(mF27gn4HZ(~yyOV<bUDR2Nk`MNjXHOW8}!<=(Ok+G^$vhTT^wSCE)v0?jzD7YzE-)SSS!Lk^+3b8@MUWhnjgzHNy$fe(q=ltvB(fwdtuF~woew}8GJXGWAC36TBBr&>f<7Km=dJ!E`k@=m)>f-TOXY|&A#<CfCZ)o(kG-4FBh3$Uf&98P#%_(mLJWYR?u@(vnpoKW}uLcuhaXc&eE4L9T7qP9$vy0{a3$`4s!h_yM!ES?LTD1;?v}7hZ8Imv8aYV-uu{=ZMT0gsVoP^Wls4_{gqxF*#Hy?TE))i>^-3oIK#;A*Fw7+a>zpd|5F<qKUGM>Pu-aNcI^s|2fd{6n4(;RmqMOnbSAyUvJ(bECRFu-i!!&orQ{OYaB}5fzz-9+JzBo5O@n;ll)Z;4+BtZ{Ot3mW^Hdy^x8uQ%bs35Fnh+G)MdOQCRuvAS{imWdM^`(snuQ@?uxHfDA;HD}joAeRyo`L4>p}XPHf#3`Owo_wH<TxjR(TnO&wlMxGa+&ajeIqdWvSK@AJb_j2QE7Rmp5ENU(uphktbhuMFUjSra@mr9tT9?G<vu-xS@%DM+3P(`_qCR(!I0ubq({f^tOE7Y(?@JShD%Y?i>T+zL>PmnA23qbOYg|1>;dE5ivT#)9gXltohsIVej8ofzZuWi4&-PvW5z46B#4{+)gB_hG>EK`JROcB765$GSixrKHj?)BdbIOxhb_q#%`rE20BS$4#4y$O#@_cr}xam%vOnyT1kENK5MK0`jc2?PbrpmnVh`twTI!|@7!aTPYnsZJNLTvkecv1HF+_P0yp#kDsK(g!V6Z*2oHCR@wv^+)*?M5XV<aSGCj%}2*NK>siy(5aAX}}sA&lJmo@ha=j~*P{%V?T+5~R--fE8F-;RGz!nAs-bu;Qt9wlv6F6&pQx?MI|JQ3LoM&CfsY;i<P!)d#Z>stML+wF-@y8k%Nu-K8}=vFOMVp2)FUdw?-(KxV?MIpi06~*6B2^~t84`$vlasjj8o!{JwwmW}L()zj8z$>t_-u}(V8_ft%6VVJ~c>Sa?-Xp}&@5)9ejrvmfI)g0tR|Y)ShXirL`uuRHvj%xj?9!Xf>6|vEzI~}DCi8`MXSS_xA*X=xw!5dnYdUKk9!riF&2a*$RS={56o_PvHjnk>pL&dpy1iwEY4yRU;R?$besZiA_&d4{jg+IkZZwdQO<qbKXf#-vJ;PVK$z2erMGYTzf%&Eyy4c+j#fGv3H<ypgeMHcs_|Q@)D?B4W>Hr94_=SFSojma`)3_jNxqkV*F1qbFay$KhUsg!-8fNRk`fI4?xu$It%G%52zY@QrFn#ld^~vI%CwG5HLvIO=Z|y{8cUZGt%8r-|cL}}rp9~GnY{{Baw7#ni=nV<@6?d7F5L|Jv*3Dv854XSZi_jvwl%p^MvSNKI4tZZ|`PR`NC(RBNj{MJ;ngHgTdG|OnPz^MrEr@jEnqQ5|V2KDZ@>*$FWQ&1L2PZpq!D*>MX8X6)NQ_p;PIMAn4ey&S<skdfSNtSpF*fYUA>M?6vI9&^V5UzC^MySyD`e+ACN(Cwj|`}QnaWO`{a(Oqtuk%9%j3v`ZvbN{bZrrrS2RZ`PV*R;CM48<glx&*r6_B?)Tzz7@$|A<yuf%XEtghQEx*B2I2JNK_-<_myvXO|JM=RgTwLy}miPEQ1-{GrV`)DteMpZnfJQ;aF-ZB4Soc0;`S@%q2L0A>mCWC+ll$W{hBAYesN*oABx(P?&}M9ZXeqIg!sce~NgTHJ;K`GKun!GseGCcH;PEj;3hObVOEdx%f6RG2{`4dLS-(z5eh8NNG$wF1C1P*|?GE(WTV@OiN`~(EU?(C0=Yc~sh9WBc-LqO+L!f?b-9S4PN{yoQ70%@91}@L5wJJ-kT7R-(tO_GNl-e6tgY^*|oN3z5&5CG3rZx$!*dizKEG*x|pj1Egmqyt$`Ju{j-|$5NT+bm|coS{`fjT?`ydbv6k#pIde~!X3l<#W5RI=W!2>P}o07@p6UG&8bgb|U}3(V6#g0>&Q{x#s!o-^iirCS%$J`)kot1j*FpS}#U(E3E6#5x68OUdS>)-8hOESU})T0N5bio19AiKk+<M?~F$&Dt*e?#7d%V^AzUopwz>hJ6ZWg4Ys_@WS?6pIJ9vO(1)RdR?^I*LSj-en0qz?SoFiJ(Hi^%VSZP&6hyJ?7-|$`JO$kP<l^65gVjnHDunepFA8s{1PE6x=-?);?^`anPGhF1DYFP_p!J?4K~3Sso3Cv1^M^OVm;1DW<MLr$b+2}ECtvm7B_B*BC%&D@kLv_XzX*UKdOR<hrTK$r6W>u3Csny$I=zLMJ?!CaM<||GRIURI@Ak=@VYefKjl7)-p)zx;3g+FUz_0z<YKCdYzjJ`8nv))4!ykfMicqVgzUAQQIP^rDoGtG@_HGqjxhhRN3SDhEg=_tRz#$BJ5dSYr84MXp+GZBiM2$1f00Bx$gHXl>f6)NU_WLl333|lE$2_6Yeim?dbasbKz{{vTAn!3TUifJc9J3D3DBC{PpEb?=KoNBKbof%yh>l4{=xVo34^&p5}W-^`26X3P<n)rCa=8G;<<x&C#t0~w3G7(zFcn}qCH`%YY~UdZCt0_HzqpDkpq&(DBlV2(PTy@c0H__D^SW;z?NE8zsfjyE!J^M9%hPb5?SugMJD?4-81GpMQIiF+zDz8Ofsz;n2juuB!xQZctcY%@ZqR#{mCDyWo4=kyYm1L10~TTFCAj8yZGV6MxpP~ORq+v(0-2~HsyTN+cK%s`;;>*@7!#IJdW9a_Se5E0u&e(?D|MMUX=LVR2<Su5&B9{Z>Isy6HJ0}x{=cc+2r=EU2)YIZ$l6LM$3Pa8&wpdHZs2Z+5e?Li8NZ{wm&vM{Ye26XuC6aAWZ!2+NJiQ<6g(4=;$5uyN>uhCQ21ufL{=zOx0A~ZReY$^^Si734FA@tVrQUo5t1-7VzFM0iF8n=SHt98Z~HjU@hWdaT_;fS2YqHC8t<hnW>Ib*QL0_>SDzJ(#O#->vV4W4)9bifL#N2l5Y|Hg}ps+MP(?MLEYed&U;eJ7atmU-0z5z8gP4*-(&$F=;%rPA7$*W*{1UA$r4GFO58U&Dn^#;ORFI*0%=Dw^VF60yULsCBgxXYLxKhK<*(CEkELZ<%xJz9<PZ6A4v&!HzXbAsoLGAuKL#`kY)JNmeMkrQr<J?icz(C~YqZ)@5^^gqVm&EEnZa~eHK^WbdgO}+$#Et|S(R#$`29Tz`o;b+?e?ZE5<w1c?k_B|6plt)yT4cE!^R-(stnCoI!US-mc+-p1UR%MfE6?;{~^tR>EOVgcGQ=LwkWFxkiMjdE;HP8cy#;8<pk6O-PDMRGHJ3m`s2~jb(ro-aDWdc6r=NP^{NZ)oCDN%Kp!AK_4Lf`!#i3>?EfHn1*sX4yhPO?%yN3W={Xrp;nrkukXt`)pf_m61}d2ZT0>jlUgeC70>qF1^~miq%th%Hd*is9vv4ey<Ah@rFZv|PaPF8BxP9qMU5bGtSAz!bS6jUPN4pq#A4x+Kr>(E5IU`s7yg0;DGpDbvA`!<4OI=Z4ArIROm)G3E5j>9L$I#L&_vjBGW@=+iamd945AdY3>n1mI4`*d}wyW#ES;IqN*MD>8HV^iFAnC88i}GFd=WPsfOxgIz=$5SzDttW35t?-O(wU)lxX2wm)+uFa6hDps@1OrWL7cw8=$xF3d_G3=|93HN53J<`&Lu-_)kFshvZ?2s;78H!AuiG$A+HrcPf0P6_n{4HYBw}JgaV?8`apo=;)B>bK9h~hGQ2^qNSh_%VbL|8fo^tMQk%??SzDr0PAdZCbX6L5!+|Unhk{mAF?*2S^N44#)l`g(dxBY~4cDzD%O6WCLF_=rAR`E6^HcyaXlTr<&jtbgQUhs@|A?1hupC^ffAYQg;i~|dE`3R6pW&{s{3!v-5$1`pyIKxB5egN%lZAtWXxeuH)K(>q?zWahE}Qo37n|yYiJy~|%596*UJHi5MQam=S)7>-fZ3o#%E4w8RuZ_AP2S<UI)t?kK1$qg3yfvdPupyy+J&;3k(O)Y-Lpqd49)aaW4vUIJ3K(b2_tev3DQHeFa}FEkub{qm|E8^z0zqnuf1>U)sH|hYUv^=_oD*Zl*5tDx?^_$;Aj*DS6$hWql0oEB8%>A9yzAj*I$T;0!4X%#V0Ze#5;BsyrQgU^K(B!JX>WdBr%q`SUlk;A4oWFT+T}fBd<|%r6%sg<}cY$22Q@;`DXVc$A^E&)0IS^uM1TZa|SDf&8VlkaUpeFh8t6s4Bx(}b1Zq%0(d)ushDaWzIuEUE<!|jo9PQ5CZ?`|iH7mDhit7mCre{SC-ZDidI7(kdToJGA6NL2I-cWuzV9B>a^%adGmaUNAg#l4AdD5j5j-||kyC?{$Z*}e<Tb}(+rf0bbFx?z%F>GX5WuSn%y(;><8kk6;8yMHcKuF$le7FpubP!f0|O$4?h_(Yq#<1G^mMd^gRt<o8@W99)tba~Xgur3Qxub)K*gXt<#F9+8%&9nxKK&96ShFx{+LLx<|eQyp-l01>1<-$4=Z?}lBa*LxRXBV>sPi^4ZEI@JGfwU8yjmzj%yo3e&4y573?Zc^dWO*ipIQ8e4Cwy>^iHC7Ij^<2oB@DAG<V#g?8q~;<=aBBIZ?a$he?))AX`a<)el(4Lc^g8(vABed{)&+V|G-AJ~KnLC5x4G?>m^%js5RaP&_YU97Gnm<HoYgz^9>Lq5PEp2|~zf!16veIi$ZQhZR4QO{F`P3asUE37pV<f#p1Zk#J>IfqORRy(8mINJ)d&Hu0#W$`j~-bpV00?5})!49!DyaBr}5eMr<$alWRZGs>RF8H`5_WwrH`)e1QXsvfu)3KrP?a~e}uAQhb+=;6aA#t<Pvl_o}=*wyx3T$2s3BC5W-{*5ZqUhja^n%Bx6sUT1kK64Q)GPrYI3Z_IZ|<!-#QzG@1<ii$S9)@2qpl}#Th01o%F(<Czt|YPAB<f3@I3ecy`;r5Ch6`!8Nkze4AbjZS$H1+QtrazZ4&*}+PY(iu3b8?jw!@VlCzAi1ot57;xy2Bpsx!OgFFAj>$lzVz)`u+HDpdbR~GI9(QwlBqds8+iZn<SYCpr>JW&qhO%7`~U>&>OTW;3(P0zxG5?Ad#0lV#LIe>Tup5y_T*cxsB2G!??@aevuX{Rn79{xSUefIC%Fww1Q<5t<`ak0h4_-BM2@JLE_YG(p!IU?~9cV`xl{0<qt6JA%`NNP&wlO~Jnl(p6oIR1C0Nx46OqsI|2yQ(<O!>3BDW1`Z_wQH1<F4znMi(I(kLGM8w8omHE0-Z=>a6LvLC5#uZfknqMxY3)~ER?)CZ}??qT8+re3e0r_+@*zm{S)V|Nl_<wemt&vDb8qw8!%~(2hvHLu%7w;4}0w0GGut85f9xIrsva)kT+87s0V*62^};lkS19EWD8Y{{3_V+BWJOp1?SeGWT9$#v?cN&gV%L1e-w9S^BTQc7o^JR^7J5Oi`x9xe}TPAijl^K^uCk`&BpCT*e?uy1I9hYUJP@5wY0t8#VBe*^>B`FxY&3YKf{RHwg1FD?|7A7WH>sBEOH~=VUe*XWGvYu$6k|`H0>)e%@Acos(~P0>>6=$onkf1+g?L(3loy>p*1c3-!!)31#sF8$W6}3AJ<jLg7kNFC$o~6vui9EciHbPcc;Q`aG`z2l~4%YLjx146G4GX7DA~Dx<lybc+b-0l5yEVVFJ;Tn>A*TdsT@DEjsmQG+gEOvA5a3pQ3c!*sqR*&Sn(l$q%w+g6<zq`9yZ-JhDvg5@~IXtab@Yy*TC<zy)efPy&VoF|7pCHa8YX2lM2*X4E-W^uG-%zrszhAUX1xe||_>I>g8hZRv2v12PHZz2Y>!pro(?2GTXMF35{o@M5G*MY5&7sm@ZYTdIPob`)(`Hs#)-F^BF(s&F%iA#0=`FhT0tU4s#&i@@e`r)a)^*n)`i%)05`B%rej&wEN9hP^6^C^%uzmctTwpOa*(r80RTE;RYhp5X;-(o?2_aT7}LNsR<AI%?n1`_WFAA3*e#^`j&@@2^wGgYg85MG4YZzBiJZtA6D~`y$v7bVfB*sn&}1K{$vbQc0W*x=fy+aG!UXCS7Klp*;nKfye{OSLKX%>(c6o05~f=;#c=aK&<~z?vtrieVk?BzmNr=fz~<!$8;NmeLTKCpFB^VPn<$RG^(5!&cM)N(bH!?z1)nFZpI_y5Th>hPZvdA=W2fReIHLjJCR{9KJnLFE%G$Gn82D8`zh9EfbV6{iZ(pD$@JpX7+!Mpn*}N*!^eq{uCSoJu2Rz|tF_9c$wnv8+UQGPN$_dwmwUk!X$f0w?mVygNSPEAcS;!DB@Uwho;HSD4O=rXzt&>$DLL$Mwlhwld4W&I!acw$C7)b}-mns!<QF=FPt!B`>js-uBCN7|VouI$kS->Z6Md-1Z3&-Ix#tx@+ax9!AAhJi^&q%t!Fx?3vJ=i2YYKffZZzlQFey8u$EO^s`yL-ApC+Knr`C9nHFq84Ua^DtDIqH{RJmoN#5HIwS@4`5w7t~k;<DN2=zlf)-qk*n!)o>iMbf{ZaHN;bv*WvYO#f_Em7on0p>XG4En2-~TcTrvZWwF#V6zcf7+{yo%s2U~<4AuAs@Nx9jV+5l-&xe~p!gOds|oB0lw4(2?sB4<?x^%~%E!EjVie8&=NC!80mWkMtxA&n{E4JUNQD~Kear`q1VlBE+;yufiQkyOfAGsTeA-fOQtCTe46HK65dco`)XhVp-@NpK(+22Z)wfDPc72Pp&U(k}*#7IHYG#9AHIF{(8w$oQ3kUAg{r>v+sekZ0iFoCAu;tO;i-5LXPF9;4+OTG$7_}Bx{vi_LEs`F7ee-<5m8&@czls;-23uW^`96=m#v?gL#7B37erVV=8TgV|Hzjxto=Ef&c%9*{TW5R<fS#l4)?LTFECCu}fDiz+nl}yZGSE*Zm62vVIA0W)t<Brw@oLV1*3aZN#6K>y<HocZOY;V2fjW!=H8(~BXA)jmLzvK-<>&a|b?c@><*+rMl{+rR(b#utkc8Xy-UvCOLpaA$x6b@Ob2|6MiGo5@+ZSpdQDDgmhl3-?Y|&sx1xHTG23wBK^AYbZDJ!&@8b3ldFx>B!T$!|ZhyzE5wY=*jkT*bHo5YGF6WR*cXC?VIz*_9b`Rx*QE(PT{kKv0%2~T7;l>mqk=Y72n;FL$Q%qO&B+A1tTH0@BsUVRNH$v*Sj-6-grzeVnvae&X)hK#g>Jd8r|VDLU+Y*k#$;cf|c+|f*zUH9<ev&a+e+MGQUoczKpW8`t?*3HvCat`e`mn3eIzZubQKpH>kj8oFJQyXFaf@OrYwfpZcm^0|)8CM-k<RAa-&iVY8kIH5lE5%N@25kdq^U%dh7b$40jHj;kEjmqL!?(X;rI42!*sS{84f3+qrTg*{76)0vsBH%-U4XdhJ>vj6bVvt+j$+uYU};_I46GPqRmS&qo+k^P<jlZwR1-{vWVPAV1Xa*~M@JWc<U(W)`qP7n1t|FA?bWI#0?8W8SToQD$jOb)qw(R|x~mYov~uIr!LM1_23tT2p@4`wnY~Xc#|Tr2j%v=b!)RKTX!kdtdpgZuBMeEBjpc9;<QkwVetE);`}?lKQ!n&mpBR8sA5q?SS(qQp#slg-c~Vu{U{Cz3WUSSG7YoOPPS@Hg)DxDw*ixa4<KTlP03Jxr8{)e;sEU;u3w;=-E#R!`HLWzaPETnV{_5;)enN+EE4?*T_M{F{lNhmcVz{^9<4EdLCPhd(BVwRCg6Q7RdL}859SN>@CF%P^c;4;D(zBz!vZF)03*8rlg(bdsZg%34RvMt`3*^jhwe2zy-s`u>Tx)PiZXnCa`bu-c9deyn`x?pR+j?cPh&y&;ZeKuO#j^RrvIp|1lo1nz+h+T&KJg__>_1s~88Uqd?_KnC%RZ-#DNN6;%3akN4*i3Z)5Z<+Bt|-5jLPylv|Qo|NF8(&ObOa(b;{E8|7eDBXIQ1Fwt$GxKz}+%R(tX^S<T&{MJVdty{TBB>6kXd!t?y*<Z`vHOYKj4q6>o^sRWMuM`W6dH2vvC1@oI3Fx!TB0VQCMfw7noa~KR2-5xoEew+kPW;=2@`<y7_m$wA}NoT)HBi98cS{G<mQlGbghXFmwppVtUjQpWR%M(Dt3-e=2u4~;m{j;x1f+QqH8SnN%lO>ie!=x8Zo8&|3nk%`Z^5(2H{*uQMc*~_|;X~2U_BvLJd6e?zb|Y}+=bUsoxK;}p7t1TM8Ci_0)RmBQjmarR0-LNt$H*&7r*y%5SfI{Yl@PeBp9N*`96V&5o%Xl!cjwHS>mkzO4l~EwOAxejXyH1NS7w$Y7Egyb+}uk5oI(-sp_zSV?w*|+JZ|xPVlx+6oPyuRh=%@bxoSsv{X9O#j350{R&7}Igv|_GP~K(~ly7i2!Mg&U<P=;wI#BF2ha*-{xLkoJkq}6L(bbi4n0W$I=O^53B=<qreZ1RVsq`Y}AgRy3cL_qwA$BhJZ8rIaRUe(CorW}~X&1}`3e;GZEg+gjAuj3>-iLFM5&yDKOE0#DKkIrrJE%Nos^N<7UnI&a4RR~;NMJ>7scdqAqHy-=T<}u30V(+~pX}7NEsinLo2KJFgG(nKke(+8GeRy36Z<xUGw9s3Wu!$Uf~bQCGloXjOUg|2CgG>rv5*b5%yh;nm2Jc%^Uytnt<<!j^gP!6iNbS7tT#t>C5v~i&fgph7Y+}3iOd9^Q1Bjd{|2H#>9!*mp)P-3-`#tm*9E9nJdI{?O?h0`P)t0l5F8V(-klo<MQ87>lk?GJ7BkfG6^;ABSc$|J=(7BD;Ve_vvg){{y}c~?DGqaEdh|RtwGXz;@w~f-X#*BqF*3$(wsQvjI&#)Z)@bgNX82vT{6i~*qucn{BBQJM<T+4Fb_vk+BOx@lN|5%PU=V++fX?gj^CoFJb+DE#AZx4#VQoJV%O`kC{F+K%ZKGiG$<KJt`J_El1L>NuK5_FIpm{c)wvztCpM_nHwhOKrj{Vy_VVP3J9}JDAtp02Rr>1yl)2;aE%fK!yiRbj3@f-tRjhe7+X7{TkE+B-b+QtdVQm3XIfw#(f$B5l6P|v+?E;}#2#a}3_`_CCPiUTE}e<oAoa6-hYO#Ge+`hK~;oWpN}D=(y-!jRka<E@BM+7h+D>D-17OPC+$r+Ufe-ZjXpoa5Qb<&)rmNEX<73E93gxE|6iUW#oer4bmn<+KM-8C_u-)s8aQAFyED>;4yGj<k+VP~q{sCDWAkk0HOSVmfy|gRnrdb$O^(I38Ndf^E0V5rmi4-t{7J2fo-AARN00P%Vy|a}FU>XeP<`w$mkiPe8lgGMZ}kr$72|@B&>vuHS%NrVht@gX?NV*amQf`zj>RYawnOnXI1^GNiH^OE9cK7**M9%7ue~+zUtRp7h6i$tS`KkZSqtb5x%nmjYJY0Bqsvn6ZHi+(Sx~Es%8+n`~e!F9Bx-<lU7+CJ^25y5mt74u@{GQ2_NlpMPG7^#svIuql<pvNO6vY{F2QBp2Qtfz`E%h(&-i0GHS|FAR0d{KD4f!r58PoMe!yH*C;iaW&EEF*@eU>N)xjG#X}H{VUF@l~0Y{V=xO&+EfuE1=emlW?31C6@;`*MM+%gpt73;XYv~Tejn@jK*xYQUBB&^aFaPCNjKFd1X$E;nV4;1E(alx&RfsujJ#U^qH_AI^5N(7><ixj$X|h~rl5TdY!$&z`FQ|zgeyuXh<giaSu6YU-PoN!i(cg(Sd0aUX=rW~H6j!1j?`NcQ^lbVnf|sXO_tshwkmvP67@?Aq!k?-ux+@k^Zhqg+BD3o$3a!V&*y_JqrV_*QD{SovzTP^%{}1=RrBmIX*`8BW3+Ew%qmoG*_uMgPXgmvZr0){n7n817*F~k17cU+;d}JU{$KFew~nS?h#JV;@SZUu-PK4vyeDo;S;3Rwu4UsNTntEjKW|YS<66K_=W7>N;I=g2*$i3;@;-&Sjh~Dco=Ekv^!5t{GyW?+sjg)h(8&%<JIn7C9jghYaBQ15XlWu}I(gILjbz2+*m{3FfPkOF0`ZUf@hY=&x&~|!k22dEPoT<9Mp%><J!Tw*$Ae4K$>t@j^Cu4c3OK;rtYoaU=AJ+{CrTwA@%e^oV=N90V!DGB?jj%!_63&d|9f^J_bO6@x_7s=C`;0|VY?GE;P0^vh?Dg8EOL@kG|M3Q7fQW1xD1O11Yqk0Vi~{B8Zb<JLKIJSU)&?>fxH13<m^8#`PJ?c@VbfVLv{+t(5}HHELs1^dmu4xj?<Q~#Gc5_?xNfr;#Rt1+vu>^vTzQk8AxYDnts}uyHOcA)KD{=+HH)tZ$mpzTeXiyAu=(>PwAc(Crr@9mx_V~oL1t+QxAW&x(I!`ap)MNc6?w9|H=Lf1aQGM5Y`-WYey(f3J&lRtC$Mgm0YrFrwcx(AEM373~gH*q!5!Wh5f?-|K!)0EWrfYui2Gj*CR%Q@E$ixck#tfAE0Y^y)r_pgPe;OtgAG1kMG7|yIN23ZJ|4d$1ql)(-x9nFuI5~OX<<8Y^6c#m+0@8av+}j%{OsRQ8KHTT%;Aw&$75U_Od{La82zbEyba)01<WW=yQjJVM(iY(M0F37|oJaUTK!`Mu6ZJZ<~1Q)C#l259@HtUO&z;`p}6kgwV(1$+JHmOma=DsxEERR5Ap{AnrZd!Ufdv|3L)OY(_`bwp#BgL_IreW?;;#j%5>$@$QXaR-aPm7qtdX`a{q@(eo9x-5=+qV5iI!6e@5n0|C(JzAimpoIwlZtvmWiS0i-`V+~+Algv2nzpkSL544G|OA8vwhgNT+5gS>>_5~*^X*QqB@UfnPXm9az(8~jF5ge?Jf?%(*GFtZd5i^^bB#|5@{G<srKBx!RbC#3UDMX-x4{+&316?Mtb?<@C`piK_Z{iI>2<OZzN1M~VEY^XCLuM{hM1k2=0THWvn5F-`1XPs0Tr}g8%rf#l=I+LQOlxpId4$IrKl{dRi&R|fp{srWba|%$YGF-$gQdm#aQ$Wc+o)wvq0FU&uB!j@PQ>IC2x8$vE8mzPNB}Tp!vVG*wBzj{#<UJoH~EmjJ^?8}o8NIdqre$K;C=s>U#M}d<GFOXiA*|#0^|K=?{6$+pZAbEAV?87kb}{RZxo9i@WHijVwPGrSuVuE8O`8jn5<nldJLR(@uDyvLE>2uwB7;AS>WOsUbry!Z{Hl|*>DnBJBUSyS4hpxFNPW?&sXOOyce*u<%R^<U_)5K%rTdSkRJ>Sv$r0=t@v2}NpQf*xj<FnLEK`~(s*zHF!IL61aI!Ep;u{X&#+$<a<Q@zg7gTmsD>ud(msr?Fl#r;9XtnKRCcGpN-l80Y_T=86vo(@Nc+=K^oX8RX_x3BQ;GXLSQG{I{Fy)Kj#oj|X2=8jX`59~np3g>K$`MSnui!DZC=;AJ>?9!p#DYhLpVn{m-7?{rmV$g<|ats#U4I@(Vqqg`A0@yD7;5JsHNc=f?t4M)40qoi<C}Zo@M){b5Rn(IIAY}z~EtdD>5&pp^ASO6EQlUkzWD#;e3t*Md9kd(AUvPW=ZeBD0mvS&A6nq{As2jwLmRB>%#)Vz4v&ML7fV6l(eQw31r=(bWoXj^}Q$U!0t@O?rOiE0Q%DG5e}_?1|}yv6eJDnijesXH`Av7-iW`cGg$dnvE(4OK$n=Wws8M9|DL+zshX5md&=y>8T-Q{FS^htkMh8Tr1n><!pv*8pP!of<>2d#Gl1TFBW}+QT5Wo2V-O)SZxFnx!quVYJa>AvyUHV3@?T@#Q`?K+W05<d+^~qe0-}|r$zq6k^nhm5g%0Agu|$cJb72iIbVuC+>mgU)rqTtQ0|ArPsi)pg2L^RBH}a(i7OuHkiN&E@K#^8Ek}f_ven%jnymqikkU`C|SDmOVhPnEOPL!J@dXPWF8^z;(`2a@4um+_X{pi1gei^Glq-BZ1wlC2k9ca}Q&S@^0K}8`WD|m|m?%*#YZ9BtBYlz`FM^FM24z<D)IxvSom<4cJ0m(^77feG85}4ml3^MC~0a>uzeKB-xDQ^x}#%CkgU@;()w!a-Zq;fU@VyBBrUFkF1v??l(3eGfm%x0#x&!%zN%>RVY(V7w3e^zg}_)z7~+w|!CQAY4zf1YmRu^~e2x8GI{Sg63|09sDommNY19{J`KvX2A+1Iljvm6{uFr$FM%|4kko6Ww#Wq;%JZww2Q>Ix8Vu9yRKlvY54*H$8&gj)pc3@H7RhPtI*QdD>EuhY?a|8hp(&I!|IPI8^L!9RL2>V+1*acNwN*Qml>AwcP`p7St2?*A~ZfnZ4{?<8r&uE&648$O4%w97top)5rORTPUS5=q&fw>w*N>ZFPYAi;0X7E?=+_IBh;!X!hME@Tg#NN6{PBEJ%P<Caxdj;fD4A`}*YL8I&C8`*>o8vDLgHF*2uYKLNUTVZhJGQ*~oDU>d36sE>(?VgWzYyZku(4`3Q!kvqv(1FFdG%%${zqx@S?Z~B#l<1A}tfE<<BI05_T?^?Xk8)&^hH~mAl>VVu6J$#3*`fAstczzapdoPefn(I!d=zcs4@8JMP+#N|cJi#p}dh?ZpXn`WKI62<qG(3}Rgyo`M*<YG%fWsuVe(hIE&WT7Pl?kb6F_A#90Xt_g(+Jc<z}5i$-32?}(%d6wgWGGM4eK4`P^7*GPq0j9V&am^sfb;tL{zzn8ineZ_cA>p2xzEM(9fI<C*aMX`ursaJEM~F5qfky1_GIcu(80u%;39?9Al<mPw<1`gw*lT>LvvS&CC|>dnlq-n|ElTk~CA~>i54)ttmvmkl&C8ZtKr5e)t<EQ)zrNp<{Z`3bCl@21qPi^~7`JLv}(-#ivKjHjs4rN6uLE-98{b+BGYE$3jE1sg>IDS<%Cimp>G|k}MrYT9<<QAYNuvW)BGs+5IPVt$y!^q3)E`oR$7otzn(iy@K0m%L7jZ{g{0fsxMW|E*HA?cCCkOhzdtj-)en8L*llH*&wm=%uE60=y|*|d5&`5aLTJ_IM!H=wNe6SyA+!@i_|sa&fW6av2=ZAr+chv=SV@6y%66b<%K7}(p0dVF**Q&<)T;_9>l6L3J8}B|IR6JoH;zkL~F~0B~(oFkH%kO?am}{|F7~-PwH~(2<=8iY&+vb^~v`YsiBW=JGj^_qMQ4YddZF*b8zfJ4^%o7>I;^wOUI|dwiEXLj@#JMOhyj{VVv0M_dYkK&HCZB`8h3BwH;Hw$S@>z{r|xp@$ajx8W7W#K)E|J3vf|m4OTakU91s}))vswqgixcjo65|Y<Pxk7c;zWLmRZFQ-6j{tr9(G$)l0@V=^h7J<1QhJ$Kg0ROuY?k8c)MAV=5Ph<y3~pJL4KDC5&q'
    b'OJbo2)@JG<rs`@u?*{R69_!!8W%s6V%1t<#nR=(z+<!cm4VNiURr~@4!VGt$gK<Ed?qSO~N!ZxyG=B<kRGQg35A9drD$FAtK%YS9R9}Xv+PZvxGh6~aG`E)b5ms4g%ntYD`8)Hdgf37{t|eiwR2e|VF!G<ewRK#@RDRVWk2(}z;^JVP-sjw;^ClpIV4?Xmu6HR+yHAGpLsM<6P{Kg@Q~(JU&KCQIZDnTv7Mc>*rLm;vTt$7*p@ZX4EYrR{lX%`&@Gr)W6N|ZHl?;)lo|KdS^V0ZPfCfow+H#l2yyC#oHDRA>t#wVFjy~r6h0ahgDA&^nBUs*N%t4d+8K*|^ptRVQnEA4s-TU;$*da#V=lN7FMXz&YG+XcrNhxDWRCo>K1uiSX;F^QLFvx9v_$bBX3$^NB2n%0kgbrJWJZQb4n{{jL#BG2p%jWU2xVnXvAvp{nwYDYbXx2i}x&#HRfPt36k(<hkIF+O|C;BYALta@oo`?kc)*T)e&RttGMOOFAQom+}>_}YW5Wz1(DJ2DLaZ%fYmdQ4i?kwN7uKl=HiMc`NFS-TBZbfzh3X4ek@E)L<M7VBGQ##|cObf^SNV`(iH)D7@kj;f@!Y+^cF)we#3}c2*Ei+8cZ!-nP9U_6TOsWxhYS|oVi)WRqWSpPE{DtYLT-=`X>9WRGoyJ;^xu}eXFx;Ym*L1L}6>1?7Fiv=uk7D;5CYSD1Ee*71-Ma%KbyQ-B8&D1yY>+Cx0Kf5$bcxd(6$L9koA6ga3h_Z0ccWVft>b>VD7IbFRJYY=sXlwHZn;B^l!o!a+j(z+XkiAYs1b>blc@|js|p3v%(D5O;5KFUje=KxN#=B{3%~4JqGjU&K9Y+X>3zvL`w6IACLvW%<OnhsG<(@*n-~O4wbgLc8Y_Z?o~Ia<TPmK)qBc~B6*~%jt#LUj@S3x)nSr->+7lb1m;br}mOh|TGqZ#~k}D7GwH;G>&+<7gJ4t8*5*nV1burQhr0kx|$*$6TLDVXd_db0_AD%yHDh%+tj)?!TQ*aJ!=hpGO18n-(n^-27hW<>&iD-dD@|+>UBWxqg9VgmiMyn2zcap#ysfGTXwvVSnr#Ey0jEYg-<rpz8m*u(3;<TI!U($bYhu7j}>=tVVNVlX1kwK7zX{gmBTtj4oh(p6XYHwRRG;9#P&iba^`(~)CzB>~BE2<fiHW1X{=-TzW#o8#mu)nh&lRJ;lyDbICOg$ty?b)`G!DI_z{Al9(ItiZfM4p^(A$?8lrN{)-Z!^ATAxTZ(iAOv3kb$B~>D-};RhvxNJAXAQagTPz?hgU`Pr_;#Z-=od+)TV#rL)LRiD1D)G>Zia{^vZ$xB@FcYBGcZ1Fq%;5D3d(lNmF<v?tg3w=n*$Qz-$C303H4JqSQS;H_%9P{CD&=Bez;wF!5IlL9bTNGyoZVA?i;z<@j#Sy!CZ;pQCxemR4CmgC|^*B}SzVnUU5Lh0v863Xdc#klhh04t*$`S09xYQ=DY;;PfK^&w-xgxVC*DjX^Y-L`Z(W=^?jkz%qT&T$Lxu%1~$IuE0w|DDMQ!-%b#lrD?Q!H_=mc~z1WHduEw_#@)L^dcxXL{UPA{eLNx)n9=H^YY_yR5Cb}ffG4Co3oLB0yYuvuudyM0oJj{3KiPJ5Bl|+(be3vZR6#UC8<OF8}SBJM$snt`%=9z^JSVlAg>Kyv29&d)oirHjP<1t2ZLt5-LUb>RHK;Ki322;uxR8W533AIH;A+^Bq@${NGD1{(41V8zO(|;FmHQ`GpC!3x10(*<%TAXSr^;Z$Q1LhtRXfTm0<gpVzq#A&UFOE=_?4^)Q0q8?^X%e=Xzc^swlTeWdob2A&bj5jfqf=r`Fr&&U8s0rZUYjc7;2e#%5=ou+l0HLz$=9dQ3Gd-o1S-G2q2)pR03Cphr0}zGA#{y`O#A<3@OEp^%8%FW{yHkt03JCU`7+j&0#7K_R3xwbLJdmVyZU1EEoNkfPJ+XrBX+C{1vm;Xu-0=4Fj@rRz~fF<nate~p30)MSx`hE=-IzRFYID9x;x_-?81ut)at4%tc{`)3s~%p%}x!)=OeT97g7a_#sB`VG`fuoQL?EW&&0@!BuG=z(EFE~hn;n^9=Z4W9?k^VR0mazFyf61iq)he)f3{%yDwRRq~iPK`EVRYcO*S0$X^JaurxFEcT+mxHc1dxI?YQ<tBKPl?0RB0>Wqc4_PAG#vjX@0I&M_?L}MeLSYj>9<Y&oDrbO*{{B7UDaY!%y7`G=1-5tOb~ff{P#mVy<aF0+U}i)+!p~~J&+81QBjN!%qAwvjzzK6h*h^i3>873VX9YZ*RC+v(Unly2kegceQDMh2KNF@fD8X0^Wa@Qk@xa@?VJGeYzid>>QlA5z~PDVd>~Du#BijqA2Xf8k@I?~d1hQ&DGS{maGIs=XO9VZs^GtlX;burL$cqBVh|<IKxgYY3+xm}1YUIdp$(WVftu><t%>5bYF0i%-1~C^Y)~E~e(_*$rqp8s;q!nLXcVfBD!-Kt#mnidH|SrWVTWrmwhaN8(+@z+Zz8|0X72@y29#K=lg_B((|;ZOx3<&__3fk{!`i8$>RFs;Jtu8cuBmi2@#FI)omLq=))iogAj0D|HN5Ro8Dz7p&vRJyDr2>%9&-vzbBf5g1nh)CV6^J4T+ak=zkqND&lfJe2qTC5bm+$yn=%HgFVGiBEFjM;*k3Uj6W|u~OWXMg5ha@|H(u$qPDEQ^LSC%{UsAcuj9rx>TGwnj<@N}Y;6HSDK7A}=Pf-~lE?;KMaVa9z17xEK0Vgga@}d}q;rhfk=bm}3bh5RxDXoG+Dc|#_KPIFgaLUOaxk@-c5fnC0u{13Y09M<!xxt<sVcp7}Zy!HOVf~Fr&8Hj)<_!FqOG=Zkj^v4g&=!Oi*7Qp#;)r7*Skjy*ayEgfQ_Ezm{Ztc%pfF_Wv&y+5yx2H?z&s|VM1Qx%@_Gb^3c$EFYS*&as5*{#G`~_}tSUmZjjYxh^=c1ZutnyfhcGn`qZ>-bab?2@8jx#Q(J%e|P|<9$8FSpOmPDxZhgs!tSOa*dFUT}Bq$4(gsY3a?X_Y&c9uD{nIDl<FzjiMRH0jj|7s#QSt4_^Rmgj%QS<;MqlL%{So5pCPAM9%tFL#tIQnPX)Ju+rq`YVRfG|5)WY|x^Q_@Mf-7JwL+LJmD9%w?^Vorhjl{ytL_^yC<VKhd@Zx$AQ>-b*)7AHK7Y32X3$5C4fe5HMN6pUIs$vkn8f@|B2NW4b6a9i<3)(9+rGH5}ttg$u}`SOai&Gw0XcDorPE;G5HKUZsFXKkx9q>$&=}ni`SnVcBAyQ)Fnmg;qhCDXVjXU&R4@sX#q9I<6!s3;clXwWN0{_+?vFoE*Cz>=3)=tm>wwQ&BSMOOUQdQWaPFP9?1k3A(U_h1_yhU~UqrVtYbWTn!ix7&!N-RiXpByqUt~lddVhvp>9YlAWq-bcHcURXDsIsND7t*C#u+#tDHOSm3HhXW%7QIwENvrFNIml2hJwQR{e+H8U%1deNhjTT+t~wF*g;Vg9T)w;;;2nnsBf|0lDWoA~s`TE}OGk@**o_aEeLaANfDc6DlxWD)?vkAYWnJBzEoNQ39sf-7WpeU>2sUo5iFSkprigb})rmfflK#Oyq;ON}`j?HpLk`=T(mSDL~*q=qImpy4pbeFBd0F0Nkd6R}S4e1nW*<b+8To=xWqQDtt;sB%V9FQ1C=97wIAOEln~_Nt8wIT9ZPC<L0Uq}}N7G{X{90!)Gur~T%#e7oFZe`xLMjab14AG+&iR{Y%g{f!GEw4VaY|6Bx98A!qH<VsDb#<7jF4xa(NwT}*8meO^8HJ}ck`1+S<Kda3QT#b65psCl{m{F~x%t$XE>OeNW{f;mT!!ZdpGk+_}@c;4L80a~#@u~(Gz7DcInk;SR`9!<qQWhqaiLnD%3RvXM(G#nbFEqKm^eH7Kt>Gu$awh)wT#5>Z<zOa?J^n2S`uOYd4vXaX3=Jod`blBdFavfe_=PCK-4R*_K_`&tPk>}gvIQ7nl)>3vU5&)wrHtAC(p8uEpFk6l=ix2lpFBdL$yyp%g`%OGaL(Jp->h{aFhK!VEW2j@0SU%z(zLC=nSX4Ejg&4RHVr&5MYVh9wUx~p+=!9#NfR6cAnmcj5k*s5?@2;qo(pie=g*AIz<Ls}c2zNE?yiiP^AvxtYWpzxWZX&D{F~t#=X_wj)-io8vuUp2za7echo<}NmYW+LhC7G_7ZIk?=lOQKBRbUIRAsQ(>Yv_ClN9a!Q)aVD>#TmtLjQIB#s^f#l&snm+4E*!E}nCMe!qvwD6F}m$rRp-5q4Y?mcb4wyHI*qCuee52aJ`q`o}gn{br7Z>fY6iw;PsqZ@0VtwOnGs6Sz0xN!O+QI>U5o820Vv^&(DpVAW>pze1<p9qt9!w1!2AM}Ps0P;MXzB_!h8t`HOZrGtWya5upy&3N8FdW3osa1J4TYcnH_;l<}0iT;Q_-_M4DNBdgTP(yHsd*(O<$g!>Z{6PuvQ?ArOwF~8_!RO+3<xuiCSRnp~DXVo!NgL9Pn+8TT3}W0j4Xn_L=S7d~GeJ^}>RqQJ@utd;^vjl}Tj7$@C1lVRDie_qx|?1YNpwW1p7&FGPk(CBn_ByO<Bi7RcH6vybsJJJBp-pZutgfftYK2Y=UF8}<C7ElCjVP#CVNj#;_%VJ)_e^)!(vt3_+(OLUGn|eR?DEL2sM$0cV)THP>{vi$aH}yDqtI6w7PUPj(t((PR{UrdFt0O2I8kEvVylme!+SZ3uv2D#EJRoUG(U}x2_6faChr8#B)-PJqz^@KWQso@l*LF2-{bR8KBvY0Jc+JZ|bW}T{>8;yhs7C&orD1Fe0&HRi&KVJNbJS`DSPPqFLT=HiBjmymI-k(}XwQ0B6Vii&}Xd9vvG*==A@h&4JczHIe=)lVK#&p(7<^k!He((jJ)7J?euqih)ErkB>R-L996l2AQ4n43Rl6E&7BQV6ugAoKaVJEnJQQD?DvbADH>$7v?juv4Gn-Z1fscRo6@Z97y_gnV3ChZA+7cJt!X*g{_}|>d#dG<rmE&3l?e<rwY5u^s4I%v-<A3<k@Hd%<{d8%CwJK$q+wAb#MBr9GpBF&J5Z5*YJ+rSiA$am@d71`-lBEk|ECf1x9-y`P_Fz6VqPDbgNh6a^T*?y79L|Q*+H~kRg-1oZ{oLEuGXD-)5n?oB%`rHE~8FHWc8mq^Iw{P#)uLx)NSmKt4C1idi?eI!H-3mRmzmHGg2_fWi!0coz0^tBR39Y-7~BsHQuhOvCfBF(d9niJQ(-;rXljDg{%$t1NX_Nq2K>tzw`FdU!E{5PQV28)Wwv$%0Wk`Qo#O?79A8qp^)0Op4)EN9sjqvDPy4hr$Ok0%myu8McDo@WYp!<wH(NGL^D9B(F|yryD%xLWESX*7xPe`QtT_HGjWEvlW`m@XhmQtmavsS~8h0esWk2xcMvEOPdG?^z%JBmP#eaIYP&DSU@1-^Gt8Yjz3f0g7bt8GbDSeTdi41bls1yG34WWTbBU+7}oA1#kT_$#E-dj3up&s_7)4&R)5k*ei+;9Dw_9RS8t&Sn;|n&-IlM~D>y)NudB>+qm%7v(zr64TTb`*^G&^A<a;-$nKgk{;`o2c+4luu!E!tUX#2BuZP`smOn=5$a4`tY{7fyi;kcGrg$aNYBZDp6DKajMSL2+8R-7G8+W!8LX8FQ{4*=uv)wNCkK=xG@qx&0d;3S}P@44f!$te#fr4}=Az+YMEhmWD{k>ws6LSW+aPz%tIIhL1lO4KA?#lZe4nX7VDihdM$tBig(2(L~ePw>G03-AbNs_Yi4;>3k#*ISdENhf2C<IxtF&!gxBv7lfksZnqzby=pw_2-fg+pvbwidkV{Qv`3MY#kuPo+|)feJ5x+#aOMXoy)Nm-(^Mb(HaU2#CYv3XJJD7o(WMKb&E(AXg>Rm2)!dmUgb`AIAC4Fpj^Q#ICgz6{XJPVkKA>Y8&t&vlkZy?Jd!;?rLNSdn7;sn<G1yhH3p-MUXF9tVjQWYXHy)hcNTC%HI3J!ucy3cL<O?Q9Y&W)^Zk50A()q}0ojvNr()Ce34&ty!jwVNl*OmP!Sbbfv}C$&CTN>5F|9=F?5Z;kIzWq(S<{}a=&mkf#3JAy0+3U;=Hn-71Jm-!QAv$EoCIT6SwKeu?3@nf;QoLI+aGe-RXS?D*}~5^M1DX*1q!ScL7(octw}!1>=c(VtV`j#;4>Uh%2_95`d0exApz;y-C<iWQ<*z=c=B{PkQ9poLa6gAK$Dlu-peJj1io@e%Hb~+2Cp2EWaHqXLKtwhRV(1m*i|P{-=;n@2Z|{1+cchsQtLrpPAoC+K6axkNGY<kgzK{qQkb)@*d)y7-z2ms0$<Y<GN$R4?<L@V;f<rpOI&!>{)gd~@~8z%V&j9OyLJJe)J*R#I0}SU-X$_OA)3eEC>I(M?&lUkLnp@4vq4t?BORi-$`Cv-TL7sM>)kyjoB<ATcBa0L5Um6_GmE(Y((A)E;=c}5a`e-26FsiL7%&zC=BV-<Q}{zl8kux*%NZ=(H43Gl#r%kYcYlYHK5BTm*GM%j8fzua+x*U8H8mC`mY}C*6EN1$8&~mFw}v`@@-^5fvpcIi{vk8nDWTH58+J)Ai;&dK9#SDi4Dh~CjG3*aE(%{qP@jKYu|$2XWH@_N;wdAoSZtX7=CA<Sek!5MY5w`#0C42ijdnEQ(<4+Z{8tjWo!|9d&L?cLz>r22&e5hF`3jf?rK%C>!emS(e&)0DbkHNs2m)cmtYZ}_AMZhXOqGDHyLwQ$ia}q)k!B41X$HzyOpi4w^<5q$nw@9UIHS7w48GtRCd|u-9s<A^8iRNf!Pht>X@c1@Eg9uLaKV#{2W!WSzKj$XZ4&_TIJbyR@NR75TPmtFvrTB9{6t(oX1oj?YZz>srvWFI8ywCDRPQ%7uJMu{8$r%|`sT>Q<7prU#6o2s^2@}>?^e3spbN*j-@w50JH2>J2XH#B!^c3MblI6_1W>SkfuZC0SY&T0rcHgmm*>zKxy*#Kt0XDsO6#i>Y}~`0pldWECSC+O*0IR+pb=sA#hk&ZUbh6yH~z-@9R4uJIr>MB=)B;huHv$#su*n_09wi~(vGXLjRXO7a@Ue`r839}yV^MjWXyKcM$a;}y`s<I-@BE}hz2N4ls$tuM{1-a4pzgL12(<D%k%t9HYFrya)<X@#`q|Y6MK<Qwt_w=UFpx3dOb3xaJ^SNm3-CoZdWe{H>zLU#<J!EnKIj;LnSmDkNbT!$+D}yOltB&I9Wq9f_vk%>2Of{E?0gQW>FVt<|uR{3d8wTjUAM5>w1D!EoYaCN3quede<{(mPLxJ^eh+^h<3G7KV|P${dI5r={EdudnqiMPfN&NVI-$4HZ{aKq1nBDGo|XDI#3eiTB;^00)QqAy^1{Bq?+~_PXrhs`t{zO8BtQo;2ZJB1ysbNuIe}<QdbfC#5zYg9~)wtuCn#hR!rjx>JN-=h8>OX(fGz4V?H0fsi7f$-Fp6>hzX*{st0|1zVlY0%0zH>Yf)6mJbW5TQ1bc`*TLEre-v{I!lW>tU2v0HcWAnMXvp;DyJ6>ugJW!8b4ic8rVyH%Z}&Pe`pg4hrE<}FsX>K1PBMsg8B$HiZzJxb^QP=huCNo8B?Nk9N(=mm!wd*7>Z(4`j0~KoD}`iDYb)x$jLpD)MvPwmM|60zgnomOiCQ<*p#e`gKWMSm%!HQ6q!={2<6WX{#3bs5#-vXG?=hPbx)fKtkkGbG41IRQ+xh^08D<bFksE=+2tOz56A+UN?yT>30rhoaLqq&tS#K7L8a`t$J1%?cEpX7uj2uxJqybttK+Q!l1Jc$UwMgM#p!pA6nAyi<Hkb5akc!Wsp4jlwqb}HdlaNOvD)$fn<hDG3uE6l8$$MdWWm8FF5ECOZYZo~ke9|L$;?T2sCH6U7NtN%}+!Zge=7t%_J56aD8KH*&ifM1#Vn{@={g?Lh#G82-u%?)<2)7Q4k9No^==7Y&Z(7U(sBnx$*HKAl+6V>&)*O{mY|auhY2M=Mkd=@fHED+G&!V*leDPkg57^AhWSAMW7aPm0SdIx!?b6skXy42reJ39!p4Ho=EYQI`U;Ia-^%rbIg(Z$<#={E>G#Utfct%&(pducuRUEQNgVkr~T6lqiI*Dx9IGHurqo4VVnpDL{C3xHE(=vvCFVBuqRqk+p1Ur7&!(qcD9W9_}lrSnqJ<#o%cxrs~jHs>=JbyTq0k5$i(R=q{Za_tF2O^r2&rXYQ<#^?Z;fg_AA)zOU!7UY39R}%UNj36AhEmWqLq`Er1eR5hMNcmS*ftwmpm+XCVk2#Bp%9{cDvtm<Uf1ghVOiO6XwDu&(zP)Vh3FhlU*@L7o4&m-bCF)F1>N&+wYXo>&qouOL6-6fz_(TB!ZyCClo;ha%RN7^0=tfNJ?l9Kwlg47&YT=k$X%^^sLnpp7>AlnZfi%JwlAQ9SEy|EIxI2<GPR5g72~?w#4pT>qDg_uFa~A8fPuIRXtS)UV&#_;xd=1PfAuaP)wAOvoimw%$7tkMxPugEP`y$Kct@HwB1&icBXU@d4O;rJ2y<3;DT67z7Fj@bVrfV+xI9=?vPhM@e#&ZR!I80F7bwz4OVSfS1L9!OI1F*d9zy=myd;imOjd=j;EGS2Q>9Xyn^5f8ckh;EJ^5>^a#MSp{bn6KKYKHV0<*(hU#z6$M7Da|ACF_&Xk|?NISXZ0-CQsf<itLIt1Xfa9gHwtzH&)3s)k6$CbUO=Sw%1SWZOVMC&~o}Y&TuI-m%-AU9X(9Rm0BysQVhhcMV<TeGcX|*|RX#MT(A6fo5=MBpiDfn&X6NO3_FY;MgWQXB-xg=l(3lPN@f*wPXp1PGC$eu5P3C&XnzY2LPN_-<DZeNnhy{Ex=>|EqIyAd-L6T6nPL~V0-h~Iptg?lLaiBb6HFAl^RomUyXvkI7q|Pz^(J()zWrY>D76F^9<<d6I(ts=3Sr#7xEfwRiUN6=?hx_C_M#6@8MqMk%sex5kl~hepMU91aO4jM${C;k*MRI9oM==aGWPXSSfCLEiX0#-(>Y}tzxKIroICL=qz`@4{8N*ehNkCFiMJ1Y-QB2p<QHE<hjG=p)EN?j@5CH6(rOEA!M2$(%RKE*`|VW_N9T!nlfVJ-P}hrS^Gb^?Fzb%SO&?<_Qj3>)V*}WY%skQ;9tW400000J#S*n-^VX600E|)0qK<mrRp_$vBYQl0ssI200dcD'
))
FIVE = (0, 218, ([(5500, 7977617), (-2000, 6959537)], 0, [388492, 388495, 389776, 388495], [(1250, 8)]), (0, 327, (1, 122, (0, 272, ([(5750, 8211621), (-2500, 2772852), (-2250, 5332521)], 0, [331916, 331908, 331908, 332523], []), ([(6250, 7868617), (2250, 15936), (2000, 5468), (-7000, 2057863), (-3000, 1504828), (-2750, 4876819)], 0, [248115, 248115, 248115, 244470], [])), (0, 272, ([(5750, 2089649), (5500, 5980760), (2000, 3418)], 0, [378501, 395234, 373419, 375561], [(1750, 92020), (2000, 65665)]), (1, 183, (0, 299, ([(6000, 8227913), (2250, 20555), (2000, 17920), (-6250, 641829), (-2750, 4550462)], 0, [291244, 297961, 289431, 287213], [(2000, 60292)]), ([(6500, 3215077), (6250, 4594389), (2250, 21707), (-7000, 2430998), (-3000, 5286701)], 0, [234256, 237114, 233644, 227654], [(2000, 7965), (2300, 15949)])), ([(6250, 574963), (6000, 7775686), (2750, 36503), (2500, 46269)], 63393, [308037, 344594, 291276, 289665], [(2300, 198236)])))), (1, 122, (0, 381, ([(6750, 4955217), (6500, 1815673), (2500, 1723), (2250, 15261), (-7750, 4632423), (-3000, 4361056)], 0, [184417, 184416, 184416, 175021], []), ([(7750, 5355782), (2750, 6574), (2500, 5549), (-8000, 8060968), (-3750, 255859), (-3500, 1293334)], 0, [86772, 86771, 86771, 64124], [])), (0, 381, (1, 183, ([(6750, 5191853), (6500, 1486880), (2500, 506), (2250, 14313), (-7750, 4875123), (-3000, 3642136)], 0, [184404, 186323, 184057, 174102], [(2300, 15484)]), ([(6750, 1980816), (6500, 4544460), (2750, 41303), (2500, 20035), (-8000, 4591142)], 24692, [208878, 228650, 200163, 190773], [(2300, 112366)])), ([(7750, 5482070), (2750, 3034), (2500, 1559), (-8000, 7813455), (-3750, 1736439), (-3500, 87134)], 0, [83103, 83792, 83095, 59664], [(2300, 3307), (2600, 1801)])))))
LATE = unpack_rows((
    b'{Wp48S^xk9=GL@E0stWa761SMbT8$j;k5}>+g$)HjKPC4s1po|By!qLr2z@iUK<PPcI~rNLcPMLd&hIO6MZe37&N}APX#0c4coDYs2<^5whgep;+s1G%(Wy@&-G60u&^nnsTjhuL`b~<=jK;$Yhj?~U(tr@*g9unKPLw7R50$6ed|`N#caq;S;q5u7mtRd1cb5Yw}cbmR;Z82<+P^-0PNNEtZCj#e_7H`K77I~TRnC0eeuq^U&}k6bmgx@@f)!()dO+O5Invna`oX6$B^6(LSRqmuQDCfT!dQB`kLyOo444!gZw=lXbH?78O~_Pl571?^GXT##`6MvdYG}BHUPW><p~iLhY*tuLIw2$o@Fp_f)YrqEz2lgq$WHzLT()8T(DGppFBPBnwoujWs^N@MiIw{Bmkl+>*G;tn|;ABZyl5c;1p8G8SQ_0JIf%{Lp%BS^^cp6N$4i@KgRPDPvW=CCD{*rtJ$oanT3CXgtT@NO3#nHgiZ_keH67oTCRuZ>7YfaP=M)oB*2>Oh!8sv!`h&YL-Ry<e!dg*FiZI#<C}zPs#ku{@k+70aeX@0y3#p~AmVBGOqC<fUAy_;dV0j-vVoy8Iu^F-#I}oy(~*4N3A9NAlB^mw9s3drj3B7qzCQgY8W(AOeOk`!0wD{CQH^EQl>4iGm`#MaJG=9%{oFFD&0PPQb1eFC8_vIEJ_6=AcYUiRfY_Zzom~<YssDDf`kZIQ306JHtGD<Xs}O$dIRS$x{en3jUH1qUw5Z5b$%?jvi*36%o$zi%E%H9zIibn?)7>gS{wwTo^6r(OeDJwbs$EXLIJR<o0&UE6zi)TWt_P6}t=HEmtfhE!O+n{TF_;338;@*~Skg`1=Sho8mKTLh{dS{}bqA_(FJNbv`62PFK8BxQh5_`4m0~#9n8AV;bQ{j8I;<5s1P5lq@%Nm5I$XDd%D5JrNN!_HN{)mOacx@Q+wn@9M2(8Vt%ljbcW&&dpvB1r2M0_xT48isICu*P|1S!rR@oOegt`@}<^5adQYncKBkmi9-&*q%_gxt9e!Y1or4o`A7xnf)tr#}hWvdvUGmZ%z`ZB5+0bXvKajS$(LH9|-NI|`Z(-XURN(j}Bz+<OUjAe?W;6zlb{9O)gE}FwB0zrcrZ^x&+*S*`nJZX3YX5GjYn3Dph>h%oE3Qfu`ctkXKN$l}L%;QmH?5g!vmVfG8UdFnnxqLHO0+fx4b}2dPn!L-&`xtL6L*TAt#PES{AWf05-iCgw$-%&d@#XtR!I)tN(~ROADS(rcR5m^8y4eEt%SLLyHC60_fr_<NhrB=JHUy#N2SpY#wYd0CnhpuIQi&vVgPU`S1HH2qYfES3iMB;6^N;5?{}UnprFDyM4dGyL`A;O*5{kSRhwB+ZK<aivH*#}v;dQ#ABECt?FO^9i{z@hl`Qoa{zn*Mv6tqt($vSR`q*j{^5HFlu8KTI{yol@kH$q=`y$8QPnVXNMY$D3wyn=&qFE`w2caq(bHo+NZ-fi;~)P&#zBhWQp!NoKDNC_{nFGIuN+C+RHo-XAj2)b@HC{s@yw01yfe&($Goaev%VvKwYoN#@vk==nMl2)t!F;;_wY(xPxkTYTak$_$b@DrBrOZPbHbs7a^Lr$s;(Q}|LY+77>Jy$-zICFEZ1{k`xmu;FW+^EHWb4M@TBrC&;JxPR`E%z?W(;KYW5W~KONXH0qK28Hw;_5jfGmXwf0QwRnNj8n-{SO`^ko@fs7F%$^g6@yIWw_b=l^)%v7Y=zDzSN%Pw6<#Y;E|eL?ch3|;Dm?NmF;pI3(NVVZ}nq;6f=PL|6{iT*rons6<JLC?!xa#^;;pg@#FDLm$4hx=9mRXm@HN$J$F;FGSKvM1gHNlnYOr}>eooRMH<{AgsW7FpQdHcJWXvZ@KM77c>$(8*2_V_+J#-0+~)12gW9eAP&JOhouHus$mpHa>XZv24ChUrQaS4S=!URZ^)@LiNp%mvu+>gGvn!n=qsli2Cb%vvJ#^`H5giSp9zH(MbWJ^46r?A`aPfMGM+krO>_TVG2JxCrh3e>kL<4zg*eZ_=0)(-`;>wDoC{@jpCjj7t8;z6<J|N2X^UC)}C;}gihBNfweeI@=Y3D%5V@^J}^F$>9$2rb}*u%@m<{2{jva&?}^vXT4a3O~(HRiTD_M^V>I$evTiiiNOo_^=B9BG{Eu`}RC#XAnp_06#IxmmH^vR9ze=(^i_%gfSm{DVV#WF~rvharG0eE=fH-<G1b!%rz}fK#Ib1h#ARKb(QfQE-{n6SI@`8NzK3E{cubsM+};)oQnqS&C*8=FXW28PpVJM2tD-XR$SHs(pBMj7j#XJYp0y^KTdLmx!xk#U4X*d?;pGIg?$rZtKBn4)S}gr|9eE$fB`-lA4R<TS8+0!ZG|l2HW0!H8zlD{vsTSjSGZA>Y82`SjL7!({gc>pP7GU=v0k_hcI?6CGHuHHuW=?VkQqz04<s_MVk(UJzgfBH6izBfH?M=oTHx(Uwf8o0w3gW%F@bTVrglbkY|l|!fh5LUd`}=kzKuTroSy#)ojt@obe7&YW;XRrgB5u&C*;!L0vgxNZ(yi-*^gOAPvOdSKPe4g(PNLru?yn5h_)z{?T<^0zg2Ww@`l!QJZOi5n#>>tQ(YJI+m3vX2CbdB-hPuW;wwb0Fi6mAnj@_BL6yMn!#)8NFTYd8tYqIQfo`85F?NfZQc#c2<6l7qR^h^<#sary4NFs0^xaQMErgSRZruqF%7lIG7h#}2rs#qRCS{ZP!vacYbVSOegz_U3<)Rw5sH0TYVzk*g}kovL)oqN8P)9oV85&LD(&FV6-<ZmQB(gz@veS##|HrmtGmiHF3@y#qr2>#z~}2{p)f0)T0l#5iQ}(7O>-(9w>}Iv&kl7IF9b9Dw*I?T{t#VAka^qWFj%2E`7{xqX)XKyvZC+{*>0|1pqyd9z-CZrow3lb=DAH!ts&`h%Oz#0MHaY7O<Xa_r@a4|xz3!bq~6F4yVB%KFNc>mgNr;%EJzxl&WNm*auNb6E96@~O?)d*z}Faol<KdlUR^Q~!uV^{avwiM@MBID4ZEka@e{IvunJOrHH5K)jo1n>5ZQxk%tNZg2JT3l@TRDDG1=CzTy|&n+&JOONiZPHTIRs~*di|J-7>>?G_W8@lGMlFmM6iPy;J^nvtW4x__Jz_AMjrzoK9V66pe}M1Pf;?C-5?k+DN;<MmmQJJ)Y5@F{ZLWmK~Hm&_zuZ%HG=gDO(Q%h_c1!<|p#FDotaazcT-V<!@BwPli!xWK!?@IbjJ;M{F-O#8443ZpLA%61IHIamgpCxQ+~g^QIQfUrt4{W%1a_k7Eyc@!_LWEmq0;+W>LY&LNvvR;`{oUc)S#OZ!4Pvrp|!_#zRqufXn(KBdfc0{grw)i^i1r`wl<dw_k3(0Sz?6~8^`ckI~$h-j>Xj<9zAuLGt7SjRPBFo=M*bGn=?3}W$$G1)_Qc-rdP1Ww_z*5?6NuSBaQL2kRY^r{r;w%W!tnYdFk@_rtuRM%MS@?E4<V-Emkp%r!cJCA&a$&PPvDVxh;*{@88<}Wi|h`C>LAZ?NerS^z6^qii{9)hY7mI>e8o^`xUt<N+N(#2ah8e>uI^G(s2KsEl~R<M;c;??%*FSQawClGsKnNE&8ux{LrcW6FofIzAl26v9PHV^22We<Z8?uq3Cf-X~0Z{qKDQqiGPANRLR>ZiS@*UY{FQ5j@g+6;z{Cvvf5npd5`ao(t$vyE_6Leo~RAC_ap3cN@IC|2YkWw03w%Hg=_Ya_Mn;2*$vsb*`W;fwm<ww=R3Pd=dEvt{k+JsHoA$Mr0jS<AlkN6gUa%E$d7*qBa>41imQ?yj2`mfXT$-KGFT37ZJ8mjdb^nlfms6)(ujv}kpfwyi3d&@NPLNNDNLH0rj<4p(IHXM4~(h&{kWj}OhqI(7$v-8r<-x9oe&f9t-WRs|Pfp4r3p{DIazf4^kukoo><F4tO{i|&`SiAX78!p3$!7fHg5-ha5_zM-6p1mWKO;<MLYM{Hfewp<BRo`ImS6$qmIB7G6Ay-}t~OS?>Gq$q5D=&enOf|IG7h(WcgEJE)-tyuh!Cxh2{!-TReEdC^=)(Up(o~0L+8BDgJO#aJV*Qjd>M*X1Wo8d0ev?8=KJF^-3EDy97E*$HpRs{~LG8ldkLd%Wga@PJ?N&Jx)#PPhq{0Y$4TdIbg3z*14qmfraY@In7^{Yz`cca~r6&^+_c>AAiSiOia9`b>+r946MRhIuMTNSg9vD24tlkMJ=AG}JHaDL-(b!!Ig{2P(N-?)T_KI<q(YX8?QbF$_f=qS|dNd2bQbejMB*MO+TZ7FtkImbBMyzf-*l9LUmF-)Ev9&4twKZ(Scgu3O(P|8wfV+mBqNyC!-RyL@zyldV`LDTMKw2sOd1Ww1hR|u5?=UGEp{f%sdr`ljngmj=8JZ|AwcpfxCVCu1q(`|DcjMcQ7jeEol_rOI>@z1&ydXGsRx8#Xb#Am&TK`5M@K~-KgHLy*!WPRi}P?7vm)PqU3{VwocUTA{|38sPv$k@myUiaO3$()<IQ!=S;@?aKs7&>N=u|yaIX76kTky$_`;kkpyA1Nr4NnQ5V)8(gW!f%`^jI>o|Q+W!yIHt-du8nzqJW3~CLuF<^lx2~xgc}5L)UZ|aDF<nkAIV!O1ELqimnk^$2q28tgr(HKYD;xpLLZ9j?~YX>H;g4V!CvtaX0~AWk&FimDQRqub)yT72Mjw7&JZdhow3=dMZFRZOMg$SKCJeq7FvV=!(aaN6RjN{O-#$^9uFWWum%5^T4xZsQ4Q?J7RO%EQtO%y+X=J3m6C#n21@vsoIz-`^86M)dFpXD+uqYHI2AyR0#z#S1y1!+%c<>YN@u4`?b%w>m5ku$Vs^nQp0^TTt2?o8X<6C?2%9oahQz`@`G$4?5uI|N?OtfKJ@#2-!9U@n8Oy3bhkTZk=qaW%a|E|h|9aTdt?zgOHlB?j3U0)+oN$6+@32{@y)^b-CPj-uoIAs0umwU>ru?QFkutmpqga16F?S?}y(;PF&~?&>YnurSTh<Oc*kAdUu#;z7AjyGoMCp_e#k|qx>ZV8Ic`zcR-`~kj{N6|{It4&yP4cpDjMNVNHc$1yI%;hB>pxn`rT=#y>OVQ?4O`^``x24{P73Q91pdu@hb3ByP~tNJZSVyg#2_Ln-6q*x#Dg<W%Xn<9sDH&TWQg1}VHjy|7_`HRy0%Owv(oz}LIRtrd1DBpdW=#<Q+=#mm*W~0a;i)g8!5Q10&K$qlp6v9<-i*Q7iZn+ouAfAs!9eXIl^qM4Rjded=`05`mYUw2hEg`_i>NJzw=W!n4B-p+#Dje=LT+1b1HN^6|o<*+`sE;CJ!?1-I!<6zxUT^8utE13h+ya|E#7mU0Y-3mJsimA91`D0C`kQks3U0oGLod_kD$VfzaZ%A{HUI(BEdXB#P&R2wiP$>dB9zC-<6N|8SLZz-l&H%U$bQJ@hCF+Fm>0qM5<XGzPUux|s}<YTbnGWZmu@2;$xgy4VkqZ#2$?E0#b;8c?h5*|jZ2N7o*74{H2D2zm#F4Z)s-w$%-YAFZUK6?igc1z4Nm;8{CN&CjDmwH6k;ERB&STK7Flv76I9V7&HoB*G$}^PiVkvU%v(Mq6p;?svqNc2-BP$r{pn#a!wPXRUo7W5I{55xishR$4;i;CO->Lj)F7@oGV`BTU>hRU7Ao)$>Jw{%fkcHS<sf{T8#Cs(plN4s*Q2T(p{GG*?^=Ght&gqFaA+rzZ3?#qwI954ptq#OvEM6gfv*(WgYANTR0V@81J_pDn&9rxhDM7C`2m5Js50K+`4&;<4}x0bT&u+!gkOw}g;WqludJ-W+(@#AsS?Ws`p0*f6YtHQSSS6LPJ}ks&4Kc!C2YHc}%<5A1N$Zn@2vY*8m{3_d_efyf&zO^l5}HVhA*pW2Yhz6hA;pn$BOX!wjx&FHM|D-rAaEbiUiYHhWjivNs?c|M<;tlW<o!B*pV#<W2s^!o?ufcN;+C$xJ#8a0dGEUww6Y!DAqPnKh((J|)$t3I&BOk-BYsitu(pcZ-N4-s-EMw?CC6q*~fVLni}cw`WjzYoKm8f*G&?}pB&1jjfKUppNI1TPA-cY|xZnrah2>=QK|sG?W_Dnt0)H%98}4*R?RbQM(YK%SbYuEZ8s-S|m;4ob$NCc-@-BO<j^a(K!8Lh~5Weriso9w5pq?ugi}amuCqh%VrV%@UfmsRPZj6D$U_9YG+4KF1gE(`aX{<Sc_jhn$sk6e3<%0C=5nby!p;Rz#Dc!OtwTp~%is0ML_XFL2I|vJtXMUu{7v6rSeRYv!JT2_0-!guf`BwbgyP<7{5m+U>Ls*w*AjmevO%vQq}MdGm3_e0RNxEkMDNGrmw31ldC1M?Z$YjcDLt!-V{@t9ndE+%$OJ<-&RvyPZSeX>B(&(UJ_Cu|GA>Jp_|M`@;Q_eVbK%YTZ)mrvukATJ8NXJtOj`x2O4Glh$9N<k0hD+lGP)p`mRj?wQp9nWa=SREG_wzOzaE|BV-9<%K3&oPX19$nfoW=pxEDdR8_?qreLiP*;Az>h}Z~lO<~Tko+9Xg68zzsdl865Z>}K6&|WzWc3zg(x46-a}J9Z@Sav7M0~yScBS^ack&@Zg;3FFbE^rO5M}lr<7%|mlbg!?9JtBPDI1>zKWUH>_U$#WGz<TeP39HaJGkc-?uro%qDQ*RQPoOJg-tg{^gG~p97UH|c<n*OQKMVa4o{q3pRf=o7tj~}-LTWs?>nH7fJ7ip>A%xgrlADAA4VtT{RN4Xm4j?Wl?Ha;D^b)j1Q#Yhu<TtOR2sx)k+Ho*Tqa#kh~FabfI*VT(jmgGlWAE|VGzb{F*jjS$MBj&q{guV0J`hS5yLJ0TOBVH`Fl}LNY)WJNIfUQ0U9g4LJpB%IbFmBx2QQ$x~{PEh3Ucu%Y;_1`wwYpp59Z>o++SNPB$*L$+4=$pHmuxcHOrj2yH34(h`ZPf4rd{pA_W!%v2AnP~2=+l(nFX6T%u?AmwtmQBTxWH$bR4dAs|VuwO=lYAN)fa1;Sb^D=~8&tdkp6{h%}39IX!qrym&pETJux?Td}+J)pEKXd3x^k%k0$DqP{OIV~n)NNB|{F;8QDT`d2jHr1(0-m625!HHFHy@Y#P$=>CGXj`t_Z}x8%+K=palq9V=v|GJ>Ig~K$vNB89OnsxOFR}BZ%jI7?w@*8d0V;)%}yX#7Zqov0{^PVFJ6%ydD9O1y>f03gypGlHj=D&ASck!XR!jBsFLlm0(tMyGnh~42~P#`n`^bH=!c^NO4_Gp1<Nr~U@0PdeT7i#eFYi*7J(nbUtANeAy|2hP{x?x(+)t1kiECXxJTjaCGCLG)c~qs6HU<i`_Q-MId04g80Ele<Kd~+2z-!VO%qxuzLs~)#w0_F)(pfoUuU~@gD*rTj#zoEko*IXjm0t^oKN}7{;FTMYYiS60teKskkP>=+Xh|y;hgpH;R;g192AY_Vddvk;J4-LXeKvgJwv7oBv&=o|9fwd&}>o$thk{JkmyA!yK)`zysdEkET@y8Knu)k?^GNW8W7dwBVNDp%6P?98SUVm*lShsoF!$z0jP~mVJI|(!yeNeL?Wvyn48q~-QTu{fS<fpu?q3TP%;@d1llO_VSP5UynfmEw!s)oo2>Q-sQDGinYIs>2lzoTXU}}+?D(|SE%{gV<VZ;Iej%w)B`nclMl%9-{O&|oLOJqYL;;<;r<bm;R792>vXn^ayyvK-a|_n(gu}DrWU2F9`yVo2><FdqiujnKJs*b`+>Vn|vxovmxQ9&zDxG_(H+RiwU_N8g<}@A!<DaGl)s(-F2>^?V-UwO^RfN1%j;g?TG_790*)PO6n+)^PHkJ=$6mYNV9X8Va`{QOlP;MngOE{RTDh*em5w`AbKAryK(#V-vW(w$y8xL&Il7gcyuQUx);9Y&XsEFhC9+6;RRnxZknfi_G^Ai9)YuD%EvO?jnQ%Y^++ckij^l;rY`Ivwp*L-lVBnI`mKftYb>&{ny9<@-cNa~*ht+S&5jn=;(!~zdPZowW1Zc%1R<1^FQ@$R&uX8Y%N0vkRzL_$1^%UsIp0(*T-ycUMPZD{oIlYQuUH(b1RqgCjst%1LRm=XSxGJ!m^v%R~T`3+XW_0JUmI;Lo<EJOlDFr2q47qx0d$L2Y19=LOa`hb0sWH~B)(B-aP$@jmF^?pj_QM3JsSvH%F77G5&&Pz=8D_vy7bo*?nx(j8MsdTK>Qu9P2Dii)GFW$tKg{OEdUs;?(EE1M{WWLedJ&ys9b6r2a<D0egN$}sL*PTy1M!c>w%E67wRUpL{gfTd)b5Y9<Y|;>CcgK>h!M*eyqJD#u`L!%t>tg0AD>YbJ^JhS#r^-b-;qQ>P%-R-9iN0Jm@aMmVmur)%@HWyR!buz0hvNw;(YssnEqj?wwj7!$LxY)f-?I$xoL(|g56Y4>q{}mv+HDoOgp(!T?WQ|ppbuW_r*0Z{{n?6v|Cei{DXwd#e)CuI^Rd&GZi#_hQ*G9H{{<oT+~HPw8g&3cK63y}B68QW=~x*y9b|zzg+6%?Hs`*{G)5#kQ~qnwa5#=XsETT;V>B`;WkiwJJPsa~U^jZMWM`@JrY;Hd!;yTm<a6U#Q=r?)DLme#&YF4{<yK3U2FDt`9kb}Bv0AS2t0R!&^i=ZYuFI|6`Ba#+|J_-BzD0UZ60Hjiue8d_i*L8amr81e<+sLR0Q!hZwsk2-(|$F0LOD`hT1AY=z4y9jx;wb4Afh0%BwBG--|TVbrd7-8+gRzLxUJT3Tt=J-T1)lPr2;RDjj;L>0|7`RrDs{8s@`<I0+nB03R6u{bj!R*fx%V!11b**eG5xg>TTZ#htWNfN0=kpeQYK8Bdg7a3?weCDWO>J&JTq9X7V=OG4J<aK{o|sXZsDo4GgXor0>{7_3!SPK|6$HkY5DdwyrIkYm5ozYg)jWY&KnQ=Sb%c>Q8$leHf!&v3>@qh9(~f90xU7Diu??AX;iuFLduVrLvfN1c&#_dTf8x0<fQdVDv<A<5GrFqK$?4P4QmJEHr${2q~5tSpF3@v8(UuSEr}r(|;h`sEU7T_uN;uA<W@q65^e1Xsb<y@C&X`tlHa0+k5P$Q}qb-L|oaYmb$q3exg775C6A+3~YMbENadMiO$NZ<6}gBT6iUAx5;uWkrw88v<r7Pz6wBE##0+?eYFw|%!_JbGB+I&v{N*{91)Bh9rs-Tq_bFHN3N3dzQ40H_aPmB<yksQCEb7ARpHkbs(Eo^<J6k5keE7$BDEK-C%L5tCrf1hLG0L_($|+dNiqB?h}jaeG8NOuc=_MG(d9CN{5*_1mRiH)^NHS1*79SZ1)G|7R&mK-+p)BV5O7fxsA=JU24y$DvDDhm0wRgmgs%4F*b6viF?mbDL7win1vv8&R|Y>)q(Y0uZap)V_+07SOl;8%lMM%GNlFl0OvziY00_k#x7{YG+^Yf^ocJs06B#QBXu6S6m~bVhtGZltf~GjwaD4}FRZp+L^^!bcw&yX9v+#Kf&8{;q(RHw4xxRpu@g-kP6b4<1+V1*>L&ySMRfW+xO2{4P7KFc@8w$A10n?Y_P8;{U$t5ZO2B1x{+6_?|V;|2N3Fm<tlsKy8UQe1HH`7+Q%t<0a{an_an){q>TV|Q`vc0yr%>*j)B>U(ryxQO_c)3(6fDN-(5K0^U-n=(e>v)ZQK9}macGD0%y&GGd*togv0V(KL$_W769Ab}UGGtb1)<P|SwXN^3WWuPeZr|_uHIgAk$Q6h*CZ8?*5c2n^gJ_7*9TJerYvw$H+!Tb=Y!ODm4n6(9?S_J2CZC{RZZ%V+0cXKmqR;#lwj84aCn$tEg-OpEZwbd^)1Vz<K$6q2b`cHi0V8=@XQdcOMZZ{}q$OokwnL4$(R-st*ogPRVLws%AoyF5#u?@*IfXLH4G%NdsEz|}t$HEK(Wy+P9hlzCh|F)ahx&)aITB}c*fid!uw_W1hJR`N#J&Lgoz#(Zc%9krH0zs%Y{%X5mcp~x`;nhNJ83h~T?K9YKe8U}0QJA_|MfS~G_}1zZIsK+YwH&r{;Tnrg;VlTJx)>)5TqVm0@@0sQF-Qln9gW>H;VY~zS>Ir4sHA|L)Pmu0-<^4IXf~*ZTaLw4*>#<Z|P%5&^nkBtZ65Vd%2=Jcw7~7Q0=M$KF%b*IP3FOQ`xR&Zf{${+TfJjqld1786SX52v4*<s@Ug^@8u!IdBYbo2H!W`cY#ie{S(x+!Kb*@AxhcSma^_-G);tw**e`eTI7rg0ISBolf`btN3|C0)0Sg_2OZRLunT`&o?~Hqaw+8;hI#J4(S~tKUb}h8Rf7@l(3_G6^R0b>Qmc}+D(|wYv{{)(2LNjcyoK^SmRl_z_h&+ZWXboTi<})fE1&O4>gr{T^)FFe;)5ior}V{8Y%<|o5UOj7#LQX2UC5|THtm10`3XyXZ;B)JMI><aF_lk*U{TGC24w7^U}MS6y5L`Aam8b{JZpLqmj>TcjoPD&z5Z5dK7Mg~-wEjrf;rzcG*`hD2{-??q_7uf7%prVMrs+8x9wrOwlhm-Q866Ac<$y6@uk>2#ZWR0DO{4uq)|k!@HW8*;qyrylX^YFeq3T${Z`+CMJkX`b}*xWhUm;))kD;FOl%7`HB+l>$x4|6{CZpJ8g3Pz$Som204%?PDYM(|cdW7+n!|RpT>GQ}ApN+B#FagP*iJsuGEhE7ySgb6Ej!Le)wwgMwVWbj%5<p8pbX8w4gNHMG-PUDX|-l)Z5=U`BAuGCZZ9&sTY9S;Kq9dMr36O~DprM!VzNCLvszOZSV|ka;|l3kKc7DzPj3>GdL{<ta~%Ffn9$r0TSyOQ7)5{?bR#xvSTwa*^{9}^qjwtst2}EUvx6ggk~>`WO4$B5g?cDmdc^3el#=;2EEKz%FfiR{+5T6QGQ5?4l@O!9#v)hmO`7f#I#>dWRY<|Jof{(()wl%k`6Y#%jGNT^_haOY51UbQ=)-ZufWD~sl%f7eWcg5y{IeyeywVU(as^x3qb3nfB4L$n!bVK`n<y-bz;<@z%_%{du0%oDCq4<ceUOCHWVav5nJG(g3P`J7kam}!|N7N+g!CC*fB_gO4+o{gonhK0UJ4rs)4IJ%z0?Hku}2=TXkO{07;@4ndf|5p4tIBDOtQ(bcOO0_E8%zrJZ;I?ad)TAJ#;)q7*Eq8n)3>XE+0u^byfhSv<nUs{mX?yVFuqta($HEYZMAR^pKr?&Pb^pz>|JqnYCxUmlg83j}PWA@Yvvr^?(v~nEsa+OXPGFeJvNXYyADIiBgU_?(UWg0995sTi^}c7agRGe|p9ynam2yvHO+R+OKZens8@rSwwPhn+Zl6A{zaX+b7IobyIA3JmzOeA*9Wk=WN4Ueh#m%Ld~Yl8gpV_U$_r77z|@Mk<#Z`(GPu0xQi-&-E;_NlN0<5L|m1y$)n<N6{)4aEH=<^g?!SFsuX&{X520tzb}v8W0!j9xjrGKUbV-)JPCJNv>zHvKJ(|;AYPC2rffdU2IiSzI0C;RcoWIMQhw-vMj+ul6J@3&Jiztr*>J4Q6J92&;7mFi5$1W;_Z<QM5;HtJxWgsfiOlMFdk=aIbf{HFWJWR{smia@mP)bl0KZ5aXRiL(cZ*Q2r>%m2=$g~jOj#2o=X$t46_wxfaLCsPZJE8;q@)Q{AmSu7+M*6pJx>LX1-Ijnj-zMicj0qTwuWYW>OVLQNCsx(W+Rz7Y7&V7(MR$Tg-2QT^7EC{e5jcXNs+K(2@1d*P~ak>ZJJF=yGxQZwYIbPeIup&3tjSq?^!didUNyk-uaM{_H4bRk#)ORAp^v~)3JFMU%FUFG2oU2F3WGnW^OIR0+>_>9EjkW1(LBdpz)r;G~LvzynW=_94ClBLQQgqx_m9El_<SC&S2M8V1~gKm&qh}8XMF5h~~g|O)=^PA0BQ%8*9)eG|533umC6gRefAlj$S(%Q5SVt#vgG;bu*M)NS@PSv8H6DkvCf^*tCnTR2?DNR&;UbmU}2P{ecf!>G4pD=&k|?!OGz>n<w0*15(OG5_12Os=}=(q%i<D+j+RL4s%_U9j@8PpN-p+_S$^o1HMKUHBJh^$JP?xc*=>j=|CQAhN_O|L0RBEu9f4_*1QWod7#KDoA&%9?MgK6hmYpi3*dW!24<wWXoJfVO_IR=_IQVZ($531&|o+NSrmmBvv9CjBU})!KsTEdI4qfdDahLW{gB8WSf`geqZnMiv-fu^jWI@#BfI)TvT>C2vD;Re7SO02_O+K-irXO*DK^;GPIWn=u!@NHRJA;TBYk0k%>Q_1r729`aXsZTiY@(FskH;8w2Dm3%Rn6el#Z3bj^9szm~0R|Y*@YQQr638<9AZ?MHCSOs|4!6VPHgRH7-4UM*asDu)2{c%3xI^;I~fdEny;l2>N$vDnJ(mx$b8&U-FZqZJ02S6g*|!?bVHV8O=<~lU4(3L_0xR&$_t#<K{4`SU_q_Q_lEwu9>{E8<H+c<aMla@*CIwHT6E+aL>22QWmL%f+=Q1{^2#Y8H#5`60iSv`cSR&ekR1Uv)E9Y<zdU2#NXehFn>s5bIo_Qd&LYCUK(~<qW5VJn6eLw5JlkcDKQyaEus4Lkm?0aKU~g(U>hV>kv$@d2x1p7HE)y<B2PlNM76P<2G7?1>n}Xo69jzCp`)i#p&G|wKwnuNZYm*^Tlob>!q6yjY5HIBAPu`KO`s{<N^F*$V*GDUWg6Tkzk}}gldg6{_T6jLPQaFmLB2N~@BZ#4oUy0^qtVo?0Mt{t`^k!Tt<<r(9L@}-73P@LxyqD<s-=0c6=@xV;@Q)XG2SnKlxNf?Y>5!kFotkysqZuB({eOXMJ?Ot_GW;q?TFoZ&bpFQ<B$eV5(FGbR0kB;wztN$8x*82JDqh|#NZhvLj|ezE~>p#RXjS=kmJ5=N0&Y*w%F%?rsFAhn7W?>OXZG=^nCe!L;b@#72JrS^Z+LEJuor?2HTP&kp^M={cvuf`7ewx`Zxb77RSn2!*Pe)xAKqC5mmN?3eL0}xlnNZF5I4rD-fU19Y!)_ZUxFiEa#HSayz3c*<%BLtj_nyYOl0}s;K8cjvP*AgyW1UeuL94Y!2R;|IEpOELAfTF#A1`3N5~w_`ppoC$1ytR6UCBN3@V^3m<E-j>u)cOCazpxcLc;239y>KOc$1aS)-=p&sSUNmF>@M74WUCnRL}a0|5I3$aZB-p)?pwWT=)o9UI6IZ^bUT4n2)r6?5-(R0U<_yP!s%75x~a|5R!k&M9Ve8+=_h%la~GTKFri!v>?>wzfYu}W7XWtnm1?S{_<b$HAS?Q*Ta8gQ{<KOf(|g61G$8b@uEUO=f^oR#?V`H?*1Ij%5xhPi{d-~-F}4C?hNHc2ons8pp#lo<O5dQ7%d6H-x>Wv1jMj3H63o2X(dKO6*AM*oX5y0`D1cGLcX&~u#%*-I6$(~!~75V}RECE~{1if+W0&`5DRzgVO2*6zYWooPHc$$hg7ZLqLkBk{NPUcbQH-tk~)X#RI*@U_m3`gsmDNY~e>nMPBmi9nUuN?Wk}LED&M<(SkRTzO~z((8^N^$eRLoZ)sCfz#xGErhFXI#h?@gh?lvzEqI_ZqU|6K#!XPUqGa-ady5x+x6-)f{Nxvbu<dudz(W0YM#|8wpkwnI<FV<d<+5P5q7U%*bgliCjcZQWKPqi6hdB5wmcUL&e%fRz$7+Aed@hB?6<VUm~EerkjfhPT;&)ST28dg-E}Vg0X&s3FN&b$Eeo7AbdE;4WTPiUMH_77MKTucK!QzGCB>arh&IXid+EI=<5!CBI(WpK7Za6Y_DFQl*4F5(r+xT)Opb?^m7awa4KW$~shad`vwcXx785nacvZAV9pd-)ruZ@;XjTNMUauCWCBvO`h+%?z4H9y&bD({dl$Bo^Iu|{@E!}f*pFaIdaRehwg})2F+)d5<P&}1@7W*VTaW|M{!!-5J$QF%Scgr_A#MHeTx1Hyl>?L4aK<cJvck;p?RD$1jeR7q#AW3<l0fk~v-eL6tZ_;&>6bCJ=`{pv{UzD|}HZ%%*BFyNa>%p8hh~rA~VT!(Y)>BvpliHIQ;ga7qn>zWdF0A<p2CB(@Teb|p5>l}zM~%b=wdMNRWIoWr5ry-&Nth+8?yA-WCt6Ea*s-HW?~!!Y9~(~!GyXOn6=d~lP6LsB?AKq6Kn*YYaWuK|%Xzi{!4r^Q<q>6%2Ai5O0{-;a*&1)*5y{T~aD%@cg$SL;!hU^-Jlhx9kf&^W=3hb3;{2(hG@5ICoW?pgu4;AzL^+HN8q=wX*>yuKs?7}~CfH`Cy=%?3#-8D3@13F~>H~yif=%I6{?uip$xie`oS+J0n3ls6IhV<j-c5P7SvC6YV}7jp-L}%X2{6$;(dAXIYLoP%P}Ll_wm?r~)UTv%yl<T;f7S&$?c_c=&!^Cg=?2{g>}W$^!J})A+ZJ;R1x54c$O&(&etLD7GjU0|nF&O&qG`YF-YTO&w?E1yW|O+96X#%(t<*-@lDK-LO>AWrZB2%4T8(;K_g>a#Qfw=Q;mkUF9;grp#F;;eGsm6B^Os|txx4+#Hb>U;8Y8JUZ&nDGIB*4Z%{VUqz+j!qcJqlU{FfI3K$+FgUJ>g9YVFYY75su8c*%0ZGqlTPmz}e?@+PBbFYq=gprGjk03`4Qnk`9`W&4fEmy2}%1SAfbwqSRMs(8AtSCK?hb%U8&-3XaL6vS*vOF+yEOZQ55LD2gwtje43r{&{RCL~LW=&AygmlE5YzGgh=8z_hQ31p@iC2<6f5tS9GOLfS`^tC7s2Xo4^J>BL^^h0N5P#AuGOvUH(KB3DU(s_zs#Z$GS=!cT?2mJQkc4Bv8NtIjJEZY)iHkQwNb(_>7+Ne6m==P%I^z5OkY#EvZSmHZJj|$Q)Te$KEL7}vlYE(*Hu!-i8S}31F?An?{!fyit<c?S|Dd+wnE~rAqrAuC}v@MN>8{lZ2p}J$(wW{Q<J9s+m$J@n{5dX=WozxgiAetkcgHaZ7lC!NC_}t<@Jh8->AQhXdYYRzumG9G;4eIkU5Bw@9UGRXojhJ%SUS05`f-I={24o1&q?vIkjMG3(<C5vVIwI+iV{AK_xp4URf*7pIHUmgXN4lM62ocC2mRyR=K~OhO>EDN&V6t2xa=b#=SuJf~xN7bCZ+N%pUs+cC^|c^1{CD{R-pfLAW=Y19w6QcqYRf2>#W%bpb@FzeLzuGtYkq-q2QFSUy0S65>#WhP7n&!Opr_YHwcuFCGKm5HIDl_}6;#6z`t~iSK+LWWL))X6nVcvKn-%B^V<)-Hz}e!?>hmoOPnuhFoy$tHP>u&#{hDA*hVbIzCXjdmM5X6di4@-0*5KEs#Nz08xKk7x47J^Dyg1d_{U9HmiW0EZ$%&>SW$Cw@t^`$H8W=U{MUGnHwGSCt)+}&hzcrw=uHH5Dd_SdB{FmaaYc9fc)NeB;-C<;AaQme>TZF@8II}h#en`KA<a=X^1F=QJYyWQY$rI-qsb(Jxy0Lee@E#ycK5pS+cU0vxsSWmcvR4a6O=euw62|zOObZ~r*Vu6h21klan1sxl1pYtdXm95x=D{?8AvF148EQ-BnKjps^I}(2n%=?yCRnxm7L4Y`6)f!65D~<=(viC@yWGA*np&Tw{EZeEyO6UVCD!7EfR2c+4I+oC!O*zf*CT~~h2Xxw$xTZj^lpX5K)m!J0)eBNB_IkSTa^F3B#6*ye=IxpkFcoO8vO*jY^$yTPuh<u<8ElDle!w-yM)93`B+WkXZE-#Mf=`%*Z>D4Ve_vG4%YVQw`$EQDHjJGSfxnnYOL;@<RdD+SkZORTC8>v%KW<xo<+y%zcPq;{0IVwgh2Gw;R^M<jur@eF>|f@Ir}V8s5ZWlbKOFqIKr1aV-3kAMknq0w<{B+IxrX@uts?TjhEP5kA6H60$Gv@_#P(uepqoLu-Jq;K#hhi>hBd+Q*KQP@D<z6b9=*XeC@2fhAOkiZDY&Z@FQQ@z&S_F2;X2bY-9OLFA$joD<+FMBK-Kgt$L*#UjczoYbsPgQ5@J=gXIK~cfWMMgsnroz1_0Q5Pafpu>wL6JMN#1`=7WH@8ZKMmSv;lMXEiBy!vJcVFUgFbyt);zJwfBU2m2KHdh|$cspWwRq|}M>v5<)b%k&|tcBdTDhIM2nLuYX-OL)vs)hWa%utJ38rtRkkir%l#&|jgFa;b3oI3VFt6u5V-oT~yhZS6bvS>|`42LO$C|^HcA@HkaR2VfeB|;bVSC0oV5TbQOtnJ{OAJLI}8aSa{PmnelmL7+&o4DFvPQl*Dk%Ye8a)pRsC5x)z>p7W)TwxeG*MgL@+cQ|0H%q+%gAkn!'
    b'=N2@;6S<Y!H#qM&*X1{qongRVH1(|}{y+f$rZs}`a{GF9-EJ{XlYHZ4`J6Z}Blzl7pR%B>hLlNVI+Zhlc6;CV=N-kDBroo8bQ@}`{W30-7)(y6uxH}55_jdX3FZA0xCbAJ(!KXiM>gA*tGJ!gDqr5zqdZ|(h~A!{{8B{9$U(A@Q-zGUniaJKs^I(RtvtFkX&4fuV%>hDbiQjF^~ueqQlKe|G^*}&LhRjP^zRkOd>MPa_A~7-vie3bIh*oTMO4at^>ya-9_yu4ShP64t$GW2sv<#>Kn<Gmq!b@wcAt?}|5nL;L(TbbMc>=@S~K+=Z>-hAm`eSo?X%M`a|`Xu6lOnuQcRu=VFf|XoJAVY#*7x`-TWRYh;u#m2nF-$_(#cNhv|}A7<MFS|BWjyzx#&@uS&s{D}(T^?}{s@tGh1GQd$w4L9t;lo2tUx*Thrl6#hj{#s1{j@nn{Vx3RAS;6*KRtOg=cg%Rbu8-XR0(kCKi=Ufry7=G<UYu20J7xvd49C@DdoEl~Nv$D>^o4Hz2Ajb%RAQIVXw!%oktya?j44!+DPRi3cRM}%*gbKJ~0me`Ll^j8)LF;)3?C!hKN>LrT{QmrHD%Z&dJZN2E?=PA<V~hF-y_*|Mu^@>akWxf4qMDOl%CM$ta+gPtBS3yjt!g)mvOpMj!X_<gLE)`OfRbr|W*rn&P#()vzBXKA2HvZ*UHl6B8L_(vmKi#Xa7{;}f|+~MH+F&1rj8aO{HeH8*;VQ42ZEfhAC|+e$qVZI;xZ17>h~^J=_u0dEE<Mut2w%pK46yH4!*}o9}`ms=wDCHn*=C$F_Q<v3avLhsRELmNz|5jTKG!_QSsuigs_NWq7RF>VAp4h1w<FTq>OSE+EnnglKu0e0fAObEg#ub);!uPb$pyMB0VgpDE%CSuz_ML5*;nYYF?p^=ihT=on$hCtpm{Z<R*e;xsSC8+qnKsj6TdGx28n8^7!5Xc~z7LWY_(0H02s>-Pfym6_0aeQQ%VjATVLJkW#O0dCfQ&(Ul<xbMEHg*w*Y?@hL-OwdC5?77p|kgH_bY_!_mAFK$;v`Q$25W^e@=s@YZL5H$-ZSh-wE504Mkpn55Cl+nQS-8<J;Q0X(FJ2)8Pr={=vG)ZholuDS$Wm1rLkSa)+!|5!ur`Q$evPCXodMhK2Crlz=?_r@@mI}<(2<MwWfjDQGBceAxUr7$FFp5ESAp1~ZRQpWhP&l$XtP|9X+cIi09PlJ$(*wa2S*k83&*1A$mrsA3FZ0lQzs40JDBE4>_&ZA2c!kYcBBPQ6)jC>y@3VzFoIgw^&o<9ioJj_l&8@Gcem_-DpPI<?%=nnWpww`|+6j)b=&te7Lt;;_*e0!Yr1ctPug5VQnae$67^qCyjiQYPZ(au8m6eE(_s_4iu4&@>*#Ls}PvZ8~2rjdVOrG+4QgHS@Me*~a`DzP0%4CcqA-?mgb%mE<D131#0-d7EGbAdP`^>sIIf9Rl?s(`PFvq*6`>S(b^+~Ox=lHqN;Xi{VKqslt42R!lWuJ{6)E%_YsQq#NZAki5o5!E33v9!<;^_K>xTbT82vt-SP!ki}FVfv1ec(DlA8EtQT<K<wF&XtXIH<;bvhLLie8JXnx%eK@zjSKA-B+2NR;l$BZ}z^s1|H1<ye^XS5T*^|{bMaWRPvCC#Qn!V1|LIZQ}W~1MzdoHx%sdBqM;hSl$Jf)&LXGm&@)HZk)c+Xs)$f}NE_({W!nJ;J{q!gHI9sQ=)rE!aes8fw>#rS_$zr92)J?seCQ#gGK7tY$gU4f>}9IO77GFSyv}PFFZ%Us1n7yY9*$<Km~TF=?1I5ks}oxAyJ9}J+ya$C7d84#K7Iczk<n<N&LJ>gXR|0{E=da)YtvQ8uZQgqmwscr+JnTN{WO~|E_~E_(m3-ez#%-rpJ%7h;qP<2ZDkat`wkj%T*rYdKrL27ma(xMxR9}VpYamGaU{u%)3iPtUQimOwY3NBSC;+EFI<$>NLnV$AhQ7-zTtPV=l2EU!szwnDc8=t`yJQ~vm-qsHO~`01{xSI{kdBoLy&3tl{=A+eFXU61DO_@v}lr=@G>5^{5{8Q&rlU&vtZVi%o#jL^UNcHh^rhp!4lf~sEWv(4YvF9j`*fn<Xa)z#@lGqbB+}sO$1ms{5oa~h?Gb2gGN|DFV6knqx#*hbaNt>!|(}Xj?2FxvQ$<n%<M4i&t^55ymN*KUEqvau0&2a!rT}iKdg{n9b>@ZiEFL3&vG<y=oTc&eMr(t6BT0(K?%WAj>#Y-`t`USI!@VY{Fmi3&rj%s!n-jf>Old7$+B**<}7|wrQAfB8#&Gmd&)v|KJQ|V?&QX`;sz#6;pm3J-E6q99Fucq!rD*XE5XYu3D=`j?e)6nB59?<LI?m=U7@neuh{8r_^$g=0E><aT`uK7GehJpBvRKK>=VP4HEtt*<3;J~Q*O=enbG7FO4aD7x^M%)M_<?iH2`*5L0WcD68T7r(myigUPy`Om<-|nQFhhBnJ7j|3mBp&5Y8%4gi$SBOGf)}u=FitXWTVr?$BLPg0$J%ICCTX`8^r;VJ<q)VLgcZB970=>oQ~80Ep|W|6@wLMRcU1v@N-PwK4#>2Uf;%w53lVM%PX7);5Xn8!H$9vdR2};eH{Nyw#y^k%UbPb}c^kc_kF=4z{?o#UAiz#V4&>=^M4{^-cS<Y1aU|)x_357Hz{JDJHNq3B;9$flhH7XyDvurQ01_6h;>YWh;UJWw2?{$#skr5TB}O0ECU#M<a<M_#G)n$nPKDLjkW&6F6}ya;oLB_Yq~Z1c=~9D?Jcshz;LR`(4qumFc(YrkvMvBjGn*3DXPs?JJ=0=o4d{mo8@CwAOyHkn*i~EhI53)SVnS-L6uJov7|HuWMsmLY8J%Ewe7r+{Dogy6d+w{v+Y6nQ^D3RyHC4EC)~Y2_)iyrF-ba`<n~#ZE_SQ1%yv!c|3um)0L@Qk>Y1<ff?oyrWYmU`wF^AfTzV7oozz543w-rn8bZHazrrx@>C=xMq)yLGfDWe>XZ~SEqJaY@k84Cn@JeH$)E*nef)_fh!o1uAm7si=LvTYUN~kW!8=QmoY`<{uu$}$Ktcbg_y3MFfUv5(kO^o*0{f-)gt7Cr1e`zHwT?D$<aWFSO9-9Ow=rfQIqv#_In(7->bA>5bq$0QG8`-osDDIwYb%0QjN?_FF88WFdgWeS&gQhez&|ToxJebDLu=D`P@KR}KC=$<JZ&O$2G~_<*#21}Y#)5$%;8`$fL#Fu)wyvbM%hhzvgF{zNyrpco?Dd?H0gB7xTJu$9Et~P#BTW$%KMTI;uSn=#O7*Z|6AXY4eYTbejp9a%d<1j+|;mk@s=|4rR>-@n+KXf%2XWhr;z}H?2DVz#wYb(4e~p+dD+WhQIDL!7eWilg1$w_v$z)?cPfy@O?x=7y!1xxezr$h-?f;g`+liS7nd+WLe6`gFg+wN088-@;0s#ELUP5{{n}irMS`Z)arxAhZBeW3@AgUo+!r`2<4&@nb}4)z(BY&Q4Ek2zXkb-JFS1NwT<-rhqv>pD=NKFin<fJF8~sr1Q9h35Jd}LSuiXQ4dH8ATDgnCQ_IE#ctCe--poVtlJD&&o6kM(a4Gz}bXOY=Uqz--E5sTP1e~e~AP4ACsS9;E&qcUNrZJX7xuS0r7R&-@kg+rHX3tVy-_c>&FwAwVDDs=_XP@ThG30jthA*<8fTL!WVow2P}zuXD|DQWsLsPWNfR`=1mbzru*FJA6VXa?%aBPy1db)cW`C8Gy-U#VVV)z?#q;JA2{ec}8>@Pd%Hu3spFPzNoM@0N5@3u|ayDr`M1Yucc=nk1MJn$RGW`Q|Ar%KbfoS|~6Z+gqUmc^C6v!AQqvZpe`umhIc;yGN!xqZ$Kg0t%1w88tRJE2bpj`-irt*dg?y2YIU;|LYUZ6%Pl8B3kfJuUVDRVhLWyr*PFo_Tm>xBB}CZ*ELu*sGYw81gBu=81L!7gsIfRS94aG^S|Gh2G%Cq7zE^#32~IiH@0<TP0t0h)>axNYuMcJ>fT3bE?~h8^6Ks$Ha=t(pod(7nyZmbJ2N5;F{9?nU)tK@fZyRXmNYoO@KhdMBkubOz7{fv40l%!y|IG0cXxgOsoThFo3<PrZJ*Vjc-T>+;lHE1Sf2<Mq>{9aIhL`BsyXr~_46!YvnjZgxxl(Ys+;-ZxULjNaVWy;!}ScUJR;2d=*m9k*CI`4`inR9BwHA!nA}G0EHuvpzL9A{25lIkMGV0Vaevw=Ip{*tuK67|6WOR@Cw*(zSGHr_)|F7K-T=GA&_46R+fl7h*GSV9=Rm;G(E#lRc(RGu*>T`ZA1m@%^h5thZ=sXR=7Pxdas!%Hf(GZl^O+@^>QQ4Gzm-Gesp|O}Y%gqDI8qv`fGfsD`FaBg_#87yUJ71@wq10E{#Z-;;-B#469zq$AfnM4hh9;>8Tsa4Q82NuD>|oJ82r<e0OS!M`T;(7=BDK7-*jNhIK1(7=>Vn)UpR>>@TBxX&ELxJLDfUkuxzlQaF~{aEq^V5y$Pe;SdZ*gDyRPmt{^JQ$Y+QMv=2_<rC+9eSKdB^TSOgiPvgSl7ZqO;V1FgpTh0%G020%-j+A-qqP^S}FbtHLw`Ydbt)hLJJid*y&Mp2Qlh=quPk!sDP(=v}>0@mv_?G$<$y69DeyNh_x~_XsYU)s<)IkW(G)3`ktE|pCqyj24D+K19Hta&R{RDJ|Z;PkIPzdoL_Kt4u@?|+~f78QnxuI{I#)?yJQDB0}4EM7@xT+>OSN}yVS*jL;+W3XZ;a)9|oBUsyvES=whlRto+ys5`n$>OJd0JE8jMW?d>X?usj3T&}k9(8M^F4g4QFcU9#ZC!<5yj2AZ-w+)2Vw3YPQJQFn*g2k3ZC^b{h<ByOkj)zrFNUC_r!^PGa$9e3f5!EZGCRsWyB8#y1hcQ2n^1`{mtf;xr^HT=hdjay)>cV9HyTX0CeD;Hv#~@!9d-63a}dZ(^$Nb#*T&D8B!S;-)ljy0X%@jfY+!|!8bS-dt2Z!v<y;O@hkp!rsSawaW14!%m`f+t-5E}g4qCA<bZ;yR^q_)4U@)Y+EBgRDDmQLotUCDuQa@%v>|=RD%}#p6k+H<F9byjdEs(chp=CVE<%6{{u?^Om?wD)H}je@KOl#ul=U@w_gPW1HULp#bXg-7ZnL6Oi*|8jlR}^-hqdoE84fe@QaIM29B4QNZVR8msM%2vmU=%$5yAj5a~U7zXc=Mk9Nv|cqgNyS>4WcJXiE$@2a4ZK22wYOE+>ey_WcIBj%cetRS==+jk*Tz5c{|kkupmQ!$$W%mC{AL5N`(>G6&Uc>22iFlN`_B*^OR6zE&m4L1Tz@;Gy-o-XmhTnRaS0{^y;}Jagi&shiVpdMqVvr=<hJZ`q%E;vQuOa3EmT%QJriC*Av?Vd1Ctl_fiePUKouS@@P<4^-(@{EC<+^F;>g@%)35a+@|pyx2%tRieqfX*ek=&&h$NCPvi7FF{8)a@;X2SFjv4P_ZY6TL1P5Ism@jFM<h+swGg=R}s@8au}bktQ-AIYP69<E*1rcq6=Osk-cxw>uSn&8DL!4p4sZ+Dhw{9x+9e<V<lgon{-ZVGs)g_SUZ%-Y^_t&2GZ;rj;oQKSuF4taq(V$(LbLHZLQvGVedJSANzJyiozKT6gQV9#Cg6Wd<q+Y!5F!?A5T*xGr3$=gsSBvlClMkr6#J=46CNoo(N48g250aHK3@|Iaka!q6X|SE;&{o`{BUfj_K8BP_W)rT9T|2v2C9u(L+>ORumT=tpP-I_h`Zz?U4-yEVJ6@CXwQg8_VQqhpp!;%C0HdS#<7Y@PVcoN(05y*N6>wPA)>V4cvD&EVYdjFrYxPZaq%)l&l--fJC&}-{H?5Oif{^QQ3F_>CRvT<!*^uRDES^$P9edrEH?Pr#OHbw)P2lVjya9n=HWJHs~J;ZompR3G9$fXlLukO<q;s7pHoNFkChM>Un?jinHjj!iiOp+45%umdIg_deEWHG*fe4?(YK;bj#Y-zA$H<1s+dbRWw7+x0<MiD~f|LwNmHlP=UZ^xcRX6lX_q>PBhq~54o{`O<eb#<}lq1hL;`I+zLgSsmO2`6<%CU`+;HuICee<V;LjLjkL5y1BhFWy(A><%4D2Ja=)z7TXQsX<ty9z&o0R?(A#xmB{<u|19F#^q90^@u<|h-!m&^zsjF?dW^eQIOBVQ{*s+x$jK}E_YAEe;CDVODm!jDl->wYt)S5Rj3REqghGv4FaGE@2Z*;cH^dVHp_ImPyjbO(cc4NkLRjAUqly2x6fKOH?H0_y}Tm46*&D9zO!CHvObD%bUMrU4!?d-<9GaDeiLhWdSacNS#rvsb*To!g8e&6R}U_2%1Qso-<!~SGEp@e7y3tj7!(j&ss5x~4*8_IL85BIP-$n1uar+=d40F}ItvTiBMR#GZaNvPZ^%0u^N^DP^-nI~j19#0<v$pVLYvkBZgDQd{ft1&Y3Eo@^~m|A%@t$x6q60Fb?^E;bOk61y<FnKG8pBiDc+sRIPak>xPPkFuEQc+>a0-0*VS`Z5cZu;-o%+AGh9rRRn{JL&9Z&tL*mL^UJ`>O5C-<Q0J!oY9)rBqYX-?bT4!U`nxca&oDV~OOG;=7aAmux>i!DA8OZah@o!g2FVWQq378f(Z!l97v!pOT0*C$9SjPSqMM7@ANOB<%lb2Wqlo<7C}OK&ho~I7k8$WzVyO%j2u5U?U|tj@HU=uh{Y|Ollgv4#F}JlO~)(`%`Ew1KTw(onh`<Dr64e8+60e7eh^4hWVMGU9^1Sdg&&3#Z9g~5!2N*`7`^Pc!o9GWSyq{EDerK36fbyQd{5p@~eIB-PIUKM%{GOH@*|9$j$YCWra>wBCYBlg=851vhl#D{chZM)FwPUd+$oIL9`;a*B2wAS1=jr*RlqsjPgj>)+dhEpQb~POHSBQAnTNG1Ic2KHi9vSv#(7|o<2O-+ukvKTs#37f(9-(;m?#(HU(#B`i|;e>Y0Y8U+*4%K;hlK1?`Nj4|D+l<znm=7eemA!-7AiHzfwd|2Iby)?<s*SAT=%bup9el3gE$(pvCeh9;Tb5V1BB_KQ|j4?I~$M4(9kwXEN;Mw6$RKv+Z|KHSJtKM3a5zi;oC*j`Es`KF9*IermR01qFh{(zAxo4m0^st{n7z`6uESqsgY7|SW>`Xl~Qt7iV*0CJu{jRD=>iZThNW42bd{M1>)pz-qYB0aH=M-#L)rCzH3qZUv~<`PTU6I*M`c(=%5x7TTvm}BiY7vX(~+JbkokI?v2b)B)D{qt9|&^4fvgvWB2J>Y%5loFZ&c{~eWstrb{_uST%rz*>B9QlO9P~VbyR+$%mxL+aF#Vnz7u&b8;xB6IA&%|H^Nm3A`tmY$dSp*Cs$HmlIp^s%ZbLa9x9M!uc3x8VOAA?caTl?bYUT3JI?L=~fqa9z-naxMf&m;`$Sls5M)%&a4zK0}5&PJ|rIE+&Rf9S=-uO2zjJ{n}+<y9916tPCHR#0Ewquqd0Tyit&ZOo-Rc$rNnb8W*a6TDIvOBD`^AZS&lh)K*i93U)2EAX57;}i!z-o-G1j0@UCix^t4jZc!YL5Fa$OF%v^2DVX-uQYI0WQ-6Vi|L8*Fq5g+kvM_r9iQh~C;|<uJX178dRBcBo6yC4=syu!F&*<}S^SWtTeo3_y6F@Bp8<;w?4zRcAmD29>2hA*dEjfoUgMzhjyPM%6f^srYsxM-&s9Hi=voscd?7al6?Kb+4GPB<U<&mt{CwcO*$MdkX?E}CmBH9rh(G}%B1ajFi3$cDkRz+(;ogeL{Fyp|P}llwB2^a65Jdb@(ebUDH`L!CsV<!i9W9!bo8x9e`#Z!4QzCbI3Q)iqJ?!^*LGSd0IC(SWKyvFVKPaFcH0AK>B>|!9*fYZR!8MbMu6GSkP%(qE^+U|G52Lb~vZl?9+u%#Kc>`?8Wi6T|S5GOSE2Tk4Wl{!DWAaL#WGO^Kr(Rb0E9Y-b5)K8L-S;BIJ&h+=XaC@~OL=?`@GkoF-K%gv<vs<P+M1>j7<0i)P>jd6l!=Uo;PX*Vc&3YYus{yxa!#Rm6W8eN83fsF7Vh&{5%N=;U7E^wq^mekfHM`O%INJ)A|fLuNcWLg0gdEfCRj<!q~3=f@4{F{mirnDNGUE~c<Uszg`WGpFh~Ic!Z1SbS;Q^u3v&bz^_9cKNf2h=1LWIoFgM3=n}a6L48DH84po`m#M2A+ZNV&z{;KT0>CNAsk!uayX3`_q*YO5$M%stRnx>5_R34VSUjhz+$K3p5+7A({0udramEuWSF4~1}L2`lASE5V^)4o$vkc5V)Bc~x%Rh53UO$|U{hHi>ZQiHj2?vlsc#7om!M|R)zU364;e?cp2>AGS)88Z2qciIgB`P-VK!xkhl&0%Sgl|z<op?g;#fhC89=Z7P!LdyEH0*%H$d0qf5y}4NqrOL<45)bys`p4W#qb~kbcTPd_Gp8SNk6$Y<Ff!@T;>Xs}etUESfmZY;pecdY0*ZBCN2wM22#;j_&eP5kTfsn88``2(&to%L;%_^>^Rt~&v@nY4`B>PAn$<9V!s+g*4A5D{4#SUm)*T<<%*{Hw4_B_VIeGxL#K+r|RzYIkeID!Fin}{>5>*8Rx9C4GqEJJ5O*04pB;(n2X8mqW+OT(T7}rgvOYf8Fe-3XSumq7KJ^%w0m(M9Ym0Su-F85DQu%-z`u6FH(US*%uc=VZ5T%ITT{?HM73f}CsgMB{^wPDN;(w;XQ6SEHP17qk|@t`_vQ|ff;RG<lvXM7@fI#R<qJ-V9j>$|JvgVs@@uS<5j78!vY@p0i64yIh;*|7KYjIiUfrPQMYkGB3eL)`^<qnK#Hi3rZ*;sVx!=hvXInXA{8-AUZ!5T(BMg5IPd@d-F$<+zKOOrU!TnxLxu<Yt4ru35YgRYV$4pl9Ta1OWDD39JQm>jTc|8Rb{|WaM?>ei&Ej2)5y0^#7x(H!n_{j1mR~kOTxb<e#Of`Yv%3TQ#4)uLIU03SfOoZ5UWCp@ftGEne+jKIUPcr-*AIgL7GETixFN=$9F7#$59icVS#Q-Ss=WY-|4qFR%{gF6_5us`?%>=1%0FsZu1Qm5^p=)n3g=PQv}Xz#9x-O{lq&Hv-nYnt%bXMA_j?QB>X3cRdR{e2L8}5=~qE2RqSS-<!OymOEX2k(CWc+;D9e7bCNd0b^S0O~KlIUH~h0svS@Koldh!&TreEqZUohA0eP<*dA$AC7zdIDh4-1eL7zHH%dgYJoz+VMfPqfr}En@Y00bI`pSs*$$uIloL^B}Y2_dGDkMB;Gmj?5g;Pzg3faIhKG^bTY_@C3<;D@wu~!)Q#ZE~t>4Yxj=|yNt50}xM)TS#7k$cam%2g~^m~H?&-4?Tg?LWB9Vu>4AeK{8Gd$rGLgK3P8_XZ~Kty{r-@y@U?@IETRT7FC%QL*S4OY=U4jp^qA16d~oS-f&VR77dAd-_z`FX+#YWO}h0#fC&h`4Uv~F$zI|sUgexQw{o>3AA1kv;eTUqEI8KiGc=SLs~_nHYEIvmB>$|ho5?@(C%0irg>&?yo!V5{VvdQ4o!5S%d~YpC1qsbX>!Vss$%7Teibawm3pDm2<xY(r$o4^eVj)GvgSyXNexbA%GIV)sYUh@QRr9&u%#8Kg}ekN>%O(Wt`1)8*4-E1;Nx!frRdGgiw0WCKlC5dT>Z4yfS~py_9HZ-z&VuR&P#q|YwleGq4TtYar~N|1t(z=R^uNap12!MlEWJUbK|KvLOjN#fA?+E9y}O2xaEPIEdQ=g3j8<Kw)K2gF?x-5@?x~rF)CpAosALi0sN(qCw=Id^^py*9u4Gp6&R}o4Pg>?FeJde1B=cU9j!1B=QQ)&+F`oPg+6$7`0?Ih4Tvw9x4`K|XyPzI1x#C3SjgvKGP*Cdr*)kd<3`W@FjHZ@g*v7P460L5%Ul(*Yq2TiCnh)rakv>gcVgCt`~yw)KT+I;`EBs#&cuv0lNUr<{)4W7!tkww0^-1_9?bUf`tR^a-<LYwxg2Aazxjv<PEw7`w*QgpZo$6_`4CJQD|x&s!iEw3a)uidZ~AL3#Es!Xas4qAh_rtmE9jA20C(!tJiU#=ymJ-YIbrS*M$xSe-~a=SC<f4X2v`}mX4?0Unvl3^#m)_D6U~Vp(c)8tJzF68d8j3QuC)GvCxSGizEI|B+CA|IxL{)_ebabnTepcZL?AX)DklD}|7OtSF#D+5!b`_!?$d`6NRxV%pUZ`>I0J+d57=%!v&n`Q2yoCii)-Lt_15%;HI&fFOz0#j^t2r-Ttsr3&L#50v^2!f<2#|`UPYwoP<3tQ%88n!`?T$v$nqwM5~f*8*8PlgPgPH^ZYNidb<lP5n2U6VB5&5Ir)=Pfaig(mh4IhICVm9eZ>ku9;LSa-B?dl#acv-c?(j1%h(w7EZy3SFiW6uE-Alf%Qd6_Q`DED(&^M6!ubJ6pHOaA-FyyME{b{4_=5a=%)|Za~GhUxbFDct{yX2xEn8DRk-nC!!i;ovud|cyj{;j~Sg>>UTtBj2kgoktSO9&q7u0X=YK{(<}*9ra()<k`(Zb24M@RJTlRPO#YSD9rZReobpIyuxkt7u=arQGgSfmd??SXs%&Rmw}`%+VY)U{R#$IaJ%lb<9ycVD3nLC39Oxv|Jg6#r-nDbPa!D&~3B_?pjt)(&3QlF2axis-b-G$I1_-QvC*)4P&!tT$L+3NiLD68u0O62o@#-n7Fek7$0fVk8}N91C9TuCceE{y{B!veyE1uK%V=pCey6ZZ4!S^{6_>=HFl#F53;FmP<!*PXN@3QnhtW%lIgjxW4CMLVuO9GUO8j*TN9u4JvbOvmcvnPBJjS_cMJ=?A2_X7Lq=<<Plb@)i0pwgZ{PO7bq4TPW3N5SL8X1KI%(0%Rer_kX>^g%m|m1dc4g0C0uHAvC1^C?IKo&RMm|~BX`R43$@;c09x*tr6-I7sZdI2gjpM<~JZrQK`ruQmJSqAl-cU$U_0(-`;8}rOyV~XYS!gYGv2jOAv$?x6nV~V23AXyI!u?k=ck_K1e$IsbV6{Z8l!Ed$b}CL3ubZmADDU2zj~ao)2V%_4aqY7VVWO_}i<+Bc^jGbIs*Sj@*D?)hcCz8r>;jf(#6lwzjxgD5zH~!B8pZqF<48u~v8=-?)HA{rq*_mhJ+i8R2$D6jr`ixMhcZjx{4pul`LbI)1jsdL>f16Vs=jt=`Th$>&>yv_etKQTH)6C&a;(QHE?;m-U6EjV)=A$#GV?U7HWH<`{0wDU|52@T6;YeQ1vevN$j8R+zOzjiBk-2(Df6S<w;V+_R<;$W<t_5b*zv7l5w<S7#4qg{h3?6akoGXHhV!STm_ydYSHK#gB1B3EHU1@fh!IaKd(=$cG!<NqP6@LU-6#>Y8&SF*ck*8KZBP6!`PsoZ)z&PJK?5sTwzC04xT-c9p!b9V>$fs{RD1cG7<QvIMedrtB`>BYgP2Y+qsl##&q___w~jX-qQvMVR|ze5p99fKgQCyCIv}g##33jPFrGv^<2#oTLDGJUEWR7kq6w#_8NV<pKqwO^MS%QNS1gviiaoZwDSjujZ4KnW+VT`a2NpMUMRtNgw*=F|w+03r%t4lFLgwkncE^5@&z-X9_Q1KLVB4Oe^AXVrP8SSG7>K5IShwznyX*(Fv%0j^hWKXxc|0`);7ViVtG?cShx$nga2z@fC3>`gzlB;t8a^80Uu%~>NKG#W+iDiM<9q3(!_3K}l}+tO>TQ2iXYVNN_Fw=29WnX9%1#gO00H-_0gCDdn-tmAvBYQl0ssI200dcD'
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
    require(t==Q('.87') and ds[3]==Q('.023') and eps==Q('.001890'))
    require(k-d==Q('.815'))
    # Each late support misses one side of the axial row.
    for j,c in enumerate([91, 138, 220],1):
        n=5-j
        z=1-2*ds[j-1]/n
        s=Q(c,1000)
        r=s/z
        require(0<s<r<k-d)
        side=(k-d-r)/2
        step=Q([101,151,230][j-1],1000)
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
    s4=Q('.338')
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
            (0,min(91,r)) if i==idx else (w,r) for i in range(2)]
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
    tree(LATE,[0, 338, 0, 220, 0, 138],-1)
    require(leaves==328)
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
    eps=Q('.001890')
    u=[Q(x,1000) for x in ranks]
    require(len(ds)==len(u)==5 and u==sorted(u))

    t=u[-1]
    require(Q(ds[-1])==Q('.002600'))
    d=Q('.359')
    k=1/scale
    require(k-d==Q('.815'))
    late_test(k,d,t,eps,ds)
    global CAP_STEPS
    packed=(
    b'LRx4!F+o`-Q&}RkLMj1xqVNEJ|NMvn2Vk^cA5WEL462kBHSW-BU=Kp0w_q7c_BGuzr*;4dyKn*9yFlm}1uM0*$OMfP>wDaK2d?(%*WPDsnph84ecVR7XHJ)kdF!)n%B$M$w0BbX9oF*hhi3NFNp+8GI?K>B27#N|)yrDq9M0VwbhbTq$C2yJ#V8Urwc91FYcA@|N;8+E#B@6EO;2Un({{l{bEBtqfC?z}?_OJXjpUJaV^Vr#*mA0M=dn7Y(}!km0qVKYUhUUzx|`BluU2ZwcD*;fW6|rT5s5t1tgW<x1tzw}lu!aBR48`t17_|GDjc+0?$ygvWmcw|wUn!B8AU-TN;WVQRVqaW)Ma8CB~p-}0)P|%00001B9sJx0@f)cMA?u=j8-7hf{LVTP@oc^1yBuW00fGplF_0;D%ML<$_qs@*xMSRb*Uj1><+D+9kSfRsm!1>dNdwD9YmTMuJ#<Bn*fx^Ac%=ZKnXO6h={4>H2@7XNv58YL69`UPgInGBq}ffCZwb(rc$4!06jod)S@IJng9d=^&a_7>6@0@+j&-ayp;MspQrQC`kPZ))X8mBXNTi+>$_x+ZL*U^1v7qIJols3t7xlg+AhfKn-<b4YR1*DQw*ltC}8qtI@ws;P*!T&W}%A6t4Xo5X%Sf3iquBcVz$O2HKM7FHpVrYYf38=D{YcxY}OJ|r5Rca8sE#^?AFPxVFvh)N{VciCYEWetSM__G}5*<wo_!v(yKMB*rm0rSg?l0u+p(&(PLvqv~8-<vRbyuwXL!=s#FP?X3SeNX`0Fqr88|N+ZH2gWkt4D%_@S}2`G#kG+)Ow#VriBG@zMg)oi@yS<k%q(q+9%RHI8Qn>&nj+beHoeV$ZPA+t!9(Ty^hqZq8sO^Hx!tZLPUYFk?t(YD&Lv5O+Kr6jacG-}Fhk&TqCOp|Ptu$l;EYa1rp8j{%7Hrla!w`~zg5wf<dP*!VJM2Ix3YKB@{BSnajvjZ@1-}m?Hd}$*|DXoZTqS{RZOr}*DqS_MBMfED?gJxv{118c&sU%DWF-@4(!f3T^B?*>Pj_x|xb+EN}ZF5wX$)YxyU8dw*;I!7VEsfKwElTG%HrYir+_^4n*05GPxWy)HqSmI-6K2z5+Qo&XX3}DtGb*-FW~^p4^!N#8stS4u?+fQIf}!yy2&S?cKYO)_iKyEZ{r^v&K3fa#b=}k*W37c|v{NfpLZev-tWhyW8zr|bcFADTH#r+~l2TD~SjB6oYn93@%@n^onoCg?l0s7TnAa-ha&xy!YI^I-##?Ug)kckgStqBzrf|qm<J2IcjNCC|BI*79zrMH9Eq!EBX*ovbE*-ktxpP?V>N{CmB95mQwy<)EYRD->^(wO&BG_EhWW<K4T*0Gg<5>)?nUx|`qNJ!w{sInSZpxJ*QyCU1jK^F+Qy5B$d|~)WGYsc<1l^!!zu)cE6Wb><EgT6^5k&+uEy&bL_U?wu66GvNw9A={GEs{qAgHVdE@fefa*dT)Hq1@56>@GROe>*)(yVm_DO%AerX{TgDmv3224v>o%R#LUE{>efz(Fc4Yx()xyc>L(;Z;RNRE$#4m=r{=3Oe1UrcK(W4q1*{Fm)?YN@-%-e&xYaTE&>0xw}x|bik<FmewrM*8}mV60lBC?`|waW{z^q88Mt`a$$>8aKKQ6hMZb;j#32^jv6!P*H&wDTe0sIj`gltn`ZL$&9Gi}iMyC(nDN=c>inXm+t=C|dYF}FB4>JO2uho2k$CAFrn&hlGF+-MUkB9rZCZ_7Bm+Sp#w4+ANjSn(9x>7ekHrmVyP2oy#{&2D@8j{VYsMrYzMZa`x>x43w7^FNVP&!g=FFPHF;G;B$>!&2lrHnZzrS|qsg|N`rbWIESJJx1Z6D6-7QTG->{$&PY+3-?RH>UN^6kFv?3mcwMO4a=#F|LeiZNKpHU7J%{(bv$^?Ge{V$_uyh}JeNlq92Anh_Y0mKJEz43efz8Wu*;w3^v6B5YQ*KZ^gGy?afg0Aj$3`)HIKAz!~f?(kM-=q4Pw1M-}9@D6@F!Uuy1i3wyBQCf>BCoY>sqS2fC(YFhfzb#r*tA^o>-KwY}M2d#xE(<N{)XWjeB3e;Yf`RhfrBl~*B&6F3G&bLD{vk0GE`M-8tbjw}9zkLUn9Dw-tFm36dHeOr?<ZMb&328OGi*rP1eF>j!&C8FT`i4`HkP!SS|&xIt)^_+3NuWVV;UxsnMifT$zk8!=Lm3E!Z3`+1#uzOAktV+)S<8%->Yn<>uNSARvS}Dp{1p*LfK1YCbVk?&seq{G5t-;R@IqC+KCl~R&Q+Rr6fg#Es{`_pflsPwTjeM)KRuAtZFOEmG<VWQdp?L3}T7`F$Bb&w9ee-K7Tp=d)xSTPk%l9w}mVE*4!d37`HiEh>A)oG-SrMu4<!b?NV$@X-{~ov~8KRw$){;Y8djzS+Pvof|{{tN|{6H+Z$ACoi@4I8yo&On2-x;Dd+j0UkbiGEseajt@f`mdTm?NUK=G5Z`S3Eh>1|x(W0Y5Y>ZONW}uCX#!50!Y?#J`%-W+?HZSY7Q5#WMjTCASwI<m!N`qq?64D@ni4;{9%}Efk3s6#_VK8PgX3AK$iDH=u!%ay^W@IA@V9}H&&>AU3GBym=HZ-(Fi)2Q(&fS%kN-{#!vUg_VYY>R6He2l7s;etnSIoN`H*!~HEol42*{vxIyvoK!1QDDeY^Yr?sANJ&)`evXCRw6UOD2qrLfX+=8lz&U+M>3IHqo&dHH~9zR+iFO*@-s&R|lR~v{jlwY|X3Zbjb=p#Yu}AD5FBj2o0>2XvW%2Sk)G>jAE-8je`-k#bVPfjg-__ttLV$OEO_?EwM9dEx!8TrYOdWHD!`*EQ_0_)Rin2BC%;AZ6avPLmD)}wA!|-VA__>*I_GRCd*S8Q(>zOELzRABuoX67|VO3mhPu{RMZVul#--M8pf!#Mvbwy&9|IA=IX^Tn!UFIrAsZFYf=>@w#ku&2~lDyQ&ao-?d&wjCNZlfvMMCeOrniOm^D7v1vUttZiy^g5*9_3qaajk84-q>R%$9i8XGj&##2qLO%<(JSYp#GwJSwsVp)Wts%@1Sn>5<e88+Kkt+ZN=mXWm<D%jO%)LU8#C1jKcW}0JWnJP`0Bw9*T#T1yNAtZ@mOiIO#mPs2e1|lh>TC`?Xwrep7u_aR4A}lD@vr(;zHLRIwRtVOXlm%p{)Fzl(lv<ja&9>BQ0>qgpLuzG9BxG4FikkxoFsnwkS*fN}Y9=*8)R1OkQ3%PbQy~j&tyU!2Dp<`yW<wSWNkq+x$zruKv_dgWlEq1pYeHJFvtewP+1e3Qp}yUn?_Szztcjw?gAs_rBB(DoTn2N~?ZZ+s0<ET`zB_e6R(E;x(e8%!ZMj7~ytU-ffx#HSV#HQ@m5`D|qHAVd+<^>8O0Cy26%s059k?d3cb4mWH05-mw6rps47EMn(`y+qv8*##vP%Naf4K_dBk;6Y7=^U?+GJ#Bk27*+61bNsSq1H(9M$4xh_X~&wFO0W+B+n%UEQNw8jXP37Fml5!lhZJsijLZ5R;YDz1O8lt4x|?Fc~y^uAo$DbE#2An%PolWd@4DtZ!|3+jv!ylP1=SZ6W;ka`>y|Hb#9nD2bAyG$k4`YedJ?tkByq6(xuBJUUR(N!T*02dxR^;~&d*hY{(4F;MY^Sg~Rt!3u1NYelu0RI-fPK+I_sO&ZdPH@f6l+ANf9^xVu?HI*V(EM*kfkhGwZw1qNcV$&*<Vq}GxNRug>FpX*%l`*v<GQ^uCXp+%{*$pNwnL?zjmcl_L62e&9G}@9)TE^1W7}lhzrHV~c1ht6TBT8&lvL)szcB+=jb}9>1(#F+_#d*!PjaBByYzs7)DYAT@K6{7T<j=Xd2m>|afr>xPMj#;iD1gwfAAiRgbiALu_kjt>EEoVE8Cz_TMF^ysm5A2GrKU}3{=MtQHYl`|Au1_os%?z|%4-HI<Hldr^EG+de7kbm*j23t#ik2p&}=r^O>C0cqiq`2Nl}+AxleaXMv5rbqS&JiN;Z;7F<F9!Lt4bN+d`TYW#>==O>*HFmn)@<GGs6^wM4><l$#i|mJln-=vE!h4x5sc)Y^?Hddc0qy{>MhjorHfS9hhWiHrpbGvf?ZV4=(0WkaZDC6h9YP$YV<CiEtnxVLU)W8B=aZLoK3axE!_Y>e2^x94t>SuJFHXAuos6w;DmG=6;lZ<oS|#toE|86=vLf|>x7i7jMe41H*_ZsrK8I`baqx=NF6kp;HVS|p2N*tJZrDuPgxI5cYPBf$?<v1>N7W4h7MP?CrU5OD)gaU#zi$)F&On36uPGX706_M7bCSfB0MH2JLB*paPC>H^3CB?3?-29x!!UDpvpRJK&2jMT)XT<MbSuHxJ6xvdz%4_H<yC69f)-MMWAg*lg|W~?O@3}U7fNng3&IhFUvUaat?uLLLI@~Qax`uO!vaSba*cTT%v69s~)TLNM$Mo~L$^)sFRb8j2qdD>#IP%_vnCxrfHA=2-!uMfhP8^Tm6E>XG{Y<0WH5(-I4GcjhFlRL08oH?@nPd1^>QQMzs&MGBkQ5Hi|<#ArCeERn|_I6Y}eP>Q1%Eb<uGNMx?NM$^cg`u32H{%P8x7%}sQ$=<5_ppXn?{0rvmi%kYd8W#Zu&gSgN>(J%SuJ9<Nn)m9VHyo%Mx$()*bHj|u+eDLHL_W@C6+O)Sv8WXN-UaY(+HWS%oYrm`Q5ggD49l*nX48FEY+=+NRt=ih{<eV)N31B_imEa54!!&DHBbPZL+y0M5(p~Tnj<B@89#A(*6p}lj2y&h%a4#TJiknSk1C(``ol!Ri=g#!ZnJjo9Sz|woSBQw~)#ka-H?hHC9z^n^SKiswl3rkdt_s(`;&K8CFRc^Sdi-P^B`qQqdIiTe8v;E6&>$bNTCTlE95^v8iDwsI;b|(l+e)-M21oT({$wzdZ4>*|L|vob5czV3%lB?`?UbY@0@zMvK@Na=WGq3N*GYZA?!sE>(m6(r<30TN5lA)oVu0f2Ve<dh4(dKsFf>F%d}^H|P29YLTU55w$5S$)UV+t73^TUCy<#bksLZ*~|sq(={1OWGJ*oqgaiPoil=q_FHc?aL8qWP=y##B;pIio-^WcgzGLv=HKIQVlifC+q9QAAem&^-(A)=N?Emt+Z%Xd6Zj^`$uy_@?!!6$+$4+{Cw%z)zqx*>G-{SkzTjmH$W0<k%_wP1)M*Fp{x9*f%W2`j>W>xCzYmk|@&6Z|{_gpId4GBFOdW?*I%Q7sWV0b5{Ab@RSovjndnyODCNJN(Pf*qnihW^;l0_h)7Dh>rH#XL~Rn-^;lVfNfd#$x=CdS0ddew6)u~%UpvZZXRvb@o*;cZsUw%V}D87UMg_T^7!ZFTkI###5%pEbgrk9s`AC6$27XrYebH4I4FU0*&^AVAn`Q!T70#!F^a*^O8xnI&#{+a6mLx9WAVol=$aQh927#8+b3Qo9uehNO_iNEph2)?!ZDNJtu+GMSlJttRWIt1+DgTG=&-*7IBq_UzWPWhqh&BPOF*+M{D_Ot5NgSf`PjwYD3e>oT@2trmfl&1+n~cWYi&%NVVx7tebe`5V=St&-BDDf{_q?^&jaa^%RLzw57P7nV9?gi|YjK6jF--NA<Y)}IM@HHHY9l2f$9Zqn1pEeTcg>#xjjis4wA5rD)Hlcq?5;L9g7yWC=hZQ7N+x{~%v3aLyu-*h?G));bbVU~cZtPu>2NtLTS)2$bMc5UAuJODKgNb}qalu<@-rWmPg^4;1Jkd12Fl1h8rlA<jT)`nsUj$Fd!<v^ndbskt^LIHu6sK`uK6?Wr-f?q7w1n0EDfU+GWWD>F#qFpg(Nu2pJ!-@nvWRPTu1I)Uzh%E+;n4&2^FTNYg1!KvZI?6RMS(>$rXwi#Bv09?rMzyy#+J<xqk!@8gSzx1R%6|F8Nci>7E#12<QqRkh$+XoIG*U%IO{gVpEU`vv)v+sC=7hBgGDajslO#2pyGw>rrrQk8T!t%5y>Us(7DI?rp7$h^j3-$D)V-vd!b{XBz{^94D8rs)$imc;Ti(tQCQ_df^SR~-ZH;ZO;=11&waH9vSu(cLX4*lkV`XXkxX;dUNfhc*M70?zf_1U-flnIA;)7Jd`KMd3>M2Dg;nL^ozKVdf@r1cL=r-IWv@1l9%$OrJn2lb_hLH+YoqL=-WT~PuGC>4YP(^K&qK&CYjS9?TP|dBB8K|mkD+2kU*-JlNU79p%H^=Y3{n%-fHA=}viL7f4XpO!t%-Sl%TScTxQLT!Y*hYx9D;74%SjN^Bb6dC0V1z*(Q1;4D&UvVVvBQUN^Y5=mycHggEdH&7t>R*9At`O9nW>>NET*E<BDQVT+h=8JX_!@7Git`uG|eGo*;_GY8Cz9qD=C<pTUfMPZ6TylYfEO3f`ubC*4ag(wkB_E#&k7PD3T?qwo6uNq_&MksWM{>t+dpZ?zm}|nUu`RQ&DW%AhD>n3M!3lsWG#8X;#h9+OX8vdo!nzB^r+Qa}zWbk(xy{Mx~97wHA!qC18@5{OgiaENqy>+u*gjB+30-s*x+pjWFwy|1RMKAs9}Ywh~oI@|;A9(B+fsofRg7%WX&Jj`Qyg#@jJ!RK+%{8jZARwHBF+VGu$hsLe!;nk(^ZwoJ7oSwvUKTdI4ny=Q^1x4$m395?yqZsO8#-ON~@ER<CQ9}(2|xtgneC6;$+c48D;Hd@VF%lvsfy3I!4eb}w%O=SqQLeaPL-uHI<a^<%4v~5ikme87p(X3lDCb3Ic)RrFWZp$WVrhsAyNd#^CsRh~ouZj-uaz9)&K%yx%64DDRZET7(+9J|5ZG=sgvRWp!v8kF>m|12*6ErBTRzJP1%QH2wq{fu75?0DK){QjSEn_jVrb4B((P(QmlVe+IHDcD^;_4xq#w)vVi~V)dzAYV+(<rhO*ZN(HyR8ha>$jE6Fxp0@n*3_yl9rO1%*BXC#wJQjuDDXBsVRdtn?*7osl-p7^LQ;0DUzkAl4L23eXeGUR@kYMme!=wX4zT^B4kmjsZ3(TX=Gb$ZAQ~%+AVDxVQC9eXdt9vm%6%SLaD7o8JL-|g`$>IMBlDiwJ9|gP@58MY;0II(pb%w#I0nRjcuycgC?aVMkR?#B3Pw?lQ0+pmXfxOs+9>zNu^CivlcWVYGjjU7%b5iQCXJ7sTQqmP$Fi<s0}M3#1=7aqiVEm77E*HhA1^{O_@ezY+B8xO|khipYXdM$myk;vr{z#VOG$!zgh0q+j&_g#bg581IvR0ENmh_SqdO5Q%>=oT8mNhw`xVU&}ua;OBGnuZ=80_@4cOGG+TE#w24XG%(>WwCeT*ZWopfo%)*;dn`pAJqQ<mIqM4#LENZsfVyos0wQV*dYL&LgTP<YTYb|I^h*q-mxe6*ad+W9B>Uz}kCMCPK8r0R%=6&auY9874+m_00Oii$wud=#vtC3I@ySiIb8fwPO48^H!ddF#vs4GOOLekXQOj;xcBryt+A|Dg=nFcZ{`|p5gO&fH7#Fd5&(2NCv@MKy&{r={?@a;VOH0M};HGr~2V!>cfjDd4wZ6!&eA~van8rCtYY_m<PC4GJOp(VY$wTwkYM!z#x6KzGFb%K#?MNF>u>(|ciD-|%4LYmn|QJ1{!rYjP}nX59kEo@6-tP)*GD``Rkgs4=c7$`*9zQ;?**h7eFL*W{daHTIU87h&TjJbXM_k8bu+YeaTb&NRrU3pDf-cB(>t5J#y3T0_h3Ys2%wdx8O%2BCht@qEDo7JmPWHDw_I&1HqVTm(o8f3v+Y}Sm*W~$jiTQTfzw%C54gOr#MX6a{8agzVNm-lB#YzOz>$HqK?-R<!V`Tu;&8W}QY3?Yt&U2;kMVRNLP#14>T|7UPA5Y&LA#qY!Js+XoGYAXE7e;G^XzplRg?>W6#hxUIuWSao&hw%bF09Fz~Gf2XO|7l3O1sC8+`h-|+66|gNZd*3@-_7TX#v*?-m9<5*D{N4sHEdcac<vteX2pzH0n`Aj77(c<HOqgdSV!H?I|mvG2#it(Ee?aQ$_yC4o3O@{pwG+;yOLz38&25S?i2$A2nerrX;RX&SFKqA^X`@!h(S=C6hs^dPu2u5*Un<)tc<M686ae{CGvNvUbkrbPu+^Ytu3LlHJC&=Qyyu6X5vq30s06l-wBl#F7^RNNtpb!hHhpoTVLEU%ctOPC>S821(E_Y1Oil_^qI~>C-Lh)ob||f!!3m6)XZdnC=o&i=43`e`)$(0uDN2y%sZ>CV#-+BG;OGai%F)oEin$#K$IR{WKtZx%^sA#6LTl|+$Ks=ZWV%08nEAK0;Izl%v;A3oTsjWsDmOA+Y1#vQLz{yY<D<Fp<2~wN1lFrm%pAhh0@^cg$vZMiy|^;FqBCKYT6@Y8);!LnMTs3+NjowY^(k9y1`peTT~vbGjiJ&TWVIStkT=>S8ENEQLQRpjl$BgB0XJ}S6Q;<*_f+D+Rc`|+)A4*Gfig9)s{?@(%7LTWlK{svlAgLwhUFZ%G*~mYs;jFiY<zSVKAjW)!L(Fu$Hndh?vDCDQjCsro^nuiZIbyQdu^QA%>A;gbK=2GL}({rlN{9QllG1sw)~ZYc^J6X=}o}HIh>sYcpChSv0-7t7B<oRPK##vOV%^uQXd;-V^)0g*_<BO^sT%tVwOCLdx4p`g0qs%VjpQhT4-F$*rQ<wHraCi&xWYlt#pA);2~o*w`(LO{&8h%L=nf)_T&r3uS8}wl*i7()~|%-fsNud5dZ^n5#0j3_dNZt&}KjUEHS9P&+KscTU%7Eri;cTN*Wrt$pv4?e0_ww$jFuwgmu!kt9KN4P3C|7T8>}RW8+6XiLlsv1?k%rJ_Jen`WMKHr<k%x7#@}ubh0IOIObGPbNu;VdlnTF4oCA3E8G5mepqSywdYV!A)wWXuR&BrJatgT1~XrT((KW-p**dG}ve;LMZ@Z0Hm0UCApGg<(;rBc`G-s913T)Gpw6!Lc0`pPSR|vvUZcLBQaa1&S`40v*p&vh@i8ZNry2^tR%z@LO`rkBBSTd&wb}xZP4;#9SW9KUJNhZx>^-qtWA%8{``qO=jovAJ!-9OXTGjv?uOSc;=3&2Zt%I3H6Cu`9PZlDlNL7GRVep$X3-_S7#WckCv1|!att6;K@u#QTehoQ*T**T6xx36%A2M!4P+%@5hgN1vr-2Y5rl?Yj+p4=rUfasm1gOcJF#k8QMzevBDNZoV%uWWn;fo~ix#bkHqRlBOwt`~y42Z3t2dU{H9|&>5tD6mRdPzUOIX$|GSM>GF|1ZahN{L$r`xTl!A#hKd~|BYZB;B=<85@*2G(SX)J;_lu5)eO&URL!OC+dySBH{Jg@ShR;|_L@OB9hAG@hNL{@JiH998kaRe;FIAgHEqaP-gY<UeHgS80B=+3#LrwvzhPbh3!dwid-~BVe0Ns<KIer1uSw0MN1;8=0+>MgP8J!}Smmq(Kl@Fv#*=?!Ru!!UttRfEGdbgn(wO9JUbs=zc+llX7&B!Wn;m0(%A$Pt=kMbAWf-I$P=)Ii&wN-4Zjhe<zu#zJW&ekk72A=&*|*c{X7z%u{V8uCVQ@Vryw;EVfCDLo}b%Y~&@SKw5u#Zk9;1RP(k4VIvb`@P)7@bLNJUGX_e?I>3aD75AR#0Lv*j3J(o0Hu)fs<`nMyra?dh;~@i)fDrD$=e4Yo`|>{@xARNoD|)?h@V+D0KTkZ~%>$yo$pEPcA5tE~gu|b1p%bS5QtT<BOFxf{F_J*ZP7q)R=h7NONK?%?9Uw$EKMv^4jU^ENLV2dgN}d6TPZQvNC+ry{SV@QtL_m-UL=9d~J-q@nFd)WGO>&&g?i-NOn4|~`AWR_10T@Dkg&D0)rrt}rs4;oe_q%yN9H}f(lYIGgwA09;vmY&;W#_qg@?u(;{meH{CLJ?Z+a26=TSnT;VvipsIvaK+W95>lDk@16s6vSxG_fOdvu@Gc;<A+6>XJ-?6oJ<;&NqS*0H8w|RSnyNIM<hsEK&+6M%Yn;xk*W*YAv?5sjlJMF==@09n&VtX5wqR7A9jW4U$$i%3)Z^V8t`)l=+nJIM}MZ#n}$d%h$fUYhGzGTM4A7VoF(?h&tGH*7CjYp4>WT#Nu(?MygiSG-*a{sAU<a61u?8<(t-1jFYT`mKu#{81X#y-)89BC5)A<t>)}*O<AH;l}wgUf`yvWGXq9RT8$RbYKn!Ww$}HR>o2`}*o<N=sH)2*f=Omluu{mN6j4}JM9qz~mQ2)vSxFU)8KyQiu_i=5pNnmM=J_#9EV7Etkw)2UsVYseuwC7VsU{;P(Mw|5G>~t;H$|4D(IHbUVxN1AAfsBNY?`sFNm?rvt%^vHv1B5&%rj$sw=|~JcU_T&*x0Q*UAku%N5pc@O`^`@y5!umy5-r+ZdwypN;}=TuPv6z&}7G=LEOOOsa}jY>$JlqIad*Q>S9WVsYZ1*UOq7K4q98fQzd7;tS_6-Ik#ALl-30b!&0X&aEAaHBG2>P*s#-xdL=#84dvlEcMf}b#W|fqLk0{<0Z0c@LbGi~4^pedmE#EwOg?23d{5o@v+UW{KNEe2QV{=H@eX#>n1qn}gbYXl;{s0@3`Q!Tps);&Vm{^s`P{&rYAsjWZ;Nj<MXZFBWZJ7@PrW-YdhW&5sk2O2O6%#Xq-?<VbeCOrx1DoZD<>{Y6~@cAa+=O}j}JND!-<@AXQ)<qpZGs>{_ex`%LV#1S%ZV_%Cg7^n#(7NpD!Q-{M#^KfU6W%0+C=bfmvBUK6iA11Yz%Y05sc1i9I8Ja+NSK3!9klX{fV7oZ;NBbCJk<o?&Zx@rYnpYUrP-&pqtRexGkL@sdce6p}$fNJL>GfP7(4o-%O_X4)~8Ai+u`s3APJ<(4pGBdm}<II5mo4N82ul|(&d6h2bLh*pTn1ccTr+D0>;XWi(kb!@CfB#K01O|ugjTf1&XvQ{;tS5isc_W<KPq3<P0v$|6@0g}Hcd*1Wsw)>%so~NvasF>9H*$oX^xfJrx?jB`rs&=nLtbz*6LXKK1)W^rKG;PH-bd43cMP(rv6)nrO&^|hSr#Y|NQB5Z1Z+8!#Q#*VH?%WHZR5LBPDoC<9N>qO?Pl&&d=bB*=A_>oIs@L(CO@}WIqR7kErtSeIfN3EhH6mc+4~t~PVDB>&+a@#dB^e6&wnODgGxFPhe!JAIvsS?Aw?=GBVX>@iHWoE4Wg9J!)tO9Wwk4RcX$+NPG;3*T8roVYn;S~iO;M4tCM43$C8AdD=T5Giwz0c8*_q}gb2XNWN6})gX70MRVyapbOnq_X?!K#@xmyx~s4P1Sv0$OlrQC8<<GJ(a&(Ejdi(5F3g$t;jRQ<k2<4Hj7c0f3RleZB_nudlJ87%^Wo+(mrF$NwQ^YeWX-Y)GxGK44c=t^H~qt#QVB0&-$hS8?e3-#C!%_`>EMYaCzwssa}dj~<OvRcbaWm=L%$bH?uXPI#3M53!Q(z9&|7Lukmv095Irqd;t#=BuM&1gl6WFx!$uQp_YiEK!;Wm#uidtv1EZnIX<TWzvZL>i6w+@#i;MpIj3UTb2yVo0k;*RI}}(!kY?My*AoeKk*ajH<$lHEfd#*+CH_Y=uN*Ai?FA40(VM)=33g0v1Hl8ED$G6^*&__2$@dAc~L_fH8vwi91RNqN0!2HmZ~+K-j(A^FJK5yv3+0i7OS|(WYxf7}Q+plWbNK<2PFm&hI0ZX>V<|Ic%q$%^4z6G*&T<392%ZO4QeOcD7rd{(0!BcWe%<nXE}#S!InQ5<RwDl`*;G_bDW@p)7mr*QRi}w$&JeX$_WXEhm{Ob*l3!xUja^R<tJiZdGEoiq<w*XskvmjT>518$&e#LP-xN8a>ult+CN*<+kOURxp*SVNH##WVWE8b5+emMyzeZ+>Mf?%CBj+4M~lxnKgd4)$@H}da_k)N%f<!HYq<?Fy(6u{F`dbtjASJXKSoGJF<?V*gD%&ZL+7FI?O4)_iW`|Y|0DEpQx>e<Y(pN9>d7TTgwGGJYgy<A@^)C0z_mYMMind#v?s$?nxrUnfhn*%MT!=P*@BeHYm@_v1PWd=R1c|^6a@d(<^dfc3d)yK=aHhV0E*^Dk|j%mN(edx@@OL@-?k_#ey4UiUQ&l9@FYfU$m4$K<wDg%QIQra#!BDx?-_xG_Xob6tx8+wA#|vt#9XRg3^1n#*EPxS%k4B&tR-~o$}jwZDsoH#6&{ZouDHXqF&^?TAiT9siSU1T0HsZ3sPS>xDOGFM0ZGD`DNM<j<iKWh!C?4l(e*yWm4KjX)JA%Oq#73p{xj5lSO1nv8I6;1)6J9Wt$dgQuBfGc^0tB+hu)AQmVTuHVNi-rIwJ`rFp3xs&*v0meiY6ZETgci!>NDCfi!>wNA)vhBFmnY$mfUYHemog0JG+mf0kWQd+XbY?jkYW_#ePs>ai`)mu$9Q&@$1(Xl%fJu)f%>$NH2Y*e;cr_6woun87IK~VaI!v0}Q@{<@D$@9yxOU{>OwNtXG*+Vp$+pVg?$gA_Z)uFL%GEtUPGO$xJTNCBYl8}<K6s%^I9Xj^qn5H!;B3Ue~mU%ZcGPaQ>kdthqDXf@*ZLJ$nM%tqiTGKS6YE`t%D`^z{VzyNmFq=tD`{`a<QRYdjRjD$@R%%vJwPu!LnYPknR!d_=wHp<gqFM}yk$zuYuP?848pgLbnh3HeEKttSN8VgQx*1@0**d;|E=}uw%Auy%DOe~1!eUin2%t;1GJuRf8Xq~3y|CA910P0KC_(bTSS*%MS~F!UOL6FcXu@L&4HGh=V-^dQr*yTDDrQ+Y<34kn9m|;nKrm$KY1FxXQ1OR$btHGEHc7tHNvxk)<jSJR9RSEEnFFJI{_|lNPruH?))3?pd%fKtNh3yG<BKUQ$3D7|)Wiu9r%AU=xL9IhWh*Gou1Sr~CFhP3W?Q+T_HF9&?;<VSw<wUEWP|pJgriSYJG0Cod5%JU<xn-11z3>^x@xJFm3{4wQDtU)=VnW5UUub^6l&SEXhns#6D_eVS+r~|WlLtF+7`0KwnHgrv#RgB^IJ7rDOIv2Z9duGdvjwa-eZ=^57aw%W^T40EZcNxZKyOB`&O<R65C|b(SoZrHEdKVTC;q!8Q7Q2cA#4!HYHta%_9DiR3?p7p7VB>S1gjA*`p!jJ+%3SWY%odVQ493mJ<q<M%dcWQBpONX`vD<(A#Mkw5+YN-f>-*=gy^hn-#Ri{bZ`@&z;Q3mW_TZvY5te=XUbn6&st9T384%7$js15?G{4*;{bS^|)5|b}%H=nk{Fu9$U>!j~6TyHd8dMrekdyV7E^yuT5)3rB=YLCedXS29ql)vr`iV3{zugz1z#!+2^$1DXb3}L|)RWg25z_LPvb5C{f1JP!j?CZen-3-snQY?zukenuvxY0T3DEc>8X9Xgb!oWHEpo9CTxBDebd^rOpX80z^?@i5WBU*pl8{teCM15P3HwZk!91x`|NK8;ZdW8iZbpqjvRAM52|pb2DnNhRLz{Z^}d5C`c(JL4WGVWB8L<BlTb%hOAR<OwE;mvYMo<w5(Z_XogZlGg6e^bBZR-4T)mbl-j1$TMF~PJfrg>{L9kYFP?n&8S2=Pw0`F8wn?#rX)6mtwhf}$8THG%S3#%S&E=UQqR|(o+?pbpq$Ji-#kKw(ZnpByw(mHUg|%lmh-oPDy*#X0W@%Yr8%j%2V?ecRO|of=Hnjw5SZdIvike!qp7p|JmeyINn#?8=wy3sRS({O-1gmDPviGnDNVKJjwoM^RLG75l=4`JDUSd~eRr68Ue7d_<O~%IwL=sFb1y*w@F^r5sYc$bVt(1*JzFxn?_czOA@$pcTAsEIZ2z4N4RAF;ULv!8msP>n?-tzUO?VfrlNQi`hfRxbULnZ}k3m3M))%~PDa^)x`@9z)z{&_t^?JCbLkXRnu1Xd9Rf|4qQOI3lfA*(T{YK=7&Bu1KRT-#kL84T5HL%Wk{yyDs%(!B25@2y-#vQ%Z6Yx&c@E%JD6eB<RB)|<%lO!Fl&DHB?aM~i1dV_kD*TDp4kq5dti?~a7FwM%AF&`;NXAgY1l90@HVv)?QF=LB!$-ntC}R@_9}O*W8IVvQ?9D{c3kEo&Qo?YCarH$eQ1@^2;-+TSh)Z6;Y=JelU*%;)pNF;+4NL}Y!+aAt(%qKt?H#9Ct3wT&#6$uc(4r7an?Eg7{~+M8_D7DGVNNX@HbR;;C!ty*KFI<w2IVw+gAeE8;YDn<s|Ar}}_F(F*G164v%F1V(onj6H-<i51U8)-lb+lolVkOhFITNuTVH7al(Q@Bk9ghFlVV8%$#WH<qk$h=2m`nGb}=WdC<$6BiHa+h<8PxZHc?Y7;lD+byurlv7TYG6w>lq%VY4VxM*X-Z2g5n@b=ZAddiMp_L=;{Q)yopx%!#@#m58ZcTdG9K+aG}=ll9UJmy^4mX_!0T+;5U~Yp)HNlwHEsIeO7O8v+ACT$vo^A9Kun=BT7Om6)h5bSt1QW8Rkc8?AZ+!H!+v?<US#t}WV2<e#@T6@Ry8)QZEB{<Gbo5HmA2B@D{6(YTM}&vYeQ^SX3Zv1wJ>FEtx2_JqcU3nt%VBNTEc43*&9i++d`UZ*<yldeedhWbjoa5Cd9B+w#8azn^}gesS>S|ZCO#0F=Cr)%~7;Wfwr`^MwjKcYZ<8<Z!OI;Xsp7vH5IX2R@Bx)+7nD$6<Ji(t3zZ~meXdFZ7dU7{~U~CWT+IaV6AIbn<!;qL@8~SBWg8etL^eU2vWAptlJi}GQ6*i<!ctz8m(hk*fkq8jLM4sD{cX?dA8t@s}^8eUv0UiHIq~^n%V}Y*xA=9^o?|@Z!v3TR{VCFO+~ULnvIOqDWs&fCO{QU7R@bUu-R)hWUwWMQ)Eq1QfoCfPk81l@pcp`TV`*Myz&A>nzb=lO0k~ZWf)eLY@m?Uwk@KWS(UMcV_L?>){?4fj1ZLDXqpN$R?Uk_Z5gbh&>|Sxw%Dv})>|tLHl*4sP|Q+WYa4B%s*6%>Y9noe+StWWWX5Ht)mqZpDr`p7GTAhtqheE5FwKpl8AEKDq-rIM%GtJ7)+wxtZ2_$Y*1cug)fF_Q7R5wrhMI#KEgK<d)LM%}D+Qp^6oW%#sMIziMX<uks+(o2L`Kb|%ShP>Z5S+=reaYb(rmR>Hq~QoC@nQ)n#zn;8ErO7PUo^)*|6Ge4Mu&n%|(yZYnevPN@BGwO^j<BRFx$Zl2c@{Y*+jH?;(nM{@wZLb3#J3U{CM$?)>BV_igr?KeFh>jj~wLR+CuP4O<q28ybqKVpeHsjrrQHXelv>h=UQ8iqN%5Q3Yt$G@8vaRMj<1jTVifikQ%`qBLk_wv1L&V_Fk4V^YeEqNufmtuorg6-yG(S~jt^N?C12)X0Ly)NNjEb!|x7Wwb1^L9EJKYf{z{NX({FY>^VSR!v%rnu$#|G+5Nlvr?IpXlOLbl8QE=G;1?ijM&tMtz?>Lwhda+No;0qsuiNyTWz$ll-USY)C$=4<RJ``Y}s3Fs5Na`DQ0~9-hP+AE!F|n+iRO>wMDTIe_c)d>$a0nmZ2?4Xx2hsZ0l(%qibz3GYz(=(pI!-Qn4FUZLtu|wR^g=HcMnEg)JGY7A;2GM${WotCh`Utr&wMRG5`S6{Nz;2{AO(+DxR)k*twoYNXhfMp7h-ks?uTEJJQ>t;vaLHLwYzW@1v5i4ru{Hqeneo#)?&e2-wO0(4N*4K{{|hdp}di){5~AgZ}VqSIAe$@0mqI+|IFOC~I)rjps4Fd}KR(=Dc`X_}*I(Y7VAtTtj`h_aN)l!m0X)g;v-jin5cCMcGQZH*LZw25qrNhK6vwveU~WV2-oRbn+jVzE?YG4Z=gEiq=Ps!d8H)JntK9P`f+=9P(sn@qKaTC|MIX0?XZG}CD<sJ;2byv0SaZJC6!V#QzSYv3V+`Dk%Je$#TxmQFMApPOY!dOeRW%TozyscB^j#ub^VmA2WG+ZiIZV5S8#`DSgo17@Qsu&f%fs~c4TYc^VKiWr$TY}5(@w#=hx?{=}gS}SXHiX?*;&6{Fop|VEQ&0@4sjj6J#YLTlnwyeQzw1q?#%1Nby#kOr55*t!s7Ro^yLu%MM{n?G}l%=VbG%2)djil0JWg2Y|wvAS8DrH18*()WAV>Pxmjhe}|i$$+@ZMHFJ+a-xIYBnojY}p#r%&nxR$~Hi@rLFm)c9oh{wNq$q64=eAn^v_JGGRo-+fbQONlA%llx&#RDWs;E2CZV+D$4~$jkYw+uvDZpjg7H;uGUD@wwV;nQ&!Dwm6lnnMx<g5z3S@)vt?~f8Y5#<8X{X7n^Q|OHD=UP75_iyxX;hq{CBD0wxk#+k%|H<4U#s+jZ=R2@wV}$QMU`F=XBVuSZb^r=e^~mp3W_Ea`KCASv5x5'
    b'-d>yjH^IE_*-TT}(59xt<%a~Q652@Er7W>aWVT3brA?JeYy9bQ)mHy9|1cgkg)+lRs<3NSq*RP#w8~{Qg%u{+VQhtkVuciymdZrZN)o7IOq!(9n`pBbn`<&M)U4T5sf{g`YHLQZwVOzdpek0|P|9otZGuL`q)2IrD5O(t*3z=3mat1!t)`ZvDmF}7CYcizS(LQUrkZOew$v$YM6*z>i)u?*uzpMqV%U+YSgmE7EY_u#8!HiNTN(w55tV^LnYCkWzcf2ynwHtMjcPTmCa4*cHWg-!vrx@{%=zxkDMIv|oQ$?jWvXp4nyY4J(InPWEVEKlK`<oRtkIa%lA<=EY_z0nYD8-iCXme%(kxb+M3P|<tcz%t+EJFRlNQog)tVYjCT5dH)X|euRiu*$(^(?e)+kLZ%L6i!vu!p>OKnKjvr>wi8ckx-CfQSJF_JZASz~E2B%-mPVAim+Y@1STT9YL;sja5MBC=~qv{7mVEwW9D*vghzwzjg^+L@U`*-V;h&9SOlBGgL_V<oJVn%QPkWi5>)WLc{W#@kvO1!UV}QEXZ&6IvEqNNi@<)X}k;Et=5QOK7axl2dG%CPvvtrij~7RgzVk8(7;$*|TPvHa1n0Vn&-WWi_@WqhT`16qS>07GW%iqNb6hWVXzvD+aV?NH)<?nW)8R)EjFS*v+anO2k_w8(P~dB*|+nh=EqjDW#Q}LWOBEi4?VkOHe@<{`0cUHZ;>F$|TmJw$TNIWW}1wVIyf~t&$Clsa7KqRFN$!Hp!UOTE^DJRS~tUC25r;(<>@6iBlTJh|NVUHndw}pdgcJVQFJbOHorzO|wf2H5gk3jVvn_Bv!Px%Er_-(w0^$7DE=MNhs7|DYk=Z(Ak316frW{g%z!qnQF}2X-u|&nQT>-4Q8y$*p;!Q(<O}vQ!SCKwXl{<TV`t$CbpS2wN#eO!6maan5bza%}ER!QMFjKrKV7*P*Ph$tR~4?ie;c?)G}GIwG}M2n6la{R!x$$2G}D+nkx!6Vr?c&vaG_ktt?w0O^VW+V`|3K(%BkmL?|c<+N*7}$*^eEV3SgV6GmfYtXkV`lORF1S`D*OZ7r#-Q~{bOB9>|-wUVt<43#LVN{ei5u?z}rvuPzGS&TMnlCVvslO!`6B(&QWX0vInO2R{GVr?dk8B0x=rHW=1YBCkHQKg9`EkQI!$t{-AvL;QUtisKjw3TBT#b(191T2YAWW`dXVv@lXO9s(oh_hP6VP;vaQ*9;`nlvSBTG=*=S*;OMMTKTXEM;tqHE7fXHA!PwfwY>*Nt#<EQM5^xjM$oLG@)44tXZtE%UM>?fXK+iv|1BmN~NYIsUjJzBUK{=t*K2iC{mkCD=|rtW@|DHsWyvR#fv4AO^sl+ErupV7&Wn03bmtFv2A4vX`>R-u*9<!fvXuxC6r-o)fALeA&Vs@%x#)XkkO~k-Lq0=)YVfOR7*@2)ku^{m=aA(CK$0$+Qc(aHj`~+rUp>fjatT{*cQuLO16b<OK7D=)r=(6X{JhQEsShaYL;SUl?!AOX{j3vTMClYw$#?KL2GLvNfE7ti3?S08cAB#2pVZ?NlBK`5w$X=(j!FCWM;`GCe@PBY;CZblBB{SwnmX6(UK{s!&us}tc8k^l(l5jYg;reSfttvSha$-lq+hI^`RGHwUsrDz%7|%TT-@C+6;}V)+t7!Y$P_uk*g+IG>F!1O)6O1V<oLcY-%iRV_I2cNi5Ap5+stAX{57LMoeXFp{ZD=2!gVb*r*v%MJceeX^L$cjY}HVHBwm{Bo&q_%Af|x8)8~0(GZr|Yi(IpOe9v=g{7cYYGEw0#YmMUNfD`~Vj65TnMx}PVv9>^Wo@FFi7;)8874_&%O)t;+Y;F=t5R92*=!47vP!UN1*oZ-EYxacA|h;>OH&$2RxD(KXw{fjYf@rLW>pF%g<@G-W+Y2SER4e2C8Ws^k*29On3heGG}WPtNMdC*VAC<7u+gcerpmICYZ)zrGi?<yLdZ7RRLrUXOKVDPHASinwJ9<-O-7{5lV-xPS!!W5BuSD@vu0$Q5U?o(BNdS()Wb0(7Bmc5Y_i)WlR&XyF_>VaEQyUM$fGEmN>gl>O>MP}C~cMoB3PA~l(J0Gh-6@eln{oaZM3ZvXc;w{ZIshCnNmY3w%cSPW->v80@GMc1ci#VrL=`;Rgl#wY*zj{D3U3fBBBMBn_)47QxZmHj0}ac6Jii(L53tFCK8OL1rteFnr3B_QDLzvSXiNnqas+@5tKkfMk%0#+A0iV7B-Vv5`r;kh{OyHm5ME-tf7pz#^W}n3sWKms?$=*NL1R$u_o1u#%g0$+g4LCt%Vy=TT4wERVYRXD9wmAkgZCAsSUIxV_G!G(QH}`7LziPR*FKCM4^d`Wra&6l4}f^iW@RZHj52OO+sR7QAV<x24vP$hQ^I5Y_!vA7zvs*q9WF<B$%3u5u|9OP-;;zQi@1vBoSE@Mm8mZtXQcQk}^_;jMikPQ&KZ5!eXYPStW|HOsyJi2#SiewpL8qNG%nJv9_j=?bzFNlnQ|&mZG&JP>f_!%&A1vQL8gZh}NRTqFJDeHXA4uw6w7sNsLUHtRYg8Ff7V8vXok&l4TPZ6j6f6lw&lIq^zYh5J_O7irO^^S|TkGjbt^nTEv!&Y#OMR6-GAJXsISPW+oLICNc~pv7j`=6(m%fA}NU|O{T?77|kI{NYhCq)JBOSj5bnI6`7-9mJ>~tF_SXDv6_j5EhG?>VnG`umIRcckqQWs!Hj_zHd4@-#e`uNB-x3wk+7pQr8Gpw!AuRMBO@`1A{2^gh%m||W+Eh%5K{(Bl4deCB+-$QV`L2&HnLQStj$@FYQ?f>jbzo0sadjG*=ZXzTNX(HEJFg?H8LQUG+H5;q}o5zxu%xPCAQS9kqahT&26cW)XKzyDMKh$Nj4>^sx6rkqEy>jHDeoS){_*%)<am*j7k?fB22{;M5HAwpPY3im6?(@W@}}cCM8naBx06}8dg~#+cicu+X4utq9W9`*0o`!n_Cv!V@xQb%?+&;Rw#<pkw(QNMOq4rV{H+rHpNhysy5VZsWqh9BT)rOrkSA$Q&3eJNu)HJOs#4oP?p%+V%aG*ZH;VXBE==Pjcl7yvlKQ{ZB0_!WD-(~3rSR1w$_!cFq#c%G@24xnN*P5EJYZV1jezW1%X;b)u`DuBGW9RWRn)lMKmf}p@}ltO%;TxG7@PDX|<9qM%IZmZK$<UDMZ;UF|<oEL6q2}F_T(~&4jaJqGC#9&z*8a*2`K&g9OQ1DvC%(+NBy{3P~9$B-$D%sFqY&N-T`mHsxuItL?4KQAUW?EES}pf<&@HZ6>PPwWVbqM??L&*=YM4tbuH(+N=BPl51;HV=awlqC+L7#hR-tEii~Igvm5oYi44$HASitS&Ams6v?70N?Q~ux0<cZl18!<DTys)nOa4mAzLK{jjY;Ljk7k<V6CW#tz|}%X|&YM7}_>5FTL9qw5>)pHmp-ogpxKzvWnTOY|CIQTG6dZNj92^3Q)!(#T63FnKLwMX4_>n*3F4##VZjdO^FOvX>Elt*p_XxQL#drvtw4<Hls33DxxrvwkmA>|DLa5tZZ7u5gS%4qA&jSw<1C_G?Q6vC9$;ARMTXMl&TWRVM%6IV^LU;l1dg}jc6*$vn(2It76$nwMNLzTN;gRipvPJ+cwf{XsS?&Nr_n~HYCtlZJRZfm24?u+eFc9lCqRBLKarGOsZ9&sZwP%5)B%qg4-5ZnoC5QHZ4|2i&3=<g$1O`Xw-{RH5D@2fmue;v4A3^*`rG$WSEHAQfgCV($QNpY7IkBVwhIc+bOYSjaUUXky*1-7^ZDjqKF$>#=?r(Rcu1olVobrrqX6=Y%3cpF|3VSEoN%ND=}2rg&Qe?n5Gdnp;@-F3>wCY3O2UQX&Y-0Rt2xV?~1FKEh!+@#)~M~Y)JrWpi!(QHK`dbsWyo<u}Wsb$riS)WHnn1WusD6D<+o9QJ_m`n#!%IvZ~CK*j2D8w3%v#)@ZG&ZETd-QrQsOVzrBEqP7;A$&F10tfttLGf0+6s*+YVp)nP(nwu!tv{|LJEv9CZG_n$rSZxHzlv;{bn^7%OX$sP{q@YV_W?0t2X3<Fui747tEXYjCp)|`Dqh(1Z7E5hv(QGVJD>AT4F<P?P#7dNnlwtybDUmZHSzt<yMww#~R>q~QlWin1szYj#09lr$mZh<zGccM_nP$p_QJTe;QpJX(k%&`GqNbIaR?IfpB%(zVXqHseBwAUrHZw&Uf{|r3vn<G2vqNZ$5Rj0it1YrEq*^J4shd?LHpVGsm82!6*21*RMl3ZFVgg%M)=Z_XRR$rd#FK5Bv0`njRAsP&%M`X*Eg~VQC~X$mD@bZYTPd4li%7JDOxm@wDXNVog0>cIsuI~#G&WK;4Xa^WVufw8m{7}FOqN;{nUJFsR+=<cveHGGLm5L>&7>r(m4ReqR-;-YSlcP6$dv&_qBSPkv~8+3+MwDk7KD-srZQ_tZK92}wNgZAO@c*ClBKpSCakt<GEGP+S*&cxsxgGAn$t9<ipi{qL|H6qY-=Q>#j&ahg`$f9*ut7wB1>jw6`Ls{+fz-GGfNmXl4@+qr6ySsX2qLAP}!1-DVrM+q>?sl*_cY%thCllmcWw5Ek-0;6lti5RtnonMkdWgFii=l%!+2z+EHTGikgd7sVpe9n^BEs!kac}w#gQmEX=Z{Q%z<mr6IOV36mzOM2)ewGHfiQ(#umZv};9eV2zU0(<@qmC>q&KsL3@`O|XX1t*JDa(^%UIizHcNQMAh1qikyxA!A9lOBJ-6O_2>Y#8np2Y*i(hwwrAtl*3~tlP#M}(psV^Cem2}W@5C~)naPO)M*Wh#*;?aOtQ5_DvXUAQ7DaTYO=O55VcKX8krP`&16b8Fj`G1rIH5BEuo4aEX0aQRx2}9Rx|~Q*)t6kl!Qc@O{JEJN}?Jm6E%&DNl8K_M!`m!S|e??%`|2-$l42K1QLq0(|<d*i)f1q#b%o-Yb7y-Ggj3iv{u!mV#{r0nTux4OqMHe&g?SAGHm${k8Ns;T&S$SownxIEsV%EC??k0#i-UzAxWk*BU&i7C?-i}N?9;XsBE;&w!>u<!m@3RQAlLjB{XSBB8~3s*3mN>lm3fbt%|i4fwNmCDA+K}TM(MeNSQ@4&6JumWKdYxtQ3r+WC<pbV`3srG!ld@nHv@=W=SZ<k!c1PHW8(bEHfHpLWoLIjLC@wB`KK33}q8U%4GX=%OZmY%?!#yHjGGOOf6_Jv1=u&G@7*{X)Kskl#Laoq8;y<<uuD%Q9}uArqml&Xe?`MNwt-xjZKQsZLEcxN?Dajw#sWVVI)vWB{Z`Y8)ZyFYZkO<p(d<|n`|*^#L-qYv8!gw6G%|DL}a$5HrXw$Wu_Z7l&IOEV`$i<w9HM7EtJu0R+~vhtZYP5ibz{oHLRemY}GSEt}KvNn_^6@nnK1CG;G4bw#_1wMvYQT*qM!_VnazZN=+$EjaE}Ofio*h5oXOmlM)$iWSK~mZICKuMI~CZD$68W4Q+**HjvvZWVWKzRBe`x2DW7;+gglbsWDnhL}=S$v}+q?sLd!*V9YdH*4AQbX=@tDmdPkI!rG=A21>~w#X{30W>Bz(HpWVg4A7ZNOEXEMB$84sq*g;{wGxY4LrV>nhAVA~!xprfwHi|_(-fhmDVs&4)M-k{iy4NkVMZn)sjRAGv`Lo0wvDo6men>@ib61<vXNqvn^~=Bq}EIZYA7u%w3bG;Ks1H6)=;ApWYKC#Sj84AYBG$BVoOkCQ*CU`Mp2Yj+exEEFrlhZlVu|)P@73rwQWf&VMa`?rrKEuNw%x9t;*PnjhJqiS}RLYvvskt)-guKrWvbdR-uin25oAsB^ZShY#S>ZVPjaZXw`(XHmNL@gwl!)sjVg?t!8Fv5fp8j&4f!}t!kTFLTc1oY$}QoEK_S}lpT|kRMg1Y5waBXP_E6QTS0uvO6?TNt*sKVCX&UIDYav5O|}IaZH;SFX`)gw3?_<O0Y!^MrluP+MX?st+G&J^t)Q7KnA=lKXo%L#(NbEp*|uq7+A><E8)-_GF_DvFX3&#tg^1R%rIn$rBGIix7L=@6ERrQ++eB>|(<;@lT9QVlQ(G*tEXuKM30o4aiBo2lL~6(>4G7BGwQR{|P}>sB6||OCqR6DSG(?%LkWDKFSu)a#VtJ~EYAab4S*a^+tZlu4w&_}=%LJ-6X13K9A(*UYrfgDUX;LgjrLkjd&1r0AjVz|EWQ{NuZK}mhkXYGSvaDpaZLujeindy_7*=Mi8*0TeWh7B#85>kdrJAWSiKft|GEt<-v8xFwjkIZ$MzYOHTG6zbq>@DnEehE~YhtTvTTs}W2GO%=Sk)%cvdBfI8&w9yNny334YJ12$%xc#DYj{C3t-f1Z30nh!IWh-C8}0pDWuscl19r|nU-5@g-sN~Z4rc~%@b_05KW4UOjw2rD7K9eRzo&xMPnAB8%2^#HYK5`#iLScQK)F6Y7(}*+ih-(Wl3qNr<V+s3~Iqmv{FX2#;_QJ1Ps6Jz>^sXDp>1hSz9*fW2~X2wotN*WY(*dxm!bNVqs(?rnb{XmNuD_Y|SOD8X97>*kx?8HAzIxqZ?~tDM-Z_w%S(OWD3|Mt>4@4kAC-&;(Uj`c3`6`Q1Wf79Gb93lSYWNNv2aOwkpw7RYj>bBxYib8wEVNS+)%p384+=MwxAqp;VOvQKJ!NRy87>#^TB)S(S#$%-YK`vnysu)kY0tRLv4iLqsVyl{VESsx1*H(Xna`qM^1F%ScRQlElkO(FJ1zD9~Mkw%De&rE9W_v9mJ^YK#(+n^bL@*tE^C%vqAAOiDDSwU$*yjT(^^tea{p7A@smlO~&4Y_y5AWu~SEn?psjFq*a{8*LOesw-_u1WB;M)hRMIMrEk6TFk7()Uz4|Xsv8pQbyV#Oe<oUR#t5^$*W8@QlYRm+A6ASiZw{BjkTcjZfi-cCN-&|UDqWTtrcTf+jDJmX=H-HuB4cT2%x2Li@`WK{?5AZi`u@45lOR6D3N~~r5ZIGA(af4je^Kzjed6q2%-oRR*}CZ-<C6`@(s03?00u$){3GwEk>(iTMzh#?KsIoMT0)O93}IswxWsVu5AwMYT-n|24ohyuCoNmMUq2MnK$#AF<7uyTLbvW9LqK8cOBgkIBTs=Ztf+Sc1@KnsJjiMY^KJ=9jJ%Q1G1EPr6sXFX)%C6sXnHlVn|k@iJZI{s>57PGl)!NfdT@;DhrxdBBKamLeuW-HHa~ia>7<Y5SW!X_canp#(}9KDywNPEX0y2dwbo26IZ*kf@Ry6cP?WTMV8#SVn8YZQV<KvAQi=PS1wf;vPRgBa<xinoaWutJE9V_rrI|6<h7{MP|qed?(VjxJcitX(ei8z@(OF)yPcX;Ls^SyOk-eDqcYf<>5t2XDN0*7(SnGDW;lgL+R=Hp6lL#SvBXPju5>pl?(M5!kWnO}gehu<CJCNl-W+CiGdc(VSZ3Y9LphTX|MxJ>LdPIuCm2DP?ZX8UF(mW%cV`k{gqTq2droENG}_sinOEbcu?{2-8L`OWf-4NuGe3x4HMW+<aV{jR3AW0Ajeog>^&on{oqZSwsIn46Q7ddxD70l*5T$9UMGR)#%7`s;DAzFz?(Igs_w(Mg0ZqKfTPg;QBa<Z3?icu!VRvyCj#j+cbf&1Qa_OQ%WtI{O5*Wz?-@AuDDGA**7M@!j2U7E{X}j@6(MV0e)Qv=Ijm%yB_aY|S28qneJayEX$%x21OjVHtW)KLZ3d>syTSRY{x^?_bNIgI_Wy%#w(<rnIWa<@$4QmCO(7f%-x6fYWdcHMq#Fs*?wVK-^DmJK77F}R!1P4VyUCf*6VF4Ix%3^VJ`MP`a4jUfj=QwV_@N=o0=JQo*v~uc0^DGSB@0=$2LT@<e;L51+%<l9*8i4b&pU*YkU3ZGqUUf+@WSw+E9ApeJFL`#V_lKBOSBpejB3@;;d+KlR@AK;Vz5RZam9nJzz(7(#w&{jtGdS+=9WbVB*EAH{%%pjtZZzGyym6RQHeA#54RtidWn__H5l-h!4iu*t0hfC8%hvW`-OZe4Z56!4%atlRbuhx83qxLKxt%@3IkKBr6(Hkf%q=ON=JKhUoGnO7z$#dCb66P33k{}j6JBJZ4%199!xD;cb&a-!D-&)qNvVvM2Pw}c4-Lf@XeZ}0?bqG+&vUsUyy0nbyi80HY6hD1)^Vs;6-DM|^%1peVQ*q35~KTW6>nU291c~UGC)~7KPd<tVsqf1a+=>-BGDXN6&8o9b4XID;wN4_T-44TQ?B&=@^@eupn{NcrX+W%A?{+!mB#iDB&T;q2BJ_}G_aaGn&W#AwNt$)gJ^dQBM^X|M6z=_r&=)PS#!ZBH;ztRl)c!B?qTj&Oki(b;lM6#BBWGEQ{Ud^x0_quJ6Ji0QPfF@G;3JsnO7v#qpYi&=2e%upLz_4B@csvt|`q{!J182D$TSLX4DY?4+Co`mg4RoS&vGQote;+0@OhmH@m4yE?fylhV{9M7R5Wh)>ZF(QG93S$GVve7e8D<v_TP<J(ko_N*=C2?inQEYRdDNwcFAp+vcuA=gwtkmAK`c*Pd+TWBSr{gatwK&c7||Fyp@Mx1S!sEQblPh=xCA)7LfSTytFQaJ`aWVd7aNex7m1-XAk_ncdznn_Fqgd$+RE>U2&uF8Ov{h)Oq`+e&Jq9{gn)TC73!>g_d*+A$S>99vSY^9zefY^|+Z8EK887_Fi+oTa)~N<C0$QCi%F62_7|7VlCeiz@u6?F^(P1p0^67NbWwbsgp!p`^V@a@{T?CzVIy%VI}voTPS=dg$Ugxs%l)EHOu%?_C+zHaL!>Lz!!HB}%9`yYlMgfvOB-c}mcONX8_nEs7#RSTKnMl3OT3JL+e@Ke_z<`!u+Y_ulI1Mj}SQ&pn@bGL$vMcbk|r`92`xJA*&%`zHNxXT~)CT*an3d2h@a+BvTn@_BaU*Dl$j+R3VtA~o-_X#mlsh>mh|TgcLgpO&Vj_d`@n4kQH%BjD$mW6Sf)Z{B6c28N?dK^ZeF!XB6F4T2NaVnF@v5&<AWYLuEvDUn8sOH~U3i%O=UR-no$X)7f$7^1Y6sKr?+Wm*|lq}0mHCe~=RiI@M2xgwk>ND*2g6#x'
    )
    data=bz2.decompress(base64.b85decode(packed))
    require(len(data)==381706 and max(data)==1)
    CAP_STEPS=iter(data)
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
        require(value+2*Q('.00185199')*a**3>Q('.001852'))
        require(value+2*Q('.001852')*a**3>Q('.001876'))
        return value+2*Q('.001876')*a**3

    v=Q('.127')
    require(plus_sides(ds[0]*v**3,v)>eps)
    # Reserve area for each unchanged early neighbor. The tiny
    # inner volume is nonnegative and may be discarded.
    H=Q('.55')
    a1,a2=Q('.129'),Q('.108')
    require(v<=H*Q('.231') and H*Q('.304')==Q('.1672'))
    require(W==10**7 and C%1000==0)
    for limit,credit in [(231,a1),(304,a2)]:
        require(0<credit and int(W*credit)==W*credit)
        n=region(1000,0,0,limit,[(10000,W)],-int(W*credit),0,T=C//1000,restrict=False)
        print('Early distance, rectangles, minimum area millionths',limit,n,int(credit*10**6))
    require(a1>=a2 and a1+a2<1-B)
    for i,vv,rr,p in [(1,304,342,21500),(2,452,475,13650)]:
        v,r=H*Q(vv,1000),H*Q(rr,1000)
        require(0<v<r<Q('.35')<H and p>0)
        require(C%1000==0)
        # A redundant second face can be placed at normalized offset one.
        count=region(1000,0,vv,rr,[(10000,p)],0,0,T=C*rr//1000,restrict=False)
        # At most one changed piece. If early, omit the larger
        # early credit. Otherwise pay for a possible late cap.
        keep=a2 if i==2 else 0
        price=H**3*Q(p,W)
        cost=max(price*(1-A-a1-keep)+(r-v)**2*(2*r+v)/4,
                 price*(1-A-keep))
        value=plus_sides(ds[i]*r**3-cost,r)
        print('Surface rank, rectangles and lower trillionths',i+1,count,int(value*10**12))
        require(value>eps)
    v=Q('.432')
    fourth=plus_sides(ds[3]*v**3,v)
    print('Fourth rank, lower trillionths',int(fourth*10**12))
    require(fourth>eps and v<u[3])
    def total(atoms,bounds,vol):
        K=vol-sum(Q(p,W)*(1 if r>0 else Q(-r,10000)**3) for r,p in atoms)
        return (1-(B if K>=0 else A))*K-Q(sum(bounds),W)

    # Subball radius, cap distance interval, ordered final-slot table.
    tests=unpack_rows((
    b'{Wp48S^xk9=GL@E0stWa761SMbT8$j;3n}1Qe6No;K*(>H73***!^m^Hor|}s$__aRO_nD&8Ecl6z`qQm`QJ6b2UECUmdlIWVS|T>o-#ljpxZFaZ2;9lnz4w%z_HWKQ5~8HHDW01K0<&7fOxw52#gb{@&rSWG168`N!CegyBhBf2gFo8iV>RlB%d9IQDw6Y$B;7pVt6jHj!5YhPE|Qs7#M|!v)38sjD?SS>zuZOe@M5udA;}@yCiN-LNMb34EBebQ?fY>O?at-6`$pMp&E){FzV15=C6YYsMxnqH!2~VuZE27Ri77)=HosDEQz~0i?Do$HHLqtgTbP3{5P}Z*xV=U*v_k-iUI+4s#w(rOI_0;!F&>J^8(M0q@am+8RWfmmUCe$B(<cN!drNnrOVKJ<sE_c+P_Wvx)Yr1<`bI7io<qgKARZ-@5=X?gr${ab-hD+#Oshs#$FWV|=+%F+*NT)1n$;hFMxlRU}tc4Gp$^Z<WI^SXb!#J9>B*yBzRsp2{tepIRL|L%6HDJaVK|czI0(1Fe6~isEfSE(%D;msEF)YQ0UxXzOkd=9ciWYo!gJRJK_Lvdh-{PAF|HX_Xzr(@ByhHOPhrjC}GX@V#?x%f&$D)oEcc48y{=z`>yWRcCCyvj;9_s1td45Y>K^fU8$PCrbiuCx(R;HXjUY8?>5MQXGa+20I&dP1(h1fmJbZK9--E2+_g$E}TaOr{I>qynt-C{ZJ>)aBdA+Wbg7JI(4NWU8_1Fl~u>m+SS=lB(@_(G~Zuf_A7L)8Lg5zWuQ8oTVK<JW3kCF6Nz9^0F|+(j^DLq#mV2!`ZPs39^N%8L|I_F2+oP5TpdKvA5>D@me9Bte>kzE<>J8Wdn+Gt<yU~~`6GC5?iJ%MpT{SOqB9Eiu`Ha&S?_J+pGp=usKJ3t&oR~nNEn09*B%0yjC#DNufDhL^xO8RogR=9QReL$eU*L2%W}37aBlzXo&;w)W-V^_r7@?x5%T<KE8N^JzAwWZx~dK17Jb05bGZ03;=oX<<IP8u)mRUHtxWC$Xa?H-FU)@n%XSP44S#Ejp?*)V!(2769W|hV+xyS}22<I#>r}wYH&x0JvhWUwwK*HCd4aYzqQJ7Uks`GNRn;H$C=0WXNN5#CRP|MheLSKMl4uup2XCKt&<!6}T1`2IUEZvZ7#$lAi1(0ydW>B5TI~IHUz9#HzCw|S5UL}5TXXDkIb(&$0$C@6ClHx$Zo`__%NUq#?FNKzUh^>b=<hxk$eFlfjgwcrHcm%s3lgTfq3s<VFzymGF*Vv;+G>!`m9M2$M~p&8SH|RTvhN|i`x?c5cGk8EYr~2LZ7u-_Igu-TajCdGY4R!dTEfu~ZD+}zPwSi<n<o06tr;Hjbrfq-{8fe^IQiEaICdXpp<jE;azN?iIK2O*DFBHg0%@_KVw7^vM)lGmT|Pg4#5=tn(9hH$CSwk=2vwVG!!csP*GMwAVC6D%!!wpp*{%>X_}{<4<4p+M!gwV=@0Ed+mxyG^{aa3w_80Xr{4-QbYt=3>6cF=DeSOJ)r_*Ia{-AmOg}p#&i(Qpns!?K#y1W-x;fRQ6(<veRcK2l+sW#5{rmctK)y?~o1<}75D3*4KO#qUv0;a3v`q-&G5sEs#l{t;>X{<Lj?CwOWWLZQt{}g9{$?jx75Qs&I`%W)L&k^S(fQRSV>f_V*iB|h%E9nQ}(FQgc1~$q&8Qky(hZzi&)k$p58PD}0#WN)ObNKvLs&?i?8l`i0On|}MT_O46LW1@!Gn<m2lq@y6Xe1P$0~e&`4ca>IEK{HTAXMrt9!2JKJZ1L0)3If3VKzNq4sW99qrr5yv2p#t^du&NP&zvrjMrv#xb^}6O5Rr)mI*si)D)P^3%UAF1qi@s&b4yXvC-|ar1Gz;k36PU)oIQ0oNhV6cLSxu394Si8q8S^ds2|>)!rYoh7!fe;h<y4cdR|!c$|R4TAe)RiG4^V8F7OwAy*q5DtHbi#khfexz_ZVR$n+r{3AUm|053n4E=q<sbfVb&1QJwrHr(0gL+qn(bQ)mB?NRU0yQz8UwgVP_k~dQR5)1VZyVBHu?py$zV3@d$*HpD@E=);0=A0=S;;A8^}8IC69V@vqn6L@rpga3YCxeMN)zGG^LJ=AeTwUeg|$pifLE-!kOx?GR5J^mg@IaY)*S<ONOdx*3yf?I{0J#)7)@$1aS8)nq+p?{X$fo8SKmj>rkNjn*!N{~OwZ-aC}R!$^nLpPNntycn0u(Q<gEX`(Hhb|UhM+qEOSz+4aVf5;mcN@0!ui9j*rjIvd9ARS9epnt<orY9wGQ8E<}i0?!|;slln`b>Eb6wnoLlM%)D3T)a&vlFe{doOjCWvr8@!^E;|f&S=hdjb9?s$YZ$k4rt=4_0hTMH*VcaFYCBlPOqZY7uN^aTwFlhUWLN6c#$97fSkl;|GT+Ci+-~*+F-83AbebS1L#((J<Uv4AG>KRo7e%~6;ek((Xe?Fw=7$)+%q4-+Kw3N74X43XqGa|zU8@o{QK>BPi6QB>Cca@KdA{GM6{Sn2&k|7^H-HG<BknJ5DyTa9aNBwcaI|%*RmEHGmY>XO)v9m{u)}z@4ywIA3lQ6m9JLwXm?`XMtgd}9;c<%`o>#V<o8{{Mk?($*x{lc12OCTsIT_hnaiSEhRw*K;Zj_MdgAPtQIcd4}4raQmt3i%b_g2fGz7%tpC4K|C*#mN!$l7Vu9sF5(VyZM$8UK(qz9H!!;28<AMj=^Q**7Zs00000&?@&inh3IB00Hh0@=X8$68YBKvBYQl0ssI200dcD'
))
    end=leaves=checks=0
    for radius10,i10,j10,rows in tests:
        radius,i,j=Q(radius10,10),Q(i10,10),Q(j10,10)
        require(end==i<j<radius<=540 and radius>245)
        unit=Q(101606,10**8) if j<=10 else Q(1016,10**6)
        require(j<=10 or i>=10)
        require(unit>=Q(1016,10**6))
        require(Q('.127')<=125*unit)
        require(H*Q(304,1000)<=165*unit)
        require(H*Q(452,1000)<=245*unit)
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
            steps=[165,245]
        else:
            require(i>=245)
            steps=[125,165,245]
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
    require(end==443 and leaves==131)
    print("Ordered cap checks",leaves,checks)

    atoms=[(10000,3197750),(5500,13645),(5250,474304),(4750,31440),
           (4500,21428),(4250,14645),(4000,11235),(3750,8110),
           (3500,6587),(3250,4902),(3000,4012),(2750,3037),
           (2500,2388),(2250,1804),(-7850,5054826),(-5850,4413651)]
    bounds=[-104590,-104590,-103140,-100990,-39850]
    early=bounds[:3]+[-98700,-41470]
    T=C*ranks[-1]//1000
    require(T==t*C and atoms[0][0]==10000)
    require(all(0<r<=5500 or -10000*t<=r<0 for r,p in atoms[1:]))
    require(sum(p for r,p in atoms if r<0)<=W)
    boxes=0
    require(v==Q('.432') and u[3]==Q('.443') and ds[-1]==Q('.0026'))
    require(H*Q(452,1000)<=Q('.249') and H*Q(304,1000)<=Q('.168'))
    for s,bnd in zip([127,168,249,338],bounds[:4]):
        boxes+=region(540,0,0,s,atoms,bnd,0,T=T)
    boxes+=region(540,0,0,432,atoms,early[3],0,T=T)
    boxes+=region(540,0,0,443,atoms,early[4],2600,T=T)
    for cap in [False,True]:
        boxes+=region(1000,0,443,702,atoms,early[4],2600,cap,T=T)
        boxes+=region(1000,0,702,870,atoms,bounds[4],2600,cap,T=T)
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
            boxes+=region(1000,0,i,j,atoms,(early[4] if i<702 else bounds[4])-loss,2600,T=T,deep=low)
            low=high
        require(low==1000)
    require(bounds[4]+ds[-1]*sum(p*Q(-r,10000)**3 for r,p in atoms if r<0)<0)
    require(early[4]<=bounds[4])
    # Both fifth-slot inequalities include the full five-piece
    # credit. No extra payment at the .702 cutoff.
    result=min(total(atoms,bounds,t**3),total(atoms,early,t**3))
    print('Outer test rectangles and lower bound in billionths',boxes,int(10**9*result))
    require(result>eps)
    require(next(CAP_STEPS,None) is None)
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
    require(H==158*C//100 and credit==164 and mt==11666*C//10000)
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
                if 100*credit*C*slack>=377*W*(credit*w-2000*C*surface(-x,y,z,H)//W):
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
                if left==63:count+=late_face(after,u,j,left,h,gain)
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
    return min(vals)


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
    require(i<3633000<j)
    i=3633000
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
    u=3205000
    require(first<u<b)
    raw-=12*(scale/den)**3/den*(2*(moment(u)-moment(first))-trim*den*(u**3-first**3))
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
    b'LRx4!F+o`-Q(2xyJvs)II^Y0*|NMYqKQ{Y#GAn&`J7?0HggV2kJ=Z+mZ0{X=?cE7Et+RIS`#$@(9s}mzd+qL7cJI91roFb-?(3;gDxKebefA$5+ugdYSxwm2yE}QkzWaB(yU6v^wpM#}8`Vtf-0|&)*_%azw)YO~FF^ZuI5(rIr?&gK-#zRcr?I1@OktkD2O&E&2dxJew$l-|?cJ4=ZHsMNWCVq_HIk}Z0NYKeN}*M3(bFIStpHF{K+1p;L$EXePyhe`0Q+v#ZLHB*1+W7)v|tSY8U(78RR9ZE000UAC>8Hk0B8UJ0n^(7LV%zE5-2H30MN)n2^16n6aWAU6*e}^qA5xNttbMD*0jg~0003%3IG5A0k?8p01iRebzBu9t86MvY-rK0uG#=It7b*8V{0{PScU?C##;!@tz|T6N^ERKQjh^`VxRyNwSWLnqKBun?gi~_1+|vhgsPEaYSA<rwH0Qy3L<T_R?)QB%xP%BDoYhxR+&(sp|+)~Ygz$Fg=iWAsHrO0&<Zq}U{!5_VvSU4nhF3m)R3whVG*EE(JfYh01dS$TC62ZfEu6*Y{EbQQAz~>005-`P@n>h4VIwD#xS!*wj@ZTs)m`G%AvH@4XmXWphy)#R4RcW005bWjc9{msjaPO)n-*wQk10tpi?QVG*KW_n#Qu4Yi&x_Rc0DcqClFhBEf*ofNI&P04M+pSjfo?+e{XvMK;PBfmKQ<8r4%_p#Uu~3P9K!0U-oLNva;E2{cJWDr%ml07%qArm6a%03`KFAw?&mjDSr^L`t4hK*$A6Q3@qbQ%n;X2u@Gi+8%uvh(;q8Z@rHs@&_my@yxKX^-fG>=f^2#ijww1$J2*um1509cFrBKcD~_Ki#w&tGR+hg1P2?|SE?N^cI&F#wHn$rqJqYx)~st;G;C{VD^!}J8rH_LZ5g7{HAQI9VwtKdCe@8?rfH2WL8VC50Ls}dT1_NnwMDi<#-g?>Y*?|Dw1Zk^)Y+L$woqh@YN)Mf#<6T<nrl%iR+=Q(sjZ`E+hnknENab0$)uH0ST1gwO-$R7!82BpnoL<sDAnrMHM2FKY@pW7x%;<JSr60+2y+i0NhI?;fF>iduKeXw<)HIcYS_C#A5sR4o=E|Gz=4?-NflvtvAYB7du>>up7);n&9-3kdBmtfJMT;z-?)vI{2>YT00^R~Wm;9D29%Uq3u4`zTMAgPwPlLR6qF&9*0jnCZOy*6m&aA#ywVW!1%!%0Ko(ziDoHYf`>toRWoC)z?B{fmYf6x;L!N&-jBduwi8jaVGjYFZQUFK;M8$0(Q-^ZwLP5-l8t=SjJ)4gGar5$bxUzejZA@%$$+J*yTW(Pwd*@8txyi->Bm^$BfB@QvvkkitkX(r*Yu}%q{qvq&WaqBZvOTsN*sRpdP}Q3mse-bz8xGhgPcT}*!U&M_A-uKQ`+mF9SJADdl*zG8NXl-#d*{1&cUH|S8Z#1vH8WaB%(1mgESaWQ(j;KQR7Dn(V#6{uqd*0cpJ;MI2TX;?at-@}c?`T*T881q<Psi?h$5!97Cq{IC&BL{RRQ=!y4i>*fU6Ok=S)3a?l|E@R6&5Cs)(sEibNrt%0dT(1h8UDHIEipUgy6!zkNPVLKEvGGD?y4D<C5ljLDK#@wL<~?1J&Se*XLK&yh)rHfEHkf1kScqg&BpwHYNT5eU^5trTrqjjU{L?x?7#n_Fd@GP6<1y|&nPFrz7(M%EzP*0pX{#<Xl!w6LQ#qcV+^hOLU(w~!Dj0R<$HK@jijpK5!nZ5a<HOIiyFm}C?K9&#3+uYC7neZ<QvT5Ck}S7ciiTVZCULTK8un`D4c`G~tIY-}dTtz`Ffwc>H6$~LVCwUwGhvdCp@W%ZeQrC-hu&;9eXp5gLC1ctzrp;KICu<x~?lVy>k!IO?!RSe5EtXTA#+`5Uj#;hI0?@D$bi%QzP-*tPF#gx6pJaSZXieewV(*)!oDFq-AVH7-Q88ivjfhI{92#6@o#UKKj6RM7olo%nZ{Cx5r^N9h*sGBOKu}zfO2GLtZuov&nl6l=uR@k+oO^TydG)+}ON;0+>thE)aZKA|thLVb!8Eh4{l4g-evQuhNHc19dF*86Y#gZX~l9iI~&{G;*^7FBho2*r$M<2(nZ@)Wli<^c}Se3OKR)*4ampdPR@t=4G2-_6LpCs#gT<Sg&qt7P%eF$krn?<RVrIVK2u?WUk8YGJ)u8J`>lW8D^n-MwfD6S`PK6_L@k6HWMXYWteazNaq^ZtLAk>>hgzqF#Y&`tHAY(T3%;waYz$U<nB1SB*nS#ZPI_m*R_8zkU((h^$IK$}Qy31)0ZoAMErq6E~<?3Sa%oN0|y37K-us4Kd{Uup@KT-#XDc?`$7yH)8u@5cuW6932BxFm$$*R1~^1P|mE0I~`SK}a+7`TgS`Y}&e62i?WLVNdnz<;tj~N^GiQp}7eeMSCe<CmJcC?aRApx2z2QykgiJv*!;MllEU%lwmyO9*)axx~m8~i>#9ylvHjO-GF?ywJcn}cY24FM=JU$Ubj}13eQV?Ut^}uol~2cz=gGcUv3drm1XO&r*WIcq;gwDnmml8GiCQJB!sPkI>e*$5)<_RfPTEdkQ0+!L-Ur9wpwM~k~yoXvP*?z?QA;&7q`0)Z!?5EC{+l%xgM})xsL+U2Pj2Mx<txwpdHj6^3|mGKoLw>(l)<BzAt9yORKKgmv-n&j#a5pN;I{xTG2`>QOu4d6>O%0ke+9I?~Y)Ka-UMqd^f#&VPYH5Axhr)ki?r>a$PY3XoGgn?(XKzGQR0uElsJKgo=ux1&}0>HTQAJCE~<o>xbU@{CodCe&df`G5Bs&<?1%Bw2I$d+2)>2l-o-aEkzk7wkfS#{rvOu-SJUvfZDz{jjwlpZU@YpRH?DDEr{CMH5ru2WhtZ`=P}8bd9q&VRDSd|+mQFqo3G!zI;Y>W8*Mb!ebwt(<w?E4asuD?XuWOYZ#ew+G2yzEQ!GL$Z6xG`lB72<-M}%43s{mOO3TE_2^&(V{!l29&(C0e{4ms$a^o@`-EN9A$dWeFtJ)sfMQKcB#b=@f%PQ*CMl$^73h`#b171rW2s?@bxDCVOMsqTmCo;;k=@peI74?~BNQovKPOcSZRE)BaD`Eq_^LU`waulUd1pq>t`wyJ8qF$Y6tn<>%YTA1Ipg~o=l8LKnGYZRieO@a-zIk$m(Vv&q!C?=SglIG&O5+>Kj&s;>I8&+#@LEx?)H4{s!CMYyOD#DIVr;v@>_xG$THaFA2rM}f%7Ggm`^ROqUbV}ehsL$JR-<gAw&k`I9?iEUYTB?-TWlLdwwp_0s%-&m+Z$ACMyM=RMzLF)rRoy}3kie~7zsB2{WOwm_4&a1#cbNvO{opD+o`K|r5kNz9{zag<z8{hGE`3R`sIuWGkn`i_R^+VHsi6te7a{`_s-EQweP*F#*0|k8Mcj7ZHgmUv1*dq3j_pYfU-#eKo&#W@6L|xAZKr$`*sCeHi}Z%sJ4@8QC8Z<Dkv*PHrpC93NtCI6`N^OGd-Ia&?FC74<5HNlq|3dZB&2?!E#h5uitcm{}z$?e9Fv$l72M+`toil9K-b__ozwnDo6`67N2*jJ5w?3f!Wx_ZIsGwLO~WmF(D9ddzPz9OD(YrZ2Z>(3P`G|3mjj%=AwwgTSnVk%jb_Hcb&Oyer<5oh^?|}sM}~OR$!KDF<WE$nYQGn8Y5W9nF~R!sw--(q_zggn<&`>YBqq%+bayF+P0$tjf2M8<&CvQiqk7htN~4%0c=v)TTr&Cuq3rIjHW22D_~P$tWs^VqhdQLY)`*D*NfFP6l)fu(NsBeuB)2VwuMR{1X)=9paGEjgycDsdu-2jg>6{W$`$qPyK;Mb?^9v2+H1NUYu$ENVJ_2RTWzvbQ)OYcDVmhpjbx%tgGRBosw+a3u;=f3DAkJZ9K%+o*`o&A2CBxjil}83GgJ{6+EUv^V<xL(D5*9LLnWHCRu#1|v{u?S*2V~<8lp87lFXsDP*5vi+_u9xFsxG=gGpO8Nm-Q2&6R+yn^4T6wrbdFCACXnp;*<EEYvk@rV86hwx%hwYADs1Ry7ryV^TtySyqi|(Y0G**3pfKD<&%_!kV#^YGSii*lSIuO@4D*{VvKX#bvc@rhV)#8IIdFXE!N2w>09oIn$D@3nrUtGBMBJIOkDVEVjitwiJv3rgz)!_0#K*vHw1L-+J})YN~BDTMdcNZGZ)|l0_?EktMUOMYU%iJI?kzs80#rK-UWT;8{ZKDk#pD$A@{!U?mKR25FOdym8e_k$$qY@#m2s2kWXR=L&v(pU-x=Z4p(eH-6^Fbwx6>DIldaU}K^YqBN<2RM5O-uWHxvuRhH<9Rv-Fu%?S-`A3vmH3DrF0KKfM8xv@L-_3>KnI4QF(+1mNB`yd_sq28~A{OVn&gqYWWx*l<17Z+}LIN9Ek5UtUUQK))g>_Satpz0h{h_^B%APjcF`5~O0>FX^5JB7XjzJkazU>=qIE%I{#bu(V%++RF7O+;0G}<y{HYhc$+1{iMyGUqm?j5XmrX?Ap1lWesNNETRIW_jjI@}iU+SfqFH}>}qn}&WbA6~=K(v-4+6rILe6tFj!->$#s@AvoF`Y-dY%4L|%QAjKTF+wZ}{PFpDHu_#Wu9x<kRIIb*DP%r8{=Pf2U23YG!J!eP#(_ctfU*k!faB*IAD=z*#@jxnZPoFZS&0#%49$wy>)iF$227wh$OdI(Uw2eAIDg#=5lEpT$s}6IZBbiAX3#YzVK7Bf5y9;w!Yq&!-hZ4dgymHj)`M-Rt*!qS;bMf!i2z2KdAQ`6l*dW@e%#|R);@7XWn-0Me;G@-s)MaRJBI&sIp8!slt~xgJyO`lgJO!`>D}+n?^dJBD6863T-K=CDOqtgszNC8yJSPA;6oiao2c<PI`g|>r8dBc2J^S)4OqDePSk2$dO)mp@9Z7{YuI|k_U>BK8#}v)m=OG-w@%uEn9j4C4#;w(V{MI~PWBHW2lgIi*Jtl>uY)b@mACO)#zdR=zzkye#?i%)$W!Z_Fl+-FMzJQ+Y!hg<cfT-Gx|}9{v}5wg1%z2WmFws0j+nmr^EhkNW2Rl5rq5+MV`FL3QA7B#K;&;@-tk-8ik#;qN}^iw<oz!3SBedOKJR$l&dAb2212evI6EMjQBNM(ncKi)XXC)EBY8W0bYwo{Ry5oA&&ml`HTHN>50RZ_J=>FkzvtnEewJ3q)t=65J;pX|0jJkXfU8e2ZbifLy4ssq@o~3T+g0V3#*)zmio-Mkl8b1nqgd9WfLJir!l6+}3qG@sEQjg=<+Ti^YR0U^8iop{)`X~wTB4-e8%EZ~7TYDY7SK~^Q)L#xCh`8Vk_?RFF_V(nDph$@JkX#9tx=%G5fMcU*NbnmT#9`=?=#DO$FZw+OL8ATQ9?2zgDMq2e)|K$cc`Vfw3rPE<zu2X!l89rp}GWUZ~0u=$H(s5^0DRIF6)z>TWnPor?z9Tb{e-J<(jJut-Jr-Pc+sQvNlG>)Qe=zZ3VGymXDj<e9`7RKQZokt)8VhXCSSyLsc^}hNBHkY7AD!+Ob<!R%I1}nMTEIt&O|*oW@uIlwaCo(%0e@hmuc?WF%OjMP*}C8kt7doZPceqgb}Fv|24iSk^V8ZHjDGNXiDK2IcLKYB#r#dFLBuJ+|9s(yXCDZM0Hdh1jiyd5G-1+}f?;w=m2YAxjEdL<-uQ1*0o%m9=7<6lG&kR4CX{nVD3nYetByZ2(411qP<9YBHs<ww5(8Q*14$*-ExUWF@lN8xmH^7Q<*;MY6S;WHf=K6->|13%|d1ozEZ2@h?QgoxvhhQ#M(-^UocmbDTLg@T5>HMrJmItr(MPlScLqS*cB%M8$1difx42EgCk(dEG&SSka`~#9AWOO<Q9dTLq0q#YwbSHE6VI+KDzH3A=)jiZsBi^9`#w`@^Uh#tZk7T>-6SxzptP;^U+sfC@nCA#v-7#;O}9U|5!p*&1z#Ok|5BNfZ<besR&{<-1$zdykK8qKrtYn%Y3d+H6MQzcVg59Ev9MMFnISFW&lliQzjoO#5dRNGR=N@5{Ll3KEo1C1eGVKR#a-e7mh1MzK^@r*{)=zV~hRRdZ2RtYp?SZ3Jry+KSArg>AJMQK$@RgHcq8tZJ=|wxTAs$Xi9VMrvy|O_om==BS*`t%d>;paiUg2#>?Qc*BtNo?r(sAW2EE(?VZqKYdr(IdY_};s(+ZDk##0ZZ6$lGOW{rTLnnQO93Vd_n50lG7!xH#*^y}=F{hU(KG;>72D?Rkh`JP5P{nB-S*SR@7>I2mTii~C}m<m6bab*e(Yl#@wzCCF9lh@3D=Cc$;4?@d2|~0mrH@kG=`)&HE$YY%94T`30-O}ahmY|lJeuFgSxt$th;4U%c$F9c3h9;?b}&8)*FIB0Og}pe%Oz-5t@L8yk=v9O}2+JJ+0$Vjs`bth>aS1kcnw%s=MKsABiM0n5sXm291@rs5GK06&kFm7XE~xs`>oiccPG7SIn5dW;`NnwL~0+I;q>-ExW3vjRKZ49HK{zJe{CZ)>cNGx-|r5qf0xvE^jt!GiDvgVZ~6~F7EN)aCV^rJybg>rzK`Wn6>$7B$iOQP4R|~<@%-K6JDDUsi4;0QN=I&;2cYJAMTrHzye(<TWx-%Pn>;pF*9`GcJ=NVjB83}<|422Tw6ccJxr*GDBzHvKRS4QvPB^z)G3xk@@>s}kZgRN?WzmfE3Tv?D~SFeK$8QEqb4XwJRVdVepy}EXBibdLKB2R0;*CHNhCBA%k52a=WNuMmY%`dkDP&`b{h?P%<2(j?By=VH=5D_ssRy=wh0PI0;wSxD<LiSX~<I0QYk9SCD8^(r%upTpd8W=?=FLwjIL9}helaxLz}0dRgUU&NgxPUuw)1TSdy$r$*emRMnXWhDO|SM<<-+#Le`}Y_jx?cdWEZ5y_~@$;k`9XLB=)>$WGb5bei3hM7Ujax?^G+5ZhxIHX$}7mKZW26$qL;u*OQ|(|TpngDvVw07<zOGl_#`Uzvl%aA{9idVAM62Zq`pvf5OMaX^#hf!rsN6=Nia%4QHS#Y=h<%m{N6rZ9-|jym5W*fPrXm@xCTS=dyQ%tLtk)>TQ&3FHAb0$PzXu9Yd15o(*PlNjaWMGW7{!P$ZV>r^sSl=)WDGW?KpaU=jHz*x|e8WIw=-_-b=C{zpG-(H@6>!Oep8&b8oY;Ghu^RAU+R@#8EKq9OZBou|~I_YMUqTV^Xh@r}BwUh;tC<26Wb$2l2x26s5z3#`M+;$~>I$YYqhlHWhjGVyEMF^xLS=Gi-faXwAF-feFR!ENrM(Gg09yk=@Ll)lmj|Yc$k5h495(tV*YAtIP+BIaL(>AeV0$Q1?F&^`Am5o%#J)gg|S0j5-rJ(Jo=;gt@u*R|GOG9SHFqHlE^T2a^mj<V<=4NrlzqrBfwfo)ja?e;>LdB5=MHWacqSFOYM42@aO^hQ$B^sqBM%pb#HiE{s$U&nrF@lLkYQ>{k#>tQru||wm#xz(Bq|p|%)HcK+mPDJWbf<F8?;h|}!n}dTgDt(WxQD&1&<#nIqh=CMXE<;U?b&ARGsh5NbQFgwhnp`R1RJ7qsirc48&R}Jw4zSDd&_-+dJ&QLA}w!lw`_o^hK#3fj?%M}9$LGmF(SlXhWYui@ufaP;;RXQFei2h$=+5ADyah%df~X!h^K(0jiFrDobB@)_t<^IlrmRV{#^Xyz2Vensjh*f1d%qdt;J+>{KNfkVV*+|yMam*CLrYR!7#r(hDl*Z!d%KAnj`r`LFZHcc)e_dZI}0NiLzhIRgjSW?U&CC$WgX+*r@aGE1h|6=&nv!Kd3g7X4K6&MN+(U;=rdR4p`baE(vB{?UEa*+;-i=24b`No^pgvvRB=*ZPrJaUSgAKo6c0b8!IyuR;JP!sfrHTUsi`{xt{JEs&Fn*szNWVO}J)YX-u~SYj>)t>)K!^9_HsSE``0WvSd-TAdOSu^St&fH;!`%R5x+CA-lG^o9AvyRYuwiQL8Hz>u#hi8pRgTY`wzlO_fu%S75EMlT{lsnTablR@kj7w3KSarbr}OVL&S}Nl{n~Vzw+AqiWhV)uOO%WYMN*vrSmGwT+8r1(LO~nKp*27^a3bqeil1qZILRz9El$*>~Na7AbwQCzE#?3js++TGUF#3Iaek%LB%wwM6%>U%PZ$>v1u(SI?JEmdMX_3<J+NREZKojTsA1nqDm$%7jI&sv?O<DwaTMY5--kBG_7$MXE{y7QKzm%<f6f3|!|cy6#-N;<tFYBQz+j`EsN-+gFXaCb3%^Vv|<UwvASc3e-rfBN+T&y}FjcNt2nP(@_Dch}g7Wo7H%>(PL<XyxqLbtx>JEsfAiLjjbAz4WnYTTS2i|g&P?rV^cFFNl`|lQc?4(s_y8EV$r@ea@Hv}*s3wBB^JgjY*S@zv-UlYc({4@dJWraL7=ojTB|{}ttMHvQ$*Ve&8P|*fTK{#+ZkI>rW%!*l0rox-_}S`2ln+fpS0Z%xO%QVz1xKXP_%(Ps0Kh36-a%ufj3`ufwdtr3Pl170bnC0sy*$@%@z!RuvE$lBV?&HqOaZBi)<8aqSo6+nNf{nQCc-(r8a_%jgwJrv9>m;O|@XuZCQa^3|7M_va<|OGgd7&vIVHyOlwkWBy6Ry*|k`-n^QJsiqO)gWGE6yl9Dw>)|P2aw%ARkYepnZwl>>EZJ{<ujEoAVMzK<DtW~XJM$v7w%BC2NL8#WMEvUBCZHj^|wv1@CsJ78o+ZeWpEESTqim_`OZArE&F^bWvSlWveTUgX>pxUufq>WhBip5yiv}lsrENzWOD@jQmM87x3WQAmcD1fmB-WnmKgCcj&7jVr&kpYI@z~6Y_>1}mxa@8lUY)sZFHcF!tNfe_-qgCS9HDgg(HL<iB!f4hlQEjuACW7DD*p!r()#q`p{jt2Y(#41(fvtg92isxHoRWNGgsRA7DhRRL?{q`sDI$Yqt5PJwvtquv-aead!ZlH?VyiXdx2}<68%EJ<Vl`t{gI0(tEg2&i@0V&rT`~8M&b=Yz`EqH%$r4FdzW0cRMzNyC8I6%IJC*Ns?_8+VUzX`0`RBg-Yt?kop)o9(W{MWs%ac_mv13MebUC+8MvD~RJ$2+HMopr{WeQTU8j}>wB}RiRGd3xa5I~4Eiz#ixC1fgM4`0p>qVf<hDb{+u>P)*X>F&1dViJW|h{c8K7*=w2sIa?_m(bU|<@cX5&ufj^C_=`zNR52$(^`_zQwS*vA_OG_)M%?;eLcPR$51rxs^CHmWF?H6#YT!Gv{V(1B?4fmEU_k3vsTSa)YKd6z3%RJr!!Huti>w{6cw?lwGFil>~h#v*(w?}7D^0cAnxi+6n<%TCbhL}Q{6s%xOtAtYP_?y&Lb-_wk3_LF-@y&5o==DsMd;%RBLZC?5kwD_oVAok2Gv4nuBW_QLSjTWY&r!QDW65+d;8aieB|v<|k&`a>{Jlg&3gPu=3x_X6zb;Y-(mJY(D21nMS5l6_vIq8e1B(2F9#aShCGyD3Vy!2wH%(qik4aq%@mk4WmU>6=F1PQV5$8ZCg>bTTOztp=q(Qn5>{yYS}|FnTXqH);6fsqZo}wtg;`E-D0QLT?~>eB$<I5WLOfxAx*Vx8ks=avthEOtQOMVeeijevf3?-O{pwJK6bcl6knTsYs{4_R>GTNO3YSiX%yK>D3)wcP}EZ^XtkoOY(~*ov8}2|pslM`%1dlAgEcnB)fKUANo;|(%9hk7vMSjM*%M(~OJz-&nyYO}&5AV!)s2NSHq>I6RthOvj8wIts*F=K8xmVswy+juu+|#VBU@oMHq^>(t79lBvn5g$n@s|1V?}MWCbfvcDUC)oQEE2W)fUARg+*13Y(_B@Y-4DfVuD)*6}Bp<H8r5ND{3an)<tYa#>mFjLkX<R$O}<aMK-L|*{e~pEZL}Lp{r!uV`A6Y$jXy${p~yY{&~KAH;wa*>{i<%%E3*t%C<}0F3pC~ZB3|GX)BvrDvGhQJFd3STDLuQ45d3~D_XIr&2i0`{JRcYV~U3JyvBKNELL_LO=QuEG;CuQv21A7;@ag!wlzkzMQm&YBv{iF(Hmlli$u)^$We;M!dQyMnSxAW%!(>3TB6o4Mx@rp){9!PM#^G?Sffcvi)c$?(@LThM#|cSV9E*_jAbxZ#bTRfVzpx_wIgCRs4cWsAkvm$q9mlFQLVB?jT>nOk+CIY!J}y?HI0q7O;N0E2wN3N7Rf<Pg>1~G8&<<86J<%Vp|md3WiH8CrK(MfNsYA|8y1a8s<j5x8Cz=9V`XMz3KcE0Hlt8xpcL7gQwrI(qivOdQiW`4+9|auwNqeQ5LVJLTDB_~qcbQBQI>6sXxjL#%Sc$zM%87dtSyX~Dr%`UY?cF78B0tq+-<95sj{);;$~JAi&$kdW7`~9+Qn8P+A>;1#9}2BmQa#JMy$%sTVRbW)+$XZZKBl}GO3j%tQ5krMk^~c#Wu1^q6o~%VxS@|C9+J@1!T2jV%fE0DYYosO_)%o)HbVRTPd_E*)4=yMr~H0+BV8q+GeROV{L<2lUr<SSgJ8-s5Kg`39M-~GT62;sM^Nbl1-GQn#D%3t&Ce@+Qq6c%WRpNj3KaVMTshniZU9tjcPTEVlinp*0HQrY*y5pT8vo=v}m@n4Ye7H2BT&vsKsQ|HdVBen*(7>X|k-8i)>p4lWNA%jae$2Y&HnCqOFptvZ=BgB5Q1xwKGQ6%54p7t*c>Kw6?;6gqnzpV_9WUY;BO+M%pBXQp-qXY)Z2&V^GN{LnAU|G*fLs7KIB&v9N865n7`)C~Pe?H3cy$Y$;T2Sg5watZI!xtr{w^wTcMZqS`G+HrlaGg*H|xMyAb`v9V@GCR<2tv27a3L=qWj!KtxXl}yDkT8wO(DvZizl&!I?8q+asV`FS$HBm;?RxP%oH5QFV3u4<E(P}ovt47A!sI`ejD+(I0D-|FsHf<YfHDhfR6^$ENEgKoAY8s7|s}u^-qJS;3YR1JCMvE4}D`uiwVvVSl(#=Z6vaO`rDB4S9Q)O!mZ5pVGi$!B?7K?0XqgE<0im|Ik)ry5NSW=s66v+uPm8@2yRs&;HQKH6*wl%C(j8-Vvq_ksdHBqQbC5%;#s5EU076&%fl2%9vAjNOa=yy+@rLF3sNCej0E#mRL$hlN&S9QrHCXHCLDGi#jzVm~&wDX*;G>Nqv3S_n%=QAs9N@^q&5o0pRs}+kG^QyUQ2HRRT$kH-s+hoZlswl0LwR3IRwSp{C6=Ew<MYUkEppvl+mP;iY6`++BjW*G&mMw_MZMHQ<qZFy8Z5kx08iNADW~DGtwGp&gD6%HCBx^>rnkyxW#f=+ORrR+GMHZ0JZM}4vr65wj>9;mX18SB<ShP$u%w!^pHpZxsJ|`rQ`h=BG12Wc-;SQyO@!M#{R*IuhwPZ%ky9X1umU#~$)wbo9sFv0=Rk5iyEg?*)Y-`Tz8kI3dpp07;v2FS1mqyl&wStOGUmJAWQMGIHZMlgk!A${MGRkIU<FptfAsWhU1tv)#O-&$!zINV92$T>ch~3vueeXA1`FCyb_jo9yC8ID%qee>27#l661%`t{OvAP~$bz!5TT-{&<(h4aXxONUmNuqiVls&d2nY=fOE%`YRYe;`B^EJ@Xxc4;#YT;^nVO7R!HiiANn&QAlCYM+wIQfwjEIb_TW6f(OJ-)pV{01Gw$x)<i)t(5UFUSG8Z{AWBW*_R=}19I1u9Q4DoK;~?!uzZp(^Pm7SV$uk|h>YOiMJ(%|(l7#jI-@O&Sadwau<t#T6K}MO0g2*xE5zqK%^4=XSK6b=soT7R&R+;!G+e$R@FBHbtgOYn*ahO(K-qD<cmkW12Ho!iuepLn~_7Qvw(*lB&=|l2T1JVwsIvvVoP9+J>OgNuy%M+Ng?%+DVa%SkzQjEv*`~Z6%P1%2pYuwu&@T6-BnTjjdxEjbbz+NK#{E4WQ9lv9>KKNkyW@$r>c2v5|!lV@9!7k=?Fu-@f~M@uKFjNXk>D=C1ws_qRTLUCp(}v$Saqu~Hc<V<wGCMXEKjGrO@>8(NsEl0_0WR!x#cl$g@OCe^l}qOG>FHbEp!SwS+U44S57gv^UcZERX9-mP6{mcw>tbry|SP^`vk%t@Omu~?z2D8(_TY8j}-ZLucD<(tWv^3)%;!<KKL@-uy96<KY5WbGRtGA_~;vWZ(Q8qsV;V`8jU(G{__v})QmO8C{S%La)ph>IHjtCo#pL~K~Lzu(TcivGDjopiMptZky&jKVFfXslaBC2SOEt+q63jf&A$3vESOEkRf-R?S-*S_%zVgwbss+TCP?RZ?0iEkR5vFinw?6hJana@R4LmHAyFNn+F?sil}}QH&uKsL^J`#UyR5sSswUwy41&Xsr}jt%9mGv68CE1(Hn!n$bpRiiU+TnKat5TCQzywHT?HcW#BK+hbVU7SXn(jcCY>TE#}$nnsqS*i=T+tXeHvP{!28D;k?tZAFT~w%aN}A|oc!qe@mav9=6pR2bOXYKWr6Nii%MBO)_eNJ>LeQjCmgV?|8FNk-BeKoLTs)D476YLzmgsMM0f8Ay{dS*(;%Yc@)lh_cx<1dP<hK^X~2u^SeR0uh=SGDBlzYei#d+Zx(TQWQ!k4UhVBN+iI<(KU!=jTID{Mnz<bO?s`!B@L5lWf?JIv62kN5iCNAj8QW|no<-3VlgJ644V*yX=GrMHjSZ4vr#rvQ%uZKNt#63Sk%^AZJQF)NHZkBY+(_KB&jhGM%E=Lr9etVpoG*EOvW}gn^sY>(wShf8LBo?n#r_+Vri|Q*fLEv%qG~NWSOQ}w#BrY2r~(0W-*e{w26wASY$?u!&H*S7Nw@kY-ufu*sN-4kkl5C*o{^q)-c0Z+Ks5HjZ|i8HpFR4Dl%D^f?~9u-Ei3cyJ~yqd2PQfblYteXxm2D&g!g2K{7>>qG!vVUGv+#bxQ+ctY%bOR*<%Wir9-(YAv=(+hb}oEo3CdX87;(&wTe{q87o7C6O6E^=!nlLN*fLD6vVSZ22a6wPfFV@+?qI?=JfOcg>#0)tHlNH5+6rL{Y7@TWcn*g4(5QRk9Yurp=3OmXs7Wtke~X*xIm{x|P~f%@@q8w3oOoq)-)2xopCXuz5Ci$1G(q&&zF?a%~FL8d9Z@6<E~N3N>uoNm)dgqN8oJ7>j7yD@$Unm26Fh%BwV6DApM!+c8*H3Tz$cHYqluY)fQo-d(ENi)yBARI!j~pi~hU%`_-vgw#qYBV%g_q@bYHwvn=fTB$7}l%rVGXe(Rq?z~%K*pg7tn_Cu*TN_Xov8z}jtwxQlMQoF5+fj;Up+}Q#jwUr>lxr0gCf3?2);6(f*e2DjB{rbiRj}Ar(YDo1g4kOq*jp4vwG~lqt&Oc@gGSNwym(S=NJ&;U#;6pvXttUy8JeLifMk@IlM-5KNub6GG^WWSY*iXaW<?BXCcw64OEQ}+sZDK=B4)}5CpAS4TPlDUicJWSts28aA>!$oH+OeeBTyzxlzv_<yfj8_8_z!ZUgfB^F{%oDb2heNYBU=bCKVRj8+}^cffb`;R!x&L3Tb43$hBi?DmAH_09q^*S}<u%t%%i-qKOzrteFXxM7NGn7RK7ev1=N{SlEJ-Y*1Q_X`!@ROJ%gG+D5}=DYTnX+J@4tl3z7DB%1?jU{+?;f{nKz<&?#!*eNV+Z7`7wSj-ihDveo++c8@+kUJ4ODh|r6t7_RJVoD6A6}HO8VyTTxP;FZ<tjfTxv0D@<REDE!Y%2|0V{KSuZHg;Vw#iJ^v{V?hg)?d;Hqo|?7PhQf(W6+k45-+RZCKQ8N=rhMX-$J|Sk`GmYz0Q!M#PxKRAkmRD6LJJqiPbHDvMbo8Awn@ri_@7+DSF6T(;)6Hev`>;@e!RV@lV9R^~0g?aDH;#cY+au+}NGjgs2Q8JRRDqgjDbSeZacEUhN0(qw3sNRcp9NX?XyGbBh&LQ<MalSQ(bLlnuFn-xif#F>+1(kWvBpp?uYh>1l>nixV8O-9tqA{I(9v{6!1Dl8T<QW}G3s!GhLw8}|LDP=a&VrppEtftnIu@wfjjYTyqP#TJC5^QQV%}uH@TTokUXsTwgQMRm6R8_XLY;6csHX9+R)&jg-`}51qd)>5bTWKpBDY20wR*ErFB{VS*(z8rin^94#Lus*56&Bhu7BaTV#>H(wt+KG%jfSHXW-AR;*sR)8YGRB@Mz%FZwl!-}wNaI|8#bY8Lsk^TmZaNQji{p4ki`^`rqZJ|XF0&4m~swA%TqQnXxW6Cr5i@Zw2`r`jkJMfNUWuTn<U0dW~XN(WzWuztdS8)YY1vdVp6GvQqU=YqZUm;8$^`^YB38<P_2_@RF#;ZrphY{*`(5I8yjm0ZHkLgZADoo*`jE+QMMFmZB3esQL<>;H7S8wTO<iAwkX?dQLU*hlw(9TSc)_<86_lCY71zwuoy%I25bXq4YXRpWYm_dZDNZQ%7QHsSranUTPD_Jg3xSP6iXEeB}rm7vYSb^BGX|-jj@uZm07Gwgw&BF8Z1p}imGI7B+Z*@l8rXDNU||StWqjALeyz0uxVD?D`q7jqDe&>u#JMYtzylMhK-OmjhLWqTWVD?EtZ(9veB?=EkvZywnZgPwj$WtLt3#^RijNdWdsBn3kJndG$g1jqR}OYTA4FNHcL{<WTw>2%$A^&Y*S6PDl}ONOlq-OEo@mdQduRIg&7)bB5fNc)D+2+L@A`8t3_oL%|ND2qD>H3wqqDtDhy$zLoG>y(MTzZG|d}fG$dlIYeqF14Xsl(ji|9eWQ{}`G+P=fO2tSTjg1>Ys5a76YO$?r6^m^Vs>P_Ws3IcR!HR=OM%IL^n<UU6)nihXFpCz5#)yn<G|Yz4wUV@K$WgLY7TQu|S&XV88M7iRXry9eVl5`s7>X(@2G|0PlGZFzZB%V&5ZOeqky#^F63weAwXAGxK^myh7Npc_VQ7q+F;TQx8f7DF8j56^qQxPyZ4^a~8(Ao^sV!qstXpE)HAPhxDu~$77B(|Biy9)u7O2@Gv4o>&sV!KFjbx3ev1rn2HCQkjWd@@ai&&#%ER`9Nqh#2@h}DB;Oxt`_+EZC1O)65*V@6CUkgY~bOD2^lSSn<sn37b}Wo9yJH4_V9$!SvvC^C~0$q}}V6iY>+2#8fOpq6Zjr6mZ+$&rf@tW_29T#=?ttkR~I(Ys3IDwAfKB}6N21ZvH#6tN~-C8RddvPG)+<PBKEzpTR|shaX#V5U`6EdKJAF$w$sr3-+;A+SD~6@T3ERkoFH*@V7ZG=e2->u$zehSY{-MIBG9R>auarbe3v&y3xHjdF>xT6x)c*?HFDO3mYR*xHhtY-&ww38=-j8x<CYW@I(AM$}2R5Th~8x@fGH(3?n_nWGkoGHN7<i3*Dw7{Z{_1!#&;+Dk=@CdN&zQHyMAOii>#v5PF4Yf-7CnX$HmL9`X3%`I+mHnUho3T#Z;HN0B2%6{tls}Ac1IVw!aQlyymfN{Ny@@>tTwMhlEQKcfIM%#GT3l`Bv&}lUmirCv@6q1<OqS2a|VKXsl8D)}<ODaQR$jfGJ7Bwceuu@RMYK@H*NvM#hqRIk6tZYP5l|?a|My44wk)nvQ#ezf<5hBY`4XA}7rb<gAA{mfMh*cUXGfbL|B-$)kM5buTv5O4Un-&TU7?PT3N|HbsDUywnHK4{NHnb)LOl_j9nSxb~qKMIr8)g#-DUD<-(@JEG5uu7mjWIEhNl`IU6$=X~B#D`fX(+LZp-qy4DmH~ISjHn^kdslgW<{wfHW0>YF=DA(Mm1v=v|9pD5Fxaw29hZ;jhQydtt&<%h=oSf$&^EFi)uD4g#@<IRS6ij!dnGVw#-{vB-OB%8iKZ_ph--XG8rZ+i)={5no=xOY|AuNqiQQH2GZF}ZIunA8(T=zY*LKMY^=<cU|QI*V{NfU*vLh)Sld{(F={P~SuGV6A*~w5wo7V>HUgB}C1S=BC=IF<(H5<W(OX4PSS^U!qBhWoNSdQmX*Q#2nAVt65{;%&Mza%AXwhP^Dp1*IG8CfA5T-3{A%rRjBN2)=h{9l~(W6m~i)?H_09rN-Xv*4P!h#tV8zhx7qC&GPWmZJRX468NMuZ{-2^0+xg)EBzmNrBhlxTv?Nku56lGK_pMhLAjmMx8J%w$<&4FpjM7!z$q(rvaY8!2reVu>usqiD4njciquVvJCh7PT2BDO5{oF-5EmsM?K<v22MLt)$XuiD4+wBP|t}GH8TpA+m!;qfE_MsEQGaGff*xEJTV+MZ52t!xz2VGLmM=q+3Nvv7~00Vv5BwwON);K^q7&Qz%TsO#*<@nlQs;g4Cl7*wCS+7^D*#Wr)#f2#rS4v8xdVv8cqGYE5F)ZA6yEv8zUAv_)z*'
    b'44V{1tW;ZAsM<CvGKw(O8VzbARgIvi(W@I9V-{sw7RJ$~D@CBTjg5^Oi&Iq?rdBpqVOYg%#bq|ak{V3ZYQ`$H5SWd&G**(N*0B{cMzO0#FlseXilo#)(8Q*-VyZQZYQ?it3dU5VYBtTQF_lKKila%aWU*sWjbe-%HCVN@Sz)y`qf&{qtXmsmBtk7%wW&2pl(B+k7L6vPl8D<ekqS)~Y&DH&Rc6^ugtKL4rex7;DMCS#wu@4ju~ve{f|EsRHmIbq)Xb(CS(S}Ks@BD0YP41@iZ;cxXtWim#?=<pf~++#%Cu&Pwy;Rrvl5n&)}}E?)+`ZflTmAF4H`3SYHf@~ZIZ@Kv70RtRv{p&wksCe#kFHqNd^jxwHqS9#x;`7qhvK`)LSUYMq3HCHmp#UV^v6&#i}aSD;0*uDM+NoF-s(rrU=C*tYa25M#xs$HEAd-Zq*WYB~6s7wo_|cQB<0yqhoDaHfS?#wlNcFuwjUeM%gl2!DC^QDp{t6sZ`r$s%tev1!=O@jZv#M#bq`PO@e}(0<#j@Op{Q_NlRIUDwf3C1gRB5(ql|Q(WJ{wlF_vqG%1yUvIQcESg6vKi8e6IjH0YqsHRj~8jVeru%bmaYSh~{Rw=e3WgAv)QyCN@+Ej^^vRgHZ*3w~ERvA>=Q)b$m6i}LqD{N$`Fa?C$7Bw2SD@LPgHnzY~5wuWhiZvw_wl<B8VglBUqN@hRC}m={qhnh}jarKpGe*?5GL2ZFOl+pwO}1*ltj5yY3e>3zD<!neS(YnErYgm>Y9!f9L9Icw&9G?=YWl5QwPR!^v6Dx3*0s|Zt(ffM1#Mcjq9tlY0a&qAZA3v((YDb~8>4MSh}f(#sH&7h7Hm@mn+izS#1^mPa>msnP;6MSMYPH+hA>GHtz^nplN2enZCF1coJI>+BW)TnZIUKblMQ5uB-RUL1c=FKW=OR(f=nYxvNl;?=Y8{%8YC#C83-g$h$50@K-z4JELkQ)5Sa}jvW<y?kxDU<NtFU@ZBbp?>0@I_V+ACcrGi@~EJI->iyLUwKuA`I(rXnK$*9<|2^5$zTN)!8(G*!C#YU`ZlW5hV(ohkhjInAqA{e7;Wj3vf8Cup*sI?X<#RZHMLA04QQMM|LgJRgSYST5M4W$y)Rf|~Kvo@0(QCnEn#@4}OM#i*8)CEx%B8o8pni8riB_yLwNYGWWRS~ctmP&|}1X|UxYYCH9sMy<TMr|2VqhiUjR9Gmin6`|YM5(Pw8cfF7wV5VkD;mi}rYk~h6F_Wch%(ips|B$|qKXZXAz5Zfrr6qx4AwOj7@CqylF?R^NtmF~VMwIgB(zqIqLhG}3XNMNrp(($*-A@eYBo)1*)5r9lC;v6Yi%196lm5e(I9P+r5eUDsUv9C*w&f}lNQ@(sWMuVYQ!*#F{5i@v=m9Av{{PTTD5JpGFWJgtQyi(YK^ud2FbRuVA`UxZDUq7MzJ!sBWO)BW)RU#F^HLqXtAqiWF(m~+ZHngDYnA43Mj=(ZL<cfX*MjIRkalw+hW+3#R|=ZYT31HRt+soDXUi4qhPFM4NWG{+hJ`5vfA1vvQ4VARba6et)ns{4KP}hA|@;qqGZ{mGYrOzfQv;`SgKZ41XyJ&2{55b8ruS`scg)vVm72!n6@ghu@Gw&wGAvx+Y*rtp(&<m5Ta6w!n0z~)M8kzYi(JWRRJtzF{^F03~jZEnAnPoR*h*bw!)hmP-SLQ8%e1qt*J(>u%<G$8k=P{QIy*&0*V_H8n&fvjT*60YK>ysV!&;-qZSQ8w#8{NZDQL|RBW3T#k6K^v29sVBDEy2p{0dvkfyb(MzIwpBV$IfY*y3}OhhD_L8TKS5=53&Hr2AT3SzLPBr+QdK-OgvDO6Sn(XFZ}hSeKb!zh~1xZKLbu}K?Htq8(eHmqvAaxHxBf9Gy!F^NSaHE7Y37}&IGpp8*zh$9%*l8s1OHl);Su(mB56-y~8GfZn5qeyMBqiHP4pt2gqu$W{~8a1OV)}oD~uz*#HD$Gk@(X?v8Cebz{WUZC7wkff-5u(Pev=Ob7ZDNg5Y;9W+Y-(b*R;JBBnAodDwvA{i(FW0KqSn~OG!lfyvZHDg79>*?+f5oQs%&c*)fm_fq9bjh*v7WhmZ>ZzHqne!YAvHCG-!iTZ5gv^6^V+HH71RdYAX@6R?NX@w3`x4D7B*nHe(V@6Cx3)X-KVvrbUgSj8rVeG>Z+aTScg`wt}LfqQ+sPGSJvb3KR<2SX)ME6rn+F1+2=fZLOKLQ5H3|iWH1gnyA)|U^Hz|TG-nfv{50b+7+{EGgDD4s$*86nl+@1RBc$cv0AZhVp41-%3Ee8#a6>=gH=f=Xw_o2#tcYmtWyjrX^K*c8bq5VvTT?@+SV<g)ooiFQ);#=V6A~htW;5%Og6Dtwo0KTO}3KJV-_geK01WejELD-)g-Z~)U0X>BwE&##;nr9v0DUfyZiq9^)qZ%NVbe)K@qhYU-#RllTAsLjY4TGSp!(3L8=lW*(wuRC`(4t6((krB5NCLTNIRP#Zj1s#U`<0)rzRmZ56hoRcNiWYJ$XKHp?+hBGIjq3X5w=7OfghgKH%l5w<mDF{Le15m+{ju~i1fu^VWuVyLwmqgz02SlW$iQd$zhtZb304Hb<*T8m>FNi^D`Vxwryk}+V^YX-$wrdBLkOq6U)v2CESA!6E%TTy5=MMk!Yv}o01Xxhfcq@ftf)X0d`r5h$PP(>Jx6jWOq8bXMSZ3tQ;2BgLc%&crhk}GJ_EE{A<qfmvh8jXf+k}_a~ih`v!EX|P$jD*b_7_w^=YicOPwxXhn#-fvJCZxvE5s0!{4YiG8+Z1ZFY(~bS*tMBS1V*CRv{XroHh|dM7NW7Xii~K)YJ+OhSlLFInxzXHTTxin+BD6jlqAzqY-Glakr>9L8YPILHkoOQ5^7CsO*V^dQAr@Qk+vx`RT-5{TSZF7gu_!|EwLnR1+ZAqVVI*5q)dp>MyVvMWY&yEi42h1mc@xAj3r}ICX&C#<Y=*tG{Bn~3P^)c+GI4t8K#YCiLxYOQxPc}BO^(Y(^Q7Y!Zy^%i8P2&rWm1;#T!P;D4SJ4*pxO+2GIpcgox6`GFfU^RGUP~ZA=)lQffs4wvB2`TE#_@jZGxjswhe<0z*uiB%o?#kfhexA&Hw7H6)a5YZi*dZIIDou_aj9C^VX2Xxl{uk(ilNM#ZF3#(<?VMr2HuL{Vs<NMy4Vw6kMWw1!GHVHqS^jjBZkF+@f~GQgTmG^wJJBF2qE!I}nS8Z=WVQ$+%5jkOwSn<9#uL<N&cnP|~u#fW4KQ!+qdvnDANA)whJ#DomN8buO_nAprpT0tlbZKG{KWC=D*kd`P6DVP|d7Fi;Jg(*=2hD0=I)Xk-aM8ROuKvNWAgD?>m$yP8Xv954~1PvsD2t**+BAJAO%2^FX41k%MNXk%<%0;oFQqVGuDM7L@43Ui(u`?+VCMafz#h^f?qKGDvM*eo{D4@kgu@w=bkdZ_}*tRQ1s~c)87O_#anHZ?FYho#sXxO!jQC1lrt4C@!DQzayjjF9?Y@liskf~*5#B#D55d8DUSJ>X{*+tiCAc`!2w9Ji$+BBt%lTeXjj71wGX)%o&AwWwg(vVPXV|A6(eRo>Jm{mf!{HEsarXEFvQJehT>*NM9GTUeF+PSM*6eOc0g|Th2mF^OD{bRB7d%Ux>%WhFcsKvI5!D7fIlSZtY6d55)L{e&LNQo#VYt^?6RFXDH5HkcCjL|g|Z5Tz8OG`Adw39_j8f3{9qB5k$P=jbBn-r4M5mHg5EQ-oVu@Z#Ig)j?6Ax14EQE1xGYD*T(+AC0+6ByC9-XPT*6&B{nVAPUoW;Ti{FU{mHzV@}_aJk#(?>%R*q^PROC@P5yTT^01ZL48eQMQq7W?I+Qw=|o(jgU_o)NOLwqZP5N?ssjk&8|kFG-%k8qBgWzEKx;R+hbb>DvGoTVxlp!o8H|F`qwmH#mf5O`SWQLzFzB|aK!6H76`?PB1Fk6OEQYv6^*>M8<B-zs@Y7eD>6-trW8{ewrMj{V=1+5LbVFarZHGHt+A^arlhTw!A*;0DehL)UgHkgvva&sw(L`4n`LHJn@U}+t7u;2mzq_+aTC?H?Xwgwd9k?xTWT7zQEY7+WZOw-)*{7?sy5VZY#UZAmZ-Lbw~5=dTU1se(+y%IsAS5<u}DPNrVz2CX%lKAZERanYADUCD`8Etnt-EXibjexqQSP>ELO5)*ohjpC|204W}|8`l*G2xg&3{13T&*@+Qe#&SlenXtZj<ITE>kQ#w=Df8o<*QF;x{CQMK`{b7-P5BC(aFku!2L+p=0o29qU?qIq{&i&1M>)f8=tVvJBV4NTRQqAHEFZDVRRsJ5d+AL|Edmeeb1ro&n-l~JmOQ)y)aipnI}ilnqAOKqguHchQXWDOeHinLIcts2<HwG|r1tZW*@m9dLdZK*AcTE$UdBE)KBvni`$n3EYrZ4)yZV`?zXTYnX{<!H8LDVl<?r7JO{MA)sdNj6Xv#+KPzQ)(+ktqEgDTNR258feiO6BQArn@r7OZB??0*-5eusj^LlTWqa_t%8-bt*c~hBG|UAg4mYIiLq^IMGDxgEgH*7AwX4pYjE2}Ws1hyH5#Kv+ANG@F_C6fjkb!l8qu-_wk@e4l4NWfN;aXalW3)FO|7j_w$`*!wl;%UlF36N!BaM&F|8Cu39(T|HrUi+)q=*hrC_a+!huFBW~?z4QL$}ev|CYV$yn8_SlZf4Yi$&nHjy-iuvW<xR>q>qL=@Ru5v{aMlGvKnHkA=ZsihPlsT7P+Q4~>xLQjb+b7lC^p8M=P2hotpgw&<H?bcadD~S*uY0RlBL>33ea|y;{7^gEAFC(1E$A&zzwrbd`LPI1pq@)uXxw-J?W7{0Ww3SL$mN0;_Kv<}*#gl4=n2gb&%1vcWwggUEx<!DP(nw{2YhzH7)V3nnsF<k6dbz2l1YnCY$qOSaX_}%+xoce%AX-S!*tCWzC7Tm9rpjR;H6~iiMrEO6FtM^=q)|#j5u(~OQe#O7jF}0DTgKcrr8YH+kk~9zn!~$tHK@dEMK;vR!h+I9(%TBdNm~>Y#WifqtSfD^X$^$g3u5z9U6NL@M#7B6Y&9sX*ve)a)S}p5a(0&0R?xPTTUaY?7L8dGSgp1#8nZPD)l6(DSTieQWi>GD&P|UksLj|=eW~V#)V^nGzTmH)Iak~-zVvyQ+)HIEXS=aI)CXw`J7MJ6*vBN$ZK<h-Rx*N^qhhlPYR$HjYSh|_1{7_IX4sH665DN?3QF1mHmZh9TWKv=s}@aIEo^LR8){>1SuDbg3KGRDY$-skjj1f#6x%jYlr~X?GPca7twU{CVw(!a+^{)qhqf8W8Q8@elV(1KeKT#`rqnBGEtFQkCdB!nU5#Zmn^S02u}az$TPoVNiL#p#OJyY6R?%${MYhJHXvHSLv?|b%wFt8^tu1X-Sk^F%W~~&JQEi(os@YYvC9};5*p|k`t*Q;8wp%H(Y^JklX3as0+g8n#C|0T)17eoK*;Q<9R5n7HSZvg6)v=nflrs}*EmkeI!GeuyyjHg`R?VuJOl53V%u%woCPuPV8pfh6t)p$Rs@T=OHn~RIM!;IpTWS&%DX>#E#TyK*TMemgQLwh!DQys~fm=mwBDO7*t)#Y!TPDD^g|#bW4Wno?R>GS#7_EhEiptEPOxl96SQHsR+KS9-U@5lLt&LR8BW%>gGMg)GDYm0xgAKJrTUgREG+5gkD9EZUSgX~zc-wPZbDKa`v8{^Hv>RfG*xM1dHj=bbY-%xR)r(QA%9Ps$jDjRuCM6;kHrFkykrp=Re>%3gvPBW7*e#-?Rf(0eT470~lPOeX5w?vIR;D)1Q)W`5N=(%hT0t_bNed)RixNR5OABK{(TRpO2(*b(28(2*rY$4J+|`S0$q+J%HpLCHTEr<yK?^Kpl3}(6X=6oe6k5c#g4;B0RBS@Fl-ef2HmcaIhS6HmrEFDf*#^YBF4EaerLjiIV<^gIs@SH}O+_;rvu0wp%%Y4_Y?juw5|+l>QVVJuNNW+S%V;*Jqiv!!s)cM&Wer0$V^cJmjIF3v!nS7BvqzD~dv(@|Z75PH5>1p=)mu>v?Spb*t1+2It*T6#v|=Mg8&p(Ajf`y?DG1U;Bx;2sst9P3BR1HJX|hSOir5=%RLxSB#G6Q~V6C==ZM79mkwICuR>4fx(@{jWsx^wH#@0-0XxnWPB&LY4rDEBNVOwf6+8a{Ytu2&nTEwlSP{ypqY}r(x*+8nL6Kxo%+BFHN(ru#}Ha4-eQzdNG6hzcB6^)d`ZCaaUF^RU(RU2zXQHVoYuv#jLj9A8s*tJH+p|pn7+NHHN4Ww<cZMBWIv1GQuG_*#nCdAFCsKn4vkSPN}s>351i%g<6u|;Dt!p31)l**!&kYdv|kYa|lM%Ic9rij}#qCWlec*_;Gic>aFqc*CnQ)L+}6lxV3*Usu<3R?;&V@a|mjU_VLi)t%xZMP=bOrvFG0*PvD%kQ1$&?SjO*IzpS^6_awn^=U#$+2vsDMBl2St~wr6?UU#RkCa$t%^1@w$+7f5;06DQ&w$Q+Etq?V52K$)YX&}+Kd&As1(~q+JdpIv9*n(NLXVC+LUaTz$LY1l^ZCk*cQ;+YMV)HHdVIDt(2{4Cdk-{O@!FiEsc#9vo(rBErdgCYgAPhEty8lNZUn&BMpjTlxeaxS({c;ma`}n4O?pqZHn2MLkh;DDYa@gv|DW%G+Pn0ZDQL5DV0Xl+OTA>#Tce-rK?so0HU^&6lz;$VlA{{+iX@UBU?)vfMsK5qh>V<%~+v|1#E3blWkP2khGwgv09C58jEcjqOrAN#BEryLqwJ~A{tG!V#YR;YeuxC6on?%Lt@CYRija&jS*<6Hmee7jkYWjV^}p>Ew+f-jj{!D=!8bt(W0?tsM?wn7&L0k0?g5jk`~6TMyfX2jBQYDtwyb4*)}%RWX7RDw1(Eks~Z~CtZNd+62@gV*`y*XW~ETsRk2O2n-sC8)N4qwYic!<MYR^NTSRRZ#f_|OCao1vMQJf;F<CVx(XFv<Gi^0vZB?*SV^9KsP^x0K%|<9wV-~Y*Sj?ct)v&EhODU@nvTT6`ZH<DptR^*;g0R-Im?4u^ZJMAMQ*Bzs8&wq*M%pYvRAXA$)o5X3QM6h#l@`Pi8)DWql1n6o7O}C6ZDu76DvhI7D<+Mo+Zu{YR0NS*1(~5tY(<%Bkj$k4G_u&%D%jg5shWtkXryXpkjWUJ*Zz6ejm@^@wW8K7j9RosT8OocMzN!9gs9rdwlIv16^*JbMQmEt6eT9c1lBB687)~gXtf%~(rjx$n_|>ev1>-m)fO>SRxO#aRU2)rYQ{FGtWmZ#t+A|aNt;tLji?x=%+<4MmNwC9H3_yV(Ta%CWPvI>x~&GR!m+U>Y^?nK<1yPCRs|U$SeDebMYKh2L2W}~t21J&Rwya9)NDx0YHM19RBf>kl0~t!Y#NOvsSRR{8qs4@AdMxXYbKLx8&u0xlMqx@v1ryUSlZUbwhL8E&}~e%EgI7-&7)H^md4ann`%v{uwurj+gRIEW~wPD(UF#nSk{WvZ5Fj9V_GQKhEc3VMXEJ2)-kF!+GaKgqiQXzSTvY5v1$#d+LL2Os`sv>B12RbHL<msU;ApeHESczs^)=6l))d>(wkhlL}^VzHLsrbyjG)FDx+dH$y8R=im8AW7xk_zvsO%`dBcLFg?kyxHu$=1MztC$*)3>|Ft*t(s}|X?sm|LXM6^?4QG_Cz8s@qx*EZ(X*u_>YtZY)2#Ti9dMG}_AqO)aez=*5~qa~<`7({DSTWFx#u!fCMSjLE`+LG8Yv{9)dt&-GONU}&*w>!g>Yg4cDwc)9nM3J&)Susc(GLpr;?hMab+>)?S?c69zHs3pS1XC6Ft^}46Gx^(BX||bGW|QYO*H}~^<#qL>+j_x9#4s9cLnWb-L|Y*U5lq>>cWOi?GH=)X|37{CeWMdfMQ8bbyNv&*Kfh|b;);K+xRN5C)X&#WkkPpcV9v5(kf3efZmk%|%ahm()GSnUv39PWrYpMf>p2fu3Epf_IwHn?v{{-Kg!+>p(y|?!g`%kxQYvN*QqfszL`Krtu_lvBEMpl>WVI$LFPER^mFoU`{JsBQD~YC>0Qa#Gqjx-bDk90E(YDqt5jL8Oa@&oSlWL+WEhfg=*dnc>)~GfL3dE$MMxuh5n5NrSqiGeiQ)<;?S}ol=#+zFjD$%hKQ$%dqHqecR!cCM_Y?~xD!)gtNRy8uP6vnNzZERXi6m4RPLujh1CK7G7Z9vA<W^B|Im@90+t+PvPlQt`6b{l6bD5?#s8Mf4FF_hW0Vf$>{wxHFflCNyca?B`}VU=rbK*ls%MXjT2Y+BKzs@rK1wN$HMD`c&T86wKtP-@g_+ZoGe6ErQG0yZR~+M<hM4O*tV=Xti<Ce)hM3`kmyv8dXaDq%)Vt!=AmZBj#PVz#841dnjc<*>?awUD(4s%@28$)y#T76b}rQmt0oRi;}jGcc&yP)(HDwy2$<w50v_BBJv{Vz6muHYgZVY%-e+Q!{GJM9q(EVaqe<9JiKd7_DuE8MOw?tgIPLsZ2Et#?;NLWet>DC9zt<whFD14QQ3MLsqsn6Kbu1tTrnJ8yQB-iCL``TU0wqcBQn3`T4`m0VWk$EvdCN6^*rKq^*RNu~TF#U|UMiW)#L@N|t8S1q{?SrX<-_i86&&*tRO!EsbI$GHp>Up-pNg)ljyDZ4jF(uj50qd8KxdO{uckEt71l3tMfq4XXuXDNIaO)NQsYLrJPWIf}((qej&cv{p*zOE5xTd$iV#XxO6GjA+uxt75h_iEP@~R&A0aLX3+DvnjBwR#O=bjcB&kgJ!Ze4UL_)<fbXTxf|H_+0@mgnAW3Y#Rjx(jkcn!Oi`4nZNF|`bCh{)orB9W%P^y3Q)=^vFf~ZUZJM&OS+>PBVMeX7OfZU4pw=oXph`B{Ehddh74LR6YBngA&vZK4)vZtOqn_$rw8HLlPxiVPBE0Ilk(wffxp5N~l++qBJGSPsV`LKBDM=efkhIM1?GUI*A*wYLS~jd>Yb2!-SO}{YwSt?L*nUS#R>qK)_BPy7YS31M)uJ@@+AV66ZCF!kZR8os6Eh^tEt1&UQrMddU|T9xs|?SqGnUMy+PiJmF`H2Y+LE@7kTs>TErDARTR>YN!&N1%w${L<Y=Bz|vdLAcRsyyP+h$f)tR=R>+EPt}YHcXBnYF5_7^Y&F(HUE2R>M}oYSc#CZLw;i(Aq6)7S!8Xn#GJosHE03)FrhAY^nx~O50^vwYK$bcF~MzTLq-lHMO%FQGi98B*e2)V$rQpMWV5>G>KbKD+M!aDmK*FSY-gF+XXU;!DzI~#-nP&w!>2l)tZ@<WU;bYjjbB1V5ZrtDzs~2u>@mdY9hsBYOST3fo%<0wn>^sD3fNhTO}=xCL2+)ifk)x%yKc36-6;okOM8LH7T)1u~?&K%|UHmcUx7UqQ#?QWK9}ok_#JDph+pU6s?U~uj`Btd%}n9fyIMXY?8B6VzU*pZLv*~zGGq9wwo$%y$#65wqm!}YAG~OMWW1EDbK#|W6NzOtdh1XMSf&EHmfw+8D`eC4Qj?zl43!vX4_LUP-@0uTN@U#ro`D+)K&{jZCZ?E5L(r?tV?FKW{sHE!K$jkrlqB}no%;wtXhD{u`QX3+ih7)6_vJ7)l^o+8Vp+%1j<WVOs2?~u^LlVMp>kaw1~*DQAtJ%YRX$At7xNbqE^63T5Mw|VXJJ>3TCD?B&Ny*nNw}Hg|%xHZAi9j1#E_!R;e3AF|DZ8q{3LF5^Tk(gj*_DtieNSY~`Es+xoNeX7sUITQasOu}fGy=QiKk;{Ef7Su)9$O@xZ8RufsRBy6OWY^KFFCjZ>Itk%(OtrFNwz|CURj6?-2n$al(1f<Z4X4#`rwN#@il+c(dWKltDD>PZK8iP{<6c$FSVm8oip=D~uD`^VG#*B$;7TQJ(n5~K#Eb`n~+N5l(HrldmKX|UuR<W#o?o(sVen)Fyw8l^sS%6W3C23a1G9tBREk$W1sYFF-3eAc|VOtt27}GS(DKg5In<%6+My*<eu~y9!Xe>%r#f`LENsX-*sy4NXi+`rp;A?2cO;NJTX=O<>Oi>hDC}^lsqiaQ(q{?k!B0{#?VXBR=s@bGu(OVI%uv)RUDAqB8u>J2gZCT#&hb-ESs|MLEq)BF#sfM#erc*^|wQZ=yj&oF1V_Be4wyj%`2P$TkZM21zSvG@7s}jm%R@n^|5vD>>w#6F~HCt0<HrTB!uX4Y7PcRLeC9;1RPQW&PyQ;0BHm$9aUv=gsUSncuM!}ZaF|Ao6T1~7)i$=|a2EtUERkaaSTP$s8)RC}l1+{3kTUOLY#FlECLe@=-Wwo10u@=gbKq#%NGelO~7Rjj5ts23#7R@bUWQ@uMp)xU67@;v*#@kV>TBM6?*)}C@Erqm_*lemnux+-++BK|N#bT(fMOup11cMtwR<<UhEHX+dB?`?-F)Y*xD^oJil@_+lqN)P5jLTXqMztE1wKSO3nS`?`Ln~&+v}(n*jF3_qgIKmzGTSnvX`(jSl|_=ptkI3JL`IWrXoSoeD7C7^YLhcYu)`~CQkhMrsUn$bB*4~-Nf_2jwFQh;H5*vTh>&TfTCqlIS`t#xO{uckA%NL3SkzTAn-(TZZIZE3ZHqEZrVA}<F`G~tWwvdam}0RYMAaJ7NrfUSN@kL4CdQ<tX4Gt&WNk!S6j3I`)Uq-r(pc7P)uI+il8jqw60wC_L91GYmb7hcQ4v(h6iaQ938b@IP}Uo1pjx#Rg0TuRnJUW4+cl$Ngq5*cEv%bc6%#RLS&<~6pvH}qQj-!w)T3f8m8dHitx7i4Y^{perL+rV*fx}E7%13PVTx^vHmw^b%V`x`5o~OgtY#BxEgHt8+GS%_O|_`nLQEA~ZL2Z1pv0|e*flf_ZKGpbYep(IO_s=QN~>f{Ygz~_R;aO9+iFH=w2Io2MYh#ViZ-JP!)VnNV$^L$v13WI7HYsrnX5_w%_NNswoMTgGO}qjXpyGS8i|ELu|}Z9w8En*8IwRJ)K(~}#fmYCNYs)gv~6gjnQfH_q*hBX+XgUVR2eBNTSlvDVVasuD`eKp)XlJrZIKul(k3yg#L8`<nOKW0jV)@jR>s)HW)uyTvV#@2D+=2twpMIQQ&t6LpsiA=n6}IcHp&d95m=*2M%IRtCdk>f8i=tVn@L+yTC$r_wuzOCRBG7TfvFWOA*Cv86gHC9ZDg}rV^-Oy!$_)ai4|j5#=)al+ACX0WWlskW?EZ7)w3H^wh?1(j4=@s#VpiOwP@6(AZAo-!m+l+8(_@>(wbXJHEK1sBMmjEwUpSgsx6~hN~1*)WX4Mx#jKi*2$-nG$kAdctk#=lW@>7qOHj&e8dYXSt*oI|EwUQ2V{1yq2_`WzmNJ;hDij!|lWdl1DAgLWXqdGU%7rs!3PD)46k`&E#z`W`h9suNjG{GC*=kL(Sk<kH*)u9s5hAv!78Oz!wupo%#R^#4N)@)o)SFOh+LjYk5>QEoO{I*owk=jh(_?K0#bP69D;rs5QM79&i)&G~!%anM#cORAv566i&9JO$tjTO*vbL;kYhu<b8%EWlnW(8|(KR+Hs8Ly}v_YzcR@7pQ%FIxs8%l#l+SuAF7O2~8SrXbUYh<d8TM>&`+Zx*v*sZq8%}tajrcoj_M%x(LDx%vq2yIQ3O{KDk(^0lo*d~_CXtuVLwvgBc#?@IhV{Bm(HMT0E);8Nl)NP`)ZEHXl*3@b>wlN`SG;3Q$tx>jRF-)w@La<g#G_j&INtlH(1ZA+wG+H&H)(X<iv{@q>v7=QQG*&ePYD+~)Yg#mHTV#@`#jvR;(Tfp9QALf3G-ZU+QMQe>5v`1CZIfFOYeZHxCahLAtrnD{V%98UMH(u~6vkE>jMO!hw$f@VMvbk4#8If&ftc0^w8$dSt&3RJ*s)t#qO%s&5o1=3TDDVKi(_E6iq<8vN;P7w8aC7z)M%o`0bvUpYTD7XZD}o9Y@2GyO^8<3(N@7VhRE7Utw<)ct7;nsX2DoxV9E_9DU{e{X2wurwrXsXO9s_jR@9qFY)WhfYGSo94Mnz%CfY2UQL0FoW=P9Lwy4^g(WXYVqS1{bEZJsLRyDL3l{D1IgHch7T56=Ns3RK{Y?(Avm4j0)u%J@es70)%#cYj@teD!fP;IMFRYA5ku~x?0S_>A@ZB-V*O_d^BDx_^@ZAPqX7Ok<QEgM$KQe}Zat*ZqLtt(;;ky}D-M%1;I+RaI=Ky71GYa3Mt)-|hG)wa=SD@G#Bq}aAeO)|?U#A_uGS~N{FY?@6muxm!t%}B_ovrTP~)omD=QHm<tNG6R%YKTd+Y*nyZP}tS2GP6}yNwST#GDR{$vo&T&C0lK!nW!rjw#}5r*jCCl4YpHk#T6xNgJRW;(whdwM#75N6ofRC)F>9R(jlpZW(`;vrpXj5VXGTfX4$CPvlVSojG8iSi)%%rZH-x|Hls^g%3@ilR%#})TN_a|lGv8Usx7uw6^*EB!)B~j+EfZHsVG9xtul>8tZlUvZKBa*Efls(MH^}?QBh>0X*QEtw$v+XgJRYTYS@;=vo&K_v8as7*t0Tiv_WfaM$L<9tctdcqGr~kTE&gAWgv@Ks*6@MT9atSvPPn<m1@LD(za_9Qfa2FBU;3jkw)5KqZU#vB%)D8V5tIPjZ-4ACP<{BW~rN0X-bGD6{3t)l45B}HrpDcHk5>#ZH!i-Lp3!msS9GnR@yYBAVWf8DJ>LO0YV1aHq^1UGAwNYkY<JyQ3Y8<jSCnOQ6nrOX*7f+qa}=Ljij+g6Ic+GlE`S(Y!$RZZL*MU0Ys*@O{hwXRy1u4lEq_8vKEb^nX#y?jLSyaNVH={B-vP{Dl`frB~ez{F|{hiux%!rDO*OhCdQdtQH)zMja16mv>G+En;Rjd)f7~1t0vgmi)JWnqZFoPGc|3PttGN4i(3}jQ8GoX8&OhP&6;YXV^%hp+Ll(VjMlM|%oH0Hg%ymUu#qecVw+M}$zn(*wV6`QX{uB-YbeGREZL1r#@j0~O|6pISTd0&V;W3~gxG1QlTo7+MAX2om4ccr7E4hS39P0=H8zY))ujbx8jWd*HlSA0*wL!CEn?WTY?&0cP^2-ojja_MZAP@DnM*{CQKMT})f*;^8(|s=B`ZNFMy+fsVy%{9EsbPNVzy~!*{G#sVM4`9V^p;XV@#<u!IT?CAS6*1O@=a~SfZ+k)TYUrwjwZ<4JOet#G27nv0G7WZGw%fG>jz0U^O-|EMTl{m8%&|vn8^y*-fdEVvNaPrB>B#7L7EGq^73KNs*-%V-%%?jYc(M*xMCG#cX1zF-$a3i)dEOwylV^sZE1ovug&5i*2#Bwj|p{u^U*mvo@mIBGzpLqP8~LNfKy`grGB96jNeM)N0gQ1*%P^wl%e^Gh)Fdg_P8)XfV>78B<1SF<F@{irQASS&U^SXxg^WXfrCtjgShpqO(O5#G1k+#Wqc(kcwoCkx6Y#whBp6Y-?I+W*ChEj8P=DY88u0A~Kj(Dp5&jg|<bMDN&*kD9~$CQjuCrrHe#UMA5aOsYojoQ&P5tu|+W$rV=wNW{H%k1q@SWtlG3<ZKB#WCIr@4)mu|j3~fxB!qnDk%S8(|Nj92=3ak_rMjHk!Y>RDXHnnYRQKd6zs~a}P6D%tgt2GT}8k-QC7TTq<n#@EEsx6Bo%xguXX^}-y5gG#}u`@v`B~qfz8!BX4tX4I$ZKGBVhMO{!G{S&DAxVuS!81`ALSmY!Ld6M1CX!~VM2!S$Z6U3LZB%G1)X>aQsVJ#}W?2$hQV64LR7qmdnW3~PnGCXF5|YiC31u-x)NO4fiAji~8j`7)jab<+NLnJ)N@bCQ1d?JYm9p6x6KI6SvZg~Y(TzeN8f@BDYH1@zqElLJgH5G~p+jaxiXuRy%CuICRxKMwt2R{_APmVVSk)}Hn;B~<W)(JrWDRCe*-SMtwyY}Dwy`5*qgs<pwvDZ%)qo*pQkhManI&y1*h?gqv7)ll43@=ZmeVZQq>8Z+LY7*jX>C!mnT2Ao6`NwUMzq+mnT$eFj7-!iqL9(C6j_v(#U_a+ZKG_|)~3}+C1}w|Z6hjX)-0N3n6{wQ$!R5+G;L^YYg1^e8e2wc8&su1SfY%fwP-Dy5^XjVTT;ziBGx9=v28UQ6@_hSkxFcdWLp+fB&8Z{K_QSeqaqZfMT&%?X=vKWRT#BXGDb?XGHPK(ltr6WsM^uBfof2pSiwxiNS3K3t7NgYFsxc)kXFoUNRrY<q_S;gtZf;n3fpFot)wC~N(D06CACQvCMZaoBTZ~;VyOzut0uM~Z6!8=O`@AyRjf9JwQMO{CA3R2DYb1X#;Zo!(;~*u!qHgCZ5r6Em6)<<+SH)22-UDyHME$ew2ehXtQ!+aY?N%GOxZIuRy7K=wn~F*L|LYUZA{q8nM~0&qQxy(##C6FP}-Jkw3VR}#0F(zDlHMJO{PrJ+a}VsDWRx~L8@A7O${NHi&~Zw1q&ldR!oYGV<R?_C@otW+ZC;<gHvT1vueW>Gb>?|HmW5m6bwitViLxyL~XX3n3S=#h_uaFHDubfgA;2e#Zg-t(YC`R4Wdl8Q%!`{#DIn(C`qX;MzscJlQxY^O+^&T6`~}>mNrCMG|iNnNVKddgsG}Bks}EZ!V5)ZZK;Atw#`kmX$+7A%wlDt(OVlx(^VFxtSvO8+NA?bm9WW;Rc%FWO{&?j8&M^gt(z+f+XQCXnS~fDD8i|+N+POFZL?J+Mx@(d(rBVHHH=1*+iewAHcB?dv?ke2Srcp_RVA!zO_M@eF$`K}*wtAO$_C11D_RR!Z9^%F)tFICD{QS>1vV`OMYfi0M$=NuY&B$=wiy{9kknemP*sf>)h5vu7{&}yq{gKrv9{7%1*F<7MyWQ;+CtMb4Fua8Xe&lh4Mwvy5vb5xCId}|v72I4%|?-$G?=2%v=LaX2^(VCjFn?sQEj7Z7TX%yX&`B`qS%dC+Ksj~Q#Qdx1xZ#-qa_s;V`3{~V2P%T78#*S6qw1a7}U*d$(Um)HKSHDBUT_WXw;h<V-|uarm70XV@qV1)=L76qGZfsjI@lAp=pwuN@+4#F{4SbP|1=O3JX!Fl4>@snvJVw!i*6WNYOJzK}^&}qe-MRSf*5{l18?ffYoA|MzS`R5oAqUN*gL<8f1(!CILvsg0z;lqiItXRNF-x27^Q}rJA&mRhf+#nK5b#ElF%cLWvSh8Dvs~%3#wfG-9wLF``o}TG~q_(QU1yB_kwin?`2JXlatwYHV3anM*<#n<Zf}S!knU8rCdZ8rq|1)f%x_#A^)7RT4~1Cet-RSt?U8ltM(A2sB2<N~1}pC8XOdHM1!VB^oOlY$&9}K^VqnOwpl1Ft((TrJ9Xurj3azODRDMNP^Q0R-)FV#TlDQYZ#M8Hi|=OF;ZZt+a`^hGb~y$NgF|8DAY*VXiZE)h}yCgn5rm^ix!DN2`o`<Hls!hVQqqwL1Pv&6q${(AePdlBWX~U#5Tn;qGpjqY(!}aYE1(~Y9@mWW@#iC(voOs#Suh<ByBL!DIz6E#Y9_UL`2JL8Z|05i$Y988c1Zu!6wnHQL<nPO-&LNQkk(P$`!IBY-<vYD5GpyHIl;6qgzQB*)672Y;9KCQqe^uYQs@LkZQnMG}&O<DJo+zv1yT}SvJ<mwvq}mm4exkCaEOBFsKoxS*0?YMx@r%R*j<CO{`I|sxoF|Hk8R^vYIWj5Stqor8T2gF=j(5l+@CauuZ9A!Ky5n)-`EKn;U5;q>`y&NHvOMD`gWl)rB)GEvCjz2vI32$}DWuqHAcPn<9-ewz6ziw4zp{8*MRSP>CBUGAm6o5W%RL(XiOE+e|`il`&LRrip6J6|t7oGB#-`B+Qh-GSq5qHK^7~#<8+uXqd7oVp3vJwveJSDFoS?+J<dYCMH@<l5Hkb#xSNvP>GbWt&JKZLnuha8(6lcRGKz6#Kb6OlQNAKvTVZGtZ3Aw2HM8jtVXbmX-y=QktHKZh|+9qZLmqHrpi#&jFOGDWd^LJFs#!wAq?2mrZK41F|cHcCM*#dGDMn-MJQ@0)omh4qP7}ST3MoNB5NBPDY6R~hGdE`nAF)ckk-izpffEf8m%VQHKv+LLeXkXwS!w4rHrV?wy4<KM#iybtSPG^mJ$VOvNVOX8p*UxZIsMyYX;J`royXYYb6HK*d*GD&6Lbhg=%7&nWofhM#kGC7F$*-go_lGWU(T(P_2p-+Z$xDrAq~-GQ~!;RRv>WwHC3pVyKfw*4txk8)ynLnl_>>tXQgMwk=7cV$f{{w$xQop_#JQjbm+FB{o$XR9jR^%$p*sSrsPIt1@dL4QX3Ztce>Gnud`v'
    b'Gf|0=vl>leMq({XD3fX}X+n}vzy$_K#c4G&Q6|dUH8v||+f@~k2Byrc%&nADY^63+HdZwl)Y}TRWfW|Jwm>ze$|bh36>Swwwu!J?6>V%Sh+AxxHU`nL0Lev-6{|#Qim|jB);8N3jZv&?QK~kv8)=EQ#?ft<L{YYx8(K;znnsfr*xPKT#>qAfsGBKmvW=>>m1-!>TLMLGn4@W9X3b5qn@twfjYCLk+iMoKlG?`5T4s<I3lz<>D=M1;v8u}zw$$5fQXy0_$*9>|Gb)XWHl_+}mTjb@kj$Dbv{huSnFVUtHY(bKOf9ObVYN2Of`vu3F<Um4+Y~l1K&DNrM%7}m8Z2W78K5IJwvsKTltpQpF-FB8Z53!{Y7MfCX$_<{%%uUEOi)#ADm84Z$s~x{**1}wEfl3_)nM4Q5opA1t6~kYv7oADlF^AZg4T()p^9xPrKK|z!A-WNY6VjxSlY2cvYS}dvq-8c#Y6>Ywl=hDQE1r4#wgU4T9P)#)NQD=k!)%;NLt%6g=)d87%Lh^Q8kN2iqT^cw#AK1twoB(7_G5t#kMxunpuhpGK$GoD=|h;D+O#(iBT%rt3g(yYAYL2sH14x5T<2qEGb)7Widvw2^EWMV_Rs|sI5wE6k>r}G+P>(sfsom8dim(s#_#!V`RxTi8N}7h_Xuws#L`qjTAC7M8Ke{5o0uswvD7V)K-j}Dz>JyCAAHNY^!Q31y(CXVlB2bR#_pFP@844K+tTW)=dqSgtCQ8Y}&TU6s$JYvnW$-O^Q(46sfdLqiS0sn@y_PBG`)98z|YeBW1N~N<p$((NvZ(wyj{RYgM#Ft%|9Zp$lqJYc{N9Y-%u4nX!~BWJ#n}TN<+32G&&DHK3-*kk&TX)@>EFR>+%dni)d2p|)0GZ31kSRg(hMq*U6rR86+RinPUSD6NudZMNF8R>Xi+G_jg2*;`^;1u<2chNi8XC9_agV;Y97Oe<zWvRbIBHrTB+AlQYnwW)0jWGdKNvdpDw5*i4gsx7RMt)jA9Xw{<;BvF9bs<jMLW>&>y(TZXtQMRJgZM2mZHrmNav22TBRN9+T8rwD%v|A?IQLvWQ%9Pk8ZB=Ydfkm<w(F<CXO16TQ!YOQxs)<`#Vy%|LWK&^VLfC3!X>4jRu^U!fXjIgYip90ID-pJgR+^f~qP8dn1#Dqj5}PEZ(l)A#SSpKRY)y@d+JxCqW-DZ~Gi75@g=`cyR&A?eXxeJRwp1f%Dz;K>vKu1UlW5G5txSwzNi$~Jg=W+!+gPT>Qr23+OK6)CwhfBeTT^1Kt7ID~HDy~;wnJpKsY_t<NiMSrV=FR)CMl~^8I6sLV`FL)V5qBTt5%k*)Dp_YHWbrL17lSb%_L+CQ!Pfeq?l-#8X>Z2l+9AuT2U+}R3#e}YcSNAjTx{@Xx6l(rp-o06qGTwG`7e_4Mr%mMMNPO+huLAp=)Z)*+8b%lCldXD{P9ZNF}x?N{d>PO^DWH%w@918AU@)3IR!))iX@mT5B3B8f7DCNvV-U(zYZFn2TbPHj2e&jFDo~QB6pgtTQnJO^u4$v1*kxic2)AAx20cEjEdoG(a^msVWUhWrCHq$x_=0TVo}*H5wC9sI?_+7$~M1v{q)+N?S8oBG^k*Rc#j7+R_-ZTN@K2OtdQzVkByW#74D6t5IxiwoNF;nJuxT)S`s}TCEuxX4(j?NmQbyVA~anQBrMStp$roB(#<)HjSC3OeUd_(xC#G4PiwiOA$1R6vHq<7#b)cLt+G2n3Ew;)fO$QW~@k7vIS;_nWk$Mre;)awu>4`q*iLgg%z5!Bo>BIn`GH7Mxr&A*_&FBnxkqpDXp6%(QOt>Xxd99WSK}<v?eVxC8k0qGiK9SXsrd5VX#VBG$h2>X@emZSv4BQHi~UvtY)H^rc+5-5@m_BNl;m}qMKVbCR)ulB}&GM#U_TDOjSmUCfZFCOi-rGXwtGPHIiwYYfY`B0|h2h$WnzC#+jOAki%vYDHBk(W|6YYQKBM5k%>bgQ&KV%(wQ;|qErPXC^IHZkt{^S(nO-nXj2O@saBg*&6+U~qzNVyF#rsr1sOtSl*S2>A(jjRm=Kf_Flb<!M43V)nif(>A~G0BU}+{L5FsW^21$&PqF9A81S155W(gq^N+csv(nJ{qkTRHKFx4%Hkf0HW!YK$cWwo)INmfl_she7wDQz1<dDYsnkdo0TrE6J@w$yDbl$#jJ+Z$FhY}To3GD!?jEtG9rB`Q|iQmSl0u!w6yY}&T1sMey$HrO>r*(x^MN+6b*wPZ4sB$cvi#?+fuixruTTWnHkSr(Q?jG{!WnJXo%(Si!XAxmv)#wAj)*=kv4M50LAnK6-SO$3_MtrFV_hFWa2(l#X8hPG`jH3ey7R#QUOZDP@5EY)dJ8z$RQ$+WX+v6ZGqjjLL$lComj38alFRWik!G?^8kip8O{v?*#eL}?162$XAM0jPpXsVymrTFkT>m{!@PloHuSm9?{NS)wJetWeuiHVKiHfmk-xu*y-e6f<U~Q!{C%HEhkZQy8?y#6-5KQnn&y*0W8ZmesJUYTGoavdv0pi6w1`n_{s-R%BU7whI=-##=1IO|03qjA)fLY-H7o8q}J$YFaa86m1z2Hp?c|r8Em=OEHkqXq7Q-Ow?&0jN4OYR@qrB)MRO?wpy`E5=%oYS*f#R*+wfS+F`A&G|C%786r_yTQtjQZLMvH$Z3rz38fWdZJD91O;*!vn?<mtnx<u_tz>Do*rM7{jWW=hOcZTHHdf8BtSHsAR>s(p)f-W?S`xOV#jKXp4VyyPDx+<UV<}^5N{GoO*0Hf-(nyBb(oq`FNSdPolVsB?8(5`gB(1jDBTS4@imH^M7RjokV-ss6YRVc`%8N|evlOHeC{b;VwxcPgViOx#l~%)LY*yPXlG<$`D`2GBt&uiW4U$&Ut!&VRtb|yTH3eqH4NMhGD{2bcYRsi<mZ_S=)>5X(sjNj>$qBWvCAQYlX_D2JOJo~Twid{?RkLYZYTIQtHf1HX4M9w^L@l6}$y-gNY*n)|uo|{j#Wrfd$r#Er32ln1V`3;Mv@pS&0X1xG7SS@>Y@<_Urov)2n%e{x)LKAhnnI$52CHVWjiT7pS}CMiW=xvMQL+Z6D@z4RnAs{UMN(qaXsb;$CbXosOGFgXl4+?}TDC@r(!@oUOJpgTGBYg1ZJSjxEtIWAjBSlkw6jD|L_rZImd$Hy%~q|IG+5Ha)J8-|mQ!s;6)emqqhlIkkP=E7vsT8UnUuA#R@TgIB&jsTW~9_iwkWZxNTzBbDQTqAt45}xnKX%{QVFKQNocH_WYaWJ8bLIr2y8~om19(jC5<6UMImfPrdAkigc-16GGM`)EvUAzXtuOe)|h2x)>|xUF(x8KO==NqMVOGurqr0VG-_>=ZILMi%t*G;ZA{k1OB!scYL>=J3?ZhP6ii6PD9IR;3n*b2pv_T}Ms2dKFp`a`41u;Nvj~VKtSqW&sJ4n*B8(=QgvC{vsTSFxHB%C{QCP;(+i7C0Wo#y}ZCc4DvbHM5Eu}4_Es1L-TE??L&0|m`F-&T-mfG1{1{zqlmZmkf3sY&PvZ$?Swv<JSBQYwP#TlqHn@|~8hH0%~t4l`P7TC5Lg*2LJwAyW&GPY?<CRPy1Q8bHaiLq>y%W1aA%%q!WqSI4s%5AZ>X3dLQS`^h8lU8M#%`;YJQwnWNkdrDl*2Q2bwl>kUmWb9P1+5ig&|__q+hU_;RhhIxm5nB<6^M<S6@`Hek|hx(sHROJWlI%hDWV2!Ry37p+iHVbC9zakv?;7bmS&AuQz;c~wHcDlMQm20g=WeTY%xN%mKw!q!dWbv5gHR}D@9{Lv2CgfsfLOqsheojTT!IaSkw_{(rDRc4N+<^YDzL%DlA$oLR)ENw3gbNBsH>4n>IvEg@Gp3nQLN`D7I^6%Nm1AB-tj7Gi{AbR#GLcZL)<JX)r7kMiiin22zV^tkXrCHJdi3wX#%M5vv%9q-v5h*lDzB6}Gfm(WclM#iccol_r@<XxQ5(%2qX1j40GeO<A)@+M6;$hSaR0(nerel(PU<+iaOtB-p0gNtL3_NtLpuLs(K^R><0zGgDzoVnmeMiCbeOY;BFROCc$0D`K=%RkVvW0f|kTYA{qQD`l;$R@)|M!ey-+V_O!%wM{77ERxu^#=|X^Y;9!HWfV53n*|$ND%rHNESj3KYDuL4l5IvdTO}r%X^oj`HkC^Y2+dhr2FlwTQyNU6p@oY`XsvA+wX9KFCe%}Ewu0DJ$y*Jp6wJ2MGQ`5QlUQ1t7M5C7W?F(xGc3rn5e-Z%wG^!egKVb8#9Cm|Rw}lQwW&2^G{~rpVvVfXk!+?}u~~}Rw$jzGDWn-v%WEYvSqUa;){9l3%LbI%ky_MDv}VO)QEeq#7{=7KW>K*vHfCt4irRvd)+sY6%&oRbwP;qQ3M`vaNVLlkFgB)aQwdfxR&1?`WNox+Nh1PlRBKfh8jPmev5Lmj+M6kqwjpgxWo(k039T)IVy%N@wU)KDErVp(V{NQ$ShWSMWVYBfMl4%VsI`FFG-@VB#bGU?(P~MfO)X+fRz+e17?#-D#F``u6sD%tls2@nDYlB4ts2p6VUd<wOpT)=(-hSjEwvRGkSjG{)oHZE+bCOUkcn9=meU!kNSif66KS-vf>{hEHnhxELp38RvcgQ+wxxzj%1buE6iYJG3rTG#loo8Dmf3Bz#+a~HlxA8=B8nDLG-gcAjM*gCTWLs=u@pk4Muv>q&1|VM!Vx0Y+BKn-wIo*1Ns0zg$|-EwEk-LA)R{Gi*^?sFkx7avgvd>>i7eD?TNavRZMHVH(kQ0Xn>4A2B-NBtMTIkLOp>f^jaY=*OvKryl|*5!MOA97+f^}5j3u@$qCt~V%4G^>Q!!gIw%Z#>QL@=hlv>nVY(XZV+iEu1SfW(L5=&~@D%n=SwGi4hswt~#89|iHO9Dk<Efr|3wl<AMw%D;-BMQu|vYD|$%GqfevlQD_3T0y}7F$*ora_I1Xlad#qeZc86hVrmDzQ>+u`^5!Xf>@GwX~+yi&e6~R?RK7HqxM=5;C@;NX)9*MB26l+CyqpS~OE+wxzKnV%igAQZ|ZJTNcqvG81Vnq?oj+Y^1G`DVC_Jt*JH&O@Uc!MKfYGNwyI-ping}jfpj4trS}uOrtS0(n%=FDM?Bs*)_Bp(Y0e)A~R{Ul4(sMu|#0XEMU=7N|9w|+CgJr%S94vG+9kzXs}4xK|^a;(o||Bp)3}m8)~hzp(PcWs|MAq4Wim$n?$xNCNTxEs}`CP%Oti^Z7FRe6pAc1lAyBKL8?}xYKCI8RjHVXO&b}OsxexVQL9WM28tC6YNaie3Peg~O__#imNL|96wHj$7EH4nB{in4jjbt-QBk(iV?tF46r_Tb#SD_MMvG!Bl*I}#MWY23K|(eyiELS!Wvwel8fBP9wNq<k#bu?jO))TRwM`^bZDVFFMxdhxqA1xlL@b+7+KD!-W|@%I%-d@fmQ-0*i&`2BRtsq?HLa4$*+phhTBgRWnG0)JmeM9>)f%SFnrj<kq?*KQA{tFhv{uBL#<2>MHd&NW6*3q#87wkYO>GjD8yS>QnV42hTN=wH7{XG^X3a20B+3~G(59Gev1z6dqf9``M!`}LZJSbU4T3htv9OZb!)>u!GE&23jAdrnjfNvrX{MCQQqr<2(Gx|YF=8nw$(m$<Wg<}#GLQ|K2E>F(OCX~%O-Q8~O-dqJ1cNf0TPtjeVhm7_OC=agu^M3mDGEpl7SmM;5Ts^?l%rzGG*d+*CN@N~FewsDVJb3)FhP_wj2ke-0x>gDB(X`DQISR>DJCe`$)rXyLNFr~WP}vL2&Bm)NJt>aLJ^E(FwHU&63LSaGiHh<42c!BjVV@W#I0?FuvRrz%4@N5h&Bzj%r>NzYc{J(2GrXXnpu<?nM$^TQyW;;s3h8yfuX5lOGz+Uwm}uB){RRtD;7#yZDTOn3X^1oTO>l-pw?NnS~gm?4OVE{F;)dlsT9iDX=PxN+h!@NMMgr)F<Qm8G{}&)w5HlNO$tf2$t|=ktg9^6B}|Q^(=4fxZ5m4&)~pLg(`k&+Xk{(68)IpkT1~5CQMFbytz%<o6G<(l2|;W~n`Nw~n#wj-F{PAbTVqz1z?uxU#KPFx3l=7rRx%dWEZ9;krL5GeHptqR(KUw218UY<WJX%8Vk2R+RcjSBv<)*_)V9%<p(qOhn%XsCO-NW<P)%B<Fcr0}v8ps|luWkS8*EV0j4LZJ(hZwN&17QM!dj_oG>XG*4K__SqBWwcF<7fLr6#nkF_~h?Aj>l>QYvFnqSDPKi!`96Ce}ttEriCTwI*oLOEX&{*t0Ye$iqz21csGh%}TbW&8f9DqR?0cn_6bEOtNW7meH`5wKWSvG{(wSiETn<W-8k=ScGY|8nLReQB05;TN`UzZLnIh+Lmces;#9E!m`Fuv1Hjcl(wz26-xv%#-^EA(-xX2f|Zq_lvdj$YR!sfZIMD`7F89nM73nl)hujVZK;t-jH=i+R>Ng7LYS6Nt8Hl(r6kza!c=V83L34JH7$u{v89!@qO{3vRul;}qRj;g%rsb*ke1Ag65A9S)v_wpWo#syLJhSwR)$c@+Ek`(m72C=FtoH}S(902m6FVaBGfBQV%El*iL*qSim;j?X$e+rwh=a_rj-n}QMIUsGiJ4H#MLkg+hWwqD2i)JO|=^nSV<CW5}45<0T5djwoGKSmc>bGG)72DCSw$qBFTi?Gg&l9!VIz~YzEt7ZDplWQZ**Vie@uP#k5)_np<09%55YmYb+S3){UcM8&qnOR+g-g&19MsD4SaplNQOe79&<nl+#peNTQ2uwxbqhrkIpXv4)J&Yz8EVq>Wh#ESaQ`q>^PVTEf{tn_97LVM=I-nS`~Cvo@1yDrPEDWg0C8DOg&GX0f6mtwmH(w6!$@RBWu-Wr9jI8%+&HRVs^Uu}D#<#HNh0tWd;ASd~&5h%#sjBVt-xNG*(2MnhSs(M71#8VIXJf{RjWB$75$YiP1Tjarb^WUaBYGFwTu(6*#uY|=p4P-L;SwQNLfSlbe9vr)BdD`v%P%BB^HZIf2Tu@$UhqK#J3Az8L7HrjxtGPccI8x&h?ZB$y?D_FEv1shfwS*uf0O4w?^Hmy=<)EiV*F>PYT)EP7xmfI9tTEv>#HWXV*MYhmeY+EWUNwuw*qhm-=)q=J)8AhfnHr0g;C{r4#O|h$1#V}J6Q)K|G+igtRwvcLUQzmLPSfbHmZKD;m6j6#}R$;4b%&oR!g&Is&Gf|i+u}zGl3N~h@#W5^a)lHjf*p(Po#z+;iwQ6i)suI+e+ALI7h}oK|i4#$bgF{e_VJI0P4UHrbV`8LDqQ=@wWRloTjGIXn7K<82G9-w$(XAE)tx>eakjM<eM2WExA!b!T%@vucHiC>A3nq#r#Ty#I8qtzi!x}Uc11Tm+vKtAlwQZV|6cPmtmekm_Vm64`vX<2&TFf@ev9hpMVOh4+#TA7$V5~N(*sP-p*xOd4SgM0-Vxnf-M%K23Xt4xFk|K*>iZ-H%(WKN-F`-0QiqV0nrlK*Z(xtYPYet$QHI&5~(?+D)DIqN;X=5`QB2j3pVobA1GB(j#Ac{0hGF29WA*gDSL~8|X)w2{68jY+}V%D*?%33zY*us*Ch5}~E8d}*CYDrpVP|C$%qDI1-D>kO1D{94Ht+7BUwko#9t+J@vn=2ZzTWq5%3|1J_Y6{p^)tRZbWelt}Q!=qzY};xLOjB(@Dz;Lsh^?z)Hk2D66iq6q*4V}>i)9fpwGk1kMm4qtVoNoOEf|wTS+gvf0W&HpOC_vU(rg;B8ws`nsMgU|OHx|H17u-{)s05eO(qp;mbGgZHf6RbHrN|bn?y?5rAof{2`Oxg-AI*osca~&)eh7QArQ=oQr42HZ7Na!%urTIl-70vIjq4_xOe~`|Nj6Ocvan)srK)?iUQaG2dy6LA9{VekGH=2<F|M`)mv|!cilSQLHA&9UB}dHd)_7U&#!rt?rjEysZCa^p8LFCcfHrS^1j%8_dD+%>*F;(`+-0Kq3ARK02>$p000F503IMRP;b6kHtScrd5>$l$zI;>^UbXF=e}(Cby~I$J@vcqr=I$=c1P7UcXy9^X_(&boHVw!?t6EqtF3L3wz_Jik9+BXF9Yhqb~&}{wZol&r4ByzxwV<h*U$jjcK`q@){z2()|5W8U|ELQtpEiIYiMe%Xh=ywD_Q^olt=&y7uE$8Kmcjz00W><0lVvg^ber#U><^d<-n=|KmY&%KmY&$PypzCZkW@y3KReUstSs`SOS5ffG7)QMN)tT1r!2+C;$KebuXYD0)PMj0003H000000000U*cG4vG$4Ql0H9KU08jv`0)PRbpa2vA2`B{s001bU8UO$Q00003KmZZ|002+`00000A3y~@fB+f*4O49)^bbC@8(;ubN&`&*kN{WL(ux7l0)l|^Z8fj1rzKXIw%RPrikiR*02)cA%LWR~hzg)kqFQ9yzyKy;HqxX4KvA{@1$qD)bTvUh0rBGdy?d|#1EZiCA2uT;nXPP7LQ2h%TV|D(%-cXE^bG)^K&9F2+-oY$ngAFn5{8z|Ya7-I?ATyvsbB#>1yQwOwqV8qG^+qMj3{UT7=S1!1rz|GC0g5HQig+8*#M-QH33RPW~rb60i;z$m;*{A2!TKV00001Km>&gV?`7cpalUy1pz<`000001rz`Z1poj51!ll&QCKrn*^*mk#-u1ILrf?(11Kw2&1F_&00KgRKqvqO00jU500000003KAq5?n#qXJX`pfn1yYAZCbpeTqG8U~GwPynG2NQf#4RYH{_fkJ=*0G5<k05T{50062e2?_uKYz9b*5>sndYgMoTrABNBLV*e>1tb6f00p*&lx?)DTR;E<KmZB~qibnE4Q*>$0c^=w1e!^rg$YwY5@?czCZse0CXqElsM>%8o~bBN3P@<sO-Usb)P|Tw3YwHenw0d^G-M=@y-udY6-hsOnS#PpMPZs)jA;s@qeies08kf_6_XL3Z`2Jk%F5Mbku9j&QB`ffnv79Jjr?r9wU5nWqGqYS_IRUhe_2>zK5JiP^Cm|xZx-UZS2gjO%HYV}ZNWkc43tC^#UpPkb7D=gT`jqd0)|OZ833sQXFpRWPR*C&w@vZ&%uVsqWXUA5_&<vC4sTUcHD9c(USOf*!X9QxCSag>@&;f9U>wL5h94v>`y1Jt+dZ-2Y^>5Lyzao;oU6`5y4$AKqikd9xq#b96Iy_>0V2jZ+T4LAvP16bySXN@d$<*BouHkgF(YQC*+8wmj)rYi#%4$(42)5RG^(PuEexX36)@N_YAV!QMWV%6+gRG5)>P9|1sRpKF{rGp+KgmPjM^<4%_7z!){QZZ2%^PAY#P|KYz-u7DG@QW*$m4vibXR`jTB21Y*vulPyvHhY}%6(HnzlVs|erkU4dki7{=JzHqxj{F=@3$lr)vA3fl_ItSOa>t)*;9Y+DjG6>V0{wo4U8*)vl^GD=9J6e%?;>enrUNeNuxO+^$|G+T1zYBtr1WRa9&jbKjh1}HRb2j1es3k6bz7=vmmnTo8GPcDguD;T0+$u%ag<8ZNJqiQz(I7Z3@p%n#+(W7X_HE4}%<6Pal>h)h&N)kSG*%?zpHZ&$AtU<NT%^Mi1G+HAjW-LT)L{bHeRy9esGEixoT6}JK*(sG;H8(p(qS)0M(OD`rM%xi%ZKDLy5>2$0+_wuGR9JvYlJzBXAXY{ZKw(hwNs*|CK^dcMWP+1Gmc(rq!ZxawwY05`v_xq(s3eFhV_M2RHFEzJ)zXa<BWToOv}ldCF}Bf6wM81l$U+cu)dhj4>SFDS->f+gIhB4I<xXP2SriY63$vuG%z<y}>Mdj9xKS0~p7d|5TO}JBx7OV>P?3$VH#N>{%Wg%ZXxRMQo9kTBt8e%BRp!Yhv94}GjYU4L+R+A0qKihi^~p?_p+sVV_ua|ykn=i{1ws-P9$6byx92GQ#UEi`V_JJ9w43bbApq1OfU*#PcY-zt71Wg^gg<=H;GcW!yoZeE8deP{!;Emx<k;D2vr|^0ip(C%`)k>6&bq9{sbar4=8GHM(tE1vDjLlMmQZ4e6;z7>l6*)`@`Q)x0X^CPYalye8<;5tDq(3}clnbOskW*xf+B~$SWH4JkO$?|F@)tP09Tv4l1eKigP*QLSfEWp2N^N4NwZ{VnWQ5tHt4~W8$7dYpI^QWn0W$28|~6m=>U;surcgkXK~;Q_ex7?L-R+mPg+;E+U$%;4tr~~IS4{cwn()CW+Nv(9<wGI1c6bLcsl)L`i5|Bgy|&R=MPfNZ)jhZaXGs?x+D&;0AnIj%`KU2F|d)SWU@+ZLbg*@qgoWLgJlx1JX<`8(oqs*HY%)uC<8T?9&NRD6e3ugG*c4$?_SoHR5djUiX%yzG)?uoUTdjM8KY`IvM5TUL_}bt5^5;YOpMX3gIAx<|1SITfvhBz2<;$aok|$V6eVKHzyU~NYDtVdfkcZSC^L1*=Z9E*#O^7J<xL`WB;+xyC~lw2k~(`k=0%8-d4Zk0Tqif}AMf*-q%XFHXVgdxtqJsjzb{@nFn1mG3+;v=eC2Y7^VGwcOo5Nf_Nx$#7DfUf#y}KHzH!hd_A;o=B|PN(tM9HT#fwI$fU*zgN&feyaQSn$gVr0(Gy0u?3hO84ACNdn!a%wHVs~C-kP#$4-puy6U%7<VLs9Aw)=n6#Uv|vS@wy&y6g8r;BFk(<QG*ar(GyWJjZ|o*B;%0lWw;vyVS%e>%Z7RW=$($X3}UQUvJU4o*lG$&GD3jBLdt5zwUlL|j8jlll^BMZB$!q8qkUf$y|SmbX(_jsdjZgXS-ngY!do*a{#ZH{gpF=>%_M0;un|~@R*dEpR59sF%59G(|53KyN>EE1L{+GwvQ<V&n`Ac4Yhv1#(3=vrY_=N<6{(d}Xxfb$Hi|YhMIvoxl9ttsZE7MY(X>X^qBf#{%36bCYZ?;_(gli2uwpe!GHV*7$*dS4#6DX*ft*?f)O~Xd$b%JSn5@)!I&5Bcp+VA{Z5q^DVk$O^L0K|wjTVz+rfg$I#?(?p5hg5}G+3aqAwi-fiqUOFGS7E=tC5hXg0xuFm@^72A<ogx_`3INsiP54MM+*@RLELcX;o!FtO;2Pi`if00IViHU><py>HAB*b2!2R^hvFdD+xv-NUBMDw2*b><-CCM#-kOnO|>@4!Zx>?nks-PAkl+-T&)$h#<^VCHHyYW(JS3skp*bfV-+cgM3aLY!r-tz-eFP>r4L^6nm+f>SM%#zzjSS*MPe#8(W6t>avPhSz^+!3x|p77PPo9t7gF2gf#1FPhMnkJ5lhVG5S|$bqJkiz{^bl2U+!m)(oGnMf|)j!Qd*~fUOcgyu#q+zjg?C#*((~Xk@el$=A#%BV<jJ6zrUY7^G4S;-(^XxeOBxvSSr5#>~EK>z`=iRzqIg8wE1ibw8n-+MPSH9kwFlu^~0+_WAF2DEF#Gb0fP;s2}FR-+A=X#XP4&yEu@%cHVY57cl(zo2Uhfi@&WTT-+OrW1raxFo!YXvTg@aY>P~jJH~{QWJ<u|B%03;yu&IQ!dqcq>vI2)$?NT3J-b<pvGrWn~4bb?>z+{2u2bow_5GB^%_3O%ONb?4@TC`1)*;%i#PRiO%pjE6^#Xog+vnJYUsv}0pWTP8Nl3wmsN{z8<X<KcpWK39^(j~DplS?TPVp+B=G`5hIqJV@dN&EE;JSeAGj$~3&cI%_i(UTYlY&(Cx&u{ML9wZdn>x7>kz3nIbkT}g`QH)d0urTP<7$GsF8)dbl8vFCS(U<+zt8;8t&vxvRU)~+KhK%#)&)$98*aZ;JxrZ-YZO-xAn$ti&B+Py}IH%5-bT`{BNb9l=VqCPtTbaOyX4~tq#geA|``ZpA6+`L*G7J)Z#T~SE&;wBt6j-rg21Lb`Mkqm21>~Up4`}Na3PC}*zQ4IPNu}l#uheKz?%eiYyWc6M(EXno{cHp1%(m;h?DWePVoUYLV7Z;oFxt)f(C)(!N1h2Lp^3&<KHcwgS*>Zt6WqRJlZ=o=fExKL5eOKPMF3bukOSH0-uGT{KYXX(ZbCu(k!P}sdj01O<pl&0r8V5WF6Vz5898_GLZQU`z>#DOcdYTz7@jCe+KIx3p0Z4T9tQ}R;OIhe2msa}uRh!7q>@g~Cs~pwH$%5DxzN+x!?&iu-89KB3Jswj=5yO2b@tY}nWas%j9>vdL%Vy~Yce=J{lgJBs@-liY3x6}+t+1_4(+ULuWUJ<Z(6_Zp2w-CR!IDE1-!&{y&<&^@eIS=xSN_8;!s8AcJu6z<=!sl!-5>m96^=rR%EO<Z|4;SRNm0n`w0wX%=5?!5D)4EfK%fgy)WE2nn)zz(o0p#@xw24hsH~q8)s8Pm81t4@_W!5W8~tvm_zdk*g258&z`#Mog|mJp0kF!h8hJ+#+u0ssA+c(?<^z3?KOUA?c_vB;1J&2{plfj`Fv)Hg@m+cx904}o`g+*o&RV<i`46IE?eq1t{l8#hs$=gXJ%uCAL~qpq?g@A;g7A(aNZ}5S<lquHqaBVS<hEVAyAY0z^VD6b_H#lQDa+PN+FoBVFiRl1%gP41Nh=@?q#7OGAJ)v@2_+zN7R`;0Bk0B^E2VOqp%Hc?3p&^@V5f@ncJ84a!Dr`iLnSqsOHA#$ukzD%avT!vUl%#25g&3DU``&meixq&#yPDBhJp0+iLpDwyXxqHiK!kO`84EVP4=A`jaYo<eX$d_=LW&1sIHAffBGpmJICN-L<zl(VO>oH{~(m3#oeBOVzcET;!<<CSU^)0xtFF$e!)@whVSV4Awc#l66oVq>{+OC?FxQNy=(u2GSQOXKm_Atns;Pi&!S_-(C4rv+g)mv-fJrRk3U`V=ZB2vlQ7DvP)L5iY$|dEyg_NK+6AFD+%ZCwvLBZ!tUm!K3?s~Xe=usJ1Lt(I-C~NwX;7q#Nm-Hb_GyHsKl1ojMT;givv>f)I_;MQ`(qT%F<;GLDA$q(Nyv}Z0ly-GMLH(uamvnqK)-Ma*b>`+hb9UNu1*5tCpaGySmtmYu@RxSk!7}XSO=pvjsJbP+CmQQMFs*w`GO2?GMaH@3>!DwvDHE8(Rdn6<8XXwHr~fLl)XBNsX*+psiMtv}!C-u|;YPwy|Ss)E2=NMXN^ID`RMj8$qp%R?%YG!L3c4l=ZWjtOg=6b*h1>?eTYHJgfx^-nvBJbTS0<QXW9a1X#$@Wqj@Dym*^emOWY)W}_5V>E3r+kgPq9nwh*}+Ss;@qWIu!%w#s6xRZ9NvP`1p*#nFwB_1*o6$$TbYx?Xv^(#26ELb8(SswlCz9IEw0lj3b4`l}llt-L8_`uzA1|lTlB1j|v<`Cy=B+JY4*RO~k$4nU_#gLx{3k4#`OjgBdD9sTxEinZZfm0=d5aA@13R$ip%&0@zJ*89aUi*<RY8LyFyG6IQ?)yuyR@DO9TS9wMyK7X~1+<G|t7Nto)wad9Hlu4%s>UdcMYL^HQLU{Nv9+;^O%#MskzfF!Bt{v_)^pytRT0h2j8hp*QW{GPL6R&KU-@g+S;O-gHnP2HX7vrtlaK|KrKL!sBFM2|wW)&Cg>1^8%4hOA5m96fLsK1;sxq{tp;<((<&wo7b9?7`xA9zv$_bs<4PI}axXx}2BxpCBC`uqrM#hV5UT=H0N{nEn*Vjb&+nTOi(8^+2rXh<Fkf9YtjD?L9NSb}_|Ha=9>b6l9F;O2{BDz`vr<!QcWzP3p9&#*yJB5Ng=8c0s_e&8<7^GyBB26)1lp-u7W>G~S^QJOA*se-%s=0HbX_G&D_p5w9_T~sNQBjRva?y%5jcHAbZHr*1&b7_B>g;W_R<Ue`i8W%j#*MZuRARO?n-OB$L2aX2EwpX1ReV<SZ#LMrD@CZS6^gM*Xx23mqeZB+RgH~gqNZxmW@A{YHHfXEts7XX+9OykV`9u>R?SQlX4J+CVwJqy)dtn0RT{8VTNRCs8c4>CsM|)>iqvCP(W17C35#GT+eX2)Myp2E6>Mu1nzowArp0X|WH#81ipHuo&|=TswXJm6D;j<6s^*Q0MPf-p#*GwQx>1d>WMY~brZ$Eb&fr_>xT6<3jYVx3i&_-Xi)xHowyE-V&5A2+gHvh^ERg$mmD^v&-+kFJCMcqeYGtuw8ZaS<+LDwaS%OA<Tw+;eqt21O_fa%})NE>v-#zSCz1O2gkMYLdYUQ;v6p>aoCw0mZn6@-0cIl>SR8gYTn;DjhDg-PMxw?gNzWb^&#H>f|__uqOY@vk7J>4m`gI6ucWfL_le|vNi#1dF6#zxdo#Dc~Gio}@4*pomIK*btoyT11%g2Ks^xyVr^s~V{yvm}KE#Mwzg(Wu3wtW`5;v<BHK0$GhFjg3^93Nj`(W`z`L5+fv-WC@7UWbWxAYQ`~EnSu-r5Z0?0VugstO^7Q^62T^_O|7Fv87PBdZEYcJTWvN!tp(bRV`><zZCcP`s?mvKBH2iR6E!NeX-QgHYOF?!YZKmMl47eBHAI?ONoEEq1c=)xMf18NMhLcs8jY(VtwoKf#iWW0d%80zH@mTOb5I)8Vu;0KSj9G!%)$mys7TP6N{G-ZvXeGx1j5RivrQo~jJvonf}}t}v5}HYuxQ$ere+GpVm2&-v>xsnWph_!;_0HqQIZVIvs)A_`PQzej4)}GU<|TE+K9e5P-4XfqgdFYs*R0oRyL&AqS(=u8Y(unjkRW(Ol2uH%*28tW-y3|G^E-y6Eua4grQ(fK|*PyNGfE83u|bL0kbt2)-9rp1-8YiWo?a$wH2a^Y+}S>#kCc+LTI&(tZj=Cg0Yauqck!q6Im=YX=Z97#Y84FnV7cG6^cp?kkN^xV+jGVS~O)eRBB2KAtY*TZBQabl&MIX42-l%Rw<^@B#SI!lFBh9EHOmUtc{}0q_GIL3~ER<u^2J3YK;>cShkGVMxv6EDwL*@BM8VFS|ymHHm$K(R#bojRT$XSBt??YVhXDU+9Om}G?7VS*wu?9z+}oyQ#6$_qfxPv(W5g6P?$j(L{eDUL?Eb&D6=avi)L8T1~pqHCfTb?R@m4!iYc0qv@)cnjIm<`P*|d>G-M(oLrF&1f`rmSC|f0w3t=<_+Lo$_qJk)jg3Kdng|k{~ZHr{ljiY4HlomFV7LAx~WDP)An6_55Qc%Q8S}PG+3WyY=NhVOl1yNfX))h9%7L>J(i)>OtVA5K}Vv80iNHr2_HX&-L*#7$VysX!JxJa-@3NIy#A3h&+3A6ownz4Sf$cClcBQQ69re^$Eg$B3Jxa@k&hKc8sOzSHnD^y8JLY9e=P|>2T8e<Bvi4>%eWg4Z4B~Nk7oKhu1Sr>NeV`BplZ*skMyhV3Yt{b~9xs;JHN@;J4ro>QQblc+G*(9keY!K$%V&3lKxe&^Ea+6G~tfJP^*%DU$?{xd`UMYo~uvc}RoYG0Cl$ySCwXZeC#m(A8&_(6BB4~v%Mp(+d-LbVBRFc)U89-AtZM@@!Y7MoD$e7D{%<jK>>F%zK(PM0ApiL?*RYkOFEgG4kL|H_l%PS=;nKq!LGBa#!YbZ)>WYlbGBPoqBaxG9zOCXglwR+(hPvz5+B8jY}q#2Yi$GXo?96%K+VC|WZyo8dtSqbx-^|RkRe)tg6SazsB$)7L8!G3s)CLnzX0}S~<qM^k@SQpJB4$5-zz71y*D6%6IMhZxy1Y+AIwl;Pp)Yp3a^e3mIrl*^Z%l@~FuFofE>yY#f_6AQRD-eqcT*D9Rzn{YFe*MddWp4emwtF=?6hQkDM2r|CB1U-A=gj_ku5*14NQSMXY|c`am#rq#6GPCMpMBm(iIjkf43N||sMoUPbP3&b)R5U`wwqoEfNis7Mj)b*N7fjf@{2F)I|-#M9kkMwL{m9nu>}PZ3S<tpLkt06($F>T+mQ@qGa>F4P9+fb8p#wzivteN{Ck_@e8rB-&hF=Vq=K7Dnn^arjAq8RWX1w4v?&x)akxgLf&a9VG-jWi$@??G))(8Ro7n&xNctYFwdUX!xUXqrJBf%u$5|8#{&Ltu23BCnM#ODJtXpiBlSM^JMQs+a7}hM!O{Vqp>+<$x%ys^{zVFjSrVW(a1Xu#XQ}Pa&gkRL6@!E)*mz{TM#`>PnMNc+LsEC5o1!kdr_QA%sQr~cQb`J-U1Y$55cZK<s%%w-S^Y!4}%q#K}-vE^;+eId^vTdwuBAXiCgS_ATyT2M8EbyYaU%a7-Purfa+x_i)N_G0O7)BOx@%?TiskN-O(Vk?d<_}%(y`X(bC1DSCKfSw>rB_aroc82+wnJ0mNOx!X?zBceyOdFJ#Qt9fTTXop&fFt1kUoe)p)+<b&YaEeyVdRa+J=62pKb$AL2+{14N2Y~ok?@&z2l=J@i}fm+I02b'
    b'&nfq7H(QEzf>}l=Bv=Heabmhkr#-3E9x7xCFa#4=Rz0I{i|VJ`H@#Oot}Q)r=}sAHe|ac;O*ic-WT~WKE;l+(Tz7U(?=@FX)w4WJS#2ndV%V{^lWHK?*rJV9gI2{Q7L6E*LJAR1va_7YnW<ZH1f2g8Lzw_N#=#c$ZqShPBFHg8N|l{$)*Ds=n`$&l*<#wHEk&&xTN_&uwl+0UsK%o*n=x9gm5Z_E?wCC8w_5ov@JlTZUgM#PnbPPL1tnyaC1jFRL*=4yhV_PXLs)r(6t-eiF(eZh8F6pTvU?tZgOSq_6%1M-J|JAOgENOT=FE6^zkSbk0?#C(Dx)5|xNNt8V9iBNS}H^SWU-487&WwLw9QsE2HRqlu-4mPue*llRoQHjwF_afv{u^)*|n@G`KodA0(sUG$O{Qs6j&@-<`7jFz4Na>zwf<Q>9QLX88q%U=Dabjs4cO!)}pnIn^wZLHc+P8nOic3P-<+-GK`|O&C_gkwF*4)<$lA}k8Qe1pOYELQ(&!|WeRPID>jieguR#MS*UwcvZ|}IX0>Gopq2{5b(?4PZRN7rY)fiWVr<yjjg6F}65BnD=|;=A&n9mssRBl^L`kC7O{`Wm7?V+38BJR#3fNg<vJBNhTG6esw$w$nuuEvB#I}UCs@kHPD8*t%%Er>ltP(cVD5k7s6}C$X*;rP|6fIU1*rsJRrdC#L)M^b)S&2y@sMVR2roy(YO{#q6I&<SoDCgLsMrF1vPHHv^A`1jjbtfi5b)hS22I^0LhVgeZNNPEm9quB6fWSgK-f6(=I7jm(fTTePvSTG+ePk%TWkLdqLMXu}y<o8KA%Yl>GYuEDTEkinmKYRc1QdXnq1TS$m77siJ)K9s@!-3i+X;N`l&wXyglMaHJ&Ie`HU({8x_d8cYFjKawu;HLZLwPx(#*fD^<GpgX%bCZh|JMo$rK>4fW(oAe)G@vf9t*5%nB-~A}7l%Q`T+>>#13h7myZ4A`s(&{o{?;(s+pL4(vqG=_R3$^WClS&>koNq>NQRzMX;I<J@EY)3hoR{e9T&@w`KR`R{j$w_d}<#94w)n`rDp$cSqy0I`UP1t6=+N@bE%6i`vhaW8lIw^4!LH`Zf}CbZLR=J4R09L$DRbE+4P(8qo4(aqE!`1f-Heb$T}qf}bH_SY`?-hsn*B#C5Jp0{>`av!stXpWciV-<3p2{*eiCy^v#BLPSuxx^~C1@(SWwYhDr`V82$qM|fVg}<wAUmtyb_Sff{Lq@MQw>-Aoqh#i<ilbMtHC9rGzr5XM-b~8a#Wvcqv5Hcp!J#UItZk~zO<PJ?wKgfXP+ss{+a?Pbs}-YdGPM;OQE1x6*p*oeZFh9+sZa}PddXB#nAYts*cLrXrOw*gMWo8aNWBm1;x@`3?(Y(+pXSSimO21*kUg1$feB;=DJSH=c7{UBc(+E4gshfrTGlaC3T)EKH55@)$kaq*Mj*5)qa@ERrEAzdar8KZAa$|{`#yN@97EP^vjBR+<+4q|JxW)dlh6<@Z>roK@gPADXzmkSV0?S}?`ZwXVdN4*A27_eMI_F9yQb*JX~1?YEYGRv8{sY_5lK9M4WIyWK}jT)Av~QzLMV0`hne?#%RcCQhSP~tK1fN!C$AAXCg%C>7JEH}Hy%dYg1LR;z~P_nn)J8HY_TBuF+|D#W^V$9KOdQO=90(<<eGNFdUJB(DI~Y$u}-t*7~mt#EpMA-0jBN_R!Py<nwO~U#KYv_CyLK_HsGI$1Gdmp&f~5n_}C_C*}vKmKxOOLBcvb>IV(zB#FIW|VktKpE^gF*eD!)stfgMN+mp9&*QBEUl0a-U)Anv!hq{pJc(*;5Njk#T7D$t`zsu*FB$5Jw0a(Rm6`4k5Y+m+r?Y~>^+rgTEGG6@R8KYRAE=lgR5=`Vxr&BXbN9~-XkXQnJWd(c2$|zU}SrAfHw+Uk;BM}H|EQ9M}3`GQps>5#MSLS2)nK(R8xlRq|qQ(pyER}`x2lwkaCa})?B=O&z%+o;Q=?Ivavd%{+CKz*)0ay}0m`xvh-1QTM$4TL3`OZ!C>{1AP_r37v4IXaiB<mr3ci1^a&@i-?zjJ^lZyP$4-M%HZ5-{L}i6eM$cFT0uAAWek9AWA0r~UVy+P?GwU?`+KVC^mk83iN_#OwEEH}#o2=d`9$jmrvsu2s#p>RjU;b|z-OoF0eU^RD@K%CkR7)<~fW{%%$aB%DAYP!F8RW6bC~EeoM3P~>OtcE7w`XI)=hXbEX{!uv~dT9>2^_IaM(w<p_i@dWV9w;pvY|DAS75LqCyNfsGRir8Ad*Ed?vk2iRCZe%XsHpdv>ZWofIj1JpMft)N*7%C{OX>60`xeEkS`LN=|M$eAbH~QD@_0kdYsa)kmO--s;DV}FHEq%DY+{0NRf{8|IerGW2Gan~+Zb~YnX@0rd!V4nFKQdMd?K=FwvwbJ*<B~Piayf_2PIq^h$v1RQmxi$CQ*5{heCKv>GUgxl9Qm9zJSiZF*UcIE{_uG7$A`5O6|H2<gaT9sOea2i%oKC)J-s2;D0?_LFc>1jEF@HdqcN#FZPCIC+acY!R+?)ilxZSf@x$kjuew9!F`%1St}f51_LT9)`Nz(-6rIBL?r8wI;W?FO<k$<}wr7R*<~SFuhciX$RAMMBSOHiSZ9^5d?#gWGr*P;gnM2wbPn^-b?n2L<10nC*fp|mWECE6vxbm_2w4bkX?vHhMdi;o+*w41oG4o=%y|}zUIAV}l4ju25-`9s(#|%_k^O$@%9^C%kKmL0T@V@?2KU)4RajgCP!INKq<<MrGx9eg1<>xt<t+|;NeZ9|G7<<5GZWlEcao|XP_mk(L?Xsv*wKgRxro-oZ)a|VN)cf9goyOAKLoq+r{`}zIUdcQ#<;;c%BNf(_m4&pG`a>7F_J=U=Lgp0bjFBB|k;RSn?ufx{mGTh~&f}9k;&yKGSJY_Jtg6pM2d*`pxJ+_87>CDfl+trFJl}2Y#1A3TS^|Mi8x~0YM(!Tp^A1E_FT|{-Tv4BSVw<Qmbuspz^Rh<~Nn%DBJN~%-aGt?!(Zz%M%a`@0HG|%6@N$)l6E_sAZlAUf>+doa{l-Rwg*B(ZNb@tc&Pb=3=0N-~l6@HfSpu-%w6B?uIey_YD^haYYgPueWmn_T=n%|+vSW$?AY=$lWK-UuJ-B4C<^^VS3<Sam3XBA*dYOfYZ8eeGBvY+93J5cj9OM?cY%W{Po3dg+#$|-MMN|=OOvqalz1F!33KX?1F6`}1Lo8EelUB@?iqx9}X|&j-8Cc3X=SsudXOKR7*_pmg?4@HBj8kl}LPh1<Ne!mV+BRz`CNyd+fkulo6xtZ5tZP`c?&YG^DjPD?h^$Z{wUwDgMYTq(%+a;2i8EtNWY#U3YLiBrCTT4hD6>$=)J&rk%~_d6GK#>hsMTml6}2%~%9V|3G@9BnRA8|PV5}A>D0{7?7Xgj5NdY;m7<W(NXl=iJ@TM*H`Jk%7KrN(HLz+K*vjP*n*p;5^GII|QM1l%JW?e(ciKrD9i^;XHdgG``%vLf7wls$$*8;LE<MxI;cA7<l5lImgpCWSg+BEmSyUF4O-R3V$xJ48+0WT@2U}Znm(N9Q{H>@!vPnV9jlfQp`;S>dd6cyVmti*D*hT92<EPm^8{`R*@u$lv8qiEXuE^8Orc57w^qP_RGrrQ{-{ngC{p6`#1uaeBhGKgZ(TE^PTowoY8-#hcrEu&crU+VidO8zS4t@-pyuvJk+Ph<Sas=F%?B~SIb$M^jA##0}1TCEa{`P|yGc<$RqvRKw5V`!sbl(7_<GMgh!VvA9t#lAJzW>IWfi!!wqrgJyzuF|uJAb*SrDvSvjAfO@x5(1ElCU20gVRyDvYVEO1$}0-mnv6?o+hVu#=U#1SjaVtOQ6`P{4SC;w`|q`=W97EgV<^R9t7t~Wn3HO3TTQ95MpkV=reRpgX4;IfAuA-zBn}W(m%UDK$!!9C+}ant%516YHriIp`ojIf0d*^%aVmfdBo+h|kk*ij#ZT{BrHvJWOeq>RHG@&GV%jTL#colyj8Ujav9%i5)rk}}v{khQVAWBLZ2jCanwv7U45MvZR>@;2v03w2&VfqIQ&!rWOKqZCB{l-sRc!>?*xK5oV$rHKSlY#iv~7!P1Y20FR+A>sQ5eOuF|kx?EgKaZVr8^r31W~E!J}+NRyMXi_fczNjjA;j8)`~RMzmVn2HP72kfT`1BwJ9CS*fyZD`b_jg??mC&6`^VQW`XCC1TkN8Y@I?h}&4Utfd$=U=68TQmbHW*x9l+sM~86*tKk0fU429#74<!HmXW3Y-%yFwl$)$q%9b+R8h7q8l!6%)fezzebc);n@gLZ$0v7XMFa0_NJL>4K?HeH+BOA9iN4}yELerzxCM|Cj-gK4Lmv<C^MjADhuhuC57hP@O#9oAe&>Go$pl74i_9qz0Rf9GDQz(<Q+@7Qti-XAATfj%Kv+&mdiY)0m4#u5W(FVDgvt4nFj%BANeaaw6l$V0g=1L$_ivrS6ow1)`Fgr78y51qQ#{=bWoiu?RF#lfD;=_P1;K!_PC%&%=UNqc;LsKU_4i(nw#vdv=vxU;L>3)vo&<=o3|!p}8n24x(QKA0PVKo#sy0j%QLJrZ)p<}*P|kMSsl%iovJxthWLTn+Rb@(cFO!(avO)%XH}W5rd|AFltWwt1mvOg1yyMF^k<r!^DJ?^+>OS{G(3CZ@O@qDf%Y0)h8W{<Kl+Wt(YVz6h<kLfhD5DI(JmgVDmCVB;i6sh(UC!O^y7;b!{<m(}6hPOkF$!)>6y>mQF>}^Hxq<TUo!f5+#gd2da|!|}V8A4=pT7F{b?}MTtG{!vl2E+nh5PS&Z83u^i8Q9Al-6u5l7mEoL9A#=5@|E)xZ78n?IDmTpv^LqV=~%^umWnui3$mlTlw5nRBa}s7|cZy#SGC9S~OHql2R%yB^wl$WMYLPghNRfvSNgZn>4ZuNwF6<D88-yYi~+@Y~$v}X%Qz@XB(XHt=$RSayeBXimJd{Z{L(L7nad?dA+l#kIy@v%R2@LprS@87&0Ovs*HjNB0-Fuc+mH8O3Xt|;_mmD@|CS7_BzCB%|gXCjcB$sn4;P&YN*zjY|>Y|aVUb8VG^`$i&vJerK3zqySfy|J8PFn);6qI+Z#r)Mxr9v3XP)CvrVjO$g?DDYNlAE$!y6ntx;CdV^I|rEN!$}j8>uusw+l~iqQ!rtcKB~)KP?>qNe%Ry>~8FEsC}+h_qCeG|HoMn`pHgV`65uDkB;UXvW$ol#6U^SdB);zb;rTSv0<POc<#N`?^IK){=>dStyDzl74R3h)8~RG)5+DRS}K1)~n60BNc9LRp#8r#*)~o#kEDK*wGtC+Mvo>OA9FyC@U$uyJMS%+xPdYcxr;!+X00jvO!WL=g4^|=<A57y_hTWv%B`#+w-u7$!OY&ua(yGocm)P2Cb>GN^C1JgacGtMl4W_jiScZD#bD_kcLSX*sYalY9G|iw@pmgtktnaQAf|8Jj0;grDF<d3d2(eo!ez&DuSeFilQxxYKWxDZ3aP0MH(p4w#E>s)`;5}#8}v?8&Rnlv__h0jU}<MSkbCwqR~c4B9hpWqeW4*h}eq7ih?Xgs>;Dz6e+T^RupQ+Ojy>&jbmEoxxRNDE0#Akqiu3FE&O&8<<oy%sMal1R*Y8vT(-uj)`+6D{;q^TkyL7mDkQ5L6-8o<S}jG20`-*keBsIJRCktP2r(cEDJBB9-|xL@Hqus$Xo$g?Sw?EuRvL<JEYxYMYDp!KV##AB#A_5*C=?=1v{8##VMz?Fnwu+X8K|cDZ+-4>l+?>8YZPsZTYsyYRRbuXvn@u}!L(6rv`V8=49aA&mQt~#sS|CG#8DcyEe6O|)Gd)srAuYBD;rvkYelFr6}OvfmbEi01v0B(r4no_X4OVkOJYGoZCfPUYed>qwgPODwp47|vl^(|M#j`ZlEX@hF>Q@WGOZSZ){2d_5=PP(wI!Iy+f-GeBNY{*#-PbGwwO_5O2uT<rqvr*X4Z<^R9jXxjblv;HrY0VVphp3EiGwQ%57*?&02(;DHbJ$pslMbD{LvKD`<kUA)+m|BBN3iR!wNpsHn+m$wF$4ipI26qeWP@vIenYht9RivRfM1sM`hR<!y{jmceYM#Vu)5H7%7YtYKRU##1_dyopdXv9*o1_jcOGApcd$Dx+;BsEV<%L|a8hBDPCtwnepUkFry=+iN9)D(5M8XIyJ+(f&HyK69I(>9((J(V1IQZKW$}OKfXrcPnD87&WkKBvNXbp6-K4vA^EG*Y&;gTk5X_H+6Ea-CT-{MX@M|SlS~JK`{tTv8@({QDCeQX*3!TBSBcGu`wiy*$kG+XeuF+Vo92<GA&rxwlo?|wxZCQiYTbsLsV8!wHl^vNLEZ(FvvuVB^rwnqZUdH8yQH^5L5|9Eo^8FV%o8+RBalKL28>6DT-lA8k;Drt+vsPv~6gt%^IqLj8z)38jM!PsMwN{#-nP+wlQcaF=W#*M#UO7HARb7EfpGtVvS8o%%X)bpk%EU(MB=0OCgI=V-#Z+twkEz#kFdgCACXpY;90mLbeNKL~XS+jLc;qjbye~)G4UVEtIU-6x%kfpzi2e)NK-NNo-q8ZCXsG#I_Wow%aIW0<%_76xATDvW>Q)g=1|@%Ed9Mn^t7CEn`;AO4}H$V`?Eaii!y}5wU8m8p)Ij#ucj?jj5GGVXRs$g4V?qT8kRmy&GpuM%G5jkj+Na#sg^88)+ijMxw1639(yN)mL@JY$ndvHLz{8YAr_EHlt!F*)^!fta)bL1r$jwi&bE#)foziqN60CteQ{~j8YiMqfxb)V`?b1ixx=H8zOCr(N&XHOJpb%6|re8t1`AIWhmI9f`&}CR#v7cR@97b7O4zIW_MP(triic5GEiC7`3R|Y+9z9DQz1?V%nlM%*b0wv9Vf<YJ*jXwW%vu*-ebB6e)_@u~?y6TV%5<Y@&><gIYCf6jW==w9-jIQz<C6*xN=itVR=SC@9Jl+D(ORTPrrxV%TjgAZ?0>q|q{v)uE-b8#5Y++9ab|3XM^sg2+~}YBtmqZLJo|3u3ft18qhlRBUZqB~~_rR*ICwTScr^)EG8ls53Sz7^)3wEu^iA*ez^pMzm@zR7DgD*^(5&Mp0U}(N?2X8*L`W#A30nRkcl$jfh(tRJK&MOl^%+YK^GTincYVv0G=`H%gMQ)MT4g0I_UXfU#nVGH8QiWVC9HXxk-J8k1=;GiWW6)P~GSloX>4N^B*u8jWHp3ma5xV^t=KBV$$}Vu6w@Yeg2?NiAfo$%3&|Q)ZT<YZfwX6(l9LnYCkEVKiET(Q2g02nkh<w!)Udt%%y9s!b&k1#D`IS|dq~WQwXVNw(2MTUgkQsv}TZDAkQ>EwpP!woGCJB@r4()+}rW)D#*qY-*^*v=&n~D5YT8S+avx!fPfgMkt~vLnT<WR8;}03Zq1Zs3@?IrY#vNH7P9GBO7Rvk`rqiP?Z%?f>MlzF{n#XTTyI*QEf8TEsBz+F{!Yo6lyDG)YK@{Wo%Z%Qz%m_6`N6+1*o>hnTuGWqD0umicAqyQM43RDmH0aX|x)wZD_R1Xo$5KWNk9k(U^;A36`vu(HmISEm<{a3X5wSQd)}|*xC(~DXkbxQe@N-7Bmr!GeMcCtYWkV+G8pU7>iid6ljBLEuzt_MHWk7h|!3~qBc!XmZa8_N-=C!Ek?AIZ5m2~N)r%TDuX6S+eJpkBT=kk)KRomCfG5yF@r*5BuTX`Swf22YS@zr5i*n-jiT7twvDK@CNWfyZ4?_sn;K1ug()}2*GkHe6r^pjuv8c^iil!jDw3+%S|w+91dh6FoyTq7Z{|3cZ+|V`O0LBukyH>!qNRsIzRvsGdp0Y4j<(WkM#UD5ii*BBe|ovGQDP0W51%{5tWrkIqZ0_%Ey0pp#<{-tK`(W})@Sk5WNXuFm8jK^t<7Sn_ipHJ-QAlSijA&aEsSE<D7QJv(MC*IjVm`y&Whi?)x5p@_rq$`VlB4D(O0_dim#4iy6s%JhO0zXji{*G7Pd?kSV~DWRxCsXMQF_|RumF3S*f*UTFs53)NK~g6>P~Mg0jkNtf*L4#b&2>0ws+~OGa%*t$`@oHH<-8DB7%TtY5pVV2Gk=Rt8B4V5uubqO4R=wM1gjYK@JmEk&bk8%Y#c-tM+3BSEyxBj;<T$uPofifIf7{nsE$Nj^A<MiV6Z>HT!mKXuu$Vj{+Zpw8{Y(Itu_B$XBnV*0xjvjrdLz3gC-qXbe4Vv06X5=jP%F<>PV3;W#$^5KfeNQTj6At{?lWU&PrkgD(dt*=E2BW<8DZSvxo`h<ZUU~>(uIgt=E1L|Q+*du*c2*omEEJRtD64%w(%NUKdzrVV^9kPByf*p0A>zGlBN-|NBd5|&HdB4@SktL-Vm}Did-P?Zq-dp<DE10-KXr=yl1U3vX#!MEkoyid|_pWdC#fmAB`MFYP+5*WHg0!VfLqTZKX)ta3xEUY}(wZ#{WT%^vZtfC0x@I;<_}nBLSfZ9?P_Z;k6j50S)gg+>MHs;{z+)CD#TGGZ8y2HbQ!8w35o!%lsM|$iv8+@{tYWbliZa3lf{MXdjSy^55u%Mov9Y$Xv9wWW(reCRQe#HN7_1p96l#hsuZ_ylK@wVuP0L-TUPkZH`Tg;|e0L{z3T;JTr8O*SHK^7qBb!`Z*sG@hz2AOysAf$Nv6dx?jWSY50zc)^?&bbBdG+1u@JcXRNi9iH5f+4x`FH!=*=+$$eO1dD5oRbsZ51TZLTyE+Q5ua~B-BXCOHo-0HA*8uMKLnTQYKQ3qLdLNutvoNv~5yaf=P)X5lF*H5g8ezkFDFCT-P=f-@4*4{C)RgPF1-msZ$?&{B7kC02z!+Neq%^#ysgdbw@dD?zy!U6q_4l&{W7#lx&d+wHS>cQbD$4u?VzKpqPo6i)#XfXt8M!jIk0$k{(G>V`vL2e`Zc`r^W;hVH5%x3CWOBWkBa9`@U*ySiS3(w5GLKQq=`mNfrX0wl>y99_unHC}tHw5(vWuVy181u6*6pL_WJHlC+rnHFRZ>Ok+hBj9XYLv9YC?hE`P5D+(kPs5!OFYf>Retv`MB;%!U|SlTgUs7fM`&5;%~SZqzLT2pMvu^UudLd2-3N(w}@l^81tTWus87LytctrTiz#;BnsHqvU!MhX!MGDVH1F%w0k%QTEO5=9D!b*>vU(hx-$tXfS}X;`Mlp{oM6)v~r_1xkd*!H7diMvTm8v1XXVBOna6D2X&gT4f~|*)nFx3?vyNMJA(YtpiOZsI`kiXf=(^)Y?hODom2j@0>_-pt20|*!s=4t~yC#@7$V;H_jzg>TK<l^D2xb8cl-%QC-~3sKG3mW+NqxXvV^0<A$+OQ9)uUEg3e8L}@gdH6<lRg(%1+P-xMiOxdY4h(xGKhN&`a(@*#L?RcQF6rmdtX$+BRee82!qBK@0|2@{PGRtD^S7dkZPcp92U)D?8WEm4uQT=VyWfct41}2&-MvP+BzPQbTlWmQ$q7zA|$w6u~TK=w??%SJ18<p{RYKv>?zAfh46cJ->zcs%9-M1{iFuyfhQ)R53kK8?|`vhLewHLH1*+XhuQd<qOw!wYo&AJN0TPtDE1S$}R)FvXGyM!y`=*5b#icQP?b6N(a_|TIO6Uj*=g!MZE?CG;UFOiQ4Nj8>hD6JNZSg4ZLF|sm>Hrh5ejB1PWwapYrZ4qQFBrwz#jbSlujYiQ%BW#7Qjk&1Bj9W#B*iDkfjU=L4EhQCS7nrv5V^LdEW}rxsWtG>l?DZ9~m{eAc7&VJk=CZRr^M_k(=%HGLt+i~1#U&DHnyLzhR?|r_tt4v}#)`&G8iQ!tVoelLlToOWHcGKtEwNNvV^}R4Xx1^KSqjmj(MH(V#?h>ru@)_~ZK-wI<y!jU|CQ0ShM8z2VIfLcEn^#3`r6!}u|kiNb+HslB_eAil(sTbY;CBu5u-+nMwpcmsIjqDVkRRJSlKGZjV9R{vJHsMmMSqA5ucrjtV&RkOvKF5jUlwcG+1deY?(%g!3x1lWC{DLn#S2Nu|`DDSfVJ~8be|*O%$Oul#3V!MJ6C*Xfd!9VKy-tO_mLb4H8tACWK8zl)_B0O-#cHv>7(YXtqGqN<|pb8ZtDDS|pInqG71BF{5K_Sfgkblw~!PW`wBL#Z*BE4J9zxWdsEkF-!)Q4U%OMnuyG3B*~+HJEDa|HkleI74F?kEMO)z&27v~4U<KQi4sMS(rS%j(Xq5zeO;n9HAQ4g6l)l<Bt{XSiG>vysFP7Fs6!D51dWt56DEUX1&N3lWX3@<XeKC9#TLm7n<Pe{HdJLusTCG1v{q86v9KYA#f)NtOHGQ+qT5NBt(6-y5wwjX11d^Q1qLA`ir9rqL`Ewi5t5T6%xO`gh%{(KG|d^3EXKr|Hkn~mqhn<(Ry0JTF&Zk0O{ldNO?h%8upvRTVM<H|8yYQ=lVZ$?V#^~$n2e1TBQV8ivr92#*2SdJqQe?w#SDZ@OcGitv`M2zipHp`7_@CfB?Qc7O%%*zS_?%QEmkmSDI-akvW$dU8Bs#EG_bJAr5ck)Xpk9*jD&<06_yC0B-BttOcO?Cq{WQMMp`O1Vq|F)%$j5-lC*%EGEy{Hv0+U_l$J<hQf6$nSb;Q=sL8U(P&AU1B@_m!rD>%m)NBPMjTCGfXw*^_6rmJsrol#<6cn*Y(8ds@ShQ`Tkg-}NHY803#z?ebq|uX1QIiIWjiLytkwv7~#A-s(v8dE-qcd!2NoGi((Mg!gNmDJfRU~S(+fhcvsv5G0g0>34O_?^0q{WSmCaBplVlZnJ6*7pTqfpaCY(+#`j9M#3lVcjDY-u8msIgl}l^R0IN>d`mu@Pb-jT**+$);^lwMfXK)K!dRm`xawqiC^%Vxl&z!idmgV$rnBhN)&UQDTiWBN>A!i2{)|7S=Ttv20sWv_(F;(L`QuZ9_F0*46V;ovE{6*|N(vN^FMOtX7Sp(W@J56&TtQKi1|pBFxBBHi((NzSCaW0Bsu^Sc71;)h11~jjI|ctV}1)tM1uiEFvYlDT{K7ii+fwO!v<8*uq%azP8oK%`)3s+crwt6@7y2QrR7uv!G>WDUC&D+M1X)Dwk?@sccKyPt6gs_Ec<*g4nLhZTC`pM#3#^8rn5%R8q!3qiCA<ZF2&(jgs4AS}jp)6q-$|NTQlHHj@QqYHY;~m1`=PqimR~7SUT^sM}+0jcprf(FM<YvI$hAiC*fEX-nH0al5%Kfo5qW5rJ6_TDBAv%~&Yam9(_2X8YTr1yc=06hv0@Zfe+{dbdHCs3ufcj7G6(D;s87jcpaQg&K<*qNX)Q8A)lNi)@vRY*bm@&9*F|TKmq5ro@@3$qLFNCL>!Bwu&gDV#SMNYa3YGSjn-1Ew(L;n_Cg1Xx24Bk}M>Zqa>7~MKcm=-cNn)k7XFD&8XT#%Q&l9rZtTX5Nwqgnr$+Kk`0?mOiEKMV;E4VV<ix5V@PQYvo^+(i5ievi$qXLV_Hhlu|<tWjGJR>EtrPcBGI-e*dn78ZAfC;LsVo77B#i|xD`F!%aO5sYnwrh1|)<)(KJZX&3Ue0JF{SDh*@NBcOokl7NbU^SgkOatW3zjhQ_vxnM#XuT`_%jO`0NLh{2$;(QH*gt41_pv}#I<v8^*wY#6rE6$*xnOvaN)qZE-f6iFmT(rFE`8x&cwB*w~X7&2;ZnU%IW!Azz}t8GMrGH4LmsI?~8)J0~YL{yeyu}Y>I)KfHQ*kH37O(t1ojLk9|B#Ti6k_?(mkeG~UptMX%Dh+GzcG!Yb39*6zOe~nnYBpMmDHO?UwL&VRH8T`3HY-@$S}Pk^)ftqPBAZJpu%TEeZCKRVX<KbWR;{&&GJzJB+bC8gm{v7xR%&8f8aA=CV%RK|k(xct(upd=R@<gJ6k@Y&jkZd(QYA*%)-@W<s*R~t>`Ssf)dyIuhuZ_KhAF76u%jJj=-88GEn;fIZL*tGwziFCSTt2dpsh?yXiZqDHnFT360~B)ZAPftBT;N(F)=BYQj{&UYiTH=AxPD$Vzv#bH7T~HY!!(aqGD>uCe@9!RF*MpMrdhE8pg)f4W!#xi&)yxTNbv8)fU@m);21Q8a9H)&8pf<V_>$}*qan)nE|3I)-AMJsHiQpZDVRFD5Azqv1%<AqN0q*$)i;k(i)RuiYpp5qWLzp*{U|$R9O*iZ_QQEqiu{@C}C+$8l<A55w#XJwV6z<_Bte{NX;su*os3`XtfyHD_GdrsI`+x8ZPdzRw&k^MPkXVj8S1CwymYLF-D-EP?IULn^79l(<Vrmh9+7BsK_S48$l*ml&wf+Z6zd|B2<w{m^OmRX)zlUN+yM|7Q~QP+DJr}VxUT+7)_wY)kZ^Dtp+ut7Bv;ADlHWzjg4&utO{&KtZYha6&fVQjX`St8=|Wvip^LQ31d*I(N(fhQ6j{QMm14r)uJ^KjO*umed^|_HmpX>q7sdhShQ%^sMaG(Ol)HeGi8c3u||lbOw39~wS?IywrCqlG}zYBg4#7$jcXOQHE6c0P|7lasf9IcRuZ+Awi?!A*)6T2Eo9gYi&0iJwL!9Jw5DiHnX@$p6ojKut754OR3uiQR@qI2u~-yZ4O<kWWo2VlYD7^MrkWZQnlTb$i&{3LUz)YUTNc_e7HAsLRVIyN9$cnY*+mKoR@r^-nOZE!n;Q_*Zd`+6%-Tw#K_W#oH44I&rYy;^TS_TOQK}I|3L!9=m5q&xF{@CuilAFGHH9`cFpAOyV^KvKHHkveGh()^C4*?u6&BePEtx@x+Kj6f%qcblY;8u+n;NWZ7RH*3CKOw2YK+ZIDGZ@i7^abmBug5`jAI)m6{bn3tjiRY8ltThiVd-1Lll}LX(-f5YZlf^MzU;LY}Jw}hz3B!vl}T>EmBe<Wj3R1Su~-t7?{nBlABg6wiL<+YNKt6TG}<M8i>^tl>}@fQyWxirl__nOp7v&WRxOFBC%%0Dx(`D(5W=YjT+gKQex4uV%V`{qKHgI1vZw=OjB8{vRg!@MFdSnqKMLBY7sJNr6MIv(^V{?rnbpz0ktOB+RUjjY6^;4ESUtYmZ3I{l-R0MZAoTeqD=<TQ!OPav_xRWi%pu*tp%fC#Y-$~!zPB7H6#(UHY-W0#;uhpELt|mn2eE<O^}VDD=A?hlS?%lQdAh*28&T>sx~xPiD=p_wk-v+g$k@vvm|OOHZ?Y=sY0Qav9y~TM20O1QDab8A}ppg8wn(6)d`GaV`ADY8%S(aQX3kkShgxC%0$hXq|G)ehzbpCYK?7*OGIiljcAIb)wGd>+EOi&kjWHLQK~eB6m6}9t&rHG7B<O9BUV1niDpQqrbS6jEJGVg6Dlf#+aYN&ZH*c>EvV3AWU*Tq)f-hMTQablL`I0!6k}rs+ZK(P6;W2jkg>I-v5aFFOi*J+*s&T#GYbV6OjtIInK7|UiipOEHZh`tHrU%@qS)G#QA$Cqg&3+31&XAbMp}%)i6V*(q77pfjZvjGT12A;G)R?`8X_Suk{C>FK$0z^BGP7|pu-x$FrsWV4I4&`jA|ljqeQA{ibRo$qEymGY-J)dB+*f{2u&tT%L5W&M5Ts6Nl}WVsI*Bj5X~lnv6zyUB1x<oErKY?V=yS1M9K)1%qeCJ4AhaLNfKiwkq}6w5n@dn6&i?vHZ>+d$s#EU7RHUEA(2GGV`5ZnqNXEZCQ)NSHkvS@R%BTO*v3%B1%F!U4<yO4|86pgB8m6r1Fa_^UT0^<<~J^%Kl8TcBs7!c?Sd%8QBhI@_h9qUlpOaI=H7I5BFKDZdf8r0ihqx{8$M2XkzV(Bcep<M?+jLpM>hb?PU;7|RJO#8v_WFQVN$VQT-qwaZGRTzBSxlz5v*1)V?k>su|&uusZ5#^MI;C%MvWw`7A+RHmfX@9(rU4_v`|(wXtu0nELx)*Oqi)sFq9&wvPn#~j8T*bsFI-D1!&fi4Wj^4Q@fbT#)Qf;gp$;xA+*?qL{nguMkv^<LHW}kTXfq}SjntWfYOvp7y%RtiZ*Q1WZ23BDK&uDxBRWmqOBHR?{fh8-@o4XuD%L1fWmE8)~e<blq)qE`^RjQ{p@|4%>|M$Z>@9R^S1R-p)coN_5Af+Hpv@OVX<EujLayMNTWg{MJSMH#M2`&qhvy1nKnqR8nkRoXsRP)7TDNQe(Q5&qZKyDw)bw>*wYgP&83AH+Qf#@F>M+of}+$&Et?t)Wj1V4sMQ86P5!$^vtY_heRYz|t@(CrNsz|Tu~K3Tl}WHzv8@CGL@<)DOuwDg5EijfQAAN_*eZy$X(=*BiZqd^tN7K^Xe?2JzIRZTEEXu*A(}QeF@c!IB-vntOB9TWr#o4T88oA1B$={-1T$imjkHz;v{<6nOBpiQked-$v9_e5#@0(EWW-psQCn#-Sf!0+FvgjSQIlf`n?+J=i89hv6^l?415~CNM%2xqBSeX{V^Kw7!fQfR5o$q6icyrMf|N30WN6IRrW#Qi#>AFH#XwY9F$AE*qSHlLX-t$A2*X5FQ5aJegd)UhF&1W!LfElr$%wU$LRhQ>5}Hv(qb8XVMIc?=%!Lfeq{LvX8JIPT8jYygD4C6-jYVu$Hq=<Q#vt0L(X5eJ)d*_E8pTCMtZhcdu^SpJXe?sJpwMG#i$$XeMFkd$v7<Id!L=JkD?kiVwW79-wvtVawG7n^?%kTwq!MFcNqz0iM#(EhYi4Qg+%}2`)M&QFSjMO#l4)qP!4pxEq@viyh}t&ViWMy?Lj2}uSgcmerp>6^D^S9-D`jS_p7(4@n-tosQcbdgjI5IbO$=!ZCH?n#n`u}rSu|*|s*M)KY|}=}+Xm5OHqng{SPNrg4W^4^AhK%3L5!4Y#SEf^Dln4%{`aIRVrq=hi$p}*FwJb5HmNHSsi0eJB~*z67$GxMMwwJ%sI8hzMo=Lp0cljTOe-{mL1ZFe)M&IOB4lXTjiYQNQ54Mu6i~>dBUX^wDB3MWlF72A4H2b=WeKrkVogLC)YPSlfU{F2i(_LIMkX1OSjeQ8Hxp)?8pVEB6JsRH1WX9l#)BIXwn=R%q7<5jh}lvL3<ZswK&)iUiIXv4)N3h*78sGNfQ+U@1VkE4Riuj{lTlDxVpeK2T3EzMFln=9X(~!WXrRR<5)h>(U?m2X8fc<QG+5gy2BrxSV<0ABAT(?gqZqL$s4_+}V`7xZnk6YHlNu^4$kvD`l8F)#rb=oi)(D|Z1ky4~ES4fHN+lYEVMc=)nS?1bFu;)7Xp%{$O(_tew2=sELrH=efec{DEJZYyVnomdL`bj{Wkrf8Ae3w&CTtBFF_xOr(P<H3MAJ&d*nyIXuoR4<F)T$igrqhm8WSYRO$L);ETF;(28vrsHZ)UA*_uItK|;(>nIvf=V4$Q^2}El%BndM~BNUkerkRPPG$EA;rY0;>XoidvB+5k#2Fa!)01Ff`sZyGQBSs+1D8|D{HZmnLSXeQmERkd+*)gn|GDOG$Y-p@&8zBgVMU=KpfT+l74MH%+GLsZUB`7wE3IL%g4Iu?7Xru~_Ll87sGZN8YHZ=s>1!nuzxEd<Oki|g}iZs+|Nsaw;QfQh{jAS%y8J10BMpBHG8W;&gZIpsFqbal+qM)=0%4Mk5F|kD&Ov6H=w%H2SEo(I`n+s(tWfioolA8uoV`U|ZY|O2w%}Y~i2*$?Rk~1x;+AT)5Hqu&+Vzg)oG(|y}G>BP{*3qpXYfK_)Ye`v+wU*07Vv7+fW~zuajTFlnD6y1kktL&2QH7I96qZ%2K_aNpw$?V#8YtF+Ha4+D)<v|HwALlH8pVB<<%4Z9n5i^Tq_m@LnpBLNDmFEv8pepxs!&LjXo?Ypth8xNVvRK|B9ySo%`%cHC5vLoNmDay8BB<2q}DdkEVP!?YYIasf=QWenIla~lSVKy0@6gYODw333N#jqQxz2zrecsZ5@|G+EF_rQZ|j;iAG?r=206Hel@ln1s((7SMA!>Oh_)&=q&74fiWI2Sq*793*xE590)s^vV^-0%6cVPa3O1%wHCAmKM%Ie4t+6HzRT|N@D@bh?LJb2nB?V(9O-V(pTN`RhHlhV3n?|J8X4G3zvuX)rR@=$2=xSiCva1<QSgfL(WI<abCAQT>Owg+{Q(}h62Ewwi+g3Kz*0frpX=;d;GK7?qRbUmdt&O7CGFw3!vVdW!ZIe_RS_nimNoz)^qRl2N1ydp+4HHa&Yc$I&WMyL%ZAOtR8)DFDm8pqiK(xw+Yf>d8lt7CHQ)6V*Rw^)Jh}wt^8ltp?C8)L;ppux_gqGSSX;6wnA~Yz8HVLw$O4>H91}#RSf;6NlQdAbTnWZw6w2GNZV+A&*$lFC@Y*hqpiX^toW)#LSQLP0tX*Q_RMWowf7R9Lzk%Sv6QMMaq6KR8LG&T%u'
    b'nk*KJQL9F^tZPOhkT#;wMWZA}v9w5~h8kH&O)EyNCe<mRm_lu=YO_|&Dim!?Afsx+vqhs@7@`ePu^QT=TWlLM7Ncq_TNG^;HDV}@R>fG`YZYSKV8oHML9l8zv}mkVjci3S!HO|x8ATH?Sg}S6MHUS(+Kg)2SfWJ|%(bYBDmIO_#V8eQf)=8zMH^_g3QHSSO@m0any{uaf`w|VF|j5rTC5tziVT=BqK2uBtw!2S5mZ5{Ekq_uEUHZ!jSy5Y+BT@6DoIGyjf&ezqiEGZqS6{j*&7*K8&!>qZDQ5}BWc~!8j}XmjU_OIOkWzmk7EHfDUB4#2n*+1wbxwHR*j0Jv8gqUFvUjxb=y!vnkb?Bub#Oil#G;O!)r#=8U`lCu|W}H!I>aY8p&XpY;6Xqnk}d_L{x^fSj|#3jgxIfMAHi*%qqoF#U_(&n%YdQg*Gc}OpAAI*%GZbQr0#}2GmiCqYPFeEK)_97K&>LBNS1wVNgXPT8i0bvv*dw&5KaY5K*>K2x7*vXsSh_VhBbyX+HM~X0j)jWs)*xh!`srga4(&&2VH<q{WhHp=wQhT+$>)sHh^7WPs6F!f6Q6nQ0<~)EcuAh|&X4R>eq~#@Uc$+LI(nVzm-5mQu4(2^N!9tVyzCWTMoRSlW*#TN<J@P?i<3RFFeOwlSpGEom%Z(TWYIiWQlJs0pY{vJtaDT8$Ppi$xL)uqKq&G+P*pSleuCQC7u7ri_uJZJ^Z^MXbV^RBXhPSgjRNVzOgQ))PiHr3%>9l*-vmRti-SwHk^vX_T80sH959(QH~~O;KqkL|ajfu}raB6+w+uu_7uhv1rv8$VC)cGLcDAK}}^wlGw#jTSkz!#c0Jw#RO!FL3ec$R3RD~N(PKZkW8QpZ4^e<6K#quqfw|+QU;7zHI=L-sMU>C8pV@h(NM86OA8u9Otp%&5=pUHF-40e3rZ!isx_=hY-%EtCQE5RrfpKKk+HCug4)_^Cd+1Mv9z0H){L65r8H4ejEKpsC8k;vB1FiHn-GS{WCX=z(Lqr#(Nvluwo$bLvrA-|MH;heY?#EF4HnX4D;sFEwxqPn7@-Y?HG-)oWkm*>#?^$P*rb^iMu^Fy6q{N#5f(PZsv0V+n`23Bqfw2uqDx5|LK%?^ixCz!HYzrXG@3BXLrJx5ptM?<wv8l4tq~<f8n%kWnlvS7O|oh#q_Lu`V^&HkNhpnrLQI2cD2*D`WUB>6jYMG88Z%~zDI}uC+AM9O6^m$$RFNc6XxQ3~sEZn!L=;;PMMkzZHIhpfma5gULn~oeRwaa3G%(RgWg88Gn*&BLRFY8|L?Y3#ji{qm1TiL%O@h=|ESnNaWX#ynv21Ngs!B9rlo4i0Vlq-j)hQ|(wqlyttXS4f6lo(Cgw&-O3kHz25wWpr6||Vfs~MUyV_OBWh}weDQe$mnMM;P#*%L<C)rgH6(U_Rq5lpKIQH`yPGbYd*MkvLj2F8jp8zmanN;b4>MHOmPDoss8D8m%RV^+;gw6jwyD9JLJSi@^r)s3r0Et0WOtYX@WTVjoDTN=_>wy0*xGgcI81p=B_)@>S0m^RHOnraNR6k|!Dn%YQai*NlmG?>T~YbCT=qg2VWSu$YRfQp(VsEI=qYZ@p_Y;02{EuyheZKG_XO^UP@NX3n)l2D2)F-=liH8Dmu$&#8T(>3vSBoky>rb@yhilqvO(O(t2DJ`gk!&556wML+o8fzAl6pb206opb~6KK^NY?!oYw>8XSNhVZDBu$NC)R~3}Lo+f+qK%B0w6igbWGxxBF-3(yX&Qur1tpYQ7FrtxBN=T1h+r%+T0+gEXjF-`+eBMMqzzF-SYu&|qGKSVGchAVSh5I;k|~lCV$nv)TN@N;qhczOirOf(jf+uei3w&Pq*Pg&2#m0$NFtfC7?_oS!Hq$p(xQ=~n-P;G%IuS7Sffy*G>MV7)o``5LZpG1(UK}CnO03vNg$dnV51NcBG|UTi)4Wl6BKDOR>fk93tBRXLSrPDp-nWIO--~>OaiTzsY#=11)y4p(8-bRxguoSMT$nTVuGU0NBZY7D`K`SsjAtegl%Bf(HgXBO-QYqGBypYD9CM%sU}NQYKs{pZLzFvYfCdm(o;1Q6G?0<H4HSVBqACkBoIbuELzdAM$r|GMQlbjS}3toG+Pyf#*-DOsK(X`#kMOjt*nHW*%k#MGN{!?#kMxa)`}?!Le&<dSgJNPwMpf=8IemYXvrAL63JMqn6PQATT5!gV%aT}%2>@b8e1~5W+WSFv8_e6HK{7FGeVNfHKQ9Wro|Hlu|;IIGGV5SmKsQk#j&d)CfM3GHKtgNm}&&nQ%0IJZHppk#;Rs!ELvn)n<-MpW+H-Mv8a=5qC{;IC87wc7MVzh$yo@KU?xUpktVZf)f7pMCKZg;h^i3AESS+`zy`8gXvwjoXj5Xa%^6lxYiO)SuvQB}LYgF!Noq={wvAXZWGRA}tz_1=K-FVa8m7%fQDab=DB4C9u}NgwMs19tieY96h=fE#8YxCf87Y+1h7fHfQkucF6$BW`5gLn4HKQSnfkhTJv}mZ<i8ThOv0}z8lD62zv5mBCY)0Bm1}vC~BSzb7kzxyMVvJ%_G{n<X&9>27V$rc%Mm9BK+KohQ7>bxd8pP3{qO#V8gGEW2GEBxaZML>GsM~0ZXxkX0Sxm+ev_=@nOwuAsO*3dVVo6aJ)R@I38Z9MCX`wQWq@z((m?((a!IIHx63G=oOpPRMFqw^r(VCRWOroe#gxFPyfJ-(_5`i|;R!Sg>F^M&_n55M+5)^F`L?uQ`CV_;N42>0$fwL19Ws;4QjHLxbM8?G?NKr|FA%jq2V`P(K8Z$})RTC>3iA5Mhm@K4$sM3in%*BeTHHgM4Bm@YWWT_hzh>@7YQpQA4HZu(wA_kd#?u=?}ZBmqoMWM3DnKL#`kU}X243-5NXww#EQEF30+A4{YC77&jMygE)Ye=kZqQw&>kxImvF*HrAW-2wJv|`#y%}r>VO;IvY2GvlbZA&z>3JtYp*)59MA%#h_VnbAGVj7J>jUlwv62??A)|zI_jT8i;l8afG){Umd$V8xtjWj7qMTv-_G8CF^mYJpqEf!5hSdykPnI%#iC{kNu){UsvEYhMBwzOMl(HdDaiYCTnCd8SkDrBh&FtMg-8wg=&#L}i_!Xg<&n#mSRC7GFmvY9dwpfGJEf`)?v2BIlRlxkuLhDOUV0umIM#HEA<N@_^iqbXxT85%|#MVL%LHcbMNC1}|(R;E)V79&X!Sf*)a+g1`GS`<lGQdCeDv67-qVy$Cnt%}tfSuB>Zv5O>8V@xnjfuu5+(oq{I6{M`fiINE;6HO4Jl1d825>%Fq$dc176JZgM!y-&XQV5FD2_z+^jhTs>i8U#j8!;3_)hZ)K84<HlnIuFlj6)`dV-bkVm|_YdL`>4sgxWDB0xXo6WhPBnsVrj=kkJH~5}8;MN-?mdG^}chF>D2s7K+LuS~Z0XC?-WBLXEKrP-vn`B8y<LMU0aqG|MH7nWeF|D@Bb;DWgLnv5gu_6GTZ#v~1HPWC$e5No0~)v{aFp+R=op&7^G!nWWZCGfg2%v};mJRvR#5P}(4*TO~y`rpAmK#X_TLQi2MNWYCmF5sHf#mL-bSh?z~b21$kH+{$Pq8M0v5VX{$ZF|kG|n39TYky27k7BMnusMJIgA}ES!7-(ZdEXy%55@6DyDAkrpB9JCzh8Ah0P*W7bG^B`R8G~d<${G={#!-}EG_cZ%RK}x3$f=ZQ1gL_uEt^D<mP;{Wn6OzUGi0fz$|kiER49XF#x#tijb>9S%oH*tS&6kMh*3<6#Z3Ui0AN|AlB~qcp-2eY3~Y^QL9-he#6d}onk}%(ZI%i$nrRV)nAxPtB?V@YsEZ(lt47Hd$+cqHH4qpKQEZ}YMncd8jMy}05+InsOv4$nS|DtRBti_@VuUs!n8{6)FOC6(u`L;6Hb@O67-WoPAr&KL7}+f{Qq0>038QGXl4#V*DA6>8!4zo{W~P*q1*FqVWhpeNrexVEWw9EJP$I-en<gq~VlixLsMayDVGRuk0uvekcIYUSGRZWO1|l{Ql+seli3x*BNU#xR31q0&VT@vmOvy7^R+>;+p_IbeF^M9^HX}mHGa!)6p_3xRHG+|1vrw{u4WmY&lBP^HLlj9Aw5Y6BiZ-KT8mO9BlOr@pu*y=DWXe?1(XxmeVnR(tq$LE{BEv9k780;x#<F13B#jbCYATFaq_jv>jKyPOWnwWDn6?cYGQ`^35s3^yN%^}-V;2?favXTDQrjhp3|?>`SH0U_Y?#9n7?M#+Eb+UPT<N=Y-W)_DQ4pv_MYLK%#)|aaq=vF4F#%G{<<?1%nPv&8B{Yc<EgI2Of<TZMHKH>KqfE3hNkb560+R@$q^OKZM}OT{kdT`pMl1}02_(cZ7`}DQ42eueihS;(%#%c!7>J*;sgV}9zdgyuFnM87Sru`?BKLM8O`Ga<)8`i{l!_WIT%t&tFeSXOV!=g>Xj%%z6z#jL54OZI`FCMP<=?x77B6+&;xUYmu9A#vC9Fdb*&rv^#q33Y_T+y%qf!MI<+@N`y16LKXvStFkWB=|f`bz#Qi4dBDUix2WSFS`TISzc=G#W2MX%#-X?f9@$fFH1quq9k3|{xP^o*bR*Gv`e;}%U4gf$oCa3VjQe4a+kl1&gsW}iCU-MA1P-M%Z4sL`aMB%szKGZ?W(wHi$s7Dy66p(08?J8CUjBW7&NL28R?HKNpPRbybPHAP9IMMPxOY!X^CLq?$qB50IS_sj3TH~g!w^~#V*Hijmd5Z>Or4_fP&CJ3<+K|vUz#*>@g>{<&JiVGAaJ=N1|_^YOXCWsiUZLu1}ZM7E0ji|L0TN?(}l8TII!HuLtVoVZ1q?w9SBSlFiMv6^kK|;(jNXrS0MuG}iqQyp|N+@RAEg6LbnG%f{(;;l6(W#ik8jYyJZ;Ixzf=vE(?{QRNp^_MwXwL4~t-iN0P-A0EB1Ec_V-{mVD+NZ$qBN5XP{>w7C>)=e%|PVxNqc+aZOoM#*wiC5Yt6Y=$@|z1!+nb)gfj`Q!j;X`7D0uJB+#&yBSxZt%|_q%bW?fAM5rn>p#>r`N|1-MxK<Hk!{da*&LNShWu=Nf+GrIa3Xnz-VTju{F^227sI3_=g+yW@-FfACGVP&K86>F@BA=UDY8DJ(3dtpuY0N8<y9FgeMlBeNNk+0IjT)4s3Jtl`N>4Xtq#-m{r$k40VXt>KN>f<aK0bSdX_vk4QStiWI7>VwWLOpNx)`XV-DW3s+`5`e5xI2l-t?7`v=bM*sdpvRhL{orWTb^kLq-uPhJ=)As~X1ED61P7#fd1yMk5xBGQz~7HneTs+ZwftZDP?FteXWkWoDtYrD}kzODsZ-O+rVrI@OBXTir!ns2zb_l3vkO*wTJW=X||QB<<a1p{psIjjnBLMYfMCk*WRdT+y<d6xCApZcVjfg*NsFD#5nIS~jXR2DXc1L~R8WRs^l16}3jRh|)>_znwkJ-Nwxd%$n4;soKApdlj%YJ-?VQSjxo-WVZVorb(Gp(#e4^Ns(!hSgooxqJ~(jZ5pD*t&JO1NhZyk2F5YAELz6cwly0V&=O-wMrgA|8){91Y-A!zrct(GnrMV7G)An=qRm0Con1|<d9CH-RgFcAV%XT*8Z`!uP;3TD1hEuBYBr=T&GBo@8vZ$2DzPFZGE-5l8&qOMwG}pOi5Rg-Dn`W18iQ($V`9e1wWDIHinb`NqSh!wTWHi<C9NX1R?SSTBvT4zqM+I<YBsU86|ilMCdzEAt(r+I6x#|mNwZTnR+cMbfVA4Bu%e>bSZdoS+O{adNl+TaqS0z)B^zT!iJDD<Ef%P@Hpp1i6|&N;2$_*2m8@$Sn=@!-w3;@wY-4Rjj9Q8;8c7g}$r@(Gl*UpJ(X~(|8ZA~USgdPUv9{4gv9>j984Xz0Er`@bjj<NdY+FV(M%s;xnu;uz#!Xt36jfUlwA*MV%1xrnGgi@SVvHKFhQ`rq!M4WRL8+#!lxibMjAFJmY$#Tx6|j<;3XM^eBBG@<W`>~%i!)FfvQlI;z(XK{S|T=JzPh6oGL(Z5ScnNGi76MF=Af(UxwT-lQAArCVlA>Jvo(^m6&qyHq=ZQVEMiQ=OlcUFwHDD7M3yp5TPaveRi-Gc+bc6=P*B3Q!l_0kMv5(pW}?(a(3@F7Ha3YW#!5&?u$m1rgxHco3{j#WG$fkD$fS_c6%iXjsv~MPHbJGVkyK*Eg0Zy>sKHRm!bU6<Rf`)?Y+{2+NeNpPixn8gjhT=!sx(GRM3s{o$rM=Bl9h}VMYbbjQeu>`iYS6LC8Hv0OB7a$(Nt-Ym5rknV^$!kY)~~avuZM^QwqdlHHs*<BUp_<OTVrLCj?alWSGfDRuoiNl$1(HNl2P2mh9h{R78sisRSg{v^!USz1Rc&victe+$NEONTo6$OG>D<+;utG&B?p@?_oq$%_R!h`J&-q47+(JPFme@1+tFopk3XOF)&D7*K7FUy~k|Xp*reiy4l^wIXjtdQtqyfbulcoYEZ1C6&S0mmNUr-QUlgj{I@7lMj+V)LIW|evXoJu_gcEr)N0=rx@wy!*wKSRN<o@6l94oGnoUYyTIe#y$U(8RTT?S6@ALP3)$&U-ER6fy)kdaE0)kUDHc|zUV<}1&TEa4g8j7+|RxyG_sHTdRC7OHL(<x+xZ5EU$$y8-AQ%qHx4JJs?CMd#eTTG;>sW6Kcl8Q|!6k1K@`}ePseCwJHa`?RS7?uT$$~6oi*sYDDOS^6pDqOcY(S~fL1XPtFMmlzBC=*&J)CG$)Q%tgA#i%X0ZkuTW#U@Dl)va*GqiupMwMCziofVa~YB7>aduBQ|u5UKAYtk%HwlPIoEMpb%ZMm!!tYp-dtwpR@#!AW%ZDSQ!wk<(u*s(^ztwpSDv_*|pjkS$i8x^r)GK$Tmva?po!6Ow&EwNh?S~inl)RC$v*rcSj`D(WM+Z$WMRAW}rtIF?pD5xxC!j>_M8)UT`MYS7Iw!&4Sim|Ap7Bx^tu~D`tqN7!6Ed*m52HLq>ZPNv4*2HbLQ)rtBZ3}5jVJUW!p6;Kyc9pDN(Jz@h-2=;JJe248+vH)q$YoTNtWqTyAxhC|*wu>LB3m|9w3f+iD`GXHG-`}8sM|#aXsxlTjkJVpYB8kSYb0wgj?T7c-#L51>}^UBWiUqCi*Lh!zUxLUv8ps`Y}jo!1h%S8S}WQWucH3^>uq_pu4=_Wpp6C-tNRZyhNMV=4e>}!U<!&VwT-J$wH0XF8)I0r*mbj08kMnIQCX?6HnugkEkaD&1X#3EYSp!7YQXypZidBW8z|bC3Ra<&m6d^ISG%Z7YC>%`Q)+#QF3>iKZ6y0h*%P+4R(Tb+!#V|HQCk(Zmc;?9W?@VkhAUvKt&>^>Y}!<8iftQJm78rqDBCp|O|VvGz*{R>wN;kZ8pN$(sf}3ox<FHAP_2^9iZ!E2SWSyYu~m&*B5K<uwxP8Yrr1+uDJ_j_C6$!aBsNi_YMWM8)(phiM$}EJroz}ZHnxJ<8&=9w2&Qd{QdJpZ+KsKK7_F4b%GyI^Hdbufs<x$DN;X2a4Tzd;5ww|=h_PCN1lZcOVw)>9F{?19#H_WG7}XnC(*oNe8iP<<eQV=d@|GK7wk>EhX)P9wRE1UxSj47NY^512NM$zFLfCC9F|;-|hRL+8s<w@2hQ(V*+8Y+dwNzF#7^sNb8(`Fogqo40+SOAwflO+q3c|Az*rO?_O3jKiw#2EiOw?4Gwi4Pcwv8KGYYAwms}?m;s}_<1)<bG7X)3X*jR|XJZHkL%G}x>)8Cb<^t(I8IY#O6mYKqaes|9G*(OI)oV=Eehn`+x-Bx+)nwo$2>O_^ITpxUjZOKO(FwUJh_1#D{61u-VZt(us{TEa}Sf)QmQHjHAVnAp<PYZ{?8z(%AYDni>C_oMo~H^OdA6Kj~?#a<e%2DMLh(yUt9EgM=b1v5sZ+hc7-8(7sF7~2t&DveZXC@L`)!faJPow3m`<A2_|W=g?>Y4YwtQlDGuxn6CtQfLhXYckpkV`PmQtW{-{3KEf<R%i0vX4<I6EgKlvt5R8`W>oiXDH5Y%MpUG=iZ+2%iK$~LnzXRBCM6<<8Z{dmVl0$RH5wqTMOf0IqKGv`sM9o+WSCG)7}QBZip51@iYW$cXbj9nwH7fH*`WbKh`}=$)Fx@58pVh<VU|lJBx$7#qimF>X2on#p6cAuv7*r?P14sWwTK_jxFq(9Y=yN{)~eZTTWdyr>uyH3mb}&AMM<IxFczrQeO$gdqc(%tQQDTsY*Md(I;DF>vM*&{V6SCMYF5o!Q6)y&qS^|@MX{*b)Je5Qv=-V!Xtl9et&(j@!kAVvhRV{ms~Z@qjbh2REn=ceNvbx3GBRm}qNQcDlG+t*0c|R_B&uUJreie(lx(bQtYu)WnX0yG%%D>?qBdJmZL%$4uobecvudKSz1)V)cU`-yb}fj_vk)lTGc0YZV^td4Ce>nQq}v2+R<c#iZMAM~MynQ!ZHz?7s46zvjjU1vL=3DHVz8`JHpLXh87UiTV+w7B6}C{+3c*`#v0E8iHY;GDD^ZeV25Q=vF)S-;z?Llnwr!|vprJ*Lv{Y+YqP8~47&8>jSV@^!C~73sRjf^fwp2~3D`G~$v|CiR4T{>8wNf@H#YWW?jf`!!sI{@S6k?6FVX};^m76H7s|99>OSt8=NK<Ue+X-PsHc_=^DUDP`h^uJUr~?{l7=p>LMX?l>7OE>o*u@)UpvKT?l@UhR*tSI?#?oNeM8%}osJ6z|!fH*KRwG#=v}mgp7Bm!#NQ@$Zkp+@tLSqFAD>9o@ip64DNr@X4D<l}3Go6(p|0WKw+w$A0P|DkC50h2P5(Pzs+ZCcVSw@R%BvKf*Ajx0VS5hgO#)24RHqu0x(G*EGFak1c#WAv2s7+&N*h3o%YE7|0ptg)-15H2`uv0dm#V6adVQWI8NvJDoD;m+Yv7>BjQCn(55v>NK)o6`2iB%S~SlbrLMy*9_28yjl&>D<eRH%`P#?);=5vbBZ79wG6V;f1Lq#}Z4324O@#;Ge*YM{k}jiVt^M21sUC`(qw1{F-gm}<>{r7L4vO0ku-RxN_8Yg-y4ZK$<lTPtBLq>E)+QZ_Auwu&~Qs10b;1+ZEwi$$?p6;Z9G1|>kOw2FaEg&8KA*j8+!hEa;zwrxdbO`}#dqZ>q4MJr<!qeZN0Q)sOkwl)nm!qZi3*)|JmZAG%17{xXy+ht{KYi2Q2P`0g*)|Sz;Xxc4`7?z_}wl%SeqfrrS8*EzG)N5=;whGt{wJ91ZqeW=jQD$pFXx7FO!xoY@G{!15jf+Jkwq;o@vj71JGEiuyMx#~~0<jcnl?hRz+9<4BV@A<L%95jPqAO!qwMM2zWh_M@m}V%N$ceSFQMD9n7DXz#aWW}D%A;C}qgpLuMiP~=6*E?dG?bef8Mn;bs$)cDu}!4V%~qphZ8nNaMzm~UA|o`~XqqELqGF>Ym1a<~+HF#;sB9&$Y}v53wSzJxur>>28zr%Xu~buFt+r)im4c13n94A$+fs&Bs?D}7iip}mGE`d8Y=+j9stGY;T8*YwnY5);Rw&y_QH-#dX%UuYgHaM`O+vFNm6eLEvnvG+Oen;*!4}HO8nU*nn=DIWwv^b4YgMu)$_r~1iyIo&Hlo_aqL$gIg$iYrR%#lUO2(q2Xrm;Wq6ERQqgahalG!n~(Xa|?NwHO$SuLfoSSHe2W^Jt{YSB?9OeT?AY^{QdY5=U&v8bvkjif2Ef}1j!RA~g;VvVdtV-dBaiXg@`CM~g~q}78)O0r_bQEXZ>5tL$$qgzPAF|2DymNYS;Y*NjlsMVs>SgR4NT1b&*EY(nGj1fvOV^WNW*v2hxb88w6s>ZgHZ5E*|V*$1`qiv&VMAe&ZCZkhqtSe<<jbmyxV#c-zu@=&0G-(qS!Ggu6R>f-?j8=-$6hxYc#woFxB$Fwkh^%W_f>cyvZH;YgZKBnUV`(ZiwvDK$sJ77sjfs(JDA?46VB1E*jM}zSZH*u)A!x?dk~OSt06~*&pwwcJ+Z1a?#<q&ZqN5cvMl&{~t87-<HEdSVY&I&JMH@ug+S#jRVp)?G1vOH$Q)t#SYe7-8YX8Nx$h2&28X`?-HA7PXnvE8dMl4%m*s3<gtQM_`wk%sl4Qy0e+Zwf`*eNSwu^O>t)fCOMDA8hIrin$XXttwM5^BLr%4UtVMvYd3M#&|#TNa9qV?`R#V_J$zwk<}nZHgIK#w!*o#X(gXwv9%N7Nny^OxqPkjB28i*xPIyO9dNN3fV@iD+(<}l48k`BSs?yk?!|qbr<~Dw;PZ~#0?c#2*EeIs5`DT=RNQD-y8F>f(?rnOquhzRw9@*=IQmh_1PGxv}0o>tZ$87FTU?K0_Q<7q`AOTN+4oQk)e?pq=3XU*-8wMVUj2N-M@EAFOIb)(H7s9=Gd>D=JB?TytcV&v9%g88yh7BMI$3hL~R=pQ3kXENzb0^C7Cks-o2DGkcp`R#-e1fh|x)_e*4<n%Uf8*wZ5)lSfHtCP!v-(suZF$-PO$v`?n~O^XI&ww9T7QtPBjw8)hjIn^}W4n701e9hIzKVfOP$V^L_<sH-L`7SLAI177!ds}{`AX`;|m7B#km7K<`9qAH@%YK#`zHlu4AHnO&@vVu&k)k1#p+9Wo?M#&;Hd~L}zW<@rNvsXiPj8U;$VNH!_+ARi>F&KcFO-yaJD^hBU7}}FYVG*{{X#-<u)I<_iij5f7jhwEHf{}c7CSTv5JJ-pwBE^;_^BgH{5R@xzZ!SJgtoiRAL8DA5D5gTpud8w>HPc*;5E@MPYU%6V_nV_sRU>R`476K+-#xdf8%d<XSH;m6F0b!g$k^D8ytz?Q8ZCokY-^QwoLd<xDI}tV_i++Mh|yzWG-IEe#2RPy#>Em;h9*p=zjsL^P;CY<88m3vqQ)&6EL3lfSc`JkCS<i0HIzzZ7FjHYW(_HVFTHWGqN5R)&bWR5JI%Hz#Fn%e!arzO!C|K6L>ZKCa{1$M$1SUN$V@^Xw^up0p1tpK^yAL(f(JSOUuO~Dhz@I#asEGkqy?2;WfyF$k^(S*s50>2|EwJiD<w~C{<o+d+ahyOEu$2AmSg3UKsk1<g1XLJ{=Ro?_w&5g9vG&SptICkcGz>-hFUhSnTV#PR8?6PCbSh8c4jcPi8-PWQ^*yq;a+b{R9j=`bQD!2t4Nf!Y42=uEFzXIgu-PhY-zA>z1B5fCGj~9NF-P<o$GBl2Q&-q-Sb^(US-FeRd$m$#Q_otwxB9D{W_NOyS2+uW{gavOC~joM5%?M#^3z?+tMUunJ=Ad>&-wL^P~VK%PK6frc`8Mi7_#gCS@{H6(&;hzw_4{M3XIzlSWKhG#CV=qK!<6kp(1ZOB2n}MgONKyIo9VN{eD;h%92wGUqRL=_zVU6c%1xN>nBdK(ew@mMDTW1ZIq_Bt-?VnUYpWF^njNiH4}g0wTa9GbBW6jTFpmV_2+d5@KlB(IvJvq>E!%)fJ0HS~kV1Ewp0EtWj1r#=<7)u2Eavc7of^ZH<g%P}PMgie)w{D9Xs&CfZ}V<}4M1VzH9g)uA?n8Z2yRqLWDp6g%|(d*&j%w=Aal`t#<elCvQ*0T2ct&rnix3(A9IMHEt4fhjR$sH!%|h>{a#XdC@*rYpkNDkw~9WFH(RMH{>Q_Wrk-HpN9+jkThwHs99>HZ59;Wo%m(+Q!sT`Es_>V;ZXgjFlFm!J;;e8jTu28GctWJncjiF-fACOsrNY6x7tlu~uYaqJp&3n(Q=cFE^fB>vAbD!t(j+h83A;jL?%NG;OkKC^Vubv1rt7ZLiB**3#GY$7xTrA=(tSQl#1qrB$>osr#Ly*uA!%!l-@sn{AY>hnCq*L0DF?5w^B17Qe>0Z5G;PqS`7WRYjsOiHvQGQIKJyYAG${xuTm>YQlr%*G7D^`D5EFQ)LtxOxRGSQx7cJ*3_a|od$ff%VyjAhR&j`Xl+W^n_EyeZ3e=<yGoLFlBKk-Wk<DAnvIkwH@0kaGf|3aZCFvMLsKzZVyHE?$fdBAv=eQOq}r5gR@RMb(W_%6u#vKniz&9OYS_`NYAaD@DYh$C!h<VfO-+i}*r{!bFjEz?H3d|)VX$pm8#Y`0ck>I`Hc_=Im4$36f@o818)+<REm5_iEsa4#3fogtZHjDG#TzR~vnfr2wyR@mwiR0=3t|ezw#JR3jQ`(mRxN0f*reG=tQ2b{1~xX<D$%xt){RALO@mohv_-U*$k?_vQEXcq_}b<owOb{yTSa4IMYWBMtx>d9wHl)<Rush;)XlXqlx-EUV%37QNfE74txbf|Z}Yi{%Zs|dp1V}jHlY**Wl0u{MH^q0%GirWwQ4oCjYhC3va?lTDFq5pQCm|PBSaJ_t4XqgC8X90*|IA|CW}TbQZYj`efO)<mXHH~*L1^WHEl&UqiJAMVPi&5cLZ%3)+<|4tzTm8+JSbJvaN|NsVVt}%66$uhRRmbqh%XrQMGJpqO%IdZAN8k#kH}kMQSR=g2s)ptQ$tOR-&NVpwvyMR&7RYSe9Ca7Aq{3Sk%YM4zjc7I<smTLli40(!!ajDXU1U7XQxNZAOxd-PTI@=icnqwpPd69J5PiqbRK#H7ZqRL9k7x$Xh8!s-ZGt6;Wsr_rIRqAtIYmWTOQ(z|^M1gBbZUW@jTYiUn+yRM<;nXeQfBHEm6pp;*~lNT#M{(sbF#R!Lham6$SFLA9(SwGiV<4TWt=8k+_vQ(;>LZG{Fli&Pl4i)<TfMy$<@U-+wB*tKm1HWgyYsLI&e3S$bwOe-akTNO>IB-lc>ifkyYV_O!~7^Jo>wk>GcB&68I7S`62TQs!{tSL+~n>H&kv01X#D5jv)Vz!nw6vnb`HWap^n-Wc=*%7sfqfw()wknKkS*vWJSk-~3Q*EnYO;tsiV8+p;)~sz-HVZUOqR4Ggqee;djzx{4f-&)~yQ_U$USuqrC4{4GfMtys*kCe8?zo$4QE1xK()U--a@L~Q)=XBcV`D{&8ltwQVzI1IYQ{@!MHOPvSlY|F;`{F2#v+q#S+>=HkjlzYzmVj`Z>Z^%Z@tP>D{5)o&5QST#=kbMRT4y66j?WDXKW==hXw(RsgL}h)<R=RZ_RUC{cdaW*Cf%l6H%}JHDBXbn^!reMl4vUqYT!?NSotaO&jZLlt!th)Haz49~Vh9%>jX`lWn77C@PB-M9CJjQyQ4GXxNaUTPWI@SU0d?)@+Sp)NO4gilbs?*f!KvteV>Ym1~xw&~34b#BYtr$x}2C%EgMdNY<lmqej*?O%&Mauj2Ro><W_=v{ohOE#-798Au?aA~CB`RGQeWM8d*RVv5@)v^HpwH5jRul}N=gs|{lFp57ZpWhrE7vV@iyhyY2LGKx0D)uhr(eRE+fzICg7TW=FtD#U66MnqAPlCmZyiXySs9a|JNGgTT)Q2X4Gjj?TQ8zwf58Y^jJnJ|{4Sg5TQrkG1>X?*Q=Yhuxljd38N$QDT@4K%K9k;{~AUwg7=#n#NCB&5YDtzv}6tXomGi&(8eYa9LFJnb!%D;Z5jP(?)96C3{P@4D`;m_py)-Heut7uMG`{&!SFK}ceTrD5{f&?|dwpT2QP8*KZ!Y;X6k-*yVCY5w$7?G?1OVuG!ZHmWhTXxn30)~L7c>qW9*KMj8syh12#Lm#%$fQ*947C}iC1<uO0n@O@SvYm-GRW=(I&63!L&5GG<EY)VVqf_s0QJ~d9iazt_c;)Agk+QmGa>mEJ?UF<`tQXGRGgD<N63bYoO0Dm8YMVBpnIO$9RZXasv`cD@k!+E(WHD)2)GbusAD!{*weNJc+M{i4v{@jwDzUW@u?E{wTCix^5)FM_DY2=UTLQ4HmA2Scq}I}HvTa3;wFM!yn@|)fv01XKH89yKn<mM$ji@b<n_EqrLR#0^+gfcl2FO;+VzEZiR<UhaBSzTTjLIufwGEW46l!H=P|^<PE_Wr8mVrhaTPWIWEoy~JX*PhBw#`|AWRTie&09#8%~+!<SghR#Ew-%NGL>60v6_Qw!A2`yan_nun<)~_nv#MswkoqW)TIHlRyM7Iw$!sifKW1-iq)~UWd<pmRzfJ$+ZwTyt+i$isYW7Eny^zg3e7>bNt;t)qG3$h*4V9Df-SMA#I`cAvbAlAtTM2WYQ+tx*;%V4u*$%ei%}VtS)ihkDHt*+t+Ym}Hj0^RMl_LP*)5VG6y~`kkzipj=XO@HZH=*7D`>Q0sM>=;Y|~n#n5k&3fTq@@B^K1#Hc3+=C_rOHCQXVgR9G!A#;Pl5-^th84w%}uRvy`~<dluHwyYG}Vzp)|jYN`5XtQl2R*{*cRs^aoB^FIZv=)*qLRN}44Hhb*vjI%ltSw+xsE<2ti#x6krL{kIER}<5B8`fpEVebVwl%b30f@{dn8dMbCX-mSn^c;J*2P*ATQge;t!n0)7igBOrL{`fCc|klVyG-?wh9!DtCe#>tZf?FD$#8P7TRqUtb=UQTT5eP+AXOj3nsxJGEBinCedoqWUYxbZL4D&Vl73iSlbC}Vxv~ZsTRuiUAuOXTS->RLfL}S6|riH+eNEXF`H~`${1r+qZ*WED_X2zDx}t|8zgz(omow)7RgPMWwkAf+rORGC9th&vbCvgu`P&fTO_T5Z5GziR>`ofsHSB$*{QO#6_tu*0P`dzXJ7Lq3`AndKC(koBM@bos4FRo#;j#Aw%UMAsap{$+ErTAR>Zcgjgx9NmF)oRs@r0=2Gtu?CeT|bwpPU(6<cjp`GmVsHKSsR+h|tRL9{6?kgck+jM8m|X38{%w9EfFou#a7B-s|QKboDC+Sro9VzrI6VzE`Zt<AAbLnsYEQ##uzyC&2=+qGLUlr@$msY5GRRM|G8WKF3m*r}qbtZLdVV-X}okjgNc+Z0q=RBdfkGyn+Jh7}sE7C^v^W=j<&wH0Gxu~QYAu#-z0D8*%F6js`dY*14Oj75g6g0h*lZHfhEDYol$*-W*JrdA5uP*&MS%A*p)t%pojZjbxCt6`GHt%@6JGO3NLVyd>2VK$JqlDjE8AzQrc&9UZKYBdD{vl~|1D8jJG3T;d)ZChie=vHR`EC*SoflSsYY(-mJD7KctY*T96YBu>gP%CO}u|O;q(za})YLeMDRqZL-7S&rTWNcQ#R-m@6LV~c7MpkOrrAdk^5;RzfHfgM4%Mfg!(Gd_rk`hM3Mwy~g8Imj-D;hPUQKZ<#KtZEu#<dZQVnZlF0F4OANMy|lXlRm|jYLMmX$uU}SuGmI)NE8}+M5xJ88b$+O38{eXoA`^DH*ni){z!yj9UeaX*8LECXA@XlO~O&pg^UdWX&+CVzNOZn-t0vrW<JsY?LKbfug9j8jBdMQM7Ag6{{7EZH=}K6A=Ki!b=)W7&9XjY?jO{nq?;1D2<B&v9xH=ZDiOjMQAk@7^u`Gsy4O~NUBRF#*M5|Si(W1$!u*4DGM4J+F&#!G$b)mux%o3prlE$Y?A~6WYJlr32384Qrc=Jn^s}AD`jO2q%~1ii&)zmXx287se+876--kKqOwVpMzLc>v8yvtY?_k>C@qSKsfn=0)LRm3A)web7Pi(lDywQOsRY`V)S#PY%rdsvY8i^cu~lm%HmYn}LQ7=XEv=<1X3EX7nwXGQ3RW>|6&qSLqhiUlTN>Ie7TU3_g|$r8RAk02Z;o45iZ<BMMxfMH7OYU488*``qiQN;Z6?&Vjgx5Ka4ySfRLa3jRw%_ADVny}Nm({wMU=Lzn_|=&(TgRvL`;@~hRv95OJ>H@O`&Y7Vm75)Al5bp(_(E+YBpO<lG-I~Hk%EDWHwc>Y;Co)Y*4nOwvCF}TPar5m9k2<fU9AKQIu@ewh9!|Q#RDYD+)=rYBg4DR?Vw1s8%sUFjZ4ATL@7_8rv2FTT!-+GgYf()f%${C18tV6lx<RB5f9o8pUEQi(-rk3I;ZlXtZNu)M_nO3sI^yV`?%=6jq~c5?aQon%IJ|v9+xh)L4r}Yf+;{#kSE{+hWv}NGmo_tZFh?+S6^awrbgm%%Zj{HlqsIwh~)Xrpk?zX|=L#3fRgkX2op9GewFk8!Ki|)HZEFnnp2YNn1h|#Zzjk+8YxxhRUs*Ns1Y(Y$z7gR?u5SZB?+XsJ2?sZLDijRBR-XwnEJ$*(wc^C`Ka;!A*@x8yjq!XxOU3RbbJQMG=CH5JMD5Ou)?)#8j|_jU^3@v9wymX_BNVB^acZKv*zkv{Xd`G{qEJN>sE2YZ{QTGf5jkV$@qDVoVmcD;m^R*+ykzfm*Q2%*xwVjfGn+qh+!yV6CECVz8o$su)&LS+cWWtTMK0S!Tf1n+n>t%w=jRiptn1GD=YvF{q4UHG-<KCWy8w3~Z&gHZ6-rtZlZ7YQj}w'
    b'w$yBBDw9M}wy|4bHrArE7;4N=5>ryPr38{Q83a;kMUg~=CX;5Fq*6@GVWn*v3r3RKBQ`BfEf&_I0@W7UHnuIc)LPXFO`%h0OJugB+Er|}GJ#Z>O|*kc5kweCAq-I^g_((%2}aCJrL5SZXvVZwmJz6_rl3_a5K>X7O=y{=mW(qJgCS%o5rUa9iEL^t%v76W8pg;;v7&+{B4LRUAw)_rQ6QqyM#)OiR*k5%O%Wv8EJ;|6qgdG4HqvT>vWqIjP-+^Du?og9rZ%Vy8ihr+HByy|v|5tJ#8HYuidxi}6i|vbuxzb1*0!>3MzXOriDjWkQ)b$;6x%7X+M`IxC6Q_hH8qlB8UjljQ#PWcn7~655oEClGZCbQ$fy*^td_(yro$0xG!&Gknr22zBot;5q@yH~Rt<>;VkFRJMx#)WRu)Q0V<?(2qXTHr7;Fi#s}Yk?nnpBML_{T}Wm_8A8f>#EwqmOhptTXAF}5*c(PYu0kl3?XOvxJsX(-mJEZ9uLU~NUPjkcuLHAPXY6_G;H)|oVIjcANXNYYtin5`|9LrZ3AV9ALrB}qxN5HU(hQ)0%^Y$c{_p$Stc+Zu~mDVog8NJ|F6MxzxQMHv{GD1=Q00cE3XY?(DMjBO%Ol4NR2W;Ug^HqsU<HjSZ0n%JXKYBtr4XwX>Im6e*CQ*5k|D+*>+5mB+K7;6$n(I!C@h&Gahv5Jk0MFmNtMHx#;qM)`ZvYH?g+ij{w#I-FNg%V2{njqNP4G@%)MUh4=q@fTPqe#jM(Tie>VT{^}t$?7>XtGqBV`?>R8c{76#+kAyBvE2oVvS;=u?eWy*3?B?8kuZSw3^0)Vxp{VXvGmEk&29JEk?E|*(^v~MikoyijcBMV!=k$u|p|9prJ;J#@Nz9qOnHU&~3JoG?qlsi%Mo_u@*|v8Ih3Iip5f3)|9~pD`_!O6%{7gm4PjSm4R7XD{VtlY^_4Ff{jhHP}ti>)r(@$R9ZHT6|uG|HKR~tSR-03ur?^g2HLW=#c5!zri!#isTsD4BVv<P8nBj2G_zYlSlL51s+$`o!8L_!qho0b%1MgbGgEA=)M~<$G*+WyNXe5miY+lst7=VzYZbCqwKhf+$!(icVMPgPYM|1DYZL*hi&{jfn`so%NNWblShX5VR8$cd*fz9mYKl!HMu@h|En+I8QL9pDNY#x<YKXKDZD~rREu&jSQLJrPnW!kNODPd4GOCLiLqRl52vMn9MN~y<D$%j58Z8B7C0iA?D{8?^P|3E9Cc_yPiY+p%87*Sf2FA2%%wZHov}+pDR20fKD%h-+qgFIxwHS+9EN!BOQ*EuPu$I*}q}Yv^)nv7z#j9YpnXQdzq}GkJR+DB$iX>$Pkd2MC8m($Ajkd<NOKlriwoN6r%uNQxC9KJs4OD2gwk>F~j4Nuwg%s6=VVPRk*0$7ZRR#i!Shcc>Y}J@jhM-mo*s!*i*0iR>SlE@UTSkI0Z5Gyo)NP=sflZo?MPQ<~QLAl~Hq_Ww)XEz*V8t~G#@j_DMzNwQjR~|{6^g;4wl*x9BU&}FMH>-OShZsn8)(`rSejzmHpaDrlGr4qt*Mo5W<`RbiA^@rjG9%Uh^lOoSvJiIt&L)|Y_n4nRitLD!idq5v{YJEfonAxOf?BBV`-~Kq}s(6O+}+(**3PtinRrbGc6V|w%J>4STLp;TWMCUsf?|eMpI@|v5cXqg(#wu#;C20S}l!YO|(_EHZhH>7>ibm42iH?OkzuGYNKVes>KQkWsymcD={lr*eQ)FY*u2n#D<D38a9opG^7=ctrj&Eg)<eIENM|&Hi|;qRWi_4G{}-NDUefEv8c6>EMUx{#bVG^M$w~fS~j(UO|htzO(CNbETxTNlz|~Ni&1N6m{~QgCZekrGz$?$wouWFA*QGpN~V~Us9MZZRwxyTOA$sJZM0Qu1#3ptOvP(SD9XZ?6GV)`sMuBtZL?~@O|V;Rp=~8twV<|&$r`O1#<d2~7TGn5EwY;{Qv$FG#Hei4+ZwPGFxs1HV+k^htf58~OqRyVHfq9#)KRr#5^GXRX2nWu3azHeYfD)TsJ2B0#@iaA)f%YLB~(_#ZLw`?VF{?!6jsbu!i82=)HbX&WsQw(8(@O9V;aWW8)^ou!i2U~D6G|`tZPO!1(da;Y9^7kEu&i%L~2SlQpu_bv2Co{TTr%bErD$$YRYX<Yeuwa#EDxWu~0@U2!^7A7>Xus8zzb=rj;<G8KTKpu+T+DDpaV+Dl{>p7K<AtGgcy$nV{N{nMtWi%810&Eh0sxjGBgQCV^!#5N2kXQ%qYLv~3kaOifIv#Zem?v}+k<Z4w643uxG_GibE5r5LEJA^@yHg#|>RZH82tOeM5QMPf3FNMdOjh|tW_V*pW6N-(NLvuIOBr6yo#ji#x!6_KbSn8h0vWhNzK6{OLStRk8jCdOn%lTolTNr^FvQd&zTps{KQ)XB2hOqF3+ma=V`Lb0+&!fK;iB86y+YATJkHpbCv3fQ)Sv{Y)Wre$MD&6Fr8)ta^_5;mf+sD(*Hw%a7xO3h6|n2@coNSehFDT$RLU||}Wq*kL8)MA>kSs2ERs!LN7QW`B#B-M&mHDIh1GMQRP+N@hewo@{SBNdISV2sSENdc&=&=r~~Em5hPV%tX1rX`APsA>unWSW7sTEkY<!mP_+i!{v%vuX=rwJT#*)uPL0O$IVpCT!M>T8vvVn6jp+X%vhaYF3S?r41WVDG4)akYvV_Swh&cv}|aFg)oF>)KnBkSxpNn1&YlvC8WtoqeYQ1sI?|7K~bXEwxX&nVzn4Dfon9%(xj6FjT*MbiYq0x45Lv^i7R1Hv9{RSizQk$wHmBz8)C++6l-eJ4XhTi1!SbLRM||+O^Vr(w$Or>su?n+B$O0OY*x`)HAdDLsM9lS*%GR3vqVL#S#3qMOi`q!B#jEt%Ci(TFlB5t7*h=mV#TW2q-+IkVzow#8ZEIF)Rx*QN-SixfT}ELlWmGM8)h1r8ra&Bqa>!-tz_Fpsg|=6Hf5xZV`U`UBS=J9Vzd#qR$`5m!7LS<D+*@X)@myjrHxo9Dn>GxWo@!R(kp5eHL9#KtXi>bjg}^wvTRndP^Fn|Nt0TGC6ZFvWfLv4OG?_!X2z2wnXH>pv5lgQ8rnA2B(}E3u$vaKD5l722`Xi#T8l8&mX%6YEgEGL5iLO`vrVlil378dG)lI{%UHDrpslQsS&+#>m9mYk8Z9!-nl{UAEL2sEsHoQ1h>b-inpVh|t70)~BU+7Y8cayCBC%Am&5dN3)og4Ow$QdH(AHvUGHA6K64GfRp+%WADlM2TMX+mSO`}Gm5unj&G+|RwM2!fhLuMlkf+DPy8fa-G7G$#!G&X>yOtMj8(nL&ABvy@$s+z`XQB+elW@5=~GDreNC1Xai5uuYzg<_EziBmSlpiE+Bv{horQVpX~5n5=J&>1wfqiRhy);4O5lB$gm!oX2z(wHJajYAfe4NzK`Y(qp<LaP>~Q4);R7?UX*QDYkzrA<VjQL&j?O%h2U$r5U%BSw}<q_mMu2BeB<G^M1dhBPTA$&xlKlw(Q_C;@?*sxVCng_P1%g`yOuhLakiqS{K(CSu81MGDInC1f$8w3{fjv`nItWuY?0WiXbFu#-z>iI$d{6llpdiW?M`kkp$K2uo0+Q!_?n5ZQug(weL+#72u2%+aXW+hbK0F^fs5l#Mi)$}(+HsT9Q6G|^c!8(_3zVTjnpqLWa;2@Rsn0?8#=Hp-Ne%NC-GHjOk{tST`;YevNw#A;Gh&8o3R%ri{c8w)J9jT8|ks5C?nShgz+Z3!(kg<4irm{!fPl*MhV7TDWGMI>!(&9GZ+n_C9V(Nu^rn^|N<lub#s6j~9OHj>e?ZAP^kqOnn9Z6j=Ds%aJqq+payu(U>4P?pkLQMQ;GNw9?i)~2c?tuO@{fT9XYO$D%+GTU0lDy1l+L`Aj(TWHV}XsFo6w1u|Ov}&q?#j9eOSZc#qjH7F5l2a+QGi3!DnwY4zA!;_6Vr(%a$h4%QSd?RAgu^K%HKSNlV5mVW8Z9M8#;8qJDAki`M#F8jtd`oC(hAs?Rv9BvG}{`{Xss};Y?Vx-W=Sl@L`E@<8)7RXDA}foOlI0^5iJC1D8{j5)uN*fEU=X}r7K}fkytjwwozu-5v@~eWUREBnvp@IEu(1LZL&ofG*~f4nXRK6TVksviZ&=B$fay*pq8|)QfW0Ysfe=$D;ruW#?fPCO|wMC+Zvg+Hq;t6jkSvuZHrneN(7W`MU@g_EU8LLO;}mA2(cAKjjBr$43<d2VT~~vqZY-fnhKay(v*cU34>U{D6GoJQAL)j*#$y|Y-revELtfcHJP!oMQUb@Mv@YvV#+2aGcY7lZL)?nHnB$0qiu>Pq_jqjjY&quXtJ2t)rtybs8%Z(D3b~sLd}~Nrp;^xV@0v8HjzfnEoiJ-#cLL<ZLqT%m{!|03T157n^A2NV8mM*z|oX6QACo6X{w6Jp_+;{sUXx<u~yS)BMmUANu;So5wW(S*wV~oYKqZ87Kqf4#G*!`F|`%3Y|Rvzme|@&M%u*^YKk;$*+yW7HkPrCkut>^tr0D>ZLvvMts8BM)}v-^1zDEH#gUM*n-nRi!h)76L`+o4Hj0Wg%1b0PS({=ujYSl+0>&+vL=BQDSPfG)r6eP0!LvY78%+di#T6AauvSWg4A88$OtRQEHjNsD+M`<3ZM9;Af;9@;C0HU>!)nZxHUSkz)KRU5X{AxLlAA`OC7NQ3Q&dqvwMLDMV6z0F5vIYd8)C(=X#h-BK}msOm@pv8fGpEdv`n;Z87UKC5Q@ZPp^3GS*vuv*m?Wsdilq`Z3vCpsMk^_1Z9-;|qSP5Gi30_*HY&#38d_^bW>XTzkhBWflE$G*rk2Y=si{c<30p?AYej8}sMa+}QCen`TE<BrqiHFcf(^BTu~JZ4v9wz-)NE~rAkB<et)p$RlA~=Q8X=Y{G@4}^)WRb&iVT%8Q!6$~h_JPyA}Cg)6g0NmWiuM8(XA#lj3EmeO%+8JG=V@GiAaeNBM}H}C21&)VA!BSiYSUPqeW=8#j#YH#!OhVDH=9ZQYHwAEi+(>BSe`k7}ld}Y+@+IpvE>fiw3o*sIg&$Rz)lnqEU>EDoO@OGf_s`N|ji}6{Mj>Bq)f%rbfw3Wt5X>Ov@!jqZTHGq9oC!Ax48UD;ok;u~ZvlX_XchVic8|A{1nkSc?TkV*ydBqhhE_Y*rIVP+DwgGEA7p#;pXBOEIcO87+Y*6BLk=LqiPE#z9f6DF~&sBMoMhND?+BNt&6h8Ksz#B7~wsrY32NY6>JmNJ2CMRHkU6WM(F@MlfkMklRRXkhVe#CP>0zK|&CkHkuGJl*u%J%xDQxTM{P45RE}*SZ32@3X>B8jUkxOk(4GTSQL`VOlX5d&?b!r4Inlc#i6O0OhmDTlOtq|2#F*^U@!?Hipipk&5fgKC=HT?gpELyMMQ;=pv=o9N);j$G?G{_Xxb)XOKLPsqhhfp8Ys&RN&#sZEW{udO)R3s%$rIL7_n<fi!u^eWQ~zDV$7o26sWK>8%a<lCW<W@NitR=D76UGYXz((D6OL#7R@G%u}s*FXo8IvX-hGZQYfre(I!o@g^Ep45@I$4v_{6M18CT^ZCDIRi&RFLteKQ*OJhc%Sk<<as0zZ3Sk!3CL=Z}ei)vD)WRplzXkw&W1X-qK35=N1M9_^*l8}`JYHG~X)K+4Q7%{CHG*n5c4Qv^Kl#@l2!$V-BQc?z!5LU^yF%d?<lOl~qv7(}~(=^IZBw0+9YZENfOv_6~uq4eE#>U1bM3W*cS|X&#V3{&zDA=|(DlAlnl8Y9F8q;KLsf=Y-*`}sZvNBr?3sG7&)&a6+ZH;PG7FJS|QKTwHQf3fM1PXUubFwDdOBOc9#<CHqq)D`96q3d*B+FQ%5<=NjqP8WZ#)`0)HtJ2PMJfpl%~+&1Wwatw3uf7wsSK+TsWL`1q$N~Z$Q7nhU}`F9MTs^k1z4joYcfqyC8Z|RqBd$}0)nKrfk9SM$zmqRZHqF&V;0FMmPQ24OerZ1MH^#kY8p1!p)(Scwk@L-XibJ#Ou{ym8nQ-<NY#cWHp-~lHHh0&R7^oDB5GN)W>~TqEJJ8$rlyGt7SlzEwA4#&V%8+K#<5x{O(xjXZM0TnHcdk*tXZhm(NS2U4WXL`7L-i_($Z2<O^j@ov{<BIQc<F!vp{77O|?i0TGDM)ZMH3=5f-VKBUD<WVxdr_G*UEan@y5Zseo7lM1*Z5B+*(+Axx@^87MUhZHA<!8)>3#w3}j;F+(hDmNv+yY;4UN8x@U7SxOqwlN!d$Mu7ubF{Py-DJEGMrlz8in<a^hO%%m6(AiNMVA2wqQw=cEYLWv*79`seRKUToY!ybfv0@2DV@(@q)RbFeYelPAwk=wc**1(@Yel1N8Z>CzMvBF;T8&Xbs>WJY3No`uV^uXpjawNlDGaHWD^(QOD>YWjWSa^W(J8QOsWzatRN6L+X|byepv3`MirBPKfm>8)wl$57tYcKuQDin57BQ`iTVjo<)s3uT+9O4aXtko+fk`QeV`QnDQ5Y??8$x1@U?8NjWrWEnOf+akjFvW{u$73|#LXs(lEo&*$yC`kmeLz2O_VlmMYfA;Xg1ZcM$pV!+iDnAv}mzWN<mD?icJavQ%z`O(lkVws5Y%Fk|mX!C^WKKw$#CtH8W8_QnfIxm5r+zLq(%n*)6m~KvQg(s;a`I#b(V|7_FEVO09(pVG`L}3fiX4g>5BU5p6|mlVu}lOKA$&O_j9SEo56#*tSVFDwfq7AePA46KXA@+6|RWq-|E%qiY*Q8&PDoDoWa;Sk}d8(Wu7MMHN!Avl&Tkn5;6k%_f=+sx2i*QEXzZY7ENQH8PuNHq4Znt1B9e3514L*2d9Twya{-i$#G=WVM5A#4Vt<q^*%`7R1<vQxwgLD_X{;D-A#?lvXLRt8COZQxu|#jM8OeR>ihW5^AGXDrA<?s3Al{Qh`(}NwyZUj6_h{nAL)tDV9d1YS^}@+Oci6i$xj>Nn2u#wXs39BBo`6G`34-lC^Cr*sQ{a3shSat*TbQs<tHBgHmmZ(uOwLHDb{cw#}7|i5iN<BH5DL2@R;)u&mftD>hM$l5HCnYHU>5HY(b)Em%s{jkIX16%_%f*)5`|GDf7R(Tx?2tZlK9v5KQ$F=<M+DVr6WHDZQrlSM>r8phc%i(tv5q*GR9Y+{+U2Gxv~%3)bqm76s)D`_Q!sy5m!jZvuzHpaAAv}m=9RwC3|+A*yrq}vo^#k55mY-HOSi*0OCjT*65HMJ(y6{}{ZDA=G;vbGi^CM;5;5N$NHijzqMkrkQ}+BFsu!UQF(iDbkWP}&qos}_w$(n$!E!6jn_MQyRPZEa~|H8xWe46Mr8s|pRU%M}*dDyXs>7TXZoB-vIYT1g2Qidrb4N)i?-w#cQD#@aPuHLVeuY+FsCsx3v5*zV~zG*&ehszYih#-zogQewj@N{dixH56k}8wA>kHJd_K#5N-BT+t?yEgCVSTSZZ_n{1ZYqBPC2RikLj3c{OdGKw0Rifm$-B-uq~R%+FoD`v%N%&cZpWo?F`ie@RTHD)Vfm?^6^rp#4Z(nf-{9Jer<B4DbuHl|i20hDap6gFxxu|buYMk@syVzy>0D2ocKMKdU+R!AFdLA7kAHB$pMF|#!oW+=v{V=F;6s<xnQwq<M;u}NiPQe;dvn{AV8ShWdiEm<H+)l*=kiddS(jTMwAV6}=g8)YI&$y(YqwW5nwHrAsXGit@Cq)I4@L~CS>YZ@|<w#j1@*&7y2Orp?Wq^1<wiZwGCL5kUxv6Y%zD-4irt1+^+)vRLHq?EKW8MU-ovQ0&5H<8m(MH+_2t+o}hSO%=j6<EM!ZMGD_K}{uW+beCP4Om*L6j4I4LV(iSVzq55ZK!4|5>_>fY7<!4)MG`pD_~Nwu_{vv*fn7)Z8kQkwJMt^*eF_KVOg*%Gb=K)WU#VRVKtSu(OS@KC9IheMYS5SV`4V3t5FSUg<#5TQ^}na)k!xdbX8?$8jMyIvn`_91#FXQm9ZtWYStNPwkRTtR@kh=YME*^7S?7h7{ra3)QH(*LnxDMR9LO5)@EX`QzeX6(kY6zji}W|qZP1PqgahhDOpMiGPZ2g%|xxWv_-1Hw$?4FEp8o(t);R`+6|V%wk0j9O`^4pp|DoUwg%Z5ifS=fYAYzp*z$C3Of_t+ws{>Dh843lF{s+LFrl)>ss#{{tZfn!Z6ullCPOAeBoNG+fhsBt6(E+915hT$lSC!6Mx@I~p(4pi14e+LhGmMznUvcFNo5d$K-nphK^h2@8WPeGqZ=y{(Ina|mMbGML8A$=8K`ZVMmC^km||prLlP2_%Q0gW8pgpzie!WuG-eq?L8UST1dyatCL>X-h6yYc4KSN*SgT^TOER-H6cp6OZI!4fZ9`VsNhpP3WfNG{sI1C0Xs}Uji!h?av7=d|EvS$wq(v>2rBSfS1k%D%Q4>;FO*Ya|w33xYrqzU5qLFNf%xh7G3lf@|nJP62hD%XlDp@wPS|p?zXk|sT1&GRE6CjeCMNuR&k|PE!7?{Y=Wicemh|nR3#8$?}wkVo`t7BGWEp3{OShQ?fjifaesKRYjRg#SnvR0s`B8(8WNH#Dj1q3o!*_&yTBEuMBk|@<0DANfdGf^0%p%!CgsE}o7#+1pUDQy{%s~Ia%h_nQi2CP`MGLnLpr3G4ogqT|ptg9lmt)!`jHIW+;QK>bts*049B-&|dObi<-jcBcin$t9yZ6z}ilUglRg4-pjmZEA6HpZzoSlYyu24)b=lFgB^QKMqiMp-trYZTE?MvX?=i&Z39Wwjb+(Q47Q0-+GIF{@^gvJ{z3lFJI1TVl4O6=5y5(Y3K#C9NcA5eX#KNl~Gb8Z8uPsH|-vv|CuwWKE1)63G@TFfkQsQ*Eu2R5BryS!F;(WosK~kw~SJMX1)GfkkFSRU}$!YHgH;k)~QTM8bxQ$WgXRrfr#2O=vA_YQr_C*sMfpW-+T9B^t${3XEk2nKGE9l_N0Cl&qT~Bx6XLTNNgm3{X^1MVVAW5=EMfO^Q*LL5L=RWhf$qv7*gHWNAhwN(ji!EHg4Jl*CAcV2sVIOqwP{VH;~8q@sk45|LveOrlWKOe#nb2&xj*X(U-pHKHpaP@^c-6^%u)sx@GRhT6t0A+{<jQM449i56J_BFLu9+_y}c65ACeiXoV+LQRE538JXkSz~0$31lWVq^O8#2H3WU(KORc(kf{)RyCB?(?v{SO=htcrm<^C+^(BRpxTT@R!w5iTHM^ljH?>0lUqemV%V!=P#ZFB4K;?uDGEr*MMTYPmccSAW{50FMH-UA$jdM_Xt4&&Q8F;YDqA&-rZk$FL8yU7F==T*RBdTwQJQLDGe*+Pu(UEvCSqcuirY|WDvcFs4I3s(EwE9HMrE@~VTnzPNk(j=Qq62yHpa%SM%yz@m1bEin9_)vSu<oXRMoR0VrGW6rc`DUnrxXwveOxb6lIi@B(qS$Atsi{N^ERK&07s^Ng8HLXeii|WF~BCEoN4uZH=KcSxuCnlM$FnrJ_+ynImLOY(`?pd#;tD!x>T<HKHp<&`4y&L`fK@mtlybA|nx!DoX_sQAtroQ)MzoHs&iO7{pRmq#+V8(4hrh?{|5Y2$qZ*n_FnsY?ESUkp>eO0JAJ=Hc2RoDWWlCk+7sBnG*~VOp^-Cu_PkcgJzW@Q8R4`Or)`FZAK=|L1xlcXhy{bq)H?-3JNP4Dr}-iBT2EMjjUqPtp!6ehD5YvqgxvlW>^xagF`lEEsd&Ss%C;q3AAF^RK|m3ElA63RTg1wCfZF}*tRuft%``ok%X2t6@{2X7RIHlN{WgrM$&DBsy5ojHfDq<qKanGqP7i<6E-Rcv4W!1n*>o4Hlr9xBO!*GMj|$=ZBeSWF%TkRH5Q6Q+f1u0j7HK{H4<tvfilu%CKO)k<Z6OQ$tW3y$ux+fNdU})W^E~wDPfd~m>Ozih@cRND+Pvaqe)Ssq03h+ib`Ncgh-(UTO~%+RBFcB$+5I;gh;Ygv9%S9T9RdsT-HNsF(8{-n^t3OTQgG?f|v}o6}1hmjf&PGZ5GHzt+1O>ZKG>a$bl^&TM;J3RJMq!*qX*EKq|1NP^uNS${S^Dn#F1;qbyR{nqo4`DKZMtRkUkul*}fIDy*o>WwT5~WRhwM3bxX%EU<<(qS|dusMT9CjMg(S*#%KaR5HX(u`#h`N-0LcNf=2iP%%w4NlMXbA~r^nh$O>pnnub>AS)TRFsfTh%V<(VS}RK_EM^U`F(#xol%^AGHIfZYnMBaG*`<WVt+g_UP`0L6RMf?=rlDDBO(xV?r3@1YAu>u*SraNLCNn73(JZo*s!XA3i7~OZ1t^jrwoMS4*()GHl*uzl8jEQtgsBNDCXyLw#7Lq=GLj8LNQp^WHm2JPGLo31R*+;PWu;M3sx7QlqA|4<42d?ewNX){R*P8JO|c~<WC<-Tt5q3W6|%4^X05g<m~1F)O4>G**dt+6SSqt9*rOShgJV-{%2OLQ)|OFaWeE+6OJ>GY%Vla%DVbWasWU*6Y+0G5D=iyRNm?yfu^QGBG}bMs){U%EZB{E5jbxfugK3$iGiI!sQ)O+jtckR3RVl2tDVS?(8jXuuD`=|~hG{Hi2Fk-~8!HCN!&WsmDS;+zlQj&=+O3VYv8@%UBQZp_n?|&1n3StqO@wB%Vnme75ww(>V`e6zwyBK>#-^$*O<2*gv1=j?rrS`BRyKyKBC{DW7TDEB4Qy?s2|$x-ZAg|SO(ip7n%J$4qPDS7MX5tnTSl=-sR)La){Iz+(iCl3s92Jz7;TW6W>RZxS~XErwnbYZR<uoMHcMKlv1vA@Nu;rhZAp=)w1KQ`Fx1AFqOENh*_4S;RY|lo#WIT!6j~A{6fF@T(oI8QEf%91X3IsSnVFI@#@Lk@niVOQgvK^yvKo!Dj4M{GR>n}wtYvIbs>NGkm{w7e+BUJEibFLOtZK1qQ83x9j2kG#(^Ru%n<kW#S}ajwg2oyGGBG5ZBTEP{$s_`lMhuBe5s6eys8$IvXr`^REV9<yVuG+%j9N{$#e$`%*+8L2QAG;M+hA=;Cd8XiNwq-Pw3{{-*3w484W(0N8&fb=Y7DZ1vXv`rqZ?9~%&n<LGDcX|t+XuJQZ!aHQLLy@W>Z;`7Pi@GDFvF$nwes#q{XRhY>QPJMv{zeS1!Ufwvekv+fbE2TN#^dQL=%yrfiW$R?Ny-Y(|Z?qZ<{AMQTl@VzrBCt%a;gHi~SOuol#-Wmd?WY;8uuP*GbpH8TpsYTIhe*jB+t#Mr8BRaVe!N^KRaTO?a1$y+V7VzL%eQCYG~)KNu}%S{_JSjCN|Bx*{NV$C6<HrTb0BP5xdG}9!dNoEk!5@l#=NTnMg5mGB_8CJG{YRU^q3TZaQHdZS^v{aHsXtlL6sU<Oqstt-@vK6Cj$`oZ-G*twc+Qy?`$+0yW(N(EL!WCO4$+kAxO$BHojTVeFZAQawMwGTKi&)q-lPs$<5^6TA(po4DRg%pmmc^jbsU#Sp8rH>OkVs~jlA|#N3<DCCO=Q+f43f%8ip{7pv5L!SS(PTE6x78sq!vuAAfy>lMM_Fcpo<w~+Z$q<49dpTjMbvlT1!PS7@AQsEVd1zF{q@eDG?PIY^iNf4BBloQL0oWsZAz{C{`lWX_F;sCR)oCC8i2k7G-QhDX7I8R$`e{Nwq|%tY&CxjYiE%HcF-l*exZLMHVQT88CwyMWU>vHf=J<Q#NBtX)Pse6^&v^F|rd_O@>vAVQUtRZD`20qh_dvTGDG8#-OZfNQ$#dZLwmpqQ=Eivu$E3jkXI(v|CZJl8Uy)wG@SeQCPM%qS>gzBVk4;*i_q8fXt0$t8I#lT8(YCD{X}uSz3_`6A7ZMtZQP{i#0$i1kp7$MwN|~35~GIl-R-|Y-(88#T6{twrrLS7|l&>Dz&MG*eg)1O|&AVrq(Ts2rN~$WU{C>tgW)sRutK_8nCQt*_MeI%%p8gO)^N-YBZ9SVm7AHShQp|GZ8IJ#E2SXQM883BGIOn%VN<*mSt^}7K=nCs2D{inN1R*p`xNdlTd3FjY3*28c0Z*T0$(c#BCZ2B}K7~vq^}c77{kaV{BS9%t%6&CW<V<3ejd_p)oWRENKy<1)?fM7KBhTFven22{T5*mW)XvGf63e$q8DbjaDj(nYJ~fBsC11D5Y%FTE$v1i%MxQYC#o+S+v%s%A{B-r6ML-7}jMnYG$OiR@q|HM2e9zn4;KJLYgC5NTM`FiK0xDNKCC7HIYSRj3l&dRwU9!6|-vFD;TCxCfSN<Dnmt<tjLKFwz9=Fwry&SBMMssVL~lqDvbt~iy1=`P}atlHnV2Q8%=F0vna-EEoj?GreM@;RjD*(n3W95HrBDNirZUdW?>|itSboEHmn$?%G+k3#H(tE&048cWZOpDNoH8qS&K!r3u9@jEMsaRXtp-VCd+FQY9^AbP$f3dsHl{J%Or%9P?KWCLe>zn**26(N}>rRvSwvwiH)XgTWU>ap<`IWl2salfJr8;5u!3xOi>!hYBeUCS_aE#*33l7S}jdNt&OUxEt#xnri5xx)ta^|8I;Q*MM-3dn@nif+g3578#2XB8&+bgY8hFIX0?hMT1JZ!)GQ@oSur$$Y9^U%vf5TnO|`TsHdu|VVJ$YTl-j~-VPqCe)WsCav=*{jjjURj%9gZSKtZN$MWwMMWLju8wV0`7TQ<}-rnF^+qexpa#*(6D+ibIGrArKpEv;cqiWQo+wh=QkO)5>J6K1MoH4Tlan24ojL>5*ts!ggkNRwL@v8dFh)fytrK@u&p#MLo2u^UYc*@UA|YK<DPvqZLyu_?AKu&l#Y(%4pN*x5r?(Tx_gGRE6$2B|jLO<1+GTTO(9Hj7xTYzZ+V8Cw#qMx$-5MH^VHwi3~_Oe-=g8kuE{Wg}3^CALtI6<LxB%T1a=N>+jvAyP?VDJhAe87ZSh1W|()K*o_tOEo62RLQ29v?*A%jF_UdiDr~$qhJjt$&D~EQH;u#O(dygY*-~TXvW$$#bnlvv{s;DQE9PFqA9g#4NPG&ZKEnN6=PvcS+H9g+HEYFih?Uyvs7biVrgX4WoB8X(FtgZ*{m$VYZ{FkVv@!*wKa;G*hH9=*v(00Dpah=tU_Z+sKtv(5+*dtvXP5KWwBtbnMQ3wERthwhS@4g2_&hBGB$%kvkMiWnl&h+RF$EDwKl~W6E?=OshUluYG{K(Q*3Q0BCN@bRAFYcZK;tW%^H-(%7|M<fn^F}WKn4*L8A<;5u;RUD_CZfwNzrUl8v^bWHl9uY|Sz%OKUYTK~$xQX{C_R&7#_kqhg7ZN`abaDAAJ}GR2b{D2)*UDlr8uw#i1eq)kTJuxwSLRbwk{iWoFawyN17TNJIcV60XdmbTeR5SwK)GPZ4%j5RY_U@5l6rlxI51#Oy!psZ0?+iKexTN`RC2Fk{5EsD*O6@_NinOd6)Y$=$g$_=zs3T0LppvzL*6^vsuR;096qiQXzWh9MFD2o(Hs>Zgc3~j4bHf<`*H4RB@Es0H%sj{e5vIfbpGPcbjOfpz%8AjQeL0N@1!&ccXv4*8pv@NZhNM;trtw;)CwpA&aO|*kkZtl&BZGyJS+N&EHnt@EL)WYuA4z_AG%~`rSQkxBs+Jj_UDr;G_SlUu$B%?K~%xNZSP}37Eu^A|&6`I;M)>K+;MQLa$2#Z@4W@B4P8mXF17{gfD)K+3-lWAy@EWpfKEmeb5QB`EoL8=Xsqgp8_wAqVg7=e_@YBEODvNIbRl#@uB%+(qwwu%i!LAEjtw3Z`jO|Z6V4I08iQb27cQd%H}YE7EWNn$D$X&E(1vqCMBw%H3}A!v<j4Q*LOY+G4o#RZvLV7AnzGi+;OnHnlFSWwl9){Oy6HE7t@(YB*OwX~tERBI6ysI|7#h>DbK$%_ivmX<b?Hd|4nESgD-Boie-noUNc!%bTvYh=<i#cMRuRx4Q2jM_+OrJ1w<3dS-hrDC-h#jTB_Y=Tl!iG-_UjG!qg6C^UwQ&KijG)B}$$*N-*B~3w0O;NLDn#RTo6jafYNvLKKS}B`JCaQ}t%?&0bW<sRel*x^(WV13=i6I$aqSGpkCdFWi#@d34HHjjkwi{IqHjJYS8cdObq{7hJF|3FHi&CR&OAx3k8D*1Ltk|r?n@KW&#Zp=}6w#6`7~2fk+BURMsLhia5vyXLOqAP8XtvQ*Xw;i#h}5;LEL53D6j^N4YgRN+i)KJkq=4GAnv9!dpwYICTNa|NMz+|aYhpIEX4uIh1x2wclEJoWv9^h3)f$Xc(wb`~OB%~Y(XB>mL1k?~D`6z6Xqu8{(o-ZNsbsb`lPC!@Qd?q3(`>bf*sZau(M41gLu?{pn@Z6Z8!{_RDHJjirCDuE!3tC@T3aZ!n^p#OyzU2*%tb6~6{0PcGZe{Ek!ej~HKr|@M3UA`l2BNgkP8z<Gby1U85lxR){byUF^NScq-e=mNlg)}B{LK@Sw<q7GcquSl1V8;3YDUXschLHw3=xev9v~#maLQ-EW(*e%(R556q7WY6dPojW~^#9*fAwBv}UqFWkzbvXlhVnHf5=)nUqG2wrf!;SU{zOCR!HFN>!Q@O{SV;V8Y2EDHzI&M41f}A!KU_nHp45z-FQ{%2teGj95f4Wu&51%F>kqS+f*TGA2@!7?_h~NK;B$Nli>zNXA-<QrVPd3JppKQqr0OO^LB6VKUiN*qa!PW=diyi4;MkXjGLM0Fz{BrV@i8W&%`_5YlW*CUWN1+GLd34I*r6<#IHNZFgL<M!+K6u0|+CK(v63nIk}$#@G#w9Njh{16d-N(Mqt0P*&Pil(D6;TPt9&5nC-|Wi^(HuqLruNHP_gN*RosA~KDQs4axiQM;>#DWMsnG|9HvmZVWO(PK!a!!|5xB9fYjlF=(@fWiwDMpDUQF`_Fbv?a8rHi=f&$+pI}${9_Vt&D00D{RcB$t6Pykt)nZve^>Nd$(0oiKcC%GB%j8Ce31MQHVCy)FMH%Y^==1VOf|8+9PF*vsjv$Wn#puGQuTmNuoweWlKv)n%JvpEsZve#gbS^7PO{;Eex2lBDJ*CnHt(Hrc9`jN+>C<kp_~5vRcJyQpzc*mNKJRW;ASUjkTInYcoW$W{QeiB(1Wtqiv|x+ZwbK#xa{sgi?^m85ON78Cz_K4I^P$u~OS*8knHd3RW7hvZ{i~j8kHwgHfz$mMvl}BvNf-Qd-#5tTxrQ6m3IdvXqlX(Xm#gBx@QJWUR9@8l!C(Nwo&0FxDw(nWDCmHb#ur)|qA&3PhV0)X}S9piPpoTPteQF^R22)U??q)iSn-)uPo#1y!;|R<zkeK+Rcd){7G|n%hBbs%axu+K}4T%@G@HG>q0%(-zv+Wu_#>qhu6TVQpI*H6+-qj7Ec4fts0FmRl=oQEjE7TQwM)D;cRNiEC!4P?4HO2_>;oZK<|NhLW}l#bULzTG~q%nVPY(u|}q9+JQ}*RBa1oN^L1t!Xs5_v2AFOZ8XaoT5V017NQADY%6MFZCO^-u{8=Mv9nFFXrxP6tZ3HSfs<@yQ)JM@gc~T0Dv>HslWfW)pqgPKHl{%qnJpS)RH%?<Ss0s1WPrv@gi<n%jTIuq(M*)43PvLkMHoqCP>}{Uh_be%8bMIDn<kQyjcB4oB}|HDStPV1n5{`zvqG(nGg!uIkxf>lX2C$M7Fk)AAh20fl7^~8NwtlQtlMo(U~4SW+SszzwxFyOnJ`;fm9m3oTWXD#n6Y7Ev?!*-TEkeR)nwUJO<Jhf5p5(`TG?%iv88P#v@IhhqS-}>GFnS!%@bowY|6HXtw9iIw%VGSOBJyN8K%)nVP;K}W+-AN+F7ZnVzIU&volDw1&x`a#cXQIsftq?W^AK1pp#i;vWh5HSwg7FHMSYHm1MToN)TzbEmcvpY(=(68MckAR?%7mQDbV>nucm^sA8ton@u)S*r^pMv>|M;YTIo^4TTcIwl!_F4TWHuY*Nh%RGTu}TUH4*mS(gOF<EVuicFTtiLH`S8e2hHBua@C7KYNyrkdK;#9M74TDHZO%_3MbhASnrGgCIkt4!2vNJ+J8T8t|im{Th;OvX^mNrp0pZ9v-#A}q+WOv!1rHe^Z&(WHqfO&cbfZDom5MNDGbK%urOh7lCf#$^c^6l*qGO`2_+NvjssmaIZ%WfieOg|)RSMv*YpHDcCOtQ#9!Ak@a0si~Q0wWOg<jG;_I0xM|IwHVDtrkb@PZ3J6LMU7dhmdr^N8)7nqRF#m8DH~HwMFnFfR!oMpOp!`c5@TAlZLw{v(32=wsx7e=hS)7p3Zl|!7F$x$TFW6q%8X<+sA#QewM@;bG=pX%Dzc)a+S0PI48$5OjMi;h+Dj3wmLeNO'
    b')@*BOD3)4dHAJ%63sPH5HjGU*7K<Be&76^IB3W%lD7Cb+WwAw)m60<j*0d{41Ofs?g)<oz63ZzPL^f$G#-b!Z4AC^ki%2vCqe^Kcf~cm3f@*7GvQ{>!sWiw@u?EEyQewrif<&qyBHEI(X4(czBHJ>VmMo;k+B9oWQ)nA9Y_$av7Obl!Ak`T*X|P)njblqTvYJyyrfo);n!_?krpVT8lqQPBtW?d4D;i8jrjnIuX4_20qK!tzrfUc`YNJNR$unv#7ReS;+ES3QAxyDRNk+vcB#dlWGz1YFB!Om{kTW$YFd7MpHbQ{NNl7UbXrUS_Sk}T(2DEKsFsN)58Vp52GAd<|EMhTeqbAX$tea6JS`1o^wl!m9rcz@T4UCXQkfu>!w96?dQ&L1KiWotQ2BZ`*381lonJ^58b=j6(-DpzV5h)~T7(tXWL264d*)?f4HnCfqRyN$*8%m>O)`=lajj)uFm5s7gTJG)L(W_8xieOeXY}nmw*wi};TU8d)ZAGzbZ0*@7)+)9tw!mu|v6F0KB7tg|Z7im>nGtG)*eqaDqeYpc8x|tOXy&&JY(|Z0HbSJR+~jDBMvGdpYeuoFQL3?9XvKsQrL;+`TN_nY&5f4EixmNq$yOq*7R9vzwuvgET8(QZjT%d3Hj%Q-HL0~rX4E3K*wIN9VAUGiU}z$0G;3`YtXeGrsy4K<1Z`NbTWyV4+YLhnX4<i`g;ASjWi~|GrCU@hVHVL#ZLF1JY>|saijA7e+FLVFBnr)%wJSEtXfd{oZM2YRv_Y++#;S_YZK{o;(Q9l1Os3kIO}0}pKvv0ZsMae)LP1s=0#%qrg0{@84MuEM3ffl5vRc8kirE&`3d~bg3ntXrTQ(`MHUm~7rkc^K8)Vi-(QJmzs#_&n5p0_%(P-6JH6<3PrX+2uF|3*~tx^cYgAyiERA9`Ok{X~Hi743H8#a_7OhAewX)T#5EhYm>R8e9zgsLktWJZe++DS&iCT3uUO=DwdKxJX3)=j9Y#??hhY>AhbLuDdmi9ESGw&jWqX^}{>5*dt<CW{1$Y??%jrHx{wqYR*=kcg=@8pLXiCNZdsGDx71h{$RR$)HUXRHdmCV`F42lS6GACPcPbs7Yo^N}CNt8!}}Gv7<zVlE&2<(ONYY*xO=@V`436h}hOBtXQ&Q(OVm0v83Bd0YZ&KHDJ+W6}6%<w%IC6ZD=)$(XA#zHnAIE(LsxBYP49O#cd|q*wM8XsI5keV-_lcqiT$rlNvP}U@D3%)S$7pjf&B<k+qGJYBePl28xoP*tHdn5@xc(5Rx!p*wrxt#<U9~Ac+!263U{qVvAzgF;qpi8HS}8QDQXODVkZbYBdHnlS)xcHW{W;C5>r@#Kn?>Ow@^@p^HK*5)u$bOhu11a*~lSQxj4}GD$Mq0T#fU8f6+#YDAeqNZ6@ns4`7rZK9@ZNTyW^%0fg|YhtklS~i1hYZ}pNOJh|bw#6G7qiTURG*VPZ4Uw_388K@W6pTpG2_#UHL<2#KDoCmrYY}3$Lc~(UjUvh$P*ZGcYJ|Z?s0!6ZYbmy-pw*d_!z*I2f?(F8MXd(L(XD8<gH@6>i(^`f7|UXdK~<AvG*D4vYAJ1yt6*(bVl|6s*dn&two#3W%}uo$g$UTKqOF$IR>4h?ZLz4eVzEZrjf#w0MT``oL91xCN+weYg{=}wVk>CPrBP`j&0|_kn$4ABlo}|i8n&#XZChmwRt0Tr!4lDCBoU@<jE07r5SXJ$WXMWkn9O9T1cpo*t3@)_N*NP2BF5Gz)|HDCW?5NFNv%SF(85w$5X6wnNwUbWNm#72Bw&O@ridWLgc-1zHX~VRv1v`JF>P%dS}atUG-|fPOp|30D<xY)VzyIM+E=@Vu-erY*gAK1*E_pJRYF^BMjDtEw#`PN%e3omuHB1mcIBFe$Qx5>OJ*@mLnzFu*@`t_&7)gvSjAY|THNJCY-vs1!Q{=;DO$4>#%vo>t(wtn5v(I>Z7XJA^4&6qQQg?pv9)Dv#^sA`&C6W2%*3WPHO36-MHJebQ#st*p}H$kOxU2=K}^cpnOMTMG^s|WYTAINrZ&x6YTXWkwJ@ehwpMI1nX4Ep0!G_rt*}wDhF00A#cb8KQIs(2b(pFh8+0?LS5DfoS(Ia}>uLd6wyau%hdCVXx-DC1?&_*7lD431p;xl@Rqa)@B{G{7*rRNw9cJjJR&|G46l8*#TPJbW5vny~1ezS}CdSh$)}jirp)^&ZE6r|fGbk%DO!8;tvE`e|S-RL(DC=&Hvpc!b*LQA;Rx3rUSmkYUoaE70Iao57t+g=OSZdOyOxTxdi>}7|${w|Mbe__7t7U90j@_bdA*#wNWOh3XWhT#PPQ+VDY>LEys?{bC8mlT*HdO=u7@(|^DXfMG!ft^`<gfrg|M&nfH&33|-tRrR-7~9uj-rdUZdt9Z)Tt>e>+iPvZgqD1J>K)s6u#PswBzh*(_dX>_0J%_w?d>)NKjMjHZ;+Yr76iHMLBAK0024Jpw7Uc3Rcv>015yVKmv*sC;$aj0)POZ6i^fZkPNg60YC~Xwmolc0)bUj0?{<m!6j7*8W`JqfY6kVgwRkl0!G#f)tFEP00O802>_CS03;|f3JX+?wrt8Kv9!$^00Bl+p;U~`R>rYZEkkC+4F=GVLWLzflh7p6At;J80!EZd8jKJm^+`mOdJ&K&q@qa}5Cu(2B9LSRZk?$_kxWw>vk5aan-wc2$|!BIN&zzjY;3V&w%YQmd2L=~umA%-hFKaA0iIe_A`k-P*;{j2+j5&_re+!}Y^k)TWj1d+vM(B%-dJ8*kwQrbh|16;DiGpHKHXscbMe){AO!WvG0_46*I$^Bw=~dZ50h$8HEn}?8#$t_mS*z9qfdC|h_qI=M5G8c2-c%)T)wZKz0Y3z`|Y@wj6qs=q>eXIY+*Ym@||=m6m+yc1HeMkvH+sUi8C`KP=bnO35NK%L2hONCfgux7D=p!%t|XnmOfsepXc1I|98G$Us&7Tdd^*^jjlFJC89NMIW1Cm4z_-6jCG%`{dnDAP;ZgYYBp0gred+RB#}s^>*oR=%31Y!gy|9_5hEfnQhybdSTW~bVJ*U(z1n5uoY$8q*f<fPG*_9qb3k88`K$scrx_g_m5R#7e_CYFs5V)5+G)I;l0fMrlc-j8y|&|{Z$vgBCG6WPWd_9-v6h-ei(1(;NVZ0l)uURQ4PYS^ND&zT&hLi@Hc6W9x&+_|Ar=f^l0b`*&1p~XdAd@_aWJ$xz>1=PfGaa-)|Or8xROD+2v5`O_Up_nuA<2UndT5}FsCpG8-L9&ASdfg|7|rlI;nCi3;Ca&7ClRVI!fekWoV&30T<X!i9Do~zII~D$ctI7{vb$OF3EsM%R~||)?)*XD|FcrkC2w*p(80xyA*<Mmzztp(dQveLCr2r8$))#?qVx$b%6I0D;Jx5(je<*5n!uT)~>UXF6{&q&LTD92D|O>&`8nr@#Bor#8)yT1zAk3^(k+gHt0-`73>L4?(9(T0}Gb`8}n;T4YIM8fOme^vEln)eYk{k8%#_DC8@u12ABjTpe+*xRE+N@G8o~U!bz1h(vUCS*#B(i@XT#J2^K6Me2XC<C;)*BSxZKnY?&)9S!J}#BWt%TR>NwcvXX5Z1YTdhR?5BeiuTjp%QZ51k7nQ0dPS>w!*9LcU~TP)LVh)bJb}*GRtA3P>y)XXz>N*ixuD4djF~C<@85EL;4y@U%ED`HZH)I)k=T{84{}lU${M092nuR(sU-Oz2C_qKfHu2~%sFb<qZHfZJ6j;HJ?frlZLuk`rF`9>tgW%Orphszimg58OhG|k&So5>a?UW)man_sFDXg}h#X;ggEmP51|nb!nh|Zaod`tU8f2MTY!dfOk|Hk2B8vnKtb_=2wJaicr#XNznX2v6LTW^48yDxZxZ<vDq}n01eqAawV~n_3ib?gRZ%#J{fi1LOP^vghIRhaJE<K?mglj<1+myxt<qF8MD+RsjcHrSSl)qqP`e^-fCdhr1XVPLQ$fOX@xy+VY5-4g7LP%EmKp@s`<{2@oTL%^#;b$HEuiilE1Ag=1Z36>!cd)Dx&#de^D6v?O0w_o-lZF-TC1+?AXWAhe?=lI|p(3xVfc|v*`J%5s*RG`>gL~)^f=Agg_R3_faSDFYN_V(_*H8SK`?f&)RSiV0|8;kT+7&-<->f01RG;Y~h$^2m?$wIf8TzWW##}-<AQ9t8OMZqQyp-$b!pN``ghU9ij=EpY<~v5@!GkUc)s&(ynm5w&y`yQPNm8Oxh059=m+VQz3dJNMz&5R-sy4us_i<W_7&Z%JD*SbIdAhrkv|Bc!BvP;qU}GXNMWRN`m-E>2ebe2ewp`{{KD;q)L8>gEqfwN`rrL(ZZGjminuUx}L(C2{iO<Was0$%}G-`twlGJlt+cRRaEtH#3wW^JiXf1Cwe8uKI`BmC%Z4Ye(?QKfcv9)c6p-n|JfvYyQs5Yvb64@oOZAjQLSki5%R@%0sE||Z6uj>r`)38u-%X>2{B@q#Rq_Kd``PYH6TVLK?_TpWtM#jpt(ac;y!uy$rzr4&j9hFfDxI!U3RI!Bqx7MJuyQeVc4cZ^R&2gFsAq5#BU8_IcDS^w}Ka3}!%+s&>9}j%h8&}q;npl<@Z#K7D)-{Q-U4-mZyHl*%(W@&BK&-8eS+ZZ}zaCw_Vlx~`_21rUqC-W+w=7p|?!C%25R*GHm-XggxEPH)W{(m`9c-lW`zyNO2o`Mn&IREEk4Yt^mva}%0(s_k8V|c=z*K`7Sx}nCoZ*4$KrbW#utFALN77EwEY$R|UB|ZpGtXbWf#A3lt8o;>dV$vxNpnG&+in6>tyfcHEggj<SGIeB2fz@<xBS#&dM;p}VrMh|!d(}jA&dv*ppvo1Ya1@Sr6MVqzLOA!9n>o8`BEXz5XRf0?uoS~Zo@ehLnoc)fhQ1vph8{W%rj&?MAm7~EbF5sjmZ_RFECIu6Lc@W7UU%S>R(5y;b*unF?9_{QTLnctky}HpB7P59p$3*76g3&mbcD*t;*i#Ta&ytdA2?Y2zg;GwqyY%7v0}J@Z~HI8eFkv_Gq=vNmi1naO!UjJj`ZBbRi^}Yy4$o77<|ik+#RHv3Bc0?an~Y{SaLQOxR7{xw(@JTOjDCXl*k3)8|K!$3dLn^X<<P2gD?i10nBydz;UY4+4U~QG%_d7DqDV&S|<kGrfK9c@qS@B0^?wmiStUkc`xX2TfjYTrR?2GZ*(Xs75eCSF#-AY_UYx$jJWpyEU$lXzgvo=wkrItuOQ2{l1D~qsY9@ggqn>+Bui<%IllBn-_rsuZD3|w$rO}d>&SAz2t#Axxe#){6&EUgoIfDJ;ReCDRH=cv@wq1Yk@DfbrIT8mCKGwC+9yN-u^7>0=64S%+-c!WRpotD;2Y9HKQg)nUfluVF{I?sS;9RYbKRzDr0QQF;=oLffN)%Nt<fhko>YqP=Su+a)m+#4(~GR*3*PG=@;Br@3Vu#82U(WvigPZAYq8GD8Y(?q{?bgOEOrkm9;ZbNhYQsb$OWwco=7GU?aw`7nW0e(n}RdiX>9g0&N(r6-KqAYh>8kHZxN;NQ*5t)kO`G89=PfO<9y1Q)ISnt%W{ynEgu$7ZOxfF+f-m8fL6zHqDeWv4t}zTU!uqQ)(vFO_8)#!L<WcY${Bw>u1@U$*3p*grd-Gl8VI=+O{<TMk$IZk}0&?YEx)yDr^?WZBu5_rnFYbTO_uUY@(YA6wOUWZAxvaOcQA!Yy-w+0tCOmCRdls$s3fGB&toChvLUn-t)6%ZCKx1L~U}2jQ%>?%Dk#Aqiq_Ei~fFf>G8&zL};E}6o+gqOv5c7Y|;@OOA#6R=2MI-1?pG~RthqvGxHAjL;1Ds@RDA4etXQmcU;|MghFf<ijuOUK%tfylVr&tpt2CnCMcCF<EF-`Fqx)`OC-%BB3UM6Ea`QPdClwdzBSPxuG<IfoZ#EE-^cmD_jZ}@Hzssw1kbIkHR4o_$iiHnZgBx`aMp8|jtUVDG)M|U3>hR)RGV6g#acz12F9(DD^pRjjM-S#nJiN(wvAh3WUN*xG5}R%wlzf<64MzNkr&Rj%8j0OvF5q4iIh?SQK2%GC8K1LG`1T_-gxu7aMY&NTMED|j7CLK8&GJpRHhn6tip>**(@lm7^Vtl@@93jWoFun#8%kaqNLiRRyNxavYMiej9Xzz5{iQs3X4%&6l)cvwT-cjt1E3yvs%oLZWNNSMxiaGDIMI~MYTk2tZf>LShh`*8rrO32BghtF=~n+#*;-xvTb8)MYf9@Rt;Jxt46V5Ed<_fipGeoipnWjO_sA6K&GJDw!>;-hE~dEDM;8zwze%s+i2RhD={H5RS|0yT8)i_wy6!YY*tOITQEqWOo6C1sL`se0jjVzbZ)Y|?lMDBl+Ag;Zko}JsMyu4m89Psv7!)2h%9O~8x&S8jBN(gRbtghRTfZ_NvyFEA~4JbjR_c{LnhNC2%#xh$~7}6wT)Stm@P#iMQm!=wvD3LsVLfwjcGvJLTWW^#?qS&ifsxuRU1gM+gPeKZ56XDZ5b%Rn{1|LtZj->Sf<sIZCh<4RcsV(K$C3CNj8czQMDT-Hj8DoR-<fIHHeF7DB3A8Nwr040^3nm#T060s~b_YYR1+et0sju%FLmfjLlh!Q()UzU{;N7jjLj<v9%L6(@hF(B8j%zD%j9#CbFAFEu=P!X;U`ZiZyK;Rbtr+Hrh6gv|B_L#cdT)wl>iPfY{X=RwydjEd?;jHdffm+Zv^cX4;B2HD<~chE^mhgh7jFwk(!4iZxMMf{kJ$Y-l#7ZB-bkwNY51EgKriM#i?WRyGPPk%o<{6-yM!1vOHduvQc?v_-L4h_q`)qeY`)#FUyflB*G|QDXvzQIsfZ(iNFaqgbj+&}?m}DmJoMv|1>$J)OVPt7NqXd$z5y)ip6qt9*veu%el4p<>$<Mx$(2v0EA<h{dB(Nm3!3yS>FuH!KQ9BCIin=HPQEpo0WaQag3G4*!=9N{keMpa_g~5~O6Lw9J|bD!#bb4Fx96q|GH7{Wl^8(#TCoAz4^M5S1rVvmI0%wH1lp>-L>M-+Kkby4XSrENgsMHlrC$v}~JVF=ED~q9oX;EweK!EgKmsv}(|6B?M72u|rTODVm!~jYgA6NRfz)QAWwM2+ajW7}nU;qiu^=)&kM8mNttOgH&cKRw<g4P?pX2-yRtzHqum9Wg3b!ZAR88DAlp72H4t-QL8XDnzL%Q4UKADp)S-NmGeaN3Y#jf#CEEiTS`rgM%9yTMY3(8+N#zBiqtg&QiW}b)LPiEmJPLtHDb|9HlU$dieXIErK?6lu~i9;Q#Qbr0ai!~8f<9*Fd%9xY*Dtwu|^{iwLu!Ots15l$uS8an<9-!%}j)*QAXQDnLq?htXVW0B}NI7Mky0iT9Bxz1j%bgv21O!ZK;^sCfL-0jYhGgAhn{w6%`v)ZDONrplT9BGgN5A8Y+`hWR_g$P(h1OSulo+V!^75RYuzpirCOrD++BUjfTh)qYzlwtVxuqp|+HxD;rT!Mk{EUHjPC##A_BdiZW4YDKu7Q$w8@UK-xqaLeOe9i(=a)YZ0_<jTKniV?<)2+ZNcx8jDF7vSgY?8zjwO)JBbLL?D)^t+BOZTE(<t(G?3SjT$JUC7BVeB{Y*rlqD=cnuysklvf%esv>7L{^`OxSxCENl|?Wz7ZGk*gbk(I1xW=7BFMIzO{&;ziELkuDcTfO8rvHYwv$n+Ha6888lcsUlSa{1jja%z5<75Xl(|g8im+KN{H0C0nfh;@?(K6`A#6pp@wW?V@~f8GOlUSOM4AdqY?{U<Bu2Fw+Zv*pTTLZ|(-x%I(V13Q8x|S1q$t|fD`=s$TS2mI4W(NZuvWurwh^$V#I>6i&8?KOjA>-FsfyGnP)5}Tvl<x^(^5&0+6`lAGDVUx7Ai6kvSNaXq_ZT6lu?ZeVvTAv7D^<rXxPzMwv$wC6;h%}VytQ^(pwC+m~Dz>Y*evWpjO(mS_+FMh>0y02)CVKfYV8mmWe7W7Q~t@5w>Ma*wR*%F{2Vx$kvL%u^QDIQK&ZBEu^$;RTkDIEMbv~sHSL%GaAyCF)gEQpurW2)f;WID{Z2R+AUa(uxn#R*w)c)sJ4x36=*SP%Gs!5vO`N|lQOnyh^RHF(YCB>8)%{vS&?Yg)=U-?MzI?-v9%3bH4LmZWSX&KTL@zsjTp5XMk=j~Wot<`NwkK=TM<T<X4QbEWo&91w#v3GlC6l?rqNcy+DM6I3T14jY6{ymZK;X{F{sovX4QeUrGp}3D;C8TttGP(D76_YLTec@Lk)uwBx4peQEiQqB9TfXYGyLQrIM0plw_ecDk&m1F&Ih;GR>kaY+9ogjcCJ4k`{v07Q%@vXxm27t(j_#u^Uq$q}i~nnnk1$K!rxw+eB@k*w)I-+eIL4L|VoIBE)JfwI#5Y#X(v%B*jT$$k7Fjl}QMcg;=px4O)%0qcYYtXxcGk!d0<qv9`&JM%pbKXsU~2QIevKv9?QXO(3Gi+X-W0tXPuCB^ym9q9mDuw!*e%Sq(<jv1k#bsI^F9*x59tWTp(I6wMh4vTZhuDO9B-Lej-ik|m9kD-3E1DK(>6Dp@IFs7TnN*u|w7mNi9$N;CpmRVIX!VP%vuHAos{MpH$xXf>)(pwv-fq>WgOMx$#?(+we7D<-sTXxNaVpw>-A7L6>yhHM42RxOETLA8w-#TcfhP*Jp!Hmp&t0!gK8Y*bW9v1rw$uu-<6n`#usNXlWANmw>b0chBuvY8`TlMs}l0G22s0?BF%QbiZ?>oV9gQi#;nY{=1BsWw?M$V*AK1`|_RO=Q7HArYpORTZeHWhEO~OqRtJL4=ILi`{(n!L@2=hO{hJY|6qGnX;DAXjDwJk)dzXb7M)3kK?-gE1Mckl(bqRv7;?OstrRzv8rq>S}n0dHA-m&NldMkX)Ljl!ZM6e7A;YM7|@{ErpcOZESAQSWvdecX#qCVYOu;SqiSrRpsdu&#cdU8Hls$`4HQ_`HbmAS$WWGz0yQ$0%_C&dtZ3E<sWU`|n9LdlrDUm<feP6yBuS-h5}{c}tQgy4Vkp*4uiCm%lR+>j)KRM`2?J@RsL7}hrZpO6B^gZ{O$C-Qtf7-JDy1p1TQv<#DX}6VNktPynX4wCjZv`Kiy4y{re-S@V2cK*#g-_UpeCk_R9guoSW6NKr6|KmrkOy6D+tyMQA-d}DpZLum?Tg|h?T7y8f|Q}M$#%JAqq@_Q7Sd22u)IHvkY1qA*LCP8Db%+hJm7lX-v|=A(d#<GL;HhvQ%Oi#fpWrB8nSesI*3;sZFBA092Hk7|5|CF`1=}Qc)X8CX{GRqN6f2%1~-TifU3xF_pH=)wURoT9RQYZDU0-g&QfOD5lFHX<Jihve`wcB8;}k*ol)RRViyLVw-J1h;5aED8(vB#<EGYRGAWDV$_Pm7{*alu#ptPO=yi8#E7w|ikb|hrFpq9G)M_pvL<bsR#QndX(-k)CeYBLZCggQT7jt9O<OZoY*r<#rA20KsHrW8ux&<7qZ&4oNK{11ijb(*Ek#5cq||L&5o(sBSj-heDm2XvF<T*)f{|pF*2HZ#+A*@k*_vXcBMlQIwUi*DjcOxpjg4ubhFOhDW+KV828(I7ji{q-Y-q|+wHB?Sv}mo8k%_TbX{efEN)5JYGb<F9GDM6j76w$+GRYKd(>5k;28ANFN>d4<N|4sHY+8wy#bT{RsIjWXh}tczO^VG$X4xjJ%t+F$7Nc5CZ4)t77%0??u*^iwG)zVlNfQw@wl>je3shCDuitgFMk>b8Rkn>i-7Q$#M%yGB(N#&KK}3|uD7K1bjHPJC+Kp;9GL;w$778lRSu$;zzg^76G*+xdjfGZZjLO*9t&LRJqQelPsMa;HsM?ES(N-8SlTjs=L1MIRMy+cWELCG<s4<&WQwqYHVzF6<rqr>Gu~J1vFv+N`jbw^VqRLWj7RIb$F||h8Hq{lBLSjf&ts6!v+HAoHM93);X3GeOO9I)Vqh>%!sy2WoR?%p-HneSMwo0sHMQTYCEoQ7MR&2@{sMN?dv7)1FTH7T?MA{<>XxPT0tW^=ECMKF;EX}eSi)PDc+a{|P(QO#j8aC8uv29XTHG^AYSgI>*ZBWdb(Wtd1jaZCPjR9jDMO!kpijAp2tea@n6;xW81Zx`_nqrM(8j?XajLd~lVxcPu6|tjjL@iAkqDwJb8j3Y2YTB7p(o-=;WSJJRwxHUg*ez6A(Y7d{wN^IO1u(TyVkn|2GE{8Ph$=CPNXE2Ti9~3%7K+%76Eh<yYC@wWtt@1jNTXuWnpB%<nnILT$zo<<GAULiEJ7ABtrcJ>t*C7aVz#O)YDUDiqPD8pHc;B5Wj2&HD3Z}y$e>M{4K^f_%4KGf(nOZpRz|_3ripDB#Tqu50L_(>RK!Y?L|^T4!J?BD8jX`{Nko>6ShYs8D+a~3*sWtmwvDl?MXf_E7KtpRiHimT#gy9{MxiQ_Sc#OHS(=Q|6lyl2O%}5>Oo)UNL5nd)(TpigQMCpWX{#xg#8YN1l%W_+TQg|cEE{CBX`5CwR<UC&#j#b4kfw;HNd%cH&E3YD(!|;+Ws4G)HcY0)noP4ogGwoaDU7QUEeR`S15rd&hNLEqMv`PrfHN_cY?W!H8&X*dL}?00Xl!6uTL!c>G}Q}9W;HNsO(mwrw3KU7MHa=ep*3QP*s2+@sWMGyGHhmwDWWk(4UM+2Wh`uLnWaopmc(YpsIZ2tnvmNYYh+4IqgaMXurk>zV_Fkx*|M0dG?=Q@q+w05sv@yTps{E$R*hJrVxtz=t3?%KYAq3BpfYU~Y-t|(?<*87ZSA*Aq_9w>4@UUDH`TALYZj2!i6pcV3k=$%9I%R8WSn8d3}7INWi3%AR!~zEZR}fyu|*Xbwq?%L&U4M*o%7#vz4gkTnBdAZ0!%2%DOie<o0)aEyH25d{CUP+EQYq6$Xlu1HYafG>h*cN)Xj>!w=Jy+V%0(np^|3B6-<>YZL-j9Erm8jTF~vaRqmO~TJu`A#jJ+KQEOr|D=?s?22g6vsfyOHlxWms)rl;dMywH8X{e;N6`>ZIGHOk&Vl10%%3(=Z%(nX0xwKSmf~3?&(NSowTGvc%7}%{EtX875nxh)V+R=>|sbgg+wF0#aqhhd7+g6KWh&3~8QLLE~*xPC~R8}<>G+JqtHmWv_wu*yMiU<rEO>K&cMzxt~k+ox3tZPxW#>oY!O^DQ#MMk!bYAu<w43bGPLbhrJVoYsYMN(A}V`8vsHDt0(l^K<rR@hd>VL+vfCL)rAqBLTp+C`BiP>`%ptW#`OlNv|~83GBTSfHg0P};UNOEqfL%F$yMBT{WfLt6o;j5Jdu!(&!76&l7#H5(X2wxTGlku^mPHpQ`^+S)W|u^Uwu#?)I98)_|MQENsu=L!n3V%OxkK^Ux2_}i#$TE(n|GBj!{QK;6&sI+WRt8C1*vr@LrSPC^HwhLq{V6Bv@+FtwKZh-t-Z0WYgkY!U=#cIr=fUGNFSl-U=ZMw{sD9Qs-n^wkWlWaEa6it#+U6obZq}eHK3bs_0vJ}}-TT0s16>LRD(ru$fM#ZyiwylauY?{g&Dq9k4q^+exVH;9av0FiurYi)tYgH|_7^6*=(Xk6<HKdzVHk(RD)Ku2CvqeK>*+^EDrA)z<nVGd2jasp{{Z+dymQ)6|h>cjb$wjas2%<?gjfIP9HKNvyZH=)BQe$muv6ERA1q9NFOk|mp8%CxSMzm$LnVCRssKS`6Wvwa-1!H9mw3?EwirOtv8c`_H8ZgpnphA&J3mV#pnOak3)Z1pEma}R$P*5!z&|-^5+AV_H5o0JYkxbRLR@+fQR-zKv)NE?ltZZ7+W}{KHGMiS)%~`U5vuKT?HM1zTu~b&9MOK4rMW{8cg4=6jMT&|lrfs&3v5i5tW{rfkV^LO(t&LO)#-OZiTTrEJD`PcnMk@@}QZYj)#J0f&8WP$qh-tM&wTocPi&HcjqiQvxw8{$6s!BDeHi*X7VX;=kR=}G{ZL&61h)J3mg3(5`6qd%Qv_)+uv>Q=uTH6*jv}|lvF)*x=wu&vWu|;Urv1GD_*n&-z+cJvUnX;Q?u+381nzJix)JVZhYA~$ZH5Qe&)rKmD+J&)GX|zVcY&KC_OKoa`+OdtbjT;+OVzyRiw#M76V=FQ8dFLNzNBiZ^tSTe(rV2Ko#T=zo{x%lZdAOTRl{O_>#UyNmi&#yPg|MXB2->BvRBT1E-)_6QN!w*pTB))&t)|KP)hMg5rqGS57Qq796KWEhM7AqwO@iBClD0~tWLqeP$y-&mD6OC^Y&8tU6-qV=GbxSb&dF^yNwTR{!)DZ=ZAymK2(~3vY;3Al!i|EdwNbQ^rM==w*-f_DNZGd1J0f-}rT5<lmdq;|vr#R!H8V?Q0<#Ro3@dFxt3kCDvcEZ0yDE{erCP=c#%3u^l%pust1C5Tqi6AK$5~BAWdlabYKpCiwM*;s$$5hM)a;e_z@3yT-`D%$Uo}X*)eVJw!kvh%s#elg(y9%$M%zWUjj>cUpqAPYZAzlr0+!0!A+Q@H*|LhZwu%zi8zBvXA+RZ1BHAjglVMF|O4%c1BHE)?wT*0>WQ=QLZ6cP7Yf-JKB-LUe0BwqF)tIe;tkP;pRH!wJYZ0wt+N@fQ7SXY2wF#^xiq=Yzk%(=IlSw6GV$8B@8yU0&Z5pj)D`>5f)NP|<A&rX^sTL|onQIg@w3bb^4Js`Kw%I7rT8)w-wp5Z^DAkgJ(o{wiqS&%($XboIsKsVhrj;8O#-hfyqbUGcl^P2e+en&F)>C6qtt3Hh8(J-~vrVZhV5?xZi(;!}tkp)finBDJRBdFVZBezVDAZFmu~2BEVzNY*#!A((ZDO{uYa3KsBQ0q*+9NR;q{$YODj?BCH6=x(ZA>+=7NU){6%`R|XcHkMY*dA7CfYVN7Lu{HB8_8hRW_k)8!Ku>w3f)5NNlyLlGz(d*hIFGwToh{7SM$znHiXwRA|MjnX$4N3atr^wJ0frL5ZMdCA84n8k-o48dSoOQ!=WRv|AyyBDO7!n5AV6sL5@%s>4yMSk^LIYeuU~n<gtp#@It-)f&OJNjAkAO-#k0ErU|fGD_1EHYmu=N|lY0QZr;z1vH8_*i#x6t0<A0vokAgnyF2I)v>E;DBEbNi5p<rmYOzDYa1(SO^agM)fzP$8qv0hwW7A#Et6>rWG2Xsqiw2ItlLC_ETw|BnwC)!L6w-QH36w=YR#H$uxi$gYPK;HR<ewg)EbDjsW#giRBK|S!CJ<W17ebC4Q!i67L+Y&(Q4Yn%~+620VQTNDA|<SLabXzYeW{?V{KGwHnA455i~&1ZIaqhutw2ZO=PAT7LgXns|=RX38v9g0@&Kc8%UCfSgMU`%_zhaYh!3CF%n{;)S5!Y8MP+KHpR7#X*32xwliAODkLLDRgzN0i$!V@6G$qdlxamQ2$OA%l1&tuw$fUGHfV{MvSVnq7KxcdVm2)nWg51FWVBf}HA%IKwH1s^qDab`G>w{xlV;UXw1`t%HpWY46v)(3ZA?vCqgFAhWX+^D!J;&6t&MDLqA{%-Y?h>{Au?FoX*Nt-8mQZ7jcSb*jg6@&Dlrg7257d?Y_im3Q)1fKuvXSKNZFdA)+&lj*=7t>VKRcE*`cOoDM-^9p%G+ZS%qw5)*80PsH)htMQE&RTN@ZrgxQpA)io)lEV9_FCXGaGY-3|+sLZBgXt0{C7S$3_TN=f&QL$=`wTokI6EP;(wW%vgF_8>Jv|A-ZC5@~WN>GLrO-+SHqe3ZAvJ)DjiYjDn5mBlH$kSl8q}I@gwAGDbBUYrb7`CD;RBc-owIpqm3}}LbMr9bXD#o!yYA_bIDmKNop;4MdO*3r^5sYQ5mNgiX*_4!_iJKUc7}d6n6w*ZvskSH*ji}OXmPT6HqT1F|K}6MpDNV98n6inKS+z99V{M{~V%9@t6hbYD3~HjPD5^GMEJOvRjRj+BG+M^mtZQwtYGNg%l%x<fCWdI*h}kVcA%aRwNlB?SV;0FpiV7u(Ayz6#pr|&A%-W*SqY_(eQf;=SF-%h{CYaiRM6#+_rrSy*V5FL9C5%%s5+$@-B$~uQ8l|)nDNM<z(IuMJP&G706`HK5V`Vd27B(@IX;_Ml5W=i&v}}~ksEo|1kf=eM8pgGaV>C5|Z4{LjFqtJ5P?=znEfI~hLnv(~VNte<#XzJeYbGkijg2Un$Ym*(N;Fd~8I*}8qc$}qn3f_;Nn)T<DnQ8=qN1S1jF!bF(qy(YQDikmj8bILib4b%MXe;GD5A9$tzxAy1q{-qjRxAqtXmrq8nIe1voW;VQBAR$Y-BKI*dmD`X47hInoQc%YevdhNM@Cgp-G~Zq*^qBvK5vyR@7qDm~BQ#32SVbY*sN_GRC%8rrJ>^V=|(ll1jkAmeSH%5;Z{<(XdIgO$J(RO_Itr1teC=!mw<ut7U8zwxLamp-q}qsEZiEL})`qsYsf}j1rnQj7+N%NsStYlOkroTB5dy)Rv;sCRsBPl%gWFwWzhWiV<w8+Nj#41+q%nBW0^f*-30B&@G@tRAM%w);7dy(W<02uxcvWCZ&yyi)w0PB{db2Z7jyyGTTwL2CcDFMTMh4qgKJSvTdTItsq-y(X7L0RIQaZCeUp~ZBUH`Qc-P-Vz42xgtoPajca1jwu&?xV`8+M7%Nz<8ras=6|5Squ^QWAtX8NX+D(jYMzv5yYgCpks+Pvl7TZBKO{A-16_~B6nV8kFirTdpO12@jEu|$bsTA6#(il|?)XkK}*{f_4Y(m;ev9$%XluKnTl~US5t)vTO1zIvIHY*Bd%G)T^VM`W^WXQ>8tr0BJEfTh6vRas+OC%|@Z4?C+7?Vk@gBC2N*{W!^qP1#Ggl(F$6l_Xbjg%{GL28RonoA0el1(Eu6&jOc76l{>kk(dO+iOV%)e&1J$X01-F^tu=7^!B(VyLFd#->QD+bG)<Y7w<2rWTN4n^ldhZBUwRg-q3{MwV=5nq-t&5@|JMC9zT=X;ijT5hQ5X*$YvE(WKS{sIpRMgczE_wl-?1O{&(kMF^&X+O@W=w#vpR#Td<4Q*D_-gIX+`R*9ObTT-o~7}l8@Vq+<7MPWg;OJhkh7L05)EwxgbtVNS+QEj$1wu;FWlG!0+F{rG`X|$q+77ehrsI69`Xj;`xpxH(;u*R&|tY#|!)v;?+Vm6YtR5lZ2t7-z-vuIJZTCJ2;(P)~a*2P&iwX$nS48{!FZMCczl}%FH8WzQhWYx6W6_|}S%2sI_*wM6YY{e=ysWDcIOwmzDP$jb@ky&C|LejCewW7wf%Gk{dSzA!rinbQi)GH`R%^6y139YPJ)s3vite}j;CMcwnO{SYR(kW8S8iQEGK{nGhX=Kesv05u^+D10gOx8^{$r`p&jRmwtnM)>AD>liIBN?e0YM{mqMH^96TSUWR)-kFw#W7=SR@7+J5KN;QqT4n`$(ogosw}29B*Rk1G?7V~iAjS-scp1uR;<e?RH|$mskF8tS+Q(r+ahIZEvU7$W@VOb6{^N9C4{U@YHg)7($dp5jiW`B(X?0=wp&|R5^ao#rqY^aWt&+lk*3>ewwBQ-HmhwG)DcEaiI%pDC2XY$rIyrK6J-gt7_(TVv=+@HOi64lt(mNwNQI*%n+n@$N;b`F3r5jxZ7ecuO_@ewTQOA(3u&pdQrJssO)|4JlUbog#-fVKYD~)5+Sz1+wlcF|rpW;nWMYeLCaqyq4I0MOZG&5BD;m|7TNbQourw5zqhirO0kI%OMxd0&k|l*L2GzEjWwhHssgx>dt(Xl`Gi^qhwo1iXF{G;o(=l6ZLPCjbTC!@=+bj!PHkA<@WXRg0V@gsQXhyJ>O9e|J+hs7bSx~iX%Pp}g*{qb=OfXi)%&Zg}1!FZOTPjm%7R6gqind7&s#eqyvXVAZwJi;8RyHWL1ZpVTEm@k)Au~~?%}SM}u_m>QZ4HRqYNirWv07S8B`~95GfAs$8*H}BpxR>1Gg+0Ygo`1FCWxaVnMDOK+hv9}YN$4Vn-o^Uwl%E8gw-2mlLKWo!4ZZlG8r_WtZNCZ)FoJDTTE>UHYq4;OHDDAHCWqiG{!477R^e+RShD|OAss>5u(XiL0K_s1{#c&X(enGY^haXTWySuhDx@oS*bLtMQE)MZCf!RHicFRGRm`7T5Tk>SQ{eSNH#Tu*{m&FYG!2Av6E8BY*fKTt6^=Vnp#vg7(%SUYe|WtWm8F{nUot;s%)E36{Uk>ODQy_Xv~9KX2nU3N?KWrRLZ3cfk=!?D%)7rn$u)fX^kaOwMJORR9QBeV`z&}n?&1bYE723Wh#=!gtV5DmPFGeMo@~$wOed$8*5Nj+f;3|wo+EXZ3VQGX4_LMY--rp'
    b'l8m60F{sT(%|&L$plZgTRij!HWZH_cTU!>`+LX2hvaO=pirAYikhXx@Esd3HB`amIYz>jH*qcjfu(qpd4XZ|yBEp6&X2?-vY)n-ZC8Jh0GzldYiW3Ev8VyFm8&DAjrcI)(z{F}TL5Rgh4Vh@9*n-+3+AUzM7OjfbP%9f#3e?7GW~|t&TMZCK)K-Q>QL%!iEwo{#Em0I`*rI~6Mk6L<$s=tLG(wh{hT4s)O=}j#Y*kckMPh?gXfp)cYg(mSBV=t>#G+Q&30P{Xt(zk@!+Bt+>`1E7R4KHoRe$2{NT&)C7^7FJ00'
)))
    require(len(data)==2174516 and max(data)==1)
    return iter(data)


def partners(p,q,pay,mt,maxu,L,H):
    a,A=1009*C//10000,1030*C//10000
    @lru_cache(maxsize=65536)
    def rate(b,c,e,f):
        d,h,k=sorted((-a,e,f))
        def v(r):
            return min(volume_cost(-d,h,k,r,True),volume_cost(-d,max(h,0),max(k,0),r,True))
        return occupied(p,A,b,c)-pay*v(75*C//100)-1810*v(C//4)
    def val(x,X,y,Y,s):
        y,Y=max(0,y,-Y),max(Y,-y)
        b=(x-173205081*Y//C)//2-2
        e=(X-173205080*y//C)//2+2
        c=(x+173205080*y//C)//2-2
        f=(X+173205081*Y//C)//2+2
        def edge(l,h,z):
            u=1+isqrt(max(0,C*C-a*a-max(0,l,-h)**2))
            return max(0,min(2*u,z+u-mt*C//100))
        z=86602540*X//C+5
        w=edge(b,e,z+Y//2)+edge(c,f,z-y//2)
        def g(m):return 94280904*m//C
        t=rate((g(b)+a//3-8)//s*s,(g(c)+a//3-8)//s*s,
               divup(g(e)+A//3+8,s)*s,divup(g(f)+A//3+8,s)*s)
        return max(0,t-500*w)
    start=3*C
    todo=[([0,0,-start],[start,start,start])]
    count=0
    while todo:
        l,h=todo.pop()
        y,u,v=l
        Y,U,V=h
        limit=maxu*C//1000-587*y//1000
        r=2*limit
        if u>limit:continue
        if r<0 or max(0,v,-V)*1000>1733*U or u*u+max(0,v,-V)**2>r*r:continue
        x=2873*C//10000+L*y*y//(1000*C)-10
        X=2894*C//10000+H*Y*Y//(1000*C)+10
        y-=C//1000+10
        Y+=C//1000+10
        s=max(j-i for i,j in zip(l,h))//8+1
        def turn(a):return a*86602540//C
        t=val(x+u,X+U,y+v,Y+V,s)
        for b,B,d,D in [(v,V,turn(u),turn(U)),(-V,-v,-turn(U),-turn(u))]:
            t+=val(x-U//2-turn(B),X-u//2-turn(b),y-V//2+d,Y-v//2+D,s)
        count+=1
        if t<q*W:
            require(s>=90)
            todo.extend(halve(l,h))
    print('Success boxes',q,count,flush=True)

def packing():
    global BISECT
    BISECT=read_bisections()
    angles()
    scale=Q(500,587)
    improved,t=local_shell(scale)
    eps=Q('.001559')
    ratio=improved/eps
    kappa=Q('1.199')
    lift=Q('1.212278')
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
    expanded_edges(158*C//100,11666*C//10000,164,55,price2)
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
    require(3*T*rho<Q('.816') and 3*Q('1.58')*outer<Q('.816'))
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
    # Both families use the same shifted balls on the first
    # quarter of the levels. A second-family vertex is close.
    shift=Q(2,100000)
    require(a_out/4<b_out and 2*a_out*rmax<1)
    require(Q('.0155')>shift>0)
    for lo,hi,close,fund in [(0,hot,True,190),(hot,b_out,True,155),
                             (b_out,a_out,False,50)]:
        peak=lift*max(cap_sum(x,close) for x in cuts if lo<=x<=hi)
        amount=Q(fund,10000)-(shift if close else 0)
        budget=2*rho*amount/(G*(1+lam2))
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
    require(outer==Q("1.8")*rho and Q("1.58")*outer>T*rho)
    require(Q(".8")*outer>max(d,dsmall,rho) and G==Q(".1911") and lam2==Q(".303"))
    cost_per_half=lam2*eps/(t*h2)**3*2*outer
    require(cost_per_half*(1+lam2)<Q(".00063")*L)
    require(kappa*cost_per_half*(1+lam2)<Q(".000754")*L)
    # At most three edges at one vertex. If the distance to that
    # vertex exceeds sqrt(3), one line is at least sqrt(3)/2 away.
    require(Q("1.733")**2>3 and Q(5,2)*kappa<3)
    require(3*(Q("1.733")+1-Q("1.1666")+Q(".055")*(Q("1.1666")-Q(".67")))<5)
    error=kappa*cost_per_half/Q(".164")
    require(error/L<Q(".003524"))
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
    require(r2==rmax/4 and Q('.001')+shift==Q('.00102'))
    budget=L*(Q('.001')+shift)/(1+lam2)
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
    succ=Q(0)
    a=2801192
    for b,p,q,w,m,u,l,h0 in [(3205000,after,2250,29850,200,1411,49,60),
        (3633000,new_price(),3000,26671,190,1254,56,67),
        (last,prices59(),2800,29716,185,1098,64,75)]:
        partners(p,q,w,m,u,l,h0)
        succ+=2*lift*scale**3*Q(q,10000)*(moment(b)-moment(a))/den**4
        a=b
    print('Success lower trillionths',int(succ*10**12))
    require(min(succ,faces)>Q(10198280,10**12))
    faces=4*Q(10198280,10**12)
    print("Lifted survival sum before faces, lower trillionths",int(lift*total*10**12))
    total=lift*total+faces
    beta=total*(4*P/3)*eps*12/(Q("1.414214")*(L+error))
    print("Packing deficit in units of 1e-12, rounded down:",
          int(10**12*beta/(1+beta)))
    print("Reciprocal deficit, upper thousandths",int(1000*(1+beta)/beta)+1)
    require(next(BISECT,None) is None)
    ceiling=Q(13189,13190)
    require(1/(1+beta)<=ceiling)
    print(json.dumps({"interval":["4000/4671",str(ceiling)]}))


if __name__ == "__main__":
    packing()
