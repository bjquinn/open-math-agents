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
    b'LRx4!F+o`-Q&}yag24um6yN}V|Ns5s7q!=Ko%4r6sZ~G@-rr5Nz3TVhc6ys;5hvH*d$RWTI`r{g`^9^;>~(a|yJz2B*VUShtwTTs00Fn!;I=b8ZoQ}-_IJA}#UFjXj?U>>w$mjE?0P(NvD<e0-8<bcW6JH@E}AH)+1-_NV1#|oyrb1sc&Hf{62NFSe4*OkV0Ue=zVJT1@weA^(839HRVWllHPCg-LMr?0=zW>*z3(aTC{BR(z#l*lpaDP>Xc`3_0002dPi?l6lx>WF2HB#CHoz1Rs1yL{-H6tt?|jxz03Lxr0rU)l-uHQ9GS<xyIsw#x014u48ruM+2ds*AZX#NXAlD{^0YpVQ$!x@5W3HLl2TCtyr~o7Y0+zr48UUaG004E~&!@%FwgI6>+cE<{3IGbBdjM!%pLPH}15^M22EoGjvXYVjbjS^u8c<>Z6#xJz0000008)VaFabaS2iL95b_06n0MG(}3IG65Pyhf00001V0M!5hp{Wfh0g0{U+y`8M06J2EKqwEO06W+|hV~wV=l}o!0002=4FCWtfB*mzk$qylWp=>;deBRGzP(+W7U%$XY*(kC6dRklv=3glw<NBrfJ%Lh+ji&<tBh5cOIoJJq!OTOYXEdh>8cv<W=$RU+zue!?mmDYK(Cv*(2<~mXn5v>)=2eIWfAwV>!9>>XdMoc@^7)4V3X)&L)!r8H1?KVw62XWU<`GFhpiM=jZgrfdIQkpAroL|q}wGDG-#nf00ku=P*qKqtdng(1b`s`C;$nukOc!+fm8)Z6fI>50)?@lP}zV00)PM%05s7dKmeei0062H0Ekc;4YJxm2{ZsG02&HN3IGKILqG#;000001j&Mc0H72A2tWV;tz}}hv`QKSR4UZ6N&s!Oplr$w0AvNFfSAo>0~pmsR)!z~lmGw#Dj+B*PyiGF000UA0H6Q>00001K@_Pf8!%Nw01^cNPzI|}wwi5XB?h#~ps1~bX@C?N4H|7G)PYnq84VjDHE69AEWi?JOC@T`q5uE@002^zBS|faNGhlR001ZgfB*mhC;$OK3Yx;R1~$@5?W&Sft+lC}Ew<S;T5WBaP*4pRjM241*k}L&RH~2w3IL!KDD({G$}N?FK%fc%5DFA3sH!WV<Gr-L_jO+G<X*<UwIL>w5Red>Wfb)RCW$2#H8L~}13*cXq(n7OQ%yZUXat_AMFg4vgb;x>B@rb(QGx?a3<{c*M2I0rsiuGsgb$~^@6S)oWT>)-dB#rPb$F4s2Tu8Qs~8M6$(F-<tVP-qfcd{G%M_Z4vvXUiW@;i~1Vx6OjMcH4F27xIl1ZU2x?zCfeK2$=bA)zW*TNT&1XJcZ`}^i?C1W;OF;Y>AV#^h)?A<C%e^$@L#@-eR+kY0v^EP;y7R~-4hfL4J3Hw9%$OqF8gy51^K<zMz2(vZ(a$m1Iz3Xc89iczt3$&WW8(Usvb}M4Gsef&DU%X$Lc@4MhH8NqkxpD@!$&ySKV@#G-G9pxoG^W{_Fu=)-gCS^>HZo}=3k|gv*)}Xv+G=fVB3cDwQH7;8ELotWrDU5V+i10og+`_-SuGKXmZM6GE0wN+utx6c#w=ir#rt>YwdJNQB^D{EsTb-UXGZI0<((QeW-XRm5n{GWGL4C7sz_`}L{O6Mt<YUfa(rddGz&G{cGjrXY*5Zu7F9)3ECwWMZ#K@Fws7qze-=1cBBNRFYu_%`U)NlPrpp?wR%Nw8lSyEvX)u#YOg-&&l{8C6ws&pQZg*(}lv8PJqOi1PHlj^74G3tgNVY9YDiD<$EsNv34UHnE8Hh-uF>gDxYH2}L7BXzJQkbI2tZ1=BV=~mHwhXylX`&8S5kpd2CfLa>k*3Uv5tBhlsH!Yg|L;7u*NCe?hQyY(O`_ClG;NI<DotuMV_7t7L1iG-lBldtc~05(JQ9D-vmjBC21Fhtpvi+9w5^m5nN-R;$7$ck9Sit~5yyxhDW!L|SHU6^L#m|MWT#*AA%nURtg&QEV0yxxYQb6g#wR>9RG6Vj3dnh$)~7JVU}HC`mwGif'
    b'-!XW3WuA@@!X#J%d9LH5#i46)4*3l*L>4L`%n7yTw!z7O>Rkylr#m2^qXr_dN>ZS_fhhJ9lXD{Zxx9nD$5hQDVvL2hERrcA4M+!CaoQcy0_kihO)g}TU1E&5?G`bY_Hb?9Mh^rhW`K$slOZL52}*1+*35Kc6sFY087j#cHpEeGb8?PGuZer-drvL1*_yHJ(dTUC5#e+<PKFr-BCMN?kk+X^a*z}WA;ueA&G)LGpM3I$$v$P+t2Pkx2`A+oWl$vdY`9?r{oRe@ygq!2N+!Yf%*<06wF6?N(l)hgvRz?caXa69mb59_s=Ut0PWtY!R<>f_Ev~Y*$wt~)l{Pd@scl4T0?kz|z4_iPTSUevMN-9-q{&H{f>CX+7Ta@MUaI9$iz#MpN_#s>k+G|68d%cTx>UNsZAJO3^ItN1k|1ju*(_sGsrA*_UtQTznF|JuwX9^xZLL_@t87zy`PjqDV^+e7#YD=@Xj2udV3xv^!uj1Z6cx0wl*-!H*rQ0I+F@HHDYXyFW2-3^CMlI^DkEaaq-C^iqQn+~sA$n`7A;IFQ*2gBvod03?*Q!|6EmTen;W~BiIieW#cb5ZC~YlTVivKh?YT6?v7)w3tK+uZq|sQ~Sgn&OHV#(^?Yy8<BY;1{q(4co{eK}388K`re~Vw~c(3{X`&-OtOAGgYz3zo5(w}-W553`r%*O#J+XjQZ*Fzs~j|Zz{&0nof)L9t{=StJ-oq~*7wo&rt%RSxKcJ1q!h%szwF!}iSz4was45D)^;G5(36@v9IrgZXIFl>l}KdZ-cJx-dHcHK^#HdTzwM@xZocBwKXbWDaPVOIi)K0Ju$JrOz(JfK*~5+lsHQ#4IZm5G5^s3b&Fq0Ksu_xHVHykQEFNT(n<Uk+I|^HV7@+_vjBqgt9W`Bko?7Sw3XCT22n8ZxzD&g6x57wt!uhXNaA6DhMonN~_QUun@<neuKXsu?x1Oj>FMkxscwUfp)^p{Uzr)<rbUKy4PJ#Wd6Sl#z^rz?AC@!Cl>YP5@#l9bq&yvhUZ3#XR!j<u;PbvE)`Y2)QH;*EhBsNeaktB-1t(G))=|Wp(6ze&3Hh_>YiNm~fxE!W{RC0aGDZER;x#Bn4&96DFAjo-#n8%MK(3w!-td*>(!rhSaL*Z7ibMiUnp!eofY<`8i<r4zprdR?W3lGp9o+7OQHah9tqMv$B=gmdd5Fje%C%O`wrjYHBLh%^-_4rJ1CINfjE46&ezR6e1$KvQ$y!0P8SJlxW3m^6SaF^4*CVTS#ih^&PDge+g4(PA^&|VKWa4pwQ`-5vfRwV+2_Ou;dAt>UU7+gAK{&zKYsZ-fXmP=H<}TDB-)9t*d8NO_crU+mK~pBGNo|&KYMW=I+FkZ50us>eRW-T-z6HTMnC6Rw}47lCZV1#@5hEV^OHp@!evI#u*p|g9xzjd_ey{HtwIBNFeoOcT+Y9(Q}k!vc>k?jYhohFEw}d-3pMAH~lUekw~h^WFXO1zV0}eH}n5re*1hfUM<kll4PSPM4BUSh1E7@%OXueM$sDm*CVUfcw;hd?kSax_;QLh6wR%YHmFUk^5WZRN4)r}$obCF8b+vjA>lP@DH1F7ut7CWme!Nc>2bG?n^B6_%f)$;8)Iy(F1CG}Z?WvXxv4c4JhA1T4*c=t{|jN(t+h5&5hxY%EE>gyQosz2jT%Hj%U_vF>^|xjTB=%NwW2sf$dxnYuJN}CP$Fqd5R)`vD>bV(J8DEr7_6c1z2Lo$*<IVcx=e*rMJul8MT*)qM@@5G-8ui%s>4a&-eIJOAS^}#&a&1p@{=($Oxn3zt**<o+7X3hg<_CJ8RJ;bHh42f)xII}`+0dhkJU~k-NZ$fRK&GWTR-z*{6~>#lGf4p?;Z+NjK`GSv;1)NyIEsjp6MokF~r4c)wD`Q`uWc`45$BAxk@2QT9V8yrju5g7^Q|-goP4o#_0iCE_A8+T#<=9|1wOG_h}iVD8qD=QY27FBF3u9*i#uHv0H4dw?{|&LV+~MLco6>to$GN`NQw7*n1?<h{`<fLXEeL'
    b'tzWNs&lZ+VF6`O?gCa&nQV4lLN`a^L;taIP(X3lE#h+cnC=6NqIz%6juJbQjmCCuLtry#FNhqofFp#l}Uox%8np(!AN8_!{m@QOIs~WMkr1<U0qN1eCEUJ{4vNp7s+gPm4sKO+s(=#uHaV(g{q)Tu1*ECdYTPCzcMVS^1SK6<yJ5pGnBW-_;xk+N!)#}&Jol7x^K(;l%=ltu+t*{h?B`=2zk)t9?7R8yUEJ|ApwNoh#l`?IzVvvf>^<7l%H6u+M5M->BFT;wkT1qv%T#cDQq{VzTym+!-+kf^~jYzV#u#*+BD@>6|B{Z5!YBsVO%4E|vic?EJ<m@QYK#^#~SfolcXvs#bRTYzH*n?!)qiBn0)>*9<ghD8>N=x+Z(xXSuU1bwRlN!A1lQot6cSNwF*(ll*AsZGn86-9f-v3^8r5hNH1d)tFL@=33M3XfcG!)VdOsQrJ*`Y!SB$5LpQ5!)K6q<;tEwM(6QEf)iSjNVxHf>tj6E;%@)KNkR$(kV8+u~cI8H_EXVz3cGpYO4t%?vS>L9wWJN~_bddD|pw62)O#C{tD|6^RUK>zAZhGssaVp!Kjd!^C&Y<Tyxy!3Q)a-b0;JTmzuX1+X>>WPL(QKOXRshe9e!m5K~+8>ZXKxXGcK>0U1tixs?Ew5(aYiea~3FK>5kjTY;<yz7%nf)ZtD&<2@rE4q_q4U@XJNk*Y4$b&*$i=M95xhhDBBN-TrrIokcLX7B)=uouyYp0tv%f#)|#HQ}FaR<5G=Ap^Hn(=s|@-}3qMVb<FcS|yrrpTr<Lnz27i7^P2+eKoKq@^nh2%>~gL11l-BB@$mb9<0MDpJyLefh^hPa-PFpeqGck_{+BSX2R;dBx^RFZT)4H98Qc>{}C5^UJc+Zc-(bF7h4IDUWZAD2;4DyGUT1XLx9|W(=3jespo-h=Raia6{L5k6w-<iW!w8_1GmzB;Zy+Vy2R;q|s9%#hJ54C?X0i86LTu!n1WE&On_3lfPbU&kGw?Wo9U~rKTwo1uJ~^?FB`O#QX1;h?86IJoBDi6vSAqo>{sSl@Yaz10qZ&!#rx@TSc;#jf)tyx8c;IX*Nw*!AAL)Q%16di#+aZiKsOphQf*{HVCv-YOHG4!qv+d)-_8C+eNh+-)n1?k%WSPMGkqq6-3H1jSJRcF@5J6^K?5chhI3n@yM>TcP+hZe9l{Tki{x1HXt?_6EquQ(hXRRv=~ybR*P>hRbM+?@#Z_;e)Ti~MBz87V<#mLECGc{4$ACp<g^bp6<my!vet<hu`3$Ut#sQtrifyLz4P5~ZDmCBj!R68jV!ZRWrkLowXscJb#XJ;>jh@Eh_cgGHI}EA9kqptqDt1H-f_!mW-O(G%+yL0$rCcIqNt)yoi(ClMMlAtlX>^&lqp+muuNrVwsp1?%Gg>)iD7A`2q~CKnTTQyV{aAAnvHLUxrLJo+BTzYv`AHAw#7!2H3+TebyKvC^ypJ7zETegGVH;Q>2U7~XwjW@nZ&oQ`_`v<(Y;JFqmx;?=i}SXo3C+NWLT_bF(TNO+xg?ZJtu$=AFn2i<6O;UxdJM_ee-!{r7}|*Osvwq?ui@63uxM-35^xBR<6vxUE^&uqRFsqD55(rgY)N{Oo}ct&LOXg<br^wr@L=&4QNs5W8KilyZwF8@3*)<0d=5#^`CPfUnSM9(<2dx#UKobECnMmn8#U8Q>TX<nHNv5uDx$(W|n3tG>jRFG`5jRyO}O`v%Yt7W62Drb9qzE6f=N!u*y1e3@%|K1{p<*Y29sd*sPlht(<kPZQ}7JA_x_W0#%5y8QwkI15x9X<n_Kf2fFa|`uuT3c#SN9P!?2;qTtwdjg2lXh%@)B(xU~06nr}|tcGof1euEzkF!lDS=PC1u??ms&4!qf6+w(OkhiWMame7JPV;Sr1`%X5Q4On6R?>Mc{Cs)G@_m7OzV}Z+ixlRweq3*-+;lGc#}IpOxTN@eGYPC{!U{zs1fpQfWT#v=y-#guI8E*)J540VMa(0mOR7`XJ2q`oaO(>stGk+_G)|CAiL49x'
    b'k28v%iv<%a>u?cZHfH<0`;XiAkGA@r$Ivt19BJg!7dHB6_RFhi7jze0=-IyBXw)n)Es^GMX-YGU>oqN5i9DT)dBk~^Pvx`4;PpCSqCA3s7FPm$$BZ2MCz#-d$F29}^AE?^rKL0V#~ZUzDOs`Si0-bRAIG7S*W};fYp$%PO(v7K3~tcD#`S9lHOtPgA?IAeu=LI3-n`!SV>M-%TiY&0JiTG1I@#Z=m+8g6+Mg|w*i$@1nbOd<*BZ~0H48OtIubgG!MVV_8hZ;2nkx%=y~Gs|1yNxn@XUtd&DK<htsYi{f$7-GgiV6O(QGkiCY%n4X>i6tn-0aL45z!KA&yvf?B1)*_n=sah{htU5e6r(wCxHid{g8wkx!#yi)O)Of;G3ouYG$QlcQ$mH+JNhJi9jM4I3L$STdHp_V?X)b38ip&sF1fnNf<#XvVgdkhQIzT&AhvaIDUm(<!j5YOIK?%2pM#C>T+ifyoGvwTDC)oK#z0`P%XZwT(%r)qpf@jkeY+Ak152)lq9>YBZX%V-%H9M#g4UGc2edFnWQIuL-bHw5&T6*eSA`1zL_8j|$w1t#Y|(?yg%)FlN;eZ6;}>Nv`eX*3@{pVz%XiO^Y~8?U4~gL&(=U(86PDR$XyaZADv2*a@_eKt6wTDzClrxGLn%P=^E-O3~$~X5!UlSGI2<;sCK&kz^Hs%ftDLwbPzMCXkF`Tz0sow+{q#dhqbFPAv8C<$|meXjLOIXhCGP7_*{GbAz_jSC4gQwMK@kG$CSpGn-hNG}fHnq|43~NuEpPUTmz?3YlpWQkt3|&957Ej^nZ2jy^e!%*m447PPgtwrO5zU84DgIg{?@C2V-Mxk(V40BoZxQ!LceNibB|vYO4Qnqrw?wY_VyOHrAoZ1tRrkz*pL#Y3~HT1*j{upG@T!5D3B3*@$(np<Fq2`+SFXxfdUtz&Iek)S9^QcscwWZtq&pO4*1(O@ZB6f>>7zIn;lXR9j;ZJ@M8Zb@xC?wT%ZmrF8NYsZ{Q?3J;ss#^uLiZYVaYTIQ3TQv+#Y-%+ItD4-~Su|S4LsVEwqgsg)LbZ5q+GQIG!Bvf!=UndYUPP-Hu#tEe5}d`CnF_3(*fPnX9?pJqi!|1)D_Ojo*x2(0W+=)ajE^mjO<0)bt;W$}($ftcbSYST_1<Z_w<ead#L8lAD6^+GEy~Bb&e&K`vF(R!Q8wEvCT6TdS}SPV8flVkF|ra+iY!Yarb(?@A|g={EZO4DmbA4CSgAE;#V|Fk<j%C#-p6ZAP>K|0h78hzXp%;~?VM3{naeFjR)mPiOvRLv(<7U*fYb(qMF!Owt0kK-W+*~2Wr>Q7MxatbOqYhNf{}?JMtf|KS!uRvHDeV;3SmvNQv$YPn^Cq_3N|U5Rj^HkKbM?}^Hn9XseWtauNqRChS;@>M3HSsP%9`&vsT+;n{AqzilVC|rl!&b1!mE;6>5r&m|{tVSi>cX1!hsIuvV;TW>Z9*++9a)eJ>g2ZnbyAVKXq`{MQAZE_D=zQAA|^$?L~;benqGu4rv6*{I4<CZ2WF*kx^$)}~C87&4TzGgG^=wvftOeD`RE_Bzdq3d2@vt4{6PD>W&yg%n`dyxXkI)|(bBvbAYt6dC2Z29q{Zko)7aX34C`tyM9VjPf#>)+8!TC##u=ZMM|R8+q4jNs`HkK|~UZXtWj+8(y~EC}k!}3M`3_d!pMK)o9RajBHV4C9qPk)U80zesJ4us~$l{%5AkXQB9gk)wOCX7_4eAmda#|s1O58kSYW;&HgumxRFS*8=UVunSJ@7cXPC?T5CfTV$h6WiS}IRaGPGZFrgA6L>NI~M;mjWNmLsi8y-wJfh~-Ta>><aI&l)nGP^R<H8{@J-Oyc58G{&IvGH*2!JwH;8gO74wFu`qV3M0PG?gtIty8gsL}3)uK$A5Xl_&t3X`%>#r8=w2&QnhkagSVimX*96)w^n%Hmlz}mKj9zY`79=)fXGJcXe%=w%PU!aR$mQYKcsQd)=EFQucF<&UBVs$;nYt)uD4}n;E$`QdYWc%eaSB'
    b'Qp@J;%+#i~QnNJ;wP2#PlL3m>DH6BGZq!l{21Nry0;HQ{Dgo`9J|BKg0wiF9sV91&TZLH`L5oAHFu|+}(epQT+s;CwF=CpsZz&K2z-tuAEM4;Lc(#h)jL@R65gJl?*02QdrrbK#V46*3u{-b2$Gs_x(?w{MV?@HrBTR~Hn3G=it|VcyEftn*lT0D0DT0-wMT9~%qQzpd5w^vOjT+ISsEZ{jgqt>vwk&IC+QwMQQkj~b_wUWOEJ)gds}+f5F^xW5o&DZ<bMFc~P4?Y3nlWTjMlD9#ES&W`>``egMZIgLv0D5&7W^%Aw)eR!7RHNdHhi$(&7NB_vbH^0!+YD7yyP@Vur%33fEmk*!gpxHyITVyg9VYwDWSxZf)NdUpaS8kL{V5MX9fkv+g4#~F<T0)ib;f<DX}70DkPHSo3`EOkj^aN>5L*6&Kz|;8B9pn){4m2O(4ZJ+9N`{#nU;++VMrL7NXe0OCI^#$u*6(xz=smB!(cyQFYfz5xauZXu%{#u}QXTA#loauF)}&q@?B+jTV%#1k-9Z#x1Cd+eJZ*OvPrYD@gaxJUf%OTL#!R#jd->%*bGbriw|3&_aa6D5rC~B9Wq$yxUJ66C0-Tl9HY#DH6pIplMAo5w9-X3kEh!MFlc0-L|bEoCR1C7cGUPu%gU(vpA~TMILt2?rT>iEELk4XSY!qS*5Vp4X9gd7S**H!Lci3R?#-L*j2PsVyf60Sf<sCR@+unGMgA}C2XNKD_U%n*ldNgiEJvhikIsuE8S4Mv{uSHNe<FYt6;WOvZHB6)v}h=nXwaNV!d6VlGfNfZeq5rqiWbID`A$5rDv1nzf<^KdXGAT^z!dItLADlVzpxti7lzK^De}e#<#h4rrn1dTnjd)L;)heQAHFWvPBsP$g?RdQh4Sek|s(`v9^e{jjI(<sBY`6ER-~wG?1E0Oruvhi7b?2@@s15){R~&<}n+_+iq$mnn^UoYnLr~(p$D##z`V(*ro*nv8x4bnPi(QZ(Fk1m9yI~a(R&3T8g$YwOW04<}r#&WuDHNSZc~;1!A|UytZviU!D2>oGa~uFPfDdlvPz`!kLb?&Vy48Dm6htU@sM~T^1dgEYs}P5lPL`rr<*mK^V(`B8~Lyd*HW`Zx+7m&0U&miyC2a>tvaVG!mI5qY#oMW;02V4Q<zG+UAg;iZ&xlCfY+=ZysjyYE2bMqg5BVwO=d5Y-lLj(YDgV5iHeuwOumF5Q#6bGZBcX5W3}26(=?pq_Ja38*L`kTSZx`Fp)-TFiRpRkXtR3wyAv87h;WqwyKuVO_3(Wv9+yAhQUSdr(!mxZ78jUHZ`lJxRgf4BuTPcZED6DRHb8T$3u}N?Zw(=u6ev6#DoeYAQVX~WC#idWfb1nX6-c9YGPWp+Jf3GWeRPq3fWc!&F5T2qREOGO(guLC2*kc&AjLkc7_=(_l*i67KI`A_uKIGuxf~sBG`?KCfM3FZA%)+swhb)sVFv#S~j*Vqan4mCAG2%Sgfs<hQnalYbtE3YBm<aRkTZKDz*hps5Yx$Ev0N$#SGGwt(CH6EonttHDoQ8v2S^B*O%kGYr5$)TUgb$6Jph&D<*?qQ*g#D&AOOPY5I3$n#R|wlvRw1BN;}>qbkabu+*wHv27@9P$^j0N=TDrn#63WvP)={Z6Y>HYSx-yW|p*CYcjRHl?Tt9XiMJh5^FkkwG!Gwgr1}Qtnoi~I@wzlrkJdirILivhLdEIT1{+5u@<pv%-S_Z*4izLMU)M#>f6M5Vdb;>o63|aO+^Y6qL+=gH!XD_%(ga&)>curro|g+H3i%sZQz+TNkoaZ+BT9+QExk}nj$JJQge1}R3?##u%eY(EY(K&Gn!3Fsg~0)l@LOdZKXDiN>(wmEXx?6r?*!|*Q=RE!HcIeC5aU>p*2U-U6w;;YE8{t(TgU$YULXtV$`IdYAeRtxuSwg6xgG05!NvgwVqqHWT~k!i6qm`xMEGUc-@s5WiT2=kP`@ZcEv`uteT{%O=6}PHmt2>v00SDvowip3Mq`}87$hfX5DP3'
    b'OQwyDtQj`-M<$oOb7#HF&ettbrc`YkTN_qmDTPRuEkT%4CZwd=iy^kjs<9=kn+1roP-PmCN+i@(pq%d5mDzSHx4Er(qP8n-8#5v%E$2A53JrIgv{5d&whlv1+~vjsP>OPdUNv@Dn=%_3jVX~NMAK7Jj_a3_InJS=Au3o_(5BH^sH)nHZLw;_NJ9w5WHi}Af(q3XShSK7wluaCwlgW7%sOlasy4RREfQ;4EgM$ArrSc=RBX0_*0xe@DQ#NKWD{6h4XLqhWZ5jGMX|D4)}r5r>}y&!(ItgFPC#ngBqpe~sb<>UOmPfqjksLCnz^Gg6wqHEKOXDf-?}1Av}oGeG+R_(Plaz5Gv{5l)x|JIO{k>W4VtSkP-asb$PTf!7^bw+!)Y2>w3KRWr8P2JC!Oz|ws`K_YDBVvjbltT0k)b_)fMv&u|-x;ZN2U{M$ORn?(e6G_wnWCCZsAUF;TXH5k^E2ebmCNPx03Y)IVMI?9W=bq$P;5ELjN!fNR~!F!QFLKHc-%tJGVhQ5KACZ{4lTjhdRwwKBs)FltK*!!b;d##W^UR#w)*8)+!B5=xU;4Y3xCTSm3CZAQ{<Xxk+UNv(@kEu&T{Ese68HZ5w3Es_lpx6XDxbAc2?aurykL$Q|v<sBQWR->l*8P?fVk{ipDNkQjvPs?G}R(#eu1@U&dQ%J_zH8hB^QYB+0@a5vGhTb*C?$vc9K?Mi&8mv0je3bF`w-b|nPQN~0O^<zRT^iTsi?L61y3k=mUhR@BZ6?B)E-ta$0{nh^=3zr>6t$SF@@)AZt36Sfh)OmviIT%aQbvpoCNVI~p(v(P6|XxvY%6T9w?|t#sM}N(rt`MlEt0VsL(bc`*S)LFqZU$V!blb{kF_q^L!_t}$t}Jln8IvD4h)AFa2QFfraMF73B)jq7z#<u8gts6A)XdvCr|po&cgJ_7{k@Dd`d)3Q%9PUm8Y@ZxuTx8;p;~{^SlsPZIU00RuXN6WCv(UBg=j*U>QlLu~BA*u+!pdFc|nyv1jeNY6(b>8+Ii6^77x)SL;8k=I@<J@XbL*J<(=r=tI40A#&-AR82M??W|&f<4|D0{}PD@^mT?0>cWvlmvkTU!>!nHyXH^)>+Pl?`$H$i4PjK<L-BuXn6G0hJ~m~i=dzwnc)5!HyP%khKfdJ?W{sIhRR3LWS~cE(o_euwTc&}0XJ_+XrE3jn{WrQj+Q+Ceo3EYP-6=_#687!QG8!wVN>iU5=B-{67&J>r+eWn(#UMdImMz(ejmt)5ikceba)h~Zq6$hkHOe9U^|<-&cW^!J)rB`ZuH7bu5>ZlNkt7;RLP)N23|3~U+F6q^)~?BI^GGL%kXIriQGU_g0w`<?Ht9kEpp!6W)NMgwN=9s@62wwUNTpu&y9r8^HXAly9n_l(2vN0&H@(zBt%@@OOqnAVFp$X^GZ;vu)FD-ZqQzv@0U$Sd*NACojjzMLdtBA=-5`{rBGCBjsPW!8N+guq=c|yJF&HsKRtU*CuZD^m(M6uKVwp2wn#B^k;_C2Fgab(w$jvN?h!aIbM9qj%88l2(W#!wlWsxbevjkf-T4e}DjS)l^BrP<WV61B-CPLWBG%ztFgrvqc))1O$FX^rk8)77A#+GSGjU=^_6_eq*YzeWIG;9g1TGK^JlMq;}UmducD3;1TbF(QX)NIh$NTSm<tR&1v-n&c1w@XIWEgEIr+Dk^wB4K5F*A_|`v8=QyX7w7ng68a)$Y>zi#!@1MN=Xc9s1%{FRBQ>Pib7GMQky8kqdTo!l%pvkQL%S)WQ*_Xs`zc~FSf6xUNyEi$JcnoQAtfQ*+dDXrIJ%L%4C}6+w}9r<0VZ+Z8Au*S)x=$jRv;H#wg9s&Cn4`B4sw|-F9?!vu^FWX|k|T#A!*1l5I*@6BQwdr6NmYq6iWcDVj~b)x^zZ7$xJjkZD1f*+80&B}Rn8Wiha^iHMCR6vdK~q!c!Yj11ADgG{7meBE_BS8dp%O;Q6!P^{95Dq(YXcWLwIc-4!0W0u9daG}VPRg-Gl0$X#5sM$4=4G{rr'
    b'8*D|RWVJzAO_GfPwRqO#RA{pV!a+m?W7nL>s>@E<&1r0@1uP7#BN3g~W)ZDNcVUwwolM0ELot-iu-h7mC5b463}}WkNnk-4Dk73aKxs@-7K%WrEi6kCMU9XQY*JRb>4g}kS~9lEKF2B%Szg_)$VyF<15Kkcz3zF(O=%DaNr`630*aDJutZ`euNA|_E1NP2CLH31jYCbb87S2nHcAU28_8SmH;g9R6-Lx;io%Th4z`hn1u<ETr8O3;1~g)^L9bT*6?n7|nm5XKZR*Y4UlQmZI%X+F&9%2Nt+w}_axs977g|Y&9L5(Ql3B<I$dHyzTh*%Nt+7_aJzXI!meErtQ$*1cSz|`lnyiqf&4Doy8fGli8tJ<x%?eGXO&b`}B@J_ypqeSOV@xSjkwI88X(p9TQfA0PDP<v(Op<FVgqZ{+nLtbtkji9+i2|jhX);-pM7?gtNg0w!kqROqBq>8Fja1uaQi7D2$c+>bgxHa$VhNhs#j`LCJaEtfO)ar)@!eEw6%<-AMMkl<H5$=HXwXzxv14j6ZH=f&WMYzJOr{vx@mA%s#u_NK6$!N_lCf(kOd1Tq11lR;k)<_?gVl1Rn9Z*pGEqqsMyysSqZp|*q>>>3kT#8?i+k1DBWoE7O-9U(QMRJ2n;R7+OG-l(sBK2AjG)wHXx5Wk7&VESv9%#v7BLw#YNJs`sx)m0Y*s31SuLYz#@1P+!6O#3va@R0LbF;*HnDA}j8=<c(XoiynQdcYqiZFxMzvcdYz>uKv|Ck8fq9H>m=rdq!m*W_hM`t1ZHUw)%Gla06g89F?AuzKP}+@RTU6SHRvALEt8Chtn@HI<trW{81-3OLSQ}Q&TQN*AOjgx}RvAXsvW8K8<94)Fl@_S5n^0}F8p*9=6>L=+ipf!gu}~GQ1!hYtC^cawX;V{e5v{UTHpE3_#j#RFsx<_gCbf-JVzi8*O-)UTW=VwwW@<GU)}pqf7R4J_+Oe&O*tKenMXP8C)J3W)#!OX++g0|fg!zGXQraV8ZC19_yRMo*R#wcdvOvtGRHVylv5h68Gi@d{6{Bq$jjU+YZJ{G<Yhbi(sVq<vD<z1w1U7|jDz>Ffh?@nqY>e9_Z7Z{Ar(#;kMQbx@HEkTaZF1(LZALU~Y%)OFS*-|=3`7PDMpH8;ia{2^6&n~f*wjp@+fzhH*sy4e6^kau4OrVI3}`K=H55$P+Z9PgMH)?w7B-_>2GNadVhxQOV^J2^wu4kr8zn)4ASRS#!EK_^sWq9cnMT+RlP1-oHKH{%sfi}EmZZipWn_U^Q)IJZirGviMY36t*%r|@m9=cP+iE5>tr{$wB_)kXlTu)awPRSQtZZ$oHl`M^Qxak=ts5qpV`(*wsxgyov29}828_mN$!M*OYev*Xt60`H+eM<(Rw@mZnOT~#nOkE~se+kC*2!XnTO}x(**39_MlD-uHEK%{wl$4W8*CWb(3YsQX`4vWW>W=aHX63gm9q&;ZCRC>TRvISVM#V9wH0G+lSQ$kY!=3`wTd-Gqik&!*2bzbwhgOdM%0?f*|KY2GaWXel*(gJQ&T0CK_nzoD5jdA)KOYZNhV~FU`quQNXtQJ+eWlfSh6Nftx2}lOqR_xG?<o+qhg4HW{nZFg_5Z@B&yN2+Jwp&kRmdrCas!EGJ{(wS}SUvcGm`0SX4ozwku+wt0u;oRBflca>K7@l)apzB86=x$*@*Lgi6w8LWb0a)MFtUsj|qEBrL)$Dkij+MKH{!jV6IgQ4(a*i8hT|Efuyl$+critwdQGn*y6+SWu=*R-h@gwoq+NiVdlii$i4qt+QnmW>##~vW-lvDwxGJ46TaWV{No;v=vr1(OQ#KLbhU>u+(g<%|k0=C9P;8*w)3hvTGGqBF5TfQfn1OXwhSAYD^Y_ELfv$M#NTvipJWKGBaq!sKrwuAsJ}YM$~O=YgAats5Ypz7L8Umv8gSLR%Ae-go;V33rR&m7Q}5ESgAA{WU-N$*)dV1(X>XiMWUdSY9mEpqK#3a)MBigYAqI`4T~nQV<bkwVGC3VsMgV_'
    b'sWe+g(W69aD5#=}wk@%-trjhlQAI|^#HEU(VyZSvV%W731V&~`qZ)}BiZ+W$GAJNiSjP*L%ACYgB#P9HED@l^Y6ycw7Anw2O{ytPsL@*;l%4M)U6tF~#Pd~CW@513Etsv2snE>pR?JbPqOnaVw$ZdjNLabG&5RnkS0+|1&2DAqUT3dnv9{5pXxSqc3tLvjGi;VHpxL_Gil*qTg<`Owt85Ak$FSe=H@16bVX2!wOfkPc_@#dFNcY~pZI$Mg9h6^lV`G*KTG>POH=cGfm}6@fH!Za$sw&Z28`jHg>6li+t7d+E<9mFcD&EH~YP|EbQL79!qQs@MX0&9INkeMMNE;<H6lUJWIx3ArR@-49%%)PaZ`^dPnzpPnkR%0A1sNKTgtqy7T_8%q5HV@wvTF`C6o&fbKW%!fHZoQK?^zC;#Qx_Q10NofSkTfnprOpL6TC(qYik)gAA!AH7;_-F?c*3#XnsiSz9jD!l%f$zblnE88p<ZPtljl|U017iS}f&=TeRhaIlJ>5lKPR>c#KGc3~h)jQpHc~)Hm8w#~;}Kej$=1WKr*T=@(35#Co(D{r%u((t^X=<UgOyf8X}bqw{}^{-o4;NEKC&(jQN=p;Kf{5|M^!KegAl_2-(C78x|uq^V|5i6OVE`}1~aSHRt-XsJ!z%BEU;NbZzttfb7|amz|l#ipT(V@S!Qs*;LRMA{lsFi}9M2&U0VGA$*InI=j#3L&vbHpODoC5?+k2GOiDWZDx<jii#IW>U<kBuXWcFv*!?&bplDn^CBf7O8}aWm1ZgKuW=lMrpQ)jiVbF+BUSX%_4yd0VXR(N-Sj2jiXR#H8Vz{(h0K@Vm37zHi)ANYB6Hk3ak8T=$R^MWZ7jJl*X|{pLpUeNll_wt)ffbb)!ug7Mf;2Qb<CEZ7`Ejqhh3_nOPDh>#LXq5}FN2(9C37Gn|lEgBaN=YKerBCMsnbG*n^}F(XN{F+!0j0V*I=mv>S}#J4St8jV=dQH`}5Xxm1`v7*6jkxLMSG6iVy)YvJ6%!JIuNg^UNNtDRvUEGWigJiR}TDoFOL8`Kv)u^=^jTK`>wt<ptlVP<g+ER9^?4}h_CYcgIC6OeVXtJ3KLN+$W)l8FQQv{TZwwTgVOq$efTE-IA4G|HvZ8HHDO`{svv_)GQDBDI!D6&|si)sqe%G+#FS*vE!NRt!=Hlt9*qSI|gp;@$6S+<Q>jf+Ntjj<YwS}kHECW)+6C7`M`q$1iX#TH0nYZN81Vwo1RD<;RPu5Cpb6xEDch_NZ2MP_Afjk+6ZFg>@mRe7pg4=|3+lW1)Tex5+jFoDs8m=H7g%z&A(84aAU#wPC&h9ruQOou}M9d-NMrgh^xSow+b!?%T<Wu<DxW|fI53Nd1%VzFq(4Kj;;H!Bgegqp_Gw3ASCyEgk{t(sQ0D<n-86iUFXghPds1i^r@>-Crk=;s{?T?dYt;sxoG{BVDkpr_;i*0Ue);)Wu7s*Q+<|0!R#iU=|N*1Hvf5lV<8Q=N#w$jv{FtL3j1d^hg@YW1wbww5T6Ng|D?R;Fq`cND5MlWH`ypB8!j_Sd6A8v0(mkB;(N#fnUnuoeWUbj;O~i6F2R7?K43<w!NRpB-Q6uXpz@m~7G^5`{LjUUB@bk1c(jER#wMw48j)G=|#yb212sq9O<}L5$KAWL2D2U(yu)HTeBf8M6K`=%PkQemd5>7JfUDHUG}NX1!mpyAGG;R<d8e-+8cS+sv>x_`bp(4NlTvlQ~1NlAx?$_E}T57?Z2*ki~mWGwZy-SS->?km)L5`pstbylmyuF{EXSe@fi9=3H)Tc8O5;yE9UmsT(Px4JKr1F|=WoG_j-z*_DYfltW3IB3Rl`p`?h@5>`ami)1!XK+&YbT)|@_nN^zDAgdsyxgnxNLMXS6B!;5YZAL9L*=s1#ixs10YcolrOC(zu#fwyG#Yu`~88*pijAb^=BGGCiV_?cqS+Xrsid$@I#Tyn%*rKd!3o#odM#ZW&+eR%^RBfa+P!$O<jiP{|LlP>bwpP`VY}mH6Z9+`c'
    b'w6Uy3u@F`gq@|JtVzzBc8L6d|M5Pozec8PC!}|SpzAb!rer&mHMw=#$Nw7tXYhu=<stVDylNDtPMm3@XKu}s*18odb0+EQ&l2B5VEJ&i0DJf*yW|YbXDJ*K0l@UQ`wHsp6Z6%4A+60KSYYB>G#i^PqO+*%r79_P8sH0N@EXcDYiCB>Vg^Xxo)L9E8SrDu;Vv{D4GE$aFNVG|@WY~m)(HRy@rqGQgj8UT2%W5`lt&vSAG)XdO&}|85%So2dm8CHh#8YC{O@>+&v9%FWZ5b&vWYtDAY!<<oOvchkWvNMG3sknPghpi>R?Jo_H6+4Xjj5ST*fnOX&8$T>1#A?yB8JkY!kWQtRNG)%ZB=auwhLN9t&ldNR>ZZYpjO*3stsEjur(M{W+|v<qh@Itq}wD|wt}cOtZhYYu~x>#BWBRqHrU#xz*eTK8)&0NSfd#xNkwSZji{=EqT3Y(u}QVDic2$ELs+OZ$zfP+sYL}dYATFvteD#v*3pSAwvDwL6g7~x*;8ps*e#{DOKde6TPV_fn188TJf1a;x>UqQp|Xlqs}|ORv1-;UZG1Jp(Y53yBBN|;o0SEUd)BVY7Mj3OV`?cdVv7X~q_Z+j8zwfJ2o$W5wj(vHTT5cCv8_hh#<tk4%IS#38k1s4SeV8!XxdFtTWXk5ww4)N49!Jhw!612iA_OkSdF5j^}?jqF(svoXei3cl$O?nsu^20%GpB{&9xR~dAEJua@ttCt#Hw{O2lL$iy@|E8cNWFWg)361Y0v#jehSVH6|_PN5@+6V?HjfMG>!_y1iTByoAk?*5!?#eY_Qm<)MtAnq>ZE`lX!eUK*k=y($(mX*1#0HY0kjRB9@+(_Pzjg#@v@M?NO$_nFb>a+r~nRz7zmlCl;HC*fTxOldYL=T&yvK~PN635`snMx#VUqBepo7AUPnwn?^HrmD&@l*q6anHo|ejZ#?1YafSG6m5#4HHh12)=N~jg4tUWY6)#NsaqK$m`hM1dv&O6t+QojMU<jwX055HOGT=fZD`gg%>yQlyShauTxl@@QITN!>zbQMxR}u+<$zJ0q(50j76`&YJZTk!`SSO>ztc#5Vpd3r1tQ3>oV1Wx5<$Kv=g!onhv&B9NoHC$n)vN@QIxG3B>V0*#gr&be!lg1DRQo2Nn~h(d{_ZZrH-=#Oc6y1-l#mGVjGDMgD5DgSQUq#@`2Wx747fmx0=HL9S_3hH89LHCZwiKTSTw1_jr?pypFZqw<p(Xxu#^+iAzLl6z<_&Iugx8%Q+R~`EPH_Z0lp<H3e*@&-%_=XqrVcNTWV;k~Lqy@4QN>L8c>O6tAl85^Db&vNiD32(ou<M&+Jre)0V0h#HW6><XZWiS&W!NuSqQET5ZVgj7_KVW>5X$c!u`QjL_GMiNsfrISfaq%vetT0$w3)U#2P)|67sv}7U+8)HeLX{gaqgqRA&CR<RMY@(=ZZ2Mu!Nj7NI7{x_qK}o1$uwT5VVX>`Et&z4``Dbm2*f+dYc30;elWP@iHAc3wRq@vBV^%f`NeI(aN^Od*FqGKV#i*f{b(epeZwqSLMvpnSHQjOx<=PQ7`EICbvr~L8e5<m|)FOaeL`0;RwHA|7M%!SEM%cBBZ7CHLn#PTbMjKX^YTE=rt(g%kDv2~(X*6Rc8DU9_GG!GS#Z*Sr7NCkMjjfAnHqnb%8L65|Q_i~(3oIc_q)NtOW?K<awk<_s+Qq0N5sMl&f@Bg_CQ@1`(i+ymwzXRsshL7sW|6fD!zQt*5;ca9Q5C5xX(-f2izS)06k6DfTO?SvWK<Ov){V4KQi^7#t%We4P{n3uDYCX0rD|<kR%*%=%u@!e8C9^=w$f}-wQN-tCXJ$tDYa@1jje4IV`|!Bno20Gup4c$Mv9ACOf_Rr!kUK4He#`@6&kA>Sh1~RV;f((s^U~*L8`G>wyHKD6ajgA*4@wNIf@mK3XxVR5eY*1Zerf|Y*+VpYT8(ZnuTFTC~Zx(P~W0D64;@r)Y+?TTVYgTM%z}xS}m+p2G;p%+%^5DcFGi~0i@AUR8uQ#'
    b'qcv>V__ragZjKlLvMPiWJV2n6<Yf)>546|#_v7?@`{|&W227ZyR0vGek)bFiC5j?8ZB1CAsgxSF3SmZ5D-zg~W{#YbR%L2XQx&jkZCfj9*sNh{NVI6GF^Y(Q)mSx)RARMcw!j*Sv{j_6SlHEM*@ku6$61=Oify{<3248Y8_B#)mm`tc1w8x4IUV?d-5DWu`>W^O(<1k}Gv(vM6v`+@n#T9K)Xj=2HH$VCl&LiXCe39kk-uKtO$8AJ6=Vh=KU9^0`u`}fH?NH4&)KgfeYV|Yp(xk#*ET3tCzF3Zbheb%QCkt`ZrLo#Oc5y3$%*{;FF!r68(>Ch;_a!N)$!$a{g)#}75S9!Dn$>Gg;lho8yROBKjEzLntMuu#XxuSu|qU7WefLZPqcV+Xrz8?A_B-j<K+xU4YesMX4^OBZP~0eqhXPaixjYy?&PBm?vf!S5^OSqQKV*O!K{)N{bkx_H~xKhhRLAO30jLrF|B1ZYAk9tNVbHgQHxY;%N9!^4gWh=Q7mksq}GiZieWUy&_)cEvaKY_Y@nva6l!Y1Y?dveqezi#Yho!XG+8yHYBh~AwHr|?3MkDHLRglmVp?X>S%tNYswzn=TSaO%OBmXgGZ>)Oi(+A;WT@IPlC5J~D>e$)tlCUg8k9Do*;Z?5Q)srL)<&~owl$(6*osOkSk^Yy(ilT+G^SOCLA5cZnLukwt+g?0GD<a#GA$Kt7}aVuMj)nY)s0wc!KJnpnvxAhii~Sm3dL2iv9v`--aeZ*-&e7T_569}wPe=OM&CDaemkv26lg^@VoFffiKeKqkw(RoSMuE%G`5j7LJboJ+BF+vV%a3YWi)FeBT=<9qS=<gA+<y#W+cqUks>BFsM?S%qT5!+t+BOAi$RJAZy(2-t0l2bHltAzYR0O>StP}hc-=$^G9goJnTVJb`*pcRhCpb@M8>UZYAtL?*wu-VAyf)xt+h3u=e8ZPCA5??7L#Px!miW_MS_Mm_0?`NXj{(fV<m{g6i#)3v;TW`0W!>yB33jaNfaj0qiQNN2}z9>NUavA)SB6)qQ=IuYa3Bi$(D^#SI2Tz7DmuyF+~wcA-C(@sMuzNu_YP4zhCt8(v6KU(or))#FAvihJ=zOlw}GmX+!YcHZ2fRFWa|Tw#;ZGveP6!oQ%r}G)0mK)f-~8hDoMjh@_OpsMdniY#T<&Nob;}mP$-1ij-24!erFbX0%o{Vl1Gnq=hpmg4Gt*h)Tr~WVDvX*tSikTEuMuCAQTqvnwdrtYs@_^KH?kh_+Fz)s!}pt!&jlt(>(HRzgjQOxR8DYV9jaVHn!Mi*FngVnWebH5N3|q{iRp@z(JcGKv&Njbk*-Ei6n{Dx+<nq}tJpSrM4Ae9Lsh6JjBj&*^Q&Qk!4rT+vXnY!eF=FNY>J8yTXXj=3h3Fi`}lq9SFPLB9?`X*5DaQ4ok^sSJ`#lrg^@b(s*5mPpYr$8IxA*<B?jv82ZQE@>+l%Wjr4{eAW1M3N|?+clC@SlBkCqe!Dsh}oJkVu^@tlGa4Dsid@ttfXvc(PL{EijA!sY67UOTNSE_0$Un}h_*6SjYXu!F|lK9M$}nJm11d)sJ3Rtq_UXSD5%>+&1{*4GK?6LW|mrLN;XqWsx_f~cHEm~M#-fLGGw!6lRfT5v1Hg~ifOco2}vqsSO1%C7^N(hXrfqbXeyd)l0}(Oq@xmTh=ml{RBGGeaSBQ&>g+_!vlskpqyk6_MVW7v!i{4@n?^Be4PvB{|9x~JQBjLySlGp}trjhcsMS%eG&TG>hNzUN3kgIdY6=*Uqg56XVr&MPvRNX+Nkmw(5fqk^6a-P3G(whA5|oKT*(^o0ZBSb#+JwoFkcc+MvQeN(v85R?V!uZ3%a$=Ri6d!7$x}5G6EsasV=-jFXDhQq22&X}lSG?n)dnV7EPlW1tI7HJ?;)cmqf-+lD>9m96lDuY#>r@lSR*M)hCJ=mngax8Nis*BT@2US^Ud07f;EVuD3O{8nW-6F+-);TO`=AUM*cgb3p6GcOhyAri3~;WYlNnwd)uQznT<3>'
    b'1lk6HDAV=sic=w@0+~}PF%+Xe9d;(9g&SrDEg_z`<U4ebqjPR%-PaQCyCO1{fXs$D$c=_36CjvL2#F&gh(wAO6(q+wNsQ1;5=LOjAak_i7~0E*9V3@3{6v$qO-fB0116banv&8>O;!4_*lgA&YVBQTymeVCBCLH|qP=I<gP5|2sH%vyn;8vG>vCm`JGFE{G$IRWDMCyck*KkVqD+wVh61t!^{gaWI855|%VuoN8D=6eRA@<*rA$gz2A}%du`q<SI_0D#8TLBXm9b=6ch1gDzRY`LJh9eR%|lBq6v}C#YEe7S4=G9r(y^G$4dZk4?QuMH7x>9x96;Q_qVbnSB@`H|1J^8>kuP165uz$I#tWvpxo&^Xx@IAf7_$kcLY9Iw2-IS|?BQEbqw~44pCh8R3t8iv(SWj`2&oP;AphnSA}S1xHgAqL#^i@B-_LE$5~fX*VXG!&rBQ6t6lfzdB1(Q;l1y9aw!0~R@!CT&14(4kXZ|-NN@E7m?SJ3xb?xlT0<%qxmJC{BMI@sFC|IpVlNN@On%NLkMlFJXilQxw%$Cx1j#(*)R@SCXku{==8Kq-n(rZl`RgyH!(%8t!QfzFPsi?ARByAS^btUb4-Ytu0*qNxt*_$%9l8vcIg0{keMP}O83d%Dzpd^}<Y~HoPqgc^m*@l#+WXW%Pt7x^cvk@3V&}&6eY6#)jqC!c=U9h3!w))-{!Ax>Jm7ZPxdAGNT(A_IFFryn35n~3V-=6Dlp5}V4n*cDz{}(SMZPuHW@b^JTx(IU^APK}i=oL-9+CC!mEQ0ABfMuHsE*ug`K(kqvnu}~Eu#DMa#wi(^GFgbtl$u4PHZ)YqLq;P-wG5hCQAo(bGeT6*_p4kK!(H5X+}oOUyJ}0A^{w7pT&O4s24(EItrfXzjijnJ*|zbHglz<@%SwvU*p#KTwwi32l#+sxlvuS)sa8#B*x1_37UjCMC8m>Ur*~PH%=OACB(jU`xW$@EXr^V8HKdXyB-o8bmXb=v5}V%D*e`p_&NVhNZ8A_}Mluv)QDafIOGH$n$zuSCp-o`Xi7aC#5o%Pj(;{VPs6{a_$z@0ugi^HB$!yxz3p7xT>%Qf4?sa5@7_^#FgDED)+LV+nlj?ARO(iJWHZ3I?lOmXishqe>n<+*p%m9%jETKXerF^cl1WBcuC@|Qh(?v!^X@#RumXjJrQYOS?$$>HoGfc5kP$81kn@E!w+XEwGTM}kbqfDzQQkFK^6q#(oDw5J|v24sUG8zG*S{X)UV8n`LXw;&KFrw8Ku!OBlri*52N<ty6HY}+lX4I{zltfl$t(Z{Jg4#urWfL&cl9s9R=2A?Q*oCDT0!c}cg$$7-vWVJLjV3il2*?<sMVgr+i{4@F<u~Uut(SKsyJ$kN)uOVD6-0>2B(#)j+@aoiy6|B+(30y~HO;f5cC(|$o5n8U5wZwGQ#L^<m|a~g%g*W&)7I&G*4;?FULJBLz*5m#EQtd#twv^}S)*)4M3Rd{$tziwqAMFwRx2ejGh~{R47D3#D^f-^4A8`(nLX;>FBLY?DBB=X)kvWuN|f6~jY*2a7~3ROv5=XxSgMRxBNbw(*4V1VZ5v~1h}M#$MYc+a+7oE96%~_4)kP?()VbY`nByqaO#xgi?GC`iXHimR1a?IvX^7HRHtBMTl_teunqy;arLm?)jiL+gE3GNAc*^ZnwIt_TafvdvO{i?9Wg8R$SuKoK#ez1|3O0z*1}J5lN}5y|G+0?ln;NBwT9#yD$s%T~Er}Y<ViwwD)&^F^6w^|T6k`^fNfyf#LYb|TVv3U~pxR2sY#1^{8&SLQ*4|{%B#KIEO^uneOBU1w$WqfZQ%clrlNgA_W<X^~ky%Uv31bMUmya?SX1=#Yw5t*dDk3C+B1~!`iiojjqZ?7SBGyf-L1fsHE1PwS(nM)8mTX9?HYCwg42rN?lC)|qilau^k*sPhh}vQ)trk>GHf@qcr71NVX(ZU8lBy`%NfsdyVk<`32DM38qRFd3>vE_<F1k@diAKm&P>5(vFr{N;O|=!VsMa;A'
    b'HnzpFTOw-3wlTIgYDU0`Y-%dT*xIpZ)vX#>G%Y6CEQZz*m6A0;Hl&agEUBSpQMAiq5Y)<yS`1>8z*8y}EVRhBNVKxjQd=7%UR}+o0-9!!WM*cS_uHyeV^YdVXtQEODrriSWOs7<T`H3n3}qu0evULq#gfTUGfASwsEF7KK*eOKjH6*GF*1bOB%+j(E5_-Uc9W9LXLjsaf=VeOD4J+Z3<@YLYvk^UsHobEl?enaG?@}KV#yL|BVuG|O(bbiqSFLpVn%4F#hKmAnr3Nto?cK%&c=+z8IIm^TJJ9#=id2T)MO853eajc+AzpNdWS?LV+B~lSw)e6bBD9bZ+nd<Ji5oQ>nM1GrAU)%#bH|ayIHO08RYZw<84Cq!0T-$%lF%MS!#hF_~F*t(nDEcO_`-w+bd=(0wT8BgG$Y<gKDi{*^Ne8jgZ=>+fKn739yZ*+S*dqQMDD?lDiUqvO7T9skF8im`d!aUSrIymF2OdH8pL~nMTHRYRVKhv?S`p?TI|gH9-ePo$$SQ+euVr7_?f(+R$4yZ55`<1r$%58?4(Ywq&+YC=%A2GPbF!V#X*<Y|XK3Xw{jFsb;N=pxT>h4OvNTn^R`3i8Th50$H?Z@@;%7xn5<BqQe=siZYDSGRcZ6Nt<iD<9QgW%Ehg!#k7Q*7~4@nMyV+^sM<D)qhm%if@nsWFq$<hW>&#itj((evq)tH1!ZEfSy`<TXrpKvV`CW9Su1F)Sg0tg28_rmiZsk-rBYFYV{MWx6Gak@L6QSWXp0((reLWwWGzXk(W0~wRxE5xwzh;#MxfA@tbt7|n2lu(M$uU$*hJW)5ZM?Qrf8H&0-H%CGK85FOEDPOQ){tZl^v?tN!S}*rP;ErNrsJzHX@B|nAH`HwvDLBG&YC{noDZMGNqN8)+^l(?hct-307pYUUqJ?Q9_2=Z5G%yi%^#DJiNBG8*Cb}wM7ZBv9Tp7rfX!7F|9_?i*2$|l8TsPRz$4LtckUY8a0xJV_0QK7L>Lq$kKw*NFvIjlD3uSR^@FJRdZZs#>RtNZLC_twQ5Getb<{N7{vx^*|AlPs{*i4C5CFkwoqyeHDuKlu^VXBCdS(&Sv8chA-2@Wr7dhlq%@RTg9TbmRyNuT5fo^)ESnhE)}n~4$tf^Jw#8B!F{Y7(W+|IU3=uLTXxgf_k!=RsBUwh(v8z?1QCmqQ5P=#r07jaHv}r3bvf2Hze)4&gZ5GLFTTQl@veqjUX)7AqHpN;1$ZeZ3MIjW?Q8H-345Y86wYY5<0?DAZ+ZKydYf%$4nJsOwV`D(m2nnQC)U6c?*nOO~ZU1P;LR&FLD`Qq|sj;b9sexo{)L@{hVwqvJi8iAp8j}?TViYtO(==jBFt#za4P#8I6ILL#nVD)fgBD7xiCBwKvRJTd39Ckku~ud*lxj<2!K9%Lr{7z2+eJpHF=HD>s4Gc~Y#OaH){PZw6<IdMHc6C7$zfDh#jLcZX*ODx%4;A|w3#eZY%69Jl4?_G#?;DS#>KI*ts7O1Ygnk+D%y=$YD7@gOv)N7S}nFUh)uIilCvXPqAMF>s7i$sBvCRV)tFMslSQ$nrqO8F(i;La+R9j?84{B+!ze=*iUTsFY8F9^8MN7HqeCS|EdjBzn%KgTQAH-knHxp1nO|#inKCV+(O5Ppg*ButOr$kpv{EFYWX!7(lRi4SS~0XjK_T7ITP&ioV^ma;B^o1YOlZ_$BBByaDY275s0xzGYE7u#HOy%lhG{I4hC^dzAj3$DOG!;+)u>2}*vo92Xwpg%qiu?)+iY6|ZAms(%Gp~ovW=3(FjgV4uxJ>_B8anKrj1NCN{nk3q)kT20+`7$5d~6UV@9(ql%<WVo5v}PSuooXvkFb5v8dHYE0U5Tz|?INjV&ahf{lvPDlG2XscJ16jYVX}qKb<qjYSrU#=%<~V{IE&GHr^*gGMc5QYNu%Fy1S$LWqrI%-J>Fy2%o0LdBU_qJ~n0B_+1T+9Mkpuwsi4OtlrGMyy3-i2@5yZHpR6v|A;jAhJe{5v0ZqtrS~DqfuHkQ2``W'
    b'XtHe^5NJ&ln;JIJtOk^zqD_iTV`R}ms$y*+B^DH@)Kr!;17@1Zw#8#@8Vy!9iX&P~DYgtmjKxO4nAMFWmSr1kQfduSNfK0+F^EWwqzcp)qKul@)LR({#?oz>q>{FyYBnO+$za&1)P{>j)-{GzA!MwWqeeE{QEDwkwWC(X*o{WnD;q^<*4WxGjM)SeRVIsUS|e4IqXweIqZlx1DBC3wv5IRbMrD#os!>A$voV+vGMdQNO-x%DGLTG@S!mQ_QHZEOjZuNHBGnXQRF=s`EL&!U6{3W(XwYhq(Tg!enJFQN+9ph4jTpuZYZOr~-O8ZBl?gDGgp6Wll9^(*ie!;y%`;IUVv{nalbtbPu!RO@&=dsAMp`T-r81Lc4Kx*4R#P>a!EK9LCR)WsM2eG4Sdy`3WQxYcS}AT@Za|{4wHBJw6l_##$ZHgoV5u`ENu+E6mSkgMqXuA<m5{0_BrE`IRyMJ1jcj8jMy6RJl%-~AQe<M99oFe4OBTdsf{@hB2~A`(5}8P5WvQ64LYVqKJJ(z}?|V#0?Fo(yF@=i37DTmWErio-RI-{Q?U~WG%FNAGvnWW^q-ru-QM4wkYht5nLufQbQ!5&;C9Tay(OY9$po=6EF|1aNX`2#77-bZcC9zS04I*q(TNuSg!801xEw+soDvM)mu*)FGSTO|}ki{m+w#8IqXv#!v6jak9ifYlUY-CBBLS)q%i6RQvsEUn27LBN}jYh0iCYuFg6{`Za%B(VtCcW;lq?FqrGGv|&%xWmKZ5Z0-v?kQZwQ_?3ZF3f`Q!JV`x=q($i8UH*)d{rCluH0?f+Dhws!b@7QZU8|2(TrH$+T%T77dFf8cm|3L{LezMM+6mvTZbtu@M&0v8oD95vm};go2|QDw9T-lSK?@!LVsC38PHjcVT7;B1;)*vc`lYq?smx0i@d+WKBVuX#;Y*G#V^gYDQV8Qb|lxF}KR>rHQg6i9<|gQpTk*5;GD>At{+jHa+(9ULmHI(oHN&#ki!Tn<TL?YYJEreDZFzgiwNj#4e^7s*D;o?%jmINl!bJ(pgPL!)V^+(=^RnX8GLrxqZ8JC3(ka^>99Oz3!GEWf;BfKW&rmSVD{_$rx|3$vKG3ySHVDGMW3cbV;v!twg6!etGAsB(ahi`8q2bR(y8pw!G5Sa|W?RL88?%n?xlhD{S!$I@K(zYg*XWO^t@hm@R>_RE3RFV$q_>v?Zo!$+T7y$yAdfvW1kS*vt{KD76%sHloZB6B8_{GLR*p2rDeaYA_QFQe_c}n3|s*_vO-2p-WYzmMtt>O_K!0Nh2a6UcUPG-M{xfXz}mQxM&aS%!ho;nuHWlNgyZ?1tg)hG>w$nnIkDimfLM%Hb||NO`Ar^v=*^e(=j$$u`?32ZHm)lSi!VOpsLVqsEwvYlV&E=L?vxZsx=!%Oi+|t8zojN7>X+q6=JJmB135{lGxUZML<;)Mv5_5qNIivD5^HWiZ+WD(M6)D*3qMDVv8GED^zVpv8w?r5@MTe<W}2tS+cNIGNWROwkr@CVPIwriW@?!8q{kV%&?{=*&@hDn<W<57Kp;eHkqsx8Ad@dAu&inq7>RC+-_oqlQdBqMH-5YV_Kn;445F1Lq$qL3@FUd8wr}&EgBf8sV%Z#VA29uw5Hb4T8*}YAX9C!w%Zh9jG~(W7R42d6{4(dwTo*O);6_**wzh;5tB^BK^8WoNYrdrG#F%+MT!u{#8t7iirCafHltdjYAsYPj2dHTsEspGjY37LqL7L$L1S7r#>mZMW^JO-wuuPPQAW)nwP~4_B?eS%g{GFEvYOL2iW6*YQM45TNT!ejCasxR)K+O56lEB!7L7)<TEt|AV$_z{uv#e8%1YLgX*FX-sMHxWZ52_d(Hf>|Z7MW`1`#w;!Z8tIicDHGnz0%zQGz6i3QdY(VrEjovn@rMT9|^BrfiJVMMkL6sI?fTB4~;<RWdCpN)*D>q{&H)vYMebLs1e&v8pwrRVlVD46#EZH4ND#(QSz>CMc6psDjCW$t1}%GZsrCNE%rLY7Hi_S}4^;'
    b'5o-uo)+{7qHjRpni)67@#<8}FjkYz6WTHwVB?Ah?npmvJr6N%kOr(aHmIRry+M8h;0u*A#$fXofsx+od5tC>ngH&xO!V<J>n?;JX8(1wHBv{!o6k0V@S}huqEhf}Zt+Fks)`?=UH8e)pp(+}hS|})x)KsR7By7sknr#LmC7{w(jRYo23j%FMi3=2r(={d|Mo6|QN|h5d*({hu*`j3FGd47m(P+v{VhS@tELt=ZA(k<MG?=ndNu&f2#gj@T1xZX9G`2*<jY?I8AP9?0v||y2At_WwrfUq7P(?<KQL+;=W|~E0h|yxSmS)ptF^ozB5`sdSW=6rXNl|Jxw27@4u!WcwHKNjDOKCJ}q@cwmvM9r3jB2HkCdG;pB{d}>p$TM+ieRP^N@gU|NfRKpz{q785itQ}5t{=oD+#8f1r<>m3KL1TXvC2Tr9_D}8bp$5B<{7tNhUK&HQmNdXxgZ@C{SW1Y88g8%_VBcs3_H_tQsPVKtd#-C^EJp4MLl37R5<qGfHKuH3C>@%UL5x#YO>yMvPz(2BSvNOc1PXjhbm8G?Zd62n;l(i$;bdYhc<<Q4nb>XpLf`iouN*v_&&&v{sUf5fPINp`@mw)sZ7qS~XFnDB8wtFk&=YA6?p>-N>ybikqixizLCd6x5cIAqxz~no3Xw0hysT2#lcsnlxf&)Wa|c#B9n<8q!&fff~~pkcnnlrXw+}7)nCfEM+4Z6thKyA04_$O+=8=#$_l-R7zP*1oG}1WkxcF|NFe23dX6GV{JiLkhK(0T1-rh5u&2YGa|^6nl#j~RGV2Dh@&KGDAttG5k-k(Wri~XC<>|Fn|ZICH<yD5Q6LDwQWzw`v{YnfnNuVJ%`FQuXr#6#X_`$Y%%fzAB_Lp7vrVRr8lzHDNYRiCn<!dhngv9OGLXs=N(%tQN@f&L$_UmoP-P&|CPtc4MHt1R(i2&lHqj}KsFp<~CZl57#x{tOEu&i%wkt+z6eJdct+GtgWU&QBwt~QI8bd;5CXq=Zv;?%ZlPO6-VJlIqHDgGD6Kyoh8I4h@N@++&p=6aKEtIlJpxYu%O&ZF~(<USgh-Hm|D3VNV8cjw@Eg@n`BO7FmnplhtEQt{b1tKMeW@yS~D6G>^ZH)q32F5lvrb<%owaPTa!WJw>1Z+y!tSrRRhF~<zQw@rwtdUfkEryLHONspXxkgu?UT-33+h%JUQz@lMs#J!tCdQapN=htXQou=9;P>I~^fE~qmcc=pi7cfgGDuXDSgH|e8BEh!BTE*OY^^m&W|L^qX(T~5HX@`#kdZb`e*NX~?Q6w@Mz@OA=|fDpS5c@)p_G*mK7V<~W8!s%^=T0@%CJPNtr8WantVKY&WOsEEUU?Wf9L6Xb9|wlU2E@8`>f|aGM7}*rTKfvrm}GP)<3727<9w4^}jK7t1MX@`pJvBMV3HmteUN+XqgqGQ)ta$ER>>ZKxHP3NwK2XSg0(N){Pp9#<|*qyQPvyjcZ0KkOgL}*tBIDwkozlqiC@iM554bP;6@vv9T7gZBWf(w2-V&wUjkAB#=^wST@nNF>IPBp{*v^sL`zqlEx}XkXmM#EUkiA){vWFlBCm{wpgfQ$!HppnJp2q7BQmUwREE*Oen0H2E>&$i(v~!$VQDRh{h<0NhH%l#^aod7N`bNh?vSHB?ic(G}0SIZ5m3X(MZx!0e-U#i4ioylL>Bm<{ocYRLFe8pxzi@rkTxeAe59i*cd(b290v{-m{?Re0RMEKRL)vbF2cfh%p3FOrsP+SDo8?+=|5%rp*{*ODVD9x=H(ayo-C@`Bp0zoN_#!BbwzB%}XOjEJ;NKt}i<Cd3P?EMOZ38eeOK<%;xNGsvFj%OtdO}Jl})GQSr{0K^S(Mx`?@jX?&h<W8HLUXCi#p@2T+oJo$yRo<yN+F_R<)41l7+MBl71eYjEGp8p(rOj9crjI0f|6s;b%+l7-ANk)LRlSQJ&+a%iM^wr~EjJT>cnQbOzii#xAQL<$=8D<f(MJC?OU6eKbJ)Zlkb4iO5K>~zO%Na?inMD~YF=8_?'
    b'G|7fZQUJ8C<=bMa%}G=gjCGPxSs`XkVVg{;HKHU|KRxZQH^kf+DzO)Am)CoB)uh|q*Luc7cF1W8oog@=?Xwc!Fw9%b4<<mi<+*7r(9~$vqS)Hev2C+85Y3{Ii#4?ov{8){6xgF7Vk$*THk&e<iK7PAGbtiM)`}FGMMRjk*)>rbnpmQusL^3EA`>>Ki()pYQ&u+77%Ng@teX{4sU)<?ER@NiqT6h0Nh>9_wxrgvSlF~tkgQgXY$d9qwMK?wjci*QO-!vC*tDBcYevznMzO3`(K1Y0qS(fxV-+Sfu@xIdC4!SdXpI3z#TX^FH5!XSlL;*&F`|h^$t@VBk{dLIHI}wYqa<1cnr5b&3N&c6RBTpd5s1~0+KMt%Qf($RVi~J3SgcmcR-h_2Hj71y(SWF<1~gQZn@O3r#?=<AY80)MC9)Qpno?LB6(vMbX*H5apnxcpktq<^l9OXHiC|bnl%z#6h*^x8YAOS1hS;dG$&)~`DU^uJN>Z6gSvEl0NlHsdg{-tiHnznLM%8UIF$mbUWn!#WNinTSqSh-LNu+``stUmy7A$OvV<yJQ8M7vYqKX+~MiR3nhD#K&W)x*DjEW_r7-nfALrIHLXxfuhEJkcbiDsH?B?TiXG8(`ptXf$?Sz5C+SZ1wQ5^ajspxD^fB*j2vv{Gs!(pDo92!>V-V@*k^L}egZsbfSNA+>`RDokqyvNFrwyG)yS*14uujhU2{4T&b38qs5ICXA+}u*!hiVNw>*5a^K`5fd(g5puXNj@Fx;YG~RfZ6?%h1-4}rQp(68Ce+9qMW`rXs49yj6x70tHp#T2k!aZ3P)yRPGFmo@ESWZv+M={-HY`S^MhGn;#YU8kMwV+9*;v{%2$l>KV;YT9R>WZ~sbMG@X=ybjqY;>!WX8t8CQ&V-O{k<IViA^ECP)#a%e!45Lq?54flMMZX<7=T%4Lw1NleB~6j-QbX=7<d5(-K!jMDb)z^nyp3dJI*GG=<fH60A}GX?TdP~%fDL|K^&Hot!t(F9czRBAS&t(r<1F;uK&7NBg}n3{>Ssc9`pnHEtd$w?GRL1ik9HLVr2Y+GX3s}_QalWc2jR@#c2MX_5**(TJst%<R0Y*@%zQyR1aS)m~|8qCR!l?zKvnHbQ;6j>Uvqb8EfteX)-CZ$D+5^7BAFKwz;prsgjmg=LCKoF7;Uz#_L@dqL=AQmqe<M{rb!{giGw9;hm?VB`M(@9L)Z5UA*mv=TL6q3nOn6ZgDae^i#i<Qy7yP`C|PURwG%_gi!Du?5kV4}e1E*QyDDI`@8Gg8V7ZKG(Yq^**RNtu$xjYO6t+9a}28xc{ASlKL#e7kK)qMW*l(9O0hMzn23Vkm|th%8#PsglN6q)M|^5|Fgft(!>NNSP3%%NZo2TPCn=7K~AXw5F;cqP2wDqN8LssMWMqG*&T0R>iHLs?kBL8radcHpE#m3A80?hLa|!s+5W>R8bX(v9T#h1!HSwS}HbVQL{A7228+_rHPQurcGp8)QD0L2`Q6FNf}I{i6M<+S~VIgFoS5SHAcl~HX%}=(ny+WY>?2}ER7kNYZYTvjYia3(url2h=rC(Sft2WX^2cE7M98~BSol9w1kMXlVcTWAi`RcVk(m+v675Tg&Ro?VllN0Eis9fXw{ITNv2@{)&oX}pi3JOs~a^cB&G(EfU%=QniFWLG#E0?Dk(*yNMjYEuo6-tVu~V&O=5}+Yet%D30TQd6o$rGV?id#MHFnBO|)$hLM0kp>MU6`l8mT=MlopGjhIEC*wm$bI^PbJHd3-gCdSlgjkGZ}sI1D{6DF0U(QQm5%4}7onr5S8Nw8#zGc3(EGL?;u5@T7SMGRz<WhzQ)F_voz#vmgxMzMw!B{I<r(>6*{kkeyklSyJRQ50iIOj9g`sYPW=P?DN~n`$+fM5f7XWHFjkM6j6|C{{&^2$p1_v0_pr%>ijFiZzPyRmJaICe86VnivS7gku?$7}QaNP(i4YET-8skcEiQP-9Y>#x0N|YBXX7Bx*JSNZK~m6(mtxV_dXX6I7X`'
    b'L}^5>S4Bla%Qy16S(?Vy_*%bP$8B!G6()Rk;*CWGEt-azMunRTWf6#is2`e!8j_?Lsq9uTB+`+$@V6#2DkRBbqQ<18sw#t7f)yH5Vx&T`jYA<KjUh<Tqej4ni73X?BU>99qN5R_!4+b*G;NJVQdJ~_K|^U6r3%VWH7g@xv1p)~1x6yqqikCm%w{xcHG(Y`EfE21TNG+GO(vrnFqRC8jMHdaXstw&GHB72Q!P=8DXF9pDKjHYl!S{V4Mh>OtXegrQDbT<H5(YlQq&m<l+z^BQIeT67}|>jXc@H`WSUGy6pIYm4Wu-P6C{m|CQ4+<O{FLZ#88VPM#j|$#7iZONkLft9Z{K5MhGU-H8hNAi{)`CkU~U~7^K83jb<Yw8fK$2MJYif853$^ic%X=Y->-KVwPGWR#2l76)7amMy!pi6^){eXpN-QY*8eQEYwyMB*co%B5FvYO|eCif?*Odpvc)0(Q0fmM3{kNNXlSM5-AC=prtAjhu3awQkIMmYBWryQf8)_R8tmFMQD;X08qwRqGgn2no?0&m}H2eOhHmqTM`nJEJ2|b2$Ew~BUEal+B8~>k|}J;P>jqhltx7(5{#BKiXf!JQle!oh{TZ)R3d;x!v@PF*$ox3qgEi;fQ-nowoyq4+El7klQx!8m`R8G>x~L9SjM&x$eAI8S(=j=q*RTFq6`)`#xPNmLs5efiVPNw8f6xZ5va+cWlW<R8Z{D8Y?PXsYZNA!Xh49PzU;av)-=I&o04dg0}=?dn|56pC?<`fg^i<Rk!G0zp_3_wWSXOBzLw=^+Y@G{D=CNNn{?DMT1;fHdp32jD8h|fY-x){RGVmMnV7AuO*Ui8VVtulz^bt`R<*4(w6vI>`{$Qya>q={HOo=3Bvr9Ru~#=prISe*rc7gLlM-p7qVD8^np-JkvZwC2po>;!+r`$>blJMb!?v_Tv|XXJ1F{9OG}PI#TQQ2tY?E}{fYqehX4Z{uV+3rTxvN-=RTk7}(qz*yw9wip**4omYgMW?jH0km+ZAlJmE)<me?7BjF}B-cu~D#XZRd5M(J@h&*%Zol+%<$V7pE7>OBg1XSk%T8AvM=^>gsvby6Za>R%+?L%<{!%2?k4SmNqLCZCf(18nDKq*0fmLMON7@tRw?BlN^;yWhyN#6JMLHrL1cK^C8)-6>V!NG-QV5%dW1PO^s`pXf0(T_Ula>?X#w#r=7pj8$6p7Y-KjmX31j|MO4C*O)dJi+0nKX!+SZr?zYNPW6td&+L);%U#@3lD80A%n|W-@TCs?&X(~lAV?nkFm9Ms|rK1UpFT&xHN^AD+wM^D6vNLETgtB7E6EPsnGNPo^EkiKTGR>hD+9MiDuR7yYAe5dtZ4n7fnqyImCM8HHjjv_7MH)iLl*J1rqBO{fChp}kRthXxHV{BjAcOjAKYEW^NTp6q6k0P~<<{|34AN4NGZShwERN?%Os%!ccA{5}ZdsyPDorVkh@#QT-M>!Tg<~36%PFR6LvyL4NMe#A3)b7IYFKTh2xdl4dg)=36qd)Y%f^FZk{LmWD>t@viB{BEF<EnmL#?x_Zo0y=bZ0?UYSP*&j&QJiHMwL+zI~$R3lOv@qL<?9?3%G*H}OoUYP+|s7<$(Cv)`WhP(g^KJ=s&!SWfM|_pN8DPMHq0XzN^HBC^^mF|zXf`+L2_|JQiA4Zl^*N+lv7jzv*_U+&@6`|)j)C@P<N0;L)(gi{!(bM)Vy^wy-F^N?2k*mkkj>qJ9FqZuulQl_H)e;#>)RkE99lV+ZF50mrPJcIhSdmU`dSthdVrIHA-3u*CuaGNfK!qG-6HkwM3(2*LUqYyA?*x8k$x6gLMtjeLOsv$?Wd11?BFkV}7!!WiA{%w*hf};!`a}1fO3yIq&b2CAEpi_DD`n19t>X9>y%J|PrIDUDD7+QAWjI4=9pG`rl{P}s}Nf%B3Fg$}*H8K77Xuek`*K<j#DK=g%Bk+okuF`QrB4t$1+9Vy5i&#wtibi6DsuLFV$|^RLJnO7%CIyzdRm9PfO%#RQ)ZZP-ij!~j'
    b'+m;hpv7x8%uFd}&v0DKoqDn*`>-zJ2Kfj*eB+_W3MT#*=WWlLnjFyT8hNBjOM9;@-q)7~@#U>=>a`<xFejH5quFRyoc-NbTxarJ!+Uca3kqAFVu9Z;`Sv49lr8e1?yw`ruFYDg*UV#}?MYf8tsVO!`7*%O3=6tdl57Q|T6(FJ`5|^&$ckj*F6rwDYR?B$ljg7t?O@-yxS9Zx;q(wYsSakQi79UT*Y~%;7CSs@xixFY>LQxM7^SkSNN!Mle>qjoQo3vhS^_xxiy#G9Rlf->A{<{8BqpN4LQ30mVmWEqm(Sd28v=H$whEWkucS(w=b)nQh#5NDL<2KK)S-yM&))|vD{)j6Dj6ZY>C&JnSbar>%kMT5oet($>#!1>L+2xXAXI|y|(U8U#n>Qv#ulubm3}I1r`huKXlBlQ-U7S{z<K*ds1nHv@K?CPlWIl^2)hYwk3iUNe7?T=@(MqscFw^68?3+DUYYP84K*QRYW<RdYK+u}m5hvX<Y`X5kg8p)Y1Qr;I*2a8aZ28O3e)5szr9k?3?|j^vVskaE(^qC;`}fJMofsUL3Lb;!QepQ_Ggtear=It-voPr(=%uuqW=zyzye)rpoktn2Q&wJl218D-JN!-4zNwuDw)f(F9;rFI51xB7dJDVdjw@jkDTM%CUw$MGty(eq{AaH>h>FN4h^KU-Qk6biiQAL!SJ-CQPM-Hb=uw9ZY?w2GxZ|s@*ESyMwnwUQb9oJ*XJ4C$rrYnA5^uYiNL+vBLr`?Qp}2~=5Iu(F1oS2K%+aDKZzg1*h$1O%Fa=CBbeh;^tVv^5m-%3-@7H1~p_oi0f&Sc$c<nPZ29ZRwEKy(QU&6fC;kkHU`G&HndT25SOffWoX*8ahL=H_KP<K<DIEzE=)=*G*gYg(KMD2l{&lJisS`}4fVxXX;Q68|c#Gu=;clXu`^*^R^WLYtk?#yKB(48<81&6w32c+yfu@V#T@cCHEc<CEtvdJG^VW4!4HI#x0f$LP6{r>VA7CRaaHH-SCGKCY<Uwq6+#YiY8e|d>MlKk7t5h{!ki2C}&1rhnO$TQWRoJ1H4AFKOew1Mu;vK$m)jtTK>CXnCe`qT4};33s0jAIX`y|q|Hf+Scdv*`k#&oUX^+cAuxy_@}85BE2=#JBmj;>K2hu#epjh9C6}9oVFziRmb!L1{I4UB;!|%jMaK#FU~jpBMh7ev*qGQC{i94J=vo%HJ!$e)#_Gq?)9WO35cZ?|nG~_LXGThDc<}y-ssHkp8T=q>xfE4gX36F$LoYU)Q!6Cau$RX)HYIxxU+l6&vZD_vbQI`mP!iTSbc{jkYVwO4fU%$gk}vfTw*}VU|f!eGDoK1Y(lk-b%<Wkmhz_TGfn$JGx?I8`i#FDEscE9`(o?XbO{b-I8pORQmq>@gon{GaxKRBNvv%i?I)GwTmMbWSa#^QY29&{jQpnTC$&XcAI}))XKtBj@sAs-YqZJjk=MiJ6PMDD+*sHY_)8ncO9{L$0Sx8Cc$K}u+1qFc67ojb?Wj>JhsD-l(wu=CIpH`Qbw~Nnl_Y;y=ty)jYXpsM%p%wv|CYXHr(63J69+ZSdHS{HF(>SWGXN1b6+jXG}ps!V=XZeqZ?9%cU&<llvv7*tVYSCOz!GdNh?XUMXVVvYg*>kEsIuVjb>qsNK0B+tj$UlwQNXgQ&!j{%+-p+ZI#j1EE+1tnIkEaG$UFlC7D)KEVhJQ#nOHE({B~4B^I@wb8K|YOtvMPX<ebR9b;iuzIEEl5^F}SM3`nNOX0THHY{JaU2JU`D2$q6G_5Pf{5)Sy-0El*Es3hL7HE;ER?mC3(%36t1t36v+X$Xn(})L*Jj}usk_D|8rdXjujknsnWVBD!+h@JWDUD3L?CouhSlLS1U59GgHYd2NvM$$Df@a?LXS{8>Xp1w-^RaWR(86N``K1$S2vDt%MnPoMRyN7B87ehC`qxw{i%iThmPVx0DKuJ2G!kvIMnSNPO;KYcn3G0PmZW@k<hgdnvQsUM7NoY4DK;@w5Rj5HGD(!BsJCA|w}zTS'
    b'QJ9)zWhGdklT*3IesRK-(#k^=q-06#+)<Nh8z_BTg)3^>nu&YkpXxn$zI?dRY^91#qNZf6FlJ;%)hU=%wrrJ}hSaTEn-DfBTPme_q&7u66|$sTAXdayVNBa<Y{^h&t%O9?6BH~hTEbaPx>jc`huF={EgNf9S!p$<EZbGAcXT&*X_!XUDkV$~oor=gZG~nwtVpjksO+jXDpc~+9h$X`TE(ixM#v*k6K$DRt)i;iL^Tbf69!9ROl?C|Hf^$-3K9tgY{Hvrtu16CX$)#@va>|e)KW<>)w4*gfUUOJNtlhbzI&5Zi)&)C^Yh*_4AN;uB4nC1ySbLhYhnQ*wn&p|GiouKfv`nd%Ve6+*i^QZp-qge#uc{4%F@^y6-8!jYg<8VYD-lNWns1{nU#eo)CQXyYSoI>qM|D!B0|)OirXs%4Oxf#nZ2>(8H(E(qQbDIZHYxn)}q=#+G}kQwMvmpMynRBsW#EJ*lih4kFPeWuMue(7>rhmNSUC&6Q#DIvnn;LHq_0wNwT)e1prnyq?uA$Ef(2^sMQga*_0km(MYl;Nw%%9t+Qoj62V(4wkedF#Uw=(i4aO^L7K&4tXpl3sM-Re$p~9ig&M|^*o;_>v219nEgCdY2901f8zr(@OjtrE-#H>MwJo-)*;!cFtO{%>(#@@G*rlm$jY8JO(X|v?YE5F*L0FK)u}W-e#-=ILTZI~^tW}C6QUMbdElC?GGij2QjfEi+mJ(KxF+d|p2{us3qy{yllLZ+fieXS`OD~?TY@0@+iZ)3S@zPUMZCkpkj>1`xI?C-0WwEw4Hq_Ehq!UQ8M3zfQO2V0#)H5iQn;>nh3az56YNbjxW5OGz+Y-epw#HQo*wMC2Xtt})>sv%oTP2ND!o_BW?z$-rG{ZHCM2Wxcb!IV^t*l#ZtrVIzlGWh3VoDIB4KJSUR9cns+}0qkI^`oKqW=2mVpP!tE7ji}u9jyyOd*!rscVf)mhQL#34dL4#;bx#8JQ9b8sCopYsQ<;mvF{ylw$?}!J6r_rgLx_RgoZ!X$xZ|290vKoBN!oO&0%-NcGtuLtuA(yjSUV=*+0h!feEQ-FoC8u|!EqKRFD-P!>s4U-7s*8i>O^Cs_)?HB0i{*cUVxR+Cek`uE(wPT?+X${XjmWR)h61a)KE#Xu;cq6>!-6Joi4bFaUPuM=I#%MeB~PwTpbw)x{%VumU)Yu7P|y}s<hx3ehgtl{3-l?Ti-1}ezU)3wspN-UBE7^ur57$Axt>+gj8;8kQ_kM_(FKH86`8ca!~Q6n`LW>akyN^N4>Bmoq+;cJ=&MGdr3YZm<Vy2-JoTP3lgM9~(+GO=uZHg*vl<G!0ek`3d5LzIgFDI$}9J$9C1fHo`@CAMiZ`R+wp*4dd%*xGAsr|U?&Dw`WgO@hm9qgtbDY*AA)BT==8Doh!PDTaotY7ER(WVQgT*wvYgplsEEt(94d5|*q;tTfSMGDuA-Qc0<jZAGTWT4dDJV``OaKx++)WHu_=wV|<Cwo0RIh_Q;c$y*kvv8^(+Ljy7q=W4mEXsl@ssg~~7L}CZ0K@mC1Ioz6(&Z!i%8ko|F&IR2^Nnu=>h4{bq?)-S$*IXy&m6K7WoZY&0Oj0rfOF}9X+^*K~)=Er`7B$OqnW1VaHf6A+J@d-*F|=%IC_)d%c)U$QQj;i6MvRm#6^aJ1k*O&uM#CA5*o0)p$*DC>i5QM;T>%G9krh%#EijS<hI4=s*#fa=ATIKe-J{O3nM4#t!a2Z$yrB>89{Ljr?JC=q23|RcqS=#q*AW{reygx%*)<l*5)#4&k|~l{uI_hT{+Gh>V_WuiC~uy+L^s;=&e)?NLKz{J74f>=OqrqQcIkmwhzbh6_eqn}SRkxz&Ct=lu*u`Gyp-^D46pP1W33f)P`25!^HZ3bvR#tDu6dI4x!uwwnTm~au1~Jj%VI>!>$c?#(Li*rneSH;3~a@dP-e~JS7hEfRjEMo!OB$B%1M$dDPmJJjYsG2&z1G@TvQDv#@C(JC26)IHH@2Li%JoYz=aiyWTe?gj!<P;'
    b'lq|=WbTq~`VlrZinQOYa_Sfn2+kQSizPrWjG0yyVt#}NjB#g>wAz1tFNQ!5UC6pp4{+$^V#!;n|T2H3;&phc#6v<*QCCFv46l<K>l_xnEhM6m+LIjdIq7m6ZP*$f1<^277d+M9U`*|<JnQAShrf5phXc?kye;xX~q{(78_^XuCf<(}Wru%NDF-RpTLo-qlu|Hm2)gj}dO+jLfNxvVTH<`ALl{e|#CJP};HZ+JI-IqIO3HV4uB59val;0B*qhXSaF%&`e+oH^|rW9ff6S`iS2$14Z{O>?(Ei{<tjfkV$4xWy5aMTh196J+J1zRDA$mA+fN+A(_gQ4--mXfHH!`nJ_oNS5_VlH&d!j;RVBS<7cp`&H5FFRM0P}ta$#^WjW*ozFZnt0?AB8QEPWF4CNoqp}P2*yp_eR*6om?q3plT$-6jV1c7B#_E{d)`!=8xa&=9o}Z*>8>ay8TH=}A|vh37ffGv97*P`*-=JDMt*H7RX0s0UYyAp_-HW=u=3C_U>7XKRZ)y97<qR=miTszjeGB&PUCY?-O(m6QR4H?qftytBy7xHH$SfLg~}fEZspp~oyYZI){|d5IwYeg+O@J<A+{!LZD)0ES*eVh64|p_O_;S6j3rFbRC4K3ZIUc)lF>!KE2Pk7m}@C!WC}=>S_W!~7&ZYYi!vWAcT0QSwIz$r>Ox{ETkm}H<>Xe`s1>$;?Af~6vYR#i_G6YJ+LcKwR7@1u%8Eu-(#WbKCb49yO>7Fywyb7i%PmzTn{8OxFMFCFURRzb*iEfiwzhM$(wTL=Tiw<Lg9U=XtS3TaiOiLMZ^L*(O|PE5e7nx+L?Z(YsULlIB987Pszx&?DhzE&rbf^k5fVmC88mEYEJWK|My(pk7PW0PpxRSpD`FzrmcW}@$|{z{RI1qlZBiR57q*12&n}}V*v&%~wr!HC8k#Lx68Xnkwx-2416J8fR!yz6n`2~+iHjoCWn!|Gg2|Rop7wW}a+~G0=9;q%lT&6AOG_n0_nccqjZjwGD-yI4!pSJL7FODx_}*udvnx|FfwY@!Nw#G?Oj?L`t91zD7{cse1r4^^Lu?g>P}vr>EUehp)GW<SlT=lVlP&h*NSK%X_h{IqR#(%g(TyzF)s3wRUvA60ZY)qmwX`VIVwB%*f`ls@XtlAm6|ta>&Q^HjnJ@hA`0HI#5t*`WDG4N-57*DX$DY^1^S4wC$s#CqO80-=O=JXTZ5XfxL^ngE$|Xq~Gd$|((A5^|+_hpwk&zY;PRAIUrU{4bq=|twG-EXS?Z!Ln_4nVmV6*da40wx3f{M>cEIx)+iQ0IDOhJl&ddyDsKf3>RQcvBY5d~3bnUu)1kx{5<gf<_)ZZo^>x0Zjt;G#fbB($`RCZWHs;Z?KwpJvj}?laVErqWWGMu^HQWRYOcuGec5FtlkECbMmnY{fGaqKeyQ%EoNfwke9L_qPw~>6wo;o2@|>8Dwo1TGm>vl+;+0`CYuXWUGj5K_sNeV@6<}_Yq8}X39jbrsg8Z(Us?)ojLOYqxf4CRi3ZgEu}$Gf`gT4l-@DvvVwvg2hwBZ^JJUXRC253s@_X8BzJCXYiq@~DWOS9F}{0@(F}w}`s<&^&zFN#x01Ilh}0>vrHYDI%d|{bwoRy_Ref>P)>VW=j_%QDqQz%T$xON0#+wZDm}Ux<Z9zei1}|cU8785nKZV;8ltgBeN(rM>ks3_cjT=bEEz=rAWl14m(X<$`Q857}rkaCTua5Dn!vC(^iAepG#TqZCF_rn{!>?C9X@6)`JF<*mh%uhM|31BJwes35Mo=k8%l6}3s%ld-h76VG@7n&?=+^jZC@iulzvFVG*VpaV^EDdYzScL-PBO5iNi9JwqDv%=tEF`)`g;ET+=*XnwSUuGWW=T@HG?zGxrCmrc5M|Jq}h=pKPvHziY!ohLcRM?#t8k=$fn)1KN^3(J@>V^(F0Uk#?oR-LMBA20%nrA_*L?v^|rEBlVO=d2BbkvMUq5dWeSOaV_zM@rkN==H2^|}LR2A2Q!GdL>U-Ugm0+MJ%@hPc'
    b'Sf*-J*3GHccDE8>#zF?5#I`9IjHD(-{H@ad+{vcYr52415@f<)LW<_<Spg`<reH=j8AP(ul)twQi$7n-j~Xj9KG!Ce#>uE-1x8aTN_SuQuQ4erKQ6_yWLA8fv?i2UQTw*<ryRAFNTt1GleMBR)N%KZ>hd-3Yeyf-?L=gXeO~$Ijeu3n5Q2i7;#`UOwu9|LfrY}D%aq%KkHAs|5T2|_Eu^WilWazd76M6XHYQq4G+QRz)yr5FRZ_(nlnq$LHVu&*3T+EuO{%u4)rnhHEp7ZZ*5!jyQ4n9tlpq?7QKW2_$KP$?BF&lvq7p`pNotB)GMd&EnSHsGVz8z)8B)e=O`9ScC9#IeDs51!XtqkW4T{aGumYPBHpLqyfN3>mty^Z1t84<(P}^))tXkNu{xx<?jLQla<=RtUuW~l48&=asA_e@f%flvugwS8tZbrUbufDEHG>pZPzFT^{2BnpP$w>^^r@h<ycb#<;eQ<QJYTGq7!nRPV8JkM7si=_K?AxHNsUv2Yh>I31lwqbaSlZiTR3ar7Dp;c+v0?Prhpl9qj0lMsf<D$2bP*dB^0!d4QJEt~Os0&59y$CtVo1LZl1_E{`R9b1FVA<!ZjFeELbEnDsM9YTv0_BFHrcCY$^%noHms&lHD=X;5T4tqvbORu$W=G|S5icVlnkDA|GrlHTgzgK%S{N0q+I5A`R+_nq^zV{#ksPLzMFQGwro4E(OxkIlw^xWshZ5uSfcZ|w8}F!*h<E+lNH^toD$o+^z(`~MEkM55hhU%u`cq)jEaMjsghmYq9~TJ^PO$|``#6OcR<aop=vc7QD$mpN9ns=HfD`vs4*$DmW-NBOPq4JXV-3zr%;xpq@y7!8IiKdYn9owTMV{f$O0w|C|NcZV>3jejU-77#L{G-(vXT`-xF=kBv{ffI_95;zE@_ZO(k!MnF`TZmWG&OqJC(8Rj#}WFM8&RK6>g>gGr5)D2CrX)WS#c-F!985qnKslMC;>cqTVZc8h8?iqxA*MX`S~Ts4h^lF6*hvrLUfsS4P%DU_2ftW~Y@$7sS^Y*meZS2AMSHndnPSSr2#tG4oN!p5U*VvVgu8xw7-SS|Odb^&ZtX3SBWPzg5MWfaWSp|CBet7<E4qFW$Vu%)pzt74lb(w1P=n;W}^)xUklqZ=iw6>Dh&Y43E5WhkrV_OG99+S^gH7k3eI>5MBxK6>Ni^?59_G?lvCl+9ZaA(pSFSOwe9*1Am^yD~x&q>zgUM#YM%tU+p&qgx=fmWwHDmIjszDKCC}ytJeUiLql@G_<2+LPWx3j_a+VDv?PgwPvQwmiE{k1di_3lG@T_-)*haV$l)!9gmpq&bukvTSm}rRd#gH49wQWv5hH5<GQ_7%Su{_D;YH!U!!+EzvsKf;^@&8eM;m?8NU0o{WbOF+D%NY>~57lEz?N*aEjW>Q9qvPw6;Q;Y>AY`Dkd6LjY!1NG_05Jj#j>0lS+i2ZPpan6~d{#xR(QjcB4}p#KZ!VdD`WSgr!sWU(>{|>8r6T&bf;WSgJ9ZN$0()@|MxIV9aQY^R3aP5k#2GvV^`LznvzMFvgTIcXkRe*{L_rU16+}jgt)}ktwo9ENeuJMq0nhUpeM$1cq#>`u9;X$?%JzMHVP+ZL(EDX|Tp=WTR}<Wj5MCqcV!wOv<GfoO0T=W>XYz;&jcwh{szMB{s!sU{+x!YORRbO_6HFwAfLrHmX^+7K4%6DIU%-LV4V=pxQMj=dQ-p<8r9QZ5syE%V@4`xuX^~jGHp0?>nw@U!(L}%550hB26WwBBo5!>1&9IDlJ<^6BeUr#AJe!NvSLM+x};fzf+OF-L~Z>#?lq%S9zUSOd~5uvRWy(=lAmQ6kl$Yu}mbk`IhF<U%z(cx|<p_8r<xp6tuByTQe;bZ!H0RA&H7BATy7+ccT&Alu|0jkuori57*A~MTD!F$re(zWV5Z-)NVt~;nGNaOX<En?L`&|EAP4qF%^iCBrIlK&i!TPjfJ(1qZ@4&vTcaIR>w@Ovr$-=U1=L;)rFN~Cem6l8nYM2'
    b'ZC#|A();dT^tU#&V_4J?YZ_pY1(Ig7GbNO0NtGtb$LhxK@!Mx<wIqG+*8UzU*Mhe?QczK%+W{2n%h$Dp#YGlHkQjV7R>>sCTeQ+5QisEvT`Sq+4U)9QM9C#eNBr%&LRyMTXe&{cEU{*l^xO~5=$HIXK6fglvP(szC8*X2Jy#=8-a1OnOT)KV${LJI5|b@vmMx=J(YB>DQkw~_Fi19}HZinXixnxPsg{EYNb|T9Z2;!!`p$^0C9#VFWYkiawHBsgF|oc~HM_dgD9A{Z6ZUi;j_qH!b^Kk`8-5zDX^{oB6iR9_XsEHa*pk?(LwwhE#jJs2@2=4re(Rs4>KRgNe+{<a6@LA?(Q8cBlA)Voiy8}lu3v{Vp`oFO(n6aNj71wsAIx$R2k*L5z47GKTH2IENtcV?I%uc2Teea~29(xJMrN&iI8$=s6ii0t*`(D7Z};7{h`~n8sK(wm7`|6GU3An*ux*I6q$ZHXvnwwj9#=NeUQU*cM$t${(wR&Mo>m8&E(O?Pz97;rjf`lmO7pH?moymE%A*t%^S0#~F7DW}8s`e6jT=JAO+Fo74bqww8zjL;PStYV-J(j}gnBLC9p{~BiYki|MT>q~=GODB&}|zgF-D_kqBU$$Tj{OK8(zLv-e|U8o6LENwkR~EYbw^(im|MgnP`kqT2mzyl33DO)LU4Mi)>O@(Y8%dr4xAC<!UQp)FrDywwbX;qeWzzO%au=W=P7xWwMPaN|{?^m{BGg7Kw^7N=s8KCdr76sS|8cn6gt*8KlvR5@|r9$(l6`MKqx$rU~Ps#A;z0s};63D{8>hwXnr8My8>*)GJolrbydRD+<MBGg>y1g-S(QN>L4|wo!@-VyM|Q8jV{L8yeaw#vrs-HMWZTYUx^y7PYic5k@VGRbyJ(qg62_A|i`r3TE3@md4qdn<Oc-WQvkTvbL%zthS+;*w~h~jZs;pVoj-r*2%1FRTYb9t7yq++YybW7Mo;?ERZb~8m${9rbU?*sUt~aDN`hklGL8JG{VfW36vr=r86oDF<Lf?tW#<>)wUAM!dq(1wk@hCqT0q;wlOl4#)`(a4YriEM9B?Q)>VsJHVX_^OG&E|%(m1mCMjsj8Btg*V_2<?R8mx0)-hIQ)dE`>+AWQ$%3D?`iX?2Uk~EB^Y*8a*l-i9<tYu+~TQ!(eTEc3?O@v!aR-&<?HmfGs*4ok&Ev+(>QA#M<LnPU#D>Vwt%FKwZvQ1i&sMyFDN+m{G*r<#alN)PgEvh!7QrMQ%Wd;;T43^EMv}u^JmRii(Em2XZsKrI5V#ySwGQ~4w+8S#b7RscO)P|iMWT~a5lNE(+i8j$z%GyfVm9{7pNjBPzShX<Hks69aM#eKp*fKLTn#RSVG)zRJ5i??DGb2{k#I0zI%C<$Y*sCVA*^JFh+Z2(hF%}Bc%$UVgYM3H|8f2E%D-xCpsEV~?WR%*lQ>GoPHLO<2v{AE7WYTREnv~R|BWj7LtV=AmH7S%Z(?n8OO(>L@+bcwDYQ<q##ItE_D#H>`!M0MXDVrp;mQps228~G?FjYaSG%1ovG(=(|ESo7c>vB^tidZ()keZpPtzxjDiZrOTj8$V%7R@wJQzS(c#%fK7p>3vHQMR)qG6bN^sj`V0fi{hb!)YukgtCKg8>ZH278$ge2^AEG%vud1kfxMsQqhvwBCKs_+BA|$Y*?u^B+SjSR4Wp1dfa9zFoh*iCMl9^l0p{DgIb^}XjMjx(_<!?ET}TEuoy}<GM1^aL9vk3nT<9wWRi@Qix!ZwD3Z)X$|@m>C5;v`Sra7NF%^?$QdqPV3<ZfMERd1`iy})JX*7n@5vJG-VVWamnU=<}ZDUw5wl%b3#WqP6+M5#0N`@&K$*p3oQMDTpRy1OxGiaqV4My4%YMHj!t(B#1qKPnKiM2r@nX<JTD`s0EEZYl3lD0NB+ASJO8IvNbSvH8QiIky1Cfb>sS_(>3HVVzNXtvvFO<2KdgKcR{ZEO`5jcm<Cme$FQQ$t8eqZyQuWWl7;Y7<eJ8jYy7u~cogHYn6ZY?V=M'
    b'8wErdsFDz@Sdgqzg>0>|%(T`N+g555Nn~qDSf;Tk*w!hs(F-xLi$XLqMMY>V7}F|~SuL!?G%*a>MAc}tVG~fch>@~IgoQRW7}y0EpskEat79nIsI4;FV{K8RXtA<n)<V^$&6FjvMrvV{F;*%n#<8k3L=;Jq##L-3n=1{JV+C!DrezE$HD=nI8d+;Cq^mL_*#m8fwObo#(H1r<M$}nLY+Bh0*xD+!8%3ztk{X*v)QzgGpj#-mDN5MdgHfc_m@5?68&Z>6NZLTzmfBNj%WasZ#!;9^v?$ct(<WldHd{pzv|3XJjkIl(XsS$FlCeaYm9r~ijHs<Pki`v~O9-&ctjw)6mfEr~vI3@}ZCb&NwyYJBHmHVCV_K7KiAuI2W`$c;!qthj8naPG%|mKsW-5(BH6|@+(ri(*TGVSBY6`}t#7(kTVOY#<5w%H1*tH^JGg@Gou|}qZrqY@#8*G{=gpFy8Eo6*pDAvVlBUXwmvsg`9O2Cm-46`g2BT0&~Vl_rqF&jmbXtOb<#uD2kTV_~{($vbyiY-ML&|^txsM$4WsY@1$N(~m7Nmxy>jcB$lv8bZeirW#bjZ$q<wzfnoGD#|^#-_rtMq-6+MvF;`#cF0KDAlp3O%WxNMm32x+LFf6ZIfGI#>TZKt+tIptXQ_9jZl(p8phf!txU93XxkeW(N@W1DAH{f(MF2}jTMVli7c57jikk~TCr`TTN7eR7Gj8kki?i(5|o=_s~SUUHEocMQME;~wks&iQIcY|HDyZ!Qj}1ptkFf9Rhl56+O``M*_f;tt(#UDwYFte6<LXEBTa-<V#!-FD$Q8hHjODOMTDsmsj)IykqLk@qKeAQWSWGOgc(Fclv_okSg6VvnrSqcpsbkC%80T_f{LK6ii*joN;0O~7BxaqNNa3bjf)nbqb9(FnVVvWv7>4=MX1)>B_)lfD3MIiwVEbW)-9Gcrdf)KG#X-S8)Fe{5gII^v}B^Dk+4M-0z^@$Y|V)lDuOgDXi+kf8KN>o&{Iu-GARp8qR?rwYD&tAVkRV&lN(wsX-ir*Ol=!uR2bT3wT%XWW+?>QNm|8|R>h+<WX6q{*_w<bl~Ed#Wf;cBOap9<X+}(&7L1fhiIkOzB+X4&m~6BdrZmjR%P`wTrfH*XQY2#<vXo;|mPp018#304BU+7$)KMc#WU_#!8nHySl$o@&*345i1u9!gwn1$o)+*YKqT43b8mbu>+RUpInlNKUY|5q@Dm9{u8iFb|*xJU7Y|K`Yv8jPgnOTZcD5b0`ZCF;U)Y*!~0VcHw8pT;EF{y#9O(jbdl$2yKMva2C2DU64OxndrZCM~QBW;bgqN3Fn(XER}S{byFT7sg~XqrK>CblhEnu<2sh}yO-5v2nJ6^*M>YSD{rijqTWDK&_(V{M8_Hlt#TNven~V`U7cDAk&oluK0_Ee1#}7QjWI$bc1S*+PmYGYpEOP!lRPtZY?fqYYA6BsB&#Gh<^KQc5a}YAXe{DmEgFRyA#nsI_e+w#g{XDX~=6iL4sh)T>%G7^2a%*+z>HRHGHMQx&ygL0PtzHjyo;Wi>MjW{H)QG?vJTtxCw%vNF&j*w_?oQ$VzZqe#<aF&ZK%5{hVK+9ZvJQb9{aOpH-$GYHVkti>4-gd$3fO{5_kY_llB%4E@)M8?^+1+=Y0QG$^uQnFhL)fEx3Y-+~VO|7GCp_xsZu+rGlX)#RNnh=a;)Yfe#+BK6{nlWI76v9?zR>`fSCN#rR84+Zyri?~`H6^thQps3Y+BS&R#<j7Kz*;1%##n%)vJ_(#Ce<3mWXX#bHnz4cjTMGPO<NVRwxFyv3|2Ov)-@Fxv~5LeV%k;{TL!5Z$u(tVZHm@fO*XKyYS=vICQKPX)KZW}(PY~anwlV?pskIyCdzDSm5PlRwoxgS8$^_g4BBYZM3hSjO`|Op6%zqbmNb;8*$h-M88InQY*S@eR@kb=Hc7Hf$p%=_nUX@RR<c$~G=nu_sx7opV5V9vZ5EADwHTz^QBny=L^3U`6qeg$+gl83%E}DMF|$b3jg*$u'
    b'Q)o6VV%bfG)LPB6P}EUdWn(i_6_jW;HBlNWip5o6qLQtRSha1jqBf&MWo@=mnX-j6MoUW87`3AnlEg@DR*kD0VM`^08yPAq8nLv(Dw4EBZ52k1L2O$_u~A~ANZKl_N@FD@GMbD~+fy=)OvN*5C77hPWnfliSlE>m*wM6WRyNi)G^WZhQms{uZHsMDpv9V+Q$-TXB~6w}(wj3{HHswBl-osUj9QBpnPS@%XiAtB5mA!Xi&iQXn<&|+QHn68WU{ESgHTawHBwQm&8%42n`25_V$)5ml#nz@hCwzm1*}vgX*6iIjkegeC8JbXLbeLn+FF^ElWkH0*qc?gHcMG6VYHhOpxYX(YgAiBXx2ko$+TKEV_FTgQBk(W)+-j)OIX&UXxP>(Vwlv-iz^tT4O<$usw~tB*pX%_D#^4}8(K|lSk|K(VA|A-+Zv2(2CPLHBC`QZlM0lOl(P!0jL@iJ1k9<J&8R}uVzf;ySg;kWZK}4)%FIz%Q*CHv3NjNm#=>ISBUrOGODKV&!y+RFBEgV~ENIq^8nH$Qs~XXnScusym^LdI+HFSEt%<B`MQo<ZWo@+^YNocN%*fUtf|~_vTWK(?tfnMQ2F9rhnKIE6D^zS$n?}<jki=U`WHlzSi6pclY|_}#Qd=7V83{H`BQ-L?q^(6`Y;BE_qT5DGY*A_|q}GVq#1d9EqiCj7Nm(Y$S}l!<n6#0Kqg0iPS}Kah#>7x)wl%SenWIHwEs~ommSQFq1xZ-3wTg=xh|t+-Oq)_vnuBeaObU{i&9XshvNkOn5Hl7d1Y0I8C8VZkY^caYiwUD>qR_FiX0)jql(Z(rv0}C>V_2fwQdDHs5se`wEt1Sa1z~NAGOa61CZ@(~Wg0S7MA5cdteVKtH4P?W3^IvCC2X~{whAN~Mij!ED`K&&8)Dfakk)3_#jzVxFrlRrNuvytM$MF(qS`7d+cFdunIkqqlqoc|jkHyi2@Hm0nkJZ(5~#HnmQzyA5@^iSY|T__6^mG{P;IQt*{al<+A7A|M%bYlsz@|rY-u#jt4Nh3Z5j<FVzHxWqQ=GoB-B+U6qE&}lT#Bmkt`XqX4^Ea3M5dH6f;C)0BB)CR3arwBtf!9(uOgNGe$9LDI${*CW?ry6q*u@NL5DGEv9WjsHn3vTFDAfsL=^B8YGHoEtC>al+sNr6Egy&qfujRCA4d3s}|8@*u{%T0b50lXf_QMmRV&RGZbo~sM<o%Vzy1ATC`S;QK%|Nv9w?o#)LMB5E@WPv<Wa4l4(YSAO(mLic-W4sL`VYCXqEV7?9DGB@tNI+AAj7DKuolOxhV`HqlxtEs7}2XwykH(H3Q_Xsw#nn%0KYHWD_f+N9Z1Ws7S@j8Upg7Q}>MNMRI-V$&>|+e9`?HkP!eNtL#0D?zkWr8Z#&M$2ubEomu6wju*+Ei+P9jG0ZSB2z3x)S8eM(_*l!!qqkrVpg*yiWF^FBHBr9tu$0Z$&HOgX<9bPswje1MJ!WlHcJ}S6{3x?MoKJVgoqL?6H3`-DYlq4ilQmDv`DKPX`(AK!)3PFGg=zkF-1{YO=W1S7F5=atZFSn1f{WQNZU}&tWs8uq?r(`8B9?Y&9-Gx5sXw6sgrGJ%UP1x%tpvXD1@1k%{0Xj5|Oqng&1P76jE&=tYT7)Sv8?7(VG|uw7|@a&19rzB(xeN%&SF;G*W1_qNJHv+9J`dh)CNO18NOL5@@zEOqB~Xv}{&NG=Wi!GPFw>6q%Mys|q&5^)a1kG`2{_Qh_s2AeBv8H5jcnRv8u~jkU3CY-y8Gk(LIi+Zux{DA=}4Qed_zG>Jiml){qDvo)C|rimdX2{h1(+9^u{jYuR(G}cNmNs>&(G%_R<Sv8QFU}cFcG9=Pc6m1$xLsKm?V{B0*ZDNXz6&lF^V?>f|7T8HmsK&;~V@lDq%%&D*qY{-gZ5tIPwMMBlYS>M&qAH6Pz?uriii!ggT8wH8YD&hjv_vG!7F1(0rqHHkHMUz(rZGawjT#e43p801W|LMlQI?1%OC*?ThM6eSGAd$?R%Y1SVyL5S'
    b'WZDZFstr{5?X|fQnxNH#Y-rfTr5H!Ou3|EH+T9~eLdBreZ8D7sh-M*`GK)#06|$C6D#eYdH3-cHEs3e4V^nP$8x<olTWq6jQdN>z)Dkqstc|j^T8(2wXp<GQQ!6%vg<8nkgvE)7tcF6^tXpbQl7nrriZl~tMYKk#G+``bTS#o0Vo8X~OhlCw(zI=nF=}kmDH&UBQYk1z+i9d(G>L7RD{5>giD781tc^va%1UchF<B_2#LU%1YZgkQVrjHSiYV2JDot$`iM2H}YDtS?#jQ0OGSV2>v1-Xtt!Zj)q}a%&C6a=XgKY*zij}6Mre@h1RGKKFiyBRhV#OILD6=UxqQXhA%2h%rrDO|DTNF05rM6K7TPro1B-NWOGSzJ?%E-wG%WTn+Y)Z(MWfrh#+R3qPO%0=Bvq?#0%2Jt;B-Ru}GMP$~QAEvaCS|0x1evh}YHcAh%0!C6Yaq0<1X{+$Lq<W8q-7c!gk>ztC0K)PjZ$kB1yq$rwv7?BZ9_JV8%WxwB(lXOQ502;R>^Hy3l^hnV78-1t&M7>ENxpvZI;1cVuaNi8#axNg>0d<Hc@MBY;0?65uvh^Ox89k(GhAPiBV8dB*{d@pu$Ggq|;j)QL&k|lT#LpDTyl0lr^N1vXv09&7)XG(rluzrr8N)rqs<<td!Xs6l_~1TMJ~gQ%goF(<4=*MVl3wENHZewy|bwNwp|zDmDn&Hbq9&6|gk|Op=R6scnkPA(pl^2HJ~aqfu>CVOh4tV=H2VDNRzrMKP--g&5VC)r!Q{ji{*6Xxe3Ln{7t6lG-h{N{vCRRgJV(sFJi+z-^E#6h)?KHqo_M)LPiqEfzL38BMWbqSli}+LJ}C49QR_1QJ6wY_w7q#4M!RW+_E2i)v|N*x8mU#;8i$G`15MsL^eWqS`I1MySD(qg0hz3~35%tjTPqQnnjYZK%m*YR1h|1qv0mQy^nDjaH0nRyCrnqalSONo<jAU@fv(DK=5G8%WxyZ6w(>qiIT*mc@jyq-ey(rKy`@+e}S1rexbGShN|bDncPNl@U}?t)isc5sHejlGeetwl>kW(N!>&Nw%X^MQcS#qyW~4HqmQF#*Kqw(W7G)F+wuUn-vm^5n|D_RFxG)wlr#)wlZrL%#vVIl$oJr8djo;MKHA5w9`f=K_r`K)Rx7uMNms(8r7OMt&3?ZWUN$DX*FmzM#*9|jUtMq(XEX^Q*4w?u@$v~7Lu5jNun!OHr7(nwi+8uv8dEVrehOEMH5-Jjcoyqt+q-kHr6ayF;rTkV97;B);8GIO3_*>q{M4tv{<ohS~jUG6^&Ll#T!PHvQ+`2Su|~CYAnMUmMx+TWM-*lBT~(5TPCAOw9zt(B@F=<%*7>*LIOl4(TuZEjiNS9OtzZUY*8lCOJxcXHl|ZT+eXAi8)H;$v};9L#;n^IT0{a$R)#jFHri%mV#!R3WCkozY*LKYW};+<#Wb}VWLhZO5>-;#ie^?ep^6IHvP?$SHASODYh<lK8Yz-wlmZc0(Fmj^rLm=0R>suDY*4giYRolkgw2Y^kyAv?6k3_I3RGB$ES8ig#*vazMzm<GY*QqtsKRDiiqk6@G=ftjB&16PsAee4VYHhdO^QV}l9DvbVzEgO)iq3$CN&x|i)E3OG*GaaG}}mJrps+WO=@Kb8i>mcXxf%7qgzR`iqj)CEi@WaGg!vVwv$w0Or?`ENs!2fnN&=REh#o?WMCA`($fW$%*<*g1(Op*)J15kNwzh#$rRg0OEV?1sTxcPkVqv_QbshwDK;wvQ5HzFM$Kf#jgvCl6-A`Rf-4#}jhjY_skEXX8j_kT02VD{Rw%~QMB5nCD9Ti_Nn<4>$YNTFn^a7!Q59s`EtG08hK-m}jW$G-SWRqOV{DkwL5Q%-Su;%&3Q8i|B5KiWVv;DTBNl^FF=}cmkj6DM)=Nrlnp<cs85K5@Y+GX%wkft7TQ;o5tx0SXYAa!>EhVB;VVa_%%`6(yNUb7ji$xgHS`CS!OH$1?nQLaorJ+X56*QTJX<IXFn5I@Km6RfC5nDzy){Prr'
    b's<EpxCW}&QG?;Cm)M}!WWWb6f#kOX#wMNBaFr}e{7G}0u4ND<HV5t&H4N6$DDT>IH&0-=75;B@iVv@pb6GlrRB-1QW5lbmDk%-hqBQq-)s);o=SlTf&X$gpe5MyMUNUWK$rdpY4shbp#V?f%8h{&02ma=4RwVK&kH8o(?R;F5(4FZ~xD>6!CBt|P_iZKLZMq!F829q->g2t58U_)fgp)~=NFh&wmv5O#9#WbQ&*|r&&g0@OE8ciD{%rev_#<D^I5<ygG+bNkE+Y)VKMQJL<EUk^G(MBndMT(<A1+r=^Y+90`lu=kf#E}(72-J~elT=$#w$YME+a@;6B*nEBwl=AeH4<bAWHe}|RwBd{Xp%_S#k7z^14Rib0!b0Fmc=4enA$^8jf#_4!M2lXi(=8M6AYL&j11cXn5j)OV;c#yLLy}>$tfB{Kn01KVw(}7l7USHQM5rui$!R(5mBhpMzbR#O$$XEVypp85iJ`z*aK*i2(=PGWW}InDlr(v49!|)X(pnin*mBPX+(`O5G-g)j6g(|G;Ea?ih#6H6j+MXV$oPwTS-M)OiYVwDQYP*7?Et)TWMypjH4pSk|LVX5^9Px5w)@=*vSP_rHw|ELrq3(QL__cN;X3>LQ0vHVg!+CDm8|RG-xu-K^Uc&#b{>5qiEACSec<CHdu|QHY!>sER?8;VqjS*NoY$mLo+i)sUswbEKO-MVQQOfRxwLVk+W(Rw6L<qR!eQ9k!>?tvswzaf-PAIY?T{GHkDe|(FU}X+OdSQQH5hm0V5WfOxmcSnp+zyVzXq#n9DOwW@{$fZKR5=ttQq=$)v+Jwkc6CZJK6<teK38%1c-(mTjh3L?%?s7?iS;F^Fv27D&koO0tS8D>kgeEFx)CV{IE0K~c3zZBea8*sNO`l8aL<qik$#8pWuZQHm=m8x;|%FxyJoHMU0CpvzhdCXKO4YDSb;qRM7%Ge*f2YE6p?DT@h_Y-pOKkf|#bRAv&*6Ioju8DQBdB0;uEF$o$<O|nTF5^EU^W@co>rKOrI!$y=W!%Qf~#8Ank5LzrIlEt<*H5(O1sWi(KWVXpB#)z@3m76solL}*EiDtr9#Z6O4GFxJ`Y}DGeQbATW!BHCqtX4FUZIam4h}y+#1#DK>+fky8v9U#H(Xp+h)h4wX(N&Wq&6$>iV1rQtXk=0*#9B6rrmAKXgEVQjVvGj06*aaf6Iv*>qQ=`A%|#7q1x%u1NoyoUVr7<ERM~BbL}Y19sAf}16wxMSqhbk!mIE^+R>e?OW@Tk12(}3$XcVC$Orc?+v6(QF5u{m~Fxj-SYBMz^Sw`8V84U)-VIxfjMU;wWq^QxYA~H>inMI7W%pkE*GA$&s$x)C*p_3SlMKno5WKd*NLj<#Bk_?kbno&t8#75I9i(^z-G;G$BO(w`&8kB)DXr^e>8IaauR;HFHDO+HpW>amcu&gqhR&7nB0<yC!ZIszswiLpREL9X0g^{U>YL?lxD8Uw^S~W=#teC;9ltrYrGDBrHY};ln8#IDMiqR3Vux$zoG>Q{VB1tVHNl__jmMTpwSep`BSwfOnBNkH(l@<|2F(j!fNMaVo$xRJxi89hGno=WSM3WhqMvW^1!7NP81VV`z#wG}ujI@$TO_DKCkx^obDKe!=YatUhSxJE?G?uoFqZukT5FuhqY=wn3(kuoD3o1(*VFM*#6H!trrbT6zY=bc*EX^`S5`rU1Fr*>0F@sSWW|2*sQfp$yCY461OqDX(EhVvu7R`jgMqv!eHqo;cShZ{=wHs7g(NSX-+~_qjvnvYOvaGfe8mMU2O{CjxicPJiRf=0xEoh@;wl+eon@yOkZIe(aj&9u7F}Ai?ZEI$bC6vY~O(3k<EGuoAhGiL|Y*dQavS6%MDAloyZKMijQv$PPHrs3!nM*R2vWlx=D%mE`t7@rRMO#RvnkK-TNT$V0S+H$Xn<=dsW^J~t7_6qCh$Ps{Q(C09Axmnev=-5<YZVb2DOM^gL~Ui7!Bw)Bu!hx5wpzrtgi~ZyX%kBnB8*a)v{tcg7OiNF'
    b'29~8VwrVvD#bL7)*{QI}W)vG*!zr@1+f!{S4MQs{7Lp{vW)WfwA{sW;Xx7_MV??E~Y*jODjcp-KrHX2jQDI`SB{i{_izq`Q5irU`Qiu`?YAr=lmXb}a7A=V?Dvd)aN;Qfi#?WZgnzWWA+ih!T*ime$M$0gxZH;2BtVY&~wKF6d+ZD9S6*3~GWZ9CFNTjn;v5jQbHrh)J*eo(lWMQ;Mq_qa3*(|baB~7u5UDsPOl3=KsS)sLvgJ`X@Q%Y1OG^~lE3e9R+Ewe2sC7V#A8mT23nNf_8S+c^?6`F`^Q%FTcWr|v6&6-L{M3SMAgvpWyricIpBT*Y;ShgaH7B)?ZWoclrmb7hTwv$n<rG;&)V>KA9flY>uXxg=ktc9x^AsZ>QlSUN9Y?c*+R@q8zv?AC`YN**uV``-ate_OwW}%x?4BHW{Nn2D~DuY=ew4mCFY?f+N+DMxvvl&f_+e>28GEAdVwzi7fMQVzm85T@zlWC)4NiuCFm2DQb$~836nA#;;z?EehMU0y^)LK(kv=&(=vQtY%5oDVaCa?r$d)r#&5v*#q(XF**VVaqWZCI_dDzT^~F-$`Vj7bD02rZz+vokFbikeAjv8ie_X*DUMV`zyKY*{o(4Q+(j)M!mfu|y2mFh;>NQx$o46l9^BM6(evgiMfAF_b|K8AU0jicr*Tqfl(bjA+=}OKplaEweSI8(J->)o9x(V7A(eX|&cNTPaq_R@4cxGcvX^nAo(+8cnH|ZEZwsZ8XX&2-YOkEvPoOt6~MR3uUxuQWiEM3NX!x$!cwzOEFD}Q!*@*64t3AnM~236bnVRL@G5*t%)mYW{W|kjW$Ucrfjh>X(LH&8&Dd?4YehyD5TmnQ%fbJv9g;IX)6+&M$nNJ7TDA>Q)0G8!rE4?nXM+q3dY$&s~b_a)wWYnu~^!+&50<$mdKfA+L9>>VQUe!jYh0#Hc$&uNd}TOWlL5hr9=fV)V=I(S(K#8#fw5D${|BzXx3>$WT;A6Ow5ri2aR)4Xr!W{BuYt}O-vC;l1(V8N-IT^Xxfcv*xEsDR@+qCQ)w-b*oxV<v2FNmT`?lYR!AzAQf(G07HY~gN=90kW@AR$EwWmfQX5#ZYAbl!x@}n6O`%OR*u_?YDq{<~bZw;6H#({{Wld?BEEa=nS_WE(gH~i?V@V-EV{Mj6NC~z!GE4dHkw{}oOp{F1TjFfz=X|`gGFw(^$_i+*O{%jZYGzi{kW(n;u5D<^u~|0S2%^+l(o|yZ?T^B_6^mI7MzBdms5ELVgA`geVHSlpQihUQ3TTq15n4<%nG~fE2E!XMVxW+$no5MlqRiE@TQgM6wyAB2FlACn7;4)YTWPUtQkvA2S&VG8u$I&ftea+wDX><|NM@QCDveadZIzj&w#v4JOIn~UWU4k>Nov^Eq>`%@Y{W((Bv{d<L{XB+!$!!EOqqr)B`qm7GRc!{TNX<xSc^0gN=c{^(X|wcS){QDl_CsfjN3C}q^w~zTWo2iZDUN#q6=lU5waz#8zpN+vYOFb7S#=;n@d|wWHMznY-%+ORZ&2iW?MqZK&@1!&07SDWfC=M8y1a~nv81Jix!Jw(qyD%qDmqxZ3ZogN|cmItj25-wXL8V6|FY4rWv-4D1@daB(!L?idtJSq%A~N5|uPqq6%qdv_%$*)H7yej4~OD#?hk%lw#Sfu|>3)+ay#hjbmhKL9)aVNtP`UW+_b4(-jR%877cPEG4EIEMbKRl!R$!(X(XO8c}64HpWe&tx*hVDXmi>P^A#iq^8E&+BQTsq*m3iTTyLEY>8VUt(2Qlv1~+{sas|Q*)3X{%~>h6ZEbAIW~vGa5;T%#tjwm&3JC?ZjH1>Q*4BuTwpfESr72?3nvz6AOe-42k*c6tMK;APkw!LV!$w&{Ri&k3W-VGWOtOTPLquCpri%ib2{D1Cnx>jG*-;8)n3$x=hA73dR&6p98Y!h4X(ehlOA^?Y!D3peW=7j)RE!Cv(qdGJV`&Vmt(vilNZ8t%*0L3?qgzR}7R)w8n_FhqL9uKlTSH<aX)=;&'
    b'h?WqGYgBC%iY%rxGa8B;HZsjL)|wd7iD5{RO@v6HN>W8LQ&Uk9WtOsAG$M@rv6ymXl+w!E3MEF$6{Oo4Oh__Hm1J7b*|4dx6qdG4QEbX-qKZwWn_8O5HJW0@A(^o%OesdfLeiS0EJ)a_WZOlIRZ+H!YZa|CCej;hWGJC3*|h~LAk#*|jF|#Tg{lp0ix$a^MVdxJ#Aa%XHHfjKQ#3@TTLzTW+cdJ0&5g3rh=q$~rHyJWNNT}pN=n$xD1t)8QWk2(VN9k*H71Q>lu9<6MT1F%wPe<1lVZlnM9PwdvfD|KB?z*}OAxVYM$x3T5*rqY3}a$w${HD!h-lhvGLo4Ric}j(gwd8w34+Yjg^d=9Y}q7fi6at<Ou|w%p^<2fHWHMih>{~2Oj$9kNg4_=Ol4BZB{Z1STT+=ZNtmXkk)@KvRFxYuY?U&~$dUz=qH8qSM5bwInGBhl7{;Q6+L@-NWu&c!GgN`2Sdzt<k&TV0lVVCqMV3-oF*0GSwrt2+SxORRnUGj)r8Oo%6h=Z&8YXC>O(mLTHkveyq=uOW#i1)fQEDS?6m6`ND;g=Hn`FtN#YF~*VqmElhDu6QmW?H(u{5J*gCfC1W){j=lNhL`&5ELmjRYdel-Uzw3@HYsD27ZjkknHpC?aVR#<a2`D@<XuijtN@MJ<Fi5|G;1)>P40+Zm*liIycawkt`tp@VE{D^go%*)~HYn@eLNC=$xFVzyN<vaO0_v8x+a)D*!WwWzGp6}GHNqL7kc(4~V~i%4TplE#uOR@7=zk~Sfsgsjs^7L=tWiH#<+F>IxRA}KUmV@66eTQM<2L{b|}NZN}gES4){MOMYDV_Rahn#n?2CQPPQNkW=}w%Dz-nG}U4EL9Z{nA+A#nX!u4(WtRWjTkLKh>c<mqBbmykhE)TMywlDn^am7inc1zv13-jDA|%ojU@<$GTJS&*0NZ$D5lD6lVFOCElOsY7DZ-dl4D|-m?p*zWhgOhR!UYzqSBB_21_+jMX0veij*qYOBIuATR^f~GR&mek|IrLszypuQ%YI1XvWzssJ1jh&5Uf7EXY<(q>UR!(=8<lVhJ@RCef^vn<SAW(S)SS8&M@1jT=bGV+NZ8CYc#1!(_2ZL`>MxSuI9GGKM83En+AZGg34VWRPVcO-4&56G%c(vXd<~MoU>@GifBtGMH*0)=7~?874&rlN6gtDIrmjB?g)`fTE<>+eS9iB9k(kCJB_Y6`K%N2{N{{)q#p2(vt?+4K))B3>t}>CbL1L*(}f@C5<o(7?O>PSu+_)s*_1!EG*ec5{j8cio|SDv`h(28itaF4Wn4AC0QhhV$8)fV+fJ5k&8wWjT;+FHW4NY8)X?YOh6Mvtpo|Nvq_k<F^WhdCM2Sas7*np$u`uKme|I|%(80+whYwRlV(XIh(si0iDrpIYDr{FP#GmGwro~PFtnN)Niq#EB9W+QsM<_oEeMTGCK*skBQjAbNfw0|kZ2OdtgzWAqgFIyMY5(-G_Yu<VN52nX;7q@FwD$hsWfb)CfPQbv9XH4Ng-_{kz~x9XsKDG(W7RtmIT?g6e%n-8yX8kO`@eHg(0I^Hki{`O=P68MF?7BB#c!iG+3i(85T5DYC;OZii%|w6lM)6ZI!ZAM6eTN)SB8YY_e<u2(vA1rnaggM5wJ6Xw@_(NEw7sVIydxAeJUfTgB17S0ptNsirFylS)yvMWjiFWU~_{AxmW#jb>&cm}@4a*+5JZT9V01RScw&rZzUz%xr?D)uc%#LA8=GB1Wbu7_!pE6A@TRL{v;;Mr=@QYi1QeQAj34(o!)=EMz8>D4H^3Oti8l2+E8!jS;C7(MejAwrNpBh>~WOD`P=Lij>PBEoh@sg`-AgDT=WbSk#&@Nn=K}DU_(wBWX1X#cahHSj9FnlxnS#){9hV)+0rbh$tGGVT}xCB$A_OLeyJ)H=Ww?VzG+|W+YTeAen$sGLbNbq}XMnCYd3#Wv0T~R9Q^4Ce&!D649k4AT(HD5e7;k2@Doyicv-&*%oZUQqvJOvuRAUgCvL$C8cFi'
    b'ZIr4^j96rpLnSQDqA5|5%|g^-BGgPvYGr9Wa;Vyb(-;<HsZgP^5|otLkiv+YOjAf|YBNnJu{3ODGa6K?HA$keRMTl?B4{NeW@ro~iKx>|lN(Hi(G5a~O)@0XSuGOL5Yj=jH5NvZlp4vQEDVdz)x@Ty8phC(Nuy|s6a>gLkwz$_v=nWlXp3W5H4;^m5*UgjSf&vcSZOO!wT)UWtwmU@R!v6HjF8Ng5XQlpC`eNY8)A~twu%{ACa7AHl1o96j4TpkMl};6l0r0_NN8+KrHYNBwVOx?#<rME4TO+Pp<^N}$fHn*B@;x*vLIU<5|ULj08xb1v~8LdiovpNEXEO$Nv$D>Hc}|Dp{0o^$swZ=8ziuT$*hwEVv-^l*(_TG$daR2v{=y=!LZFG7$#~-NEr~K%A`#+no=@GZ7sD%H89i?Wig^zZ5mmcq>Dt-MUqXRvSF~k8&@rg#Y@iIO=C&3GzN@DHqzONETTeel{UG^rl`dl)+nseOJv&2H8r00+UcV$CN(9Nmc<y+R+BWWrkQNDF=K74gqq4xp{R+H+F@i9Gc#mKCWw)tGR$bwmYQ1(jjFab*vi$CQiNE>(rvb_wHq3?QqqjnmSjxGYAZ_#rXs<mF=9%rYi4bt(i)_!TF3<@8f2L(CfL;_ijvfpF{Ww^CQ7!(O0~6?Whi2c1({6Pfonl&h_yAAO&PXLt75eknQT)jwpPMcHcgi9>{Mjcwk@rRhASDRwFa$%gofBFFi_iSW-(P3VOVQe%!#T&Hd|{=l$EwnO3{sqR?OP4tu2{t8lx?vN{b~XX3`2&l4>Ss)NB=Pp_y9@YNE2Xmc=%Zp-g14nzFFAs?4fJ&8arYGh;0wR7s+1yS7th3T&;G$zp`a*_9?+GX|D55u{d%X(BS1siByxw3{PoF-!>5i8Re)W>Y34Y@pI;S+h;DQrj9WvNdWl#ulShvK6VCYa)guHIT_r$yi%Nm5_xiX#}L3Nn24&(NT!8k{Pn4Gh1RU38Xe9pw@~RtXfi{W|G8eO>CQNYK^Q~P?K5$O4TN`ZAMF5Hn57uHLO}~DFsrpWuh`wB_`U@jYQd|uryR@NwO>{=WtPxQdC3+n<|S_BW<lsw1X*`g{_(j%No+q)Mbfm)KemhB->L-8Dy|omZ}w|nj$f+rpCxZq#(sXW|~cbrY%}ZEP<j^QH^YEmdvPHNVKs`j1)zh46Q9usM?Jt3N$GwX{Hi2h_*JGNo{D_BSl4+YBa)`v~6r6%0|Y>qhm4>z|^9Ml&qRI4G_$UkxN31NYSuu8Kop*u@uJEEs8@X%3~2WDY2$gYQdV4sUp^j)P)-s#+I3yklLbIt0lH8R$_*hF{mgsM%A&jvK6gmlnld3Hc7E#TNRoSQxRiENu-#<k!?n$B+@L&jjKu<SQ56tFrr;6ah=<xC@U<qthCev642Trwy7*_Sr%CaH7Jw?q^26#Y_ds2!m}|<sVv1PV=HV41eTQBD5fQr+Z$PEZ4nYR4K`Agn$ja`LY7k{CKL&j#hIl_G%QmzXx1%c(QORWERB@bsy4QZYAuaevYLWJYZ^+?n5LsujTTKL%SDZ8X3A7*O4BleW|-D$mbMhxWkU+hib~s3nl`GF8Ky%K6lm2F%SNjvhD?)d>9*$9D{3Qa5k`w>tZft<Nk$}%DKim-*qEwoNo<;tmZ+>_35g)qq>TnmXtaieh@dgCT0+_rZ55O>ScFK}(3H(3W`wqkRw9k4#@b1+ZEaS@(Hj-DCA2FxicOhqY?5uLv8lAxhHX_-VN+yAwVIJ;*xK7ARyM+wmYP!7R%EbNqZX9RtxPF{YSObbl*x@~+f<f~LmIGCWf-k2ZCSCk7?5Jt)r~CLsG6;|OJ-9`Y*8Y~sB1*ps@f}JTMd@Un_|e?kk&0m+Q=mZqZwM*L~NxrhAV2U7A=UzN=k^$ZLw6FTN;_Q8(L;kB+?ryMoQXItdm$%Seq?o+gePs45L9+MX^*Gjkd+D5ETs2ZK%;@Y*CehrlhF_Qx?sQjhiYqg4z<=RWxkWH41FgRkLatQXtxdl8bGMwl<2<'
    b'wKCC#DK(>7BHE2fwl>kN6DuZ+YKo-WYBe#6VNI0TsHTumRutN>+g8}iO{*&kW>U6hqhOZQ4OwNGMnbD5h^j3bHcXn#G{^{|qN^KhYZ}qAjM6q%VOp`Nn^QK8V+#gZW`ad4K~!o=Hj5i%t%}8B)LJ4o*(+&fQBw*4hLpn8X;E#NX)>|4nqx%8q%}39wXHVP%+_s9n+D1aqB4!GMUzsD#?)=BTBO;fvRg4gtfr=FEj4YKXthOSSkP@1v9+UYYOEHhtXo*y7Ksg^Z3fMwX{~ETtTtN{YHX8YR>50Jt(MrT6G^J0N+nn^q$rqHHj7DH6=KHKO4YLx#FW~wP*Sm3Fv!ug$`czJk(jolYavLbN?9mTg%*uPq_i4InvqH~Ev#uRY9mGqL{=!qw9QgVXtYSwYE6}B#F}AEwn%NL!%JHlior!{HMDJGZ2@AmTWdDSF<P5qww5&&n=&lZAzDqbsZ=sdsxr0;*|eIau@G9tv}m+eHBqfaD=SlIiz8ME1z^;ZXp3gjjL~dsRJN_6jYXM8EezOX%Ta2Lu`<|=tW=hX2n!ZOsW#F<XexxY1+5mel?4_nVvVS=LSsfNYgn0$wHir6No>|DGbA#JZM7RnZBcBcY?ZWaAwgQQwHT_vk+ms|p|u*-F{o1&vue}~(r73&vk|B*T1`gQHprPHSvILElVs9ujYXqCY??DRXpp4=ESZvuv9(6lD3V15NURK-18O#knnto}Fp`oYOsX_iHjQj+K}Af6jcSS#(h_ZAi)AZfHK5i_v{AOPsMWEoZKB%QG=&<BC95k-V+6^y8&zcz+a;4^)-;K-39wq(D;Y?mWF~7C(XEXUWZ5-iQB@k)*rYbZZHXeHBQnxhp%Z8}D<-v&%@kRv(@9F&MV3~uW*LpGW-Vqii)yxtwU9QI6HTleSuC3~Lso5MX31pQjkc3zp;<N($wtP~ZKi1nmZLL9)Ru^`v9@AqtfsMIn5vXQBGPQqZ4oruWZ5%OnTXg;Nlev~G%QpVl-Sg$trkW@HG--t*piJBnPS;itwFL@VO6wk2Bc9eK$aR}F;TS1F{40>3o=HTi%A%vl-p%y$!yxTC97g9DT-~isiw$iWoj~p7HexPt1&{A6pLxBvskrJQZP}Pnq^}}ic@7RfU7laMons=s$)&HG^1k~ZId)?*lR4=s70xogDYsYgeb}xDAd-CNg8a8tZj=K8%edBC}lF3P}xalZ9^%wV=ELQ%|cj~$u%@Awk+0aP;5$;Drlz0Y_yh>BuZwa(#=h!HI0p^wIfm^YD|cYV#JeMS(u`wn$|XKVpA-Yl@UhGX|~C>f@y6si&Y?_3tF03Qx&xewuxdACR%MIm9}DSlG{r&RF)E0lTDNuZAD{i5@6cQ#;DX$v0|+ev{7tKs>M`lF;$S;P-wJ<(ptvVCfJI!QAW|LZK9h7)NDr7D7A}OwlhVR#@dRqNvSoqEt6Wbnnfx=tW#`-W`;{N%|zN|N=6owVx}QAn-t1Sjf#~bQf#6@XxJK?Cfb(SBLvo@hD#FGgpHImv?SJ6wV6b*DBBD&!mWzf*0W1%Ox885Y6X^MQdCsUu~bEEqOAc6Gy=qAp(L7EnV8wND_|=!C}ypVpjoOmXxiE!6jDmW%xw}gVNGf<mQ9q+jV(e}uv#{%BW-ClP+6v%Q6)sPOi(Lk*tXdl8$j7Mt7u7V6;{ey1RE+_301XHwT(?iHDQ}83JFNfX+mXNFxr^P*sNwyB-yZ#W~Red+g52~Vk}9dq>W7}WLVnTD_WJc1h#~$V2z}<Nll_Hq-#pr5-qi|Mr|1tg4WqFwvx7`EvhzyW~@tO+L27m#f=qhC9G|&QLTz*)K<k-#TYAW%!^W5v9%UWwy|umQ)q~kENDq9DM_}9pxau;)nim>Qj<o?1h&-8Ce#&GO^lI^YAX~_Xp>sdZ5p!0t-Rq~wk5P}ErwW)v8cAmkja@%6^OB|S~jgUWZI@oY)sP`t*NPuw33Y(Ocf=p$&Ilst6@uMGFw{FY|~^Vl~~3$HL7bGL8&UmQEG{elS0H<5{TNfO-nUw'
    b'nxjU|B(iBrNV8;<Wirx@lGxfNTWvK=W+G^|Aq<ObrqN}H+g8L&D=e+ED>8;mRyHwdOHdkFsL`;N*r=)vMUj@tV{1T)8a8MtN}(wwrA*YOR>+1Gm{FExESXHwS(y@Q#920`BP5c>Q%XuxO-VCBQzIFOvazVfs)><fC{blJfr5)O7%`cq&19=)%PSVulFJGusKqS>maGZ|8L1^Q)U~E8s+o*ZDQZozBO=6_Dlv(g0>!an+N)|wYZOexvukKt%E-vjRFi8PSxhFZV{1jGW|p*Uma$@?l8vdfW=)i=+GeX;Lu_eMG$paEMQDOb(YAu5wHp|%OKV~^MO#Qwu~CeZYSp$dOKT~aVp^zb!i=G%t7BTW!m*UbTBSC|wVIWflC7p`HdfGv)RnPStfaMMEYt~OWI)Qs6`LzI+S6MjVItO|wnW)%s#a{0(?D8{YiTytlG`*}D`Ksxz|5m+V_4G3mRo8pnxTyuTS^FuEoMfIO4Xv#D5kQOD<oRgu^|-DB^FGQO|pt)YGPVxZEH3mWiqi%l*MCeqgXMNmR5sdlS<6kjHWhA62e9$nwgr^j8kgR8&+*)hKy!X$+fK1DVD9YvW-ctD<rf=jizYDwkB%E%{FRnGO(JXFv+VL#1%FrrnHughEm3~X(Ww|LZ;R=gtA(!No3X(qe)sdjENQ$tZ6MoSxDHiwhgjIqflX`hQ&gRZK*^6YbB)96d{{RnwnG_MUt|cOc+d>Btq0lqfL~?(=sVxDUnE_nHE(UN>*k?lSUL7tVyFpMwvjA$VsW1r4-3BlQc6X+9-(;5h<}nVkr=;szlj^lG2)#&{>8unzY#!8rdl@Y*Ld9W@L*JDKdeE$uezAHVsNMQ#6>iBoMM`ls3YXQKn-X7SUM7l*TIwri_{iq|v4-3ntXmMTw$lmPj#63Js*D(`4AOl9@)CWR;-X2^tWj*)d9p(ll6E4J6T|q|}v?vQi;5Gej7s6s-)j#$>c5K`4<Wi%FF=D1{>;H6~D&P)Sl_Xp<6Asx2gxi5e3|HZ07klR{8Nh^&(tAx1(#lMKnApvZ(!l9~ya+Z4i0i$z9@S~ak3CJPJ_Qe$P2Eip|aWtEUNqf<0VCe}u*6*AK{z|9)bhH7TEF|k3k6c{Ycl~P)ZG*XSU)X34Plp{v8OEscOnONA=Sth0!z=&Xy+SVlzMHP^miqj1dQHw!iR9P~_jA<n#Ad6{9reR8L5w@(GZ6;|<q8Qa18pUmd+SOxbXh_>dwMx;psVvM`no6t`BFkwKM6n@C%~LiFts26}5^bc*VOUUYG#ag&D9Np&m73Nlk*Ku-%NoU%Y>}c$D#f+56q+k)BUEJClvHJbEKN2uD7GVNX(ehT8$v5;R#rsCO_j4Iwj*m|qhnNNR;blcgvE`ups|WIwrf(_kZnk^mNv?*VIys&tZhcHwW8JwTL_wL7A(|S!)nd6t+h#MC0Y|$#+uPq+aoHh)>c(ZWHpqV2wNDYDBB_gwQMA6D$IsW5~A3PEUZZkjg;0lDv}K)8zrJ@ri%(ni#8U_)vZ#op@o}FrfQ~1wYE^Utb}cgYi4L!lU68Y7B;pmsL{5y8#FbUEm37Qt%(y_#3M9YG=!D1Qq`uynUhqRY?!98qe@zeY_mp0GEEXKk(5=mwQQvmQMP8y8rE840-{l|MHw-&Y}urt1cuF&Wh6qTF|r~}WEHIyl$%8qq|}x%sLa`Bq@blyD>kw*Lo9@?p{r45n60B0OrY6~M$%%8iwjE8BvO^KX%I0aFxwV^GL~jY*(}+p$*Hgs`0KKfijx?qsMRLg4Jk&7GZ`te47Em$lT=jGN}7zZD8?pj6`7QgNllw*n<SC3Au?%Xh}vwSOB%(pjA|)FnP_6kMNv{?G{z{3nV2doMW$LSNNC9tYH1mwXe^ou4I@M>QpqexWvHo54ALZ_ku@eP#Vw?iS!5*3D<YJbqA{q{ixou?l_`Z3Y@st4vA$dp0hp|mno=e2Ziq=V(vT&n*wH~?wMMW}s3_V>BG}YMqSA(<Ow<!0Sq3SlqzMcpie#-KvPdmKCfg!x'
    b'Ns=^LY9*pAiX@FB)MA9$QH@H28HCcLlBC;88%Rlv#+sQJpu}4yG{KZ5F|=Z164o_hEEv*TBGPH3)MTWQB{WKEkW6aPv_-a}!4Rdbr4cC0AXtSkixO?H*i4j0#j7etD-bfWT2ojt6DhZMVr@mDF+ej$v8@#;Oxjaz4U;K0Q*0%o(WYtz8!Bj5EnE`J#F(-{pwWuaSs6@(hQdvapvA45HKetK%__-bZDNK($z)VkHB3UrHYkYIRUopGS`-q&BWSdykw%puY(=4{(o$`rDXECdOp`<unqnr&mJKAv%rr?&4ANm4loo_CY7H>JDMAw@h)W4;5HlpnN?@A{MyOJ3O_OHSn`Y9OlE|i5tV%>tv{|Jhg|e8)nv|1iS(Z%(Q*9=(v7tj4vS`y8sj*U~Xj%(Nnrlqfvl1#<B?iW$V5Fdu3{;JwpwdDrN;ZsG4N*-kH3p>37+9i$j9A$L1*Dm=l97uIEE%BGY?_fQOeoQ+O-z`y22>JIY|9a57L5{Qq|~LP)=LRRlS4u@ibSl)(M2UeF-#L>Ce%VeEHun$qQQ#5go!g`QdUf{vXf1kjiRwpG)9qv8HA#uZ3=8$)pkaWXvAhf%xH>(QKph<Ol6EDhE$Yjs3=mD(@mo(C7^0Fs@U05n<X?ONP(7<WXT$5U3Q5XRv}DUN=bl}Rwhuwv|B}5O=N;%6^&7;OB*t#RBdSm_U20^mZZ|kWicRTlw%<U8dDIZizdd&Mv<E`#!3xT$TXCg$wek)r75O}iD->QQc@<0NTV`JFhxXWZ5g%*vRZ9uMU7}gttE<+MrF1Yi)^uDRJ0)pqfHXck~U%)fXW2W2}NmSk|;)KCd8XHk(o4zvngXu6jc;#RH3O;7M7AgfQd#KM43u4D1wSA8Kgu^R#z^XYcZA>kVMe1nLy1_tki81&wHZTqGVY~i5YB~l17O&GuH@)Q9>+Ol(N{MsVFKcYe=S+N^203LMf8a%K}+4(^DjA8JcM&777v>V`!q#p|cGm0gz;*jhIoPOqc++B-%DM%28x7v5hFCGNMT_q_S-V7^xUYAVNWunTkUwXf-j7p(TtBtx$ybxcGJF$6hc}v8E-mGf7I)l-pR^6BAI;YE4>zh^CU7wHY!?5|XqQHZ0S|+^CaHw320F_qi6zh>3==*Ux(&p78jMs3k3^+No1br6sZzYZ6;cw#`s$3}sDa0?CTZmYS$4T2mn!C9!6b7EENyw2(<s%97D+PmVgYBbQXP<<u5Qlw&EGfRwwruxP2*ZM&S}YTBw&vu&inR?Ur7S(F<{m8@;BqKqimt&+BFNZ3_VF&jm!NVSn$B(-GNN{NcVrZ!VCiCWpQ7HSQx6_{3LY@;X@s7z?KqfIq2W>#j)Q%us^VAU}ttR}3aSh6SztQxXZ5}B9^Xj;aU%WPSxD;AS2GTDiZlG3({O-8JZEu(3cD;iWvn%crGwl)^RvnH6!D+0A_ByFg{sHT+KZ9-X1w3^#ShRY_{v?;QglEPV8rrDK-%#g`zMM;f9Wwn`RkxZ;@Y+A)e*2M*xsy1P*k*%dkgn=g7MrCG_NUTQ68z#XsY>PFpYY8<5wpo%SixnkCOxT$j6lDCrnuFT9_21{&5f}*u0=Cu&HkKON+EkgSlv=b_lqP0FVu@dO*F0#cwWbker4+KrNti5~6HS<u-(AWQWY$uW(-oq}6FD+a*LLVp5NcoyTS=sXOhg0>HcgF<WtmD-WiYG~%50?>O$jL*D`{$CZDVROHjN}}SgI77Z5EqmMl)i{%vrG~&&OV2D>VyPtpuc7Vl9x+k*%n!Cee(NS+<yz#c110YeZXE+OiW=wlvsQz_QyBv8yxm@pz4ziw3Bwl~HWPSg{!<lG`)hcFdzbXm;8*TTP5&TO(+;kdlJiX(qPPR;*hlu%gjx3nf@K%M=@CD%phFYf&RIDX~ynO|+)5Q(0vi4P#3%ZK#%rS|-Jd7D~lTQ7j70irFz#2qe}i8%-Lp$R(|%Ol*y|Q%X&!)UA?}6suUO(%KtDwy8D}(#?ftD`7)I+e1rAv1JvJMoeT4EU{}='
    b'U}|eHTM-SW*i$uzu@<zGB89M<Y9uzSQI(9gvuvW<6++meZL-SIWs6#j*4m3|L2DK%kv2_6+GYrlu}0DYw$z%7Rb~LSr83D=WmL0GqH9JCSysrb!&X@k)fP=_R#w^zEEdx>4InkLZCS0YS!9u@N?{^4*`{fwMW)y-X4taQK}@V!F*MC(Mwr->S}bi-1Snft*wv|uY|3USNG+r(npB$7ZD_TvsghVDOtV{B*|ivy(lwDbqKvf>wot(#S}Iv=l}Sqpjfpj3skK_l*vQF*vuu_&O`23xG)A^FYNJ-zRKsgAt1*fOSOu)vt72PXZ9vN=mRV-aWs+&7iwxBfu|#O5iLzh{l$xxTQ)m_yg4+Vkn_8h}OBpSO*r{!)mWydnlS!IQQ5w`{Y@)HHnie#hQ)QM&n+C*|EXhW(RvINmS!FPgu~D!pnlNpNqG>Tnn%ZkCK@^&4sVx#VWR#kcSj22<7;9*@qh{C*1+!Z*Yb8k;X`uvarp=;hvkg*}7MQITOwnz%GTMr<nKn^m+bNA2NhqYol31*^l-8EUvk@t%OwEW4rAbptY>lRANut_JkX4NqfX2<3)Uu3iiY+XoZLvY9loJfJMJ8cULs)E9wH2^d(rmV?AkZ~LTTx?dTP)C9C6WwkZIK#_X{c$YlFb_y(x}+hjWT41cOo`vWY%m!Eki9<rie<WYHVr*Oj@?qWrc-Js|svbqAI4w#a4<e$)-g$DI!@E8%3oO83`*;TSi2qV`EWDYD-p(w$R38vb3vAthTc@rCSNIO_MULmTM~_8qI43Y%r;ojF8J>wPkIQ7?oz)mKGaou}f-2g*A&yHChtcD#X!SWXjeXTMSZ5X)T#Dwp%S4%F9}Ws~JH?rX?2IElE;s6gJJ1CbYC$YH0-1YO=+wBq@_^B^pfAX+nvnEM=2QWSJJxt45<ywwe}$2xX{-mdb6Vnl%$`4Qon`X04gDhBih^3kus}G?Z$LYPO~!YOFA<Oxn?ElA8q-Y*J$+^;|6#D<(8G6Dnqkl8aeQgIP^x&6aFwGDb~6+cdQ^D6=J@DArQQBGnX>nQgXK1j7*;q|+ibG)x*9X2TkkHX_L}GE}U}VM`>y*2^)YHZp-^iJFShB`D2Ag=dbm$ubyF#)TQ0N<>MTMGRP)M5QK^WWrK3HkngprBH%tD^V8A+KP}U&@!ZnDA}0AP+3Z9ktKv|8YGfolNOAmX)<F-7}G2mps^`TRAn?XMuSa4jfIsKhBA@{WzEV>l*xh=l3+BJEr4MXDW*ngs2NByF{w5+Ot#UPY$j$kgG5w?lC*82vWCVsHjQ2vTFqq}YR6o*tlC0^TG5LdEv%%WYK<sq2`U!IMw>O7Ml@8FXpOCk*xPJl7BP!htd^wP8)(IZsTrbcGi<Gzm{OY-M!{=PvMsjSBU@u?(<~~}6cl8eYgo0Kfi}sjo%rjup-jyU8fm4aS(es9M%s&8WoAXSH5(|9$ufqj%~;Vz8%kDe+EUvaV?nDX%)D~RhL*EZl-f&DREf6I&F^)f3Mny*8i81|W=1h(Oqk5HTSbjQxpXKdv8;tuZ79<;O_?ZFnh7Z;#YGdvcEtgaWVCAnQeoY~N}6pANl2z84M?#xG?ZAeptdMWZAFZhjYJl-YK=%zXoFFxj3(JNV{1{hMwF70jAXKgqVubA5v8$9Nis}isPS638p*AKSylA&&2@aXjkhorii~WggKA-rvtX#NY;}s(%T@_sh`_R23~1B_+Vyf~hG|1fEf}j6B`Y>*w4z#O)TXSA&@HoO(X~ifi6+{?wT-k@Xw<SclC?yHma}GAMVSU!QAQLjmdQ;UB^HXwqS9<?mSUu=DUjM0$kt{nDKZ&lme{dTsx^yR$lD~?t+bNDs8+==R@x&*tut(G6ltMBNwtiUiAh<c%S38K$z;fw+k7>=^Q_GzSrn=ZCdS1@1kJ4)DW=ggWs^-(DWasrRGMW)g3?(TnMtz*OG2TN2-8@bSlX$YC^b_mj57;cN>&z_^SRe46xu|!1!GaMQIOfOjWwfWsWvuc0c4{^MHz&pgE-yOS#OT&'
    b'd&eljnq?`df(W3~+q7IR<m0NMTWuLhLQ_pFmQ18JQ!JE8ETxi)TOpZ6v{A9BD=?94WR@&NMN^S>m~bev5)w#_+6~E^OJd8rUE?d4Zqh<CNu??)B1mFMq@-IKF<LgsQROSF>(4yKjEE^nMhf%J@rWd-WhBEekl4^vl1vnoT5D~Mz3$!C=@m9nvsUxHo5iBpUfAeRppZqIeyrVUtXA5BvQ`;iF*b{_KIE@8x7}W9MfVXOGh(T2uqyXawRM?eX|<ahY^sf`O2koFX2hEL+0jj?mcdQ6ZKbx^AWIq7TPUH5p*3q!B+XVfHqo^kR!YjoZCF)i#W8CPrezy4v891cvewmEva?pkR%{e0gqqf^jZJFIt*DG`V^+m&MTDCO*&||x)eB^+Xv)CZK+9UCt78fqF)VGhW+>ZcDvHBUHfsoNO1!mAy3LEVvAV$~OEiR4tt_@#D3zkvtSDP1)lAlw7}QpR$+1zij9Ua)&>~YKNZT6*(QT$1T4-7|yzbO9YbBL}M#&bm(zeBs6x&g27&Jv}TNc)_jf*iQ6l|>2Hfl2|nOdSY$-dQX%WDOdD@K&eh^R=aF|iazvRN$!nX!u|!I&i>Xx2bxB*8^RMPpd86k^*Nyza)iwz_5;Th+?NO{~V4iWz1#t12W=w6=(?Y&(wI$y>Hoim^z;Qe-hkMp0^PNE;DKSOtc`7NatV6k@bNil}5-Nrc)p8yOLm6&p=4QDVfF2(1jzhQ^vmtkhu`wXz06*p0AiDk{d?Ot!HEvXezJ+D&66kqZ^6VoKP>X4Oe;tzxl?!Kt={jSNjjz-vaMV^mufkd32iOjH3)EMzsKZJ3tWw$U2VS}HA!ZB$z}Ov!3U(Xtsz4IwGCP*%{gXoiYunJC!QXw0w?MAKpkB1wqV6g3+Z8ic7aQfg^cLRe{HOj~s5fmo5Mwlx7GZCRzZmfI8<twxsBnORIVQ)t?<R<vn_sEH*liZ!h=EHh0M$Viyk2&IUS(Wb^KF)=A1nM9E-CQS@Uw%Ihu+D(f<n9R0gF%-f!ENLh-p{pBWGYW_?Rw|5CRudX!L~K<vQEf#l4M3n_BAKf(m5q^-H3or|0BwY|WUaAkV!U>QEwNRLRBb>NMlr1>v}P1&AlfyEqXB9)p((2(Ew3(QmO_mYwWznlmZnHdux)`6qPexX8Yvsq)iBtmm?)S~v0|a9u}VGd(4^BKg)$V|RBdS}%|*MpBEHTNB#|k$05+8szBA(UtHpY)@$Y7O_~E=2M5{`vVJw!}C9C3c+wb2zDIxOgO%%zsVMRn5m@1o9ZLHA>qAf<!8f9eKG-Zez7?_4FlWDr=T}mo4&6w6EX+#>4HYSr<TNso{qO_t#r5K?iXr`juRZLdfV6CxP8d|{`$dhbRscdU8r72SuNwP~J7)FgK)U6p6R9f3C2@?%aQEJ9ZGsxVwFD<usb80A3Ek%kgMXYSRyKUXwAroXeBOwIn2Sc@|AfvKnl!~CDKtQ0<(y20Kq}4D<yUur9-R9{iqS&#b)r@GyG;N5|B#{;@VyQMVLA53z&8>>IsM@wNt)y)UY&MfxrpT?5wSw8U(%6>JlUh{TfwEf))tb#<t5#6gozxy%6`9pz9$Tb`le3Z*d{?kYp_X;J(@-k~Uy@g4A?6C~RV!_!R=}uynAqu+gJa0qvASlaI_sY;DcVz2=G%0gpr^V?U6I&V%`LBW0=>en{Las@oei(f!P9C7$(iM{<smb!S0M@@uogiOoMALGBQ>vywyNH>uO+rE9h}9^JG-^lU|oqW)Q;9#io3a+W__3rhBNqvZm4aZs{3MISsPNnGWU6@M#Vb}-a)r_4+UFht%g<wWSb?lt%b5)W0-8MmeUL~Bv~YxtoL}+_4$TMf|dQZL(bea^tSP0%&6OAYv%K$-3MD^%VTN<iY7B^k+n+mCumjJPR)CJyEl?s17R;QI`?g6-Bov-?X~26cQEo}ZB4cBV|7%`LpPl5l$O=v$45=NbZ?7hd2Aj-8Ot)TQ!)0<o>5;l+NJLH!}p1Kme005!g!J>1i=BzJQy5JZ+R;S'
    b'pdBSf50=eYwdWb)XHECJ9#~POSl8Zew)r0U!^zQ^&~-;fb%LE^mR8%y^2**oyF&Y~aqcVKMdp##rRA{XXD+k3&n<_xd2H0rk-a+#rpHl(LxzojTm~q%W^~)8UBw$Z#b(u;b@CR_yuz)bwj{fDMcPrO_5;Xfj4_R-Hd8X8Ra!$y69XYDRal8)(vwS2n$THjGFxCj{$hf%Os2DBzD8OAluN(>|NrSA!<#<q!iq08$$b{!Yj<v`z4z2<_t$&A^WpcnPfO<e&3ZR#&ef_H43qD*$ExDW#`kwF?OY3?VRq8@miK@G)1LQer9_P^)yo%6R9Ye*cX2N6G~y)P?`zhLdp91P+qvF@+_#gV?f2eS)SiI8f{$L+>#S&dI&dpp7fH6THMT0HDG@qtfXQ!h$ck5|yV>)$U=Di#@=yQ<fChj7IvNLD_qYy^MG_$@Nh|1U&;S74fCE%ifCW$h0YZvZZ1&peSH3}eFb8YUQJY_Bb??6OqrA_s00-M>3PWY3iV8_hrUN8ZTy3@hPyi_)ks^+Pi9TVV3ROC23ub@-kOcq*02C+ysrC<`5*+{l8UO&G01W{8)kyl;7Q_G)Ho;`UR1^e)fB<~}007Y3=K(~ORPJB_$TY|R001Ze3LjDc00Te)@&GabQm<eD01W^D6i@{K0003%000001pom_O+D$JUu`G{S_^qOKvrJ6H@a@|=~`$xvff<d06H`plj95l6ew#U07D~6lv!X_hC@I%))T5@dvZOP3N_VrKvhzT_GGGnD5)fpG}djcw#=&5SR^e5002^oD%q)1HYqI(t3cHy9>JW!r9Cw02Kr@C?W8+p0Vhhx3MdlVw35u*6_m8m6wJU4Hk#8dDzE@sPyhe`18txH0YKKY0BJxK64ui|6ci{00961000000000DlPz415000G2RiGN6qKW_j0008m0000005w4yH4p-TBmf4?re$i`r2!>C3Kqj5RTWZ|N~*Ti37Be#n=q;r1yvLaO8{sCW=J6>z{miCps5s6fB;iK&;U>sX_c{pk_7+&r2#+%L=4S908vVdMNn#z01^Q}7Mg$nNB{=fkkzXdZKTUJY-}1RQi6tKLIQz60000q1p%N2jRgXQ000W00)euN4GmzFq^n}hTFRnC+iX)MDuo3TSWo}}Ra6D0s397ui~+L%0)ZhwFa(-}5fW)enh7*XD1{^egqcvHNYrQyB=t!si3EfgO-VwMA?g4HO-V$PA_#)a-)~s_?r)mTv!y94S}aj;xh$K?kC+tYX**cUWU^bh&*%5ezDq1BR$DRrw%Yt_ZRVIHhD@7LQG;z1lOm7{Sc(f{RyAu(tu$#9NSKDp3r#GBDq*HsHZ6wBCM4M{sfqi&=G|M}oorUrMH-83jkac}lvLR?Qkuni(o3Bj-A27Ft+!2$DM$$SS7xZ9i3%$jSwNDRSz9M9a9JuMYDS}4HqsVWO&dVNTN`Mt7K)j*lTodIedIOn?Y^6Ge_iv|aZ1W(&g^>I2U%jrY_bt5P@VkS!x+K{k`X~=LO%YLkKXXXfUtm&L&v>>5SguA_UN?AQ&z>XwlHniT2_e=M94ihXQsx=BEqb;C?JqThVj&+O$oo<jK~L)Kv=L)p2uhtm~p9-7w#Qe)<Qn#bX7@2ri4urv}3+G$+y++?YFG5K!+d@WJrh^$A2yl;rZ{l3vP+qcUHx118OVpJn?qg6_7BQE;FFANfd<Mu#o$V&Yf)lzBRpTH<RCQ=fyftg&0U0{9q^Q5<<GI0%TY~b&0GXNw939PcbKHRIQ1AYs(a7eYRop&8uN7RS&nzF|Dsgxw;aG-KyQI&R9hi8%ec_#@fZCtYj8al{Cx}V#YDF4AH1es#+;1VIqpi5{#r8X;L*-lWb9nHL-24*={DSZ<}6aJj&XlTH66;9%(09YGom7n_V<(W>F@xX4Nf5s%jqNj5^zN+hl^mNKD993IHhI-665xSNnW9RrU{bs{U~owx{bA);_e&TVjSNDAcSewpME8a<ObwRBan$V#e63ZKv;#OIY%j5?alxVX}nTn^Hzu'
    b'TM?^8lNE>MnBTeSvuZY>sf92iZ<Y=!|G)FkW8%`r-)HYfxgP4ZpWC@C^P+ZapS{|#&+6DLqJGb}^7I{@h0CxtE*05D3k3)iz7>frO3D<!%F)eS3Ul*ZOjI4F)?}IF<ZaK_bH)-=EAyH04DAIqMM2p@#VAS+UD+c(YAje{!&2$@b`A~u+F@>wcOO|YEFwiY7Lh?@Pi3usziw?MLm}oUd#9N__fuM4Es0yDa{Fz$@72-x33~(bsH=Sp-hSU4135m@R!Q~qh#Cqh7{p@|eP&=~79cXd{$3)$cV#gt{P&(`YwqgX%vzYuV%W1>j<sjyx@ba*+Qq!Ha#(1F&*I>ijBNeun?+673G=vypR9kF_r?qgpsH<@4*6ZN=05Lcro>WlHs)0mLMRAKv?+?lQi{c9DNVK?tRH=TZy#Z8N9L=vSL4S`Pp<0P`D|+z#>uoAvTco`#ba2;){))6URp?F>Qq=(K%Q`!fxL`fJoEkM?I*ZCy~N{dJn$c0+f@Rnb<qw^Nd515o)1`4$zvujX-;B1VP)NG(B?o`#sVuOXJcSQnVAvXbDzDJt~yqMK~VxN0+Da$JpB9m`L_I(g$b!+<@FJw^K^|Gxp1qZ`}41SH=FUb^FHtEetmb)u9+laZ6$toxTGeStZJEyM$$-=3XQR%ptVJ9Xu`0xHdfo$SwpSXH5pl?*iaR=YTFyFoefJ_ErMGmvJW*b(o?m%*|+yI9W!rAGaX`-VOvnbt8CvU-t(~`si~iC(l$-4tXiJq_4Ug4BH9)PJxL)AvK#h^w<?7MNwEMZPA~{tH0c1UsC5tR4=kO3sC^NKpnTSBqc%{F=keKF)u5tzu>}wL+5YZ^=E@DdzS6;h`?^hvvKb`OZHU@7)@BS@k)qLCzn^#Ox87@8@(WK{^Zoqz-rpV;k*T7?eq61lL1{KIt%)ll^5|N}Xq__6ZCe%YU20^qTPDS7!D~d)L?kU_NRqi1^Sf+sH%(RZUpLaVX%KyN^oz|{)-{@xts@xdtm%y`EQCdc+7l#D6v-??>&eWE4jlP*nXBE?R*kKS*L%E4|2BJ#5+n6DNx)%bhyDbT5}-w~7SU7|rdXiF6i3Sgl3QZ7t&iXHkC6ESuq$k)!zjX)s*>ARVRp8YT8i0Izn+gVJ?@dQXxK(Z#gdBB7OiB|)V7Iiwy4c)HGxs6HZ{NTbc|GfE0#7|Hd!`SY^;Tki+!GVJG$!45v43f+KP*6F=DeQBs5BGTPCaI&ZMo1#8+uz&<8H-wk^Nv+m_L^n^9!7G9iVaF};^Ivn{k@jkZd$tYd2xvTbO#iYh9mR@*Iv*rz$vEec4akM|mEQT0xt!cxE~6j=fb1t$+T`)7Exi6}-w-*@ldA4t!;+Cx@<AJ2b1xRE{uP?z#b#RySlET|F`#=^wa2%zf<sWT++bZ%U=$hAd8%M=#cIkysx=DXj0%j)?lH5jE*B5Osn^Au(jCGERtbNW7Eo>%YP+jl;F=V_1Y<3*lGc?FVW-JyvxnT#Tv6*O(K*(}ROG?-aUw#1Z<7ilcwsFc!gwmZj)@E3)J+Zk!Dx3}$4zA|wSD5V&T7?M$@f{>CdM%s&31BtCsi40~K(HwVy%e;Ga%GlKud)YHR?c}X`RZq=I!+PGyQA8~?h=!E#xG2xYPMfQ)qQd)Q-tp!$({JNZ9eJnIQpu1|lkf!I;niN>J=oMXQ)0GdYCXl1kmh!>bL?#^B9vzclbCY{mT7B9v`Oi{S$&sdpIjN58IV>o2*{+YJjuAQh8b(!(qS=Z5i)8jEwq{zXrwAOLq=(eYAPW{(10P6QEQNed~9GiLmq57Cz6PvFIf+h*UhB1M4AtCw@r_iqJ?gqGDlgx9+Fc%D=p{S-lQv0N%!5yDu+DIw~_+XA<>dwd#zLyR@+jHp+?yatr*F*MWa$ynre{Rgsg3*YBtnr8EkBu5mrk@Y@0Jx0TfTDP)}NWsFgeG)0ryv&}NRaQ@cspHg~PG;PgN)+<KeVUfhb3vSpe?mLkNN7@(p?(o|`IN~{$`ND#-=%nFBxgq|zxAhJdqS*u1e'
    b'wh0WtnGA^<-!`}v8uI>U&TD+delBbHwojHVz9q6C>>hD$%v*_}8xBg`kCr-WUhMlHmTmIb+m_puTE^NdBvKicq9Izzq;2vHDMmKyO8*_TOhRR%1j;6~U@=le@2oXp@*j-lQ4o07OG~Lu_?gxo+mAD3wqFFIu|qiwHp4qwU$N2Xw(-g5(lHKzr|#X-p%|O$OvsFr=CUHNVhE8Ttf(Np8YIS4c1cer)63(ZUi6i0B&2=r==F!@HtX8-w&vS+<FpIQrUa6W7WdyN=ck|4SO<kF5RQAzOy$Z2jePTYOvR0&w>GXDZ@W9CV#b(bQfRg|BWfhn6c*8ql!U~Vi$co9k}QKMERt9fmPO0P`jd>f+;kmFy`!30xHJt%m>5F-&)**Mt?}pB`1R*oKIAOjZ;lRgKX<e~ZGll|C%wmaJ~%y(w~p+B&s!uI#X%KBNfaSz)V{vKjcu55=*2&G-Fmz{SCWw=j<=(W$WJ;$E;Tox>$du@9<nv&sV;M!s-={+sd<JB&f483DDB$wB}^G`p;|+*PX-hPKEVelSVf9Of+JFT`RUVUagD)L;Yx1fY~{Z1K0Qq6;4Es*>SQ{>k{CXrIKrurbJkPOxqM|2R`sllti5GA$w%DgR!Gv7HZqQV{QL785W^&0Hz8%$bem&h63Gn7jcGN0U%zniIn3QW0fI4OA|NAUL<E#&LFk5Kxb?*$o=whC%Yif?%U5?agjtn^VeUO=>z(#7zSi$^*)@5BYPL7;ojQ4oAt=bFwlE6F%zNti@w%AYdiN$3;gt2L>wIgBubG^bS?gai$S5fQSPK?NIV@Ptm#}Y>9%mn3(MeF>cRQM5tXt+3dUee(vP?8I+nLPZYbq?htcDtWXSdyCzEX$7gv_5JJr#wJ?lGi}W$L}CCtN4qu`-vvVXoZrrvoNMDsFiy7uTLIU7KO%FGHwS)9r;x$dx-dr@HR%b`(?}d)z}P7p|PybEfU5^X=o_ZNs7Ga`0>~<~f-!+q?7L@bs&h-+i}J*uK>WIqTZ3<KKE24<qyToaPVR`P}+3z4%|py}e1E(P^=L`>QsRg-cG^OE#2uR9g|=`<rFvo98fHOH0-oV?H}_hd+sZ$C=#BnXM2*Uv3cz@^S!HNiMOphLIq0R*nz1HNu=CipX^wW5^cmx^urSK2InTVn&ZU1W|(6HH&#`S2m)wYAp?$b5C0xInI2U*tSKUoz@jgP7KLqY<8iLqHRSG7e%91FL_>u8VvGM{d?x#C}a{W5jD2YFwz4MX0<~m#Ht+`d$w4{BNPzp0)vZ0m3tGOV!&l6So36HA}FN6>gMaRK%aWAd#x3hgbJ)636l)E>{%;K*wK%!#&n*w^Fp}|Qx3L`g|=2-PW8PHoV^rmXtHRi+W!9cnZs7y?it5jv5%6N=ia^<<JPXpwML9p6*98dmbsXf^6JJkQMu`PY;9t;(Wtg9MmEt=wO@W+UTDW4O2I_0X@r_a4NlOYnJXK8c94-k77C0<T!s+^39l_%m6=ia;Y`oBc37y|lR+je8(6B*TVoX#g2kyZSt{8K%Ayo1LX6TiW|3JUEkzL;tZf#OEu(4;ZHU;hXp3UhZDO*v)XKuMHJv@&b+<(w?lQGYv@doOs8~T^6o9abt0ao3$URD;A+?K!ZDCR!E^m`mY-pc%YelLnU;u0>k!D?U3<aUiiOmKm3P_?9*)d~Mxjwr+xSVjiBBsl>>|UqT8!3!$AR0i~L#MmXdj)dauGbr;)Kz)6wg%Farm<0}9rM3C*7u?vOXTBOZIJ41QcfC`WSIh>uoerDJd-Hu7qOun6$x9JGc<}slgT+#GqoV0V=<~W4I1}$=`~!U<r`XtNtI&jUB;4hr>(@VJGs2OAO(zF-6DJ4=k@aPAXzd}$#z?oWwxb<-&~x@BE<+Xib+1(exSHX=GyGZrkW`#OH(6BqY;c2Oyd+%5kgRZSa|`O=`Xfef!((vVXMnqku3iG9hbj8(%U&IGPJA}1&b{&P)tz46ttf@Fv@_dDFt~bs=eA|L`t4>`%J*mAhAqpHYp2Fx~rBpD`Qv`'
    b'Z29))50mDKrYe}Cw%2*@R?$Usbf6<^mi+D8#YT;hCN|oG7;Btm44Z3~<Y_84DluAhpNkznTW49*<w09D2CQmrT8*i;)v!Hom{ko}mQYqQu~}IrZnoDdEE^i;w<!XPYnM55YbMF6O|hb*YZjwXQAUkStZY(ftYWnrSgk>glGwI2WD8+!HY>4qLujjIc2>UY`qQt?Q{)9CQDhEfVgB*%;zb%+>vd~yM?$cgMD%l1TY7F(l4>=L8V#AbS2R~OaJJ^Rr?h3Lv?*32WZTQTt=T5gqX$j8#Va)frgWw$wK9ZFO!bGSrqbIovu*D?ZRKMys!hMD#ja_Uw5?Tpuj3KgQu89%cH8T&d6H{jWc|O*;gctY5-QfP6a@t`wiLvfO_i}iw#`kMS(c6agQ_!CWeQ~*D5k7puu$1p+Opb)$+psLMQo3B9hGWJY)cJH$`!ULip-&_ZCEHYg)vxG+ZTn(-!|7ZL`7Q)ZA2z9TM9N&t7cn9v}CkZh@vRAO|fbtH3}%jF-*#4$|;oCNtJ~%nN789D;k(qVQI9nTV<vxja8<xqOq!o+hbaaHMJViYRM+p)fN)PM$ky6(kLrYirJ{zjjIhUs1(~2WVTk#L~UCV*-K$;3u=|JSzz@7#zh4ni3TetcE=#uRO=2D;yI`!IxvSR%2BmRGM{$6_g`-fL2y;gYm!DXD%)ffnI%9Ba5fKil20w7t<8D1`L?{Ewi9TzZAK`>viZ)oLU|5YzWBk{E0>lvsIX>GY@&n_go>8JU2`(VK+YV=EBLLgy8|Y+HnD0pqfw&O`Q5B*Z5q@OeC4YoDYmccZOye_SS^05dA2o8t7WBRhAFWoqDB_pZMj)2R@7!!Hm+7O`yOQ3cU@j&mbCGcw2RExreoSD+si4lD`jG{5>%^Z#ITcXBOl9Sm3-!?+i0|F8rH_@E0CiQSwB9dWE6h!+!C|Dmj}e4kG*?RpLcW-I7!G>C<_P*0x^@+W)#qtaF)`G0ZDrIS%SELba}ePL3Z1miO}i5p&_ZcDy{dslG5;8J2Xstx+gb-cQn$cBoqM|5h_)TZ7N#Qp6(*sOKtCWqiSuki&?5Rz-lgh?{-am<}DCnK-KDENh%ucAmF~@iv{ks1<H=VrZRw3slq*59B{gJwX&H~DP^)0=Q|cy`7r6TNLI%AUE6M*G;I=FT-xTX8*F1*Dwe>?+YGI=YH8<JQ+Ip35+3bWUhM9YQRTqdX1uRHZ-z1nd1&UUBDM2Y=GfkDR*h8_+F|bT?X9{KF>D)Yl@>ONQ)5v6b-OZ~Jlv+acQIepTO9oKIGAV6VUY%YJ~4dclMFP9D>`Qttlh_N)|^6Udd<>WB6=Lk+vVFNvmh{g>kPx@2OzR}kmLp+s2P^qADwkrpS{_or4dXyayea>8`ZV;+!P!p<tWy~iVQ-DOxsZ@mo6xkCe0DMx?S9CZHfkBlR2(PpxO&Y(p4I<g;Rc6(5y(TOJ|mDjf&-p+kq95+XbU-8Z8#Qu5F4v*I#vW8_ppuC8I=|G=)ixqP8m0M9X5CqN*`bHes`Au{KR$*(I?XRH3MBiJE}<ZkbQ(`r!sn%)Q}%pIVuPBqE5#Qc1Ld>UJn|BC7@bZ1Nqin$)8hC-bOn=|EVcCe<R1zUzJN@JQV&8k#25WJ0;CnUJ1ml0_7g&0*0dKs<#U+ZdwA=S;=7Ij&V)wROO047(UAG~))+P+KY}-fhzpH#(Fi=btO}^mj$te8K{(iikB6CC7unlT#NhWEWv}^P?!c0Jz%%wWDa&jTIY3q8W`FSlWzLqK%_!En^g0R?970V6-x^ShQPt(FFbXc@V#Q^VQO_WHgW0YrCRYpe$r%C*zpWv}}=SFqsxL8uQ-iLNZ%--u0txps|VFZN2TnDUyx0izeDO){AJi*wSMb(XB?J(P-K&lGwF_YekJ>s*SBem9T0lm{u!ox&yQuCe*E|wM~fFt(25uOr~ecF}FdhFx9m)JsG;%l-a0L8A7((D_~KYh7{D6#;t}an=La?D>129*iik?M&63UR?SqyOJ>Rn*+$Z;+LGGXLu+7G'
    b'Wio?pO|r4I3{@K|HZ^5zR#p(UH8U$JRHiALVz$DY3T=fE`&@*OIRaD&ps@dUXdK9FqgA6{oY?8Hs}=GNxA*egK_dF^$93ul-$p*UK}k~HVo&bwHM6ArcJ?Qx>u>wJtCH^BOT#Lm*rXJ42YE`G;E3<){(0S>px>Nme$t~ccl6^(1xQp0{6$*D6=gNHO&e`uiS76I-uO<kgby%*^D9wj2xlwNE2Q5iK69)qC{jS9R;DrpIS2(tAWQwQ)`v1>Nj-O-Oj%br%4#vArrgHc6|51BCaN}}NNg`Ih{+pE&F^ilgGS8s*y!72v0E8fB5k!9Hlu7-HjTIJ-R*IAbze86Xwk4KA!wvaNsT6^q-#c_C4Ae4h@UrUnlZMLg0WuitWmaQY)?C-`JIxBYIogq#MUb_*3FAuVe-$N;d!&Bd8~X}XYA*1N8LSCo5j=6=umNtPj!$+MU#>ZER&zDm|(26iUn<!f?BZ3NtJ-Cpsj^AbkzAX(T$m_MH^!iV@5zoVrH31s#%rpu2`hlrWq}x8mNm#!jZLpEz?RYZ4{9Z%_hj2fXOp6G*J<3%TcUax8q!mtZZ#>;Pdag(YACOrYI>}8ckWscWL<Bm7@FZrki;oq%H4u&P$O=$XZ?Q_fc4hBB&!40%fSisHR0|qkeUDZHYCDWw5T**)3R;U|JQV#+YEWQCTfxY6z@VqgckajarjzYSFD|uxwhzwku`&uGl3TQnrI(Es~p3%Ppt{Gb=DtX3E$rGHgM#m3@^b)~oDW^IW@8HoFDdQu`**O{7;@L#(2<A~ROnwgqMnS&oc7+;rZv(`wn3nMm7gk+MW3Y-%k=)vc7agxIFVHmR^}Y_*tb8nY`3t!ZS&v{!SnZ8j=4ioDW$sqRH(x5}@Te$5*D>$Z)kvJIO6*ik_i4Io=dt3_%JqiwNjDAt4|q}7QK+Zsk%#j4oav5dkKVvLj~m{p>RHE7#WRg4sCM#U&oR@kh~MKCL1Hi|WEsv~P?)nisIm@SgN-DF!SY>L>D*oeYejX`QziW-I*Hmp`EEv8ahH6d$7WWkMF8nSJ%TE!JqZEcNf6l)R^Ml@Cm!kA?%?Y7-DVIxL1&}~UZ)}vLEZ5s+@8nKyLs3=j2rnbhmWo?UWmem-s6etumOEg)jgqwVWmSHAssf9Cc)-0dhx$--2n_3yQP-nYWO3|qyOw?8s$~A3*wxt-<*)6EptioFgZL(OlHiC_`SDMq(opxxo?6QnYEk&7<!A8wn-0hu{k=8S)rIlEdHk($_wxY(OwkA|s#@Y>|MQm!QwXvkJwlz>lNfc^}TN`aeY}$aP2@I^oY{?lzDYI%VY}&SFtSbdcn#CZjP+A{;d)2#lXU^T5-E*9`&C6ueLp3JFf~hf<YZ?ubCOy{W^Q>qrN>GMo(xtG-i3NbT0XDD3?{(RtG&5{$QM6l8Y-*!x7BRNwqcf}`TGV%K(Jqdyv1M3PZHpmU6p0c^>~|d)#f9Bmx3bYuP>k9Qjg7CJB-BQuRj)2s+ALNi4KpU9D5z%NH%&#$wv3IFV{*4FS~6`#<#G+RsM`@>gIhAJR*PB+$x*dD>|UEiYmpYRTWlLuM%oI&wHcL|)j?Y`>K*g3)S90rXIS!Ww^$z_>oph6tClv=lG-+ni(;6{3J|o-Vl9frMWZD8w?a%-r;)vM-Q3=@MI}60EcMKvgFNzleN4mQf8#6<njl?(QE>V+afD1sw2Ome^IZ_5X+p8JM5c=-qKgHvrb_g=tYZ}z(Tx>RZAOUN+O}_gcdR`K`P+D?#cgSh?%O7*m5SJ`^|$14W_m4SYAYoaXf<h;8I7W&R-<Ufpsf*BHZ_cDs~U~8RgGFPQq{K0SxVVMQH5blDBBb(ZAlqQY@xeG-5P;em5LR$WVYHySfg!?QENt`jiVJ&WeOFVvr{oySXONyt%YM&R>rI!BXupR%q<&PEn%BVR9cR1o0D!#Z24(p50mAg>C^Y!Swrh4_o3#VVA^d<X|lA8qflBIX|s5nvfFB={(H}DLcfsd^?q68c@E#I6%l}Q$tDskB<O&1K4B(#'
    b'wUZi55wFj?x$SRyCA)b>n&upHhF1u+n9-b>5EP#<J6D|8=>Z1Nu|n#e{u)W<8^P@gMb=b-$vBLY37A|Z8bv6BRDK@v^F<X!9(k9I3_5}O>a)IoFu&)A#Nzy;(G=QB7=R)}>mc9x|9_L}*WJ|^v1qbioxlW2f|e&5mJa`>Su|%Mpj0X<DhiDyMj|oZ{K{~4Wtz}^{C(6pt{-(tsSgxXKT<%YSO|i|2q~KiZ7WMuYE0WpNs=OjG;Om)#fXb!HWafWG{XODb3~RXlP1_u8M0LVE1uoP$|T8?H3ds3sD#MHC4Toblxj5vv9%^NWJ4y`%~$(h%J(0Cj<pxRd&)l*!|dr95V^>TCX4wlSR~q0M#+F~^NMkW>?sPbX;Ye*ih`ORryRQkHbF|;=QId+I?5K6wP(oUN(ic0w386XBP7U~QYNJg(u8RsCdO$P*d?TikV;I`8x)%u*f9pH-F5ElmI$mu>({pOGa5}Z5t7A<G?Z*t-Ncv5>3Pj0L*2QF4Mr?jw|95Fo#(j3(xaB{uC5ImG#MJ7^<txvqbdbp-)t|<kr_FKL*}S!e-pJuBuIlhH4w<6s+0*OlonWIQCHjE@fnfVSh*No+j7E5O8r8p=7=hdO2Evbj@o_HiZa+>MIn-jp`#jRqXi}<4YbgyB1}+>7|jL|ib6>Y(TYk&CXJ9vVwn_c&bK*|jS*|=F5MQ2>C&aI?`}+yl4Qgr{B3lroE5%TBFI~E=}RQm>8@HNX|!x=4U*BeOCmxf$zhO$j9{qS8raDuF^!WFWF(ZrL{-k1#Dg{nNVStFri~Fav{-{tsVrF5NTHQ1%tTTQi!uosG*FhKe><g?AtP#H5d|!)nq<Zd#i9|2D97)9`;~sV_0GC-s`|O(oe>Krr6p=4q_o7DF_}rJvn3G}pF0u;Xv`8Qpa>>XNfJy6WS}J*MKY#LMv#F>Wg1|kG}irYl@%DIlP9~elW3^eqeh5KM#x6n-OwT;y6y~y(F;^)*wbHYn)i7osHO>olqAy1EK?K|6l7_XBpQtxDl$@KGeWVWC74Vg%3=rymq9XXkTM{E%CKx|I$fDj6@-dtF_R>a!zGfLqRg5xA|x`55vamuC}=DjOj0Q}lxaqdi8V832{dGF0h9=$42H^@F-$WOSWy-=6lp+FARq}VKo%@)G>D}cNwG4CF-bB*DTyR1HjvoY&o_+3mhR}P{;nqcRyMwE<@mZ-W=s=GWhVQ&NqyUdWFZo!5j09jXoZc0*&zgHyM(t{ZOcVd2-HkN1PMmTtY}2CCJGRx7b@w9?&8uQGu^rGe*44bQz>ARNir#waJ`OmK!cGN&{^Y!lRB%MnvBNDu*G?=dyOcPSr*@&#wYJ<nv`UOM$;^04WbyE2BL-pP``U`%xUJyv1VGCrHcx}jGIu0{cAaj5kW$==PyVkNWwvHE++1~CeP!lPrIopCTTJlq91j{ob7{ciVcXx35y!Rb=?(>l8O^iw%MAHO-FYnqAP9xpXYt|VIYmN8-6L*Nw0c;mwNf~iMy@3)KAwASc_IkJ;yZ(vnZ@pq)T~pLQIGpfpAMOxo3|sryWg@s76g^2)W5YIb6(SVu^vhX7wxB)4I)ALlnk^MQK{9Dk!qjps3`cP1kAE!jMq~L|Z1dHcgGOJjYT-jjsAqb-ekvBxSL&MvZKNDAJPJQ)3#7QKK<SL~1P?Nn;U;H6^4VHqr*}>+ic)l4#oP_ZqJ)^H&nFsS?o|#e)=E=I^rMz1%d2h>>E%QjS+3qmz-p6NhcLHjRpcz-ZX0qeg>cC9pcb2`ja9-XNECt`TC!HZ_xMR;*cHR_R$rt+r|?NChiJYep@wQCk?XCbUxulB`D5mJ&4~T-Lf|)FlQ;Ef}^1X37~LODQ8$HdeNiSfg!5O|i8_jT*7Bsx@NKsM?C77OZO)qS1{TXsxtc6=PO!O|r3DHticLHYf!#lxhkYSSVIgWoj#E+iK^g-eXqAB29|gF>4yuHL;D28%Ef$ZL7_$TXN+kwl*sjNo;FIC@GsOWo@aX6}Bs8-mvF!y4zDIrcqmFrp02m'
    b'!7ODNshLA#*7VJHY-aSuVQVy-QEjCuDllSfiip_7MzuwgMPk}0szX*WTA4tm%G(vF$}1WTYZ|J_L=}x~S+cV<m=&3|YQohHjOkULw%e_hu&hf0vMAc3#RkT;mHq3R8)7!JrdhK!EYwET^4pYFQy*+P+O{c1t+DCXS&sVbZiY~zidANk6$KiNi)-e!($E?UZH+~Oi(_q4ZDKX47=Jsq#H(d$F-@A9vjsK{R*Y8Bt&CN#)mipbd4$?F4TjZhY_=^Mmn_RB(W7X#B*vn=+g!g_Eh2(!&6F)fM9UT_nj)ytM$%EFi8h%@8X~b&V@qtJvYSwrrphvewX{_hjkOU`vo^_XkNE#TeUX9TA$gYwBB|QQvT0g8w&t}IXw;TO^4zNWm2%lCScr+NiWt%p5{5{SmJBhNrZ!1QA(0v+_j77lBUqy(nhKPt$w;P>F=HDj2^ts_nnc*fOoEAG$%+^@6Jjy8Hj7bVB?`ukv83BcNmR|SS}akFM%dO;5X6=eO+*q#B()fV#x)ddmc@;%8dFA$SO|@=vTCDIYBivf6lxktu#p)iL}0`tBF&h9g2YBE74va2WQ=4eC?bfHVyZN1m@z2Wl-DiN3~C{hDkDi#D+wCeD7KAcgwj-KjgYLJ-KZ%ol*?NrDzKrb+bBsbs;z2GhRL!vl5J3EjZuwMRFMWOY*uU|Nw$c=i)g6EGd8gr6KRzeEgCV4MG+c{Xl0{PBu2DUX)6}kjk0SRiZ+UjMX1)%vouDdYAuS3K$Q_1tZhXaOookUBG}q3v8-B?XsFtaMomVB8lz)lXx7nUX0fbBwy_FYjZD&Fv|B}JBUKjCT8qtHq>wDBhC;<qkW{AHEgB%ml2)TpXv!#7WfMtbXd@=5+d&X&cVnX!vr@78-OcZIJ!&;<noDHXlPokvlVfaH)L7J3MGdi{jRj+4SSqN4Qe$YgEvg!g-P^UZtk<p^NGoME8x%$JTCS0?vQcayvPm}2kn3S4&$BafW}#V>Y^D^-!4OrX*s+SSuwuzcMzNCB7A=by#*I-)jaoLdyH_I`dUd!Jw>RRg%x#UaV$nq)MNv@{Rbn==GSpOPsHj-cwi?l6L0Gj$*)0`{3Q{lygKUtM6l#KuM#YVpXf2GHX4);N*rYXWj21#LR@&GjRyC-LWVW<xMS|6fYbLN*Dv;Q@%WpNeH3qV56xFhrrbOE))mv7;A&AD3qLPZyNMu$NDVbWERy3O_ERD7(*x1^QMbdW!d82K)Y#0k;NvSlOMMY?~#TcSCv}%nN7LuZ<svy|ZL~2d3Y{`k4Xo{0WRTYgE(Wu3NHpPm@tZQP`i$=*)D;lD#iGx&Psx_<@*eVNI1gw^gs%0jknTnZ3sv=FXV?~PCqKJ)?2CQ39YZlnrqZMW{)-+h#XpOXL$zqDA#u#m*RGKYPS}4{ml*?(6L9CG$H5SDMQM72<3M?`VTSc*3Qc<>yZKF}NZH<~0i()FpWQ_)~Vu;!`7_qjPSfDIpV3N>KR>>M!n#jr&%E=01MPn3W7BW^WP!=o^YBs?d+GP@Ih_z(fV%tSx4Wim3Vl_xfqAN*IS}lxJnuTmtWeR4Yq!qNI4XHIH6&TnlG-xU<v{V?jENvTNDm0qWv}!7gY#PweQITw{*(`Uvdrx-mx~{iA?%P<^W@?OT(YDb~PS%S7wMAoEEfSj4V>)5bqPAAUQMGMK+SF<dwHq4RiyFnYzIASwcH2E0l<p1F6`M*<TIHijNm$j57LhbpWlqFvN^F&^rEE4$Y&8@%mde<r4OxoY6|+h#DM5EJ(9J_A7|Lz@d%qH`5zc$YG|mWgj)>YVq}ZDl)hV?$p;)6+GFxNqof%o0o4vlf`TIWD3nBSyjE39pOdoPi+o(FjR@hbw+vn%sX2;0H`S$U(USn-y+ZxG@tW~ixO`5T(ltqeUn`LGeuxe&j#cXblTPn61?@PVE8+Cb-x@{248fht2rLuyCD`8t2n`tdqUE5m4v8dRHfYLuFyYwu$@vgQR0NPU|rE;Wkd2Wp)gXIM*hHl|r<)zD_yvt7v2V2pabza%L'
    b'-tl3W6$d>zz2=Lc*+9(3Ce){_c`lSC#ob{d$V59A6&6C9p5XBN-RFzf304(`rYO#Kvh{|DTYXV6@1L>K*2Vfj!RtGlDs`nNtk#}Q=7W7M3vc%yniTIEPr~!Vz+p3BYt`L8*;o9!DXl!S=AG}l>p9*_T5hR)>3%0?j&b=H@%iQak2`z0sKLSE6Hw}eSee)RcS~;%{(WF`?N4?8TkIu}$SK!d?yJ$Q8Y6YwA$2cj+;d#QzTcOdd+=_|X};xH%rGFLB$Sktl!0|cS4*VTQ-uWwh!)t_+nh`_L0YUW-Rv}dJlVV{NxcQ<C@j8>g(g)ROG+g|Fc8vKvim{9r4qTTz;m%0lIm76lMyPWCh;B3YHOytIN>zGC^()l^67$>Xv;h|G8r<VNCx?$WS$xWO2-0OwB9<<T-yy(my}d$d_$gZ>Px~O&Yo$RQj~657R0hts+Vw20-3sX^34aSqnnEyR3_1jSuDxFFXHAOousmtktS9}QnGHIc_%^KON95m`8)Hq-)_dSVoJpZiZ|PCP0`Z|R?%%(qvvvKQ52Y~Fv&748V#tljgqiz6q^uS?8wYmlONAstJqK@8Z#i07wdLVjf9I9p%JEy8vK^IpS9OXiV+F%*+=<%M2(ahw%DxLGF29XVJ)^c#?_;03s~AJBNmfrwl*wi+CtfzNZ#tdAFX{PwETR5hCon*zcl(DKA7&LK8m6OfXI-h(+Vo8GO#I&de!5)4XU$de1_Y;9i41eRrYQ+QBkqAv0GWr(QQjcrdBanRWVJd+O}HI*;Sf0BUr6#S!_&gB+9*p=v$iRELM)T!?HZ?I?{HlYii9wwHqMYYJT#(!g-|H7S*+8)kU_GM$|=MP4jBq2``JIshcZ)yK#m|SrxLvvLePYr5YHIH}T)E$NlTSQ8oDUr87aKs;<P~I3Qp;WC+B9qB|?vn92g;9qQwa@iF*^qbU1u{dWC%oLV#W?l;w$@Kr#YhLALjl?l|dD!+(NwIZ>K2*FhOAwO_gBfr<(&ISZT9xW7|yv&+OOmJ)Ft{F`VWJFxnA!t=W7DXBM4rL2IONx73`?KRuXi_MIMl2w#QYm9~0;r?yj1h?lr11t6MK)Xl>^UD;osLjU^)U}J6j3=<T-z9@b-QNTWn)B9wn~i|3rR($V-zBa2r>!zvHp8m_{bIt$Z^&pM>H>7lk)wyah3`URPqJMn5~oC>rHKo%PQ~AkFj}enW;6P&?)zI6v#x16KL9GY60ECLZm5_lorVv#gJrJjH0B5B8`&+4HO$wHZ6%HL`6w40V0p*c4*S>+opj^NhOUF8evQj#u-#?6&p@-7};2iZ2%aPQf(GvEdxq~G+ScYi&`Qz8&YUA6^f8H$rOgD1hHVLLJeaDM#yP3nncQs7&g7#v}8@HELJUTMyRk=jT>mzpw@^sklMu?YGh*CEK#&osM}hi+eWCxNw&$XZ5oQmMJ-z-YbWK?KKExMa@iw$_YWDQYcod5t65u8+RYZXmgQ_~S)*)`NuzA7k`!#J!|!n-v8kquP+GC5)K)c(8ybR5XxfbyDB7bMHcBfMV_71Kjgw^9Du~gsTN<NLXrnVxtW-$`(Y7dv)}jrliYpq@ZIc$oq}3Y6D#fLif;CZJ$4q4gt+i}5D`f>_j4F+6YNl!nMX{|Btx#J=&~2?oD;CsjCKREjvsT$cvoS{08x@-h+X}+7Y^{Y1p+?wIg$At6wWBjA%$CiWM#V5?HpNt}p!-g0CbCw`Vml1Vt;}OZjj<7{QLI)msy2$Yjbl}@RyBdLg4rg;C9z9lY^gxXY}KWzwql!O6xO3<O4^CBQ)w-x!L+5dTS07WR?)V_O{l4}GP5$9W~NY6R%&9~7Svl?7A!$vwkQo?*_PHe(WJ;)EiyKZ8lxDtjcZ2L8(V5^X|Y2osLBf4D;21#Q5A`nER4(U*DO&c#X+qlGYuw5jf`Z`tzg9!MFgM`tXd$|V%zif?W*$7WX7>kQdp}Ni$|5rzOD+!R@-XI8iJc@MY5K{EfZ)mYK=rmRf;M$#?iKjD_6eZSaq_iG0D@Sm#%!h'
    b'XYmgAHDi~SKFZIFXUJ;Xb*qZ}?wcEBprbZYDGEa%YXUIaNwFHE1q@IqYBgrc!&U`r$u%^&sg(mNOJv$B`rBODBSBe2%{8;!?NPC`ir9^$uX}}TzV6a(=@8`7^yt-_Rx4=PRkV$jR>d0yHmKTy+6}3#5^TE@v}+r4a<pq$v}|lmn2Ie$ViF3*qSlL2TESToD2k(PL~CLSp%QQH+vRUmv7*qv?X}5EU+vP=6fsaSvo#hqLQ-v(Y!-l|tR;;Y*)b-eD2qnf6|qXJ)VJT?wjQyTLe|odYBEX`mc=R4Hn|$KXxkRW8)({vHo>bKRTZeMvTch&Rz)(Yn!fioYBHN@Zb8vTkWk9at7>6cThndXElVFg*gUDVVyJ2~ScKc==^CJ#Shh$H#hqn7M(LWE)q<OEpDxz&HnB{_v9_65ttY(fk<%WTSwrpU&wqDczB^bUvn_nJ$|~>L|2^|X^LBYz3Gx%pb+CVJ6@Yv%`JYbYl-7+vy}9a<g1}gd5Jn%7Cypt8DIw-`{%O7b@p84W?QHz%NMr?>CRU=2Nr<gV8f{6E#YyE{)f*cdR!TAo0+A3{EK|4U_OSB9$X3*9Wj3_*bz*jNwo;7+UUM(5EzVI_CPvMcx14V7NNj9a(M6)72^cAcjU!k##U&+KHlk7@HDW6!#G3}jW=drgSkXqJ#w=87HjSff(IJ(Hsyn(-mfAMh#@5lTqiEHlELx2vvnCKAv4T-sMYf|_*xE9iNNZ87fmqtP_uXIT=Vp|GEJ&qN``G17mWX`q6&5J1lB{V68z|=JT4tD)nHbs)Y+$jIXp>P<q^M0<F^v|<gxHHgHdZw<(WY41ENd8uwn*5qS(vbDDxi|FM#ZsMv11z+HB`#UMUa`cL6addUHRS{2@+sJlF_8rjB81;q^Of(sM;}56-A>MwPR6=g0?NRMvGcDyt-^;(9|synIlOcQkgQE1sY(<j8%#<V1%tm6{)ncf=neTY>{oF7EQKISko&66lAoKQfRc4SkbktW++zFQz@9rYHVq3wPhNxR%L7`R?2EIi8NRmTF}jntd&Kym5rhbqN5tv+i0|GQ9)wHv_`EPVxo$y6=;eet73~}sH|v;jf&KfXxfda&6F~m6@_dCF|Dl4TV~W6lEq1yS*ROojkSugh>F`AS~VrCro?Rq4Q(bhqiBs{j9VK<v{73XV@hgmsjDb7n=KFcj<LS|J7dwPDV3O}su@kARLoVP(eG}#tI9%VD@0nNFjg>>ST#gq#v?^zLAH|E#I~VZWQ<U1WQA>8WLVKv8(7vWC9rLZ+BPyMMXEN~v{ox<jafex%rwg_DYGQBN1LpZWtf{v+M63THa5s;)Kpd|)MyJvv~8lrVy!`{#x1c?s*P=pMXYREN+V-i45B2_w3|UfWV2FHV#+mGqD^Z?uv(2`v};vz+jDFhropCGY@nv5D^b5z+odt26(LMzpYM(GdfQOiw1sA-+doZbL|bJxqFY7`WQ-=(HIrCVWGzLv?5mpEH5l5_gAkFGnp<_hmItkoHcLNKbW3K^%@S&jSh7%3PSpS%KWG#$`9z#PQHaEXk^r!;%@-yrKGdc)5d8U)6UIy!EDgV_nrdjjDO}MQ+H&vuxBK^4jkWIEb|}WlVv(5xC8AhD6C#;prHsa`MU81SB_RX_8)<A(Q5CaR#WPi;#AvJ<qKFeEQnIx$A(CWfHKS%!&8jq6Mm7~8Z8KwQC5@zMwTQwLXsl7OY-EU}*sX}RjAGPi*pQ+r3N?*j+eWG_qeih}v54DRG-%0DsM?m1tZHVXV_1u0V8)`wiyA8xj4NQ&Hmn;;wxTw%CbrolYAZ(8Emk$6+Zxer6<FFMMXfE0Z6H%t+FNSHY+4pgwlsemT&#1ZxBP9{B&%&kt%@scMpo2pC=s=bW@B15*fddFMQSvRjTSMnRhWh-O0B7u8M95Oy|V4MVaM<J)!|B25u!Clh=j~Bii<@9Hlm`mV^(Sk+FL~1C5qJF$+s+9C0N!9**0SnZ561fHpQ7G7Rj-MsIgQ<V@BCE6q$up8nIMsQpk$2wu=c`'
    b'EsC+UR>suYD2&2IN)c>XqQcu_Sk|#y8jBXRS~e-N#;F3ThER{!|G(F({y6%2CBNVJ&$p}k<@G;|uj`LAHjPbYmS8fPGM3Sbu^C9BhGte{EQSe*tZEZ7Ost|!S*rp}qN<QARBI`<8%c~<85)@yjYh^cO4?~?EKpQ!stYBfTShEZ8Zos66=Nh=)}<{*#fsRf3fmPJs}*7>&{i~RjTowp8z$QkwHDacD8x~*v8pU+)NLj)qgrZ)D$%62O;BxOv|C2j`CG7x#!W>gD5R9xhASFNYE7|XvuU8l(MA%*wuIXe5Nj5~V#SRZl!ls(V_L*k#k6R|mfJ;aZK$=4sI{X(Gi++e7Adu6n^P-R#Dz0Ti(6L7Dp+pFbUCl@w_a>j6|_dlYZZ;G7R69M`E_dLx9sIcOEA_#(M+)>i7aCqXw&Z93rQBnqZZMztVLMXh?-UmRxK24m@H97v9XJ2wUcTKY!)@KM%p5(H6f}BG#ZSXM%u>PQK+#(1#DU)YG%c)i&SZ;Erk@SH3>4XtV&44%8O}++fh_(My7<&WokB}jgn1`q_&y1Eg2$`)LUYWlEtFYs}+r6HHeL7n^>_@vn2+jVzG@_wHUTGtXSIFh=fpN86#$rHU5fqBPF&Y1+lg%GFD4isH0-VMMl(Ew#L+Gwl>63qAj9LuxwivsLa`#prW%QT4srX7L!p}+M{BkO^j<%VvTJYDlxWAL1v~k8&hdEk!Y+-QK=%VYZNrlmZKXPEsEI2qgG9{K~^f!trZoD)NLDMMwo1vv|7fZv}!H1%@CBc291r9qOnPhL15L5SvEGtsL*JtD#c{9V#e6UssPk%mWtT4XxOzH*rP?L)-;;bS~V7CvS_qb6%~!3#i*ldHriroD`G8UXts+{6{9sa(TR{R>UA}Zf3ExDyJ$p|SR+DHXfrDoKhE3zd%l-8#?vE2P(>K68yPK)v}y?1_uu>XpZcA5<!=qMDUue&x9Tfb`cAOkflQX#u&uU#Q`R1>eBbbE%}tibCa8p|sDtrs#^34542!1dsD+_wG)WYe(pHfp&A)tC3|NxqNXD{BHm@%==Fk<XcWt*URk_HGtcHmVMvAefG9t{@OjH#m5s<AW%2?Qh#fv3^q9GYFXl$hk5*lQPOi^gqENq#UnYB+YAe#JKFsP(r-!<Im(y2|W8%WQPIac21V2!pm!y?QwM4B>XG?tQ8l8L6>+|2j5^}iw3Z?ol%{Z3iGA@(0*<&8$%M07hzI_v??HrqpiL_jAs7K<B3qS=<li%GFjv~3nrBT=BWB}GI9C8F1bV_4<nS1R)P=3Tp!V<H9_EPdOIC73}$5@IVG6OcK`0))LoQ)q2qR0>+4=XZ9ECi}ZZAj>5)MQN#&DPkgEv7=xjwknB9F|<fhVur~xW}{3@Xr>ZLl*BefVnQTHG>L$~3n=@p$rgzbBnhGk3{1-?Ok^yj6iJdcQW<8VXU#Ew_Asc3eeIc;^;i`Q&SBisl@w;Oq$(EnfvqZ$RA_`!VlDUHyiq_5tWyLFW<;inlEob>_uND$X55J=%wTtQ2q}Jkb>xI0Wf2K7qHVf$v+rG<K2DO!V#L9jNsTm~ZiXa;NfRR^cXR@iCJfk2Niku8V44;+DJU6=R6(gJA~Z5hQH`R=#4R*aMlnkvlVVYftf3gx#+frw6ihUhO_<06BL*OXWF#3Pg*0Xq#fHpmlV)Kf2~o8XMVb`ZjAo{aB2ds4lzG}Ll#?ROF&bu*8a8h37_t;J6GqT9W)P%OGM;v}Et5ODZgnnl8jA?a6;W-AC9$g#ZH+~O#8xQUG8AMg6IrHM(prKbk+7mjv<9?oM!8(MW0;bSjks0btr+P@Rbw@hu|ZK7=OoV8(3>;ec3EjrOpI8KiW!89y6qJvOwl*Xlw%^0#W!~145-;e5{oloib6<{MTjvJf?tkoYxAz6VKI^=CYEU`Oh(ZLLN<+9v1rh37|B6mFw%ojgsC-&H4KU=HX@B_p;T0CT8&1FN&dgi->;do5|(CFe-_|sK^aXA6j?+o&SoJ|XuSPzF{szOZju`n6_S*~'
    b'P@<6(B}AEvbG_S*kf|(4&67pj>#fb{qn-DA-CZKPF-1{xZfzorSsI(l;kVz;wRq5^H3o`^o3>(^3JI;gwbob}#1|BlhH38YlR|7IlUbH)Hdv*amNm<>Al%~#d3%0+c|_8LnlWOzS7+M$u5GUhi(*L7MvO&!y4jX#1%n`gNf5;#Vi?;gSf!K<G9wKeWt$~LS*1p@X`-V5Ok*1?gKTC{l8LdDENzmIL_&frh9N+OBSz6CK_fy~$*gLVR2C?sW>HZLlO}|y2*xy;BS|3?(9q2rM$;0ailoMqCQLGB(XnlaDvAxF3`7~4#T!`GHvg;WUPbxqwdT(5S*-hR(M(pF64<8HP%#yvv{7iIM0)F@u|OLeAwd*uDHt{^YK&ScBE?LSO{Nw!XriGt7|@#(L{M0@8bqkE_1BkzG?1pTGiXCnX%Y%HiXll2jFF2bDIk(f1}ZTo6^g2{2*`-APs;xrL4AMQ{rx}3f40}-V<c%K1Q3G4R#K`)wzU&~zxw{1{e2Iy7R5?mtBIzCjA+7z6-K|~x@|3)l-WV5fo=bq|Ey{`1eqzaCY#+<$~M(O(;a3dSf(kDM@+QUsM;%8BRPM6@3)rULuxc_8j8eKjTI<uv8cAiuA0HOG+RY!FjXcki)|RzEv0Hjx8_5wY?~ETu$J32n^-1T(XEKg&HHw$x@;sAFs#|BgQGgywjSbLro`DxV!pzypuNY~s`nPkOJu#uuX0{&Vb(eiM%`x07<w?>Wg8Xt+r7r?R&CJUv4*Eu-5H*W^|QOP9ct9n+Q8XM%R{%AJ4(FLS8HI~7OF9lsVLhU1x7kOVe4(^$6HsH-MgC#9c*>6>8m|5nW>tBu&lvY%~WkgWeH-Gg(fkz2Gq?O(Q4eP=EkBm7SW=tXo|6|lWHx9LulI?v9wy)*tVlq#ZhF6jT=)fjX|VMi)$NfMUgh6V`?o?tXi=e)JEDdw$W&|D`>@Q6{5zI5sgOJikV`ls*O>xCa9>!qLL#Tu~m7>DluCrf|8?H(HO986;V;Or2|@!v8@|gHMUD_GBz!ui$z7Kqi+K{xpQp{t-eRB-nLfQtke`*%ncE$ENpCAG-@nSv_+<D$pqAFTOn+1d1~c@Gi|*&GRBCg&|--N?b~$PtMl%v^IB?~y6s7t8&YhQY$dG6Lv>8lC|0CRq{V7ANfx{Ex-IBN#@f(qSkYqG(X`F6t%GA~G-)Fkqh#8GjYUSqMMW~+S6Q-JElf)$iyDY3^4q4U*xIES-z*NZ6}rYZLWL7)O8XBrE6q^01#DAfTNO4HTWlq@7Qyxdt+u97sLCmn*{fwTf`y|b+ew*4W~|k#V+pYas}{7HDI*#!1shQo*s^Ha(XB;dN+>Ovt)w(<9Imo88dve!DzZk4V{K%uip8U7Et4$T#>updRxMFOQ#PPhmYR^EDyZ8Uv8DRBx6ZcJ6%@PP+a8+~C~9nj6%})9-a4^tZnIjst%D{g8G~AiHiE#y#TKHpRTi{p#cX3i5gH6z7yj1f*Pl9GTh2&SZKF|bMQye%g&Q?C%4XG@D3Y5BTU$h1V$ns7sWqc*GK`Gat3{Jo*eyU<HL#ml*)5G?#2ajA)j_C@v7*^F#@a--jRi@fqf~7ZHrgVs8ZDCrwhd`4Ye}lc(OM|1YKk^BlO>h4HWXn-YDutG#Tyg~#WIbQ%~aa08qh@;q^PP5Z6#_biZdof6-7Z3Z5vp{G9wm?8yi@y7{y7VBWZ<dlCiaoqgd9XYR1%7iyF$<qe+^uprW-?6o#nPVu;BF8x@kR8nI&(&0@ASqgdJ|TSA)xS(Qa&QfxCqOp-R*HZ2CDNo;Fi+Gg0<l4^@dMT(>ipo)anjg3*NOHrdn(MFSEqho3|D@NGKAw+8uTJv(TtQ1~jTu3xz)=LStG*uHaYK@JpgrKro3lXU(_1)QUldHNDV%XWHxo%_K#8no_L~R(2MHLCL8)Fn&DuJb>lUgHUDI}D}ikV_INU=p^w8kU}6j5gDb<(6vM>Cby!8HQxv!v#Mb3n62woS58TN`Z{*2NTUi$zSaTN<NLwWC#0VAd*%'
    b'#<W<p5^QZ@D5%(GlC)J6QAI^XLp2mhu~DeB88t?+V{Ds6V$p0#SgM008jU1TwIPkDwvA-bsI`o3qfv%bnlf0eMX1FVl8De@G*mMQB1o3WYAQA&h_SZCtW-wSRg$9EjbOA{67u9l-E*$*cQuSynrjxu+BHT)!<aUt(i%3gsJ4nUXsa7Wiv(IWh_r@EDAYkrlDW)Q3{eHK8$xZO+A1}TWj2ha3u#EvA&pUDG*&82Nu<^`Hlqg6MWUdohOtc1lW8neQKm^S(rFDA$)gnzn8XPiy5!VGnwg>@6j8KnS}lz!6SoI#TWTm%6xE$&a*Ehy2_-BPY-r5b(o~ybz?zwjqNWX!qZop=B+NErVQP$(w=SkNHWfpi1rp5Z*pn{hU<EdEC@GDM)T{F<F3Q+jC2XT*O^9q&w6;Xp9_m$f46INq3dT}{R<(@Pu|`%kW+>ZKwi>fzXvW$xwz{0wNHogYzH63Dkfx1{L~SAzNhZb<7Qkq<RuYLbHj36VV#ykcg4nS|5v1EDh>fJ$M47QsQL#}_ZQWh8RT~T@B-yAUi88jz#*kXcY@&*ZtZlKNil!4yV?|WNB1>&ET1#wZXw{;&zZ$D_8EPWN$zUrDGRj0*A`4j3DOn;__H1<6twe=kSV%s0T1)e;D-v646{t;GHq>pRv}|K*MMkYA6faips41GXjg%5wV{M|*sI^2EF;bvb$!atvmTDG-tqEcX(rBnQO2(+zQ)OnYs4HVAtX38gsM<<M7+ADblSal9Sfa9HBG{NvQANNma&O)LJY8_fSb&5rZn3d!*lkeQ3AGbeHH~3gEvl8YTLiYYmd4taYAR8)GS#w}(piHh4B1U%8vt6YY+9owMvbW0(pJSA5*oT{<)X#3R>V|Q6m1%k*u_b)B4U#!#;DUMEm5eWP-r7bsgXoeB{nM-gwRQfG-@X2S}dDPtX4IG+}h=^Vl5O#HH!?wXo`v{X)uu_V3QQ2v{;q|M4^x*N|>We)k9Tm+OuLxVL>dcHKtb7V=0)@)NE3*7{=PMwu;&#RYogh)ncNOvKrP3!4*ZV6lyF`8qiveR8eCVv>4VRi&3c5SfItR8yeW#8)Gf1*;@l?Yz?Js8yi&{RBdKkVv-`!wkkHZFls9m8qr{l6|#b>8B0QiNK-0`W=k@eSky9&m9|MX+AS8?v9wynv5b=~Q4z9HqN1Y#iYsG9gA_(I7Pd8uR9gkMBC%9!QKHF3qO_RQV#OsGN=UJ2#c0+vA+ZcCMx``cOp1t&v81C?MI{7il7O^Uqeirpk)ndd5mBOyni-0WiD=MCXpIDHV{96v+8M1HjbOA{2-23&YBffqXpM<1V$l{#v_xpyi7f`$Fl|PPji|J38(Iq{(YDb>G;NK7$wg5zgho{*Nn;6GDk%usBSSVejX|Qck*H0JY7A(!YZ}I}1Zxqk5n48*X*G?BGEro#ZK5odMF1Glwt&<X7B!8HP?m_TsFKmKM#YU|Gf_pP#aP9SV;Z7DqZXktMFdn)wlNi=4MbHH6j4~jYKpX4%_=lnilW*BYD!3|G$zTC#X%;d$*D1FD8)q-T8*tBtwk~R-4xVNtjSr8Qe#Ghw32Bp8k18EMAA%Q4K_w8DkB;uGg&CwOv7wwjYy2bX@w>bg^h$VZH#1Oh-(<6QUys#GbJig1fv=#2(g7kvJ_~@GbS)iB`Hb-ObJP3!~{SQl1(&#v}DOx(U}Nk6h>GIO{Fr8V*&+{lF=y0%u@!LNJ=owSrTJVZ6sxi#@N=P!Dz8qu}w7+MT;2GRU2r~tgKcQvVvP;w$+(HMi~N;szT*+2I;GYOD3o`H3qSbjf+Kf-LeTX)Xig9tZI#eRBT#GjI<`E#wd%BGXR{)Qhbo37ASe18E;+MvC4p>Y+HPyx4?v1lAu;d#tpKGFzQ*yS#`~787TEBGgME+AY=nFNTIZ2WU&-%X-%m$eb-piEf$kTg2pYB*`^{*4I;v6HZdA10}^SGLSm5H@p8WIH_ddb5oC}ShQe%-7%5Y0QM8sz6^)3Eu#`zjSWT$fi(^?fieZg{DM>)AXp1tU'
    b'$r_@7%w~%Gb42%B=Dq8!YUPZXh=wCsHKfrLRFwve6_Tb{HDgj`GC{V0h}2tNZOdaufv`j*87yMLtW`$X*sN+J5>in{15p)<(UF=eCV{mW%`Hl3ixgB4lu-u6kXQ{sn*?aHOiVGO7B+&#l7d8lgv41jCS@knB4Uk;3?$fS!xEZoYzz-|%!#&U$VR>E-U~!%DGXq=(#*25jY==P=%FksDv-=$KuJUqOrY8_k+le8K}OJqlSWA_Lr9`bV_7m;HjHSEVu?ynLJg(!-s4S-VhmMS*2bk0Ntq*;Sz@&tXw{8WYBsTHrAFEi(lk){*{<$pCSyj@eK~uz)@*>&B{spJHa5n^7JxNHqeY7|MMk2jO{N=WnPnR#sfh||B5yByr7xEhEHp{6B{e0R4VTT+{5|>awKid9y~FAnziwSM2CQt4bD2d}`i$1N)Y2zWyJxvjHg-xvQUb`Z7cjF%S~iW0P(tntd3*K67rpB9=TOlpEK#FMDHdwXBrQdzXvQ`*GK$90lO`gR+KfrH7_gHRO<0RmjYdt8Sq-eq8#2b&(P6UDs{7Zss5N65fM_iiSh19mk!obLV;G7whLK=sh{&dt#8}%*l7ObnS(>oJ2BG_%WQ%D*Yf}kRD*}wAVN6A`vs8_WH5pl1luJpqv8-zrHAP0LvNaSlQKK3PHcXMC)*_;^P-a+WEQXj&h8Cj0V?n5>sS}%Yjij<{qy{B6x^bk15m<~LimqctlBmTN2(=otYAsS)HLPnJVA^ap$q^-OM#Z$2QrkwEtz^+ysexE4XtgFw6vD8rMXf-gSw==>Sk{0k3e<pVD`YXTjT(x!Ae3pg#Eh-7vnvG!3ayrnHj7n_V6BayG|j9vN{y&B6cv=%QJTrLi)gl1!Lr#iBWlG|Y+{RJZIZT)v05>zh?1z=B~h)hTLoyX5=mkWV%W9_)eu<K6(ww&WUN{=7TJ+(RYih}MPjI|S|d?WQEiN4V%W(>+AV`dnNn<)5Y@|?BNGEgELf~)h-T5WWDu+yScsz7#)?IlnlwaZNwzjMMW8XLw#63Fu^A+cZJCov8(AY_lN6vNY#MBhixx=6#?os>#j!<=m}-fTQfiVa#Fi4+wvDK&3es$AVyH3{MH>kf6-JV(G#aACGZkjd6GbdUnxkT(qGggOqe*ErY(iGXsJ4q6QL;v@6>L=-Vu*tgV+JI#X)Q*@sM^J`v|yszWs71Em{GA5*)f`Bk|>nLWVIxkK*CX~HH%Qmmde{Na5-gYt5(FS8wEsES}H`Sv}oGVv1DRMV`R}-#2E}ojU?6!M9fK~O&XaQF;gU>%56lJf+EHyRF*W6Ow`M56%|oi1}Zg;79?3vWYrp>O$5V2QIVN~O-9jTmQ>P-X*MvJG)7BUH2W)r14R`m6%93`V#da!YBe)PEsBd|#*E2@wkWJx#?e&DEl7$<i$;RREMnA_H5j64wwWfu8&XV&l(JStnZEnp(T%B@6wxJFA(fJ1QM6G+LTxP8jci)dS}knNiqRVyiyKj>#<8)cZHp$^EJ)f}vW%>1+hsCFjci)Msx=!_L2E=-O|iB%h}4>+RGVV4V`ADWD6DEV3A9Z`QiW3rV-<|GvVobjm?+xTG)1VS)f8B^#j#k?Xwg<RQ5zPLvTd43qAh|GN;c9)WSWy0(HhWdl8QErV-c)YgHTjeAsDP;NwZdEVoMZSlTnSf4Mdb;N;M>uWY$b+BQY&9)DfdblBmoQ(k!&GTAGNO3uP@qY?N%o$(b`?!6uCwnrUKEX)kqd+ZC~5(PXSf(X3em5vVmGv|D1Rv{@=bGd3wrMxdmPM%k1^QKEo0NU;{c(rj%Rv9VJ%C5nRtXxJH}QM5*=v81tMSi)?Q6&fOxG4AaqOC+VEV@%Q^1ek_eMj58I3lT-4)M_LUkkPcE6eS3p+Tv^}3^r6mi56(2hQ`$qwlPVh$WtU{VrZ!;Lnb6rKu8jkD2UpSH5S3L8etlRDVR-cnkq8Hl-c>)mc{2JW{rt8CQ5B+)@o4_3JsDiq_M0PDK!-eOfecXNuyYzqAW(FSYpZ&%O<8}'
    b'V30<T*reI3n70!tCd!mzQ#R|hbYc?~MYL-hL}g8lTQV_dDJq$w#!akN48a3oD#o#sVvS<ashXLhwHVQAErKvu(P)UI!5B8hteX|0qgpMXsM<D*32g;Mwkn}mP@$_TT7jr-D76frEgGay#-cQqiXb##$r=Mf213S)nNh4;1sR&fQLJMo$r+K0Hb`btYACeBQKYa&+A$V`V_4BflEM~KK@bMQHfW)mG)1Tlu)|PP(`eF`q9_SU4Yp)rvO<C=X$>k?AtKQMtZXvHiZQfClURdEh>TY@?8d3?*6LD;iZzQ-P-M}uWUQ7m3}|LFY)pwpjM<cGQ)tqaCLpM`qeYalQKnei7R41(6^e@+XvL#rS~iPCv8zR>qhhv=QHw=UwoQ{%WRQr9MvWOZjAka#RB4GQ%*zs+Ccz~}pwUr93leCWHW?<dY*RLjQYDDe5s0%fjbO?%Mw1|xG|5af(X48g7}RZ(2F4_4(KeGd$%&&{DpI74iVPB3Hl-M8gjz9T)Z1oD8(9e~MwyC(V^lKHVkC)749iFg(@Q295;J2>Y(mDgTllvzXrwl#ZHq;V6lo1a$lAnhp%RjcDh;$ziX%~4ElimkXvH-)g3tz;Qi7JKvI!(bVi`o5*owibNU^Dv5HTodXqZ^iSsAgQ(4|CFmH@x!c9Jnvf@(;nOx8`J(QO+AMxw!Dv8_ds4FyI`1k{<cD<+I=DYXfvVl9PC(4u9k31Z7DK}9C5l-WpyCRoOb86g<7V8)25H3VBBtXRpQG-#|~v9np4V-#a(q6DJ0F$k5SgA@^|ESW1BqhX<@mWvuhh``W;X_}fw$&etVf+8Z2BQr{An$boy%^Ef|MrM#S473oGqJ)W($jm~&RnkeCX+&bBmMkT|9hORqb6r@`Vv7;1L=t4JGim$YZF!9TcOpG4%?7LMtF?&MG{GdcG?Zf0TE)Iv?{&4p+bps*8jV<~89}$pt(exd3Rx^+GZM2)Z5qX~Gio$!TTq(0Yn#hAO515*qh48YB%K$hD>WsvGuGH{wi+x=TE?`2Noq7jMx$7xR>!RE4UI;vwJoVKMPaB*GuQdtd2RRI?{liw%Ghlc*j3pZQd>i2u}LzRr`t2E${Q)El#^0|n6-_iip;FCZlGZ&J-OlMS|)5*xstM#ozY(!cS&7a=LJ;}LfXu3^j(&^pEyU<qN`ri@>Gf_qQN8>!U&=bX1R`%=8(uE`AJfOOp{t{%EGXsnxSTuGb>|AX<|&QD`G1~s3_RmYbj#IYAl-CDvM055L!0a&8uZ&SFYDNxrH_=(eH9_g~B4Y@0`eavP9Z;*iajtqBL7`bRF908%3=W%%c?BB|}!MX=MzC*2bW%jZ;dEtZKrDTM|~rqeUAgZHcWYN?R=p3MrAArD&<6K(r$$HL+qVY*n#s1r(8_rdT$#mMJvNMH<CpZDO@zv7`n|Q)Zgd)YdHnMN3%LD^#Jal%)$}YQ<o*wJZ@cTSh3!RBIZsiL#4nHcg{t-O{mLoq?_T<dWFW8f|X<#Rru^v?Y}4W+==_Wxemuz4xBYFw)GSC8adWC2#Aqn#kVcn$jsl3S#GMh?NsarAAGSlFZc25hV<b7}!WC(Iz&3ABgp<r%h|FUAdI0JGnDL6JQfGCK{sJu93S7x9_iioy^625=Ur$bEUf4=QhWCq!A2ZOE6%@1?k*xt&gp>U^1zL)}sV@RH@~1*yYkUx}^T)=`sz7(OxB&F|+fvhqb)Ju0!2dUGC-x`{#X|A<TjODcIP0b|))(V8Sse{Io&RR!Dhj`rWy;Fjc$mj{CJjL8wer+ZnVC8AKSf{VrmbYwz)2kA3d9eZ{>c&++bsLy{y@{KA73MaveVj4CAAnu}~!DAa|cRIJ!+ltRSON+kr&cFfF1BQ|1FCEdB*Zj@xo(=BAun955ik~2^!sz6pC%N7}FQKjeJz3p?}_pa*gqKz1=sXIxeC8DT<BR`DHhCscx9r=uA%XM>AeeZhrO6;<UGAJP`iYwnuWYlJ(L!_Wg!p88;|IFFC7iCk*f!Cmc^w!()khC1ouQ$})O_?jZ'
    b'X?F(Fv?fN3(uG!3T!It{V>XZ9InUE&KUIH!&v|d&>k~|jlw~9tCM9Xws#4skVuas^8@px&5=bsNw9+bJcFU+Z<ES0`1m|`O@5_F=!pE|uhPAVtWdTL9V`jd)b=|$~(o-UkmiC7htM~f(>cf1s2U{G1BjSakhr5Du3D+2fZI&#5j_9IfN4oyFa$0XKs*IrItZ1`2EUZbDVHf88y5(ML8%j{In)!6t5mWM?SHn#JF2!xc4j&kHRw5~yx&*Z!5}?R&lnohNx{6*?=l4C{jnMqNmO3e~o?$$2G@BDF`|`6dFK4_YHucAi7gPv<v53J$V#ts|ivf|57?GcUF-Cta|9|greiaS?ZHW8i#SO_lqI$rvcOf|ygm2@Si+$;aHJwcx&bo2drjjV`WS@f;K}aG)n~nRyhj-!acS+x+1HGuTv7V*6F`Q%{FCB8s+$$-oKfZk6)R6aK%Bl7(sIa}ha_4ScP*JP1`F%4{)Hu^5Pz%0Kxvp-)(x@A-(S9cp7iZ1Fl1k6GWW93?4nBRt@tW@2$azkuB<GeVfhd-{^DxGrE0!W(uQfG1*_lzQn9e0Ql%h95O|&Jpg{ii#+|GMPyybgl54r<6uQI4PbxtHKq!8`E|6J7rtvFyGrmN41MyJ{eITiVye5L`hN5ga$Q{1EN6guwO!1Hjf;c5a1deSD?0!aTI{qp}k-u3JHugqA9BG|~ysM$!2rnF@RV+JHpMo-p<Z3f>Z=J`K9sG+Uh?cnw1wPC|`j2ob=yQxzw#uyY@ovKCcR%v!VJ9J<yDG&sFhSU&(fG^1jMt2tsSgb}dvq_U_3RM-g&i?kT=bTEv7fq>D!7Msq*0d_N+_pMZN#V}fU&wRKb-HdeQjHoGV%bI&!Q+?|nDWY+YlU6at(1vueW0UMOim=M-ItF&P32baPT{Gd)fXu$QRA(dM3;+TC~HO_%(l1@pX+tA));0-d$H53pH94iN`(*x1rh)C-S!}iG%)1f424lIHsIIs(Axev=KIy!#Fi{XS(+i4l*rV}6iT1%wajgq8M83fN-Y9f+BURQTTD!BQKHdUir1%Bm65TAXr(4U=Ui<GNfId}!YpW`W}$(FNQ_dpDWa&23;TBDB-EBeSNmMDNia<!vQt4Ok|NZ3U11qSF`>0KwnI}S)CHEl+*M@}B{j5+P(SB%Ovum>iDJm5Op!JukXe6=u3M(>yUHR=r7|Q@84YcpV26Kwb*U)81t0~8*46!Ma*DN$<!+4IG-gdIAx4BMHA+{@zt{Qe*=@?;elfaiQDQcdZgx>2EP$G6EjEI+7SXDWi$>Pl8%EgLhARvx#TiY6jj^m-Shm(QZ5l+P(<4nk>e<lQO}0suT8FI1OqFe^l*t0IM&G$x8&>75ATZHn%?xgBxocwgbp?_QvO%I+(OLHswXn^tD^{b-U1_x|WVTA!%q^m9Cb3M>w$&|y*-5mGwp3Qi*ehaKXpB~E7G)`v8nLxulxC*X+fl11DE)JWe6}}RDQjt^HD*&~gjQu5vVg`WrI}+zq}eMQGRD?6lLfUFwl%a`O|=-bmW*pNCZkcUHMiGsvA-8dn53d<h9=0yOVe(#DKx|hgBuN)l#Mc>n_H~h?z>u2)kZLCEn{m*^IPxEv#;lR_n)3N%PJ|DgvCYxw3QTVb6gB<5p7krc8;>JsLMi|WiZmxX>7q+jZL*+tfsBDv{q`&p|u5OQ(<dX*tJ;3*2btS8(NHJprc_XHlu7xn;mRE!`9nTOvPurn=3Y~s*q(d_S<wNu~<_YvlW_+L8xkCw#qhIj92e*qfrrUMX#H3v8gs|ZB!bwY@j8JWt$QxmP>703eBr*)+}W*nHFOzjZ9%#sI5yxu-RFeL6w<UB`t)i*o}!3VK!1wZIqVV6`1vhO_iHu*4is#)`MFb*5$fV3Px!P#efQfSjN<{OM0x^t(ywXs|8@JYQ!T}^lny<lap*q6}2%#YDu$X)-x%qHdZr8#I`9$)D+rEX*Hs#)MB;`s~RgB)kTWdi&ly)q=2MKQ%2iGwu++I#@h7V5@xqH+p&pCS!hce'
    b'6qd-6VwA?IkXSUzH5*7!Qdu;{7|=|h8KYAq(%E4qtZ1N;$+E?ZDVoDYv?POQj3%m@nOT*vMVYH+#3M0TOsry=O_@y9sG^uFGFZiB7`3$pF+o|Hg0|YWF+iruY_S%w+EUgEww1LdHk7raWVWMWnv$)Os}^G@*+$CEwHsE&D5k=Vn@O81B_@+r*viaP8BEH|qO)zNt+Z<xwXtj)RBakIEsd3^mf2XvY*CuFp@}k^GMiQuWLs7ZTWpc36J)m8HH%TUDym{xipxyJZI!mPB#i{Xv_{2Z)L4SaS~e}QX*INoY{o{lsVuVhX6<HWW>aFBiH)T-jbm1zwy{A{QNERHhLEwTN@cWDF>N8J+M`x!6;Z9DHlt#;8nD{7X&5Pmnw1-Es?gZkD`l+(v=+rS6}3&Fu^P>)Wn)&^TWzI`C?!oSHH<}#ZH-2#wMJz|(pF<dGHlUmNMz7il>o%lYC=kpp;=9gENLw=iLq^?8Y(rmSzyT1R1C^cDWg%WT8mpzvdv+(OEyxdp-jaBirZ{$Y+}`uQAHA%wly_`*fzE$mPNFcwXz~M(3+!L7Nbx`wH9P+YAr-YqeUocElEUbsMaGJ8ybzY7FblVq-zYc%Vfr_nt-ZW*d%J$rrL}m$|aFDmSI_0sX?ro#?~W66l*fHTL~K#Hd1I!8J4C|nL`rNp-UODR8eV`jiYR(B$F&^Dkj9)O`@9#nJZ|vqcstjY*DqbtZ6DSNotE?)EDH{Zf&uRqij}-8)|_QB!#0!W;BSBTV$l#ipDn4s%2!YCW1)CCXJ%nEn_5GM%rT*XtkoF8pSm&8rme-sVLDk>8>M1ja;qDLe)bQ!iG~6*tVvt3D`C(5rJ_!slww6u&9P@MFiE$nbWLRtl1U{GMh#cDmJELVpD0d(otI_Xxg(e6llgOGZCgXjsK;#>t@p{TN)-?7SXjVNYiGfnJA2<e{+jg!&YXb*4c{2Q!uEevu#Y(mP=x?+a<ECh^>u;tzk-Nx5zrm%3xO5Ye;MpZD=-=vi#Mq?>g5Ov7&0fIqP|3wr1;Lw@j^y1!LqnF)CKi@(#7OjB2DLt%WE{Y9fnNTE(_yv1Um@7PcmnER>cllG-(kQrO#Mz0t6{MX=?novy)C?Jo5Uft88+&ehRcf6rWl=H)etWkYOKY5nc4Qe{(ZS(|D3&Np}a_pcd7wG`7~`EfGRr3kf5P^4;1s9S55R}Er{F@IetDA_fh?XHokHY$YWw)0#sEwWYuq}yR4j_hdx5LMWD1bWfR$pWVmDchY?LzX(%c1Y!gGO2}UUGuQ)wJRxxes`P7jS>jU=INSW@pEGuO)%M)`&*i=5mIeN&}j=rjWa<|B}^k$O(QE7j8bVe8j9aFxnmKuL9wC*Ap<hc{8uK3qCsV%WrU)PW&U-{iK~3$QP$m}TM{L*#iic&m4KNMNk~Co?QS>q`TjoJ!&>g@=5lqUs7xDV+je7Aez*H;<P`4Z5vFP<W+7aB;fN*>;s@64Ip~p!yYt%dknZm_21&B|?Q>LWy~g9Vg|s5`L0rHcp|ILADK)}MVo?<`027!}*+1Ck2+d(cA2;yH_q?Y2^Q|OWK*<)PMHFbFRNH#on$q6mqL0qq61<~pnuU+r?S416I%Ah?U!Av4wmRD+XPn}w(PdPTM8+D87MLV`I-5;?b<Bve#?)YnF%=YG#ga_PnV6GBC|joN<;@V(vT9VyVoMt4>7vrev;KA1l0QE8UDtPbs7%DHg)C`B1Sr(M?^gefc{Wk})@fRnBl+&dMSAHOSlKLWf5xs>t&2q&HL<mgq}x^~*rry-tjS?2#Msuxjabd+XE#kHT&}TNEwYTPH8v<DYF1LK2DaLg)fUCES%$VHV`h+JG*;S-Sjl5nz^$20tf;NDTV)zCRAP;yrIo0nEi$rdsWC>;tro`CH6re-nx!?3iy9Kf+Lfy{VvYZQz0X7P+oKd1q{^*^!%=OlSq)=Ww5w?`sWv9UX4zK7CaP^%k^jH0Ve1N3)%?(Pvlfy6d!Z7x|196s+3$B^+spBN^QodJp|@~#bq%%tn{M-{'
    b'yRy`-*xH*I!dpeHH8nLG?fZuRU;EAWHD=QFhfxA(u_ZOX3pZxlSMj=3V)whtY+8-9T3clTOstDyg3_eUcUom=wl=wSU`dLkwz509vXoXKYZEI|DzRwQ6(_8*2-Y&?jj^$lQM8(kLdG!Fq755ui%~^JwnC_+D`eWnq{WOCB|(TpBPJ^ii>sPnb=J3*>pAY}D2*kGlVfB|+Gw_nTYs+XnGBkdtlEamNh4yEvo%VaWGO<1jlS0I=C?%}Z2R2XN-aqgr}AT;IOeQ~n$bjK850`J)+}Vrn=h8-sghBeF-fCErJ9mLG&P$xNfap3BnlGMCe);nQIi`@Efoe#n-y7_hvl6$F{GMgveOYYY!YQ{Mo?uaRA{klM%u>Jpw^2T*_AR$Dm6u;Y%^vFWfr8NL0c5DGRsMAVL_^Cu^=lMStihGW-ApyZL(IQQ*9Y*MU4@)LS}~ACbr8Zrp--)hOEu0NhPG)B*hCuA~WRV(zI5YOr=P)#4%YZHFB<P7%a+JN+4_c_j<N=>~@UlA8nnUhBXXoP-<4jR@kkYA&n;5Oi4j#!mv|iFl>urZLOA}vbA8@TVPWgP!z>l+cj$2X0&Bsrqw1jqE<$huvCWBn$cF+)~LqORAQk9pkXH4Z4#BStyL7-l-WUSiq;z1%UHIvDlKNqS{ngc4Ytx)M#&X6jT>yXDY3Ck%&NxBmaQVKD%!RJ)&jN-qS>sh&07VPFx8tYWerWDwzL%%*)5H+P--=@u3%R*whc6!Ak~e8rM4Beq=reFN^P|vZ3QNct)j7H#@aS!vaGUV{&ei6*gHwFOJr<M>8c%REYWRN+Sx2^_SonvFjm`AR#llHUYOghsHC!4tg|*#Wmd3Nn5@RFMYO4<sQTX%beL-G?#-(+QY~QE*o|s!QrR}EU{=JbOl4rLvMW}PJ9dne%SI}+Xx3$mTA<aknTl*HH7hZz2Gy%YvZm8oCc@e#uxycL%&}=vw#ru3O}5!<2?|tOP?12bEl_Q;YP6de+KpQqV`FF*RA!l*Nk+yku|<lSCM_h0mW))*Oq)w=YAHn6)+1ukwVG=hlA%LpTP3xkS*sH%5=n|Fs8bj3n~O17YeYpYCQVP?=?HAfif^|&u`NZ~=Uq0E#$TO1*XsF$G|>hj4ENpbk!DtGwJ4Re)U0D+Oq8TXmQ@PUQM=CD%QI7IHl_<})}eC+u-Qedty-<MTMEW+=lR<YTLmRp$^{yV!m}2ZO^G&Y)F~0Q1*WEvTQZ?pB_>6ZQx?AE+Q^kZvzd?Ac0HA}$EMwsC&W8T3lHO4S1lELyIPjm+cu3^s#=L?je^R?iJCTLvSiVujcYSn6Kctrs!XwJGHBL|V=WeJZ5l>O6q;zX*tC@}$tDeBQf;hRWR%irFw0V6vRKq;%S6m2m59?#G8D=qF_c+JHl}SDX{k{|5VH!!pw*HhvQlI;28fKz$VDRM%0iQ9lQJnR1jsN&79yzIVkx9lO*MpNizSqUN){5NQ&F=jl1hRtsEVT4H5zQG473cyu%x9XKrv{Nq|sQmHlm|hq(s>cT*?x?yK!k~t5!utgvE^7NTW8j?ykm(m&>Cirf4gjKQorBqPCL}@?7bT`Tu;w<TBF*VxrNBM9i3oHKN*06dJF`G+GlzN@&I!q7pWItsA37{(tAZwU*XI){z_Ko3wK2B~h73QAw2^T^T$7fBDPbDr|ytb3rgfq%=grpv-Dzwie9^YO+dFSSh824Ye>7$lAuMM#W$&Qf!&6WutYv5n9_ek+lmUTO_rqR?#*R+O1--qS=+SZK_Hn(W@IU+LDCRO+{#^6t#rap{j*tM2w~@WL2YUV%9CAYNA1!)ix!tmJ~Lvw$+-m3T#%}Bq+++RfMw&T8mgQsWqt8v9>L?qRcA=HfqdduuxECw#+RSDkQa|RjgXIsMShYl+l7^31%@BZ7X8fHf>5<6B}zS6KI<?i(_O~Xsc^2Xl-R=YGjlmGEIufYf5VxN;Fm|v4t_U8ra6HYKuV4wz0ON)NPR=HnfJQ*{IaQjkb`qWn!2muv<pZMNHciTEVt08*Lh('
    b'zs8Ggw>6V(LbFz;D9U1)vRI*5l!l<HZAQx3O@(c-td>%-sMxmA8ra)mD`AYQWwjM;ZAQVe#w%uRsMgV>*g&+KSk)$?inL_LjA^EUO=2ui&8$@wCXKE8Evs<a(rxDz&XkR^QzV_ktSc)GXll$ULZsBDkwp!t%3&=S+Lmn=yzI8osMTW1t&~x!ST#`)YHTY_Or&j78Lf?MOwn5w#dyg(3TBb9voecGQL$DHlG!C?Muj#;5okkMGEufeV@Xs*XvW4YR0finv9>BPGeB%pN+^_6n@E&H5wW7sY->?}){R#&LRiLxg-TXxD#dJhtlXIvEsRi^ED<IRv}r%zI?esu&{Z{JjjGZ_LnTS9P?piEH56Fcw9#vv)@7o~BU3^qtw#9%yJmU~Sk<c(WPgrkI&8JIF-2x8AJw+HCem$GG^nPV5QfTq&sA)vJcpjz)g(xEVeJP^oQf%$u=hKixE*G6<yqDgb+OYFD;QiKWe7>y|M&IYZtj?J=Pq^zq*~wAuj^mWxRWtI($^Uhid2&^ShbR*&4^kGZ=FoBL=|R{h|o=9!);?$Lv4z&lGxTPT1|sk+Km>fEY*QnqgFK)nx(ebNvXD`)tOsjodc6HwpV3#rmR_$TBBsOh}atxtz|Y*vQ4C_+A77hV^LIXjc7K-YAVLmS}4}WjcCOcVk~V1q}VErv~8?bP{pHS)h01UO|_X=)S8N-g(Wa1tZFe4i&WKH3fWpL#h{If2HGq^Vw!ESXxh=EY-o*aRR-F%{wu7-Wo@ZL6x&wV`*de_8%0;-wbG4aM%k2XYkn=o_ffTTVvVh`nM#I0i!}1VC_{&@X=b7*qDf11F7Db?*uxr%l$2?PEAzQui(JsnL5--;TRy{ynzqy=rrMR2wk@*~+Qmf$sVr>EQDnBos*<Rgv@w>;AM5qE@4NTveTrJytzg+(8&z1_L1SZRswF`YHqdQsm1QO|X0;l$6iORbik2lPvME5SEL#?|B1u>kib^VjGD}IIqS6?nN@~e4*rwJa0~rdW%1vmD(UFoiq)Z!Hh@ar)&b9?f5k*SS)tPPm_I7I7ZvW4CLizf2?9h1dkUxkN$pjdR0~C%;lu@><$rLop29p#8VOUd9{m!vXBBF{-jAGginIc;xYJ*s;m8i_5)f-~5EK_YlMoVo*D+<ZBENIrOZLy+@8)IWONwF+e!A+>F)T2aL+M`izi(18vL|Yn-Vu0GCWR0k`l`UwjZALXzZd_%dNVbDvQpKXINsT79L2a7aHKN*IyLP{N9iw8?YfP-lNwX_ZmK*(BX1OGq)-qN$qZ*TA5@|IwwyaPj7F%j%vc;y8<&H<?^&5I8yOl)AnYJp?MO#A)MNmR&#TwL<n^_hSQEX;@wz*lF+_t%G4I<EFq^kcGu53`0WYh7eii{K5A9J6dn4g<>yxoUk(NQ3&mSlge&J?E3e|FyX?4EmcNv#N`(rv%$u3Ff#n`$bAwj$JRstt<J5(>>&tkl(vQJR=-tZf@(RBAO9qiE1-ii2sEjRq?g+Ksk|sw|bL6pL(|TPD$~L{YwK=_a6J0Z4$!3KB$_35!Z5lGv3IOo^$R6=qt{M8+}#*sVomq?1c*)H1P(6_v29qBfvVMOzI_RtZh0#WI$O8)Io3O%))pn#r0LG|8(hCd$h(W{XzFCblbP(3@ZPxl6mXV;dI5sx7Q-sL^P&S`A1W6)~D7%C(5tR@+gnHYD35R*Frg8Y0-LVYG~`5f&x0Rx+NQX2}MoLQ80&NUc&!8)P(7O}VS4!T;y~F16!Il(scr%x2u!#-m9V(raUBH5p1ZOfj^UiqWiEi)uBoV9~atQC7y<M7B1uX#z||8&J(!HH&RyR$;7cXts?3QE1pU#@3-(K|;34C9+##EYy<u&`}VWwv9~FEsadc1+y)s27-yKZ6?%hi&9mIHH3@*Kks4dGPaf!)r^YMH3XOAa<R0d{O!wCCK?dTlxsy1f`Y7*ESZeIuk)Vvq?t+QG-q|qCJGW}l+tM|NmiEI8(65LZAFbnF{(=xT8b(yD=Qi^M$0uQDot35l+;sW'
    b'1ht5x31%qGR#I%yv9*InqP0=B(Y2`6QrJ~&k!)s}s+5+)8)_J%H5*pdSlcB=RW?+c1+_MdXts^1X3C*PYT2cRR>m!4ZDv8Jw$PS{+Kp99HEdfYGO<`z*po803T#sf)ta@S)MY6e$yzZaYiOb^RyB>GmdRw++ZJUkqb#x0I-@AXV`5s8+e<ZKOw>zi0YZ!wnvF887}n9EtZQW2Hcgt*u}f(-n^2b0TU4_)DyvyVv>PJU8%CxS#SKPmqgKG6Q)LA)Ya1kHtSPlJs-|d)n^~i1v~6P=$!uFHwo+{qXq!}`HdYmtm6}<pk}DZPgDBfe3@JvM+h(AZmeyFtQ)Vfv6|t*AGYx8nSy<U?X{=h7D^|>-W~5riQJOWVjToYgST%~qsxhXcTOw;lHqvOcVWc%-iotBP1yQz|Ei+`MY-F)vrK>X4B5h-8wA%{S3fUu8!4Sz6m9nJRs%0x;TM4pM**1p8*3v6%BsP{)Vnaz*TUJn&HpOhCR!yuWn?{RDLAKb|HpFWh(OE{zO_XGnTT>!pwiGf^r7I%Q3fWs?S|(ZovRSm0(#;ZE8%C*`tXRgV+ZM*uZH<zRV%V!2G;1_z4Q&?5Yb8+|TQHUxS&}KUDYCO>tw7pQuo}kNsEvw^wUX4v8(6Vg#@j_&sx=f#SW{rOCeoJ5mddszZ7EwNvshHxqH7J5Hl(n`gH|x6R@JptVYO^47_1e7wpKR9Xtvn37O2IvOw<ZuG*yijB(Nm~v}!8RqiQV?wX{W0S}4?3q$XM|Mlqvkqho3)i7-(z!kB@jQdNzT6bjoGWGSo`4QVk%7KoCA7&S(yO(|N@vS}&{7^YB!Vyhc#6{4(b8Z|~WV@AtjmdP!NZ7Q1+T1AB0YKpcrXslaN7RjQ-8jS*MTTOvwC94vVnzL=F!l{h5MQu@RQ)o7WY8KO0*cG)HrfXJ))SxMaZL4h5D>l`EEkjLW(M7acjkdA1Xx5RNYT2_^X4DEXMPaCt+S_Or(vsOywvlXYBU4jW*@_f4YGSr(3e;sb)Y+6a$!y9ILT$8a(N-z5Y*|W?QDlhCYGI_>!f1*cRT;HbVw-GJ8MG~plv@>6)T?NvuobY9uvTVMVW};(GDx;!O_iHvZJ9vTl}(L>w#rLtR<La?lTg`A3TD);QVOPQ%!=7YwMNx8*iES$1sJW8pwg|3D`sU{#chpNN|4hsjM<w&(xRxK4P#VW8&<_=s~V{o(Ls{QHcBKTW`$`rGinHBjZuqHsF`DI6^*FX6;ZJmqN_=57^5MJX*SrcYK&Ic+h~Zk)L6FIq|s!pQM4MgZJDh_in9YnS}jGO+flWtmXlU38rafUsHoTzRxL)_iq=hwK~!kPM#ZA6ZLC{p(n*=AmefjZNwsa14O;~mtYtQ=CACntD%!T8Z6?YVBD8I?Yg85?O&Y~zZ3VR^$l5kTX3DnIO^Fg3F{u#D)R~lJ4N7QKl*uzgB`i?QEgDLSX4uJXq?2foGbT+WY-U46j8YVYrG`dLCM=XwCK{w-hDIjIw%HAXX-Q*fCX*y!DmIeDjI3HV%*jF}gHV{Hl8vhx(N!BJM6zl!pb8<fYAi^m%OsSFD3UcvsxeVmX=2+NH8zs8Y-?gHZ9$O}QfexSHKLM&fS`;;L_}+3lNkWgY%(@7Sj?kYOGKMSnnbKkB+ST`AWRceB(TO<*-A21GL1~wz(OQrS(-Hy62>J6C`yf{OJ<;1N@ij<B_f$gq&0-5TN@>&iko5<WTI?JP?pLJ5kQd1O*BO`j2Q^b*vv>NERrlhs5XodNs5HbO=7@nMyV@NZILTUwl<=TCbCp8#weno!wd>kGi1nXVw4$>#B8N7$i*b15{wZhEfk80B1I||NF->nN@STqKoFYRHBBPg8LC+t(OX4ri)f8&ASGBTS+y{%tSHQ@C2b{aNwT(*+DmF7Efy<n7O1wZ7LA4hS&Gd=6sBz~6|)7gR9f09HrUuUh|ngYW{YUqmMEbtR7GkrY;9U9i&)u^K^TJ3qZFGOOGd_|(v2AnsMJPfGbUsil#>w}M6sybCA3krR93;U'
    b'TOgVvDG9Mjs)RO8h|!9o)kTXM+ZLIuYhtvSD>94~sMKt2VvJiBF|mwBsL+W81|Y$)tX88MBV%aPYZ}BvA!#8p6wQh&8rn*+w%GvCYK<C<BtfXQ$yQ|~V<c2n5k`$xHnFQ{i$<($RyM|?MUzy_S}bi*Voij#8)j`t&9*I~qT3Y~F{))6(MC&A5p5b)$qlNFEwv1+%}kOK*fm9>W}<?KtXSI=nl+-vu?7ql4T}|$4Wm($Nk%LQtZj=?QMDR2)fy`sZ5B48R*Kl#H4!PXt6(El7AUrjs#=Yf#=vbUvRgI_YK(0`YMB}fZDOd}sas*KGgBx@m9{HpQksaCDyXnzlN(ssZ5t7qwrs75w3{ik8)}VETSl>LQHe!p#*HRP5N2tj(qzh1O*BnKZ5E9)BPunBHZYP@BvMv3Hf2Q>j8P>TflSP8O(dx?jhMusZ3Y^{NW~EmshVmLv{tljvSPGq2#jj67PBpiu_mKvO=R0>Wg8`^s~cu*qZFpeMMktm8iPb*VyvQq){=@61r@cMY|U%|vnv%=En`JQL`Al-Yhz<<T1!=|NrIF%QK;34ZM7A#jcQF;#<Uw)+eNlDtwb9Y2FAvw8Vb}|n^?7|O;pXW!(uFCD;l&#C8E|fil$a(mMcQh6ly9qsx7oeEkKHCF_Oh()RwVWHY$q7GEu0lGX-O5l!Y>~ZAPTTXt8RvTP0|)D8&^ltgKeqlGv@VW>jrP*tXP0t+80vYHdMGP|B<{w#~AJV^bQcn*}z?*|w!-6|)Ma)WWiwn<%Dgjj9Swi8eHCM96}SXxf6U8rXwWY7`Yi6`4(0sLZU!+CtcyTS+#fWSau50+_9eV`{|$s+g^cixx=R79z43qe|M1g4mlyY)zEf*-UCQTWo67nqp%~twyYDStQ!BXts^3MWn5pDUC)bYR0T$fT)XOR9eQxRwBkhF{rGXv9W6<A+|7^WVR^LV_G$Binfexv1~@wMQKGV5gQQ|B^XH|4JL>&O*M&1#T#fg(QI2AL{^QXRWWH36cA>Ni5M!yqS)B28&=7ptQw%UH5S-5qSdITWQ-`v+h&#&#x~RvYAqC-CbXK3Xx252SlFp3BrIg3Nv#q_pf<%!(Y7r!QL(nvn-!?2H5yA<ma(=gQbnvL+5;#ks%=?JkuA2OstROU#-hcjqf~5_Cb9(@*wsaC7PLjEt&33>+JwfmmeCtxEw*J9v9_aZQL6<FDq%%sqD;|d)tZvCBGHRNn?$Cg8jBX#uvA(wTWGXVw3}HZq|r%GO(SemD8{2?+a#M<t5IxiTSl}+sx~&oMOccY(Xq5!V^SGQ8a0ZsnN=F2Z5520M%dWfMM)aWEvU5{S|ZVCkXmXsmP-PPsMQ6urpAj@Y6T-$*rQn5#x*2Ss7Xw1kc!e;OjK6JA~b3$NH(I9#ws?F(FLPQV`?_GD`M6v6Ij_Xv4c^ylE%?w+BJ=}Ce;+CteYlHnXN@*Ca8@ORw&y=NupyYF_I%{Dl&qFqMEi96BNx&wI-}>iZ!CqVG9UIwS*-K%4KY#M3%*9)}*x+7O{#kttNsoV@BDV5mZ}6QKH)#EMnFwi$qw}qGh7VC9G1w+Df968qutkLRi)|DK%0WEK#hRXi6Z_Rx3=^iZw>miK51+jTK@xij2zG(fGNnTG2&NMPS&pVlo?AHq;vtY#EhfSct~aZ5oZE8%YtAMTpqJfrgBUXi|kXVokBB5{)JyF*9u%ic=;?i%F=ZH6$>YU=4`bwlPt%YKXC-z#1%L0b-*?7Ar(qO&JXsOF<?xYRVE*MpV#P)Qn=48(^)Z+ii-Cu`?RUtfsMG#iWfXVg)2bG*nw;Fu<}&M%0@olVrhcrh`P0V@9+>XwhKN7}z4HsF1caVu->qr6neb2((btnrvE&Xss1sqS%d!$wbJ>V_4BxriHO<7A>UMO%;%(6v=@$K+r@{n53p*6E?<($q5=PhK8XP7G-F~CYmXg8%YREn$}3wtZW5Is~FU#F%e>fhLq9`Y6^r+5rV~Kg@a^KB{35gG!aQfl@w;FGf}7}nkrGUENUZAZHsLQ'
    b'ViL?|*tRvYT2#`M%w;APY|yf1m556rse;(rlEX!$p|+HnsG+h^mc(XhNla9ljVWUY+FNANtfrGhp_v&>#c8IPnTm}}*kH^<7?{B{BFLZ%QYo>FO^p^cLnN_itYS23Wun-bqX^Ln1eDfHFoQ|7ksz9;S~O4$HkqU`VlaWUn#o0^u}DN4DHO<=HkwG#sZ81?&6Kbu2*x685~T?kg0V#*V^OSYEX6RR5)x#xYb=e3(q$twi9smQiW3t;X)_U%G}2_EVA5HQjWbc8B1pxP5+$P(Au)?aDP|Oij9Cng2&9HfMw29nw5G~LAQF(vGa)7{QVh&wP+*x!MJ1&uEi%waLJUblOJd0hXsIJb1qEddi82kQNj8fXj3!jtOlmSk7Luc4r6?BBCS<09rf5ckMj0gtmRSbWZLw{#hACL9Kp?fFYY~z*mNjfdVOf>7vKvH+qSGl-$TcR*M%c2HS}hYRV@;x_v9%PnmTHVyDAh46MWos)#>G)=V_QpRw$W_MGY(f4OHE9bY}sHfu*%U<P#Vcf8f_s41en^%6m13ykYJl;ma|BUNr|mYR>5S6Hi~MbHW;%^QK;C=*rd^H!WoMhXx1&GNwhSjMH@*h)YQltEGr~MMMEOZ44RTC*sCTI$zwp96q^jgAt_0rnN(QVqZDbRB_;|OSW8BYftU(HCXpFK8krL_YBgw-QJT~W!a|WHD@{xi*s3ZZL{Y7oZHlJRF%*k1sg#YdY$2>BN^2@6&|1Za%vov)lGwDPX$&xeF-atXGHs;PnA)`~5@ec18BCF@27zeNiKL`RLQJJpSv5_up)?YVRgBs|$|bT{Mrbt1!6r;Jf=rWP7#fUdf|^n!ktvNbW@|P`*)oioj3}5AWFaL=G=#FW#v)7<v@B%P3QcBAX-JYJ!Lq2R(Q2h6X-G0yw8%sTs8A?HTLNuZ+XBi<5@CZ$U}ZB#%MfIe%M_zzp@1PtB-trMn9NZSAe5Fg%SA+{kVtKbD?x^l5@}5~2EzncWT?i-NrpsXF)^8tX32~Zwu>e$8*Ey}nW(LdVvVX`XoDh*#gUYfQp-|e4XnW0%?m)r#A#zDv_>jo(nz2z$r>0+HpLMo35ulBSh5mEp)F*JBnZiktQ%z7lVenwHi#`IW`kg{v`JJ^sI<|Hje^uu7RJ^YCRr;p8(7+;s#?WClWS@fv9)6whGk<bX41+{8cNYswvDt#qg!o@2Br;JMgp0(tW#E_7Bv!T#@3B%GSz6*YXxf+v}!8F6}C3olq700w%bv#k&URz+Z3!*DU>jyR$#W+)kR}$YBo)yTSYRq3for7Hc(dCl*Ja<v13~n*u}Oeptf69+X&b#g|bbE+EW&aHrTZmO%b(?7PMH}D{3^AjYhO<8(58^*xJ-on4*hOw#J~gnOhrVsx?JXV`8IYZ50w&D^X&!mMs{fn`q5b3q`T0VH(tJ6q<zAux*oV7TDAjQzIKR%vQ>*)w4+v1hXVHY9kiWqSRK48&NFS*=>ZFR@k9iGc2$uHMDHaqiQIzjZtiCCdRC71|o#oqe^L{NmUY9+B9OQh_EsgNt!DZXf~r88wLs_nX)#qixx3vQxe%in^vuf0-80862R6X#*MIHCd8IxjRC04TNK%qjYcq%YAkFfHKR7BYQ(i|7Adh<$^mRvh^a`~Eu(E%jiS-38)U|kkj5)U(=-s#B$G6>5?VE~wke7>+Lg0qD;Zc(8%0dnA|S@26i_5(A&rDcie;A6ZK$@?YBg=5#emw_tzy`<i$>H{V-TB6HKL<Mu}Q2}Oog&mm}@9i8qri@(WKfVY$n=^LY9iOlu@h&Vly$5RyLzXHlnOm6D(|$R*11{CPcxkNkcKAp_GQuiL^#En<24A$RNmxpaDs<YZk`QilZ|`QIle(3L4S0NsCEEq6vveW^AR6lN%IFFh;c#Er7A5Euyk$Fl-i;iBu9~vkPF-6lkcEM9MW}je?0bNtlTw(rakbEToc}p_GwW*(li}q)Limv`JAIlF0#yk|su2NgxP_(J5L=Hj`qRqK0iLOlD=U%E_pik}X0~29{D$'
    b'G?P*lDiMmQn@EUEv}GBzi5k=z%4lJdMHq-iq(a4M2`P;!LRgBj(i%0WsWC<|v8ALfGbU=I25f3<SrkxBq{gV)F^eRG5sjrPFlsTV*rOVW0Yc1Zj9{8nv}%J!r8NaILMaSJq-iruWtwe-jij_}$jT+GRLfLtjMHr<v0Fu~XwhwpSX9=HMHXREQ5r2orb;$ZTTzr^vWablQiWl*O`)|awymJnO{m&|TNa`=)=jWViE3ukNYa%c#%-w4s~Z+Jq{*?dqcSZ<tp+rf!B#btG$u;Y0T_c~2uxCz#8}a_8K$(D(o;5>wj&nFlSN{|6_XhP)J;oFsLZg+jHQ+{NSZd8MvGCBOwATFNw!lalM^J3F;h)u#+aHW%w~xeY}SoN%oYHNv12CGR9K=+(8z7Ev{nrpMX_2fL9A*CD6vJ2SkbLUO2);rX000*qg6mrsx(?PqKu)7Mxxm<kk%+fjYcX%QLPanNurIZp+?w^8ZnupMzJLp2uztxBPzhzOp>J(v65M#rZq;)k+d{h87R~dY8w%gDVWMtg2sZ3%uJ$_MTub}8Z&A^14Wd!jkIcwM#7pllSVCM#x%`h+A7AeS`1YdjZm5b+9atgWMQ=wMujAbi7gr`3{=Y-WD`XML`g!0NsThZ$csfLU|7OyAwn!jFey>7jU@$$iYb#YMTCrNV?-F!BC%+s)D|eQw8}Azm5G@`!DTTpD@1B2qSA#XX4GN~MF!N<V{8@#jg6?<qbX=2#!D%zSlNQ5Nt0qMlp2c$jU^OTDnznvG7XCxQL<xGB(f2SG)WaCn<8N%%&I|@kw!?^G|Gs@sX>`WDB6t>jADwaEr`-<SW5{ErchSYOKn+{G_gj}VxweXCbUv$psW%KR9jL_s}+qUjYSrUqgc_EH7TgFSh2Deq{iAzZDJD4qM?OkF=mpfL9|eojTJJCSlU>nGG?N-QcRMDkd_ppY_cM$N@1x(Q)+FttjaS+uv$wESwT$5q|{|K64|yDwF<UHv?*;7ZB)gP8LgQq6=Q5xDAb!{GX}M2t)oPhq}WxgB}&vWTLg_;W?<B0*xD;tsUX`%$zrz6BT!*1g%qr^jcX`VB*xO)Hl}M9Hm2D{Hj0{9T1-@^)HKOWgtdzkMJXBz6xLFZvTQ<PjT2KeNgG8Q6q!Rzl9K^srlyo7VzOw6O-+izY+|V-43tzvDw|f(t0`k>q77O#6p><$lA~HRVwqYnZ5FXiv}CF*MvF|+T4qLBXps$#7L?ktgJQ*HZ5BW&vniQFNn>njnzXF8HiKqN*lI>GSs7}BHf(`XSk#16vt(^b4NEpN63P{<TPajx*r_XJDuSa{D?zp`6K10pjae}PnX+vgVl+V(36mOON?RC$1X4zdfu&|_nli>#DYAq{YD&zlu~-(XY^E|;qatc4Mo=`EQ)ESKD=TU&RZO<UXrZj8CJPjW7_AyLq@yO8tuqNVDzU7T*vhd;Oqgp(n`WD3DVr>&2}&whGzF$vF$H3hizYEbW>kdIM#YNDRV>hG(VA@8S%id1uvoJcEhKA3X|ft7%4W?hQw9jkZ6<{@F)>L-hRmBLG;0{BmXl_aB%)De3rv(sS!k(Jz%bfLn<T+f$eO~EMJib=$+jvnDA_74Giw`3URP~_u~n&wY%5}Ive}lUD;Zc&t&%Hbu@Hz#$WqqCvr98Xt75cTD2Rh8A~wXd&9qvQ#j`S6jTM<qV3lT56xo`oR1GCq+M=nMHjRqLiX&pE+h$mjl&vPlG)mZ%*e#aDRkUp>Y?jitDX^PGEs3=&TWltUG^Ay0%3)hFwpL~=w574ADT`Yan?jYc6JskIL{ixTm})jC&5LL$vue#OZH=l-sw@>U)v;!wYb#}Km}+BUn;MEjwzA4$wX~6{EtzK1Wm{A>l-V0p*=&I$VO3i)td<jOqM4IQtkSHAHd8iBGRP}v(YD1!RizNNHI&Uv*sP!yR5sPIVhvjo*(_EvO-oFqqY<oBTEuEAVyhO#7Dm;DtjgI{s4|LXY6Vj>QMT0E6`G7F%%+QEO`4llMA=ws+bbAaHY;senL@By'
    b'rr4%pfT61>D9u<EvTHQ9rpAa<ZA?owX3c4`Ohrwyu(h-s6>OS{*)>LsGSo?|m6Jx>8pQ>qHfe0Fv1=79tjPsnmQZY=Mp25&V=F8LSlYHq)Xj?4OJiY8wkC!tvYBbL7QzgglGe?Z(>B=ENwpeFRKlXkWVXeNZ5B4zjcgh%v7=i>SjuR%87ysx)|P7)jIt9Jh}foW6k5|Q8Zed%Qc)U>1r<g`Ew(C)MH&kwGhv%iRThn8(PXi<iYhgYShN+W(HbbWEu%=&MX_2a*2c7^)oCbd6xd5Dm{7{wY(+&`lPzhMvo?znRHa)Hw1icYS~an;YE4nLLeovODQs;_CT+HjX_bvdjcU<jDA}ECXK2-!saj^LO=~r+wrrHbwhJ*+O{p}M6KRcTEYitQv_+KKS)wvXQ#G++P2K0RShFcLi7lwMHnFluiBW3HHnFzZrpql!3q~~=S&D4cw#`keGMS`otWYVN1*o>kt3|d-#?(yFYMG`eB~v8Pl*v%aG+5DXMNG+vOIafuQ8X&hYbMmpYii7`va4*S$uU5!fi{zCXwxlGSvEG*Y9SC>##1#au(h^CHA$_eV%XbkQL(gXR&84aOJZAXSXNeL1XRL}O;xDHY}suLN><7&)rP``M76QDMAJ2zWh)G-X|~%KNvWBsEhM#}TCs?=W|6TBs>a%i#@j|UV5}*dD^|6$HEg2<q@!)3v}<CG1s1CmYZX))EozO7S{7<hXt1osGf3H6Ft#?)qN7?$qSlRQj8tgbMQGU3ZAQ_tWdU1d3Tno()RLHzXwg=SV>Atv)hyUn+N)+z+bN37RtnmqXeMT2XoZ5RlNPbHMzxJmN(GF~plWK&mQfPa7Pi#Q8jY4CCfYS(qPC35YZjQZY^+g=HD<*!ilbPunPSPdjLR|t(-c)J7*MRmHlYf}(=w84C5@S=i)&>o7^YCB+fk?!GixHsY?_NDvaOY9TNqNbTN6gLG}dhx%9PnzlEx{kZ6>TS7Q)RoMyn=(*)=7hW=T-WYetEpwlcKU6`0#*&7>MlSk;-RtZ1UKq|6p%WUQJqTQ7CfQL#p#+Kr=HHa3kBN^K=pHK@gGD`K@aR+2_)6@s%hHYgRdDTY?rsj;%EwvDL^G;0;Gt)|s2iJNIHfVPs^O4_lFwHpzQtz_B?ii}v%S}HXb(XAU%tZZ5;(L*Gw7TPm4V^}FQsKlDtlv;`_QM8Sy#FA`Q608emHpCRljjWnwV%j!V(#10<)GKUAY@=e)YNKg2v0~WP#i*kOlSCHDW{9lCK$e8X2DDWc)@7)zrCRRU))kt_8j=>o8E6#SVkX-nW+{S68)-JRw4|G8%UeOJH7sV)K${y;wPR3Kq^*jLMxfXvh}lh~Y=*=&rcJV~t7$cCOJPE!YGSrfZ9;^$P^Q$_P^@awZDV1ZYBfnzS}HcwYQ+Rts*yFLQ5w-|HL*dhkhD>%$q`kgss<)QTSn6@OBPdT6`ELD3WCXvP;HrQM&_<+*eh!plUa(9WZO$1O-PuN7SUS<WkPK;R%0aDsc5z~DmKQfYelsZA}rY<O4*vI)k;XsLTs{=ZAk?-G(^%gw$e?Sl*-JlDU57wjiR>L+A9?lTWHaXQLV9C6%~z*V`!*K*pnqjii;INQL$BtmZI1(C5DNFh-zpoTS2zUQH_$UY-?&T$O9s67}iYFSSli|GixJcwOX_Svt@0y0*zE?ilStjOlFf<)fB;HSjxt&v8kylVQUts+Qn@Jwk<`hZIshSMYd9vN--=cv296hl(s~ZWXYz4YLwd=Hd(C|XspJYQffBIX)%*pO{mOGl4@qu1sP3>Y^=)4Qkxb`Yh={Q)}vUdiKA-8Z5D{NqhK^^Nk)JzQ%x0YsbaRtwHCw`iqUE|)TYH~+R3)qO4*t%V^El=)Fw(SSkXqCO-2;kNHs95R@)j>gJPv^HiKl@ZB>~@C^n{MR@qn;jKZmyR>r2vFi>c=8!IJiAlRECZ4qm0TH8V<l^GUgk)aV8F#(c<q{NJ(n8?|wvq2QoYZbDk4TQoaOrsi#DWXtp6&a#LRBX+YTSd09'
    b'TB0_#0~KW}7SU{MnhmsQwy{RmjiRxvmZ;lfR>`!KNJXgDvRfNwV$@Nrn-!|sjgs3?QHsSFlR{x*BN(K%Hpvl8D9CEY*xLq(HZ(;=BpXE*qNq%vMxzKtGOS2h2uYO~sg)Lt8&zVeF_BT2$~Ba>Nvch28xc`$B#4xnrezdjl8mU@TNY|*v1v98kTr>IMzCthq)OH;X3aLKv6M}bZ78TKVwp{f4XsdXTV|%p6m6?ZYA{n8n{AmzS}PlDA!|jeBt`FCRp!*2Slb&CO|xOL+cj*EZ9%AQTNbdQqEMA2QwV~#)~aQolvxvEW?5Ti&9-d@Wj2bXXwa0UthCLvMUAa9VJllE(9NQ?jV6h)637@dRYNVcCM^pP$W)Bhg>96qD>Alhre!wD%FQOq8BA7CSz{{-GDh1_C8Wl!nMpBPw$x<|t*Zq@1+lVLO{k+uR@7~vs|?!N8f~DKWg^pLB}`UHXxT$nLNZBhsiv)wV<N`3)TT_fn#*Zy*i15;3bSamm5nWyGRc}&MTJV5Z8L2av~5N;no((zFt%Z=n%c%nq@zl0Mz)$v(M4lh37cT1mdiy^tU(OYZ4`#t4Wnv_i!`%Zl59gvQlwU5wx%+hRi<b|O{UQ@wkfFEW-CQfAsEbxijz@Aq_S3KQ&C1)B4S%bssd?27L91yRz;0Wwq`XLgv!a0G{!Jy%TcQ|l|>ec3Thf97L07uK(l4B7Bop1!$TrUW{WJ<qQgYi(UciOVUi{UDAe0xs2L`rW=$H>B1MW4En5{5YfVVDHZ<0(+fZc&3RRVDwp3d&DnbehA!!EChQyVPt20w(lWI1Wp|dSh45q@Q$g^y$F<V(?HApq4HEUUjizd{YOxk9Usy4P84Mk&XL8Y2&HEL-JCepM}6^h#-ZK%~`N=$|*#Mp$4%92$Y#>U%GnIa5I5>`zVn{3Ny(pZEn(_qG$La3QkiKe22ut}+HlGTMVwTm{vtr4=LM%cEMlQKr4(`_o)D+OjK%UfWk+Y?qs(o(RiT4vE{OJvyE#<CQcW{pP7wKG%|Ya3fK+bKlTZHq;uSw$pDShB5~C5=szHZ8QIZH=U~RE*V>gEcKdhLqVBS*X^UY@w9dBuh!M!&s<TO<2?xDhZJ#TN5P~V8#^{jhSXriAFXmG|@$gK_XEIw6-m*LaA#J8Z5IJq#2Z2YH4K5qAM9m8wHCsD;p^=+L~5rQL>v9&8&#fi&R?-lCu`cvesCWV_O?krD-)YOtzviGO{*I%8D&BOtqF&i8NXoYD{Qo)?*qew8^TOq@>FMSv9e>6=|@OSk;MQiCYx2NsTntkrri)r9v%DV#d=8DT<;kwu@#|Mwtw?D9VkfrixLil8q`vp=q|psM<={qhgIzB511?#w8PNlEsW^X2#hz+BKPIuu{aSwKFJE(WIhU)-`5oW=Pi1rHf-!X+<oMG}AV*R9QB)M%p&C3auKf$dk1x+N8Cu3nDhQ-8QSXR4tk<BUG`hVG|luwkX9ER>sk?Vhs@~wNY&vD5TM~tZLG2WM(Z$&9qe6jZCbDrkW`Y7EPqlv=od{N|M_%&~B--LTxO{lw%U6!Koy(3llKY8MbPgnX!tMOBka_%^60vCRU;=OAMKsV+hP<l#vF>W;Rm{v?dc61~fG`186kbN+_hWGQ}3gFlMxt+i0rD(^@u}nOP>5!clD#F{-0VYZ@kIHcC|`8*HT3QMOVnNFhK`MoN$~YZYZPWY$VHELb8!fW&AtR7HbWwu%HoQk6Dp!D*PSWG!s8tqM~TN-VUR(rQhE7MP}@fnsKc%*mlCi%Cr-351F@1V|YuB8f6kLS%_3#gZs9TE(nVN<uL$8&R}qsWp)?sb-CXR!cKh#@gDb#%c_-DOj2<qL^gb(XFVhu}0Nx6^)A;L9({e!mUUewi=68%Gt20Yb4m%t&%2&tYM1HB3K$m#w!_HHpL7PD@#i?TNyPoMy<5jMA;VFQ)<<-DYus0pwmpsQzb28C7OzBYGO%9DA+Bwi&dhw3|nSssAR3SQraz`ZB?|UnT590$*_u*G?vqCOcd3HHcf4{'
    b'Z5GCoOeLFEWj2;&B-$ZMEGE&CvoOt2$cWO78d0{2%V7ng(pF0(vT7zWrYjX?Ad-f(L8&rXOG#{M4K&pz)WlL|7N%$>6g4u_MYa{0SS*H7tOFvMlWI#<vn@3Qn8}GG(L#$_t2K)xY|6oF45p^VmSq`CS{h0ft8FG?sHoJM#x<>tYO*Y5)-yK5vTRtinIzdZ#aOI^8%auOEZLi7HmJ6Spwm`0C5;A<jIorkh{=#+R5BTpY>}k0hSZXfh_g|fQK^`wDYZ;OS!APSl(n-gRidPuD3uMM%u8faOA#YcC_=_;GGQ?_Wg9bV6q+Q&p@@_qwq}Wfkz&lzN=$}@f>MSVn53dKmTb_n6{1T-5wU|aMk7f~mMqe31{z{1HcJVLY!w)>rA=v+nh29=Fo}YqO^P%Wq*&5SwlWf6$wnqqWhOA9R5DU96D-zdY;01LvYKjUNrPr;3l=F2vQb7hg@U228*H0vVz#A~jN5BOn>7Ke8d{jvrA7eN773AQO}0u@jf6=>Gfaa-iw!K387+luD-Bdyrpl91ltqh8B~xK+n^bEX5w;C&8)()nWif*qO`)2Mm_}hFHmHrGQMOWur70+~$}Of<ijc<H4YtO%il$g;Q37R|wvAHLOJ>ccDI-Hkwk;{Lwku+iEfZLZ#>g!u)ud2X1Z@D?WNk(bw=L4sHA!eRnu;t{O$638jF!}GsMV1%7B-Ed+geRV37XPqtrm+xC2A`rir8gln=@6JH7S{+Em5USv9Yw-TQW7E+L>!&v};sRi$S&xsV174t20d2v|=quw%D~AgIO#aCbVrvsM^LeLrMsll4DB=W>U7wHcMujv8}Nd)-+Zv8%0GEWXno`OJ-@cn{6SPO@(GC&9O{vBWW2$Fjh9Lwrr+tO-X2`LNNl0G;2($4Xqlrjf`w;R2q$<$tKB-q}8;_*wjSRZ3UvyMX5|yWhrJ+tVEHrRf831+a}oAH3_k5DvMH48Ii3vt(LU4k%MB|DA*fHtzwyk+gNPaty;3kQkfA&wT#PITWr;arWLTJ*&{U-w$*J!M%dQcO>Lq=qSZ>-wQ4e0peSWF*|J94R7JL<YKYrYH8M&=BQ*iG*=E%Ql@X#S*38oqpw*)kRTPv)u_G-7RAU&7R@lOr(X|>aS}m$J)kU<Hjf`!u8dGCpnPl2YG;L^#(Q1m+XtvR|5Q@c0GBnw$P@0iY#F!Z=C80(&V!?|-Mx$*Q)+(f8Y*iMFD9EcuuvoP#DM;I5(#5FTMU0BZnWILsD9RErrX{9~lO`<GRFzS%l_8BK5>;)e%E3Z|D*?3{s>Y4A7}R3gBU&_T6^mj_R@l~xv}<E+h}zMjsJ6za)*&HGD`hrX8(IvZtXmswYQYT@8fi5|GccfytX9crsy5oT6BAgaO{I!5g>9xwD8nrlv0$~bZD_Vilx#@NSSW0zYAm&^tSptOq)6GTGO)C1W@!zmDYVvYLlvUa2*$Re(qmPjHY%;CTU8ac2GMOsjf@(!T8*O`lU6OXYeth>V$^DlVz#42v9xPq)}v}I0ji443ffJI%E?<2*sX?Yjfm9+YZ}pwtZFJ&!fO_@ZHs8O2Exr_R2HJqv>|FXwk@I=tX813Ge)B&Qc-0pEk<cZ)+#L<V%WuOTUfS@vTa0GWwwgg+eK<MSdC*=#f)oNm6=SfiZ-ki1fe#vTBAj1(<@P|ZHm~VWoFbeu*()JTWHqCs7qs7qirUO8%DM^OKla45*pE4K&E20(lJ3sQL?3_qDxl7ieW=YQAUcima(lQW?Cu`vS|$l*qNxd#<MYMDyC~prpVD4*rQQYYe6*C8(76ys!J4O6p2Q(YBWWSl&GT<O|n`-qZ?@}Ge)SaYe`~^L~Ti^3W}1fY*8ARR8fe<vQSY)MNv%Fkik?I(XqCOu|-A-O|i8$fmSt{C2fS(CZ<@ZsifJXQed{MT9{UBrpBr(W+kxIO_^&lj1<PznvGbiD9FaijYh<SY7L;$L7FVeq^1$EMKX+PDnlS(q>?i+CdCqB3Nj&?j6lj$5=9FO5vFD{1e8s*TGG-{S{BCAQx&Av'
    b'#YWm;v8!m>EeKOhttQqrZ3@X5LYorXYTGH26C*`NutaQ$VkE6tu$yFxjkFsT8ns1YHrmFm7}{Yl&9e<P8Y?20$+S?Ki5RTRppuO+V3=geFv()dO)4P4B}rJ;VWQa4TL#6nSq-rol?hfNs>ZbzsMy(>w#Aa8CN)xvZ3swH3c(^I+A5~WBWf#QR<md**`x|>O{i+EnMTyvs7p&>X^A#gRw!yUqfxO%jB1N&EvZehN^L1(jI2_!unTP^TNXB=i*2Hc&~1XWr52RiMTm<+TE^8C6%nzq5@@Kkjj>ZPsDz-^G&Mo3f{iA|w56;`QAUefBtcP%sM{7SY*^75HlnDl7}Ra3t3|dfYh=_}G^Qq6qQ=%JO{`J2qSYEIHIr)^s4GUr5MnCBEdjAfsI-;}ji`#ntZ1q>HpxkAMT~51Y;9v2!BIxhwkt*^CZr_Rh}&&5RT{BDM%FcowG?esYce*XjS-oQZCbQ78mWz>Gge}=ZK<_d4NTcsRx-9~3Ifzt#?h@*Mo|FMHd#%GhDNC^l+j|XV`fVgQfS&Bv4qyvVyv@5iiI*OAfk;Hv|47iHVj2YMXZTZwlsrOS~5{kW*SQ~WTY_0nzoj0CT3+6u(W6k79vSBSdEC1NNJ52nFJB2U<{^Wz-&y_WZJQ-N|{SV6od&AOcN;u4NQhep%QHosM(~JnUc|JAf($yv9`7=S}kpWT4ajJt4Xv~VyN3`DGLm?F;tnd&9qp_Evd6)ZAGyP%+;}3nzmL+Ov>1%#9GXyENf!e)v>Lz!Ki8q!6P*orrNSqMzqUDY@o|yDw7qc+f3NeZAD{j%UU+3#T3Od)?rj^)Ml-=WhlvPtks&f*pMqL2^F@jvRR5zvr&}WDYH?rl57&n&4#fprq;^L8%kSIY+DqDR?1~&)Ml-kv8A!GTP>=KXly3RO`6IY!9}BOQL52xsHoFK+9P4D6KXb%s@PGmR!eBDC5@?@8)}rs)Xk_dL6xbt(yfYYtX5?)rLfwzBGkre*jZ*Yuxd3kH8G}YO<0Y#v2AF!ji@6lSzuB^WR-2UrqtU}Rw~7@GTRo$)r!oGmc?yVY)Wki*$Gx{Ov=R>sF2h)tk_AmR&A_W3d+i?n@NjnS(L(ti)%%;s6<7o+F4DAC7`U-CA3vWu^Oz*TVq-%wUb(!Qc0yOTP(tC*^RSQ+O`okrL_}SErqf+OJz2a*+sKtX0|PZSt_$Nrfka<QYh7$Oj8QRmfK5e!dTUm6jHV;ZIl|bTSaWGSlLF#Wh-Q+%&nNMX_ISZ5-E(V+S)CZY-U2(wkd5;*|E0KGa98$LQ<M+ZDN9=Y^g#UOAAO@ZINl4H5&;UN}4TDtwEFutQNImTVUA|+BTG}g4o(t#VaZ$Vpz5|qehA~sH|!+R7I$!pv0SILai2oN{}>cn_{sAY*xjJ#>uv5t%|5DmZ?p)W|a`ptX4#t+fA0FO_m~|t8E%BGSOQmu~;hx#>7>$QLU_NCbc$fC~Hwz*wry5hPINnhC;QrR>H`&w$#}pQ)yFEQzlB3q+pPZ1!<)+#?>gunX+j`ro#%$WXhB*kyI*WnYKvNH5oyrwj!Au6`3%sC2CnD%1Fl2%9g~VF{y1VT1`wwS({@T4P-@8WJrreku=SU+O@T4t)SRcCT%2G#*9qFng~=?q}q!V%4J$BOn}uJMYX0IZHrjiqEsX`RAMnz7)@f@GHQyEFltuOVxnXv8ryBPGh11kRftL~ZD6rj*(j+tq$-OxVipNaQIut3vrUbw8q|=m*()?nhGw&3q$@D1XxTQT*w!^+wHpZ9l(sFQwALePY^-c-t&%dDwP-|%V%8MfD`K-{21{m>R?SToBw|GyWdvI*TB1#@8ZkwZkd{`ArV3>YRx32N)Y96vGMjB!R?@`=tQ2iqGL+I*#70Xt%M@j;pr$ElEX`=KG@@2bmTi$XL`!M|MU2rR$x&??Gg>IBEuvFtWNlKAwoMqvyP7hIp*6H7+KOnlH6a^jt+A~(*e$eHz*^dAV@Pe2R$?t>BStb?O{Q&2B+)d%Xj&6A8rp<}wNwbHkx<2&'
    b'$d;NZnNw11*@;M~Qo|xPl%{JK)M&O*Es82DQBs;_*vX{Lp|xXeV$}$mF;*;F8$@hvV%W8dVvNIOmKalIwQXcu8dy^yGNg%2wkBmF#)&a%X4um;W*Rm&l$r{aMMl~&r%!s|7rVUGbSY&u6eXfk$|F&XNwE}?TO~#frJ5=tG?19BqQw<pu~^#1w3>~mwV6Ri(Gg-Pfvjza#-cS8Aw@H6ZArE$(W54<h={h@WuU0rMPq3-jg5_~X)UZ!WVJIED^$&^G8oZY7Hvc(6IB>0X;DOxqgw_nKuLzw*v25in$sI?OoK)xX0fzZh|!xAp%A6AqOi=GBWf+FEu@O2O+?C>6Kze5GNWcm5p5`@ip7ITK$Mh4vSyhqNm!KBR>h)BnVB%brIr|^$)RBxB$8=j!dRj;jiYQ9qiR8fXo^r3H8Pt`v8dKEBSwve+DL@dC6wBMF|D>nnlQ;lHni1IRw&vbnN*`0BxKe$$(C$Ew3RGaNhAbP38*7RsMeGzt&>_N3R-MiGfM`^OJ*jt%Gj}5#jK+?#TL=Ev20rrt7%(C#$;_pmRl`|utbHWC9z6u(2~)FH4&s_WTpgJH3XGJL}Z`_Sj>$ow#M2GwwTSOW)`Y6#THQ&2Fn{|8Wd)2VyMNWK@!Uw8HEv+w4(-Dn-W_#!dlfcMKOlP#>BLnLM^bGsIf&vZ8EWqwKHg~ps}VwXtG$=He|7uqiu@YNo-?LGL<5-C{sxa%#urKO9irI#K|>+wpL1EXhRK+ERm%M#jRK>n^94TNvkO_6D*@k5<<wO8BwH-s6^E=hL&cHEX-3_O-9LU7SS50)}tDP+9;_K46?M%nP{j&w2Es<w3^tVSY;+gNg$as8ria`n$TrL$!VdasTrotiwM%in<Yu1u^}2VX(^T{lQRnx(+O%M)~05PlnY2mSuB{vt+N=?%xq<_n+dgPwG2{?H6|t^Xr$Q2*v+bGkkU0`qej~psU$SWs!M3aNk+A+3TkDMno&$ylGTP3woo+51rf4njk042Vxc1{G}=<k!6hh~Y*^Z65~7ebtq>^`Gia#Tts;!XSgRWwV^NlottgQZwK9z@h@y;ZQ*0ALQYvhvDzZ(rgxhNxqeeDOXo)LE4XqMPjDpK(%rskMwk;b*86#$-kk-gr(X3N6NfENiHjNr92F%fkES0siNU>;Hl+v+e#i}T%(QOjZQwaqcHnMGMHZyFs8jEaWXtj!jWkn{bwvnQiYSBi;v~5_Xk&QLB+cgZJ%O*k;Hkyqa6;Wu~l#63#Xrjepu*?>XX$r-nHesZhGe)f?V^kYTnq_Q(sEDjsl+hK9qhhrh16vzW8cH-&Sq-sPHjRlbnL&#wwlvbB+Qwp%V%sc~R%(keh|)_6WU-RbjLDh+l)+JoHl)U^&8%Amv0@aE#WYN^NNiAPmd1@l$fU&)VVR*R3lf?dEk&garlQ4SpwY3cnvE7)MV84St46~qD_Uu>rc}cvq*GB;(6dZpi)k$uiqM!%W>93bMxu?RhL$K%CW2U5DQSxvGBl=<k%}d;sKBFZP^xQN6fA-hQn1vln?{UETSlZ!Ruu%An^0=WD=|g1k&TgTB!fVt%u-1pDpPHkvRM+^VVZ>%7zvb7poE|`gw$#lX45Kdnl_sgF>JKis$|ryD7KNTn=3Y>RuPk98ygmE+LXe~Vxl6M7R)ke10rn1l$tYXX27FqL5ea$5MxECv{7bCOv^R0%2LUz2_jQuVTg=Ou{14OlFeF?Br66@qRR;oV+N)cL5z)r#iL^a5~8w(jHsxhO){EkHkqV@5Xws-qDnIaq_SYqv4S!yRFfsIcP1tkM$#56BL$ge+LkP%6jf~`+A>+PS+-(~63i0AMApdIQyPu4EP+5)(xq0(MYRH~wX#~RYe@#7wpNgkY^{Yg87*5ynYJWV4YsVdg|bDq7Mo&FT5TxV8)a=vOtxDFTNIRJs}+*lXskxn5n5v{GDS*aQ)t>PWW?BP%2K4-Ha0V6)GU)}n`uh1wu@~Rj3~)ADTy$wwQ3tHR>ig|5{-;%MAeHH*(}*?N=-J>%W9J$'
    b'pk*^rv}|o#WZNaQi48`yX4KlI%NDk!lx<4bD%evBEY&ks*p@7`TFq=3tut&$(P5M&BPzDk3eB=66^&SGqf--QvQn#N)v>mrtzoqpOcH9?qZ?Gy6J!cWX0n)S8Cw#})s$0dT16PJu@y9vDKN5B*x6><qfo@GZMIQ+wr3!$iquhMO)ZKfVxw1=Y)wf_s3j^Q$x@N379_-tSTd_t*2#vNO`6+jBqLhJts%0qCb1@^ElVRwD6O%orZT|L*<wu1Ho{wCBE^ywvnyh04YG`>V^x@#)|v*AsMc0uW<pX^LP;{nMoL9m)U+Y7whV1!V_K-wDzi#$R?s#JS(Y1CwiZg86^hM9w8^&AQH5C+Yg-z&ktG>ORY6)bDW#JwB1w(4Eod!**jCj|vl}##DU4M{jWw(pG>ag$CfLf-NYvUk+Z5SG)q!IxYS^PoG`2~oQmoa2DAvu5lFgKwL19eN*|AJgrq#6#h_(}0Cd!PN5wNVyWn{?O(3**6W|Wd<Ws;LI4W+dhO&e@wT7=SA)J?4{O4v0SV?}FOl~ZEIq_vYq+ACT>q^VmiM1;agM%u6zw37%Hn_5auiI7YaYaxxMl*-b^wnAnpRby?n0~<>ws*N@g3nUW~HZr!%6k%I3jMa@Tv00kUNl~L#kqc=yWi6JYY->reR!s%7H73cdRUvAMD-npRGi_>C+iEh<XtahFwrLw;s+&_KhSWA?VY6Ejwk0+eu%^nYTPbTLZEc}ZnNX1#r5UA&i&dJMw%S+}Y9+ARg|b;%tumWy3uc*SiKw<15kQ*EqPCLTM6B9cGAz)Nn@c3hV_Pd|t*B<(VvP$L*3~V8ZK%wsZJ^RwrEF_!V_BNUme~e1qiQP^CXGhW8d^Y+LW?O)R<^a8EsGgz3nGoRP+27y)I}<4i(y$%n$TMi%4<QWZAGe0npzsh+C`g4k|bqJ+i0>@!M58KjF!qt4Qj^P(z1<dsBF=pY_lS^OK7%2W-C;iEJ3twCdH|n4P?zm(QQ@|$kAll(=il9W|^BBHDb1ks>an~)o8Jx4QUM1Qij<o83x-%#j<L%NFsr?8MSD(#AviDRfP*{Eoqcx4J5MIEM9A-)KZxm+6>txq|J$nBUDJDY?W3P8dB7>)|O@@B{UGkhJ{pVY+`CEHK7J6Nmf%cGi=Sa)rFO@1g0gGFqDRA6KN|2wMA_PilvsK$wq2p4NQSnHDR!=GHlpru&h{9H8!P|$&xEn1!ifcTTro7*t9h^5mgDWtr=><t(K<SR%QjJqh)MKsKSQLMH4K9RbyyFRF;}*EKwC~YR0u0tj02gMv|;qHKR;5VHO)$wksr>p(;vknkL%TY8HaiNXpqQr3sO+gxW}`+ABp`(`1WGl*4K&Mq?CfNo<QMHcSRaR+>|0(o;s6Ov?%kZ8J>CRIy@(vqX}JsKR88NZT<+sWdSrlSyqclPs7D$!ca=R?()QgF&_=+f61ajM5P*h^8%;+9*p&W^Ij)nrNYv)LLknqA@0mSka_qvq+4Ru-c@JYHf_HTScsznQ9qPv5OI?#A+F6wlfWyu_~-$qRDJB#hPldqAY4^G`1#cl-R_C)HR~58d8mEp;<#DVxqG$B`qS9jf|D5g0?7(MWQjHlG6rOD>BB|NY>LTGFD7lG?Z+GWV2?7D<!FtGQ^>lO;(l(TG<<9qKw5GHkE@#wVIk+A&OLl!pX6*k)^3khN~8hV_Qum(k#PSEtXBAOxZ>ytkIE?B$G^Rj7gG|i49tqYTIU^rdZUPrqfL=vY^#85t7kuthUn4Su9p;wYJd_G9|UPqiBgX)E2b1h_yA1EJ?MiYB4cknOI`6O@*r%ro}TdTWG8+YKb(6O|sdVvo^HL6}BX1O}0s`M$+0_L`7p@!L}1cODh^mrp;qbN=UVk$qbO$WYo<<Lt92xvKm`OsH|kw8A7p3HrZAqWtz4~HD=lgO(if^DPoP9WK&W=!bKG}#>j~*wUb&!WlKiJlF?B_Sq&R)C7C9%nI>&YD<o=ASYv4$ENoV^n4v^QYc{oP>ulIL64+}+8J0@eWi+-`3rrN-'
    b'Qz+ENVzW~zO^U)HMpmOMD`JXGv}h?S8rZaLR*hE1(X3k)SlbpV){3!X6-A?1+KgH?6jqyKVJm8F2FB8@klLuUR7F}g(rXsmY-?I=p|nQE#j;k>7RJ(x8aCA!+ABu3)KObwYE;%LHl?zyhRLxjX*P;m5}PPCDQ!tnwiU1xHDOy7w#5ypEmYeIz-k7jDXRr+GPcatlxnE5tQl-*Ov;TK8c2){A~ckx5|*P_*$NXx#48g~nW^QjWVMPlh#F0>#*t+iktHTjDOnVhkZ8q8Xsm3SsM{M!SlCJev8xpYizSHKlW3@oW^7o|tXfM}NZ8a?qiELH(Q3xDv?a3GZL+4oY?iUDHrk5Wl29b0S}?7%Wol|MLeZ2;nTa;4D@L)XHI!{+qXlT8N;M{<P(iFw8etf=D9KSq*_I<>#@RM1O{tM$i$$=FG{8toO$2H|p&$u13ZV@w$_TP)5@^;kS|)4~Q6z}QHZX*WP>GodQM6=CYDpE6X2e!(L6U@#MJ9;GtVX2M7>x`TlQg3#qY1Fq(Gj$g%|Wb;m6o(rZDQIqQCg#0VytUcBW+`5YBe?$iZQ6BQ#BIW(Wu%AlA_F`RBes5jkeKNqDqXL6-A>#C_q+?My+U>qhd5-lG&-73XO{}N|swzHa4gtHH^b-g^CSPZHlN!(o(io+Llu>TQaj+1q}k)l-X*HT7eeLO|+QGYX-IrNv&f=n20o*iYXN{V?mjXnWTgX6ssf@ZL>zDqcO8=mKc^TM$tn}mMYRUtferaTViWX0c}{e(H09V6&jGE31(82wl=cUQKgBS3u=nAm5SK1YJ*8Ogw0~8+BVdc8LYt!+EPs>B^i~mN(MGk#AYip(#TR`C8li)WhBL@(P*}U8&I-ZQjF4Vve~v2Hc2YjBFe3jt7NK6%!MyBB73S)J;;Z;MRpREw2NdaY)VyaR8we!WQNF*ZBiyw1sN=Ym6HOMuqi+IyOJrwgojH3HFy'
)
    data=bz2.decompress(base64.b85decode(encoded))
    require(len(data)==1618563 and max(data)<=1)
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
    b'LRx4!F+o`-Q(3~`Q%L~1f7$?i000Jm-~b9>ls{$iyin=_sa{$VJ7K;G=l}qa6cs_1nfEJizE!h#2g4u$ue!$|0000000-MUAatP>2|c%a4t8%~!jGT<=rjN-hr8T))7tI#*SqX}1itk1yt;G^&w=-=wzg@#+0LAYZ<<|WCcAUJ_ucdBS(duZ-*$HO*PlW2?|jNE)_a}S*d<cFd!KMECwYY=`@5~&X>r?*_s72X!VttYl{8kgps%^QQ1;WdLWV^4?(c!__|%UfsY<A6l>mAS`u53v*eE*L-0a-jJnA~^kXHKX!rL9gIMTj*-1KPl=#r1N4H_QCpj8`ydJgqM6o{x9eR96FRE0jb)>6ws1t_C^#|VmFXWYdX*^+?ofD!;EI`(g`TO2xr*7hj7abwfjm3K!~>2`bCXK-HuZ-;jeyYG9tdeI3$O`?*ZFqJ%jQc8nBkVGVsqd+9}Nl1+*sK6meK$27#Bq0JxB?iz4NB<!qFZ2)82}U4=AB#WZ{93BU<Uh-Hpkzt^OD+mBhhO3u>9SopKh3$KaXa2Q9X%W>-AvwEJe=CXNbBy!)e7#4?;g8Thz{>Nxahn>0VQn+uo)xZ_W^{AFcBCr5*TR&99$s^A|etYi+VXO6PboQ97kAA!!Y4gG&VlP8q<;xePkV4lc?kzxn%WdlSKL1tu4GtOtM9^skI$DrY+Ehgd+&opV;<_viL1bW)LDL2#sbn_Jly%tWpq!(7xoKa;7jJBN*BW!=o|dQKBc==%P1K<79go744Sg2=CqParl<-N=3*r1CfkwjZu{~)=tE%F;s`7+Y0E(>3cPlXND^HGk)OB&$0!CTR2zJ6!hZ?Y*D7dl!K6;Wyqo#NU&`R37o$+<LmJJ))^Xs+<K%c+#^v61aR3%OI8ywb(DW^3v6vRe0E-CIFX#X%sz%PkBfG^kXKAcVHm7Hgj%F>gsGanN=&-vY|Q2BUiPbA90-2HN{Lh^nE6F9()JfHF&jDEUNI!GG$DwBY8*{6mfA$X@Tw@1pA{j3b);3H`@DlrX6Kd4$3>OQvRJJlFKU7Y*)y>h9=n|^wWW?Fm@gVtLP(4mbWvp)l|~6YmOcqZ8PlCe*V5@_=9PvRM@99V!<&rL>wUFWV~4ZlxM^D{OVq}2{dywJm6)J~iovX|Aq=cQoAh<&yh}W-oQn4<`{~{sr*arFkK*SqG}K^uS|^PlSizWOE~c|n?RD2_*-0DBp$tIFvA}clV&uj*L~%B8etEp53rL})T$)~dn(2lMj|<X-+)R++++jA#5XMOG!F25TjC~so7-gQO9@tWu?0w9$1mX>hy<2`z(q>Baq<B?XRIO&z8D#DbU0xUIrk`ZwB!>fCn*_~5H881e(@4wZk1F`m3kltZB}om3w8HC*_{ybv{@!vn>-lCBq1`*u3W*t1q<LAn2&6|B6<ID-zhW|C8tr7(MxenIBGmi9kRA>_>**|QMwt@VKV$~qMF^x@(z|y(vgv51o<jtTf%|!tva;g~iye!XrP_{@m*P^c_LN>ea4>ur=>iQD`Ve$u`gyC<8BtedAq^h}eB189graijUVVl7UW&*SOC&I7S66H0qJ^f!h>}O7VzueQV%tdO{FNiMn7!&$gdk{XAXv*(isAU^X**=EVy<}xh&q=KNMslZiV)57Gg;x*C-E_Z*xK6!>=(l=h><`|qOw3^UJ$%286>;WoKbK-qDEnqWc3LJm7(Ac&44@<fDdtEV0+eI6V+DT?PTR=S&uYA5hE`Qt}d%y`;{7^qmgAtvR<j#6OB_1Rb*sDTy_A!s1?26yTW}sH>9_T3`7NC0vbzljWX$d{%y7E*Tthn>0HrWE$Lob=I3`=-L1_<PV2k3O^vEZ->!S!&&6D<%T;=7mDhG>E4u3GUDs}H6>~D$*Er3Pw{GWkT)EQp3*2G>vK^96SQSK387AqiCZvkqm3ix~nOmnTEhyLxh%*IQ3vg-1<Bg0^WOdgRV8ZU#Omw8--P*D1yV6c~cI92}+T|CfQ*(2qy5hULZ%ba??@`Mqmz$R;*LB;a7BLqq'
    b'rnz%<-4`h~)~{=PRR%<|RA@C6$}NeJM#d>dMIi`)!pWiwL{W&^!K_~P)$zF<HOr?%a|5pB%d@8CGQ9COd$W4&bk^N1)R#M5Inu6{?(FWal@{*0HZFDUuS?mZOS+wRE?VKbX(Lxn*UI^P-!F@F*Hdm>t<GGoQtPcpG+T?hySH5HxjK=qT_HKUqIJ!{(N~)6(Ozt9ojo|3>3c6RwC=BV?7h@;rMXG3HR;W|_iN5YC5;}ZHOx-BHQn2F?!2!}yCL0HtKHEgr7v7;m2;NSSQLf^Tp0+4$m0`nv7-h?=?f)H$rVhDgCmWnAV4D%ZWHA6_1$E((z!0Xa=9jy+UC98tJITngRtl&%chH**)d*~z|v~=QtODaT{F5)?zc|oY(*M3I`!{(l$*P?@wU6yCa#E->x?;eu4^W_BJR0K9XDz%X4PFTn{yWHyLVk&mvnMOOdPC$#@i$yLPPlggfg=8T?k!vF>>U-diJ%UMxJ_ZN1)wy`o2ka_`WE{x^r^uuF6K56I-N_*>g_2o|a1Px=md2<|!+BYtfgb&YHQcV`$eBDKWUv01#u0aHA^~=>r1gj8UteSD33;y5kT!_3EErFJZIvi5k=zO~o6+il3R38x9uKTU?6gBJI~#Ey}s4b<#>@5+796%|`p~_?x<X>gLK`R@VA$=bDFIlJvP=<<{nl%g;Hvjor+(%JyDf%SN$c<~m(BrLRkQjF`7ZL6QZS2PMN+6g1&1N{P5l5fiHjHNplry^6GfL>4N!lboVuM((>*%R=tTFvg{yoMV=bkRt{$F@Rvg4PNJT+V-cByvFx;)8l)c&Xqo{*F4j@BT;hPv0cy8UiTQ~mq1RVtFwj$Cm2lNV3`IoW@Q-FqD(bh($j>y!x8&3i|~L*|5cPT$N2vc<2NYh>i<pjx)mKESbRuxyK+3>@Zf*ZZnCyJ208qTl{DzVpYVvlz|e))M=O+Y7=$E~KIrQ2{7^BBX1)CPqXqp@F`wXe4GAO(c>WD3Mhsy>L-e7A#K-m-J0lR=9Z{IS=|xcdM+_j(VK!_Ce^m)m5C{Xt4j@S6DE<upkL>(;%4z%j(u^$d;t{!L0|%)dEccB^hGAuvSibs<$9Dn7l$7vpRC~iHqm2;4O{P|Qyx+sYPDwW6V*7o5)-MxKpAm6c;-Qd?B7Bj=@38iYWke)nAd*E|StXe~y5c&b&Eu^`^mW3?h`g>DyS=g6ild0rJa?)JB!?nNZxs`ZwpOp3-W^>sb<2>#rZ4Y}U(ES^#(fDj`6Kc9bi9v2XxlGhvMR=n=HAgBj@hpDUEC8oN!_>9jEt<i(U?Gp7kN~ewG{cf=~7!WaA_V}#_lXEZ-;hvV0Rcv1)_jaJM+Rd^qN19jr?)&n|+!+x<}0r)J%f)X_nXhB%)XG`JdKs{$>;($MN+R(`;-0{V4k<E`~w%wld;YNzvn`7HT4-rY&3l6r&p->&?wAZJGX`&X}0ZzYx_3p{}#2xUe01Bvjom7(ihPhg#EnBpPFX-{X81BQ@I9eY06anqy`%n5LAps+7w~hM@+`LZd}VvYIs{&7`P^G(`zYXh=y#q(umVAN&Fb{2@|7fkatBA%PXxq9?8KpW`*HV6U-AtQ$0uWTK|YGMZS!0yJs^Gf^~&B9coaRwk0xWm;OIn$(FJjVo4-i&YV9+ia|qLnXG6v}<b-scl;u{BF^V(o5r%X+$X9+$H>Ukt7K)G_r)GX*7+0R|9C3i8f-yNsy6!_1Z}=L8ypQ-~78InTsrqmY40<+PKRI#Y+3@u)<sR-HKxwf=rSn3j&D!PJx@<a9q1DySpF0=|A!^N*#HIrY^G*iaFl2k;@VYi2`Q%cJDEC^Qipo)UrU>or*mpc~o){_AS|o_8aV18Y6n19Sx*5*lnGyP<5WM$jUTjg{GRrZB2_kLcD=GNC)T=5AzBpkB%?jz4YHHk$x^FX_#J}Oxb<hrx+6@C+BiWmL)Ps#WETR72httua_znpkhFY5n@7+K#(tZbar@jb=-0^%@YAYq)f$8Q%t3dHYsFTiArK2D2if9pUbPOG^Ieq'
    b'w4|F73o}hJn-pxdD$JBi3T2ryN?RgQk|@a~D^f<1qfB(W4BJ7GN=gzivosql%1KK$NQ5*=Np+^?i6tXMr6VQPO<ZWlTdS0*n4<)f4C;1>lT4ar7hQHtvO!wa+hxU)0HB(b2tswP=)+`469o*Jk&vSeB56fHqD-b!GLX^=O%xfF$e|+)(nzG58f4NyhK$t6%m7eRGcyw!NX(#uCQQU?VJw+Ug-N1>(q>SURHTe*BB@N334&Q^G=+jPP@_$dN@6i2%*KdIW-~;lnG#s2qC*n|jFgEYOwp86GD0#&FpOmzS(rg43R-4m213<LDomy!G)T)yGQ}pu#M&%cvY3V`k|7{iW|qx_$&pB!Lqan{5@^!4lO#lDHA%Bf$x_20GRhM&$jpr?NtDVGWQ{DufKo-7QW=cIn-Ymh8kvMdfhNXcT1be)MKsWgNl21{(qw_Akt$-zM2WD<L|7(THd7fPjSv~MuqiVp%-M(&2@FQml~P9A8Zks^LQz7Y5=AV6B&Lm-DM<ubG-T3Eq^YF_jU#4}MUrYM5=DthB&1Cy$q^)J3e;(mq-aveLS&{8WK_wdBNHNIX_)hLhDoH7X{4esvV>AbQjILcixOdi(o&fw%4rbHO&Kyn{Ox~~(u*>$V1_f{MS6GGPZ09zFZ5MRYM(E~j@{y&5a*aaK<H5u+71zuodzIl&y(a|y1D^rL~E&wv`sc)^;N!;*K5+;w{EE>kTwRN1w}|ANno(n98l4bLY!2bCNa{{Nj8(BLn%fiu;{_in=&vki0tYoBAk;PiHtGrwhZJ^qB(MXiz*=DBT2~zB8-hfmXsji#xRM-VQp$gpyOc1Mxi$$nF!i(IOAiREryfCBEqj1=3w*8<31?NQW-MS4Z=5?X@(4Va%-beY*gVCzAf?M_3ZG%W^u-xg=&|&X_(8f*c-6N*QCn+&7(O+7Kp-QmxfCLFIpu~f=VAaFDO5m+f5*R^(Hk=l~Yez*`s6ii*_w@u&nWrILevi!$sStj`Fd=KUpjuA^PgbWVYC@HBh2<D#I4+RAz6XbDMomp{2wHIfd}AF4#g5u0r9;Thi8ZcGyiB9WnXd6q7U1&kV?Pyv=9C_WUqsqQPEY4+xA3wSaxczFwQh%j#>sGvm9_E<%Z>_>dAdDQvpSnzIyml!L<LQ9&&c>tnHdMWix@Fu+5xr3qx#xpOn>BI2XdzL!R_IhEzSD)bt1dz}V1LLPZ(+{I$KRU3nSf$fQ@lwUu5L(P*mnZ4ry@W9!j8xx6lOD>5ki1x#QY0md66OijA_lU4#kYrVdA(Y9t&TNdV#wPLOD{1s*u)b<DHk>kb#>|IWjXN~h75Zsm520FM#0{jzl5GLQg(&c(Dq_MNIhzI_Y9xe6oxc*Vof_y~71YTDyAeoGosu&=j9$f-%yBXpU^Y`F1QzbxkqUAdomsTp;ILnE70})tkYnb`{ggw@DEbv7u)zVXup`l~<ayQ38d)D<%iDzv-$axzk|x+Ok%SvylWioIlW3dLWK%Flr!XXz2xu2+Ti`x!cE`dSb+tRf>PJC?Xl*u*&amnCH{oytg98x^v_Ufrrlo0!Nt7v=OYQo;r?;J-4heaHanYXPN>UM+xst44hBSveRpwrq3y;?Gr#tr(YY~0D?HL&9#dvsPY-FS?jD#zNP;8%CJjWF(8Aw8r1F^lEi@HC)4)o`HNTMFOBFSY_@dh)Bizmtf;iDO*iWy8+!QezWACtlkMWTcuAq7JzB)(^+hu+LOJR>T?5yCntFJ35|uja-c7*-nBUm(_lEoZrd_8qpQQIZ;AgY-?DYh-#vaCAlB%*VFjqM(sX5I|juwv4zX!341_obJnFLJ?g-!(r2dBZNqdZMrkfcwxqqb8Qh}3!|7=E;AVNEKO@hHucfBXxoX~mKd2CCKh2J_eZgeNhVSz$S}s_D>yh7ZzCNV<eJh!gGnYdBD`cI9VKXj2Pim425Sn&_q70oax<kG6QI7`lEW<RBC?>Hf`)C{ts7Sk%y(!-QprgyJ9{&5#T-Nxe4wn2pJk{o%tyG(t-RJym6L|@'
    b'&B)h+B$)#d?|6ho5wdyjLbe0;KYNka*^TL9*}_C2BcvdJV?aY-kyy`WWIiOBP%iWpm{7OXMi|R9&Rk95vZ_nD=&Whkm1{4G(k3rEZpB>vY*&UrjXS2HEHVv_foCI7;J;U>isIdPIozYxoqEkhQfG}#s>e_&nKf3l$B?UT2Oir`v2!pkTq9LWF;JBzS+_T5UYd43hAS?nE6%m%!5H-ElKS1klhiR;ITVV!d7ZnEjaS;voSP#ZRI4qR#!nptyN9!*@+eC2L1g-_is+&DV)hIetWb3NDma6*>?$@(C0()}H5C0@IHg^;tl?RH>?hE(EXQ(=ptnUvJ?s{o^UlY0F3Re3Jj7AN>C#yQ;R(p{>xHHn3z>-%wz|3;7bt<2?2d|Bw(o3ipE_5}w|jkMU!oP<HdQ#gx9h1WvZuW<g~3=^Q%&cf()zCQAjA_2-N6zrhO;V8E)P7)^K8VdSGh3}kBBO*?&r0Wd)cMtB64W1s204XWb!w?u_7f6D-AHj2}2OO(Y;vY;<g9ulOdY{w>t+(=o*+7E;yfeVsmPHSpw|r)2y^JOd9oc>Z(VWq3b3+8hU8OL+K#0l+o5o;>y|)m9f2romDjBsJAVc{N3hpHWzSFvQ1$`lZqn}vHKUI*{I(wnDoxhwkgNmh>_rhzV($Pin7zyHo<gI%B^eKy2A6UWwN)lu<S^)HBla)OY26tB&~74^kHGc+(wJkC|XChx=5_u(u+vK2s5Z6eFXC&$(cQbFaW<{$EM9JpIYLw>e;4No9)4ia!bj%I&!_xiL;RQQi3c}J0zxTB8dskgCo*qIcbm`wMy3$=%J1By2&C7IH{<GIp$;xhr|&{oqN$WX<3uR98jWbj;4)Es;H~zjs=LEBVe0VWM)@aZf(Y@#MgCCZP!+_eUlntO?8RPJC&yoWj$q=eTx|w)fJU3NN6@=X9}^Lj)|vZjiLl|wotC(W^&}BqKy>m9CTn-VV1JrnF1tk9t;qUj*ifx$Lk#XZ$-Ccqa04m!{iJJ!p9#Ilw;C(MHS)2WSu!C9p+hO6_`j);q2kq_3Z6F8c_C&vsp!(k&6*|ULcg@+p@vZ(OM}`FFrJaj@~D<+z}QpD6JP`^M^XZ)L|a6VG_lp6|iEcjikkHW3nJe4g*#3LWXTEGQCXAOng3-e%qs`XP_#ZD8SfANKw1Wu<n8klNph{X(Y1Fn%8;0Z(YL{7(_OaV-4g*uumZa*+8ShN2m`c$X!E_YctP-1GIx2V2l{u8E19q&Rd%|OCE`oPZ4WIX=ghfaV|xMm4JnDCFP=|*0QPb)405$53>A==-sKlAaIUk*2P%|S*-2ep67OMp^<*$h%V8ONo3+nQ?^Qr)w((=2UbaKk#9kP6N8Y4i!z|n*;DOE{>AA?S-{Lgjqpqa5HNdTqcexv|BA<&u{a0u&}|n+gtp(&`2F&~J`PP4GesfVr`9=N2fpL8bJItw^DxYNzWhP@N^_hjv$&%RHSE~fQsMAxykzb?t)zGoXW_A?HBfRBBA1dF5CrBpL=ghoMKB^~zUjFM_ke&zh?aEmNA0uvsJuB1UR%x085e%V3ySa|33)Fb_h)|hvw@=x?GI1_P=X+ErZB6B-F0?{T`pbo*L3NQZ+ZksBO6UfqA3bdxTS;`$~#JvT9T^t;dx${nDy6IuSX!%bIBnjd>?KvGa4-65%!>G2OrV+gy6@<yxe|1I(HNwr|A!;?e<T}7;oO^YjL5-c4Es{)O>34*YM*u^dW0mp5}z~Kx0!xC}4Jvw}u=T7BD*b-t4r~<$UPEiGv2f<*m9CI})<tGp%KZ%@)xtuWYIJNLM{8X3O3fu!#8m<rqm^YOTr##7ped$h*;*05NZ-tStg8!{K~t3};3GhJ(J>54D=u!&{+9RVCLMkK(`r8fcu#`{qN#G}Ul}WsJ5O;T3P~SSx7<8SWX`V$)bKJGn;YhHH^WmQP_4Ik+v5;OLAy!e;oXDA7$RtUk1HtYOiBq(@+tN_Qft8|nCHW${856@)FyAa|XL2|9i}QDw5%wR%K$zRNz^1ijKMXqkt5'
    b'hBnWJZP%i!aPZNsvK=x#i9S-D8rF|_!Exte@aWgW7Mpxr<b^+3bvl{~P>LW5G+%@W#m0&-qZTz!?Wj%tu?ha=G`_uH#=d13e!?ta(XKFFYPeH}huW`*Jx(@`(xTmh(T-jUP3n825yswA9_caVVKt)c;xY|h<^=_qTxsHnfUaF10>~7_S@i}Gesm3^7}`ej*jYhck>lm-v4UPcOwKxZMGM8CGkQNSi9b)-W)?HW!$`cSC5<45?l(VaBH7&#>le%^o@j+lSqm7vS*`b)4)@lz4nkOzaG$F0JM20!LXiF82@p+~)NAarkly{GhQmW1MXz_OF>{hhjui`Fr0MgYeOOE%4xVSsqd_!13G0sY;ERcAvK&rx`S6}4kG2SXtRKX*Q1i|w*>@7gbYQAkZpEr`2AViMjJAFBMKHkk*=Jt7M2Py-ZLK)gc2Tm(Qf)DwHxY~@+#*b^^uC-zNis&XaD@zPHQmzN^V2|4M!jpgB5fKmGAbyLVr+~m==i*Ghn@^9vUFe;F~3<3xYF4@KyYEdOd7$6d4Gc_JR9pEDs~r{M5xxbjGE#+;L}$hD%17C>=y=?1e}L9mFj9e)zus^qGPy`b11+(c=7}xB@~tuWHkv9nG#@TijyC^uBehoRcUQy`s=dp+UnS;DF`cbs9I{&#)Qe;t|G}nF^x*@?9m9OYF&3z86g>(X$_fRrkJTTO*91r#{NV@px$9elagiPRVCf;es@{UM20j$&Ol>P=Q>f32{Ixav}+P#ib^ucG<)BM&POB{%p(!T94p@)?vQ4OHqzl*F6p!fVP=X$)E*KLkQyev>^YDe*i=;T!1vC+?9UE^#%Om2RfJGR8u)-y6*4?&aBE%JN;UA%caa55cZhi#i<8!)t`?BoP?h&AQ!BVe3+8Fi$XiA`nD@%6Tro%M9P}ARR`s0qZn|N!Umyl_eqqL#)s1naygE2ReIdhT7+PDAHSDfC7>jYHFs`!*&or7N*fVw@P>?KEUmD($jB>ux&l(7r+ZpbfmKHR|4}<~?8&Sq{o9~OfS*fQQ+gd6Jz`a-AoE@KuJC6qX#p7EFUYlSsE39!R>4ZNzKRg!tAi>r)n_iHkI>L>3lL_y$@5Rm$1t*i;$@=6_L?q#Un&>0eATUEqh8B-P4~k*-T&R)~L1`cmgfg50MBM&xK?WILTPxf`4~#LI8KyJ4yiYSm#Z3Ud;n~BdxIT2wfou<&80LzhvyL<CB1Xnc`&jV>crg4PkQs@ASvwhnElU~=F%-)k^J<gv4-FiC=>h#Vd}d422s~voK7!LO$U|G-!mWahBpPBNK5GEc78VH=7Vr)~WA1s)rPro|on!cyg#<Kg*Ja+`OBeB*(ee20ENl1UrsDX*-mkKfWzGyZ`LsW%mjtxd&(MkYus)LXeMWs-IrX8}sI6fOFXD=I_EE2DMel|Uv6eN~yKpz(jI?@9)TTKQ+1K&CnP}<5)mCoq*kd;8A{*9P63pe_iY(###T+<-EA;)(R2_MYK(U(p?XT_KX!<RdWM8mj8UjmF|7^>G=(iFrhMQ0l*m`Zkd*SqJ7aWz$uv@jU;b^SE$anM%CvBtm*AcQ%&#u<%o}V?B)m%<G$-ifO?=mwu0JRLjd<7XT@e%PvAAR=r8Md1pxcGwIx~p28(op?$;rEAwkjKh~@fp<d`-9?-pEVZQR$5VmWuVLlh>wHElwgn_8?5>#vK$%VrT3bEXkmTnQY-!DE*S8BBu3UE_@dE0do)8mG-(nyK1Q7JuaX<jc0}}H=?=JBBgL4Jo}uF|#46uDdI>jn{mamCq%hoclFVegLBq9bC4}rrMINCyw&cixMtd1TW_JNA@m(Q`bmyI&I+E$XQW22#Bqa%xl`U{!Ao0hH-?I-u0dI$Vq_k&5pnM<(JsRl9qP%jcG6yrH@z^N*z+R%uMv=V8isxQde85ko@Lt$#ZY*>{(O-JvNB-ZSjqH<zN2W@DhXc-gps#q55GxO1(xtu=fZv?IW)#94CJH1e6TDErd70tq-)Mi6-G3j{DJb{x3gs-d#?RJC1RoTB8p{z!'
    b'Q$2cqFq)cP>D^~2l06nXlzb(eJbPO7eBQn_vxdFi47}m!z+jSS8x7eIMs<82Y2!yS`6|pXvJWTuuU{r_FuCyg_Z}Nr&3Wzkvi;E^p#Z_LjA?mYc4V@dlDBo)bgqt?>I{UDQXeWG$L)U?Fgk;%t=hN!@8_A1-w3aMS~!nDTi@99*u2B^4E_~S!lK4a46Jsp!P<l(T3(Vcy^-FZgWm9MYxgQPg&zpTMhTtV;1i9q1yZIAjd_`=o!<|cix^WKRjzzd=i_FKA7M5-`5At8tygZ0yt&h;ZS-muDe(F}`PPiuQSIM`W^aSo96x(`@Byqbg{VUH+>;l_c<MeyKfY!TbdJgw;qjwi2S@F2=G%9|k563_JEP$VCN!D`kR(3++WXM^K3mVU3dV46p1ZC?8zm&RSf#J%XW`+eTOvZuR`}L?Hb&~@IoI6=nT-d%g!4omwYoa?Negbx716@{e2|#a6A&~Xi9c>eY3sZz)5c#A$kiXta|%D0wg83FI45~l<-GJop9NkVD4=HiymNUDJuieDNemCoj0zZ>9K<`<ea003caI~h@uONfAJr|7ZGHJ%gPPZLwO*rGO;k;;WA&6>N2sUmqo~0Ja&o7L8O9e7>(XSJU-39fg0Z}CU4>@C_WUQ3W>s`jso0Yb-WTvn!4iQY5~MFa^Kb6{>HGKXVk#<-oV<K9(|9{jIAdg(B1yLP$)}48{SJ3+1~VR8_A!eZHIey;qa`0dQML)0A4vr=jO*9-15}L1Jj_s8he9By5t^AJWP^oNA={ku*0n~FbgaA6Y^cbG=TYjoFqC9hU&8<&06--oLcsz`07?XlJn$H&4E^wnDHe*TgS5ET<&!yovJv@vsvRPZ5VlF<d$zf?_-mYd8ly>`uGxRRGB06BKL}8M$71wkgEYyT8D@x&TjnTOW0|yU`1#HAEQQ9v*5i2Tan2RmXVFaT=T*$6d(X8Yc%fR19*~B<p$dIJ9h(lqT1m_x(AsH@w8Yp!#UjrdYi0o4=;C$}>U0>`^S$1$wbOmwZhV`nF%;61HGTS<`{9u58C@%nCKyJ=jA0d7pB5OTjgw8o3@hRGU53(;GC`z?$4qTuM%^<JkR-`mY^lbZj+I=@EW<MhMTRDuVA~muQ!(Z;H(`S))g=-v8VWZo6-~1Uq%1JQG-A1iL4;wi<rM9N{v}+7gn|kY$OJGFP$SqjfQg#ro~myO@kCfJFv%0t106lJX5zc36Cw?NqdAE%;|TFWYC|CIsrA2i=p^*j+6Q4hL>}9JX32bnbL=YHGsA491o5SZS$scC(Dxen<sQ<<rdQVY%tmZIMHj<)o2`BDG=VqxVfRxkG94Wa$G_QSTC?qx7|o8ZiZGe&U+jMyX3yUFZs1G(aEBQqC1S?A51M@P+9U0{y5B7PfdEOy)ETy$Fk#*O)9m^c&F|K1=BI`_WEkr1>0ikLUwX^uLa0}=Qx8`|Tj5JdMz-`2mVK8;J}8XONwnEVO&)5>=%XFV(FqmI*lY9;KH{^EEcN*iiZ%C;Nk`SZTNR@b2=jGTP<8p3XVmJ0ma1H=vHRv^$}IZ!hViYks`<M42j-hX4V2H{aH{d@G_`qlL-7Boxi9t9=)LJbxR!B|nSu;OAY+tbkZf?r2}Be-<_q_Aczv#(ETmYn43jLw%h0&mAGhXaU@wIo?jTfj?H_piF<x4YC-KtY`dOda8rxZ;*1c!NV_2*X+^}nhqPbU~mzN^J*$9j-7jZ8PG{mZ&SB4sW-52?GXxXTj7;?oY<?TN|YDKKs_M#Hv$(b}=o<C4he|X$o1hFa%tMzGGNj>VUF79^djLeb?)|K(y^q*;YYj7y;x*ZT>EVNS}E<2tmG3lH=68Cg^#S1cnW5*3VCn#uYXpzr2=DDSNmWhI#IdjzEM&8xnpGF>)qs*tg=xDNQHD=6tqJjs@9Y>C=6!mN;>=lCZoq?uhGVyo9`4UOd_N^tjI^sF$&`HG>RoUHnghZ;y+U=*4xON25#ngJ}a!WWue%={UW5O;<$co&FJ}~GLCXC!ONGa!ZRZ!{fN~9Dx8dB<J'
    b'U@m6mMp}N$%X2nbO4b{yjxjaaH6=yz@&ILp(7K50={wAVb04Hr`;8z`<T5t&maO;VCXGx;OU%+ybL;EE@7lmL;IU-6vRaDLd%fet#2x2%%!ndtU6UN4Qh#iZwYI!%*DmhKZE6SSWzB0mR$=dqFTy1rGu}p*WE9^|iBc5uCd|z}hUL*2tJlNdQ7l6uH0dTP%#zHzsZ6pQvk0eHOT6AlN@zxoA@ScBJ{Vv<LhPIPpFci&{@>XpNr_US7-jX`LPUv|^RC4v!fWS0J@Y2*RmRilyxj4~WB+?UVfCf1r*}p{X$#d3`T3gt%Ft@0e;+Z{W~iZKr;{RqOnU@kokL<P;g!<|?$`t2H3;est-+c%`#aXU=!l65wTXpOQW%+vN(DBG2$-d@F(|ZCMx}~n6k=qgQLqwBm)CAtCL&o8N@X@tkjX`oEYe05q5@24CTzl`B-xTkP$pQHrH1F?@>g&~Q4tU`Xz#yHyNYm8B29j9URzNOkWrD-Xsh-godz4s{hU3{Z1yyHqs^$BsfIxcR460We+0qiA58^2@bK^PoacA#B)van%m}5(_hwy`6T=kAM=EgjVJU<tp1S;Bi%=;jsrrN=-oz>q$7x!1j&V<+^D8>dJYA9)R*aXm%uL8rwYhh9#NF}KVVrqyoZ?mV!CtdhRu6JXg>q~~nM69cvw)Mt8FXencFYvLql07(5jZ?ZTVCW*r`fAjvr&aSsvh-6$@;2|MERV<dGLbQ++2`CdTp5>6N9f)-qMT=WfH-xP6(V<J1j%1B(Hl9k<Pvv?-{S$bF&RZ0vxV_h2k5!Q;!Nc;m+`^j}%1^JqsESx>AASE-YQ!-Cq*SEl-c16pPm-7vqx0=%UUhOleb+Frr8E+Zj2QVMKVwl{t-W50q(zkL_t<Q#n*o&zIzNwHF0lz0)ocB@SNQ=1_}O=)<N?>8d!cY<XW&PW*{#j@DM6PZTP0M?_p(jaO1_i(<)<-xzPsaF3TLldlQlKG@F1*SYE`qYW2i=exCRSk>;#<k0Nmt-EZ)(59_wjFuvwh<;`G(fOWTorTLD94QK3y&01;I<F=OJEEc5u9}6X6TX4Tnb1l#dJxGmt2DlIwf0}vN%KT*3F?uDi1nu)?vE-waB_wvjuIY-kmWp2i^@Ra=?+&iky#!c!%WSO(hSdf!r9(A9^Lu|84cm(t5%9xBq5oD*i>JrlZ?s>MIic%$rjbmy{;B1G;tWc2nSkUIub5-B=RVu>gdmtnM}j$Lm;IEL21Q}5rQsVz*Yqxd(osJ7vqk)+Y>PCW1$#cE;sC~7+A4WHp<_bm3)lZAf@aH@2eib@E@0~$so*Sp(tfxv-BEmLoZJ?c=HdLt$BknoUG4`j}y+-mP7FxSx0i-As(nAU~$yL$mCr0$)e~uhU~5=&lDIrmFamBGRL{SlQH&lw31IulovBxKVKW|EUa7PMHLjFQ}20Rv1ykIOoUrzaPhJiw>#=tjD%-zvoM>LQI{kc_-5j+^{>?CojLowc_s+e;xY(xWCarasu8+FKIouGQf%_0x9dofa`RNloM~&QW}^ZoPn~UK<`zWXYF<=6QDF#To}zQ@X^+T=`|TgFd^4o=-l>xeHb)()&C)^Niez}LH)j0TkoTBoITVn@RY^Tq6ejmc(Oq{!NpVW<?(VMZt`;n0-8$~NRFW3%?2#oXX(E!zGrL^7gdo!!iMspzBgPtXFL(ABo6`?lW}j5}vzeUC>{^#?uee#;GpDIgdBq6^Z=`7J^!uX_hq=Nu>9Ntf+Yn^r&z{E@<!29m_`ipF7G1+WXMFl=wM+y$912I~&93&+S8k#&2<aJfaqCzjd)4kArd2D4qPEOfBw2Mn^pA)+PZY)JbvPq42Dt6AyS)}qvsmA#f>{=t8z8YaKT4wrm_)rt4q#qRD=4U2vRLyJ@px`exPy;O%ryBG#Xht{KXx77@_RAQT<l@)B%#`xt4Yb4nzD3*g;xbNI8(E<-gx(ggv)F5+2%@V$G1(YT8=!C74BGJ9af7c(O6)SxL8PvsR1CtGH{QgjMBwkN=+`#Mi)N8'
    b'ML%4SSD^2T;Xy={?g_GtU03X`B$B4fEXIvPf^e8+I$HBLbjX{ntwnmL5vAKWqal@B>1)EPI^4;4X}sRLRq~6&@@)v)NDWj%LhgmbUlvZ)eeFtTcb=m~Lmidy0)<2ZJ>_?<b@y=H8rPjx&#q^QAEby`73nS&bjcJ_Bgoy2W*mxVMHWd>g`8ouWWct{L;L`ELhuKmVJ5dl{qxMK&qzhAPq3nN`r9HgD;+`7`(VwkH?T~X(Mq7kwsQjAxq^jZKbe`JLQ%_4)#S_#QSpJG;qRRKtgp3x8CN*AO6V(;z8T7L*pykpAjWLgv`#TH<{Yza^bjL$2tarQe7y8BFksg8_jS>kTF%46t(k>u<)n-%w8DgZFf8Hw)hOC?(8}=m7Nw&z&?Uj_r(3P`yTTgr4UB1?@`1mqhT%_@zir|ojwbFt>e==2F@_O~X%%@nh6~{%X~ACH+#<!7?%5Wpfy2AfOg)7geq1u@oFw;9^D=}<EYV3(v(iG#^2~`_6*zU$JjnWfZxy4Ui17<97WP2Gi!lqrMeP(^eaB`Tau>@HHibhsi5ZTA7Md|q^q)y|R3w(Lh9ikXmQR}Pu6ww;oOJF?FE?^sBazuN7oF2sBJtz%`{L@o$S>9~-1yG9bl%1@Y;CR+ncUOLJWdu<D}H9pe1w9`{O?%5arjt%zu3>xXpsZ<m69|>ymBteGpR}JlZb0Z53Xa&=ZI)9o~BO-q`r}&4%HB6&j`bby7-|QW34GWJK>@Co}%cg+LN4|KOkJzNxpwT66cQHAop<juNp*bdrmDKh2WxRWP4jStYwNtxAo1Z=}~TbN9Yw!6<2RqPrj1jL`iJ8f?fzNER()IH4;_1mguQ3#2;s#VMuWq>N$w`<v%eAmtgF;E9fA9dY49ZkzuIDGN$DEh!?n$?s()jyn(yg-z&eFg2x{iceKkfX0ovEO8eTp;Uq=WkmQ;uyl3=|wKkm|E%H9m8>Q(n>2*e5EA=OtoAAU%b?h!rWO`?=7d_uW<^$m%K1&db_z(|<gf2?+-Ib!<UG|LztLihpA+Lv3z3XOy_^#^=V`eQ~n;OT@FIjADQz8bPz;exXd85NwVrV9ndq-gUmokiL=_SKkQR)Sz=WiY;@jui_^~-#-gD`(li2W?HOR(d)6wBg_QR|WVH@{nI1rg%@-q$6S7-Fj;J|D-_pP4%5g4!=F^V;lNEij)fhC7GiNcW|!&c`Dea4J_J*fZtYX+mTp)3!gZV}vOg<VwiELeaihIWlR8LTlz!$Hd>nomEQ7th1c`H*<{SU%2WZ?YK9bM;pHu{!!zOB(-#TUNK}z^Yap0Vyk4Dy8(=n5KaCt(?2h!Ut85|(h%n#N@^XSUjm)aBU|$WGXh~Jb@pd`n0KLW6hP*oSeN6yEK@_p-0(}tUiFYhyM1QZBA|I4Q58<}rWQ+d`RdHp>uh#zq8br}Goz^32+R~(R@HA7bB~iPhf0o}HMbho=VulVuihc!2iN0+C7L3O_(d5+2($^4)8dj=SH>xo#QC?0E^5gi85K8~o-)cWp6OB4?<Jggqdkt5PlVH`s=$KL>{A#~zc3#FIs|?CJ@X^PBUp$m*@S8>5>dq;U5%#1uy;A6`Yrm|EQ2TV2=ZvtHlkvTioGCm#3OEKn^2j_iAg(Fi?JJI2|JyW+^mTfPr6M<pk7E!v+X|niQ*yc6kBxXuu%%$;7}L2gcU|9mlaVsaIRcj?;6LRA!00nIZ=1B#6YijRHu3SwmO{SDBan^EQn;nF6_m0g`&fY_Z<Y%d&2DrT48IuqDtYBc~xd;WR4MgGDAD*Jl2S-j*zP1|DfR{A9U%EvWAk<D2XD5A$^5SY@>0EZu)hN>$+S$;R4vitkKfU@e0oBdLskg6>rxPOijzl+>vL^8IqP4q9Rp%9Wm?YF&@JWwL-|YOu?ys@FFZetNN^>x(5`6Vucx8OZ585J~hgA$d;l#o#}MywUV1G?|0J-cWPB>SeM91ICQQZ)n!Ah!Lc@*MZzrfp|O`B#%YM6is;R5zUJYGH<@n?j*J?%CpyVfvFM+V;Pge*'
    b'4^(*)>Uc=(p%1|Og?CT9_?s$R^}&v8-&GEZk3SwE(eZ8vxJ7K9k(&e$*=VmC>7E_WbBCW6yYW4kn1P_4@G@$MhGb%5O&UbWq{$c>Y(zp(NLys1Q7J^ElSWigOieN<sVLek$}zHIDYGpWHmruUl|)RL8%apQvLuhU84%y5<o)&<@Pq=PdXG`#B&;+cL*VY(D{>lz*;mE9UA|vVcSEuUQNaTckkUwKNhH!p8bS}0KCWCaA1Pz*maG`|cxp29US;754sKX87I*E{^A8W5(&LGZW=8jWR<1@iv8rTMW^!$%9*=0a;#r0gCz_jNcK1|fc}!zaG4Y&MFoqX7q~_>iKAOX_85|v4WYJtB5tQfIRTx#SETSY%nk5(RK+D8*9a|o$Q|=~-6#KnI4+(?`D`^rMRa<P~!&D(M{cjITyeRT$=;70l<|BEll<x6TVAXNGU6Ae%mW=MYx4L-Dd>(juGrJ0qpw5g$A)`iy=UA9V78DRXDBwW>u-hdv5i&qyx-lbejM)Z*1Tomc5s}FTA(9FhMDVsX1~{=W#L+^gB-;f?nRlEn?GhGvlE|fyt6GhkVSQ_z4)5O`D-RP+K^_^7oeePN8%8wBJ{0)UFz;arI+unn-)u0m9<0J-K}3)u21bx(3~$h-G_}@ralw}KvHM9_JnS1Sn*4Dsdy!;RKVPl-5vjR0UO!h>sYRATOjd@C8o>}y>)1OgT`Y;w2-v9CoacsI&YU3BZDL4)<^y5@c=G`D(-bC1qUtc(5dAlW`)tiQ(K^;FP?<(fwq{jKC6yjm2d<VsMO_gQib6EmNody#VR_sP?)YJi^{~~&olIVnF~h{dU$EJ%9XQP-qFmeH$_<ugrHLvun?M!9Kd^_ix_ZdkN+4oJ7TQnJ<frOn4K8!e(MsCeaAm~^XW18s69z&KDsaZ|*f+FtD5n(rgg80L#`ZIv)rUPxdjwkNiB>p6ja?C8+Si=WVEJjZ)^w&EId{X;O>fkz6bQt|gqYaSQbdHr$`ecvPPel>-#I(!I^{Yf4Ce>VbH@f)JC~Vk8O~)pwh1GN<zboLX*-LDmv=Dc8JO*6OtFhEkoD*yWeRrYUW?Dx2usz2%Jns}Z3*E~0dQfCB%`W~5u2GLL2$$g0~%vsG^RHF+msWPt#@>&=N^}XLmXh@;DD7gZ3)2x%OtN^Os9BHyP9Ex6tFey94Bqb(<Tu$wg)5__v=(1jIu)Sv`Hh02tGS<LYE6L$`zPY?nw+2Zn9*A84M$?l%s9QY>y;FBW#3oAqraF4=}d|Sg<gJE({?EfOK`-fbqPzQM46;EeI<iMBOd1wo(w4Qyg~-NEl3a3yn91OtHE+M(HE8wL(l~vlS@@GKMma*^!djD5GR!V+SB%fMU4d;f%&x0xXN>QFNWxFkN?S`P16Hb*RiSmMe1u7=po*3JjRSp$be{h^iGKVQGqDg{VXtu!SpYG7|-G$k_%VVG1^kt~@L;QdI4R4$`s^gmf#mH44#~vmqJz2_QIsfz{H!`j{BRlC2>5fB<^)>ASjzK<v8u39{Bv1w~irnxs-8#oukZi)Q!OW!mtt`XIR?JzrFFI{wM7cqGS>+89HfeLQh6rJTVKX>wZ}^=9z~8O06wv$}TUG+KOBU80on+$1Y<cdRh%_t)Jw<UsrgL@O}^2oA-QI}0c)=n*~5;U+_lD#nO=ZzAX^TJeTyv+vr_Bq0b(>9gm?;t`T3JX5>)!weACjbA~yN5uTJTDB>3b1qHA3JaGyQgRE|iXt#BIDad=ZbB^V@zi9I>?I-~E61vMj+*T?;pEj!Sw+Ul_8Ex^yLKY(;RPZE;--$D9B#vn-+h~A^J$EGxKUTk(Srr@7v?6?kO-d;5j{EkMiPAC>G{ap`%Zj15-5Tv$VgQ4FZ9waAr?5j6?dj?ZpP{Qf1KuJD*ADp`irAJ=TiqeZzEi-w~XE^S~k4%u&Kgw%;O<V`&#>c8WQycOyOKnMDJYW5Y(~}0T@BiL?jR7PAc|l_}9&(X6)emaGJ&y2Udpj@T0*(g-8e(8Oc4*G<<jM?DE}Bntsgk'
    b'?dA8q;0idz`Zcj&u(rJ5>-Ax5wlrt&w10_ZVLp?xO{Ql^?1VnjMrPR=z%Pz95h|aVN5W`}`1=Jl_Ig&77B8igGb65H!-X0|8$&S=Rd~?^53PFc{WAN=_(EZ34y@WSqAcz6D~F@piXNQo%ss=mM3#3lJZZCFtm9L;B1|SK7YNT?dWvVhN1u^Oz)wFY0sRB`Rt5_Qdg5$$F+hlbs}A)s;Fv6{Jbsz8_wE^xD={|jaGK_hh35@(T{EkG2Jt~#`a(4JRxa+lOx27vg&hHWD_XPfs?EgH=h8t0pAtU1%+kr|D*q0z1kEg8RTyh{bQ4AO%8nyY{~q_ZZT_S$7HzI5lGoq9{-KzN35W=Z`1|pPmwoK}pvjX@Sqf^=4*J6^@)c<P2u^#2{->@sYF_c4Ei39+t7B@<kFJO6<34rAW~#v(`=G)j^ZJUZg)>6>eOqQ@K>F#uq3f(vT|UIti%di2Kdj-tU>%=6H^;V$;_BPz(<&zvhaNQYpK!!CbGW|f9BT(7yT0o+cS>-*k$ljNck^f(G;@OR%@y}?==;=Zq+jbU(QAT7g_lJ8bM?&<PF9(CoXBXH=iJp|FWZM2M3fQYwqI)Myo=f51>GhgWm8bp^8`#dn(~vYI=T3q6BzjA&1_|F6nJp<X_*W0z@<!gf5JwZ9~w=uSahR537;D}!>8elY&I%onYzEB3nGW(F8XZbYm$vVnwj7847{|HrNbxtE`3(`>bolTQ%B=4iW}L=tQ+z|K0h>u(Ab+8(4a6k@x5a>P|6D#-`~E&O?Lkuug3=nPH5lW*6ZZm(4OtvD(EZbedB&ab&`JZ2XNTvPf{=Rhsk<Mro{#43cOL4aE-2*JHm6~%NW`5dsU-$XUyvK-?)(qC2fk&3Kqs;Rz$;I6IbfG-6?MEvi$U<b^D7ThzaPW$cQ3Xy}NR02EOdvg$Eg)p$jJEyS1XfL6a0Fx5E{Z=1G%P>iBF+5NyM@B4oZYxt|U3UL6k4rJhFo8Y4XP!!t7}Y%EzmgAuBI@nx@+5qYyqU@UY_#r$Jh%1(0)>x^bZc6+^MnE?8D&SiClII7Gfwsq3n?bE&8c3m}IjZt@5&x-C+Sf(t?qT&iGv6ot~vD^&a5Lt4|aynF17k76qF?UoL>g2<V+*ZuexzUrktt1oattttu-!-!@FJzg7s>!-VMsCI2&X#c2Wfgv&GD+7HoDn*yM$<5(z28d-qRt(>ZIOyWq%dQVC=yGOOG%{^)w)cRvvvEvKLZ#sgJWX-<jw2n_kUlEK7qYe(<pI0p2B2K*7N(&ei|$8cCt*I?4r-GoF;vSA2Q8N8?sH>quSJ!E62hItPh<ux%Zu0D@C6Wtzwm<f<Qv8b*}5Wu(xDT?kenySGYgXf`#ev`afT$OeCn&O!_R}bsSS#b0JjO5p{7fj<B+`VC^fisxa?eCu`&K5FdwPALx(K_>L+R#nB?t0gRt<JB5dP`@-2iEO#T7o+UP0&dG6pV))=!Qn1Ezp~{ZFIJ*B~%sfKlRO)8*aMSHRk=DvX^T>0wQ@p_kK+IXpu@TkmynmG2`|Z?5y)=yFq`k9721@XdAHOgL!8X_drSX1+C8|EN9ez5?-MCy{VTKO5m!i&V%emI<ef<tI4SAkCZ$Yx;!%s@#`XRP3dl<7P-(B6^+U0d}=y!KqkmLNo--iwsp2O>fTRr*>k_&TB(t4?<at~SLXD??wltrTmx@aKXnujb$ElTXr6plkRNdcAHgXu9F#aQM>b=GCsl0IDX*;9oW+Kec|3d3pURCzBG?S_7(#<7Rn14bvGX?WHsGW2CC*0rJN(SC;+ZZnb_sJ<}z=*v_y#-Xb{<%Fvm#6h}2m2^e&rdh~pbX(9Oh_j3`izC&LLK3t)49h3`-aOd7Y}Fcb=?-3bQI&CNVmtb1ye!eypNc-e>-yutcXjVvi3C@QL_{9T!LdCY(95dFfxK1~1At1KT0K5!`YKRE$?gtH>N`~C5*=uMpCl>W*`bYj2r-YunWXwG*^-G+RAaKvm`6pM*Hdzeoh!uSl1;(cd!0<=R+$Z#Xt|RM'
    b'A_wJXX5UV1K@LhBg(-6(#t0%Ja%rWcA|QkeFO);@|3L_}6*FXDv5X|!Uq8Rk)xENLc+0b8#Y;aumfo6tpOv4c%<rpV$kQj`xFvdAi_y9)iG+D^clIkaU3rNWv_zL*ch+&;<B_n0(oUd?6mbpfD`siBw@U3LykfI%%~#<PmfXuid?%n&zSL%-&3{ovMWN@3Dp9iAc_qc%5jtdh_&mMZQ3cq~lIRo!h-!s?#!sk~58P4vYjlJ0D~2tYD~)AH)hg!f(EFo91G-U;jo*~cj}0pt@t$jAHx1_0-jHKR*YPLc5e@Akou6@i)0vm+^lxy@m>A7(bLKmKuz*ji6e?mGU8sIOl!g}VnuiJJ(<X%srJsCYdQXQ%=f~R5eKCH3DyoKsLS8?3DC<KE&!~u7zoekbGTd#yNZ1tYx<3~P!Yp=db^3&7=j!wrHuU?xA5polwqX^)lX$I<%;Sg3TDCZ;sAmT#U9drjQIJ8zMUp>n+AAbTkrm#;;;A98eoXtI%Zj~{`n?fvx=h`LvkzLLj=;RjBh?)<9wkSm$eCG7zSFaFEXnaX;r-JKMItDXKyR95K{i&>n;b{9M31`%nY?s)wq>n)%9=yIPaOd*#?R8CjJP7IVXREkk#b0mF#4vfer7_v&C`8E#gc8ogCw>>Yw4M|LQ2_%-HOU{t@3zw##ejSM_eAwDo;4~?B8`%pAum?(%lTA>)men+B+O8u46D~9A{Z&mKaM;M0YcNiTW8wbo&NTj;>%qoPkf3<>}34m|uu5Mq<(Tv$}NCCA817C4GD|m_cW*%^5EY)3@Pc<0(Bywsp$f+p2?EuyvIsSxW7hsJ(Rfv?C#yLtfYsri3}JQYw65byp73eB(6AiFcXiTODzQdONleCvQ#Omso8G;_5aWMm)2JEZuE-B~mwgVqIs5DstXvl@T;vy;nR&FIIavP)9DbZFG&Mn4?=*DcUQ=h|+Bey;G%foNgc$Uo$J)(vR?xMg868e$%IlUXty4qH1T&Ue3>)Pul~o6|&3bYSOOB)X~thG7JeM$0SLEvTYLNU?9;JVZ_b~h2+_dvr48_dvIt(p+L|QUU;1~PPG|luWf;)em<Y5^(vyC<i;WOcvQ?u@+hL3EoaQ%(GsP6DZgj9+CCDPgN8G`#upVVp_>*Hmi$BVL7gTLSGRiU7+)RjRV(4dJcMU7RTX9S6WmOZ1yy|+GqzK+G8|@KZw?X7aGcW4((5|2@<<Pm#3i%Y0v9^M^ms7))1t1(uS&vx#ak71mj&3TneKCncL~GC6W(p?<-sSLsl&!a9y4nsclTA8i3AyMH{?wkn+Yg9`8RDd1JM=kySS27kkdBNHadxi_Z4P*7Aqsy?M!wSUT)EiM84s5)gdk(gQ(b?r<wO>we<RMr0DU*-9K}vwoXX;{vR9eQ-lpTB8v9iio}N0rBZ01T{K{@cukyqS-%uURr!_kf%?w0wkt&lgA{a>y*+N!WNY~q*?d84g32U?F)Cx%USh2#4!Yy$B8$zzKf3-XvtWXF(=Nq-eHX=9#_kJRpI%Lr@Kt6eil~CGJ5D4vSC%_GmUpI{$IV7Ki_^LdhQDM-q@(J_&Ei$a?Q`Dkvbg%qCgjhoxSUPR%G;F}(07g3j~fnpo1mX8DX-lpiSgelGGCn67F3GFbT1Ln>MIb7vWQ;ahbCiQ!q1;kIdaSzRCO5WMEXRp2y|2(CAcmNlV%Zl1W|<1W#vrXm&rV5i#<C>QNYI=eIkQHVB;G{Pl=G6W|{2|Y-svzgHu@pADTx-uL#<W2DK?IgK1+3!0y1;8Ksq$Mpp)2)mWI)$p$loA;*=-#$f`wG`Xa?0yH$n+gif1It^<fU^LMNH3t*IEVhFgS)?vvmMDZ8MUF`tjWt9<wA?~q%*vywgk<!L%PvMhgJ{VCw(ILyTpfx1PkSfBV%Rmxe;JLcqHUNmx{1`gAk=Dk8`d%Q9MOX)9E=7u&PYbNU=1<1Ty2$`2r4{;YhYtBh7Y>sk`fV&jX)Bl)>1IRgR(J?gm4`s5m=0{qluVA0G^hb)&m<Prqcr9SW&Sp'
    b'2CFJ@s2sC$Msn7AEKK8v?IGhJ$VLhe+J<bO3)vLnrXb&KK#LMH@Tkvt!N{hGiXDw|k)92+tVpa*wWca+USvpAtn`WrUZx>(3^cfZWwDjm;>zPpuF)EHnB|cf>!En-w<Y{}!H{iX$G#B|?zgRr;y%{71fuQ~7Dh%E%lODWQ;1(m^%O%BFlWb|MB|QpK+l=kYrMG67k343T!We?sd0Z#iaTLWmPJ8yhsDiCpAX_oyB-<mbbQAX>uU;n_DtDqOt}2{>lBtO5+Ks6dAvT%YMHljdY1JBHj5%rl?EJPC!@7R1d?1eaj-!2U6@Z1&J#FaBt|wmA`cs9tU4&j#%eQ)GLD~a6XMb+c7jY+nS;(OeM8G}^{S%DrI$Ex{<$MOB4m>)B%7u}ZV!VjpRaeh{yhb)B*A@8k<GZB_lF?VVdzA894}s7+R@fRou{aN$hyrwDC9>TWyuB@NQn4Ki}p{Xxrdo_e08-d3}qBiJUOaH?|ddl!=+-so)rCcBCk>=;uX6oA_}t$ABo~3@RURYBgIZc0wr)v)Y$DL)mOT0HC5Qy;l#I3V~^=m<FJB`Ef{2ox)YFeX3LeeVIAQu@i=sxIfNQ@l?;d5H+%F#CaB08sv9KQqKbnHGKk?!$>^8$j`fE5%vsekX+oX0rku^$mRhn+?;?d+JXn*`>mJr<qVHtycVjvRSo_vRD@l=+Y*=Tt8dV)wphBABEV9chj^npBr!xBpIOpAtem-P+r`|jjGst3i^xb(zc`3;xvg98+zowUx%&ds)*~T~`<hvPW8t|)|f)`;=O`^&{dUfv{iP5VZ=<iD$WEH$MUGJ7dMyBQ4^M|jYP0Zn^*tx>f2<DgP$}x<?#fMM2RW_^i>S&(~e#$0SbdPaecdD~m-0O$+mRG&tp9o86EcQENTbi}Xx>rrPPl-15BFQ$gQ9+xL<LA?C%X9Gsypk7Rnqe(4mt<ZTG~o29u=P8(5f_fqOI^`NLCTkoB-?1BUOYIg$2gfJ;HvWY9tlzxuj!Jo@3`dl_KeDSX2n`VD{}Ji5xkrNLkFjwR&m}uBN`NAw&zNl^xS>UcI&{|xHswQ_rQ`#Y)DOp0iq>*dt~v>d}7ExF6Y}M{99$2HDqtf5aqfe3506vQ6o0SK_i}CvSnkNk$p3S)5~F*KCWx3^T_2g9kZ_qgP6wRT+|NB&PP{}?5Q7z_L)wgMG>!y9KuYy<;{<9{p@ERGD(ZR*0*JnPrjeWah>it`9H_wgv`0YEE&IuDTuX|bkTFC%DLRpB8qfmhlrubjw(Dz{lz~;&ZKRVaorKrPL3>sW#84*dg88Jzpd6HBW$7pF7z3wy@JZ3;;6YN*dqjTGw-9wxrbPEBVdWao9^MJRMr%HyPc1(v7YMd!|7pfipknfcPnW!pkwx^DW!QPeHrm|ZrD)kSBG#`395X)_0{RcV`6Byva?SY5>cE<410QxH5QBbXJ4iT7s?F6x4JzGjLynBwP2af?D=|&^pX|yMER^Nm&zg;*<F*od!lZf0wh9_k{Mzsl-IrW%_yN3OiU3UI()poVN#qM6s2Ko_|Kf@5wduLk)I1N_><H~yU`Lmw@<$N2$`B~eB3QCJ*IyXMtFZT(b8)!p4h!tLA-9o$y$!wq1_(KEu4!t6`Qr#VHZW-vU0}m9Xix*%h3fSbBZj#zWCD*Zf)TOm|4OY@lzmysTjE%QCLKi>>bnTPtIAyyr{3AM;8q8S>!2{v)C(=470vEhn}~EU3&yc_`7Oy&z;AGn9G<}Q!j-i#Ihz#EY2{S_(>95Ib<C;Plmr?R89Js6YVTeK4tNv+HUC7(pT7WpJW*k7@AG9C#lF~G3lk!!9J+SvYWy)5`J1znBhHhZdI~qft+yJ)o8`CDl^t$1;kGkAWr4apq!Z!qWg)${`aAMtq!s(%G6>t{^1{aR0czJo^Cu*2ZJ1Y`X9tqlahTS`v-5LOstN(t5p2&3kS%7Y`1LLG{zkKam8hl(}x^9R(Q&{N2aqACcjq&l4-eYTppX+JXf(%<Bc&CU$tI&;7aJ~_hZGOdF(^`aS^zv'
    b'r+hsFXEnKIS%~Eqnp68Nd`#p~Fn3Oz=a*E#EFnj@?fD4~Y~#Ieay~9wWhv_;b1rc)nF?#3Y{6Mbr5!%l<VB3q%p{Y&CKj@<IMY2;D}3???Rjw(H+GSIWele=v~?vo=zK%pP>tf`>sCuMcw1ar5toonCPbo4hP;m{Wt#1CH3U7*mg&Vk6YG*jIk-5bqaBE{;O|MEsSy?C=A2On61r=YL7p-q?25t|^D?%pXxUJlsJfL1q6H(kqaz_k2=W~ygsEN;ajs=8(j3AjolhILBwOgH^mGxzD?0Zee5uI~*mNkfm3Ch1?5Ndfk7Hz&^aL3-@{>)fv`ybzDEm!lIE44;GDRezBBg{PQFmmvqKQTiHeTM8w}{m2p2{q|tP$MI^yzAi$fGCG=r6J<&N?8LFCbnL^Z}zR<9Xo*8f?nUjTdYgkv)=S)>IDKwU<%|k0tf{=hz(pFDmvS14u_v0iG-v#}8eS+octT(6pmXFR!j9#Zz-4A9H*^8A+bXuPuW%b<A_S#a&SPIO6TJKErg6KI0toK#>aSrFqeAENSr7<A~)5r;O9xnG|Js_FEzjc(QKIxSv58st&osy+xJVSUfPkrSa9BCOpaHeGyo7$yP&UZA5vBjx0qDw4F^WV2?>tUn(>2w-WQ3o}4TkdwC8E9}(YWiC?wpHBJhODm|5aSr}9g(qTGud$7_FrN^qD9#45B>_1<0k7SeATesJ(=7MLVB(1=q+?(QXbJk^%;mEV6)9T`V4y?h4wce~<?YCa2Sy*z@glN@S^NT0xaqEF_je-p<k75x;%o1y#GVbd{Z+i_8-MFSNV>2`A?3=pi5Sb4PiI;wzKD(nN!NI>3=p8G0_Z>TdE@>G2U$bm>x-Y`FS$|Qc{bsUgl?tOpM4v&GbwZp*Z68>d<(DV4!V6-4Yo|iygpGP(7luQ9x6Di58eSTW*jjK7JkFh*yH4CQ1*%iWQAZi(y@c^zzFD?i6>4`1uN9+B-VzT`;X~4yJ*rey=h*ORX!>@H@pT}=<5S|hVJ%golU}n6CzqA!B%cvxXWa%Y&3f2y`+0fsr4`{cF(R(|>G;|2GJS?iM~IV1ZS?WkPL4Lrn&^Vs+FfCmtmD|~#q2Uknk+{|2$3T?PC9~4xq^$So<yR4e!>pdrBg1P$z(h$;<ZKe51hTMBXY@Q(HdO+ro0)37!r-*3qsix<@{8}{QjJ<LgwCz`$-&}`!rjUd7#a&WBX1H<7P;6k7*LNV&$JQFoL8`tonU;&y;CMWxE#rvU9o0&cW1dV#5f5mgrg1HKyc>v|nFOsr+PaeHLVaA847oS2OOC-$IfB3Yx{5O;sB-Y0oj{Ak6ZbDtWCM(N&mX=<ij$_&IdRV>Y(6a}G?-!?xWY;{2+O!ex4##q{YZW|Q)sCs)HV47Fw?c9>>Q8JC>hpH@#Jb(c^<7c(}s#ExgE*0ReTdiyHP?avzWc;6KKBgTZ1Z6x6l>w?%`yT{K>6XT30w!KX_RI-r?{TWjR8S`>YkUpWkGJd_fv{d}zn^$(#c=#e5`76C5Y=hw3FT2!L9ep&teCW*WFwytMWfzT7wAMWB-XS+)9!#%K#gCLa>tzbz&&{2C7-(nMwxbJ|Q83DLgx(e}VMd=LNzS%xYBW_!*(I1*?3+WPW(XNZWoEkQp~zDtM;KV3w`Uax5s}j~g!_FqE{m>_5JXYFtMlmMqf)6V?)>$$B_wkrU`25Y2UQc#)h=z`aNd@uAjmj*NklyvMOJk4Ce9F|pSP-^cP+nEx+<jVZ+*Vhd#pFiymWKJzWcsaQT#~6K_n1TZ9vo|lW8?t(z1w*mP$%229rpv(xfKRMpR^mGZI-9nu@bznK2e3V$7u?Ge%OR*3(-}RhCp)HASqDmeVUTY|<4a8(K|TYH28|Nn$i6)nX{wYMM=;vm;cHvNg3UX41;rO>Iq5wU)I^sYpSUGOGzIAPmT?3J@fM5~MJy(lm@iK%p`UG}~ro1k%i!31qdk8%1r5vQ3h-(h*5EBDOZNW-Mzq*3^<wnr0AcF+(=mXvj^qqDZJLEYfYS`_}@='
    b'q>Ys&jf{yBWkO=nNfv`(LKu=uAX1`@BP_}yn=F|~OldKOY$1uJ!eeO-4K%VNO(K~_6DhD*wqdqR(KM7qQACj<hyfx>ill&v3J9V9swf`y(foe@8h^}P2jlyrf9rSFS8=9MCmq&7d#b8b#PxayV$9(__S?)t-b+im%l6-&5@_)nNq)<eTtRy3NfC<dMKUfg1!ilSINGvI!;d_kFeFRFo|&1q^b)9{TU|EhO&6?-$?BDcAZx%<b+0UeVTVr|ajMr@^-YUuGtn$)+dkzfxN(u;=cnX=bC2vZuy4c4@fM*Uc6sB*T4P*s&q#OA?}Tkkz55K0eSckSMeaIxzlV>3cX5^oUJ^Y-X;x}E-YmMJ9g=>Jh~xHQT#6{w_(AZ-(uYe}YvbcVwlHaZS3(Q;(uq`{LBcY){4)&Dv+?`M2?Rt%B;I%T#P@#I@ZLAqW>G9d0uuf3{C=v!@Y_S;8GLV`W`vb?XS8Hl!Rv<3pET1O0EwI$_=NAoT3}H^M85s+o^yqdoad*ej)3%vYLlG&`91l4t9^UT@5S~gC~EiJn{E*vk*<lVDQFmymEYr@czyeR_I=-Em^>6{ZhDUpd{egz#8%l<+|D7|d4~C%9mgCP)O<l0VJ8rLd)r1b5!Xh1L|dUij}R|jUkW}q0)i#v(#vP;pQogPIYB3+`^3wX-u7fInzHZ5j78apTbb&)H0dx{M`h669h6ouj_IX4ruo~?o9oKSL`zpQF>Paot5Dc1FVXkn|5sSm`@FjQE9o>s(Wm50YUSr~FksrAn1ydleXt7n`p+I>Afw}ti}EMqq^4m0=yUC?M9{|FrPxX^%~_kd(p964r8%-;QmnvIZ?(!^+jmz+#usEYc9}T@?;E72Zp^Y7RB0nQI^nNp3(~1+S{TH}5IA^>aEDDPOS2<%%os-xv~ovW>50=Bv0l|DaSiv$hCTzvvXOPWmB+`_vZHm))^c4M?fgtMx3i}PXz^wwh18J2fF@aE#!-dTMcrSgOo=3A5%ewd;xkDm;@qs#g#9r|5bIO4UaGQevZm@PM3yp!5oLWywKvj9gW-9q3lo*@7rWO|i%tw@jJ8*5%O0}J@PrKusc&ZXi#TLyHvJlB6Bz4PrubwS7-C%sSE!gS1|@VW85a>}z<KgB3BPbcKFg)|(|A$y`u5@^PW=VBeO6VX`HX5R>hlj|xsDp>Aq*HM2^LW^k5;n={H<BNTU6nB(=K!OkKYX9(CObo+=-j4$8t@<d@Wcgr491#;EQG3&ZRdSlb+fzN+Di2vJ}-MWL+W0j+s+ZJF~PiOO9s__H49b*o^G6qVhDmn!F=ztAdMws=H}~{$^m)(m=ZF$6TAHRXx4MQMfcxC4wP<(?`Lx0~O@<b(cpT9Xuo?b9?JQCU`gqFsQyRmL814BoxHzp-67Z8HPd*0v*^0?<wYH^=q`H41L1k|27Xsjcan9)YFdW?BP6SD54T5B1!^{Ly8Q-4N(e|kkS$2vg0WKMKzK_*SIjaOD$J7IforMO_4mtc4H{`WHU8;%pT+$cO!N{8$xXW#*^-K?#_p}xpkYm*J05UOw5rCP!&@pR7(XjOavX9@4q>_&8?J4!jhJ44rRh0S`Ht{DvlU=##iIU8B;q?Q<rf=l4-Y89acD9nUlHe?HuUqMqr-=5K$yUL@gzB>bH5Bkgin^Vb+k+7??CRnFSIQ5fKpia_!!Cthd*Gmp9$fGvyhPM9mun47p{L;+IfO&lq<OuS`4D*+(mow}rgsw5~l4OP6m@Y)L6p+Uje12eoeSO6~fm*K?zLgpl)Wft3y;q1<lux-~4qA$0d0S(C`hGh<to+XTqqlICD@aBR&CvuJ_I74D{kB878@eer3l?-KnHTIkobkGwsU`X_lF#9|r^QZoDmcr_9(L<nL4Ji{1;^GBJDdtw^~toF|KeCy<t+sxbcrlBi+!z~EDATB0Ii#XiA==BaY5<=7_tuo04E$a2l*z9_JBJ?6jy^Li|#OYRLm@j%w#Zz67#kFQm&d~6qNF%o*pvxwvJAEt1hJv%K$!*77;hsISq*0=L'
    b'HMeH+qeNX8(=K~=1b6AzpE=V0tMTEyyZQ$yOnb*KnY_BZzoldm5$U@#BFU<UD8B)~9>C(6M0K%|tb*IEk0R^%ofe#5r5K*Tob}!=G;vh%k)o1_nnSczdr=7L8cz0bxW`b&&L4^HbmGCbK1)<sEFt(_;j~~z2;RF$F%1jbF%><OW=(PXu<utlIgT0GwJWgCYnbt0s+MWd*WKTy*5qCp<C<DE5ZZq@jfyHJs3W4tyz9+7FATt<F3j^s^7wRc^XIeUwMFUx1NxE)2^tDR0Sp)oG?w#zpKRf0tkCzYt^4D<eDgOba<p5;<U1h4FVV9G%!NC<?U}6Y(Px)O5$U2KSygyJQ0_LmYh;m~$yrRIwCynvX8Psu@QP{aBm=zTsKPx~E$7E=Z%-4lS#h%^a%9%q=naVIgL3XKPE4Ji%<D2X<=<WQm?p>;FH(OX5??eWm+h`_^%SH%?J}Nh$KdfPDQPH^MvEG3vXaTEBvEEcu|-=Tn@JfFDk$2aF&N24qggc;qS8_kMx`xdVx-zNl8G#(DN(eVQq0>Cki;gLY{ijSl-h`GZBmsJ8$%ly({sM(dFse`ey;>9tnU7-JzsVhL3UiBKKjg(>Tus0I2g(izTbET^sUS{&C~nrr}X_k_-8zf3^D%VE<LII{yy^I$vA#So#1*Vw`hU{c3w@_GuzhPQ9O5Vu8&%Ir6l3zw`;g_o%k^CGw$Jr;RmRWsPXGFg(lg?-q(I_4m_Jr=WVsONhx4bBQj(%toeK0%co=QmsxizDRZlKuTA{xPg`?^Q^i#-tz5Ew_@TtXmF-+FWXB`5dwIkO80@1B;_#C8TypcQbVKz^l8h{5*6Sn8>Lw17;N`pMAebnLieZ(P%iOH)5>PUIuwf?IUFtN($hZP$v=?ouNjPxKA$aGWeU|(1e=uWXZ&D#l&|4!JjYbR+3`i6u1w?pj!-v0*O?%d1qYR9X>iVylmRl~inS1}o6`L8d?RDS+Fyo0HYlZbj@WT<A*l~9CJX>s~e)zE??&Mw7nHOExHOPuTlu$pF?YLk>gh>Pi94NAvw$0np;T8rdH#NyO6PJEnce^B4WxLmVCyt`ZK#C{@DHz7WLPr{-L=!8FH*a-4y}iq`l#&|h66*Jjf)NSXBl=Y5LCS)Hv>~lZWf-y~UYn;~+-~m4yLM-H8d(!4uDg*5LQQn3E=h9VcV6*cZt3%C^p}vI^j*mm;X*?TflVX'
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
    require(t==Q('.87') and ds[3]==Q('.023') and eps==Q('.001876'))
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
    require(leaves==337)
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
    eps=Q('.001876')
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
        b'LRx4!F+o`-Q&}RkLMj1xqVNEJ|NMvn2Vk^cA5WEL462kBHSW-BU=Kp0w_q7c_BGuzr*;4dyKn*9yFlm}1uM0*$OMfP>wDaK2d?(%*WPDsnph84ecVR7XHJ)kdF!)n%B$M$w0BbX9oF*hhi3NFNp+8GI?K>B27#N|)yrDq9M0VwbhbTq$C2yJ#V8Urwc91FYcA@|N;8+E#B@6EO;2Un({{l{bEBtqfC?z}?_OJXjpUJaV^Vr#*mA0M=dn7Y(}!km0qVKYUhUUzx|`BluU2ZwcD*;fW6|rT5s5t1tgW<x1tzw}lu!aBR48`t17_|GDjc+0?$ygvWmcw|wUn!B8AU-TN;WVQRVqaW)Ma8CB~p-}0)P|%00001B9sJx0@f)cMA?u=j8-7hf{LVTP@oc^1yBuW00fGplF_0;D%ML<$_qs@*xMSRb*Uj1><+D+9kSfRsm!1>dNdwD9YmTMuJ#<Bn*fx^Ac%=ZKnXO6h={4>H2@7XNv58YL69`UPgInGBq}ffCZwb(rc$4!06jod)S@IJng9d=^&a_7>6@0@+j&-ayp;MspQrQC`kPZ))X8mBXNTi+>$_x+ZL*U^1v7qIJols3t7xlg+AhfKn-<b4YR1*DQw*ltC}8qtI@ws;P*!T&W}%A6t4Xo5X%Sf3iquBcVz$O2HKM7FHpVrYYf38=D{YcxY}OJ|r5Rca8sE#^?AFPxVFvh)N{VciCYEWetSM__G}5*<wo_!v(yKMB*rm0rSg?l0u+p(&(PLvqv~8-<vRbyuwXL!=s#FP?X3SeNX`0Fqr88|N+ZH2gWkt4D%_@S}2`G#kG+)Ow#VriBG@zMg)oi@yS<k%q(q+9%RHI8Qn>&nj+beHoeV$ZPA+t!9(Ty^hqZq8sO^Hx!tZLPUYFk?t(YD&Lv5O+Kr6jacG-}Fhk&TqCOp|Ptu$l;EYa1rp8j{%7Hrla!w`~zg5wf<dP*!VJM2Ix3YKB@{BSnajvjZ@1-}m?Hd}$*|DXoZTqS{RZOr}*DqS_MBMfED?gJxv{118c&sU%DWF-@4(!f3T^B?*>Pj_x|xb+EN}ZF5wX$)YxyU8dw*;I!7VEsfKwElTG%HrYir+_^4n*05GPxWy)HqSmI-6K2z5+Qo&XX3}DtGb*-FW~^p4^!N#8stS4u?+fQIf}!yy2&S?cKYO)_iKyEZ{r^v&K3fa#b=}k*W37c|v{NfpLZev-tWhyW8zr|bcFADTH#r+~l2TD~SjB6oYn93@%@n^onoCg?l0s7TnAa-ha&xy!YI^I-##?Ug)kckgStqBzrf|qm<J2IcjNCC|BI*79zrMH9Eq!EBX*ovbE*-ktxpP?V>N{CmB95mQwy<)EYRD->^(wO&BG_EhWW<K4T*0Gg<5>)?nUx|`qNJ!w{sInSZpxJ*QyCU1jK^F+Qy5B$d|~)WGYsc<1l^!!zu)cE6Wb><EgT6^5k&+uEy&bL_U?wu66GvNw9A={GEs{qAgHVdE@fefa*dT)Hq1@56>@GROe>*)(yVm_DO%AerX{TgDmv3224v>o%R#LUE{>efz(Fc4Yx()xyc>L(;Z;RNRE$#4m=r{=3Oe1UrcK(W4q1*{Fm)?YN@-%-e&xYaTE&>0xw}x|bik<FmewrM*8}mV60lBC?`|waW{z^q88Mt`a$$>8aKKQ6hMZb;j#32^jv6!P*H&wDTe0sIj`gltn`ZL$&9Gi}iMyC(nDN=c>inXm+t=C|dYF}FB4>JO2uho2k$CAFrn&hlGF+-MUkB9rZCZ_7Bm+Sp#w4+ANjSn(9x>7ekHrmVyP2oy#{&2D@8j{VYsMrYzMZa`x>x43w7^FNVP&!g=FFPHF;G;B$>!&2lrHnZzrS|qsg|N`rbWIESJJx1Z6D6-7QTG->{$&PY+3-?RH>UN^6kFv?3mcwMO4a=#F|LeiZNKpHU7J%{(bv$^?Ge{V$_uyh}JeNlq92Anh_Y0mKJEz43efz8Wu*;w3^v6B5YQ*KZ^gGy?afg0Aj$3`)HIKAz!~f?(kM-=q4Pw1M-}9@D6@F'
        b'!Uuy1i3wyBQCf>BCoY>sqS2fC(YFhfzb#r*tA^o>-KwY}M2d#xE(<N{)XWjeB3e;Yf`RhfrBl~*B&6F3G&bLD{vk0GE`M-8tbjw}9zkLUn9Dw-tFm36dHeOr?<ZMb&328OGi*rP1eF>j!&C8FT`i4`HkP!SS|&xIt)^_+3NuWVV;UxsnMifT$zk8!=Lm3E!Z3`+1#uzOAktV+)S<8%->Yn<>uNSARvS}Dp{1p*LfK1YCbVk?&seq{G5t-;R@IqC+KCl~R&Q+Rr6fg#Es{`_pflsPwTjeM)KRuAtZFOEmG<VWQdp?L3}T7`F$Bb&w9ee-K7Tp=d)xSTPk%l9w}mVE*4!d37`HiEh>A)oG-SrMu4<!b?NV$@X-{~ov~8KRw$){;Y8djzS+Pvof|{{tN|{6H+Z$ACoi@4I8yo&On2-x;Dd+j0UkbiGEseajt@f`mdTm?NUK=G5Z`S3Eh>1|x(W0Y5Y>ZONW}uCX#!50!Y?#J`%-W+?HZSY7Q5#WMjTCASwI<m!N`qq?64D@ni4;{9%}Efk3s6#_VK8PgX3AK$iDH=u!%ay^W@IA@V9}H&&>AU3GBym=HZ-(Fi)2Q(&fS%kN-{#!vUg_VYY>R6He2l7s;etnSIoN`H*!~HEol42*{vxIyvoK!1QDDeY^Yr?sANJ&)`evXCRw6UOD2qrLfX+=8lz&U+M>3IHqo&dHH~9zR+iFO*@-s&R|lR~v{jlwY|X3Zbjb=p#Yu}AD5FBj2o0>2XvW%2Sk)G>jAE-8je`-k#bVPfjg-__ttLV$OEO_?EwM9dEx!8TrYOdWHD!`*EQ_0_)Rin2BC%;AZ6avPLmD)}wA!|-VA__>*I_GRCd*S8Q(>zOELzRABuoX67|VO3mhPu{RMZVul#--M8pf!#Mvbwy&9|IA=IX^Tn!UFIrAsZFYf=>@w#ku&2~lDyQ&ao-?d&wjCNZlfvMMCeOrniOm^D7v1vUttZiy^g5*9_3qaajk84-q>R%$9i8XGj&##2qLO%<(JSYp#GwJSwsVp)Wts%@1Sn>5<e88+Kkt+ZN=mXWm<D%jO%)LU8#C1jKcW}0JWnJP`0Bw9*T#T1yNAtZ@mOiIO#mPs2e1|lh>TC`?Xwrep7u_aR4A}lD@vr(;zHLRIwRtVOXlm%p{)Fzl(lv<ja&9>BQ0>qgpLuzG9BxG4FikkxoFsnwkS*fN}Y9=*8)R1OkQ3%PbQy~j&tyU!2Dp<`yW<wSWNkq+x$zruKv_dgWlEq1pYeHJFvtewP+1e3Qp}yUn?_Szztcjw?gAs_rBB(DoTn2N~?ZZ+s0<ET`zB_e6R(E;x(e8%!ZMj7~ytU-ffx#HSV#HQ@m5`D|qHAVd+<^>8O0Cy26%s059k?d3cb4mWH05-mw6rps47EMn(`y+qv8*##vP%Naf4K_dBk;6Y7=^U?+GJ#Bk27*+61bNsSq1H(9M$4xh_X~&wFO0W+B+n%UEQNw8jXP37Fml5!lhZJsijLZ5R;YDz1O8lt4x|?Fc~y^uAo$DbE#2An%PolWd@4DtZ!|3+jv!ylP1=SZ6W;ka`>y|Hb#9nD2bAyG$k4`YedJ?tkByq6(xuBJUUR(N!T*02dxR^;~&d*hY{(4F;MY^Sg~Rt!3u1NYelu0RI-fPK+I_sO&ZdPH@f6l+ANf9^xVu?HI*V(EM*kfkhGwZw1qNcV$&*<Vq}GxNRug>FpX*%l`*v<GQ^uCXp+%{*$pNwnL?zjmcl_L62e&9G}@9)TE^1W7}lhzrHV~c1ht6TBT8&lvL)szcB+=jb}9>1(#F+_#d*!PjaBByYzs7)DYAT@K6{7T<j=Xd2m>|afr>xPMj#;iD1gwfAAiRgbiALu_kjt>EEoVE8Cz_TMF^ysm5A2GrKU}3{=MtQHYl`|Au1_os%?z|%4-HI<Hldr^EG+de7kbm*j23t#ik2p&}=r^O>C0cqiq`2Nl}+AxleaXMv5rbqS&JiN;Z;7F<F9!Lt4bN+d`TYW#>==O>*HFmn)@<GGs6^wM4><l$#i|mJln-'
        b'=vE!h4x5sc)Y^?Hddc0qy{>MhjorHfS9hhWiHrpbGvf?ZV4=(0WkaZDC6h9YP$YV<CiEtnxVLU)W8B=aZLoK3axE!_Y>e2^x94t>SuJFHXAuos6w;DmG=6;lZ<oS|#toE|86=vLf|>x7i7jMe41H*_ZsrK8I`baqx=NF6kp;HVS|p2N*tJZrDuPgxI5cYPBf$?<v1>N7W4h7MP?CrU5OD)gaU#zi$)F&On36uPGX706_M7bCSfB0MH2JLB*paPC>H^3CB?3?-29x!!UDpvpRJK&2jMT)XT<MbSuHxJ6xvdz%4_H<yC69f)-MMWAg*lg|W~?O@3}U7fNng3&IhFUvUaat?uLLLI@~Qax`uO!vaSba*cTT%v69s~)TLNM$Mo~L$^)sFRb8j2qdD>#IP%_vnCxrfHA=2-!uMfhP8^Tm6E>XG{Y<0WH5(-I4GcjhFlRL08oH?@nPd1^>QQMzs&MGBkQ5Hi|<#ArCeERn|_I6Y}eP>Q1%Eb<uGNMx?NM$^cg`u32H{%P8x7%}sQ$=<5_ppXn?{0rvmi%kYd8W#Zu&gSgN>(J%SuJ9<Nn)m9VHyo%Mx$()*bHj|u+eDLHL_W@C6+O)Sv8WXN-UaY(+HWS%oYrm`Q5ggD49l*nX48FEY+=+NRt=ih{<eV)N31B_imEa54!!&DHBbPZL+y0M5(p~Tnj<B@89#A(*6p}lj2y&h%a4#TJiknSk1C(``ol!Ri=g#!ZnJjo9Sz|woSBQw~)#ka-H?hHC9z^n^SKiswl3rkdt_s(`;&K8CFRc^Sdi-P^B`qQqdIiTe8v;E6&>$bNTCTlE95^v8iDwsI;b|(l+e)-M21oT({$wzdZ4>*|L|vob5czV3%lB?`?UbY@0@zMvK@Na=WGq3N*GYZA?!sE>(m6(r<30TN5lA)oVu0f2Ve<dh4(dKsFf>F%d}^H|P29YLTU55w$5S$)UV+t73^TUCy<#bksLZ*~|sq(={1OWGJ*oqgaiPoil=q_FHc?aL8qWP=y##B;pIio-^WcgzGLv=HKIQVlifC+q9QAAem&^-(A)=N?Emt+Z%Xd6Zj^`$uy_@?!!6$+$4+{Cw%z)zqx*>G-{SkzTjmH$W0<k%_wP1)M*Fp{x9*f%W2`j>W>xCzYmk|@&6Z|{_gpId4GBFOdW?*I%Q7sWV0b5{Ab@RSovjndnyODCNJN(Pf*qnihW^;l0_h)7Dh>rH#XL~Rn-^;lVfNfd#$x=CdS0ddew6)u~%UpvZZXRvb@o*;cZsUw%V}D87UMg_T^7!ZFTkI###5%pEbgrk9s`AC6$27XrYebH4I4FU0*&^AVAn`Q!T70#!F^a*^O8xnI&#{+a6mLx9WAVol=$aQh927#8+b3Qo9uehNO_iNEph2)?!ZDNJtu+GMSlJttRWIt1+DgTG=&-*7IBq_UzWPWhqh&BPOF*+M{D_Ot5NgSf`PjwYD3e>oT@2trmfl&1+n~cWYi&%NVVx7tebe`5V=St&-BDDf{_q?^&jaa^%RLzw57P7nV9?gi|YjK6jF--NA<Y)}IM@HHHY9l2f$9Zqn1pEeTcg>#xjjis4wA5rD)Hlcq?5;L9g7yWC=hZQ7N+x{~%v3aLyu-*h?G));bbVU~cZtPu>2NtLTS)2$bMc5UAuJODKgNb}qalu<@-rWmPg^4;1Jkd12Fl1h8rlA<jT)`nsUj$Fd!<v^ndbskt^LIHu6sK`uK6?Wr-f?q7w1n0EDfU+GWWD>F#qFpg(Nu2pJ!-@nvWRPTu1I)Uzh%E+;n4&2^FTNYg1!KvZI?6RMS(>$rXwi#Bv09?rMzyy#+J<xqk!@8gSzx1R%6|F8Nci>7E#12<QqRkh$+XoIG*U%IO{gVpEU`vv)v+sC=7hBgGDajslO#2pyGw>rrrQk8T!t%5y>Us(7DI?rp7$h^j3-$D)V-vd!b{XBz{^94D8rs)$imc;Ti(tQCQ_df^SR~-ZH;ZO;=11&waH9vSu(cLX4*lkV`XXkxX;dUNfhc*M70?zf_1U-flnIA;)7Jd'
        b'`KMd3>M2Dg;nL^ozKVdf@r1cL=r-IWv@1l9%$OrJn2lb_hLH+YoqL=-WT~PuGC>4YP(^K&qK&CYjS9?TP|dBB8K|mkD+2kU*-JlNU79p%H^=Y3{n%-fHA=}viL7f4XpO!t%-Sl%TScTxQLT!Y*hYx9D;74%SjN^Bb6dC0V1z*(Q1;4D&UvVVvBQUN^Y5=mycHggEdH&7t>R*9At`O9nW>>NET*E<BDQVT+h=8JX_!@7Git`uG|eGo*;_GY8Cz9qD=C<pTUfMPZ6TylYfEO3f`ubC*4ag(wkB_E#&k7PD3T?qwo6uNq_&MksWM{>t+dpZ?zm}|nUu`RQ&DW%AhD>n3M!3lsWG#8X;#h9+OX8vdo!nzB^r+Qa}zWbk(xy{Mx~97wHA!qC18@5{OgiaENqy>+u*gjB+30-s*x+pjWFwy|1RMKAs9}Ywh~oI@|;A9(B+fsofRg7%WX&Jj`Qyg#@jJ!RK+%{8jZARwHBF+VGu$hsLe!;nk(^ZwoJ7oSwvUKTdI4ny=Q^1x4$m395?yqZsO8#-ON~@ER<CQ9}(2|xtgneC6;$+c48D;Hd@VF%lvsfy3I!4eb}w%O=SqQLeaPL-uHI<a^<%4v~5ikme87p(X3lDCb3Ic)RrFWZp$WVrhsAyNd#^CsRh~ouZj-uaz9)&K%yx%64DDRZET7(+9J|5ZG=sgvRWp!v8kF>m|12*6ErBTRzJP1%QH2wq{fu75?0DK){QjSEn_jVrb4B((P(QmlVe+IHDcD^;_4xq#w)vVi~V)dzAYV+(<rhO*ZN(HyR8ha>$jE6Fxp0@n*3_yl9rO1%*BXC#wJQjuDDXBsVRdtn?*7osl-p7^LQ;0DUzkAl4L23eXeGUR@kYMme!=wX4zT^B4kmjsZ3(TX=Gb$ZAQ~%+AVDxVQC9eXdt9vm%6%SLaD7o8JL-|g`$>IMBlDiwJ9|gP@58MY;0II(pb%w#I0nRjcuycgC?aVMkR?#B3Pw?lQ0+pmXfxOs+9>zNu^CivlcWVYGjjU7%b5iQCXJ7sTQqmP$Fi<s0}M3#1=7aqiVEm77E*HhA1^{O_@ezY+B8xO|khipYXdM$myk;vr{z#VOG$!zgh0q+j&_g#bg581IvR0ENmh_SqdO5Q%>=oT8mNhw`xVU&}ua;OBGnuZ=80_@4cOGG+TE#w24XG%(>WwCeT*ZWopfo%)*;dn`pAJqQ<mIqM4#LENZsfVyos0wQV*dYL&LgTP<YTYb|I^h*q-mxe6*ad+W9B>Uz}kCMCPK8r0R%=6&auY9874+m_00Oii$wud=#vtC3I@ySiIb8fwPO48^H!ddF#vs4GOOLekXQOj;xcBryt+A|Dg=nFcZ{`|p5gO&fH7#Fd5&(2NCv@MKy&{r={?@a;VOH0M};HGr~2V!>cfjDd4wZ6!&eA~van8rCtYY_m<PC4GJOp(VY$wTwkYM!z#x6KzGFb%K#?MNF>u>(|ciD-|%4LYmn|QJ1{!rYjP}nX59kEo@6-tP)*GD``Rkgs4=c7$`*9zQ;?**h7eFL*W{daHTIU87h&TjJbXM_k8bu+YeaTb&NRrU3pDf-cB(>t5J#y3T0_h3Ys2%wdx8O%2BCht@qEDo7JmPWHDw_I&1HqVTm(o8f3v+Y}Sm*W~$jiTQTfzw%C54gOr#MX6a{8agzVNm-lB#YzOz>$HqK?-R<!V`Tu;&8W}QY3?Yt&U2;kMVRNLP#14>T|7UPA5Y&LA#qY!Js+XoGYAXE7e;G^XzplRg?>W6#hxUIuWSao&hw%bF09Fz~Gf2XO|7l3O1sC8+`h-|+66|gNZd*3@-_7TX#v*?-m9<5*D{N4sHEdcac<vteX2pzH0n`Aj77(c<HOqgdSV!H?I|mvG2#it(Ee?aQ$_yC4o3O@{pwG+;yOLz38&25S?i2$A2nerrX;RX&SFKqA^X`@!h(S=C6hs^dPu2u5*Un<)tc<M686ae{CGvNvUbkrbPu+^Ytu3LlHJC&=Qyyu6X5vq30s06l-wBl#F7^RNNtpb!hHhpo'
        b'TVLEU%ctOPC>S821(E_Y1Oil_^qI~>C-Lh)ob||f!!3m6)XZdnC=o&i=43`e`)$(0uDN2y%sZ>CV#-+BG;OGai%F)oEin$#K$IR{WKtZx%^sA#6LTl|+$Ks=ZWV%08nEAK0;Izl%v;A3oTsjWsDmOA+Y1#vQLz{yY<D<Fp<2~wN1lFrm%pAhh0@^cg$vZMiy|^;FqBCKYT6@Y8);!LnMTs3+NjowY^(k9y1`peTT~vbGjiJ&TWVIStkT=>S8ENEQLQRpjl$BgB0XJ}S6Q;<*_f+D+Rc`|+)A4*Gfig9)s{?@(%7LTWlK{svlAgLwhUFZ%G*~mYs;jFiY<zSVKAjW)!L(Fu$Hndh?vDCDQjCsro^nuiZIbyQdu^QA%>A;gbK=2GL}({rlN{9QllG1sw)~ZYc^J6X=}o}HIh>sYcpChSv0-7t7B<oRPK##vOV%^uQXd;-V^)0g*_<BO^sT%tVwOCLdx4p`g0qs%VjpQhT4-F$*rQ<wHraCi&xWYlt#pA);2~o*w`(LO{&8h%L=nf)_T&r3uS8}wl*i7()~|%-fsNud5dZ^n5#0j3_dNZt&}KjUEHS9P&+KscTU%7Eri;cTN*Wrt$pv4?e0_ww$jFuwgmu!kt9KN4P3C|7T8>}RW8+6XiLlsv1?k%rJ_Jen`WMKHr<k%x7#@}ubh0IOIObGPbNu;VdlnTF4oCA3E8G5mepqSywdYV!A)wWXuR&BrJatgT1~XrT((KW-p**dG}ve;LMZ@Z0Hm0UCApGg<(;rBc`G-s913T)Gpw6!Lc0`pPSR|vvUZcLBQaa1&S`40v*p&vh@i8ZNry2^tR%z@LO`rkBBSTd&wb}xZP4;#9SW9KUJNhZx>^-qtWA%8{``qO=jovAJ!-9OXTGjv?uOSc;=3&2Zt%I3H6Cu`9PZlDlNL7GRVep$X3-_S7#WckCv1|!att6;K@u#QTehoQ*T**T6xx36%A2M!4P+%@5hgN1vr-2Y5rl?Yj+p4=rUfasm1gOcJF#k8QMzevBDNZoV%uWWn;fo~ix#bkHqRlBOwt`~y42Z3t2dU{H9|&>5tD6mRdPzUOIX$|GSM>GF|1ZahN{L$r`xTl!A#hKd~|BYZB;B=<85@*2G(SX)J;_lu5)eO&URL!OC+dySBH{Jg@ShR;|_L@OB9hAG@hNL{@JiH998kaRe;FIAgHEqaP-gY<UeHgS80B=+3#LrwvzhPbh3!dwid-~BVe0Ns<KIer1uSw0MN1;8=0+>MgP8J!}Smmq(Kl@Fv#*=?!Ru!!UttRfEGdbgn(wO9JUbs=zc+llX7&B!Wn;m0(%A$Pt=kMbAWf-I$P=)Ii&wN-4Zjhe<zu#zJW&ekk72A=&*|*c{X7z%u{V8uCVQ@Vryw;EVfCDLo}b%Y~&@SKw5u#Zk9;1RP(k4VIvb`@P)7@bLNJUGX_e?I>3aD75AR#0Lv*j3J(o0Hu)fs<`nMyra?dh;~@i)fDrD$=e4Yo`|>{@xARNoD|)?h@V+D0KTkZ~%>$yo$pEPcA5tE~gu|b1p%bS5QtT<BOFxf{F_J*ZP7q)R=h7NONK?%?9Uw$EKMv^4jU^ENLV2dgN}d6TPZQvNC+ry{SV@QtL_m-UL=9d~J-q@nFd)WGO>&&g?i-NOn4|~`AWR_10T@Dkg&D0)rrt}rs4;oe_q%yN9H}f(lYIGgwA09;vmY&;W#_qg@?u(;{meH{CLJ?Z+a26=TSnT;VvipsIvaK+W95>lDk@16s6vSxG_fOdvu@Gc;<A+6>XJ-?6oJ<;&NqS*0H8w|RSnyNIM<hsEK&+6M%Yn;xk*W*YAv?5sjlJMF==@09n&VtX5wqR7A9jW4U$$i%3)Z^V8t`)l=+nJIM}MZ#n}$d%h$fUYhGzGTM4A7VoF(?h&tGH*7CjYp4>WT#Nu(?MygiSG-*a{sAU<a61u?8<(t-1jFYT`mKu#{81X#y-)89BC5)A<t>)}*O<AH;l}wgUf`yvWGXq9RT8$RbYKn!Ww$}HR>o2`}*o<N=sH)2*f=Oml'
        b'uu{mN6j4}JM9qz~mQ2)vSxFU)8KyQiu_i=5pNnmM=J_#9EV7Etkw)2UsVYseuwC7VsU{;P(Mw|5G>~t;H$|4D(IHbUVxN1AAfsBNY?`sFNm?rvt%^vHv1B5&%rj$sw=|~JcU_T&*x0Q*UAku%N5pc@O`^`@y5!umy5-r+ZdwypN;}=TuPv6z&}7G=LEOOOsa}jY>$JlqIad*Q>S9WVsYZ1*UOq7K4q98fQzd7;tS_6-Ik#ALl-30b!&0X&aEAaHBG2>P*s#-xdL=#84dvlEcMf}b#W|fqLk0{<0Z0c@LbGi~4^pedmE#EwOg?23d{5o@v+UW{KNEe2QV{=H@eX#>n1qn}gbYXl;{s0@3`Q!Tps);&Vm{^s`P{&rYAsjWZ;Nj<MXZFBWZJ7@PrW-YdhW&5sk2O2O6%#Xq-?<VbeCOrx1DoZD<>{Y6~@cAa+=O}j}JND!-<@AXQ)<qpZGs>{_ex`%LV#1S%ZV_%Cg7^n#(7NpD!Q-{M#^KfU6W%0+C=bfmvBUK6iA11Yz%Y05sc1i9I8Ja+NSK3!9klX{fV7oZ;NBbCJk<o?&Zx@rYnpYUrP-&pqtRexGkL@sdce6p}$fNJL>GfP7(4o-%O_X4)~8Ai+u`s3APJ<(4pGBdm}<II5mo4N82ul|(&d6h2bLh*pTn1ccTr+D0>;XWi(kb!@CfB#K01O|ugjTf1&XvQ{;tS5isc_W<KPq3<P0v$|6@0g}Hcd*1Wsw)>%so~NvasF>9H*$oX^xfJrx?jB`rs&=nLtbz*6LXKK1)W^rKG;PH-bd43cMP(rv6)nrO&^|hSr#Y|NQB5Z1Z+8!#Q#*VH?%WHZR5LBPDoC<9N>qO?Pl&&d=bB*=A_>oIs@L(CO@}WIqR7kErtSeIfN3EhH6mc+4~t~PVDB>&+a@#dB^e6&wnODgGxFPhe!JAIvsS?Aw?=GBVX>@iHWoE4Wg9J!)tO9Wwk4RcX$+NPG;3*T8roVYn;S~iO;M4tCM43$C8AdD=T5Giwz0c8*_q}gb2XNWN6})gX70MRVyapbOnq_X?!K#@xmyx~s4P1Sv0$OlrQC8<<GJ(a&(Ejdi(5F3g$t;jRQ<k2<4Hj7c0f3RleZB_nudlJ87%^Wo+(mrF$NwQ^YeWX-Y)GxGK44c=t^H~qt#QVB0&-$hS8?e3-#C!%_`>EMYaCzwssa}dj~<OvRcbaWm=L%$bH?uXPI#3M53!Q(z9&|7Lukmv095Irqd;t#=BuM&1gl6WFx!$uQp_YiEK!;Wm#uidtv1EZnIX<TWzvZL>i6w+@#i;MpIj3UTb2yVo0k;*RI}}(!kY?My*AoeKk*ajH<$lHEfd#*+CH_Y=uN*Ai?FA40(VM)=33g0v1Hl8ED$G6^*&__2$@dAc~L_fH8vwi91RNqN0!2HmZ~+K-j(A^FJK5yv3+0i7OS|(WYxf7}Q+plWbNK<2PFm&hI0ZX>V<|Ic%q$%^4z6G*&T<392%ZO4QeOcD7rd{(0!BcWe%<nXE}#S!InQ5<RwDl`*;G_bDW@p)7mr*QRi}w$&JeX$_WXEhm{Ob*l3!xUja^R<tJiZdGEoiq<w*XskvmjT>518$&e#LP-xN8a>ult+CN*<+kOURxp*SVNH##WVWE8b5+emMyzeZ+>Mf?%CBj+4M~lxnKgd4)$@H}da_k)N%f<!HYq<?Fy(6u{F`dbtjASJXKSoGJF<?V*gD%&ZL+7FI?O4)_iW`|Y|0DEpQx>e<Y(pN9>d7TTgwGGJYgy<A@^)C0z_mYMMind#v?s$?nxrUnfhn*%MT!=P*@BeHYm@_v1PWd=R1c|^6a@d(<^dfc3d)yK=aHhV0E*^Dk|j%mN(edx@@OL@-?k_#ey4UiUQ&l9@FYfU$m4$K<wDg%QIQra#!BDx?-_xG_Xob6tx8+wA#|vt#9XRg3^1n#*EPxS%k4B&tR-~o$}jwZDsoH#6&{ZouDHXqF&^?TAiT9siSU1T0HsZ3sPS>xDOGFM0ZGD`DNM<j<iKWh!C?4l(e*yWm4KjX)JA%'
        b'Oq#73p{xj5lSO1nv8I6;1)6J9Wt$dgQuBfGc^0tB+hu)AQmVTuHVNi-rIwJ`rFp3xs&*v0meiY6ZETgci!>NDCfi!>wNA)vhBFmnY$mfUYHemog0JG+mf0kWQd+XbY?jkYW_#ePs>ai`)mu$9Q&@$1(Xl%fJu)f%>$NH2Y*e;cr_6woun87IK~VaI!v0}Q@{<@D$@9yxOU{>OwNtXG*+Vp$+pVg?$gA_Z)uFL%GEtUPGO$xJTNCBYl8}<K6s%^I9Xj^qn5H!;B3Ue~mU%ZcGPaQ>kdthqDXf@*ZLJ$nM%tqiTGKS6YE`t%D`^z{VzyNmFq=tD`{`a<QRYdjRjD$@R%%vJwPu!LnYPknR!d_=wHp<gqFM}yk$zuYuP?848pgLbnh3HeEKttSN8VgQx*1@0**d;|E=}uw%Auy%DOe~1!eUin2%t;1GJuRf8Xq~3y|CA910P0KC_(bTSS*%MS~F!UOL6FcXu@L&4HGh=V-^dQr*yTDDrQ+Y<34kn9m|;nKrm$KY1FxXQ1OR$btHGEHc7tHNvxk)<jSJR9RSEEnFFJI{_|lNPruH?))3?pd%fKtNh3yG<BKUQ$3D7|)Wiu9r%AU=xL9IhWh*Gou1Sr~CFhP3W?Q+T_HF9&?;<VSw<wUEWP|pJgriSYJG0Cod5%JU<xn-11z3>^x@xJFm3{4wQDtU)=VnW5UUub^6l&SEXhns#6D_eVS+r~|WlLtF+7`0KwnHgrv#RgB^IJ7rDOIv2Z9duGdvjwa-eZ=^57aw%W^T40EZcNxZKyOB`&O<R65C|b(SoZrHEdKVTC;q!8Q7Q2cA#4!HYHta%_9DiR3?p7p7VB>S1gjA*`p!jJ+%3SWY%odVQ493mJ<q<M%dcWQBpONX`vD<(A#Mkw5+YN-f>-*=gy^hn-#Ri{bZ`@&z;Q3mW_TZvY5te=XUbn6&st9T384%7$js15?G{4*;{bS^|)5|b}%H=nk{Fu9$U>!j~6TyHd8dMrekdyV7E^yuT5)3rB=YLCedXS29ql)vr`iV3{zugz1z#!+2^$1DXb3}L|)RWg25z_LPvb5C{f1JP!j?CZen-3-snQY?zukenuvxY0T3DEc>8X9Xgb!oWHEpo9CTxBDebd^rOpX80z^?@i5WBU*pl8{teCM15P3HwZk!91x`|NK8;ZdW8iZbpqjvRAM52|pb2DnNhRLz{Z^}d5C`c(JL4WGVWB8L<BlTb%hOAR<OwE;mvYMo<w5(Z_XogZlGg6e^bBZR-4T)mbl-j1$TMF~PJfrg>{L9kYFP?n&8S2=Pw0`F8wn?#rX)6mtwhf}$8THG%S3#%S&E=UQqR|(o+?pbpq$Ji-#kKw(ZnpByw(mHUg|%lmh-oPDy*#X0W@%Yr8%j%2V?ecRO|of=Hnjw5SZdIvike!qp7p|JmeyINn#?8=wy3sRS({O-1gmDPviGnDNVKJjwoM^RLG75l=4`JDUSd~eRr68Ue7d_<O~%IwL=sFb1y*w@F^r5sYc$bVt(1*JzFxn?_czOA@$pcTAsEIZ2z4N4RAF;ULv!8msP>n?-tzUO?VfrlNQi`hfRxbULnZ}k3m3M))%~PDa^)x`@9z)z{&_t^?JCbLkXRnu1Xd9Rf|4qQOI3lfA*(T{YK=7&Bu1KRT-#kL84T5HL%Wk{yyDs%(!B25@2y-#vQ%Z6Yx&c@E%JD6eB<RB)|<%lO!Fl&DHB?aM~i1dV_kD*TDp4kq5dti?~a7FwM%AF&`;NXAgY1l90@HVv)?QF=LB!$-ntC}R@_9}O*W8IVvQ?9D{c3kEo&Qo?YCarH$eQ1@^2;-+TSh)Z6;Y=JelU*%;)pNF;+4NL}Y!+aAt(%qKt?H#9Ct3wT&#6$uc(4r7an?Eg7{~+M8_D7DGVNNX@HbR;;C!ty*KFI<w2IVw+gAeE8;YDn<s|Ar}}_F(F*G164v%F1V(onj6H-<i51U8)-lb+lolVkOhFITNuTVH7al(Q@Bk9ghFlVV8%$#WH<qk$h=2m`nGb}=WdC<$6BiHa+h<8'
        b'PxZHc?Y7;lD+byurlv7TYG6w>lq%VY4VxM*X-Z2g5n@b=ZAddiMp_L=;{Q)yopx%!#@#m58ZcTdG9K+aG}=ll9UJmy^4mX_!0T+;5U~Yp)HNlwHEsIeO7O8v+ACT$vo^A9Kun=BT7Om6)h5bSt1QW8Rkc8?AZ+!H!+v?<US#t}WV2<e#@T6@Ry8)QZEB{<Gbo5HmA2B@D{6(YTM}&vYeQ^SX3Zv1wJ>FEtx2_JqcU3nt%VBNTEc43*&9i++d`UZ*<yldeedhWbjoa5Cd9B+w#8azn^}gesS>S|ZCO#0F=Cr)%~7;Wfwr`^MwjKcYZ<8<Z!OI;Xsp7vH5IX2R@Bx)+7nD$6<Ji(t3zZ~meXdFZ7dU7{~U~CWT+IaV6AIbn<!;qL@8~SBWg8etL^eU2vWAptlJi}GQ6*i<!ctz8m(hk*fkq8jLM4sD{cX?dA8t@s}^8eUv0UiHIq~^n%V}Y*xA=9^o?|@Z!v3TR{VCFO+~ULnvIOqDWs&fCO{QU7R@bUu-R)hWUwWMQ)Eq1QfoCfPk81l@pcp`TV`*Myz&A>nzb=lO0k~ZWf)eLY@m?Uwk@KWS(UMcV_L?>){?4fj1ZLDXqpN$R?Uk_Z5gbh&>|Sxw%Dv})>|tLHl*4sP|Q+WYa4B%s*6%>Y9noe+StWWWX5Ht)mqZpDr`p7GTAhtqheE5FwKpl8AEKDq-rIM%GtJ7)+wxtZ2_$Y*1cug)fF_Q7R5wrhMI#KEgK<d)LM%}D+Qp^6oW%#sMIziMX<uks+(o2L`Kb|%ShP>Z5S+=reaYb(rmR>Hq~QoC@nQ)n#zn;8ErO7PUo^)*|6Ge4Mu&n%|(yZYnevPN@BGwO^j<BRFx$Zl2c@{Y*+jH?;(nM{@wZLb3#J3U{CM$?)>BV_igr?KeFh>jj~wLR+CuP4O<q28ybqKVpeHsjrrQHXelv>h=UQ8iqN%5Q3Yt$G@8vaRMj<1jTVifikQ%`qBLk_wv1L&V_Fk4V^YeEqNufmtuorg6-yG(S~jt^N?C12)X0Ly)NNjEb!|x7Wwb1^L9EJKYf{z{NX({FY>^VSR!v%rnu$#|G+5Nlvr?IpXlOLbl8QE=G;1?ijM&tMtz?>Lwhda+No;0qsuiNyTWz$ll-USY)C$=4<RJ``Y}s3Fs5Na`DQ0~9-hP+AE!F|n+iRO>wMDTIe_c)d>$a0nmZ2?4Xx2hsZ0l(%qibz3GYz(=(pI!-Qn4FUZLtu|wR^g=HcMnEg)JGY7A;2GM${WotCh`Utr&wMRG5`S6{Nz;2{AO(+DxR)k*twoYNXhfMp7h-ks?uTEJJQ>t;vaLHLwYzW@1v5i4ru{Hqeneo#)?&e2-wO0(4N*4K{{|hdp}di){5~AgZ}VqSIAe$@0mqI+|IFOC~I)rjps4Fd}KR(=Dc`X_}*I(Y7VAtTtj`h_aN)l!m0X)g;v-jin5cCMcGQZH*LZw25qrNhK6vwveU~WV2-oRbn+jVzE?YG4Z=gEiq=Ps!d8H)JntK9P`f+=9P(sn@qKaTC|MIX0?XZG}CD<sJ;2byv0SaZJC6!V#QzSYv3V+`Dk%Je$#TxmQFMApPOY!dOeRW%TozyscB^j#ub^VmA2WG+ZiIZV5S8#`DSgo17@Qsu&f%fs~c4TYc^VKiWr$TY}5(@w#=hx?{=}gS}SXHiX?*;&6{Fop|VEQ&0@4sjj6J#YLTlnwyeQzw1q?#%1Nby#kOr55*t!s7Ro^yLu%MM{n?G}l%=VbG%2)djil0JWg2Y|wvAS8DrH18*()WAV>Pxmjhe}|i$$+@ZMHFJ+a-xIYBnojY}p#r%&nxR$~Hi@rLFm)c9oh{wNq$q64=eAn^v_JGGRo-+fbQONlA%llx&#RDWs;E2CZV+D$4~$jkYw+uvDZpjg7H;uGUD@wwV;nQ&!Dwm6lnnMx<g5z3S@)vt?~f8Y5#<8X{X7n^Q|OHD=UP75_iyxX;hq{CBD0wxk#+k%|H<4U#s+jZ=R2@wV}$QMU`F=XBVuSZb^r=e^~mp3W_Ea`KCASv5x5'
        b'-d>yjH^IE_*-TT}(59xt<%a~Q652@Er7W>aWVT3brA?JeYy9bQ)mHy9|1cgkg)+lRs<3NSq*RP#w8~{Qg%u{+VQhtkVuciymdZrZN)o7IOq!(9n`pBbn`<&M)U4T5sf{g`YHLQZwVOzdpek0|P|9otZGuL`q)2IrD5O(t*3z=3mat1!t)`ZvDmF}7CYcizS(LQUrkZOew$v$YM6*z>i)u?*uzpMqV%U+YSgmE7EY_u#8!HiNTN(w55tV^LnYCkWzcf2ynwHtMjcPTmCa4*cHWg-!vrx@{%=zxkDMIv|oQ$?jWvXp4nyY4J(InPWEVEKlK`<oRtkIa%lA<=EY_z0nYD8-iCXme%(kxb+M3P|<tcz%t+EJFRlNQog)tVYjCT5dH)X|euRiu*$(^(?e)+kLZ%L6i!vu!p>OKnKjvr>wi8ckx-CfQSJF_JZASz~E2B%-mPVAim+Y@1STT9YL;sja5MBC=~qv{7mVEwW9D*vghzwzjg^+L@U`*-V;h&9SOlBGgL_V<oJVn%QPkWi5>)WLc{W#@kvO1!UV}QEXZ&6IvEqNNi@<)X}k;Et=5QOK7axl2dG%CPvvtrij~7RgzVk8(7;$*|TPvHa1n0Vn&-WWi_@WqhT`16qS>07GW%iqNb6hWVXzvD+aV?NH)<?nW)8R)EjFS*v+anO2k_w8(P~dB*|+nh=EqjDW#Q}LWOBEi4?VkOHe@<{`0cUHZ;>F$|TmJw$TNIWW}1wVIyf~t&$Clsa7KqRFN$!Hp!UOTE^DJRS~tUC25r;(<>@6iBlTJh|NVUHndw}pdgcJVQFJbOHorzO|wf2H5gk3jVvn_Bv!Px%Er_-(w0^$7DE=MNhs7|DYk=Z(Ak316frW{g%z!qnQF}2X-u|&nQT>-4Q8y$*p;!Q(<O}vQ!SCKwXl{<TV`t$CbpS2wN#eO!6maan5bza%}ER!QMFjKrKV7*P*Ph$tR~4?ie;c?)G}GIwG}M2n6la{R!x$$2G}D+nkx!6Vr?c&vaG_ktt?w0O^VW+V`|3K(%BkmL?|c<+N*7}$*^eEV3SgV6GmfYtXkV`lORF1S`D*OZ7r#-Q~{bOB9>|-wUVt<43#LVN{ei5u?z}rvuPzGS&TMnlCVvslO!`6B(&QWX0vInO2R{GVr?dk8B0x=rHW=1YBCkHQKg9`EkQI!$t{-AvL;QUtisKjw3TBT#b(191T2YAWW`dXVv@lXO9s(oh_hP6VP;vaQ*9;`nlvSBTG=*=S*;OMMTKTXEM;tqHE7fXHA!PwfwY>*Nt#<EQM5^xjM$oLG@)44tXZtE%UM>?fXK+iv|1BmN~NYIsUjJzBUK{=t*K2iC{mkCD=|rtW@|DHsWyvR#fv4AO^sl+ErupV7&Wn03bmtFv2A4vX`>R-u*9<!fvXuxC6r-o)fALeA&Vs@%x#)XkkO~k-Lq0=)YVfOR7*@2)ku^{m=aA(CK$0$+Qc(aHj`~+rUp>fjatT{*cQuLO16b<OK7D=)r=(6X{JhQEsShaYL;SUl?!AOX{j3vTMClYw$#?KL2GLvNfE7ti3?S08cAB#2pVZ?NlBK`5w$X=(j!FCWM;`GCe@PBY;CZblBB{SwnmX6(UK{s!&us}tc8k^l(l5jYg;reSfttvSha$-lq+hI^`RGHwUsrDz%7|%TT-@C+6;}V)+t7!Y$P_uk*g+IG>F!1O)6O1V<oLcY-%iRV_I2cNi5Ap5+stAX{57LMoeXFp{ZD=2!gVb*r*v%MJceeX^L$cjY}HVHBwm{Bo&q_%Af|x8)8~0(GZr|Yi(IpOe9v=g{7cYYGEw0#YmMUNfD`~Vj65TnMx}PVv9>^Wo@FFi7;)8874_&%O)t;+Y;F=t5R92*=!47vP!UN1*oZ-EYxacA|h;>OH&$2RxD(KXw{fjYf@rLW>pF%g<@G-W+Y2SER4e2C8Ws^k*29On3heGG}WPtNMdC*VAC<7u+gcerpmICYZ)zrGi?<yLdZ7RRLrUXOKVDPHASinwJ9<-O-7{5lV-xPS!!W5BuSD@'
        b'vu0$Q5U?o(BNdS()Wb0(7Bmc5Y_i)WlR&XyF_>VaEQyUM$fGEmN>gl>O>MP}C~cMoB3PA~l(J0Gh-6@eln{oaZM3ZvXc;w{ZIshCnNmY3w%cSPW->v80@GMc1ci#VrL=`;Rgl#wY*zj{D3U3fBBBMBn_)47QxZmHj0}ac6Jii(L53tFCK8OL1rteFnr3B_QDLzvSXiNnqas+@5tKkfMk%0#+A0iV7B-Vv5`r;kh{OyHm5ME-tf7pz#^W}n3sWKms?$=*NL1R$u_o1u#%g0$+g4LCt%Vy=TT4wERVYRXD9wmAkgZCAsSUIxV_G!G(QH}`7LziPR*FKCM4^d`Wra&6l4}f^iW@RZHj52OO+sR7QAV<x24vP$hQ^I5Y_!vA7zvs*q9WF<B$%3u5u|9OP-;;zQi@1vBoSE@Mm8mZtXQcQk}^_;jMikPQ&KZ5!eXYPStW|HOsyJi2#SiewpL8qNG%nJv9_j=?bzFNlnQ|&mZG&JP>f_!%&A1vQL8gZh}NRTqFJDeHXA4uw6w7sNsLUHtRYg8Ff7V8vXok&l4TPZ6j6f6lw&lIq^zYh5J_O7irO^^S|TkGjbt^nTEv!&Y#OMR6-GAJXsISPW+oLICNc~pv7j`=6(m%fA}NU|O{T?77|kI{NYhCq)JBOSj5bnI6`7-9mJ>~tF_SXDv6_j5EhG?>VnG`umIRcckqQWs!Hj_zHd4@-#e`uNB-x3wk+7pQr8Gpw!AuRMBO@`1A{2^gh%m||W+Eh%5K{(Bl4deCB+-$QV`L2&HnLQStj$@FYQ?f>jbzo0sadjG*=ZXzTNX(HEJFg?H8LQUG+H5;q}o5zxu%xPCAQS9kqahT&26cW)XKzyDMKh$Nj4>^sx6rkqEy>jHDeoS){_*%)<am*j7k?fB22{;M5HAwpPY3im6?(@W@}}cCM8naBx06}8dg~#+cicu+X4utq9W9`*0o`!n_Cv!V@xQb%?+&;Rw#<pkw(QNMOq4rV{H+rHpNhysy5VZsWqh9BT)rOrkSA$Q&3eJNu)HJOs#4oP?p%+V%aG*ZH;VXBE==Pjcl7yvlKQ{ZB0_!WD-(~3rSR1w$_!cFq#c%G@24xnN*P5EJYZV1jezW1%X;b)u`DuBGW9RWRn)lMKmf}p@}ltO%;TxG7@PDX|<9qM%IZmZK$<UDMZ;UF|<oEL6q2}F_T(~&4jaJqGC#9&z*8a*2`K&g9OQ1DvC%(+NBy{3P~9$B-$D%sFqY&N-T`mHsxuItL?4KQAUW?EES}pf<&@HZ6>PPwWVbqM??L&*=YM4tbuH(+N=BPl51;HV=awlqC+L7#hR-tEii~Igvm5oYi44$HASitS&Ams6v?70N?Q~ux0<cZl18!<DTys)nOa4mAzLK{jjY;Ljk7k<V6CW#tz|}%X|&YM7}_>5FTL9qw5>)pHmp-ogpxKzvWnTOY|CIQTG6dZNj92^3Q)!(#T63FnKLwMX4_>n*3F4##VZjdO^FOvX>Elt*p_XxQL#drvtw4<Hls33DxxrvwkmA>|DLa5tZZ7u5gS%4qA&jSw<1C_G?Q6vC9$;ARMTXMl&TWRVM%6IV^LU;l1dg}jc6*$vn(2It76$nwMNLzTN;gRipvPJ+cwf{XsS?&Nr_n~HYCtlZJRZfm24?u+eFc9lCqRBLKarGOsZ9&sZwP%5)B%qg4-5ZnoC5QHZ4|2i&3=<g$1O`Xw-{RH5D@2fmue;v4A3^*`rG$WSEHAQfgCV($QNpY7IkBVwhIc+bOYSjaUUXky*1-7^ZDjqKF$>#=?r(Rcu1olVobrrqX6=Y%3cpF|3VSEoN%ND=}2rg&Qe?n5Gdnp;@-F3>wCY3O2UQX&Y-0Rt2xV?~1FKEh!+@#)~M~Y)JrWpi!(QHK`dbsWyo<u}Wsb$riS)WHnn1WusD6D<+o9QJ_m`n#!%IvZ~CK*j2D8w3%v#)@ZG&ZETd-QrQsOVzrBEqP7;A$&F10tfttLGf0+6s*+YVp)nP(nwu!tv{|LJEv9CZG_n$rSZxHzlv;{bn^7%O'
        b'X$sP{q@YV_W?0t2X3<Fui747tEXYjCp)|`Dqh(1Z7E5hv(QGVJD>AT4F<P?P#7dNnlwtybDUmZHSzt<yMww#~R>q~QlWin1szYj#09lr$mZh<zGccM_nP$p_QJTe;QpJX(k%&`GqNbIaR?IfpB%(zVXqHseBwAUrHZw&Uf{|r3vn<G2vqNZ$5Rj0it1YrEq*^J4shd?LHpVGsm82!6*21*RMl3ZFVgg%M)=Z_XRR$rd#FK5Bv0`njRAsP&%M`X*Eg~VQC~X$mD@bZYTPd4li%7JDOxm@wDXNVog0>cIsuI~#G&WK;4Xa^WVufw8m{7}FOqN;{nUJFsR+=<cveHGGLm5L>&7>r(m4ReqR-;-YSlcP6$dv&_qBSPkv~8+3+MwDk7KD-srZQ_tZK92}wNgZAO@c*ClBKpSCakt<GEGP+S*&cxsxgGAn$t9<ipi{qL|H6qY-=Q>#j&ahg`$f9*ut7wB1>jw6`Ls{+fz-GGfNmXl4@+qr6ySsX2qLAP}!1-DVrM+q>?sl*_cY%thCllmcWw5Ek-0;6lti5RtnonMkdWgFii=l%!+2z+EHTGikgd7sVpe9n^BEs!kac}w#gQmEX=Z{Q%z<mr6IOV36mzOM2)ewGHfiQ(#umZv};9eV2zU0(<@qmC>q&KsL3@`O|XX1t*JDa(^%UIizHcNQMAh1qikyxA!A9lOBJ-6O_2>Y#8np2Y*i(hwwrAtl*3~tlP#M}(psV^Cem2}W@5C~)naPO)M*Wh#*;?aOtQ5_DvXUAQ7DaTYO=O55VcKX8krP`&16b8Fj`G1rIH5BEuo4aEX0aQRx2}9Rx|~Q*)t6kl!Qc@O{JEJN}?Jm6E%&DNl8K_M!`m!S|e??%`|2-$l42K1QLq0(|<d*i)f1q#b%o-Yb7y-Ggj3iv{u!mV#{r0nTux4OqMHe&g?SAGHm${k8Ns;T&S$SownxIEsV%EC??k0#i-UzAxWk*BU&i7C?-i}N?9;XsBE;&w!>u<!m@3RQAlLjB{XSBB8~3s*3mN>lm3fbt%|i4fwNmCDA+K}TM(MeNSQ@4&6JumWKdYxtQ3r+WC<pbV`3srG!ld@nHv@=W=SZ<k!c1PHW8(bEHfHpLWoLIjLC@wB`KK33}q8U%4GX=%OZmY%?!#yHjGGOOf6_Jv1=u&G@7*{X)Kskl#Laoq8;y<<uuD%Q9}uArqml&Xe?`MNwt-xjZKQsZLEcxN?Dajw#sWVVI)vWB{Z`Y8)ZyFYZkO<p(d<|n`|*^#L-qYv8!gw6G%|DL}a$5HrXw$Wu_Z7l&IOEV`$i<w9HM7EtJu0R+~vhtZYP5ibz{oHLRemY}GSEt}KvNn_^6@nnK1CG;G4bw#_1wMvYQT*qM!_VnazZN=+$EjaE}Ofio*h5oXOmlM)$iWSK~mZICKuMI~CZD$68W4Q+**HjvvZWVWKzRBe`x2DW7;+gglbsWDnhL}=S$v}+q?sLd!*V9YdH*4AQbX=@tDmdPkI!rG=A21>~w#X{30W>Bz(HpWVg4A7ZNOEXEMB$84sq*g;{wGxY4LrV>nhAVA~!xprfwHi|_(-fhmDVs&4)M-k{iy4NkVMZn)sjRAGv`Lo0wvDo6men>@ib61<vXNqvn^~=Bq}EIZYA7u%w3bG;Ks1H6)=;ApWYKC#Sj84AYBG$BVoOkCQ*CU`Mp2Yj+exEEFrlhZlVu|)P@73rwQWf&VMa`?rrKEuNw%x9t;*PnjhJqiS}RLYvvskt)-guKrWvbdR-uin25oAsB^ZShY#S>ZVPjaZXw`(XHmNL@gwl!)sjVg?t!8Fv5fp8j&4f!}t!kTFLTc1oY$}QoEK_S}lpT|kRMg1Y5waBXP_E6QTS0uvO6?TNt*sKVCX&UIDYav5O|}IaZH;SFX`)gw3?_<O0Y!^MrluP+MX?st+G&J^t)Q7KnA=lKXo%L#(NbEp*|uq7+A><E8)-_GF_DvFX3&#tg^1R%rIn$rBGIix7L=@6ERrQ++eB>|(<;@lT9QVlQ(G*tEXuKM30o4aiBo2l'
        b'L~6(>4G7BGwQR{|P}>sB6||OCqR6DSG(?%LkWDKFSu)a#VtJ~EYAab4S*a^+tZlu4w&_}=%LJ-6X13K9A(*UYrfgDUX;LgjrLkjd&1r0AjVz|EWQ{NuZK}mhkXYGSvaDpaZLujeindy_7*=Mi8*0TeWh7B#85>kdrJAWSiKft|GEt<-v8xFwjkIZ$MzYOHTG6zbq>@DnEehE~YhtTvTTs}W2GO%=Sk)%cvdBfI8&w9yNny334YJ12$%xc#DYj{C3t-f1Z30nh!IWh-C8}0pDWuscl19r|nU-5@g-sN~Z4rc~%@b_05KW4UOjw2rD7K9eRzo&xMPnAB8%2^#HYK5`#iLScQK)F6Y7(}*+ih-(Wl3qNr<V+s3~Iqmv{FX2#;_QJ1Ps6Jz>^sXDp>1hSz9*fW2~X2wotN*WY(*dxm!bNVqs(?rnb{XmNuD_Y|SOD8X97>*kx?8HAzIxqZ?~tDM-Z_w%S(OWD3|Mt>4@4kAC-&;(Uj`c3`6`Q1Wf79Gb93lSYWNNv2aOwkpw7RYj>bBxYib8wEVNS+)%p384+=MwxAqp;VOvQKJ!NRy87>#^TB)S(S#$%-YK`vnysu)kY0tRLv4iLqsVyl{VESsx1*H(Xna`qM^1F%ScRQlElkO(FJ1zD9~Mkw%De&rE9W_v9mJ^YK#(+n^bL@*tE^C%vqAAOiDDSwU$*yjT(^^tea{p7A@smlO~&4Y_y5AWu~SEn?psjFq*a{8*LOesw-_u1WB;M)hRMIMrEk6TFk7()Uz4|Xsv8pQbyV#Oe<oUR#t5^$*W8@QlYRm+A6ASiZw{BjkTcjZfi-cCN-&|UDqWTtrcTf+jDJmX=H-HuB4cT2%x2Li@`WK{?5AZi`u@45lOR6D3N~~r5ZIGA(af4je^Kzjed6q2%-oRR*}CZ-<C6`@(s03?00u$){3GwEk>(iTMzh#?KsIoMT0)O93}IswxWsVu5AwMYT-n|24ohyuCoNmMUq2MnK$#AF<7uyTLbvW9LqK8cOBgkIBTs=Ztf+Sc1@KnsJjiMY^KJ=9jJ%Q1G1EPr6sXFX)%C6sXnHlVn|k@iJZI{s>57PGl)!NfdT@;DhrxdBBKamLeuW-HHa~ia>7<Y5SW!X_canp#(}9KDywNPEX0y2dwbo26IZ*kf@Ry6cP?WTMV8#SVn8YZQV<KvAQi=PS1wf;vPRgBa<xinoaWutJE9V_rrI|6<h7{MP|qed?(VjxJcitX(ei8z@(OF)yPcX;Ls^SyOk-eDqcYf<>5t2XDN0*7(SnGDW;lgL+R=Hp6lL#SvBXPju5>pl?(M5!kWnO}gehu<CJCNl-W+CiGdc(VSZ3Y9LphTX|MxJ>LdPIuCm2DP?ZX8UF(mW%cV`k{gqTq2droENG}_sinOEbcu?{2-8L`OWf-4NuGe3x4HMW+<aV{jR3AW0Ajeog>^&on{oqZSwsIn46Q7ddxD70l*5T$9UMGR)#%7`s;DAzFz?(Igs_w(Mg0ZqKfTPg;QBa<Z3?icu!VRvyCj#j+cbf&1Qa_OQ%WtI{O5*Wz?-@AuDDGA**7M@!j2U7E{X}j@6(MV0e)Qv=Ijm%yB_aY|S28qneJayEX$%x21OjVHtW)KLZ3d>syTSRY{x^?_bNIgI_Wy%#w(<rnIWa<@$4QmCO(7f%-x6fYWdcHMq#Fs*?wVK-^DmJK77F}R!1P4VyUCf*6VF4Ix%3^VJ`MP`a4jUfj=QwV_@N=o0=JQo*v~uc0^DGSB@0=$2LT@<e;L51+%<l9*8i4b&pU*YkU3ZGqUUf+@WSw+E9ApeJFL`#V_lKBOSBpejB3@;;d+KlR@AK;Vz5RZam9nJzz(7(#w&{jtGdS+=9WbVB*EAH{%%pjtZZzGyym6RQHeA#54RtidWn__H5l-h!4iu*t0hfC8%hvW`-OZe4Z56!4%atlRbuhx83qxLKxt%@3IkKBr6(Hkf%q=ON=JKhUoGnO7z$#dCb66P33k{}j6JBJZ4%199!xD;cb&a-!D-&)qNvVvM2Pw}c4-Lf@'
        b'XeZ}0?bqG+&vUsUyy0nbyi80HY6hD1)^Vs;6-DM|^%1peVQ*q35~KTW6>nU291c~UGC)~7KPd<tVsqf1a+=>-BGDXN6&8o9b4XID;wN4_T-44TQ?B&=@^@eupn{NcrX+W%A?{+!mB#iDB&T;q2BJ_}G_aaGn&W#AwNt$)gJ^dQBM^X|M6z=_r&=)PS#!ZBH;ztRl)c!B?qTj&Oki(b;lM6#BBWGEQ{Ud^x0_quJ6Ji0QPfF@G;3JsnO7v#qpYi&=2e%upLz_4B@csvt|`q{!J182D$TSLX4DY?4+Co`mg4RoS&vGQote;+0@OhmH@m4yE?fylhV{9M7R5Wh)>ZF(QG93S$GVve7e8D<v_TP<J(ko_N*=C2?inQEYRdDNwcFAp+vcuA=gwtkmAK`c*Pd+TWBSr{gatwK&c7||Fyp@Mx1S!sEQblPh=xCA)7LfSTytFQaJ`aWVd7aNex7m1-XAk_ncdznn_Fqgd$+RE>U2&uF8Ov{h)Oq`+e&Jq9{gn)TC73!>g_d*+A$S>99vSY^9zefY^|+Z8EK887_Fi+oTa)~N<C0$QCi%F62_7|7VlCeiz@u6?F^(P1p0^67NbWwbsgp!p`^V@a@{T?CzVIy%VI}voTPS=dg$Ugxs%l)EHOu%?_C+zHaL!>Lz!!HB}%9`yYlMgfvOB-c}mcONX8_nEs7#RSTKnMl3OT3JL+e@Ke_z<`!u+Y_ulI1Mj}SQ&pn@bGL$vMcbk|r`92`xJA*&%`zHNxXT~)CT*an3d2h@a+BvTn@_BaU*Dl$j+R3VtA~o-_X#mlsh>mh|TgcLgpO&Vj_d`@n4kQH%BjD$mW6Sf)Z{B6c28N?dK^ZeF!XB6F4T2NaVnF@v5&<AWYLuEvDUn8sOH~U3i%O=UR-no$X)7f$7^1Y6sKr?+Wm*|lq}0mHCe~=RiI@M2xgwk>ND*2g6#x'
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
        return value+2*Q('.001852')*a**3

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
    b'LRx4!F+o`-Q(5w-l0g6xN7?{j000Jm-~b9>4*ti1^d)Vv^ulGWt1Z52jY(47?dL6c)v_Abb{lceJ(t_)G7|u(1dswrKr%8DM4%9)AW~=ul8sL^qtOJ2A)-)rpa-glE~hWgB2!h*HQ643wK8=oU1VIoJ{d*D7+PYYu5JcvXMNUdC{t69BR*~JMr<nF{=<=b53_TSM{VHC1uF89sCMBTA>$#MvG!+Qxvw(&w)?4<$rP-?6Erl^Qk45-`62B0FC>{hj^JHiT8B`*&#-qL!NNn6g*w6Kd6DtfZuPOBQ<wsBcNr(K=txj}BTQ=>F<Q*Ur8<n<V@RKhAQH195hG181qBFFl+b{FJ)S+ir^0#6GSvF!Y^Sqo&21JT$9$SNxUeF311Y9%J$ns8Z(aFw-)_8wa!2?4P}LHYL@Y{C6-oqAG(b`m(iBxq6i5>c5EQipRD??sF))HgC;{l5b>SaEC)~<o<Te9fHjz#Vg>7!2Z=SiP4xvJfl><OY9^9;~oi@ZvPNr?w9M0RG;i;>mna!D2SZ{jJFp>w6uC|E@ZNy}fay0c&_sH2oGL9}~n;6?>Rb^)Hbj-}%_jTWQ5ukuNpoV4>48%fmGiGFz7KDta-e$R5=Qs!hy4k%XF<wb8PRX!98qG{&g)E}!<<QS?uRD5cS!N_>QYtyM#4&odu5R(|sa`F~M)DySMpR?LBUp#mnVFs@StB?@IP+VMVj9va&8f!biWEcJyfc#SijXZ(oDU#u#4wAMShoYCuU_eUk52X>o1!;en9GclZd7qjpjtcAg^e-Ktk~{NuGiTh=F54QtajIpvMM(6@3XF=MFX-xhs)JAxVHP7#f06G;POBPN&NgYeAmxOfP69oL_YdyPur;Edyk(gFmn-5kf5~C@>HX(2HcGz{U2ckp-y{jym~@yGWszJ8+0470lzF<q}sRdg2noIv<<JFu62SA_>CS&3H78|Ukbi$qb8M4gv;$;qh+S{`wC_o#F=54<|J<|IG08^#b|>k=w06k;32%<ax(aV35z2qHeO@RvEkf9SGv0Ry#|bKKDGT7oW)6^EzM<LI)NJD3D105e6pFD9T3a!wbs0dts?FQ^SRhMHS1ksDyedegja-5t4<K&E9rZvvlnF*iMAw4Ap(I7x&XuNN^vKQ;JkOa%Jf>MY(s=E4D<++?ZS8?r>H}|-bRSuqG9aZX;rCjgycbi=!4r++0wIoNWn(Lwdy6xi3Ho&`5v@yp+<Y6J!*xWH6HMYA#+7B=3d2->Q1L`k(eXyKAtOB?SEIw9dWHB@`^FZNaRUU_;;9K#Ad|^O~uPP3UwMae68GFeVvxWO!%9-*%Qx<p$a>q#YGhBz>i+FS91^8L|LvSDiH?=Yv0@M5Dh<sKTq#2&r<lrSn8z7ZA4?ZD2q=H!v|U)n-&{2&F$-mLL&ydqE{uwv8553oxz&5=2An|dF6o=>uV;FK?e{iD!xUL80p3l!-?$FrRo<ORQIe44H<?41i}(|dMYQu+lQ69(R+eXBD6K6kF)H@@ul$dckn@=Ma|s&NQxk2sl+edW2&Zu!uV~i$E~u6M;d|Z;KEYfw7rd^Ts`C9LaALTIaeZjB4;V&(PaXAgMs0`iv(PXWSb(BB9{lAZChCa<#sv7OvjmZzrGxT)1%VrHkt%lI}f)>{IQLune#MfTxu-U3JNwC)<k+e7MM^DZSMQ)-VJe@IJrM#(}&IM5nIokp%*SaV@hVOQX_9!8#3Q(#C(1qL{;_2z0tvMj8^Sf;5{^#+Q>XZB!c&*HDY^w;DogVG?^X5gt`%K(&77NuL$2DzeK;Z5hW>B;Nwm&y`}k{ocg{m=XAmwc6+X_T#5xwBg0@HKW8PXD~%j=H`0kzctha~=Ybw;T;$B7SLDuNW*w_&`M1UrcI#svj_4=IzUXk*5$;|QX@ai2ob1-Gy-}bv+n&f$Dcik4SP;-u0qkw(taX1GSYe<Lqy^XYk9HTBZ#(NATi)$86zSJFYK1$yCk}Gl6&lWREz-jyfed3z9zrTCt9vL$w~K^Vc;t*#G*5GgCz~XF'
    b'R1u&;LmIc4lTQwy!m3XX%0ByXY>vk>v$q;+D$uR$c$Jv-gTavMQ8LaRoY$07A<Zje*V02~{;oebbo_L#HyF_O){6LC*fR+=QNj1tmkg#E-*IJkBAe0Y)x4OY^K9Khy=*vn;=#->ZBsOn+a`VWXBXBpT5h?aUuF*9dn%GLPelni0w!29H`hEJS7VV0MyTo{%&M<vE>6aT(?+<ARP%R`<2_W+&$%+NG8-U0$%(50!3!IKRO**?2P4?Xt=#FpPh2eenmKtFBoPujID{lp#8^Pvnnv`Y$`as2h^fp+$IgW$J2sj?L*)g%@-V|mK!}HKTO~xPJ$8k<6{EQ01bsZ|5tRg5p8_#A73bXO7u9M+rd{Ka-mF}houLUVL{QQmi(+zkS=BytYN5L$5F+1uF_4W&iYcmGZp}2OA8u^f)}Ar-L?~9f0uTp4ddn{Bc``7Jy$cIS$pQQzS4<o#Wyb4olEEF10Ec8^M#a#m3DAv(3J|ER$3&F9NwA>}(_~CJT-?GM?_%fmmCq{pfaea&`|G!)G`z*NRiPM8!AX|`s&4t)(oRCsoB*pwh_8`flY27$(HoIAbnIuX<ow0Pwz&p~Zoey}b9V3M`RCz}r#3dYxEr{@$reSwjb>WMP50-x&PI2)Th0wN0%2`exz9CMD6G1^?1c8w(*drM2fgY7k-WW3t;u}^Kp|Tw;NCJ^-{{K9DeY7u)}N5$ED_eQl(jc3USS<^&qRjxJ?zVh?ib$qoOr_hHIwDAXS{|<aDziDA>i*jGoWc%cHyX?VfV7DCdF7NxNSt}h}Y|#HH29oBHu`e`St{SMg@HT9z8a?K^fvG)sK|xsYeSSYx{F{e(~|wROhAWuFO7D#gClpq<LeqO@7PPjQNkZ%pLI)(d-egd^_9cA?d2<aT}?fa&I9)i&iyk!5!xwIUbxA#*SmBDAIsM-S=cqJD{i7J{NJ|JiO>Vkl9Q(X7>EDiG(1LK|v0om=RmyUvCV~SF#qmjJXVvfgK*&Tbkhzj`E$sLqZ73Q5#;W4@FkB{jyWo6iY2@i7|4y>os{{T~TMMcePlLM3-V1^oQR`){V(0hx;q8Wbo{v$FZK9lVML1R%B&k)Fb6DV+rBJ>&^Anu4>-B_(gwI0FVHPiYO8Y3T2^If`w@TU-bV83)_H5+dcK=ee@Lh&0o`hjN3p%NI0q=V&^ja{4#Y2(HnHd#E9Q#7^J4YhB>Zw3wzNJh)l5TE;A;exz=oBI$Ym7m!c<(TD?iulJ1*;wuGtFM;WF}Hx(oRxRM|_x$^Gur+ch>b%#!zr3jqssGEPh{kdBNSm8}QTB(w&mg={fFEa-cFfWyrpd%$K=Eh^XBs!hO@*r<dZuCWVyg-epp%cxH^_G}-hefDXZ@?nGb_67&W*<6Q-n{?ucO+AV2@fiHBoF'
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
    lift=Q('1.202017')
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
    # Both families use the same shifted balls on the first
    # quarter of the levels. A second-family vertex is close.
    shift=Q(1,100000)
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
    require(r2==rmax/4 and Q('.001')+shift==Q('.00101'))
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
    require(faces==Q(8152000,10**12))
    print("Lifted survival sum before faces, lower trillionths",int(lift*total*10**12))
    total=lift*total+faces
    beta=total*(4*P/3)*eps*12/(Q("1.414214")*(L+error))
    print("Packing deficit in units of 1e-12, rounded down:",
          int(10**12*beta/(1+beta)))
    print("Reciprocal deficit, upper thousandths",int(1000*(1+beta)/beta)+1)
    require(next(BISECT,None) is None)
    ceiling=Q(13824,13825)
    require(1/(1+beta)<=ceiling)
    print(json.dumps({"interval":["4000/4671",str(ceiling)]}))


if __name__ == "__main__":
    packing()
