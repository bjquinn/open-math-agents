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

# A 1 requests an immediate subdivision. Both children are compulsory.
# Every leaf still undergoes a full bound comparison.
def read_splits():
    encoded=(
        b'LRx4!F+o`-Q(2<(UjGJ<Xy5>U|Ns5s8V5`7zHSsKRDc^VeLbGU`s`;ku+6Ob?|0pncSUaPd|q9?zMf9cM|<7FwR*1f$-TJx0ii_zKGWTzMOyCds*AnPJ>8H8uXb@p?RMR?q^YxZ#@8yznuV`z9iHc|y|N$*?WM?a1$Vui8fmk$v<}(3Szr_z_NYC>q*pfVXq{=S>8@r9pi+Pq!1NsDwW%*@7^1cAHrzfa*7q6>4?q9`(a;A#27-zJ00BuwDG4DY00-MeQcwj2Lt&6mAtOd<?^Lgx`Tz<53Z)b)?dLaly!F>x6YqEc1FZl6C(5a+S}9E(R)GtBhTD}gXh;ABR6TpLcK0$X(a_Go6i`%v3JL*0kN^Mx00002z1j5g=uiM?y_y0*3IGC!pa3-N)B~VuodKW$>)Z#c-s-3%000C)bkSD8HCC_y3IG%U0007j9hd-+04Sz!T|lnSTm=9tKmY&$05kvqPyhe}paH4?1s`08r=Sar`pq!u*E<50Ku`by=l}o%(bq%1zys9)000001yCpe08juF0F_em$xXC{Kp#LgkFnN=-fOS`b?<f4S~W#IT<+s-op-lg?eAoxLV-`VH*R`hQF<*FHMTakw5Sba7TDT>^slzoK=tjKEuTGr>rbbbqtQV?C8mWP*e<fY51l57n@I9{rz_Sx*gl8I=xab4duLC!T3bM%dgo~r0qAJqdbyLfy|F+#mVj4HBy7q7tq-68Xh?d{v|yzwT4+eoO$7h|6q0}j#g?p7O#mvCDIfp<1lVX5Y#9JF2B3uzP(&0hiUx+*0H6vA0002C(IHd{3IGKF0z#^QYd}?KEv>b-2AL&FP#QD^1rz`P02Hbe1b_elPyirnQd$52001%t005S@)>7K7uqmOX2HR;(n^QnrG@_Cy1qCQ3tOg-e0ch1lNl8QjKmY&$DyS3`1poyA0007kK%qbs6aWAK3JM6LW<a4t*Z>Ux08pV@W<aLfD`JApY|@n^L{y*xs@NJd*|kL_qih<In%GFJ8UT<2nrTZms9L}P00000*{NDsnAAW}6aWAMAQS?C002+|fS?IN8&y~ss@uC1qAQBpidm%6+bYb;gF`}+A&sRL+5i9qma<d<K%gX02>_NeO47i@RRE9(fS?NO#YsSRudG`G+dc1d+-OK7(jp{4s(VS~p^zleB@`*@M$`?YXbCiuCWz62OrV+xJyKF32-75KPfBe}CZwV&'
        b'VnGZ7094eXBt&TwWgegiLI-C#&pABHB}J4sju@MBwz^2$1IL}awlElRlP!ldEM6fjkIrR!#U`R`+}7$@nuwV}5n-<eZLykN{=DlXlVV@OVSvGS(8?%d1Y}s-<1Ww&TI?zL{PQa&(VHxosVK!VWs24II;k=Jqkbkf@U|*8AFNmJqVm$!iTt%nyGe3Dp3wYc1MP=Y+({}B;V_8^vlFWbahB?+V<kx;Ju*V1A|wr|Pb}N5irAr_?scEVv+~a&w*LatCL61lAZu)yB*A7h$z@|AB}kJ^Hq4?>GEpL!S|rVkmP}!?){5CQn^M}!Z7{M(6^%`_TNW(PQc|)@B-?1(#=@gh6)cvB#LH2ovbk#L8VK&~V#Wx}U*o@JuUcbLV`?mH)AGkz(>gZfbZIk1X11G1v0EjXM#N<Vm90q`Mv~!NqUu*C(Jqllvt7q+s*P=8k(}2hl~J}ufWlTS?X}A-oH;0e7C2a?3e9`j-mcbP*Ib3B%Nm$lO-ihqO9eAX5oB7DuX{P66{c2gcWujVcWDHL7Rj_xs%2{%Q6`%PgfvzpTNb622uh8X#r55W#*tGDh)AO`Z+B?a(t@fsGHkO_n4-z7Xt6|NGgPLw47putq7GLPLsDBN*vT!Crp$>ElR-(Ssw`Fi-+J3#M%sZ5i7jlKMX1zh+Zr@fn$&2<vS`+VL=jYkL;*r5>w0j`!?=g_%RI*|qS`OBac$zw+E&U3OsZuaW3=z%j+OlLiD$4lNl{JOu7sr$QI@GT43y>lWH5O`HI^)iY!9p{=GZGd(+RGP6(%TBLb4uDYg3qIU}k%&UTL$Q_ZO$jEc!Y_2$5h3^L>t=7KN?EJ?u4tAhA&~ppspdNM2g6cN?Y7Zf43Tnq)APr9pX;6nhEDxsiW9p3(QC)ZC4VBrUOE0>U8FAY*8E9!<LK+;P0zVRszvYRL_6d$nGb&7H((Y?%z2Km{qHEnO|Oa<<hGY+8!a8Y3pyiZ<srMRcZnQ?C=)&t}Tm>?6+Ga*5&GH`~>oWKgAT^JKmEtMm7w*hTkAw%pD4qI~XV)EnD6*jwJ|y1@I($BKa_EhIdB)3x3=2fW1*K>|esS$)V#+Nm2ATOn;xwX1fMtp}cRYe=1_d7X-#@!e@#LAK4QrXyLCHMOm*p;=5(nwv3Mm4McPmFK<YMI?&KDwZ_LOp-}~MYg=#ZOd(aEy~6$Cbh8_#m#Km?L|8YO=!~BxhZtEv8}K4'
        b'-yepn;<b=9jcjaVQL_AXc30!ODl;Kq*2vjPYik6i#MoBL=GfWLD5g|cqgoZVtxOWkQkYdU6vb^-jHXuBhEb$ZZ7{8p6cpcMIM$TZwHBGAsEvyzhFeD3EJRufs93RW8yjX7DH~H-re&<wmi@U0HG5<_Y*S&oxrmy!5>_ZS3bs+LQq8Tjn=A2`CM}9JvR1ykZOTm*jirj&GLvM(Nox7rM#-=rjHx{&zxC=c#v>L0s3(*sry2bBWSJHUi3RO@eBBCBr8{WMJ8gzMY~V^Z!JzMT(8ta2@OrjP+WXx-^Od!;tm#^PbFfj18%2FO+H2<SySHzSL_v#X1Vww!8?{TcF+|o`q%)_uR31y|ojjD9Y>0zDv&T<(>8V!o?ecYYY{cuX1<l%|$dS=9TISGdCC`r}%wpzI1E~ucB1CzYD4C*b#Z5|VR8$xuDd3yD;d7tPUF0B$3&s^XL21mLagi8oiVR~EESoizr^shDD`8t!l4QnPEIr+;E6cFPqxIbPw=7E9ncQ@dHI-$pnnhvyj<(d;e754st(i1w1*|Hjlw9}DA<lO3Ls6}gvMHu&0<na(5msN5vs&3$-1oD~6E|+ju!;;tBEnc%Li@T#DaV{SN=9mVie8mPkf|VUy7lz#wz;+PmeOoZrIbVfu?CngpP!k%lNpgc%LsVy3IS6ZHuSREOGSq7ewR;I#<JD<(snIhdcJCfw!-tdTLo=HWKPAkHp<O5*@-qLvTWH}(yqg@Rjd^Ov~6gunNf{xM%A@jXIRHsvWCTG8C28>3eBrxwydjLG=e6i)@G6uNNP4VHhk?=MnVb^MRt&=^KgW(cL&`nc)4n9`T6IYU#oEa+_0qyB#H;h79>&bl{h*$yl9n#%sH1wtJ`+Vr!}o>C2Vz`!+C2{kkJMchHl&iWJO8R3_@DnbTtY%_A}2It*d8NwkiDSw&ZM65-lUgY~iN5Tdm!wlWi3dqT_9sIjfsu?Wwg~wlr!3TO5^zt&Lk5TU8>|C5kuB<55Pe^HdzrQ-1@^f$PP)Q^lkZd087ljEbVcPI8GX#rbYVqh9Y`)!)~2Dndlx__%5)lp0MaKq3mWvV{b;AHVb6*l<iqMP#C6qbWq1BX6bEHfGBrO+sU6jenKM>iF*%%$vK4Wn+GvqZ*22#WpKdY${EUE-ki{dru1FJkf}O5eTsIL&9p*QY2S<V1i{$OKVA;(x@2Gkc@3#ZP_8LZKEfazSi69'
        b'doONkO+}9^c{hW<Jb0hdY;}~{ny{=Q6?@Lc?Ch#`3#Hk)x=7uV^2Rz3wr!l7VfJI1*p^8jII5BLmwB@ZZ3IbFu%aUvEG1^OX6J24iAJMF-PcI-3n12BY9tU9SSTS&&@5KbqB?7ocYYpU{p*A^JpN`H!2|_}z***6#8&|v#LY8m<yL2CRVKN%xr#v)XU4IgID8qW?f8ctxZ+|Sj->ADQkH0INrH{9{W1JUk!h0F(f98jD1@zLz-5v0)pW}Uz*u}*2$1+fg|S+-2$YNU^PX&0i~o~4B9##_CbdnLOEGFOOAN6I3MAK?qy=c_N}s~yj7jhM_TJh2J5B6z&z+p6nu(ILRb^%=jFW6AWoGE@Ki?eL?IeYO&iyRzf2Y<Rxp2ebCWJ;HxoRp3K+J>>-POqk2!ehr^CZKx*40dp-xTP3f2+u}%SMf2*`_S~cMPC0XZUo8KTgZb6>^reUzXgGQB)dXA!8Q4rrP99H8xh&x96u=&4H{oi)5^85ihH^ODIs5u(GOBV#uwe#;uCX+KeJfZ8I{$Suu-9mf!Z*G*oO`CA39G%!>vq@YVP3w3a9c+P~XwQfSsIUzK&3#GqRm-}C-;>aDO8ge5P-hDfoIB@JTC)D|TzhHAyEl?Yl!(kPWE*8Ep(o!r&Yrj3X)R!SG?#aJyR7T#QqnL(t*eKx%E$$xAA*<NWWqh_fsM%0Y7lt`LsG?El;Elr}*%SNIsn*Woqqe%iqqY+|}ENIb^jab_ilCiM{$+1S!8qu_~Z5D}Ar4-aepT}-OvcB`038JLNuXV|q%KtslEGV{0HiXDV#f=6@4TAaK_3pHzV-cW|F%XdqCQ^|k%|=ZHG=md0EWw*BiV#U8kQpL~tPv4OsEVT76lk>;)NK`vY-*!rR<;u?rVXf~gb|Z8L9w^gw?s1-TSmsQSf>A<z4Eh07|Nj7)IFtD@!>MaA`u}h6e*}yRjhdPeCLmLtY;9SPC?sXWx?t^?sgrY#zMgGW4sc>zEgm7Ed{VSflNn~B(tx0NYLm-VUn?8tXY{xNsCOH8LpP)V#RJ-wAw6~C^1<n*G-m4uu@XiWhyXg2uYQrKpJJeUDTT>Y@OA*N;L^a5K;+pE__|Ki)LFU%#UuBx0^zY(Gy`p)AH9|@ZR31uArN9u<x%Z;BgQ-$&Mo6vM~^Fvk5NirJ0)2q*9Eqr5ObgBtj)EqiCf1aVWD`ip40^^W_5-D@*R&&_OCv'
        b'(q!+NY#vb~V`OLw)2^*Pd&(;}$JburM&J2K<2HC9PFPrp@xd@GvYrbIt3hP*&eaiQ5Kxjcj9N1zCHH@=4nY{O5Lv;8&#cF#B@#N_W3793+sUx_RAfZP)>2CiFf>_|LKZB7BKsCc*O}y-sTO7el5-+V$g?$OR${bTT53p;DYiQ9sMy+Heevkj)|B?>tRiJG_HL9@QH`{042dx%qj{^TW>aW_vbLr-?&2$ASuJA)8|2+fC1nd5^Oht^gHjaP8YrOHi7gt9s>ZE-EnKoIHDNVI*-eVgUywNjf`CO1{N@Wb(Kd{uLiw2{Gw(WU&D6Fo%VF2vtIr(@?A_aH`=3i!X$(_FrpW=L1kFimEE84@w3|o@C;+hrO~qH%Qxpr-{OV}|I8EwU$;n1b6p;#&9Kf#EjO=Z^n_%W>6_OGajcrpkGr1Q{Geo<*W$ZMRlQk<%mYQVSG}~C3B^jf*;>VVCg0ovhS!t^p%Tbor7A8>{if-!Zw6hjc!DebD3S^0yt7xhylc!B+nGsR2WhCDG`_w75Y_Le8-y3q)qS0EJD=9TiEWrgc1xW-k1+i<*b0wo&>8@iem~FIeMQx%;s>P~`jVNf?LhqjUcXMt_BEx=HSFY<DG$+STU!PRdOzXtU-sf+c`<KI`BxUcHW6ZNBAsb^FHX|}@c1M0a_b&Ur122LU2j$75JLB2w1jq$ZXst%_ZV_n~td@-t?%<KUxN3`R35|_ZZ5q|u`0p*VOj#;2Z4!vcyN|h>O4Lzd7O<mlZN!3+PEKxRcJrp=p`*#CcS8<u_02vfJl?wxATPFxd*z;MBrk3m8)ArwBWjy5P-$^3@11+n`#G#ZPTt{oSfrwY3|J!sSdC0k!rDbAE@Zj$hn@E1$Fdnt^3?g;4Co$<CRA80f*Y7fj53R>i@O`3tVmdGI=J0!k`xu0QD91<EKj?BE3St}=GJ$#xZa&1-KM)ccc%=C$tZ-W1p#GbZHtS9)a#AKu?Bt_XER0+Y25qudlizKVh|z>P*^{0H9XAm?Xq#H!-1?|ilo*Ntm}_)%u(Py>RSp3s>vv#l|7ipO_?rRzkI__jp9RhywKngh_FqyndQSd-lvZfp7GcV-H)7E=h2zb5Q50E5K1N)WT%}u&7XU-q~{M>VTq|RZG(%-W5lP{`f$9wBW#C@rN!B3ogjwP=1upZj!#8`raat2EDX6RZ#SEHPj5IhJH4l1Ynd$6#1{{zk@c5l'
        b'wgq9$^G+VU!otI$Y>zX8N>Q9_%}PuGX>MVN_;#P3?zWxb9Xep5@(KE~x(V+dH#~@Hb3tSc!)@o6mWPfB%3OPMRM)B@O3jZv87mfiKV33)@^9&DzEGk}Ph2vZ!nu0jvCm%lc@LfL6^GL~GIM=1TFkP+eP!6E%iJ_t?CmS@7WpgLw6hdEw)Q>COKot<drgwLl+R|vK#E6EFEWCO?iLhDtvz-i^+W+wStOhgx>>tIusLYzv?LBNfn?gQd#<U|w?kbjb2ygajDl3uaf?ePQ{B=)$3;7<uDafG6(g3hh{h-*7&Dii?A}?y?QISgQ)y7;D2tdKyD%W6ldPQAMH{$jx?xmA7%C`;dzV9|<rcD3QZBmJu7_LJR^G)kD=8KrkwIW1ENf;`X_Hf6bvoGFa?XuL5^SuCYTGKdDVnfTPVKHcyQM7c-JG*JwMDJVffm*aMXW$IVNBVpG_*x+m6Bl^wlP@I6|svZ+Z0e(%&KNtP&~owCPKU>!Aj9YK((M+*q|s$X@=WgHJ6ZW%I2rdT-BOjTBB_ivqIS{?$38NE7{VcZdi2L+7nr+OH@a_w|Q>dxg~8&Tbu^fvkC`N1OZ_rf`EQ3DEE0@g<P35$GFoaYdn*U#j48te6xE2%m8B*V6qCpVSO)?ZE!9_h(r-KJ6u?_Ytlx?tqaBC0(AA`EemXtwoz21X;z4{Yo)S6p(ag*5sO-@LIR82XH4BIV{UB=YZJ(MZ*sS4Q8kuh&E%PS>8#B>P1{DXRSQg#Sc@5LZM9<Taot?5>CbMI=_b-_shJTbtIlnUYvW<NM)`JzHm@c~-Dh)^fD>kn)kadyO*E4cQ)bF*Hl}HcVX?KoHQ5EInPzQyu57_HBWD!0vqB<5*`=d`S+%$?BR!rwyCfoY%2wM`D`BX?EXrzQtlw<jLYvQ>vmYMq17gT5Q2|IovSZAmR-YRMsI8I<L~6QgPj%CN7cV)}8*Xo#-L0#ZD`QO*woz?MYgw{OST-g$#<n6fR2s3XWU-A&4K1|-l9JXBExTr-+N!<IySnM-;25>Os6tbap>0Q*3d!B37$iVLlb<=on#)#AGs``*W6grKrqt24Z#J$?Xuv4ut;W%@sA^%ScP$ewUtb;Oo4aypYb-{lAx#un)0>v%W8G(MwS@~F*mlKgn{AboGf=B6$~KD9Nj8|-2_;HOX*8j<mSZVQp-O2jwdrn5$&Hz)O&YZt+N_bhwal|?;=3$r'
        b'giz5mFlLk!MI@~G+g(LDwRF=I8Br0CnT;tWrbjnr0Z<xE6dP1#td?qE%us=gEJ)b2ZDO_N<n`TAt1U3r`RATlscQm_qOn?|28zb2HMOy}meMVvM#!uAdBm?Wq_vx4@_m`)Qqf|qirJ}xMYS4@swgTpwl>=_MirFRl2cY`0)n>LOjc|wVroWKY(}En6{69tjBT<^r2;hyi9u*jsiusw1@o|(Fz9{PMW>51sGwC8L>52wPDfWWZKkr%i*}<aM4CLiH6d-Xn`&gqF@q^fGc7y2HDg*sDO8GWZHrnf0ei04+m*<+jkc|n7W0Ul(OFqdn>D7@u`A5%3t2_A);@X4n@u*;7!_?5jaB8btD2J0lF7a<nTX2OX)zmnuB#@=WW*#WfKhE0g2H1)zAJR0l$j_oq)dG7i&op>*4vs3V;dA%DJxV)skO6esdk_prEN*H8!e3*wn)W@u~ws2ED|*`MpH0(FsCZp1yB7Uf)PapklE+Cr+lzGy5>s7vswnD7K9f3#lga37k1-?HEAa9ILgjhx1T3FxM!`N^~*aa4K8%j;jX!LD6$N$$*G#0XKQZgF3uT)7+t9P?@P@qb#sebYq&|7h$N=XO(jjsb9JhAFldY-nrIScqY|Y66HPQh0;+-yAY)NtVG`7YICg`Px~}7OL8EHEd!CjVMD4QRNux!}x~s9>uG+2kHXKhQ8P;Ys1}SB<lzi^X29&)y&9xQWlTNg{LWIUt>cpEFsxpEwg&dP6sw+TQ7(SL$YNa*oa?)DCieR;>s8cOqt)*z+J8`y%C>$6Sgsde(ee+Mt`03O^f(o*ECqIkWHrQDOk}*mjY{nYNT0foZyVR8w7AcZ}*1%yH#1@KVmM;2syxT=@)@^iI292LQr0b``oyohV38@OA@3?s>jM6otQH>J|D2+1BlM%0Wu8E<tHY+UI8et7dOlevo!XX;bv9xOjjkY!`8ly#vVl0%U879ibtXo*C7~4^eYRP-QJ_jKtY6?>+lFAGsd~BtyIY4rPjPWSKFj%Bwk}<X_#gh1)*eXr2@r`uVUzKv1Uzau{)=VhXl*Kf*H8lpUk7!|FPgzDflx-?V4XuhL0C|md)V=N6o7=XhB95hysRT-rh{#{N4Wt8Mw%bHiT;0o~3fpa{V%B1{Fs3PMW|IYEn>xo)2#C>yvP-oZ!o-HH0T@C$Yu(Rvi(Mwhv{pvCX$C2-(Ha%rT{E1GuQ9c;tYIqW'
        b'G?Q4?qida}-NHy>3}q$Vu972n7{+ZFB#722HqB;5!zs!&+9om-l$^pf8Z9Ye38vI-j9XC~RfAS7YBiA~5r){rv`Z@>ERj}7vJ|*(W<vxeG*V1Pf)pkhMLV6@6pa+6?X>g6#_7FG$xkLJ62%dqX-zN@uU)tn3~ZQ+3S@2VZtcp=S9fA^wQ<*1I}}-u5u8J8#Cx_*>oL+Mwk$Tw-CZ<WD_GVkvWCQ3jagZ=ut~NmvkJ!4)~Q<}Z3AGfgKBJ;qiWj}qZn2(LkdW(qgrf{uq~lWX+?h7BE88MmWtU$u_)S!ty=}Ot*DzyHYKvm+J$U}(`ffxw#{f8ZRU1tQf&eH#2ttxzyc^KAt0ft+e7nj#FSk6@$-<$sFNDij71ix*sO2L+^bqPPqJ=SIa`@~-Ry6BuO*917nb20QB<QL85U(FNsSQ8y5uBQ*rhWSf~~4|I};@hCid>qLTN2BioC8#WTO|Rt+zFKw=sy`M#o5rB&{T)r%dybZrWz8B&jCY+JQ}!!nPWlWp3^at>Vut-dfuhwv1LbtxwNxMlngPW7*Ry4Ov*AtWvkBUSisoza9Af`la_lFPa4H1y_CEc~@ao*$&aX={(5tYUbLq6^$6w^S>X9wfVisdvE6GYAb#D-8Y4?#~qDLB^r?YG9AFPZJ3bsG6je*1u<q9F1AUS!5K`FqZuJZEtsZ~K-S%Mi(JxCv__Unvo@?-%XzKhWU_)q8Cj|BwlBAsv7n=CMz)q1iDj$fYPw~TR$IQkuQFsdS9`n?8u;XDlE#V+wo3}zD>13CkyvWLNl3M6R>r2;SUy9eOJzpIM$%29D{7^(Y81*8v@p%>w_9zgnzlC9uA1UnHY7<kCd}EYl%~yC<lKobZdb|Yz31=en?BoN$(V9&$*5%#ZL%p_D7IT$7rLTy+RC*tEv2w(Y?Ct@CAP)3(W(Mw_gobgOi;>cC-Bw6#&7f6<H}MLXw<R#WTJ?uvIru+`)AF&1!BP@L9rVaHpZgb)Um9Mu|i1&pp>T6%4R5)ZJ3dpP)f$BMw?jG6;Za>t6^<a+5*}n%@J)%D`*>5&@HL4TS7BoiA|Q+mTba^vuvVUFL>&!JbwGjJDiqN8kuY}Vzr?*$)j(?+|i43ZPdb6pSN~Nwl?^=Mzm3pL}NCQMr&n8SZY-jv27@9P$^ijl##WKt0lI@wT)_vDAl&b8H}vTB-2|1H72yNn{98AyNwcF?$S#Oml;I1'
        b'suU#gAM{(x^sAbUi)p4cCA6|onlRE-l4#o{wj)@JSk+=pwP>|s(Wu!#s=hYfRpz$-7U3F`8yYG$g%tR;a=C6&ftjeW8)%}njan;MYiiAR2ith1rG$z~OsrWlZH>L%WYHMeG*WYRSlbq<O;JP{O48Z#XIUX3YckfUVv;n&MYN@3QkKOVGR)Y;1wLI}8($YQXoxpXVI_)1Ow>uWAEvu3hRoEK#w?ZQu2HfUElNrSMR``aqKJ~gZAESAT-wF9irc$hUah1}NsA<!d$?jvwRv5Y8D%gUMUWE+cXqtFQEJvKl^RV+tZSz1C^j@^n^CPS6vmMz1!ZBLOfs@ILV1Upt*<icEsdeJWYzJ_%d;%Lb<LkUix#NTR9YizV_2<BWiZr9VyKM6NSh><qRF<!Rf#QR*epewgDBcrM3&YquWsXQtD5H9pBXi4&8X3`nGi8eTBNFitS*!bO0wd}8HBFhV%n}ky6$2k^KQ!%W<y4bQzA%-rmvl=sP|XN9&@B<Au3o^VU~+kM%A?&R?-l{F_{fEP@scqqKOpAB_%PW+h(IS+Jo7LS&XdBwQW?&OJb3%&09oll-k)Az?)k^Yg;KcDQ#NKXcJat1q#JtMPi#)CAC_Oew(qGm9|n%vA#>7i)gj0SZxbxrPZ4|Xc(`JT-(Cs_*KmlCYq{y_vg9q_1scfm8)#Z%4`ep`fYheee12Ya#I9ktfY-CwyjtSGctpDFm%nSTVk@)NsXjwX2}(cXp0t;X?wnVwzs>jQ7JT0MzN+EfZJ9?Vvnfn6jfzrZN2WvSVBsHwev9_d4@$83ZN(>ijA}y#Ilj~^RGdd`S-6IL)SZZ8Ov7`gs~I_iy<JgP5e0~A3SOL()P<W78FH-#UQb2-{o#>WNfLdmZn%}W(|{KEvnR1nzd;nEm|~d8(Ij~$wio?gqu}R)q;T3HEfeIu#r(DF<7m#hM`%j2(q@O!9{G88Zo!tYW$N@C2uRcyItAH+Ob+&tleU@9S@UdS(RBVZ!S$G2c5+~Er(fKeAYQC_~Fp9R@JsvO)(ZVB5e|1PH!r>N0xOvw?P)s6knq1v)<};DZ{+YCZ=|pdBX^@Zp2DRiQ|pX+t}n8M*C$aoNd-JfLvW+wPdf~y`cb5Bv2G%wMO1;ucqIYz9`JZB^ww-$zh@?BSr?37?@^Il}6F66!&hL#b#IAqo#BzwkoqN=WV!PB0)%ti(gV${q}*R7AX=<7)b)g'
        b'v-j)1=g)iH?{|?7r9i}z_MaF`VLTB-!I1HXfWl4681aYYA=EI75(-J&8h7rJ{3v?K<Nc&F(DMiw!|K>S5|JF-DSm97tv>tfhYzlNFy%gbo+AZ^(g2~mJLOnOy9&ZA9nh3j>uUhshLeF^HI$Z<nq*)vGKCn=X+{F9K@?nMu|#*n3Eczad!JWr`~&jMBB}O^Gj4+y-P{Y8L}H_+!})6%pmS<Q3=c^}gXHCg50;UFi!IwA`k->vhU~j<ll^q|W;5CvI@zo$n>0J$Y?!OTN{=?owmvvLdRxw7zpm&eBG2!+MA@a0h$5gqsVYHXbIxfZlT4!kU27xyx0PF9+bRCr+fLbG$`M<icV^^7wWTMn-DRa&Rnw&@&#v~ZUM4VTmXWrK)LRt87!yX_n5f*;OtG^<xm=+xT%wBvL1kp9ukw<wZEdNxP>D^>>$gcli72Ts$dW9Ugppk4Y}%QXMWHpBw@T);`t5DcU2ZZ-cU}Iv_qvf=QO$Iw0icsGX4Gv#u%#n5R8neId(K3ZL%F!A3Y0b*HeX%Tn+phIYZx&^hPERxB4I?#Bm{{w6v(KdF}BcDShh{0LKH(D*vcp{6h=Yy0;D?86-JaqS_jU%N1g8F1Wh&d+U6vQD4^19eC~Zqo6DHKy1nhzOe~XLZOSuy>h0l#AQ~c>8KsdT1kq6uGh!4*#$ux{U3N^!l-XH=Et)Me42X@QA_|EOG?Id{TP6&Jv6D12MI^+UN;a$^DWu=iTp~8aLq;^SN=h_~SuoWn(_BqJl_8ZhY>8}ZQ$<RX7^@nOsdFh-44W18+p9)O)MGR<MHZP_!c3!Yj?(hmve9cAie=r}OG%A1iG`Z^+l>iAENwQFviOR+g5}a=pfwU3SSW}km`oU^#uU?RSQBK5W+f4cN@W;i(Y7-~DKMg-$&1e{oMh4=^uY0x5kLWFEfi2xl+!JgK$Mwel+0!_O@141+ui3zO$!yY$s&T98i>)LwNPp)Zgy^%B9=tTZPU8#a=Egu?VWZSS}0;Pq@rY&r7Q`JV8%40WUQDlK$4bbjlU}5X0nVD^Q|D#gE6v#O-7QV1Q<$F8xk>zf-*#=BFRZ<1r4Gj12kySrczAD+`65sw(L=+s0NIow9`h@4sPzdUpCALjN}S312IS}ltB_JVXSR|ExE+hY?{f95eA~D+hR2uOK7ZZDYTfR_jc9FxkaO6W(kBPb9B$0@!_Ga>*u}h=YD<d<zY)0'
        b'wiOweo!4X|RUO@iGC9=DP?R$nOtu!rqDf*(Ap;sAjM7;o5t5=QC7?8>G=-x`8zz#|MAVU^WC+C+n-;mssL{5jZD>C`vQ!e=N5>tdNu<dEte4L34w}%21SG_>WPwFVBVdTcOL?w&issCMNryPnjYCSK7^2i@vTPPe-kRLTHrUk`qij|x64~}0Z7d23Vw)QwYM~5NVzGm3_EpP436Gu9eInNleM_Qb%u$pd8n)cUsI9H@j>b`BqV7A+I(5kM=2nXql0=fpwXwCfHntPXpqAa+Yno)rXqqBTmNac?s>up$*b@;L(=leCu9ev~Xi{x5XxPS)C~liq38I@eO)#d}Aln8_2{fu|lQu#T63Rm+nIzU#2{J+wOu$SLkji9+i2|jhX);-pM7-UMk~1WeA{0bINK%GV8mYF-r3EQ5ks2r=39%zg#1kW0qisgnm<1m05CKA)Y+HSIRTV~~V^J8<v8-yvSffU<q|redEL2rw+Ju%yDJDe9VU1&2EtW9RMX0DvsWg?1SxR8gW(XNrwMpjOnXFVkb#qcQt><PoDI?0^YKkKm)RC<ukq88Vii;%?zIV*tO%Yoe43$hRY;9!JY*i+$B&o2b%~`7$rZHHn8a1TW#tUL*tZhhE#f(Nx8mQD!g0i+$jZLW5O|4*}uv0N1TWxD8M$~E}6}2WUVyi?&wu?rgifY>uWol-i)v%x_6lE}0!05*7V=E0tYTFf?R${9ajF#4-jR`YW3u8gGwN@V6rK3<Zn`~BMv5IQht2Sb`%~&MDi$x?@DBEJvV_>x#H8T~4#bsetu%VTVre#*YINhXGl@`RXO;B5EDot3mh}zhz8j`SB*bS>i8Z8x*MHN`v7A<7awPGUH$+U)|BC=xINdmD{meSZMiqvF`rlzLFGbF--wlP|aYf-kS(Tie@Y--rn#B6P?QL(Dp0xcT~8j@DoN^I4K>c>=kjBc@%&9x0eRflu7)qz<|#IrVKD@vAt)vF{)m8}^pp+;8PH5*Zb8yjdy+Zxy{6{##x6E>2f*v8vdY)}OoW~|vo8(N{2vDTnBOxjyEQ>RU*Idip*wHVR1Mo61WHqs~oBLoD^DY8_8)J7v30}-~y#%7FbQ$$GE&}i7&DoYqD#w!#iptdzZtdlA>#Zp+P#*-9iv05!)+A*z+L9wH3Y9iYk5vesskToWv0t~}43sx-_jb?4LD6v>HWZPp_!CE4wmXjvYWZNb*X*89w'
        b'wHsM2svxvz+hp3REwpQFTSkp)jFQUHv{G!8mNgkIB@wG)(Wu7KwnH$Q%C@UvTTIrilFdM+63w+RqcsFn(?(6Awl>>EQ5y|RZA`3erc)GZ6<aGZvo#FLZG{c1Wj53b3alv7)}@<MF&i5O)-|d&t)p97O09~*u%%$CDTNxMHrUwHHj0W(ts7MtS%$3JDBCMANg!4amg``ovjsI~p{Uwuwlr;nQAW|ViZw>Y*xD_%i$<y~SffFVR&85ROroDAI&DKmqScC{WYm=u5@4oirkbNLv{<brqDhiLfh-hJBP|<6v};C786?T8Z6-@*nwm^YM$xfEM9maMq%4(5u_acGRiQG5BnXVDNv&p*jG)%aZKADLnz+nt(xWEHv{uE6qNK`eL0e_-9I)%z<u7L|YFis6v}!9NOqsPA2`fxCqR2(6S!79?m_?;T+LFko8I;ka&?!nHOqx+9+QnmQVyN0E+eXn$+iFu*C`)GBQL$(#qh!Sz+Z9Q)TH6~`S+=Z^nLsOS*+m(ZjkOw?TNPQDt+87a3c;%lO51FvZ7qrzqP8_{wpKEj3R0U@8wA^GY(=xO?An_nYLi&jiqS<z*wmOc1}s>j+KohOL87s?(UVxlsK(SnLRvP6+KX&kV^+r4jB2f03fQJoW}&N6L5j?aZKz=)lE$p1WU*p4h^UK3)+$W}Qdr2!lNys188lWSY9mF8jFqA=YbA=Ytr)eFTSZ3H2E~(DD9I79XhU06nL#a;g)*5UnwpJcMk**VjjfDUiyLT*WVBIesHn`0ZH=}KlUS{Z0EvvYBGE|9k*KsuvMINE?W@s?3(mUka^!7D(_l0aZ9x!dg22k9X>2PZ*rJNttY+_cW_6pdNN*rDWK7D;Qyayb6dhBn8P=v0B-NUWBAXObDz*Z}&0NugS1RPqVy<g*FLms`FPXG!XwhP#HDFr8n>I@UTPp!ZG1k;oXGLZ!Hm1q|t&GR9pXz6`dtf&C3|9TV`6^ZJ*!Lkj5q#Amxi;8EipS*MdB$RxQ=_IbK&)jkO5WR6+1AV}F;%lZedBw4pA|ihonrF5DAk4<(PC2BvsyAqB%!rrqzfTd+YPB6;;zeEWY|S(LbPmAZNDvYHL+`J&0NtHqH-np{dV=gXVJN?8cMym^5FLB`D(~(dRjSF9T01i76^t)T5++YSOa;`_@B!lXY%<bBi4e0^kzVP#B@V$+ZeNh`5k!U+9+wwAgbCo>5CR~'
        b'D3<YxA8f~)ablb>`*F#)DjdZQq2_h@nRc!l#Ln`urnKce9OZ@s3f}V^!upZcc#KGbq%PQk&1D8J_S7=RO#a95$qJD~RstjEFYOmhVk#&z_ud9+C@6IL56{hif6iGL^}me$NvQHj6%|M64)4REL6H@KDH$20{?}hG>)zCu(8*0oO_pU1BsTcJzi!O~<y*4WP>WO+nS4s_NY`0OnZ3s?DN7cW3{x6LO(j&Ar8G@pr6UCt3XrpCq?sC$#>|r?6$&LqAlns-OqMn^B?i%~GhSUbgwrEw6Jlmk%%~(xOC({FGRJk<&Sun9M%oKhlv)U(B(~VB7L3zcA|q(V#x{zhYb-NDfeZwcZAMBgWYLRg&}wFijgU%&O^DdkQD`W{rlTgN%AkLloU%eDwUbEHrYjiB@2jblNVa4~DpM!UxuZ=P7M5l}Qb<CEZ7`EjqQyx`GO{F1*H<tIB{Uk5p_s_Dna)ToL5yscYZD11OjOGnDlrL|k)+v}p-7Yfl@KaRyRt>~E0)HMMyzP4#@davZKGn?(O|2V=@hXDLm*a<I-3PBnUI;7i6lfui87fS>${PH5Nwq@b&gt+%F?a2$hH`!D<ef%(QTkLtZP`?6=It+bR9O<)(T54DG&)rl1!>oAwe4(V^v8~DS}EyTTNLaOGw2AYSkv%utY^;X_yGIRxz!ML{+h(i&)7e7E2n~wMK%nQMTHOHI17|B1~mAqgF9!wYJ4#qgzE~n`qUD*tBRU+YzX>qShipXqv@BS_@-VLN#KvQDlZD*r6?p8e%hAZ7i>Cj+-c<D4C`<qBbbC<rdb8+S{99vQ=K{_Y`)J^H#%ZwzgI%#(uA1<?LhKX5JP&zZhd8F&PdWp^B#7q$UV3d}KT||8G40`zeobhDHY<CoqMW2`dDGDB3F$R1{*xM#iyd#tSnVKMRFoSd}H3j9N*kIouDnuEDLDEtb~3<=NR?iL39GaS~Lc0T}uHW&`whu8B;$K61~97m^332lCVu@BdoNe|ylxPO77FN&lU5{W>X3|0`XJz=)+p5-HBaU`WlM&r|K2<-e=_N82@`nN_tCGFB^58(75wS*FpfnH?B&^I&SQR8}4)xGydVF(T4r#-mo{ejDFAZkExg)-ph!xlt8llQyC0hNpoj#bjWNAr%(Pr@LRg+Pu%T$$}(C478noWtzc$`I!VnQ4@L;7@)>fD8W{4tiDjEmc4w^8L>|IQ9(plh_5<A'
        b'7AYQfsIdPjrfa49?M_SeD_JjZd}hGT+vY&qz55XOH9bj!Ol0q+g+Wn+>1AiFW-?dI`^aLxry2YAFcu3nlCmBpOpE&0nK=x}X=50uvCJzE;@Q^U%5`py*+^CMxU?e8NZCygQb{J08%7yZOBz6pnOKtvL^PSQC5@#D8Y3EFO30QX*$tEsG-)w4&0U*3+&8<lpxQ3)Eqg4H6kE<FLs6<Kjb@uIW;9^YS~e1mlqobMOp8V%77eORXvL(G$WctJ%S2HrjiwSsq}DMSje{vcrpVT%6xFe{j9NBLSfbiCg_w<!qN3K=#@k||+DNrPR3yR+MHNQI+N7XOsy4PYtrejrYFb#<F>FaxYLJmMnyA!j*ow7_CKM1w6i_}}37diV_QQlZZ`m1Tu^MceH73CpF|Cc5kW~dXt&-WItX4Im13*wzlF%DyVvs0eC<!PjN*fX=q{>QZD5gqg1r(HRm6Z`dSfgxc)fS00_UWWT3t=KMShgsMHj1WEsgy(;MvWCg8wDDe8KEM~NSj27B8J8^F={Nr$reN_449<Jq>P$U$tf0zHY}SEkXj=m$&}g=q_K)LTG?$z%G+d7L83{MMuTWeMr|2w32iBiQxQuWSvDE8DWJ6$OGK2KGF2N<jTHs3W)m^Ak{N1gG(l}3ZBm-G7TU(8nv!8HM$~MqFmG%+#We=inT<m-w!<lfHYgh@Rc$EQMVOYsZAxvlHc1Vr8xu8QO|e^SmKC!YsxsJ3g-wCAO14`~i6~}iY-t9iH5oxws%)!a4WN~^u{NsM(X}=i78<t6Q&E&wlF~(NR%L8ZDup)1g0V!EwlPVwHKbXnRbwTEZL?}oK}~E>Rw~&swlQs^5@t0Fp|;Y^vZ;+&8nH)DJaY!7+O-u%KP>M$yWO{!noBWEO+uv<%BIRKwk?uPh`rJ7wyN}L8jZ28ZfZ1>=WVWSHGrbV)KP;JSSV#BnUYx9F|^n~tZQ2ht(hj#VYMS@tgB;NY;ALN#A6jE!b-%(F^ffH)fH`|wJm~4vt&nI&8pj0n^{(|jiRK!IBHE}5ou!D3}t0XCd{b?Sy`JaWo?BvY*x~v!QVd@&nrt8b*>sUNm$557DG(RG?k$U%0p6C2)1Rfjem!uH6|<6FKG-&vEf3h3M@RO2WdFW1SKX*Tb4F{J9rU(d$*E;YbW`X{Zh{PFHNE^-6}<b#9>kO-D6@m#d4!jMww@J-C;p2ZxPRlx_#z!dEFMI'
        b'trTkd?vhB*SS+8Vbg40<*r&Ryw$ciMW{^x;62wulh}1^VMS{f@vQ?99rWP!1wxZITY-(g_NQyN{M4Myu>SB$gP*Sr}u+(X6GPZ1{6^*kiY$>uu7?QSVx4qh#vVhbP6sDTnY@tm;M6fMZ%%;YS(27kPcXdU-A8xmmDl#k|uRF7eITIQrepm$=>O=a<D6mA53C*Nb9{lecUA(l1c$F$kMU9PbzUye%NH^5|{nk?#?%RnanP}Q;>$TZNQjM?5*DOh0+--{}P>1pJx2Cyt*>bL8Nn~sVxATw!oJ$2+Bt|Gtc|q+95ZW-EOt4WEtO~=Q^<=}6(60|4eZ90V?a?2nMl~?ZG$s<6H8e{5A9sm3OUUb8+jPG>4zkNKv|Cb*K&Zu&Y*zDKDD!<Q<M6ewh}0Fbn?KCuwuz)uH7Kopb<%AQ*ZA*95k)Z@5T(BBxQVO%w`6PlIkt?PTM@ZuJx^zg%>!v4n*yjJB7LBA5@+kImL4fZ4u};+Nfsyw)-xh9p(2!2q}ni&nMEv`N@XFF6j73;7LyZLtrld8S+<E2292^-CYwbTgdrfRN{yDAVB1Z#_-eXDmdZ5*MT(gPCZURJRBeq(vXt9W$?<Nh8!tNptbTUgW~G9RD;cCdT-L2xv9M}PBTZ2$Rb~>K8rZQ$+M4BeKbGF6#>rV;>uzhh<}bHsMAz=!P^4*7eJ`G?vdq*XfNi3dWZH^}DoERGhBXC?MO7&k2^EbS7L02qlUUSh+bOoj)|8}aQ6`IRCX8lLn3R!bSc_P(s}|8}2%}ilv9_Yy6=96j%_eE?x{3vckfvx##$jqAilVA5Q59$+3|O&fCSpyZWhF%xLqS@wRjovAXxS~cO|)p()u^^ZQY3AOWKl%65;jP!l&r0!Z9{1qq%2!9HVsC#qiDuZD*}oztYWqqi(6>6)}k?NY-<`S8H&Kv45r4W*)2t8ZCh<su|+8nn4<=wv9?=8iYqoyRT$LUQBA3hLv2RFnuc2ht*BPTZAjT|BWqhfs|QjPQ%eS|wiShfg2_95-aMb@dx{m13XxVU8In-@Zdx|^-L3u0nzoiDGf<|@TV|%(shjjiLR%HKR?2MEwx+_UU^ce4N{ZSm8kmK)O>Gfx?K`SarAQ4Xinfxr7RffLUSfT*<&wzg;=+Qds*I-n!<3=)GKT!~vo-0bK92g*!Bk?ZBN4?iph9M(jR`?9EMf~&Hrg#3im|jd%3!7xWo=lN'
        b'#IrPX<eIZ7O3hmpfvK^yY;8rg8l;Vl6-F^p5E`onv1*KKR!eLFsJ5colCe>-4K1xw=NRbQYQ~}6*d|l=YTjGRV<wYj7th<Rcr)&WnP8Myevs~zVlLV&dgF@}$}HJzZ=KerY*A6REZA8}lTb2j)>5e(`0d2nB*Yb_RQ`J0)&BiaNNujUDp#r)A;To3NGc$(|4nmZlxkjEiLxxw8&bQsZA&tf1WGirL>D#9up=qUwxl_$_w{!E7b8MH#$SHrivJSe?%gZuOFGg2X6Nae`jrKW$n*2TLo{a#FYc8-Q%t0#sQYY01u7I_?WD?N*og~GwZE0OYc*L0!y_9ODPb+$$wnRB5eXoZVVYsIQZr~RA{G5hw9Ie){CABegG42*5sj-Uqfug`WQ%A@Wf-+a%&}y$VZY~U>Lrt94JNc`v{MPDHppnnTQDse)NQdwv0~J0n-#I7NVYYx88m3JYevN~veAmzsZdcyYLseCNrq}QnXHy!YQ<_SmNlboi$<AXs$(&V3aAj#W^87ni5oR+%4`bErfAg~+BViTi&AKfTE(<h(raYJw%FT1S|XB-Z5qXEX$&E@no}ynAljK^){RwWLAEVS){-k&(<0GpXsNRl#b(v0Vz6lqt64UQ4MvKLR<IhzY-+-Slq+v9%WHnP^;(zb`18!hmTaP%>$;!5>?oknifqJ`p{)}&MTCkr4Jfbl-5E5kB3lSFOdDvlZ5l0-Ocql{vNAOlO(?cfut-{>5;GEJV@Qz`8)`PB3dN$^R>rNeZBk{8Kw^eM^ZEAb$!t?isMJK7v8u3XB*l_>x`@I|j4E3uWRhSX;npay$PF0?n8sqoGO9)zu`<%dRtjdVwKHGOZC7n6Hc1OHX*NxLD(yg&SSVt@uGP57p>KC<87yKUiYGe6S^v)6fSHzL#EGm#B1mXWqeW3{SQ4eHG@B`fVp+A8%E3)zShi+mqf~A6+?vA3tYk5$ib)N>j_nl;(3U8pH`n9%|EJf|iyCNYDf;WPEJ-FzSZGNiSw>Kz#*{f-Dk~U@MgBW=t8B%BOD!@(^5kY%Nun%}M%XQlSqzg*!x2d-gB7WY6-KS3Nt9M5St&54Dp5*JgvqI<&1DwRX-ykrL`F1isK%r=(X4GyYivSRBFSkjjj(N!r8d!`un=u+No_^8jBQ#r)JCt}TH#vSHnt)mwx(ezGK2nB>9UkGsV0_-LQ>xLJ1vsfMmDfft>*;W5nCli'
        b'ifL&hZ}<HB)*{AHLq>`=jMFgGu`3$b+h{2^v{6MOFxaoTw@nO9h>4Y-(%XuqHoxCo(NMB%6AKlW(~}!2GQ~e#a!n{v6hM@-L=!e;2ER^0Vv>lGB8Z6)$*ByIOq7go*IlzB5)#Q8CHn2gS$vh!QfnGaZ_{&0v|nwxMt|4muR$b=D7MXHl@>M)sVLGYv{8+jqZTNbg|b?}l?s|mNSew;jT$ss#T6B_ZDUy02+^$=G?v*TZDQJpwlZqPqiC^<7AsL3U^Jyn+eT>{QL(U_8k1&~MHLpYnPRM&g_%Z7NwZCsnk1sql*?mU7vr|%+bnFFP@^VGHfb~GT#I7Ku+0>TYBY%fNhqX>fA_ZKL5fnzM5v{OMFmq$fg;FMP?TvlDkRvV+A&zS)ZI#n6u&OSOv^EU#=1Z<Kx!<@eXbN%GFZkciZzW$oBsOfLt>*AqN3Q_M#Z*>)v>KKE&TOyR7z|CreY*2Akv8%Dx%1f6JRvWlSvy1B@trCL{eHvP!UFC(F$2eN>U{aWY`N)s*OZ#CaM!ALm?1r8p%b0CdQOxqQ!pA-@BTLg91p}QL=2!MADijrZJeZU^A83p@S)mmXe7zqih(NsHpxwzOPT;>#st_4MwIUl&s2Wm{F81BO4{6D#;Y3HW>GAq|g{6GDaiaT@2Udd)u_z1Xd#vMn+(nnvs>=$+XQhnuw%nNgMg@kSx%YvS7wQ%83mZ&fA7lQNDKQp-je`5kRa>0#T>&-4xR>(SfE^%8W*oXX~!S)R3cWz{R99<D%p{bdaNSZf4!r67IVqGM0eMhB?TMh9(mrm`MnUBOr)GiWU_l$2m!i&`c6WV96q8+_9T;E?cFmEB|w+TXA9~qhMsyEHhGCOG_%hHaiWP#LT-LXS{XT>}|Aut<t_{??bq<h^UGpgk)HX)Vr<8mN4$s(FD+lEu^IhFlI)fkclQh^o9bm1M=1qESx4}F%o8M%Nb>Z7R3!Rl`$z;Nl!oc+t`#;n7P%YC2W0;wWVxX7M<^BCf{w3Y|Tt*WumrIO$H*Dz3T9k5v5}&%@$)T^<h+Tq+jup!Z?A+fko>(<<{t?3cfjH%!zz<NJfaL(-<zA>gBorI_a2(L}JKIGbv~zK#fK>>Gkb(M#V*bd#$4TLZP<B0gO2A>437Nii(iyy{G@Ja>!Fgn>W`RV{${5@AcbrM5&Wy7;4FxDO6iD#Tp3Ah?1YXvPp}68*8$c|L188$PFcv'
        b'NuT=MktvKDN6P>6{9Sy$Ou#EN*x6vkrZiGYFd~JGYAD5_q@}h|2B5{TP$5)e*ex<POPacA7Nw1tw6>Ji(PK2)l9JTXrCE`tW}9M>lBC$#F;i%=Yaz5-^64*><*{uRCTcOZOEYUyD`H53nOU~2wxYIe1__$cFiB+_FEz@IV?~Q*6s0pJOMAMl8mQKbG)%G@fYwk`5?O5S-EN&Wrpi5`{53t(v)rxx`8mDSJ5<?hMFeQXYEAq1ZNB@ji~YSUNPr=Wm!{VC#%q=I_qgtrxaF>6u<5yd?#iV$`*uO`oTGAEZ#CXI+9OTVL}dcavnZyGYzb^K&9Q<Kl`_m0WfLK=8VWTtCdCn=+J-`wmL^ez3`Cl2J=<3wJES%4;*Gv8vuaLW?!OCe`E7Gxz>+AF*Kw3?nbopETWvP-9SGV9SXC<fI?~vMOKEL1vSv~!DH%nJRLxCTt%{AT-dN_9p)E8UN_Tc<DVNijq>52~TZ~zxrix^;Wweq+qEtqysUuND(|qk+g8AOP#g!4X$)LuJWGK-n&}vOmS`wjTv4}*|O<>W9EMiO|)Y(l;trThzOieVJC8}sj(^e(3YgjEZ&u1(3E1z?=lMtfPM9K`oEN!Vqn@RYbAZbZTD;pMyB?cM>ij={bETtHuFbO0>WeO%3rG2im1W9Jf3Jf+WEZC^X#+X_)328B;Wg=`wOqddoQJQ6nl8{3ssWy=&F}4Oq#<nDxMvXG8rZlCEwnZjeFp8wKl~HWWF_OknEexYFFk(eAv{Z#9swsstRH+!WS}mESDF}wNiY%y>*2HXDDI&8q8wwd(sj^c^1Syy)q|;S>_cD@XiLygw8383Ej3{J@C6q?eq-il!V2pu^BwEF!qMtfSl1^%q?SvMhyI_St)uOYef>}39cTsfKxuM?n>%$4ogqLk-*EZdAcC(|+>&#umBV-VWrfh;!FuQJ+Z#sn8eD1z>w^A=JC%8?68f_J$NRTrY)KRF~L|CyDXp&=DCR<cu(X|z0SuDmeVron>)NP2ZNfwbPU{c4$Z!aoqW;WApnllNaQnC@Xl#^t|u!c6t6>MOMn?;JK#fZdXS}KigimXN|HpbNvttCc_Y?TqLCX&WOQf-PTwW^53PP?(w9A#}%h*HYhSY35^cK2NC6q^8%W+IZYw@Z|4sWvgFW|@tlVzXN<i)#z+E3G5K$3a-w>t@#Fb7EPOY8xq;M#TkDq}sJDiv(?;qiBkW'
        b'F-DPWghHhuXqK8)s#uk&W=1TMW~|#1HJZdLX_HtPTNG1GN{TUyO{9xuiZYp7CdC^jQ$e(qir7OWQEhkESA<^e(Ih?BDJimB>$^;|4I0!0$SpHPG_6M2F^G&-WCm1;6_mgrk}OnM3{HH=VKwcw7Sf2u(LzSmOfjg^MxrcgD8|%nh}%i6Xe^r&V`*Zvks3^;n;8{m#F{o?F}8x#n^902#ZjYdq-z?BVm6T%(z{wRO+?dX+DlU+C5qcgEwMu=6kBVXZV4%=NQ)I2K`OHe8j2(<Sy!8*L`sw*ii(;x3W{kOGFeD%6(N$gO_HsJHl?i_QM87(BNo$0*byqlSlb&`EgH3>N(~E1wo4(kgqf)$Q~@=EB!Hx8P)RJaF=ksNA*q!Zv>2eJFciv#OD!@jnG$R^T1rb}WMcVuG+Q8|BubW)MXalScHtt%HYSvk*|7<kWt7yGZtIkqq{L`6Vq{{=_FP&7QDm}IOtNUPS|UpXQV~g6H5xV(B@-rXh^Zz;ef8OQX*n#`cU_Fe6C{};ETsvdfMSDU-)D9v#8hoYDiR1{X)+V_*EC|plQfZ0GNNXZG}KtyV8m)BGf7d4Gu_gXnK3T;>(mf;ZfL^979y>gQ6X@~dAG(wu@rP_R)bM%SEa3aUdppD5rwjgBM4*(<jkFDL|{ynne5xGyhiC#B-*h-TKBt6t=@RYUVg5_R#3fm4uVaW@3XQkQ(`~g4z?{MHIo&YnpD}cgDAo+TWvw5T9m?qMte6}&$G5`AkQY<0=CA~W}&vDYEWdbD`q^KHFhd~F*_wz(6*M+i(_Had19I5*`(P_b&Zr&J49@)rp=4pJ6?BA)j2jTZMGCLz^w7EwImS*AhAfrg0}eDEmh5uwTL2%HmusK4M5a0CA3>&+a}eb#?f11#ww+oS_)#ant~yu)V9_&TNct$tZFtS)+)BaTQxH)HDHzsW7BKOu2-_fqh%Sb6iPEl!jmSG8b(^X-L2)S4HlVUsZon2s>arh1r<q2twpi4ZIaPr8bLG=#z{nqRJO%nQ!8xRuq!l%P*7G@D;1TR(3VOzfu=NL8jB@u6^j)G6=2bs0aRKv%x0xhQG;TtNVH~(CXGRo14(F$8j7Z1sWfCQNvP4Hv=LTKV;a`biBUz8nMF~pkSx;4MvBTBlW5vWHW3RHVjCj^6q+RxK&H}3LQqLEA!Z{R3T<?)&06N$QBhjkm9{x+nAIsT(Xp{;iY>BY'
        b'tZFs1TSh^kY9KaEQBi10(={5OU8?3NwvA*pq}Dvv=CMUZYh!5JVAeK`Gfum*+gc4+twj=SR9KRf(>1b47_COpirZwPCW@G2Z6a1kt0Gm47A=!QF{&A44W)&mh>@iR(MTf7qM2=_cWZLCiYmFc6Jo}U2yBqZgKEvB&9xXSF^a}D4T_?%iVay?3I!_+p|xyLg<@9Gs@XP^M$v5qYK^HjHrWc2vPx+gwP}$`Yhv3GvKmOX3>9fLSlehUL{XyHvTS2xT8bjGB&5L`ZH=-KCYnY>W-XFr!4_*8t76#Iv2C@q*$t%IZH=I8MYK|*TF8V(2%|s*X{57l6q<}|TmQzl?$+}&R%L8fH5$uiqfuEFwl>9VZ2)8~n>W{WjD%7#Q7~NG!37#gFT&c~HjDve(rU3lti>s7C8Qf^HB4yGG@%hlHX|sSjCna@Z}S-FNwz4(l^ax>TMd*op*B>u)v#+uH5%C~Mok)%7K2&^4F)vKVoNaEG+GNrnN%gL5o<Ft)NKYVmeg#CSc_4zSkP+;R*ey(R%R@eYE7|V(r7}8&(Cdi+eV{Qn6ZtcY+Ff;YzC;d*_O0rV-&)JR@${}kfmmmR0h<VWLh;zZ89d(5~CHHNs_^oWUaO=MMQ0EZ5tG9Y*tegV^%h48q}~T%~_J#+AWINO4wG=l-faMi3F6{t5({Z8$wu8Nh)MU*wsR1no288O^s2iFsZ9B*rO35Qf5%f5RIciW^9c@p+N>#Y^kF|B}Ep5+Zx!yg^d)O7G!M}#%8}RL|G`di)f9CAx)!c4O1x%tZK-Tg_ALrucdM_QArw#p&*daZ7jv4#;ByyM3hE~vY4Z2!W$5hN?3~qz*Lq~VJkCxEz2V?%_Wjh$ZT0iFw!E+Nlj#}QzA2CHL`0)kwP{$sMWMv1Y1OGt&}TlR!~;WEKyWx4UL0AF_1+OX2DApFsUjrtZI@=L|GzJ8AL=CNr8(MnPjCgwUc?uV-{u=L1q+|lE$M|Co8E*kzi^zibj@^Lk5kFQz|q&t;<np)M_gxH561?G-@ccRyGRQ+Z$-DV<y<FSTthRH6m*jLk;Ha5TYp7W~A44?HWkQr42=ySTR<JsZu3@N(#~yn+7ackfPD3tr|5OQ5L}x1RBw{EJ+rPvTR}tBxunZOkmp4MYLKq6{3w92_s`gNvbv=(3UASF>4yYX-Wz*Y+{QWCW;ECC8Q*x!j&3|lSW`{(y~=WV{IA@RyK+v'
        b'+Ds`_73U&NDT<AOF{>I%O)`zPDJ=!ENfK0+F^EWwqz!5dQASN{YAuX}V`(<b(n+nT+Kq^!(UU@G*wlriMQm#f+aYAMRx4JEQEDx%8n!mXYBtGO+ABu3#?gdk$RL`jG-}1DjaE|>8j6cXFksYCw8|r68fz#<Ws*s3s9-i`DS;Cytcom_n6@xwAekv_v{abXVk!~{sIfrV1Zzc6v5l!QSuu+mHpQle7SW+LHG+dwgkmWMX-P;i7KlhHH4#OKiYS-2a;Pw6LJTFLBN#?$DV8m0rbrt$X_|sVMogNTPISeF!W0>sKu{Ac8ECLgDU_QiX`@wPSxn5<3v61^GS(_8Bvffdi7OUnLb0({i8oERO|~e}vn<VMt%{9V4P!}03X?Kqnnu7GW=1wDFlGr!Sqh?(Lcj*aV`~=J*2XeaZGtIER%MidBNWi?w@H~SZGg=YkkrZ<O=KxV(JU#gFtKF4`(MYo=T81FsWJkRv|+>x6@nxXOIA_@*33~-D`=0gooo~vQyHqZWeFOE8jO`_+7hf<#YWVI&}fRLRyAIhw>29@ZHn50ERamb(ONC0Y)KShlu}TYMMelTiLps+VvR=8GexT!+eV8OM$xudWsqbnn1YQ+Vv^G<QB@e)GMI{ji%l{prCKeGjEOU7OqE8WNP@O1BBM}6qiQT;QL7rsWMNpvYHgLVTWwfn8cg?`+OkN3Qmacu@Z83ti$>9k+}4EJnH5~nU`?)LYUMJ>XxiyFU4kU2(`9H)rc|O>Bs7_#CRR~elS~pykj4=rED5oUn?{pSVA!%zWZDXi7@)~$(o$9|n@u99h>f&Z+Ji}=O`?dwgo2|5QfRXYqLgD8EE^&MXtHbF)J;rD5?ISjv7remCP|<`X*R~06HsQDNH;69L8D^RQZm6&B#TikExyjknxaxjlrv1FjVXy4LP;ShnWUQ^K3?0%X_ZBiX=D}V-4vxVM3Yk0TPh|d`+Ge1xD{+xX76{V1j`$DZp^?*Pj@Mz%FS$Ti)Y5V%!VMWPFgzCrIrdVRj@}=s=bZdRe~@?RS}BK=1*;tys{j#mfFug`1WsYEthueu_i1J%L!PC9<_@V6sg|ZqXbJaEwTAJD9uafI%e}D9H6!~g2hE+SxZQbsZ8E2fzcBZP?pKDR90rK8%2_`MT=5nY*{K2(<sSU+X-T*nI&ZlDU)L`M$JXBq{+1wV1SsJWl5BQEdW8Zvk|DkOfgB6Mk-{n'
        b'UoY2=NUW%uj487wShTTiHcS&xl2(+02<hE7Lx1~A5W{)gG!OWl$a~z$>6D_4iZD^AYHXt<%&HV5Whm0yRI)ZvZ9;5R)@++XYXY&64QRqD8bVp74Pr<&YAQmt7_7*$Y{c4#i7RSlQK;H7VuXuhQfp|m7>KqaD#f+1NNpvuZBbeZqhd5sip3QXm{_8y+Xg7wEL%kuilbXbjaw91Y|6|lVwBa2#-Ncl*)2u3-ch#PEwofsGNWROwkr@CVPIwriW@|>(Q3i0%L-y`k|2>bN-eN05epdFX0a3*MnRa6VvvJGDYQ$t+=?1Z(L`+&YBd_gwL)0Qf(aBfSx7;J8JYs7+aa`QVn~f8woC&NqylO*O}0=gHdSidY71zsMQEdKssh-fY)z$YRkWjEwj#FJwh3%$Hf0eZV`@y1sHm)HC}f(!q@jj27>iamv0EC5#?)(6ZAGeuv4c!)8VxeBXh_wnLMXKbipGtxWM;9ZZLw%=qCzwjQL{*GT4rX6L6sFET4iV~rnJqXgsU4`ED0pU0Lccm6=IEKwybKR#x{zLXsZTEDuml&!Dyn>DJt4cNv#+yiZul#7K?0civ^;SX-3VBAjr^(Vu6M#EL2fRij5Jd*od)43KEc{sHPSsWh@&rY+0t%#1ySE$jwAlRT?TSMl{4t5k-omBWzNIFxr%vDKVB)XriPw5hQCGqgpjmn_|$*6fz@WnvzW$Y)NS`M4F9|vPKM&Op+NIN|=%cmO&bWNunafv}SElh}OiBqN0k3%3>=UV`Eu1HMWX0Yev|_8YH6`D57LqB$Hy=Q4*0#3q+dK%&;WQm8rH7upve)Y>H7u8ly^Nf-+SaqiIGEMm1#GG;OvvG#arRQbmoE7{)bZwxdx-qN7EE(PJBEt0hIKH8e)pp(+}hS|})xv{a^yA+sw=Sy;&tHiF4oC?PUXYzeef8xm?V7@0{yVo1V56|H5pP?1uRVKQtPn-rO7v}GnS28__yv}h(&GK^p}nA9Ye0R$|~G*K*RC}h(Z*%J~hrCAh!A}VIlMk5A7QmBng)-q}csJ4xn5Xx-Q$gGhXELNGbD=I}8#Gok1Bq^q3Y#S0(T8*tKZ5XhHm=-mpw3w4^CXG~-7^JpE7;KS^RI()4u|h@~YGhJj31p0lV2EIf6J|yTf@u^M*cl9>5fcy=Q5mo@(^yS3V4|ucK|&PEW`c<bp;01c#2FG<GB+x?l0`JjJGogPt+v&g'
        b'fkB9^Vxv`!Yb0Y)P*JN<STsczfP_gvP-Uz{8ih96EsB!JW|YmUH3C#LWvoFPBNZ415gIXoKpKr3MKD6Kwkm0)gwj!rPzVe(!o{OQ5;d@GCa8!sn`2uMtW;50F{0LqDGODi+DSA7Mo3bIN@^`x5Y-xsR8o{{Wo8N^8sCRDzD`6((zzCIU2bg@lLpjNX*DE578#5*l%Wj)nV~i!F=k1lMkZ@aiGoHViIkQ#q_Rzc8y3uFLMEAFQxTZ07)nCfHZqZn$}G`g2fJLRqDX0DGL$3@3oNFBdhQxcrA9J`|Nivw+AU1gi&Pbin^90&OiVEvEgLDB8zM?krqaQ&TO%@2k~J9HN>LFQ#Idl@#$bbFsGix*@9R!wgb@G{kWvv;M+Ty!BQ(mHAQow~ER7VKV>3+BX)MYtkx3~7AlPV>+EEo`q>-Z_88%^Qif9^%5@w__l1d8zf>SV}hEPVaH3m`)M41|Ck|@S48j5Q&i)d3DQ7no|O-9AFjBODlTSm4uwkt-lqAE%?nQ9ucR>^5G5mBnauvBRc38GmgB#O`#t!SA-MN<h{jajQ2L<pN{W}1su6@-e2lCe;v4Uv}0StQZ1sfjf-Yc`ECVgn)>V!)dcGDy}mYBEu262z1d1!UQkL57w@h=hWX3ldDDDU_p9%R#C%RThkFRWeeS-&*AqF)0u>EC~}f#<5vUGZGqPQwtiTtdUfkHp4-YDqK(X?aDH}`1bTo8*I&EYGpL3HA;}%CdQapN=htXQ)H|3eENK^fs#nfwh9TDlFCv-l2jzjRS2YIGfc`>O-zllwACS+O`}Dmkr}bE6(U6@M6zrA_ph&;SDGwqd0O2xG|QEAYAA~pj1iIN_3t-!UUcPz=-|c(p6$kx=I2XX(oH^|dz}%G5-AWcPrvWz)4c5r^6vjN{`WiI&Qk3()%`x?Q*w0uZa>r9j67lK{d49n?Uoxo{QG$N>l?PFm6F!9%@ZSPH8zaa63I#?qy|!G#G4dt3l#>FD@Kh)V>W}krIJalq+3;NfwF9cvTRlxN>ptYBPf(w4XO=|Vm3A+)(xr|tc;LWD-y~YnvzIFP*^RaY+~6W#R}4Gij5l3$t+@|i3X-vS+>C}YfP5J%&3_;cFl-lGFk?(GZu}A)M&AMYUxHqrW9695ZK9StZ39Qv}}ZEv4a?*B9mm2B73ePg{lFRq9oBNG*T%eCY5ZXWn_X`M68fTL{$CeOpFy1SW;mv'
        b'&#vL~n}tk=>K+F$!v!^+-eeMzhgw4i-$2uQeD`y}@4a4gL%-`e3BB_GtYQd~BFZW??(M#JBGgonQ8Zyeqf0PNk1LRWu9#AF>?{QV)F_5Zh*CBwHG(l3l0t%47E>k`r4qyvATdx-e-|G8cRR})^+TJoCR!CcINpZ}qr+U7AdEXr-9%i%wDvsS$GYL6oQd(TdwM+`c*5I0Mo_k5Odv311(9NN>kJ)e3KqkDsAwbwkzf|uHrf=e9~QR^kyMmWZDi53Sgn$6a{M)Uuhw0SQM47L#Fi{*lA}^)Y(ipWMS&7;P~=sg^LoAYo2-_sqCo<LQ!HgBqGc3hsVqiJ4KiVpK#B#We%-bztkjiakq22N1yN>AVVg{;HKHU0U%U6eIn?ABDzO)gm+Rg;<*?)J-**t4wnI><=H>!EwqjfJ48^_4^LdWWo2E&us8L&Dn^RUcwo_3XMItn|)JD-pG)z-sjD-=hHfgl8DYVgpYZ;W0A!|hnO(LR9ZK&0f)f&w#V#cu>2_hjf+KAdH#?>^d5veUkB+VvP+fk&J(vn!rnjse2#)zpBq^-8pn`;)vHi{%uY6{t^OwB@?h9!Y0(W@55l9^gI*s@y^7^6^DY^9{N7K>vV#>Og4TE@o4(Me#Wuxc~~8x&y8Y-%+YgC-i1Qx+(cY?9H6X(CmU!BaD75o#pKlU7R-(wYi1QD~^xsv{ArAyiS4qLXPct7J1)VzF4Ql&wK3Ha3eziqU|mqXsl=l$%MJw#L;KtYV@zij!$mELk&HqK!#K7|~K_(Ik;U2^305l!#P9Sd$XSHWMP0h^9nDvl%kfR0UHD6&n>SnKTMTGLadHN>eE|lVlB~l+4;pS(`CMvaJ<j+YOep5Q`O=ShW@?q|B(>QexIMjbyNBOl?#pV2X<c8zPaC#x_XHF_LCXQB2s_p*EPX$x%xdVM&y>GANdeVVR;NG?=X>gKABp(6Je@8Zyl^*h&gUQf68KEn?B5Y*@@DtyG&fRa(&6BWPi<v8+jrKxDB=sEWm6F(8r|ST&6*O_XU!7HU|~8cNtBV^boqTO&4KI_)zx<#SlmD@Mv-$to5}CY2V^V{ImkrpaNO0kp!Ti!!LLo32UP>#lLTbj2o!YSL|KxyGiAqGr-tM#@`eQAI4Qf+B59h*V<K6d>6Rv1Edpm{DfgHk48|8yiXqnpGxCV`!wJ$&#e4QCc+{79&!l21`h>QKcfIOD&6RtZf<u'
        b'O9l!tjYg@fVlbA}vL=R_V^V5M6k;<IXpC5>1k#dK79h4Xnn;P5##v;UAV!le?a44mR8gojL_&c~A~R`P3Z%+qkd;YH#!VEKDj8Z>+EIjpl9{ZOv*f!5p>tfugEsfSZ&%Ej@^1aAQGIBN&NVXxMVXMZYxDJe5JibLDABDNszxYewJRA#s2et>B}Cd(w3ehZWfE+ZkwQe8Agq|m+ht{ARJJO`prWMP8&<JaBG|2zY^{-OmesK~QyUs2Eh&jM)Dl^tAvBUUnG$TMT3T$(V?!D(BW)ToX*OkK*oql7DlAZwLNlzrwy9czlwsyus*XfJ8yQ3wi*Y8ISc`}Sh0{zw&ijS+^7?9Mr0(sKX`;rON@mk&!idG)tCETdVx=*o5_5wDO(`x{M*Md~X}@meB4oo!RwV_0Uw*w2tMBi<=G?JW3YJ+>ts6y*n%KlyDVZ!-)JbAZqDv(Ku@xA_jgrW>+pA*IXs0ftZ49<6QCclVqX98AQDW7lEhe$Hnu$nO$dxkDt(!>NNSP3%%NZo96`3q4TPW3%+bu94#jI^iwxeTYDx+DH6_v77QA))HY}zAOs-r<{ZDU2MOhqM07)`V$N}{$RjT=D~h}eoHDI%!bVzn~Sv~0+uW>YAPl)#atiIB~vO=MN663Gw=DU(S_8BC&yA*@=BqiKX2MNw>QR)b;{Dh(uwrl!da4Wh`=nU=9uHCWVbMXe~7Sy+f!WR;3cg{GK<!cl1zlw?MWP@8E95ospID$+rOwHp}K7_4a`F)|u9k|bIq6`_TuF*402)P{{FnSc#r7AT4Yv8dIJnw1h$14%$w(V|KdXsI+1W|XvwjUkLyji4l?M8z5+h)ZIM3|mH;YYAA%Q5r*IEU}=IWTK55C6Y}>EfGQ`8eHPVlUXRrh$LdD)e*A@v>O_f-%hvFl{QUeh%9Q2jkGZ;qO&z@OqyDgMYS?AWi~3)6lSQ>Y#Aa<%QH=krDJ16nAT{KLm4F5N|KuqjI&r)F##EhHH<K+DVB(4nX*!phMOBSnoALih@%=xVwq$mN-HXAgp||_wxeu>N^F**kj80E62fF;p;;CvB3Y7##feChGzFxxDAp^@w-xiQ6J_-`GeZFsFpOhh#-fZGf(;QNr7I?q0I?KegBq09F=-4|DA>e|2-Iu@kyxu?Qbiiu8s(z6n;MBTNeHAwu2&k8q*SwiqoEdR*}hDFXO|mxsuakl*Ih+Pf||`l(<ret'
        b'Dq>kIetFH}=sS7NR<uc_BX8wyzIN>jY9z^GqQyx`wk@F6V1-7MwiJ@stT0HUNK!OPG;9cHl8kLLZHrj3gGGWW#<XfQR#`^HQK}LpSj3oC%G#BKQCLf8)P*t%h_q@ojj@W%#TrXsiZoGZ!~|L@D-=|0l$9nl5S9#zjMHdaXstw&GHB787SfwkWHhFwgi2;)X|j-!WTB{{HkFG;v}!DEMMk4z7|L3N%$ZFxN-3zxOqgiejRa^JP%_3@8%PndnKY)%i$*kz6iBf|l*USJDFGOY5oBoC+My8>QbAH|8prbLjLMQQLT0dynhBKC7nQ`Mkc5dOj8bA2Mzax-MKYpg6r}`^WKD}^D5WzSWZ1T!PQ@(N3sy}+B%4^)g0?lIZ5voCCef5rX=w^+GKyk^wxrQoMAVT+NU}g?FoIzcF`&$BiBYXKXhI~!4I!juFfzoHpv^QCr9x8s>zfp%qXrE|iJ6q98igVz#*w2a){HVufF%q~G}&g&g()a4GYk<FCLpOXsF0LpL>3XCi6v<@Nv%b+QAVRAhO;!G8JJlqG>s-rlNw2|XlzoVWh#tJh=QRM0wx$NvQ3L>BO0*;Y$8U+vWiHx8W4y=s#_+AwNhdKeQ}{g8X}8mW=SRl5oIkVF_BU>B8V`X8$?i1l0#@H#Rd&V(qm{S#YV}ZO_`$`7B(hmwo3-3m58A<!$JfE)%mjMq}DWo>o+8%z{Ww1Gj7ht!J0OT6&ps$k!6_yp_IyDnI@>(FT&kzt8FaJOjc75$j3t!rG`rfvu8k7!C8T}+Qv2tvRcDQCSsY3CS%Jnovg~hDy%DGGc#nQ$y#4Nd&{$Qw&-PMb%hB?p|usZm2-3{WYR_{lNhwgi8RqsbBP5s)>B2aFY0uyv|HzMY}?h)mgz@fD($SOb{A<jl%157vIVspO_VETNn2$NCh55aV<ocDvW2mNHb|{l(NtSeqe+uY#iKMfiZ)Aaq@!(unvzp(L9tfLSzPLE-_LAkTT+<YQK(XiD_h;xgG9qOow0krF7vi?zE3On%<W|Mc2*%3Dp}6wvy0Bz&a;ISYU#hk^DAL&l-8<R(3ZupWm+w^+A*reqQ=&=SQ@a~S~k@s49(=nB}%r6B{F3#_uNLwvR2!DEw<#FYKb)_jK<~5oaL25vpc#WXrx}wwAOF7I%*nu$NVfa$ZbuqRx+5al4i+Nj47h3VM(T!>TR6>-p+43n$Z^3?(CGsG|_Ak'
        b'CHmpjkfQeA)Z56}Yhx9*w3|q#EK#;LB4*Y3YPxDLlxcpK1tg}w$8~CEqivCv!6YS<8zfA`gv>Ic$*4vxgv7*^HiT<vjA<)-w-rMqr1O=a5~fWtXvWEjQVJrklH8(`Nft!Q3n6HYG9pR4xlF4C8x~C!1O*ZZKIF6AqqfPcl`%0h5k_mhb-c9$G?b)MF>4i-EZx^6S~kv`u}OKY%QQ<RNu@Ed6k0i3x9!_-tYb?VWi-u5Zgn(i3{pfvd~LdxrH0y2hLnt-I_Y7O6qd)w@bg7QBr=pTRT|$K<)n>@X=*a(4z{biZ0eh?gt1w=HOir^X>AopI9NWK+#)E7cR;woVill@DSBMI#LC5l&#GdfwdKBUDfPVP566EPP(g^KKMbk#l6#i>?(Th3c*uFCo^MzPthS2G(Z}@Tr$rz8Ze>Me{iSUwB_e4u2>-ACdwX|(e!5F#j2G<vo?1y7EQC`S(L>K~-{+Z$FP(I%H|eVFW3ASRiz^kYNGyp>Mf`rf>=4UFt2C{z!*%z0!2`Ir_1Kg4!m@SWkDJx-$vunRk8Ev`mG0>$>Db>_e~EihM%ieVESi*IVxwWB1juN`6*5h$?X2$EVXX$*EGgG@N5^?p(`Y1J%Sh7FE8&t>0>n{<4*7S|&Djfy>nF1_Li<3cGxq)3VGZ)gozPbm`DfD(pX<5S7M{3cDnz4C!;~M-p7fGamjA_7<yH$42j<u)Dcd~AQ4O?MvMf+W1J%EmEVhEw{pnK{g2oD|AJ<%^m#*DHXf#t9iV~<yZSm5LM$(76>l+DyX4gu&V<eg>3%jYlyPAtZtNxpE!K_%&)A?6s|BcjEz=TOCl931fe_r2D@9Xc|qG>cyqQw}bvS8HMV<n=2u(V>(NSXTWbcrFA7^K9Uu3t`DZ_|mNI_$|j?{@9OTy){?*G(kMf>-R-(yAg05gIQ#7^O9{BCgke4`0{L_^*IQRMBmtZ5bt%{r7%5c2TmQNLG@}!|jmBdAlKzA|j*|M06+B*Ie)0^Sy5xQ52d*8!he2R@JxV#ML}=j_sswB8s0(s}COY1&8td2M)k|>Sii{sIe9u=t?2X^~LG7%%2&+=95;7^IxpuaPj7O`P`oo`f2|i|1C#t54NHbn?}&fY+5iaC@UmBB{XFb7x3z0s$J38f3!Fc-P0RqZe3>e*co>rteDgCg0NV_jDck8wt$?D4mi>2G<EU$kejkj5muiplM_7q{2Bb='
        b'kj56BItE6s_ol25HOQ;;)!*T+__!fc78>q7Oy!hduavPA5I$}h57}irr9e<$JU1X3k@kn|!mJifO?kg*!|KCuzvpla5}U^4FWto6A6fl;I|IQw>`F3rrfk%8&cgAH$Hu5IL1BokY-0Yc=zrEyK1xIP_fL5zh@H*eQ*Op#@8c%6IT#zv1rCANQeoPgvsd>xPJcJk(=hQM=}T!i%$jKzrM<uPgvjGMnPvQi407+k$;x}>Gr;@jK9lx+Qg@U;T`@OIOt;%i8YB^sWE25GuRJRQEemBK>&A2IwjwJau@O!wM5UEKPB?nE?f!E94empu4tsuYIiOKRLijBv4AETMtH0NFep8H(l<Mzjc>{g_YmrYk`s<i`@piHoKjTB7>h^~sD(HdsHz+62m+QHvkwe;TC?W`oTTB9`DRi3HW~{eoM_u~$aQEf!SX46!k^}zSjd|K;XbmEXu>w?;ho7s0E7=PUjILGwu+~)%hJzq_lM`73SkJq!88v}t=F5$!QibF(r5w$rK|!St-7sRI+XLM3OrlFd^HCVFih_cXL~VtJB?jG#zs|5%ss5SMMUxp$EXGb&gyg_b6c?&y2Sms-AxedOaCX>5HI*A8ShXqq^BfN&PSk=4gZ0##`Tl-Gg`O=3HH+%gC{ucLarw-|j8Pz<n(c6(X@0GDWf4UY5$X4sD38^aL7h8(&m}b({P*<N(yxgv8or`q<-t1J38XghdTIK|ZV0@oV1o~~zNJDe5hB4wpR@{ppE4f2XBa|;_HX#MAN4o3#Gm5Zi)L10!ab;UVf~?_ixiY;N_0vnkXlP#?lmjA=i9Rpi77<Jb-&tYl%mIaE5$cJ(#4-_t>;VgaQwAIV1gpBSrHPB?uIgZN~K}7CS)>YUbW`4$q($yib(|`j6-Jrln7K8bOMYYKNw<r-1hBkmMVF}qxEh|D`~$B{Q2%=tN2%ClUqq*$wU+|8CuVjnHMj##05CzVVPhRlk8zoSR)jc`^i}a(i`U^3fCF5-Q6N&8{=PZDE#*skDYP}rhuuFuHBMskrpf-UNFQ)9(T+nMk5z{V#U~7_xybEvl)_X6(vZKM3?ruX%xnb?<=y~`0gzlq+MOLuj#zBzm7KQMx5<x5;ZA&owC)kiQIO@=Ub@JvTPPh8w}EsCudBh3!f*F%gwc2Dn!`SkuW4uGLki!1ktplZShreY*bWY6}DC>vbGh48?C$NW2qBZjpe#(^4yal'
        b'QGaWi`)*mLzMFFr(-9gmwJ2A0!xE{Y##C0sY??&Q?xnI;lVaLUSTbDJwav8_tj&{IgfV2PGa8DvBBNt!A*oGGvubQIvutYU>l7L)#+flGlSoFgi)6Njg-te8r*?8*efEznn=IP1GV_qTNwlptEmyW4OgEBEO@;HFH9}3XR-!?er7w-Pxv^sZ9o3DaB@vTMGbF7m&H8zM9l6x7DpeCkRb<tyTN@X>!&s`=3jzT4Y$9{BlZ=y_1D<9Os7R!=Vwpx1DBFHj+a;90S8bm6B|)i|ot>r{vsN)p*4v_+QMa*<vu92bRAVPw9;yLZ1r!+I)?N2;Z1TzdbCcxE<F45)m76PNVIfpVP`_Nx6$LcR!x>~$nq?-7Nk)j0+apPl8wr-0qQ*%vB^gFqf%V&x<=Y!%rdt{<Nv$MOR8g_0At5AYWRodMptoOrw~I7}phU}4Le?lHl<sk#oN%bpW|>7P6p21gkfSEDZGFvLsVfn&v{HQa*ZOai^L_h_Ybj!q*r}pflw#B~YGVa$veJ!!n@XEUny9O?itRSqvom#t7;4%^0=5QLGMft9VMA?OW=fl5Rtr)hl@=9?Vr<n~%W8JEgYJdpX0SE}lS>(97Rk4FZL_<UG=|XH2-e!FuGeZ7)hlA7YACNXsO<)|RJJ0i<%M0THVSN#ZDVB?H5sc`+97GEiDoiJDUGW#s|=<Ml-N*^OEYAW)<Ppo15-9pqG@U=Dy24~TDGdH*o}ZTO>7Fx)xO74)NP8{=kw#qnKV(dQi?>$G+OTCTMcO&Kx<VNwQM#(Rv1$SV`dV{&5{KTnLwdi8*Ew`m8G$bsg|0U*;LxGAP}{&w$xg-)MIK&)V3>YVYMo3Y(-6_OEyB%Fp&(VsMge4AN4bPW67AsY}nSApsK1`$ST%_vVpO!wHr_gtyIRWHY9D4rc>+j>ut93jigA#V;e-u($%7)_PGOE6`80uQL}0?vjsM6p|M74OGULX#we>LlP1id@;PjxC1|!wW|e9!w$ZIpZH=I`hT1CyqLLyu2?`2iZ38NeSgP38jSv+Z5QVKsVAN7-A~B$iqOoIaRA{1rqOm0gDA_9|q|stRC*{&jEmVnBEL&F8D`0IEY?{<&mefF%t1zvxXxfT4%#cxqQjI3UO-eS(#-=Me8<M0`8n$AI6p%!sjj1C_Otj3UqhUxASV?L`#Q=>YB-ukEBmovpQbr0gXo_J`8dA&ex|<=fSfo;w'
        b'7m?b<QFjK-);4B{b(Pr~(AaG@scOWukeedOQcWgiBW+tSQ(>~RGc{%f0}5bP+Xk(fj|gtDnN32B6}BlVW~`%47Q(MPq+44pk*!w2n`&7Xy6Z40rbcTDC9^-y>SoQFsGCJawKa<PE?CJz6hlq--Bl4(udd~>AxFC9BOzmdeRhOOnjnRIUG>{^(k|{yAx&7@pjE?B3Q2z6_mW9S%lhi)mAG!2;K@odV<JIgTlVh%zPW~Hjj4=57$6K8p0;?-asq*E1~easHH?-^73R2``<&QJYyLSS<FY`7NM|jW{h27SQ6RBJ7ima4K(V=ZyOPpGmv-uou(VoMEfT~}O~KHGQ8DLD@)d$6rTsUS1<eb)m`gj)H)HbEM688f_uH~fVhmX(zTJ0qL=jXL3@xx#u%%A}PBtlsg{<7cqai=8>Jr=Sb(B!7QYjT=*0ExX>-NkWeKL;uojv0+p!~xyVyG(pHVDW?1(75TlVdE*(=lK1{CeNttA@w;@A>W0U(1vBaiqkWL`cm=nUvc_Qkz(|%)nTsze`-uDk>XjqSh_@_T8k|q_$0CM2V;F=(Zu1i);9HZ6wP1@!I~JZ){QJbFoO0iEsOJva<{Uv0(|8)=OW%bk^CKNNqK?srblUs9PE~YBtJg46U0e!m+kBGcqbFps6S`5K@MPZE7~!wFW6QwN-6FYa2mJU`ep5BTz-EF{Da1h^*P7(M*yO(^8Wrrb)FHk)teAB|}k*N?QsuP&QL(TGCr6td?qRK`bh;Qj|#BTP195QDU^p(I^>_Bi*%fu|;D@T9`{=MS<j@N)?F|L7ADGC5*PBmQd8jhcp*;9VLTqOv3cP`{wxR$Im)X^-9UHrJdz2>SB{D)!w_SHX)|wyIb9EQcO`}PU_)Fp|(w#Y$*?(^?N9^Y-%V%57&8lEeT3WP@0PpP_ahFjSFETQe?_D7|dqGBPKRYNos6J#B*xwr7N3~1<BWLbaXm3tP<KC+1k*p?{v4fUp?5dD3PSgNt1l;mHpo383gKEK&cgCWvImz6q%EIt|W^>FX46!+a{vfLSZZ*QbuM=0c~wBq}eed!gXv=R&PooitozzyJJQ|gfc{_LcX_KvnFVJyL8pelu<$aUQItuV1f<1)HvTPGI;7?@>9Xq8U6g&>tdOx3bA33mNF3uZF5?`rFpi!-MhL%%t(sPhfDLZ(`rguesgqHtrQ1J>7P2dkYi>nnu9iPHF9q`QxR2p'
        b's=6Xrw9RCrDPmJJFfZS^)boK>6_rtfGAxE$0Y_F_6l#o>j8vhDWI-XLXtqj8P2F7cltyi)P}ipD>$(~k*_1{j6ch#|EtT~TuF`zxo?J}^Ip41M*N|ySO(QazNLD{R$q;6F#Mwe5$MopPrZSBzqSAgF=e_QfkxZ5%^tlYS0*!N<Gg5Prh-s3#S4t{WV`)TWP!tumutqQI%{NppH|6PmoXb&dB{M=+i$Kj2Yx(ct>P(g+f3;lADG3sx5e)qH>S)Cvl+uc3YC<+A@yoiTJm_htEK#X9>-YBdZKGvP`*%#BvqF|^X%J8C#Wu|^-E`UubDvGyemU1PY%**jD1-9bqA-aKVMZXqJ*DxYBs!G8u4o&UnwaOt#8LH!o*nS%$RqyTJriaD*;?(BE4zrhu980Kx_q|jX=)`f_RhM_Hbn|pi=4_~mCL0gNF+g_qh{W{+PyUmjfnj&GM~o8SY?)Kb;u+|4~-beGd1{~f0o?P(q!HE>hRKFn=wpk5Xd6O@Vh1~r`OK)NwKjJMfB&hadg)d6Ab)!)6o(6bIYa=<EyDYZR08^$i)VKt4fueO-yf%&6|Htreo=^*LL2OUGCmOCPJ}=>$(iL(~OOL`R`8Sa-{C)i7;Es-s&nTi6SC0BNWN}V)-ivscn{}j6K|cXgbns=VwHeWgAw_OJp|0&5f+?t;;nrlVV#oYe};fqOpXjnktT6DowH$HpytB-@55E8KxG>SuzDAN-YC5M2s5&l%}#DEq6<M-L)l)&gw$KBw5?c<A^9iERrc9@q`Id3j<P{H}|oeg^;4FRSIaW0UFd5t4*6xu}TVSOEoltX>DzdTGpnTz)37)R?=6!)(^+4-c7KZTCr_x=V_%dw(_@&tP2JU76oBB363WDD*Jk`5R+@~ufJXH=|o8|Fxrv%>#-DfaV1hQnL$uvYE3dWfY^wVGHA)8V?kmit7z1XVzw$-l&z7lwj$aaQrepVEsC}!ZAeoUFV5=5Q*D&n4T@^2*-{m?RBHh$+6da%8&WIfg)6qigJl_8Y%3U&v8y60DQC-+)Yz=X8nDtEWVXdbQ88p}R*EAOY*}owe7;3@n{u1whcwl*YHTPnTN_EJF+oFZB(#Z9J?9qDBUIWgv}!~(lT_McG;N2^TeakCMm1>G+R1BbK$h3KT<*HY?aw>4f|k;%wpP*xT7fo^vZZZ}ls2YBi%TnJtk|l`Y}qYFtYn$5%ZUuspYOXX'
        b'YAv=$<;6A)CfL+AwY4c<d$R5vSgo{MHdIzNsEd8MR8kd<v|8A$6|tl{Ia%i<$^X6IU2C_}x)GVOZ88!`85R6*zcWLLmRJg`VlpC!w6B-@*``27deMqO85I!a3L_FFNgFdg)zP7<E%@&Dah5i0jXw*Sd%mxK+uDHwKwz<B2a`osE#>pAJTj`!7ZAtVI?5rxWxHR<w;B0grrh2_AH1#{YJThau|g^C(U4RXMS_lHGA$%jY8oL8hxzTscYa%X&-?BQBnA;Bq-iw`{kw%$&*pubOFz74sM$@Vr812Xl#QgK!Jm%TYZEZEX#!cXva=Yiu%#4MF|kCpO}5+Kbzj4F651OOylJ}12(gP=SkYyzWs7As79{^o+t%!s<`AfYO)?nKluw<+Qk4wZNR{|*Vl0grUia_q@x}#5!q}p$<$IX6l?6r$3{|u$lUi}HK|u_m_(*!}1y=UqT?g5X;%iAOyLGi@*OuI-g(WD)`|c^C83>K|>z~ixuMJY(mAPz1LYpdBsHJ_lqGHCeY*9=fcU)OQ)XFQC<wROFoi{R)=W7~mH=M&TRI6$V42Us%6flHk4JrJts3g%w$_T>*qg2u(Nt+R)X&C0+F{DOl(pWaZnr3MVC5Q<vG}Ic(8(d&yKPgc}5qhCi77B7}7Ay6=!<S2+RKD3z;>s}wF=SD7B>lgSe}A{_?Q89{6$Vf#OlAH!*D9Kn%_SHwf1cO&zh!TxqXm{mFZkT4HTeG>Z)+8s+w`%%dU2J7EhMH%vXVAQ6^(SRr5}gK_wu<CzbmzW<6LCKrom{CrhBeoC&t%IT8&a{$fh5<yz-(kr{7mUKfhO+3)w7)n>%HXeLnMAu$5q<s{mVA+DMYniIFORn#mo0;r1!*nWcobt4jt7kp(I#CMK8)YDQqj4SjbDG-Z=wiUT5sLK_H_re%^p+o#UxLPJGO_UNf9F?q|EySKg9UE17agAx!m1|_jb(UgS9ztY_=?aZ2ON>OOg(I!kL1R}Y*mO~{N)XWIRHlmYEh@Pb(P+`YRFo+~zuL)6tNU|oOj1?J4N>jT3)q4_>v-fot&5|#sx@ArIZiqkLS&AP_m(Za`Fi4#sh|w6th&>RY#SX434Ol^H_e%joB|jI>ddA74PV1!<Pj<M;e?6|R*K}>D(Q6pC^*H|LbUU1%J31!G3u=<vNYP@zNi9ai%Son-WZRm#YZU+{qgAF#TOimeZAG++wN}9rO@aRw'
        b'*}7_>LX?I5IYI%b)fA1A`uz6ZBw4dSltM_+sVxy>D{Dbp7u&W|VvM9)CAMKHt0=ZW*o{q^wq~Xcl8`Y(jf9wL)q=Arf`+Y#Yb7m&Ca_k~8p0cGYa3dzwyYL0lBAKfZA?;4t2H(;MmEAWt&3_lqO}#j>8qhKGb|`yyR@@k$8s%JD%BOVq8IePcZy8~3825e+%@*)etNki(lZuH`&IFH6)d(5CZZvmO?-C$PWN4*ue+`q#MM}<Vzw2TR1KP_D`2TsSsG2PA-4Nfb88kXX|qX)h>b;rsSIW^jFwGpwk=5|A{sU<QqoF{Yx#5T{l0r|nX4wlG@rj~jU+`yeYMn$H4+4kjG0YAk2(CfWf7kmC!<7MwESjbh`~?0du0_wO)DnG)f#2zELgR*lVois(N@seA+mzni8d;28qym|wv}3GJ?+%QwKsluwhwI~Lw`!@NTf8NWcOeE^>3xTVv5U63q;Z`c02rcCZe)NiCN^`2(7;@yCQ7ZcVD`^#2RSGS}bcbS(+?Sd$_d9Gd9>t#<7x$?$}NRw|DLCD72r&%04;PR*yS6x4oO1R5F6nXLn^Nq|IMlx^4UX?_^iwxRlz;7Nb$M7G|blG?r$KWUygM$!N)>)W2sOt{M32gYfDS)RdG+N`%O=$!nF_v|9|eV8{X{2vD+YEXHPxqKza;48+o8pwf_vMZTunl19dnd#-8veD!u}MABCCOvqM>#I|XMDkq8_6|TG#SI)OF_t#RC8cb}VL^k{GrVM{Q*VA)GE9EtEOfS!Q;W4^vwk@dEHmNaEk!)Y;Ylg9~ku<Yf(^+X)tSuWz5m6<k%|kcSZp&?xTE@S1%$T-|S}YZ;6<<H9?Y%6*#-go?HrUqDtxflfwA!GymdaaAkygZwU>41Ywp$^vOJbF_)hM-vEs?C*CbVryW{X&q?%_7SI_)IVMME}_HlI7BV<|u#eM7oS2_PvLrL{#WQHv95A@|oWrSas`TFD!iK!i|&2@JJ<oxm?1|6Af|w}ui1>ujvet7<C%(o(Bo5s6l!(Q4Mo0jLEMeEaLt(v-}b7Aq!}nkqyy2xds`y4n;HQb}!1wo7|6ZPOJayNr<8CjDDCEvb~He(~7(r&+giuF7_n(X~}<ZOzj_GX=I~v5O`AH$SiE&kwNcWLp%L%B>bFEBJ2b>;8P+UR@MMuhiTLOlEYpK9D(KVkA|7vrR%Oro$}K-)<2$Xo_FQa@jVOCYvH<'
        b'F-nZXNVbhb4HA}WRyXUbqdvOnq}0ppb80ncXg2$HrkP#M-OcRJ1WS3%(^XQFL4Payc{lXc*p=?MMTRU@6eTCVcB|C3ip0(L-Jmn$tcjv1lNpv!m)rUGNu-P;OARva>=a;9G@p*T!&xO8CK^j3Q)G--)`=L5wST%_dFX9|kjpARhfy-g^oyZI7ARKRWU7SLHqDu7ty>AOwg#|ewWCJ0f;9J6O^j<rt783b$*^CYD(o$_n-OglTP0f5RkDV_*|jLP%(QG(RxPPRFb!>mtT`R2Wxbp-l)Ubk!M2k9-7&R!xwbK@MWQWC+QzJuY;74eCd=nLu5(|r_HQYs(Tc=LQc+43GG?EJt|BDZ+gPn^VJNj0#v>`JB$A0AuHX2)t@&Lme@(Y3Ha3v2b$7F?34~>77E4d#wcCFm=i2fpzfPKDQKE}fl9;U2e_h$u+*?p+B(2WNAf=^?V^~Ho77IAE1^7b~6h)93yVNs<<odgGS+Qiq!Zbg}yV?@MRn2si(HPQeo0O(>&o_r8m3&XjeD|?MH5n`O-2|A8qY^PRW?jzz684RTwT+`2Z5FVwrEQ934XCV3>~h8xTN#zLY?QFArG%O>jiR#`*KJ*-md2&|?qB$~HndS}Y*1v{#h4^PQcSFwlFBqmVOWF?86ke@A!10PA-%AjTuF~AH(ZGoMHsD={O#YL&un>7Xsub6e}8+xJht7FLM1Hvb8Dr1o?)_WOl%~{B}zy9>vCojT1#bC*r}u=S#QYbKRcpd>2-Z~K$A%_nJFzrutD)$iiY!~tkQbBa@!kd*2SdMiK&{!sMWMv7SfR^u$yUuLA4>VM%FBBrpaYB1`?6(;fgkZb9DYEL`JDCjBE*$QA%ReTA7H(#`|>E?(0mWAR>q=k5-Dj?Sa<Q?6d`wn*ipS5L;2AQ&FOgMU=r(+JsfUox+BdRgceIqA@?p=j}T~Dot<YRd5Zz&u-fqw93#_Gi*^~L2u#9^yZox8W@cv8xf2~EhK*G>9S%^&8Vg9WQztQRS2RnnLAlxpDx?1#F0UzHIg*VTKaIN<-{~hM&;S0)d+9<?$(HdM$9Z@Z#NNru5P;NsFPr}3ra$13|3`j@2^*u(Y-oqBV%Z!BWT#QCVY0MyO`QGEbF`R)wvorF-5g2-E#fh(qn0wqZAbPTa;wGyJDm@&J{?SD=d`L>DA%7QZUqPlLZdDwOqG%Xp>v8kAmHOcfHn#qNuSXShw!i'
        b'H565QuF!28CNV~%XreW2QCslV<&Ce8wYQea&&$hiErkZ#Ok!9|G;O5TOH8yzC@m?Hib*VDO<Iks7_qj+C5;<o)f!PZn_R6$Y+8i1Xg1R}DAZ`IlS!g7wQR{5SS+?tr72d*+a-dDFwnG2QIb+xnY5cGA~vK=u}WgeO+;psMl4CC0*fYS)G-v&gqD~mofacg7EQKR$t7%UA#G+<G_A3;Y-?7+RTUW9Qe?JmK&&ejl+9?`QBa9PBt<Q(TWGCCQDUgsH5!du5*rn?Rg6Jsv}<h@`D*F4MvGOnXd)=Zv9)cKYNjNlL{V&^TLWuYsFP&1jinZ~ZK%zqva@3}iUQWvwKitOVVbb5mRl(xwM^Pgs8CU<vYE29wi{wGw4&0fBFiKTMMkSe!BZm4i)u*HSjtq%BV@HF#dA!GnPL+tVl7Hcs3^wNS}kDIYSdcPg9MvXZMAF^r4_bnODh<YN@GQ1ZHla=swPNnQ(3Kws%#c5Mw2CsOETL~lERFw6=+jXTE$|vEwPhPwyajn+Qy(tqZ3nV28b&Z#S&&wlTvL&YKltQNZT7pm6)wqV#=hnF|u1Wh{_vmrqtN2ik1wOjkc{Ow6iS@6h#2mQLwgF)K<}I)wD@tX*EX1VF^Z5%-d{gBL<^IYKq$$QpB4I!m&n6YBG(0q_*2qTG+OYGZhUssg;dtH5!VHXtc~(B9w+$rfi!-OJhS>RFYbfu;p_|Suv!=1qPF1D%o2}O^O*nqD8jFW>XfXlp|3{XxPSS8wN&GNm$snF{VN$j2W8~F*2D%ZE8xk*_CYzX-2ZFX3WaWGLkhWBEedjlNh$fv6v!)8e&^mtV&pmY(-eMw2^F8MaZscOv>2SjjLlUn#)SYlTw<LW-YNb6^Uh*#Y$xiG@{92GAR<&H4!!%wym{dq_vY+s}mAX!D>>gDVrqJno=zq4H}X(V5);uXj3GTXo$fPq}fTYjmb>HDPXoVsZ|zbqgc!<WU{fVP-@D;%PNAIA}FRaQfx&Hwwbo1+gXvB0#IgD*+h*%n?}W9Su8a|S)i-U(`_`1DQPn#Nn(*1i$SDP6w-@IYBE~{Rf|?OizJyXiyBKwGcwsK6^S>_w;76zAxTtZ#WGEjNJ80?Yg7eI3shpwHYqI0WkHpVfWlEpjHRkrpxDV8lQE{oOp;M0qQyvAB@-;7CQ(rgQ7l;4$z)8EY{XVgnMq>MR4^7Kkz|CB3|SIb(#fPNF&b3?'
        b'j59=R(=yoBEv#z>HpOibYAvLc+ZNQ8#HhlOG>p}@3fQfPs~Ry;nY2=whND&!YME`d8i^ZbicAbvn@Y_hnX<KP%G+hK65BGFSuEOxHp*zSY-UOn8D`l^G^L^{DwA!Et!#$a%23!VZH<&R*$~yLjX}1wr54sUEvcIsD{Ye&riPg&j8iC#Y?w5bO-4;bByAO=Xsbn0s-t3!h_=bCMX*$C6%b;gNJ7}DnAB|*7R6buGQ(Dli%UslRw_+mn#9^QNt-nm7Gq-;glJ?oH9=s;kkuyHD_MqUVi~fDt+Zha3uug_HYCEDH5k~cjkYR^)}*lou`?>nqiHK@Y&EJ)s8ofl*_E`jD`qt`n5N3bY$&uSDN<6_OBq`V+hEGrWnyhXZ3e|nWos>ps}{AiYi+R=u~8dn(HlmiY--9|V%Er8M$sa+8yT%(u-X*1iD+yqX4<x8GFeOtZHa498!9HsR@rTW+9k7WRvDDo(j{3&qgrImiWu3ph$7Lm3>r4kY@0^eF=|UthSrU(8qie=GP5?Kv9oDm5t)=`R+>uLWMO0m%|zC<h{bBLqhnbl+ffX~MQY6<TM;u+R?A^(!ZmDGG+S#Hwlx~m6|qLfHmKP&QEXbM)~wZ<hM|!Lk%Lxhs**OwvLzX<Ff(F}G$kr#jbhs+7=((`7;U7{i$xl!twd^~i!7=WR+6w|ZH8uOEJl+RWW;Ss#v^F5Z5C!tHZYdiF;y~%%`HsSn4;8CMuQqH8yh9H5u%i_Xr!Q{X_T6TwlQrM#kMsRTCrPXtlF5C!hlGjMoLHus~c@bqgvEdY#J>lD;24Xt%8`<keVV(CX7}js?u26EwWaqF|ln)RaOkt)wU?0sU?bRR@teRij5m%V%jR%EQK0PqS`3YV6mdHYSAT=A+fZWwl>v`twh+8g_J}T!xCc6S|V6hW|X!l!ATm?wMMpxwQ4q?wHsD6CaSR!M#YU~64@%v5=~nxFxgp+ir8YaZALb#3M*!ow5u#Ji$<chWm&5x(X?qvRBA$|RW>F|G9e%g+BTa^WSW_o2r!6@ZBbNIP{JmZnoLk?nW2>>l4gTO&~0N;Sv8YJS*?o|LTJ(&f;F}+8&Z~L#DSTrB4v|SHCB?DV`+*cQ#4H0QqZ$gX{%zUwFnd%L`ztrErKIW3q+YRG{%yR8zVGA6jH<`M2#At2!_zYn4y|9Vn&pR0LY{xW@xk;Y?UQuqLCRUYbC83*)^J4(Xo=z'
        b'M$uFltj(y}qQOBl#>E?HEm<|T2&l^$F&i<nH5g=+RfwX=vW#P6CIPlaw8=<fsESE4GbSu#$wL-vLSj<OL}MV*W|5X*M%p%Jnkv+Z7{;un7}TYbF{%m~t41Q#6{V=5BT2Nfm?@hp6{WPKHkO(UqiQuMRkCdjl~ZL?SsPKYTV%DgVVWy!nlNKyR%KHS6&le+jX@O~Y;9vkHfAeCYQ?p&v{tljsEZa;R9hQr%3_-ZVOXYOO}45vjkH!ZFg28#Vp(F6Oc>FlM#k8-gIg92Ow~wjsML@dk!p>$qQ=`6tZGA3D7H$nT7;suG(t&=HnCe`i)}=0ZHq!8D=AcJ%oUnU%G6sGB!#G=O|gnBR8d+?R#4SgP)luT3u0{8t&?K5irTgYXtW6hqSy$u84v?)MU*I_V=&0A8v&V7v})0#YRg6xT0=oeiVYQw7}<oHEftecV%r)qvZ-0ND`r+UrovbfYHhJb#+JsCSR%s>R@+gi#*0N}%u%8Zv0Bk;WwBP-ESB0VZEB6QrqPYGnW$4NjVl$Erdnp$*c5D2K-xm0h*M@*jfjylQ%Hi+Nl?m7mWr7XMXaU~Lo%~P84*ZCl@^xB3vAOU#IsWxGGb#?+XGgNTE^O_l#Pj&u~x-xEvYt>Sd!RS+KSpuYa|+@YhuuZV>YI<X*SWUn#9qK5h$h;X_d8$Z5bm>)QKW2m9)}gFeaqh(X}j<hQ`6PMz%Jskic3b+G8w0Qfw4s6(-vih{>g?lwi~uL0LwoNLbp9qhhGlVy#9tm07D5ipEyOVYOo@!a!DLQMRVWl1*7zTQapZmXl4Ovc^^qImwpAXst4cl`PegVk|{bQB-Y4Eee|^klHrI8$(KEv?eBoZ8TY;ODraB8EPsf1gOgzNR=BQiiV7tB`q68D>G2aWo?q!ku1c8t)nv}g|?)ulxYgFw#BxJEELN{tZJyNTN=d~Eoi9;DGX?oW~wB>mdw?gDX69cNtKP2g%}joiEXHA+fy2WwKi5Lw$?31gF&&Xh|yFUvkGk5ipr*KLsMqk7Bod@s5DzvHmz+Mjg-|SjM0l~D72O$LN&IcwT+`1l(JYcv6En|Yev%us!Gu&H5+3_ptdTIqfn-yDP;w0*+pTJl9^jkipJWRwPwW)s3?|VlG&AkTWoAfide;J#k5;k*rsfw1uENZ7PVtRV>L3AQ7p1-u(EARS(T$$$&9AjDu|6@(X`7J*rP&Jz^H**Ov+}~'
        b'v6R`0V5YR10?~@Wilb_hjbhd;R*agNZHqLhwlYj;hGa-4#z3nUgpDL)M%Ab_g38#I%GtGIvo@n-l4i1-K(<EG*xHt`Y%^^eMuTi>v8_>U6{A@VYbMcX)s1L2(M3kv8(6Gr*)3wL7}jJ~(wib|Yz4JbVNs@}ZDK`~QMD$~R8^$f#f`NX+XZN?WM<gZV%RleD9II=3S^j6q=coIYPKvWR51c(RLo}7A!;JDO)ab@)r(sdTVk6i7PBQ-P_3&oCR-L08)%JVNog%8iEKnlLTHT!LMXAK+A(Vs7>#WiH5kFEHb^XM6+o@1Y^JfairS5-8!4)q+K|kR2q3J%S(Qm@iyE?6*wvFvX3;X*qhh42TLfsL3`W{hFsQ6zOq)WQX|`n=jbfrm$VpOZ8L68E6{yxKjj^b-YNKpq*2zZHZL(WMXo6*<RyB%cvo$2yii}kji7Z+`#j#Rr8mOu*qfr<%Ya3{zQ#4U%i)5zCrI?ADjY*?uiW-8lltS5MrG&OhfVPZCW(LVjX0k!4vMg#WK+IUiG-GVT7E4J?*&8((2$5klTNGMG#*A65Dn_GeHZ6-9wl#`2+LEItsEla|DQufD2$hj-i!!Y%OC_epYh|M)R81RZ)nwL2iKuLt$qZQ*ZC2To1riM-3c@X;YB5@iWQswRnYFQOM%0ujX++X!!z9tOWhSV$ij7-gL0KlvnA1X&X0|rbt0)o~49PT2F)Gpu!kJ`PgeA2}qLXcnVzFx*RR-G1X3c9-TG3W2v9>Ub)g%@%wltb$t4NfF(V)^+EsGV3ENoy2BVws2(ohzbO-xL*i9wc3*3B)GVMN6Uh8bck0ilHnP>7Wzkp(1eC}J^&XvQr?BvN7~XsD2@7${0HAype#wwbI1RAy1A+Q|w~sL=^B79>eROGQ#eNU}>MhGqqli$zAXmeH-EtXoBsV-_tS1-6S78pLcGO-n4YjhTuyQB-XqXfazR(QR5aqiQP=7>r`Z(STbT5ZWX_NeMQACIZq;DA1T7Sj-bsEI`_g8Zbg>6H_3BhK#8wipIv#St`XPgC-*zLYh*vR*H*YlxU38C0L6xnzET&7Q;y<+KshghSIha*#)&NrqL~9XxfsEV+I;RB(f~DB+ZqZGFi1PC5bd!Sj8!{RHZg%3XPiEN?TG=ir9dy3AH3^Nt#xIkrOeAw6O)W!h)DBQ(+LQY?c&lOd@F{6lJ4h5V0E?jj6R8WYrWx*%Yy*'
        b'sMMPksw+hmiZW4S6eK{AXqsDPl%-jNT7+0F5-MsoYAa1)Nvk$&+ijASp<87YB8^&@kVaEAG%UilH5*bON?R6`jkOHg#U*IkW@JNXBPkR`U=>p;k|P+XGD?=VjJ26I#$rn$6rvJlOEl9IKuSepV4@Uj5fWP^TM=p+SW{4v)fgf*Ff$`FSt%KbH3o?@EvT_ZicJ=@RFf+kL|Qel1yN%L)JEAhqa?{t%`F=hl8qo#V+A8B+O(orS#78&F&3YmwQGh<n?z$NK$)l*8I?;~DmJl|D8mCtNhNKKw#BiiG|7!gNSiA~SShrlVyQ7;q}eo@M8z0sOf;4n$*d%sBUG8GDoZS-255<(qf#WvDVD-T1W=h2h?xMRWY$7y0+uAO$dfXdQM74FLsLqbv9>fx8(5;FMMknnfsGO|HJNRZB_gPbjgZ9>)P-hcFtaqRNQJd*p<778w$e7kHpPumQCJemXriLPM3ti!iY+B$ShPeW$|EWw%2e7ZOv-C)t4z{@hLlkl(9I+)#gQ!1R>dZauwn_5WRnwAG|3YYQZ#K@6KLBO#ZgAJNLbZSYNyw2t;$naBW(pyqhk`7p}uyw7(CY9BTPcYqD`hz6wGK$45CJC$}J|0R?1mOs}?q-s77cpY}C=Qsy2;{ijuXlwY4OxB(bO^S!x>85wzJ&N)d|Lsg!Lb8K`EPXe~5pBt>A`Ggi|nC^fb$mKtg`pvI{&87fGvqhm~&7>uOENl<2+TDB!DN@GZ+jYiZeOhZam*`Z4%CAFJXuu&3X(L%|!s}zlv)WxP4q)Am8C}kO0G|EvSLRd>;q}I_<Hm1!RB*n8dRi&dEY{M2TZCKc<#<eX?w3`_jO(g{+#aJ^*V$&OC8ce2bk)=sR6j7klHj0^IgA_?qG#gQ2B-m(#YEffNsM<_M)K#-0ZK9P*Z3&Y#mdLX!Sz5(xu(Hb2Rg6rNXwju+%LQXlCABszvsTn;NXb%VN>eEkO<}O5O_NcfHms8^Ce%rlBB{1EAt5MQX_AV`tus-y%n?>LG-0BUW>k!$Wr_xAW@#$KMYc6btXPVvEsEMSM%LPfTN*5s!YLwZBt*3vQpKxA)SA_lGL}uYF-?lf#?_21H8HZ34Y3F@LRyPeCb6-K*+XR7MXj`KY)0DAp;F1AHi|VHYB3to3{4bL5GgS=C8CI}X(_FZsMyTf$*GM+l*E;0!L2AovX+LySk(z^mZNQL3stnOiL+Rf'
        b'VpXwXwkvGPESXxdmX(GYEZD5cV@0G*Ya1}yOhhEc)MILGO@i4Hwgk3CTPoQLX;NxKYz4I&TNZ(qwyaBK7^MYmRKTn%w$_cYh}yJ9gtnxnlG&`5#G6Gnmd3+s%Ec+G6|*Urtl2DRwk>F}Z5FX?YBj1Pv|2S_HppuQi&3g8R!v2y+M=*pENo~qEk%t*ttO4NCZlbQ6%5I!6oLsMn>0$rio!{dv{H)EvQ}Ab8yTfFr8X_4u$aY0i)?Kc(QR5b#tfAjq^i(kMMGt6lERrvY;8@pqb0R!X4y>DU{=x<woovXWkt248r6!?t7ynzjV9S6YbMqcR#w|)p_Pio7*lPlH8#ygZA{HuV=E<ygo!qd31LXliH%CxHp^0Ji&{Yus}!+KkcdqsL{$`Rv{aj9j8s*Onzjnsq8fn(R@4f>qcVbN05zfwv~6hE(Xeb<ErP}<O--8>36!R+QjJ1bprW?etus_)wk???z@?Os(`6QIXrwUNTGLAynINJiXpKp>EsYyu){9#eima5&Vl5k5jkaY)C6d-=uxyQz#9I`xwoMw?)D<?#M66cU2wF-uX`05duq~)+%Gx%`tdWSMvPrWe4H!k0HDhdBU@^6}$)iziv0}lEMH)4+qL8fGwiMb~l-WR*q}Il$*wMCvwI<lKNoz*YM3#y&5>)}Bq_J8yWuT@Q%-Ge0F(_J;%^H}^Y+|Ei)M*x)CSr;u4FMXW%`|EeB#323GR;LBL{eI1wQN&m65B~3LYgequ+X;Au@Oet)f;UZ(W<GoFtmsSl&uVHOl`Ex#YK@Zra~Bk)M-X*GeTrF6w=gbkX00G5|-N$MGUNMEwNd(1!@+XRAX%#qOqe!wo23yqM0T|0GKNp2xvBvsH;d;HZ5BWQIstiMFwa_*sWP8G)$n?GiVg3u@Y>SP@@_~QUMjCM$uxKlWI!QT4tiengJ=1l2Rpt)Fe?chSF@nn-q#lSt%n-+Z!54hN-G#nKp_ti)E3OGSgJF&^D<ywrz@p)}<&w+A_mhHl>Sb*3xXFY7#O{mYNMInOMfmHqu&*3Sp&_Gf1Ig8Dlc2nHE}7Y}ClWDVe3F3n`hH)Jzh|7-*Fk+Nn0iwwQ`-qZVnlYLTSCnFNAZ+B8Nq!YMW@1W^`9v_{Qj$wtYUt)o(7K^2V~M$Mx|RN7Gx4M|NEfD0C}sW!zJtr0fHG?>a%vPokl45lThn%Gj&Xr&5U8%D8NGe*oP#Yq_m'
        b'p*FEwL1;2XhGNN@XqZw_6;PX6HH>7F8)HOT4M@h+)E3BK)YDllDYj{<!C1(tSu1FwwT#(p7^b$Y%%;MOR%}tRET+a~nW{AwX|P(!rL>II7K#}fOGTxUMkcb%D%!C!qO#V7l7u$RttO(;sI+LLO+qVZ%Ph*u+f@S^vodJ4CbLO~+6_jkDK<<ZDI~_I)=gr@wl*|T7*f!~5vFTppwzMyCJL1#iDD+Em7tW1K%yWhNXkT(j8a%i#L<$-Ni@q8Mk!?`QZW{Y&}^E?RT5N9mNtw`+CpL=kQS0{F=-~onQCRFQArwswG$DMFt$rsL2af+rn0q`+e;CwjJDdaQAm}xMX5}Li!oUx6^J7mGYoA8lPQ#fqe^NpAxW8pv;?7oGD#_{V#pg<3S}hCX0epWg4+^NXr!Z3Ov5&&Y-<3BM37pI8l@?bZKG;3SldjtlGZ6^v21F^5XxXijj<F(u$3Ap(NU;145Es|0?8&LY+#Cz(nYAYqPC2ZM%gj8X(lXNV%EmhGA7e917tL4swlHVWTuA1TS){kG*FVj12YMYlGxIfCM_aVXtAj^jFn`fv8@|pXw@>KGbIIM12)1bikYTVS|dbAiIj?D8fGE{LditaF-&77!6`wt5K*Go+KUlUV2UE6WKvjc(`c-g&_E)V&g+pHh>8uc0T`@cqKhdkm83G!l0t-*z(moLN+fK^K(V1LVge-5qf%5_HUiP3M#ODVi$<`pwvvj}n3)>ZQq)prOcNTL4YrnBD9SP{nIb8+h?1zIK@qW9$eUv(gH)-psM3gO5u;6tEX1*;8zGq?vrM%RB#TK=tSH#fWtxI9ODtlvGh(c0%qY}M(;-u0Ho;=0M8zd4B3P6SB2tpFS%nP5(P~J_O{CV5utl3<n_|->V`>u8!pWILfh4v_T1BlkVOtHdA)6>;Y5=XUlD0P5TWn!0*`=EaVz5Y7#-U2e%+<3cnX-(m*=E+WW?7a@$*e(ZTMW#Rs3n?3tgB4gvQa2CO)`aPG9pHhi8E6ZTV<@N7KN+@5vC%NMh4AA0iiNNkZCBRMz#z>2%18*ZI!hYsui${Y|3V=QA}FQt+BDRYZ{_yj8U|t8&#QB%#A}x*09ZL*0dH)8)BJiY_t|>lWCeZNTX70Y$T>E85+ikswC7@QB_7_O`0atTAF1^goz<knK20(N=>pPY)PzSHJO={B&Mclvke+h%rwG`Y()&3K?b8jX)Ie~V^OhG'
        b'YLiT{R!eM>Y-o!b$yu{f88D_cD3)v{wKm&HRixWdjjUT6M3$n)*eWAn){4fGEwWo0u^U*eV6BSV7PM+8+Zz;GjT;u)O;T;B){UzskxH3OL9juw0%&AXCd67cilw$>N<o@5+c8EGwwl`%39S@usIjVMv8>ckt&miu6B3g&no+4~rkM+AwxvX5SxhP!l+r~sNle-{Aec#DGbD{{RRv~dR#H%nV3Ib0N)jZ>78)BFlL;{zMVX@wn@c96Gg4)gZJJS#&}>!`G|*&hq*FB|MU80@l5AAUEM=x)1&WE0X(g6QjDjT$n8ac!qDm7YgCd$3C7UdeWST_MktG<2*x8k%QK~GODn`_rX)%(h+9DECf|*99OsR%z616o}D+*TFDUFr36_{4WQ*5A<Hq_Rl)M(X4)NPGq)J82usG3$ajS!V>h}NPlMQGI_8p3F!Suk2nqD<LKHdReQnn5B(Xo%RTHii<CkwR&pl3GTHQpuK@gtBU6wY0KXOj1pm5sNg#CZfV9rX-amNiZ#qlA0RX5@n!SG^9quW-*k;Mv7Gez%ZCnL{f>2V-o>1Wu%EF%!sg&QDTZTnX;s{kcpctq`;IGOIt-_7}QiCLd45#kzq}=ivfZH%94#Rfs;nSCdQ>Sky&Mtq#21Y(3WJ1B?JbOG>J)&DiT3h(=?4XT9a!QF*K?*N@S^)$*C=jBH6H*D5en1lWiL)t(CJiNM#tNWo=DNb;+8sS(IgMnNeC{O`())B^b%Awo0~>YcX2|Yf_D(*x3rUZ4DKQq|^!{o3}O6Ha4SSCK41dr8KbG7P75^Y^1h{t3_>*YR1t;ZH!}Vm8jOOlB;Dcs)|;^pxO|o5V4BNW&*Qjre;%On^tTnVp}$97}y1CQr4NGYe<_G$ORgKEkjTWYTFuFs{kpsVz$VFTVrZ#RaLNTpq8}@Y9Xv@NZFfcwFy&9m0+x<WSOy9wpKL_Sei^!HbJc@GEy=M5h+b;Rwy+#R@l+Dqiwb^V`(Ba8nI2PO4y=SvMr=m#<I4_Y!uk6X&WtIRWlV8wl>LvwkoK!$tf%vkc$vm5Yer+#??iwwj*m`$wa2HY*1QLTN>IbHp!@=BvPrU)RQ%_n2RVhj6|W7uxz40l|_nTf+k5VnN3#2l@&&zl%*QQ5o2gHYD%=0+g3!2W)v%Bwz8JQwpDE*ZAEQnWQf(Q%NmG`YGz8ADKv^pH7gj_O=7DhhHOQKNvw=Ei8Usu'
        b'Ha3#WCbEPTsk_b|EG-gRve_D0VYP_LV`$rK)Y6*;8dgNnsw*)xmaLM3SSU#qf=H~HQH+pTvdUzr)+ttE$x?+B#Wgc!no3DTN`^)g5KT=GAR#40TN=i(8Yo!VHYJs%g2HX9WNRs{O4(MxwxP8RW-^;?lFY4GW}wontZamArIJ~#MQmz<)@@CJY?jGwu~gYBD6DKzwpPZhC^Z{4+NreJN-cn9sGCb_ZAndt*(lnen=Pqo2GXqAlxEtt3T7)%wxcyGX(_TpWKy+_g;vU}(ptr|wrwGc7NM0UHc45c#gVL7mXeb;Q#Q(NO*9PJEm?(TtR%|?VW2X#v9)EBEj4OuRvL;T$(AXTSdt?*&XVn0TNcR+WeC_djgw<qDy1<?0||^t1Q;N;f{SKTH6>*WB#Uaq#bsofB^FJhBvG+s(nx}~!fa|Vnv-IR8L&Yc1kp&V<=jz8LpFt&nGlJR3T85hA!8`Anpm=iqS`eE%t*$Ki%C&x#TqMSZA>by8)YmQ+OuIoww7jPY{G!HsSTtpsS9L@Z6wjQ)LRsov~8`ZsM?a)w98vj8y1>n6@-mR8x+~KZCfy{jfGmMs;pZfWDOP~F-eAOMoSj9D%O(QRi<QFCM=r?D3NG}p+q)|Y=~@aOw~k{wKGMcEZS{}8D>(N$&4kiZ9r;+Sdo$_lPfD)X);Y)DY8tmZHY?8(2*4y*x1`vG;2n-D#oZ4tt?_eq;0ie)w5BnHrZP-Ol?dAw!n&$DQTNpNRo`9s}XHQwoQ<zXq84W28?XYGD67^rmc-*Uhw3gmbH>vH8nDkCQ%9-MWWfJi85A9EVDBtO9AG(YBq?Hh_I3+B*@g%!4!cc(-z5!(PY{!qO@!lsHiH%t)kmjjc?Oifs9ft3dj{pDJvE%Hde|hq@-o3Lo-IUHrXvq60B-zGL7WNEZb8hv?*mQ8rFg;V+*@<ZKTvUI@&E|OKFl=Dh;;O47C`OZ89=Zq{vVhw#y`>1hy(NOZ|69q%ox?Nvl|<`DS+f@0XC-CZ?>Qno~)(3u#M6ts4?m7LCfewxb1&W>sK<n4yvtsomLMxamxy$W&VfO&ZW>sJ00yHj6Nd!fd4tDK<iyB%+u_X)w}chEj+FVU3uvP)JryB|>7+W@~Jg*08m)irW%xwkncKVAZxVw#{25n9^nhQ&U?KjjASDQJHK7Y{ZOdpbAl{n4s8AX%%crma!zN+N~s&SlX$GjA15bjWS}4'
        b'mQo5diGpOzF=;7jNwJkCO|iB#No6Y(S)h_qOF)*2(UDD>OAv)ff{d}7W^7cOVK&=si!w^K!ciMyqPDiCW<<(iCd%6-n<&kz8LKoUn`vU2jMQdHMFOPEwz6wcsL_cw);6k2Efku@OKTRYEg06UZHS{mXw@dtQw23LK+&`qswFikmQ6EeHnpgf0HrpQQd?@YH8n<J%*~@knv!JJ+ZNcCB8aRlN}4QDW{W1%G@_YB5te31!zoN{8%2y7Q!#AT*rRPGEs`o0MzOPIjg}yaOtEN-F-<c|OjI>2Nt#I{uv%fF#zq<w20}EmX*O(@7Exs;ZHYFGjcu_EY?Riikf>>*8YLpdtXmse+aqQuqimxxw#}M`Y8A3kGevEfsM#%8wzimRrna+X4OA7eA|pwfn=*p}w$jaQ0;0m26%i7~%NA`}Nlg}v)QF*G6_#maYN!^GM#UD$nzpkx6)d4!Qqr+ACR#E~icpfP8Y0?kS~NnIi6$^KvZ<zxHf%zfCMGE|VT@ZdQqv(Zqcoz~618I_B*cKREmX{nw#=y*6G^1RsHA3)%G+vI+Z2|}Z7qgVR%VqMva@8Et+NYBt6~~6ZMHUw)~L3{v2AG7Z6;AEq>WOg6vHTDn-#K&D6*KNF&i1Oqc&Nlw9qV~SW+ZSghgdUM3t)6ELjm2TGmTug_LLHI@yJ0!zHBFHq{YGR?$$F+cH6tDpiqdO`6)FZAvAxX<=JyL_~@#m55t0Hk4?!H7N#W#MvlPnXr(wrm0Ga8x@R|V#YSx6|q*v+S4*yAzF-)MF~}lHlU?s8fe&2lORb@twFW1EU|2uv{|HNG!c;16xJfekxbDFQ%0l;Q&QQc%1ty?H5iCkwrX0@Y=*3xN=Xe`%7{cHEL9;}7L8G(LkQS5qMAuY($pIXwWQW%lVZh^gK8NSHk)L$q>7Z&K`cVX)QzJ_Y9ux-5+*URG-VA8&0-ohDYT^}GA1;rHj@dXEQv)X3o@iEXxb^V$s<f8WKl_&(lw!xXp>EZr70pL#A7LoCN+$aL8BzbRV<QINsUEnQzj`h6x6abvRI0eqh@WArde4MK(drgW}7IK%`FokNtvOHYA8*qnrdcROKdTkqzxLxmMp}KY;8oF5>iSmvXaS(lMQ9FW<t`+P?Idog2QDgsWJefG7^L|N>EV+lFby_Xv8v-8e|(5gtm-qZK5`@MO!4zV#PF4sHCFC#RiFDQKMvILnS3DOGc8?'
        b'Sj{M@pvbUM8HP5Lu_iH%6sTiGQAI|A5u}qTvL?nDQVmK`447phsIwHHiKI&!(#VLdF@}pGq@|G&OJNN}q&C(yl{8fr$%!RmWfmngwkamqs|MJptx2t;Qf!4Jwvm|;SS6Kdg>43{G%ZG?s}|cE6@s>HAhfKk(iOI>Nt8-SFlbWAtwyYs8x<KWX(MA*qf;p(Vj37q%`}l|N>W&u(rYso%2^^JlSZ~Nl8qM3Oi=_<Z80NiG?=nj+QyJ=S({dEsL5=WN?D>yCefsdixo!O7OZWPX-Nwu7B)2%5SZI*B}~}GXtZe5Sfs{`8lc2Rv4dFHvl)=s#<ZHWMyxCn*i$M+4X9;pO<P+8qRf*Ok}WAwX|kJXnN-Z8mQ!S#1XO8iQ#8o3D>E#U8x+jJHZW@`L5pJ9DOnneN<k(JmTjoD6{}4k*qYiJO`$ebOJuVtHc}c9u`606iy~>YWo%0;G}zIFn+1}knU#{!h|#Fj&1BG;h{>rkRfN)Pnn;paGbuAgXp+XGM$$5B4K@Z%GBRvKWU*3FDPu;`T8bf>Vp3AtD2fJ*vNRBxDF$dMsHD<Kgk)scSxJ_fk&@O}jI_x#q^2gpBpS?_7@;#F#>t9Gl2ai?Af*j4tOXS&#;ju6W+^i%vS3nKip_}1Y)O^1rmd<)8VXT@sS_luNER41B+ZblvRO4Hngk@Vpay8flx%He%w;81noS8|rpic^RHYUx5wS+mFeNl<8VVRTjbm0yvPlrdnTlw}5hFs8i$+AFM#j>@!X&{%Y@;S=hyrMppn)njX((Bk#Uv4v5>ZA}CZsgkCfbyww#GI#Q$sa_TLx-uNwXqJ5Qs?063r5ZsWQlzpfXBq)itJ3goQ{@(voBvU_~QP(NU^QVl-$(T4^xKf=L;YiAqScA~7J)C5>5OvQb8?XvU3YLX@Q<!J}qjOeV5vP^6eB8JU?QQfS#oO=Q|;#>O^)l0w=^BFQpsqNdYHqejhPED5t}C{k21HZ&H7n?}hfQWZ(G#+JfXN=p<`7MRH*Hpz_^DB1=^jT;(}jbI|8iYh3~8dBRUWT=U1s#{1)F|DK_Y(=#)sb;}SN<xhmXw@_(NEw7sVIydxAeJUfTg#(;u1IPkp&-<1jikzBXvL&ShRmgynK24mD8y?rV=0kpHIqszktCRtS|SRxNewj{YGyV;Q)<#AlOWqk8YLrB6pU$Uu|&jH5>XWs7}1(2HZ`*fps1u~LNt_&'
        b'QcDzsP@++j8fB%CFh*2j$gHJolvzZKMB2)ti4i2tELO&Y7AjLLfY#AQr46G-WhsiW8*LhsMhTWQZBmMAG|04SBT;R#jH3$JWhm8KOJ)_Q*tRjE$V3zkO)$oWGZ`ePtRbo@#fxHykrOc@p(GP93o?-~hNReKWYZ*#n=LjL(xS>`p*EvMN*0YNDFLFx0FY)%A_)phGe#v8VhtkAm?~OgCf02!mWh%TQmRai1vb$(D3S&lB@oG_B}7uAC7Ok(#A4JkMq1E?w4COstqDsFnKo=FY7|7wjM<RFh?`7PNNQ>`O(?Lkg=n>_Aq8P9qgJD4m6lQ^l2SHifWk<cjWo$Iw8(7`)F_10B26Wd(Jc`TBpWisX$Fy$8pedMGB2*R#HOVd#i1gTMWC^O83iO!iYYAx8)(`iYZ|D6BrzDq&{GJEl7^8@QK~~$HE7kf6=Jb$nvJ6pMI{joY#E}Al1f5G*rc>=qJ*szR4qwJn?WSTCc!2&VxnYHQ5z*>G&UtEVxwrSWtma}G;3*u(6kAOg^Y-^B8q_!N+yY$OhPusqEbz>GzAznRBd9Zp;)XNCekU0V<MAULcy|_qQ-`nB%>sTj6`gcVFi;}CL%FO5XQ-<tY$=;7R94uV%Rnfl8OmUNhukT2&q(wrjp7`$r-e^)fm*nP)U@=iDtBEW@?fx6G;|HHiJoq!uoAowks7ccH(Umn=?cjF&NuRW+bwS39?k$=OD1HMP_O!)=@T=&0(pm`P*xzjI@~4mRegBV?|m_(^*Y2*=lMw+Q><)r4%(0GFwb6f@WrHi6qeyG$vV%8dB3uu*kJ+)r@5+q-d}<k+#*gqhhU;w4*g8nG-S^iqgVqh_Go)Sdyz7S(|9IhN&wSvH?j(l#G>=Y-*ClNoq?GrfLi(OKW2#TH46UQ(;AdGL5lpEw!z*q*GaB&~1}y*sVooMp3I7O^9P;*|&FMqa{|x*4SlPS&bo0vayO1%-Aa%Y^{vNR6tf?nzf|Fl51vU(Ja}eYa3;4ZBT4BTE<~o){A7QvS~9mft4hhiJB`LB~@b9jjGj*V;HQ;%`8x(Voi-$LbECa#TrPqmYFIjlSIz$v~8?gEi+M4(rn8~Et*A^H4&s%idiBlLZ*gdveH@`Ns3@bq)BFL6*A12n571i%Qk7YEgM41Xj;lv%?+Dr1R@ovX`<B3QI?v~7SxSWX(LLT5wcM<lW8kzDVjDgSjaPFN@cdjDuCFQ'
        b'gIXw=tXfl1Gf85hEEHmxpirwyOIiX-)h4uRjFz@+TSTJOS(=23$dy1@lVym>RFsvi7}^%rS*F<)GE!`bwLI<$GFXtMRaRR;SX)~J+8b=3tkBh4ETblEqf~6ED`JaH8JVMMGc#IJZL@7M8Y!~O#x~kiY!gz17_=5rlBCHR){>2w8YY^IYhtk~Gd2|=X=5gnLqVF-(i+K)MPkvDMvV$IHd7>7O%ZHbX|}XfV?{-jv86Pc)dV(djg2f=#LW>bqKK5NQ5qqc5}3<El8F_AXq1_fDB22PHnD6|G-TPPFijDf%+qSYmXm8K8*3J{Ya3%rOwCAbRVK<MvnydkOExtHY|@);QfXN<)LR*al5CSk(QS=Q2&ss%qa@NyOj0eV)TT`$%$VD48A8?st6&)vOQmizyL6=mWtN*uO=2YzXloH$RF+FcT4PHvXsI$_lO$S-wFIo%X&|*mwWP|D$fXQs*1(WSjVZQKOiMMkHD#f+L`c*$vr1@9X&Bm&rIg7@g#u|pEX^uVP}rtu(OBC_qgokIvNlqyV%F4Eic?VqY*>?4VwH_nENLkjsIjdq*-DK`T4qp8(knF<m{Vj*HZ>(}s99RoNsQAWh>A2?iL+?h(Iy!(O|Qdk&8%9DTN@aw5u--5RyK+aq``?JN=(FNY?h$2B-&V#(TdGQVKF3QT9PywD@90HlMz5;V%kF56KxfmXt4;9QKCv_lUboHqZNpwYB9D+t8J-5wxc$qC^DARS~Qz8TG=GqQDacCVVfmQi7k*#YcZQEZCRU0H3cHgY_g@X8q!*$6{(T6qZX*JZM0UUh?7Z7VwS?KV%jCJqiD90*0uoHHIY_hWi^9ZXjal~XtGsC#!WQaW?IIoHK^Lrwlr%nwAO1#YZjwzWD`MX!7|%3Ye}+eYBmj2jMhwJ6qwk>DylZgw%FFiR#Bt{k~UP06|^R@O}0{NBV$-<(q))s8Vgk$Vz5zdv28>JLo^#|ELmF=WnihPDnV4mvt_hxHd1W`u_D<^8nIEWrG~AIwFz4hBvu7&nzq!%Hd+;`B3YHOO4}4Ag>99s6E%}YHAPZwu~@Xl0-GtbQB5o;D{XBXQX2|cqh+;L!nTWTV{2-YVz$v{n2jZECWBO3G;Eog%qfr&MMbL`jcB&4n@eF<!r4`9*qb3*%G*?8STfBlF-)bX)fST#jj1iMSk;S35p9yzmQ@unpa^N1Z6d83B-pW5S*V!Q$kf|O'
        b't)-gG$Z9q=kZh%FlWN+PY-=kL%T~o^re$m>G>svO!CG3BWhsEB6<F3Z8%1nwXxkdA1%(>6G}g*fD{Ymw6eiSc8L4eGn#9^Rwk%dHtZiyG+KSZ}+X+V6r4qD8G=&ojYMCY!H8o}mQyDB$Esa!aipG;eG-%polN%P1n5{*ug&>4kBFfbi%EdBUA*5wXD9qbgEvh3%3q)HQG;K`V5}GX}tX3;!NW_{kTWyhA*s82;Y-%-(7SwH;hNdeuiqUPMvb8ZqW@Lt<nAs7gTULs#V+C4EL25SJ7Pbn=n`$7{V#cg(sH{+}N>gcCER8^x6dKDZu|sMNm8)ZGO_U|DqLfghTFS~{l`%_ET8*(utYWq`Ca{neEQwNENrJFyEJ<iJv~5ysHEbx#DQi|xqc+vBYFa4Tn4u)IAx6ZRl4=EJ#caykGK`|yjj>kP+ZfS}sv_HI8&a6c8&R!O8nG=#)s2i=nWWK;CYD&nux(mOi)gJWNi5QAS_y3-EwybWG8hU?8I>uCN&;CkB^6_8jjT~5#Tt=q449!CQM6Q`YE4EGQAC+kXxcW4HDg)|Dr7`kR8X5q5>aauTQu6lZJ@N9Xrir+My-uwZ5GzaW@Ax=s?n0#)k_*}ir6$#YRQvi)-;<Sn+Dd&v}GcVktS;uwlreNWYvm{6j4N56j3S))G-z#GSXO~B-#y$sLds7DzRd+XfaIMX|$Vd8zc(B4V!Bzf>_&X&6_lv6-?4KjLogEu`^~hrm|ZN8w*IR%@CBDjilR3X$hNAnPXZt2C=qgm6X*MV3uf-l(TJQwo;Z`87Z)4Vm1~*vRRh0O$`+Vr8Je5v1CYQ&{oBvEm=siTPtl7W~^!rXtj%5QMN6%)QFhTlEO5^QE0Y6Ola6p(-EaHs!dc|Qv%qQvKv)w)@x)dD=M%`%NtfS$y+uRqSmRbsZ9#hSQJdy)=jKh)iq0CQyOb5v7*&fY(lKdX)<e74NDl?Q%W{g7&6$_8p>>{5o%^Cv~0}66-H3WS(4i;HEk&yHnCJ#k+hpO+BIsKK&rzjXl$cu%u?1ZfTqo3WVA(SnwV)8jMiFEn-ZmpnkliBEhVJM6Ejh1p=`C9g=|X-iDID}Q!*keCW$7tvoS?VTNP;8u?j3E(5h<M%&<smRgqbd6_{2O*jj4aP*&A}QbSP~WlG5=w#kiQtdmx;Sz6O<EtMlwTLoB6jYhE>QM6VzqO?ZX(rp=<tZlJq#kP>O'
        b'ps{4En^hQ-YSoObSddjSZJQ0G+Ks6;0-H*T)<ls)i#3h47P4g3M%s&DwOUOhDnP81wnJHAlFc&HS(`RS6&j6^30bkGWXYQwD=8Z(CdpBX38l1|rHw7HO=^(IGL*|ks~c%EGBKfJHJL=QB8_P(6H?gKw$x^_#>HZ)X{`i^vYS|n+eKO+nl=_AB_xv#qb6f!)U9E$YcShUB83cVSg}!CXrL5QO{Qqo6$)5V)fh`jvYE3iR@&5?Y^{N{u@<letl4Z*LX%lli)xJ7wye#SirWCA4MM6FTO}&mC9;jA*rRGCwNjfEY!hi)MrBOa(@SiW+9^$hwnoO$OJc2MRk2kY2FWe6Y6YxFl_YA(B#0`ED{Km3irZmITPX`<iL!;XjcHWch}zoID%cwlw$hTeQZ^;B)s;3)g_^TfHDwr}tYopPX2O(gsce?pLYBa-VzrxSt&1kDVm8YYDXJ)m5V4^ow529Cs5Mr_t6>t27O`4OOqpvY)NMc(wvDxt(OQbeG#Vt<v_+#9Se556>V{To#Wu3aHH}89OocNuO&Wtnt+ra3WUWk_88pUfwA9902}X>jH7z8KrG;%2YimZ<&1kmKY|~^Vn%Xf%M%7JYOcf^9HHy?sRFsMnWK2a?Ql*yEZAq#$Y|>4WWTcHYNiwX`)v>mV8(TCfVAj^eO%r4$WLsr15esJ3wurK_C^DHE(QO#4Y-rk2(OD%nY_wv=O|~j3gJWbZk~XvhLq^RSQmE2PN|~ulwU~w#m{FExESXHwS(y?=Sc@g8qJbufMKq+PG}MzURLI1{Y^=>jHmWfeGKCgXAVGr6#tdd@vdNQb!j?@-7EIL?nHaQ)EVW=zD9uQVLS(fjs!U>rT9Z^sBv~mmS}`+0vf4JA6;{xttx`<LmaLkRGBg^JTSnGWgsm9bvolRvHcGLTi%hK9t1{MVHX&)K+goEwkwRM)v|A8KwV>HHqfv`$TDBlI6^6jJu+-LDFrkZDYD^JUHlnDpwnG}M+QzLW*4cz&*;bI)D=67nm721$n`)M_D`KUp)dtC0$XQ_{X2jT5)Jba!tZLc~BGW)xwUbG$WSCQBHmqtBZLJNc&68xaGR>_P)LAt{CbnckB8yvO$ke4xDU_LuHfsel8l=>uvV^HLl1pU~AsU#LY;4VKN|rVYMQGZLTBx=$l$KV5YP7PgwqndQnpjIQSvHbp)+*YoW<fTi78+rhNv77BSgokFZIf(j'
        b'O=+x?Q50=6MlG==SkN@tskF+$sxu6lv8<44Stg}u3r52!qSR?5jf_aCwT)pcnl-kGmPo8Aqe)sdjENQ*s!LKunKNR>#xxa#tZEE2u-K?kjkPF<3uLsKVuUkNrl{3}X)H=?!GdOzVit`=%@ow8Eu@i62}n{>Qifz%RAnhynHEa~C^J}-Mu?3vfTm=dGgP9PCQ@dGQf;D$krFdvio{YTHI+ha!pTWenwg|5!x@@2sj@0HvQl8$QelkBEJBhL3^qxVYFTPgnuM}i#>tallMP}N%VuJOYegE7G-B968ZuBcXxWW|$+a~Ru{2E*$p$H*L9~>#*)}X>q>41lB*xgPO9>hfq}d{c7!4yvp`=Wiqe)4rH6^6Tgu^IEF-$btnpv5XAgraJlx8HN(q&CbAxNMGrez6b1e+zX7?O=qw2?@Wp(w`1nUykVOolW?WSGecGDLwU8IwX#WI`xOW|5fN6v9o5MMjHSHLz_ag2rHylN&6FX^LqZEUbaG8kwY;Nwtxy1x&QfurozyhH7POV^Kl06c{Ycmf0;unkh!wYGi2C$`PYlCYsSDOss5bER$0VU_>#JY|Tie6j7y16lsQtsKubMsw|meMl_O=5Jj}4(=a00T87I(tW9iNEmLJ%21sG8Wl2ob*jQHBODz=Cl2w9=C6<zsQc%h!m5m0(Y|2*2TBJy66B><~vfD#y*=3YPW@;%b6x(K+vleREHYB3fH7Js{VuH0|u@VF<38HCHnMT-+Xtk`Bw1a4(wkpchM%84oW@}>FqeL2`Gisw%Nv1`L)`G-LEo7}#Eu;;UEULzn2{E%;8Cxr6mf0rBZL(}u%q)s2si9kCTN-AD!qX&%RW({`Hd#%eHMM0{W~%{O$ZHa95VldYrJC7IRGPGviY&}BMr6f}sEW}cGB#6K*wrK&O&ccBDyE2)5){_eHnbZlM$pP?rJ~jiq_%5VHpJG-HlRwB6w0Q?k)mpv+ht=lGh)dT7PYk1vapdgtVK*~Etx4JX%xz}5Sr3$Mr|`CHjPQ8D@8V0q{xOyW;T(UO|_+~VU$fq*_$+5S!s+4iA9Pi$&Hg{%_S%#Hf*CQFu}7KZ7E1;p;Tow6KO>fC5bYzL_%v4Du^I!W|gR`O*JECtZFRN8(J}B#M2s$lG>EjG>oK~gi*9<Ap;UZg;8h|DQ0AilFgcon@S*(Wg`_PF;P*fO0a24BNS#aO^{`(G;J&>SrD;WYDHyg'
        b'GicURGa{0kD#Y0&jfn}VG_xW$n<*5rtXn9?#VC_4F=V2ssWFyfqAF7`Y(}xOEfu6RWTe#6Gepo?G!hy{h*+hPY)EF*RHlYm5uuSa7{-{Tilmfjq!TRBvMEW85t5@)B8sAj%9O&4Q7M^>Sl@04fXr4(O(_!hZiq=V(vT+9Y-pgcR-;%b)D&$c5o~HBQE5X_CTa<gtb-KOQUrz)MKV-Y8$lqo1eU2v!Wj*XBxZ^xqBh3K8cArugxRqbn+7t7k`*MCC0RpkgqbrMYGh)A5p1PQ8A4Mg(TR*rShk3;V@aw)RB5EPEEJL?rin_V6B@KyBU=<Il(N~fC`!z-ZLC7EkqKbcwM$5)3T8r9t(28oG?^A)#7w5#+?!EpHq2#4fGlek(NdabvYN27GLvOC!dfjFW}s2CW`%QA!7(tC7DzN2BWf!nGa(^iCdSZW*3FvITEa~=WU;LljaZ?OvS}KM#;J%{#>R;-RG6}oS`-ptEZI#dq!_8G4WiJrX(=kjnwXiEnns8zG{jAlHVq`nvkekcLo}EflopW;nuAPC14<B?BtlqASb>=)N>c>Tv}%PW#Mw4&Nw#e%i7bj`io~QwjiSvKkzp31Scxr`$uwv(n`t$TjS3jWlSY`$O+`wXp=eE{(wl8eLuSOJ*w!`*N+v>MQYsn^BqL;^(UjN?QB5^92BggxSfYZARUja#CRntLSW6L_O-9LN$*7VFG*u<0Oj;8*2{dD5f=e4li84}ZQ)w-d%%aI*p&5!KO`@3^N|G!S6u~x9Y-<pZ62nZ!jT#JA1SCnDB9gLYjg*#bv~3oRiJ~-&5X>bN6KGRn=Bu(aYeq4d12Lj14Mv(treiE&Br>F<ML|N8rkZUSWR`)b(yL=-N^F$SjUonGO_L>=*Ii;pZDR^zvQkV0qhztBP{OoZMy)2YK`{!(sMMy7NXnVCYfx+l$(*vNwI-HUDTye}D2&J`(wK!TY!)_3G>qArlSykDWEx5_l8Qu0N=-CGOGIiaiW0>nQJEzeBBC=kjN1fREiGt9jc7!z7A+=>%WNwa*<!}2XhIW4nkJhhVwi?NWddjfqO`I}6eBbfVojRJrjZtCnzG6$D6ObPScQ$Hq(Fd)Mj1qzN-;E;D5Fy}h^8wmmrXU4Wrie06K29?0jgD+jiOoex-FDq%1ow;lTt{Gq?()OaDkdi6j-q-WwAjPN(zlk$w{S>n#3fKie)mbSejWf(^DjA'
        b'8JcM(iv<`gRw`1^6)@5$G=fS<*@Y1jnJ@*hB^4&d(v(>YY-36(4A_!PX)Mb@Mk+=U5(ESpCPg7AVk%=BLQRYftx$yd+<m(D*Ir<yVwjf5%_TOaMYd`bl9nZ9F)V5VBAQBS)MUvlNfn^6v1Xoa%84}FN>eGTUiTu|Q4uiKI{EKo^WGm8%|R(`M%7BPrkRYbj3n5~YO6uEt+2|P$_0}YWVF>mQqq|S(JhNKkg{VYRiuK_%97D+Pp&$&BbQXP<<u5Qlw&EGfRwwruxP2*ZM&|zve?^gZEQnY17S9ewpt}yB_Pyd$rWa!X&W{Pu&SnI8%e2+vRSc4WI~40qb(F{r7J9jYSnD0%_!KQ4O<G-EHqnIG}CEWEr7FGX*Ho$nA(Yk*|DNhG_s9tlWnxhqe++pG}gwMrM4`oHH&0zC9;ZOvRZ9pYAKr)vNX1hvnq`Z8&#1tt)PmrTA8e~WGJ<<sWG&hHDf5-Y@(VGqJpsy(#FaaZEYhKnwuzOu$ED**_39?mRe0SOvbf~OHG+eDKc$As|rb#iZ<1oS{rPNtTs#{)SFsLwW+j{MPfEnW?6#GvelCcZ4%0BO@_kL5+-P=DkMzUn+p>s+xJj=S6;jL?1+p6g8)zl1%}mzwz5>4Y9UN$ttpwA3W_CuZ^vG;g|jxPO)@B^npCD>vTRJUGdJV8LQGkr64qs`aWj)8Wu3<=ArM&10gGugkV%MufriPkv8-!EDYBSW31u58p(Q1>Y?#`X$l9^Ai$;<)suY@S7Mo^9Gh)rAEZCFp>#t!Zu~Rh}2}E0BEs?cK&5GM3$!c0_GRU=IOruz2n^4VZF<W6xH5ip`rWUp;ZTWe5jhG_B*wzZ!B&<!NDWtGo^~API<0n}*TUE7K#I}afY(mX8Le^p}Vy4Nh8n&fqwiXJ(R$FG<P{Pf%MN15dirWm0w5DlOS!o&s*|g18*sxNYGM3bo(X5rSmc<o~sf?pmpxVlk7RE(IG+M}#&9d6mO2UL$5@MMRC9N|FU|SVgwHp<-R%TFUqN%V^Xxmw4*|v-kQ7TcXGbynf6}C$(Qr3(n)u6zwti`O=W~DO{WK$NyHCm0WikT9&lE#s3SXR+3s)@F;#i?bBSsAff(O9asqC~Zl+P2mKOBObUWUFDbOD5T*3pEy4l~!f3O=@7v5n|g#nFwmNlUi0*5L;UjHnhz{S_4>{R<fAV$i<?RByCd_tcX)gY^K{J*vl-X'
        b'WD;cxvShNeSfa+nTWrRaO)}d^nxc~0O4z6^g-Mx3HI1swkX9`$6DC=qGPcRJOj$LWQ*2Rc87WrLwWyHWC7MNK!bH_ATTPnDv}zK;vZ`w}Z8K!ivTV@VNoysIY*DF#kT#f`5>~*ig;Q9zt!-^3wkFE0h?!{CnrV$Cn9(Vsl7xz)#Td|`W*GxzCWc9kt7zI|Mg@l2)eAB#Wo81l#@SMBMzx@55>it}sK&JtS|trlp$#V0jb$RXq_HN&F{&!VMA)k=rV<(oje%J+L0HK#G?=8#wp3(oK^jdo)SC%r%1KG7C5%Nzpw`j0qh&_IWmuS1nQLro6|FS2Bx<J3qcquus8Yt$6{5+SD^{7cMOe(6D6(yoqKhPzGa5;%TS{w9V_A$!TM3%V)kH!<$hMWTERtxplO!cr(X<wpV^YjfY*A@t8*Pn)Q7BNBh@{LlwoS3MC2dCAQEM71XfzBdTVk?;f@>u~CLoPXvLjJ#H4QY<S)*fGTN@hDrcEVX+=ynZn$3x{wG6ddO%RnsQH@wEn5jlqmNhj(*tWA!jcnM|RU2)LY|PUll_?=)QfwBKOvpv5OJ!=2TUOL5qA`|16=v4fvmr3Hv1Ki44Ms_srG=ogEv&4FYh|Xz4Arx2)d-6;G}bFtmQ*!Su`_K;HdUpx(#FBHD`Xa_HL0aw7@C!~Os#0jqcKS~q}F83wp%R>S`x&o8Cxqg87P*Gki?pkVusmLWZIU6QL=58TMacbshFWg)so95MMWaTX33^fLPpvxSlSCyLeOChwI*q7rL?m~qHUqAX;G}zvo?^nWMyGCpvclustr}OGKH$J!m=}KC8|nn6j4#6#S`Oj)P<Ttp;m>gp(2^8RBI`$*|N=zCP>Ms8)lWJW-Q6Dl(R(AsZ1!5EjHUmp)xTfYLiTe)X^|#Wt$9YP}qwkhD}P$rWCSF4Q$gIGh-!55^74(CQ&sL3eP&zB*<b=#)TQ0N<>MTMGRP$M5QK^WWr=<Z8E0IOHhJom8gqmZAC~FXcDB7N;YN)pvq>c5@<whnh7QnV$qb1CQNAq8fAkN7A2I$M2cu;jRu<vHWa9|3^G$7VlHk{Y|t5k6o~;zV%UL%NT!(-(t?4MgCiP~V^qs+8J5CkV^}mrOwv}3v{q2q#>UaB)aGk6R@l|fn;O|F0-2Smt0}WYikMbJ+C-IYV#&1GqOmO7QBrErwXs_kwlPtRYQ<wzn#S5OVKplnEQ4&U'
        b'+OSsJMB7yow#xvvwj*ULWoCw=%%G8yZLJ8KRuQQ+bH816Xla8(Mw)75G*v2OmXlV+Giw=<3Tk4u+KDzLio&+kqh%CPqBXUMnTp22wv%RFb5PT3H6&Xk#Dt{VCbzxJs;NaK7_nIui#B9piz;NwY?#(cjRm0Gx)c*w)<UW_lxdnK%*q<GK_w*EsG@mYv4F_3S~Y<wFz(?cO*V$oQY^%zRFcHd(otf@f~cW3+KU-A8i*}uwUDHtAk=C|p*G2lOvP*|qDZt>q?$ufd#iE~QrM=_NhU>_ytP~nWVXR9s{B3eb$zytw=flojBKWZYGIJsv4tNRxmmPIO|=>}vn`Npmctn%PzKugxidpFp{12eR%HnjETWc08j>ZX+LYCing+IP+BT^Y%p}`bD`Ko`S~gi0lUAZaO=+_%(M$}pVvHzREs~UMlv*}6qeY8JQMD<PQ!5H(3c}eM%*ACUW?5ydSlFsHjat;(WU~|!s=}yK6lG&mVM@x`mawBySkR!P+Qvylq^#0qqBbQpCPcM;HNEb$G?8Rds4SZs6(uRQQx%IQR<*R!$R!pVCJkh&4M}4VhLckSWkXQRNU3O>ShY~i77J9$qYTPs$s-oVtKHW+B^Jp=s5Xs8#YRJB#x&NAlA~j0P#H2&qN16Y*<j8$bk<wzx}P|%7$%gY)I||Nr^~WjF685?qD{1AB{CLSG@4p12(;2EB-JdGQrQg3EuxK$Nm+!8V<fR+Dm6@vxzkY`*EcRn-rcR`n44nDyItm2F5RSrW|C5h$dV<AC6uIF1sJUxWhy;N>pJ(njUyORM3^hy?<j#S45XN584ZmEl1YMyrdhVtx4qlBxhPvjGgkAxo5iBpUfAeRpp|Wu*58)5Flsi%QKV{`zG7_`VtvxDHMRFV!7sXsK4#Pvw#ZfPqiX9}ZHp5d2CB9xYHe&bMP%2`&WdeXSQVRA+Cb6-wjDY(6wFm*m}(@ED_Gi#7NWI?$}rWoC@Px@!qzggGDQO@X$2Xm#WO4wSk^VGXxQ6QY|BxaS+gaS%}m;cC{<OmTS_(&vZ}3uTTEk6GSW(83T>MbZJ4dIW+_=)Y@jJ7!LU5FO`VIiu<a_=mbGNGp_w$>G^9<mZH-|<**2<Xw4sefXe^r*6_HdCqd+24Aj@K-R?IfE(l*z-wG6eA%E^I>NY$k)Y#JH1qgxoXYAVBRnzagMB%+O#nzJ@mGP7*0u~<`95<gRHbOlpI'
        b'5tWf^N>CCijBG^_td>hfnX!u|!I&i>XtqFRB*8^RMPpd86tys*^Se`ZvvSs`Z)aJGn^}!96eXJ3jSPii(%K@lW4P_SO}lA=+9?u?Nsz@E8AVfKK-i5buq-wRwHYXZMh&Qg6;Q~ulL@qHHIWjcqf$)TEMYbSY8D~}EYl*hM3|c!RUkpE6+x)gsHR(3LS$&BTTIq7G>BL+HEA1CqbRJjk)+BtByE)2O%;`DSfUMR)L7LP#Yjb?RG6p&npntdM%ythv2CI?qO??77_EzIHcZKCNYSzxN)0AcQ9)LXF`^nNrevdIQKK@zMJiZ=NRnbTMGZ#92B4`iQfg!cNvg@Hn6~SYFr!E*wo#RvB-?3I5^GxpVT#JlEvRZSs<SDLEHc#EERm$5v|DOqLp0G$f+i|VLc~Z>X2vxb%2Hxw5<^omXkt@qQfZO2n-zgEs$(!y2(htbqD?4Ojj<U*q6}7wqZJi|qfDrbVq(@Qu}o?T#$h93t!b39GGd_E8L$Shl?Aqv+hWwlyt={~(N&F9T7W8yV_HjS%qY-7v{oY+3sG!rNU^3;r=4jgmMtl2+KYWTXke0-OJGE3u5E5cifiKPm~2x_6ig|xVxg$9lzi>bq|+dUGN`r++i57xMY?v6w&0YJQk!5CX;H29pI5pv9EA5+Lyr^*fK`lEBB~)QjkS_v;_0{R-#pg)a+X#yZCFuJ2Br$E)hgMd6+~@D(i&xC)--8i1&mBX7Rj{TbFQTpGR>IQCTWN^(KaTNSw_N9CW=xKvW!qeMKv0&MisW$D`r+kmY7Vk(rqnBCZSoaSrH3WO+>O}5@^zmO3{&3MXj?yM1@gBjAXMsjmu*4+jn<nqJ)yvSvJvY8!uh9?(UG9gDc&2mDSDFH%+^9C{W8Y6+uLRfkCCEQe!P9se)$jbGqf;u9Au^iyAdp#*AY|*^#6vB8no5Qfy>{YD`dO*2cD~D_a_?U~CfER>anmX-j2^VXG-jtl3SoG>mH`HYUYdvstVaYS1U0)E-PzXH|@OZjv5O#YkDwyMZExEZcI^C>4UQSan$0x0V^uY$}<G7)tq~mD*b<mF5JeYMUdjx$?<7N@~2@Zj-d7J;@c?9f^F>+V>?=_X@l6arVsX4SsVDn@~PmZ1UK9NeuI~$U=xL1&~B1SWOv|68U6Q_a)__w6^B#+U?tScWbW2PRN&PM{6t<cW|h_<f^+#OZA~UZ36by_RzevHcI`n'
        b'_j!<;3ED~KNbc&qt89kSOKMfM6J)k4Xtqntb5(4ug3K_<B7~DQp6?odAB-|o6tA|yT(YYV5==;>Vgkt`$aK!Oos@Z{8wOU@sv~Nu+NE|Kgs#GNYunw~ya=tat!vG#*TFH>S9`Y)E9<)%<Tl!vUhv&jGgC8aSp^Z1aKNZklBHohBq5rQG=+7N*;TNs?hDNo^Iep^-q?PzFEZKo$GA^4C<MU)%RUSart_I95l9{-5C_QGwrkEa#j~xx_hZWnG^v{V&C`63eC&B=MrT3Q9U0RKb&gp^@;tJ)lMAq4b?!aMd!)S5I>~uuIT_2W?sLc<&E>OJK1TU$s%-PPH!QobD9rA5)w7`MHQZLr=uj!P>*a-J&moE#O|v@d4bvM`_f=P#q{RrMNSLZsX$+|*20~U1Q7dJe8e|Qm4P+Z7w!r`SiVDdxn$EA>PEaPPhX4cr|G)zcBkg@DR?S;%d~n^MJ+Aw)4xPz+tL)wPedn%|n|#_HJssB1z0Y3h?d$F9)*pS(z2c91ocp)ES-odK%b?Jn`+a*`dUf8OaakM3IQN^X(K^L@*;lE&*{ahk+afOas&~7s)JZA>Yj-=E9U7?hPVx73^IG)IY=V{bmer=(Eg1twZMrh0DwnK^_R@D|9}jdNT>+<{0009(000FN1sA@#TWK{?YNT6edH@;<P*R0TT+C?FfB+PrY&O%a%I{M8R0VJkNMC2)J+z#-&=u$dRN9KMqE}|RwggJ=O-D~!2AU|KP}?%Zkr1F3z|{rV4b~I{MJh!UbO0OJsR1AW0H6Rm000B0vs$RD0;tigm|9pGP?CZw0H6w>Jpcura0Z4!mVg?_pa2vA0000B-r%4*015%f000^kPys*y0000000BTK005u?KmY{;v8Qvr?C1d2gE!xMuO?nu>@z#I6Sla{!vuN&QD0iMs0&)!wq~ISB`K}2wyIIKDQqdU&q9D6lQ03((VHH*P^yrX+gmNN(zaq-Gi-v9C;$VkEt{-GRV!MQlz<3&%3Q!Q2~fVU3PcO+&;U}X0DDZyX3~_kl&OuPhK#LD&6{ljrcqD;pa1~{KmY&+wV(rR&?d$v*pR76P)MLq000F5000005m7(@0YCr(%wt-B5(OzG000F51+V}#0000K0&4&RLm&c@u}NzT*ubSqlqpg&XaFjLZ6GogR8o{FZKSHKv9>4$u-j?~NB{|}lWjmKC>vs=C;(baGzCy703-@R'
        b'NG6sBfK|4UZGcj%Z6F0mBnni3D5R(Xst7SaYgRL6qz$pH231<DnxK#*A^-qr&;X%808)Sy0YCz3t5qV~5|vvGGz|%DHcMkFpcST76;KsQ2!vW_Dgvpj08jxC4FEF$lTd;oLV!u6B@q=*^;7jm2uURpnN2b<N$QeOB|Mr?0%}P`3Vx{20I8`ckX1h_eyGsZZdVgpMl_~Ugl%~dJ6ABLoXG=)6pI-l{`{bS@g(^cwf(DY(57P{qZqX-6%mCBF{^D%qfkI?8B&zgqM2+~Y>_EZ1s27#e;uP_+f!%vyVpjZ;m|3vilMO8irF<9P}xij$GdLIDLbmFyBS7oMs21@vW+dVOiLQGS$W>2y+$!b2$6`k4Ma+;BGs6tY8UlSbctxJajEzz)~3WUsjOeD#DoxJH>tHnzPk3jO)Y}9HrO@&-t6C3>E5r(V98dS4t$&$ysC*vHEf`k$y)O4q?#d#MuyeRsh^SMwPghlwo@;kdv)iQKWqRvMUyv5eg57@7(;SW0pcotx@k=^gGn<iurMokV84BXpxb&_zms!E*}tD=25p7)Bm%}k7zPbOc_av4O>@?eh72R~aNE}PE`)^KvPcPZ$tG@5wJS}#+lXZ3RU*j?Y4@&sSA5>`CbFmNNwle~Dp$0DY>K+XlVpz6s=cVamuAGSY_@E}P}?`1-L2Tnf~IPdRyK`oe@t7N&y{fyO%;k_H7tl_kk)CKvsgx%O$ebQMM^fR+R0pdC=fM-o)Q_ADAGweggr1mX<As!Ra0QB%|<pgt3W|oqs@NrUB4CkeRKI{Z?@T$wg=t*|9#{e<PAXm+h+5-ZmE=I4eM5|jG)z7K~1$|R%flZ>NDCaVoJ=i+e-?;O(Q5tCTm8LwQQ^<n3ZiJTP2tkkG6U9vo?Hd1yX(Pj#O;uzt7iiKelY;|32g(u#oBs5n`->U>`~^>w53c`2A*yilEyw&T1l$U-x_cpbkTt=Q7bZT41An?n^^anu02C->18-X)-VtVM9_L^}*ysQKMNgoF%N0TFdTtKi6&}p7Hzdp8MaFoYzbUVK!z_CNW4cwv#L~b0c`uK6|rggJ8(7u1<T&cyi_!`QF*cb;v->*9dObF`pJdP3zquOPEQPz&Tb$fXWaS_jaK{cjv3nSG#-NUh7=77}~;U*x1=p86?_iS9QTf8c9#i>}e>pC9gK-jc@I|wdP16POGW>zjgbS06~NxEH;HC@Dp6ySgl1E'
        b'z5DNLLTxhIH56FZBVwaeShXVT9k)PGO-7sue~At4_hjsSgs>gY%-r0-V32>geXs<rDV9!T!)&^i+Z2WcpN@Y!CLX1p8g<^&uCKaH0f-W@-N@Ai?u!A&>yxTB)7a?ZHHoc<5Er9KB1A-j2r8YYY$Vne*u*7+?8nLTE<>X3ZPHSEonG!S3}s4FM59VsvdWgq+I+arS;;k$&yyTuTNt$#)n7K|sx6F_v9upCE459iYg*K8D_9g@)Yy8!d~>!oe74Q<#>xz=WU-pDl*O}h*8w)Sm8*$qX4?9_+6FQZl`2Sc{Ab_3$>m^qkSt&Xwr>h7W+6frea-&+yhGPdD=VA+yO7^3KFz;&^xj!U!i?0yfP#nrBM~3wO>7Tye@5Z$IW<V<_`Q;vv7~{bAu~l_DvMFIjbG!GjM_w#MEK84EP*y8aWvbYs<A<(w#9x+YUogricO84w%e+rcL&+)H8;D9My$3gWR0kZu~hEp%v{7A*11|r<!H9Cv@%=0$4;BpZ&{rTrYWmzQy8ojnWWUoZByO)y?f(5DWgK@F%xMDboAsZT1pTK0`^TkdDn3VV?t7<#U*5l(<2zx*@SCqJi0MVW>Xt^Haco$twzPQY$vhz4{XZ)>#Vh=&}{~=wp&zfHdewa3r5tMie|K1QM76e)iJ^uTQaj0)K=K6kcCzBHc~R~(FWT7*5PQZ%F!DYqeih6Shg)=S}i8lEt0fbV_7Aw1m2psRR;dqIM@B0CLgT}djQczSg1gY56qyr2(a1x_iCsoggFHvgo7giPXq>k4ATj7ag02|qLm7$Oe8}{-rHf(GDLk>YQ_p>3kD!X46&KFf0uf*WUKSvce>J4P^h~1sl}EVn{qj}{_hVFeS0kRoq<L}Q-p>gQl)|-FGuqAl8a=PcRH1cqHK|@vZFv|W)Lz;Q&!K!4!*}y#c!p$>yo%Kn2chu-OEeN?m5FVtC8Hn`0Y<^&w|M$jWld)8ladpB^zYLv}!8X?dsteigzqnDLb(n&|nWcMvAK4P;3U+H%ELa-aWyBZr{$y>5YJMA#|x=nnK)i7&GOr&ogw@NX8l6WA@|4tsUZS)nX7|QKgL2NlV@L;ma5O!+e-;OqPJ8YZu}N9!)YsDe{<UYnz1IZhXh@Ez+?YWkNfRjQgb92KqSVB2YaCLTE#!bW~<mEgG>UW>JkL6f{E+#+qoTL5T$rK~aJ#u|j*TC!D<z<v|>S>#u&~H0DPW'
        b'fr_W0G)P!_XING#N86?CyCv4oyY4@R#r)5{H>Xh>tZ+$5tx%L~r{3b&HJ56;MzL&4%LSuq+M8)MNGMYyXsl|)k+NH3Gi;QCSbMmYV^ejjl{VBYDVuD)QAp=f)a_$=RSOaec2HgW%zAWEMKSoc>btqRXIYL|%w`Ki0&4S_Op+N!C``zji8NxwvciO9l@>Ls^xZ4dZVj-q%JQAAu5Gb$V4^UH!ltJPMGSR07}%cq*!iN?W%|QVgnq{Kr>!Q90rJPivWnXk^<%A@QcO_QvMkv~tZJhxVug!nwkz(tR4&r1vTY%^|2tLto~QV><782yij0O47{le21Xcc0k?-4wed^}T!>*cN-m;1A+p6on-8McwJdWj6R5=ZEgzTQ|&fdUI3)Y4UA#ISaHZ6@th%ih_C4PDDOP4vo>$uv9mW%h)&QMWhp;ZK6prXf^V&>ABOYi4&@*Nn+M6C0G<*`j`BCJ><&9M7i<fPUJYK|jYVA$BP14;@Q<+GD36}4&#QCXv4*_9?u7Bwb~Oj%;I(umYiGHDTziZ!;Btg1*Xja~2Oc3sGJ($A^$N*g2Mqzg}9xCP|KZc@~yl5X<Jp1<tE>qWx*DJ6K8D4w;O-33>FJ~*1s)w<1F6rx)tqwuvWB$Xli?VU^0<`*$DCxMD94bQIFtZf?|!N+Ti-J_Tq3Ow5OTX^ezEccC*CGOPiJlDJ4&5dUiRh-t|*|^WGDWJDP5(tr4%lY-y`1ml!0m(pSwL12{T$$2^psMC(TRnq;gN?EFQee?!SO_S<P$^0hq6%7mHv1VON`0fW&Sl+23eOv`IF%SE+PtxfMHHf#sl|hD%a;AdnF@W7%t2HXA}Ro+jBmSPpPwjiQ|8xxPl~FtB#3G;K^1S3o=wV9Oghicb?q*@n=-MBXrmSeTFHtkHlDrLr?WfNfyG*xaJg9^V+DrX>#}9*Vav7M%-lCgqNZMZE;<;=R@1Do_1|c5Xje<!nn!HQ+F>-igqSJ<kQ6Hdi2+f9gj|J(!NL~9P2RqKb@9R=nMwlOQn@mPeTH$zV||0M+;$hc9k-_2wOd1o^!!k<1bT_hY@g%XkFZ_Ma$9#9dQ8kJ83<uZAsyDch7|d^H8~=;S`jI`fTiYLHQdY~RduZm*;L#&5}4R}Fgq4d+;WXdCLNV}Z_M+DWxy@9%%?Sws<C6ZQxcn)M(*qkLY~XTyNNp{4gw*zWpvFUiDlOLK5gaka_uu;'
        b'B@_dD9_-;WX%Ci|j#`}8X|2i5CQ_tvv)5~49{s)E>o&)2+gD9{+pR0E?F~I<Cq9<r<Ttyo%<_9%)UMnxi@n{W<!`cxg)UF2m^5kGuXf;G#@o3r$W%d!2#irgRmp0qSRWY$h9Lr>53C`tC(!imx=yboZN0|&#6jD~V2oY%A9#yxgKAgk%$|+sY<F~>Wiy|A=Z5=YjarSAI^K_asCF%+t%<cpwJ&O(a8^Lwu_nFb_aUmJw)A(LJ@MSHv~4D!nl4=Q>qf;0QV-bi+YnU}duZzsh$)$aG0ne;hpqR73`;8eAx%pXrG7oC7Gnxod#mv`w@c;FSff}=3`tQzolfn@vCCBIW4+z1G}G4h4HRvrhDu42loIK1o!aK@uvoRrI?VDNFqfY%AzZn<?xmEUb#<d<EF1H>LB6*)E?wQbq{Py``QK2HL2MB~Sp|h;$2Vu=o1yHrDHht9?(YqnZ>4T)W)?NgRnY*Y{K4oBXAzNu*Kwd1O1n{6gJKuoug$IcK3`g@(<zB0{G&M?I%ipeG^Xsm#TZIJC=*Klc8D)$-D6QCog{Q-t+0}dStDe%q+6Fvt&C7r%b2V=YjW0$V{31lq*Xwc6BQ*zqitd}nGKr7i)hJWpxabdjS^a>Qi^J9kW+7#XF*Z6#@O1UYS8(O>8<Z^FSx|fPXs=lyPm2B<3661qyi>|X=r_n5N^w-&}e9Ht72C+u54=1QLbBxd5<W)w{|;S-4je*+<=hNMy6%Cd#<^9bEvVlsZ+bCGf*D-x>rv<Pv_TZfTWtzc`+~|&1U8#F<6XP3k6xMD+MBpb8=VPctYha+Nd##RE0OQ4ZDnz6hVwduWX*q9U*&5p*KPH-u4bA%4vb2?l92n^BGQp#%Qf+46%}*KRx%ZzN+P|a<Ob18xs}C*Xs9`%q1)O?R9yz__w?`k+TVk-s`1Jz1Hg6Y-eMvw#-HD<tx~x$LiVl-#v*WMG{n`m70XGt&|^q!1OxV?mACdW$x*XAZ0E3)pJE(Uhbs!!TLj@hkfoScdTk8h^8RT$?l7uwDVqT+hT7&f%JG2+Aw|Bw_4M-v|(b>n%a%Av9%gBXtpaGRr73qe0=uG!iMP2yz2DLOif0=R@}BKjjQ!sHu(X%jSW$#tr|71Sc|aHkwg;}MQw`4oa#rcI_nqS$HXM(w>PDGO}9hkhM=s<Wo?Se*sQB!meRI`w2NsqhR{~Z!kJ7}0+oWY?yb36BGhVz'
        b'mc|WH8iFkvVMf@fjFG6;#@O3aHKsv|iyLY|O|qJ?CQ~aj<k`_yF^gE%h>d8gXw_as0<b2SrwI0`wPI;99H=PNDWOjg9WIsBFljWM4^t}MZDiIoTLNuHO(fDrmiKmm#*S*-v|4Bni>{PId%1cSMFF-n0j<trG;N}aHIikiDNNSE?!rDL(1w>lw4fSD>qWN0wzuaMb`@<F$Y}~sphrMB*b_pUJsoKq+AXNqD`~N8TPDRW*J@i5wi9JGTH4VyglMd5Mzn3H*2SvDqG4KDvayVlHmt=qmJ-ZU3dsUnX03vYVQgDbvZlgpQ)0HI*XMHA-*(2;2GwQ>X*Q8jmeg&GSTz-**xOZNq-|6xLsl`XU=nOprpAp`7O2~8gKVZX1hGsNv0F5@ZJ8Tu8*FPDv8dW0(?wfJv^Fhb*)~eprdE>_Z5FE<H6}JAV``$KXxkd9Hj3CSsco{cwFrwzPV0K`cYAv7$4sN9yK$)(EsAupSDNzP?z>AyCJVai3Y04nB#pW=r(2avqp}E+9!=YtQV~iULl_V)O?2B^Cbq@3A&Mm0XqA@FWqh57mR7~xhg8i*RE$<DU@4V}YgF4x#j!@(D@Hcaixx_?M9o$~HfGygt+8Wys=2q4Yb40n(QFi7$5fdjjkciPjnb=aAXZjO1r>^B`42~tS)1*K>8N=<rET&7^3{}<w)uUA+iLQRTSn2U(G{@TR<tI>+3csxJ!ugXpp(I?Vx4CvcCLYsZ9wKuLBQ!S&YLhtgg;(C>s~^cyRzsgA_62S3Ry9}-Ox2YM<Fg|Idc5S8tSkO+?ei}X_#kj{$Vr+5{>EOue%Y(ySgK`z+%O!CX8(?Nv-x2>7;(0(6Sl{_vdQ#jjt`)S}x}?SQIImw$-a8K^Y}zC?f@t5lI`^Q>b@M!o%3pNkbBK61dtn7Z8S)R2Dm#0TXMt9n%Sp(QKN^fgr7#dyZ-H$5a+xw&WCv=Piuaoi!GxcGYuE<CZp4H8!lJZK;$1){U%M%|pv>!KT!+QL>`*9$LLUJoMC<rsdi~g&O6#Lm`^H+_sUM$l1#qYbPx26v;DDHKbj`ruMgGwzY~MmgN#*X<4$-`P*M!>_D%_mh}zhu54BkEhRw4OG&hTb~jm1pWkn2jaw|XSeiW&XGYHMH(NL|jS{iHjd1r|(wRvw%I-Dt+vfLX=POer+mbD^CwEyHiB4T3ZRNN`mG0=0O2*q7ja;_e);20Af=XeN'
        b'QAR6lZD_HItZVmoZB6{`%t^5t#YUr2Y*{T)5v@hGBB-{FswE=YBG}Pv8cNu#YZYxWgI3alg20LkBq94|py#O{-PkEC9cornTFj;%S@~8TMTf*66s8t7<1v79SPBBk44;j!QlHn}->A>I3XEwCDnvvht|4{U#UGM%2Uv}}YAZEtw8dbpm4QYzW}v3U45E#S%8&?wQEVF2Mlp;KqbHMkocZ$d{E=hFx)DKwE8K4Kw;ueS_97-~^5m9^x1o-kVp)o9ySb^9!lsDTip65FtrTr+YZk?*Ij$2nsx@2YwR2+L8oq9Lm^ixS>${$M6)$_djbtoQqZ1Rl;6xB;$w*VPPK!-1Tt(XqXQ!Wit;IDp8s2M}AARf8hI4Lfd$$^kS}ML*0+te*+s$`n*#S1Sq6Std#b8rYR?R}2O^a+AD;rd8ShZ1W8I+<~u%N|lskUmvQMDMW2DOb^HMCn&Y%|fbI>y4VQ(}fIV{}k#b(<90lxEZgGgE9Sg#wtZn`Lc{scfojpxUbbe!ku*e6%%Y!h>qswkvFEV+tD-Y}#xH+HD5HO{NMnQ)X#lO{%t3Qq7uGnVCakUi18WZblp3gXl--eK)Y}ggT`Jq;xtUN&3LYPz(KgB(8{2A}99_&S0>gr;76{{qLRQ(Y8+-sV@I5L_ot{bBnu858S~?r7ZcG^s=L*TFPa1?p<-X&o9gKKw}$b(vcU59A5NZ@6S3LRb%-TnzqcKp(#SBRbo~fV;bo9VL<d0|0CnhZ?lt9y*kMEdapy*T+OgmjYYAoqg0z(zgu^O#)@XjmbWXV_jZ-B?!Yk!1yk<i>Mp_#DwsUCG*P#kU4=<VtPR%KS6ghYjY68qsA_DLYD{cvGfOF$%-c}Dw1kL~B0<rx7EEr?)j-BIr2iKp+vU`$O+srXn21>{%VONCvdb-%F%ej-(pF~K^0gCXme!r7lSr%tv0Hlg<n_rwpOcw6AvB@Bz-V1i?W!O(ub|Lq#A?|~84sjA?O3C2q7R#zGGkFitJWKlgjuU&qpHT<o2oyPW8`m2*`>0XX@zYn?%lLmh*2{!vRO?sG@C_2M$teRu~^X{1~f!fzk6Ef(4sRWsWd>78)71=HZ7A?7TB?EuIF5e2cYOOSQV*TQPUl5<ZE_PM%=Z_&2+|$XxgaBP;%VXv9*h1ZLrO<wrL7UCP>9&Qq5?iVzIHY6iHaG#wT0(&Kn}yji|O((5;5Cwy}b!qNybp'
        b'mu*Qwva=<IP%CWI8BA8$g)vQqHp<4V1s2e1$*gL&HZ`KPwrMsfwp6yMTNK#^U#P?Fzb5$^w<DsqXF<11WmMWnXfDTU?MBo#v{a}|4Cu^twKHd++}fnosIp?ws>!xANY%DbD;15KR?8}8QCn?mB2}!_nBJQ)&>I(EuVnTXvb!$b+@{lMl$41?8a057VnIf%H333`g49~fl-kKiR>gwYt*sc<QEMc~wi1XoF}B(@S_&&gtZj-aDQ2yd+fyht8(~Zoq^o6Yi(so|O{yC~rcgBvvbM@>rp0Xe8yU%rtT9+>ZM7A)D@daiipy1)ti-m|F}B(^wMN@!RBa557A#n`6*F3+ZKE4)7PQ8#g=|*YO2Af8EM%0-p-fgbQ(}Ou+Z4qWjfnwGOqQ&zwot5P1!WqBP|a9YR%W5?XtwJZrpSRqOKN2@n4+1hZ7XF{WLD8Fq|7a%tpZxMt(ivEwkv3vCal}#wsbvoQIf1vF)gzdv(`5yl#0rhC@WTtZHsJGv9^s?ji6;FwvB5=TLz7&#kR2{YPPCum9!esY)e?m3fZVDH87(JYQi?EHq=_%GLlV+qXLy{owR8pO^r<l)1lFc4UHBk5-o_ne5=};^Iasu%msYDZrStZ+ut#E+u5>gV9By<Gf+^hs#YmmGK?jkX6N3{)TE*;-;)l#Z0J(_xO}z0SIg<7h%qL{O|X`sP56f`l&xE1^4lE>LvCAzzG~=e27Yzvyx9`@b44>-k#9ZS$tY&!E>-f~2#r;mjMQv;V{TS9v9WAe)uR^J$y92Mmv*_Lte9wRwoR(0!kD8JVzwz*YTAo!u~kPqFLvz(sL8dcWo*g}q3-Hc1h#6njc<FsD8(~vjSDoAS~VL*QJS6HQX?(5(9*PZs1%kxH@VrxkFtF|-tp(d^Rp6z1DWll!QIJ#C@`(Ehq>Dix^*;GQq`k0hSY0PQAI(h(=1tmjBFUBqfv_`TPPK_6xdTY*zFayWi~3L72llRg-9tZ)D+Jxuf4YO=WV)E0=AY?v9_^Mv8385BrS-h%}Qfs0=7}MqOygyZLMf+651OpVNI1AVzI47YWf>-H5HAThOLs=)D@Mmmc~}Gwv85(Y*Deam9c9Z8jNFXTW_IjS1o8tQ&VmFj@C5OHEpOX(1_hBT{CoVux$71jrjAm=^qm^{lY?H3GtE&NTCPsWGClPgY9a|BGrp#tXm~)kCtvs%TBg*qEGUCx9MkT{GVb<'
        b'*xZ@YhU*@&FFD!L3MmC5UpkmW4J8#N7YrsDhGsg<5fBjsU8I*<<q1_^%lhEFd&QlnF)-X%!38mpL{%cnf`5unon&^w*F0>*n)iNZ9^YkQQmqf1IePT!d4G@fYviHp^TP{=eibFfAc^$>!|V0>CUo~c^pKksL4f(XCDgt+3um>dbO_G;tO0_dx|IY$MyLuC?{95PqwD&=YxZg1)Rx0aOlf8jlubs)8&GL1$-k3}R>^AErV$B2qZB}5M8t|wWie4{C<7rSjFe!SSMOIS#u8|jVup-rWk#eHEBakVF(rVIm-pJ--fnF{p%lz`k6lsIq;|)xeT-K1xRc$y?0co>QKD!vVnGEJNKe1Gam_Gqm2n#77AlJoX%9a=#HD+?F(4W}UBmg`d!`9e8i>m`cYWJ*f=PmH7>1HD35?o}nFSP#NvSg<7B&qAK$4V{sZk+BYQ5c=Mu^6YCGOtb-rfR@NTw<7+><7OsFJAPW0;ET18v>h&<>K1$3W6pv*pBQe6A48OlaC-?{}xA(`iY%E6xlf6zXmkDID4utQa7OZ@cE@-+bPZGf7dgMp3b_(TfQMBMLX?dE_E#lr+2ZuTR$f_Tl+E5`iUe#_6_6GAKk55JixqQ$s|^CYlu3hMJP3Nl7qFlmQ?SB;~>*rsV}28uZ)GNP-bkk&Ewj>LRgi@TuKnV#K-I7}mxu(%i*h(uoqr&9E5ODBDJ|l^X;_5lNw@xmPBHWY&t%%?YF<YKXQ(EX>U$MU58GqKt)%LY7h^WHOs1mat@5Z*}za6vIK8Ad_On879d|kR~jQWQ+nplw~t0(1AspK?xLNF%gq#Dq)aHQzBV1OkzS(N@7i-X2v!H5k>Fb+sG|MXRfc$T_KqpC1sm$Wy=P}&f{{T>K?nT=17zbK@mi42~2E=1|URWi(Kik6p)lqh!$eXh}hAgC^KnQ_FV}@6A2PfU2JR-k8^n}w9+hStTdV?Ns3sZhD$(1(<BBc651jnO-WHH5k{l}QjL)&Skb0skXr=Jq9~bBlEjlVZ6aedgGR<NifK%uGLb>II+S~|?>w=wxw&sRTYnpL)M(Ze!a<T`Uv=6NETTgVOi<Y&21Q9^grjJ8aVzz?v8+^TX0%5CR^eil)+v~S5fk?7qcwBCjzK?qx{sY9Mo^pIb<YgSnhhv0Xv_x0eb-cFi9OqejdQ&0B8@R6=GRxI>`bUg%VNNorcp$1E1Jg9r~tG?Z3UST'
        b'f+-@wu=iIB3AtA+%TN<7i(;?iU6GB5{9M*Amq_&8lv)ys19S0vBuN=><Dsz;tMP6UQu*5^u`?PhxyVscSt*f_BGE?o<@bAh?&K*gFtS>L3u4%)+cPstQe!2tqN2sDTYmj?z1B&H6jFr=?#`3*wI{4?qih@6$9JzcyR=OiHYmuM6EH|^WZK1BoYa@~?%uOAe;c=(sU(vbmWDq&ZjI?0n7Y?SB%&tmy2<;qM|>Y=et5@OLXV=DKG9LO(G2?r8BHV#AotdNzP^j@>L`tT-#phjs*(ifG;CAd%O<PW+mbIWeI44y!J{RM7}(UBr4qriN@&q(nl%(!RFheoFtSG2w3HhoD<y3i-tFz;ym5n|p*l?gNMmZVcJ0z=xvP~48jC_{G!;9u>)RgL=Tk-{nns@OT_bH44Y182XS$tGQ%IHWo)fw59;fSCaTF*kQ7yGL+J@BIeX-UCYHeFfWmeT2QL*<6bt=NKSkF$dmdYey5k+ib)NMxF5v*z;#@Q`msUu{pYf(0#Sk;u;n`&*8$^u(d8(7;>YAYrzXxnB@lWJ|SZ8nQCp3<F4#bp(mn^rQ0DNTgd(Hf$i+UD5XMvPTf#Wqtl0)TWBZCi9RqdE^p+pJb<QL$TS#k5$pMz*m<v|Cq}<spqpvSV#yRyCs0Y*%U7TU!UTy^^~_cV6z>a@gAztZfl!s};30Hm1X5Hd@k~DC||(#ab;!g4Qc0sW#RVYPKtBwOb=#Y_=0+64@)XrP@l^))lmtYBtnW7NV+#Y6+Q?B^Zs1V^%eiO{BKfs0Cu16xE8tgA7{Owk%?eqgpkMZM8N~DAk!;8&=s>g%*vrHr6eyYKqZFR))>frqazqk3+0)M%#6pA}f8cb*V(C!nBy0nHs4IB+;X7i&`lvjcjVKHa529w26&T8)VUvD;22J6_8Pd2C5X;tYv1Qt6^-}Z8j~EwjrxejC`%U#jQncj9M+Kh%CahWo9U93fWkqm0C5T(R{ZP1Tl#+HVq<e7@{Q6Nli3rg0TgIW=Q~>Y;9~<wvDY8D;6tjMlwN+6bPjL2pllZ8yLL6rJn7#o?Dw1)<k8jgi*h8<ZTV4vW-NM3`vZku{4rqvl!A%5@Jk}w8IGs3|PrPBmtsn5*ZXGWg#I#3?_iGX*8Hrf?`c7WYQuVXrwDisHoII7Bs>!i(?yOV#P_Qf-y$LXxP>*Fw-oFCS??AG+3lemMs)f2qbAF+ZGrYqO(L&'
        b'NfOzqLsM%TMIj^_5t5NcBS;lNAR1_7VVFh+BP7FQLrs*%#Uz+ARyNXN#bO~WQIe!KpvI)4s);hTYBIA#tXc{v(UW3J1W{6KYvs#gv5icNXvT|J+Mv~DD^aTrO}3y`8&eUrtYblIXf<NmjT$!5rV$agD5FtPXxc4Cqiv+NDlv@~ja3%Wt&NjOqikr{t3?}ZXpO8G)niqP)g;MgQyENAwQOpln^A2h(Xp|%D;r}4i$!e}tb}c9i)hr(#%<~7YHg&-+Dc_Mqhs@}xF*RZ8Zn64D@LP9ph$`}qf%68BB-d_7A;`ZYLij6O%zmQiApOKqZlZx*LKHQwPQ;Xkd<$hxr-V$u5Hs$YR02wY>-xBTU7;OwJ}3ht?lO?vQ3_Yrc*U-uS{FM?rdnIZ3fuXSg~7Hrc-5SLmi_JmnPbj)H9|!ZCFsO%~^r0TQh4k*)>ICv0xuE>{~tDn?}lBwO+9Hs_yNn>_)UswVE#Oqh(tSrL;yXD-BFj3fPL&)YK)AR>F$eMwT&DNwpGH5wyxAHo#TaU9qfD6@Vb+T{&)G)r)LaHH{TpN?TNHOwm=cp|MIR)-_<OY-<`TXp2~^YN*k)V%mt>$wFf$(Y0ctHlnmaP}-H6n<}W%%$6Uz?if)PHANOgLlqi`+Mujjv27KjRudRj1yH=_Dy+)PQksiJMva3dRyHiisM;-KXf`yOi&-|<#Zk0kG?7Lrfs(8mlU6p0#<dU_)-;=9*2zL^C2WZm7@|#OH5mdSHmJ5UHKS^csElo+M%x9pHL+A}V#SPVjbgDBTNWaX8)F+3Z3JkvU=6X06=JH4SlY(Ptro_`qKY*djU^c^rW;x-M%gu)s%C=5qe)se#Stc`#w=JhnOZd%stgs7fQm~|X)4+RBs6H+EfJ{MhN#7{iy0YEMzxJ>S~jG?XxNRU&_zi_jf-s|WwuKzY8uGYR#A<NZIdPljTIWjV?}B$QAWn7!fhL9*;<)G)P*r7prbWg6|@G_V@0vFR*gonqiv%Wqfly#GiGRuPVLgQ8)I!0T8veQwhcvOD6wcwP#YCVqALa}(Q6b{8ciDcZgM-jGp5xV+VZ<9tkExa;=2j48nrEEtgV`bX#$FB1!MB$#;ngkb+#niX;#&>Gb=MukIbDFrM~v<M)>pINUSe*Rvm4U)FK@g=G2yrjYU9WtVK3uub7U)wxaozor+shqiWbwOJbPCGPYLFn|7+!OJbw#>)Xjo'
        b'v`b*CXd6Ycs@T5Q-<~C9y?;LM$B0Aq&rk?`NeU#W60ntsicO_8-+kI%(X^XH*iB8e(=$;)S+y`oR?A}>Xs<T5xv1F0cl3SB?R{5!-ji2%SxGcTpwKe1u&t6m-sV<iY^K7sQMTCBQK^!?zVCm&^?G4SKc1g3*)6k(C6_Ly8x-G~ZK0Wtc{};D=X%+@Zt>jwQ2kwj(1Ogpb=g>5+zXj&x)wJuG5fa-QaO$>-O+4)bJ6PF>=1cq4`&;U?ZMkw(OX;lj)RY5jO52_3n4=SreK^mv*)i5+YRxLJ`wR-U5TG|c3pQ@?C!N%5Wgs=h-P7sv<i&wGa@=r=PNf`xpz%5c*-ph#u$sedE40&ZsIcIU)wu4xicp9@~hl=%ZFn3E@i?BNmW2&7{Im|Q_co7elA%&%KmX*RW!mOZ-$-H^Lx08Q%>lmD=6($t!snrP3gSL_<34mqoTa$gA74dsK~HLZQ5y0IPJz2%BFRpG|Q{9yw9)HJLjDbhrZrwqQfxry71i0)=HuH($!F!_WKKk!I*kgrZ7Y;Dr*e*p6uT%f?U0KhW>ne$GVj$y0k8vuFp{OpQ!1-_tS?(4NCO)g)-OLpkmzGRNnL+*_)XaNGgJX7|F)#Et$4YA^qAIk)UG%iSnv%n#yx!)Rg+38AcpRk=!dJifxj`v}!#%Q)E<aw9t}9X*N=lEQz*=&{(!Cg%PNtO#8P`q?R;m?yjM)yLE(z-N+<{SknzDe>;%{jR{7WKtykO-eY_D?;on_Tj{vD(M+Qj0M^#Yezx4CsM<{yHIy|4HDc3kOwu(lqN1YOD;U8=lF>zr_qk>%e@)oMCFjk&vJvy<e4fvd6qX}Wtec$aZK&HTFs95_!TRo_Rc)j#P}*6AVLm%KmS(NC&&ip(p-Lh$s|p5c!L<<@sEDszyMWlOmEE~p3hvx3t7MIhSfgg6D9uClX6dl4m9+szR@kTI%Wb7Vir>EA{ExMb+Tg~+p`>CGAy^#M9kficRTOnQ-wzy^S>xrC;=?iPW)T`Y!M6^UnE^;e3IdkeNVfcPsWwdR-I)(a;tkuOB46|IlzK?}8Ulb@dBUMpmX#PU`2u+Ny}o3MUBq*9*E0e^5gTTYYH>l0khcDBi9GspRaP+ItaoBNGa`bl#;K2ep|IF;a#dr<*>x^{Q#N`=9T2cq5-^NZ4f9VX)KE#gYdSR==We!ED`jQ5*c+inR%a089FnUrVLNS6fM}8e'
        b'$&E=C+nTpFuQuGoY)p$YC1WN<J^9++_jELBqfr?WH6lb~QBa!LDU;pEk`;*xt16N#NW~&X%%POXoz~Yjq_58BcIr(jNXCmMF$oAI8Y(G-nn{fcHpaDzsST1g(NA@*Mlop8Nvvqq7K0iLMUzC8qzObyEMrBnVu&_MjcT(gie}nIQAJ~F)M$v<whGwQ7BpKFkrvQ4lx$g>Y})zV8&Q0=x^0P;Fw(N}+j9gJV`!{sv{8zL4MmNtXlT$_wlr9_0u2_6BvK)<s*6ZtVk1ec6k022)fS00V?{>B&{ai7#YKwASlFo1RyLB2u}O@DvP4GIWTL3CwE?nLiqusaM%6}IVNF<)fl}0CDY05Hjfpf?Hj36!EGd~;wPsSWO_@x}vZc1gtXPX0H6T=!TG5TQV)<Gtg^aX~m28V*wpP?_2(7bhP}wZmlo+jqhT5A&6XqhXYA<LzB)cPSnW?jNrK=Qa8J4E26xy3stZhasV=G`QW??MChA0%<KXYMSl^Y7$O4u6FDYQnTR@+u=Q!^_8Oe<)ui8hI}rq;-|DQzvQ7B;uzR@&y6Xt83bq{gDrts1i^+f3S!)P~q1O13q$ZM8<pg$mnh#ilD1YTFvNqiv0`R*JQtOF^uccP31lN)1`0WQ<7}8EYEaEEXe0V`&1hwKH$F>8mR;vnfrK*;<3UvFobaWnd)8XklzxD`d6hMY&i7ZK;Yj^YgQ#WiwVCJrfn45?_S^qar9CLRL;lvKlSvwcRe&jb<{F8!}Rur5i?|%t+b|t5q9iHWJucv=v)4`^Ov3SkzU@w=|YbOB$J*3w-2uC2WfMlzT_DA(&Y<`6by~7S@WkqNuf*q-_G)Dr~D_RYnzo(;N3O>ZP8U(`|`hR*Z(*W!&quMYby<YbCL@-{)^+JG*5>S2ouzC9KHXQLQO$hzQBCRFuggg0YOG6j7p!VvN8f*wLulWVV4Vl9Hr~tyrZtD0Q~SEsad2Y)fG+nwqw1YGxIiQJGDJHD*!yZ0WMGQWRD%-tDw&8)7J5)!S~wsy3q=d#<co5sE8*w`Pk~l-XN+wmzqpHEb0`RSeq3v0~1;)!Xj3HDVHI%7|y?NFR=}Ecw<L$f~EyGKo%rG^YjPd8b@ix-O%v2MWUrjF^HT+AJQV=Z!#T&e=T#;g1&@$t*>13aHVo5v5ephJ>tb7TXbCWR;#|Ay^S)6d<9exx*AhU%l4X;wnsS%DJGRWKp$=ntP4P'
        b'jf_!SMKXbzG-DJ*NhH}+)t0g#kgP~ZqHI)cM4M>P%SntDLnca%DYR;6Xwe#MHD$E*xZ2fCl-fgK8nL5R%z_lH6<Rg6NMx|5M(ZmXTODUwvQ;M0SM>fpF-Fn0G-T5@N-3s{5f;Y8hLMboRAj_dYZV%-RFE4Hs4XH`iv(pcMzKh36=N9635#r6lE$MLv9%42qh`sNY_?Lrc)HUXA`=-f7E1_f#cWzO)Xh?D`*%`X79&KaB->WmSWqi%SZPF1#-*Y(5@SM1F(MKp2BtKcQ8Q7rV@9S{jT$W#7%@yJtlEu~B*irup(4aoBxXUesKHQ`sEcE2(Q9LEi)$Ne8)~SwsI5lUHEaQj3tEC(P};UDZK#^j6jY3pM%s*9V^Osgqf}`&DlHi;jiXU)8(6KN)f&kfWNISVu}NBsMTpim+ABzEi7~b<jg6w%iyGB~VA5+FT8*|d6{|MNY@ntq3eBk1VzCyn7TZx{Sk}Z<CAAvan`;`;ZBR&KTB9Xx5p9x;Xf<glv~2}Zv|Cbb7_7?HDr{RNY@=bdU$30@45KKt3Z@l;nAJU<7dfq=DkLH+5vbZWB&gJ4jV97;SS4)+)NO3qt7%Q4u`<<7VYJwm)iw)Zu}s#CL5V9SWt56wqokb*#oXB9%~@M)wAzA_X4KRvvPR2Uja9ZXf`SujmbIA;jbg1EG75`hMOL~ylSKxtgIgBZ+_x>XnU+iQv5vDpHQmkDDWq+Z&+WHLR>qKJYg>QIKPQIK39bBYZHX}!CK3^oOsy5MNl`><jFz!&V^N5$8)I!1OJz3Iwvf~kBGk=C)zA}C)v~oHk+c4`X$M1UD{r&yk7V0Z6w=8htXWfS<*sRG|61mg3QRyoS(al8(WH_LB5Nf9w3#h~XsX7sZAC>Ev}o3f0I8<R!%~veq(qR>YK;b{sG{2unIcUKXfdsV#->DSf`)9Cj59{aXtkozv{AJMgJDcsi7{;@qisR07O{d8WVBTp#Ywioq!8OOvKW(VHc_-isx4xS8qt!)8*M>bVy&%4&7^ErGMP<9Q)OVZn-gTL#ajzvt*dHCtZK!g*s-;+V%XGejZs?>wHVZD{+i`twUVO67SU`KW=7FPs-tMFV?~WrV@5HyG*nwf7R9ZS4N0V<1&bP^ZEx<Iq-sqHVz%2l%<D+X6|+l4K~kqpT-L-!HH%SO7LsiyYS~6qLeQqEg{amoqR?zqnhim*L{l{usMRr+jcZ1r'
        b'*%_kLYeq~Jq}3Ifi)?LR*32ZvponQnYS^|5XrpXUSrpBvOEnoodHw!&1-M}}S^huA{hz3hLNY3`MIx&fLsV*1j8w%kn-p!0X)<F)QfgCVAljtGL}=Q@Sk_93BSlQsD;CjW#>E=UQ(G2_G)9duO&HcSh&8CFt+bV@4N<gIT7ruhpww0~3M9%BQ&F{HOxZx%m9bjEu-Gl7wHX^$GK{P%OKeS}Dz>85#;t=<Vys$BZHbz+R!v2u#BF13ipIv(f=gpjtwz))+9cerYi${t+}hU-Cao5bR>?4;Nn)E@WGdM;B@wRD=Ay82+}2@HZFXy>xXXsE5wumYYc#BF8qC@X#8sr2Nn*uRn_?|Nv=tcAQAusFw#jQ7Ox2BIqiEHOMw1rNXxSre8&Pap5{k4^X4ROIg={TpVz7y;YSo!dgo8_JC{odywiUKkD`K;11rD*znKK$KMO2hlqgX020&HeRBWT4;qR?s@TWG5W)XFNwl_O9}nrksxlErLj*2Pg)BWh+V5@Qy#ELk>-XtA({*wq^qnOPuFSk<zODzt4IRT`sO4Mi~6+LSh<Rx24yH5H|l+g2$}s}+=%D5erIB{rhgDB6nI4UI;NV%9dQH5$bm2GJIQ1sRQ6DkEx=nHfb2Y*TGbMQvG<!X<4a30oG8Y-%bssWfQVwHsC{NZQ3AR8<-vwTev<qisgg*;yk?4Mk?7Y7whNjTXyV8-K0BO%}iE=2~R31eqF=g`n83?on3xR|t(pG+Si=M37g^-~RjVXMpBOl)n(f3|X)F+)Fph%I6}l`z&pI-d{~t^H`|W%WkEKDgcYft`?C)^S>7P^ki4M*ZzC``@We;B1%-V1YFmDCnjXVTT5G&b4bk<Mz+OKwk?fpP?q%W?Q?A@wvwPWsJ19jHn7c#O-Wd-zi)NpBxXqxNJc|8Sc@h~jh%JPvA>OVGEugTZ^stOGJuV~?)qxFQDWOsTFIm}8nIOv(Ltg_k)<GlgG_@-5>isLH`_kLdfj7DTk61i7eV8&2c-=zs9m<54Kb~`wu*?$4X~73Mzm~3sAiL7qBcm9#!O>k!5WiPZS!63+)&o*E!G3Q?hku9T4AObsR|6xlM+M`67#Y|3B-q8**Z!J9j%D&%cDSJwkmWcyI?4Zk}80t#c4)0CPdmI32aEpA|o3}Xl4Z(QkD?{ku(u7QbdCj1QJ3`8A&7*B$Y5o*osC?BNhN+iIEV1qXx-AiX;+3'
        b'BxZKOR1_4=Oi2)JrTbmDmZqN0Xm7H8P#BP-f=(pOjS}Z1VJ$?Gn-O5frfe+C(U6lR_qx2;C{d)Fnz~CelVWR|eCcZQ&SNG1x0jU2zU#9uKUd!E@U&j-%)@DN;H8F)B1V+4v5xDo7?$SfrZo_WK}sZwWR1(4MnuFUYeH!gT9B!Up&Ci3%1nb|rZOogqHLsu6GoT>Q%KQZm`K9L#*he&4Af;Hu}p|U!UUNkW>zGEAi{~UkYItMNQ7hOUE6abNSY>yK_yBmWeFo1Y|9K%K$N0sH5+LZqcUWcO%be?G*~vlQKHzbh>51mOB>x+DAF1WL};OiR8eBuy?b`3)#A}Wap=boXx=RCk)|Li1fio{+g*E|#wLcMiIj>mF(O{>lTsLJ5=O&Bh%{*!m^76FG!bPo(qX1jV8W7384`ptGd2lQF-syaW@-_l=M=+5BvO#Vh)GH*F^o~QCW}VK#f_-JCYWuFnN*sJ(P=g|EKy|G)+1I;qw%<<Pj$k^vsdGuZPJLNGG!(<kH)x_T)9TOw^iNS&e)+V8%9N#VX}l;O$b(=Zn3-f^S=86$qE<Uc3ziETNb>}${rBp7^D%0n2k<Kz{HhC0+}X7f-*7mxpa2v1l+~F>)zaL1Vu#&bCn|`iIs}RZth8B$QVH~2-0TfMng1Td$Zj!GAX5nZ)>_W5m_cNO&dt1r5K2nG?NW6ifEPz2`p3^BS9$HWd>UtB_(4vY!Oi_3M7+hn3<B)Q5e|Tnw0}1WhEe_Oq7}fC6gg0Hj0g?(I}K`WeCiXVr>=z$U%b;T4u#$$^`_QWhALJG!s#hAS)Uu#>r&FY+}?KzuDW@I>p=O_p23C3W<QKqiG^$NZFdwMQSmvBx@TPnSrw~1j{5+X*IdCo!niypwv|+G<NCNF$F~xA+-^MMJQ27EQG;@B(P~Tq-|>`i!4!oCI6i1=E*f<SNh$wQzmUMf1cZUngyasBW#$MAHCXUjcCRS)}^$ai>&>PZDws}T-y@L%%PRDJqmQ%(up?obgZlt>AJ;WO35o@NNR$yRT!=5tm?A1Ygx50P}P{)jIma**;3ezmeAIvTSJpp%5A#Et);M0m4URR*-L0kVvUq-NUJh~H3b_I+M70N+ge5JUchXxWm{}U$uC%)lDBmtb(HNFGBzi&I>lDBwi`=nErRux)?rPRvo$0=X3n>xZc4UnwvB3QLuhtXU82I7m9m+uGPV`96lASqYK<Ef'
        b'jYiguZ!T@IYZj=r8cngIMvGClD5@$oq{h)`)LPge+Se^}RZ+IoZLC{HwoMxqjZ|!CB%m!DL8+G2irCQ`7O{mHt7cY{D`K|WNGoF40<;#!(P*uUXxg?@Qwn7jnOLUBtlY7wENDwbxwXQ*&gQZ*#*LY(BWR44iz%%|x0_cikXUJAjU|3*OR`qan06}JZ5L;0^KO($Mlp)l%XGz7#TykxMTpUi8kwwZ5u+H?$^yj}C;_WfjYd{bNEA~jWN0yBQj)}Ih()cZ<%!s<?uC8DEumjA^SIluO|z^hp`9_-$!$tEqjY4CT{U2>YiItgpI>IT$}P5-&1)5njFt@*pxE0LMS|F)Kx0vJb7-SNVJv9CRT@KRBW#;eV_dmgWf)U!OvN!<NT$u37Rol-TMem8Xs7EaI>4=)6__Z(w6@AC3SzcUqiVugg&S(6wHCu+vWsbKrLbFLXw-(Rl51>M(Q6xOEu&FtBGyd>rfsw)ptTYut&JG51*EiAjcjaDT1{qeq+8`)Y*?yF#?n<94JL@v2l?HqqS)BRwXsx@qB4}MrlxGHWo#v{EnL(TMqy)HMWTahNQ)Y4^R04<VP3m(wKFufZT50K4xZC)fRa?}uFY92R3sEz5>!%S8ws*i8njzj+eVC9gGP!?6k@=Xo0W9Ng0?jp+e>YzWf`?Huu#+*uw^l;Y|C3>g={Nfl~y*`w$W=QiyKC*ih|Kb(XEQbv~7yUi#2AUm6;}L#cZQ$8c<m*mW`}dHpy&jNl_b7g0yN)YZ0g;NoxkyEsaD~22He7Z5st*GHNz0u?e*sT1^(fSW_AZwPH<~RkE8YsA7VfGO@8(t(0v>NYrADl-0JDR;`*rLRd>#EsdsVq}bLdu^TEDwJA*_D9R+3lLU#0H5n~Yw$>|2w#6pf8n!Am6D_FLNZB=5(X3FishFtMWW|ePXtpt`v~3lWT1-|dixv!#DUyvEHiKx5sw`?XqR~?-q^y~i(O}vQ7}}Vbn^Cb<7L7*9s!4^d2FA2)8I`-bwmG*<rdB-%N=idXEFmZ)#bVP@3lvziRTikALIY^2cXFcGlF@pWQp~O<gHc<kJGsq^MyY|Z8!)2OZ8A1Bh^%OWmL@FCi)7X|%QTiW7>x#v8Z1*txvr(7LSB_hZF{>JWYU6L&Khp1qLSH`4XZ_JMQx~{YTIROZAGBfwoQ$(XrQ;dsFPAymP=xrR>@+4EK->&5@oTYXsl$~(QOqQ'
        b'QIa$kh^V#YRn2NM3dQ_t<}^h{)MFUbmdP5%(WJJ~S}jQxA+fYZq>$LgqivueAlpT>ScpogFeOA_)+%LRD(7hEcHZngEh~2%bd=HnQ$UrwxaD;K3sG!QtZidxh}M$S1wj=U+B9Qm*wmOH#*j)RgseqlX*F1^Y7-VCM$xQ82_&*(WYMBAsx2g9lT@0GSlKHYjB7}mjFvXBP(&qBV^JF$CahqId3A~1ZNjB8V1{KhYD`rg>#=5yVx}b;p)_fl(L`$$Nsu<lQpQ0H)XXh1sIn$yirF^BSra3qHL<9rT?qf_2TFf?RW$)bjC{7=lWhE(9<r+pqvF++WdTENEwfb(gu30JZEa4{uVlT3rrAu9S&D5<wHp%Hm2G2d8j3X&G*MW#Dq%+3d2?=6b6XOTwjl{kjbcV<DA9^cZ4n`<EKzF}je;zjB}i6HqX|+P#-!Q}WQ!$97>yeDU08!fXpLmlZ5cLEOD4%yHKcQ#?3$vDNK{%j$+T_dw>F|;)+;rv)`hGOVpFoVT8&QVxkjXoFtTYNsH~cjzFUwQv1zG66*gGOY9O`?WUwhkB}SRGVy%F&hE~ehtThT|Nn2$adE2c_P;Exa%vLg(Xx1^Jq^(MtEiBUvNvOq$gp8WRrBSxDYhyuHBC)nalE2ojNn*vLY=IR<jYgo@$+KxBQ}NojJGWiVS8nCFqU%*lWKEGaOIU5R*rvg2REx5ssgp)jHVuti6=K+jbFFF$+iX_b6_VJJg|ZbD7A;U~Vxt)-v8dZfS}jGQ4VYFLiqu;ri)NH%DnyuMu>~5~jRvDev?IG$Fj0!sXtB+$&7`V|#FRoPn<W~Ns7(mOLXCvUVKNwMEt6z4r6v?oP*BE#OGQSa))Q*Rt46FPR%Fr*i)Br!rqnhSvZb*ln`;|r)kU#Y7B<GzTTnF&D-;@<nuQd_Y^<%eP+G!_qZPE-ODSp%L~T<ou_S7Os4FCvi$=w1l2xN^ji{nc76{g&O50O4Y)Dfwn99wSs<C5Y+A&%xh}%XsX`-T_tX3%_Sh1-#HpQ%4XxQ5%Ce#+F+fl4o+BHG8D^Y7=v8dIJL0G8THMB;_X*R_gEKwGVRGKQHtimZWY|L#@tXecyi&R#UEo@PvY*bo^sVf?yDhf4?q^v_SXw?%k$}1SP8)U|!qQ)^4Z6PJ3EgNG=MlD2IjV3E&Y-ETEHIqpZWVVRd*tBegV5tqGQcR?@Sup|zS!NiD#;C<;'
        b'u~-zXmPspSR%=3nnJta9QB(}uQL(BGV#YLV8%4BOtZidhqQ=@Pv2C%V6ks;Rim{_;#Rkl=g2_Z$A~b3>q^c`Lj8+K6Gh=NP2CPw%#j;fzOi~!CHL<Z&P)4HIu|<k1l-5lai%CY*R9Z1fjYg%A7L8+I#-kCmVKyvUji|*&gHg4kBt|xgmeN#4F^d~8p$OU%#;C=ywHn1@*o|n_7Nc0Ahz%QQnl(cymfI|-sx1|^Olw6I7>sDisDz@#TVkU|(4nHDv5l-_QAuRRHAShG2rO$QCPNUGlUS(QGM3XOYGfNDBNVcXSWS>Z8DeHbWr&g*Nlb`CM42RJ(iCc9$}t-ZNU;WqhLHm%Ovyylkx7v>l1XWnB!MK!CXy0Cq->0c!zhR;N-PNl7};gAfiozP8Z?Zl7K&pE63Y=1B&8uR$f;l$Y|V(-Gh<k>QLPq>P;8ouVvJFcw9F>g{8qOM8)(+pw#7-bTA65rN>WI{Ew43lh_Ga_sMSS-7AzFT0iq-%(V0nTf;CB~v{>2!F-3xs*_D<wQd*UYr47~}Y~G1yqd9~YR3$`Y41bT4;&UK>`6rmL3J#HoO&X(LzhpE9lhE{Otd`pbjcF5WV^o!d6x3=gfuxYdV<i@W3o~M6Ofe-i#iWRk#$-tbP!dv!4H%I$QL(Y3#Oo3%h&_!HEHniHq{z*ctr;k>L~8*Ly5_P)Y9zE8$r=r@Fvw#MPPR6XqDn-slpgDoYTicLF^QHWD#a146(vT{LSm?s7E@@YHH{?^30T5Kwo6f|GD1vC6(KFGH5o#hg-n$~Q5eaiXs80xY-GlgqS%uZ$%SIUQLsUvG*E1rG)77$L}<yVqK!mgHkf8=O(jSh7K(}^V-%YviUP(aR)U&nNP#hCSV{vSnrQ+>86-^6Y%^P=oaW{+j1eS;khl2dNm5v-EEzPK#=N>oqb3cqO_FT0V^W3+Q7n=+T2mE^M5&Rc#@D+4pT2$hue?ID6}H(#wn-{9OYiH|=4v!**xJU?q@vn28Z1*Wv8_TNOk`hm+aVHVDrSg{jFMofAk@f`(TXCe2`v!}ihzbmqeU{osMKjR6p3t25RDNTVM8-1G)5yfS~is|Nk+kd!AL9+6hoic;{O@PsqeJ*3o!cTetOSuc&5q8M=#HN2QmVXRCRt!@wcV^cM*sqBtZ;{DPPXzB*8Hx$smEWmP)`>7BzygXs9-l!fi0y8Z4&J%4V#j*d>jGipJSU'
        b'qM4%>WLXd+W>qFMWW}z2e>#6ZJ+m!~8x~S&SL1d}2$W=nBw3RX*+>BrlnA2*@4b4EWG~k!RT@lchC)=$0j(OM$)c(%W|L!W02^&$&}d~As}ZrNh9(ne+Ocazwl*ptQwdSAijfNplCh1MlA}>cMxfd@5(0!~*o=iHOBlphlQSZUZ6?H6*v!F<nqQn(6B;&}TIRV@ZH#IoZH-$6qg7*CHnubtOllcmlNC(X)SG0{v=$)Ln!#*K6vB$7B-(~iwPd1;MHr@41X~+KWVXpA8%WKJR<W%Sh&HIKZDVLi)}uz+h}&X|U@-$^!z3x2D;Z6wtfJOdB}Uf9w%UzVM%D@>$y*g|8&Rq?ipJX}HX~bTv2C(eD`>H!Y-Xm#6xu~?K%)s}7E07=HqlzfHndjJwW6dcm9lMO3rSemBGIF35rb(eO%~YEsL72M#?)lnMXX{g2FB8CCM2v>l$sK;pwW|9l0>OOG+5d-qhg~$R8onO(H5w+6+>h;OBP8{Oe!|0CTme*HmNAuB1V`r1(MWMn-K}NEHg%<O(n8IvPudmEwwU>L88G}$mP=@kk&R!V@8Wfv9$@bYD{Y-L{e;OizSHI4Pq);8pWd(Mz%{JXp&7Dkc5iBY!*vYR2I`K8yYfgqSg(l$+4?s+hb9aY-=TCf=VKUjbWP^HYm}oBFMHesV$kS2APZ&gvgDIO+al%GEFK9g4GiNHpNCY6%n#nwltcewk$<P(V~z|v*%XE%+a)(BHJ@1456kFw1(6`S}d|AnxvVin+PfsYBr?{VvP*ZDMh4GuttMwj8q!ND@M^uL6V5IMzTOrVzB*mN+VFDUpk59(XpAa5^QLYZ?5;ZCeUJLX2@F`YBnvXjiVNmL?bFqYBeS-Yf-Bh)&$f=q&8q;jk1(z4T?(zL8#QsX*MyTsk1huO8d9ZM%aj=GFXVUiYQE^P@5!}*wX~6O=BBIv20l*WQ|c3qKs7$Qc<c(BNT0!sWGvuC5)w`Y(*NyhRuyqTE-$aqQ<OjTUeuOMPnGNVm7FXD5%>BRYus+QKG@9WumCGY@2LF7_w^Etzy<qs>ZBpiYqCg#fmE?)lo*ah}J41v{sB!ts54i)JEH5MX`$*nLtpBGfWF4)s3?w8(9J^qZN$?)>18Ev6E4XjbmagXx2n#v|CA{jaiv6YXqbgjA=yFQ!z%YXf06|iyA1BlSyc_l5Hs=st}@sH4PE8m8h|eLYo>%GF5~U'
        b'l0lm>s#?h!Ef}#-hT4sTTN@_K)+-d1Owpl*Bt#g+B9S4YW{Sa4lR|7#Y^6rn(UN0q(HfA{ZH-V>5u+spSeR8aXp+)aDk71Zj7de34Md3;qKamU8z?Lm3KCE#Eu&GR8X|((N@Ws57pGj?p<`*3u%sqwwMAlLAW<-)44D|VEuyH_#-j`-Qea4vZ<8IRWJv`rO=?1jsw`}=Y}FN#+Z0yF(^)EIqfu=UMifM(grI{eC6r|nn9&;=69U*~lV%yQB1-pF#g%NCluV@3RxDPMOIXoqDl!@*#Z1}*QMDS;6;W(ZmQA!2VuZF@+a<P9ic3gotXV2XMWWjqNwu0$Xo%Ywh&3Bk7S=Y#u$E;SjcBbEqM*@9TNtg21*1`7&>K-EqKKm!j9USdY_njaV%jnqK`7QEWXV{J$f(glZ4}IEOGJebn3+_R%o|v(CQK%!5R+q3Xc}0ODnn}^n2nf3%99jmwG?8bWYTPwG_(d$kuj+$p|X?|G@4^zG*M$v&58)JTNM(Fstp#QEW#u<D5gqLizJm16qunXGYXP|$x$V-qO6-yqf(J-G@B;c!J}IgSkRVA#<W<XTPP9|*rBUrwyh@An?Vw4qfxd>#Yv)q(HcafVv|NTqOoH|rVP|<X^SK*Av82>YBn|l3R*O46q*ofO%rTvT4YqA1tu+KV^VBmXo^sjv1KiVi!o7Xmds*VjkH?8SdF7b(G`ZuWuaqXQjCjewj!z|h)N`)*u+{S!z|5|hygQUwl$4w6c!|=te~c?g)u;?*o<nD!E9Jf5mH5&6q-qjS}<*mCM8KiqiC{g8y0A?5sad<WhDl-F<{t`q|u7Z$w3;#ltGG`V;U<OGLjXUSd1G*CM~GiHj`rpwGnKV2%};&RA{0KF{r4u2^chrR9M!@qiCSD8%B!D02(t!lN&{i1cgOoQKBHxB5fGd&8AFQO%hbG5=pTMWHeMnk!YfTVp}3$(NRgMG@B9|8yggq%$TYyV5r8~F|wM1F<Tl$&|)Y?TM&0~sMKhqMkPd{W>`>2LXy(kQoYVO4qHg%>{Uj_p#suX`P;D?`MGRtRr<OCEXg4vUUU-3YLQCD)SF<`R=*X^a;`?kqQsiSZH<aH-feO#8&)hSwXsn~N+TB3TDLXJM#TV^>AQ>`4$Ai03Mz$JkSlCAqh>l8B~}?*Y>Kv4ZKk#;%}f;1%qwQu<&D<ar7cBmN2VQSjdOI2ZAJY4d)peT8*LiO'
        b'DYA`<V^tYgH4XO1MK)Gy#SBum9~B%AGC6OJ&9rx}Gn$$t?`I|_-ta~Gb{zA)W+=WknhA=El?o8pbQfc#I3g*aUw-Y{fmyX#D;hM0&(7B%vTWHV)?sXojiYF-irT5Q0+eN;Sk;w{Od}O0D<N8qvqH(Sv9(4+Lp8JUzh%qCw3bNd$GdRfc6u*3&F2W3K%$FN-D{RD2+g&VR*P0NRYol`$!blC))XMCM5uwbNUD=lMAV72YBrzF;fYEl(lFY9C1Pz6wHTP$u$oe&X0%dcV_QbHBU>9uVzh>)OxiVM8L_QJiv(!25v>-*V;0n#8&fT11PexE8x<-|mTirzOr|qz%|UHqqM3x!WSEv}&7x$RB$1SWX$)#N&cj$Defjsd*AnB{)YZEkQq<M9N<#Ou&)s*I2(qHg6w@!utF%)ZGc4I=8edJil4&Mcf-I<8BpEVj(rp!gI_WVLj9{<I?RMEW`Q2=d3ZKsA{yJcz8JQZ2wAPz_wQeVI9e!TP<7KyYU#_&ys2WCk;=HwPCP;wJF!iVNI=GB)SfY!s<=#>A`Mc5IuXPU-RbQWfw~)eR6enoA{(2u?%)wz4lNjM$G%<<LZzks4)vsr-yho#Nn~H6UQ))(vik5;PjtX|Cuxo=G+eTwzZLzj8%2>3O77{5$wk<S^6CzqPEV?;u5=BuoNgyb+Vxp+EhLmYcX^6zsYc@2|B`qo<DGj@>$=$F`rx27BtyT>ZXpY7Th&?KC=N0GJ?)I;3Z)~$nlT#&`0$05C;H0Rivqo*h8Op1m_>_uM!!t)U3EceSaWYf)!z<-$<$DC>1jHz2no&yres#B!R0d;8CwF5+5oyrx?l?a@M#0coF-+A^Q3VdgZ(#~MvD{((?{}ohkz4)ynHV39;r2AC79y}v1#0Z5bnU#mU-fp8O{mzlC8VPH-FEGoWYR4)i&+%c_xW|VrhHPJ*zT@EFopiFd%KHsrsgQBxnkdW$3hVUggD9{aBl4Mo|DDX(r9V1jR{g(-`)&IM?w6(;*z<)GR6?r2ys*>2^AH9>QQ;}85N2e>rmuAGv|xHEXFLlqU@-=O;4Gz`}3LSD}4**5cex}Oa+OGG>F*IOG`g{CAcI&Sv_taDbvZP>mjH!%!&Z6wJ5O1D>-#Tqq++)`h5MO7;njUP=V2q8GXYcjZ;MM(XAz5S?==k+d=bvu4akDoUbu;x_3?1kfPA%`tUJ<q*03s>2kSQX_Ssu'
        b'u9@W=)8V4fdumc2P>QP}CMV1G=8AV7dL1?9Xyj`@Qxk2UJ54_mM4X^xYZ5)Sy_0llkF%q#1Wvc-^}I=~I&+!INuxKUxlP2h{a4DUAY=|9U%P{an&Rf%1WiknzNegdmL&CqKQD44rc+Q#lZD;h^A0Umvv=f%G#D~jx!e46QBflNzJ5QScN_Wl*ZzMu6Jm-@QA9)-lAt3@gGM#{zn#3^9%WoUOh0z2<+D%B^P#qn8IxsYVfcjyP~vk_^R-mip>}>~Xeqa{^R#=8M2MlioRkC*FHNqSKJ9SKq%|>CDAXG4-DE^Yv-*1RZLV#$iKSUAVz2S9HR*+sd!3I;yiuN)BiUV<O8vW;5fvhgW+IrCDETPAcO~11R&{e9mTL_|P%Q%7!movPHW*CAD;Z&68s^NDCOYYf8#bf<bs~2NIc1@R47VO9$%kPnDoBcK+YIdfWUSH)1QbxJ>jMyf=XKq`R`jt(ixiPiCZtnkmW!O$OnxoRj9%`hSeQ{ZVo5`2)fTG8DzHmd8k<F%>e<Yi<*4mQ6(!eQ&B9w4wnib6BLr&2iZf*flVK%GZf(M_%xOfX!dZlGrzp%5O_qu@qLUV4#t65&jWJ1>kGkZEGFoWXW~rrVHM9?QyGjU_m;Tn(#)%Y3But@30hUoE5*kbZNM3QVvTy0PX2wC7jV4yjt2SB*Z0nXWOy0F})XSWqOpPjyvRV@ST&aEAnvIJkOttdibE7e(1v4y|GgD%wqcH0SRkE-Jroy(=m7{ALTCSYgmMmGa)u!z4_5S+y1+hM97Sy`UrI@zXHnc{xiJ}lDs%BF<IZG3}ZPwb;GSftsEZJHkTF_dJWX7P%*^Nz<lWeV9HImw`g|JO&OK5Ekqfo@QDAZ{mX59&@t?8||HKS@3m7>yQf+n#twptE`>t$@LP%WvJw<~hdXg0J|CdI6lN`L9d(t{8JO(<qb4{q#PED+NpQJ~ZL+)@&PMjL3VWfW-GDu}g2TE^G?a^Jsw{(ZOR$TJpVix`U7*&@_q83PqbsqXKbZW==iM#XKm%G6dC!nQ)#Gh0$^OKCRMOw?sy)NPuDDU{j2TIFiNXxl}sTG14mDw%1qMQmoK%u!mKXlva{yGFv=D`46UloV<;R8}KVw%D~H7R78!XzuE5TSl^G+Z$s`yKY66#YT+UHnmNJn;Oetm27Eku|U;|ro~lk*h+0%K?>TaD{7>c(H6kggI2|>8yitpqO~T`'
        b'gKE*M73R63L9rpUX3EqRv@;d9D8kliwj%{hQ)MbE1%E$<{`=;&t(r#L6dIYaBNdIS45J#dt!B#2BV?Jfwl!u;F_p6@rlp^IY|gNz#gV#gomjOhY+EL_ixCuBDngAEVVE;D3=JA;F^No-W^GDj*flE=rKX}HHd={6|9e{IwJN|BjZL#^Wj4)NG=osVL5gHnnYLxBHq1*l#V}R{8n(*D%4XQCV^Gwr+fxY|ie_bPn`+EbSrZb(LA8>tL9MBl+R<AjZ5viKsUe8S)KMlhm6e5TqJ?3i+XYz3v~5_{fhn6r$(D-Au$4qs+A?EMm8()TjrX|Nqbp@L#w|r@l^a;rEsG_sgC8p8v{p4@#;qG<t*Nw4qN{2}HW{|mux1Lz){@#8s>Zh3DzY$8t+KWyirZ>oTANB%#I|h{Sxup>R>K<FO2*Y7rfNu#3q~}_1&cBbCe*|-6%mX`ZKnP;Zb1uG8yQVeL{)~A$g<l-t1~u_VC+S*G}V>0HDzqYFx1K!m6}^<tQsv)QMD$GR5mMOS+!Q#SRrg`3}aOqNU^mQQY9FswVI4jrpm=JYMHenu~ChtST@>H*+CGt4XP;HS~j#6(X}INkyx#^)Wu;S)ES!5vTZ1A8a1PAR-(Z~SwfVUV-jQoXpqpGWu>fZB-Uuy+hMj_FwBzHsWy!aqiQu{R;<$6K|@WfR>cOaY*vj$sI3Or+hbcrqgxwBs3i@PB`}&L47G^bWwRv8#*mh*EU;F|X=7!yM%IXo(Pgx3Y-)mv(V(*Oy4osCVJ5|FD5Dazl(JS<v}}rNYb$B6TM)>EWOBJ|WU9=P**1+BEv7=7Gg}o!v8x)<sMJBC(|mPw%2aKl-{bLG^wh>_g`(CV*=sXJWtO%XGfkT$#G$qQtEFniwX9=NwxYG7Wic7Gpe-e7L=}ahAT?r|m=URFmbJ8lWhB~decaZxwiR1`O^whkOJaj(Om2o&6wm$G!;*|jwkm@fv29|}sMf}c$ZKM=G$l!EV%nnHBtnnmnm?;SJXxb>?atOXY9c76!L}nx6h*dXv8u7Hp=k4VsVyNHQI)BZhD?@fELer8v0031sM<HBu0>igAktEoXGm!nlR<20V2Z}HRp#9(GE+>>CA%{YIyJ>|+^d{qTW>Y5FH8w(GSMib7DB+zmDC8RDNSP<G-F#D)I^eKsVo~=>#LZkv}_V$lGw#aVANa7F6*0?lNCx>+KQL{cHM=73q_$a'
        b'jlSz}*(^b5B%y+un57nrVyUGY8i<T`lvX1N@M?>gb<kZBXw>q!R9Y=5V-?-mB-8V_TY3Lmek(@4nqp!ku?@ByID*4Wv`s~*X52KF1_NV7c9x8i%8bjGb3eRZ(H120`NklhLsV(6S*e_DCEH2nPAG~<s`%Sr(XSMH8InKI*ERY1>&Lq5MzIMcjB1KhWNT4*d9PP%w<v=)2EP|RYPkWLmRQ-O_i>n*y>--@Hchn}DBs2BnKg+vUDr_xDUwlb5^v78BU4E&2FMhQ)TtV45si%-Orru*B@BugHb0rJXy)WnY?Nt6WC@CDBFUyn5-g!tz1Mi;ns;`jXvs@Rfq$L1G}Ru<U)~?v<)tM3S=NHFgKf4pt46CNY#Uoe7S#q#v~8npi&)yxBVTpc+Oe{>8$#JjVy%X%G-}4hY)0E+vc{$<iJEO%HZ^Qk){|KVOx00EVkp~5TVl|xqfuJ1TWM@4Sz#<wZ{=L8u7=9YO=b&gVA!RWEn#hDCf3wui&`raW~rM}YADIHMm6-VmWbJQy4K~BN6r7muQjOEOlhf`Mos$EhNKTNd!;F*D2RcQ+E!Iy>eF)TcDu6)XpJ#yEg}DZowux3ALKgM>CMv7TO!#1Y~5S+H)_>5=AiOtp^_+o_FHaNd%s(Gs{Xr;ny}T8ZK*<)n<Q2wv5lz>v{&o(SF<x?7AhJgY=t6}WgyheZ8EN8Ow_JXv{ouM#+x*ikt*6{Kw8+;YB51Xu`*q=@p~5a+1*OZdcD*zjbDpyM2)`lk=D*x6s(f9m81!?%XVf!S}jQvDM=A4C%N|)&uO&<OABQ8bVku?q_a?ao0ci1Bxn@ONhCDQi4qXoC*8|RqNRz5A|qy24Wf-f6pbcS%4E>cNgBnbTTx@yZN%2KHj@e(K$gu$6553+XxLFjZKG|YEJ_V(O=D@9lF3b#nP+xf?3SWfDOrTAq}CR}TAE8~Qfe`_irCt!HL+T;F>1EiRf0@V)KF7tF{mR^N?L@;NliA6>g-!-Y&lv5cG^v;n$fhjD6Ga)GPMfWD;rkWRRXqAwp7qFQ8t3sNwlq-RBcMes~R;?QEeUCE{Tj|TG%yWRBbHFOlqx^HWXWBt%Z!DM#@Uqt*Di?v1V+WQZ|sPVP&wxP}x|rscd0Us>NebZLzA_qh>O&)kfNdtk`NbYGYQ^Fjh9&v6PcGk+Vk7R@ye!lWmQw5o(6Y+L^4jR&?Dc%|Vn4VphRc&1D-)'
        b'HCqB%rm}6ego@TH7R3=7+a}pdVx-$!8kL12*#BX<VN6yPvW&%S$zwG(YHdtQ0*VG&mda|SBq(ZT*2c_Ak(oByEn1Y;#jtH^X=8f%9Wm~$V%o8xS&3##W|I}0Yg;H9$+BA8N}EITJ4Kc=TT9(`q*EF;+Z9tPW-(gSRie~Z*)}%D(Gf*#qM2J}tYWrMNwGkzQB0)<EtXKm#TzSOEscq_wQWN-q_kQlY;8rcC2bp4rby8lRfd)|Y*TG$$XKgNDAHwNELO&h(1B*AScR0wcCNC~P--?y8jEIHG-#;B3RVhIgvA>HvmmzL<8xU`%ri}j$!Vi%`|G9d#-l=O^<9><X`hxl!rCUQVHVoj2{D+>WKCZ#n`%w0megw&+BTzY5oFqojI0%dRW(*KOpPgQ%4G#?#b(OJRx*N#2{zTSSk;ZSZK%{^MT;Y8w!>r+l@m(F89CSSwd_r6dT6RDeMTHxDV1!srleN3RM@7?i#4+&M9kAz+6qeB5>myi)+Dw|QfRFzjhhjo!&uT$NM_n;pk-0Er}1#iOr;v3B4|-5h-e}h8cSqNipH!dWXm>bP%TEpn;4kQie`khl1fV$q9m|dOD4)}jM_~o(?(JviAgA|ZHWs>pi(G=jfkic*dr2IG?Ajojamkp#BCI75wU|dkz+<vQc7Bmc5RtiNQ+Fd5D*(+)=6obHG?ospw;WHq?n^7lW36zMkuJ%h!mi#`PdmDpX&@^s1#(7P*NjFrb$*b%T!}(X>2ssrHM?4D{3iZvNr!+F;XQ+RFE@cR+>-}+8SagYBSxs$l3S!-Q-HE7KGBvTUy`ud`yS^lm7p^nD6`Un#Lm{f*_)!A`390vdUy5Qjt{+MvP2rQ5$1w#A>QFD>RrDjZKne8D_8TlAU0+Wk%6$vWsY<w$+(gvbLaB#Q{cQ$*h}HRie>EYSC<jZJN_+DyYzHqeN|ESgnn%V{BTsEEsAE!m+Cit*a|GDn{C~NM$LCZK<14i%e4_1qE%2)mW{GZM8-%YBf_eX`4hFX>7>_4U&rtRyI{Os<2kfQkat1v`JBt(=nBmvr8JaVnZ0(5MxlI8BA8GHqxn>ts=I>i5WFT0W`v^DXSH>#Tr`?V^%d$w#?NP8cZdvt1~NV8BzsBwyi<7HZ_5;HU+G!YT2}uD>8zSVNH~wEemMY(9sJ<wbN}|nz1sCl+8s9t%9&om26aPMX{>IV<nKqw3S7)mWx1;W-PIl'
        b'nW>V+ZK$jg6k;P}ts1S3Y->iw+LE+J*2s}HEwpW^Dvcpq6q+`Y($g|clpeDVuqu<?%1c#>oz0v>TSkqxO&X&XDygPwWiqp7ku6w|pxxb>lr)Mdvn?A@irU6yT47PQEpAyXZLV~*8*OGOv8@zaXwzd#q}E0-qYTNTMq!x-(rt}KqZolPNft3|mKb6yCX!1k78;omu*8_Al4BX7MUgdZ5t*T(HcK+mFUH=byvl1PC=}FzqLiY=C12|1l@n2jsxeeWlSqu!6lk$)O-mGQ6aIGMe>uvcf{e;+rb{+fQ#bnz>R8&9wzS2eTQwz(lEkE=B-JhX``z7?bJ6U2%CZ!D!)}{8$b_I=Yap1CaaIjFprci~%+wZH|C^4ir2qFZ^zqiw7P3rbgeGfDzjLsgy0{u)GJvE6$fZe?wh?UFloG*P7}6%mMugiIjjD?#+h4ub)L5#6Xs^41nlImM$6E^9Rx*PXjjKttR?%#h%VODW3u=bQrqI?ZY*w_PY>LGZR@k;NwPR|<wlz|0My)2>VuGnQlG186*tU>jTPCR66;xYBqScrP(PJxU(`MTnY-%k`+Z9GCiZu!ah}6^N(xuL}i)}_LWTR2Em2G207P4zaSvJ_H#-b}GCM#`j?pcKftg6{YQx&qCZANMe$!gg7_qSU;_Vw*_dz6j5*Cd+;)YD+gF)WKBvto)uDIg6r*^!pbiM5Pqqeii<vdn7Ctp%}Ykd11Lglw<vf8SdFeXhT#Zi0<W)ipBJs|f>EQIuj!3eeQF%4Q&2MyA9nOl_jlR4G{|ixH&Sio&!;EsIgMOJu~Rlw^q3BH1HsMl&eb#=sRDCPFG}NXS!DRE3t&teB+Ktk~K%qxZ(!^<&nk{kt4%BvvUAg212Tl7<~WzuZ5+_Je3uN?^nG59hPs+J!Y+N@5YKVOwp4wX|B2BWlTwvRfF`P_hjvqiq&a+BBO}F>4zb+BS`9HnLWYv~6J2QGzX4HAQ04qQqj!v{cQkYa3Q7$r^&$Hl*4NQMN5;HASeg8#2b&)NQO$g2pTs#cCC{RvS|_V5MxOVwft%)K+B`Lrt|7&}o{A+Zr)wB58_>X|kJEDUvcFl-h}HTPtLgWePJ(Y_w_{BH58@#+GF=u~cbPnlXygWn!YnCe0;bGAXr11|-JQFw#<uwI<Y7(S)-t5wQTv3n(foHpx}x!zQ$&D71o?_NwAnD%VQ|G_;n+iX$eGXgvAG@@ezG'
        b'uWr#~wL%I!ltjPr{yywE1d)QMFcwU;8oy{M%0jV8j5cj1$)c@6lR;6fi)pJHD6CTo*`#LFHEpP%qfw2cZHj|3wn(D}q^gEm+ZzVjii9@U+M?SP6E@LmjiVYGFp)rvmc>NM$x$Z8v}n|pi&&%zMA}ViMux~qBQ>_g86wt6nl`mfEizKtF<4Pj(T!tLGLvY^1)yZoLSr>w{cUa{W~rFkODL(4XsR`97A#SNY-*!hMX_TEYAVHOwk?gLQEgF*i(r{XwzZjSVnmHBWoay%Z|JSfY*xm^qGc4p21RB{Gd5%uX)S2k3qn~eQ7c;%%Gj)CsH!cBixH^ER?x*}YBILXO+uQpQAT7_Fpy$2%T|n4fW@e`DA_9-O3A873uvl?8)*wrTVrUVvTa3_(<4f4vPD8#jS5Ly`geC?nABrxklQddw8=G4RLbA@+i&`>DBEHqT8yUEn2C&~8)-EgXc|^XwH7EgjRg`~#jQ5lH5*3Ql*zSYTLctngKeNK6>8fXGgi`S#kMS@RhmYiwzRcLnn8QHDs3t@DiW=+u&iv<tXeixQG(hfHHu4FHbGlOHj1s3t%lH>MYN5fHd_^$T11#=jZvyLF>Q^sZKBpIY>ZP>S+udKn=5Q7l5EsvF<2F-Q)LaLY^DW?Q&F~$=55L|O-$PqQKH3dqR~|*OKe7sjV9Vyt*cgTieiFHmfI<93AbI+RM?cZptfvM*(SnOt+i%JZM8+V(L!mlL{%~tS(<@V+ba@mD+&!YVzgR>*2r5?wFRL|WYJ{CHrTebYev>&m=a~JCN(j!TO_KQk)&isDAqNjV^+qZ+gQ|AvduOUk|>s=8bX;yvQ}GZXtp(I*w!tIgJ`2B#hX-6l!no*7^vG?m}G-dLWELgqE)cAMY6U{il)^YGQzV}C>5Hv#ErH|ibkx=Yf-k*TVg9@tXpGkB}R?47NXe8HfgpfqcK|vGKNztZK`OkW~SK9Eul8lg^X&&M%pV_#@fY6YhzO?wpK`1Z3vJQF&LtaY>{nfwXA5Y%51FC)Mce+%%O=<K#_%P!zHncTVj-3DK@26+Z#=Vu|sN6Y$Dh#hSjoK)h&k6RkWFjY*lP6ingI@D8aRty4_`yQf6veDHJFwu#vKsvayz^#=&h-S_s=3v__=R8i=Thjg6B;Gem4?vcw=VY{*j;m5DVBRa#<(qeP}dWtx%_v|47`8Gzc+QC4QfV{B2ev=o-D8)^#1+BTrt'
        b'h}gA8DxjklO>J92u`QKa*0F6Nu~RlRsH+;qtx_e4nAWg{$)ib%*w%{1D8y`9mYJHOg2GW&)Yz6~Hp<2=X3`jH&6>8@v^HvBQwpS#wkkk18j~Aa8iKa1g0YHXvkJ_XY*DdIVphUzEut%8D{Rcl+fy=I6|)kFTMAn!HY&Cf*lk4G*ha}Vs<yU~Y?W+A(Iah`$|yEv6-L^NR#IiLpr9=%gHesENg_6ut&u5Nnv7*^(%7J;GMh5C*{PJNvQ=A3n<=uC*lZLmLe{ZXu~@8BZMKcE7}|o>jYL~)MzyO9QH5=>t2Sk3R>GAw6KL5>X=bT5l-e<^jkQE#tZf$5n`tezFx7<{R%X;?Hd7MDDk~dUt+NufjkQIqYYA-|V!%MkHXy}iDFa50V6m-}Nw&0_D#dLTqO!#>$ta6xX_;jsQK;D>(YBKjShk9SvRiCwHlo<p+A1p+lT^xENj9TmwWT$vY$Ho(+Zr{i7SwDOHAbM=F{4ow0&20X5ffI*YRYYrQ$i@)Q*A-38k&NQsBEB=Z5k6rCW~7eQdLWBM#{=;QySLHrqmH^+JGx&3T;CbhE^!dR>3WsR>4?SQLJi>5mutHwWd+A1kj~m)F{H5vq^0<Q6WN6rfCY4G+IQ;lFBwHVr78MHo->9ZKBapjFgH75NR}NDUuAPlF~?-NlFB!QW(<^sWfSp5elNQ8ZBa|W;7W#izHJ~tV>c`7AUM}vKB2SO&Ls-Vq};DV6kfzCbXKdMw2udV@xE|5t%e1QK;CaZHU;jEK)*aLYmeIqBUw}twU-lgwz6Tm9a$?qQ+8;gcCNIv}mJ1Y@%qa5*jTVFsU|yii1LmQ6&>3m^LjYlEp?c5Js?AnTsT8ni9mo(ojTEkkW>jNg{@6Xh{r2h^7%K8I2lBN@USCS#1@fpiEd8Gel?=GO>j=1f>m3iW4R<$k`My8cigSX__LWkunjCLK#gOEsbKfi)|Q+Es~Q(v}!h}*tRx|MGQ?9u`*$)GD9MbgJ{AsB(a8U8xjqW$ZSHvti_Qi*+epCjFlT=4JO9Gq8OuUjTA&{MzmE?m9axs!A4~UtkspWn<&b_tO{jgDYnXNrWKnqvkGMr*xH*bQ9-q4BxNgQHdfmtt(z+wD;T8-ZKG(DRBULF+eM>N2CU3eVOg6=s|8V8L7=Hkuz^%ywWCI(YSd~Hf{R&U6q?dnESk*NvT7xYBvTa|3_#LRFj&cm)+}nVXp+_~'
        b'iv~1oZHpy|8Kh+fi(-nSYBr5Vj7B!7+S)cOMl5SZsW!&O+fl0;HY-WCr8X)yvKA;KBx^()Wri|iVuFlgXpoaz6^*o*wxo@U$%Z6FCZZ%FD7GU|YK=yUii~O~)-|-lMz)G5v0|dzGeu)+F{IRJ#?fN3M%Ffv*0ma<lUfT#(ODu2gCS!YG*nu}inc3bY7JQ0HYhcs$)MUc#x)fQR23D26-F&av~3V*+9Mi`qfld88j&c9h)tnOXt6?DNfv_}31ec7Q5B7f(NP*Lv8x18qQzMgNogZnCA3(`M%9Sg+9<ZxHK^5#MHr(=vRe~ms@bqw(v7QOu(g^68cMB_4O<j#nOM!FH3p%TSWvCDQyQ6M)fH`xVM{VChQnH$6t<;pGf`%?gBuf3wv2@tvXTlmX@;?EZLyPLqei1*DWGVii$<u?jY&b31Pg4E7>tRwVocDCX4)oEwqlf4v8tf9ER0awMT=5u(W6DNv|AO7Stzn<HAbUo*rM397SU0*D@HM>D54FEL9CK%8*FMUYE07wLAJyi)}usfktSwQwQS1Gu~Z6b3}ChcWgBZswl>>ZBGeX(8(4ykQL56KOh&CUOw~mi&{AQgvrVlFHA#xwRt0NCSdB%cAsQy5GSN|}icO-_k!XmG8)DRHrkWJYkyxxlDng1hTP0SDR>`YTV#ZR~*0jx{jb?>Ww%U!N)s3RqDm7&`*=d<n*;$zu0b5YnTNJ}&jai#&4XqVzA#AOpEuw8zY>7pRqS2zUXf<k$87QHc(3Zx7WY)2^wvCNOjcj7uCfKN`nwu%Gl_<ekM%b;Dnwg3fvoe@V6xz1cvlPUJtxDNj8jMSA7Kqgv(gkB|Xrx9aqeZGpO-Z&Q(Y3X*t!XP@t%GP=NZQ*}wH31~NGoE5uuWTHt!z~o+eNm5v|CZFM3uB!3bQsO(Hbg^izd`;VvLcAYQlt?fRIx*DVd@uM59zpDMd84t7Nt^YB6doY9ht38i}ScL2DL`QLI{!q*F5!L9wK!BNjp{8*LcIlUri78L>%WTO?4*Y9z#~Gex6p5sZ~=6^*va*u;&MvRPQHQ9_L>65DDOw1!sHNKK<_7}X{=EwNamXp~T_Y^fA0YG$S=q>9>xB-)s!rpgL}wxX>RS}bbCv69h^0jkEfEn)(q*u}B7qP8ufs5Q1VV{NgjBBC*BHLRxE(rvX-ipE8X6_N_owu4k!Dh;tkqd-;)(W4s}irP&SZ5v{M'
        b'j7F0dB-qhHRLc}5Wul4ztiw#fV#ozmi73|5Yi&lYjageUMGaU`D->o)SW|5*qZDalA!4MWqS3KYjLk;12CEVV#;Y4x#k6Ft7OZMChNDq!7P7WQYbzR*VuG<)r5G&{RLH6#3ZkT_EscWIZAGZn1xDH}V^N|t7O1w3B^6K`L~1RHnQcaj*ozeuTE--)HKLL&6%461HB^i>GBYb}TV-KPtjY@13Zk_djjA;p2~5<?TTL;vZ59m85EUBHXt9l~R*PiTHHeDQqS&^@Mxv;&ZH-Y{F}AT<En-a&V%n4|Gi+)tOru0tqSQrbwlzs?m^QH(ivk*`sx+HPMI{zCq}bT9ZKR|sHpOJciyEV9Em0aZf{3(jq_$<EwGkFIR9h7qEn-N@Oj(*t8Z1pD7&A15M416mB%s<#(IFKT8v#)yP?-|O27xOj6^w<7iyJ1XB+M}^gp)-zwj~L%jFht)O|62mTC`MZv1lV9wis=SWwD@AOGHu_OhT27im?ev5J|CUnHY*?lSGk3Sjd}2LorE|3l^d@6k;(!gKWq)z)7@i5wRLEu~HdELa9<FRw9H6F<WI+Yaxq8MvX>|1r%dgsW6d}qgpFQgGQqTF#?jAGZJD<(;{kP0u(|qNSG!@Yy%8sOCplR6%#8aW{A?$42;G~QlmtZRyM>Y)f%ipqZp$_i(?v%DJ6quNYS9COsNq@jL8#4hGeNw*n>c&CW#h_APt6=h)E=h%_*ZoB+|^3jhLu3OcqUxMXik*G>R0$Hqo&KQxqu7qZ$&7QWT3OlNJIt#b%joS`Cz<CKF<flQe2JF(E`yDnMl`Gc?O2Wt7r{!%{7gC8I@X$wa}8VKi!G3~ZV(q?$yc%uGsTXvE1aie@PmO0k5qG-AfZGSRVUlnN?FCP@<0Cdw@oX+qIbhSM!2ipp3`rZj{~(i<4GN*NN1C5l8NLsD9kH4PMm#3+f1H5w>17!5_F+A|{&j3k;SP{veIP|cDgNMwzPsb)xsl_--`f&|ED%N2-=B@vVjNNJG;iju;M7LqBjq6Q4JNSHPxXeMg{T1E;gXlWs&Wi+!CS(t$=QA%b;7GqJdp`dAuG;ESgkie!gEYX5ClFA9RhS9WQlSv`A3k(}XYGsQ_vn)vkDwAwlEm<pR3r4lEsHWPsfn}RXirZF5*rQNQW>##4sG8BGnM|=vtsz2c&{Z@mP>QCg)L7WGR$^L787#_H*$J^|X0*1I7{zJ|'
        b'Wt25SXw+DkmY`Ei){0{+X*6vave21iWie5*mPSO)S)o&E%q3<tnVJ&TWmv^zl(K2I#U-Oy%81z(Mhq!N$|5U9%+!TsrdviWVwo~ZENqP#ijAbk!!d&y8Aiq|!%-E5iK#I&Ajv9eqH889iH5a}QK_L(wvDW4+GRwR&_K0DO4PK{gHmjW*2cm$7@B5Sv}<D_WHeMGSfQ+zgGPo;lS*nSG=(!nV+o?s2GW~ZEsSW%3nZDSS){gzi%FKISd@kcw#}rnYC}RYh{A{lXwzasWT~-=Sqc%UtRz{ChzT}PjWY}zF|lN1Qc*O?l!--6g^aN<Sj{v;Lq!;-B+#2A$&@QnLO?~Tk!4#LDA6?A1k+MWQKM~4OJuE$XvwCH14AZ_Hbg|En51ULC5tqejU*I`LZsOylMRhBD1xLEix{RbArZDzh^Eq#kqS{{4N^ghkWC3@mSZGr+9rrb#wjK-GG&rNW|K)8G*TvwqeNE4sWe#9ZLzk3Eu}1xl!>CoMNFDVDU_*^NrJIjiqSO2G+JQIgHml{V+|;x%4QhF8AdY3H5Guck%-19pqXtJF}0~SgtZiC)RbbV(N;`o*r?T_vLiNT#wMd%7Bbo`6jsq%Dp9a#(3A+vLn)a<HD+aPvQj0pTNco55^WJ}C2cLXm9e(g!)azjHd0pAB}J+Vs~W6qXvK>dt&Om1tXVd}V{2H&w!~B>wl>(ciij%)kxg2Gsil-rwPQ6f6xeEFwrbf$V=HZ|DVu7-hARp+YQ}6<)ohm3n-MLfY)yuyY6?>;Y$<}a3T=uqXe!vYlWKy=w$fz+SxvPvhNf!UBW;MWS}as;Sgo*asMai777dNDu|`8|mc(sQs-)Ez*)&?kRBIT;C9)>gO=8+Al1eI#wjkR~$!ToVZBR_bqKjHKD6B+nQLRSBteB#hXroE7R$|81G**mRDA8k0ZHlsOZ2;P8nYPBoX)U%j2Gs_&0~<<(1Y0(vYTCA}DIlRuCfiFEwOTT<M$HYi6$B+1qf$jdvMOzjiZ!+^q?U?}qAe0xsL@4fn_{A|QH^RV6k@4}(;9##R*a0&O%gForZr_|Oxq?whRbAHEwHVnB#L8Y0%D@YwMNCO8qv1Kqikr+EJbMAF|;9yB{W8?rV=X}O|wgFM%zWPRw~79g($_1QK~hhHjSw^7|aS}T1^(#Vuc$k8){}#3e3t3rm8D78e1C%BHJ3WRxC!zXx1%7g3*mhsx48B'
        b'R;5#FVuFO2t%)(Biq=XZ#*MLU6-JWS)f-Y#Seaof7A$DVM$&DHEJclqHrS|*jf@71T4kuQjg6t3WHC``F=W&wMU51O#iLPeCdQKyOp^&yDYPbxY(-@#(q%SjNuZEv5k}KvYNH!t5t4|;lV;7fF=)}XM$Ae~k`R%U*osiX7}=(_i&-LzNEk~RuvU#yP^Pi5S({{uHcBzHWYrXqL|G$bv5>_U6B`=Dm9iL;8#R!{s5Yd8#TqddH8m_vBn)H(O$LJ?L1Rf#R4}w)18QlgjT#xKtW=pbnVM3WN`*3Pn#z_G#>}F%q_B{-wUnC@VVEGvEI^Vmv`kZDZ5Y`>ft5`mSTY!m6_JVxNg_tFRGUSUFwG>5l}d>sEk!{VM5AQJNU~DGq>{$5sU<LJq@>YIW(=g#W*BA(G;JGVjTIQu3?^kVq}3Ri8f_aEW~nVO%86EhqT4dq+QF)3)MC|&)SE?(utR1n3^g-kHX_D~nFvx-We`|4s@SZprHrO4HDg;;R>@Y#Y)aUs$*~%gmRPlgN}!@>ZD^BJ$~79%sxU-iv9(dP7Lqp6qS0*zF|0*KBWWrq(UOZ|(qP*fHAGZv2tZ=kiYhgXTQdS!+5*@r0xcM{u+gnSnWWLAgxVNrj1oy`)JB;`v7)h{)IyjvgGB;Vv}vT2WCK|+*+s1>Oom3qk_$$HizPy3B-N8>tXV^1)=O!mRBah4G-x%IsidJ>5;9tbl$k{qHKL71W~kOS#gt7^LTXJwVz6v#jaEpuH5Qp-#)>H|8Um!IFp^|d1!5A4h?$_&Sgc~m8VqDfEhxgKRLsg~iJ4I}QL}0U7=UdROEg(BXvRu3m6JslERjTFh_+EclWb`*iUUb#lrfD_SlW%Kv06yT%|)4PVl^8~){A1XR++XmVAhjHi)f<N0$UPPn<h49l+hZ=gGN}D8I&3=5wv1Rvm%;I*;1-41&FlCAcky7Z9$6~iqW(ftr1W~8ZC{ZXwgApqD?Z%tq{pX+GA3qS(`zm$x&#cl8~cDS!`(8DBBWdQDQL|F<LDcic+N1DQrn4MMaUMvqqFQDJ)U3XxfUD#>7Hcvn>`i5S5l}noXu4TN`6&(Tf%+u!&=7D-@E*C^CqnX=@rPDB6lDYcXYkErkk6l&q@TR9eQ^*wkA_jGI_6(ya(v6je;xXlzEY6-cJGHp#0QMA4H>i&APTi&`dQXpM@Eq=IId1lpODn=&k0O{68XRfd|0'
        b'q|<22GaF$ki&m)BjT=PGY?`(-Ye{WFm9ki&tz&Ff6^a{STQ=2Yn^8$ZX31vT2-+6Nvs+rpHZ7TqQG%Ofvo$Mf6}Hu|HMCkai*1W-X_ir>N^1tus<cuSq>XJRHpQ_?i(#O!$ibqFqGg$*X(E<W2$~}^N)1S|LYPx5%n^~KjWn?~$|6QdnUX~{Nr<wG7}Qay#4=<UEip+kRcux(8xulGiYsX~7&2^YXsl6NHYV7@Z5qXrLrIvCC7Upjmd3@X*raN)s<t*FswlOY7;P=HNi>RL#j`bLYe{Qivoz7EmPxQ|jfT~;FwIQ0jU}w6nq;Ugv7$9b(H6`jHIh^jq_hc|X_`_j%ET6p5^BcPY=vx?Wmau1w22#0wxeYwvq(sb1r>!1t6@z_nQ0=%6r)(tw1zaBQfg*Q&1z)Y8p0-{Fsm|CRECPABP^23NeI$3)XYdyB~2`pVj5N?WURGl)J&+dTSl>|DA?3k)f*O=QyOIy(vhV?G^nOwNn(U)WEpIlmdPg4%56fjH5MWvCMA<vN|A<5jKaj&l$wcBh}E%Ks}wBvGlr@*ts>29V3RPmi&SYS+R8@Q*rdf`T1|;zTWV$&Qfg%ZRMgm_j8@uI46N9wwX|DU*3q$S%^KP;q}Ix6+fl0-sKsDSl%~qIQEXK+RW=5~Et<hKma^GXXxdiIm2B3wAeyvPrqU9a39Xw|Hq9h$S_)>ZA+@wtwVG^Fjieg_Z4+4|EjFcE)NF-ft1+=#3l$kyQn1y9X;#&nW<qU7YRH>P+htb84TCjQwl)={*3q_231d|iB*SQJv{Pa-$u*Y7%A;B~D>18PZB3{O%+e^#h^*OLX%gDjHfd`il+2>G+AIpiVXF*K1V*%GRwb~u%+wL6t+p+-VyQKf(OM0nv1%i0CW~dXnS$0**tUaZZCh2OEf{Jt*4d;hQ#Pzt%qVIan+n@jR?21)HEhJQHMW4ECfiDEX_mBWG`6VNG)1Jg#k5jZ&{oXbMUvJlV-~hqieaN<v_{cX$!4~Sqf$)9BScv&RAXu^Y-+~FG-TGJMy-ovs}&hFsAz(-WSdq|w5x5X#*!_mHG@>mv0BE|YX*X?vTdwtqcc)ymYXXS*)6kEQ%f?2jj^?(XxbB4*1%Y`NvxX8DOt5_#-XxXbTQV{)D&&2DWWMUY)xwh(X?#UXp+@UW}!{A#g(y4inA74O%oZgn--{qvSh3j&9=-bn+B~!TSmoGZM893'
        b'vqWqwVOW)@+BVf27L6LJHpa%OmW{NVQAM;&L}eO~){wMPV%mz5(YB*jHKJuvqgpB`!CPXe6_hqnwKi7Dnu}vtsW!kS)-+8vHLVu3ZK&Ffv_+Xn#W7i`n-o@RHlWqE4Oo(r*izM+RLn{O(Az@UiwU)$*_B2TL}tZiqH0@3nozB+6`8PTwNhD@F^yV{wH6tOqKTDJwHsoR*s*MDXxhXLq}dB-)~ME`+hb_9lVwe6Z7Hn=!)de>ZM0a`7K+TtijA>tqS9?qV{C0D8)DRER*0;vn5I#yVp~uxvRh)PwH1R<md1^2TSaP&&4WQ>WYvm7WsH<bsM{8-Srs8orfX`AwXwDhu|_sE0gRENh^W~$7Q$>=M4KaOQqgQ0WsOBeZ5vcnZJ|wK(3XnLH6@ablWYy9V{AdHW|b+4L?c#>qT6I6Nn2xTjkSv#RgG09jX`W?NfHokEYwk~S~l9ns2Q}C7RD^oV`^B~QLK$YO^p?^Cd*dZL2XT9(^i<HVoK8uC5uWLvu2euNu`$9Hrbn2Ha063OhqKk5i*SvZKgC4v9_q#*(A0rEu_+bwHn$0DvC-21}UknnQa!-R>4FvqP2upqh+kc64K0)m5Li`Y!#WQTWU5_8&DR|n^hYm*;H+9Dn)Iz7NXS{EsJAl))LqoP}&<d8*L@ATT-?qYZ|uDwyL%bhRavV+{VT&lWbZdMnaYvR+AB}MH<mq+A1*^s*R%BjS@+*iDCwlGd9@SB`rlowl>DLDk~LR6{AVCTTxcUwHC&x+B6oT)JijAOia?WvRYInjY`{4Rw88?sMN-qjW%mYn`}!4n%2^5Vx+dkteVEeWvs0$HmD|}HYBjJteUh&v1DawOByW|8(7ka$u_ZSlVq(H!iFJ8)|8ZiEwZ&C6^RO?C1}=Vv6RiUvn7nIQd>1_YQt1(6k^skHcg{5TN$cYQEO!zYRYX*>jRQ)V{BDm+ZCeN(X43Lv~6QrEw+j%rpVhC#c2arv`T6*RJPMtwX)JRBAKBIY+Ds>TbjwWGS<+_v@x?rqakLjk|QM=0=6u%A!`d#q>{2U&8AywOH8$iip-|OZHr@78e(9YHki`eQZkH*EfJ<x7BdQ{ts6$lXlYwiZM7QMwYD)>v1+2xwIvlFH!-NHG*-oJi)kf@#6kf>QAWs7TO`6LieXu#Q)yddic2ZAi8eJ7YAsSpt)$qCZDVX!jbessDU~c%6qZ`eHmz2Q*;^Hr'
        b'gK2FWK$=LQDJ@YN)M+*?BPo&^vXt1Zn3B@AEs8a(B}UY2Nr{w-V`YW48yU2=G;Osi)-szcvn^tXn5Ja|R;5uOt%}5nD2A;?ts6$HYh<>>O<2lEWo*<@O)6rMV{0X2TVrcX+QMow%vEiXWUz?MM51jNBGxR+DXo}oi7Oeh(4{h)HDR?IWSd$lGbGxU!doJ%VpX&$TPSN(+Nrb^u%!X3ZLq8{ETXhlsv;UBGZ@i?8WUieMihw}Wu_*qC}FZxnGrOmM2u!^tksJq*0X6A$Tk&d$)iz}OBSmV3YOU06_m6aVznC7T8%}q1qQ5CR8eTQO(AMFjcFp)6^$B;6cx1^i$!cwvt?n0v~4v;B8n*}Ho=WX#i-G2Vk#)4)+0$#C8Gtfff~goMA+1Zq_k{}EE{8OY?{*wNuttK5s6z<EE^>z!jX(=CW=}~VzFoyGN=n7DoUGJ)g)rrMr@=Mky9IOSW6ocSsM|wTT(Wywk@bOR*kI%T7uhAt&L*XEN!Ty$tJ5t+GcGg(_2Zlv8!0ESPX2LELtSkqhmtMY@{`VB8tUoF-$}n%Bd!{jfSO+)oqgvs<t6k#@kFSlUriOnMER6l_DXfCfh`irj!_oB*xZBEL%p{YOEE7Y}-~EO_iFlt!+}nRx33DOlw#*YHUc&Ce^bfR>DT9Sz^|RqO(Y>C{`*%3T>-m)-qbjgw-a^rr8FuwTh!^jZtd}sidN+Hp@i_m^Q_>RJPJ<8&KL(X2K~-VU)I*Sk#)fR@tP)ie|DgEt-PRTTIl-Wn$DxZL&hDQ#4G}*`*ZQDg#W#wiMPTZKSJ4sbv~98*FP>)}v9aiZs&MGFCOIOq)fu8ZkwaWV0+$Vv;Fjwy{N{Y*Q;@mP%0tNk)qlsVs;Ag=1_>6wHzp7HE?Rl#odjGL#~sHIgt5Ni$fil{Q)tjMi+VC}m3&Xqk#BY)sZ>lQd}>N?^-0BUF|vY!#qQl*$Dal(r%@Yg9rRO4~-&NQlOUv13_iZL)$?%#~)^wrHDVw%Vv*tYJY-mbS!=V%U+am9kqEwIf<-u!vAeipdhANrkL!Yf-k!G}f^}Nwphb(<4UPY;94gDm65U$!M&wpi^R!jS{xhO$S?$)|Htxp|sg-F`|fV8&$O0EtxY-7GNc$O%#Eo8%ZsSYR#&xVXbPSHGx`%mQjYL)S)t@X{>7o(9J?rLYP)$ip8TS+FLfJY_V$^h_f}4g=CcwlF1gDLrkKw'
        b'B}8qSS+Jud&9W-RnuuDJDl#pyrWv8OlS){#WJWZW$|hMd!lAZlY&K0y+aoa4*`_SXEZSJ3Ei#PCv9c*^Di}tTNwQ*0R!~KmWu~?wwMBxpDJHTu#%n~{El_CKr8d#AZJJvxB(RuOAu_16gp|>wq^c-_RK&E~1X&h}i)u}fjkMD<2rRNjL|Ijo(`v=67DUois%^1lmP}05VhYMiQEE)o#))QGvt?}4R94BOZAeVDqN*($P_|+=Ol_#Dl!G&AtlDBJtY{`iqSZ#(6Ju=>jctozZB4bImNp}53m_)8i*2@Ojg1zTExj>SU7@5hBQjK46-tWA877%1!$OiwT4YukV`;MyjZGyslQE>RX4R#cTP-S-g_|_7qS3UK5TuZ1nHnIbky~p^N|H#SSqO_3O|@j%k+#K)R2I!NsEkCG8Jc4wDHdt5l_r#pAyZmxHa1}bQKF=1nnP+CD2r;uw$^Pd*(?n-6InGTSx}LzlPg%YV<Hx2hG|JH8x<+F8fsJ)(3vfZF@h#2qK&3)B-)y5MpkAlS~gP{i7XY1Kxo=c27?q;p*3YIXsI-7EXj!y#Zk2~#g!7G4KWQcX3}P3C6tpU#1v9eX^Aiprbx-8kdijkY6&A`rG*KNv{j0fi725I%+VP^TjiK-x=^NUR%)2qlVz}`!Bb;ewkV=fhOuq2O|eA_CNowBlD0K96vImmmZWV~u?EztrmVGq*okaHZ539sT5MZtsWocJng#;e#;Pk@YcffuOHnA9DiO45O)Ew=#TB&`wWbwl&}?lMv1?S*Gi^|;Wg3x_GB!v}G=pWdMWWWE)`gfbZHiLGwFcFrXcUdKV_BIBh8ZasrnJg7lxen`8cfBFl&s9#F{wq0mMSA#DYT_cizb;=%}q89L~2TG#TuDKq!MVxtR}43l1kaDVXTx2r4dzFtqf6Q#z{1omTJu+Sk0uxGb=3=n^CpCZEi`n7*@8UX|k$j)W}dpjcF3VYQ<R0%VL0%RBFk##j&EM%4BMdDM?91GGdf63`$Ck3P`~eH7SY>lqNwf8H(Ey*;$mz#Q~|3!8Ii{wGfyph@_^>&6ZJEO39f?B4W)pG^!Yss!c(V&}9$`iK3AvY6(cql1oDoCI-e)6qThSX+ctI5=A3gNu-2@CM02PG|h=IwkX+&5hf)mLm3$wq{&RAsh}prX-j4lFq1@>7@(0!re+w3G*%lLRF)=5nq?@I)Re@;)RtD2rcJ1Z'
        b'%4)$>*$~27w$+TLY*Cw1tu~nnkc@4zmRTcFF$`&qOiHa4Hf&b3S|y^`)fQ&RYg%R=?W>x>QyOC17BN_@8%?2^Y$djfC0Z)VYSBhwN&u3gsM10!NLeJ*QDtSMvqf4g%_i8GhRrcyF`-3kOxd)}u~D`5b5?6cR&7B;D+0F4Z6<82H5*phTM8PfrI?Fsh$hxc6{br|BWhx6ZEazz6jh}Sv_+$AAtuJrW^9#g(@9m5+cegLXxPT8Q6f<@Y^_Xm%yh!o*jizjp^DX{O07kx(P}Y_Rka$U8pgC@ie-(9WG#}`(#=N2Sv4eU88)L*NwgTKv|>|ZXbr4t(+b5!jZsvQwH7SX6<So5%S8x~1#A?M#Y+f6D_Ln|*{QG_HVa^_ma%MBrq#0&V5Y*hlCw6d!&Wv{Q#Phn#bqh6v`vvp+9=GF)oWR1)fS32)-9<BFk=y@wIXQItrbFKwt~@^#+fluNw&tIrUu&4SlGp*QCk|UYN)NMHnF1Ew#X)=F{nz}BU++0jT>zUZCey=O_WP&8q{c-QbL+Y#uCy^8*E_KjbmCFVvUm31eq!fY|61%#aPjT)d;d|N-bkH)NL~uO)3qnq71SaX)#4K$W)oC(Tq{4C?jhO4QMvji&(9-qfxD>w#L!1Vu-eiNu`Bgt+uAbnM|RLwH7tBYQ$?6lA~B<R%Eu+*;$1J8KkOHSW{zbYAu5;t2HzvSuK$yswl?A7Fev!O<3BJD-<%8D=bJe3dW+w)f&OIh{bGeS|p1a(rTzQw#f}mio&t1RWwnNC0a}rZChmouv1nAF;%jIR;F5nwhfX>wkot5)LTh~R$3*nwj!;NZ4HxF6`O5XWelv!Vz$(YHnC_d8nl`=)RC>WBP2$)ii2wu%BvQ{&5dB%#@MuEwv86pt*mW?(W7c<nNeCXTSnN{N{vxlMuTl)qgFPG#6^QtYKt3VS~aOGR9i);v9`&rqP8uPjTBT-wo_#oqh$$f6+obDT9|7TZBkVmXxfuSwgEORSldR?sM^F!8k;GkN|>yns|MChwhb1>HmHkHv65z%W~NYT(!*BDHZ`zhWvd0XiZ+Vc!fOiHmde=6WSa)owWW<%DYmRrD-^<jV`_~-YZlRH)giUD7_3uKl*-#EWh6*ZwQR*=g)&OmBxux{lE%hNl#oegW`xW|NkK^=RTYi2Rf;u55hF^Z#@RI%gfdo&(QO+R$+Bz}V#%~ZS_n3csY@ZIRxBh~'
        b')LRy*m5f$MDk!rk!dpqGlVH+pNs7s=Y-F@WCfX|{6lmKfqS1|tu~a1*Dip;FTP+e{WNfN7O`?-hX;Nl0DXf}QW-_)aw%A(PidLZ7jLOVv7@E|kwUUy|6I7C!B$=i$q{tDO781rWv|>$?F(w3|h(i>k84@6{X)`inMFk2o6D1N9Q*0YlNU$p!qPEg#(qmDS)WWu6iY$d}#I2RKR>s><Y-VFcY?R6^wv9opu@s4_6IrIJ(QKNdR*kH}$eS!#nX+peB5NchYG|bb$i~P~Ga4F9Xl7Zm6r~jfGSQQ0wQYrCNwTt#!E0?zjAIe1Gf7O+qiLzCjkOgCTM(NYTCHX(Y}95bGFwp=#b(;owu@10TSjU`Y->qbXjaNHTPql&R&7|tDYjEqY^}92L0D4|Ek>(jTVrczjiR<SRyH;$wAoRxmef|0R9cGIw9TP4shdV7VzG-Fk~U$6Rf}V3HpYa~nlY+NXtFd*R#G-LEm+%F$$~YbA+`+5Xtu?+jkYbZwxd{!QK*fmG>NDZO`@{RstU=XDV3F!%&nVHC~ZwGv23Ll#fpq-WkOihuxd1Iu|cgGux&;xZ5tZVwV>2(V{H~z#bHfbD=5OSX)r-iV{BSYqSYFr)LTkzV_J&F(@KqqH9=V{3fi+8TQ(NfDTQFvX05YUBpQ{PRyK@k+Zr&`H8mxaP?DN!Ns?`qn39^wRJO)8#AK^z)N4}POtWlQYc`8pA&S_v8qzCeFsy2djT$7<NhPABX2Gawq}WQ@g)=HhO(l%jYB7oeVPv#aR8)pGHV7of#3WG}4A5mviyA2_RGU#rwlZ3XDA=f@VkR<U8B&5xiKMKoO^Iy;vsyK3*0HSFv|1}ztz#xsv=k{u)Y#bCYSpYN+Dy?&EMr=YrfEvrBV$@*&1@#dv{o%_YiQAG+GVQ7(Y7@u6=o(hQkjM%ime5zie}bRMFq5*QMG8+Hnxee8&WNiu{M%zBHC54Ra((DNljR71*|rvTWAK=t43ifYT6a7RW?YrMA(yPwp6woHkQR~){@MMTGT5ISk;-8lnUEsq?=_Lvr(|76vmp`(<zxDYcMIZR?5YsnVU+R37IQd8zoxBu##Zav1pZQ3fRguV-(e!Q&Cy9W=M!_EiGaUtOaaK3fh@jK}BsQ%51_$rr0%MwJ@w!H3eqMW|kCbV@+UDscN#CCej*OveQzrL{L^3HHMPVC`(jrHA$N`R>cEJO4|xzrKwt5'
        b'7G-S~#FJpyD{D<gX%wSsX*Q!QnIx^1tx|0bg={v4w6fY|q{}MEY&0#6v{@}0#8G0RHrh6;GTRv2Vv4b?q$<&}Miz{%wKbu!M#Wa!C9-OoSz81~Qwq(sQEV#Mt)|A%+M#VK*(Nb;XtgpDLs%P21(8izHlu1wRx)jsv=ywgBN(M^ifyu+8)U?2v9_UMR<#C!C1YZkW`(tzQ%J=HZL-y*p<7F63erhr+g2@Nv01UUi)>oPwJkNNgwd!;Vu;pAQIcyl4HO$<YAa2tHlm=|+BT5eY@0<)i$YXbsHoV*7TZSDXxP=U8)`ENYYmNtwXC(Mvq@>OmcrR-k+xZC(3EJ5Qz<mjtj!ETLq^tQ4K<ldNvc^QHBD(|7(+p5+Gv|KhP1|*wiy=1wOd-YL0c0|h!Lr5jgnGYHI$)9g0UqgnL({GCTz08v2C$yXtu0vtzxoN#H^cPq=?0+(YB)5DzY-gimMhj(NVP~wUA3~jkIFaY-rSLCdD+iC|1p4TEhyNjinn!W~oNROJSN57}m2{i&`yNHjTC|BQd6yftzaBrL@MSYcnP>QH{1XBU&k&Gi{?<GSt~@M7B+7Y+AJqWNEgsv{gh}Y$}M>D%)(VWU;F;SwULUV8q$AMQApy8)C6W%QjXiQ7VNcv5_-kTS;RZYK<`48%43LY^{peRk5<zM$~LpwN{%8CbXKcZERy!RH>!1X{I!mY9>h4lD0KNXo)C|s5PTzsS{Zgu@=@^ELJA72-eL}V<yF-rD~ulsf{3uDu$`3*%;C*6-`XBk+O<~n@uTYHJfCjO)D6|8UkjelT%HbLulGalS#D5vPGp!Nf?t!sx(?=(8!}$&6R>i$~7>Nm9*1jwU#KLP^@TJ)TJdswl>siHpymcHlR(3Fv_GPOqwaQnU+vUXxL`5m5Rx+jD@Vo#?~~HXfjyQYB8-Ei&`~9HZ_XTu^UlQw3`+x#;H>^HlbLoR>E5aGMiQ_3dUC1sMIos4OvDBMvWU=GTQ_~)MhrZMQGA9LMtt-8JaO0GFFuliwj1}Nv#!WG?^9}(ju8k$eSx_8i=w;wpP^13nE&wv0Djj(%U4;DU=nK+eEe%B1LRyHjI=-BWAHwO-%)eMADizEL3d<noyBqK%j_{BBYsw5j3VT5fNfFC8G!tZ8X|sO-PbiWd>|!7Ft^xl@nu0Y>c+lTUiiBZCO~_v?WC-HAc;hn9XQpY?e%x4JJwqfM|r2m<*N_'
        b'i3S4(NYOILYQ}?8RBe#5G_zJBn1c;c!6_=jV`EjN4W!i?3l^fIY+}(>lUUfamf2FWM%A)xn_^UCS*c=FLo~{XDkhMTB1FhxSkW+ylp4!cO{;3e8*K|Fi&Sl6YKctCXqB2pGTMO6Mng+9n^di#B9x+<O*UrMEo3V|HCa$oNK;c3(^^1nOtlrUw#?WyM%gW>(PlPnvSnqWsMJ=mtrBKv)TGUkO=(SR%`#JCYGsV7VMM|-$lBCu)+<uBEiBp-7Fsb)7L!p?Nt$MDl1mi|P;Es;f+lK=XxkE1M%pp9#*MWa(qgb_O{|ugQz~OIvNWxeVpCF66*5F-Z7FEhHAbbDmRm+t%`D6bC9I1|Eiz<;YblbJrdS}Qv_?veqeZCMQL1UQq!x-~vRSn(6{=yHQz}@JQe=WkV8Mx_Ce*7*MTKQ;mMpSTB$$mfY*dyulPRjkLrkctgK0sHMv&T#l*wYvh?8RyX2@zyiM9+)lwmEYHY`ghvnyFKtVT-}8)I1@sI1B@X0l|lj6#hICAL&;sM^+zqSGX`7L64Nt+7N<u&Wyu#acFyWfp0anTujIiz%#&WhygSS`5-un?n;+Z5py@OcJT0qg5qlMH6aT#?VEQ*tQunP-bF@8(E7bCXHyd6m1MkRWezcQcXgb8d<SIvW8KbnyMsB7NU$~*x1>jV8+D4QyNkV#<8}NShUhMQ#P$5T3QCO6&pYsVkpoRvJ)a=S&3M|sx^&4SfL;`!Km7dnl>>}v=JK>8p1PTsG3ErZK%<<8LLKEW+Misv=k!>HjGqBOB66hl{Fg1vT8Qbi728Vl2C+TFqxW-w56m-H7S*w8%3dER5dm>l*-cD*3mE}m64XrBFz%Ug345t5@wpBC`mCULnhG#z%>(Mjgur%G)6@=qh)C|uv(iYSv66#%MqfW#!FVDHMWx0Bm`Jy$h4#o(F)15$u^-wG_jSG%(8`<v{03!QVC;YDAHM}l2TS+)QxLeV#QW#WfClariPU^nkJ=Y%N9sX*|T7xGG>`YNkY_{Nl39_A|yz|QWTVx8#D-3Y*^HrD1=d9Oq7{ILo$Le*r2Gh2GLs@iz$*>WTs4}D3viq78*#TB(nvQ+7e_n6j8B|CK|#ZQH6#oF(qPCB-W$~L2UZ&(rH?h)JYagKvdMMY+8n9Qw&oxOKqj8lv7ez+X~H0!kAjxGz!^kDy6FhZ7CZCB8|2hnMk5)V1=_Sl~%%RTU#c?'
        b'rmYKRCALVxlFgf1MoG1cX<KYc!&Yexn<=5PskLpQMv*{EY%3VGM%hs`X`vEqmP%$xt!9?RmZ4_06=;<v%2a5LYZ@zTSj}iq$|-EbnAF&;$toihme{q0kYyT4t&>!g8nk4wv9wlUT1vJp46Mvn#?;28ZLtj0*xG?vl&!H_X{e2+YO_r-46U0C$*Dyx5sI*u+KpQZ*)4@;rLt(XHqtVftYKR=k+4deOj~TyOIF6HW}>SRSQ0ZZq{TJ}g4(3XjY@5ew(hTcTW)0$SlCHelM^hHB+AmYjaFoq#*k|g*w$H6iLA?P*sT^SOE5^KnrW)oqgDkPwq(}Q+AA_sB(1j5Y%Q}9m1&DjGiszsw#M4n!i7|j$f=UrCW5hvQK1$#RLx0L*vOcyt+uH#shNt~63Z<!BW5MBEj2XDY*i(hWVW#-Ew(c#%-M+0v~3e*vn8^{jb*HswW2j?Ld;EQvqe;h6{gEmMzl#x+L*-*EX{3A8(A=uRBffS%N4PUHp6QgN+!mYY;A^{RT?(iO%|}LY6j4Z(XB;WSv5h8wu;D_n?<O`ij0jhN)VL|DQJ<Tn60C2rqQ*cipYs##!T1|wQOxxD5@2t1z3%xu~josv{ox>Xq!YP+G%Ff3fk41YA9`3D<~+Yl2U0~5w(C!thTbvX|OW3B1%ze*tM){X<*WgSgZ{zT1c{*GMZZ&iMCQUwzj6mDVd7fWhtoCtW#rZBxa^kQ7vtWlN7188r252HMT1n(==?B#cfMrHj3D_lWNUXX=G;AhRGTuA_G~n30q2AL^idFGbOcbsGC)7B$mRW%8jN{D9a|Av1F`D)MTjI)>hc8#IVINHA2?JsU|IHAu&~x7=tNPrYmD@qO8(wnMz5eiKb&kSk}hWmJMlUY7$LY$`snRrLktMSVq*Q!%JwDO=PB2VB2GAinL5IQK^M#q}ha)n=2a2Y|Tkgq_)~n%E%!Kn_Cu8Q#6*!WR}KQTLRgZY^pYmjg6`{+ZIZwqS`Q-ETA+j*=<O+me$R*rqW^+HL@DCmYFQcY9wiz*2xMgBqG4tQ!E7}qO5CUWSL^3wq~+w+SxM;4HB_rGi7GV+YwV@YgsXcMxv(0t)$qkikTZ@6tvS}EscdDC8EZ*$xV@>%#DqV+M?97)-2Lu88A~#q|lJawNq0vEu^+e#3YFn(o;sNRhc!k!fGQc8%e8KD^`rFTEio2V+&(8Y_x@=ZM2D{G*OakF^!NK'
        b'k{a2DEfsARAc{7uWeX{)+eC{jf|*+~S+XoyHdM+nV_O?-O&D!jrdt-$C74#oRie{q4XO+=hOvuUHK?GYVvK5RQ!O$qR%W9lkWFn!TWTe-KuMHISWRjY%G#vGsH|+5){SFPsy3N~Qrj(S7Mj)))Wu?xCA6WLni8~atr{w9vsIFclOjURObs(eG?t@bVJMW0m}yz2vt(*)&`GvKEhU*7M3iEUQZqtKL^h^_STss)G)<<{Dl0N*S+hu+V%jDOSTwSVCYhkfL}N**Y#SD%TPDgSZ5u3G3uLXcB}8f}F;tc|)E3KWpv{^gTSToi%$C&D7L77gSfMSkgt1LBq|0j*YNCmjk}zefO`=h3iLt3Iny^YSSd(EQuxuu(jcgUAG;OhKCe)Knw9>{lmbDs1L1RpjOq)@*ve?m0R#c6RL`9jjl-iAHRI^Z^R>TU}DyFu!u(YyTkXfvn%S2&jO+_suNto2evbC8}VPRsSt)f$Avt_c%8w)~P8lxJC6xpUzRT(NRB}qzZAjT=PY*CsN8zhTuHH|dJ*0dy%wFRsz8){^kEwuv8p=nuS*2-+Q(@jhnBLxL33^7`wN}_DGQlmy~A+%;TM%8KEbhgEo*rhg&yYFunGErJg&9f-gluDYZF{!f64B8tgtd<*AOtqqs6xnRrO+s0e$!tPvN?I)1Ow(wZZ6=Lq(owOEwvj4{2`RNST8LSMnMD><nM9USqQq9B4WdmYs|7MOI?m8$P}^eG&68$}YbBD@R*kiduvRN6hE}G*rJ7qcs>L-Wwj@@~EGsn)gqc{aio#8qSYoo8lr<@<GgD<^flZiJ%&b!iVzP>6P!z1i25Ms~Y}&DkDX~~6)MB<IHEor#Se1g-Ol=y1*xPLpt59Vzt7=Hf!nP}Im~Cug)-4#ZTS={>Z6?&Msg&8WnOU<Huqzow7}~H=wPPDoYAvV>V`6O*wyIUJRz@0ztY%TG1yr?dMX8xcVzA6W8)Awvf{~VF8dOC^qS`h}Nen2dA{vU&(WDb$N@*07plPCznG!+)WJuK|h^U~bsVr+^#w<lqY;8uYmW>uj+LEZP77DRigF&dHYS^~1tz%fI!DDJQS|Ya5qXDgrT8$-bii>O`Mo}iTQB78gY}7MWJ<btrl}6YUv0Gc^b6@qhERd}x#A9P%*w~P;qW5-_Dg$aZHqjYPXrn1&3Zkhi5^aRoD;SLx1yPC`G?dbm6v)s>lS)$~V%Zt2'
        b'nI<G=no=5VjG$UTVw9MMS|nmh$(d*-WRgjuqZT%q6o$z*2+1hL6|l`_3}OfgqauqdEflShTWv&GDuY%kn-mqc)W#^)fml(Pqh_otY}&TeRBJ}Hjj^`WZ6>2*86c!9M%x<3k~OUnZB%1MG?tQ!WW{1NC1XTUV-cjSlWb#bYf-J4X*2;wf)t=CG_0|)L`9{Qt%%!LwJEHOtr*ls%%ag$QDaLYnps(`W`VM;jbvi2PVTEkq}HQtV%agOC=E>3sWet5QB0OYMr?s<Xjp);8jNd9M6qbt(Wx3*Xi{X@+slmA7K=%1Wl*Tff=#xHvua~vs>Nn2MU4^`DYIKqnOQX^G}2l$+SF~U88M|Ss!&+Ai)>meGL<#4hE^n%38u`AEeMKfOKn!v5|E8cNYiT6R<#C`A+|NKNo7~uik+w>J*h;yB1>sfzwVTk*(6rceaaAap*D$CY(!WDq|~ues?^CUtu%#MimKXyU;JIk6yZWbKy=X5'
    )
    data=bz2.decompress(base64.b85decode(encoded))
    require(len(data)==1593188 and max(data)<=1)
    return data


def joint_region(h, g, low, high, atoms, bnd, delta, cap=False, price=0, earn=0, slots=(), main=False,late=False, lines=(), line_slot=-1, refs=(),case=0,who=-1,rad=1000,third=None,dirs=(),tensors=()):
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
    if dirs or tensors:
        require(late and 0<=line_slot<4)
        due={}
        def add(r,v):due[r]=due.get(r,0)+v
        for a,b,c,t,who,p in dirs:
            require(0<a<b<c<=8150 and 0<t<8 and 0<=who<4 and p>0)
            for rr,d in ((a,t),(b,8),(c,8-t)):add(rr,p*d)
        for a,b,c,t,who,p,sgn in tensors:
            require(0<a<b<c<=8150 and 0<t<8 and 0<=who<4 and p>0 and sgn in (-1,1))
            for rr,d in ((a,t),(b,-8),(c,8-t)):add(rr,p*max(d*sgn,-2*d*sgn))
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
        val+=max(dx[i//2]+dy[i%2]+ex[i]+tx[i] for i in range(4))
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
LATE = (3, 0, (0, 166, ([(10000, 52500), (5000, 2873416), (4750, 2472262), (-1775, 6735062)], [], [226258, 226258, 226788, 226258], [], []), (0, 249, (1, 108, ([(10000, 52500), (5250, 3945568), (5000, 1427203), (-5250, 774334), (-2250, 7617369)], [], [188814, 188814, 188814, 188124], [], []), ([(10000, 52500), (5250, 3477801), (5000, 1994014), (-2250, 8171569), (1875, 819)], [(1750, 10556)], [190112, 191151, 189846, 188137], [], [])), (1, 108, (0, 290, (1, 54, (0, 269, ([(10000, 52500), (-2250, 1579821), (5375, 4489899), (-5625, 3437317), (1200, 2064), (1300, 5504), (1375, 3440), (2100, 62962), (4500, 251848), (7800, 188886)], [(2500, 4)], [176519, 176520, 176522, 174445], [], [(1200, 1300, 1375, 3, 1, 320), (1200, 1300, 1375, 3, 0, 368), (2100, 4500, 7800, 2, 3, 31481)]), (1, 27, ([(10000, 52500), (5500, 1574015), (5375, 3599901), (-2575, 1714401), (-6050, 1653526), (-2550, 6897275)], [], [166581, 166581, 166581, 164584], [], []), (4, 190, (5, 190, ([(10000, 52500), (5750, 5711030), (1875, 147408), (-2200, 7474335)], [], [117404, 117404, 117404, 107509], [], []), ([(10000, 52500), (5500, 4262667), (2250, 16169), (1900, 27750), (2125, 4772), (-2700, 254718), (-6025, 829384), (-6050, 3180683), (2300, 23476), (4750, 46952), (8150, 160926), (2100, 30166), (4500, 241328)], [], [162939, 161419, 162939, 159837], [(2300, 4750, 8150, 2, 3, 5869, -1), (2100, 4500, 8150, 2, 3, 15083, 1)], [])), ([(10000, 52500), (5500, 1960404), (5375, 2425402), (1900, 5000), (2125, 4103), (-6075, 3872958), (2300, 100680), (4750, 127344), (8150, 191016), (1950, 16191), (2400, 2313)], [], [163783, 163783, 160507, 162445], [(2300, 4750, 8150, 2, 3, 15918, -1), (1950, 2300, 2400, 7, 2, 2313, 1)], [])))), (2, 54, (0, 269, (1, 81, ([(10000, 52500), (-5500, 92930), (5375, 4224803), (-5625, 3528599), (1875, 11089), (-2475, 1032636), (1600, 5190), (1650, 8304), (1750, 3146), (1200, 14), (1850, 2), (2300, 59888), (4900, 479104), (8150, 179664)], [], [177536, 177538, 178102, 174045], [(1200, 1750, 1850, 7, 1, 2, 1), (2300, 4900, 8150, 2, 3, 29944, 1)], [(1600, 1650, 1750, 5, 0, 1038)]), (4, 190, ([(10000, 52500), (5250, 1162709), (5375, 3299965), (-5625, 2675090), (1875, 18122), (1900, 39981), (2400, 50838), (4900, 406704), (7800, 152514)], [(1375, 46619)], [181643, 185314, 181843, 177312], [(2400, 4900, 7800, 2, 3, 25419, 1)], []), ([(10000, 52500), (5250, 794648), (2000, 24050), (5375, 3443364), (-5625, 3227893), (1975, 13876), (2400, 63890), (4900, 255560), (5900, 447230)], [(1250, 575), (1375, 40529)], [179601, 182740, 179053, 176531], [(2400, 4900, 5900, 1, 3, 31945, -1)], []))), (1, 81, (4, 190, (5, 190, ([(10000, 52500), (-2250, 6861034), (1875, 6051), (1900, 130143), (5650, 5663830)], [(1000, 4472), (1125, 294)], [128682, 128949, 128820, 121490], [], []), ([(10000, 52500), (1875, 41049), (5525, 4240729), (-6075, 4453553), (2300, 55228), (4750, 220912), (8150, 165684)], [(2000, 10277)], [159076, 157638, 159280, 157473], [], [(2300, 4750, 8150, 2, 3, 27614)])), (2, 27, ([(10000, 52500), (5550, 1920264), (5575, 2160808), (-6075, 4969391), (-2475, 1221473), (2250, 66636), (4750, 266544), (8150, 199908)], [(750, 3626)], [154117, 154251, 153515, 151752], [], [(2250, 4750, 8150, 2, 3, 33318)]), (0, 279, ([(10000, 52500), (5500, 945962), (5375, 3338823), (1900, 21777), (-5850, 4027997), (2200, 69770), (4750, 279080), (8150, 209310)], [(3000, 8597)], [168991, 169606, 167309, 168575], [], [(2200, 4750, 8150, 2, 3, 34885)]), ([(10000, 52500), (5500, 3666606), (5375, 284631), (1925, 40749), (-6075, 4326050), (2250, 26136), (4750, 104544), (8150, 288528), (2675, 70040), (5350, 280160)], [(3000, 6509)], [157257, 157679, 155673, 155491], [], [(2250, 4750, 8150, 2, 3, 13068), (2675, 5350, 8150, 2, 3, 35020)])))), (4, 190, (5, 190, ([(10000, 52500), (-2250, 3660037), (1900, 137302), (5550, 5617480)], [(1250, 39316), (1375, 21152)], [144314, 148732, 144177, 136473], [], []), ([(10000, 52500), (1875, 40478), (5575, 4499206), (-6075, 4297586), (2300, 30168), (4750, 120672), (8150, 91207), (1850, 4921), (2100, 5624)], [(1750, 4502), (2000, 22085)], [152277, 152562, 152022, 149541], [], [(2300, 4750, 8150, 2, 3, 15084), (1850, 2100, 8150, 7, 1, 703)])), (5, 190, (2, 27, (2, 13, (0, 279, (1, 94, ([(10000, 52500), (5500, 3898128), (-5750, 4477697), (2100, 1107), (2125, 1122), (-2650, 1488928), (1200, 511), (1950, 2352), (2025, 73), (1450, 518), (2200, 74), (2300, 74460), (4900, 595680), (8150, 223380)], [(1000, 3812), (1125, 5068)], [168071, 168499, 170631, 162988], [(1200, 1950, 2025, 7, 1, 73, 1), (1450, 1950, 2200, 7, 1, 74, 1), (2300, 4900, 8150, 2, 3, 37230, 1)], []), (4, 211, ([(10000, 52500), (5250, 4264708), (2200, 78560), (5100, 628480), (6500, 549920), (1375, 3395), (2100, 62864), (2150, 3929), (1650, 24108)], [(1000, 7428), (1125, 78032), (1250, 39213)], [179758, 186057, 180931, 172073], [(1375, 2100, 2150, 7, 1, 485, 1), (1650, 2100, 2150, 7, 1, 3444, 1)], [(2200, 5100, 6500, 1, 3, 78560)]), ([(10000, 52500), (5500, 1297541), (5375, 3181083), (-5850, 3567303), (1300, 217), (2150, 21888), (2200, 1368), (1650, 9359), (2400, 69740), (4500, 139480), (6800, 209220)], [(1000, 2150), (1125, 20272), (1250, 33377)], [174219, 177350, 174702, 169952], [(1300, 2150, 2200, 7, 1, 31, 1), (1650, 2150, 2200, 7, 1, 1337, 1), (2400, 4500, 6800, 2, 3, 17435, -1)], []))), (1, 94, ([(10000, 52500), (-2750, 1811471), (2100, 376), (2125, 743), (5525, 3518991), (-5900, 4541107), (1200, 315), (1950, 784), (2025, 49), (1375, 28), (2500, 101424), (5100, 811392), (8150, 304272)], [(750, 1291)], [161902, 161919, 164641, 155681], [(1200, 1950, 2025, 7, 1, 45, 1), (1375, 1950, 2025, 7, 1, 4, 1), (2500, 5100, 8150, 2, 3, 50712, 1)], []), (4, 211, ([(10000, 52500), (2125, 93065), (2200, 353505), (5100, 2828040), (6500, 2474535)], [(750, 902)], [154278, 154357, 165007, 138060], [], [(2200, 5100, 6500, 1, 3, 353505)]), ([(10000, 52500), (5500, 3765105), (-5950, 201499), (-5975, 4549905), (1500, 4823), (2150, 13808), (2200, 863), (1750, 1218), (2500, 74026), (5100, 592208), (8150, 222078)], [(1125, 14836), (1250, 27636)], [165826, 168193, 167885, 159693], [(1500, 2150, 2200, 7, 1, 689, 1), (1750, 2150, 2200, 7, 1, 174, 1), (2500, 5100, 8150, 2, 3, 37013, 1)], [])))), (0, 279, (1, 94, ([(10000, 52500), (5500, 3900997), (2000, 26828), (-5750, 4666348), (1975, 3120), (2300, 72034), (4900, 576272), (8150, 216102)], [(750, 360), (1000, 650)], [166952, 167008, 167849, 163502], [(2300, 4900, 8150, 2, 3, 36017, 1)], []), ([(10000, 52500), (5500, 2789256), (5375, 991592), (2100, 7422), (-5850, 4186340), (1750, 4221), (2025, 9648), (2400, 84920), (4900, 339680), (5900, 594440)], [(1250, 25230), (1375, 11354)], [171274, 173771, 172304, 166654], [(1750, 2025, 2100, 7, 1, 603, 1), (2400, 4900, 5900, 1, 3, 42460, -1)], [])), (1, 94, ([(10000, 52500), (5500, 3855468), (-6000, 5243586), (1950, 1359), (-5975, 6276), (2150, 20433), (5100, 163464), (6500, 143031), (2300, 66656), (4750, 133312), (7800, 199968)], [], [159968, 159968, 160969, 156164], [(2300, 4750, 7800, 2, 3, 16664, -1)], [(2150, 5100, 6500, 1, 3, 20433)]), (4, 211, ([(10000, 52500), (5500, 1790819), (2125, 109896), (2200, 242632), (5100, 1941056), (6500, 1698424)], [(750, 7232), (1375, 17678)], [147457, 149199, 152178, 135798], [], [(2200, 5100, 6500, 1, 3, 242632)]), ([(10000, 52500), (5500, 4120394), (2125, 27686), (-6050, 4456699), (2300, 8096), (5350, 64768), (6800, 56672), (2500, 75092), (4750, 150184), (7100, 225276)], [(1125, 4967), (1250, 21946)], [160263, 162137, 160243, 156514], [(2500, 4750, 7100, 2, 3, 18773, -1)], [(2300, 5350, 6800, 1, 3, 8096)]))))), (0, 279, ([(10000, 52500), (5375, 2792072), (2025, 4240), (2050, 41434), (-5850, 3457938), (2500, 40887), (5350, 654192), (6500, 286209), (2675, 46708), (5100, 747328), (5900, 326956)], [(1125, 7890), (1250, 24347)], [176849, 179098, 176954, 172813], [(2500, 5350, 6500, 1, 3, 40887, 1), (2675, 5100, 5900, 1, 3, 46708, 1)], []), (1, 94, ([(10000, 52500), (5500, 958701), (-5875, 212623), (2025, 32093), (5525, 2675861), (-5900, 4583873), (2250, 3063), (5350, 24504), (6800, 21441), (2500, 83878), (5100, 671024), (8150, 251634)], [], [162530, 162530, 163000, 157733], [(2500, 5100, 8150, 2, 3, 41939, 1)], [(2250, 5350, 6800, 1, 3, 3063)]), (4, 211, ([(10000, 52500), (5500, 466377), (2125, 145368), (5525, 3213955), (2200, 123318), (5100, 986544), (6500, 863226)], [(750, 18973), (1250, 26172), (1375, 13536)], [144067, 147882, 143347, 136505], [], [(2200, 5100, 6500, 1, 3, 123318)]), ([(10000, 52500), (5375, 2941196), (2125, 27976), (-6025, 4176129), (2150, 3360), (2200, 6720), (2250, 3360), (2500, 74037), (5350, 1184592), (6500, 518259)], [(1000, 3613), (1125, 7093), (1250, 9348)], [168950, 170285, 168808, 165044], [(2500, 5350, 6500, 1, 3, 74037, 1)], [(2150, 2200, 2250, 4, 2, 840)]))))), ([(10000, 52500), (5250, 3657041), (2250, 76951), (5375, 1815625), (1875, 110502), (-6050, 55079)], [], [169712, 160347, 164267, 178890], [], []))))), (0, 269, (1, 81, ([(10000, 52500), (5500, 60481), (5375, 4183584), (-5625, 3626809), (1875, 30918), (1600, 3490), (1650, 5584), (1750, 2094), (2300, 57902), (4900, 463216), (8150, 173706)], [], [178985, 178448, 178448, 174511], [(2300, 4900, 8150, 2, 3, 28951, 1)], [(1600, 1650, 1750, 5, 1, 349), (1600, 1650, 1750, 5, 2, 349)]), (4, 190, (5, 190, ([(10000, 52500), (5250, 4406129), (5375, 365930), (1900, 108038), (2200, 59610), (4750, 238440), (5900, 417270), (1650, 1108), (1750, 2216), (1850, 3324)], [(1500, 4249), (1625, 14038)], [184668, 184289, 182314, 178740], [(2200, 4750, 5900, 1, 3, 29805, -1), (1650, 1750, 1850, 2, 1, 277, -1)], []), ([(10000, 52500), (5250, 5039895), (5375, 254295), (-5625, 1212499), (1900, 54160), (2025, 40550), (2050, 5880)], [(2000, 6432)], [183144, 177265, 179393, 183347], [], [])), ([(10000, 52500), (5250, 3012105), (2000, 10195), (5375, 1747964), (-5625, 2163298), (1975, 58581), (2400, 33324), (4900, 133296), (5900, 233268)], [(1125, 11096), (2000, 4095), (2250, 10197)], [181260, 181949, 177663, 179768], [(2400, 4900, 5900, 1, 3, 16662, -1)], []))), (1, 81, (4, 190, (5, 190, ([(10000, 52500), (-2250, 5995040), (1875, 94168), (1900, 51363), (5650, 5663830)], [], [129228, 128707, 128707, 121721], [], []), ([(10000, 52500), (5500, 2335686), (2000, 31992), (-6000, 606281), (5375, 1656099), (2025, 22648), (-6025, 3360081), (2500, 64542), (5100, 516336), (8150, 193626)], [(2250, 2423)], [166818, 165372, 166462, 163203], [(2500, 5100, 8150, 2, 3, 32271, 1)], [])), ([(10000, 52500), (5500, 2335686), (2000, 24105), (-6000, 606281), (5375, 1656099), (2025, 30593), (-6025, 3360081), (2500, 64542), (5100, 516336), (8150, 193626)], [], [167021, 166447, 165138, 163203], [(2500, 5100, 8150, 2, 3, 32271, 1)], [])), (4, 190, (5, 190, ([(10000, 52500), (5500, 5366337), (1900, 46074), (1925, 126224), (2150, 37812), (4500, 75624), (7800, 113436)], [(1750, 23671)], [152319, 152549, 149993, 143713], [(2150, 4500, 7800, 2, 3, 9453, -1)], []), ([(10000, 52500), (5500, 3641389), (2050, 33075), (-6075, 3699404), (2675, 32352), (5100, 129408), (5900, 226464), (2750, 33135), (5350, 530160), (6200, 231945), (1950, 7038), (2025, 18768), (2300, 2346)], [], [162403, 158957, 159898, 157588], [(2675, 5100, 5900, 1, 3, 16176, -1), (2750, 5350, 6200, 1, 3, 33135, 1), (1950, 2025, 2300, 6, 1, 1173, 1)], [])), (5, 190, (2, 81, ([(10000, 52500), (5500, 2139927), (2000, 5009), (5375, 958697), (2025, 40089), (-6050, 3757253), (2600, 56182), (4900, 224728), (5700, 393274), (2750, 42615), (5350, 681840), (6200, 298305)], [(750, 6781), (1250, 1502)], [169771, 169424, 168453, 165633], [(2600, 4900, 5700, 1, 3, 28091, -1), (2750, 5350, 6200, 1, 3, 42615, 1)], []), ([(10000, 52500), (2050, 60220), (2100, 14140), (5550, 3794136), (5575, 156038), (-6075, 3619144), (2750, 38072), (5350, 609152), (6200, 266504)], [], [156360, 152864, 151479, 150646], [(2750, 5350, 6200, 1, 3, 38072, 1)], [])), ([(10000, 52500), (5500, 918301), (5375, 4628912), (2125, 195907)], [], [157209, 148962, 148962, 161108], [], []))))))), (1, 54, (0, 311, ([(10000, 52500), (-6375, 5250150), (5650, 318706), (5675, 3623742), (-2450, 990527), (1300, 2088), (1375, 4176), (1450, 2088), (2200, 59838), (4750, 239352), (8150, 179514)], [(3000, 1)], [143085, 143084, 143084, 138140], [], [(1300, 1375, 1450, 4, 2, 291), (1300, 1375, 1450, 4, 1, 231), (2200, 4750, 8150, 2, 3, 29919)]), ([(10000, 52500), (-6500, 3464245), (6125, 4267834), (-2875, 3057870), (-6625, 2535814), (1875, 14216), (1900, 89)], [], [96106, 96106, 96106, 86707], [], [])), (2, 54, (0, 311, (1, 81, (4, 190, ([(10000, 52500), (2000, 14423), (-6250, 3605211), (-2875, 1422477), (2025, 26692), (5675, 4072456), (-6225, 494214), (2250, 53568), (4750, 428544), (8150, 160704)], [], [146315, 146315, 146827, 139735], [(2250, 4750, 8150, 2, 3, 26784, 1)], []), ([(10000, 52500), (-6250, 244442), (-6375, 4733260), (1925, 19280), (1950, 17770), (5600, 3711065), (2300, 18870), (4900, 75480), (8150, 283620), (2675, 75670), (5350, 302680)], [(750, 5644), (1125, 3737), (3000, 185)], [145591, 146158, 144365, 142450], [], [(2300, 4900, 8150, 2, 3, 9435), (2675, 5350, 8150, 2, 3, 37835)])), (4, 190, (5, 190, ([(10000, 52500), (6125, 5836636), (1900, 266736), (1925, 8907)], [(1250, 33432), (1375, 75899)], [83075, 91413, 84129, 60799], [], []), ([(10000, 52500), (-6500, 3159421), (-6375, 1640517), (1875, 25305), (5650, 4135050), (2400, 41234), (4900, 164936), (8150, 123702), (1850, 9541), (2025, 10904), (4750, 1363)], [(1750, 6681), (2000, 18072)], [142691, 143138, 142659, 138578], [], [(2400, 4900, 8150, 2, 3, 20617), (1850, 2025, 4750, 7, 1, 1363)])), (5, 190, (2, 27, (2, 13, (0, 300, (1, 94, ([(10000, 52500), (-6125, 1582700), (5600, 3584772), (-6100, 4271527), (2300, 66178), (4900, 8856), (8150, 365658), (2675, 55708), (5350, 222832), (1200, 42), (1950, 96), (2025, 6), (4750, 127928)], [(750, 152)], [150652, 150653, 152677, 144714], [(1200, 1950, 2025, 7, 1, 6, 1), (2300, 4750, 8150, 2, 3, 15991, -1)], [(2300, 4900, 8150, 2, 3, 1107), (2675, 5350, 8150, 2, 3, 27854)]), (4, 211, ([(10000, 52500), (5875, 5730345), (2125, 176138), (-2575, 6113803)], [(1250, 37289)], [102309, 104969, 102643, 91382], [], []), ([(10000, 52500), (5650, 3644866), (-6075, 942556), (-6100, 4739483), (2675, 17014), (5500, 136112), (6500, 119098), (2500, 93828), (4750, 187656), (7400, 281484), (1650, 1603), (2150, 3664), (2200, 229)], [(1125, 1676), (1250, 11690)], [149092, 149920, 151168, 142652], [(2500, 4750, 7400, 2, 3, 23457, -1), (1650, 2150, 2200, 7, 1, 229, 1)], [(2675, 5500, 6500, 1, 3, 17014)]))), ([(10000, 52500), (5750, 3411922), (-6250, 4085458), (-6375, 2358402), (2500, 85620), (5700, 151904), (7100, 4872), (2750, 18292), (6800, 128044), (1375, 28), (2100, 64), (2150, 4), (4900, 169848), (7800, 254772)], [(1250, 4584)], [137163, 137490, 139374, 129584], [(1375, 2100, 2150, 7, 1, 4, 1), (2500, 4900, 7800, 2, 3, 21231, -1)], [(2500, 5700, 7100, 1, 3, 696), (2750, 5700, 6800, 1, 3, 18292)])), (0, 300, (1, 94, ([(10000, 52500), (-6125, 4074055), (2050, 4031), (5600, 3626418), (-6100, 1635231), (2300, 69406), (4900, 26552), (8150, 168018), (2675, 49368), (5350, 197472), (4750, 125536), (7800, 188304)], [], [151254, 151254, 152871, 145675], [(2300, 4750, 7800, 2, 3, 15692, -1)], [(2300, 4900, 8150, 2, 3, 3319), (2675, 5350, 8150, 2, 3, 24684)]), (4, 211, ([(10000, 52500), (5875, 5730345), (2100, 228608), (2125, 46323)], [(1125, 15212), (1250, 68741)], [103437, 109130, 99402, 93815], [], []), ([(10000, 52500), (5625, 3785194), (-6125, 4326323), (2125, 10088), (-6150, 1017542), (2025, 320), (2150, 1280), (2200, 960), (2500, 103599), (5350, 89304), (6500, 78141), (4750, 184872), (7100, 277308)], [(1125, 1531), (1250, 12868)], [151175, 152192, 152427, 145732], [(2500, 4750, 7100, 2, 3, 23109, -1)], [(2025, 2150, 2200, 2, 2, 160), (2500, 5350, 6500, 1, 3, 11163)]))), ([(10000, 52500), (5750, 214930), (2250, 5288), (-6250, 6208197), (5725, 2639894), (1500, 1015), (2100, 2320), (2150, 145), (2675, 118592), (5350, 948736), (8150, 355776)], [(750, 1613), (1250, 5295)], [143567, 143932, 146427, 134936], [(1500, 2100, 2150, 7, 1, 145, 1), (2675, 5350, 8150, 2, 3, 59296, 1)], []))), (0, 300, (1, 94, ([(10000, 52500), (5625, 2833222), (2050, 24720), (2100, 6411), (5650, 713154), (-6075, 2581869), (-6100, 2587617), (2500, 84600), (5100, 676800), (8150, 253800)], [], [152341, 152341, 152874, 146279], [(2500, 5100, 8150, 2, 3, 42300, 1)], []), (4, 211, ([(10000, 52500), (5875, 5732657), (2100, 248481), (2125, 23152)], [(1000, 3136), (1125, 32022), (1250, 54106)], [103699, 109443, 99796, 93600], [], []), ([(10000, 52500), (5575, 2905364), (-6075, 4983248), (2150, 10572), (2200, 11820), (2250, 4356), (2100, 3108), (2500, 6241), (5350, 707624), (6500, 43687), (2800, 82212), (7800, 246636), (2675, 49850), (5100, 199400), (5900, 348950)], [], [156471, 156470, 157323, 151185], [(2800, 5350, 7800, 2, 3, 41106, 1), (2675, 5100, 5900, 1, 3, 24925, -1)], [(2150, 2200, 2250, 4, 2, 1089), (2100, 2150, 2200, 4, 2, 777), (2500, 5350, 6500, 1, 3, 6241)]))), ([(10000, 52500), (5750, 3177235), (2250, 1705), (-6250, 5275320), (-6375, 689977), (2125, 22749), (2675, 96060), (5350, 768480), (8150, 288180)], [], [140129, 140128, 141450, 132169], [(2675, 5350, 8150, 2, 3, 48030, 1)], []))), ([(10000, 52500), (2500, 20955), (2250, 40478), (-6500, 3558023), (1875, 72363), (5650, 4740590)], [], [134084, 128508, 131021, 135623], [], [])))), ([(10000, 52500), (6000, 3494841), (2250, 2931), (-6500, 2398581), (-6625, 4541831), (2125, 10880), (2675, 77636), (5100, 155272), (7800, 232908)], [], [114086, 114086, 114735, 104203], [(2675, 5100, 7800, 2, 3, 19409, -1)], [])), (0, 311, (1, 81, (4, 190, (5, 190, ([(10000, 52500), (6250, 5884880), (-2250, 3419918), (1875, 20284), (1900, 273718)], [], [63862, 62919, 62919, 44651], [], []), ([(10000, 52500), (-6375, 5145482), (1925, 35726), (5650, 2856671), (5675, 924008), (2600, 30142), (5100, 120568), (7800, 90426), (2250, 26461), (5350, 211688), (6800, 185227)], [(2000, 2615)], [141677, 139719, 140905, 137293], [], [(2600, 5100, 7800, 2, 3, 15071), (2250, 5350, 6800, 1, 3, 26461)])), ([(10000, 52500), (-6375, 5150697), (1925, 35291), (5650, 2800868), (5675, 977268), (2600, 28096), (5100, 112384), (7800, 84288), (2250, 27673), (5350, 221384), (6800, 193711)], [], [141617, 140626, 139210, 137019], [], [(2600, 5100, 7800, 2, 3, 14048), (2250, 5350, 6800, 1, 3, 27673)])), (4, 190, (5, 190, ([(10000, 52500), (6000, 5643813), (6125, 147562), (1925, 187933), (1950, 90636)], [(1750, 35919)], [93123, 94094, 90215, 76077], [], []), ([(10000, 52500), (-6375, 4524708), (2050, 16127), (2100, 34115), (5650, 2371762), (5675, 1249884), (2750, 1220), (5500, 19520), (6500, 8540), (2675, 75852), (5100, 303408), (5900, 530964)], [], [148606, 146156, 146734, 142528], [(2750, 5500, 6500, 1, 3, 1220, 1), (2675, 5100, 5900, 1, 3, 37926, -1)], [])), (5, 190, (2, 81, ([(10000, 52500), (-6250, 122743), (5625, 2505931), (2050, 11323), (2100, 29013), (-6225, 5064326), (2750, 82576), (5500, 1321216), (6500, 578032)], [], [149028, 148083, 148157, 141960], [(2750, 5500, 6500, 1, 3, 82576, 1)], []), ([(10000, 52500), (5625, 3499158), (-6375, 4526896), (2050, 22264), (2100, 39951), (2750, 44428), (5500, 710848), (6500, 310996)], [], [145870, 143250, 142352, 139026], [(2750, 5500, 6500, 1, 3, 44428, 1)], [])), ([(10000, 52500), (2250, 225318), (-6500, 1283857), (5625, 5295635)], [], [130928, 123554, 123554, 133454], [], [])))), ([(10000, 52500), (-6500, 4193885), (6125, 3368718), (-6625, 2750375), (2100, 19336), (2125, 9342), (2900, 53160), (5500, 425280), (8150, 159480)], [], [108505, 107611, 107611, 96919], [(2900, 5500, 8150, 2, 3, 26580, 1)], []))))), (0, 290, (1, 162, (2, 68, (0, 269, ([(10000, 52500), (5250, 2703178), (5375, 2116673), (-5625, 2472033), (1925, 21369), (1950, 6038), (-2450, 899741), (1550, 1029), (1850, 2352), (2100, 313), (2400, 23894), (4900, 95576), (5900, 167258), (1650, 1162)], [(1375, 767), (1500, 76078)], [184276, 190564, 183208, 180075], [(1550, 1850, 2100, 7, 1, 147, 1), (2400, 4900, 5900, 1, 3, 11947, -1), (1650, 1950, 2100, 7, 1, 166, 1)], []), (1, 135, (4, 190, (5, 190, ([(10000, 52500), (5500, 5594439), (-2250, 3563654), (1900, 124805)], [(1250, 5354), (1375, 62426)], [151531, 156796, 151219, 143587], [], []), ([(10000, 52500), (2250, 17773), (1875, 53462), (5575, 1239822), (5600, 3535671), (-6075, 4116543)], [(1750, 35114)], [149536, 150472, 148257, 147005], [], [])), (2, 34, (0, 279, (1, 121, (4, 211, (5, 155, (2, 17, ([(10000, 52500), (5500, 1941637), (5375, 3610492), (1450, 31311), (2150, 71568), (2200, 4473)], [(1000, 66374), (1125, 31405), (1250, 131273)], [171195, 183046, 172404, 157180], [(1450, 2150, 2200, 7, 1, 4473, 1)], []), ([(10000, 52500), (5375, 5049487), (2100, 67697), (2125, 37489), (2200, 31652), (5100, 253216), (6500, 221564), (1500, 11781), (2150, 1683)], [(1250, 79755), (1375, 62029)], [168177, 177284, 166395, 159871], [(1500, 2100, 2150, 7, 1, 1683, 1)], [(2200, 5100, 6500, 1, 3, 31652)])), ([(10000, 52500), (2000, 18309), (5375, 5234437), (2025, 34863), (-5850, 1629576), (1850, 754), (1950, 3016), (2400, 5278), (1500, 14707), (2100, 33616), (2150, 2101)], [(1500, 66069)], [168418, 169332, 166391, 168592], [(1850, 1950, 2400, 1, 2, 377, -1), (1500, 2100, 2150, 7, 1, 2101, 1)], [])), ([(10000, 52500), (5375, 4387430), (2125, 23476), (-5850, 3078386), (1650, 5026), (2150, 11488), (2200, 718), (2400, 48790), (4900, 195160), (5900, 341530)], [(1250, 23902), (1375, 51413)], [176926, 182189, 175874, 172643], [(1650, 2150, 2200, 7, 1, 718, 1), (2400, 4900, 5900, 1, 3, 24395, -1)], [])), ([(10000, 52500), (2000, 53), (5375, 4430340), (2025, 9108), (-5850, 3188949), (1600, 1722), (2200, 12574), (2250, 246), (1750, 3871), (2100, 8848), (2150, 553), (1950, 1234), (2500, 44074), (5100, 176296), (6200, 308518)], [(1375, 13095), (1500, 71842)], [175742, 182403, 174648, 170061], [(1600, 2200, 2250, 7, 1, 246, 1), (1750, 2100, 2150, 7, 1, 553, 1), (1950, 2025, 2200, 1, 2, 617, -1), (2500, 5100, 6200, 1, 3, 22037, -1)], [])), (1, 121, (4, 211, (5, 155, ([(10000, 52500), (5500, 5209646), (2125, 131432), (1450, 4109), (2150, 9877), (2200, 587), (1550, 3395), (2100, 7760), (2500, 61996), (4750, 123992), (7100, 185988)], [(1375, 122189)], [155617, 164183, 154793, 145491], [(1450, 2150, 2200, 7, 1, 587, 1), (1550, 2100, 2150, 7, 1, 485, 1), (2500, 4750, 7100, 2, 3, 15499, -1)], []), (2, 17, (0, 284, ([(10000, 52500), (5500, 5255516), (1975, 15779), (-5950, 1691397), (1500, 28399), (2150, 64912), (2200, 4057), (1850, 4806), (1950, 19224), (2500, 33642)], [(1500, 31724)], [147307, 140199, 145776, 151571], [(1500, 2150, 2200, 7, 1, 4057, 1), (1850, 1950, 2500, 1, 2, 2403, -1)], []), ([(10000, 52500), (5500, 1533616), (5375, 2325156), (2100, 11471), (-6025, 3489280), (1500, 14140), (2150, 32320), (2200, 2020), (1850, 1722), (1950, 6888), (2250, 12054), (2500, 82868), (5100, 331472), (6200, 580076)], [], [164147, 159517, 166412, 163627], [(1500, 2150, 2200, 7, 1, 2020, 1), (1850, 1950, 2250, 1, 2, 861, -1), (2500, 5100, 6200, 1, 3, 41434, -1)], [])), ([(10000, 52500), (2025, 59338), (2050, 29692), (5550, 1408259), (5575, 3656885), (-6075, 2679352), (1500, 11774), (2150, 26912), (2200, 1682)], [(1500, 26481)], [144616, 142407, 142986, 144669], [(1500, 2150, 2200, 7, 1, 1682, 1)], []))), (5, 155, (2, 17, (0, 284, ([(10000, 52500), (5500, 4613552), (-5950, 3766041), (1450, 2646), (2200, 7187), (2250, 378), (1650, 7973), (2150, 18224), (2500, 42840), (4750, 85680), (7100, 128520)], [(1125, 4145), (1250, 46098), (1375, 34616)], [163129, 168407, 162949, 156559], [(1450, 2200, 2250, 7, 1, 378, 1), (1650, 2150, 2200, 7, 1, 1139, 1), (2500, 4750, 7100, 2, 3, 10710, -1)], []), (1, 114, ([(10000, 52500), (5500, 4330917), (-6050, 4031871), (1500, 8106), (2250, 18528), (2300, 1158), (2600, 75224), (4900, 150448), (7400, 225672)], [(1125, 3825), (1250, 38706), (1375, 38348)], [162643, 167613, 163852, 154844], [(1500, 2250, 2300, 7, 1, 1158, 1), (2600, 4900, 7400, 2, 3, 18806, -1)], []), ([(10000, 52500), (5525, 3038337), (5550, 1030588), (-6075, 4154978), (1500, 5187), (2250, 11856), (2300, 7909), (1600, 3136), (2400, 448), (2500, 56722), (5100, 226888), (6200, 397054)], [(1125, 3898), (1250, 11696), (1375, 71333)], [161334, 166985, 162196, 152964], [(1500, 2250, 2300, 7, 1, 741, 1), (1600, 2300, 2400, 7, 1, 448, 1), (2500, 5100, 6200, 1, 3, 28361, -1)], []))), ([(10000, 52500), (5500, 3112742), (5525, 59148), (-6075, 3667352), (2025, 1300), (2150, 2600), (2200, 33068), (1950, 12761), (2250, 1823), (2800, 69094), (5350, 1105504), (6200, 483658)], [(1375, 52576), (1500, 16537)], [162417, 167446, 161616, 156649], [(2025, 2150, 2200, 2, 2, 325, -1), (1950, 2200, 2250, 7, 1, 1823, 1), (2800, 5350, 6200, 1, 3, 69094, 1)], [])), (2, 17, (0, 284, ([(10000, 52500), (5500, 5073074), (2125, 46724), (-5950, 2720070), (1450, 12934), (2200, 50872), (2250, 1202), (1500, 18080)], [], [148665, 140298, 147974, 153325], [(1450, 2200, 2250, 7, 1, 1202, 1), (1450, 1500, 2200, 1, 1, 2260, -1)], []), ([(10000, 52500), (5500, 5057781), (-6075, 2585116), (2100, 6848), (2150, 13696), (2200, 83648), (1500, 33600), (2250, 4800)], [(1500, 764)], [148042, 137819, 147546, 153512], [(1500, 2200, 2250, 7, 1, 4800, 1)], [(2100, 2150, 2200, 4, 2, 1712)])), ([(10000, 52500), (5525, 5082279), (-6075, 2560927), (2150, 30564), (2200, 18180), (2250, 39740), (2100, 14316), (1500, 16541), (2300, 2363)], [(1500, 21391), (1625, 14181)], [148149, 145990, 145277, 148986], [(1500, 2250, 2300, 7, 1, 2363, 1)], [(2150, 2200, 2250, 4, 2, 483), (2100, 2150, 2200, 4, 2, 3579)])))), (4, 211, (5, 155, ([(10000, 52500), (5500, 4115956), (2125, 119075), (5525, 1468471)], [(1500, 230940)], [162503, 182926, 158118, 144920], [], []), (2, 17, ([(10000, 52500), (5525, 4052231), (-6075, 4391576), (1750, 469), (2100, 1072), (2150, 13939), (2025, 6069), (2200, 867), (2500, 53412), (5100, 213648), (6200, 373884), (1650, 1848), (2250, 4224), (2300, 264)], [(1500, 39561), (1625, 24261)], [161893, 167146, 161916, 155090], [(1750, 2100, 2150, 7, 1, 67, 1), (2025, 2150, 2200, 7, 1, 867, 1), (2500, 5100, 6200, 1, 3, 26706, -1), (1650, 2250, 2300, 7, 1, 264, 1)], []), ([(10000, 52500), (5550, 1408259), (5575, 3656885), (-6075, 2679352), (1500, 2660), (2150, 9289), (2200, 508), (1550, 896), (1950, 1056), (2025, 7824), (2500, 6706), (2250, 224), (2300, 14), (1750, 8127), (2100, 34544), (2400, 27944)], [(1500, 95557)], [150309, 156936, 146622, 144636], [(1500, 2150, 2200, 7, 1, 380, 1), (1550, 2150, 2200, 7, 1, 128, 1), (1950, 2025, 2500, 1, 2, 479, -1), (1950, 2250, 2300, 7, 2, 14, 1), (1750, 2100, 2150, 7, 1, 1161, 1), (2025, 2100, 2400, 1, 2, 1996, -1)], []))), (5, 155, ([(10000, 52500), (5600, 4889459), (-6075, 3662325), (2150, 11252), (2200, 6676), (2250, 16428), (2100, 5276), (1500, 6881), (2300, 983)], [(1375, 25053), (1500, 96842)], [151809, 160953, 149414, 142429], [(1500, 2250, 2300, 7, 1, 983, 1)], [(2150, 2200, 2250, 4, 2, 175), (2100, 2150, 2200, 4, 2, 1319)]), ([(10000, 52500), (5550, 1175449), (5575, 3113942), (-6075, 4278463), (1500, 203), (2250, 2471), (2300, 60), (1650, 217), (1850, 10577), (2200, 24176), (2100, 86), (2150, 344), (2400, 602), (2600, 37330), (5100, 149320), (6200, 261310)], [(1500, 78134)], [156255, 161865, 155229, 149536], [(1500, 2250, 2300, 7, 1, 29, 1), (1650, 2250, 2300, 7, 1, 31, 1), (1850, 2200, 2250, 7, 1, 1511, 1), (2100, 2150, 2400, 1, 2, 43, -1), (2600, 5100, 6200, 1, 3, 18665, -1)], []))))), ([(10000, 52500), (2050, 37699), (2100, 11988), (5550, 4136515), (-6075, 3771469), (2675, 45448), (5100, 181792), (5900, 318136), (2800, 6453), (5350, 103248), (6200, 45171)], [(1125, 7208), (1250, 7091), (1375, 41737), (1500, 4164)], [156865, 161483, 155513, 151717], [(2675, 5100, 5900, 1, 3, 22724, -1), (2800, 5350, 6200, 1, 3, 6453, 1)], []))), ([(10000, 52500), (5525, 99249), (5550, 4895604), (-2725, 2352481), (-6075, 2987056), (1750, 1687), (2250, 7360), (2300, 420), (1950, 4410), (2025, 5173), (2400, 6076), (1650, 938), (2200, 10304), (2150, 1024)], [(1500, 15110), (1625, 63423)], [153467, 160040, 151108, 146833], [(1750, 2250, 2300, 7, 1, 241, 1), (1950, 2025, 2400, 1, 2, 434, -1), (1650, 2200, 2250, 7, 1, 134, 1), (1950, 2200, 2250, 7, 1, 506, 1), (2025, 2250, 2300, 7, 2, 179, 1), (2025, 2150, 2200, 7, 2, 64, 1)], []))), (0, 269, ([(10000, 52500), (5250, 5316198), (-5625, 1091996), (1875, 28347), (1750, 10654), (1950, 26624), (2025, 1664), (1850, 994)], [(2000, 41811), (2250, 25325)], [188912, 192448, 184161, 183199], [(1750, 1950, 2025, 7, 1, 1522, 1), (1850, 1950, 2025, 7, 1, 142, 1)], []), (1, 135, (4, 190, (2, 102, ([(10000, 52500), (1925, 24145), (5550, 4774925), (-6075, 2716969), (1850, 11644), (2025, 38938), (2100, 1290), (1950, 10456), (2800, 11673), (5350, 186768), (6200, 81711)], [(2250, 48944), (2500, 11718)], [153934, 158983, 150913, 146713], [(1850, 2025, 2100, 7, 2, 1290, 1), (1850, 1950, 2025, 1, 2, 1307, -1), (2800, 5350, 6200, 1, 3, 11673, 1)], []), ([(10000, 52500), (5500, 5140484), (2050, 81927), (2100, 16543), (-6075, 2215420)], [], [163515, 153885, 153554, 151591], [], [])), (4, 215, ([(10000, 52500), (5500, 5540711), (2050, 6207), (2100, 164944), (-6050, 260727)], [(2250, 35327), (2500, 14180)], [151906, 153216, 144742, 145476], [], []), ([(10000, 52500), (5575, 4966232), (-6075, 3247434), (2150, 15404), (2200, 61616), (2250, 15404)], [(2000, 11764), (2250, 23234)], [147536, 148646, 141304, 144054], [(2150, 2200, 2250, 4, 2, 3851, 1)], []))), ([(10000, 52500), (2250, 78532), (5375, 5461292), (-6075, 423863)], [(2000, 104188), (2250, 81939)], [176186, 195089, 168390, 163877], [], [])))), ([(10000, 52500), (2500, 7336), (2250, 38494), (5375, 5205557), (-6075, 1613870)], [(2000, 196943)], [180465, 201495, 170764, 168187], [], [])), (1, 162, (2, 68, (0, 311, (1, 135, (4, 190, (5, 190, ([(10000, 52500), (6000, 1071431), (6125, 4756801), (1925, 271938)], [(1375, 104074), (1500, 9468)], [85432, 94446, 85614, 63669], [], []), ([(10000, 52500), (-6500, 2066024), (-6375, 2452672), (5675, 4335857), (1850, 20807), (2100, 10056), (2400, 3847), (1950, 18544), (2250, 2946), (2500, 13578), (5500, 108624), (6800, 95046), (1750, 370), (2300, 11830)], [(1750, 42006)], [138830, 140805, 137516, 134156], [(1750, 1850, 2400, 1, 2, 185, -1), (1850, 1950, 2300, 1, 2, 845, -1)], [(1850, 2100, 2400, 7, 1, 1257), (1850, 1950, 2250, 6, 1, 1473), (2500, 5500, 6800, 1, 3, 13578)])), (2, 34, (0, 300, (1, 121, (4, 211, ([(10000, 52500), (2100, 11969), (2125, 47855), (5550, 2803568), (-6075, 4159521), (2750, 81387), (5500, 1302192), (6500, 569709)], [(1375, 26726), (1500, 24945)], [153564, 157754, 154264, 146084], [(2750, 5500, 6500, 1, 3, 81387, 1)], []), (5, 155, (2, 17, (0, 295, ([(10000, 52500), (-6125, 4609889), (5600, 4119278), (1500, 8134), (2200, 18592), (2250, 1162), (2750, 45202), (5350, 361616), (8150, 135606)], [(1125, 18915), (1375, 71061)], [153624, 159491, 154416, 144455], [(1500, 2200, 2250, 7, 1, 1162, 1), (2750, 5350, 8150, 2, 3, 22601, 1)], []), ([(10000, 52500), (5675, 4181808), (-6175, 1473828), (-6200, 3658755), (1500, 5782), (2250, 13216), (2300, 826), (2600, 61244), (4900, 122488), (7400, 183732)], [(1000, 13103), (1250, 442), (1375, 53320)], [145941, 150309, 146916, 137267], [(1500, 2250, 2300, 7, 1, 826, 1), (2600, 4900, 7400, 2, 3, 15311, -1)], [])), ([(10000, 52500), (5600, 3357279), (-6150, 1948311), (-6175, 2627599), (2150, 5988), (2200, 24380), (2250, 6640), (2100, 68), (1850, 5516), (2750, 54013), (5500, 864208), (6500, 378091)], [(1375, 24759), (1500, 35547)], [149850, 154482, 149285, 142939], [(1850, 2200, 2250, 7, 1, 788, 1), (2750, 5500, 6500, 1, 3, 54013, 1)], [(2150, 2200, 2250, 4, 2, 1463), (2100, 2150, 2200, 4, 2, 17)])), (2, 17, ([(10000, 52500), (-6250, 3566972), (5650, 3437007), (5675, 1414918), (2150, 8848), (2200, 17696), (2250, 76560), (1500, 29624), (2300, 4232)], [(1500, 1934)], [132353, 123252, 131888, 135300], [(1500, 2250, 2300, 7, 1, 4232, 1)], [(2150, 2200, 2250, 4, 2, 2212)]), ([(10000, 52500), (-6250, 3701249), (5675, 1508208), (5700, 3337347), (2150, 24248), (2200, 21016), (2250, 5928), (2100, 9160), (1500, 16835), (2300, 38480), (2400, 2405)], [(1500, 10818), (1625, 10653)], [130728, 127244, 128601, 130195], [(1500, 2300, 2400, 7, 1, 2405, 1)], [(2150, 2200, 2250, 4, 2, 1482), (2100, 2150, 2200, 4, 2, 2290)])))), (4, 211, ([(10000, 52500), (2125, 18606), (5600, 4050396), (-6150, 4413157), (1650, 1064), (2200, 2598), (2250, 152), (1750, 707), (2150, 9120), (2600, 53862), (5350, 215448), (6500, 377034), (1850, 455), (2100, 1616), (2300, 11312)], [(1500, 64234), (1625, 1178)], [149671, 155059, 149183, 141971], [(1650, 2200, 2250, 7, 1, 152, 1), (1750, 2150, 2200, 7, 1, 101, 1), (2600, 5350, 6500, 1, 3, 26931, -1), (1850, 2150, 2200, 7, 1, 65, 1), (2100, 2150, 2300, 1, 2, 808, -1)], []), ([(10000, 52500), (5625, 4165352), (-6200, 3137096), (-6225, 1499999), (2150, 4776), (2200, 7848), (2250, 18280), (2100, 568), (1750, 6405), (2300, 915), (2600, 39056), (5350, 156224), (6500, 273392)], [(1375, 43018), (1500, 27630)], [147044, 152215, 146124, 139727], [(1750, 2250, 2300, 7, 1, 915, 1), (2600, 5350, 6500, 1, 3, 19528, -1)], [(2150, 2200, 2250, 4, 2, 910), (2100, 2150, 2200, 4, 2, 142)]))), ([(10000, 52500), (5750, 3527559), (-6250, 2901333), (-6375, 2711626), (2750, 73652), (5500, 294608), (6500, 515564), (2025, 6489), (2200, 14832), (2250, 927)], [(1500, 28368), (1625, 18590)], [134866, 138823, 135239, 126168], [(2750, 5500, 6500, 1, 3, 36826, -1), (2025, 2200, 2250, 7, 1, 927, 1)], [])), (0, 300, (1, 121, (4, 211, ([(10000, 52500), (2100, 58605), (2125, 17718), (5600, 4382661), (-6175, 2033391), (-6200, 1338723), (1950, 762), (2025, 3048), (2300, 5334), (2500, 42504), (5100, 170016), (6200, 297528)], [(1000, 390), (1250, 1656), (1375, 41250), (2500, 10599)], [148292, 152679, 146890, 142309], [(1950, 2025, 2300, 1, 2, 381, -1), (2500, 5100, 6200, 1, 3, 21252, -1)], []), ([(10000, 52500), (5625, 3922998), (-6200, 488960), (-6225, 3709977), (2150, 18116), (2200, 29776), (2250, 13812), (2100, 2152), (2750, 33152), (5500, 530432), (6500, 232064)], [(1000, 14445), (1250, 2570), (1375, 41025)], [144761, 149057, 142535, 139383], [(2750, 5500, 6500, 1, 3, 33152, 1)], [(2150, 2200, 2250, 4, 2, 3453), (2100, 2150, 2200, 4, 2, 538)])), ([(10000, 52500), (-6250, 4323193), (2125, 15029), (5650, 1725417), (5675, 2522922), (2750, 18558), (5500, 296928), (6500, 129906), (1950, 10808), (2150, 24704), (2200, 1544)], [(1250, 1853), (1375, 16852), (1500, 60789)], [143325, 149539, 141481, 135508], [(2750, 5500, 6500, 1, 3, 18558, 1), (1950, 2150, 2200, 7, 1, 1544, 1)], [])), ([(10000, 52500), (-6250, 3687185), (5875, 3849449), (-6375, 2153125), (2125, 26850), (2750, 46616), (5500, 186464), (6500, 326312), (2100, 1016), (2150, 4064), (2200, 1016)], [(1250, 6246), (1375, 7054), (1500, 26066)], [124131, 127354, 123545, 115600], [(2750, 5500, 6500, 1, 3, 23308, -1), (2100, 2150, 2200, 4, 2, 254, 1)], [])))), ([(10000, 52500), (-6500, 4081167), (-2750, 2431604), (5700, 4641873), (1750, 1372), (2300, 3578), (2400, 3612), (1650, 161), (2250, 7367), (1850, 595), (2200, 4720), (2025, 488), (2100, 4885), (1950, 1470)], [(1625, 46684), (1750, 13811)], [135439, 140739, 133735, 127624], [(1750, 2300, 2400, 7, 1, 196, 1), (1650, 2250, 2300, 7, 1, 23, 1), (1850, 2200, 2250, 7, 1, 85, 1), (2025, 2100, 2400, 1, 2, 244, -1), (2100, 2250, 2300, 7, 2, 419, 1), (1950, 2200, 2250, 7, 1, 210, 1)], [])), ([(10000, 52500), (2250, 3624), (-6500, 1782517), (6125, 3797164), (-6625, 5168521), (2125, 17369), (2750, 32108), (5100, 64216), (7400, 96324)], [(1625, 14781), (1750, 20974)], [103786, 107154, 103592, 92948], [(2750, 5100, 7400, 2, 3, 8027, -1)], [])), (0, 311, (1, 135, (4, 190, (2, 102, ([(10000, 52500), (-6375, 3797785), (5650, 2963108), (5675, 1120042), (1850, 12052), (2100, 39571), (2150, 681), (1950, 16120), (2750, 27741), (5500, 443856), (6500, 194187), (2025, 7440)], [(2500, 46345)], [142807, 146818, 140170, 134076], [(1850, 2100, 2150, 7, 2, 681, 1), (1850, 1950, 2100, 1, 2, 2015, -1), (2750, 5500, 6500, 1, 3, 27741, 1), (1850, 2025, 2100, 7, 2, 465, 1)], []), ([(10000, 52500), (-6500, 4030811), (2050, 14925), (2100, 67155), (5700, 2310563), (5725, 2353034)], [], [138783, 131527, 131279, 126926], [], [])), (4, 215, ([(10000, 52500), (-6500, 2763340), (2100, 36899), (2125, 98158), (5700, 2478597), (5725, 2502906)], [(2500, 29270)], [130921, 130927, 125330, 123056], [], []), ([(10000, 52500), (5750, 1065623), (2250, 28485), (-6500, 4541280), (5725, 3462887), (2150, 15876), (2200, 31752), (2750, 733), (5500, 11728), (6500, 5131)], [(1750, 2784), (2000, 26659)], [131109, 132051, 126170, 125788], [(2750, 5500, 6500, 1, 3, 733, 1)], [(2150, 2200, 2250, 4, 2, 3969)]))), ([(10000, 52500), (5750, 3848695), (2250, 48980), (-6500, 4311336), (5725, 765768)], [(2000, 34479), (2250, 69507)], [134471, 145163, 130123, 122905], [], [])), ([(10000, 52500), (-6500, 1926886), (6125, 3762652), (-6625, 4908086), (2125, 26080), (2800, 22198), (5700, 88792), (6800, 155386), (2150, 632), (2200, 2528), (2250, 632)], [(2000, 21634), (2250, 664)], [102378, 103731, 100887, 90829], [(2800, 5700, 6800, 1, 3, 11099, -1), (2150, 2200, 2250, 4, 2, 158, 1)], []))), ([(10000, 52500), (5750, 4229142), (2500, 8713), (2250, 25193), (-6875, 4914243)], [(2000, 108283)], [131972, 144544, 126318, 119782], [], [])))))), (0, 166, ([(10000, 52500), (5000, 2872137), (4750, 2473587), (-1775, 6544922)], [(750, 7504)], [226286, 226651, 226792, 226651], [], []), (0, 249, (1, 108, ([(10000, 52500), (5250, 3945568), (5000, 1427203), (-5250, 774334), (-2250, 7617369)], [], [188814, 188814, 188814, 188124], [], []), ([(10000, 52500), (5250, 3999039), (5000, 1301123), (-5750, 994633), (-2250, 4713520), (1875, 14725)], [(1500, 35182), (1625, 14296)], [191192, 195522, 190332, 188621], [], [])), (1, 108, (0, 290, (1, 54, (0, 269, ([(10000, 52500), (-2250, 1579821), (5375, 4489899), (-5625, 3437317), (1200, 2064), (1300, 5504), (1375, 3440), (2100, 62962), (4500, 251848), (7800, 188886)], [(2500, 4)], [176519, 176520, 176522, 174445], [], [(1200, 1300, 1375, 3, 1, 320), (1200, 1300, 1375, 3, 0, 368), (2100, 4500, 7800, 2, 3, 31481)]), (1, 27, ([(10000, 52500), (5500, 1574015), (5375, 3599901), (-2575, 1714401), (-6050, 1653526), (-2550, 6897275)], [], [166581, 166581, 166581, 164584], [], []), (4, 190, (5, 190, ([(10000, 52500), (5750, 5711030), (1875, 147408), (-2200, 7474335)], [], [117404, 117404, 117404, 107509], [], []), ([(10000, 52500), (5500, 4262667), (2250, 16169), (1900, 27750), (2125, 4772), (-2700, 254718), (-6025, 829384), (-6050, 3180683), (2300, 23476), (4750, 46952), (8150, 160926), (2100, 30166), (4500, 241328)], [], [162939, 161419, 162939, 159837], [(2300, 4750, 8150, 2, 3, 5869, -1), (2100, 4500, 8150, 2, 3, 15083, 1)], [])), ([(10000, 52500), (5500, 1960404), (5375, 2425402), (1900, 5000), (2125, 4103), (-6075, 3872958), (2300, 100680), (4750, 127344), (8150, 191016), (1950, 16191), (2400, 2313)], [], [163783, 163783, 160507, 162445], [(2300, 4750, 8150, 2, 3, 15918, -1), (1950, 2300, 2400, 7, 2, 2313, 1)], [])))), (2, 54, (0, 269, (1, 81, ([(10000, 52500), (-5500, 92930), (5375, 4224803), (-5625, 3528599), (1875, 11089), (-2475, 1032636), (1600, 5190), (1650, 8304), (1750, 3146), (1200, 14), (1850, 2), (2300, 59888), (4900, 479104), (8150, 179664)], [], [177536, 177538, 178102, 174045], [(1200, 1750, 1850, 7, 1, 2, 1), (2300, 4900, 8150, 2, 3, 29944, 1)], [(1600, 1650, 1750, 5, 0, 1038)]), (4, 190, ([(10000, 52500), (5250, 1162709), (5375, 3299965), (-5625, 2675090), (1875, 18122), (1900, 39981), (2400, 50838), (4900, 406704), (7800, 152514)], [(1375, 46619)], [181643, 185314, 181843, 177312], [(2400, 4900, 7800, 2, 3, 25419, 1)], []), ([(10000, 52500), (5250, 794648), (2000, 24050), (5375, 3443364), (-5625, 3227893), (1975, 13876), (2400, 63890), (4900, 255560), (5900, 447230)], [(1250, 575), (1375, 40529)], [179601, 182740, 179053, 176531], [(2400, 4900, 5900, 1, 3, 31945, -1)], []))), (1, 81, (4, 190, (5, 190, ([(10000, 52500), (-2250, 6861034), (1875, 6051), (1900, 130143), (5650, 5663830)], [(1000, 4472), (1125, 294)], [128682, 128949, 128820, 121490], [], []), ([(10000, 52500), (1875, 41049), (5525, 4240729), (-6075, 4453553), (2300, 55228), (4750, 220912), (8150, 165684)], [(2000, 10277)], [159076, 157638, 159280, 157473], [], [(2300, 4750, 8150, 2, 3, 27614)])), (2, 27, ([(10000, 52500), (5550, 1920264), (5575, 2160808), (-6075, 4969391), (-2475, 1221473), (2250, 66636), (4750, 266544), (8150, 199908)], [(750, 3626)], [154117, 154251, 153515, 151752], [], [(2250, 4750, 8150, 2, 3, 33318)]), (0, 279, ([(10000, 52500), (5500, 521071), (5375, 3852707), (1900, 31531), (-5850, 3821458), (2200, 61822), (4750, 247288), (8150, 185466)], [(750, 8651), (1000, 3849)], [170125, 170862, 168206, 170267], [], [(2200, 4750, 8150, 2, 3, 30911)]), ([(10000, 52500), (5500, 3676695), (5375, 275319), (1925, 32211), (1950, 9831), (-6075, 4328429), (2250, 24418), (4750, 97672), (8150, 287154), (2675, 71300), (5350, 285200)], [(1000, 6503)], [157397, 157986, 155881, 155692], [], [(2250, 4750, 8150, 2, 3, 12209), (2675, 5350, 8150, 2, 3, 35650)])))), (4, 190, (5, 190, ([(10000, 52500), (-2250, 3660037), (1900, 137302), (5550, 5617480)], [(1250, 39316), (1375, 21152)], [144314, 148732, 144177, 136473], [], []), ([(10000, 52500), (1875, 40478), (5575, 4499206), (-6075, 4297586), (2300, 30168), (4750, 120672), (8150, 91207), (1850, 4921), (2100, 5624)], [(1750, 4502), (2000, 22085)], [152277, 152562, 152022, 149541], [], [(2300, 4750, 8150, 2, 3, 15084), (1850, 2100, 8150, 7, 1, 703)])), (5, 190, (1, 98, (2, 27, (0, 279, (2, 13, ([(10000, 52500), (5500, 4214426), (-5750, 4891828), (2050, 662), (2100, 604), (-2600, 499399), (1500, 630), (1950, 1440), (2025, 90), (2300, 87748), (4500, 175496), (7100, 263244)], [(1000, 425), (1125, 7920)], [166646, 167136, 168611, 162433], [(1500, 1950, 2025, 7, 1, 90, 1), (2300, 4500, 7100, 2, 3, 21937, -1)], []), (1, 89, ([(10000, 52500), (5500, 1070810), (5375, 2547202), (-5850, 4846223), (2150, 67967), (5100, 543736), (6500, 475769)], [(1000, 11839)], [168027, 168551, 166983, 167252], [], [(2150, 5100, 6500, 1, 3, 67967)]), (4, 211, ([(10000, 52500), (5375, 3988807), (-5625, 1534757), (2100, 72335), (2200, 168092), (4750, 672368), (8150, 504276)], [(1125, 15370)], [167493, 168668, 168482, 163481], [], [(2200, 4750, 8150, 2, 3, 84046)]), ([(10000, 52500), (5375, 3599699), (-5850, 5038147), (2250, 67033), (5350, 536264), (6800, 469231)], [(1125, 16069)], [167012, 167894, 165664, 166074], [], [(2250, 5350, 6800, 1, 3, 67033)])))), (2, 13, ([(10000, 52500), (-2750, 1750090), (2125, 1937), (5525, 3555086), (-5900, 4572967), (1200, 231), (1950, 784), (2025, 49), (1300, 112), (2500, 97830), (5100, 782640), (8150, 293490)], [(1125, 3037)], [162001, 162137, 164867, 155936], [(1200, 1950, 2025, 7, 1, 33, 1), (1300, 1950, 2025, 7, 1, 16, 1), (2500, 5100, 8150, 2, 3, 48915, 1)], []), (1, 89, (4, 211, ([(10000, 52500), (5625, 401653), (2125, 125573), (5650, 2757150), (2200, 311446), (4750, 1245784), (8150, 934338)], [], [149760, 149760, 154027, 136300], [], [(2200, 4750, 8150, 2, 3, 155723)]), ([(10000, 52500), (5575, 4007663), (-6075, 5383501), (2250, 67982), (4750, 271928), (8150, 203946)], [(1000, 6308)], [151827, 152200, 149946, 150250], [], [(2250, 4750, 8150, 2, 3, 33991)])), (4, 211, ([(10000, 52500), (2125, 120898), (5550, 714138), (5575, 2544004), (2200, 297038), (4750, 1188152), (8150, 891114)], [], [153319, 153319, 158735, 141272], [], [(2200, 4750, 8150, 2, 3, 148519)]), ([(10000, 52500), (5525, 2095365), (5550, 1399340), (-6075, 5572425), (2675, 12190), (5350, 507368), (8150, 36570), (2250, 57326), (6800, 401282)], [(1125, 13305)], [151715, 152411, 150505, 149378], [], [(2675, 5350, 8150, 2, 3, 6095), (2250, 5350, 6800, 1, 3, 57326)]))))), (2, 41, (0, 279, (1, 89, ([(10000, 52500), (5500, 1079349), (5375, 2534780), (-5850, 4852851), (2150, 68155), (5100, 545240), (6500, 477085)], [(1000, 2884)], [167982, 168408, 166869, 167197], [], [(2150, 5100, 6500, 1, 3, 68155)]), (4, 211, ([(10000, 52500), (5375, 4030435), (-5625, 1475934), (2100, 78253), (2200, 162992), (4750, 651968), (8150, 488976)], [(1250, 11015)], [168317, 169492, 169079, 164248], [], [(2200, 4750, 8150, 2, 3, 81496)]), ([(10000, 52500), (5500, 75436), (5375, 3697776), (-5850, 4590802), (2200, 61042), (5100, 488336), (6500, 427294)], [(1125, 15877)], [169388, 170412, 167311, 169113], [], [(2200, 5100, 6500, 1, 3, 61042)]))), (1, 89, (4, 211, ([(10000, 52500), (2125, 136263), (5650, 3245452), (2200, 298304), (4750, 1193216), (8150, 894912)], [], [151520, 151520, 155332, 137813], [], [(2200, 4750, 8150, 2, 3, 149152)]), ([(10000, 52500), (5575, 4016164), (-6075, 5355666), (2250, 67750), (4750, 271000), (8150, 203250)], [(1000, 2898)], [151778, 152215, 149883, 150028], [], [(2250, 4750, 8150, 2, 3, 33875)])), (4, 211, ([(10000, 52500), (5500, 3861722), (2125, 135597), (2200, 217804), (4750, 871216), (8150, 653412)], [(1375, 16332)], [155997, 157659, 158440, 147129], [], [(2200, 4750, 8150, 2, 3, 108902)]), ([(10000, 52500), (5550, 2448579), (5575, 1092284), (-6075, 5659809), (2250, 59913), (5350, 479304), (6800, 419391)], [(1125, 7511)], [149858, 150449, 148435, 147536], [], [(2250, 5350, 6800, 1, 3, 59913)])))), (0, 279, (1, 89, ([(10000, 52500), (5500, 3774681), (2000, 34241), (-5750, 4266434), (5375, 207881), (-5625, 321482), (1975, 212), (2300, 66016), (4900, 528128), (8150, 198048)], [], [168211, 168211, 168310, 164563], [(2300, 4900, 8150, 2, 3, 33008, 1)], []), (4, 211, ([(10000, 52500), (5250, 3212969), (2100, 117978), (2150, 146996), (5100, 1175968), (6500, 1028972)], [(1250, 7945)], [166891, 168780, 166301, 163030], [], [(2150, 5100, 6500, 1, 3, 146996)]), ([(10000, 52500), (5375, 3758609), (-5850, 4585108), (2200, 62126), (5100, 497008), (6500, 434882)], [(1125, 5002)], [169082, 169916, 166911, 169030], [], [(2200, 5100, 6500, 1, 3, 62126)]))), (1, 89, (4, 211, ([(10000, 52500), (2125, 141027), (5575, 3426353), (2200, 271462), (4750, 1085848), (8150, 814386)], [], [157359, 157359, 160003, 144910], [], [(2200, 4750, 8150, 2, 3, 135731)]), ([(10000, 52500), (2125, 22319), (5575, 4113443), (-6075, 4983778), (2300, 63850), (4900, 255400), (8150, 191550)], [(1000, 1440), (1125, 3641)], [150719, 151461, 148496, 149187], [], [(2300, 4900, 8150, 2, 3, 31925)])), (4, 211, ([(10000, 52500), (2125, 151866), (5525, 4204078), (2200, 176644), (4750, 706576), (8150, 529932)], [(1250, 8304)], [150174, 151893, 150528, 143065], [], [(2200, 4750, 8150, 2, 3, 88322)]), ([(10000, 52500), (5500, 3726584), (2125, 25846), (-5925, 3689269), (-5950, 924598), (2150, 3644), (2200, 7288), (2250, 3941), (5350, 2376), (6800, 2079), (2500, 80724), (5100, 645792), (8150, 242172)], [(1125, 3509)], [163229, 163452, 163053, 159419], [(2500, 5100, 8150, 2, 3, 40362, 1)], [(2150, 2200, 2250, 4, 2, 911), (2250, 5350, 6800, 1, 3, 297)])))))), (2, 27, (0, 279, (4, 211, ([(10000, 52500), (5250, 4020071), (5375, 237945), (2100, 86388), (2200, 49581), (5100, 629512), (6500, 347067), (2300, 29108), (6200, 203756), (1550, 14952), (2150, 2136)], [(1250, 105588)], [178816, 184900, 178427, 173053], [(1550, 2100, 2150, 7, 1, 2136, 1)], [(2200, 5100, 6500, 1, 3, 49581), (2300, 5100, 6200, 1, 3, 29108)]), ([(10000, 52500), (5375, 4247276), (2125, 29189), (-5850, 3308073), (2400, 17192), (5100, 137536), (6200, 120344), (1650, 2723), (2150, 6224), (2200, 389), (2500, 71072), (4750, 142144), (7100, 213216)], [(1125, 11280), (1250, 32342)], [173108, 175919, 172661, 170124], [(1650, 2150, 2200, 7, 1, 389, 1), (2500, 4750, 7100, 2, 3, 17768, -1)], [(2400, 5100, 6200, 1, 3, 17192)])), (4, 211, ([(10000, 52500), (5500, 1552111), (2125, 115736), (2200, 255888), (5100, 2047104), (6500, 1791216)], [(1375, 24056)], [151523, 153481, 157469, 138891], [], [(2200, 5100, 6500, 1, 3, 255888)]), (2, 13, ([(10000, 52500), (5500, 3765105), (-5950, 201499), (-5975, 4549905), (1500, 4823), (2150, 13808), (2200, 863), (1750, 1218), (2500, 74026), (5100, 592208), (8150, 222078)], [(1125, 14836), (1250, 27636)], [165826, 168193, 167885, 159693], [(1500, 2150, 2200, 7, 1, 689, 1), (1750, 2150, 2200, 7, 1, 174, 1), (2500, 5100, 8150, 2, 3, 37013, 1)], []), ([(10000, 52500), (5500, 778081), (-6000, 4237400), (5375, 2878312), (2100, 10260), (2150, 20520), (2200, 10260), (2675, 89102), (5350, 712816), (8150, 267306)], [(1125, 4948), (1250, 25329)], [166792, 168917, 167160, 162915], [(2675, 5350, 8150, 2, 3, 44551, 1)], [(2100, 2150, 2200, 4, 2, 2565)])))), (2, 41, (0, 279, (4, 211, ([(10000, 52500), (5250, 1455704), (5375, 2461481), (2125, 138877), (2400, 131378), (4900, 525512), (5900, 919646)], [(1250, 13824), (1375, 34287)], [176645, 180240, 176960, 171600], [(2400, 4900, 5900, 1, 3, 65689, -1)], []), ([(10000, 52500), (5250, 1472084), (5375, 1542044), (2125, 32983), (-5850, 4020698), (2025, 1124), (2150, 2248), (2200, 3372), (2500, 74395), (5350, 1190320), (6500, 520765)], [(1250, 22428)], [174377, 175945, 174391, 171341], [(2025, 2150, 2200, 2, 2, 281, -1), (2500, 5350, 6500, 1, 3, 74395, 1)], [])), (4, 211, ([(10000, 52500), (5500, 1507225), (2125, 124907), (2300, 253833), (5100, 2030664), (6200, 1776831)], [(750, 16263), (1375, 12857)], [164724, 166560, 167525, 157734], [], [(2300, 5100, 6200, 1, 3, 253833)]), ([(10000, 52500), (5375, 2505944), (2125, 21634), (-5925, 4502123), (-5950, 160615), (2150, 1992), (2200, 3984), (2250, 1992), (2500, 90194), (5350, 1443104), (6500, 631358)], [(1250, 7235)], [169418, 169931, 170469, 165172], [(2500, 5350, 6500, 1, 3, 90194, 1)], [(2150, 2200, 2250, 4, 2, 498)]))), (0, 279, (4, 211, ([(10000, 52500), (5250, 1896578), (5375, 2197911), (2100, 53730), (2125, 81687), (2400, 116574), (4900, 466296), (5900, 816018)], [(1250, 3461), (1375, 51262)], [177382, 181521, 177094, 172525], [(2400, 4900, 5900, 1, 3, 58287, -1)], []), ([(10000, 52500), (5375, 3254531), (2125, 34737), (-5850, 4196326), (2400, 24058), (4900, 96232), (5900, 168406), (2500, 51417), (5350, 822672), (6500, 359919)], [(1250, 17471)], [172977, 174208, 172868, 169749], [(2400, 4900, 5900, 1, 3, 12029, -1), (2500, 5350, 6500, 1, 3, 51417, 1)], [])), (4, 211, ([(10000, 52500), (5500, 4643431), (2125, 181938), (2500, 154028), (4750, 308056), (7100, 462084)], [(1250, 33608)], [153912, 156283, 154673, 146552], [(2500, 4750, 7100, 2, 3, 38507, -1)], []), ([(10000, 52500), (5375, 2722569), (-5975, 4490441), (2100, 8616), (2150, 17232), (2200, 8616), (2500, 81393), (5350, 1302288), (6500, 569751)], [(1250, 12101)], [169900, 170759, 170330, 165751], [(2500, 5350, 6500, 1, 3, 81393, 1)], [(2100, 2150, 2200, 4, 2, 2154)])))))), ([(10000, 52500), (5250, 3657041), (2250, 76951), (5375, 1815625), (1875, 110502), (-6050, 55079)], [], [169712, 160347, 164267, 178890], [], []))))), (0, 269, (1, 81, ([(10000, 52500), (5375, 4512858), (-5625, 3797880), (1875, 14268), (1650, 4020), (1750, 8560), (1950, 2412), (1375, 931), (1850, 133), (2250, 68720), (4500, 137440), (7100, 206160)], [(1000, 1970)], [177255, 177525, 177365, 174263], [(1375, 1750, 1850, 7, 0, 133, 1), (2250, 4500, 7100, 2, 3, 17180, -1)], [(1650, 1750, 1950, 5, 0, 804)]), (4, 190, (5, 190, ([(10000, 52500), (5250, 4782161), (5000, 17317), (1875, 73189), (2100, 44396), (5100, 355168), (6500, 310772), (1600, 5358), (1750, 14288), (1850, 8930)], [(1250, 19774), (1375, 54809)], [180352, 186520, 180009, 175501], [], [(2100, 5100, 6500, 1, 3, 44396), (1600, 1750, 1850, 3, 1, 1786)]), ([(10000, 52500), (5250, 3504489), (2250, 7890), (5375, 1664551), (-5625, 1911841), (1875, 92014)], [(2000, 7126)], [180835, 178846, 180388, 184054], [], [])), ([(10000, 52500), (5250, 1731017), (2000, 18199), (5375, 2727445), (-5625, 2778345), (1975, 32754), (2400, 50984), (4900, 203936), (5900, 356888)], [(1250, 13737), (1375, 25795)], [179729, 182977, 178462, 177894], [(2400, 4900, 5900, 1, 3, 25492, -1)], []))), (1, 81, (4, 190, (5, 190, ([(10000, 52500), (-2250, 5990852), (1875, 90772), (1900, 54538), (5650, 5663830)], [(750, 6748)], [128763, 129320, 128773, 121723], [], []), ([(10000, 52500), (2250, 14875), (1875, 72436), (5550, 4814930), (-6075, 3817920)], [], [151540, 149220, 151542, 152128], [], [])), ([(10000, 52500), (5500, 2335686), (2000, 24105), (-6000, 606281), (5375, 1656099), (2025, 30593), (-6025, 3360081), (2500, 64542), (5100, 516336), (8150, 193626)], [], [166447, 167021, 165138, 163203], [(2500, 5100, 8150, 2, 3, 32271, 1)], [])), (4, 190, (5, 190, ([(10000, 52500), (-2250, 1101793), (1875, 170850), (5600, 5644638)], [(1250, 54563), (1375, 17835)], [137894, 143669, 137266, 129483], [], []), ([(10000, 52500), (2250, 16652), (1875, 70601), (5525, 4809525), (-6075, 3741811)], [(2000, 2139)], [156031, 154320, 155670, 156499], [], [])), (5, 190, (2, 81, (0, 279, ([(10000, 52500), (5500, 1189582), (5375, 2095637), (2025, 46776), (-5850, 3402200), (2600, 75904), (4900, 303616), (5700, 531328), (2750, 30142), (5350, 482272), (6200, 210994)], [(1250, 15420)], [173770, 175379, 173423, 171048], [(2600, 4900, 5700, 1, 3, 37952, -1), (2750, 5350, 6200, 1, 3, 30142, 1)], []), ([(10000, 52500), (5500, 3174851), (2025, 17412), (2050, 27704), (-6025, 150410), (-6050, 3668587), (2600, 73376), (4900, 293504), (5700, 513632), (2750, 30600), (5350, 489600), (6200, 214200)], [(1125, 3085), (1250, 8711)], [167358, 168694, 167125, 164081], [(2600, 4900, 5700, 1, 3, 36688, -1), (2750, 5350, 6200, 1, 3, 30600, 1)], [])), ([(10000, 52500), (2050, 60220), (2100, 14140), (5550, 3794136), (5575, 156038), (-6075, 3619144), (2750, 38072), (5350, 609152), (6200, 266504)], [], [152864, 156360, 151479, 150646], [(2750, 5350, 6200, 1, 3, 38072, 1)], [])), ([(10000, 52500), (5250, 3130148), (2250, 57388), (5375, 2247037), (1875, 94209), (-6050, 565306)], [(1750, 874)], [172106, 169185, 168628, 178095], [], []))))))), (1, 54, (0, 311, ([(10000, 52500), (-6375, 5250150), (5650, 318706), (5675, 3623742), (-2450, 990527), (1300, 2088), (1375, 4176), (1450, 2088), (2200, 59838), (4750, 239352), (8150, 179514)], [(3000, 1)], [143085, 143084, 143084, 138140], [], [(1300, 1375, 1450, 4, 2, 291), (1300, 1375, 1450, 4, 1, 231), (2200, 4750, 8150, 2, 3, 29919)]), ([(10000, 52500), (-6500, 3464245), (6125, 4267834), (-2875, 3057870), (-6625, 2535814), (1875, 14216), (1900, 89)], [], [96106, 96106, 96106, 86707], [], [])), (2, 54, (0, 311, (1, 81, (4, 190, ([(10000, 52500), (2000, 14423), (-6250, 3605211), (-2875, 1422477), (2025, 26692), (5675, 4072456), (-6225, 494214), (2250, 53568), (4750, 428544), (8150, 160704)], [], [146315, 146315, 146827, 139735], [(2250, 4750, 8150, 2, 3, 26784, 1)], []), ([(10000, 52500), (-6250, 244442), (-6375, 4733260), (1925, 19280), (1950, 17770), (5600, 3711065), (2300, 18870), (4900, 75480), (8150, 283620), (2675, 75670), (5350, 302680)], [(750, 5644), (1125, 3737), (3000, 185)], [145591, 146158, 144365, 142450], [], [(2300, 4900, 8150, 2, 3, 9435), (2675, 5350, 8150, 2, 3, 37835)])), (4, 190, (5, 190, ([(10000, 52500), (6125, 5836636), (1900, 266736), (1925, 8907)], [(1250, 33432), (1375, 75899)], [83075, 91413, 84129, 60799], [], []), ([(10000, 52500), (-6500, 3159421), (-6375, 1640517), (1875, 25305), (5650, 4135050), (2400, 41234), (4900, 164936), (8150, 123702), (1850, 9541), (2025, 10904), (4750, 1363)], [(1750, 6681), (2000, 18072)], [142691, 143138, 142659, 138578], [], [(2400, 4900, 8150, 2, 3, 20617), (1850, 2025, 4750, 7, 1, 1363)])), (5, 190, (1, 98, (2, 27, (0, 300, (2, 13, ([(10000, 52500), (-2875, 1482659), (5650, 3414329), (-6100, 5061349), (1200, 112), (1950, 592), (2025, 37), (1300, 147), (2500, 97192), (5100, 777536), (8150, 291576)], [(750, 902)], [150728, 150739, 153456, 143489], [(1200, 1950, 2025, 7, 1, 16, 1), (1300, 1950, 2025, 7, 1, 21, 1), (2500, 5100, 8150, 2, 3, 48596, 1)], []), (1, 89, ([(10000, 52500), (-2500, 946395), (5600, 3573346), (-6175, 3798154), (-6200, 1720381), (2675, 49980), (5350, 449448), (8150, 149940), (2100, 31191), (7100, 218337)], [(1000, 1468), (1125, 2243)], [145380, 145606, 145384, 141464], [], [(2675, 5350, 8150, 2, 3, 24990), (2100, 5350, 7100, 1, 3, 31191)]), (4, 211, ([(10000, 52500), (5875, 5724609), (2125, 206052), (-2525, 5101170)], [(1000, 23756), (1125, 13693)], [101966, 104156, 100901, 92695], [], []), ([(10000, 52500), (-6250, 5974141), (5625, 1937240), (5650, 1527630), (2250, 54982), (5350, 439856), (6800, 384874)], [(1125, 13301)], [143015, 143710, 141777, 139870], [], [(2250, 5350, 6800, 1, 3, 54982)])))), ([(10000, 52500), (-6250, 3501240), (-6375, 2853431), (2125, 726), (5725, 3501119), (2400, 70186), (4900, 142096), (8150, 325794), (2675, 38412), (5350, 153648)], [], [138847, 138847, 140636, 131531], [(2400, 4900, 8150, 2, 3, 17331, -1)], [(2400, 4900, 8150, 2, 3, 431), (2675, 5350, 8150, 2, 3, 19206)])), (2, 41, (0, 300, (1, 89, (4, 211, ([(10000, 52500), (6000, 4515571), (-2500, 4149881), (5875, 1254322), (2100, 243996)], [(1000, 33191)], [89115, 90916, 87151, 79454], [], []), ([(10000, 52500), (-6250, 5856882), (2125, 541), (5650, 1185667), (5675, 2620793), (2300, 70472), (4900, 281888), (8150, 211416)], [(1000, 1302), (1125, 2335)], [143575, 143974, 142202, 140564], [], [(2300, 4900, 8150, 2, 3, 35236)])), (4, 211, ([(10000, 52500), (5875, 5724609), (2100, 100444), (2125, 128622), (-2525, 3524837)], [(1125, 38634), (1250, 13595)], [102338, 105582, 100413, 93282], [], []), ([(10000, 52500), (5625, 13704), (2125, 5920), (5650, 3521997), (-6075, 3956157), (-6100, 1328246), (2150, 6496), (2200, 12992), (2250, 6496), (2500, 84262), (5100, 674096), (8150, 252786)], [(1125, 1737)], [150534, 150646, 151023, 144944], [(2500, 5100, 8150, 2, 3, 42131, 1)], [(2150, 2200, 2250, 4, 2, 1624)]))), ([(10000, 52500), (5750, 3258969), (-6375, 5670355), (2050, 10479), (2100, 12438), (2675, 15688), (5350, 62752), (8150, 283482), (2500, 78806), (5100, 630448)], [], [139833, 139833, 140884, 132405], [(2500, 5100, 8150, 2, 3, 39403, 1)], [(2675, 5350, 8150, 2, 3, 7844)])), (0, 300, (1, 89, ([(10000, 52500), (5625, 3528846), (2050, 13382), (2100, 20063), (-6075, 4671215), (-6100, 399399), (2675, 38), (5350, 152), (8150, 264252), (2500, 88046), (5100, 704368)], [], [152787, 152788, 153115, 146565], [(2500, 5100, 8150, 2, 3, 44023, 1)], [(2675, 5350, 8150, 2, 3, 19)]), (4, 211, ([(10000, 52500), (5875, 5724609), (2100, 263368), (-2525, 1331931)], [(1125, 44646), (1250, 25389)], [102386, 106745, 99176, 94106], [], []), ([(10000, 52500), (5500, 3230513), (-6075, 2936073), (-6100, 2011846), (2150, 9764), (2200, 19528), (2250, 9764), (2675, 111924), (5350, 895392), (8150, 335772)], [], [158529, 158530, 158880, 153067], [(2675, 5350, 8150, 2, 3, 55962, 1)], [(2150, 2200, 2250, 4, 2, 2441)]))), ([(10000, 52500), (2250, 3450), (-6250, 4262996), (5625, 3097201), (-6375, 1160195), (2125, 28197), (2675, 109204), (5350, 873632), (8150, 327612)], [], [148237, 148237, 149144, 140696], [(2675, 5350, 8150, 2, 3, 54602, 1)], [])))), (2, 27, (0, 300, (4, 211, ([(10000, 52500), (5875, 5730345), (2125, 180738), (-2575, 5806962)], [(1125, 3965), (1250, 37498)], [102433, 105348, 102536, 91501], [], []), ([(10000, 52500), (5575, 2991830), (-6075, 5717008), (2150, 3960), (2200, 7920), (2250, 3960), (2675, 121114), (5350, 968912), (8150, 363342)], [(1250, 7207)], [155122, 155641, 157715, 148328], [(2675, 5350, 8150, 2, 3, 60557, 1)], [(2150, 2200, 2250, 4, 2, 990)])), ([(10000, 52500), (2250, 4452), (-6250, 6210186), (5725, 2851696), (2500, 427), (5700, 3416), (7100, 2989), (1550, 1169), (2100, 2672), (2150, 167), (2675, 118242), (5350, 945936), (8150, 354726)], [(750, 1604), (1250, 5175)], [143632, 143986, 146487, 135014], [(1550, 2100, 2150, 7, 1, 167, 1), (2675, 5350, 8150, 2, 3, 59121, 1)], [(2500, 5700, 7100, 1, 3, 427)])), (2, 41, (0, 300, (4, 211, ([(10000, 52500), (5875, 5727920), (2100, 13287), (2125, 222403), (-2550, 2476348)], [(1250, 42441), (1375, 36222)], [103299, 108695, 101098, 93175], [], []), ([(10000, 52500), (5525, 2893937), (-6075, 5162178), (2150, 7976), (2200, 15952), (2250, 7976), (2800, 137166), (5350, 1097328), (7800, 411498)], [], [157988, 157988, 159421, 152359], [(2800, 5350, 7800, 2, 3, 68583, 1)], [(2150, 2200, 2250, 4, 2, 1994)])), ([(10000, 52500), (5750, 3688563), (-6250, 3776390), (-6375, 2296498), (2050, 13767), (2100, 988), (2500, 8094), (5700, 64752), (7100, 56658), (2600, 83632), (5100, 167264), (7800, 250896)], [], [133890, 133890, 134774, 126838], [(2600, 5100, 7800, 2, 3, 20908, -1)], [(2500, 5700, 7100, 1, 3, 8094)])), (0, 300, (4, 211, ([(10000, 52500), (5875, 5730345), (2100, 201470), (2125, 68054)], [(1250, 39162), (1375, 68859)], [104014, 111572, 100687, 93843], [], []), ([(10000, 52500), (5550, 3010014), (-6075, 5195662), (2150, 10552), (2200, 14228), (2250, 5968), (2100, 2292), (2800, 127456), (5350, 1019648), (7800, 382368)], [], [156455, 156455, 157462, 150815], [(2800, 5350, 7800, 2, 3, 63728, 1)], [(2150, 2200, 2250, 4, 2, 1492), (2100, 2150, 2200, 4, 2, 573)])), ([(10000, 52500), (5750, 3698957), (-6250, 3671496), (-6375, 2370741), (2050, 15630), (2100, 315), (2500, 8834), (5700, 70672), (7100, 61838), (2600, 80964), (5100, 161928), (7800, 242892)], [], [133723, 133723, 134459, 126661], [(2600, 5100, 7800, 2, 3, 20241, -1)], [(2500, 5700, 7100, 1, 3, 8834)]))))), ([(10000, 52500), (2500, 20955), (2250, 40478), (-6500, 3558023), (1875, 72363), (5650, 4740590)], [], [134084, 128508, 131021, 135623], [], [])))), ([(10000, 52500), (6000, 3494841), (2250, 2931), (-6500, 2398581), (-6625, 4541831), (2125, 10880), (2675, 77636), (5100, 155272), (7800, 232908)], [], [114086, 114086, 114735, 104203], [(2675, 5100, 7800, 2, 3, 19409, -1)], [])), (0, 311, (1, 81, (4, 190, (5, 190, ([(10000, 52500), (6250, 5884880), (-2250, 3484594), (1900, 292632)], [(750, 12225)], [63067, 64073, 63083, 44636], [], []), ([(10000, 52500), (2250, 17226), (-6500, 4829930), (1875, 59506), (5675, 29479), (5700, 4414086)], [], [134222, 132300, 134224, 132547], [], [])), ([(10000, 52500), (-6375, 5172394), (1925, 34735), (5650, 2598454), (5675, 1176266), (2600, 27978), (5100, 111912), (7800, 83934), (2250, 27586), (5350, 220688), (6800, 193102)], [(1125, 6664)], [140754, 141799, 139395, 137075], [], [(2600, 5100, 7800, 2, 3, 13989), (2250, 5350, 6800, 1, 3, 27586)])), (4, 190, (5, 190, ([(10000, 52500), (6000, 3036872), (6125, 2775386), (1925, 276481)], [(1250, 49471), (1375, 33212)], [87553, 94380, 87368, 69049], [], []), ([(10000, 52500), (2250, 21627), (-6500, 4727181), (1875, 57943), (5675, 4447825)], [(2000, 970)], [138441, 136973, 138128, 136713], [], [])), (5, 190, (2, 81, (0, 300, ([(10000, 52500), (-6125, 2589340), (2050, 14269), (2100, 31841), (5600, 2937535), (-6100, 2170000), (2675, 23756), (5100, 95024), (5900, 166292), (2750, 58687), (5500, 938992), (6500, 410809)], [(1250, 16054)], [150818, 152161, 150641, 145624], [(2675, 5100, 5900, 1, 3, 11878, -1), (2750, 5500, 6500, 1, 3, 58687, 1)], []), ([(10000, 52500), (5750, 2187674), (2250, 2049), (-6250, 6235135), (2125, 23861), (2750, 88244), (5700, 1411904), (6800, 617708)], [], [133972, 133973, 134533, 125201], [(2750, 5700, 6800, 1, 3, 88244, 1)], [])), ([(10000, 52500), (5625, 3499158), (-6375, 4526896), (2050, 22264), (2100, 39951), (2750, 44428), (5500, 710848), (6500, 310996)], [], [143250, 145870, 142352, 139026], [(2750, 5500, 6500, 1, 3, 44428, 1)], [])), ([(10000, 52500), (2500, 25783), (2250, 36060), (-6500, 3459267), (1875, 65359), (5650, 4369122), (5675, 398428)], [(1750, 650)], [134761, 132618, 132449, 134870], [], [])))), ([(10000, 52500), (2250, 3332), (-6500, 3220836), (6125, 3689032), (-6625, 3872110), (2125, 11475), (2675, 47244), (5100, 94488), (7800, 141732), (1750, 2359), (2025, 5392), (2100, 337)], [(1000, 7799)], [103641, 104389, 103797, 93523], [(2675, 5100, 7800, 2, 3, 11811, -1), (1750, 2025, 2100, 7, 0, 337, 1)], []))))), (0, 290, (1, 162, (2, 68, (0, 269, ([(10000, 52500), (5250, 2703178), (5375, 2116673), (-5625, 2472033), (1925, 21369), (1950, 6038), (-2450, 899741), (1550, 1029), (1850, 2352), (2100, 313), (2400, 23894), (4900, 95576), (5900, 167258), (1650, 1162)], [(1375, 767), (1500, 76078)], [184276, 190564, 183208, 180075], [(1550, 1850, 2100, 7, 1, 147, 1), (2400, 4900, 5900, 1, 3, 11947, -1), (1650, 1950, 2100, 7, 1, 166, 1)], []), (1, 135, (4, 190, (5, 190, ([(10000, 52500), (5500, 5594439), (-2250, 3563654), (1900, 124805)], [(1250, 5354), (1375, 62426)], [151531, 156796, 151219, 143587], [], []), ([(10000, 52500), (2250, 17773), (1875, 53462), (5575, 1239822), (5600, 3535671), (-6075, 4116543)], [(1750, 35114)], [149536, 150472, 148257, 147005], [], [])), (2, 34, (0, 279, (1, 121, (4, 211, (5, 155, (2, 17, ([(10000, 52500), (5500, 1941637), (5375, 3610492), (1450, 31311), (2150, 71568), (2200, 4473)], [(1000, 66374), (1125, 31405), (1250, 131273)], [171195, 183046, 172404, 157180], [(1450, 2150, 2200, 7, 1, 4473, 1)], []), ([(10000, 52500), (5375, 5039169), (2100, 41045), (2125, 56793), (2200, 32372), (5100, 258976), (6500, 226604), (1550, 15687), (2150, 2241)], [(1250, 31737), (1375, 114582)], [168451, 177946, 166983, 159705], [(1550, 2100, 2150, 7, 1, 2241, 1)], [(2200, 5100, 6500, 1, 3, 32372)])), ([(10000, 52500), (2000, 18309), (5375, 5234437), (2025, 34863), (-5850, 1629576), (1850, 754), (1950, 3016), (2400, 5278), (1500, 14707), (2100, 33616), (2150, 2101)], [(1500, 66069)], [168418, 169332, 166391, 168592], [(1850, 1950, 2400, 1, 2, 377, -1), (1500, 2100, 2150, 7, 1, 2101, 1)], [])), ([(10000, 52500), (5375, 4387430), (2125, 23476), (-5850, 3078386), (1650, 5026), (2150, 11488), (2200, 718), (2400, 48790), (4900, 195160), (5900, 341530)], [(1250, 23902), (1375, 51413)], [176926, 182189, 175874, 172643], [(1650, 2150, 2200, 7, 1, 718, 1), (2400, 4900, 5900, 1, 3, 24395, -1)], [])), ([(10000, 52500), (2000, 53), (5375, 4430340), (2025, 9108), (-5850, 3188949), (1600, 1722), (2200, 12574), (2250, 246), (1750, 3871), (2100, 8848), (2150, 553), (1950, 1234), (2500, 44074), (5100, 176296), (6200, 308518)], [(1375, 13095), (1500, 71842)], [175742, 182403, 174648, 170061], [(1600, 2200, 2250, 7, 1, 246, 1), (1750, 2100, 2150, 7, 1, 553, 1), (1950, 2025, 2200, 1, 2, 617, -1), (2500, 5100, 6200, 1, 3, 22037, -1)], [])), (1, 121, (4, 211, (5, 155, ([(10000, 52500), (5500, 5209646), (2125, 131432), (1450, 4109), (2150, 9877), (2200, 587), (1550, 3395), (2100, 7760), (2500, 61996), (4750, 123992), (7100, 185988)], [(1375, 122189)], [155617, 164183, 154793, 145491], [(1450, 2150, 2200, 7, 1, 587, 1), (1550, 2100, 2150, 7, 1, 485, 1), (2500, 4750, 7100, 2, 3, 15499, -1)], []), (2, 17, (0, 284, ([(10000, 52500), (5500, 5255516), (1975, 15779), (-5950, 1691397), (1500, 28399), (2150, 64912), (2200, 4057), (1850, 4806), (1950, 19224), (2500, 33642)], [(1500, 31724)], [147307, 140199, 145776, 151571], [(1500, 2150, 2200, 7, 1, 4057, 1), (1850, 1950, 2500, 1, 2, 2403, -1)], []), ([(10000, 52500), (5500, 1533616), (5375, 2325156), (2100, 11471), (-6025, 3489280), (1500, 14140), (2150, 32320), (2200, 2020), (1850, 1722), (1950, 6888), (2250, 12054), (2500, 82868), (5100, 331472), (6200, 580076)], [], [164147, 159517, 166412, 163627], [(1500, 2150, 2200, 7, 1, 2020, 1), (1850, 1950, 2250, 1, 2, 861, -1), (2500, 5100, 6200, 1, 3, 41434, -1)], [])), ([(10000, 52500), (5500, 4203806), (2050, 2522), (2100, 49136), (-6050, 3656110), (1500, 1526), (2150, 328), (2500, 53398), (5100, 213592), (6200, 373786), (1650, 770)], [(1500, 60554)], [161516, 166033, 161201, 155706], [(1500, 2100, 2150, 7, 1, 218, 1), (2500, 5100, 6200, 1, 3, 26699, -1), (1650, 2100, 2150, 7, 1, 110, 1)], []))), (5, 155, (2, 17, (0, 284, ([(10000, 52500), (5500, 4613552), (-5950, 3766041), (1450, 2646), (2200, 7187), (2250, 378), (1650, 7973), (2150, 18224), (2500, 42840), (4750, 85680), (7100, 128520)], [(1125, 4145), (1250, 46098), (1375, 34616)], [163129, 168407, 162949, 156559], [(1450, 2200, 2250, 7, 1, 378, 1), (1650, 2150, 2200, 7, 1, 1139, 1), (2500, 4750, 7100, 2, 3, 10710, -1)], []), (1, 114, ([(10000, 52500), (5500, 4330917), (-6050, 4031871), (1500, 8106), (2250, 18528), (2300, 1158), (2600, 75224), (4900, 150448), (7400, 225672)], [(1125, 3825), (1250, 38706), (1375, 38348)], [162643, 167613, 163852, 154844], [(1500, 2250, 2300, 7, 1, 1158, 1), (2600, 4900, 7400, 2, 3, 18806, -1)], []), ([(10000, 52500), (5525, 3038337), (5550, 1030588), (-6075, 4154978), (1500, 5187), (2250, 11856), (2300, 7909), (1600, 3136), (2400, 448), (2500, 56722), (5100, 226888), (6200, 397054)], [(1125, 3898), (1250, 11696), (1375, 71333)], [161334, 166985, 162196, 152964], [(1500, 2250, 2300, 7, 1, 741, 1), (1600, 2300, 2400, 7, 1, 448, 1), (2500, 5100, 6200, 1, 3, 28361, -1)], []))), ([(10000, 52500), (5500, 2489441), (5525, 1245825), (-6075, 3747590), (2150, 14836), (2200, 16120), (2250, 4444), (2025, 1328), (1650, 1624), (2675, 90398), (5100, 361592), (5900, 632786)], [(1375, 38552), (1500, 21841)], [163390, 168088, 162841, 158088], [(2025, 2150, 2200, 2, 2, 664, 1), (1650, 2200, 2250, 7, 1, 232, 1), (2675, 5100, 5900, 1, 3, 45199, -1)], [(2150, 2200, 2250, 4, 2, 1053)])), (2, 17, (0, 284, ([(10000, 52500), (5500, 5073074), (2125, 46724), (-5950, 2720070), (1450, 12934), (2200, 50872), (2250, 1202), (1500, 18080)], [], [148665, 140298, 147974, 153325], [(1450, 2200, 2250, 7, 1, 1202, 1), (1450, 1500, 2200, 1, 1, 2260, -1)], []), ([(10000, 52500), (5500, 5057781), (-6075, 2585116), (2100, 6848), (2150, 13696), (2200, 83648), (1500, 33600), (2250, 4800)], [(1500, 764)], [148042, 137819, 147546, 153512], [(1500, 2200, 2250, 7, 1, 4800, 1)], [(2100, 2150, 2200, 4, 2, 1712)])), ([(10000, 52500), (2125, 29257), (5575, 5022765), (-6075, 2924740), (1450, 9632), (2200, 22016), (2250, 52976), (1550, 22575), (2300, 3225)], [], [140676, 131815, 139736, 144019], [(1450, 2200, 2250, 7, 1, 1376, 1), (1550, 2250, 2300, 7, 1, 3225, 1)], [])))), (4, 211, (5, 155, ([(10000, 52500), (5500, 4115956), (2125, 119075), (5525, 1468471)], [(1500, 230940)], [162503, 182926, 158118, 144920], [], []), (2, 17, ([(10000, 52500), (5525, 4052231), (-6075, 4391576), (1750, 469), (2100, 1072), (2150, 13939), (2025, 6069), (2200, 867), (2500, 53412), (5100, 213648), (6200, 373884), (1650, 1848), (2250, 4224), (2300, 264)], [(1500, 39561), (1625, 24261)], [161893, 167146, 161916, 155090], [(1750, 2100, 2150, 7, 1, 67, 1), (2025, 2150, 2200, 7, 1, 867, 1), (2500, 5100, 6200, 1, 3, 26706, -1), (1650, 2250, 2300, 7, 1, 264, 1)], []), ([(10000, 52500), (5500, 3949308), (2125, 31899), (-6050, 3506065), (1650, 462), (2100, 5568), (2150, 2508), (1850, 378), (1600, 959), (2200, 137), (2025, 128), (2300, 896), (1750, 1372), (2675, 76530), (5100, 306120), (5900, 535710)], [(1500, 54122), (1625, 21153)], [165345, 171443, 164857, 158986], [(1650, 2100, 2150, 7, 1, 66, 1), (1850, 2100, 2150, 7, 1, 54, 1), (1600, 2150, 2200, 7, 1, 137, 1), (2025, 2100, 2300, 1, 2, 64, -1), (1750, 2100, 2150, 7, 1, 196, 1), (2675, 5100, 5900, 1, 3, 38265, -1)], []))), (5, 155, ([(10000, 52500), (5600, 4889459), (-6075, 3662325), (2150, 11252), (2200, 6676), (2250, 16428), (2100, 5276), (1500, 6881), (2300, 983)], [(1375, 25053), (1500, 96842)], [151809, 160953, 149414, 142429], [(1500, 2250, 2300, 7, 1, 983, 1)], [(2150, 2200, 2250, 4, 2, 175), (2100, 2150, 2200, 4, 2, 1319)]), ([(10000, 52500), (5550, 1175449), (5575, 3113942), (-6075, 4278463), (1500, 203), (2250, 2471), (2300, 60), (1650, 217), (1850, 10577), (2200, 24176), (2100, 86), (2150, 344), (2400, 602), (2600, 37330), (5100, 149320), (6200, 261310)], [(1500, 78134)], [156255, 161865, 155229, 149536], [(1500, 2250, 2300, 7, 1, 29, 1), (1650, 2250, 2300, 7, 1, 31, 1), (1850, 2200, 2250, 7, 1, 1511, 1), (2100, 2150, 2400, 1, 2, 43, -1), (2600, 5100, 6200, 1, 3, 18665, -1)], []))))), (0, 279, (1, 121, (4, 211, ([(10000, 52500), (5375, 4416204), (2050, 33416), (2100, 69230), (-5850, 1130703), (2600, 74292), (4900, 297168), (5700, 520044)], [(1375, 33960), (1500, 44980)], [175374, 181684, 173685, 171438], [(2600, 4900, 5700, 1, 3, 37146, -1)], []), ([(10000, 52500), (5375, 4457677), (2125, 57794), (-5850, 2676743), (1375, 28), (2150, 496), (2200, 31), (2600, 48756), (4900, 195024), (5700, 341292), (1500, 189)], [(1375, 43363), (1500, 23196)], [175293, 180451, 172669, 173397], [(1375, 2150, 2200, 7, 1, 4, 1), (2600, 4900, 5700, 1, 3, 24378, -1), (1500, 2150, 2200, 7, 1, 27, 1)], [])), ([(10000, 52500), (5375, 5001515), (2025, 25970), (2050, 22277), (-5850, 2298595), (1750, 728), (2100, 7672), (2600, 9760), (4900, 39040), (5700, 68320), (1500, 245), (2150, 473), (1550, 1400), (1650, 1666)], [(1375, 15547), (1500, 92053)], [174770, 183205, 171945, 170218], [(1750, 2025, 2100, 7, 1, 104, 1), (2600, 4900, 5700, 1, 3, 4880, -1), (1500, 2100, 2150, 7, 1, 35, 1), (1550, 2100, 2150, 7, 1, 200, 1), (1650, 2100, 2150, 7, 1, 238, 1)], [])), (1, 121, (4, 211, ([(10000, 52500), (5500, 4352267), (2050, 15258), (2100, 82133), (-6050, 2155563), (2600, 49364), (4900, 197456), (5700, 345548), (2675, 15470), (5100, 61880), (5900, 108290)], [(1375, 45427), (1500, 21436)], [162020, 167281, 160464, 157515], [(2600, 4900, 5700, 1, 3, 24682, -1), (2675, 5100, 5900, 1, 3, 7735, -1)], []), ([(10000, 52500), (5575, 2253576), (5600, 1888105), (-6075, 4116631), (2150, 23900), (2200, 12884), (2250, 613), (2100, 11644), (1500, 7), (2675, 52992), (5100, 211968), (5900, 370944)], [(1375, 15126), (1500, 36936)], [153290, 157491, 151527, 149131], [(1500, 2200, 2250, 7, 1, 1, 1), (2675, 5100, 5900, 1, 3, 26496, -1)], [(2150, 2200, 2250, 4, 2, 153), (2100, 2150, 2200, 4, 2, 2911)])), ([(10000, 52500), (5625, 4630725), (2100, 34505), (2125, 12374), (-6075, 4054308), (1500, 175), (2150, 806), (2200, 28), (1550, 21), (1750, 1106), (2675, 15186), (5100, 60744), (5900, 106302), (1650, 1400)], [(1375, 10105), (1500, 28297), (1625, 48761)], [148671, 155901, 146643, 141927], [(1500, 2150, 2200, 7, 1, 25, 1), (1550, 2150, 2200, 7, 1, 3, 1), (1750, 2100, 2150, 7, 1, 158, 1), (2675, 5100, 5900, 1, 3, 7593, -1), (1650, 2100, 2150, 7, 1, 200, 1)], []))))), ([(10000, 52500), (5525, 99249), (5550, 4895604), (-2725, 2352481), (-6075, 2987056), (1750, 1687), (2250, 7360), (2300, 420), (1950, 4410), (2025, 5173), (2400, 6076), (1650, 938), (2200, 10304), (2150, 1024)], [(1500, 15110), (1625, 63423)], [153467, 160040, 151108, 146833], [(1750, 2250, 2300, 7, 1, 241, 1), (1950, 2025, 2400, 1, 2, 434, -1), (1650, 2200, 2250, 7, 1, 134, 1), (1950, 2200, 2250, 7, 1, 506, 1), (2025, 2250, 2300, 7, 2, 179, 1), (2025, 2150, 2200, 7, 2, 64, 1)], []))), (0, 269, ([(10000, 52500), (5250, 3968951), (5375, 1044666), (-5625, 1744538), (1925, 23785), (1950, 26347), (1375, 315), (2100, 581), (1500, 594), (1850, 4608), (2400, 17150), (4900, 68600), (5900, 120050), (1600, 280), (1550, 894)], [(1375, 32642), (1500, 59635)], [184912, 192497, 183138, 181372], [(1375, 1950, 2100, 7, 1, 45, 1), (1500, 1850, 2100, 6, 1, 99, 1), (2400, 4900, 5900, 1, 3, 8575, -1), (1600, 1850, 2100, 7, 1, 40, 1), (1550, 1850, 2100, 6, 1, 149, 1)], []), (1, 135, (4, 190, ([(10000, 52500), (5500, 3893901), (1925, 35476), (-6075, 3246301), (2675, 8406), (5100, 33624), (5900, 58842), (2800, 37884), (5350, 606144), (6200, 265188), (1850, 2352), (1950, 9408), (2150, 10780), (2025, 5684), (2600, 832), (4900, 3328), (5700, 5824)], [(1500, 60724)], [162070, 167743, 160990, 156094], [(2675, 5100, 5900, 1, 3, 4203, -1), (2800, 5350, 6200, 1, 3, 37884, 1), (1850, 1950, 2150, 1, 2, 770, -1), (1850, 1950, 2025, 1, 2, 406, -1), (2600, 4900, 5700, 1, 3, 416, -1)], []), (2, 101, (0, 279, (1, 114, ([(10000, 52500), (5375, 4833329), (2025, 81729), (-5850, 2160995), (2600, 25852), (4900, 103408), (5700, 180964)], [(1250, 38641), (1375, 21888)], [170874, 175674, 168319, 170292], [(2600, 4900, 5700, 1, 3, 12926, -1)], []), ([(10000, 52500), (5375, 5174111), (2025, 78610), (-5850, 2034776)], [(1375, 35076), (1500, 52897)], [170256, 177760, 167152, 168239], [], [])), (1, 121, (1, 114, (4, 216, ([(10000, 52500), (5500, 5086110), (2100, 115509), (2125, 44084), (-6050, 827562), (2675, 3836), (5100, 15344), (5900, 26852), (2600, 22848), (4900, 91392), (5700, 159936)], [(1375, 24301)], [152782, 158580, 149683, 150723], [(2675, 5100, 5900, 1, 3, 1918, -1), (2600, 4900, 5700, 1, 3, 11424, -1)], []), ([(10000, 52500), (5600, 4915436), (-6075, 3539015), (2150, 24044), (2200, 48088), (2250, 24044)], [], [141805, 145623, 137469, 141912], [], [(2150, 2200, 2250, 4, 2, 6011)])), (4, 216, ([(10000, 52500), (2100, 127690), (2125, 19909), (5525, 1783191), (5550, 3534466), (-6075, 1398293)], [(1375, 28132), (1500, 27312)], [146850, 153865, 143451, 143816], [], []), ([(10000, 52500), (5600, 4909181), (-6075, 3570468), (2150, 21948), (2200, 43896), (2250, 21948)], [(1375, 19260), (1500, 14479)], [143370, 148268, 139278, 141995], [], [(2150, 2200, 2250, 4, 2, 5487)]))), ([(10000, 52500), (5625, 4847125), (2100, 51976), (-6075, 3917484), (1650, 1372), (2150, 1762), (2200, 67), (1750, 935)], [(1500, 28948), (1625, 59399)], [146708, 154735, 144234, 140075], [(1650, 2150, 2200, 7, 1, 67, 1), (1650, 2100, 2150, 7, 1, 129, 1), (1750, 2100, 2150, 5, 1, 187, 1)], []))), ([(10000, 52500), (5375, 5388296), (2125, 130742), (-6075, 712915)], [], [164481, 174920, 162821, 165944], [], []))), ([(10000, 52500), (2250, 12055), (1875, 3871), (2125, 42460), (5525, 4989122), (-6075, 3017167)], [(1750, 126505)], [157751, 169832, 153971, 150420], [], [])))), ([(10000, 52500), (2500, 7336), (2250, 38494), (5375, 5205557), (-6075, 1613870)], [(1500, 224609)], [180465, 201495, 170764, 168187], [], [])), (1, 162, (2, 68, (0, 311, (1, 135, (4, 190, (5, 190, ([(10000, 52500), (6000, 1071431), (6125, 4756801), (1925, 271938)], [(1375, 104074), (1500, 9468)], [85432, 94446, 85614, 63669], [], []), ([(10000, 52500), (-6500, 2066024), (-6375, 2452672), (5675, 4335857), (1850, 20807), (2100, 10056), (2400, 3847), (1950, 18544), (2250, 2946), (2500, 13578), (5500, 108624), (6800, 95046), (1750, 370), (2300, 11830)], [(1750, 42006)], [138830, 140805, 137516, 134156], [(1750, 1850, 2400, 1, 2, 185, -1), (1850, 1950, 2300, 1, 2, 845, -1)], [(1850, 2100, 2400, 7, 1, 1257), (1850, 1950, 2250, 6, 1, 1473), (2500, 5500, 6800, 1, 3, 13578)])), (2, 34, (0, 300, (1, 121, (4, 211, ([(10000, 52500), (2100, 11969), (2125, 47855), (5550, 2803568), (-6075, 4159521), (2750, 81387), (5500, 1302192), (6500, 569709)], [(1375, 26726), (1500, 24945)], [153564, 157754, 154264, 146084], [(2750, 5500, 6500, 1, 3, 81387, 1)], []), (5, 155, (2, 17, (0, 295, ([(10000, 52500), (-6125, 4609889), (5600, 4119278), (1500, 8134), (2200, 18592), (2250, 1162), (2750, 45202), (5350, 361616), (8150, 135606)], [(1125, 18915), (1375, 71061)], [153624, 159491, 154416, 144455], [(1500, 2200, 2250, 7, 1, 1162, 1), (2750, 5350, 8150, 2, 3, 22601, 1)], []), ([(10000, 52500), (5675, 4181808), (-6175, 1473828), (-6200, 3658755), (1500, 5782), (2250, 13216), (2300, 826), (2600, 61244), (4900, 122488), (7400, 183732)], [(1000, 13103), (1250, 442), (1375, 53320)], [145941, 150309, 146916, 137267], [(1500, 2250, 2300, 7, 1, 826, 1), (2600, 4900, 7400, 2, 3, 15311, -1)], [])), ([(10000, 52500), (5600, 3213958), (-6150, 4576165), (-6175, 130330), (2150, 7212), (2200, 19064), (2250, 7502), (1650, 2030), (2750, 59090), (5500, 945440), (6500, 413630)], [(1375, 19522), (1500, 44924)], [150781, 155928, 150585, 143281], [(1650, 2200, 2250, 7, 1, 290, 1), (2750, 5500, 6500, 1, 3, 59090, 1)], [(2150, 2200, 2250, 4, 2, 1803)])), (2, 17, ([(10000, 52500), (-6250, 3566972), (5650, 3437007), (5675, 1414918), (2150, 8848), (2200, 17696), (2250, 76560), (1500, 29624), (2300, 4232)], [(1500, 1934)], [132353, 123252, 131888, 135300], [(1500, 2250, 2300, 7, 1, 4232, 1)], [(2150, 2200, 2250, 4, 2, 2212)]), ([(10000, 52500), (-6250, 4201290), (5700, 4573550), (5725, 162524), (2150, 12132), (2200, 63532), (2250, 7967), (2100, 3652), (1500, 21973)], [], [130100, 123660, 128996, 130993], [(1500, 2200, 2250, 7, 1, 3139, 1)], [(2150, 2200, 2250, 4, 2, 1207), (2100, 2150, 2200, 4, 2, 913)])))), (4, 211, ([(10000, 52500), (2125, 18606), (5600, 4050396), (-6150, 4413157), (1650, 1064), (2200, 2598), (2250, 152), (1750, 707), (2150, 9120), (2600, 53862), (5350, 215448), (6500, 377034), (1850, 455), (2100, 1616), (2300, 11312)], [(1500, 64234), (1625, 1178)], [149671, 155059, 149183, 141971], [(1650, 2200, 2250, 7, 1, 152, 1), (1750, 2150, 2200, 7, 1, 101, 1), (2600, 5350, 6500, 1, 3, 26931, -1), (1850, 2150, 2200, 7, 1, 65, 1), (2100, 2150, 2300, 1, 2, 808, -1)], []), ([(10000, 52500), (5625, 4165352), (-6200, 3137096), (-6225, 1499999), (2150, 4776), (2200, 7848), (2250, 18280), (2100, 568), (1750, 6405), (2300, 915), (2600, 39056), (5350, 156224), (6500, 273392)], [(1375, 43018), (1500, 27630)], [147044, 152215, 146124, 139727], [(1750, 2250, 2300, 7, 1, 915, 1), (2600, 5350, 6500, 1, 3, 19528, -1)], [(2150, 2200, 2250, 4, 2, 910), (2100, 2150, 2200, 4, 2, 142)]))), ([(10000, 52500), (5750, 3527559), (-6250, 2901333), (-6375, 2711626), (2750, 73652), (5500, 294608), (6500, 515564), (2025, 6489), (2200, 14832), (2250, 927)], [(1500, 28368), (1625, 18590)], [134866, 138823, 135239, 126168], [(2750, 5500, 6500, 1, 3, 36826, -1), (2025, 2200, 2250, 7, 1, 927, 1)], [])), (0, 300, (1, 121, (4, 211, ([(10000, 52500), (2050, 3621), (2100, 87440), (5600, 3868998), (-6150, 2127357), (-6175, 994908), (2675, 39096), (5100, 156384), (5900, 273672), (3100, 25283), (5500, 404528), (6200, 176981)], [(1250, 3404), (1375, 20411), (1500, 34773)], [150269, 155152, 148974, 144553], [(2675, 5100, 5900, 1, 3, 19548, -1), (3100, 5500, 6200, 1, 3, 25283, 1)], []), ([(10000, 52500), (-6250, 4457060), (5650, 3554362), (5675, 495636), (2150, 20268), (2200, 16828), (2250, 4453), (2100, 7908), (1500, 7), (2675, 49770), (5100, 199080), (5900, 348390)], [(1375, 14221), (1500, 34903)], [146386, 150348, 144720, 141631], [(1500, 2200, 2250, 7, 1, 1, 1), (2675, 5100, 5900, 1, 3, 24885, -1)], [(2150, 2200, 2250, 4, 2, 1113), (2100, 2150, 2200, 4, 2, 1977)])), ([(10000, 52500), (-6250, 4561846), (2125, 29674), (5675, 4085277), (5700, 131113), (1750, 1680), (2100, 6288), (2150, 393), (1650, 1071), (2675, 34958), (5100, 139832), (5900, 244706)], [(1375, 329), (1500, 24505), (1625, 47919)], [145642, 151796, 144287, 138258], [(1750, 2100, 2150, 7, 1, 240, 1), (1650, 2100, 2150, 7, 1, 153, 1), (2675, 5100, 5900, 1, 3, 17479, -1)], [])), ([(10000, 52500), (5875, 3681524), (-6375, 6040007), (2100, 12235), (2125, 12337), (2750, 52136), (5500, 208544), (6500, 364952), (1650, 88), (2200, 88)], [(1625, 37826)], [124671, 128095, 124435, 115890], [(2750, 5500, 6500, 1, 3, 26068, -1), (1650, 2100, 2200, 4, 1, 22, 1)], [])))), ([(10000, 52500), (-6500, 4081167), (-2750, 2431604), (5700, 4641873), (1750, 1372), (2300, 3578), (2400, 3612), (1650, 161), (2250, 7367), (1850, 595), (2200, 4720), (2025, 488), (2100, 4885), (1950, 1470)], [(1625, 46684), (1750, 13811)], [135439, 140739, 133735, 127624], [(1750, 2300, 2400, 7, 1, 196, 1), (1650, 2250, 2300, 7, 1, 23, 1), (1850, 2200, 2250, 7, 1, 85, 1), (2025, 2100, 2400, 1, 2, 244, -1), (2100, 2250, 2300, 7, 2, 419, 1), (1950, 2200, 2250, 7, 1, 210, 1)], [])), ([(10000, 52500), (2250, 3624), (-6500, 1782517), (6125, 3797164), (-6625, 5168521), (2125, 17369), (2750, 32108), (5100, 64216), (7400, 96324)], [(1625, 14781), (1750, 20974)], [103786, 107154, 103592, 92948], [(2750, 5100, 7400, 2, 3, 8027, -1)], [])), (0, 311, (1, 135, (4, 190, ([(10000, 52500), (-6500, 1026661), (-6375, 3318477), (1925, 9677), (5675, 4016318), (1850, 4612), (1950, 13584), (2100, 25900), (1500, 304), (2675, 48442), (5100, 193768), (5900, 339094)], [(1375, 2825), (1500, 40954), (1625, 1918)], [144929, 149201, 143899, 138177], [(1850, 1950, 2100, 1, 2, 1698, -1), (1500, 1850, 2100, 1, 2, 152, -1), (2675, 5100, 5900, 1, 3, 24221, -1)], []), (2, 101, (0, 300, (1, 121, (4, 211, ([(10000, 52500), (5625, 4772270), (2050, 37271), (2100, 93404), (-6225, 2493870), (3100, 12879), (5500, 206064), (6200, 90153)], [(1375, 23279), (1500, 3780)], [140307, 145523, 137737, 136369], [(3100, 5500, 6200, 1, 3, 12879, 1)], []), ([(10000, 52500), (-6250, 4295261), (5650, 3449598), (5675, 676193), (2150, 18792), (2200, 23988), (2250, 9728), (2100, 4532), (2675, 46622), (5100, 186488), (5900, 326354)], [(1375, 15849), (1500, 32013)], [145129, 149195, 143220, 140644], [(2675, 5100, 5900, 1, 3, 23311, -1)], [(2150, 2200, 2250, 4, 2, 2432), (2100, 2150, 2200, 4, 2, 1133)])), ([(10000, 52500), (-6250, 4580393), (2100, 24435), (2125, 15724), (5700, 4422142), (1750, 791), (2150, 2746), (2200, 159), (1500, 154), (2800, 822), (5350, 3288), (6200, 5754), (1650, 1414), (2675, 17996), (5100, 71984), (5900, 125972), (1600, 168)], [(1500, 39383), (1625, 34579)], [141016, 147337, 139283, 133785], [(1750, 2150, 2200, 7, 1, 113, 1), (1500, 2150, 2200, 7, 1, 22, 1), (2800, 5350, 6200, 1, 3, 411, -1), (1650, 2100, 2150, 7, 1, 202, 1), (2675, 5100, 5900, 1, 3, 8998, -1), (1600, 2150, 2200, 7, 1, 24, 1)], [])), ([(10000, 52500), (5875, 3846454), (-6375, 5839499), (2100, 127), (2125, 34726), (2750, 42394), (5500, 169576), (6500, 296758)], [(1375, 2306), (1500, 13430), (1625, 23111)], [123356, 126886, 122787, 115094], [(2750, 5500, 6500, 1, 3, 21197, -1)], [])), ([(10000, 52500), (2250, 9935), (-6500, 4109029), (2125, 75408), (5700, 1067981), (5725, 3580208)], [], [129738, 136283, 128742, 126218], [], []))), ([(10000, 52500), (5750, 445059), (2250, 24884), (-6500, 4573331), (1875, 4849), (2125, 19743), (5725, 4089836)], [(1750, 98192)], [135113, 144521, 132243, 126560], [], [])), ([(10000, 52500), (2250, 3850), (-6500, 2521348), (6125, 3589976), (-6625, 4487983), (2125, 16434), (2800, 33378), (5700, 133512), (6800, 233646)], [(1625, 8559), (1750, 23712)], [102866, 106126, 102651, 91803], [(2800, 5700, 6800, 1, 3, 16689, -1)], []))), ([(10000, 52500), (5750, 4229142), (2500, 8713), (2250, 25193), (-6875, 4914243)], [(1250, 86035), (2000, 46202)], [131971, 144544, 126318, 119782], [], [])))))))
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
    require(t==Q('.87') and ds[3]==Q('.023') and eps==Q('.001810'))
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
    def cached_bound(up,lo,start,stop,atoms,bd,delta,prices,i,third,dirs,tensors):
        return joint_region(up,lo,start,stop,atoms,bd,delta,late=True,
                            lines=prices,line_slot=i,third=third,dirs=dirs,tensors=tensors)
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
        atoms,lines,bounds,tensors,dirs=node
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
                        prices,i if dirs or tensors or prices else -1,u if i==3 else 0,tuple(dirs),tuple(tensors))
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
    eps=Q('.001810')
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
        return value+2*Q('.0018098')*a**3

    for data,v in zip(ds[:2],u[:2]):
        v*=Q('1.007') if v==Q('.125') else Q('1.008')
        require(plus_sides(data*v**3,v)>eps)
    # Count by cones in the original .55 ball. A local cap
    # replacement can introduce at most one additional neighbor.
    v=u[2]*Q('1.016')
    r=Q('.25')
    H=Q('.55')
    require(0<v<r<Q('.35')<H and A>Q('.195'))
    # The mean inward direction has length at most .74.
    require(A>Q('.1959') and 3*(4*A*Q('.74'))**2>1)
    u0=Q('.3385')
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
        (371, 0, 1, [(329, [(10000, 10023114), (12750, 4317438)], [-2164976, -845087, -845087]), (411, [(10000, 8843482), (12750, 2562538), (-3250, 23094684)], [-1099407, -430368, -583810]), (493, [(10000, 8166977), (12250, 1812213), (-4000, 19043224), (-2000, 104054)], [-595595, -230779, -476746]), (658, [(10000, 7233743), (11500, 1152474), (-4750, 15282171), (-2000, 6607204)], [-34647, -10671, -379491])]),
        (371, 1, 2, [(329, [(10000, 10042174), (12750, 4310800)], [-2172768, -846328, -846328]), (411, [(10000, 8858711), (12750, 2544288), (-3250, 22680716)], [-1091343, -426461, -581625]), (493, [(10000, 8169864), (12250, 1808735), (-4000, 18808267)], [-588205, -226876, -474916]), (658, [(10000, 7233733), (11250, 1139558), (-4750, 15204765), (-2000, 5579430)], [-21199, -3888, -374188])]),
        (371, 2, 3, [(329, [(10000, 10069179), (12750, 4304092)], [-2181253, -847555, -847555]), (411, [(10000, 8873212), (12750, 2526904)], [-710418, -264118, -496788]), (493, [(10000, 8172022), (12250, 1806464)], [1171, 19843, -344659]), (658, [(10000, 7233830), (11250, 1139499)], [800250, 337478, -193095])]),
        (372, 3, 4, [(328, [(10000, 10100733), (12750, 4299672)], [-2197057, -850941, -850941]), (410, [(10000, 8902902), (12750, 2509155)], [-722542, -262507, -494249]), (492, [(10000, 8184872), (12250, 1809473)], [-14727, 23496, -345997]), (656, [(10000, 7245549), (11250, 1146874)], [780646, 342256, -194632])]),
        (372, 4, 5, [(328, [(10000, 10100733), (12750, 4299672)], [-2197057, -850941, -850941]), (410, [(10000, 8902902), (12750, 2509155)], [-726671, -258510, -494249]), (492, [(10000, 8184872), (12250, 1809473)], [-14727, 23496, -345997]), (656, [(10000, 7245549), (11250, 1146874)], [780646, 342256, -194632])]),
        (373, 5, 6, [(327, [(10000, 10150905), (12750, 4287981)], [-2219874, -855456, -855456]), (409, [(10000, 8943030), (12750, 2478865)], [-737674, -252007, -494654]), (491, [(10000, 8196318), (12250, 1814344)], [-36128, 31509, -347412]), (655, [(10000, 7257243), (11250, 1151842)], [755584, 353808, -195712])]),
        (373, 6, 7, [(327, [(10000, 10150905), (12750, 4287981)], [-2219874, -855456, -855456]), (409, [(10000, 8943030), (12750, 2478865)], [-737879, -252007, -494654]), (491, [(10000, 8196318), (12250, 1814344)], [-36128, 31509, -347412]), (655, [(10000, 7257243), (11250, 1151842)], [755584, 353808, -195712])]),
        (373, 7, 8, [(327, [(10000, 10150905), (12750, 4287981)], [-2219874, -855456, -855456]), (409, [(10000, 8943030), (12750, 2478865)], [-737879, -252007, -494654]), (491, [(10000, 8196318), (12250, 1814344)], [-36128, 31509, -347412]), (655, [(10000, 7257243), (11250, 1151842)], [755584, 353808, -195712])]),
        (374, 8, 9, [(326, [(10000, 10185127), (12750, 4279126)], [-2238246, -858595, -858595]), (489, [(10000, 8969019), (12250, 2174340)], [-616343, -195154, -441969]), (653, [(10000, 7281280), (11250, 1160215)], [712847, 356994, -197822])]),
        (374, 9, 10, [(326, [(10000, 10185127), (12750, 4279126)], [-2238246, -858595, -858595]), (489, [(10000, 8969019), (12250, 2174340)], [-622715, -191894, -439701]), (653, [(10000, 7281280), (11250, 1160215)], [712847, 356994, -197822])]),
        (375, 10, 11, [(325, [(10000, 10270285), (12750, 4248027)], [-2268141, -864523, -864523]), (488, [(10000, 9018185), (12000, 2100167)], [-614142, -180893, -433970]), (651, [(10000, 7293046), (11250, 1167901)], [686663, 377544, -199391])]),
        (375, 11, 12, [(325, [(10000, 10270285), (12750, 4248027)], [-2268141, -864523, -864523]), (488, [(10000, 9018185), (12000, 2100167)], [-620473, -176924, -433970]), (651, [(10000, 7293046), (11250, 1167901)], [686663, 377544, -199391])]),
        (375, 12, 13, [(325, [(10000, 10270285), (12750, 4248027)], [-2268141, -864523, -864523]), (488, [(10000, 9018185), (12000, 2100167)], [-622100, -172927, -433970]), (651, [(10000, 7293046), (11250, 1167901)], [686663, 377544, -199391])]),
        (375, 13, 14, [(325, [(10000, 10270285), (12750, 4248027)], [-2268141, -864523, -864523]), (488, [(10000, 9018185), (12000, 2100167)], [-622100, -172927, -433970]), (651, [(10000, 7293046), (11250, 1167901)], [686663, 377544, -199391])]),
        (375, 14, 15, [(325, [(10000, 10270285), (12750, 4248027)], [-2268141, -864523, -864523]), (488, [(10000, 9018185), (12000, 2100167)], [-622100, -172927, -433970]), (651, [(10000, 7293046), (11250, 1167901)], [686663, 377544, -199391])]),
        (377, 15, 16, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-646563, -152057, -434735]), (648, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (377, 16, 17, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-652845, -148088, -434735]), (648, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (377, 17, 18, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-654523, -144091, -434735]), (648, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (377, 18, 19, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-654523, -144091, -434735]), (648, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (377, 19, 20, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-654523, -144091, -434735]), (648, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (377, 20, 21, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-654523, -144091, -434735]), (648, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (377, 21, 22, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-654523, -144091, -434735]), (648, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (377, 22, 23, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-654523, -144091, -434735]), (648, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (377, 23, 24, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-654523, -144091, -434735]), (648, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (377, 24, 25, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-654523, -144091, -434735]), (648, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (381, 25, 35, [(320, [(10000, 10571091), (12750, 4143049)], [-2389546, -888002, -888002]), (480, [(10000, 9136909), (11750, 2024514)], [-710811, -120629, -432432]), (641, [(10000, 7387434), (11250, 1209929)], [493317, 444320, -209038])]),
        (385, 35, 45, [(318, [(10000, 10721897), (12750, 4085163)], [-2441762, -897634, -897634]), (636, [(10000, 9157044), (10750, 1314291)], [-441761, 57344, -292503])]),
        (388, 45, 60, [(314, [(10000, 10915795), (12750, 3990989)], [-2499376, -910491, -910491]), (629, [(10000, 9197345), (10750, 1344127)], [-524949, 95794, -296949])]),
        (393, 60, 75, [(310, [(10000, 11098840), (12250, 3740214)], [-2471466, -892042, -892042]), (621, [(10000, 9237164), (10750, 1378898)], [-636018, 128961, -305851])]),
        (400, 75, 90, [(305, [(10000, 11262876), (12000, 3567870)], [-2466743, -887057, -887057]), (610, [(10000, 9287225), (10750, 1425567)], [-746495, 153248, -317897])]),
        (410, 90, 105, [(298, [(10000, 11404927), (12000, 3474067)], [-2483341, -895705, -895705]), (596, [(10000, 9356422), (10500, 1459375)], [-843729, 168855, -328344])]),
        (419, 105, 125, [(291, [(10000, 11568918), (11500, 3186645)], [-2405987, -873353, -873353]), (583, [(10000, 9425162), (10500, 1514149)], [-943517, 191265, -343190])]),
        (429, 125, 150, [(285, [(10000, 11723318), (11250, 2976412)], [-2349098, -864297, -864297]), (570, [(10000, 9493566), (10500, 1576188)], [-1051018, 212941, -359845])]),
        (442, 150, 190, [(276, [(10000, 11646063), (11000, 2655868), (3250, 113333)], [-2152428, -816322, -816322]), (553, [(10000, 9580716), (10250, 1620296)], [-1147981, 221201, -374180])]),
        (463, 190, 225, [(264, [(10000, 11201482), (10750, 2227465), (-4250, 2508110), (4250, 73364), (3750, 86429), (3250, 71327)], [-1845268, -717291, -717291]), (528, [(10000, 9705006), (10250, 1719413)], [-1276794, 143841, -402762])]),
        (483, 225, 244, [(254, [(10000, 10979291), (10500, 2030849), (-4500, 401645), (-3750, 592991), (4250, 259425), (3750, 59386), (3250, 145944), (2750, 48252)], [-1708134, -670884, -670884]), (509, [(10000, 9789944), (10250, 1790773)], [-1339586, 89718, -423375])]),
        (490, 244, 300, [(498, [(10000, 12392893), (-5000, 5873693)], [-1315498, -459271, -459271, -459271])]),
        (513, 300, 365, [(476, [(10000, 11976570), (5250, 104385), (-5250, 1860162), (-4750, 5876868)], [-1099334, -495476, -467991, -495476])]),
        (531, 365, 443, [(460, [(10000, 8514329), (7000, 324079), (6750, 156213), (6500, 224363), (6250, 186967), (6000, 188604), (5750, 178106), (5500, 167017), (5250, 154897), (5000, 142408), (4750, 129831), (4500, 117540), (4250, 102327), (4000, 90628), (3750, 82401), (3500, 53396), (3250, 16589), (3000, 19175), (2750, 14592), (2500, 12423), (-6750, 1378490), (-3500, 5204364)], [-509473, -283552, -267230, -279555])]),
    ]
    end=leaves=checks=0
    for radius,i,j,rows in tests:
        require(end==i<j<radius<=540 and radius>244)
        unit=Q(101606,10**8) if j<=10 else Q(1016,10**6)
        require(j<=10 or i>=10)
        require(unit>=Q(1016,10**6))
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
    bounds=[-104550,-104520,-103130,-101080,-37941]
    early=bounds[:3]+[-98790,-41000]
    T=C*ranks[-1]//1000
    require(T==t*C and atoms[0][0]==10000)
    require(all(0<r<=5500 or -10000*t<=r<0 for r,p in atoms[1:]))
    require(sum(p for r,p in atoms if r<0)<=W)
    boxes=0
    require(all(Q(w,1000)>=Q(z,1000)*r for w,r,z in zip([126,175],u[:2],[1007,1008])))
    require(Q('.248')>=Q('1.016')*u[2])
    for s,bnd in zip([126, 175, 248, 333],bounds[:4]):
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
    lift=Q('1.160717')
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
    ceiling=Q(14311,14312)
    require(1/(1+beta)<=ceiling)
    print(json.dumps({"interval":["4000/4671",str(ceiling)]}))


if __name__ == "__main__":
    packing()
