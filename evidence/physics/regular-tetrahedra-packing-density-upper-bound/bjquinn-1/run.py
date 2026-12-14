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


# A 1 requests an immediate subdivision. Both children are compulsory.
# Every leaf still undergoes a full bound comparison.
def read_splits():
    encoded=(
        b'LRx4!F+o`-Q&}p%ZE*&WL*M{^|Ns5s4+l%<eB+TJ2mu}qdAho<PDD_I^WAHcvR3ZbyxMy9_peu`N$uQPy4|#O*@Hj@3IJCnBzCT@QAxecy6mcl9`4|->~)|W0-Iy2uC=>&o!;I#BeSh>bl%o92%`0;W}>foxEl0Vdq_GR-m`E39_=jKd%f)o+im1^Q>>c<5N)YNP$;S^(bqJaNnYOB)S|b&<IBNzjc((mGynlWD4+n)G!y^;00kGeRH8_d016RnHfW_%m9c?E07#iV&2K_501kixfRJAEaeD%~#=C$4S6~1E=S5*{MJc1I=pAX^$8&02fN8c!0;&gWmduE&qIYltPg*HJ1qA>Cr~m)}00001b_SX>0H7&s45$SF0)^~!0O*ha06hQz2Yb%Ep0k=NKn*klGX{W20jU50000000005mfDV8Gq3gr70=CoyfD{0#00000002-500BT1KmkP>kkWu1&8t(mp`CzopeO(VKmw=-CSHfVhoXQ`000001yE2>04M+e0u?8$J?n>Fs{ncfEPFb;9j@U(19MucRHai|(?IRrt7NAtP@<^27qA>znTs23NH&xVfZJ<S0ejq5hfhtjRPT2KAiEB!&?pI+(c2a1du=`Jct!2CX4v$e&Q(V?0C#0{=l~mLl22NN6zf2G0O&e`I@0#ilAsL%>!C=R8lV6G1EHYXRat?mR9a++6;vny0HaFK&}(YUOqR6(6i`*RfB`@TjDR!@s0jemLW-&csH$nLm;$IMC<27o0B8W#i3$KwK|lbYC?u*805k=*nrH@14FZY)0IHBk000$K0I33i0001uZ49UY08juV3IGZvu#0HQi2|e>6^UpAHX03>0H6Svupzdj0^1aYR*a+pKmY(J1pv@A3IG%U000UA3MeQPpcJ400*$a(jFkw98UPGHQj`D~+GcA-H6^x+4P+2n21Nj&Sq*KaX4I$}G76-SZM0ZxT2|VrK+{sP*1@v?000001635IYZV|+6aWAMfG7X}0001>02G84EkROCwg9SgMUz&>L9J_PD@9R4iW5sTHedh%CfHJ-3IGZKDvpM(RM67EXcPb_CctPYk65Zz1U=!DRngmbs?}5pG>C|j5_qSi)Bux3A|hZx8lj+L00000B=t#1L?9umVgQ<wQ6fmt8e|#)Q&NbM38Pf>jDRo*9h~Ppc|5jCizsg#Gjq9JByEA?&fVJ>3^>V_!<rT^'
        b'5SB;hFg;?EQ8sRCbu7(9OtgrzUJTn~G`szI)=4JBzof$fg7Kl0P{s(zvA4!upcJ*(Q{QVglW5B<n5ihmGHHs{_Bu-s<~QQl+rq(HZ{FDcCeITh*}te^(=+lL{_uaSfPAp`PQ;S32b9D}MVUR=OZV>Yowa)%p+BY<X*H!ATVBZQR>f^n|DASU%NOe}TVedhrc5_iE<o1VGD(8WX_6^e$ca)U(ruYUFfw9AA!w6ZR+CFsgc^Y?kfpR!X@p4vv8lF;YGRrSN>)i^n{69d*i>p_rIOJYnQAn)S2nJJppNd=EMSbu{yX=X<1JaFprKn?excTMZh^??(#D;2nrXES6|z~BY(`K?s??D~8cr7qE~RpP66qNhYq;&TQLU^}Gn<misM{jIVJjB)+U1R$IVgViI9R0$&3n!7j?F*5bg7opRxMU!Ajzb#Q#64VM73V_b3!RHvunF<TXVZeB%-a8Xrolh);6L|HVp`9tVp&?Qp$uSM$2OQ?!u!;sfI)(QJA;8v}$QVRTeUAvr?F%$*gFxL}N2lrnU^ZU1_2YR}n)}TPE1aEs>_oi4l`QNvNtURsZk3ZLcG3K!(JYwoRhcYBX()8Y)d{G-TFI8qiuLRy2Z*OW(ZxPxQX5|Ig>1GnUb97umSB@n-ESWdo*FGLEs@ckjna{yD_6*nW~#PPJVUlu1Tfq~K(ypYtJu$`P!wWJ_Ru!k%q{vGYnzbZDtCp-BqJaXFTzu*G0wIkhh|+0T26)8&?ZIztGNU<vbmj-M8Vt;9X(YXm`Ju`!^MU6x1~+OKyTrOs|<$|#y-G^t90>m(@d38|XFesXgMoQ~5q8x&w$Vvq%dMxg^6L!6Q>mW2tWfdRIb!AOWmO{@b-=FZ|Y)R_r104go34z^>a7^OC*D`5>0lWavAxy{Ns8(ybgBim!x+L`T$^Nr1TcL6%+!w7^`laT^$(tPcZ6eOAU%&e}~zVjRBb_E%|j<ACmvsnloqlSEH5Q=TRNd)&FeEEChygq!2RV6G6#y=nxwLsXFvKGlTZpm`M^Uh?pGjs=*=*I7xxoxpks3x(smZ7FaiGrg>HpaDVZMND%s?qPA?I@B_sTE5aWhRnIYNS@o^1$n6e4C?DO;T*yl=gO%Y-$*3ZKh9b8Ot_PWBpt54=UC`)-AEIjYiA!tFpg4vZFE<4I5RmC92hpY-?!06|JsoXrp0GqH98em4Ph9DTP)w6-LRcMWbeI'
        b'sM<;_*|m+NsJ1ost#xKaiHc>dCZaYhngq6sXt4&MY8s6jXtB1nLM^pyEfUgY`M^6zt88_ct+3s6#7w5dm5SM@F-+P`i&Ca)$L(ijskIfGNY9<N=#~|YrH!naNwQ(2s`=bSlU0B8+}HiB-~V^@HReoP2v5=z_pJXP;|Zd{Q6Rrp>)P;AjVblRW9zJAqh|t9whae$%b||<XF<x@F{|5Ca*HD&SX5Y@DPR<0)v}M5Hd*fOcW&O@DMGALMS>!|=MCDW+8Cm1EYcgZ&MFTQ^)shQNv6n%GwI>U*G9~xTd8J^3mF)rN>x;>uq4Ql(oCCN+6_dx@#L9|yxl7K+PgN(C&up!$|hYX#->DAkz_#;PX~3;InUGnyLk2lsT7KM16erML`jk*w6uJU<>O77$|vMAidC%^Gf9&awroA!t2dWnSpGY&ow{m9+vis#rJ5ONX%&a<9X8qJoLN<jnl!d8VO2D&xzP_??c#=`TP0*uOw<Ol!di<gzRt~SWn**R&n%4HyC%RGibV-wWee^}pr;*ha+HkJ=>?VJ30#B)d3EK(dfMjK%3DUn)U!r{CgTP3<@oI6Ix%(BeCA?%%LsMe6a$ttZRurd8@>B)Z;iLdVZRdgN2~MRTSQxIFLxHfTUe%L8#hB(wY6y2rWKhi)u>AcTW*FV30Bxbv9_aDX3%Q1R4tV4O1nvHL~XTO3QS{a#YKi~WU5nHD>F$2Fws$CV?nD+2%@^lQRtu@>?V|G#Q^HtPsZxMZktK6TE^efyEZ5K6+At0ebQDFF#25$9c7SeQX?3_7C@{xfioRV${dI=m`%?`Z7OdzS~qib(9|g7%}d@ZV`A;A6}9}Dj<G9PNVJa~vxZs8xx2AQ+eJiZxZ7pUYUbFxYHT`fSy-yAnB=T2F{M_Gpp?eOtLwW)D;o4*6o>-D==@~<|C@PF=F$j0SsO{41ZcU^i7cb^+>J)P-RY~p*K{gEMBn``8j7S<WU>%ws^51Vr*r)O&+FfF;(0eJ$fcxKh@`Sc-%F}g&6Y%(gvQYt{_By|@!m0+H+K}u#{If4oOOyV3`<gsRI?u3TWu)$&sBLJIod-=)tw|d6IP;;BE8!L6IA53w43d5x1BbkHm|nqkk&TQgNY8Llc;Js(kPKZfs71cgTFj^Kcq9I8n((}tu<crvAa7eor39hZf=q{Wc;y?w%=xK<P4hFmPs2*sU5QBwqTafM3qYlA~BJKtk$gD'
        b'?Wqwc)M%4-<c_ei4Q1A%K><~Qf)?(9Vz!MD&2wGfkAM2OYvOtO*y0EvEJgy)8rCAX5sW5jn^!8cJ4;e)n`@Y$iZkO_&zwFC)A)WN$F3$OA?mc3cM%p@QxerhZ2!z3!n~$hOxa(5eO`)Gf@1-eNBU~I%LvG@{In4v_=N<NV;d<Fzh7RxwHZ(U7P(3xN?MZ4EvA!NnHZ&pScHWVYt7OEptYg{?3EE>i0|H$Nc%Pn;vF^h+UT;yD6%z!MzteiMlzcc&C%Nbt~(ps2v`r_t)FN7J~8#<%MZd%2#i5>sHiM~kbq>K+m*=#h=O^urb&j&HVaDq^%pAm|HqWeOsyKlvrJijcMPC0XZCc6CS0*sC9N0ZZb>Mr4KR?gi(e&Mku<i(qL0^Gn=!RhHKSTJt*Jgca%iZjGgQzbSh6;>nA=#a&8Wg8rqeSlC6gH1M7ICNxuT<D*)^gq7Gzj4U&61yb)>PNBWnMq+@#U0TE9!I#xj9yR{x*#uT^b;q#-GOIAo0(5>U1*%|T*P*k;<MWGYn2t&<dlR&UDfw=E+RM#LE_B@6cAtQL}uZ!Sj6pweQ#mb~)Gf3^SQuQZg=vs9L&Vpf?Vl96PxL@Q=O*-VyZ(MoA&{GEjwND?g=ixi1QjTtD_jj>rR8xU-p6m1c$6_!<tLLn425hw54kgTt~=89WWOB%h`CTlDE_e8Lw*(ll*AsZGn86+sdeDC}BT2Zlx&`B7GNQM(BNRnowCW4wliIptDn=~jvB$7a6iX&(uB9l=SMYbr>YAvYRD;U_-M$J~X6D+0;sG@{~WX%w4ZS^hD48|7Gu~@8Af6wOmUimfV<Xx_h*E*~6_}+6QYZ4SOQKF+mHG1~?>(|YVH`2IC$UAHdxIIUm&cmdL9T?_`Vb0TlbS(w2Ie|<^lq9pR@JU1Fu-7hQ1~;3g+t+cELp9RetXQqfcAG_;(M&Q^uA3~8V5Ft2%2Z&0sw*Z|jR0wu^><Qip|W>Y=_u4C7(t;fL0wBE6p<1{WJFw+R@~lP3NwhDg$qy9U3<fOdY|bv6K;Fwh&St(we_p*Z#<7i%#^~+B;DPXQ#GcfQ$;i~j0z$m5tQ3SqQX(EEFy{#K?MVACRSFL&o1N;P0C?uG&|;-BJmioSSqkpSs>DZ9&CUx<JWI^qu$5%lQU<73UY-}6XTvV++@JYi9T<dUUBoea$7$ymnkb`Q*5R!rk0Gsh55hMhaxdxF-{11'
        b'?qkxmWgTv_d*ie9GuRKLt+L20n^>t$G-*hvjWpSeT1e@$>%8AhbKg3~_}e`aOvsxxW>#Xfw6fHZAX3rY)fOu+&iM4vW<~MJHA-qW(G;5zwvB<2CM48c)x|bbXo9w^Q#SpsBAF{D)+jV@)Vh`{C~7M6n<8orNK;`&6auMCp;$FzK1_7gt2JRYM%i0pvwlG3w#ou2>*eMP6ilNi(7t9G!&vo{t$f^$%Vk}B<KA#rX6}mopG|ADhABp-#0JR(%_gjbs|MONwGpb8Ajz6ld1aVTF4N{y7AygpH@@?j`L49NR<6-}%It4TlWpa*2QyeJBqU-I)iWk{1=CGfOS{cIZIV(<)U7sJX_IWzY}9C!#*Xab)Oj6kwPv=6veQ;ImaU6x3ll{Q#W!_y+F6S!V6!y{sI-)|p|XOCOP3naG9sd&%1K`Rd(<U{(^Vy9XR+2XOs#_@WhGLYV1ksvQkaB6tZnAGlToeow=l9~YSCIM+9Wo#R@l)>8f6G>`R{jkHss$;<`p8d+eA28MHUPd9@62=DW;j@#LM32Z<mt$x5J`9VS3K&wF@>V0>DrOVv%T;+vVY}Wtkz+K>_aM(VPrilTu2muuvXN!Yv}zlF_0(?ow9wajG?_M8y`?HLJDs>|jO=QX&E}3Mh<=r#<I5R-%gtwS^mY+(@!16y)aPo>Pxf!n1*syVH>4!#VwTj|!ab-t0I*RGr&9s6yV^a>Y>*5g`UfC<_K%ptEjKJ$b<f2%Wvc?TK!)Af%+3H;LDGY+LH)OP=uazTBAhLnwEar^lih*dC}EMQIpw7?BuiELshuC1Dl`ZDF+Qjazv?Bg;h3ZCI5?EKI)Zmm#t1lc~!u4I!L&7iVtt;gKFfj3H1KRE@E6%Y#Z`bjVO=tz$Te7DYu^BYTrG&a8%86e3K68h<XlozFM6$;PJ(z}6&1SvG`B%;uVxqvywWXAw#zMP+4Jgox;u<>SckJ_+2Do6c<H08vdtJi2E)7U{70=9vNRXASW=u-weFp+^M?6pI20M8g8fPkM8kKR0Jd&P1og)R?w_;-xl}`SW?_!w(Nq`v%YqUR>E~x<M4VWk_DR3^<&N1x({O;j%$sHg1_U%g1#2bmc9%(~vRl7g>y4(VtpAp>~$QuMl&5;fJZ*C^j7ovO3KS3ssypwrp821*N;HavW)!J$8CH9Ncznlw3hv`;&&=6NTDv&p1=Dk;~lzZXLI|-Py!EXqimu'
        b'y7zc#mu^y+UY2f{=nAv3`@+QA#LvoCe6oo#p15V2g>v;W4qLwNcg)Vi<?a=S)^jHtzb|*|sPUE$FUDpaYH!^4PKzoM&&pr2o~52Lwdw$jkQN3Qy)%Tgw$}{tshw<0^EMcOIYitlf~s?3kTW>k38IXEs}=wp7+oygvamU9b>+DNLo8}3ENTv3bFp)^r!A>U+c3n725dVP%NH>^=Oj3gQbS6_H)`lzb-XwQ5ky$Uh{PGo%$6c_p+r-AlLX6YaVB9{K|%*mGhK^zluQPeb;Agd6YA`_b4IAzOB6*C8<`GUwq2#hRI4Kp7AZ1pY-rm|$)-(Gq1tw8%;Iz;rc*Uxt7fKB#aK3?wl>?Pb4YhowxE)_n?j5sP=KIHmLjdKlW4VoOB$n9wk?Q@Q!6sEn>4VkwPOonlVUYuiYYB<qXNV-shMR!>4VEALc9}b$_rv3TG$q}SU{|`FllTww|NHKu4;VM&1t3!yK1?%R?TP2jV8R~+pVbaauuCrU83t&m~73ptM47`=WV*yn^~)_AvQ%@RR>`;K4d8KoL54wCME=_G$4>gmC1J3QYMSzTgtrKW?=-2AgKni;oh5TgD~L;#7&0f!iz-Ejz?~pvI1n~(-wud9d_=zr!?m|7k6&vHOfm@E~@Os7r4%wb&a<+g|&~Ddo#AyCXF?#quDJyySlllGt%9%vrr0|X%kYKnjq6_n|97uYVNmhj$?B&WU&icQj#kL4ehYqqkOwfv9)<@bWsX`Hc^_?%QZC8OhrnYDXiL=rYV*!Z>GB>)r`$D*PEJRf<;4TQjHA=!2;Q(p`;jXZadjeXPdjSLML3MZImk&sLesE7)WYn>9^QJ88enc2gkcZh`fsmg<`TSjPl#xeDhAb9_oy(XvCyx6oEtt>s66T)?PFgNt2Tt+d6Dk2{mJEtY<78HjQYLM%b;XHAS%-Y+A9a5wvOo)f;V-V^%P2WZH{SZ4xBYH<NbIt*{<-&Yd}VZmlB1O#~#SvX<0!30XICV1SYl?C0k=vso0Sw9hQ|4D(>7%L^s8o?9I(YE*Mp<7lyIQw=-0XsY}2?=<dpre;}MTNR@=taRq(xmfpE+ihV&9@us*0@-OM%GHwEi(<A(Ces@sB&kI-nozWwV=Sgnr7<SkUY6v_OloGKH5IiQ+aqHwZ!Mi^q3m|GF;am<(7~EeO%#(^^R~K*b86|c6d9<9$Yx_@B(%up?4T+GNuq;ljMb9O'
        b'm@^b0V#^XLH5*vkk9W!AXsAtXX8QNMtY%|Yv0ApmluH$vTNQ>;nM}=0HD(lTMpGG&>&|98vtui5vH5+o%TZ{tRZ+EzLSovA#cDKYF<2`bY*xWk)sj|I5@B0q2Bs;DQKFJYP-KN*rpnt%h{ddvDMXyN7g5%~7q*PB3)8TfEXASYTr8(W&Z5b25^et%#P;KDrSYxSY}9CqNv}ED#VFfEV$#%@pvqFr%}(ykYax`@6x&-HS}lWnuBfZZ?QIsu)wDJ$E!_m>t(aJwD^Vt*nU5{dG>pn}A3WySvS`azs<tTG8rJgItC2>cH6mn>XIj!K+ii(zta;8bDJ+<T6hSRxXe=f*d{*g0DKbz|q)dG7jcVF77RELxvWYentTii8GufMMw_2jxM%!Z6D6M3QHY&=%tZFcp%EY!Qm;)IAqN@TGsS$$6Wbc`#^SJ|aj?%Gdt%I#BS^&4ba6BrTUR-4$i)lbXAr?w96LgKkJ#6=`S;V_$<<6R1HO`zwvJ9@tX_}m8Yi{T+&KZLkU8}d(uKAsBmAjbYw%YFZa!kxYB{phlDq1(KQ?Y|YVHDFqlQkHXC;*yiq6mPcI;-XGie8fLL=G2X!jTqGEm>q(v19|A2%(fuZI=Q~8Y$Y{ZMSvFPt7S@_UKO0QP@=^(=#7Cvtvy!PI9bmUCA`-OQa}FWlpq7x4W}>o2e^ZEyK8nRBA2t)x_G?nys5jZAfexFdEh=3twHjw#sZ(^0CpnI@*~2KKlM|<Lm5*SyYqVp<9(mvJ6@tS%wWrR*%f(`Sta#Mk4oZ^WCLm0cfU3$fe_9i6EgqMna0nG_&6*btebWox^u<O=P0)xrl=nFhwmAjA)oyL}`|6n2me2bjhKzDl0768c`vsDUB;d77+;AEgKb!Vj`?qtXo8Awj#+&P?Ke2YZ)68YS>oR$xUx}@58LED`MC+8p%ehR$sSnyPbV?PhCXci>A{?EQ(0QP+G;8y7->#6()+sUR$NA=GW=3G-LGI>8u*Tt1B{CQJRL;nd;6PmQjvUjipHewXsB?4PwHS6J0ceEV2VpL7_p4kW#Wy84Klhzzj5Psv?%wg_LSb0<pHN!qJIswP9H%+CvqRZK@=a<(kPaH5$UihOGf$i2^WTt#??p$+4{!k*=CSifgn+g?E=s=Ob&#wNYv@lWuFI)-AML?KbWbLl9#qyRMQWb-`xQf=G>GlG&_<!zs<XM8-mrlbDu`7L>6B'
        b'(`q)xEvSvE!K)Uv8p1|O_nx`xbeCK<qih>u*Inl3WH3TgMI^*%Awpr4Q@P!dNYP4O+fO`9ZkyDZ=TnmuiDHP*G^Usc*RI?P1~yDZ1u{1FqPw>?ny&8Dx-r@vcA}dWtJ1a98)hx;HM^#5*0yAAHLzbZtGGI1O|rHHV`Q04S%k4_ij8eWY+GpCY-KT&Y}K<0*@-hLl+?yhD-BtUD`wTU#cJDV(Xd9vt+7>N+eH+%sw?$^SIrT6!nTz*N*f5+*e!*yEux038n$H?wGE0Djf#q*_}!tCZEPNHV|qkS^~n!m6<Z*-J*}_az8>8>Zo{|{5EMo!0E-k@p_FRhmUXi-wx0DmHFO+pbXm1BAPE!&Qqsr^07%G2MVU!bMj@FCNS4^8W)y8!-+R5~&dFv_voWNE(pqH|a=9gvj9(_zw>G@no4c_a&04uAQc0vn<;z~_HtLqKl16Q9tZlJcEGQbb#TKZKo;>o|i5AuJ%h^4U*(-NM?An_ZsrB2Dj8iisUl%PHw#v#Cwyak5ZRBb)es}f!b7lFJMfW8~Vk*0KtF#Wv+AXNotcJ0p8lQcBKPEjgSw9}K3I};=Oavi9g&`D@RZ55HknRPWY{Z2<1_g*P0>+qJy4faU6iQ^4iyA~|YM98$Ar-e>qSrK-Hi**6wv^hjx0jmUCQB$Ks1)~2tL@}i&{1neww4%)YY%1|w9-bKzImQnT2#vKcY;G-Pp5{dENFvmlERs&W~{<RY-(UgvdSf>HCEdxhm$hwBWY7=QrZ(`RBbB7CAPy;V;SwYO}3ymEn2x;lSPRGCdszi)(FM5jjnCdl6-W1FMRJmZ=P)XHXMT-n|8GsiC{9D6jt8M#_ctgYGSdhg4!)<MK;zFwp0Yo?%Zr?F+(Y&pVHS26Muf+9#WOlr!LRow?u?(DG%4{x9{g{5vnne#-cVhilb=NwJd8RY*3O>qLMMHHj8aWLu%BT*2vAHV`DWl6vZ&C!kMTWY^|GWDT7wZ*rsOIvtcQ+87#&WMVn<3*?Y$gdj0pB?z&ACtZQ2dv8vFOlDFjCjBU+bOeLxOcVwEzuZx;3MMgytjM_yRR#at%rr5QMX+vUxO2vsJir9&>YO2{L)fTlI5*CJ&Nv5%s7PgU-R+hF633qmhEjo6nq}f&|N$Nk^&nN8;g=HwyOlnP8W>A_i(rQeaHA!uV+YwgND`RMC%|f<{t7i6X<UEG{X5ouLqKb{B6!@*p'
        b'%UwXs)Ko=iqS0GM#;qF0tqD<C-EH>XiIl{ON?UBE*;^!&6yEN#Q5e|Rq~`3gR9g`RWh%5rmd}y8$z+u?Z89XNgGy1YDYR_Tv5lE#Sj7cCU9Q^rxtl?Yr!ystjZCOZQTuDM$ZX9?Y+}h?YULXtV$`IdR9Bm7=86d{7SvYWmCabKnr|bSlB&eCnn@3L3`w@HH)TdyOa_r;1i~HNQL$}nCfPJnYZ{ngHZ*3NQLR%7%+e&lrlT{hw!&7%wzlP>=DKLHTLxC%#dMl`&bGboqJigjNE*i0#j7zQm~AG;*fR=5*(9wMCfjUewUc167HSNmQYl3yR?Mt!-PCM#onhCulgny0qejfgiA8UBaJ5twVRWEcRhJe($Q6Rgm}^zcuDh6syxX$IY{*ffl*p1IX{l*Pb$U_fE40y|gsEX$MrG`~0k9RarLvaFG$DjzG8$~5K?Pw&H8M#_TN+y#vYG6|tT9_<ZL@04RLV?N$ksM3q?-zDY^k$tnv@MCV>Mt_6iZ7RW|L)Ys7p4c)Feq-)A-JrnGIUj8$R0WNLxj%TG6d7i(s}(TUxt7xXe~9!s+;{mL{~;RX%<B?tA@r5=hF`wq<CxsJ|aguQ8u`>aB515t6iI+6!zNs*2TH%npXtn5?wYHr1J=X&XsKrpi-OB+2J{=NrbiHBpqBD5F@@4MMH5$golM9b$^CtTdZ!g=7gT2DbTzBkwTCs=!sKq{T+s4PseH`uW$PVtj04lsvn-b2F<~ERtA?MT)W#3n9O!B*W*8KYcH3vr%D0P$JQb8&~&hbjaCLSuISk(99bq#8#_OsRlBXpvua|)mpa663j%@n!s9%Y;A3#vV^u}1d53!!i8p2WeUwf7FN};D^p1ZjBWRtzgejgx0>$m*LK{tYQ<?fZPqBGrujB>*;SIp^5oJ`dE8U-Vb)fB);TKp?C4o5R@qvbL|D{`Sd#j3ysF}FEb4b*#L*OAqUy8W=;~94d74d3?KJa-Ol4%;h?J2N%r4TOHP(e~Pt3Np?heT)1;y4INWMIC5(^0hBqD&LHBqlN*VAv(-xOwI5{--^WU$c`k)s1ij7&2qOHpXrjQ4A!3e2y!M@;BY#a3m!?YAK<w68QfetX#SWol@aj3j|$S^V|iUCR7itIKZg<<FQBu$>V@!I1HXL4=OxVDS&xA=EI75Q<6M8eaZkFT&4RJb%UpcphN`7=5-6#H3A4K5U(>HS*I>pPvj~'
        b'd+qQ<6rWiloMHc2RuXlENDokyRsF4C9j2xaqN2+!llHxukKNVMZ~R>~1f)lsSfV}S6YT@oe$R{7egOAQMHNrNEX}$i`@53m)MBHphxuz5pnPi>Fh6NTgZeyU59*SF#h0oN?vuw<Q0*^W>Hi<5R(}xe_p_L)bkz^L{A9}c5~JwZtv^0WVJ2%7KJ67p5oi1EQ8rL)%0j38^|(P{ck6K?lZ>MPUNw>Ux2mnMZIu4o+fLbG$`MIU%LzmfMlw=*?bcdVlyc-n*Us}9c$mSWT1MI{QEXERFeZ(=F;TgwnPX;!a=AiWxneYwZf(h5s!F}u+f$ZMii0a@Wf28vl8TcIi6Y5pNfpj!&8eAGT4u90>0F2}NC8|~P*x%$T3@R+po?2k&2**#ppyVIYBr#-r68LrM6neli71D>-Aa)Nt7zF$`tGFISVJ3FgA_rnh|CC-HX$J;CNn8AN-~kOBvoLj*sPU6nlQJ|b>P!zixob*T-EcsK?y`fq4TcT^S$qRqDf1Ab~z$OF{CupYu(>hT;6s@`t5tySu;fwSfXzFyLe#;28gCcX=F%&G*m=P*o6^kiw0i0?3s}%va<wRG+Jg5#?cW4i33d_%r?cdAu}X3i8DyR#z_f55w&3nO(p)92#i)CV;WgyB^pU<BrT-+S7yMQ7|NP9MAkK_qNPczQ#A|Yw-D4w)O_a{WUWOLLnKjYm8>MnHu&u?ExRoiv8dB7?$TN|X%h=8=UiBzY;87_viOR+g5}a<B4UUuV;U^e844m}Vj)cp6&nzhA%K)>Or<jrkfb&(N=8y)MM07;&(8C2mfTO?$K*V)D}4O(#VDdlrdue1DHcgeX_=C0=G*x9mzg$LlWNS8C^JIQ7Bm*NHYlNPc5Z-*SraL@PV0*0b7tLjT`@GYP{ztkOp|I-#3nTcB8iX&vSS1Zm{T-u`d1Q~$}mgLw1Y|v#>xbwqe-zu7)eZQG-6<iNK(a<NvQ=5q9X$|XwjxpGd}LRovXI&QKqN{jG<YkjiwhjcXq!0?=@uK2HiEL_0=16q_EJ|Ho%tL;%YWcWX6nR7O}R(nvEv48p>)&*@o5StD41SB1m9Fh{u<XNT^zKZEJmQOprwrWKCdV#O}KxC2Bjn3}kbun4u_UGMQ1Zwlxw<5>W^k(F|si$bvFdMIz7|Qxt}xqzaPIqGHJ!HbN;hQfj*E1!l`lv+_AmQ)u|(@7sYNw@IlKfi;<Z_k9kU'
        b'(4qkeF)Z02QBq`V5g3VYEzdDr*^o&v=NeI{X;eiNYK<048zgT^u48SeD+=3IYF5X{b+oZjsx3yfY=y0W#)>Nx8()gKXdyOB+4PNle0EBASIKlCOf+GF^IY3jHZfwYx6U}mGQr*6>ydM%dD})(mXbt*$*r+#Y--q3%b=FaXwxQBM9~srmMm>)s>up$*b@;Er<Y>QL0+4(Y|y0IWYMvWB2cbsxMqrM*wYGak_%=AO(fE(s!Z7kMJ%K;X_8H4P?I2plPF1oG8CprXpkyeMw2C(G)v9c$s;mJG9g4nB!wttF{+zv%1~0184;p_5StP-%t144QMRJlOah*8fC_20#kbQ{&0?aBr@L~Ejbm#YXr$JSC5#&yEf&;mLQ5kQlOkm>#Z+4?VWNvsP@7U|D;lzt!Jy0#GO<;6Tt+5q6$iy~(-v)c(<Ky`pxUI;Mln)rNhCr6AZ;6BFP&YYHnEV&s$r{Q+Dk^oNn;{ywHmf78(NCmHK@_8CblqZ6E$OMLbfzwGHBICqLvEE*-|xOO{}(B88NkuTS<#l%^E9XXsFv-OjSnJq7Al<Mm4n?7AmCJ#i})CZE9v#!9c8P#_~4VTVdFhZ3e`xp>0j6YeZXWHCWiNkeb-kP>ihFTW@XFRD!k|S!m2wGO)^JV5ZHon`&*fB{M=%v8xLsWYv{fm4d0VfTqo@Y-<sXVB2D~jaD^ir{7lWlr$-7END%zTGF#frZp=wP}P(qX=7kE){Pp{XrikXMywV!SdF!kHYy@DlNQoNRB8z}O{)g2iqvG8LYkVJ6wH$f3fnPQtyzjTD;C8YShcaOh}hb-M#igX2%|-+Hqj()q^4u_4ygG9b(>ZwZK&FWs}AP{Y}&GzC9#;S!jwvuur+NaR%Y1PD5$L(v1r<gEgNV^+ZC`{HmNLCRV{3grqsYwY)}Pk*{CVDqK&OnVzA~bYi^rcM>kEQoV0CGjTXZxW;V+$rZfabBLry@kVuV?l|hY-j2mofCRAHfL`c}MXwj@{O&BesR1{-T8)I4xMH4nQ#;Gx=#*(7O#?)59v}0QsgJVY6sK%-`q}3V?GbW1=0g()tHpbN!q_oRa$~8enA#GWd6{0mH%EU>vB^ya&MU!NUY-)|Hm9-R2TUOgij8JOE)XiB&)Jm4oY?^|TQM6`lCX8Cx+ASKzSlTsFt(j|Nv8+^9(NLB(g4nAXh@_I%En>4JOqy!aWgAmAQxu>m%u_2H'
        b'DU`(;g;vVUtj$AX<Q)x~vutYywoJsTjjURWRklT2A+TFWwU)`P8!9oj!A3Q)SWQ%HYSF0D*_DA=S%$5%Wo!vc8ifL#9WYX48%EN$Q)q0qjh4e>SgdVgjZtXZ8%DOVXw^om6m6?fwTzns<i|~@Wipu6wpJ|^f=n|=QB5_A8jTgCv`I2ZFeQSDBxRz}RyCs~ibTlGvRNRq#gf#STPtZqM9maMq%4}G*pjP7w$vt2#DNilCAMoMR*J0JEXvHQ$gVQeN{T2=v1)->(iN7rR#w@2$1FPac%K(W)V4NC(W0?g88MV?jDl@QRTe>5CYn-O#i~;wNW`)!hGjHqGzwCPlO~i&ZDU1aRx3~ynX74RDO*si*^0)bwGpwYF%@bxlW3%DRk00?Y8KU1Y$j1gWoB(grc)J6*rAoNK&%>@WmavJ&83Ai6js|SZL)??6cKD|V%4x#Em|uOSgT2_YKqZDqikwS6$UI=qSlR~Euf=Vt)eq6jTWOuv<ZaUC8CXJwNYDSv4X+1jiR(|7OYzu)u|@TQ)F8T7)hk2)dhkz5m6gOwk;-tsWfC|WTK)?8$@lR8p%>bn^77ts@l^v1!Za!5(RCIilBpJvRei+L}G(N7N|`{QL7p>Sq&Rvv7=a`jAL!FS~0O!OJv$8u^Sr_n6(>JV`SSF#b}TSn9Z>zrXwjMV#Jn3Ht$_p^kTyEuDhJM7Sc4Z8VK7^L>eHmtw9+zQKdF3YAbHBo4w(g(>nBq@?h1Q6dT2{ly0fk!#PE^Hcb_b(v7x@NuVrT)y)_+a;{9QTbkUZ?!B7y)+*6ajf`Ugjg2PQR@seP9@|z`XGJiq+OsPFp^SS)^Zq)0%kBj&l}F7gR{ef?3a^`E<^=4b`;v<55lc+0eog0`7^7-*>urfP)v&FK-rG>!V+z|9K!-a*YsBKFp;E96K*j`CD_Sf{TQ+M(NhFjjSt$a@ZE7o9d~H`OEYxAEV`*l_R@GQPUBQaj+S>B2Xe&hK?!OnS>#HjYiv&Qzoie>k1s)c>EIgrmyg@@Hr8+URivW4FJU`Yz$K%A9k6H>JpEn>sF+8x|tV!Vh!+g47%!(N`q!m=?mM)~$WA@5cnLiVge9jm%%usprw(aK&yI7mhYbZ4_%5%D67nF`!!Z9KYHrRsOC^P(OYfDb=M?b^gxJ?z2VvnA#`J&b_RY9NM<_*N4u>5<6`~LI(|IZpR_rL2usW~4B0*a5qA8+B{'
        b'pxHx2q-183{jR=W>)zCu(8*0oO_pT}NNw?dzi!P6`Wv*(6)A;NEk2}oN;TF}W^ZxJN>at9p^9Tj$)u{26sC!^G^Ajnfl?N26q6%TSlN<fqfnw$QVp?Kw4~VBw3Hi0u+5WbO)@r;UwyYGWh}~qL?T%u44IZbb=2m&S}G#67O5z-5kg6=Vz5>;(`^wOMm90DZE0be6bN96F;+5Iv6DtB#)D~^DlCF(K{g{}QHw!F6xCXqn<|0+;mDAQq!v-BOja?M=T}oP4Y0_@%1QICXwybTrkRiwk`SSrOeEB3u~Je@tceqK)yx73O$MZBW-=`q&PXgljBLv_iG-3SH8RGEj6!B6jV8>+3Phj;sDV;l-IE`3xm0M>YQ~C;ZK&Hu+BPkX77JvGScD;vD@UD8f|yLmOw2@*A|phZOpbNk$iWCUO`W>c)u}C&K+!WXOjau@tZ25-8rC(eZHsD+Yg?6E+Rc{OlT3*s1f)qOYLv)mBV%k@sWwG0Nk}HzV@XLeR-(16VJl-|A}bqAz(td2#<ndHR>q1gV<ePWENfx0RB08PVv5aMHj+e`%56rhV$o@~qfj-pR#~=<SdEKDf{n2ni&{3Z5)(w$DiY9Z6{I5CHKL0oF)fM`*s+O)Y^9{5;@g_BMnyKUi%}+`ws{oUl+4?sHmt#X&GV5vBzrb3p|ukI@0yHtBn^y&#RLp}W-t+pA;Y!?CcR{nAo$35J8$`U=l$|iJA^D?a}(#Aw}qW#l%lp#sURB^Sg6!iEf~S3Vvok<Vl5#iv9(N+#@nv#t@f?Wtc==?6MS`t)sD3d9nOTATE9Qv9v8p4?ckhQ>8$iXz7l@iKkcX~_y5+jKi|7vOZo}fB>(HKf0sompWSP*SP>Mcf<-ylhzN|+{B>V#Z>Ik5{8!sqn5Zojn_#iF$r{+A3e7f($&=*Q_G<9ZhQAl%(e>Vz^1+iNYBg?a@xAl5;gSkLVVNLL?x>2SlXXM(!;|wam~7J+LMknpPj>!ffsA^TMhKA@GSYSVmTLw4=4O&al9a_WeXFK}eT{!eQ}oy0^+;}u_lhVeixCy{q#<I#^tDBY{!@(St@-+=h4_`Mm+SfGbPW3MXdQjuz=xpJ@{<WN2a$(_6%ZdvPg1gZe=-=auUY(im<t7(lCmBWvn%Vlp~NyvN->ENEI!k8-@<injoC<5?{>5z)}(Bvh$#|HCN_*RrIs{-8#1vb5{PLtWJ?=L6f|Nq'
        b'#FddOMY0<xAZXHIu4?Sr=Hb2Fr3TS=d288Zh@#$cG=`&8YLKkcWvs=FY*vk#M#zOC7y={`*o<h_qSiJ{l%*3iZHU5{+F=_N7^u)##X*#$rpVf*6x!ITj8s`GVvA_T!pu=**x1#!BUMGBw1%|-P?HF>QB-VZ5-O#zt(#M3QIwR;OG_HYEr}|PQV~le3dLh;P|Zy&pn@o($@17t+z;2b93jhp2!%-q(`3=9HVCneY+BTtV5&7_+R7S?YeWWsptQ6G+8Ct*h9blgP*RjENTVewDP*aVnSn-=MzUF1Xo~@~YQ+>{v1v8->7q!iBu1lHq7u<m%n@ldfYvCewn*5bvmmC)7Fg0IixMUnY-2+fqR3ey$c15(6qz)Ul9aMaMWRiMCd4Ebh{&>KHiT&`VvQBHTT!!ZY>H(Di6%`N4WTs|Xv=6#sZ2#N6tQb2!z~I?wH7TBQfSFl7}2m>24R_vq>#%}lSCU*8&sy-P-|-%jbckwn6+CeZB;658wl7G*;KYkEvZ$oqBfN_p+%XfH7T`iv098)%vEh5*d=WfSgn+b+hSWt*(BKwqE^dgCdiXmrnMH<(_-0MB}r|vf`c+yw%byTs~c9$s%%2FWLrhCvZF>xl2Nr9(P}o>DlM^K)-qPnwlSo$HKa9)gI1GNZChd}sx53#RyNj5ZH!jX+SU}=OKL+|3vHoo15+zn7}Ua_mfbS2n!K%a(-t)ilv3Mm7R;*ILuR3~<lEa*JXT3jwl&SljU@Tjw<>D^MUAMV1}Lyl%1bjO(XwLGVFH?xHq@<VYHWg-It|vsm9eXB-P*o;uS`ZL)SC$_6Bwf#MWodmTWK?5n8s=-8&a8CCQ2)77_3yDaN12{5ou!D3}t0XCd{b?OJWwqv{kVR*v(!$^?RFX6kXQ1SlW|l$VC=H%*r&Cp$N)DQdS7IWv?~;o{ZFEdWGd7i55I4RY66EX+u(Rm?X`T*5!?#oxBP^UE9snzA*oJe|k{wlJwgIU&>TiEL8z{dc{O<iseS4jWW*dxni?R8^m+sZl8Ib9(O5-trTkd?vhB*SS+8lbg40<*r&Ryw$ciMW{^y3Wr);R#A+jGBEe#fwoSB_+F@fx+iEQ-w#KGLl!&8Lnk2SAZl);P6+|Z1!EH@sOJpsTTS2WF)fUoVw#ge=P4l}gjIFa}G9s0eO}0>$DoRUL2yJNAD9r;Vjk~&{-=A)`l?kz@@%i_&i8&J*Bz{;0'
        b'8R|p&$|$f#5(((iDi7bK^VRG0(jRdvBt(LdW;MS0?P%CYH`M-p)>9Yqw-QS-(X`jsYqLgDtMuEJB;DLrETKYQ*UsJ)xgBarG_9ic{~iOLPRgTXVubgW4`^72B185vf{3kPRv$m*lg(&X*WS}46+f1WKN7KEIA$6XREtX+DIaS4-lX9#BdvFB(){c?Ya=Np#8xUQF|cbE^Ia)<K1bx(_9SY;wo_;PPFrZ2MKegFJ?A89zi;v0AR>&!Y(kp*uH+`K`b!aE?$$^wo^6PiQ`eLDes4V}6pyumR1pzAP(4JO`twT<&9Oo%3u6@qv6&H@2^88=Z5T;RqLxi1GLXrUMQI48OH$27Q(93=HqjtKMYr(fqG?o`EeK?=l}V_w(%3fBZGJUfB1>f&gArn;K}o1$nzb8IQf(2fhL_abHrAf(4zc;$b()q6Fsx>hzMW<<s~ZNSglVcJHrq@kHZ`$gjkPt(UzSV^iy|QvnvztOm5O%QETx~t(iIlax5@8=wAQd9fNMrsji{`ZBwK7^F;Z=fStz!pAXJ#Gsg<d<B-)z<TWv<jiCGFuDYi(gW?0H;G*cpiwl%1zqO@W(YZkUGXw{9h4B46zl=oee0Mtz|rdUm*F)^$~jZs#Lv~9Ez5sMlv1jr<;WJ*n=MIp37t5_<lMOHQ~Y@2Lsn%a$HQU*1KfWR>ow3e)xtYbxp+JL1cu_a}!EhvJcR?)Gwqiq_*VvT~Dflaj-Q*Dh#+YMIKMlFqvV?{-+MT1Z>n;N!cwG<mxR?SRS(Pm<{!n0;5t+r*fODj;?RfA9{qgEP*+P1+>LuG8tR@sWehT4kTYQaj`{a8AXtywL$%EJ|kP%I(a?(yON``l2hfL29VutZ#;_T1Rp=XFK?=QV9CLb94dn>B5kn`*3Y(H#kFRyAy<&0A_1s>}k`*2zU{8j!X&)Nl63Hc+KV4JL|<T8*_?nvJvS+>EulIJOnFNdaN;0*WyG#!%<X|4F~wetmnoutdT#WW_R|LT03m2|+O|VoO1`qSVyX%EqQsY@-UnMo_FvVojPlaze8xMX_o&)ncgDHa4Q#jZ#L&jZutLL<XwCtXiWRRg&8PY9lGJBU4t?8d$YUoWrbbt8Kfvi4lJmH<NibmP%ViJ^lHfOMe`8^O|zA`j5YtOpl$>pKm;3nMRu}jqh=mwxWe*rnaby637`gYbjKX{dVGNB#BlKVgvI@SRb$56b`xXikIGo'
        b'68$#aWuYk7`D>dL)?QnQvMkXRrFU-HmS#+1B^qfW3!3JOK#ZkJAR@Ja_`zqgR9Gr6yiWB<q3$JBw4xmhv$l`y=J;nHDNtCcIs0%>-4lf>{}ie6nq?&|N88#$ogHWDGodyjLep&D%-geAX-2~%8x|>HE#1jR9o-QLAd_I3WYlbo+F`VaSNfM}nBV*S?;1@8lN5<;RY@4uvYIs;6&oa5LQ^Qksy1bdC6f*RJ6BOGY@wvB8Z8u&G>v2|WYtVS)-|Zwip3R;7B-V)(XEXlMX_5El8qKkXxOclmW)=#N`i_rL{PLWma0OOYgwesHMT9N*)}zzs!d6-TA0jYgKb8HG;FMGEvstQ5w#}3t7ywv3sGvut&O78gjzLbQL<UIwHs|iRRoGkHCWayZKN=U+G$Ly41;QAlUgdPG76&9&1oXFjWR77Y^4Sy6`NM9VzwGBYBq>XMv9DUSPf#f)-8zGtIx*G`s(=@pP%E;HX2#7if^v!e%;tnMPQ0-#FU|}5^9SH6l_^Vf0pRUrD+pvAv8=IXw+>KRV0`!rj2A|YATvhY|6nQs)$I;NtulzL`+trYCzhJZCe($#?>k<1}I2ge~)ggmc=yMjYLVS8mkeclNL$l>L5vx3YN*3iGhD-Y*As58Zr?vjKzv(sVz}$T3DHB3ZPKcwx+ZE_QST6n<R!}(rlXgRoa0luu#VTT~^~Ig}vPtjFuw|Q9G^3v;UpD0F<*PBudFbl0`yo8a0iG&?P1{lWe9HiDuSJqiGtOQ)W!mYK^|TlF+g?jD{*Al0$Fnx{8KuC5WRp=il~x_@c&`X(+#Uc9tZQCN@Tdk|mU73M^?u_T4Hif{}k+yKPZxS{TqtWu{1eoQ%r}G)0mKsx6Ar877&AB9c=ZRE4pqEsc_r(M3}%l$cW$D5WKY$*HEzWfew?N@&#@Ac{4tL0XMlMG_XoY?{feT8(6^%UGbXU@;ckQdJt&6kB6$qGb(A$H>mB8)X}55n9_DTBJ)`{LRg=7P1j+iy<j*dmWLJYL%;OZ3Zp8<d%rWu^NjM(@1Up|G!(vv6N88F<8W=VX0zPEwQy=vTbO_DG@d|+^&$s*ob9~Px7|nsZFo<*ECc%O@d)#Qu=aYl^LR+zPTopC@6wOnjo38C@c2l6_SWdMG**wO-NEnGEm0-_1iKbAuN%iU%uQ;FOs@SO=C%o`&`m(7uwvTKkN0^ppr!tTV}FlMU8`MN;HZ!'
        b'7>${u7ATm8vRh<JN}5YZn#x6rHY`@f8jWoh*wq-e3{h<uDJ@b~*xI5t#!Xn%S~f9a#@dRbWivIRX&X_ovnn+uls3g0jZtBm*)s}d88If!EVQ90*-B+&S{LVS$+lS8G@(XJmTb~f=W;EJCc`!<rKCYAB}zqq`rB~DDP*%zEH)@LO)5l-GNVaFC9x*NYe{Ig)Vh@tDSn-ZnU-SzjdXxX0jRSr_P9}4$x)0|1+h{|e~!8k*r>+EXxP>^v8dM3wXtH_XlwrZxT+;K5}HIrM#L6TBSmajNr|u;X33<DfRc!@WFjdoBq#`@GH8V?q$Md5gl#5>i&0jBvR0uoWF#UBQLL0`5^QNkOjxhsyZLibGX#;eqh#5diIQfCsf=bUm<;81Xkf}wlW8cEYBiw5%SMmu{PlW&KV9f(%+zXPK}yV~nS~ib(lN4HBHBo$EZAe+yC#6a83`DVb#yadrSERjY!R$u5k!ojnN3K_?&E2iQfm@4$Zzr8AX%X)vSgq#q>#~k>vA%i8|Q9{6wGNvXd6VZB^rNS(Mn`AU{fk(Mk17F@2<qukfUtC#iTRijzhOe3O6?9ZQXG$>#`#$Xbi|>oQT+BVKNDXkcg5p2!u$XVNy(Ul$gx~!6ar3k|u4<t6OzWo0A#;-(0!3Q&N*gz{#dqW|Cx?G#{n6TWZqTqTLi`*(q5oBE^r}bgSln7#+owMM#lZv5?fet;v=!?$yx*(1<Ohr3o-*MME+rysPVL)pKfn_cgJ%$$4wmTPd?NWtt3aiW+4qVp6cz@8#?NjlN=0Qex*!l_P5WS2H7G$h7Z!IX3*5_A^r&SjsIHWlTjcd)476BTB|mnj6i}zSk4ZvHu%(BZwTB6kf9FNks-Kfvrf6WJ}|+LNrB2n89?{S1r%{>!xBE5sM)-%%z}>0yP+~ovx_a3O_rWDe^iiP_>`6=g(dhxom~6w)UU?HOnDQ8f@QOZH>teTffh3%@U?flwqqTWTjDT(-deUG9pTUF3Bb>_}g8Szx#HO%z)BaG@1XV<cUmR+CEqRKegA(<jexIO^uceT4O~dqXH;ctwxMm8cJ(qK~WgC3IM7i*tE#mE^TzuElnFSX||NLqQ+^lB1~CC%_U{6WEG@lRGS+nDrz*E$XYi2I!om_Y+FT%nv89kvo^GpZAmcI8)}NE(XF%)Q!S)PWg9Oo%8g@1i)AvD%$YX#b+(OcRf`mq#gM2qqNueb(`&nP'
        b'a^|sXQSF2In?1IBV*fpdYs+lpXxOG3MFAEljY+?r>fe3G#_41MhA;YFnzyz!ogXhe<GNPkmbs3@qK<Ve6+(8(BdbtZQIblM)veJQ?x=!M3pUKwXtu#@Hf*&Rp)Ar;n;@i_vQ30EXsJx4j7E*9tu%>cr4fuGXo_hb?W>YuuI?z?%dD*@G5Fidd$qR=1uBwy?lO(jI<`nDwu8uYEZPZJR;_B%*rKJhwwhTpDHIYisi}pb4Mx?lv!>%MT4^?v?&@YUFOFi8DMk8jF=mpQDU!*W(n%7DVm8f58j2yC=W6U1&h_prsL`~^L_wn&3Mk4pEe6>(jA|B5MiDgASTtfw6q00Cn<=c#Y+4aYC6tv7s%FT`8l=swV6@9Uo%%;#rQ0Q{qS8>NLo`iB+L|=1pOc{il$4`r*tAqrCKQboDS}fhr5K|y2?2$aG=?c(YplT%X|qKJ8x)#o)MSyS7L7t$OlcWNn-P;H1js1OGQ~+ihD%ayB1~g!42_L!NivNZWm!s;v9`#h%VrT&mXmFbvKV6}jG|f@Mr2^bie|J_g(kHW!kMa6j9M)g%+i#ELt05il@d18t*MkmR%Wf3P{ReZizLh`gi?~4tM9oYlQL4oHfYEqO$3Z6WQiq|M$)8dF;rlTfr<i|sgfwY;~w5qes(o<t85UX4O%NG!Bj|$qDx6fZE}Zu+pi2KIuc#ArFGU#w_M$<==0u&F5(fg2t-phK`EGBZkBH}6^xGBZ3$EnOr<dawNaP~S}R78AZ9hFtZgDJ%Myl&lQFhJX4axD8&Os(B_t%XGSXp|qijWLNYsT4l4&Q-t>xuQS&g*YWeEs26B>|>tkO!88(|7I$rWs5iJL`=sK(I|8qrj1Y*k`5jj^>vYe`X}+cKgn38b+|YBj4QGO%r0wJCGE9Wl#B!p%cQ$!c}hZtI<7rfdR6ltq(R+oj4aDoTpOG{(iYm8MH8Wi7MqvB=rwo4a#53NtruS8OGjHlebalx;;&R!d_Qv0#d^M$sAsqKuYpH7QUfLX??c)htTXvm+KlOx2rWMYC9iwwX17m9e6lYHBFPEjE%i%M@iZTPDR7CR0JQm5pp6k|?&hw@H%%DJiKoDVAZQT7a1arf8;>sM{tn5sjumWk`{%rT_%7gjCCymc2K-=XL1rxXq#vHmX96M#j+=D->gDHpEqu)u6I$NgGQQq=?dHmTX9?HYCxrB1YN^Qf)?{)+&t~W=657'
        b'wj*f~X0&NhG}*REi%L>zHpwNm6=?#Ew#<~&q(z9W8(<pMC1XahnyZ_mQl$u@qNa_4qM8~IC}vV<*$Ud3HcGaT+BTzFO`)@9(@5A6Hqll##?^~Pt!UC9(6pOmvKv@NYGi7KX(R;=Dg`XeS({{pH8P_XgBa473S~m2mYEx72F6m-Qd=7$-n*MnMJOo-Mv%%^=Wep28yTe})@)!ZS(_%p?&T)bn6vM<F+(DaKZhD5QDm}IOww4fwGkEqkTF>{jY4F^$uw+6$tEk^c3s*|OExNZU5a4I8Ic-N$)SOY3lv{xbWKG@)MB9^hFLNnzUa}7iIQm}VrIf=BT9`Hm@H9=8KR>WXO~G#nqBkPs3h*((nCcV2XA}bEqm9S^XGmxxsX0iMzk7@R=q20%Jy2!fXyUq+TLqiOk~?h5t10z2C_=Yf)b*l2$C!X09f+a!ZT0|?=6s$h3m1MVJ6G=?CgtGw$zXM;nQncLs?-)%=X6I7S_?W)M}|rZLw95)T|T|+iKR<&1H?1g|Q=HHW9HlwyIjht*Ecf1$GJh#dfC2RkAfQm^EzJ=y@`>d2A_~LslI&WiZ*+D=9$MRLerJB~6Q4Z3-DctUOJ;nWPn>)O$BfH7E-jwrMsEt%__5Xcn?;8x?B}l5I-bM$=(JZL*r9Y-rm|+fqrbtX8PCjkZm+nz2L@P|Dha6^vG9p_QZ3x0PJ4Ws6?!vr98-D26jg%1oHWNXu*9>aQxG(W#ain<mMvHDf5MC?rcUSgn;*Y*@yU6GAkT2`NJ<g0Wj0Rt08|$_fg~#bUCvS|rg%&?$_XF^xr%wu;4yf{L(c%z~(_W@9xqNk$Egwn(&16ipg~BnFbv7Bv-2!BS|*T9Z+uMQ9?dYY}a&8wse?%`&SXQ%fcoV$z19(P<>uL^M%|Y>XommL(EErqW57L=z)I%wro0Q>`w<ueht)t*TFGH*s?sr6w9SEL24r*)eU6RT&0_q5`DbQ!5oFEn=B@%yiVk4YZoicDFT(DlM&zqT2@8s%4XE+6`FRqJ-GiHVG`InXQsQ#cDQ;R@)^RG*rVIX%ezpz=>8iG;1aqjbWIOH6m>kLNuVXQWT3dMJBB)yIY#tD5~bTmQ9K<YZkOESy8k#plnLE30ox_6)m<>t*KiimK#%Tl){Z$V<nkQwJC}TZAuzdk~CO}8&;VVrLBz>A*737!B&%1jkbcsMH(%OCdM{3sG=(}N=y-|qijH8'
        b'G}17P#;FN{EUj&eVn)&}n<28A%Go1gBW<-&R>>e^K@?~JjW(5H$ynI6|E9O{w(_lwXx56cS*F%26lpbVZHlx3kkvL~#UT{YQ8H-31s{uRaM~~i$)we)Em2m8nWV{Ws}{5wG-w)O5ln1GP~UR37h08nO-k)nw570Y6J<u$$+1e-pxTDOwYC{-YNV-^jG8J)v>K#PuwzV&NoE$sipm<snN%gLL2ENI)NKYVn%YFHk!md^jRmlkXweomW>I9LQd<@cB?uOuuG;Cgij7iY#w`}XT1;bLs?#lK(OXe%imYvnZ6!o&NvZ<cOEN8FwwRa3+oLs6t)$5tGMgD&QiTnxWU)rURBUZV+Obx)WZ5RkDQJ<Dpw+V)u#j0btW>KTQ9(_Op*9pumSjb1DYDIzV{J7mHA$=p(za5?7?CM6C}jvnqd;a_Mxh!e2r|=V(?*6$jA|0Gt&AvaY*K7#k+fSGn*BA)B^uFatQ!<Un$jCdW>OZhwuDJS$(d^gOj1#7YY>n~MYOXeq{h^0NRo)rZ6%XY2t|zvB+Y{%uoWegw3UlRk(g$Z$tYwtETkA|5oM&NvQ?>(8L^t#Eu%=G6m79;v9<`?Nn1wIXsbqw+D%5=V@Pal8U`{5qZVuwv8jbgQHsW?646pbrZR|#Dw6{mD>BJSV{0b!l*TN~Ho>zBO-W->QMHqm)R7hjqiCdQX%sL~v8rW7o!fHMS}hui$&E!77EKz8EftM|wl>DvHmqdZ6^jOpZDPop#@J!J-Gqe^6_Zmf-MYyVX+p-#tZ1fEge4}eMX`w1EkzoGMHVy?l|^XLTM?|0BoJ1Ov0_NHZIYrOvPO*&q{a=c6kA23QCcXY07)AfESko|8WRyov5K*529%(pEMn2JXrR?GEg>Zq6sXixnll4tn#olajkIVrSlTF!X)vbPF%l_?je#+%8cdrqi)>PA3uKZcsVrj<ksC-GY70?DO>Al{jD%xpHq6pVTT!(e5o~0z5wWQXqP8`LZIH5T7R74OYBfgM(W_%@Mx$(%jiR(`Y;71uY=Q}@lSNu0)s)5~QL$*o3>u0xl8D&Gn#~BzvPmtK3<k``U_{DmBGPJN*uj*7WX)xxQHw?*p#nC^fl>&yMHt$W*)o{1Z5EKDS}>GGu?49aj9G{>QVKF!GLS~bF=(QRcJ69}22>=%S`rAv%_TC$trW;0vZk4+kkOMRO(!~H!on08n?O(#Eg5LAmPMjl'
        b'My#^1ZHUpWnXDGrwW4LLR8&Z)(v6IpMVSa|6%}a7x^22`u||!VW?G8asMV0xDJa2GW=u^ZU<|V(8x<Hc1f;BmQAr_S0~A&^v2BfPV<kq}B9x_OX{3=8DWTnNlQLM_25AD4Ei#0rvKU0L(51A?1VqoL>)i9Fe^=C*C8dWLSga8siE7F~n%F9(wKPZBo1->X*_x@gP?4!cYBFu8+7nhSVxww9Xf#DrD;lp$Tbhlcw#KYh&_$97n5rvAw9Sbkj53N!6KqsqgGiecmc}ut)J%(3D^@gEsw*31hFJze$%rV_hAA~AR8>YcjHE@NqSH)@DYm0n*vOMMgvnHDB#0|wqAE26S~jA_H5##4ixpcbTQ(}T7QtH<wMBgEwkahx$P9#&!*d#nHjSejT-JoznHJp8U`=jf)yid(irpsbutb)PHf=&}GiC{43n&PzqiT}MBvghlNJW7*BPP+L)L1qwk)*6@G(`lPM#)K7vRgEYq9QG$V^kEHHA#YmgJKBQ6GoV3iWt#@VA4zkq|$G9Lco$Fv6Y!)LK0F;lR$vdZH+P}pv@^D+^)?AlT$28$)Qmsh)Y)AYqFIJGK`TZW|XCkDTx_lB$5)$%1N>F<?VS5DQzUu!^?D1QcaRrm@S1WmiuuxEdnVZ#$9w`sxg9rY@?V7DemT$EUc}Kv26Ilk%%z`W6Mpn>185{Wm*F3RbIyJqXmeHsHz*xp4v|GkSM~8k%o5-NvuXewpcI`Ah13#m57nsSfGkj-eznVNj4>n{GAoHYF|0iH<>M6AgojxDlLtrHkBZuyhg*UiwP?d+BP=9X_ne88zo5^HAz8iSt=5<F_NM+NR~Fl$gH7dGHhlD*|v&In^9&635k|enMe}Q1RF~+8jJ+P6q!U~lUpyG{dnYx%8Ld~H8En^Y?vmYB&{h*O*^LOf9*LC!+G2^5Bz6x9``b6K}A*>SlF$VjH=j^W}-Gtv}072LT#*8wxPDl)N0w9OeorfLr~ReLbRJ2#touKHEJqDR*2eUSvF#AL_${7%A--VWW@;;M#&YdYX&e@A~j;$Sdv3&Et6`CNw8HEMv5_5qM{}iD5^HWiZ+WD(NxL`&6SmnsHUx%Mij+m1!GW2gqWt=c}ClC*3qb{Wk$snY*rvN!obWM6gGvnjkOw$vn>i@YMBs7mQ5De7Knw6Z8KOXGK_*^V#YBr!J-t}CERXB4JK%!Hi|VCjbmD*O&KsjB8H18'
        b'2r#0Vpf(jyS~M{cv2BwBA*2Mcwo@A`VL_^j1#H`8V<og`tXpa-*bT8_*s*FPEk@O1tZQW3SlexxwFc3w8j4Lb1en;?kt0#DXs9sBHAadu7^sT2HnCe8h{n`wRBc77g|UN7RBZ;CRB93{Z5wQaQLP5WXxkejHI13Ig3z{!2+&bR%^_OTGb$wpRBVZoVyU9cwX%wq6vi|{NW=ihYiPBCvq&1Tm9=VR3T&drjG7F}q_(2LwkWj8OhvZRT1v*K#b~SqlxizctVOdcDJZ6+NFrhpEM|sC#)}#$F|np$ELtK`#TYb{g(fJb7A9pZ8#1V~O{s_}wwYvR(Hj*-jYX)%n2Dk&(NxH^QiU+JDKb)HET*xk4Ma&A#;DefRHoRpGQ|vtv?;PlqT3Q$Oi?DIWGs{hNhV1{F`%guK+?z~P-!D2MQFvf7>%kFG;NBEMvPk<QBkT(2CW*~6m4Tsv5AySqB2m7Er}$k)s#e}Qi9PYwKFUUGiI@CHo`UpD8-GDN+_dLX-On8lBl&7$}odf1*2k(YK=v<F{((hvSKLOHEdfHQK+J$8Z{eZXw@dAD;lDvh}#q;Leon{1ri#Hl+lDXX0)c2j6_XPX*QyQB*~!I5~ER3CdNp^8Kk2{ByFUrQ8P<PvSAXMCQXAgVv<@d8A*&mMrcNhMuKEAj9`r>Hj+(=0VNGH8Ah6tlw{Lc6A~<?SZM%aH8P?xjTkaTDO5(LYZRJ-DlMaANtD^9ky#=%Sgj;eHkBmCF)4wF5){)iHVug?Ek@Rqwv1Rp%nKUPX)z_Vnl(~TVv^YuVX{UoQpl5H#R(akMI{JJBxF+o5(z1rG6*vuw!p|`5Qvz7vWU%rmYTw8qQOSh5ul+omdzND#%d%;Q5r;*B#q5(#EjD#?(8P0w%FDxqgx1>s8$-YG?l9qAx5o5V9^v>0ud!B6dARMgHWd1MX^#@4APlujX;(fGgczgL=_kzghq^D5Cx+~(M%AmZH<~~AvBa?FbE7Z!o{OQ5;d@GCa8!sm9$2&Q9-J;Wn(EttQkRBAZQ{oVKAhoqg9a-)M_<Rr6|_Sn@kiz7T=xKe4NFv`&`uCy0<AN4XCE1)R72SWf^3p44^YKCczpkB52W#X@tQe5vFM<jcF{6ffX9eW<n;J6w?uy){G?~Y?dXFjL1tgSV8yOvMH#O4J>9-goTAHrh<Cz8p@1i5C6N<!r0p~tZh(h88)Jzw3wJsQBh$`'
        b'$g(7+jWsMA6|yrjjFDp+#>!C<7EH0QqGKos(hd9V^Yh>H@6S6jTL}tgs!LU1s3c~YQzQb-Eej(uDJ_i6GfAYflvyH)NEj40Q)xymWTeQ^kPMqJw8b<HM2Ry<W|B$^0KqAkQK6V4Y)wIwgG8AW(;-GNXsl+lDAt8BS|ymIq||I%SjN#3MY6MMHq>Qipq3W4)eMznw3vdUZJ^jHGD^ypQfU;DD?mmwOGQaRVU?)Wnz5uniME<$jK-+dB`nbzhRCTDwo=I^ii(jYrj2H)lMoPyWs3r6l1R~GMx#kZM1_ec#TGP4pc%2DrI8{bAf!UWCQ+2iQK_b&+Z!8V#x^RMDNFCIaH51vQW}g13AK%7&c-bpvxbz4VQ8vK$rVYnX((vKB}<9^y}3qLzdgMZM%!A=TNaBUEFmgZ$|lB`SV~GPU{a+ue+SQ}&G0fw8J598GZI-!NK#6GnW!p?O_a?uDOoi#TWHHvhG{m4i%B9AHZ~%pLX#p{HU2x-*UG%sG?Z(3t!|ncWy-kJ1X!#=85#5V{byP8vYu1xg25S<aiqDq($_STPp<DfoS9IHL<|%2{Q7C$c7}O(f7ZX|=X?8QF4Ik4-S;A!lc(>v|4(u-@rS4N&zQTmSh7C<9^O8>#_g%4q_)<XqGWAGrqP<hSt&%R0hF3CGh&UQVxZDxXwj&wLeO_~vPlvfDYBRf&0986sLGp4R8}lTQ7E(<R2v$^Y-~lW8&oq`nINoIC6qNaB#=m;uv<l_$!w9LhP0bvqeiqcOBmFVAk@nXHLyz>(<QLQNu0Z8#4#By1k{YhqhyUV#;=WCD9Dh)ipijCNmFcXi3>)|G-$z$Q4o?zn)h)ODxd~Zh?7L6B9RgrSq-CGMkK0D6pbYt2l)4|W<*Xfq{O#+_m57wikcq~@Ev0qQ(4{SK`AJ8urPh}4L7&XcRUXJ*PPJr^PPm=`G8h21VI#1AfO{&ZS&m4v5H1TG+-J*BO>G~Bk!gZoV>!oSPr3Od2&}-(MfC(VxmF{q7_X|F=|mLsK|gm*FF92ca}Hp4sOVp)GBsyy$%&ehPg0;Fy@<_qAp=tJ!7Wqb<3I=#7?#EZ%3oA7+X|+N>H>hCJ-1h0?49s?if1I6fK7Rp`ehVTT!X8TN<J=y|!+QkyMnM1+1D1jf+&1YnS6!n*HU*sM<qnOwEGPB~oT=VKl;~s!=1`NOCIA?)7`_H(E?+k_Z$dOtF-jiIh>2'
        b'q_G(=G|7fZQY!Ab`QG=vaBp?E#hLEgbT-AAHHK|6q}CKs6e9j#&H2u!Ai-6Lykx(9<Gx!CKHc|mkma%(g-<sy5j||gx6>Of?+2vNC{&doi5MyZiz`K9+Qqia)JD-r*{!IG#*Ao~ro|ZyV`Nm*X|pM`(Sp_t%1Ds4qJ<`ru_YF&N~qg3)MCZ477_$uGi^j|h^m@xqShl8v9M^WlA~6QNlCV3n<iw?qgtpGwJeih)Z1Y#n^wxoH55vlQI(jf7%Hnp1e8&08x;{I*0w8VtVxP6rqtSvgvl|jM%c!qV;Ykcu^SbQCc#OeH5vkniZD}K8jVGu$%Uk5G*KwoGSP}@A+?iZWix3JY*J}9*(^;;R1|2@Sg6>lBN3}1swl}(QrRqO5Y1VN#bUNl#ZghQv|21yj0Hs)F{5Op+Dy&1D^Y63DkEsAHkC5PlQyD_lW2<;lUXE+2ttWT5|IszmL#HCh_Iq5NQz|;vl%kfR0gvRv14VECV@z%QZ!~IDNLj-CdeB}DU(nZnWiYVTG3WDu-R)d2(h%v#aOhNHnf<vipJ7dAjYbaD+Fv<(XuHNlw)L!*^@~|DV8XNti_R%#VlEc8B1d#iD<?dmPnA&V$_=zq_!+9Mr=ljW}0jz1tTdlEdZ9WXvzx8)Mkh?R;&p&#;Z_lY-<u?pfXsb)J3Avj7TCGST&6*N|b3x8#OFwgGpNiShSd|7Rb$)&bv&S^5)o$GPG>W#FYya(xTcdZKTnZw3ZpL8%!!h+eV9~>ymc5T^w$@NwC$V+S7B5O&dhbq}55SnMD+`vIvQ_G6vCV3J`2Twk(iSQwl8GCen&UqN8a-TF51&Y6{9}X$dV+S~VLMBT}OVEfmx%B2cWF3T>lS(V#@IV51n+YMQnq32jRZ(9=svsVx|c#L={vjT-=&NiCyEtrUbxV=S^vkRwT#cIg8P78x=W3SkkOO3+m%Q!Iq4N@g->q_I%S(#Fz^Bovfu7(_I%tOaWd#UiX^%=?mTbVKNvFA|E2rc)RqEXG32%ip(|NU<fOQCcl*u|p-PSjsIx*|jk$8%UWZC0Y?lZ6Zo3B25+*k(oiOD;j9FD#f6pq}vs3Vys26TPWFE64@=QVr*L*8YC?#jamsT(UKC#tjwiKg{7v<jA&wuNVbg`G?ry#(G)Tol@=&TsNXES+f=PVN-*h;$~iTl4udFy`)M_rqBww9U1^8@|Ldajc!bfDyR<aXV@)M9'
        b'X|!QPV(zP^QAsV7#*9hM3=uS<<#cb(=#4k=+%hIi(p8B;U+eGJl&pRG-g#}%tQ3UPLbkD3*re4PMkv`cGFY)_lEj-tmP!L+Dlv;2C6RBpTT*DJPRcTtn2^dcwks5X#L<fzZAw~7)YM8tTOw4;Mz(DuX(D7olPqMCjjWZRv|5WM)@5oSpw`nisHoWuwHn(+sL@#1qM2=rYQb%2#vt1k*wI>wAuTdy)RdahRS`yuV2Z?SR3ar!SgdVpWeOIQ6*8GYlQ1M=SeXpkWY$K-RU&B!1eD37q>QFfM3B`5sM<A|L>oq^wkkHzY(k|$q>(h#*&(5{SsF7k)+)xU8jYy6r4q|45eqDmu}P4$(-4?SEiIH}MvG9JX$cW&CdMk#L4>sx7^*Q?GbqH!QM5v_7}|ywn8eF8YLL;S(=Y+7V#N_amMt2wvr?i;VT~q$v7<zkCef)Z5N6D%p;4qUji}ZFN<>Uiq9}ycD4@oRQKp*0Rx(sYA+eTN&`GjUMH?k14MxyXB2lHzELk;@jHrT1jbl_s%p%ZiYEykW-%eE6tdRwaQLtM>6K#!VYS@`H)h3H-V3|#gwG&2F8cl;FNttG8v6QTAXp<Vv5-4LNn<-LLQH--#Rxtq?iZzTdsVSC-W|^{5l!ludG@45hiio2cN@AI0B}ywQYJ`;34Ar992$b0^j7Bp`XqFQrB?`!~K@!ZAHY`d+nV>Btkw&pzZMeR5!fd{$GeZFsFpOhh#-fZCf(;mu(v_1*2w07RgBq09F<A_28Z2T)Bx))GNVHp6RFOq(jdIakOHyW#MKnt0x}!qNH~C$f6E$q#CO?;#Y~5Ok2^Y@ns*DuYY&6O=EZAz5kz@1DJY5HGJ2^#^mO?iF4Z2D*H4<d8QDUT|+ZBr%%n+#3n`RiOv_b+!8bXnwMvZ|D5>bt&TVrb$Flewwwl%1z#a31ou`N+yl5AGVsEu00ZHmP}W(A{BV%V%!nTjIGY#6Ab(GUjMv1p@FvQku0L6IyO6&a?|i)|ICl15D$FcEAkP>T~)sS?(Pn<)tvN*anIX>3|GqfuftMMk4z7|L3L6q%-(GMbE*WWz=_qQM#lZ5tV8G{#0!%50lKri8?qVu>k6N^L0t6h#QKG;CF&5ffy^Nd;s4I-@eAj1UuHsi0)j8|k=|k`R$3kwqpUWNR@Q7^YM*ic*6l853$^ic>8~XxmSxVwP4TZDgoKlG__t(N-;D)KRv^'
        b'D<xtpG?Fy4R#p{>F)S-cnvzUplCiQuFeGC^ky0kXwJeN8n1N$R%3w+)P)!OcN`$5N*ET6jMiLE1iJ7G&*=CxIBFZ#YHW?cPC}L@)EZJnF(P@}uh@mkBNsXdHQI;UkjRZ+6WYs3E6`-PvMI?mE%+iErVPuHXG?_G!vNS<MQle!liY7!sP>KN)3>H}>lWK}9Vhw=Akz$I?6p)RjN~J)XO_Zh*VgH?Rp+pua*xHQDl1UInnW-^~MM&6+Ai-)Pg2qV-!A2-BS~im#Mu^dkCW$s?C^Qv`F;vW&nrjp$m}o$Nn!i?E5v*wi)^15jfr$n*m3DNM6GqWPVzIJFvrK@n$&|w~O;NO;lXbSOw6iraSy(?UheH;$w%E0U*|V*IMik0pH54U{ENWRvYgTN<mTY-2&RLYeP}H@I%*~S~OH%ps-ga(G>9Iz2g)&l5+KOyd&D1Gmp(7N@j9O(eCYmZa#Dbb@3nb9LsnVN8sg1Xbt)%E}&@t45ZPwY=VwhESfVM`{Y6{wlR?|(DCh55aV<ocFY^K`A37aM=tZ1q#(W6O|OvckgXrpA?Z5Z0yRTdDfjazCPOwrdG-Td~ou2_v*Y-<%81dy891z0G>MrO#SzFUeytvpO$l$J0}N(uutY^o|S!qX)M$qH5$0)mn)N%EP1#@k3TS+gkA+fd2@s5N4ZnN3-hw#}uDs!Gfnwr?gmDp;+yDJY3(o9}X&AtP<RMyrx-swC8!GaHvKo3dM0XLfci6pP!fG;g*$8&uc1{+3lQU{$m=sw|?c!m=u@g(jMQxwdvdzH6tuvRhk4d%3K%+DS=8`s{W>i`#!wZx+n7tx>kLn<ETpEL#xD*XgS1sKQaD`&=24n*QC^shW#yjJ63OHcV1P%t)pgQDn4Ap)kajRACydMl_YZ+lyh6QhCj&gC#O)i$*CiDnW>=<hhC{vKB<k3nij7$cZNI<uhvq7A%_xASjUbg{=1|<)Ic;O-za^GhFnyl|aoUFo<S0v01ZC-Eu~a8)r?}q`cPUnkAB?(wNwaEgY@e`0cn>F{O;MnoUS<bu?)VQba*~ZMv4FhT2euWMui*OAL^twmv_nnkp$Flva>Xdu`SwTTx|&WzHQAhU%NHwkfw;XF*o6rL<KX;b8h}a>$T(K)AtT7KId2^tpM7m5T|VX^Mu|mif4+-RC%dyZXX{3`K$ZWlyM7hqm8+-Ose1G9GECo7Ms=EuynDaroiM'
        b'$fN&l%&b;VWUK@hQY9uqANT*yUftjC*KL+CU&7|48Z3lU7^rjj-_Orl)RW$F3O{QOEOojfN@&z$C9_IYv|rcn-oS~J%!oAef%)UU&A*u5|Bs%!Y5~luh(Q)0^|AQUX?znVB8{@yqQ#~qjiU-MOd2*dGBvl~cFhfFHql{CkB;+I(`ht)_gPC|ujK%!3JQ!c_V<cSz?Ubip3Kb)?E;+7;rnTXH_91K*y1nCJy>>rd)=_K@|eu25{*7ug0Iee@g$3;|Ck;@s+ySp9obY#_~jvLDJnyLe)_%Le_pO$yP|9hKYenRUb}XaL86hE(3PPvZ;nw>w4v_0#=>A(tEF7Aq?S=CcX4l>(4is!7Ts7iiy9h#g?4ZF-HO-=B^fk`Kkxl}eLvsd->{lZ6lk%d6q_auOAKVJP%J7jXe3O(eXfxtGNTljla<Tq%WeB{Gv{5JdFJ-va}Jz6+Uca3fUn`JrBp-~NU=sKOJi)yUe|wTul4i3E8r28G+SufLZcNYmCm<szkhbuwf|jRmPlG8ngscGPG7%rSww0@8%^g-Y;E-FSYEp7?%6AJh+nqjUynUuVe<QjM{pk<rpllyEJcUa2}C|0-?#5LlW*qwJk;C$m{;!~%<6pG-#u<mi2Z3l@z?#e9kzZo5D;V*L0N5!Mg^q><*t?cUA-cRi~4mjRW9i4KeRXx<<lEyYpmV90GzPQnWwr6!DA0P1(V%v0X#iD_fPFK{lB00key_nqOCqzCMJ38U#=P%g{MbSXx0BY#etYqSv*j`rWaDGih#wDg{P^WcLM|!)Uk>P9~{Pq$z?oJpeQeo2Q&jxKG6OR(-sRSCmr9!;r7FDzwfvP3Auk6f3HgeMDGZRKh-nyw9b2Be_yMQ=c)`4SY%eVF@7!ZAI(Vll!vdi_mX&t+}-6i@XSB&^^<sC1UoPkK8NqJW8R&!m;1b@r?v8VHasLA6t<J5X}Ba_%U|Uuh~{>h%kC62uRQ%uspqd4+u(j@KBw?|WbY_>`}iEtyu7r+mI_2jq!a;5eKAlqve`&}@9FgS>mn)<L`6K(iAyScJ04wMu3y2+A>;2X@q#RB9V=mjIxCxXclz$n(sao9r)#><=>vHD+=_JHZF3I1-K-0b{K#w_UeM%4T@XJDm<jYt_qnGCq1Ky92!bM((*UW8T_&~}s}fk%rS#Q`yUVc^0a(E@K!4+ruRBc50i;5S6o=AJ(q)Iz79Om)f9o98'
        b'L-5dK4_IPr0M>pw@sm<n`({k7D=R^TEThI)prGoZ?MxV~=EV8&^6SLcb#W%lD5AzrSXg3EZP>g1YXx~vjOn7unNK!mPZosmz)%(*$*_8+gET2nuZ|Ae2&S^5WJ?yMKi8OOI*mE01QQ3ZHY5H1_YMm>EeAD=`?S<M#XVa4ZIUrWf`W7E;(Vp}wTiG}BkS|9qCXZ{271}(<UxS3`M+#BLL5NoQHSBed)o=d9W(O!@%PZ|8RC`<Ve;3?R3gC=EEHMrflv3-0p;nPFoJ<Nlj)ET(oQlGf0%I$t%})yu0O?}`j20((<QC6r_`c}1q5U=)qs|r$=HlZN+xgZ-~3+xrO}^#57%9wabnMwR{B!<a~|zc7%>r0P!Wku-3?^+%Ccpli406t+H0B8L+O_kk_tv4*Yu!6Aiba!gZ+MCf^E9k$TKXITR^P!lvNcQ@tykh%$0vl%O=*6!4Z%J3=FMjvP~8KB|uZpiw&%jr1=<B76`>9zs)NkyhFV_-nq^*X}h{a$T!Bm-ckDQrapDZCYl1Ix^Brf2&)zkkIph957&DHMk5!yV#W0<`TY6gW-}z%DoT+ei8uRQG>T(I_m$ag{dX2t5}bC-{_W(+{Pk_bth(&fBx+LmJ7ue76S(b%y4^;NlVGw~*k+W3yK}TfPQ6}9r<T}q5>1Us69PpeDI-~sO&dx^-xXIj#YUqbt+KIAm9VTR-EH4H9FaAM-dm=xEy*$!7yDe-+j7k{^xK%0n26DhsY1K17?nyaWk%KmWYQ*gbv2T-mW{M*)kK|UXILqy&1tJMC}PP{W;GjY5mB+VCagt@+iY!XZ5*y+MT)VeNXlf$MzV&|VyvqcTS6}Dr2Fr=x1$<jnVR=oZF1H%MYT0dbYpVbvkT`ADobruY9twoQu=MR&5IZI?yOcaQ5iJCX<ApC_VWC8=TktbtW6D6)>3S(s+sS0X#q`zW@7(W5k6VsVgd0A{JDfHAryobC^4f76m7ps?UKr0r){sD(i?3QT6?wGYgo1|YBkNbD7H4Y#?^CMT)Lza0NZ1=U=;--#RfPTWzRE4L)mNmy5{?&y1Q{}39)Q7lo={2e!FX`6-B0I7|kN2(<wAsN;DE%W|J^%BGRbQl1xcPQI#7=`t8Yb?TxZiEsYkW){-eUF;ozck~1<%l%-HxufE&HnnO_tnqtb6QVC@{orQ1CI8u~LL|TZIq>}X=MJ2LXlq69~YBdx6_rH#R'
        b'aq{xtp5q$IXr!!c$ty<NGf`EwK-iXIHcC~sBwp1Gf}N#pREuB|hErifZL2dSL6q30%%DY*ii=`|#f;S@i*81(zZ$LUEw*52%Ph?>sW$HGZ0_ZmZ5u!{YgJX+?MiG)*-+XFm$eDnh}l(1>ri$?wkp_E+HE%0&8jBbZEYDAmWWGjsWzo%ZCRB;v8xgZHf)kw$)d?-8nLpC6H8G^Qw>>(6u?t9Rk3V?WS^bd+fc2G+x&dw$&DtIQc062wcX5ZErNz+4U)#$BAZwhTS{9%m91MUYf-G&$^{B-hRV{$8&YOlBwK7YrrOoA8wG4ZTLQLKwY4?^*x80PHrTDCC249@MTItHHXo^*+a642C}U}Dsj{##TVjU6Sdp@^w%VFh#?%69Rc*4c*pS&8wXdI^2J#HjH3Ar-GHBFfiI&s&wbp{oR?#*IHl?#_v~6ujfwF5Fw8L5~5w)~!yy-<L6s4u4*;3gyL2N444XLH5#h}=v#wr*@WhzEmiqW;UEu%&Y8yG`vQW&gRH55iH7RJ<Qswy;5CIX9LDlt-8O-U9IiTdlLrL{<#Y|WyIwkd+P!i_9zTQ(_DF{Mn}nOT%p+Y;MWDhS$5ZApV$Xxhc7+}hkqD`M1DiX>7&6Ga<oBPj`KlA9F@K$5~sQYI(_X(1-c85DpcT1cRyBxutLgGyO_yJXm?u||bF-I{`(#S^g>Xop%|k*!s16x7&>CRCLsl+q-cOpzO7Ra;|L*0HcQBCBOpY!yv~E7i8wHLFI%Ra#7BHKRyLvbMv{=4`E5S+ts)W>pzsd%D1s(+t)Ul0WL>TD57Jnwdu1Gwp43+P;O&2}2DOG`-zwi&DP3mc$tMT+%Wdf45Btl{7&O@psp2r8jpb5X)GurMFj|CGO^lm`nY3=aq7yNlG(9G9(r?zkUCU%{RW?%gK{Urkmf6-;MS4sH?38GzPIrNus%2P5$R96B_@HNcilKA+le#^Z34QjLI~rwVqD*x=f;y?%kI+3db=I+i>vI%ttu%PV}i5kGpwbT<B9a;!K_AnK$LCiC7gCowCGcuo;tIZo9go14f$VbG6qi{m#E%S6)rroQO1JpX;unHGTEEh<tFdf|;vOSfcv=CJm+ZXz!WR-ZLr>%suIYC-ChhY*A#8Hcb{JV;C`25ApWI`@vO_eee0D5r2m#@Z(8|G>DO!i!&*<ilsKOZHxvfZ`#*13XCyr6k5f<p0{Z>DJ_#&(IQv#'
        b'-4?_&YHa>)*2yg%`*y#l8`~6lbks^nq~G<|X=WG$V!{$_td_r?=|eMZt+AThRQ>4}VJ(f3O{URhXsxtuR8_VkW@bf2whEI5VoGFan{BB^qcassC4dxaY^K1au@Y>9YHhSu$rBY3Xqr@1QzV4bWh7b>O{lck%M#MXiYbN^HrlHiv9W56C9$+?GT7BbMxnNmwJ@PZTG)~xW<ovIu4@!+8bY+ocWa{-`dv<!GZ{_gyO(BLQA;RlV@bw>?orZMS0R~tU-`}P(~q8XpUo>K#+G-Nbt-_!7dx{`i*$Bxd7PG_nzOBPlSJDl%(fJV&w9O<D;pY%2toVrFD9WWNt7m|M3gNX8Z<S8jY&zAY%!S4h(=6onv+!6k%;A6r75|&AY7ex=S!NoS(`vcL<?bK5EgBgWTxecML|SZBN-58+9Cd4<&1)Lg|rH=W#>vFi)KykxQN+{`dx!I$*8takd_cEn9QWnUEJ=w{@2p<v90}`iW~2)kq!D@_iSS!LKz}bg?(<fOpws`cHx0ohzbh7tE|Q+*04ba+|FR8?!zZXHhQHx4p?W~y^dQKH3%`UD|T&VHLhz{`foL_IlH<-%*95zS10Fc<*_1V`PStO(Li*rne(fO1~y{Js555sS0?k7GJ)lTl&Py_t&%H5#HMI!KcCloes<$r+!{@Wes^t1%L>ZbM2%XuffR%cHi|8hkjgye2346uUY#9xLqifVV#H#>Kw?7KUr_tnA35fEn!OBjzkTtqAj(oBGMY$MKV8WYO!J9GP>7H8=*XrrjVz+lemBp1-87L*mLl}I47LJ|bDEH}oaAB}VJoF{tCt}=w@I;4L%W(tzrUJpps9@Y!9F#K0Z9ZwjD)Qgftn`Q`0wfJOqL^m(ynHhBuxm6&)06IF-Rper880yu|KX|)gk8*B50toMx@`r=iAw~jg>d?+?XsB*|DTUf43R7X@4uFV%+D`cHf-qnl>3W5fnlCZP8>QtSH17C$zpaM2AwB_vV4QX{nBUY(*bfdEws<oPs~whoWr3SF~p|w0CtYcR3|}Ez8?(mX@MZ4{YnK<77~i5p$WCWpe3A(g_e~XxX=~cCSrCV`4vU^Ktapiw$Ks_UI%<4@Qh+85npSe|Fr^(q!HF)#0SUHe!}F24h$ByCi8(ubt|XV`3tW_1)~;bk`6}Gt0*X6kl56QHuVUbpz(!GNO!#pwG>vO3sssuZLnV`)DzX)34ukuT8gm'
        b'w~!`6v4^hcGT%$2Yv<2;cN>)*-4P}V^7p!miegzL*_2*idi7|qc}13`j5@SEkP5^|^<~OP+KSk<lGzQhGOdZbsoG^`&0}juGFrnHqOpXjnktT6DowH$HpytB-^%GU8KxS_SuzDAN-YC5M2s5+DNSit(>s%V?%5@a&gw$KDO>M+^X24IX4=}S+ArfGc9zIn1^n?Yn<-I5K}uM*i)tB}Q(F|&MNu|Q3n&&=w#K$*EVEl|l4{k8g8AIg{Pla%ZG^R}1cZ%j7$C&9`ER#yEEp_MD+%CC<nKzq$K5iDh{$(N@pYm^WME;nBlXu}DDL7)q+>FIpvKgiWNiVl5hP^MlSamZZEawd#EoLMP`0YAsy33^gJ3GwsI8)nSW>05g;Ll}s;JsfzF8{mMHRFqY%11`sMAbno8zLzsy5qIV{1vRwv%jBMMTAsv8pU$il&=QFQ1*R_T3Baj+$)>ZA8|aLafDvlF}ta_nccqjZ-4FjY!R8wKkMfM%el3=e4q1Hd5I`WTvu3Fq1PW?X$OYlXcgf(%8n;Q)HuLt*HjFC~b|Yg>9ITWJpo928EQw*)>Kg#z~s}IFQUs|6STPDYnwT9Yt+ZSShg?m9@V&E!=f#wuD036`G7vo9)n1D6DOw*2QSr#Ua_s&p9Sf{r7!!uGt98**2L8B%2TG->=`kSJL-xs2P)FN0hI({Moqy8S6$Y0Z|T6qA{XWk+U=1T^bsq-<{s>GRDo3r{d;b>+1IZ$F&k*j0Ou9A>vhweEn{owknMNZXu6RLXia(pHf(V7B*31>U?2SAjA9O<IgAepXWsgr}EK+VyLiDnM{jG6&i+!Lt*{<ah>0$-n0KZf{6lQ5;U<Up}(HtRkQe?X422`8R|AuX(>#jL}epsNU&$;Yqg1(S~P(y8)Y!XZG|YJjLnMLqgW4}y07WYYKvo7wYGVqbWlZ%NoyJ`wXHU-l+;+0{I1@&WY;nwu>{IwF{3D-JBXz!8M2Wp@wteyG-Z1~GHb>KN5a^mtmS){wv`1&3Jg`YRVK9KVuFGhL-dgK(5Y{370`XK-X^q?ySG~!+Vb0!(4?gp-+jhthC(BLb<gql>%&yHrEXghP^QY3Dk)!XD44OVTNF|cyRIyus$~_;a-uC2oi`;V&ek;AZ>O5`LgTqbHd7xxb$V?r4JrN?Y?&+(rjpGBqST~DlPHZFNXIqP8boEJux*1C8Z!_QT4|^?iu&(0dOzA!'
        b'Q3PLfDuTgJ4PwQ9JGk-pKYcI#vZ3viVhlx!v3~x)pTBqz>ojZ`K&2xu?Z&xO)TU`D!F&7mzuNv4zM6<EvRJ41%7BbK{j8V_1%%hpfjOaTMyQ#S6-lz0WRath#8dM2|F@?lBlSBU^JiA3B`ONRneMrSpB1`oMyWPrN`ETz&4|T5`m5*hLoh}9N&=ldGkx*?ZgRp^f`HW)v9y?y(20>PhzXiX=j~V8i{iDDRGSQxFjR;sQKZaDVAD{*gI`_3%@UHvz+poHl?YOqmLvY1K6hXs(Ng<#RGN%la^>#r?{(L9w;3SBgbhK7Y*I93Au=!Ww@dxGlTE2gEhdJEGGQ<w70uML0%IDPff&W8q|+iN_PbXpuh;SG)>6$6(&W<E*(w;pQIwRWJFoq#*p!u@%c9w`M#)N=MJXfpw(o}=wU#H=Np)*PK2V|E4`(Y5SV3z2C4i#DLHxdZ)NB+}y6Ht5&2f_c{jM+Dk+!2otYcf%-G4RQj^`)N&WW-@+N8GBtg99RNoqDGT1_-tCfwD_Sf~Lt6<Rg5s%^HWGbq_i*{CQYOJG0DHtDHCg(+13S13pgMNvrEFR#~a;zgS@2}C4~8k1EijI6X27vAZWjID|@QI%V5nwvI6HdX^uNgC9VwFtGMmc$aa4JKn#W)+yNn5N2$YBX&!G#gq?V%n`hW~Ccq%SaT>M*nuMgviXWp?@yYn*O_yRby>!48{Ie^6`xY3825%ZW{Y?zg=9CX&H@@zSVqQ2FopjNw7mTHSyc~yUuYdKDatqHDhXRfwcy;wXzZ#OKW|#xm03`7HKgNh_OgWQpz(dZEdlvM9`!uk*%v%f19tb-`_U(Lr}EI{PwugL~K{vl%b}gLIsSOO-8)u_;AFV_M##+r?%NdV5j2VtfIhCL>kGlwMLnF%N8U}V{F>CX4SJRFf|4#s7<x8t+A5F&fHckXxqxw(xRLGE3BD@lnkEh|DLV-Tg|AWOtPj^87bFl@A2I%QKZ^ZHRZWdjlUaql(uX;ui;*pkkdv&(PL?v%+W;`yN#w%nYO}KHH?_9?S!~ncYVsButt4KPE{)f5X%a)Y$e$WWd)?2-ISt}HGOwB{@**;SLbl1)=;$?ji}Q#GX|2((X5sXDXf-^noUdiamwMJopgRWjcF+{Au1Ch%O$Q?X3<5VmdqIdM8OIcO@)}u(Uei7i6NMpOq3c@5kR-p+j2;;q+aWqe&0P^kQkgw-$dFK'
        b'qOmPF!y<lYepTkZ6kj^#jD7Xgr3RA}nL>zd_uWhw{~g!T=7_#iS0uvycb*d)rnsWojbmz)X-Kv&^EJa**hws!%*!;$)M}Y+lVG7qGTOyj-z~dF#J1Ko{H|oi+AV0XR<Kd;_IBPTwM|&2%|#mu+hzBItj)53t(z1!+Ca@p8K}i$Q)b0h&9yUTB-qN$rKrs#QyFN<HpcGkZBN^{X2~ldmXM97&gmG+QCHjaufLY<t*EmXcM)>wj5eYleRBF=9!)i@k-2tS#?%CcTEAVuFCPC};%T>r0SQ?M0@$N#ZL~?XN>xZ2VQO0>2C4-Vm%n^?$tjX-Sge{_Qf!DzF(ydvy4n({B1tw_G`F^Gw_6fBxXBrkKX{#EX>Dz7{A02A9og4qIcT;mwkob}ngN+Mu-dg{Wv{>Ao*yCB$e5(I786mW{I_%U|2}UoE{qz#Q*fGQ{r6}6t@-P+ST!5tTZH(r$x3~=MA@P#e|^hoY=t!06Df*ROf-ybMxlm@ODVSf^>k;~Ib@k9+jWIzD$1t&ZWc)HZtibpcp^ugoi#~GrBnPb_VRD`)!3K1<}5JO6{<wM_k+T0t(2M|gFNdZP*El`G@&o2_xDMpj3Y{0yRcD_M5#Xd>kVX-Y?zu$BPp^*ENeuJMq0nUFTD0`f<rW^{dZ9^$@Gh%MHVP)ZL(EDX|Tp=WTM)|Xx7;^v8`yMTEP|NblAqUT8m%9mc_QehShUc5;d(Eg;v2@#a6<m)HW4ttZZvlinP-(4Yt)WD!Nx@Z;P#{iSFf$8nR!@rZ%rPDvWJuDh;WXqiCYVM$wZ-m(F)w=D&yVx2d#aXe6>!p;IPo{9587O^U6f2^AX}j7CzZl1hmmOFz`ePbowv>5^0tkz^5AYF+H=!eJR&MUv5G-_Q5=r4;>KhN9IZWg3s`xaGQ=6lg8E*`yS-v20cbW}=Gx?x_A1<>DJteZQ*r>Gb%W)zN0fl9)z^_3rhH30F1JQ$%A)uD4A_dAQ_~uZj6@p7toF2`ly81elGYBxF&UcRTu*v}`r3Z5XP>tXpbU*sM!t)K(>Z<B(#QY^_^rrdBACq{>p8El-`X*(J75*L44xy4umAv7<m*#+W2QW=yP^lFBqmXiIJSWGX@Uq=kthh=+E<e7PhHscv+npwYEPv3_>%&*!$hG+5f2{@wH4w%g5arjZhweK}jDe4b&lZAvU8$t6lh{Oxiun^IPSsts9YvVL2j{O*Z='
        b'#N+33s#8fanJFzsutD)$fmZV5jbyw#bPC%j#A*{$HI1xmZ5q_1N^J>NV31aj*v8f@Y^5fdXe=cUcL<`e4sM^+=#8>l7_cTyMJbC>YGo0PjrQrS-PV~#LPVgS+0cIbwSR8w{9V->e%h{Skp|k05|tR(v{>70Cb3e6`>yScY=L9-*JzBB`>uZzsAWm5{u^z;Hvav)Xw{}$Nl?wPMU4f&r!U)@XlQ6+G>~j#7>sHpkL6u9O;!8uMc+MnVwtfU5hh+=J<~-#U2d}yMFy1CNV7F->B5_vh-jFN%d<(U5a0LRwGjr5nW)CzZa3QI>#mxKHVv>^QWHpGvnxII>hi2_PMU(WQW3ORwIulMPdgh$XHU;o<Y?H%7O8J`<@~v%#imslpsy{;GF{!Vq%F=HWGq%$DW}t`!*r&FM#(Ty)3sc;cW9EgVIKv%>%H!@MHNMfBE`R!xwXC5Xf}<L7^6|NQ5v==t@zgEjjxZjx0cbb*7iM$wp17@){59#%O$2-BNP^t$wehalC4J7h_SZCC5;<o)f!PZn_SkSwk<+hv>R!g6lydYOC^;VTDD}2tQK1+(v*uv+D%kaTC5g{iZV(|Q#O-i#75MKwkb?mDX5InXvK*%piyMa8ipd8P?FOG^P<FRVpa`Bsw-n*OJ!SGkt<@_Y-ZYpYTFgEM%sZ`R-;9%%Gn~J5{5{qnAAzOQHly`3fh{DMOzXk#cdU15V1_G+bI25<*=-#8!CW`F>GsFXsjBfghWwnp;>`RHpbbuOIX+?ty^m(YbL~$)~$rhY-|LrksBeb(`b^ZhOLuqY*iJDXxmycS~kREX+@^lBFiKVMWby|uvEyiBW+0<OBAI{k~U3Jd~Q<<OtBJW2#ZpaDk6++M%4x>n5M!_ut+O5+Ko|Si)$HWV-jghXf-y~hKmI)B|x)G#@5Y(!xfU!YSfz3Y*dp}Osy8QDX?0|%5AG*NebH<n`>JLC9#d7*xOc8*wk8rS+cWB64;W0iDt<uwQQzP$}<*Ltz#P`&7y3^t+i$;ijk`((Y32g)|O?VV?=9cHIi&CrLb1TYSp#2OBRx-sK^*fGG&>Twkjh9qiWepWihp3Sgna|MpiIUEt_IY+M6k@Y7&XE(#2{vH5C+C)XZ#=N<%DDHcg?WqeEE<C9y2iqpX!Qw9;a*tTc>8TPR6cirW+lBw4Xpl*OvZh}2RVHZht;!I7Dywl*z`5Q$?1%88hSnM7@B'
        b'O4iKP7TPUaCaJR-nwhpKBT`~46{(pqi)?Edf+!)TCAEsgrGnd1hOM(CrqzO-FzpL7QBqbY*`~5-Hi{t@BDAfxrHVBsnru|2P{T?rmJ-S&maNL!AkAASD{Zv1WZ2t75>UalDOHr4B($1REgB6Pk~CndgH&i!B$8-|!4Z>XCcZZ%GYF-rO{*bhD=lJzjfyg8)r?hQ#Zyfb6v+`qF`AQNC|hZk)NQQD%z-E~H8xQrP$to_SZyUjs7oj+^K`2;iz#U{BveR>V$f+B3TZ~AEg3C>HDaq4ib*nUjTTKwGcwsK2GJ(@*5ffzgefYCF-((Wk`UHpn$-bQLsb~fHYqI0WkHpVfWlF+l(kC~8yO0dF{Z{$l2Ik1#-uEQ36^3eQBe$0ENocGWK5H6#8yq2Nn+4cFcu_{WQ33mSrS;&Nu)NIjW)nz4AC1j%(gX)YZ}3gv0FqjTV#=Ksj)1?s{)BxHmq%`ji}g)v7;3kn?)&@YBtcDRLgCs)JWSgNv*Z0%VDcpwi4N}t%Aj>)+%PBNw&pBYZi?qjL8{6np-JGl(a=fQqb6um~Cp?P^#G^MXPNoRxoW)YT9XyrlC!XLXz7ymY}kxW=b)cNgE~&CX&#WiIJ$a8mwB4t&0?BirFo(Z5stf3{*)7YK@pwYZVs6nJsCmn;RNh(_03z#Wjg&+Y@H6vl|g;Muj0+m7v%oOtmGlTUmx^Vi~fDt+Y}Vg|r4zM#5&AEg0CfjTYFdHmylx4W)&n3fYRv6`HbGi(;XgjjcsnV$xe%6q^%dwl$Hm+FM4@q^lJymdv9SwgyluWLp$lL9$a>TFY!<YYno7+f_4As%@)8Sg6*GSxszfY=v0bHCBzWu_PMCsH;V=Evib{Ra+F;YfYk7%86@L7ST4S8(D3oHjQYC*-<kyD`iEkr6e?IM$N2ZEgLYwqiQXaXsS$FlEtkfWi~0RGO(zv87wlk%Gkv=#!CpZ4Yt~gR*7VrLrB8N4VsCqYX&y8Vl9&fDOQSV#z@S{+icc?t(Mek%C@N3wp$?B3Kf{DZK;$~ZCNZR+KsA<V_4QGw#L;(w#jS_Oso=C+JZ@9YfKE-qfH4-rfAkJvQdagtucjJA~h6kv28^gYACYJP@1%rgd(aLnP9OROjVN+YF05DMU!Z=F{MTl+aztHW>FcY(WYulQEDioL5d=x#>us#5|%9#loVQJCZRUQEu(B(V^Kw`6}BT=8l>8y+Sv_8'
        b'w30!#)-1&`wlPAsqeY~}V8v}ks*S4}gwYaNG-Ftjt4U*Mw#luqV`FVeYi*+jv13~nsGzAOwPPu>7O_IKRT~!3R>@>2(rp&eMvDcF6^mAhESU|Bq{XqVSk<VASdxX5L==W3!&sE0(P*}^Ce&@V#A=Kcg*H-*tlMg0SXR}I3AI#PY!qnNv05mZD$QGJ+hb)hn5?N=18Ng(hT9cuGQ~C#tXVeGHD;`B8%BhTrjU?ZQqpTmR6qu86`M*-lA$I@gF+%qZBe!?W)ewBNs0}rG$~PJnSzM0YNDdlmNb-QhT9r7LTIEl2ANx8!flj_O^E|c)-j71s~c^oG!`o{M2cpKn#x)hYHc-aRMw#cpwklD6h*N_X`)&(W<+U26jL;4h_MYL6l!Rhu_H#PjUuryOr{Ys#?c~_vjC(Sq?=5!Xf)X>NV3W$Dw0XGv6YOAEgKO<MX^*E)XlYx1p)~g4YZclO4zGL(V8-1He+ULFv&EQu^N+Q7{<m-18j|H6ecyID2X!4O^uRZl%mS9C6<B=#*;EK%q>zf%NuHuBN)|`qZ*X51~$gbw$X^&QCcyBC1k2i8*PoY(He?Pku9v5X4_)h6;Y}P*-e9LNw6(xR?4i~T8mo6lSNxXCL>#9qZq}C*_BK*RBJ^RH3U>`v9*mD*_w={V^+YdVvUunZ59=_tSeI$wl!g^6xB(!QU<XYv9>EFrUtTRlCs4lm@%R#sJ2S5Rf`r4rdr0(l3K)S$)HMREvU3w)LJ0aTSms#i)6Mc44Sk7Ry0YIXxhbXiY;0qHm!?6DUBE_6|G6DMmDxJB!<*v+Yv@6)kSQxD`BxV*p_0mB{r&x(X?w8+9=y>XtZG<v~7TkL6HD0X(bI5Ol5{eu^Pk^HjOh?iZ!fK(T3EU1}sIfqZO2s6^&z1QL2iKutv7hj8ia{&7@-}4J<UWvm$2L%EfBRWo))$ix6#$TC`hat!$!9R?SUWu&uHtQkjuyOtLhrXxUn3qik#nDk-2^LZXE>W+P%GN;HfzYD$J#Hd-oVMHaI#iW!xZQIQmcNl~#iBnqjfQ9{izqcam0#M=XHMm1wqP>EYovPLTkWnrskkj<&FLRe{QO_a^6XhJcYQ(3f|Xx2?)XvT^ZQwg-n+Qqhvk)~=)h_Y7GMG*p2m1x?QO2bC6v_`fzt&qT4B-&#vKvGyJ#wty=D-n|>Efu!5HpY!&(uT&=Z5tIvs}*W7wFb7z*xO|-'
        b'irAxJTPYTWjT$!8O(`t4YMNE6-E_3I8AQ}m4S=GuOht<-infzAGb3d-O){~pV_9V~+9c4>&8CesNo9nl(Uzj3U@9`kl9d}FiiV7sl(vdiZ53rQnWQwCk`}gBw3LOmq}EC_hOBL|ZK8_>Gf{1gZHl7U+Zd#+qNEalg$=6|(rm=G&8st3QCJzNSk~G#qia<bgJ{)_wQaJDWn*d-6f10`ZMLjhjRu2bRS}{TYHhYiqN$ru)Y~@2gsLnWHme0%wv9!UwIq`?V{Jw?lEg?x+iELVwI))@V8+HxMWTYVZ7_<Ytq~Mh+Zr_mu~b;rDlAlq6+v5Qq8TYGH8mKawxb%*D{ND0C77hPWdU0;u_`HJ8rH_OjfzuftyEYBqYYUtt5~X0iDi<e%_h{PnY3yulO{5n*xD*0HDc2&ZLvm#sew@yR+ci1Ep3Wp6|hq@nnIw1P?VO@tx1&HTQxOoNUVzm2xK*7GDOh@2?VIfC2Va88ci73+g7!T%&mp7ZEaR)HL3+|5N)tp+eX$k8phO`)KwP7qS(-FjaD-XY@;hQt20YwGO>+lHqk{!+Z$NcEv$-dDY9(}*(Sm^p<8Cu8jLF}RBcI3YAa$!prMjxrlS?BY!zxoZH-1XgH|Gpky(JINrg&CN?C^0u?iIoK$(>@8MO#nh}wyzTM4yeTVjoBHKN-xv};9*%$ZoIN-D%_8VZuiB5M&5A)^`$gi&Kgv|_d>qAjAVSjlK0H6@Y_6{yN;)tFN>u}m_trrODCV{2jyHYHZlvLJ%C!9}2!C>4^_g^i-pX^h$?ZE7r3n@O@5&=`ucnF|`mB$Cjknr%s=QEDm@G8r~aBQ}|6G;1?!8)B%%qK%U%$~LVnwxYHu63i;VNoci2GgCDr*+$Y<H4<ZFj9V6xqAXQKQMHYT!J@IN6l!LT8x&SbY}G8pOsLeB#fmMW*&>y+CPk&OEu?A%P?#G9F`CH+(`0OFHX<1t5ulA`7LugXC~T<6M2iWdXrpLYELp88Mx$vqEsGUwYZO~*N{pJKF{C7=vRQ~ktTnM_Ri$ZU)Y!{x)MC{%ZI-JhvNTPhq_B{XvnIA`+BT{wA*Gm83fn1)twt%eB9PW**2S?KQei_%CX+@PCXJgZHAS>kYTFHiX(gL6r3y_oV_Gd`0z)C0D=B5E7LZdE%V@C(OKVu7TMErarfM>_*i6i7O4cQ{O@!I8gl4HAv5m2$(=}Q|q&ABN$!aSa'
        b'Hi|54U<oxC)=DWT3ri-ZCRB+*mQ1RNrL+u4u!v}7Vl*IVVM0_QB}pVfNgGNSF@|WyEkz_!VkFT~DOxmH8ATEmQMHR{n!r?83`G{QLX;{rLQIB{5>%4WRFP6FlF4LdU|LN~tX9OED-CFB!n9d7F=EmHYiO~p1%qQ!%Pga2VvST)8%SCVR>`zmR*h)28%0SLHjDz;(1y_>0!XBrLWwXIl4(YSzygT`qe)^0)M(Ly6G)nw4H6nNQc)F+jiRz`qLV?B1}h3uC1|Y`7QradrkO3GEX|^*(OWI65^b9UX-L>?DYB&6ZA(Ur8&YW2Ai|J@lGMvvNZTkjNXlhvBT`y6)-g(L6)8=bf})JuZ7FR@O{yR^qiRVlq{>!<Ow1`XgvGUjf|xB+VGxsKn5^2EMAA!a(`cxKXf`z!rqpedR8b9NVPck}WU*^eS}4{i$wiD%kpe}cX|<M8n`wh(2(}i96=Q8Rkxh-8Ew;&(p<8AsDvHu=n$fn4DqBX@H5Q=)QrNVlZK!6}DJw?OOpMkHq)`^kRZOZ#jAEdsrZzQNGexY)Y-C0$2&E8{GFhgWq5@Ji778JX#A7DX8&a6IgsU3^D8NRh24rSyB_lDDP-v4h*ruYgiDfe=Nodn(i$=BqDvJTN2H7^FB*{>wmW_(cqevAP!kW<7$fVS=Z9zeWZ2e4UT3SXU8A=4rK_wMRqO4SHrp<|wp(Ko3TN`57NvN=zSk@}ROG-8^lNJg}icKO^VWyPHX0mOPO-v=K6{tz3h@vS-!9}44W|qkqBMFI`MnEXCYa&gMGQ^e{5@e(TENIeF8k%Zm#@M1sHnB#rQLK;#G)X4WZG@DKQ5ubq#VbbBGL$UMMkOj}tZZzS+ZxHJs=`$U#j&wi6G>>IqJW7jMl}>_O2)Bhh)J528#7aA%QGphvaKeV#SJPnXiX$6#gQ!1YQ~B(#Sl!ENiekyGb9mE#u{5F+JcI}lD4h3!D^pfZEjMU#wx+KG;Cs17;l}fL>^k*BTPd@8Vy2NreeZiW+Z0JqfnYLTPbBCtXSHTp&6jXvr|UKsM<C*Dot9AZ5rEAA*M@M)gh)T%x$A<8j8wgu%l`fOw3wMLoqhdsf!a4SQ4nLZE9vp4XukB7Gp-D*)g>di4w*uXxP&kh{{Y%s547!ZAhAts>wvPj46v+lCcrCvZ84cY}U#!q9ui*i!HT{L@biqD7H#8f=#s%tW}7HmWZQKt5BgV'
        b'*+Q1ZmQa>Jwk&GWsKqu=qQ#RMnnq;Bwo7UyYb>Q2MhdWIG+I`evSwvcG^r?}iZp39g2jq4qBSyv+KUM$!$b;{SkkIyjfxvuQrjqkEtQ(vQcEeeTEv95D;C*8GTUtuwpLO#lTk)f2HP`Y+L~52D=8#3CQ_89Vo6wN!j(2nMG0+WnQ1noCRkN1i)660(<X|>w9QGh$_T3)6$r)wNmEKJu|Udf%_Ufbt&LJ`jgxJX*tXH4En85^#*L(Hv7%x!#U>P)Hqo}CEvidu$Y_gfVB1F6v8dWAvrVa6BCV}qhRhl$O;N3}jbmeNMy;`|YT82B*xJQxkVb~eO){`-TG0_&A%a-ckrH7NH6}5&X)?Apqhm8`CZ;tOQxa912DF&gQlb?G(X>KaCe&+1wzXR&w3{`BHYr;|wk0u?Su(W@w4ln$X2oVp8Z9DgShF_SBGsv_A+$qi+EN<^qS~>wi%F>s6^$men?~9-qO%#bQM4M`s$#aF6`4Ra8CYo}L>p95w$MdIwxeyL+M?S=qQ$7K8yeX*O09}(NwSTNl-SW@TNSD@YR1|K+aauL8Ys4lTFF+%v5k$5jRs{=Vm38tG;OIUs~Vx1H3E=CNetPuQfRD7WVA%0md3R-(QItZwvx8ZEriA@G+Se6wu@@fwHPu~YLcr#jTENJ%#c>fR%2>ywHYj}TN$bXwxL5-C=(RaRcN-XTScv-A%ZlONfxXowHmEvTM=wch}u$H3R@PXOii(&EGZf>GEt_sEwsea)XbY@D;kNZHbNmZl@U}?t)isXiZN)b88vJhVw$$wC^Z5Kp_Qq&#cM@LqyW~4HqmQF#*Kqw(QL%giV~*Hiiv2Ai$>8>Y*iJp8m3hlHH${ff?!gVnWoA#)}oNYrnRP#7@A3vO{HQ@s|wn%p_I+Ei8X_0s?oJ3*_9NUO<D?(MooyeDPpNKYhzGU+a(I48(P9t$q`AUva4ol7=@zPX;hOaixwo=lOrOcfktfAjcWmowyI5vBWq(~qA{v9QDTi_8nLyFVvVGv+KQsa+a)2jiY<c1(W7e>X)TSUqiu-Pm7+GqNJ**#L>V+ynW)nYOenTZfW$(UrkX*r&1_XAqe!%|Ga4le0TqiBnk@`bA`+t+W}=OvG@6-hHKMd>D<+dsQDrrahK06`h>AAGsM~1Pja5ytg`_|vrD$VnV{N8pEfz$IW{5OIY|BL`&1Pr_i8U5XR$5Cn6xx=U4ULOh'
        b'HEdR>swp;R!m+CgWn!~w0;-jTGE9mAD6D9Oi%4xMVvVwlrX{gL*2QWJ(3!DV(kilyqD@mafl7-JC6dY%V@Sy{8qs4^X$dPyZ55_#5?KVMV<e<Y1*nvYCNSDfkS4~+rb{IxveOhOl9gd$X)PmBS}C;Bv@J506DDm&sW!H4iiFmtP=T~%lxs%Rv27aKO_Wxd8L4TY(wUoL4VhL=QH3&=OwA$?gvz31S!qeLQzHPTW|o*Nre<SNGbNHG644c-ZAMFCwwQ`)#w^6PRU>4;nFNAqHjNRDFp5oz!4yT3EfKS0WXWS>%+}GVGH4>PqiET*XsVk^A_1u>qObvC)+)sq+K8KD8fGa<mPssRp-jZJ6Ke>TjYTL@*xD-<jM0i=Ml?i_m`iL{u$sY$u*_LAO%n=ABGn>mXx1?#V{AzpgHkbSY71mB8k%b*r8dngST&4_n#paW6}BpDtQgZQR@N%p7-bAdtje{ECM#t#O@%hnWwB;jiY!s3l4O}>C9yS@VQpD04Hjk<GH43Ywve@y%EdCWgiS&#YP8c@G;M;a#;nYmElI4>VYY)&s)|jM2#O@dwoPMdjf#w6OG60@GTSW%rI4d04M>twYExrmWwIqQu>=JP8B9s6Qdmu5Xvt(Gnq`V2DP<;7F&c=ZjG8t|sFPD=jiVDbkeG-dg`}HFVn|CZF=>!dB?=o+F&PqDC9Ki5(<;T9G+S*fMzS*7Y6S{Jrprk(5+-Dlj6oQ&m_cYXnVCp}#+1}xLdlszS^`j@j3lLF7C^0vWiggp3n@ez*(kJ9QKFJ&8ER(6*aSi(g4!xAlFLfWD@#_*K$dMp%T!v%h^7Q++Xf=iRA|_!))Fi;MH@l|5JXyx5mFXRR*PyYX-twv*)g_hlSErav1?;$nG&*O4A~1BDu~h)l+f6Xv|=#~4HP8M5;9S;YZRqPVz6Q?QDE6EMh&c+Vm6~}Ya3XjCJa<yX4wTXQ#8$uq)SA^Ov22Pk|PirWXXzSMoJb%2C=b%ijA?g7BR7~6p^&di8dD4)qp8VWmBDs4H(gl8lVJ>Rw9ZvHW@2vn^H=Ol7)b!88o6rG7v0iOBjHOG*MDiS}g&zQKMojQHw=kVQNY%QetFntkTqJGZ@I!*lo14S)(Y(vSf&+v_zJojRaQN6KrIls#LISQiy4zK`n|b(_>0DLo!0imZAiaX(}~_jg1CbXo$ruqZ-pqiqd4v(NN7Y1%;w5g2j~+'
        b'6qKlmVqjS*No=K=p_*vc3}V#M+S0=aft9w!rb{ukVp>>PGb)KT(n}Prts>IQ!nQMHSwh;XjiehTTU#m(ZJ5GF%`9OpgoPVmqT5C*Qd?U^Xtkp?tl5@jlQlJfTWs1Ew3V`JB_<hdu}y+ts%e-OHBFJMq_vGw&9u!4OsSZnDH4hsHG;{K6b&U3va@P22qI|;)wWjDQm9tKEwd?_u_9WK+eX;f+BJ(&G{&N~M6Ih5*sU{0+G8VZ(phUkWYJVoTAM8e5}9RYX`3WcYAqHSG{u7>SkX41sH{~{nU-jl&1z|dlQJY5WRnn)q@>#-M#P%NLs^-bF)2{Z7Ga{w8HSip$k>V*G=d9731rx|#>S&!sMRK!Vyu?gB-qgwHIlPtq%vVlY*8%OO|>elm8~VM7}~|Lv`MNgZGxgU3uvrqBHJags}Z$|)(Y6Iv8zQCZH<aH(W7HqNvca~HKSFMn97*c8w5tg38G|a6JjkJMyYL?3PGApDwv}QTTQBp1lEcw(PG;g%|#7pkW{4;5SFq;Rwh|xrA?ODsv{#xSy0TTk}0B0hS9ME!Yl@4k+q7Ttjx;FN)fCQM$jojM43XvLt`>wCL>6*G-0!8WYlJAOtOu$N-`P^io!;k42vlgrlhFRts*i_ikU@>w9Fu}Q8FzgvdK}9M4^)yj72m_LS#^6Q$qx@rIHMjNSaWRj6_;ysI+Q}CXJD`CYnu>sVX2y(V3{TMrK1(Se2=zio%tcDUFqzYS<}^qgLBfX#p16HKS@VYK>HD8Z;DJ8)lV?(FwM;BDE1(D@9U7YbG>XC5&24qb6*nO_tfHGe{&zs}V-V!L%tTq)?h^2_>Xy1tMjpp(1M9WQ{bDNh}eIDTZZ5gi%aMH72CZ0Jb(tXlrCim6lB@5wO`NCS+q`n?TqG5>OUmMlp$ilo@FvNwP#}WK>w9icGSk+Q>xBmQY}22AOMU+A)nqLIf<6EwETp(X5LBf&$8tjWB_dunAPAk}E8;QVgWYhE14?B?Ly3FeI5HLP#qmGf1Y(5@x2YOCYQw(iWR0q_!}NX2M{jFotBCXxU?1MOMM9M%5OySlF%3n^@S^i&1T|mPRSEq*G}!M%z-h%#&?QQ*23w)HQ5Y+M^aItZI``D4VmLmuq1gAzIZ|wAm$XjY??+X31e#ZCQ+_G+BzJ2CbA(+O-w7kSN7w!nVb1*_cZ+Vu5L}mTX~I8wy)0Y>KujR>ZA}lG=>P'
        b'Hc)I3*(%m;Rc!>?t!UUl+LWy}M8ttvrL$s~+cGU}8m*0D(@5Esqf{|vn#EIT8&cR>)KhJ?i)|WBCN!v9N(_|JRBBTg%*LXt7SUT)HnzlAw8*qt#j-Jq8JMk^SY}ILt+vW*Of_R_Y>=R8*o2gp4NM}$7DO_!g&S<33O3TMMHIBmm59bGGg}(kDmKZe!bqi4QK=->#$qg?l#C3EDF#I)Qc8;y#ROX<kjiRpNeT+ZS|SZ%h_SR9H6^trs@4Q8jjLN@R@E93w$&Kg)@DeJt!7xLA}VG|nJF}iOEoJP)=gt=q_E9`!z9*58$@bNP;6}`mQ7?96juDP%Qd1)R!L;d4Qyr`MQxgzQ((qMl(Mj_)}@leB%qefLYAx&MPksRvO#9cDUzdDrCEz5N)%~|RLz?-l#+;*42&kg)X@L}5>!R8tZNZP3mYcHvb3;RO|=_X+hkF&CeotTOJ>1Mf|YD)+Ek{Aq?%x$tV?Z8jYd(GO@^jyQ))KNEwHS@nY960s-?6P+D6JNWlLoS)Hd3KVMf~}s|E?J6|IY8h_Pv!w3|g@*4r4?jLMT6B#lcN4I?b5$)#IGt+ZCkX{;HwtP0whA!Al+8*NfnD3PqPBSw`q6h@geW=&!UXWhiMt*xO=WJ_vPHmhie#@Z^SF-r_4F(eRRgIXgN$Z490#Z4reCZ(v+q|~M~rJ^KJv1Hi+TV&YOVJb~U7-_OW8wAlvtL5BLNkcY;n3zH)NGO9Sf)+4}Q%e+~sJ4wkvl20*V$y9J8j8wcDl*j=%G*TMLuzcrZA~D|t+N%hBHBW>kXCJ$(%Pt_7P4)NOsi@mV$)2bu!}^N+KX#rV%pnit+t9SkfbbFh$%45h{<DGEn3NIQ!Qj!CMB3jMHaHQs0p-frdbftwq>>yt*M$V2F<3T8D>*WWQt2*ssgAssVhlEC8I@>!D%dPrp8Mqu{5l02@z4PjM`Mzi)3sqrE1xl(iGUm1u)5GOAMyi%Gr`;2^u3bl#yE~TEteO)+98<Wl;g68#5&qNP=apjatvHtCf>7k&LWZv?C@_3Kbg~%`_%UNu`=*Vj@@%HO)n0l8CU9B_z$JrU;}-CYaVtR*jQr+KSO+wxdv0i*2KAwW8bhs^N)>n@AN)DJvE<jhk6TB*@EC49sm~R!dVVLsl%NQM`=g#->Qs6GfC()Fn(|cW#SmH4V<I6=h9nl2|JSwzLe|h?8w86k?J?Kw{QeB_JiS'
        b'QAscJ-6D|2l$j=(sJGKv?fUPhm8~X<#*L`Z%_XpFN?5g{VoIWm8=ASbqbA1EZL|?ZsH;UrF7C1VS0d4CA+lQplvaaAqOeAbMVLjQDpH1$Sqf;9rV(09G?^5o5C+2=F=C*QteQ%K)XHl^X*RWmtT9_+SlbmzB*Cj}Wo??awW&>Ds<xV%*i>vp%R**b6;{<tS}CSL+hp5iTMJ<|q*bz{$!(0mMkJQZt+v*rj6z0ep(Ih0WeXIE1f<L{X(?$*v707JqS&%oO=2w2Nhu|uOGeaWQ)ZIHAyOd5SjwhsRGVQfwYD_Ut+ObNs?^(Nt+r%BuuBTYlWd^chH7Lbn`vU2wl!>J6i_WQEvB+iC91VHYG9E}qS36@MQo+AZAxsG#>KIXq|%cuG6P1?V{DN!B+|=UT7zOrZMN98C5bl6Hqm7njWbNFrm-cY%xN;zMPVsZMT#sbq{~EAGK@x9nIjBS8phGFh|-KzHMS_WlNCuCg^{dm*`sBNgi>XTL|KYcG_=J+ro@uSl57^3Xt9PABpD(!vuN3}Sr$>HCRG_Viq%9hq^7k@g+iJkp^>#?Q)<}TYQtiRF{r4P&}|^L6xmB^sGBy_GSzHVl&mSOv>RJnGL5Q&f<%obY8xvI3JDt8*`i{a5|I+wvc$${mZ_<uH6}?zW)+QND*zUeS+Pa3D`w4WYJ|}#wkBDrYgWryl4C_l1zAdLShQ3MRLP7DEVgM8O_m`{$%%?gm_ZiFX=#v{(M>3;DHy9rB*cKREmdnu+ihqg0%<gul_FNMYSO_%vkFPD+FNF6R@Jm?X)Q&w4M}Zc5Z0jBwm{mdwu0ETnu(=}u!L)CMy+E;(MY1oV;PM^*|C~wrnJyBh?W$I6JVsGq9RHyV#SdWWvw)}XhmjzOl`UugtVB}Hq{VhHMCUB+cH6tRI4J^n>DpU+LTF~OA2if5k(~0S+%KblCqewA(^o(l*FT9A*`jTOA;$YRf`z5v9*o0jkTs^w1%oPF+wG^n^01+4K!>h$&e(dTA;O2Y?!FCNXS@>%A%UYSkft)AxzPzG^VAqODQzbwp3yvV%e!}qS+0yTOuSiWt9*}SP4?t*wq?_5wdF*G@?<o)ds>=(rYrwv13wEtqB!2n`Eq{ij>nqEJDSp6^)ZrNNidpOk-kEluZnlh-lhsW|GQ8#VQKPgwd8tESN0HkkO*iO_oU(VIv}nOu<OjhDOn*!c!?CB*bGWizX`s'
        b'kwHdDjH+2Arjr_q)TT^QW+|y;X=Je#B}UBKB}}riB!Oipn$0#*DVka)Lnda1F{q(7rfI2=woPotYLF~z5?Hen6l`lmnu#eT7FkJT#L0%T*|Q;OWhhCOOoGE@DXB65qB0VI(KAI7X)MuAri~1wg_#D$p*5hWttD8Zt&(Q3V`hqL6qH!lpwTQ!BS|$X(j-Dmrjev6Wk$^gMS_UTHI%U?F;PvG6-5;q2t|`D*%M<7DFvl8LnawW%|$Uv2%1E(tt^O&(->_cq@|G&OJNN}q%Ev#Drnj*jZ#R|+G<6UY9zMBSS^iWwI;S!CA6s|wwA_3QwnHhsy2ganiiu{YQ<X{6jm*4l}w5&B}K8RETU3Lg2I+dZ6=Ew87yfc#<rtnDI;SI3?*ioNVKIXEKF%NnTusCkr7FwYZPRoMY9tWK@^slk+zK{ESA`tEs8d(HlejGV%A8Jw3#wmG?7tasM~5b$!SRqCM;DNh)iv(B}~}GY-rS2q{fUIpu|S8gIL(IGa+c!*o{~<Qf*PFN-Ef^M#YU=1r*kjR>>$tDVEV~re(7-idjvPY!OkVsitCNSrwUvl4D|-Oc`i3l%k7bvQn}w7L<ZWGFh!g)LUAbQLx&gn#9eTscc!4n>2(;s*#G4EQzKoZ6MTEQl@MgOG`5=CeetZ)XhnuHZhW<$!!TqsWL>9MrM;J+KDu3G;Jd$pwnPv(<3H`Y?di8DPu)swHO&0iAhaZiUx{lCV~u^A(Rx<WYS2BB25jICR$XCma@cUqD-Ww8yJ9!$ucORGb2Wm6q_WZ!i<80OluHPQfz9*Ev7{#VQno`q_Y*978D6IY|9#{6i{hK3ZW7+Q82K<u`^^VGbt)fngk@Vqyrellx$kbk{L;DlS!d0O*T?QqNY(|u^SX^69Q94p`@XMXxkfED6J(VLXDY=G-C*nWg`}hNkxr~rJD$o1r4%{nWi8KqE><gv9n1+%*H7ojF^&&GNCmFn<U#(Qd?si8#2kPhPDjU*pp^Nk|7Y0k|mlY3Z#}q#Q~C1%VyM?0koPLNiqVMBvLgE6&p#6MWjS(X)wxyNg0xfN=ViP7?4;J#x13W$weBmqZ%tJWiv|#jLa!aO=QxcNitHIn1xBBWg#_^(>69Sv;>kG(2_-xWZOkerjtgEn!;EUX4Fumu*lfZS{iK{lr$Adw8n*@HIm6=6h@{pNYQMV(PE9DWLVL$P)4w0QAHILW(_HAm9kVs'
        b'uoGm77}nC-+6aubwwl_dDJcpxS))|YnIL8nL4=K>jDlF1F>fx7_PHUbizyIlEhbYNL|R0cQ#7*^CLv2@7>#C3kfs`=Qe_ZINi9iar7DI}NYhcarekCkHmxE_G7DKEB$72TOBk}!(J>W-lto0wG-iqojcmfGDk&L|#*&eWNn=Q2g%XUI(=9BCf-<8GF`_LXvWXapwUDBcl#!ZPt&IjORHj)0YegEAEgCZ^OjU@g#-!1LENI%L6trcfGO<d<8x&=16l&3pVA(5ZwM81lXtEIofvKh#u*PCZDk}(WiqT@&#Rz63R3w6C0cKJr5Y)|vR!uTO&5X9GvJ}y46)lR&5Lz^(qy~!&7)Ti?h$JmDL6lKM8e+|uDq3PD)@>=4iIPwtOG?V4TPajYlQgCoB@oG_qA5|5%|g^-BGff4o8)e)wk73<MoL5tnKoEZ*kEKSvmu2MHiT11YHBl0MKvs;S}khGL0C&cv{f|PSxA;8BW7p}WKBkzWSH7yHi&8zLTQmElF4Y6h=r03nNgr=8DQ2lC4rJ&?OaM~QEXZgDKuCu05S?lqZCqF3O3QS8)z$0VnY##+9`sSmQ|9I31-!dtjreCSlcF}XvC2+G(<75W{MJNDH~#mm9|k-Wh^RUM5NGUnkK;sv5JUDq{L}9kkHtfrHYNBwVOx?#<rME4WTK8jEJ)$jY1%lO&Oa=foxPtLAGXqqXlh^Sk`D(D+bB5(-4e`O41q)l!`29X<|w;NNB`H$uxosCbCRKVv-_bWU;meM4J&<v{<oh8wH9eCTPM+M977uQYM;BDH$U+n_8n9m}&_!n9(fOjV#SlMWSgWvPrZWOg0zN)yrbBQul5pqLXH5gGM78X>7!nQ6VZyn_T2mRAP;56jo@ZvTbG>n$MlKx@gNuj7g?VsI6H;C9I7WnQXN+8*OAH)>4WZh?y;>7C|#JHbjzWi5e3u#*HayrJH89keecw&6crhz%;gPt87rLZ4)B3iCK{|A*ih^CYXx`l*NfEv9+1Di%4pcv1=d{lxdNYvTco0Sg9>ZVl>S`gvqUJVi~ha(Hm71(6FW%Y%R5|v|5_WBT5#HqT04gMYT2yX;!JRtZCiNm9o|-*oN7XwnWxjRBb72YZGiKwi<>pRTBkl#%k7+5=o}UTUjRArD?ITN-?!IqFY+q5?0ZrM#-ei+6GjTY9TaQHchtLEoiH1u&kn)S(UOvg>A7dji@186|J_I'
        b'qe*48Wuz*JG)(U6MzxJ)qQwc4+SVkSM5cu#X%(WHNQ}~^hGMePY9);(DS#T0C7HBYl`>?JN)08J7HPIM8$!!yYh^2Gp>3AU3qrMRlUWsvR@r1SwJ?&xDHfE_g)3<^T3aM+QD%*d7BUQ}Qkk~cil8<npw@~RtZgZ%nWV8BCfgNJYAa(AQdyN$k%Y4=3eq;wwIYKxt(KH&OKb&}nj<ArQf+M*)J>XeBHKzENSe}?#qR2(T1t|l0Mlhrs?BXE+8Wdf%uQ9Y*0UyB#c5J)Vv9`~nOhP~6^y2pw6>WI8D^6awHn#6uuVu{#X)5$n<m?7D6<1ZrlS_vtjV;cLu559QfUn%LRnf>ipI2QG*O{M4K&I{jS*~GX|}X%VvR+bV<wrTtx$r^BV$VzF*8FJQAA2x8Z{9!B2qHY*%WAvh}I-hNTXPaV@B33ibE#KV>J}4!edIcw1P@zQHpI%t0r33B}NHsqFBn<R@o+FP*%)|wi0EbCdG`x$u>!`QCk%a2-L(_(UNH-3P#$EN@UV3$&ISY8&R+(+Q2ZPT`O^&+odQgEVR~IYXXV1EL2w2C5=`^mO)0+CIrbFYetOLY_dwG6`7LIlS(3(&8>kTlBG7vDT!vb#jLb8h>04BrG!MYC2GP{O%{<XGzm&#%+jSA7Be(xtZk&xtqiDH6(zG)ZMLDPixibGt+d58jaD|3NX<o!X=ch)YD&{Gf@YCvsWPn=(uK9GNZS=OZB-^SOolNOXxfQp(OX7|lM`$4w&vD0qfu(cHDV~yts2JBL9~=&NYaxcGd3nFn$lY)q-Lr$iZGax4XQ}cWUU&I*pecE#>KRSv?kgsG|^%aBV$5SG?khX+A&y)HlrJ9EN!tB8yeQe)N5)swG!ED8Im=vVOvd=iz^J-Ds5FwkWFhfQEWCUtz?@GwPe!ER*jXJEETB5r86s23Sir5D^kTKl97$HR@Jj4!&75w8ir9!0)ZgKt*aVMw3AeeSeDaRR@SpDjM8mYY?ZMshRbBlw6bEbYZjwc$R!1%11n`KQDCxa)NC55rm(F<w1p^!+OUw?wy|qMkp(21H7%Od2-ZVdiL8yLvtnA!W*J6;)kfI028(Tq)Id}-LAIkwqiQQgsum<AP+FrJGTF4FVy4QJ*pp<oQC7`{v9)5Y38=Lsl2KJg+Q!jZHlWzVM6)Ymlwy=5+P2B96DuZ+YKo-WVzFZtu%^mv)Kf?(D;k?t8)_Mr'
        b'vsO@6VxwZ!V%Dlni*2IKF=I)#(r7hBqejV-S(I8;Qi>EBhEa_mwu-hE#a7Lv+6>7iRg5eeZ3<`@(^^y&iq*2D5(T4Cw6sK3Nv)-oMNB9H6*Eg?Wo;WI)-^;lv`o!Rjhk6DY_nOWkgS#pV+uCfnwZjUG?|TPEw(D7RgD`avTIaYDx${5$+n8yY+9nRtY|ih*xJ#yHC78$ZHl&2Y+5aCi)|XVHl(sis}{s$*tVqDm9SRIt7_P6mNwNEQ7XZWAw<gCDU!iVR@Bw7D^ZHu62z3+uuxXjlv50g8%)w;V^T9kwHDb5MJiKCO&C#V)LKhHq-98@8I@TqYS^_AqXnWX7A#v#+Y*{ANYrXJi$)~YVz6m3ieoixnvFqPv6Y6VYRsUqS}nBAm9a%*WU;8NnUOMOwIzmXRSc6Vn5GKZwFyfxN~LU6TWo7+)MFV<QjJ+?*jBWys9RKQBHD{q%-Y18YAA{-Hf0(#XlBri)+}vBv~7%)iZxNRnus7QSrVkRkSi91qf<88EmBdU#acCEM9f&DRcjkjGaA||Nm$UJtxVcmGEG}GW)y9xY@-TnR@#`_n;6lG)SBBSwj*lMR>fu(tW;W!TNu?dNuZ?DW+PB)+D&6xQ)F2rwo73a64Xl*RBASg0+U8%N>HT%ESZvuv9(6lD3VO0QZ~fNP^}e;ni`W)gp`y?l}3uj(QS=rD5;SVtx-Z+LQSkuY^Js&S_?_GiY;tvHEe4eXx6q(GBp@Vtr;z>6D_qHRb>(yT3bsoq&7h|4YiW7hD948Gg#Y3wk$=G$+e9})f(8*Oxp&i#)!<cmMBEp4T{C9B2}!WLbAz>P}yY4ZBbfCnt~fEV_Rcttzr#@6Ih#VvYN)RnQfHB*34^7YFk9aipj8=O`~ZoW)y_WQJJFDS{bx$lS;!jq@e=MN?C1Wwo;Z=87Z`8Vm4;dQzl7eSy-yXOraZ7LPDEFZDU(x#S)t#Y&Bsmg|ek=8%EVeprG1Pv?(p9sEMGXV`$99lF-7LDy+7(VI~y7qhz*iTN2Y_ENP8YjWsY^Y}lJ^sadjx4O%K9DP^?QO{`i)Nw8LFrkPmLWg)bQS(emf)~Xm-(%VxNHmudQ%vz?6n+;`~HHj9cwFXwxTEY}%46AKg+BQgR+Q!(iNZL)7Wg9DHV4!N&vsPx*GP7khZL3i<mTD5hYbI(#OG%?OmXsS(6Hu~<R)oniEo4m1qf07nDXeVGsI?<f'
        b'BWg^Dipio$t*p#ZQ)ab|l>&=0vtY4PT5Ymw#5A_dqT1257TTGkY*iHo!(^2ap_ZDNB%0eSHDQ@1YZaSKYRzJ^Vy&Z8QMEy#O&e(~qiC#cv_+_@CTg)&8i?Am8)^+3CN@^hMkLymwkV>2YTFdqEHyJW#WAv3T9So{Sk|Jfl2mQBErPXaG=)eS#VwH5P|0PPsaZBsFw|-^h)ZV0GbTx~vZRRFqGYse3r&-4C0bYsr6r7(C9P9XVyu~s7HG`0Rw*?mR%oTHtp-yX$i|f#tZE@;nN*b)8MTP5v}({3M#98qWTc6rmbGme8rayiw#M2;3L9mh)r!rsl_5nW)MjYf2~CAIsKP}i%4Wuvp*6Nuip(iPWU`s5Ow&!MlA>EvL8~#Ejj>w>s@Yky89-r1z@}ErD9YK2%vRWJpsls0HKk%@Ok-*pM7A4SB`t$mN=>LXZH;8wwK9rH1guh0L={_XQ#Q&oYBHMzvQ(QYqh&){ifaRECW5xjsar9MY{Ilm$~6sWi&IupHb`m>va@Q;RWgFAm<?#PiflG(1lly&ZKDw)MU4q2r710FHCtm=*qMtJV^o_HHDszafGudY)=i?d7K~UlNm|fWH8R;N&c=0E$_m8=mT6ejR>_dbnN1plLPII6D>aR+Wu~ICwldQt8ZwyJmXb!%s@arNY{~)}v6R}=WF?ifV-*(FHH|P-n^?9jQ88qtf|5lmZIKDBn@Nhw79_G+l5E)|%Ck*Y#+K7%8Ev$}#w%8uvQUOZ*+EvC5EYseMwDu_T8*?;j8-<5Qz9~w$)-_FNoJ!|6&oR{NZU{fEUm1ph$|$S3s{I+$c7b|QI=&anM~4InG$NmSvIDMLQ5+}ks>UyBuzrd#KdV?EhbA<6C%b?qRM0lD6=tx8J29)Ygv{}OC^!2DKTwKs%*yFV^tegB#T65T9T?vMG0z4Vni%t(P+ssgJraBHY%;9C9Dc&qGN5O)R`I$Nj0NuDMD&C#x|_X(^id>R;;XA8*0q7+OuL7h;6O0rle>sjcte|(<-)+lq*q)&8b^63N`_4VXH+=f{RmHYD^WewH1ofF=Jz4Wj5NgZKX=o%Rng+Y^kuVg|fC*vsooAXscyX(*(0YZB1s(iHzEbYT2r`Gh~L^Eo#Qv(PUat1-8^pMQkL-NE9_~Ow_Wf%~7>6tv1$~nq&>AvTBAj+R~LNqRh6Im59buG?c}gHJMDssWm9G39@M<mdYuS'
        b'sflLAnOjn(+BTxpV%0^ljHI%(R@G@`S(_0|8cil96|9>{Giw!Wt7btq46>#LEvqauQ);%87RjnLCe+qRsERh3qZLwC#?3ZbZ7HlXRAw19V%URIV=FbJH5&}3jZvhMHZcmDSv83)ma7t3BCw_nCbVlA5-c-RmZC9<mMm;VlCdSDP+_Hp#X^j2se=Kul_r>>4AiNrHA!TtOE9JhG|3R!i8NBBF{~n%5|E;bDMK<Wsxp+U%!?+BC^J}-Mu?3vfi_9AHA*RxWhQ85O|(%GB1UXcSc*i7%Aqz;vRYG9G!|iu&01`Vjck;dHYrJlGcjTmkf33*Oq){8Wf`fONR6bVsU*W}ie}lEqT6?M6r^KpB`iszhBR4?g2}Zt5vZCbiDZf?rYJU&mYXJ$#!SjI%Ou9wjg+vFp$bis0kI~LqQa2LjH5xM)S8o0WI{tUL6VqLQ#8|NOp-M-V3aW?#?oa<ltReJ4M~(GloC-Uu^5tzQE4KPBSKM)i!&-@(3uFa6_R5lD9I88m}WwPibMj0l+rUBVwg#>XsFR^Mz#&4!DR%LnAv1YOjAhNWn>Mg)XkDjuxPS1V5ydwwgzb0h-E`7V;dA3K|zAd*|n0?S)!C}rlv-XOraVzqG_!XRLaK2qRBNd#sotWO_`|_qKY)BVvR7-6&SP@HARywNXC*<LI}2$nq~xBDO+PpZIaeSqM@q_+hSN_TFR2P%576^8)}nGqQppQqY`M5Eo50Dkzp-^YebcpGFwTe)r#8ICfQJJG|@^mtWhIT0?69ZX|~d8NUYmdY$Qopu|Zm}h^WnhEKMwCQEW!FWRZ%-+flP(wiKF{%+n1e6eXKcg=L~EMkSk7Mwvy8YevON*|gZo8*QnxWC&G)ST@zNjit6pvO$|_EwxQ3ELl;uhPA9{+X*sAWT~}kEwf||ZDm$%R;rsJHbP9zLo-utl8_~WOB8BkGEkC>8pK+O21QD18x=_glSavCl~YBDNl|9P+R)6U4K@jc$~LNLEtaZU)<YX&)w47$VTx_BY_P3MEm^Ax6I#WV#*1c=C2W+k*(%tzlBk<WjVl^7rKqOMG-O6(hFc>vRkYP?jG}5b%-N$_%S{*+5{nd3lN%<@l$v0eY}rOqLITWY+ES9uDvD()S)z(1i3-JNgw~{>plBwxWojzZN|CaxYAn+gv|`DLW;GinwJEG-Mp8;5Ee4Q4#E`>Sv<Z~6GDgW}%|=U27$liU'
        b'#Yv1*RBDrL29%>k8H`h87{ao)mJ}?ATUMHoV-qcnW@M2`O`5SbNh4xHNu`n_X|jbZYZl5eVw6din6gn+RG7^%Q57>VY;A*PS}RCs$z<AT8KP(`nlT}yXoZSdC5a5R8!4fdL{P|;8Zo9Rtt6vOAem;;DM^hHlA}^AZHgl*Qwk`unV7|m_TY#N#bl(?kuP@Wgp*Av0$PoY6c!D&8o@@O(X^CBQE0}ZvWB8e)Dt0D2F*1fNMR&XCe$kuBGeL9N^KfLM$=I(5o~Ocrb|W(39^W+*fEqyw31YtX+voVF__a+BNP~mWT}HFN@Hlm#wA#`h_GWxthOnnvRI;$M3m7fRDxoy8)7xJ1%f7)wv<$hYRR^-3fM#>ZI!i4Qi#~KrAWrn6DuaAHG>f|O}V)?qS8`qKpHiTXtJ4_%4)+&l$s?r!dfjFW}s2CW`%QA!6}g@ERbk4MX0RBnUIjMlVfNxqitr*X)R$SWmzm%u}LH>nnj|~s$v!~v7#sxw$@ThLV{Q%Y^EusQDsOJXxbWzN=>v`sff!=*n*QxMA<UIq?p-;i7BC)Obp5kNQO;8rX~SO5Sb)GSW8%enI=k81kki<g(kyf*|jFww5BAoDV8e|krY-e(n&(uOj2r6O{UUWG#N^=Ya1FAELk*ZjMS*9QfV4AmV+s)QiyD^nKmsI6qF<sREma!NeI~})+`3J(^F7tOwomkC@96U0u4zsVx(fhux67{WXUF=kSNh?mYJB;49$W{4U-XLV#JdvH7Qv&lFXvXp`jUyMA}j`RFwq9Fin)3Q3(LX7G^YKL5j#BB23v7m6I%Nq|+re8%CpIXvUF(8HA#uZ3=8$)pkaUSj1*P%xH~7YBbVKGZ|wdNSRVmqM)HlQ%yFEGD|?zX;rbZr8Y`vMv((8Cdrb_>#m|kZKT4Ow3L$pDApN63ejyE+D&AFVik>1sY=YLl^a`qEp*aT63L@cYDhCmBQgp!rXfofOB*E`Mr_SY(rvK@l93}NNitHD(?mqHMxv;pG*U$wl4!vd5t+1R*dobkYeFd2gi6t4QfSP!!m(|e7Bx#k5Sld6G^rzIA&?nBngJ-<mPsOnW`b-<vso0<BFv?YSw#gEwFs*awPIo*Kt!VqqD-Y2ltD!rnWSQvtgc-&)<#%jQ4uuQOwbyoS*Y42pF5)2q{&i~2C`~N6q0P;JA@3Ri54tMS!_^6l7gdCGGfV*W~E6bN-Y+KSQ4bm'
        b'O-zxbW@(~muu(;dijvT#rW!;H$P$t^VMP;3Fa@$nv}|fpiy@7SX;K-nB$(1fmV%5_j3f{sAjt_DM3kV7n8whO#sylT3G=x7b?>gc!Aiw3Ev0KDTM-jxp;A)9G+L8ZHB_Y*NU@62(oIPvXe?}5r<-&sEVjs#D;K@Uwp2t+HIBY}*!=g0#j{XKTT!)ArkcYtv9Ok7D=Mu9+Ke)$vane(HKfZ06)h={jS|?iNed=2X00YIEU7IP#QNi_LOFFyPF+D{nMN|1m<da}n+A%VcH6q^siR;-TH7X|R>r2=Y_vsNB$j5Xt1YW-L~Rph${Q*a%}KIa!4|YDVwSB<qGpw~P}x$OL|J8QMYOicX3Iq>g0Y)ut&CZ!%4}OKv1(gL+hwFo*0Hu_3{{OIYHV1VX{8q1CfjJDh}w-NV5W(+jWbJZSyEdYNZLzf8I6+DZAB%GY>h3V*$uH_qN>Q1wxZf1#@Z_uvrTO*rV1-zshDF%!)DU7Y^K^us}>tgA(oo6D;Xe`QJ~pIY{@evt!1IL38u`JQzo%m#i*#*w%E4JEwX8?rAdWSYhrB5%_Nanjg_`#fVORsW}9u0NvOouktR`%B}Poxn<^&Xo#Rk>tFJEm=0rvUL4YU&02~=@WT`gPLYT@jEX>GkQ7iR+b?Yc?nN=yKVvN&Dl*|@QiI!70=W_`$W{8tDrfTY1>1h<#b<m**H82J(q|!kqA_4{*CdS6Gtq~T{YK>HyD`>KyiCad=i&ELOV`&zRBvz<WX|!5xnHbHBHkh+wPrt5ts!KHsSgi!4TVgGyi(^7I+KRGjOhu+^BGhGU(_vYanoL;|YgR0=s;PyojhpoH@-}FT2CFTxw2W#~CA8ME7tXmB)V{K=u-R=ks~DEZ+AX9lWuR#++a<8onpsV%VWQYrD+bwOwviiCVpV~gYbsi{O4~-0Z7HoPYb{Zr)>f8bO+<)^5wgj(l8shqqibTVqiL!N)HWvAq-;|~Y+#z(O_;P(HCkw<D-hC4Si)EnYBr&=nA))0NENJF)i#F2#!U^Zw$W8$%4~*K%$R9qinA~@Y|<&3s8-VzY}y*cRiw;{MX;LGR@ti(GFZ!K+bFYTZJAixH8qP1Es_*vTM}$VGfQO>QYD(hB~`VRg=R@@D>G9@WT`c(Sz%RKtj&p}+5}r|lG{a@5Y;T2(ur-LvZf^3(;9%#n^tRDvLuy~$|9wySSljPp-nbnEw;sxEd?^M'
        b'Z8BL}%Ed9FCR=R9DwbtzkW+1yj8@HqRt&6ES&}BOwz68oX=_*$CQYrZjkRngHKSOdRw&gOn<;Iz5*8>@Ewq9}(w3038nkL{R<gD-GGdlvO^uUgl_X89HqlgVvuspqQ({Wk6|x1a*{f<TM#LFn)-=-^Ei98tR9Q{2V?=0b6qJZ;q|#F;)>~A?Fbz~QZB|QJOE%TEp*F=zX0u@=nU#fVF-aPV+bOk+87+-jrjm++#G4vonXGN0qEu?jDTKnsM!?z@4Pr@!lLWMF3L`3%ODu$#N^GQ*nvz(=Y-%XkS&9&&Ahu~n7Fi6Mq_U<XZJRZTrA#$KmMt+_ESaNPw9T~|v6(heWZNl>i6kYfB(R$z%(GUr7|LoAW{eq1lBSf|8%k+OqS{Q5RgD#cX=XJn#TLaDn<(3CXf+ar322Izii*tA3fPgcO|dm&MNI~QY9iW=Xx3SxsVqSiHpq=dwA3`yNoI|WX>4q3RhE`WcXBLdmQ7~F*)fZ1VT&}W1z5FIrqssLv@}{(3u4;MgllHT#a4`2nWjZGDIug%Y;0sq$V9}OD^#+!p;)aD%!_RmHrCd&AuyW7l$o_vY>BdFRg%VAEU?zgSQwNdrMAtjvMg1$&8!s6)~LwHCa|itNvv8{q%kp8+gYhKi(!f-X)T#Dwp%S0qQ+^d3e;^INr^?VTC+)#6xP~gWUVa?sIqOATMaccRLw<-*s@us(uES5jIwEzlOozJShN<Vg+YWfT4|GMOKCFMTUc9UmaAmSGZw05$jZXPn_@JSYOv6wTQ<lowYDQ`QW;WHV4|@}j8BcjXsKB?6%47GDoQP3Wk#}^%9||M(qxR9fmG7kW@5~i5|(J1RVjrMGSh9eY7-+71yX5|8k!~z46|X4Og19KhDw#0OetiT8rh~aX2wmDB-E9nOrfZdtn;lhOokLOp+;tskrHN+Ll!2HDM_T+Fqs+~OsTTcs6jN9sEcN8MMxBA3X(}E*_a}N$(p1_gjAYjNidTZjHGEYV@ZP=WrG_;%3`A^rhznQG|@IT8Bu668A*YX=H({JLSTggKvGz?AYl?IreayB8AviQsWvrCw$YhvCT2B)#8k~DsM|$l4UBAU8of?tvnbnEI_0%y(i9ZTtxZ`?nj}=hvLi^7Y+<IR6IROBLbj_iv|8BK#jT7~V;Zqo!da_qtxZx9jTY86*+$iZn`pCYqhhAE2BjNnW-At(YKvmATTzlWwTn!w'
        b'C5dCM{krPV(<X+EG}O#Bros{%R$9ia$hM}S)JtJ3P}HVn6jsQVY_z4URxBH7Hf85ERhG?SA~cwgl(yM3eD1UXMJ6$0X%&kqWMdXoq?EL4MT<eXbSNgVtc6r<DAP1enJ8772`MJVqKxvpVgn+{Xx0Rz!@Go)DYP{uBTPyaDkg@KixxB+VuZHTSjni=L2E|VDKtWwjY$|yvTDhgqZN@PS}Rgb6>2YaZbAxHDQS{Pk+WBttASZHuuC@Ik9%ETZKG|>1!AKcDWKYzWGvXr9~!w?Sw(6sQ!S8ETMP!EEw77{G&4#XS+ZkVDoR#UO`;f<lWJ2|M9?i$X3@1sS%jNw2G%uWZK&B~Z6?)3gqqW4Sw%21&5AIgV%apKWTMe*MvF<Ys#4I(!%V|yTO(PRtfb7#EVYXp8)I6wX04kgn5-qSR4ZWB7Pg4dt4!4!MH*;OQf*@-qEc3AGSM25H6}#0eKoxD%+f`XN}#fAY-%Z{+Ko*u6E;~iszo$xm^Q_*YE2VN#HoT63q&R)X=s~hwNotys%EIeGMTbuTCaCp=#*O}7NFWS8x<K1n;6qtHcE|(nLt@6(NVJ$uxA^(W}D}6d)1t(vMmu}lt`e{<=IZD-7c;LCbk(#ScR5NCYFm>i!78$EW*h}Es)HkS}54mm6%AjGD{XBqio3Aoi!24=H}#^rI5)OqDZ7mVRI0vWr84#(o&i$B1lmrvQjOAj8=`ZRC<-xb?<u`5gAO374LVLz?z0qOfw9I#)8Qfi4rN3Hr2Pi+qt<YTPU@S?)bN+Q)u|r%8G!HMVo%C-D<2>+JdsSRh9P>XuA{h6?<ELXS7B6s*(3LAzN%kUo<wZrIl>9Yia}v*vn-r8zQx)`^&X$8#SQXO^qhTlL=t!t(B-^sFv8pC8EYw)GK0?4Win{ENg9xRU2A0Mxlz#s?CLLY^G^pSlY3cnyU)fP*WMJY{hLtj7U_PvbJq3ZIzV5hOEVG#WJ&Pve{P9TTwO>YN~Azre-w*EhMbiD;qH(u&m9Ps?~<3+frDD(0bK2b}rV#u~xLSteTWFCYsGMCbVshp+ea<s%EsIjYVjUlVYQ36=018h(x9^ve?+wvkKZ+me;$r47HNYW<rR}japK+#fg<@wTw}X8jDe*TWc0JEow-jwpMD{vr}ePVz8xVk@{;}nzjonR*fl{5m1p-V`3<cW?3y3X2vX=24IwhqS*nMlLZwO6^&xVQHyL<'
        b'?(AEdw@kxrd|a$l+RSN)ptD;sp^|}VZ4p{w+;H(`?W`+WDG=0|3{jDkRW?ZjVku35VX#K1$wUe;ZA2KVhDD^9O`_3KA*iUV$txQY2|#EgY8V7jrkNF$CM88}kRaAWY#NHHEtzd#CSyf1+D&67l0wF{EJ>}2jcmy)38>oCZB{L^$~0y(QD`-zQDanF6(JUiq{ToQX=5R+8*IdFskTzHD9RMtwFX-zWVIw{*$kxylPPGhR?`|GqMBw(HZ>YEECiI(VhJKih}9G|8x$IXq{T_8kQFAYCZwp^wYObmn5NPSHY;tC0$UPoiZ-U(YHA4$p|K|0DX|*Dt&+{M#7UzYL~UARNX;};Ac><=L@Y#w8f;@xM9gHw$|TK6jSNXuNv1_)*t7|YQyGGoMT;6r4Jc~H*o?xW3~NPEii*NxO)4WBQevAFD{YmqVn!NSGBRSKGz{24))LhvsWqc*MX8GSb3z+YRgF|_Kov$YttQ$t3M>$96^O<H)LTT0CYeh-?PSd;mLe-QVzcDyWhSy)Xd*OMHMcZUH^tR4HYuhGCKTAQP_$UeK6dC*X^=vh3RbF(q@y(!>C0Ey!bFrJ+f`JyLbH6=$DDZ{#`*7NdidsV1y;3MRY)a}k}(no2Be<uVs)a76bLd!!itDB0aco)ZDlB`BGhdmrdCTvidcc86A;C+Z8u!&sYQ&lW;KbLQ3lzCu{4_7VJMSDB&kgXC?TSi7TTiN*4nC>ltz}AOtR8439+okl%-5;)JrA=Xv$`#XvnIf*4aQw6$KR4jFV@PxolorZtm@3ijplwlWi8UvE#Pg-N{mI9&?&F>u|R%yK^W|%Oq6=5&{JVmX%42w3?;~H+!AeJJr%r7RHSltZ31UXxlW6CXz8kVyQMVLA53@X4b{4QiE#2Oxm+%R@#P^H8GW#lQN2?QL>vErLfc+YS^sAT3T3QEN!Qq)E-P$XH|@OZis=B!lW$huP{iVmU7)`s244^{L8k%4`8m;iniJnu&FEV6t2;-q_1RBorSVG>z{0sw5F@uZPIorPnx8z(Cka@me<WF9@__gPCmwUv9Hcy)@s{tme}&yec`<P``4MAip3g6`=jNaVqa{EuGAkgU1)5|?RBZwS9f&hS+;eI&Y0V!mKg5lGiTV?I>s~in`Y{m+3G%{9wTaD`DeGWQM4||p3;u)tJQ6aR%0l_hHA{LD>Ab@$1vGjEuOOWjih^aefjqD_WNtg'
        b'lwAFHXnVH}el5JQW-DOWzb|#P?N#j+v_{a%+OZ+BjiRp6+NoWlc5CJHc5hU+BV?DcI{CJkv;exwshD<J0AvD4q><&;xEpBITitfiCda0(S7_~ar`t(;NcI&jv|CjxF#Bz@%LmEO&u>=S_l=%VS<#bOAu%LS34#Nbd>9=~=g&7;sgKFX2g_!lUU8lvl_zb1i~&L-up`<^lZb9m@^zV=2UK)tOexkmYh?DXWwY29WM7*3kD8avS>(;RHh8e)XD+k3&nDa2dr`8!>3zkv(R;a5thaQ9F`drZjni(KcNA>vY7LRv`-aqB$yU)@5?ythI%8^YU_6Fs7-KOL5mi}3D3euI1gsi_v0_t85jCK)(o0xXSO1uxtdl9Mqz?oz0YKSs06+i!z%cn~ed+<bQ{DFazPxkc?0RwTdXKh!eCT_Oy^{M|cggpIzVqh1DEHHStajU+_UDYK?cVY1&%1r*Rol_$sYd&2v#tZ6)~ExwKJQPtd)4gIW*351dgzWi>#gG#d&9il<2vrr2_w1O)n?0UZ+iCkx(2QHsqbgj=J}?xwt|=0>DQr?sxiVuJ@?wX*Vo@|z-QlX0QIL+DMetcY-??;Yh|s4FR%tC`|bb(-$i=!dUnv$=d1y?won1k00005004W~dH~Y)D3{url$nZ+nl&Jx04M<4Bn3*S4KxC_!c{;31t<bjY<*LD*Kr9@7#~Bv`>lQV-S(HU@4nyxN(6$olVeQCMD3Kh7+S>p&$qe(^Z)_$iBww4U>jC7AOIT}swiJz45UyhsYL<M4GJe?LPO-!-GDuMZomKnfCHiRpa3WU^kVxGl-p&nYbLa+ZKz{oKoy~BfK6hmr~yR)0U!Vvr~qk7pcDWCZLP2r0H6Q>Bme*a3HAm+00Hf&4(tE`9)KQ_P$&SP000$jhyW-60)S8`02BoP0aO450&LaqUC~uT(V^QD)ylYZ3~lnyW!|6^ZfxgzcdO1GfB=20)li`H-8Jo^xY<pN23su6fi~L8rkh}BL={z*S~buBD|{NX0E5|x^J)Tx3$aT!z{t>RY5*lhs+0f#5QR2Y6t*-8PykR?w!xa+21*q`I?+H&qq|j6RHn=d2s8y-6)CJsVP>fUkyJ7;g9U-MYGwcc0002f1fVDYpa4x^0GeeA#%9YiV^jq#V@)WK3KR+yC;$Ke00000G-v=&00jU51y*fMwXGlmKomC0Qh)#ePyt4O0B8UO000W0'
        b'sVE95K%gk1lC=b@Z7mU@HI+<_Lq?>M0;OyTwFcR1RWz(B2^C7J8rr}VpcZDNss$Tr0a8dL6ri92ZK8pur~rkc#sZ3<pa2CD6<cdq4O>cyQh^n1t1E4-l!^p^C{%zN8Cn<>ASltG0a0kM*2XG;%N3@rTAO1<RRKzgN{|3s8c+Zf6-Iz)q?7?b1pojDfB;5@q_kvg8*M79U}!dJjf&B1M6GIyl|w<1rd5%xHA)2p&8e$vG?)OY01IGf8VvxzlTbuNnnaBPO%h2&nxF#-GNCA{ew4(*0#8(ulT%VO6w^SOl2H{VX)pj()RZa&o}>W6Lu)OF(`+{*jb>y81q49_6ciW=sKQzJyx_Y}lV7~dae+w+=_!JPArDjM;ZNldHG%#?x??1?R+Vk7GO-%jrA4-jSr}}VO4I^CQ)0-<wANPEt0gQn(<>=rn8PhbD3IG`l5A^AV_2$R>h3+;nARgnv1rycST$oowxe33TNv6Xqe~c(LMA|qFbLaQQyN7|(?rI9McJk{7TXo0V`)@wYwvDWnn@L;lTyX3n-gJblN2ObB8RZ3XXgs$Uf14~#YnL>pD;#13`J*=w0o(cB9aw>>%DusbR`v;Shmq<+IeH&dk4KR3m_SiP-K^eJl6pwzRP24V%ogi+KfvWHj>5?n{SrYw>Go+)~=Yol=if#A^PAA+#`?&?|NgV*s_WMm@Hmy?&z{)st72-M2yX*(%qNb`>9_0-oflq_eyM{WgG%HEc3;)9{uh->=Fh&VLi+!{V|l;(=fk3e&!ojQb-l1-lsP+n};(mZnT_W1f&2@pE!gkAQ0~3$hMuWAhHcNcUNDPx!cmH6E{v98L7mAsv|So_j=K7RBi3MiR_X4WiG`wp>0Hu?W(&;O4&-5&>t--R@6?_Dp{g;@xXa(-kFWnVXC&K{a||7d5D(6)@ikDOjg3N7K)6>(wkIh)ni84X;VU*7LqieS~6*)X_FNUGg4_5MpW5}BPO82w$?2HXE3NEAVcndZs=J80)RruZ`NkVK*emMZMUjpts`C7>58F7t+Ikg-?z_gx5x^SzM-G2H>}v*5(n=8sps6}WA4t91)xtGf)Yt7Dp;~&A=;+Y6|mK)!i|L*wx-1e4J9i}8p&uPEi%PwgxZqDMYL>|LrF!bwv$;cg2h-ilC1@|^+Jcu?NqOAXm*q~4WhA%jFNQx|1iMo2nz%C_5EZC^@k7^0XUKZk}QEtjD<B{'
        b'dG@~@(!RLgr5k8LMS!3T5pJZ&NxU^GrhK|DuO}&he{$v@cx}$!lDnBLa6dChji@uDZF<b%6Mss5Cz7E3zQTm+S=VR`5kdZJ8A>5hMk2^we9i+2#oxUzAGh7mOI>@XKDr`uysU(o{zQV{M-IxUsH%vB1{aPqmr|wcr}Vm$uf6n~YkyR>EHV~g+84bf3^ELwl2Js6lj1=VpB-B%ec}^i=bDD`X8X?Vtty#9BD5<GOD7>%^?_Mz8wPi`o8b1BK6~9NHZ4(Dtrd;1qQ!|bQs-%l2}QOwS^<}~6Pkan=g%mCY=tE28tYdmw?4gX6^*r`)Ed~)qS0(mx8B?M+vTQhMXV9E6j6^aP3Ed8m5pMIMX^y^8qsKotZY@L;RvD)VoHrUM?0({2nYbOOV_ssSPU@|Gx+wBS?eiNEpCuueSwc95(sqIqH99y4%<_y3kp5%4?z!lrSr0GaWckc(W)%@x-CYRA9Z+Cl=np@qU}4&puF>}%z~0fO!{AY(2{d2Gf0Atq2BGaXUB3`>vW?lD?O2&6j5C^{O!t{p7&8TBS6ul(PCO|>vL&++se15Q(9t#uu)rNw#`PSH>T;<+YYv^BQ~Ja**(#6v0SyTYJy0zYew42*&7v2g&Qhu4TDilwtSSvJ#Dd6X4}Mv&22?jVAxHeu-H|bL~5pLHcLj+BVyOzld<GAY)P75G!IRWvtjI57NW=6kNd0%-lg>k50W2o#gI7SV`rXgSZ-A_`~3f33_p0@<s!mE-1C_r8j)Z~q=6O^DF9F(tp9J{wBR^>7|og*T$d{)KiAIjoxFwQpm^+>(^_Rh3P4gs<zv=|RBXEfm=xP}-nUKwZ>d||a(ef8Bx4q4*4asU)R?krXX>t+`L{|YWUB@DT~;E{S}kmAMP#jl*tLyWLt^r|pevg9y8Qa;-c}%^ZEj<BNg~CBkXA4;Am(lcZ7c#sCcv$r`JHO3Wi5rRGh0foLgI-0zSAlnQc31R2%tY&#ZnBo#ubDL$taR6DXw~2-FCD5w(ALI*rWKf{^04J){#l0YRpS-yzOa2Xw7c-ovZq1%|^-_6sv1(y==~RV{SoGHm1r1=S{7W(YosIn&!mP)iT;KqGqkJRGJFg8)`PAYJ&#1Ez?#l5mgmQY;CC4%Qn_ARf-7=QMDT>pJO_0O4+fkh^-pY8nH!DwM83Pv9wfLicPU<H5SpCqK&N@nWU>4G{g{*5R0yQ&}GV`tMTj{'
        b'HDbmlWDH^x9ppar@ZRI66bm4sSn3xh(^3LvWm#&n=kx7De)33Ioq+^V4<G`_M4DXk$`c5f+^g~3+SemvQM7DUi)HgsiY(TmNS^rZ$AeK|urSAm`LfA?ffNNGj6rj1bl)oYLt76aN>vJii!sHA+h02}pV}W4`Hi>oMNvVsHfT#VqB9c{V@;7ZwAM9~OvXwiNu@E6s>a)nl6M0jm5BGz-kJ8C4n##Rdftx~A7ez}XH@>~?~Uv-PDX8$-P&1+RUs5qN-(<_S8QQJ^P2S=(j;$fpHYJ+=I3iR0QTr+UHhE9XM@cOZi6p60gU1mxl-Yv?cW5zm%DN$&SULgKU4FLQw3x<+p;3@kJd~*_45xfH>1}AQONq+bQbe@bU)ogt6x^zdUx*iEmd|?Is%x^INaKx+O{=t2d?Vmq@_1^0&P^`R$OVuBm?N&;R2(V97WZA+Hs`k1x|UIj>U9#2{3WSzFOwL7Anz_M8>pQHMS6wQ%R8o$~7QprG+3iWLc^p0T>F3FokgCOM#I$$}uIg8eyr^Ye<&6KwJctl!WR9C?q=UsD!F0t^BrFPLZ}Hu&2GCvioNoMmFVzB1dbfH82(Uwab3BTKRda87&&cYhtvOgKZNvu_oFvsy4|YZdT<HL~Ur(Q6^dnWolYPtVjzOiY$cf6hT2rCrS(E7W0%p9p?ESmc)wWV!<6t>!ZrHRgl!Ct*n8ylQ1$-$Ogv2H&aouTl2eZ#*mRJ85yc-NZMJM6tsx4jIoN0S_v~|l+p!CRkT>F%;-^49IOg5vHfr%m{FC19<YWYFh!CIPDoDHbN5kr5aF8>Y>p0=W6NKw%}X^KZ<Ve@AzL<6cUtD(i*UsoYAVf(X-$z^Lt$3N&6=^Z?ASA`d{w)g+19GILTC+9Yr5-6Y*&8vyx)uGj#QPkTFEF>nBvp3CN6Gf+_T)|NxVOAyIaC<<vb@9`XP#A7QsX26$x#blxkkx?`z{kOjO@dc+q`hT>Nh}8Y9jUg^jdYBrHXjcDYHCJG8sv@N*);rJ=QTW%sG?x}EpE@qyoqibR@<Dw2U;OPkqN&U?I?iGJ^ng%KwqB~}JUXC~^_P)kw!$8RYrT8yRFb8>cecT`#}0iv5*En=;Ova9BoSZ0hBjZqq`pplFD-Li&_7TDS`qAJX)DAp4srDI3jS7@`Y?elTz&`^<~D=&`uLC!E!t&LT)OeJ><U@0Pv-BVQz-t2|E4G%gMJH_pT'
        b'OY&dif0K}xe!2`xfA;n%(rf%?P&g?fBA|jG)1nkNUf-?O6^Cr=D2T!!{b35p1r#F4uu)&FVD*v%DrA3qaCNiS&yT5mt>sk+ixhJ4#mc#52;BYOo4ji%`2D+tdpJT03nWlPQf5h53IxVjkID9(=z^kxq1MvcTix6V$MWc6mM0f3D$zlM3f0QmcX3Q+%+vK>dvyy}$XM&No5kuUhZ#JNpL^TMlX5n<wO%)y-X<@m`$`GicD*UF=eGVU^LcIE)pKZ}n%FFm`p{rqVUQLZ9Gy9*eebv52i!DfeXM2CMPxXV=;oLgm@vn80t^vEvpsir-uLf(@iyhciy}2l2-z)(Dc!C{*vBpf#!`uqkoW#UzE_`@s`wY2(#X=<FTHv!1pIDqy?S>P6-ASEF;flFrB(|W7=#4|APWF3Ag433$y~p<=sa6zWu7-a)xM@VDe8RE8kD8}@4oWp%Sl8aRzXD|#Yp?>q6c`UX7f$lUF+_hO^iZ|F}7CAZNB#oku7_R`|CYCdmB{s@wf#jz}>l-=wDemd6h&t|GujtqGMd!31|>dkyb!K6a<~u4bSRs^gfC>wg;D!$Hl)s9YUeLrZte)v<@(|>qEO<^y5#9RDBGZQr&yvV-=+>N<-#D$urkqo&(G)$GwhaJGgjMW8er;65B17vnRc=+hS<LN>FAsxLG`7S-A7ASFNb)isNfY-*lwjJ;U5N$X2FIKD~;E8S(A;d^4M62O7@S^LUt*mNjKEaLc(h4l+G$=Q`8vJZIz-4{x6gbH-u3-I(tja5%6k>aJ5Yd77n|N+`dn#`@(F6-6a1tk}LOWI3yP&W}iTQ%!o>H(LXf6&}E2S<YRvwYRS0YDEJ5_jwNAA8>f@dyDsN^|nZOVK9F0)Aiw3+Rp0rtNGfqx$VjNmUr5w<gH529{Z1@>YtMceHl};WlSV`{(INWv`wxD6xg_5@3H5@>$P%g`&MV8h|4c_<F~F3MTyBqi!Cke>OQ<U?`_5Xr}JBS11f&}@OXIzBemHsTK7N0&r#O#EIX^((=Ir!P~u&c7+XC|h+8~N$%}Ft7RloPyfHKMT_$J}7*bOJW=b2i_qVjkzkaXkyuQs}rDODGOg_$=?{gG3z040C&^ZYt%`U`>DY?4iM|x3wmv+L<WwwG1wp-I&FI+X_1I$?2s%?e1?<YY8-IC5RR?edfcf8vjtRt{F!-aBtP=45ZPq|HKx85ChRK0GGvFVkX'
        b'wktA~g;QdKK2DiJjIFxOLpf$!LuqqSYbRr#&zb3(ZCmEkyz$+2r}4LGnTl94QaO#BL5d8T%D!kQYS5sJATg5GHK?>yzV^Dz(HJ6wQmBIwO&g1Wa?g5)L&yaB3l8L13JoGTM>^+vXd+>Ao5SAkH(qqif>R|hjJa_YO{l_x#WuziPVFd#VKlqF!QyyNUfy?ZC@4h%Ws?kv`0XZR2xD2ckqy-ko;`66t8SpNkuqB<I8T_$A}A`!2xKLAvaB~cb*HOAezZB}3-u_X32ro}Y$j|jM`GORgSxpQK|y6jGB3XOM0yEi(K&a0?x7lG54rbbVv9*;LRp%{h_R?LKc99>%b(B7wA7>W9#1@&K_vHVnJfWROB$Ib-iKK&LYqsq%Nn=$<Gc!Qt0eb%<jHEC9NAb_!<UywTQ+Z5nIKSAC7G3}OjZgqn`$YuQ&wX;Z=X>v_j>-g=-M3s^B{bz3N?j!=W=h|11e6`hutND+sWsa?KHw>3e9i4_q&2y8k;L%{Tq4e<g#A4MNCr1ZKaI0TSkPf8av+XVvAVYYbMFAyQGs7)4TJw-fE#EL>Vpa>kDL--HoKyC3Y3CHdIEjs=2Xi8FymZjao5AR@5kMZ8D8pVvH?+8>NEAv4X~uHZ?`Du(G1IH3hU-wzO@E7BrJoY*@)!jf%=@YQlyowG?F)w$#dMWl^-SNr@C{+iGo0QH?~3D{LzQ2zW)|f`XU5r1a`vUuz8+Vj#{;AgeQVFhO-LV#4N-ha@W@2U#T+30OUwvA3NJ&$+X+)vIUH?5nc2Sq+3xkwOX!A~CxK?T#S!vobjsuIsw#4I)Zp5wWErn&g=#ok^ja)t1NzS^~|w*<U_A=vJ&1v59SulX4P6FeLtc>>hkOT$KYd3bcaJ?>$_-7A#Pr#*(>HoZ&%os5DMKDC@b~b?>ZoKN5TNHIG>6yi`J^8NQ|GHCq~Sw-PxJq0T_6j#w{O3Cjp5v4+J8%?X(-Suu+(FYRQ^ie%orWh@1j*fy1gVEPc|6XpRqg2*g;tn*VQ=-Lo)?Cs7L8HqS?)2bH>vXx}fH_LR2W$Qamj+vCjuv<#`lDiVwR>Ino_ik@<x^8OtYi~&+6ws8!tYq5d+bFgA(XIE_TW^}zEt$P~x++l(qG^hwRA`DMtM|L{Y4;zk%aVP|JY(I5C51s8s49z!%LA5{H|@HxoPbs`dG4xSAwg;x3=*;x3{eicBv~sZVHDI_BH1ia'
        b'QJ}F|s@bu!wh7wp3)-czUcK2&t@7PrskLEWzH?`+IyXkDH}Ackl`XUM-a_s@TPteRl3^^_SbE2-?sU5-+sz0>VnCx<i&>VaEfG<xCXE){0t*ENGNDEaUp5mk7i%;dTbA2=+ACtJG**jfqiUNH%uQ;oiER}&GO>bzTL_InR+B+&Vlp!n%1vV0##^ni(={k+%^@Z=8I;1)YM`x{tX3(MO|)3s7O-uKf-4r)7RIYaqZr#2iYmsW#badKMye_eV-iNB)+}urHK;LE1xC?rXu)k5+T68tEo9AGHdAIg%zWR8<?oXur8ZWhH_60SH2XU@T{l}-Hj0x`8p4|I&wC&nMlHOJ*|thz^5ns&+OsLLvk!&VQzU)1XDx~~YGEe%4C^$ST7rk!xn-eSQ&6lcXLp|5izZGPB!`ktU>;>*Ie--wQ)Nx0R;(B69g^6uX)l=-uzM7<DPNZNbT8+xH`zssjbbZCwl=MeUyZqGYM~`&WoA$-W`7^J-z+!C6^a{6W}|GNZ7XFhgxNNxvTX^n+g4*XmcDjv#K5eerW;5$qPCJ-OK7V#Ei)*lZTIKAb@#VsJ#3{jF&0XSf{JYcn^rPoZ5tZVZ5v|REo^A1Y@17DY@uvQwi`gyX$)3otd`0(W(i`EF-@y&Ls3FmvWcw~vTP>RvI}XlY=WrUMYU#Xuqay^OC^m;MA?;um0JmHmer88v7)VP7NRv{EvCfUt7L2|VOGhosLY{Qt+vSbefQbxYTV<sGMjFkU0_fiMv$F?jz=_-q(&-hwKX-S3R-5WiplC*B4q{rba`E4A}vltM{hOey|z$`eb(2T<yXS63l&xMfjNiWWCOX_k_r+TF`)JvCe<~nTNzl!O!wQi`1l<jXxpJ%JGzBwFj@-~ZLy<kd0l(0YQK=p&}XAo$u^5Nti+p9m9rgeZT1gL-lTO+ipP5P^)*YT9cHX;(+^v3)A!Hb*z10Y6j4oEQnpnTB_Tml&W<W<%iKE6r1@;$X5O|W)U1;&pD`C|HG<iiPnjoVog%{@W*)W=6tmDhF*XBet6B?ax4ZLCZG$6YTB%Q+gjm7(-OavM{$@-oK;A}ifas-bAi*SABE?w2`|HO^jq^8kAZqsRrL{odbtOLS5SE;yhBX&1<vw6o0?0=CjaquNI&Mjxt;XUTw`a4|p|;B>{(Y71s?V7qbYLu1k)3GkOKNJ_^4$ZI9<ln{9o&b_8ygbZTS(H@HkW+r'
        b'OprL@&YV<r3-fx3OC<6WCUdo0J#zv}gBey4OH`umR4A1>Y<1@bEbJLwM$0pT*rH&yN3lc#q@y(}7%9y&w-#&WJ6|;&j>TIjyDR0ZZP6x>R%WKbOjR12BS*;2S#6dUSr)Zu945VVf*jbdG!YnvyGEA0yIkFAkYeuED%?n@#9@`ORTW0XSgMIE*sN_sd!2th+e=mM?4dB#NedMdQjxJ@wA9nHU8cz@W{M4_Hj0uAB1pbAnH#8J#jr&RJxNPN8yhd&+qAP_lM@!J3t4@$w8z-&#aNq7ShhuDXV-DGvzByKD`gE`i><R%*=Aph9cQ<H8oZQ*OS@cDZR+D=Nq26vipn=zY2AfpIyzj_H8K?Z?vTdNnu|oH&F<((Q3+z!D+R7@RwHe6)o`O|utu?2Ekwf`V`(ZXqgpivER|@ev5K)$2{54*WU@(W+g3#wiyKk0TNR4Mw$nyySk#d*HKSPC#-l4Lm{VulX6cN6w<a-CNd!Oz0ix~t;c8c#^2H;6m%g_B7xh%`lC=UDh)O82YbMu~xwewAqa|;h)bHnaMB>MJ)sb=niUe5{0yRaAjD(pDZ!mJZmp*rz+||ukh>0Ubx`U&me{lP3`!;-)E%t6%#rJkoXxe7cyYF6v*o}(T8(F=R=7oC*_LbUfSsPUwMzu!9*r?hWL3z_DNl{44yQoZ%%$nazc^ZoMcKLg|h5<?%GLi1=QJm}D8>3Q6ks`sQ*|I`ekJBq1V657kVuG_%X04Vh8Y@M%N=(abMYh+<t;(?)h$6XY+gyz+1u05A>}#=-qOofz$e|^MkH)tdEL3aXdwNW6<U^dG`8!%O&$?0St4hEt6w<cS?$<IlWYMUsZKAfvo)@N%HPkOIk?!qQG(kvAqis>OWVY6e8kkX)n5ANrRx*NE)YXb@m4z8wZHmQXYBI5!sI1IUvYE7OLt@)%wg$?nZB%TdYO1ZGQ(_C|m3AnvXsc?AWp+`q7R5{MU6r*P1?*Sc_Sr*NjiHomrfsWXTWlx_ZGyJhs{(?sY*wM0lvniazmF}UK4~J_m0KfeDX~$oCcteHwo+|W+BT}#gJoMmvWCkjVMYmRGi5f^*vey8$xCBmf<se1X9<dJshBl?p8hxAho-}QgDJObmf2D=jf%rH-L|Li?=ZktSMsdw6m_vLv;jvdQVIYmPxpyB)E5!^^WEMu-xxQYml(*f=1ANB5?Q*#L$`hYe5c1-J6VGhe`^>s'
        b'yr}nv^^2&9P1RV$bz=@?5n|36i+nZfZcpx}f2cpLD8>l<O$p)#vb3v}AHwP-rEOjB?#^ELcI)TPF#TZFg=R(h*9NsMjca3KmdZA(^E19%srlmEyNuqF*+xhGb~$9DGDxTEkhjj*Z3;h&ZnJKM$89WD##R|aA2dXWe#P_Sgv?2-W!QA-WMNWNWDm($9JKBE$g?3(tfpj{lbzPCx%0Uhs8~?Q<B=k`mBfHjT1>dECdT>YyxUeywHl(WG|_0b#<F776dN?gEZp6!TB(gI8nA6>)XGhxW?B2!uXQ``WZTn5&{9%U@my;pXun;FR22~)o!#At#fHpe|C!Pt&}~eTvr?uRmeCk$W@qo}>1=;9uI=0Av00@?+buErZ*QCqI&krApC~C&3S=kZQpAQc)&kg{8W?f;t=#s#ms&?;muV(xS&*y>rp-;7(=l5*X7;OF&8)(cQL$zknG%gfG@>K~RwS8FOiO5x)=NMdF@nalY|2dq7ELCjB^uw>>XM|gX^hDxOj9xpwf=S57L6rTM%GMiMyS>z+Qm_8U$5)?`E`CVNm`Ay8)}E|ZqgWQSgrhRbj7095ly29Oq#7E{}W?E;n_h=fgA-?Y;93(np+sGg{);Z6`0yWw9!UWDY0usjf&J`SgRWvEo6X;QCXV)wYM!;g)3%cHnvTM!COYLw4_@_tz%XqqgzcMi-^w4v0Zl+hi+Q7*&9k51#MC*Xa>leN?Q<?Q#P%YjhL)fY-$aat74ldY@v$PwrXJ5Y>3(lzU`>HRYz*QHG1XbY|gW7d$9iFtYKKx+h$WYpE&FIjNdG*B9(;LR@Jn#TPQwgy40&PR@heC<sj=YlNz=*rK-s?n+nyKrVG0nvyp;FTRLo0YHg~~tksm8D%d@{17u5T2{N{2GOHVT7_4r#!(7{Lh^C^+q**p>Xrod<WSARlXsDBIf~y;1wPQuK|E+Yzl(kc2lEn%%TVNw<3~JhqTBbCkY7M5P6sl!2P@#(0DNSlJQfyJ8+hbOX7TQ}?u%Wa~m9kRU6|_-X2-zmpQMT1hq^*kCZ4$OiV6CFrw3VY%HSXPPDYI5;C>lnwt!g!+L=_Q9uk*OIqP8`$7TKE^)r(018mQZ5nk#A|wLz-Zm8>kmTT^5$rpipVH9*oW1*;Oujj3Z2Fr!wgW~`>!L1D35LfWl~u`1Zut*VHPwTjgSv{9|Cjiqh26_~6IMPZcK)R}8Vf-PdUh^W+6'
        b'whG#*Y>Bl-(wjCmrI<@7)fKk?*ECw&7Pc^@F-%Y^X4RUCZL%sgZ6Q{pMmE^hsMwn$S}SO4OIjN(saCRvqbm(tDO)vSnVC&mnW(}|nzp7;WoEEjC~a27Hf=Vbvr0DD+S!`PqN7?dZAPnNZ4+b}n=5Lyr7fn)%vCX!n^4r$!nVO!t&MD2HKP`-lB|}|s})Ar#i%x!T5Q^}8~NY9=wknlyBg3H31);*NL3s3emSk`nosn*M%64-k6WzgcHQoaH>~Dcm7^L{8y4kx<d9}YGFCR!UrN_XH}SUSrH%2@?(dIpZ!@M=i4?_Pu#qXYK}hDvBkK$ymO&Hq^WKVpwlKullC-57izbqV>$S{cD;m{}7SSf#=DDnDjT?OFW@!zH6LV|3-rkY1Pj$e#(^gF>Uyjm5Ni;=Zwk%sSQLRZv)NQeCgKZYuMQs`}Y;2KQHloHhirYn4HlZkjsx^R3u2$TwNmQAI3{x>JMpiPgJ#DepVq4BRB)6`qCX-3ATWq1aX5NA8ZK{}gXx6T7S06`JxZLY%F|mz}w>KiAB&uck)y+-+I|fMu(E`C;XvBn7k}L)?1*D&ch2>?8MDZw$A1LbsgAkTI&0}T3zI5g42;h?ojDOgxt?t~Ui5SLEV^VBd(wL~kQL0oT3eiD~R3uSq3kD`cNwz4qHrOqhSlbq=Hj8X)^~#|(<<PObwOvh5-rC_2woGe9Aw*U~7Tz-7SAFhkz7`Bx*WKFZo93~#eInL1Vwot3Y-*-$qS)3GKvAn3YAS<mSv9e=TBdD?tXoD(wkl1wnkKat+a{orH5M~1Xp-7Bwl*<AMoVO>LueyntZQF3;EA+FqiQu{Ry11_Yei)<YTIcISW${)Vw*^98%tqZQmv(I8yhQGl-R9Jn3u~o{Eu2j*0JTuiDs(XYQw)yKk;LK$-d02k)PDTpJzwz=0BA9uXn%CuU|7?IUkx2Yqe8hvX}D4$8BQMGMH7YRczG6fI(y-*vvWqE*latKUlStYO-9W&Oz2tKbX$<Z@S0JHuM1YkwQ(ULpalo5sMB#Ze=)Hf)P*$36HKGx&XN4N_o4}C7v5c*7I(a`(Nft^&+F}YJ6g{Q3-5dy1#zCuFZN~-3Apa=b8Lvu}s>gw*KXQ8^<b^+&QHl?OO&xgCHzD7!G)yPY>IE{|3C1V1BZ-H}$!??P>fcl|7I0bWh&8H``OYa46Xb$(e7JO#Z2>@@CJpeDK3QbG_pa'
        b'QbZ9W9Lo$%zmBF_DJ1{rTU=I@XsawA-sr|QO^j_6V@$1#p<@`ai5hICmTMIeemF*m+RZf4{`PcMKe}Acue|k^NK~U((-AC&WHTpy)#zF%V>ZUp_1kUBL`IC63Fe}iEi8v16o13EQ2EcAJqAB!{kiUKz%fM>5ddFQNZKe-K}-=5JDmIOaPCF@gOYRe<yJbvgIg%m>p?eanylSC=erj*Z*_23`>stAl$Ii5SeY-**EU$C$8I$j*XL`=QH>&`SeBWvvXe6zXl!FF*#RP9keW2X7?K78gwT=@q>~cKq_K=7(lDVYm;tSQ_3u>87BmR^t}<hJT*7HgnG#4tel6J%0Z%3Fb9vpZb|>+WRXpfek_tpoA|NWjtUB%F<9RmTZNqE3z3+Qwvr1Dj7|BFcMhg4b-9p`mP?2rdUGH7x@L~sHW~yn%u(?$4E-5BZ(3=F*(uk2J$r#9)8JbL$cUR``dobrw85C4Roha&xfgQp+mgO4fd)vSs>6+mKWjS_2Ni0!`GGj^2%Me5(6BZ-`NEDVpENLjjNRty_gDGZEQe-qqicpz~Q6w0dBSe^#LHX6o>T#j5h-TCfC@JpOVzuSXsK%xY(pa^Mijx+MYa3!v(xlANP}<BaV^+jaA{0hQh>%-unbBKQCWexYZ80FWl%gbyQ5MCdQL`E?vq&w?c4*NFgo{S8XqZe%_~vc(*Cj>`A)_@B6j&*-qeUheP=PaG15k=lAQ-8Xm=c*J(-5K(2n@*!3?@osOr(n&MAFiTjY|ebL>VO*NMgYvOidxb6}e*kS0XZAYo;)36?1KHw1$&qp=tSh*O9j6%@IWY_2@6otK$Sh#ZxIODJ(SDhEf6sScH-wqN3VDEg`g`C}U$-sg@&T(kMZ+ZHm#c`Q3d==)14G+s%q$8knToV@e_<)WtDm*fFL?#8@aPlo-sAG-9L$n1u-1HKS5VB1T07gqZ>X1Z|148zN}aOByANjfzOv4U&peKqiQbK`F5rHk2Y!NXbz$#1y2aDImlb^Sc%`eJD3f#t@r)xy^HV(jhHm@~&vs_W1X!<!+l2QH%hLgnitgO(IH|#B6BBqeRJ?M5GAP6DgLjb;JaNA}jUGzWaKw<K<|h77a5+u|Y{FrBFz%A**7d6@mjGL_tPr3VC+9(uqCS2tXiYVFn)I-F??=z^Eb%NhL8660%P1&>-K%(FkD0A36nucN?tdV3AED<y^;imFSp|miJdc'
        b'HDu5u-t~Bqquq9ys3^fvjgu5<CQ!p*(L|VyVllMKFvcwuQJ^gW7_qu-%+m96;#|>2f;OgXM&En4o%e5=zF27_#Td&z>!gl#a@@?9IWmAI4M2#DcULxq;kP0RN%ZZxbIY3%qN1X-m7_+A23j;4A|!~Ysv}~;U|9tT1r-&91(Hs4c3_T)Ac+-KN`Kmc+QlXP?QdeBR9MM#QZ3zfQY6+XG;0MRZd}x$ix{<1fn3)kH2q$A`Fq=4?$F8-F(kq(-G2MC(~a|QIqL#&f>LablS+upDu}NAt8ae0SDBV2mrjuUbJHCevhL%ixt2mOw_jbo2!lk)zUy$Hqf~1a=QAocro=VAZS^WXd{b;~l(iI_C5uU+G-$CJjfgd%(UQ>^v5h5=tuU+wP-@0k-(J0@q$`}&7A@@Q9_H%hMJcGTCdR~uh!k-vJ6zc+f_1S0U@X)ug*&e9+i<tdsokP9Xsl75b0ZchO=A&Tb@si5yF$t{y8vcL3nC;GBqD*Su~^l%3NaOC+M8-d+O|^0(W2IkXx1)T*9{dIq|*orOHx~GYLZICh+-^lkTR6TWuVjw*tAKsqT5EKFja!V6>LSSHjQYgwl!kKwQn}An`=O7D%%@c#fY?HR-&0&n^p=oRtjwE8?8b~X4Kj19dAvyO&YNkqgpK+7SXM-tyaR>TSD1Qm28=m*g~<htlM-jqfl(49TV8Shh=uHjg@v$c2j04g#jki%56gxwkcZ$GgC>am{FCA#BCPXqiY(`s~Xg3u`5=^F{I7b+pVi&m?g2bMQFro#kMU)twy#lHZ^lb*4(P*HDcHvv7D$nIc!s7R;`Zis%5fT+ZeQ3)E35!n^A3S7TO@T#jI-Ed5zMA31dqdm{!4Qir6Tvm9tRHtTxJJv_`@gvR^TKZCfPTRkSN$*;TPCWmd?og`;a?+S5szOA)e`iZm2#RBFYsMxrRG6G2SGYKW-SQME?Jv|CVYg|d~kY}iq?8mvK*qKeuzwF*mQ*e1%@+FH_0k+j)SvPH5ss@T>OWo(whwx-EXVVYf(TS@X8I@n7!tWvQ}m5McsMzNzIMM1TosisJP+5<&sBW<^vU8QUlv>P_2%3Bj<vW*!LHlsz9i8YgJ5^Z9JS}IIfqA1lHTE$T&+K8aEWQlD=saq0i4Mkx?Fq+hDsEtvrXqjl*-qw8gW(oyuwkQ>wX*MXJYM@rlXw)Ae%hI*VgH&jvCW{#~5ScMnD#U1`'
        b'8)S-*Wttmkwkj(|s}*9aA&rRJMH@l1YTFvND{q?RVzIQFQdVOUk-mK4>&dy@$+}ajAH~Id>wS6c>X}55Z6&sXnN=2pS_=aZ)Kn}msLV`8WF|$T%+e^B!6FhRW{m_`%rzK|6D1-kvl!8mk^%xCf<rSU6c$l1V%Z}IhC-54Nt*_lBob(hV-pO9f{2nWio|V2WQ`V}u(T^FOe{r;j0H)x7SX8GQK;BuMNwj<D<xwZpo<}>rehk3NX$tjMr|8Kp*E9hGKFGG79&&?rgfX4q-85s#chE`Dk#!}HUSy1Xuy*MERfBKlLCNf$g&KufW`tENP<ZsLQ;aov1Cg|BNj4f*u_*^Xt6Slk}PD^2E<WgL6DPe8q!)d8&PR3jiMuK8zqg6u+tS7iy~2q!L{b$v9Vf<6m1E#n#Q6rv8x+k)v>f|Y(;9@R@F_a*p+P&u-X%0npw82%%f##H53%ci(0}(tZhYG7BP*s3fQ!%BQ(h<v1k;eirP{N%3_pafmv9}!jw~HtSPlNHBfAAMk+C+wT(uxjkb+iOGc=v6vmX)TC{6x8%ES?B4XIFtwz*VF}8~)v>4H`s*M(?qS(o3!K)^$MyRzIv9{5z8(KDvXw+>)YY}aTt5t;x7NxRGmQaf*Y*j^AwXs36TE%U(LtD#nSwmA5iWwrCXG1zQWujJ+$q187O^P!jO9f*QsM%UfNXuH3Eipk<O4ck?R*HigShb4OpjH&wOg`D(?zH!HvaA|54Wnv|TCmNclBlL^VvLDKBW)TDpf)Y2*3qK5T#ClVB*v2##iK=RYKuu2E3Wr@UTQYme4}e#YShD3^1f;-V%8|OHluB>R=8@^YiKoNZEL`va#yljNo=OVwl!l-q{TL*(nxJHG75tmZ%W*@8L_lt)M(ULF5%Isq}rWq>rl$uRkqj7qTG@(MYZOw=C3qt(@|P1kXn*#*xMDT)~F3?BA99{RfA&^D70g2ZKD*itd_>0v@+09CMh;5irCRcqb7vK6kGSYq>{xXOtNgVX*SU%zU!kEjBD<?sw*1Bg=C7&S(MF^#;mLutj&-uA!;ElQLP##!mX;SVp~v+scZpC&8euYGO#37HHy}YTR@>2qitx=Y^97=DK?{RqEiV)sMWDrLlj!0ZAPP7Eu_Vwv8|0(F+(iRlR6rV$!4O8DOo~-$gJCHHKJQ7wQ6YFMHaR;v8++F`E`pWOevi))+-cKRyLunVAj%Y6-KEv'
        b'T0=IYDlN5Si6~IY%4#%K7EOvQXiZT`w#j2g(QIuSZ5tMi28hBb7B<GVElE;QMH@5<peU+}#a70M+iEt8Y+Gz=R7Tb{5w)>s#)_j^D%5SFq^QQ&OJXWYO2*V}v=$AtYKk_+SjDL|qd{V**u{;av1pAZjg4T;*sB(#&|_%Ev0~eru0^A0qKid}lGZ{f2+^drF{q4Glt!e`YLeM2C7{}q8J0t18wQP0w#AJVt47-!MPiF!);7kVtYX^6sY@iySlTHQVzI1jY;9uEq|vb!B-o6VlSVPDWVBi~W~|kjOD(ZNTNEh~MlBIZCQNA2Vz6k@6qYhci(=L`qg298MK+-$RutNTYa3%xv_x7%6-L!Yt&*c?+R<p%BLSk=twzPMw%L_NLs?Bm+AA9dEwNa!jf|BkYArd`Z6#x9F}5`o6+~$@7RF&lG?vCSMwBGcV`SSVO=ePTYa3#*NdXlyB{5M_Y(=a^Sk^|P=jqbR%G}Mip}*T;^T#fo*4y|k?PWHthv~5CiK4b68rC+^RBd`|hJv=N3Koo}Wn~zw6xdTKvGFtX-bQjd4==ZSCFa(e#O!UDcB8NbPP(o}(U_4%6ovmex=PJMWo$ou=JmEK8ipyhrZTouZA{4xt7g@T+hUnarl9D=gdt2M18BMQ>6w7KLKw&vk`hWY6}HBv5;oG=Lp%BYKXYUW#8L+~uq}lU4l>w7P>>lQ_>6kl>9#Fk(rxLpJ4CR2@1H(xv({x`)Mcebtr)emY?W+KS}{N&Ss@CM+hsN`-&22k&o4$9*LQT(M$w|gTNG`LYLqA_*rwWpD{V~DA~GeJndR%><=wo<KhMhlEP-1=r-nFU^Jqm|d)kL|Ha~3f!`7PPLb~Ho%6i?V{?o_n0*qKJ4)bWwjBP~Qsj-RJ#)i(ZI_{Z0qwf-Ay!zZzzpINa6f1@^+MoOXcE@`xI^ZrsQWa0l%l{vT?sj?Oe9k&t<pn+k=YH>x<{gF@(s22Hf1e6*ne&Ey&{=*pOtt*(nEc*Awf$~Yla5nWR8fDKiNDV-V@R=_qh?APgEQ?;$82Ohsp;4GTf+%bOw=+ixA<V!Ti9B0SE2c}FZ}-cboW+&y^p%sFMj)cGWN_mR}#6yh_r*Uyy4t<nVBm#x{_$2&rd~X=2yQ}{QqArpre*earf=ZTjib=S<z9CMo^E{s8GKjoP@ulQ+ER39x$Ul=1bwE`ajdZb<4lJ`_2OMYID=k9^OOF'
        b'|GwVVKE21HXU<<f9s671_cwnG-;_{;ZzY`JLe~o4U!{EE^DMW?)8G7kHmF#zKGgz{6o)$s>_#lnl2s(lrIBK&jV>iaSzkT7W6z&?UUA{drEIwdNU#_&sVqe@OxRSJmZNQ&Xp+}<>M^iXMY9SurbJ$INwyIdNd#$tGK(o_OlFZv0Glq#O6aj8B?`zkH2(J7cU;tk6nh@c9Cn+m4o5h0DuQye*Aukb+T7OI(>A1v(UOge6q>U!sx47tZ5G?jZb_=eQc#j<HZ)p|2x!$BOGz3wHm6<6BB>~uhC$f>JBBlvMJ8-!$l5mADYQ{+mF*q2mR4#utZJaD#@kR+2Gts|R2nw1s}W;r`+Li_Zb4a*GFzuvw@sH~wzdOhRkGMo+Ns)ODJ{2HH%9e`qaAGW+7VPPj;G8D&fUu9W)x5qf+Cy~5TZQRQrS+$kZ;Zx=d|jW-gJn5r1G3yc@P=C*^%{oN|Ehgrdc6M4Jj*aSSuSvGQ!B)XZ?4#^Q(N?{F1OzERmLx)X6y{s8>u@F<G{Y8ke1U*PF48S+o3J{O!KN?DKD3m!@}I89m#w7IvvpnNe&;Gg;)%=Q414b%jQ9efkz=P;1TblnZLwugrm9BHGeq%8bhflA~G*qZZf8a_29^R^2ON*r^Q5^{$&1*0gJEXx1#ljC9TdS8|Rr6S3~MP$y~B_Lb~D>b+%OG;GZuI^?^Zv8YKco`*#mjIDwy#Yw6uHrZxHg&9b~fXIkMqZy?s7#NaeB*PL!$(j-=BQ0P3ZP^-wT2VHHtPom2qDVtzlQLjIMk5xD6jL-*M%!Ub7RJ%FC1}wY#i=7EsxU-F7@(-FCd6tY#f=FH1r|#YmT0DIghZIwvP~mUk+0?5NfIW}q7tHu7*VJ*P@`>Hn^SCBA(+&LgG6a7RyM0eZE7vDP==FiQAK^nNDEtOWBj@mHdAU=!bM1EjfB{u)N4f=*xHK*$+lS%l33M?XhopF7~4ceiX#>)B^bjb#!Y~Yqf%<3uh%vWL8vx@O3`gun#Dzukix43wp!YS8knjHHlVDLSxRMKqPEFvXf<ftCN)JRsHoV}D;AlwMk{D#q$-W1wK9@O){UcB#gdJR#9Az5OHyi$V-cz;F=UHY#;apnep?QWk!wt$sLIWXWYvw0po><cYZk_>=cRiaDptj`n*_EL*dl>j6`KV%3T&n+lA8+JC9I2Rn?jpOD`Fc;Yyh@ORcxyd=GnStC~Tos'
        b'n9|DGvwW~9+jW#nGK$#RltqhCRx2A@Xfai`WQNj}Y^!S7DQyjjR?v;AQrbghFU>_x#Wkunsy3y4!mF@Vu^O;7W(`b9jjL^qOscJ=Yzt*Afo)2*NiC$<O_a8l(p6hP*{I2)ENI1TBx2ExXxc5cB^C&=RwH9-#WJ-v!AvOBQ*BKaC~TuPR@+e96va<<e_PZvL1S%-ppXrbLd2m_QEj5ZiZQ6x3XDZXnTtl%7SXM@;@s7vS~e<Rm6T;RDfYW?opzChVw*OhOlw(9OrTm*6|hrmRWi|^XDKUQ;N3B`7SvT4HNU0q+VL&R=8difjpnGYD*0_*S9_;+HT@pu#|7Kyu$$*?JZ{)0;+XZBOw~QdTBIqJvr!vCQqi+YQGhEJp_s*L#cLYcv2C$imza5^jVx9vsh=$8&CiJ5YtfpnSPe>14QOK(5^cQVMFvYzs3}-eIyXjPO2rqtn{}6Fwz+p>vR7%=PQZ3bTU4!y4XI1DPOTQunzqs<EYW7BH6P^MU)9!POcXv^=P^`eJq_sd_}z{6Jq7mVtVxPf<(!Rc6(npJu~cgsijs>_M#C&ojS_06NHH}VB+Vq1My&?Mwk&EjSk*y*Fp#XRjHax`8kw0zEoHM}EtRz^U@fUlt+f(t)H0ZVHpeZpnuOYlpS`tx?$(Nk+Zfd|C9!RY(Xv`KXvKuF8&R*`<5Vb{BR0Nnn5GFc6s;|W?{U46ny^b5SuLwIYH!nSgX}7#eSN5ZHO#h(b(Y!&?79NYwsLhWnME^(h-pg7+GI|pfp8_FHwIitViF<-hNSN~dBkZ{;#8(7P^W@gYwLQ2r|o~81Ngx~$tl^8s~M`+S52!bRWfATZGj_HYXG1PY;6flZ`U8cT|EKwg8X*`Qfouq%}JvaZLx`)rrY?cyoez*q@h|uktHTYNf1G(Hqe?<qOyu)pw=plV_2xr6wRd8W`s3GMMOz#YAkC7Qz?@g5tfE3(rvM}h^pE)v|DUcVgzYh`EIGT64@5fvKuX+%}H3ck~YZ7#>GadEse1hSkPz?V<{jlq$0_tMM-Klux+DkM%s$Si%TTgH3brENwzkl28f6;tZ31(sR}BJuwb#G8ANCeMz)H?Ficn|q}yr=(ngD7N*fHBGR+YY0|bgn#inY;+M=};VKfn<!BJG0F+>rusxZ$jt8&$%)fG}AkfDu@qQwYiXe83Z0XB@JN-)gKiG?B!2+LGr(m_dT3s~6HV`Mfg'
        b'6w6~<8jZ1vh_zrzvZz+YV`WxqW~9k7v5f>#6B4M_DmKMq5sOq?TN_(xX38?QYTGkV!&cM=tYu|wg)*};vrw#MV=}WVHld}OOs$1f#;FAoh}ML*#-gnoQEjwqSld}FhO7pQ1vPD{wks4!t(a}JTFI%KV;aVzV+EC{%u^^Rt(2@QHkK-rRTX1nV{Dc*Yeu$<Vl`sWTN_cMXtp*sqSnSrHGtMFOKn<#Oxq=jqZP5W0b5kIRkTXB6}1hC`8Qi)irZ5eShY=>wgR>c7MZIRh^$u8t3?}QY9m@Ui&~3Os}-A3wF_G^j8kHQp=(L9r~hFt(OcYh+gjPPH5+89G=)kDQLIqSK>?!J)q_Tj5vbL)n^rd1(N;>unN}@rjiQPuwvDx>Y9SD<v5mBCtXoElXsR}ih}2q=g)){(nX*x>6{Og<BEhUxfGk7>MWD1=*;33(l-a8aYBIA8YFh=e*lkkPsCvh2wG`T<+iEDL6qX;~c5K=$lG>AL8&=5qYDa2pRTNs*6BaURDnf#+W<_Hr#w?ao2C-I%sy4-=MT1d8X(;<=Ol?iI8j5CC!xqLit4BY~`}z6%^~yHe7*fBb!|ljbS|#?(-|evb8|2!I&+ggzW4+n66w(sV8uZ(9T5>M2gwrflDlm|%1Y%%CMz%46D#lWSGO|S!XsC@57~5lQqZo^87_wVN+A2yzQxdVY6*40llB-78h=^GlsVE9k)JdYTsMf@YDI;P{jM26=u?8ZbsVy5u0!^`nG!`^zG={NQwvD3H8p*M&(jY1zLN?K8*($}XZD^vjQEf;R0c~S#qO_72D+QTZ7?##zkcqTyXxO!bXx7O^j238{MN$^lD#pNzVJ)f~R@Jq#lWfLT%|lknVXHGF*ifQC)rM1L1yQNB0-HoDV`|M=m6@p8D$LQeSlbnB7^vH0M#;9UR>fM4vNKRd8!fDxRBde=QAVwj0@1Rut5LIBX$qv1P@1D`ZAG<vHo2lU#cgFwR>4h*%4Sfgwk?V(OGRU8k*txRvv%upwv9!wr9~R1TNR93Vzg0f6|8Kl6x&v5vNlN6RxGw9SkalP0;!ZH$+e=!C_`x@QKUB7q{i6VqNW(FL=hE=u@g4MqLSMsn=whXv`Mk6Y*xgKmcr0MV6rGI0c4UsPoM2fA&eMV!u7p_QjHMJVA5MjR#{P|NlHw`sI7})iZodw)KxOTWFoX<7SUQtmSaZSC00r-5Ss)=i4CZ+'
        b'6&4KzsJ4nq(TilUk&_0LRBK6CHW4<#QUq;DR*P*+*tKY^%BEU2v9xU(j8ROjk|{}GOCrj|kqoW13@c_!Q#C5ZwhbCKjj1)YCAEgi&8s$`rrASLjawDAt+7p&L0e@7Y*QH8#f`R#(po~QG;K0Xq{S2)QMRLOR*f3eRg+N`+bL}uXrX4INf{<qt)-fPtTl?osM{1`td`1{+R<FK$`aH>ZHUoDYBs^P#<6Ldqe-aW@ingXj+1LwHVTM}G)632Xo%TiYe>q`tfnev*vV{cP-xW~WF!<RC246IN-Gm+jU{Yo(pJXWBGHs;GL2ZKqiPhOptdT-V2x<oXpCBoN=(ACu`QZg1gmPz6$NZ;S~k&9Xwp<#D-|1L#SximlC(B8DYam)LDI6e+gTXVwy!Q)qfo%CV<D2WHCq3^>Qpgi7-6<C6l)qHiZ(25v1=IBnu!>pMpG*lC5mmM8&hetRBAOQteaXYD^hG$iZ(XUQ5wOt!y4HrD;Cuyi%CW`qZ-)Ngw_iM8p*AVY|NWMvRYxa7NUZqSgL}fSfZ?32BM8xF^xo)*c%%IZK}4a+NGE_DJC^zRAW|}TUtvP+J;7?tYp!tEeRMc8VZUvjYYIu5w#YqYK<gDlWLhoY$m9!lVfPc(qWNF5^V;fNv(`jR8~^NQj}`O#-ge=HpQb*R*f5CqK%Cf)D~1_Eo8PSnOd+`*+va)ZL>C`8Y69x#glAWh}tn$hFc~o#bZUWl1j2xHRa8;C9G^_P$9J&7O`wvHoLee)KFD3OJ!zRpY=Ni|IXqodh1<ED3rw@)fFI$D$$Li)NMsnMvb&oZBQDe{p;8Dzo(9m;(oEybfk*PT4R$l`>^QrtjZfvO2(nT)P*Y|BvY<1)Tbxf3_`&c5t{d15m=>)HrG38{Tr+o`PWgJn`iwl%u<AtFV3&lv)hSAgKeRTB8|4|4z;XMqD5_$OjBeA)r&@g(>BSqiqT^mQK~d;q9&Av)-047X334BsMHb?WE9CD5roE6W+e$(l=SNo3fi!(B{ou)D#Xfew=BvxlX9yT+8ScoiyBDS+D%5<h}um_EV2?tVkFIjEJ{jggl1zjqf7*AMQyJw<K3;lJ<ja_sU$goe%4P_u|P5v2p&!l$h`9=VCu3|4nPXRA{5NbnvyFaZ5cH(jU}UAbc;w<878n*G%XS(l+SlEjOnS*&iSuqeC)Z_pqfOWn??&Vg(E^_s8LAS+&ddfwAoi^'
        b'*|D`<i|>wmb=Gz^koB-cQPoLpl`RW2lvL2IK%+*PiK8ZznldX>DuZGwH55r8#6crTqKzoj$~4U+Ovy$DB*?L&A&OE+i8PZ_K*$qDK+MITI~Gz+Au~z?Ok$8rLJ}c_OiUz5WC}^O`P`U{Nl29ls4*o9)UJFk`?jjESRx&1@7;Xb`Kz)wBoHg|eEDDRxfk9gI_oV$(Z5*f(bT0HhH7lX5hw;?{y1g^f0fSUrACBgO42M54P>Sy1%|K6l*1LqOh{d5{jA8Sij0W)A(@u8rcB6<B0*wVO_IoxNR&z%MT#mZi6W)$opTB#W=5tM5HWJ>8)C7flA$$<H5ANhWwLEXNR*)yQ!)s{B@8UaK?0H_MoBdy8I+Pupd?M0BGF2bVzNOY5h!9KQ5yn6Hd+Hhg{2Y@X(ULBlN+6sD4CL!+A<Wx!6gDAn31GK3<$uCEK_4aAx0vDCNUr;DJUdnhFK~mN@hw-kuesM0+FgM8)-72(gN7gk|;_lC<v&FQ#FdB*r_a;V`(!?Y9%sJB2x?-ReZMPQY3}4&P?+TWG`4`*1C|)73X<VozgLEbnm41qOhfsSDo(a&h66(Qq7Q==HqBgm`074cI1^7D9nIj22v4{xwX-<7?Kt=f()8On4u;^NuY@lAr=^v7)dE6(oGg=jgXO95GEw3RGYhW*rILCbYfYgkl4h?ET)Lak!EaYqik4<MNwkL$x2jc(wZ_+ut7%BZ3I!Vgwa+LRBF*17+#K3ta4RirHgKv(-UYw#gLd7*PE%$xvlcn=y|%L8H^b*7^t)(7!gWLG^R5!rKV)U`tDKwcNj|;Gpy~E9RF4%!k%oV>$EBdmH4RF@q6wvfTm*Z-GqtVoP>%{zVnvK*SmUdz1qY}W@cC{Y&PdjhFOh@F-5!H+s0s{HW;a8DSMrA<-nv#yt)k-lp9y%<zg^fEYwL~cPb*uWeq4ZDkRDz$i{?&YAS+Iq@gM{p<$ykqMFRai%Ddp%4A50$rUNNZOF#POh!={wlT6y(uz!(h@rC*D74EMixyH-1}MzYqay_&glI~}M6eSyMX_T_5E5+!X_`wIWsqV?Bqp*O7Kk(&LbYiM+OuV2-`{iZ9}6Ao>F(AotRyB`k)Xk~Kvf#Csv;yw0HYD8#2Y|FvM8k66^*o;5w;?VGHRn}uxODpNk(Q!RwG!ng{D!LyP7p7y$_c!BEQpeM8Za?W|B<|);5njr(N5r3o~qOiVTIL'
        b'A&|+VGa7)&Nuwo;Hc1j10?g8xp-74mNq|x!g(X!|DG?-m9sK_<9VA%NixQg=NhXi&-6%3MW`$XsQKDwQ-*qOUiwSEX2B!aAZ|l;mYgT{uVY)V!)s=~3RI#aw*`nC2+KuaUrp0Du6xr5iX<1upKSMs*^W103EowCsnl{FsbZF6OvKvXY%sSgf(N@tmrdCT~O_+3Jty@;x3T7#op_D6TpxT(0+O-93v8x)GG?>(FWR<a7MO~_{(XvI^CuEalRW>HkTNcK{VAZy2%^*~^WmaO1i`fpswy4&lVM}R7$yU@W_|m7aubPAATQ+P3ZHmlR%50%bJ#DvEM%xExX;#pSWlF7%)h^B3sJ2$dwI;)0wq>!ZjYWoIYe87CK!_B_tj9$wY<s%yZnWBoux(LWOJ>z<p|Y@4QK<t)Fli=MHpFVGLs^hTv9_xk8%iyxYf4tiO`8j2ZB2@1%EE<g%~)!!MT=}&O2*cVYeZW}TDgL?a}3*2v{9{J?YUcHe2e8)^DbSZSlG2_D9K_qMxwWsx0<geR?(TGQMHR$vI1eYHLzPr7Rs5Fmc-h%8(7vh+KMn%D;hOQn;BVKY@o`*flac4v8l5uu&tEJ*wt1sXwiz38o{-qHf3rpjV7eDYN9cNXxTNQ+AWgVCuu#eX*Amri&G@Av9>goV@k@+Ss|&7t1CCzj)p4QHLzH*wjwq*sI(hNsx^GvHm7#F7NEwXe)-!yZKx<Rw#8!BhNRUNEX|ErtZFeem9m>lY8a-Gs3>aMH3l%7MG!@zE9T@=5iDsnlSznxw!LbV_awcIgJA5dvtZhpl|w6Jt7emF1#Mp{=EP$gMpDtVY;CO=qK&9+SQM>A6oVBSiyDon);3KVim_;{MMjObEI?>AkqS*2hAo(CBk{pzsLZr%o^8t%S~ga;mbDt$wuZr54X90(Y@xCy)NLuPN^JqOqiQ}`U6R^UYE6|#ZtM(GC~YjQwrZ_R(W^za!COWo+ZCxXtrktR%V{;Vma&UsjZtF7wlzlDH5#po+h`injg_>kVm4ONR%+Hwv5XW|8rm&ZD1%i-sMa>dt)oWTF`|u(K}8!DEL#~U)+ma`D2h#@)+#k@S}58~7>KQ+(P}M<jY(0NRAU&6XpOCkDvL>y#F*0xEfI~ewH0G+7R6S^+a{>hl-owwgH|dw7R1?2rrRrOFKBhDF;=5vTG-HtsRg#INk;Xy&C!*%6wRd6Z5A~c(ql6}'
        b'=hv-XSj8F>Y(++rptVM{Yi$vz)J3(7n$cq#EL$Z^Oa`vG*5wA;zDyl3Qkk~W$^~YvN}CC=mdLgW*0xbw6xz0|8rBpBP$^lmn{1$J*;`P>R-%Mk7PM`#R>cOz6^gO8N{wRMNw(Q6QEG!*8x@UeOBN$otytAYENU@rDXT`P#gd~M+AL90ZD`b3v1$zlG*;R*R8*T5qflx#qg556Hj*u}T9l+xirXf|wHpS~%_Y0J6{t&TG_+ZY8jZCYw$#!#6cvqW8z#ohf|~<rvNpD|u}l=zvnv}bG@B^c)-^?KjTNmLLd_~=C1S~lqcbLh7OY!I5kY{W$!RUIC<@z9%E4O&X4SE!MzLhYY+Dpqi&)BOV`&7G*`&(ajZB8r!mAaC(@cz{)k@iwk!5VkVz#C$C`GJR#@iOgiqw|TV^rBKBT|J5D@=t5MzoZrY|WzDlWmJqYNKi`V;U{7kPQ)SicO;x6l5qZV^NgJl&eK+1x1ZU)EZ=MsM^N2oi!UqsEnqfg3((RlEt=)Ek~QFK@ehBU8{1FQ7qdjGf1>C5mZLdTT(@+#f^Zarh`;4)p>WPbvI38Y^FU`Q=--i(pJQXf=w}^z1)R^S}HRz(t<H2Ol>m8EGU*^G?tQ>RA`b5Lp2tvqD4UnR?O&?h*Gm_wozEDTLvs!Rx2ADRyArZsx~#P5u(;Dj9QJVG*PxJmMsNFvJo>B6iI3dDvh-o3mamiV_2;g#bE@INi3vl#ba7AMN&lt5u(aUiMC*tlSr0`v}|D7ipHZ+Vxp!|u^TdB1Y#=z7K<i|%%HK8Vv;dRQL$rS(H27y8lz~zh}JA<h|y>yDm28Xvnn=(6hbT%X*SrR*)5Hu6b8(!WhI)VD5+&OMVU=mdB<@bwWUyytyonSEu&VAh%1<blbf*>X*Hu{*2$=_giO?H8fA^5*_tL%s}zJ4K^WPIVx-7o0H#DmsWpwF#>T8@qhP6)Es~RBMA(9fD-pD9GgyrpjT>V~CMHlwST&0!QDj<aDmE-wqOl2(G8m$w(V~pXD2KY;O(;>MODSZ`(W4P%kTx|yW)f%s#)%6;QW{Mp%*e_jk%fRsl8KD0BUUsUL<M6FqQ#p;X*Nrs?OR(<+~!N>E3e*8!L?gM=gt-FO^SA?`=#2IwXuE5F3S0(O4wC)B<$K2Hn%F~#e%hrTFF+?6xvqJl3PNy1*=xkhC-VbHKuJ)L|QCtmaI}%D?y7<u>zKe#w?Jf'
        b'M8H{!Gcgu{GFcKR+9F5`MM*}2u_mxlYE4ljre+|quu-Wa7KqUxniEE%D@me?H7RN$EW=T#wo4U~#v>+~h@guZEo6<fMWRT>AQd4RWk#)w6|!xpHqo|b#-x~<EeP2XSe9*1<BnElD>l`wtXphav8xrMMm9Aev-7syvY`Zv8cN?P{A1NM63H8Nw*QuAnW?2MlSJB@(`YJXQ4nKBEw8(<U+uZH%?YY8pr$gJOsv~!D{Zv}YA|RqYelSTH8WZ*LW32v6x%7NmdeZ)im5|rvr9<^(1~p!M#O0}W$Ue6f~cxCqgpjZtYcauVvVwDjjbDIR9MOpvKA^bNfAU$B7oM7h_EK4!D=Ym8k0tp!~sb(4Su&b{x`2()37yPe?8=xVAdm6Z7gatG_b;0!kU2C#@f-gEn2TOtz9)BXxfdawX|DBizdM)60utwMyRbu*s8WG6^SilY-pj7k)va3izbq^76^u7l8vCWMPqFmHqoM^Q4xzq)h1<RDU?(j7C=o&jg1wwY=UbGF&U5<5)G1s(vu|GNt8??g4&BDn-v9(lO?FNv{hop*tF9$DnvwvQV}*pYeK}NSh5I6KtWMZrlyH02rZ)48j@v$F^mwwgv!_oHKL+og<)B;vte5@t1D4jm8n^RjLO=W6|-fuHk78q*iDMs+EZpIu~e2eilDSwHI%Fhss^o#O|xojp|Nd7qAMFkv8`y)wjs2pvYSTAO^R$=Rj^RmO)ZKj)v}vb)LJb@*^y%!qBR>)Xo^i((rPWTV$m9^16x64+ZKvVMT$(Cv8}Xii)y1<fVEiGt^O^_v8+*62&l!1h}3LF5n3&cYa2$vCQNM=u|-7~!eLC+hM=Wp6w=tGV$q_>ZAGm`V$nv}$v~S?TNP|;S}~&AVJ)L-H5SCp3ALiA)ELE4L|Q2=iqR598pg(=#*1nz2BTudSqe>6qgG9{YAS<mqgb}1Xt7v`t*F7ZOtEWGsy4Jms0$j3(QIvvB^yPUZ5E4a646AU*^D6#B~}GiswgR<Hpz-8l9V>Vqfl8jqM+HB*u@)JG*LoOZ5qi*rc`YqvTSOK+Ze{y{}pSSMv~E5OKk-R%wd)_8wHCP+ZD7L4W?C!iZpE-8qBm}qKYj>#iJI%LAEHgV`EW@)L4UP*wL_>#jT@kB}IsejiM|jGFCN;Hj7kL$s=vGi%g=?s|8V1V$@?=Hlu1aVv7}QMT(+BV`Q*JWYq>XsHm!qMX{`C'
        b'qS9>%7}|>#N}{5z8qu^RtZlJvjT=!=k*#2@Q5eu$8&GU)m`OIoL>N<8OKJ>T8rdksMWnQv#)>wvtXjsR#A2~%+X=LhR8h4WF%`BfSk)S$v5guuX$aO!89^+TP$<=!MHRJb1d7dArYkjOrC_Rz2C-tqYBt8(BpYa|D^Xh;GTR|#4XuqvqiTsQlVrxm#>tCVEsBCR#-mVTGDMo9H5M&JnMJ86*w969oq$_OY*cI-F^onF5unsjW*cHKTSj8dLpDlC*&wiFlx8Ck6HG=UMx$h+Ws4P(g)C|`!7^ht5viI;m>^h<f{BtMT0&*ADT;|mnTr|>Sj<cm!ZKu%NTd*uq{%>}Y=tF*O(`QXrb99rN|6*YXsIwvK}JeNGbIr$5fqkClR=QQvQVS|nn=h%%LJ*Kg26<l0!E7(Qiw^h7L8Umv4c??VvR+p*)>6n1jx*iAO)H&Z}zI@+Z$NXZ5664TG65)3{*fwLR4vtp{6Wo*ssS8V^MFLT#A6$sAO2Ah_)!k$|fkxV+7X3TTyJyMHQKfHjSfM4J1}&DiSm+ELB9rnpkQZKFr&!9o#pp>o)6b=yjO+JvMSfG86n62rP#na|IN=WHSuq&9J7nh|v;MTC`h9rbgK`2^Eb+lp{s73Ia*Anhi#RWR}A%G60z(LXnMtvq;#XENIv=mQ<4wGzP&EBCIVNh^Kh>vuBc|>zdJN1VU2AKG~gSR?3!%F{&mIWY!5aw1uN$h{nl9jTA~^)$ZI$QIMqApeq|)Eqs!;x0~j!Y`eG`nIu-kQLqNZC9qn>3Pi~@MPqE628(RV2C!0X8cS)4jZl^;C`Gm^qd^t1nrw{|O)4rR(X^z)NvJjy(TK5&K@x15lCiZ0lLjo6EQ=bWM$r+C8IeVzqM?FSDN(e|p*Bd2$+FRCDAOV&N*NkRq$wj7A_69okWsOjPdY$Lmh9Ua!WQRuB?)dpOp=mBq}nZG7R5>yjflu>Sc6fhs~9aCVkD%d1tbvIfe=)ZEiyD(NX9C$Vnq01`p=g4`TNcXeMlaQ1tqgnYQqvWWh)h;49#Fazu#AxR*j=tEm(%FsHPQ*R7)i!v81u6L;}q=qei5vGfd1{Elrw)gi{%o#)zWED+Ll_6*8L{B8+23$wf07uoWh-5fnsiDJi3Ob-qsGS!Ik%G#JWesAkxULrg;~(_%nEAX-shAXM!fV(0SwVmH??AFUnBKKOfl@F?z-P*ftwF(Wdv'
        b'P;T?QjhhW(h>{B-iIK5HnKnWQ(waz`jil63W&~}vX2Fe!&}yQwv}+nRB1=?ML}-i~7NE4q#?uXC*ppe2LHOL7RTxE0WU~b_lA|LcM5LP<B4(|5tERDxSlF>(&*xRyqY=NIS4wF#37L#Q&6JvHOsPQ<Qb9BzO=B$@X8d<cn9^#6D8id6QGl>j6DwJjC9!QA8yjlI+BK-tDz-FfEuu__jIl)&Vz#8kZ53l^qilr2BG|@^8fM6vjcC$VF@s{;3RtWf$yNlmO2kx=l1Rlegwbo4Wm0I-h@9go)ZNpHvo_am%VKRx+9=sgky|Z_BPI=2#f>J|+X;~<vl2BLG;Os;VQA4BHnojqHa4tQEJijYuxQB@qb4+!i(-uuQH`{1QB{&O2^uKdSkYD}+a*>@6^&a)wlPG@86t!&8&ni1#FYjp6D%rP0@kS7EmTz-1r|uC#Ywbcpxb3O8zdQ4m8zPyA&AY5RYgU$qisgfwz5{yYetJ3TN@Fou-O(U3fR?H%56=yp{s4HGPVjUHl`#~Myy4sw%IL3h}PODX|}9J4QghM8jWPNQw>eEVp)n}n@O69Y_PU9v{kWa#Z**A*eqHrMy)0yr8YLPqiC%ZZD7{Q6kB6h+S(|js!K+K(PLvo5u&kaDAr{WvH?u8Vq{w^s}?|z)w5A5GFhuBwHRe4v{<yVl}H7YXt60wtZFC_+hawbt5J=T#A9kUM8Txm#8!qAENBZEHc5n)MYL+sYD;55M$xYBO^i_~R+7|gTE(jov}<N<Vv5oeWfrkw)-^$>sU(UtXj2t}HZ>ZSV{C0vqS)4Ei)k^mYB5_CQLvgQ)uN4B5wTbmsLB<p(`jKu%!o2<g_B~UDABBKqSUfYuoj4oGX_Z3A~u57p)(D!AlS`D(lA93t(Y?*teQ48qgdKDW>al~)J7^aS_&;=8)B%97DHI0S%sp^wMB|BMvBRzirWKVLrrF4(ONds37KLh#f>J4qO@Wm5=v!a*(^m#u~?Z{qBU%7Ldi5nqd=OOV<w@CAvA`{Ga5wHQbJ888%2rveaEs&Mw4U|sM;!IR2q#GR@BW_Fq%x8VlApPOsFliS~fLks!1)48pRc$(HMhbDk8-Zu|$+qQpmDJDH=+UlA%mNlSQ}7n&!Wr-Gtwbx@=Hy`&_14jcAFcLSpW@V<0KEHquzu#<fYJW|<l)#<Wl~P*RwoTPUry8BM0qsI>)SNwHYQ+R2*~#b&iY'
        b'D`gt8*236ZQL$~cQ)p~0qhS$kjcF3mGi|XLwuV5VS+#AODwH!&&1n{_BE*?hiqvgb%t%nxt20*0R?1;bv_{dj6j-qqim1l6G-9+`DB4RHvQb#ZqN7o^(T!?l6cW)iXe4AtDI}{Jh&7^!8Cas$jA1eb7OFK-V_Gu`wHl3LqZ?yv%SO?YSc)qX3fR$T$!u1NDI&#`(+H`djYX8&Hp#4F(OO8h#St3BMAKFbNk$E_Xtp+rEKtKF(^Lr>v1=yUHZvrsqDvLDwIzyA`nPRnp+PW|YB6Xl6lyeVMmDr+D;sEp(k2rc(X5&yQEL@Nwgs9tO`~NaQ)bx3lSvkhi$x~JD$$E2nYL4C$uUN(-_E%bBE__3Ce|`-jTMxmNwid!(G+6a5^an@Vo=Gf0uT`;6-B6`CMZ(ORzed@VPZBZERhu^$ynIQXsEPNlTylzXu=WPZcRI_U6iJ@VzIMRXoXg6vWbZ^DY225$b~dRQDVup8&)YcszQlKpvqdmTW)G3flE^|V$6zRO+>P?C7Ee3lPh3sj8bM3W@0pKXd=msl_`)hGA$a6Nl2MWQ&F&yioy_TO&VlrP*PhnOhnBZ8+h%xWTwhPZ5oZV%w{u2jBQC{QK+b^V-<s2GaD8&F<{X_GbBZ$XxO5gWn#6Wn5@NOjis?<jYYAljR}ahDAp~Fqhzc`(W6neu~cJg5u()=qej@YYNj&VXsFgLtrpnUF{pzK)fI~tv9$$?(P*ODim_rWXtpCO8A=poWv0~GLa>%9ipDfWOsO)PVJukDK}A4GQAUes)dtwCWUyGqsL^9GG*uysA+!~ZGR)9wes#$Wv{Y*q5Ee=_Nk-EuiZ)1!6J(~CqKh=DH5(?F(5fRzlLbU*)D<;`#bOy06k{5VNLfhKXPb!F(rpGUqiEF>XqG~z5-x3WG*$?}kXl5-iD-huF{4TuGg8W11x*bzXfcT?SwkyjBFfTYLXE3v+Z99_#YT%7BGPSWu_iXsYgsjnYNE7lqBKU@#8xWCHX#tIizQ=N!A8_uNflxWD;P1hiYhThL>OhHqh!%V8&QpmXxc3s8mOX7mc?e$62w{+6_l(|P*PUOrk148Xvk9%O=D^x*_9C%BG}ZSGFd|^n5Bp;ji^>b3S!h_C0dkZX`42Yu-Z13#2aB!+eB3nQe@OvOruexnvki9pn{kYtX7S&T8fHhD-tDSwT(d*BWS4&qZ*@Y6-gUxR*KAxYACT}'
        b'+A21UuxPACvq)yqtZZp1GP7F=qgZNLgu@}2ZJ@A8v002}h}g24O|cY-MFyE<s4SsYnIcgNRum*r8iN#NH3lPUG+~NrCA6@kDTQNFN{x+V)dj5;35}>V6|jXCF|3lCB$m+{h{k52F-F*<7AU0#5u!%Of`S_eBW96gG+Jh(ZDkEc(Na`2ro%*Hjf)y%HI&&BOwoy=q>P#iQM8p73{eSMO){xAV@it2h%8{4lS!h+q>N)lMMlI)P%|1E>#f%<)LAIjQm`R5SuGki7}7FE!J??m8LU`MGbOQUlF~p%QetgIc5*CV&u-P}P}$O)GK~usO)W>ua$n<a@4a588$=<r5{pL6p@of%($X4IwexGHG?j~LHE&J28>Mp0Dk#|0Y|>3erj%sa3`H`Mw#8c&rey@ym|GP_ttBO~v}!2SqD)IuQZ38Lo|G*arCVd$w@9O{x@B#tU7;swY=vt!qHLQ;*0r&<icDi^nluq@siw&otfq+D^Ur&1ZN8PW9U83_q^+4)DUC(3t+B1KwHC1z7BwphZIoqgs6KyQ@lBPo`$LBVrm`B!g_RFdPi6P4{_Es>b{qF7u6FsAJnXdb0b;q{-Yyy1tH&i#8P#(;wm)hLh?S`XK#Xjah}gg(19@D%b-Hl0NRqIlQCXI@v{tcN3X;@qY;CqSDJsU*h@)Z?WTRr%F|CcF$!$X_qgpB@nOG>=sadr)%R;cI#fqa?*#eDevZb0;TSR-D%Gt%b8&(jajj@Y)aio=oZLzkdW|k?MnOIuU3RY+<My%S6rqvr1*wGsbF{r6Zw2FqNOV@33sMbxAlMPIvBPmU6jbk-UHZ)l)O3N&pHE(s&Y$n9B8q}3hRxwCwU>juEtZ1l-BH1yjN`$efwV<}xv~4N16r|0n)@fOgL?T;Ft5Jy<)nsJ}l&v!wO}0&n(OHEo#8jn?ZAMK5%~LfN4Vj>n37JD-G?;f+DwivX2tL=;rv*qJ-qs>UWR(GW$=Po`;^&?bZECV=+G%AZ6Gq8s+EXTJQV~RX$dgS>v}H}Yc4E}BTYj#VNKH{1l*J;=TGf_I`Oa`#_wQ`=u#)NTIGU8ziW1aG4;d*0Vvt5bj@`)(K;P}z9!O^z(#mBL%*WZbdi^$hF`*W!nflGvutfmbMMLSA<Aq)Nl+BXtVt+aB-93K3>3(TY?cHm)$)Rt6m~Bc2f4}E<dS-p~Ki<4sYp$DBEu_jC2AG0=;buZ(^Y{<G'
        b'GAxHoeYprCC@8R=g_E3?mRto%B)wG5(Mof4!ib`=BBT`sn#5{WnpQ}tfk)leNK&IAlEtHX?27L%O7}3j-I?8%MGBe{HEd0SjMEhqTT!wK*p(KV))W<3ku93cMKu~SQL;rUMME1kH7Ly~V9~IW%+|@1R#Q@miYCfb)-4o^O%i6=X|^pTjWvlI6wz&sd2;*i-Mh7`)P+VGW@(fp(5=)kxhS8BNVBwWpU=zmH?LYeKU>iI!uTnhQ|oQE^~8r6J|2DebJ_Bze6KimyDaPjpoa{&eY~**FsiU&NV_Dhky==v=W<0tiD`(n$8uvZG>N~z<EzxC3xUOX+qvFGvF*4}h$th46R9IWRX$5DKk5iYFo?ng8U5?D-<R^;d&gZJDLA&PLLQmA!`3-$R*t(xt1U`dWvtp*-beSxV|7Ya0t^(^zNNxI`xHDi3rS62H}kYwx%q{+{5PImFU3TaT!S}fCA#nLtIWLU8O$bS>k7ozTLUNy1xO+(suHs2-1X2dSn5dv9qm_8@imhA=b7SU`BbH)S?4_a!kKTkzj<fstMC$%41T;sM;x_@HI+gppi?1Z3K<d*L6eE*UIz*Op{CD?14p$9DWv?mmV#-VnR9aw#>C{K_`{R<pP6<TPW--MMOAzu;{jw@1tO3}7ll$5JiFWvhr@H)s;hN*7^-^9OKSYPv)d)S;i+)L=Y6v+fKxUo`MF?=lzF-5zGs(oX2EIu<UL6ZKGmUVQ4O^D^6)aKw%AzPU(S8Ww<xcZJl_ro!`mtxsun7Hv{_VmqxHvl{Ffm2^xZj0_>K7dP24+FlcVBsZ`=3X+5A0+Bz>rV-IzbQ4NEa79~ykG^~X=VESzZ_sav-#9BT8t(0}Cz4LMvwXMb*@Uk2z(qd$lT5gGCYL1Z3qZyk!9pD(i@vN_Xo!AS|2!vPyA2+U13B-9XXKI-~i69&vG@Aiw&H|9B1(@4`!_Tu8E?@i_McvntKe3Zyuk25*r$10IV9Za4|VWJ&^k9QNi&*A~Hh&}q|JkG2Tfu{sN(m;oZvYYtN!fFO8${*o_1Ba=rt<uKXLkKJ<_qUb2+KIM(n>kFfR*tdOTJql}-dbvGg?X#~-fYmKCYP5#C#BuqSd6BzS}be(+zWa?%qg_6>8Z8+`B~4k1oLvZci~P_c8-Tbs<7D+xe6vLDJ{GR%h!k;%J9SYZ+m=vc=Ob>QQ6*3XeN_+LuD6NWk%v9LC#r*?t*s$'
        b'{QR;fAJ2qOr*DXl0}su;$AM6DWJRqzD6(nT<*X@?f-+KQtdv<4u$a{|SfWxxFtLg>!l`DAN@M4D=WE(bNs2b38*0X;Su|RT+GrHjv-!3-zjfScWXV-xF*6KiWDKF3QU#V{DVa&5M!C|MGS)UIwEXLhk%l$=yLQa9gDlxuH6f;gjY7?)GRp~>QjA9XzI!ZbGZmRtnr&(-2*K{IU+=E7Ye{TK$@uLNftJQ-Q8bA((t^g4BKx?M$sdyJ*jf@cS)2Ur%*#=WCcf@Xilbt!jjg6d7L8H1<*ZiMO>-4;Hb~n^UoI%w8a0`sN+fAg5u$a|tD#_)tNdGbVoFVX+ofVN3MA4%l8k7SkrEUc7H#|gKl|%^*27{})DqgORzk1bC+ln;vushBCc?B+TYdk(&ry8Iu-1!XZGGt{WUZ{sWfJAJtD9)lNk*egp#qYUDMZ$(G)oh^Zks4yJ2AzyvLQx`Hkm~cY--dNu)|XftlG9Vt%@43)v}h@g4nhzCfY1jN@l5Tip`pvP-ROMnPLrNV{LyOP5sw(v=dY|wFcW8St6v-tZNk}5{qsBZOo}rZLCsO4Wg`CHjQG@MXXhVn-rm0Lt4vNQ5CaABQ%6Q|F3Q7^MX+cs4=lnnKCM6i6$^5l2L@HQB3=<&s@z9*J?zJ%xK2dkkVMuCM#oXYQ$?rwG|9XNQoj<N6Y=Oa1>DxxEji=X#|sN_~x-_t&JNM1!*)CK}2dXS{r<w{_yp;>mN30R-nZ;KGIIaO{G<_3v9Di)qz+kvZX92)wZSu7|-_DZktO{N-3Dq*&@cIGE6XmZBZIjD;2gM#2c-JW>XCP8%S-k;Xn~;W|%Y%0MgxEbg`|lTExo6trmW9y2P6)rKyS(+a;QXYD*T4X*SWe#x{zIFdD^ZlS!{8S4h<sDF&7{>2w(pAyBNQSXNfTZ4t7H#;jJT(M7F`ZH8LXQnt)Q*(B2uwKk;|(XFsX#FetD+KP>lLR%?PTT5y-EnwLxnzl;?VwhHz!jv*?RyM}1^5!;DqY7gRNGnkqG{ag=jf|!#m9mx@sLa*2+L5$TNvOn@3Q=T&7A0nojf$-{qc6Ye?<;66sy3Fywp&#;5wO(QYQ_|7qZDkUv@Id2sLE!_!IEPOEh>vNwX8CLrWD^xo^Hz5n_B5mYFKQGY#PSD8r;=_D6yj2O|h(PV#R@*WhAo=Mxw=8mMEBoG9?nGlT-zkR#}r!XsEQBWQwyk'
        b'Ce5KO1&NkMs4`m2)uOhj#T!x@%C>^D6K$(nEsAX=w$wHv*+$z!wAEUTwYCdeV_1k{$%3)Ar88w=jiRh&5p6|nR?3ZxR+Lu4Ew)J5R>~I18EtK9(wkCP6jL@<Y)v*)+fgA_NYy5`*w)%M#cirJYew3L!W(LhwAvA{rqgECv>RJ0*tUycEU?&Yn@d<)!)dLx4Aj6x*r2AxgH?tW#kR)Ai$<WelWZEQWo?2etphfyD2bZMOp`%kGFA#T7B<nXjYK3x3SzQ}1x=e;(Y1?OsH;ZNYXyr?YJwo6Rw;^Yva>ZJR@+IKqbo9vw3`WGib`81z}ObZ)|Ir9QHZTVQ$T8)YEUy0+Y%d7T5MKPXjTJZR?2LpZ4t6<Dz;*<Wo#9*QyDFkX4Kj>MWkgLVxZXDWY)&TwW6suvr-h4Y}rIYrBf-AGFq^atd=ooi5SXET3J#un5L~WBt&XtrIg8qF|<sWXcm)NnQ5hFYSo1qvLR_U*4b>E4V2m|S`CKE4QMS!i)hBEwko!ZWYK7-w!v7eZKG;7Z6dK*k!;nZp`_a_Er!816}1+vRc#Ae(pyw$wk?pw6l%sc$zy71Nw5a70&PWL+h$_cSw#u8v}|PAl@x8LHkvey(yfY%YZ|m|L9G=V8j8`hRYus+t+B0GlG#m7nWc<V3e}rd%GjAkteB#UTLorGVwFlXVA!ORjGGCSm69l%Ev%X`plsHfYBsGAv09?rNnp0sjaaRXMiqsStdkNpC^Agc)wWj345rF6Y8A4Z6e87R%7qgOTN<&p#A?N{My(NO*2c*ZQMD$;XxP!QMrBcG+RB-xjZuw?qJpt4H6=tvCfgR&Ik#wyMt57aX_|@{R@jqfEQ(5tOEjk2S_^F&G?E;)XIpKQGp0FfBcaeywNbVt)nd%WWYkSWjMOVuG`7^zG>M{`G49(}HpIxbDU~qVnW|e!u(Zoo*vktwHd5MyXcoe2DmAtw61Fz86Jo6?q}8=8Y*Q53sf<evO@(YJvsIyjn4ne#ZEb8+Z^Y+r6_aeAH=b+QirnY!oXVElQmfcoNzHAT6n?ih#gdJ+7ON##$z;aH#Kgv^#@f-WR*hR0m|B?$ij><AO`DcWGMOjw?``OlpR(k7l8Yr4nA;}I-@zm>BbQ*o$9CazGU%fy>-Vm#S*en2S+?3^8I22Qu-37oNsC`DSkjtVv}m;&(PMA(*HhiJR9ZEN^VjFz*`#6R+M0B_{Ofk0'
        b'u$CrDHb|n38jE`CqD?T3nliI0WN-fU&0be2jFM`}i3qe&YAja9jgl=JFaA0-kLOj*7N<_p8X}E~Nhu~mX%Z?;r7il^%_f9mgYxUCG7JuMI%};)0E0GC`?b*K;!#A|C8pA%Hl&IZSjuRUq@f-`IY3;ZIju80lpS>STwOwpmMqg2_jF(9b@JuDqdgaPH;G$Hip?Tk=S)vcjRcUiQ4<(2iji1_gI8SaBNh(TM9Nmuq9l~-DhP|4xWm)@bn;QwkC`cYRe~&o6U8Yy*`U{0U;pjy`|lnF<T=0P<_iT3H7GCNO~@<}MOcuMOGdP1XrgQ8Bo+eXi<_BDVuyzd7Xf6b$f*%c3ng=1At@m;OIAKkbmgA!N2Q$Z(X?E-nPP%uBr-PN^L6d&;h9maOv+-GS~iVeJpa$TW{@<$dvFSj8(+@oO+mBD<16^)4WQpGbd4G&5Zerxf}iH?t|Y=|b-Nl2YBXa~jk6i0LQv3(SxB++<Y_WlGNThTVkiCeZWQ&}{X478NtvV!*od6#2&zqJ)v7gRY;0DM{>{s6s~JX1DVe3Tvo&fmMNx_jlFGd~ORlDNSpMGKV<^Qo(z~3N(*{s0Wo8m#RH3TXp(-X@YPJ=yZ56VIvbn2d+R7;-V%tW+tQd`%YQ-By+AM7*+a&`w)J0&6GPcUaEh}MJs}->=skRoj4OK0$S}kKO8Is##Qbn0fQKM|i!K?|kklN8k#DA+lvaRKfB%38$KRZ`8$Tkvbn*0|kj1{ti;}7r>%5S4YAqgPE8L|q<I&7F18L7h&q{u2#(`Kctprp1|kJFUYRB!(kyUu>~w&mwijhc-<=Vx1NtrjU*trq32GUZfQHnT0UtW;W=qAjT_6p=<YHrSG*T-Qp7kkO5?1u)h&*)*j&x+q`H-4w;<+UZ*nwHPxkjg5<ASvJPC7!9okwNa}^(otyEsAjYl+BVUxjg^YpXtK_%cNLb8Pai(}@mKX+L7Q*!b3qU1ZfMFzlHaXvMv6))NXZ#crj|{zW+P<GoBhqWiA(dkUy8NOq%6}DejEN?ZILvI6(&noko(;qj?9P&83@VFq?%!*%n_7=#4WdXHd|EEu^<vuRL!y#7BUi=W?C9VVfx@jEQJzkX4Klew%Z+=Cdsu6ZDdx$n_Ea?n`JR(YiSE?nvJc1?lhf9X);?`Eo)OW(Wx4w+Qb^vM$(mRR@Jn%mb6<H8z8nK+Qu~-YK^j5Oj?nqHYzk}'
        b'DArI)qMI+ccGgi<vNo-oL~TloMo2AYWVYKCnwf;Q(QUI7ZKx|rjVv-$ZB%VW+hX;`!bWzvRhr8xl59d#WQ5r%u|O7qTV_i!fkClAD>f9=BCOd>m5s9$C}zb0Sxs9Q+CiFzP}xjY1vX@`C~DUn&5p68+bJf*skLphOH(r_T4u({t)oS&Wj3U(uxlpPSX)*r8l=@*GBnv0DOQMvrWK4+8&ec)Q(&yEwn*BxDz+)MTH8}#tlKD*SS&)=jbU2S+OXAGWoe>TqiO?1wqheYENpb!C7V!Ww$+tcEfWnE)mf`H$pTp0R+dvsWQkXC%1Bu@G_zLOSfGej!kc86Eo~Oq+ifN*QK}<oq&2Lfj8NLPWgBH;**3O|RwT1*gw|UrMOI8&*sY97tjiiR6|9YmS{li*wN<Q{D`Qrou+vsHBGIvGFx1v5l2Th5(rrw(CKkyFG;FbH6SUV%ifoY)sHHSoW{PQ|O=6j`Wi(onlQ0%q4JoAMawBA;Vo=mklNz8)7L7oaKn&QZ%1TjX77KHvrlVJPS*FpMOKG0&)r4(|k+h|jMKcm9FFK92$lGpg8&uRLwAx0>zl|qqW+K{B+Dh7Nsj?QzY%5r^D_TvBv8pyTvRX@0!rG>?rp2(WrnMHsEsdnL8%eQ5*=E=hlTewhBr%$sOBM~i-K8jHt20=(Dk?R;?qZpmArY3;Wwf;#$XZ(_Y;3e`GcwVNSu$FiX)s8Ltklrj+GQ;pX`4!tG=|nAYfZE(YGhW)Y?(9~%}NxEWm0Qs#APuoS^}`hSxku0EmWqVBCym*Y6_98T8bEKh+}ITWKE3{6b4X~AhZD5X_So&q%w;EGRT=s)HQ&Z$S5|9BwlUQQ)3k*jU-JaWU+-d(X~kxNLZrDl-R6ElNAdQhS5?<l#w>Zn80RZ0~Sr9*&&lgh=z+BK}bt1P?kM1Q>&z!iyE^LBQR{G5}HkuV=1D=BpVO>|2zKL`ddEja@e-0)f*Ko(rp$EqiRyyNNY_aS+PkONK<J<Qw32#$x*T@HnM25EJm1EqS`16X(fHvDZkgfc%dy}Oh~bjG5-4HMn6B|uJdgaq=;y;AJ5MA(V}bo>f9NS(X@tJEh9pNOBj;TV<=N>(KAU|Yiz{^Q#G&ZHru8MjjI@~io;2Urjm@UlG`${)Hc<!Op`TWtWavLqN0M?18k`hX|$#=LXz2*+BS_?pxDJ0jamyDf~2*mvYM<^Y-p{GS(db8'
        b'TUh{+nuAuMCdC!4SgeLC6^&@swT-N8infbtHMAA6YD*TvrM0w+YAnL7iEXq>fKwYOvRK;{SjJ@-DYCV(HBz-~VvU1hjf&Z{);18firQ_eizTEA0ZPKQ*eK0x6}BqXA-0XGHnD9+#Z=17Fjb<6D8}1FgqDj`Yequ0)NMf<YDUdk6s==yR;&$KO)A);*4R)*i)ht~sDn`&qSYEQYbMlcHKS@-WC2;JvsP@TrDYhRnj1~1t!A|~lUX(j*=>z%Y*kE(nHn~hWk!(MsEZm(lUBuJS}HAz8(EsvZ5B4giY0=S6r%+&qcW|dZ5vQ+q*9?$w#kcXEL2sBu@<H|b24j18Y)W7H5+4WY?VgV$ZSTEBAQmwYa3YAv7(@Jv9$#$w#68Yu5aUBm5s7%Vz$K%O|=R(t^H5m`R3my5)#VIirY}KQiO)o*|D@$7^7<tQEg(NwrW!vLYZ0oe&+OQD=h}mM%(qfuH4$GD^VD<ShQ;lnr$0RlR`=fnvl>TXxQ6E*tD}6WsPJa%QPY*X{jtSK{P@dRJJxuSlTs2P)tD;v0$TSukqQvWv*c>7zhMnW|-8Zk+DV;DvL6jn?}tt39M>nLok~rB!#iGGicipMy64XMH^Dk)-j1TP>TLFw<_CU)walmtzyziQL7dNP}|Ji!%HQ$I@svsa+7~<CaQk^`oBKMTC!NSim?^6ZH=R8B-q)Sy_Lw;#YT)NR7}xSOvUxu>0IhSWJ!q>%N3@r2FB2Bin47*8nFd6V64<@TVl4^S*Tiz8r3G-MWYt9SlZiW*R?6wR>daJ)*~}fZCmBJjcglh5o*bcHmqu3CAMu?kWrKhHWe+Xn_E(5s;z+)wPS4*Yi$;*5k<C&HnFo!v1F1qqO@&f+eXo&ZKB%6sS!p~8W!6XsS8qVY?T(pv;`2(?nu>4O(CaT#ci8VB*Ka-R@G|~Y+|z{*0$8F6l|+nY@1azl3LpbS8#W0w@Xx}6}BW46`Ojk%T};kL|YI{Dx|uHL{;ce9V%SbfE+4={oU5ln9{?#?Vw8_OAIENN~0KBV37n1W{oPD5NV>RtSm*1Rw&e3O|h}I(>0B14Ye4>X*K5Dx^`3zlv+@dt0VUx%lqulmfI0ZHcHk?!pj?FGFwL2*wBrG5*liZnyd!WSk%!JQbe?v)D|fgN^MN3F(}(2(W#_j(X}vynKH<eCa8@CM#YVyHj0@RLQG`RXv=J+izLEPL?YGuHoHiu'
        b'k&-KIBcqysHr;KuDl%$jh?f2B%0W=tNn*A`M44%+sMKMTCW)yfjcjPG7SK{PDlL+RRRvocTVq=lVhyC*QCO`;&{xY_md4nMic@5nNk~}Q#j$OTYZXzd#Z+4swlx~qG;JGEjS;rlDABa0O{`TFv9(1OsMHpVM%F0Q%9}Qntih}sRN5-mTSn2bQKM9)s~FLvD5GU!nv5%K6vDQ~swAp5HJNDJ8wIQ^twC*)%&CmnlD4ExVxXx>HW`g3saREF)@dn<D-sG58%1MAps;A#EL9t7B+_Er7SLN$EuyPM6|ty|XtgqmOjxjNV<EPpq?%TZjX;}GlVdW;v{7WEOrj$ZGfOKPv|25V8Y(n~wE)eqR*bAae~!;BrA=0}f~)7>9@%BDJ7#hbB_m3*MKpm5BC=qKk*sUlkXH&W!?Gq*d77MmIF{RzmTjh+e4^~zC5Ft*l|~t=Ha5~)Ek=lwXw0pR7NoJQtW^<HVQiZqwyJHhDYUJoRZ*)btTM9_6m3Mp#b_!`7EMg5Ag0DvH44p10+JT8D7H1UTXN+l(Xm9J)Y?e0Af%cqqe>E5QB6kJjbmFd*v+LAQfS*NGa^>B$y-=4t!S_G<&?6_8)=x-%-b}iY-%YhOpQRnOGIj8HcLj>t5N>O-KlA`NSavIB@)@ORw|9Hv20YDFljP|QIRuKWn_hB(-zpVwvDPyRBF}@wn(jw8)VukO%|kzmSt#^qf0Sp`P`OjW9N5P-7;!6Dk>vj#u0@!u*{IAGL~CVva?mKEnwKQQI@4PJ-e8t3fpCEl9pyrP@$B~lnNTQ+FKM^AJ<~C2}Z^s+i2Dbv8|&UQ8rUDZ5tYsV%XR%MVUlnYK>y3*tRuPV$?~oTW|Bb6wRd)$Pt!RV@Vi{YODSA(O8m}Vn%4wt%^Ftjav#WVN9mdRL!xoBS}n+qiEWaO;F0f6kA0_6q^>-Nnx>A)|4v|M%y8cQdG*KS+;_b(TiA3w5_I5RyL%{*^5m;Ry9*HTPtQ}D<lnQGAVl4&Xu;>l-mM^Fs#|Cvo>bZ+YD-Ls<O6LVU#dx*|y59sAXUj!xU|n&7@YbM$uMeqh!r7Y9`8TD>GFknOT&^(6J>7*{f{S*+E!sMr8>Nl+C1|mfBdwF_yMvD{X~ZOG%}u)MfXT$WTR@S|%AoYTIfGHYn9aGa6XcQq6^8vV&2zEvd1x*-fc;yZFLBZIX(Z&7xLdrpm;!t7C1YEn8S^1lF5T'
        b'TFrowD7H|F*r@`oP}nPJ7A7sJwF+%jvZ}?RLYYCbwqZ$Z*;2B?Mp;R)tXT+>MWoo-P)&<7V<T-Mwq~Z-O9qmrl-AXmqPE7{RzTLpLMBLsq)ie;qgj!*!kU7Ls=}IOt(dIQYN0AIVvVBK1_c`}QE4{OjcAib+iKZD$)U8XYL?P$3A1BcQp;k|jjKXMTWTSwmc)uMrU_A{A**evEtr!jXi-?yP%8|h3QIJU%FUwKnlol*Z4_-917zBjr9oqB6|+-lg&S6CVuF>Km5ohUR!v~p8%EZ`)>h4As~EPEX3ScO!zQIuF=*DssI*jUTE?-H8a8FIwH5^1AyKWcTDH-vB+O}>7NboqgJdnGOKNNu#Z+w&rWsf(X4zS`q_J9=t1Bt7va=aMTT@}BwWzhAwyG^`7`DWvR8W>$%t+fwnX55XQCTgGV@Af?V2x`?rpif_Y*s4-wx(7VjY2F|*49>8Y?jI;2}Ncw!(mv(QK;1$8mWj(%+Uo@Rcw_T6{96H4K~qLFtJ2Qw!~C2ii!&pGFY)Rr6$cUuDVzv(Pk#b+hWve(I#Y)653jVie+sQRAWZUXsFvpi)peXjcrIpwK9#iLbO`amaUCgVvM6~rdDf4Wob0AWX8p8#WOV-Sk<;Nm}0T0+X~xbRbsY^qOFS-F}9h7V60IrDk_N7p^7%5jjdy9v9y{fg9T}06e|L@+hVrGrpBhq6jKzfsYVnStTs`xS*o^ETH7?4s<E20P}?gg#-f6@l(r?c4TxJRCdSoOu?Eo-X)3mChSJkEQ&3hLQMQX&7PA!0#R9fbjaz0FnVDNLsf}5ISTj>?S*upoHn!6<8IssYv8-EEhSoNyvtpJpS(?ihD?tQ}R7II=$fQeKGZv#@h}w;6)wUJ0QIgrISw<C@P*y7pVz9+*#Ed91jAV-1hSi4DV5}9kWnrrn){<r<QCnuFRxl}wHdet+Ra*ksji}jMM%1R!ZBu0%N^L0E4XD<tn;Q#it6^IPYO82$qgYbeZLzT%D7K>7schIyiB`d^wzZLM1va6S0VX!orYj|&jA}JZHi*)jMvG$EnvJ%jMyRn`HnD6~qRN<<k&#OqS&YWUr5L1E#<ndb8Vg3FMPn6d3el?3RSBZ4ij843lt^uw*w(<C61Fy_ve>0fie+py6<M`1u%Vc?nT?p3t1PP)v5K)<8$w`$i%DuWDrK_?Y&O{&D%lN@wI<dzi)gG=Xvw2%P&KP#'
        b'WUFIo6|!tbwIgXIvbL*bN^Bx+5vsOivZzxsOf?NDl!GER+N9Y`WhiRalw#1*(Gr@9QkZPiQqpQkjSyuqF|tsxnW8pRX^hiKixH!37}ho@Ge(qRl32=6Z5k>ijKeHS#Re?0Y|<uWloG@k#@MAMQCcXrHrgy!8MZ>jQi+->7)?P;sH{m<7}RZx7K<9wEGT1U6D-O|X2zpwEhSirC^TCdsW!7oQc)(9SS$gOrqK||ENMh!#T!u@CeW4(6^&9_jj@_+RI5p9ii;YwVA#}XqQq&a#)?+4wlozbl31k8D4~SZR3!{TN==B^$)Zgdv{^M6iy1T+q-HcxM6^+&8e&R<L9&2I*=A%!W{Of}AdI6k6qK4K!)A#znk6KONogW73YLhH!vva`8f1tAOcG#16r)B=i3<T^Ln(r5MMkWei(^tlB_$Zil!%yCWN9K<BxMqf2*@D~gD5g!22%{tlEp%sBt;BT$(Tu_VvV$ISk)U=4N0wyVv}q|XpC*BiZQHJNuy%YShh`L1caLw*vTdhVj~GDw3RX=MxxPC6(L5=B_lI1#xaE06JbR(U=fNeh9uJ}R>72vNhKgeY%;deAu>wE6C+}_qgJCew#sd67RcBQs#?I(vous&Y()_pQE1vCwl>o$F|2E7#ZgU4Wo)KxOi;|#m}0h3n9?zohM`+(*|lm0ro&StQA#YR)wH(C6iTv`YAJ$(v4t3AHp*sdQwptOqOoHnkrYOZMk14ARf}M)6^&E@Lv2~HOej_ft1Ti3(85_Qqf}x|8phbz&6G4j1!6IvWdW##31em$%rT>BHlu89jRgjZBWScyqO@!kjjIKMi$;N_h>Al-)RkH_CedRNVJO=cv9gBRv9_g96}C{Vn<m(?sg<a;MX1|g*tLqqRxxPXCL>nGZLwC1WZFo=Y;7A^n4&Oh3`Q}rMopwB(YA^-8y3N~i&0prqPB|E8Z<$fC5uK#qAePV*x1_}WYM;Yw2`GX6{aT9sL@j>+R3#W8nLiw(Wy;F)M(h)tXmsnWdOmogJ{~pYebe)U{RH})u?S+jI1$=(W6CZO{yZSYQd8;MWWS<1~phVB-W;CD5)%CS}hpXEon8QXtAvp);7dOgKEZ&v5ZztYK&2hv1}GLv8s_ZMImZ7h{>^%jV8v6MHaRrMv9H1prcW=6l)gI6&fR1H6gM=QKM`|*w&)jDJ_De){Tu7iyK9;L87s3i$;r4u^QDSZDK;K'
        b'XxfcN+QqbOV6}s7DPqZsZ5E=eVm8#-s0|}+m8G#%Z6yk9G?c7jhRl;{%Ufk^Hj7|0RW_luEjGlIl3KMHLA7QjtXL?qZHm~`S~V8YYT7j#Xts=)+9;F^p(KqEFl3O0O_s%E+fg7<VVh{J6Etj=GMiA9LK_rTAx0p@8AipiV2x>&B@!%CRF*JnMU0@8sMgrRW@AK}HKN9`w$WJDDvMyYiAzSdilbUJwt~_`VxuOagwe8WX__d;sMw}$MVW0F!C-@GG*zhERwHbz#ZcI$Rt04<YQjd!)L@~hm5n0PDM@UTCY82mn-XnGn+%e+${9kNR?6C28d{Bt*jCDrh^A4jv{Y6NgJ85&YAY2QD#nXZq}ye(nptF2l59~-qYBtoVwl*dvj{dM)f*cYEu(5Sjf`lFlx7k|V{MCBWhw<S%Ocq+m5W;1CRkz`Oju@C%u<-8p+vP%7~57glC2X;+Z7nwXezSOTNcV&K(^M|6*fZJiA`!o(4}mtTT<9Il-VTOOJ!EgqS}V0)H1fgN^OlnvsNjnrfR{dwyerwD?~{p7$PV!5L+c#BEc1`QHs&BSeDgW3uzkCt%GEZjhK^dmZ(<BD<zps%~Y&VH89C2Q)O&zsJ2MhhQ(VZ$ZVS1MWDutG)ff2(K0QgMzb_+jZ#)EQEN~uGP4zpO^RkIu&tV@f=xiCtyrT4s%<1~64*9Y)h&r@QLSRCD<;HIv9wXG8jT5(ENx_{wFRgXQK*wvLM?*E+bqh}hE@qHX4zQ98Ia7FRgD&n5mpQ)MYC3AF%_)J*sLp9s*5nJk_b_@Dk!zFu}Nzcw4+9ul0=L!NYMz0+D&RTMPpP^Sb~azD`>H()ni*$lM#bKR2tebwS!SbL9|qxMyS$kX#&$VYZ}^3shBHZQz$iNYSxl9VkFxdHi9%-HiK5hMxqLeiwTX3Z6;8v!C91SrDl^&TMdP5hQl(WYc^#x+M8;|+Oo4GVyI<fQdY@hOf+qcv20?fDB3N9ZH;Oyp<2aJQECiSTNt&dir7nOW-W@fgKC>=Q8qCfL1@X1jZzx50T#t#s5Z$_qNy#mHf0SWgqcMsp-R|IlN%LAg0NCqhNBuv(owOo78I;V)HNC=D`ul5w$-wXQ5B0ul1++0)Wi_k5Wxk4pv=f@T4AC~7L6DznKhIO&6>7hLki8dprKW^)GJ_C6}A##Lt2X#j6tfSM4@f5T8J^UQEV2YX(L9B7L6sSv8-A#'
        b'YQkdCgBr<O6qHpJq$rfynX5^vHlzz<LAFS-im_B=l(dzMO(Pp(s46J}HAO}$D2mZW2(U_4+Ki?Zg)?d~TCi=SP;DiO#?)G)Rid(M7Pc%_HZ7ux(NP-IScxr3M%u>OincaMELsZKpw*^TQ%f?o)Y&bo2{J^Du~DOILTZYrwFa_Sw#Bhv)RQb#5rUQl6-L@pqiG{xwHr*ejjU0%6=qRvTTzWztwj}$Shg*Vq^wqE+i2TkVzeY|TN4U38jB)YjV+2+V`w(4P-NR;){SFT8%0HmqiQQ+Eft}a7Nc5?W=Uf~jZ|3;utucRA!;gRXxk_fW|d%|mTf|f8fHsLt&-U`lw})JO&dk5RA{K$Eky#<ZHq*aMoBSBO=dJQSw$FSEhrkMO{pwMq_(8cv?NremRd4dHq2W@lxirYG*VJ*$Vp@bOsSe?M%JP%fsIKCWd_)TYKvnLQd+i+QEL&g6{Aof5{B5ui(@2WVrn)buxz4jqZZMuNJ&x*izz0-rW#3!5^QMEXv88WfTL6fq9n<zY?VcgM%ay!HjI`njfloJpd(0`EeQw}Ad!#|iX;-)VrZGRlUos@wH1mnibRu1p$d~xXvGy3iv<S7Bq(hd(PL2p25DHxCX{6+5;9_FX+mZR5MnY>v7|#FXpF*Cn*=6}nI;SpQwb9?5~C#<D;QJ&!i6zpV2n&!i!4=Otwyy(TLEmCsFQ5U8H{C&7RH)MMNKr;O(sb)Gg(ALtR|FcN}|+8(IXk8(nf6Bfh7%MDWRB_NG*t@N^EJ2CQ+(oZH&n+g0@P^ZD~bB+aSpkN*HMxm=ppurIgk-q_$*@i$>98h!sj@vYLu4iZ(PWNr04%iW*|1(Jhlkpk%aaN(zc5Ln09sB9f&>C8A?kp-rNRNeLrin?{nNl31`}6Ky4IRAWh6Eg;!OWWY9J$bu+nOrWHTBS<XF23fTj#+frTtd@<5Ek;2s5nz#$O&cW?rkHIajE02R8UjW^i86|18Yo276+~lbKrxC7NtjuoMT(J47LkOM(rFPUrX&am2_i&Ul4C`SML;Gbz_El;WXTIH6%%G{N<}hhEGV;0BL$K+qCsg9N|q6+GfO0a38b<lWi+NN*+|$VqM?LnM8$|CG|>`iCQKN%V;PnjQ4(TSQ&Fg?q+zpSB9zo>fUs7XCW_J+RW#J5BN9m@QLN1wNsWauP^DECpxYI;luE6#n^SB<TV)nzNoJ<YYDQ`;G!|P@'
        b'q_m@DnvJyDBqYfdMFzGZSpw3EDKW7urEF~`BVw^_2@=^^m9j-rGT0WILm0R5yE9uAk&Mj9$}I^}B^8q@kuoa9i!xw_WTu)-+HA5?Nllw3sW#G;gK7<GHmfw6Hls<lQzAy0TN*V{XpOToF|cJtwHYmqEgI5*rllke7FfX>Q)QSb6*EOCv~8msP*h^1LlmZpG!rs_G;Ay-X{IQP7$p?J7Lq1em^3JbkfkC@S}7qGp%n^>i*1V5Nfe;AOI9t7vm(W8QB5VN)uO0YNM(acSTd7pHYS<0u+gog(Mn0RBNejMDMgD#k&=l6K&5P0p)qWch_R&6vn`@X)}|m#mPv@gNsU;f)S|3rGQ||ETP32KQfQL0n@y5!l_tSh%_53vOC-jMHk(MSZ5u>OW=1g7Sy)h-k|>KYteGZ6%w#1*i8Ey^WP-+NNu?G>64Oa6nKDsf2{R@VMV6avkyKhWS{foUL~OAoVNoX4jR;k!CfhRBWd^n}TE$URmYR^5+9u6OCP<AM05BrS3{56uW|qv6QbJ*>VHpiHv5f{vl*&k^Q4&!zNMVpr*^H9Z3n<FQD`QZiVu~?}B*rYzM6AYaVhT*j6b2>`7Ey~0l?hFiC6yHv5KN*hiAZb_7LwH(3~dP+G+2t!lVubs8A+HhF^f`EtXZQN*3oMi$tH~jB11NrMMPT7h$*8%lEw(3BsM7wYegxICZyP-MkZ|q5r~Z@HYzk=qej$QC5Xh86@oFSh}g9lAd4Ywji{KFMNwwP+91<yD#Ea!R!b;W+Kq~u640VajayP{XvVF!3dU@f2Bz7R!LbEJMyRW3*3nosHH^_~ZAmSpR>GyN4U!uvw5w{_Z5st`O-(^qrq#6tD;a`V+SX>Zjjf`hjf+HD6xmf|B%+4O6`5M2CfeF7SgUBok}acFv=)tHL2B5wVv}vQ+R1DRTSS{|q-<5JZL2F9wGFi?shChjv5aEcG;OOJ5n9lpMP^f0B->=QY@jw)!nPYJO`)@BTS-t;Q)Vk+OjZ@ODYl@fjf%-z7}cn)ts$!zr8e6uQ)LQfY7%CxwU$+Bp(aVFG*;0YTNtfmHLDie8pT*7+iX=EVx*%5wu-P?qScL2t%}<l8nhHzHKrAc#iH6HMX{pTs3;8vtwyNYjk0PfwT-6R7STyy#*;y+HKR~eXwgts)-@3nM%IcfH5(?;V$@Nhv5ICbq@is_EfpFqM%vL9&=#n*OBR?3nu~13'
        b'p@OqDW+*E*rpm<?vRf#~irHIiqBRt21+-LcqJX5LShQxeZ4?_=+M=wK$~H|JG|(GGq6n}XD@7HcOl=m8qg5FzVm8>ZqY-SAL}*(oBr>#{QKe#rC5eckGZGA9B~6gp4M5qVvuTpWtz#9fVyqFX8q{rS!Ks;BDAk*43T14PXv+&xYSCK|n%dG<t3{C#%Q3Bu5o~0jwo788S~dYBL1RK=Y!oI7S*qBTHY#k^HmhZ9g|IEA&0A$`+Jy=jt+7VZsJ2SQVvUI?HiU}NvRWe6#b~2cZ4%27Y)ER-3NcNqR<u^Jg0NL!3u_iO)-;;PNn$Hv)r#1*$png)T98%}*-b5tv{==kq@t+QYiyfn)rzBOENpEiv|uYTv6MxU+LB9ZZ8j~j8%8yvDGjw76`~@EHl~#tOK7YSXpIGE)fI|1N{bPT5o2s^iqKF|WTHxB8Yqa^k(7wgSc6G}5hasBiXh5ZWD*gGQzVqbB2+foDu~-rMxfR;7K;>8Y$jB;nrNWWw24V$Stx|nB2g1DMu>xAnQY8Plp<2rjTTEr#@MVPTSS_YDG0G`15&I(O#-6SL8cT!F)U*MSlY};OhzKci%8QEu|_N!N{ZNwDXKLZHY}B7){U{MDS#1xppt2X83ZDxq9LL*h@qqr8x+KnKuu)U2-_x&QHac~lBlt1HLPuok~Kx3v}Gu>HbQ_cF-i)PYE~(xmWI(uqNJ!Oqcc{b%3(DvF_|e9q^m}<iJHY@N>e7ISkq=O*v+w_WYa0BG|a|^i8Vp7VAD*5WeAH%g@loi$|{VInh42>O+{fMfixtGNtDx4GLe|Ino@-tsM|)FwFsLOLQIMn%4E?}8j_}rnl-Xnsf61`)`M(n(Q8D3jY2`F+flVKNV7|5+em1w1f>Z^H6&n7Cbf%gM#Z(0Z5t$}HH~etsL51GRz+(G8xp3~Ev2%SwGEM>rD8>vjZvc6Ehc8xM751mDuODFYLtz(G(|#1XvQrRMk^adV<lRRM%b#0Vkp^`D;UK@%td02qf<*5H8W^6L5&)VL|Ty1MUy3hlE`5yDzIdVl*y@<NZKqBji{i}G9spyHBwnJQHU|MCemAMn9xy;jFwCgn@JXBMmENXszS+a8xj^Y$~8vPl4#0eEoBLWw2LH)nVOc(8(B6@Qk59VGYHKQsM!M%TPs>CV^OVPSw#V?nz2M=(HPT8N=szcWr)#9MY3&*F|2JxrdF|PENf|oD;Bjd'
        b'qXkrJQHm{NV`FWwl+zZ`qS0at8aC0k!L}_1*sY4iXrRHdSkb76#xV(_T1tYWXt7dS4G>ikCZiTinvJBzB{H&9n-*lIF{~`wSjmy7#>tHqNf<?m5*sTrM8#rM)XYrGl1oL5hBgZnSfVNkO^DhsSR}HRDAHKknNd&_NgB~qZLy80+J-4xH8QnqiJ3x$Hnf&Cu}DR!6IP5yv=S3B79(s_8Zkz;Dx{2Pu~@b&Y>{jj*wK?Fh_sm_MNzFJRgl=)4U-i~s7aG8g)w6jDKIkBYZ{HTDQL-TTEtOk+Z7tYYBtnkQ5GsoVvK0BENEqv*@;mmsU|{6MnXj)l`$<wB27_1L|Rs9CTP)Oqgbs;j8s^#SPF|#XtoKOG@BK%qeVp#trA)_rbV%97NpS@ixFxKCc#k}2*O6iDX?OSiZzX66-r>zBqk`fO|cayhB08NDk!$23Zj!WjjI+hRxD#_S*tM?ZL2i2wpwgZnWWhY)ri$&YD-y~wWJjwMWWOii(4yEnW~!&1r?1}HIo+9*j6pEY+D%HC9$Igfh~-ZQZ0%qX@-jvN@Q5YsS8n5R7S>#)L~GuXx5dpHmumC5*msES&d^vShAIAHl#J9Vj3Zo*|rpISQWOd6KzPF6fq_hjB43ST1hQp+XP_6qP1gMjkLpREky#AR9d#HSk;<aGEIuiX$HkKGh~%*q$@_EqS~WunIbe<O(kMr*s>8a0v1wJ3T<Z5MvaNA*u=m{2{J7a6tu+|qGD+<ETd{7#?wh)QjM}Dlq86@W)dbwF<Vx{Qw?iovWb+F7TFD`4Yfv1sKza_QM8mMgBGa9HjR=hHHyuFF_bBrQJ9NSVVbbY##XIOQB{mhvb3e5grwP6vW*FCGi+MLmS7f2#Z@+CFi=Yh+Np)AGHA@rHnv%*EsDvuG|Xy2VXV-#CJF{(G)*d-D#%npF(FeGMvGfuv9(lMvm<L2RxMd9%MrCvsI6%>(TvkjMvGdRmYJ!VupyyPw2a#nW}6WhHls$U(2<g5sWxc_+LYL#F{Y8UZ3(ecS*-@f3N)0oqL{|iO&SrHsxn0;greB8%Sok$Fp@2jr4V9*(PL2Bv0G7CMU)kbEK^G<S+bfeS!^L{R8ZB8MX4)cG8S0|%_?Y;BWyBbDAGwGm}(T+F%X4n2qGGp5ml8a)N4j%5p6SQ+h{eWMvWRHWTR=8V>HCdF-1)jRWn%DFqhk7s@PC%6>MT^tk#XS^J`qT'
        b'gs9s{QLJNWlu@=LL{+VgrKYURmcpWyZIy<m*wwZYh|JU}sacd_nz5r|f(?yUi(=bbO2U$m+M7{K#WrPPR>2m~W>aY@*+$aLtW#APLp5flF-%&88%j$uNwF16R;e~AZBemG+AC@)u%)$0u&Tz^0jgzMwzA72TS(fgTWU>^8v+)!Euu|{TLNn~jf!d;65BDgY!WKgH41FjLrVq~hKnhv)<D?XO)A+U*;H)8nAusXBWVFbwox{Xsx_grZD}UTnQByQkx64#pxbSYwkp|MY^=;$V64JgSy_{5Y!<R@Cd9TyY?M(V%^Ofw8knZcmda~NY{hIPvu%``Vnr3LvNmea+M>2=0>akXQn6JQjcjaVR0~>`&~0qChRE3_td(roTNSNL%3A|rOKPgNDwfcjR5on|u}v+Fw#l)!Dyfx(twy5Qiqv4*jTVw5i&`yFYeBSCq}a8wu|X}UYAXezmeRJwtkR<vrkJZ1Doq;{ZAOyDlL3rslUS0IXe%0msI?f<XvCXIs>!yBHZ4rrt1(hmH3|hYH8WPtWC}KF&7#d%#cin8R@6+@D`_ogR$**P&04c5u}o2vVOwlXC1osZ&0=jfq{fpQNR(EyG-g&S6l&FLQH@eFZ6UYGhUnQsOJOW*mbErft1O#st1(vFQ(;>YDVjrJv{g;ENwtzFVp!Wt4HPk&qLNLon_P;um9i~`s}yR|Y#UXwO4<u(mdZ9ITP=lHwNVv|W>J#cCbWYJBB-%an^@Y>tWj-6rfh998n#WS+Knl*RyC}`jLHgPm9ed3Ss6rBYeOw$+E|gAjaa7DgqqVDLbfHbl%`h9NwH~LYHgCmHc^yiW=Vv$#RV0%R?23k63tjyZ7FLhu@#s_t*sHN*c&J^);8Fx(l)BtY^K6Yv~7tBme?h!n@B5W%GtF`3KoXiHH%dnYY`D`v>Rlpvuai=VMQBOD=>sM*w(aGjcD6q*3njrMWWRk5mq+XteV?WvW8KL+L+d|u@ePRO)V@)%~^?HrZ%>U*rGO#wWDYfvl5F$QL2iTY6z=PkO~T#%B_u6wku;+!zq=DD@mHLRVFQs5w#l8l8q)YwHT<>uq!2Eu~D%VV6_pWQH{37*2S@{EU2|h6H$`cHX@T+O+^s2(lKfclT^~pDTE7JHk7SVuvoEU8*3KYij7+)sitC^3fNlJO=vALgfi19g|>}tCK<L(7?#OK%E@6$GMSaOYFh|dEt<7ivIS(V'
        b'wk)cRu#H-ZDT3NXX3D^$6lFBF)TXAut)jL~t);a#6J%O#Ml}U!F^sKZDoDuM#<h~DEdheFV%nI^mQvP0wTnY7ku+A4#j$Oo*)mxzqiHo!R6<6uZK^1Zv|AOm8f6i!lTl0t#5OBfmc?5sR<_YwA+l9$sGABl1r!*jZL+bpt+r8$0IiLxlGZChsM^@J*x9Hwg3(6G304)fjawGPTWFbVn{6qDr3s~rAq+v0OqrxbtW;LknTu@{S~jS*VO1E)4NaqK6eXD;*@~l9D_E_fTG=g=X|yebZLLjUs$~k<lx&bCs7S43n`%&|Dp=7n(U8_vO-XE6#9I_=Y;3hNQJS!=l4YjUYQ|};Y^_OUX(LP}s|uh<6@_flTH4k_Mv62`X4?p*DHBPumR2fTGA)@~D+*|uY}RSBG+K*du~jsTmfF_XMA2;7K}^Lq#?fONX(Z8VWr(#Ywv%i@QAVs5rW;H%8%b<Uq_!5q+ho$(BUv?)*wqHD8Y@QF#>J@HMzL*Cswl#?hS0Wc8&hLswvA}E(V~s9tx;8qU}H6HvazUBYGzPs%*qsFQkc^a+D(#eZ7`Z`HJa3oVv`cBTM9_5$^~IrLr7>_YfC0;W<^k>+hsE`Lsn%P(Gs?_YefY#%uO_y(=A5ZNmN>b*(!)^YD$K*TSnF}m5enhnq~%*OC@HFO#@A%5X!VBwIOOtCZkf#L9t@3t71kgYTII&O_i`KGYXb6i(45?tZHJ7qibwcP*M|R8KtDv7R9ZKVU*S_gBB|WtZksIZBe$yHL+^jVOv(sK%%w^D3++eMHxd=EV5N3M3!cj#Wf36ifsz0+KAZEwT&98O%O#`qeY`^YQ>GB)-6n;A)2#oTVY#B*;`qaY-?FeZ4sfCFsmu65o{>XSw^j>tW_IHQIt(qlVcW!sfxvHt(BV+VM7!etVY{Ltimu`TNc!6#cWZFRGN*AQMF>$Au$%wRE8obwwXrSjS*38v24o`T5StqZL?TbuxzT?Qp}n*4Y8SMsV$)^7E>}tNKs~LHe)Cj)muWA)hK34R>+%en5{(wvtvtZSrw=wFat6GOh}-!B1sZOr6M9WRGB0innIIel*A&^HkB1=nl#jjMj@sFGD#YPQDl;2P?06IwvAgBsw#tKMy(rcZBkVxHq>os+Z$On1vaf3#Vs^Rwu-3M$XijeX3G^8nv|B?P{pQGV^-L)R5NJUwg^chY|Jo0n+36oGG<uOqLr|d'
        b'Q9@N&7Sw7YB8?JaSYriBG}y&~lu&A71e8J>MvbBi7A&(iYhtxgq?8*%YRZ|dv9wJpBCJ+Q#S&OF$YrdtB2<|+ttBy;8JkSSmQ9+mwvDW8RGLi#DJ+(1HX7Av)(u9~!zm`)H5HkafwWe^O`^6+Y};wFwUpY{Ld>yjtd+DjC1lZ6i)9T+Gi*l1X0t`4(`c4!Odwj8W~O4r3N1p`6e(6hrp6YglWhfBjcv5Df=fmfnw5yQvM8w)wkT~Z(jwZ1(YCfWqBfAV4ArVD0je#kD#f&GShkAMwx-KiP{nE(t+87glvp)Jq}n1(Q88#s5|+x^wrrrv*wwa8qiqx^R>I0?iz*nzQl^wzqiq#vO4%`O6o^_`BDN|vmeHURiqW<$nVM?RXtG*tv8>XPn@bcbWsHcTHcg`xB^W81i4Cc%Y^=prU~Hzc)Y>(e7Bw`sVVN@8D%jdHNo<XpX;V;RWTMg~X&P&02E?_ctg};PwFcCiT5A+FESfAeVNF!oip6516h<^yG^MGPTVYIDW@^BhQK-q5#SLa{lT%7%B(~DQW^IEqjk1e01%VVywAm_3q>R%>Qw_E%#*9$YZ7Ho8B(aSqOp_%r3k54I+Le(I+7e*Kpfbi{&9fD?DIsJkN~1=mCRmeAw$`%QXiGGkZ6K|Z*wCr7VMaov#-S|IR#;?MNwZd#&83;8lG!HBYZxdtOBpPSWmv6Iv1>-!F>P2fYgEmmqS}d;22xaNtVxE-TG15PrrIqnvrQVaY}9K*NJ&{Kl4N2dOC(mRVzO34SuL_fR2FFl(WtVr6JthdSgJ<atwd?GV%jw=Mv6+Z5vol?1xXCn*{PDnVTBouSj$zJMrvl(TTLP?g*MvJm5RvPwTiZzEuzI@#T#W5#<dzPEjEnAwXs^HwUWh>i)%K_n$fXRN^GW+HcFUdWu{=ZEhY+Nn*x?hn6;u*%OYVyqLGw~Weja%u{Dt@&6<{KDA+AB#;K$#Lq<(xjS||Ji#1IqTG=+ulEx*GmTNTCHb~26Hd!@LCec$ZvZG;Cn-&VnRgGDaSvHItQiZIc08xo4Ekqk^P_-jf8eyfirq)8%lPh5&)V9hKVy2RjvV_qp3lyU&FceaXjRweI!8EawhFXgu7G({X)TpCUXpoj{(^*AHDVe0vjTA)6Yca8;sG3AX%4SWXtl6?!*s>)?w4t!u6)HB^+fk~;ts88O7EozR8(NCY+ciK@m6L50vQuj&'
        b'B&4lk$&G6$GicU}Sq7z9t46I@#I`X=uq$o0ti_W7WNo#DHnz4AvfmuqlH*HS)@_DtMvOEBV;PLvh>0pm6J)k6YQs#~8Cf>0RcNeQjW$$cQAwi8noX=?EU>C+sA+7aq|Bs^twy5DR>sw&V_Jk_w%83RN-3z*XiTv-Qe{PK*r7JqlGPQOK~SjEArVtZhDKt<LZwSanWaUgtcf9GVY5m|X^FKlSc6QBBV$pSn-#Sgl-jKf!luyL*tN3SR+=^zn6^TwwPLhZi6s+cgIScMWQyBKB`aYT#RZlYG)*a}F{4F6h_cg3w2e~IVuGZIm4wvEGLfl~gDGM)Ge)Z^wlg)gFil0Wk~EOgV-jpdjaW9s%9JrPNu?Ccn^0m*31vVgNn$L9vN9}?lAB1DVI~SA7?oKnX|TeZMVQvcwIrFQBW!6ZMrDlJOGeq1CdR~LQM~0<YeqE{Z7{W}Hmg{z8a6UXw%Wud+N&CdYQRxVm{U-}TGqo>3Sd<VHqEF71r3{GnT9KD1!m1#W-DgOvSg;!ZIY8@(Q9p%gqf9C)wEQtvmn~oErP9(v8)-kWY;ygKq?YRvZzXm%qg^+Z6%BqZ6=FrSv3ibq#>GBtthp&nzSatw6LbOHB1nat2A25(At8rLYrb()wWE9V=S1gYQmWytXXCaS}j44*pmgK#c53xT1;%BrJ~T9Gij4s5?dmo*d!ZcW)`y+i$;;A%&Dlg7N*T+Y{b}Fj9Sc8sD@I@B+?6MDAg#+F`|oEDmEsHDBCSiWLjD*6^*3SsVtbbnI_tiF*9oxwy{Pwji$+FjGF|hV@9-EnM)Bi*09Z!WdU0nTDDf&Ojc?vwTRZmvSV5yHY-+C3`T}aXq2#~$zaU|MWVD;O+i93GK5VDMog6fWoBzeqgzF(4Y6e^$zW3fqAiSKTA7M0#B7oxVG*chgk@1$n3GIuDX>#9ST#b4Okp+{!%0jeg|@LW)+|ygWsOE7EM%F96KZCnie!nh6C~0xHi*=<gG@}?Dwtr=CW=ZDl*Nq{VGRVO5lxhdG}S8vLSm3a(h|&~vYR3k5^BJyZ7hgF+APe`ktL&MLm4P+Gz!ENB+E9%sW1`-OpG*=N+mQUGL;%k$U>qEWC;kyiVY=*Qj}#HB%>jsjFcsULrJlTG;BjCDPw9;jMGgtCd}D1l1mASq@xsCRuWrct!UA<h;3-vvoTGXR8}RjR>@IVVF1lUnIjm|G@_#wRBang'
        b'lxoJUMzoO)n>LEkW|^qitkep^Sgfroq?%aDY_!^i1S3+hOsz(?$+odmO_@PULZL=x);49Zh}vmIlBI~s8f<E!#X+<~D=C^|WM+}J4O=r?Le@yB)-?`{rVCJPV@9!Bji`-dD`7yap|v*Hv>KCXl}u_@qcpKw7_?^5w#ltgtVY9PRk1W>VOwKJG=W;yWs74{Y|Udvv}n{-7B<;fQi|JbQIw&iODkfwiLy2-+Et(yV>WFj*|AKbL~B-4Vpztlv{6>Xn^2WSCZaPoq@pOJMJ%ebHpZAth{+XWV%V`EwV5?G$joVm$rg)ZX3$De0kT-IZBevRWX&d3Mw3ZKrb5j|G-A^OSvIyN!z8BL5nBqjm91HAC`K|<B-%})0Hb9qU>hRYMzo__Dg{e1TU9eri&~5st*F_RV$v*)QEJA_DV2n<lPhdfWnxBCR%~rmu-Q!5P?JR#tzy>FV_@3WHmqT_Y|_~ZSk%Il*^=8*NRnFxMy(YTv6~T%6jh;`h^>=iv24;Yh{oC~D3XeVnpTun!&VANrYkli*sX<Z8nL9+7Q{ssHa673H5j!<*{f<(ZB*N8!zd|)64sh)8!)08idvY(HdxIl%PJPw+KM7IVwj~Gg>AKCP?*VzDJu#xF&d^7L{Y6ph>fi!Ek@Z!qgxv$%Es0;VU!WIHX~Vu8nh!sL@5XoV#dj3f)Pfe3vC-#ih|gfVxnsmw3{nxHmqcVny_kY8kvluRZ7jZZGwS9Et-)?i)Jfrg4)Kd6|8Eo#I=oCF<8|`lOn-J#Wt)~)(s}nsVr*2u~sUk(_-39qS;GorLs0fF+*izVu420jID_UnAowQwH7N%Xw^)ugp3k0vr`J$s?oHxjVxr*Xw|aKNX;8kwrrHMBDN*6OKW6p6|k*f#f@3A+EZYm8yi&{VvAI5ZEXu-Z6w=Z+AWJ}X|@tpRwX9X%%-Cx%xh$}VOX)YsVXd*m{zN6L~TJD#BH@!(-^F6m6XPzG%GZLZ3eY9tz|1{Hde&ih@?ccRBg2s7HLsT+JjjsnkK~!s+zKftgI_xLlv5XR>^EuL^djo7K>|RZDnlA8!45thOLU(Mx!fg%&nO$p_Q7OD9LPXSlZZ2RBFtqv}!DDS}S0xD5^Het)mhp8$`;iTC8oXSV^@dg>95IY--G-7SvHD*xO9DHH%S;V^Oh+%41a)iZw-4TE^RAsWFUXj9X};qQyyUR*Xj0HrpE7jaVWoEwNM^'
        b'L2Y8BjYMsWRTwsi+bAf~#?_iyhOF9{)wVTZMij;<RhwlPD%jeft3_zotwFUEZHlp5MyzTrqg7)T(W;H68mP2r#i$D<K~^fURtrTI6JjH3#i}DlX0#QP30To20S1HuOGRab2~ifJ*rc&iL{>{}ii>41ODe?`M9R$Cv}oB4Vzhy2lxj6fMH*H@h*}E}YZA>78J4lNjZuLu8ZoxfsHo6l)L6DFL`Et#2Bg)C7R8Kci)hh=Y6(!au_ne_B$Fb<vRYA!FqG9|*r?e}hNEiOYT1Ie!n0}(O@%ROqH9`I$tap6HH$`~Oq&}Ok^)%9hE*nwgG{6nEg;NN2~1>?m`uf#k(f*jWf~SRQHn&2P-u*eLrI8|V5JQz5;Y`PV_7!RqO_%D4WX<NrITY-Nw(FQjctv!q871gs5UL5Xxn0=YT7MO(6%j&5oQ%_Nj4*Dt&?G_u#L3Xl&dn<fg>7<MA~CBSrbDMl7clFNusb)N<(EBj5Nwj%Ph(&F_>X8t(CDR%4Sn-MHsA>thP{QreRxTnL}+b)SB26B-p4{+FHhGZ7W-1Oo^#YgHo!7u#;+~GRje~jUbaLjYuU{CAQQk#;n?dBr1)zwTmIMP-2aWYfW1!vWCJyQw0SuP-<<Jt)eK_jgY9=vMOy-&0(gku@nZjjj$F>Ml}}2Mx#a|C=6|5MySa}Vxl!sV{FpejB29Bv=-59rh`#RA)wT05-9~>t*c^%VwJH{#x$Ezsw)+&YiP7>SPe{8C^c5b)v&FCuq$S)HB~W8t)vvvq}xS+qij@~Dv-2eV`9}MMS`f4Xw;fEHj7(EqirN@RT|Y4nu?=DRgJNu1Xhi#TFGFd+Qmd|8jEad3uxLb8%1g=3e-_;5^bW<im|erQnocVC@TuXQ)+FJ4QyK$*w(CVMy*EHHj>pA#?iED$*8hgqPCKw8x(3PG=m7*rCTkk*ph2nXc=2-OH`0;P;HI0WYxBrurpI?QE7=qRN1nYZKEnI2_kKoOje<5Rx33IwSik~n^BA=(L`-lELBFVwPu=XCXK0-EN!+e7LBoui&AZhG+C=9w1|?T)&#6##tpJsLco#~(uzY`rIv-GYzhq+jG01{WKj!b0-%j%Qf!qYERi!NXw4SQgc}xSv8qj3rL0k`TN@iGWr>h9(n3T)n*}IDWD7}U7?jk>WkedRZDU&1Kr0QCXiP*{rb||o+Z$9`(Q8H`6J@N)sDjfewxJ_SOHr9k'
        b'iZdyhTB|nIBW9M#VkTlHNu;JVB2B20kfhX`V$^MAv@M|-VvVC^S*@zD*tTUBDh*L4ks>onL76RNqiT~{jj~CtW?Nu1Rg%<Iv{g22D`>5PY^Ah=HI=g!n>8(MLY0C*wA!Q<io+<<%%<5`3fQEu%EK#DFxoOuv@%(nR?5XTrfISPR<UZ)MoPxpNvg`&D;s4}jI0&48n#;lVQed8EsJU^TCJkm#iqu~V#QHL){@b!W<?e@vo%^O!K`a&wyBg@L@{hpf?|VHVp|1mw3OMlOKq`2jMAXhg)=Kwrc*N3GFxq^BpQa<D#qB>)fTj9){U8KAVgNeilJGGC^l7X6^bnsMzOU<+QlPmr4-vKS+<3m$SStkBCTT846HR2ZHn2o3S&?#u%l*?wUcH@Z9$a9Hf3ze$~759X4sY@tfLxPvVySHnWSnq)D223Dr&~Uw$v!hti?3iRZW2lYN@n|tlEoVVX0QiZL*p*O`)?DnOU-y*{c|m${N{b(?uy{D`K&d)UsM+vlbe(8qupIZKzXIHnCPMux(JLq*b<2RAhy0*d)eQ8Y4!l88#|uB&OOewWPBtY@1Np4T)P4H9>7;u^Q2~tQyo?MH^V#8nqVDT7xDcvuf3`MpG0rw$*}xEuzJ>GBvX{rfXubt+r5F#chgeY@<|dp=_&In+2@~(X<-|wwjp5p;@hI6`K@GXxO7-s%t}5l+~(fNleBzTE<YyEugg(mL;&UV=aqRD{Vy<)+-eii(?wJV`!riRAQ(Bnwe3Rq^zdOFszAdVvVt_Dz+<WBWBRHQMDkTqgu8rWUXrz4YU=l7O1T;utu>^wzS65u`)4h8jV^jVm1|-ZJL6at1~T4Bvu;Il9>t=*-;ZH+bxwQ(pZqHNt#<qsj6#6jTSY76h_2LDX~~qRw%6^wk4!y%PSj2jiTEdXx7OyWnw1Og^8A8TWn&)Q#2OXt47H+K!R&EvPQPTjkPI~Qf$;EVy2n0ZKh?KnOjV0Y$&#tnHbwGl!+A3(<CEAmIO8;icJ}`vT3v_q_i!q4JOoWlTwobQ9-8JOfs5k4U;o8iAyUi353})l(A)PRt>1lwHqra#WO=>X{Bk6BT6JoQEE1eV`xp3+MuN^OBtwarEF7e6%5o?%+`v@h}hPPWlKtJs#3PKq!h)YCALgrw#HDP8%qSKn-L09*42zFFtb|9TSE&{hTB-ONkvf*jFO7Mw!v1>t7r{urfk&BiVdx1'
        b'kl9T@ma8SSYZ+OkHG<SkHMYfyiq>IlQdSu@NfB9zG`3=Zt(s{zlr^kcF`5>WZKV_xWwnwLV=9|1Ef!UZP{kr`irFT_+i9BwYBs2?qiu^?Dw?BgrkhyB8*L_u7SblfqJn8eZ52%{YZ@Y~sHm$<)YxsYvL&ROEXv7*st7H#Ev9P*%G!%V8l>B7X*RQAY}vG^6{uRqHd-NyDk_;mre$L)OHHPe4K);{8Eu&@Qf5&@8j{G<V=0KzO(KyMGb~NAl+8qvlOkrtlBl9-Xt9GcRT~;ctthgJ!nQPon^Bu#W+ug@sb#G)t*c}d+HD3l&@{6$MzqSrRGV3>ifpm5swx!QC95SgZ6=B>G{R+8NJ*88MxxeanJuxj6lBR!wy3tIS~00KR239!MPkO38q%_@8z_@zlT#L2HmWwLu~D>ZZA@TDSVG%UTWH0k!fB8uh^i4ySwN{JQdVu5g4)K5Mp2MjX)2^d5Lz2kYiN|n)?%V%h(eUHQz14g2rE%drp6+vD?=s{L8>jWsg|-9v7=clB35i9qiBm;83C0^ZHYEi(OC@%B2l#!MlF~|hRO&`&5eXL42C8&n<m*AQf;KxYfL6I%$Y?~2_n(5Gh}V7#?rDz*))}*vW(S|vQtXbj4ZaHR!taK%V<ib#MH8xQkrH{5Y3GfVoi)=63Il9O_~y=0g0B;tti_<YKogQ60urRfvnn_M2WVfj8iI%Dnm+JXrp6jv8@``4WiZ~VuZHJ+cg*|k}}&%BQ-IkOpT3Y6GT|nm|`T1(h8DNi!(C@vQkoQjgmsJWo-&<rm+?@YgMxuwNhkAjK;CEW@co|QK|{ClAATCwrygNm`zEIEw<8|MNHAHL?K$Dv~5Xkjg71o5v?@TS*4UyR*I;#v8;lngsG7x(%91#WY(skXr+Os&5@SVDH@YelLV5Xwkah9WoEY1D=TSa)NIx(8%C3AVPvpr3fR<GESqSeq^(M545blKCA3wFQx&R>lohb8K_p5x&?&VW47Q<58$^|6V$znuG_g}{3S|h$wnWOtp;nnitXee|l}th@EJ)Q;CS^&sjj+mQ3j|GMX{kjr(ne!Ujb#ZV3L>pqCQ?ZjHqBDa8%)q?M42^|QJYw+Ft*a0B7-Esq|ss)NSP$nD{RqGQD`ld48WFIk!fW@%)v>hwu(`sBW*~=Qz}C(f@p@!rqv>)jW$V&%2L)UH8Dl9%@n8#Y{N+*BV$n-N-!x}n$;AR'
        b'lQN7}0!GHP($Qg+jf%lh7K$TCOsZv?$tE&VEJ&JFqa#~sBUal5tzxoNrq+!H#Z+pfwxT4h8UdQy8fciAO&N@BnXu6)%4%yHW|k?cZJ9Pwrdo{}qRFcv6vS#)N;PP$8p)e2CN?b_M5d-1S+Oysw#dZ^nPRmw6&8(YEh)BCvei(Duxmk<nlZMqMg-BejBOT(+el<$CN#-3kc3*8(Ke%OZA`T?j1jA81d3_4Es7|z8yje&8&S4o2qI)tSk{fJ8qCznqiEKGje}!jMMX<U3}$OanTeK-wG61y8KoK`i&-O5KtzfyO|>ROix$}pG*r!$(pij~Mv?<)w#6G*u+1fq%+yL`jVS{fN=Vu$iqx7@DI}E0*)+jQXs}ZinHm#TQc;#QL8~OqvRbyqQlu*~%}lc`SWQi7vT6{SQClX9Gi@^}8jU5GMx@xrlPs+?jM6nGB~gqjFxqLEMH<$&NT$@xqbd_(u`D7IBHD$aS+-LvY-*-f3fpB05=&xjV??$RY=)UBEK)I*CQ6bNz@aisO0dzHip<F@G_y&Fj8RC-Oe~UV49rVS6xKngrDGP@fik9+ZH%KUGf<|Kn@Sl?Si=okN|Ku+LQtS45hBdZG!mN-vKlH>q-ixMg&3fSL?j52lw_i2Y-p^}TSlglZARH+MUvTTH3|b3NGY;S49W%yGR+Yhh@)x>%48-{32PB(u##yd0u`)bwAnVxNotd9l~&1ZsH~<_M8XDQ)(u+)Wf(G<t!*KhMryRPEDe?>rrQR>h}I~E#Z_9?HMN!%n-<j=6-J|NwU)}wl*FRgHb@gqEmXs0BNp1WDB8*`vn*7I1);3PNK;nYGKjRB7P4)zTC`Gag{=^XkgaCgQL9v0HrZ)OX4b=PB#TocHIOvTw#8KyvQ=WO21u(j6d6n<wNoV9QMHn$O^U);l3QySwY8&BDmIKow1nD%+LWx4HD$C-t+q*M+LjA7u%;T#nQgW$qbWs=lUSm*mRnUDA+?KW*0U;&tdWTjiDt~LwkfcYfn><p8fc~)N`{gcDU_B}(^VB&HZei4%WaEV#%-fk3lT+F#>|b4wrWXQ*w)Nhi88FoR<&77#>&}R64^~?u@h|7K%-@>No`owHlU^jfvslAAhKI*R#e!nirZmZ6x62F#Wk?9MTD@ns>s$N(#-`cT3TqLn%RvatVXp4)hgJbu$wkkvtq2Zuqf6-wGvt)nY9F3lr^kun>NL@Nt7m9'
        b'$zn~RGNfXlg<()tY}rk<8MT&46|8L-vZ|CA!r6)vTNaQdEZJDusj;TDH8zR1Gi*VrO4ypvnliy^jiN+Wh_;Nz+AXoAnI_9@VyL93t(Aopjh2~|8MPHHVG}L1WoS*Pv9+jFOKV2iZ6w--w!mz}FeFl&17wzFXw69tL{<uv+XjYG(oJg?D^S*rY-?<il$K43!)ytqZMH2Mtt(?uO=DQJ+X9TF(>7Yg6}G6Y14%};VlA~BZ5WGDwV2yBu~sP5Vih$;sWFPi*s3<N*_PBBO17xBs9`OkXxg$Y*tXjfG;0}}Gggx|Ox3ng4XCQN2)2@1p{baYY*4{W*=VT@u`*dC+E5}C(rPV4TU3^ctZZa0j8e93TNK(^v|6@egKFC;u|X^=Hl}STnN5<`s5Z+PWiwS4VFcI|+ECWEl~%z>*tV^OZ3Hze)oX0DsT(buXsR%1BsQZ}6`NKC4JJ0MV#%u%WQsDHOJc^Rrn1&TEK1R<D8f@llMQ0UN^4Nnv2AFLV<EI^*{dj{YTGi=RA#oD2E<LFZDDH4#ci!>#HoahvO-jANoG<O2$EYZrpsnUnvE9NDzg+3wQFiNmTJPqT8*`vSXM@Dtt!h~P{yq#jJCxXD;ZdpD`rb&1!1JxS+!*|SgIDVV%agQrjc7Fu`(K)L@dFjn_48=Hn9|&WT{!P8njVStTxoys~SxuGRbKLNQTQ9m`fRy)U}EV+P0=B+E_?d+XWi7mTc9Q)S5OdnKEKErD?XBSepwXO3Wx!qbpWM%9gZkEw(L*VXDJc#UoTrG_)3q*_CaHsKVJ9qe5tyt+dIMX%@0ACeji$ixG`mLem<GRHVyEF>Pd_B{s_oFtVj-i!E#`DVr=R%?$!IVj)=;lSY=>(^l1uttKqBF>GT>Q)m^n7_^B=HY79<TN>LIn$2kylEOBc5o<=<O)5nbOvQ@KQ!#8SYO#r|wQQ`$WmK_HvTUWb8ra(cvo&nlSY>Q0G$zupqZ?L}Y-u*q)@*GmXt7&aDB3ZyGeKy^vnyj|D;k8NlW40JjZ~N@+KEuuN?SHq##q*+tX9z07GN<+CR(DX*2c9(skNFc(ngdOG=)$$whGunfi#t}nMz^`X2q#wZ443<4I?42RF>INV<wYiMHFc=YO-o*BGw5BrLx7cvQ{ivZKVdxsaX=HmPvxJn9EJ0FcQTHWM;9cl$&c7X3=7aBTX`88Zs=F*%MZ_*w~G%QBhHgVJupS'
        b'R9XdAHC8sFBS~ghEp3{b7Nkb3l96qS)mW2RV=ZlnvapCIm@JZ*B&jr1i)Aupu_VQ<hE}Y~WVDrt*xHk5EsaQMlD162mZsLxw$WQDTUKGVFveMu(rpUM8$`io*w(R<noSigRLfE^K*_a5s6^Sa$w=F1tk#s%MYc_46|`opB8()Ow3=#ZsHUZ?sBFciqA<0Z6=5uGn<H2YWN59jnvpi9GG>aKTOyk^nrcdvNsyJ4S(;g-mStihYZbIhFvx7pjFx3fD3V&OsS_cR(#fe|jazD)396<THCrY@HpbAF)HczAX$+{VCf2oUWf<8*6jp3hi&&_wSjjBd#j=$fG{%u8rqs=~1u7d-g>0EMn>I3%ZDV6<6IxOP(V|VWG>Msz+9_tL5|%|9Hq=<#Dr;g^Su)YGQE0M}Y*yPTu%uMdQzKc5jhiM+P*@W(W@OY`46?-%*->p3G^n;yMTxRXi!x$tku9c@*woW9Y{j(2X`^FlNi9anv}l_mnueJwGa9zoHI~CD+bd$#8l^&pDQLE;ZEGqmil)dJmej4SgIQ*5woQq$V<v+|QAw?$#j3@PsBFzynuSoIwPcDiw$-t!#tUezji{+Mj1`)S#-(Z$)v(lKRw=Pfu%bh3roytSHc7DAHl?&HXl!jLY*RMW45kdG%&m>6+EuZ%n?+j%trpRZQf+9qHH{jvsM;))#-meH4U__vnzkik(XASdY+A;s)uSt5n@X*cn+a@M%B`g)WSc8wt6?^%TTz)z!B{ay)Eg^f6-upPW}$4Uw5HOng0l-^i)dETC9;KVZL2bj$}?qbZ6QHfnOT^Y*rJ<etSOmUjkM58#k9&SHjPCAk_t95Xwe~rEJ+h&41#G(CdQ3Lu$qHxRwXuJw8CRGqcTLA*qJ1PqY;UUGDf6BB(ouyWs@^A8)TzYmJFK4tYRz>6^cO6Ce&;cYOzKvY?YGM!4b3(ZH=~#8(6i8HltS2t+WiNwWDmKP*RFkF-)dVt(p;=QM8$50BvZkRSmT^(QKn)g)&yKXvL|iHX((hSk{Wn)=`;BFd?>**v71F8x><(GHIJZv}`FQj7HEDY(#AuLeZ?4i$o}337Ig|rcs$BQBct`)LMdsH71y*$W)<h8pRr8Mu}jeh}8zg8Er&tMr5LcVE}@pqS%O}%`67cGKo_tEHM^CMHY>XMzU<QY-AyWB}TMZ*^#hPMo<-mjF#20lG(KeZCfHXsM!X@wk?&i'
        b'MH;mxG+L<9qiw8fV;08NHHwldqPB|IsH!&BHpZ=r*tHu;s~XleHro{irej8^+hawj&{9!~i&3i<#*A9V)fm>XirAt|WPqyJ(%WrV6s2UM5Hyvd(rlVBYBd!ljiAQSsH;U*i$;=*7}hYED<)ZuV^+r2(TKHDYNKYF$*U6*ESfbI#;8!4sKFF7Nope6)Jn`OOs%S>&4#krY^++?v8-0fwPd8oV?tR9+AU<YqRC;j+R9pNGAV*$Nn>LaR>hGtQB)eDv7-#FHYFxaLur|`kgUqsDW+K?Y9^*jP^N2G(XBS9%vP*wH8WVnElFxJZL2iFXf{elWTcgqwu?byRYhpEV-_rsm5N4zuv;5z8q;MKO|(HaSu05~M5Qxksg;UtHpOhr*piDWvsDzfRR%VZDWe+3s|8hBQ&^HJ+9gzMR7GtnC8a1;T3Jz2)nOF1kQT_PU--oZWSLE6K}h860$)3T0sr>^0f8J`N%k4G`@7e+&a{EitKQt$iEIJg*9z-Y=<L)02M_?D4!rh|J?3Zt00e*l4BC_c3TOZ{kyHR3vr+2~Ud$?rp+XQ;B8p390BLO?0YDN8002m!0HDiIr~;F10uT*QX+>$MwUVd>0NX@Vr9crVFiK)3kxYP-NKp!mf|vj%f=^VEi8V|n6H-(WGBO2CNl86O0SQjCc98`2D>jnJB9Raj0W6x0StKPjK}P&m*Hno!HK~zoP?l)6PIMaEF5Pe5y}elHUUsCmkwl0P+`3yND+#tVV5CG?AOOpA%OFCqnT-l%Gg-JmQ&CpczZ+V<Z<gJKgobFvq?;L1!pzl(+hW+G3ss8VTQ=)vQ*2S8AV{zlLHB540>y@8zGg=$g68F>#yM;jc}s_xx>zx$Q}%o1S5zNqUq{r#%6ORYu^5Q7p+SDK9${FkA->ZhE?me!sUXFYXwe3WBQ)R7yYX^E=(};(HPZ{6vt51d<zb3ZTQ;L=Wn*TeWVhQmn(kQ+>H$1J-wbf`-oZv_)nXezoxdluSt~?sjg4ZhZ?|gLPSop1d+9q#;?kzF)wZD2WeO<ETMFAKkwQfw6+uBG2&eCxhQ<<3!IG66#D-PKWz{$(t>p)^Dvci`pcEi8*2Do}1tbNI+vm3#jOV{UzVAPJyg!bc2vnhyP!+D2yRe(p;@Zp*fg+Vrk&>$1RmY!bT>_?3tXuZU;6YYM`<8gSFMjt8a>Z|AR9Lwe&odI&oY(eWs`A*|Y?~pd'
        b'#v++MKPRW&9rwCFEfQMRTO!-@-ir3g&d5z--!-<~IM~wN+T{&eIe9(X$f6{OmG8r@={?)qN+vTz2H3+A#S#>0F$SNFzPwbLxSgb^^*S*aG71J2qJ-~U?d)!48JgmNj?kiOJ2}Fpr|p#(fU_ubJn*w|ydai=Vj(jp&fa1(Y;94ID-;;eiv7Z#(ye9Xy@(Yc%<-eGm)tTLxi4(7i9xKba}7*F>5k(|mpcsPF%NTe(eBow<8jkQNQ6N)OSr1}&W77mx%|^+p}wUxs}z0f?|63KJXc&Z8imMG*-q#a66OPjM9U%O(y}RuC1$V+kzo{)VU*P5kGg#-yWd^!7eO~ULrlo3v4U$cU@2Hr9lGRpmf3r5Zs)%B_Qi`OD4Nl2tM2L8yLrLPn_E#^DQgzhSy(72Y3}vn)E4zSbSf+`nJQJh_pf`hi9R-E!o^h9Zc2=_Xws|{2r8(up+r}#s7!9zRdTe7T%)CgwPtE4rpk9c<9{>M8n@%-ysTD@R+DQ+18s_;Wo&F}EhT8RqS09r#x44)^IldpY>=j>TRPPA&QvRA)v%Los{^f@bf8w#S(G%GD{NM*R#8~mn@~$+t477FTUod3p?tbt_q?Ee+}fbq&2q_OT8jl{DES3$ny66SZPD@oC_+@&owVoYQ1Jmj#{rmH46oMjb|;rMqSRB4@7F%=H!C{r-S1n=-F4KPV!^g-q@+TUtZj*w3HMh*qi1z=%~@7W_i)Ne6Gp5XX)7g@MPjx~L>krnZMkju_ovsjuQfyy?$+ibV@$~yw$y98rS8A0&$#PY#?)+>+hc0QjRuoycWzro+Qu!7ShmWh$~LCN*h69~)}hsGVwfqin^xFSv-q|Gc)~>qHMY#kL-}QeyZgtyuAL^~`2|Y~&RN!9c<p<=>~!U~G?bXyVKWtojY&~xjS+voxGh#THDa;0qhVtxDiV#P%@oWC)kfcoRm~W!jiy=^ir7{X!C4`VENg8V)r?h9ZD=t}8&hRhoU5@7pxS0^lub3G6^*JgRBE8M%|lketlERFjjENgEGD)hqgxe{v9`swOrs@*ZMIW2VU>kqjj^b;sM^s+wk&AdR9hCKYBg5;UGC(8jP_iJtUn~82$0>$k_$GJVzCvsoG$LMl8r@eByB+(Y*s967K*ZH)MHrN_}!&5NsW!HMhsT>i?W)<TWn2>-Y&ysYegYBidIAWnUDj!-qJwkKq~`cRv5!^+Q$j~N|P8I'
        b';$9rdZ8|d&5vfRDH%d(gVS>dI{@eo))GB`(jM`Ew@v^yQ10hB-BPBBdVvl!Znm%rqmANDF)%fMUU3}_90us!CicHfZ8wnCZV`E}zCbS8rS~6%2j47#eshB1}KsFH|5X1up_jN?|+Vb*BD1{>#k}?^SNtq;6P|Oqs49H@nnW8Jb-a%4m#AphGV*(Q(kb$yc-P%s=&{S-aZFJj{NISa4nYN8*cX_#Gi1%_9Ha0O=zn!lmMFC_iTiw!VKrd;ln?|b@NGRI2rYI>!Rwc5Ap+hRMLsK<sW@!zSC=W+W)N01-blLLFw=K0|f=yz^s=`GSYAs_}s>TaqqQ<mZHH~7jZ5tGA6l_#RD{NMc5o1JJOHrzlv9ZeGL?~oPMHEb;DX1f8(Thbzv>J;vwk?X1BA})r7?W(6wH7o<vJ_Biii#>Nv{7wFq9QelEg06xV$}()jFyTu7Bxo6RxzU630f&OHn9~|g*6zhTPqU7Nn0V3+A+0xd27vRj4I0-CIu$NC2K{t(YB*pw=o*fZK9|)#wgmOY*DC;mZ>T=qD`ukL9|+pqKcDP#f)u;*sB&ap;k?kL};`cHH&DrDvLy9+Kr846j2r<Mk+L7wo1iq8rPeakhY9AMR#;7XP+Fa#&)A&v~yHi*T4VXA~rTK`EX_PIU-V$AvRy1In}t&HY&$-u~nc@Z0-MMU|c!D(n$3%x9YU~TCwhzo4h)eEb;gqVevQN;hKeFkXWL{7A+<!B+4*g)=gU)BU)+%l^|A1$O4N3L$;W#+W32uV4{k#R5sEo!pk=Y_MZDo70T6fcX7AswdJoU8B8&3ViRbs7L06L5uy!P+KsVl(P*?Pq7A6V(rK8iV^OObghVEb5sJptYAqPqBG79V#FA|mR;epxZJFyiV+t`_Vr?O8DYUC$TPtWr(k9VcC2Uo&SFD$1t+7U^O4`MM(XoqI)LM-eHUz8Y)#Sp~^1!{>)V841tYu-8!rFwiYKvIdtzxkhUTs$^6{9I+jpOgVUrXiMGg}3IxSs2R*)=JtG$K_QFwI05HB_OkZdJJvY(|3AM%qo1qfuyM5+K?%X)&W(fG{M?Xfa~eG-(ZES}m(a*piE4wGl?qYa*4h8j}^aiq;EgwHs)*HL<qbw<8$}v9&~M#TqpRWSd6CtZhY;R=>q-m0;K~XxgI0Z5F7(7BG`AQU$ijq@dL%jgq3pq7!T;+8A3f)WMrYwyaxH5vbZWj7*5y'
        b'(W*3Ri&!#NioqLHSuvvktgRNwv|=R*G-A^>EhVXu8i>%#8q{d3NusTb7J{hTMHOP16{w0f7rR{55on^@A+{`9N~2L5LAE#Q+|+9uNd;;uXj?|qC9*+Gp-n+sD+=2yQxXQ!Z3$VWETd?)O=Ob9Y9nnKD<z__Z6wqfq=2w(v`MY~ZENIPUTkVAv55?tDk_svwM-3JHj82`TR^f&wC?CO*w|>AjjNX2Ijfrn=QR}=BV$rf#_q3|n(ub-poBD(BFLhEsj~mQ$G<<G+u%W>r6AkC&fkmaxps4QNeb?{f~<;ZfvGJNK~0qrK}8xfPVS_pDquFwb#tc4L`8`vCQ=B<5~ecKD72ACh&L;e#)2756%2^OyM(1CDUD3AA+lsp*hMY>T&Aps*(BPH8yHH3MlvmH=GDzcsy4vcTSm!kDz=2$lVn>;Y<5xEBKgo()a^yHVpP?YvYxOVY*Ca}Hi)9-s^x8CTB4xKP_30lD-<P|rV>d-qKMitv{A7|Y9nB@7_q9+Rij$eHq=&SVAR5aTDD5HjkH8-V;0!e6^k2cHK>Z(!L_Ki*_0I+t%{)5G+ME?#>TactXmd{u#sa{i)>>R28(Gev0~I!7L62ATTw)7V+H2rjf`p|RryY0D^avmZIZ=^$!RJp7}2QFGKw@=HYzb#4MJGau|;A`k`_Y7kcqUTYt4Mu%WGH7wHh|T1ePMQL0B?lGO-r6jb>v=XsV-aQK+O!W-)6OiA^OM`(d-7YBI2<QneLZ38F(7sEcDzCMF3qO13LTv9-1}ix91ilG(9rY;8@X+A1|*$s%am1z3$@sWpPu#!aJYG=gkxB@zZT8j1wbWZOonO`x_ys|m1CR*I<DwTRfO6&0c^YXyyHq}7WQk%G*Pp)xT<h?Em4h|@u%Hq$gwqO@#N-NM9UPz6!H8*^_hUz^u$WTG}AAX6n%F}8}uf-qYX1d~`Mh+0NcV6kjyz=5Gi$*f-P#jI6=H6Wt33MTpb{`vRjersAP*rl<n5n#$9WSVHzlB^cnC5@7!8Z62}O_IQ-%E~rTs)Ut7vbMykfhqw^V_LDch^?s9MMkj(HAxuOFj5h=D-{}KSuL@m(OdPo8yixn)vSb?u%JpJn3WMgYZ|d*TO?7xiPlOcCAO`#HWVqEiyF2~wv$^Xkg-(KicDzMHYlw{K@p-0G@#lmLox-jMHUShqT3d1O4v=KYZ^9-8&q0lZ5Ak!)g^5fqh#9^'
        b'Ggw1Lip+@Eh|?oRO&ZB<jj^>wQMRC@)uOX8sMZR!%O+CEqe+m_M3Gu7M4C3#V`FO@8&Ob6V`$jf{F>_;N}6M8ES52&V%8$Dt3|b<t%h0zv=ksLg28jWw=~KX5q>2CMaEW^-@fH-h_XRS+ew1o>1yVr#aNA*Pj@85pvt+rVo4clo%;0u5BTZzn+x7RKG=y0D<X_`%Lt1!TP#8_YbBCq(<aF=h9)5xo?G)=!GMq9me43D8ihzK7v-y#>r5C}Cg+#t25@pmFK%EaG{+84+#S$|iii5>hU(+6wx}OHmn3O7cj~S_!dMTtD!s;?+fSdmXVOpEC?W+xP+M{Ar+oJO`ro@lC9$=yb;NCCq>Jn8qWF39=!NpVl!Xko(V~L1Xrh!6WsOp8k!r@)X3?aCB&0UV+ZCBc%E@AsBr;7#YEqf9t1(zswg1akBP2lx+BVmtxozvGWj3rSwI#G|Y?~nc^SbF-TUOPm#W2;j3K-i^!m|_>pr%5`%-d=WTV7Xaw#kfRF$#sMHnzpB6|JmmYZj_D(Nbdtv}{J&jcB!vA#6s~7SUw06^3c7q=dF?qbW_MG(uUT%9hh_?`~R+6^vHQQ)Lvbm4%ksv5l1srl}3GYK&uKi$$okSg5lZYbGOD*rOXoqOoZrDj23KHq}8|%UW!bhKh}fEm+01i&*}2@6~FX9=3|Hs8-DM?|wab&8tFalC%<GGFa3}Sf*?djR*JddW~}xcVC{y@q4+>ZTRIzEgEFr>bbEdpYe2tW-QG8?Q4~`Oi)OC<FWhaW;B|OS+y9|`mNb1s~bgPH5Q9nix|Jgu12#oYDn7^MyfTjwkRza*s8=@tZGa~HCo2njcumV+h%1jpwz;)Y8hEY64<SpSWqG{q{U)|2{zhP3fpY0weEB-b2*=`>N}2}uyiR{qij`THLzl-QZ<y5MKc&B5>19pwoOom*wkX8v=tV?Siy!Anly+&WLAx&S)roKNTkg~vPnrst%__@V3Q?fijA{2iY2x~T8)Z^tj#QKO<9UHGJ=_u!y!vVHY|Z_DXTD{LRiWgrG{2Wp^DopHlr(5W=Lq;Xtm{6NH$EGBS952V$7(<!L_lf^(r>Mt9eGnqXvy=HL+-qv9o7cTDIFzp)HEE5vogVMYfb=HXBCO@~f>OHnLJ}vQuG9lr4pzjBPQB3g+9Ym8$}cB+03@F($!nji8D(jbbRpYZV(sWYLJIwu(w4O4>>-F%b0V'
        b'NV006%G+uy6vESOmMo%+NgHU^j8=_fV{B6~v9TLc*r~C!8!ct5l8lUDSlXLyS+io9g($*?mJ(*Iu?o?&ZEY5)#>Oi~*fx!;7`BSpHq>oWY!zrD5o#^5R6<iUmZ+6w88+G~1lcJtXtkoXK{QKJF`}rAXxd9y)}jT9G-9<BYS3!LYa4AQlUj{NjT%d2*i9NVnkzOoB2-ju8cjuFqE=*!37bkV%WBz%!B*8Rs+$pQZA)TlO&OZWw#LO#u~tfEiyAekv5Kr(4ON1h7SU`gWKC(b+S-XNvruYg#bS(;R?Lf9(QTt@F|3fOu@PFCm75C1Y|3r1CKMDaHdY$4jkRs75~OX5Z5G8FCbX7{3M^wqwMA@V#>UvI79z2>+KR^7HH~Pp*#b*3wF!|SF(ekFM$(lPMhemf#f>V8ilDI;l(5k<M1WLN4VaY40>wm1DA5`a%&m)9i7kv+FdCAL2GO>tBF3$@Em1*QjYg{mH5jq06&OIo7LB7+RkB(&jZtFCGMSZ<+bag9)mcDAV^IY~L82)rHHyKgDzt4yYAkJITEv?cg4V*(NTkvwL`Z{8w3g9pK~_y$M$xfpme5gB%@l30SlS9AgBxu{P?)u&R;?yB+R$uTqgAnNTSnAbB&=ITtrpQ$5L*^C7_>#KtjaR7iZX>HY9^&>nMD<WMik02lVGuHC2JZ217NXM$y$iUqiBOsSvE}@1rfCtqgusijT$XUjYiC<2&oFmQL(l)qQ=IoRGVXJtjfwVOs$%d6|kd9v0}+o8x&e7#=*8N7O99fg^0!h8MI2&XrQu5P)P+PMPi6V#iBGpX(KGjvP{}7Ljr^vnVSZ)G|ibvi2}_sYC((<BqIulkqt&zktKl0N&=cB#ApLeDI&EqS~k&YB{o>r!BA@kq}xp<(wb@;5eZ2sl4!K7VQALPWg}*(n@nP$(2=mLQGy{RO#?*8$RN`LC9_~F7SX0!GGYdih|x*`nk}ZJP$ij48I}r4!(>LLD%)bMwu&~YW>syJHq;8usLIAxVNI06jfD!rwrUeun+Rw^42_nvHE7l=A#Etqv=~86Gg{cxLTcJUO_4RMqiSk3D->d|t%_!fjcD37EJR7RVo7Q$6A2d48zzQkP*oK)!Dz8qq9h|xRF=vnlQu+T&=Ob^Vr3;*(X}NJT8*??HES7|jFlCOOtDF#B9g`<SlH5OsHtpGv}+c|G*lMGwTQH8qhn0Q(Xmi%jkOw$'
        b'Y*-6e&}?Q<l%{0_2GmipS|UqHV8m!iDrK}$wlx(SQMD#ERHJ2VsbaB&);6ZaXtj|xF{uh5MA0CjCdqAztVyk+)`G-VO;$CED`I7W$x#N@im|dH%1wr8O^q3rvTDV#sVr@2Xf1<i8%0*swkb<#O12H5Eoy^kwvCCgsx47%V{1@aHZ_fHvQoutP@zphshL_!C5krH64cv8ni$xit%}7q!dilxHEb&>t2Wh*SS6ThR>maShEUaoYE~3#R?Jp0YZPLztf8rrh-IrL(+#0CO|(f(6oe+q+iGPYZ1uRQv{6x_v~3Y;qhi!n)kfP!)E34q5n3z>5f!XjEgI3bqiTUBnG0bwS~jd&Eo%{|trja5#Z+jd(OD*esx6R>v8sb(ZDVbSqe)SywT)wK7}2zCfU%=nOxUbiA}ylTM%c7lRLIaM%*tA&Bv_)T8rvGilCiQC7}}WFv>GWjqSBS3U_?f(S+J(qiMCTyCbeu)CX*$S#bBmtGg%uZYc({>WNa;pwAO7#%P`a#VwP(uXepYo+g8fP$u=!!sf~!5tt3H9Rf80k+Z!0wWi*<LC8SF%(?LbCP?i$S6)YK|iyAT;Mx@g!iYm4>wMn+xBpF7v3}%{TG^%S_Af(B*SjkB!B*meIm24?nVwJNMg)3~-%r#~T*w)okHLSw62}%~qF-nn4Qz@*mWhl+8Rf5z-DOg#umNlA<7Fen_)JUXQwXw8T%(aS<L~9JSC5ma97PQk^W@J)SQc02%C7NlW5oVN9k%%l63=;!J(QO*kWSOdCRB1|$sH-U?MvM}unyqQI3vAI%irPzIlGe#$)=eN9im`;$*3#7$*%M_Ar7K{}vS}c(QL$@AHE5#66AMvVQpH48F*HSH6o!^9h_xE48&PbOM#j~RwTiK|8qBpuqe*DC#>K2_W^C1hg_Z(_Nv#>FipfT{DA=O4ip8kg8)(I<HI1=o+BK5dF;%q{mA0&94GfDK3b0u%8wI4OD55Hjf{l%fG{Os7HAbx^4V4&)A~PkV(`J<0Q#P%QCQ)c2jR8i~O<NmmCX%*|lC6YRv9(Ir6EzwvT8*_9i$<v1P*#fCF#ye~HH&DgK};0eD{ZQkghFkt6=uv?DP@wzAtbhnQc&7!3JPYXHBpM&6vVSi)@3%6YQs^on5~;+fs`_hiZ;foHiKvlwxuXGjHbh6t7WmZY%>LHMT$1Dv{XwL$f#*nR@sy?g)>$$MkTWptTKvB'
        b'n`+x)Ev2(CV%4E+Qdp$bk*rfPS!Tr+l8qTElUWg=Xi~D0Z89oq$*PL9%-FUz(rPV>7+ILM)FhDETWL1cqBgOyT1t~z%+vw2*iD(J%@mVhBMQkSQAWw6q%>+KlA9G`)-984ZAPHcwNbKc#FRENhJd!pRNG9=5`<K#rfU|lv{g0}3L;50vQVhAG%1#}Ycz={rlKirZ9=k@u|rxEA(<?qY)ypOvjLklHcG~dO13Sm%9b>w*v2+yHcM@>ZDA__ZHUpTjj@w!7Aq7*2Bs51v}&ai(#19@OqygYQCOpFSeb%p1b|4SjKrX(G?a|hGHn$k?Zqb3ZK_7pD`8bzBC~3$1hC4@mbO+R)YNIUjS$+AG>T%jTQ;mUTV_F}h?ZqahE;_Pt!7flQI;vRn{8IY+Or8+42x;D#f_U(s!^0>i*2CIVp@jDQ%x$yCYe$-XtgUf0F9Ki%!_EYC}UBhTE(*2Qr48xu@f5Enu3j$Ax%cglQpedFj2CbSp{vR8kkck%FVXLri~VhRFVeKW=d+vL1fuAirZN-utk!>EXYh%Z4}s(RAwTLmKaT`Hj=GKir9&=vMnCr+R3Cy+cAoXg-qIpVojj3YGs7B6t=|-%3?KQuvH{hBr>uhgBCC<3pOPv%-b_kY+59sn<|Y_iXn-uixxJUBG8zkM$t(!nYA+wwM?cou?EO7wXCgT(Y1t|D{Y93mYHcZRH$1z-D+gBNG7ulO_IjS#-n1kQ5I@u+JcH~Z9$a6g=W;+v6(it8nv)O#>p*`O$eC7D@NBfb8SYfN>)&#EK-Uy(>Gd`m4h-36(kU$MG;2Emc_MV)ke0&TCiB!2sKe`mMx_%qS3KgHe_u~)S4RzZI-5%(h^%SGL{uK+ij&%Z73U5ivd+xiYqiyf5qI9P81{>q~{O7'
    )
    data=bz2.decompress(base64.b85decode(encoded))
    require(len(data)==1933998 and max(data)<=1)
    return data


def joint_region(h, g, low, high, atoms, bnd, delta, cap=False, price=0, earn=0, slots=(), main=False,late=False, lines=(), line_slot=-1, refs=(),case=0,who=-1,rad=1000,third=None,dirs=()):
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
    if dirs:
        require(late and 0<=line_slot<4)
        for a,b,c,t,who,p in dirs:
            require(0<a<b<c<=8150 and 0<t<8 and 0<=who<4 and p>0)
        for rad in {v for rec in dirs for v in rec[:3]}:
            need=sum(p*d for a,b,c,t,who,p in dirs for rr,d in ((a,t),(b,8),(c,8-t)) if rr==rad)
            require(sum(p for rr,p in atoms if rr==rad)>=need)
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
        val+=max(dx[i//2]+dy[i%2]+ex[i] for i in range(4))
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
LATE = (3, 0, (0, 166, ([(10000, 52500), (5000, 2885726), (4750, 2459594), (-1775, 6776619)], [], [226321, 226321, 226832, 226321], -1, []), (0, 249, ([(10000, 52500), (5250, 3425365), (5000, 2037342), (-5250, 120178), (-2250, 5319295), (-2000, 2476475), (-1775, 377075), (-2200, 647762)], [(1750, 25)], [189358, 189361, 189361, 188320], -1, []), (1, 108, (0, 290, (1, 54, (0, 269, ([(10000, 52500), (5250, 5430768), (-5625, 225783), (1875, 19645), (-2475, 7151633), (1200, 1458), (1300, 3888), (1375, 2430)], [], [181748, 181750, 181748, 181136], -1, [(1200, 1300, 1375, 3, 0, 243), (1200, 1300, 1375, 3, 2, 243)]), (1, 27, ([(10000, 52500), (5500, 1833440), (5375, 3314664), (-6050, 1797289), (-2525, 1000745), (-2550, 7448496)], [], [166227, 166227, 166227, 164168], -1, []), (4, 190, (5, 190, ([(10000, 52500), (5750, 5709559), (1875, 148190), (-2200, 7450609)], [], [117622, 117622, 117622, 107746], -1, []), ([(10000, 52500), (5500, 1320435), (2250, 2261), (1900, 29315), (2125, 8815), (5525, 3665031), (-2600, 4360248), (-6075, 2908057)], [], [152600, 150640, 152577, 151793], -1, [])), ([(10000, 52500), (5500, 2408171), (2250, 2015), (1900, 27042), (2125, 8136), (5525, 2596909), (-2600, 4672589), (-6075, 2799962)], [], [153054, 153054, 151300, 152075], -1, [])))), (2, 54, (0, 269, (1, 81, ([(10000, 52500), (5250, 2813776), (5375, 2015785), (-5625, 2110414), (-2450, 4345476), (1450, 2580), (1500, 5160), (1550, 2580), (2200, 42800), (4750, 171200), (8150, 128400)], [], [178871, 178871, 179202, 177382], -1, [(1450, 1500, 1550, 4, 2, 645), (2200, 4750, 8150, 2, 3, 21400)]), (4, 190, ([(10000, 52500), (5250, 2056443), (5375, 1858164), (-5625, 2458092), (1875, 39407), (1600, 1677), (1750, 4472), (1850, 2795), (2100, 13648), (5100, 605200), (6500, 95536), (2300, 62002), (6200, 434014)], [(1250, 6008), (1375, 42629)], [180669, 184464, 180676, 177334], -1, [(1600, 1750, 1850, 3, 2, 559), (2100, 5100, 6500, 1, 3, 13648), (2300, 5100, 6200, 1, 3, 62002)]), ([(10000, 52500), (5250, 3554966), (5375, 1106953), (-5625, 1799020), (1950, 38130), (-2475, 2471522), (2100, 339), (4900, 2712), (6200, 240674), (2300, 34043), (5100, 272344)], [(1250, 21255), (1375, 21470)], [181202, 184284, 180164, 179929], -1, [(2100, 4900, 6200, 1, 3, 339), (2300, 5100, 6200, 1, 3, 34043)]))), (1, 81, (4, 190, (5, 190, ([(10000, 52500), (-2250, 6807434), (1875, 10331), (1900, 126044), (5650, 5664714)], [(1000, 5342)], [128622, 128919, 128745, 121422], -1, []), ([(10000, 52500), (2250, 5143), (2000, 1173), (-2625, 3244284), (1900, 36245), (2125, 8158), (5525, 3269361), (5550, 1665091), (-6075, 3191998)], [(2000, 2104)], [151703, 149370, 151489, 151016], -1, [])), (2, 27, ([(10000, 52500), (5550, 2508303), (5575, 1564497), (-6075, 4954659), (-2475, 1129293), (2250, 68196), (4750, 272784), (8150, 204588)], [(750, 2316), (1000, 1965)], [154244, 154416, 153595, 151908], -1, [(2250, 4750, 8150, 2, 3, 34098)]), (0, 279, ([(10000, 52500), (5500, 1018732), (5375, 3247922), (1900, 19907), (-5850, 4066987), (2200, 71480), (4750, 285920), (8150, 214440)], [(3000, 7836)], [168764, 169301, 167091, 168263], -1, [(2200, 4750, 8150, 2, 3, 35740)]), ([(10000, 52500), (1900, 17353), (5575, 2245342), (5600, 1879654), (-6075, 4963308), (2250, 63842), (4750, 255368), (8150, 191526)], [(3000, 6654)], [150489, 150910, 148952, 148112], -1, [(2250, 4750, 8150, 2, 3, 31921)])))), (4, 190, (5, 190, ([(10000, 52500), (-2250, 3718698), (1900, 136232), (5550, 5619088)], [(1250, 38972), (1375, 20911)], [144111, 148486, 143975, 136288], -1, []), ([(10000, 52500), (2250, 13043), (2000, 2572), (-2625, 2076485), (1875, 36624), (1950, 2497), (2050, 2686), (2100, 1852), (2125, 1642), (5550, 4887045), (-6075, 3464737)], [(1750, 14815)], [150988, 149672, 150630, 150028], -1, [])), (5, 190, (2, 27, (2, 13, (0, 279, (1, 94, ([(10000, 52500), (5375, 4378813), (1925, 29351), (-5850, 3099782), (-2475, 2069296), (2500, 75734), (5100, 302936), (8150, 227202)], [(1000, 8298), (1125, 11441)], [169830, 171046, 169598, 168318], -1, [(2500, 5100, 8150, 2, 3, 37867)]), (4, 211, ([(10000, 52500), (5250, 536445), (-5750, 2461595), (5375, 2947845), (-5625, 831007), (-2475, 2189387), (2200, 95481), (5100, 763848), (6500, 668367)], [(1250, 11361), (1375, 3662)], [170868, 171976, 172849, 167065], -1, [(2200, 5100, 6500, 1, 3, 95481)]), ([(10000, 52500), (5500, 449120), (5375, 3442910), (-5850, 4679486), (2200, 52082), (5100, 416656), (6500, 364574)], [(1250, 25829)], [170566, 172421, 169101, 169769], -1, [(2200, 5100, 6500, 1, 3, 52082)]))), (1, 94, ([(10000, 52500), (5500, 4092708), (-2500, 1575490), (1925, 23267), (1950, 1617), (-6075, 4080289), (2250, 16578), (4750, 66312), (8150, 254556), (2675, 68274), (5350, 273096)], [(1000, 6236), (1125, 9575)], [156137, 157115, 156066, 153320], -1, [(2250, 4750, 8150, 2, 3, 8289), (2675, 5350, 8150, 2, 3, 34137)]), (4, 211, ([(10000, 52500), (2125, 91101), (2200, 353846), (5100, 2830768), (6500, 2476922)], [(750, 564)], [153632, 153682, 164264, 137449], -1, [(2200, 5100, 6500, 1, 3, 353846)]), ([(10000, 52500), (5550, 174239), (5575, 3396678), (-6075, 5685066), (2500, 4158), (5350, 460688), (6500, 29106), (2300, 53428), (6800, 373996)], [(1125, 22193), (1250, 3799)], [150037, 151410, 149127, 147095], -1, [(2500, 5350, 6500, 1, 3, 4158), (2300, 5350, 6800, 1, 3, 53428)])))), (0, 279, (1, 94, ([(10000, 52500), (5375, 4274058), (1925, 41027), (1950, 2003), (-5850, 3514355), (2250, 9262), (4750, 37048), (8150, 239736), (2500, 70650), (5100, 282600)], [(1000, 4692), (1125, 24865)], [171010, 172851, 169845, 169932], -1, [(2250, 4750, 8150, 2, 3, 4631), (2500, 5100, 8150, 2, 3, 35325)]), ([(10000, 52500), (5500, 4177380), (1950, 37530), (-5850, 4158684), (2300, 9693), (5350, 259040), (6800, 67851), (2500, 22687), (6500, 226121), (2200, 9616), (5100, 76928)], [(1250, 28628), (1375, 15419)], [159304, 162506, 158108, 155941], -1, [(2300, 5350, 6800, 1, 3, 9693), (2500, 5350, 6500, 1, 3, 22687), (2200, 5100, 6500, 1, 3, 9616)])), (1, 94, ([(10000, 52500), (5500, 1730616), (1925, 14891), (1950, 22863), (5525, 2282357), (-6075, 4419986), (2250, 19504), (4750, 78016), (8150, 260868), (2675, 67452), (5350, 269808)], [(1000, 3117), (1125, 20206)], [155840, 157306, 155013, 153266], -1, [(2250, 4750, 8150, 2, 3, 9752), (2675, 5350, 8150, 2, 3, 33726)]), (4, 211, ([(10000, 52500), (5500, 1756006), (2125, 113155), (2200, 244165), (5100, 1953320), (6500, 1709155)], [(1250, 6846), (1375, 18175)], [148868, 150637, 153877, 137031], -1, [(2200, 5100, 6500, 1, 3, 244165)]), ([(10000, 52500), (2125, 6753), (5550, 1008814), (5575, 2713502), (-6075, 5366946), (2300, 52385), (5350, 419080), (6800, 366695)], [(1250, 22747), (1375, 3714)], [149347, 151210, 148090, 146108], -1, [(2300, 5350, 6800, 1, 3, 52385)]))))), (0, 279, ([(10000, 52500), (5500, 4264168), (1925, 8513), (1950, 34295), (-5850, 3834633), (2400, 31400), (5100, 319032), (6200, 219800), (2200, 8479), (6500, 59353)], [(750, 5582), (1125, 17661), (1250, 21566)], [160636, 163558, 159087, 157939], -1, [(2400, 5100, 6200, 1, 3, 31400), (2200, 5100, 6500, 1, 3, 8479)]), (1, 94, ([(10000, 52500), (1925, 12109), (5525, 1403184), (5550, 2298897), (-6075, 4909839), (2675, 30626), (5350, 122504), (8150, 91878), (2150, 43115), (5100, 344920), (6500, 301805)], [(750, 13157), (1000, 4731), (1125, 388)], [153554, 154563, 152612, 150650], -1, [(2675, 5350, 8150, 2, 3, 15313), (2150, 5100, 6500, 1, 3, 43115)]), (4, 211, ([(10000, 52500), (2050, 128934), (2100, 70000), (5550, 5605926)], [(750, 3406), (1125, 48473), (1250, 32973)], [142615, 147920, 138267, 138330], -1, []), ([(10000, 52500), (2125, 25871), (5575, 2150589), (5600, 1869623), (-6075, 4879354), (2300, 40251), (5350, 322008), (6800, 281757)], [(750, 3467), (1125, 5954), (1250, 26629)], [146709, 149093, 144719, 143328], -1, [(2300, 5350, 6800, 1, 3, 40251)]))))), ([(10000, 52500), (5250, 3394793), (2250, 66196), (5375, 2028825), (1875, 109966), (-6050, 318965)], [], [169974, 161372, 164990, 178542], -1, []))))), (0, 269, (1, 81, ([(10000, 52500), (5250, 1181391), (5375, 2702803), (-5625, 3216787), (-2450, 417108), (1600, 15502), (1650, 8532), (1750, 426), (2300, 70349), (5100, 562792), (6200, 492443), (1550, 7396)], [], [180109, 179046, 179045, 177335], -1, [(1600, 1650, 1750, 5, 2, 142), (2300, 5100, 6200, 1, 3, 70349), (1550, 1600, 1650, 4, 0, 1849)]), (4, 190, (5, 190, ([(10000, 52500), (5250, 4808881), (5375, 137117), (1875, 99396), (1950, 34880), (4900, 279040), (6500, 244160), (1600, 2500), (1650, 4000), (1750, 1500)], [(1750, 18374), (2000, 11511)], [182719, 183127, 179865, 176916], -1, [(1950, 4900, 6500, 1, 3, 34880), (1600, 1650, 1750, 5, 2, 500)]), ([(10000, 52500), (5250, 4875552), (2000, 7754), (5375, 398996), (-5625, 1342810), (1900, 53695), (2025, 36306)], [(2000, 4732)], [183052, 177047, 179330, 183277], -1, [])), ([(10000, 52500), (5250, 5028370), (5375, 259925), (-5625, 1260671), (1950, 37203), (1975, 59033)], [(1375, 27929), (1500, 5237)], [181938, 182849, 176716, 183184], -1, []))), (1, 81, (4, 190, (5, 190, ([(10000, 52500), (-2250, 6050038), (1875, 86774), (1900, 57753), (5650, 5664714)], [], [129166, 128649, 128649, 121624], -1, []), ([(10000, 52500), (1925, 42272), (5575, 4020196), (5600, 309140), (-6075, 4547517), (2300, 46760), (4900, 187040), (8150, 140280)], [], [151456, 148602, 150389, 148516], -1, [(2300, 4900, 8150, 2, 3, 23380)])), ([(10000, 52500), (1925, 41168), (5575, 578399), (5600, 3809795), (-6075, 4630912), (2250, 38694), (4750, 154776), (8150, 116082)], [], [149051, 148011, 146050, 146273], -1, [(2250, 4750, 8150, 2, 3, 19347)])), (4, 190, (5, 190, ([(10000, 52500), (-2250, 1102098), (1875, 175464), (5600, 5649088)], [(1750, 30365), (2000, 4550)], [137914, 139068, 135285, 128910], -1, []), ([(10000, 52500), (1900, 37463), (5600, 4386340), (-6075, 4053491), (2300, 1553), (5350, 12424), (6800, 23121), (1950, 4680), (2100, 12480), (2200, 7800), (2400, 24911), (5100, 185288), (6200, 162127), (5500, 14000)], [], [149369, 145285, 146656, 145034], -1, [(2300, 5350, 6800, 1, 3, 1553), (1950, 2100, 2200, 3, 1, 1560), (2400, 5100, 6200, 1, 3, 23161), (2400, 5500, 6800, 1, 3, 1750)])), (5, 190, (2, 81, (4, 216, ([(10000, 52500), (5375, 4379747), (2050, 23169), (2100, 107171), (2200, 26465), (5100, 211720), (6500, 185255), (2300, 47141), (4900, 377128), (5900, 329987)], [(1750, 11929), (2000, 37161)], [166204, 169290, 162542, 163245], -1, [(2200, 5100, 6500, 1, 3, 26465), (2300, 4900, 5900, 1, 3, 47141)]), ([(10000, 52500), (5575, 515594), (5600, 4380852), (-6075, 3602831), (2150, 24460), (2200, 48920), (2250, 24460)], [(750, 17055), (1000, 17168)], [143616, 144781, 137980, 143011], -1, [(2150, 2200, 2250, 4, 2, 6115)])), ([(10000, 52500), (2000, 2075), (5625, 3634877), (2025, 78368), (5600, 1201471), (-6075, 3948032)], [], [145654, 142218, 140341, 141256], -1, [])), ([(10000, 52500), (5500, 1600782), (2250, 13936), (5375, 3953390), (2125, 186467)], [], [154964, 146687, 146687, 158824], -1, []))))))), (1, 54, (0, 311, ([(10000, 52500), (-6375, 5268250), (5675, 3945065), (-2450, 1036253), (1300, 2032), (1375, 4064), (1450, 2032), (2200, 58872), (4750, 235488), (8150, 176616)], [], [143116, 143116, 143118, 138152], -1, [(1300, 1375, 1450, 4, 0, 254), (1300, 1375, 1450, 4, 1, 254), (2200, 4750, 8150, 2, 3, 29436)]), ([(10000, 52500), (-6500, 3977038), (6125, 4280958), (-2875, 3091900), (-6625, 2004198), (1875, 7859), (1900, 6385)], [], [96120, 96120, 96120, 86704], -1, [])), (2, 54, (0, 311, (1, 81, (4, 190, ([(10000, 52500), (5625, 2347909), (-6375, 5030312), (5650, 1529417), (-2450, 1140792), (1450, 2120), (1500, 4240), (1550, 2120), (1600, 675), (1650, 1080), (1750, 405), (2300, 72348), (4900, 289392), (8150, 217044)], [(3000, 1673)], [146503, 146687, 146921, 141516], -1, [(1450, 1500, 1550, 4, 1, 530), (1600, 1650, 1750, 5, 0, 135), (2300, 4900, 8150, 2, 3, 36174)]), ([(10000, 52500), (-6500, 1857198), (-6375, 3647270), (1900, 19230), (5675, 3844333), (2300, 62164), (4900, 248656), (8150, 186492)], [(750, 4862), (1125, 3968)], [140592, 141123, 139439, 137113], -1, [(2300, 4900, 8150, 2, 3, 31082)])), (4, 190, (5, 190, ([(10000, 52500), (6125, 5836635), (1900, 261752), (1925, 13518)], [(1250, 30188), (1375, 79905)], [83181, 91605, 84230, 60833], -1, []), ([(10000, 52500), (2250, 15334), (2000, 1905), (-6500, 938387), (-6375, 3382601), (1875, 8076), (1900, 20891), (1950, 289), (2050, 1952), (2100, 360), (-2700, 2331126), (5700, 4618702)], [(1750, 11631)], [134292, 133388, 134078, 131094], -1, [])), (5, 190, (2, 27, (2, 13, (0, 300, (1, 94, ([(10000, 52500), (5625, 4201591), (-6125, 1806160), (1950, 3861), (-6150, 2354629), (-2550, 4165744), (2675, 70642), (5350, 282568), (8150, 211926)], [(1000, 1155), (1125, 2604)], [143134, 143370, 144336, 138266], -1, [(2675, 5350, 8150, 2, 3, 35321)]), (4, 211, ([(10000, 52500), (5875, 5731780), (2125, 175199), (-2575, 6137212)], [(1250, 36550), (1375, 619)], [102167, 104822, 102497, 91230], -1, []), ([(10000, 52500), (5675, 3423701), (-6175, 105088), (-6200, 6013670), (2300, 27047), (5350, 216376), (6800, 407316), (2400, 31141), (5500, 249128)], [(1000, 7919), (1250, 13672)], [141070, 142294, 140371, 137118], -1, [(2300, 5350, 6800, 1, 3, 27047), (2400, 5500, 6800, 1, 3, 31141)]))), ([(10000, 52500), (5875, 4052094), (-6375, 5480298), (1925, 4898), (1950, 386), (-2700, 2947263), (2500, 24568), (5700, 196544), (7100, 171976)], [(1250, 6214), (1375, 4905)], [118431, 119256, 119005, 111153], -1, [(2500, 5700, 7100, 1, 3, 24568)])), (0, 300, (1, 94, ([(10000, 52500), (1950, 34609), (5650, 3933696), (-2575, 105530), (-6150, 2435733), (-6175, 2636416), (2300, 15554), (4900, 62216), (8150, 241434), (2675, 64924), (5350, 259696)], [(1000, 7205), (1125, 11188)], [143327, 144457, 142612, 139624], -1, [(2300, 4900, 8150, 2, 3, 7777), (2675, 5350, 8150, 2, 3, 32462)]), (4, 211, ([(10000, 52500), (5875, 5729052), (2100, 223390), (2125, 52358)], [(1125, 17932), (1250, 65575)], [103563, 109208, 99520, 94007], -1, []), ([(10000, 52500), (2125, 2435), (5650, 3597624), (-6200, 607993), (-6225, 5167888), (2300, 51114), (5350, 408912), (6800, 357798)], [(1250, 18097), (1375, 5471)], [141733, 143404, 140644, 137703], -1, [(2300, 5350, 6800, 1, 3, 51114)]))), ([(10000, 52500), (5875, 3698924), (-6375, 6107222), (1925, 1655), (1950, 17579), (-2700, 635342), (2500, 37826), (5700, 302608), (7100, 264782)], [(1250, 13099), (1375, 9241)], [120420, 122078, 120177, 113349], -1, [(2500, 5700, 7100, 1, 3, 37826)]))), (0, 300, (1, 94, ([(10000, 52500), (1950, 27233), (1975, 10826), (5650, 4002793), (-6150, 1262752), (-6175, 3696651), (2300, 19526), (4900, 78104), (8150, 224850), (2675, 55424), (5350, 221696)], [(750, 9040), (1000, 9242), (1125, 1697)], [142770, 143898, 141735, 138960], -1, [(2300, 4900, 8150, 2, 3, 9763), (2675, 5350, 8150, 2, 3, 27712)]), (4, 211, ([(10000, 52500), (5875, 5731780), (2100, 238946), (2125, 34287)], [(750, 3205), (1125, 40249), (1250, 43953)], [103590, 109144, 99615, 93741], -1, []), ([(10000, 52500), (2125, 34927), (5650, 3868789), (-6200, 4762178), (-6225, 321465), (2400, 43833), (5500, 350664), (6800, 306831)], [(1000, 448), (1125, 9055), (1250, 23694)], [140142, 142343, 138272, 136165], -1, [(2400, 5500, 6800, 1, 3, 43833)]))), ([(10000, 52500), (5875, 3808708), (-6375, 6009093), (1975, 24715), (2675, 32400), (5350, 257136), (8150, 97200), (2300, 15942), (6800, 111594)], [(750, 1055), (1125, 940), (1250, 15074), (1375, 11829)], [123118, 125186, 122521, 116149], -1, [(2675, 5350, 8150, 2, 3, 16200), (2300, 5350, 6800, 1, 3, 15942)]))), ([(10000, 52500), (2500, 20729), (2250, 40033), (-6500, 3571187), (1875, 72329), (5650, 4737189)], [], [134202, 128683, 131174, 135704], -1, [])))), ([(10000, 52500), (2250, 110), (-6500, 3304413), (6125, 4293681), (-2875, 3234792), (-6625, 2605834), (2125, 12433)], [(1375, 2881)], [95164, 95391, 95229, 85589], -1, [])), (0, 311, (1, 81, (4, 190, (5, 190, ([(10000, 52500), (6250, 5884880), (-2250, 3444927), (1875, 15054), (1900, 278591)], [], [63918, 62972, 62972, 44678], -1, []), ([(10000, 52500), (-6500, 1707822), (-6375, 3587955), (1925, 35619), (5700, 4067170), (2300, 41574), (4900, 166296), (8150, 124722)], [], [137850, 135403, 136921, 133536], -1, [(2300, 4900, 8150, 2, 3, 20787)])), ([(10000, 52500), (-6500, 1721336), (-6375, 3573826), (1925, 35670), (5700, 4067760), (2300, 41492), (4900, 165968), (8150, 124476)], [], [137844, 136913, 135394, 133530], -1, [(2300, 4900, 8150, 2, 3, 20746)])), (4, 190, (5, 190, ([(10000, 52500), (6000, 5724337), (6125, 66385), (1925, 190042), (1950, 87379)], [(1750, 36659)], [93564, 94577, 90618, 76331], -1, []), ([(10000, 52500), (-6375, 4947315), (1900, 11599), (2100, 10740), (5700, 3999805), (2400, 14971), (5500, 119768), (6800, 104797), (1950, 10020), (2025, 20040), (2500, 16779), (5350, 134232), (6500, 117453)], [], [137051, 133780, 134893, 131584], -1, [(2400, 5500, 6800, 1, 3, 14971), (1950, 2025, 2100, 4, 1, 2505), (2500, 5350, 6500, 1, 3, 16779)])), (5, 190, (2, 81, (4, 216, ([(10000, 52500), (5875, 5736167), (2100, 5418), (2125, 275600)], [(750, 15228), (1000, 11697), (1125, 42650)], [101610, 104856, 96794, 93100], -1, []), ([(10000, 52500), (-6500, 4063390), (-6375, 522487), (5700, 4405431), (2150, 17792), (2200, 35584), (2250, 17792), (2400, 15846), (4900, 63384), (7800, 47538)], [(750, 14086), (1000, 3167), (1125, 11704)], [133349, 134413, 129150, 130188], -1, [(2150, 2200, 2250, 4, 2, 4448), (2400, 4900, 7800, 2, 3, 7923)])), ([(10000, 52500), (-6500, 2603540), (-6375, 2214847), (2025, 49431), (2050, 10413), (5700, 4216011), (2400, 17889), (5500, 143112), (6800, 125223)], [], [135775, 132959, 131589, 129784], -1, [(2400, 5500, 6800, 1, 3, 17889)])), ([(10000, 52500), (2250, 225120), (-6500, 1294919), (5625, 4895616), (5650, 398454)], [], [130706, 123341, 123341, 133209], -1, [])))), ([(10000, 52500), (-6500, 3283988), (6125, 4291338), (-2875, 3200256), (-6625, 2634009), (2100, 3813), (2125, 9272)], [], [95358, 95212, 95212, 85627], -1, []))))), (0, 290, (1, 162, (2, 68, (0, 269, ([(10000, 52500), (5250, 5346603), (-5625, 844415), (1900, 31545), (-2450, 4264214), (1375, 320), (1500, 640), (1650, 320)], [(1250, 1248), (1375, 27406), (1500, 23441)], [184212, 188450, 183305, 181992], -1, [(1375, 1500, 1650, 4, 1, 80)]), (1, 135, (4, 190, (5, 190, ([(10000, 52500), (5500, 5594424), (-2250, 3753696), (1900, 51516), (1925, 72579)], [(1250, 3693), (1375, 62135)], [151282, 156404, 150857, 143564], -1, []), ([(10000, 52500), (2250, 18196), (1875, 53615), (5575, 1536602), (5600, 3242445), (-6075, 4095164)], [(1750, 35245)], [149699, 150638, 148414, 147184], -1, [])), (2, 34, (0, 279, (1, 121, (4, 211, (5, 155, (2, 17, ([(10000, 52500), (5500, 3409812), (5375, 1975233), (2100, 60325), (-5850, 1015304), (-2450, 5638465)], [(1250, 1542), (1375, 35767)], [156927, 159836, 156504, 152835], -1, []), ([(10000, 52500), (5375, 5165364), (2050, 68772), (2100, 73342), (2200, 23652), (5100, 189216), (6500, 165564)], [(1125, 1303), (1250, 6265), (1375, 90389)], [165900, 173263, 162184, 161441], -1, [(2200, 5100, 6500, 1, 3, 23652)])), (1, 114, ([(10000, 52500), (5500, 1134840), (5375, 4371760), (2050, 37621), (2100, 49920), (-5850, 164460), (-2450, 6290006), (1500, 420), (2150, 60), (1950, 566), (2025, 4528)], [(1500, 1181)], [158201, 156644, 157613, 158792], -1, [(1500, 2100, 2150, 7, 1, 60), (1950, 2025, 2100, 1, 1, 566)]), ([(10000, 52500), (5500, 5168643), (2050, 24230), (2100, 13923), (-5850, 2330725), (-2475, 4635104)], [(1500, 32261)], [154577, 157078, 154105, 150577], -1, []))), ([(10000, 52500), (5500, 4740142), (-5850, 4552996), (-2450, 2331673), (2200, 1819), (5100, 14552), (6500, 12733)], [(1250, 11059), (1375, 15574)], [160172, 162114, 158591, 158488], -1, [(2200, 5100, 6500, 1, 3, 1819)])), ([(10000, 52500), (5375, 5330465), (2050, 26731), (-2575, 5437257), (-5850, 1129747)], [(1375, 14737), (1500, 32063)], [167816, 171679, 167041, 164045], -1, [])), (1, 121, (4, 211, (5, 155, ([(10000, 52500), (5500, 5553766), (2125, 99693), (-6025, 129583), (-2450, 5831554)], [(1250, 4116), (1375, 44650)], [149871, 153640, 149319, 144322], -1, []), (2, 17, (0, 284, (1, 114, ([(10000, 52500), (5500, 5282645), (2100, 63529), (-5950, 1550899), (-2450, 4558235), (1500, 3738), (2150, 534), (1950, 2763), (2025, 22104)], [(1500, 7548)], [149607, 147738, 149215, 149393], -1, [(1500, 2100, 2150, 7, 1, 534), (1950, 2025, 2100, 1, 1, 2763)]), ([(10000, 52500), (-2500, 4626244), (2050, 7172), (2100, 31493), (5550, 5094805), (-5950, 2675277)], [(1500, 26054)], [149551, 151563, 149293, 145346], -1, [])), (1, 114, ([(10000, 52500), (2050, 30022), (2100, 48098), (5550, 4943122), (-5950, 418698), (-5975, 1748178), (-2450, 4416837), (2300, 15461), (5350, 123688), (6800, 108227)], [(1500, 5809)], [144586, 143586, 144396, 142767], -1, [(2300, 5350, 6800, 1, 3, 15461)]), ([(10000, 52500), (-2500, 4224954), (2050, 4037), (2100, 34515), (5600, 4982448), (-6075, 3150039)], [(1500, 25421)], [144849, 146814, 144604, 140213], -1, []))), ([(10000, 52500), (2050, 63806), (2100, 89703), (5525, 5329530), (-6050, 877035), (-6075, 419273)], [(1500, 64632)], [149211, 153519, 145062, 146354], -1, []))), (5, 155, (2, 17, (0, 284, (1, 114, ([(10000, 52500), (2125, 3420), (5550, 4237564), (-5950, 4516510), (-2450, 2440434), (2300, 33008), (5350, 264064), (6800, 231056)], [(1250, 9817), (1375, 11817)], [152062, 153683, 152063, 148333], -1, [(2300, 5350, 6800, 1, 3, 33008)]), ([(10000, 52500), (-2500, 4026472), (2125, 24603), (5550, 4987984), (-5950, 3235539), (2100, 352), (2150, 704), (2200, 352), (2300, 343), (5350, 2744), (6800, 2401)], [(1250, 5946), (1375, 22924)], [150597, 152809, 149843, 146800], -1, [(2100, 2150, 2200, 4, 2, 88), (2300, 5350, 6800, 1, 3, 343)])), (1, 114, (4, 216, ([(10000, 52500), (5550, 3424885), (-5950, 4755692), (-2450, 1562220), (2100, 380), (2150, 760), (2200, 380), (2300, 82185), (5350, 657480), (6800, 575295)], [(1250, 2480), (1375, 12916)], [150225, 151421, 151824, 144848], -1, [(2100, 2150, 2200, 4, 2, 95), (2300, 5350, 6800, 1, 3, 82185)]), ([(10000, 52500), (5625, 1994946), (5600, 1813995), (-6075, 5569750), (-2450, 554171), (2300, 44855), (5350, 358840), (6800, 313985)], [(1250, 3742), (1375, 18185)], [146757, 148459, 145973, 143126], -1, [(2300, 5350, 6800, 1, 3, 44855)])), ([(10000, 52500), (5625, 1161755), (2125, 5345), (5650, 3629265), (-6075, 3936963), (-2525, 3536080), (2100, 4420), (2150, 8840), (2200, 4420), (2300, 3599), (5350, 28792), (6800, 25193)], [(1375, 22744), (1500, 4758)], [141323, 143507, 140780, 136426], -1, [(2100, 2150, 2200, 4, 2, 1105), (2300, 5350, 6800, 1, 3, 3599)]))), ([(10000, 52500), (5625, 1788467), (2125, 32890), (5650, 2669386), (-6075, 4417597), (2300, 7567), (5350, 60536), (6800, 52969), (2400, 10921), (5100, 87368), (6200, 76447), (2100, 4760), (2150, 9520), (2200, 4760)], [(750, 1767), (1250, 9088), (1375, 40566)], [144318, 148139, 141522, 140274], -1, [(2300, 5350, 6800, 1, 3, 7567), (2400, 5100, 6200, 1, 3, 10921), (2100, 2150, 2200, 4, 2, 1190)])), (2, 17, (0, 284, (1, 114, ([(10000, 52500), (2125, 65364), (5525, 4940735), (-5950, 3446095), (1500, 15582), (2200, 17808), (2250, 2226)], [(1500, 29903)], [149898, 146770, 147719, 152700], -1, [(1500, 2200, 2250, 7, 1, 2226)]), ([(10000, 52500), (-2500, 4320324), (2125, 20290), (5550, 5003023), (-5950, 3183658), (2100, 828), (2150, 1656), (2200, 828)], [(1500, 25738)], [150443, 152496, 149892, 146569], -1, [(2100, 2150, 2200, 4, 2, 207)])), (1, 114, ([(10000, 52500), (5625, 2842792), (2125, 45373), (5600, 1529831), (-6075, 4439472), (1500, 13349), (2200, 14122), (2250, 1745), (2400, 22976), (5500, 183808), (6800, 160832), (2150, 1296)], [(1500, 19345)], [141336, 138559, 140398, 141548], -1, [(1500, 2200, 2250, 7, 1, 1745), (2400, 5500, 6800, 1, 3, 22976), (1500, 2150, 2200, 7, 1, 162)]), ([(10000, 52500), (5625, 317902), (2125, 1884), (5650, 4544419), (-6075, 3867991), (-2525, 3832898), (2100, 5476), (2150, 10952), (2200, 5476)], [(1500, 23853)], [140582, 142489, 140075, 135837], -1, [(2100, 2150, 2200, 4, 2, 1369)]))), ([(10000, 52500), (2250, 11737), (2125, 61047), (5650, 4795193), (-6075, 4216740)], [(1500, 44955)], [140937, 144065, 137187, 138099], -1, [])))), (4, 211, (5, 155, ([(10000, 52500), (5500, 4127490), (2125, 119550), (5525, 1456872)], [(1500, 229707)], [162456, 182784, 158063, 144966], -1, []), (2, 17, ([(10000, 52500), (2050, 7772), (2100, 23561), (5575, 5039940), (-2600, 4476181), (-6075, 2820506)], [(1500, 31284)], [147017, 149597, 146656, 142004], -1, []), ([(10000, 52500), (2050, 44062), (2100, 72641), (5550, 5116495), (5575, 34383), (-6075, 2216597)], [(1500, 77056)], [150529, 156495, 146836, 145680], -1, []))), (5, 155, ([(10000, 52500), (5625, 2667399), (5650, 2189945), (-2600, 2277207), (-6075, 3871736), (2150, 11548), (2200, 7124), (2250, 900), (2100, 5324)], [(1500, 70585)], [145451, 151669, 143852, 137865], -1, [(2150, 2200, 2250, 4, 2, 225), (2100, 2150, 2200, 4, 2, 1331)]), ([(10000, 52500), (5625, 2406753), (5600, 2542115), (-2600, 4037606), (-6075, 3369151), (2100, 6404), (2150, 12808), (2200, 6404)], [(1500, 30266)], [143385, 145811, 142664, 138533], -1, [(2100, 2150, 2200, 4, 2, 1601)]))))), ([(10000, 52500), (5625, 3026702), (2025, 52677), (5600, 1486208), (-6075, 4071138), (2300, 854), (5350, 6832), (6800, 5978), (2400, 17942), (5100, 143536), (6200, 125594)], [(1000, 7027), (1250, 16380), (1375, 37442)], [147617, 152001, 145545, 142725], -1, [(2300, 5350, 6800, 1, 3, 854), (2400, 5100, 6200, 1, 3, 17942)]))), ([(10000, 52500), (1875, 2169), (2125, 15681), (5525, 3311920), (5550, 1821169), (-2725, 4734416), (-6075, 2297982)], [(1625, 6984), (1750, 40241)], [151044, 155611, 149996, 144973], -1, []))), (0, 269, ([(10000, 52500), (5250, 5347288), (-5625, 897684), (1900, 334), (1925, 75056)], [(1625, 4832), (1750, 66572)], [188192, 191959, 183094, 182705], -1, []), (1, 135, (4, 190, ([(10000, 52500), (5625, 3093129), (1925, 66316), (5600, 1803838), (-6075, 3663440)], [(2250, 40318)], [148352, 150278, 144609, 140180], -1, []), ([(10000, 52500), (5625, 4158093), (2050, 71727), (5650, 684833), (-6075, 3951833)], [(1750, 6713), (2000, 24871)], [144665, 145689, 140595, 139585], -1, [])), ([(10000, 52500), (2250, 85747), (5375, 5493680), (-6075, 267254)], [(1250, 4580), (1625, 3362), (2000, 65458), (2250, 109306)], [175328, 193818, 167441, 163477], -1, [])))), ([(10000, 52500), (2500, 8169), (2250, 36913), (5375, 5201784), (-6075, 1628105)], [(2000, 181791)], [180762, 201970, 171036, 168344], -1, [])), (1, 162, (2, 68, (0, 311, (1, 135, (4, 190, (5, 190, ([(10000, 52500), (6000, 1131483), (6125, 4696260), (1925, 271722)], [(1375, 104774), (1500, 8750)], [85603, 94613, 85778, 63867], -1, []), ([(10000, 52500), (2250, 19220), (-6500, 4876718), (1875, 45991), (5700, 3828908), (5725, 605086)], [(1750, 22681), (2000, 7789)], [136064, 136916, 134961, 132145], -1, [])), (2, 34, (0, 300, (1, 121, (4, 211, (1, 114, ([(10000, 52500), (2050, 17276), (2100, 18309), (5650, 3450627), (-6075, 2987896), (-6100, 1750523), (-2450, 338828), (2250, 27727), (5350, 221816), (6800, 549031), (2400, 50706), (5500, 405648)], [(1375, 15857), (1500, 12687)], [140937, 143289, 141459, 134629], -1, [(2250, 5350, 6800, 1, 3, 27727), (2400, 5500, 6800, 1, 3, 50706)]), ([(10000, 52500), (2050, 4124), (2100, 38966), (5675, 4702129), (-6175, 2615683), (-6200, 1198267), (-2525, 2882555), (2300, 8471), (5350, 67768), (6800, 59297)], [(1250, 15846), (1375, 19469)], [137918, 140548, 137418, 132166], -1, [(2300, 5350, 6800, 1, 3, 8471)])), (5, 155, (2, 17, (0, 295, (1, 114, (4, 216, ([(10000, 52500), (5725, 283265), (2100, 9428), (2150, 75424), (2200, 65996), (2300, 341830), (5350, 2734640), (6800, 2392810)], [(1500, 36629)], [123856, 126673, 134321, 102939], -1, [(2100, 2150, 2200, 1, 1, 9428), (2300, 5350, 6800, 1, 3, 341830)]), ([(10000, 52500), (-6125, 3503791), (5675, 3791370), (-6150, 1955174), (-2450, 1481265), (2300, 23707), (5350, 367368), (6800, 165949), (2500, 22214), (6500, 155498)], [(1250, 14540), (1375, 5322)], [142004, 143389, 141899, 137503], -1, [(2300, 5350, 6800, 1, 3, 23707), (2500, 5350, 6500, 1, 3, 22214)])), ([(10000, 52500), (2125, 5577), (5675, 3459093), (-6150, 4281844), (5700, 1215560), (-2525, 3245560), (2300, 5306), (5350, 42448), (6800, 37142), (2100, 3796), (2150, 7592), (2200, 3796)], [(1375, 16768), (1500, 10519)], [137929, 140136, 137466, 132577], -1, [(2300, 5350, 6800, 1, 3, 5306), (2100, 2150, 2200, 4, 2, 949)])), ([(10000, 52500), (5750, 4397040), (2125, 2376), (-2700, 2844706), (-6175, 2129983), (-6200, 2437669), (2500, 19292), (5500, 154336), (6800, 135044), (2025, 1846), (2150, 7384), (2200, 5538)], [(1375, 1822), (1500, 27808)], [131506, 134032, 131316, 124894], -1, [(2500, 5500, 6800, 1, 3, 19292), (2025, 2150, 2200, 2, 2, 923)])), ([(10000, 52500), (-6250, 483438), (5675, 4210696), (-6225, 4103609), (2300, 2005), (5350, 181480), (6800, 14035), (2500, 20680), (6500, 144760), (2100, 12736), (2150, 25472), (2200, 12736), (2400, 5142), (5100, 41136), (6200, 35994)], [(1250, 2319), (1375, 43221), (1500, 5465)], [140640, 144540, 138167, 135824], -1, [(2300, 5350, 6800, 1, 3, 2005), (2500, 5350, 6500, 1, 3, 20680), (2100, 2150, 2200, 4, 2, 3184), (2400, 5100, 6200, 1, 3, 5142)])), (2, 17, (1, 114, ([(10000, 52500), (2125, 41550), (5675, 4154657), (-6200, 1806568), (-6225, 2982454), (1500, 12187), (2150, 840), (2200, 13193), (2400, 12775), (5500, 102200), (6800, 89425), (2500, 16046), (5350, 128368), (6500, 112322), (2250, 1636)], [(1500, 17813)], [136690, 134166, 135955, 135949], -1, [(1500, 2150, 2200, 7, 1, 105), (2400, 5500, 6800, 1, 3, 12775), (2500, 5350, 6500, 1, 3, 16046), (1500, 2200, 2250, 7, 1, 1636)]), ([(10000, 52500), (-6250, 3410157), (-6225, 851151), (5700, 4718527), (-2550, 3541983), (2100, 5596), (2150, 11192), (2200, 5596), (2300, 320), (5350, 2560), (6800, 2240)], [(1500, 22909)], [135169, 137007, 134696, 129908], -1, [(2100, 2150, 2200, 4, 2, 1399), (2300, 5350, 6800, 1, 3, 320)])), ([(10000, 52500), (-6250, 4736956), (5700, 231912), (5725, 4395315), (2150, 32993), (2200, 20128), (2250, 807), (2100, 13672)], [(1500, 41009)], [133501, 136332, 130076, 129881], -1, [(2150, 2200, 2250, 7, 1, 807), (2100, 2150, 2200, 4, 2, 3418)])))), (4, 211, ([(10000, 52500), (-6250, 14923), (-2625, 3374762), (2050, 8364), (2100, 28378), (5675, 4854586), (-6225, 3629300)], [(1375, 34922), (1500, 1689)], [137378, 140235, 136709, 131414], -1, []), ([(10000, 52500), (-6250, 772149), (-2625, 3388277), (-6225, 3249501), (5700, 4784573), (2150, 11692), (2200, 8708), (2250, 1908), (2100, 4892)], [(1375, 29888), (1500, 1980)], [134639, 137128, 133799, 128963], -1, [(2150, 2200, 2250, 4, 2, 477), (2100, 2150, 2200, 4, 2, 1223)]))), ([(10000, 52500), (-2750, 2383880), (5875, 4300733), (-6375, 5201035), (2050, 9910), (2100, 5976), (2500, 12863), (5500, 102904), (6800, 90041), (1650, 127), (2025, 1016), (2150, 889)], [(1375, 8221), (1500, 21925)], [119711, 122207, 119552, 111865], -1, [(2500, 5500, 6800, 1, 3, 12863), (1650, 2025, 2150, 1, 2, 127)])), (0, 300, (1, 121, (4, 211, ([(10000, 52500), (-6250, 240772), (2050, 69926), (2100, 42330), (5650, 4970949), (-6225, 2813187)], [(1125, 18021), (1250, 46913)], [139554, 143811, 136570, 134537], -1, []), ([(10000, 52500), (-6250, 4951132), (2125, 44087), (5675, 192351), (5700, 4153837), (2300, 14767), (5350, 118136), (6800, 103369)], [(1000, 5251), (1250, 30005), (1375, 12014)], [136652, 139891, 134088, 132007], -1, [(2300, 5350, 6800, 1, 3, 14767)])), ([(10000, 52500), (-6250, 4639317), (2050, 5611), (2100, 47793), (5725, 4651408)], [(1375, 18475), (1500, 52774)], [136233, 141932, 133577, 129175], -1, [])), ([(10000, 52500), (5875, 4016986), (-6375, 5786450), (2025, 17404), (2050, 17035), (2500, 22252), (5500, 178016), (6800, 155764)], [(750, 4639), (1375, 31496), (1500, 9513)], [122664, 126166, 121534, 114941], -1, [(2500, 5500, 6800, 1, 3, 22252)])))), ([(10000, 52500), (2250, 7313), (-6500, 3787807), (-2750, 3654538), (1875, 1674), (2125, 10188), (5700, 4716893)], [(1625, 6292), (1750, 34522)], [133334, 137281, 132440, 125926], -1, [])), ([(10000, 52500), (2250, 255), (-6500, 2500737), (6125, 4207478), (-2875, 2147222), (-6625, 3691753), (2125, 18403)], [(1500, 13820), (1625, 5856)], [97158, 98868, 96916, 87188], -1, [])), (0, 311, (1, 135, (4, 190, (1, 114, ([(10000, 52500), (-6500, 4113567), (-6375, 256026), (1950, 38292), (1975, 27890), (5725, 4588688)], [(2250, 43477), (2500, 625)], [134410, 137616, 131879, 126229], -1, []), ([(10000, 52500), (2000, 2388), (-6500, 4048796), (2025, 70588), (5700, 601952), (5725, 4063203)], [(2250, 21376), (2500, 28670)], [135118, 138686, 131518, 125490], -1, [])), (1, 114, (4, 216, ([(10000, 52500), (-6500, 2206691), (2100, 78465), (2125, 79808), (5675, 4606598), (5700, 492198)], [(2500, 27819)], [132864, 132994, 127451, 126979], -1, []), ([(10000, 52500), (2250, 101515), (-6500, 4034277), (5700, 1378759), (5725, 3287336)], [(750, 6760), (3000, 11181)], [130495, 129625, 124053, 126117], -1, [])), ([(10000, 52500), (5750, 1689189), (-6500, 4632026), (2050, 12326), (2100, 52782), (5725, 2835604)], [(1750, 7210), (2000, 30187)], [132398, 134388, 128842, 125606], -1, []))), ([(10000, 52500), (5750, 2951498), (2250, 54405), (-6500, 4211441), (5725, 1684985)], [(1625, 21855), (2000, 64611), (2250, 14065)], [135034, 144269, 130137, 123344], -1, [])), ([(10000, 52500), (-6500, 1979811), (6125, 4155973), (-2875, 1233475), (-6625, 4378971), (2100, 19317), (2125, 10620)], [(2000, 12361), (2250, 5927)], [98642, 99874, 97520, 88260], -1, []))), ([(10000, 52500), (5750, 2965468), (2500, 10399), (2250, 24555), (-6875, 4828548), (5725, 1286366)], [(2000, 120392)], [132813, 145740, 127011, 120483], -1, [])))))), (0, 166, ([(10000, 52500), (5000, 2884538), (4750, 2460826), (-1775, 6592959)], [(750, 7313)], [226348, 226700, 226836, 226700], -1, []), (0, 249, ([(10000, 52500), (5250, 3444128), (5000, 2013720), (-5250, 160339), (-2250, 4062572), (-2000, 2659971), (-1775, 123538), (-2200, 1901165)], [(750, 414)], [189344, 189357, 189357, 188314], -1, []), (1, 108, (0, 290, (1, 54, (0, 269, ([(10000, 52500), (5250, 5430768), (-5625, 225783), (1875, 19645), (-2475, 7151633), (1200, 1458), (1300, 3888), (1375, 2430)], [], [181748, 181750, 181748, 181136], -1, [(1200, 1300, 1375, 3, 0, 243), (1200, 1300, 1375, 3, 2, 243)]), (1, 27, ([(10000, 52500), (5500, 1833440), (5375, 3314664), (-6050, 1797289), (-2525, 1000745), (-2550, 7448496)], [], [166227, 166227, 166227, 164168], -1, []), (4, 190, (5, 190, ([(10000, 52500), (5750, 5709559), (1875, 148190), (-2200, 7450609)], [], [117622, 117622, 117622, 107746], -1, []), ([(10000, 52500), (5500, 1320435), (2250, 2261), (1900, 29315), (2125, 8815), (5525, 3665031), (-2600, 4360248), (-6075, 2908057)], [], [152600, 150640, 152577, 151793], -1, [])), ([(10000, 52500), (5500, 2408171), (2250, 2015), (1900, 27042), (2125, 8136), (5525, 2596909), (-2600, 4672589), (-6075, 2799962)], [], [153054, 153054, 151300, 152075], -1, [])))), (2, 54, (0, 269, (1, 81, ([(10000, 52500), (5250, 2813776), (5375, 2015785), (-5625, 2110414), (-2450, 4345476), (1450, 2580), (1500, 5160), (1550, 2580), (2200, 42800), (4750, 171200), (8150, 128400)], [], [178871, 178871, 179202, 177382], -1, [(1450, 1500, 1550, 4, 2, 645), (2200, 4750, 8150, 2, 3, 21400)]), (4, 190, ([(10000, 52500), (5250, 2056443), (5375, 1858164), (-5625, 2458092), (1875, 39407), (1600, 1677), (1750, 4472), (1850, 2795), (2100, 13648), (5100, 605200), (6500, 95536), (2300, 62002), (6200, 434014)], [(1250, 6008), (1375, 42629)], [180669, 184464, 180676, 177334], -1, [(1600, 1750, 1850, 3, 2, 559), (2100, 5100, 6500, 1, 3, 13648), (2300, 5100, 6200, 1, 3, 62002)]), ([(10000, 52500), (5250, 3554966), (5375, 1106953), (-5625, 1799020), (1950, 38130), (-2475, 2471522), (2100, 339), (4900, 2712), (6200, 240674), (2300, 34043), (5100, 272344)], [(1250, 21255), (1375, 21470)], [181202, 184284, 180164, 179929], -1, [(2100, 4900, 6200, 1, 3, 339), (2300, 5100, 6200, 1, 3, 34043)]))), (1, 81, (4, 190, (5, 190, ([(10000, 52500), (-2250, 6807434), (1875, 10331), (1900, 126044), (5650, 5664714)], [(1000, 5342)], [128622, 128919, 128745, 121422], -1, []), ([(10000, 52500), (2250, 5143), (2000, 1173), (-2625, 3244284), (1900, 36245), (2125, 8158), (5525, 3269361), (5550, 1665091), (-6075, 3191998)], [(2000, 2104)], [151703, 149370, 151489, 151016], -1, [])), (2, 27, ([(10000, 52500), (5550, 2508303), (5575, 1564497), (-6075, 4954659), (-2475, 1129293), (2250, 68196), (4750, 272784), (8150, 204588)], [(750, 2316), (1000, 1965)], [154244, 154416, 153595, 151908], -1, [(2250, 4750, 8150, 2, 3, 34098)]), (0, 279, ([(10000, 52500), (5500, 364023), (5375, 4031493), (1900, 33519), (-5850, 3754738), (2200, 60320), (4750, 241280), (8150, 180960)], [(750, 3550), (1000, 9246)], [170466, 171241, 168493, 170717], -1, [(2200, 4750, 8150, 2, 3, 30160)]), ([(10000, 52500), (5625, 1244909), (1900, 26081), (5600, 2958806), (-6075, 4984908), (2250, 53392), (4750, 213568), (8150, 160176)], [(750, 8694), (1000, 1647)], [148661, 149262, 147054, 146504], -1, [(2250, 4750, 8150, 2, 3, 26696)])))), (4, 190, (5, 190, ([(10000, 52500), (-2250, 3718698), (1900, 136232), (5550, 5619088)], [(1250, 38972), (1375, 20911)], [144111, 148486, 143975, 136288], -1, []), ([(10000, 52500), (2250, 13043), (2000, 2572), (-2625, 2076485), (1875, 36624), (1950, 2497), (2050, 2686), (2100, 1852), (2125, 1642), (5550, 4887045), (-6075, 3464737)], [(1750, 14815)], [150988, 149672, 150630, 150028], -1, [])), (5, 190, (1, 98, (2, 27, (0, 279, (2, 13, ([(10000, 52500), (5500, 4102118), (-2500, 2018976), (-5850, 4406008), (2500, 16872), (5100, 351312), (8150, 50616), (2150, 35478), (6500, 248346)], [(1125, 12742)], [159561, 160381, 159680, 157053], -1, [(2500, 5100, 8150, 2, 3, 8436), (2150, 5100, 6500, 1, 3, 35478)]), (1, 89, ([(10000, 52500), (5500, 955244), (5375, 3358731), (-5850, 3909690), (-2475, 1875851), (2250, 67804), (4750, 271216), (8150, 203412)], [(1000, 5854), (1125, 2506)], [169628, 170114, 169335, 168440], -1, [(2250, 4750, 8150, 2, 3, 33902)]), (4, 211, ([(10000, 52500), (5375, 3992331), (-5625, 1527166), (2100, 72990), (2200, 167702), (4750, 670808), (8150, 503106)], [(1250, 14991)], [167581, 168763, 168563, 163584], -1, [(2200, 4750, 8150, 2, 3, 83851)]), ([(10000, 52500), (5500, 2092849), (5375, 2085501), (-5850, 4795212), (2250, 67686), (4750, 270744), (8150, 203058)], [(1125, 19897)], [167203, 168284, 165650, 166494], -1, [(2250, 4750, 8150, 2, 3, 33843)])))), (2, 13, ([(10000, 52500), (5575, 4036451), (-6075, 4647361), (-2550, 2093532), (2500, 21270), (5100, 324672), (8150, 63810), (2150, 29949), (6500, 209643)], [(1125, 11138)], [150910, 151627, 151037, 147670], -1, [(2500, 5100, 8150, 2, 3, 10635), (2150, 5100, 6500, 1, 3, 29949)]), (1, 89, (4, 211, ([(10000, 52500), (2050, 48296), (2100, 95902), (5600, 5622944), (-2475, 5406095)], [(1000, 24845)], [133939, 135308, 132394, 129904], -1, []), ([(10000, 52500), (5575, 4004156), (-6075, 5399426), (2250, 67884), (4750, 271536), (8150, 203652)], [(750, 216), (1000, 4348)], [152002, 152349, 150127, 150456], -1, [(2250, 4750, 8150, 2, 3, 33942)])), (4, 211, ([(10000, 52500), (2125, 122981), (5550, 440513), (5575, 2828653), (2200, 295336), (4750, 1181344), (8150, 886008)], [], [153444, 153444, 158837, 141462], -1, [(2200, 4750, 8150, 2, 3, 147668)]), ([(10000, 52500), (5625, 892643), (5650, 3165582), (-6075, 5689283), (2250, 56500), (4750, 226000), (8150, 169500)], [(1125, 16501)], [146398, 147270, 145015, 143798], -1, [(2250, 4750, 8150, 2, 3, 28250)]))))), (2, 41, (0, 279, (1, 89, ([(10000, 52500), (5500, 4290388), (1925, 23141), (-5850, 4574109), (2250, 60770), (4750, 243080), (8150, 182310)], [(750, 1625), (1000, 12197)], [160223, 160907, 158758, 159154], -1, [(2250, 4750, 8150, 2, 3, 30385)]), (4, 211, ([(10000, 52500), (5375, 4032914), (-5625, 1548443), (2050, 3744), (2100, 71558), (2200, 161486), (4750, 645944), (8150, 484458)], [(1250, 10761)], [168273, 169431, 169000, 164255], -1, [(2200, 4750, 8150, 2, 3, 80743)]), ([(10000, 52500), (5500, 1681442), (5375, 2379121), (-5850, 4836762), (2300, 81166), (4900, 324664), (8150, 243498)], [(1125, 12721)], [167568, 168266, 166162, 166942], -1, [(2300, 4900, 8150, 2, 3, 40583)]))), (1, 89, (4, 211, ([(10000, 52500), (-2500, 5159757), (2050, 57914), (2100, 88266), (5600, 5622944)], [(1000, 25983)], [133800, 135232, 132065, 129934], -1, []), ([(10000, 52500), (5575, 4020026), (-6075, 5334034), (2250, 68036), (4750, 272144), (8150, 204108)], [(1000, 9101)], [151554, 152006, 149637, 149793], -1, [(2250, 4750, 8150, 2, 3, 34018)])), (4, 211, ([(10000, 52500), (5500, 3881859), (2125, 137827), (2200, 214944), (4750, 859776), (8150, 644832)], [(1375, 15930)], [156121, 157750, 158459, 147441], -1, [(2200, 4750, 8150, 2, 3, 107472)]), ([(10000, 52500), (5625, 2418994), (5650, 1642230), (-6075, 5615105), (2250, 58132), (4750, 232528), (8150, 174396)], [(1125, 13708)], [146547, 147293, 145014, 144095], -1, [(2250, 4750, 8150, 2, 3, 29066)])))), (0, 279, (1, 89, ([(10000, 52500), (5500, 4353861), (1925, 29774), (-5850, 4443136), (2250, 55640), (4750, 222560), (8150, 166920)], [(1000, 6998)], [159640, 160344, 157984, 158787], -1, [(2250, 4750, 8150, 2, 3, 27820)]), (4, 211, ([(10000, 52500), (5250, 2561333), (5375, 1918346), (2050, 72867), (2100, 47658), (2200, 133328), (4750, 533312), (8150, 399984)], [(1125, 28679)], [169817, 171635, 168625, 168028], -1, [(2200, 4750, 8150, 2, 3, 66664)]), ([(10000, 52500), (5375, 5096051), (2125, 97278), (-5850, 2413819)], [(1000, 12161), (1125, 38820)], [167477, 170408, 161988, 170411], -1, []))), (1, 89, (4, 211, ([(10000, 52500), (-2500, 4969203), (2050, 63805), (2100, 85592), (5600, 5622944)], [(1000, 26330)], [133741, 135222, 131873, 130002], -1, []), ([(10000, 52500), (2125, 22340), (5575, 4114426), (-6075, 4977552), (2300, 63950), (4900, 255800), (8150, 191850)], [(1000, 1620), (1125, 3484)], [150671, 151415, 148440, 149141], -1, [(2300, 4900, 8150, 2, 3, 31975)])), (4, 211, ([(10000, 52500), (2125, 153222), (5525, 4206929), (2200, 175954), (4750, 703816), (8150, 527862)], [(1250, 10366)], [150464, 152163, 150819, 143402], -1, [(2200, 4750, 8150, 2, 3, 87977)]), ([(10000, 52500), (5625, 1983179), (2125, 16332), (5600, 2116124), (-6075, 5282117), (2300, 60004), (4900, 240016), (8150, 180012)], [(1125, 5030)], [147539, 148257, 145695, 145687], -1, [(2300, 4900, 8150, 2, 3, 30002)])))))), (2, 27, (0, 279, (4, 211, ([(10000, 52500), (5250, 895293), (-2500, 1953340), (5375, 2771153), (1950, 7738), (-5850, 3123068), (2200, 82879), (5100, 663032), (6500, 580153)], [(1375, 22082)], [171881, 173561, 173120, 168261], -1, [(2200, 5100, 6500, 1, 3, 82879)]), ([(10000, 52500), (5500, 382297), (5375, 3522896), (-5850, 4641446), (2200, 51621), (5100, 412968), (6500, 361347)], [(1250, 26668), (1375, 6042)], [170924, 172991, 169469, 169944], -1, [(2200, 5100, 6500, 1, 3, 51621)])), (4, 211, ([(10000, 52500), (5500, 1610506), (2125, 115613), (2200, 252400), (5100, 2019200), (6500, 1766800)], [(750, 2553), (1375, 22233)], [151055, 153068, 156780, 138610], -1, [(2200, 5100, 6500, 1, 3, 252400)]), (2, 13, ([(10000, 52500), (5550, 174239), (5575, 3396678), (-6075, 5685066), (2500, 4158), (5350, 460688), (6500, 29106), (2300, 53428), (6800, 373996)], [(1125, 22193), (1250, 3799)], [150037, 151410, 149127, 147095], -1, [(2500, 5350, 6500, 1, 3, 4158), (2300, 5350, 6800, 1, 3, 53428)]), ([(10000, 52500), (5550, 2119416), (5575, 1379182), (-6075, 5684885), (2250, 27375), (5350, 219000), (6800, 433244), (2400, 34517), (5500, 276136)], [(1250, 8520), (1375, 14598)], [150704, 152280, 149985, 147488], -1, [(2250, 5350, 6800, 1, 3, 27375), (2400, 5500, 6800, 1, 3, 34517)])))), (2, 41, (0, 279, (4, 211, ([(10000, 52500), (2000, 1603), (5375, 3386043), (2025, 43898), (-5850, 2894173), (2300, 102005), (5100, 816040), (6200, 714035)], [(1375, 43118)], [174281, 177422, 174174, 171383], -1, [(2300, 5100, 6200, 1, 3, 102005)]), ([(10000, 52500), (5375, 4346693), (2125, 32878), (-5850, 3645955), (2200, 34518), (5100, 276144), (6500, 241626)], [(1125, 1708), (1250, 21281), (1375, 28044)], [170531, 173927, 167856, 169867], -1, [(2200, 5100, 6500, 1, 3, 34518)])), (4, 211, ([(10000, 52500), (5500, 4128359), (2125, 162257), (2150, 92834), (5100, 742672), (6500, 649838)], [(1250, 12346), (1375, 45176)], [148192, 152861, 147009, 142297], -1, [(2150, 5100, 6500, 1, 3, 92834)]), ([(10000, 52500), (2125, 42638), (5575, 4014876), (-6075, 4622291), (2400, 42382), (5500, 218200), (6800, 190925), (5350, 120856), (6500, 105749)], [(1250, 16268), (1375, 25136)], [148926, 151763, 146940, 145977], -1, [(2400, 5500, 6800, 1, 3, 27275), (2400, 5350, 6500, 1, 3, 15107)]))), (0, 279, (4, 211, ([(10000, 52500), (5375, 4397049), (2050, 81753), (2100, 27505), (-5850, 1048320), (2300, 59560), (5100, 476480), (6200, 416920)], [(1250, 3399), (1375, 75019)], [168901, 174558, 166766, 166049], -1, [(2300, 5100, 6200, 1, 3, 59560)]), ([(10000, 52500), (5500, 4964856), (2125, 77285), (-5850, 3456954)], [(1125, 12809), (1250, 42301)], [156187, 159690, 151966, 156089], -1, [])), (4, 211, ([(10000, 52500), (5500, 4128359), (2125, 162257), (2150, 92834), (5100, 742672), (6500, 649838)], [(1250, 22954), (1375, 45176)], [148198, 152859, 147007, 142296], -1, [(2150, 5100, 6500, 1, 3, 92834)]), ([(10000, 52500), (2125, 48400), (5575, 4135220), (-6075, 4485563), (2400, 36819), (5500, 294552), (6800, 257733)], [(1250, 16811), (1375, 26526)], [147641, 150671, 145419, 144695], -1, [(2400, 5500, 6800, 1, 3, 36819)])))))), ([(10000, 52500), (5250, 3394793), (2250, 66196), (5375, 2028825), (1875, 109966), (-6050, 318965)], [], [169974, 161372, 164990, 178542], -1, []))))), (0, 269, (1, 81, ([(10000, 52500), (5250, 1181413), (5375, 2702785), (-5625, 3216770), (-2450, 417188), (1600, 15508), (1650, 8524), (1750, 420), (2300, 70349), (5100, 562792), (6200, 492443), (1550, 7404)], [(1000, 8)], [179045, 180108, 179045, 177335], -1, [(1600, 1650, 1750, 5, 0, 140), (2300, 5100, 6200, 1, 3, 70349), (1550, 1600, 1650, 4, 1, 1851)]), (4, 190, (5, 190, ([(10000, 52500), (5250, 2442924), (-2250, 3449961), (5375, 3074563), (1875, 84465), (1500, 2280), (1550, 4560), (1600, 2280)], [(1125, 2283), (1250, 43601)], [172867, 176496, 172452, 169545], -1, [(1500, 1550, 1600, 4, 1, 570)]), ([(10000, 52500), (5250, 3433350), (2250, 6581), (5375, 1726150), (-5625, 1977276), (1875, 91355)], [(2000, 6882)], [180851, 178865, 180406, 184022], -1, [])), ([(10000, 52500), (5250, 4294153), (5375, 911173), (-5625, 1801376), (1950, 83467)], [(1125, 43896), (1250, 5061)], [180513, 184030, 176978, 182782], -1, []))), (1, 81, (4, 190, (5, 190, ([(10000, 52500), (-2250, 5998229), (1875, 92980), (1900, 52006), (5650, 5664714)], [(750, 6678)], [128665, 129215, 128674, 121639], -1, []), ([(10000, 52500), (2250, 16672), (1875, 72722), (5550, 4823966), (-6075, 3770827)], [], [151460, 149117, 151460, 152073], -1, [])), ([(10000, 52500), (1925, 41168), (5575, 578399), (5600, 3809795), (-6075, 4630912), (2250, 38694), (4750, 154776), (8150, 116082)], [(750, 12834)], [148011, 149051, 146050, 146273], -1, [(2250, 4750, 8150, 2, 3, 19347)])), (4, 190, (5, 190, ([(10000, 52500), (-2250, 1036288), (1875, 171893), (5600, 5643212)], [(1250, 54787), (1375, 18199)], [138147, 143973, 137516, 129715], -1, []), ([(10000, 52500), (2250, 15588), (1875, 70407), (5525, 4800855), (-6075, 3781327)], [(2000, 1761)], [156286, 154566, 155923, 156738], -1, [])), (5, 190, (2, 81, (0, 279, (4, 213, ([(10000, 52500), (5375, 4117623), (2050, 69273), (2100, 24903), (-5850, 1470678), (2300, 72613), (5100, 580904), (6200, 508291)], [(1250, 6594), (1375, 52069)], [169187, 173877, 167433, 166661], -1, [(2300, 5100, 6200, 1, 3, 72613)]), ([(10000, 52500), (5375, 5079618), (2125, 88124), (-5850, 2535572)], [(1125, 28879), (1250, 18355)], [167552, 171036, 162478, 170130], -1, [])), (4, 216, ([(10000, 52500), (5500, 3094585), (2125, 59566), (2300, 156193), (5100, 1249544), (6200, 1093351), (2100, 21708), (2150, 43416), (2200, 21708)], [(1250, 6331), (1375, 23590)], [155237, 158721, 154527, 150767], -1, [(2300, 5100, 6200, 1, 3, 156193), (2100, 2150, 2200, 4, 2, 5427)]), ([(10000, 52500), (5575, 2361512), (5600, 1998998), (-6075, 4110735), (2150, 17036), (2200, 34072), (2250, 17036), (2400, 27665), (5500, 221320), (6800, 193655)], [(1250, 28908), (1375, 12198)], [144712, 147771, 141368, 142881], -1, [(2150, 2200, 2250, 4, 2, 4259), (2400, 5500, 6800, 1, 3, 27665)]))), ([(10000, 52500), (2000, 2075), (5625, 3634877), (2025, 78368), (5600, 1201471), (-6075, 3948032)], [], [142218, 145654, 140341, 141256], -1, [])), ([(10000, 52500), (5250, 3394793), (2250, 66196), (5375, 2028825), (1875, 93133), (-6050, 318965)], [(1750, 18848)], [172177, 169335, 168480, 178463], -1, []))))))), (1, 54, (0, 311, ([(10000, 52500), (-6375, 5268250), (5675, 3945065), (-2450, 1036253), (1300, 2032), (1375, 4064), (1450, 2032), (2200, 58872), (4750, 235488), (8150, 176616)], [], [143116, 143116, 143118, 138152], -1, [(1300, 1375, 1450, 4, 0, 254), (1300, 1375, 1450, 4, 1, 254), (2200, 4750, 8150, 2, 3, 29436)]), ([(10000, 52500), (-6500, 3977038), (6125, 4280958), (-2875, 3091900), (-6625, 2004198), (1875, 7859), (1900, 6385)], [], [96120, 96120, 96120, 86704], -1, [])), (2, 54, (0, 311, (1, 81, (4, 190, ([(10000, 52500), (5625, 2347909), (-6375, 5030312), (5650, 1529417), (-2450, 1140792), (1450, 2120), (1500, 4240), (1550, 2120), (1600, 675), (1650, 1080), (1750, 405), (2300, 72348), (4900, 289392), (8150, 217044)], [(3000, 1673)], [146503, 146687, 146921, 141516], -1, [(1450, 1500, 1550, 4, 1, 530), (1600, 1650, 1750, 5, 0, 135), (2300, 4900, 8150, 2, 3, 36174)]), ([(10000, 52500), (-6500, 1857198), (-6375, 3647270), (1900, 19230), (5675, 3844333), (2300, 62164), (4900, 248656), (8150, 186492)], [(750, 4862), (1125, 3968)], [140592, 141123, 139439, 137113], -1, [(2300, 4900, 8150, 2, 3, 31082)])), (4, 190, (5, 190, ([(10000, 52500), (6125, 5836635), (1900, 261752), (1925, 13518)], [(1250, 30188), (1375, 79905)], [83181, 91605, 84230, 60833], -1, []), ([(10000, 52500), (2250, 15334), (2000, 1905), (-6500, 938387), (-6375, 3382601), (1875, 8076), (1900, 20891), (1950, 289), (2050, 1952), (2100, 360), (-2700, 2331126), (5700, 4618702)], [(1750, 11631)], [134292, 133388, 134078, 131094], -1, [])), (5, 190, (1, 98, (2, 27, (0, 300, (2, 13, ([(10000, 52500), (2000, 1126), (-6125, 4038942), (1975, 376), (5650, 4310621), (-2575, 4571012), (-6150, 69414), (2675, 60166), (5350, 240664), (8150, 180498)], [(1125, 3317)], [140495, 140709, 141846, 135352], -1, [(2675, 5350, 8150, 2, 3, 30083)]), (1, 89, ([(10000, 52500), (-6250, 1139014), (1925, 3309), (5650, 4028524), (-6225, 4064943), (-2550, 1379777), (2300, 60730), (4900, 242920), (8150, 182190)], [(1000, 4798)], [143790, 144062, 143505, 140331], -1, [(2300, 4900, 8150, 2, 3, 30365)]), (4, 211, ([(10000, 52500), (5875, 5726172), (2125, 205526), (-2525, 5069281)], [(1000, 20778), (1125, 17956)], [101895, 104175, 100815, 92544], -1, []), ([(10000, 52500), (-6250, 5974980), (5675, 1701370), (5700, 2145323), (2300, 62974), (4900, 251896), (8150, 188922)], [(1000, 13810)], [141800, 142484, 140724, 138612], -1, [(2300, 4900, 8150, 2, 3, 31487)])))), ([(10000, 52500), (2000, 12625), (5875, 3833074), (-6375, 5864080), (1975, 14411), (-2650, 683552), (2675, 64240), (5350, 256960), (8150, 192720)], [(1000, 3083), (1125, 13531)], [122818, 123859, 122537, 116547], -1, [(2675, 5350, 8150, 2, 3, 32120)])), (2, 41, (0, 300, (1, 89, (4, 211, ([(10000, 52500), (6000, 4843305), (-2500, 4102325), (5875, 929914), (2100, 246036)], [(1000, 33562)], [88240, 90059, 86249, 78502], -1, []), ([(10000, 52500), (-6250, 5861836), (5650, 1283564), (5675, 2518898), (2300, 70840), (4900, 283360), (8150, 212520)], [(1000, 4565), (1125, 3390)], [143684, 144087, 142329, 140658], -1, [(2300, 4900, 8150, 2, 3, 35420)])), (4, 211, ([(10000, 52500), (5875, 5726172), (2100, 116750), (2125, 114234), (-2525, 3392343)], [(1125, 43458), (1250, 9293)], [102102, 105337, 100055, 93169], -1, []), ([(10000, 52500), (-6250, 5892133), (5675, 3504960), (5700, 344009), (2300, 65114), (4900, 260456), (8150, 195342)], [(1125, 10188)], [141995, 142538, 140759, 139001], -1, [(2300, 4900, 8150, 2, 3, 32557)]))), ([(10000, 52500), (2000, 3492), (5875, 3857200), (-6375, 5808001), (1975, 22089), (-2675, 963537), (2675, 62850), (5350, 251400), (8150, 188550)], [(1125, 9521), (1250, 751)], [122336, 122986, 122049, 116189], -1, [(2675, 5350, 8150, 2, 3, 31425)])), (0, 300, (1, 89, ([(10000, 52500), (1925, 25030), (5675, 4049989), (-6200, 168629), (-6225, 5211204), (2300, 54756), (4900, 219024), (8150, 164268)], [(1000, 3956)], [141580, 142148, 140350, 138670], -1, [(2300, 4900, 8150, 2, 3, 27378)]), (4, 211, ([(10000, 52500), (5875, 5726172), (2100, 261999), (-2525, 1385146)], [(1125, 47642), (1250, 22006)], [102219, 106540, 99018, 93924], -1, []), ([(10000, 52500), (-6250, 5539279), (2125, 15169), (5675, 3983221), (-6225, 58147), (2300, 56144), (4900, 224576), (8150, 168432)], [(1125, 4599)], [140868, 141537, 139138, 138295], -1, [(2300, 4900, 8150, 2, 3, 28072)]))), ([(10000, 52500), (2000, 9414), (5875, 3920777), (-6375, 5686898), (1975, 13925), (-2680, 1392341), (2675, 58422), (5350, 233688), (8150, 175266)], [(1125, 7224), (1250, 197)], [121834, 122307, 121609, 115490], -1, [(2675, 5350, 8150, 2, 3, 29211)])))), (2, 27, (0, 300, (4, 211, ([(10000, 52500), (5875, 5731780), (2125, 180167), (-2575, 5842020)], [(1125, 7397), (1250, 32962)], [102179, 104990, 102260, 91344], -1, []), ([(10000, 52500), (5675, 3338189), (-6175, 2778760), (-6200, 3383149), (2300, 5858), (5350, 46864), (6800, 443688), (2400, 57526), (5500, 460208)], [(1250, 10315), (1375, 8031)], [141023, 142271, 140439, 136934], -1, [(2300, 5350, 6800, 1, 3, 5858), (2400, 5500, 6800, 1, 3, 57526)])), ([(10000, 52500), (5875, 3787874), (-6375, 5942045), (1925, 6750), (1950, 7812), (-2700, 1291870), (2500, 34594), (5700, 276752), (7100, 242158)], [(1250, 17710), (1375, 2521)], [119889, 121341, 119905, 112726], -1, [(2500, 5700, 7100, 1, 3, 34594)])), (2, 41, (0, 300, (4, 211, ([(10000, 52500), (5875, 5729052), (2125, 233250), (-2550, 2670969)], [(1250, 46991), (1375, 28110)], [102970, 108083, 100809, 92993], -1, []), ([(10000, 52500), (2125, 27331), (5675, 3755992), (-6175, 2596094), (-6200, 2868681), (2400, 46280), (5500, 370240), (6800, 323960)], [(1250, 9795), (1375, 19760)], [139818, 141980, 138423, 135748], -1, [(2400, 5500, 6800, 1, 3, 46280)])), ([(10000, 52500), (5875, 3783443), (-6375, 5999356), (1975, 22122), (-2725, 694107), (2500, 34034), (5700, 272272), (7100, 238238)], [(1375, 25388)], [120333, 122231, 119992, 113211], -1, [(2500, 5700, 7100, 1, 3, 34034)])), (0, 300, (4, 211, ([(10000, 52500), (5875, 5729052), (2100, 196596), (2125, 74206)], [(1250, 44093), (1375, 61509)], [104057, 111474, 100694, 94035], -1, []), ([(10000, 52500), (2125, 41720), (5675, 4010883), (-6175, 635860), (-6200, 4424021), (2400, 35553), (5500, 284424), (6800, 248871)], [(1250, 14623), (1375, 23383)], [138428, 141083, 136474, 134533], -1, [(2400, 5500, 6800, 1, 3, 35553)])), ([(10000, 52500), (2000, 23649), (5875, 3643184), (-6375, 5982235), (2025, 2402), (-2725, 518599), (2500, 21781), (5700, 342840), (7100, 152467), (2675, 21074), (6800, 147518)], [(1375, 25276)], [120988, 122885, 120571, 113887], -1, [(2500, 5700, 7100, 1, 3, 21781), (2675, 5700, 6800, 1, 3, 21074)]))))), ([(10000, 52500), (2500, 20729), (2250, 40033), (-6500, 3571187), (1875, 72329), (5650, 4737189)], [], [134202, 128683, 131174, 135704], -1, [])))), ([(10000, 52500), (2250, 110), (-6500, 3304413), (6125, 4293681), (-2875, 3234792), (-6625, 2605834), (2125, 12433)], [(1375, 2881)], [95164, 95391, 95229, 85589], -1, [])), (0, 311, (1, 81, (4, 190, (5, 190, ([(10000, 52500), (6250, 5884880), (-2250, 3465943), (1875, 4864), (1900, 288106)], [(750, 12125)], [63069, 64064, 63082, 44674], -1, []), ([(10000, 52500), (2250, 17441), (-6500, 4826656), (1875, 59410), (5675, 565681), (5700, 3875876)], [], [134808, 132918, 134808, 133132], -1, [])), ([(10000, 52500), (-6500, 1724206), (-6375, 3570826), (1925, 35681), (5700, 4067885), (2300, 41474), (4900, 165896), (8150, 124422)], [(1000, 198)], [136912, 137844, 135394, 133529], -1, [(2300, 4900, 8150, 2, 3, 20737)])), (4, 190, (5, 190, ([(10000, 52500), (6000, 2901247), (6125, 2912105), (1925, 277347)], [(1250, 52128), (1375, 29988)], [87204, 93966, 87025, 68712], -1, []), ([(10000, 52500), (2250, 17944), (-6500, 4867963), (1875, 57213), (5675, 3332860), (5700, 1081407)], [(2000, 358)], [138363, 136901, 138054, 136513], -1, [])), (5, 190, (2, 81, (0, 300, (4, 216, ([(10000, 52500), (5750, 1649230), (5875, 4067190), (2125, 277265)], [(1125, 31115), (1250, 48452)], [105008, 110530, 101154, 98600], -1, []), ([(10000, 52500), (5650, 3915424), (-6200, 4102842), (-6225, 912907), (2150, 10896), (2200, 21792), (2250, 10896), (2400, 41521), (5500, 332168), (6800, 290647)], [(1250, 21611), (1375, 5153)], [139266, 141338, 136874, 136376], -1, [(2150, 2200, 2250, 4, 2, 2724), (2400, 5500, 6800, 1, 3, 41521)])), ([(10000, 52500), (2000, 32052), (5875, 3657450), (-6375, 6053024), (2675, 12752), (5700, 330280), (6800, 89264), (2500, 28533), (7100, 199731)], [(1250, 3553), (1375, 19016)], [120361, 122404, 119629, 113531], -1, [(2675, 5700, 6800, 1, 3, 12752), (2500, 5700, 7100, 1, 3, 28533)])), ([(10000, 52500), (-6500, 2603540), (-6375, 2214847), (2025, 49431), (2050, 10413), (5700, 4216011), (2400, 17889), (5500, 143112), (6800, 125223)], [], [132959, 135775, 131589, 129784], -1, [(2400, 5500, 6800, 1, 3, 17889)])), ([(10000, 52500), (2500, 20229), (2250, 40144), (-6500, 3596268), (1875, 61985), (5650, 3093226), (5675, 1643907)], [(1750, 9576)], [134339, 132265, 132025, 134301], -1, [])))), ([(10000, 52500), (-6500, 3185454), (6125, 4280180), (-2875, 3036157), (-6625, 2769377), (2050, 7826), (2100, 6799)], [(1000, 2594), (1250, 636)], [95402, 95676, 95455, 85853], -1, []))))), (0, 290, (1, 162, (2, 68, (0, 269, ([(10000, 52500), (5250, 5346603), (-5625, 844415), (1900, 31545), (-2450, 4264214), (1375, 320), (1500, 640), (1650, 320)], [(1250, 1248), (1375, 27406), (1500, 23441)], [184212, 188450, 183305, 181992], -1, [(1375, 1500, 1650, 4, 1, 80)]), (1, 135, (4, 190, (5, 190, ([(10000, 52500), (5500, 5594424), (-2250, 3753696), (1900, 51516), (1925, 72579)], [(1250, 3693), (1375, 62135)], [151282, 156404, 150857, 143564], -1, []), ([(10000, 52500), (2250, 18196), (1875, 53615), (5575, 1536602), (5600, 3242445), (-6075, 4095164)], [(1750, 35245)], [149699, 150638, 148414, 147184], -1, [])), (2, 34, (0, 279, (1, 121, (4, 211, (5, 155, (2, 17, ([(10000, 52500), (5500, 3409812), (5375, 1975233), (2100, 60325), (-5850, 1015304), (-2450, 5638465)], [(1250, 1542), (1375, 35767)], [156927, 159836, 156504, 152835], -1, []), ([(10000, 52500), (5500, 1291493), (5375, 4191473), (2100, 88382), (-2450, 5141142), (2200, 3856), (5100, 30848), (6500, 26992)], [(1250, 26031), (1375, 31757)], [161315, 165564, 160324, 157313], -1, [(2200, 5100, 6500, 1, 3, 3856)])), (1, 114, ([(10000, 52500), (5500, 1134840), (5375, 4371760), (2050, 37621), (2100, 49920), (-5850, 164460), (-2450, 6290006), (1500, 420), (2150, 60), (1950, 566), (2025, 4528)], [(1500, 1181)], [158201, 156644, 157613, 158792], -1, [(1500, 2100, 2150, 7, 1, 60), (1950, 2025, 2100, 1, 1, 566)]), ([(10000, 52500), (5500, 5168643), (2050, 24230), (2100, 13923), (-5850, 2330725), (-2475, 4635104)], [(1500, 32261)], [154577, 157078, 154105, 150577], -1, []))), ([(10000, 52500), (5500, 4740142), (-5850, 4552996), (-2450, 2331673), (2200, 1819), (5100, 14552), (6500, 12733)], [(1250, 11059), (1375, 15574)], [160172, 162114, 158591, 158488], -1, [(2200, 5100, 6500, 1, 3, 1819)])), ([(10000, 52500), (5375, 5330465), (2050, 26731), (-2575, 5437257), (-5850, 1129747)], [(1375, 14737), (1500, 32063)], [167816, 171679, 167041, 164045], -1, [])), (1, 121, (4, 211, (5, 155, ([(10000, 52500), (5500, 5553766), (2125, 99693), (-6025, 129583), (-2450, 5831554)], [(1250, 4116), (1375, 44650)], [149871, 153640, 149319, 144322], -1, []), (2, 17, (0, 284, (1, 114, ([(10000, 52500), (5500, 5282645), (2100, 63529), (-5950, 1550899), (-2450, 4558235), (1500, 3738), (2150, 534), (1950, 2763), (2025, 22104)], [(1500, 7548)], [149607, 147738, 149215, 149393], -1, [(1500, 2100, 2150, 7, 1, 534), (1950, 2025, 2100, 1, 1, 2763)]), ([(10000, 52500), (-2500, 4626244), (2050, 7172), (2100, 31493), (5550, 5094805), (-5950, 2675277)], [(1500, 26054)], [149551, 151563, 149293, 145346], -1, [])), (1, 114, ([(10000, 52500), (2050, 30022), (2100, 48098), (5550, 4943122), (-5950, 418698), (-5975, 1748178), (-2450, 4416837), (2300, 15461), (5350, 123688), (6800, 108227)], [(1500, 5809)], [144586, 143586, 144396, 142767], -1, [(2300, 5350, 6800, 1, 3, 15461)]), ([(10000, 52500), (-2500, 4224954), (2050, 4037), (2100, 34515), (5600, 4982448), (-6075, 3150039)], [(1500, 25421)], [144849, 146814, 144604, 140213], -1, []))), (1, 114, ([(10000, 52500), (2050, 44010), (2100, 48216), (5525, 5273172), (-6050, 1551679), (-2450, 4975467), (2250, 284), (5350, 2272), (6800, 1988)], [(1500, 2852)], [146121, 144721, 145403, 145490], -1, [(2250, 5350, 6800, 1, 3, 284)]), ([(10000, 52500), (-2500, 3996712), (2050, 9587), (2100, 39637), (5575, 5044015), (-6075, 2801538)], [(1500, 32185)], [146651, 148985, 146097, 142355], -1, [])))), (5, 155, (2, 17, (0, 284, (1, 114, ([(10000, 52500), (2125, 3420), (5550, 4237564), (-5950, 4516510), (-2450, 2440434), (2300, 33008), (5350, 264064), (6800, 231056)], [(1250, 9817), (1375, 11817)], [152062, 153683, 152063, 148333], -1, [(2300, 5350, 6800, 1, 3, 33008)]), ([(10000, 52500), (-2500, 4026472), (2125, 24603), (5550, 4987984), (-5950, 3235539), (2100, 352), (2150, 704), (2200, 352), (2300, 343), (5350, 2744), (6800, 2401)], [(1250, 5946), (1375, 22924)], [150597, 152809, 149843, 146800], -1, [(2100, 2150, 2200, 4, 2, 88), (2300, 5350, 6800, 1, 3, 343)])), (1, 114, (4, 216, ([(10000, 52500), (5550, 3424885), (-5950, 4755692), (-2450, 1562220), (2100, 380), (2150, 760), (2200, 380), (2300, 82185), (5350, 657480), (6800, 575295)], [(1250, 2480), (1375, 12916)], [150225, 151421, 151824, 144848], -1, [(2100, 2150, 2200, 4, 2, 95), (2300, 5350, 6800, 1, 3, 82185)]), ([(10000, 52500), (5625, 1994946), (5600, 1813995), (-6075, 5569750), (-2450, 554171), (2300, 44855), (5350, 358840), (6800, 313985)], [(1250, 3742), (1375, 18185)], [146757, 148459, 145973, 143126], -1, [(2300, 5350, 6800, 1, 3, 44855)])), ([(10000, 52500), (5625, 1161755), (2125, 5345), (5650, 3629265), (-6075, 3936963), (-2525, 3536080), (2100, 4420), (2150, 8840), (2200, 4420), (2300, 3599), (5350, 28792), (6800, 25193)], [(1375, 22744), (1500, 4758)], [141323, 143507, 140780, 136426], -1, [(2100, 2150, 2200, 4, 2, 1105), (2300, 5350, 6800, 1, 3, 3599)]))), (1, 114, (4, 216, ([(10000, 52500), (2125, 16833), (5550, 4338404), (-6075, 3875390), (-2450, 1484883), (2100, 5692), (2150, 11384), (2200, 5692), (2300, 30980), (5350, 247840), (6800, 216860)], [(1250, 12865), (1375, 30268)], [150432, 153507, 149328, 146432], -1, [(2100, 2150, 2200, 4, 2, 1423), (2300, 5350, 6800, 1, 3, 30980)]), ([(10000, 52500), (5625, 75320), (5600, 3784424), (-6075, 5405191), (2300, 39175), (5350, 313400), (6800, 303814), (2100, 695), (2150, 5560), (2200, 4865), (2400, 4227), (5500, 33816)], [(1375, 28515), (1500, 8560)], [147961, 150590, 146627, 144257], -1, [(2300, 5350, 6800, 1, 3, 39175), (2100, 2150, 2200, 1, 1, 695), (2400, 5500, 6800, 1, 3, 4227)])), ([(10000, 52500), (5625, 3358009), (2125, 14832), (5600, 1291266), (-6075, 3996349), (-2525, 2459066), (2100, 3764), (2150, 7528), (2200, 3764), (2300, 5259), (5350, 42072), (6800, 78953), (2400, 6020), (5500, 48160)], [(1250, 4799), (1375, 37405)], [144388, 147578, 143367, 139587], -1, [(2100, 2150, 2200, 4, 2, 941), (2300, 5350, 6800, 1, 3, 5259), (2400, 5500, 6800, 1, 3, 6020)]))), (2, 17, (0, 284, (1, 114, ([(10000, 52500), (2125, 65364), (5525, 4940735), (-5950, 3446095), (1500, 15582), (2200, 17808), (2250, 2226)], [(1500, 29903)], [149898, 146770, 147719, 152700], -1, [(1500, 2200, 2250, 7, 1, 2226)]), ([(10000, 52500), (-2500, 4320324), (2125, 20290), (5550, 5003023), (-5950, 3183658), (2100, 828), (2150, 1656), (2200, 828)], [(1500, 25738)], [150443, 152496, 149892, 146569], -1, [(2100, 2150, 2200, 4, 2, 207)])), (1, 114, ([(10000, 52500), (5625, 2842792), (2125, 45373), (5600, 1529831), (-6075, 4439472), (1500, 13349), (2200, 14122), (2250, 1745), (2400, 22976), (5500, 183808), (6800, 160832), (2150, 1296)], [(1500, 19345)], [141336, 138559, 140398, 141548], -1, [(1500, 2200, 2250, 7, 1, 1745), (2400, 5500, 6800, 1, 3, 22976), (1500, 2150, 2200, 7, 1, 162)]), ([(10000, 52500), (5625, 317902), (2125, 1884), (5650, 4544419), (-6075, 3867991), (-2525, 3832898), (2100, 5476), (2150, 10952), (2200, 5476)], [(1500, 23853)], [140582, 142489, 140075, 135837], -1, [(2100, 2150, 2200, 4, 2, 1369)]))), (1, 114, ([(10000, 52500), (2125, 71748), (5600, 4282666), (-6075, 4520859), (2300, 3333), (5350, 26664), (6800, 191345), (2400, 24002), (5500, 192016)], [(1500, 26456)], [142439, 141751, 139304, 143257], -1, [(2300, 5350, 6800, 1, 3, 3333), (2400, 5500, 6800, 1, 3, 24002)]), ([(10000, 52500), (5625, 3957954), (2125, 7163), (5650, 911542), (-6075, 3794205), (-2525, 3419750), (2100, 5644), (2150, 11288), (2200, 5644)], [(1500, 30133)], [142506, 144760, 141637, 138174], -1, [(2100, 2150, 2200, 4, 2, 1411)]))))), (4, 211, (5, 155, ([(10000, 52500), (5500, 4127490), (2125, 119550), (5525, 1456872)], [(1500, 229707)], [162456, 182784, 158063, 144966], -1, []), (2, 17, ([(10000, 52500), (2050, 7772), (2100, 23561), (5575, 5039940), (-2600, 4476181), (-6075, 2820506)], [(1500, 31284)], [147017, 149597, 146656, 142004], -1, []), ([(10000, 52500), (2050, 12296), (2100, 29345), (5550, 329195), (5575, 4724366), (-2600, 3935430), (-6075, 2751498)], [(1500, 39702)], [147159, 150268, 146462, 142223], -1, []))), (5, 155, ([(10000, 52500), (5625, 2667399), (5650, 2189945), (-2600, 2277207), (-6075, 3871736), (2150, 11548), (2200, 7124), (2250, 900), (2100, 5324)], [(1500, 70585)], [145451, 151669, 143852, 137865], -1, [(2150, 2200, 2250, 4, 2, 225), (2100, 2150, 2200, 4, 2, 1331)]), ([(10000, 52500), (5625, 2406753), (5600, 2542115), (-2600, 4037606), (-6075, 3369151), (2100, 6404), (2150, 12808), (2200, 6404)], [(1500, 30266)], [143385, 145811, 142664, 138533], -1, [(2100, 2150, 2200, 4, 2, 1601)]))))), (0, 279, (1, 121, (4, 211, ([(10000, 52500), (5500, 2067722), (5375, 2921067), (2050, 82916), (2100, 38230), (-5850, 1089764), (2300, 23060), (5100, 184480), (6200, 161420)], [(1375, 65681), (1500, 28833)], [163306, 170442, 160371, 159710], -1, [(2300, 5100, 6200, 1, 3, 23060)]), ([(10000, 52500), (5500, 2157205), (5375, 2881557), (2125, 78412), (-5850, 2868669)], [(1250, 29590), (1375, 39725)], [164523, 169366, 160217, 164192], -1, [])), ([(10000, 52500), (5375, 5230882), (2025, 17968), (2050, 27296), (-2575, 2824314), (-5850, 1678837)], [(1500, 39012), (1625, 36108)], [170659, 177048, 168684, 166834], -1, [])), (1, 121, (4, 211, ([(10000, 52500), (2050, 68400), (2100, 36227), (5525, 4377216), (5550, 471059), (-6050, 2356918), (2250, 11287), (5350, 140432), (6800, 79009), (2400, 6267), (6500, 43869)], [(1375, 55778), (1500, 25316)], [151888, 158042, 149442, 147319], -1, [(2250, 5350, 6800, 1, 3, 11287), (2400, 5350, 6500, 1, 3, 6267)]), ([(10000, 52500), (5625, 3694329), (2125, 26719), (5650, 778140), (-6075, 4481633), (2400, 16501), (5500, 132008), (6800, 115507), (2100, 6964), (2150, 13928), (2200, 6964)], [(1375, 40765), (1500, 14582)], [144124, 148295, 141530, 140451], -1, [(2400, 5500, 6800, 1, 3, 16501), (2100, 2150, 2200, 4, 2, 1741)])), ([(10000, 52500), (5625, 2813322), (2050, 18552), (2100, 16071), (5650, 2059972), (-2600, 2380178), (-6075, 3796213)], [(1500, 25943), (1625, 25316)], [143220, 147640, 141978, 137524], -1, []))))), ([(10000, 52500), (1875, 2169), (2125, 15681), (5525, 3311920), (5550, 1821169), (-2725, 4734416), (-6075, 2297982)], [(1625, 6984), (1750, 40241)], [151044, 155611, 149996, 144973], -1, []))), (0, 269, ([(10000, 52500), (5250, 4762735), (5375, 491227), (-5625, 1493652), (1875, 35375), (1900, 27567)], [(1375, 30353), (1500, 68716)], [185535, 193870, 183365, 182959], -1, []), (1, 135, (4, 190, (1, 114, ([(10000, 52500), (1875, 56416), (1900, 9100), (5525, 1990801), (5550, 2575151), (-6075, 3502484), (2150, 20223), (5100, 161784), (6500, 141561)], [(1250, 15272), (1750, 22184)], [154925, 159069, 154302, 150773], -1, [(2150, 5100, 6500, 1, 3, 20223)]), ([(10000, 52500), (1875, 10644), (1900, 60226), (5575, 4320409), (5600, 552462), (-6075, 3636088)], [(1750, 24538), (2000, 16657)], [150995, 156624, 149797, 146640], -1, [])), (2, 101, (0, 279, ([(10000, 52500), (2000, 47910), (5375, 5155081), (2025, 35118), (-5850, 2130617)], [(1375, 46363), (1500, 3555)], [169406, 175364, 166401, 168705], -1, []), (1, 121, (1, 114, (4, 216, ([(10000, 52500), (5500, 5539466), (2100, 156823), (2125, 34466), (-6075, 195616)], [(1250, 53320), (1375, 12637)], [147456, 153765, 143521, 146701], -1, []), ([(10000, 52500), (2250, 124552), (5600, 5053820), (-6075, 2843121)], [(1250, 55840), (1375, 767)], [139587, 144185, 134593, 139947], -1, [])), (4, 216, ([(10000, 52500), (2100, 128816), (2125, 17969), (5525, 1313658), (5550, 3998565), (-6075, 1431567)], [(1375, 52290), (1500, 11141)], [146689, 153595, 143259, 143599], -1, []), ([(10000, 52500), (2250, 117017), (5600, 5042386), (-6075, 2900617)], [(1375, 39159), (1500, 1501)], [140864, 146175, 136060, 140104], -1, []))), ([(10000, 52500), (5625, 4850449), (2050, 15707), (2100, 46528), (-6075, 3898478)], [(1500, 32468), (1625, 45121)], [145608, 152909, 143101, 140099], -1, []))), ([(10000, 52500), (2250, 2062), (5375, 5403875), (2125, 131998), (-6075, 637883)], [], [164085, 174424, 162361, 165759], -1, []))), ([(10000, 52500), (2250, 17414), (1875, 4482), (2125, 38312), (5525, 4994063), (-6075, 2983543)], [(1750, 127256)], [157924, 170094, 154152, 150559], -1, [])))), ([(10000, 52500), (2500, 8169), (2250, 36913), (5375, 5201784), (-6075, 1628105)], [(1375, 172760), (2000, 52289)], [180761, 201970, 171036, 168344], -1, [])), (1, 162, (2, 68, (0, 311, (1, 135, (4, 190, (5, 190, ([(10000, 52500), (6000, 1131483), (6125, 4696260), (1925, 271722)], [(1375, 104774), (1500, 8750)], [85603, 94613, 85778, 63867], -1, []), ([(10000, 52500), (2250, 19220), (-6500, 4876718), (1875, 45991), (5700, 3828908), (5725, 605086)], [(1750, 22681), (2000, 7789)], [136064, 136916, 134961, 132145], -1, [])), (2, 34, (0, 300, (1, 121, (4, 211, (1, 114, ([(10000, 52500), (2050, 17276), (2100, 18309), (5650, 3450627), (-6075, 2987896), (-6100, 1750523), (-2450, 338828), (2250, 27727), (5350, 221816), (6800, 549031), (2400, 50706), (5500, 405648)], [(1375, 15857), (1500, 12687)], [140937, 143289, 141459, 134629], -1, [(2250, 5350, 6800, 1, 3, 27727), (2400, 5500, 6800, 1, 3, 50706)]), ([(10000, 52500), (2050, 4124), (2100, 38966), (5675, 4702129), (-6175, 2615683), (-6200, 1198267), (-2525, 2882555), (2300, 8471), (5350, 67768), (6800, 59297)], [(1250, 15846), (1375, 19469)], [137918, 140548, 137418, 132166], -1, [(2300, 5350, 6800, 1, 3, 8471)])), (5, 155, (2, 17, (0, 295, (1, 114, (4, 216, ([(10000, 52500), (5725, 283265), (2100, 9428), (2150, 75424), (2200, 65996), (2300, 341830), (5350, 2734640), (6800, 2392810)], [(1500, 36629)], [123856, 126673, 134321, 102939], -1, [(2100, 2150, 2200, 1, 1, 9428), (2300, 5350, 6800, 1, 3, 341830)]), ([(10000, 52500), (-6125, 3503791), (5675, 3791370), (-6150, 1955174), (-2450, 1481265), (2300, 23707), (5350, 367368), (6800, 165949), (2500, 22214), (6500, 155498)], [(1250, 14540), (1375, 5322)], [142004, 143389, 141899, 137503], -1, [(2300, 5350, 6800, 1, 3, 23707), (2500, 5350, 6500, 1, 3, 22214)])), ([(10000, 52500), (2125, 5577), (5675, 3459093), (-6150, 4281844), (5700, 1215560), (-2525, 3245560), (2300, 5306), (5350, 42448), (6800, 37142), (2100, 3796), (2150, 7592), (2200, 3796)], [(1375, 16768), (1500, 10519)], [137929, 140136, 137466, 132577], -1, [(2300, 5350, 6800, 1, 3, 5306), (2100, 2150, 2200, 4, 2, 949)])), ([(10000, 52500), (5750, 4397040), (2125, 2376), (-2700, 2844706), (-6175, 2129983), (-6200, 2437669), (2500, 19292), (5500, 154336), (6800, 135044), (2025, 1846), (2150, 7384), (2200, 5538)], [(1375, 1822), (1500, 27808)], [131506, 134032, 131316, 124894], -1, [(2500, 5500, 6800, 1, 3, 19292), (2025, 2150, 2200, 2, 2, 923)])), (1, 114, ([(10000, 52500), (2125, 30522), (5675, 287654), (-2675, 1445533), (-6175, 4747967), (5700, 3967872), (2400, 20109), (5500, 160872), (6800, 140763), (2500, 4920), (5350, 39360), (6500, 34440)], [(1250, 26755), (1375, 10296)], [137158, 139757, 136104, 132218], -1, [(2400, 5500, 6800, 1, 3, 20109), (2500, 5350, 6500, 1, 3, 4920)]), ([(10000, 52500), (2125, 10082), (5675, 3438451), (-6225, 4558167), (5700, 964227), (-2525, 2037301), (2100, 4112), (2150, 8224), (2200, 4112), (2400, 16445), (5500, 131560), (6800, 115115)], [(1375, 29219), (1500, 11664)], [138618, 141840, 137824, 132953], -1, [(2100, 2150, 2200, 4, 2, 1028), (2400, 5500, 6800, 1, 3, 16445)]))), (2, 17, (1, 114, ([(10000, 52500), (2125, 41550), (5675, 4154657), (-6200, 1806568), (-6225, 2982454), (1500, 12187), (2150, 840), (2200, 13193), (2400, 12775), (5500, 102200), (6800, 89425), (2500, 16046), (5350, 128368), (6500, 112322), (2250, 1636)], [(1500, 17813)], [136690, 134166, 135955, 135949], -1, [(1500, 2150, 2200, 7, 1, 105), (2400, 5500, 6800, 1, 3, 12775), (2500, 5350, 6500, 1, 3, 16046), (1500, 2200, 2250, 7, 1, 1636)]), ([(10000, 52500), (-6250, 3410157), (-6225, 851151), (5700, 4718527), (-2550, 3541983), (2100, 5596), (2150, 11192), (2200, 5596), (2300, 320), (5350, 2560), (6800, 2240)], [(1500, 22909)], [135169, 137007, 134696, 129908], -1, [(2100, 2150, 2200, 4, 2, 1399), (2300, 5350, 6800, 1, 3, 320)])), (1, 114, ([(10000, 52500), (2125, 64770), (5675, 4115304), (-6200, 615493), (-6225, 4378022), (2400, 25524), (5500, 204192), (6800, 178668), (2500, 2986), (5350, 23888), (6500, 20902)], [(1500, 23377)], [135855, 135227, 133113, 135503], -1, [(2400, 5500, 6800, 1, 3, 25524), (2500, 5350, 6500, 1, 3, 2986)]), ([(10000, 52500), (-6250, 2170786), (-6225, 2252772), (5700, 4625352), (-2525, 2829792), (2100, 6816), (2150, 13632), (2200, 6816), (2400, 4224), (5500, 33792), (6800, 29568)], [(1500, 30671)], [135803, 138168, 135044, 130566], -1, [(2100, 2150, 2200, 4, 2, 1704), (2400, 5500, 6800, 1, 3, 4224)]))))), (4, 211, ([(10000, 52500), (-6250, 14923), (-2625, 3374762), (2050, 8364), (2100, 28378), (5675, 4854586), (-6225, 3629300)], [(1375, 34922), (1500, 1689)], [137378, 140235, 136709, 131414], -1, []), ([(10000, 52500), (-6250, 772149), (-2625, 3388277), (-6225, 3249501), (5700, 4784573), (2150, 11692), (2200, 8708), (2250, 1908), (2100, 4892)], [(1375, 29888), (1500, 1980)], [134639, 137128, 133799, 128963], -1, [(2150, 2200, 2250, 4, 2, 477), (2100, 2150, 2200, 4, 2, 1223)]))), ([(10000, 52500), (-2750, 2383880), (5875, 4300733), (-6375, 5201035), (2050, 9910), (2100, 5976), (2500, 12863), (5500, 102904), (6800, 90041), (1650, 127), (2025, 1016), (2150, 889)], [(1375, 8221), (1500, 21925)], [119711, 122207, 119552, 111865], -1, [(2500, 5500, 6800, 1, 3, 12863), (1650, 2025, 2150, 1, 2, 127)])), (0, 300, (1, 121, (4, 211, ([(10000, 52500), (-6125, 813573), (2050, 30692), (2100, 56663), (5675, 4501809), (-6100, 2881749), (2400, 24770), (5500, 198160), (6800, 173390)], [(1375, 38948), (1500, 22487)], [138125, 143013, 136367, 132216], -1, [(2400, 5500, 6800, 1, 3, 24770)]), ([(10000, 52500), (-6200, 1059950), (-6225, 3811775), (5700, 4339438), (2400, 16794), (5500, 134352), (6800, 117558), (2100, 13028), (2150, 26056), (2200, 13028)], [(1375, 32879), (1500, 18765)], [136986, 140909, 134615, 132538], -1, [(2400, 5500, 6800, 1, 3, 16794), (2100, 2150, 2200, 4, 2, 3257)])), ([(10000, 52500), (-6250, 4378116), (-2625, 2065139), (2050, 17217), (2100, 14860), (5700, 2925438), (5725, 1775593)], [(1500, 24123), (1625, 23572)], [135689, 139802, 134534, 129405], -1, [])), (1, 114, ([(10000, 52500), (5875, 3879176), (-6375, 5960563), (2025, 22259), (2050, 11453), (2500, 28670), (5700, 229360), (7100, 200690)], [(1250, 96), (1375, 16023), (1500, 21826)], [120748, 123761, 119877, 113483], -1, [(2500, 5700, 7100, 1, 3, 28670)]), ([(10000, 52500), (5875, 4094768), (-6375, 5746148), (2050, 16992), (2100, 16896), (-2575, 390447), (2500, 18102), (5700, 144816), (7100, 126714)], [(1500, 29219), (1625, 16649)], [121113, 124989, 120185, 113359], -1, [(2500, 5700, 7100, 1, 3, 18102)]))))), ([(10000, 52500), (2250, 7313), (-6500, 3787807), (-2750, 3654538), (1875, 1674), (2125, 10188), (5700, 4716893)], [(1625, 6292), (1750, 34522)], [133334, 137281, 132440, 125926], -1, [])), ([(10000, 52500), (2250, 255), (-6500, 2500737), (6125, 4207478), (-2875, 2147222), (-6625, 3691753), (2125, 18403)], [(1500, 13820), (1625, 5856)], [97158, 98868, 96916, 87188], -1, [])), (0, 311, (1, 135, (4, 190, (1, 114, ([(10000, 52500), (-6250, 1195948), (-6375, 3339384), (1875, 8245), (1900, 50742), (5675, 4128033), (2500, 6425), (5350, 51400), (6500, 44975), (2400, 23106), (5500, 184848), (6800, 161742)], [(1000, 10746), (1750, 7565), (2000, 2082), (2500, 11263)], [139999, 143693, 139668, 134288], -1, [(2500, 5350, 6500, 1, 3, 6425), (2400, 5500, 6800, 1, 3, 23106)]), ([(10000, 52500), (-6500, 1544180), (-6375, 3131407), (1900, 23658), (1925, 40322), (5725, 4535124), (2400, 457), (5500, 3656), (6800, 3199)], [(1750, 6758), (2000, 21314)], [134881, 139375, 133936, 129269], -1, [(2400, 5500, 6800, 1, 3, 457)])), (2, 101, (0, 300, (1, 121, (4, 211, ([(10000, 52500), (-6250, 2413604), (5625, 3723870), (2050, 44387), (2100, 92405), (5650, 1373439)], [(1250, 40781), (1375, 22904)], [138330, 143521, 135539, 134845], -1, []), ([(10000, 52500), (2250, 21732), (-6250, 4553402), (2125, 52051), (5725, 4671701)], [(1375, 25151)], [131841, 135734, 128781, 128728], -1, [])), ([(10000, 52500), (-6250, 4657141), (2050, 12716), (2100, 41636), (5725, 4647199)], [(1375, 1869), (1500, 28429), (1625, 39458)], [135532, 141912, 133368, 129242], -1, [])), ([(10000, 52500), (5875, 4222769), (-6375, 5658869), (2050, 26481), (2100, 19922), (2400, 858), (5500, 6864), (6800, 6006), (2500, 10435), (5700, 83480), (7100, 73045)], [(1375, 6106), (1500, 27383)], [120561, 124326, 119252, 113666], -1, [(2400, 5500, 6800, 1, 3, 858), (2500, 5700, 7100, 1, 3, 10435)])), ([(10000, 52500), (2250, 10360), (-6500, 4090418), (2125, 76078), (5700, 1568291), (5725, 3082820)], [], [129990, 136434, 128969, 126600], -1, []))), ([(10000, 52500), (2250, 33045), (-6500, 4435753), (1875, 4823), (2125, 15994), (5700, 68227), (5725, 4500122)], [(1750, 101013)], [135100, 144775, 132139, 126508], -1, [])), ([(10000, 52500), (-6500, 2461968), (6125, 4203644), (-2875, 2077278), (-6625, 3742904), (2125, 19540)], [(1500, 13929), (1625, 5871)], [97225, 98989, 96959, 87269], -1, []))), ([(10000, 52500), (5750, 2965468), (2500, 10399), (2250, 24555), (-6875, 4828548), (5725, 1286366)], [(1250, 91880), (2000, 44051)], [132813, 145740, 127011, 120483], -1, [])))))))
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
    global SPLITS
    SPLITS=iter(LATE_SPLITS)
    @lru_cache(maxsize=None)
    def cached_bound(up,lo,start,stop,atoms,bd,delta,prices,i,third,dirs):
        return joint_region(up,lo,start,stop,atoms,bd,delta,late=True,
                            lines=prices,line_slot=i,third=third,dirs=dirs)

    tips(k,d,t)
    fan_tips(k,d,t)
    require(t==Q('.87') and ds[3]==Q('.023') and eps==Q('.001795'))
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
        atoms,lines,bounds,tag,dirs=node
        require(tag==-1)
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
                        prices,i if dirs or prices else -1,u if i==3 else 0,tuple(dirs))
        K=t**3-sum(Q(p,W)*(1 if r>0 else Q(-r,10000)**3) for r,p in atoms)
        value=K*(1-(B if K>=0 else A))-Q(sum(bounds),W)
        require(value>eps)
        leaves+=1
        best=min(best,value)
    tree(LATE,[0, 332, 0, 217, 0, 137],-1)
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
    eps=Q('.001795')
    u=[Q(x,1000) for x in ranks]
    require(len(ds)==len(u)==5 and u==sorted(u))

    t=u[-1]
    require(Q(ds[-1])==Q('.002600'))
    d=Q('.359')
    k=1/scale
    require(k-d==Q('.815'))
    late_test(k,d,t,eps,ds)
    firstmoment.cache_clear()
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
        return value+2*Q('.0017949')*a**3

    for data,v in zip(ds[:2],u[:2]):
        v*=Q('1.007')
        require(plus_sides(data*v**3,v)>eps)
    # Count by cones in the original .55 ball. A local cap
    # replacement can introduce at most one additional neighbor.
    v=u[2]*Q('1.0125')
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
        (371, 0, 1, [(329, [(10000, 10023114), (12750, 4317438)], [-2164976, -845087, -845087]), (411, [(10000, 8843482), (12750, 2562538), (-3250, 23094684)], [-1099407, -430368, -581188]), (493, [(10000, 8166977), (12250, 1812213), (-4000, 19043224), (-2000, 104054)], [-595595, -230779, -476746]), (658, [(10000, 7233743), (11500, 1152474), (-4750, 15282171), (-2000, 6607204)], [-34647, -10671, -379491])]),
        (371, 1, 2, [(329, [(10000, 10042174), (12750, 4310800)], [-2172768, -846328, -846328]), (411, [(10000, 8858711), (12750, 2544288), (-3250, 22680716)], [-1091343, -426461, -579087]), (493, [(10000, 8169864), (12250, 1808735), (-4000, 18808267)], [-588205, -226876, -474916]), (658, [(10000, 7233733), (11250, 1139558), (-4750, 15204765), (-2000, 5579430)], [-21199, -3888, -374188])]),
        (371, 2, 3, [(329, [(10000, 10069179), (12750, 4304092)], [-2181253, -847555, -847555]), (411, [(10000, 8873212), (12750, 2526904)], [-710418, -264118, -493947]), (493, [(10000, 8172022), (12250, 1806464)], [1171, 19843, -344659]), (658, [(10000, 7233830), (11250, 1139499)], [800250, 337478, -193095])]),
        (372, 3, 4, [(328, [(10000, 10100733), (12750, 4299672)], [-2197057, -850941, -850941]), (410, [(10000, 8902902), (12750, 2509155)], [-722530, -258510, -494249]), (492, [(10000, 8184872), (12250, 1809473)], [-14727, 23496, -345997]), (656, [(10000, 7245549), (11250, 1146874)], [780646, 342256, -194632])]),
        (372, 4, 5, [(328, [(10000, 10100733), (12750, 4299672)], [-2197057, -850941, -850941]), (410, [(10000, 8902902), (12750, 2509155)], [-722717, -258510, -494249]), (492, [(10000, 8184872), (12250, 1809473)], [-14727, 23496, -345997]), (656, [(10000, 7245549), (11250, 1146874)], [780646, 342256, -194632])]),
        (373, 5, 6, [(327, [(10000, 10150905), (12750, 4287981)], [-2219874, -855456, -855456]), (409, [(10000, 8943030), (12750, 2478865)], [-733882, -252007, -494654]), (491, [(10000, 8196318), (12250, 1814344)], [-36128, 31509, -347412]), (655, [(10000, 7257243), (11250, 1151842)], [755584, 353808, -195712])]),
        (373, 6, 7, [(327, [(10000, 10150905), (12750, 4287981)], [-2219874, -855456, -855456]), (409, [(10000, 8943030), (12750, 2478865)], [-733882, -252007, -494654]), (491, [(10000, 8196318), (12250, 1814344)], [-36128, 31509, -347412]), (655, [(10000, 7257243), (11250, 1151842)], [755584, 353808, -195712])]),
        (373, 7, 8, [(327, [(10000, 10150905), (12750, 4287981)], [-2219874, -855456, -855456]), (409, [(10000, 8943030), (12750, 2478865)], [-733882, -252007, -494654]), (491, [(10000, 8196318), (12250, 1814344)], [-36128, 31509, -347412]), (655, [(10000, 7257243), (11250, 1151842)], [755584, 353808, -195712])]),
        (374, 8, 9, [(326, [(10000, 10185127), (12750, 4279126)], [-2238246, -858595, -858595]), (489, [(10000, 8969019), (12250, 2174340)], [-616317, -195144, -439701]), (653, [(10000, 7281280), (11250, 1160215)], [712847, 356994, -197822])]),
        (374, 9, 10, [(326, [(10000, 10185127), (12750, 4279126)], [-2238246, -858595, -858595]), (489, [(10000, 8969019), (12250, 2174340)], [-620286, -191894, -439701]), (653, [(10000, 7281280), (11250, 1160215)], [712847, 356994, -197822])]),
        (375, 10, 11, [(325, [(10000, 10270285), (12750, 4248027)], [-2268141, -864523, -864523]), (488, [(10000, 9018185), (12000, 2100167)], [-614142, -180893, -433970]), (651, [(10000, 7293046), (11250, 1167901)], [686663, 377544, -199391])]),
        (375, 11, 12, [(325, [(10000, 10270285), (12750, 4248027)], [-2268141, -864523, -864523]), (488, [(10000, 9018185), (12000, 2100167)], [-620473, -172927, -433970]), (651, [(10000, 7293046), (11250, 1167901)], [686663, 377544, -199391])]),
        (375, 12, 13, [(325, [(10000, 10270285), (12750, 4248027)], [-2268141, -864523, -864523]), (488, [(10000, 9018185), (12000, 2100167)], [-622100, -172927, -433970]), (651, [(10000, 7293046), (11250, 1167901)], [686663, 377544, -199391])]),
        (375, 13, 14, [(325, [(10000, 10270285), (12750, 4248027)], [-2268141, -864523, -864523]), (488, [(10000, 9018185), (12000, 2100167)], [-622100, -172927, -433970]), (651, [(10000, 7293046), (11250, 1167901)], [686663, 377544, -199391])]),
        (375, 14, 15, [(325, [(10000, 10270285), (12750, 4248027)], [-2268141, -864523, -864523]), (488, [(10000, 9018185), (12000, 2100167)], [-622100, -172927, -433970]), (651, [(10000, 7293046), (11250, 1167901)], [686663, 377544, -199391])]),
        (377, 15, 16, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-646563, -152057, -434735]), (648, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (377, 16, 17, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-652845, -144091, -434735]), (648, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (377, 17, 18, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-654523, -144091, -434735]), (648, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (377, 18, 19, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-654523, -144091, -434735]), (648, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (377, 19, 20, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-654523, -144091, -434735]), (648, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (377, 20, 21, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-654523, -144091, -434735]), (648, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (377, 21, 22, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-654523, -144091, -434735]), (648, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (377, 22, 23, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-654523, -144091, -434735]), (648, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (377, 23, 24, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-654523, -144091, -434735]), (648, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (377, 24, 25, [(324, [(10000, 10427166), (12750, 4182758)], [-2324790, -874922, -874922]), (486, [(10000, 9081971), (12000, 2047186)], [-654523, -144091, -434735]), (648, [(10000, 7316401), (11250, 1180313)], [626200, 419970, -202041])]),
        (381, 25, 35, [(320, [(10000, 10571091), (12750, 4143049)], [-2389546, -888002, -888002]), (480, [(10000, 9136909), (11750, 2024514)], [-710811, -120629, -432432]), (641, [(10000, 7387434), (11250, 1209929)], [493317, 444320, -209038])]),
        (384, 35, 45, [(318, [(10000, 10721897), (12750, 4085163)], [-2441762, -897634, -897634]), (636, [(10000, 9157044), (10750, 1314291)], [-444009, 59477, -290912])]),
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
            if ext<=Q('.001800'):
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
    lift=Q('1.151226')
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
    ceiling=Q(14428,14429)
    require(1/(1+beta)<=ceiling)
    print(json.dumps({"interval":["4000/4671",str(ceiling)]}))


if __name__ == "__main__":
    packing()
