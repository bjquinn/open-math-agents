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


# A 1 requests an immediate subdivision. Both children are compulsory.
# Every leaf still undergoes a full bound comparison.
def read_splits():
    encoded=(
        b'LRx4!F+o`-Q&|(i0L2E7WMBY)|Ns5s4E56azT5#+sDLhz)7{H<uT|wX%0su`d)o3{DV=pXjIkOhZL{kgO{ClI(GUWF0PTIi&deJq6Egdi!bcGEw>8&WrmBLeYezY;v~9O`>FtNNu9ZTH_5)})T5$$D-OvgXnuAq(($D~FYLjcA?wWGN6?1oYG+JsX1t<Yj0BdIG<t(&Rm#=ZQ@K9G^C<8zZ0V05DpcECL8UQFrR1$)b9k2vNHL8}_0z{@*C<O^6G--3yKI7076aW|22??)U?cVTu>IeXORknZtPNZP74N}<U$fsuIt2U*O8?!=yqSB7$UD?pPyREYu04VL0bN~UM0<N$C00Mvj00CMlmqyqFRYfueR04nnPyhuapa20t00FMJwq3frFi--Dp;lmNqgG%HAOI8q001Ze00XlC6aWAQwLq`7ss#Wj08jt`Pyhe{AOHXW0+ax|16kG`01ei4x_3}90MG$I0000e3TQn8L!m$b000001qA>A3IGKFJ8BKEb90QUKmaR*w8Ulr8bpc!0zmcjdF`gzlm>-LsWejpm&)5UwMDFLO$2~#M$mL5SE1_m+RZnX1!+&V>VrdU2Fo%eXfJI!8<RzwD0a+^U1O1;GGuE&3Z*2Rm^5_jrjDoz4Ld74GL~4N9b}*#2X<FY0MGyhF76~Y)Uv^AQWZ&5XlS4S07@wZ1lma(X4-%awF6eb000bZ$OAyOpsQeMwh9*72&AEGR)qwDfB_*?000D(P$ZxL00k5P6rdsitp-~gY#LJ~P$@tHf<*#=00k5P5&!@I00hfzi3I>C002Y)08*;kVAj$pO&U-`D_b<sEXImR0U=5ZYXZh8Kr<^yRM^Bc8Yln&07XDiR5Sn$000003IzaAC;$Ke0YgDFn5q&0kQ6IG0g*sj)|M1gR%VLW%`_Vgwkp$53KL*7rpDU?K+tO|Vr90r*cG9O1sb-csI?}*8UO$Q01~BJO-w;iN)!N40H6v0P$&Q>015yUgew_>vc(`$s|_s$D=k)ASv8>9s8K<Tz$HKc0JdUP08l6tC<OqGNlhBSP$&fehzbfSAd;vd+|9Z==(}|QfRjlGND$D88jK_fD5<2#0imEJJtU;bf$2fwhJcgRB_a@-GA5*Yrc5TJl!Z@9XvvUzn3xqcD2S<qYNN>+0MY~=UETAS%My%jK-}qd^^XZT5OnXCTCsq`Y?*8~prY*wWPIKRSftcV'
        b'o0{EAGf@*Q1X-tJHEd>!ufDj+B-9f7rWgztZ49D@Fh)g<y)x>6QrA$Yeb#Lz(Uw^;Qc;Rz(-o`ibyCCnjrg&f%MmcGxAAO$GiQmBY~St}bj<vKpTs}LKt7m!Cj^qD4$}ybi!s07CHy_z^R};Jv?u*xc9U9BN_l48Y*xh#|IF(@i)ZDYBW?Z$rc5_iE<o1VGD(8WX_CsuL`sn+lGMs20+SLc3q+Z*lSvt{wW6v^B}CapvsEcGTNu@gY^KGEXelXKC6aBlYhz(isfw0ML}F#A(%D?Kbc0}y?$#_|jK%&t_FDC&8%Y+USgDunI@_aln{qldv8`FATM?qROEQg!$_Xv7?sBwNN!4zOaUCz3bc_o%+;z24ZLCr=o0?fw8l+eZC1T#&T{Udx=_L>1#|sppS+AXMp1WCpU2+ziENWq`Dh5p@jaa5>0xXGYz3k?MQe?AhyKY-^yGSIWn@eRCg`+iWQkrZU5YbqXY+9C7Au2Xo7uR+h8bwSpAtH>$z1^czN(!jalVzHe#U+zi(PD_kW~ohV8FISQL>#UnhNQMlv65ROO_>rSCW4buR9LJ3-+J3#M%sZ5i7jlKMX1zh+Zr@fn$&2<vT0^jG)k;#1sa#XdHX-b!4LV?WC}7M$b-a`88BfiMVUb9l}w|ocAflj(!ZW@EcPF>bf?>@^*PD8Zt8D_N_GD-7(1aF%N9ho2dpX9tQDPT!fDXaQei@p6_DC*Eln`RU}HC`mwGif-!XW3WuA@@!X#J%d9LH5#i46)4)_{ih%8i0Xe6EUcG|qPUhX$boZQWnQ8dI>2})EKOpv3j6G@s#zHV<Ly~k9|BVvpTY)}DV5vV}I)NF)VA|wb3sFDH8X<(Z}A)C)T4-wYabt@qvRE+=%Q)5-i+PSK=5o}tGsSOd6Y(*7wt<ha89;aR>vuC!=TRoaAK?LYX0`tQ~Lj>Dta%e`-Jmmr?Ng>7rSz{hpC_-+~AW@s!I-!=R_RK!=@#414mZJ!4>np39E(Z3+5n{$b1vVdTuw@N`j4K-}HrlspU1e48bhVWyXgz0OZuz^G8C9vY(`J^Y$x}4i)oV*-v|AM$Kv_r`UVGkUl3H0rr3GTlq@<EeLXB;CTW)Pz>26jrVK&ypUl(Lqjah?9w99*7&Oxg+f2RB@yxOt`v0EDyYBfI{uFCv(WkzHy8Z~WX){0YNY)fnN6kV;AHkGwSvW;j~6rdz*BGm;}jj^(7'
        b'(P-J5QC2G@8f>=4(rPV?`)qNoDXD5L43MR5ESdziim_t`plTHwD#eYn3Y4}sshL_#zdL5zw0eeg*rpBL%te)$lCfJgY+{De##*#(SpBoI)Y^(|q-W0CbW14JvJ}lN653H%B1x-QibP-s_{ziflK=kv2zi4WVN3nBzvsJu*ZwWNjR|RUGuB{I3?ZBsW_Vd=0`0I!GEl&Gw5X@Ajt-6`TyN4dST>VLjXGAJT<jEL)v}M5Hd*fKTP)L2MHOO_C?YG(?9-&Wfm<1xiy>bhX&5}o%DTCbRa(SBpNB@K_gza$w@GG(g^Y|*w_FRGwMmg9qGYwrpwvsBJ;a%bdAe2ew)nl8M2OTbEv7x&p*40_X=b9LDG)?cvCWz+=KmYIuHZ!?kxl^ezMQga+Z0h|W~-gEZD^_|*k=^1Wn~d8l^JZX_jat_T@9o0-F)rSQx!@irJ5AVvS`}!-?8PkH_5oNl+2nmn6*?3BAs%ZeO-3(LeZ^~vMHu&0<pCwG}6yWNf^j12~AjI1kGydO#m?ziwR+648y%ifQh$G4l39)F2>k4W+hmVT`ba$K_WDa3`lH>fRP0SSh1ABdie7-urVfb=kL9l?eE72O<7xbngwlCx#hlH2Gx)eTwp?nC~1-s3fpQPcM98LjkOp%D7BPK%~_JoEm)QgnCn`k+f@Nr+fi0#(Tf>FY^|HD!=_~oifmd78&sAxtZZyEYb8>a$+l*a3PO!Vij4-X8%7@MawpZ>SKqxaN;G1GH*Ec~UfJs;D1=0akQPsbEJ(5aB~H&AUo=X>W*)`RXnr?sIdzjWNZPrtinp2Wz7I56y-z*#R??>PWutdDT@6Bx8@pn*t(`3yPv=dyEtsYxT1SrA!z|?8ZtX;yXsC@B8*I7FT-z6IO{(Rwqfi#*T9X>4ZCI+&v=W%qYPW2Q6e7bTV*p6W79NMjPjA(`>-+Asr{lJFQ#J_EbEOoPWAfaMM!nv>tG}-3RD_AY__%5)lp0McRb>^Nlq!hS`u{uDp|LR~6@m&elw~NBL~ZoCrp(!7NvKHLBVWqob$oY>W=-A2GO@o-QAVPftz&Ek)d_80bvD@*^RK9RUtH}Wq-xKTJ|~@Yrkbz4*g-O;rM0Bb%2ksZG6KbrILne6#@aG@Ywc~m)$u+$#WfZ@vE`l){PE=fXva#;MpF?rUh}cLJ1U)m>2{qvTGZvQ%%yf8c}3QOrnV)LN4)Bq_qTcN+r;kT'
        b'Ey+7cCTPM|YgTS{)QFU7G;Q<eduPRV)0@6IEh+|zS6$F7R?(t4g<)?_fB7mbG@br44IqL7#9$lo?&d?(nTeWa)y=k<*klA@Ss_@Y5k`2{GtHh1(e(I+-VQjJhicG9+6W-X!BP^{MPvU{Z{j?QOqRBfzj=BosTq$`cF*?V@w-`LU%zoCe=)?xYSpw#Mf>xfY*vf^$(<2Oh?tXFrqao+OpH>)EJ8wwHRkC7S~=3E@VO%rbN7;DkGo*aAx0adqLCtkK^rwzQHsXNFv{B$+o37m1Ol*uM4)u%D?`cN%<<&W(JKNbQSRg@)p=`I@!sc_nn^!+`3H+>t*V(H>xy(ezwvoYw93(}TQtR=j^UIBEdLIX1k08x<h7#wHsq3upwkHp7`5_kohf9^Sfamqy4ux&AfqVFt51&Hnkp(x)iel}rj@fLt8CP3OoIrLn@r5mmP}&OCAa=H%@rFK$*mEnvm(KY{gr+DttE^EZC~wIDKu*prI^H^TNS_W{p;0RU?~VnUv3#AMIuTYV$9SQB`t<)RLq9TnJZ+)Ar+hMyKT!z(?-M@D<uo^;;a^ujc+bS%%IX@zLvc5$$xAA$zEwGqh_j1R>Z9`MI|E1WRp>?kk(TrnY2=xS^sBYqe%iqqY+|}DAA)O8nL!3C8J^ulVXjcHKS~^Z5D(=D6vXQ{C4S4qwlV=iKAr3uXV|q%Km$zSW&i0HiXDV#f=6@4TAaI{~c*Y#v?%_Vj&_JOr;`8nv9wXX$B@#vj%L?p#+jifXNg_&_qQhqAH7QQKHmaQM6Vuv8s)mZCeSJQwG#gLI}y4AlTdLTcR0^Eu&(wSf>BKz4E>CVT`H`jYGOsUY(OE1VS(o!9tpaWm?CNH_mwXYRh~=i8lvUz{`Wgcg*BCNP)qQXh@FqI1dDX+(FbKSo#7{dF~myzH1F~<{-xNblZCFGH7PHTa}9yxo*>FvwA6p-F?1aH*Jj;>$$zxCY1yv%F&<=GTyH0O_VlH>fI$8grk=bXiJg4FKa|wC9-Uh?c1H-Uno(U5j6@Hp6zt=X1REuhe(>HUPG6=avPI~7~(DqBM}BFMk<rLlUma$kd#Gftq_4kL_#Gh#-l<}X0a8DQCGd&cy4vypPj8Bf>foX!o2GZKz30Dg2*ZgsE}AjmO$220h)Kmm{EV+Crs4nLe0>z6UPs|7%;=M$%jRf<!Nn@>C;q2kU?aUGe(O>VQe2Wo9l%`Q4m-R'
        b'I3d4Tj^!fG`;RTrzIft?k+%9u+aj!%u%s|%QJ{)hvly(0O`ki{d~NTYV|i_SsU?{fW~Rz)R+g5Sl9UQs3X2t=PshHVlx)bpoTF5xqO3(G#x~KgG9<*67d3G;qS;ELMYi9kQjI~fRTYdHH|AYS6_hG1=PZe6H6f<LiYPV+v<kti8S-PMty!xHs%^5H6mQrZvt<UY_xI<SSu%{HLiL#@a>mOhsiy!6g2^eoGDjr>Lb0@vI6OlbOoA&G6qTDK5kv?=mP=7&8nA7nZBdG-$TC+#uI#213#xgP$U!tFZkB4kYpimuU84Dw*xoKs_GS*om{v$yF>NSoMz?ls=CKxLcX_<+B&d~ZS(T|{ODxtIVU?yOY-sMz$ax)YwPv=6w96W^N-Is8rlp!AF-_fFHkM+_SS-y%p-ho8Hr9%wi8^%FiIEi*22xG$&%HvGHkzp@toAw>rdGnzG)N-LN|holR3(T+7RKIJGHn{)O>+w-MXeU1+R-6xqSnO}p-Dm=^WN_6ZOOiyqKeMahKoqDFk`x0JHnbYXHLY+&Sx)2e9R7x2_q@TeQstUX5z>S0>BucEfU&uH^Xj=vKt^EJnt`N`FpP`-L=4DRpq*+GE*8%tfhOpBv+g&imVBWHMDD2Yw6x<%`s%Om57sL=hO4`_4RX+8pkw2$<kIKu{Lt;Y%+aeLcFQlxfq-J_6_UUUIg11d(nF)Mv@<zzIKvHBW1OyQ(L{}_q^r5A74zQzW)02eD1Q$f|8MvVvQ}NSR1*L=X*NmcP2cL%Q?GK&J;6{J5ptdVQ6ctH6%tFqQ#=_X6V(4ZDF<7X05%R!@x<VED2XkqQraCx?wdQWoHw1agcNA++^P))ARUoQ}?R^jU+~aWk}jCtE&vtOPUiLl98SvX3=9|0hRN=9_!~<VzN_gWl>R#V#R~gOikm~xoI}k(Xhi!3~jX8VoO^k>}EV8x=4r)N+hDPvZFCgnJ-hnF1<Ok@@Dfvw;h)t1~Ibejq-7Py)lLApbuJiw+{=@m#Gy)W@Lpz3M^7cB@+xRl<T8=)b`e=3BF8+#%3zqfI9oFSy-X?z28cEKd$uxu$`;4!&2Ja5Mq}aLiLz}b2&C9##5XqklG6hw`HeivFVN3#M4cIOL>@NG@4?V_ssP4cdYT7<RnMdo2(_>$79l!5grK=Z$*(*BO{oxs|YFq2uoWkEaz9+uT9i~nSAAfjq?Uym+;nnC-cV_bZLWY'
        b'rASVlCwg-at_<i!U!^f-jASiQN^{7rCcIz6D>tv1zc@$JvRo{cJ8;XP3zRLT<3Y!}&a*csp45#G@fTIw?e{{A(DTMklTWQ|{V4ZC%<~QkR3-7Tu%T?*7HJBCgAxYNW*LSQgq>?J!m<uE3g&Jii36}^qz1-bV_>a)C6LmLfT|0`CYTa%Ls?dDR4Q-1+V-y7Z22};(ou?X^PMVVGYc5j3L#3`V8n%G7cg|BgbLZ)0!71XGd&3jo^!cNWn&g)3W6~ccX$mbofc6P)e4oXW!aM;C`BL~K-Qf_sk&mAz^#C&qC2%$Wdx{JMu@dDV#t=CJ=*!)&voA$o2ZnF8J3f5Yi4As(^y!miQ85cv!3>>d2FUKvnWuq+OtzCjF=H%Oh^?iw!(`nwiQxBu-L3>+`0zUnON4uL~K@zZMHVar7;z;7O+O!My-mX(XB=_n#E-`X!fb)yL3L;d&9`<(K970Wi0~SxCU0mfEL+WVENqj+<7Xo)^&^AbY+&R?qSf>&1db#lU{cA>uPT<(5<;)(`RV5w$_nUUncK2Zbi^)B`dDh=G$7_(m)gfNh=9cJk&6ATUSu4iHYXNd$G)wqouCR5oJBId9~)otYFc!Ejgbq{3E>Vsk+gDEdmVK)=~|@m=me#qctEVP2Cu@Eud9wqM}kXr%B!0y49T$W1JnWMZRjv$41+8Xj@pF=QZ4TYZlFB%z3<%FJ0GHEhc(fwpMB(Q!OHDQ&U6>7h{g<<#$eex>KaIwTN2Ml#>c<_H1s}Z<lLTs}{CA*0^a5Y!I6$&9>(3vr|nZ!Bb|+Yb#9C6w4KFrn?}vie{O$=DKM?Ft2&;ySedU3}`G_Ncv=kwvvSAHfB;ti3pu?l-pA)W@;En5keJ&;z(i!Zo*^R%~&p?z+@@5bT2vc&QARAHu*|MpkURIwj$c;tv+_?MRVtzc#5iR)7|GV>o!){p-gJqVOwmb#SKeYK^to&RGKz5v29~)Z4IjxTM}(qgtD2bCSftQHpbLsMs063*wEB4Jax|K=a%Z$pn68!_SAQ_&Psdlo5hntJ)FKyEY?{>tuxC#n`6wyHr0g?MqXPTENVq{jmFVp(^CsOxwLD2e7o6h?a8IAv23O$)fRN-<+)h*S-`NN4{SSZn{AboGgczZqh%Q+mdhI<B&kI-noy}U)uJqkL`1gP;?9<dn;Dh1wAhuk4TLtRnY^{kvagEl#;8RMO$-^O1kp)0pF3-?'
        b'l;x|XW=aTJA~F*(N=a#v&DlUy29rew)fuZLn=oc5K*g3ODm50^+K0);(PSvLtlwVumXc;otzv513Zkg2qZN&XX2!ysC~TJ0Hjz*G_fcN4jI7%qmi)JqRiedP6m3kYDVa^H1vO(N!m}$Gu}y_2tdg>`O9f#?8K`PA6|!nfRv9g+g=%89Rtm*gCQ^wxyLBCH_+C$D=mp!DCMFICS#T+`nB^7)QAFGRuZ()bZKkr#nvA6svhH@X+1W(KqeYmsvP@vgQq0RwcV^p2Wi^F1*2db3!M)dND-%VrwQRPOE$*Q?s##hsn>D7(X)D>-7PL!iuH);jL|SOGX4`2?XkJlbqgOV>T4Gr@#mvMtw$zv^_g!rUkkU~ID1uhSV6i0@zAJR0l$j_oq)dG7lG@uFZDT=fV`7UXDX^smrE0;R+cRyx+dQzK)thR@qJv3Vnv~SROx1xcm5FRt*aJvFS|WiDZ_U=J77HQC&ofhf)E(~Us*N`lkSrQ*05>Lbg~VR?b@Sf5Y7;D_Shr1W@1%2M*3Ww7oJ+B}bEcOKb<>EJL6y{+nQ6v$w(f%L;g~Un+P=Hf%{98Y)4OeL4!(8FnVIp}B&N+xB~3>8YMqQF@wpg9G|(i?MkPuBCYor1ASq8(e7(_2(oWXgx69X*OpWThjoTQC)$`tlhEYAXTnRL2F4@(j?%dlFGwquWCT8<nR@|+sC7Mip?#+!NUYzBvcQR?#mq<{U%AKfY$%f?JNw&IMmvIiL*{9a(>e!1hj9X~T6lTe4s$)?pGv{t?v_glg9UAW0$Wwn`eSdfN^x`1Fin0qk)eCbJh{!Q$b!Hef0<?V1+|#xdSfQ3pWrGN?M$t@@V(+JG%V@3o&5A1^(uaLmXimp?b*)1L(ghb?`^ijZky<4f(J-=z(=6FB8ux1EO%0Jzwpp??!Wxp8rD(CRh(^?GT8*(7)kTWMjcC!VMUt9fCf3SfOcc#Y8!1NBwy5`heXY`pO0l*LMzR#fH2+sB=gt&)E%`ZYvSP@jjBSmyX`AAAVA@Pmr?&A7{kK^CjmvE;+a}9mwTi8T*)Nt|Q|p|y=Q(#eY+cuCP7AGB+*iBX)|<C&PDMJqN*2Y<=H4W4KRX9_ySkE<aooDhDBEh-EjB5IVMK-{YK<n_3P~qTZrgXg)3WAQyK!q2%P)6tblP348qrxA>7*E@yF_SLd34TlHoTIpMPi99$gat(ZMDw$*KO_+Ll9#q'
        b'yRMQWcP7oF1d$rWC9>w%LgAF=-J)Y5NlDB$jTV%#1k-9Z#x1Cd)ri%LT8&{NC4Bbw^><6RHlu7CV%J^e%*bGbriw|3&_aa6D5rC~B9Wq$y;gbRV|1@lXPr(=Qxe4yplMAo5wBgi77T2diV9?H=FaWb$SK{}oUL5dbFoRbuS;vFHq38!$=zl;Lqln{h4XU7Z7Wz!l~S3qO{u67F<Dtd8wG3)t(y^SNwrG0TWv)JV`VnfQ!<9Z?K>#ir5g>lHi+7dklC|p*+XheWERRw{K2v0Y|j%ivojTp)r!R%C{WbQ)s3}dD6<;Yv0~NnyF(?luz9%JQ7xh>wjpe<YW&XDpPY)mN{N`Nv53a45f*I<$sq-i#_1{%YCxv4<W=u=<f>TI5n44$G7*txQdE(MWQmfCS~0e$w!?47a$gr(StwbU(n4u1H+6EZS0u7gjq+Ny<*zE{?(9bM80j=gES0Nt>6emC#*=2Xn#~b5*ftimRYt;#D?VMe7KLw9dp7dTwPrfO(Uev;DXDzz$i^u%Hu$<)F>Rv7OKn(_)wh<)GJWso_~ysh#?O$(-8NvYm{!e|n4$zlLM#?61>@I6hh|GBu2}^qH)>1-Awq?L77|j>_hdPNXT0s?&iyQQiwbIMRO#DmCSw#zWSd4PNJDJK8cc*%-FAyy(osgDG_qBiY-3|++QvM**70IlK`mLeJ>ASc+>06tEoj=&EHM(zSH-I7mO)u=`u4oZkg~ho;E>nX*LZ4@#)vlACdw$vGg7l<W)drE#;T-=6GjrYjA|=oVDd9MFjF>G45=o?7Rse<Et6|88%ttT*nwX%yHME#*sWZyCW{g#O(xdXunH*&6oq7>2#%UA(=~I=<cBQ7k+9?(``sCerWu<XRrQfhX_ncvtz%e3TS;wgSW9iFssd*D+oNL1iWyBL{o1%_oBi?coJ4Zv*6n{5+@z^nArIH<x9jI@2B{K|#bPu@h^j3XtXo!C)<)Q&B*{@EMyRxFYON|W63p6BY^*F;HXBN|g=P(uLfD4Vvtv^$Vz$QCvr__7WHMMVrD(HkqFXO|xNFzzyw`QoSlY2#*iDQwq-kdSPO`NQhZd;TpSN~NSk>`!MXY2|7|o<nm9nEOH8#a;TS^-g3R)t<WQ%P~%ECt4jMa^l%o??1vde9mWVI}1t6<QZyR=EP>DtDVWT>exlE2v3m+4n3G)A=38%bJOC`}k?Hc2(4*2Gw`6=^lB'
        b'ByF~_V`9n%s`%FOuQ6Kw7U2~UqZ<~KQ{uNPmb!tNsMw9DqT5D|iqvgP+E}Aq!S>!M63me#O|(|nv|33ji+j4sL`91foZXf!im6N~sa2vhvwWG>NJv?>nF&z^l%rZwv9gtnY|ApnC@J#ocGtzs+6-MenJh@!W}!7l>8{Hmvo$5LizRuhlx&5IQj&pDUTv$IC?v33QEj~|mbDeLZ+9zc6H;QyB|Y3RCfdBN%8as@4I;=1ggd&UV`|n-WUQLSOfqa(%{HT2HBoBHC739n&bHeUHm$a8%8QlLMUAW(Hu&b}Ca1jUUiVR33dsuDOxl{W8B8@Ljj(1EiLyzx8zft8i7jN<EJd1wDAclvEgM=Y&u13exvpxt@sh21wHh{NL`-XYoNdEFuJ(4PTyFK+*Oj@qn60-p3hTLui_N<%O_>TdG)$yP5j51)qq|;_=PtuwgsBuZ+D2M6RT|o~ZCgk~2*zYIu%ST)s){UHNfI`uu}HR8%vIVcY*K6}EfQ+7Y;CQI)q`!I8&b1ulChew$|a<sHImqDt!i5)(Xp&4TTj+>%+xh&SZw)gtSzG2N=>nAZPYo-jKxKTRIf-Cg2p2T3a0tJLti$+B&`_RS~Oc!Ux(9c$}{g>ZF5$_m?I{%Nmw@6jkQr*ZLcb;nzkchS!txk(lm{vqf=!msgl_|?|k8?6p3X~MzN+EfZI(eQEMaWI>i-POl`dGH%#3&We<A%@#MdLc=J-lP@-Cawu4xfQa-+Q=qZ0b_Vx3tw>fo;-K&a1Sc*l6kdRpod$}eabliSvd1abKg%LqTAhBR?<*msZDr+UFmKqs@655o^Py(?gV=AJnMvbk4HKe0vB5az#RTik$wu&vF)SB8h$)ZwCwxeuVwy064BFYram6)QolLm}!_m;moX%e@U-QBL?%Vw-rlcwEbiaKwWXIYh5A-uUXlpc2!{Fz+QudLP5A6ILdnnpI!siZ}Ukv54hr#F>c8_RB|aB*cKD8Eap&wHijLyvXB%)W*`aaC$GwM=9ZV?QmkrZ=;Zu}1p|=NomIVcxskz2k4s&z?(aEtG9m)-6$2n``N>%U={`ViJvvB4n`96p^C?NsLT0C`zC$6{9`dlM2kQw@uSJ6fsqqZ#Z?OtTnf>&(EB%7R{!uWML!=8qeRZYw)>O+S{L`O2TYK4h)AFa2QFfxa|*whY-RnNGT^UY0qj);b&}}Kh_3z9bp3)dbE#;NS@oK'
        b'&s&qK)4kJ2uKY0Hef5G0q3Mz_lk;lAO|Yy1+7gPt7O)Pf*6FDBDlDbF3_MLn0{gnUP5+Cgpp=O7Zp5FD7*EOvxc*O@zI7&gp<t?eBFxp$tUK1ST)IXoCYulKtYU%VSiyn&N+ch%tT2A)6c#MIp#JGP-G>tInLq3JWoPjY9~Ns0vu#lP-{x5rdlIALW?Fu`DT54a6hAhKqZCp<uH_SEjhRSP|DA4HHQxVz_>oDbQGhO*$o$*7t*~vB{kN9B_U!q_rsv(+xe+aCN$a;X$Y`#eDNcQNwQBJ(gG98Av{s_nrUYPSi*{n8b7;)5vqHICp)Opp8cHLdOL-Ihb-4F)yO+-0SW|Pl?b1-9N-9h;B#n~Lk}I6en^Q8Vw9RI1(z&f4R&CdgbW}+vbD!rt^NB{t=DJe=&}7URwHr`uDM=}^luHF9q>5GZt=LLzC~P)tzPqV577)d>XoD0;Yhi^jB4GxK88ag@2{R*TLt8<yu~|02X)xE%b>IqG0@?NR+VfX;NG4c_+8;XVJnwfXiKV`}xlBNl1Q8Wtj1Zco*=1%lMK@|?I?0-eSty&nuHFzK0MHc3%`Ax!CW?rOn-HQln6PE*w`9zTO_i7;*`m`iA&sIU62!w3Nh1a}jbw;27N$amSQ18MB^y=|CYELWE)g4I28?NDl$g>>S%B3i(z;X$v6VDziEL|AMM{$xwIywQcH(TJTPXR?Y^`Y2S)r0Bw93{JW{ti(OUrJSi&(U2mv?C`8#IZA%K6t8N+DxuSxYa7*V}r6^L9*97BFpNMv9i0*fdg&qaZRe*szjphDe$<5{6|IF)59)C}@(ROsQ!p`R@;q^q<9#$a$>WR{7lg?omXGEjEz?QY@00LncXXZNG1Md6Q-+w$mhvOwigfqd}^p6lUwSxm7}zM9OW`y6oudYi@SjhMPqUY^26yg{eydV^Cuh(-<|A5I~ZeW{tlp;%2gp67#Jf(t|Owfi{xKu|qJ)Ol&k_V2mXSXtGipAkf+(Ff&Ds8f7Ch?(Nj=UAJP5H9$0F3e7ZXnOe(jhchvO5t<Mvgc*e=Y_8svmKs|dU`uXsH5DeZV?;rysx?wZs>v{{(PBz1R>!f^4M}Xs%#i`IXV-jrVO`hHd)?0Ni<=fO$f6Bl8xy+hgj%D!u*OF^nTisIV=0!xD;kL<i712&XofRMvLK9=5lGqtN@9Z1NEIceB-%)^vJs0EnyzzICbpStR%hgL'
        b'prQF^9~^eIOXTUZ44TQ^&pVx!jYxn(OiMOM6jYfT1V$oT&2!9GHe?b^ImVP~8f}bd(Nt)%Xwf8ZO1V*uwknNP1saspZ?Nb~ZM6k88*14NYZe0<F|1)^Js?zqsHnm3cPALL3~a0wea+ZI0$8#V@~%~^V#ckv&UU#)Jgz0~?{}A%otE>qp6%3(ysM;%C6czr*4WjtCznAjmeHn6rir2?+^)B~v~6isk`$@1CL$wD#hQa&o3d=sq}pWBv5g{7u4=i7qMJ4>z=BGw)mm94kXTDwAqa_OA(Kp!Ybu191SFY+m?I&S$qf<(OGwgWvnGjoyBQ>ANhU-nh=h=(45l?xZJA06Qez@CP(l-8Mwy5vZMBWEm<2rH02I?(7T;~Fm5WA*)c0;tv8-yvv{7m_nk;D1YE8B_p(T-uNs%&`V{MCNj5HL*3YNsOMyzOyRM2J!8CbPRP^Pg^`PI!r%HEwcQAvslsHBWyq}xd(LIEIFHi*7;b%@%=LrY>HD+<jms8%G^r7SYBM%uPfv0E~mQKMQ-Y+%+VYR1%sY;0mOXw^odjZ|pb60x>6%{7y1jTqY+%&oMT)~0BJwl<1WZIUZCpvqRP%~+tVsIjd{v}oI6)r)FCQwlW&XWJV$v5n=KOv((Rm?+qjY^{`Jw$6Zcs8q7kWo)ggwq&sR9W7>|noYLU!nVZ?m9n-J15gsxL6F%jTBMDn#=)%`EwQb%ZED7?QKL0h##3yelwR?>S}Mq<(PF|?5muvVHr69r#;jUPL};iA)`~XLXrikcqSgx*tVXuUSg45BOj}7BsMHc{nynbECe&DJY*R8!C@W(W%G9kI+KgKiZDOsBY(~XvRBAO_Kt{&Z8)!>b*-FMgEOkf8w$8DXZM6+TRA+O7whGF?mJPKwY^4&Vt+v@)CZjWI3`Ip~+eXn^D70;%BW!D6v{t0CKup?AMX|NE#fqh{4Un5DZCg>BXsxj8R>s?tHdCi2Rx4pKqhg_%q-_#`Z7DDjCM3iWWhzaH2~-hAG+@@o#LA6oXo(vd4H_#ICX5=`)f6S7HKS-XiJKKhs4-EECdG>tqSg(g8rZ-a8aBm5ZLzjZQJ|?TY(PPRGC^A#QB+ZA7K$h;vb2m=t+uS%ilZq)$kdS1!djZPmP-W%GfNDq8jy=>O|7W5(OY9%7B;FO6lJkdsuH3pHZ_V$$+3;L#YW1)vnjDni$F+LC|Za$v1V*VL{=)IDUqui'
        b'Shc9MgkqZ0X0dHX#BB|#wzd)#irYn^)K)4DqgpdH4Udp?Ggijcn`t#@D->-cF*UKZiqTat#Ty9}YBga>Hku4t(3Ys!(>999t0{uAw!=`{D_}}YD+M|_0+PT}t<jTKHL;@D(Nq@2v9*fXR@H1aEu}UF(%7X%Y|X1PcXn-ASd-+(O^sSD8&)+&jY&lWm^8{MrqpUEttCk$$soX%3Mi45i$=!S+eS+n6DGEeYf@ykX{n^dv~3#{L}qBBEg@v8O^GVBZMLB@h9n4#sY$l8Nk&j>Wi_K~RpM6$Xr`KsX`5oIEQXM*wX(9d%icL**R#rA&Q`=}Z6<1E8c`M|)MOKCVQMUdYNeJ$nW=<YR7%oW6vHx_G@1n|L`jPxl4jJ(0+od}+M20_D{2(Yv0DV2QH@E6(YDyCO`@w~YF5pZ+g8#WC<P6&iZdy*YBe&js?23=jf&bEN}D3u*cQ??scfx*wQLsEQ)-sg2B}+WHlW%@tTK*+rZr-zHHy)#8Z{eZQedbfL1M<Xiioy|qOqveM#+m~MX1H7B*IoxXpLCgR9jR@VB1k`1!CI9thFRlY%4M*Ruoe)CM33`u|csKh}t%>QfM_vVv(CkjeZ-FXxbxcBV!tfHlirD0;0uHV{I6=$!()!QM3g{$!r+Oh}ew?TEbLTi&(KnlR<1oqeVn$F%_d~iyGL}Ye{2iGgebmP^3i#7_Ft4+BHd#2#}L(MWSOU3n8g2if!+gZC;F6UUk=Vmm<`SECzx$s3HvzSk<Euq{4`{D5AFOF}vps&au~|H<s9H+hVZZCSt2_xwTs6D#k3BHiBtJttO<<7A|V$j2P&2v}$g%bWb_vk8f6LZRN9c$`z|t1!l&UVvV(Hd9gvRQEH8>TS<Ven8&kc{w=+;*_&)o!Sd^2j{W)f-J1u>o8)bqtc&jz71mK!wX$t5;itX8D=6BXb&N}9ti@(l_S&}2v4t?IW_<kPdwicNdmTE%%N|(OX<3xiiL++3WRgikYRO0zD%%Qd+uLE*RT{Q7C5B~fN^QSmrEJtTc{8jcv8bHO@Vei#;km9FO0cI4uM)#ngR{KFfv#LZLlVT<)ssvC-tro6`(z6E?Kp;!tpyLZAb)EbFLzj)tug+C&lu{P3bTY2RC+BIE|W}9FjAhLZf^~Q8ZA8A2R^rE(zYFnK#`~oS2r-y7j%wUxfp<g6{!WZv7gqVmU6DwU(?%?83c%rd#BPan8j5F'
        b'xB0NVBn1wggKe?*uN$RDwAroFu}{L)(4We`r|$U_*$onrhG{>w*US3%wI(z&Q&N)@vnWzSZ;Si(?9i{FyH>J<TA;Mc;#YDjIi#7J+;Y;Cv1w4nF{EVDRY{6dMA{lsFi}9M3pR>Lk*O?fgqbL)Q8g5UY*sBYSlG4Q)Eh>y&68;EyG)IwN{N|EGN6$NmPo@UWsh~z>p033rYe|7rd1^gCfdbd#YSnifQ_Rj#x{#uSZ0L+7zr_2GErkDjB3V$(==3BAu3{2M#iFxK}IDt7_n^>5BizQNL5IdO%;e@u|{8gT};G^#!@k|l3zOJjWlFhX_*32NJ55fFq2WD#YssrvLsE{S1<@AG#Zhin8>teIUunHF|wK##KK7v6*9((j6!B4X*OmkQY8Q-L<*Ab?2+{=md1@ntZ1ml+Kserqhi?6V75r5h(Z|xw0YFnDTK^~%*06|A~Z>q$md<$j1Ypz&7Hey>4dRV4Hh#L#bUCy&6d!%+hI0Iu-cVug-x4u9c<RnDJ-<4lnF?ZOsZ2MK^q%mRY|fm!6hR$(;8BeWUWTFtYJ2>Vj?z;reGq;v}0Qqh^u2o8qpafqRC@6qZLMxS&X8yR?Vc5EHax>s~EIe1sJH-(OG8NHDWd`8VWYVYAtBBh>)5lu~3$SSgRo#(N-w3LlW4bEsGe_D1s(PuWh$OR;?sMR;DRUSxoXPGb?6o%NW*@tLA*roq~Hdrqx!~W`5q-^7b+Ajl3b{`EMpqI#n4BoS<g!5R(vN(;?LV9d-TOrgh^xSow+b%<bW4StTnel~|IX#w=89RyK@a(=iBs8<mK$kds-8vs%+(*K}Uby&lqQW(vwrIl9lKj<pRPcBYmEk6(CTK8^9v%}+AV7#F0Uw+H;S1vLJVt9Q}`qIFdnNQmtS<${8l{H=B?0wR?VNT)jyfiaeUo~!Mx^uL$>E9{n;ii2X4Y?dmbEwMmrG^|!kpC-S;uMG%m@V^g7*Lqva8zm%aHEz}Up83aETT5l^Df|1it+t20y1(OJH}@`>Y|{{gR9i6zD0>WnjChq8B1B-zNyp6X@uT<p_q38El%^@0?Oh<NIIO>DQ|+(E-65MV=L#q&ixCy_kcEm5mZ-4*+G(2ge!mntUzu9Te;>~CV9&=h2(y2i>>=RP?IsB^4#piIsKG((q1sfPUu=de+s1u&m<t7(U{ohbP{n;_vQ0A>T6D~^#=oU*Tlbe6mAgc!eD2Jt'
        b'Ow^5((FGz&q{h*PRMN(fBW6}4!ch$-Y>8uOLWYQqF(qV65p0Ia2pTk)Ynr<@dAM(PX+gAI-dgrqA}F_<N<&eqHANMgY_*utgGCiZnQ4ZSh^883YY~kbYAkJ|X(EzJDN4~1g)Ny8XsR|f8wOI6n<Hw469sH2tX9(5t5(@Ig_y-jXxQ6Z7}nU>){w10R3yR;qL5b9*hs3D!i}{yWUUD^Qqsn;7Q~fC5~QV)1!A$aC}yG~1q2aASb1zFYXjfA4UpZw#$2`|O_N5X*doR?wKEb5psZ<Z(N-%>Xn@cZ7M6h9Lll8S5kg5pN>H&PjG0WOlBP;#1}P}DD>fpcHcHX02GUtHBvuk5QEX8RsH$Za$!LREqZ?w1iYqWFvPGIClCdIUVPhH?wH89j7DOuyn54<1jFhF4QY{i}SvDacv_?gfDYPR=V-#q$vf7QCTVzo|qDhlRgJ?}gT1>Wt+LXl<#8Snqn+)0%(X|>a5>jZ%ZH#ExErT%3#?nY-h?Y{Q$yUN4vbJWdR%%IvwQaRCDY1sMY*DZ&u~OMYwyGOy2CN#A*wu!rWf-=$RcwmbNNgdpMQoE;t)&XvV75uM30r2Y%vM%2Qw-8$NZCqiWo=s$rrAtT#%fk=TWTnxnW=*!TSlx=stp+?Nk-IbMX4&FsMf`Tv6E{?*vX``HKa9)gI1GNZMCr!YKv`(3dLI{HpVMx#G6%$v~4!h2CCa-0jZQr1r;r;WNcee`Df;p>rB};#;vPBwn=TYwvjd_zM9_{wdm3+HpaQRQKX+b*5#(K6j<7g6d0tiP|8a)B+;^CX|RD!k~YL?tzz13s5Y#{4XYb&x@S&Wm5MDTLQ2HOF^!_pVNBa3Y*uVDQCW?oRAn_3TUInyDo>6*bzL=zBGSgR7|mr-OKU<^46U<e8ip!@wwbGr{JnM-n_bfFvf9};jD-|g3o|IvR)ixd4M|udY|UP4{5=_{#d@Rbt$AZUuC5dd4pN4aZI~)CkrEQ5Sstv#R7bmJGJ<J``IqLDIQ1SHpo{HpMvN6conoRl#d4!kD=jtMw^&wbV|b2yP1El)qt4|qBPgtV?nxzREEZ4Fx>T6bY*XD;+i3+sGe{;iGRDP5BT*Yc77G+@vRfs#%T(2r!zqyhu*lMp6k3x+mdEMT#T#O%jbx3sipj050Jf^Oh?dD#(Q7u?B&KMd_iD__+cs9nl&qRI%G#QQw3sbXvTGR40+UAF-LY@S'
        b'+pXnA85R$&xv8|9jK+x{ECP(}A@`I~V2LCX#*t8eK3?~C_R=4im6Ii+h}hQq?$(WjgMClm-LzW2m~@g&X_d0iot>b{Yehdja7ymt(PauG{=MVHle>j#Ni?mZe|!N=rIJKqgzt17P_YffhryH-MQZ}E^Zr>n(?Y$y^2{KLewr)vxs6OS4GF46rHztT*!#Rm!d^#O?%SpL*maFIqElikCZeMoCeqI=<X4mAeoW6%s4HbQf868|G>T@CMtjak!}b0<(gabMjfhgd>$p*Y_RA4r@YYByo!b$)Pg<YD^>yU}$otq8K@k(_1JIK{*I6t-R*P6d*u_DtW<+MfMJTCBv|%MOidi(2%0nha6{I4WElV{SO=(3e)+-Vw3O2=}X;`AriAh1K4Mmokiw4?luePhCNo=D~L~1Hz6s%RKu*wP&H7ho&HS*5eB)7O7kG?x5)>Uj(7PXSE*<EHawT**PLNwJ9n{B2Nn-<uzD{NWOcYn^?i)z|Nk2$wm?zw~Q+7UJTw^S*zrutt!S7n)~MF6b{mSVJQNm53&L5-l+EmWjbC8*fiDAA~sHEamB+KrJCvc)B$+et<;Q4C5;8I>XxqO6gzXrmUz7@)Q)*tMdpZKDe<GfbwQ>#>2fVrdFekY>@8D@0MWY+F&aXd;6aG+GImlW3HsH55`CQEgZ@*vd9mDBDY6LYoR~8j?t@3ld~ljcq2alP1xN8z$B^sv_D*u~D?h*o}(TiyE_P3d(BRD`K_^z@)2ciCYv_*3F}1WZ0oh#V~5vWo$KUX=*96YS~SxiV-$qnG0pLQDZG?+O|oy&?v37C}jgs)Y~X*rlGQ%W+=u{SldxRQnP=%2T~QQByE+o1Oa4GK}a0E>u%5UoW%-+3doF7M4|TF&~5X(Tl<$SZ7f38DmAoJRk60gX8j|fEsAEXl-a9oSk;><wqT&mq}8@+WTw{N+IMWBN{|{&6&p&}TO`^G?$=tDXKL!iiz2K6L&ORRK1NXAnfOh9+vlgBJ{k#ulO`#Z0uwbPXi5o*V-i-2T8&Lup{o?zD8jH-v}{^UsW#SEE|SLDA~lOqwW}Lq(Xq7~YBfn48Y+xpq98R^4Pw<8wOK8&2BO%Zk~KALL8L8G=Vo1qZ4U00tku8UDeXO@YQqtc1vToB#Ame&GQlXY`9qpIWPIzRKHhl6GKkHZ#`n34LW&gHn%bfvEkMb$SxTgD<F^x0k_A!&5Fe^a!25q}'
        b'P&coPDqo5iNA0%enNll1%Q_TUr;~9uMVcdOS9a~GW@Nz<jWm%3&2wxB%{W;BjbM9VS?-k<3XAa*nNlcx2~}+<hQ?XOkL=cbvrlPISgAMhu|rxJvdi^KkBOrxDQZ325ftd_KVv!*Vk9kXwZECSX0XzYhDJ6lQo>uil8igLA`(F+!!}Jtm?dP3NQJ+tcA1U;-{ZV#G!{w|ZK5%)Wi)CwDmF;Agr-r8RBX!@OC}rs_O7B>*+WTMG-@dcrY(@5$!(HE+A7go6jn57);3EOv7|`0D`GNHqRFilqS2;Ss@SPeQATKr62+|&qBfaXEW>SMZAQtlTNP1RHVU&Dj8Iz92w2ja6j~_B2sTBrQnrnv)=OZv*|j#NB}xXS%Gr|5lN#G%tVN<JD79kPwziPM8)>C7tTGLYO)Sa-T2*08TFj(Yv8F|%ZD_{ZR9cN}Vz#4gSuJWc5Nb43V_Lv%8n&@)M#h-*n8MEJV6jB&>o6chWROr@eci?S?$sJ7(28utl%cH>YKsXJY*|Hrrs&D0w28J5XqYz9Xxc1ol1vs;MzS(B6-_AH30Nd5q7pL_W@AW^6Bg8MNEXqy)v>i~R;5Lt#Tgf$=i93#u}wCkQ4(s#s==m7izM@P5G2TjOJvMMz`w`6x0G0928@JEV=-e)s!eLKX=#$6+hc1RV$FY^+OFDCY?2v^NwRC{S84>J!9yASD%@nSx4X5BmLm*NJFUpG|9f@<OtU0Nm6C-dHWIO;Rx}Aoh)Bv|Se9*M%Gss1s>a!qHY{q5zPpoXSsO+}8xct%xAEPhVVV-eXwCjVUh<0?VWguhNhVBLjR_=6D9RcvX+!eeHZ_Q(U&n5>ZJ5wWWu{1dxfzxcXp1BfR8<(-kjXU6F%*)R)r&|~8wRnmQd%ggWs;K$Vx<(Mu$eV9*{sp67L>7SEJ3lgVyc){W>HBoT7<SsF{({ushZe|!V+6$vk4ecsi+iYre!u)?WuO!BH2c@s{+`X*@Tj2{}$=BDVkK1Nt+69ovXC1Ererjf-St{mIGQ%M#h?14ZpwVt>jqBC}SAfGfcx$#H?FmZJ?yq(Tr&kH5K<OgfTWE8EpScZYq@8{`%&MhNRdg7A-HQCMi*xDf;V@X+s4NBFzv?vnVU{<QqwdNQxp643!~CB*{Y?_1A33goLt2iGI6rG`>pdDJ_jAH|cXpv|np-jQ@Y0y@E*;QEi&Zl@>M)sVLGYv|=`9j98*#'
        b'7Rjq3YE;r%Q&~u{Mk7YnDA=u|YQ`;tGKkiU8ck|VwTo&aY-F{KM$ux8ixsHWETc7|Xl+HaHZ3KTHpLr7v{+`gOv0H)Oi8m#Ei5LDl%^FL(7zqGCfQ?T(uEY6EZL;boyfK<n+({dn@Gf@l_XdHt+xzPmP<7f!lHtyrAU!xY-uQ@wj|n=*)5fy6Npk#KW@~MGR$A~u8;{JH5O&Q*9t2Xn;6EZjbfxr{Poa=#YQT{jTQ>oDlJjAD{NTSni~I|uGJEl!zqyk2GD6ljT+dnlM`Sx%9BYNfRc!@WFjdoBq#`@GH8V?q$Md5hO%lRsI`j0teVs&OoTxgEsbQNz>{N2GGfJk&ELD4iIhnjN;XR=sF@~cnwZ97$$-vRQ$q$*87(CeYKu@}Wknyy`|9-l{=3l8gHfr81WL@NnTbYFw2W+)h^r)JEZAe+yC#6a8Imy`>gZ;_E8g9v*dtiRB8eG-W@<)PcN<L7lUSr_A-~Ubfo6omWWj*Si9<#6wZc<H8|Q9{6wGNvP&SERl8rx(=%p}dz@}8nj72EV*IkLJAx7DOi%4h39EWa_6mD(I+q&Xi*JMUg&>4`&IT5hL!ekQ(ArT~G5eSh&!lanzDKVM}f=J96Buv|wX5F>RbhT^$zI5wuEJU(w44P$zYD-CJWmo1MhRtGTcCNGM9d<h#Y~Qzc%b$;bpOyFHbcBf&n;8vG>vCm`JGFE{G$IRWDMCyckx<NuZz}pPRoJcf-I1~K*R;JfW*MU_uw=F<X_TpnO2Xf-m%sJ5%t|UuT<MajTOX0uw5^LG)4lBE+wx=EWBRak#+F(sl-7l$Qu*`M;V2_Y#$z-$nO>|ajx>w?WU!7PZeUS*WzlWXOci``$(a)P?2wHSQKm3mHPy>=|2pZIhD2h>O*1KIBS2OwQSWDMTTr9(xw4-lps_$>4^D4J0?Lviq&Uoj|5$R!Q%0LN*BfJULzeIL+jB&zlVuoc$(bosTQtQQ2+W9*pTn|Ai+&qxvX}qoX$;5>C6h^?{Wl~^V+PUkzxVuIe7;P;D>T^IV8y01Qc5r)g^O6UQHw)KO>BrN3|j>O6+~MWnHwd|T{MeQ#>|;EMU1AcWw9bySybCW8fIy>DH$qFjisnUnpvexrv14mrPZ-*C5f7fHq5gtX)3lPh%0O;6_uN15SeWWETd)SxlycWv23PNnUf~o?zYieV`f6gY7J<rElD)m?z-JN%~_OtVE(PQ'
        b'w%*DY`NeeeZF1CY7}_XEu|cUf@7-<m`}bGUyEI4x3}@lNfiQy#haAclqRJFwNES&_UA;L47DFteI$DCtjDS7vdD<gNxe|z3s$x{pZG%{8X4uJurll;TlQc3*NJcbNre-3D(X|^;$x_h7V+a;3u=iHEBsJZ|6?wa6)SQpQTfJ?#V5F)^>$u7{O!LmRNGZ0q-D9C<&`M&pN+q=-rL?x1Su-$-2^uM>g`s0pZA>Gk<4m;DR#UsFn9TU*G?7X#%W;b|l+jF<OxBW2N+pQfH6&^%ns1$}uwOg9II^NPnJA2C#zKlRiyDovT1{bO)IuhjYX*!-Vu>;<O_a3FY;6ov6HJ&|r8OfgYE7-JV6@9U=U=Gn^>%3$YH5~a8Dd06+LTb*PsHdzr6nlZHZ2w=Op0QPnSxTADMl#F0$>4U4IzqG+UqbxnpvWQ4T?=PYAlG;3r3+WCNzwsO^C^p0%R0snPQ}%LnWy;ktQhH10!Qw5=^5;nO0JzEN!wWGTDSxC8XP9Y=#(wv6N+@lx9W@NTybbkrH7=sx4s&TA56%W@$=7A-0i5l@i&tD{5sC6`8AM6f$78lPr@6W@Ac9ZCBrODJDu-hRQMnB?QJ4GDMQfBWY4Jn5r;FK*bU*V$xAhowZ*cE%@rO$a~(lyXRZyoek4LESsgfwbN~KhkW+y!wJrWmu+a;=Bv1F+d4e)<}Tt9vIs;|HbE(vU0p2RbqTWhcV9bg)Pu{>?(XR}BNW;zMv_PwjZ{%stkP|W)MS<_nKCu1B&=;lqf~1!$|SN4q@k9hY(;8JYEwfb7JTa7UR2u5ZKYJBGDW1u$VS#vCdrFo3~iDs*vL%UECRJ`rEN^q6m6(ACb70QsEuhVG+Sh-jiEM*LeW^v)vAb;``o;B*rqtj6*OvDLRehpw{xy)CA6wa$q}TiRnp`}%9CQS%`vfUrqsyMv=eQ4wB*ga);bEz&D)jCC7D|lZ5Fg^YAS<iEsR#hf;D1|qBLa137blks1sqOCTwbkiCUIqV#y|I&9Ng{tU|V#HG!3}MKsxyQAROow2^GFMsKd&TPDRDCR0JQm5SIyBvEa7ZbZodib_V4QB1O$HK+-YT4suAT8*+}5g4q<45<<;DS!biVHGmx#cxa9_1$|N*BNNSQCnkVF{rU<iyDeCwHsnK(pt0@O^G9EVziMOOr@I=D$R*BY@so>g4C6xP-_)Njk6<I)LRj>h|^j$sG4ls'
        b'B#TN?YBtFwwH0Xsi*1rqQjr!Sv~7TER9iZ9QL8}fa<K@dNT{hs!BM4&q7x<*hQ`SoZAP)JQLAiQ6|rj@Y+~AJ8v-V*RgJN=V$rKwG@#J5n`E*ZSVme%)d4mwB!Ho%ODxJNW~hWUGNTrQ6jGQ9WkRKvnHy#XrYc%WOJijldhTsOB{Z5rk)~xU@!Pg)F|^W>Yc?cEvrO44ZgHU6lN%9=QZc9O<3x;EDou%&O%^tyBEV7xHH$%EGbouQVm2g-{5oabq~=+y?z<GkNf{zErjtVh6c#P^cSO`wZAN860SvNaNYRaoB+_GIX2NMBN{t4l6Gp_0(NT*tmr0p4yWYJ)CwAtH(MDp~l@b>WXEk`pRwApRs)P}!+STc;uQ#&RW`i`78mF;eTJ}D7Q(9NIYQACE^sUHBOJh+~XU^=lZ*)Ao{GFIky>L2WS(oo;WLm5d|DGK&X(6nzrp9|SZdHcL&58moTWnQiF&e0<O{`|iY+5O`RkVX>n+Vw(S`3k~O_}y>vDO=Y+c!qSu+++Jwo#1hZzfS?dqJ!%s=E<vD7zNHMJBSt6516pfiX1}w%ZCCt=9aW-dU2^qRUsX>njH<ZPMFCV`Uku8q^V)t2Ur0*wWcrn`&&T(rv31tW;uzw#AvM+N)Y@mSk<Q4WzA+si-BkQA%ng!my?>SjA&yWq6I`9Uf_>&}l|%MG}mRh-onrY>cgQ%HCF>(W#aimS)MdShb@Diln60qS08@6&f+5!fZg(CKE(z(X~-ZGit!B(iuTPSy>v58qB1!QM3&)V;HPiD`>1()D%^NMr0L6*+|Vwq@xDL+ay{hiX|F@BnFbv7Bv-2!BS|*T9Z+uMzj&D7Q|MzfYfSDDYaw@X=KDjr42=5vPoeQ#TbUjpcyQhB@$p$X)<O~B*=xDm8q&x8<Dy*ZiO~CDzU8Yt;}kam}uCeQ50)r#@iO!HAX?9Xn?6Iij6{6nP|oHnCMdpQ)IJVc5bs(6&lvY(X|^vtW`3_nMT;E#;t`FEvQk6GMZ-FB!P=+HjNs#$wo~TFvVFCvTbBav13NEVVJa0kTMZzl3FOC8c;HcQd2=hnUUOXjiW_ZHN>N0j0v=w*%LEXZ7c;0DBEQ+Hk5W0?I^a`m2FDeOITFcrp2)(txIV(jjBr;*&@kVO$dc;MVS<)t%${>G>}^c3bdN6ZL}65DA8<LHZifSMG;w&Qecf$5@S*r(Wa4^BQdH%V2dqi'
        b')lE&SX4Jxr)CFwRpl!8_ZM8+Mjawvvh$4*u5vGkc(GphJ*!}W;**&CemejT;(UR6H6lpbVZHlx3klQw5#zHBgqGZv63n$@iZW~4bv81*N!A-J?TFGf`jI7#&MkvG$FpN_h6=<rTV->kJ+y3Jn2{EmMWk$g^t)pd4q?*8OQ()LjYOS`7i)5tQjG8kxOl<{VP|#ycjS^Xg(Mgh^)-=kYHDHLVGcwd|1}v3X60sXmSuAW8!baMS5u(;+ER<?XV!>pg4QJ=8blXKnsWGvOMX_xrF|cZlw#>DoMzvzA6-F&3L~BW^2(2cVrfD`>kfvHOO|+RH*;ve`r80)qnzo{aNGodCtj4C>H5$={A|%;WjG!wU6lAn)(`3|zs}x%rqeh}j3M7_g7}a7(mRTsRH7y%av<jNCnkbDDB_?KuP=s1249$_KY%zm2n>93OWT?i_MPpkSQY>hs*wZ6uwlgd8*DRQ=jkFsYAx&uuQz;Et)sZC&B{J3wn55b@h)5(Ntg{xGji|JdB^E12#>NoX!bvkhL9i7il&Lk1MUj|hlF2A!HY}tVX^67YQ&~3EG9xxKTPE5xiV>o!D%vW6TM{-_%Eb(<t(h!Jsx*ei!JuOxiXzQ|nl_kJl^CpQku?=2B{7slK~$I+(OH&CQyW<~)0D<GOg6z&3Qb94QEHjZbtFZBsM;wSZ6byWHZ@GB+1+k!MWa!uteDi4R9Q4?D702K3fS8fV`|1tu~@KZ#cXL4Shg5%H)J71VzOFGcW&7tO(<BiHHs;ep$SR0v20ZoMWWc&kfMxY2(}8*qShj^M1g~9EsGLGqimZI5LqKdj9D>*Yeg2(Xw+7UD1s!7jTTL@sDi?1q}YwDTM%hY1sJhKqh!%RRK&D|lx!)e)Kr=?17?+ysw)*^L8`{lL~BWfHo=IJQxzKmV^%boEXpmhNvJK7NRp(nj6y_hAZ@5EMHw}*sMazOipjQSl1kc*sMw2RC4h?>kku8jY%-|}NXlWAg<(yZSlYJL8jZ46Hj2@$v9w_svIr)sO&YXD)s)5!MT<r-V6;(LD2<G1Y|xC$B$C-sz--KB1Wcx~EheTdj2TEKNvyO~V^N5xK#gL?0k9&~8ZlZ+WX3F3i%3zeBqfa+Ak`rlvO+Ra3`tlN0xU%u#S}}oa;Pw6LQE#mk&H~zQ!HB1Opvo?nW&J{GGwWw=S)~wLW46=0YFT&Wun4a7Kv>YWtD?eXtkNF'
        b'7TC3-Wo%SbNT||_5^WY{Lb0({i8oERO|~e}vn<O|TNN6z8pS0TDon|Vq-+6}WMg8Z24Iwxkg6#pEC6g)HnDAuY-1%x*+|(+R%V(^iYcMpZjxlNY#E@*8j^)6tc5I10|ks>1|(P_XQSV|>xVt>X)p^*pCh$dCPcMmCKE;#BAO%YH&|?@GgTWUNmz<C87-*V6I&M8sM?UU8X~Eci&v)B=A&q>v9(Y|k_^mS6{57wi6V?MMI{NgDlkE$O^Qon7^v9BW-VCTZ5k|98%Eh-mO+rRVhS}Oib|7him1lXl!(|U)YBr0YSFefG9=BRGHphpNP@O1BBG#+M$}lwqZ+eP%P_2BwJ=s?D`>Gvwez~7l2dGe%*i}AF{q-^v}0?U(3?{uTbc|BZOm<4rc}x{x=q($i7GVNS`%rTD3%b@5fo}stw~ae7LdjSh_EG+GHn`7MT26=8cM~Y#870Y#U{yEvRg4DY($Z57BxXhV^qovNe0CR*)(Z{(L)qqu^L1Kqe;EphRB%`SkluhXhKR!l4uYbO|hm#)ET8PH!HJ2qQ#_ajIyCgB{oc(eXh+6VMaueC{q(DV@hI1VI+{0%%qwl=gZpi8fCPTOD{I!l9Fta#KBln)VJH>_s;8Rt21}I!vbcFySGfhNl$kvV#><c+ZNA_b(u_|pIz6^;`_UGC%Ee$91pzjoysi$g__<@?I$-#6k$e4!#ReMX^6->w`r*@8oy0$WV7dU6pN?7JoD1YEM&IF<mjQbFP(C&?Kaxv6-A)YQCV%GG^MtoyhCH6CL%Q^*s-=XGPaFk$!Q{uvSQe>MTs>t88(fv31e&uMP&;qlVdPO&9qWdZAF+MCMH=@WgtsP1RF~+8jJ+P6qzYnv1&}dckhl!tf+ydmMtt>O_K!FB$cKN7%}76+x|0?3U2i<AG7sG-&(PhrEJA)!kJ9TF(#~PG-TUGHImdO+QFL?!&a@eHZ+V;h*g=bX+pG?i(>}SD4~f8OEF3{r8Ks&HliUbYGqNV+A?B<ilVYsuv#d>YZ!{LRkBEJC9+!@(T%WG6h?|MSfZi^7AUGV!HPDE7STnbsMgV=R>qBp(<^POF-BIFYQ~_J5?YIGyrXTnZM14CnW)&Jt%}43m{=KuVusMx(Q3uBHWb9$B@z-Pl8bB$Mj&X$(=~#FD99!z3XLWU5Ho0(ak&;6OwmMb7Bv+b#kE5*lLUl{8Z4wB!i>!UQ*DCLp`wj!'
        b'R!j&qfR;AOwi<y!s*2lc&9*4p8*LiVMy;rVsMxA3Y-%csw#Lz`TLoiTG-8aJW(<+Btt64CsMKgOGG$<*jD|KMjawU7t&K!uYBj1hqSZp!!KNxUAk#HQp(AS92%}UMHH{l%QZrbyDx$Eqi3re9M$I8w(=#-ZgDN&c(prMbYfRcGO|flbMg)<F0g$X)V%jL9T0qs9rdDcY8Eb8%r80wBO<F7##TA*PtywDtswp;t#Fm1SL|C;&Vl|nmtW#p77*Qfvr4XYgFi}a0DA5tDKvYqKNu((@DTRrdO9srUEYgamAt|(LGNfjp#>S}8QED+}B4~;<YMC2Jr3ztcQe>pYY^Kp0Fr!3C8pf#BjZ~)Cv@*pEh_KC)O%~XbX)#2V8zE%K86=q@3Pzb^NdrqDjX|U|r5M{q7TB?(HBm6JR8$eMjj>c}HA!IFsM^s<R8}pFQfPw2WYEclVo5Ybw4{khr3Io(YGzmxX3c7Cglq^=iyI<E6jl|H5>k{%t+A>$lwlYvVl@^uts5HHO2tVV6(%DUXtf%~(XmF2sMxiO8&Xt}RBX{3VuYw#X=uPvA*iWM7(%9NN^GoRB3cSdXrP42px6@BSec@cEXqt+k~O5%sF|k8vSAXMB_^QE*rb+=Mp9!CQJNbTiV2XyjARWaDoHE?EDHscQ7TFpO*N4*BFa^TAPhxJv|~hI$VycashY-3K@}F!vLwverjc19G+3=AnY7s$#xTsnP$Yvi%#DJglA_dYX-#Owge<_Zts6;+D#@c&B?c)ikwzONV^u7PHY`w)DX65v8L~!2FcF#(ie}7`49H7t48thMiHHj*jMy1zwi8VlB8{|d5ul+o%Vvy7Qe~n<nvEh$B#p~%#Fnzvoz9R}qis#76wD%Kp;&6n(pIccsYb0uV9^v>0udzvL6xx-CZSEXi(;hN4APlujX;(fGS)FtF{s3hA~a(FfHfL6ieQCfY;4m>38bSDfIwlTELt=%BU=X2YKVhLTSRLW6l(@FZD@*Rs?t`NP+|!%%qc0T)nt&h8jVy?$}L8vW`Kz?s{D6t@^CF0Zo0QAGZD2Ew3?D4Lc=jlB`9S9nV~iajKe047}l6V0T{)ZNusoxM!=0}jL1f5mSm<$GL2}$QWnXuG>lUjW{U_uyIiKCNLgbtlq59@Sxp4>+%=UL${+vx)56%bGOSvl+Y)U>6c&>c3`G?dQ!*@xDMgx=BVyYlGEtH&V%k!O'
        b'h_Nw^g$!m0ivYhpz4hOJU(de%*3xZKRBd3B2BM=QG|00u0cDnjk)o2=%+oZQOEQZjXv#pq!(}#@i&-f$G-LxN%q=lZ15qMO(iw!3g1{h@%nTGW1Z|0^GLUGKBTX_CV;e@K&1O-p3S!htB9fC)v29};L`fFWv29Vdtjf(M(hEUW*(TCjOhHj?px7!jn9!Ofl8Gf5RZPjEWeF8cR*X|Mjadj0Hq%V8nAIAjrkW#A(hZSIWh|0tHpr7xNo=ZQ#0Eq%#=w+GNs2Z!YBEu@hQyRcHIjluV#7-!L_$GGg@l<#Qz=EEOGYh?8)H$8jZ%`7zWU`w1qhgs*wKLy+Qzb&#S}L<(;}Ey2^vZXZEUnvm68!#OZdr9P(wP&f{YeP7{V-s%4t$-6sZkjO^q<Hl$2P&rpZ_6`Skf;10<4WTLlEnNo6S^q?HLXP*lXN7P8ie(#53PD@{@vq}nzuB#6z8h^Y~ZBuY&z|9#`<yB=90n|U_3N*ZO#x-|(HWhRfGKg{Di<fl~h;Gm4lD!~%6v`AJ6j2*b;YB2#Kkpl$w{`xd~y#oB3e=PsTzW3>2G%=g~U)q~BUO!!5+suqQVcGY;F?FjfSsePwi@HUYKxt_!YfP~+D@LZ#n!;HrM5zIqO&F76io(S~q{`8wQLIAHcXYBz5mwQ*jZju<&9aSK6<Z<|vY3idD6|_?8yduHY(=aUsAjQRN~2LyXsZ?^lBkLegKZUzTO?6Jw3}k1Mzk_Z7^xybsg@RNV3sweOJRzVoV#U+V@YTmOl2EIMl_Z!@vEg2iA*T08V1CbD;r@8M$C;GFk=)+2_%%>?jnV%0hFR7(J3O4NNJ=tjcpoAq|r%Wh$sv7nKC3q(+W%@T=mR6-l-W;`lH}=DMrlKw^T9;2bmC2@31s$m#+1l2Rq}v=sEh%LTjC16^ucYh_Z;WURwF?MW~ulG+~oXDY4~pPx0;Ox4rL*#bWc0N0X#;T%uWmG*n1XO5*ok-n*AVimMqT?{Vj@XE$SgP~Np7Wua4(obYiQ9~sc21~h7}&|`I?I9;aOtT(HT3~>{UdCS4z>DvozUm{SpVoV?~WCf98Z`K$(Xbg8}zsDYtlq+h@m9eU!T0SdoMo6kl8VyvLOpvX%lG)Sp$CiJsI)K_zw3(VH#7SyQ&5R{5ixEk$lCG3B{XS2hHEwA!qDUZ6ie-$X)J&p`l_iMDfu>9{N+~;aPPzE+d)~M=y4+&S'
        b'_iefxV$7PtG7LaQ5K%-}MfSeh^L$Ogf~ygB$$fXXU0V&k-FK{HH*AKGsn)Xr9@{Z3^9;qj!181Y6(vX_W`#s;sJ1n1Yiy-NZ4`}~+K8-Z#)*nlQIN!J#?3aCWj2~HTEUq~5*u15QfV6!Vz$Xu6`E}nSk^INBt#`OsEcAYqSH-mYQ$pNlG>7^YKuuGsgi8W$)PEMRf$UyHrbK_wv1~OVGU8VY;8rTlWS<TqP3)=W+>XmqZuk?XtA{#O(nE#MOrLd7RI)Tl47+M#x{+NRG8YtY;6>j1to&fpeWd*1vRm#)LIOfVxVR;Q7G9ZqZ(-;wvxq6&7>PrSvJPBl@n=A1sW){RBTldh}Dp)D9KStw3@XDW~{|xv0Euxf{57KEfy<A0-}r<(Xvu)CT80esI_Ai5wujBN||EJNwpR#N{G=?TO^S|38O@$iAaXVOB94l3|K@{2#RG8vl%kfY67zgqeV+5O#?`#QX?@bN@X)?DnQyvOqGDCnqrG)trcRn8!cub7ArEbRxDCvt4SMJtZgQPFvV2{uti0S8zPZOQL;u@38cm;nka<YV#vuwELnvaOJgF5XvP_uNRZNFT1^{LTM)4su^J_sX|R+OjHJj~0X1ULqS(=mYbk2hF{-4t#;Z_NY-<u?pfXs}Y9naWMkEmotQy9ZCdxFV3pFfgh_Y>BF|ny6v9MbsHeWjJGHc75V@$0ZGYphau}wBDqQ=@y8A_7FHUnaqRE4x{({;%^T`rC{T_a*@(rsy6<5Nb_Gify%qbAlfD592YAc&h&AXH-16d=@NY*`?trW9GWO{ElylVfQ?GfJe%R9hItOG^^iD9XicO-jV01}!4RMwE(;EY>Zuv9xFrEEp)pH5#U^h{9V^!!$I~Dosgf#AYS2iX&hXDJ8T?tXQNXVT`iLGC++cUE1k^3Nc7Ug#wsFYh-0mOGHg7K_b>NXr!@F%F@Qtj3gFHHHv9`y1A%xT*j4SCTFYzQP9sqV7p2xE{vuyNZxIB_q*@*@2sR)lA@z(Hr8n<WVI_9MW`D#rX@pZQqo$OX38YlDI$!N7E-9wYSFf_qP8^}D#f6prH0g#YMVu|TPWEk)uN58YS`G(NLo`Gv=UjONJ|Z7U^OZmO&V;-#fB)fi)hi4NoH0}5knzTqQwa{Ci&aGd*0>FQFPbSJ>q#4PQvL&=epk;;T~03T{Of0e>@j@+W~^aZJ?sCV74^UQ#O^1D2!dz'
        b'b10;i%3?8zIdOs}lw7Wj`0kQ4-?wncnKMaNB?W(9e!UT^@9(|l+_5o8LTFamTDDVGmL;gh(q?HaShPuEO`=OB0kIVr#f_54x7)3$G*g#RZ4BF3+eWC=Kru98#a5JLj98>fvuQ|LWoFH!Z6r*HQe}*iQClUbEf&GDTTIr*#2B?k)XiEe8zE~(*3qpREfmT$3@a5ytzfljHpYW&ZDNZXSi~iy+LI+{+hY`H)J7{9v1pW}Dm5jwnT?8#nG|T4Qz(p?fg?*3A)8E^$lFwjq$2`KWYSVbQz)WHTNa|mh&Gr(v}%iEV%iOeRH!tPCYqZhG&YMPMrK;YSk+@uwHCCZS!H4&Ws+7YG8UR*6A4A7QjCbvY7=cCA}u7?#ac)(mZM@SjTMZPVq_@VA*@C=p@pU~GR+%O8Z??_05yowQ5poXsI`rnl@e15ESdtwiy1H`(P=CgGKOqWv7|AI(O3y75ivyt5Sqml7~4jgYYAA%Q52D}mRQh9vQeUql9Eb|prI0tF78QU$*h!RL=za+Hlt<{v>O_fzMXHUDi$jwL5y0BjkGZ}QLN2d6Ee!A(QQm5%4}_^q9|I8Cc%;<%(FDu%2qZsNsVTS6fu%bl&LAG##yW@7=Vn$8paq@l*>djOxY<)LrsmEO(lrML{W_;F-)=&r4^MmLP}}|YO)b2vTYcn8KpE!36YY8WLThyW=b0tB_d4F7Lv%LSg$tRUpnD7UsIW(fQlGKDA+NmqXwXY#7JpM$)toVMu?!sr8SIJLmN?|2^f*6*a;(O)MD0!Nfc{rYnw%JHA$L58KWzj>}atpvwx-8rbe-~zLu}z^R~AbBBal*>MAnIYbqLL8WvbukdmA8&OFya+s@?^Qdto;|0{7sDN!a%6&5N=O;K!E)?kH3l-n@2Hi?2o8bXnwMvZ|D5>blG+hW@mG#V@sTNbFQENoW9l@Wy+Oe<|!Sleq6i(?fUfTkf)v13KCSlcreG?hU{qK%>;BGg+Y6&occf-$2BV92P=HicFzQ6!9-G*a6#)flpxmJum4BTbZvBFRHhL~SjLMzm@yMyRONY-1TssW7C?G|4Gw$)-#owH64lOwk3SER7~jC|PDRH89fwi54i5n8{70A_&A#iz7zGstF`SvJq(j)<4UtGb%{I49$k7k&Q8ZE{U*0M3MwjVircTBxGWlP^A>521qg`X^JUKttQ23^zD{b4XC!ss6>*sD#neii&)w#'
        b'L~ACaYHcK&OEnb5Vp|dlHAtG0Ok~uB5KKuJ&}3|hP;EsjMj}i=v7}`%C5RLgG*XobOYg31QkzByH5w*lie%ZPDlm*?8qtJ}f)p_{(w1VDWhEAwhDeGN5LA#_BqbTK1{lyplB|}&YeuYS+ALB?&9f;&CShcwNTkwIMM;|hhNVQxYKs{nAgDzEiG~X-gwa(IqSi2K0+OOi6wySKm9iGv1e;4KOeDkqI^#l!G(}jD$dUmTWu(R_6(XW2g9T`e5sZ=>K}IMrS~imwjS*z2G)Qd7q_J#CiyD(ArkceGrWz0+Ca=wxL~9yBb(@k>U}8ayCf%JC6GqWO#bVM(vrL3EGG#E#lT;Sh=ADMaStio9TPnXX9b*(oGFuO9&b9>_qgK{2v9*(J4H9N7%vm!YOf!~cFcnrxux4giGGw(cpFQQ-x@zXF6|QQHkukQhMX^^ap-U!`F-(}nrc6nuik#$vnpRUuWl!aDEtJNqZRyRD=Gxt*O6{!>?H6clQme9UvW=)##>E+!rlTcpTcuHJNwm$a8rsGLHe_n7XxkRFXwqcT7}{uU6l|5Yh_<$>G$dPNTH1!wG<C+ee*Ie4EJoF~D-|0C)xFe$tQ2CSF|sL_w&7<*vSCb2UnwkLno0@-G?Y|SVTGnnFFBm+I}}l?rvH=66`LB>OIRhewo2MdX$7!bD`Kl<CdSEa6m4lOtR!u1v{kPyT_D?9AxxP|efHwgY?j+^rncOY+M-QKqcOR1>2{>7rq1l_S}7N|T4>*Fa%viR+x$i|%Q1>JklJDusw|*dqFH48t2#EO#woKsoZfd?l%bw?WTwW8V6*eqyDBO1U&<a>%R^QhR@su;Q5A|ZTB_E^?8hciQY#nfaS4>y`0m=KS}n3OSR{nmF{Fu@kxVk8$*CB&6AVnVXhy3MjU{h(;@DzRdCJfkG|8ql7^K9h1~FI3ZfK&&SraTaO`<f&i6-vlGiwDFESm~cOG<uK`S(wEYa5rv>(h}&Yu>wWDuh!^r7$xVv01ZC-E@&?+d6K=CFZv*(JYlFl*YtSXytC-w{60)jVxu9(rQC<siR0@k|GP^ZPc|aHqwMMBPY(fSY(AIvGM#o(NReZpvhEQd~24GHYt`BmpF7f8>())!n1U>%Au@jZ52m2SU#HEkrYKape`_2g`q_hye?hhWn#i-s$!w4?%uRv>s#K>etY3T1|q=sWlu>bd2fB|S?ZIfL#-M**BA(_'
        b'wu;PX;q9YSQAht9jHs-h=~+r8B2r`#|3CNFw|DpJw#ym|_J4<!DA8mhn8l*w?LGC3Vu+fh5Cxu?1&j*Hkr8ELwP`l8Au^xe@tGAw5(+{HAQ3XcPO!XWpA3d-+VtealUY%a5n>M89@<S8^)Fb8O|xmD#-<gaMhSyP#>|Ut_U6nrpw*3qHa<JetESRu`|i}GuvhfLSb~7DQHBpWhDn+UaXUcnW@s;T3U5B2R+vLwV}P8=m5-KsVZ-&z;|osQF_j`wr_)eX`ttL{k}jM7m>xl@nwb9kvWi#boU*W@LPz?J?tflxUc0GaS^4Xfvh~}vnhg|;#)PU97Wm~BjinED+ZzdiX0DZT#z{0%GVbbc*K(qytNu3SgIKYlr}<ZA|E<{8z)2{RNQ3@=Uf)me@3+}Bnkdm?j8a)JYFJ|>qJd#ii$Nk~`t5XyA(a@U#GI~QPFru&iJv;`#PiMV!sbU#9_@6}Ou$#{)zYdW3mS|?DYneD?RWTk{=Rp`d;&72i6j&W)sU<O(n^$;b)PJTL+*!Vk`{?3g86q_yYJU*qBSCort_vMHu_ylH?F!Zkr0$c6+C5Fboaa#A5Xw+<Oi-MVyFs>5n=eDD2IpdyX$*N`#t|Yj&F&(%q#7;-#DIX_uqLvBkbA!y8kUl=XU+vl_|7s47SCi0@8zNEA+eMu9828#o%4@<oOTU8wc9x#@WlOGmgM@VT_p5;RRr^hj{|Y@V0=R9i8{1<urVLzs!W=B<&Sx<&t7&Ugi8~$YTplo0B6~`>%$tHOSlX{Cd63cg4X9nAr<X(>kF<6|}L62p>IRkoqjARHzSBE77U}ij%uT=%rXJo0@m8WZCM&SYPv)1_`XEwZ68Wej9<oH^L%M$F>^dF8r{&Yx>m&2rMxbt%&@$f&9ux-clc4=iYhAJ4EX>u2WZLVf^^Xt(_Pgm<k@j^{FuVrx~mM=V|A~?Ci`sNIEHPCfSoTBwiN36rD#I*HqP);3#94d;Cq)zNwuDw)g2ik5*1@htGX+oY-Dn+F@u!NTe13vfnVM8EmvHhwtw@_}(HbAfh6j(uqn``Ew52hvMI3bcauSq0~VXY8)$JgE%Xix<_Ap)b~xYJyVOD$ZZ2U{ai&h-+Z{keca0e<Nq=mgQevS#8uFN>|DT4LSJ0X8X|`BW=aTxB9_wtR|;H{ErvB>OB%GkW|`sh^7pJN8HC9J|Bgny?K3n6mL-#0{kkbX%DWyi'
        b';Q!1ul|#mZAauhMNg?Z2X)7kuQ{K$Ps|K=?mQm9zP*8B8?Mw_RYcL&Y(M(Z=p;cnWDhdik5!Ho;5`%7GbN=Omx~IlDGAx+NcV;qmXik_40>j-f!1S30WGPUuP7bYvQ%tDY62**%@%c;-F~e9PgD8G975%?&BMq)C2O7ouw8|7uO?~q*BNZT^oU<&a#3y+KR6!9QekG!a_mwJ!db7t71_H<G{}^ouXh>{PhqH<CY$lSSyI<Ayx8otOXH>9b52n4PLM#y?!9|}a6#qQH$G2?85TU)B{I(zUH@3u|@*G&o*sYiO$M<LdQS0}$XDL64%1oq|y>}XycKi11MkJ*ZH^u+N&$Ob)lvlcO14|ZtGPlZKHHY_gC6<yUq|#1%@29rky}3ZkLlPL6tEy?nZ6Ww&!jeHq#5ewy1Th8T0a!nN*kGEsO^niPJ=Jr5TZu--{4>8k+{qu+x@j9E)Y8~d;cmL$)J%&160j8Ss|?E|sXm4k1%fe2Z}TNcD7r(LJ20(k#z6~c#K<?rzTQ#!?xsF<$Qo!0lIgo7*&wO-{{7^d|9s2{j7Bdlix*-Z-D?&`EMg<DRFxt{5>5T}(@3T?UwK`Y-^X!i)gtQct$$7BrTlTXQZ(ml6(wRP((R@;ie1&)Q{7yYXxTOkC5?t@NRzXsQiacx$z|r+u9YHeYDkz8DH%x`%z|jzQmws#*4l+)wFPaIYHb@-T8nON-(9PcCb1jKbk*g#CPJeA*EROsvrT<A<r32o8ZosfS9QY@sYQ&a+Qe*{M9%Ie(lSl8Y}G`aF`Z=EqeZJTV_6c0ESgI#Sfe#4P_2m#N@~MxO@Ui%+gC?QDWzD`BuZq+MzV^eGOVasZ3w%UN%!APyjC=dW^3KHwaZww7SzJWOxeg##lCjjRF>L?qae&um(tr@*s*_(?P9T#h{>iCO47XFr<dW=t}LpA+LlVeW{GT}TRrXx7*-iUi~PGZd1p>A4;Xowgew9m2rN)y3RF~9+x9zYG*8>M&wG-swo@-VJ4`hN3|4iv=%&@Pdu%$*oj6LRt-bEns(@4!ilD~>EV+7gG8n-=YnRB`$6c~bnvG4QDzt?Q_nE?=rdrmkR<ac)nMtD3QJ{jVXv`G|w5l{@lM+#sX3=RMUAZn@v22vhv7*$L(nTi5H9-jpBQqqKN@|OB_uF{WNNN&9(-vAyV{DmD=Nb9O3e}R)Yg0v75`2}#5^W~bYGp)N*rN&W'
        b'yRY=$9&f*KippscH8RpnR@+*Qw%J2jh}wl#(IWPwY@&8mvM9EIt(3M(wn$N#DmFD@hKnYvSXi|z*{Zds((Kreyo=Lnsez*`nWhybUEOV+-8G{HFxyt!El>`fB{rzGNNkZy+NnEH8$_h_lsh7uRVLGDNXbz)w${-QskB9{1#1;-k+n^>h^ESrNH$R<wUb4XV8+(bSxY7~NLs9FqA9Q|Y}itbg=TNJXl-pq)8D^WlnPBKq)jAKJGz@oV5V)fn>I+M)HVvuirKSbMFx{KY{pP1Q#LkMlWMJs%+Xb}7R6ySYa3Bp8v>@)TU!>=7TX(Y)r!@lWVDP%MGFeUDX{;ko7)~n*^1k3nwXYq%%e491hx!IHd6qml^L}#Ev>e}ZA7hTmZr?#U!E$S+O{KElwyMxqa;je`nA@TGgYvgL`{^~s?oKzA{vuXwWb=;v5mE&)#cJ8O)0dNwQYrLt+3QFEwZ*qX=p7Jks6dBl&Bf1D@C^0trSrk8wP|nszSwMCeawsYa3#XQBkpt0Y$KzCMrtFP(_3yetP7K0#e&)Y@(U5S+=agjV#*JW+_s}X(_FZqiQJIYD;5Up$kcEQefL{7O`44HEtNSqO4IOk_echqOwL(Wu{FiqhUxASV?L`#Q=>YB-ukFNCGvaiV8Ad#W1uQQpEdq$x%_G6e;HHv=r{Gt!`9Vk{xAswkEYzu-a_ci6%u-$xR_7(%Q|fhSaES1e;Jct*qEPyI@mbYHVY|Ht5-u+g2GZu@PEI*sP;TvbMv{;j*ZsX*DXDwKOAOrkG~2D7CBi-AviD0-H+Op)b8lrK{k%p(tokBTL=dsI@EWxwbHC-E&CEv44Gb#EDZx5Z@j3+UcfqlL%(E>@B-{xtd;dVlbEW*F37?l9XnKM1YG4<^CoxW^uJJVj~0rgEOY@!+m{fIkM1WNNX7>HZ{uPZ|-wpF|YdMkB-R#8zB94dB1Ds=*-ln#+Bvq<g8I9_q)<8>vl11+x|BPLKIB#oJ@-bYM0@=ur6pWttO{8)=hb8qE-b(XDC>R$q`&JeY)=Ih(d~MmCn~(zq!}v>g&l|yQeWBqa^;ju$6uFyBK1|3cfjG5&3&24X0*N*IC28vnmgmW(-w``mpJ=RTNny4U=Om%)>~btJccW!Yfq0rngW;@R1&DT_z;bB1UQ~%%<8Zl-k9%ATdjRmbsu*VQmyz#lL>HX*MY>lGxEAQ5M89v2A}2&5~L?'
        b'{=0YkalNremn>2ws!jg-?JUCpY*<1|Ye}Eaaw^udX4;xnjr$Fqgtj&nHj`m(LfVyOwXtcLkx{n6Qee!IBCV-5%vKqSr4m3kjcN;Nv_)G%Yz>->6vb0AvQpKGi$tPqn-s)^(`J$?WSdcGv6d;5Qqi`ORkZ_YHWO-AwKgKzHpOgch{aoEt&OTIR++UDfteCL+OC^Wt(B6jEjM;@neyCmWn%_25?Yor+KO32DTW4`3!0;VSXUVy7yfHqIyUv!3HqgE)N8ljocGz(*2T`_MMb(hH@w$LiZ(UPa+5=Bn=;r^A3f^!V$rdvp$I=+<>b^QDVaiQG)bXkpsZ+X2^x}<DA;2$n-Gkc*)=Aqu_F=6*Gf{kxgcDe?bjz*=+>}HXm@98LbuM{y}J4C#f1_ynPoT5=^xw7v5-zAw!o<sVq;jMf|D{wy5b{dFX40sZIe-Kp&=|FX_2HXkWjX^m-d@X5-cafVuG`jq9||5_q$^m3J}Q?C~NC=x@64{cW#=wlA?q7?MODy!;K6WIWIuP^hIYHorrL1!ykTT8n!Mq0ah$A31cA`HLhz{^xkV;b9Z!wnTm~cI$xcRn^IEK^P8frWdL-pne(fO1~y{L?{==MTU*;4miFjcln*Q%s93bkWTeVil+6uC@A>xp{M=LvC5uPry2RF&$)jk=SjNf`NK!DiHpxj!Jmm&enMBv8M_tg+#>_@cQBa8sWqU){D0#lRxSAD<TjkRXRb?p=nN1`sAD-lhrg_BFq(n#b=*XrrjVz+lejDe#?v#;CmLl}I47LJ|bCoj0oZ_`A%ShyM9Xdta<hD>06}GTOFV9*vq!lrpxF?Nr)LThR(3PUlGep||J^VdMlEiQJtCZ4$MrcMeep{)GQVB{@nW+fapT{ohkn@2}L1K+bzhA$%vuztHZ`-;|77AIhq(c7OX4$3tu9b^(pH16-IoC97GHfC!m44fDnoRc2S}dQu@5_>B)TQ~}fYw@RG0z(jN46bwbEAgfkL|;;H854N2vQ>uwyaXph^y&tUfXoEwGx<nXI*C-N-9eca=S3f<<gO)5+KmgWNqu+tJ6@CWKn!>GM|RTSY--n<B&*-9yDVh$itzh%Tg$;79%fIF*KMa%xO`uW-9&{WQtSk=X#{r*odQjcY8M-HN+DP{CCsQ5&3h=rXqdN;!ibqY*9u;P-p7Wr9)|?%hQ<|KP?6!wjNqc870dx6h<)CF!kLATj_L-'
        b'eEIKA<8q_Bq9lU6z3!r-n1+%pNsG(+_kDLppE@^k?AOlY`h%?|zIJp;TNG_f$!vz$nX$E<)wyP-GHgp`&1p7b)K)N+Ge+3u(xlrVV{Dd+E&HyML7HK#rJ0Z^B2j1=sw808DN1W0^4D~?z1vb)yzZndBCVf&_3y3iTSVBaXunvavQVv}*Z6B!OG;`nh$&DNnX+p#nuw|`vTD$z3pKT{ZDwN2HB}^=TCq}JJDMMlSG=2HFd#)FBx_*71|_$vd%D1|V4{++oe7R7GFARR35qHsA<A>td%95wz{6@s=dQ$2-Ncnh#$^RTjj1%q+5=)DNXernjjJk}l!IkvHkLNZ1+_-VR?4cZ&}~AtN;6dzEviLJYC*M0o~FRgw#F+nB&Nw_maMFv+@_#b+hEjel$C9y)fE{uOj#BzQ&z1(WY$lAJ3Gy}P4d~zH4U*QtjtA>B$kmXC%od?Bx<muWnzrhOH*k@G;M|R*6rkJY}l5>O{-cZY)Nf=)aP~9o!##3V9bWf4TTEW+i5m1Q)Vp@WSH8<)}dvXn<l8lYeq?y{J4<JOaHFz8x-4WKQ1d~8b-#Z+gimhw`03*rlV|SHf*S@RBfUy_S~v8g=1|Nwkt-~G>2y^Jmi@_`|kSdU1TFOWZGmTl59VZet%y1UrXJ%1y(T`5ksn1yZzMGKt^`aiv>ve$0eeWlD4(4IONdP7W{X6xXT+hMxTYuz4dza|Blp21k}-tufpRU`1jVkvZ^!nafUoal!z#-^peBqYAYVo#uYIHKi;k#>VLZa?4+N|MiGKEOv+?hNT}2_LK_d~w;A2}ZR<btxG0bqM3zlSVy*mlR2yHq`!<$;ah{`PHj<ReG)9SAB#Q=qJ6)_y!qJkdO=fJS#wcQxQD{+HQnsesZS$Oe9oi+Z8_hGKf-GXlXtLI{)oiArEJ^;CZ(Fi$#5N$Arb8MsiSxLMWkWVnC4L*2iz7x?z5DuU+XAD}Y*AKjyv$olf};fl6>Tb$O*Yt|poUQQNOtN(o8ziERra-SOEO6A+}PIFmfWU=B`C)G?lVL(5gYN>KhNK<3sT;dxokkFwuICukGEwlO<AR}MIigTab*otD6VUki$!Nj>6FWztZB60Pc`O+$8w5nrapS=^xA3~Q~a*kGFXh#S%WAwN|72&h|#o+b6qi{Mp{b-jiAP|OhFP_X{a@d`tLP+fAg+NAdB#YP*^F`Sg~K8TsrliIxq2+4(y{4'
        b'MibY+>({M>ILIgpu>ewrU*nB(si{oTQ71k8_P@3JD}A*T7Fig->vE}Q=l9L#v01&pRyWU1GO(qsEkP}!CX!Yhjv{^^AK%L4O8l<X|Hin<iAsZ5Gd<TZlj7W<+Kp0F$jtrK?{Tphr{8OzpWmy?Blx9}O}l1(bpJD2u$5q<s{m41+Du7kM97suOvxR8sC|liF{OmIt6Cv~q(MrJB#AI-sAywfUBgY9OB)mzP{?IM6sBc}|8Ac<vJhygeYz@2j9zl(?(Oe&*LJrVA~7KYQ5crRBSumaBL7Qtzqc}JwJAl4G&D(*34sW%Zl#bD7}U%N#w!*nG{}kmE~}K+=l1pMGR+Ul<kHyLDj2{kM2L&I|ETj)By0J(O`9Zagw)b0M6c6s`mQ-^D#`VdPS%LOV~@OlSBAcJv~m8IY9l2-7teZ)jTzl^qK)Rb$$verr|Y>JVzRNTR@=k5{GHJ5a(wLQTS-%4CfJP@ECiC&Y)rJ8XtqtctCq19RZ_)lWn(gcQyG+OtlKpOF%nsU|1Gt-VANDZ7y5F915s2`HcRXC+jx;?%>q>_Nm*Ev2%BY~rpxWjre!f(Y@;fHwPqHrNo`463QE>g8%i4r8pTSjsur@XX){v|wHQ&WP_4BMBU1oUjLOC>RH|7^6lyDCxBF`7OpMD47w+vTuj9EI+eX#2MgEuW@r?xupueu%E%xPpdbuRhGaDs+s`$JOmR1cW!3@;X=XU;`?z)s$-Q3$2l{To@D%zIYL`{fng%L@sZ?@Z(q_ol&X())%q)cUyV6kns#@Iyyii;AnV=O+J@b#>dQ35F#f<D$2V2GiyUu|@d&8A4vlPOVeIsRNRCjB}|IoI*;c#}!|_k8Wj6sMeaX>D5y%T98|i4$1X)-7#~w$xgbZ5vQ+RcsqgzH_!MwvD{4T`DQR>bjFmG@xYnU;FCcmAthSX_i#VT1C!hf6nC8R!Gq+Je#eQZTM~4QrWQXzh!xdG|`eR7N%=6MHF7{Ei#PFwi2<dWW{%ECBjK>tfGR!6Vpkum4b+6g;}oF?U1HWT1nm6N;H(f-K?J)xfKqnRR%&JsR3Xr(WYu<4JDbQSu7Y*vRX1}H80u6D~5hL==?g3sVOlbDib2hC9YRy(QGo=gCGc)Frj4FS&YpRiZqcVGZRUYgGxdv7W$iRNftDV-E&XV=c}TiF*KFFCS)r`Vp?g2EK~Js`yAJTkDYE~@2=968cb}VL^k{G'
        b'rVM|c>*;euPnFuaCKu<t@R;2-+AXNoD^hJK7RCOixN92;C6ig1W|<m|Q!8Syrcz9{u~xUsZr0dKGaG*EnK8DDS}YZ;6<<H9?Y)*^V^M8ljaJd0eO1{ZY@=c;Vp~X>#xqi|Y67!1DzMFxY-McHDUBmj8ELXfCwE&&+x6W9wXK!5X=<w3d(KMLq9}czvG>;I+fk-2?jq&W7*>dV^~>pec{J9tM&;RS8&a0N+<iL0F5Z3Xq|vLh0EDR|0YFezZMITd2(U^;t3+0|NDWvhq`mv&#zaV)7Aq!}l*<T&vjLJjuC|1#NRmyBw#jc}ZMtGv-Ns3?B;U5p(_+yP`fbg=n|C){)wyW4Hro|fH%$P{n^?9rHDw+{rbNXg$|6w(f_i1IKf0Khlvt`mgD9Yj8P&1<r0WY2B9K|60;p_YR=3-PO`0N?`P{ZmrA3XAGMJ@A!$`)|Y8Ysgvo_zZu8jKYrjpWMZbqo8HK1rU_PVB%JDa<k*`5fN^RuR+ibYiZSM>64>8r6fy5=k~VyMDWd*^MvOK7YtqJ*cq-5EimOlD;XeLu&#O(bC&P}g^0q{AWhy2Du|8zve{B9z%97B!+qB+FO(rT3oAU_&&t{yV6dWco$WqKgzZw%ID7G}vP_n$@*N!r2XIZAoogC4wu;>9LJy+KXSamfL>Oj)tiznnP;F6}A#KD>G>^l)+nJX_UsTY|}7Jw$%w$(z`Q!U9Ch<cPwDFC-2v2+P!XqwQaIOTNaq6Btv6Z$zx0BJFatIv-Vrm+A*{eSvF9qlL~$oxQLTuTUs!YYAqOyrBNi7B!0Vp@p)VFx>o;fw<$I@kgqpW+0}%?GPH{&qh{Z~^Y0>y^66G7gq5RcujjjR-A#%#8r<q>1uYF0#j`S^jOx%A(ioVcvI98#hkDzjZ3-(kER@1DKaY2;SW3CBlA0qLO>=U^Yul@&kouS5Utc>>MS@EF_dzBjXo(pVW?jzyCG8s{TE@|etXjdgBW*>YCe^aFzVoe6Ha0C|V_Hm;DN4+>K6b}smSui>m;V;!wu*~mL}D#tOcEfnOstub$}~jElQnJoZ0KL_n>$UZBky*%`FXal3f$>QK}OXYigjh{+Jwbmuvr0z#;y`cj3ot;5}JKEwbH&%FxfVyO@x^wsYw65ZkSD}464Ca)LEi_TcG^ziGSMa`tE@yl4UYdT8&_X;<*(K=Sf+l^>*b{ZKAa%p*1sD+eN6=Xsb$M'
        b'l+-4)!64d@*v8f@Y^5ccP*_SH?iizJ2RBdRbVX8I7_cTyMJbJ_tuq+L#`|>E?(0mWAs|6iei|zIY!8c1qR<vk7zJSDL28Q>N^D}rqQ$iu*iE9up}y<8VzxlB`RlYsN&K#U)3h?A*8eTG;2VEEy3tmUwvwTnVv8CJe-2-#G@+(V3`UYeVljxtq>tTQDK^{n+>5??^2IX2WQj8J`R<x2^6Pb)NTAZ1$rfhTzMLt!xP=oDxprwaLL2^fYeYdt!c=2#HyiD9b=OTqn+331QWHpGvnxII>hi2_PL_?0qL7WE#i=iy+Maebji*n?t8z4KV@0Z4-E#fcESS{IQHl!k+@mGk+Zsb$;kH7?vdK+8on9NIG&VL#f|iYdRF>E%h)We0N|Ns8QbbWySduJT_iLM5-FAa$*)fVW8$}VTVu((dN|AVw+fqzP1&2;DV;~y@GNo%pY%P;oS*4|FDw!6MM1=_q8&)F5+Z2{GZIe`KMBZ(3wHny932M-7rfgBD&}l4|QnX`hBxPW-*+!J5Sgo>HD3c9T%36xjM4Fkjn<gSQq)o9(V#!TJW|KxNNu>gdCTP?#6w-v2m?xbUBU2KvYBg(WHZqHAG@`bq(`bg(Y}myzTQ;l}g<`Uqts5j%B2dW@O=}j~3{X>0R?@{{v9%>OD`=}2gHdSK+AH$a(`t(vt7xDij9VJbvW-=Ql!%Hglqv&ew1Ar>tZY$hR@%`T#jzzdt7w^xjfQ5*ZCR|gQdnA{w5vr%sH|H?w$YN&wj&!#EjFZ!ERZc4jjcw>QzFcY)RCmIN>s@sWZIJW+@>0tVlrh2i&B#+3N>s~3anPxR$(oGkk}2Pt*dI-O`2rdwo4)_DAe0i8YUF9LfbW#v2C+pu*GDwSj4j}vPp_sGO?8<gKHaN+Z9nJqgJtPnOcE0jBOiZRkD`LWidpyWo(uunMw*I+a#<jWip0S7_zl#wl+z#L=BYKpsdAVQq8hWsMyL9%`D48#fZk+WY)1(DNJQ-L{>DKu~o4^%qU7ESxl|5XpB}XX4);ZTN;9yTN2ugrr0Qu876H_l+4AYnzJhvsMyq0QKM5aWQtN5VwtjSRhG)ivq2=7k*7ymLdlj(QK~lDO}0?kTS-ld+Y|~UO|e;`)Wb><sH8M(V>FF}BQr@@*sNHDl8looCSqjDBWqIBjMZBr*-@;k8M88(wkac0Vk{M@nK6rORWL;aG{m;CScX_Fu@z%&'
        b'X(HIFi<PUgwwY+zHi|ZBtXVCTOA%rvrERq=O2o3uVx=;M8d0)XO(>L@s~JmetZf#?s*<)%8)#xm7&Rgd652}=XqB?Et45@a7%HIE8WhPSnj$bnWZ6ltjmb>HDPXoVsj7`LQMNUzHIqiHVyhZ9!kQ>4k|K&@H73MRw$m-B+gXvB5>RGT*+h*%n?}W9w3`Z{ETF5+(%NZ@DQPn#R7i})pwcoF(u+!M87+b;#kP&2l1VL%7EMVrGTAB>i8s!-8H$V{NmNOSWSb<AhO;Ers0x}DsK#lrlFXJ=6s&9p5{-<ds#u`d$W)n)HZo+Ai7gf@A+ky&vk@|ih+>IjM#f7bWSeCXSvF-Qi$SPhEJ-5C2_P7<B(bKGNNq40ZGgrZqBd!nY-<+QHG>;sY^5<xl0~+r#Iq8uf|4}0H8u*^t*JvAF;SVcQkjOL+7n@G8x$!kZE7X6Y%5Kw#EKg$P|D4g$Vl5O6w=#j6^5o$NsP&*25D@i8dA{}P)W9}nYFF8BBK~q8M2!hL7E|}RWPd6w5BUq*w&_ONo{PHs%aZBD5ElxESd^SCZR18BT=d~Sk)G`Dl}+|SuL?@HVTL_Q6wR(Y=xlID>Y+Tl51>GR?69FEQ@I^jMgU6Y)zFy%xp!W8W}NBtp$QK&9Yl2+RQUU5Y3cIwHnc+Di+Zhq>YT3rAE<;jkYQ%D9lN#8)-3VjawC)6e*}AQi6n%5^QTJwNqg$YBs5|EL&)-YKR$`q}8KJ+KQ#LscaU~i)1#HHI=Nk6<MVVVGXvc6%kt+F;TH>YRXo|)ktllXsWbr8!|}Pt*J$_Ce<Zv3bskKYb~Ny%1LWU8!0v>g;qAnt8GPVYX)Yb*sE!h7L;tpv{;Qs%rI!J7Rj`2lNKbzq-?A;8C8u@TT5kY6t<8xm1@vSWvvp)HI_yeKv}4otzgA%ShfspsD@)|F<6#nWiZ;)Y%5b5wJn6$wwq9Fs<xKO&{d6N8nH=6jj^j%$+B%#vYS%1V6~tlQLU0T#@Q1_YfKE-qfH4&*_thjY?NXWD@<XlCL%T{+hbK2wMLDWYYD4KSV}h7W@duKX)#tzM%c>6BWSX17G^Zq!c|EdY|0}v)iY9Ji%~{27^4*yHchP<l(A@_prX?$H3_yctro?$H56L0t+5)|)h5*yZIGzUl1ir8sj#L|n4w10)tb__R?UL86>Lz&gwYaNG-9zPt6I}y+8W4hvtwwjWC%5j7TDS-'
        b')d?oWYAvly)KqBO8y3-4$z&+fZ5Gi+iv^7pi&lv&nGKDk#j$Nzt5F%TB?~BsDGW)5u_;NmD`>Qdu}!wrrql||R#0M@CaBu6p*GuSF-FCWm61frR?S;svVpN-O4u6$ZLr&9YckTC2-+$t!dlH(+BS_THlt*zDw`7}nGlcxn?+@_86`}aA`;0WBNb?>O-6<o%%r5n5mBNhXk|r`OeGscR-;i=mZZ^@HL;^;iwQ*`R92#_Y;BOzY)C}QV-i{_#kR$2$)vHg#S$r+CTl5ZS*f(uu~S-sC^W>ij771GX`!geL8TKVm{dlDW+^d<rp&aBCe%_kk{JP%X&Iu%MG9B~fMf`ZGZAPs*(yl1v9ct<l4~Ve4O(GqL1d#wjbf-VQ!T7$C?OI{8nSAsHB@aGqb4!48#7UanQe&F&6Hys888j9HKb(Gs~C+LGZK?gnVCyUu^TNRjK-5PGR!qoO*Cz)VnrC$l%pDyvPLS3nOjCNwMNuqX&ON+p^DA2m5S2ZQq0oRSQJr}w$y4XW++y|wgiUCF+#0sHipDitp&DfwuqEt7}2VkRKrC^v{7SFMMm2jSkaA{sLEC~X4_E3W+_dg!myyNO_Vk(6a=+uNQ)H}V_4L{)-uVdVuX^6XpI{iY71DSVARd6CQWFqijxr($~LH@YiQauXxhf3YelA7EhTJL5G|ubLSl<-R@kDgqAj%*Xxa%tq6)=Uq_v|O)+$K~(I%qCENoh$i!*I(jbye<SuDt#BWBWyqNv+Zqg6(WK#*ECz(t_QfEv_nSwe~?GYrvcDgtJr+Qo}TsMa-Qq{OyLgBmetu^N=gMNzgRV8x?qEgMEHlvc!+w2f#hVN+U}O{8rWX2w%1QB19-%u%rh*u}QRQMSOw(j~Ua%58-+M9NjHLupD`8df7|T4sz}8z9k9O%U2bqJ=g>h}ek|ifI@&lTghj%SB9xqiZt=p_y4l84*ZHAu14+R0}N>RLwDCCM6Y1VjF5PO<QfXB2cAdj8+wkRW>HDmeiH7TGg~IHlo(X(1{q$sjS*fv}-1@G-E_cDTLZnTUgs@$r@&)$crUyEMpKQNn>q|sbs7)YBh+~#?`VW189?JjIjYpV5G((K%-K$w2EbIwrx#~6^lw1D@M_=RBExSQH`iIjYUSS8&L_ct%5CMWwP3pvn@%c))rd_oaD=5h^45~lq6dlC8<qK1u>-CV%n2sHZ;n{(T%3cWoVNP4BBYZ'
        b'M3z`g+A`EsOa(?*(o&;jD5z-3iA>5PMy;7xtZ8FOu^TgJ%#uReQfnrSA-0XSHrgn#Q#Bh=YNJ@HEsSK<qNEa#g$=cXNo}KTSv9SRnzD+)vrA<IQxt5gX=^6RY&M0kD`+;Y8yeMYT8##SV^tMp1saSrvWlU#4OZIQ8Vh8g(W<evt7zD=nxv7MF>6H|NwE?UwY3{oEksIemJDoU)K)E{X@qK$v_>|KQKL{>6{A@SY7&;MK~1(%L6VZ0O-3kfs{vWE$&^bmNgFF*p{r^{QpPsg#<h)&Gi4Yhm>RZYR!OT^krYyCrM0z^GA6Z(Wnoz~Wi?>i7>cp9%NuM_p(<chMMh0pHVavb*u`uV%$7>9V`wyM8ZA<2wo0O+qQ<mjvo@&38k8(;Mo5N@CK3rn83St;!bX`<V%u6XC7PQnWf)T%RvMCq)eB^7TN_HuRkc>tVzHpx8mwznTSaKrLt4qSS~jt*2HGg7+hc1Li)$opqSb?2WlLonM79m3OK7&0iq#rw6|o}BXssn`3K=G9YRp!xwNNIlBR0mP8o{d(Mo6r{QzXKrBqc1uwy`uS7=be?W;1FKwGp)wO12W!jcur`#b#4&X@s#^L1fLMp(xrb5v-O?q_T*X$q|S&V?mILENIq<HL(#96|7{eM$%az&{j61MyR&2YbM2QXtZq+wxdvLrnaQa$kxzUP{NBrEwNclN}3g<(;2j8TU1n3m4jwQAw*kBQWiCgNs`c}%`K9Oi(^ocAtgzqWlYo>H5M(gR9cNuv|25+WdgFcD+G+Ksgk6FMYR;oq}e9SZ5E1&F;Ye?jY+XasIjQFEsdjN6dM}G+ZfrJD5%kFl%p$4F%v2aC9z<u6-7jpscA_yNwR7yW*LF7X^hrP7Mmi*qhcYEVl+fsA+(hxAwy+GLL^vC8$}kv#>JY_q-r*kV%V`(#<51*Qz|lQh{>cRrLtLwM69CQ7G~O&rIOQQEwfRJRMECtteVKtHinZ3R;IG6X0ft>qCuqCP${yuD^ZGVB@#86wXtkQ)R<7xiKNknNuy@UO;K$X6}G~H(n~gClqoc|jkIm1fgzC0lSI=}B!af4Q!I-UTT5nYDJ@Z~RxM*{pxZU2wV8=*${L$BVMQZ0q=QB_#*<98)R`hon?{1kY;BDdiY#nk2`v>#MI`}gWZ0OQQY9glOw~;@4YUkNC`J^BSd9Q^VL((!jHx7uDI;k^5u*&zj9Q9JQbCNG'
        b'Dj`j1rdUceNNS^N7SlC=#>GVvZDfTgRA_{m4H6{MOGQ#eNU}>MhGqezsHoVjCA3>;s}|8@*u{%T0b50lXe<?_mRYg0F-EF3#?lsp6|!v`YSF4T#*ivak}Pc)1s076Z4w|O3QeJjFcy+&MufluF#=S}5H_Pmj2KNKYGfiqNtGoLSlHStCfX@9WT3{-g(6!;XsEU#QKME#F<DAzg-}*V+F_|6R?Vn0Y6{yLwzZ<#ixsUJAS#lLVhoKTq@{~YvTbav*^&ioO2nB>nzagT6)8=bf}>`((w5YeqgxOgQB-7&X)>EoX-vdTB~4RhqJo$$Q(+LQY?c#S8&sx}O|Z>D1~Cemjg3WVwHsvB6hN$sSf;4Zn;O*>qKd^CD6xtXAV{=LHnPf7Z7^*WDQcNXLshY}LX=j9&8@cDS~8<;6i6t^HjJ&PDWPUo%~+EVfhlZSQa02xYZR5EX(mQ%5tND|*g<F{rE1hFh+8&REoMz)A~r%PL?q0XX{IQEl#NA#h+?rA$+U&3Oj^lon_`iaU?XXWW=3YRQZo{24H9N*(PE7hnk{IlCRR3xv}<4uv0yf!+a}axnKca3(Xm-5(gj8^h;2f~MKe^=*s)l(wO^I1T*;EL7|Kv2v;qZ<nzU3_iK0|8DkOrfv9>LlGb~_alWHxEqA6o3HZ7AI2C+$`W{AU0DU!`(tR$5-q#A^&EV7hRh?Epqp&5lWk}yU@#3`YWLXyd>gsB58Nnw#DN?>BKq@*<|Q#Llm5=Pc2)+#lU0LF<VtXp9vEksmohAFKTnUuoJ)M8SmipIvtTVrgM6<B82v21K@0%<iAR8SEn)MHUaLRK}3#6o7V3T3QYD$80d+gQlc1q~`RXiX$6#YmQEEn`I)Xo6(2Nrk9skdhHl#;Z$Z8&FYL6<bghTWtF4YjY{AV{Hc5(Xok4P~SUTjR%&uNYfC}Xe}j*W;PQ8F$~$1T1^<Ol(LalENw|>Mrbj%YG~Ni6^)IGlGdWOjcurq(oI;ZLriMO+bd<PXvWH@wTnj9R!bOWGOTK7(nun)2C-JtGEkMaENE$yM%ptqOtDE(6|`(=Mq)CP5|tFvwknY|BGr<KZ5G%}Ol+mL)>KU*O`0`k6hyU5(WaKnY9ws6Oj?qn$jVsSi%AxW(I$;bD-_K|31-R_Hl~_3OvSOIR+~mMW{HayEm*OwX=-hx*vQQ^lxZdnv>A;WmeQom&9XG9D58o=2{KxX'
        b'6k>=<nMt)45=w@M8kAVlv}%(^)K#-0ZK8n@t2LU^%G+hEOA^?uw#vxM8(J$0D@KW^t%_;{wv%F_HB?qoV6tT?N@j^BH4Q?QHcdqmYgr~*O{mG63Z)eq$)RaXnl)23CetuQSlFm&%mpP)D6>$Erp(e+h&8clO=D!W8p&*JXwe&OY78>5qS7|05sacVnUfo6+fi1e+g3oaYK*IFR#P^n!4ptyrLD54z{LrwHltfcv6~9nLuA;CTWHwYCL$w4W=#@XCdFDK7NQuMH6av}5;YVC)uhVU+Kr6OteTkASxiY*Y=*SJwo=g8D;mTkZ5pDrSZGkJQ#CZO+OTD2#WqtJMUyK~%Svj|qRooTmNZ&K*0D1Nu(e{=fw2b3vKwtiGP4@964kVog=DtchSgSptVxYq6xFD~Oi`HBWo@xiMTEAaM%sYZ+BVuXhSJ(>HcMpK*tU|`nN6BZRx4`5P^N0zB$ctXQ6*^AfT}}Ssx)gwtz&ItShQH!&}LN@DmJv5Hq@FcXl6=*NFp*s%}th)#<4bJv}r{xh^(^OHZwxjLoFL?HpNDZY;6|NZCW<Q3Qb1Tnym&jR9i;0m0L?|VxwSema^KmgGFd+sMx5h8x$DQ(N&{uShbC{qaa2q$pn>+s;I>VYRWTeHr272O^l{QElV+>EGZf>F{!r2wwRi2Ov$!Vv8a}lWEHAeAxa7>Hc*gF5siyj$+fU+X)U&lH8#|+me{5WGb<6K0M>{$(Q8J=je?@ltj!pqHf-3amWZ)Y8%0U6wHm0k392(Sjk6?}6w;G4*+!KX*rYJoTGL33Okzp38k1~oih!Y%#?mcjs@Yo^LYYxXq_v>g6lAd$#Vl=;Mz%EtO|no5#%iTZk!npONwZ?Al(bt7HHK_aOthAijK;;0WlFKO&_*q`sW528w#7-PjBQ1>G)ALZD-~kYZAq<-gILv#B?+p6v{=$;wu>0mq_k0JwMndPMk^+elUSfJu$nEVYAnRjnPS=q#zNGliK#@^#iEkYq*`d1h{U0wF{&vvY7r77OA(B-QHsVanwhqyD9R+t$uyOU6jdp#Y&0#jY(!DEHAdS;v}&qtj4dJoB`ZT4QyXnFDA=hoVwnL&7K=uSqcxeMB$%;HEk>Cp(Mx4%0Zg<|%Er~0P*RlA!AjdDg)*8^t&>#*Sf*smPzjQXjS$gftz=74w$?30sHvM#f~{Di1kH-Zkt)hsDzLQ1f>NTyNo2D^'
        b'jA<D%BWg5Oie$@aENc~}YZ7S$rbQ&AO9iN8Q89+nY=Jf~ie)U6k)<}qqLLx1RBB|IEsYpcX{Bgd*<mu;#z~tt#X?(CC_vgW!&)|_i)hx;Y@)Qt%}Y%Nl+4yKvo_Ldj470|W@#E0LS<1hEVPL>YGhy(%+k{Zl+2+TiHT&1MASu5t)$i~X^5t*V$Cg;NUWHI$Rrf1G|0x7MJB~yiXzDth}o#5$&HgT+Z$t2V?h;-8%E8eMO4~R5DiI96@UvStZKy=+K8KD8cby>StPNNfsn+t6K#byjYTjiY;6^a#%RSbqZ=|oFqKhlq_zx2hGNN@XqZw_7N|>Y6^uz3+cF~1YDO(hL2QHurkcrVO|weY3oA+yszIr!!m`v&gBoRvYQ?otwzO)fwT5bDsMJ}dqAg^~(prl}7}8n`O%hm|%P_H6nNeA5LeZoxO+~6nHZ2;9Mv9cNQjL|Sn$e?d6;?H7WYM)Ivq^^94MwUdHcSYjN-eT$8&qsq#9>QA2r5%;mV;8rQ9*-JB$iD|XpMoJWJ+eS5ELY3DK&~q39L;SEQFIxu|!ErDKe3Wv_&S9SSq4srpp^fCRRdXB!U)_Z39w6V@$O&(x{}3fwdD6ku=&&(O7Fr#hNr*Z7fEzGTUkeYDBEbD$=B;){-d15sevyZ3dGwDT8B5YA_*W%%L>_C}4~vrDGOAt%_-hQqydSqCr(97L6u|G?OsPQfyTKgb^ef(XmveGB(u|n_DHeDP&P?i&)W$V3^Ui0|unDn;R9TM#C&<+9VAT7>c6=RE3f)M%s$nDI|@uV{Fn)Yf)=sYMB#Jk`N}4v0}7r6ltNb7Scfs4HQ8s5X}LyYZRuW#-ueGG-^v@2FBV=ts7BT+Qd>&YZMH$SQMjEG|h`eiHMqEvm~Yw5Ct-1#W9Q&G|*ZsMlrEiwu+4!kt}G7OEM-K4Qy?qFj9=$JFZ45B8V!2fQ(iY#Tyu*lWk1el2lZaU@456Q6p0!0>*^c!~{vBM#)iV*b7AzSdFSNXsj$Y(qgqHCPuZCwG^3*NYvPCS!S|~(UD}y5lv``HANZ-Eo_NYWQ4UUST;&g4Jgr@6j`Rmlx&7%g_Aa-2_#xdjbTQ`gDliWF-WBt+LYMVjLJ3{rbA^!YX*xdCMhXV62!o=Qj*y$k)f7owoF4BscmU7gjm?En6$|l+Jv;QvNlmB+DSFE%+;H160MR&t0FClM%7fdwg_tqm1|Ly+e<J@'
        b'VM4PtQCV2qQfju1sI8+CV>D%{wrXoYTGqsp)+R=gEmoPeG$e|qEM*O}*&2+bwT)8Ew9N@jshEkDGEqZiv1Fvefuy318(7#v!X}WdTV-uUDurw!+cL4Lu|;fJY@1_aXx24JG{z{}QZ_0Li$-mxw#wE<*-1-U3nq=RNos7g7E?26nl?zJ)YD?ZO)+4|tXP_&O+`UKR<)K{OJvxx)+Lf86-g#Ak))*CB1XiT#zR?|nK3D;8Dh*dX+tp63Nf)1GHC=FiW5m<+Z!5<ilbDTWs0&}WRqh=Sk_9-nvltbF|kCmVKq@ot0lIit421lY;6)%7B<0A8wS=k#*!_vYZ|c|ShlcM#chhTMJ=@oD>AaSqhy$qVrxdLB_z$IVAvqofiyBH6JjkJMN-=`6oWKrRFI<yTTN|>1lEc+)L6F0vr$6YK~pH0l$oTZ8kU-AkhYs@R7OUW%7$e$kxde0EgKL_BS2<J7TC1~W@c7WP>P_EHi1eKB+3>V8yS-cF&aggqYax)CZjV_Wt452QIODVRuVMOWNf5UH6=xhX%UiaRLU%6reOt&iIHg~mP(9*B@CFvVkx3Z6C#5mniwUUERbZHMAC$mVk2cUHpLN*ip7&fO=&c#5Y(EYq6EoCP_bbXHAb;3Q%e<vDS=s=DYn$uR>oFP%G*l;O@%Q<0)a-XRchN6O)C|m6K!loY9neZMN$!LnAo;TBGOheX3AN!ZJLT{1c@6_5wWmV6qHgZO*9fqNYYeFT4joomMqkkHd#WFSR)ow49S)(B8p;3QdE+Gwl+#=Yh+2AN|Q=NSXmg9ks2wq3j;z;CN#v1n8d(M1hj!9*&;L~R9K>lO_o%avJo<+l#~fUrdrxIiYTbqK!uV^Y=wn3(kuoD3o1%9!UjsfCfR0^D=e_cFo=+3vk^p~k%p5piAf=$BpSstNT$nDnW?K%$SVl6g{IQfmc|im*h~~=5X_Tp8#HTZwQL(&HE4#WqdIcgt7>elD;cShZBe#{QMOHFwze{i$!65W21_xuHdfWOwMHxzjk0P55zX7I=~!(|u#hE{jfz@pRcwn{R>3wDwn?e2K^m-W6kAxu8)U&oD`we7Hen{&SjB45R>VrSP})gsQ)E@LsapkXN-WVz*tSxQsM-x?)NCl$O_W1wHYrxsHcM8GVy#+Q$X3b<wiPx+n_EV<v20poY|Ch@GP2ET4XIVIt!NFEYRP1TDr}0aBFPD<Ok+&N'
        b'qiv$BRjWd>jcH7yYRybBO^n5C$~H1v1q{}PY8x8TSlZevAtfb(%p$}^kqZ{9V^w6@+ffEIN@_zE#@Usrip`aZZ7fkzN+4=AB%0XFMU)hb491j$N+3xJYAsX|GD!@krqqz2nub!8YZOI|pwX!<sWn?@+OQ#PZEaYRlVzC-wrx^oYg=t4l(AAoYGzHDDKv^pH8qTDCb3nL!!`>HlUW#T5vesnQZ$-rW{|M0Tgy2%v?RrnS!RZ|Alf#zYH3Y~qe{q{HAb@&CAP$p32l@qYQZ9nOsK|4EZJo;R9h6QF=VMijWJ4@vdtwVq9sEk39vOZK!AkGh_*G2Vl+^(vTRE$O9h0+R?S$}wrx#<fv9Yz0!@_Fn@eM5ZL(E{p(;~E(oF$DTO`G1H5o=#V_>Gmq*G`%N>bTWn?%`7l_tSf(4^Y6iiNVKRWh`*Yzo*Vm{!^{S&3^F)YwC4vsTrnHc1+mG-(;7f|G2b+Jf5Hwwhun)tgO~u_|f_7GiC-)|QybS*Db%l+#f}Y>FmIiXe>NJ8N8`Hq|wtwyIktLt-thn?zMgVwwgM7?KDuL9GTYnM|}n6*5U}SeUG=mLe-Dk|a^FW=4=2+a|`N2~t#1hHQ{V!8B79e7lM=P|cxcCJ>2|3QSUnA!7)oG_gt=i)h7zW+Y=q#iZ3yMvGL<iz?V<ZK7(dGgC_pTPjw?No^!1tgV$5wM}T)vjMc5TN@TwqOglZmfDM3V`Emut+k}8tXm;SSg{aNVVe<>#<gsk+L>!2$uTCvT8b@YZBRndZ6?TujZ-aCD{5woL9=O53pC8qjY%6a*fl^^1*%P?iX_U)NvTYeP>W(sC9x^AZ3z)kt&K*tV_G$_wu@4X$zheYV^NicP-a##v4Td6V@XL?l&PA9S~e|{C8ZLyKv71_$wrbPOIsGzpF3AeWXz<7RxDZ(q{<;fQL(JjgvqHXW|@?cC=WHwM$t(`SV<C+X46uFDH2JhHIj<avTYTjv{>4rpxZ{RqitJ8*Xga(2&uHfsbwb7v7~IZN+|@4wJ^-awym;ES`wyeX=07!XDl@`TPh}rq-<1!7+u?<+D$`qs>ZCTT4a_BLAKU`mZBqVDHK$cg#nGMvPwWrv1p{1`tFfPV?tU>En=JHws!pQmy;PSs?norG^Uem8q%6J*wk!Ev}m+$Rm*BJSz=gfr4+?uC|0L;Vft4h(Q6^GtP)YJ28%|}QAMK6BT$-@p`uv|'
        b'Xp*K8T1+&V6r~Ub!y7STppdMZN`%Ft%*57=%CjP^g=<tRZLMorRW=m16JpjXYa*)JYHMPs*ol^^Gb#aDu_nfvHrrJ;s>;|~DAu7?$f;{7B~fiim9%ZPVj~cdER@7ilFAw>5($$q#iXUBCdOGZT8*(}vYNzMppsHcK$eZD$fcS~5QRvBjIo<$Y*d?JDzMsRgl4U+i)P72#R!E0TNK$Q*;s8&wo@T2+e;MHv8c?YQ9!k`Ev&Lr3MyM>HB^*ZDK(6m*2b~6HLV)av9wk(Qe_!vOa_gh#jz<;lBH#>ty!}YP;Iqlppz0?DON0_BTUOii!~D_)~uB=N;OPE!o?6)(q*C~S}Rg!%*hlmW;TtZNrOrVwpQ4p+Da{wDi%nUjhi%Vu>?|Oi$qz9Ow!X83YH|AM3TX2hKm@OP>GO@EZR0~mKIT^CT)o|jcTG8(o<TdLZM9<Xk=K`i)KhRNUf__lWN$dtpaUQY%66{ZB-^>t)k71O2W3tjYykps%vQ3M%7qQNRg$pSf#X;Rj}4fWNouqRWvOTCTy_=XpuEqGg2g>W)+QND*zUeM#UD$tZde{s7)1P6C+aAtXeWmv}#By%2Q&-v9KvqCNMOz*`!4_XoWINW+^gZh}$Nmrb1&yG@_!}NXD%olM({NwN<SvZMC3`38d0uREe!*)uh6<*sPNV(rl&;D%jasvP@7~p(8aa+gPcwHZ7<tY8J(;)Jrr?gd(-7Hi|_SQy9!@8#XdCO)aK@q(rc!NSg?eRS^<VYZfesiz3!bW`tJ9<*>t+$u_KFiBYn#Xd5IMB|)V#Ev(pDY(*y4$!aZ`N@9v;(`MGCvMVzdG8vl_WX&kpNNh@Kl!_!)h_;I}YK@7on+axXOIu}8WHezlY}$gAkZEFt1epR#hSeKY7RiLDvq;ETjLM>##w=+R%@LHAz*3r)%`BwTM%ht_hSj#Q8!5D_Y?C4+G>p*FsVZs-Q&`y57KRbBYeguOZ8br#mb9A6SvD+LF<MekjcugJl7v}hQDPP?NZKk*Q6aHtkui;lMo`env_nSH(wa(SOv+RnL4?tpB^pc?LsA+|7K1iXB#km8U}BRoq-#SW(i&_fGf5F7k&LD+nARkU3NlP(Qp}Q?Ojb3iOqit1Q&Py%$zm!>jhVJenPp^20?JV}nrxy|G_*{HOw9~qQ9^A@(^Da7EwdS_K(VYzV$4X!#?(o%B_yKDDJ+<oFxFc(WGyVE'
        b'2{Or$SZt*=CO{NMLQoneXrfIenklr=p_Gu*AlS4ev>J<Kwu&{jNeae_no4UHN-S(pXqF^JBM`|+N|MoJw3a56R46hcf{4sDl(8l;QB9Q<MHLzdMUyE~CdL?24N6fAm}McTrYS)aNR~CFkr7&B4Wv|*vLY#LA*hsw+Qzb`lPQYANm!d$l+w(pHq<p!YQ-3qY@scsNhP$lG9s8uD$^+13slgx8j{vFwl+an+CgbW8bX^^BFZHsm^3M5t)#}r#!DJVv8vH#QbxoyFqN8VBGQzku`#69W-XMmL`5cxSj8n8Etr_12&AmUi)hkf$zy98Dz-M-#chhxZ6=X5l9Nf5l2E3gpvv1xl_V)Bv9>J`n5$VTWkxGwMxw@(8Zc^u7>!~LV`9k322d2NYNis{Qz}HOVyzn%Eo>P@Op_)_LLp4Hi)^)^wW=v)Hc7BWMwX>BOp7A3GRZNqOr{BFHI$-@VzN@QEf$o5NHSTiMyR&6G??28$+lw)X=vJJtzo1gHrW`aN@+_rqg0z(DA5Zx14*f7Wn{DwMyZu039%U}OqPvgq}eGVNux58D6JA>QJ}Pprl8YcWYZ#(L@G-Zn3S<&SuI8pk!B?&HKHgQDWqx$GD!@erlTg3V?>E4Y}qquvNBrB5tWH1lQ7g_k+hQ{iV=}xNs3C6QbLS^gGx5QQBrJGj9W~KOv-GSB35FvVhY=7GPbnUf=Vz_j25Ix0jQKV7&azsg=S2cq_aSTmNWrl5>c_WlQEQ<*({n8!%dWtD5;cKtYc!0qF_pB)HIYZZ5GC?lva{RhAhleMlgvMQZck)DABRB*|5ZzC~cHv%_x8-iCPE}#?2)QGZ>_TGGa><WkPBVHc7Umq_)O3Hf57p4Qv^yu_nxkBtju0Bug|(7NnXHF+gOLqHUF=(F;kTq>~`i0x69{MMb2>BG8D`(qWYZk~1X|l##S3#DhSVHD!j$MH;cA8ZDJFnWck9W)#9}CY1_Fl9`!^RGKzY6Im@YV`CdYNg=8<l0}ka+eJ;LlSYl2!dMe#)KH|b$k@>qhMPr<p+QueOlVpYXi7^MqAbQq1+rqriZ+3fV@Afo8o`Z46jV`|G^Msy$x#x(O_Neqtg>vf*-dGiWt#;lDGD@Mqg2qDAZ8IkgpHz%f>@a`Z!V4Yxgn^HGK_3mOp;NwMWjiFWtL)O#3^i}5v<9RGYzbnMhQrh5@``JR*5BKD{V~1$SQ4GM3Q70'
        b'vP4QorYVeRX=s>=!b&2dV;VC>2FA8wR23AA$QnvUDJf$iiWEvRV@$NNCJ4%mG>s9YqRJ#<Ce}iVN>r0Hv0EApSgB010@jK(C|WFLQkbg|w$Z6HV2c_nQj(P#WLh;5sM~5QM%6`X(G`Pat)ps<8pK$#7=nSRrWnx1Vo54Cge{9=qQ<d`5X?x_B!XrEW>O{))Xj!gO)@HLX^^S16wzxHErUf!S~Rj!14V`m!IFrALen%-iYS9jS+fO8Ohnqvr83bnN(2dMSyWcaYE6WOmKbD|LnfOMN{p6j7NZdiRI0I*mSnoarYb^)%$qDIY{bc?%!U+1+G3hRQ&E~}MTw(hDVWlwQL0S_(Nxm1%0#g#8#6#-B5E|#B*xPrv_nv$6HJLTmP<smL^P0SnPx`KBPcbC31DPjU8{*rN;Qi@MFxuzPy-?<B8*W<Xeir8&{j>ctwo6pMk8pZ5gJ2CrK%%VHE6cA7SUMRO-9j)B4nEo#=)8>OwuE4Qd&0AL0TrLT9T191tl~#2{tiN2^vgBlW78m#L8Hx+ACSKfQ(ydgwWa&m{`b*GAPs{2}IE|QXpFu5|VA1U?{<@v8x)&6^g;KZ8XG4$fT_ypxH>G#)g(8qa=llVoj211QtzXm@;CM5XQ-|wkAZI5wuz?Shfv=Nk$2pFp`lnA!$^JrjtrWNX@3UsK%xmf=s3~OEsfQGgOginn_C}n?a<*VSO!Jwks7ccH&woHfD%4VllRs%t>Vu6J)8i&P6RoDAut>W{O)T)?ulv`P*xzjI@}<nq=CF)s!+?%Vb(*veeXVwUCopN+@a~WVV=D1kB9Y5=o*YXiT#jG^M7N!y{{LV%t`T(qg4Gsx^>oD`RSnT3WT4NoGXMhN85vnqn*(Qx+uKXxhx%MWi)JShbJ}N;IToteaz0mMTk9SdBAKVKQr57=~=pv_{oMWmXo{D-~gwYR#ruX{8HB(QR8LlG<AWvuJACTTR{Cg=r170kbkKr5e*^8xpoPh^1^5HYF=<wPZGg%|)dwB$Hb+Euvd&(zFeVQ)4I!ZA7+a+KFu%Y*{p!O`!%<l4>Sc*s@yNMOrqts|Gb1ji}m6ijB4;Hq;QNRx3u+6>O7YY?-u$Q6`C<-I|%TY?&-jnJukskhW<SY*7|PX(^<L%_?Y2R#>E|Susoi)QL1Dv1V+^nIe=LODx%@*sTjKr87irWwo|O(6lR1(^(aaQ)R4WY$ahKBTAJR'
        b'*)~#5q}J3>nl><4$TFtFnQgHapfN<W8qq?U#?qRJno`7Um9bS8qiu~!5^F$7TBO@ilWS(yCXH=bnwe~YR0fusBQmKeHLDR=n>5yKw4tdJZ7FPC?y4=M)Ru??O_f!JrD3&Z(!gb{nhMJrC8o+U5;mfl6hfJ+7?U=oC8}FY8Zyl!Mz)(922_MbDhny3*)dybD6mF}OGYZiWF@9-Eg@O4lS#8^EVi1YwvDKy(ME+P8flU%5o~QVjcY|lDAa8hkc%alQl^PY%4LfgCTPu+Xo;q=v11IR6C*7Rkrv2p5;UZeiojDC+QqR*VGA_IR7loju+>V0wj`j`ZB41MrKV=2HL8<n(rsue*jmV@)mp@|!B(}J%1ad)g_AZ(qfuKLnh{eGV@64&kqSk%8kCbrvnDHTC|bakYy%1<(zhAix>AC&%T1-G&?prP8x^%lV^xu*kYi~R0%VI-n@y&Y3sh@bOsOo2P{wU+2?k1(+bE_bm9{pr(Apv-Y8qKfDK(@UWGQ7bQc$2wrYy}WQK4d)qeWt@nl+)73M6c%)oL4PnMqLE)LSbJTO>**Q&wcw(F(+jwUiSyi%m(JR9i|K+Od(gDrnlOOlFx3L{XyDOE!(I8W}NLKP)=gskSLYQi{sVD;q@y(ou;cN=%5%*qEwoNo<;tm8h&ygrZ0`sUty>v{pl5A}9=OYe;ROHqorpMTkU=jR{P$R%lCT#bPMhjBTW`w!~CyR<<^yZHn27WfI!fX3|S+QL?dWu+5bVX(ZOORM}f<&9;*of}%9bA#6spnyAHUWLnXSMKxB<BPhhlWQkgZu&Y?MiEOBATMKGRD>mC|!6AjLwY6hNYRN3Awo7JHNM$8iYBNc+t7NT-Y&Kgg!qZu`A*@=8wm~!&iUw_EEom&3YBmj2(^!odq^OLmY*i-O#cW#8$c-Vgq++dr)}-5FO=&io!nTtv!zj>NsM{N0(XCN!L<K`M8)`I~Hlnm!V+#@zs3luATT^DlHl;R#n-ybLEfs7uHEe3on%GQ~TWo6B+AT(?q>9xMEXp#J*r6uXwvA|+teP>ZDwA!B)W#{Au}zh>YAK`@Rj{^=p&M4pOEGOVhQhYCgxN~1V`43)Ok+v5(r6;sv}oBfTQH_zB8rNvR-(+(Hdbwtz^z!+HY05qmJ=#QmH~=wjZvt^v27-*ErP6CA~jNNX=PDU3IM9wBG`?Ui6d6cWXhPdp|fiywU%o$BvRFE'
        b's@e*+fw8f&8q+3Ntcq-{u&flOD`rb%hA2^##TB(?QvpmU)ta)aWgAw^HpZ&KYK=zL#?ffij9YCLv{u-vERt=bX4b^mwxrmVuvW-y+f+nowy8w6gBn7Kg{)djR93}}s-qedGFXzERtnout4J9dHknC{jY!OEXswW>Ql&JM(S;U`MWnPEMruVU%-XVTwGpEQqBf0+Hqw^Frj3ajjYiOwsU}L=ro}C2RkTsGroy%>Rx+DqV^$OvD@C@pY^Erd4J>LaZJ8FylTul+sZ=ssDzK~yHq<Iu%2hT~RBT&pTSnR~7BOm5S!G)(Yf9J_)HW!#l*ZPxY9wNcQAVb+io-S;nW`&AXpN&qC8(oS6(+Hh2w1X7sVhhp#-TQoTPQ1RkgTR^*+y1YGaDG&RbyI-nAM`BNN7`RNZBT%YRuY{TNPVWwvD3M3uxJ~T8v4y(#mY5F_bo})~Ss`n5=DDg4Rn2q_WKss4cA}V{HRONm#1bO9^c(mX(b~qJX5)nNlSRP!nXPWffy;jjT~5l8s2(hGjz9D;AiAq|{+06iJmvjiYF`#<WEhG9opqC`(95wTdm2t%%lw(ru!PTN;YCEseBmTPB$rj3%o_OH30WqiU?IlVr5Em9eC$1lTs#O`|CkY=q6Rwy|O?mQ7gHYNFOCq>9Xqu^NcXw3aAFZ3e|-YRau;G8L9Vie}3!OB+&_DwS;wl))wgX(DS$w#3a=v6^JIHnI&iOBJHp&7rnUgwkyrNkz2HAu`ltv9%jSZ52VKWj3Oi7HU~$+R1FCEUaXvqcag^YD+U(LTG5z7L=n|TNXrxErPZ!YDy@Sq}DddX3SRFurgI4Ni{6AQKHdU%*KtRVWvnUC{e0SsM{5)jjWb7qa~o(V_0gWX^pi^TFpakwJR!UP}@<kD3sY|n$1j<A}ZM?nPp=|sD{x&Xsi}#2HI@4nNh6UC|hV2R?wB2Aq84STGfVD*0qEv${HHQRxKnpR>s)aq!zJ>Y)fL=RkV|4trTq3Wg97(O_Ip4t&-AeCZvruh?>o%2E?girj0f;QqwIo%z;eWG_zA_n#Ro9jZlk7jj1v*7L5{3ZDwMMnXP2muqd&t&{4BmQEL)ah-IOfY$dH0%9d%eZ5v{u(S?~dBSR`}B+YGv+a}qX))^~A)S5+D)mYk%v8xc8HlnO+8phU&DvM%fs})gWL~CgSZ9$5X#!XnQNo+>ijA+{!t(z&CLlw4TWVI_8'
        b'jK&p>wH0KNqg!IxD%O)oRDrC@TOn-GGc2<$D<;b$4Mn2Jgtlx`GGv<@H8M76nKc^()Y&S_3s?;`ZLFoNt!86tQE1yt%_J6R%+`%F6j7~6nv)t^ZANP*%vLI_sjUQsG+Q)^+f3D<CXI!OGG>xQ(w4PtY(|XOwVP1Zt&M=QDs5KOEt_DXl2&DkiKfDusKQcgrfg}o30q*)TU14>No|7GS!_~5wUa{FsM><slC~pZRj}BSt&pj)K-pC=PzoCwvte5l%+$<mrqtTjX0)L)tQOFu*rl;sRF=@zinhkv8p&3TR?Mj~5=}&;iwdontl3*;GRj*eDYXRFsv61@Z4gs7)mveT%q5J}wPPu@qNv+UCSt~n7PU>NCdzAVKx-wbjX_#W%~(xTLbW8JV?>f_Qj;2^R2HqVt!y%*Rufc}jkK1<umxLEYa3K;8Y&GEZCVXQO*JFkTDV%#tZFvREsbK)TP8y$Wi)CH7S`ETQHxg8mQ5QLEm~xdXv$+!(q_`bTSXetZ9^rpEu$=JZE2xxjBIMDtZ4;FYZk?-CN(80F{DgJ+e%ckR>`U~Y|=|JNhZybOxn#WTN=@^wzELi*()X@XtN<RBHJh;A#B>SM6$9ejID|`R-;H#gj*FXSy785Yf-ihijdnRRiG3!Y|*7EjU?F0nW;>*kqj#^qb$l<GMS{aGA3%oSuITz2{dIiq@^^}l9noDV=)?SF)b!7R76<H6j@A+Afn913}#ufGc~N!OA}Vou%cR<7J_CfsJ6z{h>JvIwIx)PMHH5#wj@B&lSQJEWdWktv29hcNoxX`p=nKJYc;ikq?XaOl)_XSV;N0ZmQvW(lV!5A1lrkaZCJ!D5}P*Fkd>geD{Mg~tp>@p8ycGyHq@+U6^sJfV;X6;sx-x|H6{yawHsq<OjTvINv*a*DKc0IZJ5*=w%V~-fwdCWQnr+~Nn<Lujkb}B*^*>fX4R6^(`u-#f@=vI7PgkHt!%_r)LO``Xl+Ku(rjuOsy3!IjcKgYNUe&jDW!#4ve}UcQJJkRD-n#QX(@`KX0%$>goIN{l8B^|ZIn|ZQxeM>8Cz1OtZhYT#@l0TV+k~6R@G@`Ol(btlS>I0mTG2eT1G2vTOgYwEUBqQYYNttgwolYM#ZKrlWb~A(y~oNQMAn%s*<)gX|o!eOsp1-jKe0ZYY<ejW~S6dqhXY>sx*>D#xo^NtXl|aEmkC=OJPhJO3|!jNU)lu'
        b'wIo4_ELhl+WVB`)jX{Q%8x;yMwx$RPrHN&zsaAw6C@W;trqc<6O(Y>|B+*Tj#bFe%l#z-sz|4y(jHN3xBFUo)4Avykq9aVeCdo8R)hMP(l$oKKHqk^#i6(4OSc*g|DumgElG2))rWRq0rmZ$bMz%^!8%j(unTrsl1p^I|WZITmlxC)BH9{hqLI&7UQLN0B8*E0I5sJc1B$P;_MVQzum8POBO%p`2MHJAW+Dck%noAioDAJZmS~gOI#)K(0NP)49B8v(`CM6n5O-WfclOhrsq6||s)>CFFA*q`LqGC-N$(1Tm4I>~mCQz18No1@>B%;(>NTf*6lw)Gd%9%7K2+<XiV<afa5(JoKGeJcn5kg978I7?_B-pf6XtkqT2GT)g1eBQBWJ^p_NZDm%4XD)3l1;3NuvE)T+XFOhL^D%0v5OQNK|zAd*|n0?S)!C}rlv-XOraVzqG`60rdBpJ7D=gwFd`U|Y|Tie6j7y16lsQtsKubMsw|meMl_O=5Jj}4(=a00O4}N1Y?iVtq8hNRwk5X1TFR2MDX_LFu$EfXDM?mTRGMiiGLpc`1u&CRwq+WYsz_-OtZQpFTWDyltg^}?vo#czifyw<+e}$oWNJvGY^}CxQ6*y(BNn9<8BisOrHsi<sas`|Mk$+ZOwEc)%EXye*x1aClC5fuv}S76CS?{hTC{DgtcEIEP#Xxcs}{DZwUCXCiL5PXwSutOG*X(jg>97?tZNdjX=_+k+eXc+MX?Pj0@N*oD>l;EnzI`y%|=$((yGBG5;0>_A(AMXjbb%KgCk`%jf$j$Nuy-6O}1#*QdC*6wq>l!P|<>IrdDlLvOySCvue$fr3DSNMJ$ZPWn*H>EsComjZ8?I)-1L(TQrF)WTmZwvm_O*lGIF=ETyQkWtvQgWQI1CqK3(hqA6mw*0!`;S!s+7qETXsGGk=fvXYo2Hf*Cbkqwy3X-Z2pswhfSw$Twpu_0Kk7SlB)1p_43%&kRQX;LW4v8c05R?&+lQp;8<noWp;C1{ePM$x1|#E`>Sv<Z~6GDgW}%|=a10!fsNRG7s@MyNK>X{8z{%tbaqmKBw>u%To^6{e(2Vr8RgOp+-nvuzV(k~SnFY_ddFY@tgU#j=c8r4nVPEXpd1lNqKqBBo{yilWT4R*=z>lBSWGCW6VJkkT|l#VnG<hFXo3(58_TGA5#oY{fOClxd_y%QTiol$fG2RBA<yu|#I2'
        b'D3KIdOr|koeYhe6FliFVl%96wDoJIL0WC(xiVFp5HG+*nqiHCMV^JE5N*akXP)vnn8#L5`A%u}kn^3GsEkP!#QnDH~H6+?1*tC(QCZiP+Y_S!a1~Md6l2nyt4WuN-Vlz`C6c~$Sse>p=V`#+2CfYX9iv~2B%vv^SDN7p^k|t9|Q*44_ts6vZYD)x7Eo~^MrpqSU#3_VATWyp=WTGru(xhW(iItO5n!$*fO}V)?qf$~-0i#&flG2%$%59;eDK=AVC8E)$Y6TlMXje5{6EMk(BpMA7S}Q1~WF#yk*xC$Q*|S<pSV<XHOB&WFNLe(EM$xKb7BR7+C<O(SlF*=*31-S<nne~=fvB;esHCLZM$Jq{T4ux)nqo6#%LbBTW*R0_Lo}EfN((|6H3pbq6rl-{L?wjQ#0<$YQkW%$qf{w2CdspEO|xlCNn}$jRwW`R+APvVF}7ifO-f0$+Dj&bDYlbX*wDholSY`<EvpcgRLL4zEwHf-mL^S$Mxv7m1~np~pwdD%N-IEHO*J(INty^)qJoTVkPuo)nk<Z1EE%NKSu#nem{FqHH85h(%+NtWw2D(up-Ci55p1TiS(I5cG$SIBHkleKN`hjTCdy5ygn(I#GL0C}Vz4lgCTxmI$(A-!S+b*O)KpCoq+o_&D5%Y$O^ceY$kA;W#$*h}h^RFhX(pMBvSB1Lq@zVaLX@VOZ5U*hfvD1}V`WNgl+cYL23k#%Cd})u(n!r%g)wO<CIV4dWeh7tv})38Boh#<YE~j@+R(MNGjEeQWQ!8Xqfu%|GfE>e3N)r6OBPETB_@%ZGg4_b*n>$%GE|hNrih7+h}2aS8Yv=-%#>h?h|JnEY!PJITF{C$p%S!MsWfI=VOX}!7Bx#k5Sld6DXAl7A&?nBngJ-<mPsOnW`b-<vsp5lL|K%vriv<xHY!lmsf|lWfdLYXGKn&jVrYVjH8V)XF{sMr(@kVyVTqC^mJ>7vsa9$>sWtC%n^{De5(#2TD3Z<dxIoGw7A#6xY*18`6&jh77EFsZDoH9)XtXn8lF62qnIlNd(?ro=qeY61lF*^E4I>&rl##OvC{j!Twj|m%H7P}q#>O<M4A_!L(nOYmj8u$?1PDwNlOmBN3=y*!+7ej6wW<)GJCC<s`s>UTtWy%%8KkDvr7f&fB9<j(F)V7vt+5eIkz*C5q?(dS&{){BPd4R5nr)>eqNmR2TPh+Z8pmHf?0$R0'
        b';@PMrEvVY5Q%weCV8piD6_r+lZCDh{6*ZI#CMd~is)`oLG7+L%7HJ`5#!Rb8i%Tj?MX^4(>d=l|Qqz}ESte18re*?C?&iUwr(L%0y6R}ysY+(rSOsiqZMMrrhSDW#8(E@;*0w6BYzD-sGf>)=u_D%mZAog%+LJKZY^ZG|D=h_T#>E+?(yM4-p|(_vt(vtphPAb3n%bC|jcO)oZGoz7CfZohDQ1*b**4XS7}|>_V5W(y8fK+bS+tvDY>lM0Vq;{q+i0Y*Rz{k!tdX`fv8}X;s@e#)jcR7J*3!x_rpBhhsH{ZVQK~Ga+D)xvVY6gP%(fQFTGF+Rse)Swmb6y0HD*b*Sy;?jNt;Dhjf-0rHH%EGwvlGYqFSwqV3x*HX(WooY@xEu7HzUD*4u2DlTcQ~){>JbsVXvN#M!Yn{CDHsFMR9H_q_kx-z1hMSXSD>V9RSINt%dL8Ae5|W<z3$Uz_pQtf6enY^IqMO*E-Y!DQHzNlp0fU?wcl5@xi`T}xdpBAV{H6hs=B0~XS0Ad?XR0}Yd7V_4RRi)gh*s!dU{ni5hrR?^hO+BJ$cMWaa@RSHcui%qj58L?*57HmoP_1Cc_nuV-Zf>PGli)7XjYf-BuNr<y+DVZ@tTNy(%OJ>Sxs})FA*xA1?FCwLlg4KbsYi7#Dscki_68YCc+LzNuSZua7F^O!AqS->$TLRX#3tCCA){NN}i(z3_4YJBjt!$x$+iO&|GAXf8(ru+RX;WEhjRxBovkEq?W~|m|tYphuGNUM_!m!FUg;NPc)-pCJqgxmzw$ouvD+E~<n5;ufOH9I85K{?bWj1Y1w%SI*m{v6#OtV0eN|w}xSxijI88Fh?#Vu<#&{nVljZD_2RvN^cT1k;e+ZMJ3V`>sIv6j|0Q4FSRrp=m~Wm^_TmbM#FZA@0iqLhhAwQZ(gq$6Ziw#99vv7<Dkn$;|{Dy+?j)|L&mWGusEveh=$P_(9_K{bLVH36-b#<MY|L~2N;5-MS2SrDeNu#vVbuuE9f($bctsIwas7NQGlTWpraV`U6k5~k7#nG$O$wxz5#Eo&;VX=KJ^Hl=EsS*(i+D+;uUn-w9dDrvT5Qc}WWWs_EoO{&&b#zst1%q5MJW|aii!qjSww$(E>uxi+1wi!kZXss06EZSQEWXWwb*2t-3X-gF;sw`-Y3N*1uhRRKnD<Vu&0Kplyt0k<ZvemYsHAbYG&4iL9%3`$`'
        b'q>V*wl-d^9CfL=QB^wb@CdHVeSldHH*sCn25*8{p2BS@av56B&icH$gWl%*Xnp7r?jhQ7Tq?R!o8iE#KTN<sYWmuZoRc0kgVJ3yCOf9BT%WGAHO-!{JLR!i;V>YPOjLEW#CfQ0fNhBq!Eg+jB%(GTzF)64?nlNQ5N}5unZ8J(u7Sd#btZ3Q`OEIZtD7G|OY@=<lpwvnfC88->Dl0QfZCesHDA=sAqNamDwGnMavT8M!XsSyXBBt39sJ5DhnrST2v9_CIV_8{gG>3O0+Zs)3)@&`48nnd4npA^UEw;@oOl>u#QmAc<Yc>(Bn-v<Uw$VkHG{~mXk{U%O#iUHgMy(~ZVJO(Bv}HEbvkhBhV=`K;D#liuS(_<sOJq%C%&R4gwpz7JS%9lsD>GFLnvpUMwX+LUWMmMwz_FS}n6TShG{UWBq_#Cf6irfVGG(?~HjSv%R7Tp1MWWP-ZAP+cO`@8@HcXpR(AySGvddwnrd1}<Vzw-nS+t=<(@{$%nUZ8%MXMDWElmqSgfm)ctftyoqfs`{*0iYBYT1>L+cGk+w$vFKN;OPqQK7a$ZLP6p)}@&WQ(&W1QezY2aMV;Zg+i?hSwclKLQ$-xvu4XSG?^nNplzC3nUq<Q!cxr?(y2@+n3kJuqR^OPBUGAXMy82_LoC>1Qw@kTNMzYrl){!tfvuWjMr>rVM4F1xCQ#H!R(aN$CPNAs(4#X+NQpB^C}PCYB`GwUCKDq=X_YowRR|`MwGnL1sHp;t0a8qojhTWdN=XK(5@<%rNJ%i08%9zznK7gcX_gFa6Df*?6woG%29_2!8Bu6sG{_h(Zc=QdCJ0g_1tp7M7(|L`n3`$^QVfi0O^s76v}RignT=r46*EbyHqlu_V;dVruTz<<(OY9zI&5oXsH!b!#f=S`Bvit(BS?~=HI|H%Cai^Qt!XW!X0|rAF{s8hVzFvXV{I6)l`B?K%Uf+4*kM43+NHA<WZP|&tZi7uV$*F=Y*0~>Hnc4ojYP35b>HipWhs+GMw)75D@u_y1+|iyYZlU*7At6`j7t>7ZA!*bMH(fWH7RQqiVJBrW#=_jlQoEoWSEeYw%Id$?$!XJlNhn76^k}xV-{4>N?J9d#-QA~6cbq1LaH{DX__X?l!~)KB_!C?Q9RsiKxA1h8o-p8cW{!WHi1%7DTzX*M9|VvV#b2lp*Gr!88sS+EoilZlSEoJj3(JNV`eL1SrSBw'
        b')RRS6FLiE03RWp;B$AP3N#?5HR!Z0=&8zVDwbl08Hr&8gDlxK}4XK7g&5Y6UtCgC{Dx%dTs1{3L2B0mki<2}nN*Y;F8)&H{Yb=clT7_&yjVWjr*|TWcq}ha<YX;UeV%t%&$l6V{M1-4DW?4lt46|a4C|I^iQL<5}+9=U!HZ4t?N*h9%3qsi%%*ACUW?5#eSlHDX)r{0_k}*LlVyITsT8*uuG;L{>M$tx^6cn3S$taYSnoP7tq)kbYEniJ<d#ueQSrn=ZCdS1@DQs3OnOe}ASp=fW*)W>LVAPr=GZSVASQP?NEZQZkYN?uoRWgdk8I;YEYgfCjbV@eKMW{B7M#V-$X2vwujgq3HW>6MNG*nTTrGq%#(^+q>?LKi`0&0M<L8r^Iom0A9TnY_rtr0>NSu~njBqGyDB$i}ZD5bI)lxsyB8j`aK7RE_p#8hpW8*`?jIb7V_lJ9QX^s^G!vhLS;mCLtjAsM8~QCSj05=|u{*wKp7wkkbJ>pJ(njR=ZU0|k5C<{(OjQcN=phQ@-)CSZva$lGe$-tFAnlr5r}t9jnd;?`R$+Z_rN5(u+z+c#RP6}F(Pm4;W=Ced~$-b(gu_ny*=??X2EY6B{>Y(0&r<g&FfF|cZ@VwNqfhRCgHzPWa-qh_=l2E$mUkR^kzwpOfSsFPz9lGYlrL0DGVt1E4gZ56dmq-|BTvMXSdV5ZrW%_9n9TCA!mjaX0$+cwpTW~QXE38F2wO<J*IZH5YLDOjc}4O<nnWiVE3p|;d!%En_>475o`VOg1pVTBEnwzh0jXg0NqrpUF7-XW;#XG+_3u#+XSN>I$2Yc$A~(W*9u3uM}<n$nStMQALW6%~<M2&mAAl*rR;RBdd-YfTW_UhdQ~)=Mpt8%Y|prEQ3YTG6$ND<qp#Yi(m27PTZ%TSl?AwTjHF#bH{4TlO1r+JjMLO3|e=A}SIpjBG^_tji|RW^7`~ux1HJS}l+ni7-)7QCQY2MHtmauXkf^ZLXPy+W5IxskNBX5kY3G#)e8NWZ6Qsw%x~V;x}z!SwTdg)R_!Xk(5<7Bn^nBn*zgNjZu<_6k@bNil}5-Nrbd&HjxcQMP{2u#R-ZC+JrC#8flSPv4uw3$QU()Y#NQWr8d?AWN6bZq_#3?BrH~?i8Zl>Wo(j0mMF}o+bOoTk)erb*fpb3V^mujkc&l9VxS6XV<D{@Y{a(3wush>(NVTBZK<+mOHxLS'
        b'kjhYLGMb7FZ3xi~6w@+Mv8d6RU?WQ`K_p2r8lr}yVuMgrn5i`~0;I!B5){jBx*%3*ZK<%J(ioFujLHU9)r7HIH3rp2R@JacTNc?$#7GevNNZ|jM9nl)A|hhR5ZRF-Mw=MaSeQ~^WfEqlV?v27woNiCCdQylTA0jYm_?0^B?+Ypv9=>HsDl-vsKrHLF{XtpR%K$F6e}4_86|46Qpm{_1%Z@ML98a$Eu_}iwJ~0Hgf*h86{xiUYK&uAO0i5RutBtKh{XX~Euuw}NlQHKlGa&UMX1?|&z$NMnWWnSBSmvtb44}rbxbxXrV1t$sIgGgSi>JXbSau-5T-;;g>2GOW}@9WXW7CjBBeIKCes=#eP`9~o=361d)c18IBx}3wOUn631n@pCO$5ke*5Q>?aEn0Ce?)%5Ng1xHB)OeNU9>#Z2@LhOGb)VglNRXF>ISn*E;G^v6gJcu`@~_+cdVNlFL@487!hmMU-NK8Y!{1)fOvluvWr|($)!+RF=dOYRziMh+48mu`HM}G-Vo<qavz{TV(+f6-5>`X*HgA8e12Z+q=276eOl8iY-N~Y`u2dyShSaE8TNP9c~uow{EmlRGLau6i5gZMwXRHjI^4j2{(J4*E`zjDAHRNG;OqFMlqvo(lnY##ey|Sv62m`F$QgHZM9Kq*wsa?i)_l<P|`B6%4|z!QB=xplw&lEYR#Kbm9s^qq{bo}Y3FqZlN8z2V;)<ihm*6WcKYkz4HPkEt;<ZHRtmgfRgi>}5=C}|t8Il_LXy6*MRumhrF&9Jc8g?n*FLN*(;6OCb2m(5dl<)Aw?@yCDePw0_Au|s$J=AAgnFO_Nfr`q0vLpOVKc5*Aq#5RTNbrG@cCz$m(_(+=GMI}v1sh(E^*!5y5*|eQeBEWS!qh{;UfFgs=Er8?V_Ew5q!0M*(=tgWmo23H?Stkoryh?JG!0<wl!eNV4<3`D-Dv`FJqW&t(MPOdq%{V)^A%fcJYQKK}z>*70W8H=?`hN%&miB`@PoFu%6JHLn~^*4V5;fU6Zv%c1hW<m(AI|MY4^eUeZ%aj9LI(va5+WTL3X6go`boJ6hmvqg8Kp+eDiln!8tM?RKZtq`jnj5|>#jZK<&PZL`UT$<WVlP=63!%V*t>m``Zhsq0m}&()Lc_vg<yMx#F`EC<UrtlIO8@f)W5+|Mj1(yVLmH%;<A^M{k8Gob2@jOfKW$0nnB9$8z+Z0lxy'
        b'p4)qDdu-1mZOb#oha)+4oz8g!+dPe{A0~XZRW^Ct8<t(n6}HE7wxe_%V(u$8bSpNd+pm@sZ1T)2F+`Vc$h%55pE9cUsWnh4GKq>+R*=Ax14@d)ic1zHG_r}T3oJ=%3abA`C@Un&Ybq&QzaX}~+yD>%{{Rd&>%H?TeEU7yj?>y>?&a=*-&*u)lEH6Y?H^6^yHb19F<)?V-fex|%o|;I9yd9z&7`!geKf7LTWF^j*B@)!n{#xzi?!#y-mBO$@;$9&uUxsE?d<LWZsVsNw?&M>=I-v**w-G@Ry6UwfVQKrOq!<hg-TuJ^}T&}I2QT1Pj`08+HHoG)wZ>1S*SOxyRo=0Zc$V&>u-Imz7Dzu+du&H1ppgh001#MpaA(jZBuP+r8d%FC}IErD7G@8riBfepccxafl2`&6-^QK-tzR1mWJJ-y`7DBZdZ1F>;XUkF_6n*_Q@SEC2-F}kf0Am45*_;8bwM`KpBPrswGQU0IC!P5(-rm5^{P-1rC4!;s6ImfB-sB3XfLVsjO`pD^*b1!quu&XliX)Rc(zL3Mfzj00h$lRT3ZoO}3ac0B8b0Xc|#MfB*my0000I1K(f(1JDPBDxd~{00w|<suX|#0H7LZ0003%02BpnY<aW_DM~5x=*sA}-R;qjJYfy$i_-)RP!TEwp`$+8R%-y-VYO+Z+O4r>&4ALhZJMG%CfJnw4Fy-Zj(~_>v`*TkLaL`yth83NGP`F(R0;r4AuR!tR4R&rMK^Z`VU@NCC=wEEz$L6e3RM8urh-T*MQF+yY8z8+tQIyXFetFV000JnskW#AR0S0v+fWNwr8bSJvr?4;*vU3%Yg7s;KqvqJ3ZMW017-jK0000BZJBD6+HHvdkhTpH04PubfKxUF0U#7800k&bv;`Cjp`${vpsdXmEFxL6DKu@6vj&M-Frd>dnMnz-(5r0BGy$_~M1^goY%4U|Re%AuWwr*I0%B-^RiFR?O$w@7)EcmAssgQsi);#P+hsCf0z!aN(pUn4RMS!lQL`dTEp4{jENY6j+BGb&Xf#sH%9H^_fCUr)NGJek0-6D{8UQh?WQDPas@bNoP^8wV)}$&{t*I110IE{0Vp1xtwJfHS0;m8jv=UaeS`Z{51WBTRNu(tdG^0Qy(L_R$p4AKzdZd&^6VX5ksU;CAW|IIaYEcpsNdUEPeoLc#-vFYDW){ZVYSY^_Uw&5)>psnl8y3iwVf=#D'
        b'$66~|Af}d<)M~=ZNn0?jlu&_`h{_finuyXiF%hCQMvWyAY52Hk`{w36f{Hel6^hg~Cah~~6xoR|pR1vzBJSorvtvE+(Mv*<*7j`cFo~HwUPpr{S(TJ95C$+57D%v*?8cqtJ|1&-Z>Kzh@%)%#2Yk~309Gf)c#tzBIfmtcEQ<(5hjQ(kGzn4{bF+K<^Y5p&7<p~6@?y3sOHhgrCdS<gGMYz_`Pb)qe=x7OmTP5f^_0HlJU`#sbWR1OQ5ghcLVK^QA=Ch8%1RX8zdxV8_g2_+GwjWuSV#h!=2!rEnU;yy$)?4D2(YxUgexQ@X<>fZ13KMAeRtDbo<n^v6pZ95DuToo5`0M{y^FH-YJAETu!pQosR8==#@in(rWudPwlVU|Q)u>59i(>IC0kRnmeh8VyI9q&7PM;HxzUVRCKW{%l8D&UQo_>(HDa|jlK0;a_w#o6rch*2sWwbV*(p-l60s39YE)7cfozog$ep&?Nvmw4Y@^vFU8-9Iwoy%_%$qfy`<;6U+B;CSsjaXk(n>hM_H53YRmOg@xClUPqzHpZ(?hDGVM4NuH4Q*)DK^w>Ye`!&i(?qYXtARdY+GX3$q`zZQTy(rZCRPLj<!0%^@PiqK}bVH2?~&4{qv{w>A=RoQVKTMjGDUha%x_RMm<hm8uAleznLkM*{xjq3M@Y9kQ5K7>0|~fL>J;pF&1r58TpcXFCN`IcNY=Y4tsufA?T|tqFA8DF^DW$wn#RCetf=R^SlNF)^{0`-z+`uV&pt(D8fpI!IK@_afv21acpQ)U>BZwn0wM05)nW=l33BK8YHqoNn=h>lo5B!H@3X7FH$au%ds#D)`--ah>I4>6HSb;Wl2b+P>P8ru+|8s@5`Nj{IN!^-#oh>*OF>Awu-V_Wi<-$u~~V>^71pFDm8SsEkuQ}s}?mTvocYw6-A3q>Mhx1wq`XY&2}L(O4|45QK-7FT0Bm(cMKf^b9ZuXm`Ri4N8OOjNYQ9%%bne8zWsfB>9nk>8=B~8M683Bq!u9<MWStecB<>`=}&tJl2Xx6cCUA251Y?EqBcs#)fi(lUUfaW;y^rrC^9g5$O44cNEneu39JZIi@9qI23K3<eHpSN46k=uX((V?+E_~(jTNj&$h4Za&n>wIR@v+ubjckXJh0Cu#J0^?D>F%jGiE&Zw!l(G>mDY}lohjT!)n5_YTHm&3KFw5xw)z@rrnid(>B+T#3bfT'
        b'Nu5955GRlpNOyh+{G!`d&?Vy#SL@14SMb*GUo{&#&;?NuC1D{ok|`hzH}Z~VRtM#uwrJ@F2j)vT-INQ_MjJx1b5aa~)d`AdOp-CInAC;}K-RK-OyDR;YXKTJ3u6koG|bw!^|f!uvdKxArbNw#A1dFCSCyo#V%3t^+a(yrw=2@N^K5F2Y|XG<wE3!6&9pC>E3mgMwo<_*uPXZYY;CO@%G;&2R9oG4PwQ@Nk@)R{_~bWg`z)BkO2RBEXi%t`Xcih<V}EAy+2qvDCZwWmSR&0?QfGg?<+D=-Y+F)>(%LqL!L%*=)pvEiUTldNnMGLI$y&yWW~|iItZb%JV*R<xXvWl(RASmHjiS|zSu1KXnRhoPWo*<kwmq4<O;pNn`P^#4vlWAA)kTQ5v~8?gQCfo48)IutweH+1jGD$I{}87A`uvu+fOSDgFp>)-gi-_)4D091JwZc!6=63YB8!qp|2(6DLgeQPmO{cKlj=s{UoF*$@IX+(m_Cpqh@T`-IQw8j5)v|IZ=8vwI01oK2~t8VL;@^?V-;Iwdj~tX!dU@if)~fPMjP!bvaZ-}IZB)3_hwJiYkv8`w>I5jY-qBPr7bdLY;8@YH5(y|6thY+TK9HKZFyIk+{G3-1W~ukr`Lz9=eIj7&L4(kKxO(VN?R3(iDPLsSY}R4%`m{y6GPs!F&NOOyEjIPJ6C+g91(&(9>5x{CKXf=-zkzT^S^0%;-^S#`)-Thm!B$<&sfz2NiVO7$Ad@SSwl(pS*g*@CA&(7NJLLmSQ^k$REWX>QUekYQbHlM^Rk>}Y3+oV-F3BURzO~7pt3?QSQJqf6x%s9#;1hTlitI?*Jc#fU`%9Po7*{K?L})?bk3VaS!ruCZDKVMSz(ZkB@;=6qC}$@C6Yp*h(tvq!@r%|I6-se-GwNJ6t<@Ba}i_PH|L#AE!Vu>+r3^a-LvJu$Se^mERd9BouSwzw#jTQm9?`nY(c9Q#@D-bShmKk7Sw85Cd*VQu}!tscIU@=W7t!A>kMXvrBcd4&u&{Tgr_@!D8g-)BNjm!TxDb&u|V5TcW~CaWZM0ka@EaQHpyg^!$4D7OGLc4OloB;%4w1b5^c@Ymv*@csL^EBWTYmM3L_ZG)xO_$+tu@K+st(WZk;oE8PwHm`>oK_H|{7ihQXEOr_Gp}ltF?B#<5(;S!O7cX>N}8>f6n2*uA~(F8;bB+NR6-lAVcdSxu{Kr7A`W'
        b'4Aq9s8*0UB3@R4UG=iCe#SxMk%EQfIkC{b>b#qeTP2FYWql$J;+mP2u$tBIWu*?cUJE?)XUQ&IvLMUTj>PnD<85RhjkF1o3sQM;G=bm<+zj5ck>nZ*Fw1|=-5n%PdZaC}~xBoA3em-C?Aq+DLX0?_i1tt1E{q|8ju9h{8{8r}Gjam#V6g3&EYGD?nil#-jR#2pj^S2eLF89M2h)+_kjUj8_=<Hzo(6`12uvLpOg75PU1mo>Ko-e3bJqSKmww%26ojmsbbBb+|n6Z~oY;a2a_iq-8NF-uF777T6F%ghL0)6-02frR}0!%Xas+3?7Ze*sHPrY9CbnE+d_uYB9_GO~j){_|8uKHhD<edYQMT2dS+uL=Sl*9x|wA!XCDcfsV<+<bpb0mcoV5&igA=DvAW?19BZwAAVsP<-8I6250#4EHYWKPQt>@peD%%BLs1qiW~Ig6QLouSLiW{x%oIVD`%B=0QU-IO85Bx4xJs0&LL*U5sT<lj)50?La~ja179v(g)0n*4t~VXJpOX5{hlkpvV5DhdLMTL833w#q0c7ON39*sF-=yp`_geO*m1c8x};tY`(2p+GeXo~G|`xo)}Kye1pF%$y}Kg32X+d(Akc-LeqOBCE8ZG`MTy``C9}kF{cg`stri6gzXdH<%l@xN4n&QnD)s#zB!>*CcN4qOQwJxqvL@5}^TLMSw7vXS*(0PidO(2bt*02191|edk|kdA8|hWIeR+aEzt6*H@{Cd~bGc8s!^CEbx$+hE}O-zTFTs@ntfS)~S67QUFwy%VJzPw{tHyAh~g|2L@A4$VPK>T3I##vRP;VCL~<;7YMOt-QQdVsc5)eU_ni8(YuBla5WN)$U*no7>gigA!7J8_qOe9`FCN);+dDif@*J_H3)oUH&4Co<Cuvt_Z`!b<=O|NVU>?#D;$!+T|(vCcXKl#Fj*(JuW)Yl-QQ>3l5+D&!uY(?8--yPQ06BSE@$taA2_9KW7A=_BDW>hJax@#gEb4V>o;*+ws`_wEj{eQ`0d)6mSSTu0;f|G+u6_;jcn4Xgr5-OHrFZ3LeHbK4a<r1E+yJvnrZIX^?LB4YGuOay6X%>a_t?+2vE(_+ncJz5vjNvg_ld1($d_`HW%Z_?!!#_w6n*O0yzOTxGF3y7YRgN*EiR>RjD<$+-RefcGa6^;XAiXX|2CdxTqr*J4$L|#7|lDbk+K{u2Bhe^UV~QvSNlN'
        b'05Xh{h^4)2t}C5?97d9ODjM8Y;zb~92@k9aiYP;wDr`q$y3o5z?ps#H+grC~0os5T<t|Z5a?*|)LlGUJVv3!-$L(UV>*JD(2p%#+VMMayPaGnBcbw4gD&b!!wooHZ;I6a}F_TFT7)q!GQG^wi>#II{&n>ldJ&f{ULuw>E!cIbBP3uu%6q6E+kOg3->9cubb(Gj@VOtej6{ygW8(1wy+Q!tu07IEHVcR8S26gPPokJ5O7F~tV78ckPwCWd7=^`RB6}IC#&L$Ot&H{=GEP)GeuCB6Vuu*q;?Ebn+^<N^FEWoo>Cv^&wqz^wZ<$dDLgOhvTX7dxyJ5m*$98q0%R;_9Ib-y{vSrGO+BFPF#N>;hmvY2BPH?GU2m84G_nNbE7h|diQW};1*``1D~_1CgxBr-(h#+!M&O`A&0rcAv1wwHU3U~VBnq*5pd!a`<9RLly%P?@@29Ql)HC0*+bV2FZ~%~8ZGOLV!(=5YofDk;?GdLNz5C_oG67WTQZe5ajvx4XBSjAYEz)KO%bCq!TQ+-Oa;%b2Q+-y2BUV;1{-iWungE!vJaK}gMIVW`!QX6sW?_RMup&fRFyX=*XI@9!1r3T9i8!k9Wy_SxP$R?P7>+oCIFu@=*4TO@2>-}8@aV`#R8Y)fccMK*%@z0IF_4iGxRKG_1rwiSzP`KA!Tk<!Unj9`khQeCAOZJ=e{SCg@s(VhE_NiA7DO2OE<IO^-J$2nXs<D~BF&Fnhc8~N`A4{Y6SS$gblT8##_0<#lrS<{VWGiQ0nK(cJl3AWPJi&$NyF3M|FD`aaX#IdNglN)SnXey&@T7zvGC@P~`ENoSZK(?`}(UjX88%edJSjt-#v06&ijg3iIER|r2*sxR^NLnFTmA0(P6w279rce}CrDiJ{jYd{7w#^o|ofn2YlXTabi_g{HcMWnWGF4Sp2-#_=aUioWl^bM)sR$;u8KVrT^Ip76J&Vw<H=AQ#&bF+~Mvz0BySnb_%U!p1z3wO^Oh%T(Re5fs;qa*6cVfMFcF2e-kWvaLBOzRoF4IW@MUWza7C^`VZ)wMuxywq+Y^fGq&?X?9#W@UwMh`N4>22kT3{;sYw)t}9X}IPx7aDHgJas6CB}WTB+#f#Iu^C04K&&$f0;X!=DsOvrwL_<^hG(txg<x@(6`I`uQ3DYe;Xz?lsTTX&s%oUZZOSZi)QejB0183*mFlt^F()v{D4y;csYXSt'
        b'qE68Yid$p_2Bn%(f=#uGqBzl=XuR5X7i(%K?UJ3U*q-j2P&otUSue{Dd6kk*j2O8}k&IImB3sLLWS@1fn%2IheNv<<=ypWSu|!%m{@E)yW~&ZJXQ_<Qfzeb(K@?a@GBM3V<BnO%6(&d&$S851>K<D8?(`yYSfj06Q~{QkY}2~wB)(U@-z#gOqikY|iZQmfEn3F5EcaInX-?2~SKTj|uWHslZTEBa8`UJ*R#qCZyoqmnsPi)>6pbd<HMClb7|20LPcmW$lb9m2Z8qJ)%(Uosoew+5g=Q%EUDzFL6jo-fm8dHTX3Aq~Dz<}Ut7292B%P#InyV<48pTG&#b~xQRw|7~H5*38jbW7<v8XCG(W=cPqhi}*ZARJ&HEJtLM%dMi7SvG%NSel|wlQlIMYL36qgIWLv9(yXDB8qrWT>oLV{C02qgdNuqKs;zG8<E1*;dVl!q}To)@-1Xwr?yt6{y=CHXyL9hbOzgoLFV0iCe+v;zFd7$KBetW+<a`vc7M9+g~<{Pb_aE8<#7~B+SJ$g>$Eyn5>bu$wuW@W>(ebT?w?SYWtrsy@}dgExucG1qB+t-5TYtS}|(!E2NuD+HZAq)D@Q7YTwA+Y_GP=`##3@F<Gg$#b8!eQ7xJFb&}bN+g4JszISG<VOXZ}VngafS?;`$_`n18yZ3TiQDCt^+hZ85wo0Nmm2x#3Vfp#YH<mRDtgW^cm0K3dQ((4=RkSL$n*|mPL8#iWD=^iw<+?W16^8aUcAHAG3LDF8<YhKc6|l-S%5AE)hRT-4#Mljul3PnA#w|gN#0{}lr8R99HlnHmQw9rEZHqHesx6JS#iFBH#>T~MhM-es%4SejD-Bx}wkT~76fIU((pw8OHdV2*wn?zsQM88An`;{bVOrHwWUY!en^87Vv_-WW2GH3JiCa?Gt%+9D*jCbQM!~Tyq-DLhZ4RMyu+qG1n?N<QCNV_R3c^h6HMT(&1&Ntakit<erw&uQg3UC)QRa^Vw#IE0Z@TE)D3%1P8*c88%|9&#-+fu)tLBZWwTVbYhiFn5mQETI5fm~CEGfL_8{2KjR@wGp+E7p{Sf<c6*|i$R)Gcbhd%$(&sjx_Oy2ohhwrcI#(^}E%67351D`D*%t$Bi=OJvkq3uv`OwpPyV(iD~(UEK=IOJakkDFag#wE~2&-EPR*n=(hrOv9{I%Vn$BC$&h`s<ugN!iLFqw-;SH-;usOdK~-d'
        b'woirrKjSza+DTa=f|4jG&tImnal-_zV!&}j;u!$%JIz+a;l@J=2qGA-<F_4p7~#Cfaa(ECkV+$+hJl&4Yp3YzhS3o%W;Z(SonpyJsfxx{+adJ{P>MnzvM76O3}Fs)4X4gKl@@PpGOA6OQWXH^6v|z35z2Lh6of7!O94dYE%~#o*oHl8w_@TYED?mr$pWBe;R~?9nG`m`g4Tp91!YvCj`zHa6`gI`#(UgjsTo@vtlQ^vY_wGZvuXmiqiPDK)WK{_P4l~Df{231oQGuu%OtXESjdQ4-HE+U+Q^vb>ttHcr2$6ATQ+ptYaMY+)skvVLs?@tS64|1l8sGdYMYyxmb-m*-qIwSwrJa$yDdsuQX^?)<bYT)>mX5t@nJ~LLR)1BEn(ZczWAIymv?kDZ5tr>y$7vqT5D@%5>?G~TABMzuG2;nCPHf~5)z*6Y1b{Jw9%#lD;R?;PP@6+cTy~B#jVX;)`Kt3x>(wcwoIBdTSnNe7S@9njYMN(28uS(RBEGJXtiR?VYFLpRM|yq=SA9^P=r|mv~lZZ$?=z>NTSFK0dN~YYJ#nPwRE--U%$8-hbHBN)ELb|3RXcFv0!BkjMe!0N1Kt;-OQ~OQAQFdt8c#PHuTlY9Jgi7cXVRW8p2|uXtNYLb&SdkQL?tCuPxFjrj!{Zq>*7J77Dq5W~Xk!#Y}>nbHw9>b=?MFkty8ng$BCrcU|4rpDy*v22NLLgBHAvvy*D0H7hpW*mP2qP}JK{D^O9gnzn5!%#EU>SuJdBGh0sUeA{ij+fZP)l@+fw;S8o|nw-|Ph`iPs5-Kd7@Y5=d6hx#9-PO8R<?nA<6@@L7tyWUwX{F2xtXM2U2&6XJpYN^J?zmrex=EVFs>$M*w@=@$^XCiaOp>W-bi>EJlzT*`#wCSqMA<ef*sYOlD{Emk8(VEQh}w&2t&we+LV>B7S*Wd>F<8RcHj1`IR>3wlqiS0NYFk2;Y(%}PmuRZmOW0c_I}>7x+M6nyQky~AuF0`%NwSHRn8LGc=nk_nO^22ph5KLE>tAbb`BXmOn<|?nGgcU^*{fqKU^NC&vW#lmVwBr5jMa^5MQv1@MXVOeji_s58B1Fm6_5ElCTyc%p|E*wi%;+8-Ck@5u<1^!W>aK4xm0@=-R`RG`=9IMzS5`m^bcAf``rZuK@u5~mza^yhCq}#*R$K6)ho~{cv4Bs767sp591{k(n&;!yF+vO#xeWP'
        b'P*6Ge?TFyvL!7>8g*53Jqx%c<1A6zx18*|uR_&=#p}~~k-$#5nI+Y%iz5Tp>QB-qOMd!6AjDq4B{pw`j&+~Ixct(;3#sC76qw?k{vr)EIY*p;%rTOnb4>cq@K1o%GoQ2C4ky&gG)KprH8iKLB+SSZajFLlGPH4>Ay-iU;0bqr)St?X331C4OTT}Z<Di8&A>pEt2kfwExq^fS`Gjon=8k%(KCT3RB!%JATjf#zIl*&z862Uc!sMgVqMgre=MH3tMkG@@N?KD!G3o#3>>8MJZIc`#G8#7$oB*IKtOg+~`n28e9M#J55j5gCsRT`3v9?!(ve6j4vw%AdU+u})>24pKCfh3qj)+w=8LhjYSZ0(-h)LRp1W|qQU)$;@9FP0`^+h}&AwyDLoZB?;bu8ec8$68Ias>?8>YAQ<@fq@M%Or&9>SjLM9lCcr7u}K+=8W{x?0<g<stZj{Kn?e<WTV|Hj@_o0y_R7_;$xUfkkv1N#i%MdeNGuBOP!=k{Ss0mx5A$z4kyo{{X3Udhwwoxes)?GdMYRcHN;WJRLX53~hN^0#B5b0HwiU9rt6F7}t%%wM>2{3UX)22qMyqLr&=!QFYnxYV5v{hNQmbVnWkqZT)f+*qplFS)M#iICWZJbgZHfwQvlW=i1|C=swo3fpTYPc%3AIwTSG2kX19>p(6m40JS+UPN-Wr1vWu+RkQ&tmXYi)~c$_#0xTE$wgZ)ywL+k2MxHKIL@s<s7e!ivq5H5o%2QMRG0V`N2WhRm!h8LKN&pY5IRV|xtpHD|rpH<77#W~`FaB{s1wiU`9RDvgV4X)M&ORMN9ava>4~qhnQK))bRfX2op98#NNym7vsGv2Be+TLo&^)Y%m+g&S1`w5HUCS(=*`u+$AqtQkzpWj2XzZ6(W5*p|qe4U)!CsxYmYTQxFk6l_|gjarLrk+otgWVRN<wk@QmVO^?_REn*uVOokJ3|f_#)(w$cO518}1+!Zkv8}2$4OT6Rv5ltGhS5uEM%1ddNZ84&TWL*IC5syxHI0%Os%+FKrYeC<%v%=NwMA``tZlJk)N7WvW}r$eYev*s)Hc~oSgfpS!mz9|unD!JM%GJKqeZJ5YS^}^TSI7UC9pP?TLrSVOJcT_Z7r#54TWrNCQ*fEQJR3ONo)<Nu-Z0NTNSKDvr?Nfm{Th@t+7~EY*7(~D6OQ~sk2eAs=}G5)Y`T+3NWB63|0kft+r8`'
        b'nWV<7+fY_)Z?!w;XK1bM=Z;sFxLPVrTq~B5m%Vm+6@rqav4aU1z{Sg{9couMv>UFj+eS@(+2vc!qf`}*O^Rv>VZL`BcP`?b*1fkcJ9dnwI?h6id5<0GHa1CS&>>P1Xsw$*VlK~ZgzQ&$O^ao*)P-QM$N^X_wq+d2n$#6p?yHuKYs+(SCtWd_g$28~N=T15YK@I<?!o19jS-Dl+exC)R@f_Ht!-N&b~_Hjb2YX}wQWqHiW@0gY?C@OwX955tX9;@#-<LN8+2l}GgBzZH_3NYl6h^(hNERLt%_<CH?l@&SyT~gO_65XWlv?;#f=vGW199Q-#QPkX;vu!SVe{%()F5Xk?PpGbDXv+^S7zJp4vjn!cChBX^9F;8)_*rp(0HYMbhbMgw3N7CQD^SMp0RmG?|N5-dr`LwvCKyWtzs!^3`(Dwo3&jq&2jOTUW~)T-0c&tdzrIjkPgNBUH93n`Txqt)dM^wk<`fLK94q{~fmJMHHzGSkzG48)-CKMHRIe*wkwk6m3S-R93w=VPt8x#T#ox%7|vD+i0z*twpwqwk?KHRBVOT+a)7v*`C<mJB;Na+uFZ%C$zt|q~)b2+=^_GD>Bj;!W=jw#S+UDVn{&Nq--&p6I$9@&80RKL5_y1IvSWL-DWQ8lCY>K6#-zd{n<mf$vZ~h*Qq4ag-RidplF(n>FCq#dLAKcVrBE&M51`xME6uW<S1pR7uSVnlAE1&TR9KezI>@HQN~q_5=DyGDrdfyX_fo^JgM|_4TUp+ykzz$6Y>ODC<)K4tV&!s#UwBdMkR`jq82KMTSHk?KK=N9|36Q1^0sT{$jkUwd9=K3f$^`(fSLy0oY3FZaT8HumZh_5ZAOVTq_trMD?zeKW|l0<O-!;z(t-DDrN>*O{O*ky6Gk%vMo2(pEm5bPc3iHTnKSN&CakEhopI8_p;E<03n(@tY-=Uop7hywTzRgPY8P6hW!9P%Z5C7pED?eYPx;q(U6RP5rG3@RHYUJ|A}NWIidnLlq(uZ_WXVLLlOd3nk_kwZ%4}>H$h1aN1}vDiebv&!iCBU^JGAqqqFEs#!Dnx1npI%DlIvoKtRRe7EC|jeIcCU;0b^~DsdX#f?dnQEVrbJfE6s6*Lb4#S+cyGBHRmL9-BI@0q>x+hUyrqYgjqHT5``v4B&^7&B*@buO8d8!>`1RI%h2JI&M3lD%dYIZtfbOH^KtIG6*9yUZA2K-'
        b'mJnnEBE%*V44M-rLeXT>O*S@2l$c0HWrQfPA+sAcF(D(Ra*0e*i0-@Qx0jdQa*f@s($+?p*2!v+tVJ<JjFxN7uFZ;~EsSGaw&k%>Y;8c5qKZwTqS=X&fEtR(f@(J3;`43jP$rbcWs-XC-FE!??(?=QR%A4@Nj6NH6Jms;6h@OU#!-?$V@Q#c5-2DrU=b7q#tK4>rfA7l3_)Uu#v)XfAsImpg_AQx&>1KZ6A>1Tk}PUK5u_Eghq`W)=R0bmDz<yMi*8$XOYZb%%jU+AOhjs$N-1c@Dqv$JlWP=gHX<7psIwXgv?j3{1@6n2cSXFny<%utwV05aOvDV7P*gHXNdb|tL}JESq&16Cq6IcAY*Qv+v8ah6j9V<zEV81d3>pa0q@buX|9xAeCdNULBn&Z_V@V`SB79j2g#LIe#tae#Wb$NKqA9<`+(MeOD5ib*ownX=j9E1%fY>Rfp_IS))zK0Y<=YvQ*+!CBWWyMQCMz)zi9p7?HEvogp^R);N=hP0mAkIYi!dtzqK!zRE^gF`B7XNqOl!_Y6ML=A5hhc+z1NHL-Z$Ba86_~*G?PIoB9>4jV_+s>Kt}SqhyZBFNQx2*FGHC7wbK*ba~8!(jS!mU*xv47AdMO$Lkcpp5wb~wgh0kpqOoO^DZ8%Gl(Z-iQWR08A~yDvn(0_WCW}R~89(#7jG8yn`MhZmWYZ#GlSYwA5lp0JHcBLNxi%=T&gk;x)8(t#sWD;-4Fx5NB28k7nFWm$nu>^$AV?&VBp}flGb~k-jf-rRV%XGRprnG3SQ7yVe7b+k(7O)7V5<tLQDVu>FR(XgJ7zFb4E}ALJuw01k!Sl$w{pR-Ewoe;lP055iJ~bYjbzCYXLjOKM%dN^8(~0L2BB6_sDhC#mO7c07q;ffvs~9C(aqAksn2_pMPn`~QOL@YjY@{4+L|HV%xRH{n1xCY-ssyq{eLg7nkd50-sv=CA$N3`m`ZiixKbVa+t<sR?%Y#k%7{@b8j6fqa_X|&om`4G{(HQ>j^d;ukg<)Z+exoo(r6<aMl}(ViyQG=s5N4kXsKlyg*J%PMI%BrSfae^FbQmw`s;RMMhg}xDL0zwee055+Zwr;w|6nSsOebOm2x1mRe9Q!L9}Z(eQT^v?$a+^PhED9jjTq7#ak%Z6>QBVnyIulY?~5oM$s*0TSm$nv8_On6-J{}mYKDqL9}EeNMcHvY?U@Cn<!;9W+|n%'
        b'$+n`gSgOUbwYIspEfXQO#G3}nTS2u}#=%=*(CMohvkKaqD>WsuTT<FBgJ`v*wJywz+O|~;tkl~SH44gCYD=*xu~xxNqIL@Gj>&w*cBJ+ls@gkBirBV|wvD32t5LPFQUavgDYj~5Y}7Suqh&3qt);QD8pN%V*_o?tK}|rc&n$G7%EVaOir*`8Ah*qHrmVEC$=EieZ5ssG7tIc{VJ041H%3XCg>98Bpxa`07h$nQZ5_6%><y5%Ra-5nww~_UR<=;pn^wjiK<LJ%%G6b~BWV)+-Ke&tY%P>kvQ386ZAGn1Vm3CwTQb<OTTn9*Z7W42)NQq4SSgsrF*cJ~Q)xA+R%J_R1u{n3jB3n8HEor)P?K#;6v{Tr%%<5*wo0vtwkff&*)4-*O{K9-qS#firnPGgmNIRu$s!G!RVLB4q|%m>w3yUr#kSF{qOq)7Y*^bCzH6E-jGEZRL0GI%Vnb1=w$WKBl}6S!Dy&3C+hWCyN+l+Y!i0*kShlcjV{2$NYWb~B$!v|6nu6-e+J&^3wH7V5HnCJ~RR*J0DU|%}%EqH=VWKRU+BU}3B$_CzV%CV-qiu_0L8z)KB8rR>HEh_eu~;b5Z7nUeVw$t#&pcXAoH{z$Mm6!<I?Y<jo5(uYtdx*sMk8q<qXvM)B+QhhhG9WMSXhlnf{aO{LK;bd5F}|!8U)m0VL_zO5SfjXVWf)%GYN|rq9h<AWHM1%HL+N+sMKsw5QQa1DMcu%jS^}t6|+jQ7L#J4&}&qZ6jE81(O4`|WQZiwG$30UnlfxgDin$=k!)Jb)*^~B6+qIE(QUF!wWAsgFxoJqHcf&OqGlq4VhMy%5=9ePi4igq6p|Fmq{B4@V;HEk8pe&IY?g$@NkC}YDr6=opxVhWtfGNvq?w{ns*w~#Y|=K0#j;yLwHjrUSg8pD#<XJrZ5t9*irO|dq{XtbSwL1bP};VmR$#U$*iDK}imj<u)wP3FqS9?!1+-ggF=(qup-fnlOk-;rh%{PAH5(*qDvC;0G>lMIP@@TLTWZB)R#i0=#IR98DK;rGQH)wP(MGn$#bs=kRussa6lS%xHlVbVR5TG#ZB>nHCdsvvV{B_hh@)&qi)7l-ts1miEd{J?MMW6eG$z>9jcB!oV`{cdm9a*~#ak9lsI{bmv|D1>BGIE{lSYdbC1VD$X$@O8DVSC@ZL*l6vl`a&=El_&CW$E22n7WjSvC!#X2q!3)kIqw'
        b'#TBC4MyR$c8*Osrl4{tqyIY$^%1@lmu}aD{8!57lO}1%R*$s+`Dial>V@6G=sx4z`Hr3_1WYQL*sEwl<q_MT58a0ed$7-%7G-|Jw;|sDEV`AQPcBr;0wk0>7xsANG%2QEB#TmV+j)GenO|`9>v29H?R2n2rfhr3ov94Dw8)`NUqP4lT8m?-@Hmhh&Xm-_|s_c%nV=YwoZF1Q*Axj%XYAP*SHZ~2aEfOtQ#T08rsv_B<F|=sd(X4DqlLexoN-Cm;Wh|N^BT0agiYTz90u+@M28%?PjaD|=lNe>JYi*5;SkbMhH6^r0v^FNh*paM|TM0F(pr)fVvt=>1pi?zuZMG^%wx(^gR2J5aMWWTB*eWp*up3n|Mk{7k$|)w##f{W$qNuQJZD6+6j8uw+HmoS4Wdg9Qs9M;y6@x~LMk{R<W>hkg(8`l(O|=+`(X1LI+A54}mMa!%P_3GZVuFUOP+~L|v09U8Ng}belF_kRDK$liq_#DrNi`K2mWZg^LTJ$@t7B0{w#L@cYXzz*4I5h)v9*ee7G^dp7&RJ=qZ?yUTR^O3MT(}{jMaihtZ3Ut)+=JBRxuht+Ob;^tZI!#8bO-|t(4LgvWhV*qbXI5sL{5IEVNloQ5e%UtQIIOAyJ}}Ml@|2HAQIFi)bk}WfeuBtzwND16rumTCuh*P*}AX+Q!tH4P#XqB(bz@V<xSV)-|!Qw3r}EQCTfX8$@PM$$=)RSZLP5no7p3T1l&E8bxNNrpa2%SSdyeV_GVWv|`pVsheRU*(_{olWi8#R)Q^!gIKMNSg~0mv7>C7#wepyRk0CNrp8NAS&>Dll!hp)6&B2?p|&d;HZo#J#@dR(MHYgMR!u=sShh-nlVT{X0)-`+S(Tent7R0*S~k>M8$xZ1QMQe-ZL`Y;bTU-Tky@BmR!th%)Dmq{YB5IJV@B9Ev8b$DMPm|CZB40d4U*b4%j;d6DmClyNt@TLUJ@*&5(v!&169h*iexir+nU8jqS3X=iZX`DGgTej*#)&zXxJ9XEtO58+9zu4N^KFl^IpB(LS3b?EuyB$8&qr{2+}hspe>|}Xb}?;m)D$_A$ui1D=XF~R;n9Wsav>g=-VX4Y|3LODTOd2AtX{rRsd9h?owo7xXYU}QKJT;+BIwcO1f>PXwYhnSKZjun{ACzsVJz4%sM*38pnI)+zHKQRO#~NA+*>s*Z1{@ZY@I}^D5wQt{w7?An?6r'
        b'0<(w}Qf^plVS?HwH70Q8BjA_3%hV{Uj|cKxOUfx6WfaBi`8Q-T&36hdHzs^|_g}Ze8OBuf>X%<?!J4{^QHReWrkBP_C_$vgos*QKhis`VDWh<8OJqf!%i9sL0c0>^Cm(ycj~#f%!p#Jmex}rRZrf|Fd|aA7LYb~CIA6rSW<6DAZqDv?jXf<pKE7X6qBQ9d3mHd%h{ca+HgMBM829h$&L6}KbRu&8&>Us2nalGyh(8%#lGrO`torTxtUHYK_GIxx=KImssl5(i?Q1=i<<AZ~Up=qOSMnoYn#Qr?Zi0E~=bHQ-LFdY*ZmPY8BK+1i^C>{)&V(dC92S)*fT$FzF%aYQomkvakj4c%(}j>gR8$l@-m?>@#^Sd8`d$vd#6H&jlA_qG7(}epu#`puk}QIVAE*0}zrOqPP8JA^bcUufWks_pO=Qa=Qzni1-L!2ci$#p0C4c8#88n30K}IQwu?i=;+>D7>zkO$3U0z0+twOLrnvJz!=2ig-P$AG$X)=`AS!-;TZCE5*LoKnZ6@1pY8meXIEk!AeSu|!=!LSz$*6gaHD7u6OFe?Ql@*8aNR%TYi6^zsxR+P$Zl-N?Rl{Ti^D=@Um56QaNt+It|Wi>J_8lu&U7nZj++a;rD%3v#O&E>foj8*4vogp4_7~ge_=>>wsSj1wkC~q|~#7{7^(}M0?+lXlrTZfwjJ@0Mj4myuH!J>+xm9W^fZ6r#YT-xPHuYHUu+j&~`_1d-Wy4TMPNn&zyt`efLWwBX3``%~H<ke&=y6dgg+Aizov~0&_$SgEvXfs$*Vo4v=ho3B{aP!1ozgV{6h*t6Ml=zU*o$IWISX%7ML)~&Jzh67uYZ}IjG3&QN+Zx8(*IgFYD;rseHbre!HLBTEy)&%J6fc}@S>?QsZ1!e(8|Ie$_gh&ljjW%GnBIKzTE>l3OBM5|p^%C#B9e+xj7bofvsD{z?a7f6sfGw3kY+T>4H_vVv5OWq+D&3*Z5GC&EeWZKOvch!)f)s<%4He}Eh3?mr7a|+k+HF~T7w%EwH7V4i$w&Ks>an#sM0X4n`;|vmdvdcMPkO#k*dnnhN=^5MPS7hQLSReHY&!}HlrBUi8ZuFDheqrvRe_NL5Vdcq}e70sKG`JMu-4KFu<cm%(kzU%@k`J1!Aj7w3;!aM%de98vt0zR*jOZY-)|88k1CQ=GD_i*sYDKD_D(VTOp#8TLf*Q$rhy8w#L9}'
        b'F{q7WKn&V3v26lIqZ?9U*rKdz)-9?nwvyP{HMH4KZCKjTYJ`x&GZa>e*tKj`6=>A9*$t4kg)ON`TSYciR?%#cY((0vgJ4o^P-`u!D8DT$vMb%p8io$A)Z1q)P@!qEnX;6kS*R(RnA>A$RM-&N8zgL^t!hbp!(yttMA|~NqMK41RUxq^)T&zvHbqULR?uvvY(%Y_NeQZrf*D1zYK@I-ZBevQ8iN(0vTRL?+BS-|Dz>25wvyP{S(TYs+Kd@nRzBTSf^8<YnM6gIRwCNShQl)=qfu7bHF{{PMO>>E#8xP=wvDK6-S39Gw!)cPY%MDa#91M&R?Ec3p(+v;q6&f%G@Dh8Y@0EaQCPBDG_;~9YRX6?8<TlE?=z-RSbJw%Q==YU&m&!)mC(f_N-Gi?E6Y)_qfxf{TIQoxiIZt!T1^5?sHSGEn^p#`jbv>@{g~#8Q%QTyOV>IvOs3ljXHJakt131HZ7J5Nb_zCCDn?~(SZZyVS((x%QJrn1H%CPZ{BxD4)X}Z9Gg4GqF-gs_YLdCOjibwyn<W2U_TEtjg4VG~K~^go#6+8Hn^B;$W@;=Y6;NAhEi-8f*xOjPqO4k?iyLaAYhzm@D45!tWgBHFv-b{}LqGP|bZw-TWo0t4Et*)!LTHVsu}N(f)Rn&$9JU*N{_jsSW7}a_vV}sz#$+Wx6bt#rJ~UzXo^zF7=9kvN5t0H4%Sa;i3kjntrKP6DObKicjLg&;RICfjDvU-!MGwj24ndt7ZL#7gP&}H7X4h$7E#@0prrRS?t7<SsMOdw)1+-ZbESc|MYXIaAW@IHqN#qOG_18^WH^|)EY-q|z*wSXjVid(>NHnIRX4*B4sx+p-6&9mWMMP2*QK=XuB9vJhQ)Z?yTV-QvBAQ`FH8y6Y86e)Q=GzvFNl}@i!I`aTHpH_f5{8PfXp*3ajjI}qT8*koHK3r_sx~nxR7RPoGN@Jx$yyZKP?0PX5r{QWqf~5TOxTNAlxt$viYb+pO(>NVl#2p|GzAh-wl<2<Y*)=|rDH`BV@a|bQ!qtQMz)QOsM^NX*x8dpQlK=EsZ5a+Q)I|tOpzlkBBX4YlWL1bCSz1qHI&h@tZHLr8n8B|(QJveX{^v{5~#JYNf;^_28tqOg3w`+v}n<+6m6nSQMM|oG*w^BU6O4jw3TcGZ7pI@M%Imu7TPMstwp3FtX3;V#b~z1qO@w*tQ%@AMO7PM#*JdA)K()F'
        b'XfWE*6s9N@B(SW?Gby!US)>ZalPQHZt*~M=RYFybL~XQMj1nt0qJ~z=##&a=SgRV?*((^ejg1yG(vmQx1!GmHG+ME32Gm;7v|_c3V`!?dtfr$i3d%CED!{B*qOrD$w3KaXD2rogwq$75Eu(5JqS&%gMXjQ!v1&xv&>GuY6t<+BQ(~=!L8_>zH5+Y{ZH=*Qkf_^G1Vv*TMQa*KEkUu2Yg-kfjBQrXTN=`v6>TkHv>QZPEgIO?#x1QHtr{z2`lhzIi6qv|FjXeSsKKf+AX+sWTB4(BZHmguGbm|hQ&Q6esMa>3)uU}j*oxMpY?&F7i$xn))xjoiO^TyFbD5;sYizBxHZ>Hi#-f{MD=@9Fh{~fU>$;Mfwo@szMYLNo#*MWbZH;22F-iqiYTF5Hv@*7>ijuJ!HUcV2Xi^(v5k`w_WTJvBQ&kxK+jPw)%u33rY?j4UqkeZrzG}B<8VmT^=)-7=HrxDbnwhXrF<H0A<<BPbotqSCWmCnt5o#)uOJM{fQ52R<B}KHOHZW9bHj0eQ&5dgs!j&a#qiV%%TUJChWnm*KLuo9SwWC@#)M&DelQFa=sH!z3jgmGsN)$}RlC)!43u4Jui$<oJjbMSIRFR^#h}x`VEoj;@NNC!|){A3pgIX+T#f>EiqY(_Y#YVG9k`xqb#x<hUm5mzA(nQu~MU9FzHk%tQt&&?oR@D&L&07>Us#`WyYYA-=V+z%Z+L+4NP|Db*%~V#RK&_ilYEY(8u|;5}YQ`%VrV`qLAW@2BRYI1nmVhg5V%9b-wum;X8%d^Z7}z${TSoONt8-guG+RlqZAw&`HVkZ*kMXMHMQi4&<%=6*QLJp!XtfoK2H4d`qgsuqvrJnB8j7_B&6?P#(N-oiOr@JxvTBSlO>Jo?sx?NVY+6mI!J}0YB*kXLC8;ZGWo;B&Vk**EHp*5ltYd2h8n#xgwyJ+0^YhGmNy(iVrpDTeS!EF*v8dZphDtWXlor`G*wmS+WYKM6qK#rGwkA=i#bZ`06+)XR)wYmO+P2vyW~{{+s;Ju$wu+6Yw%AJ0GFw(<VzEqZMpFf5EsBe3D;p-Qv}n~vO+`_w5o;F4D$%rUsfx-J%&m<^)D+ret(C1-%3B3xl-RZfVe)O(WfaV!wKm0RM%pnO8yitkNfy~OZ5u|lj9W#jjY&lmMvY4~j9QCKiq#dc&8lT+)=J#1xwRoPY*xrx#8G0&R+)@aCb5HT'
        b'QIlxVqfFhVUD!6%TSl=IYht3YwWXTE5i?@3MHq@KVuI9EV$o>UkhUl&ts6$HX*MHjHmWs>2-Ra6O{%d*tRz<2wqlr;&6L%sqGha9TF`37*_v6XR@Ip$W+cTiS!Af#vowlHRyHhFv{V}vW*V(YSS)H8lSZs;XaccXjkPmSB}QqYwn)~-jTxv#sMOmLW};b&**3)?wTno!HrUxTwpKN<YBh@5O=~l3XeMopO)51SBN)_C8yP6J*(x?fwXtH-MWbTcHYzQMt70{yYAr^iSleSpENoGt*xIDUv7*{6VzIHCYALp+i!!oXOB#S{XsFr?W?HmW8%(w>V{IC!+ZK|uHa4iXEwOB}t&-6jCaBh;$z^3Wp=%N=WSEm`6-+50ku`%<w$U~=*v3;<qADtlsEcD`Xf?5uR*kW3Mxu<BCZkxfZ7ET)wl*>vDvN3|ZIam9G;ND$+Q!jp<*S=fES0d-)r#8^ZDUeu#Qix*8Ie&H5r$0I(XAy#qO6)VWZKD%iLpZ^nN5-_X%elhWLCz+mWBRq+UBfPzW-Z{AFFS$e6}80^32{_YAay2#TB;Z<;t#7Z6Ay0l&8y<pv`>f)R@_p&6{X1E1Bl%n=8$2&8BM`FP!78)g^4x6pD!wDT@_irWJ!$ijtxz)-|ZcDBBjrV$@1)OxnzoKw^tZYKV(bl1O1l5wVP=3|2MW+Yyr2H$zd0sg);Nie-^0W5vrN9o?|<&ABaYw6$phvb0Gu3SdcSX0j$xmT1x}TSZu{=G*nH5GFgrLluQ&1DTNkqcIL<vPgL(h3?20gowk|#TbB!#R@E9im|H$Ha5mKW`k*om}s<>qgbOwBE)2eiQQoqLS)#mV@u4oZNEFJNYti`nG7QN(UU-$VUuE5p@}03fmop>v=$Jwq!f_2rkdGC$x?y~t+!%pvVx%73k7Cml{K_n>5Ry-$UrHhQL<)A#74qVsMai-8xWFe62?ZFk`;t3$VkAEB{VEzHH;b*lQLwP86p~%QjCO=7{UTGFh(g0G!T(S8#7Tzri)jc*SlZs<WW^sk89dPBG#rs_}6!L^V@K${B?$bO++N2nf-ZsWKA}b8Mo(up5-f7<9x3yn(MBEa_FXa7h=X+o3$~CrqU`#k)f)E3FD5UNm3I^m|F`N8X`3^OBv~3y?*<e_+tTKn%NS`sMxg|No<&!OpGQLGAdG%Ns}^RL{c=0GX`l!%vrNUm?X@|uI?6^ni~3D'
        b'iLqiRM504zG#E{q3QUlV88SC6%|v9A1t+?$rqM>mW{V{xrjm?{1dT=+8bm83W(<-Ui(tk!k})ZS#Y~#TWLUE{k+EVkOB+NYK$20m#?);Z(925(F-Z)hhytx%S`0RUs1#*ZJ8K7SWq?x9tSHECmO~|IpDZf`NgT6578c$~xY)2`E|~=v0u>5?ED+KeB^Ng+1)?d97|EkCF%ngVQA}oFfKZGSX=cWZSwKc*B`Hau)JiKL8zl{~Vxt7pF&YH0CMlaFK-ffP6lQ4@D8($x88DI}Vv{zRteP?yfYu5rl48RxOvPfsWY~=n8nRkuf;JK(Qv$SY8I~q(8o{waQKH#4iyAh?Y*Aa%pXXjZ*Ceu$vf2|VGK!7!kcgJd$YDWHI@d5Qq)JiLh1OIVMyGbUXxa;6#T!X8B_zJ>x%};RY6|k)%A%0Xl(Mv9m|_zIM_SEDS5l<gSc3(F5S)_r?#Zw+f(A1m#ja{1*fzw9iVVXjQ3#l$MlE2(Z+9bRStOE5ks`@7F?HPv>#jl&StB-9Atff6q{h|xyR9-TREeWkr0sOX7@-Q2Cd8P-VKf#)GQ^lRHWOH-H7IP%nlM`^rY$mBF$zl2lu0yb*ofCRH3^Lx21+E^n<GW0GAM|MijXS=%Cj>8l?fURnF44@fC7|3iZp3Wm`tXTNo12zg-mR0Y@|gZ$ka^M0~QG}VwTBiGK{3WxJ~z75Z-AmwxqR^(FTOnYY<daXx7>`i&0ht#-*~DqOzGnhOAMvlS&byu~DqBsHrxP+OBQQoz={mqgX<;T8kwjQ%$xkTTCdu*Cg`m6ER}cl^Tl1)NMvfNLDn3v|3GUXsnxP*)>Lrqgf`!fGmi{(QO#2Dkd7#m5S6xF+y$sJF@cI4<PazDX0{!t2J-N?8&tju$rT5GZnTa8$DRb_m3@_n^0+L$Byl#iomRD<Q+8{wylM1OKhwuOjA>4+op95fwZdDA#77+O_KR-o1m>iw%W5|jkOF}17%TrQ5!_NN-JWc8&<}#Mxfgzs<~^M7_GCc&Ft77Omby59gyuOYO30ywH4Zh?L_T1imzo>(rjx9v{fanR?&@ew=`|IZErstO7=?jMe_ox?b;he*SOrPSDeMIMHt#NNwKY@+A72t)o80Gv~3f4ZMJTO3@Zk#DOlLiQDa0{kS!Z*TT9z!_X_PE#jR2{ro^pbY>I4(wnbXas%+X+wgt7cTF6^1iq<8z#RY7kMxupL'
        b'wxelVMmD#bS1B@LqDxU&RWnJlu%LN2R0_>l(E^yQnOIV#sn*?W<+fIB))E4?GLlWLsBD7Rt)pPAs4Xz9SSTxPl&0BPwJ@PWQ#EQft(z3e3d0qRl+32WirCbwYi6))7Q&lUwgYO~+ZDD_g$l;XHl|kFXp+%w7SXniVyzXV#%fU14=vVjCUvpAy2UY|)L7Wmrj3gjwMJ^e(>E+rP~RYKvW6(sYiOW~**1zcEoEk{irTV<qZPKw7?DI&Rw$t|YbG_LZ6s19MPdlHF}1N%EvVYjYeliBlSzz;sHCFPL^Zj!wdUBpiQ1v<E7;jKTWr1EU5x8xW~`xEvZy?<x?;;_(rj$C^RCgdn;_PL)LM&1wlzhuC8H+W8&S2QF%nTEhB8T@wHj!K!Ky4;Hj1%hQ#GhHXvT`vvWv77?L}=Vu%^puHq<sziVZ9^D{YNHY?W;#vZb*#sYS6xZM89qY%5}$R@4gBVxrnDp*31G7~5^SHg$|s8k;h(%52nRYNFc4#?=+HYZ0xqnW>GdWh4xyVzx0^iWJ(mRuzpxl*(*IGHNz7ZLvwU8q`8XY{_O6R@q7|ZJKJ06^)IksH+-?wkuJ!7RHNY)=H5zki{jcHpbL#s~c)0*0we_jbPfXp;pptYbG|?Em)0;gHfw!w%STcO=A>@R*jk_!Wk{AVzfwT)nc7?w=rrpx?HOen@O3bl%$!33N<rUrYWe_NJ(TeCL?GphKh{r?kSk2R%I}w6|$>r)Hcd7Lor(gW=){Bro}C)*jrV!whL(5i)|V<trcnzDQMXxuv<d5O{#3IfLb+dW@?SGMOwzHBr6mW)WvMAnwdprrYj0<SSc;CjaXAGGPGlBQBjhuMvZ8gQ%SK!1t@B4+Ojo`Mo7jeqT3k78wmw!32JPrVyhm_ZOySJ(W4ltmQvM5OJufN6t;zICdwNY+P2#i+azk)XcdB$wHsPBM%!#fZ52>#8j9L0YBnI+qSRw-R-}_{v8-(yQfoqOHma*=wxZY;#alyV4QyJ*#)`yPtX3$rYBW?88*PnIv1-K1*tUx$6wMZ>wL!B`)WvNk!nS6jnX5K2YAG$K%*LXqqN5vTR9Y-njYchEwTx||wk?X#%!RFr+BFu%qQx4~MYbv=+Qzjq!BI)JjilO)VNF`LtZ6Y=R!d{1+}Ot23|8FcjT<qM6qYK+tYX;MqC(r2t<AI>LR(2iuvREWiCZ^?E=F3|R%vBpV*x->'
        b'Vk0SwQAV=MB~b*M7}RKu7QEWwS52DCjBR61O`0kyi)?B&ptZ4L*sN+{S+z4Mn^tW?g92pQ#@31|)LRslS}au?7O}BXMoSTB#Zf`FOCn&=Mxw^s1Z}9=jT=c+4VtEHlN3?3ZERH<(X<teQ3Zst8&NXFlF_lK+KQmXq7z6!M2slLi$=zc6w1bp6eLm=jEQ2{NRq|`O|)%fjBI4licNuwEk?G%jg76DRAQlJ5u(_|1}U;DR9e`JYBo$-(QDUSlxsv(ViOf57^u-wFtHS962&l(qK!#KvkHx(im{7W$zn2Ej9E(-#*<@XQff?XipHSYj9DvU(PE7$sK$*<D8`LsqhiJcvS5mUgfNvBh$CZS4QJi1(wN#v)g`E)iU=stW@NEN8)Ax>W~wBFp&CVt2C;0BZM~+d`$K=9?=$)J*;`}nv#ip_DYY4yS&c?9(UjTKVzyS%yNj}#)K<#cwu!K8rc*XisLZA*lnPKNDXEmr)*GxS(ugxnix`N6W`j{dvKkGFl1daUjAK!3RY@}&7R91tD5$L_ih~;(HX}t98Y5VX7}%_9MxuzpP;E&`s1zi%OKefHLWQrkI&7f}QIaXMe(jmI>4wzUmXg$CVu-b(tZVPP#HW6|^9mBwp=%nMg)?kL6-L%JEvT)Eq_kqQNw(BhR$!u8lqkrJrHxIfqTAb*iVZ_68&*(OZImgiGMb5`QB+j~N*b_jfYfFwRLoGqMhUePBy+f}(Wv6tEXvH-Rtn51wly$F8z^K(m26^E%C)x58*Lh_Rf5HfV;dGKh?KT0Y?dgJgBFO<sKHn)NwjF9Euz?>U_@fYXwgxq)hS|;hBX95sU%3+Em4s+Od!fE0!21fOj{O$l*I*%7G%&%84N<0s7f?ggGMY?D#fiu8)H=!lWi4@nMlnjlnt?1n<7YpWkQTXNJz^mX*9~2l)*xVYg1A~Oi~&Q2?;P&Ce15jQk!bYX2B+rt7cX;Rx2<oVM?Nm+iaCvD6N!R0kvBdvue??TBB`7)+1Q81t!TdvYDvK8CqCVQrKHIQ)1g_HWtFQhGMZ>7^c}+YR#0!qitGD(!ouIV4zmjTG2#VEv!|s6%u1nMP#-Djgs3IqhkODqR?W=B^H#%!C<wGVxq<pw97>s8)Fr*wv1E^sx7N%YizZqXd6UZ0=6xp(GnYC(pfCiQK~di6{$5FB^zR>+eM98Hj;wTwn(V8g2hQ>wxZg`#<8ubEg6xp'
        b'TPE75qQ;`6CTvj@GZxm9RT{Bkts0D&sYtY0EgNE}DuAe@ErQ0zF<LDavQiOJWDSu6K^svUMG&J)0Baj!lWc9VQc+q!tksIuO2V^cHpK>wqgsm8YS9+OtZIWAuxw~3p$f*>tzxmZDK<@rH9@ho7BQ`&+ZD8G#-zotTEtq77LwE@l2F>ww8Ca$Ya3QAv{?<N7{pRq4XBJ@jj^bTiZP0fXwVppSjnkK(PFfgB27q@5gN8tV^$u<-5F__EsD)75@k_Dnzq=~lQkMGjiXvjY;7ARH6|>Ok!g{(F|{SF7B&jWv7=Q+l!+valM`l9Y*xm!Qe$IQ#*!^)HHtK1F{)D0B@{@NQHZo^v9WBLDnKG*X;!eN$yUO)8z#~fVlA+iwwWMp7E2m6ux*V+i$GC}WZI2llT64|TE?-f6^v~RHYl}8Mk*?qsH{dYjiRX9O<Nj(HjEmI(X?%?8(6bZLp3o*tWug-qLHFDA`P_$v~2}Ru~D^*Y?Nz8(OB9^s8NaqW~FI1RD!6qmZ&Ufjab#B#R;*tDlKRW7EEeL&|4PLYZju|t)j@7)v1aUC`pRSWTcHLXbrSlHj7bhAz0K_(k3;MOKef7wxXiE;TDatwHm3FqeYD}trS_5n?^B4Q(DChEt1OAC~CqRNl}(cTScAKa~sXsQ5g|7Gc88ZW=4S2DQ0R+n<7QCDGX(pmTZt<fXrs2MlB@FV;E*EnKB}xVn&FeF+~wZC=o1dgxE4!7_kD)35}9u3AB`GDJ)V+LSl?2ltxH~3If0cR6|XflM4(Q7|em9kufDHVm2_5QYnIE5W$j7NYX;t30T0=O%hEcN`{Qg(FUd|BGQo<(n>WNl^bBzv>GF9Sk?<{TM?p@VxqCCG#bSfN@TI9)Jld%YD;Lg<yCf@Y;BE6YBgZlmeWFu5wc*(wkd|jfV5Z3l^Tp{O<=SEV^S1`WJMUTl4*uYWs$RJ*sWryq}C|f4MxT_MTms7WU5F&8Z6KegIAimlx?MqtjAfK$lE-PTJ<>EvmIiv?sI1LVdUD4{IUK+KF7A?+Lm2>hU+$?QIgumq^%YzO|e+fE_R5~QMN6ONo1fa8Z1SmQxcR?B?hET8cbr18BGX4k&6(^GPIj_yIf6b^hu1`%2o?nEhV6+qR~+ips9#fqgW$aH4td1*wH7P$yq4d0i$3kHRO_Qp6b@#MU>Cpx>5;Z+ZZfZreZKaWT29nC{~2UizN}ZqQ<dk'
        b')uO3jHYnJr)(T3Rv~6P8+eIuW%`K#{QKXs_K!nn!5sYGrh{nWbV$9GGn;S%eQZU3s$rEVE5<v;HQwuCKnvEFPlA{<x#!Z6JGZhsQnJif_7Bp6638E_$me0DoD;A9uF;0;RBf7B5GB8OdnQak9Qj&z)QBjygX@rX*2Bj?;EJmzqEmJi?V-sdnv7;rLg*H;OlA9R_Yv0QE|9)-pTP0;!QL?sTi59k&mL%GTyqCwzx3UT~QMNHvh|w~tHW0RG*rkJ3EQw=d8UqxDOHyh`sHkSsBt*6&MI>al5{gQS3TDY@)+siKwGoLjAQEYjXWjlby-Ojgd%38-ZPP|($s!PraKal*ZhhxCGMxW?HF%sJIO7C0{g8}AQ2#USuIv%c7te~l^a#*LT8*hck9zGyLTtm!rp1YhXx8rSMUW(#B(nt)w8L#htZ69Grdvd7V%jP#w#H4M6xNxGWeABQ87(F%AWaraNwh^9SC!3UNo-XXEr}@68Z8q3J7ZW`HIb4tDJYbdDMcGeY!(g6((q|&mI;-mOEnRV7QlZytwcqrwW!vj+9Z^%P?Sc-kbr{KV5kdJS|T+R!)O>5D+Z*-Bx$zBv1uZr(Hb#W(PY}mV6d1iqQ*6&L=_tqMHs$vjc6#$izd#_q=?sMxfnH)&}>1pYO^gHZLCyl4X8GzwAhBywi?7_jYhO>qiv{&ts2%XsFK=^Y-?j^X4Wl=i(@iVGisTuWsI??t)#{+V`SB>8xe^yCXh>P6=cmQY?_uWvSP$-ts2!v(P*qih^AXJXs}e8tXkG9RkUkuQKHaf#iF4w%(Bt3TB6pASte69)DqaH+J>WQW>zV*voeJZl-ZTEwrxSAHK0=)T52_ICe21sg={NkOE#=UXxnJjv{hI&M%x5UL0ObFR@+NqYSD@k3eB>Oio;P&wJmL96;W1=s5ZvYR2GE|M6+dMP*S$kNTk$SHj7cCQfzIDSs11iWU;kjO{-RFNTkt8351d?VlB<tjR~T)LTV_*QKHz{HqlgQ)`+%IqBblALujz2MKfb)sw`BSXrjiV(XAUrh_p$o8i6q#-ASmUN*Ii4no~-~OBj;2B^j$4(X|%XJGx|sqSh-$qM+8Iv{b`ltZPL^wkm>EjbvLUu-UCM8x4kROcFV+(^D;y)NK`wCZwwxVXYOhX)POL7Lyi(2DULttwfq+7O|+?V{B-FD@lsBHlWm+vS>AfVAd-oilW%jv1&Hb'
        b'n$k*R5?IzE(3?!F6=NE#L?$S$8be~VXpoVKib&YC87PKetrTdqSv6`Zi$SVpwu=-LQAvy%#*L$DDu}Tg8%dLB%o9{qs6~qfOh(aUwu;eaY;8uSSw)&QqhTbel^ax2S`5oshS@DdQe#wWMk^JH5V45KCWNvfMHZzfQcQ_hh}HjFhMVzjOl$$MemS-xwGvjOwSd~2C5n?~rqnATTFeazT8*<Tl@%t^7A+b}A&nWbl8kH?F&2%Aq>Nh<TS=mZXe6J#yCX=YCBGWGD5@ycP*7;nX*Hv58(7-VVI+;CY@0^LiY+EI8cZ^%qhnSLMlqvBSh13#Z7Qu|*c(=~R%II&+ZByfl_MIMt%Yo?YD^~73AQyxtZPJU6<cgeV`XM$mL;g5qeeCe))FH&O%&N#SW{(fnwgCz8na1_TPrbG+L+1;G+1ibro{;jN^MFSn<=tdl*I)KHB&V(M%IK(P}nGiK!~L!wkSxXjaaFy3Mg$@#WKhg)tFFXv65w2l8U1nL{ezA63WG+YZ@y>siaXQjU-V;QAMb$5f*}iBE~Udi8Ydv#8F96vO-!Cl&qUZ&}>?YG+4o@G;3^H$!I9hnxfV-EjBEvD<opH7>#JFMX^>b7TB>;Sjt7UVl5`IsfCENCdo21XuzSUDA<UsY{=HeC^j0*nAXKnv|AM@S}lUYS}hP716G+}EGe`aERkZ#hGf$#8i=%%rb;6ivm+wJ(SnS`j7eD|X(+UojRvMw6k@2?>gcBBb4JP%RWTM?LA6*=NTUic)@eymvM^e(hTBP4w#5-cHX)l5YKn-lLJ6i=)QPfLnAM4Idt<GW6xl;dR%Vrw!60d*mXlFQZtjxA$}=c7qN7tF(Hc_I3JoMosFAX$s3h5GTN_vnv1}N&qT3ll#Thm<l?Ia=L25M>6l#rDi$!f3lUqiOpw=qJ#wySRR;bk*ZIfb6klNZNvf6B$MKz^Sv|B}Oqgo)M*wIEUjV7ovZKG(dV#Kf|q|He(m?f)fYSz)V4WmVDP+~P2W-Jz>jYgtrqAf#HP(~9VQIyuk(MlTAH58i`#S|JeX-$e5qZlaK3dS`=GBIOJ*or9Fwv$Ck3MR#|L5oRRQ%aF&wt`C-+bJm_sGz9PiU>5)qD?ky6iKvbr2q|)mW`}$OI+0!(J?U=NT{eaMMgqMktCv~!UIASMHtPNSW66>O`B$FD-~cdXuxVUsMy;^EfJE`S}Gz8mNtuR6|7OH'
        b'jiTEdTNa9qtZFr4i)<BRW@6M<qZUn!R#GZ8MyT4vFxo9q7BnVVqN5udQLI#IBDRoBV#e6in6}2K+DloK7DzK=Y>3IDMWU3EV`hz_)KZzW+eL~kji70w3Zs9;&5~r=$r220gJ3nW7B<PYp`mP&Er~KUX|WjFQEiQ2qhUy~w18+06;X>&lw#4WsAg<KM585&qRg}#WU-BlTTyIkBGxFyR9YC>po$Hm#>*O(HK~(822o}*i$x>^YK=h}GYX3q48f+5&_>3RN=TB#lxr<B5Xfw3KuV2Cim_TXqOr6aXsl6f6i8Ub77bCV%(PI#i&BxYDYR_XC~dKA7Mm+6lUkCEks&Z4WXftN4M`@^6=qekK}80$N{m{B1j&MnB!-~SRBDxMk)&lLp&(Y$BC(TW8)DE^CM?Fr3Q=Qdu|=pN#gaC}TSkhF^x$82Sf)iujf+K6RA6OB)Rs!1lWi8!BV@&673JCzSjMAGXrp8(+x%ObWhpQ=2B|2RwXL;gD;So<g=I5QQUx-C$*~)46;xSlY^=d;Phh#C*4Eh4XX@G0A_tqCkgb`HwiR7%lUPNYX4OW;Y(E;d+i{U4i6a08k2`}aWRy@=quZ}7v)IGP*;v%uH5+PdkQB|eWQjMwI~nDfRhvFLvF}qQQrKIp(@PT4u&5N9_kVrv?fq%!XW+#TZ+`M&o-*rlN<M3pK`k1MOoYYx+}gh`>!p>>-Q6`kuyyj=kSH}}ZA~JhMXN|uOvP+!HH{la(rVGQM$v6Xjkb-pgH)SVBD7mYsJ5e3N@8J%EJ-nzveRNDwFRn((W##|5tcTMqfx4;#-hp<wyFZQ)rnd$ErV@EnrN_yYeut4ktEv_Ow%zN6q{vi)f-HVvqfPPDvetaqRlmxw#5ZDsTwTHecPK-V2o{yRTj33YBb6uM2cytSwy8Z8qgG4l?p^zC9-OxVxl8rp{&If7SXJ2C6iVxmNOvDSuM`a#;vZ-4tQ2h%@=oSH?Mj+WV{<TOjKE+V>A|G(`J(;y$a-{?zc5x^>oM^7?nX<nhKE>sC$2V&F0%W5542dzn$!DWX7_Dny_Itwi_tD>%7&n(y)}v`At%cfI#0_B*R99G`MA-<Njz=MS!G+rJSPQpOXw`i?m<N49baHlgC9&dzn`rEkRnwkVg9VWVxcHOdPZyiqq>e5h|shN`G}^s=nz#k5*9A>k0i?`h<tUa~F*?5F(INRFeUuUU3KpFTFE&'
        b'-qPiJ-=A-z88*_ITG@?5MNMSUmP*N@t(Y>eH%JVy(!pNN*Ld7)9ZC<&VpO7ITGCcxq{W%FirB{6Qx$}$!k~=_B3evsH8zctAdJjW_g$qjveB8An@Ltg#%-|{*v*zqMuRf5Y_)BaCZQ^jSvEcHlw?@o$Q-&+nP3{ovIbhPG)rzNO-K?6Bw~z}ie#I9<InHu=6#X=^Xz!g_F&gq{L|7kcR{7wa^GqU8paKzMhYS+YAC3dl96Q1Ps@ImnSm8m^K%`xw<*x)e!Ds-(LT!ND_ieZyxw-EY*n$XsD(+tRx_TsbnRhXdyeIfKREF{ySupq<%h-AdbXKttkw4U4g61SBCk2x*VhV^7+>w9#>M23s#{fP$W$%*=q!kR?V1Nf=>DI(CQ$m7iV5+tQBtj{9<#xzpNY@bee!rT`$rbdRVa@o7Ae0k@q)gv<P})OV>O46llthAekBwbpXvPiS*N}ES1S*QV)S4}W`vWkO__;YDgHWPrVwo74YTOHg2at5iw!WYp)6uS<%(ND(sF?CH)mS3T#A=!jBhf_1BusajrUUuX3mN~tKXZQAr2PAWwOe8?2P+*kF+trdR~cNmab0%d`~_BS%yGa767mmHoqd&rfc~wq1KO6`NHl$%6!he$=_K?-beR)9>xssDf`Hrh-}82LrphwTq3FFvEd$V=@#|hbG!Fu{3lz_5xdR=W;0BgAqWhQ=idtp#3`psGK#=arp`UOnUuAFTU48AT#VrluKy-5>knq3)vcOhb1GX=JNMb#+qV+8`R3G7s!B}X;^?9q?lBjAzBtd9c76GzL|7;(2&)uU2w2IcB_n?q@%pRvchdYW8i?Vxxyw<?%a+93c7<h1Fv-Ebxj0$#GVi-+Q-kNsBs4`vMG=p6!5m2nl1a%#)Y*Ymx31?3?GqzdwMMjUMi!~lm9<0VjCRXysKVK3tV|Ei;*F)EY*ffKEF0sy``o5S&BV#1$fS=|9`lD~h{HsTNh%qe@vgz)_7}Txftv}Au;@1fkXa@SCgpOrc>#$>f|~&%7?c!!cN394o;dZRzrNFB08|8N?CiPojD4*3ZKWT!s(^y5dX!WJv>3%2?(Gz0$*7q`T40J+i%N#ENw$+#O`0Mli$xWy8nQ;Qw#72W`K^Afw>PW%*IAN^Eo8QYp)s^<TSkdZl4>eb6r~}QwmiCLE`p^Ji&(!&c5OSVxveUU^15NB7>iok#Y+;lR>SIT%I-C~'
        b'VFD?L+7er7h$hr%uQx2&ojN5$MHK@@m}?vR&bMiQFS_-Zt)jG;+BVEgmaWaxY>8%3L9vNHX>?t8D;7kiC`6i&T{bsuXdyHj^K`OmXrm!-y|*D$vKv-qty^YLY^KH~w#<1OW2V7M3Jt1lYCpfe#yopCZKbOXiqRO<u+s<(q=Z{&X|)lmA~w>^u(DBGW+_dTn=;EbQB}4pRF;XEENI(M%GpgKn3HW;kG48iVOT2)*=e&`X)!^oX=O>Z0@LvB%`LRnY@w?X*s^4v^6idN)|u01A*rz@#bPE)HEIbPDUO46wQ6eGv0Eq!mO@CtP|5}wDrpjfTn?p7rfIQ?R)q<qmeCS|vP^7g7u|C-f<~HUqiD@Bh^=q*s@&QV3Td#!*u-o^%v(m=MXMWQRf^UlC8kpUy}r$QNV<5@w86AS1rt^Q>quKh2^%C@WuaMF5havcd25kqrV&w%YAjVHXsI$0qN65_WNRWbOIj;s229G?nOT@AnM%W2%50_y619k$!L%)dS{1VRwYKGrRGA|&Hkoc#)2*`}!P8+<Y^1i#rof_tTh!fbQLz&%Wr`w8Mz%KF7L8Pqfk7dZ8nLTZ#TATdqQ<rgjgv$aN~V<7Y(;FW$!1Neb}OwZTM9D6X<JQ=i3-UYh)NZMC7Ra8)wD{e*o$FGt))pct!8XhWGiVcq6=9z#-gaKFxEA(YQ><V6=K?}%UszdlVqSwg)}UYLS__eQBko*HH%SEtR~T#T1eP6qecrvRW)r{EwNHoF=&~#!Lf}@lSvv(wAF)cP}Ex`R@kLA7|II9G%ZnEL9&guY_zgAt74jsie{yiP}xnJDTPL~(zY!FI#Z|lry%m$+-nJ{O{m-E)pHsRV%3WqRGV!HqikCkixw>!O%X~{0ksn~WW^@QiyEY?#G0{+*=sSCY-=TpSf;{~%%QS?+D2B?*)&^HY)zDzl(nU;64NP7TNxpmwQR*<n@vWd+Qqh#r7%oUvSpc+V5tnOR&9(;Set6V)H0cgGb%Nv(niEvMO#!>vNoh@&6SKu!i|eTOv(i|+NQLI+J;tTY%6S|5o{@&S{X*6C6P8&HdQTPR>al|ZEdg{8w}dPTN=_@+Mv{I)waP|jYdl|RM@PInKshOWfdi?%+;vKvur5TtjS@h+D&aGr6Xx7HHfIft%9wZ!Lw?c3AVI0Q!=r#TV)8cwopi-N;GR^nHyS4q|DZ30trhkrb0<ZiZ;|p%`rBi'
        b'H5#q74AjC|l}%eqVwp{`tw}YT7S&O#BVks^t7%qb+O`8|M7FltqirOUOu<P;+E&JtqY?tvD->%Mro@UQmdR#n*|M`TjKeh=$!x0FMX|lb+Kr?Uwj$MJwk>TIs6^W^(PLX0wUcI>NYR-zl$3*Ls)DH6HHE0eQ#Fl^Gbq`k8%dg?+BPj3G_`4_*xL+^rj)V>2~w<UGg2j5&_f1RG?Q4#V^-R>Y*LL`shJJ7HBqsOD^?>&%^Mokh}A7MV@0v8mTZenK-IG-$}1GxQCMh=sv|{`(N&GKLn7L$Z8n2UHlbTfS&T-tB$lyJT1aL!GAS`EHImhe(<sTSMzOS5ttQ!)irFoTX_gADvYQlROKRDcgKF6gi)2l+YYSPhn_97~n`$wvRk2!(V{MZ#*)>U8#Yh^J5L;^{w6$!lCKN;((rIl<YQ?c@G|{wWEd^$l8j@vflNyG!Nwzg&F}8}aZK&0<S}4R!Q*B1tEk&$}s-qBSqN+@RjI7&9l)|%RsWQcdXwtJJ!@IIrDqA&TZD_X9v|~oK7B<18tYW5EjjURYv9M^>Geu@>REErrwK7dcB-q+BHc(QHiyL7qYD`3FX4*EjOxD$*n$(8HY~S<V@)YH>W2|c|wAfbIkftS)CR%F7)I?M!v86F7Z5q@>ZBb&>YgQqm(Wb0y+a@pO3$!-b3e>fknub`g6IMtjsH{>+2E|2IX{?Gesx@G>ZH=w8iM1NrRy9>`>zi9elL1LdY>P?ib+*m@o5i!(ZM~U~CtD3#zqeS?RF#Y@+R>sy!K_qTu|=d6Oss0cgGwTjWnzt#YHG|phUjTOcIz=!98&#hq2p0?8kBfj09g`67}8W*V?kP}357`7D@fI0ENo(9R9i^aBGns4k~Eabfvpvdu}@vJYngwyS}Im#vR+xv=H+M3ZrUhDL%W#SJnBpqGVZx%YBU7Y#kq3YEn?Q+i<LzbY1daM)<p^p8YCO%eAi7(sHG7?5|DziQE6AsQ)}+xwLIrqR>?B7(>?A?Oif0`q{)m$lvy%Jdp(}XXSL3LEIe50*405pZ!P(EMY(U)<-Sq2Ok?L6g|t$X3003I#Le1h3<Ti9$}=|Xy<~x6jxR8YJW4EH7WrUwL;=;2HNd&?C7C#H&%2xGXLYO5k&P9KlueBm>8@?&xvE6#x>W4pMWV#p?%dV?T?}ge4ZB96KD+fFXSPL2WvxkSA_i4PhMKZVLr|8{CL6BQ>-?7V'
        b'vTaO_h?@U>+j(;stU{w<Y-|Q?l`0rWqC*Cal5C|%`t7(TNXVa^b06Nj7_g+G(QTK`)r}g>1o^IPm9-_dHKaD%Rt>8anu^)7vlJOyF+fu(qNPbPVvQD7(!irlV`X3!hMG%ljFz?`lt$XoYJ+H~#TwR)R>+lWCAMX2DYdAhSlbq&#wv>`s~EAPXxg?7ZHZP|W)j%SHD=N&i&!>~X?B{?d2@|qw%IARQI<!LbZogdY<`|RUwye+S6zAL+LF^SQHrvtR&VUvt)I){d2U(Txwh!EWRjbm$+lM6MKV+?J0R_>P_&XwX|Y>vkLz2NQ#LGX7|?86YA@Av(G*n@6#-*QB#K*N3Mibk5fj@sDAveyZMi9>ckBH3dq@%#ZCe&9#>K2=Hrj2YX|lnYrdC@KZIMeg4O>>*Otz>t$Wf|`7SKxBlxVlP-CI+R?RM;nbNKR{w5X<1u@m!;Zx&gKqK$WSCZk0bqfu;~$5gV5UEMd!X5_>~i9ELEXj;UTo129uWunF?l;v|GZ=0DgAlW8an39l!6vbjhm=uapDP~y3LA5YbYGYF~X&OTnjg3)kY*^T=QezlOjH3-k+FLAHifx3nZKRfMXx7z=*iE)-)te|}jU!@&vW*snB$_70N+n{-BSx|+TPak=%$C-GMSxWmmYZ!`Hfa>0tt(iD%FIOCwPhl)SZIxu3e9V1u}GCYrFMczu}LkVwN));BHB?V$qk^Dmde_LDT>=L%EoG7rrSzMvJ+~RZ7SL!Ow?r4GP5x)wn?(G(Y3T?HET&>h*eN(*dtV$+Q}x>qZ?K*$|^=?T4;ihrM8n=s@RsaD%r3tt%$XX%qfPgn21v*wq%B^*_2?TLsB%_t+fhUR*k7c8qjTJj;hH!2FjM1C9<0pY}&SLQB9Eyf7koxjg_is+GMD;Mhvql7RgynC0jvErrSs|wl$UuSgnRwwQFgaY^Ajn%4*nF*sZl1)-qX%VPxA17@ELIjH))utl3#jvRSAU*(TVk8J2=6rfL*5Vl>S~qiRewiej58A)859jbi~sRidp`sjCQr$!(=1WP%{pBGI-DqS#AeD9AC8SrUJV-D7QxiKznpv>YOmtj%7==ljEUY9^v=BQpSEq6)=Pv}(~>*tBXkO{*5sMn$%4(KbxYWg68RQL@xn#KNjAv8}RIlB{af1*;`#2`whZtZidawMMoLjg6qS4?3G>*_z2TvYQocaE_^#vmdD6{dufw'
        b'e|eoTMQcW=Ha4=hYb!KtqZ=kt)@5a_5=KxKnA#||))=A^);6LvHcZVX+KM$LVB2DCVw5JdYb~1%DoB)N5-hB1O_IjZAehNh4GdFe*wkv%8H9+HHd>0KYa2xgC6$nqZCf>wMpG%6rkP4e!6?XvXf+x{lT3{jGx4_~G&5>ZiBcvYj8qXzuDL{kMwx_|w5Zz_wjxT@Yb8d}M#Thc5|)u5kz{KXV<^PY7=nuvCNm{}#^$L6SX%)YLX%NNf`4~y*3$-=EsDW438NW(*6-(b$*8fC+XZBSTNGjz+OkQbN+}Jo8lep~n;TM8*v!nbO<>zeYGgEHGZi9(EzQllWvc5bs!&Zyq5z_Z(rAd%O43SNOlE3Df&(Rz8)+@1#cj5rYF1$(sjW6Oqh{5aSxlo)#Wrfqs*Nnnv?{i07KE{tu%^vIn5-)$jDn_HL}fKiqhi&gR8h4?NinT#g{+%cwu;izG?>ycCQzcV6q^>UO4+cjt(8o|wlxZ7+J@TDCACSjByB(`lxEV+H8q$}Rxu`NZH%R0%}mBM8!G~{NLfQF+D(ko8BC*PHls60!B}c)X=z}QhSCbdSfnkAlPs#Dn2@H-*eWy;u~x8}jca3T7B*93NocB*Yh>0_Qzfv{!nR~Utj$=}vV&0CvuehRVHJ&SlWL;1jFN4#DYiDKwxl&$jAGg~irP#R)F{d_wkTH8V-<~~TTz=TD@ayK%^0T4t(vf*S+ce^qbS8I1sYpzEt*?4t(3~bv0Ft7K&_~4EXrn)m9-4jnANdOV%ushwu;!*79xtq)>I<fH5R1B8nZPTB()lm6oXN%7O*R2nKDMwW~FRp6x34{nM`T|w%WGyow8M!NvhU$x7p%imz>U;i$E1YYE7_4F}6+CZj^0IWRjL5R$*!*Ya4A*im^u9MH^O`Rj9Fx8X2@|zpnRlTGACln`GL=z}Ap4h}udNjY(0WGbGY#G+1VWvTI5KAwbg?oustU6h=(8_qv|h#8$NhF<D0a@b+zcCRU3QXX3YNHp};Qb4`_`lVsLQO_IimlE_+2k&UB8v9&g9YA)vzT2oqrfvapLtQfUaRBaU{qBb@(NScjp7O5cBwdSSUTUCvdYg&90<EN|}5un8(Sd1NHHY_56P-RLNcQ!i2lu)d1X6rFoLZqa@T4OaB+SF*tWTtFY7BZQC95QX9#7x*V8I5X6%(ga-Y?`zMQdqRjwHC1zjcrAu)NE?S79uy^'
        b'p)S&<!(f|jRc$8LNm~Y?M%gW~wE~7^YzCtNMrv%u45r%(ZK;`CY@tn>g)1>k)NK%;r3S3UYa3dPQJ^eQQK+jB{Bsfz+Qn$mtp>E9P--@yQXr-^ZD`wAF;JG$TWu9vNmXka(AgUyY+E)}#<E8%TGqsd)rDqL8Z4Hz8*5`Uv{u|U<|$1vj1o~=6*5H-vWiB;LJX=!Dq^J=Sc0fUqa`V@t0<-jR+C#BV$~Xy%%)b^S+=dRsP1+?cPf>zB`i@t9h;`ul&WUSHk(Z)YiOd?g+a2_MH)j<rbH7mEwf3sl8q+WLTzcJMHvlLsbgst1yL1|5iFx^CaBpqOc<;i6&T1`OlfK?nF1_P2Di$&Wf-#2Ng`BfrnQRL#Wfk5B{q`@Ljc(-jijQB{^Od%^4ZWr%~iCUTG~b>vuZXHDV4Q0v}!VKF{Et484zrnVzC%CnL(`@Hlt-Vv8>HnEuz@8WQ>(XV{Ni*YJ!VaDW*`$+cvBe6s*Zsw8=190co`ZO9}!D8rn87YitxkMm0rP(rBoyiyKtJHVvCXwrx?gMYNj@rmd7KVvM#?Fj+KJCMerlqfx0Kkgb^7jhT#Qn{A{kQK~d;1ymS~kt<@h#T6S>CN|k+v8@J3)MAW;TQb<%#MIj+q>O}>rb&rSu}Q333?(&K*1@!GLRLswVvMB{Z6=D?)g_~8h?uOKN>Wv(RL!kZ6cl^AwKB-bX|$paaOBM*Y_gL=w$Qa3T3}Q~wuLpSHjSXxqiEQh3N{68v|6#YF;*gtt%}B~22*V%D5Wu5P*!FrkgO%Pe&FSeTVYxtQcbHQ$~7{}6{VSlY>`%jX#y>wltcw;v9%;2wKA(1t!%=DAT_ayq)jwNDFZf=$Y~>OiYioMX)$WQ;@GYlA|<AVi&B{}WhM=(iq;~rV!>4un`o$ueB9VIv}B^%D`Ra5jBRXdRTYzJiZzlfSgK8InKdTbiY8kq%F=2D7Pf><l@gMgCQWF>&63R8qim6Eg9@mtV_DZ)=BhG*D_OFDpr*xUv{sF_jEryR>)ycHOGK<Tqit9!DryojSz{%Qwl!$l*r?bNF_5fA)TS&}M5&gv&5T+~)fP=eB(RB1XxmygfQ_<PsM|#tsMJ)N#b~yY!J^iSY%^O$6^f=7lWNI>Ml>4}ES0f{H743xvRaK1w$f18R?)PZM259PXswY;TV^R(#woLHSO%;aOc{k{Y}sVgs@pSDYBN(aF-*$EY{g(z'
        b'wy;Llw6>cGwIQfhB?_?Bu(h$Nf{e_QHdf4*$}(8W4Pc2TR9k2I``%J$sIyt9qMFuiLuDj24J@W=6dEaG8jVI$vtqJ=SW>fAZ9_VBe0%2GXOcByt+q%8s@jUC%+lGU+cLHlOspj)+eB@s+S)57HfAGQtYcM4Ry12+(oCpp356okRVgfDwx&^vlN4>MGHYdmlxjA{v1&D9&6v|>YE1-dZ5G*;8r6+sYBmiRv}n{-L~1HcT3DqT#-O6uwu>~>Qxu9ZsL09?nWcqoO|rH%V>XdkVJ%c+7}d3n8)nJ0Xh4|JYSc=xqP2}`3~J2E(ivnFD+&{6*$pNtO@eBng_0tQN)*h&YPAdvQKHzS+ijz2Hlo`|6<b!u%5Ao$H3GJjC8*R{vVzoFEE`x=v~4z0?46}s6|lC3G)A^HjijYE)s01|GBq}hwv9ELXrQ%})}*yCskR2ujT*9Tlt>C?HdfnIva=-0%~(jL*;s{JZ6aET)M*+h)eWOqvPjC!A(3KQnzGVqsE}1_DFtn)WoFs6V=}2}szHTg4X7DGsA|oHV5-{*ZIs!xqFWMdk+l<LR?@AaZ7FP<Dz;6wDA=V|HdbW}+OXMJD;QR^RU2$H)PY5`rr6aW)G|$qWi>Nu8WLp+Dl1~C5~CXxLRb@QX_;kZDU%>ay5<sQ!BMreXwep}i!*4VsM<CwXrh}1u-X-{*;`d@HVn3EQk9Lh29U}at&?Rfs%93^v~6u6R>sYg*{B#wjB3WACQAiomZni#Z7d3{vPQ8fMlFiQtzxyJwoz<DVOGFf6t)FyR>swuio<51nzFG*Ef&SG8(SKzQM7E@Mywi4)wUXvVzV~Xqi8lNwo+R{Y^iLhwnC=KO4(9uErqoUXr--|*|jTbBVijtwWzI#wvDPbw%HcSscp0<+9_-n#VcmY+g8S8gBmF%N)fg#TNNr0R8*w~ZL$+>ic?ukSTxMa#x#|Utr8~K*sZoS32jEzHMOd0#=%y>H8$G?8LMWX%&cQnv6_Q54MsIJG_?&9whGF@t7g<QD+6ZG8xgFQ(>1YMQfosiU~0z2Hqz8qWoBfy$uhQVR@*fKny^(ejf!nX%GtFF3eA)X+ihD4QL#**QIQ#>*sYsZFs#L9*;dw#Y9fmzWURp1mW`?_Yei_=RFQ&AvQm>{MM#Mil-9&nqhhFxY)0D^iZ!%EQfiI1qQ)&VRw~h|HDsd}G?rM?V^xY{ZCJ#sHpPie'
        b'vYECtR9cEQtVXIWMkvLkt)fUZwTl&4){R)&q}Zx0lCnl46e0@EwJ~jMt+7~ZRaV5-rELnWfi_6kNv%@YnW+}rR85VknHy|2wv}rNY-}4VSWSVgNZ6UAZA#dwMNJUNMI!>5Z5YI|f(+3{mMI%lSffm%Mzn2#vu2H?Oe!XZ(Ws+JQbbcqgc6En8Y>pIlSZ`-A`}D*Oxsx6ELhTQv4WE{iJ2G?MvQ8rgIdO-)+<KY7MVe`D2<eh2x6L1WW};*HKNd9*rP=wO0_Xoiip<6*xD+_Ld01Op-Q6JH5(MoFhm(-*;7zxsVLDhOH!K@WXzJuGQ~#5!BIsunMy4YD1|UeGMT1<K{jJcB4b2CRUt%Ju?c2qq!Ch05Rev3YBWKaWK7abl*y(_OhE?C04zZSno`OkDP+kSOK8PfB9VkaCaIYPBN3$*SQese6wOMRiY6wEXfQO0Qc}SPp_ryZphzhhBPAH57K*JJD{VrskW(vUl+8+$Yb0%B6@=EA7EKu#ShQ^nv`H~ZG$dOkL`Dp13o1ZHlv!#`k(!Y*1dKy4lO;4t88q8S0i-h~B+8RawhJ2;HlnpKW>V2iN?6*lOs%qoR$^H!5G6LP39DNcsI9TAq|I85ma}CIK}}7BiomT#*;%%&s1(gLu!XXewxLa-Yy`|9ZHkjt)NN6=+ABq|Mr@;DX|$?IYHbx!MM#F*7S<^%5@1$lYBe@ywXup}Mm0<lO^Db`YK%dq7AnzWYCttnwPsp1wPMhwwxn2~n2LzB!qKcrM#j;!B9w?DLn)MEh@qKEBSuCeMMl;(gJLW}v9^<Fwn~bbwGpvc)X5^$mWtSjqDIOo8dk&vT8&yOL|CdzVm8?-8H}nZD=|$%w$jRA#iH7X*2StzY;94A1vY6mWiYL&npK*%D2-&ch_=LPET+^&5n48lSg}?u5^Zc$8Y^hqRBTu_(Gf|BEQXC(sx@mARS`u&ty47?A|j&O5<weQ3mC@Mk~D11Sk!H!Y(}<?qgzy{D9wruTQz3Fn{1ZaEMsk=HjSvND@0a}Mm1wpRA}24v}!GkQd=5}Y-?z?G*%@RNZTuHlToz-SW3l4N}|~|v}!iew#rdiwJ|`DrdAZiWeSia3e7@T#9-LPsw*WGjjWZUQG&*(wPLo>MXXkkux&;nv}!G)wk;b1YD;Lbt&L!{Y>|U&MQl}#sw&ww)LUZOQEepIO4wDfTU%|GLYoY&m}<dWD9J|H'
        b'+M`t)8q{s1v9^@NnpmS5HL+E;Z7kAlv8@|Mg4Wh5%SoX#WCI9>Bupe!3@SFGYa(hft+5eC)-^(fqhnf$gl(u{Y+%JpHI%9in<i*Yt)p#?qN**8s}-WKhOx0?u~w+IEn^x=jbe?9MYbv_62h34t*BPbO2#OSV`Z^g)wL3}jf9&_)HM_pfm>`*w6@!9ZHY8gR9hQrqhgI)6|l{;7Nczz!HrR>3~ffVs4}q|6pIvW)Eb*h6;jDzM$<ONv=BzNFlk0w#8zdaY?Ny$nj09@i!3W<&81msS+JmmlN%MN#<fLlV^yTeTTyJJQX3?dwK0-gTSnUxVM|*pNKIi?uq4>crKqj3wyX<bQrcTYwk0j0Yc|#kWfsL-5N!(CQrSkqR@TB(WZ6>M7R8OT4YFD>w3dydSSqt+HdfUmHEc<Sk+9HPVzgQ-3AV9qsMgzRHLb8y5+$~vQHsV>VIeJzwHdWGDY7-9*xHiJn#zrW+SMCn7Bs4pV`VW$guxV+i(uH>W^IkCO|pcuY@v}7NtJ>$RVLe16{BsVYanG9)G~=+YOKsw&094j%&g3+Vzx<?%#9@)*w~{&7L19RNGh9YVNJFu)Xhq4rW&&f+cJ!`RAp*pYZfw4Xo^BiNoZCnX@zV_O_ZUiXvkR7ZLwA@ij8ebf{;@si$<D8#$^$r0ka6$#8F1kts1P6j8SY`MzL146}646iYsEqsL5uAF^JG=3ab$nSlbzFY6{ylm{3;K*-SR6Eu`5Z*e#K5D`bePNQT)N6jV`Yqhu<vV8%$XsVf9pHqofDRV8A^v>RDiP^>Frjhc$hTV+<;Wm;O6VvG`ELbf$gsK&LU7L68QQXpcYjkHmqwjqMBR>HAbOllQaNvkZj6^x)#n-*1)+QqVKRcgpvBWSi8Dv6dY8&;DUHLV3nts7X|Ml~B1M$~N-YbA+mK_a%)YS~2zH5O7N);2Aaw%IBwqgInqh?5pd3o^tM(`3oCQMF+$P@1UPptja3Hqjc}7S&rMwv}52TLrN#WkX|I8rnj(inc9c+BHK}X$5VH(E&`#5vChk8kvbP7}biJ$}1YSYRphnf{j_IqiYdl(i>Q|#YV-pHnJNPi&&D>n_@MRBC!~-6=+Kv1(L>-L0T$<YbJ{tHa0bjR8<z*HCU+HHDDuDTSm6hTM@LFR@H)A5^Bw>W|mV)7^241B^ue5+BS<=(rigVv}|pSjYX}B3dOQk!DNb!6o!`D'
        b'6vjvt8&;(nNm#U4NQ)Fy6kADXwoPM2Ml}&_qe}v?tkt$rirY18Q)#HJqO1{HM3h=fV%j!@qSljRRTYhFZLz4-Y-2`?Y-~nli7iE}V@%q{+KsVMS~ZQ5)=JThs4GxbjZvtz8pcCyjkb$pY->eq0b<YuZ5F74+BKt5Xx7HDQBgKiVuq9<Vp&vHh{{Stqy{AmN?}Q4tZj)Zn;A0}jf9ab3MR-wY_`k`8)C*aB_$?iNt+sqkyRGZOwvq9S~an(TWHm6TG4Gm6jqB<Ld^sOwK6nOt&0(jsSQYxO-x0$H6<F+swmb<BtvPN6imrkFj8n}Y-q%6RIt&lNvMlaMyS;pEfzGIHqnbEVoe%D3K2=I83_Yq$)wtlOGufr8EF!WY;Cky&{ZT_60umQ(>5TIizJ4NC5@wC*)>FMqhlC@QG$w1C4?l2G}$H!ks$=Y8IiPRGG#R+V9`XFDGf1WXfT+<N=7o0M536mQ4wsEshOJ^GfglGCS;A2Y)cf{u%M>JMlArEB>_wUsG<cavRIQXO43b>MW%yMXwjsNG}#s;+9YWjlWHxrS~iL{)+vb78%WVa8kmWMicv8ll*u+_Y*e<4R9Q0_B-GL>NYdFTtV1(WlU6aJ#Kc2I0a(;znJq?Y(P}nLj7u4yK+!2?jbzCrY%GdO4Mt5AO0g3)h^rx>sEUm#XxR*7LX-lP8dEbx6hMrzqg0xSqGYCQQLK|BwhLx#n9v}aG*TuOGQg8lOD&jcB9t_h7%j6YG$FARRI+BoOh~As8!BkjYe{1y!ZEU$Bw$D}q-vukG@4BzMktd~Xb8m^)sYl2EeR}RY*Gzi)d?oamPHCBjinI~7)Ata5rz^aiI`B+8blQpicDCFqS`ZL8iLe?DM~DiWnzrX&7{*|OJyr$ZB(`fYS>L`V*)4^#jsl~n`DiJqcy6T0ZoLm*%Yu!+a{(9OlxdQTN=@(TMRWu+SF>ZVwPsMn5;=7M4@cjMxiO1)@D{3G?Xc_nS&J#qQ=u<8%EZ%RAAFY%&|zCv9?J}RMm=&U=XTOZGaLfu$av?6(L60vn--oP>d0*SjLLYDU~9TMkz}oDkKF#woIC&!HR;JL6E4jMv97>0~CM>8zP`+HrgvisIxY<N=0VWY*s*9QCeC}G+3>TCM?+tX$&cvZIz~54YX~FjR`c!w3;oA1youLZ9$7B#A-?s(X~ZV6k#xG#i9XhY+)&D7M99Xn@yB!CNyBe'
        b'q}a<yqA;3`Q&VC{n-)}AHcDpHrlyiMgl0u3QYu*~MA*?LnI$wcAYf@tvotg)%*4`3MGdw#v9)SaV!+IiX=zHOBV=mWiZPJe8)}GVQdF91kciYG7Lf!Inp8%Nn3{`eWEmzJD+)?dZ79YO4A5B&npkL|jF{Pxib<1L*264P(h4ma#*s>sDXdIGRHiVoCI})XDA=;Y7y&gCGZv$0!c<ueNoq*iHq?<Op)FX}Q)#7?iGe~`*fedJ#9}Q94B4Y-twyvZiXz1(QjBb*l`%-gM%rk>jVd6GjVd8x$*fq0Rw{_BTNyN#D;6?TV%kc{L~Rx#4WlVcj1x6bYSh$aHkF{H+f<=L8p~Q`ZB}Tdu?DkZO(0^cR*Pyaq@;{n8mkgDGMQPinwhq0DQs;Gn-tngZAr3QRE2FzVw($CD%w`tELtp9#<t03TM$)jYBt!bTNbt}S_FjKHBquQ7RJSEO>KtJO3Wh4+KL-CD-BJypxQ;PwQVNF8xorqw#sT{V=02ssU=`g+EZn0HZ5qQVOuIIV4G&Dwl*tj8pyVW(n+?|*;!aAu~?QS!j-itv21~~RcupWt7w}_wUul(n=51%#8#tGw$ZjVtXo84n99XAr3GVAshL*Tswy_rnAAmMV{1uc6^cTrv1qnSMvbjyHH~3b!E9}{gv_I5W=K%1#T87-D6y#4HAQ1=m^5gtTNb57qB2y>Z9zt{s3wJ4SxVM6(ri}SVwhM|lA5z@YHU%mm71Bg0zqm<qRoR*Ry9dt)J7<*M#j=IjcjadQM8ptsMx3r1p%=|8&bhVCZdf-EEH;z5wu#A%+XsFMxfR<#fv0jfU71#QL_~mElk;yQJJ%5n`S~;nr4|>B2zX}D4RvBD9UWq7*Ru3!&cj3w$-qp(#EYMu~{QF8(7svZ4_&5My*j>8num!H6X-os4SHQVysmrvce>qWXxdD7AUExhRG>dn`~+uD>h`AK-xygHmhP=B-mS9Euf=nB`P#yV@A=f8%4DnQH>E%R2rj2iX$6pi)hx3Xr!ptEwpG2qi86o(Wwe8qSS3NqeX2b1u(2Bs<ud?$(mKQi)>mgpti=X8lu`sHH&16Y?Y0Km{yIkv{j<TNvjlXY+0sL6l%p{l*wY5EYcLkV^$iqF)S&l31e#&8ZoHYs?umRqiCZVA|Wber8cQ7L|~(0jiY4Nh}w#2shHSJqiq%{4U<@?)-8(=l!n4;LJbj^6eN-YlT!$S'
        b'vShGO%##HYVS>SkDIru_QfkGZv9^TRq}2q%#93u*Y*t8&24PrDv}_@)lz>=;W>BS4$%K@Wu!<`MnY7JQEeVS<#2Z0WHJYReq?sZ~H7R8%(Ty5YWYLCJnPAw(BuTSP5ww`B+F6L3D9ULyX-3qVkkuyIG+;7Jl!A>WBoav@CPht#%_0g+D8NQB6ci<*&{)W9S~W7sNok^zYLjXql`zK9V+FCO)-sbQjjAX$qLPa#qKu}DML^UInp#wX%S~GrS(8yR*w`(Q)nc`kBPJ}UC8BCg0<&c$QDnrHDUAscnS{#*(85w_XvElTn#L%ZNv0%Zkpv+Utix#&MlxiyXwXO@gDkLRgBZ-kB_c9N8q#F4R@kd0j97|diLnWYvXY4+WVSY}QLvOO3feUrZCFuRg)?deHleF4YBd_PY(<a>G_w{>R>sy%8(Nc9jA$w=TBWj+GA)s83uL9VCebaDt&~loO{GlJEF?^Zs%ptr*sQE-#;gh&#;iqDVj`*w8y3-QR!T90Y9cnM)JCG#O{`ekMQUiUsToD6EfiYDq^t&r)--Hb)kd*wSi)>kOxq^Kwpnc~q9V4`C@H8CQKF=%#iK-2TEv#sGSX-*Bx4%`D3U0~#f=8r0Lms7D@l!GVWOL53TY~vOrf%68#Ie;mO@iDkcdH;tfh%c%!_JDjf`3~XtA_yMQo<jVzy~0Y7HjBn^Q<BvanX#jM`BFlVe#nv296XS~X)v4YY$OjA*FEtd%C#HYCQXDk?E(ip8rYswjhLFlr4&MzEo^jAIi^Vzg}(Vm6INk|P+6Nn>a#CQxX^YfwQ&M#V-oB_J}U6k2TwB(o~8mL$n3lA6lX6vkzg$YKpeiZGjCO|hYqY@(qwQB!4&Sk%oXu~s(4Y(`3>A!6GhSSu1{)rO`rRkKy1*s-Fb)f*PZv9dvlEff-M8%EKiNmes7%Az%62FBVMQ(+~dnOL-9k~YPLWUYZonr19in--{LV_?Ee(u`@cWr2}RtW^ljsx7Qqjj~#T)(x>^6l#rQXpKp%l>soUVKxw>W~NgjYAQ%6O(wH712kDJh@%+V)+&iL7}_-!)RB~<ZDwrE5k|(bP)5b3R+)&1qY-9mFl<^9(MG7Kv|zGSNs1W;%%aAklSV>X$S6xlw3TR@uuDdzF+{{7qd~PbVYL>;MMi|HL1|MqkR%nhrWDPR*v8cw#;uL4Yeu6+qejtf8qv1K)L52CY-?zu*rgdw'
        b'rdu|YV`QZhEli;{whfCF8rnls8AjMvP!u($5?0n!H7L~CMj2HLWkog>rIo7NLTpKDH5S&RL~BrMOtLntS}ibBY*u7j6<L*nrdrswV<gRxt47Ag)u`6XC6tM*m7`*+qis@K8iO)sY=DZgl43HGN~IN&Dl{~d10-aTWrZ@*r9x@4Qewp^S)(+gV=72!DAbBX+XPa@p;=j~w%EdKwzO8t5p5e&O+}4hz+%K`v9nQ<AvR5;S_-K!wYH76R@-VQ)W*^yK|<2iEXh$RvfCR`jYfkTSSmG(V%nnH8quQERAR(Zno`-CHqo?g22q;DqO}pIq}roErG}JZ*sRNAL9AezwltBkDHU3&3d3a?t1yu!p{puQY7MNdMT%;IjfG)Nq*kiNsg`1y0!srXk!Yl*ZA^yKTT3>kP-V7=O`z6{jY0{n784fDEuz?xresTLN;Q*3iHlguCdrnISvGA|t4Sc%sI3~bLTebdiWp?pi(=WDO*J&rWtof=#E}X>7-^bC2~@SUq$!ANXjIjRV;aK}YE;mgLX@VM(I#3pv)yXsTE(_4tfgCElN(k<O0h#MTS-J#i)(2{ii*vOWhSU8iENE+8)IsM+gcM<ux(b_)msY8Q)#kUgINu#ifmHYjfqQShSZwLYzu2x8%>7EnYF4avWYgMX4s@nv9>mb$x~#LXi=MJs<R5qH8#^}t1Q7AD=es66>L&$5Vlc9$|lM!hQ`2|imPf(shX)a4W&|TD6>ghWZ7wwX41(kYH1rVv|7~~!)mFrEs-syF^pA=mWx|fHrfiUW?N+1+Z7nw6+}kcY+F#tD=DiIGbGH)#@bA^n_|`lYA}*ZB{r3?Hl?i%sI8I-Gby%9Br6)T3sh{DR?V6tQ*70ZvXruH%%QCfNerOH6xnQu**249R>E6S)|(P#8*0F;$hB!^#*s?d8%b*d+LL5f(QJxYirFQyD_WaS+NxnKie+t?L5gizMB1jC2{O^9k(M&rD^gWKv81)JR9hI>w#6Gp*)?FO#x)hKgGG%Rv09|q+Zw7&wA&KHX=dA2kSiLf!A-MP8b(&dHf3$AZK;|}rpg9Mg>1~+wXR!fD$q38S+>T>shXKdrejSes>H2rhSVvwf~u1dV=ZW<YMTozuVp(aW(KvgrL?B7sj`ivHH2G6qg!TSN=sQRTGS@CQCk|A)wX3an+aMrmS#}ZnAMr7nOR#4M$tB*ZB3H3g=}o9wiU81q?XNM'
        b'Y#UJ42BQU&F|8QLsv|a(m2DE6MJ<-dl+6oeYd|wCX{`#ilUkycBWzmR3e2ID*wu}S4O<&iH8QrzY!gxyv9^s&+R?T#YQhziWgBH?!mDkPVOYx9m6)wtVzyC3QweNM3rwsO6xz00&9c~QEr!W$O=z1#Vy0tTRxDO4QpT02(S>TvHD;i+*-KGirq+pVm5Ca$My-ZWEg70&q^!uuP-9r2X4u;nvou)MN@$IYMxxXeEQHmg7R9ZIDBDJ~R;VjlC?#yv6>3`)$_guGw8^VcY-MdWscQpSHHBLWwt=v<rL;?HL~7WzC7GhJWGa?SteCP|DWw|Q7SPHo7BehsBvRPbNty<>(?yiqM%Y@VEZEa(nU<oG#8Yjt5|avM$`!3v+R&}A)YvvPnHn@}6=J4qRGQFgLs22Ip{+_%wl%aC!m?ITqcN%*2{mP77P6(SVQUgLYBEh(g<_1Yn60a1XicqX)r!@VTERxxlvu5?rL?tDnTo)xSW4OoTGW$Zn_EcQ3uRTZ+NQ)yX%(?sZAKNgD=|eV#b#>Ev@)=@f|#tuY6xaFv8^FmOl?uNlC4J3qS1{dv65`HNv(=CQCkMu4QQ>SMX`)V)Ee0>sI{`PrJA!@8qpR@Wn)$=49b&O)f-z8ZHhD*nzf5oimb~FZJSvNl_ZNa#7Pl`R#ME_R8>Msf-6SGEJ1A=+BVUv8&uP6tSH-Au&Wj%YSLE9%F#u&6{6LnS(?VoiEOGc16i#KO(s;9BP_Eu7S)Ah%EqS3+G%TG)v{YC6)aOIq_k|B*-Ejk8)&veCeXH0*sX<a7S(MQz$+TEn5>bhskW_~DVbTYs#9S>m6)bbt&K*bX*3$Ck`-z;qiQT|qZX+uEX|^uNw%igtXA5Xrcr|0Hq>b?inUBNj7>JQTV|VJX0cM!Xx0LoNT$l$5^Y*oEER2vY_^mLw$z%NB(o73*xD_bs!b)Zn#!3Z$+fhB7NC+$pxRSoEu`8lWtuFel$vW}V<xdPB~)W>y4zC~s4FFchRSS7irZykSTz(;idM@}Hc;A)V5?<QWwU9rR@Eakva1H#ETJiEYf%MT7A<0nM#eVU2{ofdi)|XV#?+cAHCT!*Z5GkCjFn1jSc<_UQL?Z}YG|#jZKD;FV{0bW7~5#9S~6=!F&kL6+AWQ>iY!{uOp><IMwwDG1ci;0WY&_=D<f8FNrfz!D5k6$jiUKmvea0r#!DM3V^-C&wke8jlnU82'
        b'TWrj$VwJKshO#Y<C6d_M#jSugqA_C%V5|tXsaD%4ZCP7kOeDm$D{Yj_RuzWOwy4@#Lf93okZhYFuqxWEh)J~yDyoVYAd+HbAP_*1v?#)cK}K1bjFTqKQc%)G7$_2wlVLR3WMpl$tT2-r(x_CGw$v#G+hbH3F}B59A){MH+Ko&SpsZFk7Asjx0aX~)YGf=M2EmCWNjAo@Sge+|HB8x+M!{mTQKH%`&9a)xN*ZQ~D;iX*Xx6YsB$m>x5w;p^8l<GP1!U49vP~6+n`qiCMX1w8Y+9;|VH-%6%1x@-1q{+=#IcpNY*sR`(FtQxg0Pm^si~4HMztG8DrQ<nwyhg1v1<ccRcyksYfWK`8pbxPZLFxwn3h9RSsGX<YiuQw#w^-|+h~(eZAOqF#T!v<ZMHTnvc^jkYigOX3AUyhl(B8GAf{y%vlQ60*sY0dHKSH+P?Z>_C7DDTwnEt0lB9rXS*FppHrs4lOD#naDrQ-uQ7RK@n?<&Qp)ygkHce%lW|G=8%Ee%etXQU`*{vID%G#N-Wrm9>Xr_s3(<WhMlPnfk*%r}lVk(LX#bC9isg<x1sEIb4Ql(|KLd<Qn2`e=*O=2uYD9ocMQ6&v6D%xVer6$>%Q5#I!HnK*vvs#!Xl}st3(kLrhVzx7C*0RX5Sgjcvn#{`p)=Md4M2(S#Dk&CL#u-)`N|P{cBFiY*X=P(GHc?EN%~3GYTE%L{(`Aa;X2#OkDYBAU%`;`QRBG6(6=@^^N{MY0Luq4Wt&FBoio&+FjkYDRS+f+TvZ~q!&1xFV$u_3StR=QHStQw`RIJTtHcEz)S}fL<jjLwT(H6yR6{!niv24>TF|BJYmI5>zHKxopOJa(}lp4tvGiI_jTGCCR)(u#jErUqffGaVr14`D+rZtk<t%0<*g{CF6Nu`YyArje@lVr9<sL{2H6-=aMvSVX18XB4;)uw@DMVYjz7Od7xW^GeKjLT&ZrqZ@%rY2QJvc{w$D#<dVQwWO&${QIfX(me=**3JLinQ2mOvc+KMAbD*5n!WQWo0pFlFC72O`>H6%0`mSOcYsR5`-~Qn<W}mWL2{nAgVS<#M5R<jWZRpXtNV$7B(!)CNdR^7`2OJs+2=kWVS@MvOrd2WHq6xvuLrFSyIH>B^H!cn{ACz8q`7*n{5CTtu+}VC1F9e8iuSW%*dM<mdq)blVe^v*1>3^R>s<BL9wW<7EMO8G}@JIOIb5h'
        b'SR)%_X<FE<TR{+|nHrM}rrM2>Le|{1w&KdDv9=<`w9{x|kwG$>Nfr=lEL&#8&9*9~6BRZ@Kr<3F$VsedOsv7HER@?O6KO0~i&Uam1~%ClR<tR#8&*vW%S~yOwLy)sipD^jF#wcO%BhC3V#%#Arb!i{Y_Tz0WePPm#)^|BOGT2zB+53d%B0n>rrIMj5*Q)^wl<b*s6rHpL6p`ZH5DYvO(`WM8W<Wi1X4yITG$zi3khwY+EQaN4A^F(%58krYPqqot5(4(!xGt;R%+W&+bOe1v^0UM47IYhgl$DOTN2ufS}7Y5QEZj0BCUlBG7YFjt!75HF|xMSnVL$iWZNl;4X~qas|MOoqKeS0MMP62n#5aBm9~vrSlBgLq{C?_W}=ykDK^VCvq)<#G%}4sSjyWdD=RiuRv|SFX_GA$i)6A!&{i>vMY0wxQKCykY?~&NV#w2LO_40sm1P@AYZ`5m(q*RETV*KOEoRYC8%(23no}&&B-2==Oj$H*Xi%1xF-5HC+oKnqhgqn#lA^Xdw<a=Z+ihj3CZy6*X)=H)#VcZM1+^s`XtY~WKwD<YZEYc26=uc@T2^gsDP+-P)XlXKhQ>6T7Lbc6Al8#slC;e!TNukVjb_?Wl4ME-jg+Dq1fyD5+KSs^wW6ZLF-XcxVJ2H68*5BuScyqfHd$5?i%7*P#?n$ni3(vT#0nu$Oi7bcMGa_VwgII@0!#$bB%&x%n<&9F3~8)0G_sOYY_YaN8ydy5(E`Sk5?Gil5;2)!28cyQQVLBe10}Jo8J01Llw%2#MP#s>C8;VyX(cE%43bMWp`{HnA`Fsj(nu^3kk~YqMof{6sEafrg+|b^q^1p%Sc_USY|4#-wyQGMCAC7Wv9(d6qOhALHL#=<Sw>oH+LE@DR%Xjs#RVvmRWQ|=Ev%GcQE6p0v=Kp~f^5ZGBvr7Lv}`m@B+(m8%`#O&Y>d-T8f=)AsHh7{R74aF3R^_BqgRp0tZM}oMlEA)uvW>lD`Qcbn*^{)n@LnNX{eOhwkt7(st~fwwWwt+W^ApiVv0>`V{ID67As=eHYt^(Vk#}MZLDf4#?`4pw#pSEm=J8rBCTLWY@w{HZCYiqjHanj*(?iLMru<{ttC=ziyGM!C}kMZ$_kQMvqTk%q%lRP#TFwnjV7X0#?v(-noTCAL~RvCP?Bi18p2U+CN&gR0!cQqmXyj&j8SN`nklf_qfDw{8!0B+ZBp7R'
        b'Vv^b!n<xyF)Yv0op{;9b8%0djY>kp^6K2d3*wiIM64ka8t+OQ3+fl0)O_`}98ipvw#-XuT32kYqvVwxKsI9itG+4E@4XsK^3fR(NCX!odm==?0#@j}*sL^eTWU^RGX&W-O)WNF6Ye35s%_XKtY?~C)+JkClO17hArZzUVikQ=B6(XfJB`Ih^p^Dj&WvtW+woHX$s*KRV8jZ26*^1bbELJpDD`E+e5JsaFur$=j*3($kjjTzuL26oz8(EAb#FaEfM#Pq-Z5vja6l`iqF|<)6WeSb8k|SFYt&?S7tlLv&*{e}NDWa0vH5);#VAj#8lF3@krY#mrDr}<#MOMVxZ5u|_HYU_<O+{kXEf!{tw%IimM$sCmD5F_2TV%BxQK~f?P=>aQZAP)J6$Op9A~v-ZVl|@*+M5-q#TeAhip`~{*xJV1O$#iWEm1|H+5=jPTSl~7QH@5`janwqvSpa5BW#vaVp|Dpt+Iy743;gZ))vBSC9zeqt7T}d4VElyS|YZMts82svub83wrMt?rWF$!g)>o_SW&APSk&8XMG7%yObk}oR>Fz_TMVtX*=eyBNHuK9ZAE1m)Wu^cWi|>{R@I8w)C*K?WXY|zHL5Iajf+u{l*-kOl-m@h*+EQdmT9ci*-Q#H#ch-+v29k;*w_}tt7zJ`vRf9Ywl*w9S}S5Uh{cVTny93WSgoX1G`1~f619dYwpJr$7PiL1+FMB0hRL<DV#%xlA*w4DnOd<;s+d+N*;%rUMlBmw$`mzWOss0uCAOlCvTPd~Hqlx&twSlPMP^Y$Rbgd~L0c;d6cjX=qOofOYRtA#HdSUS+8YV9!)Zp;R>f^1wh>zug*Mq(C{{M1l+3Cq){143QdVJ2sM;)T6(z80+KMzqjBHqqpaLkUq=aVFTN<dfv~3!swuv?>(j}u-jRq~UY?BJntQI1pRWo5I*xE@f8fGz6mMTM9Hqo^jkugPzv9W6rSg{t3SfH_Oqik4{CW|Eo)P;(Oiy^4k(P-H$Xx5^&jYPI(64KISvJp#3l4dD|HrpwUt88tn3T0$MrLt{Q1eszsAZ%ea$Wd6eCdP=?jU^i-p&627NGxayg9Q|08Yl%QGK~aUL{yPh*3AMMvstTTZLC{Sw$`HAH3U_nEufVa+M{HRXrn}$GYYY*Sk!Aq$*n1@XpKfK8(Ps?*o|98(o}0nn`upjO_qw-vl6tKl-MF65VL5cMvW6n1j<s3'
        b'#*n3u11Tahn`u*48iHFIl8I))O|+)fWYw}7%?+bzj3YISt7)d%u#6*Ow6#jc6gDUsTPti0TLP9?D_WMx3uKFEP_$;W!bT|C6{K4zBvx%gsFrNig@V~lYh_zWHXBOWv^J?W8Dg!9EuglotzugxNnx2=Qx&r-F{MV>F_NO%i(6<kMz&dM8CuK@t*~QiD_AUs18C7k$)d4F(L{=1#-hmuMOds=rfgWY%-GeEi&7hC+Qn#-C5p09q-lb&ji4g7NVScrEo@jK*sW0^wX{`|+Z1UnwTx72QB}4ZNtr`yTDE0vw30C>v1<mSYZlSAh_M+9MWUl7)fSCL+KnNhD@C>|Y;9J9V{J)MYBsA8ML|VOEk$ES)XNq!YR1;st&L)-EN!Dvv9>Cr(8Uy_l+8snf<m@MVAZLX+Zz_NY+FSpt%)^LF-^3wwQ2-wQEgII4QxehY->faTA5U97_6IE*w(C4R?}f@RaKJ_GYZhH6;y3WwW}H|m<_XA3X2<5OewZXO++k8YMW@Z3ax^%gjJ1=QjNAX5k({@lUl=88(E1XSxu=ZGJ>&9sadsUY^)n5l%=(jV`~(YRA`bTV^moqWtwc;YG{m>jKsAl%!>&~#$+ihV5)2;k|da7Ou%4lBw>?MOj3$ev0G&but_Gy)KP3<l);lWWWq%muuCAynPW`|q*}8@s?y8~V4`eopxbRBwX&L<G?bGpTWH%x*xONRNY;!NWT{lKnr5Q1Xx27jsk34=kgb)PgE2&@5Gy5ys!*(~Z7fh~)NE-iwq~Z;HB1uHM#-!du_d&GQ5wv&)@e#6C8F9))rk!zTD7p&u+r4YYHXlWGMQ<ZmIYQdVwh32FqWkXwN^E;l8s>7Y;6^+SjO5cmek0tsI5%cvYD1f#*+oDnyU<vg)=tVVr8O@EWop5P-|NT+A*t1s*P4@4Wy>DTO!#~t)Oj1Y%17WDr~D^hPACWOs0y_SgS>inQKLru~o8L6@ggF63tN-)-7mFtd)q3sEciFlx&r?R>0XKY6`HXGO(?h(A!oEO4~uLQCm_Nw$Zg{*tJ_#tV-FnC9ti6Y}p!3t2Jg?1WcxrWLl{sKvYq-DvV^v#SN8a3A8P%X$_5{jkPe5O`;aW+9;W_v6Zc6W}!yKA`NV?)NMs=4NNI)*|ROSqiP@^+R<9lZIsz8m1<Io3vH;{jf&A!Vyta!RAh|Q!WpvG+ZBzqVSu9*n?<V|Z5q~#Sqobv'
        b'D6y#7BT0&Ft(I*;ploeLMQoLgO^DTOmW;JDrKU_<Y|OOQWo&JrHBoC+V%tX4Wi>M`ZCb<{nXpzXBWl>x&9*i+l*rO7LR6Lt+F4b$X#$v5(KV$du^SY&TS2uOZ8Ju+mP(CAHKM5)mR8KH+LESiOvN&`MYKy=jilK%inB>9YQ<LDZ6ju^+CiYUHmu1KNZF~1*aZxhD=je+TQ-Xo5}1~zi)e_p*$S*!jcUk2VNAnTX&Nasn`2a#(Wy3w)LSMnMPjU!ML}5&Z79{DHo;AsHI#yltfft2ji|L*YPL;~VVJ~gS(|GKvo*CQ%CW081Q}~9Vw(vlYhotZqf(Hjv8at?thA<*SlG>&(M4p4)w4E@riR#xG#ZkFS(c*OHqo@D8(NLDL8&Uts~E+ZtyayV#j6dLD%hJzjhIEIO@>oVO*J!ZrBfPhC1@s<hRYb%Hi|S!wh@X=HX4#@S(vS9R>qRrM#RcUqOnUxBx!9TmX^~p6I)ABYC~d}+bS&<&5D_(YAPxrF|2HfWYI;oEHhQ8+Mu?JR2ywGCatDgrfrp*RG7;~rc!LotPQeMShm_J8da?;Ff=KxP>eNI8a1YtjM^lbwF0#nTT5Vyt%}wHw%IANRjg|XZ5G2d6Ki5wwp$u#h@`AqO{-C@urp$!l0w?3mRo6?S}l#4Hj`mls8bD9iW6HYm4O<gQL5H$Oj<TgZ8lpNilWt$w$ZUx&1NEsHjS-jRfTM8Vxr0xHDXmMteYEbm1dcylVp&r#+Jkt6tb3@SuvHBi#4L9n`ku6DYVpWV#S&kHrhoL$|kEDOGK3-%2_65rM6nch$7L7flEMXq>~wCsikaVOA|&c6q;#l%qFZ^HI1}dHEddvt)$qNZ7~xmNs`f}v?>fX3AGy(n@y&pWZN>sQ*BCWfR@&^npw3Hppz6aYeh+@jZtiE8j6C|6(A8>D@MkRwl-xIqRC@fHr7m3Y&4rzZCFr9*-Xh}600c+B1CMo+g23FX(M8qRN1sqqiM2JVp?e}Xq1UIWUSIK#tM)TRhEc^3TrKcRt>B)%@s*X$!u(aVk(lg1~nz9Mm0$@DK;uAVrI0ITV`z$p&4k_qiCsNs!M7Kvr}f#2x6$HwkZr56r>X-ib(>7TN;py6;WwfGinecNRvZjYHI@6)=e_2V@TArY=XAQW;K&qOeI4pA*7T=V<}o;Fik0{2tdW6N+T2|sI*f7H5RE_$rR0LrppM{C{UrL'
        b'tdmkLv_)G(HnU__ES8P7HHj^@HAbwZR-m?2mXS7_Hes=`qa?F4Qxv4ODl*C>)+mjLsVS8~XvIXDqeYn-ipy=PHLW8{X11}gL5;MQTV#`M8zwTwmRO5XlA5%eBT;CxGHGq1+Z#njwxeo|izTfUC2VbCnOkL>HdZ!E8nV+!%Ph>a+eC?|Q%Z{2p=hb3lM`z*DFltS+Zu|MshY`B*wmt|$l6GmL8^_kRy7)pOtfYqQAV~l)@2&oMW#ukGg>y2RWoB|S(wxnWW>Z(Ns=oXg_5yqsgx}fG|Lq!qeY1pn;4BziiwH~MW!tqN?5c_mTj6e)*{%|St?nvqYT;@nV4qDL2Ru?WwNR(Y&5AwEQzwE6sr~(n`&%pWX(-YD@mz|m}H@CC`3j`vs6u@WTv8RGhs9lYM|RJsg)a8jiVK^nkqC@md4X6M6qIxNwOmtP^qO07Fm`hwieN{wt;Q1Hf&oK)fBdDZK%{}wi;H{V-_~CjjAdtEn?X!D-1~*r9@bZ8cP*T89;0;O`0=os}p4@n?|Es8zWgpwo69FjfSZfqO`=R8Zt1+GeKKTq_v`Dqg5KwD6*D_S(+f$)hyXI*3^k=p@zuXTQ;L*nOTurBDNb0u~DTUlTd9%lC~-`Z5wQBSlFV}DI-WJnzK_<hNMerESqAaDHx#IgI2~dRTj{iq|#6cQAHUINhD&hQ81L$ZMA^5l_^6JBB`w<qSgqFLs?5jM9H%?Vl}a`u~B4Erf9P<7>Ly-i&UkWL1fg)ER@nqZ5vBU%xtNw%T;ELVKuWY0~Fa4Ewvj~iJB0a)@EA~TDD6XQppKg(+Z}_VPQ;0O`2lKl(Hz(6sk$7p|v)P8jD4?HdYxerLkt4Hlt}9RBWmuZDVR8n_|?asToR0+X*UUu-QdR7S?5<NTW>_G$~Sn0W`K`)heRRD#S7=wrWUfDAqDW(uEZkTS=q<O`#arhBl)`ii<@E1dJw(p|fTc5Nsh8Eu$KuktQ0OEeZxxVk1&&CWNyL*by?x5p5-u6f)M+DQYyz+dR8XMp-dq3{Ymui!B+lS(;YaGc`6FMA*il%-EAlEo&iW)+*Me8xl2`DAHDA3NsNcD>f#!%vKX>7PCuQvL?$~ZDOFJw1FtuEvsQ$Y@ij2HEp&<l4=xFX|_?U+RaAR(k4~1+C)Wd3ruN6wUU!sD`bsPTN`MxwvyWl+X`T#Yev$_65A^btfLf`C<@t)Sk*S8V^+aN'
        b'NvWGCAZ@9zmccbMLTwt!HZ@fn6{w2L)-|<en<<6`v70qk$yQ8IrYc0qwONd&Y@ka8Gi<Y3!m~|nred&GF>5NOT1gS2sj`;Iwy|SlCc#$5txHK8MzUzIX-ycmB&8#2n-gnW8(SjU*)~;X3bsTP)|N|Z%}tcb*d?}B*`<;Q%VjGDftH3XLS<sxVwsX#QM7HXrpCy!s}-_R77(-*lUT~8w9%N=g4WtCY=xO?WiU`H8&=sW5*XGBvu#$xC7DIC*v&Fl*_$@8wy~uE)seEaZLy^zS~Zr~Dz>1b8nv>^Elew0Q!x}|(`5})TL!hPTWTq`X|179C2Ctm7}!~}RWRDvVp*wKYQ|{MD+wyGS~g}@mde{TOB-roK`h%S)H0e_%}ub%YGPWp!A2Ff84yIxwHU}&)>|To%8OJq+GY|+nrW6$ni435Q5A_ojI&0YO)(XfY*1As+a}a%v9f~z)Ei}4ic4*_HAdB@+X0Q1+H6L(1#3#1QI?gF6xNFjlV-(j8y3Z)DXfatC^H!{(X4HZn^sh)tt2SXY_!{G&6=rZQUzv|j1r40BFk#V+GK5QnYFSCTPlXq42gvSTNGtB*{B$`Xw{U#ZKjd7O{GxO)tI5HZCI_8Y@&%Zwl%X$QHsXeHHfmrjcAdpG)pT@vnhtHsf8<Mpi>gG#w%^42CYO}ZKA=kOvb?!+L1O?Z6vDLGit%HTNzts1%yJ9DYVF;YKkou8MTlpn@P4SZHfvqwyma=)YT@$%xIGkn^@YhEQXZZHe{n)D_UDKRsz^9G%G7BY*uE<DYgp2X11eh!qkARvny)MiVH!lg*H|-Hq%Vasj?thX{_0%H5H;Xw#Bnp+QqX;4Yb>7S(Sxin4=p-V%av?HZ@|@n?<83V-Xh9Et4foq@cAX+X-7N#Ih}5Hf+|jHi2caYep+TTT3-tLu74g%Gj}4nyG}MZ6eB1Sd`lq(Mv3|Eta)QST$s|Hj`!+iUN&UjIk!b(3UD>rCBy*s+%J;+f`V?)oPH`Kucz!OjB)Trb42lHnvQbnl#B-shJp~V=baW5o%d9+e<1)iECoT5lm>3S*?Va$jY`Ywzg@MO$1|9YTFSQnl##tnU+x+nV_<^EtcCRHB4o-Vr;UNh)C4iDB84XtxagLC1wSi8fC3UZAEMrZLl&_0hE=owz0KQYiQbwT8f#BL`iDXY}+)VEgNe^MWI01n^IznQwvy&TSc~QOsTVGY-uf~'
        b'YfPhBLop>5N-GIi#cO8OHISt?rkf3v*4c|~6qwq@8zG{NrjjEp$x_8jXl5YPSv5(jlL*B!G#bpTG^wK*s|ePaRA!oOS&3|oD#p_xwUnsKGKy5%F-)l@l2}a`*3m|_V<y(yEZPFvq_AkKEVNr>)rxIK(r9g{ZL4gMQ)^^p6vY*dOf8I?SP-=qh)rrEDPv_SAt{9s7RcHWEL%{j&45*lV@%r^v}oAHs=`r>Z8WTsO)X1mr4%U9Wu=zdn4ror2~oD%QyNg#OBDjzvfCAnF*GF_#?_-`h|4z16BfoRR;txgNsLjVvk6;9)tRd^M9Xa3CPhtFDAd|UnHd#nmMtN+%{3V+Y)FMPn8{;P6;)M`Yh<w$z$V$K(l%sUYfP<KSxha6CK{6|mWyJ-w57Jx&4p~+P${()TVo;$YgnRNDKROVTUmo<S|cXd)hsfG*x8oZ63MeFN<^^{QHh!|n`vmxrm<>GX2{UAR%FX$(=xUS17MbzQxY>81U6P$wHqmsHb}Nww9pjHNtT*5rG}!cipeZZX$cZ!jI2v)iImH=+7vR$7P8nXG;GTvV791=3aHAg*;^ZG#%W^(D^M+p#ak7U$*fyNt&M_NwrXZmZA>W2*{d;F*{fngwx$#@TQ;$(G+Nte*0ETzV5->`$gPUD7Sgta*raSEtzb4)Z4+8l*haR-*w(^r2}Ei(s}{sIO4zM~YPJ+@5?e}J1+YfLXsNMm3@FNDQyE(^t75ZZY!$4k*=(rRMOM<5#Uo-iplwwvWlFV~wPvg`n`JPfv0H6M%$nII%B2=%G(~L!QdCWah64g=F=k^#YBfXz5)?>EC1PmFmWxGFOHrvI7%`?%GE78hvoMn+15u=n0i=l9(M1@f(P@#fTUt{IF->W<mX;{h7R45*wy;H$8rI5DTT>ddG`4N1lL;_J(QUD7Q)WbssJ7OdD{U6lMm42HphFs{+N8Bbwh-C|DWa_=wkWJ^M3oyvn2ePKM#hpY8x;vyqcR}CBxp#?lv0yvF{w0&teDn|GfAY%6^bE1nNkH7sG$j3ij;~3%#;O?OlpcWnkdv5+eBEF8bpxDWUY#^Ru(lPY%64>(HWFuVyRleR%x+D)wOKO4MuFrGMg5(wl=mYvWcuVlG9O9s!dx&YZ@$DY)TSPYGA6uu*$}2ZMH46SkhXg6KG15){%lzSWqbnG-Fh4v8^UFYZV5qM$}_!HLO~z8lu?Av}+nRnI%Q6'
        b'7_6I2+A9<V45EcARid+2)I>>&(lv>*X#%z^7S<@+SxPCIjZso<5wdMz3maCV)M{-rX|Yr*VJ2**lVfP8qR3jtwhD@pw%TS!#a6{^EYf33WZF_On>4akh^%VKHMDD0w3#ifiHQxNMzpppmO=|uZJS84n8<=#G_tm`LbSHQwP=Ye7??3di8D5;*|OMTrnFYjn-r8yn?Y@Y*_#@IDos(U8Y4BVZ5at!DYnT<Xwx-VmV_-8Ei7eb#S=>{W@g$9N=72KRVh~05USV_uo9b8lTk_rrd0)Mv?Q#`1pme;D<sNmHC~?Kpe1TN01yBE01O!KfZtwy<>uafbIjJ>-uJzEY2Nnh>DMz`yQ|)Fpsnlx8QZtqJf}JsR}9-uZZ)^ILEhcg<KA^WvR<=Wy%)ZoK7F-nXt0xOHPCl4Pg8F|00FHH00NQdn`Sfs5~UO*+X6r;n{nai9k+XefOBn_JvtwEI)EifDMQc=C<-W`P!bY400!6q28q>6TG2+Zt6^FMg$){_s3kxEpa24Z6n4N+?63i#Qm6m`6siRj>vj#s3+eT(8uITQDH84X6^*i%hMOAJiU<&N*K2B(X2bvp+bEjb18rt#&>{&9YS7gXkygajTFS<h6aWl>)e2h%A}wl!s)Z;30YCv%003G=V?a${1qA>A08kMXw2iT&RIM8()vYLmwo$c|DYFz!VvN`-KmeNz)&WAc)kuJoZMGp<U_z-<t!;p6)<6YN5(J2VGiz4VQd3yWvm#VNLZ~9xuw)Gi(!nO7H3FakCXkdwnwpFe3L>YZ01|qnltiieiGWQ>LZl4<3YwHckxWL^YOh1v*J9XXQJZ=0e*15t(?+cuS%{j7rfrj0s>Px-W+F0`8cLdpHMi$(qfw%<v9xVyHl&j(O(mB6ZK}97n`3Gs(R-`5lNFmuG@~ZkX&JQVZMM?ypPxP7G)$<~0YIJBc7=-wD8>OGvkJwv7Bfo~y{YUEHJWoqZ3=?OiUy<t7BP2g>j5-T;Q(D0#Y3DZB<U&%yG2H3Y!0mF4aozLj3iVG5L0&wD!js9VwHDvTME^qZ7kTeCXy=_*vO%hNJ>nU+6dEAMS{ChcAFz&me8ik7FD%s*-rOx&nm%NC}#Wj<>%PjZ;?T(Y}SlgB+AB!troPFOqj-_6)YOnTezs&ouRQ>-tOOiy@3QZr7fQADd)FObvAYRm*<BSQBi{+hJNNm%PIx650t_3X4gulc$9*S'
        b'5<SsMjGLyzuR59Arsg#HtRZ2vB}MxqaIlT+0>%cw*@9y&bmo_JIqz>pXxkB%nGvh;i|qHhxr-U+zn6!!jf%xO$JtwNeRCAl+RG%7q$*jY)D9G77~3icjG{taHzeuv(D004$l`mAQeevF7G<C=A#crqe9=j*@4M7%g}Y62tZ6J<H(@4;0Ad=D<iv8<62*#EttCf6+BWjdoo4xFbk!SLHrgnetX4Hfja4=z_ae25meelEvYBQTiZq4&_HHWPYa8G7aIyi?MfoHltLh$EHm(;4wOY#%bV_}pSbajVV6q2zpmDOsBGxy$?V{S}Oj|{?RD#xQmeRXbw7(jwuqTYob45F<O>G8uTa~uMe?8tBSxVa^^SR$S<*9?)IY=t8Os3mqY*reuR{yJ9)}o5oLQSHvYhw#$$g5V`Rj@V|u~wzAt!TB0nl_C_*ouva+GRc0LZ9!s{C8i!o6)FLBmpwNPV1w^Wv<dkxw#~tw>yxa#1y+8nl5q^%)WvcyWE5!W<6JJ<|`#;Y@-xwe(tS6ZnmaO&zYuwE$?B@?S?T=uVqwNTL%1H|2?_0HrcZ@OqQfp0~sK(_U0<*I3DfHd%GcnHkuPz5N#H)6zK^Hj89;?!&%qI>vkIcr|;05t}J9Ocd_fQNp{w<8SB}pV0qJZxPW=r@<CM*%Q4ewHc^Y*^SV>ydFO1>NQxPUxXtq=V#&o#wJ;*cLu>XM5@6cWgh?_*0+P{U#q6$Yy1Kz>td?&soAvtk_I-|d&akXBnN66I$k{@hNK*<Rc{1)C{L+tYE)%h}50s?WvSvpt?(BIx&cpIGt4UUqMNG;XCJHJtY%stQMnw}DrLG*ngdk|LC1Cj`er)@tj?l11K?V?2kZVI0`kq3J>6q&<rm1WjAcGPJlhnMdqIK+>nN#W+n^DgDef0KT9EoXAR*HzHJgwmQW`ZObxZhS=(%o30$fmz%QDbC&-M;g+$kDAviIKELQzK-kiY+<7W!yaOqmr1pyk6*VXWW)woMg}%{I?;ASiXt^p#&B9_V>FzJ&t3rrmH2WwkM12+1I|es4-RMUc1zqqYFwT6eOpe(oK#hCPhqzJe4p&sU-z%DtEoy9R@wSh1wZQnO6pgVQGO8L?WzEqDyAdvm5>SXWRMrR(ML%--aZNWNY=7;c%iU1X&Ptw3$PX-`5}CarSk;ef*ImWK~p#ea>+@(CKY$+G3cValoM8t=WTZ8KZAE%JuGx'
        b'_ER2Q1a;@{DTss(&#b)raoq1=pKl16U$?Z{=I$7mY9a!V|1DUc2t#|Um+L<08;*37cXQXWQ@qw5(h3-#QX6tuFU>A*%6nuKy;X!$s8h@?GNTV^BrIe6`A+q$kHoOF+@6F>hMlvC4Yfdw?rhv?Q;<Gn=eAKVT*ELk4c~7=nKES^>$%1DVchAHcAMx^8Xjabv@R&(=5)-?gAZk2Z(tai4!5S6GT35&nSwY^Qyhx?^)NS!m~}9QS9?s@E!r(gt(gjZ!sU&2`3%|{yMXgfyO(Vp8BtTM6WghiMi(smX2aTMA02Z-n#be13JvT9la0$`3d*Z4;WHJfmUd=+c)`?5XE-d0l1{7JZ5-)-%Zv3~sj#HXvLq(GQoCfGik1f;^Uh;Dw%ua9{%B|}HT=m}ZD-z+7b?&5=Ir}Qi^kjRLh_c$U5y-uicM5(W##7))-@YeVeF=En|UiW8+Pn%N4H%I%|&brS`O4hTP7sNOl1<HCbHo}NK`SI6(Xr1QlP|k&~?WQ*}Dyq1XdehSD9V4MJqWBA}JOz5s0KCBpAhBzm4y5=9`jSrN4dE=z$o-l;>307>aBg&YQJSi&1Tg?y2gPRyl66=HO+vwOFiG7TO3io0q$vuJzX-!zK8;Bx}WqBM}i+YW(+3?!O%w?%wguO<NRJ>l>wG?+xsyz0Y!6559FV<+BBB*+N?hY?bb7^89zc$+h<8ovx|ZbDc>rQ)gWlQtnu~<2r3j*-72DI&EtT)MlXRnCoWB6cvWj+Osunx7gXsGP6|y5F-_tjjAmLQ#EQfiX_`bqisbRv{<Z~h}#uxY*vk`m&*BbUhcel>i4cS>WpMH%X3;4-s6*_r-}+yn<%15<;g1`24x~Qx-M>Y6e3g%Bb#X?kwAg-uOL=zB3!a$QYwv15@G>YwrQrLnM!8ot;241vOz~PaLak<9oUMT(KLfAjHqp{6sa_j6iSmW6BEuiWo2nTbJ+7nre^D91KFNXo=%lap-k4Af@X@NZu$N8;i&jAbGGN=w7`@wN;rDq3})h#w{vnrpd?{gg>2QftW$K&d)TZ6nwut}U_)4CY<Dm<R74oENU#lJF!te+vblwd3P^8UO6(g%Y*e;MvRf%lVw+Q0R>azkr8Y*h3L2V$sA+7GTAD>hsxh{U8aB0yM%s-LqS2z&7K*WIEs7$ssMd-SHAeZkTU1*UXuN&i=d6ocebchG#eR2a#?&Rg>$MeUd)C`Y'
        b'x0Zf~SyahvR-s3;HvD%NnAuxZZ3UV(lGyv+8YGD#An06GJ`n)W7D16wO--{_%2O0Fn{1<57Ry?NuoG%2_D;=;ZEPaiL+w+2-ucp3YI~whEvRB!Wi@T6DvTAgZL18en-z%^t(0t`k}*N6Fjm_svRf6IR<_dEQwqYfY*4LDwKf#nYHg*33|6fQUh5lfcRHhYE}ho7hO{dvp+><iE@i^mRYijcN?DzIY^KDUXOkqU+&eX!Ce3O#pzTT4i&|LKYtw4GE%LVV(O8UcD(t%!*2S{fcXZlH?RExwjCF>iYQan^Dz>a@NmEsnO+ff}NlYe04n-7Efacd;PJyaz19G~SO<^$K=NdZiv^ARqq5)gCBdt(@j3g`(j6{MSM7=AhT>!h7F#ulob@hEl_Zzj>c9hg+7LCqi)-RkJ<>s}oHEdZmkup|IMIw9BZs#4M_UD%qM%#TZYil8m8d9pO5fV<0CA*#{hFv(S!7CNxwsv_pd2He5HyxK`S9cQ1RlB)mdv2yRjLK4?%-(ivYAVHzELLQhMQxH{EUe91gDYw_ALMPiY%5yc=l-~>$hO%7DYx-%QH)>4w?a(HGHEK5(W?c&7n2?$M8A=nc?RB1l}gzAYRIKZqZx00(-DHEu|`H-I!@z>YG&28R&8rgY8uAIG*;25wP?1DZDOf5<!(VG&&OVOY^@kX7AmqlBW%Yu=$Pr0Ot|2!mW{O(VmWQGqnczhR%}+rC|1P^*_1VHO_6Mkg;Ql42y6&|dlax$kVGF~wkjL-<`660BAZ23vWf1AzPI`E_JY2#B(|uQ#8$y<t*Wh+v{KBWvG1OF6|$gyW2E+?fn(m42t-klF%l66K3=}rq|TCOQ1=w~y{3gptSV011psVLGNRQ-{8kbiWDgkwQv;HypYCoS-MyQW<>*%Zb{;;unYKwhz!nk{6$*cpGfPm1pX(o0M;|=S)6U9gC2d4^7<`{SI7+p>v$Ixxj<yrann6vi%cJFow~Q%@6}D2bD@m<G>Dr@eLO0`~vRCJDV*2gcjTp3TTW^}nRqnjZz}BN<z3F*cCcsw38Ac0D6iHO6p=ilb7>KPvWYRSfv{==(46Ho7^M}c{-7R9a4X-t7=A&b1)`D9G%9XO#X4xB7vPq`Nwz0Jl%T>!&B0*~_b<*vnyOK%SNwBsS!EGr`plk)U!mXLMroyvj7-#6+ZT939BWW95WLIH!D)&nBY__V@$}O$76U)v}'
        b'+J~4M6suykR>fwPwy>K;U@5Bwf2$eRP^&6KLXApB6G&85i$!WQTM=Zo*aFeEwkolRO{Ch?T8gxo#BF05*oduLVyjWA#x-W3!nRf`1u)bwtiqa%)azl;!kcQ0wT*2>Xp0eJMOB%q$ri{)HLOvwV{2PNZEV@Hi(+g-Z4}cLn`&$**{exLNt+uKt)f=4t75IKgIN)+i)#g~kgGFj*3nx<qQ=p+7R5zHwxR~0OER|GB}NsElp|3UVy%r})|qQ2+M^A!O2Jf6tf1>4p_xJ+YYnCs&2B#KdDM}mY;5}XuTsW{(Po*TM%6`)gxlqGyepcB-fHP0ZJ8#IITO0+1~p?<7GXx(i)hkPYAUQ6*xGGPgJi9gwvxQTb{MSBZMJmO6jrlLQ#aq;?0TPWm9oukR92P>X_Q4IltE<LEwNE*jj>zxb3|1eV8uvjDhq2CnV>aB){Sb}sHS3ulD5%ip_Q?%MU5D>a;{d0whE0FjaaoNtZi%<v%0}-0@y$%Fs26PTiuqS0OVjBA!x?Nwlr%Nx6N;w^YtSH4kT`(dqmXQ-Ghw&<(y+&@xb&<#Kpd6FfvY}e=>qY)3G+Kxoul`QRh0-+YWEe_IV3gWwyy<4J?`@Z2mVR-CVGOuty7EiZEaM)W!v5K3+3m$2pS*$Rki{FW+~Z<dS69=ew_V^4zv&n*b=#Sx}po0#BQxQ$c|eF=k3)V@9!}pkT=cqgVYdV*OU%JdLF^0Wy^gSgZ0n_3d26Il9l^x!-;CjX?-gB1ttclNld6N0%m2Whpi!(r7FZs6kT6jVXdg0Wxo#q@CSjhHD#1Y!sHF4XD|cF{sH@5p5(u?z<988bH~S8-3fFd%GnR*rgb;L|DMml4&uGh(d!+8y1onBuSD?ni+_xB#8`ry2S-jL`Kq>u3d!dv}>2m(E&Cll*vR(Mv4Z}Ni=MxW=N$A(&(uaMKdX+qQVgvq+iZD$9Ec*O%l^YsjMR=XoM&jX)%Kt5KbvRvm?n^+dRVsK^QC+zwh?<w#>8`$w-uiBQp^KiBi)_#>ufHG9oM*q@+zF=M4oCUEhyJQff73Nf{?jwMCSj&2Zt}|0eRaj1t6ABt|x6C6S?0Sj8hTqN2%fn{rEYZtkO&{~VJ+go-Gr$ik9PqLM!x(nVi;tI9Pdv52D@G;OIu#-cAM<^1<&xW>NjJ(qrU^1Qdg=_X{^G9^JSZftFhBwoGVAt;dysZt_I4>+57u8!`U'
        b'>${S?;h4F6`MxAt=L}or%}?dp=|zhe(Hb;bgHS|TN=hSS-*w+FD)NMjcYN}jd#<uOxh6}Oo6Vz9praJ`w>SQ+$DX$>l+8_*va?eKHr1+)w%MlD8X}_FG!$w{Eut;4wxY(dP-7Lat+N!)hU+#cB-o;jSXSFs#SEg2s{^cVn=+MOJDH8-c`)8(Hns_Qhhf;*ot0L@D;2S|W>XrqW}v2Gw#KGQVMQ^OvWzLbw_AHQ-2q!Yw=5KAM>I8xO@gaswHqq7gKDP9Lt-nlwYQp8+6u~}XxgJyL{x-hSg@k9M%z^kYHVu8Q7whGtW~g8Ya-fFwHrw`gKe#nvjwnCjZ-6POBTr+S~jC<Hj7EMi%@9VHlm^`u~Cw-ScurRjctodY^||a)F(IvW*oL-T4vfK6d|l*R7Qa{7S>4HV_4YLY#M%j>&d=4<XWUVyKNRwp(avkBqfXsN;FzzkZ7ctL}O$mqG2>-(<zWprKAmr(ou|NTNcG^Xx6fWDw4BHVoeoBiy100MzLruWHeO3f@H)JAdxI0Ni3-oTERsYk~Bswjcja4m|}$yM#*A}P-<jsGA)g0sYXyzjg(~#t7bJAqh(==V5Mbdpw(E^ZLCGC$T5nsqZ-z+D$K2v#!yu-qho79wHnqfiZ;oOV`YsZ%uTfzqiv}+kj+)FP%C9KO131$DPv<;(NRV*YY`gT6|_oJMG>?`v2AGDr{`75)LJ&MLK&nhWR%4km9+y?C~T7oku=DX)KqO~u~cLYi$!x>v{k&-w=G3fZH<ikwYhDvRy75zRU2lcRLzPiD-oJlDX3Q3SRUSZ?;|>4O)M)JOr}$1sA^$M+M3WvY^E$$$&y7h(umYWMw4&e<6*G2sj_ShWZKpi#Ms(`lEY;-*wkZI$z`Kk7PMA2v{j@i+QzIvR9d2q7Pc+4Y-4S#ZEMZBRw^Qh*4WjJtW;#lAr*>Etp%zLV{M|1V%RpQshec7MT*h2RyK`|ty?Q)3N;m(MGQ#UO_bC%X8z-DhN>!x1&9JIu3FsID-o)SjYh<kVzOIASS%Ywv{aM<YiP-|MYI(blp>@pV-|}RS(2kh$+pF+B-k-*n`&xRh}bqUwl*l*v8@#r#?Y9yv1>-jv7;Mp8quiR6{0Punzm}eX_~P`8ii()QDY=z+KX+1w#BWhY^-HtM9-1aY}8PTUwf!h^vx37t8~(1T;;V`qSatF*DG5ep6z5v*rUxAHl=o*s+Vat'
        b'ZL2bdP&#ejt>3CTT2_!0f~-i^n%r>Azwi7nO(@=LNMn~i<<ou_woS=+xs!7rA9&ND>K@VvDG!eA@8RS7+y)3W<0dnjYThLRt+KoDd+$y|LZ!LAONHD;DpGCJXWxc${@p{n{XHkrnqO(Jz2oPGReR2kzZ*N9s}G8(HxC4jM(IVDnL{xe^Os}yPrIjKvIQ{|NC_F`N+8V`G9i%EKfSJKf|dR`BMp*@o!gjxPkVQFAw2FFqbm~1D{V%^mZaK>XX`mDGN{2=%57S)noQC)Y-MeO+aOjD5hMXfGWF!mB}JbpRPVm~y?rk0(veCc(ni5;IrGMPp3J0_)KgP?XX)gs0E#9cZSll0NLj4wmfYPhd01^nyK1LpvL&z`yF<%)ysT1fd2Up1EzLy*icE}Tgju0xL>7|D27xwGDvgV1)-_2KXvr}R8i=DBHX^}BqKj&cwXD$ER>Z4iCe>_P4Q2S{T3t2LHi|aHZARN*trjg67B-51I^_kbjab&BP@^PcXpI(9#3Te}X);J-VxrizZARKF7K<Bb(PE=Tjg6?ZWT=g-R!xghjan$%39+`xuxwb2R8&!En<9l2t+KY;OJJsD3O22_JhmNd!A2A|C~dS=HiRo>3t*+PA~bDQ!f7=Y);1C$6b*`PnX6$#XR~e718PyVvZ&gI)e~hB+KRSY32Y^`N^J=HYSq|QlWmeV(V2>kV70NR+R+uF+ACJ0V5lgzi8M1}qSX-^jF{CMYBj8EmLk~>;_X_CUT#}h);7k*f<!_`FPW$;fo04DI)z{yCBAM}2(vA%7Oa(O4KYI*EgIH~YZrHI-PL3In+}b$JezwSM~kNSxK)}iT{U=W=B*YjVvQ!)*wnHsMUaXr*tHvLWZM<7RZ+GvMYL5EZ5j`k3}CNy+g5>7X;pL(krT~OF&O}nwpxp$eY=K}7*<xXL^*~I{LIa!X6*TGBBqNp6^5x8l$onO+Z&Nt7FN>OqBRyO!KVATSldNGVzk*pTLl{}rt)BQw$iZ~3M*;}K-5&5M#h4vn%XLifo53>ut{jF5o~CqA*@+6L=~)>7#k#1ZHyY{HH!v=8ygn28){OpK_N7SCIHGzjH)c8TNR42jjA;iRYs{XqZ-MrnGzcj5ooG0v89S*KSs`gtlKdyRkq5&t(#U98BIo!CbUsN#<6Im+KM%b)EP!r6v;LzmA2KkBNa)jMU7aft+9(%Q%Z%CTWGB&gf$k+TV*h<'
        b'ny@G-vW8HqQLABDg*Fn#6|7pK+KX+YVxw$hR!y-Qv=-57jjU~L7P8w>O{-?09~#4~RbsZr4UpO_n5{)<qN^KXO{$DUB}r^;QBkNVS*4p<3e?*oWU7m3+hbcA(Q9IZP+E<wn;S)oRn4v0R9jfAMl~ijB*a+SD+s178)I!o*xHR!$~LxDvbBk@cXBO_fE6SR3|NBL+Zd9JNNBb-MJCpbMOXD}R}zUf%&NgPFk@;<K^UOe(pWYqF%Vltts7%jjY+mEV%jP+hO$Yui&3OehA7&>V$^DpX+@-p2sX4@wPK>NrovkWP|C(BgtKKeL{wPYM%dXV+7Ur*qQ=`}ZL&s9MX^z{HDIY`txS_@W+seU$r+U<qK&m=+A9_d5o1{-l17cHX$01^ZCKii6kA`$-I27gENc`qMl5P9X*H<Ej1?B5*(_-`qQ;6gB&%q!T7cHYV{00;ZH=O~v9+M8jH7K>Q(~JGC@VDDDvfO#HlrG#t&3EfQLU(p8i1mxqT3W=jTX_W4Mk!#Wn_e@wo@pemFu%^wS!qLL>5XhTNbQQZHrcm6k@h2$!)Y$RifD|8q{dp7Ko!w8mlsfwWv{)3rw3)wkFY)h}JE%Rx2e^8e~e1q-|zt6&jkTwkv4}qiHRnNi_zeSleS*wy4x?jGIQa1*=7<$%4sNEgFoNHL+NT)M&O-H3W!~%EdEQQX<i<N=#Exuu7W7Hlo!Sv1~>xXsa6nSPiI+7AUqztrVEDY^8{_TSmca39SigHpbYsre;MI`_~y61(`L1gHf$fs~R>_7-DQ#)&8ouRcEoccMRpWt(ikms?DjZG1F%jQlH3jR-&Kz++$Wuw=S&}q790Fz0+lzYefx|8n4C3tXpELEoju1D-77sZAK7LSqQ;Um57CkMs}EV+KOdt)FjJV+FI46Re{#bqjx)F<Zm~X{B5r`z(%SgO);^mDmF1iMT;3Nc|VS*uQk5zNs*8vM9WAQEl3D~D8hZ+_R#@BdfLr#&X|mrpvwqk$f-<HTM}r+hGdi@&ZcQ7ppY>riG<lErc6MDQ7ECc{O|ev{@<6@FYA9_)9uMdnKIWp5u^n-E2>j2>#sKS@4dYmExv3qN*O6hi$+3P?#{V{ltw`w?)Pb%b45(pQ7X)$B(Q}NGZ6*|+A>H)%D(Q=MhTV}1VV*?N`;b4ps=Mhikd{5DFzJF5funoHYp%tN@{GhkwT~29imwf%Efw@cG9FXEXp*t'
        b'$h3@9wuNaTf-5sC2}uhxFrXon(oADR3QUs`C`cq>D>4Yg(^C{BBEcmxQL6<=TLhX-7BX5bqS*d*)Dq7-mCY5?T&SORxo>f{xnnT0z1KINi_P!5oZiKgL|P<IcT(%MciqiI_ie?KMH*<DD7&q~jFpi>gs4Tn?h;X?iZQ0d(597)$V>toMwpRrbzLSSIk?10qD2!F#K=fQ%#@6=3n`L7Aep8OgkV`j&~5&;(%9SGt+}ksMHOsT#Zj#lvO=_q6@?o9cfNKC$i;>jpej<08&p<|hDxzUEe6R}2{uimM%az2i)gVHqZBb&yoV+gS*eOv%B(AD&02+H3dYG9t(9Kkb`)DGtL+;oF2==EQ)0H+ip(C(ndC>h>_vN<0^4g~dAmB(x^_2~*v#m|$&Jw?R-#)-t*TbjXscncTNK$frB2XSYNWQ2wKkX~u}zwpsg%lXM#@?>V_4f8XiZqLt5Hg96`4$IrWs756_aUEw5^I;3T;ZZTLD<36{`%aDYChBih_${YAk6nqN^KUtv2bJjZ7&;Y!t$_$`mOqP*!5LQ)M>Qg(Rwql++lJsiYCMz-p5lMv4kH+N)|Bf<`5pMPiyoN=0Q;B-=LBYBnf0mVB!Xv&&{FwyX^-6xl71+N!HyKE*ptYNjaE6f&D?)v0$kSfr5{+YybjSvIJ|YhtoSO`<VO#h&e4Hj84KSS^atYa3D|291qX8m$_!WX7%L#_J`CWo#9cGF6JLXwh0UQf;*+#Z+01D`S=iO}5EpV9LzZCdmt9YBrHuO4iv^D`M1?Ygnrr38<kgYZYn(QLT`xMXYOLzEy5Uv9Y676jmhK)N3Zi86#^HZDVa4187@Bt*Nzat)|osR*Mu{Xxmg#MH^W)HCCe}p@nU$GKLMKTNP-Hqfw1fSk^TWtY%u)WvJRUV$~Yjl8Y6P*rRP|tZQh-u|}&H+ZfeBrek2zXt5f!MYc_`T7t!6L~1rRH3lk&md@_o8BK}`D<N$qrg?2PbBfB@g<)B?mJ4b&DB6v*nkpi(RBg0{C8J|hT8)UTn_`V)Xf#ENBC<h7N{CEsY+|CLZBos>?buLNV_J!cY?6#d#=#;)ShPklw%DQ)!cl2R(Xom$NwY1JSuBuLn37PYYZi^8Sgqo1x>-|VHbS<GWet?As%TNRr4Yp=(I{mbM$}U_qho274U0y|VVfmr(ME$7AR;w3tjb8OjIEf-X82LJA}ve^+A65qQC4kD'
        b'w6zH{3e*&crcIQLSd0<1MQV+<G#bKaicO@WV`3_3n<g1-{`G#NSDLo8GZYzHHp<1ViW^o-SkzUh+Zx!kR>c~`iYbJYtSc04O{k>>QH>aiBNUd67}bc-n9!3T!XpAr8ygxdT8gSG8%0GGh=yjB7BtdnG)hw}Qz%i1HKj@=D{9Q9)KFqUS*nRPZK&Haf`C@crVMH=ilU9GF}152txcItf|{6C%vQx^Z53kFMWYstAr^xcBO0+5*tVjqQMIVsYR1u8Hpa1H#@MWt1~F`CftzbY5^b#&Mkv){ts2l7DA5(MsKKj6w2&s&i(?ffi*2adEvhVAX&~0IXt8Xj(uOs*Hndw7(Xj<+q^5?&v}<712GO+?n<2DYB4{yNZ#h~qP(fNKO34h^Ld7(wwkp`wVx*+l*od*Vv8x8!48ki>qO?^?n5G#@)NL$kF-)6gTSY}gL{TJ~3ZluZY?g|O$(d23V-b@RDk9jc6(+PsHmqW{Dzt5s3|5O+*o;QTHMJF{Sgjh`HmKBXf(u0&jj?Q&v8x+ss{m6nTNb3&3uA0(s!G_bnl=j5mZGp&ijc5Y%4jySNurX*nMsh17B<2LlN&`PGQ?vHY7(RwY-FN}AtK3Aj1n?L!6{N8(o9iGY%szI1|&#C2qdc((OEV&s1n;2O^Z`8M%9h6Yeu6`fr%s`X4tW#Q5h*RL>P?{5v`4)sKG+0dttNZowii4>!#FiGMiTFSv8GhlWQ3g3=x4%k{~3}2pUSg-L=bIO+;<9Vr8I^)SFQS6@yG7iIuEWl3Nj?HjGvcpsNw2s%n!c)-^;jHdA6WlvEhhlp$avA(;j?OGTi84YmYLL9rBy{OY}ziKr{Pjf-Y|HFTmZ$|^m3eOImSQH2_8S~dUf>O*T$8Y@PuYExD=G=&MV2BQ{>8$lX{1uYSiDp3s5u)lxWT)r9#@h!fBPpqJ;t!WW8By6Q8@^C8xtVO6ODvC`7wH2|cq*-E-QJ;I>8pvg4Hf-80p_;~xRy1ig*o{W98mQXF#6)PKqZqVCH5+DVkl7T{Y;0*Ao2rc(u4&!2sST*BXxmycTN0Sk#7s3yX04JHs$*1W!6uEgR*Y!XVo22$u_Xq{MPn9%O)wF%qKMUORx2AxZB?S%M4Lg9qDt8|6|_rWHMZD|t75h&tgK~YD9XX8D;QH^w#o`(wpLSEn@ednEo5yrD`l}Lv|B}^Sg5EhRBeq$(Q1vTt&0Y>Ajp<T'
        b'(FLNhP-{jlV`8$|5<wc1ZKTLiP@4rYHj@U8l8P&CatO(`DK;uCjj^jFL%WuZCX~cjmvnBL#i-VsHmD6$V`$q&MzmWIwMK~4RGVX1k}_hXjS-7$8l@8zLTN){v{eN|P@yJds1(X&szE`b(rig+)f*H<Mu00uq74bCsHRa-jjAGM#bVlIZ6zkv5sPh^Q3ayYH4w_8ESii|TA`bpSNOKqp{+$hMyzP1VOd)R3e?KmWVXPnh_;JtTE^BXF{Im4ZK{o{V#bZ2l+;CFtjtod%4VUY)rPbZR>s=~jZvaBTMD7IYQYMsvP4D}qR|CKQKM+qiyERe6$VRMD7K2m#8{(7DK!ydlGJJ<DKVLhY+@*;ShQ9W(9A`nA(Xa_tr)ElWZ12Yl2MXEHZwF^Gieq6^~j9^5k|>T8iF)cB^a?1Vzd~UQ4GOFqZ<=26l)Cm%TX~>M%f9Vl1*)r)fn0}iL+~Bv{p=7hz%yuQB2vEh|40Zn^@S;Rw}d=Sk^IZ7>g#Vij8d=iZ-$a)u^o+irB`cSgSDG6;?LXn?@=%L~WBrL<B`*LJdi1rfM0a+A*Nf8&QKqT1cZ3MWQw}7B)*1nxc&nN^BKo$O@#Xgk-TnVAiQwEt<1wFsxxiWQf|v$yP0kDYR`y(rU4y*s-i_C5skHja69GD;ZgfMxhgJMmDI})+`LPYJ$LuEfO-Are$na#VaYb5ww`eq?2G}QDl{oi&(5Ag-KwlBNS^uQAU!+qZ&12(YB*Rk*rvv+Dk?%qehCQEKv|@s5ZvJ7B+~gDUnTBp<7TYwi0jMyHKobYKk>Rq-%!XuOv1^%SkAirH!PmUTj;YH6+Ydi&i$G-#R6-gqvN?wqfMhZj{+ZVzia0+O-u}k|;3l+SeJj*vYD>#kG9tdHuh=+Wm3%*foYGDEwhg(wHEKi?%5;TUgexZ5ArVEUlG_*+nD`K}BX!np(|~?{VLEnQJYpU~Hn+jj^gtLT#Cfq&1pYqQxe*OIWoVCJPl3ohsyOQZq~|7TGltMX`fQWZ2l-8d9TkwcS@V*LK|^B*I!ySellt|6ua*^ZWA;CH9q!ddRZC7Hy;yfdf)XT{9UaE$llDH)%$))pTh)^WKtgt)AC;+-aHpb_$0xw{ao+^T{I2N|4lBdhPRVz4YVTw&OEvEENM3w5H0kM$Yy3uf22cd)3>Q>ycKCq>y7JssgNSrpi-HqZSbcOxbM$tXZWIp|q$Vk%I_g'
        b'*k81hlRZGGo!CfhRw7zm(8hIz2&|l-!}R=?Gmt~_%7T+V;DTlYFI_irkQI?+4~aBGQ+;!8AR5TJm4x|h8HB7pMf%SSr^}%o_^Csb;Ak*@L}n?Re&}oq`u*Q-xChHj^a;arEldoR_Dm+_mW<ICJ;~NXSa)Ne?o0EQIr-q$pkuGX8j?xbWvz{UknONYe6O+a?AOfQONm2>djzMdri&OKjr&T8lrW{<qJORqay>&f`A4?@aInd;Qt`W*>U~ew_jQb>m>L0>8M`Kb^~Fu=m=;Ce-BV;|%2oF%<BQG|c=+{}1mda#5I2)-n1oP47{kLWj=t$g+uca_U-_3o@%rMTS&E7)-bK4bjYc&M_TR5>bbA|aXcdfvAc+`?<3SQkLbToXnt_y&r*TR{QyW{gaj`ibBpJ&{g9eb)g_B8bB}+A{8)^c!Q~he!Lq^22MmCV79`4m5DpV*p+0m0(YcjU9UT(WLMu^zj#kRj2o0{nwikZCIn==Yy1V+?F8uO{T<WWk;_>6UfR@s|V8&S2R8*LWQmWd+?Cbl$5YL;73t!!foY^D?%LX4v*OJQ3nnMP=hs;g`Bv7KO+$rNhYO_f+se~UG_jTwrOlTi@FrV|7bMNJT*EsUEemSr-t6xxGdZa4h1zrAGJY8Vsh76LFqf?8E(H5P&`v~3k4XxR->O-*XmRj?+(TEw-6$~6qdSxD4uRx2`%OmFJLp||qbb&XqA!_}LUWj0YkK`Pl<TNbrzTAFOBY#sUGN#<76ki`QtDYG^ewl*oK#?o4d!K_x%ZEx1MGZrnP#x$74wHPt7RU1oftZ5RAWQ1!<VS-z2A!{~>(-UZl)un;c9jUc8t*9GGZHq-wYKXN2)NGiIvrN`Y7A#8AR#4iE*+wW8jMa+Gq_M4{(QRuQh^>PrRvT4BZLO^&k`~z73u2{Vw6<oT%}mvbY$jr@l*-DhWHvUcV#&2uH4IU)O`A1ft%OF=WiqmgB+?B-6|q%WOsv_c)tFXnrchC$Y^f0`jAK+(#WFHYwx}&i32mB;#cIkkYS`7YX4--^R>f^?S(b_hWo<J^){0vcY#R$|v8s)WGR90*iZ!$((^%PS7R8%MlNmE=GA*_?ieVu|?%i5bVOZ4ItZLNQpvuOB3AJdf*{wy5F`C6&Rk2pVwIgV&Wi5guV`EsbSixHswm>Zuh|0q&YS^q+ti`s*qPC&47LBSkXsuY-)-8(C7J{Zqk!)5<'
        b'mYZy9ji}5lnY6P|!i<qy6+*VvYBWVy(NJkMjcPTDEgFhhvPx}Q3X5pklSYcsvQ>!DqehcSm`PMvv{7m-8yHP%WVKOi303knv#VPuDI*HQR>_uIEZIg{!K-aSTM}kXY}A(2#bz}bsew${Ol28bso7@EPt!5h@(a6UvbH9aF-==3u|k4M&7`4Cv$s2Z=XZGW_pVr?RLvVxrPC7F&6`n06JA_xizP(|b=xX2N+i-{M8uR@ic3bAXw;Tx>y;)kSt5)=$}y=j8zoCJlC_lrq{c;)`Mui4TS<sXeml-}b=zFueRt9gNSF}TAikB-W-7V6N^frd{l@h*8l@#9)YPB2dHd7Fq{C#(OHC6tDW+?Gn6AtA+bP*>5we?2ifsyJ*-edDmIuoYuvSy{#V*xNi)7jw)lFjQTa~4f_gdzt%+eah$wFB3owDxU*zqZviV|#9M%b-iIjG1LsI9YB1v3(RChvUN(AAR9akot=nWUmjWXPE@Yh!Iz3R0{|v2BWMtd_=wg&NkZNw%UYtrpgjG-@zygs?@M?Xbh9*`#S>Hlt;=QEV$&v_{HNY^KnlZCeVqimGgZYY}T~ZMK5jL2Xf3)sn)qF-Bsx)tQw|g41f)*;HkOQv|Rz8BA8p{`;|F)Y)4ss|wW{YK>yX)-5K+t+BCcqg!lNwJBi1WHV(ZDV2>znw5y!%$2{(tFvrcZf(O2w9?f@v095!6-L#KVA$H&w$ZH`v~8l>8n!W%6FGER)L|IR(^$1*V^+e&MGI)uR+gAFn=F|M7}8p8qK%l;N*W|pXx1%JwG%e6wSpwojkYZ*G^0k+OsXRWprcsC*+!(*V6CG@MoEnZtcKB=hSR%r(GgO_r4@@(e6yx)A|q)Et!)+-ArvN~ElRY0Oy)?YMJn22(zcs0)srk1)K=83f~_)}Y?ihv(=lx_+Zc^jw3t~#DQy*ultC+5G_^^EHEdHRjHNcksWGv(OlnI}Xsc|j5@LqcvnypYZB2rJrmRS<g<!=qY}zwTXkbtz0WEB@%UH7;MWV@LCbb(_u~x>^GHor3T1jE8DX^B(t&z1x(#)z&wqR{-5oFqpwj*k+QI(3qn5NiMVMfNqtk$KpR>4h)YZ@pRmZMu1vki<JYJ*JHqT0nKv1qJT-feQxYe7hw)s3TQwTjVJD|2mhq_)E#Ov@HCAh8o<(K8B-gl_8>AknN;Ga5}+2{w_NNK+Ms86h?+^S^yd$(N~V'
        b'c2`<<D^0fFlB(q!LX=DrL{ni~CADo<X|yY7Z5W_!S*vQw%oTuE8ioZh#cJ8BGPW|BV?}IjV#QdrYE4=y!!)uJY*HGisMR5>ZL)7Tr0gqVt!dUfQ%w+UirOn^wUbe|<ITNE86rtT`syf<#V{x&V#c#YVy#8Dm7v{YNi?A}4J=BHQAw>DHrXV$ZA{Ikq@-HX%vjVILZr%QOw}7`rbaU=Ya&Qg&DprcAktN2!W7M`{yOcHsx_^PL?G5!wIQrjZD_`}OlsJp6v~CL)r~6IO@c!;F{?FYHnbXBD{N7U%qwPA+JsWgQCbaCO;K7lqhnBQNwKtJQL(KMQ3f`os-&YB%mx-K7Q|!qw>K)fRTP<~v6YE!icK3OV%pX=wMNZZTWm-u)Mi$ui)L2J+iKXQqZ&q$mYC57OKlQU4T#e!r4=f%v5lguL0W;9h}Nj6$)i}(RBaa0Ykw8Fg|kyD2DUM(%!6XsR>SrD_m!=h&|1Y-Ev(4JptVtcEzOO!DrTUdkz$iIF)dpgHMD9?Z4tI5GbqynrCN=RTT^CjLuS<y3t-xmrrT>Owjs97EETb-vRfLq3M*o;6|-Abl~~rZGJ#aun<SHMsA+Ae#G5N^s7i$>4Mr-2jaj8iYa3fZwl+33j0~j(Weib8ZK{n)Mm8`T3d%J}NEB^EWj3OjLLpi;7}P3TD`6tGB{i`uMT)A*#WOW#3K?5bQn6zbZD!iBwt^_gmWYk9t7BTyN=B1qQWPj*D4C+RjkSwu4T!3-V%kj`GzO(LY_^24RG}iUQ!zqVR#OUQtkXcX7F$U%QJB=V7Fex~Lo-?=#i)&_F|j7GP+Jt)wi;4d8A{lM%C!`cmRnI|)W8u^QpzS;wyA8%Ho+mAWic#mnu6H{vLjYD%Ue}!wV^c?QMFOFG*DSEnlm;c)uU~SqiYGY%xyB*+Q!vMQf;FJs;z--5wSsRRc)|s6KQOlZ7SPjro^p^DrRXm&7_dj*cFs*wg$mlN}B+!s;RQA1#DAhP&KPsk_t7cD`8EF*=$N{P?pPWipJ4u%*a)#LdwJ{%2Z=awGpZcD{Q2zY@w?*p|%vmY6D_TkZnfPR@)+*N|m&#Ha6L8+LGBC!BVKrK-#t|C}M_M%GgbU+LJX?ZDgj(Myf4iMT#>qtrSFS7O_!{ilbW=rG)`hlMu99A#EDPu}aOTp-fi9uqlGG7TXo1*0N%#);6&fMx#Y-8Z8mAYK^pLRvNKc'
        b'j8@sJ6}1_#v}~IjShZrcjkQMDwMeO!DpDY!D8Z6jMH*uZO))8wQl<?tNlBwHLt@s&CdjM{V!^CZYJkbDnu0+lqf1o@R*0g_FhLs@HYm}E*rRHdVy0^vEu$2XNs_S5sL}`~vT6+`EJTr`M95<lG;E?tfrTkTNwh}B2#UswNRSnqGDVVvFl5CfnoOkxrpZ|>Y?g#%v}BDVG>C<UW@4t9n8=i|nuN(F+hc7T8a9&_(X<+gn_!zZvdYDlXts@{8A?Q1ifJZI3S`n{X$GX2#A+(hgw(XFTVZVtm8~G!Y&IKITM4wOEsCX@Es%>=inJE3nW!j>V`8#Vwu>`ujcU|ti!{_|wTd>>TG+OtF||roj7HfuF=R+&kf=~23XB>mEk#kS8x&})R8=!cqXwj{f~csmYi*LYG*)I&sBJ-6S*vDNW{TPhjik{LwoRi}CRV{x)X^DRWd^NEsM{rsnk}&tBU&pP5oE1JQB)Y)Yhx8`nz6K4(QO5dtVC;Q#kM0FqAM1vHYK8rC5qWum8q4CrnMHpYQ`xo8mw$>VzgM>MYc_-+M>miQq8MvObQs53Tn-TM!?uA+ihhg)Gd*%YiQN6t%jQsTNM?fTBB=8H56lGESS|Ah}MZCYAq6?n?YiVWF?@YqSljaZM7QM+ZxO)n#M%hv=9_!R*)+jDVU+LCKZKYCbg)_+bC0IVzD-ipwz``){T)Rl9Onti8d-qjVZ0RjkQQx*vScE+KX#RL9`YzV%4Kjg=WZ%3eB?>wgOaT0+h{~(9+qm(Xg$Uq_)_q7*erD*=a2mjT;+Stzy>3qft`WRc$8KD`ag**e#~jGicce!Z6s@F;Nvprff;I8&)+@n3ZZM(XB?BXoAKx6s)65Z7kZ1X&QpHteb3T#BH&y2C-P!#xbKNq}v+Qm0>ovD^ayJkgx@XGa$mOYAPcYV^-T5);7^)C7O+j*sY{uipElzjZD?E5>ZWCRt>1pv=tb(HrU#-TWV8eCKZj8DO(g#pfPGHilYUrM%sx@n@}Zcv0DmetjaYhY*`2*EMprGXsa7yipH#BixOi*30T^Sg3+prTQeFUwks7@jj^_ht47VMGP7kGfT2<uT2|4in=GSJT7zi9l!aK^WQsPjTN?#Lg_C6}jk2~Wipxb7jf-ugTM@BQwhKk6DwNo;V_2;i#bZ)Ni)&1_#jI*gMzmu@Y;72^VzxAGY+5yqqd{z%DA?3R6-8*QQIR5u'
        b'+KpJ%V_Jwv)j_r^CfPMbj9A4HZ5qZ*RT!-sSlUY#DrSpl*sZauD5EkmBqGg?8%Wt?qKra}O{ysq2&-t=+ZAILm}sclN+~4GHL<a<8X{QBB?VyFHASL^V2Z}5#)&kdQcRREM37lAsH!U#v8gQ;q_QRi(it(Z#gh#(NTMj9kfNfpvr<GEK}9KuETUyHr5c%{H6f--Em4v+qS{i4kP#XtN(j{`+Cid*)WK60j09+!HkzcA25Cf;l@%jI4AfL;*woDg#$<~ov9uV$CfE~FYa1y+GhrB&1}tn)gA+-UDMm_WBFLDc#WNTp3L>UxnVM-*f|AAnNlJn&Xl$Y=(L~6?CN{>SZJAcuY_`%2Ry06TDU?eIwPLI?tdbOMv8076LbV97Cfi#UM6%0cOetC;X|T+uR77mVBGg(WrWDEyK}aYx*w~gv3oVma)TXw>ZAm3kGd7KhXw<1o878Q-AZ-}68jZ9XgvQjPNu?ITYE&|5nv}+ojEq#x6wy(W3S!7a#z~n>B_*iV*+z^u##YE!)f-}xEu_^3nvt?=P$X0gwFyQ>h%#zvWuqGy%{C&l3SuE<Ya)dOB*i3%NemfgA&NCcsHRf{qh>TwH8Rw|(H6uT49192OGObNXxP!CL1L)JW+JHA%1oO=#@Ml}U<p_nS*eYcnT=VMtqR%_Ye-hqt(CGXZH+@KZLrkZf{Ha}(l8{gjI2twQnt*j4XF!cwkd5Awxu?qTSVGh5w&a;wM4dsHjQDdTS!|KY%Pe|lrbjFKq#zJY^{xvYZb6-7St`HEu(C0MvEm0gHdZFn_4!FX_68GsEll_6lx;IwS#IZ3rTHaLuyg7ik1m7SfNr%Rx4?i#VCj@WF=WPu}qDM!kEyJWrUGZYciR&wHs7hS~k=gHpbYPkx^<kjaz8Jsx=JJTQ*^2iUkT|ZLzAVD@NL*TWuDjZH+`qXtbJ|TMF4BT1=*CHd6^U)v%Rqw$WzAVyQMp%VTE3wkp_7lV+n*m5rp>sIgepur`X(MT;1;V$@bPDAYt0YAvaXNlQUyQb>l$Q&x)DjgpH|MTn{lMHVb=jbb3QQ5qu)G)&R5Y+^x8i$=*+6^*qOqOnD>j8I6}pqm)TSdyZEB(bAoQL$09YAj^Mqe-((qN*$rq`|bwi4|)k3QHv|B{C%_h^%db2r-#5D;iCWh@~WqYbL^N7LuaGWW<&xNw%dcR7GP}HrpFm)*~5Vs@RH6TSY}1'
        b'6q!=n64+v}VwhHGYEw~LGh#N;MYL^3&{oN@s)~ygRLem{sI`eB38^${qXvz#MHtjo8j>_sMH(ceDAqI-YDy%snrM}zqa=iFY{U|ZG)pZZtW`u?7RHLAHnAGEiqTezDiM_%YZa_*iyLUxixwkQ7NFIQGSO`o#j;3RF`~mLsHn0*Xemi5gsfsM6(p9$Af}{CLR3Kp#*<n$4Qy0xNwpe_Y;A3j)r(@-sMy7bv9>K^K^qoKQfS*oElHzo6|`zf1~X{VShkARDvF?@*tD7{C^n3yCQ*}8WHe)FqeWwA)kUgeRY{XZ2{sbNS|r&c6{5wlu~?|skc$;WS`!e>qOrBMESj;Z4YdVoHlu2TEMbFdG?}rqRv43MFrZ5|+M2OZTD3C;7TJ`WTL!Ug6=p?jR<X1usy5JC)QHO1)-hv4GC)a+i6u5b6A2=KqXJkcZK9%0wWB3uwH8fn8yiO2O`_0{O_dc@8*ExJn^0v9SSxEv1+1pqYBN%STV`3PwxE_YBUY`JTWZ;6TV)gm!J^SaQ*BgQj9M+WEo_=?iD_hMO^8xh$w@ZFqS&_6HnfQS4CvLdSZ!IFnu^rc)JC<VZ50tzSh1$9XsI@m+gb=Mq_(3hS*5dOW>r%&R%Qm$*rl>1vJHW3R?<qgMry5_DYYWng4mSXHl_`zHEorv6vC;3vt?##G_cBTsMWT{lWd`i*p_2e6|jp~shZVe6^b_2#@hteO17$NNVWyEmc<2T%_cNiM2Zwv6_VJNG>oijZ9zhVNEVwl0!qy$GFwzei)f>4YSFT7V{NL#G_fgZiek;QnUiG1nrm#V%4|}Gt%}&x+ZusJ${Mkf+R?JBSesHdg=||;)=Me2D*~}Vt(usYY->SlNm|xfAhrdtvayY*D{QTpBqg?Fg;u6wj8UjlX4F!fMK%j)M#);$HHzCy31-waVU~hgTWk$xZBbij+fic`8%0#ckSj4$TV#@I$|NQxYB5Y@0+bc9vk?j_8d*$RQj}&*ix#$4GiI>X%3wyuw$W`C(<&vVi&SNz$(GhF2%5#V(rv3`Z9>^n*$ZN=l994DC2dre!)diP8r3aqq)eie)H0h$rYyFN7_4nnY+8#ImO>)R%u_Wh3for3QKZ^QDTM?E0%~TcW-BmFTBzApwWC4_X;Ws~7SORuiZ;z?%3(@sqfp8=R%$IqjkdA0S}mhiiyEzx)NLBo8ZCnswkEBGZL)%ms4AFNFxsP7'
        b'*w#(4YZO{pRBV<SRGBptn7~x1YR1-?NLfjWR>+mIm88o<4N}-p6`K^OT8*M&w3(FK6m6BZ)TUW5tszZ{RGTDf!Aw<cm4;RotQOIYRBbe^G}x%v+Kd*oR@k&{Xf<s}*rv*5W|L~n64+|S%|Ny#TWup^t&~e;t)p#<)LOF4VnzZM2?UKL5I`C=rEHrum9aKcVX)Y2(``d3iKx+5Ohrc3O^V5}lToS*NKvg2V`61SB5AcojF_y_GAk^tg{i7D6pLXSTN7Yg0@&IkS+=aBYeOc6t(l}&lUZ!dnoVpnr9_EJ+BTvslFDmoGL|;ju$IaSrrB81W>X3+MOrNpqG7GJDm9Iar8L=^D^VLlO`@?%WwdRG)k(EcM$D}VRuVL5w$Zk-YC{kx#c5kg!pRA&EQwK!#VN6ok)<p!X=_Hxn;TZFhT1B&gII-Zq}T<tn@dq>#?`THW|qMuv6WL2X=R|MM#EcD644qNHH~enB5W4cHn3YJqS3UKw$f2nHL?||l1-S|i)7j`MW$4-Y(<r!YRL-Np^{k4B1~+HOj{sSC1ffqMYBsvDA5~bMP)3gN+^w6P_0JMY_!CTLZ(rZBE)57VN}%7Y9+EW6>Ji<s*7nAnvG4Q+L^6jD;l=OQznuu%`+A(RF>PC+_Y>~kWfh~#Aq~v455h4Wu=*BK~*-C#j7(C6@gfgglR01X-rKulW8?GRyNrqT2h$Im<>qLlWk10BwAsuCXH(rw5m3?C2bJekjyEqEr}(yK~1)m7RiRKjMUp|Gbxcu)>gLD8fz7`QMGF}CPGYwMz$@gjT;+S*3lJcn=36%lU5Mg#j$NM3s}*sCetestdyE97BVcUO(rUg+eEgDG|Cbz6Bd%tLn@Hkl5Mj}vSBr=Y!H@;#g;Qkt87V{wxcT=Ocj}xm1xmsEs`rn(9AO;&7n53T4@w%rfk?VNk*iW*2KihR@sulnOPb^nlQvbrp!s1qFW85Fq;g>gej6zvk=TA*(TVTgGDK01qQ`M6B|Pk3`mIzXwjuKhAI?HNMa;0OsOc@lV%z%6;#U6qiv{zY=MAHMQN3yO*YhGqG}A-t0YtwEk?$x8!XZ-G)xm4RE=viS|(KmwNaI^sBNfaZ5LckmYAbrm}M%qD;kZpGSM+gTM|~lwhLujD%&QbTWGOmED@r~u~^zdlUoU_8kkJfn$Z}wC`fB2BHAqx5vdKJ)S4;^QiRQ0Y}%VPQp;OVC5F_a'
        b'ZI+g^ZCDb;VOGYqQ)yINDNTY}+bdwJL1jWxY^>UesxWOyB3l;4l&n_KZL(EtRT$Nc8*0I-qS=cq(-~rBZAR4*wy3Bm*xMzss6vBOq?V<zqN7=3RLG>6DKjy%RT^d@#A{+A)fS?n*xPMr)~iOUAl71-*s-m)0*tD{wrOcLQ*B1XT2NZrHlo`WD^ZQ2t%|X2Y*w^wWDv1YsI6$#Q)x_ShJ$RHv9{5wD%LDUwu@<^TTu~NO_^ILY^-T)CbkU~YAY7B5>;ZXku8F?s8-4r)YUMpk}y_fYGn#-u(4Gdj26b36m6{*&8dQowPRKliealZHluBeSk^6zXw{0bS(UJnX@zaFvQ*7Mnrg<{Ev#!vXtp&GYa3*$HEJtkOx7)pNw%yNq>`I5M6pJrY^>Fqg|^L9%t)riY-MFqjV3g*SZc*IP@@=0LAI%qYKo|hsMbi)V3R>u+BS<u3{2J&QCP-_nkbE<8rZC8+M5*2ngWWgqiWhLWGS?4T82za*-J^Hg2M=yut3F<NXRv0Semjj)NGR*Ei7dUt*u}vGgE0JO(>|eQK^L^8z~5;j7g>xRGFC*ZHrBVK~~n*v23kPRLo69HEdQhYTE%u*xHL)q|Dn&7{#<wTG}+0+Y?}GRa+!$Hm#D|R%X?xD{N^BRu!}@i$z6i6%<<*3=y<wH3f=`Q5KD8)smxQ7%^nFG-GWgip<uG$~A48u|p|Mv00f$+O`zUTWS@BHD;iu)rv{A1+3UmRc6|$g)+z$jjLd7rdo>{Ev#s?XtY{Jpi?DUnI>fvNLH;2WvqtDTN7n$n!?(xi)yW98${R>ZKzhpRw&I|Ef`TnnJQwI&8E#Uu`xB9V$rn}+eNjDMWi)0iKd$-)(S18g|xI$rc|2AfMzwL3{s?str|$pCPA!e15DP6Eu<kc3MkbYC}Oh(l2K)BQxY<ovWpfgZG?<dWn*b6iV`&?n_{w<DU#Z;D#W!=wTKZUtXhqRY?j(-Y!F#Cp;m!L+JP*_qf<g!Hr6!FCbU}{CbB~*u%_8YRx28%fk0x#wXAB}3N&R*)=Og>Xd){_QMG8ZY8hBi!9x<+rKp(JEmab2wknKhEntmk)rzzmS~ja2MXXlJ2B1|o+O}5IY^7-17P6L&5JY2Dv4sXDvMn0QX4NcavR25m5nEI?m9$pLQmA5U4Arr-6b(&-Hq=^KwNa(EAZewIt1T*KmeRH@qbx0q*rsa2(8>yC%E2QP'
        b'#SOI^6l{}A46TJ>s~SudjI74gZCRUBHrlHZV5Mr&V-$&-HDRk1#cEbHV5O{Pre@T|GMbrLn_6ROlEzUZ6{}F$1z?f1t5B`7H4{@wn8vCivSgW!YBnPzktQjWp{-imXi}C<WhRzPG_xZqwX$0b*;cH{mZhs|)&yHtD`_ldlGX!8lVVMqP%AboY6{t76kw*<%PqFiLlVm>B%4|&)s0rz)s16D!!l8ANs82^wy~0nZJ^Z{woPLjNm{c@6xk$!tX9g6wn<XbY9_?m2}O%FlBi0hAQGiaSfpqT4AjFWs~cllMKpz(u+6k(lq}4&Y-L%gDx}*+jizb~Y??N#V`{;Tv}z_|O`ycGqS&F47^bB&7R9w|ZBoLGDPdShA+;4kX@n`XOj!~mT3WIxVK%iCLJKLSVA|Mbw5rCTX=K3GLYh=WO2#23EESf<%4X7RwrwG-ZBe4eptTjEi$=!As%*+qj8xLWXr$4wVktD6B+{nZ(Q8U&tuqmrlQbz-8f{@)ZCFv2R8fjzwpkfiiYAEGR#FT`WXP(rDnioHvax1ZqS&^JW>KqAsI5ke5w?<JHI+1^%96wyCZkhDnME{hX{d%mij_pRjL8I3Hd7#*D9qakwPaaDS*se-LP|?w)uv2}8x&UBv64xHNm(|w3aH9v(@<=&Gi1{?TA8&ap{B-#m|B{nXr$0ds>&k3%E2wR%ElDb)Ma9}H7MGJN{J$6Y}!~>WidpQ(rZCUrfrKsHf(I6Y6h7kT9aa#ttm#dP*yh8rH!nRwy>temd!P@Dp>^vVwogZ(_%&}ZG|e0jj^?8)ryd#Q4$dvYFaj%6m2OqQe`EiDF~8LL}{|cuw^l%CP3O_8q`fmDXUvkN`|m)Nh?*V4XQx1Eu~u&Y;96(*|yDrS+S;DF*0qmH6pgP6|!b*)iYGsD`iEQ5lNd<Z9`FMHr26PMB1XT*$srO1+-Qbk*u>#YBN^NSxnliTVzd>Rx*~vY)aOaZ6<4C+F=uD!8VnsS`8F6Wn@jTn=}%&v8!mNqX}t>*3?@lSlTwq$u?TX(wix>Aw{g!w8)cFEem3$vWZ}78!BeinHsT6HL^8gO{Q9g*2-m?w#}rbS(ZxC3b2!5RkDV&YizW}u^B~X&0^C`RMN1N);4O5QrN`RCA4d8hS-)fWd>DdF<REZDoa%=D2B~yW@r&KQIaVsW{kyQt){gW(_3W4k}O*q%TgALY+FROwG^{xv5RRL'
        b'G!a2sV>Pw2Sul$wk*$hsX3Ak%u%>0E(?ZJ`l*KWtD`J}!Z5F|6Ra*kst2HI85mv~hu@ss`GD4Q3)N31QD6O$$Nv4|8Cfb@&l$s+ps;d)9S+%UfTNzNw&83>k*qcbo$u<gQsFH1AF-?mWY*y1IwxZQE#j<D_vPB{)+bpU`G_kggv2BYqTP<puiK7bJMA?*Pt+0@-f-OxDlBKp;4Oq5Y1chxhX|hu^R%rz`%521v+a{%oDWqtPM5K+WHjO4UA#8=Hp)A2zwM{C`4NTTsDm4vdmYSPn(G-hKnKqId#WJ$Rw4+ePY}J*uWK?ZTglv*3B$`_mqhz9Fwl$<=sMa*B(P?a=w9RIcnNe&O(`K5ABvewiXrz=2Ev9JHm9+(-t89gvBsB$Ww$ouONfu(rk!iGT2B_Lo5eXVrWeD48BWzU~jjAgenPp>bn<8znTNYDMsHITU(AZOKv8I(M$h2lzvdbG}s}i(KMkw24iv(#frbULfY|92#W-BSJR>><eD6>Ucv9{D(Mz&_LH8#+e#8I@B7|evK3~Xf0OBs~PRFty}TP9O&ODRnml5LAc6_Zdh+EW_SOeRLcvo<NV)h(3TgJn{-ZCQn2rpn6LHD=LmO-52oY8z@cDvHInv20PIqi8LnwouxN+8aWZv<q#FR?S$fWl&RW6`KkS)w2rPjZCdZ3fpRC!n0va!mBeVY^|eZQrM!}RV`rHD{D5|AWD#0BFYBE8ATEXX+&!qMvO$2B2XGcSwv=8kz~kh$_mETO;lpgYBq|bD6Jt7RY+w8C51LCAxT)Flu3-MR-~AtQ7wZ>h?+ucMTpxNt0ALAMWUfgN@Xb&X=2eB$WYY=OqnrcgEDDQ6*i!W4G7rMY>^DwVrrT*Hfs<@sah?P+f)Q?2C}x;t(9#OwyLoj+gRGssI7}sNsz{h(XFwyv7(KvZB%WIpvkKklF?|aTB9b&&8)JmqNt5x(OFq7OJdq4VQiZvwQR<*wKGwgWWlkugod`Z5h<1>id2zo)M(2DrpN+oQz#@@qSDnG#@k9klF?$Cu_G%*Ev;%{63o`srlwm;DT<OUs8nlFRiq%9r4e8FyOJrwgn~ONe^>'
    )
    data=bz2.decompress(base64.b85decode(encoded))
    require(len(data)==2241668 and max(data)<=1)
    return data


def joint_region(h, g, low, high, atoms, bnd, delta, cap=False, price=0, earn=0, slots=(), main=False,late=False, lines=(), line_slot=-1, refs=(),case=0,who=-1,rad=1000,third=None,tagged=False):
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
                    if third is not None and not (tagged and r==268*C//1000):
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
LATE = (3, 0, (0, 166, ([(10000, 52500), (5000, 3096547), (4750, 2240273), (-2000, 5907090)], [(1500, 546)], [226179, 226218, 226877, 226211], -1, 0), (0, 249, ([(10000, 52500), (5250, 3389572), (5000, 2082182), (-5250, 45864), (-2250, 6307775), (-2000, 1904516), (-1775, 709930)], [(1750, 1)], [189389, 189389, 189389, 188348], -1, 0), (1, 108, (0, 290, (1, 54, (0, 269, ([(10000, 52500), (5250, 4274128), (5375, 1207893), (1875, 26905), (-2475, 8052946)], [], [177061, 177061, 177061, 175821], -1, 0), (1, 27, ([(10000, 52500), (5500, 793216), (-2500, 623975), (5375, 4417304), (-2575, 8230466), (-6050, 1406717)], [], [168898, 168898, 168898, 167108], -1, 0), (4, 190, (5, 190, ([(10000, 52500), (5750, 5711456), (-2250, 7534696), (1875, 141832)], [], [117276, 117276, 117276, 107397], -1, 0), ([(10000, 52500), (5500, 2444032), (2250, 3851), (1900, 29173), (2125, 7895), (5525, 2562232), (-2600, 4501876), (-6075, 2794218)], [], [152957, 151022, 152941, 152165], -1, 0)), ([(10000, 52500), (5500, 2776170), (2250, 3752), (1900, 28784), (2125, 7720), (5525, 2234603), (-2600, 4582582), (-6075, 2767721)], [], [153078, 153078, 151176, 152297], -1, 0)))), (2, 54, (0, 269, (1, 81, ([(10000, 52500), (5250, 4229885), (5375, 1259671), (1875, 23139), (-2475, 8155070)], [], [175959, 175959, 176073, 174744], -1, 0), (4, 190, ([(10000, 52500), (5250, 4365693), (-2500, 797096), (5375, 1121024), (1875, 38723), (-2475, 6026146)], [(1125, 1150), (1250, 14153)], [177194, 178264, 177155, 175816], -1, 0), ([(10000, 52500), (5250, 5359606), (-5625, 750694), (1925, 6843), (1950, 35409), (-2475, 4566280)], [(1000, 1408), (1125, 12945), (1250, 18530)], [181818, 184004, 180427, 181923], -1, 0))), (1, 81, (4, 190, (5, 190, ([(10000, 52500), (-2250, 6771760), (1875, 12020), (1900, 124556), (5650, 5665000)], [(1000, 4637), (1125, 1120)], [128647, 128974, 128765, 121440], -1, 0), ([(10000, 52500), (2250, 8115), (-2625, 3423346), (1900, 36192), (2025, 2204), (2100, 40), (2125, 5167), (5525, 4963231), (-6075, 3032473)], [(2000, 1874)], [152279, 149945, 152057, 151607], -1, 0)), (2, 27, (4, 211, ([(10000, 52500), (5500, 2079067), (5375, 3458235), (2025, 36979), (2050, 76786), (-2475, 5306695)], [(750, 14465)], [156999, 157603, 154756, 156827], -1, 0), ([(10000, 52500), (2250, 625), (2125, 47989), (5550, 3071434), (5575, 1864822), (-2600, 3404180), (-6075, 3286148)], [(750, 9924)], [147206, 147618, 144613, 146594], -1, 0)), (0, 279, ([(10000, 52500), (5500, 5161270), (2000, 4784), (1975, 23397), (-2575, 2653046), (-5850, 2349978), (-2550, 2967990)], [], [152611, 152575, 151850, 150736], -1, 0), ([(10000, 52500), (2000, 5152), (-2625, 5135985), (1975, 21535), (5575, 5014384), (-6075, 2938845)], [], [145057, 145022, 144340, 142453], -1, 0)))), (4, 190, (5, 190, ([(10000, 52500), (-2250, 3695445), (1900, 136640), (5550, 5618141)], [(1250, 37481), (1375, 22783)], [144304, 148719, 144177, 136449], -1, 0), ([(10000, 52500), (2250, 11491), (-2625, 2013606), (1875, 36626), (1975, 4603), (2025, 1832), (2100, 3750), (2125, 1718), (5550, 4060741), (5575, 812939), (-6075, 3539163)], [(1750, 14773)], [150760, 149448, 150403, 149767], -1, 0)), (5, 190, (2, 27, (2, 13, (0, 279, (1, 94, ([(10000, 52500), (5500, 4507701), (5375, 728092), (2050, 2969), (-5850, 1899908), (-2550, 7601394)], [(1000, 5290), (1125, 1966)], [154290, 154701, 155315, 150915], -1, 0), (4, 211, ([(10000, 52500), (5500, 1255600), (5375, 4284592), (2100, 61772), (-2525, 6994142)], [(1125, 611), (1250, 27520)], [160253, 162249, 160058, 157277], -1, 0), ([(10000, 52500), (5500, 4975099), (2125, 14166), (-5850, 3400492), (-2550, 3858825)], [(1125, 8989), (1250, 13302)], [156462, 157981, 155321, 154411], -1, 0))), (1, 94, ([(10000, 52500), (2100, 1369), (2125, 1103), (5525, 4258164), (5550, 1011947), (-6050, 1603242), (-2680, 8001679)], [(1000, 6086), (1125, 241)], [147137, 147485, 148160, 143165], 0, 0), (4, 211, ([(10000, 52500), (5500, 4559985), (2100, 26086), (2125, 64696), (5525, 1023055), (-2550, 6532769)], [(1125, 3804), (1250, 27296)], [147028, 149215, 146538, 142709], -1, 0), (0, 284, ([(10000, 52500), (2125, 28489), (5575, 5006138), (-2600, 4087329), (-5950, 3206515)], [(1125, 3404), (1250, 20014)], [147068, 148708, 146169, 143741], -1, 0), ([(10000, 52500), (5625, 4924782), (2125, 26871), (-2650, 3935755), (-6075, 3501582)], [(1125, 3218), (1250, 18963)], [141566, 143120, 140717, 137727], -1, 0))))), (0, 279, (1, 94, ([(10000, 52500), (5500, 5212365), (2000, 8480), (1975, 26287), (-5850, 2089824), (-2680, 4829014)], [(1000, 11243), (1125, 5910)], [151723, 152733, 150768, 149443], 8, 0), (4, 211, ([(10000, 52500), (5500, 1676515), (5375, 3871015), (2050, 52589), (2100, 9622), (-2680, 6053045)], [(1125, 12359), (1250, 20477)], [157976, 160198, 156950, 155458], 2, 0), ([(10000, 52500), (5500, 4965844), (2125, 78189), (-5850, 3452188)], [(1125, 38436), (1250, 7485)], [156272, 159163, 151751, 156072], -1, 0))), (1, 94, (4, 211, ([(10000, 52500), (2050, 32486), (2100, 71211), (5575, 5614935), (-2680, 6092201)], [(1000, 12616), (1125, 13246)], [136563, 138108, 135451, 132309], 8, 0), ([(10000, 52500), (2250, 3722), (2125, 42933), (5575, 1127730), (5600, 3832886), (-6075, 3254680), (-2680, 3315609)], [(1000, 18753)], [143405, 144470, 141341, 141367], 8, 0)), (4, 211, ([(10000, 52500), (2100, 87611), (5525, 5593131), (-2680, 6180953)], [(1125, 11736), (1250, 20511)], [143607, 145795, 142711, 139398], 2, 0), ([(10000, 52500), (5625, 3344144), (2125, 36683), (5600, 1571275), (-6075, 3540309), (-2680, 3129535)], [(1125, 6981), (1250, 19778)], [142344, 144196, 140760, 139017], 2, 0))))), (0, 279, ([(10000, 52500), (5500, 5212694), (2000, 36578), (1975, 943), (-5850, 2101969), (-2680, 4491388)], [(1000, 1679), (1125, 21580)], [151903, 153380, 150867, 149334], 3, 0), (1, 94, ([(10000, 52500), (2025, 9444), (2050, 10209), (5550, 2759109), (5575, 2430990), (-6075, 2070790), (-2680, 6569843)], [], [143690, 143690, 143589, 140172], 9, 0), (4, 211, ([(10000, 52500), (2050, 128587), (2100, 70450), (5550, 5605568)], [(750, 4362), (1125, 46296), (1250, 34190)], [142686, 147997, 138345, 138393], -1, 0), ([(10000, 52500), (2250, 5425), (2125, 57922), (5650, 4788553), (-6075, 4232538), (-2680, 739847)], [(1000, 7584), (1125, 29878)], [140603, 142834, 137372, 138219], 3, 0))))), ([(10000, 52500), (5250, 3671471), (2250, 80614), (5375, 1809478), (1875, 110103), (-6050, 4250)], [], [169813, 160259, 164272, 179122], -1, 0))))), (0, 269, (1, 81, ([(10000, 52500), (5250, 4382582), (5375, 1105218), (1875, 29482), (-2475, 7630261)], [], [176834, 176582, 176582, 175449], -1, 0), (4, 190, (5, 190, ([(10000, 52500), (5250, 2247336), (-2250, 5061482), (5375, 3273927), (1875, 83144)], [(1750, 14141)], [171558, 171890, 170363, 168236], -1, 0), ([(10000, 52500), (5250, 4939775), (5375, 344797), (-5625, 1271189), (1900, 53441), (2025, 44662), (2050, 1496)], [(2000, 6218)], [183250, 177398, 179512, 183411], -1, 0)), ([(10000, 52500), (5250, 4849915), (5375, 417248), (-5625, 1400504), (1950, 46082), (1975, 47036)], [(1625, 19336), (1750, 12187)], [181719, 182778, 176671, 183097], -1, 0))), (1, 81, (4, 190, (5, 190, ([(10000, 52500), (-2250, 6046485), (1875, 88327), (1900, 56160), (5650, 5665000)], [], [129169, 128652, 128652, 121633], -1, 0), ([(10000, 52500), (2000, 5237), (1975, 48294), (5575, 2268801), (5600, 2604065), (-2600, 2380753), (-6075, 3676410)], [], [145486, 142856, 144855, 143969], -1, 0)), ([(10000, 52500), (2000, 5981), (1975, 51710), (5600, 4841731), (-2600, 1863465), (-6075, 3857487)], [(3000, 1341)], [144602, 144026, 141727, 143167], -1, 0)), (4, 190, (5, 190, ([(10000, 52500), (-2250, 1027953), (1875, 176223), (5600, 5647469)], [(1750, 35653)], [138346, 139497, 135647, 129158], -1, 0), ([(10000, 52500), (5625, 4529169), (1900, 43147), (2125, 31409), (5650, 248218), (-6075, 4237193)], [], [144986, 140631, 142339, 141623], -1, 0)), (5, 190, (2, 81, ([(10000, 52500), (2025, 12342), (2050, 15654), (5525, 1751627), (5550, 3426156), (-6075, 2116510), (-2680, 5471685)], [(1250, 2453), (1375, 10756)], [146669, 147510, 146019, 142976], 4, 0), ([(10000, 52500), (5625, 1870510), (2025, 62595), (2050, 21217), (5600, 2985341), (-6075, 3828500)], [], [146494, 142984, 141064, 142171], -1, 0)), ([(10000, 52500), (5500, 650708), (5375, 4891031), (2125, 195441)], [], [158523, 150298, 150298, 162411], -1, 0))))))), (1, 54, (0, 311, ([(10000, 52500), (-6375, 3536435), (1875, 19976), (5675, 2928388), (-2700, 2471056), (-2680, 2595976), (5700, 1885477)], [], [134268, 134268, 134268, 129182], -1, 0), ([(10000, 52500), (6000, 4352519), (-6500, 2141031), (-2875, 3479022), (-6625, 3271216), (1875, 16825)], [], [106456, 106456, 106456, 98030], -1, 0)), (2, 54, (0, 311, (1, 81, (4, 190, (5, 190, ([(10000, 52500), (6250, 5884880), (-2250, 3498520), (1900, 292627)], [(1000, 18965)], [63173, 64226, 63178, 44764], -1, 0), ([(10000, 52500), (-6500, 2368980), (-6375, 1711709), (1900, 25232), (2125, 20015), (5675, 4642873), (-2700, 2999141)], [(2000, 1436)], [135708, 133813, 135523, 132937], -1, 0)), ([(10000, 52500), (2000, 17217), (-6375, 3891070), (2025, 3450), (-2680, 4684371), (5700, 1233533), (5725, 3517516)], [], [129947, 129947, 129544, 125410], -1, 0)), (4, 190, (5, 190, ([(10000, 52500), (6125, 5836635), (1900, 253310), (1925, 22350)], [(1250, 33824), (1375, 75881)], [83198, 91569, 84215, 60926], -1, 0), ([(10000, 52500), (2250, 13629), (-6500, 3821405), (-6375, 324686), (1875, 6688), (1900, 21981), (1975, 1355), (2025, 1878), (2100, 2026), (5675, 4610054), (-2700, 2536356)], [(1750, 11572)], [135563, 134678, 135357, 132467], -1, 0)), (5, 190, (2, 27, (2, 13, (0, 300, (1, 94, ([(10000, 52500), (2250, 1720), (2125, 1038), (5675, 4992844), (-6150, 1434864), (-6175, 1665383), (-2680, 6587107)], [(1000, 5493)], [134103, 134403, 135069, 128770], 0, 0), (4, 211, ([(10000, 52500), (5875, 5730432), (2125, 175899), (-2575, 6121201)], [(1250, 36703), (1375, 668)], [102383, 105053, 102726, 91438], -1, 0), ([(10000, 52500), (2250, 4612), (2125, 24125), (-2675, 3663408), (-6175, 200182), (-6200, 3726959), (5700, 4815222)], [(1125, 2983), (1250, 17924)], [133830, 135295, 133051, 129194], -1, 0))), ([(10000, 52500), (2250, 2872), (-2750, 5087099), (5875, 4653623), (-6375, 4548128)], [(1125, 1682), (1250, 4493)], [116027, 116440, 116897, 108677], -1, 0)), (0, 300, (1, 94, ([(10000, 52500), (2250, 606), (2125, 2754), (5675, 5006368), (-6150, 294619), (-6175, 2737541), (-2680, 6748093)], [], [133335, 133335, 134101, 128161], 8, 0), (4, 211, ([(10000, 52500), (5875, 5730432), (2125, 215188), (-2680, 3381105)], [(1125, 1108), (1250, 57356)], [102455, 106541, 100406, 92389], 2, 0), ([(10000, 52500), (2250, 5238), (2125, 29752), (5675, 943322), (-6200, 244842), (-6225, 3732041), (-2680, 3133990), (5700, 3850112)], [(1125, 3428), (1250, 21216)], [134260, 135969, 133033, 129871], 2, 0))), ([(10000, 52500), (5875, 4567357), (-6375, 4928219), (2125, 14657), (-2680, 3849389)], [(1250, 12126), (1375, 2435)], [117526, 118568, 117756, 110487], 2, 0))), (0, 300, (1, 94, ([(10000, 52500), (2050, 18110), (5675, 4946243), (-6200, 3242419), (-6225, 31057), (-2680, 5489858)], [], [133938, 133938, 133864, 129299], 9, 0), (4, 211, ([(10000, 52500), (5875, 5732241), (2100, 248033), (2125, 23648)], [(750, 4264), (1125, 29812), (1250, 55328)], [103849, 109610, 99958, 93729], -1, 0), ([(10000, 52500), (2250, 5928), (-6250, 2081149), (2125, 37417), (-6225, 2103476), (-2680, 2344929), (5700, 4743953)], [(1000, 406), (1125, 20696), (1250, 6729)], [134163, 135963, 132361, 130185], 3, 0))), ([(10000, 52500), (5875, 4547370), (-6375, 5014446), (2100, 23147), (2125, 2939), (-2680, 3094693)], [(1125, 1605), (1250, 11211)], [117768, 118670, 117395, 111121], 3, 0))), ([(10000, 52500), (2500, 26258), (2250, 35477), (-6500, 3474826), (5625, 595966), (1875, 74760), (5650, 4162320)], [], [134592, 129242, 131658, 136131], -1, 0)))), ([(10000, 52500), (-6500, 3305104), (6125, 4293431), (-2875, 3221700), (-6625, 2606064), (2125, 12869)], [(1250, 2564), (1375, 343)], [95186, 95400, 95243, 85628], -1, 0)), (0, 311, (1, 81, (4, 190, (5, 190, ([(10000, 52500), (6250, 5884877), (-2250, 3459730), (1875, 12297), (1900, 281152)], [], [64052, 63107, 63107, 44799], -1, 0), ([(10000, 52500), (2000, 3849), (-6375, 4038926), (2025, 28527), (-2680, 3871488), (5725, 4719294)], [], [129529, 128487, 129341, 125388], -1, 0)), ([(10000, 52500), (2000, 3969), (-6375, 4038926), (2025, 28372), (-2680, 3873229), (5725, 4719294)], [], [129529, 129341, 128489, 125388], -1, 0)), (4, 190, (5, 190, ([(10000, 52500), (6000, 5790197), (1925, 192737), (1950, 84737)], [(1750, 36342)], [93714, 94711, 90786, 76596], -1, 0), ([(10000, 52500), (5750, 1762208), (2250, 2717), (-6500, 5050154), (1900, 37676), (2125, 24171), (5725, 2653190)], [], [132005, 128276, 129726, 127365], -1, 0)), (5, 190, (2, 81, ([(10000, 52500), (-6500, 1195689), (-6375, 2534194), (2100, 20187), (-2680, 4824124), (5725, 4779832)], [(1375, 3809)], [128661, 128841, 128432, 123057], 4, 0), ([(10000, 52500), (5750, 376269), (-6500, 4791190), (2025, 42300), (2050, 28747), (5725, 4101402)], [], [133107, 130114, 128544, 127497], -1, 0)), ([(10000, 52500), (2250, 225264), (-6500, 1286227), (5625, 5294904)], [], [131058, 123693, 123693, 133592], -1, 0)))), ([(10000, 52500), (-6500, 3319880), (6125, 4295070), (-2875, 3156141), (-6625, 2585889), (2100, 2502), (2125, 12468)], [], [95276, 95124, 95124, 85634], -1, 0))))), (0, 290, (1, 162, (2, 68, (0, 269, ([(10000, 52500), (5250, 5371078), (-5625, 697226), (1900, 27453), (1925, 4675), (-2450, 4624905)], [(1375, 19333), (1500, 32153)], [183668, 187868, 182797, 181381], -1, 0), (1, 135, (4, 190, (5, 190, ([(10000, 52500), (5500, 5591290), (1900, 161510)], [(1250, 18706), (1375, 77716)], [152947, 160417, 150619, 145104], -1, 0), ([(10000, 52500), (2250, 19898), (1875, 54167), (5575, 2961412), (5600, 1830611), (-6075, 4010501)], [(1750, 35769)], [150460, 151415, 149155, 148025], -1, 0)), (2, 34, (0, 279, (1, 121, (4, 211, (5, 155, (2, 17, ([(10000, 52500), (5500, 3088559), (5375, 2299954), (2100, 61060), (-5850, 967055), (-2450, 5630088)], [(1250, 1488), (1375, 36496)], [158037, 160999, 157609, 154010], -1, 0), ([(10000, 52500), (5500, 1255600), (5375, 4284592), (2050, 107290), (2100, 54244)], [(1125, 916), (1250, 67041), (1375, 24623)], [162802, 169309, 158137, 159902], -1, 0)), ([(10000, 52500), (5500, 5189113), (2050, 12833), (2100, 31797), (-5850, 2208760), (-2450, 4800222)], [(1500, 28329)], [154007, 156094, 153581, 150443], -1, 0)), ([(10000, 52500), (5500, 4867824), (2125, 12751), (-5850, 3999740), (-2450, 2814393)], [(1250, 13252), (1375, 14855)], [158687, 160733, 157152, 156698], -1, 0)), ([(10000, 52500), (5375, 5326446), (2050, 27439), (2100, 658), (-2575, 5370998), (-5850, 1145775)], [(1375, 21779), (1500, 24917)], [167949, 171755, 167156, 164266], -1, 0)), (1, 121, (4, 211, (5, 155, ([(10000, 52500), (5500, 5579955), (2125, 102098), (-2450, 5948444)], [(1250, 3102), (1375, 46032)], [149501, 153307, 148976, 143848], -1, 0), (2, 17, (0, 284, ([(10000, 52500), (2050, 5867), (2100, 33986), (5550, 1542500), (5575, 3513641), (-5950, 2922104), (-2450, 4420135)], [(1500, 25089)], [148123, 150039, 147880, 143969], -1, 0), ([(10000, 52500), (5625, 1268834), (2050, 2749), (2100, 37398), (5600, 3688858), (-6075, 3286879), (-2450, 4098151)], [(1500, 24768)], [144493, 146386, 144261, 139990], -1, 0)), ([(10000, 52500), (2050, 63767), (2100, 89805), (5525, 5331045), (-6050, 1294154)], [(1500, 64654)], [149243, 153553, 145093, 146388], -1, 0))), (5, 155, (2, 17, (0, 284, ([(10000, 52500), (2125, 26255), (5575, 4927384), (-5950, 3632942), (-2450, 3640223)], [(1250, 11766), (1375, 15960)], [148925, 151005, 148127, 145242], -1, 0), (1, 114, (2, 9, ([(10000, 52500), (2125, 23212), (5650, 1216622), (5675, 3556432), (-6075, 4347463), (-2450, 3260753)], [(1250, 7167), (1375, 16244)], [139808, 141589, 139166, 135353], -1, 0), ([(10000, 52500), (2125, 33289), (5675, 4753490), (-2650, 149889), (-6075, 4458111), (-2450, 2207313)], [(1250, 16803), (1375, 11515)], [139296, 141395, 137893, 135227], -1, 0)), ([(10000, 52500), (2125, 23375), (5650, 3839944), (5675, 975297), (-6075, 4108880), (-2525, 3376723)], [(1250, 6235), (1375, 20253)], [140756, 142780, 140054, 136128], -1, 0))), ([(10000, 52500), (2250, 3171), (2125, 58749), (5650, 155440), (5675, 4563952), (-6075, 4627154)], [(1125, 3970), (1250, 41685)], [139870, 142977, 136472, 136753], -1, 0)), (2, 17, (0, 284, ([(10000, 52500), (2125, 22805), (5575, 4933707), (-5950, 3599306), (-2450, 3953127)], [(1500, 24581)], [148852, 150793, 148314, 145027], -1, 0), (1, 114, ([(10000, 52500), (2125, 34413), (5650, 4814833), (-2650, 546996), (-6075, 4094491), (-2450, 3246579)], [(1500, 367)], [138613, 137641, 137800, 136844], -1, 0), ([(10000, 52500), (2125, 20822), (5650, 4502605), (5675, 323292), (-6075, 4048613), (-2525, 3643468)], [(1500, 23988)], [140978, 142897, 140474, 136264], -1, 0))), ([(10000, 52500), (2250, 10698), (2125, 60972), (5650, 4785831), (-6075, 4257184)], [(1500, 44632)], [141233, 144342, 137535, 138391], -1, 0)))), (4, 211, (5, 155, ([(10000, 52500), (5500, 4559985), (2125, 117865), (5525, 1023055)], [(1500, 233153)], [163071, 183684, 158710, 145328], -1, 0), (2, 17, ([(10000, 52500), (2050, 7600), (2100, 23957), (5575, 5040557), (-2575, 204491), (-2600, 4267474), (-6075, 2817719)], [(1500, 31356)], [147029, 149614, 146664, 142013], -1, 0), ([(10000, 52500), (2050, 44007), (2100, 72877), (5550, 5152310), (-6075, 2209533)], [(1500, 77154)], [150546, 156517, 146847, 145695], -1, 0))), (5, 155, ([(10000, 52500), (2250, 10380), (5625, 4889856), (2125, 17136), (-2600, 2438243), (-6075, 3684967)], [(1500, 70741)], [146234, 152464, 144655, 138707], -1, 0), ([(10000, 52500), (5625, 4084381), (2125, 21727), (5650, 820026), (-2600, 3854096), (-6075, 3631379)], [(1500, 28838)], [141989, 144287, 141286, 137105], -1, 0))))), (4, 211, ([(10000, 52500), (5500, 5048898), (2050, 89342), (2100, 40512), (5525, 218132), (-6075, 1559567)], [(1125, 14671), (1250, 56875), (1375, 11490)], [154063, 159620, 150287, 150137], -1, 0), ([(10000, 52500), (2250, 9516), (5625, 4812315), (2125, 60603), (-6075, 4085305)], [(1000, 11600), (1250, 44074), (1375, 72)], [143906, 147542, 140202, 140787], -1, 0)))), ([(10000, 52500), (1875, 1266), (2125, 19173), (5525, 4924930), (5550, 226794), (-2725, 4792194), (-6075, 2184495)], [(1625, 15515), (1750, 30938)], [151664, 156095, 150599, 145808], -1, 0))), (0, 269, ([(10000, 52500), (5250, 5331921), (-5625, 995681), (1900, 14681), (1925, 56831)], [(1750, 45709), (2000, 26469)], [188453, 192580, 183503, 182962], -1, 0), (1, 135, (4, 190, ([(10000, 52500), (5625, 1003714), (1925, 23911), (1950, 45827), (5600, 3922466), (-6075, 3494212)], [(2250, 43691)], [149402, 151668, 145577, 141107], -1, 0), ([(10000, 52500), (5625, 4861718), (2050, 64866), (2100, 9673), (-6075, 3854785)], [(1250, 26052), (2250, 2190), (2500, 3004)], [145130, 145359, 140569, 139666], -1, 0)), ([(10000, 52500), (2250, 88927), (5375, 5495028), (-6050, 251911)], [(1625, 70281), (1750, 33159), (2000, 75689)], [176643, 192092, 167484, 163743], -1, 0)))), ([(10000, 52500), (2500, 15105), (2250, 39571), (5375, 5255301), (-6050, 1358633)], [(2000, 187407)], [181035, 202848, 171006, 168301], -1, 0)), (1, 162, (2, 68, (0, 311, (1, 135, (4, 190, (5, 190, ([(10000, 52500), (6000, 1069243), (6125, 4759008), (1925, 271946)], [(1375, 104132), (1500, 9413)], [85551, 94566, 85734, 63788], -1, 0), ([(10000, 52500), (2250, 16570), (-6500, 4963086), (1875, 45787), (5700, 2970013), (5725, 1444636)], [(1750, 17615), (2000, 12276)], [135790, 136646, 134713, 131810], -1, 0)), (2, 34, (0, 300, (1, 121, (4, 211, ([(10000, 52500), (2050, 15544), (2100, 34284), (-6150, 764064), (-6175, 2961582), (-2680, 1389698), (5700, 4868724), (-2450, 1672581)], [(1250, 24172), (1375, 8236)], [134708, 137047, 133986, 129252], -1, 0), (5, 155, (2, 17, (0, 295, (1, 114, ([(10000, 52500), (-6125, 3436235), (2125, 23096), (-2675, 3520714), (-6100, 637947), (5700, 4818484)], [(1250, 12493), (1375, 11555)], [135021, 136809, 134315, 130124], -1, 0), ([(10000, 52500), (2250, 6456), (2125, 20830), (5675, 2008879), (-6150, 4170827), (5700, 2774066), (-2525, 3387588)], [(1250, 4297), (1375, 21809)], [136692, 138700, 136040, 131608], -1, 0)), ([(10000, 52500), (5750, 4777699), (2250, 4944), (2125, 20006), (-2725, 3503896), (-6175, 1165689), (-6200, 3029952)], [(1250, 6173), (1375, 18051)], [129787, 131635, 129180, 124131], -1, 0)), ([(10000, 52500), (5750, 739014), (2250, 8164), (-6250, 4875409), (2125, 54537), (5725, 3858801)], [(1125, 3177), (1250, 40511)], [133580, 136557, 130345, 129800], -1, 0)), (2, 17, ([(10000, 52500), (2125, 19449), (-2675, 3824908), (-6200, 2488210), (-6225, 1536128), (5700, 4789703)], [(1500, 21962)], [134519, 136263, 134066, 129360], -1, 0), ([(10000, 52500), (5750, 75442), (2250, 10332), (-6250, 4804425), (2125, 54663), (5725, 4536926)], [(1500, 40582)], [133711, 136549, 130412, 129995], -1, 0)))), (4, 211, ([(10000, 52500), (-2625, 3387977), (2050, 8413), (2100, 28690), (5675, 4857532), (-6200, 169973), (-6225, 3463043)], [(1375, 36305)], [137337, 140158, 136672, 131398], -1, 0), ([(10000, 52500), (2250, 7875), (-6250, 1039444), (-2625, 3425349), (2125, 18939), (-6225, 2954427), (5700, 4790318)], [(1375, 24575), (1500, 8113)], [134635, 137232, 133838, 128810], -1, 0))), ([(10000, 52500), (-2750, 2425172), (5875, 4520812), (-6375, 5123058), (2050, 10620), (2100, 16534)], [(1250, 13357), (1375, 14127)], [118902, 120941, 118363, 111849], -1, 0)), (0, 300, (1, 121, (4, 211, ([(10000, 52500), (-6250, 1316153), (2050, 70803), (2100, 41392), (5650, 4969830), (-6225, 1731987)], [(750, 9803), (1125, 6729), (1250, 48751)], [139467, 143745, 136477, 134427], -1, 0), ([(10000, 52500), (2250, 16924), (-6250, 4647724), (2125, 50809), (5700, 800195), (5725, 3845880)], [(750, 10474), (1250, 39940)], [134073, 137365, 130748, 129935], -1, 0)), ([(10000, 52500), (-6250, 4575207), (2100, 51395), (2125, 3829), (5700, 678724), (5725, 3985085)], [(1250, 1786), (1375, 20216), (1500, 42234), (1625, 7876)], [136536, 142320, 133835, 129461], -1, 0)), ([(10000, 52500), (-2750, 1263927), (5875, 4463053), (-6375, 5373091), (2050, 24586), (2100, 14162)], [(1125, 5128), (1250, 18826), (1375, 9881)], [120000, 122409, 118834, 113262], -1, 0)))), ([(10000, 52500), (2250, 8411), (-6500, 3674512), (-2750, 3669352), (-6375, 75072), (1875, 1626), (2125, 10817), (5700, 4727541)], [(1625, 12612), (1750, 27508)], [133166, 137002, 132267, 125852], -1, 0)), ([(10000, 52500), (-6500, 2435739), (6125, 4201748), (-2875, 2072823), (-6625, 3775061), (2100, 3251), (2125, 16056)], [(1500, 15183), (1625, 5273)], [97264, 99033, 97004, 87309], -1, 0)), (0, 311, (1, 135, (4, 190, ([(10000, 52500), (5750, 504002), (-6500, 4470558), (1950, 26035), (1975, 36326), (5725, 4057650)], [(2250, 33746), (2500, 2815)], [134981, 136833, 131699, 126017], -1, 0), (4, 211, ([(10000, 52500), (-6500, 2861740), (2100, 116472), (2125, 14991), (5700, 3766442), (5725, 1186537)], [(2500, 24064)], [132166, 131498, 126496, 124391], -1, 0), ([(10000, 52500), (5750, 1936659), (2250, 31089), (-6500, 4565014), (2125, 43710), (5725, 2606357)], [(1250, 22051), (2500, 1976), (3000, 4491)], [131013, 131339, 126082, 125210], -1, 0))), ([(10000, 52500), (5750, 4638262), (2250, 54208), (-6500, 4227787)], [(1625, 1454), (2000, 74019), (2250, 25803)], [133588, 143417, 128956, 122120], -1, 0)), ([(10000, 52500), (-6500, 1962597), (6125, 4154801), (-2875, 1353282), (-6625, 4399796), (2100, 27283)], [(2000, 11216), (2250, 5964)], [98594, 99750, 97539, 88226], -1, 0))), ([(10000, 52500), (5750, 3648976), (2500, 8756), (2250, 23088), (-6875, 4912316), (5675, 575919)], [(1750, 122741)], [133409, 146235, 127708, 121149], -1, 0)))))), (0, 166, ([(10000, 52500), (5000, 3089694), (4750, 2247410), (-2000, 5723014)], [(750, 9955)], [226197, 226674, 226893, 226674], -1, 0), (0, 249, ([(10000, 52500), (5250, 3394520), (5000, 2075211), (-5250, 64038), (-2250, 5972835), (-2000, 2614316), (-1775, 280083)], [(1375, 67)], [189368, 189374, 189374, 188347], -1, 0), (1, 108, (0, 290, (1, 54, (0, 269, ([(10000, 52500), (5250, 4274128), (5375, 1207893), (1875, 26905), (-2475, 8052946)], [], [177061, 177061, 177061, 175821], -1, 0), (1, 27, ([(10000, 52500), (5500, 793216), (-2500, 623975), (5375, 4417304), (-2575, 8230466), (-6050, 1406717)], [], [168898, 168898, 168898, 167108], -1, 0), (4, 190, (5, 190, ([(10000, 52500), (5750, 5711456), (-2250, 7534696), (1875, 141832)], [], [117276, 117276, 117276, 107397], -1, 0), ([(10000, 52500), (5500, 2444032), (2250, 3851), (1900, 29173), (2125, 7895), (5525, 2562232), (-2600, 4501876), (-6075, 2794218)], [], [152957, 151022, 152941, 152165], -1, 0)), ([(10000, 52500), (5500, 2776170), (2250, 3752), (1900, 28784), (2125, 7720), (5525, 2234603), (-2600, 4582582), (-6075, 2767721)], [], [153078, 153078, 151176, 152297], -1, 0)))), (2, 54, (0, 269, (1, 81, ([(10000, 52500), (5250, 4229885), (5375, 1259671), (1875, 23139), (-2475, 8155070)], [], [175959, 175959, 176073, 174744], -1, 0), (4, 190, ([(10000, 52500), (5250, 4365693), (-2500, 797096), (5375, 1121024), (1875, 38723), (-2475, 6026146)], [(1125, 1150), (1250, 14153)], [177194, 178264, 177155, 175816], -1, 0), ([(10000, 52500), (5250, 5359606), (-5625, 750694), (1925, 6843), (1950, 35409), (-2475, 4566280)], [(1000, 1408), (1125, 12945), (1250, 18530)], [181818, 184004, 180427, 181923], -1, 0))), (1, 81, (4, 190, (5, 190, ([(10000, 52500), (-2250, 6771760), (1875, 12020), (1900, 124556), (5650, 5665000)], [(1000, 4637), (1125, 1120)], [128647, 128974, 128765, 121440], -1, 0), ([(10000, 52500), (2250, 8115), (-2625, 3423346), (1900, 36192), (2025, 2204), (2100, 40), (2125, 5167), (5525, 4963231), (-6075, 3032473)], [(2000, 1874)], [152279, 149945, 152057, 151607], -1, 0)), (2, 27, (4, 211, ([(10000, 52500), (5500, 2079067), (5375, 3458235), (2025, 36979), (2050, 76786), (-2475, 5306695)], [(750, 14465)], [156999, 157603, 154756, 156827], -1, 0), ([(10000, 52500), (2250, 625), (2125, 47989), (5550, 3071434), (5575, 1864822), (-2600, 3404180), (-6075, 3286148)], [(750, 9924)], [147206, 147618, 144613, 146594], -1, 0)), (0, 279, ([(10000, 52500), (5500, 5145690), (2000, 5629), (1975, 24612), (-2575, 2272622), (-5850, 2428517), (-2550, 3095515)], [(750, 1879)], [152991, 153093, 152180, 151258], -1, 0), ([(10000, 52500), (2000, 9355), (-2625, 5102153), (1975, 17372), (5575, 5014384), (-6075, 2938845)], [(750, 307), (3000, 1176)], [145124, 145255, 144484, 142469], -1, 0)))), (4, 190, (5, 190, ([(10000, 52500), (-2250, 3695445), (1900, 136640), (5550, 5618141)], [(1250, 37481), (1375, 22783)], [144304, 148719, 144177, 136449], -1, 0), ([(10000, 52500), (2250, 11491), (-2625, 2013606), (1875, 36626), (1975, 4603), (2025, 1832), (2100, 3750), (2125, 1718), (5550, 4060741), (5575, 812939), (-6075, 3539163)], [(1750, 14773)], [150760, 149448, 150403, 149767], -1, 0)), (5, 190, (1, 98, (2, 27, (0, 279, (2, 13, ([(10000, 52500), (5500, 4622088), (5375, 604390), (2050, 3442), (2100, 65), (-5850, 1959473), (-2550, 7455113)], [(1000, 1530), (1125, 6662)], [154137, 154634, 155154, 150717], -1, 0), (1, 89, (4, 211, ([(10000, 52500), (5500, 995215), (5375, 4540257), (2050, 101798), (-2475, 5143704)], [(1000, 26507)], [160134, 161593, 158323, 159222], -1, 0), ([(10000, 52500), (5500, 5064432), (2125, 52169), (-5850, 2885477), (-2550, 3201993)], [(750, 5503), (1000, 14453)], [153865, 154881, 151220, 153476], -1, 0)), (4, 211, ([(10000, 52500), (5500, 1255600), (5375, 4284592), (2050, 61997), (2100, 28116), (-2525, 5323250)], [(1000, 11120), (1125, 26920)], [159932, 162244, 158587, 157911], -1, 0), ([(10000, 52500), (5500, 5066788), (2125, 48746), (-5850, 2879862), (-2550, 3126213)], [(1000, 26289), (1125, 3813)], [154496, 156172, 152246, 153304], -1, 0)))), (2, 13, ([(10000, 52500), (2100, 1317), (2125, 1608), (5525, 2073967), (5550, 3183417), (-6050, 1700107), (-2680, 7839532)], [(1000, 1620), (1125, 5501)], [145939, 146367, 146944, 141828], 1, 0), (1, 89, (4, 211, ([(10000, 52500), (2050, 48209), (2100, 95594), (5600, 5623934), (-2475, 5387018)], [(1000, 25803)], [133899, 135322, 132356, 129812], -1, 0), ([(10000, 52500), (2250, 1181), (2125, 44423), (5575, 435141), (5600, 4493602), (-6075, 3413011), (-2680, 3177467)], [(1000, 17669)], [143390, 144351, 141208, 141620], 7, 0)), (4, 211, ([(10000, 52500), (2050, 9122), (2100, 111737), (5550, 5602383), (-2525, 5527381)], [(1000, 4009), (1125, 33723)], [141113, 143465, 140018, 136702], -1, 0), ([(10000, 52500), (5625, 1143785), (2125, 41612), (5600, 3760597), (-6075, 3552698), (-2680, 3000411)], [(1000, 15188), (1125, 9907)], [143440, 144894, 141581, 141013], 7, 0))))), (2, 41, (0, 279, (1, 89, (4, 211, ([(10000, 52500), (5500, 1067507), (5375, 4469233), (2025, 10419), (2050, 97072), (-2475, 4822803)], [(1000, 27348)], [159706, 161207, 157643, 159031], -1, 0), ([(10000, 52500), (5375, 5082355), (2125, 102084), (-5850, 2471323)], [(750, 5872), (1000, 36418)], [167105, 169149, 161015, 170985], -1, 0)), (4, 211, ([(10000, 52500), (5500, 1255600), (5375, 4284592), (2050, 78450), (2100, 22245), (-2525, 4691935)], [(1125, 27903), (1250, 11776)], [159815, 162330, 158051, 158143], -1, 0), ([(10000, 52500), (5500, 4963781), (2125, 82301), (-5850, 3456999)], [(1125, 47928)], [155513, 158213, 150884, 156225], -1, 0))), (1, 89, (4, 211, ([(10000, 52500), (-2500, 5086879), (2050, 60657), (2100, 86370), (5600, 5623934)], [(1000, 26471)], [133678, 135134, 131885, 129861], -1, 0), ([(10000, 52500), (2250, 2954), (2125, 48035), (5600, 4921914), (-6075, 3452082), (-2680, 2863317)], [(1000, 19172)], [143127, 144168, 140676, 141577], 10, 0)), (4, 211, ([(10000, 52500), (2050, 18792), (2100, 117191), (5575, 5614935), (-2525, 4921538)], [(1125, 24624), (1250, 15086)], [137565, 140111, 136062, 133149], -1, 0), ([(10000, 52500), (5625, 4847610), (2125, 48378), (-6075, 3878514), (-2680, 2193049)], [(1125, 26794)], [141939, 143551, 139588, 139815], 10, 0)))), (0, 279, (1, 89, ([(10000, 52500), (5500, 5180966), (1950, 3792), (1975, 34194), (-5850, 2250495), (-2680, 4489735)], [(750, 655), (1000, 14115)], [152194, 153046, 151012, 150374], 6, 0), (4, 211, ([(10000, 52500), (5500, 1255600), (5375, 4284592), (2050, 91321), (2100, 17652), (-2525, 4198014)], [(1125, 31555), (1250, 10746)], [159716, 162402, 157633, 158325], -1, 0), ([(10000, 52500), (5375, 5098249), (2125, 97644), (-5850, 2402258)], [(1000, 12293), (1125, 38762)], [167448, 170382, 161948, 170386], -1, 0))), (1, 89, (4, 211, ([(10000, 52500), (-2500, 4935149), (2050, 65440), (2100, 84175), (5600, 5623934)], [(1000, 26441)], [133627, 135116, 131725, 129915], -1, 0), ([(10000, 52500), (2250, 3244), (5625, 4847610), (2125, 58182), (-6075, 3878514), (-2680, 1772339)], [(1000, 16226)], [140979, 142133, 137778, 140031], 6, 0)), (4, 211, ([(10000, 52500), (2050, 32123), (2100, 113021), (5575, 5614935), (-2525, 4346289)], [(1125, 27653), (1250, 16222)], [137543, 140367, 135695, 133362], -1, 0), ([(10000, 52500), (5625, 4027292), (2125, 49807), (5650, 808401), (-6075, 3947141), (-2680, 2023009)], [(1125, 26927)], [141612, 143264, 139164, 139561], 6, 0)))))), (2, 27, (0, 279, (4, 211, (4, 200, ([(10000, 52500), (5500, 1255600), (2000, 86447), (5375, 4284592), (-2450, 5385878)], [(1125, 3433), (1250, 41846)], [162031, 165215, 161471, 158116], -1, 0), ([(10000, 52500), (5500, 2428525), (5375, 3014607), (2100, 64367), (-5850, 618826), (-2550, 5681073)], [(1125, 9653), (1250, 24982)], [158100, 160479, 157142, 155246], -1, 0)), ([(10000, 52500), (5500, 4927211), (2125, 13189), (-2575, 3290893), (-5850, 3667996)], [(1125, 23407), (1250, 1547)], [157069, 158663, 155538, 155402], -1, 0)), (4, 211, ([(10000, 52500), (5500, 4559985), (2100, 49156), (2125, 47411), (5525, 1023055), (-2550, 6154634)], [(1125, 13404), (1250, 21984)], [147119, 149526, 146387, 142849], -1, 0), (2, 13, (0, 284, ([(10000, 52500), (2125, 28489), (5575, 5006138), (-2600, 4087329), (-5950, 3206515)], [(1125, 3404), (1250, 20014)], [147068, 148708, 146169, 143741], -1, 0), ([(10000, 52500), (5625, 4924782), (2125, 26871), (-2650, 3935755), (-6075, 3501582)], [(1125, 3218), (1250, 18963)], [141566, 143120, 140717, 137727], -1, 0)), ([(10000, 52500), (5625, 3897815), (-2625, 3096643), (2125, 34110), (5600, 981078), (-6075, 3718400)], [(1125, 15635), (1250, 14340)], [142948, 144931, 141603, 139493], -1, 0)))), (2, 41, (0, 279, (4, 211, (4, 200, ([(10000, 52500), (5500, 1682246), (2000, 109661), (5375, 3865384), (1975, 52915)], [(1250, 89419), (1375, 5854)], [160894, 167039, 157168, 158216], -1, 0), ([(10000, 52500), (5500, 833590), (5375, 4699050), (2050, 20127), (2100, 99581), (-2525, 3232184)], [(1250, 53785), (1375, 8909)], [162073, 166240, 159236, 160468], -1, 0)), ([(10000, 52500), (5500, 4962138), (2125, 77261), (-5850, 3466203)], [(1125, 13913), (1250, 42392)], [156426, 159879, 152176, 156247], -1, 0)), (4, 211, ([(10000, 52500), (2100, 119785), (5525, 5593131), (-2525, 4941784)], [(1250, 28446), (1375, 20279)], [144896, 148370, 143631, 140288], -1, 0), (5, 125, ([(10000, 52500), (5625, 2480236), (2125, 45505), (5650, 2332980), (-2650, 1880427), (-6075, 4076566)], [(1125, 16275), (1250, 19122)], [141932, 144232, 139779, 139009], -1, 0), ([(10000, 52500), (5625, 3709494), (2125, 43265), (5650, 1121581), (-2650, 2152011), (-6075, 3973728)], [(1250, 32785), (1375, 3307)], [142384, 144673, 140420, 139392], -1, 0)))), (0, 279, (4, 211, ([(10000, 52500), (5500, 1255600), (5375, 4284592), (2050, 106261), (2100, 23114), (-2525, 2454989)], [(1250, 53312), (1375, 17905)], [161038, 165907, 158328, 158962], -1, 0), ([(10000, 52500), (5500, 4967198), (2125, 77668), (-5850, 3444624)], [(1125, 13139), (1250, 42112)], [156156, 159667, 151927, 156055], -1, 0)), (4, 211, ([(10000, 52500), (2050, 56530), (2100, 97636), (5525, 5593131), (-2525, 2590503)], [(1250, 40979), (1375, 32662)], [145390, 150517, 142903, 141165], -1, 0), ([(10000, 52500), (2125, 51232), (5650, 4788553), (-6075, 4232538), (-2680, 1328131)], [(1125, 2455), (1250, 35098)], [140588, 143083, 138058, 137929], 6, 0)))))), ([(10000, 52500), (5250, 3671471), (2250, 80614), (5375, 1809478), (1875, 110103), (-6050, 4250)], [], [169813, 160259, 164272, 179122], -1, 0))))), (0, 269, (1, 81, ([(10000, 52500), (5250, 4382582), (5375, 1105218), (1875, 29482), (-2475, 7630261)], [], [176582, 176834, 176582, 175449], -1, 0), (4, 190, (5, 190, ([(10000, 52500), (5250, 2247336), (-2250, 5187373), (5375, 3273927), (1875, 78542)], [(1250, 32201)], [171351, 173859, 171141, 168237], -1, 0), ([(10000, 52500), (5250, 3403217), (2250, 6568), (5375, 1753829), (-5625, 1990721), (1875, 91312)], [(2000, 6625)], [180937, 178944, 180495, 184104], -1, 0)), ([(10000, 52500), (5250, 4666133), (5375, 584528), (-5625, 1498945), (1950, 44520), (1975, 47192)], [(1000, 17267), (1250, 21395)], [180530, 184195, 176810, 183046], -1, 0))), (1, 81, (4, 190, (5, 190, ([(10000, 52500), (-2250, 5993540), (1875, 95202), (1900, 49788), (5650, 5665000)], [(750, 6640)], [128661, 129208, 128670, 121648], -1, 0), ([(10000, 52500), (2250, 18552), (1875, 72796), (5550, 4839302), (-6050, 3733793)], [], [151754, 149426, 151755, 152384], -1, 0)), ([(10000, 52500), (2000, 5718), (1975, 47623), (5575, 2268801), (5600, 2604065), (-2600, 2380753), (-6075, 3676410)], [], [144892, 145546, 142911, 143969], -1, 0)), (4, 190, (5, 190, ([(10000, 52500), (-2250, 1126076), (1875, 170504), (5600, 5645290)], [(1250, 56650), (1375, 15391)], [137853, 143586, 137219, 129464], -1, 0), ([(10000, 52500), (2250, 20393), (1875, 71039), (5525, 4832991), (-6050, 3659009)], [(2000, 1765)], [156307, 154562, 155934, 156831], -1, 0)), (5, 190, (2, 81, (0, 279, ([(10000, 52500), (5500, 5276402), (2000, 22634), (2025, 6125), (-5850, 1759859), (-2680, 5548570)], [(1125, 483), (1250, 16496)], [150643, 151925, 150025, 147562], 5, 0), (4, 211, ([(10000, 52500), (2100, 94002), (5550, 5608560), (-2680, 6131308)], [(1125, 9070), (1250, 18732)], [139542, 141528, 138527, 135320], 5, 0), ([(10000, 52500), (2250, 5316), (5625, 12385), (2125, 34373), (5600, 4987977), (-6075, 3089756), (-2680, 3732063)], [(1125, 372), (1250, 23130)], [142643, 144359, 141195, 139428], 5, 0))), ([(10000, 52500), (5625, 1870510), (2025, 62595), (2050, 21217), (5600, 2985341), (-6075, 3828500)], [], [142984, 146494, 141064, 142171], -1, 0)), ([(10000, 52500), (5250, 3158993), (2250, 56987), (5375, 2220965), (1875, 94462), (-6050, 553205)], [(1750, 3294)], [172218, 169334, 168748, 178214], -1, 0))))))), (1, 54, (0, 311, ([(10000, 52500), (-6375, 3536435), (1875, 19976), (5675, 2928388), (-2700, 2471056), (-2680, 2595976), (5700, 1885477)], [], [134268, 134268, 134268, 129182], -1, 0), ([(10000, 52500), (6000, 4352519), (-6500, 2141031), (-2875, 3479022), (-6625, 3271216), (1875, 16825)], [], [106456, 106456, 106456, 98030], -1, 0)), (2, 54, (0, 311, (1, 81, (4, 190, (5, 190, ([(10000, 52500), (6250, 5884880), (-2250, 3498520), (1900, 292627)], [(1000, 18965)], [63173, 64226, 63178, 44764], -1, 0), ([(10000, 52500), (-6500, 2368980), (-6375, 1711709), (1900, 25232), (2125, 20015), (5675, 4642873), (-2700, 2999141)], [(2000, 1436)], [135708, 133813, 135523, 132937], -1, 0)), ([(10000, 52500), (2000, 17217), (-6375, 3891070), (2025, 3450), (-2680, 4684371), (5700, 1233533), (5725, 3517516)], [], [129947, 129947, 129544, 125410], -1, 0)), (4, 190, (5, 190, ([(10000, 52500), (6125, 5836635), (1900, 253310), (1925, 22350)], [(1250, 33824), (1375, 75881)], [83198, 91569, 84215, 60926], -1, 0), ([(10000, 52500), (2250, 13629), (-6500, 3821405), (-6375, 324686), (1875, 6688), (1900, 21981), (1975, 1355), (2025, 1878), (2100, 2026), (5675, 4610054), (-2700, 2536356)], [(1750, 11572)], [135563, 134678, 135357, 132467], -1, 0)), (5, 190, (1, 98, (2, 27, (0, 300, (2, 13, ([(10000, 52500), (2250, 1291), (2125, 1900), (5675, 4983235), (-6150, 930766), (-6175, 2208693), (-2680, 6471477)], [(1000, 2843), (1125, 3368)], [134235, 134598, 135191, 128911], 1, 0), (1, 89, ([(10000, 52500), (2000, 172), (2025, 17958), (-6150, 1870071), (-6175, 1693727), (-2680, 5186290), (5700, 4907039)], [], [132151, 132151, 132027, 127554], 7, 0), (4, 211, ([(10000, 52500), (-2500, 4937283), (5875, 5723811), (2125, 210290)], [(1000, 19860), (1125, 20264)], [102337, 104708, 101229, 92985], -1, 0), ([(10000, 52500), (2250, 4038), (2125, 36477), (-6200, 335330), (-6225, 3806103), (-2680, 2762253), (5700, 4758463)], [(1000, 7554), (1125, 14391)], [133669, 134978, 132025, 130118], 7, 0)))), ([(10000, 52500), (2250, 868), (-2750, 5163052), (5875, 4657228), (-6375, 4532519), (2125, 2862)], [(1000, 1778), (1125, 337)], [115704, 115828, 116349, 108558], -1, 0)), (2, 41, (0, 300, (1, 89, (4, 211, ([(10000, 52500), (6000, 5783478), (-2500, 3987283), (2100, 251351)], [(1000, 34395)], [85588, 87443, 83521, 75632], -1, 0), ([(10000, 52500), (2250, 6705), (-6250, 2535812), (2125, 40345), (5675, 2985891), (-6225, 1455691), (-2680, 2788794), (5700, 1790064)], [(1000, 16513)], [134336, 135240, 132249, 131582], 10, 0)), (4, 211, ([(10000, 52500), (-2500, 3405149), (5875, 5723811), (2100, 101311), (2125, 130944)], [(1125, 37109), (1250, 16796)], [102634, 105997, 100676, 93540], -1, 0), ([(10000, 52500), (2250, 4230), (-6250, 1135967), (2125, 39759), (-6225, 3073703), (-2680, 2467710), (5700, 4739640)], [(1125, 22165)], [133709, 135066, 131833, 130401], 10, 0))), ([(10000, 52500), (-2750, 3816142), (5875, 4600133), (-6375, 4779680), (2050, 10075), (2100, 10567)], [(1125, 4487)], [116549, 116838, 116363, 110033], -1, 0)), (0, 300, (1, 89, ([(10000, 52500), (2000, 2721), (2025, 19750), (-6150, 693303), (-6175, 2956603), (-2680, 4783647), (5700, 4885703)], [(3000, 1605)], [132328, 132495, 132024, 127969], 6, 0), (4, 211, ([(10000, 52500), (-2500, 1275997), (5875, 5723811), (2100, 265040)], [(1125, 46262), (1250, 24255)], [102585, 106973, 99356, 94319], -1, 0), ([(10000, 52500), (2250, 4304), (-6250, 1694736), (2125, 40883), (-6225, 2539685), (-2680, 2361004), (5700, 4732740)], [(1125, 22276)], [133738, 135122, 131784, 130507], 6, 0))), ([(10000, 52500), (5875, 4562278), (-6375, 4943554), (2050, 8299), (2100, 10190), (-2680, 3829355)], [(3000, 1901)], [117176, 117390, 117117, 110721], 6, 0)))), (2, 27, (0, 300, (4, 211, ([(10000, 52500), (5875, 5730432), (2125, 180534), (-2575, 5802936)], [(1125, 2244), (1250, 39626)], [102538, 105495, 102648, 91561], -1, 0), (2, 9, ([(10000, 52500), (2125, 7716), (-2675, 5493593), (-6150, 1522725), (-6175, 2066489), (5700, 4900741)], [(1125, 1149), (1250, 9030)], [132869, 133580, 133450, 127509], -1, 0), ([(10000, 52500), (2250, 4663), (2125, 28752), (-2675, 3100970), (-6200, 1785883), (-6225, 2278038), (5700, 4779213)], [(1125, 10368), (1250, 16467)], [134257, 136069, 133140, 129776], -1, 0))), ([(10000, 52500), (-2750, 2452984), (5875, 4522195), (-6375, 5117070), (2050, 23598), (2100, 5709)], [(1125, 7924), (1250, 14473)], [118402, 119928, 117847, 111818], -1, 0)), (2, 41, (0, 300, (4, 211, ([(10000, 52500), (5875, 5727835), (2125, 230840), (-2575, 2718211)], [(1250, 39333), (1375, 36890)], [103301, 108557, 101231, 93134], -1, 0), (5, 125, ([(10000, 52500), (2250, 4949), (-6250, 3938521), (2125, 40724), (-6225, 395128), (-2680, 1925921), (5700, 4705070)], [(1125, 11863), (1250, 21136)], [134691, 136860, 132749, 130906], -1, 0), ([(10000, 52500), (2250, 5540), (-6250, 1446722), (2125, 36270), (-2675, 2354664), (-6225, 2776713), (5700, 4735803)], [(1250, 26103), (1375, 5738)], [134489, 136570, 132856, 130477], -1, 0))), ([(10000, 52500), (-2750, 2671946), (5875, 4533086), (-6375, 5069924), (2050, 18586), (2100, 9369)], [(1250, 16771), (1375, 831)], [118078, 119320, 117538, 111549], -1, 0)), (0, 300, (4, 211, ([(10000, 52500), (5875, 5727835), (2100, 193288), (2125, 78158)], [(1250, 47862), (1375, 58609)], [104214, 111595, 100850, 94227], -1, 0), ([(10000, 52500), (2250, 5694), (-6250, 3941287), (2125, 41292), (-6225, 392645), (-2680, 1862643), (5700, 4705001)], [(1250, 29225), (1375, 3482)], [134650, 136891, 132667, 130937], 6, 0)), ([(10000, 52500), (5875, 4536131), (-6375, 5062934), (2100, 29580), (-2680, 2768187)], [(1250, 14807), (1375, 1741)], [117988, 119171, 117480, 111415], 6, 0))))), ([(10000, 52500), (2500, 26258), (2250, 35477), (-6500, 3474826), (5625, 595966), (1875, 74760), (5650, 4162320)], [], [134592, 129242, 131658, 136131], -1, 0)))), ([(10000, 52500), (-6500, 3305104), (6125, 4293431), (-2875, 3221700), (-6625, 2606064), (2125, 12869)], [(1250, 2564), (1375, 343)], [95186, 95400, 95243, 85628], -1, 0)), (0, 311, (1, 81, (4, 190, (5, 190, ([(10000, 52500), (6250, 5884877), (-2250, 3463603), (1875, 5559), (1900, 287465)], [(750, 12098)], [63189, 64181, 63201, 44800], -1, 0), ([(10000, 52500), (5750, 1377820), (2250, 15732), (-6500, 4901745), (1875, 58721), (5675, 3043723)], [], [135202, 133387, 135207, 133458], -1, 0)), ([(10000, 52500), (2000, 3969), (-6375, 4038926), (2025, 28372), (-2680, 3873229), (5725, 4719294)], [(750, 2312)], [129341, 129529, 128489, 125388], -1, 0)), (4, 190, (5, 190, ([(10000, 52500), (6000, 2394692), (6125, 3422757), (1925, 278119)], [(1250, 38849), (1375, 44506)], [86352, 93344, 86245, 67420], -1, 0), ([(10000, 52500), (2250, 20484), (-6500, 4776558), (1875, 57708), (5675, 4433935)], [(2000, 453)], [138861, 137381, 138547, 137130], -1, 0)), (5, 190, (2, 81, (0, 300, ([(10000, 52500), (2050, 16450), (2100, 10945), (-6200, 2195440), (-6225, 1437960), (-2680, 4212261), (5700, 4879488)], [(1250, 13657)], [132277, 133306, 131839, 127257], 5, 0), ([(10000, 52500), (5875, 4560116), (-6375, 4967373), (2100, 20166), (2125, 4673), (-2680, 3228692)], [(1125, 750), (1250, 6628), (1375, 4047)], [117419, 118300, 117086, 110700], 5, 0)), ([(10000, 52500), (5750, 376269), (-6500, 4791190), (2025, 42300), (2050, 28747), (5725, 4101402)], [], [130114, 133107, 128544, 127497], -1, 0)), ([(10000, 52500), (2500, 29441), (2250, 32520), (-6500, 3408494), (1875, 67471), (5650, 4777854)], [(1750, 8122)], [135121, 132953, 132860, 135292], -1, 0)))), ([(10000, 52500), (-6500, 3281124), (6125, 4290771), (-2875, 3088341), (-6625, 2638807), (2050, 478), (2100, 14667)], [(1000, 3164)], [95303, 95573, 95355, 85724], -1, 0))))), (0, 290, (1, 162, (2, 68, (0, 269, ([(10000, 52500), (5250, 5371078), (-5625, 697226), (1900, 27453), (1925, 4675), (-2450, 4624905)], [(1375, 19333), (1500, 32153)], [183668, 187868, 182797, 181381], -1, 0), (1, 135, (4, 190, (5, 190, ([(10000, 52500), (5500, 5591290), (1900, 161510)], [(1250, 18706), (1375, 77716)], [152947, 160417, 150619, 145104], -1, 0), ([(10000, 52500), (2250, 19898), (1875, 54167), (5575, 2961412), (5600, 1830611), (-6075, 4010501)], [(1750, 35769)], [150460, 151415, 149155, 148025], -1, 0)), (2, 34, (0, 279, (1, 121, (4, 211, (5, 155, (2, 17, ([(10000, 52500), (5500, 3088559), (5375, 2299954), (2100, 61060), (-5850, 967055), (-2450, 5630088)], [(1250, 1488), (1375, 36496)], [158037, 160999, 157609, 154010], -1, 0), ([(10000, 52500), (5500, 1676515), (5375, 3871015), (2050, 6704), (2100, 84886), (-2450, 5182887)], [(1250, 40073), (1375, 15806)], [160022, 164029, 158872, 156281], -1, 0)), ([(10000, 52500), (5500, 5189113), (2050, 12833), (2100, 31797), (-5850, 2208760), (-2450, 4800222)], [(1500, 28329)], [154007, 156094, 153581, 150443], -1, 0)), ([(10000, 52500), (5500, 4867824), (2125, 12751), (-5850, 3999740), (-2450, 2814393)], [(1250, 13252), (1375, 14855)], [158687, 160733, 157152, 156698], -1, 0)), ([(10000, 52500), (5375, 5326446), (2050, 27439), (2100, 658), (-2575, 5370998), (-5850, 1145775)], [(1375, 21779), (1500, 24917)], [167949, 171755, 167156, 164266], -1, 0)), (1, 121, (4, 211, (5, 155, ([(10000, 52500), (5500, 5579955), (2125, 102098), (-2450, 5948444)], [(1250, 3102), (1375, 46032)], [149501, 153307, 148976, 143848], -1, 0), (2, 17, (0, 284, ([(10000, 52500), (2050, 5867), (2100, 33986), (5550, 1542500), (5575, 3513641), (-5950, 2922104), (-2450, 4420135)], [(1500, 25089)], [148123, 150039, 147880, 143969], -1, 0), ([(10000, 52500), (5625, 1268834), (2050, 2749), (2100, 37398), (5600, 3688858), (-6075, 3286879), (-2450, 4098151)], [(1500, 24768)], [144493, 146386, 144261, 139990], -1, 0)), ([(10000, 52500), (2050, 9986), (2100, 46993), (5550, 251034), (5575, 4794028), (-6075, 2792440), (-2450, 3719528)], [(1500, 34947)], [146824, 149233, 146121, 142777], -1, 0))), (5, 155, (2, 17, (0, 284, ([(10000, 52500), (2125, 26255), (5575, 4927384), (-5950, 3632942), (-2450, 3640223)], [(1250, 11766), (1375, 15960)], [148925, 151005, 148127, 145242], -1, 0), (1, 114, (2, 8, ([(10000, 52500), (2125, 23036), (5650, 1245206), (5675, 3528308), (-6075, 4344863), (-2450, 3277193)], [(1250, 6349), (1375, 16899)], [139819, 141594, 139191, 135358], -1, 0), ([(10000, 52500), (2125, 25922), (5650, 847867), (5675, 3919258), (-6075, 4381000), (-2450, 3016680)], [(1250, 16445), (1375, 9502)], [139649, 141554, 138831, 135310], -1, 0)), ([(10000, 52500), (2125, 23375), (5650, 3839944), (5675, 975297), (-6075, 4108880), (-2525, 3376723)], [(1250, 6235), (1375, 20253)], [140756, 142780, 140054, 136128], -1, 0))), (2, 25, ([(10000, 52500), (2125, 30837), (5650, 4185530), (5675, 583377), (-6075, 4331885), (-2450, 2604185)], [(1250, 28576), (1375, 3695)], [141651, 143928, 140498, 137614], -1, 0), ([(10000, 52500), (2125, 44182), (5650, 1500912), (5675, 3230440), (-6075, 4548894), (-2450, 1316305)], [(1250, 14731), (1375, 26148)], [140513, 143369, 138391, 136992], -1, 0))), (2, 17, (0, 284, ([(10000, 52500), (2125, 22805), (5575, 4933707), (-5950, 3599306), (-2450, 3953127)], [(1500, 24581)], [148852, 150793, 148314, 145027], -1, 0), (1, 114, ([(10000, 52500), (2125, 34413), (5650, 4814833), (-2650, 546996), (-6075, 4094491), (-2450, 3246579)], [(1500, 367)], [138613, 137641, 137800, 136844], -1, 0), ([(10000, 52500), (2125, 20822), (5650, 4502605), (5675, 323292), (-6075, 4048613), (-2525, 3643468)], [(1500, 23988)], [140978, 142897, 140474, 136264], -1, 0))), ([(10000, 52500), (2125, 31265), (5650, 4061819), (5675, 705544), (-6075, 4341127), (-2450, 2559430)], [(1500, 33364)], [141581, 143882, 140409, 137578], -1, 0)))), (4, 211, (5, 155, ([(10000, 52500), (5500, 4559985), (2125, 117865), (5525, 1023055)], [(1500, 233153)], [163071, 183684, 158710, 145328], -1, 0), (2, 17, ([(10000, 52500), (2050, 7600), (2100, 23957), (5575, 5040557), (-2575, 204491), (-2600, 4267474), (-6075, 2817719)], [(1500, 31356)], [147029, 149614, 146664, 142013], -1, 0), ([(10000, 52500), (2050, 10884), (2100, 31952), (5550, 1030303), (5575, 4012617), (-2575, 2926329), (-2600, 916265), (-6075, 2789085)], [(1500, 40406)], [147986, 151157, 147282, 143080], -1, 0))), (5, 155, ([(10000, 52500), (2250, 10380), (5625, 4889856), (2125, 17136), (-2600, 2438243), (-6075, 3684967)], [(1500, 70741)], [146234, 152464, 144655, 138707], -1, 0), ([(10000, 52500), (5625, 4084381), (2125, 21727), (5650, 820026), (-2600, 3854096), (-6075, 3631379)], [(1500, 28838)], [141989, 144287, 141286, 137105], -1, 0))))), (0, 279, (1, 121, (4, 211, ([(10000, 52500), (5500, 2301239), (5375, 3121057), (2050, 84869), (2100, 40242), (-5850, 715362), (-2450, 1446708)], [(1250, 26080), (1375, 53538)], [160478, 166195, 157456, 157843], -1, 0), ([(10000, 52500), (5500, 4968592), (2125, 72579), (-5850, 3436841)], [(1250, 31032), (1375, 32335)], [157181, 161593, 153220, 156035], -1, 0)), ([(10000, 52500), (5375, 5157275), (2025, 30161), (2050, 25614), (-2575, 771544), (-5850, 2099939)], [(1500, 18679), (1625, 88343)], [173201, 182324, 170217, 168697], -1, 0)), (1, 121, (4, 211, ([(10000, 52500), (2050, 74286), (2100, 41934), (5525, 220214), (5550, 4965356), (-6050, 2073453), (-2450, 701678)], [(1250, 21969), (1375, 51885)], [148863, 154181, 146101, 145094], -1, 0), ([(10000, 52500), (2125, 56617), (5675, 4709954), (-2650, 201675), (-6075, 4672233)], [(1250, 23818), (1375, 25291)], [139835, 143291, 136869, 136787], -1, 0)), ([(10000, 52500), (5625, 2416542), (2050, 11686), (2100, 22046), (5650, 2461285), (-2600, 2366895), (-6075, 3781803)], [(1500, 8666), (1625, 46423)], [143178, 148043, 141918, 137148], -1, 0))))), ([(10000, 52500), (1875, 1266), (2125, 19173), (5525, 4924930), (5550, 226794), (-2725, 4792194), (-6075, 2184495)], [(1625, 15515), (1750, 30938)], [151664, 156095, 150599, 145808], -1, 0))), (0, 269, ([(10000, 52500), (5250, 4702652), (5375, 545469), (-5625, 1529746), (1875, 64422)], [(1375, 30208), (1500, 39522)], [185189, 192922, 183079, 182967], -1, 0), (1, 135, (4, 190, ([(10000, 52500), (1875, 30374), (1900, 43492), (5575, 4878597), (-6075, 3599855)], [(1250, 25430), (1750, 19140), (2000, 9223)], [150931, 155909, 149878, 146935], -1, 0), (2, 101, (0, 279, ([(10000, 52500), (2000, 54682), (5375, 5159598), (2025, 28243), (-5850, 2115214)], [(1375, 35161), (1500, 4194)], [169144, 175109, 166134, 168493], -1, 0), (1, 121, ([(10000, 52500), (2050, 72028), (5650, 2740433), (5675, 2064968), (-6075, 4191111)], [(1250, 28428), (1375, 22802)], [139681, 143721, 137456, 136542], -1, 0), ([(10000, 52500), (5625, 4869314), (2100, 62652), (2125, 697), (-6075, 3809597)], [(1500, 21079), (1625, 67623)], [145569, 153442, 143016, 139727], -1, 0))), ([(10000, 52500), (5375, 5373294), (2100, 38103), (2125, 90730), (-6050, 797125)], [], [164671, 174737, 162999, 166277], -1, 0))), ([(10000, 52500), (5500, 5039119), (2250, 17991), (1875, 4195), (2125, 40743), (-6050, 2741468)], [(1750, 131675)], [160677, 173263, 156770, 153481], -1, 0)))), ([(10000, 52500), (2500, 15105), (2250, 39571), (5375, 5255301), (-6050, 1358633)], [(2000, 187407)], [181035, 202848, 171006, 168301], -1, 0)), (1, 162, (2, 68, (0, 311, (1, 135, (4, 190, (5, 190, ([(10000, 52500), (6000, 1069243), (6125, 4759008), (1925, 271946)], [(1375, 104132), (1500, 9413)], [85551, 94566, 85734, 63788], -1, 0), ([(10000, 52500), (2250, 16570), (-6500, 4963086), (1875, 45787), (5700, 2970013), (5725, 1444636)], [(1750, 17615), (2000, 12276)], [135790, 136646, 134713, 131810], -1, 0)), (2, 34, (0, 300, (1, 121, (4, 211, ([(10000, 52500), (2050, 15544), (2100, 34284), (-6150, 764064), (-6175, 2961582), (-2680, 1389698), (5700, 4868724), (-2450, 1672581)], [(1250, 24172), (1375, 8236)], [134708, 137047, 133986, 129252], -1, 0), (5, 155, (2, 17, (0, 295, (2, 8, ([(10000, 52500), (-6125, 2431363), (2125, 19413), (-2675, 3852959), (-6100, 1565304), (5700, 4836877)], [(1250, 128), (1375, 22233)], [134892, 136644, 134446, 129756], -1, 0), ([(10000, 52500), (-6125, 3742560), (2125, 23413), (-2675, 3433953), (-6100, 353571), (5700, 4813217)], [(1250, 10592), (1375, 15068)], [135152, 137077, 134430, 130227], -1, 0)), ([(10000, 52500), (5750, 4777699), (2250, 4944), (2125, 20006), (-2725, 3503896), (-6175, 1165689), (-6200, 3029952)], [(1250, 6173), (1375, 18051)], [129787, 131635, 129180, 124131], -1, 0)), ([(10000, 52500), (2250, 4467), (-6250, 966077), (2125, 32334), (-6225, 3236068), (-2680, 2525755), (5700, 4741737)], [(1125, 508), (1250, 34147)], [134905, 137300, 133506, 130344], -1, 0)), (2, 17, ([(10000, 52500), (2125, 19449), (-2675, 3824908), (-6200, 2488210), (-6225, 1536128), (5700, 4789703)], [(1500, 21962)], [134519, 136263, 134066, 129360], -1, 0), ([(10000, 52500), (-6250, 58377), (2125, 24759), (-2675, 3260609), (-6225, 4104181), (5700, 4752799)], [(1500, 27170)], [134806, 136802, 134003, 129948], -1, 0)))), (4, 211, ([(10000, 52500), (-2625, 3387977), (2050, 8413), (2100, 28690), (5675, 4857532), (-6200, 169973), (-6225, 3463043)], [(1375, 36305)], [137337, 140158, 136672, 131398], -1, 0), ([(10000, 52500), (2250, 7875), (-6250, 1039444), (-2625, 3425349), (2125, 18939), (-6225, 2954427), (5700, 4790318)], [(1375, 24575), (1500, 8113)], [134635, 137232, 133838, 128810], -1, 0))), ([(10000, 52500), (-2750, 2425172), (5875, 4520812), (-6375, 5123058), (2050, 10620), (2100, 16534)], [(1250, 13357), (1375, 14127)], [118902, 120941, 118363, 111849], -1, 0)), (0, 300, (1, 121, (4, 211, ([(10000, 52500), (2050, 65681), (2100, 43245), (5675, 4954751), (-6150, 1715074), (-6175, 1557546)], [(1250, 18691), (1375, 50535)], [137521, 142513, 134962, 132531], -1, 0), ([(10000, 52500), (2250, 7307), (-6250, 4746932), (2125, 50026), (-2680, 498731), (5700, 770036), (5725, 3851705)], [(1250, 21155), (1375, 24496)], [134019, 137250, 131331, 130265], -1, 0)), ([(10000, 52500), (-6250, 4340016), (-2625, 2139328), (2050, 10072), (2100, 20574), (5700, 2994576), (5725, 1715149)], [(1500, 7806), (1625, 42405)], [135830, 140274, 134700, 129256], -1, 0)), ([(10000, 52500), (-2750, 1934811), (5875, 4502064), (-6375, 5209910), (2050, 17532), (2100, 14957)], [(1375, 23491), (1500, 5814)], [119073, 121373, 118283, 112220], -1, 0)))), ([(10000, 52500), (2250, 8411), (-6500, 3674512), (-2750, 3669352), (-6375, 75072), (1875, 1626), (2125, 10817), (5700, 4727541)], [(1625, 12612), (1750, 27508)], [133166, 137002, 132267, 125852], -1, 0)), ([(10000, 52500), (-6500, 2435739), (6125, 4201748), (-2875, 2072823), (-6625, 3775061), (2100, 3251), (2125, 16056)], [(1500, 15183), (1625, 5273)], [97264, 99033, 97004, 87309], -1, 0)), (0, 311, (1, 135, (4, 190, ([(10000, 52500), (-6500, 1868585), (-6375, 2796856), (1900, 37428), (1925, 27832), (5725, 4540829)], [(1250, 19891), (1625, 16489), (2500, 7254)], [134509, 138640, 133647, 129064], -1, 0), (2, 101, (0, 300, (1, 121, (4, 211, ([(10000, 52500), (-6250, 2402465), (5625, 3683726), (2050, 44116), (2100, 93086), (5650, 1416231)], [(1250, 34250), (1375, 26260)], [138276, 143493, 135492, 134799], -1, 0), ([(10000, 52500), (2250, 25641), (-6250, 4484949), (2125, 50496), (5700, 818971), (5725, 3865445)], [(1375, 19198)], [132169, 136117, 129071, 129130], -1, 0)), ([(10000, 52500), (-6250, 4576434), (2100, 53000), (2125, 2405), (5700, 112207), (5725, 4553562)], [(1500, 18585), (1625, 58789)], [135526, 142399, 133319, 128952], -1, 0)), ([(10000, 52500), (5875, 4418908), (-6375, 5568670), (2050, 30176), (2100, 24724)], [(1375, 20117), (1500, 6809)], [120380, 123856, 118770, 114401], -1, 0)), ([(10000, 52500), (5750, 2331978), (2250, 21233), (-6500, 3921763), (2125, 72501), (5675, 2358656)], [], [129863, 136311, 128760, 126831], -1, 0))), ([(10000, 52500), (5750, 3380203), (2250, 32314), (-6500, 4459162), (1875, 4564), (2125, 16737), (5675, 1185723)], [(1750, 100593)], [134386, 144013, 131422, 125825], -1, 0)), ([(10000, 52500), (-6500, 2373841), (6125, 4195509), (-2875, 1988636), (-6625, 3857163), (2100, 6652), (2125, 13478)], [(1500, 15207), (1625, 5375)], [97359, 99187, 97073, 87426], -1, 0))), ([(10000, 52500), (5750, 3648976), (2500, 8756), (2250, 23088), (-6875, 4912316), (5675, 575919)], [(2000, 110234)], [133409, 146235, 127708, 121149], -1, 0)))))))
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
    inner_bounds()
    SPLITS=iter(LATE_SPLITS)
    @lru_cache(maxsize=None)
    def cached_bound(up,lo,start,stop,atoms,bd,delta,prices,i,third,tagged):
        return joint_region(up,lo,start,stop,atoms,bd,delta,late=True,
                            lines=prices,line_slot=i,third=third,tagged=tagged)

    tips(k,d,t)
    fan_tips(k,d,t)
    require(t==Q('.87') and ds[3]==Q('.023') and eps==Q('.001788'))
    require(k-d==Q('.815'))
    # Each late support misses one side of the axial row.
    for j,c in enumerate([89, 137, 217],1):
        n=5-j
        z=1-2*ds[j-1]/n
        s=Q(c,1000)
        r=s/z
        require(0<s<r<k-d)
        side=(k-d-r)/2
        step=Q('.094') if j==1 else s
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
            prices=tuple(lines) if i<2 else ()
            count+=cached_bound(upper,lower,mn,min(mx,upper),tuple(atoms),bd,23000 if i==3 else 0,
                        prices,i if prices else -1,u if i==3 else 0,tag>=0 if i==3 else False)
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
    eps=Q('.001788')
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
        return value+2*Q('.00178799')*a**3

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
    lift=Q('1.146783')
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
    ceiling=Q(14483,14484)
    require(1/(1+beta)<=ceiling)
    print(json.dumps({"interval":["4000/4671",str(ceiling)]}))


if __name__ == "__main__":
    packing()
