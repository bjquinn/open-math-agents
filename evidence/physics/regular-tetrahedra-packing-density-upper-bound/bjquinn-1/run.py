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
require(S%1024==0)
AT_STEP=S//1024
AT_SIZE=1024*S
def atan_scaled(t):
  k,z=divmod(t,AT_STEP)
  r=z*AT_SIZE//(AT_SIZE+k*t)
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


def at_root(n,k,d):
  if k<=0:return PI if n<0 else 0
  if not n:return PI2
  u=-n if n<0 else n
  a=atan_scaled(d//u) if k<=n*n else PI2-atan_scaled(u*S2//d)
  return PI-a if n<0 else a

@lru_cache(maxsize=96)
def pair_angles(x,y,r):
  # Both arcs have the same squared discriminant.
  a=-x-3*y
  b=-y-3*x
  k=8*(r*r-x*x)-a*a
  d=isqrt(k*S2) if k>0 else 0
  return at_root(a,k,d),at_root(b,k,d),d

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
  a,c,z=pair_angles(x,y,r)
  g=angle_only(-r*r-3*x*y,9*H*K)
  surf=PI-g+(x*a+y*c)//r
  if not solid:
    return surf
  b=a-(-x-3*y)*z//(8*H)
  d=c-(-y-3*x)*z//(8*K)
  return (2*r**3*surf+x*H*b+y*K*d)//(2*C**3)


@lru_cache(maxsize=2048)
def endpoint_angle(n,m):
  return angle_only(n,m)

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
  if solid:
    a,b=parts(hi,8*(H0 if hi>=0 else H1))
    c,d=parts(lo,8*(H0 if lo<0 else H1))
    return ((b-100)*3*H0//(2*C*C) if b>100 else 0),(d+100)*3*H1//(2*C*C)+1
  a=endpoint_angle(hi,8*(H0 if hi>=0 else H1))
  c=endpoint_angle(lo,8*(H0 if lo<0 else H1))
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


late_eval=evaluate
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
  a,b,z=pair_angles(x,y,r)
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
          u,v=t*z[j],t*z[j+1]
          if u>v:u,v=v,u
          g[ix+j]+=u
          g[ix+j+1]+=v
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
  a,b,d=pair_angles(x,y,r)
  rr=r*r
  den=96*r*rr
  def arc(x,y,A):
    if x>=r:return 0,0,0
    m=(rr-x*x)*A
    return -32*x*m//den,2*x*(8*m-(x+3*y)*d)//den,(2*rr-4*x*x)*d//den
  u,v,w=arc(x,y,a)
  f,g,h=tensor_rotate(*arc(y,x,b))
  return u+f,v+g,w+h

def rotated_bounds(ab,cd,ef):
  a,b=ab;c,d=cd;e,f=ef
  return (((a+8*c-16*f)//9,(b+8*d-16*e)//9+1),
      ((8*a+c+16*e)//9,(8*b+d+16*f)//9+1),
      ((-b+c+7*e)//9,(-a+d+7*f)//9+1))

@lru_cache(maxsize=384)
def tensor_deriv(i,j,k,l,r):
  if j<=-r or i>=r or l<=-r:return ((0,0),)*3
  a,b=late_deriv(i,j,k,l,r,False)
  if i< -r:i=-r
  if j>r:j=r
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
  yy=(((rr-3*f)*(a if rr>=3*f else b)-3*r*q*(v if q>0 else u))//(6*rr),
    ((rr-3*e)*(b if rr>=3*e else a)-3*r*p*(v if p<0 else u))//(6*rr)+1)
  xy=(-j*(v if j>0 else u)//r,-i*(v if i<0 else u)//r+1)
  return xx,yy,xy

def corner_limits(center,g,s,t,pad):
  # Same two derivative endpoints, selected by the signs of displacement.
  a=1 if s<0 else 0
  b=1-a
  c=7 if t<0 else 6
  d=13-c
  u,v,w=center
  return (u-pad+(g[a]*s+g[c]*t)//C,u+pad+1+(g[b]*s+g[d]*t)//C,
          v-pad+(g[a+2]*s+g[c+2]*t)//C,v+pad+1+(g[b+2]*s+g[d+2]*t)//C,
          w-pad+(g[a+4]*s+g[c+4]*t)//C,w+pad+1+(g[b+4]*s+g[d+4]*t)//C)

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
      a0,a1,a2=tensor_value(x,y,r)
      center[0]+=coeff*a0
      center[1]+=coeff*a1
      center[2]+=coeff*a2
      for q,grad in ((0,tensor_deriv(x0,x1,y0,y1,r)),(6,rotated_bounds(*tensor_deriv(y0,y1,x0,x1,r)))):
        (a0,b0),(a1,b1),(a2,b2)=grad
        if coeff<0:a0,b0,a1,b1,a2,b2=b0,a0,b1,a1,b2,a2
        g[q]+=coeff*a0
        g[q+1]+=coeff*b0
        g[q+2]+=coeff*a1
        g[q+3]+=coeff*b1
        g[q+4]+=coeff*a2
        g[q+5]+=coeff*b2
    u,v,w=center
    root=isqrt((u-v)**2+32*w*w)
    useZ=-3*(u+v)>root
    for ix,(s,t) in enumerate(((x0-x,y0-y),(x0-x,y1-y),(x1-x,y0-y),(x1-x,y1-y))):
      i,j,k,l,e,f=corner_limits(center,g,s,t,24000)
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
          u0,v0=j*z[n],j*z[n+1]
          if u0>v0:u0,v0=v0,u0
          dvec[ix+n]+=u0
          dvec[ix+n+1]+=v0
      a0,a1,a2=tensor_value(x,y,r)
      center[0]+=coeff*a0
      center[1]+=coeff*a1
      center[2]+=coeff*a2
      for q,grad in ((0,tensor_deriv(x0,x1,y0,y1,r)),(6,rotated_bounds(*tensor_deriv(y0,y1,x0,x1,r)))):
        (a0,b0),(a1,b1),(a2,b2)=grad
        if coeff<0:a0,b0,a1,b1,a2,b2=b0,a0,b1,a1,b2,a2
        g[q]+=coeff*a0
        g[q+1]+=coeff*b0
        g[q+2]+=coeff*a1
        g[q+3]+=coeff*b1
        g[q+4]+=coeff*a2
        g[q+5]+=coeff*b2
    U,V,H=center
    direction=1 if slot==who else -1
    tau,d,v,w,rest=witness(direction*U,direction*V,direction*H,K*(3*p0-q0),K*q0)
    for ix,(s,t) in enumerate(((x0-x,y0-y),(x0-x,y1-y),(x1-x,y0-y),(x1-x,y1-y))):
      i,j,k,l,e,f=corner_limits(center,g,s,t,square)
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
# Record counts of ones between zeros. Undo the frequent pair
# substitutions in reverse order, then reconstruct the split bits.
def unpack_bits(encoded):
  t=base64.b85decode(encoded)
  m,n=t[:2]
  data=bz2.decompress(t[2+2*n:])
  for j in reversed(range(n)):
    data=data.replace(bytes([m+j]),t[2+2*j:4+2*j])
  runs=[b'\1'*i for i in range(256)]
  return b'\0'.join(map(runs.__getitem__,data))

def read_splits():
  data=unpack_bits((
  b'Bo_ey0ssIcB_sd<0VD$e1116_B>)2?1SSCkD<=d1B_{(YEGYp21ttXm1SlsnLRx4!F+o`-Q&|xh!=C_JyZ8Wq|NsBr|Nrn|?kCLNfB@^2X_c>br*CfUweN3k=Iv^@-E_(AmRH9ciU~#R(siqA8UO*^&gp!OLu^#?&p<G=qf>W#-W@&8wUlUAB|0%FtpFPPcP9DA6jiS8xD5{3KmdIJ8UO$Q0`!T3fB*n{FdMMU-E;r}t#!(P002-F12OgQF>AUWt0uS|004Vy+0#G)c2p-o19r&UNkgAFa_j-C)v^Gf092do4uhrz8?)ZtMNrAD^R(tFsSp4t1unn_k7kk|Z=G!@dH@5U9H;<Y1}cCBAp}4q00000q&2R)cP+BE-Mi=8vm0Z5bKc#W-%Y%?-)^5oU5~lF+^4jwdVKahxz6@m>#vGfufAJZt6yf``@X>V2zGt;x!a8Q8TI!2W3x~``#ilGGg?$==x=?&_3m9~XJm?dcVP6Tx2HR5-sig)-ov3;zV-I|<Ktglt?uso%j1H1zRC9TiSyCuybkxr5^URUfs{Ubz2`C*8_%~sZ%=pL`F&Q5eJZ;1Z*K3cd)?Uz-tTtx>Nj6C?yq+DuXlRzcRO+DbA6t*wYyCcsAy=Qpr9{Z_H(`$(o(MLa{JwKtZjR5y{vmUZ<kzqw_khb)p;+R`Xia!yY0DRp6zkxxoW-b+uLo|a@zL2yt>L1X7>kOvwVGyy{$*BSZ11QM{UuTuI}ZUpbFmZ>X9L^(yx7Grj3sG&0l@?`V69>)y%rL*VdQW6e^<kZtBeL`NKf+vFh(CcwYOTUbF+y``W!_d%LSKw`%H&fm$?gr#s$nch`<U^SZsaO)~Z!bwWOpwT*q#TK6>jo$t53wEK6bYT5A{yR&`odtQ>h!O#HcJzbouX6^H8ae8=F?CsvWmd87_?(^RFUS;5^J?BqV=ib2a+~aRv&zHJ1y_?&rdwu79y1ic9^6E=v5XI|qb<^s-=ic|dwZ692S+Bj@-0!#7d9&+I%&>bt_g(b1`)v8lx@NbpK6iuA9*rLNzQObW1AA@N&$m_DwfDQN9ol<+_dU-qdz$ZI)p$J%m;=xq7fl|4Sk<3<srLEbE=6r=TV{Jc_PO;3cDHaT+242D+`js3#g{h@i(o`ihe>;Y+0O3smwKM-c4J>|-uOKQ1cqk&6j^|3_4U?ejGrOfu5SCC!|BvI$y+v`b~|kD9ntC|-L>f4!?E=y;q`gvDL(sn_a7T=?%6B5x$NI?Zq4&)aAcRP-(Kyr*E;)r74@pRW_ESX>N(fAvlpkmj`g<BA~tTNSFOgvfj|JrL9ce^_UC(WsHNH(%Vetciub_#XWwIdy6<!*!LN2u3DJw6cYRrx(Tcvc-&)Uin){kko%guIT<5jh&wJlJ&nW>&^R4#sp5I>`?RLEPbIyF+>h|*8*4?J<n;H+Lvt5ltmD4@WIN0>weZIgtuJ${xJ#Slf<xy0w%+ovTE^2FT=^5Kv^xJ55=icj$MKtbvy?3ew7;>?RU7q)iZ>Lj$`>&SsycF$wr{8Bf_dfUD&^Fl&>kaGNZ+dbd!c#;60RVvl1PIWR)jbeOVj&QL1OX8=)NM)nOp&A1!c)pA2uLLLQ_WM<)AdaN05lmGNu-1!6H_UwdIFPTfDceK0EH1G2~5zb{;EGsO;6Pg02&5>5@{lt0SIV7Aye^C@<*jVN&)>0RM=CxNu{YF^Ws0RXD!`vcX#f4WR&YWd(b_$l+<}M?-E=2_`O`(di?W?U`4r5{{4@RdwA%(Zh$}26cmEOZ<9i&($P|4Ua3}KEoj64>oO#mcS9NFzceW6prvNW(A#d;GxCjJm-$-El#&E5CrACsb+py3(!aO-^3xx__XG^}I`CNSZ~kahs5LcOl%al0-)UkN?&`0$y(CL*brok7^*D>>Q1AYBm6)vm(j3f)zMJx#!kt=r-5HeiYb!Af!nWtmxTjC=NA~*LjrX~@=-Z@1WQ50b!-*5+!U=QJ_`UM$)#Coq`$0PT6IY2v*A7uKO#5w;JbCRykk=h^w6oOGX4m4qFkO)6wrMpyRyVZbwWN)39L^Iqq|HubPAfcW-;T28>{FK>u6lO}O&C&?ilT)aLTJwt_umfaxnm0Gc$7wq!Xk;Ar&leR^ItJOd3}TX<3<{<LlUf_sCH7O2#$(J>h@_Wb<-J4XYZI|NMxkofyAzwBCsVnJgX~8oK%vKgni7lVnew0d-kw-riR`KLb4J<K|r*7qFEpAQoQ_jzXvrNS!o|f#ph|4Tkw1zsOvd$^6S@hnf%SPm&44LvkuS^{}%gk@1<;LiLPDf9zkqEspr{^3Qm;RV<3Pyo091}PHflx>NFnhe_cNZ)Ns1;X_o3Ho+M~`_q^j;zaA}I58alOp1G8}(o%jUd(8)G{%B<4Rq&bfL;j>j?qR6!NzLI+Et6~a)&sI7HoQHHK}faVdsBPq)ZOBPYXpDMnd@@eD+b$Q^P!fCcBexUe3@EqS&r-QdOZ)WBo;}}oH~bOruH^p4u`ddC#`i;6JBNz=xY0AL`%oh6xB5ceAA@%S4>Cn`Dr@+Ur9>$yDH0Tw-%1NlS~?;^i&Z5k(N12h^Qjb_>Y$2n)m*EA0oh9?M?~5$De{kk;T8O6M@j`W*!m$Te{UPPm3}n>TcZRww;}89Rm2)uM~-1F;mg@{<HpY_@n#?N>BwyXKkQtC_bUh8K`OJY7&yPUIyB2YPnOc`CVy7*(*K2;_To{1M|@1zkRu=e^0N(kE`Admdq`1peHRR?S#=<tx@zoX)Zb~zVq{o*!w2mS5i7kvB^79U;R?R7FYO0)n`U<RyxWgXLEbPBm26X?<G5RNMrn_PKZQyJN(;9tNG^D-t3WR+ZB9|XR069w+UN1?sA(Tnn&-+`^3u^J!0~5LTS;z+6NN~PBWAoVs~v@e)v6?2?zSq3fjB%J|^_Ny9dk!fGW42*RR)m>84Np3CN7xb=imCDvS|ONK^`Tfy(+<5&<`(xX#|(`wRZdekfcOy~CS&%j)w*h_17Lp5fmbt@KL{>b*rYgOpFl@iHs2rdIk^Q>Ap$RioDM%+DX9El9|-DXK*NwJ!RwyZUsIR=c;Z8)SG95tKaA_;~m2uhsEN>5L*#DI$^zFz}#B`SarMOnpBcPn&4hhqJ)wwkFXy>%qEl*6oHb12?nzM_P4e0};kA<>ErB@weB87b#EG`M}iY$@_QOqu)r6HvOHtPT;#2`dcXyP@Ww(PS37g(`h6j&z0Qi_Ok@&3iUR_jNRSB8$lSM(}J$4w;U6{`smt!@H1~e%3LUkQCNKu^JZ&F;pbmtG^<{{Sp9!+(2!pkg4J0Cben{q?f)MHs{|y-o3o}rk|IBk^{p+_VD0;VZ<}xU|37SBuRMr!sr1V(TK3=ir#jMb=4>}`5mpMSXGi_m)oCnasY4PFo|y|37qon582>8CLXsd<qt-61BibJ<q}C)?_=E8mnXRlru9urw|HLIOJx27o=UJ9$VbAP@II+^9q`WUaNBy3I{2F^4U2%&mwq2Qu2w#q3*tvzrKQm5)l)jm)hUOP6pv7RBv!W{beeTeE-~BH$&UBRtepzy#X4O>7J*l<VoJKgZvB~|db!vyBU)J?D^k?aYeOvXs<2<%>niNE1#w}4nMg*bD6SfuamTA8}cl4diFPWL~815xvDJ;&Wkt&Pz_PXAgqqKio=i6IRF(XtTyt}3iRlYBEg}P|B{s!b;($yYpbiLU3+_f|)!=$4=_eAUSdLi0KYdml`8jmG2FDf=F1zN++4`ebJSPn4>2VIZ5eiN+;>C>f3(&`6^`9IrUy3S<ls95@HXrp4kZyAXB-v(&@pQnP$-4uCxdbZPZENo^{fQ$9KpZ6YrTwbx?8Q^}K`;FFIQMO;d7<liv<KfWw5fd_wSuI&a{#*G^u4u$(5{y=ss464HzHYt0*OQNaY0$5$Ea3BJSmnAzNQjqhTolxkT5j7HJMz`X$2x^q{OQFPIeT{utt4T5cQ?-L7sU@e%HG{|MVhiYXT9(1>i!^(UFWp_2zTnA;hC<t?`-h~mbK-qMFx*oh_JK8jP~`<S&b{2zAJa@UKWQXHT=6g6R&sq92P81GxzIR5f?!5S^f$Yjo~WqMpW`{)45M9U%E}E#1$W53T?!}ww^=AEdDrUm{6mVg^Hr9K3ZF_G?P>Ls-nQ%GY^h#n7#DOq<3DR+=o|EZLSi1YdmIBRb8sixDx}Sf78~<NdarIQM7c~Z-NBrs`%9X*5RD({5!q85Dl=1!DO3cvLdR8m79yzsO$VOLr1@Ny|)wj$#w3=G0_?3Z#IO(rRId^%7*C=*6erL^4tz~Tbw5iD(j56a-qaR?ke(o`wub9r0tsT87{74N|^1@`us59nj)hP|Eb>18)t7LlS3H9V8x6p7QWth(ZY4I^%hbpjnhFA8;IRbJE2!258r#=C*=5Qvy{J)-5s0v<H9$ibaCh})ZE*8a=6lUp3nEyc<CubMZW7&QX$*3qz`^6WKw5sNeFeDO&gN(EF1GT=<ca`LZj8ncd9X1dx|z{P-$1T<M@DRpx$SiQMK)Xj3Xt@APOf;5jSL+nbPuj?sISwSzIa%a{#Z5H<`eEBVH(NK!)fW3jYw9aEv25X3t(o7HPS=fuoQ+v24(q@?Tp=<n{Lx?e<SSe*6z(9p7V%Qi!g7bEy2Swnc@!%gp+=wtYP151zDW6TECuU?wdP2Cy281%vaQp7e7M>tENWaqMrmSsODHMAIOJ?Cu9b#<Cx-F3>c!kj><W$hvGKuiNnFLGY_qii~wh2D9vZo&0*=XYQ%4>2<4dGj?4{zcl@}=*$xclGV?3KKV4dqgTuJUrOjygvU%<AC)GNJ^w4GU;dVqp+xm7U@IrS?g=wF9Y&s$kgk!z28JQ)$KL$SV%Am<k(rVS14R4&aDCMcr&Vo<{1cn|xysjwU3*KrUj|@W)pxlz$c=jihWL?g)?QS4nnk3bmSn@Bye!A#9Ney@&26OCm5N)nNX!+)txJWL#Z6{wDp~A!txsdsm1~z|(H~0A9dUlWge6ItqRifNqqLE3?X}3Els^(44Rw=*g92xcEuMuR4!hLbXE0KuWK1N@zA!0mi;rs^btQ_b7Nta_(PyPzk3Dkr^k3ru!5`nORptMfuTZ1@BOivGXUnEB$@4?i9IlF~KAj0V=2YuX7Deq{Nd_*<<7?K8RVEV;VM9mam%CPXf#A*CMOZkB>F(NmPLW_Ng=d<g-7`ruqHgdCun`dc%=~!E!wrZyDqG~XE`54@FIverv!V#dpu{)5?9BWBoIQ}#{okk1b^ZxSh<=^jq;=b5UfqrQRF;?cifqifDd3uX(4<XlP271ZN*-QH55vp13!3G(4K%Q@HYICqTN&_&uPdqU>Mys(^=;>}-;*;!ZZ}FKpQj@d6E!-@CVbro(++e*NJmuBm8=wqjK8{nc(6$mB8<Aq88n9<7>o}|yz&cuUtrsglaXx?etXfO3O_YP*LkRf=4!(gtwmnAjTYq$&nRdRq1C|TT<i^TCikG#pmfHmPkAg|H5tj~PoDoEe4S9|E*-}wzt?@$S1)n&x4!=`o7zb;+7-x}9QGZ-j=yv6oo(x@RWbvC2?c|AgFxDwZR)O4+u_nGKV~va^jXepb#><twK1fH{5I7gA+x@HlVz=O1V$&_^i7R#UD5mGZzRlFYz~qpBRn~rSNr{S>e5tF9Hl+m1(W}Fr(P$X#`Tg6Jsgy2277H!cl*N^z0rWi2~dz!SgYrh$^5$=u*@!!i(^9pD+Gj+B)s~1CDO1JD?Gs{O(GmQ_G6$Xgn#Nk>&pDc{?1DC{lE6O|KrT>lB9r~*R-UQ4w~P~%kJ!JT-u-F^_eT{)>Ac~;mB*IC05LWoibVNsWEF-MLK;)NB&lOdGOo1(lgmQJNtN=RclXzMzV=hRK@J|ik(#vgoHhoBc*Q{v(Rg1vLI=kfBQL{-qE($V}fRTmHVC^_|-d9=@n&VuRJw$%C7RkqMqa(N<3*9mC{cJv7*s*ROs!sJMX5&LvbbZ{Ocy8`PNr*P|?v!PXs!;bT*&<__U4?<=iUNa7mbS=pCI>PvNOqc>885@rJKwF<)yof?-ZC!rcG7kZ!hojpLhlQby3@{KaLaYyDP49TVFnf3o+L7|yRmV!Df?fBVCS4fD{UnPG5+R3ih+#>12ZZ%rghDxQnc_QSDj4&8^;?QQ47Yv!)otvxpSQcg@mV#XpRC(UH!ZNtcu)uLMTw*mH<I^3oC3zC>f8b9xe8VB$HcBw~Yy~6>rG({y>ZYlpC$4ZpTH>h;J$YYhFFk;&Ezi-&-O5Mt*1;~Lvk9-VlY<ROT;YxDe({1YhSAl4Y$=ee#m0pc6WhOsddAzRJ_Kp;C?9<96q9p?u-SDkTRkgKgL#>M5ZnPHU$B9o0jr(hKUr3=>6W<quGc%bz0Dox4Ti>*Q`8RES@Z-Sjm`S$$X&9BGE+~X0PjmbQ4>RQrnK_h$w_hUut<Ar$b3ffX4<|xweCU{m=B<-iMKP?V^rzSUH;gv%E%N4i-cJP5dth-QDnUt+CE$@FSsN{v2^3XdVO<FKwox!>F-iBZXRJ;}2wbx7?Yvq4UXPuap~(@??thrl4^o6f(tI*?e|UV-a>9M6;+N3>YJaLdAeL({lfnGwPj3CR>H0ZoaQnCpM74`)kL?&fS8F{*15e!%@1|<VQ+89<&apYrsttaB#8P5<C`3aGUS$&hwdUuv+(>h4%9}5xIbafrmA~WlG<qFMFxjdVlSnp;B8ZTR1tbuHjtS{JLsh{}90wu<908CmvJfj>$b;ULIckZ$lztHS$z8AzWKb4Dt2V&I#U7(ZE+5{QZ~DocUYl$*ktmKhC1_;1J+5jK`M}uf^rp$(1O8l-%7L;FilNg=gS>_8n2bNaRFg;BJ+N0q>7e+-C%<~7&%xjQTgI2)IE3d^_en5dh?~Y*h3nr}xP)u4?Nm+ZK-9Wz+GLYLz~eCqfXd<$nET2XxxFBoXV%airONkt1n~D$r}0@N6&IxfXG1`lgY81yuo2GhP_egI{Pl1N&Bp1~*q3XtB!|$K;oc6N4fjW^R}UrfL`wS1&Nn%8rI+ux<l&oRQv|F*Z5C$#H`ccFO@H3FCZFHur-NtHip<q-efuZ9O;Y^f<3HA;S(6gC&#9i&#dMsImi~X)dDq?8^opi=T{H~ou+VhGs<TPbTh%Wx=_x8Cz0R&}*0m%8N{&0}lI^$JmHz6hxQd#Tb<P~Xy3D@)q<lL6d~tzB(ju&ESnz^!aip6Fjhsqi`aPa&_OSgY?c<#l54PPSWJY0w9*^982bhelL4eyrz+#1oD8i&fHqH;~-Cel8DfjK$roMTiaZdS1%^95i{H9GvmW5)}BGyDeF3NLM(8NQ|vxdq7FW`DG>HSI@TK3fV*cAg-%E@gZzWVv&r%fa+Ek>TDLQ*K3{#90p+x|ZV{qaL}rW%T5npg24l_sc3DR7R>>H5?Af16)j)f>I&yeln_YHwR}Sc6JN&o@g%`(JghR}Z&cnrV2;zlr4O?-sMJ4=mEA8iT+|Oa5l$tsZ(ky?jSb?TBtZEfm9&$p7yz#Lg&0nH$soIyC;ah)VX_AInB$+2Od0qUwsW`|pX-X6`tG%i`}6cg*08r20vd*X@YbPyOPRot%#n{q+A|+N5u4%h?*qJik(mTX?70_K^2$CnTa>VrcJJBTvL*MfmJi7m0gRkuTakd(O+hM<}*U?5NAWijf5rca~`NHe>Az_d-G@)p$EoVFeF2xSA>sLDFsnaSsAUqIP7|PQo&IxsU7ox<~i;olj?Z&b(bO>zIloetT}m^ZFeAr|-Ld{XX$uli6|A$mUReN?+%*`qPJlI>N;eQ6JdW97Kop(j7U`3)KI+=JCCz@5e*Nopr;_@^<MznE&@mqXmM+)uJSSvsj3tilQn56%j=R7=p1`dE$KjzI@ZqL*TRZpU+Q@h$9JAsFZz`Hyy4Z6V;{PX*1(2lNu`3#`c^D+R`!=Y%|{N7r8=J>M~P7)?7w=AN$<qoPOwY4!6m9sBO!2i5%)+rp5Q(D;oh%^^wlU;~#3<u7}<NnD4ZlbSV)dtCJ>3c4$b3>*@_kp^BiXNdQM~rK^e~cYEi}f1g&u3>!3P*VJ@5QU^<;iN~>*feOQ<b?Mq+Dfa4oV>M&M!|6v>`=i<1?)&j2{C2e;Lndb5u#d(n-448r&YQBl%-yvwyYKK{>#>9XHQZV{tM6GS@$~w4o*DZ!A;-1%8BnccnnGaP{&Y%7zTzS$5Fk$CLQHA5Rrcacv*o|D(S<*&blFq+{c|*wUVmNu>$_>=ifNu14I~uOJ#5pPY>3NclxBRMdvx5|dY<D>+Z5xd7i(yyGVbh<h)AXIk@JLHd8YU^b9%-y>g3#<5_#C)#5A4qdK*OkYHD9UXegUBYrE%z%w`Y5I1xFNi0{5<Pldv_Cb6^l3*ZQt3VWjo)AlQ{ffq&&hK_UdwbcH+bJI6w!xbts%US1UJrt2lwHzB_Y`tNTuZ7+3Y_#+=gulP)R%pQ0wvSUzc7?p+FG6H(P=)OO-acH3F3`?-HD$%?`B<ktllk`d?y+P~l*y^)tz}YMnz}6xlO`Oq+Wq&w7CMxet)9q&I#8?EGt#9DDIr0DBPpHTVGcq_+3QitjhQ5ZrX#{G8qVjsHC`Q6>s}4!&lHB+EgdGP{~Fk6+c6E5t+8q9*jlU79c|7u!ynd5sMR>0lQf7`3{Tg0Jf~)P*M}ziP+nIobDT0cYy}OnRz-4?ml&+xiew6b%4AQx`s;d}2{wk5OzcmM-UeB;W?srR$aO}N-9!&c^jmbLV6M;2CH8%{M_fJ=x&n(ni56N^ME0O!4p}8?Rbc{(TX*d_@x$*YuA#!9a+z$wQ9<=X+ox=Y<v3t=d1fF&SRZAzJzr{3Z0vSKu}AesnlRKM(cLuBJGXa}N{n3E1VdsE8Qq=*-&)NRq=fBU>na<Sb2G7RPfqm@vKXc-XU)zo^7!a!knZf6oh9)95hQQtl1JmL5$Zgs-<J~OgyfYfhpV{$uQl^Y#+7ViW`QU|^X3|;`ddb9+s&^NY4b_Y9UjQ9<=M4GUcm$}WXHO1A~H_oFUhMguf!VI+AV909$&xe^S|}x{m@ZbNS$H_6DlJ8={)jK-m``^jkB?FBQYpT9jM-V%zeRGOz2fxvzZ|`h=@S=uU_3-;+eFQU$Syi-54vzY9*|UC=rL;*{ef_HO%c*q(12LV9$Cuv_z9?J@VnJB$8qLCxuSZ`(f=}^fA8-4%5k@6Gu{<SYg$ldb;cF&j!P{M-qv@@J*zdk!`n}!ilI~4Q<+Ecd0mS^~Xn+qtEIF=?Xo{?LBcrLxf_%F=;a{;iC!?8?{YE=RZDY*#|j|iniHW+~}J1F<Mxe*0f53MB4=(9(9x?!QlZv4E^j9L*C_-(WDd*iAzBSNT@zz1#7J@YKz6+C6*|w4*X`%U)LOU_3w1jnz)UUvVI!gY+<RDaiKKy-$HDyEhL(WrXR_Pq|zk<2oAZLXw=tQ(WaADwG(}FEjgtCv3_*rk@ua-pU_kH*1B`Q{&H?ZY*YMall|{v`&ilxSf0~%GDS>}*IV<+*=On?J=9}bx(7CY6bbI^(l_dyOQ+e$|86!HO<XP|{}_gVv$bK-E~({ZGu}A-&*SX%Ou~<wl&N?wD-nT?zKk*xAXFqT2T|o0VubcHFw33yUzLGom2;2szi$q&dQcx@2)YfR@T^>3c<f{0;dSVDXR((Prjfqz-eK*>7Z`XEq_K>@dl}z+t0a{?yEP3f(%Tw+sA&atxfuM(=g@zSxPt~XMeoT<;V00Uv^j)OO_c75@gWP1$GwiMndTn{T~hnE;i5k%XgsV!Rf^S^B7L=oUsVaru$0udWSJP!M@iAKV@@$XmyM)FXo!X`#Te+Cb6mqO<p^IsHyG}MTPj1UJEu<p5VXW$p5ae}?a+#+g!<6F64OQ(@$bD4{NriWG<YiHA=5-@u{p?YO1DI6n@a_PB63&fDr@KL+M{dj&eBrZD1K#?ZqA@Ov(%K?rb!bq40)^3la#3v5J@o>x;oR72kyoAdH)~3-ft<6lGW5>`Hi|Z{hzufhORg~Yeu3)(Z^T);zkj{T=b6>gQU}p^?IlmR9Zcu>ervX`)Ey5bru|_YtLUZx6D{%fTZxQJd1qG+B?UaN+z3o&0}e$y`rx6U&xNin?Gd<JtkMTd6kij>2<4!PhXQ?ZrJVXd~%rY#h-wEAAMaSj;8BK?LDEz(KxiJpoPogeZ0Y<Xxy@)DIH#;MEBNVK5fd7E=%+q;FR^>1h${~i>1PCs5#f_bnKfJPIOwYRJ^}Z5--1NZL^M<PY}So8Xdi>C~AHw_1{e6Y-}9o<z*zq_;zmA>lr;DIvdREwx509U!B@be;hp)=s-ek2+op($CT9D;_o7=_8lR<aA@tK&*GZE=|iLXw_iU)aeyr9lkl5OBMCB9ZmkK_6v7iGI#a%d9}*2$Y4@8-VK)0;*F*T6Vx*ly{wg+HG#^r1gdEfVj<oE5rc72&5BUGAn2?(5=HN{vqI#b-@$#<5rdd!eVU~|JVijgKz|bnKROY7Rvb3sN^tz8{g-kuqqra*XWXz8OrE+P8OZ%;%dET&AZ7;i$Ls`=C2S>JY<tIpnCP^Zl2xv?8cXoPJYKY&lmsw*bL*Z3(<EWSCyaPGe()n+Xs!k)t*rg9yo4hMcq$X_&gP53Nwa?(B(7@aFoiCkECUgoiRdDei<GX=!N~wVJ=O3JS=eESb?6V|hCl$vL!4uyl-6Q%J#?N1vp(0w-%9Bk7nIbqv;)>>LO%q4IE!IOiY^I`O$)x6&!R1Rnb0|&Nf1W9YDQWxM-+azNpuYxLsCJ~t3pp@%v*u97fJ%S5wtn@NNBi^SLHG36UHfoOhOsgXvPcPzj@4;tiQ2(_)88*hzjsf4>-Jbai7P>s^n-mgcqaQo4lu>$-o3};ubk)N!K(bz@>?>a;FaMy6{Jp1-(Bl6UfN5T&*Xmfv5q6LaO$FvZ7mKV`bI5#8#$Q`lT!sN6U}Q_Sh3Dtk!!;AsQG;E)%8}+Ns-VbSH<7c4=N_2DTs&@BqWl&Y5Ar-{aII4X#2e#Grb?#@7a0H$4%MJpR?zRMc2jp_aon#I`easjF-m}nkMD_5-{`mcwRUct3NJ~JEP${8q)_Isv@FvEM8Sa9A!soN(O(Kv+2pkLpCziDo;atNsG<gO>xeG!OY|b_wBuJs%iF!S^DeyIKCp5y^@7iON&WWaii?@Q*lbN9v!;Yf|`o{cQlKNZiTM$u327hUfwiCd9);w)3<O-jj?yJ?-F-j|LyVel=biZ{ke7@NWY}{&kX)Oz6y_ZF~m~=EfHP&`H=}CW6)kCC3!U6O-Rs9%^gX7(f9S-g5@iDWxDu!6er3Ay`UXcGrO?w^X+>|oS$oMl!l<m4-qZ-n)}nhRI+1~I$-Dy<8-5v6rI~gXO9PcU8-wC_nf)P<~h%w>j&DCS6UN!I&A05KNKi^<p=tiKGnawOy?zI6tyr<h&r`rc|Q8)<;+vUOtndqB_kNt9f?_ZoJd#J5czTa>@y9f%c-oM2P2Fg6;UeANJ3>q@7v3^<oI0w=*8x0{u`uVFnH;_{_?WX{rmXT)9*?Drm;-WBZSdbu65JzDG<9k7P5EAOl7HB4(uht1RJ@zR@;kthUxnY$tjv_`q_FP$6tB<LT`OFou$&eo2}KP2IzZUCSv>RODHJsSZU_7DK%y*_O)-)!9;sxb}Da}LN};8H-yfB|FzPkPC9<pKN~stw6Lt4qzpqCqIXIIKE;P`(w2h~MFO~L$~KI=g?<4^@g;9HKWqp?nKmW)lNA$olZ~elc2s%WSu`?dN?XWx)^37Hn7j7`QF8BkyrTztWs)&=WW|)CGZOT$Mky6K^S)(o8(Z?<pF4+@*M!v_Bk}8me0GW>w~On(g=M~P8brs53MI6$p>NvGzsKsZvC~XTPE1E%j34bvs@^o6={S<l{Jp9}%@b+!(C-^r^5oU-ZziNDJlb_OLZ;G`nf=DT(6wGKiQj1-_3WkjP)mBT#(xG4WLTT)@OvicVXq%uM@MwxNu;l~pPgB+K94iqGl(5B@=NzwX`?mq<20&-;zC_{;G!l?Z5|`0T+MS$c&wM%=qIb_a#BeN-^7RWvxFjwdT((R9u5<8?Be;X<1<Lp=dU&C*P&u&GqszR*Q}c%`*)UO=3V9YHQ?#sPF7#;+8&H0ZJ|~j+*V(OFMTc6O>VSyMkJcGwgR$SI}-5sVo&Map^xJCUlR2GyjGL;iP)6q?|74HcU5j2QrGD|?;*!QB{D4CI#zAx6}Bj=($p(MF=kAeGZU!rQS=@@&96T%Hjm9bE40y?N=$nK+B~y{^QmX1@)dcZ+^4WRN?v*7F(<~-j}bPIhM)H0zH2qII$N(a)~1m`TN#$>3a_Ly4RplKCF2bjdIkh?iOBJ{sn_|^)ABV00FWfYWC<W3A0^37&o=;<C;8vgaGx*m`osL6&+X^mvQWR$)oSV6KS}!|?GI;tV|C0_^(<NUTiZ<DejtCtwlz1ux|=f%Ry{A}AD#R4?B8U~b`;RZ(n%uBReuVH^{eDfI~Z)_SL4a3)g!6(*Y>BiPdNEK=VdOdZNCb6V~RT#G5xRQchfD3jMgR1c#ZvARk1IhDg#?$r_`-Us$GxIA4dU{#c%BX+A0}2)3s&<P8V#G{iG5_eKUO>J@12!ef8-lw>~x76r%IyZ5QwkTeG5VBdd-v)SE+GdJ#5T)+5vXzr>@CFdtz`i}6~)t!){;k<AC|<En3dpFHRq39sMV+TKTg#@Fn~`(U?ie2-Ic6#pI{-B5Q%y?dRnAsk-UK{)deq2#%r9v;5aF%?p~{k0;}uC|RFTXcyI-=Df&F|`TKzIx3TaOgRso6PAzZP4v9M@m+N7|U+Hp@8#3%K4=pt}!<UJ+=EB{x#36`TP9gs;k#r8uQ*#Hm-&@=s`)J6d>Bk`XLtA-b`#Rs%wl@FS6UC(2b~C^jEB~%XlmEA@-D(xamtOqJj6$bGtXU{P{6SKfzNSr|+>}j-70LFBi1V{ysc4hA!^CwPo)rDas=ecdv@fp)X<U#QYUIQt<b!EGt%pAvuKK0*PJWy_9!Sl%jfZ(|)yYdr2`BT{a}&iSwp<ls}(btZD+8q${)rWNT<7{@0sHFiLKVj&=B%Mw3(ca;Ru<dnT`sMv`uSsuv-hXU3EvcGbDYhnm2zI2Xs<A*glR)&A7v+1T#Lp0D{`We*XXee{rU-9pIbRISFdHiLF?+h&tGKI=laI!aLev%EiiXv50?Ikdc4`uBWE`go@D%TK+ehO^M?C}a@+_jt4Mc^t1KKfNf9C7on9N`BmRpL@TvzOS6DoELNFUdP_r`qwE1-MgW#$~~WBXlVPPvu$93H)|umg}-m{QmnWe<1WO4UD>tgWPW;BVxs<U==QIKqF-7X;zw^!-ol^Ra%b>u2F!KARji+{iSEAB?B8nhs`~f6kjZNjJyoaQO|c_GgILbBuUTn2DYJc%s3T8#(9(B^U6Ze|N9eSyln%UVKeF$^)iCSEH^~XtTRxpowvoq2nPZ<PNa=`?-o8{`p07JOdUd1AuZ`YDFuGLgrgcfHcs*#usnU10xQwkWpshJud3>wt&uO}&)oWVCXRFf^nQv~*g{;-ET3$Stj9*Ga*RNbbyxm;$td23g3d&oPr5xw0$w)UzeQQ0muUeGbR-SJZb(J|iH=|6OPCsc6^DmzK&y6An?VE9!D49vUN><tC^LjgyRGRsmh*R^@&kpUdl0jE#QNAtUM?+S6U&C9E)&IhT%9A{ce#4#7AW!c<6zL2b+~JW-G3P%MKcDIM(@&fC%YJ>f7qqvcFYxzEr_D8(XE&bx@4@iBH?LZLR$9Tm`4DtWAp8B3%TziP7;||xPqva!{}iHf7DXT)U#_tu=#`5ymn`G2U1f(Psn*9>HPn>lt*}AylbM`kb{eMbf*Zy9_Atwvh~8?)zpL@avynrHoeu7G@|@yT^UWO=oAb^2*AeXF`*yeaG|k^n3Lg;&QgFnM-sKMSZs%I{U6sibh{N9AX(E#x{poF9=U-gvcEo25ysF!2eF#@8SV;kJJ0OUl`6E8a?8CA>&V#yxrY71>wHh%|h4+Rsd(@!*>0KJ8F*2?=CJ|87aw#H<6iF_bXfRvjC2Oqhf<}czjHCB2_QL;LXW2B+#kCbdXIMpJ*OT|JGu@tIIy{tb{=F#_C$ydj1rmDoo@x(`A>oRCBKu~Ak=9H1sh^|k+|$nZEm4c*r-?$^+6ym&Z7ypeQ`ivi%MpNL4~raW@^C!lH~4+td?W4sJN4(^r)*8B(p@p5!Gy1IXg$62-rXT!+7)o?j)f#!-^g%zndjD9k2@*Z9oUe9N66$JPqppUIhXO|eks*ghuRNHohwfErJbIS5xT*kw|5}F|IYT=<I|px6d@vS>K+A#qO*^~5~6mpUeN@E-BA!by43A+oNGjb)pRpewzVHSWg~1+CD%tE@9TP1$1)~MlfKX5n8~5-+j(g~(a!$}a+4YwZ%3_+_O(H+=2e?BOc`3)J5O%dgU(FWn@_jH^}+3X^_Rz7yhfeZq7mTv``3PZP^w8FoV<J{lrHn!D*Zf2OV7iIWOF(}F0asjX9@+Z;z~_X3UivT^>e?+#=ef-F(cZ|Ub~Q{RIgs$8>IZYsid>CV%&6=%6n3cy|?S9w5>XsBhLMFbIt9}lQ^M58yoi(-a%IG;QQBVR_a;yA-ZS7cI4ZrbjVs+ggZNwHeHL#QuI<HZp7KSn<nK$KfF`7HT58NuZIkg(@A8g`K<KQn)J<_SHF)PwvpR4;XdR<)M6gI_U=YmO_i6$yQ+44RmeK{>ytZkb9zW1Leo8*hpe7F|2ddtiPNs_2quPcSs#CE*ZBKQ&FhaZ2gT!GZxoW^`${7Vip?P?ipSR#mXSKy62CPh)27gRL|OFslspBTcqKE9A4}HpFMfTBZNK@K?>Vl_#n6UdbjO_~45z0~6gS2mDdCrxCU=G6CE%MArCxOXpoJbS*8e&a@=?AmKY0VuCSQYj9LqYKCs6SOkxObGZaZHlw6&>rf~^gkiPwo~r%=uM8}}yeTdeU6bgStS;iXJR$Daf>eq1NLkFx4zr{&a}OlwKc3Syi+OZX+-9-UWG-dk1P&FpI7g;3$7Uu4o-zpX1Nt&%Z=ThP;u8&b4}fbjpqg07P(&D}2(dEHG>-MRgu4%Vrnk;(Z(W~3fB{7RM73u)D!MyC^oNI}+_tzWG3iW;mGuifa0;*_hp;+R0`&LT_0qW%a*2W@9|s=6L|L(Wx|{?t1u6(X=!RoQFNhTGcu;u@`ZrmyjSrETxv4$>?kI$j+JOoLZobTTh)%9UlewR_CwS_f<3z3pdL<>zv9CDTbnp?AqRCW<RJffl(Uf+=1rNYV8jqr<aUU74akVLN)m;5GF7-7&f4_|tW{q|#zkgG6~M)pTp#rEt3Y%S0MQEa<<(r`|7~UHWKMidWe6IG3iQqspmcJHItQ)^(%eP9A0%x$Nc(@<i4iQx)7CnDe&r5_N3LBZ||wf?G=8WJ`S=tSLf-bFGfMxZVzAko9gsQ9EHIV<zb4hF#hVFSfDedG+39p82nTU&gh<p?FufhoRlO){=P}=Q?RR_L(U$SB+KOop0^MvFkaqOSJmyO8S;A%@*;ZyjN!KzaF^rBBFzit{i&uJe(UCWQ0&>eS;CPV`;a4*N!FL%?(oI5&6<o{wo*giCggxJLfsCu0J#L8@)Y{6OZ|=rK+kdh@bXO&Hf&bA6_%}r}=ZTBMP+F%W%E$JoKZmQ9w!d6$TWgC;gKH`*sZB@`nyD{t${E>-YV=oI)lwnN?LfaO+7DLmw%O@Zt2!dK;7Wn>gQxd%LiGu<Xo7gwB_+CLT@??T#cRE}GT`n!WA)X^U3MBqsS^%KJ>EWUHogiB*4Tuh;gaC-*fyKa<NsZ!S7cJBI?A@5G2c!@oy$s&mbMv4MZagZWHh6%bNy@1OQ+UN8K)$IZ=;N!q8j%u|L+oIEg0-grx|_n0sp)JH}~&Ia}d?dQysW9^?9p6YZ;DLqSiw8j(CW>`;7CN&P(%>NI!u8!)`Z6rSzjhRG;+X@-D_V&z*$n6A>tkaE>wrNZTdA9z7B$I;=?|-KLf8W2ilK(3cdFI?0x<omvj?t)Dbja*_XJ_rsyeQXcHfGwxto5l^Oz$UrJ(ID&xSsQKZ<1b)9j;}sHxgnD{Lh$^t=;IJK;Zpi)|}HSy8M66`nI@dVmm1KN9lN5ZQDQUj71+S<{&_X$tZUCPZLk)zG8tcs6rra(snhpOTYYlPI<Es82#qyO*5f_Upi|=5JGl!D<OGt#z_kww|R|{VdMMC1OGbvZQpq6js5gi25~b>1m;KJw^}%Sf6erj(_Ex{Or0#cJ*xsW4@exe20zhKWz}BRHlPk-bNoZLviatl'
  b'*|ccWB<Jq#T=<D8%Xg<;96sc!7&E*|CTscFAltLgaqsySNM5l?OxA$<KKg4@bj1XY=UyP-KKi|E?Pl83x%}-`WxUzoF!&vsL@M=u$o;46Z>8mQd_(B&Iqv&r5J$9aIsXKpl{+<>r}U$1MQYuDAD+N}aKZ2)6*-VdHr-6uQ%v!&c=bXF(pB|*G5i(1(`jb-{<`pFq3v#L#ZtVai2<2|vtf`^TuuaLH;pqxC9j5C%5-`|*>65dN|C`iO7B16+2%cH@p1ti^rZdiI9wZT*MAcSGoG7sL;Fd)1Uv5cs{Tbdc4*z$Bsl4ahzNHHCWKS{sD`d75xec4t7Ut=rpw4mNkEeZxzep=egyK;uZ;s9no4|MMxi7#r2^<@8!?E|sK3!3$s#1L-0)xfWf5xOnwXn)Te}HgNBz&AGKSK1w@i{`!Vs}XpYgm<ggSB4*DA-7c4^lzeR;XQjLBhRJRj>YP}(9^U7&h?g_(2R?xi?F!;;AIA^KzMov~jOxzdLC|AgTD+JCQI@OUvFEc$c__m*JkHRU7~rFow@1U#mCe!QYwOF8SR)?1!%)RC==n<D90-<c(SA0FL(AAj3*O0>+H<=Ug<jHH4gF7+X5_o=*Qw(q;)XZ?Pwk^X&4qe#fMSrT)$WYS5J6bG{{pu(xGLh{palSK`j_AyyFx?*G9edRUz`*$#1E|JeYOHDO@qpB?vSW%aCB-E5cVCBG~vJ1vMsVQVQ4qd0QKMnO1F~EZ#0{jF@ix1|TveZ+t+vD2xri`?@(SzOCthvTYrq-+HOZvaOoM|5JQ1C6|j~4jR?El+CwBnZ@9g1j%*3*WWd<C~H+S^yd-MFjLkmN1sM#+>Yf_S00r^t5#yiPszp7(=2D?$78{GWyUP(0ea?Jzq-kq%FZb=;W}ui9Sj<wtkI_d-s+)V*H)weoRRrU{ewm#}f_Q?*p^YwI6f|MJA9?OxxB$oX;Koi?TE1^SSENzL?JG2`&(LxtGTKUr|^{J#J2_DsjJ{k!<<_H#W!e7Rkpj+K|pXixh0{gG4fsqf!jpOy9eR?FD&^T+m=^t%5}7GxGe-`RQe>?<eg?%StFq|8bk2@hVCNapyLM|JwlN8*-dyurh2L=;EL%7HW$cSSoAtmV6v`N&iH{eLagMc{ZI&tCM@)OOh1ED@u$iL@eOZ{+uLGUjLJN?+)E*58cc)n%xRCHifbX-Y$>K`3mge6JOjT?iAnx9V#*c7FXsZ4^-5jAOKP_mMqBHZo<?L8Tf4{k(+7*(eYC?vt4&9XE28tzpm1_-Q>T9b`Ih_y2`8|7$WT4EX1A&D&mz8iw(Hs~oxe*Tp?d`tdAChj)zvEUU(n#81mV>`K>!X9WlQ+LZnrhY*xN?u5yZof>tnyL|ow<@0^^)NNF+yu(w?D|eo>(PT$EwP-wk#hE08K<I%Xqpa7|`mqdxwV}p-%67j;(&o>+@|py8_pM>CwpdzX8%4X^dgn?p#<hD72Dva9p)-qqXKM84h+}t_S>&ZSZMN|`-5cOlIal2hN_Ianw=^ie6V6adAF^p^?9%h=J{0NO#NSzxqsa~~aYQbE!QJSubx7mo(oVK4=S9AKXm{41gF5pC`EvX_th?;9cjT9b1<a31w%__C+G_Oa4mgU7qA3ST$df4^_x^d9Ld|%#=g-9VzkKyP&=IW<S@8sFZYzIF-fuPHuFtW!8_^W#NF4dx^gwcm5;T`+s2oow=5wuzS5*TVUN>CCvVzf6Q>KkoJN(nv+k7`d#ihILx`}-+vXN8gmobK(b#?QYn``y1IKshiYrm74LXLYlA0KOJ_R=XEdZO@a?U`R2$IHq^Na+S39$h^^ds=_A-z9!!8?@$C$t=FAhk=>RV6xfy4Q&LrkC)h|xOaK}`qp)xd)BM*ZtL4ZCn(r=VHYOw9+UTWqOaOd!kpCk{1M`2>v&uF_O0f1v?r@hJIYksmj2n!Y5C`^DX5X?SUb;J(}ZdFhrcGp`{I-&Jz%?~4pwf|c2sf7EGeo@J7FG^T)^&sQ5cczA0QziF~8p`lx1Ie%anX{eC3iK*T=uCbT#+^LE_#{zj?Est4Z)y`*wp{>R)aRkAB<Zw8+QQc@t)DOJ<nn)Z>jV8l8#inF)YhKMQs#npC|yb@i^xHrLS-Y6|>#)?Bl`Ef(iAq)7OjMCgFZ7?Om^o1$iLgd5D)2y1k7)-3JL%l_hN)z_^_IKXl;hOH5ZAk1E<u;AN3Q&EZMeAZi&Jal0dE>hm;aXU!9#RD#`ZB-~bL5SFy5NU2Kfcwz(rXe7iY9c$UOf9mt#e3_Mn}_hUi&b<aWh(0ANhcl#;W9ZZCTT`y?SY{FZ*L(mEHx>syp+nX@?<AGefri9rZrF1*pR434LqTOZ_V8C(8x+W^}pA@IW_xFu#9HIPMUGDzRnyeN>FARa=mYi$erW`rS{#<&FtS^53!=39r1pz@Q&1DgeS{iWDBIbXoSUa)((lJ*&^44-ti+|FPpQ8ZC43e%{6yexlJb}{p6~|ab+s1v=<hKW_X3-L8C-a<-DTOzZa~?Ep}a>wi=hG6)L*1cjH=G{x^DJ<K<^sW<iga_NB^V7Vh}PAg2k*sidLY-82J>?Rmpe;8cP+Y^W@wtDbZxUq3rEGfuI)d~VsbVA3B+Gs-2Zie|9V&uAq@ao#BB(4uOdIpFTufht?NiceOPlB=02EAtH~AzIv$$Xi>-c99+?qHabGOvBonNwtCG{M<ZEiv-UY1jERLUmUS<I*d6jOU4jV90|s31BI*sR|(6|;WL@T8|J`|gC2NJ<hJ)`D~Z)(hC|W1g?h}*9Ad@NQH5lRRFsH=jWLmudvshcWDADdvx4AgN>p>MLC!o?c!p(!a+TQe#WzEjpe67l?@M_-ZWUdntA?AV^rl3j9o$g4saR?5O|*oKe%(5OXxB_QzH({dUF#*Jl`BJ{BKYTOtyKbsot-pM*wH5fOx$GA%VKjiEZ5nLue&+ZJFawd-P>c&n3kf(qKB4bI!IknIEN8oqDM<I(TO{|F|L!<f~U{zYH})hd;R-x6-pXI!{STE)Q>+N<X7Ur_}9085I3U*VY{K9q<iZAs0WmKOffV97o~mt_RyUXL>=d11L{QTIdsz@HmAM9m!8X#)HTjpo<0V;(<ODs-h`zr#h~j+G+rnFs>YS)9yO9bT5`Ke{eIn}>Hpu%R>m9ER3ZpYzU_!s_UE1a;L+pXyoOx2WYF8`&E;R+d)G~D^F~71{C&^A5ki9aLC5x2obuvQ-2GEt&qMZ?qE>ZcKUj--{R8&ff7Be{*gtKj*1x#Sl_+D|AgF%Uu-H#l!%5$Mapcj}Df!1#U^Sj465$w@8f}9R=sN!09!udG9=632_+#;w+-1`caNJJ#pGjgd8og(tSU+moQ+!D8H{_T*Ahw@;lPyebfKkO?7=B8-k}t<kyX*ILM&yl+XI%x`p-z81MSY}f)U&(oX-TDNoO$a!n=e*Kbz_K-FKTpMJ;3<q3a?*YU<_;M`{Xp1xMaO}*u$wyaL|ic*gpyK!<rbUPqH+|SnUiR#^a<;&>4G4oFr#{@-lqwte;PDX`MfHRc_99MJCu&^Ox>b&(fpy{;!?ZzqGi9GMGq7feC?6_Cl}YyUmZ;)3AP%!>a_ON?Vi6*FhwjX^A&uTBv71ZZ`Snr3rlLg>q{v8d8r&CLstHSvKlzIGe4%OAf?cg~X%ByM20<|3wH9>fTnu(LV&``Rf8njW^S`GT;9H%dqLzOL6C7LG->G?_(sE`2F*>GvVzQCL&Py5Y6l|W}i7F)_Sl}&J$?TZBfLjHXBwZj0?pa<Gmt;$Kmt{4VLFNMU!asl_ZJlbD*6B5}>xZq*kKa6Zg{5_IvVvUztJPU)zT&s<FeL-$>Z_)Fha$9~CM!ulL%BKD$iQGSWg9;ng@v{=e#*5QxBk@YG^6e$=OLe!m7V!~J7R*7@r~C1O6A`eWC2Mbdnll`FSFVgV%RuO7<O3L(`l(S;HdB#Q#Vj4KP3YPLIFJ=BV`kID?uCx77h>dvdQKD?bnJ6vDpm*q1jG&|Ol?$`bcee#A<AMlUWMhTbjhp|P@@Yc*ehOf3M*J;S)P101$x_T3o{j{72YG{X(kd|vQLbYvslpc;&z0TLoEVD+_Jtsz_f-@3vqo4Jzh_E}qLvl(2ItKv^izMM|NhE<H15e{lXmw>po%?y0)-n~$(T(?gD>=PM5|UjaQ+DN11rsY)Rkfj?X;WP`y-w|PeQIn~gXWIEj*iL?d{H-7f`%PFo8ERu^{sYH+a}~pZjYbY<45P)dlcbFKO#k0jjHV4HG8eF59VByn=$-z|6j}f@dxaW+kLfaGGs$+nXRLF5PiKf)J#A3u4nx&(mi(<)0mv+?0qh6#s$-+uY1y3R`TLU_=9`98!XA_j-)e#(i)Rm#UQFZn1kTyCjHdUtcQpR43`XY<3=;pAFX6;)gLbLjiaMGms_Pu$As4N+0+A~6G<D}SUXkDd`c*sCRwCAL%x8Q?fCV*d9SRJ{idR4m#$;l{U)gXWgXh?>}Zlyx*V19cJcl6tQ;-k?-M2ad`^2$h;5YnDCNmhl>1pub({i#NN#~^On$C($;Q12wZDnpB!=O%wq?_4S7LQolg|IzG8p0=W=vy!em?)R=ng;R(~9GN&ungerwmZ+7yonZWTn#?*Ua<nOJhxCnNAd6A8W~ce_MU9_xGhGIEzsHxbsE6)rpRW#jDdVDYQ<tl{$V4+IQaEXG+n0(--u)>(;gQ*?C7P(_FT%8hU#k@jm9!r0zJ8F8YebXwLnt@!0j_*ArboUn^hsb(p^Kl~#uxG_ARJH$eyzN^>_<mWe*6+g}%!LUF;2vYttIc`mDLY@)#~V69v>(D&`LUv84(RrB2SZ8myNB5K|4ID?9s)#@Cu%GYWm9QoM42D?fZ-t+vXE3xw(<*(~<a(+-k)etXi?_Z3O=?Fp^H76{FuReykCLG9porsQ-t{dKc|3%lHbBm_4qYQ1^B8cr1FC9A)R(HEt(`FeamKh~AL`6l4(`Ee2$E<G4LFF?oE!}g+iAHVZNilQX)5Ij|?%2{){Z~I;{tmwT7Ww%4mrafHt|y%&IW>PcFe2aJS+~=>Vy8BdJq;JIfccvfOc69VZ8u|EH?2r>s$x{Eo>}EFkUvz~MdK(z4tHsLK&Pc7LJg2TkUJGv^u|*nEXC6f?iGQ-bDmVCQ8J^m3oiZp8yp>EtxA_i4rGQXp|)w?-t99esO}Yu!|I32`A6Qjy?)*wUcpO_!yC_q?D$IRUixNvrx~=Rktlk4+V-^~F9faqD8hVCc@AwlNWrlfM7mg|e3qqiyQN8I0cOTT*+E~oYs>9NgESy)=?!UC?_&J8Bu|C*l!o55q^9ZT&bE|^w$W1QB&H>bzS}gme%sx8!Gz6%azb&=k1RTE{udP~P5#rwcaMJ?-NNETZLnX7B$J0}KWfbh2wd@bD<(;UD2zFO5K8kYRVlbhHC+-LL^?hb97fET`z&3&XlpC}1HVahG|z~3+o6Z0Vts}>rnM#9{%yodSyC>rYpkTt9n50=b}uIJAKgp6?@N-Li{yh;(o$P$Z{JZLkAFVi{<R-YCaTw;*)tZR^&xCbG^!`2T{QHSi=?iOo@KlLT-T?MT{#Jd_*!VOoA}LdmF{wGnI)rxI<fe{esO8hk>}|e@Ac*O9x(p*HdxU7vMMx7t=}N(p5NhjS*Tf#&0*EVdWAH<Cb03Cml*xFKk{iv_M1MJ!PKgBd7GuT6R9{iZxXFL*Tta2(yF28Q=v6E%&93VY0%o3yIJyNdSYuia&;{`%5{}f*G;WixqHo11gP>uscJl~+z(4*npCCjeLX%01bf8wbRTS6(|Y@-Gw|@bl+%36Aga$(u8ruY4&jS_J>^!_S`y;tcQVrfBqen%VuaeMn>5x=XqGmOa@Z-0L@lL5MIq~O<7)Xxf%S!4-#o1MjPvnPQp$Gfr^0GBtD;W|YTkZ#Vb6~Hy`@E?qb>(&9CO`L(kO~f{7#2W`r1>Bhi$QQHolJB7@FSCH+hP@%xF>_4vTR0mD3bXUu#}rG%l{i{P6qJe^|D?*}7}tc&pC=I<I{+X1cI+t!QLXj<vk4N1=iT?sgQi)TdAFBYoVmGMCNazSKE1tRs5D5#+Z1Ji*EqYFy4;ve0R^C`kxd=;K{7LQQWgO(jwq&;{OJ)GrT8b%x4=tYD7Ei{5s2jZ^*;bU`ppE0Coo!`2Dg)g;7{KhSG?ag)!{`Az=L(Da^=tWrgjktaqI5+AZl{jEg-SRjo2B|%gLMSs4@7J&_f$pT7*f<lAzkFR`*A}VWsbML1eFo^8;gORTXM6kCI=vQ5u)$2c3u;Qh7N)M&%spCh2L)zXiFKDk8HFR1#LhXdMG*UqC;&jJCtlT|os!1gq<rV7Xa{kDjd7RvdzXIgCy~&G1sF(V(zu6v=MDzb|H&xaDkc3A4IDkxsKFg^|G%(7@k2`JAb=A%;J8d`GSu{CLAqkdpc3W(snnB{XOSS1_N@a|~6a+L;N`{>%`)oUzP!F9jrRBP>eT=`2xzg$vLgmudUwvvE-DORs7&s)SKk52r+k3QcsPv{Ie5Tl6RAh9}cxsh+gzn9h%;R1AX@0oIF8LBK$flb_bzj0K(Lep6xaiIY?Hu4*Is0`bIitt#dkdpc>90fAl1GU>B4pH8=NJobN5(MY#`3IU6(J}eJbxXlI~m=2!3e{-67BOM1!V0{byI0w^7T|t3wV=L^p9<0&K`Rb5VNMkwNeOLREcCw=-lf~zmGd`Auj~+J+?I0C@C|n93jy$8_(vQv3A}Xm}E+D{pj;4omMB--^KnoIH&5klE=1Zr|Wu_60$lp4y*Za-66f%WIU&oV#j7=r0uG6;WLS++~{p=o?O;@;;OW?UQZ^wLp8`=cAeXeLRy;EzGo8t|4;Xa-j8pfen|u!FV9B}w%*N^(aFI-YV@fkITKRq@mi5G7NExIZ`tBCgzELafmG8;HiYDg{<&!mI}>!wk+d+Ux$i|iprUWh9C$TrFLPz?Uhf7+T16#zES|`sBnpIuMSgL4DSXdL@YU~~6aJjTzLNX*tPc}%o$6Ml1$lO?l~*_uIv;n(Lr7^bwYsIO)kM={K=l1#2$ifD?MK&Ix>>GzyXhXC%NBN;_PI8hH}7Q^Wm4%UT(u_?UF%K_wtCQ+Iulul%$$vW()+9L?qV)&O->OBp+N3WNbTw5aEe0YShf?K_<HG9R8J}vykiebyE<P^`K)a!a3K#O5>tJ&`%;^&R|Kr4Rs0VG=EUWow5F3$dZ34$C|sK5Kvd?#^Hj;-aZ(G@QAxI&#P!5ttGzdx4}a!|!KQ_R?e2Ms&W2GBl?^9&<4%>X>#A((a%v;LU~*+Q@7U)_MvbjnO!e<Bn_zjxY_;DNINXK=&2tZCzS3->pGd4~n>4;98#xG_HzTceF==k*`Ff(~>ot3ahkCZ#I%DO33Ki3dsE@BY-lZVx)bD}=tcm7UuvyWZFjXxtz3HpLMZx27U)Rl>K4)DV^@wK_l%7z2yy$B@#Zf&T%j0v}T1PuqOOGN6IXaX{G0dqtH6e>_eISvA^6pmw6nLU_^*?&m^UuVJO5>5TDUEpO;86n;Tp+g@m2XBOzmgqYOX9edJ}G~0)eCQHOYx-XiM=bCNR`~>$#F@wLenLQkWXCj`B@7;tt*&^B3@zW*?%dXUSsNv=H&U}4?SLTHansADf;UpD6!+GW%t*uncu`hM>4le`Swo{zTc(exD>}b9%3a^L&9qFZez4lu~SZT&*y5(%-c^`BVj$Ju`RYc*Vz0%Ipf==y6PKTOVqvSMP~D(R!45N)Wq%8?e*uN6fdX49l={=PVdF$B*_Ui1PFWW_=ahrs{1beblB?kPh4818|_c2;qTJAXL}Bp9c(@deltFe`0wd)C+&aKwXeq)$wP+tJTBEys9U&vcBjr`?Y&L<ea~)(UuWUI>!|5(*Q}|_+_324z0R`jK9!YcD&e1<@jn$gk?Q83zX@wPH>h_JWbya67$r}AJ2#0qanfU$o&<ICMz({r&T(VAsjtc68Z$(~wDqk>!#Q)~8SkP){;#qCKE(^f4K~3q70;?qdW6hRiuCGh(e$MVY|8VKFFzUL-|g1y>W+?@$ZJMgT0Ej`)`wu&?A8n#Y6%L6k-NO4OUlWge}A&0-n~-mwB<jNcdnDbgb5QrK1;?3cY!ljQE20D+Y>rr?q3}3O{<yoePuY##|tM;^`SFFSvH7I7%aQiX!`vA|61pm;P5lg%sJ;Is}xneEe%0IP1L77X=sx)ExRghrt@k{RKq<i`Wy6f;=N6iai)>fv*k3W!Zam9%`Ita6Z2ZzldC!l&_lTHlclmDc6UhJd%u@<gvECJyfo)vF35eq&E(Og@BZKBXTt5TR0WeH((Q$zidJt87x%Hl9uK^91+TM@)tvN1*KYkib@=}j>Q6cGf3RgFXf<12D*HJ4dHwTkq}264vS+6n=cBz3T_@A;__KQ-54xi6p|@^|(X{k8JHw=cQ&apue6wEDbWSam@>{PWzdR6*UH7~0&DhPUv;sY?SbS@JW=z-i^(CS46wUhHJL}1;k@(Y|n^S117uvxsy|ndAR>PH_(+HXw65vv1{ej03`>I^e9`T@+9nvuy$MbEy>0-Sca)@!$y0W7RS$V>xWyJFpNSDql)9LSPdW*%BO+uti6HJ>4_1KA;$!wz+gX(czvObysl_L-mWYFW4c;Tws6n^a5Z*DW*aqzl#+tc^Iy&Qh7a6FmmJttyVF!sgRN=cB-aqZ?*&V?D_)9UFuYNq+DLumTnG3k)9?SVdDF@}e$-cMQAcQxm28`H6Sp0W^0dQL8N)WwUal`^_?9Jh7N!$`CpI^;H;Dkk30cWBnEy*J8c?U;~)(^O&~)9y65`jz2X-KkTE_vP{KVmvp$JDc0uqteq%_D4wLz1VTF;va=cu6tRSx2I`kuU2`_HEhos#o??iMPjCpcO|SuZglX<du&Nii)U5TzHYp|`F$xQ*+kkNX`j6Glu74X!(zMgZAuqeb*hFTk>#yTUML5VHR(S**Y%ZL*RFMqw7vb<wcOP40g1Kg`9W<Q@#1HvPHrB1Sp!kTEPeTP(u+9K9@8?@JR>oJw88B;nwrOq-u0TT*oK~s7p8dOtjfueoI|E!E-p>#*EP;f+Z6WCQLH?N=FjI{_V%FSL^S-|Fi1v+o?n&b+g}p$>&FAfPTzi|LfDq1x4i9j+oNrdJElZ+;z~l!$>+uFF%yKS_OcvoxlG%QN}ZEMDl(S!kdt8;-mub|cK22jG*ofXch6}P^7Glzq#N<qH<g!j!a;22Dj7;TEz>KjLbdKEm=q!6agZ`0+(kE+v4q+f&n-T!byPifB{2nA_q)F9&wX(WY9dl4wy9~RdQ7%3Q_S(BIqzPH>llw7T;rycZaQ7$?Nxfyv>vV4xbI8PpE|B1ef1Y9nsX<Ax1H;G;Bxq%nnu@zVxq*xeJ6|rO#1nHO&dk}PZ)Un9&0?g?J?$4u59AXuPOK8$}mD^^6eIc%jWQ<cdgT;I%T&_^Id2>MK<}-nSI8^#GWT^BJ6d>_0y=E?<@(#>8*(DY{Vw)jEXi=Rh_VTeV4UpT<yOO(#1&yVy(@~W$({g+AUXvbIe(1XwLl4<BrlvJ;<X5yIm%c?T|ax;L+o;`!lGt!g2d!<fuweQg@Z;?Mco#J6c*}M~&${<4b7kws!3)7Re)RIO5jZYMP4G(o>lvlSQ)v!`F#0<U11wZ5H9A#?vZ2=4E0<=$bJPU+=%KNBespAA9`zJblsby(jF)8eWw+=@Q59YkJFDCD~|o`04lazdQ2F*O`$R3nn8=etyod_5AvVDEH@!&ZpP0s^ZQOM25RVRAstL?DwAe73~u`N^(+;48)=&dp_vmgilT9&)!qEc}yn8;$ouvJITXfySi;{gdLoTAfR##npS}F11C9)u<~*qSpa6tV==Z$#AoLCme9_0bfENw7}og{N@Y+xM?6f941HQzGYE%H2~QI0hSf45>t)7PL!CG0-6xFW6bZ2w9I9CZEsLf?ikfO7pPr2CoX$4;f{s8`s7;}@#htAs5sy*kraEQqJw2$Sc~V=xA?o$vRsSoAZ=)2J(%;_wA8)>Y`q`&O#4J?5F(6d(m#e^pBu@Otdo-XmC@u80XLjAwb!(&2Hp!m$_<oZsw);=pUF~Cx*bqWVx>M9kYxKR#YMJw4ImOAsXhfvqdJywcP>|grp9%@8h$GBKUR!K4?DgR|2}V1!x(C0CPEFgUaghDhv?p&{OJ{T{)+8sBsXvtvchY8B_mX}b5gG9u+ouI3G^!+05*-98phCO!uN11LmuaT)yL5r(?$5jEJGE0M;pqk{UM}*C%`qC?_}=_%^ZG&Oe;<6yz2fcD<><ES3qXtLL{YRxEGIP}d0LSRYNbpSf{L(AFV&>_YmCb~d(zT$U{I1Z(0L{7hAd(&l^5##N8X`5+Fq@caX-=cx#xIxx>XdKq}Q;2Q2Ety>QB<KqsUovUb21TNbm7AZ1d~i(2mh-UR<|tNm=nXw|kmRWXNVT?kSH%;!epE9sWORLr!`bf_xefY-XF;>GahR^pCu&5?>70Oxm?5dEf1)?>bbIsyf*F39kk>hm)cGf3Ng^W7Ef_{pHL<v&xUBvvT@y`p4}a^f|Bd_VMtk?_GXRY$807ULS*hXo&Vo=kUvInEHEVy`7D|zUxVFRNJJtV$ZcLJK?V>OqF0$?n;*{4_gG8HlLYP*q7f;D5?D}(sKs;ZR!J~Q#N<$2l5g<xxxJRr+e-D54L^^U$*}g_6vKr?^-fU$mQcq$|~mdb@U><sZ+9bubFegja8@T=fbCY#BI~qt}E>p<9mPAifzZSvWp20X(#0|ZXC6G6}4XH#}g^imY*4{jK(Yc^*d>u9}U`f=&6dvZ+AL=A)C8aZbfA5Zgo0CS4lD+7^<I4$|aTSXPxmBCg`mTwK9yo4w^|Ogf-ORBG7m0wauwi8%y0{&T3aM&YR^oXmQd_o|4yD9Xie;S$Btc)%(@wU7pJPs%yQr)kVQxQAauLJJGl)tJ3*t@doM5a;V9vss~Xya`9)GlK$Oi&Q>ai?jiS#nSR@RPeA@Qde1p!(IuAAT~;`utzr|{wFP&2(aIAg(|OIXzO2?Qpk}S6(%M~@ez=YwbED^t$Lm{0=7!89>@DHb#jiFmI5f58+c3h?aMMj#?bdyeZmJ_#-p#%i(u~gK{gaB~Nh1y?9SL!GBYJY#(ULTGUESMgaEN@jICEB=2^uLbn<wHd-lZ+sXo^SdxCD2m7VAga{%mVm6V_@A?Vi);gt68g#T{Ih*3#QqTR81WS!Z$9>EX!MEN`XcYH0Gs`%%P8Ze*(_vnmrl_LpFl?J_Q?Njrs>yk1*vsb0m%`%?CN88C{ao8F1<vr{HLpPjJ7r(CTuYDp0_2&>|iiQ0(xwb@a(W~FBqb%|1oTH+d0V%tcDhbkh$x;6gD;uq4`(%IWjvNhI?bXa)BT=>sRu<&H3ckySWF&VAJ-RC#24(xwuD2f=Ol0NwC?E6%l(>|2uzVYc#Lrv66V|m_8sfnkQlS&@ac0y#CMJQ4!=&vsJO;j_c307W0v1TN(hfxn?Q*v#m{i<C$tDnDV{{B6z+bb?m;tq?vIpSlEQ;DVUw3WA%|1bz6YiXO#u8q+l4GE-s6KN?xCrvi}BHH=AGit4uduY!&JZK$pG*a7khh0T~Z7dSqk-tBMPAbgp#ec-7JEJZimV~wZbi}xy)_TW0R>smb3m>VER7!lP`0c#)tv6%SU*PAN`kwvl2_I=&?RxgIA!wOSQ5A9v9r$3jcZRt?BGEV#exK@ji$py_vx3_;w)&;#(rZs=w%sGe>Yo+4GjWjj>}}arr#Xh*VjR-i>DvHeJ02+Dxxeo(RpZwCNJ#R3lb}+9a38r*H%ah#y=?Mt3qKm=QNhEH{{L-de4F<tuM$wz2y}i4b>KaegUw52*l#zJIwbECr&T+wB6SDFrL)-IyOujns!g(Os7~^htkEw%rd)TlZSSea+MP2#N2dOwTkFjqUsPrZCglw21m`B=MNp2s>q_-uQu2{zle+9K-fO8i8N2D<8&RCyeUQ?)DW02|yX}gt*_gC%Ky4LAjf|tw!Hb@|ePQBe9<AR~l}@K*-<?r=OUrt%E%qJu3wzPcYj`LIiHkz#rfqASlrP}hE*_AU+wH|Pc!4nvadhX(&wSylRT=zdA6hrO+m{C3g;t<+V^Gu@RabKG^)%bXb&L}(szhR}tj~Vnr8?Q`DUR@8tniWvM_ADpr1h58qBAEQG;vq>oh1)hVKkMnX+iq>mqk^MoR5h<9rW4fG{;eNjeGlFSHcf_zC2Tojyt~alOX{K+ia7)v7)ZleQ!pM4UElT-C1KDbV?*1+XSl`MW_vL<@T$-nY3|x$I?2G>Ylu7r>e|A<d|A}8XYt$V|UKsYg>M9uWL?uYL2QZ-cy?3sDl07q=LUPG_A?YYbsL78mG-ENNL`5hbEfosF~ACqpb1inoM@{&SxDb5^3^NnLOQIb<Fsgy>nBE_M9=?9G<S8jVy;&z^>nHhLu*94bnwzx@n<oU|wEzCU25o95+hZQtO${UNhY<Zqu-1X{%ONbGi<PlaQKF&k(Z=*pt~c;=OQuUrJ{DX%T8WQ6qZg>e;k=?2v21_fbXf@8HRcX$wlp@tG$UNs5HYB<|^hS&oR5Ea2+pBAWQk8h%$vb+N9Zbt25ODVo1{F?k9Ot7J_R>m6i~Rf>eYeR%dPkK388EV@<2E~{L6Ftt?bb684KG&GH`3LcI@EZy{$({pWYFH$7aH&-F*CQjq;Ipf-t=RBxy#qZzSClR?CEexP@Db|9c!$O^<DI=8i9~^kZ`AxD~>$ynZtf*IYNy*F0zlp^e6n)gZUzvg&cF_`9leX7>UinGfQ-`bTp8NRX&Dd9~!-hV$qunDouU|UH`M1+8wofF(ph<#VrAhjT*4<Lov7&2}3LC9uB{U?$Lu>ih)W5FfcrCExZN{ytVp2;A4lG3GRHIX?sZ4uPfcRa9#7Pe6#9G|?M3H;9T*;?5(@<8Nv?rpjl5GPJKlJ}FldBKAv8rZBlsUkFnqyh`mQQ*VfR#6sYD{Xz^Rzp3cPYn;Jo;{CX+zp{@P~mJB%2O<_Nk9tF#T_S$@FV=8hVKG^MT!Bk~S3VBg~~DLTagYCUnjdG!;zSN-l{8jENU;xUX8nPZxmHS-|t@q=K~D#HD(*BfVC>%@`U;V{L~R&=YeV5mlWi6OD;C7lZG|8N(dDKAH=~FYbqjciK5=o!gwT*%j-g8R%2^Dg?<cs<d_r+6&9Qa|1OJYs$()n;YfH4#|OLRFH1s{ztTuVq3&m!Fbh9E$3HEl1N6giAb8_P?z;qe6ho^Wt!dq<akdHmEs>#Sf5QNL~m={HwsW>s)KAw4FM~bA+b5be>T?>x>lXml9kd_3u5Yld6JV4z;qTwnvnlLUXNXHI|cD7FJ~tNpUcxUdVXytO7x_#_xI;i8igym-^SEvDv_O4S@~_w%hcMs(yF$?lC3IEb2g$Yvvj1@dTR}GC)I07{kJ<~^Q54CtBBQ2o*z=VW9Dyh(a||&6tyqYtfybr9K`3_);g+c`neo)AjjifZPCK$iVj!8%#W@=L~;6nzHeKrPnkecM=ta8X>ZbnI4)r`D0Yh3?Dbq)xtVKL4rSK1p$I8vFz~Bk26K8tdES;*#vHF{Ub95&T@^NY5m=3EI~Bg$P4C60NtU^Ln;F_uE>#mzrRVBxp}8Y;t+YyG?RIR)K~pw(YIj*e)<JdTr(EFa)w<*@zWGy2p1IdEO6!b!Y;0*)U#5CD>w2#&Y~y`3A`T0D?$e|D9^GVXwzW1dw3l@oyAx2Eu2n4^5mlBYhaF-jz5L(5RqKgi-S=;B>mQ8Q3Q(kztGNhJhbhf>IilyTxz2OMgIrM1t*w40)9U4@qB8_e`@a==4?nm4Ui&hgvkW>g*q%vRl-|>qZo=M%IoGF~U%dFSz=w0GPA2kYruBtbg4*V<PU?YXy<3{8(;j)7Pih~(>pz_L)yy3f9y-}di9@Zi&A-vOcH>vVI~9FT?YHXOqqh+i@m`qj{i|QkC46^=*y@Z{r_l#$mF@cLt!caSNxaJ#O`eK*Hm+j3+EjL|OGfcIJWr=jdX!PcZ6PLoKaEXhBk{C|l$~UsUU)b~$&y43q0d;Mw4|giX~pC5y-tgp+ZbPUGhS^kIfEj7;TS&mb6)s673-Z%tedaidJj==6i$@fQ7C7Znj0c^JJS=VY`F1g+52dGPuEEgV9_Q<W$IYwlTf7Be|2RO>lB-D#H$yfNxpQ0MQ6TcPdK7V7M8}3`X`J|k|1=MC|W3$*zB?Nn5cp}%idtWhF^bU&*_EIqZgfthJD;-Uwd)2Jk=}a`OEP2^cO<Z=)KpKhis=G;T}+L9dTCeo4$J93YV3|zK6>4@3wX6*Am7UyAXD*5pUO1IQv~+oVuN4i^>j<4AvSUr7q=knv=gz+nO}G@ZhVhje94=9yz}o&Mh0<-EB3t`nSGh?+&$@@#0{u3#~z^XXne`yEDu2&y0KU_q(3TjWx9dnI`2mVeam&d_d%$bL-|eIng;$Sq_l;ye-^ljdUp_+sKOUro|G!icq;3^D<f-%;}>j=erADq&FF{D$_JG3xVwPQzt<JWdc-j<L<K7d+n~%U12;|a7&$iYF*-NVw<n2efRwZdi0(il{je=IiiAgjR=x9mco|fq~y`G^DjZ9S{c^!-SMi4eck)}`*RLXPYp6BS#^>8PUNrCO&N1{9=pEgv*ebQ-8QZ~U2VlG|Hl3=PGy^Cf}Gzn=~?C9J`BlEuR7q%OvQSU(-0N4o@q7pc;n|YvU6yQ*S?<O+JEI}-a7Ud-o5-|l7!8S^rKc?drG|9fR3k$>)zipxtkmQ{wREzt$4ZebbnS;x4F{?i-i)0Uowb1CMm6F1>TA%2|GaT@SzT;4tA^}6Q{3rPG)i1)Pn1TyZhSP^~N;E5|;2Q!_rb6T6~i3)t@-7hZN%dX&rS6Y&iCHTU&j4=_?mhuB7EOkux=vlWE!-mwaa%8J+C-lG0;3%#u~vXKpkly%~uDOY9p!A_e&N=x^T{<x88qQSs52)%)7Va_c<DI_7f4WLjLFUaK8v<*SdLZzs}yKJ@<bANfn?k9E-Qy*Vu*qklY8)vk6m{@c%If1_hf#pHPKN|o>I-bz+lk+}Y;?Qq7bP&a7*K4w5!Bg?oX38Qa~Yg|6*O-Ml0oUQ|rYx1iiwo|_Kl2&tG(bo0X#*^axDXd_Te>1n=^*d{i3Q?CIsvXKFhUK85U0$kh5{=?|+WPPFx8rLIK<~d=J^bEJd;Rm6v~j0vCDhX<Z!fv+Eq{;wy1yCY#Q2&s%EU#a682y4ZtDKFY6BWC--N5f6j@W+>Epw^AqUp%BCAx858h4g5c);UcXFE!r)yf|$DQ8xo|(NnIBwPGhI_G2DIwj`MH8pR;fU(&=q}0V{^oHSB6=IzBSGs=m8z4y#NC#&s%j{*BJ^x{#VI(ly!Km7(xa}4%u-X|`17C4-UgZC$5D9e<s9^Ev5mCTl9MfJ+owy*Qo=1;yRMd&UQsW3=$p|~O*F(us_0jDkA(?bw%FcNk!2pv?M)QSsEppnO4HhN#+bRj&b0h=Xb4^#3B8W}X(;%@`fRpk3KANJBuU+lBRRcHndxm&xt8}sy~FDHF4c>!POZH&DYLQI2X~1k?7iy!Z=WiHHr5L!x3^jS@x7l@jW*gxb-zEgNaMC8lMhFfOZohKXT;2!;(Ahe)4Saf1^7`(9vrnT)26*^rFMvF-(Hu3wleWbMGK=8lBQgUw0vs)CiE$UVnpoi7_Aca-`{F2d3Re__qIB%HhFtLHn4W5jLs=uk0mRFrNrFrCmr;!UmXtojGf0#a-4n1(PJ+_miz3b*EG3C6@?b!+SbKvwVSxdTIpBqqluDDMJLj2<|+~=oVj5`{3-X(5hvS+F~(-{rD;*xvNd+m-JcGBYDBTcq_pu7N4nZYlYM;S#P5D|q>G*;eQk_c6F7){T(lQH5aqwV7HuEK$HiE>R7I;{rv=QVl(mJCdpVc3e*Lqf!~1p4q||Nlw~QgxBLt*La*h_8+`e??RH>$3kUoUxjKK<uiDfxT_?6VsO5NiBD@pCAKYCiEZSxJzHOisHXo*r;%gWTF{Yq@m3rSWvEwkbqQB8hH?P+$|<!9EEt~rU6*>S$~$z{qR-VX!xp2PGzKPr2=;<S_P^NcH7t|c7stt#2Guc(>ZV=ttxvX=F({7vspHY|)HS&XdTI#}Bl<6W{WucbqKL?}j;=6$`~q?g;i)5S;AquCpew@jQ74ml^qPh}D)boUc@$wS6<{AbD4^rjTuI$99z2%Mu_yyaMu@iGvU<pOmIxnCPrY3Y$YCwH~$m$37)`^En&tHxCoXY*U`?eAi;_MuJ8=fqsS998iA!7^{P'
  b'=^Uwwh$bm&l<Cs7g^gz``IAnTR$L~&G~@H8Y4gvDtWywsdYx$d($8FGRBx@>0(L9Sh$C3b$f9pN^y??B^^tzh&EJiw-xj{_HJ>kDlP67SXE)xw@3gkw($gMS9M|oO8||vT`b29#;b)wjcB|ujAMoY<nws_d-ZhqXHnVWrIZWC1@~6|=v&i+}&o}0^O8ICY!{^Lfu`+3-ihE3nVzMO)on)b-W32Y;@2gXjuj{qC>8dwO|0((M(H&h6Eu?8`#ShONs=F0Vjr5hW?%$ntr0#3QyWlK&eLHyL)-iJu(e{(g=Qio{e|3i2i{biX%%qX1hIphA5el2kRh6jQ$^~vS#GX~1b+7gJEji-YBc9<B?Qe-cr+vF}v^{F{=_*@Iy?DLnRCrG1pT$2_c}<Rpdc5-~672a_%+IKm5b3w(rec`H^OyAWWgQJQ@uZr)_O`n_wPlywlP8?J&*MyOndzaKh98|8zGnS*tsYm`Iq`lcFEY;_{bxgT&Ew<uo;0=iG$XbDd3;xHQI8%t>UN>NYW4BqaSU2Kl8RAdr=1Ub=46WJ@dQE0w>)!7W7@e;q??q)k_cSU`J1%e2GbvWHnyLsU3QoG{Bfo`b@xFAy;e0HM>08-GL-su)#)v($1>BpBhM}OdiyFHDyHL?@w@Q0tfS0Nw>0ga9WmcZ+NAhanJLWCw;u<#vshf1%=pF?jV~FkYTBJmir+l$SZONR_r$a%;T>t(G?fkcJ97H%)y?X+m$j(Lp<Wy;Cr3hVb<R&xrKjHX(dS%Q-gdeY_uF}N&zF7o{i&;V({IT>{BU&I^yO{IB-}fgwVzj-@#n#bGfHmgD1y7`POF?Ar*+>RoZh#e7L8q^CDYn^=Ym|$T4d>s)~hdUVRfAky)A3;Ng^Mjb6Q!)Tt4~h!tT3l{V99&P-d^^rD>;12jRc{{A&K(opT?n(x%_6bf%^)Vr_g)YR?>KRXcmq33cnAIIe8!{&C-~{=P3?Y<4>9rqeyU>q(a8v&V;-Z8+20+EvB$yj0(|-LEa>t63a$o`tB?T%zqcN4pxtG{(%YJ<A3DjA9b$r?}fbC&zc+*<?m<o!rMb?)0&G&tLTYXYbbH{(Vp98o}S+xoh9lQod!c?)sF^mgy~{z2wa+`P9s|&+&fCtQ*JoRwcAt_>Bwow^PQvUDkU@j%0}}biq=pcD@7r{2$5hPyBw@{|vet{$Kn!!>*{IxnKH~{^G<k@>Z39I?iLIF<1ODE%}2--8(%fvM2vlng7W+VEcc&VPv5HThg{V+L2pAXorQ$BE><{3YyU6e}^E_R+=l}7if$AIcGP%YpEQ^d?}nLB;_oI8_C9LCd(T)B=f)hs$P`yw_o?+_sih4FaB+T1<Z7GCv3E4MxEbIO{;hRMbV+vIzDr7+D;gk>!W}962R-NWG1<JF@vfovRW0kRH%MkiOx)aza&V$MXPn&MApMAxp!<s!K^$sJMv8bVLh#H1$A_$Y`kT^Y}u+0U9EV-T)OF<qr_%g1%{FJ;G3(c>)u?5g0_F<crOtBE3M}@%P^zNn<7N|se(+>AUdt$$eBRdL-Eo4pR?z2_D%@JhN4e1srycBzj}BYEhJ?-A9g2JSc1rKtzG$i*!P_`QPBMwuvAUWFNsH-hY6&r%<f4{^Dim}C~HJU&gT@I=f;zpb-NwJ)2~`(AxtmDXr$^&1kl8eJc|A%aq*sesTZe<x}}3B-^3?=*GeqP)zZ-^xk~XZWat9@708e%x&;`!_obBQnk%o;aS%_Bj|Lon8Z2S04%|snu?--)OP(XEEwS~i4d;zUJJT6=Ad5Q=$tL*DaeUCI2QK1f5S14Y*s~fJ0%6VlS@`O7&Y*i%)L^R<S&&j0Zit{Ero=j484)cFS8S`TS?`7fIc{321Ix^k|EBb3dui~%qJoOG541TYQAkBmH4#M(L=Y4VL{aT~?ku58RLoFxZrk4}#pfKV`lL}$iI!rjH3~5Q2S#s4(s7Bsl<$UYhzOAp3`9yaxgb4SQX-(Q@wcm6P@*Hhv(~?#cDKA0MKDE1397KDOh+6?GDDfoNixDG&ot*0C$K_s%%9dxM-ydfw3D063u!^B)+sc|rs<bA>(RXer%tIujrX$^7{x>tXVYCFK^j^hpsDxHditTxw(0oZVS+nsIV3-a!rf(7?3JVlK-**?^J7$<(+LsM<6k3x0X%Rn?vEXdqP<?YwIV8L$2OBfxsGBs(Q?s`t8=U{6a_f*t6|W82KTYbdpcxcXX5{_Hg~RY@7{clqz_DsM9-n$kIAcDp1SdeGfTD(&rV(X-L=jt^?GYz!AwXIh=E9O!O%fG1!h*s_M?dE_8`}-$&q7p+as<c&5vPE(^3ZfwwmHD=ty(uhz%UVKwL1kGC|n>P{{z)I6%z(lQKZwuxm5lPX)`Fh;wi$c4%6q4_m&u-#F<L+j5a)b6=NwHwPsUL->-S<ur=88=jogNz8W9#5PlI-Nf!=GU1^Ul-4L}-5AAjKgxXLD-S2i6!42h`SHu<{<<#tYiE=SgM}FqBv*)Fjx=FXkStu!j%qTWPV@$eg-$VpqGE!K^?{qVVY{Z{lt`e(B5F1ZE*L<<wTW1*FDx-zVprRFWr;znK#WDAd3ADb!`)z$j?x`cvPHie$Ym)ekwVUVC)E1*IV(veNroG<08aVlU)A!`V5Y0myIu4sLzQt?Emgwk4OUXVpAS!3pj;ls<aLug+wuFz8j5e8VWh?ti1+K!sA-*9Z54s|&c~fo5EIRZWSa&r!dP~FTy|PUpopnSAc!Ul(U?sU1tChxQ!O!4L{&tJL13hU$R55sdp$l6SrH!qdpOPY@9?h;PMC1!PnWHnI9o;!A=JtkYfS!@HoL;WDk<Y<C2US+uYD-yIdeoL%u_~yb<HHr7}>E=ERwR#+x72sqxsTwl@)aU)2CZ-=%k}B=<5CFS-u1*OX0j1W<7MLHlWXIScjL!P~F_`-b0KOGYE(-B*Z+~(6LoT#0|@dIF9HPc+>~dUI`1T1<NHsNLRAuq*Z(KFxh~6h}x>DmBW4DX)2a)Ruhj*Ms_lFtTS5pVd3m-oD&mgo?+_`Ls%wo)d!S<!)z>3N6oNbHVKQXDSJTYDHQ9YSCFjlR!!c`m!V8fkb=Y7-AYwx(Wh0Z;&|S<PBEbuOOque^rpAj3#%=XcZ!Ychl`hJsTZ{B7__A>pKFSstEqC)>%%mxed<~*D~b<X&|`(B8H^l?qP}&I(1MxJLZ~(GT^k`w-rJHLla7*hubt(Zc&aKxG@VY(OR_rCutHmoyHzol9$)@_FxoXn&dj5$EWStD{Z$^l`K{$;B97?s-V1lDG|g*z$}+t<Oi6O;yoY`|YdH-qG#i;w4K!Ohn<<7Ag|MWeg#{Fpn926zz01uO1t~BTSSc~AlIOkM>eE)9)88g9UT^<KXYi{IsWgu{Ir!0froDJXKMLT^M3QrtRF8}@WIG9&=O^8PUe$Z+rspgxJ!SXM%_lF7#K=n2fi_T~BA}15&KW>$gsd?vboZBI0`B7oV+a<dfYhRt-J(K80boIc$PmaVQibFhAW+!%L~26}ZBp0^2tq2rtt~6<nUs)9(h&@JW2Rz%n+_(~z8b*$)@S#~1ia&s_T{&?TvKY2%wN}ToF3a{36_>1$rB{3`8r{|`MIuhaNT!HHB6!j#TCWEi!1>_D=mXfTL`ffLN|34R8i6-e6~X*<n0^G(B@+iO$AiOExV4HlL`<-<TNe{t~lZqQ8Xk_RYoW|1CZilnM$gYMJz)s3tV%jSnkPJnt05b+q#u>as)A0B|W!wXhawdeLrQ1bcAFoqz_LZ!>?aIhvwJby!Y&T<G!E`v5ZAk@`pM!-n#66PuI>Hy`F>RJ|8|9@aB@45lC}AI&+P-ra49S%*#tiiEhqRN|1*kA;*c!6Kd4;P4sHp&XS&Rn4)HD0%D1vTIgtgkJe<ljRh7EjySbcP*ryF99CExRJ#g-!x*5nnk>?>O==cFALj1MB>Kw?Ncp&PolSX8dc_}CLDKaP2ITa~QU*!dLury5gVS+dT)WC1ZW|*{)B&n&frE!2wrXS=sBB(vNS6KIS@mz+SrDPebt4zTQ$?XMCdJzr&RvC31yQ83E6#W-BMJ1y?@21rtxXoSo=mecW~yPpObG+V&!$g(T>=Ovt>Nl;P1i{goh4Y$ZB$Edn(D8s1r5WQgqjgb*$ti#kejJ@E^|&uXF}yncEU_pILoSxNG&$%%*Cm#`Bl?g_x&e6I$j#-J?+S<F@jJ1J!=!?s=h5Ki)`d1%8)5!xoZT&Gep7f=okxCBS5|LWq0o%x#(72)+p$zXg7ndm2~#uC=Ym32sR9YB&Da~D8iH#iX-xs9nw}TH5$NB7nWpD&=mwU6sNvmG%*ba)jQ_vMy;}fu~LFER1zXEu$d<qDa6P~qFP#0BBoanr_MN&l;KARoX=5ajpkx8rjTcyx^njLUE6@VA-YwVaw4-cnF@_5m(XtPP9hRTStevH4NX&0!C=g=<V85u#wU`CnmTsXjtOC6j!59ERU{-<4hXo06N&`RZgQ#`rHCkK3K|MRgrykBp->SHyCoT<$K5QQt9#C;Ms?m41XM^YT|97BDL1{eDQPG=ZncS!YYw@<*oQaB=tU~URGi2vGH@a(f{o&DIqw@p>nL-4iVR~D@v3#{=Uz$a3F8Y&PVE}S#LZJeDrQbDv!h^?!X2H2RqK1QrE#jSIi;6=m6ze`(boxm!p6pwW1|inJilJPynLHa!}bwmeRN#Yesp?xv=&wQx^h;xW0|zZlWh3nMqyDTgv^04mmaOOvBhQ<88&>i(c|MH%NZf{?B~DFT^a)Xr10<j9Pz96t&HnkU;b>)C1AHLdy(`mgmmpW#P5B3pLl;pbAjmJnwJ={QJp1u-`w_udyo%`6l~<ZS>|U+q*fB6PfFOD#VLx<nN}XQGjj^heJ^BD5W`hUjVf2|CXdd&l)0<XBfK%ymjzb86ZBG*nE`~an#;f9_dc%Jia{<y08Z@W++hihlYWo$f#2e#y_~;n9(2zHwB*m@R$tjVa8B><hLl-UeU3O9Rf4Mj7GMgDW@#dnFL{6poXu!E+`f}K^DDhjZZt(t7{MTD*s>Y^G=4UELCubdJ}ZtuQXM+p?wCb1lzrfP*<fY+A(9fJl9s_o{jV}u>&<%Co$-qt9kLjT3kR?F>sZ2b<@9x8@|3Ksq7<u;n<%ZMsMXT2*7x492}jJ=)>T$^>FeMr^T+MSuQpKjy3<>9m0x9kHCU;)w@Ko~xv{jR^x@Am;pNhYyIZh;ieaHjG3RJ<DhimVf)iAPQUys>`#j~FBHU=ZC+B?Dv!rab*Ho-Zk<vveC<;VgrKa*`bO;i1eE8eLZ-%zZ?nXa9KS!LVbwX0k>EhAC<tIATnr))Gif(POfQzK-yRHVZ5(=>7IHzJ5Z&r328@ohC=~@Y_>8ftZ#+H^&7RkD-Mu>{(v{;)W4Q9Bp8(}OKlZ0)$YVNv>>9ef5H|x-$IYdiFHMDWtq~v(=mW+Wk$znljB8;dxKmxG*7<Q8#+8vvEde)GxRU0ttd+UoZNx{&a%UPSi+RYT9B?}Es>{yJLfrT_Vd2&S5b40nSb4O1)4z^iRD#pq(&{43mlwP`dI5#1V4a*V8IP&JBQ*)aJun)8XwZz11OD9qXO0EVfn7)(RYKFu_T7)j{>89?6)W*7OgMqf$ZIGnmY(?TnM9*$UZsDeDFyR|w>T05(xQNYt?TQ`NdD<8*Cv`bSB@i@{L?W^fyso|8CWn5=@@%wEh9Px$VWrDjTM{L2x$Kvx-~3K}XITSmn2R%4LVzm4UkdErmqFp{C(dY?HqaDUi554FN*mPs_j8U8kumM$M2`0d@~L?(6cIFjzc?EK@#j3vj0tjw&EFD2vQ63&Y~?td^Xt*XJwkdnI{`{;SEv-p8WgC3)t=w3wdwJtIN9YH$C$74<n&Gemz!34%6EHq^~kyocRf3pb;G0c*FXEZ{iRj+XpNsKI`unoyO7blZ+n2O6h#sDwDeM(qN-`4VhCcYqN<{WVhmu6P-mPEUa9)&9<e7vFi8ba6eM0H{jj1M_d|+;$cdo{wbKBpB8DL^hWg}I84SOt*XK<>t#|SG=eg`{;@H|MDyk>7q(oF#3pMWg{aqR7-!DGPzq<pZ>u4hZ0Yg3}NNGwS<BIBJ6_A*;OhGiEPUbKHK}k$hlN40Z1rt$BL{ij1K|&Qv1s<~#$n2V2s&O)sHhU&I2Tlsc0~<Vi9(S(Rbls}K77cI3Jz~OghA|LEEQd?<Cp7W72~`Zi(%53vyb|3_^(ONrVdoMx#=h6<N|SY$e7&XT-gD-6DJsxX(W*W;A9VGr(D>ZI&X-3;@e>trx-&H;Xx3TLw)4LWuV1$}Z4G*Q;+4JXYoT~1Jn0v#xanL$T<0a-w2AK0CZBFQiNBONx@=(c8Xh0NeotSC-(Cf>u8!nmX*4k>O7jrvXu5c57COmhA;HWw`t3X9Y8ks_Fqs;rH=QR`Oe{gEB`M;6^Zh>c{~z*;ANBro)#t8XHi9ZSZ}--<9%R)^-&s<Wxc~6weZl8kq?1AZUl_-WTBS!F!((YNJRM=%Isde#sab1LkMZoo=RwJ^=Yr!_?#au$x$POH)Evs<oL<*>&n%zvF!5g2>a7;PjLNV4U+Et9F1o$uVLYsqX;GP98r9&|mVVOT|HY)-<Eg<riw@2t9s0dBa(6h(YQ`R9WRQXR-R{ulbT7B;&tEyD2_%puU%d!HaMzG<*#|YzK=vL-8xuUZY>0F^1md%`R<014x13ucP|ar4;|rvk+q)H8y9T$E8@mt0f)pej^^{HWHcxR)ST>mKg*~1eeW~S3iMMdG$?VA<^A7vtYv0E(ZR)b@+|zITLc7IqzNPMuZm&)Zdt>ywE&EO-5p?H>grQCy<sbYOUC-NcQyhO4dOy@1pqCKmwPzAcaylK;Jz|**dS-<(5O-ZMb;UK;Tq(;Sp`wVSlP6>P@m%NiwgPXyeqY&OYolAUU9PLG4A)QoK;H9i`#Jy58yHL1y&ld+4m)z_gwBCCh_b!zgR0PY7e{CI-{5H@#~;QMLT^P!Zg_Q#)(TCz&6vn6COMWtV<&12rjKmxrhki*@D!86Px$}b*S!6sy<br0jZce0oFo5c^68!H)al<-$Bqj>PX{ue<yc<+#8N8rVe%bv3F5lDiqgNDbNiJ1t^aS^+uHxlm^Pe?l3Q+jd(fZFDs9r=XDgc9m3~_8QVF+DVI9}EvXQ?5<9KFB>LN)p6DC}vv-*aRkf2U*QPeST&fAAc+hXHS*M}b!Grn`3{>zAX=e($AvQ{6L<f*X3>WURrAz$P7ValYK;dmki(f(c|K}-54wwHCXkBq?O<BbXK9R$b6`n43Ndg(kb2`4|JuU?&gskD4tl9Pv&Z`ZFeLUr}enW>Z|LO64TP>}UZLGG*GW-**~_&A5R?*}XQPL)9YTfo~e+Vu2J&=dKZ_a0|ssg-4~-Hi7QdRjT#rSHjYgH(m1VO4zlw`Q$<+m=nG%H=B*QVv=z6k@MP`qqIFSHt2e&_AY3dH$EKdu#m1Gx&D*C-sg__f3p?G1KouvvWGNZ)wfWI@I+#2{l_1UbzJ{er~N_>Vpvf%OJmM$~vz%jn)3vI98Dt=&MM<2keZw1#C8{DDn}qnrW%gISJH}Ids~b?$mm*x|!^p+q-n>1yHDy`0TUz`?|-^rK;DBsnU{D^q=|LFh#MxlS&-Lo&0s4nobXzjxs&5HzD~|q~$^=B;Q)w#y=J9K6xaCByN>yjV4tj+6oX0cXY%FI&n*fjnN~tNv~HBQ7A!~9`eO0*B6vq{8B<aC0{h<$aHZjg3&uQ*T$Pc{lCYKeYb&ou;k_bFD~b8KC5)QCf(dmc}P*0cV{s#hlARGAM@?H+xN}HOV{%RzvmQ*ef(=LJW>jg%Y94r-c-y_7Nt9P$$84qmb}=%kF>R(w`5i`FVr)DlUu{r4o#CJAKDZ6lhpG2PvrsGI1-Nfz{nXUV=MamxAZ3K8#7bi%tB{J&$Mwps7gN0*N_>1F2~UZX8ss?p>bmcCd~+ePsP0z85-aGop0?)6KQkrq`&jG7crxYoZFUL!yE~&Atp&6Mu|NXr#>YKE_9jpB`6_9)4tubttmt`7EK(U#<JRJhB13+zrcr%#{T^dI?KSkGVF7AGyYFR94b{rqT=1Q?OJ+H=C{56bA0?y2Qei`pg$~xFOyk6(eT|(`r*3YQT%x5SGUQQc%4boUB7idB6nMe=Y=j5si5^VG%k$G3pVZ-DA4fJO3=F4%-d7l!{^s&fmF_h$1p?Hj`H845Vnp*_9pWW0uB%hPVYXF&~2lVx>HpsQKN?mDQxmcN#hmJpRJ>&*^?Ae!1Pi!aiLQ5ZFiej#hdDc`zcvUuZ;4uKD2B~k}dmtVv%-%B55INK0Zu7E1T7q3kI^z{XJ~QPR{xqum-J#N$OY6KgUNbUjPRub7Sr6IGidy?N}jGIm%>)kr-n!GCaemkMz~hF*aOk8Ai1$58Gj*tTxIuuCpc$Vu*|pd@~q`j`#j}zS5fC&pX#fA~6-7tg3Y3Fq%URS>J6IHT4}urBsl<(gAj(J`aT)hwrYM%(5F+D5<9BZ$E77!S{T;_YI1v#u~n?H<alWW%9^pJM6q_b(4yIC+EA)gjF~-iYbmbt+Y}V3WpPC5jJ)BhasHALy6~0>gE1pQ?Z19boX}emCKg?6QSeJtjW%(yr{ylwg=A|%`ro0Z&VaCpGFv{dP;saV4n%B3MP<_nCV8OktZXMx;<5X|5||ietkM3VO7v7R#GCaC!e_|W%=&&M<9)~*I$adoFV5;CQcJiy_63Q4^5spry*(>qi(dzc~vnwN7*{^zB^ao_V3b+7V{0<EwKrl%$L>G_qj>at+Q3V(q~!vbj_a{>$Y%>qeZ*3-9ZR65M5mwh;)R6MP9_~gTSwG)K{DWl%)H+TRXfSACz#yVQig|J>VfgXpPCcOA4R-T*5I71?o*lXMzy;*GYuaSvZm#Ocs3O*x~h`HO%)1ynM}lJgU6%i!|~)R>uys)WU6YP8lOjU7So0qjmf&0SGQyl#s#`A9|IBe#5`sZ(F@;$s|viG%J_%?-m50e?A?^xGqapPH|g{`A8nW#=qc*V*T-#vnu2dQOh=Y>t7z@HoqHtRE~8ulsTUWXS>%ol~z<AUMYmrD7o7;)IJ{atYe;Ji&5zddTUwL(@ixY<O`y%u6k5AEd((!`euK6uGLyqqBTs(&vNrvM8gN{mtn8H{)Q4Cg{`j;??Pon9V*3CBo8E|Zi;26<B9)E<5n-VUvT#7?PBU`C&+k>TiUDM`3%^QZ*TCOs<}xc&5rBRoBEU(gsCdq#thw&TBKVlMjAR!>_(xI#13%^B(0X1@4xxqzH^^f5bc4)7UhsZ?jzRqGkcL1j`wC#JuE6MA~(qBBY!x`O6-cYis9>jo&5{8>+fra<FiyD{mDPn)V(nA7kafMFD%X)EGh~sZ4?tEbH?4Cbjs~@+VFKNlk4trqr@9=coo+fYAW!Ci&d#1vKl%&W){|`$C{BeDW{~(RdhD<o>_*?uq$2J&9_|A=~jg%P9!2G5<=4MP=b-3A}|W~;!<H{*ATolrG$c=;!DhK#^rf;r8uNf&O5Bb@a9wa=<;kiHN#3&QXe$kQb=K*O|__#Pj_RHp6V?;T;f8!TXI!#9r;`4ZSMC&K_yu(SsK2&ZKG(@Q!w7+#q`zV*=)qmrijc+!}|5CG!+G-D*2T$XPY<b)bPUP%+)z<Ig^@#v7|{`DRjR)yr|7vq&ZG`Pz@lO99qgAhQ3+f&rl})i=4V0v4dB)94c`k8<-i#L~Nv`jZn=O5)XD8=@F*18(R_)RZ&RIYqM<3oBXTa4!O>LWilLNOlR{%I!DL%m}ToIe;68I9JNgXLds%ki3kf^(ziA(tx~Y04mHyyx-E(1^Q;FQVA9qpS}{t9FlpO7cnRNxSFYkE4JCPctwvs+x+3RHe{UMr3u7mO(bij4)q1%?+3d(l$q<A&KCYN-Us*yT4rqP29+3n;R@0?zY>BKUbe?3hY4qOB3iZ5CqRl+Mkj{4%;1ftmv`B=5s9mb7jnK`7LjIZQOlHp#dB!E|fuA`EORROr%EL<}BpVQtWpeiF{1_UJl1ZKuzDbMXzgq$=F{<>duAQATNtyZB_IEp?TT@wg;GT{>US&+PSy4kVt`<2pCd;AggQ0v%emjlpxdX5TLc9VP#XVg)C?YTz&4yDJE}OL2kvdHv$~jV-q{(<e)fNl)fvg#=v4n3uR=T~nr-tW3RUe_LH=ZX`{djOBhE{L)*U!Y!e1daQU$xxsB8V^Le@ZdcQEl<oLwuE?^0`Hnl{|WNXPs#-lVTKpXA9R%`QraKa@VTM%l;<sF__8ol+qMcAsnCA-b{FsyMF_rlk+lETO2v(hI8+15DWi!jXF|4J$}?VDNHg-&h5Ck;p-D_S7gkhY!K7LU#HTU;l%4*B+`nt`Ali*2_Z`rHvP_&YAFtxG0bxh$!9)3KEqP$P>+rWr)&kRk73NZj|AVkq~}4$6r_P0NlAzw&lx`m=NBv7{Nb}n=huj0BdlE3QvEX+znpBfZ<JC_$ueo2{<3!aru(&CLNJ7_-3TF!-KnMPK%+3KBG`tz+HQYJzGa*dP7aam=+w4_mfW)HpNUFm$ju~Dph*R)AD?;PT<fc|$61H&*h`rJN|e^OtW`H>p<I1Om}{IgBNR`TZg5bdX5@M8-tAmMk*eHrh)Sa>)77AHsSPGG88*gB7>rj<SvHA5H4(>ISF;_{a}Z2gsIhYt$|53(LV}QqIR0DubX6bZe?K%eQ9-6g%AOvWD%?x455SBixP_(9YJIw2u=b29C(VZ}G?E=mI_F$00IWJB`E5Jo=+3(178*@PVmdx^<ncpMCr`^$5gt&YcpYW^3@4Y*9t@tkQ{QwBjN-ex=tJS@u^ppa+@cDKiy+0PMwDIFAs~h_aDFBl)1o6?_I*RGE;U;{yhD_OXP>FHBQU<B6GyV3ii+-h$(8)|{UyRFJm*m~kjZR`;!)BZ+H-0lrb<x6>rdkF_hp(7iT0&k=26g!wNtqFI+u8T!dA7fPN#SCF0bd=NUzTi;f76WqNpR5LdDPCc*lp<kG{{~)pDNcZu$3l-NhP4$w>~BiWy3(2!eoTtS%0%bK{<`iLwUS2%TA3-45A@-@}Hr<D5+hdmUsLprnf=Xq4@hd!gA0wgPKLdir&X4l$x_l_Q}D&APOF`nYQt(^Xr957*kx!$=f}P=UV~eNQByQIO*#p1XSUTtGh4wi6rMLiPO)cDAu}{{G%PYIGD1&YpH%p}bFKT+~(>T?@qSmVADl>pnGA*$(LhAnDq;Dt1Oh_~yFd$Kh~^i=37?$<AAlxz+O~dc!VDj1Ppaa`LU&?>9~6^M<t32-L|*&ogB|IQ`CZ-<N&)PYNsHLYm-Azc|s&xI$M9amg{z!;eO;&jZekqpTkX;e3eith($OpMSlB#lPD1!TNVJJ{lt{50&&*wVf&LS0>(s)FG4pl{WL6%Fd~G;G%6h5K?0C4z;E2_DoHjR5%e;aY@$JvEfyDPx-IjzdGThEe~^XnErIWaP*F|%sCnzAJUK*k!*CAhsni%5bwad=V-M@YtWA#3)g}ovF(f^h=LnuwZ8}~7B31!>t@C+>QP$Zl7kQ%+DFddd!WjUW<IT+793Q%P|o;hyYU@`%0zo#>wPWg^QnQwaQt;eCTYsH*c`nKT61*@Or9h7M9%d2`uyomb|zLP(1XW9Y&bd;$t1}j`y+wRMDl|^Slje`Tc!tg79si}Rgmh16_7<@^4Rk_x7oc|cKntAwH*VI#=&WpDuVr0SDrdQ&U!A@ctM2PI!C%meHYntB8bEBpP6>b@iQnW#Kr{$Pq@j-1{^Z{TAVlezTflyP5yqj&w{u9y879+bZ3WZdA^>z+{X`D$TIVZkh3hrHk^5z=D2}$(3D}l*a!b6nL%LmUq>pR*7FIDB*j2q(>!tMu3GtfTSqZthvQY*D1P<f_T$Iia--mDEuM1_$^Ek>OWm+O9lF)Vkq_kkf%C>K@5}Iu*0NBDmg1Q`2q*M}$jv`{%GJ}flB2os{04hg;q<1+5Z(kc$ahm5Qszu>l74zt9BA2;Iw6%es2-aA4XPSp=lDH?V3^ZbA?MC;XnQ$fbWSZP(A3j&(lsr0al4miE{K=f81HIBM*Z<a7jVnnKNxKYRq7fVzf!IDMN&oOKhx}K)3=7^khjyFRD`jCxpkeTLk=y#-&$%(r}G!hhdZ$j$a0^bwI<!SwsQ~ce6!sPiqG`u5lwixgl+!q$}L5^%{hPTh}w)2fRyuXO&uY^L4>fJ^L@7Sj>ANz+Jew-7Jgh!?J^j<7$_P!T}1|hT8<(`7`Zu|;3yiIjg+Z{S;?-ZBC2KzWZ<hw8B8kTr6N7Mm~~CiDj>6x3gRKAWL(FDY`bJpwE+-QO$o+8HO!nu$;LrrC9D_)Nr73BsIwYeXo*asfg&Ct+;+1Pml1>%q}|O-)Fg8N*a)&(17$KYM5M`0fp4yw84={vJ&`JXE=r_GLYZH*t?Ox}zLzB;=(LtCKR;%!e{FAF9`oBvHE7je2(>lxRQOy7gpVoE>AI#EdILHe&$2D?B!-(&UIXmA`IR>E>cezR&iU!i)4{fJ9MWc%(?@pHMDLR{eKo6AY13egv;TqUiT9(o5+|px3aJP}NiSdBB^>lEo)?4^T=IuO=Fv+*NxqetK9jPVRAhK~g!lU%SDV@9ndR*^ul<mJ&7xt(mDk3F7iWrm_6_nUY>xl)+U}Rm%seEW;kh67j3Z<9>RvoZsnswgXfyu`65fWyHt8ylaqkSe$AG0VP$0w6J{jRlrHKa<5*ZqcJ&h#Ew={9iU9JgvdV?2(8N`%ce;GU#5(Fe(rm|+OuBJP&((g44D1LnKvn?F?x9<yDW=)jE(9<+|Q8fo=chn(}QeU(kB%QcAj!wjzR9u{uN<UOmxv?l($)BU9_a{8fY3D7(ga}_=2leJ!zR$7oHQQ%Q_3+Pj{q{W`{{hdJMcpuUixi94Rm;{6QVL&*YKo&gu5mJMJO9gu!4E2o=vsHd8AQdau--bh*^<MwK)4^`Ob(f9yZF(&-nQvxij?4AU9J~%?wGJ&2D1m-W;qL-lNnzpx$5Iry&L;mo8C@k#rOI1y-}q}0zMo;TelF;Xv*%eREYx}Gt5Zb53zM;xU)a(izvSWaHC@;qAZIhXhteZJz_<5R2mkkP&+QH3}TqV=zZ|`VY8N*ze_np^pv@kms-{&gklBY>(oA@cg@+wRCBi>GZqQHECv%pxH-D@R%x+<_gc#;#+516u-R-zDHQE1@g2<N``(?Nu-s!yNGX-9<cCd_gcE0LLros=8Z0Ra{Bshb)iH%FG}=qg<|x`$8CFC_uAoy}$tww_uB`EOB-r?Z0Wt(c=@K2?&HG5$r|-p%3_WP)7PHQ%K7Q4nqvI~pMMq5fp@8J-tcvaPC~62v(=t_qf;}nAc+Y1xLuD%QH;@#4>i%4qYJzzvyd#}7hUXEirm&rj6yzyIgbUJ6C!Gx*77OKT<-*vswHnaAvPSRsv7rmBW;t4t$bizLj{&Pzn#r;^?d!hIYKMx(GfD*vYF}Ik092IqmTxG&wGh-LB{eHey4RfIz{h$GU|9>f6`cXi<ypviM!V@7qHKM!cEzG*T+PNi9Sd!tAqw4@C84THn~Xn;KdjUY(gCGwq+Nr`V3k@b3f04)s7n~>cY_TxGTaYsxety>(K8>BYGfy$cj4YXc5ABo==hwJ-(7Ed>VCZ5o-RqvO2_{%JSO3x1jBZ`X&rH{?9%nL=^vBH_es>1G1T8!38a}UIYA<Fd82f47!=)#G^%&inKF*bSm~%MsViLvey@1F-lrvdMwIFSu~O~&{MF8m9}mp$wJz-OcbLmn@xZvN;Z-EWRX~`Jgb?@4h0c1e`m4716mtxC=gXhUanUM?$2MXNbTtgN4p}NMO;fOSdTWn8-wcBO8hz`G^>e?HhBBUBd){r~XB78_2#ibpLd|*qy)hzkdG&&Qeb0Z*VlJ%hnAAJ`WpvKp<tUzu7kH-InV)S=^Eb@(&j%A}H^B=yPjvKlu&j{W4E$3x%B=J_#XhEn$%>1KE37Orl_%GnFh3|`z@G!Y9{y&hiC}3xjipoHF~b>&nf1ERKNWb7D2y6a@*Yr*$gTbQo-J*t$<|%dyHKTf3w^7zYN%7jR$*F67Xh2C41#FVB~9(x*CbYjr}lPBW>{X<F6RhsR<$nWx`?@(^@#pCyV~)yCe6O-Sl-Qd28xfVuAC5v4<v*o#H|)FF`=>2dRXO_k{$JSUFGX~)he?{akPOas=F?mG-VWi-7;sd5KO%DA=}e>sM{#0?akbMI`H!+<?Y<X5l6{n_4n-Fd9@@(MM1GIPEIJ|D2S}nH4zffdDP{m{b5Gjj-C@{Ow7EsxpPvQ-J>iYV-2hySEDG%kb|e57++5fmO(9`&Qe^<>ll`stBv-W7azWh4brT23BBCiw2UIQ-Abl{QjKc!zzX?ts6x8A4kVcrPj?2#jFXkcqHtOS>v;h)F2z+bawkV9>5~oR71N;P=oApl>Sn!M{~dwG4x#Zei4=z9Dx>e@q~>d}P8VT>i3+Zk)$t7oX*8YFo52@U`sXI1$9eUd#`SyE4LW(sc&Rq1txjQ%D3WC4lp*RcBA1iO+rB}i$O<6>K?1!Kf<~enySO5KR0T|91Z7xI){5gUgtB*asv3;q%xrTL)>Td8l=hYlWaNUIzr(5rx5Ntd-JI#sl17$|T)K%Sxz^?9Oq&IC+L83fb<-lgWi=HfSM0VZ+cYtxcg7dIDY_3hWS)w<`gb0jZz6JYRa_AkFPE5HN{JOkSvHb`D2p_k<&)D~wsxL*;~rfriG!TMvjWW^R|d69m|W&T->fy1Y<bB}h49qzQcJLbuJPRQI4FV2SGNnhgjGrypg~g;O8)X7#Z1pC60~{8V<e6oim0QE;XCr&;R%uux4XHK5E+WD-B|~8NaW+Tw#>23>sub(+00K3zBk9r4Nq6Rh3W4C9Jb(NInB&TtG5KG#vXa*9XmnC%qypPP)tUH-<gWdvt}^!mPwi!%4Ri=x2);ep?S@7VYVR?gaKO%&R`+QSDfHemW)YlB}&TMnOv2;>o7Ld+gLoq11yvl+K5oy&9bZ!1VxDLHx^En1x+_I0EmeqSCEAUS2G}^g*cnliMkURxUqF^4MpF1T-mw3IH{AuP}n&c%tt0KTfEhZYRZV})kWU&b9vWCM=dvyTAhL-6k<Z;lr&RYvG`LhAx4LeNtub6R~r=a?S0c+x6PLz>ypC|dU}D5?4PE!f{?r{ro_-hw&|8r)h<LuSrMl5=T}9d3cWYbKK@g;A6-ql;!UaJ@7H<6Ciw*Xa_32Bq-_|QTya!-T8GRZ-tgboG8z+IwgZhK)-$`L)#xT?InUuYtS@o9Kda()k+yx`(arO%v#RRWMk{pUbbTTCV=d5|B5EPuo;mfw#OdHQ7>fa94p2A$bp1L~aL>PWA8{v}^w-rdyG>g>Wjguf>wUZ}^RGFeqS_vESB8X>AvH5^NPl89J+ZY!rX|*y$~pVzzDZJlPaH$|&lv@SD3tf}1yOEZ%{_GKhqs=|?#Wk!;>?J)>*+&Q%J&V@oIV--bEgnQPWdwgb46T@Xo!wDpf0l2i#7^tO*;AR^Xg&+U6i=aUZE!up)o#^!VYHav068|{}(l+xfXBp>oeoyd7%0V#fF#|3W7e`eQl;8#Pci=Wc5i>KdVz;aA=p4FRQBrh@YVwPCBsEP16$g(P+f|^PD(uLrZP_T*q|Wo_P<SS~kARw5aqTux&jZYyF*gdfV^y?a9v~T4=G$COtnEk*yYHzVA78_3uAc@popP{cjDWVcZwvqmkv?3@w>p98@%m1tm(K60;Df`)G(9DsQTETNV`gc9TqT)qZpydtSTuzO-G+kkf!@j~n#8(2=WSFJ6y$Z+{wtJyX+*Rasar=~ck6S~+QhS$kx!>i)WIi>=AvXn}M>hfbDI-0Ez&W}<Dm6kB)FrpTSlp+Sb-Rm)rv0Y5N=`==Z9PFu2-vYM#S&v6;;xuML52-{pxH&We8(>O(h7eIwpSCgqY!{e>t5oYZ4oKU!tcI$p5rM;Bt>CivCbqh&KW~YhKs9I-!;#h~@=`-hNIj1Aj^IPRU`Kih)8IDdivDLw1QcY4ig~J^@NncTzdGkt^qK2fMv3Sr1+dF4k+$PtQLkjBxG-|xuI6Bde&q}qWS9{c@Zbm+HCdaI|Ei1VxGMvbDV+@O$&idZCy&o!0WN4`75D+G+2vw~@a;ug>6M1bX(ZkMl>C7-AUA8r7n9%}uZEHNzakGsb-(nl5r@`Nt)mSj?OO7056q&Jaj(cW~XaPSgh717g|4X-*hodyeN7W9zuKqaq=ZAEZ^JkR7dRmeyiBz5pIFg~SEz1DbtST81'
  b'7?lr=z}`j!N+HlN=H_6ZJbg-1w24_A;m+c0QMrioW8M(?ce^*Tg23#}zIQt1R6g8cf*+AIhwINS@p4#4WFIB<A>lpDIc$DDOlUi4AWrEDv3_AWIhn6#?*-M}i34u4KTd1K`?K9BO)%<XF*h_yd0|;PWb4DbHb0Z0WnGu--LU7L_;+|{L&XA8@WA>x`G&>zHco7?_<u#;-&q49FgTV~4ki*tlzm%GWtVoXTp*q0BVB-VV8$5y;Bo`rJ4ERjWR4J%3Q#0IhM*Y93AEv&;uQ(w(h%Xt<@+jqd`$FTX=1f1TSXGEMv2!!)A(Rmw5ip-NmVG~D|h|Ms<jn=UoAo14UrhItZkhcJtcBU*nW(vV0&|arWZ`YS|GTr3GSedRf%?-rl;aWm{oDJ-c7-VBnpEVh<{emkd>0oyM1K~yoe@0dhMCs5g{tB$<*gu!uGU@_vDI?5kO(Ho&^O!clJBq#o9beJjc+dd4U9wvtwLjR*op9I*6#MA-~Ls>AZ4X(5VHEe`!C-=C9ZN7DMv=KK2?wf{@dGeg6EX-TdqP;BCd6LFB{zd~7O1Y^c<+IQC1DPthaA0(2QVFwm3yeNV62pWlhoi>^yFx=khGg!Ma;#W<yc!@-A~(nNH_P9RlEZq!_5W|Di1G$3gdfO_@KXeZi29Aq?wLhR-H=cGCm3*=DJlp`}qMFBuG1aozDCXo7!gCnpWbv)Zxpu@X#Yc(FYN+}??$;KqmHB>>nr0Y}-2rO-p8CmNuOg|=7fxczPJ_|&0ltodD4yjnP#V@nJJ~Dr__2<SA>Z&r+oMqn5*Xi@T&u)EnswPlVUgxa`W1NEs$aHASs4wyHc@F-lwDO<$`^%jb>X4P+nALH$8dlJ*CoVAwsV5UAt0267p4b~mL}yiJu<_=?RzOvUq$kmUVnb{X5$w+o@a==<oOq<7vVP1Bri7Ye2q?53WXZ_;H_$CAe%?O1=6{Fkl1}Yp(+?A)Ue>;_&sR|6rJN?d=5~*K1Hg1yHajH}=zb{pR!{i%92+~F5yHUQqslMx>%uSR4(!>K+0;UaZ+tmFUVO(BZc502?6=xyL{%>Je=@9M&BAhgrt_D#j>BU|H@4Lx1YFZ;c;8vWwqb*GqAXJFSqRuN)|EQJ(DfxEd4cBdhZBnnT13psmP&*avZ+QmZK<oh<<zE`bSCu<byL$)Z8||<dfVtgTB)X{%<FlDL@HcLp^}JQvS}k_do-Pnbk`)U(@}J>m6LF|q8*fqLVIKuQEI;O;-$`|U7@Q>%88Y7BWs2USX^0x_ug^m3o?2{-5e)rLP1Q(O&1JwurZM`^m&-mA4jgb2a&1OrCY~ZU_ND61Lq7>viEv6jY^>*&|OwpMkQ<`q{u@ct_<5<GGwQ7tJfNHF0ZV#CUd0hE|#xT@HO8xEZSMe{XpYpljnyVke(#*C-#kzajq5hw3?k+Xo8fKq&i_EMA~@S?1?qgVWH2knCC|7(b~wwF=M9hw7KGPMA;802qVKG{Hi@7R)0LaU1PmECBN3sQrV04yY!EE9Z?M=!JdvxUISdy_mpa#1r-T38g}yjs#>F>ssTxM%^HO@Hk8>d9!ady$1f@&XVXfmFNWKJbheSKiW{oIX!28w$(Z?nL^FHM_p9s>JVI<RYy`fAOX_)?xAgfxZUaYcmJ7;=-w_XD{2930LdFabrSq1|)YRta76&BmCv@Ua@TR4^M;{Su-B(*#v$L9Xn6sUF?B?yfT5LS8Dz+k1ytkXTe(E5J_Dn`mIn;Bx#I<P!3=)MrJw+?z!4Z7~%QT|iWVlDIlEjjvYV-F-qGu#^v*J-bk<!RxHTmN-E?}37b=6w49ocY4r@uZuQNFhCd_A3b@x&+Ki%8+t)^=-oyx<{DO1)lAN_DKh`7?a399NR%mPnV<^E_7f%cpkXu2Z*PZm_TXr4lhkQw`%~`_$&9-RMZZI;miW_*rpUweJ1rvD4bxk4gzdPg?8gn(vvzxhpP7JHHcC2-P!2cnFNnj&AKJwERnq!!N_wi#WA%l1NI#;|*OC!w(Cq<kRGr|77egPN1}hQC`bdm(IPS+?}|p<kE!2T<A+iv&HE<k|MUeQgeyEw1^fNti#@xeCgub;OKVm&(EK2=<<cW5v@v^Zu#xFt2_0%no`8G+UvoAkO{{wn{>{2w=dg#P1tkz-qnYUx$ug_ebt)lcG8ctdY-&a)2<+T-(A?6p1NZR={6GRIN}gM$zi-Bd(Ne8W*ZbkZ?ZTsmv_5<x6hN&o8Nr*@L$1((r!WQLqe}9t>m2ZH}k2c*)+-9(YBP^OBE)v<cMoSye;OVR)n#(p15RI`iA9%brBA3>yJ!ElVaD49{M$Fon-PW?%}IPluoH;rOySMHLdlpzH_fwBG1KVitTr%(X5%KgN+iL;K=jQN-)%uF-*O1u(1<DRDn>Aw))5F`J2`G+Pxr~eQN5mrpe~b&w;)0xz3qp*!K-}$$QqOdGUSp52Lf~F8Y2vY(_r^Z1KJ+tzJ7X#%g1?)X8UD%O!87T`lI^Lc6Z>Fm~o0sMl@E&a|%fzB{tJzKxsU%Q_XUuC_heVw#kG2${Mm9>U*Q>7?)_3o2Sp?3p5psfw7C+n%&N@lZO~gM<Bhw2Qp+cyj6!)65m`S}#o)EW$w=ic4WOZqhAIp37XViPinSAzk#T(ZyYgZSrTocuh9UludJ<qkd>LzLxsvPZf)gDrnZ0XCzm-m#iJ)hhGDj?PGhFi>YrJtoq(Y>6;9VROxG1+7EROue;x4deiFMvkReoZ4lwNfbwK%SFM*C#Q40*tWgI_o@5_FM%HUSHKKGIXA#mNTSeIr%)5J?@W+<txJ(mwoAHIGa0_nS95D9vCf<V&e!zC)<-DeXNl+)k3UwRKk|<F(e(x*Fv;>l5lPr!GhXF4ePia%$XZ5h@QA0U2oxK|<p-XO3p)rzc`s1fF_Ps*;c4A5<3Z#gNa1OyoR=g^;UK)MFcI!IQu>Fp)4Z>QrS9B?1UaJQ~4mX&MJ9m?nvtNylkZ&hx-s))G;{zsIS_*HBF~zm0z`Nu&h`#CUcx_*f@2l~S9a?D-*0STRYGs(jMO9IeB7NGTH1oQRwU4o?V^B%FFh5*Cd;GQihDQ|i<ui*2r9>m`(&+3_dYW;^W|h_L&&~St{%;9Ax0I^kIXD~nxtjHahC&pv6@ax!0Jtgm?wH~dnAQT}^vqzPjFvk*pIV01oaOqtnXX*sauNwELp;<-)w?Z?X_m4@mxbJxiAOs-m|Ie%!Jx%N#K*3=om5IEM^-}2cxeFVY^SYG-mBq8o%EM+@HorUE*)jZnpD`0VGDP48_Q_f(Zs|Fv!n9DB8xz20pDEfU9(E^#2%H@uDW%HErKE=X;`|wO}-`Be7jH+XmpzqC9AFO>9_KNAk)J_xSUk_=b0Jkm}wp%@gIcA@kDFX9p4BPD}OZE4>=WNQB@W(8berT_|Jcb(O)0&;qZECd8jXYvO!jdDg66<`=x}^ms&XXg(zNJ*~zA;XdbrfS_+7aV!>2IVlj@|pT2Xx$7XUGLfWbeP)OZ1an^GMQN<9ZX^`6>Qxu|<l@isV=P2~B_4AKSZG+yQgwXOt-e>3D!+WtoDq&2^MYf|aistj&n({9;%s7#vN{OZ&4a9Qc6IW3**VHCFWW{w5QQ6?|dw1$*OK-Ed5a~W$?`=!4UZ_<_hzhV$F&J7_WK<lG$*6z|rn~ZQc#?x6sHn`Fp{^<_xQ@hRjMFKitq%J%Y+RSY8A5lsS~e^|+*4MSdjuGxz3=tK^WVmlW{5;ag0TfuQSFzm|E%EUA&SfrL|`n6?6;!5_6d_Nm`!JHBoMHTUSRGcu{$@ndq=mkw$gt5R`+I7m#SQ<JU7%+yzEn%)Mi=??OupjpyW<yYEg4kPmDRsy&{dAq{b#WDzEk4`d8D|TuDoH9|n-k43{S{+g74NR*Xijt8m&NAczo}-3d_vpzTr1B+f;-q{ZJ>rY^L*vgOR4cATh)h^oWqcbnd{RAZ^@I^KM=Ukh;V=K*#0R%Cae@x53JHo(N5v#sxzrv;EwV-9bj>s&0?NL{vkcJBd1<B{gwduv<Jv10EuGOIn%lrf5@y3A3<Rl!9?sR~9F5jUvqDShUDI?q>5cQEd%wj@qzxRxhf7%*DHrgV6TLCr*v9S70aydOAUpSt>17PKxQ(u?d$998U&yLgJzYWnL&lZ_EYQBTe*hE6<O>k6WZ5)xhD5GT7Pvz>#5oL)9x?F-+x?a_~V7o{U<NiI3gW(`ywox;dx9S+GY)9Y8MM<&W!-$K+VL|B7G5_%dlFAKKX2xX1jwe!}jQ`0+n=p1TlgK~5>QC8L6bk=2oF{yl7T(hT;_A}RQ$uxW<VxWUa$xE|*8|}x!@x7`ig~D`9xT2!PVyDz=EhK^z@rnT@pplt!(2}bnXTOPv@V)wH1a{}TL&Pt1`arv<J<?~PKAy&>+HIPh+-LQyeAZ3V$1z&i*C@<rHzW+p6{4ezm-U4-%}h~*<AHUC8fdL#tWhZGkTMP>*C40Y+OvlFQ=}9R$B&GYuFeGEnPM#B?^~`hj8{FHii&p&hPHy+G*pvS6_hi{tT@dd5~eVk9jYcJowf~RqKT9eCk4;W+HWb_bE0rNMo=_lEd<6_lt9>l)vr;}s!_v;Mp>yr4DGHpSS*Xji}A-ICkm{ri`Bi(5Yiqy+`28POav1#7<%i}y>QXX!;HmbGdG`XHqS_UFuL@3z<jYwEv2)|N+!wHZzBeV{=U7Onj*FW_QXykJ|ajZM5l};&ZZS4Pd2^LiW(v3dOGh}+YAs-++0Vda<y}(JYn794IoG!8|4%^mvW;^>y-^{mm*)+JoDV~HQPDT&Z+clS<T~%KE3hL@vtf!3@2oQhI-JCUhW8|5{M{h{ct=~#xYR_CMr^53l{Ule|pStOm~_(^IpXFO?<mdsdCk2H+6u-m`F(hG3@|j?Ofg5r3zEjC#hy#c{33c*uaUIifD!yDmM3>?idzTCP%w9jVZPsk(kUUQ`Ze7R4O5zfTSp-Xo(CS$x1o4IhfT-Dx|XN!6NRi0|Tt?Gt$l7M#PHb|423-vY85bAbZN}saD`7TtN1LF^2f}YY`9dB{GGAK}O0Eq_DApS?MfhGSb42wpJK{L5RgASzr@Q^B`$b#Oy9qrCpq-V<5s0Y;cweD1;(0HEJEsorwomvA{(jEJhJwFy}HzB4Y@9C#UV-dFP5R-|5ltYoN-`J|xpJ**mq6A=c|8tl#FIH9%Qt<GokB_lCq$6$i)TTDxN@E>q;YYcf&xN4gBQ)uC@itURjVC|Y&+;XdBet>T`Klgr7B0@aBVgMfhH`mcH3vx^M^Ra9CD15jw*ZdMueWt3X784$-6A$>QB>K$+8o%-O>d^WJSwNp~WKYhH`^BEgjaET@{SHc<%Bi3qESd)(-V7L-A5Q5=24Foxgpr$IB62yuugWryhzh3bt?%uV|Yaua}5lIv8d`;_3x7W`0ayMKKF*2KS%);AdwRz1Ab;$C!<F~EvG#zxs7A(c*H*_CK$=7_*-)iPbTvxU&<BhP?WRP$}ZEEyGQ^K|0aRru`*1TUT^Gw7IA1_;45T(yGL7PbPxP76r@FDiej;*f)D-?QpIh@j?Iu|AgFNS)4-JOk8MT|shRN#<`P7-aBDT>ik`|RWUd%fM?p5U*%?=5BhslwGU2oc%k%kyQHykw}AbjjN()EIa)X_S*m3HH0?LK0YhIibp$HBxtu-<ofD9GA@Ri%?7|Vxu@z?olm+SCxr6j#!?v6%s7d5pS+JvF2nsO=za4Xl9{CA?8`v*D+){Y>PViNGt;x1t^)jCVch23%gf&sbOL@k0i{aH6D<VTHGCp-3&ERMLM-{!+q(#UO9%~YWVfMNH$3zK;b5ZxG9e2D-es32R+E-5{4s&brT@D)L}PZzJACiiTPTcV=IJBq%i4115Gshk6r6n@*2HPvOm3PB32WGI8Ba2pA$4gVxkIcYDK|7vBN46B|w#sK71T`>Xep&N-SVoPlU#ER2U{DVf##T=k)jU-7w27DBEFcKuTEy8BP-)xw<7@{&}ZfUT2Q&hF-F$kmD-GF1fyN&4(Vu`pYNjMBi{&>a#o1lC`DhPe7IYcFn3W71BFy(Z1cPaL}zx^>axjNjK&AmE9O#T#?$M&FZ_YX+gg(L@Se<;VVeUQ%8Dw6Nr;jOUi__wC9{$pBEgLwq2_wTp&$#{rB;jw9pSgO`#^)rA;unDQsF@f#*0nO$dOZ0brqU{W2KyT6J(iUB;633@$A?!ntiwILIE^t=SA#vMK&KEEXO0(UY6c^hs5GIfj|S2USi6%YSxOp<X%?j&qkAL1}t92(!}zT+`R*wVW>tZdNJT%BeNVI&-QGCi9-L(=WcRx64L&ydEsltYSI$LQKIG6cUEIU(dzsiQ<kVkfykk^24~1lWaLvw(XguY`8?5T<9y<+2$B&A0oMZSZmGM(L1wfsi%zZ(ar5I&Yj7lzIf-`!{+WvqMyrRf>oq##z>f=4?4Jctl{fk_R_y&_C1n1n0<O4-n~oal=H3Op%F$N^eGrRCSQ*Gnr?ifn%p`v0*Q&GS8P(4<62D>)EyCFO**(yaFxWvr(^i7e%j0zawj~)MK3n_mVC>-C3y6DBK9z`$0@`P3L>x~M+J^-R<f#<D+N2v_U=16V^>I!t|pUuL5(wrJYC&byB~y2U*CI%g|B4__LzCu(sB06?uE8?B;su`+Cx4cHO^brWzy)aE`{EA%MuW_alz2E&>}IbldW~FkYtRU&?thW5G|69xbNqQw7Qu0JV>c3@JgkPN5o!Pnh+t)?Ml+t(pplJo2?4?zAik|*6$mWu0(0{Z=?0@jhnw*?~kg*A<uciH0`+>elrxbvzP0uz42mN&NEmlv0{P?v-;NkaPjKrp1wP8Ub~+!tm-K8f@Y=&)>Mi7CpU~~%<24ZeyliKVr1#dCx}?2r!s*lB%Fz0jd7rFd*6ik=T$CQ@7^58-?!`2+F;u$%cBdT9+_Sw>y=3Y-#EM13Q9)ygwUrjeaLdM^^0a(MG*q<s#(I7B6IBt=G)^%hN`Be5fzML?OL8R+eAbb1+_&H!_}9j4xS@iBqYX+B-Jeiiv?n$gm7gM-=yAX{BU&6#Ug_zR*HIkFgG6%+?=#JLbLTWb6veYS!>3#espnQXDdi)U^@FJNYgdoeIvrNmA?}Bv*UMrRhHj5Th-#dpi54<ctI`{GMt!)eoobu&&Pc2EI3kFUnrsB`+aC$i|^$#ne}e71d=k?4A?Ym65m}#ob~z4<ur9)TV=%y*FE+8&wgoXS;qM2nnO|9&AE1KMopy#V2eq*i$QR5pd{`R?e^aCDT+kgP-$a}$-Nrh@%wZu85Rb-_dDxY>z()(c3|I5E_F?dPmq~ely?j*7tKS5rq@fGIOHBavS?bYV`C$P>%lBbcp9$W3k|6{Ajn@ex4hQHFT68dyy{LM^d>?<xa1#E)OQ(}6B4FdB8&&y5+5T+MX~0+>Jw)|p;+@9G0AtDN-^8GsxB)lD{}~1qz1FNTCFErS6a>X>RTM#sFLS2E44<c0!&z|&B7ePrke{Ke4NsFM~fP^@o4Z)t=>f@)7oR)_@6xW@A>Wg?>;XuqJ2VDH4SB9+h&J&S+$`EiLJC}tB$F~8S;k{5fNo!_Ju&(?Gz<E(3g@n>9p`!?!iRFtG@cqrf8EPaGf$jSGFZ4NL!`yr1)@C-AaiG_?>xmh)6{1i<!&UF3C)^nyplJ;cBI*$XK~%)?RaVU15iLnO!qd-m2G^h{vq0L}2GvDHa%R$cnUTGD3F8R%w}5B#vYqr&f+3qRzC+>6oB{uC<!YP4wHe*p*#00eWGfbZ&2WO~$z5@a=<w2gr|+c6&{Cd+epOEL00g^IN{s+SDv}8+|Rlp9K-;XO52bx);YDlTp}<Le<p{*?NMF?L`MYx31GU^UTaFM+H$@u-Y#5Ie4A(d~633u0f(QsShO~?&?QqcJ5n#-Ei0Pb=ONG)|<qv><}udAjphKTgzAo2Ok)1G!Tos+W6uQ!LxL76Jgi^G6ix`)Mi!e2<!?OTAL*;1W9T{0m|X(>&gh+%7`Wj=Whs%wX3NS#B2|zldre8w;vn5w>&6ArnDZ1+_30NB1e;1>3LU)(>}S}`nu_m?^}{&P!Bb309b+uoMA4$=5YzrQW=z+_0;FB;PgBuAau%vfl#RsQN&PI`Q9Acj50CmCBoRCl0jCkFw>$qmlDYsd;8(P8?f;<A&v`}pmk5PMfg`*iW8R79^C4=c1Ai)Gb<5lg3vWw?S!@%y>iYaSRx>piYUlfsB}2O-qj7)HZxMQZ)!47)UkA8&h65u)QgT{3UWv4k#KQU#S!MI>Sj2_m87XD+rrtHG!WU>^kM6W`tuCZQ{i3GnL&&?NfTL+M3rq=Rb^pVviCd5^NV8b7q(+NN3ioTaJhU+=f?AiKs4@Q>+j}jlmed65vWFfW_hb7ATH4qWJE>5P(F6)&S~`-$;cexO{tpX@r&`Uk!ro9n7}b6Fyq9V)7~2ImSj3P6f80G-iIP3x3R$V>C6q3$>f_MkP!(GnJG$TkZf{Sum>lyWSI#<F$YLpfY=iu1CosZ_7K<zl=TG<WH@+Wr)ME(Ym#gakxrA0uS}u~6b&Q`a|}SnZQ@(Jg+oGOoXk^EAXfFg8jBP|rlM^t<OQAT-cEuEUw#*dt<%ROv7$-D#Fw7(29p@GsPu&p4IwMgCfG}>Org?Enxr<!9kXnLNK@p3<Z=UG2$GPYEyX<C^Cd_dUD;KULutg73}o-RZIc=&NP0uIMHB&KMja%rz2m}-U~;pQ)N7lz8lKSY?K3<>IV;B!ce@B}14%JGbxeJsj0{P`qQ&(sCuW7o{=Q;+9LBZ_Gs4;R6Hy_ID<@1P$`YfiJzK=$9Ad{*;vSwP+N3H&OvWf1)d~6-Y);v>9zHYUID~wstywW4wg%8K0ST%GrPpGv*m^$KTDzLJWASk%D$tE=jNCP$*8}K>0Ej2B;MG!qp`sq2OcrAuEJ__0r{=D$X8YK;+wn8H&t8rsfKYWlYzjTbhCz`R@r8pkZ0D*PgVVCvJV?GWt0wzi^2lJbETe%0qKf6J2r)rp;!#l*k4af82COQupt*+B(>v|BQzqeoo;Np1;?qS5$;`?elWa-}kajW*A_`I@M9WlUSSZM16~nv7<NAGmJ~^cfN+_<@IJH`>?eBk`ia2u}%oti(;~`0m#Ku(A6gZrocD5@F%S9^Fp6Lx_vN#BeHEe3E%rKUrHExK|l~Wkxv`~Ke%4G1xF$y_31xKmNZbMR7jVV5A6_8C8QMXz1HIlX(-bLi$pAy^z^+F4&>Es<S8pAmv#N=1j@%k><6UD-CfL+QR@bndh_9aF^RFy$QEAb3qYdNTq)$%q2COd=bQ&oy(C`t;iiN!f36aiRWoRr9OFb!e00Z$x*Wg$eU*E0#lUAYG1fbfCjgFsLO${QI6CbDgiVXvDTOj($@3OSAmJi?b??7fxbqnBWIL$Zz%HL@m6DswS%L*^4D9k_P|x18dic^<%?r8x<Z87Gi!<RQUp>P#Ra5W9&=L?Mwy0&+G))<oFY`Yt(+&ng_u41wgPG6p0AvQTz;C~jh8sggMWa@vG;N*shJ3IU~Dl|v_Ik{bcBn}$nCQ~>+3fyPaQv8M_E%&}ad7-JBC=Ftpq6Fs0B=L<?%MsVc;?Y8o#oZOs(!(cd}v#`7%u4c5lf$8m=*oN@9qNf_M2rxvEmX%l;1J%S<Ah21!a$<@osfY-S`LH7TE=?V9An}OY=5D0KN>viJM){ecz}PLb3STff)S{7*PWO|vtkR?~VTqtp5>!d+0|;T<G9m_~Bw{fqJddsL;?8_I1?kk=>xCFG9ldLfd&A8Ru=CE2q!gtJc`gl1q*-Jvu(U3<U!9TdA4jazbwc{O5bLprBs7ZM0BHk)B5|~+u@NPB*tyPaeKMUjPL2qeV8>Rf9_U=W<j!8~yt3Zx9a2SdN3wdg%rbMBE98mZ9(lT^M!T5pkTj(bfj#NYcQNk)#L0}z5JamDyhx<mBdS2ZEDUB^D7tGQ(*nIE<4$jR@!CU9ka|1Go1}L~DHOm)rI6`?+6FM`oIukt2rN+28b_8K);S$D#>$zN8V*=8*R(Wn%{m}mTCv6~bFlP}BPBLGWO5T>r5w3(4icQ7C47Y_N5~h*Im}a#9G3}76?O!wL&EJqJGsK-fZ+qOWFxX(Zlaun$jQ?1>w}p>j3LTO2G|=+7_bV2#3-mV=_5k+Hd+me>}82&9!5nQ8CAAPGeKId4=Q^;MwQC2mkJA3(}I7pZ*;F24kCb(P}WBz@*IaS!;pt3uxypc#u`Y6O^0}ID;J2nLZLMM2v#8~Ewedtg;8*AO46o)jBgx=4D_(M@Hr{oxJqD>Q*Mav$O02Ta&l=_d?2588xarrZ@tcyUZzDACsA68toYS^#r*f}r(TNAlUQeI`~A*y(|z_)MV(vHPB@jCi-pl@#TSXJ3nfEL!4bsYz;|7$X)I$&os95982h`$ZP#b9&}%Pk;GUi78mx)4T`=uYJ5Ay8;uR`W4=NIRLB&NO25|LKj*+~lRn6sCm99@E)#K_uc3&)N4Zi}U`%<Dq`?z_-Mvmj7@!#fale`}gL0H)o_<-y6&!=<fK>FdVpGN%n!=ftp@L}(o;!k1_uEl*q{b-0wmeK`(tg9;x$26DQE`+lARN2>$9{br212s#8otmJ{4V`nBWk8JKo4wZ*3h7e*JwFPy*ST$zY$l6kEin_}i){n2FL^e!XS<0iDkv@8F^DEeY4a;-?UK5Ay$0@-hN68lq&j6zm~tnVc_7lsdMlpwu77lugzt?Cg+TO#^oD9vnd0v=3K=P?m?_IJ5Q#B!2+wh<h?&tJ=jP}tA~9A@LrNA|XsZI2F_v(ZM`b=ex%&K+^TR$eut>Pl(^)%ep8NW^!Pkw?k4K|53)5O@1t@DiHqB&bEPD-mZZ+RA?JUvF!-$<W8l2iM!}E8>*fAMWU9QWOB?VPE7)3Bz1mRR+N`VDL41_@;LIgVLa>2<yuC+8MbUI|1O6PLc%O(;?iM1!Lrfr&473<RLt(*7(#$o~Skr@T?hGp)cvzQN)MSP1}lD*MUR0mPnx=FuUXy<+*zos8<9H^(X4`$y`^M{;rk6`tCYh*movad5u_{^+gNWrBP7Tu^fUTXDGjN+qCUXXJJApvI?^?EFk)A)xM#-3{{>#R{}v{y>BsxDnPkn@^(y=l6VY90B}m2_vjFN`f$N{sl_LKS04pU#dUT`)qlG;zd|`txQNiCvBO*ol#JffBWwl4v-|tMdw-^>cWyTBvxN=CcM_&Ed)067qCXj?)-xeJ3wi$9r;)ktVmPaEe^DYV#k;voa%EsmAn`X=%+*PSq3(x;ZG1^}`&cZD%m{U~>t#15ILUx^H%Mmx{BE6@nCK<&}(56<BiW58kPar4f$I%Z&L&LKdPa0vC+4wW~7Q+}u^FmpPb6&Qz4cu1!+0ewv@oj=0;qPP?We&YB3STi05Fii|{*&d@b`V9?<_YdSJLCDk}QRYS-`zCSPDuK00<&S=9JJLy&HvV9p$(+$R;ftKz)N?{Vs`<&83>dm+$;-G(~P3n%%9^x;_lr$YS9#w1GT#5#f3_~Q!iW|Lyq*`edK=pKx`*CcnM%#;O6J477M`(MSc28OBUsOG=(ev@E&p?h9ri`>cO8j$L>0}mNriil)?FtY`Qq`=n5f@TaRY6?c&5DOBAdv_ag$8Pt!CA32t<zAD>H|$R5Y;CBJH27ASIfHX?HQQwwsxvFq!@^iI&}kzUX^QAjD%`Pfo;Y+yoh-gA2!v9qQU6Z5p}AHPT5im7aCHUZdh@gO6{EGnW9R`i-MS<=4u<nNLkXD|7?dDHtEEbcSDXRP37LGFAlk#FIg#g-tP|Z>a+p`24tQPS_(&3im3|`ikYk!EI!AMI}raLn*PE6Z9+r+9>31B_R$aUc^>&oU%sma{|dnb*gVT<B_fDgDpUMF?eE`j@6QXBMejI5>g0X3&!m66m|bxSJMq+(nx`hKL5>4NG=6*c!{vED?~M~YUdCS*#6e<rE$FsYRwp#;Ry<w1npGZ8_}B1%(=gCpSbgvyvlu~XS6gf5{>Z+6{oh_*3}&imv*yMPD{P2~nd>u0m5KijL%_hk`1F?Q+Yhs$&9mM0Rg}#S@BZojZBYMNnq_;tq#@>F35o$u1TQ*_J%xe2NP7AE{aU(x?C!tkOzwr}5@Q=lx44<rI<)<J&puzanbiUA*{4Uc&ok|qQV6(5vI?ecTU^0W3eH(+ZHY>Z?*-W7|L(+^NHa$+OW)z)f^C1d*Swnl@BY61XMkkXWzpEv=3g|DCnTYq2qjO0kHytG_4D?;_4_um_Lm#?=JtAK*JxP<{dZu>Lc?Ud{cy~Cux1C195<}I()3p6mmL!S@-%{51F?w%vuYY@LTCHMUjC))jS00TI7={HNE3Ljr^Jd>db_(I%^i(piRZP3-37Bh&brR{Awsv<mT2<Qq-z%$+>%j}C`;aOLF3oOMkdC2(6_w8Nr4fjPHt(>H$FwKwooem8BGFL)~t%9`&6graxByBv?X?#{UICBsKpzYq?oY3`}QguYOoHOh&YoD`_%ML6fyXG#8*A_z3NekniqNAi@Cna)#!JLwJlm!948le9VbwJL-}7PS(=?&4TK{5L+}aFQ^Ydm`4sWzcvUPxwk4u*ktDr0NetEGj-}Q|<aG2t({DzvR&sfq5t~}GX)AL-7$r}p?IZr3*=eQB3rtBLD{0HEBPEKY5@%XUlbKKbfr{IBQA2qTuCvqX9=K-Z$}aphy$r^g;8sXckWecER2C6JvIa2gqf^;INBR1nmEiq$Fp_K_`9b*6^EUPqYVOiZrs`xg!!agnFDqV|O;_@@>0aqnhLrzZx=Sy#oTHo`@|V_0i0<i6Il9yk$xz0CnxY_xocDXW2X9oO1SBnO#35X@ehcfqbafT!=`*dF8gyQ2E|Afda+DRy(vdD|VMS>MA9tLZcXEtz_b1r=Jry3X;O62`q2JF1GV+cd#;WC{_sj9^JJ@n!gnD|SJmVQ43&{PD{5S30NWran4=Mj99%mut9O;w0gJSWQ{+d4Pqh3w*mCX^+r|rTa65tN+>+fOCsHZ(nc^@prKKdpYtP#iT{+-XJoT1B1ZIaTJ6Iqc<GE`aaIW)mFQ(eI0cH9{qbxbz&oac7#<DNERVmZk*IOhd!=?<DPIH||na8+c4^!=dKUR0ya$wj_%^S$q0#UIA(Jbf^T*ox4qk%PkpPREj^DI_4RP+9rSXv7%Z0vcj0X)b;mu*o6kri0mg?{RTOq}c2ix+M`F&&(`FR+VqeVj0yeSTQs*WMM?qKzVs_Vi2(nucYOnq>?k$)JnHzi+32sM${B{2OJzC1b$RGj+!P%II2kQ7Yk4SNIH%9(}%1}1Z{oI>|001*=D_Hq7t4~SBPA6yvdgPR;(2QTgO=Tk8r@tS47=|<Q3K5mx8P79Cd5qUrSMMSY@H9nV5XM!_4cRvb}|UI;<56d7UCn@f-D?)HqfiN<PWhNf=LVcNhtwvpDMP5Oy;OHPEu`PA*x<o3;0W>k~5UKmXI)%*^AuM}^`CHNRIa>1cLZwHmb15`VX!V^_;36){RR(Oa^k%e9FK0&`1R!827+E1~W*i@Rw|QS*P}=OMm*<S<<9g^WZPiPgB(i#=UZVWc$2ML7D;PyF)1@5DO6f{5r&yfuh}T8KBlCZ{*IB8sA6gSQQ)w%75O*G_#+@Ptw9K4&!`$?4t997<XdN$;z~1td(&hi|Ply8wPT)*jE}R&vVD&LN%bGew2B>6e9!6=JVb-VTL$_cb>f)2OKpp=IXcE|vhM97~&Z8Y{?xd$S9}-Z!4;e3poNqTjd2l*8wn&QU#MQBp!h<EkwM7Fx$xlz8EiL;_LO?J|`<P>$wLk9wRDA2EI#4JIb65{!u%IpAir#qhR8-eu5qR<d<ctcKs-9?KK1l~-@7ADqyV#6$%6>yTL|9Ir<-`rLuGMG%$)Ea7-E8u1T9ZLSb5L}f)dvih9lt$jnh<~G4BJmS=%&c#_IT1Q757@|nJ7#wT*P~PADI`5&N-%7r_yby^aR61r#gxi?5^KY*m3Kl6|hip%34_%*Y+N0_bEp0NQl85dd?}v{bSvthh;N(Iw;|m1nwD;=FLx=ldZ|2`oWKj@esEUe$X=<h^{ro=NWyr$>vig_8Z%%$mjY;I$^qz^NSpGJx>8~}0EqiY{`)c7mM-0`#K(4UdyMFr>C8R52_R7n2c617ybkJ|{eK@+~F$X=H_DP{dsa>E+1R*9!MG*R|ukrpR{(sr)1Apaz@L%t#rb+})2$0ilABSq8XM*a~|LvUop77}-mCyXw{>Yy7-+3g*!WeT@;%|H~ktqhtR0aQ+8W^zVlq$PG-fK>wJ`kvDyu9Uqt#PKnfSMs3CP`Wl^^qjqE4(gqJ6#QIQgeY`jX^Zs%`cqmZq>WQpZ~^8(wTit<=Z2ep!pYQAT*PmY)^8V?sSy=3zoyKla+x)`n4k(k2s4MaM4zdxuKxauwF{2#hWXFwimK!?LSm1x%2NFW+D}plyts|L?}a~?vpy2=_i_Um%VK;OUfLjI&<ZBOOc6e^-|t*mNZ38I&MmF1siT9-R6^4)PhK<v*7J)+I1Nv*~Ug3(U3{dcu&!vppxY|b6q8L{KK2p1hD$sw{9SGUMTDS)~hO8b&c%$c?!&M`FYhnhWf$8zfb+B<4i{RaJ9CJiH#FTe*50rzczA8y*zs_O-cm>g~G7Qgh@$0Gf5s=!?IEwaWEk!NhI$6JW4Y?NSrmH_#K_w+78s4RQ5Yj5nU>a+PyIBY%6Jw+9pkm?*u6!-SII0mHz{~CST-6?TN<e36{{wnIJb?`-smcTBBZv#Ae^c{ZBr7->}TiO<1%vAXKzYppfg6K*BPZViOJF0fa%lp+m8ZxYbdRn3E^FGK(^iFW<V=9UsH(3Xi7#4jb*uGq+#GYPHVqD)xF4=@_noV=#zy602^aSC^Vkx_(Sf4;lGSuR@$!G%Ie(Qng-CN*++j^Co?6^%_hr2O%^FcKY^+S6hZB(Vl*H`+4H1l2ysfw)rXQLXz>;w3Vb*I*Mr&CieU94COo*$48AJ(6oNZmsD8)(b!re_3N=~=u{7z&AiRTP;3thWppSclL789e|)D}#&yo4rgQ3Z{T^3h4GJ5vhiF8*vd9$$2x@O0-RHmbzp>HBf~QSed^~H!;nbg>8`nE7U&|<t?_{}Q&rgVE*Tr>A+ZZ!x4w8yIJux*>Y)Ky#V+plZ6)u^@;?oTvlc=I$(lu|=4{0HarkVZ6sHDjcgG+9Y`hB^qSi)5-e7g;4PdyaKB;k?OR1TM097S4>y&os7F10+PBPWPNs74FI9Y+SdAY_fS{=WEh*EkKJs$0_tR9JOLN`&XDKDh%(e@zuxH{G+Vi`i?q@=48+Rkj^*6OtzG4>edJw<P9_?JqC5jS(bWK#+tg7mc>AEYq-%lW3$$!gU;HGn1=tC@x9N!IDL|p}=^dDm$#{7pe0}u(FHuJbo|Y(Dc3br%j<W{41CusCCI^R%quz<U5-(b}ZaeBrEOj`I?#M>+5p;&MmVAa#>=;Ggk!^(hXkSonwq%wn3MZa&{eeRCXn^{ZBd4^^b?uy5%+dtMKT#VS1LCdrkhUEM<iar1i0R%~cEMFoEyQa|}<%c3H2jvu1d&P-0QMLMDqRK$cjlA}LzHvs27q#qXo!!@id*)s0fYsx&L%<T~p<;yODlYpb2v0ueMlUW*6{4Rc&SK(pRYcz)NSl-;&%T=KI|ixsVUaYGMi9@)IJM?JFit*{a*3YdXjiffne+u6@J8P4`^HLR?TD-}~g@?oO$SKLplA4uEW?7i)+?P`w?P#(NcQbp53;RKZv`6@(Ch9ntHWmjkT#V;x=roOIt)2yzW7OFjY^*Fahx~=IZcgvJ_B&<$`pGShTdC{1!X-#D~`#gHP)pX!@vh5x;Ybmy~!A-QM(AjCAo-FsX7<PyP5M7ZDIPDM~hjxw?6cpUFnf!IqrW>lU3p)aZdd_V%3`c2I5T+rVKy<6Ltj;v-%5lW$!hPFv#};pEO}9)ME}l1B7!d24KrsgJ^GJ{|=pEt+M-p_x5&<bPW*Hk{Zy4rt3q?5d7G3=3h?)xNXG6w&KU*FoRwDGSc-HJTs8e-bj$X8!$z-KO!BI1zgOa+kuG)R=I&{g;g`7`lfT#Jn`E+I&JpG1l2E?)`rtAxM%!by`N<yk;Apq1Q=tAyZTk?AECEni>X>HvXFM1`i*N)u{eT{G(x|uT3?K(<UB}7gp8oDiB3D4@<DR27)nf+P3CL)^C(^0i22VuM=IP3TGd+SH#3ii~A3+>jZtMGO7B|PC-Nt@%i`1Vt~D+A%=@KSNKSFU)ma%TC>$S7^XwHa&b?uak#NnD~JNZ@H~T1`q09aL=~'
  b'jzdWFsOLmjwD;Ry=7kMpWbZx<OnJhj*I72BCb%+R<vb8qs#QiKm;7w<Bv}I@%m*xoL^{b!RC^lJh;2Njh^rLxmM93kEqdaKs)yYnR1*;`uko0h<UCC{lbDY6s2<O4j=uEDZBnvG*`@2+;b>yje%4RE$vu{<W$_Ivy?Jrjr@FPLOG3+Vajku6rD(J{LPZcs#18p3AyYZcY)#p0w84UibkOFM6PsADIb{`xBk!&HVdV5*4DYAgOXuXzjBz+ZQg(hVC3aGT-oeSJuV6ixqL`@*-;SvdC+f&;6|awom7Y_i%th*G6HM+k5+Om@-HFSprvMZbMM<Lp2&$!xbb3EoGzzH|h^#>sKvRUgd~>Wa3=zT5oXNo``b)_(whs+Arj6tfb>1HSk50c1d~@5;!_!@rro|aEBo<+qQJeD`Ky0fJV#IQ9Fe!3aful9CaEbd^8yOSWAflwPT#mlyP1tHChvptm!$o~uv5OCO)}!*ks4NU?3eaLPWT{0}TkFZMR9HjXP((&TvMxhHd{mJJRYNx|hmt2FCm`H$3M!b7&dC^^l3~abmP<f1x<b$<Q6o_)k&-Pa6g0FnDW4c@M0kPkDwv7bFj${_!;&<HLWV&>K)WH3j!2~jNyy1ag*li}A*7im7}L%yaY=^Q-%y7MCKEGx-Y~q^@grE^m}$QczRQBK*85w0;%KQcUe}c|UQHdOpR%I_^424XP*s<{J+<}b9n@m5Vu*^0Eakz`hKv<|DK6E!HpM=+i>G^`rXy%kRe8Q%F1&jD93HxR{ilO${<vREhfn3}5dmk@IDz@)Jw7{36XMe2^|~%X1Zfkgnr)3P4xSk{hL^7K?PT8T>XL2tC8vzWI3DQ$;wVLx;%SD5GvnEx(VF4ze@B7spzls+iVG!{-94YbS<#XZ#)*xg!3Y7+0+P7Q*RRElVo%+?pNfn{Vf(nc)P@QPQNnGj5fqrw>8ut#!xa@r)i2i{ePS9!(gm26M=-dG&CyK2q)k{>2&zfSYt05etfv|b`PLn}VHIGAuG<tADh;=D;HspXNY{yNziVSsOJs0wDFPl&nRg(B5+|p>c8;|*(J584m?)4A4#It`IMQ%JYXfY1_klRbd_XtdE`q<~#LI$?_f*YulZ=Nan^+l`QEFs0l9EJ|G0_d#y{@o66HiBHg)FSWlu+#NCUA6^RaS<AGhY+9jW^;(Z|}B*DHnu<z>~5VxynaQm6o<+w=Pe;%JIJhp~P?LldEO5*H2AMT8dFpQ-52{wq(d$@2&E5O*nvdX^!qCs_T^dcj7<a`1LbKf2{WGgucYED={L*cxxvonxGpv%|yo4*7ED8IKBmZ1*n)fLDN=p6;)l@XhBFHGpw5u1~`b5X;Hn*OJm_=;J><xJFWE(ki?M5mZ9U91PKIWNhdt9Ts+FP%sR<F`RntL>2wvk56ug-#?jnOYjpIcxgF*dFWMm8+&&~c(K*%%={cItjN&|+(yVedb*<#`mGERiwCy=krYG~ZWvwA&baAC7VI&n0%%tqb(S#5STP@!aLR;!1S5#4DdJ$5yqlWbjkZWgVVzrV_uVbL~_Fbpf44Clm!{()Uf!&lVK9J%EX(yiMoO0s~ErhH_0Fgx}tipJD^EKWWx+$c<Vu~s*e4SZ$WUUv~>XtM<ay2%&;UL6QRqNAgl%E-;Oisziq~)h{3)Zaf=GSj}!i7&W=3iatAC&$u#4!Sb8dS_I2cy>f*O%<;(niq3wdb>EYNhVpz_HvdN~;)?yPLgDHJWn|8HmMs;RmjmmeXFGJM=7_+Ybx^!zg*aKDW$|T{lcJ3=~6dDz?0F&UaAf27T8duS<(|M_ubT@V+#5Yt_Oe>;ekkOefvAubG+=rJF%3IdUckR!Mv>b|KM~3J)9EnWWMPieVOYKFISsf`EN676;}N&8KIIr7}|@a%uMduDj@_<z<~S2NIu5f!h?raUi0b45O?yaf(<Y{ciW(%$zB*LfNpj+0|%K1GbiNGH7Wcdn4m*Ijb%n?|DYC(wu0;5k$s$l%74g`Fy~YI%O486%;{nWR$mLE4=XWNBK-iH%%#|IC20r7GsW!Bob6Uq?r=3oNZR4kupi-2adfic9P6FoPbHlWPqS4A!24eDYhz#T|HC2XWnSo^6!&c)fQz@`ohwgf1fwkd)(dn*?qLbDeFjq2J6>%n1n4Y-PO3bvfV0aArg0XJ)Y{4L(6{d`&z^+C5_p~5z!GyQmZP!w3gXYfT39=eNAMM)d6(Edd|Fm4>LzM;b)8kOeal@$4TIZBr<5w<~{k&liCLPN+7{!bi1J{qwyn(^SnCfQ&nkm<C!9D=2byOMVq0)!AOW*?ZZPyO<)RRAy8ANjWuSG5P+ma4%c#nm3A@*Cnkzwq=<<Ynz?fch_G1^&Dn~~$i%HbDqD)BQ(oNb*Mo`EO3B6Fp!AC(iw(~C8G2>J`{L9&CliRAc92mdC7V<o%mjok-DvL5Dn_JoMC~Zc#nz4*K`XwA=X*&?T3ISJ%%%#UajH*Bg#5YBt>)ac+bz_wCv~LnktUDiK5lq#eY@F`NJ^saCKF8s1xls!u-|8_j4Hu{3-{x!=EY))t_xoNeRrNtX}_96Y9}FO4V$!b=HTR2aQU5?*`^LbkbL}gIV2u=@3`BF-O0#y1l?3|zPCFz<!d5yMipHG8U>{D&phuU(42eCrfu657>Qac3vE<HV#W%$nwm$KHtwe8CPg;38wN{7h$6WRv=FXZi9{W1z<hI~)XVy8r&~u$(2-WRuCJvXdAZseNj@Ils|K4`xovtHKd)K)>TUS*+t@%+VHAo37%HeJL+jAyNE{@4rQWCB@pj-^es%TZWA4a)&-na3dV=vP91j~p!K|n(%^J_%+rS_&$(vCe?^qxfK3^=5m<xht0R^ns&-!FJ>v$R2J`8>GJpJx}Uw6e$(p7|q$SeXSBjIWW31Yg&tG6!DAikA>p+AlAe+Pe#Bsz+8UTN;#6G9b{6d!yy)c3<atNhz%<5nV~qLC3;qN^DjGI*3f6Q&&R{j=6zTg)hbHS=6&7-_0J4xK6-lYJ-_s_l~#wft6#6fjO%l>FmVZDQV?S_g;EJ`B!{J)lEZe3gKE_tmR5FDFVxii~Zb8)Z<ai;^k93Ppjo!3ZXL^yl%|Z3Fbf4mO$)!<r7v8Fz}(_RK~s%P$gB2lVIsb9_Volqna7BA?A>L{(Q@{ZB!E#-Mi8fxmlQPkT>nz`W_*tOG%&fXN(H>6NF<xx~tTqJL~XX;ZSuzGgXHU35o(GLA&++vJd6s-9h;6WR_G)wlOeO)!d|UwB;#vQuVAOc*FCJwN5}cd@+8#@UE;I$|b6Qg6>iybn)*j&$^P<KK?^xHhO@dvU?Or02^!KVp@$2JeDvth)S^DvV{vMqLE03`)mN@~JN!fx5N}NINIofyIcdSOeBhA_?R`;)0VZ5>9_{318hR0)XoB&RMQA4Qiq)C~tNcgk|1fp)MC_Z7$3HIf)pt;$1_@En-s`9rdJ`ZYO#?y?99yB#^DdGYSn+#nhbYklJaVEHtcxx>bOyBPr$b$_F_M<Go=w&D!PFXGz)!vZ0uLs&+-t-#NwWRAfuaDw-Dee%5(Kbe5jSc3EJNC8tR<8xn9!jk75v!a-8FFOF9DnH?xhx08Du8e>tVqc)m!OI0Fs9J+K$f)PYtNm6sv>bmsWHxG1tZ^u1#-G*fDI>C;cX?Ro&8<9wfOlpLOL5%S(^@Y?7T+212nZSZ$)<tAd-I}oF4K?w&%k>7D-j!9NAEo^Z>*JfX-?n<u@ks=z3?q>Z3Q-jZsNHHwzP(%ePbg~q{Pe`gZwimc>Xi*jCfi1F4R8O{ifvl`mJ9q1`H*8x^fXFRHW%{QPOO$=X;yn<#_k1V=S@kba|eWICWK~FLiP80HJPp@$|RvC?I=j!;Rb*Aw<U3D?r*IAMa6Q}ImZOH?urrKEbmk+S_4L$;2jExL(7vz-o*!#Q0ct4rpHFTvTS>CuMLNGNidKKF+>zdaKb216+z;aJ$}A3y<2XqnzAo;sTiZVLJLBz4Y6uyTcztpvJBxpy1%u4%?+hc*V_5kdqeC{x-C>s!kVn<+N{#y{kA==Yw9Ah2XWS8650y!Ih1&;kBSWRWhaR9SBa-xFHq&@T22mjd0h&3^~&EH-SjJ;Qm0ct|E;*T-%46z77<3#IxL8U=#{$ozTcVce6AG?QxT@g7p_RG_P>hOZC7=KTKB6&w09;n(d|i-^qynKG39f20VWv<x^KDSQ{})NF$nAUo53Z_M2@WA2mfSLV&W4fK$sJ9ajmD;<M{FWz&NnZ;#9#Ck&%5xF2?_5SsWy8U5Th~l<oQ9*|!q*h-Es!_%RIB{J#jS`K+Ba(nb?)3_CY4jvH-`w6#3YB{H7x#I1Vz|2?SLH-1&o0{>n(;_dExUMwGoeB||i@8?ua6oLGD!8?8aJEy(sk6iz*lfx2pmPe}~s66&g_R2fw|ISz0Lq?vR(fWQh_2yRi!$KyN!if4rw|8xu{C}RaFeTPL{@>z&ZO*#~;6a>D?op*%eWyZlh1GWY@uZlN{QWw2cl4nd{@9ZCK;ruA)IG$4Jg=UT@RDm(YD0;<PSwZr(9r44>8MBLB!BMCO^hbG2SMZ4UQFax+5NfU>&u$5=;=bFp*LY#34BT>h29Y@4iz1krbw2{{dQ>Uh?}kHA|^P>L_zIo7vH5PWLU1NPEM}T=+mt0iJg4-mAX~CPJ_u);k{`E6(WnKeqlf84tA9AaOrgb|7c(SX?ilr7olZ>Fq|K6W9WH$X62)+`LQlegcuYZNHxRs>kdYR^rIX};GJp5j%B((&#Y;VTGhO@h3u6zhLYHNHN=xbch(@z6YfjB8((EOxM{Svn{R5h%c;9I!tJIIg`@qEoMP`bzWz66w(4pUB$xjTV5wSlCmbySNe8~TDpN*mh6xG@orHL<A@?oqjLPH0Ri3wlcWtBDxUNBdn*SR3I^I2}?MSJ4%A_YpX*#!5VjQFD9Nk$?J|(IN3g0kH>16c&u1_3L#J|s48jACF#KSTLPxHR;!^?Wv6=?(ns;7lbANE)8avM|9>c>w1eLSm9qIq^Zz1-bd>MdrK%6O3^NJ>nJ2?+@wYfwa?8BrCyt9C`JPZIYuc9YX3=&Gh#7=>1Ll>Rgw*li5jz?7<EmYME$w<@h*nkyqOa$=1p*;weqxakX<u*%Lz##U0)|B`N&NL3)?+FM;4qe#^g_x^gC*67neKR21LOyKQP(y$gOiayxY1xHD`RBxM`MRDrqw(CXBd+&c)-`-2#k&zVvczvPnOp?&><k3vk0c#8CT>Q+N(tO?|+%<l-?xbP=$8sgTI+}Ey+cv?>`nqu)shW*Lnt+I@x=AtC43wSyUYyd81BeJ3zlFwiE1r|dt`OaJr)j$c(FinvbR~>9P+QHj4`Dc~TD$Jep>x}980ku}7dyL?=jK!<^>aZ&CpYH27V#;|;`HKkNKVmzO*hnep;NDvw0Qnq%W1J_`w*-mu@n_zqA*1{`cim!<-EKP-QO%eK7RdL!`rT2K`TO3)*_unL_{NElJf5wO*CV5BXNjH!?o#W&)&mWZZ@c8vQf$ei~OICYnZE@PBN!%r_Pd5%ts+Vi`mBui-+BD(K!~FLu%rqmR*_<;tKM1=cY`tH%G11Vadf`&A4~MIR^#xLX{YqX{xFCde-ZIqc&#^(QPC)HQKy)<Q0o<?iw*zsXtqPs|Tyq_ih~KAZo8<;>t48YvSLF7{P0~D7sX(He)I#ks8ZNy{FSS?_tDo%)y~ZR|=?<-yO?*d~iN(;W(p;HkLagE^fcqVLU%+yWrHU?isA?D=fmpFf$BOr{u#n*|@1yv1^Knmu-P(H8-?u*il4OWAFU+uY%XCb{rk$GdmxpVdzK4?se!|F>oq2KiT81XcRK@Qb9?QEw8Zr9L>h)xI=J<kg7PR!lSO3m2r7)86=@0FBc)iMDqR*EZ@Mxs|-m$DdFp{&UC=Nnz8P~NF7<EI*rDvizOE8CL~yMl(7u`U$d+Cu*{NT7f&-22gY};d;Xj44kDlmqMn)G)t&d?!0>>i#0_-M(_UU3F%cjVtU%RmG^<hm-M)=T*XrwkPWRn<pBY|LJ=)6uPMX)_wg`$SXF9{bqRu?~C@vxOZ?fFo>#n)2wVj*5#fu@PstAfH6zpDeG&4<2v~q<-z6Jq02`y)09i^8XG3>{OY7FpQ)USf9BTf6{JyAX<#i+)&Q#wSmrP9Y}hEXSnk_s&tnqN7cCODq?_hy*>xsF;Omci}n-^}gT&(KW+dOeTFC)v+|oGBnk53=KtSe<#+;}S)g-HAV~3l=K_)pk8?aqH>GsDzm8y(})6DwpqP4{mWOwK=G3^ggbu2jPUz61wlh@$a|^8j3~}_WCzmKF`E2Nzx)INm)v*wD!a4uX8y%QX(F&rv-`&p5Lp0vzohMc;e!W@}Ev7te`9(bo*ZQim1-GSq(aWXm$=M=-J1C!g=82tneb8{Pk4qb(x!17OQMr?f!etYp$xTPdGXdm*a5la5L)0D$_zA3`UW4a8OEch0iOig{QpZ$<O1?^nV}Qbx_r*SBF=#a;PIWJ8{VoL9gkBMF%{rISsJ1BX-oXh}KV=9h$3YdSo#|COV}tLy-169luQ;%BS{uI{ni57T9&l<8NHJiFDM;I{D0Io6AfnR6N1`njoR1QWXRIIHW~HVt^uy76^px5|tRJaeA48j1`K^Xp`|yxVg%5Ywree*s24xt%<4OFomrRU%xXXw5^TF2Dqebx3;nCLD{Zxb|c&K^Hui#-@3;>{Wx;mTN>?G7;!epYxQr1d3mgeKVf-Yk?5<?@x(tlk(Vef`1Ql~{5?$Ii~c=l<9x(Fr1foGq9vs}sJ6#p^*>t!u`=wj<C)v3w?tlu(K7A7OP^{>R=S*s6CG1AFq^YHWMZfAflxr_Lre%dp``SMhxE**LGb5ymobhQE_J4tb?X>KSb5^^6>0Q6$Irpb(qm5?{CjVrRtZW)nq^4Zhzk}9R4*30W}IM!mOl*_1Cu|o-(7|zot?(frJnpwOTBIFzO`EWdOAlU5x1)G65sXmxzhx@^jXu`ms$R}hBG`eufUQWhbMsEP93^*W;|bV(emje315G2<GvN0zWlP_gwxOOu1}xoyr0=81otsAOAHg3*h4D(_uctVoIA8)EM(goy6Lo}vd`M$A&Bakl~~%dqug<<L1p!3f|`b>nWt&GRVKpX4ng(0cVf=Mgs8|~lT8qE78NY;?<RrdXJYdp!9nuVTF$kZR)_r4XdIRAOqa(vn71?1VREbj6lAc|tfoIOW*F{TSr^scO;wx1+e-pdY}Bg7Tx@*IO`Sw3()IqyHuR>mjp!SrYPptrsAOxwF)mQjhEbSgr6)~;O=4#1?-1KFludk$ZXyZ_ws9f^l6^jkkg6%9YK1-I{r4W&{~Ghn@+gOo$DBL@vGR8mRe^_HM^lXW%0@3U)Tvxk=XxAZocZ%c9bFWzD<4`oNc5GSE%3Z3>gk^m!rEJ1<$qb3E$DJ+)!5dpr=4-@xynAP<NS4MQ1_Vj&+T5vueCd7eLNXzjre|vnCzsODx0Vv;JSzzs)UAPvI<q4{~MnW$D4D<+M=j$>J9sGJ?_m+9effyY<<7tT=s3s5ZCG<3OZ)fk8QlaKc7?f&uvWa64M2W%~pb>kr62}X=+jwgq;x(QZq%9{zSvMdh^X|`FGKDE<<eZI|f>6nzqQgrF7p2aXs)h&M{<*2{n|M04!4Mp()o<!*Elvg<4`4`I7-5kf5K=f6@Hm^K=M^a+HF>dbV=aQVeGqonP_3{vA$V<6gW`)TO*23NAhwnFffH%?lzYw+wbZ@A_1b_r{lpZM?XWZ@Z!T5#ZtQBKEF?D6t|QZ6l;D@x8o~^uD&P;%)Pgtbg1ezPf!&<LScLv&uO9EBy1512>NvrtcrT1A>{=5EPS%B-8{|G*neJOcNBoXZAJU!>MLx5jB+kN?@_frTcW*iK%GBltp&72?d-KizM}1LUp;R2##e;s@eMUbSm?+FiM3~iU`P|N(z_kv$q(x{&(}vW^Xv^7RuY}b0Nb<Oj21biN#8d3L|?vn!(d`>~v+&LPooHQqLrVV4HYimeWPLX*Kig<}uQn)nl?MizhI=9-Pwf*SDuajVd;Sh?{00YK0iSl2A3VQNn3fj!jL<vox2H9K&L`^5hg09ET?=T1R6L$}FJGVGK!vvZbR-1Fo=#xg<eU4<m$Z63Xm`ONJSYxloN&Q&9#@VH8B8NSQuMvH(#^Y>rBl&=jc%0)Pvc6D!M}tj<odK>!K)ha_mApgB1yOF+_03KbHO6eUm;EYwg_*G<V1CbFy@C2%3sFfCgRLzLEvrpEtN@M=xuHlQ@6;H6+%V+NU%l2C+hUue@*BXJFpHbasDp0v($B4iC1qNGYAH)PX3xJpwti}p`4<3v%!?!__{9Z6LJCXOsYEesY&5i86ts>F<tNkoN2#oTdRjHZm;bQ3dPcMT*Sy$|bGTzGy+C<{Km_8M^B`OoL)5b~&%C~lcX!g39{F8g9>0|c6J6;uzG`O#rJiB%`2P7&BWKz}R*O;AuJR-1!PZVqXHWaO<B4Fxor9fNA)%myKuLa}D;l2_RKM}-4>vZYRSm>n74o1{2NIc6#uS{-tezw<VFXPNjC(&<HNebK{Mrt2HwQY4yA<dKGkJ<y=2+5Duh(2kWHuEuR?ap4*oVQvt4_H<?kMvC2xbbqF_sQp_SIX^O_Vf2B<D`9p}S(%P3n|<Y)WE|cR)q!m%DhrGFo!1HKEL`m9i4p$$rkVNDtCu0vY}-nNmH9%S9>TgU6@Q+Z=+tbHHaARXq^8AFrr%fix0d)5jTz<&Z7NBurD0dg^YP7{ZgY7~taD>ZQ-{1TG%Y~*Lrf7tCQHg<AUvx5ywX)nP9wE2e8T!aLK=aY>S`U1q)vU@Cg<jdv$XeQg-I%<Nw2wA*QJGDm~9O|C5<?A;z^kakdhK9cgI!=Sj0-$s5x`m=rT&evIsVh)A(vpJicV--86k@x#(_7Eu(qT>4b#08Rb83y#0y3JGG`MPGU`>eyQrYq_*)&mTzd^FubqBb^b_hp-BlNZbw9K&x(^j%OP&NRTU)B`Wj*1Mrg9JdwQ>6!!WJ*oi}8e@{bVLo>d3&mqz<=ofSMuPdh~QTuQgCEg>dwP2T-`^}{unRelxB;+@g+3_C%cHX!gULjC+r3u9B*s66WoO{uy1aMJzq;lTc0FxR&dgQMHC->v3^w&=B9QKK&mc}Tws1VW2DWS}cBOy|5dDf_i{b08*WS9G9oV*5c%AH?gkv&|U&{TJz))nzY8Qb^oZvPcOLT0N2^l03n$Ot~T3WtSQ2d0bo(!BuT3wG}Nkm8P+j_rlJdJXDVA!=?soy9ToaI(kh{uCw29rZtO~o!i2SWW$gl%PJ;uU2^b`dX#W`fG24RcBtZF!5sG3LL+P2!^CqRVg}hp)ljk!$#Z>P`>PsH+d@TO*_W>qQ>gX++srxiska2F_KlFM0}bhQ=aAXpL*J-tZF!hGEgrX$pXlD%;xO{O?@+F>8X%Erh!n|d6&h4|t?F8Bi5y9Jo4Xz|+p8PVrrkGPff3qrR}Ei%o6`y@CnoH=>xh!2LP+kY?KrBbURGx$;3#XEicS&MZ{&8<kcwEs`DExZ$927#zFPN|xxcl#wyyINZx_Pz>R;Aak5H&lhthQW?rmJ0Zb_T7)hY1nGL84XPUYfqaYj}OF(QJZL}|gRD_@{JCot=_$<K}+_J;|~M=qvtQ)>fN1Di>vyswY8cxRoMWIcG9hhFqt!u&)r#5vXx_i>`Ia%}{f<eHl1O=#j{reo8#AL5+A+gxi3IK)NU9Z*D)@+Zsa$5*x?y;H4S&%~0k#6l%q*B*PlMV|~ee+$Lv+dKaZwWQT?BW{#Ef2rY-;Yr3y)cxfkrEq%Q{)==PHgNp)rP=GMDa(6s$|x<f{J0ANVK90)_DNNWA}EP}mu6dD?TLk-PW5;v8E`F$J~fLZ)6DNRzgK#lBp|9Bi<vn?Vf5rZv9BUIh$ob><E)b{G3wbT6KRPJvtH@?rQ^O6NIbKQhAKq`h1pml0;LT%mO)ER6r_?;KWI-<%s^s6Ewi94kr7lF23sFY3`1whN~Jc)cQ6Cvj_P?P&z=>)y|AjsMHUrVoV#X_+2;G#wi{Z+#FJ?S*y<{m`~>0*MgIc*3&G5PpP0o^Z7D@$ZIuC$29=1b1tKdRu4M*@zET<N4FL7pr*CMiqi*7hk|?aFHf<rnA=9;9h?b4SY%2K4y5AoL7Dg~^EMXA5lNhBb-!+-K+OR}hXo`S{uoUCPM2gV6^!JZU8WsIIBAg)-q`dWz<~nNWs}NafRVzfPN3XA5(EBSp9|k#&jj%gqReyG>(W0bzUS<K&(irk=WDhAUvwTHZ-z;TPSG`#hqU-*47&}gF1yMzc9&1NkoUrq|5B!Ai9gEhCQTFr6O`op+ZC;Gt171AfMUx=}hRSWadj4+Yj~tNF$matM)g2gIMOH3O$H`7&+_4rSEQ*Rwy7197GARxemi;BjH+G;-GECtna6~e2M(o^IK2~2wt1x27#y>3;BE>-vb)$=JLmXl$TuEr{6PWGPF1YlSm%r%vMUO`G0d!C@Br7US7RlG)m3qCop0hJ@r}E0EA{s)({Iv*zxz`!@o29wOf+^5>SgPU_qQ7DGk_Pt!Q>3*BT9N%{>>nxD=U%dcRM9<q=Aw$BQ2YFA0YOhzRf3;eOi*lIUp)TsJxus0$@4t^x$A*tPZ_wyiv`^&!W&3;x()bs_WQrNy6XEqwLylTgpenQ3VqAA{4IVpov|M0g$h)uzrAHYGNr3H-@Z;}(f698!a_8#ZT&Orr{NQNnH^Gzh;!GOUmfSW_tx`>(pQLB!OLF_HMV+WdWQ5@it3c{3LOy6powO>P%F2hkVLFwLKPZ+au7+vTtW#WbkWT|yUNU}RgZ*28()2SJeYHba7(WYw2_wUCu^<EZ(H*(S2(JY;jxz4Nm{KJIlbvOYB50^9T|G#yxTR=OxeQa5ls!tGK*QsJi9jGOW4_I4dxqfn-<TB@%<ehPk&sN4N_I*E=LmmoZGaKyR|gSHijcHX|cx|cgtHccXx)T7E{Zh#YE1kQ7!rxNh#IhGa%a;AgA2dzWD7T&3WcxXhtZ?RmI3va@eymOcBf{6kHY=#Vc*@KF;l%&2hEYv$(MoQEn)DL`OE%Akuc6)IO0y?#YUpG~}j$*>WKRFL+pyM@hZ9m|Ih}tGR4~FhmvwwixbfeAg9*b(rGY*VaJ9ho8T6pEfF_rT4KsH0K?PxRm8;_{-d#R=qI@z?@N7+7>0XZgV*Me^_<1qo`hB{<Ewrv{r36lx-1GkZusQLlZd;(RzALxT<-hLHu-YzkO358@Q;gGqUpUuTJ_kv0YJe+HZG<H=~tf5is6OHBIHAr;U2m>bJB;?(XyB=<~fU)LN%B?M&u_T(erFhRpbGTV$x(1wkBB5mF(J#}Qg&n5g-c-fps+Zno+s3AyO}x=oBKR2Em_RY?Vzx!>N+J5Z}rS@6p6^E&58R`t59`ed#nY1P*9%uMk#CA2-o&}_=Z<`9G0c&@AEobY_S+!mUMX~Gj1Fk38hjnn3B+%-t9D1hURIEcGQDjJ~@IEpZnLgG;**yUKLs-a{l<D;dF;EOacRHQ;vE)yV@GJ&VC{eO=~_YNx;gsft5c?ab+W=zI9^^%E*D!gO0sIdMSWgViZ;;7l)`iCaJ#}BzkNL8at#+Yu|e=-_XX&^%JY>4;e4zKE8Iez%~X7`6Rr=cOCG#dUfd&>rekVK+eU}%VAjIJOa+3h9>9hgnyL+bIWNK~BK2HEV8+9`~JfG9EX#1Bn1>om<Zg=!TrWUlRp5DwW6FEX)L5IS3bQ|yZUZ1p=l`NnqgDg0Bq-jzkfI&F~CwFF&OC9LgXK2t%t3qrRp9K5@KYwGa}3`5et)g0{_6=w2ptm?*fgecHjX0KR69Zh$HCuY|_NKSMd3&k6mlxfL&h8;k#lzqGGQKYh(sU}@(Dg#D}MSyqrK4JIE1*t|>J|nL5%uU9T%QcAWWD7_V5|7pQl<#x#_XWwvLFZi0#NNBC?Idwb>QWUX0Z9O;8no{BqkEcq>Y3xMQL!U0uS<Ey<D-kLX1d5_+TF>e7PZ`Vl`C|DId${A?35JQZ5s8bb%LS~kZY1=PNE=%U_xeituO^-ttAarn6#9X6jFs`u1iKiL1#B5YrC5~EQ8Kv6z46;w-RX<F0S%s)Dh!zeVV{d@%hodxk2iND8;pD=FPEk=`qIUVIDp_w!6B6J8k50x`#R9SeZ#LIBzT7687zqE~JEznJa>Zl@uk*7E}yE7iFGs<lQM#Q8rQuk|iJAIQ0nznR!l<v9yum?<!eaG&sctki^6}|4kk5Varx}llt)Yqk|q6R1vkcP*F;WO9c5s0Po)$syOGt@lH#Waxz6H6(6M6&v%20VuvO~urxHFI#hSKS{<><7@(U>5t}Ufx$k8fK9$TW!c|lmWSPjYT*-Zx8J3pX!m(inmK}H;7<8Zb`C<P4sg4}}T<9c=a@&!Lsj0ktMDN)*Y!1z$qI4uml}>9bj|7!j{9$Fu=6St21X3Qd^lEIJB&Frge~rWDOVXRpItI)Xl^(MK3W+FMDhUXgfT&az88{El9GR`UBPLM9ld-8$7%8mGTiV0pRf9UU2Pw@n7Dtz;mv=jS5^al<v|VjM5TA}^;)ez9CTTF~ecI;r^!eU9llo^z2t?Pnhn9<_9dUB+QT~^nE6DD<JN357=wnERrd0kAt5;Ts#?sic<&tMRM)Pu<B)b#V5uGAemx}Ty$Io5^{dX#zkey|ZuC&_`!uFA!+igT@rD`Rmjx$^7--n#TwOif8IkcR2JG%?4Ztu5x#6akhvvd^R>^n7zsikQf1CR)9{(SCuD+9z_2V+?=tftId4RNJdO-*u1t1+0I>vyXRfx}ZQO-3M6Hl5l{6*Sq$RwLG$tF+m4n?)YdeSExm2R&k0VQw0!uB(df3%TX1ut+Q-fc6<%o3*geWR$xmTSSshg^`%1ww9ZyI^d`%D65P$L1R?oyRvF(8s=djDx-qr&bTHzbZWd8YMN;#lx>zen)^*Ud+VFowW#vtvKnBp9HCW27Z&JoP}f=AY{+5PCu{T8nvaeXiQpvdsG@~LR$?KI7-d<6u3)BPL{z)Gqk`s6NGz=@3lvbne0u%Ab5ptApT5uMOU(w&D+5CKpJmRGrFVr(MzV>hPuSjllT4B)NXVqmER&FL+nSp$PD`>LPRq>2b+Hju7uEUP(XDC`)Pr{mt3`ibZS{H2j|A$cNCcdL-P6KO=Sk^rd~9b}&eG!3?8mpFf&4FyzDvVuN>hfEYtmDl@%jHVpR%5G8G29S$K+@(cHELf6W^H}AT3Yr7EXgpQ)-M&6(G|`HvOwI4d$@_AGC$T(;WSuSupe*{`f7=@2y&EM<%U1`RYH4MWox-@uH~e<EfHkHMjg%O5X1MS{<K)8d6hcU?w1=>te)=<o`Wc$=64=x4lCNQjo+CQc`LbMv;V{L<sDqc+XJzAGqOZg28dmvJR}a#<IaKDWeIH`1SYGL_>eB&epSk4UP>?vvc(G+;BA%9a28-^Lffe<FBz#(Wq^!Qg%E%sc2x<W5n72&z_YJe4Vs2*BmBnC(%M`C54XJ5F|1e6X0zS86Cnj!7(F;W{k{R8FKTpL)IIkyLg+x;=@C-5o?;WJNMU;PjuAP*o(Q?QHdJp?F!u;p`UWY5}!{xqP;XpxZCfc%`*o4Z;e~u)j>8*Z4<6*Ow!0Ks`VZ}wP*IC@k_}~h+o2Vj_7^d2Mo3&NaN2+Vs^3?j4jklvOk3)Nq={U6;V7pTfe6KYcD5dI^y(~f5OExYoi%HRDR{D_r1{nzS|b3|9-2b9qSAHJxSqF!<h(_>n(Mm5bs)jIn-<1pTIjzu!Ik429-a|PGg^l>rW71aF^lY7cQu7VVec$xdKc@zW9nXrRoFfjO>ZjA&=V;i{RGo?l#Gocg7$p`w==d!xo8`TD6TQ;ZXo&s|acgCK{{|X--k{);3g00PODL%B*Fk29Zgm6g#+Cj|VM3^hT;`xN%^&rwF~hI_yQp#Y)}FLy2F<)^E4(|F(i<u>S)yS9`8lUwZkL5jACh715QE>eZZt@ac$zjG##uoaAZZsfhf*{m~7LtuD8Be?C27dPrfUsshLE*!iKPieXAB6@nB?BEUg6khoC<ih0WGP6G`X=5^ugnC$9t*txE3xrgM+x|DwzM<}8`8N(OpklMR_jZ8>$R5Z=*=Tzg`X;ack1bKF{=_k3A_S$iMDGal<B_#B7VNcoVsOEIj5L&N2r2Vl?0US$kpyQg%V#pz+iaySNo~IDtxEi5Njhl#D8BEI%#xR|4{rEWAW1zp<bnMviD-;#wn7L#epu>cV^Lz90@6&911O1#}s6iFv!s8L^(Vu*xn=L5<+9lUR=Fv)?V2kD<^tUZ7+Et4TO0Avw7#=&*OkwqRq1HxVB>%o(7!rpdP(G2uZO8TX%w2itbW;<fY4Zc&$-AA2CGCMW_2N^<+VLu~MHllk%Q?`T9kqJBbA2A&Da1ot6o#1d(A_SQjZBObHgO0UAs|`RnTgv26OB~?W-=6gC7ErHKH4=J$aUWhrhz<3j%#=mTDBEMQkocgW@>hZl5=cCp5E9P1~3AkYIT=oIRTnX<``2km}FCdkqihz%A&b8FiRtff+5lAI_|+Av&;-lEghCzT+5Ux8(~4OOW4C%LaC}&8V_GR{F<?8jvoHE$^6rDaOFa@sa8}`L1H6m2~ccc7Xp6vz+89u-EmdYy;6fRlpwt5>!)5ra8~s3(WFC`m8vw==3#Fg8|Ei?X<@EYsOc5t=D6tE4s%ysa>tYOPtg7SbbgsVo{C5{7REI>hFD;49+62fl+px39o-v`e`C*kI!K2o3qBcg$dqKUv^rr}NU>2dB@m}9%)ZRalK-x$n)b7!_f3n@eNwPkVlb&hv=6F4s~klMQ9>-KFTb_b@WXl!uYYXk*S>!${Oz=Zo=dj$-nZg%xBGf#c_>V2T2t6`vhj?EqW&D}bjQ@Z94SRQiQ&5sdz*Omb9P+ZW0BoF8*Gst{(f~`d41=iDqQbnq%EA{FWrQdD&Uh1Ui}}f-pjvH6mgL|!6vww)oAJxd0pGZyZqqqbz<>tXExbmXRf6u?sn(ao`O3~I$aW^gn**@o+QNhK}InV#<3J<@b<u`j~u)3_!&6$$G@_D+pGMQ?=<FW$fzQwfg>q>N~VG~W=cw;6hm0m(*$M8EfG;`XX&iE$Vo@h!?$5=G-WQ@sbB7%VK|uVOKf0;R#8R`rEA)=TKviVW~VNNE5UQ(0}!#_Y%c0D1&W2`1cPFGSsrptjrRt)YOsgI{*!rvW&gJRx4n4RoOwF+q>CybqGZS~B>hmtfigtXD4?bSGcYJ3V-^}inl+rCugYsu8@5BFP!t7=6bvytYM2GgiG<S9%O~q$#ne?1bE3%``(Hlt=&Q6}2dJ3C#6*=ApsuJ)4g}TRH;`pS5vGMMjhSF#t()2u8f}?2X1A4`4OduGDPL$;))$>dA~42u%db6Wt<X^fMI5zfRH_1y<oJ-C4lK(}iYD7dC_dV#ueS8q#1-A6o_B_x=|bDH1&ut@`@5U8=Ah8Mg@)aUU8Ph9HISF6`+O5}e!Sq;g-a5-#my0N_g!U3R15Xbd^yq3y$OwEm<gTG$NiXdj|j~8oByTfuUqG2s$@}3g<%5`VSRV2Zqr-3|Gr6sBg;0J)Q`-}u7r^%%WEPKSq>s7>?XY@iT!IRV{>y(o>TeR<VU(EA8&tU@GA+=t9%9B(U)*Y)fdR_Aa`e~i-tZY!PHzQ5)T&YjOp)-J=}}V&R<odBaJ`QrSF61GoFnogk4fIt=Y>%vQAyx(b`eno_kNVxz2Gt8coF}(X`K{3r~NAg`aU@26vE4eQ!7R*7WNkXdQaV>2JXBv(Hv6LlPTwWkO_v=yka+Nk~ZujiJ?v%vRX>Y}Ar;ruVG3l$4;`Qk}mxIW4D*z>e?U@4q^llI`B#bLzidL!qzu$nCTGwpf<2`)0d5x%&9tW<m&K<FI^p>*7+3EBiB=yQ!S2=C44<$5zpF_d}6Ly^&~4osUdLdK0*QACpnaesM3?KCm<gN|GP?7+n5h`*jgf+?0fhrIey*#26M<Cjk|NnQV*r3S)m#H8v&CX#2*p=A&4$hqpcwZ)bC&A>n}VAUYw`YpA3I=DyC<(0_i%PTy@8mE_~=v5s`_%$v$5xyIVbi^;nENT-5s5GrI|WHZyQ`b$bz6>j@z6n>pbmzj?`0Fm;N`8$toS)HgLbdJti!^c;EN5?VP_}9&(?9YVhhmR2|4=iodo@h<3henGRld7EwX>Bc79^#ou(G%-$75p>au118dH+4s0JP9ex%CNEH$Qtl?4x%*Es#x=!e?JFuH$3{$zj=9z'
  b'X(S}dulEyU#Qk@MfeB+fyqwM27ctZ&EqzAS@^@z3N@cYm+Ke4(Nchxw4xf)8Z;m&t57CFwlT1|zu-;LAeN&0MFbOjqOWIN%k4vw86iD2mpqi@TiqV_2Za=e>EEUZUD*kN~)SuT6mTimI)bCB>YnGqh+!4mbd2OQoXhTlA$tfoJMU?-?P9n78pptI5>)(B^#$18N@Pp@fn6{-(+fT#r9o_bK-V-Iv=ie9$VH~*f9DN^<u-$Qv2;-yDva{Z}lV$={kjFHnq}x=I4)Z7Wm70<X@*?ed^p=;fv^qs5Ju2rjwqqp8A<`)A*=FPiUg0vLOp#}2@BF^L+MW+|Jmod2CCK%ye^WxsRbP%yYbheiu`Q$}y6y_}FINTJkzECy1dx?<Iu;gSyP1Up_TvPN-h;9-KFD?Lt$UJ))21Y8{i{|FtvXba!DQk>CgVvBFc-ZafK{zwSiG1I<+8h9Yp32*L|RUxNLrv?t&_Pi6GT$meRL1U!}}y6B5x8OalBJ4ak)r+x5iwg+fG4GsaA^B8qV%`FRb3HqioqJSL^D-MPS|^yrNOt#8w}@Y7C;N3?k6au{6^TWI4`?1zi+eroldQU!HV)_qEKf%d_HL9V?7h-3UdzT~*uuy28$DpSM?(`+j_IIvNe;vdCB@QMFU`^z+TlZ_nvu+2mXLl_*(}_J+8fBqXoHf~1Yv%+?RA365H+RYs*@e-P?9tZYg%_Vro)Yv0h<I_Rc)&MZ{(DpE<0!ipS8wxEl$6B8%#?Y}+sdh6wslVR?8yaT}NS{9*`$ZZU>t@sSYWkoxEnr6$c94~eJ^Xue&`01RlM|x)creB6=Y)ER`f^@{%Epsw)O<$FM_z&TOwKcwj&i$6^JSW6-x=+Mp!}xZzVHINO!HEptuYB{nZj^azH~x3~G<MDu^=h&$Wcu=r+`eh%w7eZ>n6IlbL=H1bi_w#5?ar#q=5$Vc^0lpG_c|V6jC(BOR!cK{maQ~}XOa~Hu~r2Qc#8^mF>0t<zO|;3(>G|>iXJcKe0q#eT|8x}J*&dHVmD?)n+Tw);O4ZgH_=9@R2|b(jg6#N@$;{(>pTz7S(9^Ge?MGw&xj8BhD2Bi2{6b*-$!ey@Um$0)|=_kf6>#ecQBF?Q2QVA%k*>h`aencR$*yY-weS+3UbkD7A33FB_(V@FH`S+3pRazC|s)%;D08*uztS&kYW-^8JJ5FRIH8{Zd)H&4wr{6=uAU*b=YZ`CJCYmM+I?1Y%9&t5mEC(^6<VysPvRlBbb+q;lFN?r&n(_ezItBfK&5#HzrDCRtXZ7aItV|TN^yNl~Am#Vn3@o`J%ftS2%R8wv6+JV`)^Ps>Ov#RS{K;Rw$`jqPx$Ty=)aV?Uk7XTK3&{=@iY`e%M6RiLqv9?|ym4_`4*Kgeh^fP*hBiF_AOWo%Hq0uPfkqAqH|7S%Of_Mi<@T4}D<0HI9<TF*ZdXGNT_H`}gL1VzFc*!YHs5I|rTTsQS4g6rq=zRaJ;6-q}{G$3f;-de~VthVwGOv>{q(qp`Z6{hsfs^*i5`y3%}vHEZ!JJ=&~A(kfP?YJB&Q@E-TCv0PEjaYw;p-kR)17Y2?hsOqTZqN#kj5j}eZ_B8dSx{_r%LoijF!+8x#;fj`s$11Uy;L?eGbG1{Z7oBiAP-iGnQxjGbhv^O{OmrIqrYM6A8#Onqu00AD*7@P#vJ#{|y=ptglz7_{BOMuz?J4ua9(Bz*%2bK2sq&jVb;dPJxg?uoBOMPBXuH<0+s|0Wu;QnKeR-v)lt%bk>}amDs;AqWiioJyr3N%~jSfYLlQ6yexGOY?Lub3*yv@h5oY`Tf(XLY+H56PCSgai}C2Hkw+lKkc&Lb+gmlTq&54m$#b;xf_<*HgQV<aS_jjLga73B;ug+sU2O89ugUAZtn$`so})$a<c5K*ROaRRyp(c8P$@;_}unK`G9*&Zi#?{_2VZPt|+GtuHfIFZQ{V1TL%1(O7#kj-kaP;EGqxdKw@!Wk3`<Jt}&LP>Vzw3`u-k&TI^h_oijws9Is<xIFhT45)#Bp9)!F+ooz$W;`4b4i)JK-UOEQzopfG+f<{aF{}&S(>7jHC_Jyf3%&_9CrD4Ld|PasQMi7NxBrT#JuLG+bM}9nKZ0Na;IU%M%80$I@ruMUb(korrFGPuwzD$*{J(YdRGIR@tB&?Qsh&Fq<TZF^4|n9(@PWm&GROe9}hBb0>~fV_o;nqR6Rb1uHoZEC1<pVg0x3X%(6x1y`0Ch>4Mbl#XU5ozkW*%yGa1SqZjnFIAu+?99dZ{v5ROdV<au5x9_{RgC}>xu0=8yWl}`|@2Nt2$|%$wR7pA#3d7hPLpylI`*!%#C3ZIfWr#6K%Myu2XOGK$slBP!$0xm;fOJA&;YYhq6<qO}45djosl4XacpKPEXr_*?<W1m6M>*0`4(eo2zs#&0^rDhO$%O7!#}%UKCbd#SCK(Kw+ml_Vy8|Oi1$#cIAr3tHsMdL*XqQQ{+(D4>DI<Ns>CV#lYHZO_)`D9#<4S9xZd$8{yf2Mnw3A-@4)!Zo*Gj!20`u}oO?aYWtBtiz^Gka(7WSB_v@b$q3|4o!e6;U!qG3MRACH>9R*0#7fvL%2sPo=-@zJ|R!Z=-aP9X>rAu0=ERH-ULe)xX!j+wO*wG`}8Q|6&QS+L^RDvG|#I=V2PadHAx#iAS}P&h&wVExW!jZOg)(}~knnf~9mpms2ZTE_8tzD&PgHG@a)oxCf_=1Y9YyR^x^UHDg#QF8rE>$Huu!h@;3@aW^m*-nH_5RxH^EACc!B4b)5oAf(Zqgh)O<E}Njc16}_zUAG?#<gu{w9LhNI7%y&<7rZ5SXxP%*fvmMduN>JUR&pzn3`~{T3W^0W-GW>@j|}%oj#=g*qk+&a$Fe2@yJ=N#wbWDGo*dzp)i^Q)?A-KAIP$-RR}DL4_tivel}zDVej<!?fOjFWD}xEfJu^RrYq8f<X6keJG}`HX?$Fq`PZEX@Yvw9dNC=;-p)wN-tkWdHW1z&`X+PBD-~1M?7=(V>sRNQ`E~EqtQ49N^>O8#B>cS{pt|#z>6Ub`yOb)UdwJI0I-C{Z{8EB37;T`wZYCoHL=-eM_3Y|%P&BF*nBlAa9tB{p>sD2yIg^S)h?uw`_}apXxlqwj6OD`IEPd0wIGG~LWm7GS0-749aWHC?%*rNeB7)}o{;xbDg%=#hCZ=LR#eSIB1qzgBHwllHNz6=9S5&bTVa8R9h>7W}F_t=JC%xV2pxX{Q4$qmi-oqyts}%cdw!u!D6a`V{-t}?X@{(*~t$I5BcaSswdSmw1IYjlLb8`CWdAOvf5-&4%Qxb_|n1m%sq4d8HyTbN?9&caAGe<5_p+p78=tsw|Xi+)7#AWM<E2P~zL%UdkOSf-*KF>du&G2Ogu<NNOViP-qp+mE%H{7R5U&4F&iu$P3$eE0!kwj+D?#OYtY=U>qP4j8n`FJM?bIh$N3#YeYrbO)mR3Ey0{(rx|R`gmV&JYx1Uzh92?5kF3dSPle;Y(}2r9A!TXKUIM7foMKd%fSyo~lK9sh@q>(l8pcF7iA`h<5Rf?XBcXJo)$SBZY^o3}4ge8(4}~b?VwTkXW|F7a5xfvPg8n;*F0nuR~E$Oq)gTSrXe0e1-GYKGA`OXG(+2TN+BgEtg@_7}atyPucj_%X@duPj5cQOolT|P!udjt(9C@%94m6u30M;82owaYW?uQt{nKB?=r1Wi}AV3b@@QiqY)61Nf5lR&ogLEq$B4u88ij0EYq17UaY7Zx?6hH^4SmSGD^T0fzJLJ>iqra>xSD!7Ae<_NPR8XpzgBopX*$q<W4d<4a#@yjv1<Ct!-$^YNUh}9<VJ{F*ABSXx9a^j#&<qZtOW2JW_U46*a-j5|c0z^Bc&grx~v9%oR)*6AbUQ6d0(SqFI)myI{oY<DvC4Q$`hMQ+1-Q3Xp1wXOAJIiprhq&uY=r2)AdzBunLK7C>Eqg3vR|wNfIbbvMrnZYrOtde19ybyZEeR~`^eByOsmF{p-g!SU17U`1C!9&~zr@qW(RQH8;-^9h34d#G-k-VR~SkUbr{iJ*+AGODOs=2rrfWmEaMyl*I5V04<JRr-&69sYWi8K$fwC+~IdtlRnHndmjD;5ikErgXQ0a%fV~{}N2k`}krI*`B^S2>v9*zE9@k$)4(j&P@#Lr&^P(PU>Uudpeet`2Q|;Q(Sm(>n?_c$YbBywb$;~y|+>RdCysYpW0L0ePPgTZxP}A+Eg8!E=5!ZsjBjI{u8P{8(4pD->_jB5WOP8$>?gI5Yd~*&+}?r;u~t7#_cR0K_kld%NZU{e*fzJ|J$Zd+1uiWn64pgtJ4v+pZIrgYE1a{pNZXglcrU3s(hp;aAY>m4P;S60fkCB8~yp|oZnuvLUnsiL@388D8TN?Kaa~uA6EuKZJI$$$`elr7|cl#sV|>TX-y6PPTv|x3nECXKk~n0Swz^XV*|9_Y}@wrS!Ktd<F0~d-V`+j*);TjmvE(eP?LPW>&IKm3mQ1Vs@89o*hho`FXB*5Zh}a>qoG(Ck0KpCsQIQ>Svf-*$>rX<pd!!Wnm&Mm#_o&r&VF0nS(KZ<57->sghBE8tD2rD=Z&3Mlg!0ts549XcInak@a^0*a(!HE!;h<)GH77{jS@@VT#|N)mrO5u%%W^`bFFPm8{hMa#Xr{9`xeNWkv`FNZnX%9YO*z|2dcZ!(ArWI+j1I4iG(b*p^X%{4y;A19l9Wuq^@Yz)z#-%YSJ3hH+rkPx?)izJ-B@>2`kw&^$nm!maLCf;~Q|*$BeCT{dZ4M{UKF{2FAX(;u@?q5o~0n!K77j-;Wa(kd?IvUC4slaj5CNM_gYkOTEO73QgWp6MRy<PoMVZ258`vi)tRVhP7!CML`+aRhFz1JJuRv$QbGO)#nRM#LfzwcA_59Bd9V6S9s(uG9XcsG7#a?XL;o2?eo0cM+8r|GV;QsxF|^unEN-QrnLFFZ0`h48}&J<vOuzs?Mq424*G2-B^6H4JmLfu3`>8-t1jlB9+ZCDIqbb)b2HPYZg&@oT*6G30&|8^tFEun5FrUEb)1O^L0xG%OlEG#YX_oJB+evVW?i}wNiV*0YumCXuZkILKTw<0Jd=8Ch*w0N`}^O=V>eYF^3pa5I69g>G>W#<e=hZvrzd8#RY~1#N2bCo2pV9GEc2jwlIv4<JbEivg%a31VKFwfOID>tKPIy^k)ViEM;n;N=IrHvE?Ys;DNyP~eC$2Fc<JKnv8+7G#q;^~-iz>!E7{CDw&dH6bMGOsILhp*+}*h)K^dVdmbfUm+`%b>QMA0iWU?IA^PX|J>hoF^_8_h_C}e8-qfKZ?&eBM&5Y9>-?Tw;)p_VcD7Z>e?<F?M)=+3k;bb+Oj#*TM8Js!)BaveJBy*r(**6EEio<HZ|vy=_89LvKd9Of8V=UFiZDHaLbw_+4TD}GY|W-pw5MEU;zd?(xDem@T^nB^ME$cJ_be7OZjZ;8n7A}3$PAhPs?m0|}qcF{vpXVU*lpEKo3s&Yr8Q0c$4{t4b6ER!gq`*hFF{@pDf+qK^o|9I9xQBK`T>QMcCh%L|KeZi)ZRH576WD{2@qR^kV`MhQG0SmjJu97UgwThzAj#67@okc-yU7D;yiD*qYdT~lPq;w+%lh;$cE~%KpEIZ=`nq7J8t<Czksw^rS>^otm9W#0wN`{zXB1KeiJr54JjvVHKBaPjobZQ2W(u=0@-^x>?CkUn|35uFYsdu(J7gfRAl22t1xT<gzXgtdWcSx#2o3Pz0GL<JDB+_eo%__3Xg=*az6Ga+XdX!>nBQR~WN0^~7fG!&1<&Hf};BPe7Ze>TVp1Jc&GHxz5HixwC4%<;e*3^qqaSTkl7m739^CPX?g36YEn<vbuF<_)0KW#kMU9XeV$#l7T=fvsh(o{IqF(|<X2Ug`eb{*|X(34Ptizyc59b+zH0AqC&O!)iW_11W6Sg*&ygvKaDXB9Q;-UiKYJTscSoTz=Hkm+TTfk09r*&L_*%is4ksz&6e7?Dv^bj>yzOl{rhYlCiz7#gYwgNK*hZb-ynP}A6Qqa=xQa5AA8fS46TK|*)=`{?I)l&^!F?D^iZTkUg$1tCL1Ox2Mm<2MuiiElaG8j_U{g1xJwX(JymdVXNk*SA{E)}+xYxv91DN+O6LUOxSxn`-AKWyG~q$9Os@O%O72q6C!BCj!&(yRT~TV?!p%;o<rz$ee6%5xDMfT!0TuJEX~`Vl1mPAl9A;kGH4V+wSa|zI1w-rmoaRsr^z!&(h6WTe+)g4Dze|&rEsw^Q4F@co6B;@Aq1jch1tl)fBYz@LOCo)mPiw-JsPTfL0uH>IX~P+oq@2U%jMn-(K2C;)9Ided7G4syn6z96%%q1gBB;H%S2qbIu}1q|;D8?hj7L^#^C~ZrGt?=eO%w=@K?DKha8TujK0AR_c6phmW|8Yo*=dq!J*XkMYkfK;!WE%QsyIZIVq1g!)7#OZsNDbL7-_{&%Af;~D8VKF$uSRKC5YvpgV@A$uP6dnh*2bS?P(Lqw!q3&WJa^QVN`Kjq*$A@cZ+m3Gl_p0ROO$tYb{SfT1&O$YDExsv<tS{1^dno6~(TbFL)=Z^YfcM;#<KRiptJMqt9^g0{JE3@dH%;ClBJ9x$RxqV#H2)vyMI%XC&+`w~6t}ya!w#9FUqVSm~!r|7t?EBrylXLV#Ws8M`l-sRfIi;TCA6oN!hgy-VX^9QAKCo^-3G+f%%g*2W0`a_nwcpoOy=$7g-Ls2z#o=3A#U~NUYGAB6dcl{W_fo6L{OKm%blgIIvZ9@qK$lcsL_GLAy<<DKDb{YzRGi#tG(27Uprd`=vD`<X^|qAv{Xy5)&MWjkW&b?`?nhT{{pB<2+rwG6D<0eX%Lw<c(hrSCNrew7(tW&Z_Uiqf^Ej@J32hRM#4O4DadAUcJhS+6X|I8mJ9)d+m6TRK*R<4>y+SCeoi+)!h3vqVx8IqCZj)!xWL`0txhXTy(ucmy4g2psTQ$Seg?5G{khaa*Qd@QEiCInF?-f!c3CB({9-8s3N&dfl@ZTTOdUY<S88pR3``(q5ZXcI@21QX;&@Wbm;&jS<7tQNgqgaHGmQ#&B4~uoeyB5uzY9&K|GQlkI?W<UHJzEluWThJI^`|^<{CiSW)75p`#OT@@->oX|JmJ5-^lx7|0}&I)UEK<iRDt_SXdNc%jZ&=VS$fW#FVXL-Rv8)LLOemVqgr?6=vYR<0*Tk`tk>2xcjborwl7{dUnY&H{>9h6qRedd+162b+D(a5ZOf7KXJ?zu<J+h{?z6`{>)WkHi%!^MBB_}%h1PahlwO=l!@E+H(nV@$_6g2PNa0bi?%xCIAdK16L0^BiJ!_@z^Vcc#gP15dnc4yRblrQc-S3iYPaARyIO>vL8@~RYit8Ijm77<~F%!Ikjc6Guy(FbUREa(IF7Elg?{i%t?I#|TQwDXR<0abTA{Gy0O|&ho?=e`0#%ftEloGllGBRFo_1I}mXu4MFNgDFJ_pX&qu_dw!35eBLrQd{KyJe33CmQziVQXC}53u&V3hQ<H`bQb#4f=<VfNg_grYbgR+y*JyxT_2Zsd(8-EVAuXLqwS#G%#;4ExKWtSuut%*|aMb6MQ?p;egi_OJy&4g!@dcJ0be5E}u>#6cdz_RCQbSdTG8}!~J!ykvwGfo&T1}-mii+sy^568o<?gJ&wc4L!P~kai`0r_4)UD6L=bRI}?3XMphRy1r{Z2Qx2``JJpbp{j9@u?_A6npyF<kBv=&<GGS>7f!DqyK6>Wo_vPiMf84#-W3?&6>{@qBMaMh7SBAcR-Bl9I83_HQM0IYOt}vr*j9{j7%|lakBqu((Prfa3w@x-YaW>{&;mkG4AY5@C{x@zl(&iI)&Yq53)8{>5z1EX*S-i}<H<_vy65g;fn9%VWja!!^y%!S8l>{jhF_v6I+^OfS7oUD<^A3u}xeaw3YKuPpxYs!{aX`ydo6g8Hn@?QR3~DIrx?zZ0b5yx}iFwRZ1US}W8)*KWs-NB0uR-ZCnUoPGDiKNV5}1pN>f-}W)iLC8l$?URmEmb*Wm=*uXmPzekdoW0SE*KvRdWc1O~#^eIK&2)Zp?ygbmU{^j51x>oK0ISb**BWTry$AnqloA+p^s-!zg1e>9;2AF0jZMYYb$@p#7cak6g{`z8%LR(-RC77l#>-ZhRh%S;nu|M+hjQk}j$BZ?l(iM+JPI{r|3}Id2@qJl4Cn6ur1CapR1wf~Jz4y>CWVoNpzC`DSlML0(kViJiOeU5j})tEWgBM<_OrXXYKUaqE`<SZ6d`;tEkk52hFI?%gemb&ylfyL!ftGwkK=7F3Tnv92C8VoUaH<u~nNP~>4&jTpBmOS8wsH+cq+o2e<I!L#G5#34#WMIw!`s3QX@Wbl<)o|<H7>po~IjCW;tl@TU0hA3Bey2m-Y#!%#(9&+tEdO3-rV1hagu;1@liSQCt#7gnQ396<TBIS^ZT{eiWa=F9G?@s-jyDEH1nDuOEDWc*@JPw5_?DxNB5K2|k%!>;llGZo8h+^);=PMJhS*;Z-MtOS3Cc0cEn59EVV+yR4-QpP?x!Fu-7j{-$S46SVdQrY|wv{7R$gB3?!-&$#))2np%<%&e0X$*bb;{R41y*uL6<h@!KdzNSh?%BV>rWU_euhAtCGr}aVQeP`h)E4!a4sD4nKC1Qh^rvE2<GCZ#>*1WQ$a%InSn@Iw>b_OZ>=a{9Cw-9)rHVLtaH&q$CmjSu5rE_hjogAJ}`5fIFVp1iyamFymVX4ERCe7Z6cX6ryyvEgyy&@GAx^KvEXx87#`g)>Dqf#sc(6M;}G9jH_8jt;i$T6jKpGNlSbzZtqx`0<U|d}jka`|t$u4v(x7y7RP5#uIm%-RjGeMq);WayYHO-@;K;De>srobe4`aAu4zH)_ZfF0W^5QWRwP%4<CpD+jK_UYTR7M~YdcL^WMa5gDD5fYmlL?`3Ldw2D)VqeHS=^kqNtHObe(t2G{>~uoXNv{ozZZf+KZOW=3zRt6c!@{>Wfke<=-y1OLvZMD3h(3GO(;|v5`Q1`Nt0yFOMD(+ha6%?W3`xXofRLC~+h=<%HTCV#PG!mbr3m5L6)ry^*4aDa3J6p-mE3Hr705G51G^(^g5lbB>#uB8Mp?jH+`YCV1<pg05@k%D!}7ZP}dO4(yfEOB9oo^VR(8&1&^$zZ;aeUuOHT;yFxARejixPYlzf*uKi?1|Bv&xM03vF+?UhrNOMss$vT(F(#dUuJRvwFv89<6#}&)@s*MuV=O?>%i7UV9r>`sgOZkHQ1+Wz-n)8_hzpk$#1?qi?eW59ZK|S=ucZ+;tc#M4nN(lnH?K1y3SqL`Y1=$BSfGe#WK|TXdQNPzZ9Q8TjFr;mGIH+=2Ui?2L}iC1)N6f;&MRXYq#;*LhL+D$hlIWNyXp<r)}_J4SL3K{YlfhVcTJC-H+JjhYrT~jY^KDpRf;4ihE6fZTp4pDk)hO6wKR)}mt#?EcuPsyEa|4vitdsg;gYc&5bY&!`S0Tm!n0pg0;*we(|k=8PXeTj$WlRLIVX;1=D@Fbe)ML<ib0B^vm}yLgO891;^&S|C=yO$IB4W16Nh0lRDz;9>9ZTD8Na*RI8G=pAh@Z9R}qyK73=C1>y{oN`hQ&XK7{JTG?gQM`IbJ0oHQs)sEUfnfKj-$nT)?lR72w|<+~mlrb7)(Fw-=c<&;^5V0Ej`1na74I%+H`e-cW<bE_b1U%C>yMIkTl!&p#Q9AT8jHBk)*v@frG<ZSXsBS`|ghI%u{H)xRJ6cDM5$iY;K4G9qAE0Tc`K-B|4g;EU)w1HF#(g8zA(7cc{a6=&qMXkyVvmKoz>)?k*Y0^UREnxDQtmdH&Fhm6fi#Eu0mu+U1E1NJh>J(`1(O`-7X0R(B33kA#!8exDg1ufj5On0qWthc_iJW;&Y7tf&WW3s&L_|Q<Gy!XPon4nJ?5eX5w_57_>&5ZwhWge(!Jd;HCkxhbRTR=`B}3z#ZBK((xN4M9k&iZTFa-#RB1Kh_jx(h>Ozh2baTs1coo{WGHc6pjQax_#QT>v3GLrbay27WtxQbL*2-`*}JpL!G&F<P*U#Z@YN5k{qTYkL!X8gLhjS!iQQB*VBei^iWN*=efeH)9G!`t%<I_U%E6-3e+ZcxO*6;CI*t%9ceBc6{>Q><bu!k>P+I{D6bk(`dTR{O;=<X4{E4QjOasT$jx=zbQ3&Z0<2>f`1b$<b{aS|Rz(IGyGUdd{@%k(X(%i^mzX6w^j=iyUt6H}802nQ{De(xqYPI`7NO7re~Gmf-c^u;`;_9GJJRUAvo{r83#Xc~KTyms2|2T}Ev-)92=58nEM!%^fX-pmKrDtlzB;I(yf5h|M^lxhC4Vi*l|5q}a_cA|fbio9+;fn5g24g9~FBXPIHz@PU(iF1#_)l1d;mG$2%(l2pZ)WP_)si8Il0rQ-_yet!#^c)d2TuI3ipzQ~114o@&o<1to{*Gzl5W<Bofsy_~$@8?9_>b<Cg*oah3*EH`Znn|3l(F1yLpJ#Q_bsz}Rj{g|FTQYJlBW_^JBWdvxdwT6Vl6tM)+|HAg5X`zDHi#-BubE9(*XgKHeY)#vMqg*gSX-vDL@u8|<<>ln{uHh{e?37uZqF(nI6+rM-Pm(pxfv~ay2boW`QC0>t?e{*$v3p4mZs!q<D8-1%fzg&cyl6`O~DoSPltDauC0p8%dbDZbC>fEF=bxP>#JY3??XScMAJ6T8(w{xqgM0Fk|HXihzbHRVu~@*R@asl=bh&%(jC*UzaBHLUFpE3HX&Ugy!_r8<fW{0^?`BK8d-1@^8?u_f@yMbPs+-Qr)+{CraU)~x0ALi`&(H)6ULBHH<0f*ZfN3N$2Ly0E-NW4q@s3GOw^Z6m1f<MR3<_}zRqm4CRF=de~)iBn)GsAweRP=EJk5CxL{|y2SQh^N)@J`WKq{Om2EQYaz2y8-5NwRp=?WJ^74E&yls$0792tE{Vc;RiYYrl#4(&e(9RedjLV-=-R6uh*R=ah{yXQch4Ch(%cQOOM`>8mlB*@Cr_{K-yym6dgPDP(1%PRRtyzK^5@oyn^P3u9t4AI(vZ0og#}vh)kqNlqn^SgLK(9Txx1&KIemB0?KN{<-({pikz<WNlIqjp$JzE9-ImZiFd1rM=BaKSYE%CAShc9g79v$Tw`f;8eDb?d~EJ&Z#^G)Nm#EU4RLU3tg(&y#u$Egq2U6&^Ab$hyMmQxw0h{@uzNXygOuoFXUb~{L%_9Bvz1h!nsnAJ^gnbCPoOLRWUj7jGBqRt|w#wJSX)KS`N)@g}CgTUqj9}}cXV=**Eiaq+G_cou3Qi6Qv#q3*Hu~sO^!!>}j=AN`@IBzl8tBh`8YiN_4tGADixGq#9nZjELnS?nGc$u!U3F;z+(|p}F6y!I^$a9bv(1z$ZmR`HH>WKWU?J}pRq-jtn1)%H;R1_nyKC^bo?DLAR4k3f&gV{}yDuW6<pIUiD)p7!ZkU?=#wi^&H>t;>%aLk-8YRxq&RC9ZtdJQY6({eOS)jAuDd#5uuN&8%{IvCLd4KhnKlv5wo{{|Yv8Mt)zB}0LwV8y(1ci#;`3cdGE)zR>(7re4GTaXkKqDdMUYq)}ozoP2R(TYgXsEt<sKfm67j{Gp4eGeJvVW_Z9nu<jCyfP>vl?si=UMEu?*_ppW=~=b=HoD|uM3Co<En4kxy?a^VQOn9)$!NxlM#Sk<RXf$|Y^9GLG6pgkY+8A6w{AKa0bpaMX@RVvnOCMFZJjXMZK=AMq!OLDl_YL`XtNP%p@`}Y%H>0Q);?O(23ysv+u-Z7s9+!p3M4x|h*q{lq1hTx&)ds%_I!2IDIeM(G>kGhA;Cut*a^cW6&c<8EFEgsi+k;xjOc!iTplA;1c`SXrkcp+g9cKJ5sVOgvW>o&anPGiFg<Hdbd~KWlYaf`Xhl{LM94sdlc>^oqg$YETjv><O1TviBC;h4@cehL_gqGc_Cy!LJ)`Nds?!*xQlh1nsDB?EHBDW|5~Boh5pB~o!&hQewxm96+v&QgX{5za?V<r#0+Y5FFBL(`W>0H@uEob>8Q=N)d<&l}{fw@^fS^qxB!1EOKZ(*(alzgr`Bg7CbojlG=lFI0MGN`=Dr~m-gCe9i_JRu17?Qhxpr8(a<c2mRIGL|0ZhhA8NTs^$-{BI9XIAEBl6R=}9fiBjI#9VG(>fK%=_db#=$aC`;79wD*)GuOjlKUL()=A9lUz5rU6;F$mu!&cttV!|CqisR?V-f*X8GOYnl{4{q204umR46Ss*NCsN!;K6HD@*d0mcgTh4YTv(y!hB>T3!RO*4DEp!Flq=Q5pdBGVl(ns<}Qr#FJ0Uyp*tYdVL#oW&^8Lu1<A`n?Vc@PZI4&I>ITFq=hz+Ee8#v^-`En6Pz!nJARfQjsAS@xvFe*9mAslp;bu&w<HTXNDM2HJhn~8w4f^Ronfnt|)Q6;QQBj;^UClH9~SEAt5CML6M)nJyU$T&}fYQQ+x^20YxJr10-mhHssDiWkEN7eo=Zhln6=IVkReN5;|67tG+FgZAA>EPmSV6j6xqx%RmT6mXGS(SJ&m3kkby@p5NA4qSWWzl7i5wRQA4GXQv4pNLb5{9Oz>_reYTzb=G5aUA>&nk$P5`Y*ocn?8)c1ykXK)eRNIeeKCpOAjQR#!u2aU^tV-3E0H5gj-x!kN@Qa;6olC$q;0=mQTu+@KuhVgb>RYsiyE+9D*3ljFIfnWm4awOOr7Dn&4ZFbjB{EvLN|lTG(?jVwu%w=R7xmMU;az}DYpBsaLATbDEK`1=2Cgal6nZ1`?*rHrT^E9=kv`~=O3g?|D1Mto;}?i2-2;4^8RduKiL1BS)StMu#)O3{ky2TjP`6t{xx;2_xm;Y!CfsqBNYFIHC<H*EgZ$w3OhWWq@>zQUN^n6;qv>&S{cP;2!}}>1hVBB)1-UzIBc6$WM6IJ`a@7Os*<j|>kXoGazkj-wY_G1;SB-~(wZ6mn}^!wAhkRTSMAhZj1y(6MxuYyWuBNgaXSAtL`(l)AM^aZD|Z4Bx#~!iDX$C&gzU`cI8H}Y@9!A)dkNN(s8O3n!rT*T*7?ns^6x2#?_A73@jR6i<D#l8LY4P87uIC13LdQ*loxj_bum?uA}Yn1GIh&+ZG)D?6pA<bHPiJ8)d$H#wv6wiY|~h2*{UAUHth<ShMh#fwknXwiAo$KCSnvOiE-vqP{lkppHMcJ9Hl9V*B;-rA6-sqPv2TK3EOfAgzE<Rw?F+b_hgHSDhdk#=^&t{{TlGscToBL&VF_JLu@%dB%>l~wA(Z#Enj&~Cta)h`&g)?Dx~(yN=Ca@RG?0V{b$UuTBsvw4p!$96Eep1S4_XlemnVYq-CB#Dk28k`ntZ?-2U%zg{DxmbqORFLk&uG*IDbliW~cWHqh--@`Z=H7W6%y>@<~R^4Ita=CXKK%65|f$baYmKifaQ6X;_Kr6{OtgiqwLOmHtx@&8%0oV~xJm$dNenf0rHO(38OC>XMp|Gsto4fK5Yyo~<2#|D)YXGFoqK~_m;B4H_C=_r0yNCwJKr7y#Wr#Tx_-V^DQNmE0KMl2|m4%*fHeU?92rp%HYmbR~|Y4Wte+7Z!HcXwf+Z4#ZFM-*_)LUg}pO=fWIlwHEVD`Lbc$Z^FLSz#cpa|^NymjN6IR+sie&ZoTdMe|aVHO`AQUm5b0C5G8lhFW8Z=_u^Vb43j>D-KEO!?}acLE^iznkjBEZn>#H^KD;b3Ady~G#IKNfbzdg!)ux1l*V)Y+(Ijz^)BhUWFmndP^;OUWLFnCV1G>8;ltgtwl3K7yeAI5XAx90#77hfe^A`I6W&v(p9t*q%iB3yIm?-AS?Twd0*WYicMR`Ep7Wm_G>SrLQ*{~LvrRD^+b_H9W`jsyICdIGd(bXhgZ;kJ8%f+N*?i2d&vdbvIha;L<n|4N;ziph{$mRBR}8d$Ih4Gkkgg?)+Kh@tQ_@t5<rK1pvKbIDTCk>7$;r(@K$8Uzh-zz@naP<6q8W9VU1eFxtcJTlHk4_YN^B0Yw1_l`gt@jKZR4rPRQQufMuhSMy<?h(%w!!SZz2|mG9$fAw47sxLD_Dg31BFw)Q)LGyN>72d#9u?P!l|xvqCtYvvo?{x-PPF8qPL%3uTJ7Y)y4TXkp!lU2Mq4^z$y9Oq`rpC}v6+upu^R+QuBruw*w38EDut9Ms-%*5q-gN!v;yO17lPh?t_cbVo{(3a5#rpv%T(r-#bC(K6jRY8I&{$1YWvmD(m(Ao+3ISX*6Y7{jy|5a_}io57Lfdq$-iUIc^^l?f`h?IEK_2WX6ktrm33GsNEM^~*X*;&Ba8C<Vfkx6`DE?V3zV-M+2KwjP)rA=3j%HZZMyrXXW(LCy8rDd%XK)I&H>Vw&ON9Pop-VT78KwKJbZXP$b~uX+&s?l$9Q3EpBpM=rup>l~A@-sL89hM}kjDr<z~;;nLRwxfwgmpRn<c81euh}{V$kmZ%^GmNB&g2|rfaZ^Gb?SZYg89Q+?o{%{F|BqQG5$?f0z5548x?F>ylO3necD;!Wp?YeVGCa%-OKxhI%tfkid8OjYn`&lJO$?$`m6e))a?QLao!g%{J91`5vp;78)0*-qx2W7r#&evu*2K+a5PXR-Nza|RG>U9PZ$r*mM~cG}5Yl+VOqxiESX312s$x#PQ-7<bVzbPp>#TKZR#d&vG2n{&DK^O}8bKL|yyi}zp(C-@x_`ON@v!-B`SWcHQ3J*_R_)pvOCQdzj=3dLLRE`a<=9G=B8n4>nW%BLFDj-Q%#x-aaUAj$5^J9vt<bj4{P%b1>+A8n;{KjsezN@E4&$(Fl)g`8$T-6j5Po0%c>3!8+-T{-;nNK*>5~+n>{mgj$c3B3uY4Zll#;i5J&s7ZdJBxmlf2JVNjW$#K0mhi2c8;J(^#RzfNyYj8R<~)yF<svGcP;{IaWZ5iw2`&9eMYy^Y(k|eJ6B~G?N*oW@G2`Hcf53V#HO-vavu^T2$4IQDUh|D4QgTL`9fLq=XvojGMc*BIJ(PmO69hn>OfTib1l9+Z0AD6h>6cq$_6dc}ku%*<zSRWNrd1Pc37qX+W6?c}@oEM&zSoQfs+r?v1ORw&F@@N_g?G(uL)_FDD&>_I4D^*RWmYh*>jIR&t_wj!iypz;~y11Dxh_ju7158B<McXtS=XqoP)>?XKknGF!1*o4V^}j-oR-J6i<h6Rabc?P8)TqMf~=-n+BRCtQ^eER3Xim^8JHMS$c1O#?<rK+rUe08oVnLd?@vVi|@mOO{<Uz$<4n1TqYiX%xjnK}FrMi5W1L5{m>Tg_2fVf(aBS5t9W0ac~r<1H?NwWokhd?KG<qK@?OI98hW^Dym{O($Z=Oh?-a=QZ2jOT{%Src9!B`(g?zC;w23VZ#L{<XALHUoXa9=j56XNqKL;w+EF;rw}}k5iB4E4u+hxNq%`{Kg7cI+WUP=!R+3QA5mHiw6&^{DkW|YNjAE)LhN6n1cfJ0++`)n%oVx`(50>I!Q0+8F3)C6LrOP&x^~!BftWaWziV5g4t9+&$x)W-~BD@w9)s<C(k1c`<iKfE4Q*0$qXc&)Qi7PVhdZ<l+$q!u4Lh@Xaids;4I9fGX$V}?E2E;hC1Bi==Vv-Y<FK${3gqdGAc?j{##)UxVJkkYR$Pi5>4;)@j6G^mklsN_gc%OeWQoLtEKtF7R*iOKQr~}%22ErA>h!0Zv3Iz$tPb089CPJ2A8sXCKGAN`e8i*JqD4_D`<~T>US7>D_ig$xVCKtqKtXcz+kclEAa|*|*pkg~pq2dj)3Y1j^F(pJ1FJ>e<#_fT-=B7w;__7k6V<m{9sVHbekc|t326vh#Afbs0GE9o3psI<bO89|0Cn080!X6M&F+flh&;=n$Me84uJ3g4%I{}c6&$Xv<sfLn4eFb3z6NxG!=e=lx=_trl2&o){DoO&8XiS9)GAMFfic*S3iUXA<L1I^PE?_)_427UQ>Otg-kOoPR8cx7$3-Kr%lnzVDb^!L1l8ACdHIdc;HUu(OvoQ>T<R`olA+R(i!Y0XtoP)EnKeQ|8gJPb*_EkMevVq7joRIYku)mZhNOa6oB8Ma{U@lt%c5*T(S70a#429T3(Fi8Ua#Js;U4%B+6D3EG_5tiJPbUdL$N{32<Ss$U5#*t=Pyw)s+1M9(^P{_gT$DBd<Oa%Z$k|espO`R|DL|kKLwI036ERJiJ|iR)!%#elNUVt#GW?0}S#OPkp6YIn*zMPgwao^8nFRxINe^ih>j-uWF$1&e)5@vLA6RS-NDpN@0n#ZGXJs-#G9JQxLy}|%2@Q|5qGsSCP!EPoRAS_0zM~>#HVPAw_OqM`0Qb>?^jM;O'
  b'F^l&{v{i>UcW@moKy;H4g<w>%rvypCaK$2(K}NpywZ+`=B@w|koCOC3X9>lkIrcfJ#*l>k_+80iPT@l?;pW-<pn6Q5GTQT$F{V=*AZY#!1BWaQY$r$uu<($-j*iUhVQ_&HQ8Q39-9Vib-&bP!ydakmkRKVAEWnpTq?WlTeYbR6l9Mw4Ya!xoO+rRa5G5md#^IWru6A!HJ%`o3N9CBz7^hsggUVKJwu8rVB-1lR5t!|{TWI;eS<x4X6<{nFsu<!q0acJ>5frVSX6dr0s<H*la%eGuf*6gYAR-iD=eCWAZc*;g%25@NWf5SC_YqN;W6(|<=I#91;pd3vl1OqK@y532ji!UT!jF06@18R=jbNfsE)W(Qt=_FOuDy_@N(~!M(nD9Ab$PaQ*o8{mTA46KMS`AOXHcdnmsksdxb0^78;gjFB8Vbo-U4`(MltEJiZaSkT_!AXeq6>Bt+sYE;mR*)ZO_V9W5g?#?Zz0B97UeAQ%JKket9{vY2E1aM48G_SWw`_u^r2BZETv$6N+_}4R;XjDb5pOa>{jkz&-w@IG!_t9-T%HRHv1Ww{$bLBNtUy?hiKdmmez~Op{ZS%S|(!!Ve(S7d%c*b9B4ZbEu*!xz2gYbDM|0h1BbO)4Qn^VFRX0slC{>h2ZN8c?~(yybSuuw}+CWJ_|U(n^~#`*hUkOh#DumNu|l9-34vMB{eKV?a7JbR8iSh)j;K1c*!cWq}*!*u;*g~n}~7?+ZV9<mo9ESlWIZ77Z(Vj=%^<!mBCEcG1(|eih!Y|*eFf5Kp2(TGCLvUKGOHR(K9nc%p95y5OdbL6pv*vld?V7JE^?I<ZPzMcQ<x9>jgO_xTkHFfywd>+{{#mOan|4DyS8br&%kG7~HqcU{lRKY0^14%ypTHc4^5{ydABo%8AXK-Q5W;>cznlNL!8v9K&424RIMn0>nhCYiZbNDfQ+%at-e^JhZUY=P~B#aVq6B>$-8|ROyoLg+*125D^7Uu!r_K`8Hux^M<*xF7BSUvlDKDkgzLJYc2T%Y)*J3O^6h+Wru7ucTF=RQL$^QK0MkA)Jj!rI<mtOp(`Z>qZbrG#6p_^5y`S9DG`6x3M9d{Ai-Am_hv&}rh01>P*Fk7&fL{aoPxkWib--T#8`?@T=|+=4w<d<*ET7qsm()5%2KTLt;5X@nGP6GS?0E+#4)oFp-76KULFuckG=J(JTG~~2VMKl8oTSa&kZ!6DfziBf;i+UV$3Kos$U$xA~+P3aIizx!MIJ6mKGZ14&=&WBD80b+z^kw&yJ3pZXR4tx3d#j6ft!IV2cPWTmf?(!_(YV*}U_bUt7B#VhgcD1fv}Ql?7ehT4+OTVSeyAKTqRN>vI+(4Ckr)&ilzFmvH+2&z|zlre4qFP1z8s1C7MJDNmY7r0jdxa5pw5q^66nD(Q)8I7VHH$K-n*q~ibQj&z=5kFF|~$cd8jp+m^D&%!$`kIe1mTdgzliEf8zwG-?2{5ghixaZz~eABKY36DGU=_pI0zO*EVyEC0qB=6KZC6NL~G=GgFP8^yQNogVz_ApV4reo*j%L&CaPu_B~Ur$NUl9D7Uh?<F-Yv=Dj*)K}J!Yyg*nnd%{yUi$`Cuy@0ztdYcW<qIIO~!CpDu3twX+O#TGL}jGducys{^H$6#_+d3BSkkk_mLD$CuIzvmSucJOdjt0t!zm&VbWJL!@uKyCXPGzF_RSqiosDLu@GX#6`l_@ulP^*)pSqM_}=yoXj8KC(+Q9efS(_=zRg+FB4#I|noPMn(xlZ*W219#YkTQh?rNN-Cm+Qsc>C#k+izwZi#TUXR@3@>f5X0J#UQ2Whkv>!TK)(5`q#V`#UdZPZ6n7-e?9ZQ2`2Us{w%NOcNn9MewmXPvaw*bh=_^{(Jl*yB1aU=j&C8jxr%BG#CKbR5sXEM-{q!amc|K0`nZ}^gtY%?=G==EQ5GtIiy4+?6j-n=y1}^;=3@SNpTFbpHhSImfEdXZN$H|Mb6IBzoqGShYmck3@POLEsgWOai+=Kw{Gx2OQ5?{m$vS#M8c{pDv1wjeo_#;P`hI@=#j=vy>(Z0LQa6sV%Tr%EW#Y3ryi}jlk6bBJUcPA85O%jUH7vr((pe|<z01meH}=|3Hk|5^ai>;bq)~RC&4wg(Bf}MUIU8_BXmCqRYjL$&9TDHJ84j7TxzsG;6|p9d9xv1{@{J)ZO$ys1lS#>H;G-;GS-elI%q^ALI`{1q6cOKX-cEeOiP{!-WtW-9MtM)PtOFRNSfl+V6pGYY*|UR@(;+R~O-Q%1%0{bCCgZ<J8IUiph?mb_PhY@jIbMxVS94eJx3_FG$yl3djJNetchL$l6=vKJk!r3uEhjA^Rtv3JP|%)))RC=At$foB|DM1z=R6?x>%+@-G_84Q4vyRV{IVE5C?q2b+(}!;>7isI%(eb<#hPtD5_66%O<YCSLj9g{pUxI9M^_OsmQAsyH!Vc9vg3qoNFpLhCc&~)fW6t-o^ZQ9IrhJA;r4EfZn08r@#fAOT-^ElcO0r99-N0ntsQz;pI;XY3?$nQYe#&x+(KStQ@32}t_qdc#j{>!yG976W1KC_I!86*&ZwBdB;8H>&6(nTp=ax4N-u<n+n$*vrxT8nWe>E|CP#hXkqc@Aou|zAa$p<rq4C-=3H!d5`qg`!5*H#}TGXy(rJ0uvRuK-dQJG}Qu;bLOu<v)fdr|Ka$HQG{V_K}nY26zx+Qzq&QKMQM#<C*sF;+X)oK?1Em!cwRmY~vY7g?B*vbmkj6{g0Gwk1&`irTq-E{Dw<!e&hgEoRxeQB}1@mX+&T++~v4R?Xhh+EgP#duF$V+BeqXw6Pe^2ZLxxUi0qMEH9ltokNGYYBioYEZBLGp{kr}qXIK;4G%fQrbJ3wy$9QEC}U^FOy3nyQF=zIOp2#W7L{cM>8sSH9|}&+n2RL|(b;KrZ;x)pv;IB!cOMF8iTh^0_<8lTRoYfXT{3<$Wu*<mqGuq|a-E-p*pXIE)vBTcOKTh{>_*paIwD>r2*+Nr8vcCr+FZvr<as|X^+ILtKd5y#oE`Tz#HB;D<ANnHdF{{FdwVRRKQpB9jHLF=&GQtly!*`0V-yb8TfBKvWhGVoWGgRmcPN{<hzQ2YyQE7Q2X{#idfu1a?|gs7mMb=lhf-1yDcaO&T`j<s(PWIvwY{|UyQ7z_uBpex$~7wtUF+`iC?N{rs$_^q>&~?C%fx)HUesywku*)%)3TL1p5RU0({q1+6yuy<2HDyr+q&r+-dxoE{kJ2)u6X0IGFRW5G@7_t%3CdoBscRiZaPuxE>^md2#);lr3WnU&rN6j^*@#8r!nnj*Yf8nvnTm>>O(Z9I~_#P@MDzi(>}VakXZ&W5k>z0UfsS=ncWf<*v=y+p@fIh$|%Gd-UY2HDpp#WAy2Pg2xJ%TmMW_tsE7(FYzhZiT6MH_->+d<)1z)n&}<b-HZ^hz%h0H?1S5YpW-j<t2#eCLLnZV{){J;TIES{`yuUfx@|>+_j5LCU8C<H8VEm!36DIY4%=JgS+m4P-()ZYxOOCdU(&BFk=t@rM{;b64g7{Zyj^aG;Vv3z9?7@pyU*bAERPlw0md{Ciy)p_N<n-^YX4Op6+byLOaWe0UHcoKX@;}=7f_-bM#*?)K`Y_c*ataVty|JyMSioo+4zg+QN?z4rhbANfq~|6Wpq4mZdFHqNJ9IC5m7z(^t`XL44Z>u0a_1E_^Uz$z``EdzxZe~5HA}aX@T)JE42h-Ci1H&vnHu)m)Lnegex*=vr+23a6E539ZD%Vo*3jP)&h$;rT;Ecfu`CWTFP!?ndRLp;+Jj#AxEO(;+3o8urJ8h(*Sk&I(0s4eofv(+BWH9HCk;K|-U&@!wT2oQYYz;Sy~b!&sPS63?__1R)C+c#qoR%)j`7|Plp4<M51tPZT1Fap(g`x!yJAZ1ia*nT9-ptU&$QY-`tZDXiMHypy}CUr*F+pxHQu~TDDBA!JVRJF5ppRAjLqzuD{oXSRayil!)e)JnL`;+?&}P8!OJHV<1M93Xxl?zxNhQ->rfOQq`5b*Sa-v2(ba5}+S?84O_~!%`^{QTAq4_kD{awed)C0;TSmfa<M575(DbP+K@({0zuH|(zBsrEb=u!~P}=T?PV{W5M_@Ht0wZUd;oogCdke9gG44f&RKO%?T4<s2N`q4k$Dx>zV{|gdN7bI66TKo##Y-k$5-VDVjwhN-Z7^m?Aw((?rWnx~#|r3r3T;vn{CXuvcD23kNv~d>nh&4Om8{IGj_@H4SG1VznQbDnPR3<1;lwn<l2i&qhbPS>aOC{YEYWyZ2M}h9NN(CoVahMBc~6^N2wJPb5QWe%kA6LUJ^6X<KLM1)Vxp_Xm5MxGuWcS4t!=K~MDr)_wC6ki#CQ>J-DjNAI4s{@a@K6qw#|9CvwC|J+2GH-_MMXZrG1;|JHwnRv4?B3s>E}POLcPf%gX^gZ6{b$F-VfZ4CyyscKgq=0wgNmQ=7o>wTahoXi&MSAB?q*ckRs>W7HLbKhwJ6CpX|}LU-19%)68+6NxRhyOC?Q1YGh>^R6VRA>tXgjxjRZFJ;xgI`L(tiIJoWP8gQFT$c+m&tl4uP1igycePX7SQBZOcu9Cq##;2T7?zu+fhT>-1KSsJQY@Ow(l%cfeW>+Pg9JNcJvq#p(-g#-B-@-<TzQsyay0h;Pky28Pp<;$-go-s-<ERC{ylwOwwb(=r?P6zMhQ~lh$?4;GOSIWd1-6g-?9^qV_|KdU*2&x&%1Q+-m8F%1+^^^M+EZeAEPR}v2Cp6J-FKx%<)p)7Ou5^`nX}*E>=em9<1Fe?IX9`az<tFQDDYl5@J_d%)}*vk;cf;1yF;7K+&@#8KU!%JlQJJN~Lh;tafeQy<PX~IK6artv_qmc(ycc68)ysQB^uSCM9kNJf&i3qLD=Xr(ai&8E)vREEs|c9J0kaFCDz57$#t6y->+!UT8&CBCl*HsH&<gc;-E(yyo#&@*R6C*xTJ+nOOKvSzPGqm6ne3u34iz_H(<#GOl7)s#YR}dAGv&wWFW6Pti6+jV%pWxeG&7UtdeV?cZjeC#qUlv9y9sW*um<j-S46CdFOn5$$Zn@Ev;cDdX(FRrR&{dhwS}4sG1;4UOS9sbhsfhZfs@_U9N#bUAk#L%@@}YXV~L%mbxb(U&_9e{K9OtaD_&L~XeF`n)_vRftnMc0}FNLTt$6LZrhtU*ns7>ldk1Dm%N5KhG(JGwZl^|M5=-X#>8zEtawHSwj*1m{oY<g~diJ0>Pa7Kht}o&#tDjj|G_i2SJSbwax_vMFdq)QR@Aj{(5g+Og4#>-7|v4RfyYGf+mG|cUX|=S-TpHMoFtTyz;S9tafsSk0Ls`-WkPL2SP$f1zf?ZG~*YMFP}%e_fLt*>*l#e4CM+{q*9F%jYL$<ht200#)vlCP7QkFflQMT8<~YT5W&fG&5SmJkz^G7GKul-^zhH-9c|$Q_f94XZ`)jNfoLz!#e%Xhp6Qku@qV=BX%5Th1ZM^0vwBW`u|jK8`=T?pzAGu_W%k%zcBGO>XS^sy*{wU#efr&BIhu)KNX09Byw?c#U#{m>Vb-&&`n?<IK9Na$8RLhNq>s$~-dXeB>SKPpvhU}Hn#*E@j&a3k^{DLMKYB|+$1qTl+6NT1N`kaRcs85dVJMDQlf7G=QSk3Hn`sHx1fYbsR{?!>=(cYiZtO$5w|g5i>6=vPl`Ui1C1T=9*F-eDWQ{93qR8(#N>8EIgj)1hyjn`q`x<R-TIUGYO}e)8F|cm&(|4B$Dw5k0ic!f?jEw}o`Z2=-SVx9{=w?N_b~Vo3D=1nwCle)7b3p5=?4c6Wc0VXN`Ig^NYD!_>VRUrIVBx)6#~3<jb1%o#o6_H7eVgyjC|M9qkKDUlcV=+zW2}jO=;Dn}vrAZsKP}y{Q9c^8Of)v$-PIiqhZj_2hd$SdX16N#er?y;?aONKA7@BjavwKBMf;2`5Btl|j9jtXWySl~uhaPUlgM92x4yf4-xD(k=v!v<>zE|COglsgp#lVa%LXYrY&*D_BY$_$n=t$Kz52PrAWRN|gq<p1hC)02r1l<4XWW^6i%8eQ4MsjV-BL%~v5~V{(G_D1)zO!VlC(5pPyHdKVrr7HGzLHMkDQwEj6Angt%po8^G128-cV3-B|N2qW!kV@ZmxJ)(B|52GIHol)>xAjn?=Eb=M={*ZCcfVra?(<hY2`f2H*XjeyIp)kj74}ZE?&Sh8{X*wV5DQK-C<Kl9*lGf3$GXsiJn8tkz}SotAl~YpyP)yI+RpcJ|n)r?}L3<aMhJ12c5caZ5#1Sd4i0G6skTqL~F@;Y+^zdF$E7OawHF`rV{bKAyJtj9$^wpz5uK4(=(ThqH{-M~=?Y_Qmo}`JA?MyRD}#Xy`)@<cP&7Hi@X~3HS5<ywOBmeIoasSH$!udBhGo>*YjB$<dhaTX&R~M0`ZzdP+M_vqSi=K9715U?=X>q)2I)b_YPvrGg?cP#a4Wtz=mnzgtu5?Z#;R{eQ6Lz9-rgHGVw%<;`TBr<}Uv;xPe&mF{I#(?ff=BBDBH9;}%-K`;GI9NAd0)=?Z(QBg#<c%mh-Dwk)6XM^vb%D-JYpTh9IeQ15|NZ_s0R3uY><LA~J=Hg%DnRa#OcCF@~vk2|rhI}WzR6z_rV=v~nqS4J#G=mt)YbgOyMY6|cm%px^!=JX&%=%bS_NUi+_v6k{W(R{4f&iUGB)*?@Ht|rnx&p%#%r-LQ#?(|BMPjX3M3O{Eoj1SGu)90-1EQy1l$y$9?#`Pf^6FxfXkK2yELBM_awX5J>MBoLwO@Yo7hZi#)3!HR;Ga~oy5477N79x($F8%Q)nXc|Lc|{-`ml#h;H*pX(=73l#V3wvH@%F>x{X%lLn5uPDC8PT__^B$$qa!z7*7M|caV3T)rsv$WCvoBgg+2z7tPs$)dQxGvA4PL>ss8bJH7n71~o%P3X2XD*t2=~?bdVm@trzrtt)*)#iQnKW?Las97UMa6rE<bX5udpsSYT5`qsx}c)W!Kde&wZUwaLDALUQ)@$Ii~TzS~LB^76agShFhmy&8NwNVRu3xO2`)HjA|<--eQEG#J*lxP-y(G$KEYY-+or{`MZ_Rjx6?d#je<}Al1AyBB&%_d;srGHJ#Mmn?&sv+j-XXtA%N(SXJ@{SiJRZ(OW2@hV<Gm~-7+OyDYwph~GxiW6TIo`NG)E})h`!|6K)DLQHALq+nFbC_zj^8imM?YiR+4j7lzpo7E{G6C5R8=Ome)lTvMy)B{=xRG=&{!f(?wxVp>UE9@ZEN6aL<K*u;{&9>2E#)?d(L0a&mW(Qu>PRiRkq1xMVDm{w_VWMT&mj{*Q_+D5%J&iPbs!2D1M2z9osod3MFCH>C<wlA+sZcsDk#Mns_SKq>>TSbr-kbvlAU=@Wvi$gj1$MqB2n>Lu`WJ9yw<7Bcd)65Y7b9xK3q)0>oHKs7$itAEAW$c&K5!ja60&>~ku3_Tva~qdJO>q97*O5I3R>UIb#9BSKwcsabDpIAE)#X3|vw+jP}{oO;e3B6=uKv6Kx%{hCRmla9sL_um&}SL~9I>ee2&Nbb(t4IfWGXDSW6T^g#)qQ6M}l4kU76=3vBOhMk+tXUEdvpKTlrA|n}P!mo-R$kLo#+6F6iq={6-(T4h(`Px(Jm9(AFPC>~BbF*n1BoU@2$Ye{QL$hy;}lUW(29wP+_FuveQ2il=8ZF}(8(}8HyK&OcT9yyR8=anrV<!V4MHB>ba0T#08=8cm4eiTO(rr?xpO6-XC_jNoNU&#5Tauugi!0!#rNhIs-CH4TD?o_*Rcb+Y|nA==9&+O&7w3*Un6-DQ5@5UU6(p+j;-C@pjP8?bz!W*$1PD~Om(bIIPuZ*<L&O~^S+0TLHj*q$mm78OP^Eq*LxNuZ{l7*5`8gEEG)Cmv^o73d+FY4ZVZ##qkU6@ipBZnu$^vz4OpvdP+DYRA)ijt;E1GyE-^Ww$i6hGR7}PRe=jvFGkY{N)8D?$ZIzK>v??hS5boP$RxuU|p+wG&g+viWQ!N^8RCdCN-nYfkwQricez~kQR+d%@qK7B;n2<a|C~1*gC=^-<UUJQ{29Zc)xJTzHkQ*@x*q~n|aHus=WKfl?l~5}MtN{>)ce|9`B>2M<6@*aZQlo0cflxd6=zQtztQU8h>pTgnnVxe_@GvpS9z$JC;n=s6->*aJIepk!#(Sd|mlt$QpjJa>&EB085EZUEQ9Ry__r4~b<ppNM-L)}99HUDJ$?Tg&L8chfP(;Jba-L>sX<{g-u@z4`e60AA9d@f)H$0E1*=-h#VyY~*wDF!Y%l64kI}=qq808jKDOnVSn4yq4a@}VtjBH|(_{>z~r|NH8dE=T<CfwMHa$W1a=SZDQN)W^#+eUq7d%BamKDbp40|Uku)dq=)YKjUd$wv~JGBBecl_e`dLAF3`fmlPIy<sPkr;bMvVAd6ZNEOm;e<-(lavcw6R&WmlSSFUhzuh2Ug2T;XGbr0a+|2Ku#PcCxQ-}P%`S;GcK?G;Pv|3fyByy3&ftnN?HT-iSFwuQE;EJN=$vQU8MPg!QhZ&A4Z!8oVflbF87-LYV5vUOUI1|<jlDK5xq<e@D5Edx{h-qvpaq!P$o7DKs(TC4XX;Z|I@AHl1TM{c2n5?A{MwCSaQA|=n98)HuEJT5bmc@~6dHgsc)fGqT-|6tfH>Zblw0FJtOVSF*G;12&Jh_Eq3W?q9+6_^pl17&H<G2v!UC^-D7TpA@ck|hoP@CAs$d$54)kU(@6;thN7s2bk)8n+@+3cNrOFMB%f_sT=`W?(61hX|Y1*}U2R6vTtbI5{oH9azMOMuNZ5;$VB4l@YMDtTlkDCEeb%0*(aCRjAG*sYMLt6CvFp(l}&YTXkoDnwl1<9RM=6c%5*56|eco%MjQN|a!!5s^fUg=mpyHy(Aou+yZ-IGW2RlR=(cG9_e0T*X|)KQ7!Nr3V9q^_vnkh?Xu;<2F_li;yW{4n;W?l8cf_$rysJIPH=kMA?eqOGng(1r<a@8#xJC4mLPQIEdiOWDLqQOy_P8xH3VkqA@^<k`t4ZR<_usoE~fY^y$#l<qq$)vsizr@jidIgEIWg^7BH_EV-CrnMhgwic2XC3K&8PLReY+bm9!8d;XmI^?3~pM?XE6+&X$ij@p_YeYu!gdt7$nOlCvip!96BStlJPqEE9A;Ol;gw_II}nr1Vc9x&xK_Pnt87-{WV*Qdo#NjZOcCVQ*i+M%yk5cKIbRTCLlsXEEIS`z7LHX=~PmYb8LnAI~)Bp%FJh(k5Cm};1?jI9x23Z~2ayqOsL4)b{ZiI`<1*I7Gh_=&1w_SK7jeQ(jpa6GSDRL0O!FW{J7RQ~m-gj3RusOsaS&LQnv;I@9OO){nZoYF*>-OFP!rheDbcvGq*=M~g<m-_$Z?|aeKwcb8g`rmFPlYVa3CV~F(G^i6uMA7u`Wk_?%s_#TP5hd?8YFFYK$)RCUe3fwRN1|-Zf0z{I*)&_9)gJV@k7cnast$8ISrtxIH>i?<4VU#Ld}AUsVCky&ENk!FCf~rR`!c^&XGcF4ai|E*(>AuQcFTD*pWjn!$z`=;NP80Bo61Q<ThE89F;Nltkr_g;QGQj2^R8hwbG0~?%aW_{<A;TfBdi}opXvN{&&Tj<*W0PG{gf7%=|A58&WS0EP&s7UQ~<PfqkEmc;6%r1^u`<hEV*9y9P`F5(WxkMy}KK4NEECjo55bQ39x)pek8{25B2T+snwqrv>)EGt!GQ~zxIB;rrFh|*08s6JuQt4QdE_EN{7>sz0+g-eelLVAA<F_3|F3zj~z%mGScwSkV(dmx_!xQFUC1^<P&m1MgtTL>hEdy_SDv+_AuvGjrD}`bkjGgecePsi#$@pGGa+ziM(`c*HW|3O)J#OXq`4L(LkVMG&tA22Z4#-V`-dslCa|^yuOm&u*NFzxlHel%p#H9yCSLd!l;_cej%THP9wvW#r3iIOOa>KPe-0+y4p<1>6MQ?d&AAcs<O6ODr(|^b8yRjt1q3|y(VoXttKMNM6K#xU^*6UGRO_dtz{aG^onVao|=<E@0%Mnp?r19nW;NPw--vHzjf^Avb|_hhX&I=IV}~0+HY2BAn3eL^}@W3H7qEzKC6us*AGoMgKQ5yb>5T83OMBDZu~)?oqQNIMG(YE2|s7<hx6iY=8uPLmffY}osO9>Om69IO4%{`VMI8KDlIvZlw)s1r*{O1=!gi7^XKS&FMi46<GiZzHC}wREl~x?!6cdkYV>kV*0Y(lIoD;LX5rtLnPjP^VsK4c2fW9&fX9Xm7arB)q=ONCs;eL>-9c=#tHGs3h-`Fig3l9=dJ?1S3jrCHUc_sGGli?ss%m}y{&P*&NZsFwO3B?zUAlp*#e40yP9SSn3rks-Xv;aSd~141n`2}=B`QT+Fs`s>9kRFSo)#j|G#xxnpI)wzdCZElin(&5d3`g;cCp;ub2pWxQEOwZDjCagNnLca4C&s=Vj{u@^=+h`@HUBX6fq2IN|fY!RPK1Xu<D!R%~<U^Epa*!i&q~Gok}>2=AoSAS-G`FfFXHmQ@W_r5_UH>m>Z1K9-B)`YZiITPW#BtjQY0trQQgS#;&am7`JTGbaw_sB~I8Ys8HEi+9xWbNoi_Joed|8hLLHKgwTRoz1M#)){6{CbTB?M$6{<?@1q=8iEOqV{c7t<dt{!{v#UcMK4I*^P6@XJF4S<R#A3f+y7A*nhfWGoQ@=Nu+8CDYl^weAEM9%T9zLWwU2#7P%0s67LC<#U6p~QwrDqksy(hHZxE<dHBKj_BO3PK*7-UV^+C8}OC3z1WOlXRuW!~jD^6px8&mtx;h|4o~Rm82)*~Zw7{6~YV?X_IYzIUY*cRe~}sl?xRg0rr9tiE<}A18yz<P@4t@?tLZg`>YLG`rmJ#;zVd`na<-^n1z`Jfklz;vOPBIhD)|+X#v!<dn3I<&UU1Nhl(^P$nWAyJmx;F1h0I-rlw;80uQ8VjU%P)EAfqdAlzm$-KL{q#kH^DX23GQ9`#IO{F<Ztb^s2-#1)m*LE6+<5DepYY~Xbii~V09mdgmW+26psSGX`uO{;~y}R0rsK|hOH5X{3cgQ6XnYlUMQBl<}W0hv6vkdK#vj(BxDGj8m(lCEW8WK81|8d<L!=evurQ3L`8&3xXMk0q=vMY_6>xQ*)!wsNjvjj=~P8kg$?GEc#*PY7*v~7i<Oezr-s-!+7;){Zxb@Y`}S-jL)#tR8=Tbct*1wNhmVBb<Cym6J3=c}T$irU-erG!S%&=GAP83A*XCl?k>BsC4kFy~mFO##R<PI-uWkvS`7WR$&-@ehdu+a&NvX^@hk4m@B~1F1H4LEDk<0obG|GBda|<RneF4JRbYOqAKJ=IC}i9@FI^#EZtJ(>lJkf1C@-JIs@e>oCggE2ctt&wT&R{NBT+9i*%(y)st>Fk}=ZV5(bWMlYG9!U`>G4+!1QZWGTrie9^}IXfY!l$|!rI8;>iKd(4Bc9hn-HA8q)$J7{vl@7=xg-AB3;|{Ln=+<08lQGH_M5*I6hR*t#F`N@j4wD_(adS1-HOO~sX(mb>inZ|%d+9`C%u8`9oi-2M+(>VE<*M^%X!~UD)FOCTnEWGs_p3rcM(ESutARcq*p4{M?%^>GH8-g3)&gj>p?NCOZ1i|V5N+B5iL^x$wcViyUtO-fOKC~h9zU-``WyCKkKOyVRzX2#CbK-}eEWQ5N1iti-c(L^NN0@#@uV{KOb}uCY~K7^^SxQDg5~#dO(D=lLKi;Ko*tyPTX&W1I@335J65obr9^HOoT0N@-f-SCHyYD~MB`LPmP!j*L}W&KJrt&163>q|tjLW9>Clq$+8LCGS$x~Fs~(3LQKjpwI%f25IjTf{IziJ#)<MRI%95pJb4G7^etE9C=5t<N38eSW6F@byuCRthLt3(AP4nJtXSBU2jgnDD6^y3s?^|K8Rdse{7F2E0t)t^0xpXgGqK9s0Bey4>?=K$M+$(!kO$fFyLMtWe!0!#pG)h>VCR@$3XLZ4)s)=f7^|aqr9z1KNi6kZydfmeX)0*~_A9UO9DP*<h#)(dh^1}6f_^xoOfL&|A+{4)s?#X_%i;0cnSq@WZ8$!Qm6(OhZoS&^1R5*mUtU6JFxwb=DsX9wpO$n&oT)6x3pQr2Nd*0GLC-3*ZYPRy5O$aX2iOyJjLZ+P?rnxtU(!RBi9jV2OL?{j=Ehc7EC`hC;Qs{~knKbj0kcWAb&zf<?N@En?G}d+2O%r+vCA_CcnoWT-mEq#aZ8)^>t&3LHAvNK_C-2*;(|&@kUf=7d)#@UilAhK?k1@)rN5s|C`POeBqE8avW5)H;<Jt^E_RooH(n%D4w*K;R2?(5K4=`v|dQFkcWFiD;Lq{XcXGqLJX$_%X+#Z<X`fw6zoTE-+pOf}F`}Qx;O8M0MVAXlU#*(}={2{g>Q(h}w)_Hoq;^?L^<@Uc?`P8CLhm6a_Q=MULm_v#oLbRS7l8Q+0ziC({r&?6s9Ja)bqXiIUr&VydNm+4Qx`@V}Sjm}o?U70?xkDRfhB)1qRTm??H@%Z{Fv>GZ!sBJ!c^x~&lwL9~bQd?PsFGI<vh>Vb(=CrTb5rAeYd6IDzMRIl?Al9R7s9!ND`{G6Y(GA!HO-dL-czDuS>Z7P9W@^ny{S}ahpJ&JuDTF{>uJdp(Uk(SCWVXZO``QKqE7Cltpa&6E$dtDh!t5Py3zZMe$h&?Lhn)aoO<zvIrJr7BwkEU5ti<hOvKYvgl1s`?7YH~BCA_j6x)VV0ahs&)s<$T%L*P5C(6`Gh__G2eayp3<5Z%e#oKG^*F5z1PrS(IJxsqG_2-2X?^?#|_gxyO-m%^0f)fI&h??W3V?kkeDW7LDpFTE^izm_JJ|JX<>)+#6G3DRquiF#<@7>Qs%BRJ!zV7aMjTnh6vCERpeCBFYRaqYQu5{P(pRvWCKR|w&_z#&L16ih8rAhnTT`82jCs%)jbUOa}%jVgPZGuGmZ`Ygk_nk}6?>c+y-kfQ^y|&>p6Ed9qXirK;_ET}P4TkyeDfrd!j=qlKKT)G!O5M#GRJIe>WpN~l>U<VjR8Z_&;q4@7X#$XfsKC7Ey;o1Rdns$>@5=3#=abLL`w0pPbPZWI63j_MhEYi721qi7C|vliB^8g0xP_F(6Q*A2<l>YV)W`H4Uin$SV}*|v#uA^ciLck-u<VR>OXN~4>f2s&vuYFg_KgV`eJhe$>(W!v$>Oq|lZ6}*CE9bhoqTj8yuOC*p5B+WsF7If53G|)YaB_5csbMNQw!ItQ!Ob>NEGv%N@XlWIy{giXKTc`lWV$C4Ak93he)|jejRMV+N7T}NW87B_|CVH97lo_`$;;*AcS{i#*<=8*zA>kb+0(^X&K+FtUNC;u2~_xZKr8&<+ijwdT-fFABE%X*Nt{lNj*>PBtcQM^lJR}YH^t3a_d<$l=;lzgP(gcbGK)CfGGx))6uNsA~7{y(WJD2D%u{lo!ppKZNE%uEprs+Z;b~_Z5UXEQIuHLboHeku`sW%<k0Bc>T9n4Eemb-B<bXs4O;YwbnQ#KaD#+1Y^v(t6Q(LxFM@Fl^m0u~<W_-rk<_cT)Xyrk+B+hsn$T(d>BO{j&Tj9AViP{5DDqN`>(1TpoLM(HBsSsW%#}%Fu0YqdxEQGUJyxAW73Z(vO8LX2k>MrhmU&)GtJB4Za3)*wn7d}aXO4aQI~3sRDyAeIE|w{6CWL|rbeSM&an~Fe?YzD*ymhhTc?&14LPZ_!r=@t62FfoEcw5zWG@;3cp~{t`iK1zuDFjcf_)#ScmvLkgiL5}!ZY?E(Vn~V)9-5kttE7H;_}J&H;L_gQoZ{1vbzH?F-?z!H+MNCV{Z6XA(Hx}&iIJD~Z7U08>4npliHJ77>eoM<3AUAPbV4mEOUg8<BK6(7RdQCC@uQ^0Q%C5{BRW`dS2t{2uoK7`oc3q0I_U02EaW>8@!x2hn_Et{ojm4FkVPiNFiNcEALl<0_V0aL*4!4Dd0K6m^yxn}jwn>&PDT9t?AEKI(eSQz!{dXDb9|;u)J~FhCmc#0!P5?VNW7fP?>Ev`p1TjOBlpYE?dK_2>OUzml1(JiaWE!FQbcenkQQBV1_NOsRGpoa`p?H#E^5nvAHLqz(YFM`WF{fovAcn#E&R(<V2>=DNsJ2<Zj(uJsgh9PO!!6&^PTgV8fA||wi8S@n%l(}S6hd)S=P#O;hAqrlpQZiXJ46+{9(@Nj0{Jjj$XO18L2os>&4`hy`Npj6Ns34s8v;P37l;@VTwhJKx;Zo6KJ8jHdGQOM1bAhz|<E7HIR{Wau~^6(ZhAH-hu^iIC6_KQbJ7b<5iIX07`=WG4bk#e5Kk@q0Ld%5#~x#Iz;4}eL8Jf*JGsVE+#C}8y)MNCpF&Pb1PJ7{yz86+QL@cIC7fj<4rpU?jM1qS4$;^)3?StZS>Xe(VYBwBXauMX421RK9eL`0|-)<xZs|%itC)c-jYt2z=6dsb1as6JDR6jm#shVnb&f~23MAY?~l)^#c0%WqIB3o6#e?<L?&2y%6N%3Z<)+~-9g~AxAM22U+um+T>7i%U%s$$Dh;{J<(7)%(E2IK@$`>V+g*1W*|RBt)`Bb?R*MnDlvIV7Ft1sLA?R;++&Z<QD#ZL0G{|7O>5(y76`v``D{abjs+9;PeBN%C_rGq#44=LG-Di*K`7uAsFIQS9{<!{-S~0$NeH+)etgarFs0QoGq~iW*qYwSe>8%KMV2B{iW@1|`crBC4d4}@8t#yK%b|AB+pre$6A#JN9zg5wkIH=}}46mwB6FCG-#qj9OL(&*gZq%*&_10P5Msl$hX+`&MD)F>EMnqDx&z+x*dnLE}h(50JeQq}}ccyw0n^9~DpO(AFLEcde=pXF^(yu-fj7Ww8%irCDocnE#S|5wkOSAg+w&nTY<%Yo_#$L;Hx!b>6lWg|+hUqo+4k}l*yJm%rU0S$^ej3!FnpzH-r2?sGAdp&n%G|$wY7el7UYF<KJ4ec=TSwHMK4eR>8?-r8?5yMcS?M#RVD;}cdGF`uKKooYXN_GLu>%lauT*mJ#XjyL;$^~TVl(92lTSe)a~i0h1I-CFB@F^h?LH^0xu&N|+!DK6bU=mEEH&UAB$yH?R8gZF0TKw4^lr}jyyH&tu=%G%p7A5jJkPCNOJ`{M<i2}o*s8=astv8Ip-0vRTrLUPX;fW)dHnWp*~dOUH=8Re#Z|ufHL7U+J-$7BZ1#7W-HumzNS&k+6US;d36aa`Tb%^v5ST>TY0dpp!U{2cQ=BUC^-qqrd-tT*H@2)gAzvv9hYUJ-KNwCD8cm=cjW!o7nrM&ZyY20QVcboWUPV<eoHL}qcnu>~q+cR7Yx<<bb2Sb^_Ze%(Eo(c!U0;U7qN0a2rHR<&pJdjhFsW*~51!XPA4h0iMFphc>SwpL4eHIisESDplRjrIw<e6EdeEA+y9XF)$z_hACpvF47{<<C`C1(?^lfsVIzG7GWR3*Gq?sluhwpeBA67dvBv--m;(5jC2EdcD2UTS0h!7LY9lojU#LIPkcZu@+O~;LU+sjmSPp8aIAJqMCK9N;Xf{)`&xQ=PVO6%gz{Ce@vCrs@fX;`{Mhzt}X+l&l@p@P@8OEy#Z`Ufw%DG~8Wv4}rj|LbL+kAIif#YA6*@f%Jg-KjS6)3Q?pO%oGRO*Mp6^C{D-A68`P8pe>SBZ_q(;F!V7R^1ny&25oTV-XZZlZX~_OqrRHWn9dP8YzNGAW*xwsH}`pTrOoA)gYj<3^;*EiOtiKm}89Thx?f*CLul~Dnq_!G(g*2|7MeK?U3gv6`kb~;}!=P6y9KmNtr3T<2kmU&h9;-3Y|5BIN4YVq=gcrQL4W1u$YBvj7BW-*kX2)pbI3$LCkQ?LP6F$9Zells+{~zRO+(N(-GP2$8e+CO(Ch|b3x=Al&{490tO&Dw%I=3vd=uEywKqN+075XIL%B|%urJjf=x}@Lzviv2xQ-p-av8#X`<DFCK@@ltJlu2*0_<*jPE6>J7Km@vB$9_+G1^iD?x=|7}iCBZK)J9EnpQPStA(~4>>itsVQ0&tzS8i%{Pq3Vg%`!f!!&jBEpS8rD+Nbl)bSHggFbyS8~M3GC&NLq9~y$!g5p^00D_AXgzit)ef&E{$D!1cwN^oI?rdp9U?t<+HwF6^zMd0Z1zx@3MLQ6u~Y<3Cwj7JG|C|s5lJm9tbr>b4Oz~m=(^QMoRSln$oT!-nL9eo=W*<{m8!u-Qd7EOXn%}4b=gjsbk4U}o*B<AFvczlo>MW^s&U=4l@I%jOFfv^J6SoyNRPcdlB3mp-J8|rShK=>CS?>h;~b!&Eoo7SBzAR|Ny2v})j1I#'
  b'Au(iE1T2NZZ+C<BkFL(WFQ#qunz_o4kQG~Ha{FeG<2GWVg_Y>n4eBd8E9gs`<`Wvi!=_oiQx2XG%*JVl5ZrG9dJ=5Wnm@<t_|Bw@ATjtMQ;ha1&UnkRTlv-Nck^bcAqYUWj#8ynTS3%6rKD~a9`H1xWC&~ykJLD(m`N5xUj1-1=_j|bW36X@9l1OpswqqrF-1{SMMRK6dFqQtXV&wFCjOXEUB^mhr6dWOBt>K2DV~dA=_Q=GlvYf#aRVeY%8sXKW-LWr?+rS1S}@ajnUNZ6&#cm_g7R{hq?n?JredN<Rz!%PswARmyExGWNi;XB8Hk!lC?Fx^VHDM|79BnEB2GLxci&e$?!u_qOSFKG4X7(YsnqK_?|2FVMP~SO3Yud#b-KE(*MoBNv=&3V8zESX7C<~nAyNwviGyDH=Xbb*J12XjG-y>;CEuIYouVkB*)OISvj6`Vaz!{$kP#Tep8'
  ))
  require(len(data)==1691047 and max(data)<=1)
  return data


def joint_region(h, g, low, high, atoms, bnd, delta, cap=False, price=0, earn=0, slots=(), main=False,late=False, lines=(), line_slot=-1, refs=(),case=0,who=-1,rad=1000,third=None,dirs=(),tensors=(),pairs=(),masks=()):
  ev=late_eval
  df=late_deriv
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
    val+=max(dx[0]+dy[0]+ex[0]+tx[0]+fx[0],dx[0]+dy[1]+ex[1]+tx[1]+fx[1],
         dx[1]+dy[0]+ex[2]+tx[2]+fx[2],dx[1]+dy[1]+ex[3]+tx[3]+fx[3])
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
  data=unpack_bits((
  b'91j2h92^210RRI58~`2z0RbKW9RL9!A0Q$C00SZ+LRx4!F+o`-Q(1)i32*>|NbmrE|Nqbb@L*{-FR#66;|Er^)*^d*WPQ8KT=(BTJs(}zyS3+^IkvMi4|lumHr?L&_3by$sIBk2*;lvTqT0RdE!^UImiN=|eRsFh*WGVw-hJoaedlfOx1PK1-!AvQ1AO`QN8V2R?|tuEzHQk1z1_P#z#GNqufA$;w)?&I?{Bm253gTK&b_C;_B?%cZvYMR+vjZ8UD;us-%noGeeOJy>v`SI2XV?$Ioqwu8>(r{!9^ckv(?3~4(yUZ`|oc%?{311fN}yv2Cyl2Bkb$j$PTu?@3Y<W?b~;H@2_3+cb@ThZ@b+Odh6c%pKl%V8@{;vecR*H?kW?W`+cvkk2SY<84+~SV|I5t=eV7L-+Q(9y8wyMK8^Ql>_v;G-w%6)ri1|m2vZRS13@5&i3v2CjHvvf>Yk$`K_L<WG!sB6fm2Kbnn;B(hLrU+J*sMC00b!rgqR|lXvly7Nu>m85vbCq>8Q;}&;l&oEQ5en9mN>f!Lp<PWg!BU!<(3N%ovEL`@%BAz3;keA;IAN{9hY43vGDCS=$c~%~%-0WGQTDpozBP26chM=b1|+KmO2(fKlwd%%iW4^_D8sw5J?(^~&O8+>$L|r{}`vPBmJozn;aB5ka{oL{!IXAeCuU!UUZjxrUkuL#^;Pyt!uG*@hhk7x#Bzs3e6<w^HNI_x)Cu++aA*y+5}4I*qbqk98s*0yi)E!GUWGfSW{ynjWX0vo+8_s=`w49WHA`LV$CQY8y`M2d-pp=j0uR6$91OaMsOBtbw4^hf*A=HkpbT=^Iffh+HLM%Cd=BDithZ<uliSDj4s}t(@q((EM-fquHA`WQsfPz4*+mCv+&{60@8<<eEV88}4z~t+WlGA0vDZIRvu6!|M0zJLicn5#E$HBQ@@ARA+hG|G$^_Z>Ikavbe%~Kf}K=&He1eHWRjS;uTzxgpu;)XEi~*a5M58%%F6zDA!(He|-Eu861sa@3^ysJoN7SNF&gPIi1)r`M!5|7|PNz!z?x?^n$H5aAsCRk#@oyzdT4%=0x49k9{b9U&+&c(*-p^jpyGlcP~62nYw=#S&O$P8ddf9s${vtE)w|tvm=L?XKHmm<%bbAK3R+~OFg}N6!gQ=W_HRaPO_N%!?YqtaxPx-MUY>X&MR*g<-O_PYoUi$$#9Z0EGM=Iy965a9eS?oF@5fHO%7RxEYP!jk2fUValSC@%?%pD*aY1CvAkqpGxtw^{N_%6I}gb&Es!~i{aMB}NSF^BfaT-)zN^=c_uk)>oyOW6<{o5z)Ju{}x|Q0Ds_2v^A!9azXq}Lf)4epD6-i>$q88+(`sTc`ai!k_@egIdnu<r}^T({o4?WL-V9iMtw3)+vkK{XU_4kz?=Q@eYS6Q4%PaeMx@)HN2r*#h^ACZ>S@v&APGv(Ibt=P-<I{tx}{M_EUWYi-=&hZ!096PhcjJw(SokkHmrH!qNYK+yv1(=CL$#-nSijMqAxC34@X1SWNjO`tlTGXzAqbrm!IyFQXIwsVT%MI)%%p7QGwQ9Rs`GaAS6>^4zw@UDtp#f`1OLmSI-opxa*kvsZ0jS1L5@b>V0F6+CLQ{X#D;`L5w+vE2<*ueQ-DGNrW_tl<LNGwslKT0{NrW*YxTBligLY7N^LKNy=sJP!5poyB>UAp;J;}XeaKyEZVcztOB`pfkqCop2@IX?Vfx0k4B*+Y)Nu&W_65fqNLT>b(=1a8ZmMo&ejWU8NZnC~Kz1RcRbI57B&vyfdaZ!td8&hx#XN<Upp<ul+lx+zpv}Tr#J>rA5Bx{iBq6rUxBZj+LEW~7l*pc|x@qF{wq)d2ynJBV*o_se+0xIy^WCB?L3riD43jvvL)zu&X+eYS1bANhi{Ng2pVsKG!4@;mh)|0cF;6^+`WXBXrmgQ2$jT1RHibyaKQ9xCK{E3fWzkV~5bM371KPNBZNs2?W-)~T#JV1pQ4=jLt$)F-<xiV>delRxNf$<@dCPr0s<rQjF#Xco`;M3*&`kqd8J!^TYM+`zq3?Ndub5}2F8i(eWqL;-gI!J!I!$hLQE2h5dDPirN;-1KHdh{Q(CUg$JrVB8V0v?;Mto=?)wQv5P{Spu4IC$KuKWL8W^3%8)!ZQHKSIl;K8+byntQHuMR&knHqKCFrM4U)%=*wx98Gp{OhOTJ4kmfXKOu89z_ZcX`(XhF&XmO*^xr-DE@Vt1=G%&~zXpELdISxJ;VFHfZL$80_==Y3E>6C2pZN$ovjV6QvJ5gj8jFur}4qTWaCkZO6w1#CdAmL%5wTwV_rhQ@v^H(tj&YdBHVZ4O?KQCMPKjCaGt-$8mtjzl;$uiwDB@hP!7z~gMC6Fpfd12LQfCSo5pC-zDcvc4e#fNWbULGuj|Mp_)^TlYZSBCk(&J5v*vvtfHIU)nbA`GKQT(ERTQjC9Y3=I8JJL_jb%9qnf_u<w$Pi;*?B<NOcAXW(ZW${bLh1KO8gQgdbqzq~v?6ARJ{2k6drpc~Jdo7dhgQResiq@zanub9XwVP8!&2bF%J?|vO3NoHPPoGc5^MNEnEKu*8#J2-5=pf=KQ)aBFJ86&Q+Uy_wmgtuWGt-(-hHQ`k^UN$#W)ZjgbGG;a@L6ttR(6kNk|llSUBJ)-P%@O)_UVXg+UV>4rAeN1rXI5rGw<a^Uz3I*iXr0v4zvbII*<o~IBL)aXIO>xpM2(@K)%7Ge@GSilnkHuNma-cJuxW1sRW5oQ}H7HgHd_+OKG@F4u{=E={}i&y+ZY9_rn&sK{-Y<Y$3x*$j+%ZCFsdAsrD=i((JZPrppp6MX)wA_Di%}bBX7iGj@))W5Mndhq1JghC?vLjL1@ujhF&tr6_NZL*+x(bqrt?i{9^0aML#s^44g6vq_tg4D)yexrpl!foy=nb!sL&O674fR|F|j1^jz15BPpV*;_S!a)W+s)_NO3Du)#9p9Xu_VfiJ2_WgeAU7-_QfsH{(q02l4>wEtu=5FbckarS6k(tgA>UCIEPRDdujM<ps0TsKEcZH|SIINg~t`D+*GrxXnsymA?XnlFW$=yvLXRI|HPga*+o<ClFbH4llf9;K;o7D34-5$)~K4aw5x&C)}{b+k5@5x`CC{|76#&F-$1$HT>(HyZD(8oTYk@M|&&JaNe&kffq`1jJ<hCCR1;7;olgY<aOY+N+YKd+ovjfYwrtQ&(N758p6YuJ-1@uqnH-F3aCeotENcyz~hOz~-CsTnb7J|-(#E!SepF}vG5eVPkc*97CrHR%um#uUp?pp0()V8$2N!DJ$_G<=yN%l+MGT9u?5pwe%R1YoIegu&?gC`?`Tz-K!@`wAi}4u^O^>S;xWcu9H6s~d;S(m*D-8{%lzx;wH`WGlhmcjH|oIT0D7%?VLpr{Bf~A0U(NGD2r)(!C@p0}wL<!z7eqHh5&N9uzf(F;Vq5>qZK-19ZuGAwna7V{IDWwfq^F=46?pkE$)_MpU#puLG=_6=y9HGZGr-xq-2IA5rs#GO2!IG5&X}w|n*Qk+MwhL>(in?uvyyJOmusQ~#$vIP&^_4CY3+(dXV9=>D1uU`5;uQQ;^uU_`92O1Ouyh^(e%q$(>^W~`H%(2!t^pIrOm_?J<^6S)iX=?!W2;jK{!dMx@&AxVkcg4wat+qdkbtnHmoB1IIRpF)isGEf3cgWASD&Sxa)OAC@c6EiqbhFpSf`t*q~?Ln1^{{A1&=l%ZkUazf72}pEC`0BvQA2iDh>NUmxZ-zQBt4ct`3b}UaHWRo^2JUbeL6f7a|I8c<c75sa>>oY<amj+zn3EJDaTu)^g+@QB>aHYh{@I?V@BMQ)^#iEg+N~8#mZLlqs5_hzLrEc72wl<&LZ{^px20dsDS|02q(p|%K<RV$l^qs4wkXB;Wt2to7}n}1UOp@~J<Y-<)M1L;0|-Xu%!Zi+(J7yvBEs=BP8kJ9AN`1Y(-LDaXFbBClo=FL{ZOR`<O-DXm1Sq9ZHBTXg{2}f{-4eJANeHi=Jn8f44=UK$T92jAOgAZ(k5qDNqXaH7U{&^q^I(Px}y*pV=fKNc-XyW?o{2h;S?%)3hxFp52HDwm80Y&afkrxqXY|`b96DL8XY2szOf>cT&4;qNQF4N;I}@k!14{D*8v211jfwW=PntBJI6EmOe5WjZF$YjZ2EtUzPQk|ghHhZDT6?1GQ&5f*lnUav_Wz@WynIIJM)<iYN^u*b%GW#H!tzl4~=%6y$lg!+gvsRBN^sqhnbr`T|0-)51vmvX8Tm}1{-zp)EW15rE2Jq)Qsl&^>_~^ubzZgrKBOG53YsOUJpXn6t;C~f?{(uVLz?)s%Z%W5<x@`P%NgXJ2G48JVj~VW{-{Hni)bQ5r8ZNK`cG<-`_qB@JM#9^U;Z<g6`HRtPy9QJsM@kDBdZPN=F@yB$94W!9TV8zf6yKx+(dFv8I!J>Dszd-7d>rO`)Lm+%_zB$<r7{M^83*6$*~!cSp$c4Xpd1fH1kHlIaSu4Eu4Rj7mnB5J%s;k&P~Ls@D92VNRo*>e84~N?#T_G`9LX?>oqMXAjI9&9J}s&-kI?c%@8OMhc063?_E(lqewVRk10p#SNV^Ud;UWlfD+cyWwh1_eK=2UF%4jPklVxJ63rSi46H;@=pyzUK6@^!@R|{kndSK9ctY-Vu-K3dvKZQn?nhEr9IFe!z<!I1O(H=8e<h~>>;h+8Oa3N=*FZg0P)qE@lKOz0MXI|lF|-H1r2@c4|z8b#)5~wbDCbwG{9`61xPXC(M0KOhMut++H_;cWriGzWJ@0!$M0dEiV8ELI814=0paP_c+gS2evYgfxEC!+;xZV9(}Q_|q#y$}mV{zjok(brVo3n}K)6hRRU`!~GQfuoU4~yNfSEF0%*6AL10d_1?`hF5i08s*k1va}7hI6H3Z{BPUJs;c?~!N8UUT7i59S(X42EBWFz(FV$A5hLAK)3!)jc0ctWi;7GUFf@1#3!_pG-BHnX4q_13;i9)C(I+!>pqbX}XoxX{gFrx>me);k&6u9q9{=lEI9^g#FH!9%MRo?qGGG0t3w>W^exd&W|5-!ie_ANmBQjf4k428bQUJNNFX`Wu%1e6A<p^VT;CVM!AS_7vFVYv7Z{OqxWtM3oLoH{ttxNL3ykgK@UuQnyD3cyM<9H)G4gqZJD&^Hm~|xDXUu_kktHtRQ{9*_f}(=k?`rW;{8o}e;c?PV)_TJ{-<B*zg@ap?mH{0{Jnq9{C%ET_n$doIZ;T8ym~)=5XV21!$&D{2Pf)4{xyL}5xhk-N<r074k!#5(>tR4e~V=T_RW?xmyRYs2c!A0r6l*zV_HUO94f+8J>o%%DwQgM$tE30WO>zrsI&t3^=D#MXidE=QX~;XH$yHnwh4Mg)~LpK`$LzGg>*BuZ~EoC62kdrnP)8N2R3%2Cc8F_Q*_y#iX0giXQm!%M+R;SobwJQHr350vq)Cfa5-~DsmH|mNE!_s=%UdKY?E{`V&W!@l5wFf<TsNedP5-YUd)$1x&7I1CnSyGgK06a7%s(`NO^EK-IGT$SX7HkWKh{<1VAeSmW`4z5x|KQUY4;Epef_U-yI&9uUYi`OWzKQ8yIqUR}V3`(^yK8+%~gnJWvXOF_AJEGbHJm26MFmIvuR#0*(-a3fe^Se00gD%3hj%GM9i?8XBHa&wROnc9v!`%-hfnv}G<iA|V(!F<=&@02CNoMHvwV1J0-E_If)P^HQ8|>d%|^-c4$YUF@tbsOTt~c=C4Rue?MXW+=wda$-w(3|ydDnL^sJgFN=v>y&kAA@YQ*qYVg=#VRC;%;yQ2OPS-@hOFnp#bvhsg<ks_kwiN1;8TFe#)2mIJpVM4^v^5`iUy#L(i9Yd^Wz5#`;e$$_&Y0H#0XtzPCzhVd#@Oxe*=`NETXmsKV4Jt_xYFn3s&h*`@D5i{QqBO>13_G+ubd3^B90B`gXHs$Y1YtHq=%BaRgJ_AEVN9U%9{DatBI4!$}b=OSFWNBLk%)>a$~xa9pOZ^ZTF!*fQw|3)6qqO>vOS$T9xpNCd$5Vt@n4JAK0tFv(n@X_)1$RS~SRKH8rDoxA3=aet%(ZS(ipkTx?RgJwX!*i}K+*tNxtiWU%w3Nd>x(=nUHs47SO(|R|6WyE-9K)HqzAp`0hREVM(4aOFtoL!R;7!qbCG8VvC(KNuAqS9xR3tU)epbzf%`q{Yb){y~`!Ib**b<BEcowz;f(d3Q#Hen(Zf&PhSGfS%sfgVCdv`#$Hgft#DfKwTfv!MHAV&)r2sn0$Bc*T$k$^I3)i}#OpEkrfM42?Q|U=Mi{TMYA>nN~(3xm(a_2eMn9?u^om%0>zp!)RuRg8;8a;ekHg?v&b$H<wn)G0Yb<xnYA(i&?o2xE3I63f4guwy~^eO@grlHLRGKeRnSQN2Ibtfc>CPP~fA<(Xllep;l(|$A3rf-pR8a8c7s)!lhU>?C*VV9LH(F2vjTOP1gkvN3DhiNGSc0DA3wCr_phSUbsk?t94(Nu)UXM-~B+-7_(I|63ZBT$?aNdb$Wc$)cx6*Iz?O%d;LHr(F-qGzux)Zrjcm(s9}alXw*g;DEe^95z`;H>XQo*%&e>)dR*@k>E~Sv(ynn0h2|5H&oDwx=J7&(b2!d1Cirv3Ji+q&<N5h>GY<#iH)zND^lT^BrjV!wR41qFSLbwqkVE^OC7FAeO|eBx{zGU$9|fy8?qDC(59yUF=@~?jpe9A<AIvB1^MUUR)X)b_|4=8?qI^mlfuRnk?C%0XhG0-Vr5(Zii6Zg<^&*2nGXfoQ5$-=RsZ-MmCnN;pD1M+R1mq}tK)ZlxKuM58&qfFIobP@$<`MG<WFgT59G?)OKqgC|G{T>lOq4;~Z1xIqZ|`YSNPtcaB#Rm0km11--1~>NSYni*qXO9*yQ(0@Hp>e)Uf&+$Ok(}~=ZEdbeM#fbb28bxO|iAJQ15uCZnbq#cS|N;z6@B9_c(34UXJN1=8;<0(+{dRB{q+WT_-x3DK;sc-@-38JmAC`i((u&DM`Y$LaLw@)V3Mf3}qN$1udeEeGqufL#T8)ZBr_Yl`#OOy1^LmMrh9LCzk1cWtAw!&;qF!VfC(KJ?4<AkR9CN-6@iNe%@5tAWoXUyTSaI7W+#^M=0{m;D1z~KA|@=pS0-X^W=nNV|4Z)hGD7km}>4x=tQv(*KeM6aqD?NGx10dOXVn0iDV#R1j^0r;<Pp-*xXqMG<O3fDa+PZpYuwvaFc;Hkii4-3+BKLAWo^yLSAJmEG)(&km1asnE=NV^Nnf|g#TXr2^p~$xQcO!%+|MZ&nld!%*ngWx3+NWwAZ(enCytM|2VqWMr&?l{q7cRYl>IDj9%`}_FkQG?tXsWPo^R&0zjl_6sl=RDNR|Q%IN<((f*{TJy>$;=kcGPtWb;t+2pPQ-D1$Q7L6d)DS>i@j8qedJX23VhxbFF`9iz2R_UX;E5>NW<%i4FH*vq`Kj%74gc8E2ZRm>Q?=jO4CbpdGbj~>JohKxg)Fng;0xEuGNA!5Q@5Xn~czh0nL??rxy3KkiO~~aX@!r?jXU4;$v_6B7Mr}=pOw7z0E5_}h<V<I<Q^&k^&?W$)AeMk|a|1&bO?94x(4SnEV0J4=!2o|S^_aac4`y_3k&FP?AX%_Myg3Yn`XDU=X!8hI+D-ImIK#X*OR=60UZkda>pkNxSmNWV`l9oPt*kFLas5deXMD{GK)bRPa6WROgFcfC@7H0aMno1sU$nOe<34kqlhJtameb{_DByuLiygc8S-r^qpI*06DULk}K0ROSp0vQ@Bp>>6!{6+{ygTOqxBYKN*RPj3{1kkz*BQM%SJO@yX4%X431osGn0ZbTnD>3~k1VxTV3>&L&2ZNIK(>Y(pK&2Wt>U4}P<2Ib9UsM_F4+o>y0i4nq0V!})U4@?IOAr)rp@WJ+fn0eYsZGa8Q{#k&7NWoICNbuSoO<7e6Igrf<YWL7u81psQOKNgJ_Ld3NqM(@2KH#^X93qmV|(YkO(6AMqgmZ9R`|7S!NK4HkzlKXqMR)EJV}!I~~taNrG7ZM^@2B{*!agP^XacENXev*IE=9{J!U_%NY1+C^ch9`f0zH(H&XO)JanTzM9unu`$aCnFpIapTD_aZ3BwIK*DQ12GY6JFf`e~`-<;V->lm3ORY7miN+4qPT_Uq8ZMw4Nn^$?w48ylr?R^X+bc4*nBG;H%*wF^X%lxe3}9CP#xrsSxrLd#jg)glOI+)v2uPT6URXBmygPY@IOEwI>^0zP=yCU^b1#!QAwParhSEkR*v4cC$Jowk3~<wM!gp!r@wE8V7-Tim8OaOB%gWQR+TIyw8kCD!yQ9++_Z?Ync^!+9!AT=IlG=ZEZafDj_DtB_2a1W(k4VOlIAsm}`N+O&#aOm!O?2;!a!p3^n|xqZc^lkMzQZsU6N%Z;rRIZ&*VCAUd}JSe&Pp?@IBDCFZeITuCKYVChCQ3!q|J-hPU9V7d{v2|NPD*|=ZnbGN;JPw$6qmT$7d7ko1P>gb1N?n=_gSQl&Qo*AzQLd3M3SlS~EfkOdV3?3v%GA6k=tyx%<nxBclN>1Y?XHd$``T^^#VI&!k!F9yOlB!vpD(LyQB3Knrx^s<IkD$99}0Ni@}TaQHLGzjB`k*U=AOan-og0sEGy8;50)S|LV<cG)r+xpMFJemVh@i>yaVu%^-)VCwzYg0zI#2=%s-SK+ZwkK%maUb02?s^zuS^vu*nqNr<m7*KJ{679K!=4Wv8k!mN6y|in(Hg)cIkovX|>?(-`Jel!^%?#LV4B+~S*#w70uVD8)KI)1rhR`vRsuVB3w%te@f%t%O9Y<1SkW$5v${p;Y<$PhF+m2fVSeUO%xR6Chbd|o?cXf;3XY2g__|x~*QUaJZBhxMZY|^bS#N-r<LfgdlFvZ-Le%cS5q2D^iX?Yy=HGPi$M1v!!E>NbUq@;_EYG%Bqc1%N#ljl4cs>cxxQx|~-Uq>vGYJBs%yl=9WT(>a8xY{wvD+20;&)4to;~*##q#xZ5Bru(MJL@qaFwe>!v+|Q3<+#MeTAXhtDuM;f%do_t%f&Rf7^=!=Ydle#N!k<|6F8sRKz3<YF#LKFi3f4bho3)Z>*syELXp(DCSmcp%*1FIOQ}xu&Yzdt3tIb{2!VY$>{LLjbEcG*(DsMzh3q%v+FIzs!Bfgr5r`X*TtGP|P>l#1kaS8=2<>4EWL<9!NC`?ih@{qKyeE>>e~CCL#E-_F7z>$D2dw*NBmAKw0(;f5cQ@0H&F#i^VPcJfGM{U`UK)yC5z~a6_pJ_}^eNjz_>I=HQ;id5LWGd&%!6xb^mxQ#u4|FOqUKOyyp2s3PiKMXs+p`jMUWWv=^#tU>qv+<4_Y^)aihlFK<;saoNq^^37Hx=tGY^ZZ)dF-&Te$n+(>QKow8ZVN}EjU@BBZ5{gYem1I@g?zQ@7*jyxdh?$|+hfw48hZ*0ec)!l4yiUZVkb2xL1vSK^9pD7`XkU@(L+VE83i(PVg01XM3JavMhW`1o|Qm(`O+6EGViN1Tz&kmsm+|Tik{%5XYI}LSvX{nqM_tL(hvTlq0f92^*S#Rfj{=Z%QeXum4l0N?*ub+_4vZLxHXZq?67wG31@VY}1p0=&1oJAmp84`vTAy@S#O-sQ^$2VvVlBC0j_t4zMV!KTzET7Ter@sDK%6_!PyX%uNeTcq}oN`7=Zd@}mjLPO8G;<sqATswWpk8fhj>KWr1V-?M3|0(c??o|mSjLNv(M*OuvMe{Ojj^&qCySEcYB2?Cy^QMD4;&Co8(7VxrROd<UY%&N?b@2Esr9a5%;)t^+;H@yRAlPQ7>J^GI8z9=(M=&@CLW2mdYc{1@)vDDV1&zqv%T6e5@Ct4tvt3<i)RO$f4R?XQ;Xr5COL735RsOA$K+3Bch0%wsW83pz%?j+N~m^sTtJLuePIySq%gY0RU={`=ydyfe*d{rP*zTRoT}z3r|Dr;UXJycqUxTwuvzl!s`M#|ONA?v>`_9SOj!#wCe^PdL5!@TSpsC+lf(&U9w^<|zU_Wy6Kb7JXv4jx@o1%U*E+sA0{xqfSc@k}P*o3_@11%)c=sReKC^j3iR)DqNHSv-!+cOrpeLyozf%nBf^mI@NNWR8q_}rb4llz%+6UZgx!1i>lc{DSaJsy@ZCejXUDC^HF3p0U2tdXL8zeTQi;}gHm#r?aIk1f;!M%FcGA|cx!FGhxr-b3nSOra%kWll7UGsV7&GVA6hj?iCvvtD#@)kLzyyV>_y9f=4Iq9|EFo_K75*LV|0#yQNNHP(KLqs7GnIK^bCP7&)LNtO>4njXDg8CrzK@tv1B`WKY##K#z(vASLF3TcSlptXs3zLN_N(MlftIHH2QW!!n8~ENuUpQbxRYC@=`NahJl|$MQ$X6f(WV*m96kKGL?gULT=n>u`^$v(AcQ`DAD6p`EgtIiHBorx-uGtoVL%0KyClZw0pzBTrB&I;2sT4H8$&j=;B!I|DLeHr%g(3l<m?9ouPM44uS*`ha+8YqOf>_dHD}$s&)bZZiGG;C99R2NBiaxW!*DNW!2YiIa3_@W$)^H*!B8+0O7cVY0cdQCF)l)Efce`236bkXYq0+oGyj8(s4DX2ZqoWF<Zzqcp<XCl^%=4V(<>;k~5)Qngu*}lwUhNBA<^mswRxq?NbODh`XdparW}H#@d&6Ngh?A+jN*AZ=EKf(@!P;*sA|b-l8#zkFA_@#oyO^Bp?Yuu{?~6u;&w5nZe?!Xwr}euMD1f4r*<Hqy>KM{s=W*N4v}za&i@1Us?k@zCC{$y7L5j;gIfik>V>>)@E)#NN@zqD_Q1bSCnCiPbH{u8!JF+N6nGovD&n2R`cC08?QO!%Yr*QvH0m5aOjd8K<tntm-IpHnON1ss&im>d*3wh_2zTbu4$6a$p#_Kxy#p0`}DD}1-RRc>Gv2|2DIP3=pdFJXjoKb%ejcXw$qO}=I*7b%(nj>l5y?2dot{)uKhZED<sTC3uEuUM9ebxLPaJ*RJ|JV0B<VC-6HUG~#KAqh%d)3MOqsLG)GK780p)URb>mOfJ_Ew)(`<HU1@K?=q)rX9mMG3J)9}jqvj0cq>p2L1gIg=jZdlX~IC>(`NzD`TLwAUIV9E7=EPVUyr(<sNtK-#%vf`bRLbCfvVcIHwMw#MIakl@iriL)!rSAkmL9B7UY4CsXo_~)ET3NXQrmDaK4;c%TZ9X%oAk>V#g(BqEj_(JB8ez>eNer3igwc~L@&R=V3B*;v7OelMyh+Z!Y(h3UAG@bQz+t+dQd|!V``^El0oO3)?kV_`)#K+QMPsh3TueA44pL;w~9r&efXUnZl^bH13HX<3D0kd?6h`3;b9#<598xOCu&dm4Ld%1PXnY+v%8Eo&npIGlN5#dz?5#nGlR9x9BcDfnk=5e>aH6Gkc8TI$@@f~R6I8}??@yy^?Ic_nFYAs6RezT+2{cc`|c4DO9Ox8q{Re+DT7_xwOJnC;HHjJF-Gvg10k~wJ!BDprSXAj0D{bU8_Ar}O2_=W3DRw$SxOq*3^WRY`j&u@HiKyzC8>D~C`^vx5eVAWD;q-~|vBt|w23Pz+y>M^o$AxIzwAqL%&ibfDvC^qlw&H41rbvAX3caIq0(Wo<tt(pV%#K*z!j1ZVuRe_*YV4AMUEX9_K=;GCbL%w*hmyt2AJJ`oGx^6(4JI70O(3h>!N0R%c3JQa{2`qewk=}#5qWA0HZnM3EYBEb{BTly+3c^y$7)e4(OTQg79yQ0z!NLO@z52uG>9)o%L%TL@2VG$C#;upz5DlIzy53Si(p#HLZ`vPxo?q`g)`<w+U!QSbTs;p^Pj02?K1bEwukGd;)A{$g=}qS#>@rA18p_jSBpB3b{CLWqP5^1L8{|77c`Xv?%y3moy2#-}mPw4pw$h_3W|>yaXxg`PJ9TCLXP+l})9%AEW_IoqQ<&r^FC-O;4yP0=0|e)^r`LDA#K=Y*XD@3AC@6p`l!R!4ES+AbU`CP^XrV9&PiP!v29X1BLZpHUG9ZK$o7JhF8l_Flut&^<c9vWRIH(`D)+{=H7uFSB%3x6xsK-p$^~ADnkv*Z#Em1a|_-_ot7*+8)fODQ~x_hzkOv9Tl4I=n46k?tXF_WT00AK-#i3Voz%>$?xWCTZWB??w=7X}13F#JfVk{+ZnRs!Xep$XJtivmd_yIojp%y2i*kkNXwB2ge&5SFGw7$AU|n2|yO3K9^2VIhbi3IbMTj94uaFIj}q;{0*9d>0h$l}LVP@pe!6?|ozaX^6dB9&5(%aFGqQhaY*o!(Kja&UE{0!`$FsVm<ulPW*=_&eq{8R&M1Xk)iqjE@!^;1FP1gb`#vkY36t(M`C#9o4czE4B|vBe9JRl+4y$MA)1!=Z&0x3#oo>tMj4I{8L4@=NhK0)L|WV3s9PRCo4)<`r_!f0Ovi~x+ISYqR#riI%rQ~b1mp=PPe_Z~-u^`Mo7_xV*RLP)t(uC9Ul$`Bqn<m-b>Z2EGS+z<z_6Hv*J2Vo7aV0N8DI03x<h2#7cE?o;OPhdGFeR}o)i(8EZ@3TUF~hZ;q}2^op5_(!ltm?g~;PWqXUu?<2hIt2(baGA$Wt}WXap!OD6g=9=$8~gx}Pf)R@b~$F$=k-bmz(_^vmZOIre*;4p1znB~}GJG-+C+l<L>`11pMiN0nq$X@dAEr&4C{g}YqhIW46efIN`cPLU&K?#*0$`v6iGg5?WGA(1Gj(o1PZ3o`!ck|CH%-weB;g5i~YvALU=6!a%%VY04apR4R>vhtS_pb5tgK*_M+LWP7+P}XKN^7`ya0&fl8yb!uYL*jyI45ix<5O8BV|SSe&)s3WIU04$VOqA7cda@cVAx`Vw|H#b)NEm5vVci4MS@|C0g@C02vabSNdrj5NXkVe6vnembedSYeO>jsZWcafN3Cb^);8h;1sVxtBqa(JVAnIurhuT!D5Z`;gtH3d?sTinFi4OI2*EP#@=hgYO_4=ZNQ4B!G6|4OBFr@AXPi8`*0WDmW)*|@)Me++H#Ir4yvgI7;Ry~d5jYfwqm*<!O=&lJqQA>`>B+sU!Zq9lt3t;7{(Z$a2h5&ame<I$3g(ko_vHQYBmbV~a3f;VVbrRp2pOB1wInL>D~ndiilU5;){s3K@bB#k()r=m+$8=s(cyXgT_uHWyi_;t;hAOBTyy<lOwLn}e(7HWW{wrsx12c@3=|bi2_uc9w6UY<iCRytpHwjEJm(>F*2^gCg)x#+HtgfZVI~o+VRIWJz1cpr#x5la-QW!^ELOoR0+R_U3`;3WUe_^Q6ftN~Ewzk@%K=1)NFgs+`glXYIID0Wh9hRr7>_)?nkqw5n4n$ZgiAtD+A)tIuat%p9kItWZNf`q+~&>S^RuSwczI3E|3BjC->RkLhFPA)e%;{zf*%vfCUC>e@x7XG!Z!98^Ny!>$8(Zb3H0rJ+PS$<*yxCe(t^K^K1?^sq|U$e&CjlPUrWoMOFiA#-ezVP#l|cR<y1U^x6HM<gt*}Cgx|Ia5F#ZN<2C9Tz(j;$6G`SwWQU#id%5s)$>!b{dCfVkoc~<y@_l<f+kMS8dpX}T=6L(>oQ4+KqoQU#HZ1-7b^LRajPe9Yjf76fu3R|cF@z>@KN~D`FNP+RVOmRXnq1h;k0+PL?5o~$J2*9zxUA^t^CE4%%BrsdnDDnP)b-)1ZUUG|0jMHcq+=!~8p8&LsX?>@!*c&i>UntCc<`(4-}#Kt6q=&Llpk4oaNqi8Y3EaDG3HJj)BKO$R;@@spfZ?A$U6XaNqWNt|D-*nBQG`kdl<E<`uud>#!TvEErO19KFH|k+qW=dwvQ(M?zF2-pja}oDw}@yHyt$MFWxGeL3_gJ&)}XEkKU<6#}2Pfm*Yq9w^=yjm;XG+6{;QdTKe;EF}68&@StS!^xLsc?)4tUZPn>lo$9jwXRz4oX7Kmt=QuKtzC5taFFr3!NnFzM`_<bng`B#Vzca(RV-{x7oVgJ!_)giPMDx~8=x{t1Sd6H2hJ+6%i#cEhw{he}Q2|gNG8u76$?s=#LDo=TEU2alDi3;57G6^hiaj#z8W<Jc=!m3oXAR!CcAD<QS<Srq^A1Q88M47sv&^0yq@p_OZMBk|G=@THnqIJ0t#eC5(fEuNEU&#$rkRKfbLh38?z++%mmq&IE<h!`QB6QO0ve17U*RVRQngS8AO={-GngC9X+Sj@3K;;fkdzO+D$pk+6H=i_g)AxnX#hH$og$(!?PWz$7{atc>_Hf7O@g(=yv@w<=j0M!&nG)r5hjPkF6gZ9TaY93-yb{#?lqmdL&Wm@Cm^MD9L?!K$P;840t0CzXWmo=XfdGWL=GBAsyAbw49O6R@USG32$;i=f-#^XKWydVL^_mdP_03eLSzX*87LBF0yx0r<cW~9`QAF{$_Uab)MR2pBS2(`Nfn3|0c<sidi~@h5qUCgOV$dt!J<+EH>5$;KpjEI?7P5DnE}L*X)er6*~w|iHyJw6nufUuWV8a%QWKb^vl6)KplLTI2`Z5wauZ<c2XLnstZ|7lO*+kS$8gcsj!HXdL&<B4onRWF1AvTRokt^V;o!qT4+9$>U&Nd0C6?HtAYQ)IkZnft;6C2@?SN?&)_uAg7;O&quULYv1h{s!bYJ14USMQX!CEw`Fvz0np5dzd(7`-$DxDtb;T`qfWa=R;3*6aCQ1eEg7!K8$u1;}`Wb&-P#t$k7qyUX}I2|qWZm9oUrh4AcYIeq*c%?7$t;%L*E=nmvZ|$Py!zD~6LkXhIZwt%I&Y5luD7+#!F^s#3sE-}I6xPV$a4`(jAX5XMEDtzxyVrS^og^xB$pxMJd%gB=o*qEFcmJQttJh!#j<DX;8@ilTR84pChQBzuR(JD@S^EB>hpd9*R{A>(g=Q{)#qGqwovhTvD9#%TRHqeY7(*?FC@48#OA}T=G{a9$%&BTs25Rku<<nS9*+`)iNT|@aH;(KjVT^@9S*AcxSQ3d<lzj8}&HM4=uNS?E8qT!bkvgVk7}7_>d1-bODQiF}Sk|SYSj5XFOt{J#x{9$8Lq!7kG(zU>6O=0lCE?{WNZT%DAeAV%7FhDZdS)Q>({SyL&m1dvblEj%!y)C5Exf`)p=_MfTeVbTiwilWVYa-)aUJ9{Cyaw*Jc%u1H#j&u(g&6|jEikRhO9ec5wAO)@LPc*+sO;$o*rG?wc}V83tx;aiam9rjN=rmsA|@Uu&gYz8HjrWq1cQ}Xc;ykYu?761|7+J_DcopOk<V!KzmBh9_KWgYCGu?sjA4^6CdDSd4{%lkeug%f(5NC(~ryVNLPb{JkEPDb5Iu1rQnmr4_E~ZXoxp83%Hj!cgc&4nvM+UVjX$x&c2$=HBBl%CXJ=FGODPh`Q_eYv+LDMS0Zb?FqFzzCPoxOh-DB>G|df0rrZrqFV@)kn^93_%DB>yxLEMm%r=$M;QpQ&u-BihpYxh@+I2TM5~h{w%#H4-)oPG&%80n`G!M<=+<Gi9^_a7p=F0M}=3ty8CQ#&3J-f*C)0~E@IOjR~&hB#NE1a*Bcy{r=?HJGQL8f}k*0`D0vez+~hqATjXRRLlJWS_@D0=r`Nu;L87k&PeSVMd{1fvI_^8km`Vt2h_ACkocFh?qit*Q`b|KC3UD{Bb8na*K3vX4>-Wl-88)vO4f8zyf}J9)4lPrhz!weL?nA9GE8#?7;jy<6SL%lvh9KD_Q>-*Z2<NAHz%ZFy!I{P}l%e5>K^8#c3CI8QroG_&PKvyY5Isxh09AC$aWrmI(>N<?b3a`-7&d)F7GWV%ZirD;i|#v!XovWmNx&7oz_pKn1k2MRpi8jxC#$|`ZB`i@loOR6TGu<IW7bz*g9yov3SaH(m0LDXIGh9mQDnR~^$@oK`Q%g3EtTyd9v!^xFY^d1qHc6;t9`MehB)+JcI9~{yvoQP7CyjkMosG-&-R#8nCiGHASjb|YwVzHdOEYZ~N&CJo^X6h-5q1;-mV!5j$S-sGv`0h*uSg`DGwG&O}zB#9%72dU{frP~wh;OD$N~*SBHpv)>dONMi@$bY9r8)QYCG$5hjmBdkzfUk0HLV;mGgGPWG1sKiGDeIxnIn~`W#m_j^~G%OKMvu!$)0`6#BVP6JCo#GJnQc?efJC0jwi@V!fwvyU9CjDy8d&AUuTe+EhT4J;?dPEGa0<j%sBjfJf?<V`p$1Im&jAR_q#s~;c-hRkym|l#w_wN?3Lqfg)b@9tKb4Ei@?mB+A>#A6Rg$c!s`@SB>I=;*Xy<BUp{%E(dUtL?-a5&{JA)EpLc8Z%_ncZT<1Eq#pd$Hy8J!zjhwCGQ)d(+c8aE*IeB&qB9*|Zw%_OXpYQp#+*2X%guhqQ'
  b'A@4~q*fEWkZ=I@!WMg9(A_$&nKl!9=*`Q~4X@I+>I1tKVy&2@%PDE3tc^_QzES$~m7sO#Sc9D^zOP7Cn{oxp98sF<mwBGDZq}i7oag&<wZXSgqn@ltQ>y^c|9834Ds*Z#tgvkiufd9^WSh-_w3Ty85ks#ux_DtR7OqgaQ%&g56bsr_7T}DkkL1mO9!!|IhFc|erIr+?n-aaU3!t3Sl+IwJm!sMqM(^yz6RJX!pP*D(AGg3;o^PWq!!iZ$RK{|O{xL!K&p7JxK;e^PSi;VoT7#dnSl{wH?$2?s^;>i4kY`~f9z^@oEwypVT=V8o~&LE~3GNI7JIW()ocABxib6QvazB3`}dx@hE;HEM8e!To1Nb?Ca8=;Ihgjk-%dsO3QWk(&bdfG<^n^a;$+TyjFs^7fo>w!y=|1%Yx5gr~2Z*RVjytUHXp7%R$vM6Jsc~_tMkzd<7TEC~a_4)5So;kKU^Up(UwmW@maZi-Yx@mYKvXJb2#p4%NbV7*4KOGfm7pe^LXnxT0In5yo6R>c%U<(Bhk`)h!k4kCamL2apuj-k`5%;+G9K>38$>Y~d`6r2Tz-9v7khWA1JMhB;vsM;jiKBLd2_e%o@vq;f+N4%a=}kXSYTRwkQAETerG-m%^w$asK`@dvq#gW+z7+pY&*K-@M;!<8AxG&dLL@4?f6ZPG`-kO`>!UW1fQLYb$?2RP@=auP!Bpx`VF$QTQr79>Etnr|ARB{3soOQ&rZ5he2k6z3Vt6-H+D|-L4RuYf3x7WOQ(B!kraylXVUH*(Pv@@dn{n&D^RI_i$tR!6PWE$KWLPe;U%X_x_e-Nbxu*Y~XMYR5{)?%Q;K;95VIU5F6-qqUx##x7gr_0(hH8lqQIq(QDGZW_eNr#*$$z)j0~ecPOSIRNT%Ki$u^1}DEFn^-9^b+SQwo)k<2uF0Oouv{pRG!=efvYcD+=2bU`~jh)OI9s*gI<|#8qWhut&43{IO8_z}SIi21bMo1?|*Epps=d=}&P&!Cnsv9HLlr2g557S%0xaW*wH7`<X(c3Flvr<DR~}#@iW3c-=*DkFq$)aL8{3LlS{lv0%7_9hMLIexgzIv>>sQP7XT`q%U(tG;X2PBXKi`eme*v$*EKw`chTU=7>Ur3(^4GFy|!bV$f*#VAK(n>ES{+Y8rzY&7~~6LWp-`<AuwRJc=}%UdT2dgJd@3-I{E#HLNae(XHV8QljI!W;w)7((%4d#!#La<I_p=x@`|Xd`};*wKeWv33f~qY!z(nHEz<308q%r(qA@0q|HiEn6$^rC-k^XRf{GPZwZ-|fm|^xL5n}UA5?DcA0xlxA6oGqdKG8_g$_Ev4&}S&G-OP~XS;@(nGMeFVKXENbj3ExN)%$wcBtFs<&PNbBQ%haoE!Zf{w_z&@`-vK$Yt00@qQ*L!WpaL&{M}nXZK!~C%1KD!W<#pkrHM0tl!T$$E5o_^(5Q&J99098m=)2xT-~R)Z}7piG#U6aEif=!a1iDC06x+(5(Caw<rt_J={Gl0`ahygvK|)nvymhUB)7+unvV|>Fb&^LT>P82IQW01G+~XV+~bQBF9_?s1B6c3H!i@$6FqqF@vFgbYL096S+4YhxL2>Vxg%(p=c-y29)s#1l=2Nd=J;~euhi&+akyU!bZ^JiiEW>5;e=5ieBe@jy@8D3Y$3dYH<<gFvS>6pQu&xiAP!Q*xv_MSRhxhFe5kjhitzF+5ItisJan>{LG=(XhRW0joRrH!lK0%TV#jY0fC>;Ns>`WJOedS{zm$@#lBc`tKXBy`}Kbu_=fGFG?2`7!)A?D^M<AGe<a9F?vK0@V(&#|Kgl0nUY>WiXQzt{Zx_K5I>DA&dfBl?)EV9zB0+x0k!VIYuQ#uh!({h(BeSP#7}>`JV|W@!aOsfjlMs?RWh#qyn&+lp$Iw4|#{W_XOW6%18n83qu;`}3U@Z7-I@Mo$zGJ!i*Uz4&jfnfR*9iY?A>80EB~~T?WIfQxmf$|{B*3Tjg@1kd%@Zlz**ui%{&)(OqrvSC;QH?aDhHKN$i#Ez7-7RwKpU6>z6cX=3VM}3AzYMxePFJ)iWvjkBd9~DQ`k$WR1d3gB4nfUE7X(-?oYYYKXNAE4|q+&iJ>F_<O=&M_>Yf&)}bSb`PlVq;d}5uG_RyF`khmOhzmm@2<I0a3~6E4KeYU0yV35{;HjP7-Eh)@Q@|7RFGMiT!v@@ic9w32H<&e>TF@M+C2LW1ZS->nqq|<>G_{1RUU$xu!baRc&5XlY5e+efbBSIHAj(ftoJ5#8P9m#tH6ioY#|PN#fWX1wm5O7u05Dtv!Qai!X4p@EZE%2kf%}zmP*d-D+4`S9p78qk*D7a{BHL9-R*~AZrSxPPC2}O1J9e^x2iJ$oaOTza&L+kPZ7O(-Gjyp%Dk<tO(Bq)X=FWy<;HL2H0~<!u5cGuXK#=D+`rvHb-0{6@B$3eE?LM&Ksbf3#$(aq$YR5KRP+H%%yk80#7rP*Q<UB837q@-()rISe&V`uebWAaGn}V-4_m&kIIHkRsYHsrI^!1S8$iWf{3lvZeJ~`m~I`{~hI*ZPzNh6xgym}Q+)%wo%wswm0{iES6AsB_jgyJI!bD0j7@~CkOR6UyFua?6n8${0GT2vDqFekYI9op+@k9s#e%LXvYY2#7<cJXRA7NcD;oi0W$a0#iVZM{~CP!ur`^IAh9J9exGu$d)Pe0lxi+s`-8dfq*kZU+)cufTD^@18N2>gB%p3YKBH<(Qd5!t>48Y64yXvIeQujy{q8F8ge*97X@1++^$KV1&%oiK@C294s>oT{mCe{`+UGa3maMoPu5k7+}$Sx;*}%YXzyIPEbT?Bs!GpQPk!f7~=RdjW1Y5*Lrb;gkxbyEB1382Ek1u1;W?ZAKRzjsm57Yh*wPlNHCDjIL=4JS)7;p!7VWSLsXaNPd84=k7j{A`WVDYV%pQbXBV_QbfA(QxNW^uWehCG9dg>s7Da9`#~iwmtS0S6{`cQ}!0(p4b(~3+G;t|`*@BTO)g`nTa7Y;rWeboMkZCJ({6TfX2w4KJxOEn9X7|PV6hfhiNA!i9&N-C_@*gN-=uFA6=a^!nykxX!#$a`7Rh=V8pC_DrE8)gF8Uc)N<fTy98a5e@R#Mv_RF#6W62dITvoW$$A<AQjuCS70i%bke$ke-a+-v~VXrx_bGdHd^HZci}0TQFDD}WINEh?iBZa<Olo$5QCBB<g8P7y84nR<5CX;IXiBqmI0Y;m71lS9FIOjUI%Bdtvu)|}1j7gb`i2KH$UCe7z0t<sUWa&1F``WDO~39DdMgl_iC*6)L30JE>T1U0+M%4oj(6>*6JX$j^Cs6eYgUE_U^tRozhv7`}%WjC9hOhE)O83JQD7I@*YU3f%sfHtIucOPJI3nd%?Va$md&`DJIH;SbJkOv{$x}M+><N{EfI26&S#DbYiOucIilXGx5!%QSL{2Y7njjZlG9i2)WoQK4)36Y2zN#r9PM~=*GV7TgM6-Xkx6nViZq7@Lq6h`7(V!=C7sViF;sIOT}Y#7fZ^RpDIoGB_Ta(FFgD04Xuht@g(=@fyZS4ma0=`dI0-|_!9J2}<jn8h+VT(J93$t=)v+_f)6IxWr%sZUnAc`XU+!w1J<jO{1<KY4dI%D%Rx_w&E!M35OYAmO8{T-6a+dFn!-Fjd_ssj}1ctV}3~bN+XlSM!HQ;Zu8JO|(djmexzVSv8kaVY@p%mFTD<VUNZw_aYk`5#dO0fbSTQ2xWzlK@louW-ot!wY8}JKwt27e>iG3b2Kry@SzN_^I^9fb*gD#f}3T(vz!igS)4F~5bfqI1hBNXg%cYgKc*$?O8+;@=+lJuUz<0edVJm)Y(Ww%mJmS@MiLBRt!oiPf>T}{V{1Ud=bms~>`GF$6l{P__wX78HQG~h034?VXDrueFanUn&Df&<TP!r~(oBeBG=!>fGsOc2I2E2~Qghp!?dKz0;NtdF0JunmV(*t3A$@uAtd~b@(pso&2sSaujHF(0r5j@5=){+pC8#e=w@f)^h>13bIpNE$40UWuccN!@c)qk^2BgRoY$SO<awerr%-7uug7)PJr<6E8ZIUX&=GcefiDSZ<gJ7Eky?VFQf7=9iCI*}>Ps8H$px7;&tki6s_=VF$tVMW{?&3$7Bl{RA0f_gfn+38Vc?b=R<X*LntywFY=6R8P{Cjx)kJldIVOR=MmLQKg?GNSFkZ(#Way`zEes7oRL5*1ts86u{3)oYDpCk-7Z>M;aT)+;18>>t(&HmpPP672G-^tq(?om;Um?dR1<V57rh0+N1grk??qPim#fKBo!KU0Fi*_e3XCz9=mX7Xd6yVNWUb@k94(!(rpI}w6ZXQ@mbS*$bK9Mg#tL3uDyrN_v`v%#mGYldo6Ax1@vti~;*h9?&Gyq_jqW%#>03%ar5l!2x{ov9d+@^t~~SPq|h6{eO$3-^Gp+!FakM~o1BbZHoyQ{giZa0N-M4JwuBlw}ve0{9|6{(q^j@dxIg?67MSdH&sM8npSH%42V_9BOtMRM8w5VZHyy5o;Uk_5aB6t=m8vXj;H5iKqiaiAb3WR68)r^{m6nId3qWAu%W_Vv4h8Q7BZ|VJlh!F$869HFcrkXTG-&mVNcCeKLrGKohTGu57epA2y<4YNeuu7(qiwQ0`I4PhI0r9LmlbOWPLYD?F{hXB2ocFu|BSIA5D$Zluyx5mkP_Hwu|VVRS|p-f5#sEty+I6uxL;gqX&JvO?N08&^%s7>q3mK|v5zRmzmerGqonM7b{Yy#=@5IkmaYVXO_-MoNBjQZF{Ix4!LsUJPS<gJ)^E224cvumZjR$B_IH!&y}FI3BaMw0Yb1?8@`2v#D-mqnplNd(Hz+JN2!d;p7Vn#(=)HRaiq1haK3;2T3tED<hKX!e7Yy*1tpkjzlBJne}<Mx;7Lq5bLDkah;sytF*GETYY54OdH=bEs&0N{eQRbJLDIlv#daSNF>>fAy=TxWT~}oHYg~ne<?E}6HKP6e6x1h8q0CP>VsQZ#)8?$DE1<^w2cNxMf-O$N|9~0mgY*qOsbbyn1xAIIMz-WZRakP6yfmX)w_+{rD;qpJ88?_=$pkRDD|7psib2Wu&%Da#tphfSnaT6gPFFIq%v&-Jez~c6ohH8;fHe#A6^V8zC$MnCTP3JxrlRFTCK*HD$h&aaj`~@6{OEqb+Elo56$f`Y;=TjLF`qRkf@|lwtfSJAa5sFWpHfPaB1U0CO$J><}$55FinD`SnrG?8tP!ZNr!mB^bljSR^95&8#JGAOli#7*qxSa>+zxlXW}m-KCJ0Mc921dnT7<?iiWr_^$^%_k<|+Yf<*p`ajgMB^TLXbchMf7utg6Tmjnp-n`Sft-Fnc3#xF*fNAHYQxsWNLx4*Pih>VyvvIqZv{$8vX8Ns&qZjj^(f|XVN=$Iw6L!bq-JP55Qeqnjcey?EWq!0rgkH=RcN318!sbt!;;q=TVW9YFGMuoE%seQ1K!$p`FztsU4MHWIC?e%q<EeXLmCcqAneL|QV>+I;$I}_<2IyT!3W3V*=?J9?e*}oz6ERroK?g#2uQ%Z>UC^-l_>xakJH^i{z049l65*2??f%t<MrA8JPb(n}`qL18yuGk&Ilo=?QDv9?7Km&L-VXmRtZeIR)8X%G2qsT+rRP0GmXpiX+`)5>WziCm#h=`Cb)ik}GAkQmjyDus6jBnda(fep&*=}0E{J*_?Q(Fc?AG-=;b~P8qnOS0}X4k(wsxu7W|IfdyxWY4K!gO$uP!13OgcXVij>H`P`~C|<2h;vMnq7<G9_3F6t$Yjj2+*kJyUz9AoSi@R+Rz92lsfBvgDFFnx(CL#r>4|Vix92|;DfCouP3MgOk@wt3;z(0+z0wFBhKvn>HgX@512#yFafy`$y4{0r362`r30xRRMH3hLJ98(g(B)yH|rEOZv;OHApJ;nAQeX;S5l+xZV(gvf1E_nk_Tj>h7t}k3Y3bO4{(NS7a<&kOysupi3k_g&G>bI@rsZJPxDHQib_d{CvlZC_`t@6fr6QWSf*vRW<naDsN5%lH9q#I%pKkd9}pDyk=(!6m^{JD$tFp7ey3SZzATEqXAW77&XP3x-yvIqA3dvj)<|X;_I+_defoeDibX^QFkrAz6+l>ZpUyvTlO+!c<Wo1xhFdH8<AIF8bojp>bX(44V*_Gm5(H<fFfhsy>D(Jn9&Q`HyU)cg=+D}3$8JIb!!2cVE1E@?>1XPg*QB6K@SZgs-P*0!&$9XGpyA`phw|5jhAU-Ma}3qFrFi2-G$3t;Z8afF+uji&Lr?wxpArATkooe@Q77B_pVvgUcVbw}lk-e3lz4aha=+L9>{U}Z&P>-X@v9XqP^V9LIR1I!z42;Zv(~DMyEV5n6KI5Wj9TX$e>)E7$vCL)5W}1nUZf*}jofaGRt{!x%M|4uMrm4ZR$<j*AgDHc^4HJz4ZeFcWLc)9Cc|RJCNsuAuih}l%1JA`*ME&1PhACjDuW`PTf-fOvM@=g&rZ`!13vLFIoCSTb#w3MCIvk3u!c~cJ-fvX{Ev~rqZW+4wC{M@kAl`VlGaO{!x@KFaUG{zv%K0%IGBpCh^Qi{Fi}B6GT@o7$UNmc4*82~77Szj`^vMIl0SeEG2x?Xjh9?SJ*uA^$VR4?63Nq~=56zT8De|zYVB0I(vO_tLBj=*&~i7kh(WIj!tup8Ei+J*MMdS_Yq6(28u;e*jX~qqWT)zWAP_kSeaXoL?`8;|rA<poOhSCmezU#?ek8-Za$DOBAfF%|J9KR+Lm|ofkfTXO4{32_wbMR(%;tZ-DfddF&R;H7Mk5sECarCEs`08Ohu>~jZy?eCh1`)&6eJ-&f?NO'
  ))
  require(len(data)==381706 and max(data)==1)
  CAP_STEPS=iter(data)
  firstmoment.cache_clear()
  tensor_value.cache_clear()
  tensor_deriv.cache_clear()
  momentgrad.cache_clear()
  pair_angles.cache_clear()
  late_deriv.cache_clear()
  endpoint_angle.cache_clear()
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
  a,b,_=pair_angles(x,y,C)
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
    return two_planes(u,v,H)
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
      # All clips below take the full chord in this branch.
      u=5*C
    else:
      q=2*Z+X+Y
      u=divup((1225 if q>=0 else 1224)*q,2000)
    w=max(0,min(2*b,u+b-mt))
    L=max(0,min(2*b,u+b-67*C//100))
    # Combined upper contribution from the second family
    sh=0
    if d<8*(7*C//12+1)**2:
      v=1+isqrt((7*C//12+1)**2-d//8)
      sh=divup(137*max(0,min(2*v,u+v)),16*1911)
    h1=max(0,min(2*b,u+b-12666*C//10000))
    h2=max(0,min(2*b,u+b-132*C//100))
    h3=max(0,min(2*b,u+b-135*C//100))
    return divup(55*L+665*w+160*h1+60*h2+60*h3,1000)+sh
  require(1225**2*2>3*1000**2>1224**2*2 and mt>C)
  require(weight==55)
  stack=[([-C,-C,-C],[0,C,H])]
  count=0
  paid=0
  require(H==158*C//100 and credit==168 and mt==11666*C//10000)
  # Section 5.52. Distance in units of 1.80*rho, mass relative to the full ball.
  mul=Q(5100,5076)
  for end,cutoff,bound in [(12666,190,720),(13200,185,880),(13500,185,940)]:
    t=Q(end,10000)*Q('1.80')
    if cutoff==190:require(t<Q('2.28'))
    require((mul*t*Q(435,587)*100/cutoff)**3< Q(bound,1000))
  require(Q('.67')*Q('1.8')<Q('1.22') and Q('1.1666')*Q('1.8')<Q('2.10'))
  require(2*Q('1.05')/Q('1.8')==Q(7,6))
  require(Q(4,1)/Q('.1911')*Q('.0137')/64==Q(137,16*1911))
  require(55+665==720 and 720+160==880 and 880+60==940 and 940+60==1000)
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



def arc_boxes(price,more,left,h,blocked,gain,u=79):
  p=u*C//h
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
    require(u in (79,85,95) and 11<=j<=25 and 1<=len(prices)<=5)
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
    (95,13,[475,390,310,180]),
    (95,16,[470,370,285,198]),
    (95,19,[395,308,237,190]),
    (95,22,[335,270,210,150]),
    (95,25,[279,229,168]),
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


def two_points(price,more,price2,rho,L,K,eps,t,scale,after,lift):
  second_clear(price2,rho)
  disk_clearance()
  tests=more_faces(after,scale)
  paired=integrated_gain(price,more,price2,rho,L,K,eps,t,scale,tests,lift)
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
  edges=edge_terms(price,more,price2,rho,L,eps,scale,lift,tests)
  for j in sorted(rows):
    saved=Q(0)
    left=j
    for gain in rows[j]:
      if left==41:left=42
      h=left+1
      require((j<=left<h<=41 or 42<=left<h<=54) and gain>51)
      corners+=arc_boxes(price,more,left,h,j,gain,85)
      residual=Q(gain,1000) if h<=38 else Q('.95')*Q(gain-51,1000)
      saved+=Q(3,2)*scale**3*residual*(Q(h,1000)**4-Q(left,1000)**4)
      left=h
    extra=max([Q(0)]+[v for (u,k),v in tests.items() if u==85 and k>=j])
    deep.append(cap+lift*(saved+extra))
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
  return min(vals),edges,mean*Q(9,8)


def integrated_gain(price,more,price2,rho,L,K,eps,t,scale,tests,lift):
  require(central_gain(price,more,price2,rho,L,K,eps,t,scale)==Q(1140400,10**12))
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
    cases.append(cap+lift*(saved+extra)+second_point(j,L,eps,scale))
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
  data=unpack_bits((
  b'92fxr02~4x9UcGx10Mn)A0Z$j9UKEBBLpWS10^IT0UQDV0{|!m1Rnz(B`E?NE+|4;XgM)KSte6i(okdh0I%zK0Du4g&;S4U0AaoWI?z7vxOxS1TS~jzgUrSCCKWY+E3vz|Tkp8{FLN&x+wQ{ejyGO*Ury`i-h1AACy!rk&G&qp-t%kSox5ky-+Sge-p{T&4%W~EwivIz;5M1)000dwG2_<I^gFk9p(}a70P0U&Jv+PAtJ<I%;op15pdOdsZu<Is_tWoaC;$%ZyYBYILR@Lp=HcjXtS)Qa&9|-hV!h9Od0S0<_kBL8*8AA$(8_>j`!n0nII94@?OT2Bj(KnvYensq-){Q0*57u`)k*bF2Q_ot>)D=~4_8f<WT${vqsjNP&`O;HKo>T{Bt7?e@4AY5`{|sGR=eDL#`bl`Z+i~;5cTffgY7SE@1E^Ccf0R<&9=Su$IqLCk7e0??tSl2C{s|-o>!I5TC0wlDWDAv8UO`tg*r7yMdjSyy}P%wreuYCvh?fMb12un)1sl~$4B1)0lvTwmNP7v0q?Nn5)RLwEVqCFah=PU5?a96``Nq4&;^+FK(&m3ZL}yN3IS3m3XeyoyYFs#^7+nP**gHB2NBKyF^xXwkaZ~6cYEIFLBVIYz1_0C7OwjDuSL?+Zf?Ed-Mm2rilU2Iy>ZWVw)5Jn*G#@b`&R3_iqfhStVDh9752U#J7HJWW7+fGb~?LsD*DJhzVCK(ceIP!eeb*PzWafE^>ZC`d$I2OgYKH1mrciaa+biY*6bSF(s>EIO+@L|u8Ie)EAN^fOMN}($GxMJA3}u!tLwG(DeHWjUvGN?_RhWcz4Y?+_t$;B_q))S3*PwXIxo4U_VH(D-*2y6+w9w0UVCx$%hrnZw{A~+hnokhwpMeylN!ycnG~+sAQxcXSfSX`KB-V>0i$l(+O555OJmEtFRndS`SS4ey|Y)wbEa*z+jiG|ZYPEBS><~{w%2#AdhOJDyw$Orxz(@(I`^gZ_onwVd)=eGi1d}Ww|2F*W~$ohs_Wlw^J!hTcCB1v>E-er^}KoA=x=+n_hv)qZ5~9m_h<v(Ue8tT-COP7Y3<P6xol9I;hk*ivukGV;2J)j`5p7lQ`Qw|$9=s$^Lk?So{3Mfq;~JOdu39ratq5*^h$ggbZzfDy^^*abyZf{sp&Pe_I=Ab`*(eN?RUoQa1H~L-sRq{f{oqP@_;Y9gQvZn?%iEg_TO(%yI^P7-aU=?ch<9f>C?IEo|ugQUcL46Y<a`3?~k)LY8`iK1F8?cJp0lQq0!QZMBC3{=G9q4TyM6ozWQ~(KKD!Cef9T&^vZplcXPP<_tW0q=H64%iUS#dRN3xn*{w%fxDIsI*12#wwp-1;cXQz3KA!uR*4n+{zLodZr_;A@x8FAT_i9D$VA<<ZM2p{Zx!Bfwx0jqKU5$G^_uj{;8qYJy*6q&7T0(m@p7q}bnFIt7K?$jeG>lCt`bZ@)2?#_H3VJE(dY&~Wl6t1p1gDfyA`?-R(u~N5q5v^4lSv4I1XVxLRQ9K-Pt@{dPt<7|0SY7`2{koOQ)vM80MGy=(nKKws(+rQnj~qdJfW!DR5bDY0ZnoKKabr1`~JVpJ^FRyy&ytw1<Q~f1i~DObTmYo9%YuGIM#pgTtJxCk-z)evbp@|baI7;fgA|nxZo<tP+GcOMgCA<dvJ3P&j@Vwu1Elv2keU<$NqTr?nf}c;KBJUxj-L!yk7qt!%KO0!??9R4|VYT=qv)>zH9@rE`atOhqWIakSIL?v+{FS$9WKs77tk(WesD6_#1)Uo8kQWS&t-e1$*ZhgKv&H&bfV-;z-BGdbZ7oFc+TQ<a_^*uC2d4{3g8pd^!pEhyRwY+dh~D1ansf`uO<1t|t~?P0SWVBkl5HcuE(|mkX?cFM=s`ZU44jdV{t!5g0d~nbe<6#`!sZ(TKH=F35u60(j~_HQ4%#@$*A6V70hwp|7iE=!J*C>ytA#dl6;XYZTD-D)o2ucY;Kav~23=qviZRBLg6oqDUeO7CLan%NubFoLAg$9}eGl%jgwueQsZ&P>%uK>Ff1X^mXRnNaY9xhtCmd7*@0-t|3(}3xd#L%_@EkLHnBkOI-sc=s`$R-C*?D2+a$hCgq<2Tq?^XhMN~HJ*^Z}5f{hLu8!NUi<v!K>(0#7^89)=fo0xLZ#TS(MHE<qpsb8DMH^yPW<?N8MKqH>@8WS2F7_NRHsK5BtBLo;oZ>9?YmrBlx(8NG0v@osB8ex3(dg%cS|Jh%@U^hSD@!W7hwfnrJr6c`XattP+7elb8P0xfZTu?=#WUcBL>!R(9agU0Ng{Bs#Ljh`5N=TIO+-Mr(*dNI<HU<XT2J0$Ef~9QjnBWQXJV^WvTGT&h7+WY%Sj?K2!Ul|{E4hbM!JuUO1Xz{<<NKM-%&pAxVg=_>6`u`06`>xSeqen97q_wVDg#^He`z~VZ`L6P;A7aOCY7wdLlBJMLLFZGQ9L!5=dA5t=dmbao|A!#o`!^^JXBHIvoQdJ&`QtUA^5;Nl@BMN?g1;p2R`Zy?!mt{QG#<fqeo2*z0#zdr+Bu7BU5*3QrZ0{Y(1!mpM7noxvp58EM0^xl$s;LXtMbZq{C`@y3~%aCTHm9Aa>*@|}Y5ELJgyiXz2|3*v&IwDg#;0bn8uD#j{ufkctR_12%?oy_pRq5354_Y_UH8&Hwnbi3I$sPz3QW+J0AvWtqm*Nm4*>tqUy4d&u4o_DUzSX^(fb#uF>!;6SJcIJm1->2&j5j#+9C${{3db_io-STA2<f76swj<{b;Olq}AR{)63vqsfyT$A{Zlg}*Wyp?QRrk&z*Artlc;Pw`XV8gu*T-=xUzGPvH%Eymc!?{?4)y(YzYRQ*_j2EzKDFTNw6(l26l_OWyl+U@OJEG?R^B-lph+%BB(gw-Nd+&tp0UN<Z+d1pDLXbje2p%uJp1$P|A%Jp=f8?U1yB)16%jJ9V4)Obi~8RO-<f=J`+R%dU1j5VZT3ymO1BF;pQR*`DW=4*juJG|ciY6YifEalZzBi0yW&V#q=32=Wqv3G3!=sq@Ahq|%E@tb5xHur*?(5m6^j@*_xZrLI=6ghxV8W4o-faTjydMK#zuAc>O^=pBslAy?cWLf-CF>HSaL>Z9Q;;gn@KQ|$KN>7jl@|z8!QCcaE3ZLw-O3Iur_B17f)l^VB`{Zh6t+%Gsk`yb17+K6(TC3D_FQRc9&L2(vk&0DvHeWza5<!L1zP|97ZUs9P0GfiULSnZku2TP;7h*g=fTcxURYPA}w?69(Q&3cp=Y|6vTSh0Ww2O7urRlB_j6CMD6f$FaPae6GEE=R`)us1FH%RQWfk7kY{;u6Na_n-4J{GO@j-09DJTF#)!moDkJ(j=p0~KGZkV4!MJ(fPB?{~^3)ULanfH4xR!Xgj4rwyYV~GU>+8=Gz^q9rJjUth^iH8xyf-+%KP~?rFK49>JMy}UFBs7rbC+_(BT>m^sT(ftF1RL;sx7hles_<YWZ><oY$_{@ib6?+K~W5dO%%i#J<6tv%y9tKTXg5l@%zg}zg#+1(yBO_@rB!_vm%WJwnaY}PftAMpL1aJ3ETwc?k{TF*$?jWBG!H%LU5LfFT=cPW}$=P={-7<;;;J7KDE1VI~u$S4niRaY3#ezB5ie4*S8l<*6uA=b%)G3gL%eYFM7P(ek&Wmvl8YlnwKv%v}BQ3ogp(5D(PBMr@J}mwI4fK#IV6mk}?wnUp>38rG{<Mz0^kX@mSld%i1pLbXqfdrwT&yo+(Z<cWx-7--n{szORvWd^#>Sp52gbv81SYx|HVk&P(^vtAft27)^Vvw$W$><?G)4L+=_Y3SxpItt88dwS*ECH6v-xU6wBwB8xDYgOc5fOzPq_d*c{7o56C8?GdSs>vDz(6Ku(KGSXPtFbIYSU(pd6GW)dA(A>bjbm%ME1~`5ptiryyai1A+yZh-`Y`tv~-7dN7|F9|0*gApB!G2BSFDg&}-SI+*<4_Nx(JKU&W9dhWzOg>A`h~|Ye=(YaOO1$+7PdGb-4{v`%+7b=S+om9L)qdY$Aw1<_qv+Ai>tdACnehDm_zJ|#%~vrwhoA}yxKp`>y1s}Nx{b!=M#zIo~^@L#85Ua{LqGlCLfu^$$4Z+L=A8zaZ2-yYHwv|alrt3nUY{_(6<3+g}dNtJVF2wl{M6~L}Efm&Aat-M#YX?!t+b6Ul6y*CY6YN6xQ30YGjMZ^UMszeT^UXKjZiKm>B;L`5|V6#GiRq9JG02*v@y0kNfEHqezL2rY4}+`+x1M)Qn8TKWnb`EdKGYj^g#*-HEDdypzkSiDkboFD&T-+}ogMNs$~9XdF|!?%#illZ@h@St#PWV_ui@P~u+^B*KXG;YFhfi=dl8=>$kWdk-*C95-S8@OyS0vh(emvf<y-SQu(y9X2SK^_hf2o5?a3!t-+`eY@9paj{%f+!`BYbfU>7xBlp23Hr@eVL=o*%&R&&k1XdmY^5aHsD?XNcmL}KjM2<Cn9d=l2Qt`#q+_~Dz>G7RhsVMykxuli5Cju3SF1Eu%gT(5Yc1_Mvu)<PGiw9r1S3bp<d5&(>IZTL645{m_y3Q>NZuz>3NQy#r&7E5%qM-xv@U5d<Wxkc6lVg(RZ$QiE0j}!wH9BzJjUIpAav>@s~TBO-AdOZLiv){9>uo|nBNfYnyWg5BNjA>9MHaIRUqOXR$ShLMwqaKb!5!FprvEo4xJ%&j!#!{&SMuP$)RW`FbsuC8bY_m>pt}}bF}J)5=xQ?gh>_xK#NZF9=W1qr;k_uHC~=b4pW}>njN|seHTY=)Zw(21c8V$*F5gx764*7cXvwI<2<UPpu8NtR||uyxIm|w6+11vEicE8_MKBgr9|2>1c(-MUl|M7eHRu6?#gV!>P~dqtV9j#`rM~Z&a_r>tV^m^y*lq9pWFHP{!XUkp`b^DoE=)}7_a<nKc_$GN)$xp8}*ma|Kpq2zPvj<I9r~=drDJQj%y2uAL8a!{xkW>Q_2^9)p6zcaw@a6qa5_@oqs$6nXcCb6JXTl(`@IVeOma>wlB9Zyr5RkKT;*vha2H_OID$w=%lx+U2Kr-!-h$xjy0qCLhJDLqeNYOZm&9#f*6-!WhugRZ#R=nkS&&0OIfF{8tA+v*`amBy)yTAmym-~J8s2jlBfAvsosA%snQ;NRkL)up!}nks7!ANU~_=s&}ReS{5~~dINTTueJvRh5u4)VqZTYgF0&NjB+HP^S^La&vCLOM&|Hv6Bw}jWK2-XqRYM^{T7h|Qxc%9yf*Pu3@HDl8$TZZh-Fk`8VRj`TmT_88Z;D@>(B+81e!Mx;rF3@3(noL4<Ii~cL(+!Okr%cpEG`a7p$w|h8n@k$nZ@BDwrg3&AFH3bakS|nH<rGmn@kJ@Vu*^C%LXk9WCbCT6qQCm<T)7`BILA=Lz2)L0ZJJrb=Fmw=TV58hQ39M!Rwn^@=?e+2})!-{y0i1G$Vq=ik-3LQH+YwbQ{DqSm~4npmjthY+TAJ?V2F~FT3Otp|Lv-vC$)VoNgz_DMe@`+pcw#(V|0{oEenpX|_mnW61W*CJf`7yi4{EX~v7a|60xuvQN_r>d{dn5aoqtvZ%yVRw|g4fo-Y&`?~MPduC`MmE?Jji`Vq`G0UKTUA?eufN`8BL`eCiM0F^`DJ+EdsA-eCK>o-Q9Jfv?3MG|?w6=z*Om%A-GI&O1%28sQeAkGcWp%TcrgiW4<TbgpQ0XZ=_e2-%DtQ_${$E<}4g8(HczI6n>rF=5#a^FTp=e3f-S-4mAo=|#-N}>AgZx9!IXTl}5>%2dkci~OqPUo%^O4-!t%u5vGB*28S_8Rj_nccwk`Y3`?&q)9R9~a-e!CsWXRZ<&hXhGVn`3bIEpyv7Xpo$#>BQBo5JWm_7B-r%ilnmld*>6@C^?-mp?YzS?4oH}+wb2qWtwgf-LNqQ;oy$cxce@Joy;G=^*@W`T(BfDEqh)qht2H_kZ4*;2!or=6CfxkpsHy@k_kZ&)00%WWl{r~fMOM+G3{g>&Ppi7`O)=-05MTi&k;3DX#*~)wW<^>nT~&W^fnKLAe=)13KdPdIq~^;B?2WUEXHbd>(YAXX8PFD;cb-Moo-+!g=lDuJ0WqGYMCTCO<DVqbK=RJ$k6cif@P~Sv=365B6T8vS$0I&6^T`PoU&4sT1=728VUy_(2nS<uIV?s^=|lxoDZ^MJiBv#!@S!vjGKOpu(%i@)yvTgOOccJ41ot(!~Nc|u`UYMAZ}OD2$C_3KoA4JYa%q>UW7Kk`NiO^!wl~i9AcUEhMDU6JWoqtZ77mq-7=<Ux&rUBQhV#w>)W=l^SSk_tJneeY)=2)=KJ52SEN!wLRA>z7CLg^>$X|0ncpV-f7g88)&_$`SBN@7RY_MfE)0}m=HWL9^O*~-+pfNCiC*>gxo^UXNTU!KY2u10)fHyne5Box-P@+qP-rz!3^4H?<}~Wug{GP^lBE<ZxRv7|_hI=?*Vn=1P3YHmUg9()>#$ToavJ96*Lyo=j#=xmPqwB~m3YEcT~AUA&c1T`x7ELDbX!4DP|@A&=O{hAdF#Irf`#HLgg{6rq6(;pf((d|Cr3SYdqfV&{IJ7C;E?HcZ(lp{J-l7@)$gtAn8FG{wnGv{pid$GBpynq_`&Z=_a3eh>)ssdc~lCqQj(;Mt#fe8yMq<f+srU4;_DidWBmVszdmtz5=ll1n09B*LHef`1jzT0{lnm7fz}^cpWJ?K_!MMP#nYXj=I(?P94A~CJn!k%irsN$bC!0f?sW}O8cY8xnR~h8I`fmyqk+qHy^>cE?|--5!3a2j0mNl7LHwA1KDgSd7==L%O#}wD^4&g{#<;{%AbocHb#JT8>?PA+X%Ccc83rLgf1vcOVMa*WC@h6mq0&Xb0TNgO*p>a1Tp^^;-Q6}n#M=K~7Z=CGK^{qi9C@0Vl@-l;)X-G>;fJJ1$9y_-`k*V9SueJaP1w65DdbDV&_wM@%r%a*OqipWd8q+hD8ClRH<RHpntG)Z8i+6N-s#io%E^LO562q&*}Sy7agU_0xL@;fpxqiN%U_?z(-TzrhbxURk-~6EcE>qzHbL=1!U_c1V_2u8f+svLw>vYA)>L0csO2akOZ-z5aW|NT6X^?{nT{)CE@zzw-z*=?#uZ!jhDi8UX<19JTg%nWuglStm026>#>WmKfb?2J`TPG5ZPUur-DaoBbM#yEQFMYnaiTI6URB0d{u9L73%{64V{NLrJ=i(Gqrzru#<O3T7(|En@A{&_K|xREk16Hr8E`-DJr@F`SmcGD4h<+iY9h*b*ic{sSC$=k`h05k)+yWTmmlQCy?okO>b!tNe=f`9e=?rZ+=w3@*?%3poVb5qEZ3;KqjRPwKm?={0#WMj;SZH3v1f2S{AYfgE7k39R99XcYZ8Vo>g_ay7R{u7;TX5_{?rGe2a_hmTJ9Z=KVRLJNe`)k1(c^sqw{$9!Wx3(zZ;=#i~1(WZ-?L#Bt1!iaw0bTVGEQh+>GYlE$jAv9=#Q3Oq5F0^=u-Q6ojk=8ZhA)g$Bk#rpV;%CQUDp1V?GRfJV$oR9b?hWkD8$+^#oYpFO&Ion~R_l;xFJESSjU4w;(N)`%5V0}z!YhaO)YWxSx@=OHRjHisZGDHen~lOQ=c2}?^<Rr$l+96m~QB`q33@?QCmal8B5GbHyR)P*?!zV4%Hh*|{5gsBk#f~q8ic!BzF=bw&#_;WX&O9(8)6NH^&{d>e-5+Dyl-8ppQ^$qnh1caH20zpWJ`hVh93d(yqkCYo%166Ehh?>FG$rcuwpL~Q+h2;tB;xSE$=*r7Ls1MyI(z69%f*-`HqPdPZh$*wXfbFhi-C?i1TY1L0s!b%?ABb46SErd!j8ysjK7PJ^`64+B^qspz{<yClxIHx%0Y9`Hc3U~b2qb)#SQBtCZ58UopeT!1_2yh_5aYo3pDx#6%s=d3{@3XY5I_A7F$4eTn+EvnM%MzyohRwrca2hYi=(es>R^aYcII~ml2jxLU;nfGzl}5({3ZArA0IPwkUsh=Th#S9aK4C|1%{IENHY=ykjR1G4^TXM#d2+f(*9m7qsQYGzQ4?WdIENT`8s;tWJ=9U2eD4e!9e_f=~c|PnDSNrGGp*<>duHRAcP_VxU!3S7lCaZX3L+an+&AgIsg*4^ZYx%Zi@;aQtU(w0tfV5|9OnXAWmF4{!2nW#Iu$u^g{=g_<L)MKJS|x)FhE|7?Zfi=gT`?b-beb#GF$TF;Fq}!8|)+R|Uf}b|~S{^)1?bJ79a(=vuLDvaH#)U=bG~8cOBfDjJ>%E*Os8LI!B8lqyACyN;E!_Qq;0MbnOeMDbzyEEilmC%K?x$RxKcTO%gJy<{I=r*cQVFXKA01O0h`OR)gM0kLFT=!N6Pyo^X5^5wuj%58K#?~SRX@46R}kckD^9H=HQ33#hr{DT4jztUkaV@(k8`l(y%g<q`g4#s=fd148ZL>yuF-)-b%1(65~c>Y{gqkjKa<L{pS52b=WH&)*hk}BUh83)R@mk$@bG@YE<uaSpNG)rBZvk%GJXbxIXf7n2$l=*oA55v362|xK3_|_q?Ss5V(5WnyV5Jne|{Ffq;u|wZOEfD7~C(k{7STvBo7V>*jkjY(#a5*+Ga<{F3K8>yMzZf|sYMBx!sFpxiEhX4^NRs2`QkoY&Iq&0qg#2R%rM0J{DdWy!atU@4f$Ij0RxLDTV7o*_N7kQSsR;~+jSm=4&N2spBl2;)CXtOe2$VfnpMBc#cO)2J>G7JiwcQhr`t%p>ej#7DP0u@*-|@~W5;y-Rrq5p&w2D8$ICIkX>9mF4_sEANB8B@$M&2ZU@1=8JoQMPh1LPrP1RZnY=ii<@clteaGCT+$t0UIDJ^0qtk8=L`MW3g}UBtVmr>9I>(^ge}{L}TCOO|Ew89ZxAkTl8D=;eiBSg>1llZ-H%pp?8|*~CA`HSgj0aw1C$kIhsKH@_Vj+gVxv9{(~dd9<~dg2%yaF+E)(#-;%2*wn0t%5flj;ho<P#v_Z<u9+x@5nQxVds=nplfgCD;+{{aPN1SBGch1aiDGD@;l#bo^I4WhXKwVigZ;11h`f07)?ChZ<B{fiume3v_oTp|fP9cFS)As`da?+Vhto81dx<W9amT;l9}WJe_VN7vyMK}|$B#eFynS{%eq1L0d;1^?0FrqxG(VrN0)ZWTelQO#-|kpD!;D|cj~yobKv#zAC_x{OX>~qvKb18cH|=#Wyp8J<XErl7sV;xqTbWSM!PswjaeW)?<8}^`@?VSJ9p=sB=K|K`$r>HOAB^9T_Wzsm#_d`0;KzS#)98WS!m;>Q%K1a%;+Xx$vX8ybU^zq3O!d6AsaqjKO7cYf%&Om?pgusmd+TGaI6G=$L)j+XD6r+}hnr2iYhW==q)}mHL6Is}C>5#s_|ISBo1V;To5r#FclbNl_vAqwv%-iLn5ZAocd-+hXPEw9)ZDs8UUFqfRyHd&cQ>%0YcmHEFab?bn1-Zqo5-?XnqjRSKVJHVE{457O4~Zyv3Uq5b+_2HwnYJnl<zZ>@=O-Dya~15F(*%Q{eHLRe<l9D`sP?|X!2%$dqwo}I6b-qaNk8+=Hk)a*C)=EV!3zq+-kf<h3o0!wkw|itkN3XI>OP!u4;cz0@EsvJ5=*S7rT#q-qb|WPyNlRYfz>#?YToSnl^ZjBZ%c&Th1cfukltBS3gG(KMR-fi`s;O3Vw>~=Au6qeynfo++@}|A<)B!^_sD>+P@S0Ri4y*^6B*}X6Sf^57njO_#YJgPERTQ9GeSQ)|%f!^%m!z=Z&hv`Hw|?ckjrK>*KV29X>nylk4B-U?ZX?iW~J#1W9M{2k^Tb!e-}((Dow3>EygsCTcfUR@fmc0GvDbY~`B$2OsY8BP$sIW#ox1j0oN;*o%J`wc&YjVdnW3wcGalVFkLsDcod3PPbQLa-a_qKeKAbXXAf7MYXx-^Z6Dt{`>`;cz2=vj68`Z%p-5bqxaTvnZLD)__pT5=NHst{}byOfbDF)r#6jptRbm+aU^^X&)dY<Yb#o5V(vDDI1}`NA0z42$Ig7@3+XG1W(R=b!CO`~lsUFSuAqL$|9|J)?^M5EoIZ_n<^F5?_h%p6eUB!Qb?m6cv-H2D3vu>d03PWF1Q{%eVl&@y91#No1LhUrbuW$L-(SDnTR-!Q@4Cs2TyR5+$Foo--ty<qqOFGe;xz<0ZYBq_PNX@xLBp2$gbk$~3tAz(7>fa~@-2Vgzn7w`{C!8N`T5Q}=dN3~(f}943HA@_tU&|F$aWx$q`@Q#z>-OQ@cGpp2Pp_`OE~`EA_*{?XYcQu(6|1q1pYVv{2No8dDmGU1drhTks$l47Q{YR*}pb>r>oC9E`8r=JBZKtwMUI+FVMHL92WdS!3oa1Rn;+0gN$B7u|1`LM1velfqA~T1iglle&LuikQ+Cvkm)k>@<+#{WZV=#&GPJLHk(~gDne(B+nd?N{JJ<(wSf`+U;j^%=vk_P;`Md_?Ux+w>XJmenGK|i6a#zKJK^!Y@AU5!<NND7Sq_Fm1!ZKPoU$yEdHhSq@%z7h&(8tR(bsG^Ki0y6FI4+j4Bqw-A5bV{UBj&8<^aHYCb$`J|NUINhcul)OaDK-XOFkQfn>mzK$5_g;T?H-mgfe9y0iMVj}c}Z{;g>Kx#RaNTl3d0&>4yTer6~gHG(l=_Ju)aG8ZlPpIY5%w5itqcdohPMuiq4L}H?-#YNQ$!td{fmoE4Ix#xslqvYz<Ei`$gLqZvp*$Og9icaI#Np1!b9xkNs&Bsi;Rc?5ob}A=>d;MLK&WpGN&!BNsGix6?PvF5FeNS8&YY;X;B1QGTk<0E3gYNkTN>aY%?pN*y$oT*)5&<I)8OMN7@jO_o4&DbH^~Jnj7&Mbb)-~A1?H6JT5B-qWZbA4iEJ7`5;zjz)-t?Nl%SCC!o!)3j8EC@93&or`%MP{nm5;7}uNTPEunE*QpPX0x*h<x~QE_YUe*e!F&%=l;Is3NYK4blHGQNIJIjr`k3}U3(EjW|1+4!tLvGvjFKX}}Y_~U+wI7kr5?kpc*lpvH7IUFLKTt^s#aVdEeIY?rf*gO&01=>awN=}1;DWr!W{5OK`0b)+pPCk}3rGLo-LDM1uNG}UlfL~>i284BMKs@q;KCrGqEmFqtq*Yj;ghWxD_0x5XefPcm{=d_S$zE9vBS~2%Geu@*eq|5zIM)J+1QI|m!<*`>-GzWI4q0->2h);!vk`*lM;xr*#yap-VxZLp(y_WpZOsfv<5It()*2MmY$@`1PoJH6@~x#fDboU2WSZms&5M3Bd&kpuwn=C#HuHoa7AT^C#1&uRLryuFi3HOxG0kNL6G32l_-}s)&E>rx^{|+b;}!BEjFia}%A?upYU(DQ3@kStdnjr1t>VwEQ>%D;KAQOBoPM`nb}8!#&OHwnv;s)rh^G{BH_uu^=5bxPsu8tf#fzr3<MAGG1G0R1xSpz?Jz-{lszrxn9uO#=1C0K@^Zh>zk5(wXPQ^!DE~edlN&WQ>K~I#TA}X*@Pvc^WAS?*zzcApCM!6uL#TaqHCJf)}<L~%<XxtHJQhvng@`A^HpIq&DbN;DJzeeLVi0kV58b4Rbv~c6QxZQpaRDAA7$qy0y3C~72bKUPos(`57$?B60UvHf2zTOhY+qCw1n?&;TxVk>+%6{IOb3J@}>$g0himDzRow#&w`8``v=juN^Y1p65#>kx@O9E(rT+l7sV1mGsFY-mfxSjT<)=W*6wFG-!VzH)V{62IEU`sR>_#KgRbr~&U9&S0N;93Xcj9+Di?(-QUOp0+4F)}ZMJ>JbQO*;96`9Mj6hyn&j8j-J(RSHy7Z$mDl$p`)g^UfEZF5eAPsR+53Uu9A73oz)9^n86qfN$g$9d+~~WRdblG1v0PAfdyLp^M%=x%&K7y|s$N<>P783ef$7X1tb>2G;#lu=Hz}{L6{A;oxs7xcZ3ltaefGR;4-N-wW6EKKR1BhV($!A2b%#?Do0G7ydEDq0RK?_TL1*g7PKMB19T{S0?WZD&?x8Ad$bUv-7*tfN>*Zh8|+Lr=A_0+DOuJb;Luljo<jwS5|$IW|zX=Kz+N78wD=t<;6Xj*n?&HcZ3WDbc>l&uAZ9ud(-UtOV1j$&Qb}EL!e!zw&DmUilqmS=DqjVQIXN>Bdy00jHqS1akjydmXrE^lL1st{w>Gt`uqQ%uk*jx(`w%n!33C;<9>gDU13=MDI&kOaO_~V2@4>n!wSzH@9_^T177J1{(8?$hodMKoO1V=npU9srSgOpMLeJtF@q!!K(c#$-qF|9tUikcI{5v5X8U~Amht(YUI$ER`+kS(Bd8Usu=j=j_nP#R5D35I!Pmw)jA)K7-0wQ;6y(1nxLuWdm-=o8d4lEKuDajC0i6`Wd<=!LE$OtaeM8kVUJVCtv>OI+lcpTCh8zOVAD(=A{c)Y_4wx*5uc@xQWBC6cNiRtj5=^0O=Xp*#w2Z(&iMQ_-68mv|7<>+9FEHU-!(R4j5g`xDgbc#OHl`Vqp*~riu<{5<c{;m@;vmE;VND591rQvm?RASk2egc6UK_0m2a_Xpk;CWl$ajI&dlL@tgW9IAqL>6(77AVZD2BNJS8xu^oD8z~X|C>5N!*1|vV}Z~&zm>!J#)M1uSedO%V?|-krNMJKE7_hWxw_9?@W*N^=R$R-+`!TqsB5YXhQ1TKvk-dQ0|hlDypm&7@fv1j|CC$^I9k-wanEmMog-E!67HU-JMb+g;8y#E3D5<--A!5d1O5vm$8DY6hrTHo_P1;SljFuEIpN3KUVl<MHNT#)+09G)@DT+jfyc7mY&v;ViP+U@u2j*YmLu5<B=9~<}Vp`M*zJ70VIM>r}(w~gq%mH=AP@H%-aKLFYy1^Kg&EM{9!*56Y&nv_wo45)_L)%QUxIyDdX+IQf*Lso;^#7MsH%07${}5IuZAu;>9$nTGk?V<BB53cR$4FrTnV_Jaywd5OIEeZ<rb^#4=^`>kH;L@HfTRym#DN=YgCGt9)|y+il|E{O|;G(&D!)QN6J^H-wexal2aN4X_A$xCE7}5<z1AIlk(1(wOs=6NLppQHX$TV!yJFgU7o6LdWSaAs|5j5boic?{F?0i<e{v$KUC|?fmkB{%mYu3l|X9daz#QV6dF}zn_o4+$a17EG9njAAPIDy$bLMjDCN0sLkks*gau%NFV3p`IqPC9{xRlFL(jRnXQZX_uLB4?;nd|dHm$nvTj+jO5LOLVIzQKQI0*2jP;)>5f|~ZTzaQmb^4~g+ul2Gtue@?-6+o8StlMmpytyl5<o-*NnrJ#yK04n)zW?(2_7N(zTt7MqWj-jG-|ON+po}$j-M+Z5)*BAZ_(q)=Oz19k>ZLd^VPWV*HK)wBuikDI%ji#DbS<7K4sr-@ufY;FYKQX&ay=MnQ;hROFD(N>M^t!trKozCMIank<A!>GfawQ<`&YYPYje)d~#y3UAIa`D$U%n-{*U|b(Es2TP<RRVN!xzZvKDQe*L&RalFhjz{$-`igEF{10Rn4dB;9;IP2?Az`qMPaZnoN7VP|y1RGua*$E&Upoq_eJLpKUK7J?&xka_KP0Y%_F7WOndch=JrytgEJD&3|ufh-fKII=ixh(?6y6j(i@ABg0Y+rW<rG9@q0xMQ$A_s6oxR>_l#-cpj|5`Dj$`<WS$|;bd2t%mPi`un!w@Qg4hw`Hpt1RSFAG6}S`0BzcOc4DRlIb~jLnfZjdiuA-3+G29JRi|=H}lBy;C;W#ufNv5{ds``;{b$Qm--N7{rFwxov4Bex^ZZtI=wao4IO0|C|I%u64+euo;GCWsn_CW;zlihX|{MA*jG53nd9%pr~|aHgSfgwTys7U*dh1EOXg9eNJF(wfq;S!r-Is0a#^9$ZPY9$4*_IEKtz*-6|05SUjEDU{&+p%(&-O3teQ!ljE+#KrM8avgi%LtF^L?3kx?41`id<WWW{0O&@HlwB(Vlc+MZ!?0-p}rbzDvQy{~ZX6)?2xK3A#Hf>gzsjI52NTP2&N#T6@zJ6oAcM&!+y5mhryF>Hw_CZ{0+;U|w^=BGHhh?5Gs)|Xkkxv0CzoIkx9B19eql?XpT(0pAnaQ%*a0!<W3p@Yz2ZZRh%l2}q=9?8=nnL};-{jojK{T9r(l=@u%PUkmPEsMK(gOAL|=ALNDNfT&xCH~Ds%poCbk17qZ=a9u{%Hn#T5X5?W%Wck~$olK-p!Hm9B8Sb!B;)VW-8=luZf7`lW5LB+m-_mjpCJzq<o?h3cYJR3uE_#Oh9#JmC4k9L(nU#BQNsWnlfU+G)bEBR0&SDk$Wveqm8_5{N)s%xgsB0vDiIP31tQEq4L@4D5pi1ZZwG^M9Lzy5MSEa2f~ec9#!4`X7$i_t6jD2HLQSr73emAKg-D22h$0xsVg?9fDgwldGL-)J966y?RDwxn1mk<G#L<t1eOT(=e{kN2bLZafekfIl@M=}}wC79A_2aGYOjc5Kk10}hg~Vb}ZWd(Tp|~vG&P!ks1Yh?7zytT~Za6rZYmmc%95_&cENLPw^(K3?N8o@*;d;-tfe~jIA}&N1prqVM+-324d|wRgVRbDm;)))uqC?Iu_^^7ut68FXLzF@eLOp}}g#@&RanD|2nn?r}ZpsEms=P|l9lP1%a)to}D8yBZ1pP9oiX#+N9Q^%w?&QS;Nn%MSHgMs4_BTA)3KrT<Ny<&R>%of`Z?cQ4)yQ2y_BcHl7qqT9Ds|-`KRz~bHZ%*Zmgdr&7aydoP$KdWE|94~&CExiKORhJdGN?4?2nDF2w%`Y0e8m4X29#Z0rVDcelOl@z_B(A<+S@3ljnOk8RhQ<&~^9Y`}2|VYG)UOdqfkNcOdxV((g;($K&hk;^N<11-KaTM!YikynOyE5nlqdBoaRfbIy-C8stBYeUCTLz~}1t29VBvv3m8-$H$zOAoxFkNayRWc^ZDTpB3xD!W}b8@kkHH?!Q=^48OlwD|95dUff#uw6~9E^X_Plo<HxgkFVCpNPwAWNlFJW%Z~oyZ!Xv^U_f(wi*sLpnzO}&`rhO50+ycc<~=`~2Y(Ou;@_U_z!H8F^L)_kk?4(b3gg#fT@jy4qt(!aPcaVNN@w-rAeQwidYlR2p0QC2jng#Rf+R9Kv)*ujJo*n|O_X8b^SnDtr4MLz1I6AJ$1w)#GBEg3@>J8#52>5Ok<7hW4TXZ(_V<AV6^CH#K*v{fH15-P^L=sV!6YG2K+^`$rxsjn7=n>y%}ncd6V2Fg_t)<|ZPC<UQ@VX@(}|V=T&V<t14I{+Chn*s7KdhgQ6SagJ)PMW!K=I8_EFrkmVARqV%fQ(%BlkC2Ppa0vifzLaF=rFhCR;rnD3hFsypxRGql&c1IDO8>4=EIQ}D)f+Nf)*=~abA=UKY^j(xv10zzH0s?IaMSZHa5oN30t9~-dQ?(PRmck12h;mxxIliYV-s>S+nk1S9*T;b%C4)(g8H&-q)(%w00nn<)nM0g*bPn!H(0_c&f%ipLK)Q6`bno}kSw8Y<JEGYQ%6LykET*N`UC%|MZ(F`Pn2rk{n2Fr{n@~|)5-CS_MLw38s5?g`Wd|#$J8>SqPBg^#`1F`StwpkRYmrYa{;zCU+nVofXjORC1MTPHnl1<Apfv}!_E3D?>W5ya~A&^0HTFb55O1rdY%ggzU>h@XR5+3z=gt=UL(J5uTR=!_4I_TxWCEfMcPns-M#3E=<FPwL`BrON7N1f&xG$Y4dPPi-nJx=pAMo4n*(k*wlj|}oGw9rM*&G*9hja;P&5XBS+o&GTF+>U!Bj~z;pA#jP$+H!tTGFSu09P{U^X?iP<4l-C0O$!4};le&TokH;asonVh0e*Wg_qXTSq4E_*A3e5?&;`<n2#BJBo4U$97iu%ju4pkkcj_^UvwYF%F*mgkP>bt4Z|CdFh8Okj%(lG*>4G8cmeQm}5(=_XzE4;LFeH;H3u1*6o;Gr=Uf(Sjmd-`xTY4K6=cYZ-$ih}u0HY^}89t9cuKM(S+A6E8#mg!SBFcD}{3T2uSif0Wj{g@co<(>j>MlCSxHzbwr4<#679y&}%0BFplSP61&sx{lMZS4!pLOL5o8{f(r#$)5oz@CWqcB2>#U*X8S!PMx_s3p&@Sb)#+g``Gq6%<k^y|h~cL&{{H!*p%V4y0***$pn?-w7|^rGiFlgrxyKUb`&t+>rl@GXK!S@;q+Vu-Mn-^9ax77ecU==#q-wnus_Ao$R*fJ7oC2js&C1`7oC_3HVYu(JvEFKV?fAROuK?Kgq*9gFxpJ-m2@Rl(QC94n*>&j9H0jc->AS?b}0UL`k<Y8;wH?(wRRl%2D5{BB7)JnM*kpTBq|DJ)bwW-7E6Tge<n6NnTnKuBR~()pc-'
  b'7&vibfy2*c223PLu}|k^*n*wk6U9T_<=`85mWVL(Uf#28M>f@lbK(FnKUc{UC3Ar=VnHDmamkOcLN+__al?Alda^y8_HLiIxkQ4HJUfYyM_nC{A7S9vejL0KRDyt|WV6M#%8p5#-F8fsq@^-amF1E)Sc%#P>f4l93M@9)@jnnccAIUY2MH`u@;(Pp53lk0{`lAFcm=oex#K+W;6_lyI&xWg(!sBPem#8Z?eW4h;?O=89611&AjtcZ-TYqHn;yEZb<YPMMdenC?ftmDgYg?~I&SYTC$3@7Ao%(Vo=~$|(Rp4!pAl&o##1}qfT`)iYs3D%-T04#GLApA^Q)v3e^)SMVNGi9bz>=leabZi1dbGb{PWdjauHYFI;OhIQnlP85$}(#``p>e#CGC8PUCCQA;)LJ0a4b}Y1&T(V{?K{?ZEv@aZ=-fk|!a=F*Gk`r{`IT+4Vi<8@@wH@@wk3K7?2kv2k_P_WXPG$?)T276`Ae7Uh$6r+?wVa*N?|;(afA&6d>LGt(kE9-TkN>)$AI4`itW#x*y%@8a=_`L;_0K!VOk!gz-uaaT?#|If4l^%P&(VmQl^`anC9gi2Y*<G=k}axdkbl+Vr|6Svx)zID++^Jb9$vsraOUgJ)6J{x~Jxvw40`vskCRbswv-m338rFT$NG?<u)xSbu)wd`0yYL-GMHG$G&G!jzL2ePVWA&RC6JoDL#Iwa)y%uE9oKfb@kx#I^Lwzs}AZ77b2Boc1bNPP)lW1gz*{il{<et&)B%GLHCUw+Z-caO~cMVnw);?Tl<#j`*KDhZMa5R~KrmUX(W!AGlf_V#Ef3$u3G5aK9JuoMcy3m^%)08BTrrW!kIA}rplHpP|V+Ez{8YYiGo&XTfp$-%>`c;Y#Cm>VEchBM?S?1QyAQ44b-z?VqI^Cljxt~k-PR@0sL&f=Q15xiI&GE^p$O>Ogr*}W7#h=_K=J-RnJG<0Bf1bl`!Xy(BjLSbQCno$w<P|W&Fx1d0wv&;M+75VY4`L`DcUEkFY9)}8P96e&WGS?ZRGwTlfrjCSk{>+Lail~AkVn#~<i!jG3=Rxc$nm;Gi!{@2CHTZGkrGA)zmN+pP5k?MK!zktY!m$N{iYkb!5MnBQeMjd#(9p!TlKk0$l+rSBgfLmi9gy_~iTDw$muw#qM#-qOE%xV5uIDY9o6N+!aLHh;a>AJH#eA55Gv$}fWN7IQpw5jUbJubiO7icsiilHn1ws^BK!gfFpb+m0>_#0PUl)X`KDl}44dKqYmMrR6)i%ho^)VvlI5rPgI9|EwVQGR4@9_G~hkn!Nj+4muTj!2+oez}kL}oV9y19V8uw7}di~9@hb>yr+Ww#@@5NDSO7-B9mAD5dAeMn(d3Fa7uWGRxAg;V^=vg{R=34~Cbk8Zg%G#A`U{1#%2MpjO83IyaLwUR|5!h;ctR+}$>et39JWxP7?L56v{O&Y3F(#nS1%RRp96k)>(tQIV3t~|!_zpk~v%)9*S>wATGBx0b%5m<~ASc0lC{e07QnpI#VGn7E|hX7)U7@Dt(U4~@d@Ht!N)slfH^I?o~l_l3Qjqb^d7vk&1*M!XZI-U6Ky70r#z8}n2%mVO(kTwM5D-aW=MVNxXn4tkc1qCAdLZjx8D;)(=xrXhAPt*M2t^Rd4wf?Jz1~Y<g*eU`zpDD%0R>V=M!AXbZqB-?UMZ%2K-2)js&D!njT4Jd4<8XikAAcgCIXu@M^<oHu40CZCa-93-{9%ZJAd!~T9mwOj^Yxyt^(0*l5mK+)BB5c*O2R1~+<OAe43_YE>qfpi9{x!)&$pZ4tGPgpzn2l>b;v=%XcC%*pn{S`7IYK|E2WNXWD=nq0-wr6OH1I{^8;A5i(>Tw-XFRTp9>-yHTUx#$IZB~`X`Qy?6UT`WlvAzr?1`bx+*)+h_NaB*UzmOs-L2wN2I&YRWjef4thLUca95>w3wF31v~Tz<yvZT_|Fo;=L+x6CSac_$$2QzC7Kdv1-N4nS`%k$B3`451XJ6;c{r<a`JUG0A090uc&W}g&Gesfd?IT;<A{kImYvV85T=NK6LX4sxK;}m>*KGn0-(3oxZbq(2dwn=K6b{iNaeHf_lhHnbk#qPi({#U?~Fx8V}o*u=J%s>=Ew|)o01xQ!kype%Bvtef&`e+u?P^s+Z;Z8d-u-6J=i(cN{}-J3yd@3nix&6st&mKG%nbpQ|r#NM)T{XmS?-|xm*+SAX*@~GsA|_Xdyz`KK-8cTCELZ;KhiR<~8polR`Ir6|il+UfuQASj9CveWnOR6S5asE<;m<k$giE>~oo`Ac&E^o1zOGB#=Z~3D)E&g2WNRg8U{=_U!lt7S8XzzA1!cDIY#8p|V(5weJhwJ^HIBC&v(0dA-+HkwgZtZ7(Q0!e+5x)d`4UBwg_BU}YMTtSqqgcp0<{dBj0npR;+`a2?YU&U29d9Gv+QFMG{fYZeylJVeIm*=6iH?%KJ&sp`X1Qatf}ZTt+qru>+}R7v{uhnZ^OZ}#thHGa;$A*=I8!|+5HA*U&=OLnJfAs7|mFGzw32T7`GMkDq6a6XwVEG4>mAVP8x3`{IV&2A+R-auA7YD(05RsAC?j9%%|N|-9I_q=f!D%Li-qn4?w$i}9KD!Db3QJ*!|_h5z7q2{s?BzTEPM^5D#>6~3pczeOuaT1o-u31NdcHxV*;cKK~v?ZU(?{5?@DZg~-oO@%;!w~R+<qUIF6zQosx)~V^Wnv<RFxwAZ-g+#|up8rAUYVr#V|c*ufrn=Ny_9;Up~>Ga@6#8!thA55m?P4;&Pc|<wL*I56;mjbR)G$+eBz43!6k)>Hy9&>aQAqsEL?qCZcTZaoIG}^AzP}|Q1aX|Fo^f-m-UBy$iy0&-)YoAc)_mIq%zo$S9Z#^Rfq(QMWTv|h_6`?WWHP$$5djox71=&zM#-p`-uV7$yMG=wv2nxW~%K5Ahd5wgbYKImeTg^cajZ`W!=!1Y7IE38p(2(cMoe&V5*w02{DT+D?4VpXzec<%-okKJ4y-|!yApEI%MeURo=5!vIfvtO^R)884fktS&Vva7RXTIOE}nZ3&sViX<ILk2+)9(y3-SjcxFq+h%1eGjl<nIo*Cnw92Ol!j2NmKlA4N+`(>eVu*T94e20BMCpzA{zCz8{*RRjJ_z7Q+C3>!O+~IjGg7+Q0cv4%c;p3PX<4^MO$h&Cqp6SH%Ye$iuZ}JS0i8KnBjycz*H=#gPE}QDLbLm%6=cpaZzc`qUPkQnV_liP#q4QxO%F!dk%b-IO0TP)MPl-OPIG<4*X!XL+BQIn)<JBs`mQ|TTjr(>wO^EU$_rW}h7=8iFSnHzNai5>BQ&WTEy<#w<CQEhXu>hE1tL54)5($!<q7O)WFn)(!`^9`%zpHE>MjtbK19M`{vy)Ly9~$7boFa4!A(CD6L$hfe<LR!tzIkxd6iJh$4(N1-FK~(qkvvbcueZSkCe)MdpJ*8`U(1`7Ed>GPj1=jLVThzyDLH!4i!8MlUUhuL!%B0`hAt{~uODek7fW9C!m6$1zBQgTQSO!`d@%9dE{iDFq)lTkMNi#Bj`4Zqx>cF@1xG$MGZgzs6YF=rS9xyxdE|&9<2rRWOZ-#uHlHr|(HC7d7@a-lWdQlN=zhK4k@q_R?o$Z>@AJJ74oW&7N1OF#u{UDC*5;jL-?)6jSM}su=g9Hlti5yJis0}j_2{o0nxl#)?lra6a>YD<V)y%Qn~MY<erId(-))m4Cs+h<{V!cSA!EmP>Ib~1EW$8x7;j`nLSn2y%+bG;&_&bGS9zK>PlXh0)d?1K7Y<$yRHF`1Mv*P%#CNAC!OYB2X|EmY_pr|FHkFlyc&>8b$q-c0X7@ZK+L%&?tg0;9Qz$oHBr3rSxhb(<InEYZNcq0Lchc>iC4KHr7_!(XbDb`C-(00xNp%JyBef+ah|*Mcc6KJCy;JQraqFUK4oYpq6vg=@r#Xj3hb7EI&TE{i<c2RIi;q}xyn!Jq6yzvkIQ1c^I+KI2Yoe&GBDhq$5xW{VE-nR#rWIx@SS=O`WaQ$6o2&<qI-Ru3Sh#A|F>cwIx>ByDNUM}U0+J~*ZrYdeNb6$a;IBcFXQ$IOj_Mmx6*{{P&RVz78~FI&T{6)_Nd~Gub<Db(B}EY=j2GSXuZJhT6kxg$F2Apqeb}z-F?}KPsU~z>MC-+uSKnVx*M+vCefQ4$AGDXL$mVnBY23M)8dq_GMk6H_(qWDfDZZZCaaP|l>)`s&j@2IX0aYtQhksw)^?9uhtWYG0xm6P<xlLj{XVzNQS`iyuPg>=`=_O*cVl`AY#HBXs^&^{Wbc93GMe2H1j+@BF8mFwFygoisq)YRSma4-MUh`SXQ`^kHP59Ph6ymaPmUNjjJCOGa<c6O0c9m$-_xygj@2cwaJk@TJdtn<YDnuJ@vUE$1(;{uNq*fVJSq6O1krmPL?efnWoum|j-@Eg$+3{c1hMhFDSfH_j8qWVaJZnC+oE0Fs4^(&Umbf$_C0d85;gS&kmRaqvHpQEk{eFDEUh~1wabA!Sg-K7d=Xu08FV4q`?R|M1y^IvdtBPfrnLtri#$Mamfv)@W_*E4V6^M#RBmqG_;6s|esbSCGzH@;1TbE9iP@?62pTrunx<T<BeD$2mTyYq&6FQ}`HK^a3ax1wPn88%XoVYHS5P1SlZ8eJIQap@(3!PQlrXQZG$aURcxpDAemelHE#ss30!LV(KoDt}ZSx<Z*2^RtpkSgJ#x-4+}+cR1*qmrk>OS)83+1<NqMwI4WD!UrA(1a7FuLB7^tF?#=9*1k_{CK7g2^d1pvUo#*zXUs^Iadze5jkX}CG+AvZ*Bf~bFWj$WYda7mr>G)c$X_Te)ACu*@KNk;h2U#IdSVg{dZKG6=-M>gLdiZ0z{~R3oN@bK{amMh_)XMia%JGPs&Jq+_wT_Axx0!3L2_0P){<c{%_T~N{nB3XTz5c&hL)aM;V)8rfs^GvH~oGHoLuOfI(?2NMS*VAbX#OF=?Qt_x5I1o<^P+GZoFxG3=chhLa%J*BHT*40;WLRWtM3isx2(=QdZgJ?n_x7*X*CXSLF<wKvmEC0W7d2WVn|vSqAbh>LNYoc5{G@=LP%8pdt9@b2#SF=f|PXiXcY-QdEzL`^+;+{j}t?I^d5HFQmsMNPJIVGyoMfap|=W8`R0DjcTr7iRg2Q+8EN?_1Zdti~*#EGh~R-LgT5PSC{PcYPhx9!|0MyDOZz6Uml4K3Q`AKX(;~T}t~tXQWqaINBtTw0p<%29Z6;jv@T?&9+t~hAO4<!z4L7Pc+RJL`e#>#Q2@w>>#B&LFBI2FvS<EhmV?`&suG}bePho$O28wKWRN&mG&mNs#TDLsWvLa`re_ver0N|0E}W8sMV^o4o9{V%k?R%XCYm!sobnY*mu{frJJgdueswDYZpY>mc+xQz1q<hcyuBXnXz(6va|=&@E=AY5=a5z!s1TI^0}VvLxVs~uL1|coN-H=KQ=zPu@X(e7#w0j7^?1`W`=Gq>>|ExIq42s(h7&L#+-iEgxb6~|BI|<`ZCF#=ly$)4oAj#(<PhgS{*QO{{%X)M0#T1Ny>Jh-;61y&TwufsA$7e7Ufth=?cT9aSe!Nqu+xfoMxVPZ!alUk4eD?j^hZ6j=ujt#`du1r_v-nxky4@_xeE8=eiY_e;*iYn?so>j8()XfYy0=ZqrCgsU!(wb(TR&xpLJ?(|0owyT<Y5mTF_N?F18<A<Dejsf&c+DjuOI=euXU#=?w51c{T>(3odhCP-2in1)M{lFWrwHMZj02~x2emU&>ztW!?<q|&iP%F>*+jG~@@y#CeUemBEgN`7pf3_U6-oaA3U88?~&Ud&#M%&(->Ms{U0EqnP((;@GD88+13t~lwv_l?2)=F^7N7<ghqWq_JXK@E{o@&S_gQxP32c7rTpHM7^bUEAik*rH)XKq%-wvE64Zky+L`#NtNWu~JnLBO+>fLSqP_P%*|sNMUczLhboNo@jYgJJU_Gugmb9>&KMyxDBAH9$q28n8={ZY^aeoGvXdkn};FbfbPj&+Bm5cJIZY*T(IK>F%HuN`*fUm%-xlT60tfcW5n-V!lE>(1Y<`e+YFUxh`*WD)}Z)`oKChpR(?Jiu6yrXPZ_TCPbh7jzbRD_0TXs~o^)QN%(5A4;^mYB7_&WJh1G$k1rS&$3Rl{3*MWA^%Qc~2Co?9M*4!*J`_1510n;LiNxUlb$u7^VG2WUTy&!9L8w4>7VmfPVmb8asWc#*ustTm!<e8RX-e8G@{B5@U7U1PEOwAeLHpK#W%pX1CYcLa~)v<(Z<c?-Exe5iCnVYsKuEq^xMy8>tEeK>Z0Ybz8P*IUUQnWQjW-|}H&Q=+aV5KZg2~vBtHpMIE*e6zS!o@mB4c=6TD>G<aNkI=E!dqd<;u3Nnj`K&kEYr`CtIhGUa{F*3#lzbmPz<Ffo_R2wNj;%>(Mj3{2ssDU(_lqnQi4XOhn+tbL&xPHtc1&vD@zNLj50CNyMi#$bmZY-LA2UxnKen0b6wC3+*+Vw35v<cLm)t)m~iWMHwaC#X@<L|lW7N3D=JnC2GX%$UtVyLIj%Zfb>dre;8q7rfK+aJlyH^Wkfh1UG7=-n9JG;1+f2Q6qZTkUTA(A^8M+HFbgUwPC<~#%H1@-6oAE-c4j3r8Y!CvmL9s*Q$riFdJLLR(5;&Y=o?rfYz_(ouI6}n(fyDWg`==iG)O*H1KVv@ZH1+xmJV~KvkKEUTYb(f&e)pkr*ze`X-_y9&COSbL2yUf$l<li1_Y%_#Hwl9H&o)>T;kHQx8g0N&$fzFgKM?Xm`4{G4i(rH)C2?}VXs~1Ay303JetU~JoT!3^wQ%y70gERgrsRooSOP&HmLC|x#7?=VfQcp{I6YgS{0o4M&YOe4&2!%xzNPb)6P+(kAPF1ACtdeXsPhWe9TE!yuN#NUn3a>_-80i2msJ`Spdd>2AHi++We1*>(iM!Bd?1w<tO#QQ2TsJOimXLclWg{a0zv$9GV6xgi|w*gh0HEG|68?UU22nG4m)dSs~@PL4ibydq49g%-<ybVGVQTEZmm{`iQ9@K{5C!s!->{V_8e&S=C>!sY(lj8ggu-ZF@tp30F(!aVJ~Xo_3-nr1dzVlSryEUbU6tm=QC+_VTn;{FcQC8wtMG~9((Dv*~F@(9*n4xEN(-P89`(Vn455I#|3zo<&Ffk)`O=79JfCk#%sXU!;B=_Eqy`h<VxLGrbLQ`w})ckXId^TJN%)qe%Hom;v8XehO@6|WMolAJM}{b9w<P!ykm<mi)MU!)wnEVS%(0D#UctL4k?_41iB^3OZBlh7PlWyJI}^~8Fz5!)<hJA!?iBBte2>F$jibBjv-N!SIK&l(=-_;d$@H1elR7B%Eg=^K{9PzZ+Rcr+Ty-(9=X)|w@>zd2y!vb+s~?UI0ajE9tYmL%t}~vwolY9qzs4SZ%Oa&vsd%Dy{$lep0UQaaP--iYQTRG_B2Hm^JtH+>GQnUwT6B=`F@Z;1w!a<y>PSPh_wae)1Y`=7WLeMNFbetv1|~X)-9X{pQyR$`nbFO<)(ati48RjM>5DNLrtWfNfU&Es~bdn{N>)QYmm5`OrJdiZcGkLB(A>^9xQdsubJvjG<A3|t$Mg4CX=M%ZS_A&D=boGv8(8V&2uj8_kRIeL=#zy&(S0JG0uG@kH;~H;9;;mbe!KjSdq_zcQGI?FQFB^9>F9RxWTw9pA-gubgu`}jH<)g2|W@A%14X5x_V)xg_*8*vt51uxD_6sai6IA@`QvD9UxKO+T&m9wr?NDq5eNiKbN?DIE$Z4fzH%3VqkOnUB^=85+MGKLnc?S$T*rt`Dr**&L+JlXCfS+foadzKZvmk>g<1W`7>!AdRskJxbQdqmAQEyABPVAh1{#>O2Qb0QIF$QYDAM@L!`<1v|+Oj<*<7rR!1l!Z&_$3l#NkzhT$aa2?Q2#AWo!f_>UJf_X#7T+1bO-IIYBkm==Q_2PaFG>n+zKUvebV<!~^0-Cv%>@O8sWUda05Tp1|>>bfS;0PBk3*z1U=dk%~GH$R(8`g!JgtQn1Lc^HYu@#4K|!S9~~7l=DkHl`)U1|hB|wP?QI0*zrq#ZENTL_S~!Brq6r31l4VIn}wGX6RPlaX9OI!d|$=$(~I?*W=TNv}+DIxa8M(>PVJi31>_z-GvJd#~S8<&5<5#M9`vKb=b8ro(GOq2>uy3m(Akq#isv$U4yd_K@yZK*rYsih7HDbWI*hV7CfY6vbDY7d7p8|Il-Fz7<@T;@#{W`cjbl4dM&aaKHEZ2T0(C)Y7yKE|2Z$Oq|UBLqDW!!D27ct#3yR54c3a~lwc^U6}AuX<=NjTccIKLeZ$HI;G49DA@uD!RH;jp$X0e@O3-2X#9~yikVIXS-YB%3LNfr>7n>AstKI7=QR!DHu%}NFLWFNa`TQ5~i0tp9tUl-Kd~`o}E-1_rt*wo+-yW~Z8hkRL;h(gg-7vl;Du3<yvphTHu7^b_i+z3m{`ams-oqFh`grAkW+Out->MZ|GAw?lw4bJaYkvpNxkE>WdTvxA7_lg|tOcT#g$N?tjpq%(BvvkxgLJgKRIT87r<Uu;Jy6VPg0dt6Kon5XNQ7CVVE)-0s^j;8@aB_u8n#8&Xy?AWKHtReT;$NKR8jEIhhQpK=~a(Ij-rr)M_H$)@<TAEYZ1+a0SADjX9Hf$Wka>@6`dfiV7x<&JSP-kFKollx~kzFA+ZA*I-x9WckFaQ%Z8#ZWX`KeRljP%rYXfn<vkcn=dlm-E_(6np@Y09FK9b1P9O8Hj)5&=f60|k%b&fba5=&0=nnG2a2g6jY=9^zH!^ApBMcUV9z+c7KCi|v>T3QQb@MZZSLoIzl~`2cC9@;62^7$i615Qb?kJPIx8Hx)&)?17`kr!FcG!hOZjuXbh=6gWNcV1foA(wSS=i>}gdI|HNn}3OyS9G5FeFxW0{YAHUtM#=RBIKp4Ev#UHfR_#c=pzhk2>eoogKR?8!!_B!DK{Nl!a%s&nZQLz9=Y<q8OUdw^^;Qhe;>rhx$v)rTVbgsO7t;qiJ%5qKAekz65)wGGek<|8IW#;PI`z?i%XK{F?T6qHSI!t#{}bzOw^twxdkL1l|UbMk;Qp=hBmw1T=VUX=zX^I;AEcX%vdGK-1@ybpDeQ%5j~ZJeelE&R}ONHEPO=wPm(WlIn*fZOU@lc1mdtGAgG6$iZtODthYqv`1=(25AcMhQ+pIn27X`(~4-G))x793NB{sEkrC}Vumua+dIcxrKoByTjCvCLv1b^;52<O;PD#j=>#|;A<-&fsbjGP6VP+xpO-V${WI^qqoo-pnOHuo3*&BW0UCj}6lYA@ZI~gXhxvS=o>1mDSvu7Y*Z~hrfsmcRcTm#pT|vn?3$d~W1dLr}gh294B>5GPfy$Ng8=!w<1AHv$0}v4^LoI#NLP#P>sa9GbERh&i2R{Ob9~`<#HXsi7fL9V>d2&1sl?-ic2n0%!7PARH=sa_r%tPV_v<Cr@#5Hosrhe4jiwirYc!y|+pec%?wn~p_9-$ATjsi?ZDI0%(d^o*t3A=)xY^J)yzX4GqC_knSaxoSHKdT{wK?3^25VWL^ZN9lYXE<?@iMPT`GRG)fEfoit)rK30R+!h_!Z5b6jg#4(S?8E*i6qseg-VE$En8C2g=m=A6pIk0m>^9`iII|&0MY_hVPTa_Qi(ztP$QXv+z~XCK4u|?1`0VXB5XOIGALDXad+EFIW)XpJGD4>0xBVQyHfyFA;w8i4Wx=9gLi5LOpYNI1w^(*lNc2un?qH(4r=C-7L9;c=>lITL|jQ!HX1?hQD{KU@mKCa@)G;#$ZljLuE^@EXL#Nj_q&_Lv3K{mZ?xnpL$+cXPfl)u;SIhuYvHLnO?6>Z*CUyQ#GF9ewl<L!g3+T~2C%46NUWU9<O9U|P4+p%#$r!hc09B?wh%k-uBmh~cw_>y0kSp&C)_V2DC8tr3YjnJ0C^Of%K)d(UiW>x(0V&80)cy!?h4pDl`=ia2bLr1ML8p|K!U3mBR3goi?4jUEe&cl6`tX@pqhmm34BoPJ)5!Jh49PakUTzEboku^x){JQ<spu7cE~6bX_Ke*ncvqj57X#<{n9kxi%}$jE2=u^#I1o?NT$%t(i-u8nZ!^$TNG_83Z3&w)O`2zt;5=;yNlvs)6GuCdYt#ehLf@gg=HUv*SyEOw!b^L!nK-qf{^JCJgNxE#%vJ~L{in4`sX7sSp7QBc+yo}+Z-hN<Lj#k5ofidXN;)4pqa~z49LbO7tPfcgY-o5vEjGIW22<>h35BSxi<8}?9autMh^uM*>$NFhVvG$&T1E1^Si1ou&yeLrN@yfw0_lyHsld*68U2KGrK!fx<dh@QHiRi*<G`qjyTNwKye9HTV(gu&SOqcpqoZH{e4iZ?)IT=Ik$s-c)p|0d>^?d*FQf2`1W)$ee1yoq@lgjCea;PQ1X{qaeaHK-8yvO`9Au99#BDP*5Sj5h39e?!ivWCB6F8#cN59xg%Oh0bP}_sDRHhUnn@yJhkyK$lhmdd<$aT-1b5kjdZ)##6dfgEuUf);YSU!lGkhOH#TxEj2?Q)6ke8@{S~mk99~8)j)O=7x6I_DJC2J)RMrBlD#7R@HUCK-4nazqik|?SuC}cuyZV<!|hd_|%vOt9Oh&x58sG?HewV2?#vT*zPJ!wTfy}rec{=`xC`OoPz&rDOF)r%}9a_8D)Lx=l+f=droKKpDB0dc}n;jY;jEyQ6qF2hZGcyxXF6o9j!SeZB>p-ZqjH+6DQR3K+2^08bF1c<ZdgC)+jtNEeZ<I&@hzBz~=7PlU}Ya+;-4zZ3`4z8KVA;p{xj?>#VfH|e((Ys(JgRB(fnP509NFW`;6#+-T%}%8v27sWq5HbuU{JfLMI#0Bm%i0I;C@hfMAyNlyxnVYn>>CO>xQ8XA*itQrkUo0E$vr|$j#Lc|9e0l+HxT8r1!SxU97t9H#3#>3ee-@sNK^ov&hIzkVI^85D$$Z39XbzwUe6`!<TUJ$sOl1spm;?z_YJl1mM~OBh>u-(D(FQR%y9;&hu;`Yd8u3Dv|0v|LAyag?D+3=UoNM8<P2b@D9y1qm}xzEB`xU`InsI>!h3E^O_ZmHX^c^s*tmUf@O=I@m5BsL$mCC*-#m}uAJujxR+K3*kkLAMoq~`%XJ4ux94!P`BR0#d*QZ`{kTuU8v=Xu`P%9@b$z)F$WkFS~A=3-h>zmC}HKT~CQ4TRoOmQX{Q$r-u61Axob9Btm%)wo{hbW#?ZLw2m`B#~If`-}SC&8MsJcq!OnzOXVwUKMu8IEN@(oL~;nq5@^o=}w?mKl^6H=V{8M1m%|;dO^%Yh@XV9Oo%Z%_!@Bw|SQ!DxUKiDV|Hs<dq2q--cXDuz5Q}yP{9&=Y9Ho4Y|QRn8_g=tr&!rLVyG^Exd-T_Wo~{<RF2ysrgz9?jh*->-VZ<s*|q%obM1~12qu;O;(T_Lc3+(#~gB?q2rI3eosslNE8&A0)FMm+NsD|qJSwVp`}ca&hsSQ=9Xg@-Wow>*cRVRAw)E2rY0C2u|VVp-=60kNvlcL`NqB^WamD3tY=xW(WM)Sv2}xo5IOMp`C&4|7B0I3RJDi8fW?fm(MAY^@=7+?<c}jFovuzyaB}i-4Fqc~F2N#ocDl`%z4e?wi|p!zsHBdcJayKur+no$0oe=?4WKD21$=sLVnSTVgo*VfRw38tU43{&P;D)edVSw*`EfS#96l4_?wt+{SH^_b!I}{i%|pU%F@)Wrmce8NgzrItl(0ojy`6ogk~-!OEns3)P+0L@-*@2H7%yqB8G(<Vz2ALNYfl`R@-K|wOQ1N&&sxQ<gO8`e@y_?G6{V$|5J(#`Qz2gXkDdFQU)eEUeGqc~eBN*vxu#+P7k5unAnVsO-!0l)OZwYYMrR3doP^#5WZk;ClN-H%!?jTbgR8veESqrtcAl=Ygl8b|?gcoIG-Q9TgQafc`Xjq{Arr1Rjj_1LD26WIJMrd^r`5|#q-@@sYr_>Bu6JDi7ZPZ4l^lDVyvK)PMkZ!RDpZwzymWlA)*x%+o9i#j_2yeh#cRyL9bD8tm3)I1w6QTF3B<z+33z7@7}7$Qv8Sn<*Rd2T!qAX5A6-0r83ZdUEWRS2a&C<h03i^FliPY=dpYq#hk#^#mHbwNjTDk39!qe1lNWY?Vz+cl5w^2kTG&*sTj^Z5#oSQ#<?Y&b>+0@z+B;(xGcK(ZsR9tMtA&YD^E}SwIC5h+j&X?{CwB#xxH?uNqt+@S7hQAKOj8~+Ge=ws9wn|?K604EVuGTGDk~N&^Gb-S9lLS<=f`?F@eRY)bBAi0di!2Rhv6_?<tB%zs5Z@w43OKE6LiLeCabhMO_|FnPf$8coO;V9o$m3P^RLgvF_zG*B9TH+6s;u%3WWk0Aby|l&!gvGe6&Wdk{;Tw#1%sZ2p}5BL^c5|$bc__iPF~Mm)BPnVvtK*j@r9_L;B0#aKuY)SFP#>Or2Sfk?J`$7T-jdi!Bz4NHlW!?wQ>fxvHBxq$iZ^A>>ZV8nwm~<={+68&&|M<LxD3ij<u7lrJH|6O{^CVOb{b=mtAfMxnhlF(qzhLuh(o#~)0vuTpg$N^(j^JKf0xAW8?RMEjRyrX;$+OoJz*Tma<I<x54l86n(<C%ci7Kj9pTQh<Dr@&G-^3Hb;osG#Td!`!FIIeL)bc6u~NA-RM>N<4)&UZE@8uTxZ8f@G!4DcH>1-Ly<aF6bGQS++{SLwcmlu->$p5b7O}i8q*J()B2EMvjOS$x|d9ghOYO)TYRDycKxeT}WggZwyg4O2rPRnp`rl-R2HT4<Iu!2gpv?<Z?vK=-PXNWLO7D4RV1umyEKxX{`ZSjFpOYBH;)g;+4XA-X^j+7#oge9Y}1HnF02X<fR26zdk)%ER#8k2iCxD#-fiMuE{BB)*OIJ<gR?V&Izz#HsHNQ%&%8bu3@RQY)*K-L9V;e+q0&!V5VjoDqv*bWS3g<a!wLwbtfjEav660`xRJGVkF<+=Wk=OCaWTr;LTR<&8E_7l>74l`0RseVDj;rWaj8IChjb47ZXWY)6H%jwClyka6)s7sZN_~-Pd-PXzwq2d+kWd#gsCRUsf96rhIY*qGZX;QmmX*K@njrqQr5))W8$(&hLJ<MW;>G(%Ou*QpQN-^_ibmz!Z+@Sej>>P_;CM37SIQ@)C5MbinD8%BcX5K@819XC%+df(apB?lW^(+|C~Jer(D~@xDhfiw?Pe8hOI8=aQ?}Rem#kLunrl>c@Qd*Fu_Unse;&uNL5XMItJLQeoBxaRLHBqAWDY#{haC#&8cF{C!+dGpDG~<kg~$tyq3+F&HZG4Ma6dak3(Fv%de08q_MSG1oaZ9&eCpc+BbYcYZUuW~<7?=0O?2Sj5A@P$YF`ri!#&`yrtA=nfIyaeVNHiqU~-E2_&93`jk9S$6}{l%X_#7U{cALB2t*X1F-wDkzoa*s2O1b-ny=4>{XnY~rQ?Qjt_fES|Mu@z%6C3B6ShZe@YIC|5D7SYuef2}J3I85V1F8C!j`Ejwp5`u5|Z`ZLscaJDDN<EUjrUMfhHnJ(ip?==X>%jLzFmX!x0;8M0@9j9+AgNvs+?riSt=`pcMB5}p>d_H@D(W0i6&o|${>Oyo2oafm}KbW#+D1UZeyS~|ah7<J0k`!<4o_F)-Cv4K$&$+o5VqOdqXmwBN?wPd%G4JArG0fYpf56W^3atqF`e@-f6CYOVAED~m@$q=K^SI{sclCZ)fjJqc`hCr-1Swv|0Q&i&I6pRkBRi$3R?j*gc1#Hj60Z5juj22}BF#BcpBF#V-8K57_#48DBuDmA?)T#B<t2w_ABM2}+We1adC73ww^DKwM||@(qCJ*PvI0qgASX;nBycUnzhM`R-f@+gSysGkiu9;7m?8=D=MRSS=WrLa*<PIkLDSC^>YA;d%#S(`m`AHj=r&!Nz*sJel3m^+CIvv1x&PWB-!qJ2aWwpu2G5y`WBxJqa<ybIzlgsFm+@|~Dty~~?<VntsXLE@1|bq$`xz;lOY(@4)rj6aN2jy7G-`$`NhL=)#_zcf;q`U*YCf(o)G<JpcQ;P({c)$+pFLp03l7|@cx?5peB0tUI67i?>3I2|<41le{+F81KAeZjtWZ&U{OdaZv)}RP=e)0;cjG496RRp@W+8+SL6Csmq>ILGFX-9uX~msD@c~Dwb!XC8!1iyvppG%>6w8a3=#7k6L+YdL>LNJ^Pc?vk+W!!T#`3L>Y@0r8?BWa34J%oaZEiU>*yNqqTwx25B?}J+`0>s$Hn;_Q4hi}C_sn<%=O@>J{0j5u>F?6DO;=v7C-sWt_~$S09-PJMeklF)Z)&j0y!uJ#5k=(qui}SQ{@mY=e}6~i9)A6Gj??={hxCTai<9U*1lNP+OjOcjSb+^MI~waZu(5n$=P%$VZ2|ZAdnQp`1R^HVX7y+|%;CJ!<E*orE4ZE)7c^ac1IOPzz^nHm#52STInSZ;+5VH3>HYLwp$Mh+srvMMtHByrP#4UWj~!7)+JH;g5T{xiBIIbNiOk^Bp;JO&%S*zCCsQT~u)`HTla5aOX7C|^<UfZoTg8a|#AA-ZB=nzm%|koCM(#czf$`q;dSt_%2N46VV&?z8MVZS;c6?r7mZj2v20bcvT`6lVX2tb=+L$`bos`3ad%N?pDG{fkfF;I7g0XvgrN>c=-}uKd;9y$b`fNO11>?Mj?~$E-r!<FVBy7C{+418qR0<SPIp^}b`0?>^gS~$qbI5gwC#B2wgsAqSMb#{*GCDz4PLEv^dQX5vGr8YSIKx~t;O=kc?<tCj9Sk`4xy;RxCA)X1+mav&BURWRA0qx3S;#$=p#k2UcMuDsOAoPm>FBO!(PzX5HY&piRn-^WbLX!9W2-=&kSq=IcN&)PF5-+~_0F>Aw!OFG9u8prZ<EV)^_*9+#rWN=S&pWa$oPNVXWxWL;`|HP`}gti_N6};Z;{Qd*(jMoI+B3s^T)2ny=O;R;-qX2f6b(GZr=AE6?9QRpm&7?i?#8EVsBHSK?oL0<nX)3n*?#E?uPUe=PA}55jyv5yo7g^pk%3~tU$NH)aL@GVqj#1ULk5VY`IKqK{Y%2`rjl6!s9Ie&RvV?-8sv@gvEyHh{Vvvc<ypgLym*}#1pA-Btpxg=#+^_0!DtPQ2uGeUGz>l>I7tqhX82aBuo*6eZYZXWkWv<@!);!QCGO4EC~J$sTSr#_GZXpThAK&NPn}Vm>y>C^QaEb?59H<TOgt;<H?7xJORa=o!Ygd8nD*4&9z$9Y>sQuImrv-AM)bWi`4Tu_j1_c4%+Kp%8c3})`&~oJ*7K7tM|QE2ISzzg3YDhV!^;U=DT}86j5S~U@?k3AZ?So_Br$>tDe6r-=qe7z79_?3sgzx*>pOTE7@K=Ymz%JWniC{OlJWI>Yo!~M0XYkSrd6eLN56)hR0jFq40AmYtHeJk|$#CB%+@Cn0gx4ArXCKbMhYezcFL(xH??9-O%&bEgfkDH_Iic)oY#vM$V@WH@FwqyU@B<7aTFyHXOx<hd#+(xI=tLi`S_NII4;t8iRij#47dN9Tk!WescoWq?dZb4N9wpZ6Z1AjOTpq0!Dh{P9Rv@b$gh#1+bVy5XLo%=R4hd_}#$jbH_if+_5B64(kOjj#I}p|6UDs3Xq>X0$gL8K!7gjjxR85(7k#cvKRAu;-3C;{+~w)Jm3et1QU$RT7?aLp0%9$PW|j|qvqZP%mZqGNO&Pw=Q2bPi5OG)_2bB}-7yDS`pC5l6Z)EiR^tj#Of&b*m1N^MgNv4<@VN#hP<C?etazrY%+CHtljDppj9UP6R3V=%{lmVF9xsa(7&mb_%cHuh?LlI%UF=U`?mS^I$j&aO3Ap=wj7!-yDLI<US3YqT7jbeT`iSPG*Mgkb%Z-z$?$i#gQB4<2bZiIH*{zhY*w~QIbOW9e7M{X$Wrg!a9LGYv^(d@H42$)Ab?0HFVlecDYE<@~@2t<Mhw=4~7=yuYN8iuSoNV*XvVdD0u)mA=<Svl4`Foua!N|jJ9~Hvn+9}0Bl5@$<Gj~kTZ2SX?inE%xqT%bM;AOCCzo!%kGkK#w566EF5XYr&jR)4~q!tBd);(gFtcpRVfuw4cBfLzMpz02{5f9v^MO?Q)HVx)v_rrv1z>tY%cT4FivI5Nrck`%tMU&&*>!9=^9)yy&Q*-qy^=azw)RNka!f;;sl@X5%fJTy>+mYh~BceCBV*(zW79}Zvh;aUG^do`K1T732M$iQj_{wrgvTo`{%LJ0C!M3)+Vp<(+^r*wdw<}Eb)``KLwzDBU`L5zCnaF7BDD(!Q!lgEn$F4o+q1!ojUm^KB*4-WTA@s@G'
  b'scac3vSp_Ej)hDfamQLCt<p_W8!IeOQ#yb{HZO0$=Hu@UD2Oi!gT>|{CzgjWj2Wj7;^+FhGQUJOu8(J*EcH^>)GfA+DlPiYZmIcXs}(c#2#;Hv5xXBawHggg&1Da!G;YeKu@N0CO&GC~$he*yMs~}Ww-FUbit*@sdbLff7$ec6&yCHG#Qn3L|Gdu)AAaA{4+1Zif~+FjrvX2hLz4{JhhXeUBMro9+W#=^6~nL*&Nf9<x@w6-8lpWvD-hpDOcdw7yV>vgukqfD^W!pBw=M0-57Vz=U%ok#tW^Yi%6Sq=f=3aeLOxclhAw@2>0hTVT=mH$m+*dFC1UVKt<qqX+b@{w&(FTGpPFcrySgp~t4GyTt+})l5MT2t(Glaf=t}yvyuhCq4>yuLX8X2wGUoXbW#z$c2qJVsU=S)gnRJlzE8jVM<}CL37PX^ke=V8SB@jggh#yF1diH6)y>u?C3F|hbGtN$3nnulQ7a|FwEac=|AZ;q4)!_Fd5Z$a1d1TcJr243tGXTL+t?yGexdoP>UIGFPYIB1$&gR#FJf%k__bP4zy#)Y)MnsquMNYaS%r)d`kHKbv)5Zyu3MuPSwm8Gs0+&qGMCGJAv57C1I_}ybh1->NePE!F3Q$tJz%dCk!mJCuIqp_K#uD#R;Bfhe!Y?{d_4t00gsG_tDH=(V0R7o}JZbsLVRPR#zUZwJ=@hEWU-9mw__B|RwftgT!QTn%f)-ZfwmGy1ksus`p<KJ7hB77*hZ2~Ju2;#THvs4+L?Ef>E(2Hhe4^bkie9K;x>bIY?=8~}{{8!RImB@L`k@X`>r=++(gA9l#~h_%%8+A;(ZZ%(JkB)cq2cK~Auh@X7TP4X&hm#%Q5EYG4wy?S^KuShoRejxI+K$Z24OTNouY!Aj5)H%LuoUYXd50Yd6rXER;b474NOStFg0<?94MP-NeX~UlS(^lUD>QAwL@I9G7pK07m-o$Ocqajwxg5B2iq&Cp~>>2k+Z_1xKCG*Jg7XWGEnj#BqB2~+`qT;z&2`u@eY%D(+worH_HluxV2W=D#o45h#NBEzc1Qy5o8*a=``li%4<@YIWYv&%*KVYA2$XfgOidf$eK*viplFnkUal%hr=-dtn+EoDgwnj87i^>r>-8@6%SiQa?1cwN7HAvqgxaO-dcCrhmB^L<(O@4h*#fu-`BqH8Izu~i-N+itu13(tXJqat{<9(j$d2Oe>PHyf$R?9VPD}Z9DI;N1D>L|B7>H9Zj}c%$s;Fu3~%6r7K}i;<R2K-WxTFfeZF2{<E*JBBZ?9}N1b9kQHG-<2eQMz?9TDEXK%9`6%7{;NJ@kvuX2OqcAzn$Af{mTk%<uRSMAZ8>f>r!_MRrpbgyTFoJBUBG<5iKQsf{HRI0^amczX=c8|Mtot`%j6QKjT!mheinT+W)YJNB+Pf1r}zEcjW%PhFHUHZZ!aXuPb<ytI34?+_%z^#1RXEM&7nF@w)GGbN>4O=FZ?lEw-1|X!X5UlU3AB!Fb7Cw<(uEdkWq$V9xeU7Xrl!m^pTNWEaGrKq?O3pAmYT|E{Svo@)PMB$dhF;URW21Mc7-@k~Wn}K=6%5K7M=U#Jm@Q`%&Nc>L6uin@EU@2Lg$8P3KBU<SM`6sc41i8q&`{A-DM?Di`h+lmGAgMcWCn|ca=Jso7}Gr2yTd@UmBgJ>E{7;(z`pg-jbs#>`aZs)-y*||f``8TH4jI-e)`2ouU3MB#sU|wpP#Q=eqQZuq27FoXspCh)hM%RhF5N<A)ah0t_E+AWZ|r=<b_Jf6oo)5Z3@&DMSv_0*)b%<1IAF}Pkmr>S&?XlDixK78>5axy;%-s@=QV+V;b#phA^nI25RG`E!Jgp&1KV!tG)jZ-`~|Y<I?}1`=_2t<+Fw3_aB+BM?X=kc&BsoYQFzD9H%d;6Zc!3xf)12qXg|c-1YSK1wa#YtS%@aABYOZ(@J_%JnU*mvUwR9fsT39K)H7Xf`rMWF7Nj~Cmn8MTf@86ehw~TZQ*m&dDy5MSo3%FiWlFPb40;(<c@g*%SVB!#aqQ+@sBd7@r@uxygdXURJv4Odb$LHL=$@$y0C&y&I9#Bcl>R}wO0sx-k`DB)%)`zLlVH2>Kx=)sR?V%LV*P9NLya-A?rf<zqjeoMQQDo@cO`UdvSW0u1HHNh#80wKyoI)Oq$~nQ>)?lij$4oJ|6dLhZR?vxm5zyHWT@;gRDc?ddTCeKOY_b?N@K_%Fx*)cjDe+0#Je+9~77ai@N~hz+?kSQER*$DcYFB&HvB&f2~jT+vAMrxjS&4e;r3XXZW{YTCeBqaqfK3y<y?zqM%1(KBi3zejmO4y}d`Mr=|Pvvw>$ko)Qr1gV<nO#@{!aTfU!;1)xDFaH6@5^7yv`%)o6=jqbF#E-;OAfP;(3w4a^2hi-RekCg8W&jM)+suQ89A-h=<Bg;~i3IM8Dh|G8EhC|wn_BwG|67Qldh+&fe@h>D^+(p(l5;haoAVnNlb*xszHGz5D4AaGbTnjlLi(@xnyj@&{>xZlV8lHLdY9w)fz~wbtDx7gKd%1)tG*Lno?orS#7T@<E`rFs0<_+%pvxn41$Wr1s)Q4V9)n5H$;C06wVU3&w*cc(gl}1Dyb*t3b$6QP2S$G8-%m<0Cqw?YSjJ~v|#&u*IjffYVqVqQ4p{GRK#->kRCE*M`?Wc%X!)_8JuwV)?+8sMaQk!zEYPCMjkj3WiN3V>=dv!?sAO{Bvu0n(n2xE@wrC#?E0+cy`C>ZHEhzZ2##2}JFG_f5#u?>i{D1w^>JR80%Flpac;cl^Yq#(T}W@R$#^-~J1z1p~_#q$Lql@=^inLOS-m>tUGwNPkj?qs%RGk~ik0!tDGDb>ytP=Mi>TX;uT)-eyry(6+dpcj%I$0P1?G73;U^R(RaB}3&ggda+G*~de;R{F(2$XXFdnxI4O7LbHhqEXg32whflERx<~l|=1v6NVi!=&rL4%Ni*4dRczCf$J8(7IK*KO|ID_nI_bYG-kYN^=k^dz)O170H&=Bkh9h8VHDzo!<i|nH@FXn5o=9i&j7q@wTVPxVBXP4>%N#Soe#$FEhNh|k~>!Nh7f7i$=N2Hno#P)Fshu)l{#04P%89U5_29f9KQ2i!<z2n8Cs39!Yj!s^^H<uiggYsdcJKYa&=<UhpfZfcZW-gp1Y&U)Fvnij~#*~L8rY#3kx$`Jzo8EA2<h0`WCyX&=%fo?KfM&0@s9X3v#kZ5v2O5wiWCVmw_`X&>%6A>06k#o|TDK`4)R0jwZla`MC4MIfz<TwR6qgha~ggPkRa+apQ0STDOi~_l@s2lm`s{J(n6|ZWws=-{-fs*-3Y3?kD!2kZrCnaqL>h7g#9})&4)V&1+tUG2L64_?jOA!y)zj_iq|Y%c337cU@{k?=Q5Zn>&c*#s}BislPih*;8m4eCq<-u0+^F>fCVPy;G6(8iRc=ADm*QkB*%0y1s=q=>9r*6Uih~ci_Q?r<>fV!y6a(WdM>u5<nyj5YRysS{u^b>Gffc#_ULtbAFxQ(`aK`Z@c#1W9P}xr{1=;5fn@K-e}UsSf?h4N(LHIA#>(F|39zi{C?;4AI_`7^!66-kzl+IkfYSH5}gMKi1%{t4XY5)H}7%o$dU;qiSGXpdBEgb&*geBjdzZ|2bA2OGjCWJsg@%mGS8h`yQ@^Ga`Pfx^dQAFl0n_SQEOGN^AS|yLcFRK-RY$RK+D`{*+W`c#J)lZ;aPb{@T#-0dkweB{l}|m_j^Wj?{3oJBCWT)aBzhv*MB9fOY-?|_G&|OY6#O{=Y;<m&F{Kv6A7|Jh!nLoLw}`yE@?&Q0|7;ip44BNs)j@+P9MIcafCCBcabvl5Ln_<XHp&uE*~ejl^8=^@9}w#Uiry{MF_9I#Z|e$$K^xU#znj!Hb+{`3<Pi$I2Hmt!id28{P`xmWQ@N-4rUARW|T-#@U!#yQOZL<7IuPP_TBV4KNrKVWx{7#`i@*(!%MNMv|ze?<7o?V@GWtA=6lQ1_3leWJ?>D;B#$axT#exgybGMZYNY7UyuFr1p!$IhaVep+m~7rGMwaEto&`jt`QkNs%|Vu~Go1+_JFOByt?cIZ7DD&dUULybBv%*X!Kcgc^=}`?=hk&UkobO|<PVl0ovH*tgiaa}auFo->w?~VSI3K9&OtvF0r)k<W(UMblo?n7eaY<l`8~r5)e`fb#$8S_iw%vKg*2Ti;)?P7Ae}-&?1+K=80jHn{*cYcButQ~a>~2BRqG4NnE7@uEw(Vq;tuuR^{HL@(JH1TRt$Q(Od_&|%<Iz*w_q$&t2frL5$%Du7YjOMrt0znkfMO|S1Wt4AhtH@j$*KHJm|nW2|I<z3ZV{J#pRO>OHLs%fU!snrn40;XB&L^&*L=S`U!T?t@g5Sq^)F^aAFsoIQ>aCCEr~en)V$yIV**Se^pgqKsb3W4E#D}YnZUCoidCRH{zJ_0<>nDm^kgA8wgSbDAVgcX_3arMup0<^>3~^kLKLy{PeOo$@qKjT<h!F-+-o&ruDB}3jL&btn@e!eTVCeXHvM%c=+Qxt!IkRteNZP*3!%N_;F(LzL$m0{%zwE*QISQJ?Z)rpDR8eV_s*U7amoR)61baprx*Dz9?tUNIteO`Qtqcb3*v!b5y(5@oBrwJ|zdK*ZP4BZLNGl!md{L$-c$4<6`ZkJxoV@;rWMw5((EbJ!=Bi#3(7mO*LcgdAwo>xr^tx8K2EuKUuab8pz@1Ic1_MU<t5bnu`4Adhz$6ipwl3-pl!$o;EQNk6ArNNOcW1$8q!M^;ffq!jcJ>d9cSu<^LGBu8-@f>e$8;HjXa?h3nnN_#E}?UwTK#xF`;;x>_HuJ2Wqjqnu1vx3Kl!Jx#mLCK>gF`KlgnB!_^SNRBhScYHoCMgc1us+x3P*HRw$<i9v}T9G2a5aQfY-S>!_zw13)jgxVly_|UP_j0}5Tpk)&9tpp1q!9Vr+r@_M%;E$1#Q;ggXxqAuV!W$#MmJC6eG06>8|k{nGkfz!E8JL?1cqyGOB{@lf*}M49B@K}H^Xi7Zgsp{m3{~1=DAfE;5pu%(w=^@?sE7lXvDLR3xqCWzDzRAjTb(S-QM&$zjXO{s_f#G%x*<VT9J&qROOM?+gCfhcx5DYNnLlVgjBmX)^%Js`2%8)?K~!uia7^cx~bIFVS?p(&C^uKQ1-wD6fq4C>I|3^O(6{;$?El~sA}MfZui2Pw7rF~WqYlZDZp11RaGcbesg10R#LZcqn8QL-9@jL6dy~C<vGocDwDE3*`26M%qP+frfYXP&9gub?UwEwO-Zy^1X!BWB`al#G&~v=d7Cl2W|?oP&r_qmv)9Mj@nF%<3->+7g>;~%a_Q`XHPaI3j8Gulr1n%G7dL!wkFD|I*~rm#xPC5A4h1h&$0X+d@wwlliQ-=o<iGCzY8=;Sh!#10z046Nslk{T;Xe)ekR#3oS@k>(+ulB6LPw5c^5c!r_d(91)2#e=M07Yz@D`K9LPEAjKNE}avP25S0Sz7Jnv0%xSpE^R4i7|ch{(%1LBh5f*9!Qd4x@tn>i~2);xNyEVrkhy2u#GnjCtNy-!56lTOv$?H7MM*TpDEwP>=>{qS08ZFDfllGXCZoB#yY+u9sI}^Ljj<IxYz!3g1FWBIBMFM;90bSgBpcMUMrhNPOoScRZBXB(X!RAxSivB8emy$7tfeT-R%+(bBQ}`N!A1C^VoIP>P^XVv3Aa4mWh=+1D%nHS^7!FV~FvPe`w{CYiRq?`}G9YDC3B$n6m;tK;<OazoYRVcPh2Aq(DTT*m}wcOn3C6er15Vn*=F$9n`{Zu3NB5-o^UIDA`2RvPG4qh%t>OOb<xuq-eaGMsAe;<rEJz_+gxxa4!fj;M1y7`baSxoT(uNEhzVCd($*e=dvLtfPax5(wnlht9gHFfA@GeHnqDUxi`w(ev+_`(iu^>%y4lmlo<=_g_^l@x|YW#Y|q4>ID05K(fmIJvyyLkMnt-wpVBhv^lLB_&fJWXz6&|<FZB7L(F=K(ZyHasacN*sO{bf7ldV;$7%h}YvA@px2zszJdi^<nB&sqqou66Nixt$Nh^G^)+n0muVO3TZr69OgFW%nbaQLOGVaBc$!oa-1rF~xCoY8NP(;*N7gjTPint=gvRxLex)vNsW>T~#(j~q~NS#WN_2`0pCcc(kP=!V+C!V>d!d!{_^yJUmZHZWq;T%mbD0jV7P5ZhT-WD9owmH*+F&}SLEcMgq*AP88xt&=35x~CYJjJtVuLsMAJ-B!32=CGqDh`j67n_mmUPOEO@CqnZo(vLCnmAUmB{nZ6@pf|LGD#3uMGq-`JG_EX9j_blu`Yc5iBEF!hFdK5u=^*;b`>`2X#$Ldgzo4diDqE#fF9@1YX1Gl#bVFT$F6sXs>F2R`>^w|5W0KWUyafW%)l3`&q9x4`NKHcff5B}4Hm5N986lnd&JdV9-MA7jc1Gtu^^DE7vK$M(B~zNxLioWv{cKU4gKFfE#1nsYTuIa9>32%{0Ok}e8-n;`h@;Cv-N**kQED_I)5@aOFSaF_R)T3+RX=kOaeH)$+up}A0VS^9M%h@Tbw5%k`KQJf%6!sx*XyHn_I0`afdWQa~&*2?)<6sj)T`8eJUMev5V_{_~VE1D~s`-=$oy)14ky~H{8f3Er{2VV+#WkB0TUb8hUh0Rv6AzBHGlYLd0o0{Q1IZ9pQz_A~v>PA2xZ<pN_WlT8dF<o?1jOk!mF>g{7h?5xk|(UH9V2(tdu{<tf*yGp`4GG;4L^EQYL84qt(5A5*S!@n`a|;&5tl=tK_u&P3~W$0L~z`%VqUqI1FrF`Yje{yyf>=<B^!IYjQE<E*EXf1P|=wS>Ik$!LVcA^e)vkVrz-Reeh?&2F)0>h`y%=Jz^DV$$(#pX>7Yk39JjdBvBUcNwcb`Rhnk^X38t0$eAyUHX$hNNOLR0C=kF6*8zo;~#!S+2@IUK)qk%31-@13{6wl5KH3}Q7LnF<KyW*0Wx^vGIP-nut`Sk;c#kAJR%K;Mf04+hNkt<z3D!p^WC57A11K7pIH&0i3>-FrxUkFo#?+*F8uQlAp%OQ$`|oimD~5{4L%U`xfl8R=XVe|<IkiWoU#NTC6j~zLp=Dzp?EI{S!E^d-UJ637b}0K8M)KCv%+(1ObB&%M>Cn<kY(^xbExvulC4Q^xtKL&A)rz$cDe|5_{~qpb8NGZK=UJT^Oe_#)p=)E!wdcv$H{!gsi5`FA-7!#$EGW(G!t6t1Q&4v@nG?1jFP#{$sF(debDEg`aW#f_3<ASPmeaeuX{Db5AlD9-^6);PXLke48AR6>L&L-X$1t#1YzX@L^Vz#1R&FaUE*1&g*x%y_v;|M;fDs4Q%c`OH<MO|MBNosg11SjA4-Rp2*bdYIwz;Fmqe%1PE{ZblGA($q#)KN?B;G1CO*aW;1V#9#(Zdq^nwj<CB^-_0G*^=CIDK~^PW1b|JJM~JdQAjpFS)Nt+jlJv9?|y9K-)6z3)$K1C#DV<l>ERUydJo1VqY<JRY!%>8c3RL}xEYF@M$m@zwvIzoGYyYmOt<%Q5Svj~-l|V0AXcO{wskVr1c;zqih3C5JLIKGMj6J<j>e)>Q(1p1+8V^Q(?~(Q{!I)z3nQ5H)0iA87QjB$7jJ^}I@9Y1-)p2yJ4ceHn<wts?Csq~gk|KASx`%Z{_oKfZW%*LetqiJ)PPjf@6j!M-|1d8In(&G&WCdds!48r4!6som`}Se@B5P2q)KZZif3pG@a@wj(C17kn}#V4+e75=dP^h@%;Oif$fVZx9B^7`7gbsEcDbxzp3X73Mtm-RSttx)amxIexQyd}HIkIR>P8*RCtbq2HMgJ?P2CkDhH1sB*5{VL&xPJoF$<-$yv(1glN2Y!hqSHn9Ajvpwe23#|9Yp<fqP>AW047wO7~@o55r;Y~tigyMZ-5OW(is{+%tihPC6XxZAkYU-@if<-~_;vy32wa<T)AcLw-N(6k6h$XT*lkv{EoX4V9FEP|ZyMwtJi|O-!T8aYiK@Xap#_{xMVz6<(HT&Oh)^0d%BpiC}`S!i(!SC_F(FYuHXdfG1{S)<#>l9()9C2%p2Il6{ib2Ka*5^B#glz#vv*V%~CM@qyd+RVOQ*1;fi|+3?JDblgveq-EF(fxlGW8=e)uAs;X(S}uS=Tq`Sv%)gB-Hd9yOwCpbZkj_Q7ANIiY01unH7C+Qt0A6Svs`N|5M=;IkxQ<)bV+RnBlcN&93(N>OnZs6T9`k8svmREOb!dhA{3pe{&k+jd6X$(EyVL6QnE|6u_Xw1S40)g*4$*y{_{Lv)*`-Ch9iy^;Nv<7JJ~^M-UdG&k*KjadpQYAN<7UJmZ+bQ7A`GDQB9r^I@Kas&p}7W>RxeFPFKSoS_w7tLE>0b+^{vcBebch38g~3v`hCns7uBJt29#qm=QdVXLN=l~aQ|BM%fHx(R|L<WFz$U2*rvzI@{++!*ufTuC5<;B_1gTe#>Rhk-7<J}rMmQpOy2f4QC8b<dc1%Z{rR&E5Djl<xzPeFM4<A>Kx2>syID_;sq9$_45t0-N%=dXiO$v@T%;Lck-J;#p)*ITVn1fdJqZIJNFF_QD?)v{a0Y6%-BC1f$|RtNYhH&5zmRzIoBI3#&<S76$<JPu;J2#w_N{K#O_xd)OSlG;@wi(``GUQdZWjomDMbFV<jHklmW8?{Q{9H*dIKZPr&4<z{TWCnLwum*ajuXS<GgTyug?7wRLc)pdL0$D|@WRNF5&4mWWo9rICZiL1Zsu#bLeYvg^H{qguJyijN5bWH5q<{G@XUDM&`O@8}D%f9wrCEPGpP|cpy^xh_oUj#)v#>HRfuRQ0DT5YUVo%AlGlU)^StGFp#L#W^R#lMS+_|KEZ*N#S9^p`zPKNPHd+A4pJy<Ab*gTV2|GtFQX)*rY+mB%Kvg5M!y8c}wqP5G0Tz5h(i20Mdc-#eC!+Z<I|$lz4lOB@W!tyr8s5p*%5QxT}Nfda<qczyGzHmhU^Nl}l_@T@sDIy_^RcSGvXBKwR~yosv_3#y1M#7T`^Bb$oooW$IbtYS0$ZuCy6487_O#h%kcPaFAso27c-=QW-=AG>GcRZ(mLa^deXC#+O(+cOysrwUMae!TDARa}e1=)6KX!_Kbdz0==}3t?WcCy2x@mJG=EjCnQvaksuUhw49K|BuoCS5gHT|BE=7DZkl&)@9|5$NYNE^{k}Ve94iF>5AjK$7@AasM)GJ5C{4zQJgCY!2RT@#p%WF9;NDP*0NNC-X+q%ENZs@tb(%JVuTJMp5&^Ef_Y6N%gYdyA$fril2w9YEXWW=)21aos9Rp9sd9m91GJSDPXEHxruW_TnrZc!sAptaO*BS2+rb+CF5E?Go0LkQI>Id!Y`|;(O_W=GJQD43c(#|la<MW3C1R=?6a^CLkV@`LkeO9f&=^bin`VZpuGT8Fd#oCvU*hi%qcr^!Gj_~qln$9IjFS?uKeR|39i%F>Gp2VZW1+7ke=gS2Xw-S@C8C&+v!Rm^VKWWxQLb?+o>ebSu{0JYbD3?0hkei}f+Bi^VoM)+tuB!ItH{RPw5XC9IX3pQcdjyqs)k8m0wPNQ6|dH64|)&1=x6VVso{_y5J9JsznuCy-@Enq|L**lh@>i_qJkq7MHr(WQu;lKHCJEn?d|sT?e2T^JV5WF<hF@62w>W1M;0<IWDjRDE<tINkYGV4R>+Q}Q%8a(OH*<;u1;wa>#VvZq@nomVP-go#ZQJ@aJ3YU<4OrO-Oy{0fv9NnfupYhs7_~g79ye|gbk~XxQBaYxtCNJfRg1GjV;B}rV823%!;ULVxqRmWet~i3Z}Bch=L-hBB3BbltR!XRyHeaY$buUrewT{H<i|F)O~UllS2rMdCF@o={A_%Hp-S!Yh?=2Vl%F;+2ee7-sZHdJ)>w8r|T;cd3JvNPeC2;G4#mW!CrgAoN-rT6Fl5Ft=~h%>nxb4pqeUTyNsJ`Vj82FloC}ZIs;A@K=J^k?gerJfKbX}aLEZIAp?xrd%Uta)N@NUR-$g^RROA!pdJ^iQ!YeZ&5}+auvsomYZo@Pn4Vsd9a^LZdwkpBcoN#{)#7`wSqPevxQ=J94m&E6ZIJDkJlbBq29FDaap8h6+D*73tb(YRg+WD?&FC=z)Yjecn5j@yVOpdHRLta3kvLLCWX4WlLg3~#nJXgXQmDBKdmFYTA_S7SC@kh;laq*ZgqH4;0$7UyOJXW?ZkVFZWQ9Nrg=DzIxDpKmc<6#CfWDLKyW0vAm4P`Tdbo;DnpI^IxoYT2<dEyU#`78>;*MD4oGPZd&yQgF6VNr8VlOzV3eFVUCTlSnu4u6exKa@)X5yO8L&<VA(+!hk<(EX@bz_>5oaT5s_|K0bJ|qji5Qf9cx_27RZ<ki7rjR+dcBc);P=byo>}u>sOPm?b9CX}kAlVsLE4ABLp$uWhw(gHcZFgDSyf+#-r#LqFoF|PD*cy|WQd0T049afjETr+tLR(`N?W(oC+G;pCwrVcM!`r7ANgQs8xNW%N3$eCxTVk#bkSQa8psy3FriS8gcNx_}dA?S7k533*Saf#h1|Ct=iK-nc$Yoed5iMO>w%!?x{`&64O-^x^hmRGqI;)g*co?bRq{$s7LPRu1%1aTJ#)PQ4^y_lm?M=w8!bIJY9a;0SjfGSZHywx#BFx>9$4Nw~%8_K)jUfPO3cwct*2f!nHDsERn8{f8`PUtlI$>E3Cb}zvT_K4gl4B)QBEd+Ycwkl=y3M;yFoi>0xzyktX_*wEMIutPG$BJnO4R{NkeEvokQq`GAwm-^Qj*0fMJmjbn7I^0G{glcRZtYAC77l~B`MXA4OCSnL=+NLDkUO?0SvTN6p2(B1``zl6I4M-QjsMf6g!yEG#O;jNimU&LZL8FP-Z!1ErwE61vJx5B~Zyw5f2P7$O>hGkQ|X|$sB@&1Zh&Jpa_8qD2EXj1;DL*b9!nbF^1i_!ZQ>)g{g=$2?&x(#TC~ZaCU4QN|zTA7g@tZ*Ef5v%7%v+oUqav8LJB<S<Y)6LaJrs3^%b>V3bV878vo3q*Wq{MHVxA*u))ag_Nj{1wb*9w%~@qhD%98Y%?LI5(Z@JmTP;k3qZ0%niW^Pg)U}JGF}$-Y68fL49BKrvtJDzbU7lMv*+tZruQ*_Z?;{xW@3sa6-TXRTMJuNEMC~%PW;2;=bct5nA_GG@}v39+<IP+@i|d*4l*gl%zA;u1S|i|%f**sP)LYJ+jhd_he(p*(N$tEGAgHiLdZ5+2B{4~G-A<wxja4g4Lf}-)e$o}F;19tng&`*mnpGw|C_!STjja4mh`+ukglEDvUIz<j_O-$qt9tuy6CltCvmQvZo9bcT2+MgKDzIY_hyN*zIN>Pyyjjx1f^j(gC<tp6-_wckycHJZN`YRXfD%7P;t9-HnM)3%L&Yq6%;dsn8O({3l%c+IELfAxPa`sZdp}R+cYOFpY+bV-ec1aTP=IcaU5@5v)rB6Yn4yu^ZkF7{`BB;h=)HHnh}TU@3&$mTEDmZ6~gPU_hg*m#pm-k*ZNrqfAoi)(`XW3^q@kZBLIIbY(wQZFmq2XY7(r0<KMpegNy6mGn<?O)Q}X13sfjtq1CDwZSxBy{i(E3h{j?Y)#wQ;A^K$65bvAL5jT#TR`PCW%0XvHW@~zw@d;TU(|~bw7?|k=^`~t5Bx=-n>{DBv^6}gE;6pD2v=#!MnPoQ>3ms(!<gBHkjf@lSX$PDRcbUeDdA8MSv%XwRl0>vL^{RE#%n49Y3ElkGcNA;O{?W=Ac$aHb>YcZ4k6#++M64*o!vv_4lAIDa@?>Jh#L&A#yX2+|ip&e0qOOfPm{m1R0t>EeAcabf?mbLAvz_`4D{y^CI|Io*!f65A+A6CG?=HYeNb41#)H+Eg)N=WLy6XGP;P|#3ud6z$55l0L`EnJ-Zs5uPw9C4u^&o8y>Q+QCsHBvaX^}S@weQg7s`v4PRcSl?PRtcvTjPR3W-6-7zqV|kN!Md3ik>rv79ft@_~>d|iZ>G+#;v;~hL}xqlJ3nU3C3}gd(4bdl&EDg?+cc3*n)aVO@b82hPQ>*iHuPgBf39t1l*f8fA^TLMbU=vxE3a@SYsAX<0?b+{_gWlE&Zg|HcU0vv-&{eB&-9B0RGw{^|(NmtFlt}2u^{%Gnq5iP}Q2vciOT*%nLE=W21_4CW@~m=RUpI@)mD-r{r(|q+a1UDc*7JM^C>v{<+Eht~YeCtIFV~Qb&Em;u)HO@BVqkhEd&BdRNZLR84+<y5^=~OOBeW5bC*fxK41C4U9Cv%s8P>JD-fL=;@)Gha1cEc;C%q8$y=K(NILOnLimjjXytI$BcNmU2A~3uhiLcj3^BZCaXu))XHc!l2t3+)zzlSCk{=HlG`ACz8<^Y1bOh_JhktvfOdh?_4MdyduFnX(#aZcChr<u4VrD7ZW@lIPSzusjGd*1D*QmKl5UA{=QF?6rj%Av$M540)|y<}=4xtcp@Qpmk>%#icZT<F6<}*nj#(@baocdn4ph5!Xj|958ffDA=RIcaCuxMJbX<#{gwFXBCIo~L0CSic<`NhL;jS9y4%wLMGz*a!Uc`jwGuvUsxMLAXa?B?o6S^jpX<A&~Or6l0LT#pk$&I!bcW72lZtZ)_Xbw)97tdC`bR~H{LrJhz#`F`6heW3HJm|%8koiC{9Iv9?--t8f#SF$>RMy&bk%`Ap+Kh<_7Jyu)1tK59&XjU;9Oe~shD10HL4+0I$hXz*VkPHOwQ-r(*V!reNe)O5R3QdbEb3@?3?1G0xm?WN-HQ^JBBG#aD5NL|h9+W!DM4`rJ=r<S<81)mrl5+VtXQmBSuv8iY@;sqsjF>+$9PdtQTF)wjPSZ@UdCP7xwVG5uL&a7tBkh0riRvzrW)({P3H$Y4PDJy`rR`(wX_1#kRPVVwZNJ(<Ll$x_K&cuucy&9rtIp#rfDhe#;?%o@zOvnc_gU{e|Jul>Qg!Nc@5~=?nY_tJHq8`0$XJPPI`3s@t8Q)gHv)P{iQq612+Gk0B09rf+8UX<wTH2mzEd;#`<71u_WmC7zXE?KRD+&90V>aa4S%-d9b=lzeZK3Lso*qGmK$(K|`JJ&)-?7#$|9SDh82_F__{?Tx3Y*y}A2_NvqeM6JTe@tLA8(gAUrk%1YlUnAP&lJb2Z!Bowz|-J?m;6Hu8nUD$Nn1Fm9?wZ-%6PW<G|(WfA!$ml@#DjtxS4M3dp&cd)t8sDGhVTJqkbvn*I{PXZn9wICFst6%}8byMv>U%rLT_74sYprtq;OTxNJf@zpM*0dYUdvgXonN0+{q$+w(wrSd#T*hw1&142_hRYY#kw*EC<zdmAZfpTXV>TNj~T_Nt1@tz6dEMHSZZrcFwRQmD&RCpnG_SQ8ksuk(4eLYNtm)uRf-A)OjH7`r@wee4vKarG5l|scr(UoCdgTNV|FDIg8`un>+8O?Qg?D3VJz$O;L4qJq9Pk;q(oE&s09(mvQ?Ex(sVV<z);y~J2LV4hMV5j??RnG9l|tnp~yhl4U&Nkgw1Rwh(lz_iiQeOt%@?<_fmso<husAVk35ls?f>XYA!8y*rGX#I+(?=g5e=8ZD^C3&Sto2v6$?pI#YB)8Ln{Qy=HTUbKPc+YE&@9ilY!E8k4M6D&*m{i-I|>D#$23YPqm%mg2b}Qql%WjWi883Pg(aDU!5=LQtgwn*h+{(9o0=%&0`7S%ye7CPL&QP*RCNWH|sd1yYm&Leh-@(?T?&P>R%s7`cEbreu-|xGgA+i%|$UKmz6&k`gMYp@5ADg#t4L1p!GDOOOUal&F~~8JMm>v{P9DhGNi^^*JFD)=5em0g<HC;jtKaIj*5OlQ<~tY)%^BQ%X`%vQh;!2Ow$EP_0ZP<eW9ej5P@ZQ(O!+=zuGbAxl6prGdf(G6ZO#GD9t}pq-Z`UO<Hk>@*9o4FVY^%4`J|^IW+^a&Txm=Y_*04s$is%);o@$-&*xN*7>xHAf|&BQPjvTr&bmplXwx$9aH33~Sc%P2^5&7(y;dk{L9#o7O3toTv>DES}o1!EnnqISm<}MKJWqQQebj!X{I8uuV5sRbqgofbTY_PFPk5q!!sIxloQUrem5yhR7YtuOUI?0+`ewP=M?YVcFheG*U!F6bPJon!*%RBU=R)NT8rMoR~vN2(Xa*OBIE@t_YK)$~5f}s8JUB+%*Orc6;ib=-0JA^S<g0If0Bv6_O}1W(hEE?n}1XZp^!hnOHlip-c#BGc>h}4GJoO1-9X%hIony<{FvI<I%N@l1*ccHAPv2$fTx~$U=e4o@kddh05WZ3&Nx*DWo=p@j=}5ad-36g#EgSDlAdo)MGV3l|`(gO?f>t(q9%HQO!_2QMlB(MQ)6hKW@Hds24U+chZ&}c_E>OHsoHFR8&&GkoO7?a`F}`Xj)g{2x$WltcMWV2GyHjC=l96YsWV_G)tS8g!gr6bwR{6T&HjhRXBkfhy36BK^FgQCQeEJt{@2cBED6sDh-s%;DSB~MV-)Jb`nV={tGh;V&8P`#A6k?b0o&BixqvEyq4h6=9b>>5-gvGIrkcpt-(cXIN7{eQy$o^)s~I1E%9w@b-O+}X4HF6YZ|d&E@RBinW>9urD|IjB&<!|D1YTpY6DTPclu?bjuP#B<DCdpMf-sGIA=INhA@vA(yR%V;=uw)M<WuZ-nPOCLvMlVddmZsM2eh{1jtnfmv4E<3zh<fP*vNak_sygL~^rHzWadr;-I4MRm!zUNr&-(02<X=AQ1<4hrEOxIUMF+F)FgeNHs~T-+rv(N3U|CqN{oVmuZiuR$hFbk(_6z<?#{g&7t5bL8q^H>?6+&)SzBN5kRLkkOP^B2{O7bKh=o&`R_pAA6~3BV}@#K-2i6aMCLk9nAZP@f2Ehp7u2@Cmy1vO<6AaW@lPmA4|aD$va0jBgjDBEz;b%g)<ycY&TlTO<A21@wQo98*RR@x!hJ_vG+xSo5q5=fe&?5oqF`KfBln-J^@((<OebkK-*nn?8~=xkRn7Th;Dd49t7`O?OvN(phSB?jL`BWw#~N#k^!eqw<@2YC$7u@5F<uCYYK4v`YxRfkcRjgx*$1M*LER3X7=2~qVETQt1v>M|<2Llxagji*_}(5H#?6xEYvJz;rl-lL<?$AgjA^VYl}cn5t1XZ^#uTJbSJjmi6=XD1%2f3-v%8~y((2Ml@U@q6W%0|s6|c;}b#KkP$9K!!HUB5RdULrV0xBxyD|~WST2A<P!%`tb5k)aCK8;PAxg1&*h*=IT_n}0C+xWQyr%oyxryp%Xbe$J)AlvUyg$4qsh^q6MnqU-~>6}S3&B$gk6c3z(zpZs*LKa35g_5FTfT9WaJktV!LZT${Odup$CWpto1?w>C9FX&|UZYRQvnD2Jf{H09goQw;6(VKJsuG~SaJ|pH|G7bdrm%>5%&B0es30XJsw6wZ`ff;ya+HK*@BdlWs&?Kuox9)nh7JK~kIy-t{dL~r86wgbcymMy{cnc6RWzQYT_$CykRlnVC?KFx3NZb!*6#fNx8BY7teBsVr(q`EVXw<BI0}B@K=s3)E(n_fcNCh2ZBqpxz<*Sn?zyZ8!Xx68SPU`*!}p83k9bxfQb8pu#H6tRSPr|u@uHzQZKYyHDk>l<&x(BKhYnt{`D|G-_U}^5diAM`Jy}pt6;AB~%2XoAvMtery;U;zMX8id+b@k|Q1TkU;|V6C76b*ia%>V5p(KpOOESU$k|+VsJ~OUfWhdGJj0Jc0-=kF(_<Li3dcwhoqZt8C+KW6|UEzcS5R@e}(uMLp+g_}YW#?{Vnka@VSSQ6fl#2{PRPX0-wWr5D`25~Y1M1`}MMX1C{mRabsv_XT>#J}=`gMs$*2e@0UR%rRRi!+YT=eZwl`Ymd14Rf`S@f)ddCa?M>1oD7s=P&p+3?LODG?as%+g>!(vy^<%MSadw9yb$eiPx<u-7u?y2*)@u~Ae;KF_Vct){e}ty2W!X+<Pa4oubijU)!D1!P~p>HQ&QEvC6SJl#^VWC>uc7yWLIE2M!qiEhJHs+;Z?HWCt5%@1gy(ItD_#fjT^R8w=3=4Oryho3F>!Z+csmpR=1DtAqrt*-ik*)q~~yTWg^Aa;p}WTDqrj<7OU@nuhPc_{3}sx&PUS8_OnKs3P=6ABPB5l~GJ_LB-~qNt>#`QNeDmH-PNL{pOke^?poVNv$H;}hKe9I;1OmQ~^N%zfYAo_eN^b^fnh_BNRc8#;l8gkLTMpDHf3DvN^1h=63F1&aqZvvwNSWd0m@cX0b*(>37UyJ+XML|S}RII)^mvT`7q7IA2cTirPjTa(S&_{#2Yt&ddRz~+lAZ=O>$6jd79OlCODcIla_Vi=a#1MTb0)&u9WKI6Vi'
  b'RshA#+&(&#I%X;{9Z(9IYAV8^P@^SO78NPto%P}Dk6?Bxqb2@!L(OV~ZAJ0R+_bL1gk4VP#te5h!kVIsbZ#OEclj<|Wg)7HPzO4?OUFI=JMV*AP=DWAi!^9tRfRa^9n-DDf}Y#F%${jhNyH#lC<+3mdBZ(-3^ls(ut-7XY&jW#R~0?xLlLt|+mjR}x|9#|%;M)PgQI{fB5iW$@I*x{<JFRkL>q_DlpRQz2vplDD$F=p#A*y%LuUIgInI4q(${VA1|p&rlvRzgl?$&EzIQ|T-C$6!)z78mdK+oB>GbKVEeYkHid?%+y7K17cxrlN>8uLWB;JJcXd(CNpMtvlZTO+&zv~dW?`CFs+0!m{9XC(sy$&i-)@B6sg+Y8KJ)m)u6%|LyduqFqJR4>iB}A%9maPm`5S19D1Pa8FCD~=wNoO|NaI*vm^c4>foEHt-38KKO97WA+S2C9(WQ7QbM<^yJg~gF&#V|n+>-{@}u>)crFY94J1j_<I)sJ5rjS90M0T$f55$5*})h?OoLK1}S53ET889TBht<|Gtmw;j@UQ?vfNiF2GfeM25QVvPYy5~;gi-=s_bG1A@7{bIR5KtJ!MT|H`K;TGWI56Z=RZvOg$~N?eZgg4V=5jsuiA;>7QH4x^xuq11MVX1beN;j2ZjLzSnO7&Ko^N&vU@m4VZsWITT4QzhL{yE@z@~xOi*npX?kuwqAyp+p$mX&@vso%#<lgmkn4=Mn^}S^@CyOUyn;5deo{-tvYkQ1C+tZ`L*I0DgR%tw^&+_qJ;pwVBy=3@x9AH<NxIz%ezrU^TrQE^Uik6qsWttswlBOuCi$5G?_^`<>uX)XBkGm({MhJV8VO*-36ox4`21ueopv6Apbfx{pwPIMSh{aa4L}Cc2q9QR-hprynM`w<uG#aYaV3ftLy)tGRXYlWihe#OGmI`fh%wbHSMd4!^J3>(w3LUet#5#C@Yv#jR)_iKnA_(i4V-%UQM^<wRFU6Oj@tsI^nne@`X7*9(E?ZucGi6~nyw0AWtm#!+L*)Cxw|U!!2zJ_}T-hT+p;~6{La<uNGK;ETpS!=U<C1dO<9D@eSDsI<*)w$iHI)pQOZf<@A<`_@>nQYrIHB1wl>nMTpnW6?_i47K^{eQr$j_g@$0}IN)t~W$ATzD9UeQO~b&B&?9H#f8c@3nnV9n60B70R$^K>)!&1d73MoK8h>BFtPVXLC$GL54un2JAzLFL$b(sJm~r*ir+AR@F6-sOS|cq3wcOaWu9_outdy6zHDd{yLiH!A5ZwCGBCWL4}j$1IK)i}iz<4!TJvm^x^-!FqiQKWxEJBh2*;MezR{bSo)Rs&rzZHOoQn9l@>C_U!Mymmt%ke@92}Go|i*D5eq=i;stx$$5t|7rd34O&RfjI*^_CXz3+Inbrq|zGXU__J?ZoX0`BGmiGhl^)CeR7DG_154D+H>#4!h>|I;}(7aSJdE4jTHtj57a?DC&MmQ&b=f<@s5_QqtzB5D}E^7ZBnzxby$s!Y&mVR9MdoIHc5_}!~+33@>S2=*yQQfdlyWAcRu8O9k56(zXy6u<OxmUK_Xp*Fw?W!ba<tArR`}*vQ-a`V4)wvm}dIlmQHDIOyilGK5DB?ArmjH7UY#}f#P?CO3MH*oRm{0^9WT4_R?v^T|#%=qzVs~2<uHM~c#}(S7(rULovo-m$9uSk|l2!q+9o3^DFWlrqK-R_*w=hE?3@b@72x17ryL5#>$ICu1uUdhN)KGm{Eg?dr6G&1~Fi{Xx6Gc%nRZ&4+y22%e7^glH<HwDfR#i<h91%sEYX>*BeA1mO$;dIh%ajS@EGyeO)!Qc65keI;t09OK<7OPY7%4QIPN&PlRIXWI-W%j?=Q++}-o3m!#KT=|sJ9tv&uW7eEV~P$wMA4rWFtO4pNl+q)#|)P3>8sgF-sbZSkVx~)RRP1r4dCEC%=5r!BuetcWfjp@7?RP-vPi!ubq59&Q?Y!{BuvgMjg0sZ%b^VDHK#eD^C^ghdsrpwZ;aND1h(--6G)10(L{^@q&4BKXT#k3~6LaVu&e{YZX%vf8(}5W8`r;-%R)O$}ZTtDxbcrHYW56MRa<6c-8WGLaPKua@14Ufjps6O8O>P`nPxw@!lQj;5h_R0~ACb54OuN^Ji=L*G4?^rz@&$@b%psIGARSPc4xjooY~;wek79+tS#~Lun=3fTAsWPr>-U`N%U=RS)xSVg^72GaDF~AyOAS=!nHnSbWN7wRO|k8Sm$eSARorgSu#!uotzZw%E>%vgp5RAZ{449xkZ7MksfOC3+Skx7T^W8ILZ~JIC7TowD?G<-6KWq-PP|A024p{mK12q5erc51MeE=wni$p(QyCG+Ce!TzFiS5E52<edx&WN9F{QL!Ti63yYO?FhaBb9*5$B78)d`zRJM58Ozr_+Q*kkj1(M3k95x{=CIY9?*iiPpFvv?8wIBCh6V(RP)b0%-xic?HQBtrCl0`<fA`M%{7htfx~*b@onKBv)6Hh6dVc)oZ0Rw6)S24)Ie$>3q$V@{q5jACikeC{|CMoC8e)j~JnH4AmHa3`yO$0gCPdAOqRlyG=-{(5Bl!AW=bJMA%ZDW(2_6U-bOoi;1Vb+eut${FkGqDz2J2bR$%v{Tvi$x(53$J&s{@e4uyoIWBS{wJZCwBAg^V=uZ0P*{K5RZ}TbN+f{I;gEAEbeMh8*|F{I7^%)s>m=0oeTYFpGM5l3Jyi$ozB9gL$HKh9D_dl*MOhy=yingoBo0)jW@j``8pf$c^cIZ&G~^|JDe>VV74RU-jr{3hKlSVIP+g>7(I3eLoZ~MegH^gc?xEZpgb2&m3F8S>nsA>W7zni(=w75Cj6r6pccX5~1ydjv}aHilBJl2*BGUD+w28b2B~Prw)(CeY=6azBA+7*KN-)fBxuv_u}3!zs1V|TJrWFm?PoZfnI`_1rB~Zv~zz7&>`HMVe)#K+~ck}>FvqHu7^N|<Pm@O{B$!~z&+vfuAO6ola`6^l#C-p1Vf2U*{)+t7BX78!h6%#`tkr*Xa(<iWxszCMfyC&MN|bptSllT$tJHnagSjdXkz+rKNh^+q-fobIrGdSoME14o7&jR4hwC8K5#*1&T1e|PF`JsO*c1j@$|RY^3uhgFm>R*hV{tc<HIrVksyLdA%s$kygixSr)I!`T-$o<?OJ#`e-5<T;qPvpwnGF!vY{z2vdqZ%YRZN>8*t8CgnP!1uP2Lwig4f*hP<&Io^>sL(jaQALWJx~OnCNvVfuE?)eeCJt6x7{{MWyd_OQxkCM0XPI9h(h$<07|O}3j$N`oWXR1G@TV+^-K>ft{AIf_1SB<&Ph!?eaM6;Ykw{RbZW8|J6Or1xg~<qyvM0mC-NhnO4+reFkuG!O-eAda3zr$zI>p43mV)!2FUYu2qQBfO|MsDcRwA>hEQS7cB<yO+cFeA?qv7vinJ&T(qx1hW;M0RZHtMl>0aDN~`0i(2>?j#`4G`jfn!Bq~G$P-lK{o_c%Is`P_b7OG}*2G`XjxVH5Chz91WufvA~aX>#1!t!Cpg3JmoZh^LJ*jA_(WP5c9LEV{V8mnpRQa$K{+Ql{0qkQ_c-h3+M)xmWMmEvONKQ-%_DX>F>wnYA3=ChJb9Is8ZYPC#V?^96F>($W+9A;lW`7gaYvXZVVNuloMfozxWNVnSY9SrX7`E%%t7Kk^Ye3|0T1}hNFlUPhOC|t2D!bl7XDLo<DPWa0V=ASoH5Hw><&SpPM;-Kc=pVipCwNOO!TYcW%(@_=`49gs85xc<ncg_-4XUYX$nPfT5D1M8#w9#h4#Vb484m`X|eAr~gwKT<hO!U~5wy7XRG{lbb$!l){WoL#tLofmA_>pi+ILZiuWMet$a=6dc>iKX-yYygFOw%K8;rMjtt*79Y^_S!>tjp}merD&W6XAp>ND>M@wr9t8t4DwL<=k72BtvmrD3*hw%PETif)$7mL1F{vn3suuPSh4dFxIA()-W=qL`)HhSXjYPiWP-k(^~bJ$-44r@k;x*P_w5mXNx=#1@XWDWQ!7bEakdE9eN}hjZzW?2fV=_Yv8AjtIpr4@MAZIZ(cXZ;@Mh@8)aC#^YCVdCwuJBcfR$kV!;tW772xgN|~N1a?+=dcN2(J(^xAJT7^LS>VkD*!Cg)>?(1D0=M+9KYi=7V!^0$<Ah^W}tTcGO9U8K*=B(}0v^Cxs8Et!Eo-ETM&YFr2??-erm^ZeZ>Eaf@Dlr`@X<?3zrS)YTRo?gC7+*bKt>HdBX)wiGTTBw4HBF|~@cVcnfEnD72pLxM11|d4dINj6Eztv7OxY~t53Yk|tWf>-a$mdH(|M64l&1o&g^i0dkODR!UC<ni<B1m;8{Y3hM~fmpr{{@cqOv10*duKu9~p+T$MfEG<eWaz?0zbuD^6cg)rsLEl}wFA$mnoMAlrOBn?Ry7huMiD6cOYY)s{D*sF?E72Z$WtO#;}JtmD3d=_{Ly_jd3@o{rCV2t2iV6OMdj9eSYTTIYDb6JgVf^XG6Tgm}g85pw7A6W&>QYZY!A0NM9i#9qQgEJaANMJ&Q+^aP5ukq3>&$QB@;Zm>Y!;l{N}s#*ywqLl}Er$@gYeCh{<bt)yZ#l(Di?Ur6_*dpVU$&}}7);RYS9(#S`mr&eB`pBBe5q~_+voD@hLOz4!ZHJPGih!u3Ds-DxMWB%Sc9_X36l)<+25!S@&+bmTH%;R;lR=sKdgO6w1LbKp2V5y7zak@@a{%(muNSnNTrCq<ubZDKA@ql{q1l8nViznX3<y*zln!QBCnTkLfMIU6yJj0|(aR+ZFgdq1tu`ReM&<zfl}*%u08qmbe6TMe-rP09>kN?1R}|}XxNH|Xq>_6}2Q`dnM@i)6laLNk5eCAfEhO^{C88rCpu%D$GCi=Vu%pxojhJ8*T){(UuXr6G{X%2Z;DA#}<P_uQn}(ZK^}6a>l4@*Oia3u9D7>GZj&iI!QXMx)Ma16QNrZTJQI;ie%Z$ZB%j4^~d(+D(^pn4iv~$&XAc}zvVYG5C7n?QB0x8quQ@er*;43%|c;7a+DAt5nU?NzC0;QZr*~wvXv8awlHG|h3>xU{Z&5U8rCIi>B+`)tysPUE8NHW%oWTpsy-R1b+wd&??n0{|{D%p-HQZKZ`SyEi$W~*M(VmU!%SX{WkOLqf(3QKcCNpWPcIJI3Cgx*Pk@qBonEK}pz(?*tqJf!k|EPgCMwz4w_jv{0-f)ZgQh~k8TiwQU?kirupI1*zqgsv#IB(p+FIWjIvio&z+zRa6AG>Qy4?|5J$F#7Yl!39-A60kZv{CVeN6b~$-sw#yA1Thd4&GW;967>K%_wYV_FFjGJf<In-zP)5J`pTG!F@TE&sbKU`-)28wIX3k^Y1o6?LvA>kKvyCnoSD$wguC8a`~dfTYdFv;QMr?Iq3z?>U7dNR<nA*D+egw*2(cI<sUhlK5^0z`%vLuPw|b5nE)k!3y=jKoq>2Q_8_Gag##fer+F3f>JLU?+26GU9EhP?5Azp}e0mQ(Nl~!{*cjeC@LSu2e(Pt^+hQw6Wyo{YqiYYaWAa`?&K~-c^giMqaB@8J+6H`J^?qD>?6v<6iXLPG9SX|EBP%g8Xi<rM0<a^UL5|QLl8IA=_6ttk3&CqI{k;w^)M5QtefU^}S43Kgh%nZy%VH~nkB{DL|8brxjT&p3;s#+*oSc+9C49KvvIU&5nGF0v|DeA&1j0hw`WS9z4GP4$estobfi<wMOpB>6Cr)U>fXt2eQ(Mge#y-wbtc?q!OCtp|`gGz?6C`>{MLbCFZD*)m{iHwHpE8>rK;j66Um~L3_C8$HTR#e#0g>ARC!^;hf;VMxc?j|Xf=DQSf!*$vwIm6DkTB(_$BNVZxd0)R>8Z^%~wu#<gDF$}vQzS0zxl9mKOqxM5)CKCDy}Nnb>gI~+g~8OIZiEuVkoumq!xq|hmo6UdCpqsE)r$6Ykbwan_z$@SzyvZf#JmvR=95PD7v+I^eM9I^UtfQGJ9}wg37M5Ll8AAr1Fhj%#>9*H*l<jqS2k`-+Iew7{k-wKqb!Hy+dg>&xdcYC?cV0(>y-5W2Oj&IO@`;9ABV-7GRSsA%2?xg1D&ZY2Ed{<c<Yhkm3bR~91b6%r$)v%dS)c4N|dev78^)NeJREz`5E?)e?|$ot?^U_o!_pE!>*(fm49fpNg(?BfzrQje+(*5OJ??XVj#;G1SIC$Y2i@f9ijN<qkTV}jhW8(!{*H-TRh#%bCNT$0xi7(!5r?yYYT`dv_OK)BbY>&EhTDjn65}lwfUc7-YODY*caAcSarQPj6S&72$Hc^gi5PR7PTcPRQc{mnELaqP69+Uilcn<4w!8Z40%X>D-6|;{7*s%?T2hwqspX1iks_f87*wG`grvVtSs@A>F$$aN#@&SLG5a^zTNzC^>Vm-8_G0D!9+15lnuqmdX!nU)QGP5A~?UQpEWW&#74X>#%Qzk3KE8J<ud`plEsz*zn6$|qC@Za_-XvrH3fTvxecj8%x%*|C}=36+*cqrcWiPToT`g(($b?zXrn3=pd<*0$7$5fK;ClBKsn3}5CBs$l3>;pRvDH<5ke^)etxuSPG%KNG=+DYxKxQqRRsz1G96)2Rd-EghNPMANvH{EW?g8eR+Yh$vM7in33u@qr-qI3tx-poj7((_V5?aNM*g;IU5Ci+QhZBE&54a(SVN40;p<}&q2Xj;GZHN$)}lzZ&TS44D|-+yTLhK_khXPg=}7^Iz^Hv4y31=iw*Bi)x_EeD6=%UcXTt!J2qeH9(6Jij+0djQi8iC(`*m9Nfo2PDp84(3w<M}_!`Z|7L$Rr~;{C)BNycW*=cDd_F*v`(JC8hpe4!70UI&&A^Lda7E)WdN_9?261I}zLUM-HXe#JoS;666@Ge>LMK$9Fv0-sM0z0rt*Eg;+vT=S5S;#HUnmr0WO!pYW_9_dn~8IGzU!|8o)7?X80@Ojr&$dNZ~<aGB(IFV;}e#WRa$io)!R3r!?i(FxFd0}GEL-?}1-h@5j#*a{7b7vwLqG2*Gh@@>aMhF9;)y45=vM_a(3?4ZknIv}Q4vPqxPb6M%i0eFYU9L>Zo31#p+8t(!qA4StXt@hKOhxY@%tT=Fmrvi~uPS3<-rHSf|5?^^bDt61k8#cWR^N>AZ#@d}UG>+SXmxIKH(1<d!ZFzwyh-9@TZ=%UgILxmYW_EU@qSPn=FY@cIzw}OwjOr?5-Ighl-wP6dmCRDfM0`vBzJdVe*n>Avd(qKci>A{J^?tqIn>Mf$#w3oHC)rboEkzR8u15vnvaTF$%Z(95WEZFHWgK51ZM((bS(VhILzMiEe(hYFn3V(#h{%G>{QK8geZ{uRmiMw2x_r7T*gDzn7H2q#N){p<UBVSWZc=o2?b>Z4q|tyJF95%Pu3nq^#UQtv6!%ZTMmLuz(&ezVP}0C6*I{Y4pJ0qhclii2bx{hD$AZqII5B=f;y}MplWGUGgQOXRfVS&cQ;k2bvi-L@-J_ev+HegKPuR8SelQJtX878(i)B*HpmVoMf-hltO+*DxdgB*Nn%zZr9OCV_oPR~SI<qxB&bU=GrJ(E%<`N<f;EvD&snrf+(5@DVl`+QI=i@jxx^m+yH9pLH9tSso)5WU`%Rd%F)_*7o1Lq#?a(wn?*Nu1fP&0v0mjz!x(`w}X{Z9sU6o{dX#Q(7lxOtfc;|h(V_Fv0nl+5n?5r*_;D;a2*~5HJ{it@-w!*3fWf312#}8Y>y2)<6W0{m69cDAavVIgC=0`i7wASz%s`A^rHl`J*EODZS4xyF{Bc8L)=C`cXDv0bxXsmYbM&NQqWSEpnqKK%I3glEQk&7gXB3QI2QJmvmP6&)$+QKNLMNXnqipBF1K@)dABA)tN-=}qzKL3r=p0A4HQFkAXIC+us!mK{hEraP?P1tt1C+<1Xym3EBAq7GZT9w_Dxe3QrV!RbaTya2D6a+{rDk4P&DkzAZmpP^b%x)zJP*qex^#WvrFx3f2v{QV<qh;SmtH+DN3K4rsv0^YrUretS>h+q6q{REn1VR5Lm5QULqZ>uLva%v6>j;eJCa9l*KDHMgg~@78M;yzow;F<quX|TD;YC!^+~xV6m8M?UZ*FksFyhNBAIYP4Abfbj<1%2|0N!20JS1WsGm^xCF+~?`orA?cTfRix?su4R^kqc3!wtD??j+p7RuIZ=JXj@&t4R+mgh6O7LDPsUOZbxoNNehbFgDIvR@!Y_0hHAh=M6QsGFXa<N@)s0sHUhWXk9SKs3=OL8cHakD5jEyrJ^Q=idu-0t1!kYV48?#XqqDAnI#c46f_Y*B_zfDy4{ALii^oB*N>3wIYsAYb9uT}RTb)u40f$iF)B^$n%9RM9TNA8o5xY6n&yU*Ns>KxE=$jSIj-&l_jNvIA;~W4A>poI{0^{WrL_cinfBA<ZI6~`=>F-Od-eC4QSLt~R;~5>@rJgP_oERHw_a&TU24npyuFs3rV)RS)Ane?8zTHFw4%S37G-9s`E7A?>ss4SGiB4O2QvR>U*g21@J|iv0CpoT8vfOc^I`aL76^h0BxGR^D5OzMh!yGcuGv}Fy5;jumwnkWG8^Z5GYr7e6vQDM$0(DWz=*3u5FH`gw-t@48u>Em<jS5veiER8MCXEkTXl)nJ$c98wdkIIpFP{h=}~K<(#coHMyyq8iaaJc#DsSmv|vg?-2BD2-Qtbc_gdV;k&pOan+udAf=DlW=f?upwyfhBd17E>`+>~<rz&XRvnwHcTs+@N3rw0EDTh&*0>lzPFPy5z4_nTGC+m9VsRVS9b8LC~l~lwA*ufzXM37jFF@lvbltDoAoEzt7&N|(c2!GN_UfJ?yT_nigd`R|r{SzQf2?wKv{x{Eo2H4qFNMOLP5H$vF9ES*Lp=zn2DR7Y4VS*?YPH*2Ps3bmG$cz_Ft%AbUprngXCYc~lC|pbU==blLTtbh0jaXqtQOB-BzPrFodkOZAOKB_@h-pw3MT3x`SZ|q<#X^?+WZG?)2`Rg)O7iz!JTYdaSXhMxDAV5JUdGkm$k^ZY_)Z`J>B0%Z>Je#8=4;%$)@jx2Hxc-K<D4SDRK?!P0)c{|#&IzwF<{c^!MI#%EH`a+Hf79NS((dH=jqMFIq@CL)ToLoYSkDi1%J%~vMf?8IL!%)F-9t8_-^l38)XuLA+4e#jS;0V*|4VipTC|7{N^b0Xv}hy@%MqDK|tLpFN`oyh7~P~il8m)XQ2i{^Zgr*Zb}X@I1ksJ(D`tPN{@mIV&bqnN+7H~QpO6wF}h;}EtWdG*2H9pgdM?S0Fp*(MNKxn?1ax)Z*P%%xr!`ENd!l_Kudjr^M?(BJ)LP}WDTqFmUe(xUi2s%i0W{_bJDIZWESjcH{<+%U=G^;d|DkKvbs(;R?}BbI~voA;&XOj<Hw8v=!}ad@-KSz=U2{2eoqpboN9n{&g0Nn_npH1JxzBSR;UtG<tRqvinROUHouPSUgubm!*2}q_<kw*%InX0CrpR0#eg2|Nl*jiqGh>Y8683tn+8IK3KW7pN@P(&D_)3IHrZ46m;sOmV}N9>3I}jxJ?;b4uT>$tK&&Rv<0LUAKG4#6XHK1@4tm5gL3uBz3PCnX6xk5uP|$(06l7!}LKGA<jovvZP^wUXPytFMDpHCxss$*83IRxgNKzF-l}J#%NP2~KT%P3aeSaIWeDizOK@s6Rw9Z{ix8}--K(dt%l4w+~G^#Y~IWJK_@(xO8@@8C`eo6*S3LZk4CH0=k+t~&X(L$e+p_g8<dX?mWP=zCqB_JmL;q~!kXx*|@_{4LQA*u6kGl(lu<@b7?2T09iMiy0Ep6!Oe<$s~C*Y7*mX?S*i_v>#9#41IP8;O}>W1gupauKwWRtp7zGw;a#-@rfcg#K;^wmxr9)Q`9;gP){>EhL>j&d$p=ze}VDWvguqZO-4Ciz-@L*BSHn`e)lcAGfAYp5@rHJJ&bmF#KdHb#GpCT-a7(wgO73)lqA;SltlDS-!DgzCNt=-tM;5f>v>}fgk{b77|A%PthXU=un65A|H#rd!bt9UsKuy+b3vLCU@f|nLT(YSXA42ivFjN(O0ZfBn*ax6S)IOQ@MEsQ?N9JDOE}yphu8wJc5yV2Fb8&sj*C0ESm4K<Fv%ReIKE$>dnMZF&%9=PJB0rRGJG?L4-`q2azD3UMtPpAm|8f;0LnvSDcDK1S?~R^L}>Bh#-mstkieqcOEoaeWNGR2BHaz`5QAR&aUgF*qFo{AKCO}EB4QXFjPfJp@-*M@ww;*E1<FyA68uTy=vJ}^_%OO3dEaiTwhGh+S4<Czm#G8Q?Y`|m8bV9M4!4Tskl~4pX)%-UP_hz+i#74;*5=;UL%!3Wp|m8wHQdkf5vF(FdHcUd}3z30(K{nY@x7@txE(T$ON>u_An5*s(97c+cFt17R-+ljg6*+*Zkj?W~X1^%cu(JB)Z61|D9bW(7Bl77vl=B=7M(qI!{#ZcLImW|DV<6D)4w<Ya`_w@9(wa+Wj8Jy??X#;t^FDG8Y!06<<u<m$m41Uat_oS>@Fi(pzv|=2n2OcFLh(w%*yd)s$GQVpg};dc*Il*{;+$D-GI<t?6K*WRY^r#>B=dUna%kA{w&E-vPvvEPR(AR*RLvv+}%2Sl%1F6|Gg2V3~R3wQ8-gp8lvZ=Gjv^YPfLRv!;1MvumkD1}kNXBFlQ|MWTfq&Ll9g8p5^HImFH`nW5xhnOVMG<HubPE{1m!k%>kyUwM8gWmme>c`Uv*K{TNPj}v`d90EuIMjkNI*Ga69hSWoM^T>GH^}|!YBecXEfhvIgBW5K}AA6TsY&ph~%p9akr0S{$D3&PfRE<;%09bwQnFzXMvaOPdErCEhvS5~xYTPmUg9%=-GFl-*^AyIArGM!e*^~u_4HOkQGAx0d&SWR~x!oBmALm*milB(1E79|RACz?ubaYg}FW1e(YLB=$XWRq4U@Fa_R=Vo-Rw^Q!R2{0VNf%l;le;dgRZ84IkW}xO;7ql|<&nk-36d&K5)Y+LTLxycEL*(5I$<gr+_!o^^P^~OlB*@UEh|~w+0w|wCT$f@Y<7htA~8F5j<$-9q)5b+?UuUPwo%tuCA#*mVy`=!r%NW876S)6>j5ycyuK|t2G|z$h6^W+b-Puzk9B*|Ls-yp9!O4`%!Mp>)@E7V-6^3-QPUNVT5RS}M2(c7Jh!=AgPh$aR8B|%oH{h4Vss-IVFXzC+L+*x95A3dR2XBYY0_d`y9>KNQ3(Nz3CXb7hi!)4P~>6K3Ei+;9P<o}1iB(Tox+6pwH93@p(s{$Dqy;l(o>r4(R4`08+U2C8)d=jB^PHPYN{r5ii~DL+_ocutHyP^c6iN1INmom1t<MG#{Bm-+M##XGbqODsIEy#P?}VmOj#MIg%x=xQ^D@4Q1t*|5q?IcLOZJE6wokLS(bTp1|UNSN18cVXEh-Xvq`;7G9c}vX<xrDtG0<V4>xi78tYRrvF?{yYI97IxO7kfk!_VeBKZgzrUFb(lUB*MYpN2=WHXL0MqnsmumR(y%exAV(P*6lRgk>L2i$NHOHp$6<yq9B*yw8;3?C&+ZKf9E=4i(CDQ9}jMsk56T((o8!DVlD?PyezMmpwUtBrq_yQCd()N)fqty6B?i>qJ%xrC_aPJiy+8iw7FgmhNG#T|7E@9U1<gEw{`%3LqV;1%d@<H>MMg}a1Au3pOtA$LaJX5ia$64SOt6{aHT<Vw{RE6Ma4Gj_DwbshIA7F!_!YPDAOV49*_UlkHD-3Jz`63jc7)yR$YaQW(remA^`hi?gk0&<DK1s|yzQ5pp(P^Ah03J^8{T|2&7ow<R7C73CcqWrtxe8;&B?;~}IkH_f{yMtUool#Y@r%tqXJxc9M0!?)BHisrcahGoerBx+V<W#|=g^}w?q^-5dPlC0;pzNgcGFeCAIr!w<$mlqVk}lmdFVk@)Y<U7`3fWL`EM9#%wOchxrO4{ivB@e8f!e9>6ME%$F0&STWa*mGwxze4Ay9?atEoG|Y_Zrx<5@0M)in@jr-r(!-9fIM=Nxlsvd2$eG@z)$VXGiwpfHq$B~S}OJw<q2w8@|k@I`IZ?bU6zscaJzUChGrsP7!v0lAI3?UPw>J74c0Z-*Zi#l7zYoyc|!l?!?wD6+CmZeH|xt<jm@w40Fjhnsb;cKcM7Ju+1lU7;!peYu&B1ngKDI^7K>-+nrQ-$#Au3X`@3garw;IC`sk^PLB&@<4oogV6w+D72_)Dj6Z0>hFm46ckdF&=|RAooB{)!THvF96Kj<Z%+58YT6z*=E^-^PrSHa6VDro%&!|gWqQe5xL6_GCUjWU^v=0vCCoShXu4_UJLTtE=AF`v#zIyN_@$PTdGj^KL{`Tgw%)^#4sIh|b3)^vxanKuL5Y&7?nA98IZO&u<{}$lsxV`y8(<UHsRD0KgJl^))IqXmi*m!R@ZrtE^(R<tUgU%)w18$}Ya<Y#!=x7~yJ(VS-CZ5CFWQpY*Iq8pn=TU*B4IX|xZ8H6u-o9;<?8ROqWVMKn9|1TE;*nEqNoz8rj#ifC|X2m5{0)6&b#lsL@#i~FIo7`(Y_fs!mBQHHY^@m8W4iT6pICm*6w?G%>Zt*rSkYWvTaecynq;#bE8`~cXKj8J4h)77?vWM282Y36sNBH@;LUYuhqC32?~=PQyU?Wfh2{MQpwHTbgj++^B<5KEXgDhw_RJgl_2GNMUv3PBW^&}#DuAMcPmcW*m{}?Xqc4UOBauw^}sr_?(FUx&AUmUZrw<`<yBSGV8)XQ>DF!&h=e2;wUW0qh6uzSS!$xp^=4zr7hxx85lESC8J3h!ntVKYy_nuz3TZ4vRth%epIr5z*^Ru$K-Z0%#Ay~rT0YTD60sRo4uwUs-ZpBxW9u%>46&ct3d|PlMpr{!sa<nsxh>Mls)z~<W%9=Z6$2V{8Q)qZO3t*R^Q`2Ck`kXA4NP@9XSzGon!!zp0^50*?Kug{vZAi082p2*u46cUW?{9xq^Hig&Kx+n_Hr54)}@41O(X+UF_B`$sZf~>0&hqQHP>#=W;^W85O(v&XaxS;6t^g(`hMe5kgCC{iK0Iu`3IhHF63;hnY*hi^1fZ1+jq&h$VUv;PCBz!IzopET0vw6G-}DFuzu{@4K>#)P$G`n>EDU4&mh*kRmAOO*`e0g_x54+Zo8x$L#Q}Z6jg0}l<}^ivr>+F=eJSj_b6tL#dVq-7R|Lq2I<MS<G!%a?rNl~uZh(pBv)7n#DMEAG+HOf?#`{8yf2vjdg$n^VrL_vT8*?`vnji2Un7VcO38Uy$7>KbbFJo<t?akttw$GfD9<g*JCaIzw(l)tazh%yLjSeDx+otQ0BJmd#;)nvTkSClkbg!T=gJ>Ck;lq>bZ|*FQ$jv-Q|me!uAa&?qqjc~Gqfj*j2hyN*Wo^Ij)bTzT8>Qj47yfns1j&u$+p#Zy5d8c#hYX=5xS0c=6BvETB0EY7}kjD!opHalT)XV^R33REpm4gPu3mJ7ZG{ly2FtsJCX*DeidEBZ!lUy7CjE2z^14v_vG8kIFPC;FfplS3#M)(G}(A$d31z*>AGDRrIWaMmIbVj+K5-Ok~)sn79m>({Bb4OhABN!k{FE6&{_$Z9-%ge+X7*0BX_s<aH@PWtR=6e;fY(Gx4d>2vMi-69K+u!S$#UW;JzkL99#`hELM7<+h_F;bU$rfop8^6>w5p0rsJbVwP9le?9;}78pL%;#>(T;6*~RXT5Cic%8>1l-F!wOxRO!V?(U5hKAk2pXEJiJW@V(kUaZYR5)DDBhlQ$73$kRfUjA7*E(gSVRC`=hQPMh57>^Jbs5ca39`l;uhadG$n0RlBHh}-1{NxNt7p8x&jW0l}aC6@yLx~Iz_*_=5JCoIwILkn2g6SUBdRuJbqlh&e#yy^|iDksM>Ds8DSrR<C3rA}w`((c}VZ`;&BgxAxDD!&FE3F=K8F{TEGO4P>RdkQ%>}$@n&)phkflkO9B~WaKBv0pdMXn*X+onuRGatXE!*H#sI&+*TRzis?TS|(xhuaUPX_{y0g?NCVK73<aiQr`CU1r#v^C_s9G_^%Gg(OG?U%A?pDobhO%Xh~3%HBft9rsRVZpn&*^~xM%nnf040;Gt@23A;LS6b5I74g4~&4@F-T;e8w!?9O*$uZ91|EXG(NxW~%m1@xtaovb=nx)IaVs2>%UmeW++}_(Q9{-KSV-n)dnDy<h>kshxb?%i+=Z8&VR3x?3!hh>lo-(bBpyebX*x5T*$yOp#my>C;A)5$WNvyiXM?V~=yudz{8>0~Vn{4r{5d__F0r7b80)_1E2C*ew*g?qZ-{Ps|T*~c&rJ3E?=~m^!Qd`aN(AYMST=?o*#@f!CmuoYa;#ST2;gpg~Sd}pXecr_WCLXbfd*-#6s=*jA)kr+6J9I$sMloj)%ZRqsT4-q16;kQfuDej}ZRo4dDjwEL2NFvil-7&sZNf3Rc~r4zbi(yXoIw@b<9faX*#(n(%!C%4kS+)oBaPs?JH_>KHeBfACWbGT;M55OT?1t;rLxp>H%jhpd{x*uf^9@xOCnh2CJKWUobqX)PHHSG7R#HOF>{EkQF+V<xcp`9q5->tC@+_T=EC@Yo%>CT@6HEIn9h+)YBLkU2R(CoixdgwLU<^In2Xi0o=qM&iN+fRt$GRdXo(_Sj-kVxakw`Z4lGR`RD*f(!@bj7W(E!=MM>m?o#H;q2RO>&W>}P1EKai*xtqf|1i8|COyI+WZ}Q?h<p!d0dI%Q1Wy_>RV8tPJ?|8V%d{nq4D?_;SY-uh(0*aL5h{sPBJlnD+!#;G^K736;k3M)8d-K-Lrx~uiYc7ade#p&?y~n71oSR#zJjyz_(3?xVYO1fwXQ3%NM*`0R<fo1?b73MQ#6{5FI1_DR(FYnHqzzagj1*TGeQ|f!H?zaLyV!(z|DAAjNWif<%hW~-L2D3Y1`t_*o;s*}YSx!~<12mcn$3HUF=^)K5Bi<z8q`w|kaTy~u4Cwj@TSOWd}&V(sDnV#z=#$^q-q~8Jmfs=)-{Ymo5jXc5}vANq(NZm#mko@;Kk|Z8Z!dM*hM>e^gTH&KzI1Gk_@_b_6Q_`w)En~a*HUVjaLT!9&-_nggIm3i0T?H)iksF=+%|G6!KH9A(0&74s&|fU28LtP&8=@b2vS2|6<?m+)Qj>Z#Q;hOD)k|tTezXsupK47%E7?@+<job_w-%aVjgAz=$NSwP0OwcbnJ-(5wr)0~oM`J<5sd08hvS<JWnTBl>~Yefz)0`&6Svr<GNzw+mSH6DqOHBO<!HW`nt7yXxzXRvPVfWK}TC!^neoF32}SQ3hir|D>zZwFn~BK^0O|kN1L<$pI)ZGQ@DCDS@S6OJOLgf}$`}#=>@V&zjJ0+jzTCU-|7-W%7VJ3CL5k5^{sGAdsYs0u0UV{`WGJ(F9266f!i{kwJMNU5>B{UR%qm8VKpqXs1uB_WV?v<pUWECiPYv&-`RC71r&%799$QnJB1)B&5#W<Gq64FPH>H8eThHs_0qBbK?p>N{TmIIosf~El_hY6pkUK1L=gCGTK%>HhZ$ncb;6mb(Q$><ckb|()AbN+1jOxNiD;vnf&P_ClOG?Joxi6y!9-+QMpNCXe?2(QfM^b`nCp?Q^RuOnP`5V9a+Dv<eU~EqPA2PL+;&1$ITAdRV}?6xy<JFi?ODuCV4K~w<o)_k{c#mq>R~76RwC(W<k=hcX#n(Y1OueScAk_EL_C9@sqUiHk;V;DVfQGcS_=<j|s+1G{{_uqn}FH)x#os-8ksrk{tz17|aJ{X@H6>H?^6n<Ba93LN|D)YfFM2HshJDGIEa4k=kpdUoDH%Jn7iGXKJToMIEA{a;;Ci%x0PbzEZ*hGDW^!7;sLv`rH?W4C64;6ahj|Qz;CD63IYO0)Lnyuq}*!y<m!)02M?LLiygAcfl0N2$X1{BB&<&#KLGgvWmD;N{GoIp)UM4;+fu!vSMfNpE?bj>bS~1TY_xv@bV{H<+^9Zb2S13v<u4&NU|AbIEfg6p1R4Cd?{_0LNyXk&)+5NY-op_z==M$THGva@%7P~trvIaS#z4Y;~-lrV=Kf8kdXf~yzhI2RH$pVHtZ}c#9XpBt@mZ1>j_S=Tp9w1YAhS*;qZZJ!V=aLFmhZGd2bQY-%mG6=O0L*>zKJk)5UXrv$a?f51Xd3?1z$0XHYjq2$Y2;3l#K53(`Z?3fC9=TScPQ9T3RutLdA8Uxid<;Pra?O#NHY4^Ox0o;H<u*38Gvu8kx+Hwpz*(gwaiKiag<z5clCwf?{2pZYsBQ~pmU`2W8~V^B~Wy2bfUekXp{AV9K7i4^m3f=G%ex`P&Ip#2B=Bh&7tg9rLRKe!@FT1?Cv-YJler!;o&'
  b'+cVLMAN0ci;(<?VCBNw7v%UW+Pf`(LPHuqrYn$=Sf4=i(KO+P<#3sS0mZ)ohOL!>Ze0SUI<AgZJjbn5O6M@EULm)MXB$i+=&4a-p_Gf@^zH%T0TN{fDcn&|`4FJ1#rxM|@%0g@gPv40EG!V>V1{KD;2y|FxL{zPC;+sCB_>UtGNFU7KzP>mi_`_YZg}jz%J&|mQ5S8G~PB1CuQ5jQ_qA)Z(V<!Sa9p&%N@1h`%GOdw?b2!^zW;=eV9fh|&sD`@P94&TTI#Q!!`}>!L{Q8B_&G8V>fu>b)Bb1oT)~*hm%@2uv-=6&Z-06VDh;yJ?5(JGADKs`=VrYm$@nL$0@#OTo-5x%3=QdWYnJbD;#u|{Sts&LOmmAf1?H)R=vtVQ!_NQIngpuX5j-R7lUXG%y7JBb7XRNrW2!(RkjHHN)OhvZS$!vn|;bN@pQ)esfGo*73q}pbz@0iUqooa7pIx7`X5wg#(e7u3){qUwWpI5H&d)Fh1ZC7bx8pEj>&l(ndbWsSi*Kst0PiR%}d+Oj{EYr)aV`$eG$s$1}<hV$;dH2_TbrJQRUpH{#_8R&0l3zU8Y9CL$ca_rEYl4g#*F+Jtnz}e~4N$$|w9e|Z(pquK5W-yoUs!e}njR>Sfigfe=G5}4iD!uFBpo&_Vwgd-`{ZQ{?#(hQ=>oA=(beNWY3u9mE_=brOyWm)?#GKVc0o>u2+7s)e$0n-5Iste(oR{kItIjLJHu>%$c6yMD|(5`$gM;1A*ho_##0XQs{CXl6ImG&ZBmk$qZUaXFF!r-+sdepg+oFY!{;SehMybZVIX|vF<H$}y!m|>&dKLpnd23y6h_+mv$Wq?5FB-v!&x|pD)!wrFqm5CL4aMd`sGy#RazY&_!@ip;HP%Ge;>!e5$0FOS-v^nsp@wQlK?%^Nnipn2U9&-YlxJZ#|o!j=dWEDYF#>w(qfQOL*fEV<{oBDa>^4`<Q>V)zI^_Fi}%N$KL%*EO?l=v9+E5t24#vJA<MG*z|~4HY#CiINFb`mTtZfFmv+FI&T4?Y0Ov_TxlGz{@fPIB814FDYqD|zY1gR_i$(KlsqLtEWGwJfC|w7c0(+4PkY&0$QkPkYM&zg{sOIcSrqbE~@_`D0ClIU@(*Z@6<QNK73M|=(ib$v;;!%_tVUa))BAEi@Ed!H5rlbuugyQ0JW^I(`Ats_rrlZrWWZH97s3Q*2Z>k*b)lPviML^X8hpw<P-FB!Ljxho(Im<5FOs@q--ajnw(Vu<3gnj&~vru~xKoJ#H6(JNZkUBbqoJd{w&pXWYE<RagOtEScrdw`WD!Xxn#wqC8>S*3{W5(o(kV{Gkh_Mr1zBA<2&6tf4D)4p)7M`y{L7+;Oxtp>R4>^+Sg0+Tmpld12-iHUGSr7><nPju4Sy&<GamHz{jSF02_r2=^&<i<0f{shgaOubrGq|;A?65~sCBYc)FR@huremhqo&jBO=@(MQ_oupFYpctw*N4x~ncP>pSgMMxL5Ldiq{!SAa#z-HkmS~I-P$GVOu@$t&YDyS5z8>ZL)P4RD@7r$b(YCE8)3+TOEK9`v?-KjP2}EXq{x7VA()M#m8FSCA71=@d=5o^SHfLOshYzLdGX~V@(@?7Ybj%CQO@VJceAa_$4JJK#`TF&(X--PyO`y^#MUaJ0;Y`-xXeeCk_%o^%*%)!re%;e^X9{Ed&vP{taLz%sXFZ|khO|OYS)xsAfFBm%(RrF83G!t)e>Ohk{n>pB!NNbqC=L8HDuni)h^++Nx_46ntYhSeNK`NZy7k&ad8>zQX)zSH!jGMNkuenU!M6LSTb_OxwB&DhoCKr^>ICp*21I&=Q&H8Dqa=gsFoSKOt3AyXg)MSD6tNavqSNDaMDIhZFP<Gt1Y8A@d%V)9)qIcq4F)S96Eqgb(`A{VRA@|;%pQgV(|n`0_cV&y2Ybc^#i1q9XOIn{v|?YBhJRvjz}k!sdZ{BRTgpDo-Nf^Rdjo}Z@PW@!=q^FQ;?4{1l^-01}0TZhc~O(jlIp7E1~fOL5DW0w61)8e0X)dB_VqoLBtEb?^4f)h@ObC+trh<g#fe&xh;ecbekmX&X7pbMN1b}KXPCfQQm{+-U&o?L!m1HKvHo4s0eYfRuW_;J|u*Ztc#N>V4;h7i_boGe5YO-y>?}?-D=%E(n`TdQJsQPZ3kOPq+ei>cfp8G(C#v~MyXjkQd-%J$dF>FYV4^-6pGRo94&27BG(qhqzXy0^kekuN1txe=?Pba3wu2XM-DCQ33AuTF?&0V=aD;AOz3ji(vr`a2taOHH3|+mao;P?Gt|@BN#IuJcsavwR%z|Rj&hg{ghN0jP*021+(Qx0ku2t@4(cMJh;t`RM|+#4`O8xw0F?o%!MS^2?8yviMJ?KuEp0p;mrC}RS5HaP(Nnan+P-@@`0skq`79J*j2)i~@{FdEc+|A@M$1Ie;J(rdZ_SXtym{9>czUL2SRx0OS#k#;NVgo<Fx|z8exZ3PQ$DC~TFdI>QyC_c5<S^AGg_jro&ykk4ydB9Cndbo^M>vel;ia$d?!@*zDGqC;ER#Ym7BM@y}HcUC$blYgUc|v62@-oh&mN+8=0+MyCQgZ7~gli%kT$!Z?v$GIK6c`v`=jCIP_`yiF(%=e*5ozH(W`ZaQo^lHi%)eIU^3VSaL~cEFj)?z&dS*GP`(Bo1sve_dpL!06JkRSy#K<9uN@(N3KC*$<43hQ=^R!Xr{+c<HPm>LlQwFEQsi~hC4hxy1EBEM}vZz1z?7ln<C+OojzWo_?tjE37M#Yj1Wl|AogX)fcq^5!ueUUen%D?VY<AlDw&xdFElWs7>)bkcD$-AjC{Txz6w@j#PlQPoV%-#@6^uqNbQZ-bnA1LZUfZWhfGkwR1FL;o@#V>a%nLl(6f#mD_uzr@5<a6#b1R;_umxKq$qC?*vod#sM-l`d{q!vJ`8s);xm2~rnw<or{?#jzi(+K(RkuUqRwnCQ(f6qFcNYwh?|^qdLUGj8771%!hB`j>EGt={go@BsfV!?KqLZTphBMASyRfgEv!SgJ&ty4J`>6vR>G>f`Q*S848C11xcBV5suf~jFMQ?N3`B!oN9UvQ-ac&V-*`HND7Y+$NX0<rT$1J)JjWH>TDxdBson_U?qTz*>zlIt%<O8<as|j4BU$l|+)XtovXb&3a~7x&u&6u^+?yKk;rklKg_U^ds?}nSIvL=`C%i^P<`X(u-9U_>;}Y-1+|84e8em1@Nd)$>eW8;SV(@v-b1wcbZ0%S>y3Y6xM<^nC#acIVylO>pdd(j<dvCi97+^>R@^z;H??F^~@iE2|m5hjsH#wZD)q$9Kn~aR91cy_Kz<P*xN+IzM^HVoh?>D$I*18DU2rZKUwn1@7Ooc8LpAUWb#st{`y~d$VZMl)rxoZi<vho3xPHheiDTRmM7k*b*RrojSf3xHF-eM^8#(lxg^BgA7%Hk;&x5tk78)SDVh>bn4H~4EE=BQ%nZL>*D6_!-Q(9CXnVwI?p3M!0Io;GCH8W?lORWzz5p^q{wE;W3tQ1J=DOh*^vmYx$^E#=}dG?k^dsdR=IW+z*8m`M)a5zKp=LqwlE^L9q(%WYlWUl|j_V>RbN5Zo-P_jGa51;&<da_w#c;5A7xu_Lv1<FN|~nGJcywROVDHj5@Gq1SJ&+T)QYDu<`%F$9ZL*J+_$$dBH*vQcV-ao7w|S{T6uL#In5L&0}<JPq?a?Wc$=BHq`HU_qLc(a?E1m9~TRYcN%@zB4@qnh?drXbbw!qNL%%bZ5OtQy$X@EGxjsY*GVseBJYGb;VYAjuZk!kn)}i1iq+rz*vS!P%CfMcmpAB`$e{p(@tKF4igPF6~ujsqd$9X1-44y_6z#G`5Yph>kNuT6g2*Ita`LjyUCw##y&nZoiN<p@|?$6Dk457^XGm)Uv+2II&f{2PDXmNl0Pv&!l!?p;G+W95bVcss=RXRjulq1Qbj`Kw#;!Yy)0GIOKXWDlM6@A?Rf`jU+?|ThtDOe1zasF--s==u6FG2@8^Wa&w|Tijc|UZeoxooekont1z`@v=LldM9yQ3g+sl?Mq}27S&oK2WM9)SK+V_s}n;PxJl@YaUYP{KIog#{Nv1o{S>WSmfruEaDrJ7ZSDk8Q&8drHyB(X2HK6;ZZmC_-{surE?%8{jJwh33P`PH8UT1hV7&nx-2;@w|NLM~D<FU(~6<KK+a)=W8$5h=%YT#;3)%QtV;Af}d8N|&*VDl3;L#y>UAw{>3m$-Q7x!!spb#>weQi>EHfNhGIs-eIcPn$%jA440+6EvD(-nKPz?F_s&SCi>-@<dHV$Vvm!eKCIW4bgqoF+v*0SJ<-I~)z@DZwGOhy{q(pB{AI>z|A6T|lEFxLKrBh)sU2ozyz&>(Pn%|<B}#s+O@FR!b^2ySPX)Bs-7yLIb{p2+AQcQc)NMHc`cVAF?A%y-z1@Zu!FV7h2^4(c_#gKD9l=y0A<l)RY0*b9@pS7{VuO>pJ?@))U%$N=&Hn!|)OU5VXvkQEr3999#%ag9hQ4KD6c>jq34L`f19eUyc_A@@<@+sM)8ziVAS<RM9c~&Kp@IQ4SsEBs0%O{ID?O@b%`jjJN%#o8x=uJ3O;;!>LAo$Q_q;{3f{E>6&F*6yu5qQ$N9Ubpb2Tdsjw+o#cJp|u55Bk`TRY|+TUn*^#R{)zA1GE3{OaSk|E~YPUO)E_eymZq7rCo&&q9gbZJsvqw8>OQk8YB~<{zu@jc;&FX)n@i#1fCw2C{5LPGaELg9)+Ze}V_DQ!L=Fka4{Xh_Y+2ruCkFDW*!m#;?mpD<N11gM7CJugw0NwML+#@M@0fC2;0f#1jtmwoZH-2&Rm0tL46WKfLpf%E`fz7J0SS2L=8q!7=4vhb%BjX*O&R8F^G{$IUbz%K0V!y<a_9#}mtsj%H%fo-(+;Y$_#r<;wjZsTCxZXQiCSkAWHK8eq(ub##P8mcxYJlsW^HgAYSvfgH%NpD)(p`$*fIw=6Tu(=ePFeSCwbp^9Wgw^?64r9e|nfyQkoC9<a6W?o@CO1F78x>ub<V3yIC>y{R-gAkYLHR0|1_WT`KY44T3->w})5Dip}%jy`|kSu2<$3rE?r3++ULh}1g6{5Zf7S|X#aXCSti6FyOuhe*N7j@GWjY?e*`&BwxEVP5#KVEMG)aM(=3T0^Rh9XE@Ax}|ox<T(YX~c_RKf>t}kkHqDL$12>%6@DJS{+o^wK`)N!9bQdvIz&|U6kqn=HpuKcm$TgX(_-%Jga=VN8_2jW<A*oAdW<S|6TRN<pQb^&K~dG`M!O=xE|+`s`3m7j?f8Jj~G!o)=#h5t*i4wzI+|(%|U0%9<Z*D0mo(T3TK-qzU<N8Elg8^3D0XdR1{Nk(t{K>k-PZw(fYW2dD-GgKKO4Wnh^8i!nwIUB=?fVB8lZCVe@z5x}R^vf@?NQBR%IibDeE|C&qcFzflQLsSkwHAE+N=nz+leLW3=){O`!Dwxj#}Ac$J&7b=1$jzQB>@^Kw?*Szf1!@j!f!Kgk^*VXWGoim;LDisHffnFTJOo+MXO+pe8huDO`kcc*`R;_Wq@+guc#D=(LWi%M$94fAODPW#Gn4G<?;+$_BTnPz^3Jzl<q75x6il4i`67M|DeK28`Q6#IVcyy?wndf}wb**1%ogzG^-c(twdimsr9FQz6l_y%^+JNFl%ZOuiL^)TVx9)-wh}Bb#zN}9}Je#)H(QUe>bgdVY8oC;gal1^+B?J#!9Fw@qYJ{l`L12p&nrY(^@cehKdHKD=w~vi;#)4xd+^-5Q8bPCiNi6NM1#L&1xMA7@2b7ri-_CWtVUNQvO+`UeL-lOq?>JvsF)?@VkTnHPGki*Gt1S3HqXAS<36z8uXA*DJP_)ayr5+_qOt$&3H8f3^fQNl1*IqM>)OmHQiLci6gmh747A*vef$}mW1^EDS5+-`&YKL^*Fy%t(lhI_Z9n1HJ6yy^Yg`DdXszlR7_R%=Y;cP+cl=$K$0Z~~wLP8SDb5jcy8jSePXSvDtx<oew2I;(*=6Q3h!aZ3tC{X^S4?J*akQQ`+DdizeQ@<Vg)jqnx%JbG9L|RfHfnb6NnmIoS!#eALY3J9U%^UHnJb3YIfH8*>P(ctNq!O;sVf6j+*J2s(Sq6@~@0WTe(OibEX!qR%Y9~(^2WW1|EK6bN)ruKRU0Ll_aR~(^2YB>NalX`p)br~}6k%ECN=($3gQ=LcJab^LmzY>C%Mqiz*JWOKQ3b6o>`qL;JZ32BssSPyZV-4Vf@@IlnqRnFRN4`in`U4Xbn$U#4s{xh>2ep-{4^$8?cO`LSYu7(f8*yf@w8^fMO7skrs0#M_)U-7vndw99e#D2j6OLDHQV)-H_HKoZWLHx<uIvmO4Nf=+bCrzDOGWWpTZrt3jvA8VkyT-Tt+SqOC^E&aGGq*9*{H}-bf6}6i5Y@Ikuqya$RL3G%}jn(jf||WI~x3sfY<=0EqAFLu8mJiI_rkZGwxI&hE44a>rI{dUc^$F(@n-v;d43RY4<q2?lgiFzi-*yghTgDH$2UJ=;}5B#=C%A9pgdcP8{_`sx+WHxqpB$RFAekmw>I<&_ki<-`^skq97h0IY}2s?E21!%<X7iJ{fSF!^)BSjFX=U?~NYKcBjO|3=vlY_1-E!GGrOKhMSoDa&`p6<%8DsJ1j~9*T3C*15dSXX0Tvsf;=C{xRdLPvf+sGog_Pq$mOEavOrcJi}kKAXGPQC+*hc;UuE6QIa`w4q<VIBru?#yGJP+j9yv1jWroXa|lR|XE%_$BZ?smQA8;kU>KI+%SfhNkcdnYnu<V_Jb-bu$j`mPL2(g5MGpiHw>;pEi;{89bJrzTPsc~DJpG5gntZ3FzHXl8u3X~sf~syv3IZ?%Lo!2YGeDq+yRYP@mKB)z_1E)3u^`R!|28ygu950<wPLA}*W2Qk86b??go%)}3X|*a_50tOXYDm<q>3tKn9uoSskGxEi4H0#3M{U&`aBlfK{Vj}Wri|#o^tURE+xnHf#WP$x^H(zG^smsGCJK@V(qZRxNgnw4BI2IvY>7%qvMT+#M7}CS}0sF{a*&BI_D;_;VwH|-c>Ot3kYG8>B4c^R8N)=uGUTvo-%4NMJg7`=1jwhC(DRGs!320BnYV(g)U;`jUr`Bfkh2aPz_UFpmJn^DQf*l-~^CoUE~8H97FVgu=IXnVcNd+tm*uW*72rgSG|>a)rDOha#9LJUmPMzthCTri$4&ctD2Cj^2_kS_J?JfVULj}9TX}1@A~=s`~2`x{pFg`Qz=oO9jTvfU(u`!%}>qm2{)FQT)`V!D4QgTlRlg2*%byk6GYCg%h9@LuG|dAI%oRWNVk(hyLH(6fo-Kf`My}~o{s`5x~2n)Spvm;(=rpc5m5oedOd1%pAAiFw75M#o!*t2TyLMj^kwUg2ZO1maScmIwgQ+USt=<!Bs06bdUK4ek_1>_mvjm0C=m;X02GT564S75kBrtVvgPQ&G+vJR3x`dYL-7ve>qQj0AF>exv^M_iA<=^Z0OR@WE%n?Da?DKRjAvEVs}`ig!!~{B#e@Y=QcluV^Lx!(;{%LBe^$Mmzv_R&c)=ej=yX{e!!>On>+RP?mtTZApqD&-{J+&RCobFKy<mG0**`-C@`Yfqi#@W8a>~?!SQA!)3%V6VfL~S%KQQv=#eL(;tho{1S%j9YnVGT#vdBw353DeQnZlj6Op&LlBBqK_szCJ$cPo=IsU<;8u&E_sFF6C@%;#F!Hk!$Cgi!YDq|AyHG*GY>8>Qbyu_F$TctEa(YIohaM_p3$-_5G{bm6@$ec<ftNi=r`fg3J3Qc__Om}8TLV_9U6aj=Q9v?(BYWL`B7!W7xnD>{0hsH}cAX3h<2g2`$j=IO)XObEqBRAq0<e+2?00FkdSDmh9F=xk)h5TgbO?Yc`@q(>=X62_|oFUQ~Rg#6R<^k#h|%UJ=^hsXi{jAOVRdB5ewPC>KM9&HzF@0EC(#3{HNyJl%AGbw^SPDuNJ*m{?^dX|;s1IYtmqPxJs=c^4pX}duS60K6KNkY(pNCV{g2Eep29YKU3ks%O`2|&aQ5>kySw1SmNB~et2lBEksRRsW2BS6x$locdW0ZTy9RT31U6e!SA6ePhC5AzN{(4j*>6qHcYRHbl4&hZl?B0Rmdpc{Q%-frgHU-2m8H@4DL2ZxpJ5B1WqVkt~t^J5h#t~5un&YWU8Mn1A|#qc^ZQE?F})zSZxxN?_jc?YS26_P`0hUfC;0IMJYxwlsFnzH9=M1ir>jXH!$Y^QR^JZ~!7M#dJn;fh^f|Kxwx2Y>o?r~?>rRe#<~riPEKyNibj4=^HPxZI+Zqlw<Gff$ISb?61s%xGgpl|kGYH;PTjpOJ^1Zwk(j7GmqJIu4+8j#-S6JEbs@3{RYw($Fi2DuC1k8l{ZQYS`%&?0}_GfT5&9kSRz-gaVp%{`t=u>FcCWR3rm`0#mjZ)q#dQq*l&ll!9z(Dnb$v@(EUHqGEhn4<0YKQ<6xXEtSg+jlS*FMP$f}sbmR~?uB_pewA839kUT?s96B^$WLLFTi=ay{@gfDF*h@Q8rJlebmC4j<vG7oTYpWC`E_p2c3sl2Kezd}0r2EyL9z%woIhw*NLeOzi50e12(l)4%^!N)`g|y=7;(5VFfKIndUIbjcQKzfWu<a-?zPsqbg0_Q;~t@_Dc|cj<de<weMgSatwin@GSGQ7F)+r0i`~@A{X4<8mhMw2%>`M#;GmjL6^XI&*9AKxw?T7I;l(s__(&hc=7m?T?(Md0+47DhqOUH;4GB{mZ^hPCr~NROc0ylG*dp}1K7HzGHz02COb)G)Il2tvnKcDMPD`p>+~I&`tiaV-RYm`ex;=9g55m^nICUpHW=Rd*q$cYesEuf-A#MG2=UO70Pfjywb-c&;>0LcNl0jWKu1vh{*FoYo3^w@9_%3MJ&O#|652OhTy>)X^PgQD~awmi|Zt6!pJoCoKSLx+<rNd)H7HDDC83$U@S1UPx#+%PGQYWu;hd$PiSo<H!dAQMN-%^*Vbelt6?&dR4Kn#*^+8X^pgycQxLlKsmL9K-%B(9W1l!N;+sg!1_=h*)8wu;nTSqIoVTx-gNCbs!Ul+(PkN+biT(+8!d&{yj1df!4x$unI#%j4$rrpCf1V^vvLZ-2$nd7uc9!bWc#ULBUeDIlUqCQ750TXZ|(wRu3REqRteRNBg*k{)u&i<(?6shqn}WXmj4F|eI>eOMMA78mLXv6tK+ksbE5g^wVF=}5ZcyaXc~IPNvY{2-gXaKOYI&PcE75LoqBR_IEeyCXje@GOFQDx2S&tDvzyI(%=t?j_c5b*RNf(lmW3eGF*wG%+;450RjM%ciCqI$dSCLzjLi;11V63cQotR-fon3;sCY2RTd)-0lwqR8H$Xuq-c25lpb5Fv~CWQc(dFG~A)1@9zG7UimwO9;fe^A*6;u`76|s2O_9Iq@h|A8!=Tf43i*m?dibo7kBD%br(6O<nOsYzn#te=uEu@>s-}L!rHOaNR={EPx9u29sE1cju-}7f_vHq?S@Y7wKOB+3OS`W)t%Qh2WwlAGWY@Khk4nDnvpogTR}*vyOj{EEo!Nn1rRFtAC#OutnL|JVTOR={hStX<DlACBHppB299IM=X}zH<-3Wo()n|9V|q~tg}1w6iOi%eDvXvW2a&DT`O9`i%PFC43P@EZoh)U{Q{8-<bagMDO(H`!J4_SBg=AH>_n2nwI&8&9&Do6F`dwlf`$I*3xr8`50|Oc=0DC|x1W*dVpl0knUTALIEzgR`i*lE%D23b1m4BG!EhrjGyfDalc#0P82PcAhj%XM(P|41_;_|xBTZf1{DessH{FGDIbRLx_#(Hq+X~N7YF>>}OC?bS?WnOx_xbC$oUren<U6hfn!|llHo|qR+dYI`bWHggxPMs!CcABO5^<tR!USsYwhlNTkaH&-D2KUx_&96BJ1e}ZWdR8k{vM6w>N~lR>g<Z>T>eN&DU`$I?uS%Vzp!<MCSzR%^nCW(lnO?VUwqdeI%m%$BSZ8VYnTY#cez^%#liuqlG;>PN9|U|H7@}zoNK#QjNR&7usnV~Vcjc9~BVG`8!4Bd>Zi{8`R|P=nm?kDL`KP?IXaqf1g!^vrBF!iUT+ZVx0qPQTo6rP^)J99Fc?l36DkM}o^~YEHZ}aOc<_H>dxa_X$8z=-%Lq=f^K*wX0T@)zCNfyYYL&O>xXlcR_Z~G>(WkF8duvsx*+6Q=spb8i-_?2oVf1c}cUMc=c7M(u*vc)?5UB#dfX5BRZtgsav$4#*H`}06K!zv6&?V^5MyY1Sf{|=k~T&a9mBbXJ^D;DPJ5<0Dya%R<D7U;I_s;yNSdE?(6)p1%He{st3JVmic*cPfm9WiD>vEb6bntrX!HBr@%C~Kqy(ge9NGXSV*n3c7<rvOIPTvHp3Q!b?>SRc|l?~Co1eRZU!`d>QEsMANIxm{sR5)FHKbwaDQKNqi0Gn5UOt!D{5{N^3}(3i(`a&{x=51p*CLVOO&Q|7>;fMFRWK`NG8_3KktQYk?Z5}^LBA_vVZG%}L5*#0d@@vfb98tT$wO2RuK?K1qh2c}3AC_e~%<ucEk3qJHoTwsaUI@=8!plakgH<h1u>Hz4+4ptr)K2w9K3C4|IMWZPS3qM9oEvleN^svmui!gx?Ndn$t;gOFPO}9MFgMDGDK~V+ZDG;6QzHn1_b4~b&FW%sRkiWSKxax|lu5MI_4n`MWQ?*i!-yMg<8P!n40o+U`?S+>YAe9?6QW9Y5`sN-wk{kr=Bs8}9NEOwxR5bg}mn7K~`0uIe=UR503E>GmZ^p|lCfx6$NI;BcA<-D;Cr&CXv1r)<{!3t4bY?__?$#L0PqZP3V^UTXAy`efdF!CqIvKs@^jh|YM~Lks7zT<3fWcysV6g;5k>6+Q#d?!^?_Jrk<tgvPh9r9rE+t70(*rb*>%M74pfjZTI)PSQ-bqQ&h4UA~l~Sr94x5goN}QXiY2G=`dcN1i;rU*pq4U(fouCAztoWLZmc2&CU4`C|r&(03reMxN!d+7>)saddA|nzBf7VnwO*3d8$4Go3CFO?rVxfU;gI$)a84lGKm0vTEpvCl(sv@L`^Y?Z~%hxi`My8NqkLsR#*l+y{E+ij&Q~bRh(~fDHZj(fM>lI-tN-7WQjpx1OGXEL8v#4E_`;v?mKJ9+DfT4hd-slqad+a=nJIWglL_$98Kv96PWIFl&UXwZiqUGKvY$=MGqW?P!yBexfVJ@z(6EG^VT(qTAd9yC+>d2px?wegFz%5lD6$Ply;ZabIwz0yZX_JtbbH>e~R_mtrT@xKLS9c|V*C0&i4At+LmnOJs*86eud3Bp(sT3~(c%e8dWXhtVd0#0M(S4i8VeJLwWO8IvOJ#J+&rc2(<F=e-PaS02X?!ye@0{kj>TF1MV#yAV(_-cE5my_6h#Q7SNsr}gC8i@H7Wb4K7Nde5)^_6Q4EeE8v{i<_UEp*PtZ`p>7cS0<99=tHng}eILM(`82@Jpa{GZTMBj#$~LY&lRU*)8lS=GV_6`bg|XA+`?om^TSgb7CK(>o$(E)l_D&M6U24{nj;F)Ehv+-}v!+G6yJ=H&ORb`O_24<_!>^qTi#SnO&|gh;-<ZHq0CnRZ>xh1z(cN<_z(GAxp^PxqRop-LQ3hOUL{J$t?4-1EN5M%&AP|LiRg3UlQr|6;%sKl=n{|DXJfjh5qreG!Hpi*UpcNDoll2b=g+dEziu9*!h}fAn?UF>OG_u)0szNvFFG?3^M{-vR%(_9}ym^<n=il+>d5heZ3SQ5z@Kynh##RiuObB8|;uR7z93nt91hEvlTn=Vz}sJ{~)#LNC_RZB$(d{%_fFPflUB>pL3|U8Yas!4hEHqHBv_=5eDqtec58F=>G8Hjx-0KyYQ<!2}$nHSb82HyZz|VlUz^7BwAbG&BrD|4d$Y&hr<>zO;MU%<xe7y6Hr$AJo^(|IxGrNHf%MOH5fHNdyt*Yr9XIV(R6lo%pp<o7IPP$gH|*dM;S>kTK~z9K7&s_aG7vP~#gxn&O3>0&tp&BZ$LcTSCzmB(L~aPD!Q#@Rv>L4WMYR=MCWLg3RW5vYsD*6guyjm&_KjvMeIk+cMMtl8a)LmchBbm@}18;o^+HZ{_3J0YbT|#&~@9Me6-o;O}PsHe5%?3|1YrJw*74V$_Q&A~u)5)%);x&)1_wjlWszC5G3Usj$+T(fs0P?=T*xsV@0W``r4h!@%pPup$7Hj0`6-y9dD&hrL^z1*>v%tJs?uf7i!Cc`ae#?*Q{g4Lq}$exy)@A6oP3&P$~jXR;|^tI~WYTCkfbCA3sGL}st(uRoqDoA7ofwEr%CyTc8%fOrymZkrC$Qeeo3Af$^x>$0kL_ym|XzPp$NoCWAw8#hR@9p-Sd;BuyrFw%p}I?gRF2N?}wd@#OmzH0<xA}Xbx9C9XCv(EZ3QpSD!#m|R)y}a-$=XY5y=oIs-272MnLvkERNdlop1|jyyPLSTHaW~p&4c)PK#HsCr6I3d%Eai%4-sS9+Nltuu_coCCzj1shvOFNiP#yvq<=$b$uZDHQnTJsFa>j2tu9CdA6xa3ZJdZrDm%`&Ec&t%ZD$LB0#3Y<<soYnTH1ei#U6*vt1&5@FBE@KHFeXA{+O<4kp71`kn2meJeA%aXJ5<#rRY^jn1T84|^O&HD#Xt`I(<e4uVjP4)x@_tnP?iuD2)?LyNSc>}Pd!3`*3T3Y>d2?=G=8}uNNF#K+m2c<@Z3!c1OqT_4KwYmiei~1qP~z}7D3E&Ei-;9ATAIj0zgg?uzg2>?3sbqg><*x_&%%k7=3$mV%B65h?JEOjzsMj0tpJ@9hY7r!@eHI$*)}VI<w}i*N3^Ol1wkuzsm0pOfKczUXd^Sz3GWGbfTk8V3TruQo9|V*j1}Q)Y_Y`3qutl6e&(SemIH*R<!U)w5KUa@I;vjA+k9vZF)tt4JFg#OUtJ`l{8hoJ1jy~u0PV^hYoSMiMi2?Wqa;;<b=SMG=eM#*MtLfS%Ef?HVC4@kJidV9a(3aVeK!?FWav5T;=U5d31~)8agm~H!&E-7-D8_k!Z!kd5bKiiW!-O7=SJYD5)@Dxkus1c%@ui<kr|4j7(7--89KqL2@EcQD+S~3w*O6mh4T5`ORP&7TU!QIjf{2%6P)gHBu;!#No;!DGL8rTXnB?X?B(<3l=N{VZ#vC6+TmaA!45mV6jz0q*LLL4W~@lfFaBE)f?Z<|2<VsU+WHrYet{VyZYeYs|c8kZPRp!%5{t+GgA}^EZx$~GHIj<no6dJGcA(}YJ!=EXQOn;*sw$_s-aa{SjS{Sdb4O;fzfkhLH!}DC19&0Yb#pCM^uJCS}C0M`}uRlZF#qMD>+-JZe!oAlqN|~V2G!OQ+@R{-fK-wIyITw4AqoH7f5l0DDBoaO5D3_V9wesEwIvvF36)bG-$~*9aDp|d8hT=<AFMiIs1OUetx}tA~3$zLMbsV_{yG%A9fe_K;GLilT3v}oUn)Uovw`lvOwwYEX83K3Sv&v`EJ;u1GW=v4$^hirzuNh%-+0k&~(TjN{zK&x!PUcyK8khA1V4tzHf$J>it<Fa8g{Pf`j<)$40|q6?#clBj;IyifL`%&f#-}Q5g~-sgBN566k6<UtXuqYlXO}&h1Uwi%9;yf3keGmJ{UvBOs)~w$K@8ChWhu59^tXhdh<BM10&@>df4Y3Fcz|cXCIJS~WySXDQL8<TCW+!nww}O)3(qSN^MyyAIfHynJ1t?*qD3GpT>>|JP{mrgYW{mjz_>URmo*Q^!u542w%y9hi$tCMd5J<1D@O_Z)c<q+&AEmPuT_%di8TIe*VmjO@L>7qZq~JLkT#X6+fe9UWrYw##g`l%u54tKxHWY)@U#>#pfktU25*)NGYZk*HCx6Zgrd4TWy@MaQb999vQI4<D5>Ghis@<!7IIJ8~kXsW4VO<=|dQc=O(5T*~X0jB@EJq|LNlArh`;PSx!{6*70z;uW4C9i8^-YDN{(^A2@rO1aDtW6O9HAh?W$>reaWxue<#xz`U~x1&nIDJnzQhldn0O<ucf&y7+kIBFc6eU~|dK#c&D0YptNUEop<K-@?ldHa3Ovh+WP@=;&Y1N!Rxu|p|II7|ZP|60^LwTdEXpR`}<e~;>vi2Qq=A>w=>dweLtK@^Yq|K9b6In_S@F|~gZ`5Eb_cX>g{g{~3^Qa7Am%tER8KPZ+X{ayRXKTy*hc#ESFdk~<6E>f#9=r*Wl#6Bu*?swwFolc*O_W<)ef_xw;6!+`|d+(2|X14g{(RIwP$-XatUUZK59P68wP$~t`zA>9uo<t<9x7NE5V(sUxu3}v05=)XnW!5S!J0vU3!(KZP>}Rfc@@~$RW>Sv$SZyN1{Z=F!(L1(8Dt-O2;?ZcX+@aHv{Y$XqOHN08*$)u@%Ln6PEWg<o>$rA_QVe5R5tO5TgfCXGsJ~wsfVyN;z0>E#lu_NMrg3#*hP+VCQ_i=Cft2{`kq}qo&z(&}mO`MtT2_e>MOUU+tXQD0ebm9UYEZ0g8Z5L`XPZ%Af+8TsMPi5}1z_&}{P!96^YA(9op}4?4s7As_Jt01zW8d3t*(u5wdTs!{q7R1YaLTUC+7SIIF<)He&9X%FhqD7>@!Hw!#!QcxB`Y<^?y0$`R`7W5RynKAV>rS7^Fl{Q$1OW<sPq~(j|#q$hIRWUFYF#xv9k0M6PS2PZ*L(6{OMyNsL)-u6GW&3*+AVICZO)@O0fJ)8}(2^#cSLsA|dUVNnTHGr8A;&Arb7NXgZn61wp^JAsZcJv2okP_g>&wKZc}j^bAfRPm1C3u&FB!(P6D_PipF%DTAsb!{(h-H`vLg9H`wjiLw@08$>48snK{sSIM!F$pv@2gAd(ZUc|Pg3;*)C|Sfx*sES``KEaJr!}k(c|H+W&--0z=L^=%Fd5ncB|Yur<{X?ft5r?GPTnqVUGQ)nY^r{5do=;O_*GO8Q7Wh|7solz6=Lm7+b^axg5w3+gOpO;_kWq4`VNlTMOGkDT7eKXS>&u(j)n6uc?t3l*IdzwC;G#JuOS}bLR+Gz3xUOd7!qGrPp`s}ZhQ~KzRgLS$miDVO3?+eiVU=T5hJFTe^LslkeKm=$u|cFVA!K9nkWj}BW9fQ1$HTS%mvCLV;~P(fTkd^LI{_Ykw~Gm9%}(k^Q{?XsrQGQhIfeUX)a-n1W6)ZK)7ZhuZ*T+J^Q~K;)_i>k3SRZes9x#+1p-|o%zZ2>p3*&u$t9@!~_xUlniO>$Q6ClwG~xsxJ}*rSB&CD%kv?2yBoK2seL?I`cN{HzU3B$5Yp!pG)S_=!Nuk}In2~m)M7-*A(4(#5)^6_kV|NDl$gIZ5~nxuhd0{<O|(L-6-VcI8+=@ON-u0cX9b#EY>}~vo8C=zY+}~6QX=+;3Gp`5=?!&{0Jua8aZY#9rwGb?i;(SB2@%@g$&g5m_vzKyecj7R`gdvcwr)QWonh{Wf*j&k8OrYCm}Eg|BPoj@od;TTF<oxS;y)C&#ip&>Bdb|BUSX}gH>K*)itQ|K<(S}diY_hhE>pL?b8ePiA5`nqM$5kMb#oitv#$lEm{@UiRZ-_yA6k^#3JfAVcIf~rvQBnYGbn9_-JuVYbJk(b<4Y^?;o-Izv*HetDzb%rq-=Y%!-gA<3j~u5-^K%%5boeyNIju@SdEa~8P~k{^KM<5fl@IPQDBi<U`m;6o~|c0$~CxSoNN=Qa!M&fipxO~#>-+^LXRvAgCKo6+}GFqewqAaF(y<0I?w9qc100@T7OGIgetO5YYfM!q@doI>X^U!cehO`a@YFZN}u||ch<4Hxifzn)Jdu>o)GU)rA0n5hiJ61`IKS|Lgf?~iUZ7yqAK#qK|GYnL74R!>p!}JW@Z=_hGA;Bi^YP`RTT~kGfpu?DG6A@D~fV!n&EjJ^Ud2ga@QX;!XNLqV^9c1d*m9gS$vY9Zm*8j2#f)UsxQm=b-Kf(WZ^36<2KDmDrK++KoY6fGcT-@H#*5r_Ok%GA%`{0%@jumXXt&~ou=ayI?#9S>4L^JG+Y9`>E620t!t$p3XYj#I)vc$nC|cgJh;y@4qU+K748&h483OIsSp)PM4oc&*Nk!zF(C7IY65~rAtH*JPT(>C$Omm8*>Hh|p&H0=0uf$HI|0ISIRQaMGbBQw{lJ+DyD9<{0<HiDBuRQb-)5e-=Vudoy0zexs;MtF<aNAWe9i26sCUc0U|aW{0S;z4mNNjC3r6kb<sxI+<rPU#kS&j^rmCun4z391%tu`(TBuvD7UPXIh%PW$KCfc#P|?I1V9p3mNJax<SR~i{<lU;LwxL8tBW;&u!BlGF5XmbOwqZfpRDhtO?Bl^*'
  b'JynYrU1WS|R8F-H)puhiWdts|3aU0*+;Bw7uO)K&;mS&4gM6mdR1(D0VxeVy^fgUb+SscO6hrHccIzibHSy8j$DY@|<8~&ya#79sw<eS7b9&9JwH-l>iiMB79JfNYl?;i{XHJM_GZk6HRWT9Tcd}9`y;N*nNm+G&`OFEtu!XzHaYO@jbz^IDQb$*?7PXQjxOKeLG>S~-Z8zR#?G72U;c{?Ua_C?FwlAM7%?l&c)TPTTVJ^F&ixvECo_tF^^CqycD>amX3BF~?EU#O*>Ji>p;bI+8a%*=%Z;jeF)X^#}1wKt%cO=85>vx<-HYnSE!!s2&N7Se)YAS+(7i<hSatj*fNXwH#E)-QHs=J**mXx6NhV{hUy3{kPdAr3(A?=*Pfwb?Nz-{R5vo9-xf}Kflr((zy5d}D1q@N=YLGqxHj<2O*w)CoKQV|h8RRNC37WI;?x)XJBL#0F9aL0udML-pZ3IUJR|BJxhIw)$Yi7xpX71cjEchhu*(5RcZ46v<rD;bJqR`C`1Km@OuTidEi!(@%ig2+R*66?Qt*HjIO9+Ki_vw>xCZHQR{3OOh#-Hub_bh8k|rC<n?<<WV0z^VxyW;qrtU0GKh2yTp^u9LJE3ZhI<5qro*qAd=_xq#-?aM0U&0XJ(FCLG?aI4Y+`qemic>3as7+u&vnw?fJ~R*4Mby35SK&Tc^95c>Vv1W`h&nBPh$DtzX5-I`?56?`gz%!C}SjL9*EU6^hG+DKFl*OaW=jKgkJsD=rML&^%ou4fr`^)Uq6p~3(NaRee1Q?w^SLpS>O2OPzF{-mNC>k#x=5aghmX+_for+9t;H>DShN*Oqip?0^srK#Ul^JW~*E5te0%*6ED_UFx`%ICo%<NEx6R<yN&2fj@5AFe9HU+&{8Z<k6WM1Qq}pCz_K_z4i#9N#>pG{p7Hg8@BOV`6B!<#)aW$4dX<E@pdIIUy0%g0Z&e0yW&kHLVrVQXsja-P!su#P35psctAI(yUsY;(*E-S%?<hrslPdRvr}ZHqhgcysstO$V1*r)u)Up5F7_|0KTnbw9B-~`*Yx^NC-Vs-Zh#!H8v*2X~KR;S1)A{P*^Y}EBC)Rn4S>bGD)_oARk13TP!84My_yuf?Q<+N`q0%M33gcc*nv(T!9^2AUiD{3k0~-Q!d;W;K43UpO=cdiLTfq8Hh*M>SeUL5f0v=o#){z)g2#Uq2=}Od!Os8Bh``CQT08&DyDFF|2T7f==uENrm~*^+hHsj<tyeS8;`6I^Olx&v<pEbYYv03_FG;?FWu7j=IlA~g^y3nYn2Q<VonPLfsiBorstaqJ_>&C=vS+DxC}H6oHNtu^>KRT+vfHe&j;t-$CzmyqX6^|o~@Jqi$|VT4cS^W`Q<QNsF0h@f@EKh9ZP-c_Li6Am+zRhbytllPqCYT7yRcn@u*rj3||-`2|VVRdxts|pRJu-H~DpoKPYw4$#yCnNt(2eA6lWTQ#BZpNMUDf3SR!Wf}mzDn};kArSGa1s|q$DkjW%Ro(qe69S3Np(cq0e#)<yC*cbXr%3~)pb`cTPTE6iMO`Nn#>X*Nkok`gOBAl;&(r*Es!BG50Ih5j@sv&7g%M9x32^LnSwdOP)J2qc<7Mr4qB2Ej+2czNmktRyZlq5<6{tezGtviiCV@jHxsDIL~{{FJ#t|6q4*7L`M^VI21=vclUVShWrn%Z+h&qY))H?8<bbDXENv*E-)9pudKdSo@LFYURqsd$E41Toy7z?!JPl}uIfenx*un=h}=A(Y0pBH}V~&TWCJisZm{HYC#o_J|0)&pLWv315zT;B(S{ONML2TS!!Q887nahU1=mONSr=3x|P#xxQFAiGpp;u||B{JKoN&@15UfBp52i?sYR9y1JT^OwooNKsCMot_8pZUgqhMW*Q(U50z0Mf;5cu{CB<+p}6KrSu^=&B6zaI1%y_?YQYi48~`zSYut%$`A$J668)@5;uIEQNIc&(X%Qy!pe?5Sd+(pGzX92xL`q_&pXq?6%0J`vr&9R6$-h^JOh8-_vICSfq=zHwV}v_&#0urdy11fPXq#18mWt*!P;;+o`s>zUXz8yy6^X>d1fweX*@SR7JrW<+=jWaoDH2#@IbEG_+HmPRplcmtvfBp4A~ln>54q<HHTEAC9`^ZmjYoPuhV7Vbj;FNuuOo-a<VhAoonHf6K-M#-x#JhGo`@UcB8C`NDN4Jw?}*(Ri($m+QaWY*AD+(9)bEvM4>`{LdD&fe#)T?+?VV0IlrnglENWSLk&Vsj*IgiK3!M+ES9GF!Hi%7heRQD&B)S?9&GKKz;gc-hb$^c9t!qY~u)j4q$#mN{*o?6rFG0>};I;V>BAxHzdLH^4-!9Q%*PDWol1`S~-^Px<xjbm>=|uRM?yct&;_%}6nKW=g_4A{?Ye6;eL0Qd6;ECXc#PB1hyd7GG7LT*l_~#rp?BsSI{y4Cd!LWwIigBJ5sG`EHmktegP3YaC&$4n67Xe^4rlMqo7F}fdeAC2XG$nHo5=95d=PW@uKV$7L>HPhX4ubMW?+OdbbI`y)%D2#9$hD0Otcr{AZ}Cl7Ka4>R&_e^*e@1`9<V$L*?9xL5F>jLu`n%%e7)_xfc!(@aYtN9^O&_PI;ZYGAN{+m1MwpC6tx~CFsLuTPKQ3=#!9@XQEfyjyl`A^nru}|>O>p(c*2|kQ8au(rodij25D_ue1ZpKpl!X(OqhovdAq)$GG0fgG#zT+{1KZP*h7q<LL4&;nUq=|~*PosoIc&2Kk~<sI3>s>FVVHX%nn56ou<D&XXg7iHd5Y@GRV<}gEUHu_1yD?cY7mSLuipmaf;i&qLql~th?Np7v^6OeLgW&QA8tr48SNZ9zuL(F*lm(03&gU!(PM-4`Mw&CsS1%BOM_Ldq9=vQc=0Sm-ld#z=hreEo1iqcpt)qhak0Y8Wwfq(x=&l)wEiDj+}6p7SJj+l$}BYPRrcVh!|vFkD)k;auo{tRu%nven-&6^%`Ov4QBLC)W_!On=c_eMyR9qS^4{rp@#CI#v*eGv-r45SB%z@VlmgDQd}$OX5JUlg>#WzUnsn-I(p%7(TiN;O)ZHKL;`ZKUJ>OK^0Cd=tWs)Ay4rP1z<m~3?=2ea1m~4ry+i?+0t+3=ZZ@HXh(-I-!cm4mlH=~ggkY2HutxMLMkTaJd^GbhgsO{4xPjyVpp2PUtn=lWqu8%aoy=0%CkCQuniU#n{U$MDTP7q%@G>!=@ElX{;JZm&_e<A)n%`C2)uk=SK)utst!X~3^ZqfQcuub$dwb$MrEJ*orYKjqeXVDcMxVf7I^{cn2RBHE)79rG3PP0Bp@|Y7}9AboJn@~RF177T*@oJHevhh>v^M7gDMco4Y>;C$LkYxnP9$np-g2a?tS+wh{jq@E5lEu~lG>ag&xr6G4ferWzR6L6D@CYMC5<Ix&#XbJJ{rye})7g`xDzQ~UQId+OR%};l{U0cF1CwKaC9fUWa9BIauBDH=3tEaThOuEg3rS<c>AD~iz_DkP<^^`~Hpi<)Z(I3B2-Iq&K62dWe-h;7ROvbcqzxo2`l39}a`7h()i1hE6L1FY4lt(mGZ1vxs{_Ino{d@C3eECUq3E`IBd>nHLh*a5ijD6_$$2y(OT-a0sYe>rogMd`eP-Z3i%&k8Ff-ZbjW7aBT3AePL@3qfBsQtRXGwx&m$B{daR;cUE(qsEtsjT805irIT(B9JzRlQkl(W;5fkq?XQHaP<Jbj*)c|+I7udcnleuvFG9r89h`}^k`0D_q$MI`(b<X9L^;E);mLI|CU5w7e%<x?V1TA_M@@2{%tb$*D&tMil=Pn~+r8^25gNGPNw)rOe0SYPg#hp!YnWbn<sx?r$8FbOo^(I$ANm~GlfVi4J$J@k9``hDdzi$}uZ-*&U>&GcoXZ(Ys$EyJKc1)5&?7V(w}Y~l(m!Y?_*kL28j>wUWm8}qPk)*qhzdVntfn|VHD|1tgFb@9*Nk>J$Z&PFgq)u3#E1P==r1M*wfto!IbT|S9>To_Sunt#e;qy_KoPoCbJ{CA~h^EEI?jHVhah;oR}geR$T=vnsQ=gX^w`}={>>}Thfw_Rjke+kFFf%Pkd^WcW$itvZ;t$!2Me-+@4x$o7hx^@&pQU7Axe6Pd!)O-K@y=V_5!wwJvyT4QzIV2IJ&}hQ_T@T3^4`EihXg>8R;Wzj#6+KQyh>U%}f#PiH5Cjl5S+qlNMuZ2LZb-Bd`lf;$p*+6^XBHzFgicC>VQ!6>hESV59nSSk*tlGsxJaSArh<wfSfa)dM42qXA4Ur>=(QT6vqAKxyl$E-wF9>v{Ve_u3g~ar6JIa>i#bs%V~BRf4WaLMx~{FucYj~&j{?6eI%__)Vav8)m$9QHRobDdvNVfqN?uR*Us!&jHU0lP58+mClg9!!Sg+@cijV4tC~HIsMe14sscBfx0u48JRrQ72y<FTKhpUs0bFN^axKzRXY#16j)>&F?gO(vgq&a1h80@<*nSl2>9Te8^lNkqTQ2zNrFsdMp8iKDf8QTsUmD6adtXLFEijfpYXbFm>u|Ys{1r-s%{_mVI`3Blv;S7|jsv@ctDG5-iBEcC23zir#P|HOxDGriO+;Xzpb)3Zs#8N1gmP|tK!t$C|6_8Tpf}VFn9+}cYbik^JzEcVYnQno$)`(g2lFS-LRC?0L^BQnd9!y2YYFlb>c7h{NsUGfYZfVywYKr!j;wRQhYo9vIHIofwmBJ_{L31S#2{PEu5IqsWz4^V5sbkhij=@N{Rv`l}0)&%@xTvBc<|@rlRaPk#6fGn`Rri=dYE?K<EsjL6EZCBZi&+#=T3W)On@IA*OzcsfIaL^liigvfJ6*4eiiA~8$Ijrc@r_pyI}*jpEJ+~1i}x*Wm)pnEABWcv=aZ!I<X4{mw<2whsr_?t;9STq2myGfePj5}95i7!-reDP{bD@j3hsYXB5d&jMq9xeX8wO)Zl4zy0{|eOU*`py+ikdpHLMmbIm6@Ec*AOk*L0B*gIrLAW2;1ekE%Mn=PL4r%%J=y&6v(B%q0pcJp!28EqyBDE0)2goybh-4H`f6`YjiZH5nq0d}nLUI|GFraw)bs%bo>KhlSFS&>!be4B~o_i6k7yEH<Nc;Ej7|4pJi+qt8A0N?Fz|$yK&f^@V12c92pi4@Fs4zR%azhu6){JbY&S*YnVm>TGIXXdWf(bOy~Gp+r?Hl)=jc(+RxWpkjL8-`|aS@sr9qaVt@_dp!9O07t46Ltz$Sr*cRJbvviuF=*shI6Uw<hV_cWM(u56E`NPZavWOevo~AmHigj5XM7gz##l_oD&<u=7@SWRwYywq8#jqT+$k}Evk@xMq1|ABK?j0S%(`}brbUrne#>wKRfkxPJ(>3kmy)Q(T>I|JH6OJ?pQl!=>StaINfz)_$r_XAHm>aM91z|3_x4aMAg<HI53j%CxZOIt%?X!I7>Uoc4+3~*gXEMng`LJ8+qDY~cF9=lhGP*wH%%g)>E@PrJ0GDBmC-l+HJlO+Bl>s|)vD6uISo|<2Qx0^`Mf*fvFiV`G49f>EJs}^pUo#w5-H^p@SN~qw~ss;iyx6;z?3pu+y^J9)rG<Dep`r_?Q^Z7JXl|=3UQcbcm$;`ravwsH80SVBtl<N`gnT6h_8RFH{=XpIK1MKB9%26E4^M|#LmA>BrH3m9F!c8Mu8xr>1dE-qldUd_qq`{vo*nD@o=c2Vu1&nDF-#j<}fDBr$zxa^{MU!S4R<<8-Fq(i2{l#@d|SL@o?7@cV==42@Sonpew})CQ1m#ug<@&_s(?a{BvedB(vqzv==cF*(vk^Ad%T*G?4x{z6>CU#k!vS({ayH6mmv;gam$>li%8&j2bhpmkaye49?5yv9xURgP7?A2?P^;XEafVwl2Vh$XE^_;s*DTI~v$6##>tZxORe31RoCM2a&)QA^YyN9b<gdg@<?c?BW4MsD+2}e12`!t$rkIOJI3ED$+z_Zt%nqvQRP)Qw|AaN)TJT+itG&*%!eFvv{s*V^X+^2E3qh92RB-fE@sUep@kYOBt3$At@0hl9Y<dSVG|B891>i3S_Q0r9_1li91fCfS}L`Ac?8E*ySM0BZ#IU_1&D~%&gsGFjg%_y8O-Q8EqKNvm9iLl*|#poK60#!o{LR2ZN*e{QTKd&9y#~vEqy2%(Ipi7X}@Yh<%XZFN2qe)KkByVFMVv3-#g=E#H9V0S8qHiwY%QIm7EsdvkT&d`ph(*Tc9ACRId8D;NwCKGvYDiNCSZi}q~kKMCK?{OkA+RcZRxc(v?!^0A40%e{dI@NRB4Wrp93plzbmg`A<ve*lh$%>Z2^%G?OE@o<IYeOad_D(ScEF!SWagqwKzaZ%zLGG7<YaRut^g1d;UAEF0q9OT~e$bkA@tcC=#EVNwyFx*VY%*Pg2s-n7Cz*~L<Gn)%p*i#q;lF*nE4`CqGm&qzI3Yu-_wDj})em^>PYvV`K8EFWNrUQZ*>@#E2?wHA=zq%9iA3Mj8Gk&HN@=60_;UG((sDO(O!>#yI#FO$ks`c}4eAfH6GtL|6iynM+pzIxh-vy<pc_5Z<`YeDm?GFTV<D5DLsN{d7(aQU>@)ys20l^622nHdRlBHnUR7=sn<{!mQRIxdC^+Irm*uytp4&sr0bB?d;)77Omt`I~4@xm4955XKCQXipduEY($@jD@r$SfPjqPjkvqh)6c_|3rFW$7(Z?6bE7Q6KZ#Z~LSeIYoh=Ux)%888#|<50Qp5?3wO;xFg%n{A+WjSIPM6Uw6OH4e?x0QSN|>K>n@Xb?87XayI9@_>afnesAj>djAg3(yC`TEEa2&IuOvkq*#-8cJd{9U(5OD{A8~$k9v5DBROrf@n~pDA^(p)avvWJ_~FCV#zvU5CviTS&b(wru`n+dA2B*r*4u5w4AU#N-Q&ZFAIdR<10)i-{=EHT>i)Bgf;c-%|1Cn^GgiV8XQgRjZ_(o1zSWK(f3`o*@;#BneTDp=@BCl+DQ<3-W<K*J%B5>Z@?2;NvKA)r>D|)U#?xucU+ZL9i1U)nI)7YdBY63p?^tRPGOPT4WI!S&_DIN_o5a~f5P^e<%-SzeL`nXYOkJt`kSP6s5@}ovfNFmko-A(Q;`gyJs0GhFp7{Ua<E&t@BrN}N1i=yf0`9?qARF^;TtxM!DEf+w9or>@v;#_oNJ0evyolwq5fVXa$6c(jq{MZ%26uk^|6k6z(eu}Xw)^<&iN^LQiVAEab0rci|Ha%%8_VFU=L47#bTUMkAR$HU7LF-E^YeGwpJ~nODMma$960z=xK*6yD8a01IH2Vi>_h*ONz6EP<<!uCum1k|jMJX!_WNPSw)|0a$fn(e{wf9%Nr*`jRW@N=7?eWbD9pxYUY}v_FnYW|cyS|giby)8f8-AIF{}?iYeza1xQlv|9a@!+)578-h++o}&Oqy{f*dMmAeTYGBGDVOb7}?d;6l5b+8|<6f2w=&JYRXBxTyAsyVn6yMmuL67ea^6oJsLFps^#UZqgZj-uX+j<p}7p+7jM(+ApbQj=H6Mc#u#;#-(7Ekm6O0l;x25yhX&*p;?>KYx`H65AzgScf38_XPUjFjwW<>>YL{lC-KKDr+T@X^u^Yh&jyfOh?SJ0a~G@Jk40}gv4fy}<W=NRLAEe8LVi8x<@XPf4@&KsjR|w9==g3wIt<4}w3ZTcd7BZ*qiN+<*Do(h%#`K(>Kt5~`u7|!4?R}G1P-bhCrIbcUUPy^lj>T>bg5%S+v%eQudmv@`_8<&V(Hy);^h{i2O%Z`l_2wdL@Q$OK{!0}pxh7=1rSRfmE7&JHpRIO6{@USD?Zi=m*?x7_nSXxg2&vHnu0JxmL)t^j7?`!8%c>QWT|)7@7Es$n40`I5Y}D7_0h{7^<}1=y?saMyn-0guJYxhiqf`Ty*aCp{nf7BW!H0H_siv))~J(14L2Kw93sj|6yj2rvk`%+q%A`Ym1?sSZMZp|o-x+$@wOM0wk{MeZ@xxrke)6^nW9!nIfJxoBY|pFd+u(NgpApWir^>;3y)Y~bWBy9(x~p6Zbvdq6cI%gK|-PtnJOkFX+n*W@_A4Tf`<$3zBMiirY9)rs(6}{BF%nTdZE4914&uODNiU?0^+KXP7*7WDT+==xDp8FOi@}rWa%*~RzX8c)xn+jDr+fTcy?&roterPiW_yiy~+phsr8bF^V*V2FxQzC32(R<lm>(0+6V!U^px}8S$a)%BONAc8kqw9pJAzebr0*-{a(M+rCl@wKUvU4p@>Xn_UJJ6^c0OwIQc9EU{3j%5}L`5)EEG<Vi<q`Cq5k&3m9COIsR4-4lVoZU3XCV6(<=h4g36yC;ESY=9ZXc)`A*IodzfIMJ<h%kN*;3Fs~Z^af}uOw^n2<;^O#oAo4#*KIa5aw*Ss#xGxe%+C3kXlybm~pSksNY9*_fnJz^J5OZ*L3JRd1BA}w03TRp=iKdc>vJ8q!qKfiDS4JGfT98L7pEfa6#S|2EahQTEW~oWC+!=#1Fx>WRXiGejAZPD-yAXR=XV1#%1(nFA@AUe}`qaZ+N(R#>pNBJOD`>MwRV~C&i<p(lVh5&UG{vlLu-2Q7qEAcD3laMrG$_R1sJ6;ARI6<Cx6>{qhGTcyK~P?rNMa>7s&NvFU}1q_Bge<59u6=TA#ABWC`!OEyl0e}W`-7OtEBCbIbc#j{M*b94Fv^o!f{vB!`i`2I<XU|oc|7A<rdjA1qDP>K_rne5EVsIs*41KP*b}q?c<5MLeG!Iesj2RNrDJ0f(6iqsUUp&jX>RSU!Sb!y53D4zX=~91zdBBZJT>gPw<88gaSF?1pjN_@FZ;Y<d$GZhH=wR8$JvX0*kY|X53Fdbe~rq94p!GFQ;U&i_DZjGbJa8I#Hn#(T7Rd&4@;8FMvh(d{sUj63sUpNQn5}b+&rN!0EpufyrT;hXZ4rykWN|r@f6f-sC9HP#!`B8x<G`Qe%O2b&&EFj<Nnx7p+ftE|WUj&yjVU*oa<c98bQWdGp@-9nGa^lE9ekD0e2HB9cr;CDqZqDEdB!f@3-0b#D2x<k#2g%ke6oY_pzkl%MBD@-(Dvh%7}IKent;MSLehVhTi7BDx$phnPh`ac(K7f<ekef@)%_eB45QsC1?v!KSMp8K2zO?#-|wfmshoc86>fJ+(bG7DXYCZ)hlJO3AiEThHG-?_WHG^k?f{n%4>HhQxdtOFd`1L0Hr4CFpV_vp^sK=GQ_}F^>-XkK^>L#5gxey#ZahZ!bbB$-Py(x8)b^vM*uh8IPguq{t`G@N9AW9#N?_-@levfgvSp8|Y&U!P8gglKr-)iSy|(Qlu?aYhBO9xQewSJMrAJ;y3Ybz{GZa2-Fd4tXFsK*&Q?>D~v5=qBhR;dwuY}9&1>-ddo+5G9O4$o-KImfaKvB6c~e@IylyO%^K;PjtV2Rn3f=tD)N5cSErYbbp&PG;Kz&>)N{_&I6w3DKZYOQ;1oj;3EBT9YFtGLf}|7sDiA8S3R6pe`BMMgw7Po=u5$T|NY$m&q3xQ9qo{(e_~y4wf-&Ca({*T6ExCmo(}(?ThSgHCk4|jVa(QMdXZ$5QO=YZ68n?WikV5PJusm`+1mCwe^<0;a%eA!)!PRB^bGGYK|D6P^U2fuK-c*SaPkj_Ks!inL4Y(NgKFRugunL&TP*74RMUxRS7?y${X{r!Ns*0GXf+9gkAKuj#1~91-(y<cKuk9#~n+-B;#K!ODPnYLFev=*%7g%#0|8R%<f1};gZd+9oXi16E7|QV)lbO4iHWnKNw3=LbXB%OvGLXV<?bk+%aKNwk5$56>(VaP{aQ~}aQ!?WlK&r*gvp5K&-<<R2boFbdBxLh`JG94*IFX&5X4c+&XA8KI-udpu+FXQPaizPz9W~c}RMj!m^5Nz&DJ5K@DRDQp^KU)+=XP|-QyDqE_x<_8Vy(69Gb`u3ouY=maQJmJ-sxEu8Eo)V_>ajsn4)YhR2+Z<iv*<sbtZLyeB5G4l<p|xE3CdNg9cg#(An1{!I1`P(V9wyRiF)>BHX9Ck)<Grlrjt|q@`%dPC=2f9H_0TqFgZ*d@7A6b#^CgUl5UTuO_Jq6sCufM<WP4-Q1R7Sb_?QK;#PfM4LsB6rIKr2~0pDXd$TL89&(opGBypq%v|tsM14V(jp2E2{uNNrKGB=i3eaXB8noUpfVK5ZeogIn5In#N7SHd3K}2{9HFohxQ-dDStizEhDOywy+Cp~E=sHF5!gVbQKY0qq@|AW6v!G;XcB}t5G+C-h{_2aFvOuv%mLiRT$E@<*+9t#Axc3SNP$h1C=hlchzeYq$x0HO65QbtujCHOIdv%PJy8O80g?$!5lu)LBP7JqtF3TdySoFOOxDA2?Q(=yGkS*5+Gz||LRJ;t?CqlCdwG?KS(xhqWy=nP6cn3O;^mHG0M<;LGm!J6JVV43eC?dhKvOYtOz|@A+zd^Cx;ZmYw!)?AXm%al*JY+7tjDPC6R0RT3)B>zK!qtvDUdWE&>_@=l0C|pNR*8rYybwsvD}YxA?5B<8R{r#rJ(5u1H7y<C~<$hxN@f|2g!*7^_vFFSq4dvw5geZ<S7*arJ$umkstuY5EB<CxEfa=r8OuDN-eOWDwzgkaYxEhvjxg8w*y{6sgTHe%Q6Z|S}feu8YUuONc2iQ(>D{4)Qq6VppI;-3T9$(jk^H<({)83pp!i;^Vni$)eteB?JC-jx?QC_&^t+tfyFO5ploa#%nXxnA=%jn^&Lja<R`DJM|;eUM^Kwp0+gW@4@(6b1Fo}e0^?vkksKJ;P707jRm@I_3gIZ`7CC~b9#?glVjRxVgqg{xqNu8fxi}o`7(&4ZyJII|DCmwkRu08uqhgu*a_LU2idv0z#l_6j#v~M6#c&v4XvG8{H!RfUW?BlM>d!N2Kv*qefG*l@j=_?TQU>k=5``NhL$W?VY>TtVDF6;ihDwP@bvb4WhcXgoND5&px{_js)>S+rm15+(Dvwa3kcea<QVIbx$lehOr%KpW6Gk^2WhGKFW%2OhJm*`;^)GzHit7#{&NV|p(d+YC5b}3Tu&n6aF@<MtqcsqzIcXB51(kqihM0x(^k#bJqcm}%pdv}8o=Uy2@RifMnTMT*=Swe&N>IzS@ij?WqiH^q4pOV*8|QZr3%W|oYhENJVTfsmq|WIds1Es$x@~-@qJ3|X-_G%fn`g(Py&6sKUeH{0fU-kKi!`ZVL(@CY!4Kj=4jXvmWMIW1V`UW0V<O_Jl%#xNG;)$)ajaCL7Z8+Oy-PJ!goIiqWL&<Jb}u$VTV2{_a-zkOHq=};9L$_0_BTffz;UvMJhgVDm3)JCQgUpc#+K7!N+{T=D>E>WWTLeQlUS@GATDHbWaIUIHlIH?5GcoMK6>Aak4CGtO^C%f8aROm<%wmMB$iuA1M6j>s$w#R$AUyX+n!||c<9#r>q;yh?HI(Kc~_TK;;ck7HLXS78b=>-^1^AXb-X7P97$_oO%j~BdvZ}?TDi>RU^P`}X(|9idWKr*S@SgE1sAeLTs^$fR9qqJ4n5qbrrB!I6uLdWZ$~-KpCSf<(CjRu+he*Kb2~87Wl+*i(3u5B=<4&$6~`P+NXW?yRX*ptoA0e0n$}}BIGz~g+M}yiR~YA}NkrlcNfpc)81=NHYWN2cSg0$w;txYU7;|2P#UP2qq8dDTM)1Qyty6d%8iT_R-fqN0N4Zd;Xbgb{sR|a1C+;@-hm*8cW)LWNv&uwgy=%SiozQ`#Sqa5KVTmKwNy!O3{(C+kYND^C0b*FNC?l3gGGvKD;YAe~xZ>t4*@DUZC&a+)>KLj4P%5UJWyEp{Nk3JZgyO1_Ot~!0NVt7D3%@;X4D2w7QAj!GYdIRj2kFap!!^NF*EKa-`<3J|RtptsD^*EskrU4NyhHDgyS#QC3WlnhqowLQ65Qk!)5g-c>&u<QSS*67f!^~^GrwI(ESyd|Y;!EOQ+5wW-LZb)?Nio6ZZr`26?B1{cX1e@&5do2xq@hK-!@Uq8bHA$YOZbj+?K`0YA{7o4musVn-gM+<^td^Ij+94dtRg2EXqX3kNW&wf`akyE>N(n2fbVM?>>9)re}{CSg)m=$ii%4Jrf9<>i>_|r(yq(lY14`$Gc~h4-?JOv5XM~J+9S~+MHf&e*LzkKbXQDtVBu|6vA^97C@;)R@i(XV-!>n)iL<jy)cRhm?geu69p9#Ni_^mMCq*iW+92YRK|3aLl`V2XK#BrV0d==d|XBGv(C7C@NX<xh*krBuMW=UPp-cE*F{KKASXK=e`%K(Vj?mFDkzKO;kGRV#938P)ljQJR0x!-{U>b*L?KGA4q>0?`!xW7ZSlSM{AK=AFpMZ516pY!f5;*BJ=^h&*i*l({A<s|;kC~p$SYF~C`_P-Vjs&uP+3w2ih6@kCx`RvpSa0xTb0R$umI?c_JIFHTGH%`CvU6xo@RDh7=j65e$0(U)h7~0=#{TxUPx)<XbTY&(#g%Zz0d^C^rJrCc<ZLaDiuA-hgzC6C4bh<4pvr!KaBo0^Y5-8k9TU8?+dHjDTq{XaXkOq<3T6V2fy6@GfIGc;m57lZ^ft1(1OR0l;>rihRF)av{3h8<u^L)_S1X2WPlJX7*uZ1E%dvL%zd0#Q#eKUmui+)fo4wUNGlE>(SgZe1Xs<fxb7|_9&gEWpM4)X-Aj;y`#t@q^#+yxI)+e{94<@K=Q}`C_U>$POM?)F`4&yg>se>OBLxBoBoKlgE0@%!$r79ac)off3pi3|Z+Uu#kV!E}z@v^!?<o{aqEuKUAy86_FWu67c9W(GC;+79Y`fO%bz|YTcd~7YqcF@;m9<}i+LVTolh@0vI<DGo2CF6a&FNwy;YwEoag74jhoj`lp<0(Wa|gOlk;W=T5JhPTs8Wz<8mdJoAdrS4qKb&K=d$lzba!>ln|X_+$#6*|gU%NlS0X<TV9>elOIC^3Uv?`435uDjdM=}Af=WQ8DJY8tgUbx?Xs+~B_Q*j>r!O!yhV#CV<qT2Y=q|`a%|W<(*X#4Sv)@!v%iu{)pi0jf=+Ufdp$CQtOVAleXq?0=PlItg3A2}XDrXa4jB^kzWqBXp&pB7T+(TkTmCF=VB$7x`Dsv|@oXjnQInzjS8x$4@OBjgfFwqxKoaJ*@RHPvh!4_~;X@_0JSr1&^mg&b4l%)dH#G-=4R!iU4U!Cv%?C4*PY{RbjICS8!eE0Fo$l>vo?3?>$NOr{tq}m@0`ALc(9?<=Il|bpY;^4D-v-_okjZKPm{c%w~35h;VeV-9VA1>KkP8ZP&s|)+zT&bfE%mzc_j*;mNcV^WAW#t!26liO4nM_16P@vKyO{A29p~&9L&o-}mBV6xgiS?OCa$T1W?5bK{hU>SOJVzyBqSf=U5I~O6a5*S~4aVHNlHI)Cjq)op*&z&Z$Lm~ks#mW1UmmtvRauj+VJej+#}#7hg0fOAjlG5_hiyx`I2f2ADQsGjHKyavci&ufPRZA;>(z#l>sp9yL`Q5y?cU4gyNY~2Yem6GEF5M7mG_vTvvM336m0m4o87W6r`8orxHuvTjEV{yR*NZoz!J^6MKFI6x#LjUW~sEb&BGXqB%{j;Xo{(!A}NBz5M4rcXf2<#%@(-aVBEB%&Bz$Gu_9=5qLGZs@uuorcE;F0n8yQrX{0i)9BzUsEzDBoz@l9x<ixuMZMNZT8k*sUb$}X%CA+$jlVMF({+4kTel?lG_TsEVq#DK)G!z!uc&^z<WHgmm>XiXVELf+ON{T>ID#_^g%pSb+L#D*G%Ef?J$}A>fZt<sSnNgZ{;gpx%&J*tGt~faH5kbaDLvbNA*~>1`akVHHO-v=#%4N&5W52I6%x~Y{?i}(T2Oaj}hePMrXI8gx?lLN@eAS;ttcO#AS_l|EZgem<dMziNXyAPD)$nsh6UIUS(FHOrV2I*%Cpd;&UgN%OFX|Eg(wQrzqj#B6emiJ>ocY$OJ40-E3JEHcc!haB^B3^?e1Z=i2M*8(84+?@ec(=C5u!QH|2LR|fhDZ?sM+MfZx~lg&rAv8VB7eS<2c#LKoWr(@rHT#e_}c^KpsrU0YYZ%kE?EMBy?WI2(Lcj_)OjiYlGmy+@=;EBpN&4x)S&7N*@umnMA)CHPxt`Q5h=W?n?V^@(zDCHus-~cq{4k$<|g%bV%(4LDs4>B+mF~#e?$t-2FM5%HZ>#K5);fX@^|)?cl*-(E+Rp&iwel8xJbE=&7*nCMM2!YC+0rD-21Fx#gV-!4rJUn^tl(T*LD76)u|Of>w}k2;cF`65`FZNMJ8CZ?1gr_kBHzb|J@(cW$q5fjE+tF%U|>gda70#N1*NQ_;+Dq9LqEE!h|$i;$TlK?d_<x4E^fK4#Gcfi>qdhU3qT{|9|CR~L7}Fp2EPBtrq?#oU&(m-7tp5jpTZ2Z>l$8_(PNfsi8AbUr%qsik*k*@r|F$QMFA;0_+e=paesQ3eZcoxvE*Cxa=P-$=qM=bw*XU~R`M;vuqCqOG-#prc?kUOLZ&7(3TiC!OqkHYc{C#<gJUWjMWae>&er{p)CLp1;Ta;V0u16c$J+AK>}I6Br95{`xn9hJSn>E~4i3qT&8-;A(%X*H^flow?K&8eHu*j~ainR8RQsR`9Nn2AyRw2u4R;S;_wjrn0kdmqflc?(<9MT$2s?4%da0sZorqA-PpzGL7Od$N#*c-<+aH+AxS~-*Sny9G(wx+AhEEF6<Q=A1+-0uQ?(u<dlzYqdZcG%}*gklaKrB<Tll{U-@f=h*l|f9PZ|CCwL}h-l>s&HH+28UoJ+?$zt5CQs}ZxZ>pp+-Ulv9O$c8vI#yt|LI_v%obYrsE?EvYZG$bB$7oplKkud_QbJV~bDUhvqa<ciD8}<MzP9S+HS^g6q!Ynvcwhxcpg|Nx0YY*-z1Vxt8GO6U!px^D1;(zDNR1iix3p*5X&S+Bb?EFNoudsw;>w`9RH<L3XNNVfip<FBP-7h?lLmMwohWpR_X1FPgM%MiEUU}2MY7bfHDw;Wc;<`hEPyNt6o6F#QqZDM(xP}cLr;eb#>W}RA`W%>K3aJJYIWxJYntWEqR~RAgBan68bXZf?AwH=>DRwk2KE4I2t?cJ0ca?lT!52bg-sjgo%fj`SvKyLOLVSWT=M5J%A4$I%=3YVS&|RZNOD|4lO<e{%kDv3kN~A<8buRdeIC7LTnWMIDC$}*!zSR&&r>ihSMEL2r=$aj8`Br2DS!@jcjVSi+m{?G)=bOP9&EI>X;N<UC1*(jYZiKMyU>qRsEOOWs@gtq<D-LEkH?61$7q9@S?Ycl&^+~yyI?EjNHkOf5;;=yc_N$HDbd4e$8a{nl;(;Zv+vFKXNWaZJ+wMvAWyW@!!yLZjJY>(Fqd7^2-r5-X#xuezFw7|{_6~ms8_wu4)#rD=#UP`q(e!b`M*)DrMrW3GNQISw3nX~eMrM3#WLZDj~`KTc7o;i?+jXunafmnMF6)p%Z;7u)lUerj74Tsq1&azeF2K7<~0_avC2#6T$AeHbt#9mT#+)|8w)<`y*E5e;B3hbkkd45aTT${42gnQ(@Yw9%Rab?gJf7L!GvGL6eR65pqzt9LV+nll?qm<DwHT_0K%im71&*Xpc)6M1a<@tMoKG6giQ)_G9d!DF%x7BoP~B;1Vc$aNF6EHuT=ZgfkhmrqQ|EuH&y5g2&45XX#wny$W61(`NRCX90l*bgG4zXQ!=z5P$TytNP=ZW2{4Q@RRF|80OSH01jJR6m@>s?7(~!hK^2suA{zJ3K<v}*;7;^Z!`0>u_qkHi#o0xotHB_&T9${>31%>FQPa4S=I=+P6Z%R$!R}RmpUK5XVIL%ZzP$IxxCCfGPM{2tIV5-9puI?sQi@Qu`<G<c6ex1-`oy!UTK9oBas#cVEcdBnIV3nN5PUFkPA?D3$o0a^Z<cr~|3CQO3;wgtQLp{oe_TX=_5D!NAh22enu|Y+P<UWbQHvt1YE=IvE>~qR|7sPCh#-g{utqwjIoEdO5`Vub<5U)KvXYWg>>8TX=GL1|`S1L<$1w2?{hL_^llvlpVh9TeXHwz?^BIvP$^X{kBkC~)SN!*qedG$U{kG6#I@TJDPLo|b7phZFy0wt0hqbU2Q?I{9PrvH$h-M}Vz`F6WG$tqy8xHv6nef*(wxa=El4dLYJ7Nd2*e%WeIJ}F!KBxN*!q8K4e^-b;NcN8IL^FP*ID>Ng8JK?o&Z6{-5epA^K-w%3(P?#sSwEJ=9#Rn6NiafBY$^a)vjzmP9t@OQHmWhJ-_|>{gK8jx$A5T$=WU&BzuvpbtrY`ykzynP5K{&fAfR~vng^53Im)=>(o6n*VK(nPKO9s@mSG02nT7}?URc411MIRSf%TD-3E6GPgg`NZBNK=f-Q+8#kJJgyZN>En'
  b'9}9!PEW*p4VVoX#(zsD6!{o@htUN`HtU)6`ZJYGK$e5GG@2v{Q4Rg-5t5a(PlU_mwlQ~KPcEhK#{c=UlBB_3Agpmb>UrxGtH&+ByQ*AE)>YEPx!;krY`0k&%zt_=EIK$pjwP?#LQ7DxQIF~<6mW>e1s-qT3>!l9vr4@{Xd)7U4C{!sJqAo&XSZL^QpcpmReV$}pG9tI;J0NpzDg~DA^&@4tI3b{c!*RxhPBC>;vS@;z7fcihnVeCK8Abx5MaoZ^CiPu(evA&P30i5c7LDD^#pvfh=V8xCNIvI$0MD3k&`D9ml>#hMW}vqhspAR&Hz~#+S1WfX)CU)kQi3oJLKZIau?@dlc90jYG$FEXc6}5}0#7KhJ_3c?XQKMaygnTKYsMUAH!dl2(}*o%iz0|5w+qIiL>!!W-UEvZJL-;)!@d?B^yv*>t%@3?z?g@-T3G0HvZ#^Q)6(9PJWV#U(md#vRJe8TTx;U=2qM#0L3~Zf#Mz$62L*{@&PJX(;N11)>B5@Jk7#A4IdzLG6qSMsT2M;DRa;c?{d?+h1VVm2NznLaN=U`j98_@a*6U(QE#Q3KCdQnEQ8FY{+;i9jb_ClPeIO$c9B4WHBXrYl#Vh~D2df?&TJJv7yOZ?i=XkG!K!QLZkCegTV%d+cFn63nuJXMfogA%H{-lYa9eDvG(2ikq?;Hyr$dg2%>2)niSdyrQhYZhmzgt9vVq=_F*m;+t#*=%s>#i<5^Jlbotl}R6``KcHEkjqn{VY5B<mZaGal!=~Kc(Wa=i`qN)!BxhLH0@lQFtI&^y7ZL_~`x*tII6GLGa4stBF!y1UqM4bNPXP@$po=dL1=~9yehfo$jDH5J9zthv04I!o%h91JPk->bt2xj)9yq71AM+14aohNo_Bb%|8D-kf?a~cc)A%&sWnarb<J`?A&<3KZ&P<I{!);XnucpOz<btEa}ffOmRFq&t@`H`0q#idV%GW#g?ktnh^1&i!M6R;%~A}1>kUJqHGHNZq9Y=!if5+c9(hNhXtD*0Ybpyd0&qj7L+vYL5tZ9buRWrs&0n{h(BuPiwHJ0AR^?#+(U)jeEeO!B&Mk$wka_!r`-Y-gfR-qNR02U8l7|c*0hlLo0L08x<k&tc>rfU@0;+;oyo>%fn#Lb76nuL_v_!b6No=6d!IH~^oEVew|zjEH+t*#M~dqAv<sGsZx5|f3KamZlRmYi)R66%kNDyJ^U1pY{ZsgoL_fky{3Sov^`B=>oj66|48XEK;WYpEss43!J9AXYs^zk@RSV6K%$_n9`m+?g^F-P-x4PUscLxCf;?Fk$T27ifP69@CWG#61C5mg+XfA@Ens(k$)cDCvSPo()?wXmAxOu%{yscD39jGF^C}1D+xd8D%52epA18PM_+%$kRDE*K>{}*yaI8cz%P-FQ'
  ))
  require(len(data)==2174516 and max(data)==1)
  return iter(data)


@lru_cache(maxsize=131072)
def triple_ball(x,y,z,h):
  require(x<=y<=z and x<0 and C//4<=h<=75*C//100)
  if x<=-h:return 0
  if z>=h:return radial(x,y,h,True)
  t=x+y+z
  d=isqrt(3*(x*x+y*y+z*z+t*t))//2
  def p(i,j,r):return evaluate(i,j,r,True)
  def base(r):
    return 2*(p(x,y,r)+p(x,z,r)+p(y,z,r))-p(r,r,r)-2*PI*t*r*r//C**3
  def outer(r):
    if t+z<=0:return 0
    a=p(x,y,r)
    if t+y<=0:return a
    return a+p(x,z,r)-p(x,r,r)+(p(-y,-z,r) if t+x>0 else 0)
  v=4*outer(min(d,h))
  if d<h:v+=base(h)-base(d)+2000000
  require(v>=-7000)
  return divup((v+7000)*W*C**3,8*(PI-1)*h**3)

def price_motion(more,after,scale,lift,den,last,moment):
  # Integrated corner prices over thirds of each interval.
  base=[
    [(42,51,644),(42,51,621),(42,51,580)],
    [(49,58,647),(49,58,624),(49,59,587)],
    [(57,66,650),(57,66,626),(57,67,587),(57,67,535)],
    [(65,74,652),(65,74,629),(65,75,587),(65,76,537)]
  ]
  demand=[[[3300,3670,3850],[3480,3630,3860],[3930,4120,4320],[4330,4490,4680]],[[2810,3180,3510],[3030,3230,3440],[3560,3710,3920],[3940,4110,4260]],[[2350,2680,3080],[2680,2850,3040],[3280,3550,3690],[3670,3810,3960]],[None,None,[1100,1700,2150],[2480,2590,2670]]]
  second=[[1500,1870,2320],[2510,2750,2950],[3500,3610,3740],[3940,4070,4170]]
  require(den==50000000 and last==4050000)
  results={e:[Q(0),Q(0)] for e in (66,72,79,95)}
  left=2386015
  for idx,(right,p,w,m) in enumerate([
    (2801192,more,21600,225),(3205000,after,29850,200),
    (3633000,new_price(),26671,190),(last,prices59(),29716,185)]):
    rows=[]
    for i,(l,h,c) in enumerate(base[idx]):
      e=(66,72,79,95)[i]
      g=Q([182,206,236,318][i],1000)
      depth=Q(e,1000)
      d=Q('.288675')-depth
      slope=d*(Q('1.732')*(1-g*g/6)-g/2)
      require(d+g*slope>Q('.28867601') and slope>Q('.29'))
      a=left
      for j in range(3):
        b=left+(right-left)*(j+1)//3
        require(a<b<=right)
        factor=2*lift*scale**3*(moment(b)-moment(a))/(10000*den**4)
        if m==225:factor*=Q('.95')
        x=demand[i][idx][j]
        z=second[idx][j] if e==79 else x
        high=Q('.577351')*den/a-Q('.2883')
        low=Q('.577350')*den/b-Q('.2884')
        u=1+int(1000*(depth+Q('.00000001'))*den/a)
        cap=1+int(1000*high*(g-g**3/6+g**5/120))
        cut=Q('.04')
        k=1+int(1000*cut*high) if x>z else int(1000*(cut-cut**3/6)*low)
        require((depth+Q('.00000001'))*den/a<Q(u,1000)<Q('1.732'))
        require(Q(c,1000)*high*a/den<slope)
        require(2*l*high<1000 and h*low*(2-g*g/2)>1000)
        require(high*(g-g**3/6+g**5/120)*1000<cap<3000)
        if x>z:require(1000*cut*high<k)
        if x<z:require(1000*(cut-cut**3/6)*low>k)
        results[e][0]+=factor*x
        results[e][1]+=factor*z
        rows.append((e,u,l,h,c,cap,x,z,k))
        a=b
      require(a==right)
    partners(p,w,m,rows)
    left=right
  return results

def edge_terms(price,more,price2,rho,L,eps,scale,lift,tests):
  # The clear radii are tested from the outside in, at most one
  # shifted vertex supplies the whole set of blocked gains.
  tables={
    66:{25:[1550,1310,1110,930,790,670,620,190]},
    72:{25:[1640,1640,1430,1230,1060,910,850,660,400,180]},
    95:{
      13:[1643,1808,1937,2042,2125,2184,2231,2266,2290,2278,2172,2067,1996,1725,1503,1361,1221,1102,985,879,786],
      16:[1643,1784,1890,1984,2067,2125,2172,2219,2172,2067,1937,1678,1455,1315,1185,1067,950,856,763],
      19:[1643,1760,1866,1948,2019,2078,2125,2067,1972,1902,1631,1421,1279,1150,1033,914,821,727],
      22:[1643,1748,1843,1913,1984,2031,1972,1854,1596,1373,1244,1114,997,891,786,704],
      25:[1643,1737,1819,1890,1948,1878,1819,1550,1338,1196,1067,950,856,763,680],
      27:[1668,1762,1833,1903,1868,1821,1540,1327,1198,1069,951,858,764,682],
      30:[1643,1725,1796,1737,1467,1267,1127,1008,903,798,704,633],
      35:[1643,1678,1396,1196,1067,950,844,739,657,550],
    }
  }
  rates={
    66:{11:56,14:52,17:48,19:46,20:44,21:38,22:32,23:27,24:22,25:19},
    72:{19:69,25:60},
    95:{k:face_rate(k)+48 for k in [11]+list(range(13,36))}
  }
  require(Q('.000009')<Q('.000016')*(Q('.866')-Q('.285')))
  require(Q('.000009')+2*Q('.029')*Q('.000016')<Q('.0000105'))
  require(Q('.000012')*371<face_radius(11))
  require(Q('.9428')*Q('.066')>Q('.056'))
  require(3*Q('2.6')*Q('.056')<Q('.816'))
  require(50000*56<2801192)
  require(Q(359,3522)>Q('.101'))
  require(Q('.000012')/Q('.011')<Q('.002'))
  out={}
  for u,table in tables.items():
    inset=Q(u,1000)
    jmax=max(table)
    require(Q(1306*jmax,10**6)<inset)
    require(Q('.09500001')+Q(1306*jmax,10**6)+Q('.00005')<2*inset)
    require(Q('.9428')*inset-Q('.000012')-Q('.00005')>Q(1306*jmax,10**6))
    clear={0:Q(0)}
    cap=old=Q(0)
    boxes=0
    for j,d in rates[u].items():
      radius=face_radius(j)
      require(0<=old<radius and (not old or d<=last) and d>2)
      last=d
      m=int(1000*(inset-radius)/rho)*C//1000
      sm=min(3*C,int(1000*(2*inset-radius)/rho)*C//1000)
      ax=(1+int(1000*(Q('.000012')+radius)/rho))*C//1000
      require(m>=810*C//1000 and 191*C//100<=sm and ax<=429*C//1000)
      require(2*sm-m<4*173205080)
      boxes+=pair_boxes(price2,max(C,m),ax,max(2*C,sm),d*1000)
      if m<C:boxes+=central_boxes(price2,m,ax,sm,d*1000,True)
      cap+=L*(Q(d,1303)-Q('.00145'))*(radius**3-old**3)*Q('.0299')/eps
      old=radius
      clear[j]=cap
    require(max(clear)==jmax and all(k in clear for k in table))
    results=[]
    prev=0
    for j,values in table.items():
      require(prev<j and 11<=j<=35)
      saved=Q(0)
      ends=list(range(j+2,38,2))+[38,41,44,46,48,50,52,54,56]
      require(len(values)<=len(ends))
      x=j
      for v,h in zip(values,ends):
        if x==41:x=42
        require((j<=x<h<=41 or 42<=x<h<=56) and v>51)
        boxes+=arc_boxes(price,more,x,h,j,v,u)
        z=Q(v,1000) if h<=38 else Q('.95')*Q(v-51,1000)
        saved+=Q(3,2)*scale**3*z*(Q(h,1000)**4-Q(x,1000)**4)
        x=h
      results.append(clear[prev]+lift*(saved+tests.get((u,j),Q(0))))
      prev=j
    results.append(clear[jmax])
    print("Edge cases",u,boxes,*[int(x*10**12) for x in results],flush=True)
    out[u]=min(results)
  return out


def corner_splits():
  data=unpack_bits((
  b'D;@y=04oA4001m40V@J70ssRq0{{Xm11tkB1TO<C1S|vqHY)@!1ur)-H83(T1S>c*1pqQFGBE`#G%P||XgM)KSte6i_hIzS03C*W0Du4g_z)le|Np>Xqrf~5N}O`NKJ8ANx;xx??akfyxu=qZCF?=-523cZ08n~p(@S6h+Xq^e4$j+vh!opxTWmh(VHDzkkgo1)l#P~PpcQTBtG$NVLsYD?`Zud8j^5_>efM)-jdimtZsI+Cp5I=NuCyCv+w05UW(&RUuf8$q-0R-2z2|z;J>K_EFMDn7>&f#BW!wXy?SKujK%s5E*)Mb6x5wXo$};-i_uhNCrtY@wx25m8_n!lO&$$QQcixT0xt{l)TYFaScOP<#-u35uxc5MHdcXkXt{PD*dv>q8e68PazSf$z#;oSvz2cxLUBc*n_uD<~_WS1b;&e0s2Vs4+UApx5w~KbiL+SV5R{6(vZSHlm6m0hH&Fm5E-QRda=XJeXd*Sx__Te?X^3I*xpaFgM__x?}``xwHHQXKT?@v43i>3?H?eAybea-Rnwj${0_d9vV97^R-T1)Sl$Iq{J?=G0{J>6Y(yGyyBZ+!9Y^WJlOH4cnei_c88LG|5xd%Wx2Z=UB(_4j@8_TOJU-0e-f<KBANhNqzcFn~as0TUq*G=%blQ^*KHXn_F<sZR}1F*FPYr;{W^H4Kx~)lYdcX*Ex3hMF`CfHcG*0s;hzc`4-7^#A|{8hRoj0yP3@Gg1u@8UO<c2#5%o0F4TJQf(mA)X)IW?m2!x^Je?BeKDLg`2O0j5CMOpR9_&2{Qe<6^jXNnrRCb6leK^KsH6T(Gm#@S1RwySBOE<2@Y=+$p&!<d=lzc25Hp3ATaR>oo`X!n@s(CDh|QBk4091T2gP4AU{YT2oSGLc`amu7gyc63uI&nJn_z~pMMi_M|Jv++>3cM-+bQgt5q#x7s2FmaMT#VRV%CJExt>jIw=Qk<j#<2k7`@E4vb>rcm)Uy}HmqBB%|TB*OBco^F)<CeYd(QNME=kqjUfs?1gDi+>jKSoz1*4hht;d`;@825|2D(J;FR(rG$i6`qZ2@>0zk?JpwLFy3WW}CUvSQD)|wg-VuA}5!Tm~t0Tt|H)?9A(jTLsnfglD?f+YUR)|W1}SHR7PDu&U}(090$Kp|C<HyY@=zvPM_5XO;?lT6FHL$V~quEv{UV?<Axnb`gL`NHOgAdoxqp22WfO@`p4LIwppI)P%)mR<IW!qIJ_ih~#q4uC6xQ$!y<N?#(MPnNRuawd8dsG8@OF4z|+jRk{dR}H}r3j|q;fPTe|F=i+q7r9n|MJ+8t+qB^XtXFLaYlA-StRKgB`uOd(j>iS#Zx>yv-*iTm-7%nnP{|-O1hqsQd+$B;tFY(E+k9Xw^QS(WpR_)2Op>(2wkWbE1Mrr*7^mrnuS8M$?zn&ne=9U5To6u*F-#dG2t6ST>`1Sp{Ok;YTC?9?+;M}k!vb)HRd(aQx8Hwlu*b<@czekm*tJ&S&{3t=yad-Lg}K5fT<f;8mWh$5xv_M^RR}Xu)_b%Gv@RKl(2L<9y^_RM)})bbCT1xHv@X@8U1dmN?^^6}sh=5MefYXWp4M4#M{Twn@USTNm%LF|KKiPcQ0yp;8q7c-w+)_hc~rLH`DKdQ2P<5e<nT@@{RT0Q$LI6>FX(^Yey+qH;is5C599wHaJBupKmPhGNrH4mg?3AZRonm1+UMpQJ3J%*>;&Kc!K&TWD+eb&Klu;+%{3kV*|IMq<$b2Wc0Ioxc@J|$!o}~~=8qbA9(iJk|7j4~O#g^MqNTbMAJRqn8SojXaO9MKX#xA+n-DxRbusxkc|uS1nA3pFIbUA%^=m|8ZrfNn<IwMng<$ECBI0nL{*6`S1*$1`=#Lz%k&T?;;?6s5N3r*G5gcJ2i2xU^2-}Jmj^<Nz&^v<XDBIW0?~osT0)A^)pMTso`#KGD4i|LXfyfU&jK&E(d=+{_&u_rkYd`hwKSfc!59NcSoveHOuh+i386&_@;yu5Ui=yHtx>CdDhJVEJv9&6^)S-`k`usia1pLZ$_~C)ZkfW8_KP+~0zVN%ws}~YEsDOIEW{gqg(9X-aNqEIu;p5v!UGu6shWHKyY}kaXI@kU>_*crp{@p){IPw_w`qK~DfeRdM2fIXI`rm$s?BVzFr>QlN1Coc@mOEh4uNCgkY_+>vztHuLis^)pqQ5D{=m7j%TXf2zlGas#y<hL~@5UEo2S1dYrG)6m`cMm6kSu|DW&T}u=!f@VXdovi6d~pXN;~}0)OhA{vJXR_<4FR{9qMazv{fyOEq>`Ng!n5Qhqs1&MLHvxM1mPJVsl-5#eGbvH4h4ALAKM-&Z+&%ju9>Dmv~H&r{Lw!Xi0Vn4~lG#*7!#=7-0_s<>xPp-RjB&d{-B^It%an&pQUg*v-%MGZO@0ztRg7BMdbtgP`IB_xP^{>ehJpQ~w-WVy1nW#NtTp(IaG23E!K1IS2j<n}GJVn1t9&mZy6<YrDK?I&4R%pYsZ5^E>))#Z3<TIgKyMQcA~a?lHvi^!=9SIqR{Mu!P2Vw1^EIWLiuji6G2HMF|kjU|+j4;vYdaAG1GZEx*iAXXh>dp+QjZ9^G*sne}8MU_gc=du%!|_-3)nr~@rmvoGZO=2=xXC`1NWYbg#DFz~|uE73WWALxDY`v+Kx&dw1Y&c4Oejz8ikxfpq4kK>Ry5zzv#UC0&YnX}`mZ_23B6vu&YMk-1sMkR>=+z2Kgq(i8`%x4ecj9pYh4li`<)-W;dRT@m;bMM?(8>Pcay1j}_ZKDkp=N8Qv;v$%&Bd?=MAW-MK%dGz(P?9J9-%HPNk0f$q*<<<VsaI1?SQahZjHJo!hJ_De^R7R=tMKOSe2Z*9L?C7p#vcit_@PGaF`e5n8skg`16gos10JcWq7=hA?<gY+%ncavbltJA`+OPN#?C4w&V^%aQwlA?Tk(7um4i24+E=%?kzXx;ZXIWaz6#(4hD6r~VFYD08H{3<S}y}|SpR4C^tI^uXGUwxM)J5UE&nX(n3h?$c`hX6Sn0F%`gi($aeYNKM?@D6Jx8aw&%-RDtdH?b#1ZiCjeJL;^MgQ_zrCNlv8i*q^q^cx&_O-3q~rHX?#}1yjP#dXGg*jsZL3%YwAVjfez^D4=XCo%v_!!7O)hF*oE3Oe{W55jJ)W#en8DOMn6%X;m-|=y=Q`-b9$SEVv{mGl1>-_|Y5Icb>FY0jrAE9e%bi#L)D4*9s^dy>`$gZM=gNF_{PA+VJVW~DY+XGAg2sl1z-^IF_2d0NdI--9Xy3JU-*76RXvhSao|2Z_{QG}=BQ3pCCdp!@#9U-uJ^31oqiTA;tIliJs`=R6a5dHL{l2*=^U|plq%}M|F;?&o_h__;gRVkyPxSiZYUeQx{u4h#Sy^a0>_};Rm~K60frTF*4Dvkwe}`m79uZR@eMERrgEsIjS}u8#PvdcveSL=A*w?Ytx=#)T+KZq8Ua!_ZU^`z6prg<9ZD5tKUekCrVmAI28XY`7Q1~h<&&P+-62*01yv=Jg3r3N%Q4KUk#tou2*W;dWYgjqc1#S18G>kCMX+mOXX@5Fo*B{rv;XVsCGsRZalBOR1Gf?J<1cN1B!IxG8M=BvsuX2#0+vu<De`@+3yGH#SfwGApl1CgYFDQS#`&J}~2ocW!nw*$9=VgwQmhgVYw4buOCiIt+F_fYsGDGMHV5BE*F^<SYQK0<Ue0b*mCd@ee@pdcSLpxSi$U3&w_ISY#ey#{T^l(6a6R86Q(RZCciw%49O3m~~B5a_7uUtY=Vd$*mC%=O4esqvx0CAxhohL}Cavlxjp;RajE|ll^XKV)Sa+j;$IO`hWtUb3-uR-9c5h8?G=@bun9rqq52gA@UmD&nbnnv*W>5!!-jT_O<vP2?vqk}0ap7WgEpZmTvAM<ADbt7H+qx`>99ShRLBEsavKQ52sD<|n(8}qkzkM#(B!5^IHqCc+v*W1AIGd&7`ymsEdft&4*{TP6XjI4>)+opwtdPgpyf2lvw>bcKwopS_E+-C|hXpRR)9vFKzudC}*`^HD4vpx^I{x$pGWD9{_$aG#>`*r`Ez#VuQ0y<SY)zH>B+B+spp8~ER(eeJ1EWHzE0~d3Iy0iyN`M{xE$tS@@)7}D=sNd_Ra9Rkj?d%><0$3s=(dvwHv9rZ_tg2=pY-*#n_PtG%g5%>^jVovv_&&@GRP8qelY<p?Uq=3hL=VqBb%L;*2gycO|0GXYgxnFamyg%h9tBU<0+W-y=qt484!L}8!a65Y-}vej4}f<08e_Y^UHIz%wRWTsP=ChC&`;q}uZcvFGyOB<8D7Yt!YE?r4|%8e&{NmHtlZTheOKZgcNeyTfysPQ!C+DE{-Cmwy~zXZoBx<bFi8F>VT=(9ne!iIA?|baEE>%trYm&!OdZ+>Vu;Dj${|AxsAPnBsiAqqhM8dfT|2o3Sg7hziAa>7P6t<@2zf5>iSk_kD!(U;XrhD)Kf(Gj^gZRX`>grr#e<zxf(ZbgtcjMyIvam(b2Z7XmYLhE0}Mvcf+InT(8IL%e1TCD`MbyIEJD8&82#sE{wjJVYw-u{@j@oyZ;y2H0X=j;K^YV%;td8d`MBy(d3b(3Jv4jJK{b?BJi-Hs=sm)MBtJH^Y=DH<_xwAsvu5XJeEUA{s7jY}!c7Mln|}G%*FP;Io!prp!p(iWj@dqNUnn-gFR@{hoJ1lv(_`)FW!IY!q#PReUq8L6*XX9vxTft1u=u=$+>)OO`7M%s)3S)|mQT3FCF~)Lq^~ydn!3-K{LWv7L@7^orq`2vblIgSb~!y7XhAgza*CPXr}M|OL`7-KLGH;@>u2`1SXh2r`s3gB_0IRqd8ek^Kqe`ss5~!m^_9z0vRk|!T*di&cZcoo0tN6+$Cm*zFh>qm`0ZBnzV2_+WBI}QH9A(P)-Cb$doNa_LXXXd`{}4@h>G6#HzF|o;Q}6Oo{*)w$D!Dn^t_Xd@<ejqH?J87wpt<d%69kHJ#yzHg!L5FX31!_|EqpA+tm8~eMbFNdao(MLBa{W!EQHq%o}c3(WPR99ujy#gUK?A`~KkrKHk2PKAfg=O3}z)4$y!2fZIlVzn?m_Zd~I)@7Zv&gTiOn^qA`hXk36iC@VZfL50AP#J&i!Uf!U7IsZa91l~@<ugpJdA5&ioavMS|>?aGxPyLh+=@b=BGrT-XcRxg25(pp1tQ{=zo-fB;PQ%P@t~HYWb8jFYq2)S|IgSm>oA&hI&;DxB9_Ub*vXR(r#mkcJ&M~}{y8m2dTiu}fE&J;fX9N0aIz%ThOT+f4;(;871Q2PIZ<J=4_5TiCQxNKq$YoAGKcwv}L3jDWHe2pDR|)(>1ppPU;}yM9K;;h3qG31MF&FJf9W$!eDvqufbj%4LEKNk1qck~uK9AAV(|hWfTto7P+dtJ-c^wB?R&B={YTkCl2$auUvXvRY!NNS@Ij49JO>esaV&K*;MK0XnApZrzPSqc(Jr>;%awv`ar_USTtm-Kv*>}~TP&uRJi?b*Bx<+1iJ1#my?=$f&;xDgLx4vl8jfHX|K>mIf=>hKzssOoE77WRJJ<8w@2>?ozD=?yR!)um{{qM(uKHf!TID~fn{nx)ct_X0cG)(dMoqav``Ff!FCVkw(k+ywg0iSt|emyB<(<Id`c6Ct{a`V7a8XRJs!-NTC{O9L*UUL0)7wp{H&zEM+<@yz@;YN6hW^gj!=8h(fN2NSJIfxXMAfi=xo`KY6;XKC@kC7>}W9uZWN3R{_u3ImZw{3!}*T4~L4Lb_Od{58<=$h3i$=L}iMD~>{;yqqy9YV;2=|HQocM*!b+PLFiHMo&A%hd<^U^jrO%q*+}Rvtf|tK!+aZ0gJQf=o#4mg+%5oIjp-fOWSMnoyzWA)#jaduIFF2kYLLoFweum-uJ*LG*lj{(5A8^R~a1>psV%Ux9{%+e``<PjrL=2p2gxDIzq3)&$KQ7>9cIKpt)ebo|`|K{MRTD;FosWwhDpc7nehT*~thFkCcXe8Jr-ynhI#N6Zf|iee13N8~Yi87|1~kgllSl*UhZosbgtM{e{&Z?g-YdKhf~#4ojvc`DgR(JLp@OtSzDG@gwLz^_uGj5aatn$TdQ$Z6CGpuraWq&DaIS{4Wg2HAET!sOU7OoZKaU)=wmI@b$EzgHT9e*T!NTzWx|qA=l6P;<}Y_K?DP^WZ6r$A7!@mX96t=WsKOn1-+G+hXWUxgMKoi38mK-tC0zVYbO2`$Q?`9I3PrM0u0NdIOeyC6Vg@_-4&JNar5Ej_=CTw+qbzKR;CQz(^Pkwx`1E{xhEmpSQ1Ad6pw>pzbQ@RlML3u~M-1%1@O{YR5i`<)LBTKcJBd6oBb|pW~qLVBkTWkY&rY@W?nKgnZp1n~!|IQ;1mKO#R~hIbN`=a=m(+O4^@h4^~+Xi-M)2h#=3a?Z(Fy*_G0(o=6AIb63o=c$4q%201=TmaS#8?$wUygZw1|kHImPaGdyhut9R3*<pl?%s<_~grNg|U~o13de7n))|F@5i|yogtov9p?aoa+p`BNV!O&!>thH7FU^SI@ZT1Nng=A^P0`#_)Ke>jo5<R{i$ngjhh#*;QC!kY}`-br7oF8+mP72|JO6<WU&yrzsw;$hM(a$quvEJ~!@f2H&Pc>9b8BP^6iw!Uz(i~SRL2$R;uMq>`t4`LJ+NHA4N0;Y3MAF%(x%q~OA{HH~tm$j8v}GA|We=PuYQ>yXqf_fge_F#X|2MDiK@OcO;<M|njjmLFN3?XoXc(31d0@=K!?Q6|##YF_0R%lW@<zGsHq&O~uXlTWRP(LpDaSufns${9{;D!xeuK2rCwDGNd-a12F`R^nBfSba2#Oc0ldM<AH4tgV6z_`@DWYNC^K(*@IBB*~Yi-^u(-(>xoKVcKL`7oj&$N#c5|268w=DeUaIx{Fu!<u~XY@ogdCX|PVoDxeHn?f_m<}6z*IQexRzfCL9Q5VcY<Ka^{4mjrN76uDAAP3%2kPiD#Dg#qN#b-x&OM)0fu39P+tWV3jBefb#zE)W&$uy#?up0NQ0UVIrHy+o)P%$4y|3eM9ap8K?SRWH+IY^48x&f`&=Iua!Y^0d@45yyu)8$2%RQ-QLi)zKu!hDNI)H*N0P<=*=evE*7_KR4@4srxvU=4z4r9y5eo`9Aa?;so$Pxx83)Dn^%>_BWvL0+-m&{)*u{)+S$l2@Y*ki{nA9;izf(qh3SDm4!FHlC2KIgvC(*K?Jlj?1ul>74~SM;K0c}C)iQB*fU4Tt&FvU=kWOj*6)_LV1x%u#ee(#dSm&YCJ49IItoA-V|~Gtm@t!!{>|k+Gyj08~Xvuxlo>SJCKCeCj42n`VIXhdnd9A}c$)>z{49+w2!avJ!eMT(GQ{Loo3rpQ_EnT_D%v)G*OLd0DLFo-RL+Zxa+wcl7h~=Dpze&eO9Gj}cv&s4Aa`=-AiGXTHiUBzaQm%Hq|&ikQ|*@8i+}vd3(v{><9ha7e^-n(|iAlSjQI{qhMn#~%Mp{mRzxv=wb6Azs~9Qh+=kp6I(u?)$_y8<fI?5FSJFThY44P?#)0H2psL<PA-}7viszTNUA9wPvv98U%hne~aEzr+xW}x_Bx@Z%TApzPq+dzLFZJ^Ib2MKXTI5eDbG0H3-S=lDo+aFoJIqW?1D_kYVSd#*hTL*Px9!h>X^>#2NS@9v2C6?J*y$%co{78MoCz8oYN`h)!ozPn@lj)^?-MQ+2*9_SEIREV@mjNp;5C+$DHeAF4I+%T#B6`J(`Hn*|!Z_Rdg|dD23mO?Jvc0>@IlD;S<-4SL$p-ugFyk<%TN-Bdsz<)FCC&XkFCcrO`Oiq@Dq6B*&)1D9?3)4rJw3NivotW=S9brGtTOWrqMhuW&SK$x}ivnp9u(~&jQpVi(td`wI-xGkh8gdSgwx#%!Q!GasJ4})DdnSD5N0`4;0L0L4zeIqc+%AFdW^o7sm)8p|yc2t1t7p8|Vlh#|`k$`&Ou6)-O1Z1G#vhA;_U`}+HX;|CaIV1fSHDUpp;%_1elrHDYF&XXD5d+#NhPFv*tS9w4vng8Ld*@->ziq<#Ph`PmS_Z*A)(Dv)K(Kwkf?dURP31mUx%czE*I!c6O89+83%+@rM@Ett-*%UM-JGR2@F7#BB-VCxLR~t^$`tJ-aE`guw2FmG!B%jxs+YnF(u`U%4G-SB@1$*iN<uWkYm4H0yesaQ6kCRm5oem+D*po!bzJA|4f3jUe9g=A6<3@-fgDPrR2Kv;A}a+M>lyeV*+U14<Ww4Pp}t=NImipJjuL*DCQ>Xq)a{9s31LYBH_8kWV|xWpT3}qgy;M&M@}UAb^r*47);Ak=r`KTk+48TlBs8kLu;{}fGQM-C5$gkFoweFJVd24Dm#K;HK1!<L4k3GLT7kguFBfW1SAkPPK029yNR^hasV8|%5Si-TcoqVpr~y+cF(ed{07wuj<Vlpe60H?XlprJE;7S$7K19S62mv#<4wh$T;sB=KKAbrzoo?qQW8$%fa%kz7P!N-5WkJ=jqf*TB`DfH*P<E0L;M^|RpmTG>_%!HBZx4s#E1n=bpoE~hn;#Q0bU_W_n@{fJecMpqj^7%pVP52K&C&68AAK9)Wj4wI2wL|mUNJ)i`@XK!K9Wpvw_t{loJ2BRg4zd9>Z*qv--(TJ`uFv7)$z<nb*Ihq+I*aXH|(A_x=*;&acEO{c}qDiz=z7KI7bksl#aI673rxXju&PFOkMtK2)`&t;|Xo6);FqzrGAZ@J-_*<760s|mA*N9+2@r_Jvj7;<@aRh7AfK{(<s1O(}`5x@#D%u!J&T%44L4Rhg4B=Ji?ktK6faTk-2isxnCcxi{c{n&kNR54Q*E$kB6=}=yQ}V*-4Wn7L<a66hjr=TRTdSeeTY0Ixm0JznI1vFKKHhrp$k%v3n!avtEnV>6eFyH`*>UE7PVU0X*e1)~k@)OFk0l(!xNw-}{cZ$v#N?^Cvp~5GG!2u`3NBrL>2kt8Jd5#Xfe|{CTulI%~5(T=*!mZVPVqXlz7cs?#p6l8<-vl-ViLKh<S#n!8G5Yys6*L<r`Na<)SVi4Z!;4O`}WKnKFknY!mkR*g=m_-RtXB$y*=lXOig_?$|t!zpWDdgf%bf4gJ|mOwrny{sy(T6I@3FI_Ql(u(NBPYn4u{-L9Z==rgk=bkp2`K@GXf*0a6Air;qby1v##2HXs$2_k`8Y96)$vhe$7km{ezU7U6QUi2jMoZ2?ba+WYb|TrmWft~P#?8(0vSPkHU!_IQQrVfkY<m|(#Oqnvo|E2>dw-iODEKl0drER=vN)+$FnFtX-koRnqx@366353^?%ct=HoY+o6`ovR>{Uc(G9k?qh{Zv4E@bgL{qNLj?SET``aHXuK<$DBho%fMmWL5?&4HS!B)>#K!%uYHcG_<kAY@i)Vq7bg7(o+!)!2NoB?IL@es}M!^e|Eqn5kKo!UT=@>S!}0CYr%PPVSYIkSbOol0Pl+@#8NE83gSy=>#_cBDh8PE@1M>l#7JbBH^9^JS-wX5qZ0b)5NDR2;f^`s9N~P3%`o;F;BQbDdDLlkYlnQ6Ka{kL`v|kdg)li;Rqvwz!*k+)Ii{rZjpoMK5EV=%MMu=z4m->#bu_XbA3#{leBU3()(k+vK)<)J6nd?GQy(Hx;;lviScv*{&HFt<cSJ3$mt1x!}-m-?^-fPsIrM#Q}IoH%kATftyOA%FPznS1|qCJ7W3w2G={`&pG~>{Qh%YoG*y45F>F&=4WXnH)Sy4idq%h7ewsT#@sX=<MAK*W*Dk+p-c{Sji{2fvgFaJV<`R=v{G?ld{lERqxSd+(@AbjK>1n0>#<Tj{g(m$nhk)l%pSRp2t_YvO9)?Cq<hc#^Mb{39({o?%RRb+!Hm1Q}<kf!5XP@Qo^X9R*m7#LMB-iX>^Ow(kal_ti1Mq?6Yi*KTRc+F|RZp$g)A{%B*8Y4U$t5A`n~w$nCA73*ndM{CIA|Zm+Z1`os`|8XJ+!!_@}Dg7ptg#qQxfc&rVJ9YRUq_IO^091;Rw{ztQqgMlPNxEH>^0vYklw#-$7u2NH}gXVoFe?fbDD*YMe=d+o{Y3UohvHd+esW^PFtNHz~)m2xVO&aZ=J*d#+v0Ei#Mjf0`T85L^G>`hUAW#{LxZ_f8|4b<Atl7OT%o>h!F{IYh<LQ3R@-q%?(A#2%xm%8|4hGm(ZP{jdE~(h=gxxgV7u?+fJF=3f0-GJo_`L;fpc^3%$atq*^wqX(zQX!w5%d0=*m-ywex&(Qsp&=aBBK98<yQc+lImC!#;dUw@p8&)bNyKJ6FV-l-9npcHuwy^>BOsgEDy{ofS%tYmRW>X1x0u$N84-uVJ^HYB5ut5xv7D99ff_$ew=S4^)7b{Wh>}geebunOdl1fxWn#z0I5bfjpZDyI^<lig!yYATB(<*APPP2$v9W~SN&Ygd~rC&_fDonnSFu(Mb`A=<o?KimvkA8Y(2p7REFB-KI_<YA?^_XAzs?<zS`0BHsT*EcX*&&=_P&N*iin~<xu8#s_Ovv*ZbDZfKMKr#9Z5=(~@YnvM!G`FLUIvxYITqNznNqfwr}w|x?q$W#?Y=9t_R=1UwcM54R%vfM^Mp@h>pbO~z*t3K`&voSg?!=;@j87lNOX+SHqz1TyyX|f(Se-XFPGLLUWwTCCzq@-==^128lOZmQA>#^C)F|QH}9$ncg%+jc=IRg=A<L~KU^Vlv`foa@P$V=94Y@&jlIg(O}y(YWSPZUT@eH){@)+J^X?Z$U+?Xg;amry#)<yg|8nE#|DF;-Vu;#pv_gfl1)RFb`Adxr|JO|yln~wTGC%H7W;MmS<&C>@QODXKX5V%SQ_cY`2g71h^^yz`V(mqcWpvP~(KlEb5a!VwD_D17rO)sGrz{_l956U}O&L!N!vfo3wYiJ8MsqDZR96TrF>QheR!(82@C$s2m0ir8rvqAPblQV6rjsg7ZsSL)PNG|BGnUsLaeBE?mgl7qsT)y|jgkXEx)m{d`uM)Jpj$V~(NI*%GPsp5nXB8Dy2{BCg9Ln5&5H{2zA6e&N(7Na6C_4+m(J`qj%&jMDq#o%SzzptBS2Xo$ZT*$w3_H(2vh|H6bJ}3fJFxyIBD?0n1dvVSZq`P50T@<S7g^#u0+_Cxw)ug?Wqb|B4PomUGmgiYkig#mxJupw7EOwZ3$R&Bu#<cg)jz+-kF(<ns&yB<A^ZGBrG+-t*CIuvfph2b9l*6lN%NYCJV4|fiwbOEu>Hy8qgI84Xq|xYBV&<6qfesWQCTpT2C?BlQS_u6IT>1McycZ3XNRQ8q!2)t4^<^fg}QUQ3#?&tX+#iK{=YB)_2AWct1U#AS$wuEhi)Z65Eol+JzC*Ewy7;aRA#CDJBl$kaU?$KqJlE6@qx>MFyqHQ^%Q3c;3;SaP%1I;&A|ig0QBA7&cj0M(t84>A2MMb@K5mbh^+PCnBFyEbI{CRe%T)&l;<3aW9@spv4@J$E|5dhv&7x&<9a-rJCl&8&ZQ9d}e58{s=aI=v)HOe7e+5zMn@D1>|7HgGg<=DWwAGZsOh+u{7!?W1g|3DANFk(>9H7X{}KW;&md%NEcaEl!|N?9%v9n*|M5A(L6os6yW*cnn{ZRa_L_z<5h4i;Vg^+G)<K@Mh!B<U|70*!Uq7hmzM*1eD7HL)yXF(?as6)j_Jf5Aq;`S`DOr~IST;dUBP?Wx6;UNJy4>SN<uab2gIc`=~*<3Pon{Dvv4qIkYpIa=#Bkd<SJ^${5Prb9LOLCyvWGmA_Vc-hIz6!9g41|Vylxx>RUYSuqY5D3k%5YYbIjFEnUVWmI#4jF;O(kjp3C@3P%ZGrof>RetMUt+XV3%goz5(w=QNZH7Q7kp(e8Z8<}3Wd3nAN=SWqfV$cEO)SOou4=!<)(NwO+t0XmTVAQ+0n5IcKn{7Ua+;d2>1N*}a(FWuuEKo3jX9rqanTXMXZZsR#m#V;S*Io36=WChDTQD@(&PYY7hC(8EqX`FGPdiYGBGMAun?od7)n-xV^LGcv$48JG5w3hF<$&6zi10@0s)o|g8y45EHu2^ar#X6Fmu11igoEInp3wQjwjw(&^Dyr?5vHkOOF~;Hjw0SRx-K1OIJ_INKzqD1Tb}%G*H#gnjHTah00|&S0R<pR%3`DxmsFbt#kib~h&4?Gv{2}3-0cfgHpnFDWv1O^PPi=h@6|I9GNr6GaL#n_<zvg$LlVgAqe!SG-35&(OOmRBm8D`y0MO7NszN|82qvsdR+ZSeg%DIAII$ff$l@qcL|Cgv9Ac^@*w~A4wvMv3p>~k&)~j2j9mnT2q=E7)Xlm0Af*K|yY~VE!Y<;)i86rqWB>3S~FC}nzC&j;6CKgwed0DbBN=7A?kOXZY-qXK!W0sE`@5k18CAAtvFd9_6xQPp+1fNO&W@KkAS;SeswAo%}cByrW>0+%#_PHsBB#hythaVap&ER(r$%tTrX>rIhnxH5vKv?`Uz@kVMl`q2ZA4#xU+lo{q7$96pR$UB=!3hOC|1ksbe;N4Jq!c6E{`h;9zlnr{|5lY>HR%{QhI&u`tb`VHC@6P4I-TevQkGa-CC1pl=bnMGM-{f+v2Y{cj*d)G;Dlg9_&quqT*@RVe1bUQDo+FQ))b(C(`5z>0!xezaoF%qvf|5iv^0wtgWOKrwqumED^aFYSrmy4ED@#h*kPk}MW;wJiq=A_Dqs@A!pPO36e!rCP8kzi3_z2n5d$NIu}23~5~RB!Lu?sR+cGD6FKbz%uuN^F_R|nt`bD_#LBO^vED(VLF4+|Yl_Zil;r;haBS<Ns19=${n!5t&)_9Kcbl!QDOr%@H$4!4m5hON*1tpg&0VIkc5woU)+|5MVl)M$774^EkG=-Bib7|!oO-jK^4Y>kLQ<l`)iXo7)*)m21Y3mqT&hE}ufCGW8u4G+ltKJ}srIAewNa^uK4@|rOa7LsSR<uP3=x))!o>d5h-R!`*Y%JR!&L|UNC6>pMFNGGKWr<9^3@ZiQF!G{H_{JwV%nW6lWU+}+Ac-QVR5;vQ+?q!CPYA{~2xT%;C|qsclDWgU+q=0dUw7_RniZxdA2RI>U3?+@9gfF#u{SxLfVM1zNE0_?@@7Ow#t|lN8c~Z^hwxBT648cGQk<ooY4G0O)t7?RCz%mSK?;o0XhvydDBUGsGA1{rL||mzslXYq4nZ0RF7ob3heJeJinPWGWf_ASjEzY%3RE%447tCy;?l|4o@^%Hbri3WG=h%hGPo8ZI*xY_hXi@D9(cmm3ArXtF9u2Dwh1GS281$_@+6{CfHwFlKFyR{XEPPuH1s(XizAQ^*N3!15Bjv)OU<M5W8<^2HU^1CRH88hRSM2DM-OxS!}8ROWB(uFF@>370+@)<+}w>64Tu>b300St{<v6Wu-nFp!S}n>h!1i`R_>{@DwU!=hRyjk4*p2s4*>J+p+GDxd=&l_|Gu_s?2Pu7B)MAkegC4a#(YjO_DkEm;iGuH0cLz2wirl9F>Tj{BfAQ-o=Qh`6N&~FNdatrlF@il5Q}^)cOma?P&^j11#|U<;~jVy{{a#~^p37XH$8JoxTZK(E_vUHybbWW^lPuDbFs4)>UCGySR%YHbH1c)CSJjznjdUJO1W6Qi@90PvTQJ_UXZNJWd#~&W%Zh%4u(eW`QC=^wJK>d=g|SWS2r|vPkuL!5NQfwb2)z0#C=80Q4@l~n=W#9^v^)(K=7WwlGg8hvkj~i%PGKsVT$cig1LESnh`dw-Z(>>12LKB&;67irM|uM$7<^pPVUaQJl8i>Vx8e>GpwtAVO=G4Mo6l=8NA|&4h$^hMgPkDW-Z%3%?{)_U`rc?vN@@Tt1ASwL$Wx;#f0lg?6)*TpLX|csmDsXqTJMq8Mh)nm`s8kA%c*HW_5{sZAhZVzEBa1(-hrmMmuWED>><rEN`)+<4{zBwl4B%x>2W8;_a9sAiKIFhK$1SoNYcr&k3cdvfA$@-t}Y{p%G}zr(Eh^Y^X<u*~YDlS(9}!4-m-IOXAUjaUvxqqSuodw0OGIP$T8rhk=r}52lECWFDh0gk&UYj7vDFLx+JBR12&`hb*a7z6FtEjH#g6oI^9}B*`|FAx?zX@q9hjZ*H`H-ACi+^_AxzL_rP96%r?-#=}44>h6Pvd4>!KA!AtY_0P82#<XCk>)KnG>O6%yXy>k6AWN6^@2uJCbxx<X@6dqyA6k+oln!4xPZ+^8(;wHaCktKf=W0^}p=c&ojDvxgQHY`}i<kvCFu;%#GEhX`&`zK`-J7R!D3M{q2$3b4xz_kTHo%QpN=5@0xs5uqfmeKxR2o#<es4~ApxVhMv?^?$KSki)0BeBD@Ux|0D2Rkia&ZJ|EEeR2o;eYw6T|#q562p@MA8mSi=TZE;h4qwEKw3&DYsF^!$U(2r+j66;lHGmxFgr6A7w2=vmjVFPL^}14$zo_9q%jYX}aa97Ob;|+HyLEfrvFh6G0%ZRbi4=l)Qqin@F6NMKX#JU?i?xv1lSp7}1-%w6ClI*~6X(N8Cgfhd|(>iY?wd7@!JYi|(;(*tD@dp(F~FdgD(jnOG-<kvkFBJKUlRRy9a!V}?yZtQH~6sJD#{b+rX>q20Cvb*%F|)E*m94z!bCw2FpDtchI;IWwT*>M?C6Qr;U|o<hQ9jZvz^`$WiNYsjn+l#(KwV-u1lEtHuRgL@n_Q_E^F6pm00#)aHg8F?1HTtx*G1RLe87FIR4JHnSfm;eP+6*e=T&IKe38`(@+2d^b0MExKeY)sg#F{Bg<+GXo4Iz}P_8U(*O;c)xZ^dU(!!5^-pHxeH+a=_vPDX~QskO>J~EoX7h)8$z5?bl60IruUqD#;Hrj%RFEwmJ|pN0kM}Il)W&qKcb^h(Z9TwiYKqkGhT|$QD-8i6m6V(f5uaguMN2t`Q@>dG9qM8j{*|dumAaf_x=@k!i^R{|*o~C{zXDqsl~`__)V?JH-hbsmpGVCBDBm6~zYZSW!nCbWd#p4ku0a;C=gUQ+rcQ5`*dNyA12oRfNuRM&DVxBMND@vlOB6&nC*Zk!EKin#$D+iI7CO7&|d;?KOy*8qwXwEYxL`w<<m@+D?_g5V>^D2Uv7eLR2G5l7Rva2d;&ENmemq6~(X`fFRk^qm2|X(ZHJ4pKk}U9g=fzjAXwM-X!w2=O~#8qu+2SP8SQHe7izQ#=u$>hnC8SupqyRTZM=Z%>zEN33cvu>y;Y|Oy;^9=F&Q%3y|t`(QOCbPY76>492Jd&Sh2T0y;StA@z=+dhK~i%-Po6_1_zNxGY3j$dJp9qo8P$Lfu`zFw8ik;WYCkbz9n_Zq3&YHDR5n3|wMhZ87x8((cjDoX&?x-E$&nVgVo$Anyg_OSAP44h0JULkYgx){Wxgmm+rT7&0^n7NSm}%ze52yXI{iU20WHy&URvrg}rG@6Jk_!;#)<D_lg7NO=fQZAm)1SGzIQ*1RYoO2lZa5>7j9uoSQ*&9)}9)L@j)d683TG2=@_BX*|PYZ-<HUR}}wG7LnyB-2KfxTIQiu2cy*lnH^MXgPNS>o@lxFka2Lm6H*ZH(`L%{1zq2RW6%bFaJ#Ad#1f=(a%U??eKO(q)wePrg&01yER#zAhyuH{bb&Voy_m)=iZ&N!OA`AClrPzl5YD9K{rGQ6d)2{++8$#vSdmGE*dE@S^^Y<>Gr(dP3?5;DfQpXOh5<(apijbw*CC%rI}x0QW$-N+q&Sb70DfZU}?MwMoKJEBMBgLv8EpJ-J9Vq(hUVTSC5SGQ9GQvUeBLf*dyrv(K1@C{=T)paNh|4T>!?C6mEHJYS5b2$H$rawXPO+v<jSde%D((4&5i}O{E0XJo<T#y%WCs?VGn30(o&#Oj5ggbHzRrDvn$xw$@_+*|jdx=j`_@L{YkNZ-Y%y%-O|}HiI|gEb=5fWQ>y@y>s83Q+!0#u#M6LAp%{x_W@jGJ#{7Uy)datV@In}`h(P7XFbn*;xV%1q%EQAwXB`7it9IMM68a_sIxLqgfowfAV70QC=WV75Zb2OTh*{#r+~;ubpf0o6)Y}$z4lbRCP?KW$2E7yIoFT38e=RBhD5Potutkyj218y$RQC{5^L?Q%9ZCN>K}vh4;rG{F5@PlI`cg~`MG&-ITAzPoK!i6apZ~=(GX;sQ#9ZjURMor$Y4O7O=_qZK7}}6#1!8e9E9LrhzNMj_O%k5qER*ysM`6O@Gg98@w)2^gABtHgUE-OKy0EgNG_2e>`e*~>-FVqR2K7gxi5so>qO%sg#|1kjHyg@=%|A(amM1%giIvR%^;Ft@t25`ED^Kf1x1mPc%ax~BGq6*S$jyHH^tTI^{SJlVal5fn3k|K_NyqINFq^D0vIx+Al$f2yT>jhY|EHn#$p!)Mf|kt'
  b'(nFMRBwGBLl+`{3$J(sZqTehUPy+uvc+oY>9lEoby)~3Bm?CYdbZH~8DuH$nQx7EEqlh4wJVzxDpfZXPbO}8NPMSJwHX9Lx$ciC_vSj&@s!m~0gm;;Di?u3*A=eSkRw5tr>@El_LV-_;Z8tp9z17e_f^>3VGm$-<1oA@yruVc9Fbs=<Ld7Hl(q=R=H0AD`BV-97+(=+z;v&rv_<D=Emgwt@T$dUI#q{D!5vNK3me7Kz6h#7&rY2R0I(HQ`SOAjbQ%!n_qY&(j&|B)FxmMW}D7M7wK;0b~!(ZQ88zT5LoA1C2OO6RnvT@6#ezy0`^a2K>zcW#28tFO@_}AawdHYKap4HJbrX*)ZifJanux^;)@21{Ub`6a3k`PQTN*FdW7bPslMrFIS&|5QnA3R?61pp0ca)@UfMrEv5d=+bV!h6b~4hmvIDFRIt(`^ZN*4Fua4tLtvfp97igO=;l?o_K8PJluU`jKB<Y!=^PuI}(xcc-2-{#LB(0?0WlMG!S!{W@^Y4=W3y;b8kcI<F)(X6#TnA2=juM&+fo4^Y{9C^Z2D!Cwm!Ns{pE{2cG+XF0Pq&b(8S#EcSVQ=Vc4mn{Z7F&!C9q&c=W?dJYB@Xi}~Z8PqFx7+5XA@b;QPiIvh_WeOpf7!<I2EntxHm>J>H@r@=&+9V(^^HOW(#B<*gpNFKi>$6It@UrMzx?*koBnVw{pxKgOJ#{3RT<YZyQpLaK_UojhRBK|V;7lCL7@e-A<!mM0U@YQBCHi)n5nGBpfZyN!HS_*8o3lf3b!f^G|E<0GLRPCm2#RuQUeT~jS6@FOYduQeJ<Rr0RUybrT>h+=3?eF5v6E>o2e+F2*lEQDoSlOia?DH!L)=3v0d7Tw!lEdIOGt7fdL#uR?`&%5Uhf=Zrf5cK#;k2Nui6}b(a)P45~zQ%2fmu)l(Si1S3TPZZQQ$;we&OOhHXHf{{W<BH~J*NGVvAl>`C`MIkOGuE56ZVg!POAf*$H!~sG=Whf{?N-9xIV5aYQv13Z(U;7h<Fk_(wHnl(WLbUux9W4$xArMDTDrU{EH<?FgToU67$|v^Lu9yUV^b~5+6*Uj^#6~ZzPtzqt+k{bwSTD+Ct^}O|0XFT~Ak^X|Y*&{_(3a)Ji#d*<n{>oD(t-g*+i!l{L1Rcp)@hf3gc#8y-!nzKfYVb#jjCF@#RMC5DOQ%2EX@`ILv|?GHsg|!gQyL%%709iP^BJ3hVZ6QRDlpd1u$)*-mWQ5kliwZs~M=QNC9B5P)%tm0VW_$Bbib>7^*VmC?pwUY*`q#G7T6fat*SR6hr}y#L@r?m@o91dYEa}3}FU_$4(5P5TwymDiT7$gN|%<g4S9h3VL?pirToKf*~iAJa^5p3A6$cj;ND}nUOZG)jFvqVn`6CXeULdwbFML$rVCIqC;$vMhuZbvNr_Ao1iRKwCx~7LUie@l$yx%8&?z~3X+~vWwf|*p`oo@Rw20+G`SwMl1uNrh`<^fOl%!&c8h@cR20f!C9?nvr<ygmHVkdF!sKnnnu64VfCCr>W2It<Rz135281NrD%yxlg^dUXnz3H;P*4IEHYCf9iHTsYG$M#q$3^vUbj>|2Pz}N<f`CD-TuLD^GO3u}3cw9xiu9t?A7c_K%E3VZVzlUpkRhg%v9^YoGJ%TiOR~`EIhSb^;%gceWsFx59F*KjlXT!PvaT5EksLJDww|2FTPm3mP}H(3Z88e<;eb$Mbr70pbQHwEMHbj00wuMs{A-zwLox3uyogxWF{mWP!QWk_JWK`4OsFNmqAPcj@wIM;O(5F=5qlF1xdGfGW&nkkq*a{cDw?FQmBCj7V(H1bhSn(K3Ehx_%34rF7?@GO!Z$=3Fp`%uid8rr4;9*6fZ9)_F8R<nbhw5nfXs_#s}CGZJ#>!<g{=^){APdSg!>bh^rB@q_%dKW({<s184yVY-(S2^Gp}wddhI$@$emY6Z5wJPAf*rmCVj>l<9SH08h|u%jU6;FOAN4SaKzdvq}WnT383Rx;Kvdij2m>kwc`Fh*Q8W#mF`u1%h7WPpa}^uIEu+tZ*ee6CYvhT1em1|8m77(>4Dzutk`AI$F7&ucz8(_;rrLy=Wk7k#?l@`abTksV`K5K3w#hXds`s$b}`2D*(%d_Ej*VKhw8Hb1Oy3Z-frtwr!DocO$~plTrd04+mA=Nike4tx55d-53heWl!!t{e+<EVAml+hVHA)cP`H9m{4S>kud;juy<?!xy_PxW>Bkze%>el^=;fBPW5fa2)4NtDeEP*P(go1XG_E!5G_@8WAma>@NEtrFK-EFM%$gbOhGfA#IwW3%hZq6lE3D0uHNpyYnt>o)8J|i%2agh>=VvLp_ga)TMn_p$)WQCU`Xe7wfPx7NA-HgK7&LqNV4ZCH>ex{mAW;Icuo#nKz&I6_$qV+vUBNf7_8>0920AoxJD~<A8+|X)>82bueW@=2n2{01tU~l@2V|PO5Jg6h?*D(=Seq^S^Y`W`U<@Bi@xm}k`UN$)AP8W)PDrqHn9T_enW3J2_1ZCg!F|*CN$7iY^&d5cp@8hm1a4#Fnxi~52R<?u#)aAqA+?#qR(6|`HxA|wDuzTf5t1@Z=PIuq&fOd~C2fK%Nv4FxN6X(2a>+LZky-XE28t&K2SHiK6g6BB%r0A5;)(B^AaHb0K`cbv>k{bYfQ;CCm`o%L$~dx<j3q83sT-X(OY1`_H1EMEuUsJcNHOFxL?VkZ*{LAP@CeBPof(0Za5qDKda~{_YLd}VH*JE*XV!RdI0hv_`g!(7)}lg1iuFx`iRb1QTr`}(_IuBDn*u6v1eZ0J3|tqHXJln6(iH{RE#yaetq4L4(cZ-Z?txjs9)S7p`D?LMy(WLM>>hlw)?tCR*zD<o?m+NahG0rSc{W6Ov2)nn&ep(f9jnNcz1gYnr*8eLp0MiG^SZTd<oA|H5V40xF=>dez{&Y^<EKIawu{S;WknU_h-swRL1ZP@z`)frSI26AkP2O&VLYbPeE^s;c&Ug71|A`Zyt&zfu%|lMvo172MGc4x4QyR@q+P}iUN5H|G7vQ)%N@3ziJ(Xa<qPk^yBoQ>8GK0Eqlmj56dCi|u#p5vL!Ko|8(_AVMKhS28*D<aI?Zo^9nVrnVp5BRMR-{!=jY;jYFu2HyIaP*EpM0^>TJ|rt0V;U7$Ab3Iz7zrQzRpzvXqxLNn^KdG+Jb2ju`j5;)7l>sSNUvJ+qK?s`Yzg$DY$Zw`nltal#eZA!@EugWz8Vo@tEoz<8xUo4;(|mv&>cD?#c<M$|tveqQ|g_LHB|T>)?>lI_z~(70-JEJ%77keM}cTM^1FH^x{&+WO60F!OK6<8W%!+H@=9KD<K)SV9RXf`18hJ#OH;#NPJ!ktVA#a+o7VNop@uYDEzw3>IoIc)c_<(b$L3urh?3uUq)|P~D9UM;quFXP#5>ZH{5*&eHmow@>16=eNw{?ofaRA-wJ5)SkB}*d>crC@80KO2^`>6cxC@lZ?>82*NWqPjhCnzqU)e(o>?SsurGtFClP^p(A5%?DAPQK>D>_h$VlQ2rmAOLeCfI=JauUEmG*-tPhuhw3m8jJDDrqLz99;@<a7aocqL`Y2Ti9*(PX78J-tRZMLL2h!Gkh5Dd^*y1YGHB3wqKgOD3B)>(2j8ZD|t-CnYmB5Zl45r)S;nrE*2TuOkER0*nMY9TIriP0WM8pUCln7|z;okZXo=5OUopt&8hjpRFqj(I&!jVlgtQ2OY|6g2Dksy(_ymLF-Y23u<bTs84)+{*=3VKw<>JbWQN73Bb_5P}0pAQ~1M3=(J)q$M+t*<gsDmG9uk-)Mij(2XFxk5_nyB*}d{w+9&S$mAwX%%?LbO^lN0fFRKN7xc<9`^Fjcp;Wi$PXp>g079~nNOfW2Kp~_g&@eKaB^dvihhZ<TJo7w`UulydA;AM4Psi_^0hi^pI2nd4vRqwQQ*6<}p*nzUFc>WqZVjfIWysp7h^L)awo@|bq$Gx!Zs3);$-8L~X#zOTb!)BR3Y)^v1><Ql<k^rJOv<Q)tU#L^i-LI;e%7mHXh<um;vJwUxO2M%jg3so=S?!Z0b~jYD?17Ke~#@f6t-&_vDH|U6EO*aO8hN<Pd(7I-Jnc9((b^0yn4LjUBkm!9e6quze2DV>?R1J2t;MWPB#~{P&Y`hLe0Ar0xK5GVuc(5;Ora*GDmGXCrBmYhKsA5vtq%*l-%yT*N?3#^z@ZufgoK4Q**Q{;uZyI5Jm%HS}_*WXb90m6%jy9jg8)wdvf&Y{?Dymv^gW{@bbkQvO6lHke(?Z+8y;p9}NNYVu>FIbV36L-m@|9BACn+Nr#%lSRZIjqfr_n2_!<!91iA{4Qx(7HIa+-$DI~=1cEi$Ihs5Yb&7*VQxfE+r%k1xd(*McVSUybv)+2f(eU)|Xd>6FvoAtyqp4RI!+6AX{}hukOfZ%xAt;UsA=65$gXDllLq>4mWI@|%S=sfK#nmO2s_e9<ri6`$MntSaj)|8Ck<#1?K;G_F7>Gx*9#>A385%^CMX6QSReCDoP)*I>01o@>wfkQicaM%uz637i*q|qM)x88SZDzKMJ@$JXK?5WL>Z>G3d}H(FdFJ_Wt3kv-$>8D$;Vi=X)YHa@5D)r$@kVOt6j1m$3_v_A0$}6d+y3lC25gS^hR(!Y=9ty0wEV8pBlthi>`fbSGN8CWsG=4Yd)M!+YwNZA<;-8f%-Fv(_!K<(JDph_nSl>U<pp~5Yf%RxyQf{V5O&WBpn}1E3Ro|}i}f(F+CklV_`1PjP7)<!5QiIVkAZ|6j--DVPc4G?r4$P8zQ4=wRNv@|?k|GM?{G$n3rwp}H2N+pizG6Yg(#_z(?n27!PP{qIHQlfOpWI|)yPy?t=LZCF?4)1)Ahshuq{Art0J0WE#pj&7n@SK>K0!Nd}%SEvIh*!PPN0#HD>IGHOS->$6AxIvIGzj1f$4Jo<`mbf+$T596i;ma(BD$kz2Wqk?u3ke7GiAX?Ju8-E9T6<Iw$imUfZ_kYXIiU%a*A@Uh+`t8^onwX1vuzVTkmndX6Okjf?vSd^tRNrgcL<qUAEn`Y4FT<Yiq1s;OIlLRD*O%%-zjn0-%hE}hHEhe(wKohLN5uywec2iBXRBoeVgrTPxoHA)wT%SeW{R#ZJY)~e)D0td{m2rUDO(UXQrUg-<PATp^DBqfPma>K>h_fsxBDbT?z?D}9(?Kwx<c&)0vH`(3C5mXdneh}8KMFNbdg6Qvh`YQ3dF{D@qa->>$Vl}K2y;KP`StC?iT9Wpkf#uaX$$E5!wEVLtl@&E#W)>{%ZubeBJC<$KFx{6X$8VwrWZL_ZV1t7PIE??i?y57W`2*BQO6lU9BiOh2@u~}?;?&DG{OnM$gp)v8WJ-T*#u}REz_hi6ASaijm9?j-_O1MjFNiZ`-^KMVZ{|NiNm(F7_bpJl_MiH2m}fM*Gr|1*Vk@Y<;%IDHN(UfEQO`e<K|LjtGYpA<HnxRy7iWFQIa-<r$l9=8<^nt=ioW%9e4@dL=0z<F#uv>UJWB~CSps6Qh-F9F;Y7mT8ZXy&PIp=&b0A5q@{&eAYO$AWDDOl0NpS~3mA~($q{n$&14AREZ2PNH^ul`DKp1!0igz&j+i@=Y_}R3dRdT^5Nr;gueslgQ1ozkxBBlsP33yuQ7B;|bcpJBxcYEQ@>2M>v2@0&JD$s6NA!t6QkMtU>ogajdYo-=f`-CePEr{;F=B)p6m!T32o}jW%Xn4bo%WK~g^RjxhLQ-7?9GbnrnjF@3@~M;L{Jq7iA=OCz&#N{-4rp3h2}C_M7wr-wk%yE&sX?wUS*6%3{yI@M)QwHj~ybmhSO+l_B5LIX5!(&jXjv4E?O{3Dy$VrXsUz*1jS__plPtI6GZ}oRM3GiC;^P6u|ZO0NYWz_8g4XZG>c;MYBlW2X=pJGfCVJ1t_4cU$&eZt@v%6;iVJj`scj%YfjhX9;7Oov$fgZba;&C=6bpngwwQ~>#noU78)Btsr5i+q7FsQ!wwv~K+pa7DxNnV3>J=hBo><JGK;gz9j8V7{LHx6FIisf2<6PX{G)nJZUE&b{6Y_bKD6>~}KFlF1m_!}bun_mst5f29E=g5Glf6(s;wzguB7*N_&e{+L#GVX%N5J$FL?UtN!wz?U7`sBLL(+&9lptuJg(ZtjjVvn)Vx$$LypqMAu}I>$1@Kd$_r;eY41t4DG1cUiWyBSPY@9hP#H?*0#ZCpk*=P5r%+a-qc6kOKCCWHqqb|)d8W>APxnY~cX_1mPX)5|K8>TQo)pRrEc`^0#^{M(GV8#prGxESPqwK6ceft~V*<4?YVgrAJ=GJ920F!jlLIqu#-B;Mr!{_K&6ai}^5C{|dMGf=#mTjR78&5Dh%SJTEe)R1%joC`dIfA0R5LCfnSe;O`VP8xCzMAd(UZI8w0Ju0{h%56C*^Qn9OIDje*xBmi8$ek6dG{So`5;n)L}zwxy5!{{&L>QQf4g?WDZi9(aKGuo!C+hl#lq#pjKKngIbOL($buTlW6y6$JYJrk52QK&bf2W`JZhA3Q^8#l-!kslgEM+HA+qc-csC(CE_v-3pnWaXtFQ4G4|-ryj~ML<ZWmZE2q3BmT{qfOgQB8~%SGt#brOJjU1z#s?7Tir)3EgP{`L{{BP7!{F9pTr&Tq@@eIJ>dx|HAI(XU>}>a)l`)XgC5zFyLMo#4!a)F!BuE<k+y<(IjBNfSn@<-PuzMk5L5+416uwB9y0zrw1mdvB13UssGv`oHm^^mg!)qFE<Rs4KF2Q87uY8T-K~_omTYy8JGJteNu4a%nP2kR_0ylqfb3r;~~wY)S2&Jm<ij0J#A&2wTt7<DLAHZRmy@F+Lhj9ECau!63Adrwb7ElW>LciOdTj#7M}@FVutw!lqV&EJFc)E$PKs@4%ED^hc8JG*8iVE{>?e5z6R-slH3)k^SH@$!V84tTgH5LOe_J`5{JLZ_Yl^e&}6>0uJ^-;rfz6*YyH~C}%q?O<0IJ!^zxJeZ2l}y*Jyke!UaPIq*EL-n=`2H!cp?jLIX`$>+bt`oa6(C-0(qb1vTBipSI5y`s;!88y34Yj%X?jXNaWu*Xkz%;6Hly0yDNWc{*Wp$d8!gaX}!L-XmQU9;9uUW+aFZgPXsyg*yNM|m7-^8`u9w7WvTcjT}fbh6`-6w%O^k||q2-uBClM0Q-Zi<7r@TNe%iwzH=EQ6|%tSwh(?@&p8$z$ho;vwUT@iDX{tT^Vw&{g<lq<4EVVC3tVoiP!EiyONoQ0vzk!YGK*R+Q)QnIWKK`l_dS50AJ6WdJ<j9vZCq~lXCwunslvtA_RggGh1fA$6)zO^TgRO=z$2(^y%Pigipylz5U&hA75-cd5s23X{cfPs?MDB$-iko_<H7Sx(3M?z?bWmkJ*n+hfljG$X&pX#t@e^ymt1^W)Jh(x}Odjkl^i*xoE*l3Ia=u8<(+$yF<^Vl-ANnIK1g9b<`*K+^f35v;zn9<L6qfd;Yp)$Zb87JNJz6C{W_=@7h7<%en`Yb>0dyGLJeH&}J<4z#l7zH#$HLM$UP5A}q7>RtDEPdWjEd0Tcemu$-*6A2R=L?re4?1PBc@t#L(}Hq8}hZWUKG(($8KSCooR1~n(o=WyeVWnYvLt@ilx4~RoWjsbrRoe$Ma9t*{maJ+K{p&Z_|euk>-csIl}v_Ir=`?>}k)#>^n_$Z67_4STMv8kh<Qv^9K;Q8&?sGgNKojnIF>)<Fi!uj7rGo@(qT;QA?L@=g@4)XOy(0qv!$SjK}T0l)Qmkc5@WNTe*i-b+=u#>i3N(@Q6)9($#aTud$Ytz4&QjaH&#mk#uMqc5U95f=<`s*`t+Px=@)AOw2`Z7ZYO#(?Hv;=2~>sjM%4B;kIhAIK#A}|QgO_)i#eoO*IaU)P7g9amY7H%IrTL)5_(Ay}63RP|8%N>T@(?fVlIE<2G!jlhez4Xc`#@lJ<Zj(b{j(|^UXLLUl)3XyQ@;YI1#o}EoV!pdaGuCWu^&nSdnG{+mg=m7BqffD*!V+4&Emrq}=bO*Lut2L(8};ygq<i_^hfo&ZOVMNK%OaL1Q$5h1BP9ZpXao*`el$ICjfbsHpLx0B=Yfjr0)h@)+4V)rAv&`(wi9RJb}bM=DaJ#8(eOzkJWT<MT$7gFyer_r1pht#a<hh50ShmIYHN>&{A=6y=id`yr5Zz`I)eH`kRMj2sOoc3x<p9(mL3Zb;DQX128Hc0jn3?dg)pV6lwTK-;Dp-9Q3t*jRH?45Rp??GZse6o3Imh*iu-RF6nd+0=Css!H?NMrH@Kor^dNcdoQ&@HMJ2g$2&>`g)dU&FoDjTb%ShQ82tD45I@;?=+$51fNXj}e<Rl;``W<Sremcy~vi35O1v+^K;I(e9f(%OnNIhYzFl`CyMa!I8b8c+ju6Ifc=I~|;C9@$Jqfxg?NTX2Qz!)^?#L{Vxb|{+$h{;j9zaKoW;~ncC4^(LEt#ZA`V9%+NJ68_kP{bxI63caBh8Pxu4I>dbNrf^DgUxluDlr>1n+5?Rk{nu44UFp=l&LVTJRpN78Z#Ni+ecR5ka{d`)9SckVo|A#z*d^WJ2dSKEHGYhS^%BB{d9TDjd6z9?-!W@YznMdj8*Y}A(V;&Q}~oy7dI%1&Rpeuehhon{k^fC7aEMDxb$MPR2|#Xc%1`tZJLc8((outPaRW>Y_*O8e-bUc)xEE&n0I}x$$Jgp_U%UpfP|aY1w%3QY*>>=Dp{X^&Zs$!##^7=z>h=^EmP<D@k>Q0Et#jre#@=QYy@wQJvM~J2_o$nQ%I1IAdIW~#+qnY@i-P)`^|H#IKSCPrC59(Cqgq(rhybOG{z`KH6aBLmb7Zy6A&R4g$|g36kA&0*Eflnc8nsRf=ofdf!FQ)hmmAt1C<ow$g?AWy)?`h%aapF^@-n^giT9!%NYIrU}4%PNgO2rtN8Et&BhK+-58b&4ab;mj+YH|`S%wSb6h+Z3D_VIVz4;4n&7o+^{;N1T_H~zMWa;U(}Xwp%_XZnWDJ8iVu&4MixEu*Fm9bu)?-Hx4Cuq0MI5;XrYWYwo1U^0GkIz?>Yc3|xMP`&W~ycArU@Zs2ITXy{k<<ag0%L~*^_f|B2gKKm&Kj5x*6rATVH~4L%F*=+}qc9#i?_jD*{jpcB`co7g&A$26`P=0PUFMeN*gZd@^;@zEhYMU=Z(wD7zs?0;(Bwx9JEV?-(*$t*3v!F)zMv@UNLCJVWr;JMpL&0T4H*VWU-o?aQSK3SBj*#G%1rTmY5{sK>r8(T$*675QoeXJ_c%$3V1&&fz(^1!XO8m^#yinf#V<D?Ilb%xj^+o(x@$Ies6*W4X^)3vivo>KHlMJzM)`WVqp37|{X*6m+cwP>(?Qb!H-EAt>a-LbHOpHNu9m_WK97#l{=`khDk5`D5jEMtf=MRENsSevIC$P~bvB>PAGy)RPS<abtSQZ*P2LM|V9cjoH4kDuqx~DFbe&AH3j8qhnFlinLM@^cMw0^IT$?a+L*A!Bi4Jl4A(d5=>P8jZ8FEEGQL~q$&zT!c>kGNwk{-EgG;vyA~K>p*vG*iES}eHK<i-y0IsTs;nq5Wr2Pg(N-iBs5Kxo(lFaz?NbVBG&U0(Iu$T3ML3qgDVEX)A{zmc33BO_!=%ky7fxa}YT1?{v<fg;da&7mTNe|0NFxmzQ86vNhhs8G5vX-=8x~lbNwACv(X4}HU`8guZBtq_n88yMX|b>!5;nkWNwKt}Nk(qP8XHNphSOj+kl33+O(HNGg)t-uDIh`>1u-#+i3N#N5FufrG+5Zdu{I5fVT59)qd?dLVs7RY0H|n63@L+QdPIme*qD*{MavDfdUcLA0a1-aD=MV2ONEsJDH0nX#?TFdjj(O78FQRLa0>N7r0oi40YYM4y+?GWdFylIEQVXnNYU<F%x-KR#m5gIgXb-xWgwZ{nB@qmoOs=}2=7r2qD(lxCv&r(0jcbt&F@`#=U^^3E;o7c%aZ(44t2b^?i*)b8N`m=*O8%I?^B@~K<wd<T{{mFgvMXE9tgfd{|~;au||eYc!oz3kP@+g{(N`-3~k#Re>?6qJ${uz9-inS8g;D`_PcZDbbfs7*Sdzg5|p5zWdo{XPWg+|e<#TWkQ8Ld$hfijJ$^U9`kE%1^2iQil+M;{Vv`)O2tU!XrKX{x2jBF|gh^9k<##tnc<hv)jXyj?_2?b@SRSWhGBy7zAKZO&r`1>Dp%<zJ{@5yxJ!<ePm!zBd&3eWVv(lX{F9{f<qfl=AmxszeO?;xN{|oYtSh(Dm^A>*V?1K2t5>S)SJW+%!ebj%W`mz`C6Szs-x6;hjpcoZwhAsRQ9HECIW=QZ>qPm#wZQqId{}#1=44H>!wwS5XD=K3XETM#J4ltHcr$O^bW<zqajXD_=W^-e+`x&wO`d1-aKYg>z@Gq1ZvKOgroD&{hf4Oif!4KgNVS^ZBgU4FO^{W$iA?*1s5F&nC4DNc~V*^Tx=!KLFP`@vdE(7{}&yM}S-{JGI52Wdr;w@n3&qu5ziwqJ*hZ=f$X)&b~P>lo%1V}CmCB)3!!x8JQ-<c<TEqBn4DqTsC__P@U$W?}V*l#s8#9@sjdTjh=a}Ws}6ts*!55%zaEBDb<k3En!BMv4}ykQW-zJS0U#oge<%je4f8Y8{q%iMi?xtSO-gBom(Vo%HS&QHayJ}&L7y<3dMnRIU_84N0oM^K6o6c!J;gcyX3zaM{`=Wd+5{A`gggedqV=>~C`;Y+#i5ZZY5>O1;@>In4(_N0_#^yUUE5HCepkSkR4+nEc4Ss5lYcDo%xw6L9m6qa~E(w$|8VZWMt(l%#bC##BLl+ERMJIZaA96M3SB|O9&MLBy0VyFW3KEr4COR>3Td13cIWBD;*Cff9J|62|$h2LXW+Z2vo#6u!VWKz6OlpBbrm_vt4@y3P5&1C?7GV|`d87Mso<&$;sapH`<e^;wbl;w0B<-8WM!{R;rdZhQQSEag^pL&@keR}nO6Gq;relGC6RSH6_Q!J?)KbgI3r39sgtI{@)c7IeBBXSY)8zHInQ!!f<N$a%xneowT{QnM*i}ijm<Fn8)aCk1^pssfdg+TH((jn=cz1p~pSI4d2>x9*Def9m}%xn*<)m=hxi9TVVbepVR?>%NZ#YH0IA?S$RvuqIi?lo=Ro^_N_wkiw_X8$*Y;4sR`k3|*Am6aH$M>u%B^{&d>kunwsweW4+>2xl76SAiv{g6~Ya^7d|%%Cr{i~1My)|Ue7uM0a=b2p~?+K^0rCDS*YwBE5-YuPp}>PBi2&gxu&-inGzb<9fW=liB}Pjp9tF#JE>wSSLQ;Y6^;ESPWvB@zAKuNz5)q==jZ1a|A=oEQ2CL@5K_0e9<3`7r%&NA!4wN9QKu$sZkc1aV@YOx@aQ+dcaNs4R!mzZ9gfR7kN;d`B~vPSeI(^t|71_&YvdjAiU*V<`z)Y}mhdW9UYa)Es+Uc|48@4}&LJXRPHo4BZ%d>#4F3NG=3ksxy1_6Z!G2JM6kmEuxQT-8atT*RSSpCfnR~)~dzqZiWArMock*g|C%<3Xn7@+32p+sSewIr)g>Lo4L(9eE7i6$_+XmXQm(4JZ(&+L;dqEeF|^brcj+xo>R)S;N}0QG||W-PkO_8tbQ**EeA4s9*k2kKn%cU3#HNSC2_1K)liVme`z*(hhi?($Hx6kxcHBQJdH-YZFkf0zN5wC>vmBMJE;5UGf|X(Tu^P>?ol_Ica?WZ$vImrF1XSV5M$xG#RcB4J0sRxUtmPy>ftcTt;x$6A!c-Cku8@;ydB{Glh{c&lC07s5++AFv!+C6s!~hKPD0(95VW$XbK59E&mb{n=T-|!Cl7a?*AH-lAku-s7FpWO{~f=>>*K@gZa%g5%uue=FMS)Yy`c-^n##lL9P|+s@iAt&kq<mppnAPzZZ)Vlc4iskM;A;bef6(CtE_$P$u$FxSZ(;<K%cld+$zAB<i3uzj|TBSM<)ianR|~5M~u|9Za?B>O7xQ%Wy;6YyaxO+ft=|SNC_{8bE{+P-tQXEMp=z#%a1v*!NWnVqy+sONV{WgMpq(NYR`e#mF>dyrg*e^e~o@R@6hgsdq{9sG*v%?)59U+8I9kwRpse{7_efE;yP)~TdE{ubQv@4YiUC}nGH@QTZX;O&s}Y^q0tI5d7gQiB-Bf|^5LAgC66}%zTFGMN|iDQvZDE0i{toJ&(Fv?p0v-NI{7WJ4o33>^3v27^_LDcSYE!rU&&3xQJv>+&d~o>Lr7U}du1Q9XXH@E$VjgWu8MqZCi{Sc9SEYgP-afuQ<e}Fq2WU1XHjl~M=!A-X0u6y_(M<!v(?LGi3}TF56r?WOe^cRXgmEKe1wP8p&n0eriTuaE6IG};AEkK0z0_RsuVmp=go#^ARG>W`zkqhZDEo|S01YUkTjX#u40&z1?cO}FSTo5nCqVXMtLK6MX|J%CPofKv+Ti?dhbSiXlmSt>M3_0lo%q9UoX$bXc-Z;Z>M1JEj9uPnw|6ZUJsyfF40_|)mc#mG*~*MGP(w}HATfxOKPf^Vt*{XkVX+vjvKz}qUC)R;SX=o4O-e%A6RVgk(-AO597lp9ZT`~?RUOVCYZ-T4e_Z)WKgc+TUgTe+H7lIY3A90*d_<qPK7=fHkH(1-2f)sZ5As&>}qh@1&M+&_5-qQ4Y$^-e|W^e@>$!Y_vtvo0bdD01eSqmcK+3baw<NUZpeQ4wo+*##O9(5j^!MJ$TcHiN&FG<I76=8;L<wWT;itKe_hKQQnR09?wNrDtO14sHDAxw0bj35=hkHCAf}7M9j;@1!7+vLzn-xO{d}y@BrWz6vN6oJ8~nxHhR;B-zDs$>Uy=#ysuJOnIpiuJLyug1YxNYww5oUqBY~zJhFQU}O+PI%?=3aN;G@wH5DSTO&cuB|{RqJiE(DHa^?&ISXOui&jh3Cdw0{Vuih~m<yNCuXN%MDj7yR2B`P-j(`H#jU*|aCPPNZ6yj{N$5BEMWWwV-{hp$hq^?X`V^uYS{?%1pLT3ce*K@mT1OdnRZSa`OANpEm0iA<{1)?-}`yem-EB`~0`9oR0WEbxM)=f(Msfn;{Dx$l{}(#W_xpX|`!6b|sG0cArBB8~x1gsjA)?YjZFqJh4XYFD8x{=%0Uj>EfAfg#pd)rd2OZfT_*YMFiCpeM?V(|EH=ahC&zMho6SIbDh0DgARImQ5{j06rI>CyQBC?k*8@{`{lzi_^aL`aVY>oqs@wC3-_Um6YI0iA+nj!DK{hK{2zv;PBdN+<N#`cpxJwG)JD&Cf<i<S6--d1*(s5Cyvn55J*stU-SYe8w$E{eZH5W8Nz4!f)U?_Mbf7|T)I^!hrm7W=9Y{lkQ0HizNsySpw+%OnZH}ZS^bUna_oc5J6*YL$cy1k29FEx!Mn<A7rh^3AV1}I?kxRg!N?Zy9br3e32R5K}yfxOGkXkF!`hQ>Fj=`||P+HgbPrDp)KbukVu^`lb%LinR81*mBqXZBS@gFRPr<CNT7H@aQu(26Skmv5m7le&?r_p{XGdO#E2Itawrqu%P@t3Gl7T9|b7rT7VF6_vnj=oo81WlWmV0G*5F*`Pceb$TW3a%CQ<~g)B_b+6NFYoX1#<oMMOJ`nt&loBMdtYSO&l>#bO#1CPu(VGzk;N>`_LvyR?KS$y?6|9ncKq|kz80T3Vfb6wb+F*LNaBOke6&g6=2lCgjzCI}>C8S4?B2fWV#442%b2~9-@ucl?6B44F9$>rY*O`MnnBfYo(_Gs+70^*0^;WoL#5|eRZIAQ2te^@f_^JSRWr(7^Jv2Sw!2-RHr|hE_0|ZcZKos3ZrlerA0$B196)xPsEVLX*r!0e1jdl$j<~<^<C4zR{l53(Vj01XyJ6sVS9zJtpll8XS54KlD8!MBC=x+9BnXIXJ0=-<@8;+e@%;MDM(g4y`xze_Yi)aB88s^I2nbN1Gb%Db$FT@=;Q(UWPFZ^;34bg)Q&5FcBM<ak4*#U+2`z$b{)k{RlxYbI#~gklWLj+wi++CYD{y|!?9<#$NsRkeBSJmyFXMhUm`CT$Hnp4iJlwGGD`qOgC|qW2e|Nl0j9Ku4+>h@c<#aBy>+!CK<qjnPj;#cJ{|Ing@XE`HRztkQ=ufM)h4HYkG)<&^W*tS5U$5J3SI6hw83IPgt1-MXH$Clkv>8g;5#Xk`P=1EQh8m`KrV<wnJnlr!^5D338K38E`6Azbx-L}uc!h#+C}jaoA()0E$!@4Ozoao<P5I@9hV|c5(KFHR-wrbjK^P#CY7ndYGFLKpp}5*52`=%F2s}RP>2w)AL&zm77h_^8x$3>OpX;+dkY8wb?Uw+(IK7a8f<BB7qw`}<1`hw7$BoEDf(RogzOd*Pl|ODtCW~&+i7FjpeN}ii1M<~yD$Hh+YH$F#ZwRZPSngC9rTYkYySug&MY=|}XVv%4AgPlHuLdki#Gc4V_7%V5UhT-H+&QKCp4!;JB$IrhwK&z?q>$yqi%L5L0>o)4KGbsGpT~9}j-pgM)*0seZDXMXCip~lQB3HAv-0gpO$<g%vEM{*tR$xHHF9`+2_51p3!+>O+R?6SB$8ySlv#eB_Kk|2Q_=ODX2{uQ%3-*79~FqW718=`Jt&Vm#S}`O3R!7RvJ>Z_mhZD#Hbi|XNe{#Yk#PN%I<gvJay`8$2eNk^^dAS9kCD*m_koj$C5Z>8%6)o$(=gS<nzID1Yp2r+UnsdQ*wnUhi6a(yrf9Ep4gIN2E9X~;oV;}bk55=8dc)MO`}NVa?a|NSYXJyn88g~nEV0T1r6rOvT$}0jpIw=0-q6<<2I?zYT#qLkgVj)vO8YYx{4dh#a)K)rdVMFUxkz0H)$RC9?`s>pP`CAwz=UG3kwB7tjw!m`DokFeNzR&9!iSo4fn=;A2Q4wF=yA{erU&Hw?uWiDDC^Jz+6%=c1tKb-B;t3{-Qiu!Cit2`hT_8hU-O-F{I!CeVI^_}4-9C`%>tmXDFg*M?O!x~=)IBwO-ef^t&!>*b>K^*(U{(|9bXvtcJ!vO36GRg2|YyxWP`h$-PN$j5uOSpGKmGDmdjbIx-f2U)y7)j<NIr8{vNA=pyc9J+d8Ks!VizUkYSX(o=Jd(m>zw8etmz40(I~ElUwJM11bAEhren(9e94e)_PpX&FV3Y?#;(YlR1~@YSf}kVezl;KWBQ0tyzVc9L^c-!i>uo1IO#g9-c~Uy_fj@8N?7Ehoj+<8u+~I+1E)&(lz7q|8F>)e$*$gr?lSl<8GMUL-Vw7LNXt{zIUYCEgDZWOnzfq{s>RJ-%qS}5+46JzVpX@bI#ND>$g@#a~?D=>Z#ui_(;2KqTsVHr5#9z!}aVhsKK-uEfKJJBxljkMjpFW6A=z(RgFfIW=*L1Xnkzf!#!fznST;xsL?8@HhvWYI=Pmnn4v1(2MraZ5N9xt=SZVvKy184mbdbV!!I0My%%pDt8zxh0Wq;3GY^en-9y>Ybb#@!IJAJvRz?D8fMo4NTc|BFB;5unX*hltJ`$@IHmQ$?&-pt<uP;!&A`zc#!j~eZP!BE@`8o{sfVrW*$m<cQatqlNl@!vDR#%I$yqeRkiptn?8VmMjios_r;kCx}Y2r$Up%M8L-()B>3Cr5Kp{#M9$<Qj{jryW<=Zh_h4uT?GNeWPd{{_tQycZ%#v^X)HcLH&Catt)2$6oexToOVICyq@}JQShWU_O?mOdlvVBE$_B10-nC4p9VVC7?70Ad*;8XrzHx1uD>?3Z?;CYXn9^ZIC+FSQppFuj|d<JxH7xA@9TCH=ftZkqxNP;KOZ5mzSKTdG1ZG#jb<o%v4#L`211MN=uI%(lDJdR4tw6>2XuS%sE0v@{niV)^L!@L}VnX(|B#u?#DQvfvge;HoXYYeDie>K&eBWBhkZVHx*N$#To<|Og@s$VpW>G+?u@u9;rIn#_r7JF6|2Ps^%F*4>nEm61G`ZA_H_uVFTi;@7eWA%y%+_WjC<8r`mXya?a~MnOEcNoo{oUFG+1vv7Oz&wCpeoduAtuyr}Du*y>dW=bj(0%`kl}xI#FWxbs{>+JhT6YBDpOqh<Kc6FexpvGZGcbsYSm+-FwYJQmhU(kRKkt0qxF3>4N24Z=bF4{*YUq%5Z*y*uQJWIUzw+c9(_SJboSax4!-PnrHX2>)(A{%CiS>n8DdXTQjpwdvV1iBDk~e6>!9ThyzAcUAQ1*+MJpN5+j6?Gg1H8SK8D%B~OD3+PaDo#S7QV))vq*HQC%D2%1=yy4hh9bQU#&?$OA6NNwmr_9&l#O(ECirZ@+Z>*sqR8NAL0#@*W8VsF1F6IE4!*!k0{o6H@_rF&kugreDe}>V-yFHg9w^5YRJ^ZGM_T^)=Jmh%|W30K0I^s~e'
  b'^Z4Gppb*D>_NPjspcd$O-D>k#oj>6JHa`?J+XrP)N(R`0!@P)PG<<vH+lVimAn>7;?`Gjm9|ypMfV=3UN0A)uv-j`sE^(2*lRM9w9}Cui&OJ9CN2?!7Y}^cj3@xT;&_nEN&3gPR+_GTa3+^Z{$maX+1A+;US)KDc?qRMJi$@4;u|k-dZj+4=2>`(FHeV~MD3(AdH=MC)gdlW_@<Tm-ems7@*v{M)1aumVA4rWLNY);dmVA3bUh&8=J5|?`T2IptQJ#4(qgA2O6187M#O}}NXvCo<*(kt*qt!E&>EXmZelo24{4IX8#8MuQp3p9^toEQjDF|WyKHpTP(6aX9j)mUn1G$)qoZD`YdVBWmUHel@(mu#aI>iXEiX0<hmIU{Z9~uNc`3f4N45&TET>$q5@o?l!OFJ~IrDb<2n){mbbM^X%w?F~N{Wf}}NcS&v0Y5jj6Tf{7rVI9OaBv;fEy4oD!mp#!kPs0hG6NYl{5jgUZI}$~4{Ct}a_?_GZ|&i~daLwH+>cVAlhq?;iQ`1@U$aAQ8bb`GoRxi6#;PZiH6;dgWQ3%>E;*Q@KbSN%BesIs+uLi5?h{4TS#_qw>Vgn)NaPtp0u>pAks0Y$(W2uPG|M?6GBQ?_Vj$!OipUfaKd)VV_>EIc`t6$VBoTMPS?QX=YE%f8ichYqL_ief@QYrW4~>vhZE(HM31CzwXJCLq1vv=qDYEDzlr<YF4oK}6&7CN|Y$#%0c{_Mzc6g}6&^%gbrCS+zi<{FSKG3*~p_KRP^};5-AHzRH%Y;GbosJSbJFY7KjcO&|<4+gQr%~S_hPvreS6+#fQ3Nn07$hZ{C!fvlDSB7oMEu~}t^5(~S7l51>iwD)LM148G$E~(0|&j`^H=5DDjD=Zgb;Ls<2>Z_Jrj{OTQu9xr#`I-dfvWL56g>icFTzvj{WVnmIOH&D1#WP$(S^SEapdCxR8XA0`++4IQ12;;(2Rwl}ZEhz1^WEUM1KBAdun5%(e%j7JO<k`65c}JbnuNy6$48J&3cGX?ojsz4nD>BjTm{?_063+gG8bgBwlXu>J=mDj5vzW9i_KZ0#A!tyDHp-08`}&|wz&y0GcWZWycmA9e#boT*0)n<*4sOHm7}w!k)`6pK=GcujuuhCPX&w)G#sqwHm^ue6GIh)q9YnrmTz=q#m&B`YeE8A29{Nr_M>Rd^H=+??h`Wj3({_JH*30tm%$8J~HieTKaGD(!8C+i;u{8R4-eNh}k>BVXEXNy~e1>!KYf=*sr{ICfo&iR6q?R9AXJ<s!G*aiMvnJY$*>G#kUSj`>W8xa6FN)2vkjxVqfwX#4P>pBKyXW*5Z{Oz_n1`B9U~=t``rrp<WUO%YjCGxHhldNcEA*SiUlqmPc~yn8Jd;imhEWTfFUx#m+ylc_<@AyJew{@<<DPq((d(}vuFp)x(5jiZjPXj~McoI%Mz(dqC?paWjGytmIFWsxO_L`{fF116(9S8WsLPa@??$kklp+x@%aUZcrw24ucqlK$(aq4RJ>7@WOCF<iPSd{zb%))M5sXp0m8*QW4x`x#Uc8mJxg`cOf9clM!`+Ge`#DCRBIZ-qVU1UVkeCYcC;ND<QcI?GcrtA8D>ar&HEIAK^})yT`~ij_HKwA!&U@uSu0Gj*a2LwrES%N1gv-!^oxw&N}Z>7sdFufG|iJ)VV8h8ZA+$_vdYlpk2D9;tHW5w)WA&Gy<lS@M2Jw$gTR<2boQNJGkE*eX_BE(Z;Gb>Qx(D1VPPW*Iwq8^~)LE=CFMWQ#3po+rH0OmkOyN*OlH5zSRV{f1-{0FBTj5U|@ry-F0rq1A_T3~@8m(J$KrMog(|2>?&t$(}acb5B;Ew3<Z1Bflyc1B8J;CVG~MT$i<anFi2ZAc%V<yXRMC%(7Ds9%n3iU)h&cmgCU*%B@$DJZ}(smMsNu`crgKx$^52faJn}MaBwcko~EQ5lAeazRyQ4sg!co`0Dc&NWUf5+2IqcG+AufWk9*iBEuaypS#@nJ!Eq;58><=h(+xmME9Be;yXhEvg=-%armm5%cux`4V}{axk{1M5I8${s>6@)yHWgUt)DP%F!S!X%ZSfHv+o5rJt4gMZj$l&LFh)l=qJ}Ou6SanF5P7j=We||NVyGU*r6Wqim>-bK(O)Qdg*AoBIyb;kf=&cA`RY;CP}xD$`R$&BhbH#Sa-rC>bW+{;^g;ffmyKa`GDt$8IM2uHA(BI?iM%XhKS@rp!N?1A{!S|kA1H$kOxTv6282up07azqi|j+xE}q*uA5nJtS^C5U_uhSIA)L_g?eMc$TBwkpI5Is@9(D+W1><RB(it&rT!0t2o0j&65?x-VFiE<>-m)?cEgZbQ9A-VcwOle&YK!5g(-m2VSuznG&WI#icp9Yym&R1uU<Xyb!FeiePnUX{iRjx%Yg>8{-zWMce`4;R%}^f{L?xd!7aXF%<ZL~t|RJNqihz?e{Z(#GRd?(d%KazQz@AVIWyaG9^-6pj*#0gy0+-@6zys~^3<`<H?Am$r68RiWswkgI47)8_U*%x$0mt4?Xbw{UbxoBjAlaie0HM`Y+FXx?DLqGF$^>uNe$p+3Rpxw0fu*jH(t_V+OS$=ib-)`3sC}%6IJUGN6QKskp&DD9lbdF*eMCD(hTF&GGu^`xXEtyQMv``ST^J<?(}X^E1FI$<0!@$^{wEX?ZQYh7f)&N%t}uW@UUi+3HaHJRgizJ(8Pi@UO0_)zc=yeJ_J*3#?J%?A{e3gcEUK(#W*kq3NbdZH$vv0iTKYNylB7d!twtnb~_KRSoxqEZ&az|W|yQcJrSI**YTJh_}{--h>n4Xl0V4ue~0_@d{Xhu-Q%egV1x%1)3Y;emsixj6med&qi6-4a*i=XOBH>ewHR+ikU{lkSC#LF#nK4|hfX6)NpBVmp;Cp~klDR6{k?Lz2i~mVC=JRm&!O9;CXu}PWFLQsOQn{)Xn~L$2Rx{<bo~McyNn$LcZKN_8$gHr$|d2#zX<3LBzsvT^b|4^b6Ht^h91DRwL6gMX&}e(`(M<ODE|g@{c49N^{nV}me$ipuMQW_O86EL4HcV<xoF06jmuxb&j?A1JiIz+o)#F^@|qx+DQiy)S2qb1D8@vfFh$m04H(^`%|2xf4T|<X{;py`BaV<fem{jr?!mk@;KjZP<NEx^-<76TvWgRHu*yKXze!4~eNTehtzu+s82;RIwP>tkCmslbEu2Nb<l=}3wB2F)`?z7*86!Zh5#O%1!`|*M^t_i@F(pegz#&OMjwB%fmjTeKbqZ*v2u7q3r<r2R&!J0V<J^pPL<(@$t)R9I31O1+6Iy82wOIiv8E=@byJpF=$LF^f5j1X*_0?1aT|Icsp551@uH&LgOcD}4%i4&b{1wH|S7{08lg|rBMsUK0Hc|A5jR4v-U|UHTxC+@otGJ_Tp81Jj2sslM7}&a6T2j03ZZ6`A@o!iN-}Ke%8su6R@I$wDm<vtWTbUzJOb`aV?Bs-gjC3b1G6_7G-<{&KP;C~|P%J`A8K2FXYl11s`}3;M^lJ3BTbzE6)<hc~#B9HSkRA>SEixh0BKx9_C9)!JOT6u{!RGsSi5JvkMob+lG-K_*EyvfN(LY^}y*B!#eA)qQ^x7+-nc+SkftTNz<G}dy&bpqQZ=d538=<<2GHdZZK^vLBSoJJ}(w&X4e;hKHBZ3!u6?^Ao&+NIHJN9XM6)-D8=&nvmOP12UNi`e;P}BS-I_B-i>-N?6Qrc>;y_jm859gE#0Fj8XMj_^2<ZRHLqCYwpr9(*0dOetdNnG5|cm*=hCWI2^L~tZ2#B%uh6&+6_zJ8!`Fy~uzO)bGkvcG8}juH#G;pw)SrcxPcQo^R$BW{?{@nFofc0H+RKUE(%vbsDB+VjEPPo|psBV=OZ!^`lwe5$-r!0~Y0+Jn<B9Ph6G#D^UmPWe1?g--gRP#A%q<pBLEbuYbT*M^xm=;5S}%O>Q3Vy_kL<M<bMbxej^@o{|6pj^WRP<hdmZJKq<b11vliF|zMa;ld!HV2A86Bc8W5o8bNva_Pr-M(mCj${%ApmFlT@reTrm+dO{5D1RTr$g+4^z9Yna42!OOe(e{{@3XX5t>7)CdzlWXb3VA=8}n)0?>Hi9JLTom_@2xLP05-P#NPj9Uk?uoxN|jOkaL}Ip#(DuRav((u8AZV?YT7ekSEIthgZqM}c<Oy^>Wy9&EFGPC4f+bm={3ev;0w(b388N+V~MTFww!4HMl3o{v8{K3Q?qeEH5a$#wMEHg)6Y@O!C+1fC5@BhN(z=}<`o43@godTO>1O#s|&sQv2vuKkln=rp*-vO09lT17i#V}HBl3E5T^Tn}fR4tbb^viB%x@rB6OZwohL6%cKXHP|1?f1&%W%y8C-;Km6W@Z*l^ib1?05&<Hzktu}&1#PSHs9xsRu2VqKT~KJMv?5KyL_Coc<3Xz}tJ@gE4z5sl3#a3b84+}qX{@j!0Z9jD$V#Rq=T!S5h_v^uNYp81faK-~WS!iQ&8EP5N>q?3sE}?{SFsz6L`-g}<ctH5rOic&7g02wig3jOWy56?%s^p~c|b9~sw9M?Ahd#lIKn)kHnrMACn(W*rX0qAv~Rd5!u!2om*kZmnIMB!;<rFIL8LE<%t%^l2m;EjT6D@0RwUy=3Q$NX!O~dT07wuBR@Kc(SYo3BV;fDOm~jJWZ6F$`3JpmFVWOCo0~-}oODs`5$(+O#)?UmCVA+?9!i$3$ZF9u7hj5wJsA$onV$oE-qmHmjm5mgESefKZNDVepvCS9PT3&YaJua=<R(Kp>fm15PiUHJZQBHKSB~5V5Ff3xrBhpN=G;~9;O7v=YjV>v>dsePA#UsfTr|t&nK?j*!vTGS_FsCNe%9X`qP#?~22uHHS_dlsy$knbp9>TF_xmX=vg*woX`o0ce5Ja<&#l^0dQ)C(dpj#607zjJBjyx;(IN3B)7!G^ZUF$VXULB-5K=3I*20>t5$2#Kf^1?I~qy}`-b@a$bjukkP-Som6x?!xSa&*e{(0DtP9#hmObkixLqa%kzh?E-!kWxY>4=D+8X*IOUBj~_1g&>D>hicb%g>=TZ&PRtF=4-r<83;$LzA{1)o9n~~r)=&j3MH?a(=(aMjwB&OMP3^!FPVCx4ivcC7RH!cEL^5_O2gssYkUUQ@^tsGIM03EdTZBj^2(+7H~n2~vXwH=9km2oaBM{|J>*B>sMYewHXJZ1(=D%dy_v|YOP`J+_%P&j9a@UTh-EJ0{hHl_t0+;@Vo<qp0NO)H=1AE<mI<K>qizsA+0m*PVVGg!z|o;Ac)(qIyJx`GkMPiqSP`JEAfrDGAUV<>h8`}f54s{3gRu%I?4yD#V7@2YwYX;O?K5cQVHQI{0~llAxCfcQKK>!TTO=zYs;J5F(e;QE33h1R1Tt0YqD3As=Dz7l&aHv4tHV07M{{9cb^$8&vw<5Bq(omu3JCp0CC0gyaQps#zun<y@?TuaXQ=AV;{Rbug#n15{YDg`&B|AI7talJRev9O#nRwlAYaV+i=zrwBY9bbXP>M&ksCa9kb4q%R94S#4So*BKMgKBz}>cY7`5#$tOwy$-I||d+IyxZY{-%;yJLHZZ8)FWyWBEK&1T6g({I}fpI&)m*6YpvcCWNGUN?*}j*z~T1i1TlKHXf9%}NjM(N1h3*zojNmBVZrDaY6EE{Y=08d>rSFcffI!-%PajTW&uU~oq-ajiRzTKY82oaau+-zX;DK+8dmn)+;SwF#dx#~WPRXo<o~AQ>N-g<w_SK#w1-hE5G_PmMI?154CJVKcW)u{ZuOEMT{GkFmiIs}%3eD;!&$-7lrzWQS`)$FGDw4N`wy)@p$2QGn6hfH@o(1%4FCEzx(<!wbI>Bc~)oq*aWQFawtd0FtUQqWYI-4@_&<P=S1>U)`pRW(oY*|0oM6^wlpgKX`yRje6}~UyAvY5Qz7DWp8UIzQ+SxAp*3`0_PiWU&BM7Jz|jU)+RQ<bZfKLrfO3jrM-S79=AO-3NUR)O`tXmMufZU$EgTn%%3`r_ZuET@<R`zBWQXgaLtNOrycX#``n2kb~Tse`8uHFGw2{lILgFhv6x)D;}{4jaE>zN&BX8XF5ZOaiA$PCmDXzO?X64`9=CyPd2$Nhxj>{+F9HhNO)qV#*~d?V2on7}O<?=2FQa|)z1JRF`i~w5s`NqD87**FL!^Q5V)gc_R6S3Xa*l13sfrJT==aq=Q51;6JtYT?EGuZRu;!vpV_>6n_gc!T{-NqLf)B?tSaUGB7Afe2(7X^!`6|8i^}7bor9^mHB-PRT!rqG1Mj9iwo!pFPxagnZ?sfaUak<mA)yOWRg6uIJ4sAFr+E7DhBvYn&+uV44zW=6omUo}Be@!H$5%BBud}0BpxmQa?w9(r9UTivZu2(S|Wq`{BQw_h_LA#M8S{F6u5YHIb?j7wp#|ErrYEKx-BM=E<6o(ac6exZc1_m%ds0lU`fk;lg?xVr}-bUNtJ>j!I&+qVq!6_+GWuCu65Pey1=e-rjj8rFARO9jEwk404qv)3MqJO7sdhx*?_Cv5bXRXvCLxQE53sR=b7=TwP<r)kW@|r3{=tVEmaR$~{f?_}(#W*M`^4dF%osY=7Tl0In*ivcz9Eq<@ujA9gaGNQi+Ce;)2&LHi>X{XmSL=n?{a!JxuQfc*`{8&MPoFZEMK2a&?PVA&996L=LNQzbN)B9A!B>gkCcAgxxvR$pn6*+gXEYG^J3KgF%7>D=DDluOrh&np&7oH`@?K>ZBk$S~tyz;tnsN1nry$V&Aq`FRP6&>qM?(_Do*7k2B6ul3_4)UIqSu~y`_WI#rUgDlFdr|Ey&r#g*siPO-O!RG{~zU4&N5h~Cz5FvW1M*Ye2_yQ2LosJCW)Fs<o=d1R3hqTH~7Reg}HEbRKK2>+HIA;6QD`0G|(fdemPNgv$pZTxUIXvG+>38wbP)@W@9o6GzdFo_2>QTx3KloEcF|iGA17Na7VUr+4AjJ?+Q>;Wl*J71kbK3icFLpnrnnIffj~V_Y`eH(H;zC;6!7ZUhix+Z*CS942yOhK&*%iNaA71gv?lmV-WK7p(<!<Zz46sJgVvWs1Qy0c&Os+Q7EryQIC#2JQ25wPmhJTLtKF*GG3~q56SwiTytF+B#N&`J~?*y67#6K^d)x3Ty93%&_22jV2CY1<UJ=!yk0)Nj|>g*J7DW<C%Vp<nb>Ln6*|ukhd0&-Vlm_^!x0C7uDPf}Ew3hTH@z+I63dxTUn7aqDV1HppA&$~G~%N<yIR%cG{m68OI6~S2^pI!Hriu&+3>Khw?+PVhi$LNFAtEY;yTWE8J~=mQbNg;to~wXmEKkveLuxuaP3Zht^;5kE<PIv|5~^1bcW?0QCw>+Fff-qs;xH^bzPg8itkVskVF7MfyohOtpZ><w|KimP7Yhdj8fPZY{p1#5?Xh__9iWhe<`ktojfT8>zP&2_u(?5OjnI11-X)fp-sMp*s&*TS!qJ_HKRl@UuaXhw}ME&yf7Ie3lI`oDA8g_n(uQMBQ=sTRNGh<(iCXEAcERfJKkvCkV`FS`wS6_h8jp%U?VIWLRQ9Q!gDF;#TX^8T`79)5~dmAP|a=z&3W?{rw}Q(j*uya*=jAhh%nG<(Y%3{t4qtmgSejEW}2=pD47fr!CBbR3RduWVzYFpJ2=ETlURalD_9w37`bU=q@mEQ9C49U7P0pjv9(Dum5ec~72B>wg2LNDQM$sN_>wf1aOw!tM^af=#`koUl(lZE3aSBAtfnLrZl%5O)mFt=DhljySN6B)OR%~;44?=lhzH72P>7m+jE_*a--^i^o^b4kK{5Vn)lU~%hUUnD@hLF2FGIy})T{bhgiBK;Efl9_%3`GoR1{(J7$E{yC9;)4U=*24*sNtT6uY6AB<QPb5(P+LHjvsCw3K5Qk0t_*HXv+EMuixJ*piMkn?Z&PXG}@4Cd8v{3N%v!Fh=Yn)y9)(0nMpU(q#ZbgS(QpvD6ZS6cVUXN^z;MKp7b~GbwJtrwqo3WLX+#Gdb4pMhO&FHPYIJT7a~Zg@lO>)ZC1ymMsdl%c6uAZ{q*G3N&y*TkCtRwNC&_Q2_%3oi5N~ui@zwxEWd&TyQ?5_;wt+O#r=#h%?NBJ9O4wacNHNl&n<HkRZ^^`F2o@$-TU>l}igXz0HX(#LW>tI}uh0Dl|*X$iWHl#!Oj(Bo9N6J3rqYqsOdSf+GY0_FS?@F?5Z8=_yl8=RL6jTJyvGp=$_b?dzwlrIiX>jcmY}h@b2Bl>6Q-Pv(*1+D))PtI@q7uXv#z5bqCDtxk9QiwDkAAMyEIU*D&Y%Z;U3r*(ZkNuz*JS;b(2r3}d0=yGSIX6?mkUe?mWZ}T9zCLqddbu@kW`<IE{X-$gJw>wS&=zzG3fI=8Fj?Z|(gx7mQek*kYGeG#|uu<zb+grN_GW?kwsww?!7XbC`4f6FT<Smt%68jbyHbS<>)>D0}oMHTD8S?s5J2X^~yR&efmg9|IQ@e)nMIrknA@SGGM>Xxq&~v=C3b=G(@#D1OjW_XdSo3O~4Q<2g4PwommJZ5m>rB9CK7#72%XXAo9U>z+kwzVtbJ|-winf}8@8h43J;k-6b=c4ZeDx%f@=#$frqIMB=kHB-(jBEt+Sg|&1u(-3<k=lP;VBH_SY0xNA2<>iV>cER(?#^qaQLqC9a3~*u!6f6+D4q>Cam2k^y;~qMbkKAtseV<utHxLGgfJv)9LO?H1RG9c$Xgc<aehn8*KcCezRUVzI4eur1D1H6A2m89>jOo)}P7rg&pOqN4u;;4tYU5sX8uO#B?Biefrn2=h<H-{X4z<pmz1}W2IDg+5H&Uq6a39RlPj=J=K&R*DQPaW92KP@=44cQQ|sP8PJ(11Pd~05DXpO`zpIgj%SLSpP7-{NHM~Mh+J>@&y+%gJw<xzg#@53pEV3hiQy}qIuai^{=?uC8CNpdNG}YhD4;94r#3!I!a|6>{u)~nu_h|mmViNGuVdjN@U{Dt$q*1g{ZFlP+xaNDy=8B}hlu{2nY^ibC^j%dFVVpn{N}|(M_nx*2m%Aiz)7IMAvDO2oij{GRa;lJkL->$>lX96K=|Y2NX@qk<$K?4G@X0MEfqrYFuB3V2vUS#q>F_X4zCL*w5r51c$kfJBt(YHq9egq73>hMCDreqVr`+G5M;r0mkWc3<vVGXvs}J1HNde@pg}R!w8kP6Wt;NeA`yzXc~G2h)L^r_oLm%ex>Z6htjtFS3fj1%Y6xJ(1mN3f=vIqEFB@{LFy(}OCJXV2ALWkje?n&&_{JPa)SyGX&iObsAfn5Gqg(6#8<=iI_V)gU2w4*WWnQchh&D?XZFj4(dti^e+f&(6Qz_?<0u*?b7p0q1`tfVe_nK*?Zq-zSbG0b7fsd<J;UQlYUwEP$E<o9+^Q8vXh{Gd0Ib)K@bEMzWqA2yY{i?^w<D0VRqHTI28O4O;GJ_&^ZY-D+%%}ElkJdobx`Tb(4;_1!F3dY$9~QKZ2CqQt*QZv1w<hM5yYB8MNISWA0K}@}WUKlR6oOzt3^Z1SetO7L-2xAmC!?;<x9IS--Q^n^3&hGm2w!HLw~m-MB9X7wCby45(Mn=X@F!A{V8kbviiW^}%T1Makn}@dTh`E7RCz!qLs)FH)yG*d9ZjfM*NSg8@FrC1>h64j;CcT4yz<XJ2_KAHcrMlT?fyOd#w*Gi6wQmw)}pQpDaOsdSa4wCU>1QR`>1a#X$n?|UhNOeOTmwny2A<wVA1=0_WfyYe@Xpq-@k_iR)?t_$95u+H0n*>F(pECnlQ-nRQyn1lx-fZ2d{sNxB5+Pjs&50R>^l)sd>RF?mx5=APJ``>f&e7MjU#kkJOFJq%maB^tKcNgn(R#3Lb*-{JfN9_xP~`=<i60I588y*Vz+T`ogjN>-UStL{nd<{A7Xhli{A#_8IJ5^;N2LNoHg_<Yh10z1DABmc81e<<4YfVu#tDdEXYjVXuVcXN>~R89f=r2rSjT8ltt9hcNV!$?>6`v31U2#JHCs1lo_nM;LR@(=hD#ZXWyV<>c^4TP(DOErec$3aOg}L1GdGnet=2DGOJ%_O?&;?Z3P<iLQL?%f`-&Dm2(6!bj5#=hE*ZYnO<#@2Z*D*=8kjhGbCPLKp=a9HeZLfrA4JFXZ1ExiLBckkZ;$7bp;<5P;hvyIMT^*G@w+{CDN3Q13XG;ia)unE7!8Rp+xpawVC^QEc!bayuPBHt?$ntu`6b<5<}jIlWSfFhT_=3svt1TfrK8rFqjS7u8A}>f5zeD-s@2kpXeb497^^vlKW4Jr%8~#lap7&T%apMP;L>NWO6WUwhEy_gd(JFiHJ%@tzoT%MF)Xcu&=yUExy=yqwH-C@XqdYSo`B)^pXp2{)co>PEXz)~QAjArk1Zo~i1*!)vLXXb^%3fu-QJM=pkx@GXTKg6!HF$#*zJZe<F3=OH)i{dmOmn1;j83Dw~kMFInwdDWd0=v?#Eu_WSZ7c3`O#sL1b$=5rk5gIKDMm22pHv{s#=R-2a3L#`ubxyE|5uKX`mA`KVnW1^b4VpCO)hb=MuFD)aTH;s;slDcB?%x74Oe`&w3LN;}*Y5JPkbf<OTc=&Whxp3Cg8tF?pcvD1D=3jcDKwgWhFIIkpDi}B^3vgg5(y<CI!}iS5lq658R$3lS)l)Ht#jo4YbnG_9k2N5@$wz?DLz*tT^{&{sudw0>e|a#z>+gLIJ|CN?u@aXn4V{oM0xLQkDRU*DE?K<6EYEa9i4=F`D|5wSKnp$Bzo6dBGMeBNXcE7ib7k2%E5{7-J@LVt1Ja}>CJ;=_%W0b3A7_p+dx%P2qHy&85-k|!~1*VK@LowI2#oG$XhPB+&um1Gn&LRhWpATrF*40V{DZ)p@K~IUo<Q<NgIu>rU(R%d3U9@kT{_-7Mo|qS3;c(E7m+R7XwT!h{!$pv%miraz!{$koRHq%>'
  ))
  require(len(data)==598117 and max(data)==1)
  return iter(data)

def partners(p,pay,mt,rows):
  a,A=1009*C//10000,1030*C//10000
  @lru_cache(maxsize=65536)
  def rate(b,c,e,f):
    d,h,k=sorted((-a,e,f))
    w=0
    if mt==190:w=wide_discount(A,b)
    if mt==185:w=sum(v for x,y,v in wide_rows() if 1000*b>=y*C)
    return occupied(p,A,b,c)+w*W-pay*triple_ball(d,h,k,75*C//100)-(1650 if mt==225 else 1810)*triple_ball(d,h,k,C//4)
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
    return max(0,t-divup((1051 if mt==225 else 1000)*w,2))
  start=3*C
  todo=[([0,0,-start],[start,start,start])]
  count=0
  while todo:
    l,h=todo.pop()
    y,u,v=l
    Y,U,V=h
    norm=u*u+max(0,v,-V)**2
    if max(0,v,-V)*1000>1733*U:continue
    active=[]
    for _,maxu,low,high,cc,cap,q,Q0,cut in rows:
      limit=maxu*C//1000-cc*y//1000
      if y>cap*C//1000 or u>limit or norm>4*limit*limit:continue
      value=(q if y<=cut*C//1000 else Q0) if q>=Q0 else (Q0 if Y>=cut*C//1000 else q)
      active.append((value,low,high))
    if not active:continue
    value=max(x[0] for x in active)
    L=min(x[1] for x in active)
    H=max(x[2] for x in active)
    if next(CORNER_SPLITS):
      count+=1
      require(count<500000 and max(j-i for i,j in zip(l,h))//8+1>=90)
      todo.extend(halve(l,h))
      continue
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
    require(t>=value*W)
  print('Success boxes',mt,count,flush=True)


def packing():
  global BISECT, CORNER_SPLITS
  CORNER_SPLITS=corner_splits()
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
  expanded_edges(158*C//100,11666*C//10000,168,55,price2)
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
  error=kappa*cost_per_half/Q(".168")
  require(error/L<Q(".003441"))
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
  fan_check()
  asymmetric_fan()
  projected_fan()
  oldface,edges,mean=two_points(price,more,price2,rho,L,cost_per_half,eps,t,scale,after,lift)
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
  # Share the ordinary IA length among all copies through n/4.
  # The short family is now inside the convolution, at full weight.
  factor=L/(2*p2)
  rate,tail=Q('.0137'),Q('.0019')
  mu=Q(5100,5076)**3
  require(n2<1627359 and n2<2055780 and cut*r2<Q('1.22')*rho)
  require(max(k for _,k in rows)<=3680)
  require(factor==4/G and factor*rate+mu/4+Q('.368')<mu)
  require(Q('.0019')<Q('.0113')<Q('.0126')<rate)
  for i in range(186,210):
    bill=sum(k for left,right,r,k in gaps if left<=i<right)
    small=137 if i<201 else 126 if i<202 else 113
    require(Q(bill,10000)+factor*Q(small,10000)<=mu+factor*tail)
  require(cut*r2<Q('2.01')*rho<Q('2.10')*rho<Q('.5'))
  base=(6*19+12*rho*(Q('2.01')*11+Q('2.02')*13+Q('2.10')*94))/10000
  slope=(12*cut*rate+8*A1*tail)/den
  require(base>slope*n2)
  S2=(scale/den)**3*primitive(base,slope,n2)
  budget=L*(Q('.001')+shift)/(1+lam2)
  require(lift*factor*tail*(penalty+cost)/4<budget)
  require(factor*S2>Q(2402500,10**12))
  print("Joint short family, lower trillionths",int(factor*S2*10**12))
  total+=factor*S2
  # The short convolution is included edge by edge in expanded_edges.
  # At most three half-chords in short units. For the long ones the
  # far vertex case gives length <= 2+1+1 by applying the pair test twice.
  addon=3*Q(7,6)*Q(137,16*1911)
  require(max(4,3*(Q("1.733")+1-Q("1.1666")+Q(".055")*(Q("1.1666")-Q(".67"))))+addon<5)
  require(Q('1.05')*rho==p2+h2*rho and n2*4==last)
  require(factor*rate/64==Q(137,16*1911))
  print("Both families included in the enlarged chord calculation")
  motion=price_motion(more,after,scale,lift,den,last,moment)
  alts=[edges[95],mean]
  for e,bonus in [(66,0),(72,edges[66]),(79,edges[72]),(95,oldface)]:
    values=motion[e]
    print("Match and extra",e,*[int(x*10**12) for x in values+[bonus]])
    alts.append(min(values)+bonus)
  print("Six face alternatives, lower trillionths",*[int(t*10**12) for t in alts])
  require(min(alts)>Q(17505000,10**12))
  faces=4*Q(17505000,10**12)
  print("Lifted survival sum before faces, lower trillionths",int(lift*total*10**12))
  total=lift*total+faces
  beta=total*(4*P/3)*eps*12/(Q("1.414214")*(L+error))
  print("Packing deficit in units of 1e-12, rounded down:",
      int(10**12*beta/(1+beta)))
  print("Reciprocal deficit, upper thousandths",int(1000*(1+beta)/beta)+1)
  require(next(BISECT,None) is None and next(CORNER_SPLITS,None) is None)
  ceiling=Q(12740,12741)
  require(1/(1+beta)<=ceiling)
  print(json.dumps({"interval":["4000/4671",str(ceiling)]}))


if __name__ == "__main__":
  packing()
