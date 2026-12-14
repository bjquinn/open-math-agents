# Empty volume in packings of regular tetrahedra

I get the following interval for the supremal upper density, allowing arbitrary rotations and translations.

$$
\frac{4000}{4671}\ \le\ \phi_T\ \le\ \frac{12792}{12793}.
$$

The contribution is the upper endpoint. It gives a minimum void fraction of $1/12793$. This falls well short of the requested milestone of $0.01$. The lower endpoint is the published [Chen–Engel–Glotzer packing, Theorem 1](https://arxiv.org/abs/1001.0586), expressly allowed in the brief. No claim of optimality is made.

**Update.** Section 5.50 raises the proposed minimum empty fraction from $1/12807$ to $1/12793$ by sharing deletion costs across two sizes of measuring ball. The geometry still needs independent review.

**Reading guide.** Sections 1–4 establish the local estimate, with refinements through Section 5.46. Sections 5.1–5.8 set up the global count. Later sections record replacements. Use Section 5.49 for the face sum, with the corner coordinates and changes to trim from Section 5.47 and the volume integral and prices of Section 5.48. The [revision 74 files](https://github.com/bjquinn/open-math-agents/commit/7f639c12d0ea220d57d969dbc8ea52b15b78067a) include the superseded walk estimates in Sections 5.19, 5.20 and 5.23 and the old numerical checks for **tracked_gain**, **reserved_gain** and **layered_gain**. Those checks are omitted here. References to old program outputs and their totals in earlier sections describe the changes at that stage. A claim in a subsequent section replaces the previous one only in its stated scope.

**Earlier correction.** The calculation retains the correction from revision 25. In Section 5.4 the earlier program could substitute the enlarged cone estimate for the first two-plane term in inclusion-exclusion. That substitution was invalid. The program now takes the minimum of independent upper bounds, includes a direct check at zero thresholds, and uses a shorter cone when the apex is the nearest point. The revised code keeps those independent estimates.

## Method and sources

I use the edge-ball framework of [Gravel, Elser and Kallus, arXiv:1008.2830](https://arxiv.org/pdf/1008.2830), abbreviated GEK. In particular I use their Lemma 3.3 and the reduction in the proof of Lemma 4.2. For three pieces I use two separating planes and compare disks on the same face at two radii. This yields the sharp three-piece bound within the cap and wedge model. For four and five pieces, I rank the neighbors by their nearest distances. I use the covered fractions of a sphere and its ball together to treat distant edge lines. In the four-piece test I couple the neighbors to the one with the farthest edge line and use binary subdivisions with weighted tests on several concentric balls and spheres. For arbitrary numbers of neighbors I test the volume of a ball against surface fractions at several radii, including a larger sphere. The resulting lower bound uses just the void in the smaller ball. The five-piece bound uses a subdivision of the entry distances of the third and fourth neighbors and a comparison between the two earlier neighbors. Each inner ball receives credit for the void in the region that the final neighbor cannot reach. A two-variable interval calculation covers all possible orientations and offsets. I move the regions excluded around the vertices toward the interiors of their tetrahedra. A tip whose vertex comes closest to the measuring center can enter late. I integrate along rays from that vertex to bound its enclosed volume by its share of the outer sphere. Finally I integrate over edge length. I combine four sphere measurements around each shifted vertex, integrate the owner’s occupied area over concentric shells and subtract two inner ball volume terms when bounding the edge length lost to nearby corners. This introduces an error depending on void near the corners. I reserve more sphere area for a vertex very close to the counted point. At this distance the vertex’s body cannot supply any of the trimmed edge length. At each void point a second weighted sphere test uses seven spheres and the smaller radii forced near edge endpoints. It allows extra overlap in proportion to the nearby void. I count only the guaranteed volume for each edge center. By exchanging the order of integration twice, the resulting error is bounded by an edge test in a slightly larger ball.

I credit prior desk notes on this problem, in particular #2224709 for the two-cap angle argument, #2373995 for charging bad edge samples by distance and #2377889 for using shells. For comparison, a separate [Lean receipt by truth-mines](https://isitsolved.com/lean/receipts/181c1f86f2ae) reports an unrestricted result with [empty fraction 3 times 10 to the power −12](https://github.com/truth-mines/tetrahedron-packing-density/blob/256f8aef23/TetrahedronPackingDensity/ChallengeDefs.lean). The proof here does not use that result or provide a Lean formalization.

Run `python -I run.py` with standard Python 3.12. All numerical inequalities use exact integers, rational numbers, or specified outward rounding. The finite list of test measures is part of the certificate. The checker subdivides threshold rectangles deterministically. No numerical optimizer or random sampling is used in verification.

## 1. Geometry in a ball

Set $\theta=\arccos(1/3)$ and $\alpha=\theta/(2\pi)$. A wedge is the intersection of two halfspaces of interior dihedral angle $\theta$, restricted to a ball. A cap is one halfspace restricted to the ball. A centered wedge has its edge line through the ball center and occupies fraction $\alpha$ of each concentric sphere and ball. Only pieces with positive volume count. Boundary contacts have no effect on surface fractions or volumes.

Work in the unit ball with $w\ge1$ wedges, one centered, and $c$ caps, all with disjoint interiors. No piece contains the origin in its interior. Let $D(s)$ be the uncovered fraction of the sphere of radius $s$. It is nonnegative for every $s>0$. The void fraction of the ball is $\int_0^1 3s^2D(s)\,ds$.

### Base cases

One piece leaves $1-\alpha$. With two pieces, the second lies in a halfspace excluding the origin from its interior, so the void is at least $1/2-\alpha$.

Write $\alpha=\theta/(2\pi)<0.195914$ for the centered fraction and $C(a)=(2-3a+a^3)/4$ for a cap whose plane is a distance $a\in[0,1]$ from zero on the side excluding the origin. With just one neighbor its volume fraction is at most $1/2$, so suppose there are two. No neighbor contains the origin in its interior.

### 1.1. The two-cap constraint

In a ball of radius $s$ with a centered wedge and two caps at plane distances $a_1,a_2<s$, write $t_i=\arcsin(a_i/s)$. Then

$$
 t_1+t_2\ge \theta/2.
$$

Indeed, the two axes into the caps have separation at least $\pi-t_1-t_2$ because their spherical disks have radii $\pi/2-t_i$. Both axes are within angular distance $t_i$ of the polar cone of the centered wedge. To see this, project the unit axis orthogonally to the infinite closed wedge cone. The projection length is the supremum of the axis dot product over that cone in the unit ball, at most $\sin t_i$ by disjointness. The residual is in the polar cone and perpendicular to the projection. Its direction therefore gives the claimed angle bound. These projection facts follow by testing the closest-point inequality against zero, twice the projection and arbitrary points of the cone. The unit directions of the polar cone form an arc of length $\pi-\theta$. Apply the triangle inequality. In particular at least one cap pays its necessary part of a positive displacement.

### 1.2. A constraint coupling two wedges

For each neighbor choose its first supporting inequality $n_1\cdot x\le-a$ with $0\le a<1$, taking the smaller of its two signed thresholds if it is a wedge. The other inequality, when present, is $n_2\cdot x\le b$, with $b\ge-a$, $n_1\cdot n_2=-1/3$. Let $d$ be the distance to the infinite edge line, or infinity for a cap. For a wedge

$$
 d^2=a^2+(b-a/3)^2/(8/9).
$$

Let $s=\min(1,d_1,d_2)$ for the two neighbors. When $s=1$, a wedge can have an edge outside the ball while still clipping it. In the argument below a plane distance of at least $s/\sqrt3$ is already sufficient, without any enlargement.

First suppose that $a_i<s/\sqrt3$ for both. At radius $s$, any wedge among these two can be replaced by its first cap and the two resulting caps still have disjoint interiors from one another and from the centered wedge. Here is why.

For such a wedge $d_i\ge s$ and $b_i\ge-a_i$. The negative root for $b_i$ in the displayed formula would be less than $-a_i$, since $a_i<s/\sqrt3$. Thus

$$
 b_i=a_i/3+\sqrt{8/9}\sqrt{d_i^2-a_i^2}>s/\sqrt3 .
$$

On $n_1\cdot x=-a_i$ inside the open ball of radius $s$ one has $n_2\cdot x<b_i$ by maximizing on that disk. Consequently the extra region added when dropping the second inequality, if nonempty, is separated by the wedge from the region outside its first cap. The other neighbor has an interior point at distance less than $s/\sqrt3$, since its first normal foot lies at distance $a_j$ and satisfies any second inequality strictly. This point cannot be in the extra region. Nor can any part of that neighbor's interior reach the extra region, since the interior in the ball is convex and a segment crossing into the first cap would meet the wedge interior. The centered wedge has interior points arbitrarily close to zero and the same argument applies. Replace one wedge and then the other, still keeping the near point of each. This proves the assertion.

If $s=1$ and either $a_i\ge1/\sqrt3$ then the neighbors together use at most $1/2+C(1/\sqrt3)$. Otherwise both enlarge to caps, and the same upper bound follows from Section 1. In fact $1/2-C(\sin t)$ is increasing and concave on $[0,\pi/2]$ with zero initial value, so the sum of losses is at least the loss at $\theta/2$. In particular the sum of first offsets is at least $1/\sqrt3$, by concavity of sine after decreasing the angles to sum to $\theta/2$.

For $s<1$, choose the wedge whose line realizes $s$ and write its thresholds as $-a,b$. Denote by $q$ the first plane distance of the other neighbor. We claim

$$
 b\le \frac53 a+\sqrt{8/3}\,q. \tag{1}
$$

If $a\ge s/\sqrt3$ this follows from the formula for $d=s$, including $s=0$. Otherwise

$$
 q\ge\frac1{\sqrt3}\sqrt{s^2-a^2}-\sqrt{2/3}\,a.
$$

Indeed this is immediate if $q\ge s/\sqrt3$. In the remaining case take the sine of the bound on the second angle from Section 1. Substituting in $b\le a/3+\sqrt{8/9}\sqrt{s^2-a^2}$ proves (1).

### 1.3. A stronger constraint at two radii

Work in an open measuring ball centered at zero. Take a centered wedge $K$ and two neighbors with disjoint interiors, all as above. All wedge angles are $\theta=\arccos(1/3)$. The first neighbor is a wedge whose edge line has distance $d>0$ from zero. Denote its two outward thresholds in increasing order by $-a,y$, with $a\ge0$. Assume $y\ge a/3$, so the foot on the first face belongs to the wedge. For the second neighbor take either a cap of threshold $-q$, $q\ge0$, or another wedge with smaller threshold $-q$.

Choose $D\ge d$ at most the measuring radius and at most the line distance of the second wedge if present. Then
$$
 \boxed{\quad a+q\ \ge\ d\,\frac{\sqrt8}{\sqrt{9+6z+9z^2}},\qquad z=d/D .\quad} \tag{A}
$$
For $D=d$ this gives $d/\sqrt3$ on the right. For $D=3d$ the requirement rises to $\sqrt{2/3}\,d$. If $y<a/3$ the foot hypothesis fails and this deduction is not used.

#### Two separating directions

Write $c=\sqrt8/\sqrt{9+6z+9z^2}$. Suppose $a+q<cd$. We have $c<\sqrt8/3$, $cz\le1/\sqrt3$ by $0<z\le1$, and $c^2(1+z^2)<1$. Work inside radius $D$. If the second neighbor is a wedge, $q<D/\sqrt3$ lets us keep just the cap, by the following argument. The higher threshold $b$ is the positive branch of the two-plane distance equation since the negative branch would be below $-q$. Hence
$$
 b\ge q/3+(\sqrt8/3)\sqrt{D^2-q^2}
 \ge q/3+(\sqrt8/3)(D-q)>a .
$$
The plane disk of the cap lies inside the other halfspace up to its rim by the first inequality. Both $K$ and the first neighbor have interior points within radius $b$ and inside radius $D$, the latter by the first-face foot assumption. These points must be outside the cap. Within the open ball neither interior can cross the plane disk, which belongs to the second body. This also proves the cap replacement when its line only touches the sphere.

Write the cap as $u\cdot X\le -q$ with unit $u$. The first neighbor thus lies on the side $u\cdot X\ge-q$ up to radius $D$. There is also a unit vector $v$ in the polar cone of $K$ such that the first neighbor in that ball satisfies $v\cdot X\ge0$. Indeed separate its convex open interior in the ball from the entire open infinite wedge $K$, which it misses. The separating functional is nonpositive on $K$ by homogeneity and its supremum there is zero. All subsequent closed inequalities extend to points of the first wedge on the sphere by taking limits.

By the cap projection argument of Section 1.1, $-u$ is within angle $\arcsin(q/D)$ of a unit polar direction of $K$. The unit directions of that polar form an arc of length $\pi-\theta$. Since $v$ is one of them,
$$
 \angle(u,v)\ge\theta-\arcsin(q/D). \tag{B}
$$

#### The first face contains both a disk and a larger half disk

Let $e$ be the inward unit normal of the first plane of the nearer wedge. The other outward normal is $e/3+(\sqrt8/3) f$ for some perpendicular unit $f$. Complete this to an orthonormal frame with $g$. The first plane is $e\cdot X=a$. Put
$$
 L=\sqrt{d^2-a^2},\qquad R=\sqrt{D^2-a^2}.
$$
On this plane the other inequality is $f\cdot X\le L$ by the foot hypothesis. The face therefore contains the full disk of radius $L$ about $ae$ and the half disk of radius $R$ on the side $f\cdot X\le0$.

Take either $(w,p)=(u,q)$ or $(v,0)$ and set $\gamma_w=\angle(w,e)$. On the small disk, minimizing $w\cdot X$ gives
$$
 L\sin\gamma_w\le a\cos\gamma_w+p .
$$
Equivalently $\sin(\gamma_w-\arcsin(a/d))\le p/d$. We claim
$$
 \gamma_w\le \arcsin(a/d)+\arcsin(p/d)<\pi/2 . \tag{C}
$$
The right side is acute since $a+p<d$. To check the branch of sine, the only other possibility would require $\gamma_w\ge\pi+\arcsin(a/d)-\arcsin(p/d)$, already impossible if $p<a$. If $p\ge a$, then $a/d<1/2$ and the first wedge also contains the point $m e$ where $m=\min(D,3y)$. Indeed
$$
 3y=a+\sqrt8 L\ge\sqrt8\,d
$$
by concavity in $a/d$ on $[0,1/2]$ and checking both ends. Now $p/D<\sqrt{1-(p/d)^2}$ by $c^2(1+z^2)<1$, and $p/(3y)<1/3<\sqrt{1-(p/d)^2}$ by $c<\sqrt8/3$. Therefore $\cos\gamma_w\ge-p/m>-\sqrt{1-(p/d)^2}$, excluding the other branch.

If $w\cdot f\ge0$, the minimum over the full radius-$R$ disk is attained in its retained half. The same calculation with $D$ instead of $d$ gives the stronger
$$
 \gamma_w\le \arcsin(a/D)+\arcsin(p/D). \tag{D}
$$
There is no branch issue since (C) already holds.

#### Using the larger half disk at least once

If at least one of $u,v$ has nonnegative $f$ coordinate, use (D) for that one and (C) for the other. Otherwise project both onto the $e,f$ plane. By (C) the angles of these projections from $e$ towards $-f$ are in $(0,\pi/2)$. Rotate the projection with the smaller angle back to $e$, leaving its length and its $g$ coordinate unchanged. This operation can only increase the angle between the two unit vectors. Their scalar product in the projection plane decreases and their $g$ components did not change.

For the rotated vector the $e$ coordinate has increased. Thus its inequality still holds at $ae+Rg$ and $ae-Rg$, the two ends of the diameter of the large half disk. These two points include a minimum over the full large disk for this rotated vector since its $f$ coordinate is zero. We can apply (D) to it and (C) to the unchanged vector.

In either case the triangle inequality gives
$$
 \angle(u,v)\le \arcsin(a/d)+\arcsin(q/d)+\arcsin(a/D)
$$
since $\arcsin(q/D)\le\arcsin(q/d)$. Combine with (B). By convexity of arcsine on $[0,1]$ and its value zero at zero, $\arcsin x+\arcsin y\le\arcsin(x+y)$ for nonnegative $x,y$ with $x+y\le1$. Hence
$$
 \theta\le \arcsin((a+q)/d)+\arcsin((a+q)/D)
 < \arcsin c+\arcsin(zc)=\theta ,
$$
a contradiction. For the last identity put $B=\arcsin c$ and use $\tan B=\sin\theta/(\cos\theta+z)$, so $0<B<\theta$ and $\sin(\theta-B)=zc$. This proves (A).

### 1.4. Sharp bound for three pieces

We claim that the centered wedge and up to two neighbors always leave fraction at least $1/2-2\alpha$. To see equality is possible, take two wedges on the same axis through the center. Put both in the same closed halfspace through the axis with their sectors adjacent and interiors disjoint. This is possible because $2\theta<\pi$. Give the other half of the ball to one cap. The fractions sum to $2\alpha+1/2$. This arrangement can also occur in a sufficiently small ball for three actual tetrahedra. Use two shared edge midpoints and put the center of a face of the third tetrahedron at the same point, with its interior on the cap side.

#### Reducing to two distances

Write $V(x,y)$ for the fraction of the unit ball cut out by two planes with outward normal dot product $-1/3$ and thresholds $x,y$. It is increasing in both thresholds. A cap of threshold $-q$ has volume fraction
$$
 C(q)=V(-q,1)=\tfrac12-\tfrac34q+\tfrac14q^3
$$
for $0\le q\le1$. Every neighbor misses the center in its interior and hence occupies at most half the ball. Thus we are done whenever either neighbor has fraction at most $\alpha$, including if absent.

Any wedge whose ordered thresholds $-a,y$ satisfy $y\le a$ has fraction at most $\alpha$. Indeed increase $y$ to $a$. For lines parallel to the difference of the two outward normals, the interval cut out by the planes is a translation of the interval for thresholds $0,0$ by the same amount on each line. The original interval is centered on the perpendicular bisector plane where the two normal coordinates coincide. The ball chord is centered there too. The translation cannot increase any intersection length. Empty sections remain empty.

For each neighbor take its line distance clipped at one, assigning one to a cap. Order these distances as $d\le D$. If $d=1$, the two-cap argument of Sections 1.1 and 1.2 gives a sum of first-plane offsets at least $1/\sqrt3$. When either offset is that large this is immediate. Otherwise both wedges can be replaced by their first caps for the comparison. Since $C$ is decreasing and convex, their combined volume is at most $C(0)+C(1/\sqrt3)<1/2+\alpha$. A centered neighbor already has fraction $\alpha$, so suppose $0<d<1$.

Call the nearer wedge's thresholds $-a,y$ with $y>a$. This implies the foot condition of the two-radius inequality. Call the farther piece's first threshold $-q$. The two-radius comparison (A) and the wedge distance formula give
$$
 a+q\ge M(d,D)=\frac{\sqrt8\,dD}{\sqrt{9D^2+6dD+9d^2}},
 \qquad
 y=\frac{a+\sqrt{8(d^2-a^2)}}3 .
$$
Both $a$ and $y$ are at most $d$. The farther piece has volume at most $V(-q,D)$. For $D<1$ both plane distances are bounded by the line distance. At $D=1$ the first cap alone suffices.

#### Small $d$

Suppose $d\le1/10$. If $D\le4d$, the combined volume of the neighbors is at most $V(0,.1)+V(0,.4)<1/2+\alpha$ by the checker. Otherwise $M(d,D)>.85d$. We have
$$
 y-a+\tfrac32 a
 =(\sqrt8/3)\sqrt{d^2-a^2}+\tfrac56a
 \le \sqrt{8/9+25/36}\ d
 <\tfrac32(.85d)\le\tfrac32(a+q)
$$
by Cauchy–Schwarz. Thus $y-a\le1.5q$.

Compare $V(-a,y)$ with $V(-a,a)\le\alpha$. At second normal coordinate $s\in[a,y]$ the disk has radius $\sqrt{1-s^2}$, and the first inequality cuts at signed distance $(s-3a)/\sqrt8$ from its center. Its area is at most half of a full unit disk plus a strip of width $.1/\sqrt8$ and length two. Dividing by $4\pi/3$ gives less than $.4$ per unit thickness. Therefore
$$
 V(-a,y)-\alpha\le .4\min(.1,1.5q)\le C(0)-C(q).
$$
For $q\le .1$ the last difference is at least $(.75-.1^2/4)q$. For larger $q$ use its value at $.1$. This gives the required combined bound.

#### Checking $.1\le d\le D\le1$

The function $M$ is increasing in both arguments, as is evident after writing $8/M^2=9/d^2+6/(dD)+9/D^2$. Subdivide boxes
$$
 d\in[l,h],\qquad D\in[m,k],\qquad a\in[p,r].
$$
Enforce $d\le D$ and $a\le d$. Throughout the box we have
$$
 V(-a,y)+V(-q,D)
 \le V\!\left(-p,\min\left(h,\frac{r+\sqrt{8(h^2-p^2)}}3\right)\right)
  +V\!\left(-\max(0,M(l,m)-r),k\right).
$$
The program rounds the first radical upward and $M(l,m)$ downward by integer square roots on the $10^{-8}$ grid. It uses the volume formula and rounding allowances of Sections 3.4–3.5 at unit radius, adding 200 units in the $2\pi S$ scaling. If the comparison with $1/2+\alpha$ is inconclusive it bisects a longest side, retaining endpoints. The checker finishes in 2,773 box visits.

The two neighbors thus occupy at most $1/2+\alpha$. Including the centered wedge and using the arrangement above proves sharpness within these hypotheses.

## 2. Area of a displaced wedge

Write the two halfspaces as $n_i\cdot x\le d a_i$, where $n_i$ are outward unit normals, $n_1\cdot n_2=\gamma=-1/3$, and $d$ is the distance of the edge line from zero. For $d>0$ the nearest point of the line is $d e$ for a unit vector $e$ in the normal plane, so $a_i=n_i\cdot e$. Put

$$
b_i=\frac{a_j-\gamma a_i}{\sqrt{1-\gamma^2}},\qquad j\ne i.
$$

Then $a_i^2+b_i^2=1$. For $0\le z=d/s<1$ let $F(z)$ be the covered fraction on a sphere of radius $s$. Equivalently, for a uniform unit vector $U$, require $n_i\cdot U\le a_i z$ for both $i$. Differentiating the two thresholds gives

$$
 F'(z)=\sum_{i=1}^2\frac{a_i}{2}
 \left(\frac12+\frac1\pi\arcsin\frac{b_i z}{\sqrt{1-a_i^2z^2}}\right).
$$

Indeed $n_i\cdot U$ is uniform on $[-1,1]$. Conditional on its threshold value, the other normal coordinate is $\gamma a_i z+\sqrt{1-\gamma^2}\sqrt{1-a_i^2z^2}\cos\varphi$ with uniform angle $\varphi$. The boundaries meet transversely for $z<1$, giving the stated partial derivatives.

To keep the nonlinear terms together, put $\lambda_i(u)=a_i^2+b_i^2u^2$. Direct integration gives

$$
 \arcsin\frac{b_i z}{\sqrt{1-a_i^2z^2}}
 =\int_0^1 \frac{b_i z}{\sqrt{1-\lambda_i(u)z^2}}\,du .
$$

Integrating $F'$ from zero to $z$ now gives

$$
 F(z)=\alpha+\frac{a_1+a_2}{4}z+
 \sum_{i=1}^2\frac{a_i b_i}{2\pi}
 \int_0^1\frac{z^2}{1+\sqrt{1-\lambda_i(u)z^2}}\,du .
$$

The interchange is valid first for $z<1$, with continuous integrands. The final formula extends to $z=1$ by bounded convergence and continuity of spherical area. We have $\sum_i |a_i b_i|\le1$. A centered wedge simply has constant area fraction. A cap at plane distance $d\le s$ has fraction $(1-d/s)/2$.

## 3. Four and five pieces

The uncovered volume fractions in a unit ball with a centered wedge and at most $1,2,3,4,5$ pieces, respectively, are at least

$$
  (\delta_1,\delta_2,\delta_3,\delta_4,\delta_5)=
  (0.804,\ 0.304,\ 0.108170,\ 0.022400,\ 0.002370).
$$

Throughout this section pieces are caps and wedges as in Section 1.

### 3.1. Order the pieces by nearest distance

Use induction for $n=4,5$. Suppose the void is smaller than $\delta_n$. There must be exactly $n$ pieces by the previous bound. Order the other $n-1$ pieces by distance $s_j$ from the origin after setting aside the centered wedge. Break ties arbitrarily.

| $n$ | $t_1,\ldots,t_{n-1}$ | $h$ | $u_1,\ldots,u_{n-1}$ |
|---|---|---|---|
| 4 | 0.304, 0.420, 0.592 | 1 | 0.304, 0.420, 0.592 |
| 5 | 0.144, 0.199, 0.280, 0.487 | 0.585 | 0.247, 0.341, 0.479, 0.833 |

For $n=5$ we deliberately retain the weaker consequence $0.020600$ of the four-piece calculation in both the rank and volume estimates, so the existing five-piece table applies unchanged. All occurrences of $\delta_4$ in the five-piece proof in this section can use that smaller value. In Section 4 use $\delta_4=.022$ for the rank comparisons and the stronger $\delta_4=.0224$ in the fourth-slot volume allowance of Section 4.5.

Piece $j$ in the ordering must meet the open ball of radius $t_j$. Otherwise that ball contains at most $j$ positive-volume pieces, forcing void at least $\delta_j t_j^3\ge\delta_n$ in units of the full ball volume. All pieces thus meet the open ball of radius $h$. The $u_j$ are rounded up from $t_j/h$.

For a single piece let $F_r$ be its covered fraction of the sphere of radius $r$, and $V_r$ its volume inside radius $r$ **divided by the volume of the unit ball**. For any finite lists of nonnegative weights $p_i,q_k$ at radii $r_i,l_k$ in $(0,1]$, use

$$
 J=V_1-\sum_i p_i F_{r_i}-\sum_k q_k V_{l_k},
 \qquad K=1-\sum_i p_i-\sum_k q_k l_k^3.
$$

The centered wedge contributes $\alpha K$. Let $s$ be the distance of the piece in the final slot. For any $l>0$ the open ball of radius $\min(s,l)$ has at most $n-1$ pieces. Thus the uncovered volume out to $l$ is at least $\delta_{n-1}\min(s,l)^3$, including the trivial case $s=0$. This argument only needs the piece in that slot to be absent in the smaller open ball.

Subtract this contribution in just the final slot by setting

$$
 J'_{n-1}=J_{n-1}-\delta_{n-1}\sum_k q_k\min(s,l_k)^3,\qquad
 J'_j=J_j\quad(j<n-1).
$$

The full void fraction is at least $(1-\alpha)K-\sum_{j=1}^{n-1}J'_j$. To see this, expand the right side. It equals the full void minus the weighted uncovered surface fractions and minus the weighted differences between the actual voids at $l_k$ and the respective lower bounds. Each quantity subtracted is nonnegative. Overlap of concentric balls causes no problem because each inner estimate bounds its own subtracted term. There is no sign restriction on $K$.

### 3.2. A cap or a distant edge line

If a neighbor is a cap or has its edge line farther than $h$, restrict to radius $h$. Enlarge every such distant wedge to a cap as in GEK Lemma 4.2. If one defining plane misses the open ball or is redundant, the wedge is already a cap there. Otherwise the two plane disks are disjoint since the edge misses. Both disks must have relative interior on the boundary of the surviving wedge, so the two regions excluded by its planes inside the ball are disjoint. Retain the exclusion containing the origin in its closure, and fill the opposite excluded region. Any other piece lies on just one side, since its connected interior is disjoint from the wedge. Delete pieces swallowed by the enlargement. The centered wedge stays because its closure contains zero.

Proceed one wedge at a time. A deletion would leave at most $n-1$ pieces, so the void of the original unit ball would be at least $\delta_{n-1}h^3>\delta_n$, a contradiction. The enlarged configuration has no more void and the individual distances can only decrease. Sort again by these distances. Each rank distance can only decrease as well. In units of $h$ the distances are at most $u_j$.

For five pieces, if this reduction was needed, there is a designated cap. Each other neighbor can be a cap or a wedge with line distance at most one. Apply Section 3.1 to the enlarged configuration with the new distance of the final slot. The table `CAPS` covers all four choices of designated cap and verifies
$$
 h^3\left((1-\alpha)K-\sum_j J'_j\right)>\delta_5.
$$
For four pieces we use $h=1$ and include caps in the main test below. Thus all four-piece tests use the full unit radius.

### 3.3. Coupling neighbors by the order of their edge lines

Use the thresholds $x_i=-a_i\le0$, $y_i\ge x_i$ of Section 1.2 for each neighbor. For a cap take $y_i=1$. Let $D_i$ be its line distance if a wedge, and assign $D_i=1$ for a cap. These distances are now at most one.

For any ordered pair of neighbors with $D_i\le D_j$, we have
$$
 D_i\le 1.733(a_i+a_j),\qquad
 M_i+1.733x_j\le0,\qquad
 M_i=\max(0,y_i+1.733x_i). \tag{2}
$$
Indeed, write $s=D_i$. For $s=0$ or $\max(a_i,a_j)\ge s/\sqrt3$ the first inequality follows immediately. Otherwise the two neighbors can both be replaced by caps in the open ball of radius $s$ for the three-piece comparison with the centered wedge, by Section 1.2. Section 1.1 gives $\arcsin(a_i/s)+\arcsin(a_j/s)\ge\theta/2$. For two angles in $[0,\pi/2]$ with this property the sum of their sines is at least $\sin(\theta/2)=1/\sqrt3$. One can first decrease them until their sum is exactly $\theta/2$ and use concavity. This proves the first inequality since $1.733>\sqrt3$. Then use $y_i\le D_i$ and $x_j\le0$ for the second. For any such pair subtract $\tau M_i$ from summand $i$ and $1.733\tau x_j$ from summand $j$ with $\tau\ge0$. This can only increase the sum to be bounded above. There is no such correction in the designated-cap test.

**A constraint on directions at several radii.** Choose $0<r_1<\cdots<r_m\le1$ and one distinguished neighbor $j$. For each piece $i$ including the owner, let $E_i(r)$ be the set of unit directions $v$ with $rv$ in that piece, and $P_i(r,s)$ the area of $E_i(r)\cap E_i(s)$ divided by $4\pi$. For $i\ne j$ use $D_i^*=P_i(r_1,r_m)$. Use
$$
 D_j^*=\sum_{k=1}^m F_j(r_k)-\sum_{k=1}^{m-1}P_j(r_k,r_{k+1}).
$$
The latter is exactly the fraction of directions in the union of the sampled sets. Along each ray the indices covered by the distinguished piece form a consecutive block by convexity, and a nonempty block has one more index than adjacent pairs. A direction covered at both endpoints by another piece is covered at every sampled radius by that piece. Intersections on boundaries cost zero area, since each sphere meets each cutting plane in at most a circle. Hence $\sum_i D_i^*\le1$, and the owner's term is $\alpha$. As in Section 3.1 we may subtract a nonnegative multiple of $D_i^*$ from each $J'_i$ if we subtract the same coefficient from $K$. The change in the lower bound is that coefficient times $\sum_i D_i^*-1$.

Each $P_i(r,s)$ for $r\le s$ uses the ordinary unit sphere formula with thresholds $x_i/r$ and $\min(y_i/r,y_i/s)$. This follows by writing both inequalities at both radii and using $x_i\le0$. No variables for the relative orientations are needed.

**Four pieces.** Designate a neighbor $j$ of largest $D_j$, with ties arbitrary. Use it also for all direction tests in that leaf. Apply (2) from each of the other two neighbors to $j$. Optionally order those two by line distance and apply (2) also from the nearer to the farther.

For four pieces, `FOUR` contains one binary subdivision tree for each choice of $j$. Each node describes ranges
$$
 [g,H]\text{ for }\max_i D_i,\qquad
 [u,v]\text{ for }s_3,\qquad
 [l,w]\text{ for }s_2.
$$
Here $s_i$ is the actual nearest distance in increasing order. Start with $[0,1],[0,t_3],[0,t_2]$. An internal node with axis 3 and split value zero branches on the two possible orders of the remaining lines, with the smaller index nearer in the left child. Every other internal node splits one of the three intervals, numbered from zero, at the given interior point and includes both closed halves. A leaf tests the full remaining domain for each neighbor. In particular use
$$
 s_i\le\min(t_i,H,v),\quad s_i\le w\ \text{if }i\le2,\quad
 s_2\ge l,\qquad s_3\ge u .
$$
Also require $D_i\le H$ and, for the designated farthest neighbor, $D_j\ge g$. If $j=3$ and the first two lines have been ordered, the nearer of those two has distance at most $3.466w$ by (2), since $a_i\le s_i$. Round this further upper bound up to thousandths. A cap is allowed in each slot whose resulting upper bound on $D_i$ is one. Empty interiors with $l\ge v$, $u\ge H$ or $l\ge H$ may be skipped. At equality the closed leaves still cover by taking limits from strict orders of the three scalar distances in their initial ranges subject to $s_2\le s_3\le\max_i D_i$. The initial ranges have positive lengths and these strict orders are dense in the ordered domain. This argument needs no perturbation of an actual packing.

For five pieces without a designated cap all four line distances are at most $.585$. Take the first two neighbors in entry order and place the one with the nearer **line** in slot one. Keep the last two neighbors in entry order in slots three and four. Now $s_i$ denotes the entry distance in slot $i$. In particular $s_1,s_2\le t_2$ and $s_1,s_2\le s_3\le s_4$. Use (2) for the first pair, with a single nonnegative multiplier.

The tree `FIVE` partitions $s_4\in[l,h']$, $s_3\in[u,v]$ and $D_2\in[g,H]$, starting at $[0,t_4]$, $[0,t_3]$ and $[0,.585]$. Each internal node gives a coordinate numbered from zero in this order, a split point and both children. Both halves include the split point. Boxes with $u\ge h'$ can be skipped by the same closure argument as above. Impose
$$
 s_1,s_2\le r=\min(t_2,v,h'),\quad D_1\le\min(H,3.466r),\quad
 u\le s_3\le\min(v,h'),\qquad l\le s_4\le h'.
$$
Again the bound on $D_1$ uses (2), rounded up to thousandths. Only slot four receives the core credit.

**Two improvements specific to the four-piece test.** Apply the following refinements only in the calculation with a centered wedge and at most three neighbors. In particular the final slot here really is the last neighbor. The argument for a selected subset with possible extra neighbors in Section 4.3 retains its original credit.

**Volume after deleting the last neighbor.** Let $z$ be a lower bound on the last entry distance and $r$ the radius of a volume term. Removing the last neighbor leaves void at least $0.108170\,t^3$ inside any concentric radius $0\le t\le r$, in units of the whole ball. On reinsertion a supporting plane perpendicular to the nearest-point direction confines this convex neighbor to a cap at distance at least $z$. For zero distance use the cutting plane through the center. The volume it can reclaim in that smaller ball is at most $(t-z)_+^2(2t+z)/4$. Thus we can use the larger of

$$
 0.108170\min(r,z)^3,\qquad
 0.108170\,t^3-(t-z)_+^2(2t+z)/4 .
$$

The code takes $t$ equal to the smaller of $r$ and $1.276z$ rounded down on the grid. Any such choice is valid. The two estimates measure some of the same empty space, so we take their maximum.

**Two edge lines.** For each ordered pair $d_1\le d_2$ use (L) from Section 4.5. For a wedge first, (A) permits $D=d_2$ up to one and allows the second neighbor to be a cap. When $d_1=0$ the first positive part is zero. If a cap is first, both line distances equal one. The exact sine comparison in Section 3.3 gives $a_1+a_2\ge1/\sqrt3$ before the decimal rounding in that section. This is enough since $G_R(1)=1/\sqrt3$ for $R\le1$ and $P_R(1)=0$.

**Verifying the affine bound.**

Use the scaled coordinates $x=-a\le0$ and $y\ge x$ of the first wedge. Put

$$
 z=(x+3y)_+,\quad d'=\sqrt{x^2+z^2/8},\quad
 G_R(d)=d\sqrt{\frac8{9+6u+9u^2}},\quad u=\min(1,d/R).
$$

The first term of (L) is exactly $(x+G_R(d'))_+$. If the face foot is unavailable, $d'=|x|$ and $G_R(d')\le |x|$. Otherwise $d'$ is the line distance. On a rectangle let $l$ be a rounded lower bound on $d'$ and $h$ an upper bound on the actual line distance. Using the actual distance for the upper bound is safe because $d'$ never exceeds it.

The function is increasing and concave up to $R$. For $u=d/R<1$ the sign of the second derivative is that of $-54-252u-54u^2$. Beyond $R$ it equals $d/\sqrt3$. Starting at $l<R$, use the secant to $\min(h,R)$, rounding the two function values down. Starting at $l\ge R$, use the secant to $h$. A zero length allows constant value. Decrease the slope by rounding down with a nonnegative integer scale $f$ and cap it at $f\sqrt{8/9}$. If $h>R$ also cap the slope at $f/\sqrt3$, so the affine function remains below the linear continuation. Denote that scaled slope by $m$.

For the rectangle midpoint $(X,Y)$ rounded down, set $Z=(X+3Y)_+$ and $D=\lfloor\sqrt{8(8X^2+Z^2)}\rfloor+1$. Then

$$
 d'\ \ge\ ((8X+Z)x+3Zy)/D .
$$

Indeed replace $x+3y$ on the right by its positive part and apply Cauchy–Schwarz. For a nonpositive numerator the conclusion is immediate. Multiplying this lower support by $m$ and adding $fx$ gives the affine part of the estimate. Its $x$ coefficient is rounded up because $x\le0$. This coefficient is nonnegative since $|8X+Z|/D\le\sqrt{9/8}$. Its $y$ coefficient is rounded down, allowing for a possible loss by adding $\min(0,y_{\rm low})$ to the constant. Together with $f\lfloor G_R(l)\rfloor-ml$ this gives the offset. Either this plane or zero is a valid lower bound throughout the rectangle. The midpoint selects one, and its slopes are included in the derivative bounds.

For the second wedge the subtracted penalty $P_R(d)=G_R(d)-d/\sqrt3$ vanishes for $d\ge R$. Otherwise use monotonicity of $G_R$ up to the clipped upper endpoint and round up, then subtract a rounded lower bound on $d/\sqrt3$. Thus the comparison subtracted from the sum is bounded from below on both sides.

For a first cap the table uses either zero or $x+\lfloor G_R(1)\rfloor$ in scaled units. The second-slot penalty estimate applies also to a cap with distance one. In the verifier the affine correction is subtracted from the objective with the directed rounding for signed coefficients from Section 3.5. Its two nonnegative slopes are included in the derivative calculation. All reference distances, line orders and the signs of their weights are checked.

The four-piece trees yield 312 tests, including 113 with direction tests. The five-piece tree gives 44 tests and the designated caps give four. Range coordinates are in thousandths. Each leaf starts with a list of measures $(a,b)$ with radius $|a|/10000$ and coefficient $b/10^7$, for a surface when $a>0$ and a volume when $a<0$. For four pieces a list of pairs (grid, weight) for the direction tests follows, with the same units. The next entry gives the multipliers of (2) scaled by $10^7$. For four pieces these are the two multipliers toward $j$ in increasing source index order, then the optional third multiplier (zero if no order is selected). For five pieces there is a single multiplier. The separate designated-cap table omits this entry. The next list contains upper bounds for the modified summands in the same units. In a four-piece leaf one more list holds triples of ordered pair index (zero-based, in the order of the multipliers above), reference distance in ten-thousandths, and positive weight in ten-millionths. The verifier traverses every branch and checks that these bounds give a strict improvement over $\delta_n$. It examines 330,153 surviving rectangles for four pieces and 315,855 for five.

### 3.4. Formulas valid for the whole search region

Use thresholds $n_1\cdot X\le x$, $n_2\cdot X\le y$ with $x\le y$ and $n_1\cdot n_2=-1/3$. Since the origin is outside the interior we have $x\le0$. For a piece entering within distance $T$ we have $x\ge -T$. The nearest point is the perpendicular foot on the first face when $y\ge -x/3$. Otherwise the closest point lies on the line of intersection, since the second normal foot violates the first constraint for $x\le y$ in this case. Thus the squared distance is

$$
 s_j^2=x^2+\max(0,-x-3y)^2/8 .
$$

In the designated-cap test use $T=u_j$ and line bound one. For a cap put $y=1$. For an actual wedge the squared line distance is $D_j^2=x^2+(x+3y)^2/8$ by the inverse Gram matrix. Thus $y\le D_j$. In the tree tests take $T$ equal to the slot's upper bound from Section 3.3 and impose the indicated lower bounds as well. Rotating the whole piece about the origin leaves its contribution invariant, so these two thresholds suffice.

With $|x|,|y|<r$ put $H=r^2-x^2$, $L=r^2-y^2$. Let $\operatorname{ac}$ be arccosine with argument clipped to $[-1,1]$. Define

$$
 b=\operatorname{ac}\frac{-x-3y}{\sqrt{8H}},\quad
 c=\operatorname{ac}\frac{-y-3x}{\sqrt{8L}},\quad
 g=\operatorname{ac}\frac{-r^2-3xy}{3\sqrt{HL}},\qquad
 B(v)=v-\sin v\cos v .
$$

Then

$$
 \begin{aligned}
 2\pi F_r &= \pi-g+(xb+yc)/r,\\
 2\pi V_r &= r^3(2\pi F_r)+(xH B(b)+yL B(c))/2,\\
 2\pi\,\partial_x F_r &= b/r,\qquad
 2\pi\,\partial_x V_r=3H B(b)/2.
 \end{aligned}
$$

Swap $x,y$ for the other partials. To see the area formula when the two circles cross, apply Gauss–Bonnet on the sphere. The two latitude arcs have half-angles $b,c$ by direct projection. Their signed geodesic curvature integrals are $-2xb/r,-2yc/r$ for the retained sides. The two exterior turns are each $g$ by the dot product of the outward normals projected onto the tangent plane. Subtract these curvature and turn terms from $2\pi$ to get the solid angle. With no crossings the formula reduces by clipping to the empty set, one cap, or the sphere minus two disjoint excluded caps. In the first case $b=c=0,g=\pi$, in the second $b,c$ are $0,\pi$ in some order and $g=0$, and in the third $b=c=g=\pi$. Tangencies follow by continuity.

The volume formula is the divergence theorem for the field $X$ with divergence 3. The two planar areas are circular segments $H B(b)$ and $L B(c)$ with signed distances $x,y$. The derivatives follow from the area within a latitude strip and the area of a planar slice. If either threshold is at most $-r$ the intersection has zero volume and surface fraction. A threshold at least $r$ drops out, leaving the cap formulas or the full ball. Derivatives need hold only almost everywhere on segments parallel to the axes. Both measures are Lipschitz in each threshold by the full strip and disk bounds. The formulas for the $x$ derivatives when $|x|<r$ apply also when $|y|\ge r$ by the same clipping of $b$.

### 3.5. Certification of the table

The verifier visits closed rectangles in $(x,y)$ for each rank. Use $x\in[-T,0]$, $y\in[-T,H]$ for a wedge (take $H=1$ in Section 3.2), or the single value $y=1$ for a cap. Trim using $x\le y$. For a rectangle $[x_0,x_1]\times[y_0,y_1]$, the nearest-distance formula is decreasing in both variables on $x\le0$, so its extrema are bounded by evaluation at $(x_1,y_1)$ and $(x_0,y_0)$. Reject rectangles outside the required distance range. For a wedge bound the two squares in $D_j^2$ separately, using the interval $[x_0+3y_0,x_1+3y_1]$ for the second linear form. Reject only if the resulting interval misses the allowed range.

For a term $P_i(r,s)$ write $r=R/10000$ and $s=S'/10000$. For integer thresholds $X,Y$ computed in units of $1/C$, call the sphere formula with integer arguments
$$
 (XS',\min(YR,YS'),CRS'/10000).
$$
Dividing by the third argument gives exactly the normalized thresholds. The same transformation applies to rectangle endpoints by monotonicity. For the first partial multiply the computed bounds by $S'$. For the second use factor $S'$ on the negative side and $R$ on the positive side. Across zero the partials are nonnegative, so multiply the lower bound by $R$ and the upper bound by $S'$. This gives valid bounds almost everywhere. The signed weight of a subtracted consecutive intersection reverses the derivative endpoints. In a clamped term such as $M_i$ use the affine branch, zero or $y_i+1.733x_i$, active at the central point. That affine function is a lower bound on the maximum throughout the rectangle, so its subtraction gives an upper bound even if the active branch changes.

At each surviving rectangle evaluate $2\pi J$ at a central grid point and include the linear correction of Section 3.3 when present. For clarity, with integer grid coordinates $X,Y$, the additional term to subtract in scaled units is $2\pi S (a_x X+a_y Y)/(1000 W C)$, where $W=10^7$ and the program uses `ax` and `ay` for $a_x,a_y$. It rounds down the subtrahend by replacing $\pi S z$ by $\mathrm{PI}\,z-|z|$ for the signed numerator $z=a_x X+a_y Y$. The constant gradient terms are enclosed in the same manner using $\mathrm{PI}\pm1$ and outward integer divisions. Bound both partial derivatives throughout the rectangle and add the maximum possible increase along the two coordinate segments from that point. For each volume weight in the final slot subtract a lower bound for its core term multiplied by $2\pi$, using the larger of the band minimum and the nearest distance at $(x_1,y_1)$ rounded down to the coordinate grid, capped at its radius $l_k$. If the upper bound does not yet pass, split the longer coordinate and repeat on both closed halves. Open gaps between grid points are covered by the derivative bounds. An unresolved rectangle below the minimum subdivision size causes rejection.

For the $x$ partial intersect the $x$ interval with $[-r,r]$. The function $B$ is increasing because $B'(v)=2\sin^2 v$. Evaluate the lower and upper angle bounds by maximizing and minimizing the cosine argument for $b$. For a positive numerator its maximum uses the smallest denominator, and for a negative numerator its maximum uses the largest. The minimum follows the reverse rule. Using the full range of $H$ with these bounds encloses both derivatives. Include zero if the interval touches the exterior. When the denominator bound is zero, use the appropriate clipped endpoint according to sign, including zero angle for a zero numerator in the lower bound. The $y$ partial is handled symmetrically.

**Integer rounding.** Coordinates use units of $1/C$, $C=10^8$, so every input endpoint and probe radius is exact. Angles, $2\pi$ times the measures, and their scaled derivative bounds use units of $1/S$, $S=10^{12}$. The integer PI differs from $\pi S$ by less than 1 as checked via the alternating series in the program.

- For an unclipped cosine $n/\sqrt m$ put $k=m-n^2>0$. The arctangent argument is the smaller of $\sqrt k/|n|$ and its reciprocal. Treat the zero numerator directly. Set $R=\lfloor S\sqrt k\rfloor$. For $k\le n^2$, use $\lfloor R/|n|\rfloor$, which rounds the scaled argument down within one unit. For $k>n^2$, use $\lfloor |n|S^2/R\rfloor$. Before the division is rounded, its excess over $|n|S/\sqrt k$ is $(|n|S/\sqrt k)(S\sqrt k-R)/R<1$, since $R\ge S$. Rounding down therefore leaves absolute error below one unit. In this branch $R\ge |n|S$, so the table argument never exceeds $S$. The clipped cosines are handled directly.
- Tabulate $\arctan(j/1024)$ with 24 terms, first subtracting $\pi/4$ by the addition formula if $j/1024>1/2$. The omitted term is below one unit. Including rounding and the possible $\pi/4$ correction gives error below 3 units. For the approximated argument, subtract the angle at the nearest lower grid point. The residual tangent $v$ lies in $[0,1/1024]$ by the subtraction formula. Round $Sv$ down within one unit. The cubic $v-v^3/3$ has derivative in $[0,1]$ here and its truncation error in scaled units is at most $S/(5\cdot1024^5)<1$. A single integer division rounds the cubic term within one unit. The arctangent is 1-Lipschitz, and the quadrant changes use only the rounded $\pi$ or its half. Thus the same 20-unit allowance covers the total angular error.
- For an unclipped argument, $\sin b\cos b=n\sqrt{m-n^2}/m$. The rounded radical and signed integer division together cost at most two units since $|n|/m\le1$. Thus 25 units cover the angle or segment factor. Derivative endpoints are padded by 100 units before scaling by the remaining nonnegative factors. All subsequent divisions for bounds round outwards, including when a signed term is subtracted.
- Each surface value costs less than 80 units from the formula since $|x|/r,|y|/r\le1$. Each solid value costs less than 110 since $r\le1$ and the coefficients of the two segment factors have absolute value at most $1/2$ each. The leading volume term and at most 100 additional terms with sum of absolute weights at most 96 after expanding the direction tests, plus integer divisions, are covered by the added 40,000 units. There is one exception to this uniform padding. For the Section 4.5 tests there are no direction terms. With nonnegative weights $p_i$ in actual units the checker adds $200+\lceil 200\sum p_i\rceil$ instead. This exceeds the accumulated formula error $110(1+\sum p_i)$. The divisions in the sum round each deducted quantity down separately, so no further rounding can lower this upper bound. When subtracting core credit the program uses PI minus one and rounds the credit down. For a signed integer table entry $b$ it uses $\mathrm{PI}\, b-|b|$ as a lower bound for $\pi S b$ before dividing by $10^7$.

## 4. A larger sphere bounding void in a smaller ball

Here there is no restriction on the number of neighboring tetrahedra. Take a measuring ball of radius $R=500r/587$ with $4R<\sqrt{2/3}$ for unit edges, and suppose its owner supplies a centered wedge. For each tetrahedron vertex $v$ let $e$ be the unit vector along the altitude **into** its tetrahedron. Assume the measuring center is farther than $r$ from every point $v+0.359R e$. These are the hypotheses used in Section 5.

Set the center to zero and work in units of $R$. Let $U(l)$ be uncovered volume up to radius $l$, divided by the volume of the **unit** ball. The claim is
$$
 U(t)\ \ge\ \varepsilon_+,\qquad
 t=0.870,\quad \varepsilon_+=0.001730 . \tag{3}
$$
For clarity $\varepsilon=.001559$ remains the original, weaker normalization throughout Section 5. The larger constant $\varepsilon_+$ will be used through a multiplier in Section 5.28. In the rest of Section 4, prove the result three times, with successive thresholds $e=.001590,.001710,.001730$.

### 4.1. Geometry of an additional face

Use $d=0.359$ and $k=587/500$. Consider any tetrahedron meeting the open ball. Its four inward signed distances at the center sum to the altitude divided by $R$, by barycentric coordinates. The largest exceeds 1. Drop that condition throughout the measuring ball. Order the others as $-a\le b\le c$, with $0\le a<1$ since no body contains the origin in its interior. When $c\ge1$ we already have a cap or wedge. Suppose $c<1$.

Write $m_1,m_2,m_3$ for the inward unit normals in this order, and $v$ for the intersection vertex in the rescaled coordinates. Thus $m_i\cdot(-v)$ are $-a,b,c$. The sum of the three normals is $e$ and the off-diagonal dot products are $-1/3$. The inverse Gram matrix is $3/4$ times the identity plus $3/4$ times the all-ones matrix. Our assumption gives

$$
 G(a,b,c)=|v+d e|^2
 =\tfrac32(a^2+b^2+c^2-a(b+c)+bc)-2d(-a+b+c)+d^2 > k^2 .
$$

This is a convex quadratic. Denote the distance to the three-halfspace intersection by $s$. It is less than 1, so a nearest point lies where the fourth condition is inactive.

**Nearest points.** If $b\ge a/3$, the perpendicular foot on the first plane satisfies both other constraints and $s=a$. Otherwise the closest point for the first two constraints lies on their common line. Put $w=a-b$, and let $p$ be distance to that line. The axial coordinate $Z$ of zero measured from $v$ along the line in the direction entering the third halfspace is

$$
 p^2=\tfrac34w^2+\tfrac38(a+b)^2,\qquad
 Z=\sqrt{3/2}(c-w/2).
$$

Indeed the projection of $m_3$ onto the span of $m_1,m_2$ is $-(m_1+m_2)/2$, leaving an axial component of length $\sqrt{2/3}$. The expression for $p$ is the two-normal inverse Gram formula. Since $0\le a+b\le2w$ here,

$$
 2p/3\le w\le2p/\sqrt3.
$$

If $Z\ge0$, the edge foot satisfies the third inequality and $s=p$. If $Z<0$, the closest point is the vertex. To see this, the vector from the edge foot to zero belongs to the cone of the first two outward normals. The direction along the edge into the third halfspace is a positive combination of all three inward normals by the projection formula. Adding $Z$ times this direction thus puts $-v$ in the outward normal cone at $v$. In all edge calculations we have

$$
 G=p^2+Z^2-2d(\sqrt{2/3}Z-w/2)+d^2. \tag{4}
$$

Suppose $s\le t$. Call a piece in the vertex case $Z<0$ a **tip**. It satisfies $s=|v|>k-d=.815$ by the triangle inequality. In the edge case with $Z\ge0$, maximize (4) over $0\le Z\le\sqrt{3/2}(1-w/2)$ by convexity. At zero this gives $p^2+dw+d^2$. At the other endpoint the expression
$$
 p^2+\tfrac32(1-w/2)^2-2d(1-w)+d^2
$$
is convex in $p,w$. The checker verifies both endpoint expressions are below $k^2$ on the vertices of the triangle $0\le p\le t$, $2p/3\le w\le1.155p$. This triangle contains the required range. Thus every three-plane piece with $s\le t$ other than a tip has $s=a$ and $b\ge a/3$.

**Convex exclusions.** In the nearest-face case, for $a$ in an interval we can exclude $b\le B_0(a)$ and $c\le C_0(a)$ holding simultaneously. The tests use affine upper bounds at least $a/3$. Check that $G<k^2$ at both endpoints of the interval with $b\in\{a/3,B_0(a)\}$ and $c\in\{a/3,C_0(a)\}$. Convexity first in the rectangle for $b,c$ and then along each affine choice proves the exclusion. The check for $a\in[0,.870]$ with both upper bounds $.55$ thus gives $c>.55$ since $b\le c$. Out to radius $.55$ every body other than the owner is a wedge, a cap or absent. For $a\in[.443,.870]$, taking $B_0=.30$ and $C_0=1$ also gives $b>.30$. Further tests below refine these facts.

As in Section 3.2 we may initially enlarge distant two-plane wedges in the **unit** ball to caps and delete swallowed pieces. This preserves the centered wedge and the geometric restrictions on all remaining three-plane pieces. The enlargement can only decrease $U(t)$. We perform it before making any selections below. At smaller radii we keep any two-plane pieces with both planes cutting even if their edge misses.

### 4.2. Testing a ranked list

Assume $U(t)<e$. Use $z_0=1.007$. We claim that at least $j$ neighbors enter before $r_j$ for $1\le j\le4$, where
$$
 (r_1,r_2,r_3,r_4)=(.125z_0,.173z_0,.244z_0,.426).
$$
**Extra void outside a smaller ball.** Suppose $U(r)\ge B$, where $0<r<k-d=.815$. In the first pass require $B>.001590$. In each subsequent pass take
$$
 a=\frac{k-d-r}{k-d+t},\qquad p=r+ta.
$$
Place centers at the two positions at signed distances $\pm p$ along the owner's axis. The balls of radius $a$ there stay in the original unit ball since $p+a\le1$. Each sees the same centered wedge. In the original packing the new shifted vertex test holds there since the displacement of a shifted vertex is $d(1-a)$ and
$$
 k-p-d(1-a)=ka .
$$
The strict inequality in the original test supplies strictness, and the physical radius decreases. The preceding pass thus gives at least $e_{\rm old} a^3$ in each ball of radius $ta$. These two smaller balls are disjoint in their interiors from each other and the central ball of radius $r$, and $p+ta\le t$. Thus it suffices to verify $B+2(.001590)a^3>.001710$ and $B+2(.001710)a^3>.001730$. The routine **plus_sides** checks all three passes. No side credit is used for estimates that already exceed the final threshold.

All these side measurements apply to the original packing. Enlarging a piece to a cap and deleting only swallowed pieces increases coverage pointwise in the ball where that replacement is made. A central lower bound obtained after such a change is therefore valid for the original central ball. Equivalently, in a contradiction the upper bound on void inside each smaller concentric ball still holds after the change. We never apply the shifted vertex assumption to an artificial cap.

For the claimed ranks take $B=\delta_j r_j^3$ if an arrival is missing. These radii are below $.55$, where the pieces are caps or wedges. We separately treat the case of only four neighbors besides tips.

For the remaining cases we use the following test. Normalize distances by the radius of the test ball and volumes by its volume. The leading volume is measured to $T\le1$, using the notation $F_l,V_l$ of Section 3.1. For each neighbor define
$$
 J=V_T-\sum_i p_iF_{r_i}-\sum_j q_jV_{l_j},
 \qquad K=T^3-\sum_i p_i-\sum_j q_j l_j^3 .
$$
All weights are nonnegative. The lists in the program have the same scaling as in Section 3.3. In the last selected slot only, use
$$
 J'=J-\delta\sum_j q_j\min(l_j,s)^3
$$
where $s$ is that slot's actual entry distance. Elsewhere set $J'=J$. In each use the open ball up to $\min(l_j,s)$ has the smaller piece count specified below, so its void is at least $\delta\min(l_j,s)^3$ in these units. If all unselected neighbors have $J\le0$, then void to $T$ is at least
$$
 (1-\alpha)K-\sum_{\text{selected}}J'. \tag{5}
$$
This follows by expanding the expression as in Section 3.1, since surface deficits are nonnegative and the stated core credits are valid. The verifier checks each upper bound for $J'$ by Section 3.5 with the leading volume and its derivatives evaluated at $T$ instead of one. Section 4.3 restricts the ranges of positions directly using the designated cap. Only Section 4.5 uses a coupling penalty in this part of the proof.

### 4.3. How close the first four edge lines must be

We show that each neighbor entering by radius $.443$ must be an ordinary two-plane wedge in the unit ball, with line distance **less than $.54$**.

Suppose there is an exception. Choose a radius $r_0$ according to the first plane distance $a$. Use $z=1.0155$ in rows through 25 inclusive and $z=1.007$ in all later rows. The two blocks overlap at that change of scale, so use either valid row there. The first two columns below use units of $z/1000$ of the unit radius. This covers the full interval through $.443$ and keeps $r_0<.54$. At shared endpoints either row can be used. The last column rounds down the smallest certified central lower bound over the subintervals in that row.

| $1000a/z$ | $1000r_0/z$ | Subintervals | Lower bound in billionths of unit ball volume |
|---:|---:|---:|---:|
| 0–1 | 371 | 4 | 1670031 |
| 1–2 | 371 | 4 | 1670042 |
| 2–3 | 371 | 4 | 1670031 |
| 3–5 | 372 | 4 | 1681918 |
| 5–8 | 373 | 4 | 1700838 |
| 8–10 | 374 | 3 | 1671286 |
| 10–15 | 375 | 3 | 1671691 |
| 15–25 | 377 | 3 | 1672505 |
| 25–35 | 381 | 3 | 1781278 |
| 35–45 | 384 | 2 | 1674039 |
| 45–60 | 388 | 2 | 1706461 |
| 60–75 | 393 | 2 | 1936826 |
| 75–90 | 400 | 2 | 2141342 |
| 90–105 | 410 | 2 | 2261659 |
| 105–125 | 419 | 2 | 2318271 |
| 125–150 | 430 | 2 | 2311191 |
| 150–190 | 444 | 2 | 1980266 |
| 190–225 | 465 | 2 | 1781041 |
| 225–244 | 486 | 2 | 1851202 |
| 244–300 | 490 | 1 | 2148618 |
| 300–365 | 513 | 1 | 1711313 |
| 365–443 | 534 | 1 | 1730331 |

We can use a designated cap in this subball. For an ordinary cap use it unchanged. For an ordinary wedge with line distance at least $.54$ the line misses the open subball. For a three-plane exception we have $s=a$ and $c>.55$, so only the first two planes can cut the subball. The first two planes' line misses it too. To see this, use the convex exclusion of Section 4.1 with $C_0=1$ and the following $B_0$.

Let $m$ be the actual lower endpoint of the row and let $D$ be $\sqrt{r_0^2-m^2}$ rounded down on the $1/C$ grid. Use the affine bound
$$
 B_0(a)=a/3+.943(r_0^2-am)/D.
$$
Indeed $(r_0^2-am)^2-(r_0^2-a^2)(r_0^2-m^2)=r_0^2(a-m)^2\ge0$. The denominator and numerator are positive and $.943^2>8/9$. Thus $B_0(a)\ge a/3+\sqrt{8(r_0^2-a^2)/9}$. Checking the corners as in Section 4.1 gives $b>B_0(a)$, so the line distance squared is $a^2+9(b-a/3)^2/8>r_0^2$.

In each row $a<r_0$. Where needed, enlarge the designated wedge to its first cap **only in this subball** and delete swallowed pieces as in Section 3.2. If the two plane disks are disjoint, the region outside the first cap has the center in its closure. If a plane is redundant, the first cap is smaller by the order of the thresholds. The centered wedge stays. Every other piece in this subball is also a cap or wedge if present. The void there remains below $e$ in original units.

**Selection and ordering.** The first three rank requirements still hold after the local change by Section 4.2, since $r_0>.244z_0$. Order the neighbors other than the designated cap by actual entry distance in this subball.

* In rows ending at or before $.244z$ select the first two of them. They must reach by $.173z_0,.244z_0$ in original units since setting the designated cap aside loses at most one neighbor. Before the second of these enters, at most three pieces including the owner can occur.
* In the last three rows $a\ge .244z$, so the designated cap cannot enter the open ball of radius $.244z_0$. Select the first three other neighbors, which must reach by $.125z_0,.173z_0,.244z_0$. Before the last of these enters there are again at most three pieces.

Thus the final selected slot gets credit $\delta=.10817$ in both cases. Use (5) with $T=1$ in units of $r_0$ and list the designated cap first. The table `tests` in the checker subdivides the entry distance of the final selected slot from zero to $.244z_0/r_0$, rounding the upper limit up to thousandths. For each subinterval restrict all the other selected neighbors besides the cap to enter by its upper endpoint. Intersect with the individual entry bounds just proved, also rounded up. The designated cap uses its own row limits, rounded outwards. To reuse bounds on the selected distances we may replace $r_0$ by the no larger $r_0 z_0/z$ when dividing the upper limits $.125z_0,.173z_0,.244z_0$ by the test radius. This only widens the search. For the designated cap the factor $z$ cancels in both endpoints.

**Using the cap's position.** In subball units let the cap have plane threshold $-q$. Consider any other neighbor, selected or extra. Write its sorted thresholds as $-a,y$, with $a\ge0$, replacing it by its identical cap inside the ball if $y\ge1$. Represent a cap by $y=1$. We use a stronger consequence of Section 1.3 in this step.

Take upper bounds $A\ge a$ and $Q\ge q$ and put $s=A+Q$. If $3s^2\ge1$ keep $y\le1$. Otherwise Section 1.2 applied to this pair and the centered wedge excludes both a second cap and a wedge with line distance at least one. For the remaining wedge let $d'$ be its line distance. If $y\le a/3$, an upper bound of at least $A/3$ suffices. Otherwise $d'>0$ and inequality (A) with outer radius one gives
$$
 8(d')^2\le(a+q)^2(9+6d'+9(d')^2).
$$
The positive root of the corresponding quadratic with $s$ in place of $a+q$ gives
$$
 d'\le D_0=\frac{3s^2+\sqrt{72s^2(1-s^2)}}{8-9s^2}.
$$
For $s=0$ the same bound holds with root zero. Let $D_+$ be any upward rounding of $D_0$. We claim
$$
 y\le\frac{A+\sqrt{8(D_+^2-A^2)}}3.
$$
To justify the direction of rounding, use the line distance formula to write
$$
 (3y-a)^2 = 8((d')^2-a^2)
 \le (1+3d')^2(a+q)^2 +8q(2a+q)
 \le (1+3D_+)^2s^2 +8Q(2A+Q)
 \le 8(D_+^2-A^2).
$$
The last step uses the reversed quadratic inequality at and above the positive root. In particular $D_+\ge A$ also follows directly from that quadratic since $8D_+^2\ge9s^2$. This proves the claim, including the easy case $y\le a/3$.

In `sharpen`, $A$ is minus the lower endpoint of the first threshold interval and $Q$ is the cap upper endpoint rounded up to a thousandth in subball units. Work on the $1/C$ grid. For each radical take integer square root plus one, then round divisions upward. The code clips $y$ at the smaller of one and the resulting ceiling. The inequality applies to any of the other neighbors because the comparison only needs that piece, the designated cap and the owner.

**An exterior sphere for the selected pieces.** Here we also use surface atoms at radii $u>1$ in subball units. We require $ur_0\le .55$. At this scale each piece of the configuration before the local cap replacement is still a wedge or cap, if present. Include the owner, the full designated cap extended to that radius and the other **selected** pieces. Ignore all unselected pieces on this exterior sphere. For a selected wedge we can truncate its second threshold at one, which does not change it in the subball and only reduces its exterior patch. For a selected cap we can insert an artificial second plane with threshold one and the usual normal angle, with the same effect. The designated cap itself always uses its full first halfspace.

Write $q$ for the actual designated cap distance, $h$ for the upper limit of the final selected entry interval, $Q\ge q$ for the rounded upper cap distance and $0<L\le\sqrt{1-Q^2}$ with $L>h$. All included pieces except the designated cap have points of distance at most $h$ outside its open halfspace. This includes the owner. They remain mutually disjoint in their interiors in the larger ball. A possible overlap with the artificially extended designated cap requires a correction.

Use a unit normal $n$ so the cap is $n\cdot X\ge q$. Set $H=n\cdot X-q$. If the original piece is already this cap throughout the larger ball there is no overlap. Otherwise it also has the constraint
$$
 (n+\sqrt8\,e)\cdot X/3\le b
$$
for a unit vector $e$ perpendicular to $n$. On the disk of its first plane inside the open unit ball this second constraint holds strictly. Indeed the line is outside the open ball and $b\ge q/3$. For a three-plane exception the latter follows from Section 4.1. For an ordinary wedge with $b<q/3$ the entry distance equals the line distance, so such a piece with line distance at least $.54$ in original units cannot enter by $.443$. At $H=0$ a point outside the relative interior of the resulting planar face must therefore have
$$
 e\cdot X\ge (3b-q)/\sqrt8\ge \sqrt{1-q^2}.
$$

Take another included piece with a nearest point $p$ of norm at most $h$. For any of its interior points $X$ in the larger ball with $H>0$, the segment from $p$ must cross $H=0$ at a point $Y$ with $e\cdot Y\ge L$. Otherwise points along this segment just beyond $Y$ belong to both interiors. In particular $Y\ne p$. Boundary conclusions follow by closure, or we can discard the sphere boundaries of zero area. Choose $D\ge0$ with
$$
 DL-Q\ge h\sqrt{1+D^2}.
$$
By Cauchy–Schwarz, $q-n\cdot p\le D(L-e\cdot p)$. Comparing the increments from $p$ to $Y$ and from $Y$ to $X$ on this straight line gives
$$
 0<H\le D(e\cdot X-L).
$$

For the area estimate use the **actual** opening coordinate $L_0=\sqrt{1-q^2}$. The last inequality also holds with $L_0$ replacing $L$, since $DL_0-q\ge DL-Q$ and $e\cdot Y\ge L_0$. Let $z$ be the coordinate perpendicular to $n,e$. On the sphere of radius $u$ we have
$$
 e\cdot X-L_0\le\frac{u^2-1-z^2}{2L_0}.
$$
This follows by factoring the difference of squares and using $(n\cdot X)^2\ge q^2$. Hence $|z|\le\sqrt{u^2-1}$. The possible overlap lies on the positive $e$ hemisphere, where the surface element above $(H,z)$ is $u\,dH\,dz/(e\cdot X)$. Integrating the resulting parabolic strip and dividing by $4\pi u^2$ bounds the **total** overlapped fraction by
$$
 E=\frac{D(u^2-1)^{3/2}}{6\pi u L^2}.
$$
Only one such charge is needed per sphere because all actual included pieces are mutually disjoint up to null boundaries.

The checker uses $Q$ rounded up to thousandths and $L$ rounded down on the $1/C$ grid. It computes an upper root for $D$ by rounding up the radical in
$$
 D=\frac{QL+h\sqrt{L^2+Q^2-h^2}}{L^2-h^2},
$$
checks the defining inequality by squaring, and bounds $E$ upward using the lower bound on $\pi$ and an upper square root. The full designated cap is represented by a second threshold of two, larger than all the radii used here. Exterior radii occur only for surface terms, whose rounding argument in Section 3.5 is unchanged since the two active threshold ratios still have absolute value at most one.

Use (5) with all the listed atoms for the selected pieces. Subtract the sum of $p_iE_i$ for exterior atoms, and omit these atoms entirely when bounding extra pieces. Indeed the sum of the included exterior fractions besides the owner is at most $1-\alpha+E_i$, giving exactly this correction.

All extra pieces with entry distance at most $.9$ are checked for $J\le0$ with the same threshold truncation and with exterior atoms omitted. Their entry distances are at least the lower endpoint of the final selected slot by the ordering. For more distant wedges project along the edge line, and for caps along any direction parallel to the plane. On an occupied fiber at projected radius $z$ the entire chord is occupied and $z\ge s>.9$ in subball units. The volume and surface contributions per projected area are $3(2\sqrt{1-z^2})/(4\pi)$ and $2/(4\pi\sqrt{1-z^2})$ respectively. Their ratio $3(1-z^2)$ is below the weight on $F_1$ in each test. This proves nonpositivity of all extra terms. The 55 tests use 76,624 rectangles. All bounds in the table in the program are used directly. Multiply the resulting central lower bound after exterior charges by $r_0^3$ to obtain $B$ in Section 4.2 and apply **plus_sides**. The minimum after this step exceeds $.001730$. Each row excludes its exception in all three passes.

### 4.4. Tips entering near the outer sphere

A tip with vertex $v$ nearest the center and $s=|v|<t$ satisfies
$$
 V_t\le .0056 F_1 . \tag{T}
$$
Both quantities are normalized at radius one. Work in spherical coordinates based at $v$. Every unit ray direction $n$ in this cone satisfies $n\cdot e\ge\sqrt{2/3}$, since it is a nonnegative combination of the three unit edge directions, each having this component, and the coefficients sum to at least one. Also $u=v\cdot n\ge0$ by the nearest-point property. The fourth face does not intervene in the ball. The length to radius $r\ge s$ is
$$
 L_r=\sqrt{r^2-s^2+u^2}-u.
$$
For an element of solid angle divided by $4\pi$, the multipliers for volume and surface are respectively $L_t^3$ and $L_1^2/\sqrt{1-s^2+u^2}$. Indeed at the outer intersection the outward unit normal has dot product $u+L_1$ with $n$. Projection onto the plane perpendicular to $n$ gives the stated surface factor. Each ray intersects that sphere once.

For fixed $s$, put $a=\sqrt{t^2-s^2+u^2}$ and $b=\sqrt{1-s^2+u^2}$. The ratio equals
$$
 \frac{(a-u)^3 b}{(b-u)^2}
 =\frac{(t^2-s^2)^3}{(1-s^2)^2}
 \left(1+\frac{1-t^2}{(a+b)(a+u)}\right)^3
 \frac{1}{1+u/b}.
$$
It is nonincreasing for $u\ge0$, since $a,b$ and $u/b$ are nondecreasing.

Use 550 intervals $[l,h]$ of width $.0001$ covering $[.815,.870]$. Then $v\cdot e>m=(k^2-h^2-d^2)/(2d)>0$. Decomposing along and perpendicular to $e$ gives
$$
 u\ge u_0=\max(0,.816m-.578\sqrt{h^2-m^2}).
$$
Round the radical up on the $1/C$ grid. Evaluate the ratio on the left at this lower bound on $u$, using $l$ in both numerator radicals and $h$ in the denominator radical. Round numerator radicals up and the denominator radical down, checking positivity before squaring. The resulting upper bounds are below $.005564$ throughout. At $s=t$ the volume vanishes. Integration proves (T). Thus every tip has $J\le0$ in any test with $T=t$ and weight at least $.0056$ on $F_1$.

**A smaller allowance for the early-neighbor table.** In Section 4.5 use $V_t\le .00525 F_1$. This follows by averaging over directions of the tip. The argument above with $.0056$ still suffices in Section 4.6.

For $y=n\cdot e$ use the intervals with endpoints $.81649,.94282,.96,.98,1$. Their normalized solid angles are at most $.015281$ in the first interval and exactly $.00859,.01,.01$ in the others. Indeed the cone has fraction $(3\alpha-1/2)/2<.043871$ by spherical excess, since its three dihedral angles each equal $2\pi\alpha$. The edges of the cone have $y=\sqrt{2/3}>.81649$. For $y\ge .94282>\sqrt{8/9}$ every direction lies in the cone. Each inward unit normal has component $1/3$ along $e$, so its dot product with $n$ is at least $(y-\sqrt{8(1-y^2)})/3>0$. Thus the last three zones have their full spherical areas, with normalized mass equal to half the width in $y$.

The routine **fan_tips** subdivides $s\in[.815,.87]$ into intervals $[l,h]$ of width $.00002$. In each direction band use its lower endpoint $g$ to set
$$
 u_0=\max\{0,mg-\sqrt{h^2-m^2}\sqrt{1-g^2}\}
$$
with $m$ as above. This lower bound on $u$ uses $v\cdot e>m$ and the transverse components. Round both roots up, keeping $u_0$ a lower bound. Let $a_+$ be an upper bound on $\sqrt{t^2-l^2+u_0^2}$, and $b_-,b_+$ lower and upper bounds on $\sqrt{1-h^2+u_0^2}$ and $\sqrt{1-l^2+u_0^2}$ respectively. By the monotonicity above the ratio of volume to surface on the ray minus $.00525$ is at most
$$
 D=(a_+-u_0)^3 b_+/(b_--u_0)^2-.00525.
$$
The surface multiplier $L_1^2/\sqrt{1-s^2+u^2}$ is between $(1-h)^2$ and $(b_+-u_0)^2/b_-$. For the lower bound use $u\le s$, $L_1\ge 1-s$ and the denominator at most one. For the upper bound both factors decrease with $u$, and the bounds use the appropriate endpoints of $s$. Multiply $D$ by the upper surface bound when positive and by the lower one otherwise. In the first band replace any negative result by zero since its mass is only bounded above. The sum with the four indicated masses is strictly negative on each interval. The program bounds each square root by taking the integer floor in units of $1/C$ and adding one such unit for an upper estimate. This proves the smaller allowance after integration.

### 4.5. Four early wedges and any number of tips

Return to the unit ball, undoing changes made only for Section 4.3. Under the small-void assumption at least four neighbors enter by $.443$. They are ordinary wedges with line distances below $.54$. Suppose these are the only neighbors besides tips entering the open ball of radius $t$. Write $s_1,\ldots,s_4$ for their entry distances in increasing order. Ties can be resolved arbitrarily.

For $j=1,2,3,4$ the required strict upper bounds on $s_j$ are
$$
(c_1,c_2,c_3,c_4)=(.088,.136,.215,.333).
$$
We prove them in the ball of radius $.815$ where no tip enters. This will also give a better lower bound on the inner volume terms of (5).

#### Several disjoint balls along the same edge

Use $H\le .815$. Suppose that deleting the last wedge $T$ leaves at least fraction $D$ empty in every ball inside this parent centered on the owner's edge. In this application $D=\delta_4$, since the owner is still a centered wedge and all other remaining pieces are caps, wedges or absent. Suppose $T$ is at distance at least $s>0$. For every integer $m\ge1$ and every $0<t_0\le H/m$,
$$
 U(H)\ge mD t_0^3 - \tfrac34 H(t_0-s)_+^2 . \tag{A4}
$$
Here $x_+=\max(0,x)$. In the proof of (A4) alone, abbreviate $t_0$ to $t$.

##### Construction and fit


The supporting plane at the nearest point of $T$ puts it in $v\cdot X\ge s$ for some unit $v$. Choose the orientation $k$ of the owner's axis so $c=v\cdot k\in[0,1]$. Put $q=(1-c)/(1+c)$. Starting at the negative end of the diameter place tangent balls of the following radii, with centers $z_i k$.

$$
 r_1=\frac{t+cH}{1+c},\qquad r_{i+1}=q r_i,\qquad
 z_i=-H+2\sum_{j<i}r_j+r_i.
$$

Zero radii may be discarded. Substitution gives $c z_i+r_i=t$ for each positive radius, so the balls have a common supporting plane perpendicular to $v$.

Let $A=m+1-(m-1)q=2+(m-1)(1-q)$. Since $H\ge mt$,
$$
 tA/2\le r_1\le HA/(2m).
$$
For each $1\le i<m$, $(1-q^i)(1-q^{m-i})\ge0$. Summing gives
$$
 2\sum_{i=0}^{m-1}(1-q^i)\ge (m-1)(1-q^m).
$$
Thus $A\sum_{i=0}^{m-1}q^i\le 2m$ and $\sum r_i\le H$. The diameter intervals have disjoint interiors and fit inside $[-H,H]$, proving the same assertions for the balls.

##### Volume for every inclination

It suffices to show $F(q)=A^3\sum_{i=0}^{m-1}q^{3i}\ge F(1)=8m$. Differentiate and collect terms. With $B=-F'(q)/(3A^2)$ we have
$$
 B=\sum_{i=0}^{m-1}(m-1-2i)q^{3i}
 -(m+1)(1-q)\sum_{i=1}^{m-1}i q^{3i-1}.
$$
The partial sum of $m-1-2j$ from $j=0$ through $i-1$ is $i(m-i)$. Taking consecutive differences of the powers in the first sum gives
$$
 B=(1-q)\sum_{i=1}^{m-1} i q^{3i-3}
 [(m-i)(1+q+q^2)-(m+1)q^2].
$$
Use $1+q+q^2\ge3q^2$ to bound this below by
$$
 (1-q)q^2\sum_{i=1}^{m-1}i(2m-1-3i)q^{3i-3}\ \ge\ 0 .
$$
The coefficients in the last sum add to zero and all positive coefficients precede all negative ones. The weights decrease weakly, proving the final inequality, including the empty sum case $m=1$. Thus $F$ is nonincreasing. It follows that $\sum r_i^3\ge t^3 F(q)/8\ge mt^3$.

The neighbor can occupy at most a cap of height $e=(t-s)_+$ in each ball. In our volume units this costs $e^2(3r_i-e)/4$ up to $e=2r_i$, and at most the entire $r_i^3$ beyond that. Both are at most $3r_i e^2/4$. Subtract these allowances from the void after deleting $T$, use $\sum r_i\le H$, and add the disjoint volumes to obtain (A4).

For the fourth rank, take $H=.702$, $m=2$, $t_0=.351$, $s=.333$. The resulting lower bound is $.001732130244>e$. This rules out $s_4\ge.333$.

##### Earlier ranks by testing both ends


Suppose there are $n$ pieces including the owner, and neighbor $j$ in order of entry has distance at least $s$. All $p=n-j$ neighbors from this rank onward are outside the open ball of radius $s$. Call these the late neighbors. We use a concentric ball of radius
$$
 r=\frac{s}{1-2\delta_j/p},\qquad s\le r\le H .
$$
The denominator is positive for every use below. The first $j$ pieces including the owner leave at least $\delta_j r^3$ empty in this ball. Each late neighbor can reduce that by at most $(r-s)^2(2r+s)/4$ by its supporting plane.

On each remaining side of the diameter there is room for balls whose radii sum to $L=(H-r)/2$. Use $h=\lfloor L/s\rfloor$ balls of radius $s$ and one of radius $b=L-hs$ if positive. Choose a direction on the axis and separate the late neighbors according to the sign of the axial component of their supporting normals. Those with nonnegative component miss the interiors of all the negative-side balls, since $v\cdot X\le s$ there. The rest miss the positive-side balls. With $a$ of the first kind, at most $n-a$ and $j+a$ pieces occur on the respective sides. Set $d_i=\delta_i$ for $i<n$ and $d_n=0$ to avoid assuming the conclusion. We have the bound

$$
 U(H)\ge\delta_j r^3-p(r-s)^2(2r+s)/4+
 \min_{0\le a\le p,\ a\in\mathbb Z}(d_{n-a}+d_{j+a})(h s^3+b^3). \tag{B}
$$


Use $n=5$, $H=.815$ and $s=c_j$ for each of the first three ranks. The respective lower bounds from (B) exceed $.001740,.001752,.001732$, proving all three restrictions.

**Improved volume allowances in (5).** For a volume atom with radius $l\le.815$, let $z$ be a lower bound on $s_4$, rounded down on the $1/C$ grid. For each $m=1,2,3,4$ take $t_0$ to be the grid floor of $\min(l/m,1.042z)$ and set $H=mt_0$. Apply (A4) with $D=.0224$ and $s=z$, using zero if $z$ or $t_0$ is zero. Since $U(l)\ge U(H)$, replace the single-ball allowance $\delta_4\min(l,s_4)^3$ by the largest of these four bounds and zero. The function **bonus_value** works in units of $1/(4\cdot10^6 C^3)$ and **joint_region** subtracts the weighted allowance rounded down. This uses a constant bound on the whole threshold rectangle, so no derivative of this allowance is needed.

Use (5) with $T=.870$ and this new allowance for slot four. Every test has weight at least $.00525$ on $F_1$, so the four-band version of (T) bounds the contribution of each remaining tip by zero.

#### Comparing two edge lines at different radii

Put the first two arrivals in slots one and two in increasing order of **line** distance, denoted $d_1\le d_2$. Both distances are below $.54$. Their entry order may be different. The thresholds are $x_i=-a_i\le0$ and $y_i$. If $d_1>0$ and $y_1\ge a_1/3$, use (A) in Section 1.3 at $D=d_2$ to get
$$
 A_{d_2}(d_1)\le a_1+a_2,\qquad
 f(z)=\frac{\sqrt8}{\sqrt{9+6z+9z^2}},\quad A_D(d)=d f(d/D).
$$
In particular the constant in the bound grows as the second line moves away. To use it while maximizing over the slots separately, fix any reference distance $R>0$ and define
$$
 G_R(d)=d f(\min(1,d/R)),\qquad P_R(d)=G_R(d)-d/\sqrt3.
$$
Then $P_R\ge0$ since $f$ is decreasing on $[0,1]$ and $f(1)=1/\sqrt3$. Define $E_R$ for slot one to be $\max(0,G_R(d_1)-a_1)$ if $y_1\ge a_1/3$, and zero otherwise. We claim
$$
 E_R+x_2-P_R(d_2)\le0. \tag{L}
$$
If $E_R=0$ this follows immediately. Otherwise $d_2\ge d_1>0$ and (A) applies. If $R\le d_2$ then $G_R(d_1)\le A_{d_2}(d_1)$, which suffices. For $R>d_2$ it suffices to show
$$
 G_R(d_1)-A_{d_2}(d_1)\le G_R(d_2)-d_2/\sqrt3.
$$

Put $a=d_2/R$ and $v=d_1/d_2$. Both are in $(0,1]$. Write $D(z)=9+6z+9z^2$ and let $p,q,r,s$ be the positive square roots of $D(av),D(v),D(a),D(1)$ respectively. After division by $\sqrt8\,d_2$, the required inequality is
$$
 v(1/p-1/q)\le 1/r-1/s .
$$
For $0\le z\le1$, the identity $D(zv)-vD(z)=9(1-v)(1-z^2v)\ge0$ gives $p^2\ge vr^2$ and $q^2\ge vs^2$. Thus $pq\ge vrs$ and $p+q\ge v(r+s)$. Also
$$
 v(q^2-p^2)=6v^2(1-a)+9v^3(1-a^2)\le v^2(s^2-r^2).
$$
Rationalizing the left difference of reciprocals gives numerator $v(q^2-p^2)$ and denominator $pq(p+q)\ge v^2rs(r+s)$. This proves (L). We may subtract any nonnegative combination of (L) from the sum to be bounded above. Each term now involves only one neighbor.

**Enclosing the correction.** For a threshold rectangle $x\in[A,B]$, $y\in[C_0,D_0]$ with $B\le0$, put $u=A+3C_0$, $v=B+3D_0$. The function $G_R$ is increasing. Below $R$ the derivative is $\sqrt8(9+3z)/(9+6z+9z^2)^{3/2}$ at $z=d/R$. Above $R$ the function is linear and it is continuous at $R$.

* For slot one, use $\sqrt{x^2+\max(0,x+3y)^2/8}$ in place of $d_1$ inside the positive part. When $y<a_1/3$ this gives $a_1$ and the result is zero since $f(0)<1$. Everywhere else the distance is unchanged. A lower bound for $E_R$ is therefore $\max(0,G_R(\sqrt{B^2+\max(0,u)^2/8})+A)$.
* For slot two, enclose $d_2$ in $[l,h]$ by rounding the square roots of $B^2+\max(0,u,-v)^2/8$ down and $A^2+\max(u^2,v^2)/8$ up. If $l\ge R$, $P_R$ vanishes. Otherwise use $P_R(d_2)\le G_R(\min(R,h))-l/\sqrt3$. Only the linear term $x_2$ needs to enter the derivative calculation.

Use the $1/C$ grid, $C=10^8$. The routine **reference_value** rounds $CG_R(d)$ down by integer division and integer square root. For integers $X=Cd$ and $Y=CR$, it takes the square root of $X^2/3$ when $X\ge Y$, and of $8X^2Y^2/(9Y^2+6XY+9X^2)$ otherwise. Add one unit when an upper value is needed. The multiplier of a signed correction is rounded with the same sign adjustment for $\pi$ as in Section 3.5. These bounds are constant over the rectangle apart from the explicit linear term.


For slot one the program uses the affine lower bound of Section 3.3 instead of the constant bound when applying (L). The tree `LATE` uses coordinates $s_4\in[l,h]$, $s_3\in[u,v]$, $s_2\in[w,b]$ in the original order of entry, starting with $[0,c_4],[0,c_3],[0,c_2]$. Axis 0, 1 or 2 subdivides the corresponding interval in two closed subintervals. Axis 3 considers the two possible slots for the first arrival. Skips for $u\ge h$, $w\ge v$ or $w\ge h$ are valid by closure from strict orders of the scalar coordinates, as in Section 3.3. Put $r=\min(b,v,h)$. Before splitting on the order of the first pair, both slots use $[0,r]$. After splitting, use $[0,\min(c_1,r)]$ for the earlier and $[w,r]$ for the later slot. Use $[u,\min(v,h)]$ and $[l,h]$ for the final two slots. The 54 leaves give the measures, the reference distances and their coefficients, and the four upper bounds. The reference distances are in ten-thousandths. Weights, coefficients and bounds are in ten-millionths. Over 383,782 rectangles the minimum certified void is at least $.001730194>e$.

### 4.6. Five selected neighbors and arbitrary extra pieces

It remains to consider at least five neighbors other than tips entering the open ball of radius $t$. Select the five closest such neighbors in increasing order of entry, with ties arbitrary. Below the smaller of the fifth entry distance and $.785$, only the owner and a subset of the first four wedges can occur. Indeed the tips have distance greater than $.815$. Thus the credit with $\delta=.002370$ from Section 3 is valid for the two volume weights, at $.585$ and $.785$, even if a tip arrives before the fifth selected piece. The weight on $F_1$ is $.319775$, so (T) handles all tips.

Use $T=.870$. For the first three entries take outward bounds $.126,.175,.246$ by Section 4.2. Split on the fifth non-tip entry $s_5$.

* If $s_5<.702$, take $s_4<.426$ by Section 4.2. A fifth arrival by $.443$ must be a wedge with line distance below $.54$ by Section 4.3, which applies to every such neighbor. For later arrivals allow caps, wedges out to line distance one, and the three-plane corrections below.
* If $s_5\ge.702$, the open ball of radius $.702$ contains no other neighbor than the four early wedges. Applying (A4) with the same parameters as in Section 4.5 forces $s_4<.333$. For the fifth slot we may now use the weaker bound for the entire entry range through $.870$.

The two lists of upper bounds in units of $10^{-7}$, in this order, are
$$
 (-104460,-104410,-103060,-98690,-41000),\qquad
 (-104460,-104410,-103060,-100950,-37941).
$$
The first four tests impose the new line bound, while the fifth allows an ordinary wedge with line distance up to one or a cap. The preliminary unit-ball reduction of Section 4.1 justifies that upper limit.

For a fifth piece cut by three planes, $s=a\in[.443,.870]$. First drop the third constraint. The first-plane foot is still a nearest point. All positive sphere tests other than $F_1$ have radius at most $.55$ and are unchanged. Reinstating the third plane can increase $J'$ through loss of surface on the unit sphere. It can only decrease the combined volume terms, since the pointwise volume coefficient inside radius $t$ is at least $1-\sum_j q_j\ge0$. On the part beyond radius $.785$ the coefficient is exactly one. We will include a lower bound on the volume removed there.

For a lower bound $c_0$ on the third threshold, divide the $a$ range at $.451,.460,.500,.550,.600,.650,.702$. In each interval $[a_0,a_1]$, subdivide $b$ at the following endpoints in thousandths
$$
 300,400,500,600,650,680,700,720,730,740,750,
 752,754,\ldots,820,830,850,880,900,1000.
$$
For a $b$ interval $[b_0,b_1]$ start with $c_0=b_0$, valid since $c\ge b$. To raise $c_0$ the verifier requires the convex exclusion of Section 4.1 with $B_0=b_1$ and $C_0=c_0$. It uses a binary search over thousandths, checking the final candidate directly whenever it exceeds $b_0$. Any successful candidate suffices.

Cover $[c_0,1]$ by strips $[l,u]$. When $b_0\ge.6$ and $c_0<.840$, insert breakpoints beginning at $\max(.785,c_0+.003)$ and proceeding in steps of $.003$ while below $.843$. Otherwise take just one strip. A value $c_0=1$ already excludes three active planes. On each strip the lost surface is contained in the first cap with threshold $-a_0$ outside the third halfspace with threshold $l$. Its fraction is at most
$$
 (1-a_0)/2-F_1(-a_0,l).
$$

When $u<t$, we have $b_0\ge.6$, $l\ge b_0$ and $u\ge.785$. Use outward normals $n_i=-m_i$. Within radius $t$, take all points $X$ with $n_1\cdot X\le-a_1$ and $n_3\cdot X>u$. They satisfy the actual first constraint and violate the actual third one. They also satisfy the second constraint. Otherwise $(n_2+n_3)\cdot X>b+c\ge1.2$, impossible since $|n_2+n_3|=\sqrt{4/3}<1.2$ and $|X|\le1$. Furthermore $|X|>u\ge.785$. Thus every one of these points contributes a full unit of removed volume. In units of unit-ball volume their total is
$$
 (2t+a_1)(t-a_1)^2/4 - V_t(-a_1,u).
$$
Here $V_t$ is the two-plane volume divided by the volume of the unit ball, with no further division by $t^3$. The verifier rounds the cap down and the two-plane volume up as in Section 3.5. It uses the larger of zero and the resulting difference. For $u\ge t$ use zero.

For each strip the checker rounds the surface allowance up after multiplying by the weight of $F_1$, then subtracts the lower bound on removed volume. It tightens the fifth bound by the **maximum** of these corrections before checking the two-plane objective for this $a$ interval and all $b$ from $b_0$ to one, without a line-distance restriction.

The fifth estimate applies individually to every further non-tip piece entering by $t$, since only that piece's parameter ranges entered its verification. Adding back at most $.002370\sum_j q_j l_j^3$ still leaves the bound negative. Only the actual fifth slot receives the credit in (5). Pieces farther away have $V_T=0$ and hence $J\le0$. The final 9,167 rectangles give a lower bound in (5) of at least $.001735262>e$, proving (3).

## 5. Global charge to edge length

Work with a finite packing of $N$ regular unit tetrahedra. Count edge length separately per body, including when edges coincide. Put $t=.87$, $\sigma=500/587$, $D=.359\sigma=359/1174$. For $j=1,\ldots,4050000$ use

$$
 r_j=j/50000000,\qquad R_j=\sigma r_j,\qquad
 m_j=\max(m_*,2r_j),\qquad m_*=2.10\rho_*,\qquad \rho_*=tR_* .
$$

Stars on radii denote the final level, where $r_*=.081$. Write $a_*=1.22\rho_*$ and $b_*=1.59\rho_*$. Give unit weight to the main part of each edge, whose distance to the nearer end is at least $m_*$. Give weight $1/4$ to the band where this distance is in $[a_*,b_*]$, and zero elsewhere. Call this weight $\eta(x)$. At level $j$, keep only positive-weight points at distance at least $2r_j$ from both ends, then delete the portions within distance $r_j$ of any point $p=v+Dr_j e$ from Section 4. Call these points shifted vertices and keep their body labels.

We need a lower bound on surviving length and an upper bound on the length that can count any one void point. These estimates can share a budget. A lot of void near a shifted vertex makes our surviving-length estimate worse. But a body with such a nearby vertex must also occupy part of the sphere used in the second estimate. We reserve some of that area to pay for the void near the vertex.

### 5.1. Two weighted tests on spheres

Use local units of length $r$ about a test center $p$. For a given body write $F_R$ for its fraction of the sphere of radius $R$, and $V$ for its fraction of the ball of radius $h$, normalized by that ball’s volume. Let $H$ be the largest test radius. Write $w$ for the length of trimmed edges of this body inside distance one of $p$, in the local units. In test I use ordinary length after trimming $2r_j$. In test II use length weighted by $\eta$ and restricted by the radius inequalities of Section 5.3. The table's $M$ in test II describes the main part. In test I only, let $V_s$ be the fraction of the ball of radius $h_s=1/4$ and set $\lambda_s=.1186$. In test II take $V_s=0$ and $\lambda_s=0$.

| Test | Center | Unit $r$ | $M$ | $H$ | $h$ | $\lambda$ | $g$ |
|---|---|---|---:|---:|---:|---:|---:|
| I | Shifted vertex | $r_j$ | 2.00 | 2.40 | .75 | 2.006 | 1.000 |
| II | Void point | $\rho_*$ | 2.10 | 2.68 | .80 | .303 | .191 |

Use the following combinations of sphere fractions, denoted $F$ in each respective test:
$$
 F^{\rm I}=.8920F_{1.18}+1.4525F_{1.77}+2.4197F_{2.12}+2.3480F_{2.40},\qquad
 F^{\rm II}=.041F_{1.22}+.200F_{1.60}+.128F_{1.88}+.321F_{2.15}+.132F_{2.36}+.333F_{2.51}+.148F_{2.68}.
$$
A piece can miss part of the large sphere due to its end face even if it covers a large part of a smaller sphere. Conversely, a distant edge can miss much of the small sphere. Using the sum gives one inequality for both cases. The absolute scale of the coefficients in test I, including the discount below, is immaterial since we divide by $g$. Here we set $g=1$ and use four radii to reduce the bound on the length deleted per vertex. In test II the fixed trim is chosen to equal $7/6$ times the radius of the enlarged ball in Section 5.7.

Test I applies to each body other than the one owning the shifted vertex. In test II include every body. Set $b_0=1$ for a broad face in test I as defined below and $b_0=0$ otherwise, including throughout test II. The bound applies to the combined weighted length in test II. We prove
$$
 F+.0065b_0\ \ge\ \lambda V+\lambda_s V_s+gw/2 . \tag{6}
$$
In test II we can add $.005$ on the right when a vertex of this body lies within $1.44$ local units of the test point and either $w>0$ or $V>0$. Add a further $.0105$ under the same conditions if the vertex is within $.76$ units. Bodies with $w=0$ and $V=0$ satisfy (6) by nonnegativity. A third test, described in Section 5.7, is used only for an integrated error estimate.

For test I, $p$ is inside its own tetrahedron at distance $D/3$ from each of three faces. Indeed the altitude direction has inward component $1/3$ in each by the face normal products. The opposite face is farther away. Thus any other tetrahedron stays at distance at least $D/3$ from $p$ by disjoint interiors. For test II we take $p$ outside all the bodies.

**At most one broad face.** In test I call another body broad if one supporting face plane has threshold $-a$ with $0\le a\le .110$ and **all three** remaining thresholds are at least $.215$. In a ball of radius $.215$ about $p$, its interior therefore contains the open cap cut by this face, up to the sphere boundary. Let $u$ be the unit direction pointing from $p$ normally toward that cap.

Write $d=D/3=359/3522$ and take the sphere of radius $r_0=\sqrt3\,d<.215$ in the local units. On that sphere the complement of the owner's interior consists of three closed spherical caps, each of angular radius $\alpha=\arccos(1/\sqrt3)$. The fourth plane is too far away. The centers are the owner's three outward unit normals, separated by $2\alpha=\arccos(-1/3)$. The three open caps are thus disjoint. Inside the other body's open cap on this sphere every point is in the interior of that body, so it cannot belong even to the boundary of the owner. Indeed a neighborhood of a boundary point would meet the owner's interior. Consequently this connected open cap lies in just one of the three disjoint open caps.

Its angular radius is at least $\beta=\arccos(.110/r_0)$. Hence the angular distance of $u$ from the corresponding owner normal is at most $\alpha-\beta$. This follows by extending the shorter great-circle arc from the normal through $u$ until it reaches the boundary of the smaller cap, or directly for coinciding centers. If there were two broad bodies, the angle between their directions would be at most $4\alpha-2\beta$. On the other hand their open caps on the sphere of radius $.215$ would have angular radii at least $\gamma=\arccos(110/215)$. At radii strictly below $.215$ and above $.110$, the corresponding open caps lie entirely in the interiors. Their disjointness and a limit as the radius increases to $.215$ imply separation by at least $2\gamma$.

But $0<2\alpha-\beta<\pi$ and $\cos\beta<.624$, $\sin\beta>.781$. Therefore
$$
 \cos(2\alpha-\beta)=\frac{2\sqrt2\sin\beta-\cos\beta}{3}
 >\frac{2(1.414)(.781)-.624}{3}>\frac{110}{215}.
$$
This gives $2\alpha-\beta<\gamma$, a contradiction. In the interval checks below the discount $.0065$ in test I applies only if every body in the box is broad. Boxes that straddle the cutoff must meet the undiscounted inequality unless subdivided.

### 5.2. Sphere fraction for three planes

Here is the formula used by the new tests. Take $p$ as origin. The three outward normals $n_i$ have pairwise scalar products $-1/3$, with thresholds $x\le y\le z$ for the retained halfspaces $n_i\cdot X\le d_i$, $(d_1,d_2,d_3)=(x,y,z)$. Let $F(u,v)$ denote the two-plane fraction at radius $H$. Use zero for the three-plane fraction if $x\le-H$ and use $F(x,y)$ if $z\ge H$ and $x>-H$. Otherwise put $s=x+y+z$. The common vertex $P$ satisfies

$$
 P=\tfrac34\sum_i (s+d_i)n_i,\qquad |P|^2=\tfrac34(x^2+y^2+z^2+s^2)
$$

by inverting the Gram matrix.

**Vertex inside the sphere.** The three-plane fraction equals

$$
 \tfrac12\big(F(x,y)+F(x,z)+F(y,z)\big)-\tfrac14-\frac{s}{6H} . \tag{7}
$$

To check this, vary one threshold, say $x$. Its plane cuts the sphere in a circle. The other two constraints restrict this circle to arcs of half-widths $b,c$ centered $2\pi/3$ apart by projection of the two normals. Their boundary lines in the plane cross at $P$, strictly inside the circle. Each line has one circle endpoint strictly inside the other's halfplane and one outside. The common arc has length in angle $b+c-2\pi/3$. Indeed on unwrapping with the arc centers $2\pi/3$ apart, the two intervals overlap by that length, with neither arc contained in the other. There is no second overlap around the back since the complements also overlap, as seen by a ray from $P$ violating both constraints.

The partial derivative of the fraction is therefore $(b+c-2\pi/3)/(4\pi H)$ by conditioning on the uniform first coordinate. This agrees with (7) by Section 3.4. The same holds for each threshold. At zero thresholds the fraction is the solid angle fraction $\omega=(3\alpha-1/2)/2$ by spherical excess, agreeing with (7). Integrate along the segment from zero thresholds and use continuity for a vertex on the sphere.

**Vertex outside the sphere.** For every point $X$ on the sphere,

$$
 \sum_i(s+d_i)(n_i\cdot X-d_i)=\tfrac43 P\cdot(X-P)<0.
$$

If none of the coefficients are positive, the retained region is empty. If only the last is positive, satisfying the first two constraints forces the last, giving $F(x,y)$. If exactly two are positive, the two last constraints cannot both fail within the first halfspace. Inclusion-exclusion gives

$$
 F(x,y)+F(x,z)-\frac{H+x}{2H}.
$$

If all three are positive, failing both of the last two forces the first constraint to hold. Add $F(-y,-z)$ to the preceding expression, reversing those normals together. Boundaries have zero spherical area.

For computation a positive pair $u,v$ strictly below $H$ is evaluated by $F(-u,-v)+(u+v)/(2H)$ by complementation. Otherwise the two-plane calls have a nonpositive smaller threshold. Rescale thresholds to a unit sphere, rounding down on the $1/C$ grid for a lower bound. For ball fractions rescale to the unit ball rounding up for an upper bound. The verifier uses the Section 3.5 integer formulas with 200 units of error allowance in $2\pi S$ scaling, then rounds outward in units of $1/W$. Each subsequent subtraction uses an upper bound for what is subtracted.

### 5.3. Bodies that supply an edge

First consider test I or test II without a positive band contribution. At most one trimmed edge per tetrahedron can contribute positive length inside the unit radius. Adjacent trimmed edges are separated by at least $M\ge2$ in local units by the angle of $60^\circ$. Equality allows only contact at the boundary of the test ball and contributes no length. Opposite edges have physical separation $1/\sqrt2>2r$. The two planes not containing the edge have inward signed distances at $p$ at least $\sqrt{2/3}M-1>D/3$ by comparison with a trimmed point at distance at most one. At most one of these planes cuts the sphere since their signed distances on the edge sum to the physical altitude $\sqrt{2/3}$, and $2(H+1)r<.816$.

Take the two incident thresholds $x\le y$. We have $-1\le x\le0$ and $y\le1$ by the distance to the edge and the preceding end-plane clearance. Write

$$
 z^2=x^2+(x+3y)^2/8,\qquad b=\sqrt{1-z^2}
$$

for squared distance to the line and half the chord length. Thus $0<w\le2b$. In test I, Section 3.4 gives $x^2+\max(0,-x-3y)^2/8\ge(D/3)^2$ since both end planes allow the entire open ball of that radius.

If an end plane cuts the sphere, take axial coordinate along the edge starting at the associated endpoint. Let $Z$ be the axial coordinate of $p$. The interval of length $w$ starts at coordinate at least $M$ and ends at most at $Z+b$. Thus $Z\ge M-b+w$. The end-plane threshold is

$$
 q=\sqrt{2/3}Z-(x+y)/2 .
$$

In fact its inward normal has component $\sqrt{2/3}$ along the axis by the altitude and transverse component equal to minus half the sum of the incident inward normals, by the three pairwise dot products. Thus in either case we can impose the additional threshold $.816(M-b+w)-(x+y)/2$ for a lower bound on the sphere fraction. If no end plane cuts, imposing it only shrinks the region. For the volume upper bound ignore both end planes.

**The radius near an endpoint.** Test II only needs the centers whose measuring balls can cover its test point $p$. At a center with endpoint coordinate $s$ in local units the measured radius at the selected level $J$ (Section 5.5) is $tR_J/\rho_*$ in those units. It is at most $\kappa s$, where
$$
 \kappa=t\sigma/2=435/1174.
$$
This follows from the trim $2r_{J(x)}$. Thus we can restrict the counted points on the line in test II by
$$
 z^2+(s-Z)^2\le\kappa^2 s^2
$$
for each endpoint. This restriction is in addition to being in the unit ball and surviving the constant trim $M$. In particular an interval or subset of length $w>0$ has left infimum $s_0\le Z+b-w$. If $w>b$ this implies $Z-s_0\ge w-b$. By continuity the restriction holds at $s_0$, so
$$
 Z\ge w-b+\frac{\sqrt{z^2+\max(0,w-b)^2}}{\kappa}.
$$
Completing the square gives another bound. The admissible coordinates lie in the interval
$$
 ((1-\kappa^2)s-Z)^2\le\kappa^2 Z^2-(1-\kappa^2)z^2.
$$
The length of this interval must be at least $w$. Since $Z\ge M-b+w>0$ this yields
$$
 Z\ge \frac{\sqrt{(1-\kappa^2)(z^2+(1-\kappa^2)w^2/4)}}{\kappa}.
$$
Use the maximum of these two bounds and $M-b+w$ as $Z_0$ in test II. In test I just use $Z_0=M-b+w$. Use $.816 Z_0-(x+y)/2$ in test II. Test I and its variant IA use the sharper lower bound of Section 5.15.

In test II if a vertex of this body is within $1.44$ of the test point it must be an endpoint of the contributing edge. The other vertices are at physical distance at least $\sqrt3/2$ from the edge, greater than $2.44\rho_*$. Use this near endpoint to orient the coordinate. Its actual $Z$ is at most $1.44$ and the far end plane misses all test spheres by $(1.44+H)\rho_*<.816$. This justifies charging the extra $.005$ whenever this proximity occurs, by testing the bonus for $Z_0\le1.44$. A vertex within $.76$ of the test point cannot occur here since $M-1=1.10>.76$ and the contributing edge would have to be incident to that vertex.

**Interval check.** Cover $[-1,0]\times[-1,1]\times[0,2]$ in $(x,y,w)$ by recursive bisection. Intersect each box with the coordinate consequences of $x\le y$. Check the test I distance restriction at the lower corners where the squared distance is largest. Bound $z^2$ below by the separate minima of its two squares, then round $b$ up by integer square root plus one grid unit. Trim the upper bound on $w$ to at most twice this bound. Omit boxes with no positive length possible. For every test sphere use the lower endpoints of $x,y$ and the above lower bound on the extra threshold, using upper bounds for $b,x,y$ and lower bounds for $w,z^2$. In the additional formulas for $Z_0$ all divisions and square roots bounding it below are rounded down. For both volume bounds use the upper endpoints of $x,y$, using zero for the ball of radius $h_s$ when even the upper first threshold is at most $-h_s$. Test (6) with the upper endpoint of $w$, adding $.005$ in test II whenever the lower bound for $Z_0$ is at most $1.44$. In test I give the $.0065$ discount only if the lower bounds for $x,y$ are at least $-.110,.215$ respectively. Both remaining faces have clearance at least $2(.816)-1>.215$. These comparisons suffice by monotonicity of intersection in every threshold. If unresolved, split the longest interval, ignoring the length coordinate when the extra threshold is at least $H$. The tests visit 313,198 and 150,905 boxes respectively, using the stronger coefficient for test I in Section 5.15.

#### Extra length near one endpoint in test II

Suppose now that the extra band contributes positive length. Use units $\rho_*$ about the test point and measure $s$ from this end. A contributing point of the band has $1.22\le s\le1.59$ and is at distance at most $\kappa s$ from the test point. There is only one contributing edge of this body, even including the main part. Indeed points on two incident edges at distances $s,s'$ from their common vertex have squared separation
$$
 s^2-ss'+(s')^2=(s+s')^2/4+3(s-s')^2/4.
$$
They cannot both contribute since $\kappa<1/2$ and the radius restriction holds from either endpoint. Opposite edges are farther apart than two local units. The near endpoint is within $1.59(1+\kappa)$ of the test point. No other vertex can be that close since the physical distance between vertices is one. A vertex within $1.44$ must therefore be this near endpoint, which itself is at distance at least $(1-\kappa)1.22>.76$.

The face at this end has positive clearance at least $(.816-\kappa)s$ and the face opposite this endpoint misses every test sphere since $(1.59(1+\kappa)+H)\rho_*<.816$. Hence the two incident thresholds still satisfy $-1\le x\le0$ and $x\le y\le1$. As before, $z$ is the line distance, $b=\sqrt{1-z^2}$, and $Z$ is the axial coordinate of the test point. Here
$$
 1.22(1-\kappa)\le Z\le1.59(1+\kappa),\qquad z\le1.59\kappa .
$$
The face threshold at the near end is at least $.816 Z-(x+y)/2$. For the upper bound on $V$ drop the end conditions.

By the coordinate inequalities above, all contributing points belong to the intersection of $[1.22,\infty)$ with the two intervals
$$
 [Z-b,Z+b],\qquad
 \left[\frac{Z-A}{1-\kappa^2},\frac{Z+A}{1-\kappa^2}\right],
 \quad A=\sqrt{\kappa^2 Z^2-(1-\kappa^2)z^2}.
$$
For an enclosing interval $[l,u]$ with $l<1.59$, $u>l$, the weighted length is at most
$$
 (u-2.10)_+ +\tfrac14\big(\min(u,1.59)-l\big).
$$
If either strict inequality fails there is no positive band contribution and the preceding main-part test suffices.

The function `ends` bisects boxes in $x,y,Z$, using the same lower estimate of $z^2$ as for the main part, rounded down in squared grid units. With $\kappa=n/d$ it rounds $A$ up using the integer square root plus one on $n^2 Z_{\rm hi}^2-(d^2-n^2)z_{\rm lo}^2$, divided by $d$. A negative radicand excludes the box. For $l$ use the lower endpoint of $Z$ and upper bounds for $b,A$, rounding down. For $u$ use the upper endpoint of $Z$ and upper bounds for $b,A$, rounding up. Charge $.005$ whenever the lower endpoint of $Z$ is at most $1.44$. Check (6) with the displayed weighted length, using the same monotone coverage estimates as before. This visits 196,254 candidate boxes.

### 5.4. Bodies with zero contributing length

Assume $V>0$. The sum of the four thresholds is the altitude in local units. One threshold exceeds $H$ because the smallest is nonpositive and $3Hr<.816$. Ignore the largest and clip the next two above at $H$, leaving sorted thresholds $-a,b,c$. We have $0\le a<h$. **In test I only**, $a\ge D/9$. Otherwise moving from $p$ a distance $3a<D/3$ along the inward altitude from the common vertex of the three planes would satisfy all three and still be inside the fourth halfspace. Similarly in test I if $a<D/3$ then $b<a/3$, since otherwise the foot on the first plane would lie in the body. The first two planes must have nearest distance less than $h$.

Cover $[D/9,h]\times[-h,H]^2$ in $(a,b,c)$ for test I, rounding the initial lower limit down. Use $[0,h]\times[-h,H]^2$ for test II. For each box tighten the lower limits of $b,c$ using $-a\le b\le c$, and the upper limit of $b$ by the preceding foot test when applicable. Skip if the minimum possible first-two-plane distance already reaches $h$. For every test sphere use lower thresholds, hence **upper** $a$. For the volume use the upper thresholds, denoted $-a_0,e,f$. Use any of the following upper bounds. Write $B(u,v)$ for a two-plane volume fraction at radius $h$ and $C(u)$ for a single halfspace fraction here. Repeat this volume comparison for test I with $h_s$ in place of $h$, using zero if $a_0\ge h_s$.

* $B(-a_0,e)$.
* For $e,f\ge0$, $B(-a_0,e)+B(-a_0,f)-C(-a_0)+B(-e,-f)$. This is inclusion-exclusion inside the first halfspace, enlarging the intersection of the two excluded regions by dropping that halfspace. Use $C(-a_0)=(2h^3-3a_0 h^2+a_0^3)/(4h^3)$.
* $.043871(1+L/h)^3$. Enlarge the intersection to thresholds $0,e_+,f_+$, replacing both negative upper thresholds and the first threshold by zero wherever needed. By Section 5.2 the new vertex has squared distance $3(e_+^2+f_+^2+(e_++f_+)^2)/4$. Take $L$ as the upward-rounded square root. The enlarged region in the ball lies within a cone of solid fraction $\omega<.043871$ and radius $L+h$ about its new apex.

* An additional bound applies if $\max(x,y,z)+t\le0$ for $x=-a_0,y=e,z=f,t=x+y+z$. Take the common vertex $P$ of these three upper planes. Its squared length is $3(x^2+y^2+z^2+t^2)/4$. By the inverse Gram matrix its coefficients in the outward normal basis are $3(x+t)/4,3(y+t)/4,3(z+t)/4$. Each is nonpositive. For any point $X$ satisfying the three inequalities the dot products of $X-P$ with these normals are nonpositive. Hence $P\cdot(X-P)\ge0$ and $|X-P|^2\le h^2-|P|^2$ inside the ball. The intersection is contained in the cone about $P$ truncated at radius $\sqrt{\max(0,h^2-|P|^2)}$. Use $.043871$ times the cube of the ratio of that radius to $h$. In integer length units, double the radius before taking the integer square root plus one and divide by $2h$ before cubing.

Each bound is evaluated independently. In particular the first term of the inclusion-exclusion formula must be the two-plane bound $B(-a_0,e)$, even if a cone gives a smaller bound on the three-plane volume. The code keeps this value in `pair`. It rounds each volume bound upward in units of $1/W$, including rounding the subtracted cap downward. For zero thresholds the exact volume fraction is $\omega$ at every radius. The program checks the return value against the upper enclosure of $\omega$ in all three cases.

In test II any vertex within $1.44$ must be the common vertex of these three planes since the remaining face has threshold greater than $H$. Clipping a positive threshold down to $H$ cannot hide a near vertex because $H>1.44$. Test the extra $.005$ unless Section 5.2 gives a lower bound on squared vertex distance strictly greater than $1.44^2$. Also test the additional $.0105$ unless this lower bound exceeds $.76^2$. Use the separate minimum squares over the intervals for $a,b,c$ and $b+c-a$. In test I give the $.0065$ discount only for $d\le .110$ and $b\ge .215$, where $d$ is the upper endpoint of the interval for $a$ and $b$ is the lower bound for the second threshold after tightening. The last two thresholds are also at least $.215$. If none of the volume estimates proves (6) with the applicable bonus, bisect a longest side of the original box. The verifier visits 18,398 and 9,848 boxes respectively. All subdivisions in Sections 5.3 and 5.4 use closed intervals and reject unresolved cases at the grid limit.

### 5.5. Surviving length

Throughout Section 5.5 take all parameters from test I. The shifted vertex's own tetrahedron supplies no affected edge, as $M>1+D$ and nonincident edges are at physical distance at least $\sqrt3/2$ from the vertex. The three incident halfspaces have equal thresholds $D/3$. The opposite face cannot cut any sphere in the test since $(H+D)r<.816$. Use $v_0$ for a lower bound on the owner's weighted sum of sphere fractions and $v_1,v_s$ for upper bounds on its volume fractions at $h,h_s$.

For $v_0$, round the three equal thresholds down on the $1/C$ grid. Use Section 5.2 on each of the four spheres and add with the test I coefficients. For $v_1$, round the thresholds **up** to the same grid and call the result $d_0$. This enlargement of the three-plane region contains the center, so its occupied sphere fraction $f(R)$ is nonincreasing in radius by convexity. With $P_R$ the two-plane fraction at thresholds $(-d_0,-d_0)$ on a sphere of radius $R$, we have
$$
 f(R)=
 \begin{cases}
 1 & 0\le R\le d_0,\\
 3P_R-1/2+3d_0/(2R)&d_0<R<3d_0,\\
 3P_R/2-1/4+d_0/R & R\ge 3d_0.
 \end{cases}
$$
The middle line follows by inclusion-exclusion. The three excluded caps cannot all meet before $3d_0$ since their normal sum has length one. Each pair intersects in a region of fraction $P_R$. In the last line the common vertex is inside or on the sphere, so use (7) and complementation of the pair. Normalize each negative threshold by $R$ and round it upward, then add 200 units to the surface evaluation and divide by $2(\mathrm{PI}-1)$ for an upper bound on $P_R$.

Partition the radius interval from zero to $h$ and separately from zero to $h_s$ into $n=5000$ equal steps. Use the upper bound at the inner endpoint $jh/n$ or $jh_s/n$ of each shell with weight $((j+1)^3-j^3)/n^3$. This gives $v_1<.116260$ and $v_s<.399839$. For test I the sum of the four sphere coefficients is $7.1122$. By Section 5.1 we add $.0065$ at most once per shifted vertex. The net cost $A_0/g$ defined below is less than $4.859172$.

The solid angle of the unshifted vertex is $4\pi\omega$. We will also use the following elementary area estimate for test II. A ray of length $l$ reaching a sphere element $dS$ in direction $U$ subtends solid angle $(U\cdot\nu)dS/l^2$ at the vertex, with outward sphere normal $\nu$. Thus a cone from a vertex at distance at most $d$ inside a sphere of radius $T\rho_*$, uncut by the opposite face, occupies a fraction at least $\omega(1-d/(T\rho_*))^2$ by $U\cdot\nu\le1$ and $l\ge T\rho_*-d$.

Let $U_j(v)$ be the fraction of the ball of physical radius $hr_j$ about the shifted vertex that is empty. Define $U_{s,j}(v)$ similarly using $h_s r_j$. Write $B_j(v)=\lambda U_j(v)+\lambda_s U_{s,j}(v)$. Summing (6) over other bodies, using the disjointness of their areas and volumes up to null sets, bounds the total physical length deleted by this vertex by

$$
 \frac{2r_j}{g}\big(A_0+B_j(v)\big),
 \qquad A_0=7.1122+.0065-v_0-\lambda(1-v_1)-\lambda_s(1-v_s).
$$

Even allowing repeated deletions, with $4N$ vertices the surviving length is at least

$$
 N\ell_j-\frac{2r_j}{g}\sum_v B_j(v),\qquad
 \ell_j=6(1-2m_j)+3\big(b_*-\max(a_*,2r_j)\big)_+-8r_j A_0/g.
$$

Here surviving length is weighted by $\eta$. The factor three is twelve ends per body times $1/4$. The deleted weighted length is bounded by the full ordinary length deleted after the $2r_j$ trim because $\eta\le1$. Each surviving point $x$ has a centered wedge in radius $R_j$, since both other planes of its tetrahedron are at distance at least $\sqrt{2/3}\,m_j>R_j$. All shifted vertices are farther than $r_j$ and $4R_j<.816$, so (3) applies.

The surviving sets are nested decreasing. The exclusion balls grow at speed one with $r_j$ while their centers move at speed $D<1$, and trims are nondecreasing. On the union of surviving sets choose the largest surviving index $J(x)$. Write $\Delta_j=R_j^3-R_{j-1}^3$ with $R_0=0$ and $S_0=\sum_j\ell_j\Delta_j$. Telescoping gives

$$
 \int \eta(x) R_{J(x)}^3\,dx\ge NS_0-\frac{2}{g}\sum_{v,j}r_j\Delta_j B_j(v). \tag{8}
$$

where $dx$ is edge length. Each increment is counted on precisely the survivors of that level.

The sum $S_0$ has an exact short evaluation. Put $d=50000000$ and $n=4050000$. Up to and including $i=\lfloor m_*d/2\rfloor=3151341$, the main expression $\ell_j$ without the band term has the form $a-bj$ with $a=6-12m_*$ and $b=8A_0/(gd)$. Above that index take $a=6$ and add $24/d$ to $b$. On either range use
$$
 P_{a,b}(u)=au^3-b\left(u^4-\left(\frac{u(u-1)}{2}\right)^2\right).
$$
Indeed $P_{a,b}(j)-P_{a,b}(j-1)=(a-bj)(j^3-(j-1)^3)$ by expansion. Sum from $1$ to $i$ and from $i+1$ to $n$ separately and multiply by $(\sigma/d)^3$. Since $\ell_j$ decreases and $\ell_n>0$, every term is positive. For the extra term put $i_a=\lfloor a_*d/2\rfloor$ and $i_b=\lfloor b_*d/2\rfloor$. The band adds
$$
 (\sigma/d)^3\left[3(b_*-a_*)i_a^3+
 P_{3b_*,6/d}(i_b)-P_{3b_*,6/d}(i_a)\right].
$$
This splits off the constant length up to $i_a$ followed by linear decrease through $i_b$. The checker obtains $S_0>.0006607600$. This is a finite sum and needs no limiting approximation.

#### A second deletion test using the physical trim

For a shifted vertex take **test IA**, a second instance of test I. Keep the center, units and both volume radii. Use ordinary edge length after trimming $M'=2.25$ in local units, $H'=2.60$, $g=1$, $\lambda'=2.16$ and $\lambda'_s=.165$. Use **zero** broad-face allowance. The weighted sphere fraction is
$$
 F^{\rm IA}=.1394F_{.13}+.5397F_{.70}+.7991F_{1.77}
       +1.4343F_{2.12}+3.8972F_{2.40}+.5589F_{2.60}.
$$
With $w'$ the new ordinary length, the checker verifies
$$
 F^{\rm IA}\ge 2.16V+.165V_s+w'/2 .
$$
The same proof as Sections 5.2 through 5.4 applies. Here are the dependencies on scale.

* In the edge test, $M'>2$ still leaves only one eligible edge, and $.816 M'-1>D/3$. The estimate $2(H'+1)r_*<.816$ still excludes one of the end planes. In the nonedge test $3H'r_*<.816$ still excludes the largest threshold. These checks refer to the **largest** test sphere. Only the presence of the edge, the geometry of the wedge and the largest sphere determine which plane may be ignored. The volume bounds still use both radii $.75$ and $.25$.
* Evaluate the retained halfspaces separately for each sphere using Section 5.2. There is no requirement that the smallest sphere contain the volume balls. If the first threshold is at most minus the sphere radius the area is zero. Even the smallest radius $.13$ is greater than $D/3$, so the owner's three positive rounded-down thresholds are strictly below every test radius. Use the outside-vertex formula for any sphere missing the common vertex. The opposite plane of the owner is absent since $(H'+D)r_*<.816$.

Use $v'_0$ for the lower owner sum for these six spheres. With the same $v_1,v_s$ as before, the length deleted in this new ordinary test at a shifted vertex is bounded by
$$
 2r_j(A_1+\lambda' U_j(v)+\lambda'_s U_{s,j}(v)),\qquad
 A_1=\sum_R a'_R-v'_0-\lambda'(1-v_1)-\lambda'_s(1-v_s)<4.843142 ,
$$
where $a'_R$ are the displayed six coefficients. The calculation checks $0<A_1<A_0$.

Put $d=50000000$, $i_0=\lfloor a_*d/M'\rfloor=1627359$ and $i_1=\lfloor m_*d/M'\rfloor=2801192$. Use mixing fractions
$$
 z_j=1\ (j\le i_0),\quad z_j=3/4\ (i_0<j\le i_1),\quad z_j=0\ (j>i_1).
$$
Write $I,I'$ for the two ordinary deletion indicators for a fixed vertex at this level. The actual weighted deletion is at most $(1-z_j)I+z_j I'$ pointwise on every edge. At the first levels the longer trim still includes every positive-weight point of the original deletion. At the middle levels the longer trim still includes the entire deleted main interval. A band point can contribute at most $1/4$, covered by the ordinary test I alone with coefficient $1/4$. At the last levels use test I alone. The two tests share the same vertex ball. This comparison changes only the bound on deleted length. The actual surviving sets and their order by inclusion are unchanged.

Consequently in (8) we may increase $S_0$ by
$$
 8(A_0-A_1)\sum_{j=1}^n z_j r_j\Delta_j
  =2(A_0-A_1)\frac{(\sigma/d)^3}{d}
   \big(M_1(i_0)+3M_1(i_1)\big),\qquad
 M_1(k)=k^4-(k(k-1)/2)^2 ,
$$
since $M_1(j)-M_1(j-1)=j(j^3-(j-1)^3)$. The factor 8 comes from the four vertices and the diameter factor 2 in each deletion estimate. In return use
$B'_j(v)=2.16U_j(v)+.165U_{s,j}(v)$ in place of $B_j(v)$ at **every** level. These coefficients dominate both tests, because the void fractions are nonnegative. From here on $S_0$ includes the increase and (8) uses $B'_j$. The increased sum exceeds $.00066121$.

### 5.6. Sharing the cost of overlapping measurements

Let $\mathcal V$ be the complement of the finite union of the closed bodies and write $B(y,r)$ for the open ball. Set $\rho=\rho_*$, $\lambda_2=.303$, $h_2=.80$, $G=.191$. For a void point $y$ put
$$
 U(y)=\frac{|B(y,h_2\rho)\cap\mathcal V|}{(4\pi/3)(h_2\rho)^3}.
$$
Do not confuse this with $U_j(v)$ at the shifted vertices. Write $l(y)$ for the $\eta$-weighted length of the edge points $x$ with $|x-y|\le\min(\rho,\kappa s,\kappa(1-s))$, where $s$ is the physical coordinate on the unit edge. Include points that fail the shifted vertex test. Every ball that contributes at $y$ meets these restrictions. Call a vertex active at $y$ if at any level its ball defining $U_j(v)$ contains $y$. Each such vertex is within $d=(.75+D)r_*$ of $y$. Since $2d<1$ the $k(y)$ active vertices belong to different bodies. Among these vertices let $k_s(y)$ count those for which a ball defining $U_{s,j}(v)$ contains $y$. Their distance to $y$ is at most $d_s=(.25+D)r_*=.75\rho$.

Apply test II to all bodies at $y$. Each active vertex's body gives at least $.005$ **in addition** to the right-hand side of (6). If it supplies positive length, that edge must be incident to the vertex by $d+\rho<.816$. The vertex distance is at most $d<1.44\rho$, so Section 5.3 supplies the extra term. If the length vanishes but the volume contribution is positive, Section 5.4 supplies it. If both vanish, use the vertex cone estimate of Section 5.5 for spheres containing the vertex. The opposite face does not cut them since $d+2.68\rho<.816$. The positive part in the next bound drops spheres that do not contain the vertex. With the coefficients $(R,a)$ from test II this gives
$$
 F\ge\omega\sum_{(R,a)}a\max\{0,1-d/(R\rho)\}^2>.005 .
$$
For one of the $k_s(y)$ closer vertices no positive length from its body is possible by Section 5.3. If $V>0$, Section 5.4 gives the total bonus $.0155$. If $V=0$, the same cone bound with $d_s$ in place of $d$ gives more than $.0155$. Each close vertex thus supplies $.0105$ over the initial $.005$ already counted.

The coefficients sum to $1+\lambda_2$. The sphere fractions at any one radius sum to at most one and the ball fractions sum to $1-U(y)$. Thus
$$
 l(y)\le L(1+\lambda_2 U(y)-.005k(y)-.0105k_s(y)),\qquad L=2\rho/G. \tag{9}
$$

For each surviving edge point $x$ set $R_x=R_{J(x)}$. Its local inequality (3) guarantees a void volume of $a_x=(4\pi/3)\varepsilon R_x^3$ inside $B(x,tR_x)$. Count exactly this amount, using a constant fraction of the available void:
$$
 c_x(y)=\frac{a_x\,{\bf 1}_{B(x,tR_x)}(y)}{|\mathcal V\cap B(x,tR_x)|},
 \qquad C(y)=\int \eta(x)c_x(y)\,dx\quad (y\in\mathcal V).
$$
Here and below $dx$ denotes the edge length measure on surviving points with their body labels. We have $0\le c_x\le1$, $\int_{\mathcal V}c_x=a_x$ and $C(y)\le l(y)$. The selected radii are measurable since there are finitely many levels. The numerators and denominators defining the weights are measurable by the ball inequalities and integration.

Let $\Omega$ be the void within distance $r'=(1+h_2)\rho$ of the bodies. It contains the supports of $C$ and $k$, since $r'>R_*$ and $.75<\sigma$. Multiplying (8) by $(4\pi/3)\varepsilon$ and exchanging integrals gives
$$
 N S_0(4\pi/3)\varepsilon\ \le\ \int_\Omega(C(y)+P_0 k(y)+P_s k_s(y))\,dy ,
$$
with $(\lambda,\lambda_s,g)=(2.16,.165,1.000)$ from the larger rates in test IA and
$$
 P_0=\varepsilon\frac{2\lambda}{g}(\sigma/.75)^3\,3r_* <
 \frac{.005 L}{1+\lambda_2},\qquad
 P_s=\varepsilon\frac{2\lambda_s}{g}(\sigma/.25)^3\,3r_* <
 \frac{.0105 L}{1+\lambda_2}.
$$
Indeed the first volume term for each active vertex contributes at most $\varepsilon(2\lambda/g)\sum_j r_j\Delta_j/(.75r_j)^3$ by the normalization of $U_j(v)$. The ball-volume factor cancels. Use $r_j^3-r_{j-1}^3\le3r_j^2(r_j-r_{j-1})$ to get the displayed bound. The second term contributes only for the $k_s$ vertices. Replacing $\lambda,.75$ by $\lambda_s,.25$ gives the second bound.

By (9) and $0\le U\le1$ we have the pointwise inequality
$$
 \frac{C(y)}{1+\lambda_2 U(y)}+P_0 k(y)+P_s k_s(y)\le L .
$$
Replacing the first term by $C(y)$ costs at most $\lambda_2 U(y)C(y)$. The next two sections control its integral. The small factor $\varepsilon$ in that control comes from counting precisely $a_x$ for every $x$.

### 5.7. Test III on an enlarged ball

Fix an arbitrary void point $z$. Use units $r'=1.80\rho$ and a test sphere of radius $H=1.70$ about $z$. With the main interval counted at unit weight and the extra band at $.055$, let $w'_i$ be the weighted length of body $i$ in $B(z,r')$ divided by $r'$. Write $S_i$ for its fraction of the test sphere. The trims $m_*,a_*$ are at least $1.1666r',.67r'$ respectively.

Use **the same point** $z$ in test II, with that test's original units $\rho$. Define $D_i\ge0$ to be the left side minus the right side of the single-body bound in Section 5.6, including both vertex bonuses. In Section 5.9 use instead the smaller remainder in (11), after the second measurement and its bonus as well. We verify for every body
$$
 S_i\ge .153\, w'_i/2 \qquad\text{or}\qquad D_i\ge .00063\, w'_i/2 .
$$
Thus we may sum $w'_i/2\le S_i/.153+D_i/.00063$ over all bodies. Only the first term uses the sphere of radius $H$. The second term will cancel against a remainder already available at $z$.

As in Section 5.4, $3Hr'<.816$ implies the largest threshold exceeds $H$. Its plane cannot be incident to any edge meeting the unit ball. Write the other three sorted thresholds as $x\le y\le u$, clipping $u$ above at $H$. We need only $-1\le x\le0$ and $y\le1$, as any contributing point is in the body within the unit ball and two incident planes intersect that ball. Any of the three pairs among these remaining planes may contribute an edge. The edges can be counted together even when they come from a single vertex.

Take any ordered pair of thresholds $p,q$ with remaining threshold $s$. For its edge to contribute we need $q<1$ and $b^2=1-p^2-(p+3q)^2/8>0$. If $s<H$, the distance coordinate along the line from the endpoint on the third plane to the perpendicular foot of the test center is
$$
 Z=\sqrt{3/2}\,(s+(p+q)/2).
$$
This is the same identity as in Section 5.3 and holds also for two positive thresholds. For a trim $m$ write $L_m=\max\{0,\min(2b,Z+b-m)\}$. This bounds the length after that trim, ignoring the far end. When $s$ may have been clipped use $2b$ instead. The total weighted length from this edge is at most
$$
 .945L_{1.1666}+.055L_{.67}.
$$
Indeed the second trim includes both the main interval and the band. Only the main interval needs the remaining $.945$. Enlarging the intervals between them does no harm.

The checker covers $[-1,0]\times[-1,1]\times[-1,H]$ by closed boxes, enforces the ordering and takes lower endpoints for the sphere fraction of Section 5.2. For each of the three pairs use separate minima of the squared terms in $b^2$'s subtractions, round $b$ up by integer square root plus one unit, and use the upper endpoints for $Z$ with factor $1.225>\sqrt{3/2}$ for a nonnegative upper argument and $1.224<\sqrt{3/2}$ for a negative one. Round the extra $.055$ times the difference of the two computed length bounds up to a grid unit. Sum these three length bounds.

#### Using the remainder of test II

The second option is tested only if the lower bound on the third margin $u$ is at least $.80$. Both this plane and the omitted plane then have margins at least $1.44$ in units of $\rho$. Every vertex lies on at least one of them. This excludes all bonuses, since the largest relevant distance is less than $1.44\rho$. Only the edge formed by the first two planes can contribute to either test II length. Clipping $u$ at $H$ does not affect test II because $1.8 H>2.68$.

In units of $\rho$ round the lower endpoints of the three margins down to $x_0,y_0,u_0$ and the upper endpoints up to $x_1,y_1,u_1$ on the $1/C$ grid. With $x_1\le0$, use the squared distance bound
$$
 r_0^2=x_1^2+\max(0,x_0+3y_0,-x_1-3y_1)^2/8
$$
rounded down on the $1/C^2$ grid. Only use this option if $r_0^2\ge .25^2$. This excludes any positive length for the small measurement in Section 5.9, including at tangency. The full chord of the first measurement is at most $2b_0$ with $b_0=\sqrt{\max(0,1-r_0^2)}$, rounded up. Use zero for $r_0^2\ge1$. In particular this estimate requires no trim or endpoint assumptions.

Evaluate $F$ from below at the lower margins and $V$ from above at the upper margins as in Sections 5.2 to 5.4. Subtract $.303 V+.191 b_0$ from $F$ to get a lower bound on either version of $D_i$. In the program **slack** is this lower bound in units $1/(10000 W)$, where $W=10^7$. With **w** the upper bound on $C w'_i$, the comparison is $20 C\cdot\mathrm{slack}\ge63 W\cdot\mathrm{w}$. A box is accepted if either comparison passes. Otherwise bisect a longest side. The calculation visits 46,090 nonempty candidate boxes and uses the second option on 6,409 of them.

### 5.8. Integrating the error and passing to density

For $C(y)>0$, the entire void portion of $B(y,h_2\rho)$ is within $\Omega$. Interchange nonnegative integrals to get
$$
 \int_\Omega U(y)C(y)\,dy
 =\frac{1}{(4\pi/3)(h_2\rho)^3}
 \int_\Omega\left(\int_{\mathcal V\cap B(z,h_2\rho)} C(y)\,dy\right) dz .
$$
For each fixed $z$, an edge center $x$ contributing to the inner integral must satisfy $|x-z|<tR_x+h_2\rho\le r'$. The integral of its contribution over any subset of the void is at most $\eta(x)a_x$. In units of $(4\pi/3)\varepsilon R_*^3$ this is at most one on the main interval. On the band the $2r_j$ trim guarantees
$$
 \eta(x)(R_x/R_*)^3\le \tfrac14(b_* /(2r_*))^3 < .055 .
$$
Let $\mathcal D(z)=\sum_i D_i(z)$ for the remainders defined in Section 5.7. This sum is measurable because the fractions, lengths and indicators are measurable. In (9) we discarded $\mathcal D(y)$ from the right side inside the parentheses. Retaining it gives
$$
 C(y)+P_0 k(y)+P_s k_s(y)+\frac{L}{1+\lambda_2}\mathcal D(y)
 \le L+\lambda_2 U(y)C(y).
$$
Here $1+\lambda_2 U\le 1+\lambda_2$ and each remainder is nonnegative. Let
$$
 K=\lambda_2\frac{\varepsilon}{(t h_2)^3}\,2r',\qquad E=K/.153.
$$
After multiplication by $\lambda_2$ and division by $(4\pi/3)(h_2\rho)^3$, the inner integral at $z$ is bounded above by
$$
 K\sum_i w'_i(z)/2 \ \le\ E + K \mathcal D(z)/.00063
 \ \le\ E + L \mathcal D(z)/(1+\lambda_2).
$$
The first inequality uses $\sum_i S_i\le1$, the second uses $(1+\lambda_2)K/L<.00063$. Upon integration over the same $\Omega$, the $\mathcal D$ terms cancel. This proves
$$
 N S_0(4\pi/3)\varepsilon\ \le\ (L+E)|\Omega|.
$$
In particular $E/L<.00315$. The argument allows void to be highly clustered. There is no independence or uniformity assumption about the positions of the gaps.

Dividing by occupied volume $N\sqrt2/12$ gives a lower bound $\beta$ on the void-to-occupied ratio, using outward rounding in the program. The resulting empty fraction $\beta/(1+\beta)$ is greater than $1/17210$.

For an infinite packing take the finite subfamily meeting a ball of radius $A$. Finiteness follows from positive volume and bounded diameter. Its whole volume and all the void charged for this subfamily lie inside radius $A+1+r'$. Only emptiness relative to the finite subfamily is needed for this comparison. Thus the original occupied volume inside radius $A$ is at most the enlarged ball's volume divided by $1+\beta$. The enlargement factor tends to 1 uniformly in the center. The same argument works for cubes. Taking the upper limit and supremum gives the claimed upper bound.

### 5.9. A second measurement on the same edges

The preceding argument leaves part of the sphere budget unused very near an edge. We use it at a smaller scale. Both sets of measurements are made in the original packing. They may overlap even on the same edge. The bound below on their **sum** is what permits their simultaneous use.

Use $n_2=1012500$, exactly a quarter of the original number of levels. Keep the same $r_j,R_j,t,\sigma,D,\Delta_j$. Set
$$
 p=\rho/4=t R_{n_2},\qquad c=9/4,\qquad
 \kappa_2=t\sigma/c=580/1761.
$$
In this section $c$ is the new endpoint trim multiplier. For each labeled edge coordinate $s$ (physical length) take $a=\min(s,1-s)/\rho$. The new weight $\xi(s)$ is $.0137$ up to $a=2.54$, $.0040$ for $2.54<a\le3.49$ and $.0019$ beyond that. At level $j\le n_2$ apply the trim $c r_j$ at both ends and delete the same shifted vertex balls of radius $r_j$ as in Section 5.5. Use test IA on the entire deletion, and multiply its length estimate by $\xi_{\max}=.0137$. Before any deletion the total weighted length per body after trimming is
$$
 B_j=\frac{6(19)+12\rho(97\cdot2.54+21\cdot3.49)}{10000}-12 c r_j\xi_{\max}.
$$
This follows by adding the two increases in weight above the central rate. The trim never reaches the first change of weight.

The surviving sets for this second family are nested. On each edge take the last surviving radius for this family and form $C_2$ just as for $C$ in Section 5.6, now with $\xi$ instead of $\eta$. The local theorem (3) applies for the same reasons. Let $k_2$ count vertices which can contribute either vertex correction for this family at any of these levels. Each such vertex is within $(D+.75)r_{n_2}<.45\rho$. Denote by $P_0,P_s$ the final larger rates in Section 5.6, so the same calculation over a quarter as many levels gives
$$
\begin{aligned}
 S_2 &= \sum_{j=1}^{n_2} (B_j-8\xi_{\max} A_1 r_j)\Delta_j,\\
 N(4\pi/3)\varepsilon S_2
 &\le \int_\Omega (C_2+\xi_{\max}(P_0+P_s)k_2/4).
\end{aligned} \tag{10}
$$
Both errors have been charged at their maxima. The affine sum uses the same closed formula as in Section 5.5, with $n_2$ terms. No factor in the geometric ball radius has been changed for a fixed index.

#### Combined bound for a single tetrahedron

Work in units of $\rho$ about a void point. The main eligible length $w$ is the body's contribution to $l/\rho$ in Section 5.6. Define $w_2$ similarly with weight $\xi$, replacing the physical eligibility radii by $\min(p,\kappa_2 s,\kappa_2(1-s))$. For this body let $i,i_s,i_2$ be the indicators for $k,k_s,k_2$. The strengthened version of test II is
$$
 F\ \ge\ .303 V+.191 w/2+\frac{w_2}{2(p/\rho)}
               +.005 i+.0105 i_s+.001 i_2 . \tag{11}
$$
Only $w_2>0$ or $i_2=1$ needs a new check.

If $i_2=1$ and $w_2=0$, then $w=0$ by the lower limit $(1-\kappa)1.22>.45$ on vertex distance for an eligible point on an incident edge, and the distance to nonincident edges. The three inward plane margins at the close vertex are in $[-.45,.45]$. Their squared sum plus the square of their sum, multiplied by $3/4$, is the squared distance to that vertex by the inverse Gram matrix of Section 4.1. The opposite face is irrelevant since $.45+2.68$ in local units is less than an altitude. Function **corner_layer** sorts the three margins, takes the smallest nonpositive, rejects boxes by this squared distance and checks $F\ge.303V+.0165$ with the sphere and volume rules of Sections 5.2 to 5.4.

Now suppose $w_2>0$. The void point is at most $.25$ from a contributing edge line, in the same local units. No other edge can contribute either length. For an adjacent edge, a candidate center at distance $b$ from the common endpoint has distance at least $(\sqrt3/2)b$ from the first line. A main contribution requires $b\ge1.22$ and radius at most $\kappa b$, impossible since $(.866-.371)1.22>.25$. Two new contributions would require the direction of the void point from the common vertex to be within $\arcsin\kappa_2<30^\circ$ of both edges. Opposite edges are farther apart than $1.25\rho$ in physical units.

Let $z$ be the projected coordinate along the line from the nearer endpoint. The projection is between the two endpoints since each new radius is less than the distance of the center to either endpoint. Let $x\le y$ be the inward margins at the two incident planes and $d_\perp$ the distance to the line. The near and far end margins are
$$
 q=\sqrt{2/3}\,z-(x+y)/2,\qquad
 q'=\sqrt{2/3}\,(1/\rho-z)-(x+y)/2,\qquad
 d_\perp^2=x^2+(x+3y)^2/8 .
$$
These follow by projection on the incident normals and the edge direction. In particular $q'$ exceeds $2.68$. A new contributing coordinate $b$ must satisfy $(b-z)^2+d_\perp^2\le\kappa_2^2 b^2$. Completing the square gives $8d_\perp^2\le z^2$ since $9\kappa_2^2<1$. Thus $q>0$ and $x\le0$ by the void condition.

For $z\ge3.8$ one can check $z=3.8$ alone. Both end faces miss all test spheres and the volume ball. There is no vertex cost. The full main chord has weight one and the full new chord has constant weight $.0019$, as their points are at least $2.8$ and $3.55$ respectively from either end. These distances make the radius restrictions redundant.

The **second_layer** computation covers $-.25\le x\le0$, $x\le y\le .25$, $0\le z\le3.8$. For a box with lower corner $(x,y,z)$ and upper corner $(X,Y,Z)$, a lower bound on $d_\perp^2$ is
$$
 r_0^2=X^2+\max(0,x+3y,-X-3Y)^2/8 .
$$
Round down on the integer grid. Reject when this exceeds $.25^2$ or $Z^2/8$. For either pair $(r,k)=(1,\kappa),(.25,\kappa_2)$ intersect the intervals
$$
 [z-b,Z+b]\quad\text{and}\quad
 [(z-m)/(1-k^2),(Z+m)/(1-k^2)],\qquad
 b=\sqrt{r^2-r_0^2},\quad m=\sqrt{k^2 Z^2-(1-k^2)r_0^2}.
$$
The second interval follows by completing the square again. Negative radicand means no contribution. Round roots and endpoints outwards. The main length is bounded by its intersection lengths with $[2.10,\infty)$ and $[1.22,1.59]$ at the previous weights, capped by $2b$. The small length is bounded by intersections with its three ranges, capped by $2b$ times the largest rate possible in those ranges. The limit 10 in the code is beyond the end of every small interval considered. The opposite end cannot affect the rates since $4.8\rho<1/2$.

Take lower margins for $F$ and upper margins for $V$. Bound $\sqrt{2/3}$ between $.81649658$ and $.81649659$. The smallest incident margin is nonpositive, and **volume_cost** uses the bound with its sign reversed as the first argument. Include the three vertex bonuses when $z^2+r_0^2$ is at most the square of $1.43,.75,.45$ respectively, since $(D+.75)r_*<1.43\rho$. No other vertex can be this close. The code uses the same units as before, multiplying (11) by $10000 W$ with $W=10^7$ the integer precision of the fraction bounds. A box that does not pass is split, with no acceptance by sampling or depth cutoff.

#### Paying for both measurements

Since $C_2\le\rho\sum w_2$, retain the remainders $D_i$ now defined using (11). Summing gives
$$
 C/L+C_2/(2p)+.005k+.0105k_s+.001k_2+\mathcal D\le 1+\lambda_2 U .
$$
Set $J=L/(2p(1+\lambda_2))$. The main vertex terms have already been priced in Section 5.6. The new ones satisfy
$$
 J\xi_{\max}(P_0+P_s)/4 < .001 L/(1+\lambda_2).
$$
Divide the combined pointwise bound by $1+\lambda_2 U$ and weaken the terms after $C/L$ by using $1+\lambda_2$ in their denominators. Then use $C-C/(1+\lambda_2 U)\le\lambda_2 U C$. This gives
$$
 C+P_0 k+P_s k_s+J(C_2+\xi_{\max}(P_0+P_s)k_2/4)+\frac{L\mathcal D}{1+\lambda_2}\le L+\lambda_2 U C .
$$
The integrated error in Section 5.8 still involves only the first measurement. The second option in Section 5.7 excludes all positive lengths for the small measurement and all bonuses. On those boxes the remainder is unchanged. On other boxes it suffices that (11) holds. Thus the cancellation in Section 5.8 still applies. Combining (10) with the first bound now gives
$$
 N (4\pi/3)\varepsilon(S_0+J S_2)\le(L+E)|\Omega| ,
$$
where $S_0$ includes the improvement from test IA. The second family lies in the same neighborhood $\Omega$. Use the same infinite-packing limit as in Section 5.8. With this larger numerator the certified lower bound on empty fraction exceeds $1/17166$.

### 5.10. Some central triangles must lack a partner

This part uses the same finite family of $N$ tetrahedra. We can assume strictly positive distances between them. For a general finite family dilate the centers alone about the origin by $1+\delta$, with $\delta>0$, leaving each body unchanged relative to its center. Every separating projection gap strictly increases, since the two support distances from the centers add to a positive number. For the last density comparison take $\delta$ tending to zero. All estimates are independent of the separation.

Put $u=.066$. On any face $F$ of any body let $F_u$ consist of points at planar distance at least $u$ from all three sides. A face succeeds if an actual face $G$ of another body projects orthogonally onto a region containing $F_u$, its outward normal is within $.00001$ radians of the negative of the outward normal of $F$, and over $F_u$ the height of $G$ in the outward direction of $F$ lies in $[0,.000011]$. There is no requirement that this region be unobstructed. Choose one such $G$ on each successful face, making a directed link.

We first prove that at least $2N/5$ of the $4N$ faces fail. Failure will be priced separately in Section 5.11.

#### Geometry of a link

Let $n,n'$ be the two outward normals and $\alpha$ the angle between $n$ and $-n'$. Reflect in the plane of equality of the signed outward distances to the two planes. Write $B$ for this reflection. It carries the plane of $G$ onto the plane of $F$, and $n'$ onto $n$. Compared with orthogonal projection onto $F$, a point at height $h$ moves tangentially by $|h|\tan(\alpha/2)$ under this reflection. Thus the coplanar triangle $B(G)$ contains $F_u$ up to an error of $10^{-8}$, meaning every point of $F_u$ is within this distance of $B(G)$. Put $d$ equal to the distance between the centroids of $F$ and $B(G)$. Put $\gamma\in[0,\pi/3]$ equal to the smallest absolute spin of a planar rotation aligning the centered triangles.

The common inradius of the two faces is $a=1/\sqrt{12}$. In any of the three outward side normals of $B(G)$ the support of the centered inset of $F$ is
$$
 (a-u)(\cos\gamma+\sqrt3\sin\gamma).
$$
Indeed the nearest of the three vertex directions makes angle $\pi/3-\gamma$ with the normal, and the inset circumradius is $2(a-u)$. In particular each side normal has dot product with the vector from the second centroid to the first at most
$$
 T=a+10^{-8}-(a-u)(\cos\gamma+\sqrt3\sin\gamma).
$$
Thus $T\ge0$ by summing, and $d\le 2T\le 2(u+10^{-8})$. The centroids of the actual faces are less than $.133$ apart. For the latter assertion the plane of $G$ is within $.000011$ in height over the centroid of $F$ and has slope at most $.000011$. The height of the centroid of $G$ therefore has absolute value below $.00003$ using the unit diameter. Its distance to the reflected image is bounded by $.00003/\cos(\alpha/2)$.

There is at most one linked neighbor at any face, counting links in either direction. Indeed, $.001$ outward along its centroid normal gives a point interior to the neighboring body. Relative to the neighboring face it has inward depth between $.0009$ and $.0011$ by the bounds on the angle and the relative heights of the two centroids (in reverse the height bound increases by at most $.133\alpha$). Its projection lies within $.134$ of that centroid. All other inward margins are positive since they are at least $\sqrt{8/9}(a-.134)-.0011$. This common point excludes two neighboring bodies. Two different faces of one neighbor cannot have nearly the same outward normal. Thus each link whose target succeeds is reciprocal, with the very same two faces. At most one nonreciprocal link ends at each failed face.

For a reciprocal link use the reverse containment and apply $B$ to it. We also bound the dot products of the same centroid difference with the negatives of the first triangle's side normals by $T$. The largest angular spacing in the union of the two triples is $\pi/3+\gamma$. Consequently
$$
 d\cos(\pi/6+\gamma/2)\le T,\qquad
 \gamma<.183,\qquad d+.39\gamma<.0763. \tag{12}
$$
For the numerical implications the support factor is increasing up to $\pi/3$. At $.183$ use $\cos x\ge1-x^2/2$ and $\sin x\ge x-x^3/6$ to see $T<0$. For $0\le\gamma\le.183$ these bounds yield $T\le .06600001-.363\gamma$ and $\cos(\pi/6+\gamma/2)\ge.866-.274\gamma$. Substituting $d=.0763-.39\gamma$ already exceeds the bound on $T$. The checker uses $.288675<a<.288676$.

#### Five transitions cannot fit

Use states consisting of an exit face and a chosen edge on it. A transition is allowed only across a reciprocal link. The least spin in (12) gives an unambiguous correspondence after the reflection $B$. Carry the edge across, then choose the other incident face as the new exit. The reverse correspondence is the inverse by reflection, and the new exit and edge recover the entrance. This is a partial injection on $12N$ states.

Suppose five consecutive transitions exist. Compare the actual six bodies to six ideal copies obtained by exact successive reflections, starting at the same body. The ideal copies share an edge and their cross sections are consecutive sectors of angle $\theta=\arccos(1/3)$. Let $X_j$ be the ideal centers, $C_j$ the ideal exit face centroids, and $L_j$ the rigid motions from ideal to actual respecting the carried labels, starting with the identity. In the coordinates of body $j$, the next motion $L_j^{-1}L_{j+1}$ has form
$$
 B S R_F=(B R_F) S ,
$$
where $R_F$ reflects across the exit face and $S$ is the least spin about its centroid normal followed by the slide carrying that face to $B(G)$, preserving normal height. The fourth vertex goes to the prescribed side. The two reflections compose to an isometry with rotation angle $\alpha_j$, moving $C_j$ by at most $.00003$. In fact the distance of $C_j$ to the reflecting plane of $B$ is the absolute signed distance to the plane of $G$ divided by $|n-n'|$.

Compare consecutive images of the *same* point $X_5$. For $k=4-j$ write $\ell_k$ for its distance to the normal line through $C_j$. In the perpendicular section the centers and face centroids have radii $1/\sqrt8$ and $1/\sqrt{12}$, with angular separation $(k+1/2)\theta$. Put $P_k=\cos((k+1/2)\theta)/\sqrt{2/3}$. Then
$$
 P_0=1,\quad P_1=-1/3,\quad P_{k+1}=2P_k/3-P_{k-1},\qquad
 \ell_k=|1-P_k|/\sqrt{12},\quad |X_5-C_j|^2=1/8+1/12-P_k/6.
$$
Thus $|X_5-C_j|<.642$ and we can bound $\ell_k$ in increasing index order by $(0,.385,.642,.428,.029)$. Since $\cos(5\theta)=241/243$, the ideal first and last centers differ by less than $.04537$. Since each reflection fixes the two edge endpoints and swaps the roles of the two free vertices in the next sector, the last ideal body as a set is the first rotated about the common edge by an angle of magnitude below $.13$ modulo a full turn. This does not require that all labels agree.

The distance $D_c$ of the actual terminal and initial centers therefore satisfies
$$
 D_c\le .04537+\sum_{j=0}^4(d_j+\ell_{4-j}\gamma_j+.642\alpha_j+.00003).
$$
Here $S$ moves $X_5$ by at most $d_j+\ell_{4-j}\gamma_j$, and we use the isometry $B R_F$ to compare its images before adding the motion of $X_5$ under $B R_F$ itself. Using (12) and $\Gamma=\sum\gamma_j$ gives both
$$
 D_c<.408+.12,\qquad D_c+.16\Gamma<.408+.16(1.099). \tag{13}
$$
For each coefficient $b=0,.16$ bound $d_j+(\ell_{4-j}+b)\gamma_j$ by $.0763+.183\max(0,\ell_{4-j}+b-.39)$.

If the two bodies are distinct, use a separating unit direction. In each body's frame let $\sigma_i$ be the angle from the support direction (opposite choices for the two bodies) to a nearest outward face normal. Always $\sigma_i\le\theta$. Indeed the convex hull of the four unit normals contains the ball of radius $1/3$ by their pairwise dot products. The support from the center is at least
$$
 r_{\rm in}\cos\sigma_i+a\sin\sigma_i
 \ \ge\ r_{\rm in}+\min(.12,.16\sigma_i),\qquad r_{\rm in}=1/\sqrt{24}.
$$
Use the incircle on that face. For the second inequality use concavity on $[0,.75]$ and $[.75,\theta]$, checking the endpoints with $.204<r_{\rm in}<.205$. After translations the last body is a rotation of the first through an angle at most $.13+5(.00001)+\Gamma$. The angle between any two normals in one body is at most $\pi-\theta$. Thus
$$
 \sigma_1+\sigma_2\ge\theta-.13-.00005-\Gamma>1.099-\Gamma
$$
since $\theta>1.23$. The sum of the two supports cannot exceed $D_c$, contradicting (13).

It remains to exclude return to the *same* physical body. If the entrance on return equals the initial exit, reciprocity makes body 4 equal body 1. This yields a three-step return from body 1. Its returning entrance cannot be its first exit, since that would make bodies 2 and 3 identical across a link. Thus there is a cyclic list of $m=3$ or $5$ exits with each entrance distinct from its exit, including at closure.

Write $n_j$ for the actual outward exit normals in this list. Consecutive dot products are at least $1/3-.00001$ by the entrance normal bound. With $c_m=\cos(2\pi/m)$ and $s=|\sum n_j|$,
$$
 m(1/3-.00001)\le \sum n_j\cdot n_{j+1}\le m c_m+(1-c_m)s^2/m .
$$
Subtract the mean and use the symmetric average of the two cyclic shifts on each coordinate. Its eigenvalues on the vectors of $m$th roots of unity to the powers $k$ are $\cos(2\pi k/m)$, at most $c_m$ off the constant mode. This gives the upper estimate. On the other hand each actual center increment differs from $2r_{\rm in} n_j$ by at most $.0763+.00003+r_{\rm in}(.00001)<.07634$, by (12) and the face centroid and normal bounds. Closure requires $.408s<m(.07634)$. Substitution contradicts the lower bound using $c_3=-1/2$ and $c_5=(\sqrt5-1)/4<.30902$.

This proves the five-transition exclusion. If $M$ faces have reciprocal links there are $3M$ transitions, and $12N-3M$ paths including length-zero paths, with no cycles. Hence $3M\le4(12N-3M)$. With $f$ failed faces, injectivity gives $4N-2f\le M$. Therefore
$$
 f\ge 2N/5. \tag{14}
$$

### 5.11. Paying for a failed face

Section 5.12 uses the accounting through (15), the prism and edge alternatives, and the method of bounding the reserve below. The numerical example (16) through (18) is the [earlier calculation](https://github.com/bjquinn/open-math-agents/blob/f3f42bc480ab960d03a9988c5761368f1b3314dc/evidence/physics/regular-tetrahedra-packing-density-upper-bound/bjquinn-1/run.py). The current verifier checks the stronger replacement in Section 5.12. Only that replacement enters the final endpoint.

We keep two sets of nonnegative remainders in the previous argument. Use units in which the common prefactor $P=(4\pi/3)\varepsilon$ is removed from contributions to $S_0+JS_2$. Write $A_{\rm add}$ for the total added over the finite family.

* For each level $j$, shifted vertex and other body, let $Q_i$ denote the weighted average with weights $1-z_j,z_j$ of the two single-body remainders in tests I and IA. In test I include the allowance of (6). The nonnegative quantity $2r_j Q_i\Delta_j$ may be added. Indeed it reduces the upper bound on deleted length from that shifted vertex before taking the sum over the levels. The mixtures and the larger payments for the two volume errors are unchanged. Only the first family uses this saving.
* At a void point in $\Omega$ write $D_i$ for the remainder in (11) and use $K,E,S_i,w'_i$ from Sections 5.7 and 5.8. Put
$$
 Z_i=\frac{D_i}{1+\lambda_2}+\frac{E}{L}S_i-\frac{K}{L}w'_i/2\ge0 .
$$
The two alternatives in Section 5.7 give the sign. Retaining this term in the cancellation in Section 5.8 allows us to add $(L/P)\int_\Omega\sum_i Z_i$. Indeed $K\sum w'_i/2\le E+L\mathcal D/(1+\lambda_2)-L\sum Z_i$.

Thus the earlier bound becomes
$$
 P\big[N(S_0+J S_2)+A_{\rm add}\big]\le (L+E)|\Omega|. \tag{15}
$$
These are leftover terms in the two inequalities, so no separate volumes of holes have been added together.

#### Reserve near the interior of a face

For body $i$ consider points normally outside a face $F$ at height at most $.279\rho$ with foot at depth at least $.821\rho$ from all its sides. We claim $D_i\ge .0148$ there. The following box check includes the endpoint radius constraint in (11).

Use units $\rho$, let $a_0$ be the height in these units, $m$ the in-plane distance to a nearest side and $z$ the axial coordinate from the closer end of that side. Then $\sqrt3m\le z\le1/(2\rho)$ by the angle bisectors. The four inward margins are
$$
 -a_0,\qquad y=\sqrt{8/9}\,m+a_0/3,\qquad
 q=\sqrt{2/3}\,z-(\sqrt2/3)m+a_0/3,\qquad
 q'=\sqrt{2/3}(1/\rho-z)-(\sqrt2/3)m+a_0/3 .
$$
Here $q\ge y$, and $q'>2.68$ since $m\le1/(\sqrt{12}\rho)<5$. The nearest face vertex is at distance at least $2m$ in these units (the third vertex is no nearer since $\rho(z+\sqrt3 m)\le1$). There are no vertex bonuses.

An edge leaving the plane cannot contribute. At distance $s$ from its endpoint in the face its normal depth is $\sqrt{2/3}s$, greater than either possible measuring radius. For a side of the face, eligibility at a point of coordinate $s$ from an endpoint requires the foot to be within $\kappa s$ of it, where $\kappa=435/1174$. The direction from that endpoint must therefore be within $\arcsin\kappa<30^\circ$ of the side. Applying this at both ends makes that side nearest. There is no small measurement or band contribution since $.821>\max(.25,1.59\kappa)$.

When $m\ge1$ no length contributes and we use $y,q\ge.942$. For smaller $m$, replace $z\ge4$ by 4. Both end margins then exceed 2.68 and the full chord is eligible whenever nonempty, since the available end distances are at least 3. The function **central_boxes** covers
$$
 .821\le m\le1,\qquad\sqrt3 m\le z\le4,\qquad 0\le a_0\le.279 .
$$
Use the margin formulas with outward rounding, lower margins for the sphere cost in (11), upper ones for the ball volume. In a box let $m_0,h_0$ be lower bounds on distance and height and $z_0,z_1$ lower and upper bounds on the axial coordinate. Write
$$
 b^2=1-m_0^2-h_0^2,\qquad
 c^2=\kappa^2z_1^2-(1-\kappa^2)(m_0^2+h_0^2).
$$
If either radicand is negative the length is zero. Otherwise intersect
$$
 [z_0-b,z_1+b],\qquad
 [(z_0-c)/(1-\kappa^2),(z_1+c)/(1-\kappa^2)],\qquad
 [2.10,\infty).
$$
Cap the length by $2b$. This follows as in Section 5.9 by completing the square. The earlier check used 221 candidate boxes, splitting any unresolved box on a longest side.

For $m\ge1$ and for the shifted vertex test below the function **flat_credit** uses a common rule. In the local units of the relevant test, divide the nonnegative depth parameter of the first margin into intervals $[j/1000,(j+1)/1000]$. Use the more negative first margin and the stated lower bounds on the next two for the sphere cost. The fourth is beyond the largest test sphere as its margin is largest and the first is nonpositive. Bound each volume from above by the single cap at the less negative first margin.

For the enlarged length $w'_i$ at most three edges of a body can contribute since $3(1.70)r'<.816$, as in Section 5.7. Their weights are at most one. Consequently throughout this region
$$
 Z_i\ge .0148/1.303-.00145=:Z_*>.0099 ,
$$
using $3K/L<.00145$. Regions for different faces of the **same** body are disjoint because all but one inward margin are strictly positive.

#### The three alternatives

On a failed face $F$ of body $i$ consider the outward normal prism on $F_{u+.05}$ to height $h_0=.0000005$. If the open prism is empty of other bodies, it is in $\Omega$ and the preceding reserve applies. It gives a contribution at least
$$
 \frac{L Z_*}{P}\,h_0\,\frac{\sqrt3}{4}(1-2\sqrt3(u+.05))^2 . \tag{16}
$$

Otherwise there is a point $x$ on an edge of another tetrahedron over $F_u$ at height at most $.0000105$. To see this follow a normal from the base of the prism that meets a body up to height $h_0$ and take the first hit. If it lies on an edge, including a vertex, we are done. At an interior face hit the outward normal of that face has negative component along the ray. Write its plane as a height graph in the direction of the ray. If its slope exceeds $.00001$, proceed along steepest descent in the base plane for at most $.05$. This stays over $F_u$ and reaches zero height, which strict separation forbids on the actual face. Thus the face must end at an edge first. For smaller or equal slope the normal condition of success holds, and on $F_u$ the plane has height at most $h_0+.00001$ by the diameter bound. If the projection covers $F_u$, heights there are positive by separation and continuity, contradicting failure. Otherwise follow a segment to a missing point of $F_u$ until an edge is reached. This proves the assertion.

Choose just one such $x$ for this failed face. Take $r=.0225$, $b=.030$. If a shifted vertex at scale $r$ lies within $r$ of $x$, choose one such vertex. It cannot belong to body $i$, since the distance from $x$ to each of its vertices exceeds $(1+D)r$. At every level $r<r_j\le b$ the corresponding shifted vertex is within $r_j$ of $x$ by nesting. For body $i$ all margins but the one for $F$, in units $r_j$, are at least
$$
 .9428 u/b-1>1.05 .
$$
Its first margin is then negative with magnitude between $D/3>.101$ and $1+.0000105/r<1.001$ by separation from the inscribed ball about the shifted vertex. No edge contributes to either deletion test. Using **flat_credit** with the two margins $1.05$ gives $Q_i>.34$ in both tests. Summing only these levels gives a contribution at least
$$
 2r(.34)\sigma^3(b^3-r^3). \tag{17}
$$
The indices for $r,b$ are 1125000 and 1500000. A given shifted vertex at a given level cannot pay twice from the same body $i$, since again only one of its margins is nonpositive.

Finally, assume every shifted vertex at scale $r$ is farther than $r$ from $x$. The incident edge of its owner provides a centered wedge in radius $\sigma r$. Indeed from either endpoint at axial distance $s$ the squared distance to its shifted vertex is
$$
 s^2+D^2r^2-2s D r\sqrt{2/3}.
$$
By convexity this is below $r^2$ for $0\le s\le1.1r$. Hence $s>1.1r$ from both endpoints and the two remaining planes are farther than $\sigma r$. Since $4\sigma r<.816$, (3) yields at least $P(\sigma r)^3$ void in the ball of radius $t\sigma r$ about $x$. All this void belongs to the region priced by $Z_*$ for $F$. Its orthogonal projection has depth at least $u-t\sigma r>.821\rho$ and its absolute height is at most $.0000105+t\sigma r<.279\rho$. Negative heights in this range are inside body $i$ since its other three margins stay positive. Its void portion lies within the neighborhood defining $\Omega$. Thus this case gives at least
$$
 L Z_* (\sigma r)^3 . \tag{18}
$$
Only one ball or prism per failed face can use the integral of $Z_i$ on that face. Different bodies have distinct summands even when regions overlap. This is why the argument does not require the newly selected balls to be disjoint from the measurements in Section 5.6.

The minimum of (16), (17), (18) is greater than $43800/10^{12}$. Equations (14) and (15) permit increasing $S_0+JS_2$ by $(2/5)(43800/10^{12})$. The resulting empty fraction exceeds $1/17165$. For arbitrary packings use the finite-family argument of Section 5.8 with the small dilation at the start of Section 5.10. For a family meeting a ball of radius $A$, take its center as the dilation origin. The enlarged comparison radius is at most $(1+\delta)(A+1)+1+r'$. First let $\delta$ tend to zero and then $A$ tend to infinity. Thus the conclusion holds for the supremum over arbitrary orientations and translations.

### 5.12. Two sizes of ball above a face

We now **replace** the payment $43800/10^{12}$ at the end of Section 5.11. The new minimum per failed face is $141/10^8$ in the same units. The matching condition, the number of failures and (15) stay the same. Only one failed face is being examined until the final summation.

Use the same empty prism alternative. If the prism is empty, the projected margins are at least $.116$ and the height is at most $.0000005$. In units of $\rho$ the other three margins are at least $1.819$ and the height is below $.001$. Here **flat_credit** gives $D_i>.32$, with no length or vertex bonus. Thus use (16) with
$$
 Z(.32),\qquad Z(v)=v/1.303-.00145
$$
instead of $Z_*$. The resulting payment exceeds $1.81817\cdot10^{-6}$.

Otherwise take $x$ on another body's edge exactly as in Section 5.11. Its height is at most $.0000105$ and its foot lies in $F_u$. Use the two scales $r=.019,.026$. Call a scale clear if every shifted vertex at that scale is at distance strictly greater than $r$ from $x$. By nesting, clearance at a larger scale implies clearance at a smaller one.

#### A clear scale gives a cap and a wedge

For a clear scale use the ball of radius $R=.6r$ about $x$. We claim that at least **.0299 of this ball** is empty. This claim concerns the volume fraction inside this particular ball.

The owner of the selected edge supplies a centered wedge. The distance to either edge endpoint exceeds $r$, by the quadratic in Section 5.11 with $0\le s/r\le1$, and the two other planes are farther than $.816r$. The original body $i$ supplies a cap because all its other inward margins exceed $\sqrt{8/9}\,u>R$. The cap's plane distance in units $R$ is at most $.0000105/(.6\cdot.019)<1/371$.

There are no three-plane pieces in this ball. To see this, apply the geometry of Section 4.1 in units $R$ with
$$
 d=5D/3,\qquad k=5/3,\qquad D=359/1174 .
$$
The shifted distance condition is $G>k^2$ with these parameters. The fourth plane can be ignored as $4R<.816$. If three planes cut, then with the notation there we have $0\le a<1$ and $c<1$. A tip would have entry distance greater than $k-d>1$. For a nearest edge, (4) is bounded by its two endpoint values in $Z$. At $p=0,1$ and $w=2p/3,1.155p$ both
$$
 p^2+dw+d^2,\qquad p^2+\tfrac32(1-w/2)^2-2d(1-w)+d^2
$$
are less than $k^2$, ruling out this case by convexity. For a nearest face use $a/3\le b,c\le1$. The eight endpoint choices $a=0,1$ and $b,c\in\{a/3,1\}$ give $G<k^2$. The function **cap_geometry** checks the inequalities.

Apply the **first row** of the designated-cap tests in Section 4.3 with the present ball as the entire test ball. Here are the rank requirements so that this use is independent of any assumption of low void in a larger ball. Set aside the designated cap. If the claim fails, the first and second remaining neighbors must enter before distances $173/371$ and $244/371$ in units $R$. Otherwise the two-piece or three-piece bound gives at least
$$
 .304(173/371)^3>.0299\quad\text{or}\quad .10817(244/371)^3>.0299 .
$$
The four subintervals of that row cover the possible second entry distances. The cap interval starts at zero and the checker rounds $1/371$ up to $.003$. The $J'$ estimate including all extra pieces is exactly the same. The verifier checks all four lower bounds against $.0299$ by multiplying both sides by the same volume scale. This proves the claim.

#### A stronger reserve in the clear ball

Use the projected side distances in the plane of $F$. Any two of their inward gradients have dot product $-1/2$, so their sum has norm one. A displacement of length at most $R$ can reduce their sum by at most $R$. Hence throughout the ball each distance is at least $u-R$, and each pair has sum at least $2u-R$. Every void point is on the outside of $F$ and is within the neighborhood $\Omega$.

In the units of the face calculation in Section 5.11 use the following bounds. The third column bounds the height above the face, and $s_0$ bounds the sum of any two side distances from below.

| $r$ | Lower bound on $m$ | Upper height | $s_0$ | Lower bound on $D_i$ |
|---:|---:|---:|---:|---:|
| .019 | .908 | .191 | 2.006 | .046 |
| .026 | .838 | .261 | 1.936 | .0425 |

For $m<1$, the two nearest side distances are $m$ and $(\sqrt3 z-m)/2$. Thus $\sqrt3 z\ge2s_0-m$. In **central_boxes** add the lower bound $(2s_0-M)/1.73205081$ on $z$, where $M$ is the box upper bound on $m$. Truncation to $z=4$ still respects the bound. The other estimates of Section 5.11 are unchanged. For $m\ge1$ use **flat_credit** with height at most $.261$ and margins at least $.942$. This gives the last column. If the row gives $D_i\ge v$, (15) permits a payment
$$
 H(r)=L Z(v)(.6r)^3\,\frac{.0299}{\varepsilon}. \tag{19}
$$
We use this payment at just one clear scale.

#### An obstructed scale saves deleted length

When a scale $r$ is not clear, choose a shifted vertex within $r$ of $x$. It cannot belong to body $i$ since $(1+D)\cdot.038<u$. For every level with $r<r_j\le .038$ use the same vertex at that level. Its shifted center is within $r_j$ of $x$. Work in units $r_j$ about that center.

Use $-a$ for the margin of $F$ and $m\le m_2\le m_3$ for the projected side distances of the center in those units. The projected foot stays inside $F$ as $r_j<u$. The three other inward margins are positive even before using the sign of the first one, since $\sqrt{8/9}\,u>.038$. Thus the shifted center is normally outside $F$. Its distance to body $i$ is its height, and separation of its inscribed ball gives
$$
 .101<D/3\le a\le 1+.0000105/.019<1.001 .
$$
The next two inward margins are $b=\sqrt{8/9}\,m+a/3$ and $c=\sqrt{8/9}\,m_2+a/3$. The largest margin is beyond both tests' spheres.

For the range $r_j\le h/1000$ write $p=66/h$. Since the projected displacement from the foot of $x$ has length at most one, we have
$$
 m\ge p-1,\qquad
 m_2\ge (l+1)p-lm-\sqrt{l^2-l+1}\qquad(1\le l\le11). \tag{20}
$$
Indeed, use $l$ times the gradient belonging to $m$ plus the gradient belonging to $m_2$. The square of the norm of this sum is $l^2-l+1$ by the dot product above. The foot of $x$ has distance at least $p$ from both sides. This reasoning also holds at a tie.

In either test at most one edge contributes by Section 5.3. Edges outside $F$ have normal depth at least $2\sqrt{2/3}>1$ on their trimmed portions. For an edge in $F$ the half chord is at most
$$
 \sqrt{\max(0,1-a^2-m^2)}.
$$
Use this upper bound for $w/2$. Use the first two constraints alone for the two volume costs, and all three retained constraints for the sphere terms. The table gives a **common lower bound** for the remainder in each of tests I and IA, ignoring any broad face bonus. It thus bounds the weighted average $Q_i$.

| $1000 r_j$ in | $Q_i$ at least |
|---:|---:|
| $(19,24]$ | 1.500 |
| $(24,27]$ | 1.480 |
| $(27,30]$ | 1.150 |
| $(30,32]$ | .970 |
| $(32,33]$ | .870 |
| $(33,34]$ | .680 |
| $(34,35]$ | .500 |
| $(35,36]$ | .330 |
| $(36,37]$ | .230 |
| $(37,38]$ | .050 |

In **corner_boxes**, subdivide $[.101,1.001]\times[p-1,3]$ for $a,m$. Values $m>3$ may be represented by $3$ since the last two margins are then beyond every sphere, neither volume needs the second constraint, and the length vanishes. For a box use its upper $m$ in (20), rounding $p$ down and the root up. Take the maximum with the lower $m$. This gives a lower bound for $m_2$. The sphere estimate uses the upper $a$ and lower $b,c$. The volumes use lower $a$ and upper $b$. The half chord uses lower $a,m$. As elsewhere the verifier splits unresolved boxes and stops with an error if a required lower bound cannot be certified. The row containing 26 is split there for summation.

For a row of scale interval $(l,h]$ in actual lengths, with credit $g$, summing the savings of Section 5.11 gives at least
$$
 \sum_{l<r_j\le h} 2g r_j\Delta_j
 \ \ge\ 2g\sigma^3\int_l^h s\,3s^2\,ds
 \ =\ \tfrac32 g\sigma^3(h^4-l^4).
$$
The endpoints are grid levels, $\Delta_j=\sigma^3(r_j^3-r_{j-1}^3)$, and $r_j$ is the right endpoint. Denote the total of these lower bounds on $(r,.038]$ by $B(r)$.

#### Accounting and endpoint

Use exactly one of the following cases per failed face. The last column rounds down in units of $10^{-12}$ in the sum in (15).

| Alternative | Payment | Lower bound in trillionths |
|---|---|---:|
| Empty prism | Revised (16) | 1,818,176 |
| Obstructed at .019 | $B(.019)$ | 1,453,306 |
| Clear at .019 and obstructed at .026 | $H(.019)+B(.026)$ | 1,606,010 |
| Clear at .026 | $H(.026)$ | 1,426,353 |

The mixed alternative uses two different terms of (15). The first uses the integral of $Z_i$ only once, and the other uses only the deleted-length remainders. Even on the same face the two need no spatial separation. For a fixed body, every integral uses a region with exactly one nonpositive margin. Likewise each chosen shifted vertex at each level can pay for only one face of that body, since only the margin belonging to that face is nonpositive. Different bodies have separate summands. Thus no term is spent twice.

By (14) and (15), the increase over $S_0+JS_2$ is at least
$$
 \frac25\frac{141}{10^8}=0.000000564 .
$$
Using the same finite-family and limit argument gives an empty fraction greater than $1/17151$ for the unrestricted problem.

### 5.13. When a short radius rules out two simultaneous contributions

This section increases the credit of the **first** family without changing the measuring balls. The second family, the face arguments and the denominator of (15) all stay in use. Write $n=4050000$, $q=t\sigma=435/587$, $\rho=qr_*$ as before, and set
$$
 a=.51,\quad a_0=.5085,\quad f=.975,\quad
 k_1=a_0 n,\quad k_2=a n,\quad \mu=(a/a_0)^3<1.009 .
$$
Here $k_1=2059425$ and $k_2=2065500$ are level indices. These symbols are local to this section. Replace the cubic weights $R_j^3$ of Section 5.5 by
$$
 T_j=
 \begin{cases}
 \mu R_j^3 & j\le k_1,\\
 R_{k_2}^3 & k_1<j\le k_2,\\
 R_j^3 & k_2<j\le n .
 \end{cases}
$$
They are nondecreasing, and $T_0=0$. For a surviving edge point $x$, multiply $c_x$ of Section 5.6 by $T_{J(x)}/R_{J(x)}^3$. Use $\widetilde C$ for the weighted integral of these new contributions. We must pay for a factor up to $1.009$ when the original measuring radius is less than $a\rho$.

#### A pair of points on the same edge

Fix a void point $y$ and use units $\rho$ on an edge line with origin the projection of $y$. Let $d$ be the distance to the line in these units. A point at coordinate $z$ contributes only if
$$
 u=\sqrt{z^2+d^2}\le J/n.
$$
Suppose a point $x$ on the **main interval** with $J(x)<k_2$ contributes to $y$. Then $d<a$ and $|x|<a$. Its endpoint distances exceed $2ar_*$ in physical units since $2.10q>2a$. It therefore failed the shifted vertex test at level $k_2$. Choose a vertex witnessing the failure.

For each $f\le u\le1$ consider both possible positions $\pm b$ with $b=\sqrt{u^2-d^2}$. We have $b>a$ since $f^2>2a^2$. At most one of the two positions contributes. To see this, return temporarily to physical units and move the chosen vertex to its shifted position $p$ at radius parameter $ur_*$, even when this is between grid levels. Its distance to the physical point corresponding to $x$ is at most
$$
 (a+D(u-a))r_* \le .670u r_* .
$$
Here $D=359/1174$ and $u\ge f$. Express $x$ as a convex combination of the positions at $\pm b$ on the line. With those weights, the mean squared distance of the two positions from $p$ is
$$
 |x_{\rm phys}-p|^2+(b^2-x^2)\rho^2
 \le (.670^2+q^2)(u r_*)^2<(u r_*)^2.
$$
Thus one of the positions lies inside the forbidden ball at this parameter. All later forbidden balls for this vertex contain it by nesting. To contribute, the position would have to survive through a parameter at least $ur_*$. The argument still holds if one position is already outside the allowed part of the physical edge, since the comparison uses the whole line.

Consequently the length of contributing coordinates in the full chord, in units $\rho$, is at most
$$
 2B-\left(B-\sqrt{f^2-d^2}\right)\le2B-(1-f),
 \qquad B=\sqrt{1-d^2}.
$$
Indeed each positive coordinate between $\sqrt{f^2-d^2}$ and $B$ has a negative partner, and at most one counts. The difference of the two square roots is at least $1-f$ by rationalizing it. Only coordinates of total length at most $2a$ can receive the extra factor. The weighted contribution is at most $2B-.013$ since $1-f-.009(2a)>.013$.

If there are short contributions only from the **band**, orient the coordinate from the nearby physical endpoint. The projection of $y$ is no farther than $1.59+a=2.10$ from that end, so the main interval can contribute at most $B$. There is only one band in the chord and it contributes at most $1.009(.37)/4$. Since $B>.86$ the same upper bound $2B-.013$ holds. This case uses no vertex witness.

#### A second bound accounting for the ends

Let $w_a$ be the contribution to $w$ in (11) restricted to the ball of radius $a$ in the units of Section 5.9. For each body use a new main term $\widetilde w$ in place of $w$ in (11). If no short contribution occurs, take $\widetilde w=w$. Otherwise take
$$
 \widetilde w=\min\{2B-.013,\ w+.009w_a\}. \tag{21}
$$
All statements using a contribution can equivalently be made using positive integrated length on the indicated set. The shorter interval bound above needs only one short contributing point, and the second bound follows from $c_x\le1$ before reweighting. Thus $\widetilde C\le\rho\sum_i\widetilde w_i$.

In (21) the relevant edge is unique for both measurements on the body. An adjacent main or band center at distance $s$ from the common endpoint has distance at least $.866s$ from the first line and radius at most $\kappa s$. This is impossible because $(.866-\kappa)1.22>a$. An adjacent second-family contribution is impossible by applying the same argument in reverse with distance $.25$ from that other line, as in Section 5.9. Opposite edges are again too far away.

Let $z$ now denote the projection coordinate from the nearer endpoint as in Section 5.9. We have $z\ge1.22(1-\kappa)>.76$, and $d<a$. The end margin $q_{\rm end}=\sqrt{2/3}\,z-(x+y)/2$ in the incident margin notation there is positive since $.816(.76)>.578a$. The other end margin exceeds $2.68$. The only possible vertex cost is $.005$, requiring $z^2+d^2\le1.43^2$ since $(D+.75)r_*<1.43\rho$. The two endpoints are the only candidate vertices by the distances to the other two vertices. For $z\ge3.8$ both end margins exceed $2.68$, the full chords are eligible in the central ranges, and the second weight is constant. One can therefore check $z=3.8$ in place of larger values.

The function **paired_edge_boxes** checks (11) with (21) on $-a\le x\le0,\ x\le y\le a,\ .76\le z\le3.8$. It uses the same outward bounds for line distance, four margins, second length, volumes and sphere fractions as **second_layer**. For the two ordinary lengths intersect the endpoint condition from Section 5.3 with the chord of radius one or $a$, respectively. In the code **span** returns an upper bound in units of $1/(4C)$, adding four times the main length to the band length. It can also use four times the full chord length. In those units with an additional factor $10000$, subtracting $520C$ corresponds to subtracting $.013$ from the ordinary full chord. A box with no short length needs no new check. As before, unresolved boxes are bisected along a longest side. The run checks 752,626 nonempty boxes.

#### The numerator and the error terms

Use differences $T_j-T_{j-1}$ in place of $\Delta_j$ only in the first measurement. Division by $1+\lambda_2 U$ and the bound on the integrated error still work with $\widetilde C$ and the new remainders in (11), for the following reasons.

* The section on overlapping measurements uses the volume of a charged ball in Section 5.8 through its **total** contribution. On the main part $T_j\le R_*^3$. On the band a change occurs only for $j<k_2$, where $T_j\le a^3R_*^3$ and $a<b_* /(2r_*)$. Therefore both bounds for the enlarged ball are unchanged.
* The second option of Section 5.7 uses only the ordinary full chord for the first measurement. Equation (21) preserves that upper bound. Where there is no short contribution the original test still applies. Thus (15) holds with the new weights and the adjusted first vertex costs.
* For the two first-family vertex costs $P_0,P_s$ multiply the **original** rates by $1+(\mu-1)a_0$. Indeed the upper estimate using $3r_j^2(r_j-r_{j-1})$ produces a constant per level. At most the first $k_1$ levels have a larger increment, with factor $\mu$. Both new rates fit the previous allowances. The second family uses its original rates.
* Section 5.12 uses the deletion terms only up to $.038<a_0r_*$. Those increments only increase. The prism and clear-ball terms use positions at projected depth at least $.838\rho$ over a face. As in Section 5.11 an edge outside the face cannot reach a contributing position there, and a side in the face is farther than $a\rho$. The old remainder estimates in those regions are unchanged.

It remains to quantify the increase. Let $\ell'_j$ denote the survival lower envelope of Section 5.5 including the band and mixed deletion tests. For $1\le j<k_2$,
$$
 \ell'_j-\ell'_{j+1}\ \ge\ 8A_1/50000000.
$$
The trim losses are nondecreasing, the deletion cost per unit radius is nondecreasing since the fraction of the cheaper test IA only falls, and even the smaller cost is at least $A_1$. The level price is the one used by the checker, with $A_1$ computed from the outward owner bounds. Taking the difference between the two weighted sums and collecting coefficients of $T_j-R_j^3$ gives an increase of at least
$$
 \frac{8A_1}{50000000}\left(\frac{\sigma}{50000000}\right)^3
 \left((\mu-1)\sum_{j=1}^{k_1}j^3+
       \sum_{j=k_1+1}^{k_2-1}(k_2^3-j^3)\right)
 >\frac{153800}{10^{12}} .
$$
The end term vanishes since the cubic weights agree at $n$. The checker evaluates both sums using the square of a triangular number. This is an increase in the quantity on the left of (15) **inside** the common factor $NP$. The resulting empty fraction exceeds $1/17147$ by the same finite-family and limiting argument. No assumption about a contact frequency has been made.

### 5.14. When the end band disappears

Two savings in the first measurement sharpen the preceding bound. One concerns the cost of a shifted vertex after the band is gone. The other concerns the slope of the length bound while the band is shrinking. The positions of the balls, the second measurement and the overlap estimates are unchanged.

Use $d=50000000$, $r_j=j/d$, $\sigma=500/587$ and the weights $T_j$ of Section 5.13. The four cutoffs needed here are
$$
 i_0=1627359,\qquad i_a=1830779,\qquad i_b=2386015,\qquad i_1=2801192.
$$
Here $i_0,i_1$ are the last indices with $2.25r_j\le a_*,m_*$, respectively, and $i_a,i_b$ are the last indices with $2r_j\le a_*,b_*$, respectively. Thus
$$
 .038d < i_a < k_1 < k_2 < i_b < i_1 .
$$
Write $M(s)=s^4-(s(s-1)/2)^2$ and $B_3(s)=(s(s+1)/2)^2$. Their successive differences are $s(s^3-(s-1)^3)$ and $s^3$.

**After the band has gone.** On the $415177$ levels $i_b<j\le i_1$, the physical trim $2r_j$ exceeds $b_*$. No positive band length survives even before deleting the vertex balls. The main interval starts at $m_*\ge 2.25r_j$. At every shifted vertex the whole weighted deletion is therefore bounded by the ordinary deletion in test IA. We can use $z_j=1$ here in place of $3/4$ in Section 5.5. Both volume errors there are already paid at their larger rates at every level.

The resulting addition to the lower bound on surviving length per body is $2r_j(A_0-A_1)$, since the mixture changes by $1/4$ and there are four vertices per body. The weights on these levels are precisely the original cubic increments. The increase inside the common factor $NP$ of (15) is
$$
 \left(\frac{\sigma}{d}\right)^3
 \frac{2(A_0-A_1)}{d}
 \big(M(i_1)-M(i_b)\big) > \frac{69320}{10^{12}} .
$$
The improved lower envelope need not be monotone at the switch. Apply this addition directly to the sum with nonnegative weights $T_j-T_{j-1}$. All successive differences in the proof of Section 5.13 still use the original envelope and only indices through $k_2$.

**While the band shrinks.** On $i_a<j\le k_1$ the term for the band in $\ell'_j$ is exactly $3(b_*-2r_j)$. The same formula holds at $j+1$ since $k_1+1\le k_2<i_b$. The decrease per level supplied by this term is $6/d$, in addition to the $8A_1/d$ used in Section 5.13.

In detail, let $D_j=T_j-R_j^3\ge0$. Because $D_0=D_{k_2}=0$, the change of weights applied to the original lower envelope contributes
$$
 \sum_{j=1}^{k_2}(D_j-D_{j-1})\ell'_j
 =\sum_{j=1}^{k_2-1}D_j(\ell'_j-\ell'_{j+1}).
$$
On the indicated range $D_j=(\mu-1)(\sigma j/d)^3$. The extra term from the band alone is therefore
$$
 \left(\frac{\sigma}{d}\right)^3
 \frac{6(\mu-1)}{d}\big(B_3(k_1)-B_3(i_a)\big)
 >\frac{8500}{10^{12}} .
$$
This accounts only for the increase over the old slope estimate. The original band sum remains in the calculation exactly once.

Both changes are above the levels used by the failed-face payments in Section 5.12. Neither increases the vertex rates, the measurement weights or the convolution error of Section 5.13. With these two additions the same finite-family estimate and limit argument give an empty fraction greater than $1/17145$ for arbitrary orientations and translations.

### 5.15. A tighter estimate of the end plane

A closer lower bound on the altitude factor sharpens tests I and IA. This section changes only the amount of length we can lose near shifted vertices. For the intervening results in Sections 5.5 through 5.14 we continue to use their original prices. We keep the face payments and all overlap estimates unchanged.

**Stronger length coefficients.** For positive ordinary length $w$ in test I or IA, the factor $Z_0=M-b+w$ in Section 5.3 is positive since $M\ge2$ and $b\le1$. For the additional end plane use
$$
 .81649658 Z_0-(x+y)/2 .
$$
The checker verifies $.81649658^2<2/3$ using rational arithmetic. When an end face can clip the sphere, its threshold is at least this large. Otherwise the extra cut only shrinks the region. In a rectangle we use the same lower bound on $Z_0$ and upper bounds on $x,y$ as in Section 5.3, rounding the product down.

With this choice the check of (6) succeeds with the following coefficients in front of $w/2$.

| Test | Trim | Coefficient | Boxes with possible edge length |
|---|---|---|---|
| I | 2 | 1.0008 | 313,198 |
| IA | 2.25 | 1.0010 | 617,639 including the extra tests of Section 5.16 |

The complete sphere combinations, both volume coefficients and the allowance for at most one broad body are unchanged. The verifier uses integer coefficients 10008 and 10010 in units of $1/10000$. The cases with $w=0$ still use Section 5.4. In particular the stronger tests imply both original inequalities with coefficient one.

**Cost per shifted vertex.** For test I the new bound on deleted length is
$$
 2r_j\frac{A_0+B_j(v)}{1.0008}
 \ \le\ 2r_j\left(\frac{A_0}{1.0008}+B'_j(v)\right).
$$
Here $B_j(v)$ and $B'_j(v)$ are the original nonnegative volume costs, with $B_j(v)\le B'_j(v)$. For test IA use $A_1/1.0010+B'_j(v)$ inside the parentheses. The reduction in the two constant costs is therefore at least
$$
 e_0=\frac{8 A_0}{10008},\qquad e_1=\frac{10 A_1}{10010},
 \qquad e_m=(e_0+3e_1)/4
$$
where $e_m$ is the reduction for the mixed price.

Use this improvement only at levels $j>k_0=.038d=1900000$. This leaves all deletion remainders used in Section 5.12 untouched. For each such level, add $8r_j$ times the corresponding reduction to the lower estimate for surviving length per body. Sum the increase against the actual nonnegative increments of $T_j$ in Section 5.13. The mixed price applies through $i_b$ because $i_0<k_0$. Then test IA alone applies through $i_1$ by Section 5.14. The remaining levels use test I. The plateau from $k_1+1$ through $k_2$ has zero increments.

With the polynomial $M$ of Section 5.14 the addition to the sum inside the factor $NP$ in (15) is
$$
\begin{aligned}
 \frac8d\left(\frac{\sigma}{d}\right)^3
 \big[ &e_m\{\mu(M(k_1)-M(k_0))+M(i_b)-M(k_2)\}\\
       &+e_1(M(i_1)-M(i_b))+e_0(M(n)-M(i_1))\big]
 > \frac{614220}{10^{12}}.
\end{aligned}
$$
The order of these levels is checked explicitly. The correction in Section 5.14 first switches the mixture **at the original prices**. Here the change is from those prices to the new ones on the resulting schedule. No step uses a monotonicity assertion on the revised lower envelope. This changes neither the surviving points nor the factors multiplying the measured void. In particular it requires no increase in the cost of a vertex near a void point. The same finite-family argument and passage to the limit now yield an unrestricted empty fraction greater than $1/17129$.

### 5.16. Counting the neighbors at one vertex

The near equality cases of test IA split into two classes. Most of the bodies with small remainder contribute either little length or nearly the maximum length, which is two in local units. The number in the second class is an integer. We can therefore strengthen the bound on their combined length.

**One possible exception.** Work at a shifted vertex in test IA. Call a body wide for this argument if a face has threshold $-a$ with $0\le a\le.122$ and the other thresholds are all at least $.275$. This definition is separate from the broad-face test in Section 5.1. There is at most one wide body by the same spherical cap argument. Indeed, set $d_0=359/3522$, $r_0=\sqrt3\,d_0$, $\alpha=\arccos(1/\sqrt3)$, $\beta=\arccos(.122/r_0)$ and $\gamma=\arccos(.122/.275)$. We have $r_0<.275$, $\cos\beta<.692$, $\sin\beta>.721$ and
$$
 \cos(2\alpha-\beta)=(2\sqrt2\sin\beta-\cos\beta)/3>.122/.275 .
$$
Two such cap centers would have angular distance at most $4\alpha-2\beta<2\gamma$ by the owner constraint on the sphere of radius $r_0$, but at least $2\gamma$ by disjointness on the sphere of radius $.275$.

**Two alternatives for each other body.** Write $s=w'/2$, so $0\le s\le1$, and set
$$
 q_e=F^{\rm IA}-2.16V-.165V_s-1.001s .
$$
Section 5.15 gives $q_e\ge0$. With $b=1$ for a wide body and $b=0$ otherwise, at least one of the following holds.
$$
\begin{aligned}
 \text{Low}\qquad &s\le20q_e+.625b ,\\
 \text{High}\qquad &1\le s+.093V_s+20q_e .
\end{aligned}
$$
When $w'=0$ use Low. Otherwise the strengthened subdivision of Section 5.3 checks the two alternatives on 617,639 boxes including subdivisions. The end planes have threshold at least $.816(2.25)-1>.75$, so $-x\le.122$ and $y\ge.275$ suffice for the exceptional allowance when verified on the whole box. As in Section 5.15 the check requires a nonnegative lower bound for $q_e$ before using either alternative.

For Low use the upper bound on $s$ and lower bound on $q_e$. For High insert the **same upper bounds** on $s,V_s$ everywhere in the right side, including their appearances inside $q_e$. This is valid because their combined coefficients $1-20(1.001)$ and $.093-20(.165)$ are negative. The weighted sphere fraction is bounded below and $V$ above as before. The integer evaluation rounds the subtracted length cost up and the added length down.

**Summing.** Choose one valid alternative for each body and let $m$ count the High choices. Write $S=\sum s$ and $Q_e=\sum q_e$, summing over all bodies other than the owner. Their $V_s$ sum to less than $.634$ because they lie outside the owner within that ball. The three caps outside its incident planes have total fraction
$$
 \frac{3(.25-d_0)^2(.50+d_0)}{4(.25)^3}<.634 .
$$
The Low choices together contribute at most $20Q_e+.625$ to $S$. The High choices each contribute at most one. The same nonnegativity and the High inequality give
$$
 S\le m+.625+20Q_e,\qquad
 m\le S+.093(.634)+20Q_e .
$$
As before, $g_1 S+Q_e\le A_1+B'_j(v)$ with $g_1=1.001$. If $m\le4$ use the first inequality and if $m\ge5$ use the second. Thus, writing $B=B'_j(v)$,
$$
 S\le\max\left\{\frac{20(A_1+B)+4.625}{20g_1+1},
 \frac{20(A_1+B)-5+.093(.634)}{20g_1-1}\right\}
 \le \frac{A_1}{g_1}-.00539+1.052B .
$$
The program checks the two constants and the larger slope. These are bounds on normalized lengths, so the physical length is at most $2r_j$ times this expression.

**Paying for the increased volume coefficient.** Change the first family only above $k_0$, preserving the earlier payments in Section 5.12. Test I on its own needs at most $.93B'_j(v)$ for the volume terms since $2.006\le.93(2.16)$ and $.1186\le.93(.165)$. For the mixed levels use $c=(.93+3(1.052))/4$. The upper bounds for the two volume charges at a fixed void point in Section 5.6 used a constant per level. We may sum these constants over all levels for each active vertex because the charges are nonnegative, including when the point belongs to only some of the balls. With the weighting of Section 5.13 the number of levels above $k_0$ counted at the full rate in that bound can now be replaced by
$$
 c\{\mu(k_1-k_0)+i_b-k_2\}+1.052(i_1-i_b)+.93(n-i_1)<n-k_0.
$$
Here the increments on the plateau vanish. The available old bound for these levels was at least $n-k_0$ units, even before the extra allowance for $\mu>1$. The two pointwise payments therefore still suffice. Neither the second family nor the convolution estimate changes.

With $M$ as in Section 5.14 the additional term in the sum inside the factor $NP$ of (15) is
$$
 \frac{8(.00539)}d\left(\frac{\sigma}{d}\right)^3
 \left[\frac34\{\mu(M(k_1)-M(k_0))+M(i_b)-M(k_2)\}
       +M(i_1)-M(i_b)\right]>\frac{138000}{10^{12}} .
$$
This is a direct sum against nonnegative weight increments on exactly the levels where the stronger estimate is used. There is no assumption about which numbers of neighbors occur or about a common orientation. Section 5.8 now gives a minimum empty fraction greater than $1/17126$.

### 5.17. A second measurement near the ends of the edges

On the earliest levels the deletion test IA counts a full unit of length at a point in the band, even though Section 5.5 uses only a quarter of it. We can pay for additional measurements from that difference. The new balls can be concentric with the original ones. The calculation checks their combined contribution at each void point.

**New measurements.** Keep the first and second families of Sections 5.9–5.16. On each unit edge, use distance $s$ from its nearer endpoint in units of $\rho=\rho_*$. For $i=1,\ldots,8$ use the interval
$$
 I_i=(1.22+.02(i-1),1.22+.02i],\qquad
 (10000 h_i)_{i=1}^8=(4771,4583,4389,4189,3982,3770,3550,3363).
$$
Let $J_0=1620000=.4n$. If the last surviving first-family level at the point is $J\ge1$, use one additional copy of the measurement of Section 5.6 at level $J'=\min(J,J_0)$ with multiplier $h_i$. The surviving sets are nested. This copy uses the original cubic weights $R_j^3$, without the short-radius multiplier of Section 5.13. Include it in the first-family density $C$ and in its convolution error. If no level survives there is no contribution.

**Cost near a shifted vertex.** On $j\le J_0$ the physical length $1.22\rho$ exceeds $2.25r_j$ and $J_0\le i_0=1627359$. Consequently no point on any $I_i$ is trimmed at these levels, and the deletion bound uses ordinary length from test IA alone. With $\mu=(.51/.5085)^3$, the original charged increments on the band are $\tfrac14\mu\Delta_j$. The new total on $I_i$ is $(\tfrac14\mu+h_i)\Delta_j\le\mu\Delta_j$. Thus each deleted point still costs at most the ordinary increment used in that test. This includes coincident edges with their original multiplicities. The volume charges, all unused test remainders in Sections 5.11–5.12 and every calculation above $J_0$ remain available. The improvement before subtraction of the same deletion bounds, per tetrahedron inside the common factor $NP$ of (15), is
$$
 S_{\rm band}=12(.02)\rho\Big(\sum_i h_i\Big)(.4R_*)^3>987080/10^{12}.
$$
Here there are six edges with two ends each. The calculation takes the difference between the two guaranteed lower bounds. It does not assert that every additional ball survives.

**Overlap at a void point.** Replace the first length in (11) only when an additional interval can contribute positive length. For all other bodies keep the previous bounds. Use $\rho$ as length unit. A contributing position is within $.4$ of the relevant edge line. The projection coordinate $z$ of the void point from that end satisfies $.76\le z\le1.38+.4=1.78$. In fact $z\ge1.22-.4$. No second edge on the body can contribute by Section 5.13 since $.4<.51$. The first-family ordinary radii are still constrained by $\kappa s$ with $\kappa=435/1174$, also valid for the extra copy since $.4<1.22\kappa$. With incident margins $x\le y$, line distance $d$, and near end margin $\sqrt{2/3}z-(x+y)/2$, all margin and vertex arguments in Section 5.13 continue to apply. In particular $x\le0$, the other end plane can be ignored, and only the $.005$ vertex charge may apply.

Let $w,w_a$ be the original first-family lengths in (21) before the short-radius adjustment. A sufficient replacement for $\widetilde w$ is
$$
 w+.009w_a+
 \sum_i h_i\left|I_i\cap[z-\sqrt{.4^2-d^2},z+\sqrt{.4^2-d^2}]\right|.
$$
Indeed each copy uses a density between zero and one before multiplication by its weight. Every new radius is at most $.4$. This estimate adds the two contributions even if both use exactly the same air. It is bounded by the full chord $2\sqrt{1-d^2}$ needed for the second option of Section 5.7. To see this, the main part begins at $2.1>z$, so its length is at most one. The band contributes at most $.37/4$ and $w_a\le w$. The display is bounded by $1.009(1+.37/4)+.48(.16)<2(.91)$, whereas $\sqrt{1-d^2}>.91$.

Function **band_test** checks (11) with this replacement by subdivision of $[-.4,0]\times[-.4,.4]\times[.76,1.78]$ for $x,y,z$, tightening the order as in **paired_edge_boxes**. For a lower bound $r_0^2$ on $d^2$, skip if $r_0^2\ge.4^2$. Otherwise round $\sqrt{.4^2-r_0^2}$ up, use the lower endpoint of $z$ minus this quantity and the upper endpoint plus it, and intersect with each $I_i$. Skip if no positive length is possible. Use the ordinary and short spans of Section 5.13 and the same second-family, volume, sphere and vertex bounds. The sum in the code is in units of $1/(4C\cdot10000)$, where $C=10^8$ denotes the integer scale. This is a separate check of the full combined inequality wherever the new measurement can occur.

**Integrated error.** Write $u_i$ for the upper endpoint of $I_i$, $c_i=\kappa u_i$. At every point on $I_i$ the original last level satisfies $J/n\le c_i$ since $2r_J\le s\rho$. In units of $R_*^3$ the short-radius weights satisfy both $T_J/R_*^3\le(\mu^{1/3}c_i)^3$ and $T_J/R_*^3\le\max(.51,c_i)^3$. Thus the two terms together use at most
$$
 \frac14\min\{\mu c_i^3,\max(.51,c_i)^3\}+h_i(.4)^3<.055.
$$
The program verifies all eight comparisons. In the exchange of integrals in Section 5.8 both centers coincide, both radii are at most $\rho$, and their total charge satisfies the original band allowance. The two options of Section 5.7 therefore still apply. The face reserves at projected depth at least $.838\rho$ used in Sections 5.11–5.13 are unchanged since the new balls reach only $.4\rho$ and the original exclusion of edges outside the face still holds. With $S_{\rm band}$ added, the finite-family estimate and the same limit give minimum empty fraction greater than $1/17100$.

### 5.18. Measurements in the gap between the two intervals

Use distance $s$ along an edge from its nearer end in units of $\rho$. The original weight is zero when $1.59<s<2.10$. In this interval the ordinary deletion tests still charged length. We can use part of it while keeping the same estimates for both types of overlap. The second family and the additional measurements of Section 5.17 stay unchanged.

**Weights and deletion.** Use the 38 tuples $(l,u,r,k)$ in **gaps** in the verifier. A tuple adds measurements at points with $l/100<s<u/100$, up to null sets of endpoints. Its multiplier is $k/10000$, its final permitted level is $J_r=rn/100$, and $n=4050000$. All these levels are integers. At these points, although the old edge weight was zero, apply the same trim and shifted vertex exclusions as in Section 5.5. Use the last surviving level at or below $J_r$, or contribute nothing if there is none. Each tuple uses the ordinary cubic weights $R_j^3$, without the increase in Section 5.13. Its measurement is otherwise the same as the extra copy of Section 5.17, counted in the first family.

All tuples have $1.86\le l/100<u/100\le2.10$ and $r\le28$. Thus
$$
 J_r\le1134000<i_0,\qquad 2.25r_{J_r}<1.86\rho .
$$
In particular all points are eligible for the longer trim through the levels in use. Test IA charges ordinary deleted length on this entire part of each edge at all such levels. For every hundredth of the coordinate the sum of all applicable multipliers is at most one, even before removing copies whose last level has passed. Thus at each deleted point the additional weighted increments sum to at most $\Delta_j$, below the $\mu\Delta_j$ available from the already charged length there. We do not change the deletion estimate, the vertex costs or any allowance from a later level. We keep the original baseline estimates on the main and end intervals. This argument uses a bound on the total deleted length, without presuming that a particular new measurement survives.

The increase in the guaranteed sum inside the common factor $NP$ of (15) is therefore the nominal sum before exclusions,
$$
 S_{\rm gap}=12\rho R_*^3\sum_{(l,u,r,k)}
          \frac{(u-l)kr^3}{10^{12}}
       =12\rho R_*^3\frac{545439200}{10^{12}}
       >\frac{129037}{10^{12}} .
$$
There are two ends per edge. The denominator in the summand accounts for the interval width, multiplier and cube of the radius ratio.

**Simultaneous local cost.** Work at a void point in units of $\rho$. Use the bounds below on any body with positive additional length from this section. The line distance $d$ is at most $.28$, and the axial projection from the near end is $1.78\le z\le2.38$ by the bounds on $(l-r)/100$ and $(u+r)/100$. No contribution of positive length from Section 5.17 can occur on this same edge at that point, since its projection must be below $1.78$ from the corresponding end. The opposite end is too far away. The new radii are below $\kappa s$ since $.28<1.86\kappa$. As in Section 5.3 there is only one contributing edge on this body. Two incident positions at distances $s,s'$ from their common endpoint are at least $(s+s')/2$ apart, exceeding the sum of the allowed radii. Opposite edges cannot both contribute. The second family's allowed radius coefficient $580/1761$ is smaller than $\kappa$.

The near end plane has positive clearance at least $.816(1.78)-.28$, and the far plane misses all test spheres since $(2.38+.28+2.68)\rho<.816$. Neither endpoint is an active vertex since the near endpoint distance is at least $1.78\rho>1.44\rho$ and the far endpoint is farther. The other vertices are at line distance $\sqrt3/2$ in physical units. Thus with ordered incident margins $x\le y$ we have $-.28\le x\le0$, $x\le y\le.28$, and the same end margin $\sqrt{2/3}z-(x+y)/2$ as in Section 5.17.

For each tuple set $b_r=\sqrt{(r/100)^2-d^2}$ if real, omitting that tuple otherwise. In (11) replace the first length by
$$
 w+.009w_a+
 \sum_{(l,u,r,k)}\frac{k}{10000}
 \left|(l/100,u/100)\cap[z-b_r,z+b_r]\right|.
$$
This overestimates all the new contributions, adding the full permitted chords even for measurements with a common center. As in Section 5.17 the ordinary and short lengths $w,w_a$ are taken before the increase of Section 5.13. The new sum is less than $.1$ even if every interval contributes in full. With $B=\sqrt{1-d^2}\ge.96$, the main length is at most $B+.28$ since it starts at $2.10$ and $z\le2.38$. Hence the display is at most
$$
 1.009(B+.28+.37/4)+.1<2B-.013 .
$$
This retains the full chord estimate for the second option of Section 5.7.

The function **gap_test** checks (11) with the displayed first length over the box of incident margins and projections just given. It uses the outward bounds of **band_test** for the original two families and all sphere and volume terms. For each distinct radius it subtracts a lower bound on $d^2$, rounds the square root upwards, expands the projection interval by this amount in both directions and intersects with each applicable strip. Each weighted length enters separately even where strips coincide. The new part is summed before comparison to the occupied sphere bound. A box with no possible new positive length needs only the preceding sections. All other bodies also use those preceding estimates.

**Exchange of integrals and face reserves.** In units of $R_*^3$ the total weight at each of the new positions is at most $.28^3<.055$, because the sum of multipliers there is at most one. The enlarged ball estimate in Section 5.7 uses $.945 L_{1.1666}+.055 L_{.67}$, so the $.055$ allowance extends to this interval as well. Its distance from the near end in enlarged units is at least $1.86/1.8>.67$. The new balls have radius at most $.28\rho$ and cannot reach the face reserves at projected depth at least $.838\rho$ from the edges in that face. Edges outside that face still obey the trim $2r_j$. Thus the integrated error and the face arguments remain valid. With $S_{\rm gap}$ included, (15) and the limit in Section 5.8 yield minimum empty fraction greater than $1/17097$.

### 5.19. Counting matches that work in only one direction

We strengthen (14) to $f\ge 4N/5$. Thus at least one fifth of the $4N$ faces fail the test of Section 5.10. The notion of failure and the four ways to measure its cost are unchanged. The improvement comes from using a one-way link in a walk even when its reverse does not cover the required central triangle.

#### Crossing rules

Use the same strictly separated finite family and directed links as in Section 5.10. A pair of faces joined in both directions is reciprocal. If exactly one direction succeeds, call the pair unilateral. Every face occurs in at most one pair by the common interior point argument of that section. A face in no pair is unlinked. Of the two faces in a unilateral pair, exactly one fails. Both faces in a reciprocal pair succeed, and every unlinked face fails.

Allow transitions in **both** directions across either kind of pair. Carry the chosen edge using the same least-spin correspondence as before, and exit by the other incident face. For a unilateral pair use the inverse correspondence in the direction without coverage. This is still a partial injection on the $12N$ states. A step over a unilateral pair is counted as unilateral whichever way it is taken.

We claim that five consecutive transitions must include at least **two** unilateral steps, counting occurrences. Suppose instead there are at most one. We will compare with the ideal chain from Section 5.10. The plane angle $\alpha$, slide length $d$ and magnitude of the least spin $\gamma$ of a link are the same in reverse. Indeed applying the reflecting isometry $B$ to the two coplanar triangles exchanges the comparison planes, and reversing the planar correspondence preserves these two magnitudes. The centroid motion bound $.00003$ holds in either direction. The height over the original face centroid is at most $.000011$ and the absolute height at the other centroid is at most $.000011+.000011\cdot 1$, using the slope and diameter. Twice the distance of the starting centroid to the bisector is therefore at most $.000022/\cos(.000005)<.00003$ in either direction.

#### Sharper slide bounds

In both cases $\gamma<.183$ by the support calculation in Section 5.10. Put $u=.066$, $e=10^{-8}$, $a_0=.288675$. The quantity $T$ there satisfies
$$
 T\le u+e-(a_0-u)\gamma\{\;1.732(1-\gamma^2/6)-\gamma/2\;\}.
$$
For a unilateral pair $d\le 2T$, and for a reciprocal pair $d(.866-.274\gamma)\le T$. Hence
$$
 d+.41\gamma \le
 \begin{cases}
 .0763 & \text{reciprocal},\\
 .132001 & \text{unilateral}.
 \end{cases} \tag{22}
$$
For the first row subtract the upper bound on $T$ from $(.0763-.41\gamma)(.866-.274\gamma)$. The constant and quadratic coefficients are positive. The linear and cubic terms taken together are nonnegative, using $\gamma^2\le .183^2$. For the second row double the upper bound and use the minimum of the expression in braces. The function **asymmetric_fan** checks these comparisons.

Write $\Gamma=\sum_{j=0}^4\gamma_j$. For five steps with at most one unilateral step we have
$$
 \sum_j d_j+.41\Gamma\le 4(.0763)+.132001.
$$

The rest of this historical walk estimate is in the linked revision 74. The final face sum does not use this count.

### 5.20. Projecting the walk and tracking one vertex

We use a smaller central triangle, so failure of coverage gives more information. We will still prove that at least one fifth of the faces fail. In the payment argument, we follow the position of a single obstructing vertex through several scales.

#### Changed face test

Use Section 5.10 with $u=.075$, maximum normal angle $.000020$ and maximum height $.000021$. Use both directions as in Section 5.19. We give the details of the changes because a smaller required triangle permits larger motions between the faces.

The error in the planar containment is still less than $10^{-8}$ by the estimate $|h|\tan(\alpha/2)$ on points over the inset. Use $\eta=.000021$ as a common upper bound on the tilt angle. The plane slope is less than $.000022$. Since the centroid of the first face is covered and the diameter of the other face is one, the absolute height at the other centroid is at most $.000021+.000022=.000043$. In either direction the motion of the starting centroid under $B R_F$ is less than $.00005$ by the bisector formula.

Let $a_0=.288675$ and use the upper bound on $T$ of Section 5.19 with the new $u$. The support factor is increasing up to $\pi/3$, and at $.219$ the upper bound for $T$ is negative. Thus $\gamma<.219$. As before $d\le 2T$ and in the reciprocal case $d\cos(\pi/6+\gamma/2)\le T$. Now $\cos(\pi/6+\gamma/2)\ge .866-.28\gamma$, using $.25+.219/8<.28$. We obtain
$$
 d+.395\gamma \le
 \begin{cases}
 .0867 & \text{reciprocal},\\
 .150001 & \text{unilateral}.
 \end{cases} \tag{23}
$$
For the first row, in $(.0867-.395\gamma)(.866-.28\gamma)$ minus the polynomial upper bound on $T$, the constant and quadratic coefficients are positive and the linear term dominates the negative cubic term through $.219$. The second row follows by doubling the bound on $T$ and taking the minimum of the expression in braces there. The checker **projected_fan** verifies these inequalities.

In particular the actual face centroids are less than $.151$ apart. The point $.001$ outward from the centroid of either face along its normal again has depth between $.0009$ and $.0011$ at the other face. Indeed the absolute signed distance of either centroid to the opposite plane is at most $.000043$, and the normal displacement contributes $.001\cos\alpha$ inward. The projection of this point is within $.152$ of the opposite centroid, so the other three inward margins exceed $.9428(a_0-.152)-.0011>0$. Thus uniqueness, the edge correspondence and partial injection used in Section 5.19 still hold.

The rest of this historical walk estimate is in the linked revision 74. The final face sum does not use this count.

#### Measuring one failure at several scales

Repeat the prism argument of Section 5.11 with height $h_0=.000001$ over $F_{u+.05}=F_{.125}$. The empty prism case uses (16) with $Z(.32)$ as in Section 5.12. The projected side distances are at least $.125$, so the other margins still exceed $1.819\rho$. If another body meets the open prism, the same argument gives a point $x$ on another body's edge with foot in $F_u$ and height at most $.000021$. Indeed a slope above $.000020$ would reach height zero in distance at most $.05$, and otherwise the plane height on the inset is at most $.000001+.000020$. The corresponding normal angle in the latter case is at most $.000020$.

Use the ordered scales $r=j/1000$ with
$$
 j=13,14,16,18,20,22,24,26,28,30,32,33 .
$$
Test clearance as in Section 5.12. At any clear scale the same argument gives a void fraction at least $.0299$ in the ball of radius $.6r$. In fact $371(.000021)<.6(.013)$, $4(.0198)<.816$, and $.9428u>.0198$. The other constants in the three-plane exclusion are scale independent.

For the integral of $Z_i$ over the empty portion, the following ranges cover even the largest ball. The height in units of $\rho$ is at most $.331$, the nearest projected side distance $m$ is at least $.919$, and the sum of any two side distances is at least $2.169$. These follow by using $.0198$ for the maximal displacement in the height, single-distance and pair estimates of Section 5.12. Points below the face in this ball are inside body $i$, as the other three inward margins stay positive. Points of its empty portion are within $\Omega$.

Use **central_boxes** for $m\le1$ with the three bounds just given, and **flat_credit** for $m\ge1$ with height through $.331$ and remaining margins at least $.942$. Both give $D_i\ge .049$. The height interval in these checks is enlarged from Section 5.12. The exclusions in Section 5.11 still apply since the foot is farther from the sides, the face vertices are at least $2m$ away in these units and the opposite vertex is farther still. No length outside the face can reach at nonnegative height. Truncating $z$ at $4$ respects the bound on $\sqrt3 z$ since $2(2.169)-.919<4(1.732)$. All subsequent changes to the edge weights in Sections 5.13–5.18 respect the same face reserve since $.919>.838$. Thus at a clear scale we can use $H(r)$ in (19) with $v=.049$.

#### Keep the same shifted vertex

At the first obstructed scale $j/1000$, fix one shifted vertex within this distance of $x$. As in Section 5.12 this is not a vertex of body $i$. Let $s'$ be any later level up to $.038$. The shifted center moves along the same ray by $D(s'-j/1000)$, $D=359/1174$. In units $s'$ its distance from $x$ is therefore at most
$$
 D+(1-D)\frac{j}{1000s'}\le .306+.694\,j/l=:v_l
 \quad\text{when}\quad j\le l<1000s'\le h.
$$
Consequently, with $p=75/h$, the bounds for **tracked_boxes** become
$$
 .101\le a\le v_l+.002,\quad
 m\ge p-v_l,\quad
 m_2\ge (k+1)p-km-v_l\sqrt{k^2-k+1}\quad (1\le k\le11).
$$
Here $a$ denotes the shifted center height in these units. Its lower bound follows from the same inscribed ball as before, its upper bound uses $.000021/.013<.002$, and the last two bounds use the gradients of (20). All other inward margins of body $i$ are positive because $.9428u>.038$. The largest margin is beyond the test spheres since their sum over all four faces in physical units is $\sqrt{2/3}$, the first margin is negative and $3(2.6)(.038)<.816$.

The program rounds $v_l$ up in units of $1/C$ and $p$ down. It uses the same box estimates as **corner_boxes**, with the changed limits and the changed square root in (20). If $p-v_l>3$ we represent the entire range by $m=3$, as in Section 5.12. For $m\ge3$ both side margins already exceed $2.6$ and the chord vanishes, so the extra lower bound on $m_2$ cannot increase the sphere payment after truncation. For every $j$ the list in **tracked_gain** gives the successive lower bounds on $1000Q_i$, starting at $l=j$ and advancing to $h=\min(l+2,38)$ until $38$. The program checks both tests in every box. It sums the integrated lower bounds of Section 5.12 over these intervals to get $B(j/1000)$. Only levels up through $.038$ are used, preserving the later corrections to the length estimates.

#### Sum without reusing a remainder

Charge the prism alone if empty. Otherwise take $B$ at the first obstructed scale and $H$ at the immediately preceding clear scale if there is one. If every scale is clear, take just the last $H$. Here are the resulting lower bounds per failed face in trillionths in the units of (15).

| First obstruction or alternative | Lower bound | First obstruction or alternative | Lower bound |
|---|---:|---|---:|
| Empty prism | 3,266,841 | .024 | 3,216,047 |
| .013 | 3,225,738 | .026 | 3,253,853 |
| .014 | 3,354,244 | .028 | 3,312,132 |
| .016 | 3,265,540 | .030 | 3,410,555 |
| .018 | 3,235,107 | .032 | 3,537,102 |
| .020 | 3,212,432 | .033 | 3,915,941 |
| .022 | 3,204,268 | All clear | 3,383,203 |

Thus each face uses the integral of $Z_i$ at most once, and at most one vertex at each level for deletion savings. In both calculations exactly one face of body $i$ has nonpositive margin at the point being charged. The uniqueness argument of Section 5.12 still applies, and the integral and the deletion savings are separate remainders in (15).

Use the new failed faces **instead of** those in Section 5.19. The total per body replacing $1141040/10^{12}$ is at least
$$
 \frac45\frac{3204000}{10^{12}}=\frac{2563200}{10^{12}} .
$$
All other terms in (15) with the changes through Section 5.18 stay in force. The finite-family estimate, dilation and passage to the limit as in Sections 5.8 and 5.11 give the preceding minimum empty fraction $1/17046$.

### 5.21. Keeping enough for the integer count

Section 5.20 stopped the deletion savings at scale $.038$. Above it the length estimate is tighter, and Section 5.16 already uses some of the excess to exploit an integer count. We show how to save length on a wider range of scales while preserving that count. The face test and the proof that $f\ge4N/5$ remain exactly those of Section 5.20.

#### The amount that can be removed

At a shifted vertex, fix a level above $k_0=.038d$. In both tests I and IA suppose a particular other body has remainder at least $v>.051$ with the original unit length coefficient, using the formulas of Section 5.12, without any broad-face bonus. Write $s$ for half its normalized deleted length in the relevant test. The two lengths can differ, but each is at most one. At the stronger coefficients $1.0008,1.001$ of Section 5.15, the remainder is still at least $v-.001$. Mark
$$
 r=v-.051
$$
for removal from both. At least $.05$ remains. Do this on any selection of such other bodies, using each at most once for this shifted vertex and level. Write $R$ for the sum of the marked amounts.

In test I the stronger bound on the sum $S$ of normalized half lengths now gives
$$
 1.0008 S+R\le A_0+.93 B,\qquad
 S+.95R\le A_0/1.0008+.93B,\qquad B=B'_j(v_{\rm owner}).
$$
Here $v_{\rm owner}$ denotes the shifted vertex, and $B$ is the volume cost of Section 5.16. We used only nonnegative remainders and $1/1.0008>.95$.

In test IA call the sum of the remainders after marking $Q'$. For every marked body the Low alternative of Section 5.16 holds with its reduced remainder $q'_e$ since $s\le1\le20q'_e$. For every unmarked body keep either valid alternative. The count $m$ of High choices can change, but it is still an integer. Therefore
$$
 S\le m+.625+20Q',\qquad m\le S+.093(.634)+20Q',
 \qquad 1.001S+Q'+R\le A_1+B.
$$
For $m\le4$ or $m\ge5$ respectively, elimination yields
$$
\begin{aligned}
 (20(1.001)+1)S+20R&\le20(A_1+B)+4.625 ,\\
 (20(1.001)-1)S+20R&\le20(A_1+B)-5+.093(.634) .
\end{aligned}
$$
In both cases $20/(20(1.001)\pm1)>.95$. Thus the same upper bound from Section 5.16 now applies to $S+.95R$. This retains both the $.00539$ saving and the $1.052$ coefficient on $B$. In either test and therefore in any mixture we may subtract $.95R$ from the previous upper bound on normalized deleted length. No volume coefficient, overlap bound or second-family term changes.

#### Face payments

We change the prism of Section 5.20 to one over $F_{.160}$ with height $.00000164$. If empty, use (16) with the new prism area and $Z(.49)$. The other margins exceed $2.510\rho$ and **flat_credit** checks the bound at height through $.001\rho$. If the prism is occupied, use slope cutoff $.00001936$. The height is less than $.085$ times this cutoff and their sum (height plus cutoff) is $.000021$. A larger slope runs into the face plane within $.085$ unless an edge intervenes. A slope at or below the cutoff still gives the required normal angle and height if the projection covers $F_{.075}$. Consequently the same choice of $x$ and all its bounds in Section 5.20 apply.

Use clearance tests at $j/1000$ for
$$
 j\in\{13,16,18,20\}\cup\{22,23,\ldots,37\}.
$$
The largest clear ball radius is now $.0222$, with $4(.0222)<.816$. The designated-cap argument at the smallest scale and the three-plane exclusion are unchanged. Use $.879$ for the lower projected side distance, $.371$ for the upper height and $2.129$ for the lower sum of two side distances, all in units of $\rho$. These inequalities follow from $.075-.0222$, $.000021+.0222$ and $.150-.0222$ respectively. As in Section 5.20 the vertex and length exclusions hold, since $.879>.838$ and only the nonnegative height region is needed. The truncation at $z=4$ is valid since $2(2.129)-.879<4(1.732)$. The recalculated **central_boxes** and **flat_credit** bounds give $D_i\ge.0495$, so we use (19) with $v=.0495$.

At the first obstruction track the same vertex through selected intervals up to scale $.054$. We still have $(1+D)(.054)<.075$ and $.9428(.075)>.054$. Thus the selected vertex is not one of the original body, the shifted center projects inside the face, and its three other margins stay positive. The largest margin is beyond every sphere used here since $3(2.6)(.054)<.816$. The bounds on height, projected displacement, two side distances and half chord in Section 5.20 continue to hold. In particular the estimate for the displacement at a given level uses only the original obstruction, even if intermediate levels are skipped.

#### Scale intervals and total

In **reserved_gain** the two dictionaries give bounds on $1000v$, checked by **tracked_boxes** for both tests. They are indexed by the first obstructed scale in thousandths.

* In **table** start at $j$ and advance by two thousandths, shortening the final interval to end at 38. Use the full value $v$ as in Section 5.20.
* In **tails** start at 38. Advance by one for $22\le j\le34$ and two otherwise, ending the interval starting at 40 at 41 in either case. Skip to 42 and then continue at the same step size while entries remain. Use $.95(v-.051)$ on each of these intervals. The skipped interval contains the entire plateau of Section 5.13 since $41(50000)<k_1<k_2<42(50000)$. Outside that interval the increments used in the sum are at least the original cubic increments. No further levels are claimed.

Apply the integral lower bound of Section 5.12 on each selected interval with its indicated value. Combine this sum with the last preceding clear ball if present. As before the all-clear case uses just the last ball, and the empty prism uses no ball. The least payment over these 22 cases is at the first obstruction $.030$. The checked lower bounds in units of $10^{-12}$ are as follows.

| Case | Lower bound | Case | Lower bound |
|---|---:|---|---:|
| Empty prism | 5,078,171 | .028 | 4,640,239 |
| .013 | 5,730,418 | .029 | 4,635,260 |
| .016 | 5,307,915 | .030 | 4,608,600 |
| .018 | 5,166,409 | .031 | 4,615,085 |
| .020 | 4,882,334 | .032 | 4,623,966 |
| .022 | 4,910,965 | .033 | 4,677,236 |
| .023 | 4,941,701 | .034 | 4,731,866 |
| .024 | 4,867,879 | .035 | 4,703,336 |
| .025 | 4,795,949 | .036 | 4,809,349 |
| .026 | 4,741,880 | .037 | 4,982,786 |
| .027 | 4,696,414 | All clear | 4,819,217 |

The nonpositive margin at a charged point or shifted center still determines the original face uniquely. Consequently each deduction used in $R$ is made at most once, even with all failed faces considered together. We replace the entire face payment of Section 5.20 by
$$
 \frac45\frac{4607000}{10^{12}}=\frac{3685600}{10^{12}}
$$
per body. The rest of the bound is unchanged. By (15) and the same passage to the large-volume limit this gives a minimum empty fraction of $1/17017$ for all orientations and translations.

### 5.22. Measuring the gap in layers

Keep the face test of Section 5.20 and the count $f\ge4N/5$. Replace the entire payment of Section 5.21, retaining its rule for reserving amounts above $.038$. We first prove a pointwise height estimate when no other edge comes sufficiently close. We also use several concentric balls at once when such an edge exists.

#### The height at a point controls all three corners

Write $u=.075$, $H=.000012$, and let $A=\sqrt3/2-3u$ be the altitude of $F_u$, so $.64<A<.642$. Consider a failed face $F$ of body $i$. Suppose there is no point of an edge of any other body at height in $[0,H]$ over the closed triangle $F_u$. We claim that the open normal segment above any point $p$ of its interior is empty up to height
$$
 .000018(d-u),
$$
where $d$ is the least distance from $p$ to the sides of $F$.

Indeed the least barycentric coordinate of $p$ in $F_u$ is $b=(d-u)/A$. A hit below the stated height gives a first hit below $Hb$ since $.000018 A<H$. Work with strictly separated bodies as before. The first hit is in the interior of a face with outward normal pointing partly down. Write its plane as an affine height function $h$ over the face plane of $F$. Trace the three segments from $p$ to the corners of $F_u$, using the projection of the whole hit triangle, regardless of any change in which body is met first elsewhere.

On each segment either the projection reaches the corner, or it ends at a projected edge. Along the part inside the projection, the plane stays positive by separation, since reaching zero puts a point of the other body on $F$. In the second case that edge height exceeds $H$. The continued affine height at the corner then also exceeds $H$, because the starting height is less than $H$. Therefore all three affine corner heights are nonnegative. If any were at least $H$, their barycentric average would be at least $Hb$, impossible.

It follows that the entire inset is in the projected triangle by convexity, with all heights below $H$. The width of an equilateral triangle in any direction is at least its altitude. For instance one of the three side directions, up to sign, is within $\pi/6$ of that direction. Thus the slope norm is less than $H/A<.000020$ by taking the width along the gradient. This gives both the angle and height requirements of Section 5.20 and contradicts failure. The argument uses only one probe at a time, so different probes may encounter different tetrahedra.

Use fifteen disjoint height intervals. Start with $d_0=u$ and take $d_j=.105+.010(j-1)$ for $1\le j\le15$. Above $F_{d_j}$ use the heights between $.000018(d_{j-1}-u)$ and $.000018(d_j-u)$. Boundaries of the intervals have zero volume. The projected margins give other inward margins at least $.9428d_j$, and the height is less than $.001\rho$. As in (16) use **flat_credit** with these lower margins in units of $\rho$, rounded down to thousandths, and use $Z$ from Section 5.12. The area lower bound is $.433(1-3.466d_j)^2$. Summing gives the first alternative in **layered_gain**.

#### Concentric balls in the edge case

Otherwise fix one edge point $x$ over $F_u$ at height in $[0,H]$. Test the scales $r=j/1000$ for all integers $13\le j\le35$. At each clear scale Section 5.12 still gives at least $.0299$ void fraction in the ball of radius $R_j=.6r$ about $x$, since $371H<R_{13}$ and the largest ball is smaller than in Section 5.21.

In units of $\rho$ use lower bounds $m_0=(u-R_j)/\rho$ and $s_0=(2u-R_j)/\rho$ on single and paired projected side distances, rounding both down to thousandths. Use the upper bound $(H+R_j)/\rho$ on height rounded up. The exclusions of Section 5.21 apply since $m_0>.838$. For nearest projected distance $m<1$ use **central_boxes** as before, with the same valid truncation at $z=4$ since $2s_0-m_0<4(1.73205080)$. For $m\ge1$ use **pair_boxes**. No edge length contributes, and if the height is $a$, the two next inward margins are at least
$$
 \sqrt{8/9}\,m+a/3,\qquad
 \sqrt{8/9}\max(m,s_0-m)+a/3.
$$
We may first reduce $m$ to $s_0/2$ when it is larger, since both actual distances are then at least $s_0/2$. The upper endpoint is rounded up. As in Section 5.11 use lower margins and upper height for the sphere estimates, and a single cap at the lower height for the volume cost. The program subdivides in $m,a$, using the lower $m$ for increasing terms and upper $m$ for the decreasing term.

The two checks give $D_i\ge v_j$ throughout the void in each ball, where
$$
 1000v_j=102-j\quad(13\le j<35),\qquad 1000v_{35}=66.
$$

Let $n$ be the last clear index before the first obstruction, or $35$ if all scales are clear. Write $V_j$ for the void volume in the corresponding ball and $B_j=.0299(4\pi/3)R_j^3$, with $V_{12}=B_{12}=R_{12}=0$. For $c_j=Z(v_j)$ the integral of $Z_i$ on this void is at least
$$
 \sum_{j=13}^n c_j(V_j-V_{j-1})
 \ \ge\ \sum_{j=13}^n c_j(B_j-B_{j-1}).
$$
The first sum uses disjoint shells. In the difference of the sums the coefficient of $V_j-B_j$ is $c_j-c_{j+1}$ for $j<n$ and $c_n$ at the end. All are nonnegative. No lower bound on the void fraction of an individual shell is required. If the first scale is obstructed, both sums are empty. Multiplication by $L/P$ gives the contribution called **cap** in the program.

#### Limit the sideways displacement of a shifted vertex

At the first obstructed index $j$ take the vertex of Section 5.20. Continue to use (20) with the changes of Section 5.20, but retain the vertical component of the displacement. In a scale interval $(l,h]$ in thousandths, write
$$
 s=.306+.694j/l,\qquad p=75/h.
$$
In units of the current scale, the shifted center lies within $s$ of $x$ and the height of $x$ is at most $.002$. If the lower box height of the center is $a\ge .101$, the projected displacement is at most
$$
 t=\sqrt{s^2-(a-.002)^2}.
$$
Thus **curved_boxes** uses
$$
 m\ge p-t,\qquad m_2\ge(k+1)p-km-t\sqrt{k^2-k+1}
 \quad(1\le k\le11).
$$
Round $s$ up and $p$ down as before. Use the unshortened upper $m$ for the second constraint and round the roots up. Values beyond $m=3$ are treated as in Section 5.20, with the lower cutoff for $m$ clipped at $3$. Both side margins there are beyond the spheres even at $m=3$, and neither volume cost nor the chord needs a larger value.

Each row of **table** in **layered_gain** begins at $l=j$, advances in steps of one thousandth, and skips $(41,42]$ in these units. Each integer supplies a lower bound on $1000v$ in the two tests. Use $v$ up to $38$ and $.95(v-.051)$ thereafter exactly as in Section 5.21, stopping at the end of each list. Only one vertex is used per failed face at any given level.

#### Minimum and endpoint

The checker tests 581 intervals in the vertex rows. It combines each row with the concentric balls strictly preceding its obstruction. Here are lower bounds in trillionths of the units of (15).

| Case | Lower bound | Case | Lower bound | Case | Lower bound |
|---|---:|---|---:|---|---:|
| Layers | 7,474,204 | .021 | 5,892,117 | .029 | 6,059,669 |
| .013 | 6,164,911 | .022 | 5,878,985 | .030 | 6,141,066 |
| .014 | 6,355,437 | .023 | 5,870,281 | .031 | 6,239,889 |
| .015 | 6,241,789 | .024 | 5,881,438 | .032 | 6,370,533 |
| .016 | 6,194,450 | .025 | 5,902,787 | .033 | 6,525,320 |
| .017 | 6,105,985 | .026 | 5,933,148 | .034 | 6,708,963 |
| .018 | 6,034,826 | .027 | 5,979,840 | .035 | 6,916,258 |
| .019 | 5,971,020 | .028 | 5,989,195 | All clear | 6,266,741 |
| .020 | 5,929,896 | | | | |

As before, the nonpositive margin identifies a unique face of the original body in each accounting. A given failure uses either the layers alone or the clear balls with the vertex term where available. The two latter terms use different remainders in (15). We may therefore replace the previous contribution per body by
$$
 \frac45\frac{5865000}{10^{12}}=\frac{4692000}{10^{12}} .
$$
The other terms are unchanged. Applying (15), dilation and passage to the limit as in Sections 5.8 and 5.11 gives a minimum empty fraction of $1/16992$ for arbitrary translations and rotations.

### 5.23. Integrating rotations along the edge path

Enlarge the inset distance from $.075$ to $.079$. The central triangle required for coverage becomes smaller, which makes it harder to guarantee failures. We will retain $f\ge4N/5$ by bounding the combined motion from spins and slides. A single spin can help a proposed separating direction most at just part of the path.

#### Motion of two faces and possible returns

Keep the angle and height thresholds of Section 5.20. With $u=.079$ the same calculations give
$$
 \gamma<g_0=.236,\qquad
 d\le A-t\gamma \ \text{or}\ d\le B-t\gamma,\qquad
 A=.0913,\quad B=.158001,\quad t=.385
$$
for reciprocal or unilateral links respectively. Here and below the scalar $B$ in a slide bound is distinct from the reflecting map. The checker **integrated_fan** makes the same polynomial comparisons as **projected_fan**, including $.25+g_0/8<.28$. The centroid distance bound becomes $.159$, and $.160$ suffices for the projected displacement in the uniqueness argument. The motion of the centroid by the two reflections is still at most $.00005$ and the tilt is at most $\eta=.000021$.

Suppose there are five transitions with at most one unilateral occurrence. Write $\Gamma=\sum\gamma_j$ and $s=4A+B-t\Gamma$. The sum of slide lengths is at most $s$. If the last body equals the first, the three-step return alternative of Section 5.19 is impossible by $3(B+.00006)<.816$. The five-step alternative still requires $.408(.93)<s+5(.00006)$, forcing $\Gamma<.38$. The permutation of the vertices must still be trivial. The projected motion in the plane perpendicular to the ideal edge is at most $.38^2/2+5\eta$, less than the required $\sqrt{4/243}$. This excludes a return.

The rest of this historical walk estimate is in the linked revision 74. The final face sum does not use this count.

#### New payments

Repeat Section 5.22 at $u=.079$, $H=.000012$. The inset altitude is between $.628$ and $.630$, so we may use $.000019(d-u)$ since $.000019(.630)<H<.000020(.628)$. Take 37 layers with $d_0=u$ and $d_j=.095+.005(j-1)$ for $1\le j\le37$.

Use clear scales $j/1000$ for $j=11$ and $13$ through $37$. We still have $371H<.6(.011)$, $H/.011<.002$ and the largest radius is $.0222$ as in Section 5.21. Use **pair_boxes** and **central_boxes** with the new $u$ and lower bounds
$$
 1000v_j=\min(110,\lfloor(384-4j)/3\rfloor).
$$
The first two rates are equal. The summation in Section 5.22 uses successive selected radii, starting at zero, and permits equal rates. All depth and truncation checks use the new inset. For a first obstruction, **arc_boxes** is the calculation of **curved_boxes** with $p=79/h$. The old displacement and side margin safeguards only improve. The new rows of **integrated_gain** use the same interval rule as before and cover 699 intervals.

The layer case gives at least 7,711,780 trillionths and the all-clear case gives at least 8,901,106 trillionths. Among the 26 first-obstruction cases, the least bound is at $.021$, giving at least 7,516,120 trillionths. The same uniqueness and separate remainders permit a new per-body term in place of the one in Section 5.22,
$$
 \frac45\frac{7515000}{10^{12}}=\frac{6012000}{10^{12}} .
$$
The rest of (15) is unchanged. The finite-family argument and the same passage to the limit give a minimum empty fraction of $1/16958$ with all orientations and translations allowed.

### 5.24. Two points on one foreign edge

We keep the failure test at $u=.079$ and the count from Section 5.23. Instead of applying the payment there immediately, we first inspect the smaller triangle $C=F_{.085}$, at heights from zero to $H=.000008$ over the failed face $F$. As before we use a strictly separated finite family.

#### A low edge point over the smaller triangle

If a foreign edge has such a point, repeat the edge calculation of Section 5.23 at that point. Retain the same concentric-ball bounds since we have greater depth and a lower height ceiling. In the shifted-vertex calculation **deep_boxes**, use $p=85/h$ in place of $79/h$, by the same displacement argument. The rows in **two_points** use exactly the interval convention of Section 5.23. The minimum including all clear is at least 8,786,911 trillionths.

#### A mean gap when no single low plane covers the smaller triangle

Now suppose no foreign edge has such a point, including at the boundary of $C$ or of the height interval. If there is a downward facing foreign triangle whose projection covers $C$ and whose height on $C$ stays in $[0,H]$, proceed to the next case. Otherwise let $g(p)$ be the first hit height over $p\in C$, clipped at $H$, using $H$ if there is no hit. We claim that for every concentric inset $D=F_d\subset C$,
$$
 \int_D g(p)\,dp\ge (H/3)\operatorname{area}(D). \tag{29}
$$

Take any face giving a first hit strictly below $H$ over some point of $C$. The hit is in its relative interior and the outward normal must have negative component along the upward ray. Extend its affine height $h$ to the entire plane. From this initial point trace the segment in projection to any point of $C$ where $h\le H$. The height stays at most $H$ along the segment. Exiting the projected triangle would require either an edge at a height in $[0,H]$ or first reaching zero height, contradicting separation. Thus the whole set $C\cap\{h\le H\}$ is covered by this face in its relative interior. In particular the affine heights are positive everywhere on $C$, and some corner has height at least $H$ by the case assumption.

For each such active face, the plane is lowest among the active planes everywhere in $C\cap\{h<H\}$. Indeed it was strictly lowest at its initial hit, by the preceding coverage argument. Any reversal in the order between this plane and another active one requires equality somewhere on a segment within this region. Equality there would give a common point of the actual triangles. Distinct bodies are strictly separated, and distinct faces of one body can intersect only at an edge or vertex. Consequently the regions of active faces below $H$ are disjoint and $g=h$ on each of them.

For each active plane meeting $D$ below $H$ consider the convex polygon $D\cap\{h\le H\}$. If it is all of $D$, the mean is the height at the centroid of $D$. This is also the centroid of $C$, where the average of the three corner heights is at least $H/3$. Otherwise triangulate the polygon from a point of its boundary on the line $h=H$. Each triangle has one height $H$ and the other two nonnegative. Its mean is the average of the three vertex values. Summing these integrals, ignoring boundaries and zero-area pieces, and using $g=H$ on the remainder gives (29).

Use the 37 depths of Section 5.23. At depth $d_j$ take $c_j=L Z(v_j)/((88/21)\varepsilon)$ using **flat_credit** for $v_j$ as in Section 5.23, with $c_0=0$. The prices are nondecreasing and valid throughout the columns since $H<.001\rho$. On each column we can use all the price differences for the insets containing its base, since their sum is the last applicable price. Therefore (29) gives a contribution at least
$$
 \frac H3\sum_j (c_j-c_{j-1})\operatorname{area}(F_{d_j}).
$$
The program uses the same area bounds as before and gets at least 15,874,027 trillionths.

#### A low plane that covers the smaller triangle

In the remaining case let $G$ be the covering triangle and $P$ its orthogonal projection onto the plane of $F$. Its slope norm is at most $H/.61<.000014$ by the minimum width of $C$. Every point of $F_u$ is within $2(.085-u)=.012$ of $C$, as seen by matching corners and taking convex combinations. The affine height is therefore at most $H+.012(.000014)<.0000105$ there. It is strictly positive on $P\cap F_u$ by separation and connectedness. The projection cannot contain $F_u$, since then all the success conditions would hold.

Decrease the inset distance from $.085$ toward $u$ until the last contained triangle $F_v\subset P$, so $u<v\le.085$. A supporting line of a side of $P$ touches $F_v$ at some vertex $x_0$ of $F_v$, including the possibility of an entire side of contact. The point $x$ of $G$ above $x_0$ is on a foreign edge. We show that this edge continues, in a suitable direction, to a point $y$ whose projected distance from $x_0$ is $.048$, with foot in $F_{.066}$.

First bound the side directions. By the reflection and containment estimate of Section 5.20 at inset $.085$, the comparison triangle in the plane has spin less than $.269$. Indeed the upper bound on $T$ is negative at $.269$ and the support factor increases up to $\pi/3$. The direction of any projected unit side differs from its direction in that comparison triangle by less than $.00001$ radians. To see this, the change of the side vector is at most the difference of endpoint heights in absolute value times $\tan(\alpha/2)$, less than $.000014^2$, by linearity of the tangential correction in Section 5.10. Normalizing changes the vector by at most that much again. The two triangles have the same planar orientation under the correspondence, since projection and reflection agree on the line direction common to their planes, and the other tangential factor is positive. Equivalently the restriction of orthogonal projection relative to the reflected triangle has factors $1,\cos\alpha$.

Thus each projected outward side normal is within $.270$ of a corresponding outward side normal of $F_v$. At a contact vertex the supporting normal is in the cone of the two incident side normals. The third normal is at angular distance at least $2\pi/3$ from that cone on the unit circle. Select the corresponding incident side and the unit direction along it from $x_0$ to its other endpoint $q$. Orient the supporting line of $P$ to make angle at most $.270$ with this direction.

The triangle $P$ is acute. Each dot product of the two side vectors from a vertex was $1/2$ before projection and changes by at most $.000014^2$. Hence the orthogonal foot on the supporting line of any point of $P$ lies on its side segment, by projecting the three vertices and using convexity. In particular the foot of $q$ lies there at forward distance at least $.70(.96)>.048$ from $x_0$ by the side length of $F_v$ and the angle bound.

The step of $.048$ on the supporting line reduces the distance to the selected side of $F_v$ in signed coordinates by at most $.270(.048)$. The distance to its other incident side increases since $.270<\pi/3$. The third side is initially at least $.61$ away in the coordinates of $F_v$. Thus in the original face $F$ all projected distances at the new point exceed $.079-.270(.048)>.066$. For its height, if the foot lies outside $F_u$, the earlier upper bound there need not apply. Instead use distance to $C$ at most $.012+.048=.060$ by going back through $x_0$. This gives the upper bound $H+.060(.000014)<.0000105$. Positivity follows along the edge by separation since the whole projected segment stays in $F$. We have proved the claim about $y$.

#### Keeping both payments

Use Section 5.23 at $x$ as before. Its contribution is at least 7,515,000 trillionths. For first obstructions at $.027$ or later, including all clear, the additional check on the last rows there gives at least 7,759,000 trillionths in total at $x$.

Test $y$ only at scale $.019$, using Section 5.12. If clear, add (19) with $v=.046$ and ball radius $.0114$. This ball is disjoint from all the balls at $x$, since $.0114+.0222<.048\le |x-y|$.

If obstructed at $y$, select a shifted vertex at that scale.

* If the first obstruction at $x$ has scale $r\le.026$, the two vertices are distinct. Otherwise $.048\le |x-y|\le r+.019+D|r-.019|$ with $D=359/1174$. The right side increases with $r$ and is at most $.026+.019+.306(.007)<.048$. Use the selected vertex at $y$ on $(.019,.030]$, with common lower gain $.970$ by Section 5.12.
* For the later rows at $x$, use the selected vertex at $y$ only on $(.019,.026]$, with gain $1.480$. Even if it is the same vertex, the levels do not intersect those charged at $x$.

These savings are allowed simultaneously since they concern distinct vertex-level pairs for this face. The uniqueness of the nonpositive margin rules out reusing a pair for a different face of this body. All clear-ball contributions concern the separate integral remainder.

The three alternatives in this last case give respective lower bounds of 8,119,604, 8,126,170 and 8,207,165 trillionths. Taking the minimum over all cases, replace the contribution per body of Section 5.23 by
$$
 \frac45\frac{8115000}{10^{12}}=\frac{6492000}{10^{12}} .
$$
With all other terms unchanged, (15) and the previous limit argument give a minimum empty fraction of $1/16946$ for unrestricted rotations and translations.

### 5.25. Eight spheres at the last levels

This section records the [earlier calculation](https://github.com/bjquinn/open-math-agents/commit/21fff12966295a70136f8daf9c9ed23b813fbb8a). The current verifier uses Section 5.26 in place of this comparison.

The last $n-i_1=1,248,808$ levels use test I alone. Here $i_1=2801192$, $n=4050000$, $d=50000000$ and the ordinary physical trim is $2r_j$. We can spend a little more of the available volume allowance on just these levels. This reduces the constant in the bound for deleted length.

At a shifted vertex use the local units of test I. Let $F_3$ be the sum of occupied sphere fractions for a single other body with these radii and coefficients.

| Radius | .13 | .64 | 1.18 | 1.62 | 2.01 | 2.12 | 2.32 | 2.40 |
|---|---|---|---|---|---|---|---|---|
| Coefficient | .0454 | .1740 | .5208 | 1.4502 | 1.2035 | .5491 | 1.7164 | 1.6063 |

With the original broad indicator $b_0$ of Section 5.1, the ordinary length $w$ and volume fractions $V,V_s$ at radii $.75,.25$, the new comparison is
$$
 F_3+.0017 b_0\ \ge\ w/2+2.112V+.161V_s .
$$
The verifier uses the subdivisions of Sections 5.2 through 5.4 with the sharper end-plane estimate of Section 5.15. It visits 26,583 boxes for zero length and 719,901 for positive length, counting subdivisions. The largest radius remains $H=2.40$, so the same plane exclusions hold. For a positive length the lower bound on the retained end threshold is $.81649658(2-b+w)-(x+y)/2$ with $b$ the half chord on the edge line. Both end thresholds exceed $.215$ since $.816(2)-1>.215$. Thus the edge boxes may use the allowance when $-x\le.110$ and $y\ge.215$ throughout. For zero length the other three thresholds must all be at least $.215$ for the allowance. As for test IA in Section 5.5, each retained intersection is evaluated on its own sphere, including the two radii below one. All eight radii exceed $D/3$.

Let $v_{0,3}$ be the lower bound on the weighted owner fraction for these spheres, computed by rounding its three incident thresholds down as in test I. Keep the upper owner volume bounds $v_1,v_s$. Summing over the other bodies, their sphere fractions at each radius sum to at most one minus the owner fraction. Their volume fractions sum to one minus the owner and void fractions in each ball. At most one gets the broad allowance. Thus the deleted length at this vertex is at most
$$
 2r_j\left(A_3+2.112U_j(v)+.161 U_{s,j}(v)\right),\qquad
 A_3=7.2657+.0017-v_{0,3}-2.112(1-v_1)-.161(1-v_s)<4.847500 .
$$

**Paying for the volume terms.** Since $2.112\le.978(2.16)$ and $.161\le.978(.165)$, the new variable part costs at most $.978 B'_j(v)$. In the pointwise calculation of Section 5.16 replace only the last rate $.93$ by $.978$. With $c=(.93+3(1.052))/4$ and $\mu=(k_2/k_1)^3$ this gives
$$
 c\{\mu(k_1-k_0)+i_b-k_2\}+1.052(i_1-i_b)+.978(n-i_1)<n-k_0-195 .
$$
This uses the same uniform upper bounds per level at each active vertex, also for points belonging to only a subset of the balls. All mixed levels and both earlier rates are unchanged.

**Change in the sum.** The extra end band is absent here since $i_b<i_1$. The face payments using remainders stop by $.054d<i_1$, so none uses a remainder of the test we replace. The second family and the overlap estimates are unchanged. We sum the length improvements directly against the nonnegative weight increments. This does not require the improved lower estimates for length to be monotone across the change of test. Since $M(j)-M(j-1)=j(j^3-(j-1)^3)$, the gain inside the factor $NP$ in (15) is
$$
 \frac8d\left(\frac{\sigma}d\right)^3
 \left(\frac{A_0}{1.0008}-A_3\right)
 \bigl(M(n)-M(i_1)\bigr)>\frac{958567}{10^{12}} .
$$
Here $A_0/1.0008$ is the constant already used after Section 5.15. The final ratio in Section 5.8 now gives a minimum empty fraction greater than $1/16922$.

### 5.26. How long a void point stays in a moving ball

Replace the test of Section 5.25 on exactly the same levels. The current program checks this replacement directly. It does not use the preceding eight-sphere comparison or its gain. The two balls measuring void volume move along the inward altitude from the true vertex. The smaller one moves faster than its radius grows, so a fixed void point cannot belong to it at all levels. This lets us increase the volume coefficients in the comparison.

**New test.** Use the same notation as in Section 5.25. Let $F_4$ be the weighted sum for one body with the following data.

| Radius | .13 | .15 | .55 | .64 | 1.18 | 1.62 | 2.01 | 2.12 | 2.32 | 2.40 |
|---|---|---|---|---|---|---|---|---|---|---|
| Coefficient | .0555 | .0757 | .5970 | .2744 | .6780 | 1.4447 | 1.4450 | .2001 | 2.7120 | .6849 |

The comparison is
$$
 F_4+.0017 b_0\ge w/2+2.985V+.181V_s .
$$
The largest and smallest radii, trim and broad allowance are the same as in Section 5.25. For positive length use exactly the subdivision method there with these data. It visits 1,559,979 boxes including splits. For zero length use Section 5.4 with two improvements, visiting 87,525 boxes including splits. Write the retained halfspaces in local units as $n_i\cdot z\le u_i$, with outward unit normals of mutual dot product $-1/3$.

* **A point too close to the shifted vertex.** Let $-A,b,c$ be the three lower thresholds on a box. In particular $b\ge-A$. The nearest point satisfying the first two constraints has squared norm $A^2+(A-3b)_+^2/8$. Its dot product with either remaining normal is $A/3$ when $b\ge A/3$ and $(A-b)/2$ otherwise. Indeed the point is $-A n_1$ in the first case. In the second it is $-p n_1-q n_2$ with $p=(9A-3b)/8,\ q=(3A-9b)/8$, obtained by setting both constraints to equality. When $c$ exceeds or equals both possible dot products this point lies in the other body for every parameter in the box. If its norm is strictly below $D/3$, it lies in the interior of the owner. This contradicts interior disjointness even for a point on the other body's boundary, since that body is the closure of its interior. Skip such boxes.
* **A ball removed by the third plane.** Let $-a_0,e,f$ be the upper thresholds and $h'$ either volume radius. In the ordinary two-plane volume bound the third constraint is absent. Put
$$
 q=\max\{0,\min((h'-3\max(a_0,-e))/4,(h'-f)/2)\}.
$$
  If $q>0$, the open ball of radius $q$ centered at $(h'-q)n_3$ lies in the volume ball and on the excluded side of the third plane, since $h'-2q\ge f$. Its first two projections are at most $q-(h'-q)/3\le-\max(a_0,-e)$. Subtract $(q/h')^3$ from the two-plane upper bound and take the minimum with the other bounds. The integer calculation rounds the radius and subtracted volume down. Both improvements are confined to this new zero-length test.

With the lower owner bound $v_{0,4}$ the new constant in the deletion estimate is
$$
 A_4=8.1673+.0017-v_{0,4}-2.985(1-v_1)-.181(1-v_s)<4.839427 .
$$
Thus the physical length lost at a shifted vertex is at most $2r_j(A_4+2.985U_j(v)+.181U_{s,j}(v))$.

**Pointwise volume calculation.** Write $u=j/n$, $r_j=u r_*$, $x=|y-v|/r_*$ with $v$ now the true vertex and $y$ a void point. The shift has length $Dr_j$. Set
$$
 a=D+.75,\qquad b=D+.25,\qquad c=D-.25>0 .
$$
The outer measurement can include the point only for $u\ge x/a$. The inner measurement requires $x/b\le u\le x/c$. These necessary conditions follow from the triangle and reverse triangle inequalities. Classify an active vertex as close whenever $x\le b$, even if none of its inner balls contains $y$. This extension of the close count in Section 5.6 is valid because $b r_*=.75\rho$ and the additional $.0105$ in test II follows from that distance alone. In particular it still excludes positive intervening edge length. The second family's additional vertex allowance and the remainders of Section 5.7 remain separate.

Use these three bands $(l,h']$ of $u$ with coefficient bounds $P,Q$ including the higher weight increments.

| Band | $P$ | $Q$ |
|---|---:|---:|
| $(0,k_0/n]$ | $1.009(2.16)$ | $1.009(.165)$ |
| $(k_0/n,i_1/n]$ | $1.062(2.16)$ | $1.062(.165)$ |
| $(i_1/n,1]$ | $2.985$ | $.181$ |

Indeed $\mu<1.009$ and $1.009(1.052)<1.062$ cover the earlier weights and mixtures, even counting the plateau at positive cost. For each band the proportions of all $n$ levels that can charge the point are at most
$$
 W=\max(0,h'-\max(l,x/a))+1/n,\qquad
 W_s=\max(0,\min(h',x/c)-\max(l,x/b))+1/n .
$$
For far vertices set $W_s=0$. The added $1/n$ covers rounding at both ends of a closed interval. By the per-level bound of Section 5.6 the total cost from this vertex at the point is at most
$$
 6\varepsilon r_*(\sigma/.75)^3
 \sum_{\text{bands}}(PW+27QW_s).
$$
The factor $27$ is the inverse volume ratio. Within each of $[0,b]$ and $[b,a]$ this upper bound is piecewise affine. All breakpoints are products of a band endpoint with one of $a,b,c$. Indeed the low and high ends change only at such products, and $x/b\le x/c$ for $x\ge0$. The program checks every product in each range, including both formulas at the boundary. In units of $10^{-9}$ the costs are below 7,276,000 for close vertices and 1,442,289 for far vertices. They fit $.0155 L/(1+\lambda_2)$ and $.005 L/(1+\lambda_2)$ respectively.

In the integrated argument use the actual sum of these first-family charges at each point in place of $P_0 k+P_s k_s$. The bounds just proved pay for that sum out of exactly the same test II bonuses. The denominator adjustment and convolution cancellation of Section 5.8 therefore continue to hold. The second family still uses its own original coefficients. The face payments and the end-band calculation are unchanged for the reasons in Section 5.25.


**A shorter budget check.** In units of $1/(2348d)$, where $d=50000000$, the true vertex distance must lie between $131j$ and $1305j$ for the small ball at level $j$. For first and last such levels $l,m$ we have $131m\le1305l$ and $m\le4050000$. Therefore $m-l+1\le3645000$, including both endpoints. Even charging both terms throughout all three bands, then removing just $27(.165)$ at each of the at least 405,000 missed small levels, gives a rate at most
$$
 \frac{1900000(1.009)(2.16+27(.165))+901192(1.062)(2.16+27(.165))
 +1248808(2.985+27(.181))-405000(27)(.165)}{4050000}
 < 6.677.
$$
At a far vertex the outer ball can reach only levels with $2479j\ge1305n$, hence at most the last half. Its rate is at most $2.985/2<1.493$. Multiplying $6.677$ and $1.493$ by $6\varepsilon r_*(\sigma/.75)^3$ gives less than the close and far allowances respectively. This verifies the budget without using the breakpoint computation.

In the gain formula at the end of Section 5.25 put $A_4$ in place of $A_3$. This single replacement gives a gain over Section 5.24 greater than $1952295/10^{12}$ and a final minimum empty fraction greater than $1/16897$.

### 5.27. A larger clear ball and the end of an edge

Use the same failures, geometry and three alternatives as in Section 5.24. We change the payments at points over the insets $.079$ and $.085$, including the second point at projected distance $.048$. The formula of Section 5.26 for the last levels remains valid. Here we also keep some of the remainder from its ten-sphere test. In particular the new use of that remainder **starts after** the last mixed level.

#### Why the broad face permits a larger clear ball

Let $x$ be one of our points on a foreign edge over face $F$. Let $r$ be a clear scale in the sense of Section 5.12, with $.010\le r\le .037$. The height of $x$ above $F$ is at most $.000012$ and the projected depth at least $.066$. Put
$$
 R=.694r,\qquad D=359/1174 .
$$
We claim that at least $.0299$ of the ball of radius $R$ about $x$ is empty. As in Section 5.12, the owner gives a centered wedge $K$, since its other planes are beyond $.816r$. Body $i$ gives a cap with plane distance less than $R/371$, since $.9428(.066)>R$. The fourth plane of any other body can be ignored, since $4R<.816$. We show that every such piece in the ball is a cap or a wedge up to boundaries. It then suffices to apply the first designated-cap row exactly as in Section 5.12, with the same two rank comparisons. This argument only concerns a clear scale, with all shifted vertices at distance greater than $r$.

Use units $r$ temporarily and write $R_0=.694$. For a three-plane piece use Section 4.1. If the nearest point is its vertex, its distance is greater than $1-D>R_0$. For a nearest edge, (4) and convexity as in Section 5.12 give the two expressions
$$
 p^2+Dw+D^2,\qquad
 p^2+\tfrac32(R_0-w/2)^2-2D(R_0-w)+D^2 .
$$
Taking $p=0,R_0$ and $w=2p/3,1.155p$ gives upper bounds less than 1. This contradicts clearance.

It remains to handle a nearest face. Now take units $R$, inward margins $-a\le b\le c$ with $a/3\le b$ and $0\le a<1$. If the third plane is redundant inside the first cap in the ball, we are done. Otherwise
$$
 c\le C(a)=
 \begin{cases}1 & a\le1/3,\\
 a/3+\sqrt{8(1-a^2)/9}&a>1/3 .
 \end{cases}
$$
This is the maximum of the third outward projection in the first cap, since the two outward normals have dot product $-1/3$.

For $a<.57$ we also have
$$
 b\le 5a/3+.006. \tag{30}
$$
To see this, let $e$ point into the first plane's body normally. The disk on that plane centered at $ae$ of radius
$$
 l=\min\{\sqrt{1-a^2},(3b-a)/\sqrt8\}
$$
lies in the body. Both remaining inequalities hold there since $c\ge b$. Put $s=\sqrt{a^2+l^2}$. The broad face of body $i$ gives the cap $u\cdot X\le -q$ with $q\le1/371$. By Section 1.3 there is a polar direction $v$ of $K$ with $v\cdot X\ge0$ on the disk, and $\angle(u,v)\ge\theta-\arcsin q$. Indeed separation uses the entire actual convex piece in this ball against the infinite open wedge. Also $u\cdot X\ge-q$ throughout the disk.

If $l=0$ then (30) holds immediately. Otherwise $s/\sqrt3\le a+q$. For a proof, suppose the opposite. Then $a/s,q/s<1/\sqrt3$, so $l/s>\sqrt{2/3}$. In particular $se$ lies in the piece, since the other two outward projections there are $s/3<b\le c$. This supplies an angle restriction in addition to the disk. Write $\beta=\arcsin(a/s)$ and $\eta=\arcsin(q/s)<\pi/4$. For the angle $\gamma$ from $e$ to $u$, the disk gives $\sin(\beta-\gamma)\ge-q/s$ and the point $se$ gives $\gamma\le\pi/2+\eta$. Therefore $\gamma-\beta<\pi-\eta$ and $\gamma\le\beta+\eta$. The angle to $v$ is at most $\beta$ by the same argument with zero offset. It follows that $\theta\le 2\beta+\eta+\arcsin q\le 2(\beta+\eta)$. Since $\beta,\eta<\pi/4$,
$$
 1/\sqrt3=\sin(\theta/2)\le\sin(\beta+\eta)\le(a+q)/s,
$$
a contradiction. Thus $s\le\sqrt3(a+q)<1$ when $a<.57$. Substitution of $l=(3b-a)/\sqrt8$ into $l^2\le 2a^2+6aq+3q^2\le2(a+3q/2)^2$ gives (30).

The function **disk_clearance** uses intervals of width $.001$ in $a$ with endpoints $x,X$. For $x\ge.334$ use $X/3+\sqrt{8(1-x^2)/9}$ rounded up as an additional upper bound on $c$. For $X\le .57$ use $5X/3+.006$ as an additional upper bound on $b$, using the same strict argument also at $.57$. Both have lower bound $x/3$. At every corner of the resulting boxes,
$$
 \tfrac32 R_0^2(a^2+b^2+c^2-a(b+c)+bc)-2D R_0(-a+b+c)+D^2<.974527 .
$$
This is the squared shifted-vertex distance in units $r$, a convex quadratic. Thus a nonredundant third plane is impossible in this case as well.

#### The larger clear-ball payments

Use $j=11,13,14,\ldots,37$ and $r=j/1000$. In **integrated_gain** the revised ball radii are $.694r$, reaching $.025678$. The calculation of Section 5.23 still applies with these radii. In units $\rho$ the projected side distances exceed $.838$, the height for a void point is between zero and $.429$, and the lower bound on the sum of any two distances is $(.158-.694r)/\rho$, rounded down at $.001$. As before, at projected distances below one the bound on the sum is imposed by **central_boxes**, and above one by **pair_boxes**. Every face vertex is farther than $2(.838)\rho$ and every edge outside the face is still excluded by its normal depth on the trimmed part. The fourth plane is still farther than $2.68\rho$. The projected distances alone give the small-radius and band exclusions of Section 5.21. The calculation uses 11,124 boxes. The resulting **face_rate** bounds in thousandths are
$$
 112,109,107,106,104,102,101,99,98,96,95,93,92,90,89,87,86,84,83,81,80,78,77,75,74,70 .
$$
Use the nonincreasing rates and the differences of the cubes of the radii as in Section 5.22. Stop strictly before the first obstructed scale. If all are clear use the whole list. Over the deeper triangle the same bounds are available.

#### Saving length at later levels

Suppose the first obstruction is at $j/1000$ over $F_{u/1000}$, with $u=79$ or $85$. In addition to the previous savings through $.054$, use one row of **more_faces** for this $u$ with row index $k\ge j$. We may pick the row with the largest verified gain. If none is available this term is zero. All these rows have $k\le25$. Their entries are lower bounds in thousandths on a single body's remainder
$$
 F_4-2.985V-.181 V_s-w/2 \tag{31}
$$
from Section 5.26, omitting the nonnegative broad allowance. The first entry is used on levels with scale in $(.057,.060]$. Each subsequent entry covers the next $.003$ up to at most $.072$. This is after $i_1/d$ and there is no longer a plateau or a test mixture. In the notation of Section 5.26 use the same vertex as for the earlier obstruction. Body $i$ here is the body with face $F$ in the failure test. It cannot own the obstructing vertex since $(1+D)(.025)<.079$.

For one of these intervals $(l/1000,h/1000]$ center coordinates at the obstructing vertex shifted for the current level, in units of its scale. As in Section 5.20 the displacement from $x$ is at most
$$
 s=.306+.694k/l<.611 ,
$$
by moving the same vertex through the intervening shifts. Its projected foot stays inside $F$ since $.611(.072)<.079$. All other inward margins are positive by $.9428(.079)>.072$. Thus the center is normally outside $F$, and the normalized height $a$ is in $[.101,s+.002]$ by the inscribed ball and the bound on the height of $x$. Its planar displacement is at most $\sqrt{s^2-(a-.002)^2}$. Write $m\le m_2\le m_3$ for the three projected side distances. With $p=u/h$, the previous displacement inequalities give
$$
 m\ge p-\sqrt{s^2-(a-.002)^2},\qquad
 m_2\ge (i+1)p-im-\sqrt{(i^2-i+1)(s^2-(a-.002)^2)}
 \quad(1\le i\le8).
$$
The nearest side's inward margin is $b=\sqrt{8/9}\,m+a/3$ and the next is $c=\sqrt{8/9}\,m_2+a/3$. The fourth margin is beyond the spheres by $3(2.4)(.072)<.816$. For $m>3$ we can use $m=m_2=3$ since there is no length and both margins exceed $2.4$, so the truncation does not affect the two volume costs either.

Here is the extra constraint used in **late_face**. Let $B=\sqrt{\max(0,1-a^2-m^2)}$. At most one trimmed edge contributes positive length, by Section 5.3. No edge leaving $F$ can do so, by its normal depth. Since $m_3\ge1/(\sqrt{12}\cdot.072)>3$, the contributing edge, if any, must be one of the first two sides. The relevant half chord is at most $B$. Measure along that edge from the common endpoint of those two sides. The axial coordinate of the projection is either $(m+2m_2)/\sqrt3$ or $(m_2+2m)/\sqrt3$ by the equilateral triangle geometry. The trimmed interval starts no earlier than coordinate 2. Consequently
$$
 w\le 2B,\qquad
 w>0\quad\Longrightarrow\quad
 m_2\ge \frac{\sqrt3(2-B+w)-m}{2}. \tag{32}
$$
This uses the actual interval length in the ball. Near a corner it can be much shorter than the full chord.

Subdivide $(a,m,w)$ from $[.101,s+.002]\times[p-s,3]\times[0,2]$, tightening the lower bound for $m$ and the upper bound for $w$ at each subdivision. Use the lower endpoints of $a,m$ for an upper bound on $B$. Use (32) only when the box's lower length is positive. Use the lower bounds for $b,c$ with the upper height for the spheres, and only the first two planes with lower height and upper $b$ for the volume upper bounds. Thus a lower bound on (31) holds uniformly in the box. Round outward in the units of Section 5.12. In all, 59,963 boxes including subdivisions certify these rows.

For an entry $v$ after division by 1,000, deduct $v$ from the previous upper bound for the sum of normalized half lengths at that vertex, by retaining the remainder (31) when adding the inequalities over the other bodies. The contribution to the numerator inside $NP$ in (15) is at least
$$
 \frac32 \sigma^3 v\left((h/1000)^4-(l/1000)^4\right).
$$
Indeed sum twice the level scale times the cubic weight increments as in Section 5.12, using right endpoints for the increasing scale factor. As before the shifted center has only one nonpositive margin on body $i$, determining the face uniquely. Different bodies have separate remainders. No first-family price or volume cost in Section 5.26 has been increased.

#### The second point and the final minimum

For the two-point case of Section 5.24 keep the same $x,y$ with $|x-y|\ge.048$. Use the first obstruction at $x$ to choose the single clearance test at $y$. If there is no obstruction at $x$, or $j\ge30$, use no second point. Otherwise take the following scale $b$ at $y$.

| $j$ | through 24 | 25 | 26 | 27 | 28 | 29 |
|---|---:|---:|---:|---:|---:|---:|
| $b$ | .022 | .021 | .0199 | .018 | .016 | .014 |

For each choice, $b+j/1000+.306|b-j/1000|<.048$, so no common vertex can obstruct the two selected tests. If obstructed at $y$, use the table of Section 5.12 on $(.022,.038]$. Nesting gives its hypotheses at all these levels. This contributes more than 1,308,782 trillionths. If clear, use the improved ball of radius $.694 b\le.0156$ with the rate $.0425$ of Section 5.12 on the full ball, since the height of $y$ is at most $.0000105$ and its projected depth is at least $.066$. Even the largest ball at $x$ has radius only $.025678$, so these balls are disjoint. The volume and length savings use the separate terms specified after (19).

The three lower bounds per failed face in trillionths are now 10,368,556 for one low edge point over the deeper triangle, 15,874,027 for the unchanged clipped-height alternative, and 10,212,565 for the paired case. The minimum for the pair occurs at $j=16$, i.e. first obstruction at scale $.016$. We use the common lower bound $10200000/10^{12}$. With at least $4N/5$ failures, replace the old $6492000/10^{12}$ term by $8160000/10^{12}$ per body, leaving all other terms including Section 5.26 unchanged. The final computation and passage to upper density in Section 5.8 give an empty fraction greater than $1/16855$ for arbitrary rotations and translations.

### 5.28. Carrying the stronger edge estimate through overlapping measurements

Write $\varepsilon=.001559$ as before and $\varepsilon_+=.001730$ as in (3). Keep the normalization $P=(4\pi/3)\varepsilon$ for all volume and face terms in (15). Set
$$
 \gamma=\varepsilon_+/\varepsilon,\qquad \kappa=1.100,\qquad
 g_+=1.109664.
$$
The check gives $1<g_+\le\gamma$ and $(g_++\kappa)^2\le 4\gamma\kappa$.

**Pointwise edge terms.** Let $C$ include all final first-family contributions with the original normalization, including the modifications of Sections 5.13, 5.17 and 5.18. Let $C_2$ be the second-family contribution with the same normalization. In the pointwise bound following (11) both $C$ and $C_2$ can be multiplied by $\gamma$. Indeed, for every surviving center the *unmodified* fraction $c_x$ in Section 5.6 satisfies $\gamma c_x\le1$ by (3). This holds at each radius used, including the extra copies. The short-radius factor $T_j/R_j^3$, the lengths and the other weights are applied after this bound, exactly as in the earlier chord comparisons. We still integrate $C$ itself in the convolution estimate.

**An additional allowance near a vertex.** In Section 5.26 write $x=|y-v|/r_*$ for a true vertex $v$ and void point $y$. If it is active and $x\le .112$, increase the total first-family vertex bonus from $.0155$ to $.019$. Keep the possible $.001$ for the second family separately. To verify the increase, work in units of $\rho$. The distance to $v$ is below $.152$. No first-family length can occur. A center on an incident edge must be at least $1.22$ away from the vertex and has radius at most one. Nonincident edges are out of reach by the altitude bound. For the second family at most one incident edge contributes, since the eligible directions from $v$ are within $\arcsin\kappa_2<30^\circ$ of that edge. Its chord is at most $2p$ in physical units. On dividing by $2p$ the second-family weighted length thus costs at most $.0137$.

On rays from the vertex, area and volume can be compared together. Use units of $\rho$ throughout this comparison. The test II spheres have radii $R\in[1.22,2.68]$, with respective weights $a$, and the volume test has radius $h=.8$. All are centered at the point $y$ with $|y-v|=d<.152$. The cone of the tetrahedron from $v$ suffices on the whole measurement region since $(2.68+.152)\rho<.816$. Its solid angle divided by $4\pi$ lies between $\omega$ and $.043871$.

For a unit direction in this cone write $s_r$ for the distance from $v$ along the ray to its exit from the sphere of radius $r$ about $y$. The vertex is strictly inside every ball. Thus $r-d\le s_r\le r+d$ and $s_R-s_h\ge R-h$ by the reverse triangle inequality applied to the two exit points. An element of solid angle $d\Omega$ contributes $(s_h/h)^3\,d\Omega/(4\pi)$ to the volume fraction by radial integration. On the larger sphere it contributes at least $(s_R/R)^2\,d\Omega/(4\pi)$ to the area fraction. Indeed the area projected perpendicular to the ray is $s_R^2\,d\Omega$ and the projection factor is at most one. The exit map is one-to-one, and cone boundaries have measure zero.

Divide directions into two classes and bound their contributions to $F-.303V$ per unit of normalized solid angle.
* For $s_h\le h$ the volume integrand is at most one, while each area integrand is at least $(1-.152/R)^2$.
* For $s_h>h$ we have $s_R\ge R$ at every tested sphere, so the area integrands are at least one. The volume integrand is at most $(1+.152/.8)^3$.

In particular, if $\eta$ is the fraction of the cone's solid angle in the first class, the integral is bounded below by the convex combination with weights $\eta,1-\eta$ of
$$
 \omega\sum a(1-.152/R)^2-.303(.043871),\qquad
 \omega\sum a-.303(.043871)(1+.152/.8)^3.
$$
Both quantities exceed $.0337=.0137+.019+.001$. The checker verifies these two inequalities separately. Use the correspondingly reduced nonnegative remainder $D_i$ there. The second option of Section 5.7 only uses margins forcing every vertex distance to be at least $1.44\rho$, so the test III alternatives still hold. Face payments from $Z_i$ require points over a face interior with projected depth at least $.821\rho$ from its sides. No such point in the payment regions can have distance below $.152\rho$ to a vertex of that body, including its opposite vertex by the altitude bound. Shifted-vertex savings use separate tests I and IA or their stated replacements.


**Cost of the larger coefficient.** Let $B(y)$ be the sum of the actual first-family vertex costs of Section 5.26 with factor $\varepsilon$, and let $B_2(y)=\xi_{\max}(P_0+P_s)k_2(y)/4$. A bonus $f$ can cover a cost up to $Lf/(1+\lambda_2)$ after division by $1+\lambda_2 U$. The same piecewise affine check as in Section 5.26, including $.112$ in the breakpoints, now covers $g_+ B$ with bonuses $.019,.0155,.005$ on $[0,.112], [.112,b], [b,a]$ respectively. At a shared endpoint the verifier checks the relevant one-sided formulas. At $b$ itself use the close formula, and above $b$ omit the inner term. The checker also tests $g_+J B_2$ against the $.001$ bonus per second-family vertex.

**Division and integrated error.** With $X=\lambda_2 U(y)$ we have
$$
 \frac{\gamma}{1+X}-(g_+-\kappa X)
 =\frac{4\kappa\gamma-(g_++\kappa)^2+(2\kappa X+\kappa-g_+)^2}{4\kappa(1+X)}\ge0.
$$
Divide the final pointwise inequality by $1+X$, use this bound on the first-family term, and use $1+X\le1+\lambda_2$ on every other term. As $J=L/(2p(1+\lambda_2))$ and $\gamma\ge g_+$, we obtain
$$
 g_+\big[C+B+J(C_2+B_2)\big]+\frac{L\mathcal D}{1+\lambda_2}
 \le L+\kappa\lambda_2 U C .
$$

For the cost of $\kappa-1$ use an additional bound on the same sphere in Section 5.7. In the notation there, each body satisfies
$$
 S_i\ge .120\, w'_i/2 .
$$
This follows from the first alternative if it holds. In any box accepted by the second alternative the verifier checks the additional inequality on the lower bound for $S_i$ and the upper bound for $w'_i$. It uses the same geometry and directed rounding. Since the bodies have disjoint interiors and their boundaries have zero spherical area, $\sum_i S_i\le1$. Thus $\sum_i w'_i/2\le1/.120$ holds pointwise.

The exchange of integrals in Section 5.8 is linear in the coefficient of $\lambda_2 U C$. Keep $K,E$ and $Z_i$ at their original values in the retained estimate of Section 5.11. Add only the new term using the uniform estimate above. Explicitly put $E'=(\kappa-1)K/.120$. Then
$$
 \kappa K\sum_i w'_i/2\le E+E'+L\mathcal D/(1+\lambda_2)-L\sum_i Z_i .
$$
This way the new charge consumes no further part of the remainders. All test III and face remainder estimates apply with the exclusions above.

Let $S$ be the final per-body sum from (15) including both families and every later change except the failed-face payments. The deletion inequalities now count with multiplier $g_+$, including the savings from the first set of remainders in Section 5.11. Keep only the original amount of those nonnegative savings when paying for a failed face. The second set of remainders keeps its previous coefficient. Thus with $S_F=8160000/10^{12}$ from Section 5.27,
$$
 N P (g_+ S+S_F) \le (L+E+E')|\Omega| .
$$
The finite-family argument and limit of Section 5.8 give $\phi_T\le15213/15214$. The minimum empty fraction increases by about 1.32% over $1/15415$ after rounding.

### 5.29. Longer edges and five tests for a face

The endpoint here supersedes the one in Section 5.28. All motions are still independent. A measuring ball near the end of an edge can see parts of two edges of a neighboring piece. Bounding their lengths together permits a smaller trim. We also use five criteria for recognizing an unusually wide nearby face. They limit how much edge length can be lost at a single vertex. Each criterion has its own allowance.

The constants below and the witness tables in **run.py** replace the corresponding earlier entries. Earlier numerical endpoints describe successive estimates and are not added to one another. In particular the verifier only needs the last witness for each replaced table.

#### Local comparisons used here

* Use $.0226$ for the four-piece bound in Sections 3.3 and 4. The proof with the centered wedge and at most three neighbors uses 388 leaves, of which 147 involve directions, and 512,606 rectangles. The lower bound before rounding is at least $.022600470$. Keep the separate $.0206$ input in the five-piece subcalculation unchanged.
* In Section 4 keep three passes on the edge and use the revised 55 cap intervals in **run.py**. The early neighbor limits are $.088,.136,.215,.331$. When the fifth arrival is at least $.702$, the fourth rank can be restricted to $.331$ because
$$
  2(.0226)(.351)^3-\tfrac32(.351)(.351-.331)^2=.0017440085052>.001735.
$$
  With $.331$ in place of $.333$ the outer test gives at least $.001735262$. In Section 4.5 use $90400$ in place of $89600$ in the insertion credit. All 57 early-neighbor leaves pass, with 378,113 rectangles and a floor of $.001735236$. The tip allowance stays $.00525$. The resulting uniform edge-ball estimate is $.001735$.
* Apply Section 5.28 with $\gamma=1735/1559$, $g_+=1.112875$, $\kappa=1.104$ in the multiplier argument. Then $(g_++\kappa)^2\le 4\gamma\kappa$. The additional integrated cost is below $.000418L$. The two ray classes are unchanged. Below we use subscripts to distinguish ratios for chord lengths from this multiplier.

#### The new trim

Write $d=50{,}000{,}000$, $r=j/d$, $n=4{,}050{,}000$, $\rho=(435/587)n/d$, $m_*=2.10\rho$. Use the main trim
$$
 m(r)=
 \begin{cases}
 \max(m_*,2r),&0<r\le .063,\\
 \max(m_*,1.90r),&.063<r\le .081 .
 \end{cases}
$$
Keep the original end band with its original $2r$ trim and reduce its weight to $.21$. Since $m_*>.126$, the main trim is nondecreasing at the switch. The opposite planes at a selected edge center clear the outer measuring radius since $1.9\sqrt{2/3}>\sigma$. A shifted vertex cannot delete an edge of its own piece since $1.9>1+D$. Each vertex loss can be bounded above using the shorter trim $Mr$ with $M=1.90$.

For test I use units of $r$ about a shifted vertex $p$. This center lies inside its owner with a ball of radius $d_0=359/3522$. A different body has at most **two** trimmed edges entering the unit exclusion ball before the vertex deletions. Opposite edges have physical separation $1/\sqrt2>2r$. On incident edges with distances $s,t\ge M$ from their common vertex, squared separation is
$$
 s^2-st+t^2=((s+t)/2)^2+3((s-t)/2)^2\ge M^2.
$$
For three points in the ball, the sum of the three squared separations is at most 9. Indeed it is three times the sum of squared norms about the center minus the squared norm of the vector sum. Here $3M^2>9$.

In the two-edge case use coordinates in the common face with the vertex at zero and the first axis along the angle bisector. The two edge vectors have coordinates $(\sqrt3/2,\pm1/2)$. The two other face margins meeting at this vertex are each at least $M\sqrt{2/3}-1>.551$, by using the point on the other edge. They are also at most 1, by using the point on the edge in that plane. The face opposite the vertex is out of range. Indeed each of the two edge coordinates is at most $4-M=2.10$ by the separation formula. Thus $p$ is within $3.10r$ of the vertex and $(3.10+2.40)r<\sqrt{2/3}$. Only the common face can exclude $p$. Its signed margin is $-a$, with $a\ge d_0$ since the normal foot satisfies the other three constraints (the adjacent margins exceed $a/3$ as $a\le1$).

Write $u$ for the first coordinate of the projection of $p$. Take the outermost points of the two trimmed chords, with axial coordinates $s,t$, and set $g=(s+t)/2$. Denote the sum of their two chord lengths by $w$. The midpoint identity and the separation formula give
$$
 w/2\le g-M,\qquad 4(\sqrt3\,g/2-u)^2+g^2+4a^2\le4.
$$
The term in $u$ is important for the interval calculation. In particular the total length in the two-edge case is at most
$$
 2(2\sqrt{1-d_0^2}-1.90)<.179166.
$$
The bound is sharp for the auxiliary trim $M$. Place the other tetrahedron on the exterior side of an owner face, in the opposite halfspace, so the two face planes agree. In the other triangular plane set $u=\sqrt3\,g/2$, transverse coordinate zero, $g=2\sqrt{1-d_0^2}$ and $a=d_0$. This can be achieved by sliding the triangle while the owner remains fixed. The squared distance to a point of axial coordinate $s$ is $a^2+u^2-\sqrt3\,us+s^2$. Subtracting 1 gives $(s-g)(s-g/2)$. Thus each surviving chord runs from $M$ to $g$, and the far-end trims are irrelevant. This also works for the actual trim at $r=.081$. The example concerns two tetrahedra and says nothing about the frequency of the event.

#### Five separate allowances

Keep the two volume fractions $V,V_s$ of Section 5.26. At each of the last 900,000 levels use the following nonnegative combination $F$ of sphere fractions. An entry $(j,k)$ denotes radius $j/100$ and coefficient $\lceil100170k/100000\rceil/10000$.

~~~text
(13,696) (48,4324) (55,174) (81,1066) (95,3157) (118,2282)
(132,1249) (146,4479) (162,2726) (177,6044) (191,6167)
(201,6833) (212,147) (222,24998) (232,14035) (240,1)
~~~

For each row of the following table let $I$ indicate the condition that one margin is $-a$ with $0\le a\le A$ and **all three** other margins are at least $B$. Put $H_b=\sum q I$ for that body.

| $A$ | $B$ | $q$ | $u$ | $v$ |
|---:|---:|---:|---:|---:|
| .110 | .215 | .0060 | .6231 | .7821 |
| .115 | .235 | .0106 | .6514 | .7587 |
| .120 | .262 | .0055 | .6797 | .7334 |
| .125 | .295 | .0070 | .7081 | .7061 |
| .130 | .337 | .0063 | .7364 | .6765 |

Apply Section 5.1 to each row separately. The sphere has radius $r_0=\sqrt3\,d_0<B$. With $\alpha=\arccos(1/\sqrt3)$ and $\beta=\arccos(A/r_0)$, **broad_checks** verifies $\cos\beta<u$, $u^2+v^2<1$ and
$$
 \cos(2\alpha-\beta)=(2\sqrt2\sin\beta-\cos\beta)/3
 >(2(1.414)v-u)/3>A/B.
$$
Thus $2\alpha-\beta<\arccos(A/B)$, so two qualifying directions would give overlapping open caps on the sphere of radius $B$. For each row at most one body can qualify. Even if the same body qualifies several times we have $\sum_{\rm bodies}H_b\le .0354$. This also permits carrying forward any individual body's verified remainder when paying for a failed face.

For $w$ the total ordinary length for this body after the auxiliary trim $1.90$, verify
$$
 F+H_b\ge w/2+2.6671 V+.181 V_s.
$$
Use **other_bodies** for zero length. For one contributing edge use **affected_edges** with $M=1.90$ in the lower bound on $Z$. In this case the end margins are at least $.816M-1>.337$, and as before one exceeds $2.4$. Thus the two incident margins decide the entire broad-face test whenever a discount is used. The distance-to-wedge check in Section 5.3 is still valid since the end margins exceed $d_0$. Test II has a different trim.

For two edges let the other two margins above be $b,c$. The sum of the inward normals to the two sides in the face plane is the unit bisector. Consequently $b+c=2a/3+\sqrt{8/9}\,u$. In **multi**, use the lower endpoint of $a$ and upper endpoints of $b,c$ with $.94280904<\sqrt{8/9}$ to bound $u$ above by $U$. The numerator is positive. For the grid value $g_0$ in the bisection the necessary inequality for $g\ge g_0$ is
$$
 4\max(0,.86602540g_0-U)^2+g_0^2+4a_{\rm lo}^2\le4.
$$
Round the product with $.86602540$ down. Start with the upper bound $2\sqrt{1-a_{\rm lo}^2}$ rounded up and lower endpoint $M$. Skip the box if the necessary inequality fails at $M$. Otherwise every rejected midpoint is a valid upper bound, and keeping the upper endpoint after 18 steps suffices. The remaining box comparisons use precisely the monotonicity, rounding and broad-face tests of Sections 5.2–5.4. The solver checks 1,850 boxes for pairs. These are exhaustive interval tests.

Here both adjacent margins exceed $.337$. In every case a discount is used only when verified for the entire box. In the program the argument **broad=-1** selects all five tests. The owner calculation of Section 5.5 with these same sphere weights gives a cost $A_4<4.889880$, replacing $4.839426<A_3<4.839427$ on the changed levels. The coefficients of the two volume costs have only decreased or stayed equal, so the bounds of Sections 5.26 and 5.28 still cover them.

#### Charging the measurements at a void point

For a point on an edge at physical distance $s$ from either end, a first-family measurement has radius at most $\rho$. On the original end band it is also at most $\kappa_b s$ for $\kappa_b=435/1174$, since that band vanishes before the change. On the main interval it is at most $\kappa_m s$, with $\kappa_m=43500/(587\cdot190)<.391$. Both are less than $1/2$. In particular the uniqueness argument of Section 5.3 at a void point still works, even though two edges can now contribute at a shifted vertex. For the former the eligible radii are restricted by distance along the edges. The vertex exclusion tests instead use balls of radius $r$.

* In test II use $870/2230\ge\kappa_m$ in the axial inequalities of **affected_edges**. Keep the original offset of $2.10\rho$ along the edge and all sphere and volume coefficients. In **ends** keep the original interval for the band and take the upper endpoint for $\kappa_m$ in computing the main length above $2.10\rho$. The lower endpoint can only reduce this length. The band weight is $.21$.
* In **second_layer**, **paired_edge_boxes**, **band_test** and **gap_test** first compute the completed-square interval with $\kappa_m$ and count the part beyond $2.10\rho$. Intersect the interval with the old restriction for the original band. Count that band at $.21$ with upward rounding in **paired_edge_boxes** and **band_test**. Use $.25$ there as an upper bound in the other two checks. The exclusions for another incident edge still hold since $(.866-.391)1.22>.51$, where $.51\rho$ bounds the short radius. For $z\ge3.8$ in Section 5.9 the distance restrictions remain redundant. The missing-length argument of Section 5.13 uses nesting and the original trims at the short scale, both unchanged.
* In Section 5.9 change $\xi$ to $.0137$ up to $2.54\rho$ from the nearer endpoint and $.0019$ beyond. The pre-deletion weight is now $[6(19)+12\rho(118)(2.54)]/10000-12c r_j\xi_{\max}$. The deletion and cost estimates using $\xi_{\max}$ remain applicable. On the eight bands of Section 5.17 decrease each supplementary weight by $.11$, as well as reducing the ordinary weight. Keep the gap weights of Section 5.18 unchanged. The test III comparison uses the same upper bounds of one for main weight and $.055$ for the normalized combination on the band. The old bound on the integrated charge still applies.
* The earlier mixtures for deletions still dominate the reduced ordinary band weight. Count $21/25$ of the original pre-deletion band term and $21/25$ of its slope term in Section 5.14. All other earlier savings from the deletion inequalities keep their original mixture coefficients.

#### Applying the clear-ball comparisons

The earlier estimates in Sections 5.10–5.22 still have their historical checks at $435/1174$. Their old face totals are **not used for the new density**. We retain the restrictions on face geometry, the failed-face count, the flat credit bounds and the shifted-vertex comparisons through $.063$. Here are the actual uses of the clear-ball comparisons for the new face payment.

1. For the first point in Section 5.27, rerun **central_boxes** at $43500/(587\cdot190)$ for every applicable row of **integrated_gain**, also used on the deeper triangle. Lower the last four nonincreasing rates from $77,75,74,70$ to $75,68,62,56$ in thousandths, across $j=34,35,36,37$. Use the original height bound $.000012$ in calculating the boxes. The tests with side distance at least one do not need an edge term. The second and third measurements near an end stay out of range here. The mean-height case uses only the flat credit.
2. For the second point keep the original obstruction payments. If clear at the selected scale $b$, then it is also clear at every smaller scale by nesting. Write $R=.694b$. For each of the three rows, apply the clear-ball estimate of Section 5.27 at scale $\min(R,R_i)/.694$, so that the measured radius is $\min(R,R_i)$. This scale is at least $.014$ and at most $.022$. The physical center has projected depth at least $.066$ above the face and height at most $.0000105$. These bounds meet the same clearance and relative height conditions as before. No extra ball touches a ball charged to the first point.

| $R_i$ | Minimum side distance | Maximum height | Minimum sum of two side distances | Gross rate |
|---:|---:|---:|---:|---:|
| .015268 | .845 | .255 | 1.944 | .0340 |
| .014350 | .860 | .240 | 1.959 | .0415 |
| .012000 | .899 | .201 | 1.999 | .0495 |

The three middle columns use units of $\rho$. They follow from $.066-R_i$, $.0000105+R_i$ and $.132-R_i$, respectively. For the last comparison use the sum of the two inward side normals, of norm one. For nearest-side distance below one, **second_clear** uses the larger ratio in all three tests. Otherwise the flat bound of at least $.0495$ applies. At these depths an edge outside the face is excluded by its normal depth on the trimmed part as before. A side inside the face can reach only via the main interval, since the old short bands cannot reach these depths.

Write the pointwise credit as the outer rate plus the positive rate differences on the smaller balls. Integrate each term against the corresponding lower bound for the void volume of its whole ball. After subtracting the common debit and dividing the gross rates by the common factor as in Section 5.27, it suffices to bound the gross average. Its minimum in this calculation occurs at the largest allowed $R$ because each ratio $\min(1,R_i/R)$ decreases with $R$. At that endpoint the resulting estimate is
$$
 .034 + .0075(14350/15268)^3 + .008(12000/15268)^3 > .044110 .
$$
We keep only $.0425$ in **second_point**.

#### Later payments above a failed face

In the table of Section 5.27 keep the original comparison through $.063$. For each entry on $(.063,.066]$, $(.066,.069]$ or $(.069,.072]$ use
$$
 F+H_b-2.6671V-.181V_s-w/2
$$
with the new coefficients and with both edges included when present. In **more_faces** the only reduced entries are as follows, in thousandths, all with $u=79$.

| Row index $k$ | Interval in thousandths | Old | New |
|---:|---:|---:|---:|
| 17 | (66,69] | 40 | 36 |
| 18 | (66,69] | 33 | 29 |
| 19 | (66,69] | 30 | 26 |
| 20 | (66,69] | 28 | 18 |
| 21 | (63,66] | 45 | 41 |
| 22 | (63,66] | 38 | 34 |

The displacement and side-distance inequalities in Section 5.27 remain valid. The foot lies strictly in the face since $m\ge .079/.072-.611>0$. Thus $a\ge d_0$ by the owner's inscribed ball. The distance bound on the third side and the opposite plane are unchanged. An edge leaving this face cannot contribute since $1.9\sqrt{2/3}>1$. For the other two edges write $B=\sqrt{\max(0,1-a^2-m^2)}$. Each length is at most $2B$. If both lengths are positive, their sum is below $.18$ by the two-edge bound above. Consequently **late_two** may use
$$
 w\le\max(2B,\min(.18,4B)).
$$
For a lower endpoint $w_0>0$, some eligible edge has length at least $w_*=w_0/2$, and if $w_0>.18$ one has length at least $w_*=w_0$. Its axial projection is bounded above by $(m+2m_2)/\sqrt3$ for either choice of edge. Replace (32) by
$$
 m_2\ge (\sqrt3(1.90-B+w_*)-m)/2 .
$$
Use each broad allowance only when the upper height and both lower side margins pass that row. All bounds on the resulting remainder follow as in Section 5.27. The per-body remainder includes the appropriate share of the five allowances already budgeted at the vertex. The amount used at a vertex is the sum of the individual remainders, with the total allowance bounded once as above.

#### Final count

The paired rows give at least $10198873/10^{12}$, with minimum at $j=16$. The deeper and mean alternatives still give at least $10368556/10^{12}$ and $15874027/10^{12}$. Keep $10190000/10^{12}$ per failed face. Hence $S_F=8152000/10^{12}$ with at least $4N/5$ failures.

For the main trim put $u=3150000$, $f=\lfloor dm_*/2\rfloor=3151341$, $b=\lfloor 10dm_*/19\rfloor=3317201$. At $u<j\le n$ the gross extra length per body is $12\max(0,\min(2j-dm_*,j/10))/d$. Subtract $8(j/d)(A_4-A_3)$ at **every** such level, including those through $f$. Multiply each difference by $(\sigma/d)^3(j^3-(j-1)^3)$. The program uses polynomial sums split at $f,b$ with first moment $i^4-[i(i-1)/2]^2$ through level $i$. The extra increments in Section 5.13 end before $u$. Include the changes to band weights and the second family described above. This defines the new $S$ before the multiplier.

As in Section 5.28 use $NP(g_+S+S_F)\le(L+E+E')|\Omega|$ and take the limit of Section 5.8. The verifier rounds outward and gives
$$
 \phi_T\le\frac{14987}{14988}.
$$

### 5.30. A second trim and joint angle tests at a corner

Keep Section 5.29 through level $r=.072$ and keep the same two families of measurements. We extend the main part of each edge again at the very last levels. A more flexible criterion for wide faces bounds the extra loss at a shifted vertex.

#### Two separating directions

Work at the origin, the shifted vertex of a tetrahedron called the owner, with lengths in units of $r$. Write $d=359/3522$. For its three incident outward unit normals $n_1,n_2,n_3$, the pairwise inner products are $-1/3$ and the corresponding halfspaces are $n_i\cdot X\le d$. The altitude in these units is $H=\sqrt{2/3}/r>93d$. Write $h(v)=\max v\cdot X$ over the owner.

For unit vectors $v,w$ set $x=h(v)/d$, $y=h(w)/d$. The center has clearance $d$, so both ratios are at least one. For $x,y\le8/5$ we claim
$$
 v\cdot w\ \ge\ J(x,y), \qquad J(x,y)=-xy/3+\tfrac34(x-1)(y-1). \tag{33}
$$
The second term uses the fact that there are just three incident faces.

**Control of the coefficients.** Expand $v=\sum_i b_i n_i$ in this basis. Let $P,N$ denote the sums of positive and of absolute negative coefficients, respectively. Set $q=\max_i\max(0,-b_i)$. The four vertices have incident plane coordinates $(d,d,d)$ and the three triples obtained by lowering one entry by $H$. Hence $x=P-N+(H/d)q\ge P+30N$ since $N\le3q$. By the triangle inequality $1\le P+N$. Thus $p=\max(1,P)$ satisfies $x\ge p+29N$. Use primed symbols for $w$.

If $P>1$, each positive coefficient is at most $(3+P)/4$ since $4b_i-(P-N)=3v\cdot n_i\le3$. Put $D=3(p-1)/4$. The sum of the other two positive parts is at least $D$ when we omit any one index. This also holds for $P\le1$ with $D=0$. Define $D'$ the same way. The two triples of positive parts have scalar product at least $DD'$. Indeed, order the first triple as $l\le m\le u$, keeping the second triple $(a,b,c)$ in its paired order. We have $l+m\ge D$, $b+c\ge D'$ and $P'\ge 2D'$ since $1\le p'\le8/5$ or $D'=0$. Therefore
$$
 la+mb+uc\ge lP'+(m-l)(b+c)\ge(l+m)D'\ge DD'.
$$

**Putting the directions together.** In the normal Gram matrix, diagonal entries are $4/3$ higher than the off-diagonal entries. Thus positive pairs contribute at least $-PP'/3+4DD'/3\ge J(p,p')$. Negative pairs contribute at least $-NN'/3$ and opposite signs at least $-PN'-P'N$. On $[1,8/5]^2$ both partial derivatives of $J$ are at most $-1/12$ since $(5y-9)/12\le-1/12$. Consequently
$$
 J(p,p')-J(x,y)\ge 29(N+N')/12\ \ge PN'+P'N+NN'/3,
$$
where $P,P'\le8/5$ and $N,N'\le1$. This proves (33).

**One place per row.** Suppose a foreign tetrahedron has one signed margin $-a$, $0\le a\le A$, and all three other margins at least $B$. A unit separator $v$ directed toward it from the owner has $v\cdot X\ge h(v)$ on the foreign tetrahedron. The sphere of radius $B$ has an open cap inside the first constraint of angular radius $\arccos(a/B)\ge\gamma=\arccos(A/B)$. This cap lies in the closed cap around $v$ of angular radius $\beta(x)=\arccos(dx/B)$, by taking limits from inside the ball. The cap center is therefore within $\beta(x)-\gamma$ of $v$, and $1\le x\le A/d$.

Two different neighbors meeting this row give caps with disjoint interiors. Otherwise a small inward displacement at a common interior point would belong to both solids' interiors. Their centers are at least $2\gamma$ apart. By (33) and the triangle inequality for angles this requires
$$
 4\gamma\le f(x,y)=\arccos J(x,y)+\beta(x)+\beta(y),\qquad 1\le x,y\le t=A/d.
$$

To exclude this possibility, fix $y$ and write $J(x,y)=-(Lx+M)$, where $L=(9-5y)/12>0$, $M=3(y-1)/4\ge0$. Put $z=d/B$. Throughout the square the inverse cosines have arguments in $(-1,1)$ by $t\le8/5$ and $A<B$. The sign of the derivative of $f$ in $x$ is the sign of
$$
 \frac{L}{\sqrt{1-(Lx+M)^2}}-\frac{z}{\sqrt{1-z^2x^2}}.
$$
Comparing squares of the two positive terms reduces the sign to that of $L^2-z^2+z^2(2LMx+M^2)$, a nondecreasing function. Hence the maximum is at one of the endpoints in $x$. Applying the same argument in $y$ reduces the test to three possibilities up to symmetry.

Write $u=A/B$ and $\beta=\beta(1)$. In **angle58**, check $1<t\le8/5$ and $u<3/5$. In particular $\pi/4<\gamma\le\beta<\pi/2$.

* At $(t,t)$ require $2u^2-1<J(t,t)$, equivalent to $2\gamma>\arccos J(t,t)$.
* At $(1,1)$ require $2\gamma>\arccos(1/\sqrt3)+\beta$, using $\arccos(-1/3)=2\arccos(1/\sqrt3)$. The cosine addition formula reduces this to a comparison verified by $b=.57735026z+1-2u^2>0$, $3b^2>2(1-z^2)$ and $3(.57735026)^2<1$.
* At $(1,t)$ require $3\gamma-\beta>\arccos(-t/3)$. The left side is positive and less than $\pi$. Its cosine is
$$
 (4u^3-3u)z+(4u^2-1)\sqrt{(1-u^2)(1-z^2)}.
$$
Bound the square root between consecutive multiples of $10^{-10}$ by integer squaring. Use the higher endpoint when the multiplying coefficient is nonnegative and the lower otherwise. The resulting upper bound is strictly below $-t/3$.

This proves $f<4\gamma$ on the whole square and allows at most one neighbor for each row. A single neighbor may qualify in several rows.

#### Three points near the vertex

For this test use only foreign pieces with a positive measured length at the auxiliary trim $M=1.85$. If just one edge contributes, write the signed margins of the two planes through that edge in increasing order as $-a,b$. If two edges contribute, take $-a$ on the common plane and $b$ the smaller margin on the two other planes through these edges. In both cases the two remaining margins exceed $.5$. In fact, a point on a contributing edge in the unit ball is at least $M$ along the edge from each end. Its distances to the two planes not containing the edge are at least $\sqrt{2/3}M$. The two-edge case uses this argument on both edges. Thus the corresponding margins at the origin are at least $.816M-1>.5$. Disjointness from the owner gives $a\ge0$.

For each fixed $t$ use just three points, indexed by the unordered pairs from $\{1,2,3\}$,
$$
 X_{ij}=t(n_i+n_j-n_k),\qquad \{i,j,k\}=\{1,2,3\}.
$$
Their squared norms are $11t^2/3$. For fixed $i$ both $X_{ij},X_{ik}$ have projection $t$ on $n_i$, tangential component of length $t\sqrt{8/3}$, and their sum is $2tn_i$.

The rows below specify $1000t$, $1000h$, a weight $10000q$, and pairs $(1000A,1000B)$. A piece qualifies at this $t$ if $a\le A,\ b\ge B$ for **any** pair in that row. Give it one unit if it qualifies and a second unit if it also satisfies $b\ge h$. Multiple matching pairs do not add units. Use no units on a piece with zero measured length.

~~~text
130 250 4   (102,46) (103,52) (104,55) (105,58) (106,66) (107,77) (108,89) (110,116)
150 288 12   (102,52) (103,57) (104,61) (105,64) (106,67) (107,69) (108,71) (110,79) (112,95)
200 384 21   (102,69) (103,73) (104,77) (105,80) (106,83) (107,85) (108,87) (110,92) (112,95) (115,100) (120,108)
~~~

**The disk on the first plane.** Write the first two constraints as $v\cdot X\ge a$ and $m\cdot X\le b$ with inward unit normal $v$ and outward unit normal $m$, so $m\cdot v=1/3$. Fix one matching pair. Let
$$
 l=\min(.088,1.060(B-A/3)).
$$
The function **probe_check** verifies $B>A/3$, $\sqrt{8/9}\,l<B-A/3$ and $A+l<h<.5$. Hence the whole disk of radius $l$ centered at $av$ on the first plane lies in the foreign tetrahedron. Its second projection is at most $a/3+\sqrt{8/9}\,l$, and its norm is at most $A+l$. No point of this closed disk is interior to the owner, since every such point is in the closure of the foreign interior. The fourth owner plane is farther than $.5$ from the origin by the altitude bound. Thus $a n_i\cdot v\ge d$ for some $i$. In particular $a\ge d$.

For either other incident owner normal $n_j$ and all disk points $Y$, decomposition along $n_i$ gives
$$
 n_j\cdot Y\le -d/3+\sqrt{8/9}\sqrt{A^2-d^2}+l<d .
$$
The last strict inequality is checked by squaring, with $0<l<d$. Hence the entire disk must have $n_i\cdot Y\ge d$. Put $c=n_i\cdot v>0$, $s=\sqrt{1-c^2}$. Minimizing the projection over the disk gives $ac-ls\ge d$.

**Strict interior points.** The verifier chooses $0<z<1/2$ and checks $(d+lz)^2>A^2(1-z^2)$. Thus $s<z$, since otherwise $d+ls\le ac\le A\sqrt{1-s^2}$ is impossible. For $c_0\le\sqrt{1-z^2}<c_1$ with $c_1-c_0=10^{-9}$, both points indexed by $i$ satisfy
$$
 v\cdot X_{ij}\ge t(c-\sqrt{8/3}\,s)\ge t(c_0-1.633z)>A .
$$
For the second constraint,
$$
 m\cdot n_i\le c/3+\sqrt{8/9}\,s\le c_1/3+.943z.
$$
Indeed $c-\sqrt{1-z^2}=(z-s)(z+s)/(c+\sqrt{1-z^2})\le z-s$. The average of the two projections on $m$ is $t\,m\cdot n_i$, which the verifier bounds strictly below $B$. Thus at least one point satisfies the second constraint strictly. Both do if $b\ge h$, since $\sqrt{11/3}\,t<h$. Their norms are below $.5$, handling the last two constraints. Each unit therefore requires a distinct interior point from the three at this $t$. Disjointness limits the sum to three units per row, even if different pieces select different indices $i$.

Use **coverage** only in the single-edge and double-edge checks for $M=1.85$. The upper endpoint for $a$ and lower endpoint for $b$ suffice for every indicated comparison. The check of the single-edge inequality may include length zero in a closed box as a limit. Actual zero-length bodies always use **other_bodies**, which omits these units. Add $q$ per unit to each eligible piece and $3q$ to the total budget at this $t$. The three rows together cost at most $.0111$ per shifted vertex. The earlier allowances for wide faces are counted separately.

#### The late price and the interval where it applies

In the units of Section 5.29 put $n=4050000$, $D_*=50000000$, $r=j/D_*$ and $\rho=(435/587)n/D_*$. Set $m_2=2.28\rho$. Use exactly the preceding main trim until $i=\lfloor D_*m_2/1.90\rfloor=3601533$, which is after $r=.072$. Above $i$ use $\max(m_2,1.85r)$. The trim is nondecreasing and the main interval at any level still starts no earlier than $2.10\rho$ from each end. The earlier end band, gap measurements, second family and all level weights are unchanged. The comparison of lengths and vertex costs is unchanged on earlier levels. We separately recheck the face credits below.

Apply the new tests only above $i$ in the density estimate. For the wide faces use the triples $(1000A,1000B,10000q)$ from **wide_rows** below. Each $q$ is added at most once per shifted vertex. A neighbor satisfying more than one wide-face condition can use every corresponding allowance.

~~~text
(106,191,63) (110,205,51) (115,221,64) (120,238,54)
(125,255,106) (130,271,21) (135,288,44) (140,304,166)
~~~

Use **prices59** for the sphere sum $F$. Entries $(j,k)$ give radii $j/100$ with coefficients $k/10000$.

~~~text
(48,5071) (55,1139) (64,1112) (81,1025) (95,3052) (118,1766) (132,1077)
(146,3205) (162,6659) (177,4966) (191,8825) (201,4581) (222,38497) (240,1)
~~~

Let $H_b$ be the sum of the applicable wide-face allowances and payments for the three-point tests. Check
$$
 F+H_b\ \ge\ w/2+2.9716V+.181 V_s
$$
on each other body for the auxiliary trim $M=1.85$. Use the three cases of Section 5.29. Its proof of the two-edge restriction uses $M^2>3$, which persists. The two remaining margins at a single contributing edge are above $.816M-1>.403$. In the two-edge case the margins of the faces through just one of the two edges are also at least this large, in particular larger than $a/3$. The outer coordinates are now each at most $4-M=2.15$ so the test spheres avoid the opposite face by $.081(3.15+2.40)<.816$. The same midpoint inequality and interval bisection apply. The opposite planes of the edge owner still clear its measuring ball and $M>1+359/1174$ still excludes deletion by an endpoint on the same body. Use the nonedge argument from Section 5.29 when no edge contributes. For this price alone the two owner volume bounds use 50,000 equal intervals in place of 5,000 in Section 5.5. Both use the same inner-endpoint upper bound on every shell. The verifier first computes the coarser price and subtracts the reduction in the two positive owner terms with coefficients $2.9716$ and $.181$. Include the eight wide-face allowances and three times the sum of the three point weights. The resulting price satisfies $A_5<4.914865580$. The previous cost is bounded by $4.889879891\le A_4<4.889879892$. The vertex budget uses the same upper rates $2.985,.181$ over these levels, which cover both tests.


#### Covering the possible overlaps

In the tests at a void point, let $s$ denote distance along the edge from the nearer endpoint. The largest first-family ball still has radius at most $\rho$. The radius is also bounded by $\kappa s$ where one may take

| Part of the edge | $\kappa$ |
|:---|:---|
| end band | $435/1174$ |
| main interval from $2.10\rho$ through $2.28\rho$ | $43500/(587\cdot190)$ |
| rest of main interval | $43500/108595$ |

Indeed, the new levels can only use centers at distance at least $2.28\rho$ from both ends. In the main interval the physical radius is $(435/587)r$ and the trim is at least $1.90r$ in the earlier levels, $1.85r$ in the later ones. At the common boundary use the larger ratio if needed. The bounds for lengths do not depend on single endpoints. All three ratios are below $.401<1/2$. Also $(.866-.401)1.22>.51$, as required to exclude an incident edge from the short measurements. Opposite-edge distances, the cutoff at $3.8\rho$ and all the nesting arguments of Section 5.29 still apply.

Here are the changes to the actual comparisons. In units of $\rho$ let $z$ be the axial projection from an endpoint, $u$ the perpendicular distance, and $b=\sqrt{1-u^2}$ when $u\le1$. If the center coordinate $s$ can contribute then
$$
 (s-z)^2+u^2\le\min(1,\kappa^2s^2).
$$
For $\kappa=k/t$ the possible interval is contained in $[z-b,z+b]$ intersected with
$$
 \left[\frac{t^2z-t\sqrt{\Delta}}{t^2-k^2},\frac{t^2z+t\sqrt{\Delta}}{t^2-k^2}\right],
 \qquad \Delta=k^2z^2-(t^2-k^2)u^2 .
$$
A negative discriminant gives zero length. Keep the nonnegative axial coordinate on the tested domains. On an interval box use the upper endpoint of $z$ and lower bound of $u^2$ for the discriminant. The numerator outside the root uses the appropriate lower or upper endpoint of $z$. In the length estimates $b$ can be reduced for the shorter radius as before.

* For **affected_edges** in test II, with no positive end-band length, use the largest ratio over the *entire* main interval in both lower bounds for the axial projection. Retain $Z\ge2.10-b+w$ in units of $\rho$. This avoids any assumption that both ends of a measured interval lie in the same part.
* In **ends** keep the old calculation on the end band. For the main length use the middle ratio's upper endpoint up to $2.28$ and the largest ratio's upper endpoint beyond $2.28$. In either case replacing a negative discriminant by zero in an upper estimate is safe since the true interval is then empty.
* In **second_layer**, **paired_edge_boxes**, **band_test** and **gap_test** first count the portion beyond $2.28$ with the largest ratio. Intersect with the middle restriction to count $[2.10,2.28]$. Intersect again with the narrowest restriction for the end band. These intersections are safe since the exact restrictions are nested. Keep the previous weights, including upward rounding on the end band, and the same bound by the full chord.
* In **central_boxes** for the enlarged interval, bound the length on $[2.10,2.28]$ and the length after $2.28$ separately with the corresponding ratios, then cap the sum at $2b$. As in Section 5.29 the end band is out of range for these tests. This split is needed even for measurements that are near a face.

#### Reserving enough for failed faces

The earlier **late_two** and **more_faces** comparisons end at $.072$, before the new trim. The new two-edge estimate is used only for the vertex tests above this range. In particular the $.18$ bound of Section 5.29 is never applied to the $1.85$ trim.

For the paired case, the first point has inset $.079$. Replace the gross rates in thousandths at indices $33,34,35,36,37$ by $64,58,51,45,38$. The old rates there were $78,75,68,62,56$. Each radius with the new rates is checked in **integrated_gain**. The second point retains the three nested clear balls and all three rates of Section 5.29. At the deeper point in the alternative with inset $.085$ keep the old first-point rates. To justify that separately, **two_points** reruns the near-side and central tests using minimum side distance $.085-R$ and minimum sum $.170-R$ for a displacement bounded by $R$. These follow by the triangle inequality and the unit norm of the sum of two inward unit side normals. Both first-point calculations retain maximum height $.000012+R$. Use the same units and outward rounding as in Section 5.29.

After each change the last five rows of the paired alternative, in trillionths rounded down, are at least
$$
 11776117,\quad12060460,\quad12307864,\quad12523014,\quad11709015.
$$
The overall minimum remains $10198873$ at index 16. For the deeper and mean alternatives the lower bounds remain $10368556$ and $15874027$. Thus the same $S_F=8152000/10^{12}$ can still be used.

#### Change in the bound

Let $\sigma=500/587$. For $i<j\le n$ add the following amount to $S$ before applying the multiplier.
$$
 \frac{\sigma^3 (j^3-(j-1)^3)}{D_*^4}
 \left(12\min(1.90j-D_*m_2,\ .05j)-8j(A_5-A_4)\right).
$$
There are twelve ends of edges per tetrahedron and four vertices, each charged for twice the test radius times the price. The increased price applies at every changed level even where trimming stops at $m_2$. Use the first moment formula in Section 5.29 with the split at $\lfloor D_*m_2/1.85\rfloor=3698871$. Over 448467 levels, in trillionths, the gross improvement is at least $4072997$ and the cost is at most $1494148$. After the multiplier $g_+$ the improvement is at least $2869936/10^{12}$, using the unrounded sums. The comparison and limit of Sections 5.28 and 5.8 give
$$
 \phi_T\le\frac{14931}{14932}.
$$

### 5.31. A tighter bound for repeated measurements of one void point

This section gives the final parameters of test II and supersedes the numerical evaluations involving that test in Sections 5.1–5.30. The two shifted-vertex tests, the radii, the trims, the whole-edge and short-edge weights, the vertex thresholds and the edge-ball bound are unchanged. The verifier runs the new comparison throughout. The effect therefore includes measurements at every level.

#### Replacing the seven weights

At a void point use the same radii in units of $\rho$. Replace the sphere sum in Section 5.1 and its edge coefficient by
$$
 F^{\rm II}=.0412F_{1.22}+.1990F_{1.60}+.1277F_{1.88}+.3211F_{2.15}
             +.1330F_{2.36}+.3320F_{2.51}+.1490F_{2.68},
 \qquad G=.1911 .
$$
These are positive weights summing to $1.303$. The volume coefficient remains $\lambda_2=.303$, with $h_2=.80$. Thus the summation giving (9) applies with $L=2\rho/.1911$. The former coefficient $.191$ is replaced by $.1911$ on the length term in every use of test II, including every remainder. This does not change the unrelated side-distance entry $.191$ of the table in the face argument.

#### A bound for the first contributing coordinate

In **affected_edges** for test II, use the notation of Section 5.3, with distances in units of $\rho$. Consider the positive main length $w$ when no end band contributes. From either endpoint, let $s$ be the infimum of the coordinates that contribute, $Z$ the axial coordinate of the projection of the void point, $z$ the perpendicular distance, and $b=\sqrt{1-z^2}$. All contributing coordinates are in $[s,Z+b]$. Consequently
$$
 Z-s\ge w-b,\qquad
 u=\sqrt{z^2+\max(0,w-b)^2}\ \le\sqrt{z^2+(Z-s)^2}.
$$
For $s<2.28$ take a sequence of contributing points tending to $s$ from within the part below $2.28$. The middle bound of Section 5.30 implies $u\le(43500/(587\cdot190))s$. For $s\ge2.28$ the coordinate itself suffices. In both cases
$$
 Z\ \ge\ w-b+\min(2.28,\ (587\cdot190/43500)u).
$$
This remains true for a disconnected set of contributing coordinates. Use the maximum with the existing bounds, separately from either endpoint. The integer comparison uses a lower bound for $z^2$, an upper bound for $b$, and the lower endpoint of $w$. Integer square roots and division are rounded down. In **affected_edges** and **ends**, use $.81649658$ as a lower bound for $\sqrt{2/3}$ on the nonnegative axial projection, since $3(.81649658)^2<2$. For the main interval $Z\ge2.10-b+w>0$, and in **ends** use the positive lower bound in Section 5.3.

#### Retaining the other payments

The nonedge, end-band, second-family, paired-chord, extra-band and gap checks all use the new weights. The enlarged-ball comparison subtracts $.303V+.1911 b_0$ in its remainder test. The code also recomputes the face remainders, the cone bounds and the allowances for active vertices. For the three tiers in Section 5.28 the following pairs bound cost from above and allowance from below, in billionths,
$$
 (8097278,9160404),\quad(7392441,7472961),\quad(1605087,2410632).
$$

Every earlier numerical lower bound for a face payment that depends on test II is replaced by the checks below when used in the final comparison. All the rates and subdivisions in those checks are fixed. In order, the minima in the four intermediate comparisons, rounded down in trillionths, are
$$
 1425607,\qquad 3203874,\qquad 4607386,\qquad 5869362 .
$$
In Sections 5.19 and 5.20 use $1425500$ and $3203800$ as lower bounds before multiplying by $4/5$, giving $1140400$ and $2563040$ in the same units. The checks for Sections 5.21 and 5.22 still give more than $4607000$ and $5865000$ before multiplication. These successive estimates replace one another.

For the final paired comparison of Section 5.30 the last five entries are at least
$$
 11771077,\quad12055114,\quad12302235,\quad12517120,\quad11702888 .
$$
The minimum over all paired rows is at least $10198286$ at index 16. The deeper and mean alternatives give at least $10367039$ and $15862050$. All three exceed $10190000$, so the final term remains $S_F=8152000/10^{12}$. It is the only face term added at the end.

#### Density

Keep $K,E,E'$ of Sections 5.8 and 5.28 with $\kappa=1.104$. The constant $K$ is independent of $G$. The program checks
$$
 (1+\lambda_2)K<.00063L,\qquad E<.00315L,\qquad E'<.000418L.
$$
For a comparison with the former calculation, put $c=1910/1911$. Then $L$ and $J=L/(2p(1+\lambda_2))$ both change by the factor $c$. Thus the term $JS_2$ in the surviving-length sum changes by that factor too. The other terms of that sum and $S_F$ remain fixed. Apply the same final inequality and limit of Sections 5.28 and 5.8 using the new totals. The reciprocal of the guaranteed empty fraction is below $14923.765$, giving
$$
 \phi_T\le\frac{14923}{14924}.
$$

### 5.32. A transverse circle and stronger local volume bounds

This section gives the final calculation for the upper endpoint. Use $\delta_4=.023$, $\delta_5=.0026$, and $\varepsilon_+=.001738$. The previous numerical tables for these three constants describe earlier stages. Below I specify the replacement tests for Sections 3 and 4. Section 5.31 still specifies test II. The changes later in Section 5 are confined to the multiplier on the edge terms, the checks involving it and the resulting density. As throughout, the local results are lower bounds on void.

The key extra condition is a simultaneous test on three neighbors of a centered edge. Each neighbor individually could occupy its desired amount of space. On one transverse circle they can require more than a full turn between them and the owner.

#### The obstruction

A wedge $K$ with edge through the origin has opening $\theta=\arccos(1/3)$ and unit axis $k$. On a circle centered on and perpendicular to the axis it takes up angle $\theta$. The other pieces are two broad neighbors $A,C$ and a narrow wedge $B$. The letters describe their local shapes. Every pair of interiors is disjoint. Work in a ball about zero of radius at least $.81$. The measurements below can also be scaled together by any positive number, including the required ball radius.

Write the inequalities for a neighbor as $n_1\cdot X\le-a,\ n_2\cdot X\le b$, with unit outward normals, $n_1\cdot n_2=-1/3$, $b\ge-a$ and $a\ge0$. A cap uses only the first plane. Let $s$ be the distance to the piece and $D$ the distance to the line of intersection of its planes, infinite for a cap. For a wedge $D^2=a^2+(3b-a)^2/8$. The foot on the first face is feasible if $b\ge a/3$, in which case $s=a$. Otherwise $s=D$.

**Claim.** These three rows cannot hold together in the presence of $K$.

| Neighbor | Nearness | Further restrictions |
|---|---:|---|
| $A$ | $s_A\le .010$ | $D_A\ge .52$ |
| $B$ | $s_B\le .080$ | $D_B\le .100$ and $b_B\ge .010$ |
| $C$ | $s_C\le .420$ | $D_C\ge .81$ |

For example the line distances $.54,.083,.834$ with entry distances $0,.071,.412$ on the positive branches satisfy the table. The proof allows the three lines to point in different directions.

#### Two broad faces

Put $R=.52$. Both $A$ and $C$ have $s=a$. If they are wedges then $b=a/3+\sqrt{8(D^2-a^2)/9}$. Thus $b_A>.42$ and $b_C>R$. Write the first plane conditions for $A,C$ as $e\cdot X\ge a_A$ and $f\cdot X\ge a_C$ with unit inward normals $e,f$.

Inside the open radius-$R$ ball, $A$ may be enlarged to its whole first cap. Indeed the plane disk belongs to $A$ by $D_A\ge R$ and the positive branch. Each other piece has interior points at distances less than $b_A$ and $R$, so they start outside that cap and cannot cross the plane disk without overlapping $A$. This argument uses the original convex pieces. The second plane of $C$ is inactive here. In the larger open ball of radius $.81$, the first plane disk of $C$ likewise belongs to $C$. The owner is outside the entire first cap there by the same argument, using its interior points arbitrarily near zero.

The two signs of the owner axis now give
$$ |e\cdot k|\le .01/R,\qquad |f\cdot k|\le .42/.81 . $$
Use closure for boundary points. The horizontal unit projection $e'$ of $e$ satisfies $|e-e'|<.02$, and the unnormalized projection has length above $.999$. There is a unit polar direction of $K$ within chord distance $.02$ of $e$. Indeed the projection of $e$ onto the full closed cone $K$ has length at most $.01/R$ by the outside-cap condition. Its orthogonal residual lies in the polar cone and has length at least $\sqrt{1-(.01/R)^2}>.9998$. Normalizing that residual gives the claimed chord bound.

#### How far can the third edge tilt?

Separate the interior of $B$ inside the open radius-$R$ ball from the entire open cone $K$. They are disjoint. Homogeneity gives a horizontal unit polar vector $v$ with $v\cdot X\ge0$ throughout this portion of $B$. It also satisfies $e\cdot X\le a_A$ there. Write $\beta=v\cdot e'$. Polar directions form an arc of length $\pi-\theta$, so $v\cdot e\ge-1/3-.02$ and $\beta>-.36$.

For the opposite inequality, $B$ contains a ball of radius $.153$ inside the radius-$R$ ball. Move from the closest point $P$ of its edge line along its inward perpendicular bisector by $\sqrt3(.153)$. The center $Y$ so obtained satisfies $|Y|\le .10+\sqrt3(.153)<.367$. The ball fits because $\sin(\theta/2)=1/\sqrt3$. The two separating inequalities on this ball imply
$$(v-e)\cdot Y\ge 2(.153)-.01=.296.$$
Consequently $\beta\le1-(.296/.367)^2/2+.02<.70$.

Let $g$ be the unit direction of the line of $B$, $d=|P|$ and $L=\sqrt{R^2-d^2}>.50999$. Both $P\pm Lg$ satisfy the two separating inequalities by closure. Adding the resulting estimates gives
$$ L(|v\cdot g|+|e\cdot g|)\le a_A+(v-e)\cdot P\le .01+d|v-e|. $$
Writing $T$ for the length of the horizontal projection of $g$, the two-dimensional Gram formula implies
$$ T\sqrt{1-\beta^2}\le |v\cdot g|+|e'\cdot g|. $$
Indeed in coordinates $v=(1,0)$ and $e'=(\beta,\sigma)$, the squared left side is the sum of the squared scalar products minus twice their product times $\beta$. Use $|e-e'|<.02$ and $|v-e'|=\sqrt{2-2\beta}$. For $p=d/L$ this yields
$$ T\le p\sqrt{2/(1+\beta)}+\frac{.01/L+(1+p).02}{\sqrt{1-\beta^2}}<.41 . $$
The first square root is below $1.77$ and the denominator in the second term is above $.714$. In particular, every unit normal perpendicular to $g$ has axial component of magnitude below $.41$ and horizontal projection length above $.91$.

#### Four angular intervals on one circle

Choose the sign of $k$ so $f\cdot k\ge0$. Take the circle on the sphere of radius $R$ in the plane $k\cdot X=z=.1144$. Its radius is $\rho=\sqrt{R^2-z^2}>.507$. Below, all angles are in radians. We only count arcs whose interior points satisfy the relevant inequalities strictly. Overlap of two such arcs would give overlap just inside the sphere as well.

* $K$ uses $\theta>1.23$.
* $A$ uses at least $3.09$, since its horizontal threshold on the unit circle is at most $(.01+z(.01/R))/(.999\rho)<\cos(3.09/2)$.
* For $C$ put $t=f\cdot k$. Its threshold is at most $(.42-zt)/(\rho\sqrt{1-t^2})$. The derivative has the sign of $.42t-z$, so the maximum is at zero or $.42/.81$. Both endpoints are below $\cos(1.17/2)$. Hence $C$ uses at least $1.17$.
* Let the horizontal projections of the outward normals of $B$ have lengths $x,y$ and make angle $\omega$. Their sum has norm at least $.91\sqrt{4/3}$ because the original sum is perpendicular to $g$ and has length $\sqrt{4/3}$. Thus
$$ \tfrac43(.91)^2\le (x-y)^2+2xy(1+\cos\omega)\le .09^2+2(1+\cos\omega). $$
This gives $\pi-\omega>1.10$.

For the last piece each plane permits at least a semicircle shortened at each end by $\arcsin(t_i)$, where
$$ t_1=\frac{(a_B+z\, n_1\cdot k)_+}{\rho x},\qquad
t_2=\frac{(-b_B+z\, n_2\cdot k)_+}{\rho y}. $$
If at most one numerator is positive, their sum is at most $.08+.41z$. If both are positive their sum is at most $.08-.01+1.155(.41)z$, using the axial bound on $n_1+n_2$ of norm $\sqrt{4/3}<1.155$. This too is below $.08+.41z$. Therefore $t_1+t_2<\sin(.28)$ and convexity of arcsine on $[0,1]$ with value zero at zero gives $\arcsin t_1+\arcsin t_2<.28$. The arcs centered on the two projected inward normals overlap in an arc of length at least $1.10-.28$. Indeed, if neither of the shortened arcs contains the other, the sum of their half widths minus $\omega$ suffices. If one contains the other, the shorter has length at least $\pi-2(.28)$.

The four angular lengths total at least $1.23+3.09+1.17+1.10-.28=6.31>44/7>2\pi$. This contradiction proves the claim. The rational checker uses alternating series through the negative tenth-degree term for cosine and the negative cubic term for sine.

#### How the circle enters the four-piece test

In Sections 3.1–3.3 for four pieces the new rank bounds are $.306,.423,.427$. Use the previous one- and two-piece lower bounds in the first two rank tests. For the third, if the last neighbor arrives at or beyond $.427$, delete it temporarily. In each interior ball centered on the owner's axis the remaining pieces are caps, wedges or absent. There are at most three, including the owner as a centered wedge. Apply (A4) of Section 4.5 with $H=1,\ m=2,\ t_0=.5,\ D=.10817$. This use of (A4) needs only the three-piece result, so there is no circularity. It gives
$$ U(1)\ge 2(.10817)(.5)^3-\tfrac34(.073)^2=.02304575>.023. $$

Use the same subdivision and comparison as in Sections 3.3–3.5 with the new table **FOUR**. A leaf tagged **circle** contains four comparisons in place of one. Use zero-based indices as in the program. The owner is separate. Neighbors $A,B,C$ have entry indices $0,1,2$ respectively. Here $j=2$, $k=1$, so $C$ has the most distant line and $B$ has the nearer line of the first two. There are no cap slots since the upper line bound is strictly below the unit radius. With the integer endpoints of Section 3.3 let
$$ m=\max(950,\lceil1000v/420\rceil,\lceil1000w/80\rceil),\qquad \lambda=m/1000 . $$
The tests check that the radius $.81\lambda$ fits, $D_C\ge g/1000\ge .81\lambda$, $s_C\le v/1000\le .42\lambda$, and $s_B\le w/1000\le .08\lambda$. By the circle exclusion at scale $\lambda$, at least one of the following weakened closed restrictions holds. The entries are in thousandths.
$$
1000s_A\ge\lfloor m/100\rfloor,\quad
1000D_A\le\lceil520m/1000\rceil,\quad
1000b_B\le11,\quad
1000D_B\ge\lfloor m/10\rfloor .
$$
For the third use $.01\lambda\le.011$. The verifier checks a separate set of weights on each of these four regions. In **joint_region** only the named slot is restricted and every other slot keeps its original domain. All 83 such leaves are checked. The 539 terminal regions, counting each set of four as one, give a minimum of at least $.023000298$ with the original subdivision and rounding rules. The rank and deletion comparisons also exceed $.023$.

#### Five pieces

Use the rank bounds $.100,.153,.244,.436$ in this order. For rank $j$ use (B) of Section 4.5 with $n=5$ and $H=1$. Its proof uses only the first four constants and $d_5=0$. At rank four we may also use (A4) with two balls of nominal radius $.5$ and $D=.023$. The four resulting lower bounds when an arrival is missing, rounded down to billionths, are
$$2662701,\quad2602355,\quad2614952,\quad2678000.$$
Each exceeds $2600000$. All of these rank tests are before any cap replacement.

Use $h=.54$ in Section 3.2 in place of $.585$. If any distant wedge or cap requires that reduction then all pieces enter the radius-$.54$ ball by the preceding paragraph. A deletion would already give $.023(.54)^3>.0026$ in original units. Otherwise the entry bounds remain true after resorting. The four tests **CAPS** use radii relative to this smaller ball and multiply the resulting lower bound by $(.54)^3$. In the other case all four neighbors are ordinary wedges with line distances at most $.54$. Use **FIVE** in the full ball with initial intervals $[0,436],[0,244],[0,540]$ in thousandths for the last entry, the third entry and the larger of the first two line distances. In addition to the pair correction in Section 3.3 use the listed nonnegative combinations of (L) in Section 4.5 on the first two arrivals ordered by line distance. This use of (L) requires just the two wedges and the owner. The last field of a terminal node gives the reference radii and coefficients, scaled as in Section 4.5.

For each volume atom of radius $l$, in either comparison, take the last-slot lower distance $z$ in test units. The void credit is the maximum with zero of
$$
 m(.023)t_0^3-\tfrac34 mt_0(t_0-z)_+^2,\qquad
 t_0=\lfloor C\min(l/m,1.042z)\rfloor/C,\qquad m=1,2,3,4 ,
$$
where $C=10^8$ is the arithmetic scale. For a positive $t_0$ use (A4) inside radius $mt_0$ after deleting the last neighbor. In every subball the pieces left are caps, wedges or absent and the owner is centered, so the improved four-piece result applies. Reinstating the deleted piece costs at most the displayed cap allowance since its distance is at least $z$. This explains the new rate argument in **bonus_value** and the use of the credit on the last slot alone. The 16 comparisons including the cap cases give at least $.002600405$.

#### From the two local constants to the measuring ball

In Section 4 take $e=.001738$ at the final pass. Retain $t=.870$, $k=1.174$ and $d=.359$. Where **plus_sides** is used, take the passes $.001590,.001710,.001735,.001738$ in that order. For the last pass the two side balls use $.001735$ at their own scales. The program checks the inequalities for every pass. All implications that do not use the side balls are checked directly at the last threshold.

Use the same rank radii in Section 4.2 and $\delta_4=.023$. In Section 4.3 the scale in the table is $1.016$ through the row ending at 75, and $1.007$ thereafter. The intervals overlap at the change. For the enlarged rows the ratio used to bound the other entries relative to the subball still uses the smaller factor $1.007$. In the affine estimate $B_0$ there replace $.943$ by $.9428091$, whose square exceeds $8/9$. This tightening allows the larger test radii. The verifier checks each convex exclusion at the new endpoints and each exterior sphere radius against $.55$. The output for each cap row is the central estimate alone. Use **plus_sides** before comparing with $e$. For example, the central estimate for the row ending at 25 is at least $.001679984$ and the side balls increase it beyond $.00173844$.

For Section 4.5 keep the entry bounds $.088,.136,.215,.331$ and apply the new four-piece constant in (A4) and (B). In particular the bound at the fourth threshold with $H=.702$ exceeds $.0017786$. The remaining inequalities use the same 57 **LATE** leaves as before. We can improve all their volume credits without changing the multipliers. Let $M$ be the actual void out to one of the volume radii $l\le .815$ in original unit-ball normalization. Let $V$ be the old credit used on the last slot, computed with $D_0=.0226$. Write $D=.023$. The old estimate was the maximum with zero of quantities $D_0 mt_0^3-P$ for nonnegative cap losses $P$. Each of the same choices now gives
$$ M\ge Dmt_0^3-P\ge (D/D_0)(D_0mt_0^3-P). $$
Hence $V\le(D_0/D)M$, including when $V=0$. Let $z_0$ be the lower bound on the fourth entry over the whole leaf. Applying (A4) with $t_0=\min(l/m,z_0)$ and $H=mt_0$ gives an independent bound $M\ge Dmt_0^3$ with zero cap loss. For $z_0=0$ use nonnegativity. Together these give
$$ M-V\ge (D-D_0)\max_{1\le m\le8}m\min(l/m,z_0)^3.$$
This uses just one copy of $M$. The code checks the old last-slot inequality and adds the right side multiplied by the atom weight. The minimum on the 57 leaves is at least $.001739517$.

In Section 4.6 keep the entry bounds and comparison weights of the preceding calculation. In particular use $.331$ as the fourth upper bound in the later case. The arithmetic still uses $.002370$ as the smaller five-piece constant for the last-slot comparison. For $s_5\ge.702$ we can add
$$ (.0026-.00237)\sum_j q_j\min(l_j,.702)^3 $$
to the resulting bound because the ball preceding the fifth arrival up to each of these radii has at most five pieces, all caps or wedges, including the centered owner. The tip bound excludes tips from these smaller balls. Only one fifth-slot credit is used. The earlier case needs no change. The minimum over the two cases is at least $.001795805$. The comparisons for unselected pieces retain nonpositive upper bounds even with the larger allowance added back. This proves (3) with $\varepsilon_+=.001738$.

#### Applying the increased multiplier

Keep $\varepsilon=.001559$ in the normalization of the edge and face terms. In Section 5.28 use
$$ \gamma=.001738/.001559,\qquad \kappa=1.104,\qquad g_+=1.114790. $$
The verifier checks $1<g_+\le\gamma$ and $(g_++\kappa)^2\le4\gamma\kappa$. The first-family vertex costs are at most $8111212,7405162,1607849$ in billionths, respectively. The allowances from Section 5.31 are at least $9160404,7472961,2410632$ in the same units. For the second family $1.114790(403962)<482126$ suffices. The additional integrated cost still uses $\kappa=1.104$.

The lifted survival amount before face terms is at least $755579515$ in trillionths. The face term is $8152000$ in these units. Using the same denominator as in Section 5.31 gives a reciprocal deficit below $14898.405$, hence at least $1/14899$ empty in the large-volume limit. The boundary passage is unchanged. This applies to arbitrary rotations and translations throughout.

### 5.33. A smaller overlap on each exterior sphere

The final estimate in this section uses $\varepsilon_+=.001752$ in (3). Retain the four- and five-piece results in Section 5.32. The changes are to the exterior correction in Section 4.3, the rank and cap tables, the four-neighbor test of Section 4.5, one entry range in Section 4.6 and the final multiplier in Section 5.28. All numerical bounds below on empty volume are lower bounds unless stated otherwise.

#### The curved strip

Use the notation of Section 4.3, in units of the subball radius. Keep the preliminary estimate on the overlap with the artificially extended cap. In orthonormal coordinates $n,e$ and their common perpendicular write
$$
 n\cdot X=q+H,\qquad y=e\cdot X,\qquad z=X_\perp,\qquad
 b_*=\sqrt{1-q^2}.
$$
On the exterior sphere of radius $u>1$ the possible overlap satisfies
$$
 0<H\le D(y-b_*),\qquad 0<L\le b_*,\qquad q\le Q\le DL .
$$
These properties use the same $D$ and $L$ as in **spill_cost** in Section 4.3. Here $D>0$ because the upper entry bound $h$ is positive. The total overlap is bounded by this one strip since all included pieces other than the artificially extended cap are mutually disjoint up to null sets.

Put $W_0=u^2-1$. We need only consider $|z|\le\sqrt{W_0}$ since $(q+H)^2+y^2\ge q^2+b_*^2=1$. At fixed $z$ write $w=W_0-z^2$ and $f=\sqrt{b_*^2+w}$. Move on this latitude by increasing angle $\alpha$ from the point with coordinates $(n\cdot X,y)=(q,f)$, towards larger $n\cdot X$. Use only the arc with $y>0$. There $H$ increases and $y$ decreases. Thus the portion with $0\le H\le D(y-b_*)$ is an initial interval. Throughout it
$$
 f^2-y^2=H(2q+H),\qquad
 2q+H\le D(y+b_*)\le D(y+f).
$$
In particular $f-y\le DH$. Hence
$$
 \frac{d}{d\alpha}\big(H-D(y-b_*)\big)
 =y+D(q+H)\ge f+Dq\ge f.
$$
The expression being differentiated begins at $-D(f-b_*)$ and is nonpositive on the whole interval. Its angular length is therefore at most
$$
 \frac{D(f-b_*)}{f}=\frac{Dw}{f(f+b_*)}.
$$

For a rational lower bound on that denominator take
$$
 c=1+\frac{L}{L+u},\qquad A_0=2L^2 .
$$
Since $L\le b_*\le f\le u$, we have
$$
 f(f+b_*)=2b_*^2+w+\frac{b_*w}{f+b_*}\ \ge\ A_0+cw .
$$
On $0\le w\le W_0$ use the chord
$$
 \frac{1}{A_0+cw}
 \le\frac{1}{A_0}\left(1-\frac{cw}{A_0+cW_0}\right).
$$
After clearing positive denominators the difference is $c^2w(W_0-w)\ge0$. The normalized spherical area element is $d\alpha\,dz/(4\pi u)$, as the parallel radius cancels the factor from the slant of the sphere. For integration from $-\sqrt{W_0}$ to $\sqrt{W_0}$ the two polynomial integrals are
$$
 \int w\,dz=\frac43 W_0^{3/2},\qquad
 \int w^2\,dz=\frac{16}{15}W_0^{5/2}.
$$
Thus the **total** possible overlapped fraction is at most
$$
 E_{\rm curved}=\frac{D W_0^{3/2}}{6\pi u L^2}
 \left(1-\frac{4cW_0}{5(2L^2+cW_0)}\right).
$$
This replaces $E$ in Section 4.3. In this derivation $L$ was the actual rational lower bound chosen by the verifier from the beginning. The program evaluates the positive correction factor with that same $L$ using rational arithmetic. It retains the previous upward rounding for $D$ and $\sqrt{W_0}$ and the lower bound on $\pi$. No monotonicity of the correction factor as a function of the rounding is needed.

#### Revised comparisons for the edge measurement

Use five passes with thresholds $.001590,.001710,.001735,.001738,.001752$. The rule for **plus_sides** stays the same, always using the preceding threshold at the two side balls. Keep $k=1.174$, $t=.870$, $d=.359$. The final pass suffices for all comparisons that do not use the side balls.

In Section 4.2 the four radii are now
$$
 .125(1.007),\quad .173(1.007),\quad .244(1.010),\quad .426 .
$$
The third rank bound including the two side credits is at least $.001752515$. Use these separate factors wherever Section 4.3 invokes Section 4.2. The cap table uses $z=1.016$ up to and including the row ending at 75 and $z=1.010$ thereafter. The two ranges overlap at the transition. In the row from 225 to 244 use radius $485z/1000$ instead of $486z/1000$. Every rank factor used for the first three neighbors is at most $z$, so the existing divisions by the tabulated radius still round in the safe direction. In particular the last entry bound for the changed row is at most $244/485<.507$. For the last three rows the lower bound on cap distance is at least the third rank radius. Keep the affine estimate in Section 5.32. All convex exclusions, exterior radii and coverage checks are repeated. The 55 comparisons use 77,383 rectangles and each exceeds $.001752$ after side credits. The central numbers printed by the code precede those credits.

In Section 4.5 use $.089,.136,.215,.330$ for the four entry bounds. The corresponding missing-entry estimates are at least
$$
 .001786376,\qquad .001757472,\qquad .001752834,\qquad .001757016 .
$$
Here the fourth estimate uses $H=.702$, $m=2$, $D=.023$ in (A4). For the four early wedges apply (A4) directly with this value of $D$ to the last volume credit in each test. In particular, for a volume radius $l\le.815$ and lower bound $s$ on entry of the last wedge, use the maximum with zero over $m=1,2,3,4$ of
$$
 m t_0\left(.023t_0^2-\tfrac34(t_0-s)_+^2\right),
 \qquad t_0=\lfloor 10^8\min(l/m,1.042s)\rfloor/10^8.
$$
The zero choice needs no invocation of (A4). For each positive choice use (A4) at $H=mt_0$ and monotonicity of the unnormalized empty volume out to $l$. There is a single such credit per volume atom. Omit the previous adjustment based on $.0226$ in Section 5.32. The new **LATE** tree starts at $[0,330],[0,215],[0,136]$ in thousandths and uses 89 for the first entry after ordering the first pair. All other rules for the traversal and the reference inequalities are unchanged. The 86 terminal comparisons over 967,504 rectangles give at least $.001752078$.

In Section 4.6 allow $.247$ for entry three, retaining $.126,.175$ for entries one and two. Use $.331$ as before in the later fourth-entry comparison, since $.330$ is already forced there. Keep the remaining comparisons of Section 5.32, including its fifth-slot adjustment. Over 9,151 rectangles the lower bound is still at least $.001795805$. This finishes (3) with the increased threshold.

#### Final ratio

In Section 5.28 use
$$
 \varepsilon=.001559,\qquad \gamma=.001752/.001559,\qquad
 \kappa=1.104,\qquad g_+=1.123709.
$$
The same checks give $1<g_+\le\gamma$ and $(g_++\kappa)^2\le4\kappa\gamma$. In billionths the three first-family vertex costs are at most $8176107,7464407,1620713$. The corresponding allowances are at least $9160404,7472961,2410632$. For the second family $1.123709(403962)<482126$ suffices. The integrated charge is unchanged since $\kappa$ is unchanged.

In trillionths the lifted survival sum before face terms is at least $761624613$ and the face term is $8152000$. All other terms in the final ratio are as in Section 5.32. The reciprocal deficit is less than $14781.414$, giving
$$
 \phi_T\le \frac{14781}{14782}.
$$
The finite-family count and limiting argument are unchanged, with all rotations and translations allowed.

### 5.34. Using the same position for area and volume

This section raises the right side of (3) to $\varepsilon_+=.001765$. Keep the local bounds of Section 5.32 and the curved strip of Section 5.33. We first give the revised geometric comparisons, then a way of verifying the edge rectangles faster and the new vertex estimate required to use this gain globally.

#### Edge measurement

In Sections 4.2 and 4.3 apply **plus_sides** in six passes with successive targets
$$
 .001590,\ .001710,\ .001735,\ .001738,\ .001752,\ .001765.
$$
Start with the central estimate alone. In every subsequent pass use the preceding fraction at each side. The comparisons independent of those passes use the highest threshold. Retain $k=1.174$, $d=.359$, $t=.870$. The four radii for Section 4.2 are
$$
 .125(1.007),\quad .173(1.007),\quad .244(1.0125),\quad .426 .
$$
In particular with $r=.24705$ the third comparison gives
$$
 .10817 r^3+.003504\big((.815-r)/1.685\big)^3>.001765210 .
$$

In Section 4.3 use a scale factor $z=1.016$ through the row ending at 75, and $z=1.0125$ after that. The intervals still overlap at 75. Each factor for the first three ranks is at most $z$, and the last three rows start no earlier than the new third rank radius. Use the affine upper bound of Section 5.32. The changed nominal radii and successive upper cuts for the last slot, in the notation of the cap table, are
$$
\begin{array}{c|r|l}
 [i,j]&\text{radius in units of }z/1000&\text{cuts in thousandths}\\ \hline
 [150,190]&443&275,\ 551\\
 [225,244]&484&253,\ 507\\
 [365,443]&533&458
\end{array}
$$
For each row the final cut times its nominal radius is at least $244000$. Use the weights and bounds in **tests** in **local_shell**. All convex exclusions, coverage and exterior corrections are repeated. The 55 comparisons use 77,444 rectangles. Including the two side credits, the minimum exceeds $.00176517$.

In Section 4.5 the strict upper bounds on the ordered entry distances are now
$$
 .089,\qquad .137,\qquad .216,\qquad .331 .
$$
If one fails, the corresponding lower bound for empty volume from the axial tests is at least, respectively,
$$
 .001786376,\qquad .001793684,\qquad .001776075,\qquad .001778603 .
$$
The fourth uses (A4) with $H=.702$, $m=2$, $t_0=.351$ and $D=.023$. Use the last-slot volume credit of Section 5.33 unchanged.

The **LATE** tree starts with $[0,331],[0,216],[0,137]$ for entries four, three, two in thousandths. As before, only the first two pieces are reordered by line distance, and the earlier of their entries is bounded by 89. There is an additional kind of split. Tag 4 divides the range of **line distance** of the third piece in entry order at 190, initially from 0 to 540. Both children include the cut. A leaf with range $[g,h]$ may also intersect the third entry range with $[0,h]$ since distance to the wedge is at most distance to its edge line. This imposes no additional lower bound on its entry. For thresholds $x\le y$, $x\le0$, the line distance $D_3$ satisfies
$$
 8D_3^2=8x^2+(x+3y)^2.
$$
Thus **joint_region** uses the usual lower and upper bounds on each square over a rectangle to reject only distances outside the specified range. The reference inequalities on the first two slots and the last-slot credit are unaffected. This gives 129 terminal comparisons over 1,273,063 rectangles with a minimum of at least $.001765102$.

In Section 4.6 allow $.248$ in the third slot since $.24705<.248$. Keep $.126,.175,.331$ in the other slots and the fifth-slot adjustment of Section 5.32. Over 9,175 rectangles the lower bound is still at least $.001795805$. This completes (3) at the new threshold.

#### One position determines both area and volume

Here is a faster way of certifying some of the same rectangles in Section 5.3. It does not alter any price or hypothesis. The two incident thresholds and the length cannot simultaneously take their low values in the area term and their high values in the volume and length terms.

Use physical coordinates in the current local units. For a feasible choice write
$$
 x\le \xi\le X,\qquad y\le\eta\le Y,\qquad w\le\lambda\le L
$$
for the two incident thresholds and the length, respectively. Write $F$ for the weighted area fractions with three thresholds, $V$ for the weighted two-plane volume fractions at $h$ and (when used) $.25$, and $c$ for the length coefficient before division by two. Use the same weights throughout, in the integer price units of **affected_edges**. Keep every fixed discount from the original comparison valid throughout the rectangle.

Apply the refinement only when both **extra** and **whole** are false. Let $B$ be the computed upper bound on half the chord, $M$ the end trim and $H$ the largest priced radius. We have $M-B+w\ge0$ in these calls. At $\lambda=w$ the program forms a lower bound $q$ by rounding
$$
 .81649658(M-B+w)-(X+Y)/2
$$
downward, possibly also to a coarser grid. Put
$$
 z(\lambda)=\min\{H,\min(q,H)+.816(\lambda-w)\}.
$$
This threshold is valid by Section 5.3, since the true half chord is at most $B$ and $\sqrt{2/3}>.81649658>.816$. When there is no cutting end plane we may impose this threshold as well. It is sufficient to lower bound
$$
 F(\xi,\eta,z(\lambda))-V(\xi,\eta)-c\lambda/2
$$
before the fixed discounts. The earlier rectangle bound uses $F(x,y,z(w))-V(X,Y)-cL/2$ with outward rounding.

**Bounds on increments.** Enlarge each of the three threshold intervals to multiples of $1/32$ by rounding outward. For the third one first bound the top by adding $.816(L-w)$ rounded upward to $\min(q,H)$ and then capping at $H$. Consider a single radius $R$ and one threshold $t$ in its enlarged interval $[i,j]$. If the interval is not strictly inside $(-R,R)$ take the lower slope zero by monotonicity. Otherwise fix the remaining thresholds at values at least $u,v$. For the first of them the allowed half angle on the boundary circle of the moving plane is at least
$$
 \alpha(t,u)=\arccos\!\left(\operatorname{clamp}_{[-1,1]}
  \frac{-t-3u}{\sqrt{8(R^2-t^2)}}\right).
$$
This follows by projecting its inward normal perpendicular to the moving normal, using their dot product $-1/3$. Bound the numerator above by $n=-i-3u$. Take $|t|$ as large as possible for $n\ge0$ and as small as possible for $n<0$ in the denominator. The resulting upper bound on the quotient gives a lower bound $a$ for the half angle. Obtain $b$ for the other half angle in the same way.

The projected unit normals have dot product $(-1/3-1/9)/(1-1/9)=-1/2$. Thus a lower bound for the angular length allowed by both constraints is
$$
 J=\max\{0,\ 2(a+b-\pi),\ \min(2a,2b,a+b-2\pi/3)\}.
$$
The second term follows by inclusion and exclusion on the circle. The third uses the intersection of two real intervals of half lengths $a,b$ whose centers are $2\pi/3$ apart. This intersection projects onto the circle without repetition except possibly at endpoints. Surface integration in parallel strips gives a lower slope $J/(4\pi R)$ for the area fraction. For the two-plane volume test the corresponding slice is a disk segment cut by just one other plane. Its angular factor $\alpha-\sin\alpha\cos\alpha$ is increasing on $[0,\pi]$. Hence a lower slope for that volume fraction is
$$
 \frac{3(R^2-\max(i^2,j^2))}{4\pi R^3}
 (a-\sin a\cos a).
$$
These are bounds on increments by integration. No derivative at contact is required.

Use the angle and segment enclosures of Section 3, subtracting 100 units in the angle scale from **angle_only** or the segment component of **parts** and bounding below by zero. The former computes the same first component as **parts**. Use **PI** plus one unit where an upper bound on $\pi$ is needed. The slopes are rounded down in units of $W$ per unit of unscaled distance, with coordinates in the program divided by $C$.

Sum the respective slopes with the positive prices to get $F_1,F_2,F_3$ and $V_1,V_2$. Compare $F$ with its lower corner by increasing one threshold at a time. Compare $V$ with its upper corner the same way. For instance, the improvement in the first variable is at least
$$
 F_1(\xi-x)+V_1(X-\xi)\ge\min(F_1,V_1)(X-x).
$$
Whenever $z$ can reach $H$, every third slope vanishes by the interval rule. Otherwise its displacement is $.816(\lambda-w)$. We can therefore add the following to the earlier lower bound, rounding down throughout,
$$
 \min(F_1,V_1)(X-x)+\min(F_2,V_2)(Y-y)
 +\min(.816F_3,c/2)(L-w).
$$
The program tries this when the old comparison failed and the widths are at most $1/8$. If the new comparison fails, it subdivides as before.

#### Using the gain near vertices

Use the vertex accounting of Sections 5.26 and 5.28. Increase the cutoff for the $.019$ allowance from $.112r_*$ to $.162r_*$. A void point this near a vertex is less than $.219\rho$ away. In units of $\rho$, each first-family center on an incident edge is at least $1.22$ from the vertex while the measuring radius is at most one. Thus no such center reaches the point since $.219+1<1.22$. Nonincident edges are out of range by the altitude bound. For the second family the same direction test still allows at most one incident edge, since the half angle is less than $30^\circ$. This costs at most $.0137$, and we continue to reserve the separate $.001$.

Use units of $\rho$ and the cone at the vertex, which suffices since $(2.68+.219)\rho<.816$. With $h=.8$ write $x=s_h-h$ on each ray as in Section 5.28. Then $|x|\le .219$. The same ray on every larger test II sphere satisfies $s_R\ge R+x$ by the reverse triangle inequality. On the part of the cone where $l\le x\le u$, radial integration at $h$ and projection perpendicular to the ray at $R$ give the following lower bound for area payment less volume charge, per unit fraction of the cone's solid angle,
$$
 \omega\sum_R a_R (1+l/R)^2-.303(.043871)(1+u/h)^3 .
$$
Here $a_R$ are the weights of Section 5.31, and the lower and upper solid angle fractions are $\omega$ and $.043871$. Partition directions by the 438 successive intervals of width $.001$ from $-.219$ to $.219$, assigning shared endpoints to just one interval. In each interval the expression is at least $.040786433$. Multiplying each estimate by the corresponding fraction of the cone and summing therefore covers $.0137+.019+.001=.0337$.

Finally take
$$
 \varepsilon=.001559,\quad\gamma=.001765/.001559,\quad
 \kappa=1.104,\quad g_+=1.131958 .
$$
As before $1<g_+\le\gamma$ and $(g_++\kappa)^2\le4\kappa\gamma$. Include the new cutoff in the list of breakpoints. The three first-family vertex costs in billionths are at most $8236126,6881459,1632611$, respectively, against allowances of at least $9160404,7472961,2410632$. The second-family check uses $1.131958(403962)<482126$. The integrated charge stays the same because $\kappa$ stays the same.

In trillionths the lifted sum before face terms is at least $767215599$ and the face term remains $8152000$. With the remaining terms as in Section 5.33, the reciprocal deficit is less than $14674.837$. The same finite-family count and limit give
$$
 \phi_T\le\frac{14674}{14675}
$$
for arbitrary rotations and translations.

### 5.35. Opposite points and a combined sphere estimate

Keep the entire edge measurement of Section 5.34, including $\varepsilon_+=.001765$. Two changes improve the passage to arbitrary packings. First, a small measuring radius excludes some simultaneous contributions from opposite sides of an edge chord. We use the distance from the edge line and the extent of the set of small radii in this exclusion. Second, we pay for the integral involving $U C$ with the sphere fraction and the unused part of test II together.

#### Revised weights

In Section 5.13 use
$$
 a=.51,\quad a_0=.5076,\quad f=.970,\quad
 k_1=2055780,\quad k_2=2065500,\quad
 \mu=(a/a_0)^3<1.0143.
$$
Keep the same piecewise definition of $T_j$. In particular the plateau lies strictly between levels $41(50000)$ and $42(50000)$, in the interval already omitted in the face sums, and $k_0=1900000<k_1$. All later uses of these symbols in the first family take the new values. No changes are made to the trims, the end band weight $.21$, or the extra copies in Sections 5.17 and 5.18.

For the second family of Section 5.9, let $s$ be distance along the edge to the nearer endpoint in units of $\rho$. Use $\xi(s)=.0137$ through $2.01$, $.0126$ from there through $2.50$ and $.0019$ afterwards. Since the trim $2.25r_j$ in this family is less than $2.01\rho$ at its last level, the pre-deletion weight is now
$$
 [6(19)+12\rho(11\cdot 2.01+107\cdot 2.50)]/10000
   -12(2.25)r_j(.0137).
$$
Use this in the sum of Section 5.9. The maximum rate stays the same. **second_layer** may keep its old upper weights since they dominate all three new rates. **paired_edge_boxes** and **band_test** use the upper rate $.0137$ through $2.50$ and $.0019$ thereafter. **gap_test** uses all three rates. A redundant cut at $3.49$ between equal rates is harmless.

#### Accounting for the extent of the short contributions

Fix the void point as in Section 5.13, measure in units of $\rho$ along the contributing edge and write $d$ for the perpendicular distance to its line, $b=\sqrt{1-d^2}$. Use $t_0$ for a signed coordinate from the foot, to avoid confusion with the incident margins. Only the first family of Section 5.13 is counted here, before the separate copies in the end and gap tests. When a short contribution occurs, the two estimates of (21) now read
$$
 2b-.013,\qquad w+.0143w_a.
$$
Indeed $q=435/587$, $D=359/1174$ satisfy
$$
 q^2+(D+(1-D)a/f)^2<1,\quad f^2>2a^2,\quad
 1-f-2a(.0143)>.013.
$$
Use these exact inequalities in the squared-distance proof, in place of the intermediate bound $.670$. For the band-only alternative, $.86>.013+1.0143(.37)/4$ suffices as before.

Here is a third estimate for **paired_edge_boxes**. It is used only when the axial projection from the nearer physical endpoint is strictly above $2.10$. A short ball centered in the end band could reach at most $1.59+.51=2.10$ from an endpoint. Thus all short contributions come from main centers. By the trim condition, each such $t_0$ failed the shifted vertex test at $k_2$. Let $m$ be the length of the set of contributing short centers, so $0<m\le w_a$. Null sets can be discarded. The supremum of $|t_0|$ on this set is at least $m/2$, since otherwise an interval shorter than $m$ contains it.

For a parameter $u>a$ compare the positions $\pm p$, $p=\sqrt{u^2-d^2}$. Since $d^2+t_0^2\le a^2$, $|t_0|<p$. Use the vertex witnessing the failure at $t_0$ and shift it to parameter $u$. As in Section 5.13, in units of $r_*$ its distance to the center at $t_0$ is at most $Du+(1-D)a$. If both positions contributed, both would be at distance at least $u$ from this shifted vertex. Taking the mean of the squared distances with weights $(p+t_0)/(2p),(p-t_0)/(2p)$ gives
$$
 u^2\le (Du+(1-D)a)^2+q^2(u^2-d^2-t_0^2).
$$
This uses only the common vertex for this one short center. Other short centers may fail because of different vertices.

Let $\delta\le d^2$ be a nonnegative lower bound and $0\le x\le m/2$. Take a sequence of short centers approaching the supremum of the absolute coordinate. The inequality, if both positions contribute, implies
$$
 A u^2-2Bu-815^2 a^2+870^2(\delta+x^2)\le0,
 \quad A=1174^2-359^2-870^2>0,\quad B=359\cdot815a.
$$
It suffices to use the following upper cutoff and half width,
$$
 F=\max\!\left(a,\frac{B+\sqrt{\max(0,B^2+A(815^2a^2-870^2(\delta+x^2)))}}{A}\right),
 \qquad h=\sqrt{F^2-\delta}.
$$
For every positive coordinate greater than $h$ in the chord at most one of the two positions contributes. Consequently the ordinary contributing length is at most $b+h$, including the case $h\ge b$. The weighted length is at most
$$
 \min(w,b+h)+.0143m .
$$
Here $w$ bounds the ordinary contribution including the fractional end band. Its weight is at most one. This argument does not require the contributing set to be an interval.

Use $M$ equal to the computed upper bound for $w_a$. In range $jM/8\le m\le(j+1)M/8$, $0\le j<8$, take $x=jM/16$ rounded down and use the upper endpoint for the last term. The program stores $4CM$ in **ww**, so the coordinate lower bound in units of $1/C$ is the integer part of $j$ times **ww** divided by 64. It takes $\delta$ from the distance lower bound **r2**, rounds each square root up, takes the maximum over the eight ranges and uses the better of this result and the earlier bounds. The loop can stop if a partial maximum has already lost the improvement. The unchanged two-plane and end-plane estimates apply on the same domain. The resulting comparison covers 499,610 rectangles.

The separate checks in Sections 5.17 and 5.18 use the $.0143$ allowance on the entire short span and do not use the new cutoff. They cover 121,915 and 337,103 rectangles respectively. The full-chord and enlarged-ball bounds are rechecked with $1.0143$ in place of $1.009$ and $5100/5076$ in place of $5100/5085$ in the band estimate. The bounds $1$ for the main interval and $.055$ for the band in Section 5.8 are unchanged.

#### Changes to the level sums

Use the new $k_1,\mu$ in every sum in Sections 5.13–5.16. In particular, the vertex price saving is at least $613960$ trillionths and the integer-count saving at least $139073$ trillionths. The short-radius gain is at least $246113$ trillionths, plus $21/25$ of a band gain of at least $14007$ trillionths. The second-family gain is at least $1531797$ trillionths.

As in Section 5.34, use the piecewise vertex test of Section 5.26 for the final charges. In its first two rows replace the factors $1.009,1.062$ by $1.0143,1.068$ since $1.0143(1.052)<1.068$. The plateau can still be charged as a full interval for this upper bound. The older provisional test of multiplying both uniform vertex costs by $1+(\mu-1)a_0$ in Section 5.13 is superseded by this piecewise estimate. The actual bounds, including the multiplier below, are given at the end of this section.

#### A single estimate for the integrated charge

Use the units $r'=1.80\rho$ of Section 5.7. Change its sphere radius from $1.70$ to $H=1.64$. The necessary inequalities $3Hr'<.816$ and $Hr'>2.68\rho$ still hold. Use the same chord calculation as Section 5.7, including both trims. Write $S_i$ for the area fraction on the new sphere, $w'_i$ for the weighted length, and $D_i$ for the unused part of test II after all the payments above. The new comparison is
$$
 \frac{w'_i}{2}\le\frac{S_i}{.160}+\frac{D_i}{.000714}.
$$
Use $D_i\ge0$ whenever the first term suffices. Otherwise apply the very same restrictions as in Section 5.7 on using the remainder. The third margin is at least $.80$ in enlarged units and the squared distance to the remaining line is at least $.25^2$ in units of $\rho$. Hence all vertices are at least $1.44\rho$ away and the second family contributes zero length. Only one line can contribute to test II. Even including the extra copies, the first-family length on it is bounded by the full chord, as checked above. Thus **slack** uses a lower bound for $D_i$ in units of $1/(10000W)$. Clipping the third margin at $H$ is safe for both area and volume on the smaller test since $Hr'>2.68\rho$.

Explicitly let $v$ be the lower bound for $WS_i$, $n$ the upper bound for $Cw'_i$, and $e$ the lower bound for $10000W D_i$. When $2000Cv<160Wn$, the comparison suffices if
$$
 100(160)Ce\ \ge\ 357W(160n-\lfloor2000Cv/W\rfloor).
$$
Dropping the floor on the right only weakens this sufficient condition. Dividing through gives the displayed comparison. The verification uses 189,912 rectangles, including 40,957 accepted using the second term.

Use the $K,L,\lambda_2$ of Section 5.8 and the multiplier convention of Section 5.28. Set
$$
 \kappa=1.125,\quad g_+=1.132124,\quad
 \gamma=.001765/.001559,\quad E_*=\kappa K/.160.
$$
The checks give $1<g_+\le\gamma$, $(g_++\kappa)^2\le4\kappa\gamma$ and $(1+\lambda_2)\kappa K/L<.000714$. Consequently the new retained remainder for a body is
$$
 Z_i^*=\frac{D_i}{1+\lambda_2}+\frac{E_*}{L}S_i-\frac{\kappa K}{L}\frac{w'_i}{2}\ge0 .
$$
After summing, $\sum_i S_i\le1$. This accounts for the entire factor $\kappa$ in the integral of Section 5.28. Use $E_*$ in place of $E+E'$ and $Z_i^*$ in place of $Z_i$ everywhere in the final integration.

To preserve the face payments we show $w'_i/2\le5/2$. The largest face threshold exceeds $H$, so no edge on that face meets the unit ball. All possible edges emanate from the vertex opposite it. If that vertex is at distance at most $\sqrt3$, the upper bound for each of the three weighted lengths is at most
$$
 1.733+1-1.1666+.055(1.1666-.67).
$$
Indeed the axial projection is at most $\sqrt3<1.733$ and the half chord is at most one. The sum of the three upper bounds is less than five.

Otherwise, for any two edge directions from the vertex let $p,q$ be their scalar products with the unit direction from the vertex to the center of the ball. The squared norm of the orthogonal projection onto their span is $(4/3)(p^2-pq+q^2)$ by the dot product $1/2$. Thus $p^2+q^2\le 2(p^2-pq+q^2)\le3/2$. One squared projection is at most $3/4$, so that line is at distance greater than $\sqrt3/2$ and has chord length at most one. The other two lengths are bounded by two each. This proves the required bound for the weighted length in either case.

It follows that $\kappa w'_i/2\le (5/2)\kappa<3$. Every face payment previously using the lower bound $D_i/(1+\lambda_2)-3K/L$ still holds with $Z_i^*$, since the sphere term is nonnegative. In particular $3K/L<.00145$ remains sufficient. The disjointness arguments and the use of the deletion savings are unchanged. No previous integrated charge is added separately.

#### Final estimate

The updated lifted first-family vertex costs in billionths are at most $8265361,6903378,1635541$, against allowances of at least $9160404,7472961,2410632$. The second-family check uses $1.132124(403962)<482126$. The lifted sum before faces is at least $767368900$ trillionths and the face payment remains $8152000$ trillionths. The denominator uses $L+E_*$, with $E_*/L<.003389$. The resulting reciprocal deficit is less than $14669.320$. Applying the finite-family and limiting argument of Section 5.8 gives
$$
 \phi_T\le\frac{14669}{14670}
$$
with unrestricted rotations and translations.

### 5.36. Growing the third test ball and comparing two more line distances

This replaces the numerical edge estimate of Section 5.34. The new right side of (3) is $\varepsilon_+=.001774$ in units of the **unit** ball volume. In the ball of radius $.870$ itself this guarantees a fraction $\varepsilon_+/.870^3>.002693$. Use the same $k=1.174$, $d=.359$, $t=.870$ and the same hypotheses on vertices. All rotations and translations are allowed.

#### The third arrival

Keep the four rank radii from Section 5.34, including $v=.244(1.0125)=.24705$ for the third. Use Section 4.2 with the seven successive targets
$$
 .001590,\ .001710,\ .001735,\ .001738,\ .001752,\ .001765,\ .001774.
$$
Use only the central estimate in pass one. Every later pass uses only its predecessor for the two shifted balls. The first, second and fourth rank arguments use the old central estimates. For rank three the following argument works both in the original packing and after the cap replacement of Section 4.3.

Suppose fewer than three neighbors enter the open ball of radius $v$. Grow the ball to $r=.249$. We first count how many original neighbors can enter this larger ball. Put $H=.55$. By Section 4.1 each such neighbor in the open ball of radius $H$ has at most two effective face conditions. Choose an interior point of it of norm below $r$. Starting there, all displacements pointing into the two defining halfspaces, of length less than $H-r$, stay in the neighbor and the ball of radius $H$. These displacements fill fraction $\alpha$ of a ball of radius $H-r$ in the two-plane case and at least that much for one plane. Here $\alpha=\arccos(1/3)/(2\pi)>.195$ is also the fraction occupied by the centered wedge. The interiors are disjoint, and
$$
 26\alpha(H-r)^3>(1-\alpha)H^3 .
$$
Thus at most 25 original neighbors can enter. A replacement in Section 4.3 deletes pieces and changes at most one surviving body. In that case allow one more neighbor, a total of 26, without extending the artificial cap to $H$. Each subball where the replacement is made has radius above $.35$, so it contains the ball of radius $r$. The count at $H$ used only the original packing.

Retain the centered wedge and the at most two neighbors entering before $v$. Their uncovered volume to $r$ is at least $.10817r^3$ by Section 3. Each other neighbor lies beyond some supporting plane at distance at least $v$, by separation from the open ball. Its volume to $r$ is at most $(r-v)^2(2r+v)/4$. It suffices to use
$$
 B=.10817r^3-26(r-v)^2(2r+v)/4>.00165154 .
$$
This estimate holds for the original void even when proved after cap replacement, because that change can only increase coverage to $r$. The two side balls are taken in the original packing as in Section 4.2. In the last pass the resulting lower bound is
$$
 B+2(.001765)((.815-r)/1.685)^3>.001785330 .
$$
The routine **plus_sides** checks all the preceding passes as well. In the cap table of Section 5.34 split every row through 25 into unit intervals in the nominal cap coordinate. For each interval use the original nominal radius and scale. Recompute the restrictions and upper bounds using the smaller cap interval. The remaining rows use the same radii and scales as before. The new **tests** table gives 109 comparisons over 163,414 rectangles. The outer test of Section 4.6 is unchanged and gives at least $.001795805$.

#### Separating near and far positions of neighboring edges

Section 4.5 still uses the four strict entry bounds $.089,.137,.216,.331$ from Section 5.34. The lower bounds when any one fails exceed $.001786376,.001793684,.001776075,.001778603$, respectively, so they suffice here. Put the first two arrivals in slots one and two by increasing line distance, writing $d_1\le d_2$. Write $d_3$ for the third arrival's line distance. No ordering of $d_3$ with respect to $d_1,d_2$ is assumed.

In addition to the entry coordinates, carry two closed intervals $[g_2,h_2]$ and $[g_3,h_3]$ for $d_2,d_3$ in thousandths of the unit radius. Both start as $[0,540]$. At a split of type 4 cut the third interval at its specified interior point. At type 5 cut the second one. The two children include the cut in either case. A split of type 3 assigns the earlier of the first two arrivals to each possible slot in turn. All splits preserve the intervals of the other coordinates. At a leaf, use the following line distance intervals in **joint_region** in slot order:
$$
 [0,h_2],\qquad [g_2,h_2],\qquad [g_3,h_3],\qquad [0,540].
$$
The first follows from the ordering. Intersect the entry range with the interval from zero to the upper line bound in each slot. This is valid because the line lies in both closed defining halfspaces and the nearest point on it is strictly inside the unit ball. Reject a rectangle by line distance only when the bounds on $8x^2+(x+3y)^2$ place the entire rectangle outside the prescribed range. The line comparisons (L) themselves are unchanged. A single set of weights can no longer use the near position of an edge in one part of the estimate and its far position in another when those positions are in different children.

The 177 leaves of **LATE** give 995,294 rectangles and a minimum lower bound of at least $.001774148$. These comparisons and the other tests above prove the new local estimate.

#### Applying the improved estimate

Use Section 5.35 with the same $\kappa=1.125$ and $E_*=\kappa K/.160$. Change only
$$
 \gamma=.001774/.001559,\qquad g_+=1.137872.
$$
Then $1<g_+<\gamma$ and $(g_++\kappa)^2\le4\kappa\gamma$. The lifted vertex costs in billionths are at most $8307326,6938428,1643845$ against respective lower allowances $9160404,7472961,2410632$. For the second family $1.137872(403962)<482126$. The face payments use the same remainder and the integrated error is unchanged. The lifted sum before faces is at least $771264975$ trillionths and the face contribution is $8152000$ trillionths. The final reciprocal deficit is below $14595.997$. The limiting argument of Section 5.8 now gives
$$
 \phi_T \le \frac{14595}{14596}
$$
for arbitrary orientations and translations.

### 5.37. Using the positions of the same neighbors in two concentric balls

This section replaces the final estimates of Section 5.36. It raises the right side of (3) to $\varepsilon_+=.001785$, in units of the **unit** ball. Thus at least $.001785/.870^3>.002710$ of the ball of radius $.870$ is empty under the same vertex conditions. Keep $k=1.174$, $d=.359$, $t=.870$.

Use the first six passes of Section 5.36 and replace the target of its last pass by $.001785$. The third-rank central estimate with both sides still gives more than $.001785330$. We check the first, second and fourth central estimates, the 109 ordered cap tests and the outer comparison with this raised target. The cap and outer weights have not changed.

#### Entry bounds when the other pieces are tips

In Section 4.5 use the ordered entry distances $s_i$ of the four ordinary neighbors. Use the new upper bounds
$$
 .089,\quad .137,\quad .217,\quad .332.
$$
For the first three, the right side of (B) at the corresponding threshold exceeds $.001786376$, $.001793684$, $.001799589$, respectively. For the fourth, use (A4) with $D=.023$, $H=.702$, $m=2$, $t_0=.351$ and $s=.332$. This gives more than $.001799136$. Thus all four strict upper bounds hold under the small-void assumption. The fourth test also applies when another ordinary piece first appears at distance at least $.702$. Thus the **LATE** tree now starts with $[0,332],[0,217],[0,137]$ in thousandths for entries four, three and two. Use the same line intervals and two possible orders for the first pair as in Section 5.36.

In Section 4.6 keep $.126,.175,.248$ and allow $.332$ for entry four in the case $s_5\ge.702$. Keep the fourth-entry bound $.426$ for $s_5<.702$ and the adjustments of Section 5.32 for the last slot. The outer comparison now uses 9,185 rectangles and gives at least $.001795805$.

#### Reusing the entry distances at radius $R=.268$

Consider only a leaf whose fourth entry has lower bound at least $R$, whose earlier two lines have upper bound at most $.190$ and whose third line has lower bound at least $.190$. In this paragraph suppose also $s_3\le S$ with $3S^2<R^2$. The open ball of radius $R$ contains the owner and the first three neighbors. The fourth neighbor and the tips have zero volume there.

The first two edge lines are inside that ball. If the third is outside or tangent, replace that wedge there by its first cap. We verify that its entry remains $s_3$ and the other pieces can be kept. In the notation of Section 1.2 its thresholds are $-a,b$, with $0\le a\le S$ and $b\ge-a$. If $b\le S$, then $|3b-a|\le4S$ and the line distance squared is
$$
 a^2+(3b-a)^2/8\le3S^2<R^2,
$$
a contradiction. Thus $b>S\ge a$, so the first face foot belongs to the wedge and $a=s_3$. On the first face disk in the open ball the second inequality holds strictly. Indeed it holds at the foot and equality anywhere on the disk would put the line inside the open ball.

Each other piece has an interior point of norm less than $\min(b,R)$ because its entry is at most $S$. Such a point satisfies the second inequality strictly. If it were inside the first cap it would already be inside the wedge, which is impossible. If the piece had any interior point inside the open first cap, a segment of interior points in the open ball would cross the first face disk and then meet the wedge interior. This is also impossible. The enlargement therefore preserves disjoint interiors and can only reduce the void.

Rescale by $1/R$ and use Section 3.3 with the third arrival designated farthest, using assigned line distance one for a cap. Label the neighbors in entry order in the smaller ball. If the earlier of the first pair has the nearer line use $k=0$ in **verify**, otherwise use $k=1$. This is exactly the index of the earlier arrival in the larger ball's pair sorted by line distance. Either choice in a tie must use the same labels throughout. The interval checks and weak inequalities are valid at their endpoints.

The table **INNER** gives eleven conditional four-piece bounds. In the next table entry intervals are in thousandths of the original radius, $D$ is a fraction of the smaller ball and the final column counts leaves of **LATE** using the row.

| Order | Third entry | Second entry | $D$ | Uses |
|---:|---:|---:|---:|---:|
| 0 | 81–99 | 0–18 | .0233 | 2 |
| 1 | 81–99 | 0–18 | .0233 | 2 |
| 0 | 81–108 | 13–27 | .0243 | 6 |
| 0 | 81–108 | 27–81 | .0249 | 4 |
| 0 | 81–108 | 54–81 | .0276 | 2 |
| 1 | 81–108 | 54–81 | .0259 | 4 |
| 1 | 81–108 | 41–81 | .0236 | 9 |
| 1 | 81–98 | 9–27 | .0232 | 4 |
| 0 | 81–98 | 9–27 | .0245 | 3 |
| 0 | 81–98 | 27–54 | .0262 | 2 |
| 1 | 81–98 | 27–54 | .0232 | 4 |

For each row **inner_bounds** checks that the scaled and outward-rounded entry intervals cover the indicated ranges. Both earlier entries divided by $R$ are at most $.306$ and the third is at most $.427$. Thus the usual cuts $.306,.423,.427$ lose nothing. We do not infer stronger entry bounds from $D$. The line interval starts at or below $.190/R$ in scaled units and continues to one. Its consecutive closed subintervals are checked without gaps, with the entry intervals held fixed. **verify** uses the original four-piece procedure with $j=2$ in zero-based indexing and the row's order. The caller checks that the actual lower bound exceeds $D$ on each subinterval. These 95 subintervals require 94,503 rectangles.

#### Payment for the smaller ball

A leaf with a nonnegative table index may use just that one row, after checking its order and the inclusion of its entire relevant domain. In the notation of the tree, if $[l,h],[u,v],[w,b]$ are the three entry intervals for ranks four, three and two, then the upper end for rank two can be reduced to $\min(b,v,h)$ by ordering. We check $l\ge268$, $h_2\le190\le g_3$ in thousandths, and both entry ranges against the row. Other leaves use the old comparison alone.

Only volume terms at radius $R$ are changed, with total weight $p$ (the sum of weights at code $-2680$ divided by $W$). For a lower entry bound $z\ge R$, **bonus_value** already gives $.023R^3$ on these terms. The single-ball choice attains it. All other choices have $mt_0\le R$, so $m t_0^3\le R^3$ and the cap cost is nonnegative. The code uses $z$ at least the leaf lower entry bound. Replacing the existing allowance by $D R^3$ adds exactly
$$
 p(D-.023)R^3
$$
to the lower bound in unit-ball terms. A rounded-down allowance in an individual rectangle stays conservative. All other terms and the compensation for tips remain as before.

For the new **LATE** tree 42 of 300 leaves use these conditional tests. The 300 leaves require 1,954,752 rectangles. The minimum lower bound is at least $.001785098$. This proves the new local estimate together with the remaining comparisons above.

#### Passing to the whole packing

In Section 5.35 retain $\kappa=1.125$ and $E_*=\kappa K/.160$. Use
$$
 \gamma=.001785/.001559,\qquad g_+=1.144876 .
$$
Then $1<g_+<\gamma$ and $(g_++\kappa)^2\le4\kappa\gamma$. The lifted vertex costs are at most $8358461,6981137,1653964$ in billionths, against respective lower allowances $9160404,7472961,2410632$. Also $1.144876(403962)<482126$. With the same face payments and integrated error, the lifted sum before faces is at least $776012381$ trillionths, and faces contribute $8152000$ trillionths. The final reciprocal deficit is less than $14507.637$. Applying Section 5.8 gives
$$
 \phi_T\le\frac{14507}{14508}
$$
for arbitrary rotations and translations.

### 5.38. Two adjacent balls and the second face of a wedge

We improve the right hand side of (3) to $\varepsilon_+=.001788$ in units of the **unit** ball volume. Use $k=1.174$, $d=.359$, $t=.870$ and the same vertex conditions as in Section 5.37. The fraction guaranteed empty in the ball of radius $.870$ is therefore at least $.001788/.870^3>.002715$. The changes below are to the edge estimate. All orientations are allowed.

#### How many neighbors enter the third test ball?

For Section 4.2 use the six targets of Section 5.36 through $.001765$, then $.001785$, $.0017878$, $.00178799$ and finally $.001788$. In the first pass use the central estimate only. Each later pass uses only the preceding target on both sides. Keep the first, second and fourth central estimates. The other comparisons for this induction are checked at the final target.

For rank three in Section 5.36 put $H=.55$, $r=.250$, $v=.24705$. For each original neighbor entering the open ball of radius $r$ take an interior point $x$ with $|x|<r$. By Section 4.1 there are at most two relevant halfspaces in the $H$ ball. Starting at $x$, directions inward for both faces stay in the neighbor until reaching the sphere of radius $H$. They form a spherical sector of angle $\theta=\arccos(1/3)$, of area $4\pi\alpha$ where $\alpha=\theta/(2\pi)$. With fewer faces use a sector of this angle in the allowed directions.

Average over this sector. In coordinates with the sector symmetric about longitude zero write
$$
 u=(\sqrt{1-z^2}\cos\phi,\sqrt{1-z^2}\sin\phi,z),
 \quad -1\le z\le1,\quad |\phi|\le\theta/2 .
$$
The area element is $dz\,d\phi$. The mean direction has magnitude
$$
 \frac{\pi}{4}\frac{2\sin(\theta/2)}{\theta}
 =\frac{1}{4\sqrt3\,\alpha}<.74,
$$
using $\int_{-1}^1\sqrt{1-z^2}\,dz=\pi/2$, $\sin(\theta/2)=1/\sqrt3$ and $\alpha>.1959$. Thus $q=x\cdot u$ averages at most $q_0=.74r$. The distance along this ray to the sphere is
$$
 \ell=\sqrt{H^2-|x|^2+q^2}-q
 \ge\sqrt{H^2-r^2+q^2}-q .
$$
The last function of $q$ is convex and decreasing. Its mean is at least its value at $q_0$, which exceeds $.3385$ since $.3385^2+2q_0(.3385)+r^2<H^2$. By convexity on nonnegative arguments the mean of $\ell^3$ exceeds $.3385^3$. Polar integration from $x$ gives volume at least $\alpha(.3385)^3$ in units of $4\pi/3$.

These volumes have disjoint interiors, and the owner occupies $\alpha H^3$. Since $18\alpha(.3385)^3>(1-\alpha)H^3$, at most 17 original neighbors enter. Allow one more after the replacement in Section 4.3 as in Section 5.36. Only the count for the original packing used $H$. With at most two neighbors entering before $v$ the central estimate is therefore
$$
 .10817r^3-18(r-v)^2(2r+v)/4 .
$$
Including the two sides in the final pass gives more than $.001795716$. All 109 ordered cap comparisons pass using 163,414 rectangles. The smallest result including the sides exceeds $.00178800267$. The outer estimate of Section 5.37 still exceeds $.001795805$.

#### Entry bounds in Section 4.5

Keep the cuts $.089,.137,.217,.332$ and the setup of Section 5.37. For the first entry modify (B) at $j=1,n=5,s=.089,H=.815$. On each side take $h=\lfloor L/w\rfloor$ balls of radius $w=.094$ and one of radius $b=L-hw$ if positive. Here $0\le b\le s$. Assign each late neighbor to the side opposite the sign of its supporting normal's axial component, choosing one side for zero. In every ball on each side first remove the neighbors assigned to that side. The term with the minimum in (B) applies with $hw^3+b^3$ in place of $hs^3+b^3$. For a removed neighbor the signed distance to its supporting plane from any center on that side is at least $s$, with the center on the unoccupied side. Restoring all removed neighbors therefore costs in total at most
$$
 h(n-j)(w-s)^2(2w+s)/4 .
$$
The small end balls have no cost. Each neighbor is charged on one side only. The central term of (B) is unchanged.

Use (B) unchanged for entries two and three, and Section 5.37 for the fourth. The four results exceed $.001813531,.001793684,.001799589,.001799136$, respectively. The argument for a fifth ordinary neighbor entering at distance at least $.702$ is unchanged.

#### Two balls with exact cap heights

In Section 4.5 only, consider a volume term of radius $l\le.815$. There are no tips within that radius. We give alternatives to **bonus_value** for a lower bound on $U(l)$, taking a maximum. Do not use the new alternatives on the $.268$ term in leaves using Section 5.37's special correction. That correction still replaces precisely the old $.023$ allowance there.

First write $z$ for a lower bound on $s_4$ and $u$ for one on $s_3$. In **two_counts** take either $(a,D)=(z,.023)$ or $(a,D)=(u,.108170)$. In the first case the moving piece is neighbor four. In the second case remove neighbor four first and the moving piece is neighbor three. Without the moving piece, Section 3 gives empty fraction at least $D$ in each ball centered on the owner's edge inside the $l$ ball, counting the owner among the remaining pieces. Use $m=1,2$. In the rest of this local construction $t$ denotes the grid floor of $\min(l/m,a/(1-2D))$, and $e=(t-a)_+\le.217t$. The bound after restoring the moving piece, in the ball of radius $mt$, is
$$
 P=m\left(Dt^3-e^2(3t-e)/4\right).
$$
Zero radius gives zero. For $m=1$ this follows directly by the cap formula. For $m=2$ use the construction of (A4) with $H=2t$, $v$ a unit supporting normal pointing into the moving piece, $k$ the oriented unit axis, $c=v\cdot k\in[0,1]$. The centers $Z_i k$ and radii are
$$
 Z_1=-t/(1+c),\qquad Z_2=t(1+3c)/(1+c)^2,\qquad
 r_1=t(1+2c)/(1+c),\qquad r_2=t(1+2c)(1-c)/(1+c)^2.
$$
The balls fit, $Z_2-Z_1=r_1+r_2\le2t$, and $cZ_i+r_i=t$. Thus each intersection with $v\cdot X\ge a$ has cap height at most $e$ or is a whole ball. The volume sum in units of $t^3$ is
$$
 J(c)=2(1+2c)^3(1+3c^2)/(1+c)^6,\qquad
 J'(c)/J(c)=6c^2(3-c)/((1+3c^2)(1+c)(1+2c)).
$$
Thus $J$ increases from $J(0)=2$. For $c\le1/2$ the smaller radius is at least $4t/9$ since $r_2/t=1- (c+3c^2)/(1+c)^2$ decreases. Both cap formulas apply. Their sum is at most $2e^2(3t-e)/4$. For $c>1/2$ keep the exact formula on the larger ball and use $3r_2 e^2/4$ on the smaller, even if the cap fills that ball. This costs at most $e^3/4$ extra. The inequalities
$$
 .023(J(.10)-2)>.000210,\qquad
 .023(J(.50)-2)>.000210+.217^3/4
$$
prove the bound and even give an extra $.000210t^3$ when $c\ge.10$.

In the second case restore the fourth neighbor once, charging at most $(mt-z)_+^2(2mt+z)/4$ for the entire centered ball. Take the maximum over the alternatives and the previous allowance. The normal for each supporting plane is available from convexity as in (A4). The case of a zero lower bound on the moving piece uses $t=0$.

#### Space excluded by the other face

There is another alternative, **clipped_pair**, just for the fourth neighbor. In a rectangle with upper endpoints $x_1,y_1$ for its two thresholds, put $a=-x_1\ge0$, $b=y_1$. Use the two outward face normals $n_1,n_2$ of Section 1.2. The neighbor lies inside
$$
 v\cdot X\ge a,\qquad n_2\cdot X\le b,\qquad
 v=-n_1,\qquad n_2\cdot v=1/3 .
$$
Use these relaxed planes only to bound the volume it can occupy. Use $D=.023$, $m=2$ and $t$ as above with this $a$ in place of $z$. If $e=0$, keep $P$. Otherwise $e\le.046t$. For $c\ge.10$ we have just shown that the bound can be increased by $.000210t^3$.

Suppose $0\le c\le.10$. Then both radii are at least $r_0=.89t$. Measure depths $p\ge0$ into the first cap from the cutting plane. Write
$$
 X=Z_i k+(a-cZ_i+p)v+\xi,\qquad \xi\perp v .
$$
Let $s$ be the component of $\xi$ along the normalized projection of $n_2$ onto $v^\perp$. Since the projection has length $\sqrt8/3$, every point with
$$
 s>h_i=(3b-a-3Z_i(n_2\cdot k-c/3))/\sqrt8
$$
violates the second inequality, even at depth zero. The depth term can only increase $n_2\cdot X$.

Set $R^2=e(2r_0-e)$. For $|\xi|\le R$ the first cap contains, starting at $p=0$, length at least
$$
 \sqrt{r_i^2-|\xi|^2}-r_i+e
 \ \ge\ \sqrt{r_0^2-|\xi|^2}-r_0+e
 \ \ge\ (R^2-|\xi|^2)/(2r_0).
$$
The middle expression increases weakly with the ball radius by rationalization. For the last inequality rationalize the difference from $r_0-e\ge0$, using $|\xi|^2\le R^2$ and denominator at most $2r_0$.

Integrate this lower length over the disk on the forbidden side. For a nonnegative threshold $h_i$ the volume excluded from the first cap, in units of $4\pi/3$, is at least $F(h_i)$, where
$$
 F(h)=\frac{1}{2\pi r_0}\int_h^R (R^2-s^2)^{3/2}\,ds\quad(0\le h<R)
$$
and $F=0$ beyond. Indeed at fixed $s$ the integral of the quadratic lower length across the chord is $2(R^2-s^2)^{3/2}/(3r_0)$. If either threshold is negative, that ball alone saves at least $F(0)=3R^4/(32r_0)$.

If both thresholds are nonnegative, use that $F$ is nonnegative, decreasing and convex on $[0,\infty)$, directly from its derivative. The weights
$$
 \lambda=\frac{Z_2}{Z_2-Z_1}=\frac{1+3c}{2+4c}\le13/24,\qquad
 1-\lambda\le1/2
$$
cancel the unknown axial term. Both are at most $4/7$. With $h=(3b-a)_+/\sqrt8$ the sum of the two excluded volumes is therefore at least
$$
 F(h_1)+F(h_2)\ge (7/4)[\lambda F(h_1)+(1-\lambda)F(h_2)]
 \ge(7/4) F(h).
$$
For $h<R$, replace $R+s$ by $R+h$ in the factorization of $R^2-s^2$ under the integral. This gives $F(h)\ge(R-h)(R^2-h^2)^{3/2}/(5\pi r_0)$. Since $\pi<22/7$, the following single addition to $P$ works for **all** inclinations and threshold signs
$$
 \min\left\{.000210t^3,\quad
 \frac{3R^4}{32r_0},\quad
 \frac{49(R-h)_+(R^2-h^2)_+^{3/2}}{440r_0}\right\}.
$$
We can subtract these forbidden parts from the cap costs because in the small-inclination case the exact first caps were charged in deriving $P$. The two balls have disjoint interiors. Take the maximum of this result and **two_counts**. No additions are made across alternatives.

#### Integer verification

Use grid $1/C$, $C=10^8$. Both routines return lower bounds in units $1/(4\cdot10^6 C^3)$. The grid floors in choosing $t$ define the balls themselves. For **clipped_pair**, the squared disk radius is rounded down, $h$ up by taking the integer square root of the floored squared value and adding one. If this clears the disk radius, take zero extra. Otherwise all factors in the last expression are nonnegative. Round square roots in the numerator down, then divide rounding down and take the minimum, including the limit $840t^3$ in grid volume units. For **two_counts** the third entry lower endpoint comes from the current branch, the fourth from the rectangle and the branch as in Section 4.5. All new allowances are constants over their respective rectangles, so the old derivative bounds apply without change.

Keep the eleven auxiliary tables of Section 5.37. The new **LATE** tree checks 325 leaves, with 1,300 calls of which 1,046 have distinct arguments. The final slot carries both the lower endpoint for neighbor three and the flag for the correction at $.268$. The line slot is immaterial when the line list is empty. Caching identifies only identical tests after this normalization. Counting repetitions, the tree checks 1,663,018 rectangles. The smallest resulting lower bound exceeds $.001788013$. This completes the local estimate.

To save time **read_splits** decodes a base85 string with bzip2 compression. The first 850,573 bytes guide **local_bounds**, the remaining 1,391,095 guide the distinct late tests. Each byte requests a split or a test. After the ordinary geometric rejections, a 1 requires subdivision with the same midpoint and **both** children, and a 0 requires the full bound to pass. Without a byte the verifier evaluates the bound and subdivides on failure. The program checks consumption of both streams. To repeat without using the data, assign **None** to **cue** and omit the two end-of-stream checks. Recording 1 at subdivisions and 0 at successful comparisons in the corresponding traversals regenerates the instructions. No decisions are needed for the eleven auxiliary tables.

#### Global estimate

In Section 5.35 take $\kappa=1.125$, $E_*=\kappa K/.160$ as before and
$$
 \gamma=.001788/.001559,\qquad g_+=1.146783 .
$$
Then $1<g_+<\gamma$ and $(g_++\kappa)^2\le4\kappa\gamma$. The lifted vertex charges are at most $8372383,6992765,1656719$ in billionths against respective lower allowances $9160404,7472961,2410632$. Also $1.146783(403962)<482126$. With unchanged face payments and integrated error, the lifted sum before faces exceeds $777304971$ trillionths and faces contribute $8152000$ trillionths. The reciprocal deficit is less than $14483.765$. Thus Section 5.8 gives
$$
 \phi_T\le\frac{14483}{14484}
$$
for arbitrary rotations and translations.

### 5.39. Balancing directions on three spheres

Set $\varepsilon_+=.001795$ in (3). Keep $k=1.174$, $d=.359$, $t=.870$ and the vertex conditions of Section 5.38. As before $\varepsilon_+$ is measured in units of the **unit** ball volume. Dividing by $.870^3$ gives a void fraction greater than $.00272587$ in the smaller ball.

#### Entry and cap bounds

In Section 4.2 keep the induction of Section 5.38 through $.00178799$. Use $.001794$, then $.0017949$ and finally $.001795$. The central estimates, tip inequalities and outer comparison keep their earlier proofs. For the ordered caps keep the 109 rows and their old domains. We tighten 19 of the upper bound lists. The code checks every row, including the cost of the exterior spheres. The smallest extended cap result exceeds $.001795030$. The thin cap estimate for the third rank exceeds $.001796237$, and the outer test exceeds $.001795805$.

In Section 4.5 use the four strict entry limits $.089,.137,.217,.332$. For ranks $j=1,2,3$ use Section 5.38's variant of (B) for all three ranks. With $n=5$, $p=5-j$ and $H=.815$, retain $s,r,L$ from (B). Take the respective side radii $w=.098,.150,.227$ and put $h=\lfloor L/w\rfloor$, $b=L-hw$. In each case $0\le b\le s\le w$. Delete on each side the late neighbors assigned to it by the supporting normals as in Section 5.38. Count the two sides as in (B) with $h w^3+b^3$ in place of $h s^3+b^3$. Each of the $p$ deleted neighbors can cost at most $h(w-s)^2(2w+s)/4$ upon restoration. It is charged on only one side, and the remainder ball there has radius at most $s$. This gives lower bounds exceeding $.001820913,.001880916,.001828427$. Keep (A4) as in Section 5.37 for the fourth rank and the case of an additional ordinary arrival at or beyond $.702$, giving more than $.001799136$.

#### A constraint on the four neighbors

Apply this only to Section 4.5. On each sphere of radius $0<r\le.815$ the only pieces with positive area are among the centered owner and four ordinary neighbors. Any tangency can be discarded. Boundaries have zero spherical area. On the unit sphere of directions let $E_i(r)$ represent neighbor $i$, and use surface measure $d\Omega$. Put
$$
 F_i(r)=\frac{1}{4\pi}\int_{E_i(r)} 1\,d\Omega,\qquad
 M_i(r)=\frac{1}{4\pi}\int_{E_i(r)} u\,d\Omega .
$$
The missing directions have fraction $f(r)=1-\alpha-\sum_i F_i(r)$ and moment $M_*(r)$ of norm at most $f(r)$. The owner has constant moment $M_0$. The integral on the whole sphere vanishes, so $M_0+\sum_i M_i(r)+M_*(r)=0$.

Choose radii $a<b<c$ in this range and weights $d_a=m$, $d_b=-8$, $d_c=8-m$ with $0<m<8$. Write $Z_i=\sum_{r=a,b,c}d_r M_i(r)$. The constant owner cancels since the coefficients sum to zero. For any distinguished index $j$ the triangle inequality gives
$$
 \|Z_j\|-\sum_{i\ne j}\|Z_i\|
 \ \le\ \left\|\sum_i Z_i\right\|
 \ \le\ \sum_{r=a,b,c}|d_r| f(r).
$$
Equivalently,
$$
 \sum_i\left(\sum_{r=a,b,c}|d_r|F_i(r)+\sigma_i\|Z_i\|\right)
 \le 16(1-\alpha),\qquad
 \sigma_j=1,\quad \sigma_{i\ne j}=-1 . \tag{M3}
$$
This holds without fixing the orientations of different neighbors relative to one another. The three measurements of the same neighbor use a **single** pair of face normals.

At a leaf, a record $(a,b,c,m,j,p)$ of **dirs** uses radii in ten-thousandths and zero-based slot indices. Multiply (M3) by $p/W$. The absolute sphere prices $|d_r|p$ are already included in the atom list. The code checks their *combined* cost at every radius used in the records. All remaining prices can therefore be used as before. Since $\sum_r |d_r|=16$, the only change to (5) is to subtract $\sigma_i (p/W)\|Z_i\|$ from the quantity being bounded above for slot $i$, for each record. The charge at radius one controlling the tips remains available in full. All volume and line terms retain their previous meaning.

#### Computing the vector for one wedge

Write the two outward unit normals as $n_1,n_2$, with $n_1\cdot n_2=-1/3$. Here $x,y,r$ denote grid lengths, so the inequalities on directions are $u\cdot n_1\le x/r$ and $u\cdot n_2\le y/r$. Write
$$
 H=r^2-x^2,\qquad K_2=r^2-y^2,\qquad
 D=\tfrac18\sqrt{\max(0,8H-(x+3y)^2)} .
$$
The radicand is symmetric in $x,y$. For $|x|,|y|<r$ let $A$ be the arccosine of $-(x+3y)/\sqrt{8H}$ after clipping to $[-1,1]$ and $B$ the analogous quantity with the thresholds swapped. The following $A,B$ are arc angles, unrelated to the program's two bounds for $\alpha$. With $M$ the moment of this wedge,
$$
 -2\pi M=L n_1+P n_2,\quad
 L=\frac{HA+(x+3y)D}{2r^2},\qquad
 P=\frac{K_2 B+(y+3x)D}{2r^2}. \tag{V}
$$

In fact the surface Laplacian of the position vector on the unit sphere is $-2u$ componentwise. Integration of this identity gives $-2\pi M=\tfrac14\int_{\partial E}\nu\,ds$ for the outward unit conormal $\nu$ in the tangent plane. Put $e=(3n_2+n_1)/\sqrt8$ and complete $n_1,e$ to an orthonormal basis by $f$. The first boundary arc is
$$
 u=(x/r)n_1+(\sqrt H/r)(-e\cos\theta+f\sin\theta),
 \quad -A\le\theta\le A,\qquad
 \nu\,ds=(n_1-(x/r)u)\,d\theta.
$$
Integrating gives $[HA n_1+xD(n_1+3n_2)]/(2r^2)$ after the factor $1/4$, using $\sqrt H\sin A/\sqrt8=D$. Add the swapped expression to obtain (V). This includes full and empty arcs and extends to tangencies by continuity. For a single effective cut $|x|<r\le y$, take $L=H\pi/(2r^2)$ and $P=0$, and exchange these roles for the other cut. An empty or full sphere has zero moment.

For the derivative with respect to $x/C$, moving the cut sweeps a strip with area element $d\theta\,dx/r$. Thus the partial of $-2\pi M$ is $-C/(2r)$ times the integral of $u$ over the angular interval of the first arc, with measure $d\theta$. This yields
$$
 \frac{\partial(L,P)}{\partial(x/C)}
   =\frac{C}{r^2}(-xA+D,3D).
$$
For a redundant second constraint take $A=\pi,D=0$, and for a completely excluded strip take $A=D=0$. Outside the moving cut's range $[-r,r]$ the partial is zero. Swap indices and components for the other derivative. These almost-everywhere formulas suffice on each coordinate segment. Changing a single threshold by $\eta$ changes the moment by at most $|\eta|/(2r)$ in norm, by comparison with the full strip. In particular the components are absolutely continuous even at transitions.

#### Enclosure on a rectangle

All vector components in the following check are coefficients on $n_1,n_2$ in (V), scaled by $S=10^{12}$. By Section 3.5 the angle error is at most 100 units. Its coefficient is at most $1/2$. Flooring $8SD$ has error below one, multiplied by a coefficient at most $1/4$ in absolute value, and final division adds less than one. Hence **firstmoment** has error below 100 in each component including the single-cut cases. For the signed combination use 1,600.

In **momentgrad**, **late_deriv** gives bounds on $SCA/r$ with the appropriate zero extension. Clip the first interval to $[-r,r]$. Bound $8r^2-8x^2-(x+3y)^2$ by separate minima and maxima of the two squares, take positive parts and enclose the square root by its floor and floor plus one. With directed division these give bounds on $SCD/r^2$. If a cut crosses either endpoint, the lower bound on $D$ is zero there and the angular derivative interval includes zero. Multiply the angular bounds by the interval for $-x/r$ and add the bounds for the radical. The second component needs just three times the radical bounds. For a record, combine the three pairs of intervals with their signed coefficients, reversing the endpoints whenever the coefficient is negative.

One must combine the scalar and vector estimates before maximizing. Fix an actual point of the threshold rectangle. Integrate along a horizontal and then a vertical segment from the grid midpoint to this point. For each scalar or vector component there exist slopes in the stated intervals, namely the segment averages, giving its value as an affine function of the two displacements evaluated at this point. Include the true midpoint errors in the constant terms. Retain the volume allowances and the chosen bounds for the line terms on the entire rectangle, as before. For these fixed affine functions each positive norm term is convex. For each negative norm use the negative projection on the direction of its computed midpoint vector, or zero for a zero midpoint vector. This upper bound is affine. Consequently the sum is bounded above by the largest of its four corner values. It suffices to bound each such corner over the allowed slopes and errors. This argument does not require a single affine function to agree with the true moment at every point.

For integers $u,v$ put $Q_2(u,v)=3u^2-2uv+3v^2$. The squared norm is $Q_2/3$. At each corner **momentcorners** encloses both coefficients by directed integer divisions. For a positive norm use the largest $Q_2$ at the four corners of this coefficient rectangle, divide by three and take the integer square root plus one. For the negative term with nonzero midpoint $(l,h)$ the projection of $(u,v)$ is
$$
 \frac{(3l-h)u+(3h-l)v}{\sqrt{3Q_2(l,h)}} .
$$
Minimize the numerator by endpoints. Use the denominator floor for a negative numerator and the floor plus one otherwise, then floor the quotient before negating. The program rounds each weighted correction up and adds the corresponding scalar slope bounds at that same spatial corner. This proves the required upper estimate for every threshold pair. In particular the rule applies at a degenerate interval by setting its displacement to zero.

#### Checks and global estimate

The **LATE** tree uses the partition rules of Sections 5.37 and 5.38, with the same initial ranges. The five entries at a final leaf are atoms, line prices, slot bounds, a reserved $-1$ and the list of three-sphere tests. The conditional $\mathord{.268}$ tables of the last two revisions are unnecessary here. Apply the untagged Section 5.38 volume rule throughout. Of 342 leaves, 149 use no new test and the rest use one to four each. All slot arguments are included in cache keys, with the slot index immaterial if there are neither line nor moment terms and the third entry threshold immaterial outside slot four. The 1,368 calls give 1,089 distinct tests. Counting repetitions, 1,372,669 rectangles pass through the bound or split step. Every leaf gives a result greater than $.001795007$. This completes the local proof.

The subdivision instructions of Section 5.38 now have 850,573 entries for the early tests and 1,083,425 for the late tests. Both streams must be exhausted. A requested split always retains both children subject to the ordinary domain exclusions. The data are bzip2 compressed and base85 encoded. One can ignore the data by assigning **None** to **cue** in **joint_region** and omitting the two checks of stream exhaustion. An additional local replay with different split positions used 1,330,233 rectangles in the late tests, with the same minimum leaf bound.

In Section 5.35 use
$$
 \kappa=1.125,\qquad \gamma=.001795/.001559,\qquad g_+=1.151226 .
$$
Then $1<g_+<\gamma$ and $(g_++\kappa)^2\le4\kappa\gamma$. The lifted vertex charges are at most $8404821,7019857,1663138$ in billionths against allowances $9160404,7472961,2410632$, respectively. Also $1.151226(403962)<482126$. The lifted sum before faces exceeds $780316497$ trillionths and the face term is $8152000$ trillionths. The same integrated error gives a reciprocal deficit below $14428.448$. Thus Section 5.8 yields
$$
 \phi_T\le\frac{14428}{14429}
$$
for arbitrary rotations and translations.

### 5.40. Second moments on three spheres

Use $\varepsilon_+=.001810$ in (3). Keep $k=1.174$, $d=.359$, $t=.870$ and the vertex conditions of Section 5.39. Thus the required void fraction in the ball of radius $.870$ is $.001810/.870^3>.00274865$. Until the final transfer we measure volume in units of the **unit** ball volume.

#### Rank, cap and outer estimates

Keep the simultaneous induction in Section 4.2 through $.0017949$ as in Section 5.39, followed successively by $.001808$, $.0018098$ and $.001810$. Each call of **plus_sides** checks the central estimate alone in the first pass, then the central estimate plus both side credits using the preceding target at each subsequent pass. All tests without side credits must and do exceed the last target on their own. Use the four radii
$$
 .125(1.007)=.125875,\qquad .173(1.008)=.174384,\qquad
 .244(1.016)=.247904,\qquad .426.
$$
Use $v=.247904$ in the third-rank argument with thin caps in Section 5.38. The counting ball still has radius $.250$ and the exterior radius is still $.55$. The estimate with the last side credits exceeds $.001811830$.

In Section 4.3 the units for the nominal cap and radius coordinates are $z/1000$. Use $z=1.01606$ through the row ending at 10, and $z=1.016$ thereafter. The first block reaches $.0101606$ and the second starts at $.01016$, so the overlap is positive. The last row reaches $.443(1.016)>.443$. Every rank multiplier for the first three slots is at most the multiplier in every row. Thus the bounds using nominal ratios in **local_shell** still round up. In the last three rows the designated cap distance is at least $.244(1.016)$, as required in the selection rule.

The **tests** table supplies the nominal radii, consecutive intervals, last-slot cuts, prices and bounds. Up through 25 use the unit intervals of Section 5.36 and the corresponding nominal radii of Section 4.3. For the subsequent right endpoints
$$
 35,45,60,75,90,105,125,150,190,225,244,300,365,443
$$
use respectively
$$
 381,385,388,393,400,410,419,429,442,463,483,490,513,531.
$$
The largest physical radius is $.539496<.54$. The code repeats the convex exclusions using Section 5.32's affine estimate, checks the exterior probes against $.55$, charges spill and covers the last rank. The 109 comparisons use 218,000 rectangles. With side credits each exceeds $.001810074$.

In Section 4.5 use $.089,.137,.217$ as in Section 5.39. The three estimates there still exceed the new target. For the fourth entry use $.333$ in (A4). With $D=.023$, $H=.702$, $m=2$, $q=.351$ this gives
$$
 2Dq^3-\tfrac32 q(q-.333)^2>.001818617.
$$
This also works in the presence of a further ordinary arrival at or beyond $.702$. For Section 4.6 the first three radii round up to $.126,.175,.248$. Use $.333$ for the fourth if $s_5\ge.702$ and $.426$ otherwise. Keep the fifth-slot rules from Section 5.37 and tighten the bounds at the enlarged domains as in **local_shell**. The outer estimate uses 10,414 rectangles and gives at least $.001835805$. This leaves the four-neighbor comparison. We use the untagged volume and line tests of Section 5.39, with the tip and two-ball checks repeated in **late_test**.

#### A quadratic constraint on the four neighbors

Use the spheres and direction sets $E_i(r)$ from Section 5.39. For a patch of directions define
$$
 T(E)=\frac1{4\pi}\int_E(uu^t-I/3)\,d\Omega .
$$
The full sphere has zero tensor by symmetry and trace. Write $T_i(r)$ for the tensor of neighbor $i$ and $T_*(r)$ for that of the missing directions. For radii $0<a<b<c\le.815$ choose $d=3s(m,-8,8-m)$ with $s=\pm1$, $1\le m\le7$. Here $d$ denotes a vector of coefficients only in this comparison. Set
$$
 Z_i=\sum_r d_r T_i(r),\qquad b_r=\max(d_r/3,-2d_r/3).
$$
The centered owner cancels because its patch is constant and $\sum_r d_r=0$. Hence $\sum_i Z_i=-\sum_r d_r T_*(r)$. Project both sides on a unit eigenvector for the greatest eigenvalue of one distinguished $Z_j$. Each other projection is at least the corresponding least eigenvalue. Since $(u\cdot v)^2-1/3$ lies between $-1/3$ and $2/3$ for unit $u,v$, each projection on the right is at most $b_r f(r)$. The three $b_r$ sum to 24 for either sign. Thus
$$
 \lambda_{\max}(Z_j)+\sum_{i\ne j}\lambda_{\min}(Z_i)
 +\sum_{r,i} b_r F_i(r)\le 24(1-\alpha). \tag{Q3}
$$
No common orientation of the neighbors is assumed. Each individual neighbor uses the same coordinate frame at all three radii.

A record $(a,b,c,m,j,p,s)$ in **tensors** uses the units and indexing of **dirs**. Multiply (Q3) by $p/W$. The sphere prices must cover the **sum** of all charges $p b_r$ from (Q3) and all absolute coefficient charges from (M3) at that radius. The code verifies this before using the remaining prices as in Section 5.39. In particular the price at radius one remains available in full. Subtract $p/W$ times the appropriate eigenvalue from each slot's upper estimate, in addition to its (M3) corrections.

#### Computing the tensor and its partial derivatives

Use orthonormal axes $n_1,e_1,e_3$ where $n_2=(-n_1+\sqrt8 e_1)/3$. For the tensor $2\pi T_i$ store the entries $(xx,yy,xy/\sqrt8)$ in these axes. Reflection across the plane of the normals kills the two mixed entries involving $e_3$ and the last diagonal is minus the sum of the first two. In this calculation set
$$
 X=x/r,\quad Y=y/r,\quad R^2=1-X^2,\quad
 D=R\sin A/\sqrt8=\tfrac18\sqrt{\max(0,8R^2-(X+3Y)^2)} .
$$
Here $A$ is the clipped half-angle of Section 5.39. This $D$ is that section's radical divided by $r$. On the first arc, when $|X|<1$, use
$$
 u=Xn_1+R(-\cos\theta\,e_1+\sin\theta\,e_3),\qquad -A\le\theta\le A .
$$
The outward conormal is $\nu=(n_1-Xu)/R$ and $ds=R\,d\theta$. The coordinate functions $u_i u_j-\delta_{ij}/3$ are restrictions of homogeneous harmonic quadratics, so their surface Laplacian is $-6$ times themselves. Indeed the ambient polynomials are $x_i x_j-\delta_{ij}|x|^2/3$ and the radial part of the Laplacian contributes $2(2+1)$ on the unit sphere. Integration gives $2\pi T_i$ as $-1/12$ times the boundary integral of $\nu u^t+u\nu^t$. Integrating the three stored components of this latter expression over the first arc gives
$$
 4X R^2 A,\qquad -2X R^2(A+\cos A\sin A),\qquad (4X^2-2)D .
$$
Use $R^2\cos A\sin A=-(X+3Y)D$. This identity includes a full or empty arc since then $D=0$. Skip a boundary with $|X|\ge1$. Empty and full spheres have zero tensor. Tangencies follow by continuity. For the second arc exchange $x,y$ and use normal and tangent $(-1,\sqrt8)/3$ and $(\sqrt8,1)/3$. Thus before adding its contribution, transform its three components $(a,b,h)$ to
$$
 ((a+8b-16h)/9,\ (8a+b+16h)/9,\ (-a+b+7h)/9).
$$

Moving the first cut sweeps a strip of solid angle $d\theta\,dx/r$. The partial of $2\pi T_i$ in $x/C$ has components
$$
 \frac Cr\left((X^2-1/3)A,\ \tfrac12(R^2(A+\cos A\sin A)-2A/3),\ -X D\right).
$$
Use zero outside the moving range and exchange and rotate for the other partial. Each integrand component is bounded, so comparison to the full strip proves absolute continuity along coordinate lines, including through tangency.

#### Directed bounds

Multiply all stored components by $S=10^{12}$. In **tensor_value** each local angle coefficient after division by 12 has magnitude at most $1/3$. Its error is therefore at most $100/3$ scaled units by Section 3.5. The floored radical is $8rSD$ rounded down. For the middle component its multiplier in absolute value is at most $2|x||x+3y|/(96r^3)$ whenever the radical is positive. Then $|y|<r$ by symmetry of the radicand, so this is at most $1/12$ for integer $r\ge1$. For the last component the multiplier is at most $2r^2/(96r^3)$. A zero radical is exact. The final division loses less than one. Hence each local error is below 36. The swapped rotation has absolute row sums at most $25/9$ and costs less than one more for division. Adding the two arcs is thus within the allowance of 500 per component. The absolute coefficients in a record sum to 48, giving 24,000.

In **tensor_deriv** enclose $SCA/r$ and $SCD/r$ by Section 5.39's method. Enclose $x^2$ by the minimum and maximum on the clipped interval. For the middle entry use
$$
 \frac{(r^2-3x^2)(SCA/r)-3r(x+3y)(SCD/r)}{6r^2}.
$$
For the last use $-x(SCD/r)/r$. All products take the appropriate extrema and divisions use floors for lower bounds and floors plus one for upper bounds. When crossing $|x|=r$ include zero as before. The second derivative direction uses the same calculation with **rotated_bounds**.

For components $(a,b,h)$ the eigenvalues are $-a-b$ and
$$
 (a+b\pm\sqrt{(a-b)^2+32h^2})/2.
$$
Argue at each test point with affine functions through the midpoint as in Section 5.39. Include the component allowances at the midpoint and use the same spatial corner for all terms. The negative least eigenvalue is convex as a supremum of linear forms. At a spatial corner use both diagonal endpoints in each coordinate and the larger absolute off-diagonal endpoint to bound that term from above. The square root is rounded up.

For the negative greatest eigenvalue take the negative projection on a **fixed** direction from the computed midpoint $(u,v,w)$. Put $L=\sqrt{(u-v)^2+32w^2}$. Use the last axis if $-3(u+v)>\lfloor L\rfloor$. Otherwise, when $L>0$, a linear lower bound on the greatest eigenvalue is
$$
 \tfrac12\left(a+b+\frac{(u-v)(a-b)+32wh}{L}\right)
$$
by Cauchy–Schwarz. For $L=0$ use $(a+b)/2$. The two diagonal coefficients are nonnegative. Use the lower endpoints for $a,b$ and minimize $wh$ over the two endpoints. Divide a negative numerator by $\lfloor L\rfloor$ and a nonnegative one by $\lfloor L\rfloor+1$ before flooring. If $L>0$ the integer midpoint ensures $\lfloor L\rfloor\ge1$. Negation now bounds the required correction from above. The maximum of the combined convex and affine estimates is bounded by the four corner evaluations. The code rounds each weighted correction upward.

#### Coverage and transfer

The **LATE** tree starts with $[0,333],[0,217],[0,137]$ in thousandths, with the line intervals and two possible orders of Section 5.39. Each final record is the atom list, line prices, slot bounds, **tensors** and **dirs**. Of 310 leaves, 186 use at least one quadratic constraint. Both lists are part of each cache key. The 1,240 calls give 1,004 distinct comparisons and visit 919,319 rectangles counting repetitions. The smallest leaf bound exceeds $.001810116$. This proves (3) at the new threshold.

The optional split instructions work exactly as in Section 5.39, with 850,573 early and 742,615 late decisions. A split still requires both children subject to the usual exclusions. A separate run without instructions, reversing the tie rule and using cuts at roughly 49% or 51% of the longer side, verified the same inequalities over 905,456 late rectangles counting repetitions.

In Section 5.35 set
$$
 \kappa=1.125,\qquad \gamma=.001810/.001559,\qquad g_+=1.160717 .
$$
We have $1<g_+<\gamma$ and $(g_++\kappa)^2\le4\kappa\gamma$. The lifted vertex charges in billionths are at most $8474112,7077731,1676849$ against allowances $9160404,7472961,2410632$, respectively. Also $1.160717(403962)<482126$. The lifted sum before faces exceeds $786749624$ trillionths and the face term is $8152000$ trillionths. With the same integrated error the reciprocal deficit is below $14311.687$. Thus Section 5.8 gives
$$
 \phi_T\le\frac{14311}{14312}
$$
for arbitrary rotations and translations.

### 5.41. Using the same axis for both moments

Use $\varepsilon_+=.001818$ in (3), with $k=1.174$, $d=.359$, $t=.870$ and the vertex conditions of Section 5.39. This means a missing fraction of at least $.001818/.870^3>.002760807$ in the ball of radius $.870$. In the local estimates below the volume unit remains the volume of the **unit** ball.

#### Rank and cap estimates

Use the simultaneous induction of Section 5.40 through $.0018098$, then successively $.001816,.0018178,.0018179,.001818$. As before **plus_sides** uses only the preceding target for the two side contributions. The four rank radii are now
$$
 .125(1.007)=.125875,\qquad .173(1.010)=.17473,\qquad
 .244(1.017)=.248148,\qquad .426.
$$
In the thin cap argument of Section 5.38 put $v=.248148,r=.251,H=.55,u_0=.33765$. The bound $.74$ on the length of the mean direction is unchanged. Here
$$
 u_0^2+2r(.74)u_0+r^2<H^2,\qquad
 18\alpha u_0^3>(1-\alpha)H^3 .
$$
Thus at most 17 original neighbors and at most one additional replacement need be charged. Subtract $18(r-v)^2(2r+v)/4$ in the third rank estimate. With the final side credits the four bounds exceed $.001852231,.001821196,.001819406,.001822837$ respectively.

In Section 4.3 use the nominal unit $z/1000$ of Section 5.40, including the overlap where $z=1.01606$ changes to $1.016$. Divide the **first three** integers in each row of **tests** by ten for its nominal subball radius and two interval ends. Keep the nominal radii of Section 5.40 with the following changes. Use $371.3$ for $[1,2],[2,3]$, $374.2$ for $[8,8.5],[8.5,9]$ and $385.7$ for $[35,45]$. Replace the shared endpoint 244 by 245 between the rows of radii 483 and 490.

The two step bounds through the row ending at 245 are $172,245$, and the later three are $125,172,245$. The enlarged first three rank radii are bounded by $(125,172,245)z/1000$ coordinatewise. The designated last distance reaches at least $.245z>.248148$. These checks justify the rounded ranges in the last-slot rule. As before the code repeats the convex exclusions, checks the exterior probes against $.55$ and charges the spill. The 40 rows require 112 comparisons over 246,799 rectangles. With the final side credits the lower bounds exceed $.001818247$.

Use the Section 5.40 cuts $.089,.137,.217,.333$ in Section 4.5. In particular (A4) still gives more than $.001818617$. In Section 4.6 round up to $.126,.175,.249,.333$ with $.426$ for the fourth in the earlier arrival case. The outer comparison covers 10,536 rectangles and gives at least $.001835805$. Keep the tip, fan, two-ball, untagged volume, scalar sphere and line comparisons. We strengthen the remaining four-neighbor test.

#### Joint angular constraint

Use $M_i,T_i,F_i,f$ of Sections 5.39 and 5.40 on three radii in $(0,.815]$. Take $w=(m,-8,8-m)$ for an integer $1\le m\le7$, $s=\pm1$, and write $\eta=K/16$ for an integer $1\le K\le32$. For a unit vector $v$ let
$$
 B_i(v)=\sum_r w_r\left(s\,v^tT_i(r)v+\eta\,v\cdot M_i(r)\right).
$$
Set $a=1/3+\eta^2/4,\ b=2/3+\eta,\ b_r=\max(s w_r a,-s w_r b)$. On $[-1,1]$ the range of $x^2-1/3+\eta x$ is $[-a,b]$ by completing the square. For $s=-1$ use $x\mapsto-x$ and negate. Thus the negative of the missing patch contribution is at most $b_r f(r)$ at radius $r$.

The full sphere has both moments zero. The centered owner cancels since its angular patch is constant and $\sum_r w_r=0$. Use one common axis $v$ maximizing $B_j$ for a distinguished neighbor $j$. Each other neighbor contributes at least its own minimum. Since $\sum_r b_r=8(a+b)$, substitution of $f(r)=1-\alpha-\sum_i F_i(r)$ gives
$$
 \max B_j+\sum_{i\ne j}\min B_i+\sum_{r,i}b_r F_i(r)
 \le 8(a+b)(1-\alpha). \tag{J3}
$$
The extrema exist by compactness. Only after this step may we evaluate each neighbor in its own frame. Reversing the sign of the linear term leaves both extrema unchanged by $v\mapsto-v$. The linear and quadratic terms within a neighbor still use the same axis at all three radii.

A **pairs** record consists of the three radius indices followed by $m,j,P,s,K$ in the conventions of Section 5.40. Multiply (J3) by $P/[8W(a+b)]$. Put $A_0=3072a=1024+3K^2$ and $B_0=3072b=2048+192K$. At each radius charge the atom list
$$
 \left\lceil\frac{P\max(s w_r A_0,-s w_r B_0)}{8(A_0+B_0)}\right\rceil
$$
in units of $1/W$. Each excess from rounding is available as an ordinary sphere inequality. The sum of all charges, including those for (M3) and (Q3), is checked against the available price before any remainder is used.

#### Enclosing the joint extrema

Write the quadratic matrix with diagonal $x,y,z=-x-y$, planar off-diagonal $\sqrt8 h$, and no other mixed entries. Write the linear coefficients as $(p,\sqrt8 q,0)$. For $t\ge z$ let
$$
 A=t-x,\qquad B=t-y,\qquad D=AB-8h^2.
$$
When $A>0,D>0$ the planar part of $tI-T$ is positive definite. Subtract the polynomial from $t$ times the squared norm of the argument. Completing the square in the first two coordinates and dropping the nonnegative third term shows that on the unit sphere the polynomial is at most
$$
 U(t)=t+\frac{Bp^2+16hpq+8Aq^2}{4D}.
$$
Put $v=Bp+8hq,\ w=Aq+hp,\ d=2D,\ R=d^2-v^2-8w^2$ in this paragraph. For $R\ge0$, evaluation at $(v,\sqrt8 w,\sqrt R)/d$ gives a lower bound for the maximum. Its difference from $U(t)$ is $(t-z)R/d^2$. The integer bisection in **witness** only supplies parameters. The code checks the signs and $R\ge0$ directly.

In **mix_corners** the polynomial has scale $48(2\pi S)$. Its $x,y,h$ are $48s$ times the $w_r$-weighted sums of the Section 5.40 entries. Write $l,h_0$ for the $w_r$-weighted sums of the two Section 5.39 coefficients of $-2\pi S M$. Then $p=K(3l-h_0)$ and $q=K h_0$ by the formula for $n_2$ and $48\eta=3K$. This uses the allowed linear sign reversal. The midpoint errors are $48\cdot16\cdot500=384000$ per tensor entry and $16\cdot100=1600$ per first moment coefficient. Use the partial derivative intervals of Sections 5.39 and 5.40 with these same signed linear combinations.

* For the distinguished maximum use the fixed direction obtained at the computed midpoint. At each spatial corner bound the value from below by minimizing each linear term on its interval. In the order $x,y,h,l,h_0$ the coefficients, with denominator $d^2$, are
$$
 v^2-R,\quad 8w^2-R,\quad 16vw,\quad 3Kvd,\quad K(8w-v)d .
$$
Negate this lower bound.
* For every other neighbor bound the negative minimum from above. Negate the quadratic matrix, retaining the linear sign as permitted above. Raise the three diagonal entries independently to their respective upper endpoints since their coefficients are squares. The maximum is a supremum of affine functions of the three remaining parameters (off-diagonal coefficient and two first moment coefficients). By convexity it suffices to take the largest bound over the eight corners of their box. Use $U(t)$ there with $t$ at least the raised third entry and with $A>0,D>0$ checked at both off-diagonal endpoints. The extra allowance in the choice of $t$ avoids small denominators and needs no optimality property.

At any test point use affine functions through the midpoint with admissible slopes as in Section 5.39. The fixed-direction estimate after negation is affine and each negative minimum is convex in those functions. Thus it suffices to add the bounds at **common** spatial corners before taking the worst corner. Multiply each scaled correction by $8P/[W(A_0+B_0)]$ and round up, since $3072/(48\cdot8)=8$ and the slot calculation uses units of $2\pi S$.

#### Coverage and transfer

Keep the two orders and the initial box of Section 5.40. In each order split the fourth entry interval $[166,249]$ at 220 when the third and second intervals are $[0,108]$ and $[0,137]$ and the line interval is $[0,540]$, in thousandths. The **LATE** records now contain atoms, line prices, slot bounds, **tensors**, **dirs** and **pairs**. The three lists of angular tests enter the comparison key. Among 312 leaves, 110 use (M3), 179 use (Q3) and 32 use (J3), with overlap. The 1,248 slot calls give 1,012 distinct comparisons with 905,649 rectangles counting repetitions. The minimum leaf estimate exceeds $.001818035$. Together with the other cases this proves (3) at the proposed threshold.

The optional subdivision instructions of Section 5.39 use 850,573 early and 716,269 late decisions. Both children remain required subject to the usual exclusions. A separate traversal without the instructions, changing the tie rule and using cuts near 49% or 51% on the longer side, verified the same 312 leaves over 892,624 late rectangles counting repetitions.

In Section 5.35 set
$$
 \kappa=1.125,\qquad \gamma=.001818/.001559,\qquad g_+=1.165762 .
$$
Then $1<g_+<\gamma$ and $(g_++\kappa)^2\le4\kappa\gamma$. The lifted vertex charges in billionths are at most $8510944,7108494,1684137$ against $9160404,7472961,2410632$, respectively. Also $1.165762(403962)<482126$. The lifted sum before faces exceeds $790169193$ trillionths and faces contribute $8152000$ trillionths. With the same integrated error the reciprocal deficit is below $14250.388$. Section 5.8 therefore gives
$$
 \phi_T\le\frac{14250}{14251}
$$
for arbitrary rotations and translations.

### 5.42. Angular patches on two spheres

Take $\varepsilon_+=.00182295$ in (3), keeping $k=1.174$, $d=.359$, $t=.870$ and the vertex conditions of Section 5.39. Thus the missing fraction in the ball of radius $.870$ is at least $.00182295/.870^3>.002768324$. Until the final transfer the local volume unit is still the volume of the **unit** ball.

#### Rank and cap comparisons

Use Section 5.41's simultaneous induction through $.001818$, then $.001822$, $.0018229$ and $.00182295$. The side credits at every step use only the preceding target. Retain the four rank radii except for the third, now $.244(1.018)=.248392$. They are
$$
 .125875,\qquad .17473,\qquad .248392,\qquad .426.
$$
Use Section 5.38's thin cap argument at ranks two **and** three, with $(v,r)=(.17473,.175)$ and $(.248392,.251)$ respectively. In both cases use $H=.55$, $u_0=.33765$, the mean direction bound $.74$ and the inequalities in Section 5.41. The larger value of $r$ is the harder one for the fit inequality. Thus at most 17 original neighbors enter, plus at most one after the replacement. In rank $i$ there are at most $i-1$ neighbors inside distance $v$. Keep those pieces with the owner for the bound $\delta_i r^3$ and subtract at most $18(r-v)^2(2r+v)/4$ for later arrivals. With both side credits the four rank estimates exceed, respectively,
$$
 .001852915092,\quad .001828849139,\quad .001824271238,\quad .001822960056 .
$$

Keep Section 5.41's 40 nominal intervals and subball radii, including the change of scale at 10. The rounded steps $125,172,245$ still cover the first three rank bounds since $.245(1.016)=.24892>.248392$. Use the prices and slot bounds in **tests**. In particular the rows starting at 0, 1 and 2 use a new exterior sphere at relative radius $1.3125$ on the last-slot interval from 329 to 411 in thousandths. All external radii, spill costs, inner comparisons and step ranges are checked again. The 112 comparisons visit 257,697 rectangles. The outer estimate of Section 4.6 still uses $.126,.175,.249,.333$ and $.426$ for an earlier fifth arrival. Its 10,536 rectangles give at least $.001835805$.

#### Four entry distances

For Section 4.5 use $.090,.137,.217,.333$. In the first three tests use the variant of (B) in Section 5.38 with the old steps $.098,.150,.227$ and the new first cut. The estimates exceed $.001877614288,.001880916938,.001828427174$.

For the fourth entry put $D=.023$, $s=.333$, $q=s/(1-2D)=37/106$ and $H=2q=37/53<.702$. The possible further arrival at or beyond $.702$ stays outside this smaller ball. In (A4) use two balls with parameter $q$ in place of $t_0$. With $c$ the nonnegative axial component of the unit normal, their radii are
$$
 r_1=q(1+2c)/(1+c),\qquad r_2=r_1(1-c)/(1+c).
$$
We have $r_1+r_2\le2q$ and $r_1^3+r_2^3\ge2q^3$ by (A4). Let $e=q-s$. For $c\le1/2$ both radii are at least $q/3>e/2$. The exact cap allowance $e^2(3r_i-e)/4$ on each ball saves $e^3/2$ in total over the quadratic cost. For $c\ge1/2$ use only the first ball. Its radius is at least $4q/3$ and
$$
 D((4q/3)^3-2q^3)>e^3/2.
$$
The quadratic cost $3He^2/4$ covers the first cap. Thus even in the degenerate case $r_2=0$, the same lower estimate works. In both ranges it is
$$
 2Dq^3-\tfrac32 q e^2+e^3/2>.001823426854 .
$$
Keep the tip and fan tests, line constraints and volume estimates of Section 5.41. The first entry range in the four-neighbor test now extends to $.090$ in both orders.

#### Comparing two disjoint collections of patches

Use the notation $E_i(r),F_i,M_i,T_i$ of Sections 5.39 and 5.40. Choose $0<a<b\le.815$ and $r\in\{a,b\}$. Fix a neighbor $h$. Collection $A$ gives neighbor $h$ the union of its patches on the two spheres and each other neighbor the intersection of its own two patches. Collection $B$ gives every neighbor its patch on sphere $r$. Each collection has disjoint patches up to null boundaries. Indeed a direction in an intersection belongs to that neighbor on both spheres and cannot belong to the union of a different neighbor. The owner's patch is constant. This is the two-sphere construction of Section 3.3.

Write $F_L=\sum_i F_i(L)$ and $f_L=1-\alpha-F_L$ for $L=A,B$, summing only over neighbors. For each neighbor put
$$
 Z_i=M_i(A)-M_i(B),\qquad Y_i=T_i(A)-T_i(B).
$$
For any distinguished index $j$, which need not equal $h$, define
$$
 V_j=\|Z_j\|-\sum_{i\ne j}\|Z_i\|,\qquad
 Q_j(s)=\lambda_{\max}(sY_j)+\sum_{i\ne j}\lambda_{\min}(sY_i).
$$
Then
$$
 \begin{aligned}
 F_A &\le 1-\alpha,\\
 F_A+F_B+V_j &\le 2(1-\alpha),\\
 F_A+2F_B+3Q_j(1)&\le3(1-\alpha),\\
 2F_A+F_B+3Q_j(-1)&\le3(1-\alpha).
 \end{aligned} \tag{U2}
$$
Indeed $\sum_i Z_i$ is the missing moment in $B$ minus that in $A$, in the physical frame. The triangle inequality gives $V_j\le f_A+f_B$. For $Y_i$ the same subtraction holds. Projecting onto a greatest eigenvector of $Y_j$ gives $Q_j(1)\le(f_A+2f_B)/3$ because the integrand of the missing projection is in $[-1/3,2/3]$. Exchange the collections to obtain the last line. The resulting norms and eigenvalues are invariant under rotation of each neighbor in its own coordinates.

#### How a record is charged

The **masks** records are $(a,b,r,h,j,k,p)$ with the radii in ten-thousandths, neighbor indices from zero and $p>0$. Use the four lines of (U2) in order for $k=-1,0,1,2$. Multiply that line by $p/W$. Write $l,n$ for the coefficients of $F_A$ and $1-\alpha$ respectively. Thus $(l,n)$ is one of $(1,1),(1,2),(1,3),(2,3)$. Initially charge $np$ to the atom at $r$. The code requires this in addition to **all** previous sphere charges. The left side still needs the area correction $lp(F_A-F_B)$ in atom units and the corresponding angular term.

For the slot $i$ let $\sigma=1,\ u=a+b-r$ if $i=h$, and $\sigma=-1,\ u=r$ otherwise. Put $I=E_i(a)\cap E_i(b)$. For any one of the three additive integrals $J=F,M,T$ the slot difference is
$$
 J_i(A)-J_i(B)=\sigma\left(J_i(u)-J(I)\right).
$$
Indeed in the union case the common patch is counted twice in the sum of the two sphere integrals, and in the other case $A$ is the intersection. Thus add $\sigma lp$ at $u$ and use $-\sigma lp$ on the intersection. All ordinary prices remain nonnegative. The negative intersection prices use the swapped derivative endpoints from Section 3.3. The scalar midpoint allowance uses absolute prices, including the intersections.

For the vector line the sign $\sigma$ disappears in every norm. For the tensor lines use the sign $\sigma(3-2k)$ and the factor 3 on the difference. Internal first and second moment records with third radius zero identify this two-term operation. They are created only after the price check. The same fixed direction for the distinguished slot, upper bounds on negative minima, and common spatial corners as in Sections 5.39 and 5.40 apply. The previous midpoint allowances of $1600$ and $24000$ suffice since only two moment evaluations enter, with absolute coefficient sums 2 and 6 respectively.

#### Derivatives for the intersection

In **cross_data** use integer radius indices $a,b$ and the threshold coordinates $x\le0,y$ on the $C$ grid. Evaluate the ordinary moment formulas at
$$
 X=bx,\qquad Y=\min(ay,by),\qquad R=ab(C/10000).
$$
Both normalized thresholds are the smaller of their two values. For example $X/R=x/(aC/10000)$ because $x\le0$. Common rescaling of these arguments does not change an angular integral. The angle, radical and division error estimates of Sections 5.39 and 5.40 use $R\ge1$ and apply to these integer arguments as well.

The transformed rectangle uses the images of both endpoints of each coordinate, since both changes are increasing. For the $x$ derivative multiply the interval from the ordinary formula by $b$. For $y<0$ multiply by $b$, and for $y>0$ by $a$. In a rectangle crossing zero use the hull over both factors, testing both products at each derivative endpoint. The same rule with nonnegative partials is used for area. On either side the usual strip argument applies. The functions agree at zero, so splitting any segment there and taking a length-weighted average of the two slopes gives a slope in this same hull. In a degenerate $y$ interval the displacement is zero. For the second partial use the exchanged frame as before, including **rotated_bounds** for the tensor. These ranges are subtracted with signs before the common corner evaluation.

#### Coverage and transfer

Use the same tree partitions as Section 5.41 with the new first entry bound. The seventh leaf field is **masks**, included in the cache key. Of 312 leaves, 110 use (M3), 168 use (Q3), 41 use (J3) and 35 use (U2), with overlap. All 76 new records use directional information. There are 11 vector records and 46 and 19 records for the two tensor signs. The 1,248 calls yield 1,014 distinct comparisons. The code visits 929,107 rectangles with repetitions and the minimum leaf estimate exceeds $.001823010$. Together with the earlier cases this proves (3) at the new threshold.

The optional subdivision data use 850,573 early and 736,000 late decisions. They request a full comparison or both children, with the same geometric exclusions as before. A separate run with no such instructions, changing the tie rule and using cuts near 49% or 51% on the longer side, verified the same late comparisons over 917,379 rectangles including repetitions.

In Section 5.35 use
$$
 \kappa=1.125,\qquad \gamma=.00182295/.001559,\qquad g_+=1.168879 .
$$
Then $1<g_+<\gamma$ and $(g_++\kappa)^2\le4\kappa\gamma$. Lifted vertex charges in billionths are at most $8533701,7127500,1688640$ against $9160404,7472961,2410632$, and $1.168879(403962)<482126$. The lifted sum before faces exceeds $792281938$ trillionths and faces contribute $8152000$ trillionths. The same integrated error gives a reciprocal deficit below $14212.777$. By Section 5.8,
$$
 \phi_T\le\frac{14212}{14213}
$$
for arbitrary rotations and translations.

### 5.43. Comparing four radii on one axis

Take $\varepsilon_+=.001835$ in (3). Keep $k=1.174$, $d=.359$, $t=.870$ and the vertex conditions of Section 5.39. The corresponding void fraction in the ball of radius $.870$ is at least $.001835/.870^3>.002786623$. Until the transfer we measure volumes in units of the volume of the **unit** ball.

#### Rank estimates and ordered caps

Continue the simultaneous induction in Section 5.42 through $.00182295$, then use $.001834$, $.00183499$ and $.001835$. In **plus_sides** the two side balls add $2\varepsilon_{\rm old}a^3$ to the central estimate for radius $r$, where $a=(.815-r)/1.685$ and $\varepsilon_{\rm old}$ is the preceding target. The new four rank radii are
$$
 .125875,\qquad .1717,\qquad .2489,\qquad .428.
$$
At ranks one and four take $r$ equal to the listed radius and use $\delta_i r^3$ in the center. At ranks two and three apply the thin cap count of Section 5.38 with $(v,r,u_0,n_0)$ respectively equal to
$$
 (.1717,.181,.402,11),\qquad (.2489,.2518,.3369,18).
$$
Indeed $H=.55$ and the mean direction estimate $.74$ of Section 5.41 give
$$
 u_0^2+2r(.74)u_0+r^2<H^2,\qquad n_0\alpha u_0^3>(1-\alpha)H^3 .
$$
Thus at most $n_0-1$ original neighbors enter the radius $r$, and at most one more can enter after replacement. If rank $i$ is at least $v$, at most $i-1$ neighbors are closer than $v$. Keep them with the owner and subtract the maximum cap cost of the remaining arrivals. The central estimate is at least
$$
 \delta_i r^3-n_0(r-v)^2(2r+v)/4 .
$$
With the last side credits the four estimates exceed, respectively,
$$
 .001854569149,\quad .001871195298,\quad .001835490188,\quad .001847726103 .
$$

Keep the 40 nominal intervals and subball radii of Section 5.42, with multiplier $1.01606$ through the interval ending at 10 and $1.016$ thereafter. Use nominal steps $169,245$ through the row ending at 245, and $125,169,245$ thereafter. The smallest multiplier suffices since $.169(1.016)=.171704$ and $.245(1.016)=.24892$. On the last three rows the designated distance is at least $.24892$. For the last slot in **tests**, split the interval $[329,411]$ at 370 in the nominal rows $[0,1],[1,2]$, $[326,489]$ at 407 in the rows $[8,8.5],[8.5,9],[9,10]$, and $[318,636]$ at 477 in the row $[35,45]$. The last-slot coordinates are in thousandths of the subball radius. Recheck all prices, exterior radii, spill costs and inner comparisons. The 118 comparisons use 295,400 rectangles. With the side credits all exceed $.001835180$. The outer estimate in Section 4.6 uses $.126,.175,.249,.334$ with $.428$ replacing $.334$ if $s_5<.702$. Its 10,913 rectangles give at least $.001835805$.

#### Entry distances

In Section 4.5 use $.090,.137,.218,.334$. In the first three tests use the variant of (B) from Section 5.38 with steps $.098,.150,.227$. The estimates exceed $.001877614288,.001880916938,.001852753104$. For the fourth entry put
$$
 D=.023,\qquad s=.334,\qquad q=s/(1-2D)=167/477,\qquad e=q-s .
$$
Here $2q<.702$, so any further arrival at or beyond $.702$ is excluded from the smaller ball. As in Section 5.42, in (A4) keep both cap corrections for axial component $c\le1/2$, since $e<2q/3$. For $c\ge1/2$ the first ball alone suffices since $D((4q/3)^3-2q^3)>e^3/2$. This gives
$$
 2Dq^3-\tfrac32 q e^2+e^3/2>.001839903503 .
$$
Keep the tip, line and fan tests and volume estimates of Section 5.42. The $.217$ in **two_counts** bounds the cap height divided by the ball radius, since $2(.108170)<.217$. It is independent of the new third entry limit.

#### Four signed second moments

A neighbor may be rotated arbitrarily, but its orientation is fixed as the radius changes. We can use this fact at four distances while keeping the error budget of Section 5.40.

Use $E_i(r),F_i(r),T_i(r)$ as in Sections 5.39 and 5.40. Thus $F_i$ is the fraction of the sphere in the patch and $T_i$ is the integral of $uu^t-I/3$ on that patch with measure $d\Omega/(4\pi)$. Let $f(r)=1-\alpha-\sum_i F_i(r)$ denote the fraction missing and $T_*(r)$ its tensor. Choose four distinct increasing radii in $(0,.815]$. At those radii take nonzero signed integers $d_r$ with $\sum_r d_r=0$ and $\sum_r|d_r|\le16$. Define
$$
 Z_i=3\sum_r d_r T_i(r),\qquad b_r=\max(d_r,-2d_r),\qquad
 B_*=\sum_r b_r=\tfrac32\sum_r|d_r|\le24 .
$$
The equality follows from $2b_r=3|d_r|-d_r$. Fix one neighbor $j$. In the physical frame the owner's constant patch cancels, so $\sum_i Z_i=-3\sum_r d_r T_*(r)$. Project onto a unit eigenvector of $Z_j$ with greatest eigenvalue. The other projected quadratic forms are at least their respective least eigenvalues. Since $-1/3\le (u\cdot v)^2-1/3\le2/3$ for unit vectors $u,v$, the projected right side is at most $\sum_r b_r f(r)$. Consequently
$$
 \lambda_{\max}(Z_j)+\sum_{i\ne j}\lambda_{\min}(Z_i)
 +\sum_{r,i} b_r F_i(r)\le B_*(1-\alpha). \tag{Q4}
$$
Each neighbor's eigenvalues can be computed in its own frame. The axis used in the projection argument is common to all four radii and all neighbors for this record. Different records can use different axes.

A three-field **tensors** record contains $j,p$ and the four pairs of radius index and coefficient. Indices are in ten-thousandths and $p>0$. Multiply (Q4) by $p/W$. Charge $p b_r$ at each radius, adding all charges from all records before checking the atom prices. With these prices the area term and the constant on the right are already accounted for as in (Q3). Subtract the eigenvalue term times $p/W$ in each slot. In **tensor_corners** the sum of absolute coefficients, including the factor 3, is at most 48. Thus the Section 5.40 component error of 500 gives at most 24,000 scaled units at the center. Taking the lower and upper derivative bounds in sign order for each term gives the same affine bounds. The supporting functional for the distinguished slot and convex corner majorants for the other slots in Section 5.40 now apply unchanged.

Use both orders of Section 5.42 and the initial intervals $[0,334],[0,218],[0,137]$ in thousandths for the fourth, third and second entries, respectively. The 312 leaves use 403 records of type (Q4) across 249 leaves. In all, 250 leaves use second moments and 12 use first moments. No mixed or union records are required. Of the 1,248 slot calls, 1,011 are distinct and 237 reuse identical comparisons. The run visits 929,937 rectangles with repetitions and all leaf bounds exceed $.001835138$. Together with the preceding cases this proves (3) at the new target.

#### Transfer

In Sections 5.35 and 5.28 take
$$
 \kappa=1.125,\qquad \gamma=.001835/.001559,\qquad g_+=1.176448 .
$$
Then $1<g_+<\gamma$ and $(g_++\kappa)^2\le4\kappa\gamma$. The lifted vertex charges in billionths are at most $8588960,7173654,1699575$ against $9160404,7472961,2410632$, and $1.176448(403962)<482126$. The lifted sum before faces exceeds $797412308$ trillionths and faces contribute $8152000$ trillionths. With the unchanged integrated error the reciprocal deficit is below $14122.267$. Thus by Section 5.8,
$$
 \phi_T\le\frac{14122}{14123}
$$
for arbitrary rotations and translations.

### 5.44. Charging inner volume to outer area

Set $\varepsilon_+=.001852$ in (3). Keep $k=1.174$, $d=.359$, $t=.870$ and the vertex conditions of Section 5.39. Thus the guaranteed empty fraction in the ball of radius $.870$ is at least $.001852/.870^3>.002812439$. Up to the transfer all volumes are still in units of the volume of the **unit** ball unless specified otherwise.

#### An area estimate for late arrivals

We use the rank argument in Sections 4.2 and 5.43. The thresholds for ranks one through four are now
$$
 .125875,\quad .1672,\quad .2475,\quad .429.
$$
For the middle ranks the cost of treating every late neighbor as a full cap can be large. Instead bound the actual volume of each late wedge in a smaller ball by the area it must occupy on a larger sphere, then sum the areas using disjointness.

Use $H=.55$. In the configuration after the unit-ball reduction in Section 4.1 and before any subball change in Section 4.3, all pieces in this ball are caps or wedges, by Section 4.1. The owner has a constant fraction $\alpha$. Fix rank $i=2$ or $3$ and suppose that fewer than $i$ neighbors enter before $v$. Take the following parameters, with $p$ in actual units.

| $i$ | $v$ | $r$ | $v/H$ | $r/H$ | $p$ |
|---:|---:|---:|---:|---:|---:|
| 2 | .1672 | .1881 | .304 | .342 | .0021500 |
| 3 | .2475 | .2552 | .450 | .464 | .0005180 |

For each unchanged neighbor with entry distance in $[v,r]$, measure its volume $V$ in the ball of radius $r$ in units of the volume of the ball of radius $H$. Write $F$ for its fraction of the sphere at $H$. We verify
$$
 V\le p F . \tag{S}
$$
Indeed normalize to $H=1$ for this test only. In the notation of Section 3.1 the expression is $V_{r/H}-pF_1$. Use **region** with line restriction disabled, the indicated range of nearest distances, a single surface term at one, zero core credit and zero upper bound. After sorting, the first signed threshold is in $[-r/H,0]$. If the second exceeds one we may lower it to one without changing either measurement. The same representation works for an ordinary cap. In particular an edge missing the open unit ball is allowed. The squared nearest distance is $x^2+\max(0,-x-3y)^2/8$ as in Section 3.5. This covers both types of nearest points, and the monotone endpoint tests enclose the whole domain. The comparisons use 512 and 902 rectangles respectively.

If there has been a local change in Section 4.3, apply (S) only to surviving neighbors other than the one changed piece. Their original patches on the sphere of radius $H$ are still mutually disjoint up to null boundaries, and disjoint from the owner there in the same sense. Their measurements and entry distances in the ball of radius $r$ are unchanged since the subball radius exceeds $.35$. Thus the sum of their late volumes in the original unit is at most $H^3p(1-\alpha)$. We need no disjointness assertion at $H$ for the enlarged cap. If that piece is late it has a supporting plane at distance at least $v$, so its extra cost is at most $(r-v)^2(2r+v)/4$. Allow this one cap cost also when there is no such late piece.

Keep the at most $i-1$ early neighbors together with the owner. In the ball of radius $r$ their deficit is at least $\delta_i r^3$ by Section 3. Restoring the late arrivals leaves at least
$$
 B_i=\delta_i r^3-H^3p(1-\alpha)-(r-v)^2(2r+v)/4.
$$
The code uses the lower endpoint $A$ for $\alpha$. The estimate also holds for the original central deficit, since a cap replacement only increases coverage there. This argument uses no count of the late neighbors.

Use $B_i=\delta_i v^3$, $r=v$ at ranks one and four. Apply **plus_sides** as in Section 5.43 through $.001835$, then $.001850$, $.00185199$ and finally $.001852$. At each step only the preceding target is used on the two side balls, always in the original packing. The last estimates, with both sides included, exceed respectively
$$
 .001856894954,\quad .001866987503,\quad .001853120126,\quad .001860460305 .
$$

#### Remaining branches

Keep the 40 nominal rows and the subball radii of Section 5.43. In the units of Section 4.3 use steps $165,244$ through the row ending at 245 and $125,165,244$ thereafter. The smallest multiplier suffices since $.165(1.016)=.16764$ and $.244(1.016)=.247904$. The last three rows still start beyond the third rank threshold. Split the last-slot interval $[329,411]$ at 370 for nominal row $[2,3]$, and $[325,488]$ at 406 for row $[10,11]$, with slot distances in thousandths of the subball radius. Recheck the slot domains, exterior prices, spill bounds and unselected pieces with the new **tests**. The 120 comparisons use 329,802 rectangles and with the side credits exceed $.001852284$.

In Section 4.5 keep the first three entry bounds $.090,.137,.218$ and the estimates of Section 5.43. For the fourth put $s=.335$, $D=.023$, $q=.351$, $e=q-s=.016$. The two balls in (A4) fit within $2q=.702$, so this also works with a fifth ordinary arrival at or beyond $.702$. We still have $e<2q/3$ and $D((4q/3)^3-2q^3)>e^3/2$. Thus the two cases of Section 5.42 give
$$
 2Dq^3-\tfrac32qe^2+e^3/2>.001856467346 .
$$
Use $.126,.168,.248,.335$ for Section 4.6, replacing $.335$ by $.429$ when $s_5<.702$. The weights are unchanged. The new slot bounds in **local_shell** give at least $.001853305$ on 13,714 rectangles.

Use the same tip, fan, line and angular comparisons as in Section 5.43 with the initial entry intervals $[0,335],[0,218],[0,137]$ for the fourth, third and second entries in thousandths. In each order, on the leaf with fourth entry in $[220,249]$, third in $[0,108]$, second in $[0,137]$ and both line intervals $[0,540]$, split the third entry at 74. Retain the checks on the whole closed intervals. Of the resulting 314 leaves, 265 use (Q4), with 432 records. Sixteen use first moments and nine use combined comparisons, with overlap. Of 1,256 slot calls, 1,018 are distinct and 238 reuse identical comparisons. The 1,000,575 rectangles counting repetitions give a minimum leaf estimate above $.001852427$. This completes (3) at the new target.

#### Transfer

Use Sections 5.35 and 5.28 with
$$
 \kappa=1.125,\qquad \gamma=.001852/.001559,\qquad g_+=1.187084.
$$
Then $1<g_+<\gamma$ and $(g_++\kappa)^2\le4\kappa\gamma$. In billionths the lifted vertex charges are at most $8666611,7238509,1714940$ against $9160404,7472961,2410632$ and $1.187084(403962)<482126$. The lifted sum before faces exceeds $804621532$ trillionths and the face term adds $8152000$ trillionths. With the same integrated error the reciprocal deficit is below $13997.012$. Therefore Section 5.8 yields
$$
 \phi_T\le\frac{13997}{13998}
$$
for arbitrary rotations and translations.

### 5.45. Reserving area for early neighbors

Set $\varepsilon_+=.001876$ in (3), with the same $k=1.174$, $d=.359$, $t=.870$ and vertex conditions as in Section 5.44. In the radius $.870$ ball this gives a void fraction of at least $.001876/.870^3>.002848886$. Here the new observation is that early arrivals already use some of the outer sphere that pays for the late arrivals. We also share a vertex allowance between the two families of measurements.

#### The rank comparison

Use the simultaneous induction of Sections 4.2 and 5.44, with the four rank thresholds
$$
 v_1=.127,\qquad v_2=.1672,\qquad v_3=.2486,\qquad v_4=.432.
$$
Apply the rank tests in this order within a pass. Work with the owner and its neighbors as in Section 5.44, either in the unit comparison or after the one possible change of a piece in Section 4.3. In that subball only the first three ranks are used. Its radius exceeds $.35$, so the balls in these first three tests fit. As before, the side comparisons use the original packing.

Put $H=.55$. An unchanged surviving neighbor entering by $v_1$ has fraction at least $A_1=.129$ of the sphere of radius $H$. For $v_2$ we can take $A_2=.108$. To check these bounds, normalize $H$ to one. The corresponding upper limits on entry distance are $.231$ and $.304$, rounded outward. Use **region** on the entire distance interval from zero to the stated limit, with the line restriction disabled. We test
$$
 V_{.001}-F_1\le -A_j .
$$
The tiny inner volume is nonnegative, so the test implies the required lower area. As in Section 5.44, an ordinary cap may have its redundant threshold at one. Unchanged neighbors are measured in the configuration before the local replacement. Both the cutoff and entry condition are determined inside the subball even if the outer sphere is larger. A separate monotonicity check using the same point evaluator and an unsorted square took 95 and 59 boxes.

Suppose the rank $i$ threshold fails, with $i=2$ or $3$. Exactly $i-1$ neighbors enter strictly before $v_i$, because all preceding thresholds hold. Put $B=0$ for $i=2$ and $B=A_2$ for $i=3$ in this paragraph only. Take
$$
 (v_i/H,r/H,p)=(.304,.342,.0021500),\quad (.452,.475,.0013650)
$$
respectively. Check (S) for the unchanged neighbors with entries between $v_i$ and $r$ as in Section 5.44. The respective volume radii in the original units are $.1881$ and $.26125$. These are smaller than any subball in Section 4.3. The two possible costs, in units of the unit ball, give the upper bound
$$
 M_i=\max\left\{
   H^3 p(1-\alpha-A_1-B)+\frac{(r-v_i)^2(2r+v_i)}4,\quad
   H^3 p(1-\alpha-B)
 \right\}.
$$

* If every early neighbor is unchanged, the original disjoint patches of the early neighbors take at least $A_1+B$, in addition to the owner's $\alpha$. Sum (S) over the remaining unchanged late neighbors. Pay the cap cost separately for at most one late change.
* If an early neighbor changed, every late neighbor is unchanged. At most the larger early credit can be lost, so at least $B$ remains reserved. There is no late cap cost in this case.

Only surviving original patches enter the disjointness argument at $H$. Swallowed pieces can be ignored and no assumption is made on a changed cap at $H$. The owner and the early pieces alone leave at least $\delta_i r^3$ empty. Restoring the late pieces leaves at least $\delta_i r^3-M_i$. Returning to the original central configuration preserves the lower bound since the local replacement could only increase coverage.

At ranks one and four use $\delta_i v_i^3$ in the center with $r=v_i$. Use the same list of successive target values in **plus_sides** through $.001852$, then append $.001876$. All central inequalities are checked with this same new set of parameters at every pass. The first pass uses no side credit. Each subsequent pass uses only the preceding value at both sides, with radius $(.815-r)/1.685$. The final four lower bounds exceed $.001899036929$, $.001913132639$, $.001900579952$ and $.001897793893$ respectively.

#### Cap and outer comparisons

In the 40 nominal rows of Section 5.44 use steps $165,245$ through the row ending at 245, and $125,165,245$ thereafter. The smallest unit $.001016$ times those three steps gives $.127,.16764,.24892$, covering the first three thresholds. The last rows start at or beyond $.24892$, so the cap cannot preempt the third slot there. The final cuts satisfy the updated coverage requirement with 245. The array **tests** includes the refitted prices and cuts, using Section 5.33 for spill. The 131 comparisons use 364,967 rectangles.

For Section 4.5 take the first three entry bounds $.091,.138,.220$, using steps $.101,.151,.230$ in (B). The resulting lower estimates exceed $.001939455218,.001921930812,.001902807031$ respectively. For the fourth use $s=.338$, $q=.351$ and $e=q-s=.013$. As in Section 5.44, $D=.023$, $2q=.702$, $0<e<2q/3$ and $D((4q/3)^3-2q^3)>e^3/2$. The two-ball estimate $2Dq^3-3qe^2/2+e^3/2$ exceeds $.001901323346$, also when a fifth ordinary entry is at or beyond $.702$.

For Section 4.6 the open ball up to the smaller of the fifth entry distance and either volume radius contains the owner and at most four other pieces. Those four are ordinary wedges in the unit comparison. Tips cannot enter below $.815$ and the larger volume radius is $.785$. Thus $\delta_5=.002600$ applies throughout both core credits. Remove the extra credit formerly added for a distant fifth entry. With unchanged weights use these ranges and upper bounds in units of $10^{-7}$.

| Fifth entry | Upper limits on the first four | Five slot bounds |
|---|---|---|
| Below $.702$ | $.127,.168,.249,.432$ | $-104590,-104590,-103140,-98700,-41470$ |
| At least $.702$ | $.127,.168,.249,.338$ | $-104590,-104590,-103140,-100990,-39850$ |

Keep the three-plane corrections of Section 4.6. Every extra ordinary neighbor is tested in the interval containing its own entry distance. Even adding back the whole core credit, less than 8655 units, leaves each fifth bound negative. Only the actual fifth piece is credited. The two outer estimates exceed $.001902162416$ and $.001969162416$.

#### Four neighbors

Retain the two orders and the tip, line and angular estimates of Section 5.44. Start with the intervals $[0,338],[0,220],[0,138]$ for the fourth, third and second entries in thousandths. The first entry is bounded by 91. Indices 4 and 5 of the tree split the third and second line distances as before. The verifier visits both children at every split and checks all slot domains. For example, in the box with fourth entry in $[279,290]$, third in $[121,135]$, second in $[34,68]$, third line in $[190,540]$, second line in $[0,540]$ and second slot first in entry order, split the second entry at 42. Below 42 cut the second line at 170, and above 42 cut the third line at 211. Both sides include their common boundary.

The 337 leaves give 1,348 slot calls, 1,095 distinct. Of the leaves, 306 use (Q4), with 491 records. We allow wider bounds on individual slots where the combined estimate has enough slack. The verifier checks every weighted sum and leaf inequality again. The comparison uses 953,127 rectangles counting repetitions. A replay using different split points used 942,891 rectangles. The minimum leaf estimate exceeds $.001876061098$. This completes the local comparison.

#### Sharing the vertex allowance

We use the notation of Sections 5.26, 5.28 and 5.34. Let $i_2$ be the indicator for a vertex counted by the second family and $i_c$ the indicator for an active close vertex of the first family, including the very close range. Then $i_2\le i_c$. Indeed the second family uses the same shifted vertex and the same two measuring balls at each of the first $n/4$ levels. The smaller ball lies inside the larger one, so either contribution makes this vertex active for the first family. Moreover
$$
 |y-v|/r_*\le (D+.75)/4<D+.25.
$$
A body cannot have two active vertices since $2(D+.75)r_*<1$.

Transfer $\eta=.00001$ of the close allowance to the second family. In the ranges through $.162$, through $D+.25$ and beyond, the revised first allowances are $.01899,.01549,.005$. The second allowance becomes $.00101$. Their total at any point changes by $\eta(i_2-i_c)\le0$, so all original joint inequalities still suffice. No new length estimate or remainder is used.

Keep $\kappa=1.125$ and use $\gamma=.001876/.001559$, $g_+=1.202017$. We have $1<g_+<\gamma$ and $(g_++\kappa)^2\le4\kappa\gamma$. In billionths the first charges are at most $8775633,7329567,1736514$, against at least $9155582,7468139,2410632$. The second satisfies $1.202017(403962)<1.01(482126)$. These conservative numbers also follow by scaling the outward roundings in Section 5.44. Thus the payments are covered after the change. The integrated error is unchanged, and the face contribution remains 8,152,000 trillionths. With the new multiplier the reciprocal deficit is less than $13824.859$. Section 5.8 gives
$$
 \phi_T\le\frac{13824}{13825}
$$
for arbitrary rotations and translations.

### 5.46. Independent angular weights

Take $\varepsilon_+=.001890$ in (3), with the same $k=1.174$, $d=.359$, $t=.870$ and vertex conditions as in Section 5.45. In the radius $.870$ ball the minimum empty fraction is at least $.001890/.870^3>.00287014$. We look at the same patch at different radii. Its mean direction and its spread along that direction can have quite different dependence on the radius. We give the two measurements separate weights, while requiring one axis for all the measurements.

#### Four ordinary neighbors

Use the same normalized area $F_i(r)$, first moment $M_i(r)$ and traceless second moment $T_i(r)$ of the patch of neighbor $i$ at radius $r$. Use up to fifteen distinct radii in $(0,.815]$. No tip enters at these radii. The owner covers a fixed patch of fraction $\alpha$. For each radius choose integers $p_r,q_r$ with $\sum p_r=\sum q_r=0$. For a unit vector $v$ put
$$
 B_i(v)=\sum_r (p_r\,v\cdot M_i(r)+q_r\, v^\top T_i(r)v).
$$

Choose the integer $c_r$ by rounding the following quantity upward, using $p=p_r,q=q_r$.
$$
 \begin{cases}
 (4q^2+3p^2)/(12q),&q>0,\quad |p|<2q,\\
 |p|-2q/3,&\text{otherwise}.
 \end{cases}
$$
Indeed the minimum of $px+q(x^2-1/3)$ on $[-1,1]$ occurs at the stationary point in the first case. In the other cases one of the endpoints minimizes it. Thus the integrand is at least $-c_r$.

Both moments vanish on the whole sphere. The owner's contribution cancels in the sum over radii. Bound the negative of the missing-patch contribution by $c_r(1-\alpha-\sum_i F_i(r))$ at each radius. Use a unit vector maximizing $B_j$ for a distinguished neighbor $j$. Each other term is at least its own minimum. As a result,
$$
 \max B_j+\sum_{i\ne j}\min B_i+\sum_{r,i}c_r F_i(r)\le (1-\alpha)\sum_r c_r.
$$
Each extremum may now be evaluated in the intrinsic frame of its particle. This step only changes coordinates after using the common physical direction. No independence of the particle orientations at different radii is assumed.

#### Numerical checks

The new two-field records of **pairs** store the distinguished neighbor and the triples $(r,p_r,q_r)$, with radii in ten-thousandths. As elsewhere divide the inequality by $W=10^7$. Each scalar price in **atoms** must cover all the integer charges on that sphere, including charges from preexisting records. The verifier checks both cancellations, the coefficient data, and the combined prices.

Use the same supporting directions and positive definite matrix bound as in Section 5.41. In **mix_corners** the new records use $K=1$ and a scale of $3(2\pi S)$. Sum the intrinsic plane coefficients for the first moment with weights $p_r$. The linear vector then has components $(3l-h_0,\sqrt{8}h_0,0)$ after the permitted reversal of the whole linear term. Multiply the tensor entries by $3q_r$. The midpoint errors per first moment coefficient and per tensor entry are bounded by $100\sum_r|p_r|$ and $1500\sum_r|q_r|$, respectively. Sum the derivative intervals with the same signed multipliers. The corner adjustment uses $8/(24W)=1/(3W)$. The algorithm uses only integer arithmetic for these enclosures.

The coefficient checks use rational witnesses. For a row with two fields in **pairs**, the loop checks that the radii strictly increase, that there are at least two and at most fifteen, and that both integer sums vanish. As in Section 5.41 each of the two first moment coefficients and three independent tensor entries is enclosed using a midpoint and signed derivative bounds. One must sum the terms **before** applying a direction bound. The two independent cancellations permit either sign of either coefficient at a given radius. Extremizing the sum is valid in the particle frame since every radius uses the same particle orientation.

Use the Section 5.45 starting intervals and the same two orders. There are 328 leaves, 1,312 slot calls and 1,055 distinct calls. The 452 four-radius tensor records occur on 283 leaves. There are 50 records with the new independent weights. The late comparisons check 840,474 rectangles, or 1,113,897 with repetitions, with minimum leaf value greater than $.001890004535$. Repeating the calculation with different split locations required 832,112 distinct rectangles.

Retain the rank comparisons of Section 5.45 with one more pass. In **plus_sides** the prior target $.001876$ pays for the two side balls in the pass to $.001890$. All preceding passes use these same rank and cap tests. The 40 ordered cap rows with 131 pieces give lower bounds greater than $.001891092330$ in the final pass. The other bounds for four and five entries from Section 5.45 already exceed $.001890$. These estimates and the new four-neighbor calculation give the claimed local result.

#### Combining sphere area with the unused part of test II

In the integrated comparison of Section 5.35 choose $H=1.58$ in units of $r'=1.80\rho$. We have $3Hr'<.816$ and $Hr'=2.844\rho>2.68\rho$. The smaller radius thus still excludes the fourth face and permits clipping the third margin in test II. The new inequality is
$$
 \frac{w'_i}{2}\le\frac{S_i}{.164}+\frac{D_i}{.000754}.
$$
Use the chord bounds of Section 5.7 and the area, two distance checks and full first-family chord payment of Section 5.35. In its integer notation, accept when $2000Cv\ge164Wn$. Otherwise, only where the remainder is permitted, check
$$
 100(164)Ce\ge377W(164n-\lfloor2000Cv/W\rfloor).
$$
Indeed $S_i\ge v/W$, $w'_i\le n/C$ and $D_i\ge e/(10000W)$. Replacing the floor by its argument weakens the last test and gives the stated inequality after division. The verifier uses 205,980 rectangles, including 53,360 using the remainder.

In Sections 5.28 and 5.35 set
$$
 \gamma=.001890/.001559,\qquad\kappa=1.199,\qquad g_+=1.212278,
 \qquad E_*=\kappa K/.164 .
$$
We have $1<g_+<\gamma$, $(g_++\kappa)^2\le4\kappa\gamma$, $(1+\lambda_2)\kappa K/L<.000754$ and $E_*/L<.003524$. This gives $Z_i^*\ge0$ as in Section 5.35. Its chord bound $w'_i/2\le5/2$ still holds since the fourth face is excluded. Thus $\kappa w'_i/2\le2.9975<3$, preserving all face payments.

Use the transfer in Section 5.45 with $\eta=.00002$ in total. The three first allowances become $.01898,.01548,.005$ and the second becomes $.00102$. The change from the unshared total is still $\eta(i_2-i_c)\le0$. In billionths the first charges are at most $8850547,7392135,1751337$ versus at least $9150761,7463318,2410632$. The second charge is at most $489715$ versus at least $491768$. These comparisons also follow by scaling the earlier outward bounds. Use the unchanged face contribution of 8,152,000 trillionths and the new denominator $L+E_*$. The reciprocal deficit is less than $13710.841$. Applying Section 5.8 gives
$$
 \phi_T\le\frac{13710}{13711}
$$
for arbitrary rotations and translations.

### 5.47. A contribution from every face

Use the local theorem, multiplier $g_+=1.212278$ and final transfer of Section 5.46. We now retain part of the deletion estimate on a **successful** face as well. A match in just one direction suffices. This removes the need for a lower bound on the number of failures in the final sum. We keep the earlier walk checks for comparison.

#### Three intervals of levels

Use the actual nested main intervals from Sections 5.29 and 5.30. For a lower bound on surviving length at a fixed level, we may start with a shorter interval and subtract an upper bound on the length deleted from it. Only the actual sets have to be nested in the layer sum. Use $r=j/D_*$, $D_*=50000000$, $\sigma=500/587$. Write $p$ for the test center obtained by shifting a vertex through $Dr$ towards the centroid, $D=359/1174$. The following rows give the levels (left endpoint excluded), the sphere sum, the trim $M$ for the edge test in units of $r$, and the outer volume coefficient. All three inner coefficients equal $.181$.

| Levels | Test | $M$ | $\lambda$ | $q$ | $U$ | $l$ | $h$ | Boxes |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| 2801192 to 3205000 | Section 5.26 | 2 | 2.985 | .225 | 1.411 | .049 | .060 | 32384 |
| 3205000 to 3633000 | Section 5.29 | 1.90 | 2.6671 | .300 | 1.254 | .056 | .067 | 61122 |
| 3633000 to 4050000 | Section 5.30 | 1.85 | 2.9716 | .280 | 1.098 | .064 | .075 | 68978 |

For the lower estimate use trim $\max(2.10\rho, Mr)$ in the first two rows and $\max(2.28\rho, Mr)$ in the last. From 3150001 through 3205000 this uses the earlier interval inside that of Section 5.29. From 3601534 through 3633000 it uses the previous interval inside that of Section 5.30. Elsewhere there is no change. In **longer** remove the gross increase up to 3205000 and start the price difference above that index. In **final_extension** start both changes above 3633000. The same envelope $(2.985,.181)$ on these levels suffices for the pointwise volume comparison of Section 5.26. The changes add over 129924 and 53789 trillionths respectively after the multiplier.

The failed-face payments of **more_faces** on $(.063,.066]$ must therefore work with either of the first two rows. The program rechecks each affected entry on that entire band with **late_face** as well as **late_two**. The other changed levels are beyond $.072$. All failed-face alternatives still give at least $10198280/10^{12}$ each, with the three lower bounds in trillionths 10367039, 15862050 and 10198286.

#### What a match saves

Use the success test of Sections 5.20 and 5.23 with inset $.079$, angle at most $.000020$ and maximum height $.000021$. Choose a witnessing face $G$ for a successful face $F$. For each of the three shifted vertices of $F$ consider just the contribution of the body with face $G$. In units of $r$, let $w$ be its edge length in the unit ball about $p$ after trimming $M$ at both ends. With sphere sum $J$ and occupied volume fractions $V,V_s$ about $p$, put
$$
 R=\max(0,J-\lambda V-.181 V_s-w/2).
$$
This is available in addition to the bound for $w/2$. Indeed the tested inequality for this individual body includes only nonnegative extra allowances on the left. Its full remainder dominates both zero and the expression inside the maximum. Thus we can subtract $2rR$ from the upper bound for deleted length at this vertex. We will show that the three values of $R$ sum to at least the stated $q$.

Use the reflection $B$ of Section 5.10 to bring $G$ into the plane of $F$. It maps the inward normal of $G$ to the inward normal of $F$. On $F$ and at the shifted vertices, $B$ differs from reflection in $F$ by less than $.00005$. At the face centroid this follows from the height bound divided by $\cos(.000021/2)$. The linear parts differ in norm by at most $.000021$ by the two-reflection formula, and the points used are within $.61$ of the centroid. In particular the error is below $.001r$.

Put $a_0=1/\sqrt{12}$. By the support estimate of Section 5.10 the slide vector from the centroid of $B(G)$ to that of $F$ has projection on each outward side normal of $B(G)$ at most
$$
 T=a_0+10^{-8}-(a_0-.079)(\cos\gamma+\sqrt3\sin\gamma)
 \le .07900001-.33\gamma.
$$
Here $0\le\gamma<.236$ by Section 5.23. The last inequality follows from $\cos\gamma\ge1-\gamma^2/2$, $\sin\gamma\ge\gamma-\gamma^3/6$ and $(.288675-.079)(1.732(1-.236^2/6)-.236/2)>.33$. The slide length is at most $2T$.

#### No repeated use

The center of the partner tetrahedron is within $.16$ of the reflection of the first tetrahedron's center across $F$. Indeed the face centroids are within $.159$ by Section 5.23 and the unit normals differ after reversal by at most $.000021$. For distinct faces the two reflected centers are $2/3$ apart, by the inradius $\sqrt6/12$ and the normal inner product $-1/3$. Thus different successes use distinct ordered body pairs, and the three vertices give separate tests.

It remains to separate the saving from that made for failures. At these levels the only possible repeated term is from **more_faces**, since the other failed-face deletion savings end by $.054$. The volume payments use a separate remainder. To repeat a term there would have to be a point $x$ over a failed face of the partner, with projected depth at least $.079$, height at most $.000012$, and a vertex $v$ of $F$ within $(1+D).025<.03265$ of $x$. Indeed the first obstruction involved in these rows has scale at most $.025$ and uses this same true vertex at the later levels.

If the failed face differs from $G$, the distance of $x$ from the plane of $G$ is at least $.9428(.079)-.000012$, whereas $v$ is within $.00005$ of that plane. If it is $G$, consider the two signed inward side distances in $B(G)$ at the corner corresponding to $v$. Their sum has unit gradient along the inward bisector, which is also the outward normal of the opposite side. At $v$ the sum is at most
$$
 T+(1-\cos\gamma)/\sqrt3\le .07900001-.33\gamma+.289\gamma^2\le .07900001.
$$
At the projection of $B(x)$ it is at least $.158$. These points are at distance at most $.03265+.00005$ by reflection and projection. This is impossible. This argument includes the case when $G$ fails the reverse test.

#### Coordinates for the three corners

In the plane use at each corner of $B(G)$ the inward bisector as first coordinate. Choose the second coordinate consistently so that the common spin contributes nonnegatively there. Use lengths in units of $r$. Put
$$
 d=359/3522,\quad b=\sqrt8\,d,\quad K=1/(\sqrt3 r)-b,\quad
 y=K\sin\gamma,\qquad x_0=b+\frac{y^2}{K(1+\cos\gamma)}.
$$
The shift has normal component $dr$ and in-plane component $br$ toward the centroid of $F$. The radius from that centroid after the planar shift is therefore $Kr$ and $x_0=1/(\sqrt3 r)-K\cos\gamma$. Let $(u,v)$ be the components of the slide divided by $r$ in the frame with largest first component. The other two pairs $(u_i,v_i)$ result from rotations by $\pm120^\circ$. We have
$$
 0\le u,\quad |v|\le\sqrt3 u,\quad
 u\le U-.587y,\qquad
 \sqrt{u^2+v^2}\le2(U-.587y).
$$
Indeed $u\le T/r$, $.07900001/r\le U$ and $yr\le .562\gamma$ since $r>.056$ and $b>.2883$. Also $0\le y<3$, $u,|v|<3$. For each row,
$$
 l\le 1/[K(1+\cos\gamma)]\le h.
$$
For the lower bound use the lower radius endpoints $.056,.0641,.07266$, respectively, and $1+\cos\gamma\le2$. For the upper bound use $.0641,.07266,.081$ and $1+\cos\gamma\ge 2-.236^2/2$. The endpoints follow with $.577350<1/\sqrt3<.577351$ and $.2883<b<.2884$.

In each frame let $(X,Y)$ be the projection of $B(p)$ relative to the corresponding corner. By the reflection estimate these differ from $(x_0+u_i,y+v_i)$ by at most $.001$ each. The height $A$ outside the base plane lies in $[.1009,.1030]$. The distance to the corresponding corner before scaling is bounded above by
$$
 .158001+.236/\sqrt3+.306(.081)+.00005<.322 .
$$
Thus the opposite plane is beyond even the largest sphere since $.816-.322>2.40(.081)$. The edge from the corner to the apex cannot contribute because its depth after trimming is at least $.816M>1$ in scaled units.

Order the remaining two sides so the nearer signed inward distance comes first. Their planar inward distances and coordinates along the rays from the corner are
$$
 m_\mp=X/2\mp\sqrt3 |Y|/2,\qquad
 z_\pm=\sqrt3 X/2\pm |Y|/2.
$$
Pair $m_-$ with $z_+$ and $m_+$ with $z_-$. The three inward plane margins for the sphere and volume tests are $-A$ and $A/3+\sqrt{8/9}\,m_\mp$. For each side put $t=\sqrt{\max(0,1-A^2-m^2)}$. The edge contributes at most $\max(0,\min(2t,z+t-M))$ by intersecting the chord with the trimmed ray.

#### Directed rounding and sum

**partners** starts with $[0,3]^2\times[-3,3]$ for $(y,u,v)$ and discards boxes only by the slide restrictions above using $1.733>\sqrt3$. It bisects along a longest coordinate whenever the sum of the three lower bounds falls short. All comparisons use integers. The counts include split boxes after the slide exclusions.

In units of $1/C=10^{-8}$, the common coordinate bounds already include the reflection error. The extra 10 units absorb the rotations of $(u,v)$ and the rounding of halves, since $|u|,|v|\le3$ and $.86602540<\sqrt3/2<.86602541$. Take the interval of absolute values for the second coordinate. The bounds for $m$ use $1.73205080<\sqrt3<1.73205081$ with two more units outward. Use the upper $X$ for $z$ with five extra units, sufficient since $|X|<5.1$ throughout the starting box and $\sqrt3/2-.86602540<4\cdot10^{-9}$. The chord uses the lower $A$, the least possible absolute $m$, and the integer square root plus one. For the two side margins the extra eight units cover the divisions and factor $.94280904$ since $|m|<10$ and $0<\sqrt{8/9}-.94280904<2\cdot10^{-9}$. Round these margins further out to multiples of one plus the floor of the longest box width in integer units divided by eight, for reuse of identical evaluations.

Use **occupied** on lower margins. Sort the upper margins for **volume_cost** with the extra ball subtraction of Section 5.26. A second valid upper bound raises the last two sorted margins to at least zero, by inclusion, so we take the smaller of the two bounds. These calls always have a strictly negative smallest margin. With sphere coefficients in ten-thousandths and fractions in units of $1/W$, $W=10^7$, the half-length charge in those same units is $500$ times the integer upper length since $C=10W$. Truncate the resulting lower bound at zero separately for each vertex.

For $P(j)=j^4-[j(j-1)/2]^2$, the contribution of a successful face after the multiplier is at least
$$
 2g_+\sigma^3 D_*^{-4}
 \sum_{(a,b]} q\,[P(b)-P(a)] > 10257864/10^{12},
$$
where the sum runs over the three rows. This follows by multiplying $2r q$ by each successive cubic weight increment, as in Section 5.27, and using Section 5.28 for the multiplier on deletion savings. We may now retain $10198280/10^{12}$ on **each of the four faces**, using the older payment on a failure and the new one on a success. Consequently use $40793120/10^{12}$ in place of $8152000/10^{12}$ in the final transfer of Section 5.46. The reciprocal deficit is less than $13189.180$. Section 5.8 gives
$$
 \phi_T\le \frac{13189}{13190}.
$$

### 5.48. One spin across four ranges

Keep the edge contribution and the integrated transfer through Section 5.47. Replace its face term as follows. The new estimates use more of the volume comparison at each corner. The same rotation must describe a given face pair even when we change the size of the ball. For a failure we test a smaller central triangle, which separates obstructions close to the center from almost successful matches.

#### Three-plane ball volume

The new calculation **triple_ball** is used only in **partners**. The sphere estimate and the formulas for the chord still use Sections 5.2 and 5.47. For an upper bound on occupied volume we can increase all three plane margins to their upper endpoints. In the following argument these margins have been sorted as $x\le y\le z$ in local length units, with $x\le-.1009$. The two radii $h$ are $.25,.75$. If $x\le-h$ the volume vanishes. If $z\ge h$ we can use the previous two-plane bound. Assume henceforth $x>-h$ and $z<h$.

Write $s=x+y+z$ and $D_P=\sqrt{3(x^2+y^2+z^2+s^2)/4}$ for the distance to the common vertex $P$ from Section 5.2. Let $I(r)$ denote $r^3$ times the occupied fraction of the ball and let $I_{x,y}(r)$ use just those two halfspaces. Similarly write $I_x$ for one constraint. In ball integrals the radial weight for this convention is $3t^2\,dt$. For $r\le D_P$ we have
$$
 I(r)=
 \begin{cases}
 0& s+z\le0,\\
 I_{x,y}(r)&s+y\le0<s+z,\\
 I_{x,y}(r)+I_{x,z}(r)-I_x(r)&s+x\le0<s+y,\\
 I_{x,y}(r)+I_{x,z}(r)-I_x(r)+I_{-y,-z}(r)&s+x>0.
 \end{cases}
$$
Indeed the signs used in the outside-vertex argument of Section 5.2 apply to every point inside this ball. The last pair uses both normals reversed. The formulas also hold when a plane misses the ball, by the same set inclusions. The boundary does not affect volume.

For $r\ge D_P$, use the following primitive for the contribution **above** $D_P$.
$$
 B(r)=2\big(I_{x,y}(r)+I_{x,z}(r)+I_{y,z}(r)\big)-r^3-s r^2,\qquad
 4I(r)=4I(D_P)+B(r)-B(D_P).
$$
Integrate (7) on $[D_P,r]$. The last term of (7), after multiplying by four and by $3t^2$, is $-2st$. Only differences of $B$ are used.

Use $d=\lfloor CD_P\rfloor/C$ and apply the outside-vertex calculation to $\min(d,h)$. If $d<h$, add $B(h)-B(d)$ with a correction for $[d,D_P]$. On that interval $|s|\le D_P$ since the three normals sum to a unit vector. We have $d\ge.1009$, so $|s|/t<2$. Even where (7) need not apply, its right side differs from the true sphere fraction by less than 2 since the three pair fractions lie in $[0,1]$. In units of $2\pi S$, $S=10^{12}$, the error for $4I$ is therefore bounded by
$$
 4(2\pi S)\,2\, (D_P^3-d^3)
 \le 4(2\pi S)\,2\cdot3(.75)^2/C < 2000000 .
$$

The code uses integer lengths in units $1/C$, hence the integer square root followed by division by two and flooring. All calls to **evaluate** here have radius at most one. It gives the pair primitive in units of $2\pi S$, including the cases of $I_x$ and $r^3$ by setting one or both thresholds equal to the radius. The signed formula of Section 3.4 is symmetric in its two arguments. When neither plane misses, the error bounds of Section 3.5 use absolute values and apply to positive as well as negative thresholds. The cap branch has the same 200-unit allowance. In **outer** there are at most four such terms, multiplied by four. Each **base** costs at most $7(200)+4$ units, allowing for the use of PI and integer division in the term $s r^2$ since $|s|\le .75$ when that term is needed. Thus 7000 more units cover the arithmetic. The denominator for conversion to a volume fraction is $4(2\pi S)h^3$. Check that the upper numerator is nonnegative, round the denominator down and the quotient up in units $1/W$.

#### Common motion

Use the same success predicate at inset $.079$ and the coordinates $y,u,v,x_0,X,Y$ of Section 5.47. Partition the possibilities for the spin $\gamma$ at $.04$. The two lower bounds in the table are for the sum of the three positive parts at one level, in units of $1/10000$. The first range precedes the other three and uses test IA. The last row, marked relaxed, is only for an alternative on a failed face below.

| Levels, excluding left | $M$ | $1000U$ | $1000l$ | $1000h$ | $1000c$ | $1000y_*$ | Small spin | Large spin | Boxes |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2386015 to 2801192 | 2.25 | 1656 | 42 | 51 | 580 | 473 | 2400 | 1500 | 15542 |
| 2801192 to 3205000 | 2 | 1411 | 49 | 59 | 587 | 402 | 2700 | 2500 | 37747 |
| 3205000 to 3633000 | 1.90 | 1233 | 57 | 67 | 587 | 305 | 3330 | 3450 | 44472 |
| 3633000 to 4050000 | 1.85 | 1088 | 65 | 75 | 587 | 273 | 3700 | 3950 | 58140 |
| Relaxed, 3633000 to 4050000 | 1.85 | 1310 | 64 | 76 | 522 | 0 | 2360 | 2360 | 19349 |

Here $U,l,h$ replace the corresponding constants in Section 5.47. Use $u\le U-cy$ and slide length at most $2(U-cy)$ in local units. For inset $e$ equal to $.079$ or $.095$ use respectively $g=.236$ or $.32$. In either case the upper bound for $T$ is negative at $g$, as checked by
$$
 (.288675-e)(1+g(1.732(1-g^2/6)-g/2))>.28867601 .
$$
The support factor is increasing up to $\pi/3$, so $\gamma<g$. For left and right level radii $a,b'$ in the row put $K_+=.577351/a-.2883$ and $K_-=.577350/b'-.2884$. The following rational comparisons give all the bounds used in the subdivision.
$$
 \begin{aligned}
 &(e+10^{-8})/a<U,\qquad
 c(.577351-.2883a)<(.288675-e)(1.732(1-g^2/6)-g/2),\\
 &2l K_+<1,\qquad h K_-(2-g^2/2)>1,\\
 &y\le K_+(g-g^3/6+g^5/120)<2.765
 \quad\text{(below 2.452 for the relaxed row).}
 \end{aligned}
$$
In particular $cy r$ is bounded by the linear decrement from the support estimate. The coordinate $u$ is at most $1.656$ and $|v|\le\sqrt3 u<3$. The original reflection error is below $.000021/.999+.000021(.61)<.000047$, which remains less than $.001r$. For the relaxed row the bound on the physical distance to the corresponding corner becomes $.190001+.32/\sqrt3+.306(.081)+.00005<.401$, so even the sphere at $2.60r$ misses the opposite plane. The original rounding allowances still hold since $|X|<5.1$, $|Y|<7.2$ on the initial box.

In the first two rows $.04K_+<y_*$. For a box whose lower $y$ is at most $y_*$ require the larger, small-spin value, otherwise require the large-spin value. In the next two rows $(.04-.04^3/6)K_->y_*$. If the upper $y$ reaches $y_*$ require the larger, large-spin value, otherwise require the small-spin value. Thus every box has to pass all the bounds that might apply to it. At equality of the spin with $.04$ either column can be used consistently. This uses just one subdivision in each row.

#### The price at a shifted vertex

For the last three original tests retain the construction of Section 5.47 with two changes. First use **triple_ball**. For $M=1.90,1.85$ include the wide-face allowances from Sections 5.29 and 5.30, respectively. The base has exterior distance at most $.103$, below all these cutoffs. Require the smaller lower side margin to meet the required width. The other side has at least that margin, and the opposite plane is farther. For $M=1.85$ these are just the eight allowances of **wide_rows**. We do not include any of the separate three-point payments in the new remainder.

For the earlier range the band is already absent and the accounting uses test IA alone by Section 5.16. Write $s_e=w'/2$ for its normalized half length. Use
$$
 R=\max(0,F^{\rm IA}-2.16 V-.165V_s-1.051 s_e).
$$
When $R>0$ the remaining excess in the comparison with coefficient $1.001$ is exactly $.05s_e$. Thus the Low alternative in Section 5.16 holds after reserving $R$. Leave the other bodies as in Section 5.21, including the savings already used for failures. The integer-count elimination there applies with all reserved amounts together and retains at least $.95R$ from the new reservation. The edge upper bound in the code uses a ceiling of $1051/2$ times the integer length instead of $500$ times that length. For this range only, multiply the final cubic contribution by $.95$.

The non-repetition check of Section 5.47 now has to cover the earlier levels too. In the first original row the failed-face savings from another body, if present, come from a first obstruction at scale at most $.037$, using the same vertex throughout the subsequent levels. For the other rows the bound $.025$ suffices as before. Even allowing the second point from Section 5.24 the projected inset of the obstruction is at least $.066$, and its height is at most $.000012$. The true vertex would have to be within $1.306(.037)$ of that point. In the two cases of the non-repetition argument use
$$
 .9428(.066)-.000012-.00005>1.306(.037),\qquad
 .07900001+1.306(.037)+.00005<2(.066).
$$
These give the contradictions for a different partner face and the same partner face respectively. The relaxed row uses only levels above $.07266$, after all the older failed-face deletion savings end. There can still be no two different faces of one body making a claim on the same partner at a level. Even with the larger inset the partner center lies within $.192$ of the reflected center, by $2T\le .19000002$ and the height and normal bounds. Twice $.192$ is below $2/3$.

Take the sums of Section 5.47 over the first four rows in the table, applying the $.95$ factor in the first. In trillionths, rounded down, the small-spin lower bound is 13751159 and the large-spin lower bound is 13719369. In particular this applies to a one-way success. No lower bound on the number of failures is required.

#### Price of a failure

Use Section 5.24 with the smaller central triangle $C'=F_{.095}$ and the same upper height $.000008$. The cases below are exclusive by taking the first applicable one.

1. **A low edge over $C'$.** At a foreign edge point over $C'$ at height in $[0,.000008]$, keep the radii and obstruction indices for the deep case in Section 5.47. For the earlier saved lengths through $.054$ use precisely the same lower bounds as at inset $.085$. This is valid by containment. In the program the three identical subdivisions previously named **curved_boxes**, **arc_boxes** and **deep_boxes** are now one routine **arc_boxes** taking the respective inset in thousandths as an argument. The row used here still has parameter 85.

   For the additional levels in Section 5.27 take the new rows below instead of the earlier extra payment. The syntax is that of **more_faces**. Each entry is a lower bound in thousandths for the same blocked vertex starting with $(.057,.060]$ and proceeding by $.003$. Use the largest eligible sum for which the row index is at least the first obstruction index, or zero. These are still first obstructions by $.025$. In the proof of Sections 5.27 and 5.29 replace $79$ or $85$ by $95$ in the lower bounds on the projected side distances. The inequalities keeping the foot inside the face and the other three margins positive only improve. As in Section 5.47 the band starting at $.063$ is tested at both prices.

~~~text
13   475 390 310 180
16   390 290 205 118
19   315 228 157 110
22   255 190 130  70
25   199 149  88
~~~

   For the clear balls keep the void fraction $.0299$ of Section 5.27 since the depth is larger and the height smaller. In Section 5.22 take the lower bounds $(.095-R_j)/\rho$ and $(.190-R_j)/\rho$ rounded down to thousandths, with the second reduced to 3 if larger. The first exceeds 1 and is at most half the second. Thus **pair_boxes** suffices. Keep the height upper estimate from $.000012+R_j$. Each gross rate in thousandths for the clear balls is now **face_rate**$(j)+48$. They are nonincreasing, so use the same summation by parts over nested balls, with net rate $v/1.303-.00145$ for gross rate $v$.

   Add the clear-ball payments and $g_+=1.212278$ times the saved lengths, including the new rows. This keeps the multiplier on the deletions as permitted in Section 5.28. The integral of the void remainder on the clear balls keeps its original coefficient. The minimum over all first obstructions and the all-clear case is at least $14191569/10^{12}$.

2. **No such low edge and no low covering face.** Use the clipped-height mean of Section 5.24 for $C'$. Its proof works on every concentric triangle $F_d\subseteq C'$, including equality. In the whole-polygon case the common centroid still gives the same mean bound. All depths in the current 37-layer computation are at least $.095$. The earlier **flat_credit** calculation therefore gives the same lower bound of $15862050/10^{12}$.

3. **A low covering face.** The projected face covers $C'$ with heights in $[0,.000008]$. Its slope is below $.000014$ since the width of $C'$ is greater than $.58$. Thus the motion bounds for the relaxed row apply. Retain the full earlier failure payment from Section 5.47, using its original test at inset $.085$ and its original coefficients. Add only the relaxed row with $q=.236$ for the matching face. This row is separate from the earlier payment by the level and body checks above. The result exceeds $14222000/10^{12}$.

All branches use at most one failed-face volume payment scheme for this face. The larger inset in the first two branches retains the unique-face property used in Section 5.27. Throughout, interior disjointness, strict separation by a small dilation and the eventual limit are exactly as in Sections 5.8 and 5.10.

We retain $13719360/10^{12}$ per face, giving $54877440/10^{12}$ per body in place of $40793120/10^{12}$ in Section 5.47. All other terms are unchanged. The reciprocal deficit is below $12977.325$, and the resulting bound for arbitrary rotations and translations is
$$
 \phi_T\le\frac{12977}{12978}.
$$

### 5.49. How much of the face is covered

Replace the entire face payment of Section 5.48. Keep its three-plane integral, its four level ranges and their tests, and the accounting up to the face term. The new observation is that an imperfect match can pay **twice**. A face across the gap restricts deletion at the three corners. If its projection falls short of the next larger central triangle, an actual edge of that same face is low over the original face. This allows a second estimate using the body on the other side of the gap. The separation argument below checks the accounting across the whole family.

#### Six alternatives

Start again with positive separation and fix any face $F$ of body $i$. Take $C'=F_{.095}$ and $H=.000009$. Use the first applicable alternative.

1. There is a point on a foreign edge, including its ends, over $C'$ at height in $[0,H]$. Use the new edge computation at depth $.095$ below.
2. No such edge exists and no downward facing foreign triangle covers $C'$ in projection with all heights in $[0,H]$. Apply (29) to $C'$ and the same 37 layers as in Section 5.48. Equality of the first inset with $C'$ is allowed. Every layer price is unchanged since $H<.001\rho$. The lower bound on the integral scales by $9/8$.
3. Otherwise choose such a covering triangle $G$. Its slope norm is at most $H/(\sqrt3/2-3(.095))<.000016$ by the width argument of Section 5.22. Take the **smallest** $e$ among $.066,.072,.079,.095$ for which the projection of $G$ contains $F_e$. This gives the last four alternatives.

In the third step, the affine height over any point of $F_{.066}$ is at most
$$
 .000009+2(.095-.066)(.000016)<.0000105.
$$
Indeed the radial contraction onto $C'$ toward the common centroid moves each point by at most twice the difference in inset depths. Where the projection is present the height is positive, by continuity along the segment from the centroid and separation. For $e=.072$ or $.079$, take a segment to a missing point of $F_{.066}$ or $F_{.072}$ respectively. Its exit from the projection gives the required low edge point over that larger triangle. For $e=.066$ we use only the corner estimate.

If $e=.095$, the original test of Section 5.23 at $.079$ must fail. Indeed the center of the body with face $G$ is within $.192$ of the reflection of the center of $i$ in $F$, by the slide bound $2(.09500001)$ below, the reflection error $.00005$ and the normal error $.000021$ times the inradius. Any competing witness of success at $.079$ is also within $.192$ by Section 5.47. The centers are closer than $.384<2\sqrt6/12$, so the inscribed balls force equality of the bodies. The two faces of that body would have outward normals differing in angle by at most $.000042$, hence are the same. That contradicts the missing projection. We may therefore use the entire old failure argument at its original heights and insets.

#### The corner estimates

In the order of the four level ranges in Section 5.48, the entries are lower bounds in ten-thousandths on the sum for three corners, for spins below and above $.04$. Use the same column at all levels, with either choice at equality. A zero needs no test. The factor $.95$ is still applied to the first range.

| Inset | First | Second | Third | Fourth | Smaller total in trillionths |
|---|---:|---:|---:|---:|---:|
| .066 | 2980 / 2830 | 3500 / 3500 | 4000 / 4080 | 4375 / 4375 | 16650739 |
| .072 | 2680 / 2220 | 3020 / 2860 | 3630 / 3710 | 4040 / 4130 | 14990524 |
| .079 | 2400 / 1500 | 2700 / 2500 | 3330 / 3450 | 3700 / 3950 | 13719369 |
| .095 | 0 | 0 | 1200 / 1200 | 2500 / 2500 | 5745239 |

Use Sections 5.47 and 5.48 with the actual inset $e$. The angle bounds $g$ in order are $.182,.206,.236,.318$. The support estimate gives
$$
 T\le e+10^{-8}-s\gamma,\qquad
 s=(.288675-e)(1.732(1-g^2/6)-g/2)>.29
$$
after excluding $\gamma\ge g$ by monotonicity as before. The corner distance bound of the old relaxed row applies throughout. Each tuple in **price_motion** gives, in order,
$$
 1000e,\ 1000U,\ 1000l,\ 1000h,\ 1000c,\ 1000y_{\max},
 \ 10000q_{\rm small},\ 10000q_{\rm large},\ 1000y_* .
$$
The program checks all the rational inequalities of Section 5.48, now using $y_{\max}$ in place of the common upper cutoff on $y$. For equal prices the threshold $y_*$ is unused.

For each range **partners** makes a single subdivision. Each tuple faces the same slide and spin exclusions as in Section 5.48. An empty list of remaining tuples discards the box. Otherwise use the smallest remaining $l$, largest remaining $h$ and largest required price. These enlarge the coordinate intervals and strengthen the demand for every possible tuple. The starting bound $U<1.732$ still gives $|v|\le\sqrt3 U<3$. The four counts of boxes passing the exclusions, including those then split, are 23060, 66383, 84387 and 138251. Sum the contributions by the moment formula of Section 5.47.

#### The extra payments

Use **edge_terms** at a point on a foreign edge at depth at least $u/1000$, for $u=66,72,95$. Use only the one point chosen for that face. Its height is at most $.0000105$. Check clearance at the following indices, in increasing order, where index $j$ means scale $j/1000$.

| $u$ | Indices for obstruction | Lower bounds for the cases in order, then all clear, in trillionths |
|---|---|---|
| 66 | 25 | 1865691, 1750328 |
| 72 | 25 | 3071339, 2997135 |
| 95 | 13,16,19,22,25,27,30,35 | 17928539, 17248214, 16932302, 16979406, 17178633, 17401349, 18151212, 19197875, 17615429 |

At the first obstructed index $j$, include the clear-ball integral through the **previous listed index**, or zero if none. If all are clear, take this integral through the last listed index. Clearance at a given index implies clearance at every smaller one. Indeed the shifted point moves by $D$ times the change of scale with $D=359/1174<1$, so obstruction persists as the scale increases.

For the integral use Section 5.27 at radii $R_j=.694j/1000$ with the summation by parts of Section 5.22. The gross rates in thousandths at the indicated indices are as follows.

* At depth $.066$, use $56,52,48,46,44,38,32,27,22,19$ at $11,14,17,19,20,21,22,23,24,25$.
* At $.072$, use $69,60$ at $19,25$.
* At $.095$, use **face_rate**$(j)+48$ at $11$ and $13$ through $35$.

For $w=u/1000$ take lower bounds $m_0=(w-R_j)/\rho$ and $s_0=(2w-R_j)/\rho$ on a side distance and a pair sum, rounded down to thousandths, capping the latter at 3. As before round $(.000012+R_j)/\rho$ upward. For $m<1$ use the enlarged **central_boxes** of Section 5.30. The truncation at $z=4$ respects the sum bound since $2s_0-m_0<4(1.73205080)$. For $m\ge1$ both distances are at least one. Thus we can pass $\max(2,s_0)$ as the sum bound to **pair_boxes**.

Here the lower distance can be $.810$ instead of $.838$. We verify the exclusions explicitly. The vertex in the face at the intersection of two sides is at distance at least $s_0\ge1.910$, since the sum of the corresponding inward distance gradients has norm one. This excludes even the largest vertex allowances, including the change in Section 5.28. The opposite vertex is excluded by altitude. The end band reaches at most $2.10(435/1174)<.779$ in these units. The second family, short-radius correction and additional balls of Sections 5.17 and 5.18 all have reach at most $.51$. Edges leaving the face are excluded by the normal-depth test of Section 5.11. The remaining main-edge calculation still uses the two trims of Section 5.30. The fourth plane is beyond $2.68$ by the same nearest-side coordinates. Other body margins stay positive in the clear ball since $.9428w>R_j$. Its void lies outside the base, within the region of integration, so this is still a lower bound on exactly the same remainder.

For an obstruction at a listed index fix its shifted vertex as in Section 5.22. It is foreign to $i$ since $(1+D)j/1000<w$. Read the corresponding row of **tables** in **edge_terms** from left to right. From $j$ advance in steps of two ending with a shorter step if necessary at 38, then use endpoints 41, 44, 46, 48, 50, 52, 54, 56, always skipping $(41,42]$. Stop with the last entry. Use **arc_boxes** with $p=u/h$ in the interval ending at $h$. The projected foot stays inside the face since its displacement at level $r$ is at most $r\le.056<w$. The other three margins are positive by $.9428w>.056$. The shifted point is therefore outside the base by at least $Dr/3$, using its inscribed ball. The largest margin is beyond the spheres by $3(2.6)(.056)<.816$. The height error is below $.002$ in units of the level. These facts justify the same displacement and chord bounds. The last level is no later than 2800000, before the end of the pure IA range.

Apply Section 5.21 to the entries $1000v$. Use $v$ through 38 and $.95(v-.051)$ thereafter. For $u=95$ at $j\le25$, append just the late row with that same index from Section 5.48. Multiply the entire resulting saved length by $1.212278$. Keep the original coefficient for the clear-ball integral.

For the match at $.095$, use instead **two_points** with the old inset $.085$ and the old height $.000008$. The preceding failure proof applies unchanged. Apply the same multiplier to the primary saved lengths, including their late rows, in both the $.085$ and $.079$ calculations by Section 5.28. Retain all clear-ball terms, the second-point term and the clipped mean with their previous coefficients. The three alternatives give at least 11913975, 11062600 and 15862050 trillionths respectively. This usage of the older failure proof requires no condition on the height of the new covering face beyond those already stated.

#### Disjoint accounting

Index each deletion saving by the true vertex label, the other body being tested and the level. Two low-edge claims with the same index must use the same face of the tested body, since it is the unique face with nonpositive margin at the shifted point. We use one choice per face, with the second point of Section 5.24 separated as in Section 5.27. Likewise for a fixed body, the void integrals on two distinct faces cannot overlap by the signs of the margins. At a single face we use just one integral scheme. Those integrals use a separate remainder. Two corner claims on the same ordered pair coming from different faces are impossible since $2(.192)<2/3$, the separation between the two reflected centers.

For a coincidence of a corner and a low-edge index, let $v$ be the corner of $F$ and let $x$ be the low edge point above a face of the body with face $G$. If $b$ is the obstruction scale then $|x-v|\le(1+D)b$. For every allowed claim we have one of the following pairs of bounds for projected depth $w$ and scale $b$.
$$
 (w\ge.066,\ b\le.025),\qquad
 (w\ge.072,\ b\le.025),\qquad
 (w\ge.079,\ b\le.037).
$$
The first includes the old second point at $b\le.022$. In particular
$$
 .9428w-.000012-.00005>1.306b,\qquad
 .09500001+1.306b+.00005<2w .
$$
If the face at $x$ differs from $G$, use the first inequality for the distance from the plane of $G$ as in Section 5.47. Otherwise the sum of the two indicated signed side distances at $v$ is bounded by
$$
 T+(1-\cos\gamma)/\sqrt3
 \le .09500001-.29\gamma+.289\gamma^2\le.09500001 .
$$
At the projection of the reflected $x$ it is at least $2w$. Its unit gradient and the reflection error give a contradiction by the second inequality.

Thus for the four covering cases add respectively zero, the depth $.066$ payment, the depth $.072$ payment or the old failure payment with the increased saved lengths to the corresponding corner total. Each of the six alternatives gives more than $16650000/10^{12}$ per face. The per-body term is now $66600000/10^{12}$ in place of $54877440/10^{12}$. There is no multiplier on the combined result. The rest of the transfer, separation limit and passage to upper density are unchanged. The reciprocal deficit is less than $12806.117$, giving
$$
 \phi_T\le\frac{12806}{12807}
$$
for arbitrary rotations and translations.

### 5.50. Sharing a deletion across two measurements

Keep Section 5.49, including the face sum. Modify the second family of Section 5.9. In order of increasing distance from the nearer end in units of $\rho$, use rates $\xi$ equal to $.0137,.0126,.0113,.0019$, with breaks at $2.01,2.02,2.10$. These decrease or preserve the rates of Section 5.35. Retain all old upper estimates in test II, including its remainders.

Put $H=L/(2p)=4/.1911$, $p=\rho/4$. Replace $J$ by $H$ in the final transfer of Section 5.28. Apply the same quadratic inequality to **both** $C$ and $HC_2$ after dividing by $1+\lambda_2U$. Thus the right side now has $\kappa\lambda_2 U(C+HC_2)$ in addition to $L$. Treat vertex costs separately as before.

At every $j\le n/4$, test IA charges the ordinary deletion after trim $2.25r_j<1.22\rho$. This trim includes every eligible first-family point and coincides with the second trim. The shifted balls are identical. In units of $\Delta_j$ the combined loss at a deleted point is at most
$$
 \mu+H(.0019),\qquad\mu=(5100/5076)^3.
$$
Indeed on the main interval this is the rate. On the band use $\mu/4+.368+H(.0137)$ including the extra copies. In the gap add **all** applicable rates of Section 5.18 to $H\xi$, checked on each hundredth. Elsewhere only $H\xi$ occurs. Endpoints have measure zero. Thus retain the first-family deletion bound, including all reserved remainders, and add just $H(.0019)$ times the ordinary IA estimate. This comparison of lost increments uses the nesting within each copy. It requires no agreement of the final surviving radii.

In (10) the pre-deletion length is now
$$
 [6(19)+12\rho(11(2.01)+13(2.02)+94(2.10))]/10000-12(2.25)r_j(.0137).
$$
Subtract $8(.0019)A_1 r_j$. The added vertex cost times $g_+$ is covered by the same second-family allowance, using $H(.0019)$ in place of $J(.0137)$. This gives $HS_2>2402588/10^{12}$ before the lift.

For the extra integral in Section 5.8 a short center lies within $1.05\rho$ of $z$. At most 34 bodies supply such centers. Indeed from any such center on an edge use the cone of the nearer endpoint translated to that center. Its three directions toward the other vertices keep the three incident constraints. The remaining face has clearance at least half the altitude, exceeding $(5.7+1.05)\rho$. On the sphere of radius $5.7\rho$ about $z$, Section 5.5 therefore gives fraction at least $\omega(1-1.05/5.7)^2>1/35$ per body. At most three edges per body meet the smaller ball since one face margin exceeds $1.05\rho$ by the sum of the margins. Each chord has length at most $2(1.05)\rho$.

Each short center costs at most $.0137/64$ in units of the full-radius mass. Thus add to the denominator
$$
 \kappa K H\frac{.0137}{64}\frac{34(3)(1.05)\rho}{1.80\rho}<.000155L.
$$
This uses no remainder. All other integrated terms and the limiting argument stand. The reciprocal empty fraction bound is below $12793$, giving $\phi_T\le12792/12793$.

## 6. Reproduction and rounding

**Replay of the subdivision.** For Section 5.46, the two parts of **read_splits** contain 850,573 and 840,474 entries. For the calls to **region** after **late_test**, **CAP_STEPS** contains 381,706 entries. There are 234,747 immediate bisections. The verifier still runs the geometric exclusions first, inserts both closed children at each split and checks every remaining terminal inequality. The verifier rejects missing or unused instructions. The integer arctangent calculation uses the quotient and remainder of the same division. In **tensor_deriv**, for $i\le j$ the larger squared endpoint is $i^2$ if $-i\ge j$ and $j^2$ otherwise. The smaller squared distance to zero is $i^2$ if $i>0$, $j^2$ if $j<0$ and zero otherwise. The same comparisons apply to the ordered interval $[p,q]$.

The arrays **FOUR**, **LATE** and **tests** are JSON data compressed with LZMA in the XZ format and encoded in base85. The decoder converts arrays to tuples. All the tests on their contents remain in the verifier.

A separate stream of 2,174,516 bits stored as bytes in **read_bisections** schedules subdivisions in **affected_edges**, **paired_edge_boxes**, **band_test** and **gap_test**, in execution order. A one requests immediate bisection. Both closed children go back on the stack. A zero requires the ordinary local proof to succeed. There are 1,094,969 requested bisections. The geometric exclusions, midpoint rules, tests and integer rounding are unchanged. In **affected_edges** the lower rounding of $q$ can only be applied when $q<H$, and it preserves that inequality. Hence the subdivision choice is the same before and after rounding. Stream exhaustion before the end, unused data at the end or a failed leaf test prevent acceptance.

In **partners** the last two calls use **corner_splits**, a stream of 222,638 bits. There are 113,767 requests for immediate subdivision, with both closed children checked. The geometric exclusions come first. A zero requires the entire remaining box to satisfy the test, and the stream must be exhausted exactly. The first two calls decide directly by the inequality. The cached evaluations in **joint_region** also apply to earlier rows. For the final angle in **evaluate**, **angle_only** computes the first component of **parts** with identical integer operations.

**Corner calculation.** For fixed $M\ge0$, $\sqrt{(X-Y)^2+M}-X-Y$ is nonincreasing in each coordinate separately by the triangle inequality. Thus the maximum of this term uses the two lower endpoints. Subtracting the integer $X+Y$ commutes with flooring, and the remaining rounding is monotone. The other candidate for the maximum still uses both upper endpoints. In the interval products we select endpoints by the sign of the multiplier.

**Subdivision in Section 5.30.** The last single-edge test may preferentially split one of the first two margin intervals. The two closed subboxes meet at the integer midpoint and cover the entire parent interval. The choice affects running time only. The acceptance comparisons and the initial domain remain unchanged.

**Lower rounding of one margin.** In **affected_edges**, in the three ordinary tests with credit 10000, the program may replace a lower bound $q$ on the third margin by $2^k\lfloor q/2^k\rfloor$ in integer grid units before evaluating the occupied surface. The fourth face is out of range by the same argument as before. Decreasing the lower bound shrinks the part known to be occupied on every sphere, and all surface weights are nonnegative. The volume terms, wide-face tests and length terms use their original bounds. This rounding is performed only if $q<H$, so the decision to subdivide in two or three dimensions is unchanged. As boxes shrink, $k$ decreases to zero. The particular grid spacing affects how many boxes are used and how many cached two-plane values are shared. The verifier accepts a box only after testing the inequality with the rounded bound.

**Implementation note.** The verifier reuses integer products and square roots in the angular estimates. In **radial**, sorting the two arguments before scaling gives the same ordered pair because both rounding functions are nondecreasing. The unrounded minimum is nonpositive at the calls in this proof and the sign check is retained. In **weighted**, the sorted margins and the common quadratic expression of **surface** are computed once for each price list. The two-plane function and the termwise integer rounding are unchanged. The bounded caches use the full arguments of pure functions, including the ordered price list for a weighted sum. In **affected_edges** the third margin can be capped at the largest priced radius. A plane at that radius or farther does not cut the interior of any priced ball. The sorted two-plane formula gives the same result if another plane is also redundant. No cases, bounds or scales have been removed.

I selected the test measures by floating-point numerical optimization. The verifier checks the three-piece comparison on intervals of two line distances and a face offset. It takes the measures as rational witnesses and checks the two-variable inequalities over the entire threshold regions. It then checks the derivative estimates, the five radii, the ray bounds for tips, the joint entry ranges of the early neighbors, the joint surface and volume inequality, the three-plane cases, the box checks including the extra end bands, the owner’s two shell sums, the sum over all trimming levels, the cost of active corners, the two alternatives for the convolution error, the combined cost of both measurements, the numerical bounds for the five transitions, the face reserves, the two cap scales, the projected margin constraints, the loss for opposite chord positions, the two endpoint length bounds, the revised level sum, both band corrections, the two stronger length coefficients, the two alternatives for each neighbor, the integer count, the combined gap measurements, the spin and slide inequalities, the 32 vertex tests for a unilateral crossing, the rotation estimate on return, the projected motion over 1,095 intervals, the multiscale vertex estimates, both coefficients for the reserved amounts, the wider intervals for following a shifted vertex, the layer and shell sums, the joint displacement estimates, the integrated rotation bounds on 1,180 intervals, the revised payments, the deeper inset and two-point comparisons, the sphere prices, the disk and point projections and the distance ranges on the last levels, the larger clear-ball estimates, the late face remainders and the final ratio. In addition to the arctangent calculation of Section 3.5, I use alternating series for Machin's formula $\pi=16\arctan(1/5)-4\arctan(1/239)$ and cosine for the dihedral angle. Square roots are bounded by integer square roots or by squaring nonnegative bounds. The upper endpoint is rounded outward.

The two angles at $(x,y)$ reuse one integer root. Indeed
$$
8(r^2-x^2)-(x+3y)^2=8(r^2-y^2)-(y+3x)^2 .
$$
In **pair_angles**, **at_root** gives the angle component of **parts** with that common radicand. A nonpositive radicand gives root zero and the same limiting branches. For an interior disk, recover the segment by the original signed floor division. This also gives the radical used by **firstmoment** and **tensor_value**. The latter scales the denominator $12r^3$ by eight with the numerator before division. The surface partial derivatives use **angle_only**. These are exact rearrangements.

For the surface sum at sorted thresholds $x\le y$ and $x\le 0$, `priced_surface` uses the same expression as `evaluate`. Its helper `angle_only` returns the angle from `parts` without computing the unused circular segment.

The program checks the arithmetic. The continuum arguments, geometry and passage to arbitrary packings require mathematical review.
