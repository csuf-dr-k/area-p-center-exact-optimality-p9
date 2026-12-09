# Mathematical specification and checked discovery

## 1. Target and conventions

Q = [0,1]^2. For p=9 and centers F: Fin 9 -> R^2, define Cover(S,F,r) by r>=0 and for all x in S some i satisfies squared Euclidean distance |x-F_i|^2<=r^2. Use explicit squared Euclidean distance, not Mathlib's product sup metric. Define rho as infimum of nonnegative feasible radii with centers in Q, as in QHMain. Coordinatewise projection to Q does not increase distance to any x in Q; consequently the unrestricted-plane optimum equals the square-constrained optimum. The global theorem should include unrestricted centers (or a proved projection bridge).

**Target:** R9 = sqrt(t*) for the isolated root below; Q covered by explicit nine centers at R9; every nine-disk covering of Q has radius >= R9. Separately prove every finite V subset Q has rho(9,V)<R9, then combine. The full global target is currently unproved.

## 2. Nine-anchor reduction (elementary exact lemma)

A = {0,1/2,1} x {0,1/2,1}. Distinct anchors are at least 1/2 apart. For r<1/4 a disk cannot cover two anchors (triangle inequality). Therefore a covering with nine disks has a bijection between disks and anchors. Relabel each facility by its unique covered anchor. All 9 facility centers are restricted to disjoint radius-r anchor disks; there are no free or unanchored centers. No geometric symmetry assumption is made. For any witness w in Q, an anchor-labeled facility can cover w only if |w-a|<=2r; this is an exact pruning rule. In particular the center-anchor facility cannot meet the boundary, and on each side only the three facilities whose anchors are on that side can cover it. The side midpoint anchor cannot cover any other side. These boundary facts are useful for analytical seam reductions.

The rational squared threshold T = 0.0531933924740393514402257 is strictly above t* and below 1/16. It suffices to prove localization for all coverings at squared radius <= T, or for a tighter rational threshold > t* if needed. The archive has an independently computed radius ~0.230636927834523, not the slightly smaller reported decimal. No claim of exact equality based on that archive.

## 3. Exact candidate with five variables

Use a,b,c,k,t and let H=1/2, D=H-b, d=D/2. Here t is squared radius. Define four equations

```
f1 = a^2 + d^2 - t
f2 = c^2 + b^2 - t
f3 = k^2 + (H-2*a)^2 - t
f4 = (2*b-k)^2 + (H-2*c)^2 - t
```

and the fifth polynomial g = -det(d(f1,f2,f3,f4)/d(a,b,c,k))/2:

```
g = 16*a*b^2*c - 8*a*b*c*k - 8*a*b*c - 8*a*b*k
    + 16*a*c*k^2 + 4*a*c*k - 4*b^2*c + 2*b*c*k + 2*b*c - c*k
```

The five equations are f1=f2=f3=f4=g=0. The candidate is **defined** by the unique real root in the closed coordinatewise box with center

```
a = 0.1434279479829035245085390
b = 0.1387697896827959256213709
c = 0.1842181802793414222985732
k = 0.0881077941472857645636994
t = 0.0531933924740393514302257
```

and half-width 10^-20 in each coordinate. Every decimal here is an exact rational. These values are reconstructed from the archived 80-digit center/contact data, not PSLQ. All five coordinates are algebraic because they are an isolated real solution of rational polynomial equations (semialgebraic transfer/quantifier elimination); formal algebraicity theorem optional. R9=sqrt(t*) is an exact description by unique root isolation, even without a univariate minimal polynomial.

### Root existence and uniqueness (certified by rational interval checks)

Let F=(f1,f2,f3,f4,g), midpoint m and J=DF. Set B=J(m)^(-1) exactly over Q, and Phi(x)=x-B F(x). The script computes interval bounds on J throughout the rational box and verifies in infinity norm:

- ||I-B J(x)||_infty <= q < 2.1e-18;
- ||B F(m)||_infty <= e < 4.4e-26;
- e+q*10^-20 < 10^-20.

Thus Phi maps the box into itself and is a contraction by the multivariate mean value estimate (integrate on segment or coordinate derivative bounds). Banach yields a unique fixed point. B invertible implies fixed point iff F=0. The displayed numeric bounds are rounded upward descriptions, not the actual arithmetic used. `verify_candidate.py` uses exact rational interval bounds. Lean route: define a product of five real intervals with sup norm, prove the contraction lemma or use nested iteration/Cauchy completeness; evaluate rational interval certificates with a proved generic polynomial checker. A Brouwer existence plus contraction uniqueness proof is also fine. Do not assume root existence from decimal precision.

## 4. Explicit centers (zero-based archived order)

```
0 (H,1-k)            # top middle
1 (1-a,H/2+3*b/2)    # right side middle
2 (1-a,3*H/2+b/2)    # top right
3 (H,H+b-k)          # central
4 (a,3*H/2+b/2)      # top left
5 (1-c,b)            # bottom right
6 (H,2*b-k)          # bottom middle
7 (a,H/2+3*b/2)      # left side middle
8 (c,b)              # bottom left
```

Their anchor labels in this order: (H,1),(1,H),(1,1),(H,H),(0,1),(1,0),(H,0),(0,H),(0,0). All centers strictly interior. Only reflection in x=H is imposed in constructing this candidate; this is NOT an assumption for the global problem.

## 5. Exact contact geometry and upper bound

The 18 critical vertices, in source order, with owner indices:

```
 0 (0,0)                  [8]
 1 (0,2*b)                [7,8]
 2 (0,H+b)                [4,7]
 3 (0,1)                  [4]
 4 (2*a,1)                [0,4]
 5 (2*a,H+b)              [3,4,7]
 6 (H-a,1-k-d)            [0,3,4]
 7 (H-a,H+b-k-d)          [3,6,7]
 8 (2*c,0)                [6,8]
 9 (1-2*c,0)              [5,6]
10 (H+a,H+b-k-d)          [1,3,6]
11 (H+a,1-k-d)            [0,2,3]
12 (1-2*a,H+b)            [1,2,3]
13 (1-2*a,1)              [0,2]
14 (1,0)                  [5]
15 (1,2*b)                [1,5]
16 (1,H+b)                [1,2]
17 (1,1)                  [2]
```

Every one of the 38 incidence equations |v_j-F_i|^2=t is an exact rational linear combination of f1..f4 (after subtracting t). The script proves these identities by polynomial coefficient matching. Two additional strict vertices 18,19 are the circumcenters of (6,7,8) and (1,5,6), respectively. Define circumcenters by solving the two linear bisector equations; denominators are nonzero in the root box. Their distances to owners are strictly less than sqrt(t). All nonowners have strictly larger squared distance than the owners at every vertex. Exact interval checks prove these comparisons and coordinate bounds.

The nine clipped-cell polygons in counterclockwise order, by vertex index:

```
0 [6,11,13,4]
1 [12,10,19,15,16]
2 [11,12,16,17,13]
3 [7,10,12,11,6,5]
4 [2,5,6,4,3]
5 [19,9,14,15]
6 [19,10,7,18,8,9]
7 [18,7,5,2,1]
8 [18,1,0,8]
```

For every directed edge, every nonedge polygon vertex is strictly to its left. Each edge is on a square side or a bisector of its owner and exactly one other incident facility; orientation is checked with the square midpoint or owner center respectively. Any x in Q and nearest center i satisfies every corresponding edge half-plane and hence belongs to the convex polygon. By convexity of squared norm, distance squared to i is <=t everywhere in this polygon, strictly <t except possibly vertices (strict convexity). The corner 0 is at distance exactly sqrt(t) to its owner and farther from all others. This proves the exact continuous covering radius of THIS configuration is sqrt(t). Global upper bound follows. Use QHMain general fan/edge/strict-convexity lemmas where useful; this higher-degree root is not in a single quadratic field.

## 6. Unconditional finite-demand improvement at the candidate radius

Use the following integer directions U by facility index:

```
[(-1,-1),(-1,2),(-1,2),(-1,-1),(-1,0),(3,3),(3,-3),(-1,0),(-1,1)]
```

For j=0,...,17 choose incident owner

```
[8,8,4,4,0,3,0,3,6,6,3,0,1,2,5,5,1,2]
```

The dot products (v_j-F_i).U_i are all strictly positive; the exact interval lower bounds have minimum >0.03718. All other points of Q already have strict coverage; all centers are interior. For each x individually there is a positive epsilon_x such that for tstep in (0,epsilon_x) it is strictly covered at radius R9 by the moved centers. For finite V, choose the minimum of finitely many positive thresholds, and then choose the maximum of finitely many nearest distances, strictly below R9. Empty V handled separately. Do not take a uniform epsilon over all Q: this would contradict local optimality. This proves rho(9,V)<R9 for all finite V, not nonattainment at the global optimum until the latter equals R9.

## 7. Exact local lower bound via equilibrium stress

The critical contacts move with a competing layout. This is distinct from fixed-contact finite lower bounds.

Let variables consist of all 18 center coordinates plus free coordinates of 18 contacts (corners fixed, side contacts have one free coordinate, interior contacts two); total 38 variables. For each of the 38 incidences e=(j,i), define h_e=|v_j-F_i|^2. Define A as the 38x38 matrix with column e the gradient of h_e/2 in these variables (the constant factor does not matter). Each entry is affine in the five root variables. We prove there are weights lambda_e>=0, sum lambda=1, A lambda=0.

**Existence of a nonzero kernel:** the parameterization from (a,b,c,k) to free coordinates is injective at the derivative level (read a from center4.x, b from center8.y, c from center8.x, k from 1-center0.y). With t fixed, det D_(a,b,c,k)f=0 at the isolated root by g=0. A nonzero parameter tangent in the kernel of this Jacobian therefore induces a nonzero tangent to all 38 distance equations (their polynomial linear-combination identities hold identically). Hence A^T has nontrivial kernel, so A has nontrivial kernel. This is an algebraic rank argument, not an inference from numerical singular values.

**Two forced zero weights:** center8 has contacts 0,1,8, with vectors from contacts 1 and 8 antipodal and contact 0 noncollinear; equilibrium forces weight (0,8)=0. Likewise center5 with contacts 14,9,15 forces (14,5)=0. The script proves the antipodality identities and strict noncollinearity with rational intervals. Remove these columns to form Ared (38x36); it has a nonzero kernel. The supplied `stress_seed.json` chooses 35 rows of Ared plus a final normalization row all ones, forming square M. Verify exact invertibility via a rational preconditioner P: ||I-PM||_infty<2.4e-14. Therefore any nonzero kernel vector of Ared has nonzero sum (otherwise M kills it), and its normalized version is exactly the unique solution of M lambda=(0,...,0,1). This proves all 38 equilibrium equations, including omitted rows. The script bounds the difference of lambda from the seed w0 by ||P(rhs-M w0)||/(1-q)<1.4e-16 and proves all 36 retained weights >0.000834. The two zero weights are mathematical identities, not rounded values.

**Global lower bound within the incidence model:** for ANY competing centers and moving contacts satisfying the same corner/side restrictions and |v'_j-F'_i|^2<=s^2 on every incidence, expand squares and use equilibrium:

```
s^2 >= sum_e lambda_e |v'_j-F'_i|^2
    = t* + sum_e lambda_e |(v'_j-v_j)-(F'_i-F_i)|^2 >= t*.
```

Thus the distance-constraint model for this incidence topology has a global minimum at the candidate (this does not yet characterize arbitrary coverings). Equality forces equal displacements along every positive edge; the positive-edge graph connects all nine centers to the fixed top-left corner (also top right), so equality implies F'=F. No global uniqueness conclusion follows beyond this topology.

### Certified local incidence topology

`verify_stress.py` proves the following uniform statement using exact rational interval arithmetic: for every layout F' whose each coordinate differs from the corresponding candidate coordinate by at most eta=1/200, every specified critical point has an associated moving witness v'_j in Q with exactly the specified owners nearest to it. For corners use the fixed corner. For side/interior contacts solve the equal-distance linear equations, varying only free coordinates, relative to v_j. In detail put Delta_i=F'_i-F_i, write v'=v+z, and for each owner l other than the first owner i solve

```
2 (F'_l-F'_i).z = (|v-F'_l|^2-|v-F_l|^2) - (|v-F'_i|^2-|v-F_i|^2).
```

The fixed coordinates of z are zero. Bound RHS via -2(v-F_n).Delta_n+|Delta_n|^2 and the coordinate interval [-eta,eta] for each displacement. Interval arithmetic checks denominators nonzero, moving free coordinates strictly in (0,1), and squared distances to every nonowner strictly larger. Hence any true continuous covering at radius s provides moving contacts satisfying all incidence constraints. The stress inequality proves s^2>=t*, with equality only for the same ordered layout. It applies equally to every dihedral image and reindexing. This is a **strict local optimality** result, not a global proof. The verification at eta=0.005 succeeded; no larger certified neighborhood is claimed.

## 8. Final mathematical implication of successful global localization

If every covering with squared radius <=T lies, after anchor labeling, in one of the symmetry-related eta neighborhoods, then any covering at radius s<R9 would lie there and contradict the local lower bound. Therefore R9 is global. With the finite-improvement theorem, unconditional nonattainment follows. If localization is false because of another equally good topology, analyze it separately; if a genuinely smaller covering exists, revise the candidate. Do not add symmetry constraints to the global theorem.
