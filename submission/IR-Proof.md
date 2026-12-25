# Wilson Fourier bounds on the eight-layer torus

Research note · YM-C8 · 24 December 2026

**Scope.** Section 1 gives a machine-checked bound on the actual Gibbs integral for every volume. Sections 2–3 explain the formal route to a different, modewise bound under representation hypotheses. Section 4 gives the written arguments for those hypotheses. The last step of connecting the actual integral to both representations remains open in Lean. The baseline note gives context, the geometric estimate and the passage to Gibbs states. All Lean names below are in namespace `Wilson`.

## 1. A uniform weighted estimate with no transfer hypothesis

Use spatial side $L=n+4$, volume $V=L^3$, temporal length 8, the ordinary trace coupling $b>0$ and normalized loop $P_x$. The measure is normalized product Haar tilted by the actual plaquette action. Write
$$
C(x)=\mathbb E_b[P_xP_0],\qquad
m_\chi=V^{-1}\sum_x\Re\chi(x) C(x),\quad
u_i=1-\Re\chi(e_i),\quad u_*=\max_i u_i .
$$
Translation invariance gives $m_\chi=V^{-2}\mathbb E_b|\sum_x\chi(x)P_x|^2\ge0$. Fourier inversion yields
$$\mathbb E_b(P_x-P_{x+y})^2=2\sum_\chi(1-\Re\chi(y))m_\chi.$$
See `Modes`, `Gradient`. For the step $y=e_i$, connect the two temporal paths by spatial links. Quaternion chord distance is bi-invariant. The squared discrepancy in a single square is twice its half-trace deficit. Telescope along the strip, use Cauchy–Schwarz with eight terms and remove the conjugating link by cyclicity. Thus `strip_bound` gives
$$ (P_x-P_{x+e_i})^2\le16\sum_t (1-\operatorname{tr}_{1/2}U_{0i}(x,t)). $$
Write $R=96V-\mathrm{energy}$, the sum of deficits over all ordered distinct directions. Summing over $x$ bounds $2V\sum_\chi u_i m_\chi$ by $16\mathbb E_b R$.

For $r>0$, let $p(r)$ be the probability of $1-\operatorname{tr}_{1/2}g<r$ under Haar measure. On the event that every link is in the cap, each face deficit is at most $16r$ by the chord triangle inequality. The event costs $p(r)^{32V}$. The log partition function is at most the tilted mean of the exponent, by the exponential tangent inequality. Restricting the partition integral to this event gives
$$\mathbb E_b R/V\le 1536r-32\log(p(r))/b.$$
Bin each of four quaternion coordinates by $\lfloor M(1+x_j)\rfloor$ with $M$ a positive integer. Within a bin the squared chord distance is less than $4/M^2$. The translates of the cap around representatives cover the group, so $p(2/M^2)\ge(2M+1)^{-4}$. Adding the three directional bounds proves `integrated_grid_IR`
$$\boxed{\sum_\chi u_*m_\chi\le G(M,b)=24\left(3072/M^2+128\log(2M+1)/b\right).}$$
The corollaries `band_weight` and `grid_tail` bound respectively the mass on $u_*\ge\delta$ by $G/\delta$ and the fraction of modes with $Vu_*m_\chi>\delta$ by $G/\delta$ for $\delta>0$. Taking $M=\lceil\sqrt b\rceil$ gives $O((1+\log b)/b)$ as $b\to\infty$ by inspection. This specialization is written only. The directional uniform limit and fixed-threshold exceptional-density limit are formalized separately in `Weak` and `Fraction`.

**Why the sharp claim needs more.** The constants in this estimate are vacuous at $b=26$. Even arbitrarily small fixed gradient energy can allow a low mode of order one. Take a random stationary field $P_x=\cos(2\pi x_1/L+\Theta)$ with uniform phase. Its masses at the two first frequencies are $1/4$ each. The weighted sum tends to zero while $Vu_*m_\chi\sim\pi^2 L/2$ there. This illustrates the logical gap for stationary fields. It is not a Wilson counterexample. Neither the unweighted baseline `IntegratedIR` nor a vanishing fraction at threshold $D_b\sim4/b$ follows from the estimate.

## 2. The sharp target and its normalization

For all sufficiently large cubes and every nontrivial character the target `EnvelopeIR b` is
$$m_\chi\le \frac{D_b}{V}\frac{L}{L-1} E(u_*),\qquad
D_b=\frac{(1+2/b)^8-1}{4},\qquad
E(u)=\begin{cases}(1+1/\sqrt{1-u/2})/(4u)&0<u<3/2,\\1/2&3/2\le u\le 2.\end{cases}$$
For a maximizing axis $i$ let $G(t)=\sum_{x_i=t}\chi(x-te_i) C(x)$. Its axial Fourier sum has real part $Vm_\chi$. Define $A(t)$ by the same transform with $C(x)$ replaced by $2C(x)-C(x+e_i)-C(x-e_i)$. Then $\Re A(0)=2\Re G(0)-\Re G(1)-\Re G(-1)$. Summing the squares of the real and imaginary plane-wave differences over every slice gives exactly $V\Re A(0)$ in expectation. The sum of squared coefficients is $V$. These are proved in `Project`, `Physical`, `WilsonIR`. The independent inequality `local_IR` bounds $Vu_i m_\chi$ by $\Re A(0)+\tfrac12\sum_{t\ne0}(|A(t)|+\Re A(t))$. Discarding that last term without a sign argument would be invalid.

For a finite symmetric positive semidefinite transfer matrix $T$ and real diagonal $H$, diagonalize $T=U\Lambda U^t$. The formal trace uses $2\operatorname{Tr}(T^t H T^{L-t}H)$ with normalization absorbed in $H$. On expanding and exchanging indices this equals
$$\sum_{a,c}(U^t H U)_{ac}^2(\lambda_a^t\lambda_c^{L-t}+\lambda_c^t\lambda_a^{L-t}).$$
`MatrixIR` uses Mathlib's spectral theorem. `TraceIR` proves nonnegativity of the eigenvalues from the quadratic form and the trace expansion. `Raw` rescales each pair by its larger eigenvalue to power $L$, with separate handling when both vanish. The resulting cyclic profiles $r^t+r^{L-t}$ include $r=0,1$. The discrete recurrence, scalar bound and passage through finite sums and limits are in `Cyclic`, `Ratio`, `Transfer`. This gives the sharp result once $G$ has this limiting representation and $\Re A(0)\le D_b$. No tolerance on the desired Fourier coefficient or bound on the spectral weights is supplied in this route.

## 3. Contact cost and the integral argument

For a real test $h$ supported on a slice, write $X=\sum h_xP_x$, $Y=\sum h_xP_{x+e_i}$, $d^2=\sum h_x^2$. For each nonempty subset $S$ of the eight positions, fix all basis replacements except at the first chosen position. The four remaining coefficients are $\operatorname{tr}_{1/2}(ae_j b')$ for two unit quaternions $a,b'$. Their squares sum to one. The overlap of two such vectors is at most one. Averaging over the other $4^{|S|-1}$ choices gives an upper bound of one on the normalized insertion overlap. The cost for this subset is $4^{|S|-1}(2b)^{-|S|}$. The sum is exactly $D_b$. See `Slots`, `Contact`, `RealLinks`. In the last file the redundant unused basis choices cancel in the average. The neighboring word is transported to the same frame, with the terminal bridge cancelling in the trace.

There are several sufficient hypotheses, not simultaneous requirements.

* In `Direct`, `WilsonJet` asks for positivity of a two-component test integral on the original links. For $p=-\mathrm{id},q=1$ its integrand reduces to the explicit correction minus $(X-Y)^2$. The upper bound on that correction is proved for every configuration. `wilson_envelope` uses this positivity and the cyclic representation.
* In `Bridge`, `JointModel` asks for a common sequence of finite stencils reproducing all continuous tests of $(X,Y)$. The finite estimate and convergence for tests $1$ and $(X-Y)^2$ suffice. `JointLaws` and `SpectralLaws` give `model_IR`.
* In `CutIR`, the slice weight $W$ and normalized probe $H$ must give the full two-probe integral identity. Every finite sample of the slice variables must admit the value and derivative representation in `StencilData`. No sequence of joint quadratures is assumed. The ambient space for each argument is a full box with Haar law. Unused links may be ignored. `GaugeIR` supplies the other input format, a limit of cyclic traces of finite exponential kernels. The maps $z$ and weights $w$ there are general real arrays. Their interpretation as gauge images is a construction given below.

For clarity, `StencilData.expansion` is a substantial assumption. It asks that arbitrary real combinations of value and derivative rows on both sides are realized as limits of finite signed combinations of exponential dot kernels. `ps_exp` proves positivity of the exponential kernel by polynomial approximation. `stencil_ps` handles signed combinations. Taking the limit gives positivity of the joint value and derivative block. Contracting with the return Gram matrix and applying the insertion estimate bounds the weighted squared difference. Positivity as a quadratic form and entrywise nonnegativity have separate roles.

The transfer from finite sums to Haar integration in `positive_integral` uses the following fact. For a symmetric kernel $B$ on a probability space, suppose that $\sum_{j,k}B(x_j,x_k)\ge0$ for all finite lists, including repetitions. Write $D'=\int B(x,x)$ and $I=\iint B(x,y)$. Under the indicated integrability conditions, integrating one variable at a time gives $0\le mD'+m(m-1)I$ for every positive integer $m$. Thus $I\ge0$. In `cut_estimate` apply this to
$$B(s,t)=W(s,t)\left(D_b d^2-(dH(s)-dH(t))^2\right).$$
The finite sums are nonnegative by the stencil estimate. This kernel need not be nonnegative pointwise.

## 4. Written construction of the remaining representations

**This section is outside the kernel proof.** It records which changes of variables, limits and derivatives need a formal implementation. See also Baseline §2.

### Slice factorization

Use the product probability $ds$ on within-slice links and the product gauge Haar probability $da$ on its vertices. These are coordinate marginals of the full unweighted box. Set $J=2b$, $M(s)$ equal to the exponential of half the internal slice action, and $K(s,t)=\exp(Js\cdot t)$ on all real link coordinates of a slice. For $a$ in the slice gauge group, $(at)_{xy}=a_xt_{xy}a_y^{-1}$. Sorting each plaquette by its normal link gives
$$T(s,t)=M(s)M(t)\int K(s,at)\,da
        =M(s)M(t)\iint K(cs,at)\,dc\,da.$$
The second equality uses simultaneous orthogonality and Haar invariance. A cycle of $L$ kernels integrates to the partition function $Z>0$. This identity entails a finite product reindexing and independent integration of the normal links. The double average makes $T$ separately invariant, symmetric and pointwise positive. It is also positive semidefinite on each finite list by averaging the exponential features on each side. All kernels here are continuous on compact spaces.

### Witnesses for CutLaws

Define $T^k$ by iterated kernel composition. For two successive slices one can replace the one-step projected factor by $M(s)K(s,t)M(t)$ under every continuous test of the two loop probes. Indeed, change $t$ to $at$ in its Haar integral. The return kernel, the internal action and the loop probe are invariant under this change. Thus use
$$ W(s,t)=K(s,t)M(s)M(t)T^{L-1}(t,s)/Z.$$
Pull this function back to two full Haar boxes by selecting the appropriate slice in each. Choose $d=\|h\|_2$ and let $H$ be the slice probe with coefficients $h/d$, or zero when $d=0$. The symmetric return factor $W/K$ is pointwise nonnegative. Its finite sample matrices admit real Gram factors. For even return length integrate products of two equal half-path kernels. For odd length put one copy of the positive kernel $T$ between two equal half paths and use its averaged features. This proves positive semidefiniteness, then ordinary finite matrix factorization supplies the vectors $v$.

For the remaining stencil identity use the ambient multilinear polynomial $H$. At a point $s$, take the value at $s$ and approximate $H(J^{-1}\partial_s)$ by replacing each coordinate derivative by a forward difference of step $1/k$ (use $1/(k+1)$ at index $k$). Each monomial uses distinct temporal slots. Expand the finite products into signed evaluations, padding by zeros. The same array of positions works for both rows. Off-group displacements are legitimate in the Euclidean exponential kernel. For a fixed finite sample and any two row multipliers, mixed finite differences converge by the repeated fundamental theorem of calculus on a compact neighborhood. One derivative row on the right produces $H(s)K$, and a left row produces $H(t)K$. The two derivative rows produce
$$ K(s,t)\left[H(s)H(t)+\sum_{\alpha\ne0}
        \frac{\partial^\alpha H(s)\partial^\alpha H(t)}{\alpha!J^{|\alpha|}}\right]. $$
This follows by first acting on the right and applying the product rule on the left. A nonempty derivative can hit only one line, so different lines give no cross terms. For the chosen slots fix the first slot as pivot and enumerate the other basis choices, with the products before and after the pivot forming the two insertion words. This gives exactly the normalized overlaps and charges of §3, with sum of squared coefficients at most one. This is the needed construction of `StencilData.expansion`. The formal algebra bounding an insertion does not by itself establish the derivative identity.

### Witnesses for OrbitLaws without an infinite-dimensional spectral theorem

Use finite partitions of the slice and gauge spaces with mesh tending to zero, representatives $s_i,a_p$ and Haar weights $\rho_i,\eta_p$. In `OrbitGrid` choose $z_{ip}=a_p s_i$ in real coordinates and $w_{ip}=\sqrt{\rho_i}M(s_i)\eta_p$. Then the entry is the two-sided gauge quadrature of $T$ multiplied by $\sqrt{\rho_i\rho_j}$. Use two probes given by the real and imaginary transverse waves divided by the square root of the transverse area. Translation averaging their two correlations yields the real part of $G(t)$. Its imaginary part vanishes by symmetry under axial reversal together with exchange of the two points, or by the symmetric transfer kernel. Explicitly the joint density at separation $t\ne0$ is $T^t(s,r)T^{L-t}(r,s)/Z$ and is invariant under exchanging $s,r$. At $t=0$ the two probes are on the same slice.

To realize their sum in one trace, take two blocks. Extend each $z$ in block $j$ by tags $\sigma e_j\in\mathbb R^2$, $\sigma=\pm1$, and replace its weight by $\sigma w/\sqrt{2(e^J-e^{-J})}$. Opposite blocks have zero tag dot product and their signed sums vanish. Within a block the extra factor sums to one. This uses the signed coefficients allowed by `OrbitGrid`. Take each block's probe divided further by $\sqrt{2Z}$ to account for the factor two in `loopTrace`. Expanding the trace gives a finite quadrature of the cyclic integral. Each slice weight occurs once because the two square roots meet, including at separation zero where the zeroth power is the identity. With $L$ fixed, uniform continuity of the full integrand on a compact product gives convergence at every separation. No approximation uniform in $L$ is needed.

## 5. What remains to certify

A formal proof of the slice reindexing, gauge change of variables, return factorization, mixed differences and trace quadrature above would discharge `CutLaws` and `OrbitLaws`. The alternative `WilsonJet` and `ThermalLaw` remain unproved for the Wilson measure as well. Even after a formal proof of the sharp envelope, a fully closed `PairAt` theorem at $b\ge26$ on this route requires the local second moment and window budget of Baseline §§2 and 4. The rational checker verifies arithmetic, not the entire analytic reduction. No continuum gap, zero-temperature confinement, novelty ranking or priority claim is made.
