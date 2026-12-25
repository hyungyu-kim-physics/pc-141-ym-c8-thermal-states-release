# From an infrared bound to a pair of thermal Wilson states

**PC-141, YM-C8 · formalization of a known implication · RC4**

The [roadmap](https://openrsi.foundation/openrsi-physics/yang-mills/) attributes thermal ordering to [Borgs and Seiler](https://doi.org/10.1007/BF01208780). Its separate request concerns the deduction of two states from an infrared bound. The entry point here is [Wilson.cubic_from_envelope](submission/lean/Window.lean). This note identifies the inputs, the conditional laws in the conclusion and the distinction between two limiting procedures. All symbols below refer to the cubic argument unless explicitly indicated.

## 1. The precise implication

Use unit lattice spacing, three periodic spatial directions with common period $L=n+4$, and periodic time of length eight. A positive link carries an SU(2) element, represented by a unit quaternion. The density relative to product Haar probability is proportional to $\exp(b\sum_p\operatorname{Tr}U_p)$ with one ordinary trace per geometric face. Ordered direction pairs with half-traces in the code give this normalization. Put
$$P_x=\tfrac12\operatorname{Tr}\prod_{t=0}^{7} U_0(t,x),\qquad S=L^{-3}\sum_x P_x,\qquad q=\mathbb E S^2.$$
For a spatial character $\chi$ let $m_\chi=L^{-3}\sum_x\operatorname{Re}\chi(x)\mathbb E[P_xP_0]$. Define
$$D_b=((1+2/b)^8-1)/4,\quad u_\chi=\max_i(1-\operatorname{Re}\chi(e_i)),\quad
w_\chi=L^{-3}\frac L{L-1}E(u_\chi),$$
where $E(u)=(1+1/\sqrt{1-u/2})/(4u)$ for $0<u<3/2$ and $E(u)=1/2$ for $3/2\le u\le2$. The trivial character is omitted in the next two estimates.

**Inputs.** Take $b\ge26$. The following three assertions must each hold eventually as $n\to\infty$.

| Lean input | Required inequality | Written argument |
|---|---|---|
| EnvelopeIR b | $m_\chi\le D_b w_\chi$ for every nontrivial character | [Baseline §§2–3](submission/Baseline.md) and [transfer details](submission/IR-Proof.md) |
| EnvelopeBudget | $\sum_{\chi\ne1}w_\chi\le617/1000$ | Baseline §4 |
| OnSite b | $\mathbb E P_0^2\ge1/4$ | Baseline §2 |

**Outputs.** There exist distinct probability laws $\mu_+,\mu_-$ on the infinite spatial slab. Both obey the Wilson resampling identity below, are invariant under all gauge changes and spatial shifts, and are exchanged by the one-layer temporal center flip. Their loop means obey $\mu_+(P_0)\ge\sqrt{1/8}$ and $\mu_-(P_0)\le-\sqrt{1/8}$. Separately, every weak subsequential limit of the ordinary cubic periodic laws has second moment at least $1/8$ for every nonempty finite spatial average. This is the conjunction CubicConclusion. No assertion of extremality or of exactly two phases is included.

## 2. Why the zero mode survives

[Fourier.lean](submission/lean/Wilson/Fourier.lean) uses translation invariance and character orthogonality to obtain $m_1=q$ and $\sum_\chi m_\chi=\mathbb E P_0^2$. Thus
$$q\ge1/4-(617/1000)D_b\ge1/8.$$
The last step uses $1+2/b\le14/13$ and rational arithmetic. See [envelope_floor](submission/lean/WilsonEnvelope.lean). A bound on gradient-weighted mass alone does not license this subtraction. Low nonzero frequencies can have arbitrarily small weight. [Scope](submission/Scope.md) gives tests of this distinction.

## 3. Selecting the states without a discontinuous sign test

At finite volume the center flip sends $S$ to $-S$. Set $Z_1=\mathbb E|S|$ and tilt the law by $w=(|S|+S)/Z_1$. Since $|S|\le1$, we have $Z_1\ge q\ge1/8$. The tilt integrates to one. Translation invariance and the oddness of $S|S|$ under the flip give
$$\mathbb E[wP_0]=\mathbb E[wS]=q/Z_1\ge\sqrt q,$$
by Cauchy–Schwarz. This is a positive-part tilt. Conditioning on $S>0$ would require a different argument about updates near zero.

Changing a finite set $D$ of links changes $S$ by at most $2|D|/L^3$. The density is 16-Lipschitz in $S$, giving the factor $32|D|/L^3$ in [Strong.torus_error](submission/lean/Wilson/Strong.lean) times its stated bound on the action-compensated test. For fixed local data the error vanishes. Compactness supplies a subsequential tilted limit. Continuous tests pass to the limit with fixed supports embedded on large tori, and measure uniqueness extends the balanced identity to bounded Borel tests. Applying the center flip gives the other state. See [Boost](submission/lean/Wilson/Boost.lean), [Strong.via_q](submission/lean/WilsonEnvelope.lean) and [PairAt](submission/lean/Wilson.lean).

For every finite link set $D$ and bounded Borel $f$, the [local resampling law](submission/lean/Wilson/LocalLaw.lean) uses independent Haar multipliers weighted by the local Wilson action. The result asserts
$$\int\!\left(\int f(V)\,K_D(U,dV)\right)\mu(dU)=\int f(U)\,\mu(dU).$$
The kernel leaves exterior links fixed, so multiplying by exterior indicators gives the conditional version. The nonzero means prove distinctness.

## 4. The ordinary periodic limit

For a fixed nonempty finite spatial set $B$, let $M_B$ average the loops there. Periodic projection allows repetitions. Translation invariance gives $\mathbb E[SM_B]=q$, whence $\mathbb E[M_B^2]-q=\mathbb E[(M_B-S)^2]\ge0$. Only the fixed continuous observable $M_B^2$ passes to a weak limit. These ordinary limits retain center symmetry. The state-selection proof took a different sequence. The block estimate does not imply pointwise convergence of the two-point function. For instance independent uniform signs $X,Y$ give a stationary field $(X+(-1)^{x_1}Y)/2$ with block floor $1/4$ and oscillating covariance. This illustrates a logical distinction outside the Wilson family.

## 5. What remains outside this Lean endpoint

The rectangular pointwise limit and the construction of the analytic inputs are written arguments. No exact transcription of the historical displays is asserted. The alternative cubic_from_integrated uses $b\ge34$, IntegratedIR and OnSite. The shorter from_summed_modes already assumes the zero-mode floor in equivalent form. The unconditional integrated_grid_IR controls a weighted sum. The stronger cut_IR still requires CutLaws and OrbitLaws. None of these routes supplies a continuum mass gap or a critical coupling estimate. See [the expanded type test](audit/Interface.lean) and [reproduction instructions](Verification.md).
