# From the thermal Wilson infrared bound to a center pair

PC-141 / YM-C8 • 24 December 2026

The thermal ordering theorem is due to Borgs and Seiler [1]. We address the roadmap's request [2] for a written and formal deduction from infrared estimates. The analytic argument below is self-contained up to standard integration, compactness and spectral facts. The Lean statement has explicit analytic inputs. See §6 for its exact scope. No priority claim for the analytic constants is intended.

## Summary of the implication

At fixed temporal extent eight, the argument separates three estimates from the passage to infinite volume. Reflection across two time slices gives the local second moment. A spatial transfer operator gives a bound for each nonzero spatial Fourier mode. A geometric sum controls the total cost of these modes. The remaining zero mode makes a positive-part tilt effective, and a fixed local update changes this tilt by a vanishing amount. Two weak limits then satisfy the Wilson conditional laws.

## 1. Statement and normalization

On periodic spatial boxes of side lengths $L_i\ge4$ with eight time slices take independent Haar probability on positive SU(2) links, inverse on reversal, weighted by $\exp(b\sum_p\mathrm{Tr}\,U_p)$ and normalized. Each face occurs once. Put $P_x=\tfrac12\mathrm{Tr}\prod_{t=0}^7U_0(t,x)$, $S=V^{-1}\sum_xP_x$, $q=\mathbb ES^2$ and $D=((1+2/b)^8-1)/4$. Here $b>0$ is the coefficient of ordinary trace, as in YM-A1. A coefficient on half-trace is $2b$. Wilson/Lattice.lean uses ordered direction pairs with a zero diagonal and half-traces, so each face contributes exactly its ordinary trace. Wilson/Rep.lean identifies the unit quaternion model with SU(2).

**Claim.** For every cubic side $L\ge660$,
$$q\ge Q_b=1/4-(617/1000)D.$$
Every local limit of periodic boxes with $\min_i L_i\to\infty$ has $\lim_{|x|\to\infty}\mathbb E P_0P_x\ge 1/4-0.616267D$. For $b\ge26$ there exist two translation-invariant (spatial) and gauge-invariant Wilson Gibbs states exchanged by the temporal center flip, with signed one-point functions at least $\sqrt{1/8}$. The written construction also works with $\sqrt{Q_b}$ whenever $Q_b>0$, in particular at $b=16$. No uniform finite rectangular zero-mode estimate, purity or critical point is asserted.

## 2. Physical inputs to the formal deduction

The ungauged Haar measure and action are invariant under gauge changes and spatial translations. Flipping every temporal link in one layer leaves the faces unchanged and negates the loops. For the on-site estimate, split at time slices 0 and 4 and condition on all spatial links there. The two halves are independent and, on orienting both paths from 0 to 4, identically distributed by time reflection. With $A,B$ their line transports, $4P_0^2=1+\mathrm{Tr}(\mathrm{Ad}_A\mathrm{Ad}_B^*)$ by the SU(2) character identity. The conditional expectation of the last trace is a squared Hilbert–Schmidt norm. Thus $\mathbb EP_0^2\ge1/4$.

Slice perpendicular to a spatial axis of period $L$. Let $s,t$ list the positive within-slice links in real unit quaternion coordinates. Let $M$ multiply by the exponential of half the within-slice action, and $\Pi$ average over vertex gauges on a slice. A crossing face with normal links $a_x,a_y$ contributes $2b\,s_{xy}\cdot(a_x t_{xy}a_y^{-1})$ to the exponent. Integrating all normal links therefore yields $T=MKM\Pi$ with $K(s,t)=\exp(Js\cdot t)$, $J=2b$. Normalized Haar gives an orthogonal projector. $M$ is invariant, and the simultaneous gauge action is orthogonal on each coordinate block, so $K,M$ commute with $\Pi$. In particular $T$ is positive semidefinite by the exponential tensor expansion of $K$, and also has a strictly positive continuous kernel. These two facts have different uses below. The bounded kernels are Hilbert–Schmidt on probability space, so cyclic products of length at least two are trace class.

For real transverse coefficients set $H(s)=\sum_x h_xP_x(s)$. Write $Z=\mathrm{Tr}(T^L)$ and $G_h(j)=\mathrm{Tr}(T^{L-j}H T^j H)/Z$. We need the estimate
$$2(G_h(0)-G_h(1))\le D\sum_x h_x^2.\tag{1}$$
Extend $H$ by its multilinear polynomial to all ambient coordinates. Put $\phi(s)=\bigoplus_{n\ge0}J^{n/2}s^{\otimes n}/\sqrt{n!}$, and $R_s=(H(J^{-1}\partial_s)-H(s))\phi(s)$. Differentiation through any fixed order converges locally in Hilbert norm by the factorial denominator. The kernel $\mathcal R(s,t)=\langle R_s,R_t\rangle$ is positive semidefinite. Since $H(J^{-1}\partial_t)K=H(s)K$, the mixed derivative expands by Leibniz to $K(H(s)H(t)+B)$ with
$$B=\sum_{|\alpha|>0}\frac{\partial^\alpha H(s)\partial^\alpha H(t)}{\alpha!J^{|\alpha|}}.$$
The two cross terms give $-K(H(s)^2+H(t)^2)$ and the multiplication term adds $KH(s)H(t)$. Hence $\mathcal R=K[B-(H(s)-H(t))^2]$.

For a nonempty derivative support one temporal line is selected, at most once per slot. For any fixed $k$ slots the sum of squared derivatives over the four basis coordinates per slot is $4^{k-1}$ for the bare loop. Fix all choices but one. The remaining functional is the real part of $avb$ with unit quaternions on its sides, of norm one. Thus Cauchy–Schwarz bounds $|B|$ by $\sum_xh_x^2\sum_{k=1}^8\binom8k4^{k-1}J^{-k}=D\sum_xh_x^2$.

Now $\mathrm{Tr}(M\mathcal R M T^{L-1})\ge0$ by positivity of the two factors. Its integral uses the positive weight $M(s)K(s,t)M(t)T^{L-1}(t,s)$. This weight integrates to $Z$ since $\Pi T^{L-1}=T^{L-1}$. For example, let $A=MKM$. The mixed integral is $\mathrm{Tr}(HAHT^{L-1})$. Inserting $\Pi$ immediately before $T^{L-1}$ and moving it past the adjacent $H$ gives $\mathrm{Tr}(HTHT^{L-1})$. The same projector can be inserted after $MKM$ in each of the three squared-difference terms since $H$ commutes with $\Pi$. Their normalized integral is precisely the left of (1). This proves (1) without assuming that projection preserves arbitrary pointwise inequalities or that the derivative kernel commutes with gauges.

## 3. Positive transfer pairs

For $p=2\pi k/L$ nonzero modulo $2\pi$, set $u=1-\cos p$. In the transfer eigenbasis, equal eigenvalues give constants. Each unordered distinct pair contributes a nonnegative multiple of $g(j)=r^j+r^{L-j}$ where $0\le r<1$ is the smaller eigenvalue divided by the larger. The coefficient is the squared matrix element times the larger eigenvalue to power $L$ divided by $Z$. Use $0^0=1$. The endpoint sum is finite by boundedness of $H$ and the trace of $T^L$, and bounds every interior sum by convexity. Direct summation gives
$$\widehat g(p)=\frac{(1-r^2)(1-r^L)}{(1-r)^2+2ru},\qquad
g(0)-g(1)=(1-r)(1-r^{L-1}).$$
The ratio of the transform to twice this difference is at most $L/(L-1)$ times
$$\frac{1+r}{2((1-r)^2+2ru)}\le E(u)=
\begin{cases}
(1+1/\sqrt{1-u/2})/(4u),&0<u<3/2,\\
1/2,&3/2\le u\le2 .
\end{cases}\tag{2}$$
The period factor follows by comparing the means of the first $L$ and first $L-1$ powers of $r$. For (2) minimize $y+v^2/y-v^2$ on $1\le y<2$ where $y=1+r,\ v=\sqrt{4-2u}$. The minimum occurs at $\max(1,v)$, including $v=0$. Thus $E$ is nonincreasing as the supremum of nonincreasing functions. In particular $E(u)\le 1/u$ by its formula.

For full momentum $p$ choose an axis attaining $u_*=\max_i(1-\cos p_i)>0$. Apply (1) and (2) to real and imaginary parts of the transverse plane wave divided by the square root of transverse volume. Their squared norms sum to one. Summing their correlations produces the transverse cosine transform by translation invariance, equal to the transverse Fourier transform by reflection. Consequently the unnormalized transform of $G(x)=\mathbb EP_0P_x$ satisfies
$$0\le\widehat G(p)\le D\,\frac{L_{\min}}{L_{\min}-1} E(u_*).\tag{3}$$
Nonnegativity follows independently from the squared Fourier amplitude. In Wilson/Fourier.lean the mass is $\widehat G(p)/V$ with the real part of a character. This accounts for the inverse cardinality in the new window.

## 4. An explicit finite-volume handoff

For uniform momentum on the continuum torus $t=\max_i|p_i|/\pi$ has density $3t^2$. Put $f(t)=3t^2 E(1-\cos\pi t)$ and $I=\int_0^1 f$. On $0<t<2/3$, with $x=\pi t/2$,
$$f(t)=\frac{3}{2\pi^2}(x/\sin x)^2(1+\sec x).$$
It increases and is convex since $(\log(x/\sin x))''=\csc^2x-1/x^2\ge0$ and $1+\sec x$ is positive increasing convex. The two positive increasing convex factors have convex product. At zero $f(0)=3/\pi^2$. At $2/3$ value and first derivative match $3t^2/2$ since the low branch of $E$ has zero derivative there. Thus the function is convex throughout and $f'(1)=3$.

The exact certificate in arithmetic/certificate.py integrates the quadratic tail as $19/54$ and uses 512 upper trapezoids on $[0,2/3]$. It brackets $\pi$ by the alternating arctangent sums at $1/2,1/3$ using their angle addition. On the interior it uses lower Taylor bounds on sine and cosine at the lower and upper angle endpoints respectively. Each node is rounded upward at precision $10^{-15}$. The resulting bound is
$$I\le532453450323116689/864000000000000000<0.616267.$$

Here is a finite-size improvement to the eventual handoff. For $h=2/L$ the centered max-norm shells have $24j^2+2$ points at $1\le j\le\lfloor L/2\rfloor$, except for $3L^2-3L+1$ at the even endpoint. A star halves the even endpoint only. Thus the cubic average $A_L=V^{-1}\sum_{p\ne0}E(u_*)$ is
$$h\sum_j^* f(jh)+\frac{2}{L^3}\sum_j^* E(1-\cos(2\pi j/L))
-{\bf1}_{2\mid L}\frac{3}{2L^2}.$$
The full cells of the first sum are bounded by their integrals by midpoint convexity. The missing first half cell contributes at least $3/(\pi^2L)$. The even final half cell overcharges by at most $f'(1)h^2/8=3/(2L^2)$, exactly covered by the subtraction. The second sum including its prefactor is bounded by $(L^2-1)/(6L^3)$ using $E(u)\le1/u$ and $\sum_{j=1}^{L-1}\csc^2(\pi j/L)=(L^2-1)/3$. The last identity follows by twice differentiating the log of the product formula for $\sin(Lx)$ and taking the finite part at zero. Therefore
$$\frac{L}{L-1}A_L\le\frac{LI-3/\pi^2+1/6}{L-1}\le617/1000\qquad(L\ge660).$$
The cleared slack at 660 exceeds $1/500$ by exact rational arithmetic and grows with $L$. This proves the written geometric hypothesis for every $n\ge656$ where $L=n+4$. Summing (3) and using the on-site estimate proves the claimed cubic bound.

## 5. Limits and selection

For arbitrary growing periods put masses $\widehat G(p)/V$ on the momentum torus. Their total is at most one. Along any local limit the Fourier coefficients converge, determining the limiting measure by trigonometric approximation. Test (3) against continuous nonnegative functions supported off zero. Riemann sums give domination there by $DE(u_*)$ times normalized Haar measure. This density bound is integrable by §4, so the limiting measure is absolutely continuous away from a possible atom at zero. The atom is at least $1/4-DI$. Riemann–Lebesgue gives the claimed plateau. This step avoids exchanging singular Riemann sums on thin rectangles with the thermodynamic limit.

For existence use cubes. At $b\ge26$, $Q_b\ge81694945661/652584576800>1/8$ by monotonicity. Tilt by $S_+/\mathbb E S_+$ and its center image. By stationarity and center symmetry the signed means are $q/\mathbb E|S|\ge\sqrt q$. Both tilted laws preserve spatial translations and gauge invariance. The denominator is $\mathbb E|S|/2\ge q/2$. For any finite updated link set meeting $k$ temporal lines the variation of the numerator is at most $2k/V$. Conditional on the exterior, the covariance of the tilt with a bounded test therefore has absolute value at most $4k\|g\|_\infty/(Vq)$. This bounds the finite Gibbs defect. Periodically extend and take a weak subsequence on the compact product space. A fixed finite neighborhood embeds for large cubes, and its normalized Wilson conditional kernel maps continuous cylinder tests to continuous cylinder tests. In this passage the finite update is applied to the torus variables. For each fixed cylinder one first takes the side length large enough that its support, the updated set and every incident face project injectively together. The periodic extension is used only to evaluate those tests. Thus the limit satisfies the update identity, extended to all bounded Borel tests by measure uniqueness. Properness gives the usual conditional version by multiplication with exterior tests. The flip and symmetries commute with passage to the limit. The construction applies for any fixed $Q_b>0$.

## 6. Scope of the baseline Lean result (see IR-Proof.md for extensions)

The following names are in the namespace `Wilson`. Paths are relative to `lean/`.

| Input or conclusion | Mathematical meaning | Source |
|---|---|---|
| `OnSite b` | Eventual local second moment at least $1/4$ | `Wilson/Infrared.lean` |
| `PairInput b` | Finite positive transfer lists to arbitrary tolerance, including $1/V$ | `WilsonPairs.lean` |
| `EnvelopeIR b` | Inequality (3) for each nontrivial character, divided by $V$ | `WilsonEnvelope.lean` |
| `EnvelopeBudget` | Eventual cubic sum of window weights at most $617/1000$ | `WilsonEnvelope.lean` |
| `PairAt b` | Two distinct invariant probability laws related by the center flip, with the specified means and finite-set conditional identities | `Wilson.lean` |

In particular the main route is

```lean
theorem from_pairs {b : ℝ} (hb : 26 ≤ b) (hp : PairInput b)
    (ha : EnvelopeBudget) (ho : OnSite b) : PairAt b
```

This is a signature excerpt. For $n$ in the code the spatial period is $n+4$. In the weak-limit argument the formalization first proves a local change-of-variables identity after cancelling the local Boltzmann weight. Haar averaging recovers the normalized resampling kernel. Section 5 gives the equivalent direct conditional argument.

WilsonEnvelope.lean proves the scalar optimization, sums the conditional Fourier bounds and uses the concrete thermodynamic construction of Wilson.Strong. For `from_envelope_IR` the formal assumptions are precisely EnvelopeIR, EnvelopeBudget and OnSite, with $26\le b$. These are eventual statements on cubes, established in writing above. The analytic identification of characters, (1), the transfer decomposition, geometric certificate, rectangular plateau and the extension to $b=16$ are outside this formal proof. The original from_integrated_IR and from_pointwise_IR remain at 34. No renaming of a stronger physical premise as an axiom is used.

## References and comparison

1. C. Borgs and E. Seiler, [Communications in Mathematical Physics 91, 329–380 (1983)](https://doi.org/10.1007/BF01208780), §§II and III.2, Lemma III.6, Corollary III.7 and (III.59)–(III.60). The [accessible OCR](https://www.academia.edu/61871779/Lattice_Yang_Mills_theory_at_nonzero_temperature_and_the_confinement_problem) supports the transfer and multi-layer infrared context but loses symbols in those displays. No numerical constant is transcribed from them. The known result and the idea of a spatial transfer bound predate this work. The differentiated feature proof, eigenpair envelope and finite handoff are presented with their own derivations. No ranking against the published threshold is asserted.
2. [OpenRSI-Physics roadmap](https://github.com/OpenRSI-Foundation/openrsi-physics/blob/cc2171037ab3355fc13c8aa69ecf0cc3e238b1e2/data/yangmills.json), YM-A1 and YM-C8, inspected 24 December 2026 KST. The contribution requested for the solved block is the IR-to-state deduction. The temperature extent is fixed throughout.

## Appendix. The finite approximation interface Wilson.from_pairs

An alternative handoff starts before the envelope optimization. For each nontrivial character of the periodic cube choose a maximizing axis as in §3. The associated frequency $u$ is positive since the three unit vectors generate the spatial torus. For each of the two real transverse tests, retain a finite set of unordered distinct transfer pairs $(s,t)$, $s>t\ge0$, and set
$$r=t/s,\qquad
 w= \frac{s^L}{VZ}|\langle e_s,H e_t\rangle|^2\,2(1-r)(1-r^{L-1}).$$
Indices range over eigenvectors including multiplicities. The union of the two lists has total weight at most $D/V$ by (1). The sum of weights times the exact ratio in §3 increases to the Fourier mass, by absolute convergence there and positivity of the transformed summands. Consequently each tolerance $\epsilon>0$ permits a finite list whose sum is at least that mass minus $\epsilon$. This is precisely PairInput, allowing a distinct list at each frequency and tolerance. No common rank bound is assumed.

WilsonPeriod.lean proves the cyclic factor inequality by induction. For $n=L-1$, the slack $(n+1)(1-r^n)-n(1-r^{n+1})$ starts at zero and increases by $(n+1)r^n(1-r)^2$. WilsonPairs.lean uses the resulting cyclic_pair bound and the finite-list inequality at half the putative excess to prove EnvelopeIR. The analytic existence of the lists and both estimates EnvelopeBudget and OnSite remain written inputs to from_pairs. The formal conclusion includes both Gibbs laws and their exchange, invariances, order and distinctness.
