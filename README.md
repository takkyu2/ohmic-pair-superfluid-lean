# Pair Superfluidity against Static Repulsion in a Difference-Density Ohmic Bath

Consider two identical bosonic species hopping **one particle at a time** (zero bare pair hopping) on a finite graph or periodic lattice, coupled locally to independent Ohmic harmonic-oscillator baths through the sitewise difference density $s_x = n_{x\uparrow} - n_{x\downarrow}$ (or, in the counterflow sector, the sum density $n_{x\uparrow} + n_{x\downarrow}$). Writing $\rho(d\omega) = J(d\omega) / (\pi \omega)$ for the bath reorganization measure of total mass $c = \int \rho(d\omega)$ (with $`\rho(d\omega) = 2\alpha_- e^{-\omega/\omega_c} \mathbf{1}_{\omega > 0}\,d\omega`$ and $`c = 2\alpha_- \omega_c`$ for the exponential Ohmic law), the local bath Hamiltonian with its standard Caldeira–Leggett compensating counterterm takes the form

$$
H_{B,x} + s_x X_x + c s_x^2 + U_{\mathrm{ad}} n_{x\uparrow} n_{x\downarrow} + V_{\uparrow}(n_{x\uparrow}) + V_{\downarrow}(n_{x\downarrow}).
$$

Completing the square in the oscillators leaves a static bath-relaxed interspecies contact interaction $U_{\mathrm{ad}} n_{x\uparrow} n_{x\downarrow}$, whereas expanding the compensating counterterm $c (n_{x\uparrow} - n_{x\downarrow})^2$ reveals the instantaneous bare interspecies coefficient

$$
U_{\mathrm{bare}} = U_{\mathrm{ad}} - 2c = U_{\mathrm{ad}} - 4\alpha_- \omega_c.
$$

This standalone Lean 4.36.0 / Mathlib v4.36.0 formalization proves that even when the bath-relaxed interspecies contact energy is **strictly repulsive** ($U_{\mathrm{ad}} > 0$, lying in the retarded window $U_{\mathrm{bare}} < 0 < U_{\mathrm{ad}}$) and bare pair hopping is identically zero, single-particle hopping and a difference-density Ohmic bath alone produce four complete layers of rigorous results across three distinct, explicitly separated microscopic ensembles:

**1. Driven harmonic-oscillator trace and continuum influence functional.**
For any bounded measurable drive $r : [0, 1] \to \mathbb{R}$ and $a = \beta\omega > 0$, the number-basis evolution ODE admits a unique bounded-column solution whose diagonal sum equals $\exp(-(a/2)\,\mathrm{action}(a, r)) / (1 - e^{-a})$ with weighted nuclear summability at every $t \in (0, 1]$. Integrating $\log\bigl[(1 - e^{-\beta\omega}) \sum_{n=0}^\infty A_\omega(1)_{n,n}\bigr]$ over any finite positive-frequency measure $\rho$ yields the exact retarded two-time influence weight

$$
-\frac{\beta}{2} \int \rho(d\omega) \int_0^1 \int_0^1 K_{\beta\omega}(x, y)\,\bigl[s(x) - s(y)\bigr]^2\,dx\,dy,
\qquad
K_a(x, y) = \frac{a\bigl[e^{-a\lvert x - y \rvert} + e^{-a(1 - \lvert x - y \rvert)}\bigr]}{2(1 - e^{-a})},
$$

which vanishes identically on static histories and requires no trace over infinitely many free oscillators.

**2. Finite-graph winding Gram positivity, strict superfluid drag, and common-bath particle–hole counterwinding.**
On an arbitrary finite graph with local occupation cap $M$, equal particle number $N$ per species, real (possibly signed) hopping $t_{ij}$, integer cut increments $a_{ij}$, and finite sitewise reorganization measures $\rho_j$:

* Reachability of a winding number $w \in \mathbb{Z}$ (positive total variation of the winding sector) is independent of $\beta > 0$ and the diagonal potential $U$, and is equivalent to the existence of a legal closed finite hop word with total increment $w$.
* For a differential bath at $U_{\mathrm{ad}} \le 0$, every finite principal winding submatrix $K_S$ is positive semidefinite ($\det K_S \ge 0$); when every site is bath-active ($\rho_j(\mathbb{R}) > 0$), $K_S \succ 0 \iff \det K_S > 0 \iff \forall w \in S,\thinspace w\text{ is reachable}$.
* For real symmetric hopping ($t_{ji} = t_{ij}$), antisymmetric cut increments ($a_{ji} = -a_{ij}$), and $N \le M \lvert V \rvert$, the twisted partition function $Z(\theta, \varphi)$ is real and **strictly positive at all angles** $(\theta, \varphi) \in \mathbb{R}^2$ for both differential and common baths and arbitrary real $U_{\mathrm{ad}}$, bounded below by an explicit static partition sum. In the differential Gram regime ($U_{\mathrm{ad}} \le 0$), $F(\theta, -\theta) + F(-\varphi, \varphi) \le 2 F(\theta, \varphi)$, $Z(\theta, \varphi)^2 \le Z(\theta, -\theta) Z(-\varphi, \varphi)$, and the Andreev–Bashkin superfluid drag $\Upsilon_{\uparrow\downarrow} = -(\ell^2 / (\beta V))\,\partial_\varphi \partial_\theta \log Z(0, 0)$ is nonnegative and **strictly positive** whenever all sites are active and a nonzero winding is reachable. At fixed finite volume and temperature, strict positive drag persists into a right neighborhood $U_{\mathrm{ad}} \in (0, u_*)$ of positive relaxed repulsion.
* For a **common bath** ($n_\uparrow + n_\downarrow$) at species-wise hard-core half filling ($M = 1$, $\lvert V \rvert = 2N$) with $U_{\mathrm{ad}} \ge 0$ and complementary diagonal potentials $W(1 - n) = U(n) + c_0$ on the $N$-particle sector (**no bipartiteness required**), particle–hole conjugation of one species gives

$$
M^{\mathrm{com}}_{w, -v}(U_{\mathrm{ad}}) = e^{-\beta(U_{\mathrm{ad}} N + c_0)} M^{\mathrm{diff}}_{w, v}(-U_{\mathrm{ad}}),
$$

making the counterwinding matrix positive semidefinite (and positive definite iff reachable when active) and reversing the drag sign ($\Upsilon_{\uparrow\downarrow}^{\mathrm{com}} = -\Upsilon_{\uparrow\downarrow}^{\mathrm{diff}} \le 0$, strictly negative when active and a nonzero winding is reachable).
* Finite-temperature partition sums satisfy $Z_1(N)^2 \le Z_2(N, N; U_{\mathrm{ad}} = 0)$ (strict when active and moving), whereas $Z_2(N, P; U_{\mathrm{ad}}) \le Z_1(N) Z_1(P)$ whenever $t_{ij} \ge 0$ and $U_{\mathrm{ad}} \ge 2 \rho_j(\mathbb{R})$ at every site ($U_{\mathrm{bare}} \ge 0$).

**3. Exact continuum-bath two-particle binding, finite-hopping certificates, and uniform canonical hard-core pairing.**
In the zero-temperature real symmetric bosonic Fock representation (no infrared cutoff and no ground-state eigenvector assumption), finite real coherent superpositions are dense in the full symmetric form norm and define self-adjoint real Friedrichs Hamiltonians whose spectral bottoms equal the coherent Rayleigh infima. For arbitrary real symmetric hopping $J$ and a general finite reservoir, reflection positivity yields $\Delta(0) \ge 0$ and unit-Lipschitz monotonicity $\Delta(u) - (v - u) \le \Delta(v) \le \Delta(u)$ ($0 \le u \le v$), while nonnegative off-diagonal $J$ and nonnegative separate local sources with $2 \int r_i r_j\,d\mu \le u \delta_{ij}$ ($U_{\mathrm{bare}} \ge 0$) enforce $\Delta(u) \le 0$.

For unit-cutoff Ohmic baths ($\omega_c = 1$) with $p = 2\alpha_- > 1$, second-order pair scale $A = t^2 / (2p - 1)$, and $U_{\mathrm{ad}} = u A$ ($u \ge 0$ fixed):

* Uniformly over all finite simple $z$-regular graphs with $\lvert V \rvert \ge 2$, as $t \downarrow 0$,

$$
\frac{\Delta(u A)}{A} \to \max(2z - u, 0),
$$

and for every state in the closed form domain within $d A$ of the spectral bottom, the pair contact probability tends to $1$ for $u < 2z$ and to $0$ for $u > 2z$. On square tori ($z = 4$, $L \ge 3$), explicit Laplace inverse-moment bounds yield non-asymptotic finite-hopping rational certificates $\Delta / A \ge 2.02598$ at $(p, t, u) = (2, 10^{-5}, 4)$ and $\Delta / A \ge 1.50705$ at $(4, 10^{-3}, 2)$.
* In the separate **canonical species-wise hard-core model** on periodic square tori $L \ge 3$ with arbitrary populations $0 \le N_\uparrow, N_\downarrow \le L^2$ ($m = N_\uparrow + N_\downarrow$), the per-particle ground-state energy matches the charge-projected effective operator $u D - \sum_s \Pi_s B^2 \Pi_s$ uniformly in $L$ and $(N_\uparrow, N_\downarrow)$:

$$
\bigl\lvert E - A \lambda_{\min}\bigl(u D - \textstyle\sum_s \Pi_s B^2 \Pi_s\bigr) \bigr\rvert \le \varepsilon A m.
$$

For balanced populations $N_\uparrow = N_\downarrow = k$ ($1 \le k \le L^2$), every state in the closed form domain with excess energy $o(A k)$ obeys the following asymptotic contact bounds:

| Parameter window | Lattice and filling | Asymptotic pair fraction $\langle D \rangle / k$ |
| --- | --- | --- |
| $0 \le u < 8$ | $L \ge 3$, $1 \le k \le L^2$ | $\ge 1 - \dfrac{16(k - 1)}{(L^2 - 1)(8 - u)} - \varepsilon$ |
| $0 \le u < 4$ | Even $L \ge 4$, separate $1/4$ filling $k = L^2 / 4$ | $\ge \dfrac{4 - u}{8 - u} - \varepsilon$ |
| $0 \le u < \sqrt{10} - 3$ | Even $L \ge 4$, all $1 \le k \le L^2$ | $\in [1 - \varepsilon, 1]$ (unit pair saturation) |
| $u > 8$ | Even $L \ge 4$, $1 \le 2k \le L^2$ | $\in [0, \varepsilon]$ (pair dissociation) |

**4. Grand canonical 3D pair ODLRO, 2D algebraic pair superfluidity, and high-temperature disorder in a single fixed model.**
In a grand canonical finite-cap single-well model on $d$-dimensional periodic tori ($d \in \lbrace 2, 3 \rbrace$, side $L = n + 4 \ge 4$) with local occupation cap $\nu \ge \nu_0 \ge 2$ per species, relaxed on-site potential $\gamma[(\nu - 1 - i)^2 + (\nu - 1 - j)^2] + U_{\mathrm{ad}} i j$ (unique integer minimum at $(\nu - 1, \nu - 1)$ and $0 < U_{\mathrm{ad}} \nu^2 < \gamma$), single-particle hopping $h = H / \nu$, and zero bare pair hopping, there exist common inverse-temperature thresholds $0 < T_0 < 1 < B$ and constants $a > 499/1000$, $0 < \eta < 1/2048$, $r > 0$, $b_0 > 133/100$, and $C_1 > 0$ such that for every cap $\nu \ge \nu_0$ and every $0 < U_{\mathrm{ad}} \nu^2 \le U_* \nu_0^2$ (satisfying $U_{\mathrm{bare}} = U_{\mathrm{ad}} - 4\alpha_- \omega_c < 0 < U_{\mathrm{ad}}$), holding this Hamiltonian **fixed** while varying $\beta$ and $L \ge 4$:

* Throughout the **low-temperature window** $1 \le \beta \le B$, writing $d_x = b_{x\uparrow} b_{x\downarrow}$, $G_2(x, y) = \nu^{-2} \langle d_x^\dagger d_y \rangle$, $G_{1,\sigma}(x, y) = \nu^{-1} \langle b_{x\sigma}^\dagger b_{y\sigma} \rangle$ ($x \ne y$), $R$ for periodic $\ell^\infty$ distance, $D_1$ for periodic $\ell^1$ distance, and $\beta \Upsilon_{\pm, L} = L^{2-d} \langle W_\pm^2 \rangle$ ($W_\pm = W_\uparrow \pm W_\downarrow$) for the exact finite-box Peierls curvatures:
  * **3D pair ODLRO:** $G_2(x, y) \ge 1/2$ for all $x \ne y$, with off-diagonal mean at least $(L^3 - 1) / (2 L^3)$.
  * **2D algebraic pair order:** $a (1 + R)^{-\eta} \le G_2(x, y) \le (1 + R)^{-r}$ for all $x \ne y$; the off-diagonal row sum diverges ($\ge a(L^2 - 1) L^{-\eta} \to \infty$) while its volume average vanishes along arbitrary basepoint sequences.
  * **Both dimensions:** single-particle correlations decay exponentially ($0 \le G_{1,\sigma}(x, y) \le 2^{-D_1}$), the common stiffness stays uniformly positive ($b_0 \le \beta \Upsilon_{+, L} \le C_1$ with $b_0 > 133/100$), and the counterflow stiffness vanishes ($\Pr(W_- \ne 0) \le P_L = L^d 2^{-(L-1)}$ and $0 \le \beta \Upsilon_{-, L} \le C_1 \min(1, \sqrt{P_L}) \to 0$).
* Throughout the **high-temperature window** $0 < \beta \le T_0$ for the **same fixed Hamiltonian**, both pair and single-particle correlations obey $0 \le G_2(x, y), G_{1,\sigma}(x, y) \le 4 \cdot 2^{-D_1}$, off-diagonal pair row sums stay bounded ($\le 36$ in 2D, $\le 108$ in 3D), and both stiffnesses vanish as $L \to \infty$ ($\le 2 L^{2 + 2d} 2^{-(L-1)}$).

[Independent specification](Challenge.lean) · [Proofs](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Module guide](docs/Modules.md) ·
[Verification](docs/Verification.md) · [Metadata](formalization.yaml) ·
[Citation](CITATION.cff)

## Verified theorems

[comparator.json](comparator.json) specifies twenty-eight comparison targets in
the `Ohmic.Results` namespace checked by Lake Comparator.
[Challenge.lean](Challenge.lean) (999 physical lines, 60,251 bytes) imports
only `Mathlib` and states the 28 targets independently using one `by sorry`
placeholder per public statement while all 500 model declarations are complete
and sorry-free. [Solution.lean](Solution.lean) proves all 28 targets from
[`Ohmic/`](Ohmic/) and [`QXY/`](QXY/) without importing `Challenge.lean`,
contains zero `sorry` placeholders, and depends solely on Lean's three standard
axioms (`propext`, `Classical.choice`, and `Quot.sound`).

### Driven oscillator trace and continuum influence functional

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`oscillator`](Challenge.lean#L704) | Existence and uniqueness of bounded number-basis evolution for any bounded measurable drive $r$ and $a > 0$, exact diagonal sum $\exp(-(a/2)\,\mathrm{action}(a,r)) / (1 - e^{-a})$, and weighted nuclear summability on $(0, 1]$. | [Solution](Solution.lean#L36) |
| [`continuum`](Challenge.lean#L710) | Almost-everywhere positivity of `Bath.ohmic`, existence of mode evolutions, integrability of `logRatio`, and exact equality with the continuum two-time retarded action for any finite positive-frequency measure $\rho$. | [Solution](Solution.lean#L45) |
| [`oscillator_weight`](Challenge.lean#L716) | Sitewise oscillator-mode realization of the two-species worldline `influence` functional for both differential (`false`) and common (`true`) baths. | [Solution](Solution.lean#L52) |

### Finite-graph winding Gram positivity, drag, counterwinding, and thermal binding

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`paths_criterion`](Challenge.lean#L733) | Clock-free combinatorial characterization of `reachable` and `moving` via finite legal closed words, independent of $\beta > 0$ and diagonal potential $U$; explicit filling criterion for symmetric hopping. | [Solution](Solution.lean#L70) |
| [`differential`](Challenge.lean#L742) | Differential bath at $U_{\mathrm{ad}} \le 0$ with signed real hopping and local cap $M$: PSD principal winding submatrices, Cauchy–Schwarz $K_{w,v}^2 \le K_{w,w} K_{v,v}$, and exact PD / positive-determinant equivalence with reachability when every site is bath-active. | [Solution](Solution.lean#L80) |
| [`twisted_trace`](Challenge.lean#L748) | Finite winding moments through order $(2, 2)$ and exact equality of the complex exponential Fourier series with the real cosine sum $Z(K, \theta, \varphi)$ under symmetric $t$ and antisymmetric $a$ for both baths. | [Solution](Solution.lean#L89) |
| [`all_twists`](Challenge.lean#L755) | Mixed log-derivative formula at zero twist, strict positivity $Z(K, \theta, \varphi) > 0$ at all angles for both baths and arbitrary real $U_{\mathrm{ad}}$ ($N \le M \lvert V \rvert$), and explicit twist-independent static lower bound. | [Solution](Solution.lean#L97) |
| [`winding_response`](Challenge.lean#L766) | Differential-bath free-energy and partition Cauchy–Schwarz inequalities, exact drag formula, nonnegativity of drag, and strict inequality $F(\theta, -\theta) < F(\theta, \theta)$ and $\mathrm{drag} > 0$ under active bath and reachable winding. | [Solution](Solution.lean#L118) |
| [`small_repulsion`](Challenge.lean#L782) | Persistence of $Z(0, 0) > 0$ and strictly positive drag into a right neighborhood $U_{\mathrm{ad}} \in (0, u_*)$ at fixed finite volume and temperature under active bath and a reachable nonzero winding. | [Solution](Solution.lean#L140) |
| [`counterwinding`](Challenge.lean#L787) | Common bath at hard-core half filling ($M = 1$, $\lvert V \rvert = 2N$, $U_{\mathrm{ad}} \ge 0$) with particle–hole symmetric potential $W(\bar{m}) = W(m)$: exact identity $K_{w,-v} = e^{-\beta u N} H_{w,v}$, PSD/PD counterwinding sections, and nonpositive (strictly negative) drag without bipartiteness. | [Solution](Solution.lean#L146) |
| [`matched`](Challenge.lean#L806) | Generalization of `counterwinding` to two distinct single-species diagonal potentials satisfying $W(\bar{m}) = U(m) + c$ on the $N$-particle sector, with prefactor $e^{-\beta u N - \beta c}$. | [Solution](Solution.lean#L173) |
| [`thermal_binding`](Challenge.lean#L825) | Finite-temperature partition comparison $Z_1(N)^2 \le Z_2(N, N; 0)$ (strict when active and moving) and non-binding reversal $Z_2(N, P; u) \le Z_1(N) Z_1(P)$ for nonnegative hopping and $u \ge 2 \rho_j(\mathbb{R})$. | [Solution](Solution.lean#L194) |

### Continuum-bath Fock forms, two-particle binding, and canonical hard-core pairing

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`boson_core`](Challenge.lean#L838) | Parseval identities between coherent packets and symmetric Fock chaos sectors, infinitesimal relative bound for changing the external source, and density of real coherent packets in the full symmetric bosonic form norm. | [Solution](Solution.lean#L208) |
| [`hamiltonians`](Challenge.lean#L856) | Self-adjoint real Friedrichs operators representing the one-particle, two-particle, and canonical hard-core coherent forms on any finite $z$-regular graph, with spectral bottom equal to the Rayleigh infimum and nonnegative Perron ground mode for the finite effective matrix. | [Solution](Solution.lean#L228) |
| [`signed_spectrum`](Challenge.lean#L865) | General-reservoir reflection comparison for arbitrary real symmetric $J$ (no locality, sign, or IR gap required): $E_{00} = 0$, parity invariance $E_{01} = E_{10}$, $\Delta(0) \ge 0$, unit-Lipschitz slope bounds, and non-binding $\Delta(u) \le 0$ for nonnegative off-diagonal $J$ and separate nonnegative sources with $2 \int r_i r_j\,d\mu \le u \delta_{ij}$. | [Solution](Solution.lean#L242) |
| [`spectral_bounds`](Challenge.lean#L877) | Specialization of reflection positivity, unit-Lipschitz bounds, and the $u \ge 2p \implies \Delta \le 0$ bare-repulsion boundary to unit-cutoff local Ohmic baths on $z$-regular graphs. | [Solution](Solution.lean#L262) |
| [`two_particle`](Challenge.lean#L885) | Uniform small-hopping limit $\Delta(u A) / A \to \max(2z - u, 0)$ as $t \downarrow 0$ across all finite nontrivial $z$-regular graphs for $p > 1$ and $u \ge 0$. | [Solution](Solution.lean#L272) |
| [`pair_contact`](Challenge.lean#L890) | Sharp pair-contact dichotomy on closed form domains (`contactWindow`) uniformly over all finite nontrivial $z$-regular graphs: contact in $[1 - \varepsilon, 1]$ for $u < 2z$ and in $[0, \varepsilon]$ for $u > 2z$. | [Solution](Solution.lean#L280) |
| [`square_pairs`](Challenge.lean#L897) | On all square tori $L \ge 3$ ($z = 4$) for $p > 1$ and $0 < u < 8$: positive binding in the retarded window $0 < u A < 2p$, existence of approximate ground packets, and contact convergence to $1$. | [Solution](Solution.lean#L288) |
| [`laplace_moments`](Challenge.lean#L907) | Dilation identity, integrability, deterministic upper bounds, and $d \downarrow 0$ limits $1 / (b - 1)$ and $1 / [(b - 1)(b - 2)]$ for the Laplace inverse-moment integrals. | [Solution](Solution.lean#L303) |
| [`finite_hopping`](Challenge.lean#L919) | Non-asymptotic finite-hopping ($t > 0$) lower bound on $\Delta / A$ for any $z$-regular graph ($z \ge 1$), $p > 1$, $t > 0$, $u \ge 0$, and auxiliary split frequency $d > t z$. | [Solution](Solution.lean#L317) |
| [`certificates`](Challenge.lean#L927) | Explicit rational lower bounds valid for all square tori $L \ge 3$: $\Delta / A \ge 202598 / 100000$ at $(p, t, u) = (2, 10^{-5}, 4)$ and $\Delta / A \ge 150705 / 100000$ at $(4, 10^{-3}, 2)$. | [Solution](Solution.lean#L327) |
| [`canonical`](Challenge.lean#L934) | Volume- and density-uniform per-particle ground-state energy approximation $\lvert E - A \lambda(u) \rvert \le \varepsilon A (N_\uparrow + N_\downarrow)$ for canonical hard-core bosons on all square tori $L \ge 3$ and all $0 \le N_\sigma \le L^2$. | [Solution](Solution.lean#L335) |
| [`quarter_filling`](Challenge.lean#L938) | Separate $1/4$ filling ($k = L^2 / 4$ per species, even $L \ge 4$): existence of near-ground packets, asymptotic pair-fraction lower bound $(4 - u) / (8 - u) - \varepsilon$ for $0 \le u < 4$, and unit saturation $1 - \varepsilon$ for $0 \le u < \sqrt{10} - 3$. | [Solution](Solution.lean#L340) |
| [`balanced`](Challenge.lean#L944) | Arbitrary balanced hard-core populations $1 \le k \le L^2$: finite-size pair lower bound `flatFraction L k u - ε` for $0 \le u < 8$, unit saturation for $0 \le u < \sqrt{10} - 3$ (even $L \ge 4$), and zero-contact dissociation for $u > 8$ ($2k \le L^2$). | [Solution](Solution.lean#L348) |
| [`closed_canonical`](Challenge.lean#L961) | Extension of all four canonical contact bounds (`quarter_filling` and `balanced`) to every state in the closed Friedrichs form domains via `contactWindow`. | [Solution](Solution.lean#L368) |

### Grand canonical finite-cap pair superfluidity and high-temperature disorder

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`high_temperature`](Challenge.lean#L982) | Explicit sufficient high-temperature disorder condition ($0 < \beta \le 1$, $3\beta\gamma \le 1$, $\beta h \nu \le 2^{-57}$) yielding exponential decay $\le 4 \cdot 2^{-D_1}$ of both pair and single-particle correlations, bounded off-diagonal pair row sums ($\le 36$ in 2D, $\le 108$ in 3D), exact Peierls differentiability, and vanishing of both stiffnesses as $L \to \infty$. | [Solution](Solution.lean#L391) |
| [`pair_superfluid`](Challenge.lean#L987) | Existence of a single-well finite-cap grand canonical family ($\nu \ge \nu_0 \ge 2$, $0 < U_{\mathrm{ad}} \nu^2 \le U_* \nu_0^2$, zero bare pair hopping, $h(\nu)/\omega_c \to 0$) and common inverse-temperature windows $(0, T_0]$ and $[1, B]$ exhibiting simultaneous 3D pair ODLRO, 2D algebraic pair order with diverging row sum and vanishing volume average, exponential single-particle decay, positive common stiffness ($b_0 > 133/100$), vanishing counterflow stiffness, and high-temperature exponential disorder for the same fixed Hamiltonian. | [Solution](Solution.lean#L397) |

## Reading the specification

All twenty-eight statements are elaborated from Mathlib alone in
[Challenge.lean](Challenge.lean), with no external physics axioms:

| Section in `Challenge.lean` | Definitions covered |
| --- | --- |
| [Worldlines, bath kernel, and winding matrices](Challenge.lean#L25) | `State`, `Word`, `Line`, `legal`, `winding`, `boson`, `single`, `paths`, `Bath.kernel`, `Bath.mix`, `Bath.ohmic`, `Bath.bath`, `influence`, `Mwind`, `reachable`, `response`, `Z1`, `Z2`, `Fourier.Z`, `Fourier.drag`, `Route.legalSteps`, `Matched.commonMatrix`, `Section.conclusion`. |
| [Driven oscillator evolution](Challenge.lean#L175) | `Level.Evol`, `Level.square`, `Level.driven`, `Level.mass`, `Level.bounded`, `Level.solves`, `Level.action`, `Level.modes`, `Level.logRatio`, `Level.charge`. |
| [Fock forms, regular graphs, hard-core sectors, and Friedrichs operators](Challenge.lean#L199) | `Fock.Reservoir`, `Fock.Source`, `Fock.Cloud`, `Fock.innerK`, `Fock.energyK`, `Chaos.Wave`, `Chaos.packet`, `Chaos.cut`, `Chaos.lift`, `Fock.spectrum`, `Fock.medium`, `Net`, `Lattice`, `oneNet`, `pairNet`, `binding`, `Square`, `square`, `Hard.Basis`, `Hard.model`, `Hard.quarter`, `Hard.flatFraction`, `Laplace.R`, `Laplace.inverseMoment`, `Laplace.inverseSquare`, `Spin`, `Friedrichs.realSpectrum`, `Friedrichs.represented`, `Friedrichs.contactWindow`. |
| [Grand canonical single-well tori, correlations, and stiffnesses](Challenge.lean#L427) | `QXY.side`, `QXY.Site`, `QXY.R`, `Phase.Planar`, `Phase.Cube`, `Clock.Well`, `Clock.Matter`, `Dyson.singleWell`, `Micro.action`, `Micro.bareSite`, `Micro.microscopic`, `Micro.modesAt`, `Micro.unscaled`, `Micro.siteTrace`, `Micro.weight`, `Micro.pairCorr`, `Micro.singleCorr`, `Micro.modulus`, `Micro.twist`, `Micro.flow`, `Micro.phase`, `Micro.rowOrder`, `Hot.disordered`. |

## How the proof works

The formal proof combines 548 `Ohmic/` modules with 63 verbatim `QXY/`
modules from [`quantum-bkt-lean`](https://github.com/takkyu2/quantum-bkt-lean),
organized into four stages:

1. **Driven oscillator traces and retarded bath measures.**
   In [`Ohmic/LevelEvol.lean`](Ohmic/LevelEvol.lean) through
   [`Ohmic/LevelWorld.lean`](Ohmic/LevelWorld.lean), the number-basis evolution
   is solved in monomial coordinates, bounded by a finite-level energy
   inequality with harmonic-series tail elimination for uniqueness, summed via
   exact binomial recursions to $\exp(-(a/2)\,\mathrm{action}(a,r)) / (1 - e^{-a})$,
   and integrated over arbitrary finite positive-frequency measures $\rho$ to
   yield both differential and common worldline influence functionals.
2. **Signed-hopping Gaussian Gram positivity, imaginary-time reflection, and particle–hole conjugation.**
   [`Ohmic/Gaussian.lean`](Ohmic/Gaussian.lean) and
   [`Ohmic/Recognition.lean`](Ohmic/Recognition.lean) prove that countable time
   sampling recovers every jump and sign of a signed continuous-time path,
   yielding strict positive definiteness on reachable sectors even with signed
   real hopping. [`Ohmic/MirrorTrace.lean`](Ohmic/MirrorTrace.lean) and
   [`Ohmic/SliceTrace.lean`](Ohmic/SliceTrace.lean) establish strict positivity
   of $Z(\theta, \varphi)$ at all angles via dyadic imaginary-time reflection.
   [`Ohmic/Hole.lean`](Ohmic/Hole.lean) and
   [`Ohmic/MatchedBounds.lean`](Ohmic/MatchedBounds.lean) conjugate one
   hard-core species at half filling to reverse the common-bath drag without
   bipartiteness, while [`Ohmic/NonBinding.lean`](Ohmic/NonBinding.lean) proves
   thermal non-binding at $U_{\mathrm{bare}} \ge 0$.
3. **Bosonic Fock core, Friedrichs operators, continuum-bath binding, and uniform canonical hard-core pairing.**
   [`Ohmic/ChaosCore.lean`](Ohmic/ChaosCore.lean) proves density of real
   coherent packets via inclusion–exclusion polarization and frequency
   exhaustion; [`Ohmic/FormHamiltonian.lean`](Ohmic/FormHamiltonian.lean)
   constructs the self-adjoint real Friedrichs operators without infrared gaps.
   [`Ohmic/ReflectJump.lean`](Ohmic/ReflectJump.lean) and
   [`Ohmic/Boundary.lean`](Ohmic/Boundary.lean) establish reflection positivity
   and the bare-repulsion non-binding boundary directly on coherent forms.
   Frequency splitting ([`Ohmic/Band.lean`](Ohmic/Band.lean),
   [`Ohmic/Moments.lean`](Ohmic/Moments.lean),
   [`Ohmic/Lower.lean`](Ohmic/Lower.lean),
   [`Ohmic/Upper.lean`](Ohmic/Upper.lean)) yields both the uniform $z$-regular
   asymptotics $\Delta / A \to \max(2z - u, 0)$ and the non-asymptotic rational
   certificates ([`Ohmic/Square.lean`](Ohmic/Square.lean)). For canonical
   hard-core bosons at arbitrary density, averaging translated box partitions
   ([`Ohmic/HardUniform.lean`](Ohmic/HardUniform.lean)) eliminates the
   particle-number blowup of naive configuration-graph norm bounds, while
   uniform paired trial states and local matching rotations
   ([`Ohmic/HardQuarter.lean`](Ohmic/HardQuarter.lean),
   [`Ohmic/HardOptimal.lean`](Ohmic/HardOptimal.lean),
   [`Ohmic/HardSaturation.lean`](Ohmic/HardSaturation.lean)) yield the
   $(4 - u) / (8 - u)$ lower bound and unit saturation below $\sqrt{10} - 3$.
4. **Grand canonical single-well pair order, stiffness separation, and high-temperature disorder.**
   A shared edge-clock expansion with local neutral-doublet analysis
   ([`Ohmic/Doublet.lean`](Ohmic/Doublet.lean),
   [`Ohmic/PulseLower.lean`](Ohmic/PulseLower.lean),
   [`Ohmic/Bridge.lean`](Ohmic/Bridge.lean)) yields an annealed comparison with
   integer currents on odd angular meshes that passes cleanly to continuous time
   and exact integer conservation ([`Ohmic/AngleLimit.lean`](Ohmic/AngleLimit.lean),
   [`Ohmic/Continuum.lean`](Ohmic/Continuum.lean)). Combining the 2D
   integer-current engine in [`QXY/`](QXY/) with 3D cubic-current order
   ([`Ohmic/CubicOrder.lean`](Ohmic/CubicOrder.lean)), stacked-plane common
   stiffness ([`Ohmic/StackBound.lean`](Ohmic/StackBound.lean)), complex
   Dirichlet upper bounds ([`Ohmic/Power2.lean`](Ohmic/Power2.lean)), and
   self-avoiding exceptional-path / exponential-moment bounds for single-particle
   decay and counterflow stiffness ([`Ohmic/Escape.lean`](Ohmic/Escape.lean),
   [`Ohmic/Counterflow.lean`](Ohmic/Counterflow.lean)) yields the unified
   low-temperature phase across $\beta \in [1, B]$, while
   [`Ohmic/HotDisorder.lean`](Ohmic/HotDisorder.lean) and
   [`Ohmic/HotTemperature.lean`](Ohmic/HotTemperature.lean) establish the
   high-temperature exponential phase on $(0, T_0]$ for the same fixed model.

See [docs/Proof.md](docs/Proof.md) for a self-contained mathematical overview
and [docs/Modules.md](docs/Modules.md) for the complete inventory of all 615
Lean files and upstream provenance.

## Scope and background

To keep the formal claims transparent, the following questions lie outside the
scope of this repository:

* **Critical temperatures, universal BKT scaling, and optical conductivity:**
  two-dimensional pair BKT order is established via algebraic upper and lower
  bounds on $G_2$, diverging off-diagonal row sum with vanishing volume average,
  and a uniform positive lower bound on $\beta \Upsilon_{+, L}$. Neither the
  location or uniqueness of the transition temperature, nor equality of the
  upper and lower decay exponents, nor a universal stiffness jump, nor a
  zero-frequency optical conductivity Drude weight is claimed.
* **Infinite-cap limit and canonical hard-core superfluidity:** every member of
  the grand canonical family has a finite occupation cap $\nu$; as $\nu$ grows,
  $h \nu$ remains fixed while the well center $(\nu - 1, \nu - 1)$ shifts and
  the allowed $U_{\mathrm{ad}}$ shrinks as $\nu^{-2}$. The canonical hard-core
  theorems prove energy convergence and pair-contact bounds, not finite-hopping
  superfluidity or absence of phase separation.
* **Subleading binding for $u > 2z$:** the two-particle asymptotics establish
  $\Delta(u A) / A \to 0$ and vanishing pair contact for $u > 2z$, without
  determining the sign of any $o(A)$ subleading binding energy in that regime.

Background references consulted for context (no external result is assumed as a
logical axiom):

* **R. P. Feynman and F. L. Vernon, Jr. (1963)**, *The theory of a general
  quantum system interacting with a linear dissipative system*, Ann. Phys.
  **24**, 118–173 ([DOI](https://doi.org/10.1016/0003-4916(63)90068-X)).
* **A. O. Caldeira and A. J. Leggett (1983)**, *Quantum tunnelling in a
  dissipative system*, Ann. Phys. **149**, 374–456
  ([DOI](https://doi.org/10.1016/0003-4916(83)90202-6)).
* **A. J. Leggett, S. Chakravarty, A. T. Dorsey, M. P. A. Fisher, A. Garg, and
  W. Zwerger (1987)**, *Dynamics of the dissipative two-state system*, Rev. Mod.
  Phys. **59**, 1–85 ([DOI](https://doi.org/10.1103/RevModPhys.59.1)).
* **M. E. Fisher, M. N. Barber, and D. Jasnow (1973)**, *Helicity Modulus,
  Superfluidity, and Scaling in Isotropic Systems*, Phys. Rev. A **8**,
  1111–1124 ([DOI](https://doi.org/10.1103/PhysRevA.8.1111)).
* **J. Fröhlich and T. Spencer (1981)**, *The Kosterlitz–Thouless Transition in
  Two-Dimensional Abelian Spin Systems and the Coulomb Gas*, Commun. Math. Phys.
  **81**, 527–602 ([DOI](https://doi.org/10.1007/BF01208273)).
* **E. L. Pollock and D. M. Ceperley (1987)**, *Path-integral computation of
  superfluid densities*, Phys. Rev. B **36**, 8343–8352
  ([DOI](https://doi.org/10.1103/PhysRevB.36.8343)).
* **J. K. Freericks and E. H. Lieb (1995)**, *Ground state of a general
  electron-phonon Hamiltonian is a spin singlet*, Phys. Rev. B **51**,
  2812–2821 ([DOI](https://doi.org/10.1103/PhysRevB.51.2812)).
* **A. B. Kuklov and B. V. Svistunov (2003)**, *Counterflow Superfluidity of
  Two-Species Ultracold Atoms in a Commensurate Optical Lattice*, Phys. Rev.
  Lett. **90**, 100401 ([DOI](https://doi.org/10.1103/PhysRevLett.90.100401)).
* **A. Kuklov, N. Prokof'ev, and B. Svistunov (2004)**, *Commensurate
  Two-Component Bosons in an Optical Lattice: Ground State Phase Diagram*,
  Phys. Rev. Lett. **92**, 050402
  ([DOI](https://doi.org/10.1103/PhysRevLett.92.050402)).
* **D. V. Fil and S. I. Shevchenko (2005)**, *Nondissipative drag of superflow
  in a two-component Bose gas*, Phys. Rev. A **72**, 013616
  ([DOI](https://doi.org/10.1103/PhysRevA.72.013616)).
* **K. Misaki (2026)**, *Berezinskii–Kosterlitz–Thouless Transitions in the
  Two-Dimensional Quantum XY and Bose–Hubbard Models*, companion Lean 4
  formalization [`quantum-bkt-lean`](https://github.com/takkyu2/quantum-bkt-lean)
  ([Zenodo](https://doi.org/10.5281/zenodo.25569339)).

## Verification

Offline manifest verification requires only Python 3:

```sh
python3 -B scripts/check.py --manifest
sha256sum -c --quiet docs/verification/sources.sha256
```

Full verification requires Lean 4.36.0 and the pinned Mathlib v4.36.0 specified
in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json)
on a Linux x86-64 host with `elan`, `bubblewrap`, `con-ron`, and
`PalomarSubmission` installed. With the Mathlib cache fetched once, run:

```sh
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1 PYTHONHASHSEED=0 GIT_OPTIONAL_LOCKS=0
lake exe cache get
VERIFY_JOBS=4 python3 -B scripts/record.py
```

[`scripts/record.py`](scripts/record.py) runs [`scripts/verify.sh`](scripts/verify.sh)
(a single clean parallel build of all 613 buildable modules, axiom checks on
all 28 targets, and [`scripts/Interface.lean`](scripts/Interface.lean) auditing
all 9,309 local declarations in `Solution` and 500 model declarations in
`Challenge`) followed by [`scripts/compare.sh`](scripts/compare.sh) (isolated
`leanexport` inside `bubblewrap` and dual-kernel `lake comparator` replay with
both `con-ron --jobs=2 --verified` accepting 65,173 declarations and Lean's
default kernel accepting the solution). See
[docs/Verification.md](docs/Verification.md) for measured timings, memory
profiles, input fingerprints, and static-check records.

## Provenance, licensing, and Palomar preflight

This standalone Lean 4.36.0 repository is authored and maintained by Kou Misaki
(Sakana AI, [ORCID 0009-0002-7439-7066](https://orcid.org/0009-0002-7439-7066))
and released under the [Apache License 2.0](LICENSE). Under the author's
research direction and specification review, OpenAI Codex designed and
implemented the Lean proofs, verification scripts, and documentation. The 63
`QXY/` integer-current modules are verbatim Apache-2.0 copies from the author's
companion repository [`quantum-bkt-lean`](https://github.com/takkyu2/quantum-bkt-lean)
([Zenodo](https://doi.org/10.5281/zenodo.25569339), commit
`df28ba81f88ecdfb5dec920e24060fa5fd73487a`), `Ohmic/Cycle.lean` adapts four
`QXY/` chain helpers to an arbitrary commutative semiring, and
`scripts/Interface.lean` adapts the verification harness; all remaining 547
`Ohmic/` modules, `Challenge.lean`, and `Solution.lean` are new to this
repository. The checks recorded here constitute a local self-assessment rather
than independent peer review.

Citation metadata is provided in [CITATION.cff](CITATION.cff), and
[formalization.yaml](formalization.yaml) follows Palomar's v0.4 layout (in the
JSON subset of YAML). The manual workflow
[`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml)
invokes `PalomarRegistry/PalomarSubmission` on `palomar-standard-v1` once the
repository is public.
