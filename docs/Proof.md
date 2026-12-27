# Mathematical Proof Overview

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Module guide](Modules.md) ·
[Verification](Verification.md)

This document summarizes the mathematical architecture proving all twenty-eight
public theorems in `Ohmic.Results`, matching the exact definitions and
hypotheses of [`Challenge.lean`](../Challenge.lean) and
[`Solution.lean`](../Solution.lean).

## 1. Microscopic normalization and bath relaxation

At each lattice site $x$, two identical bosonic species have occupation numbers
$n_{x\uparrow}, n_{x\downarrow}$ and difference density
$s_x = n_{x\uparrow} - n_{x\downarrow}$. A local linear bath of harmonic
oscillators with spectral density $J(d\omega)$ has reorganization measure
$\rho(d\omega) = J(d\omega) / (\pi \omega)$ of total mass $c = \int \rho(d\omega)$.
For the exponential Ohmic law used in the quantitative theorems,

$$
\rho(d\omega) = 2 \alpha_- e^{-\omega / \omega_c} \mathbf{1}_{\omega > 0}\,d\omega,
\qquad
c = 2 \alpha_- \omega_c.
$$

Including the Caldeira–Leggett compensating square $c s_x^2$ gives the local
Hamiltonian $H_{B,x} + s_x X_x + c s_x^2 + U_{\mathrm{ad}} n_{x\uparrow} n_{x\downarrow} + V_\uparrow(n_{x\uparrow}) + V_\downarrow(n_{x\downarrow})$.
Completing the square in the oscillator coordinates leaves the static
bath-relaxed contact energy $U_{\mathrm{ad}} n_{x\uparrow} n_{x\downarrow}$,
whereas expanding $c(n_{x\uparrow} - n_{x\downarrow})^2$ yields the
instantaneous bare cross-difference

$$
U_{\mathrm{bare}} = U_{\mathrm{ad}} - 2c = U_{\mathrm{ad}} - 4\alpha_- \omega_c.
$$

All pairing, positive-drag, and pair-superfluid regimes with $U_{\mathrm{ad}} > 0$
lie inside the retarded window $U_{\mathrm{bare}} < 0 < U_{\mathrm{ad}}$. Every
microscopic hopping term moves only a single particle; the bare pair-hopping
amplitude is identically zero.

## 2. Driven oscillator traces and continuum influence functionals

For $a = \beta\omega > 0$ and a bounded measurable real drive $r$ on $[0, 1]$,
rescaling imaginary time to $[0, 1]$ gives the monomial number-basis evolution
equations ([`Ohmic/LevelEvol.lean`](../Ohmic/LevelEvol.lean),
[`Ohmic/LevelLadder.lean`](../Ohmic/LevelLadder.lean))

$$
\frac{d}{dt} x_n(t) = -a \Bigl[(n + r(t)^2) x_n(t) + r(t)\bigl((n + 1) x_{n+1}(t) + x_{n-1}(t)\bigr)\Bigr],
\qquad x_{-1} \equiv 0.
$$

1. **Existence and uniqueness.** Truncating the physical $\ell^2$ norm
   $\sum_{i < n} i!\, x_i(t)^2$ leaves a single boundary term at index $n$
   ([`Ohmic/LevelEdge.lean`](../Ohmic/LevelEdge.lean),
   [`Ohmic/LevelEnergy.lean`](../Ohmic/LevelEnergy.lean)); summing weighted
   reciprocal bounds via the divergence of the harmonic series forces any
   bounded-column difference with zero initial data to vanish identically
   ([`Ohmic/LevelContraction.lean`](../Ohmic/LevelContraction.lean),
   [`Ohmic/LevelUnique.lean`](../Ohmic/LevelUnique.lean)). Existence is
   constructed explicitly from the driven vacuum column and binomial shift
   recursions ([`Ohmic/LevelVacuum.lean`](../Ohmic/LevelVacuum.lean),
   [`Ohmic/LevelElements.lean`](../Ohmic/LevelElements.lean),
   [`Ohmic/LevelSolution.lean`](../Ohmic/LevelSolution.lean)).
2. **Trace identity and continuum integral.** Summing the diagonal entries
   yields $\sum_{n=0}^\infty A(1)_{n,n} = \exp(-(a/2)\,\mathrm{action}(a,r)) / (1 - e^{-a})$,
   where $\mathrm{action}(a, r) = \int_0^1 \int_0^1 K_a(x, y) [r(x) - r(y)]^2\,dx\,dy$
   with normalized thermal kernel
   $K_a(x, y) = a [e^{-a\lvert x - y \rvert} + e^{-a(1 - \lvert x - y \rvert)}] / [2(1 - e^{-a})]$
   ([`Ohmic/LevelTrace.lean`](../Ohmic/LevelTrace.lean),
   [`Ohmic/LevelSeries.lean`](../Ohmic/LevelSeries.lean)), and
   [`Ohmic/LevelMatrix.lean`](../Ohmic/LevelMatrix.lean) establishes weighted
   nuclear summability for all $t \in (0, 1]$ (`Ohmic.Results.oscillator`).
   Dividing by the free-oscillator trace $(1 - e^{-\beta\omega})^{-1}$ before
   taking the logarithm makes `logRatio` integrable against any finite
   positive-frequency measure $\rho$ with no frequency-moment assumption,
   giving the exact two-time action for single drives and two-species
   worldlines (`Ohmic.Results.continuum`, `Ohmic.Results.oscillator_weight`,
   [`Ohmic/LevelBath.lean`](../Ohmic/LevelBath.lean),
   [`Ohmic/LevelWorld.lean`](../Ohmic/LevelWorld.lean)).

## 3. Finite-graph winding Gram matrices, reflection positivity, and counterwinding

Fix a finite vertex set $V$, local occupation cap $M$, particle number $N$ per
species, real hopping amplitudes $t : V \times V \to \mathbb{R}$, integer cut
increments $a : V \times V \to \mathbb{Z}$, diagonal one-species energy $U$,
and finite sitewise reorganization measures $\rho_j$.

1. **Reachability criterion.** Using open sets of ordered hop clocks inside
   $(0, 1)$, [`Ohmic/RouteSteps.lean`](../Ohmic/RouteSteps.lean),
   [`Ohmic/RouteOrder.lean`](../Ohmic/RouteOrder.lean), and
   [`Ohmic/RouteBounce.lean`](../Ohmic/RouteBounce.lean) prove that positive
   total variation of a winding sector (`reachable`) or non-idle sector
   (`moving`) depends only on the existence of a legal closed hop sequence
   (`Route.legalSteps`), independent of $\beta > 0$ and $U$
   (`Ohmic.Results.paths_criterion`).
2. **Signed-hopping Gaussian Gram positivity.** For a differential bath at
   $u = U_{\mathrm{ad}} \le 0$, expanding the exponential of the positive
   overlap $-\beta u\,\mathrm{overlap}(x, y) \ge 0$ and the cross-covariance
   $2\,\mathrm{cov}(x, y)$ from $\int (s_1 - s_2)^2$ exhibits every finite
   principal submatrix $K_S$ of $M_{\mathrm{wind}}$ as a nonnegative integral
   of rank-one Gram forms, yielding $K_S \succeq 0$ even when $t$ has arbitrary
   real signs ([`Ohmic/Gaussian.lean`](../Ohmic/Gaussian.lean)). Strictness
   with signed hopping requires showing that no nonzero signed linear
   combination of reachable winding sectors lies in the Gaussian radical.
   [`Ohmic/Sample.lean`](../Ohmic/Sample.lean),
   [`Ohmic/Arcs.lean`](../Ohmic/Arcs.lean), and
   [`Ohmic/Recognition.lean`](../Ohmic/Recognition.lean) prove that countable
   time sampling reconstructs all jump times, endpoints, winding numbers, and
   path signs almost surely, forcing strict positive definiteness whenever
   every site has $\rho_j(\mathbb{R}) > 0$ (`Ohmic.Results.differential`,
   [`Ohmic/WindPrincipal.lean`](../Ohmic/WindPrincipal.lean)).
3. **All-angle twisted-trace positivity and strict drag.** Under symmetric $t$
   and antisymmetric $a$, time reversal cancels sine terms and yields finite
   moments through order $(2, 2)$ (`Ohmic.Results.twisted_trace`,
   [`Ohmic/WindSeries.lean`](../Ohmic/WindSeries.lean),
   [`Ohmic/WindTwist.lean`](../Ohmic/WindTwist.lean)). To prove
   $Z(K, \theta, \varphi) > 0$ at **every** real twist $(\theta, \varphi)$ and
   **every** real $U_{\mathrm{ad}}$ for both baths (including signed hopping),
   [`Ohmic/MirrorTime.lean`](../Ohmic/MirrorTime.lean) through
   [`Ohmic/MirrorTrace.lean`](../Ohmic/MirrorTrace.lean) discretize imaginary
   time on dyadic meshes, factor each reflected half-interval into Hermitian
   squares after splitting the reflected oscillator kernel into positive
   rank-one pieces ([`Ohmic/MirrorCross.lean`](../Ohmic/MirrorCross.lean),
   [`Ohmic/MirrorSquare.lean`](../Ohmic/MirrorSquare.lean)), and pass to the
   continuum limit by dominated convergence, retaining an explicit strictly
   positive static diagonal sum (`Ohmic.Results.all_twists`). In the
   differential Gram regime, Cauchy–Schwarz and free-energy concavity yield
   nonnegative (strictly positive when active and a nonzero winding is
   reachable) superfluid drag (`Ohmic.Results.winding_response`), and
   dominated continuity in $u$ extends strict positive drag to a finite-volume
   right neighborhood $u \in (0, u_*)$ (`Ohmic.Results.small_repulsion`,
   [`Ohmic/WindPersist.lean`](../Ohmic/WindPersist.lean)).
4. **Particle–hole counterwinding without bipartiteness.** At hard-core half
   filling ($M = 1$, $\lvert V \rvert = 2N$) in a common bath with $u \ge 0$,
   replacing the second species trajectory $y$ by its sitewise complement
   $\bar{y}$ preserves legal hops while reversing the hopping direction and
   negating the winding increment (since $a$ is antisymmetric and $t$ is
   symmetric). Writing $`\bar{n}_{j\downarrow} = 1 - n_{j\downarrow}`$, this maps

$$
n_{j\uparrow} + n_{j\downarrow} = 1 + (n_{j\uparrow} - \bar{n}_{j\downarrow}),
\qquad
\sum_j n_{j\uparrow} n_{j\downarrow} = N - \sum_j n_{j\uparrow} \bar{n}_{j\downarrow}
$$

   ([`Ohmic/Hole.lean`](../Ohmic/Hole.lean),
   [`Ohmic/Common.lean`](../Ohmic/Common.lean),
   [`Ohmic/MatchedCommon.lean`](../Ohmic/MatchedCommon.lean)). Whenever
   $W(\bar{m}) = U(m) + c_0$ on the $N$-particle sector, this yields
   $`M^{\mathrm{com}}_{w, -v}(u) = e^{-\beta(u N + c_0)} M^{\mathrm{diff}}_{w, v}(-u)`$,
   transferring every Gram and strict-drag conclusion with reversed sign
   (`Ohmic.Results.counterwinding`, `Ohmic.Results.matched`).
5. **Thermal binding and bare-repulsion reversal.** Applying the Gaussian Gram
   bound directly to the untwisted two-species trace yields
   $Z_1(N)^2 \le Z_2(N, N; 0)$ with strictness when active and moving
   ([`Ohmic/TraceStrict.lean`](../Ohmic/TraceStrict.lean)). Conversely, for
   nonnegative hopping $t \ge 0$ and $u \ge 2 \rho_j(\mathbb{R})$ at every site
   ($U_{\mathrm{bare}} \ge 0$), expanding the local counterterm shows that the
   interspecies factor is bounded above by $1$ pointwise, yielding
   $Z_2(N, P; u) \le Z_1(N) Z_1(P)$ (`Ohmic.Results.thermal_binding`,
   [`Ohmic/NonBinding.lean`](../Ohmic/NonBinding.lean)).

## 4. Bosonic Fock forms, exact two-particle binding, and canonical hard-core pairing

1. **Symmetric Fock form core and Friedrichs Hamiltonians.**
   For an arbitrary finite reservoir $(\Omega, \mu, \omega)$ with $\omega > 0$
   everywhere (no lower frequency gap), [`Ohmic/ChaosInner.lean`](../Ohmic/ChaosInner.lean)
   through [`Ohmic/ChaosCore.lean`](../Ohmic/ChaosCore.lean) identify the
   coherent-packet inner product and shifted energy kernel with the symmetric
   Wiener–Fock chaos series on $\bigsqcup_{n \ge 0} \Omega^n$, prove an
   infinitesimal relative form bound for arbitrary source perturbations
   ([`Ohmic/ChaosSource.lean`](../Ohmic/ChaosSource.lean)), and show density
   of real coherent superpositions in the full weighted symmetric form norm by
   inclusion–exclusion polarization and frequency-band exhaustion
   (`Ohmic.Results.boson_core`). Completing the shifted semibounded coherent
   forms constructs densely defined self-adjoint real Friedrichs operators
   whose real spectral minima equal the coherent Rayleigh infima, together with
   joint closures `closedData` carrying the bounded contact operator
   ([`Ohmic/FormSpace.lean`](../Ohmic/FormSpace.lean) through
   [`Ohmic/FormHamiltonian.lean`](../Ohmic/FormHamiltonian.lean),
   `Ohmic.Results.hamiltonians`).
2. **Reflection comparison and bare-repulsion non-binding.**
   Directly on coherent vectors, [`Ohmic/ReflectFlow.lean`](../Ohmic/ReflectFlow.lean)
   through [`Ohmic/ReflectRate.lean`](../Ohmic/ReflectRate.lean) pair labels
   $(i, f), (j, g)$ via $e^{\langle f, g \rangle_\omega} \lvert i j, f - g \rangle$
   and propagate by a diagonal half-step and the tensor square of $I + 2 s t J$;
   the excess diagonal factor is a positive-semidefinite Gram exponential, while
   the simultaneous-hop error $(2 s t)^2 J \otimes J$ vanishes as $s \downarrow 0$,
   yielding $\Delta(0) \ge 0$ for arbitrary real symmetric $J$ without sign or
   locality assumptions. Monotonicity and unit-Lipschitz bounds in $u$ follow
   from $0 \le \langle D \rangle \le 1$, while for nonnegative off-diagonal $J$
   and separate nonnegative sources with $2 \int r_i r_j\,d\mu \le u \delta_{ij}$,
   pointwise domination of the split coherent evolution forces $\Delta(u) \le 0$
   (`Ohmic.Results.signed_spectrum`, `Ohmic.Results.spectral_bounds`,
   [`Ohmic/Domination.lean`](../Ohmic/Domination.lean),
   [`Ohmic/Boundary.lean`](../Ohmic/Boundary.lean)).
3. **Frequency-split second-order asymptotics and finite-hopping certificates.**
   For unit-cutoff Ohmic baths ($p = 2\alpha_- > 1$, $A = t^2 / (2p - 1)$,
   $U_{\mathrm{ad}} = u A$), splitting the reservoir at an auxiliary frequency
   $d > 0$ projects virtual high-frequency excitations onto displaced vacua
   while retaining low-frequency modes explicitly
   ([`Ohmic/Band.lean`](../Ohmic/Band.lean),
   [`Ohmic/Heat.lean`](../Ohmic/Heat.lean),
   [`Ohmic/Resolvent.lean`](../Ohmic/Resolvent.lean)). The return and
   pair-translation amplitudes reduce to the Laplace inverse-moment integrals
   `inverseMoment b d` $\to 1 / (b - 1)$ and `inverseSquare b d`
   $\to 1 / [(b - 1)(b - 2)]$ (`Ohmic.Results.laplace_moments`,
   [`Ohmic/MomentLimit.lean`](../Ohmic/MomentLimit.lean)). Matching variational
   upper bounds ([`Ohmic/Upper.lean`](../Ohmic/Upper.lean)) and resolvent
   lower bounds ([`Ohmic/Lower.lean`](../Ohmic/Lower.lean)) uniformly across
   all finite nontrivial $z$-regular graphs yield
   $\Delta(u A) / A \to \max(2z - u, 0)$ (`Ohmic.Results.two_particle`),
   closed-domain contact dichotomy (`Ohmic.Results.pair_contact`,
   `Ohmic.Results.square_pairs`), the explicit finite-hopping ($t > 0$) lower bound for all
   $d > t z$ (`Ohmic.Results.finite_hopping`, [`Ohmic/Binding.lean`](../Ohmic/Binding.lean)),
   and the two rational square-torus certificates (`Ohmic.Results.certificates`,
   [`Ohmic/Square.lean`](../Ohmic/Square.lean)).
4. **Volume- and density-uniform canonical hard-core pairing.**
   Because naive configuration-space hopping norms scale with total particle
   number $m = N_\uparrow + N_\downarrow$, [`Ohmic/HardTiles.lean`](../Ohmic/HardTiles.lean)
   through [`Ohmic/HardUniform.lean`](../Ohmic/HardUniform.lean) partition the
   square torus into boxes of fixed width $\ell$ (chosen from $u, \varepsilon$
   before shrinking $t$), decouple both microscopic and effective forms across
   box boundaries into exact minima over particle-number allocations
   ([`Ohmic/HardBlocks.lean`](../Ohmic/HardBlocks.lean)), and average over all
   $L^2$ translations. Each nearest-neighbor edge and each neutral two-hop
   return/pair-move survives in the same fraction $1/r$ of partitions
   ($1 \le r \le 2$, $\ell(r - 1) \le 4$), giving the uniform per-particle
   comparison $\lvert E - A \lambda(u) \rvert \le \varepsilon A m$ across all
   $L \ge 3$ and all $0 \le N_\sigma \le L^2$ (`Ohmic.Results.canonical`).
   Combining a flat all-pair trial vector with a row-sum bound at $u = 8$ gives
   the finite-size lower bound `flatFraction L k u` for $0 \le u < 8$ and
   $(4 - u) / (8 - u)$ at separate $1/4$ filling ($k = L^2 / 4$, $0 \le u < 4$,
   [`Ohmic/HardQuarter.lean`](../Ohmic/HardQuarter.lean)). Below
   $u < \sqrt{10} - 3$, an optimal local two-site isometry averaged over the
   eight directed-edge parity matchings of an even torus strictly improves any
   state with unpaired singles ([`Ohmic/HardOptimal.lean`](../Ohmic/HardOptimal.lean),
   [`Ohmic/HardSaturation.lean`](../Ohmic/HardSaturation.lean)), forcing unit
   pair fraction for all balanced fillings $1 \le k \le L^2$. Above $u > 8$
   ($2k \le L^2$), an explicitly separated configuration attains
   $\lambda(u) = -8 k$, driving the pair fraction to zero
   ([`Ohmic/HardRepel.lean`](../Ohmic/HardRepel.lean)). Tilt-slope transfer on
   `closedData` lifts all four bounds to the full closed Friedrichs form
   domains (`Ohmic.Results.quarter_filling`, `Ohmic.Results.balanced`,
   `Ohmic.Results.closed_canonical`, [`Ohmic/FormHard.lean`](../Ohmic/FormHard.lean)).

## 5. Grand canonical single-well pair superfluidity and high-temperature disorder

On $d$-dimensional periodic tori ($d \in \lbrace 2, 3 \rbrace$, side
$L = n + 4 \ge 4$), each species has local occupations $0, \dots, \nu$ in a
symmetric single well $\gamma[(\nu - 1 - i)^2 + (\nu - 1 - j)^2] + U_{\mathrm{ad}} i j$
with $0 < U_{\mathrm{ad}} \nu^2 < \gamma$, unique integer minimum at
$(\nu - 1, \nu - 1)$, single-particle hopping $h = 4 J b^4 / \nu$, and
continuous-time Dyson expansion weighted by the exact continuum Ohmic action
and unscaled Bose matrix elements ([`Ohmic/BoseTrace.lean`](../Ohmic/BoseTrace.lean),
[`Ohmic/BoseLaw.lean`](../Ohmic/BoseLaw.lean)).

1. **Shared edge-clock expansion and annealed comparison with integer currents.**
   Because adjacent sites read the same edge clocks, [`Ohmic/Doublet.lean`](../Ohmic/Doublet.lean),
   [`Ohmic/PulseLower.lean`](../Ohmic/PulseLower.lean), [`Ohmic/Allocation.lean`](../Ohmic/Allocation.lean),
   and [`Ohmic/Star.lean`](../Ohmic/Star.lean) isolate charge-neutral
   two-hop pair pulses (both time orderings) from exceptional activities using
   star-packing and private-coordinate Cauchy–Schwarz contractions
   ([`Ohmic/Condition.lean`](../Ohmic/Condition.lean),
   [`Ohmic/Packing.lean`](../Ohmic/Packing.lean)). On odd angular meshes,
   Fourier positivity yields a comparison inequality against a reference
   integer-current ensemble with wrapped-Bessel edge weights
   ([`Ohmic/Bridge.lean`](../Ohmic/Bridge.lean),
   [`Ohmic/Recipe.lean`](../Ohmic/Recipe.lean),
   [`Ohmic/Scheme.lean`](../Ohmic/Scheme.lean)). Refining the time mesh first
   at fixed finite volume and fixed odd angular denominator, then refining the
   angular mesh, replaces modular congruences by exact integer current
   conservation in continuous time
   ([`Ohmic/Continuum.lean`](../Ohmic/Continuum.lean),
   [`Ohmic/AngleLimit.lean`](../Ohmic/AngleLimit.lean),
   [`Ohmic/LiftPair.lean`](../Ohmic/LiftPair.lean),
   [`Ohmic/LiftCut.lean`](../Ohmic/LiftCut.lean)).
2. **Pair correlations, single-particle decay, and stiffness separation on $[1, B]$.**
   * **3D pair ODLRO and 2D algebraic pair order:** in 3D, an independent
     cubic-lattice current estimate gives $G_2(x, y) \ge 1/2$ for all $x \ne y$
     ([`Ohmic/CubicOrder.lean`](../Ohmic/CubicOrder.lean),
     [`Ohmic/PairOrder.lean`](../Ohmic/PairOrder.lean)). In 2D, the 63 verbatim
     integer-current modules in [`QXY/`](../QXY/) supply the algebraic lower
     bound $G_2(x, y) \ge a (1 + R)^{-\eta}$ ($a > 499/1000$,
     $0 < \eta < 1/2048$), while a complex-tilt logarithmic Dirichlet bound
     gives the algebraic upper bound $G_2(x, y) \le (1 + R)^{-r}$ ($r > 0$),
     forcing diverging off-diagonal row sums alongside vanishing volume
     averages ([`Ohmic/Power2.lean`](../Ohmic/Power2.lean),
     [`Ohmic/PlanarPair.lean`](../Ohmic/PlanarPair.lean),
     [`Ohmic/PlaneDiverge.lean`](../Ohmic/PlaneDiverge.lean)).
   * **Common-mode stiffness:** under the common twist $(\theta, \theta)$,
     every pair current carries charge $2$; in 2D a single plane and in 3D a
     disjoint stack of $L$ parallel planes orthogonal to the seam yield
     $\beta \Upsilon_{+, L} \ge b_0 > 133/100$ with uniform upper bound $C_1$
     ([`Ohmic/StackBound.lean`](../Ohmic/StackBound.lean),
     [`Ohmic/Planes.lean`](../Ohmic/Planes.lean),
     [`Ohmic/Peierls.lean`](../Ohmic/Peierls.lean)).
   * **Single-particle decay and vanishing counterflow stiffness:** any single
     open species source or nonzero counterflow winding $W_- \ne 0$ forces a
     long self-avoiding path of exceptional sites carrying nonzero difference
     current; conditional one-site odds $\le 1/14$ with at most $7$ choices per
     step give $0 \le G_{1,\sigma}(x, y) \le 2^{-D_1}$ and
     $\Pr(W_- \ne 0) \le P_L = L^d 2^{-(L-1)}$
     ([`Ohmic/BadWalk.lean`](../Ohmic/BadWalk.lean),
     [`Ohmic/Escape.lean`](../Ohmic/Escape.lean)). A uniform exponential moment
     estimate for $L W_- / L^{d/2}$ combined with Cauchy–Schwarz yields
     $0 \le \beta \Upsilon_{-, L} \le C_1 \sqrt{P_L} \to 0$
     ([`Ohmic/MomentTail.lean`](../Ohmic/MomentTail.lean),
     [`Ohmic/Counterflow.lean`](../Ohmic/Counterflow.lean)).
   * **Uniform cap and temperature family:** perturbing $\beta$ around $1$ on
     $[1, B]$ and scaling $\nu \ge \nu_0$ with $h \nu$ constant and
     $0 < U_{\mathrm{ad}} \nu^2 \le U_* \nu_0^2$ keeps every scalar comparison
     budget open simultaneously ([`Ohmic/Temperature.lean`](../Ohmic/Temperature.lean),
     [`Ohmic/CapPhase.lean`](../Ohmic/CapPhase.lean),
     [`Ohmic/CapHopping.lean`](../Ohmic/CapHopping.lean)).
3. **High-temperature exponential disorder on $(0, T_0]$.**
   For any `Matter.Proper` with $0 < \beta \le 1$, $3\beta\gamma \le 1$, and
   $\beta h \nu \le 2^{-57}$, active sites pay a local factor $2^{-16}$ charged
   to incident edge clocks without cluster-expansion animal enumeration;
   self-avoiding path bounds and single-vertex exponential tilts prove
   $G_2, G_{1,\sigma} \le 4 \cdot 2^{-D_1}$, off-diagonal pair row sums
   $\le 36$ (2D) and $\le 108$ (3D), and $\beta \Upsilon_{\pm, L} \le 2 L^{2+2d} 2^{-(L-1)} \to 0$
   (`Ohmic.Results.high_temperature`, `Ohmic.Results.pair_superfluid`,
   [`Ohmic/HotDisorder.lean`](../Ohmic/HotDisorder.lean),
   [`Ohmic/HotTemperature.lean`](../Ohmic/HotTemperature.lean)).
