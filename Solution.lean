module

public import Mathlib
public import Ohmic.HotTemperature
public import Ohmic.ChaosCore
public import Ohmic.ChaosSource
public import Ohmic.LevelWorld
public import Ohmic.LevelMatrix
public import Ohmic.MatchedBounds
public import Ohmic.RouteBounce
public import Ohmic.WindPrincipal
public import Ohmic.BindingSlope
public import Ohmic.SpinParity
public import Ohmic.Approximately
public import Ohmic.HardRepel
public import Ohmic.MomentLimit
public import Ohmic.FormHamiltonian
public import Ohmic.FormHard
public import Ohmic.FormPair
public import Ohmic.ModeLowest
public import Ohmic.CapHopping

/-! Winding, spectral bounds and pair order in three distinct microscopic ensembles. -/

@[expose] public section
noncomputable section

open Classical MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Ohmic.Results

section
open Level
/-- Unique bounded evolution of every input number state and its diagonal series. -/
theorem oscillator {a : ℝ} {r : ℝ → ℝ} (ha : 0 < a) (hr : BM r) :
    ∃ A, solves a r A ∧ (∀ B, solves a r B → ∀ t ∈ Icc (0:ℝ) 1, B t = A t) ∧
      HasSum (fun n => A 1 n n) (Real.exp (-(a/2) * action a r) / (1-Real.exp (-a))) ∧
      ∀ t ∈ Ioc (0:ℝ) 1, Summable (fun x : ℕ × ℕ =>
        Real.sqrt ((x.2.factorial:ℝ) / (x.1.factorial:ℝ)) * A t x.1 x.2) := by
  refine ⟨_,Level.solution a hr,fun _ hB _ ht => hB.unique (Level.solution a hr) ha ht,
    Level.sum_trace ha hr (Level.solution a hr),fun t ht => ?_⟩
  exact Level.nuclear ha ht.1 r

theorem continuum {β : ℝ} {r : ℝ → ℝ} (hb : 0 < β) (hr : BM r)
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hp : ∀ᵐ ω ∂ρ, 0 < ω) :
    (∀ α w, ∀ᵐ ω ∂Bath.ohmic α w, 0 < ω) ∧
    (∃ A, modes β r A) ∧ ∀ A, modes β r A → Integrable (logRatio β A) ρ ∧
      (∫ ω, logRatio β A ω ∂ρ) = -(β/2) * ∫ p, (r p.1-r p.2)^2 ∂Bath.mix β ρ := by
  exact ⟨positive_ohmic,Level.continuum hb hr ρ hp⟩

theorem oscillator_weight {V : Type} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {M : ℕ} (c : Bool) (x y : Line V M) {β : ℝ} (hb : 0 < β) (u : ℝ)
    (ρ : V → Measure ℝ) [∀ j, IsFiniteMeasure (ρ j)] (hp : ∀ j, ∀ᵐ ω ∂ρ j, 0 < ω) :
    (∃ A : V → ℝ → ℝ → ℕ → ℕ → ℝ, ∀ j, modes β (charge c x y j) (A j)) ∧
    ∀ A : V → ℝ → ℝ → ℕ → ℕ → ℝ, (∀ j, modes β (charge c x y j) (A j)) →
      (∀ j, Integrable (logRatio β (A j)) (ρ j)) ∧
      influence c β u ρ (x,y) = Real.exp (-(β*u) * overlap x y +
        ∑ j, ∫ ω, logRatio β (A j) ω ∂ρ j) := by
  exact Level.sites c x y hb u ρ hp
end

section
open Ohmic.Fourier
variable {V : Type} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {M : ℕ} (N : ℕ) (β u : ℝ) (ρ : V → Measure ℝ) [∀ j, IsFiniteMeasure (ρ j)]
    (t : V × V → ℝ) (U : State V M → ℝ) (a : V × V → ℤ)

/-- The support test is independent of the diagonal action and of the positive temperature. -/
theorem paths_criterion (hβ : 0 < β) (w : ℤ) :
    (reachable N β t U a w ↔ ∃ (n : ℕ) (m : State V M) (e : Fin n → V × V),
      Route.legalSteps N t m e ∧ ∑ i, a (e i) = w) ∧
    (moving N β t U ↔ ∃ (n : ℕ) (m : State V M) (e : Fin n → V × V),
      Route.legalSteps N t m e ∧ n ≠ 0) ∧
    ((∀ e, t e.swap = t e) → (moving N β t U ↔
      0 < N ∧ N < M * Fintype.card V ∧ ∃ i j, i ≠ j ∧ t (i,j) ≠ 0)) := by
  exact ⟨Route.reach_iff hβ U a w,Route.move_iff hβ U,Route.symmetric_iff hβ U⟩

/-- The positive sections include signed hopping and a finite local occupation cap. -/
theorem differential (hβ : 0 < β) (hu : u ≤ 0) (S : Finset ℤ) (c : ℤ → ℝ) (w v : ℤ) :
    let K := Mwind false N β u ρ t U a
    Section.conclusion K S (reachable N β t U a) (∀ j, 0 < ρ j univ) ∧
    0 ≤ quad K S c ∧ K w v ^ 2 ≤ K w w * K v v ∧
    ((∀ j, 0 < ρ j univ) → (∃ i ∈ S, reachable N β t U a i ∧ c i ≠ 0) → 0 < quad K S c) := by
  exact ⟨Section.principal_scaled N β u ρ t U a hβ hu S _ one_pos (fun _ _ => (one_mul _).symm),
    gram_psd N β u ρ t U a hβ hu S c, gram_CS N β u ρ t U a hβ hu w v,
    fun hρ => gram_pd N β u ρ t U a hβ hu hρ S c⟩

theorem twisted_trace (hβ : 0 < β) (ht : ∀ e, t e.swap = t e) (ha : ∀ e, a e.swap = -a e)
    (d : Bool) (θ φ : ℝ) :
    let K := Mwind d N β u ρ t U a
    FiniteMoments K ∧ HasSum (fun w : ℤ × ℤ => Complex.exp ((Ohmic.Fourier.phase θ φ w:ℂ) * Complex.I) * K w.1 w.2)
      (Z K θ φ : ℂ) := by
  exact ⟨Ohmic.Fourier.finite N β u ρ t U a d,complex_expansion N β u ρ t U a d hβ.le ht ha θ φ⟩

/-- A twist-independent positive bound. Each occupation pair gives one positive term. -/
theorem all_twists (hβ : 0 < β) (hN : N ≤ M * Fintype.card V)
    (ht : ∀ e, t e.swap = t e) (ha : ∀ e, a e.swap = -a e) (d : Bool) (θ φ : ℝ) :
    let K := Mwind d N β u ρ t U a
    let L := fun p : State V M × State V M =>
      u * ∑ v, (p.1 v).val * ((p.2 v).val:ℝ) +
        ∑ v, (ρ v).real univ * (((p.1 v).val:ℝ) + (if d then (1:ℝ) else -1) * (p.2 v).val)^2
    HasDerivAt (logSlope K) (-(response d N β u ρ t U a Int.cast Int.cast / Z K 0 0)) 0 ∧
    0 < Z K θ φ ∧
    (∑ p : State V M × State V M with (∑ v, (p.1 v).val) = N ∧ (∑ v, (p.2 v).val) = N,
      Real.exp (-(β * L p + β * U p.1 + β * U p.2))) ≤ Z K θ φ := by
  have hg := (Ohmic.Fourier.finite N β u ρ t U a d).curvature
    (all_angles N β u ρ t U a hβ.le hN ht ha d 0 0)
  rw [cross_eq] at hg
  refine ⟨hg,all_angles N β u ρ t U a hβ.le hN ht ha d θ φ, le_trans ?_
    (at_lower N β u ρ t U a hβ.le ht ha d θ φ)⟩
  apply le_of_eq
  refine Finset.sum_congr ?_ (fun p _ => rfl)
  ext p
  rw [Finset.mem_filter,Finset.mem_filter]
  rfl

theorem winding_response (hβ : 0 < β) (hu : u ≤ 0) (hN : N ≤ M * Fintype.card V)
    (ht : ∀ e, t e.swap = t e) (ha : ∀ e, a e.swap = -a e) (w : ℤ) (θ φ ℓ volume : ℝ)
    (hℓ : 0 < ℓ) (hv : 0 < volume) :
    let K := Mwind false N β u ρ t U a
    let F := fun x y => -Real.log (Z K x y) / β
    (F θ (-θ) + F (-φ) φ ≤ 2 * F θ φ ∧ F θ (-θ) ≤ F θ θ ∧
      ((∀ j, 0 < ρ j univ) → (∃ i, reachable N β t U a i ∧ Real.sin (θ*i) ≠ 0) →
        F θ (-θ) < F θ θ)) ∧
    |K w (-w)| ≤ K w w ∧ 0 < Z K θ (-θ) ∧ Z K θ θ ≤ Z K θ (-θ) ∧
    Z K θ φ ^ 2 ≤ Z K θ (-θ) * Z K (-φ) φ ∧
    drag K β ℓ volume = (ℓ^2/(β*volume)) *
      (response false N β u ρ t U a Int.cast Int.cast / Z K 0 0) ∧
    0 ≤ drag K β ℓ volume ∧ ((∀ j, 0 < ρ j univ) →
      ((∃ i, reachable N β t U a i ∧ Real.sin (θ*i) ≠ 0) → Z K θ θ < Z K θ (-θ)) ∧
      ((∃ i, reachable N β t U a i ∧ i ≠ 0) → 0 < drag K β ℓ volume)) := by
  have hd := normalized_drag N β u ρ t U a hβ hu hN ht ha hℓ hv
  exact ⟨free_diff N β u ρ t U a hβ hu hN ht ha θ φ,
    Reverse.diagonal N β u ρ U hβ hu ht ha w, twist_pos N β u ρ t U a hβ hu hN ht ha θ,
    (sign_bound N β u ρ t U a hβ.le hu θ).2, twist_CS N β u ρ t U a hβ.le hu θ φ,
    drag_eq N β u ρ t U a false ℓ volume (positive N β u ρ t U a hβ hu hN ht ha),
    hd.1, fun hρ => ⟨strict_bound N β u ρ t U a hβ hu hρ θ, hd.2 hρ⟩⟩

theorem small_repulsion (hβ : 0 < β) (hρ : ∀ j, 0 < ρ j univ)
    (h : ∃ w, reachable N β t U a w ∧ w ≠ 0) :
    ∀ᶠ v in 𝓝[>] (0:ℝ), 0 < Z (Mwind false N β v ρ t U a) 0 0 ∧
      ∀ ℓ volume : ℝ, 0 < ℓ → 0 < volume → 0 < drag (Mwind false N β v ρ t U a) β ℓ volume := by
  exact persist N β ρ t U a hβ hρ h

theorem counterwinding (W : State V 1 → ℝ) (hβ : 0 < β) (hu : 0 ≤ u)
    (hn : Fintype.card V = 2*N) (ht : ∀ e, t e.swap = t e) (ha : ∀ e, a e.swap = -a e)
    (hw : ∀ m, (∑ j, (m j).val) = N → W (complementState m) = W m)
    (S : Finset ℤ) (c : ℤ → ℝ) (w v : ℤ) (θ φ ℓ volume : ℝ) (hℓ : 0 < ℓ) (hv : 0 < volume) :
    let K := Mwind true N β u ρ t W a
    let H := Mwind false N β (-u) ρ t W a
    let F := fun x y => -Real.log (Z K x y) / β
    (F θ θ + F φ φ ≤ 2 * F θ φ ∧ F θ θ ≤ F θ (-θ) ∧
      ((∀ j, 0 < ρ j univ) → (∃ i, reachable N β t W a i ∧ Real.sin (θ*i) ≠ 0) →
        F θ θ < F θ (-θ))) ∧
    Section.conclusion (fun i j => K i (-j)) S (reachable N β t W a) (∀ j, 0 < ρ j univ) ∧
    K w (-v) = Real.exp (-(β*u) * N) * H w v ∧ |K w w| ≤ K w (-w) ∧
    0 ≤ quad (fun i j => K i (-j)) S c ∧ 0 < Z K θ θ ∧ Z K θ (-θ) ≤ Z K θ θ ∧
    drag K β ℓ volume = -drag H β ℓ volume ∧ drag K β ℓ volume ≤ 0 ∧
    ((∀ j, 0 < ρ j univ) →
      ((∃ i ∈ S, reachable N β t W a i ∧ c i ≠ 0) → 0 < quad (fun i j => K i (-j)) S c) ∧
      ((∃ i, reachable N β t W a i ∧ i ≠ 0) → drag K β ℓ volume < 0)) := by
  have hd := normalized_counter N β u ρ t W a hβ hu hn ht ha hw hℓ hv
  exact ⟨free_common N β u ρ hβ hu hn ht ha hw θ φ,
    Section.principal_scaled N β (-u) ρ t W a hβ (neg_nonpos.mpr hu) S _ (Real.exp_pos _)
      (counter_identity β u ρ hn ht ha hw),
    counter_identity β u ρ hn ht ha hw w v, Reverse.counter N β u ρ hβ hu hn ht ha hw w,
    counter_psd β u ρ hβ hu hn ht ha hw S c, counter_pos N β u ρ t W a hβ hu hn ht ha hw θ,
    counter_twist N β u ρ hβ hu hn ht ha hw θ, drag_hole N β u ρ t W a hβ hu hn ht ha hw ℓ volume,
    hd.1, fun hρ => ⟨counter_pd N β u ρ t W a hβ hu hn ht ha hw hρ S c, hd.2 hρ⟩⟩

/-- The diagonal potentials need only match after complementation, up to an additive constant. -/
theorem matched (U W : State V 1 → ℝ) (c : ℝ) (hβ : 0 < β) (hu : 0 ≤ u) (hn : Fintype.card V = 2*N)
    (ht : ∀ e, t e.swap = t e) (ha : ∀ e, a e.swap = -a e)
    (hw : ∀ m, (∑ j, (m j).val) = N → W (complementState m) = U m + c)
    (S : Finset ℤ) (b : ℤ → ℝ) (w v : ℤ) (θ φ ℓ volume : ℝ)
    (hℓ : 0 < ℓ) (hv : 0 < volume) :
    let K := Matched.commonMatrix N β u ρ t U W a
    let H := Mwind false N β (-u) ρ t U a
    let F := fun x y => -Real.log (Z K x y) / β
    Section.conclusion (fun i j => K i (-j)) S (reachable N β t U a) (∀ j, 0 < ρ j univ) ∧
    K w (-v) = Real.exp (-(β*u)*N - β*c) * H w v ∧ |K w w| ≤ K w (-w) ∧
    0 ≤ quad (fun i j => K i (-j)) S b ∧ 0 < Z K θ φ ∧
    F θ θ + F φ φ ≤ 2 * F θ φ ∧ F θ θ ≤ F θ (-θ) ∧
    drag K β ℓ volume = -drag H β ℓ volume ∧ drag K β ℓ volume ≤ 0 ∧
    ((∀ j, 0 < ρ j univ) →
      ((∃ i ∈ S, reachable N β t U a i ∧ b i ≠ 0) → 0 < quad (fun i j => K i (-j)) S b) ∧
      ((∃ i, reachable N β t U a i ∧ i ≠ 0) → drag K β ℓ volume < 0) ∧
      ((∃ i, reachable N β t U a i ∧ Real.sin (θ*i) ≠ 0) → F θ θ < F θ (-θ))) := by
  exact ⟨Section.principal_scaled N β (-u) ρ t U a hβ (neg_nonpos.mpr hu) S _ (Real.exp_pos _)
    (Matched.identity β u ρ hn ht ha hw), Matched.bounds β u ρ hβ hu hn ht ha hw S b w v θ φ ℓ volume hℓ hv⟩

/-- Comparison to the free bath with the bath-only trace divided out. -/
theorem thermal_binding (hβ : 0 < β) (P : ℕ) :
    (Z1 N β ρ t U)^2 ≤ Z2 N N β 0 ρ t U ∧
    ((∀ j, 0 < ρ j univ) → moving N β t U → (Z1 N β ρ t U)^2 < Z2 N N β 0 ρ t U) ∧
    ((∀ j, 2 * (ρ j).real univ ≤ u) → (∀ e, 0 ≤ t e) →
      Z2 N P β u ρ t U ≤ Z1 N β ρ t U * Z1 P β ρ t U) := by
  exact ⟨trace_gram β ρ t U N, trace_strict N β ρ t U hβ, bare_nonbinding β ρ t U N P hβ.le⟩
end

section
open Ohmic.Fock Ohmic.Fock.Net Ohmic.Fock.Friedrichs
section
open Ohmic.Fock.Chaos

/-- The full real boson form domain, and an infinitesimal estimate for changing the source. -/
theorem boson_core {Ω : Type} [MeasurableSpace Ω] (b : Reservoir Ω) (s r : Source Ω)
    (v w : Vec (Cloud b)) :
    HasSum (fun n => ∫ x, packet v n x * packet w n x ∂space b n) (br innerK v w) ∧
    HasSum (fun n => ∫ p, Chaos.cut b r (packet v) n p * Chaos.cut b r (packet w) n p
      ∂b.μ.prod (space b n)) (br (energyK r) v w) ∧
    (∀ d : ℝ, 0 < d → br (energyK s) v v ≤ (1+d)*br (energyK r) v v +
      ((1+d⁻¹)*(∫ i, (s i-r i)^2 ∂b.μ))*br innerK v v) ∧
    MemLp (lift b (packet v)) 2 (joined b) ∧
    (∀ e : Shuffle, ∀ p, lift b (packet v) (rotate e p) = lift b (packet v) p) ∧
    ∀ g : Sample Ω → ℝ, MemLp g 2 (joined b) →
      (∀ e : Shuffle, ∀ᵐ p ∂joined b, g (rotate e p) = g p) →
      ∀ ε : ℝ, 0 < ε →
        ∃ u : Vec (Cloud b), eLpNorm (g - lift b (packet u)) 2 (joined b) < ENNReal.ofReal ε := by
  exact ⟨packet_inner v w,packet_energy r v w,fun _ hd => change_source s r hd v,
    lift_lp v,lift_rotate v,fun g h he ε hε => Chaos.dense g h he ε hε⟩
end
open scoped Ohmic.Fock.Hard
variable {p t z u v ε δ : ℝ}

/-- The closed real Hamiltonians and the first eigenvalue of the finite effective matrix. -/
theorem hamiltonians {V : Type} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] [Nonempty V] {J : V → V → ℝ} (h : Lattice J z)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (p : ℝ) :
    hasOperator (oneNet J) p t 0 ∧ hasOperator (pairNet J) p t u ∧
      ∀ n : Bool → ℕ, (∀ s, n s ≤ Fintype.card V) →
        hasOperator (Hard.model J n) p t u ∧ firstMode (Hard.model J n) u := by
  refine ⟨operator_exists h.single_regular p ht le_rfl, operator_exists h.pair_regular p ht hu,
    fun n hn => ?_⟩
  let : Nonempty (Hard.Basis V n) := Hard.exists_basis hn
  have hr := Hard.graph_reg (J:=J) ⟨h.bin,h.sym,h.diag⟩ n
  exact ⟨operator_exists hr p ht hu, first_mode hr hu⟩

/-- No locality, sign or lower frequency bound is needed in the reflection comparison.
Only the last, non-binding, conclusion imposes nonnegative off-diagonal hopping and separate sources. -/
theorem signed_spectrum {Ω V : Type} [MeasurableSpace Ω] [Fintype V] [Nonempty V] (b : Reservoir Ω)
    (r : V → Source Ω) (J : V → V → ℝ) (hs : ∀ i j, J i j = J j i) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : u ≤ v) :
    let Δ := Spin.pairBinding b r J t
    represented (Spin.free Ω) b 0 0 ∧ (Spin.free Ω).bottom b 0 0 = 0 ∧
    represented (Spin.solo r J) b t 0 ∧ represented (Spin.solo (Spin.opposite r) J) b t 0 ∧
    (Spin.solo (Spin.opposite r) J).bottom b t 0 = (Spin.solo r J).bottom b t 0 ∧
    (∀ w, 0 ≤ w → represented (Spin.twin r J) b t w) ∧
    0 ≤ Δ 0 ∧ Δ 0 - u ≤ Δ u ∧ Δ u - (v-u) ≤ Δ v ∧ Δ v ≤ Δ u ∧
    ((∀ i j, i ≠ j → 0 ≤ J i j) → (∀ i x, 0 ≤ r i x) →
      (∀ i j, 2 * (∫ x, r i x * r j x ∂b.μ) ≤ u * point i j) → Δ u ≤ 0) := by
  have hp := Spin.slope (b:=b) r hs ht hu hv
  have hq := (Spin.slope (b:=b) r hs ht (le_refl 0) hu).1
  rw [sub_zero] at hq
  exact ⟨representation (Spin.free_control Ω) b le_rfl le_rfl,Spin.free_edge b,
    representation (Spin.solo_control r hs) b ht le_rfl,
    representation (Spin.solo_control (Spin.opposite r) hs) b ht le_rfl,Spin.parity_edge r J t,
    fun _ hw => representation (Spin.twin_control r hs) b ht hw,
    Spin.reflection r hs ht,hq,hp.1,hp.2,Spin.nonbinding r hs ht hu⟩

/-- Static cost u and instantaneous coefficient u - 2 p in cutoff units. -/
theorem spectral_bounds {V : Type} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] [Nonempty V] {J : V → V → ℝ} (h : Lattice J z)
    (hp : 0 ≤ p) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : u ≤ v) :
    0 ≤ binding J p t 0 ∧ binding J p t 0 - u ≤ binding J p t u ∧
    binding J p t u - (v-u) ≤ binding J p t v ∧ binding J p t v ≤ binding J p t u ∧
    (2*p ≤ u → binding J p t u ≤ 0) := by
  have g := h.binding_slope p ht hu hv
  exact ⟨h.binding_zero p ht, (h.binding_survives p ht hu).1, g.1, g.2, h.no_binding hp ht⟩

/-- The hopping threshold depends only on p, z, u and the tolerance. -/
theorem two_particle (hp : 1 < p) (hz : 0 ≤ z) (hu : 0 ≤ u) (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ (V : Type) [Fintype V] [Nontrivial V] [MeasurableSpace V]
      [MeasurableSingletonClass V] (J : V → V → ℝ), Lattice J z →
      |binding J p s (u*A p s)/A p s - max (2*z-u) 0| < ε := by
  filter_upwards [binding_uniform hp hz hu,
    (binding_limit hp z u).eventually (gt_mem_nhds he)] with s h hs V _ _ _ _ J hg
  exact (h V J hg).trans_lt hs

theorem pair_contact (hp : 1 < p) (hz : 0 ≤ z) (hu : 0 ≤ u)
    (hw : u ≠ 2*z) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (V : Type) [Fintype V] [Nontrivial V]
      [MeasurableSpace V] [MeasurableSingletonClass V] (J : V → V → ℝ), Lattice J z →
        contactWindow (pairNet J) p t (u*A p t) (d*A p t) 1
          (if u < 2*z then 1-ε else 0) (if u < 2*z then 1 else ε) := by
  exact pair_window hp hz hu hw he

theorem square_pairs (hp : 1 < p) (hu : 0 < u) (hw : u < 8) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < u*A p s ∧ u*A p s < 2*p ∧
      ∀ (L : ℕ) [NeZero L], 3 ≤ L → 0 < binding (square L) p s (u*A p s) ∧
        (∃ f : Square L × Square L → Packet (Square L) p, approximateGround (square L) s u δ f) ∧
        ∀ f : Square L × Square L → Packet (Square L) p,
          approximateGround (square L) s u δ f → |contact (square L) f - 1| < ε := by
  obtain ⟨δ,hd,h⟩ := square_contact hp hu.le hw he
  refine ⟨δ,hd,?_⟩
  filter_upwards [self_mem_nhdsWithin, square_binding hp hu hw,h] with s hs hb hc
  exact ⟨hb.1,hb.2.1,fun L _ hL =>
    ⟨hb.2.2 L hL,approximate_exists _ hp hs u hd,hc L hL⟩⟩

open Ohmic.Fock.Laplace

/-- Absolute convergence, deterministic bounds and removal of the auxiliary split. -/
theorem laplace_moments {b : ℝ} (hb : 1 < b) :
    (∀ d : ℝ, 0 < d →
      (∀ s : ℝ, 0 ≤ s → Laplace.R d s = Laplace.R (d * (1+s)) 0) ∧
      IntegrableOn (fun s => q b d * (Real.exp (b * Laplace.R d s) - 1)) (Ioi (0:ℝ)) ∧
      0 ≤ inverseMoment b d ∧ inverseMoment b d ≤ (b+1)/(b-1) ∧
      (2 < b → inverseMoment b d ≤ 1/(b-1) + b*(b+1)*d/((b-1)*(b-2)))) ∧
    Tendsto (inverseMoment b) (𝓝[>] 0) (𝓝 (1/(b-1))) ∧
    (2 < b →
      (∀ d : ℝ, 0 < d → IntegrableOn (fun s => s * (q b d * (Real.exp (b * Laplace.R d s) - 1)))
        (Ioi (0:ℝ))) ∧ Tendsto (inverseSquare b) (𝓝[>] 0) (𝓝 (1/((b-1)*(b-2))))) := by
  exact ⟨fun d hd => ⟨fun _ => R_dilate d, moment_integrable hb hd, moment_nn hb hd,
    moment_coarse hb hd, fun h => moment_fine h hd⟩,first_limit hb,fun h => second_limit h⟩

/-- All split frequencies above the one-particle hopping norm are allowed. -/
theorem finite_hopping {V : Type} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] [Nontrivial V] {J : V → V → ℝ} (h : Lattice J z)
    (hp : 1 < p) (ht : 0 < t) (hu : 0 ≤ u) (hz : 1 ≤ z) {d : ℝ} (hs : t*z < d) :
    0 < q p d ∧ q p d ≤ (3*d)^p ∧
    (4*z-u)/(1 + 4*z*t^2/((2*p-1)*(2*p-2))) - 2*z*(2*p-1)*
      (q p d/t + (inverseMoment (2*p) d + (z-1)*q p d*inverseMoment p d)/(1-z*t/d))
        ≤ binding J p t (u*A p t)/A p t := by
  have hd := (mul_pos ht (by linarith : 0 < z)).trans hs
  exact ⟨q_pos .., q_le (by linarith) hd, h.certified_exact hp ht hu hd hs hz⟩

theorem certificates (L : ℕ) [NeZero L] (h : 3 ≤ L) :
    (202598:ℝ)/100000 ≤ binding (square L) 2 (1/100000) (4*A 2 (1/100000)) / A 2 (1/100000) ∧
    (150705:ℝ)/100000 ≤ binding (square L) 4 (1/1000) (2*A 4 (1/1000)) / A 4 (1/1000) := by
  exact square_examples h

open Ohmic.Fock.Hard

/-- Both populations may vary with the size and with the hopping. -/
theorem canonical (hp : 1 < p) (hu : 0 ≤ u) (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ n : Bool → ℕ,
      (∀ i, n i ≤ L^2) → PerParticle (square L) n p s u ε := by
  exact particle_uniform hp hu he

theorem quarter_filling (hp : 1 < p) (hu : 0 ≤ u) (hs : u < 4) (he : 0 < ε) :
    (∀ (L : ℕ) [NeZero L], Even L → ∀ s d : ℝ, 0 < s → 0 < d →
      ∃ f : Basis (Square L) (equal (quarter L)) → Packet (Square L) p, Near (square L) s u d f) ∧
    (∃ d : ℝ, 0 < d ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ContactBound p s u d ((4-u)/(8-u)-ε)) ∧
    (u < Real.sqrt 10 - 3 → ∃ d : ℝ, 0 < d ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ContactBound p s u d (1-ε)) := by
  exact ⟨fun _ _ h _ _ ht hd => quarter_exists h hp ht u hd, quarter_lower hp hu hs he,
    fun hw => quarter_saturation hp hu hw he⟩

theorem balanced (hp : 1 < p) (hu : 0 ≤ u) (he : 0 < ε) :
    (∀ (L k : ℕ) [NeZero L], 0 < k → k ≤ L^2 → ∀ s d : ℝ, 0 < s → 0 < d →
      ∃ f : Basis (Square L) (equal k) → Packet (Square L) p, NearParticle (square L) s u d f) ∧
    (u < 8 → ∃ d : ℝ, 0 < d ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ (L : ℕ) [NeZero L], 3 ≤ L →
      ∀ k : ℕ, 0 < k → k ≤ L^2 → ∀ f : Basis (Square L) (equal k) → Packet (Square L) p,
        NearParticle (square L) s u d f →
          flatFraction L k u-ε < fraction (square L) f ∧ fraction (square L) f ≤ 1) ∧
    (u < Real.sqrt 10 - 3 → ∃ d : ℝ, 0 < d ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      ∀ (L : ℕ) [NeZero L], 4 ≤ L → Even L → ∀ k : ℕ, 0 < k → k ≤ L^2 →
      ∀ f : Basis (Square L) (equal k) → Packet (Square L) p,
        NearParticle (square L) s u d f → 1-ε < fraction (square L) f ∧ fraction (square L) f ≤ 1) ∧
    (8 < u → ∃ d : ℝ, 0 < d ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      ∀ (L : ℕ) [NeZero L], 4 ≤ L → Even L → ∀ k : ℕ, 0 < k → 2*k ≤ L^2 →
      ∀ f : Basis (Square L) (equal k) → Packet (Square L) p,
        NearParticle (square L) s u d f → 0 ≤ fraction (square L) f ∧ fraction (square L) f < ε) := by
  exact ⟨fun _ _ _ hk hv _ _ ht hd => particle_exists hk hv hp ht u hd,
    fun hw => density_contact hp hu hw he, fun hw => all_saturation hp hu hw he,
    fun hw => contact_zero hp hw he⟩

/-- The bounds include every state in the closed form domains. -/
theorem closed_canonical (hp : 1 < p) (hu : 0 ≤ u) (he : 0 < ε) :
    (u < 4 → ∃ d : ℝ, 0 < d ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ (L : ℕ) [NeZero L], 4 ≤ L → Even L →
      contactWindow (model (square L) (equal (quarter L))) p s (u*A p s)
        (A p s*d*Fintype.card (Square L)) (quarter L) ((4-u)/(8-u)-ε) 1) ∧
    (u < Real.sqrt 10 - 3 → ∃ d : ℝ, 0 < d ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ (L : ℕ) [NeZero L], 4 ≤ L → Even L →
      ∀ k : ℕ, 0 < k → k ≤ L^2 →
      contactWindow (model (square L) (equal k)) p s (u*A p s)
        (A p s*d*pop (equal k)) k (1-ε) 1) ∧
    (u < 8 → ∃ d : ℝ, 0 < d ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ (L : ℕ) [NeZero L], 3 ≤ L →
      ∀ k : ℕ, 0 < k → k ≤ L^2 →
      contactWindow (model (square L) (equal k)) p s (u*A p s)
        (A p s*d*pop (equal k)) k (flatFraction L k u-ε) 1) ∧
    (8 < u → ∃ d : ℝ, 0 < d ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ (L : ℕ) [NeZero L], 4 ≤ L → Even L →
      ∀ k : ℕ, 0 < k → 2*k ≤ L^2 →
      contactWindow (model (square L) (equal k)) p s (u*A p s)
        (A p s*d*pop (equal k)) k 0 ε) := by
  exact ⟨fun hw => quarter_window hp hu hw he, fun hw => saturated_window hp hu hw he,
    fun hw => density_window hp hu hw he, fun hw => repulsive_window hp hw he⟩
end

open Ohmic.Phase.Clock Ohmic.Phase.Clock.Dyson

/-- A sufficient condition for disorder involving the physical hopping h. -/
theorem high_temperature {m : Matter} {β : ℝ} (hm : m.Proper) (hb : 0 < β) (hu : β ≤ 1)
    (hγ : 3*β*m.d.γ ≤ 1) (hh : β*m.hopping*m.d.ν ≤ (1:ℝ)/2^57) :
    Micro.unscaled m β ∧ Micro.modesAt m β ∧ Hot.disordered (m.atBeta β) := by
  exact Hot.stated hm hb hu hγ hh

/-- A single-well grand canonical model with only one-particle hopping. -/
theorem pair_superfluid :
    ∃ (m : Matter) (T B a η r b C : ℝ), T ∈ Set.Ioo 0 1 ∧ 1 < B ∧ 2 ≤ m.d.ν ∧ 0 < m.d.U ∧
      499/1000 < a ∧ 0 < η ∧ η < 1/2048 ∧ 0 < r ∧ 133/100 < b ∧ 0 < C ∧
      Tendsto (fun n => (m.atCap n).hopping / m.w) atTop (𝓝 0) ∧
      ∀ n : ℕ, m.d.ν ≤ n → ∀ U : ℝ, 0 < U → U*n^2 ≤ m.d.U*m.d.ν^2 →
        let p := (m.atCap n).withU U
        Micro.microscopic p ∧
        (∀ β ∈ Set.Ioc 0 T, Micro.unscaled p β ∧ Micro.modesAt p β ∧ Hot.disordered (p.atBeta β)) ∧
        ∀ β ∈ Set.Icc 1 B,
          Micro.unscaled p β ∧ Micro.modesAt p β ∧ Micro.phase (p.atBeta β) a η r b C ∧
          Micro.rowOrder (p.atBeta β) a η := by
  obtain ⟨m,B,a,η,r,b,C,hB,hν,hU,ha,hη,hη',hr,hb,hC,ht,h⟩ := Micro.family
  obtain ⟨T,hT,h₀⟩ := Hot.common m
  refine ⟨m,T,B,a,η,r,b,C,hT,hB,hν,hU,ha,hη,hη',hr,hb,hC,ht,fun n hn U hu he => ?_⟩
  obtain ⟨hm,hs⟩ := h n hn U hu he
  have hp := hm.1.1
  refine ⟨hm,fun β hβ => ?_,hs⟩
  exact ⟨Micro.unscaled_of hp.low hβ.1,Micro.modesAt_of hp.low hβ.1,
    Hot.disorder (Hot.at_beta hp hβ.1 (hβ.2.trans hT.2.le) (h₀ β hβ).1 (h₀ β hβ).2)⟩

end Ohmic.Results
