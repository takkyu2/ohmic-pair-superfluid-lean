module

public import Mathlib

/-!
# Ohmic pairing
Finite-volume statements. The spectral comparison allows a general reservoir.
The quantitative asymptotics use a unit Ohmic cutoff.
-/

@[expose] public section
noncomputable section
open Classical MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ohmic.Scalars
/- Name the standard instances so their kernel references are independent
of the order of elaboration and of the file boundaries. -/
scoped instance two : Nat.AtLeastTwo 2 := inferInstance
scoped instance four : Nat.AtLeastTwo 4 := inferInstance
scoped instance (priority := high) scaling {X : Type} [MeasurableSpace X] :
    SMul ℝ≥0∞ (Measure X) := inferInstance
end Ohmic.Scalars
section
open scoped Ohmic.Scalars
namespace Ohmic

/- Signed worldlines on the unit time interval. -/
variable {V : Type} {M : ℕ} [Fintype V] [MeasurableSpace V]
abbrev State (V : Type) (M : ℕ) := V → Fin (M+1)
structure Word (V : Type) (M : ℕ) where
  n : ℕ
  start : State V M
  edge : Fin n → V × V
instance {V : Type} {M : ℕ} : MeasurableSpace (Word V M) := ⊤
abbrev Line (V : Type) (M : ℕ) := Word V M × (ℕ → ℝ)
def unitTime : Measure ℝ := volume.restrict (Ioo 0 1)
def jump (e : V × V) (j : V) : ℤ := (if e.2 = j then 1 else 0) - (if e.1 = j then 1 else 0)
def time (x : Line V M) (i : Fin x.1.n) : ℝ := x.2 i.val
def raw (x : Line V M) (s : ℝ) (j : V) : ℤ := (x.1.start j).val + ∑ i, if time x i < s then jump (x.1.edge i) j else 0
def state (x : Line V M) (s : ℝ) : State V M := fun j => ⟨min (raw x s j).toNat M, Nat.lt_succ_of_le (min_le_right ..)⟩
def occ (x : Line V M) (j : V) (s : ℝ) : ℝ := (state x s j).val
def legal (x : Line V M) : Prop :=
  (∀ i, time x i ∈ Ioo 0 1 ∧ (x.1.edge i).1 ≠ (x.1.edge i).2) ∧ Function.Injective (time x) ∧
  (∀ j, raw x 1 j = (x.1.start j).val) ∧ ∀ i j, raw x (time x i) j ∈ Icc (0 : ℤ) M
def winding (a : V × V → ℤ) (x : Line V M) : ℤ := ∑ i, a (x.1.edge i)
def boson (x : Line V M) (i : Fin x.1.n) : ℝ :=
  Real.sqrt (occ x (x.1.edge i).1 (time x i) * (occ x (x.1.edge i).2 (time x i) + 1))
def number (x : Line V M) : ℕ := ∑ j, (x.1.start j).val
def rate (M : ℕ) (β : ℝ) (t : V × V → ℝ) : ℝ := 4 * (1 + |β|) * (1 + ∑ e, |t e|) * (M + 1 : ℝ)
def single (N : ℕ) (β : ℝ) (t : V × V → ℝ) (U : State V M → ℝ) (x : Line V M) : ℝ :=
  if legal x ∧ number x = N then
    Real.exp (-(β * ∫ s, U (state x s) ∂unitTime)) * ∏ i, (β * t (x.1.edge i) * boson x i / rate M β t)
  else 0
def place (n : ℕ) (q : (State V M × (Fin n → V × V)) × (Fin n → ℝ)) : Line V M :=
  (⟨n, q.1.1, q.1.2⟩, fun k => if h : k < n then q.2 ⟨k,h⟩ else 0)
def clocks (V : Type) [MeasurableSpace V] (M n : ℕ) :
    Measure ((State V M × (Fin n → V × V)) × (Fin n → ℝ)) := Measure.count.prod (Measure.pi fun _ => unitTime)
def paths (V : Type) [MeasurableSpace V] (M : ℕ) (r : ℝ) : Measure (Line V M) :=
  Measure.sum fun n : ℕ => ENNReal.ofReal (r^n / n.factorial) • (clocks V M n).map (place n)
abbrev Index (V : Type) := V × ℝ × ℝ
def signal (p : Line V M × Index V) : ℝ :=
  occ p.1 p.2.1 p.2.2.1 -
    if 0 ≤ p.2.2.2 then occ p.1 p.2.1 p.2.2.2 else 0
def complementState (m : State V 1) : State V 1 := fun j => (m j).rev
namespace Bath
def wave (a u : ℝ) : ℝ := Real.exp (-a * u) + Real.exp (-a * (1-u))
def norm (a : ℝ) : ℝ := ∫ u, wave a u ∂unitTime
def kernel (a s t : ℝ) := wave a |s-t| / norm a
def mix (β : ℝ) (ρ : Measure ℝ) : Measure (ℝ × ℝ) :=
  ((ρ.prod (unitTime.prod unitTime)).withDensity fun p => ENNReal.ofReal (kernel (β * p.1) p.2.1 p.2.2)).map Prod.snd
def ohmic (α ωc : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun ω => ENNReal.ofReal (2 * α * Real.exp (-(ωc⁻¹) * ω))
theorem ohmic_mass {α ωc : ℝ} (ha : 0 ≤ α) (hc : 0 < ωc) :
    ohmic α ωc univ = ENNReal.ofReal (2*α*ωc) := by
  have hh := neg_lt_zero.mpr (inv_pos.mpr hc)
  rw [ohmic, withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_mul_Ioi hh 0).const_mul (2*α))
      (.of_forall fun x => mul_nonneg (by positivity) (Real.exp_nonneg _)),
    integral_const_mul, integral_exp_mul_Ioi hh, mul_zero, Real.exp_zero]
  congr 1
  field_simp
theorem ohmicFinite {α ωc : ℝ} (ha : 0 ≤ α) (hc : 0 < ωc) :
    IsFiniteMeasure (ohmic α ωc) := ⟨by rw [ohmic_mass ha hc]; exact ENNReal.ofReal_lt_top⟩
def bath (β : ℝ) (ρ : V → Measure ℝ) : Measure (Index V) :=
  ENNReal.ofReal (β/2) • Measure.sum fun j => (mix β (ρ j)).map (Prod.mk j)
end Bath
section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
def BM (f : X → ℝ) : Prop := Measurable f ∧ ∃ c : ℝ, 0 ≤ c ∧ ∀ x, |f x| ≤ c
namespace BM
variable {f g : X → ℝ}
theorem comp (hf : BM f) {a : Y → X} (ha : Measurable a) : BM (fun y => f (a y)) := by
  obtain ⟨c, hc, h⟩ := hf.2
  exact ⟨hf.1.comp ha, c, hc, fun _ => h _⟩
theorem const (c : ℝ) : BM (fun _ : X => c) := ⟨measurable_const, |c|, abs_nonneg _, fun _ => le_rfl⟩
theorem add (hf : BM f) (hg : BM g) : BM (fun x => f x + g x) := by
  obtain ⟨c, hc, h⟩ := hf.2
  obtain ⟨d, hd, k⟩ := hg.2
  exact ⟨hf.1.add hg.1, c + d, add_nonneg hc hd,fun x => (abs_add_le _ _).trans (add_le_add (h x) (k x))⟩
theorem neg (hf : BM f) : BM (fun x => -f x) := by
  obtain ⟨c, hc, h⟩ := hf.2
  exact ⟨hf.1.neg, c, hc, fun x => by simpa using h x⟩
theorem sub (hf : BM f) (hg : BM g) : BM (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg
end BM
def form (μ : Measure X) (K : X × X → ℝ) (f g : X → ℝ) : ℝ := ∫ p, f p.1 * g p.2 * K p ∂μ.prod μ
end
theorem BM.finite {X : Type*} [MeasurableSpace X] [Fintype X] [MeasurableSingletonClass X]
    (f : X → ℝ) : BM f :=
  ⟨measurable_of_countable _, ∑ x, |f x|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun x => Finset.single_le_sum (f := fun y => |f y|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ x)⟩
namespace Gram
variable {X I : Type*} [MeasurableSpace X] [MeasurableSpace I]
def cov (ν : Measure I) (F : X × I → ℝ) (p : X × X) : ℝ := ∫ i, F (p.1, i) * F (p.2, i) ∂ν
def damp (ν : Measure I) (F : X × I → ℝ) (f : X → ℝ) (x : X) : ℝ := f x * Real.exp (-(cov ν F (x,x)))
end Gram
open Bath
def overlap (x y : Line V M) : ℝ := ∫ q, occ x q.1 q.2 * occ y q.1 q.2 ∂(Measure.count.prod unitTime)
def influence (common : Bool) (β u : ℝ) (ρ : V → Measure ℝ) (p : Line V M × Line V M) : ℝ :=
  Real.exp (-(β*u) * overlap p.1 p.2 -
    ∫ i, (signal (p.1,i) + (if common then (1:ℝ) else -1) * signal (p.2,i))^2 ∂bath β ρ)
def sector (N : ℕ) (β : ℝ) (t : V × V → ℝ) (U : State V M → ℝ)
    (a : V × V → ℤ) (w : ℤ) (x : Line V M) : ℝ := if winding a x = w then single N β t U x else 0
def Mwind (common : Bool) (N : ℕ) (β u : ℝ) (ρ : V → Measure ℝ)
    (t : V × V → ℝ) (U : State V M → ℝ) (a : V × V → ℤ) (w v : ℤ) : ℝ :=
  form (paths V M (rate M β t)) (influence common β u ρ)
    (sector N β t U a w) (sector N β t U a v)
def reachable (N : ℕ) (β : ℝ) (t : V × V → ℝ) (U : State V M → ℝ)
    (a : V × V → ℤ) (w : ℤ) : Prop := 0 < paths V M (rate M β t) (Function.support (sector N β t U a w))
def quad (K : ℤ → ℤ → ℝ) (S : Finset ℤ) (c : ℤ → ℝ) : ℝ := ∑ w ∈ S, ∑ v ∈ S, c w * c v * K w v
def response (common : Bool) (N : ℕ) (β u : ℝ) (ρ : V → Measure ℝ)
    (t : V × V → ℝ) (U : State V M → ℝ) (a : V × V → ℤ) (b c : ℤ → ℝ) : ℝ :=
  form (paths V M (rate M β t)) (influence common β u ρ)
    (fun x => b (winding a x) * single N β t U x)
    (fun y => c (winding a y) * single N β t U y)
def Z1 (N : ℕ) (β : ℝ) (ρ : V → Measure ℝ) (t : V × V → ℝ)
    (U : State V M → ℝ) : ℝ := ∫ x, Gram.damp (bath β ρ) signal (single N β t U) x ∂paths V M (rate M β t)
def Z2 (N P : ℕ) (β u : ℝ) (ρ : V → Measure ℝ) (t : V × V → ℝ)
    (U : State V M → ℝ) : ℝ := form (paths V M (rate M β t)) (influence false β u ρ) (single N β t U) (single P β t U)
def moving (N : ℕ) (β : ℝ) (t : V × V → ℝ) (U : State V M → ℝ) : Prop :=
  0 < paths V M (rate M β t) {x | single N β t U x ≠ 0 ∧ x.1.n ≠ 0}
namespace Fourier
abbrev Matrix := ℤ → ℤ → ℝ
def phase (θ φ : ℝ) (w : ℤ × ℤ) := θ * w.1 + φ * w.2
def Z (K : Matrix) (θ φ : ℝ) := ∑' w : ℤ × ℤ, Real.cos (phase θ φ w) * K w.1 w.2
def FiniteMoments (K : Matrix) : Prop :=
  ∀ j k : ℕ, j ≤ 2 → k ≤ 2 → Summable (fun w : ℤ × ℤ => |(w.1:ℝ)^j * (w.2:ℝ)^k * K w.1 w.2|)
def logSlope (K : Matrix) (y : ℝ) := deriv (fun x => Real.log (Z K x y)) 0
def drag (K : Matrix) (β ℓ V : ℝ) := -(ℓ^2/(β*V))*deriv (logSlope K) 0
end Fourier
end Ohmic

/- Coherent variational energies, with a continuous bath and cutoff one. -/
namespace Ohmic.Route
variable {V : Type} {M n : ℕ}
def legalSteps [Fintype V] (N : ℕ) (t : V × V → ℝ)
    (m : State V M) (e : Fin n → V × V) : Prop :=
  (∑ j, (m j).val) = N ∧ (∀ i, (e i).1 ≠ (e i).2 ∧ t (e i) ≠ 0) ∧
  (∀ j, ∑ i, jump (e i) j = 0) ∧ ∀ (i : Fin n) (j : V), (m j).val + ∑ k, (if k < i then jump (e k) j else 0) ∈ Icc (0:ℤ) M
end Ohmic.Route
namespace Ohmic.Matched
variable {V : Type}
def commonMatrix [Fintype V] [MeasurableSpace V] (N : ℕ) (β u : ℝ) (ρ : V → Measure ℝ)
    (t : V × V → ℝ) (U W : State V 1 → ℝ) (a : V × V → ℤ) (w v : ℤ) : ℝ :=
  form (paths V 1 (rate 1 β t)) (influence true β u ρ)
    (sector N β t U a w) (sector N β t W a v)
end Ohmic.Matched
namespace Ohmic.Section
def principal (K : ℤ → ℤ → ℝ) (S : Finset ℤ) : Matrix S S ℝ := Matrix.of fun i j => K i j
def conclusion (K : ℤ → ℤ → ℝ) (S : Finset ℤ) (R : ℤ → Prop) (H : Prop) : Prop :=
  (principal K S).PosSemidef ∧ 0 ≤ (principal K S).det ∧
  (H → ((principal K S).PosDef ↔ ∀ w ∈ S, R w) ∧ (0 < (principal K S).det ↔ ∀ w ∈ S, R w))
end Ohmic.Section
namespace Ohmic.Level
open Real Bath
section
@[local instance 2100] theorem clockAction : ContinuousSMul ℝ ℝ := IsModuleTopology.toContinuousSMul ℝ ℝ
def Evol (f g : ℝ → ℝ) : Prop := AbsolutelyContinuousOnInterval f 0 1 ∧ ∀ᵐ t : ℝ, t ∈ Icc (0:ℝ) 1 → HasDerivAt f (g t) t
end
def prev (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  match n with
  | 0 => 0
  | m+1 => x m
def square (r : ℝ) (x : ℕ → ℝ) (n : ℕ) := (n+r^2)*x n + r*((n+1:ℝ)*x (n+1) + prev x n)
def driven (a : ℝ) (r : ℝ → ℝ) (x : ℝ → ℕ → ℝ) := ∀ n, Evol (fun t => x t n) (fun t => -a * square (r t) (x t) n)
def weight (x : ℕ → ℝ) (n : ℕ) := (n.factorial:ℝ) * x n ^ 2
def mass (x : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, weight x i
def bounded (x : ℝ → ℕ → ℝ) := ∃ C : ℝ, ∀ t ∈ Icc (0:ℝ) 1, ∀ n, mass (x t) n ≤ C
def solves (a : ℝ) (r : ℝ → ℝ) (A : ℝ → ℕ → ℕ → ℝ) :=
  ∀ j, driven a r (fun t => A t j) ∧ bounded (fun t => A t j) ∧ ∀ n, A 0 j n = if n = j then 1 else 0
abbrev times := unitTime.prod unitTime
def action (a : ℝ) (r : ℝ → ℝ) := ∫ p, kernel a p.1 p.2 * (r p.1 - r p.2)^2 ∂times
def modes (β : ℝ) (r : ℝ → ℝ) (A : ℝ → ℝ → ℕ → ℕ → ℝ) := ∀ ω : ℝ, 0 < ω → solves (β*ω) (fun t => r t / √ω) (A ω)
def logRatio (β : ℝ) (A : ℝ → ℝ → ℕ → ℕ → ℝ) (ω : ℝ) := Real.log ((1-exp (-(β*ω))) * ∑' n, A ω 1 n n)
variable {V : Type} {M : ℕ}
def charge (c : Bool) (x y : Line V M) (j : V) (s : ℝ) := occ x j s + (if c then (1:ℝ) else -1) * occ y j s
end Ohmic.Level
namespace Ohmic.Fock
variable {X Y : Type} {Ω : Type} [MeasurableSpace Ω]
abbrev Vec (X : Type) := X →₀ ℝ
def lin (v : Vec X) (f : X → ℝ) : ℝ := Finsupp.linearCombination ℝ f v
def br (K : X → Y → ℝ) (v : Vec X) (w : Vec Y) : ℝ := lin v fun x => lin w (K x)
structure Reservoir (Ω : Type) [MeasurableSpace Ω] where
  μ : Measure Ω
  finite : IsFiniteMeasure μ
  ω : Ω → ℝ
  meas : Measurable ω
  pos : ∀ i, 0 < ω i
structure Source (Ω : Type) [MeasurableSpace Ω] where
  val : Ω → ℝ
  bm : BM val
instance : CoeFun (Source Ω) (fun _ => Ω → ℝ) := ⟨Source.val⟩
@[ext] structure Cloud (b : Reservoir Ω) where
  val : Ω → ℝ
  bm : BM val
  reg : BM (fun i => (b.ω i)⁻¹ * val i)
instance {b : Reservoir Ω} : CoeFun (Cloud b) (fun _ => Ω → ℝ) := ⟨Cloud.val⟩
variable {b : Reservoir Ω}
def cov (f g : Cloud b) : ℝ := ∫ i, (b.ω i)⁻¹ * f i * g i ∂b.μ
def innerK (f g : Cloud b) : ℝ := Real.exp (-(cov f f)/2 - cov g g/2 + cov f g)
def shifted (r : Source Ω) (f : Cloud b) (i : Ω) := f i + r i
def energyK (r : Source Ω) (f g : Cloud b) : ℝ := (∫ i, shifted r f i * shifted r g i ∂b.μ) * innerK f g
namespace Chaos
open Real Finset
abbrev Wave (Ω : Type) := ∀ n : ℕ, (Fin n → Ω) → ℝ
def space (b : Reservoir Ω) (n : ℕ) : Measure (Fin n → Ω) := Measure.pi fun _ => b.μ
def one (f : Cloud b) (i : Ω) := f i / √(b.ω i)
def scale (f : Cloud b) (n : ℕ) := exp (-(cov f f)/2) / √(n.factorial:ℝ)
def basis (f : Cloud b) : Wave Ω := fun n x => scale f n * ∏ j, one f (x j)
def packet (v : Vec (Cloud b)) : Wave Ω := fun n x => lin v fun f => basis f n x
def cut (b : Reservoir Ω) (r : Source Ω) (X : Wave Ω) (n : ℕ)
    (p : Ω × (Fin n → Ω)) : ℝ := √(b.ω p.1) * √(n+1:ℝ) * X (n+1) (Fin.cons p.1 p.2) + r p.1 * X n p.2
def weight (b : Reservoir Ω) (n : ℕ) (x : Fin n → Ω) := 1 + ∑ j, b.ω (x j)
abbrev Sample (Ω : Type) := Σ n : ℕ, (Fin n → Ω)
def append (n : ℕ) (x : Fin n → Ω) : Sample Ω := ⟨n,x⟩
def joined (b : Reservoir Ω) : Measure (Sample Ω) := Measure.sum fun n => (space b n).map (append n)
def lift (b : Reservoir Ω) (X : Wave Ω) (p : Sample Ω) := √(weight b p.1 p.2) * X p.1 p.2
abbrev Shuffle := ∀ n : ℕ, Equiv.Perm (Fin n)
def rotate (e : Shuffle) (p : Sample Ω) : Sample Ω := append p.1 (p.2 ∘ e p.1)
end Chaos
section
variable {V : Type} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
def spectrum : Measure ℝ := Bath.ohmic (1/2) 1
instance : IsFiniteMeasure spectrum := Bath.ohmicFinite (by norm_num) (by norm_num)
def medium (V : Type) [Fintype V] [MeasurableSpace V] (p : ℝ) : Reservoir (V × ℝ) where
  μ := ENNReal.ofReal p • (Measure.count.prod spectrum)
  finite := by
    rw [isFiniteMeasure_iff, smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  ω i := if 0 < i.2 then i.2 else 1
  meas := Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    measurable_snd measurable_const
  pos i := by split <;> first | assumption | norm_num
abbrev Label (V : Type) [Fintype V] [MeasurableSpace V] (p : ℝ) := Cloud (medium V p)
abbrev Packet (V : Type) [Fintype V] [MeasurableSpace V] (p : ℝ) := Vec (Label V p)
def charge (r : V → ℝ) : Source (V × ℝ) := ⟨fun i => r i.1,(BM.finite r).comp measurable_fst⟩
end
structure Net (V C : Type) where
  r : C → V → ℝ
  B : C → C → ℝ
  D : C → ℝ
namespace Net
variable {V C : Type} [Fintype V] [Fintype C] (T : Net V C)
def point {X : Type} (i j : X) : ℝ := if i = j then 1 else 0
def block (i j : C) := if T.r i = T.r j then (1:ℝ) else 0
def neutral (i j k : C) := T.B i j * T.B i k * T.block j k
def scalarNorm (a : C → ℝ) := ∑ j, a j ^ 2
def scalarCost (a : C → ℝ) := ∑ j, T.D j * a j ^ 2
def scalarHop (a : C → ℝ) := ∑ i, ∑ j, ∑ k, T.neutral i j k * (a j * a k)
def effective (u : ℝ) (a : C → ℝ) := u*T.scalarCost a - T.scalarHop a
def A (p h : ℝ) := h^2/(2*p-1)
def effectiveSet (T : Net V C) (u : ℝ) : Set ℝ := {e | ∃ a : C → ℝ, 0 < scalarNorm a ∧ T.effective u a / scalarNorm a = e}
def effectiveEdge (T : Net V C) (u : ℝ) := sInf (T.effectiveSet u)
variable [MeasurableSpace V] {p : ℝ}
def size {Ω : Type} [MeasurableSpace Ω] {b : Reservoir Ω} (v : C → Vec (Cloud b)) := ∑ i, br innerK (v i) (v i)
def penalty (v : C → Packet V p) := ∑ i, T.D i * br innerK (v i) (v i)
def kinetic (v w : C → Packet V p) := ∑ i, ∑ j, T.B i j * br innerK (v i) (w j)
variable [MeasurableSingletonClass V]
def fieldEnergy (v : C → Packet V p) := ∑ i, br (energyK (charge (T.r i))) (v i) (v i)
def energy (h U : ℝ) (v : C → Packet V p) := T.fieldEnergy v + U * T.penalty v - h * T.kinetic v v
def quotients (p h U : ℝ) : Set ℝ := {x | ∃ v : C → Packet V p, 0 < size v ∧ T.energy h U v / size v = x}
def bottom (p h U : ℝ) := sInf (T.quotients p h U)
end Net
open Net
section
variable {V : Type} [Fintype V] {p : ℝ} [MeasurableSpace V] [MeasurableSingletonClass V]
structure Lattice (J : V → V → ℝ) (z : ℝ) : Prop where
  bin : ∀ i j, J i j = 0 ∨ J i j = 1
  diag : ∀ i, J i i = 0
  sym : ∀ i j, J i j = J j i
  row : ∀ i, ∑ j, J i j = z
def oneNet (J : V → V → ℝ) : Net V V := ⟨point,J,fun _ => 0⟩
def pairNet (J : V → V → ℝ) : Net V (V × V) where
  r i := fun j => point i.1 j - point i.2 j
  B i k := (if i.2 = k.2 then J i.1 k.1 else 0) + (if i.1 = k.1 then J i.2 k.2 else 0)
  D i := point i.1 i.2
def binding (J : V → V → ℝ) (p t U : ℝ) := 2 * (oneNet J).bottom p t 0 - (pairNet J).bottom p t U
abbrev Square (L : ℕ) := ZMod L × ZMod L
def steps (L : ℕ) : Finset (Square L) := {(1,0),(-1,0),(0,1),(0,-1)}
def square (L : ℕ) (x y : Square L) : ℝ := if y - x ∈ steps L then 1 else 0
def contact (J : V → V → ℝ) (v : V × V → Packet V p) := (pairNet J).penalty v / size v
def approximateGround (J : V → V → ℝ) (t u δ : ℝ) (v : V × V → Packet V p) : Prop :=
  0 < size v ∧ (pairNet J).energy t (u*A p t) v ≤
    ((pairNet J).bottom p t (u*A p t) + δ*A p t) * size v
end

/- Each species has its own hard core. -/
namespace Hard
variable {V : Type} [Fintype V] {n : Bool → ℕ} {p : ℝ} {k : ℕ}
abbrev Bits (V : Type) := Bool → V → Bool
def totals (x : Bits V) (s : Bool) : ℕ := ∑ i, (x s i).toNat
abbrev Basis (V : Type) [Fintype V] (n : Bool → ℕ) := {x : Bits V // totals x = n}
def N (x : Basis V n) (s : Bool) (i : V) : ℝ := (x.val s i).toNat
def spin (x : Basis V n) (i : V) := N x true i - N x false i
def pairs (x : Basis V n) := ∑ i, N x true i * N x false i
def change (x : Basis V n) (s : Bool) (i j : V) : Basis V n :=
  ⟨fun r => if r = s then (x.val s) ∘ Equiv.swap i j else x.val r, by
    funext r
    refine Eq.trans ?_ (congrFun x.property r)
    by_cases h : r = s
    · subst r
      simpa [totals] using Equiv.sum_comp (Equiv.swap i j) (fun l => (x.val s l).toNat)
    · simp [totals,h]⟩
def live (x : Basis V n) (s : Bool) (i j : V) : Prop := x.val s i = true ∧ x.val s j = false
def factor (J : V → V → ℝ) (x : Basis V n) (s : Bool) (i j : V) : ℝ := if live x s i j then J i j else 0
def single (J : V → V → ℝ) (x y : Basis V n) (s : Bool) (i j : V) := factor J x s i j * point (change x s i j) y
def hopping (J : V → V → ℝ) (x y : Basis V n) := ∑ s, ∑ i, ∑ j, single J x y s i j
def model (J : V → V → ℝ) (n : Bool → ℕ) : Net V (Basis V n) := ⟨spin,hopping J,pairs⟩
def equal (k : ℕ) : Bool → ℕ := fun _ => k
def quarter (L : ℕ) := L^2/4
scoped instance (priority := high) basisFinite (V : Type) [Fintype V] (n : Bool → ℕ) :
    Fintype (Basis V n) := inferInstance
variable [MeasurableSpace V] [MeasurableSingletonClass V]
def pop (n : Bool → ℕ) := (n true:ℝ)+n false
def PerParticle (J : V → V → ℝ) (n : Bool → ℕ) (p t u ε : ℝ) :=
  |(model J n).bottom p t (u*A p t) - A p t*(model J n).effectiveEdge u| ≤
    A p t*ε*pop n
def Near (J : V → V → ℝ) (t u δ : ℝ) (v : Basis V n → Packet V p) :=
  0 < size v ∧ (model J n).energy t (u*A p t) v ≤
    ((model J n).bottom p t (u*A p t) + A p t*δ*Fintype.card V) * size v
def fraction (J : V → V → ℝ) (v : Basis V (equal k) → Packet V p) := (model J (equal k)).penalty v / (k*size v)
def ContactBound (p t u δ a : ℝ) :=
  ∀ (L : ℕ) [NeZero L], 4 ≤ L → Even L →
    ∀ v : Basis (Square L) (equal (quarter L)) → Packet (Square L) p,
      Near (square L) t u δ v → a < fraction (square L) v ∧ fraction (square L) v ≤ 1
end Hard
namespace Hard
variable {V : Type} [Fintype V] {n : Bool → ℕ} {p : ℝ} [MeasurableSpace V] [MeasurableSingletonClass V]
def NearParticle (J : V → V → ℝ) (t u δ : ℝ) (v : Basis V n → Packet V p) :=
  0 < size v ∧ (model J n).energy t (u*A p t) v ≤
    ((model J n).bottom p t (u*A p t) + A p t*δ*pop n) * size v
def flatFraction (L k : ℕ) (u : ℝ) := 1 - 16*((k:ℝ)-1)/(((L:ℝ)^2-1)*(8-u))
end Hard
namespace Laplace
def decay (s x : ℝ) : ℝ := Real.exp (-(1+s)*x)
def R (d s : ℝ) : ℝ := ∫ x in Ioi d, decay s x / x
def q (b d : ℝ) := Real.exp (-(b * R d 0))
def inverseMoment (b d : ℝ) := ∫ s in Ioi (0:ℝ), q b d * (Real.exp (b * R d s) - 1)
def inverseSquare (b d : ℝ) := ∫ s in Ioi (0:ℝ), s * (q b d * (Real.exp (b * R d s) - 1))
end Laplace
end Ohmic.Fock
namespace Ohmic.Fock
open Net
abbrev Net.Family (C : Type) {Ω : Type} [MeasurableSpace Ω] (b : Reservoir Ω) := C → Vec (Cloud b)
structure Spin (Ω C : Type) [MeasurableSpace Ω] where
  r : C → Source Ω
  B : C → C → ℝ
  D : C → ℝ
namespace Spin
variable {Ω C V : Type} [MeasurableSpace Ω] [Fintype C] [Fintype V] {b : Reservoir Ω} (T : Spin Ω C)
def penalty (v : Family C b) := ∑ i, T.D i * br innerK (v i) (v i)
def kinetic (v w : Family C b) := ∑ i, ∑ j, T.B i j * br innerK (v i) (w j)
def fieldEnergy (v : Family C b) := ∑ i, br (energyK (T.r i)) (v i) (v i)
def energy (t U : ℝ) (v : Family C b) := T.fieldEnergy v + U * T.penalty v - t * T.kinetic v v
def quotients (b : Reservoir Ω) (t U : ℝ) : Set ℝ := {x | ∃ v : Family C b, 0 < size v ∧ T.energy t U v / size v = x}
def bottom (b : Reservoir Ω) (t U : ℝ) := sInf (T.quotients b t U)
def solo (r : V → Source Ω) (J : V → V → ℝ) : Spin Ω V := ⟨r,J,fun _ => 0⟩
def twin (r : V → Source Ω) (J : V → V → ℝ) : Spin Ω (V × V) where
  r i := ⟨fun x => r i.1 x - r i.2 x,(r i.1).bm.sub (r i.2).bm⟩
  B := (pairNet J).B
  D i := point i.1 i.2
def opposite (r : V → Source Ω) (i : V) : Source Ω := ⟨fun x => -r i x,(r i).bm.neg⟩
def free (Ω : Type) [MeasurableSpace Ω] : Spin Ω Unit := solo (fun _ => ⟨fun _ => 0,BM.const 0⟩) (fun _ _ => 0)
def pairBinding (b : Reservoir Ω) (r : V → Source Ω) (J : V → V → ℝ) (t u : ℝ) :=
  2*(solo r J).bottom b t 0 - (twin r J).bottom b t u
end Spin
def Net.coupled {V C : Type} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V] (T : Net V C) :
    Spin (V × ℝ) C := ⟨fun i => charge (T.r i),T.B,T.D⟩
namespace Friedrichs
open scoped InnerProductSpace
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
/-- Real spectral parameters with no everywhere defined bounded two-sided inverse. -/
def realSpectrum (A : Y →ₗ.[ℝ] Y) : Set ℝ :=
  {z | ¬ ∃ B : Y →L[ℝ] Y, (∀ y, ∃ x : A.domain, (x:Y) = B y ∧ A x - z • (x:Y) = y) ∧
    ∀ x : A.domain, B (A x - z • (x:Y)) = (x:Y)}
def firstMode {V C : Type} [Fintype V] [Fintype C] (T : Net V C) (u : ℝ) : Prop :=
  (∀ b, T.effectiveEdge u * scalarNorm b ≤ T.effective u b) ∧
  ∃ a : C → ℝ, (∀ j, 0 ≤ a j) ∧ scalarNorm a = 1 ∧ T.effective u a = T.effectiveEdge u ∧
    ∀ j, (∑ k, ((if j = k then u*T.D j else 0) - ∑ i, T.neutral i j k) * a k) =
      T.effectiveEdge u * a j
variable {Ω C : Type} [MeasurableSpace Ω] [Fintype C]
variable {V : Type} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
def closedData (T : Net V C) (p t U : ℝ) : Set (ℝ × ℝ × ℝ) :=
  closure (Set.range fun v : C → Packet V p => (size v,T.energy t U v,T.penalty v))
/-- The energy allowance is absolute. The contact count is divided by k times the norm squared. -/
def contactWindow {V C : Type} [Fintype V] [Fintype C] [MeasurableSpace V] [MeasurableSingletonClass V]
    (T : Net V C) (p t U δ k a b : ℝ) : Prop :=
  ∀ z E D : ℝ, (z,E,D) ∈ closedData T p t U → 0 < z → E < (T.bottom p t U + δ) * z → a ≤ D / (k*z) ∧ D / (k*z) ≤ b
def closedJoint (T : Spin Ω C) (ρ : Reservoir Ω) (t U : ℝ) : Set (ℝ × ℝ × ℝ) :=
  closure (Set.range fun v : Family C ρ => (size v,T.energy t U v,T.penalty v))
def represented (T : Spin Ω C) (ρ : Reservoir Ω) (t U : ℝ) : Prop :=
  let e := T.bottom ρ t U
  ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F) (_ : CompleteSpace F)
    (Y : Type) (_ : NormedAddCommGroup Y) (_ : InnerProductSpace ℝ Y) (_ : CompleteSpace Y)
    (i : (Family C ρ) →ₗ[ℝ] F) (J : F →L[ℝ] Y) (A : Y →ₗ.[ℝ] Y) (B : Y →L[ℝ] Y),
    DenseRange i ∧ Function.Injective J ∧ DenseRange J ∧
    (∀ v, ‖J (i v)‖^2 = size v) ∧ (∀ v, ‖i v‖^2 = T.energy t U v + (1-e) * size v) ∧ (∀ v, ‖B (J (i v))‖^2 = T.penalty v) ∧
    (∀ x : F, (‖J x‖^2, ‖x‖^2 + (e-1) * ‖J x‖^2, ‖B (J x)‖^2) ∈ closedJoint T ρ t U) ∧
    (∀ x y : Y, (∃ z : A.domain, (z:Y) = x ∧ A z = y) ↔
      ∃ v : F, J v = x ∧ ∀ w : F, ⟪y,J w⟫_ℝ = ⟪v,w⟫_ℝ + (e-1) * ⟪J v,J w⟫_ℝ) ∧
    IsSelfAdjoint A ∧ IsLeast (realSpectrum A) e
def hasOperator (N : Net V C) (p t U : ℝ) : Prop := represented N.coupled (medium V p) t U
end Friedrichs
end Ohmic.Fock

/- The tori and seams in the grand canonical result. -/
namespace QXY
variable {n : ℕ}
abbrev side (n : ℕ) := n + 4
abbrev Coord (n : ℕ) := ZMod (side n)
abbrev Site (n : ℕ) := Coord n × Coord n
abbrev Bond (n : ℕ) := Site n × Bool
def coord (i : Bool) (x : Site n) : Coord n := if i then x.2 else x.1
def step (i : Bool) : Site n := if i then (0, 1) else (1, 0)
def tip (e : Bond n) : Site n := e.1 + step e.2
def rad (z : Coord n) : ℕ := min z.val (side n - z.val)
def R (x : Site n) : ℕ := max (rad x.1) (rad x.2)
namespace Ray
def column (n : ℕ) : Coord n := ((side n - 1:ℕ) : Coord n)
def bit (p : Prop) : ℝ := if p then 1 else 0
end Ray
end QXY
namespace Ohmic.Phase
open QXY QXY.Ray Finset
def dip {V : Type} [DecidableEq V] (x y a : V) : ℤ := (if a = x then 1 else 0) - (if a = y then 1 else 0)
def flowCharge {V E : Type} [DecidableEq V] (b : E → V × V) (e : E) := dip (b e).1 (b e).2
def tally {E : Type} [Fintype E] (a j : E → ℤ) := ∑ e, j e * a e
namespace Planar
def steps (n : ℕ) (e : Bond n) : Site n × Site n := (e.1,tip e)
def crossing (n : ℕ) (i : Bool) (e : Bond n) : ℤ := if e.2 = i ∧ coord i e.1 = column n then 1 else 0
end Planar
namespace Cube
variable {n : ℕ}
abbrev Triple (A : Type) := A × A × A
abbrev Vertex (n : ℕ) := Triple (Coord n)
abbrev Axis := Option Bool
abbrev Edge (n : ℕ) := Vertex n × Axis
def unit : Axis → Vertex n
  | none => (1,0,0)
  | some false => (0,1,0)
  | some true => (0,0,1)
def steps (n : ℕ) (e : Edge n) := (e.1 - unit e.2,e.1)
end Cube
variable {V E : Type} [Fintype V] [Fintype E]
def net (A : E → V → ℤ) (j : E → ℤ) (x : V) := ∑ e, j e * A e x
def duo (q : V → ℤ) (x : V × Bool) := q x.1
namespace Thin
variable [DecidableEq E] [DecidableEq V]
def incident (H : E → Finset V) (v : V) := Finset.univ.filter (fun e => v ∈ H e)
end Thin
end Ohmic.Phase

/- A symmetric single well, cap ν per species. -/
namespace Ohmic.Phase.Clock
open QXY QXY.Ray Finset
def strength (b : ℕ) := (b:ℝ)^4
def strong (b : ℕ) := 4 * strength b
structure Well where
  ν : ℕ
  γ : ℝ
  U : ℝ
namespace Well
variable (d : Well)
structure Proper : Prop where
  room : 2 ≤ d.ν
  warm : 0 < d.γ
  repels : 0 < d.U
  small : d.U * d.ν^2 < d.γ
def shape (d : Well) (i j : ℝ) := d.γ * (((d.ν:ℝ)-1-i)^2 + ((d.ν:ℝ)-1-j)^2) + d.U * i * j
def space (H : ℕ) := (range H) ×ˢ (range H)
def scale (d : Well) (β : ℝ) : Well := ⟨d.ν,β*d.γ,β*d.U⟩
end Well
structure Matter where
  b : ℕ
  blocks : 0 < b
  J : ℝ
  w : ℝ
  d : Well
  C : ℝ
namespace Matter
variable (m : Matter)
def hopping := m.J * strong m.b / m.d.ν
def alpha := m.C ^ 2 / (2*m.w)
structure Proper : Prop where
  well : m.d.Proper
  jump : 0 < m.J
  low : 0 < m.w
  high : m.w ≤ 1/2
  cp : 0 < m.C
def atBeta (m : Matter) (β : ℝ) : Matter := ⟨m.b,m.blocks,β*m.J,β*m.w,m.d.scale β,Real.sqrt β * m.C⟩
end Matter
def Matter.atCap (m : Matter) (n : ℕ) : Matter := {m with d := {m.d with ν := n}}
def Matter.withU (m : Matter) (U : ℝ) : Matter := { m with d := {m.d with U := U} }
abbrev Minima := ℕ × ℕ
def baseHole (m : Minima) (s : Bool) := if s then m.1 else m.2
abbrev Mark := Bool × Bool
def orient (b : Bool) : ℤ := if b then 1 else -1
def hop (s : Bool) (m : Mark) : ℤ := if m.1 = s then orient m.2 else 0
namespace Dyson
variable {k : ℕ}
def singleWell (m : Matter) : Prop :=
  m.Proper ∧ 0 < m.hopping ∧ 0 < m.alpha ∧ 2*m.alpha*m.w = m.C^2 ∧ m.d.U < 4*m.alpha*m.w ∧
  (∀ i j : ℝ, i ≠ 0 ∨ j ≠ 0 → 0 < m.d.γ*(i^2+j^2)+m.d.U*i*j) ∧
  (∀ i j : ℝ, m.d.shape (i+1) (j+1) + m.d.shape i j -
      m.d.shape (i+1) j - m.d.shape i (j+1) = m.d.U) ∧
  ∀ i j : ℕ, i+1 ≠ m.d.ν ∨ j+1 ≠ m.d.ν → m.d.shape ((m.d.ν:ℝ)-1) ((m.d.ν:ℝ)-1) < m.d.shape i j
def older (u : Fin k → ℝ) (s : ℝ) := univ.filter (fun i => u i < s)
def before (u : Fin k → ℝ) (i : Option (Fin k)) : Finset (Fin k) := i.elim univ fun j => older u (u j)
def after (u : Fin k → ℝ) (j : Fin k) := insert j (older u (u j))
abbrev Counts (k : ℕ) := Bool → Finset (Fin k) → ℤ
def legal (d : Well) (u : Fin k → ℝ) (N : Counts k) := ∀ s j, 0 ≤ N s (before u j) ∧ N s (before u j) ≤ (d.ν:ℤ)
def difference (Z : Counts k) (S : Finset (Fin k)) : ℝ := ↑(Z true S - Z false S)
def potential (d : Well) (u : Fin k → ℝ) (N : Counts k) :=
  Real.exp (-(∫ s, d.shape (N true (older u s)) (N false (older u s)) ∂unitTime))
def root (d : Well) (N : Counts k) (s : Bool) (S T : Finset (Fin k)) := Real.sqrt ((max (N s S) (N s T) : ℤ) / (d.ν:ℝ))
def closure (d : Well) (N : Counts k) (s : Bool) := if N s ∅ = N s univ then 1 else root d N s ∅ univ
def ends (d : Well) (N : Counts k) := closure d N true * closure d N false
def cubeTime (k : ℕ) : Measure (Fin k → ℝ) := Measure.pi fun _ => unitTime
section
variable {I E V : Type}
abbrev Listing (I : Type) (k : ℕ) := Fin k → I × Mark
def indexOf {k : ℕ} (r : Listing I k) (i) := (r i).1
abbrev Events (E : Type) := Σ k, Listing E k
abbrev Current (E : Type) := E → Bool → ℤ
def rise (A : E → V → ℤ) (l : Listing E k) (v : V) (s : Bool) (S : Finset (Fin k)) :=
  ∑ i ∈ S, hop s (l i).2 * A (indexOf l i) v
variable [DecidableEq E]
def current (l : Listing E k) : Current E := fun e s => ∑ i, if indexOf l i = e then hop s (l i).2 else 0
variable [Fintype E]
def divergence (A : E → V → ℤ) (j : Current E) (v : V) (s : Bool) := net A (fun e => j e s) v
end
section
variable {V E : Type}
def corners [DecidableEq V] (b : E → V × V) (e : E) : Finset V := {(b e).1,(b e).2}
end
section
variable {E V I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    [DecidableEq I] [Fintype I] {n : ℕ}
def planeB (n : ℕ) := corners (Planar.steps n)
def planeA (n : ℕ) := flowCharge (Planar.steps n)
def solidB (n : ℕ) := corners (Cube.steps n)
def solidA (n : ℕ) := flowCharge (Cube.steps n)
def xyz (i : Cube.Axis) (v : Cube.Vertex n) : Coord n := i.elim v.1 (fun s => if s then v.2.2 else v.2.1)
def distance (π : I → V → Coord n) (x y : V) := ∑ i, rad (π i y - π i x)
def seamAt (b : E → V × V) (dir : E → I) (π : I → V → Coord n) (i : I) (e : E) : ℤ :=
  if dir e = i ∧ π i (b e).1 = QXY.Ray.column n then 1 else 0
def seam3 (n : ℕ) (i : Cube.Axis) := seamAt (Cube.steps n) Prod.snd xyz i
def j (a : Events E) := current a.2
variable (A : E → V → ℤ)
def balance (z : Current E) (i : V × Bool) := divergence A z i.1 i.2
def D (a : Events E) := balance A (j a)
def phaseStep (s : Bool) (v : Mark) : ℤ := hop true v + orient s * hop false v
def peierls {k : ℕ} (s : Bool) (a : E → ℤ) (t : ℝ) (l : Listing E k) :=
  ∏ i, Complex.exp ((t:ℂ) * ((phaseStep s (l i).2 * a (indexOf l i) : ℤ):ℂ) * Complex.I)
def channel (s : Bool) (r : Bool → ℤ) := r true + orient s * r false
def axial (s : Bool) (z : Current E) (e : E) := channel s (z e)
def wind (s : Bool) (a : E → ℤ) (z : Current E) := tally a (axial s z)
def W (s : Bool) (a : E → ℤ) (z : Current E) : ℝ := wind s a z
def rateBox (d n : ℕ) := (QXY.side n:ℝ)^d * (1/2:ℝ)^(n+3)
def one (s : Bool) (v : V → ℤ) (i : V × Bool) : ℤ := if i.2 = s then v i.1 else 0
def offMean (G : V → V → ℝ) (x : V) := (∑ y, if y=x then 0 else G x y) / Fintype.card V
end
variable {Y : Type}
def cosine (w X : Y → ℝ) (t : ℝ) := ∑' a, w a * Real.cos (t * X a)

/- Physical initial occupancies, unscaled hop matrix elements and normalized insertions. -/
namespace Micro
def fromStart (Z : Counts k) (m : Minima) : Counts k := fun s S => (baseHole m s : ℤ) + Z s S
def action (m : Matter) (u : Fin k → ℝ) (N : Counts k) :=
  (∫ p, (difference N (older u p.1) - difference N (older u p.2))^2
    ∂Bath.mix 1 (Bath.ohmic m.alpha m.w)) / 2
def bareSite (m : Matter) (i j : ℝ) := m.d.shape i j + (2*m.alpha*m.w)*(i-j)^2
def microscopic (m : Matter) : Prop :=
  singleWell m ∧ Bath.ohmic m.alpha m.w Set.univ = ENNReal.ofReal (2*m.alpha*m.w) ∧
  (∀ i j, bareSite m (i+1) (j+1) + bareSite m i j - bareSite m (i+1) j -
    bareSite m i (j+1) = m.d.U - 4*m.alpha*m.w) ∧ ∀ (k : ℕ) (u : Fin k → ℝ) (i : Minima), action m u (fromStart 0 i) = 0
def modesAt (p : Matter) (β : ℝ) : Prop :=
  ∀ (k : ℕ) (u : Fin k → ℝ) (N : Counts k),
    let D := fun s => difference N (older u s)
    (∃ A, Level.modes β D A) ∧ ∀ A, Level.modes β D A →
      Integrable (Level.logRatio β A) (Bath.ohmic p.alpha p.w) ∧
      (∫ ω, Level.logRatio β A ω ∂Bath.ohmic p.alpha p.w) = -action (p.atBeta β) u N
def unscaled (m : Matter) (β : ℝ) : Prop :=
  (m.atBeta β).hopping = β*m.hopping ∧ (m.atBeta β).alpha = m.alpha ∧
  (∀ i j, (m.atBeta β).d.shape i j = β*m.d.shape i j ∧ bareSite (m.atBeta β) i j = β*bareSite m i j) ∧
  ∀ (k : ℕ) (u : Fin k → ℝ) (N : Counts k),
    action (m.atBeta β) u N = β/2 *
      ∫ p, (difference N (older u p.1) - difference N (older u p.2))^2
        ∂Bath.mix β (Bath.ohmic m.alpha m.w)
section
variable {E : Type} [DecidableEq E]
def factor (N : Counts k) (s : Bool) (S T : Finset (Fin k)) := Real.sqrt ((max (N s S) (N s T) : ℤ) : ℝ)
def jumps {k : ℕ} (u : Fin k → ℝ) (l : Listing E k) (S : Finset E) (N : Counts k) :=
  ∏ i, if indexOf l i ∈ S then factor N (l i).2.1 (older u (u i)) (after u i) else 1
end
variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (H : E → Finset V) (A : E → V → ℤ)
def siteTrace {k : ℕ} (m : Matter) (v : V) (l : Listing E k) (u : Fin k → ℝ) :=
  ∑ i ∈ Well.space (m.d.ν+1),
    let N := fromStart (rise A l v) i
    (if legal m.d u N then
      potential m.d u N * ends m.d N * jumps u l (Thin.incident H v) N else 0) *
      Real.exp (-action m u N)
def weight (m : Matter) (l : Events E) := m.hopping ^ l.1 / l.1.factorial * ∫ u, ∏ v, siteTrace H A m v l.2 u ∂cubeTime l.1
def support (q : V × Bool → ℤ) := ∀ i, |q i| ≤ 1
def term (m : Matter) (q : V × Bool → ℤ) (l : Events E) := weight H A m l * bit (D A l + q = 0)
def mass (m : Matter) (q : V × Bool → ℤ) := ∑' l, term H A m q l
def ratio (m : Matter) (q : V × Bool → ℤ) := mass H A m q / mass H A m 0
def pairCorr (m : Matter) (x y : V) := ratio H A m (duo (dip x y))
def singleCorr (m : Matter) (s : Bool) (x y : V) := ratio H A m (one s (dip x y))
def meanValue (m : Matter) (F : Current E → ℝ) := (∑' l, term H A m 0 l * F (j l)) / mass H A m 0
def variance (m : Matter) (s : Bool) (a : E → ℤ) := meanValue H A m (fun z => (W s a z)^2)
def prob (m : Matter) (s : Bool) (a : E → ℤ) := meanValue H A m (fun z => bit (wind s a z ≠ 0))
def modulus (m : Matter) (n : ℕ) (s : Bool) (a : E → ℤ) := (QXY.side n:ℝ)^2 / (Fintype.card V:ℝ) * variance H A m s a
def realZ (m : Matter) (s : Bool) (a : E → ℤ) := cosine (term H A m 0) (fun l => W s a (j l))
def energy (m : Matter) (s : Bool) (a : E → ℤ) (t : ℝ) := -Real.log (realZ H A m s a t)
def peierlsTerm (m : Matter) (s : Bool) (a : E → ℤ) (t : ℝ) (l : Events E) := (term H A m 0 l:ℂ) * peierls s a t l.2
def law (m : Matter) : Prop :=
  0 < mass H A m 0 ∧ ∀ q, support q →
    Summable (term H A m q) ∧ (∀ l, 0 ≤ term H A m q l) ∧
    ∀ l : Events E, D A l + q = 0 → Integrable (fun u => ∏ v, siteTrace H A m v l.2 u) (cubeTime l.1)
def twist (m : Matter) (n : ℕ) (a : E → ℤ) : Prop :=
  ∀ s : Bool,
    (∀ t : ℝ, HasSum (peierlsTerm H A m s a t) (realZ H A m s a t : ℂ)) ∧
    realZ H A m s a 0 = mass H A m 0 ∧ (∀ᶠ t in 𝓝 0, 0 < realZ H A m s a t) ∧
    Summable (fun l => term H A m 0 l * (W s a (j l))^2) ∧ HasDerivAt (energy H A m s a) 0 0 ∧
    HasDerivAt (deriv (energy H A m s a)) (variance H A m s a) 0 ∧
    modulus H A m n s a =
      (QXY.side n:ℝ)^2 / (Fintype.card V:ℝ) * deriv (deriv (energy H A m s a)) 0
def flow (m : Matter) (n d : ℕ) (a : E → ℤ) (b C : ℝ) : Prop :=
  twist H A m n a ∧ modulus H A m n true a ∈ Set.Icc b C ∧
  modulus H A m n false a ∈ Set.Icc 0 (C*Real.sqrt (rateBox d n)) ∧
  modulus H A m n false a ≤ C ∧ prob H A m false a ∈ Set.Icc 0 (rateBox d n)

def phase (m : Matter) (a η r b C : ℝ) : Prop :=
  microscopic m ∧ (∀ n, law (planeB n) (planeA n) m) ∧ (∀ n, law (solidB n) (solidA n) m) ∧
  (∀ n (x y : Site n), x ≠ y →
    pairCorr (planeB n) (planeA n) m x y ∈ Set.Icc (a*(1+(R (y-x):ℝ))^(-η)) ((1+(R (y-x):ℝ))^(-r)) ∧
    ∀ s, singleCorr (planeB n) (planeA n) m s x y ∈ Set.Icc 0 ((1/2:ℝ)^distance coord x y)) ∧
  (∀ n (x y : Cube.Vertex n), x ≠ y →
    1/2 ≤ pairCorr (solidB n) (solidA n) m x y ∧ ∀ s, singleCorr (solidB n) (solidA n) m s x y ∈ Set.Icc 0 ((1/2:ℝ)^distance xyz x y)) ∧
  (∀ x : ∀ n, Site n, Tendsto (fun n => offMean (pairCorr (planeB n) (planeA n) m) (x n)) atTop (𝓝 0)) ∧
  (∀ n (x : Cube.Vertex n), ((QXY.side n:ℝ)^3-1)/(2*(QXY.side n:ℝ)^3) ≤
    offMean (pairCorr (solidB n) (solidA n) m) x) ∧ (∀ n i, flow (planeB n) (planeA n) m n 2 (Planar.crossing n i) b C) ∧
  (∀ n i, flow (solidB n) (solidA n) m n 3 (seam3 n i) b C) ∧
  (∀ i : ℕ → Bool, Tendsto (fun n => modulus (planeB n) (planeA n) m n false (Planar.crossing n (i n))) atTop (𝓝 0)) ∧
  (∀ i : ℕ → Cube.Axis, Tendsto (fun n => modulus (solidB n) (solidA n) m n false (seam3 n (i n))) atTop (𝓝 0))
def planeRow (m : Matter) (n : ℕ) (x : Site n) := ∑ y, if y=x then 0 else pairCorr (planeB n) (planeA n) m x y
def rowOrder (m : Matter) (a η : ℝ) : Prop :=
  (∀ n (x : Site n), ((QXY.side n:ℝ)^2-1)*(a*(QXY.side n:ℝ)^(-η)) ≤ planeRow m n x) ∧
  (∀ x : ∀ n, Site n, Tendsto (fun n => planeRow m n (x n)) atTop atTop)
end Micro
namespace Hot
open Micro
@[local instance 2100] theorem side_ne (n : ℕ) : NeZero (n + 4) := inferInstance
def disordered (m : Matter) : Prop :=
  (∀ n, law (planeB n) (planeA n) m) ∧ (∀ n, law (solidB n) (solidA n) m) ∧
  (∀ n (x y : Site n),
    let I := Set.Icc 0 (4 * (1/2:ℝ)^distance coord x y)
    pairCorr (planeB n) (planeA n) m x y ∈ I ∧ ∀ s, singleCorr (planeB n) (planeA n) m s x y ∈ I) ∧
  (∀ n (x y : Cube.Vertex n),
    let I := Set.Icc 0 (4 * (1/2:ℝ)^distance xyz x y)
    pairCorr (solidB n) (solidA n) m x y ∈ I ∧ ∀ s, singleCorr (solidB n) (solidA n) m s x y ∈ I) ∧
  (∀ n (x : Site n), planeRow m n x ≤ 36) ∧
  (∀ n (x : Cube.Vertex n), (∑ y, if y=x then 0 else pairCorr (solidB n) (solidA n) m x y) ≤ 108) ∧
  (∀ n i, twist (planeB n) (planeA n) m n (Planar.crossing n i) ∧ ∀ s,
    modulus (planeB n) (planeA n) m n s (Planar.crossing n i) ∈ Set.Icc 0 (2*rateBox 6 n)) ∧
  (∀ n i, twist (solidB n) (solidA n) m n (seam3 n i) ∧ ∀ s,
    modulus (solidB n) (solidA n) m n s (seam3 n i) ∈ Set.Icc 0 (2*rateBox 8 n)) ∧
  (∀ s (i : ℕ → Bool), Tendsto (fun n => modulus (planeB n) (planeA n) m n s (Planar.crossing n (i n))) atTop (𝓝 0)) ∧
  (∀ s (i : ℕ → Cube.Axis), Tendsto (fun n => modulus (solidB n) (solidA n) m n s (seam3 n (i n))) atTop (𝓝 0))
end Hot
end Dyson
end Ohmic.Phase.Clock
end

/- Public statements. Each question has the same name and type as its proof. -/
namespace Ohmic.Results

section
open Level
/-- Unique bounded evolution of every input number state and its diagonal series. -/
theorem oscillator {a : ℝ} {r : ℝ → ℝ} (ha : 0 < a) (hr : BM r) :
    ∃ A, solves a r A ∧ (∀ B, solves a r B → ∀ t ∈ Icc (0:ℝ) 1, B t = A t) ∧
      HasSum (fun n => A 1 n n) (Real.exp (-(a/2) * action a r) / (1-Real.exp (-a))) ∧
      ∀ t ∈ Ioc (0:ℝ) 1, Summable (fun x : ℕ × ℕ =>
        Real.sqrt ((x.2.factorial:ℝ) / (x.1.factorial:ℝ)) * A t x.1 x.2) := by sorry

theorem continuum {β : ℝ} {r : ℝ → ℝ} (hb : 0 < β) (hr : BM r)
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hp : ∀ᵐ ω ∂ρ, 0 < ω) :
    (∀ α w, ∀ᵐ ω ∂Bath.ohmic α w, 0 < ω) ∧
    (∃ A, modes β r A) ∧ ∀ A, modes β r A → Integrable (logRatio β A) ρ ∧
      (∫ ω, logRatio β A ω ∂ρ) = -(β/2) * ∫ p, (r p.1-r p.2)^2 ∂Bath.mix β ρ := by sorry

theorem oscillator_weight {V : Type} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {M : ℕ} (c : Bool) (x y : Line V M) {β : ℝ} (hb : 0 < β) (u : ℝ)
    (ρ : V → Measure ℝ) [∀ j, IsFiniteMeasure (ρ j)] (hp : ∀ j, ∀ᵐ ω ∂ρ j, 0 < ω) :
    (∃ A : V → ℝ → ℝ → ℕ → ℕ → ℝ, ∀ j, modes β (charge c x y j) (A j)) ∧
    ∀ A : V → ℝ → ℝ → ℕ → ℕ → ℝ, (∀ j, modes β (charge c x y j) (A j)) →
      (∀ j, Integrable (logRatio β (A j)) (ρ j)) ∧
      influence c β u ρ (x,y) = Real.exp (-(β*u) * overlap x y +
        ∑ j, ∫ ω, logRatio β (A j) ω ∂ρ j) := by sorry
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
      0 < N ∧ N < M * Fintype.card V ∧ ∃ i j, i ≠ j ∧ t (i,j) ≠ 0)) := by sorry

/-- The positive sections include signed hopping and a finite local occupation cap. -/
theorem differential (hβ : 0 < β) (hu : u ≤ 0) (S : Finset ℤ) (c : ℤ → ℝ) (w v : ℤ) :
    let K := Mwind false N β u ρ t U a
    Section.conclusion K S (reachable N β t U a) (∀ j, 0 < ρ j univ) ∧
    0 ≤ quad K S c ∧ K w v ^ 2 ≤ K w w * K v v ∧
    ((∀ j, 0 < ρ j univ) → (∃ i ∈ S, reachable N β t U a i ∧ c i ≠ 0) → 0 < quad K S c) := by sorry

theorem twisted_trace (hβ : 0 < β) (ht : ∀ e, t e.swap = t e) (ha : ∀ e, a e.swap = -a e)
    (d : Bool) (θ φ : ℝ) :
    let K := Mwind d N β u ρ t U a
    FiniteMoments K ∧ HasSum (fun w : ℤ × ℤ => Complex.exp ((Ohmic.Fourier.phase θ φ w:ℂ) * Complex.I) * K w.1 w.2)
      (Z K θ φ : ℂ) := by sorry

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
      Real.exp (-(β * L p + β * U p.1 + β * U p.2))) ≤ Z K θ φ := by sorry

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
      ((∃ i, reachable N β t U a i ∧ i ≠ 0) → 0 < drag K β ℓ volume)) := by sorry

theorem small_repulsion (hβ : 0 < β) (hρ : ∀ j, 0 < ρ j univ)
    (h : ∃ w, reachable N β t U a w ∧ w ≠ 0) :
    ∀ᶠ v in 𝓝[>] (0:ℝ), 0 < Z (Mwind false N β v ρ t U a) 0 0 ∧
      ∀ ℓ volume : ℝ, 0 < ℓ → 0 < volume → 0 < drag (Mwind false N β v ρ t U a) β ℓ volume := by sorry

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
      ((∃ i, reachable N β t W a i ∧ i ≠ 0) → drag K β ℓ volume < 0)) := by sorry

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
      ((∃ i, reachable N β t U a i ∧ Real.sin (θ*i) ≠ 0) → F θ θ < F θ (-θ))) := by sorry

/-- Comparison to the free bath with the bath-only trace divided out. -/
theorem thermal_binding (hβ : 0 < β) (P : ℕ) :
    (Z1 N β ρ t U)^2 ≤ Z2 N N β 0 ρ t U ∧
    ((∀ j, 0 < ρ j univ) → moving N β t U → (Z1 N β ρ t U)^2 < Z2 N N β 0 ρ t U) ∧
    ((∀ j, 2 * (ρ j).real univ ≤ u) → (∀ e, 0 ≤ t e) →
      Z2 N P β u ρ t U ≤ Z1 N β ρ t U * Z1 P β ρ t U) := by sorry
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
        ∃ u : Vec (Cloud b), eLpNorm (g - lift b (packet u)) 2 (joined b) < ENNReal.ofReal ε := by sorry
end
open scoped Ohmic.Fock.Hard
variable {p t z u v ε δ : ℝ}

/-- The closed real Hamiltonians and the first eigenvalue of the finite effective matrix. -/
theorem hamiltonians {V : Type} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] [Nonempty V] {J : V → V → ℝ} (h : Lattice J z)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (p : ℝ) :
    hasOperator (oneNet J) p t 0 ∧ hasOperator (pairNet J) p t u ∧
      ∀ n : Bool → ℕ, (∀ s, n s ≤ Fintype.card V) →
        hasOperator (Hard.model J n) p t u ∧ firstMode (Hard.model J n) u := by sorry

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
      (∀ i j, 2 * (∫ x, r i x * r j x ∂b.μ) ≤ u * point i j) → Δ u ≤ 0) := by sorry

/-- Static cost u and instantaneous coefficient u - 2 p in cutoff units. -/
theorem spectral_bounds {V : Type} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] [Nonempty V] {J : V → V → ℝ} (h : Lattice J z)
    (hp : 0 ≤ p) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : u ≤ v) :
    0 ≤ binding J p t 0 ∧ binding J p t 0 - u ≤ binding J p t u ∧
    binding J p t u - (v-u) ≤ binding J p t v ∧ binding J p t v ≤ binding J p t u ∧
    (2*p ≤ u → binding J p t u ≤ 0) := by sorry

/-- The hopping threshold depends only on p, z, u and the tolerance. -/
theorem two_particle (hp : 1 < p) (hz : 0 ≤ z) (hu : 0 ≤ u) (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ (V : Type) [Fintype V] [Nontrivial V] [MeasurableSpace V]
      [MeasurableSingletonClass V] (J : V → V → ℝ), Lattice J z →
      |binding J p s (u*A p s)/A p s - max (2*z-u) 0| < ε := by sorry

theorem pair_contact (hp : 1 < p) (hz : 0 ≤ z) (hu : 0 ≤ u)
    (hw : u ≠ 2*z) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (V : Type) [Fintype V] [Nontrivial V]
      [MeasurableSpace V] [MeasurableSingletonClass V] (J : V → V → ℝ), Lattice J z →
        contactWindow (pairNet J) p t (u*A p t) (d*A p t) 1
          (if u < 2*z then 1-ε else 0) (if u < 2*z then 1 else ε) := by sorry

theorem square_pairs (hp : 1 < p) (hu : 0 < u) (hw : u < 8) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < u*A p s ∧ u*A p s < 2*p ∧
      ∀ (L : ℕ) [NeZero L], 3 ≤ L → 0 < binding (square L) p s (u*A p s) ∧
        (∃ f : Square L × Square L → Packet (Square L) p, approximateGround (square L) s u δ f) ∧
        ∀ f : Square L × Square L → Packet (Square L) p,
          approximateGround (square L) s u δ f → |contact (square L) f - 1| < ε := by sorry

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
        (Ioi (0:ℝ))) ∧ Tendsto (inverseSquare b) (𝓝[>] 0) (𝓝 (1/((b-1)*(b-2))))) := by sorry

/-- All split frequencies above the one-particle hopping norm are allowed. -/
theorem finite_hopping {V : Type} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] [Nontrivial V] {J : V → V → ℝ} (h : Lattice J z)
    (hp : 1 < p) (ht : 0 < t) (hu : 0 ≤ u) (hz : 1 ≤ z) {d : ℝ} (hs : t*z < d) :
    0 < q p d ∧ q p d ≤ (3*d)^p ∧
    (4*z-u)/(1 + 4*z*t^2/((2*p-1)*(2*p-2))) - 2*z*(2*p-1)*
      (q p d/t + (inverseMoment (2*p) d + (z-1)*q p d*inverseMoment p d)/(1-z*t/d))
        ≤ binding J p t (u*A p t)/A p t := by sorry

theorem certificates (L : ℕ) [NeZero L] (h : 3 ≤ L) :
    (202598:ℝ)/100000 ≤ binding (square L) 2 (1/100000) (4*A 2 (1/100000)) / A 2 (1/100000) ∧
    (150705:ℝ)/100000 ≤ binding (square L) 4 (1/1000) (2*A 4 (1/1000)) / A 4 (1/1000) := by sorry

open Ohmic.Fock.Hard

/-- Both populations may vary with the size and with the hopping. -/
theorem canonical (hp : 1 < p) (hu : 0 ≤ u) (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ n : Bool → ℕ,
      (∀ i, n i ≤ L^2) → PerParticle (square L) n p s u ε := by sorry

theorem quarter_filling (hp : 1 < p) (hu : 0 ≤ u) (hs : u < 4) (he : 0 < ε) :
    (∀ (L : ℕ) [NeZero L], Even L → ∀ s d : ℝ, 0 < s → 0 < d →
      ∃ f : Basis (Square L) (equal (quarter L)) → Packet (Square L) p, Near (square L) s u d f) ∧
    (∃ d : ℝ, 0 < d ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ContactBound p s u d ((4-u)/(8-u)-ε)) ∧
    (u < Real.sqrt 10 - 3 → ∃ d : ℝ, 0 < d ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ContactBound p s u d (1-ε)) := by sorry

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
        NearParticle (square L) s u d f → 0 ≤ fraction (square L) f ∧ fraction (square L) f < ε) := by sorry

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
        (A p s*d*pop (equal k)) k 0 ε) := by sorry
end

open Ohmic.Phase.Clock Ohmic.Phase.Clock.Dyson

/-- A sufficient condition for disorder involving the physical hopping h. -/
theorem high_temperature {m : Matter} {β : ℝ} (hm : m.Proper) (hb : 0 < β) (hu : β ≤ 1)
    (hγ : 3*β*m.d.γ ≤ 1) (hh : β*m.hopping*m.d.ν ≤ (1:ℝ)/2^57) :
    Micro.unscaled m β ∧ Micro.modesAt m β ∧ Hot.disordered (m.atBeta β) := by sorry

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
          Micro.rowOrder (p.atBeta β) a η := by sorry

end Ohmic.Results
