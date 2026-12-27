module

public import Ohmic.Scalars
public import Ohmic.Recognition
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Canonical single-species worldlines

The reference clock uses labelled points on the unit time cube. Each ordering
is represented with the inverse factorial. Only finitely many coordinates are
read on each component. Off-diagonal rates below are the entries of minus the
hopping Hamiltonian. The two endpoints of an arc specify the whole hopping term.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal Ohmic.Scalars

namespace Ohmic

open Classical

abbrev State (V : Type) (M : ℕ) := V → Fin (M+1)

structure Word (V : Type) (M : ℕ) where
  n : ℕ
  start : State V M
  edge : Fin n → V × V

instance {V : Type} {M : ℕ} : MeasurableSpace (Word V M) := ⊤
instance {V : Type} {M : ℕ} : MeasurableSingletonClass (Word V M) := ⟨fun _ => trivial⟩

abbrev Line (V : Type) (M : ℕ) := Word V M × (ℕ → ℝ)

def unitTime : Measure ℝ := volume.restrict (Ioo 0 1)

variable {V : Type} {M : ℕ}

def jump (e : V × V) (j : V) : ℤ :=
  (if e.2 = j then 1 else 0) - (if e.1 = j then 1 else 0)

def time (x : Line V M) (i : Fin x.1.n) : ℝ := x.2 i.val

/-- The occupation immediately before time t. -/
def raw (x : Line V M) (s : ℝ) (j : V) : ℤ :=
  (x.1.start j).val + ∑ i, if time x i < s then jump (x.1.edge i) j else 0

def state (x : Line V M) (s : ℝ) : State V M := fun j =>
  ⟨min (raw x s j).toNat M, Nat.lt_succ_of_le (min_le_right ..)⟩

def occ (x : Line V M) (j : V) (s : ℝ) : ℝ := (state x s j).val

def legal (x : Line V M) : Prop :=
  (∀ i, time x i ∈ Ioo 0 1 ∧ (x.1.edge i).1 ≠ (x.1.edge i).2) ∧
  Function.Injective (time x) ∧
  (∀ j, raw x 1 j = (x.1.start j).val) ∧
  ∀ i j, raw x (time x i) j ∈ Icc (0 : ℤ) M

def winding (a : V × V → ℤ) (x : Line V M) : ℤ := ∑ i, a (x.1.edge i)

def mark (t : V × V → ℝ) (x : Line V M) : ℝ := ∏ i, t (x.1.edge i)

def boson (x : Line V M) (i : Fin x.1.n) : ℝ :=
  Real.sqrt (occ x (x.1.edge i).1 (time x i) * (occ x (x.1.edge i).2 (time x i) + 1))

variable [Fintype V]

def number (x : Line V M) : ℕ := ∑ j, (x.1.start j).val

def rate (M : ℕ) (β : ℝ) (t : V × V → ℝ) : ℝ :=
  4 * (1 + |β|) * (1 + ∑ e, |t e|) * (M + 1 : ℝ)

def single (N : ℕ) (β : ℝ) (t : V × V → ℝ) (U : State V M → ℝ) (x : Line V M) : ℝ :=
  if legal x ∧ number x = N then
    Real.exp (-(β * ∫ s, U (state x s) ∂unitTime)) *
    ∏ i, (β * t (x.1.edge i) * boson x i / rate M β t)
  else 0

def place (n : ℕ) (q : (State V M × (Fin n → V × V)) × (Fin n → ℝ)) : Line V M :=
  (⟨n, q.1.1, q.1.2⟩, fun k => if h : k < n then q.2 ⟨k,h⟩ else 0)

variable [MeasurableSpace V]

def clocks (V : Type) [MeasurableSpace V] (M n : ℕ) :
    Measure ((State V M × (Fin n → V × V)) × (Fin n → ℝ)) :=
  Measure.count.prod (Measure.pi fun _ => unitTime)

def paths (V : Type) [MeasurableSpace V] (M : ℕ) (r : ℝ) : Measure (Line V M) :=
  Measure.sum fun n : ℕ =>
    ENNReal.ofReal (r^n / n.factorial) • (clocks V M n).map (place n)

abbrev Index (V : Type) := V × ℝ × ℝ

/-- Negative last time is reserved for a purely instantaneous observation. -/
def signal (p : Line V M × Index V) : ℝ :=
  occ p.1 p.2.1 p.2.2.1 -
    if 0 ≤ p.2.2.2 then occ p.1 p.2.1 p.2.2.2 else 0

instance : IsProbabilityMeasure unitTime where
  measure_univ := by simp [unitTime, Real.volume_Ioo]

instance : Countable (Word V M) := by
  let toSigma : Word V M → Σ n : ℕ, State V M × (Fin n → V × V) :=
    fun w => ⟨w.n, w.start, w.edge⟩
  exact Function.Injective.countable (f := toSigma) (by
    rintro ⟨n,u,e⟩ ⟨m,v,d⟩ h
    simp [toSigma] at h
    obtain ⟨rfl,h⟩ := h
    simp_all)

variable [MeasurableSingletonClass V]

theorem place_meas (n : ℕ) : Measurable (place (V := V) (M := M) n) := by
  unfold place
  refine Measurable.prodMk ((measurable_of_countable (fun q : State V M × (Fin n → V × V) =>
    (⟨n,q.1,q.2⟩ : Word V M))).comp measurable_fst) (Measurable.of_eval fun k => ?_)
  by_cases hk : k < n
  · simp only [dite_eq_left hk]
    fun_prop
  · simp only [dite_eq_right hk]
    exact measurable_const

omit [MeasurableSingletonClass V] in
theorem clocks_mass (n : ℕ) :
    clocks V M n univ = (Fintype.card (State V M) : ℝ≥0∞) *
      (Fintype.card (V × V) : ℝ≥0∞)^n := by
  unfold clocks
  rw [← univ_prod_univ, Measure.prod_prod, Measure.pi_univ]
  simp [Measure.count_univ, ENat.card_eq_coe_fintype_card]

instance paths_finite (r : ℝ) : IsFiniteMeasure (paths V M r) := by
  let a := (Fintype.card (State V M) : ℝ)
  let b := (Fintype.card (V × V) : ℝ)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hs := (Real.summable_pow_div_factorial (|r| * b)).mul_left a
  rw [isFiniteMeasure_iff, paths, Measure.sum_apply _ MeasurableSet.univ]
  refine lt_of_le_of_lt (b := ENNReal.ofReal (∑' n : ℕ, a * ((|r| * b)^n / n.factorial)))
    ?_ ENNReal.ofReal_lt_top
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
  refine tsum_le_tsum fun n => ?_
  rw [smul_apply, smul_eq_mul, Measure.map_apply (place_meas n) MeasurableSet.univ,
    preimage_univ, clocks_mass]
  have he : a * ((|r| * b)^n / n.factorial) = (|r|^n / n.factorial) * (a * b^n) := by
    rw [mul_pow]; ring
  rw [he, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ha, ENNReal.ofReal_pow hb]
  simp only [a,b, ENNReal.ofReal_natCast]
  exact mul_le_mul (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    ((le_abs_self _).trans_eq (abs_pow r n)) (by positivity))) le_rfl (by positivity) (by positivity)

end Ohmic
