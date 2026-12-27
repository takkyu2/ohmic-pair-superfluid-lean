module

public import Ohmic.HardDelete

/-! Exact averaging of both hopping forms over translated partitions. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

variable {P I : Type} [Fintype P] {r : ℝ} {c : P → V → I}

def Mean (r : ℝ) (f : P → ℝ) (x : ℝ) : Prop :=
  r * (∑ a, f a) = Fintype.card P * x

theorem Mean.mul {x : ℝ} {f : P → ℝ} (h : Mean r f x) (z : ℝ) :
    Mean r (fun a => f a * z) (x*z) := by
  unfold Mean at *
  rw [← Finset.sum_mul,← mul_assoc,h,mul_assoc]

theorem Mean.left {x : ℝ} {f : P → ℝ} (h : Mean r f x) (z : ℝ) :
    Mean r (fun a => z * f a) (z*x) := by
  simpa only [mul_comm z] using h.mul z

theorem Mean.sum {A : Type} [Fintype A] {g : A → ℝ} {f : P → A → ℝ}
    (h : ∀ i, Mean r (fun a => f a i) (g i)) :
    Mean r (fun a => ∑ i, f a i) (∑ i, g i) := by
  unfold Mean
  rw [Finset.sum_comm,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => h i)

theorem Mean.upper [Nonempty P] {x y : ℝ} {f : P → ℝ} (h : Mean r f x)
    (hr : 0 ≤ r) (hf : ∀ a, f a ≤ y) : x ≤ r*y := by
  have he := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s:=Finset.univ) (fun a _ => hf a)) hr
  rw [show r * (∑ a, f a) = _ from h,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_left_comm r] at he
  exact le_of_mul_le_mul_left he (by exact_mod_cast Fintype.card_pos)

theorem Mean.rescale {x : ℝ} {f : P → ℝ} (h : Mean r f x) :
    Mean 1 (fun a => r * f a) x := by
  unfold Mean
  rw [one_mul,← Finset.mul_sum]
  exact h

def Covers (J : V → V → ℝ) (c : P → V → I) (r : ℝ) :=
  ∀ i j, Mean r (fun a => keep (c a) J i j) (J i j)

theorem Covers.factors (h : Covers J c r) (x : Basis V n) (s : Bool) (i j : V) :
    Mean r (fun a => factor (keep (c a) J) x s i j) (factor J x s i j) := by
  simp only [mult]
  exact ((h i j).mul _).mul _

theorem Covers.hops (h : Covers J c r) (x y : Basis V n) :
    Mean r (fun a => hopping (keep (c a) J) x y) (hopping J x y) := by
  exact Mean.sum fun s => Mean.sum fun i => Mean.sum fun j =>
    (h.factors x s i j).mul (point (change x s i j) y)

theorem Covers.kin [MeasurableSpace V] {p : ℝ} (h : Covers J c r)
    (v : Basis V n → Packet V p) :
    Mean r (fun a => (model (keep (c a) J) n).kinetic v v) ((model J n).kinetic v v) :=
  Mean.sum fun x => Mean.sum fun y => (h.hops x y).mul (br innerK (v x) (v y))

theorem Covers.second (hg : Graph J) (h : Covers J c r) (f : Basis V n → ℝ) :
    Mean r (fun a => (model (keep (c a) J) n).scalarHop f) ((model J n).scalarHop f) := by
  simp only [form_expansion hg,form_expansion (keep_graph hg _)]
  exact Mean.sum fun x => Mean.left (Mean.sum fun s => Mean.sum fun i => Mean.sum fun j =>
    (h.factors x s i j).mul (Hard.second x s i j f)) (f x)

theorem penalty_le [MeasurableSpace V] {p : ℝ} (J : V → V → ℝ)
    (v : Basis V n → Packet V p) :
    (model J n).penalty v ≤ Fintype.card V * size v := by
  rw [penalty,size,Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
    ((pair_bounds x).2.trans (size_bound x true)) ((psd_inner _).nn _)

theorem penalty_particles [MeasurableSpace V] {p : ℝ} (J : V → V → ℝ)
    (v : Basis V n → Packet V p) :
    (model J n).penalty v ≤ pop n * size v := by
  rw [penalty,size,Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
    ((pair_bounds x).2.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))) ((psd_inner _).nn _)

end Ohmic.Fock.Hard
