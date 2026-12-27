module

public import Ohmic.HardPaired

/-! The all-pair flat trial state and its exact finite-size hopping energy. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

variable {k : ℕ} {z : ℝ}

def startMass (n : Bool → ℕ) (i : V) :=
  ∑ x : Basis V n, flat x ^ 2 * N x true i

def flow (n : Bool → ℕ) (i j : V) :=
  ∑ x : Basis V n, flat x ^ 2 * N x true i * (1-N x true j)

theorem flow_eq (n : Bool → ℕ) {i j l : V} (hj : i ≠ j) (hl : i ≠ l) :
    flow n i j = flow n i l := by
  unfold flow
  rw [← reindex (fun x : Basis V n => flat x ^ 2 * N x true i * (1-N x true j)) j l]
  simp [flat_move,N,both_val,Equiv.swap_apply_of_ne_of_ne hj hl]

theorem flow_sum (n : Bool → ℕ) (i : V) :
    ∑ j, flow n i j = startMass n i * (Fintype.card V - (n true:ℝ)) := by
  rw [startMass,Finset.sum_mul]
  unfold flow
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [← Finset.mul_sum,Finset.sum_sub_distrib,count]

theorem flow_same (n : Bool → ℕ) (i : V) : flow n i i = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  rcases N_bits x true i with h|h <;> simp [h]

theorem flow_all (n : Bool → ℕ) {i j : V} (hj : i ≠ j) :
    startMass n i * (Fintype.card V - (n true:ℝ)) =
      (Fintype.card V - (1:ℝ)) * flow n i j := by
  have he (l : V) : flow n i l = flow n i j - (if i=l then flow n i j else 0) := by
    by_cases h : i=l
    · subst l
      simp [flow_same]
    simp [h,flow_eq n h hj]
  rw [← flow_sum]
  rw [Finset.sum_congr rfl (fun l _ => he l)]
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  ring

theorem flow_row (n : Bool → ℕ) (h : Lattice J z) (i : V) :
    (Fintype.card V - (1:ℝ)) * (∑ j, J i j * flow n i j) =
      z * (startMass n i * (Fintype.card V - (n true:ℝ))) := by
  rw [← h.row i,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i=j
  · subst j
    simp [h.diag]
  rw [flow_all n hij,mul_left_comm]

theorem flat_atom (J : V → V → ℝ) (x : Basis V n) (s : Bool) (i j : V) :
    flat x * (factor J x s i j * second x s i j flat) =
      2*(J i j * (flat x^2*N x true i*(1-N x true j))) := by
  by_cases h : Paired x
  · have he : N x s i = N x true i := by simp only [N,h.same s]
    have ht : N x s j = N x true j := by simp only [N,h.same s]
    by_cases hl : live x true i j
    · rw [second,flat_move,ite_eq_left ((h.live_iff ..).mpr hl),mult,he,ht]
      ring
    have h0 : J i j * N x true i * (1-N x true j) = 0 := by
      rw [← mult,factor,ite_eq_right hl]
    rw [mult,he,ht,h0]
    linear_combination -2*flat x^2*h0
  simp [flat,h]

theorem flat_hop (hg : Graph J) (n : Bool → ℕ) :
    (model J n).scalarHop flat = 4*(∑ i, ∑ j, J i j * flow n i j) := by
  rw [form_expansion hg]
  simp only [Fintype.sum_bool,mul_add,Finset.mul_sum,flat_atom]
  unfold flow
  symm
  simp only [Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem flat_value (n : Bool → ℕ) (h : Lattice J z) :
    (Fintype.card V - (1:ℝ)) * (model J n).scalarHop flat =
      4*z*(Fintype.card V - (n true:ℝ))*(n true:ℝ)*scalarNorm (flat (V:=V) (n:=n)) := by
  have he : ∑ i : V, startMass n i = scalarNorm (flat (V:=V) (n:=n))*n true := by
    unfold startMass
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,count,scalarNorm,Finset.sum_mul]
  rw [flat_hop ⟨h.bin,h.sym,h.diag⟩,mul_left_comm,Finset.mul_sum]
  simp only [flow_row n h,← Finset.mul_sum,← Finset.sum_mul,he]
  ring

end Ohmic.Fock.Hard
