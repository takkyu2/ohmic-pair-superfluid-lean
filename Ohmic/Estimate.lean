module

public import Ohmic.Channel
public import Ohmic.InverseMoment

/-! Uniform control of all virtual hops with fixed intermediate configuration. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Fock

open Classical

open Laplace

variable {V C : Type} [Fintype V] [Fintype C]

namespace Net

variable {T : Net V C} {K p : ℝ}

variable [MeasurableSpace V] [MeasurableSingletonClass V] (D : Band (medium V p))
    {η : ℝ}

omit [MeasurableSingletonClass V] in
theorem row_form (v : C → Packet V p) (i : C) (L : Ker (Label V p)) :
    br L (T.fromNbr v i) (T.fromNbr v i) =
      ∑ j, ∑ k, T.B i j * T.B i k * br L (v j) (v k) := by
  rw [fromNbr,br_sum]
  simp only [br_smul,br_sum',br_smul',mul_assoc,mul_left_comm]

theorem row_kernel (hp : 0 ≤ p) (h : T.Regular K) (hη : 1 ≤ η) (hc : T.Compatible η)
    (v : C → Packet V p) (i : C) {s : ℝ} (hs : 0 ≤ s) :
    br (D.qK (charge (T.r i)) s) (T.fromNbr (T.P D v) i) (T.fromNbr (T.P D v) i) ≤
    G (2*p) D.d s * T.diagonalReturn i (T.lowPackets D v) +
      (η * q p D.d * G p D.d s) * T.lossWeight i (T.lowPackets D v) := by
  let m := fun j => br innerK (T.lowPackets D v j) (T.lowPackets D v j)
  rw [row_form]
  apply le_trans (Finset.sum_le_sum fun j _ =>
    Finset.sum_le_sum fun k _ => two_step D hp h hη hc v i j k hs)
  apply le_of_eq
  have he : T.lossWeight i (T.lowPackets D v) =
      ∑ j, ∑ k, T.off i j k * ((m j + m k)/2) := (symmetric_sum _ (off_sym i) m).symm
  rw [he,diagonalReturn]
  simp only [Finset.mul_sum,Finset.sum_add_distrib,m]

theorem row_integral {a₂ a₁ : ℝ} (hp : 1 < p) (h : T.Regular K) (hη : 1 ≤ η) (hc : T.Compatible η)
    (h₂ : inverseMoment (2*p) D.d ≤ a₂) (h₁ : inverseMoment p D.d ≤ a₁)
    (v : C → Packet V p) (i : C) (t : ℝ) (ht : 0 ≤ t) :
    (∫ s in (0:ℝ)..t, br (D.qK (charge (T.r i)) s) (T.fromNbr (T.P D v) i)
      (T.fromNbr (T.P D v) i)) ≤
    a₂ * T.diagonalReturn i (T.lowPackets D v) +
      (η * q p D.d * a₁) * T.lossWeight i (T.lowPackets D v) := by
  let z := T.fromNbr (T.P D v) i
  let n := T.diagonalReturn i (T.lowPackets D v)
  let l := T.lossWeight i (T.lowPackets D v)
  have hn : 0 ≤ n := return_nn ..
  have hl : 0 ≤ l := loss_nn h ..
  have ha : 0 < η := by linarith
  have hu : Set.uIcc 0 t ⊆ Ici 0 := by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self
  have hm : AntitoneOn (fun s => br (D.qK (charge (T.r i)) s) z z) (uIcc 0 t) :=
    fun _ hs _ _ hst => D.q_mono _ (hu hs) hst z
  have h1 : IntervalIntegrable (fun s => G (2*p) D.d s * n) volume 0 t :=
    (((G_cont _ D.pos).mono hu).mul continuousOn_const).intervalIntegrable
  have h2 : IntervalIntegrable (fun s => (η * q p D.d * G p D.d s) * l) volume 0 t :=
    ((continuousOn_const.mul ((G_cont _ D.pos).mono hu)).mul continuousOn_const).intervalIntegrable
  apply le_trans (intervalIntegral.integral_mono_on ht hm.intervalIntegrable (h1.add h2)
    fun s hs => row_kernel D (by linarith) h hη hc v i hs.1)
  change (∫ s in (0:ℝ)..t, G (2*p) D.d s * n + (η * q p D.d * G p D.d s) * l) ≤ _
  rw [intervalIntegral.integral_add h1 h2,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right ((interval_le_moment (by linarith) D.pos ht).trans h₂) hn)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((interval_le_moment hp D.pos ht).trans h₁)
      (mul_nonneg ha.le (q_pos ..).le)) hl)

theorem penalty_split (v : C → Packet V p) :
    T.penalty v = T.penalty (T.lowPackets D v) + T.penalty (T.Q D v) := by
  unfold penalty lowPackets Q
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [D.br_QQ, D.br_base]; ring

theorem size_split (v : C → Packet V p) :
    size v = size (T.lowPackets D v) + size (T.Q D v) := by
  unfold size lowPackets Q
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [D.br_QQ, D.br_base]; ring

theorem kin_split (hp : 0 ≤ p) (h : T.Regular K) (v : C → Packet V p) :
    T.kinetic v v = q p D.d * T.kinetic (T.lowPackets D v) (T.lowPackets D v) +
      2 * (∑ i, br innerK (T.Q D v i) (T.fromNbr (T.P D v) i)) +
      T.kinetic (T.Q D v) (T.Q D v) := by
  have h1 (i : C) : v i = T.P D v i + T.Q D v i := by
    simp [P,Q,Band.excited]
  have h2 : T.kinetic (T.P D v) (T.P D v) =
      q p D.d * T.kinetic (T.lowPackets D v) (T.lowPackets D v) := by
    simp only [kinetic,Finset.mul_sum,P,lowPackets]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hb : T.B i j = 0
    · simp [hb]
    rw [D.proj_overlap hp _ _ (h.edge i j hb)]
    ring
  have h3 : T.kinetic (T.P D v) (T.Q D v) = T.kinetic (T.Q D v) (T.P D v) := by
    unfold kinetic
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [h.sym j i,(psd_inner _).swap]
  have h4 : T.kinetic (T.Q D v) (T.P D v) =
      ∑ i, br innerK (T.Q D v i) (T.fromNbr (T.P D v) i) := by
    simp only [kinetic,fromNbr,br_sum',br_smul']
  rw [← h2,← h4,two_mul,← h3]
  conv_rhs => arg 1; arg 2; arg 2; rw [h3]
  simp only [kinetic,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [h1 i]
  conv_lhs => arg 2; arg 3; rw [h1 j]
  simp only [br_add,br_add']
  ring

end Net

end Fock
end Ohmic
