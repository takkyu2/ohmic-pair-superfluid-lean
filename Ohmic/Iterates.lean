module

public import Ohmic.Kinetic

/-! Power bounds and extraction of a Rayleigh bound on the algebraic core. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Fock

open Classical

open Laplace

namespace Net

abbrev Wave (V C : Type) [Fintype V] [MeasurableSpace V] (p : ℝ) := C → Packet V p
abbrev Family (C : Type) {Ω : Type} [MeasurableSpace Ω] (b : Reservoir Ω) := C → Vec (Cloud b)

variable {Ω C : Type} [MeasurableSpace Ω] [Fintype C] {b : Reservoir Ω}

def ip (v w : Family C b) := ∑ i, br innerK (v i) (w i)

theorem ip_self (v : Family C b) : ip v v = size v := rfl

theorem swap (v w : Family C b) : ip v w = ip w v :=
  Finset.sum_congr rfl fun _ _ => (psd_inner _).swap _ _

@[simp] theorem ip_zero (v : Family C b) : ip 0 v = 0 := by simp [ip]
@[simp] theorem ip_zero' (v : Family C b) : ip v 0 = 0 := by simp [ip]

theorem ip_add (v w x : Family C b) : ip (v+w) x = ip v x + ip w x := by
  simp [ip,Finset.sum_add_distrib]

theorem ip_add' (v w x : Family C b) : ip v (w+x) = ip v w + ip v x := by
  simp [ip,Finset.sum_add_distrib]

theorem ip_smul (c : ℝ) (v w : Family C b) : ip (c • v) w = c * ip v w := by
  simp [ip,Finset.mul_sum]

theorem ip_smul' (c : ℝ) (v w : Family C b) : ip v (c • w) = c * ip v w := by
  simp [ip,Finset.mul_sum]

theorem ip_cs (v w : Family C b) : ip v w ^ 2 ≤ size v * size w := by
  have ha : ∀ t : ℝ, 0 ≤ size v * t^2 + (2 * ip v w) * t + size w := by
    intro t
    have hh := size_nn (t • v+w)
    rw [← ip_self,ip_add,ip_add',ip_add',ip_smul,ip_smul',ip_smul,ip_smul',
      swap w v,ip_self,ip_self] at hh
    linarith
  simp only [sq] at ha
  have := discrim_le_zero ha
  unfold discrim at this
  linarith

variable {L : Family C b →ₗ[ℝ] Family C b} {c : ℝ}

def Symmetric (L : Family C b →ₗ[ℝ] Family C b) := ∀ v w, ip v (L w) = ip (L v) w

theorem Symmetric.cs (hl : Symmetric L) (hn : ∀ v, 0 ≤ ip v (L v)) (v w : Family C b) :
    ip v (L w)^2 ≤ ip v (L v) * ip w (L w) := by
  have ha : ∀ t : ℝ, 0 ≤ ip v (L v) * t^2 + (2 * ip v (L w)) * t + ip w (L w) := by
    intro t
    have hh := hn (t • v+w)
    rw [map_add,map_smul,ip_add,ip_add',ip_add',ip_smul,ip_smul',ip_smul,ip_smul',
      hl w v,swap (L w) v] at hh
    linarith
  simp only [sq] at ha
  have := discrim_le_zero ha
  unfold discrim at this
  linarith

theorem Symmetric.contract (hl : Symmetric L) (hn : ∀ v, 0 ≤ ip v (L v)) (hc : 0 < c)
    (hb : ∀ v, ip v (L v) ≤ c * size v) (v : Family C b) :
    size (L v) ≤ c^2 * size v := by
  have h1 := (hl.cs hn (L v) v).trans (mul_le_mul (hb _) (hb _) (hn _)
    (mul_nonneg hc.le (size_nn _)))
  rw [ip_self] at h1
  rcases (size_nn (L v)).eq_or_lt with h|h
  · rw [← h]
    exact mul_nonneg (sq_nonneg c) (size_nn _)
  apply le_of_mul_le_mul_left _ h
  linarith

theorem Symmetric.powers (hl : Symmetric L) (hn : ∀ v, 0 ≤ ip v (L v)) (hc : 0 < c)
    (hb : ∀ v, ip v (L v) ≤ c * size v) (v : Family C b) (n : ℕ) :
    size (L^[n] v) ≤ (c^n)^2 * size v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine (hl.contract hn hc hb _).trans ((mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans_eq ?_)
    rw [pow_succ]
    ring

theorem Symmetric.elements (hl : Symmetric L) (hn : ∀ v, 0 ≤ ip v (L v)) (hc : 0 < c)
    (hb : ∀ v, ip v (L v) ≤ c * size v) (v w : Family C b) (n : ℕ) :
    |ip v (L^[n] w)| ≤ (size v + size w) * c^n := by
  have h := (ip_cs v (L^[n] w)).trans
    (mul_le_mul_of_nonneg_left (hl.powers hn hc hb w n) (size_nn v))
  have h1 := size_nn v
  have h2 := size_nn w
  have hw := mul_le_mul_of_nonneg_right
    (show size v * size w ≤ (size v + size w)^2 by nlinarith [mul_nonneg h1 h2])
    (sq_nonneg (c^n))
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith

theorem Symmetric.iter (hl : Symmetric L) (v w : Family C b) (n : ℕ) :
    ip v (L^[n] w) = ip (L^[n] v) w := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',hl,ih,← Function.iterate_succ_apply]

theorem Symmetric.growth (hl : Symmetric L) (hc : 0 < c) (v : Family C b)
    (h : ∃ D : ℝ, ∀ n : ℕ, ip v (L^[n] v) ≤ D*c^n) : ip v (L v) ≤ c * size v := by
  obtain ⟨D,hD⟩ := h
  by_contra! hn
  have hv : 0 < size v := by
    apply lt_of_le_of_ne (size_nn _)
    intro he
    have hh := ip_cs v (L v)
    rw [← he,zero_mul] at hh
    rw [← he,mul_zero] at hn
    exact (sq_pos_of_pos hn).not_ge hh
  let a := ip v (L v)/size v
  have ha : c < a := (lt_div_iff₀ hv).mpr hn
  have ha' := hc.trans ha
  have hlower (m : ℕ) : size v * a^(2^m) ≤ ip v (L^[2^m] v) := by
    induction m with
    | zero => simp [a,mul_div_cancel₀ _ hv.ne']
    | succ m ih =>
      have hs := (pow_le_pow_left₀ (by positivity) ih 2).trans (ip_cs v (L^[2^m] v))
      rw [pow_succ,mul_two,Function.iterate_add_apply,hl.iter,ip_self,pow_add]
      apply le_of_mul_le_mul_left _ hv
      linarith only [hs]
  have ht := (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hc).mpr ha)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide))
  obtain ⟨m,hm⟩ := (ht.eventually (eventually_gt_atTop (D/size v))).exists
  change D/size v < (a/c)^(2^m) at hm
  rw [div_pow,div_lt_div_iff₀ hv (by positivity)] at hm
  linarith only [hm,(hlower m).trans (hD _)]

end Net

end Fock
end Ohmic
