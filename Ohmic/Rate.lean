module

public import Ohmic.Measurements

/-! Absolute bounds for signed worldlines, including two winding insertions. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

open Classical

variable {V : Type} {M : ℕ}

theorem boson_nonneg (x : Line V M) (i : Fin x.1.n) : 0 ≤ boson x i :=
  Real.sqrt_nonneg _

theorem boson_le (x : Line V M) (i : Fin x.1.n) : boson x i ≤ (M : ℝ)+1 := by
  unfold boson
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [sq]
  exact mul_le_mul (le_trans (occ_le ..) (by linarith)) (add_le_add_left (occ_le ..) _)
    (by linarith [occ_nonneg x (x.1.edge i).2 (time x i)]) (by positivity)

variable [Fintype V]

theorem rate_pos (M : ℕ) (β : ℝ) (t : V × V → ℝ) : 0 < rate M β t := by
  unfold rate
  positivity

theorem hop_factor (β : ℝ) (t : V × V → ℝ) (x : Line V M) (i : Fin x.1.n) :
    |β * t (x.1.edge i) * boson x i / rate M β t| ≤ 1 / 4 := by
  rw [abs_div, abs_of_pos (rate_pos M β t), abs_mul, abs_mul,
    abs_of_nonneg (boson_nonneg x i), div_le_iff₀ (rate_pos M β t)]
  have ht := Finset.single_le_sum (f := fun e => |t e|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ (x.1.edge i))
  calc
    _ ≤ (1 + |β|) * (1 + ∑ e, |t e|) * (M + 1 : ℝ) := by
      have hn := boson_nonneg x i
      gcongr
      · linarith
      · linarith
      · exact boson_le x i
    _ = _ := by unfold rate; ring

theorem hops_le (β : ℝ) (t : V × V → ℝ) (x : Line V M) :
    |∏ i, β * t (x.1.edge i) * boson x i / rate M β t| ≤ (1/4 : ℝ)^x.1.n := by
  rw [Finset.abs_prod]
  have h := Finset.prod_le_prod₀
    (s := (Finset.univ : Finset (Fin x.1.n))) (fun _ _ => abs_nonneg _)
    (fun i _ => hop_factor β t x i)
  simpa using h

theorem single_bound (N : ℕ) (β : ℝ) (t : V × V → ℝ) (U : State V M → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |single N β t U x| ≤ B * (1/4 : ℝ)^x.1.n := by
  obtain ⟨B,hB,h⟩ := (diagBM β U).bound
  refine ⟨B,hB,fun x => ?_⟩
  unfold single
  split
  · rw [abs_mul]
    exact mul_le_mul (h x) (hops_le β t x) (abs_nonneg _) hB
  · rw [abs_zero]
    positivity

theorem hops_meas (β : ℝ) (t : V × V → ℝ) (w : Word V M) :
    Measurable (fun τ => ∏ i : Fin w.n,
      (β * t (w.edge i) * boson (w,τ) i / rate M β t)) := by
  refine Finset.measurable_fun_prod (f := fun (i : Fin w.n) τ =>
    β * t (w.edge i) * boson (w,τ) i / rate M β t) Finset.univ (fun i _ => ?_)
  have a : Measurable (fun τ : ℕ → ℝ => ((w,τ), τ i.val)) :=
    (measurable_const.prodMk measurable_id).prodMk (measurable_pi_apply _)
  have hb : Measurable (fun τ => boson (w,τ) i) :=
    Real.continuous_sqrt.measurable.comp
      (((occ_meas (w.edge i).1).comp a).mul (((occ_meas (w.edge i).2).comp a).add measurable_const))
  exact (measurable_const.mul hb).div_const _

theorem single_meas (N : ℕ) (β : ℝ) (t : V × V → ℝ) (U : State V M → ℝ) :
    Measurable (single N β t U) := by
  apply measurable_from_prod_countable_right
  intro w
  have hn : MeasurableSet {τ | number (w,τ) = N} := by
    by_cases h : (∑ j, (w.start j).val) = N <;> simp [number,h]
  exact Measurable.ite (p := fun τ => legal (w,τ) ∧ number (w,τ) = N)
    ((legal_meas w).inter hn)
    (((diagBM β U).meas.comp measurable_prodMk_left).mul (hops_meas β t w)) measurable_const

theorem singleBM (N : ℕ) (β : ℝ) (t : V × V → ℝ) (U : State V M → ℝ) :
    BM (single N β t U) := by
  obtain ⟨B,hB,h⟩ := single_bound N β t U
  exact ⟨single_meas N β t U, B,hB,fun x =>
    (h x).trans (mul_le_of_le_one_right hB (pow_le_one₀ (by norm_num) (by norm_num)))⟩

theorem read_meas (a : V × V → ℤ) (b : ℤ → ℝ) :
    Measurable (fun x : Line V M => b (winding a x)) :=
  (measurable_of_countable (fun w : Word V M => b (∑ i, a (w.edge i)))).comp measurable_fst

theorem readBM (a : V × V → ℤ) {b : ℤ → ℝ} (hb : ∃ c, 0 ≤ c ∧ ∀ w, |b w| ≤ c) :
    BM (fun x : Line V M => b (winding a x)) := by
  obtain ⟨c,hc,h⟩ := hb
  exact ⟨read_meas a b, c, hc, fun x => h _⟩

theorem wind_le (a : V × V → ℤ) (x : Line V M) :
    |(winding a x : ℝ)| ≤ (2:ℝ)^x.1.n * ∑ e, |(a e : ℝ)| := by
  unfold winding
  rw [Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let c := ∑ e, |(a e : ℝ)|
  calc
    _ ≤ ∑ _ : Fin x.1.n, c := Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (f := fun e => |(a e : ℝ)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ _)
    _ = (x.1.n : ℝ) * c := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      exact_mod_cast (Nat.lt_two_pow_self (n := x.1.n)).le

theorem momentBM (N : ℕ) (β : ℝ) (t : V × V → ℝ) (U : State V M → ℝ)
    (a : V × V → ℤ) (k : ℕ) (hk : k ≤ 2) :
    BM (fun x => (winding a x : ℝ)^k * single N β t U x) := by
  obtain ⟨B,hB,h⟩ := single_bound N β t U
  let c := ∑ e, |(a e : ℝ)|
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(read_meas a (fun w => (w:ℝ)^k)).mul (single_meas N β t U),
    c^k * B, by positivity, fun x => ?_⟩
  dsimp only
  rw [abs_mul, abs_pow]
  calc
    _ ≤ ((2:ℝ)^x.1.n * c)^k * (B * (1/4:ℝ)^x.1.n) :=
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (wind_le a x) _) (h x)
        (abs_nonneg _) (by positivity)
    _ ≤ (2:ℝ)^(x.1.n*2) * c^k * (B * (1/4:ℝ)^x.1.n) := by
      rw [mul_pow, ← pow_mul]
      gcongr
      norm_num
    _ = c^k * B := by
      rw [Nat.mul_comm, pow_mul, show (2:ℝ)^2 = 4 by norm_num, div_pow, one_pow]
      field_simp

theorem single_phase {N : ℕ} {β : ℝ} {t : V × V → ℝ} {U : State V M → ℝ}
    {x : Line V M} (hβ : 0 < β) (hx : single N β t U x ≠ 0) :
    legal x ∧ phase (single N β t U x) = phase (mark t x) := by
  unfold single at hx ⊢
  split
  · rename_i h
    rw [ite_eq_left h] at hx
    refine ⟨h.1, ?_⟩
    let c := ∏ i, β * boson x i / rate M β t
    have he : (∏ i, β * t (x.1.edge i) * boson x i / rate M β t) = mark t x * c := by
      unfold mark c
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      ring
    rw [he] at hx ⊢
    have hc : 0 < c := lt_of_le_of_ne
      (Finset.prod_nonneg fun i _ =>
        div_nonneg (mul_nonneg hβ.le (boson_nonneg _ _)) (rate_pos ..).le)
      (right_ne_zero_of_mul (right_ne_zero_of_mul hx)).symm
    rw [phase_mul, phase_mul, phase_pos hc, phase_pos (Real.exp_pos _), one_mul, mul_one]
  · rename_i h
    simp [h] at hx

end Ohmic
