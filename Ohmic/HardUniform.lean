module

public import Ohmic.HardTranslations

/-! Volume- and density-uniform second-order comparison on all square tori. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

variable {p t u ε : ℝ} {L : ℕ}

theorem accurate_mono [MeasurableSpace V] [MeasurableSingletonClass V]
    {δ : ℝ} (hp : 1 < p) (h : PerParticle J n p t u δ) (he : δ ≤ ε) :
    PerParticle J n p t u ε :=
  h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (A_nn hp t))
    (pop_nn n))

theorem error_budget {r : ℝ} {m : ℕ} (hu : 0 ≤ u) (he : 0 < ε)
    (hm : 24*(8+u) < (m:ℝ)*ε) (h1 : 1 ≤ r) (h2 : r ≤ 2) (h3 : (m:ℝ)*(r-1) ≤ 4) :
    ε/8 + 8*(r-1) ≤ ε ∧ r^2*(ε/8)+(r^2-1)*(8+u) ≤ ε := by
  have hr : 0 ≤ r-1 := sub_nonneg.mpr h1
  have h : (r-1)*(8+u) ≤ ε/6 := by
    nlinarith only [mul_le_mul_of_nonneg_right hm.le hr,
      mul_le_mul_of_nonneg_right h3 he.le]
  have h' : r^2-1 ≤ 3*(r-1) := by nlinarith
  constructor
  · nlinarith only [he,h,mul_nonneg hu hr]
  nlinarith only [h,mul_le_mul_of_nonneg_right h' (show 0 ≤ 8+u by linarith),
    mul_le_mul_of_nonneg_right (show r^2 ≤ 4 by nlinarith) he.le]


theorem small_range (hp : 1 < p) (hu : 0 ≤ u) (M : ℕ) (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ r : ℝ, 1 ≤ r → r ≤ 2 → Small M p (r*t) u ε := by
  obtain ⟨b,hb,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (small hp hu M he)
  change 0 < b at hb
  apply mem_nhdsGT_iff_exists_Ioo_subset.mpr
  refine ⟨b/2,show 0 < b/2 by positivity,?_⟩
  rintro t ⟨ht,hb'⟩ r h1 h2
  exact hh (show r*t ∈ Ioo 0 b from
    ⟨mul_pos (by linarith) ht,by nlinarith⟩)

theorem per_particle (hp : 1 < p) (hu : 0 ≤ u) (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ (n : Bool → ℕ),
      ∀ [Nonempty (Basis (Square L) n)], PerParticle (square L) n p t u ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (3:ℝ) (24*(8+u)/ε))
  obtain ⟨hm₀,hm₁⟩ := max_lt_iff.mp hm
  have hm' : 4 ≤ m := by exact_mod_cast (show (3:ℕ) < m by exact_mod_cast hm₀)
  have hm'' : 24*(8+u) < (m:ℝ)*ε := (div_lt_iff₀ he).mp hm₁
  filter_upwards [self_mem_nhdsWithin,small_range hp hu (m^2) (show 0 < ε/8 by positivity)]
    with t ht hs L _ hL n _
  change 0 < t at ht
  have h0 : Small (m^2) p t u (ε/8) := by simpa only [one_mul] using hs 1 le_rfl (by norm_num)
  have g := square_regular hL
  have hg : Graph (square L) := ⟨g.bin,g.sym,g.diag⟩
  have hz (i : Square L) : ∑ j, square L i j ≤ 4 := (g.row i).le
  rcases le_or_gt L m with hle|hgt
  · have hv : Fintype.card (Square L) ≤ m^2 := by
      simp only [Square,Fintype.card_prod,ZMod.card,sq]
      exact Nat.mul_le_mul hle hle
    exact accurate_mono hp (h0 (Square L) hv _ hg n) (by linarith)
  obtain ⟨r,h1,h2,h3,h4⟩ := intact_ratio hm' hgt.le
  have hc := translated_cover h4
  have ha (a : Square L) := keep_graph hg (translate m a)
  have hh (a : Square L) := cells_translated (by omega : 0 < m) a
  have hd (a : Square L) := disconnected hp ht hu h0 _ _ le_rfl _ (ha a) (hh a) n
  have hr (a : Square L) := disconnected hp (mul_pos (by linarith : 0 < r) ht)
    hu (hs r h1 h2) _ _ le_rfl _ (ha a) (hh a) n
  obtain ⟨he₁,he₂⟩ := error_budget hu he hm'' h1 h2 h3
  have hm0 := pop_nn n
  exact abs_le.mpr ⟨(neg_le_neg (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he₂ (A_nn hp t)) hm0)).trans (lower_cover hg hz hc h1 hp ht hu hr),
    (upper_cover hg hz hc h1 hp ht hu hd).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he₁ (A_nn hp t)) hm0)⟩

theorem volume_uniform (hp : 1 < p) (hu : 0 ≤ u) (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ (n : Bool → ℕ),
      ∀ [Nonempty (Basis (Square L) n)], Accurate (square L) n p t u ε := by
  filter_upwards [per_particle hp hu (half_pos he)] with t h L _ hL n hn
  let x := Classical.choice hn
  have hh : pop n ≤ 2*Fintype.card (Square L) := by
    rw [pop,two_mul]
    exact add_le_add (size_bound x true) (size_bound x false)
  refine (h L hL n).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg (A_nn hp t) he.le)]

end Ohmic.Fock.Hard
