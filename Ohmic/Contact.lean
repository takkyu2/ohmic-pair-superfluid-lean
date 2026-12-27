module

public import Ohmic.Square

/-! Uniform binding and near-minimizer contact probability on square tori. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Fock

open Classical

open Net Laplace

variable {V : Type} [Fintype V] {J : V → V → ℝ} {z p t u : ℝ}

variable [MeasurableSpace V] [MeasurableSingletonClass V]

theorem square_uniform (hp : 1 < p) (hu : 0 ≤ u) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ L : ℕ, ∀ [NeZero L], 3 ≤ L →
      |binding (square L) p t (u*A p t)/A p t - max (8-u) 0| < ε := by
  filter_upwards [binding_uniform hp (show (0:ℝ) ≤ 4 by norm_num) hu,
    (binding_limit hp 4 u).eventually (gt_mem_nhds he)] with t h1 h2
  intro L _ hL
  let : Fact (1 < L) := ⟨by omega⟩
  simpa only [show (2:ℝ)*4 = 8 by norm_num] using
    (h1 _ _ (square_regular hL)).trans_lt h2

theorem square_binding (hp : 1 < p) (hu : 0 < u) (hw : u < 8) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < u*A p t ∧ u*A p t < 2*p ∧
      ∀ L : ℕ, ∀ [NeZero L], 3 ≤ L → 0 < binding (square L) p t (u*A p t) := by
  have ht : Tendsto (fun t => u*A p t) (𝓝[>] 0) (𝓝 0) := by
    simpa [A] using ((scale_limit.pow 2).div_const (2*p-1)).const_mul u
  filter_upwards [square_uniform hp hu.le (sub_pos.mpr hw),
    ht.eventually (gt_mem_nhds (by linarith : 0 < 2*p)), self_mem_nhdsWithin] with t h ht' ht0
  have ha := A_pos hp (mem_Ioi.mp ht0)
  refine ⟨mul_pos hu ha, ht',fun L _ hL => ?_⟩
  have hh := (abs_lt.mp (h L hL)).1
  rw [max_eq_left (by linarith)] at hh
  have hb : 0 < binding (square L) p t (u*A p t)/A p t := by linarith
  simpa only [zero_mul] using (lt_div_iff₀ ha).mp hb

def contact (J : V → V → ℝ) (v : V × V → Packet V p) :=
  (pairNet J).penalty v / size v

def approximateGround (J : V → V → ℝ) (t u δ : ℝ) (v : V × V → Packet V p) : Prop :=
  0 < size v ∧ (pairNet J).energy t (u*A p t) v ≤
    ((pairNet J).bottom p t (u*A p t) + δ*A p t) * size v

omit [MeasurableSingletonClass V] in
theorem contact_le {v : V × V → Packet V p} (hv : 0 < size v) : contact J v ≤ 1 := by
  rw [contact,div_le_one hv]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_of_le_one_left ((psd_inner _).nn _) (max_site J i)

theorem contact_estimate (h : Lattice J z) (hp : 1 < p) (ht : 0 < t)
    (hu : 0 ≤ u) {s δ : ℝ} (hs : 0 < s) {v : V × V → Packet V p}
    (hv : approximateGround J t u δ v) :
    (pairNet J).bottom p t ((u+s)*A p t)/A p t -
      (pairNet J).bottom p t (u*A p t)/A p t ≤ δ + s * contact J v := by
  have ha := A_pos hp ht
  have hm := (pairNet J).bottom_le
    (h.pair_regular.bounded p ht.le (mul_nonneg (add_nonneg hu hs.le) ha.le)) hv.1
  have he := hv.2
  rw [energy] at hm he
  rw [contact,← mul_div_assoc,← sub_div,div_le_iff₀ ha]
  apply le_of_mul_le_mul_right _ hv.1
  rw [mul_assoc, mul_comm (A p t),← mul_assoc,add_mul δ,div_mul_cancel₀ _ hv.1.ne']
  linarith

theorem square_contact (hp : 1 < p) (hu : 0 ≤ u) (hw : u < 8)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ L : ℕ, ∀ [NeZero L], 3 ≤ L →
      ∀ v : Square L × Square L → Packet (Square L) p,
        approximateGround (square L) t u δ v →
        |contact (square L) v - 1| < ε := by
  let s := (8-u)/2
  have hs : 0 < s := by unfold s; linarith
  have hsu : u+s < 8 := by unfold s; linarith
  have hsu' := add_nonneg hu hs.le
  let δ := s*ε/4
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,?_⟩
  filter_upwards [self_mem_nhdsWithin, Net.uniform hp hu (K := 2*4) (M := 1) (η := 2)
    (by norm_num) (by norm_num) (by norm_num),
    Net.uniform hp hsu' (K := 2*4) (M := 1) (η := 2) (by norm_num) (by norm_num) (by norm_num),
    (modulus_limit hp (2*4) 1 2 u).eventually (gt_mem_nhds hd),
    (modulus_limit hp (2*4) 1 2 (u+s)).eventually (gt_mem_nhds hd)]
    with t ht h1 h2 h3 h4
  intro L _ hL v hv
  let : Fact (1 < L) := ⟨by omega⟩
  have h := square_regular hL
  have ha := h1 _ _ (pairNet (square L)) h.pair_regular h.pair_compatible
    (max_site _) (other_site _)
  have hb := h2 _ _ (pairNet (square L)) h.pair_regular h.pair_compatible
    (max_site _) (other_site _)
  rw [h.pair_edge hu, min_eq_left (by linarith)] at ha
  rw [h.pair_edge hsu', min_eq_left (by linarith)] at hb
  have h5 := contact_estimate h hp (mem_Ioi.mp ht) hu hs hv
  have h6 := (abs_lt.mp (ha.trans_lt h3)).2
  have h7 := (abs_lt.mp (hb.trans_lt h4)).1
  rw [abs_lt]
  refine ⟨?_,by linarith [contact_le (J := square L) hv.1]⟩
  apply lt_of_mul_lt_mul_left _ hs.le
  have hh : 4 * δ = s * ε := by unfold δ;ring
  linarith only [hd,h5,h6,h7,hh]

end Fock
end Ohmic
