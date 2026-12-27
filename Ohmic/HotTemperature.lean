module

public import Ohmic.HotDisorder
public import Ohmic.CapHopping

/-! An explicit sufficient high-temperature condition independent of the occupation cap at fixed nominal hopping. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic.Phase.Clock.Dyson.Hot

open Classical QXY QXY.Ray Finset Fock Tensor

variable {m : Matter} {β : ℝ}

theorem at_beta (h : m.Proper) (hb : 0 < β) (hb' : β ≤ 1)
    (hγ : 3*β*m.d.γ ≤ 1) (ht : β*intensity m ≤ (1:ℝ)/2^57) : warm (m.atBeta β) := by
  refine ⟨⟨h.well.scale hb,mul_pos hb h.jump,mul_pos hb h.low,
    (mul_le_of_le_one_left h.low.le hb').trans h.high,
    mul_pos (Real.sqrt_pos.mpr hb) h.cp⟩,?_,?_⟩
  · change 3*(β*m.d.γ) ≤ 1
    rwa [← mul_assoc]
  have he : intensity (m.atBeta β) = β*intensity m := mul_assoc _ _ _
  rw [dilute,he]
  unfold cap
  linarith only [ht]

theorem stated (h : m.Proper) (hb : 0 < β) (hb' : β ≤ 1)
    (hγ : 3*β*m.d.γ ≤ 1) (ht : β*m.hopping*m.d.ν ≤ (1:ℝ)/2^57) :
    Micro.unscaled m β ∧ Micro.modesAt m β ∧ disordered (m.atBeta β) := by
  have hv : (m.d.ν:ℝ) ≠ 0 := by exact_mod_cast h.well.pos.ne'
  rw [Matter.hopping,mul_assoc,div_mul_cancel₀ _ hv] at ht
  exact ⟨Micro.unscaled_of h.low hb,Micro.modesAt_of h.low hb,disorder (at_beta h hb hb' hγ ht)⟩

theorem common (m : Matter) :
    ∃ B : ℝ, B ∈ Set.Ioo 0 1 ∧ ∀ β ∈ Set.Ioc 0 B,
      3*β*m.d.γ ≤ 1 ∧ β*intensity m ≤ (1:ℝ)/2^57 := by
  have hc : Continuous (fun r : ℝ => 3*r*m.d.γ) := by fun_prop
  have hd : Continuous (fun r : ℝ => r*intensity m) := by fun_prop
  have hγ : ∀ᶠ β in 𝓝 (0:ℝ), 3*β*m.d.γ < 1 :=
    hc.continuousAt.eventually (gt_mem_nhds (by simp))
  have ht : ∀ᶠ β in 𝓝 (0:ℝ), β*intensity m < (1:ℝ)/2^57 :=
    hd.continuousAt.eventually (gt_mem_nhds (by simp))
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (hγ.and ht)
  refine ⟨min (δ/2) (1/2),⟨by positivity,lt_of_le_of_lt (min_le_right ..) (by norm_num)⟩,?_⟩
  intro β hb
  have he : dist β 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_of_pos hb.1]
    linarith [hb.2.trans (min_le_left ..)]
  exact ⟨(h he).1.le,(h he).2.le⟩

end Ohmic.Phase.Clock.Dyson.Hot
