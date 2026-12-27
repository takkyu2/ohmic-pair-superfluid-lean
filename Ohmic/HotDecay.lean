module

public import Ohmic.HotSource

/-! Exponential decay of the actual normalized Bose correlations in continuous time. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic.Phase.Clock.Dyson.Hot

open Classical QXY QXY.Ray Finset Fock Tensor

variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {m : Matter} {b : E → V × V} {a : E → ℤ} {d : V → ℕ} {l n : ℕ} {x y : V}

variable {q : V × Bool → ℤ}

theorem finite_decay (h : warm m) (hw : Wires (corners b) (flowCharge b))
    (hq : Test x y q) (hr : changes b 0 d) (hxy : d x + l ≤ d y) (n : ℕ) :
    finiteSum (corners b) (flowCharge b) m n (fun z => bit (balance (flowCharge b) z + q = 0)) ≤
    4 * (1/2:ℝ)^l * finiteSum (corners b) (flowCharge b) m n
      (fun z => bit (balance (flowCharge b) z = 0)) := by
  rw [source_eq hq h.1,← closed_mass h.1]
  obtain ⟨s,hs⟩ := hq.recover
  have he := path (F:=fun u => balance (flowCharge b) (flows u) + q = 0)
    (is_small h hw n) (rule_modest h hw {x,y} n) l x (fun _ _ hu => source_path hs hr hxy hu)
  have hh := insert_bound h hw n x {y}
  have hh' := insert_bound h hw n y ∅
  simp only [insert_empty_eq] at hh'
  refine le_trans (mul_le_mul_of_nonneg_left he (scale_pos h.1 V n).le) ?_
  rw [show ∀ t u v : ℝ, 4*t*(u*v) = u*(t*(4*v)) from fun _ _ _ => by ring]
  apply mul_le_mul_of_nonneg_left _ (scale_pos h.1 V n).le
  exact mul_le_mul_of_nonneg_left (by linarith only [hh,hh']) (by positivity)

theorem decay (h : warm m) (hw : Wires (corners b) (flowCharge b))
    (hq : Test x y q) (hr : changes b 0 d) (hxy : d x + l ≤ d y) :
    Micro.ratio (corners b) (flowCharge b) m q ∈ Set.Icc 0 (4 * (1/2:ℝ)^l) := by
  refine ⟨div_nonneg (tsum_nonneg (Micro.sector_weight _ _ hw h.1 hq.bounded).nn)
    (Micro.partition_pos _ _ hw h.1).le,?_⟩
  rw [Micro.ratio_eq _ _ hw h.1 hq.bounded,div_le_iff₀ (Z_pos _ _ h.1)]
  exact le_of_tendsto_of_tendsto
    (clock_limit _ _ h.1 (observable.mask (fun z => balance (flowCharge b) z + q = 0)))
    ((clock_limit _ _ h.1 (observable.mask (fun z => balance (flowCharge b) z = 0))).const_mul _)
    (.of_forall fun _ => finite_decay h hw hq hr hxy _)

end Ohmic.Phase.Clock.Dyson.Hot
