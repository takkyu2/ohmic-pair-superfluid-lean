module

public import Ohmic.Contact

/-! The infimum estimates concern a nonempty class at every strictly positive tolerance. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology

namespace Ohmic.Fock

open Classical Net Laplace

theorem approximate_exists {V : Type} [Fintype V] [Nonempty V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (J : V → V → ℝ)
    {p t δ : ℝ} (hp : 1 < p) (ht : 0 < t) (u : ℝ) (hd : 0 < δ) :
    ∃ v : V × V → Packet V p, approximateGround J t u δ v := by
  let E := (pairNet J).bottom p t (u*A p t)
  have hm : E < E + δ*A p t :=
    lt_add_of_pos_right _ (mul_pos hd (A_pos hp ht))
  by_contra hn
  apply hm.not_ge
  apply le_csInf ((pairNet J).quotients_inhabited ..)
  rintro _ ⟨v,hv,rfl⟩
  rw [le_div_iff₀ hv]
  by_contra! he
  exact hn ⟨v,hv,he.le⟩

end Ohmic.Fock
