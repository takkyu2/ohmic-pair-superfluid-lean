module

public import Ohmic.ChaosShuffle
public import Ohmic.ChaosCoefficients

/-! Symmetric subspace of weighted Fock space and its sections. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Chaos

open Classical

open Real Finset

variable {Ω : Type} [MeasurableSpace Ω] {b : Reservoir Ω}

def Fixed (g : Room b) : Prop :=
  ∀ e : Shuffle, Lp.compMeasurePreserving (rotate e) (rotate_mp b e) g = g

variable {g h : Room b}

theorem Fixed.of_closure (hg : g ∈ closure (Set.range (place b))) : Fixed g := by
  intro e
  let F : Room b →+ Room b := Lp.compMeasurePreserving (rotate e) (rotate_mp b e)
  have hc : Continuous F := (Lp.isometry_compMeasurePreserving (rotate_mp b e)).continuous
  suffices ht : Set.range (place b) ⊆ {w | F w = id w} from
    closure_minimal ht (isClosed_eq hc continuous_id) hg
  rintro _ ⟨v,rfl⟩
  apply Lp.ext
  apply (Lp.coeFn_compMeasurePreserving (place b v) (rotate_mp b e)).trans
  filter_upwards [place_ae v, (rotate_mp b e).quasiMeasurePreserving.ae (place_ae v)] with p hp hq
  simp only [Function.comp_apply, id_eq, hq, hp, lift_rotate]

theorem Fixed.sub (hg : Fixed g) (hh : Fixed h) : Fixed (g-h) := by
  intro e
  rw [map_sub,hg e,hh e]

theorem Fixed.ae (hg : Fixed g) (e : Shuffle) :
    ∀ᵐ p ∂joined b, g (rotate e p) = g p := by
  have ht := Lp.coeFn_compMeasurePreserving g (rotate_mp b e)
  rw [hg e] at ht
  exact ht.symm

theorem Fixed.reorder (hg : Fixed g) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∀ᵐ x ∂space b n, residual g n (reindex Ω σ x) = residual g n x := by
  let e : Shuffle := Function.update (fun m => Equiv.refl (Fin m)) n σ
  have he : e n = σ := Function.update_self ..
  have ha := ae_of_ae_map (append_meas n).aemeasurable (Measure.ae_sum_iff.mp (hg.ae e) n)
  filter_upwards [ha] with x hx
  rw [rotate_at, he] at hx
  rw [residual,residual,hx, Chaos.reorder,weight_reorder]

end Ohmic.Fock.Chaos
