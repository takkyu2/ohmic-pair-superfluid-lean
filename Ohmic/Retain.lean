module

public import Ohmic.Counterflow

/-! The microscopic comparison also bounds the reference system on any injected family of bonds. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {E V L X : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V] [AddCommGroup X] [Fintype X]
    {m : Matter} {c : Scheme m} {q : ℝ}
    {H : E → Finset V} {A : E → V → ℤ}

omit [DecidableEq L] in
theorem keep_layers {s : Scale} {χ : E → Ch X} {P : Probe X} {p : X → ℝ}
    (hl : s.Layers H χ P p) {ι : L → E} (hι : Function.Injective ι) :
    s.Layers (fun e => H (ι e)) (fun e => χ (ι e)) P p := by
  obtain ⟨g,hg,hp,ho,hg'⟩ := hl
  refine ⟨g,hg,hp,ho,fun t => ?_⟩
  obtain ⟨r,hr,he⟩ := hg' t
  let k := fun e => bond s.active (χ e)
  let U := Thin.inside H t
  let S := Thin.inside (fun e => H (ι e)) t
  have hs : S.image ι ⊆ U := by
    intro e h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
  have h₀ : Safe (Probe.edgeSet k (U \ S.image ι)) :=
    Safe.prod _ fun e _ => s.ferromagnetic.safe (χ e)
  refine ⟨_,h₀.mul hr,?_⟩
  funext x
  rw [he,Pi.mul_apply,Pi.mul_apply,← mul_assoc]
  congr 1
  change (∏ e ∈ U, k e x) = (∏ j ∈ S, k (ι j) x) * ∏ e ∈ U \ S.image ι, k e x
  rw [← prod_sdiff hs,mul_comm,prod_image hι.injOn]

theorem compare_kept (hc : c.works q) (hw : Wires H A) {k : ℕ}
    (ht : ∀ᶠ n in atTop, c.Fine k n) (ξ ζ : E → Ch X)
    (hx : ∀ x : X, (↑(2*k+1:ℕ):ℤ) • x = 0) (P : Probe X)
    {ι : L → E} (hι : Function.Injective ι) :
    P.z (characteristic H A m ξ ζ) * P.n (fun x => ∏ e, bond c.s.w (ξ (ι e) * ζ (ι e)) x) ≤
      P.z (fun x => ∏ e, bond c.s.w (ξ (ι e) * ζ (ι e)) x) * P.n (characteristic H A m ξ ζ) := by
  have he := angle_converges H A hc.proper ξ ζ
  have hd (v : V) : (Thin.incident (fun e => H (ι e)) v).card ≤ 6 := by
    refine le_trans ?_ (hw.degree v)
    exact card_le_card_of_injOn ι (fun j hj =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩) hι.injOn
  refine le_of_tendsto_of_tendsto ((linear_tendsto he P.z).mul_const _)
    ((linear_tendsto he P.n).const_mul _) ?_
  filter_upwards [(tendsto_add_atTop_nat 1).eventually ht] with n hn
  exact c.s.layers hd (fun e => (hw.ends _).le) (keep_layers (hn.layers hw ξ ζ hx P) hι)

end Clock.Dyson

end Phase
end Ohmic
