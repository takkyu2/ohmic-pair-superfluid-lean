module

public import Ohmic.BoseTrace
public import Ohmic.Gas
public import Ohmic.BoseAction

/-! Exactly two square-root factors cancel the change from intensity to the physical hopping. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

namespace Micro

open MeasureTheory
variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (H : E → Finset V) (A : E → V → ℤ) {m : Matter} {k : ℕ}

def siteTrace (m : Matter) (v : V) (l : Listing E k) (u : Fin k → ℝ) :=
  ∑ i ∈ Well.space (m.d.ν+1),
    let N := fromStart (rise A l v) i
    (if legal m.d u N then
      potential m.d u N * ends m.d N * jumps u l (Thin.incident H v) N else 0) *
      Real.exp (-action m u N)

omit [Fintype V] in
theorem site_eq (hm : m.Proper) (v : V) (l : Listing E k) (u : Fin k → ℝ) :
    siteTrace H A m v l u = trace m.d u l (Thin.incident H v) (rise A l v) *
      Real.exp (-retarded m.w m.C u (difference (rise A l v))) := by
  simp only [siteTrace,action_start hm,trace,sum_mul]

def weight (m : Matter) (l : Events E) :=
  m.hopping ^ l.1 / l.1.factorial * ∫ u, ∏ v, siteTrace H A m v l.2 u ∂cubeTime l.1

def normal (V : Type) [Fintype V] (m : Matter) :=
  (Well.denom m.d.γ ^ 2) ^ Fintype.card V

omit [DecidableEq V] in
theorem normal_pos (hm : m.Proper) : 0 < normal V m :=
  pow_pos (pow_pos (Well.denom_pos hm.well.warm) _) _

theorem units_prod (hh : ∀ e, (H e).card = 2) (d : Well) (l : Listing E k) :
    ∏ v, units d l (Thin.incident H v) = (d.ν:ℝ)^k := by
  unfold units
  rw [Finset.prod_comm]
  have he (i : Fin k) : ∏ v : V, (if indexOf l i ∈ Thin.incident H v then
      Real.sqrt d.ν else 1) = d.ν := by
    simp only [Thin.incident,mem_filter,mem_univ,true_and]
    rw [prod_ite_mem _ _ (fun _ => _),univ_inter,prod_const,hh,Real.sq_sqrt (by positivity)]
  simp only [he,prod_const,card_univ,Fintype.card_fin]

theorem fixed_eq (hw : Wires H A) (hm : m.Proper) (l : Listing E k) (u : Fin k → ℝ)
    (h : ∀ v, limited A v (current l)) :
    ∏ v, siteTrace H A m v l u = (m.d.ν:ℝ)^k * normal V m * fixed H A m l u := by
  have he (v) : siteTrace H A m v l u =
      units m.d l (Thin.incident H v) * Well.denom m.d.γ^2 * site H A m v l u := by
    rw [site_eq H A hm,trace_eq hm.well _ _ _ _ (fun s => by simp [rise]),site,bosons,
      ite_eq_left (h v),mul_assoc]
  simp only [he,prod_mul_distrib,units_prod H hw.ends,prod_const,card_univ,normal,fixed]

theorem weight_eq (hw : Wires H A) (hm : m.Proper) (l : Events E)
    (h : ∀ v, limited A v (j l)) :
    weight H A m l = normal V m * p H A m l := by
  have he : m.hopping * (m.d.ν:ℝ) = intensity m := by
    rw [Matter.hopping,intensity,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm.well.pos.ne')]
  rw [weight,p,timeMass,← he,mul_pow]
  simp only [fixed_eq H A hw hm _ _ h,integral_const_mul]
  ring

end Micro

end Clock.Dyson

end Phase
end Ohmic
