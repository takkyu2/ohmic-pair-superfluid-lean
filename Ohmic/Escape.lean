module

public import Ohmic.Necessary

/-! Single-source exponential decay and an exponential bound on the probability of a nonzero relative winding. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

open Tensor

variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {b : E → V × V} {m : Matter} {c : Scheme m} {n : ℕ}
    {x y : V} {a : E → ℤ} {d : V → ℕ}

def closed (A : E → V → ℤ) (F : Current E → ℝ) (z : Current E) :=
  bit (balance A z = 0) * F z

def expect (H : E → Finset V) (A : E → V → ℤ) (m : Matter) (F : Current E → ℝ) :=
  thermal H A m (closed A F) / Z H A m

theorem single_decay (hc : c.works rarity) (hw : Wires (corners b) (flowCharge b))
    (s : Bool) (hr : changes b 0 d) (hxy : d x + n ≤ d y) :
    single (corners b) (flowCharge b) m s (dip x y) ≤ (1/2:ℝ)^n := by
  rw [single,div_le_iff₀ (Z_pos _ _ hc.proper)]
  have hb := ball_card (fun e => (hw.ends e).le) hw.degree
  refine force_mass (u:=one s (dip x y)) (G:=walk (ball (corners b)) n x)
    (F:=fun z => balance (flowCharge b) z + one s (dip x y) = 0) hc hw (fun _ h => h)
    (fun _ _ ht hd => open_walk ht hd hr hxy) ?_
  exact fun _ hn ho => scarce hn ho hb n x

theorem winding_rare (hc : c.works rarity) (hw : Wires (corners b) (flowCharge b))
    (hr : changes b a d) (hcut : crossCut b a d (n+1)) :
    expect (corners b) (flowCharge b) m (fun z => bit (opposite a z ≠ 0)) ≤
      (Fintype.card V:ℝ)*(1/2:ℝ)^(n+1) := by
  rw [expect,div_le_iff₀ (Z_pos _ _ hc.proper)]
  have hh : closed (flowCharge b) (fun z => bit (opposite a z ≠ 0)) =
      (fun z => bit (balance (flowCharge b) z = 0 ∧ opposite a z ≠ 0)) :=
    funext fun z => (bit_and _ _).symm
  rw [hh]
  have hb := ball_card (fun e => (hw.ends e).le) hw.degree
  refine force_mass (u:=0) (G:=fun U => ∃ x ∈ univ, walk (ball (corners b)) (n+1) x U)
    hc hw (fun _ h => by rw [h.1,add_zero]) (fun _ _ ht hd =>
    winding_walk ht hd.1 hd.2 hr hcut) ?_
  intro w hn ho
  refine (price_union hn univ (walk (ball (corners b)) (n+1))).trans ?_
  simpa only [card_univ,nsmul_eq_mul,mul_assoc] using
    (sum_le_card_nsmul univ _ _ (fun x _ => scarce hn ho hb (n+1) x))

end Clock.Dyson

end Phase
end Ohmic
