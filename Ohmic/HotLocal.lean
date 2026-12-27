module

public import Ohmic.HotStart
public import Ohmic.HotRate

/-! Bose clocks with exact balance away from a prescribed set of possible sources. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic.Phase.Clock.Dyson.Hot

open Classical QXY QXY.Ray Finset Fock Tensor

variable {B n : ℕ} {V E : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    {A : E → V → ℤ} {H : E → Finset V} {m : Matter}

def permit (A : E → V → ℤ) (S : Finset V) (i : V) (x : E → Stream B n) :=
  moderate A i x ∧ (i ∈ S ∨ ∀ s, transfer A s x i = 0)

def rule (H : E → Finset V) (A : E → V → ℤ) (m : Matter) (S : Finset V)
    (i : V) (x : m.History E n) : ℝ :=
  if permit A S i x then m.d.physical H A m.w m.C i x / refSite m.d (bins m.b) n else 0

def warm (m : Matter) := m.Proper ∧ 3*m.d.γ ≤ 1 ∧ dilute m

omit [DecidableEq E] in
theorem rule_uses (h : Linked H A) (m : Matter) (S : Finset V) (i : V) :
    Uses (Thin.incident H i) (rule (n:=n) H A m S i) := by
  intro x y he
  have hh (s) : transfer A s x i = transfer A s y i := Well.uses_transfer h i s x y he
  have ht : permit A S i x ↔ permit A S i y := by simp only [permit,moderate,hh]
  rw [rule,rule]
  by_cases hx : permit A S i x
  · rw [ite_eq_left hx,ite_eq_left (ht.mp hx),m.d.uses_physical h m.w m.C i x y he]
  rw [ite_eq_right hx,ite_eq_right (mt ht.mpr hx)]

omit [DecidableEq E] in
theorem rule_off (h : m.Proper) (H : E → Finset V) (A : E → V → ℤ) (S : Finset V) (i : V) :
    rule H A m S i (fun _ => off (bins m.b) n) = 1 := by
  have he : permit A S i (fun _ => off (bins m.b) n) := by simp [permit,moderate,transfer_off]
  rw [rule,ite_eq_left he,Well.physical,bath_off,mul_one,Well.particles,ite_eq_left he.1,
    level_off,static_site,div_self (ref_pos h.well).ne']

omit [DecidableEq E] in
theorem rule_bound (h : warm m) (H : E → Finset V) (A : E → V → ℤ) (S : Finset V) (i : V)
    (x : m.History E n) : rule H A m S i x ∈ Set.Icc 0 4 := by
  have hp := ref_pos (n:=n) (B:=bins m.b) h.1.well
  rw [rule]
  split
  · next hx =>
      refine ⟨div_nonneg (Well.physical_nn h.1.well ..) hp.le,(div_le_iff₀ hp).mpr ?_⟩
      have hb := bath_le (C:=m.C) h.1.low (h.1.high.trans_lt (by norm_num))
        (instant_time (NeZero.pos (bins m.b)) n) A i x
      rw [Well.physical]
      refine (mul_le_of_le_one_right (Well.particles_estimate h.1.well H A i x).1 hb).trans ?_
      rw [Well.particles,ite_eq_left hx.1]
      exact site_bound h.1.well h.2.1 _ _ _
  exact ⟨le_rfl,by norm_num⟩

omit [DecidableEq E] in
theorem rule_modest (h : warm m) (hw : Wires H A) (S : Finset V) (n : ℕ) :
    Modest H visits 4 (rule (n:=n) H A m S) := by
  refine ⟨rule_uses hw.link m S,fun i x hx => ?_,
    fun i x => (rule_bound h H A S i x).1, fun i x => ?_⟩
  · rw [quiet_uses hx (rule_uses hw.link m S i),rule_off h.1]
  exact (rule_bound h H A S i x).2.trans
    (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num)))

omit [DecidableEq E] in
theorem is_small (h : warm m) (hw : Wires H A) (n : ℕ) :
    Small H (visits (B:=bins m.b) (n:=n)) (bare m.b m.J) :=
  ⟨hw.ends,hw.degree,bare_nn _ h.1.jump.le,rest_mass m n,edge_tilt h.1 h.2.2 n⟩

end Ohmic.Phase.Clock.Dyson.Hot
