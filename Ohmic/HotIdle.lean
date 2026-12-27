module

public import Ohmic.HotBase

/-! The all-empty tape and all its local observables. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic.Phase.Clock.Dyson.Hot

open Classical QXY QXY.Ray Finset Fock Tensor

variable {B n : ℕ} {V E : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    {A : E → V → ℤ} {H : E → Finset V} {m : Matter}

def off (B n : ℕ) : Stream B n := fun _ _ => none

theorem off_iff (x : Stream B n) : visits x = 0 ↔ x = off B n := by
  simp [visits,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),deg,off,funext_iff]

theorem idle_visits (B n : ℕ) : visits (off B n) = 0 := (off_iff _).mpr rfl

omit [DecidableEq E] [DecidableEq V] in
theorem transfer_off (A : E → V → ℤ) (v : V) (s) :
    transfer A s (fun _ => off B n) v = 0 := by
  simp [transfer,net,flux,total,off,markCharge]

omit [DecidableEq E] [DecidableEq V] in
theorem level_off (A : E → V → ℤ) (v : V) :
    level A v (fun _ => off B n) = 0 := by
  funext s a
  simp [level,path,amps,cursor,total,pre,off,markCharge]

omit [DecidableEq E] [DecidableEq V] in
theorem bath_off (A : E → V → ℤ) (v : V) (w C : ℝ) (t : Time B n → ℝ) :
    bath A w C t v (fun _ => off B n) = 1 := by
  simp [bath,Clock.action,path,signal,cursor,total,pre,off,markCharge,mean]

omit [DecidableEq E] in
theorem quiet_uses {v : V} {x : E → Stream B n} (h : clear H visits v x)
    {F : (E → Stream B n) → ℝ} (hf : Uses (Thin.incident H v) F) :
    F x = F (fun _ => off B n) :=
  hf _ _ fun e he => (off_iff _).mp (h e he)

theorem rest_mass (m : Matter) (n : ℕ) :
    (∑ x : Tape m.b n, bare m.b m.J x * (rest visits x)^2) = 1 := by
  rw [sum_eq_single (off (bins m.b) n)]
  · rw [bare_eq,rest,bit_true (idle_visits ..),idle_visits]
    simp
  · intro x _ hx
    rw [rest,bit_false (mt (off_iff _).mp hx)]
    norm_num
  simp

end Ohmic.Phase.Clock.Dyson.Hot
