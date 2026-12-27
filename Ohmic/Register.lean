module

public import Ohmic.Frame
public import Ohmic.Period

/-! Edge clocks, directed species currents and their Ohmic site factors. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

variable {V E Ω : Type} {B n : ℕ}

abbrev Slot := Option Mark
abbrev Stream (B n : ℕ) := Fin B → Word Slot n

def pack : (E → Stream B n) ≃ Record E B n where
  toFun x b i e := x e b i
  invFun x e b i := x b i e
  left_inv _ := rfl
  right_inv _ := rfl

def orient (b : Bool) : ℤ := if b then 1 else -1

def hop (s : Bool) (m : Mark) : ℤ := if m.1 = s then orient m.2 else 0

def diff (m : Mark) := hop true m - hop false m

theorem diff_sq (m : Mark) : diff m ^ 2 = 1 := by
  rcases m with ⟨_ | _, _ | _⟩ <;> decide

theorem diff_ne (m : Mark) : diff m ≠ 0 :=
  fun h => by simpa [h] using diff_sq m

def cursor (f : Slot → ℤ) (x : Stream B n) (a : Time B n) :=
  (∑ b, if b < a.1 then total f (x b) else 0) + pre f (x a.1) a.2.val

def signal (x : Stream B n) := cursor (markCharge diff) x

def amps (s : Bool) (x : Stream B n) := cursor (markCharge (hop s)) x

def flux (s : Bool) (x : Stream B n) := ∑ b, total (markCharge (hop s)) (x b)

def visits (x : Stream B n) := ∑ b, ∑ i, deg (x b i)

def weight (C J : ℝ) (x : Stream B n) := rate C B J n ^ visits x

theorem signal_eq (x : Stream B n) (a : Time B n) :
    signal x a = amps true x a - amps false x a := by
  have h (m : Slot) : markCharge diff m =
      markCharge (hop true) m - markCharge (hop false) m := by
    cases m <;> simp [markCharge,diff]
  have e (p : Prop) [Decidable p] (u v : ℤ) :
      (if p then u-v else 0) = (if p then u else 0) - (if p then v else 0) := by split <;> ring
  simp only [signal,amps,cursor,total,pre,h,sum_sub_distrib,e]
  ring

theorem weight_nn {C J : ℝ} (hc : 0 ≤ C) (hj : 0 ≤ J) (x : Stream B n) :
    0 ≤ weight C J x := by unfold weight rate cell; positivity

theorem tilt {C J : ℝ} (a : ℝ) (x : Stream B n) :
    weight C (a*J) x = a ^ visits x * weight C J x := by
  simp only [weight,rate,mul_assoc,mul_pow]

variable [Fintype E]

theorem mass_pack (C J : ℝ) (x : E → Stream B n) :
    clockMass C J (pack x) = Tensor.law (weight C J) x := by
  simp only [clockMass,weight_trace,number,size,Tensor.law,weight,visits,← Finset.prod_pow_eq_pow_sum]
  conv_rhs => rw [Finset.prod_comm]
  refine prod_congr rfl fun i _ => ?_
  rw [Finset.prod_comm]
  rfl

def inc (A : E → V → ℤ) (e : E) (m : Mark) (v : V) := diff m * A e v

def path (A : E → V → ℤ) (f : Stream B n → Time B n → ℤ) (v : V)
    (x : E → Stream B n) (a : Time B n) := ∑ e, f (x e) a * A e v

theorem charge_pack (A : E → V → ℤ) (x : E → Stream B n) (v : V) (b : Fin B) (i : Fin n) :
    charge (inc A) (pack x b i) v = ∑ e, markCharge diff (x e b i) * A e v := by
  rw [charge,Finset.sum_apply]
  refine sum_congr rfl fun e _ => ?_
  change markCharge (inc A e) (x e b i) v = _
  cases x e b i <;> simp [markCharge,inc]

theorem total_pack (A : E → V → ℤ) (x : E → Stream B n) (v : V) (b : Fin B) :
    total (charge (inc A)) (pack x b) v = ∑ e, total (markCharge diff) (x e b) * A e v := by
  simp only [total,Finset.sum_apply,charge_pack,sum_mul]
  rw [sum_comm]

theorem prefix_pack (A : E → V → ℤ) (x : E → Stream B n) (v : V)
    (b : Fin B) (k : ℕ) :
    pre (charge (inc A)) (pack x b) k v = ∑ e, pre (markCharge diff) (x e b) k * A e v := by
  simp only [pre,Finset.sum_apply,sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i.val < k <;> simp [hi,charge_pack]

theorem cumulative_pack (A : E → V → ℤ) (x : E → Stream B n) (a : Time B n) (v : V) :
    cumulative (inc A) (pack x) a v = path A signal v x a := by
  simp only [cumulative,within,Pi.add_apply,Finset.sum_apply,prefix_pack,path,signal,cursor,
    add_mul,sum_add_distrib]
  congr 1
  conv_rhs => simp only [sum_mul]; rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : b < a.1 <;> simp [hb,total_pack]

def bath (A : E → V → ℤ) (w C : ℝ) (t : Time B n → ℝ) (v : V)
    (x : E → Stream B n) := Real.exp (-action w C t fun a => (path A signal v x a : ℝ))

theorem bath_pos (A : E → V → ℤ) (w C : ℝ) (t : Time B n → ℝ) (v : V)
    (x : E → Stream B n) : 0 < bath A w C t v x := Real.exp_pos _

theorem bath_le [NeZero B] {w C : ℝ} {t : Time B n → ℝ} (hw : 0 < w) (hu : w < 1)
    (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) (A : E → V → ℤ) (v : V)
    (x : E → Stream B n) : bath A w C t v x ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (action_nn hw hu ht _))

variable [Fintype V]

theorem damped_pack (A : E → V → ℤ) (w C J : ℝ) (t : Time B n → ℝ)
    (x : E → Stream B n) : damped (inc A) w C J t (pack x) =
      Tensor.law (weight C J) x * ∏ v, bath A w C t v x := by
  simp only [damped,mass_pack,influence,bath,← Real.exp_sum,sum_neg_distrib]
  unfold line
  simp only [cumulative_pack]

end Clock

end Phase
end Ohmic
