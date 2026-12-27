module

public import Ohmic.NoTies

/-! Exact allocation of the edge-clock integral to products of independent continuous event times. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

open MeasureTheory

variable {B n k : ℕ} {E : Type}

abbrev Position (E : Type) (B n : ℕ) := E × Stamp B n

def unroll (B n : ℕ) (E : Type) : (Position E B n → Slot) ≃ (E → Stream B n) where
  toFun x e b i := x (e,b,i)
  invFun y a := y a.1 a.2.1 a.2.2
  left_inv _ := rfl
  right_inv _ := rfl

def layout (B n k : ℕ) (E : Type) :
    Listing E k × (Fin k → Stamp B n) ≃ Listing (Position E B n) k where
  toFun p i := ((indexOf p.1 i,p.2 i),(p.1 i).2)
  invFun r := (fun i => ((r i).1.1,(r i).2),fun i => (r i).1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def record (l : Listing E k) (t : Fin k → Stamp B n) :=
  unroll B n E (assign (layout B n k E (l,t)))

def sample (F : (E → Stream B n) → ℝ) (l : Listing E k) (t : Fin k → Stamp B n) :=
  bit (distinct (layout B n k E (l,t))) * F (record l t)

variable [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
theorem sum_layout (F : (E → Stream B n) → ℝ) (k : ℕ) :
    ∑ l : Listing E k, ∑ t, sample F l t =
      ∑ q : Listing (Position E B n) k, bit (distinct q) * F (unroll B n E (assign q)) := by
  rw [← Fintype.sum_prod_type' (fun l t => sample F l t)]
  exact Equiv.sum_comp (layout B n k E)
    (fun q => bit (distinct q) * F (unroll B n E (assign q)))

omit [DecidableEq E] in
theorem degree_count (x : Position E B n → Slot) :
    (slots x).card = ∑ e, visits (unroll B n E x e) := by
  simp only [slot_count,Fintype.sum_prod_type,visits,unroll,Equiv.coe_fn_mk]

theorem sample_hasSum (r : ℝ) (F : (E → Stream B n) → ℝ) :
    HasSum (fun k : ℕ => r^k / k.factorial * ∑ l : Listing E k, ∑ t, sample F l t)
      (∑ y, (∏ e, r^visits (y e)) * F y) := by
  have he := series_to_finite r (fun x => F (unroll B n E x))
  simp only [sum_layout]
  rw [← Equiv.sum_comp (unroll B n E) (fun y => (∏ e, r^visits (y e)) * F y)]
  simp only [Finset.prod_pow_eq_pow_sum]
  simpa only [degree_count] using he

variable [NeZero B] [NeZero n]

def discrete (F : (E → Stream B n) → ℝ) (l : Listing E k) :=
  ∫ u, sample F l (tags B n u) ∂cubeTime k

theorem allocation (r : ℝ) (F : (E → Stream B n) → ℝ) :
    HasSum (fun k : ℕ => ∑ l : Listing E k,
      (r * (B*n:ℕ))^k / k.factorial * discrete F l)
      (∑ y, (∏ e, r^visits (y e)) * F y) := by
  refine (sample_hasSum r F).congr_fun fun k => ?_
  simp only [discrete,tags_integral,mean,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_pow,← mul_sum]
  have ht : (0:ℝ) < (↑(B*n):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos B) (NeZero.pos n))
  rw [mul_pow]
  field_simp

end Clock.Dyson

end Phase
end Ohmic
