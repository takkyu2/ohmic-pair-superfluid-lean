module

public import Ohmic.Odds

/-! Order observables for a closed partition sum. The seam uses the unnormalised difference at a finite angle. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset


structure Probe (X : Type) [AddCommGroup X] where
  z : (X → ℝ) →ₗ[ℝ] ℝ
  n : (X → ℝ) →ₗ[ℝ] ℝ
  pos : ∀ {p}, (∀ x, 0 < p x) → 0 < z p
  mono : ∀ {p q}, (∀ x, p x ≤ q x) → z p ≤ z q
  grows : ∀ {p r}, Twin p → Safe r → n p * z (p*r) ≤ z p * n (p*r)

namespace Probe

variable {X T : Type} [AddCommGroup X] [AddCommGroup T] [Fintype X] [Fintype T]

def angle (hx : OddOrder X) (χ : Ch X) : Probe X where
  z :=
    { toFun := totalMass
      map_add' := fun f g => by simp [totalMass,sum_add_distrib]
      map_smul' := fun c f => by simp [totalMass,mul_sum] }
  n :=
    { toFun := fun p => paired p (cs χ)
      map_add' := fun f g => by simp [paired,add_mul,sum_add_distrib]
      map_smul' := fun c f => by simp [paired,mul_sum,mul_assoc] }
  pos := fun h => sum_pos (fun x _ => h x) univ_nonempty
  mono := fun h => sum_le_sum fun x _ => h x
  grows := fun hp hr => compare hx hp hr χ

def testAt (a : T) : (X × T → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun p => sliceSum p a
  map_add' := fun f g => by simp [sliceSum,sum_add_distrib]
  map_smul' := fun c f => by simp [sliceSum,mul_sum]

def defect (hx : OddOrder X) (ht : OddOrder T) (a : T) : Probe (X × T) where
  z := testAt 0
  n := testAt 0 - testAt a
  pos := fun h => sum_pos (fun x _ => h (x,0)) univ_nonempty
  mono := fun h => sum_le_sum fun x _ => h (x,0)
  grows := by
    intro p r hp hr
    change (sliceSum p 0 - sliceSum p a) * sliceSum (p*r) 0 ≤
      sliceSum p 0 * (sliceSum (p*r) 0 - sliceSum (p*r) a)
    rw [sub_mul,mul_sub,sub_le_sub_iff_left,mul_comm (sliceSum p 0) (sliceSum (p*r) a),
      mul_comm (sliceSum p a)]
    exact seam hx ht hp hr a

variable {E : Type} [DecidableEq E] (P : Probe X) (k : E → X → ℝ)

def edgeSet (s : Finset E) (x : X) := ∏ i ∈ s, k i x

def price (s : Finset E) := P.z (edgeSet k s)

def value (s : Finset E) := P.n (edgeSet k s) / price P k s

variable {k}

omit [Fintype X] [DecidableEq E] in
theorem price_pos (hk : ∀ i x, 0 < k i x) (s : Finset E) :
    0 < price P k s := P.pos fun x => prod_pos (fun i _ => hk i x)

omit [Fintype X] [DecidableEq E] in
theorem price_mul (hk : ∀ i x, 0 < k i x) (s : Finset E) :
    price P k s * value P k s = P.n (edgeSet k s) :=
  mul_div_cancel₀ _ (P.price_pos hk s).ne'

omit [Fintype X] [DecidableEq E] in
theorem value_lower (hk : ∀ i x, 0 < k i x) (ht : ∀ i, Twin (k i)) (s : Finset E)
    {w : X → ℝ} (hw : ∃ r, Safe r ∧ w = edgeSet k s * r) :
    P.z w * value P k s ≤ P.n w := by
  obtain ⟨r,hr,rfl⟩ := hw
  have h := P.grows (Twin.prod s (fun i _ => ht i)) hr
  rw [value,← mul_div_assoc,div_le_iff₀ (P.price_pos hk s),mul_comm,mul_comm (P.n (_*_))]
  exact h

theorem value_mono (hk : ∀ i x, 0 < k i x) (ht : ∀ i, Twin (k i))
    (hs : ∀ i, Safe (k i)) : Monotone (value P k) := by
  intro s t h
  apply (mul_le_mul_iff_right₀ (P.price_pos hk t)).mp
  rw [price_mul P hk]
  refine P.value_lower hk ht s ⟨edgeSet k (t \ s),Safe.prod _ (fun i _ => hs i),?_⟩
  funext x
  rw [Pi.mul_apply,edgeSet,edgeSet,edgeSet,mul_comm,prod_sdiff h]

omit [Fintype X] in
theorem price_add (hk : ∀ i x, 0 < k i x) {b : ℝ} (hb : ∀ i x, k i x ≤ b)
    {i : E} {s : Finset E} (h : i ∉ s) :
    price P k (insert i s) ≤ b * price P k s := by
  rw [price,price,← smul_eq_mul,← map_smul]
  exact P.mono fun x => by
    simp only [Pi.smul_apply,smul_eq_mul,edgeSet,prod_insert h]
    exact mul_le_mul_of_nonneg_right (hb i x) (prod_nonneg fun j _ => (hk j x).le)

end Probe

end Phase
end Ohmic
