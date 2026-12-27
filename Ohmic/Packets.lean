module

public import Ohmic.Bounded
public import Mathlib.Analysis.Matrix.Order

/-! Algebraic packets of coherent vectors and bilinear extensions. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic

namespace Fock

open Classical

abbrev Vec (X : Type) := X →₀ ℝ
abbrev Ker (X : Type) := X → X → ℝ

variable {X Y Z : Type}

def ket (x : X) : Vec X := Finsupp.single x 1

def lin (v : Vec X) (f : X → ℝ) : ℝ := Finsupp.linearCombination ℝ f v

def send (f : X → Y) (a : X → ℝ) : Vec X →ₗ[ℝ] Vec Y :=
  Finsupp.linearCombination ℝ fun x => a x • ket (f x)

def br (K : X → Y → ℝ) (v : Vec X) (w : Vec Y) : ℝ :=
  lin v fun x => lin w (K x)

theorem packet_induction {P : Vec X → Prop}
    (zero : P 0) (add : ∀ u v, P u → P v → P (u+v)) (atom : ∀ (c : ℝ) (x : X), P (c • ket x))
    (v : Vec X) : P v := by
  induction v using Finsupp.induction_linear with
  | zero => exact zero
  | add u v a b => exact add u v a b
  | single x c => simpa [ket, ← Finsupp.single_smul] using atom c x

theorem lin_sum (v : Vec X) (f : X → ℝ) : lin v f = ∑ x ∈ v.support, v x * f x := by
  simp [lin, Finsupp.linearCombination_apply,Finsupp.sum]

@[simp] theorem lin_atom (x : X) (f : X → ℝ) : lin (ket x) f = f x := by
  simp [lin, ket]

@[simp] theorem send_atom (f : X → Y) (a : X → ℝ) (x : X) :
    send f a (ket x) = a x • ket (f x) := by
  simp [send, ket]

@[simp] theorem lin_zero (f : X → ℝ) : lin 0 f = 0 := by simp [lin]

@[simp] theorem lin_zero' (v : Vec X) : lin v (fun _ => 0) = 0 := by simp [lin_sum]

@[simp] theorem lin_add (v w : Vec X) (f : X → ℝ) : lin (v+w) f = lin v f + lin w f := by
  simp [lin]

@[simp] theorem lin_add' (v : Vec X) (f g : X → ℝ) :
    lin v (fun x => f x + g x) = lin v f + lin v g := by
  simp [lin_sum,mul_add,Finset.sum_add_distrib]

@[simp] theorem lin_sub (v w : Vec X) (f : X → ℝ) : lin (v-w) f = lin v f - lin w f := by
  simp [lin]

@[simp] theorem lin_sub' (v : Vec X) (f g : X → ℝ) :
    lin v (fun x => f x - g x) = lin v f - lin v g := by
  simp [lin_sum,mul_sub,Finset.sum_sub_distrib]

@[simp] theorem lin_smul (a : ℝ) (v : Vec X) (f : X → ℝ) : lin (a • v) f = a * lin v f := by
  simp [lin]

theorem lin_mul (v : Vec X) (a : ℝ) (f : X → ℝ) :
    lin v (fun x => a * f x) = a * lin v f := by
  simp [lin_sum,Finset.mul_sum,mul_left_comm a]

theorem lin_mul' (v : Vec X) (a : ℝ) (f : X → ℝ) :
    lin v (fun x => f x * a) = lin v f * a := by
  simp [lin_sum,Finset.sum_mul,mul_assoc]

theorem lin_finset {ι : Type} (s : Finset ι) (v : Vec X) (f : ι → X → ℝ) :
    lin v (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, lin v (f i) := by
  simp only [lin_sum,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem lin_send (f : X → Y) (a : X → ℝ) (v : Vec X) (b : Y → ℝ) :
    lin (send f a v) b = lin v (fun x => a x * b (f x)) := by
  induction v using packet_induction <;> simp_all

variable (K : X → Y → ℝ)

@[simp] theorem br_kk (x : X) (y : Y) : br K (ket x) (ket y) = K x y := by simp [br]

@[simp] theorem br_zero (v : Vec X) : br K v 0 = 0 := by simp [br]
@[simp] theorem br_zero' (v : Vec Y) : br K 0 v = 0 := by simp [br]

@[simp] theorem br_add (v w : Vec X) (u : Vec Y) :
    br K (v+w) u = br K v u + br K w u := by simp [br]

@[simp] theorem br_add' (u : Vec X) (v w : Vec Y) :
    br K u (v+w) = br K u v + br K u w := by simp [br]

@[simp] theorem br_sub (v w : Vec X) (u : Vec Y) :
    br K (v-w) u = br K v u - br K w u := by simp [br]

@[simp] theorem br_sub' (u : Vec X) (v w : Vec Y) :
    br K u (v-w) = br K u v - br K u w := by simp [br]

@[simp] theorem br_smul (a : ℝ) (v : Vec X) (w : Vec Y) :
    br K (a • v) w = a * br K v w := by simp [br]

@[simp] theorem br_smul' (a : ℝ) (v : Vec X) (w : Vec Y) :
    br K v (a • w) = a * br K v w := by simp [br,lin_mul]

theorem br_sum {ι : Type} (s : Finset ι) (v : ι → Vec X) (w : Vec Y) :
    br K (∑ i ∈ s, v i) w = ∑ i ∈ s, br K (v i) w := by
  simp [br,lin,map_sum]

theorem br_sum' {ι : Type} (s : Finset ι) (v : Vec X) (w : ι → Vec Y) :
    br K v (∑ i ∈ s, w i) = ∑ i ∈ s, br K v (w i) := by
  unfold br
  simp only [show ∀ f, lin (∑ i ∈ s, w i) f = ∑ i ∈ s, lin (w i) f by simp [lin,map_sum]]
  exact lin_finset s v (fun i x => lin (w i) (K x))

theorem br_plus (L : X → Y → ℝ) (v : Vec X) (w : Vec Y) :
    br (fun x y => K x y + L x y) v w = br K v w + br L v w := by simp [br]

theorem br_minus (L : X → Y → ℝ) (v : Vec X) (w : Vec Y) :
    br (fun x y => K x y - L x y) v w = br K v w - br L v w := by simp [br]

theorem br_mul (a : ℝ) (v : Vec X) (w : Vec Y) :
    br (fun x y => a * K x y) v w = a * br K v w := by simp [br,lin_mul]

theorem br_send (f : Z → X) (a : Z → ℝ) (v : Vec Z) (w : Vec Y) :
    br K (send f a v) w = br (fun x y => a x * K (f x) y) v w := by
  simp [br,lin_send,lin_mul]

theorem br_send' (f : Z → Y) (a : Z → ℝ) (v : Vec X) (w : Vec Z) :
    br K v (send f a w) = br (fun x y => a y * K x (f y)) v w := by simp [br,lin_send]

theorem br_flip (v : Vec X) (w : Vec Y) :
    br K v w = br (fun y x => K x y) w v := by
  simp only [br,lin_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem br_swap {A : Ker X} (ha : ∀ x y, A x y = A y x) (v w : Vec X) :
    br A v w = br A w v := by
  rw [br_flip]
  exact congrArg (fun K => br K w v) (funext fun x => funext fun y => ha y x)

theorem br_expand (v : Vec X) (w : Vec Y) :
    br K v w = ∑ x ∈ v.support, ∑ y ∈ w.support, v x * (w y * K x y) := by
  simp only [br,lin_sum,Finset.mul_sum]


end Fock
end Ohmic
