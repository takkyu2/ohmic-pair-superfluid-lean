module

public import Ohmic.AngleLimit

/-! Separation of the two conservation laws and addition of the physical twists. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {E V : Type} [Fintype E] [Fintype V]

def one (s : Bool) (v : V → ℤ) (i : V × Bool) : ℤ := if i.2 = s then v i.1 else 0

omit [Fintype V] in
theorem two_one (v : V → ℤ) : one true v + one false v = duo v := by
  ext ⟨i,s⟩
  cases s <;> simp [one,duo]

def primary (A : E → V → ℤ) (s : Bool) (e : E) := one s (A e)

omit [Fintype V] in
theorem net_pair (A : E → V → ℤ) (z : Current E) :
    net (primary A true) (fun e => z e true) +
      net (primary A false) (fun e => z e false) = balance A z := by
  ext ⟨v,s⟩
  cases s <;> simp [primary,one,balance,divergence,net]

def species (A : E → V → ℤ) (k : ℕ) (s : Bool) (e : E) :=
  harmonic k (primary A s e)

omit [Fintype E] in
theorem species_pair (A : E → V → ℤ) (k : ℕ) (e : E) :
    species A k true e * species A k false e = harmonic k (duo (A e)) := by
  rw [species,species,harmonic_mul,primary,primary,two_one]

theorem phase_pair (A : E → V → ℤ) (k : ℕ) (z : Current E) :
    phase (species A k true) (species A k false) z = harmonic k (balance A z) := by
  simp only [phase,species,prod_mul_distrib]
  rw [total_phase (primary A true) (fun e => z e true),
    total_phase (primary A false) (fun e => z e false),harmonic_mul,net_pair]

def together (a : E → ℤ) (z : Current E) :=
  tally a (fun e => z e true) + tally a (fun e => z e false)

def opposite (a : E → ℤ) (z : Current E) :=
  tally a (fun e => z e true) - tally a (fun e => z e false)

theorem withCut_mul {I : Type} [Fintype I] (k : ℕ) (u v : I → ℤ) (a b : ℤ) :
    withCut k u a * withCut k v b = withCut k (u+v) (a+b) := by
  apply AddChar.ext
  rintro ⟨θ,t⟩
  rw [mul_apply,withCut_at,withCut_at,withCut_at,← harmonic_mul,zpow_add,mul_apply,mul_apply]
  ring

theorem cut_plain (A : E → V → ℤ) (a z : E → ℤ) (k : ℕ) :
    (∏ e, withCut k (A e) (a e) ^ z e) = withCut k (net A z) (tally a z) := by
  apply AddChar.ext
  rintro ⟨θ,c⟩
  have h : tally a z = ∑ i, a i*z i :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [withCut_at,← total_phase,h]
  simp only [_root_.prod_apply,AddChar.zpow_apply,withCut_at,mul_zpow,prod_mul_distrib,← zpow_mul]
  congr 1
  simp only [← AddChar.map_zsmul_eq_zpow,Finset.sum_smul,root_sum]

def threaded (A : E → V → ℤ) (a : E → ℤ) (k : ℕ) (s : Bool) (e : E) :=
  withCut k (primary A s e) (a e)

omit [Fintype E] in
theorem threaded_pair (A : E → V → ℤ) (a : E → ℤ) (k : ℕ) (e : E) :
    threaded A a k true e * threaded A a k false e = withCut k (duo (A e)) (2*a e) := by
  rw [threaded,threaded,withCut_mul,primary,primary,two_one,two_mul (a e)]

theorem phase_cut (A : E → V → ℤ) (a : E → ℤ) (k : ℕ) (z : Current E) :
    phase (threaded A a k true) (threaded A a k false) z =
      withCut k (balance A z) (together a z) := by
  simp only [phase,threaded,prod_mul_distrib]
  rw [cut_plain (primary A true) a (fun e => z e true),
    cut_plain (primary A false) a (fun e => z e false),withCut_mul,net_pair]
  rfl

end Clock.Dyson

end Phase
end Ohmic
