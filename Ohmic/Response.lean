module

public import Ohmic.Recipe

/-! Exact (untruncated) active-bond transform on every specified finite angle mesh. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

open Bessel

variable {X : Type} [AddCommGroup X] [Fintype X] {k b n : ℕ}

def readsResidues (k : ℕ) (χ : Ch X) := ∀ j : ℤ, χ ^ residue k j = χ ^ j

omit [Fintype X] in
theorem readsResidues.inv {χ : Ch X} (h : readsResidues k χ) : readsResidues k χ⁻¹ := by
  intro j
  simp only [inv_zpow,h j]

omit [Fintype X] in
theorem reads_of_mesh (hm : ∀ x : X, (↑(2*k+1:ℕ):ℤ) • x = 0) (χ : Ch X) :
    readsResidues k χ := by
  intro j
  have he : ((↑(2*k+1:ℕ):ℤ) ∣ residue k j - j) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    rw [Int.cast_sub,residue_mod,sub_self]
  obtain ⟨u,hu⟩ := he
  apply AddChar.ext
  intro x
  simp only [AddChar.zpow_apply,← AddChar.map_zsmul_eq_zpow]
  refine congrArg (χ ·) (sub_eq_zero.mp ?_)
  rw [← sub_smul,hu,mul_smul,hm]

theorem sum_pull {A : Type} [Fintype A] {w : A → ℝ} {q : ℤ → ℝ} {u : A → ℤ}
    (h : Push w u q) (f : ℤ → ℂ) :
    ∑ i, (w i:ℂ) * f (u i) = ∑' j, (q j:ℂ) * f j := by
  have he := (hasSum_fintype (fun i => (w i:ℂ)*f (u i))).tsum_fiberwise u
  refine he.tsum_eq.symm.trans ?_
  apply tsum_congr
  intro j
  rw [_root_.tsum_subtype (f:=fun i => (w i:ℂ)*f (u i)),← (h j).tsum_eq,
    Complex.ofReal_tsum,← tsum_mul_right]
  exact tsum_congr fun i => by by_cases hi : u i = j <;> simp [Set.indicator,bit,hi]

namespace Recipe

def total (p : Recipe) := ∑' i, core p.t p.r i

def response (p : Recipe) (χ : Ch X) (x : X) :=
  (p.total)⁻¹ * bond (core p.t p.r) χ x

variable {p : Recipe} (h : p.Valid b n)
include h

theorem Valid.total_pos : 0 < p.total :=
  lt_of_lt_of_le (core_pos h.temp h.chain 0)
    ((core_weight h.temp h.chain).sum.le_tsum _ fun _ _ => (core_pos h.temp h.chain _).le)

theorem Valid.charge (χ : Ch X) (hr : readsResidues p.k χ) (x : X) :
    ∑ y : Tape b n, ↑(bare b p.J y * p.amplitude b y ^ 2) * (χ ^ flux true y) x =
      ↑(p.L * bond (core p.t p.r) χ x) := by
  have he := (bond_expansion (core_weight h.temp h.chain)
    (fun j => by simp [core,B,Bessel.even] : Mirror (core p.t p.r)) χ).push
      (wrapped_push h.temp h.chain p.k) (ψ:=fun j => χ ^ j) (fun j => (hr j).symm)
  rw [sum_pull h.pushforward (fun j => (χ ^ j) x),Complex.ofReal_mul,← (he x).tsum_eq,← tsum_mul_left]
  exact tsum_congr fun i => by simp [target,mul_assoc]

theorem Valid.mass :
    ∑ y : Tape b n, bare b p.J y * p.amplitude b y ^ 2 = p.L * p.total := by
  have h₁ := h.pushforward
  have h₂ := (wrapped_push h.temp h.chain p.k)
  have hh := shift_series (core_weight h.temp h.chain).sum.hasSum h₂
  have hm := shift_series (hasSum_fintype _) h₁
  exact hm.unique (hh.mul_left _)

theorem Valid.response_eq (χ : Ch X) (hr : readsResidues p.k χ) (x : X) :
    ∑ y : Tape b n, ↑(bare b p.J y * p.amplitude b y ^ 2) * (χ ^ flux true y) x =
      (p.response χ x:ℂ) * ↑(∑ y : Tape b n, bare b p.J y * p.amplitude b y ^ 2) := by
  rw [h.charge χ hr x,h.mass,← Complex.ofReal_mul]
  have := h.total_pos
  unfold response
  congr 1
  field_simp

end Recipe

end Clock

end Phase
end Ohmic
