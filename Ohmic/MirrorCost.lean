module

public import Ohmic.MirrorExpand
public import Ohmic.MirrorContinuum
public import Ohmic.MirrorCross

/-! Local subtraction and the mesh-independent lower bound for a prescribed diagonal. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Ohmic.Mirror

open Classical

open Finset Ohmic.Fock

open Ohmic.Slice

variable {V : Type} {M k n : ℕ} (s : Bool) (ρ : V → Measure ℝ) {β : ℝ} (u : ℝ)

def together (v : V) (c : Color V M) : ℝ :=
  c.elim 0 fun p => (p.1 v).val * ((p.2 v).val:ℝ)

def source (v : V) (c : Color V M) : ℝ :=
  c.elim 0 fun p => ((p.1 v).val:ℝ) + (if s then (1:ℝ) else -1) * (p.2 v).val

variable [Fintype V]

def level (c : Color V M) : ℝ :=
  u * ∑ v, together v c + ∑ v, (ρ v).real Set.univ * (source s v c)^2

def debit (β : ℝ) (n : ℕ) (c : Color V M) : ℝ :=
  -(β * level s ρ u c / n)

def mass (β : ℝ) (w : Word (Color V M) n) :=
  weight (interaction ρ β n) (source s) (debit s ρ u β n) w

variable (D E : Data V M)

def slice (β : ℝ) (n : ℕ) (m : Duo V M) :=
  diagonal (marker D E n) (interaction ρ β n) (source s) (debit s ρ u β n) n m

def base (β : ℝ) (m : Duo V M) :=
  Real.exp (-(β * level s ρ u (some m) + D.β * D.U m.1 + E.β * E.U m.2))

theorem base_eq (β : ℝ) (n : ℕ) (hn : 0 < n) (m : Duo V M) :
    base s ρ u D E β m = (Real.exp (debit s ρ u β n (some m)) *
      (marker D E n (some m) m m).re)^n := by
  rw [base,marker_diag,ite_eq_left rfl]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    debit,← Real.exp_add,← Real.exp_nat_mul]
  congr 1
  have h : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

variable [∀ v, IsFiniteMeasure (ρ v)]

theorem slice_lower (hd : herm D) (he : herm E) (hβ : 0 ≤ β) (q : ℕ) (m : Duo V M) :
    base s ρ u D E β m ≤ slice s ρ u D E β (2^q) m := by
  rw [base_eq s ρ u D E β (2^q) (by positivity)]
  exact lower _ _ _ _ (marker_herm D E hd he _) (good ρ hβ _) m (some m)
    (fun c => marker_nn D E _ c m) q le_rfl

end Ohmic.Mirror
