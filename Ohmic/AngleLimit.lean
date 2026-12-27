module

public import Ohmic.Characteristic

/-! Uniform comparison on every sufficiently fine fixed spatial mesh after the time continuum limit. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {E V X : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    [AddCommGroup X] [Fintype X]
    {H : E → Finset V} {A : E → V → ℤ} {m : Matter} {c : Scheme m} {q : ℝ}

omit [AddCommGroup X] in
theorem linear_tendsto {f : ℕ → X → ℝ} {g : X → ℝ}
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (L : (X → ℝ) →ₗ[ℝ] ℝ) :
    Tendsto (fun n => L (f n)) atTop (𝓝 (L g)) := by
  have e (a : X → ℝ) : L a = ∑ x, a x * L (fun y => if x = y then 1 else 0) := by
    have he : a = ∑ x, a x • (fun y => if x = y then (1:ℝ) else 0) := by
      ext y
      simp [mul_ite]
    calc
      L a = L (∑ x, a x • (fun y => if x = y then (1:ℝ) else 0)) := congrArg L he
      _ = _ := by simp
  simp only [e (f _),e g]
  exact tendsto_finsetSum _ fun x _ => (h x).mul_const _

theorem compare_angles (hc : c.works q) (hw : Wires H A) {k : ℕ}
    (ht : ∀ᶠ n in atTop, c.Fine k n) (ξ ζ : E → Ch X)
    (hx : ∀ x : X, (↑(2*k+1:ℕ):ℤ) • x = 0) (P : Probe X) :
    P.z (characteristic H A m ξ ζ) * P.n (fun x => ∏ e, bond c.s.w (ξ e * ζ e) x) ≤
      P.z (fun x => ∏ e, bond c.s.w (ξ e * ζ e) x) * P.n (characteristic H A m ξ ζ) := by
  have he := angle_converges H A hc.proper ξ ζ
  refine le_of_tendsto_of_tendsto ((linear_tendsto he P.z).mul_const _)
    ((linear_tendsto he P.n).const_mul _) ?_
  filter_upwards [(tendsto_add_atTop_nat 1).eventually ht] with n hn
  exact c.s.layers hw.degree (fun e => (hw.ends e).le) (hn.layers hw ξ ζ hx P)

theorem mesh_exponent (k : ℕ) (x : Mesh k) : (↑(2*k+1:ℕ):ℤ) • x = 0 := by
  rw [zsmul_eq_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul]

theorem plain_exponent {I : Type} (k : ℕ) (x : I → Mesh k) :
    (↑(2*k+1:ℕ):ℤ) • x = 0 := funext fun _ => mesh_exponent k _

theorem cut_exponent {I : Type} (k : ℕ) (x : Extended I k) :
    (↑(2*k+1:ℕ):ℤ) • x = 0 := Prod.ext (plain_exponent k _) (mesh_exponent k _)

end Clock.Dyson

end Phase
end Ohmic
