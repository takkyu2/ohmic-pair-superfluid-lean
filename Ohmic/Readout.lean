module

public import Ohmic.Scale

/-! Mesh-free consequences of the layer decomposition on the actual current law. -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset


variable {E V I A : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I]

def meshDipole (u : I → ℤ) (k : ℕ) :=
  Probe.dipole ((odd_mesh k).pi I) (harmonic k u)

def meshCut (I : Type) [Fintype I] (k : ℕ) :=
  Probe.cut ((odd_mesh k).pi I) (odd_mesh k)

def sourceMass (w : A → ℝ) (D : A → I → ℤ) (u : I → ℤ) :=
  (atCharge w D u + atCharge w D (-u))/2

theorem choose_closed {w : A → ℝ} {D : A → I → ℤ}
    {p : (k : ℕ) → (I → Mesh k) → ℝ} (h : Weight w)
    (he : ∀ k, Expansion (p k) w (fun a => harmonic k (D a))) :
    Tendsto (fun k => mean (p k)) atTop (𝓝 (closedMass w D)) := by
  simpa [closedMass,cs,atCharge,AddChar.map_zero_eq_one,← two_mul] using mesh_pair h he 0

namespace Scale

variable (s : Scale)
  {p : A → ℝ} {D : A → I → ℤ} {H : E → Finset V}

theorem read_source (hz : ∀ v, (Thin.incident H v).card ≤ 6) (hc : ∀ i, (H i).card ≤ 2)
    (A₀ : E → I → ℤ) (u : I → ℤ) (hp : Weight p) {f : (k : ℕ) → (I → Mesh k) → ℝ}
    (he : ∀ k, Expansion (f k) p (fun a => harmonic k (D a)))
    (hl : ∀ k, s.Layers H (fun e => harmonic k (A₀ e)) (meshDipole u k) (f k)) :
    closedMass p D * corr s.w A₀ u ≤ partition s.w A₀ * sourceMass p D u := by
  refine le_of_tendsto_of_tendsto ((choose_closed hp he).mul (spatial_pair s.wt s.sym A₀ u))
    ((spatial_sum s.wt s.sym A₀).mul (mesh_pair hp he u)) (.of_forall fun k => ?_)
  exact s.layers hz hc (hl k)

omit [DecidableEq I] in
theorem read_winding (hz : ∀ v, (Thin.incident H v).card ≤ 6) (hc : ∀ i, (H i).card ≤ 2)
    (A₀ : E → I → ℤ) (a : E → ℤ) (m : A → ℤ) (hp : Weight p)
    {f : (k : ℕ) → Extended I k → ℝ}
    (he : ∀ k, Expansion (f k) p (fun j => withCut k (D j) (m j)))
    (hl : ∀ k, s.Layers H (fun i => withCut k (A₀ i) (2*a i)) (meshCut I k) (f k)) :
    closedMass p D * Planar.wound s.w A₀ a ≤ partition s.w A₀ * nonzeroMass p D m := by
  refine le_of_tendsto_of_tendsto ((choose_zero hp he).mul (cut_paid s.wt s.sym A₀ a))
    ((cut_mass s.wt s.sym A₀ a).mul (choose_nonzero hp he)) (.of_forall fun k => ?_)
  exact s.layers hz hc (hl k)

end Scale

def duo (q : V → ℤ) (x : V × Bool) := q x.1

omit [DecidableEq V] [Fintype V] in
theorem duo_eq {q : V → ℤ} : duo q = 0 ↔ q = 0 :=
  ⟨fun h => funext fun x => congrFun h (x,false),fun h => by rw [h]; rfl⟩

omit [DecidableEq V] [Fintype V] [DecidableEq E] in
theorem duo_net (a : E → V → ℤ) (j : E → ℤ) :
    net (fun e => duo (a e)) j = duo (net a j) := rfl

omit [DecidableEq V] [Fintype V] [DecidableEq E] in
theorem duo_source (w : ℤ → ℝ) (a : E → V → ℤ) (u : V → ℤ) :
    corr w (fun e => duo (a e)) (duo u) = corr w a u := by
  have he (j) (v : V → ℤ) :
      (net (fun e => duo (a e)) j + duo v = 0) ↔ net a j + v = 0 :=
    duo_eq (q:=net a j+v)
  simp only [corr,atCharge,show -duo u = duo (-u) from rfl,he]

omit [DecidableEq V] [Fintype V] [DecidableEq E] in
theorem duo_partition (w : ℤ → ℝ) (a : E → V → ℤ) :
    partition w (fun e => duo (a e)) = partition w a := by
  simp only [partition,atCharge,add_zero,duo_net,duo_eq]

omit [DecidableEq V] [Fintype V] [DecidableEq E] in
theorem duo_winding (w : ℤ → ℝ) (a : E → V → ℤ) (m : E → ℤ) :
    Planar.wound w (fun e => duo (a e)) m = Planar.wound w a m := by
  simp only [Planar.wound,duo_net,duo_eq]

end Phase
end Ohmic
