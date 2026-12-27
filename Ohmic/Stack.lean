module

public import Ohmic.MomentCompare

/-! Realize a family of disjoint square tori inside the graph with the same twisted seam. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock.Dyson

variable {E V I Y : Type} {n k : ℕ}

structure Stack (I : Type) (n : ℕ) (b : E → V × V) (a : E → ℤ) where
  dir : Bool
  vertices : I × Site n ≃ V
  edges : I × Bond n → E
  inj : Function.Injective edges
  ends : ∀ i e, b (edges (i,e)) = (vertices (i,e.1),vertices (i,tip e))
  seam : ∀ i e, a (edges (i,e)) = Planar.crossing n dir e

theorem independent_means (I : Type) [Fintype I] [Fintype Y] (g : Y → ℝ) :
    mean (fun x : I → Y => ∏ i, g (x i)) = (mean g)^Fintype.card I := by
  simp only [mean,← Fintype.prod_sum (fun (_ : I) y => g y),prod_const,card_univ,
    Fintype.card_fun,Nat.cast_pow,inv_pow,mul_pow]

abbrev meshAngles (X : Type) [Fintype X] (k : ℕ) : Fintype (X → Mesh k) := inferInstance

theorem rearrange_means {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]
    (e : X ≃ (I → Y)) {f : X → ℝ} {g : Y → ℝ} (h : ∀ x, f x = ∏ i, g (e x i)) :
    mean f = (mean g)^Fintype.card I := by
  rw [← independent_means I g]
  exact (congrArg mean (funext h)).trans (Cube.mean_equiv e (fun y => ∏ i, g (y i))).symm

theorem dip_two [Fintype V] [DecidableEq V] (x y : V) (θ : V × Bool → Mesh k) :
    harmonic k (duo (dip x y)) θ =
      Phase.root k (∑ s : Bool, (θ (x,s) - θ (y,s))) := by
  rw [harmonic_apply,Fintype.sum_prod_type_right]
  simp [duo,dip,sub_smul,ite_smul,sum_sub_distrib]

def sheet (s : Scale) (n : ℕ) (d : Bool) (k : ℕ) :=
  cutAction s.w (fun e => duo (planeA n e)) (Planar.crossing n d) k

namespace Stack

variable {b : E → V × V} {a : E → ℤ} (S : Stack I n b a)

def arrange (k : ℕ) :
    (V × Bool → Mesh k) ≃ (I → Site n × Bool → Mesh k) where
  toFun θ i x := θ (S.vertices (i,x.1),x.2)
  invFun g x := g (S.vertices.symm x.1).1 ((S.vertices.symm x.1).2,x.2)
  left_inv θ := by
    funext x
    simp
  right_inv g := by
    funext i x
    simp

variable [Fintype V] [DecidableEq V] [Fintype I]

def action (s : Scale) (k : ℕ) :=
  cutAction s.w (fun e => duo (flowCharge b (S.edges e))) (fun e => a (S.edges e)) k

theorem action_eq (s : Scale) (θ : V × Bool → Mesh k) (u : Mesh k) :
    S.action s k (θ,u) = ∏ i, sheet s n S.dir k (S.arrange k θ i,u) := by
  rw [action,cutAction,Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => prod_congr rfl fun e _ => ?_
  simp only [bond,cs,AddChar.zpow_apply,withCut_at,flowCharge,
    S.ends,S.seam,planeA,Planar.steps,dip_two]
  rfl

theorem stacked_point (s : Scale) (u : Mesh k) :
    point (S.action s k) u = (point (sheet s n S.dir k) u)^Fintype.card I := by
  unfold point
  exact @rearrange_means _ _ _ _ (meshAngles (V × Bool) k) (meshAngles (Site n × Bool) k) (S.arrange k)
    (fun θ => S.action s k (θ,u)) (fun g => sheet s n S.dir k (g,u))
    (fun θ => S.action_eq s θ u)

end Stack

end Clock.Dyson

end Phase
end Ohmic
