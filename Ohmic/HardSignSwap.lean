module

public import Ohmic.HardParity

/-! Effect of interchanging two signs in a symmetric interaction. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

def localField (J : V → V → ℝ) (b : V → ℝ) (i : V) := ∑ j, J i j * b j

def quadratic (J : V → V → ℝ) (b : V → ℝ) := ∑ i, b i * localField J b i

theorem dot_field (b g : V → ℝ) :
    ∑ i, b i * localField J g i = weightedEdges J (fun i j => b i * g j) := by
  simp only [weightedEdges,localField,Finset.mul_sum,mul_left_comm (b _) (J _ _)]

theorem polarization (hg : Graph J) (b g : V → ℝ) :
    quadratic J g - quadratic J b =
      ∑ i, (localField J g i + localField J b i)*(g i-b i) := by
  have he : (∑ i, b i * localField J g i) = ∑ i, g i * localField J b i := by
    rw [dot_field,dot_field,← edges_flip hg (fun i j => b i * g j)]
    simp only [mul_comm (b _) (g _)]
  have hh (i : V) : (localField J g i + localField J b i)*(g i-b i) =
      g i*localField J g i - b i*localField J b i +
      (g i*localField J b i - b i*localField J g i) := by ring
  simp only [hh,Finset.sum_add_distrib,Finset.sum_sub_distrib,he,sub_self,add_zero,quadratic]

theorem swap_difference (w b : V → ℝ) (i j : V) :
    (∑ l, w l * (b (Equiv.swap i j l) - b l)) =
      (w i-w j)*(b j-b i) := by
  have he (l) : w l * (b (Equiv.swap i j l)-b l) =
      (if l=i then w i*(b j-b i) else 0) - (if l=j then w j*(b j-b i) else 0) := by
    by_cases hi : l=i
    · subst l
      by_cases h : i=j
      · subst j; simp
      simp [h]
    by_cases hj : l=j
    · subst l
      simp [hi]
      ring
    simp [hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj]
  simp only [he,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

theorem spin_both (x : Basis V n) (i j l : V) :
    spin (both x i j) l = spin x (Equiv.swap i j l) := by
  simp only [spin,N,both_val]

theorem swap_field (x : Basis V n) (i j l : V) :
    localField J (spin (both x i j)) l - localField J (spin x) l =
      (J l i-J l j)*(spin x j-spin x i) := by
  simp only [localField,← Finset.sum_sub_distrib,spin_both,← mul_sub]
  exact swap_difference (J l) _ _ _

theorem swap_energy (hg : Graph J) (x : Basis V n) (i j : V) :
    quadratic J (spin (both x i j)) - quadratic J (spin x) =
      2*(localField J (spin x) i - localField J (spin x) j)*(spin x j-spin x i)
        - 2*J i j*(spin x j-spin x i)^2 := by
  rw [polarization hg]
  simp only [spin_both]
  rw [swap_difference (fun l => localField J (spin (both x i j)) l + localField J (spin x) l)
    (spin x) i j]
  have h1 := swap_field (J:=J) x i j i
  have h2 := swap_field (J:=J) x i j j
  rw [hg.diag] at h1
  rw [hg.diag,hg.sym j i] at h2
  linear_combination (spin x j-spin x i)*h1 - (spin x j-spin x i)*h2

end Ohmic.Fock.Hard
