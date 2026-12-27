module

public import Ohmic.SystemForm
public import Ohmic.MinSectors

/-! Remove the zero-overlap requirement, including overfilled subsystems. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Net

open Classical

open Split
variable {V C X : Type} [Fintype V] [Fintype C] {T : Net V C} {K M p t U u : ℝ}

theorem translate_sharp {N H G : Ker X} {e f z : ℝ}
    (h : Sharp N H e) (g : Sharp N G f)
    (hz : ∀ x y, H x y = G x y + z*N x y) : e = f+z := by
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    apply g.lower
    convert h.bound using 1
    funext x y
    rw [hz]
    ring
  apply h.lower
  convert g.bound using 1
  funext x y
  rw [hz]
  ring

def excess (T : Net V C) (b : ℝ) : Net V C := { T with D := fun i => T.D i - b }

theorem excess_regular (hr : T.Regular K) {b : ℝ} (hb : ∀ i, b ≤ T.D i) :
    (T.excess b).Regular K :=
  ⟨hr.nn,hr.sym,hr.rows,hr.edge,fun i => sub_nonneg.mpr (hb i)⟩

variable [MeasurableSpace V] [MeasurableSingletonClass V] [Nonempty C]

theorem excess_identity (hr : T.Regular K) {b : ℝ} (hb : ∀ i, b ≤ T.D i)
    (hp : 1 < p) (ht : 0 < t) (hu : 0 ≤ u) :
    T.bottom p t (u*A p t)/A p t - T.effectiveEdge u =
      (T.excess b).bottom p t (u*A p t)/A p t - (T.excess b).effectiveEdge u := by
  have hr' := excess_regular hr hb
  have hA := A_pos hp ht
  have hU := mul_nonneg hu hA.le
  have hm := translate_sharp (z:=u*A p t*b)
    (sharp_micro hr p ht.le hU) (sharp_micro hr' p ht.le hU) (by
      rintro ⟨i,f⟩ ⟨j,g⟩
      by_cases h : i = j
      · subst j; simp [normK,microK,excess]; ring
      simp [normK,microK,excess,h])
  have hs := translate_sharp (z:=u*b) (sharp_scalar hr hu) (sharp_scalar hr' hu) (by
    intro i j
    have hn (k) : (T.excess b).neutral k i j = T.neutral k i j := rfl
    by_cases h : i = j
    · simp only [scalarK,hn,point,ite_eq_left h]; simp only [excess]; ring
    simp only [scalarK,hn,point,ite_eq_right h,mul_zero,add_zero])
  rw [hm,hs]
  field_simp
  ring

theorem uniform_all {η : ℝ} (hp : 1 < p) (hu : 0 ≤ u)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hη : 1 ≤ η) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (V C : Type) [Fintype V] [Fintype C]
      [MeasurableSpace V] [MeasurableSingletonClass V] [Nonempty C] (T : Net V C),
      T.Regular K → T.Compatible η → (∀ j, T.D j ≤ M) →
      |T.bottom p t (u*A p t)/A p t - T.effectiveEdge u| ≤ modulus p K M η u t := by
  filter_upwards [uniform hp hu hK hM hη,self_mem_nhdsWithin] with t he ht
  intro V C _ _ _ _ _ T hr hc hm
  obtain ⟨i,-,hi⟩ := Finset.exists_min_image Finset.univ T.D Finset.univ_nonempty
  have hb (j) := hi j (Finset.mem_univ _)
  rw [excess_identity hr hb hp (mem_Ioi.mp ht) hu]
  exact he _ _ _ (excess_regular hr hb) hc
    (fun j => sub_le_self _ (hr.cost i) |>.trans (hm j)) ⟨i,sub_self _⟩

end Ohmic.Fock.Net
