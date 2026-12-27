module

public import Ohmic.HardFlat

/-! A variational bound for every positive u below four, and transfer of arbitrary slope estimates. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

variable {p t u w ε δ d : ℝ} {k L : ℕ}

def quarter (L : ℕ) := L^2/4

theorem sized [NeZero L] (h : Even L) :
    Fintype.card (Square L) = 4*quarter L := by
  simp only [Square,Fintype.card_prod,ZMod.card,quarter,← sq]
  obtain ⟨a,rfl⟩ := h
  rw [show (a+a)^2 = 4*a^2 by ring,Nat.mul_div_cancel_left _ (by decide)]

theorem flat_quarter (h : Lattice J 4) (hv : Fintype.card V = 4*k) (hk : 0 < k)
    (hu : 0 ≤ u) : (model J (equal k)).effectiveEdge u ≤ (u-12)*k := by
  have hg : Graph J := ⟨h.bin,h.sym,h.diag⟩
  let f : Basis V (equal k) → ℝ := flat
  have hf : 0 < scalarNorm f := flat_pos (by omega)
  have hm := effective_le (graph_reg hg (equal k)) hu f
  have he := flat_value (equal k) h
  rw [hv] at he
  simp only [equal,Nat.cast_mul,Nat.cast_ofNat] at he
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hx : 12*k*scalarNorm f ≤ (model J (equal k)).scalarHop f := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*(k:ℝ)-1 by linarith)
    change (4*(k:ℝ)-1)*(model J (equal k)).scalarHop f =
      4*4*(4*(k:ℝ)-k)*k*scalarNorm f at he
    linarith only [he,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hf.le]
  have hc : (model J (equal k)).scalarCost f = (k:ℝ)*scalarNorm f :=
    flat_pure.cost J
  rw [effective,hc] at hm
  exact le_of_mul_le_mul_right (by linarith only [hm,hx]) hf

theorem row_eight [Nonempty (Basis V (equal k))] (h : Lattice J 4) :
    -8*(k:ℝ) ≤ (model J (equal k)).effectiveEdge 8 := by
  apply edge_ge
  intro f
  have hm := rows_bound (show Graph J from ⟨h.bin,h.sym,h.diag⟩) (fun i => (h.row i).le) f
  rw [effective]
  simp only [pop,equal] at hm ⊢
  linarith only [hm]

variable [MeasurableSpace V] [MeasurableSingletonClass V]

def Near (J : V → V → ℝ) (t u δ : ℝ) (v : Basis V n → Packet V p) :=
  0 < size v ∧ (model J n).energy t (u*A p t) v ≤
    ((model J n).bottom p t (u*A p t) + A p t*δ*Fintype.card V) * size v

def fraction (J : V → V → ℝ) (v : Basis V (equal k) → Packet V p) :=
  (model J (equal k)).penalty v / (k*size v)

omit [MeasurableSingletonClass V] in
theorem fraction_le {v : Basis V (equal k) → Packet V p} (hk : 0 < k)
    (hv : 0 < size v) : fraction J v ≤ 1 := by
  rw [fraction,div_le_one (by positivity),size,Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_right (pair_bounds x).2 ((psd_inner _).nn _)

def Slope (J : V → V → ℝ) (k : ℕ) (u w d : ℝ) :=
  (w-u)*d*k ≤ (model J (equal k)).effectiveEdge w - (model J (equal k)).effectiveEdge u

theorem slope_to_fraction (hg : Graph J) (hp : 1 < p) (ht : 0 < t)
    (hw : 0 ≤ w) (hk : 0 < k) (hV : Fintype.card V = 4*k)
    (ha : Accurate J (equal k) p t u δ) (hb : Accurate J (equal k) p t w δ)
    (h : Slope J k u w d) {v : Basis V (equal k) → Packet V p} (hv : Near J t u δ v) :
    (w-u)*d - 12*δ ≤ (w-u) * fraction J v := by
  have hA := A_pos hp ht
  have hz := (model J (equal k)).bottom_le
    ((graph_reg hg _).bounded p ht.le (mul_nonneg hw hA.le)) hv.1
  have hx := hv.2
  have hy := (abs_le.mp ha).2
  have hc := (abs_le.mp hb).1
  rw [hV] at hy hc hx
  simp only [Nat.cast_mul,Nat.cast_ofNat] at hy hc hx
  rw [energy] at hz hx
  unfold Slope at h
  have hn := hv.1
  rw [fraction,← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hA
  linarith only [hx,hz,mul_le_mul_of_nonneg_right hy hn.le,mul_le_mul_of_nonneg_right hc hn.le,
    mul_le_mul_of_nonneg_left h (mul_nonneg hA.le hn.le)]

def ContactBound (p t u δ a : ℝ) :=
  ∀ (L : ℕ) [NeZero L], 4 ≤ L → Even L →
    ∀ v : Basis (Square L) (equal (quarter L)) → Packet (Square L) p,
      Near (square L) t u δ v → a < fraction (square L) v ∧ fraction (square L) v ≤ 1

theorem quarter_positive [NeZero L] (_hL : 4 ≤ L) (he : Even L) : 0 < quarter L := by
  have hx := sized (L:=L) he
  have hy := Fintype.card_pos (α:=Square L)
  omega

theorem transfer (hp : 1 < p) (hu : 0 ≤ u) (hs : u < w) (he : 0 < ε)
    (h : ∀ (L : ℕ) [NeZero L], 4 ≤ L → Even L → Slope (square L) (quarter L) u w d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ContactBound p t u δ (d-ε) := by
  let δ := (w-u)*ε/24
  have hδ : 0 < δ := by unfold δ; exact div_pos (mul_pos (sub_pos.mpr hs) he) (by norm_num)
  have hw := hu.trans hs.le
  refine ⟨δ,hδ,?_⟩
  filter_upwards [self_mem_nhdsWithin,volume_uniform hp hu hδ,volume_uniform hp hw hδ]
    with t ht ha hb L _ hL he' v hv
  have hv' := sized (L:=L) he'
  have h3 : 3 ≤ L := by omega
  have g := square_regular h3
  have hk := quarter_positive hL he'
  have : Nonempty (Basis (Square L) (equal (quarter L))) := exists_basis (by
    intro s; unfold equal; omega)
  have hx := slope_to_fraction ⟨g.bin,g.sym,g.diag⟩ hp (mem_Ioi.mp ht) hw hk hv'
    (ha L h3 _) (hb L h3 _) (h L hL he') hv
  refine ⟨?_,fraction_le hk hv.1⟩
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hs.le)
  unfold δ at hx
  linarith only [hx,mul_pos (sub_pos.mpr hs) he]

theorem quarter_lower (hp : 1 < p) (hu : 0 ≤ u) (hs : u < 4) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      ContactBound p t u δ ((4-u)/(8-u)-ε) := by
  refine transfer (w:=8) hp hu (by linarith) he ?_
  intro L _ hL he'
  have g := square_regular (L:=L) (by omega)
  have hk := quarter_positive hL he'
  have hv := sized (L:=L) he'
  have : Nonempty (Basis (Square L) (equal (quarter L))) := exists_basis (by
    intro s; unfold equal; omega)
  unfold Slope
  rw [mul_div_cancel₀ _ (show 8-u ≠ 0 by linarith)]
  linarith only [flat_quarter g hv hk hu,row_eight (k:=quarter L) g]

theorem near_exists [Nonempty V] [Nonempty (Basis V n)] (J : V → V → ℝ)
    (hp : 1 < p) (ht : 0 < t) (u : ℝ) (hd : 0 < δ) :
    ∃ v : Basis V n → Packet V p, Near J t u δ v := by
  let E := (model J n).bottom p t (u*A p t)
  have hm : E < E + A p t*δ*Fintype.card V :=
    lt_add_of_pos_right _ (mul_pos (mul_pos (A_pos hp ht) hd)
      (by exact_mod_cast Fintype.card_pos))
  by_contra hn
  apply hm.not_ge
  apply le_csInf ((model J n).quotients_inhabited ..)
  rintro _ ⟨v,hv,rfl⟩
  rw [le_div_iff₀ hv]
  by_contra! he
  exact hn ⟨v,hv,he.le⟩

theorem quarter_exists [NeZero L] (he : Even L) (hp : 1 < p) (ht : 0 < t)
    (u : ℝ) (hd : 0 < δ) :
    ∃ v : Basis (Square L) (equal (quarter L)) → Packet (Square L) p,
      Near (square L) t u δ v := by
  have h := sized he
  have : Nonempty (Basis (Square L) (equal (quarter L))) :=
    exists_basis (by intro s; unfold equal; omega)
  exact near_exists _ hp ht u hd

theorem canonical_uniform (hp : 1 < p) (hu : 0 ≤ u) (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ (n : Bool → ℕ),
      (∀ s, n s ≤ L^2) → Accurate (square L) n p t u ε := by
  filter_upwards [volume_uniform hp hu he] with t h L _ hL n hn
  have : Nonempty (Basis (Square L) n) := exists_basis (by
    simpa only [Square,Fintype.card_prod,ZMod.card,sq] using hn)
  exact h L hL n

end Ohmic.Fock.Hard
