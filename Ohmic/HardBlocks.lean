module

public import Ohmic.HardAdd

/-! A common error per particle for arbitrarily many disconnected components. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Hard

open Classical

open Net Split

variable {V : Type} [Fintype V] {n : Bool → ℕ} {J : V → V → ℝ}

variable {p t u ε : ℝ} {M : ℕ}

/-- A label for each cell and an injective set of local coordinates in it. -/
def Cells (J : V → V → ℝ) (M : ℕ) :=
  ∃ (I D : Type) (iD : Fintype D) (c : V → I) (d : V → D),
    @Fintype.card D iD ≤ M ∧ (∀ i j, J i j ≠ 0 → c i = c j) ∧
      ∀ i j, c i = c j → d i = d j → i = j

def Small (M : ℕ) (p t u ε : ℝ) :=
  ∀ (V : Type) [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V] [Nonempty V],
    Fintype.card V ≤ M → ∀ (J : V → V → ℝ), Graph J → ∀ n,
    ∀ [Nonempty (Basis V n)], PerParticle J n p t u ε

theorem small (hp : 1 < p) (hu : 0 ≤ u) (M : ℕ) (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Small M p t u ε := by
  let K := (M+ (M:ℝ))*M
  have hK : 0 ≤ K := by unfold K; positivity
  filter_upwards [self_mem_nhdsWithin,uniform_all hp hu (le_refl 0) (le_refl 0)
    (by norm_num : (1:ℝ) ≤ 2),uniform_all hp hu hK (Nat.cast_nonneg M)
    (by norm_num : (1:ℝ) ≤ 2), (modulus_limit hp K M 2 u).eventually
      (gt_mem_nhds he)] with t ht h0 hs hε
  intro V _ _ _ _ hc J hg n hn
  let x := Classical.choice hn
  have hc' : (Fintype.card V:ℝ) ≤ M := by exact_mod_cast hc
  have hd (s) := (size_bound x s).trans hc'
  have hr : (model J n).Regular K := by
    apply regular hg _ (mul_le_mul_of_nonneg_right (add_le_add (hd true) (hd false))
      (Nat.cast_nonneg M))
    intro i
    apply le_trans _ hc'
    have hh (j) (_ : j ∈ Finset.univ) : J i j ≤ 1 := by
      rcases hg.bin i j with h|h <;> simp [h]
    simpa using Finset.sum_le_sum hh
  have h := hs _ _ _ hr (compatible hr) (fun j => (pair_bounds j).2.trans (hd true))
  have h2 := A_pos hp (mem_Ioi.mp ht)
  rcases Nat.eq_zero_or_pos (n true + n false) with hn|hn
  · have hnt : n true = 0 := by omega
    have hnf : n false = 0 := by omega
    have hz : (model J n).Regular 0 := by simpa [hnt,hnf] using graph_reg hg n
    have hz' (j : Basis V n) : (model J n).D j ≤ 0 := by
      simpa only [model,hnt,Nat.cast_zero] using (pair_bounds j).2
    have hh := h0 _ _ _ hz (compatible hz) hz'
    simp only [modulus,leftError,rightError,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero,
      abs_nonpos_iff,sub_eq_zero] at hh
    have hx := (div_eq_iff h2.ne').mp hh
    simp [PerParticle,hx,pop,hnt,hnf,mul_comm]
  have h1 : 1 ≤ pop n := by unfold pop; exact_mod_cast hn
  have h3 := mul_le_mul_of_nonneg_left (h.trans (le_of_lt hε)) h2.le
  conv_lhs at h3 => lhs; rw [← abs_of_pos h2]
  rw [← abs_mul] at h3
  rw [mul_sub,mul_div_cancel₀ _ h2.ne'] at h3
  exact h3.trans (le_mul_of_one_le_right (mul_nonneg h2.le he.le) h1)

theorem cell_separation (h : Cells J M) (hbig : M < Fintype.card V) :
    ∃ S : Set V, S.Nonempty ∧ (Sᶜ : Set V).Nonempty ∧ SplitAt S J ∧
      Cells (sub S J) M ∧ Cells (sub Sᶜ J) M := by
  obtain ⟨I,D,iD,c,d,hD,hc,hd⟩ := h
  have hh : ¬Function.Injective d := fun he =>
    hbig.not_ge ((Fintype.card_le_of_injective d he).trans hD)
  unfold Function.Injective at hh
  push Not at hh
  obtain ⟨i,j,hij,hn⟩ := hh
  let S := {v | c v = c i}
  have subcells (s : Set V) : Cells (sub s J) M :=
    ⟨I,D,iD,fun x => c x.val,fun x => d x.val,hD,fun _ _ => hc _ _,
      fun x y h₁ h₂ => Subtype.ext (hd _ _ h₁ h₂)⟩
  refine ⟨S,⟨i,rfl⟩,⟨j,fun e => hn (hd i j (Eq.symm e) hij)⟩,?_,subcells S,subcells Sᶜ⟩
  intro a b hab
  simp [S,hc a b hab]

theorem disconnected (hp : 1 < p) (ht : 0 < t) (hu : 0 ≤ u) (h : Small M p t u ε) (N : ℕ) :
    ∀ (V : Type) [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V] [Nonempty V],
    Fintype.card V ≤ N → ∀ (J : V → V → ℝ), Graph J → Cells J M → ∀ n,
    ∀ [Nonempty (Basis V n)], PerParticle J n p t u ε := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro V _ _ _ _ hN J hg hcell n _
    rcases le_or_gt (Fintype.card V) M with hle|hgt
    · exact h V hle J hg n
    obtain ⟨S,hS,hR,hs,h₁,h₂⟩ := cell_separation hcell hgt
    let : Nonempty S := hS.to_subtype
    let : Nonempty (Sᶜ : Set V) := hR.to_subtype
    have he : Fintype.card V = Fintype.card S + Fintype.card (Sᶜ : Set V) := by
      simpa using sum_cut S (fun _ => (1:ℕ))
    have hL := Fintype.card_pos (α:=S)
    have hT := Fintype.card_pos (α:=(Sᶜ : Set V))
    apply join_accurate hg hs hp ht hu
    · exact ih (Fintype.card S) (by omega) S le_rfl _ (graph_sub hg S) h₁
    exact ih (Fintype.card (Sᶜ : Set V)) (by omega) (Sᶜ : Set V) le_rfl _
      (graph_sub hg Sᶜ) h₂

end Ohmic.Fock.Hard
