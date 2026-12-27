module

public import Ohmic.Zones

/-! Well spaced paired streams have prescribed flux and discrepancy at most one. -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Ohmic
namespace Phase

open Classical QXY QXY.Ray
open Fock Finset

namespace Clock

variable {B n M N D : ℕ} {s r : Fin N × Bool → ℕ}

structure Paced (M D : ℕ) (s : Fin N × Bool → ℕ) : Prop where
  pos : 0 < N
  time : 0 < M
  inZone : ∀ i b, zone M i (s (i,b))
  order : ∀ i, s (i,true) < s (i,false)
  gap : ∀ i, s (i,false) - s (i,true) ≤ D

def convoy (B n : ℕ) (s : Fin N × Bool → ℕ) (d : Bool) :=
  write B n s (fun p => (p.2,d))

namespace Paced

theorem inj (h : Paced M D s) : Function.Injective s := by
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  have hij := (h.inZone i a).same (he.symm ▸ h.inZone j b)
  subst j
  have := h.order i
  cases a <;> cases b <;> first | rfl | omega

theorem fits (h : Paced M D s) (i : Fin N × Bool) : s i < M :=
  (h.inZone i.1 i.2).bound

theorem count (h : Paced (B*n) D s) (d : Bool) :
    visits (convoy B n s d) = N*2 := by
  rw [convoy,visits_write h.inj h.fits]
  simp

theorem unique (h : Paced (B*n) D s) (h' : Paced (B*n) D r) {d : Bool}
    (he : convoy B n s d = convoy B n r d) : s = r := by
  funext p
  obtain ⟨z,hz⟩ := placed (h.fits p)
  have ht := wrote h.inj (fun i => (i.2,d)) hz.symm
  change convoy B n s d z.1 z.2 = _ at ht
  rw [he] at ht
  obtain ⟨q,hq,heq⟩ := read_written (i:=z) (s:=r) (m:=fun i => (i.2,d)) ht
  have hy : q = p := Prod.ext
    ((h'.inZone q.1 q.2).same (by rw [hq,hz]; exact h.inZone _ _)) (Prod.mk.inj heq).1
  exact hz.symm.trans ((congrArg r hy.symm).trans hq).symm

theorem flux_eq (h : Paced (B*n) D s) (d a : Bool) :
    flux a (convoy B n s d) = (N : ℤ) * orient d := by
  rw [convoy,flux_write h.inj h.fits]
  cases a <;> simp [Fintype.sum_prod_type,hop]

theorem amps_eq (h : Paced (B*n) D s) (d a : Bool) (t : Time B n) :
    amps a (convoy B n s d) t =
      (passed (fun i => s (i,a)) (elapsed t) : ℤ) * orient d := by
  rw [convoy,amps_write h.inj h.fits,Fintype.sum_prod_type]
  cases a <;> simp [hop,passed,← sum_filter]

theorem close (h : Paced (B*n) D s) (d : Bool) : shadowing (convoy B n s d) 1 := by
  intro a t
  have h₁ := lag (s:=fun i => s (i,a)) (fun i => h.inZone i a) h.time h.pos (elapsed_bound t)
  rw [h.flux_eq,h.amps_eq,one_mul,mul_right_comm,mul_right_comm (N:ℤ),← sub_mul,abs_mul,
    show |orient d| = 1 by cases d <;> decide,mul_one,abs_le]
  constructor
  · have he : (N:ℤ) * elapsed t ≤ ↑(passed (fun i => s (i,a)) (elapsed t)) * ↑(B*n) + ↑(B*n) :=
      by exact_mod_cast h₁.2
    linarith
  have he : (passed (fun i => s (i,a)) (elapsed t) : ℤ) * ↑(B*n) ≤ (N:ℤ) * elapsed t + ↑(B*n) :=
    by exact_mod_cast h₁.1
  linarith

end Paced

end Clock

end Phase
end Ohmic
