module

public import Ohmic.ChaosBasis

/-! The annihilation operator lowers one particle with the usual square root. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Chaos

open Classical

open Real Finset

variable {Ω : Type} [MeasurableSpace Ω] {b : Reservoir Ω}

theorem lower (f : Cloud b) (i : Ω) (n : ℕ) (x : Fin n → Ω) :
    √(b.ω i) * √(n+1:ℝ) * basis f (n+1) (Fin.cons i x) = f i * basis f n x := by
  simp only [basis,scale,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,
    Real.sqrt_mul (by positivity : (0:ℝ) ≤ n+1),Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  rw [one]
  have ht := b.pos i
  field_simp

theorem cut_basis (r : Source Ω) (f : Cloud b) (n : ℕ) (p : Ω × (Fin n → Ω)) :
    cut b r (basis f) n p = shifted r f p.1 * basis f n p.2 := by
  rw [cut,lower,shifted,add_mul]

theorem cut_bm (r : Source Ω) (f : Cloud b) (n : ℕ) : BM (cut b r (basis f) n) := by
  simp only [show cut b r (basis f) n = _ from
    funext (fun p => cut_basis r f n p)]
  exact ((shiftedBM r f).comp measurable_fst).mul ((basis_bm f n).comp measurable_snd)

theorem cut_lin (r : Source Ω) (v : Vec (Cloud b)) (n : ℕ) (p : Ω × (Fin n → Ω)) :
    cut b r (packet v) n p = lin v (fun f => cut b r (basis f) n p) := by
  simp only [cut,packet,lin_add',lin_mul]

theorem packet_bm (v : Vec (Cloud b)) (n : ℕ) : BM (packet v n) := by
  unfold packet
  simp only [lin_sum]
  exact BM.sum _ fun f _ => (BM.const (v f)).mul (basis_bm f n)

theorem cut_packet_bm (r : Source Ω) (v : Vec (Cloud b)) (n : ℕ) :
    BM (cut b r (packet v) n) := by
  rw [show cut b r (packet v) n = _ from funext (cut_lin r v n)]
  simp only [lin_sum]
  exact BM.sum _ fun f _ => (BM.const (v f)).mul (cut_bm r f n)

end Ohmic.Fock.Chaos
