module

public import Ohmic.Growth
public import Ohmic.SpinPair

/-! The reflected coherent source and its positive diagonal multiplier. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Reflection

open Classical

open Net Flow Laplace

variable {Ω : Type} [MeasurableSpace Ω] {b : Reservoir Ω}

def diff (a d : Cloud b) : Cloud b where
  val i := a i - d i
  bm := a.bm.sub d.bm
  reg := by simpa only [mul_sub] using a.reg.sub d.reg

@[simp] theorem diff_self (a : Cloud b) : diff a a = vacuum b := by
  apply Cloud.ext
  funext i
  simp [diff,vacuum]

def interaction (x y : Source Ω) (s : NNReal) (a d : Cloud b) :=
  ∫ i, w b (s+s) i * shifted x a i * shifted y d i ∂b.μ

theorem interaction_psd {X : Type} (r : X → Source Ω) (s : NNReal) (f : X → Cloud b) :
    PSD (fun i j => interaction (r i) (r j) s (f i) (f j)) :=
  psd_weighted (b := b) (d := w b (s+s)) (w_nn _) (fun i => shifted (r i) (f i))
    (fun _ _ => (((wBM _ b).mul (shiftedBM ..)).mul (shiftedBM ..)).int _)

variable {r x y : Source Ω} (h : ∀ i, r i = x i - y i) (s : NNReal) (a d : Cloud b)

include h in
theorem move_diff : update r s (diff a d) = diff (update x s a) (update y s d) := by
  apply Cloud.ext
  funext i
  simp only [update,diff,shifted,h]
  ring

include h in
theorem log_diff :
    cov a d - dlog r s (diff a d) =
      interaction x y s a d - (dlog x s a + dlog y s d) + cov (update x s a) (update y s d) := by
  have hm := ((wBM (s+s) b).mul (shiftedBM x a)).mul (shiftedBM y d)
  have hn := (dlogBM x s a).add (dlogBM y s d)
  unfold cov dlog interaction
  rw [← integral_sub ((a.reg.mul d.bm).int _) ((dlogBM r s _).int _),
    ← integral_add ((dlogBM x s a).int _) ((dlogBM y s d).int _),
    ← integral_sub (hm.int _) (hn.int _),
    ← integral_add ((hm.sub hn).int _) (((update x s a).reg.mul (update y s d).bm).int _)]
  apply integral_congr_ae
  filter_upwards with i
  simp only [w,div_eq_mul_inv,add_c,update,shifted,diff,h]
  ring

variable {X Y : Type}

theorem combinations {K : Ker X} (h : PSD K) (v : Y → Vec X) :
    PSD (fun i j => br K (v i) (v j)) := by
  refine ⟨fun _ _ => h.swap ..,fun c => ?_⟩
  have hh := h.nn (∑ i ∈ c.support, c i • v i)
  rw [br_sum] at hh
  rw [br_expand]
  simpa only [br_smul,br_sum',br_smul',Finset.mul_sum,mul_left_comm] using hh

variable {V : Type} [Fintype V]

theorem ip_left {ι C : Type} [Fintype C] (l : Finset ι)
    (v : ι → Family C b) (w : Family C b) :
    ip (∑ i ∈ l, v i) w = ∑ i ∈ l, ip (v i) w := by
  simp only [ip,Finset.sum_apply,br_sum]
  exact Finset.sum_comm

theorem ip_pos (v : X → Family V b) : PSD (fun i j => ip (v i) (v j)) := by
  refine ⟨fun _ _ => Net.swap ..,fun c => ?_⟩
  have hh := size_nn (∑ i ∈ c.support, c i • v i)
  rw [← ip_self,ip_left] at hh
  rw [br_expand]
  simpa only [ip_smul,ip_sum,ip_smul',Finset.mul_sum,mul_left_comm] using hh

abbrev Site (V : Type) (b : Reservoir Ω) := V × Cloud b

def single (a : Site V b) := node a.1 a.2

def couple (a d : Site V b) : Family (V × V) b :=
  Real.exp (cov a.2 d.2) • node (a.1,d.1) (diff a.2 d.2)

def traceVec (V : Type) [Fintype V] (b : Reservoir Ω) : Family (V × V) b :=
  ∑ i : V, node (i,i) (vacuum _)

theorem trace_identity (a d : Site V b) :
    ip (traceVec V b) (couple a d) = ip (single a) (single d) := by
  rw [traceVec,couple,ip_smul',ip_left]
  simp only [single,ip_node,vac_cov,Real.exp_zero,Prod.ext_iff]
  simp [ite_and]

end Ohmic.Fock.Reflection
