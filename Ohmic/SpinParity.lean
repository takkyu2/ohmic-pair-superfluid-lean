module

public import Ohmic.SpinPair

/-! Vacuum normalization and the equality of the two one-particle sector edges. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Ohmic.Fock.Spin

open Classical Net

variable {Ω V : Type} [MeasurableSpace Ω] [Fintype V] {b : Reservoir Ω}
  {J : V → V → ℝ} {t u v z : ℝ}

def opposite (r : V → Source Ω) (i : V) : Source Ω := ⟨fun x => -r i x,(r i).bm.neg⟩
def free (Ω : Type) [MeasurableSpace Ω] : Spin Ω Unit := solo (fun _ => ⟨fun _ => 0,BM.const 0⟩) (fun _ _ => 0)

def parity (f : Cloud b) : Cloud b := ⟨fun x => -f x,f.bm.neg,by simpa using f.reg.neg⟩

theorem parity_cov (f g : Cloud b) : cov (parity f) (parity g) = cov f g := by
  simp [cov,parity]

theorem parity_K (f g : Cloud b) : innerK (parity f) (parity g) = innerK f g := by
  simp only [innerK,parity_cov]

def reflect (v : Vec (Cloud b)) := send parity (fun _ => 1) v

theorem parity_inner (v w : Vec (Cloud b)) : br innerK (reflect v) (reflect w) = br innerK v w := by
  simp only [reflect,br_send,br_send',one_mul,parity_K]

omit [Fintype V] in
theorem parity_energy (r : V → Source Ω) (i : V) (v : Vec (Cloud b)) :
    br (energyK (opposite r i)) (reflect v) (reflect v) = br (energyK (r i)) v v := by
  have hx (f : Cloud b) (x : Ω) : shifted (opposite r i) (parity f) x = -shifted (r i) f x := by
    simp only [shifted,opposite,parity]; ring
  simp only [reflect,br_send,br_send',one_mul,energyK,hx,neg_mul_neg,parity_K]
  rfl

theorem parity_inclusion (r : V → Source Ω) (J : V → V → ℝ) (t : ℝ) :
    (solo r J).quotients b t 0 ⊆ (solo (opposite r) J).quotients b t 0 := by
  rintro x ⟨v,hv,rfl⟩
  have he : size (fun i => reflect (v i)) = size v := by simp only [size,parity_inner]
  refine ⟨fun i => reflect (v i),by rwa [he],?_⟩
  simp only [he,energy,fieldEnergy,kinetic,solo,parity_inner,parity_energy,zero_mul]

theorem parity_edge (r : V → Source Ω) (J : V → V → ℝ) (t : ℝ) :
    (solo (opposite r) J).bottom b t 0 = (solo r J).bottom b t 0 := by
  have h : opposite (opposite r) = r := by
    funext i
    simp only [opposite,neg_neg]
  unfold bottom
  apply congrArg sInf
  have hi := parity_inclusion (b:=b) (opposite r) J t
  rw [h] at hi
  exact Set.Subset.antisymm hi (parity_inclusion r J t)

theorem free_control (Ω : Type) [MeasurableSpace Ω] : (free Ω).Control 0 :=
  ⟨fun _ _ => rfl,fun _ => by simp [free,solo],fun _ => le_rfl⟩

theorem free_edge (b : Reservoir Ω) : (free Ω).bottom b 0 0 = 0 := by
  apply le_antisymm
  · have h := (free_control Ω).estimate (le_refl 0) (le_refl 0) (fun _ => ket (vacuum b))
    simpa [free,solo,energy,fieldEnergy,energyK,vacuum,shifted,size] using h
  apply bottom_ge
  intro v
  simp only [energy,zero_mul,sub_zero,add_zero]
  exact Finset.sum_nonneg fun _ _ => (psd_energy _ _).nn _

end Ohmic.Fock.Spin
