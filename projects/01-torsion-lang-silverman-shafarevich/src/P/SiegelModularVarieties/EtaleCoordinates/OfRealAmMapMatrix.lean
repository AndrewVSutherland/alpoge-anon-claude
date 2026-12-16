import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.ConstantZero2

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelModularVarieties.SequenceOfBlowupsCondition

theorem ofRealAmMapMatrix : T2Impl := by
  intro g Γ 𝔥 N derivationInProof_138 hΓ hN z hz
  set ι : matrixSymplecticGroup g ℝ →ₐ[ℝ] matrixSymplecticGroup g ℂ := Complex.ofRealAm.mapMatrix
  have hOfRealIdentity_5 : ∀ x : matrixSymplecticGroup g ℝ, ι x = x.map ofReal := fun x => rfl
  have hgen : ∀ a ∈ N, ∀ b ∈ idealEqLog 𝔥,
      a.map (Rat.cast : ℚ → ℂ) * b - b * a.map (Rat.cast : ℚ → ℂ) ∈ 𝔥 := by
    intro a ha b hb
    obtain ⟨s, c, hs, hc⟩ := hN a ha
    rw [hc b]
    exact Submodule.sum_mem _ fun γ hγ => Submodule.smul_mem _ _ (hΓ γ (hs γ hγ) b hb)
  have hspanImpl : ∀ x ∈ submoduleInProof_81 N, ∀ b ∈ idealEqLog 𝔥, ι x * b - b * ι x ∈ 𝔥 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      have hcast : ι (a.map (Rat.cast : ℚ → ℝ)) = a.map (Rat.cast : ℚ → ℂ) := by
        ext i j
        simp [hOfRealIdentity_5]
      rw [hcast]
      exact hgen a ha
    | zero =>
      intro b _
      simp
    | add x y _ _ hx hy =>
      intro b hb
      rw [map_add, add_mul, mul_add]
      convert add_mem (hx b hb) (hy b hb) using 1
      abel
    | smul r x _ hx =>
      intro b hb
      rw [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub]
      exact Submodule.smul_of_tower_mem _ r (hx b hb)
  have sqrtLog_7 : ∀ x ∈ submoduleInProof_81 N, ι x ∈ idealEqLog 𝔥 := by
    intro x hx a ha
    exact hspanImpl x hx a fun c hc => derivationInProof_138 a ha c hc
  rw [← hOfRealIdentity_5]
  unfold singleIdentity_5 at hz
  induction hz using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hc
    rw [map_sub, map_mul, map_mul]
    exact hspanImpl x hx _ (sqrtLog_7 y hy)
  | zero => simp
  | add _ _ _ _ h1 h2 =>
    rw [map_add]
    exact add_mem h1 h2
  | smul r _ _ h =>
    rw [map_smul]
    exact Submodule.smul_of_tower_mem _ r h

end SiegelModularVarieties.SequenceOfBlowupsCondition
