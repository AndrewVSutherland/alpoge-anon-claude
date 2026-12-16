module

public import P.Framework.TensorValuations.DyadicCycleApproximation.OrderDualIntegral
import P.Framework.TensorValuations.LabelSpaceGeometry.ComapSubmoduleIdentity2

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

section
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z]
  [Fintype Ω] {F : TensorValuation P} {O : MemConstMaxMaxData} {w : Ω → ℝ} {σ : Ω → Z → P} {X : P → Type}
  [∀ p, Fintype (X p)]
  {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → P ⊕ Z → Type} [∀ i v, Fintype (W i v)]

end

theorem TensorValuation.comapSubmoduleIdentity_40 {P Z Ω : Type} [Fintype Ω] (F : TensorValuation P) (O : MemConstMaxMaxData)
    (hF : F.distLeAdd O) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : TensorValuation (P ⊕ Z), G.distLeAdd O ∧ G.comapSubmodule Sum.inl = F ∧
      ∀ x : LabelledTensor (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.comapSubmodule (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with hP | hP
  · obtain ⟨G, hG, h1, h2⟩ := SpaceAnalyticAtCondition.comapSubmoduleIdentity_33 F σ hw1
    exact ⟨G, hG O hF, h1, h2⟩
  · have h𝒞 : SpaceAnalyticAtCondition.ComapComapSubmoduleInlToRightData w fun H => H.distLeAdd O :=
      ⟨fun f h => h.comapSubmodule f,
        fun F' σ' hF' => SubIntegralTheory.IndepCondition.comapSubmoduleIdentity_20 ⟨O, F', w, σ', hF', hw, hw1⟩⟩
    obtain ⟨G, hG, h1, h2⟩ := h𝒞.comapSubmoduleIdentity_7 F σ hF
    exact ⟨G, hG O fun _ h => h, h1, h2⟩

end ArithmeticProofFramework
