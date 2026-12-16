import Mathlib
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm2
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm
import P.SiegelSubdomainBounds.SiegelReductionTheory.SubmoduleIdentityLie
import P.SiegelSubdomainBounds.SiegelReductionTheory.AddIdentity
import P.SiegelSubdomainBounds.SiegelReductionTheory.HselfUnfold
import P.SiegelSubdomainBounds.SiegelReductionTheory.SubmoduleCoefficientNorm
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private def toRInProof_2 (t : matrixSymplecticGroup g ℚ) : Set (Pt g) :=
  {τ | τ ∈ pNeEval g ∧ ∀ A : matrixSymplecticGroup g ℚ, SubringIsHomogeneousOneData A → A * t = t * A → ofRealIdentity τ * toR A = toR A * ofRealIdentity τ}

private lemma aevalEqMvPolynomial (t : matrixSymplecticGroup g ℚ) (ht : SubringIsHomogeneousOneData t) : ∃ 𝔠 : Lie g, ∀ τ ∈ toRInProof_2 t,
    SubSubmoduleCondition 𝔠 τ ∧ ofRealIdentity τ ∈ submoduleInProof_2 𝔠 ∧ submoduleInProof_2 𝔠 ⊓ normLeSingle τ = ⊥ := by
  obtain ⟨hinf, ⟨𝔰, hMulRightApply_2, hMulRightApply_8⟩, -, hz, -⟩ := submoduleIdentityLie g
  obtain ⟨hMulRightApply_5, hMulRightApply_7, hMulRightApply_6⟩ := hz {t}
  obtain ⟨hMulRightApply_3, -, hMulRightApply_4⟩ := hz {B | SubringIsHomogeneousOneData B ∧ B * t = t * B}
  refine ⟨sInf {hMulRightApply_5, hMulRightApply_3, 𝔰}, fun τ hτ => ?_⟩
  have hmem : ∀ A, A ∈ sInf ({hMulRightApply_5, hMulRightApply_3, 𝔰} : Set (Lie g)) → SubringIsHomogeneousOneData A ∧ A * t = t * A := by
    intro A hA
    rw [← SetLike.mem_coe, LieSubalgebra.coe_sInf] at hA
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.iInter_iInter_eq_or_left,
      Set.iInter_iInter_eq_left, Set.mem_inter_iff, SetLike.mem_coe] at hA
    exact ⟨(hMulRightApply_2 A).1 hA.2.2, (hMulRightApply_7 A).1 hA.1 t rfl⟩
  have hcomm : ∀ Y ∈ submoduleInProof_2 (sInf ({hMulRightApply_5, hMulRightApply_3, 𝔰} : Set (Lie g))), ofRealIdentity τ * Y = Y * ofRealIdentity τ := by
    intro Y hY
    have hle : submoduleInProof_2 (sInf ({hMulRightApply_5, hMulRightApply_3, 𝔰} : Set (Lie g))) ≤
        LinearMap.ker (LinearMap.mulLeft ℝ (ofRealIdentity τ) - LinearMap.mulRight ℝ (ofRealIdentity τ)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨A, hA, rfl⟩
      obtain ⟨hAs, isIntegralInProof_181⟩ := hmem A hA
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, sub_eq_zero]
      exact hτ.2 A hAs isIntegralInProof_181
    have := hle hY
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, sub_eq_zero] using this
  have hJImpl := ((coefficientNormInProof_2 g).1 τ hτ.1)
  refine ⟨⟨hτ.1, fun A hA => (hmem A hA).1, fun A hA => ?_⟩, ?_, ?_⟩
  · have h := hcomm (toR A) (Submodule.subset_span ⟨A, hA, rfl⟩)
    rw [h, sub_self]
    exact Submodule.zero_mem _
  · rw [hinf, Submodule.mem_iInf]
    intro 𝔥
    rw [Submodule.mem_iInf]
    intro hLowIff
    rcases hLowIff with h | h | h
    · rw [h, hMulRightApply_6]
      intro B hB
      rw [Set.mem_singleton_iff.mp hB]
      exact hτ.2 t ht rfl
    · rw [h, hMulRightApply_4]
      exact fun B hB => hτ.2 B hB.1 hB.2
    · rw [Set.mem_singleton_iff.mp h, hMulRightApply_8]
      exact hJImpl.2.1
  · refine eq_bot_iff.mpr fun Y hY => ?_
    obtain ⟨hLocGt, hLamIdentity⟩ := Submodule.mem_inf.mp hY
    have hsum : ofRealIdentity τ * Y + Y * ofRealIdentity τ = 0 := by
      simpa only [normLeSingle, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply] using hLamIdentity
    rw [← hcomm Y hLocGt, ← two_smul ℝ] at hsum
    have h0 : ofRealIdentity τ * Y = 0 := (smul_eq_zero.mp hsum).resolve_left two_ne_zero
    have : Y = 0 := calc
      Y = -(ofRealIdentity τ * ofRealIdentity τ) * Y := by rw [hJImpl.1, neg_neg, Matrix.one_mul]
      _ = -(ofRealIdentity τ * (ofRealIdentity τ * Y)) := by rw [neg_mul, Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, neg_zero]
    rw [this]
    exact Submodule.zero_mem _

theorem countableCondition : CountableCondition := by
  intro g
  refine ⟨?_, ?_⟩
  · have hsub : {τ : Pt g | FiniteDimensionalStarCondition τ} ⊆ ⋃ t : matrixSymplecticGroup g ℚ, {τ | SubringIsHomogeneousOneData t ∧ τ ∈ toRInProof_2 t} := by
      rintro τ ⟨hs, t, ht, hτ⟩
      exact Set.mem_iUnion.mpr ⟨t, ht, hs, hτ⟩
    have : Countable (matrixSymplecticGroup g ℚ) :=
      inferInstanceAs (Countable (Fin g ⊕ Fin g → Fin g ⊕ Fin g → ℚ))
    refine Set.Countable.mono hsub (Set.countable_iUnion fun t => Set.Subsingleton.countable ?_)
    rintro τ ⟨ht, hτ⟩ τ' ⟨-, hτ'⟩
    obtain ⟨𝔠, hMulRightApply⟩ := aevalEqMvPolynomial t ht
    obtain ⟨hNormalIdentity, hcx, hbot⟩ := hMulRightApply τ hτ
    obtain ⟨hSymIdentity_4, hSymIdentity_3, -⟩ := (submoduleCoefficientNorm g τ).2.2.2 hτ.1
    obtain ⟨-, -, -, h4, -⟩ := hselfUnfold g 𝔠 τ hNormalIdentity
    have hsubsetImpl : submoduleSubmodule 𝔠 τ ⊆ submoduleSubmodule ⊥ τ := (h4 ⊥ hSymIdentity_4).1.mpr (by rw [hbot]; exact bot_le)
    have hmem : τ' ∈ submoduleSubmodule 𝔠 τ := ⟨hτ'.1, Submodule.sub_mem _ (hMulRightApply τ' hτ').2.1 hcx⟩
    have := hsubsetImpl hmem
    rw [hSymIdentity_3, Set.mem_singleton_iff] at this
    exact this.symm
  · rintro τ ⟨hs, t, ht, hτ⟩
    obtain ⟨𝔠, hMulRightApply⟩ := aevalEqMvPolynomial t ht
    obtain ⟨-, hcx, hbot⟩ := hMulRightApply τ ⟨hs, hτ⟩
    have hmt : subDep τ ≤ 𝔠 := ((submoduleIdentityLie g).2.2.2.2 τ hs).2 𝔠 hcx
    have hrs : submoduleInProof_2 (subDep τ) ≤ submoduleInProof_2 𝔠 :=
      Submodule.span_mono (Set.image_mono (SetLike.coe_subset_coe.mpr hmt))
    have heq : submoduleInProof_2 (subDep τ) ⊓ normLeSingle τ = ⊥ := eq_bot_iff.mpr (hbot ▸ inf_le_inf_right _ hrs)
    unfold sd minpolyIdentity
    rw [Submodule.finrank_eq_zero.mpr heq, Nat.zero_div]

end SiegelModularVarieties
