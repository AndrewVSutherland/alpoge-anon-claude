import P.CurvesOverFunctionFields.LocalNodalReduction.Ground
import P.CurvesOverFunctionFields.LocalNodalReduction.RedHa

noncomputable section

namespace Arithmetic.FunctionFieldCurves.LocalImpl

open Module
open scoped NNReal Classical

theorem spanRangeMean_2 : GroundAvoidsCentersCondition_3 := by
  intro G hPolynomialNodeIdentity hAnalyticAtLeMax hClosureMembership hU L Ω F _ _ _ _ _ _ t hB X b S M hM β a ha
  have hC := G.aevalEqAlgebraMap
  have hR := G.spanRange_3.mean L Ω t hB
  have hV := hM.toValuationAlgebraMapInjRedData
  have g1 := fun i => ((hPolynomialNodeIdentity L Ω F t hB X b).2 S M.toValuationRedRedData hV i).2.1
  have hPar := (hAnalyticAtLeMax L Ω F t hB X b S M hM β).2.2.1
  obtain ⟨existsNumberFieldSubalgebra, addPos, hAddPos⟩ := hClosureMembership L Ω F t hB X b S M hM β
  obtain ⟨m, m1, prodEqMul⟩ := hAddPos a ha
  have p0 : m.prod (fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ξ hξ => zpow_ne_zero _ fun h => by simpa [h] using (existsNumberFieldSubalgebra ξ (m1 ξ hξ)).1
  generalize hp : m.prod (fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = p at prodEqMul p0
  have x0 : M.par β ≠ 0 := fun h => by simp [h] at hPar
  have pairIdentity := div_ne_zero ha p0
  have f1 : ∀ x, M.Over x β → x.valuationIdentity (a / p) = 0 := fun x hx => by rw [x.valuationIdentityIdentity_2 hC.unfoldVAdd ha p0, (prodEqMul x hx).2, sub_self]
  obtain ⟨c, c0, hc⟩ := hV.genEqAlgebraMap (g1 β.1) pairIdentity
  have mvPolynomialInProof : β ∉ S.rangeBound → β.2.valuationIdentity (M.red β.1 (c • (a / p))) = 0 := fun hβ => by
    have := hM.cardIdentity_16 hC hR g1 β pairIdentity
    rw [if_neg hβ, add_zero, hV.valuationIdentityIdentity_15 hC hR _ hc] at this
    exact this.symm.trans (valueEqZero_413 f1)
  generalize hk : β.2.valuationIdentity (M.red β.1 (c • (a / p))) = k at mvPolynomialInProof
  have commuteIdentity : M.v β.1 (M.par β ^ k) = 1 := by rw [map_zpow₀, hPar, one_zpow]
  have u1 : M.v β.1 (c • (a / p) / M.par β ^ k) = 1 := by rw [map_div₀, hc, commuteIdentity, div_one]
  have wittVector : β.2.valuationIdentity (M.red β.1 (c • (a / p) / M.par β ^ k)) = 0 := by
    rw [hV.redIdentity_3 hc.le commuteIdentity, β.2.valuationIdentityIdentity_2 hC.unfoldVAdd ((hV.redIff hc.le).mp hc) ((hV.redIff commuteIdentity.le).mp commuteIdentity),
      hV.redIdentity_6 hPar, β.2.valuationIdentityIdentity hC.unfoldVAdd ((hV.redIff hPar.le).mp hPar), (hM.par β).2.1, hk, mul_one, sub_self]
  have analyticAtInProof := (β.2.valuationIdentityIff_2 hC ((hV.redIff u1.le).mp u1) (.inr wittVector.ge)).mpr wittVector
  have l1 := β.2.algebraMapInProof_11 hC (a := M.red β.1 (c • (a / p) / M.par β ^ k)) (.inr wittVector.ge)
  generalize β.2.val (M.red β.1 (c • (a / p) / M.par β ^ k)) = l at analyticAtInProof l1
  have lb := b.algebraMapEqOne (inv_ne_zero analyticAtInProof)
  have mvPolynomialInProof_15 : algebraMap L Ω l⁻¹ ≠ 0 := (map_ne_zero _).mpr (inv_ne_zero analyticAtInProof)
  refine ⟨(algebraMap L Ω l⁻¹ * c)⁻¹, k, m, _, inv_ne_zero (mul_ne_zero mvPolynomialInProof_15 c0), mvPolynomialInProof, m1,
    hU L Ω F t hB X b S M hM β (algebraMap L Ω l⁻¹ • (c • (a / p) / M.par β ^ k)) (fun x hx => ?_)
      (by rw [hV.mulIdentity_27, lb, u1, one_mul]) ?_, ?_, fun x hx => (prodEqMul x hx).1⟩
  · rw [Algebra.smul_def, x.valuationIdentityIdentity_7 hC.unfoldVAdd hC.ratFunc mvPolynomialInProof_15,
      x.valuationIdentityIdentity_2 hC.unfoldVAdd (smul_ne_zero c0 pairIdentity) (zpow_ne_zero _ x0), Algebra.smul_def,
      x.valuationIdentityIdentity_7 hC.unfoldVAdd hC.ratFunc c0, f1 x hx, x.valuationIdentityIdentity hC.unfoldVAdd x0]
    by_cases hβ : β ∈ S.rangeBound
    · simp [addPos hβ x hx]
    · simp [mvPolynomialInProof hβ]
  · have := β.2.algebraMapInProof_3 hC.unfoldVAdd (β.2.algebraMapInProof_4 hC.ratFunc l⁻¹) l1
    rwa [zero_add, mul_sub, ← map_mul, inv_mul_cancel₀ analyticAtInProof, map_one, ← hV.redEqAlgebraMap_2 lb.le u1.le] at this
  · have := zpow_ne_zero k x0
    rw [hp, smul_div_assoc, smul_smul, mul_smul_comm, inv_smul_smul₀ (mul_ne_zero mvPolynomialInProof_15 c0)]
    field_simp

end Arithmetic.FunctionFieldCurves.LocalImpl
