module
public import P.SmallPlaneModels.BranchClasses.ValuationSubring3
public import P.SmallPlaneModels.BranchClasses.EtaleCoordinates
public import P.SmallPlaneModels.BranchClasses.InjectiveInjectiveMvPolynomialEta
public import P.SmallPlaneModels.DifferentialsAndResidues.ValuationSubring2
import P.SmallPlaneModels.DifferentialsAndResidues.FinrankBoundIff
import P.SmallPlaneModels.DifferentialsAndResidues.PowEqValuationIdentity

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [submoduleInProof_4 k K]

theorem resIdentity_30 {t : K} (ht : CoeffSubfieldCondition k t) :
    ∃ res : k → k⟮t⟯ →ₗ[k] k, (∀ a, RootParFinrankBoundJacData.TranscendentalTranscendentalRegData k (res a) (AdjoinSimple.gen k t) {a}) ∧
      ∀ (a : k) (g : K), valuationSubringInProof_13 k t (valuationSubringInProof_30 t a g) = res a (Algebra.trace k⟮t⟯ K g) := by
  classical
  let := submoduleRestrictScalars (k := k) ht
  have hg := intermediateFieldAdjoinSimple (k := k) ht
  set ξ := AdjoinSimple.gen k t with hξ
  have hB : ∀ a : k, ∃ b : valuationSubringInProof k k⟮t⟯, 0 < b.valuationIdentity (ξ - algebraMap k k⟮t⟯ a) ∧
      b.valuationIdentity (ξ - algebraMap k k⟮t⟯ a) = 1 := fun a => (valuationSubringValuationIdentity ht a).exists
  choose B hB using hB
  let res : k → k⟮t⟯ →ₗ[k] k := fun a =>
    { toFun := existsPresheafStalk k ξ (B a)
      map_add' := huHcardIdentity hg (B a)
      map_smul' := fun c h => by
        rw [Algebra.smul_def, algebraMapEqMul hg, RingHom.id_apply, smul_eq_mul] }
  refine ⟨res, fun a => ?_, fun a g => ?_⟩
  · have hlt : (B a).1 (ξ - algebraMap k k⟮t⟯ a) < 1 := by
      have hNeInProof : ξ - algebraMap k k⟮t⟯ a ≠ 0 := fun e => hg.1 (by
        rw [sub_eq_zero.1 e]
        exact isAlgebraic_algebraMap _)
      exact ((B a).valuationIdentityPos hNeInProof).1 (hB a).1
    have hByIdentity_93 : (B a).1 ξ ≤ 1 := by
      rw [show ξ = (ξ - algebraMap k k⟮t⟯ a) + algebraMap k k⟮t⟯ a by ring]
      exact (B a).1.map_add_le hlt.le (algebraMapLeOne _ a)
    refine ⟨hg.1, fun G D hD => ?_, fun b hb => ?_, fun b hb n hn => ?_⟩
    · have hDa := hD a rfl
      have hdiff : (B a).1 (aeval ξ D - algebraMap k k⟮t⟯ (D.eval a)) < 1 := by
        have e : aeval ξ D - algebraMap k k⟮t⟯ (D.eval a) =
            (ξ - algebraMap k k⟮t⟯ a) * aeval ξ (D /ₘ (X - C a)) := by
          conv_lhs => rw [← modByMonic_add_div D (X - C a), modByMonic_X_sub_C_eq_C_eval]
          simp
        rw [e, map_mul]
        exact mul_lt_one_of_lt_of_le hlt (aevalLeOne _ hByIdentity_93 _)
      have hDle : (B a).1 (aeval ξ D) ≤ 1 := aevalLeOne _ hByIdentity_93 _
      have hAevalEqBy_7 : 1 ≤ (B a).1 (aeval ξ D) := by
        refine le_of_not_gt fun h => hDa ?_
        rw [← (B a).optionEquivLeftEqAeval hdiff]
        exact ((B a).valuationIff_7 hDle).2 h
      refine valueEqZero_67 hg (B a) ?_
      rw [map_mul, map_div₀]
      refine mul_le_one' ?_ (oneBound_10 (B a) hByIdentity_93)
      exact div_le_one_of_le₀ ((aevalLeOne _ hByIdentity_93 _).trans hAevalEqBy_7) zero_le
    · rw [Set.mem_singleton_iff.1 hb]
      change existsPresheafStalk k ξ (B a) _ = 1
      have := algebraMapEqValuationIdentity hg a 1 (B a) (hB a).1
      rw [pow_one] at this
      rw [this, (hB a).2]
      simp
    · rw [Set.mem_singleton_iff.1 hb]
      change existsPresheafStalk k ξ (B a) _ = 0
      rw [algebraMapEqValuationIdentity hg a n (B a) (hB a).1]
      simp only [show n ≠ 1 by omega, ↓reduceIte]
  · have ht0Impl : t - algebraMap k K a ≠ 0 := fun e => ht.1 (by
      rw [sub_eq_zero.1 e]
      exact isAlgebraic_algebraMap _)
    change _ = existsPresheafStalk k ξ (B a) _
    rw [← letIInProof_5 ht g (B a), valuationSubringInProof_13]
    refine finsum_congr fun Q => ?_
    rw [finsum_eq_if]
    have hiff : (intermediateFieldInProof_15 t).finrankBound Q = B a ↔ Q.1 (t - algebraMap k K a) < 1 :=
      (finrankBoundIff_2 ht a Q (B a) (hB a).1).trans (Q.valuationIdentityPos ht0Impl)
    by_cases h : Q.1 (t - algebraMap k K a) < 1
    · simp only [valuationSubringInProof_30, h, hiff.2 h, ↓reduceIte]
    · simp only [valuationSubringInProof_30, h, mt hiff.1 h, ↓reduceIte]
      simpa using algebraMapEqMul ht Q 0 0

end Arithmetic.CurveReduction
