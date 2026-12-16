module

public import P.BinaryFormInterpolation.BinaryFormHeights.ToFSub2
public import P.BinaryFormInterpolation.BinaryFormHeights.EvalNeZero

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights.IteSelfBotTheory

open ArithmeticProofFramework ZeroFreeHalfPlane ZeroFreeHalfPlane.Field RadialMetricAction ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem matrixIdentityEqZero_2 {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (h₀ : E.subalgebraMvPolynomial (0, 1)) : matrixIdentity_10 h E (fun _ => (0 : h.W.M.F)) 1 = 0 := by
  classical
  have hV : subInProof_38 h (fun _ => (0 : h.W.M.F)) 1 =
      BinaryForms.piSubspace fun p : Fin k × Fin (2 * 1) => if (p.2 : ℕ) = 0 then ⊥ else ⊤ := by
    unfold subInProof_38
    congr 1
    funext p
    rw [L2Filtration.stepEqBot]
    have := p.2.isLt
    rcases Nat.lt_or_ge (p.2 : ℕ) 1 with h1 | h1
    · have h2 : (p.2 : ℕ) = 0 := by omega
      rw [if_pos h2, if_neg]
      rw [h2]; norm_num
    · have h2 : (p.2 : ℕ) = 1 := by omega
      rw [if_neg (show ¬ ((p.2 : ℕ) = 0) by omega), if_pos]
      rw [h2]; norm_num
  have hG : subEvalIdentity h E (fun _ => (0 : h.W.M.F)) 1 =
      BinaryForms.piSubspace fun m : Fin (evalIdentity k 1) => if (m : ℕ) < k then ⊤ else ⊥ := by
    apply SubmoduleSystem.Sub.ext
    intro x
    rw [subEvalIdentity, gam, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, arithmeticActionIdentity_4, hV, BinaryForms.iffEquivIdentity, BinaryForms.iffEquivIdentity]
    constructor
    · intro hx m
      split_ifs with hm
      · exact SubmoduleSystem.Sub.xMemSub _
      · rw [SubmoduleSystem.Sub.subIff_3]
        funext u
        refine DivEqOfLtLeInverseOneTheory.valueEqZero_528 E h₀ x (fun v => ?_) m (not_lt.1 hm)
        have h0 := hx (v, ⟨0, by omega⟩)
        rw [if_pos rfl, SubmoduleSystem.Sub.subIff_3] at h0
        have h0Impl := congrFun h0 ()
        rw [arithmeticActionEqSum, Pi.zero_apply] at h0Impl
        refine Eq.trans (Finset.sum_congr rfl fun m' _ => ?_) h0Impl
        split_ifs with h1
        · rw [DivEqOfLtLeInverseOneTheory.toFInProof_2 E v _ rfl m' h1]
        · rw [DivEqOfLtLeInverseOneTheory.toFInProof_3 E v _ rfl m' (not_lt.1 h1)]
    · intro hx p
      obtain ⟨v, i⟩ := p
      split_ifs with hp
      · rw [SubmoduleSystem.Sub.subIff_3]
        funext u
        rw [arithmeticActionEqSum]
        refine Finset.sum_eq_zero fun m' _ => ?_
        by_cases h1 : (m' : ℕ) < k
        · rw [DivEqOfLtLeInverseOneTheory.toFInProof_2 E v i hp m' h1, _root_.zero_smul]
        · have hm' := hx m'
          rw [if_neg h1, SubmoduleSystem.Sub.subIff_3] at hm'
          rw [congrFun hm' (), Pi.zero_apply, _root_.smul_zero]
      · exact SubmoduleSystem.Sub.xMemSub _
  have hWt : h.W.IsStepGenerated (⊤ : h.W.M.Sub Unit) := SubmoduleSystem.GeneratedBy.gen h.W.subMembership_2
  have hsizeInProof_2 : h.W.IsStepGenerated (⊥ : h.W.M.Sub Unit) := SubmoduleSystem.GeneratedBy.bot Unit
  unfold matrixIdentity_10
  rw [hG, hV, h.supportMonomialEqSum _ (fun m => by split_ifs; exacts [hWt, hsizeInProof_2]),
    h.supportMonomialEqSum _ (fun p => by split_ifs; exacts [hsizeInProof_2, hWt])]
  simp only [apply_ite h.onePoint, h.subEqZero_7, h.subEqZero_8, ite_self, Finset.sum_const_zero, sub_zero]

end ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights.IteSelfBotTheory
