module

public import P.RationalPointApproximation.PlaceApproximation.ArithmeticAction
public import P.RationalPointApproximation.PlaceApproximation.Iterate

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.PlaceApproximation.ClosedImpl
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem oneLePolynomialIff : ∃ C : ℝ, 0 < C ∧ ∀ (h : SubmoduleMaskElimMaskData L) (algebraMapInProof : ℝ) (m0 : ℕ), ModelCondition h algebraMapInProof m0 →
    ∀ (p : valuationSubringInProof L) (s : MvPolynomialSmallAevalIsLeftData h p) (x : h.W.M.F) (R B : ℝ), h.IsRat x R B → 1 ≤ R →
      radius (polynomialIff x) * (1 + h.logCard p * s.lengthInProof) ≤ 1 →
        h.logCard p * (h.surjectiveIffValuation p).b ((inlInProof_7 h.toExt).φ x) s.mvPolynomialEqAeval ≤
          B + 1 + C * algebraMapInProof * R * Real.log (2 * R * (1 + h.logCard p * s.lengthInProof)) ^ 2 := by
  classical
  obtain ⟨C, hC, hF⟩ := ArtinLSeries.LamDenseIsDenseLamData.aevalIdentityLeAlgebraMap (L := L)
  refine ⟨C, hC, fun h algebraMapInProof m0 hL p s x R B hx hR hsmImpl => ?_⟩
  let e : ∀ q : valuationSubringInProof L, MvPolynomialSmallAevalIsLeftData h q := fun q => ⟨[], by simp, by simp, by simp⟩
  let S : ∀ q : valuationSubringInProof L, LamDenseIsDenseLamData h (inlInProof_7 h.toExt) q := Function.update (fun q => (e q).toExtInProof_2) p s.toExtInProof_2
  have hSp : S p = s.toExtInProof_2 := by simp [S]
  have intermediateFieldAdjoin_53 : aevalIdentity_4 S {p} = h.logCard p * s.lengthInProof := by
    simp [aevalIdentity_4, hSp, MvPolynomialSmallAevalIsLeftData.toExtIdentity_2]
  have hHs : HsImpl S {p} x = h.heightImpl x - h.logCard p * s.existsMvPolynomialAeval x := by
    simp only [HsImpl, Finset.sum_singleton, hSp]
    rfl
  have hoff : s.existsMvPolynomialAeval x = (h.surjectiveIffValuation p).b ((inlInProof_7 h.toExt).φ x) s.mvPolynomialEqAeval := by
    have hc : x.shiftByNegFirstMoment = x := by
      unfold L2Filtration.shiftByNegFirstMoment
      rw [hx.mean, neg_zero, L2Filtration.natAbsEqX]
    simp only [MvPolynomialSmallAevalIsLeftData.existsMvPolynomialAeval, hc]
  obtain ⟨h1, -⟩ := hF h algebraMapInProof m0 hL (inlInProof_7 h.toExt) S {p} x R B hx hR (by rwa [intermediateFieldAdjoin_53])
  rw [hHs, intermediateFieldAdjoin_53] at h1
  have hB := hx.ht
  rw [← hoff]
  linarith

end ArtinLSeries.PlaceApproximation
