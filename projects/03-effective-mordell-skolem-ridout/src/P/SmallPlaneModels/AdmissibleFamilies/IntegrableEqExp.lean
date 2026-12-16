module
public import P.SmallPlaneModels.AdmissibleFamilies.FieldIdentity
public import P.SmallPlaneModels.ChartEquations.CoordIff
public import P.SmallPlaneModels.ChartEquations.Proved

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

namespace PairHeightOneSpectrumRangeLaData.SpecCommRingCatCondition

variable {s : BasisBranchData} {d : ℕ} {la : s.σ.Γ → TendstoFinsetSumCondition s.σ.g d} {X : BaseRedAlgebraMapOnFunData s.σ.g d}
  {e : Fin (corollariesLogCotangent s.σ.g d) → X.K} {C : PairHeightOneSpectrumRangeLaData la X e} {f : BranchCarrier s.σ.g → X.K} {b : CoreBranchComputableGtBranchData s X.F}
  (h : C.SpecCommRingCatCondition f b) (sc : BranchCarrierCarrier s.σ.g → X.F) (η : s.ArithmeticCarrierCarrier)
include h

theorem aevalIdentity_65 {q : arithmeticAbelianHeights_3 (Fin s.β.r)} (hq : q.2.2.1 ≠ q.2.2.2) : b.matrixIdentity_3 q = RootParFinrankBoundJacData.arithmeticInProof_24 C.a q := by
  rw [CoreBranchComputableGtBranchData.aevalIdentity_65 h.fieldIdentityChart.branch hq, h.value]

private theorem opensInProof_9 :
    TranscendentalTranscendentalMonic (C.toAffinePoint_4 (s.opensInProof_2 η)) (C.toAffinePoint_5 (s.opensInProof_2 η)) (b.kerEqIdeal (s.opensInProof_2 η)) := by
  rw [h.kerEqIdeal]
  exact (C.rangeInProof _).fieldIdentity_2

theorem fieldIdentity_2 : TranscendentalTranscendentalMonic (C.toAffinePoint_4 (s.opensInProof_2 η)) (C.toAffinePoint_5 (s.opensInProof_2 η)) (b.fieldIdentity sc η).G :=
  h.opensInProof_9 η

theorem fieldIdentity_19 : (b.fieldIdentity sc η).UnitNumData s.σ.irredInProof (s.elimInProof_23 η) :=
  CoreBranchComputableGtBranchData.fieldIdentity_6 h.fieldIdentityChart.branch sc η

theorem conjNeZero : (b.fieldIdentity sc η).D ≠ 0 := by
  intro h0
  have h1 := h.fieldIdentityChart.nonzero η
  change b.denom η = 0 at h0
  rw [CoeffCondition_11, h0, mul_zero, coeff_zero] at h1
  exact zero_ne_one h1

private theorem aevalEqSum_5 : aeval (C.toAffinePoint_4 (s.opensInProof_2 η)) (b.toAffinePoint_8 η) = C.functionFieldInProof_4 η := by
  rcases η with c | v
  · simp [CoreBranchComputableGtBranchData.toAffinePoint_8, CoreBranchComputableGtBranchData.elimBranch, CoreBranchComputableGtBranchData.mvPolynomialZMod, CoreBranchComputableGtBranchData.valuationLtOne_4, PairHeightOneSpectrumRangeLaData.functionFieldInProof_4,
      BasisBranchData.opensInProof_2]
  · rw [CoreBranchComputableGtBranchData.aevalIdentity_215 h.fieldIdentityChart.branch, h.poly, h.value]
    rfl

theorem coordEqAlgebraMap : (b.fieldIdentity sc η).coordImpl (C.toAffinePoint_4 (s.opensInProof_2 η)) = C.functionFieldInProof_4 η :=
  h.aevalEqSum_5 η

private theorem aevalAevalIdentity_30 :
    aevalAeval (C.toAffinePoint_4 (s.opensInProof_2 η)) (C.toAffinePoint_5 (s.opensInProof_2 η)) (b.inlDerivative η) = C.inlInr_31 η := by
  rcases η with c | v
  · simp only [CoreBranchComputableGtBranchData.inlDerivative, map_pow, PairHeightOneSpectrumRangeLaData.inlInr_31, PairHeightOneSpectrumRangeLaData.existsIsRelPrimePderiv, BasisBranchData.opensInProof_2, Sum.elim_inl,
      id, h.kerEqIdeal]
  · rw [CoreBranchComputableGtBranchData.aevalAevalEqAeval_5, CoreBranchComputableGtBranchData.matrixIdentityEqValue h.fieldIdentityChart.branch, h.value,
      h.aevalEqSum_5]
    rfl

theorem integrableEqExp (c : BranchCarrierCarrier s.σ.g) :
    (b.fieldIdentity sc η).valueImpl (C.toAffinePoint_4 (s.opensInProof_2 η)) (C.toAffinePoint_5 (s.opensInProof_2 η)) c = sc c • C.jumpInProof f η c := by
  rcases c with i | _ | _
  · have hx := h.opensInProof_9 η
    have hG : aevalAeval (C.toAffinePoint_4 (s.opensInProof_2 η)) (C.toAffinePoint_5 (s.opensInProof_2 η))
        (derivative (b.kerEqIdeal (s.opensInProof_2 η))) ≠ 0 := by
      have hm := C.inlInrNeZero (.inl (s.opensInProof_2 η))
      simp only [PairHeightOneSpectrumRangeLaData.inlInr_31, PairHeightOneSpectrumRangeLaData.existsIsRelPrimePderiv] at hm
      rw [h.kerEqIdeal]
      exact ne_zero_pow (by have := DepTauCardDepData.twoLeUnfoldLe s.σ; omega) hm
    have hnum := h.polynomialMvPolynomial_4 (s.opensInProof_2 η) i
    simp only [PairHeightOneSpectrumRangeLaData.existsIsRelPrimePderiv, ← h.kerEqIdeal] at hnum
    have key := h.fieldIdentityChart.fieldIdentityEqAlgebraMap_2 (sc := sc) hx hG (derivationRatFunc X.F X.x) i hnum
    rw [h.aevalEqSum_5, h.aevalAevalIdentity_30] at key
    obtain ⟨-, hinv⟩ := C.functionFieldDistinct η
    have hw : (derivationRatFunc X.F (C.functionFieldInProof_4 η) X.x * derivationRatFunc X.F X.x (C.functionFieldInProof_4 η)) ^ i.1.1 = 1 := by
      rw [hinv, one_pow]
    simp only [PairHeightOneSpectrumRangeLaData.jumpInProof, Frame.triv, PairHeightOneSpectrumRangeLaData.fieldIdentity, LinearMap.mulRight_apply, Algebra.smul_def]
    linear_combination
      (-(b.fieldIdentity sc η).valueImpl (C.toAffinePoint_4 (s.opensInProof_2 η)) (C.toAffinePoint_5 (s.opensInProof_2 η)) (.inl i)) * hw +
        derivationRatFunc X.F (C.functionFieldInProof_4 η) X.x ^ i.1.1 * key
  · rw [CoreBranchComputableGtBranchData.fieldIdentityEqAlgebraMap_3, Algebra.smul_def]
    rfl
  · rw [CoreBranchComputableGtBranchData.fieldIdentityEqAlgebraMap, h.aevalAevalIdentity_30, Algebra.smul_def]
    rfl

end PairHeightOneSpectrumRangeLaData.SpecCommRingCatCondition

end Arithmetic.CurveReduction
