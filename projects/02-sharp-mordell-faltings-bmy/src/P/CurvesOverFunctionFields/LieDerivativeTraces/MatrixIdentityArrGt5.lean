import P.CurvesOverFunctionFields.PluriformReduction.Isomorphic

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open scoped Classical NNReal

theorem matrixIdentityArrGt_2 : GroundRedConditionCondition := by
  intro cl matrixIdentity_5 arrGt la pderivGt L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a i hd hf ha hz
  have le := hM.aevalEqPolynomial i a (fun c => by rw [ha c, hM.ext]; exact hd c) hz
  choose s s1 s2 using hM.hRedEqY i
  have key : ∀ h, M.v i h ≤ 1 → M.red i (a (s (M.red i h))) = M.red i (a h) := fun h hh => by
    rw [hM.toValuationAlgebraMapInjRedData.polynomialIdentityIffCoeff ((le _).trans (s1 _)) ((le _).trans hh), ← map_sub]
    exact (le _).trans_lt ((hM.toValuationAlgebraMapInjRedData.polynomialIdentityIffCoeff (s1 _) hh).1 (s2 _))
  have s3Impl := fun y => (le _).trans (s1 y)
  have mul : ∀ y y', M.red i (a (s (y * y'))) = y * M.red i (a (s y')) + y' * M.red i (a (s y)) := fun y y' => by
    have := key _ (hM.toValuationAlgebraMapInjRedData.mulLeOne (s1 y) (s1 y'))
    rwa [hM.polynomialIdentityIdentity i _ _ (s1 y) (s1 y'), a.leibniz, smul_eq_mul, smul_eq_mul, hM.polynomialIdentityIdentity_2 i _ _
      (hM.toValuationAlgebraMapInjRedData.mulLeOne (s1 y) (s3Impl y')) (hM.toValuationAlgebraMapInjRedData.mulLeOne (s1 y') (s3Impl y)), hM.polynomialIdentityIdentity i _ _ (s1 y) (s3Impl y'),
      hM.polynomialIdentityIdentity i _ _ (s1 y') (s3Impl y), s2, s2] at this
  have coeffEqSupport : ∀ l : L, M.red i (a (s (algebraMap L _ l))) = 0 := fun l => by
    have h : M.v i (a (algebraMap Ω F (algebraMap L Ω l))) < 1 := by rw [ha, hM.ext]; exact hf l
    rw [← hM.polynomialIdentityEqAlgebraMap, key _ (by rw [hM.ext]; exact b.algebraMapLeOne_2 l), (hM.polynomialIdentityEqZero i _ h.le).2 h]
  let δ : Derivation L (S.K i) (S.K i) := Derivation.mk'
    { toFun := fun y => M.red i (a (s y))
      map_add' := fun y y' => by
        have := key _ ((M.v i).map_add_le (s1 y) (s1 y'))
        rwa [hM.polynomialIdentityIdentity_2 i _ _ (s1 y) (s1 y'), map_add, hM.polynomialIdentityIdentity_2 i _ _ (s3Impl y) (s3Impl y'), s2, s2] at this
      map_smul' := fun l y => by simp [Algebra.smul_def, mul, coeffEqSupport] } mul
  have one : ∀ h, M.v i h ≤ 1 → M.red i (a h) = redInProof_2 M a i * (S.X i).D (M.red i h) := fun h hh => by
    have := congrArg (fun D : Derivation L (S.K i) (S.K i) => D (M.red i h))
      (cl.derivationCondition L _ (S.X i).D δ _ (S.X i).hD)
    rw [← key h hh, redInProof_2, ← key _ (hM.frame i).1, (hM.frame i).2]
    exact this
  refine ⟨one, fun n q hq => ?_⟩
  have z0 := (matrixIdentity_5.vertex L Ω F t ht X b S M hM.pre i).2.2
  have h1 : M.v i (X.D (a (M.z i)) / X.D (M.z i)) ≤ 1 := by
    rw [div_eq_inv_mul]
    exact (hM.aevalEqPolynomial i (valuationIdentity_11 X (X.D (M.z i))⁻¹) (by simp) (by simp [z0]) _).trans hz
  have h2 := (arrGt L Ω F t ht hg X b S M hM).1 i _ hz
  rw [EtaleCoordinates.ratFuncEqTop, zpow_one] at h2
  obtain ⟨h3, h4⟩ := polynomialIdentityEqResidue hM (arithmeticInProof_90 n) (hM.toValuationAlgebraMapInjRedData.mulLeOne h1 hq)
  rw [Algebra.smul_def, map_intCast, ← mul_assoc] at h3 h4
  rw [EtaleCoordinates.mvPolynomialEqEval_2, EtaleCoordinates.ratFuncEqTop, (((la Ω F X).2.2.2 d a ha).2 n _ q z0)]
  refine ⟨(M.v i).map_add_le ((le _).trans hq) h3, ?_⟩
  rw [hM.polynomialIdentityIdentity_2 i _ _ ((le _).trans hq) h3, h4, hM.polynomialIdentityIdentity i _ _ h1 hq, h2, one _ hq]
  simp [lieSubValuationIdentity, lieSub, (S.X i).hD, EtaleCoordinates.ratFuncEqTop, redInProof_2, Algebra.smul_def, mul_assoc]

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
