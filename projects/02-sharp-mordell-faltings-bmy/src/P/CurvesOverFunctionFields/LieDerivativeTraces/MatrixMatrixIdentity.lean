import P.CurvesOverFunctionFields.LieDerivativeTraces.ArithmeticConditionCondition

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open scoped Classical

theorem matrixMatrixIdentity_5 : ArithmeticConditionCondition_59 := by
  intro ad smImpl bu matrixInProof_6 re L Ω F _ _ _ _ _ _ t ht hg C
  have matrixIdentity_5 := ad.mean L Ω t ht
  have dl := ad.degree L Ω t ht F F F
  obtain ⟨a2, -, ⟨r', e', s2, i2Impl, -⟩, -⟩ := bu L Ω F t ht hg C 2 le_rfl
  obtain ⟨v2, d2, -⟩ := dl.basis (C.ν 2) r' e' (s2 ▸ a2) i2Impl
  choose S M hM hB _ using smImpl L Ω F t ht hg C
  have key : ∀ n ≥ (2 : ℤ), ∃ ψ : FieldPointAbsoluteValueStrictData L t → ℝ, SubmoduleColIdentityCondition ψ ∧
      eNNRealLeBall ψ = ofSupportFiniteCoe n * integralIdentity_2 (C.ν 2) (C.X.R 2 0) - 13 * integralIdentity_2 (C.ν n) (C.X.R n 0) ∧
      ∀ (b : FieldPointAbsoluteValueStrictData L t) (S' : FintFieldAlgRedData L) (M' : EtaleCoordinates Ω F S'), IdealMvPolynomialCutMoveData C.X b.1 M' → S'.GenusRangeBoundCondition →
        ψ b = (13 * (n * (n - 1) / 2 : ℝ) - ofSupportFiniteCoe n) * M'.disjointUnionImpl := by
    intro n hn
    obtain ⟨analyticAtGtPolynomial, -, ⟨r, e, isUnitEqMul, li, -⟩, -⟩ := bu L Ω F t ht hg C n hn
    obtain ⟨valuationLeOne, totalDegreeIffEval, -⟩ := dl.basis (C.ν n) r e (isUnitEqMul ▸ analyticAtGtPolynomial) li
    obtain ⟨τ, hτ⟩ := re L Ω F t ht hg C n hn r r' e e' ⟨li, isUnitEqMul⟩ ⟨i2Impl, s2⟩
    choose φ hφ _ using fun b => hτ b (S b) (M b) (hM b) (hB b)
    obtain ⟨un, siImpl, toSubmoduleInProof_2⟩ := matrixInProof_6 L Ω t ht τ φ hφ
    have sc : ∀ (c : ℝ) (χ : FieldPointAbsoluteValueStrictData L t → ℝ), SubmoduleColIdentityCondition χ → SubmoduleColIdentityCondition (c • χ) := fun c χ h =>
      matrixIdentity_5.map₂ (fun x _ => c * x) χ χ (by simp) h h
    have mulBoundInProof : ∀ χ χ' : FieldPointAbsoluteValueStrictData L t → ℝ, SubmoduleColIdentityCondition χ → SubmoduleColIdentityCondition χ' → SubmoduleColIdentityCondition (χ + χ') := fun χ χ' h h' =>
      matrixIdentity_5.map₂ (fun x y => x + y) χ χ' (by simp) h h'
    refine ⟨(fun b => (φ b : ℝ)) + ((-13 : ℝ) • (fun b => logLeNatAbs (integralIdentity Ω (C.ν n b) e)) +
      (ofSupportFiniteCoe n : ℝ) • fun b => logLeNatAbs (integralIdentity Ω (C.ν 2 b) e')), mulBoundInProof _ _ siImpl (mulBoundInProof _ _ (sc _ _ valuationLeOne) (sc _ _ v2)), ?_, ?_⟩
    · rw [matrixIdentity_5.vInProof.add _ _ siImpl (mulBoundInProof _ _ (sc _ _ valuationLeOne) (sc _ _ v2)), matrixIdentity_5.vInProof.add _ _ (sc _ _ valuationLeOne) (sc _ _ v2),
        matrixIdentity_5.vInProof.smul _ _ valuationLeOne, matrixIdentity_5.vInProof.smul _ _ v2, toSubmoduleInProof_2, ← totalDegreeIffEval, ← d2, isUnitEqMul, s2]
      ring
    · intro b S' M' h h'
      obtain ⟨ρ, h1, h2⟩ := hτ b S' M' h h'
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← un b ρ h1, h2]
      ring
  obtain ⟨ψ, s3Impl, -, h3⟩ := key 3 (by norm_num)
  have tot : ∀ (b : FieldPointAbsoluteValueStrictData L t) (S' : FintFieldAlgRedData L) (M' : EtaleCoordinates Ω F S'), IdealMvPolynomialCutMoveData C.X b.1 M' → S'.GenusRangeBoundCondition →
      M'.disjointUnionImpl = ψ b / 2 := fun b S' M' h h' => by
    rw [h3 b S' M' h h']
    norm_num [ofSupportFiniteCoe]
  have del : ∀ b : FieldPointAbsoluteValueStrictData L t, delta L C.X b.1 = ψ b / 2 := fun b => by
    have : {s | ∃ (S : FintFieldAlgRedData L) (M : EtaleCoordinates Ω F S), IdealMvPolynomialCutMoveData C.X b.1 M ∧ S.GenusRangeBoundCondition ∧ s = M.disjointUnionImpl} = {ψ b / 2} := by
      ext s
      refine ⟨fun ⟨S', M', h, h', hs⟩ => hs.trans (tot b S' M' h h'), fun hs => ⟨S b, M b, hM b, hB b, ?_⟩⟩
      rw [tot b _ _ (hM b) (hB b)]
      exact hs
    rw [delta, this, csInf_singleton]
  have sd : SubmoduleColIdentityCondition fun b : FieldPointAbsoluteValueStrictData L t => delta L C.X b.1 := by
    simpa only [del] using matrixIdentity_5.map₂ (fun x _ => x / 2) ψ ψ (by simp) s3Impl s3Impl
  refine ⟨sd, fun b S' M' h h' => (del b).trans (tot b S' M' h h').symm, fun n hn => ?_⟩
  obtain ⟨χ, -, m1, h1⟩ := key n hn
  have : χ = (13 * (n * (n - 1) / 2 : ℝ) - ofSupportFiniteCoe n) • fun b : FieldPointAbsoluteValueStrictData L t => delta L C.X b.1 := by
    funext b
    rw [h1 b _ _ (hM b) (hB b), tot b _ _ (hM b) (hB b), Pi.smul_apply, del, smul_eq_mul]
  rw [this, matrixIdentity_5.vInProof.smul _ _ sd] at m1
  simp only [MvPolynomialDenCondition.isNonarchimedeanFactorial, MvPolynomialDenCondition.la, MvPolynomialDenCondition.existsFderivContDiff, ofSupportFiniteCoe] at m1 ⊢
  push_cast at m1
  linear_combination m1 / 13

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
