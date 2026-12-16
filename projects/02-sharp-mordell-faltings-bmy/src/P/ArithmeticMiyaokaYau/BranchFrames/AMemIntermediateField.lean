import P.ArithmeticMiyaokaYau.BranchFrames.Coord2

noncomputable section

namespace Arithmetic.Parshin.DataImpl.SubringOrderExponentTestData

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

theorem aMemIntermediateField (k : SchemeBranchSmoothCurveIntegralData) (no : GenusConditionCondition) (mulIdentity_5 : FrameDerivationCondition_3) (lc : GenusCondition_5) (fb : GenusConditionDerivationCondition_2) (ce : FinrankFrameCondition) (polynomialMvPolynomial : AbsoluteValueCondition)
    (ta : TangentImpl) (valuationLePow : DerivationAlgebraMapCondition_2) (existsAnalyticAtMulPos : ElimConditionValuationCondition) : MatrixMvPolynomialMatrixZeroLocus := by
  intro S Ω F _ _ _ _ D hD L _ _ t J n' p hB hn htan hs
  have hg : 2 ≤ genusImpl Ω F := hD.genusImpl ▸ hD.low.1
  obtain ⟨C, hC⟩ := k.family L Ω F t hB D.X
  obtain ⟨h1, h2⟩ := mulIdentity_5 Ω F D.X S.s D.b hD.branch
  choose ξ hξ using fun a => h1 (D.u a)
  obtain ⟨d, hd, hd'⟩ := valuationLePow L Ω t hB
  obtain ⟨a, ⟨ha, -⟩, -⟩ := (k.pairing Ω F D.X).1 d 0
  obtain ⟨c, hc⟩ := (ta Ω S.s S.r n' p D.b D.u).1 htan d
  have hka : C.isNonarchimedeanFactorial ≤ eNNRealLeBall fun β : FieldPointAbsoluteValueStrictData L t => D.ackBound.minInProof_6 J (avImpl β.1) := by
    refine fb L Ω F t hB hg C S.r ξ d a hd hd' ha ?_ _ hs ?_
    · rw [hC]
      intro η hη h0
      have : evalEqZero D.X D.b (fun i => d (D.b i)) η = ∑ a, c a * evalEqZero D.X D.b (D.u a) η := by
        simp only [evalEqZero, hc, Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [h2 d a ha η hη, this, Finset.sum_eq_zero fun a _ => by rw [← hξ a η hη, h0, mul_zero], neg_zero]
    · rw [hC]
      intro β
      rcases min_choice ((2 * S.g - 2) * valuationEqOne_2 (avImpl β.1) D.ackBound.b D.ackBound.u S.r) (⨅ ν, D.ackBound.maxAevalIdentity J (avImpl β.1) ν) with h | h
      · have := lc L Ω F t hB D.X β hg S.s D.b hD.branch S.r D.u ξ hξ
        rw [hD.genusImpl] at this
        rw [PowBoundAddBoundLamSqLeData.minInProof_6, h]
        exact this
      · have : Nonempty (Fin S.g) := ⟨⟨0, by have := hD.low.1; omega⟩⟩
        obtain ⟨⟨ν, κ⟩, hν⟩ := exists_eq_ciInf_of_finite (f := fun ν => D.ackBound.maxAevalIdentity J (avImpl β.1) ν)
        have := hB.char
        have hu : avImpl β.1 (S.L.factorial : Ω) = 1 := by
          have := β.2.1 (S.L.factorial : L) (Nat.cast_ne_zero.mpr S.L.factorial_ne_zero)
          rw [map_natCast] at this
          simp [arithmeticGt_7, this]
        obtain ⟨c1, c2, c3Impl, -⟩ := ce S Ω F D hD (avImpl β.1) (isNonarchimedeanInProof _) hu ν κ.ν
        obtain ⟨t1, t2⟩ := polynomialMvPolynomial S Ω F D hD (avImpl β.1) ν κ.ν κ.m
        rw [PowBoundAddBoundLamSqLeData.minInProof_6, h, ← hν]
        exact hn L Ω F t hB D.X β hg S.s D.b hD.branch hD.genusImpl S.r J κ D.u ξ (D.G ν) (D.q ν) _ _
          (add_nonneg c1 t1) c2 hξ (c3Impl _ (le_add_of_nonneg_right t1))
          ((t2 _ (add_nonneg c1 t1)).mp (le_add_of_nonneg_left c1))
  have hm : (2 : ℤ) ≤ S.m := by exact_mod_cast hD.low.2.2.2
  obtain ⟨v1, v2⟩ := existsAnalyticAtMulPos L Ω F t hB hg C S.s S.L' S.m S.M' _ D.b D.Q' D.f (hC ▸ hD.branch) (by omega)
    (hC ▸ hD.valuationBound_2.2.1) (hC ▸ hD.normLePow.2.1) (hC ▸ hD.basis.1) (k.toLexInProof_2 L Ω F t hB hg C _ hm).1
    (fun β => D.ackBound.integralIdentity (avImpl β.1)) fun β => by rw [hC]; rfl
  obtain ⟨n1, n2Impl, -⟩ := no L Ω F t hB hg C
  obtain ⟨w1Impl, w2Impl⟩ := existsAnalyticAtMulPos L Ω F t hB hg C S.s S.L₁ 1 S.M₁ _ D.b D.Q₁ D.f₁ (hC ▸ hD.branch) one_pos
    (hC ▸ hD.valuationBound_2.2.2) (hC ▸ hD.normLePow.2.2) (hC ▸ hD.basis.2) n1 (fun β => D.ackBound.logInProof_44 (avImpl β.1)) fun β => by rw [hC]; rfl
  have mu := (k.heightInProof_2 L Ω F t hB hg C).2.2 _ hm
  have matrixIdentity_5 := k.spanRange_3.mean L Ω t hB
  set x : ℝ := S.m * (S.m - 1) / 2 with hx
  have s1 : SubmoduleColIdentityCondition (x • fun β : FieldPointAbsoluteValueStrictData L t => D.ackBound.minInProof_6 J (avImpl β.1)) := matrixIdentity_5.map₂ (fun a _ => x * a) _ _ (by simp) hs hs
  have s2 : SubmoduleColIdentityCondition ((-1 : ℝ) • fun β : FieldPointAbsoluteValueStrictData L t => D.ackBound.logInProof_44 (avImpl β.1)) :=
    matrixIdentity_5.map₂ (fun a _ => -1 * a) _ _ (by simp) w1Impl w1Impl
  have s3Impl : SubmoduleColIdentityCondition ((x • fun β : FieldPointAbsoluteValueStrictData L t => D.ackBound.minInProof_6 J (avImpl β.1)) + fun β => D.ackBound.integralIdentity (avImpl β.1)) :=
    matrixIdentity_5.map₂ (fun a b => a + b) _ _ (by simp) s1 v1
  have e : (fun β : FieldPointAbsoluteValueStrictData L t => D.ackBound.minIntegralIdentity J (avImpl β.1)) = ((x • fun β : FieldPointAbsoluteValueStrictData L t => D.ackBound.minInProof_6 J (avImpl β.1)) +
      fun β => D.ackBound.integralIdentity (avImpl β.1)) + (-1 : ℝ) • fun β : FieldPointAbsoluteValueStrictData L t => D.ackBound.logInProof_44 (avImpl β.1) := by
    funext β
    simp only [PowBoundAddBoundLamSqLeData.minIntegralIdentity, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hx0 : 0 ≤ x := by
    have : (2 : ℝ) ≤ S.m := by exact_mod_cast hm
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) two_pos.le
  rw [e, matrixIdentity_5.vInProof.add _ _ s3Impl s2, matrixIdentity_5.vInProof.add _ _ s1 v1, matrixIdentity_5.vInProof.smul _ _ hs, matrixIdentity_5.vInProof.smul _ _ w1Impl, v2, w2Impl, mu,
    Nat.cast_one, n2Impl]
  push_cast
  have := mul_le_mul_of_nonneg_left hka hx0
  rw [← hx]
  linarith

end Arithmetic.Parshin.DataImpl.SubringOrderExponentTestData
