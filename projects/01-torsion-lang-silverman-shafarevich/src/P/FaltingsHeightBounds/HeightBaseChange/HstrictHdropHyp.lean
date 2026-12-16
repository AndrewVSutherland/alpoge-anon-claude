module

public import P.FaltingsHeightBounds.HeightBaseChange.ArithmeticAbelianHeightsCondition2
public import P.FaltingsHeightBounds.ThetaUniformization.ArithmeticAbelianHeightsCondition8
public import P.FaltingsHeightBounds.ThetaUniformization.ArithmeticAbelianHeightsCondition4
public import P.FaltingsHeightBounds.ThetaUniformization.ArithmeticAbelianHeightsCondition7

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField IsDedekindDomain Module

lemma xLeEReal_2 {n y : ℝ} (hn : 0 < n) {x : EReal}
    (h : (n : EReal) * x ≤ ((n * y : ℝ) : EReal)) : x ≤ (y : EReal) := by
  induction x using EReal.rec with
  | bot => exact bot_le
  | coe a =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at h
    exact EReal.coe_le_coe_iff.2 (le_of_mul_le_mul_left h hn)
  | top =>
    rw [EReal.coe_mul_top_of_pos hn] at h
    exact absurd h (not_le.2 (EReal.coe_lt_top _))

theorem arithmeticAbelianHeights_311 (h : ArithmeticAbelianHeightsCondition_146)
    (hT : NumberFieldIsGaloisCondition_9) : NumberFieldIsGaloisCondition_48 :=
  h hT

theorem hmEReal (hA : NumberFieldIsCompositumCondition_3) (hB : NumberFieldHeightOneSpectrum_23) :
    NumberFieldIsCompositumCondition_4 := by
  intro g K L E E' _ _ _ _ _ _ _ _ _ φ hφ hE m m' hm hm' hc hf
  exact (hB K L (fun w => m.eReal_2 w) (fun w' => m'.eReal_2 w')
    fun w w' h => hA g K L E E' φ hφ hE m m' hm hm' hc hf w w' h).le

theorem arithmeticAbelianHeights_45 (h : ArithmeticAbelianHeightsCondition_208) (h₁ : NumberFieldIsCompositumCondition)
    (h₂ : NumberFieldAlgebraMapCondition_3) (h₃ : NumberFieldIsCompositumCondition_4) : NumberFieldIsCompositumCondition_2 :=
  h h₁ h₂ h₃

theorem hfieldDvdMulRight (hθ : MatrixSiegelCondition_54) (h₁ : IntermediateFieldAlgebraicClosure_3)
    (h₂ : IntermediateFieldAlgebraicClosure_4) (h₃ : NumberFieldIsCompositumCondition_2)
    (h₄ : NumberFieldIsGaloisCondition_48) (h₅ : AbelianVarietyFunctionFieldCondition)
    (h₆ : IntermediateFieldAlgebraicClosure_5) : IntermediateFieldAlgebraicClosure_11 := by
  intro g ε hε d
  obtain ⟨M₀, hOneBound_23, hIcoMembership⟩ := hθ g ε hε
  have hM : 0 < 8 * M₀ := by positivity
  obtain ⟨D, hD, hfieldImpl⟩ := h₁ (8 * M₀) hM (dvd_mul_right 8 M₀) g d
  obtain ⟨subalgebraInProof_5, carrierInProof_16⟩ := h₄ D d
  choose naturalInProof_72 dvdMulLeft using fun d' => hIcoMembership (8 * M₀) hM (dvd_mul_left M₀ 8) d'
  refine ⟨(g + ε) * |subalgebraInProof_5| + ∑ d' ∈ Finset.range (D * d + 1), |naturalInProof_72 d'|, ?_⟩
  intro K _ A hd hg fMembership S hS m hm
  obtain ⟨σ, Ω, mvPowerSeriesPderiv, hdescInProof⟩ := fMembership
  subst hg
  obtain ⟨L, _, _, _, j, i, y, schemeInProof_20, hdegImpl, hi, hy, hζ, isOfFinAddOrderInProof_6, hunr⟩ := hfieldImpl K A σ Ω S hd rfl mvPowerSeriesPderiv hdescInProof hS
  obtain ⟨F, _, _, ρ, φ, hρ, hφ⟩ :=
    h₂ (8 * M₀) hM (dvd_mul_right 8 M₀) K A σ Ω mvPowerSeriesPderiv hdescInProof L j i y hi hy isOfFinAddOrderInProof_6
  obtain ⟨m', hm', hle⟩ :=
    h₃ A.dim K L A.functionField (intermediateFieldInProof_4 hM ρ) φ hφ (h₅ K A) m hm
  obtain ⟨U, t, u, N, hBy⟩ := id hdescInProof
  have hdefImpl := h₆ (8 * M₀) hM (dvd_mul_right 8 M₀) K A σ Ω U t u N mvPowerSeriesPderiv hBy L j i y hi hy isOfFinAddOrderInProof_6
  have hL := dvdMulLeft (finrank ℚ L) Ω mvPowerSeriesPderiv L i y rfl hy hζ hdefImpl F ρ hρ m' hm'
  have hdisc := carrierInProof_16 K L hd hdegImpl S hunr
  have algebraMapInProof_150 : finrank ℚ L ≤ D * d := by
    rw [← Module.finrank_mul_finrank ℚ K L, hd, mul_comm]
    exact Nat.mul_le_mul_right d hdegImpl
  have hFinrankIdentity_78 : |naturalInProof_72 (finrank ℚ L)| ≤ ∑ d' ∈ Finset.range (D * d + 1), |naturalInProof_72 d'| :=
    Finset.single_le_sum (f := fun d' => |naturalInProof_72 d'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le algebraMapInProof_150))
  have hn : (1 : ℝ) ≤ (finrank K L : ℝ) := by exact_mod_cast Module.finrank_pos
  set X := ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|
  set T := ∑ d' ∈ Finset.range (D * d + 1), |naturalInProof_72 d'|
  set n : ℝ := (finrank K L : ℝ) with denInProof_13
  set B : ℝ := (A.dim : ℝ) + ε
  have hB : 0 ≤ B := by positivity
  have hBd : B * subalgebraInProof_5 ≤ B * |subalgebraInProof_5| := mul_le_mul_of_nonneg_left (le_abs_self subalgebraInProof_5) hB
  have hFinrankEqLeAbsSelf : naturalInProof_72 (finrank ℚ L) ≤ T := (le_abs_self _).trans hFinrankIdentity_78
  have hrestImpl : 0 ≤ B * |subalgebraInProof_5| + T := add_nonneg (mul_nonneg hB (abs_nonneg _))
    ((abs_nonneg _).trans hFinrankIdentity_78)
  have hRealEqTrue : B * Real.log |(discr L : ℝ)| + naturalInProof_72 (finrank ℚ L) ≤ n * (B * X + (B * |subalgebraInProof_5| + T)) := by
    have h1 : B * Real.log |(discr L : ℝ)| ≤ B * (n * X + subalgebraInProof_5) := mul_le_mul_of_nonneg_left hdisc hB
    nlinarith
  have key : (n : EReal) * m.eReal ≤ ((n * (B * X + (B * |subalgebraInProof_5| + T)) : ℝ) : EReal) :=
    hle.trans (hL.trans (EReal.coe_le_coe_iff.2 hRealEqTrue))
  exact xLeEReal_2 (by linarith) key

theorem arithmeticAbelianHeights_145 (hD : AbelianVarietyToOverCondition)
    (hE : ArithmeticAbelianHeightsCondition_203) (hU : AbelianVarietyToOverCondition_7)
    (hJImpl : AbelianVarietyToOverCondition_9) : AbelianVarietyToOverCondition_5 := by
  intro F _ A σ U t u N M hM hu hN
  exact ⟨hE hD F A σ U t u N M hM hu hN, hU F A σ U t u N M hM hu hN, hJImpl F A σ U t u N M hM hu hN⟩

theorem arithmeticAbelianHeights_242 (hD : AbelianVarietyToOverCondition) (hL : MatrixSiegelCondition_22)
    (eReal_32 : DifferentiableCondition_4) (overInProof_24 : ArithmeticAbelianHeightsCondition_220)
    (hEAImpl : MatrixSiegelCondition_176) (hqa : ArithmeticAbelianHeightsCondition_377)
    (hqb : MatrixSiegelCondition_165) (hLP : MatrixSiegelCondition_169) (hL1Impl : MatrixSiegelCondition_157)
    (locInProof_63 : MatrixSiegelCondition_162) (hBallMembership : MatrixSiegelCondition_151)
    (eReal_16 : MatrixSiegelCondition_149) (hKC : MatrixSiegelCondition_150)
    (eReal_11 : ArithmeticAbelianHeightsCondition_272)
    (eReal_22 : ArithmeticAbelianHeightsCondition_413) (eReal_19 : ArithmeticAbelianHeightsCondition_225)
    (hqc : ArithmeticAbelianHeightsCondition_218) (hq : ArithmeticAbelianHeightsCondition_304)
    (eReal_21 : ArithmeticAbelianHeightsCondition_250) (eReal_30 : IsOpenDenseCondition)
    (eReal_35 : ArithmeticAbelianHeightsCondition_211) (hr : ArithmeticAbelianHeightsCondition_266)
    (hc : ArithmeticAbelianHeightsCondition_363) : IntermediateFieldAlgebraicClosure_8 :=
  have hPQ := hq (hqa (overInProof_24 eReal_32) hEAImpl) hqb (hqc hLP hL1Impl (eReal_19 locInProof_63 hBallMembership (eReal_22 eReal_16 (eReal_11 hKC))))
  have hGt_9 := hr hD (eReal_35 hD (eReal_21 hD) eReal_30)
  hc hL hPQ hGt_9

theorem hstrictHdropHyp (hθ : MatrixSiegelCondition_54) (h₁ : IntermediateFieldAlgebraicClosure_3)
    (hb : IntermediateFieldAlgebraicClosure_9) (hgen : IntermediateFieldAlgebraicClosure_8) (hD : AbelianVarietyToOverCondition)
    (hT : NumberFieldIsGaloisCondition_9)
    (hL : MatrixSiegelCondition_22) (hP : MatrixSiegelCondition_62) (hN : MatrixSiegelCondition_34)
    (hH : MatrixSiegelCondition_29)
    (hE : ArithmeticAbelianHeightsCondition_203) (hU' : ArithmeticAbelianHeightsCondition_92)
    (hCD : AbelianVarietyToOverCondition_6) (hTr : AbelianVarietyTrdegCondition) (eReal_28 : AbelianVarietyCondition_3)
    (hdropHyp : IsOpenDifferentiableOnCondition_6) (numInProof_5 : AbelianVarietyToOverCondition_4)
    (disjointInProof_22 : ArithmeticAbelianHeightsCondition_190) (eReal_26 : AbelianVarietyCondition_6)
    (hMatrixGt_3 : ArithmeticAbelianHeightsCondition_119) (hJImpl : ArithmeticAbelianHeightsCondition_133)
    (hd : AbelianVarietyCondition_4)
    (hm : NumberFieldIsCompositumCondition) (he : NumberFieldAlgebraMapCondition_3) (hA : NumberFieldIsCompositumCondition_3)
    (hB : NumberFieldHeightOneSpectrum_23) (hO : ArithmeticAbelianHeightsCondition_208) (hU : ArithmeticAbelianHeightsCondition_146)
    (h₅ : AbelianVarietyFunctionFieldCondition) (eReal_29 : AbelianVarietyCondition_5) : IntermediateFieldAlgebraicClosure_11 :=
  have hstrictImpl := eReal_26 hCD (eReal_28 hCD hTr) (disjointInProof_22 hdropHyp numInProof_5)
  have hvImpl := arithmeticAbelianHeights_145 hD hE (hU' hD) (hJImpl (hMatrixGt_3 hstrictImpl))
  hfieldDvdMulRight hθ h₁ (hd hL hP hN hvImpl hb hgen h₅)
    (arithmeticAbelianHeights_45 hO hm he (hmEReal hA hB))
    (arithmeticAbelianHeights_311 hU hT) h₅ (eReal_29 hL hH hvImpl hb h₅)

end Arithmetic.AbelianHeights
