module
public import P.FaltingsHeightBounds.HeightConjectureDefs.NumberFieldHeightCondition
public import P.FaltingsHeightBounds.TopFormNormBounds.ArithmeticAbelianHeightsCondition3
public import P.FaltingsHeightBounds.TopFormNormBounds.ArithmeticAbelianHeightsCondition2
public import P.FaltingsHeightBounds.TopFormNormBounds.ArithmeticAbelianHeightsCondition4
public import P.FaltingsHeightBounds.TopFormNormBounds.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.TopFormNormBounds.ArithmeticAbelianHeightsCondition5
public import P.FaltingsHeightBounds.ThetaAffineCharts.CoordBlowupChartRing
public import P.FaltingsHeightBounds.HeightBaseChange.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial IsDedekindDomain NumberField MeasureTheory Module

theorem topFormModelDistinct (hIn : ArithmeticAbelianHeightsCondition_22) (hNZ : MatrixSiegelCondition_11)
    (hclosedInProof_2 : NumberFieldMvPolynomialCondition_76) (hclosedInProof_10 : NumberFieldMvPolynomialCondition_63)
    (hclosedInProof_8 : ArithmeticAbelianHeightsCondition_83) (hGE : NumberFieldHeightOneSpectrum_9) (hclosedInProof_7 : NumberFieldHeightOneSpectrum_10)
    (eReal_14 : NumberFieldHeightOneSpectrum_17) (hclosedInProof_4 : NumberFieldTopFormModelCondition_3) (hclosedInProof_12 : NumberFieldTopFormModelCondition_4)
    (hclosedInProof_13 : ArithmeticAbelianHeightsCondition_85) (logSc : NumberFieldTopFormModelCondition_8) (hclosedInProof_9 : NumberFieldMvPolynomialCondition_74)
    (injectiveAlgebraMap_27 : MvPolynomialMatrixCondition_5) (hclosedInProof_5 : MatrixENNRealCondition) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∃ (N : ℕ) (b : ℝ) (N₁ : ℕ), 0 < N ∧ 0 < b ∧
      MatrixSiegelCondition_86 g M hM N₁ ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
        ArithmeticAbelianHeightsCondition i (expInProof M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        IdealMvPolynomialCondition_10 L i τ M →
        ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F),
          RingHomKerCondition L i τ M F ρ → TopFormModelIntermediateField hM ρ y N₁ →
          ∀ m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g, m.Regular →
            y ≠ 0 ∧ ∃ a : L, a ≠ 0 ∧
              (∀ w : HeightOneSpectrum (𝓞 L),
                ((Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
                  Real.log (FinitePlace.mk w (N : L)) : ℝ) : EReal) ≤ m.eReal_2 w) ∧
              ∀ s : L →+* ℂ, ((Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log b : ℝ) : EReal) ≤
                ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.eNNReal s) := by
  obtain ⟨M₁, hM₁, h₁⟩ := hIn g
  refine ⟨M₁, hM₁, fun M hM hdvd => ?_⟩
  obtain ⟨N₁, δ, b₀, hN₁, hb₀, hSpaceHchart_2, finrankLog_3, iSupConstZero_3, lKCondition, iSupConstZero⟩ := h₁ M hM hdvd
  refine ⟨N₁ * δ.factorial ^ (4 * g), (2 * Real.pi) ^ g * Real.sqrt b₀, N₁,
    Nat.mul_pos hN₁ (pow_pos (Nat.factorial_pos δ) _),
    mul_pos (pow_pos (by positivity) _) (Real.sqrt_pos.mpr hb₀), hSpaceHchart_2,
    fun τ hτ L _ _ i y hy hζ hdefImpl F _ _ ρ hρ hnorm m hm => ?_⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    obtain ⟨infinitePlaceInProof, hInfinitePlaceNonneg⟩ := hy
    have h0 : ∀ c, expInProof M τ c = 0 := fun c => by
      have := congrFun hInfinitePlaceNonneg c
      simpa using this
    have h := finrankLog_3 τ hτ
    simp only [h0, norm_zero, Real.iSup_const_zero] at h
    norm_num at h
    linarith
  obtain ⟨m₀, hBI, hs⟩ := hnorm
  have hClosedBallMembership : ρ (X (arithmeticAbelianHeights_5 hM)) ≠ 0 := by
    intro h0
    have hmem : X (arithmeticAbelianHeights_5 hM) ∈ RingHom.ker ρ := RingHom.mem_ker.mpr h0
    rw [show RingHom.ker ρ = idealMvPolynomial_3 L i τ M from hρ] at hmem
    obtain ⟨z, hz⟩ := hNZ g M τ hτ (arithmeticAbelianHeights_5 hM)
    apply hz
    have := congrFun (RingHom.mem_ker.mp hmem) z
    simpa [MvPolynomial.eval₂Hom_X'] using this
  have hFinrankNeNe_3 : ∀ {τ' : Matrix (Fin g) (Fin g) ℂ} {σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M}
      {ε : CharZeroDerivationRankGermData g M → ℂ} {κ : ℂ} {s : L →+* ℂ}, SiegelImpl τ' → (∀ c, ‖ε c‖ = 1) →
      (fun c => ε c * expInProof M τ' (σ c)) = κ • (s ∘ y) → κ ≠ 0 := by
    intro τ' σ ε κ s hτ' hε hκ hValueNonneg_22
    have h0 : ∀ c, expInProof M τ' c = 0 := fun c => by
      have h := congrFun hκ (σ.symm c)
      simp only [hValueNonneg_22, zero_smul, Pi.zero_apply, Equiv.apply_symm_apply] at h
      rcases mul_eq_zero.mp h with h' | h'
      · have := hε (σ.symm c)
        rw [h', norm_zero] at this
        exact absurd this zero_ne_one
      · exact h'
    have h := finrankLog_3 τ' hτ'
    simp only [h0, norm_zero, Real.iSup_const_zero] at h
    norm_num at h
    linarith
  have hMulNePiNeZero_2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  obtain ⟨τ', σ, ε, κ, hτ', hε, hkerImpl, hκ, helimInProof⟩ := hs i
  obtain ⟨a, ha, hform⟩ := hclosedInProof_8 hclosedInProof_2 hclosedInProof_10 g M hM L F ρ i τ' σ ε m m₀
    (κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) hτ' hε hkerImpl
    (iSupConstZero τ hτ L i y hy F ρ hρ i τ' σ ε hτ' hε hkerImpl)
    (iSupConstZero_3 τ hτ L i y hy hζ hdefImpl F ρ hρ i τ' σ ε hτ' hε hkerImpl)
    (mul_ne_zero (pow_ne_zero _ (hFinrankNeNe_3 hτ' hε hκ)) (pow_ne_zero _ hMulNePiNeZero_2)) helimInProof hm
  refine ⟨hy0, a, ha, fun w => ?_, fun s => ?_⟩
  · have hfp := hclosedInProof_13 hGE hclosedInProof_7 eReal_14 hclosedInProof_4 hclosedInProof_12 g M hM L y F ρ m m₀ a N₁ δ hClosedBallMembership hy0 ha hN₁ hBI
      (lKCondition τ hτ L i y hy F ρ hρ) hform w
    apply logSc g L _ m w
    intro L' _ _ _ K' _ _ _ _ _ _ w' hinj hadj isAbovePlace_4
    obtain ⟨O, h1, h2, -, h4⟩ := hfp L' K' w' hinj hadj isAbovePlace_4
    exact ⟨O, h1, h2, h4⟩
  · obtain ⟨τ', σ, ε, κ, hτ', hε, hkerImpl, hκ, helimInProof⟩ := hs s
    have h1 := hclosedInProof_2 g M hM L F ρ s τ' σ ε m m₀ (algebraMap L _ a) hτ' hε hkerImpl hform
    have h2 := injectiveAlgebraMap_27 g M L F ρ s τ' σ ε hτ' hε hkerImpl a
    have hc : ∀ᵐ z, mvPolynomialCoeff hM m s τ' σ ε z = s a * κ ^ 2 * (2 * Real.pi * Complex.I) ^ g := by
      filter_upwards [h1, h2, helimInProof] with z e1 e2 e3Impl
      rw [e1, e3Impl]
      change mvPolynomialInProof_34 s τ' σ ε ρ (algebraMap L F a) z * _ = _
      rw [e2]
      ring
    have hle := hclosedInProof_9 g M hM L F ρ s τ' σ ε m _ hτ' hε hkerImpl
      (iSupConstZero τ hτ L i y hy F ρ hρ s τ' σ ε hτ' hε hkerImpl) hc
    have hr := hclosedInProof_5 g M L s τ' σ ε y a κ b₀ _ ha hb₀ hε hκ (finrankLog_3 τ' hτ') (hm s).2.ne hle
    rw [ENNReal.log_pos_real (hm s).1.ne' (hm s).2.ne, ← EReal.coe_mul]
    exact EReal.coe_le_coe_iff.mpr hr

theorem hrankHcase (eReal_20 : CharZeroIntermediateFieldCondition_43)
    (eReal_18 : ArithmeticAbelianHeightsCondition_123) (eReal_25 : ArithmeticAbelianHeightsCondition_137)
    (eReal_33 : ValuationSubringHenselianLocalRing) (eReal_15 : ArithmeticAbelianHeightsCondition_193)
    (eReal_24 : CharZeroIntermediateFieldCondition_24) (eReal_31 : ArithmeticAbelianHeightsCondition_102)
    (eReal_27 : ArithmeticAbelianHeightsCondition_99) (eReal_17 : ArithmeticAbelianHeightsCondition_192)
    (eReal_36 : ArithmeticAbelianHeightsCondition_96) (eReal_23 : CharZeroPrimeCondition_6)
    (eReal_14 : ArithmeticAbelianHeightsCondition_182) : NumberFieldHeightOneSpectrum_17 :=
  have hU : IsAlgebraicValuationSubringCondition := eReal_15 eReal_33
  eReal_14 (algebraMapInProof_35 (eReal_25 (eReal_18 eReal_20))
    (eReal_27 (arithmeticAbelianHeights_102 eReal_24 (eReal_31 hU)))
    (charZeroCharZeroOfInjectiveAlgebra_11 (eReal_17 hU)
      (hOMembership_2 (eReal_36 hU eReal_24 (eReal_31 hU)))) (hrankValuation (hrankHcase_2 eReal_23 hU)))

theorem arithmeticAbelianHeights_207 (hIn : ArithmeticAbelianHeightsCondition_22) (hNZ : MatrixSiegelCondition_11)
    (hclosedInProof_2 : NumberFieldMvPolynomialCondition_76) (extInProof_25 : DifferentiableIsCompactCondition)
    (hclosedInProof_14 : NumberFieldMvPolynomialCondition_77) (hclosedInProof_10 : ArithmeticAbelianHeightsCondition_79)
    (hclosedInProof_8 : ArithmeticAbelianHeightsCondition_83) (hGE : NumberFieldHeightOneSpectrum_9) (hclosedInProof_7 : NumberFieldHeightOneSpectrum_10)
    (hLF : NumberFieldHeightOneSpectrum_17) (hclosedInProof_4 : NumberFieldTopFormModelCondition_3)
    (hclosedInProof_12 : NumberFieldTopFormModelCondition_4) (hclosedInProof_13 : ArithmeticAbelianHeightsCondition_85) (logSc : NumberFieldTopFormModelCondition_8)
    (hclosedInProof_9 : NumberFieldMvPolynomialCondition_74) (injectiveAlgebraMap_27 : MvPolynomialMatrixCondition_5) (hclosedInProof_5 : MatrixENNRealCondition) :
    MatrixSiegelCondition_119 := by
  intro g
  obtain ⟨M₀, hOneBound_23, h⟩ := topFormModelDistinct hIn hNZ hclosedInProof_2 (hclosedInProof_10 extInProof_25 hclosedInProof_14) hclosedInProof_8 hGE hclosedInProof_7
    hLF hclosedInProof_4 hclosedInProof_12 hclosedInProof_13 logSc hclosedInProof_9 injectiveAlgebraMap_27 hclosedInProof_5 g
  refine ⟨M₀, hOneBound_23, fun M hM hdvd => ?_⟩
  obtain ⟨N, b, N₁, hN, hb, -, hloc⟩ := h M hM hdvd
  refine ⟨N, b, N₁, hN, hb, fun τ hτ L _ _ i y hy hζ hdefImpl F _ _ ρ hρ hnorm m hm => ?_⟩
  obtain ⟨-, a, ha, hfin, hExpBound_8⟩ := hloc τ hτ L i y hy hζ hdefImpl F ρ hρ hnorm m hm
  exact ⟨a, ha, hfin, hExpBound_8⟩

theorem xLeEReal {c r : ℝ} {x : EReal} (hc : 0 < c)
    (h : (c : EReal) * x ≤ ((c * r : ℝ) : EReal)) : x ≤ (r : EReal) := by
  induction x using EReal.rec with
  | bot => exact bot_le
  | top =>
    rw [EReal.coe_mul_top_of_pos hc] at h
    exact absurd h (not_le.mpr (EReal.coe_lt_top _))
  | coe x =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at h
    exact EReal.coe_le_coe_iff.mpr (le_of_mul_le_mul_left h hc)

theorem logInProof_99 (hIn : ArithmeticAbelianHeightsCondition_22) (hNZ : MatrixSiegelCondition_11)
    (hclosedInProof_2 : NumberFieldMvPolynomialCondition_76) (extInProof_25 : DifferentiableIsCompactCondition)
    (hclosedInProof_14 : NumberFieldMvPolynomialCondition_77) (hclosedInProof_10 : ArithmeticAbelianHeightsCondition_79)
    (hclosedInProof_8 : ArithmeticAbelianHeightsCondition_83) (hGE : NumberFieldHeightOneSpectrum_9) (hclosedInProof_7 : NumberFieldHeightOneSpectrum_10)
    (hLF : NumberFieldHeightOneSpectrum_17) (hclosedInProof_4 : NumberFieldTopFormModelCondition_3)
    (hclosedInProof_12 : NumberFieldTopFormModelCondition_4) (hclosedInProof_13 : ArithmeticAbelianHeightsCondition_85) (logSc : NumberFieldTopFormModelCondition_8)
    (hclosedInProof_9 : NumberFieldMvPolynomialCondition_74) (injectiveAlgebraMap_27 : MvPolynomialMatrixCondition_5) (hclosedInProof_5 : MatrixENNRealCondition)
    (hclosedInProof : NumberFieldTopFormModelCondition_13) (hclosedInProof_3 : MatrixNumberFieldCondition_2) (logDiscr_22 : NumberFieldHeightCondition_3)
    (hAlg : ∀ (g M : ℕ) (hM : 0 < M), MatrixSiegelCondition_14 g M hM)
    (hBC : NumberFieldIsCompositumCondition_2) : MatrixSiegelCondition_87 := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := topFormModelDistinct hIn hNZ hclosedInProof_2 (hclosedInProof_10 extInProof_25 hclosedInProof_14) hclosedInProof_8 hGE hclosedInProof_7
    hLF hclosedInProof_4 hclosedInProof_12 hclosedInProof_13 logSc hclosedInProof_9 injectiveAlgebraMap_27 hclosedInProof_5 g
  refine ⟨M₁, hM₁, fun M hM hdvd d => ?_⟩
  obtain ⟨N, b, N₁, hN, hb, hSpaceHchart_2, hloc⟩ := h₁ M hM hdvd
  refine ⟨d * (Real.log N - Real.log b), fun τ hτ L _ _ i y hd hy hζ hdefImpl F _ _ ρ hρ m hm => ?_⟩
  obtain ⟨L₁, _, _, _, i₁, hi₁, -, hallImpl⟩ := hSpaceHchart_2 τ hτ L i y hy hζ hdefImpl
  have hclosed : ∀ k : intermediateFieldInProof_4 hM ρ, IsAlgebraic L k →
      k ∈ Set.range (algebraMap L (intermediateFieldInProof_4 hM ρ)) :=
    hAlg g M hM τ hτ L i y hy hdefImpl hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, hSizeLePow, hByIdentity_21, hcomp⟩ := hclosedInProof_3 g M hM τ L i L₁ i₁ F ρ hτ hi₁ hρ hdefImpl hclosed
  obtain ⟨m', hm', hle⟩ := hBC g L L₁ (intermediateFieldInProof_4 hM ρ) (intermediateFieldInProof_4 hM ρ₁) φ hcomp
    (fun x hx => hclosed x hx.isAlgebraic) m hm
  have hy₁ : ArithmeticAbelianHeightsCondition i₁ (expInProof M τ) (algebraMap L L₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : L₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap L L₁ ζ, hζ.map_of_injective (algebraMap L L₁).injective⟩
  obtain ⟨hy0, a, ha, hfin, hExpBound_8⟩ :=
    hloc τ hτ L₁ i₁ _ hy₁ hζ₁ hByIdentity_21 F₁ ρ₁ hSizeLePow (hallImpl F₁ ρ₁ hSizeLePow) m' hm'
  have key := hclosedInProof g L₁ _ m' (CharZeroDerivationRankGermData g M) _ a N b hy0 ha hN hb hfin hExpBound_8
  rw [logDiscr_22 L L₁ _ y] at key
  have hn : (0 : ℝ) < Module.finrank L L₁ := Nat.cast_pos.mpr Module.finrank_pos
  have htower : (Module.finrank ℚ L₁ : ℝ) = d * Module.finrank L L₁ := by
    rw [← hd, ← Module.finrank_mul_finrank ℚ L L₁]
    push_cast
    ring
  apply xLeEReal hn
  refine hle.trans (key.trans (le_of_eq ?_))
  congr 1
  rw [htower]
  ring

end Arithmetic.AbelianHeights
