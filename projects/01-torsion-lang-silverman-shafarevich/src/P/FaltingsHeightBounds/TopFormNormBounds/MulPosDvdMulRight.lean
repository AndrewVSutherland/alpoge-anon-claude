module

public import P.FaltingsHeightBounds.ThetaAffineCharts.SubalgebraSubalgebraRangeCondition
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.LamBoundAlgebraMap
import P.FaltingsHeightBounds.TopFormNormBounds.HformDifferentiable
import P.FaltingsHeightBounds.TopFormNormBounds.HagreeEqOn
import P.FaltingsHeightBounds.HeightConjectureDefs.IntermediateFieldDifferentiable
import P.FaltingsHeightBounds.TopFormNormBounds.HquotCIdentity
import P.FaltingsHeightBounds.TopFormNormBounds.CharZeroIntermediateField
import P.FaltingsHeightBounds.TopFormNormBounds.ValuationMembershipValuation
import P.FaltingsHeightBounds.HeightConjectureDefs.AlgebraicClosureIntermediateField
import P.FaltingsHeightBounds.TopFormNormBounds.ValuationUniformSpace
import P.FaltingsHeightBounds.TopFormNormBounds.CharZeroCharZeroOfInjectiveAlgebra2
import P.FaltingsHeightBounds.TopFormNormBounds.AlgebraMap
import P.FaltingsHeightBounds.TopFormNormBounds.NonnegativeGtIsIntegral
import P.FaltingsHeightBounds.TopFormNormBounds.LeAntisymm
import P.FaltingsHeightBounds.TopFormNormBounds.ArithmeticAbelianHeights
import P.FaltingsHeightBounds.TopFormNormBounds.IntermediateFieldInclusion
import P.FaltingsHeightBounds.TopFormNormBounds.PrimeCharZero
import P.FaltingsHeightBounds.TopFormNormBounds.UnfoldIntermediateField
import P.FaltingsHeightBounds.TopFormNormBounds.CharZeroCharZeroOfInjectiveAlgebra
import P.FaltingsHeightBounds.TopFormNormBounds.HrankIntermediateField
import P.FaltingsHeightBounds.TopFormNormBounds.HrankDerivationIdentity
import P.FaltingsHeightBounds.TopFormNormBounds.KL
import P.FaltingsHeightBounds.TopFormNormBounds.TopFormModelSmulAssoc
import P.FaltingsHeightBounds.TopFormNormBounds.HformHw
import P.FaltingsHeightBounds.TopFormNormBounds.UnfoldTopFormModel
import P.FaltingsHeightBounds.TopFormNormBounds.IsFractionRingEqOrNe
import P.FaltingsHeightBounds.TopFormNormBounds.MvPolynomialAlgebraMap
import P.FaltingsHeightBounds.TopFormNormBounds.DetNormIdentity
import P.FaltingsHeightBounds.TopFormNormBounds.HNCastNeZero
import P.FaltingsHeightBounds.TopFormNormBounds.IdealIdentityMvPolynomial
import P.FaltingsHeightBounds.TopFormNormBounds.LogHeightEqLogMulHeightLogPow
import P.FaltingsHeightBounds.HeightBaseChange.HcoordHcoeff4
import P.FaltingsHeightBounds.HeightBaseChange.AlgebraMapToAlgebra
import P.FaltingsHeightBounds.HeightBaseChange.SumFiberwiseUniv
import P.FaltingsHeightBounds.HeightBaseChange.HcoordHcoeff3
import P.FaltingsHeightBounds.HeightBaseChange.HfHeightOneSpectrum
import P.FaltingsHeightBounds.TopFormNormBounds.ERealCoeLeCoeIff
import P.FaltingsHeightBounds.HeightBaseChange.HstrictHdropHyp

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial IsDedekindDomain NumberField MeasureTheory Module ThetaEmbeddingBounds

private theorem topFormModelNeHeightOneSpectrum {g M : ℕ} (hM : 0 < M) {N₁ δ : ℕ} {b₀ : ℝ}
    (hN₁ : 0 < N₁) (hb₀ : 0 < b₀) (finrankLog_3 : MatrixSiegelCondition_60 g M b₀)
    (iSupConstZero_3 : MatrixSiegelCondition_10 g M hM) (lKCondition : MatrixSiegelCondition_56 g M hM δ)
    (iSupConstZero : MatrixSiegelCondition_33 g M hM) :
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
                  Real.log (FinitePlace.mk w ((N₁ * δ.factorial ^ (4 * g) : ℕ) : L)) : ℝ) :
                    EReal) ≤ m.eReal_2 w) ∧
              ∀ s : L →+* ℂ, ((Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) +
                Real.log ((2 * Real.pi) ^ g * Real.sqrt b₀) : ℝ) : EReal) ≤
                  ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.eNNReal s) := by
  have hNZ := lamBoundAlgebraMap
  have hclosedInProof_2 := hformDifferentiable
  have hclosedInProof_10 := hquotCIdentity hagreeEqOn
    intermediateFieldDifferentiable
  have hclosedInProof_8 := charZeroIntermediateField
  have hGE := valuationMembershipValuation
  have hclosedInProof_7 := algebraicClosureIntermediateField
  have eReal_14 := hrankHcase valuationUniformSpace
    charZeroCharZeroOfInjectiveAlgebra_5 algebraMapInProof_23
    nonnegativeGtIsIntegral leAntisymmInProof
    arithmeticAbelianHeights_22 intermediateFieldInclusion
    primeCharZero unfoldIntermediateField
    charZeroCharZeroOfInjectiveAlgebra_3 hrankIntermediateField hrankDerivationIdentity
  have hclosedInProof_4 := lKInProof
  have hclosedInProof_12 := topFormModelSmulAssoc
  have hclosedInProof_13 := hformHw
  have logSc := unfoldTopFormModel
  have hclosedInProof_9 := isFractionRingEqOrNe
  have injectiveAlgebraMap_27 := mvPolynomialAlgebraMap
  have hclosedInProof_5 := detNormIdentity
  intro τ hτ L _ _ i y hy hζ hdefImpl F _ _ ρ hρ hnorm m hm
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
    have hc : ∀ᵐ z, mvPolynomialCoeff hM m s τ' σ ε z =
        s a * κ ^ 2 * (2 * Real.pi * Complex.I) ^ g := by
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

theorem mulPosDvdMulRight_3 : LogFactorialCondition_5 := by
  intro L R N δ b hIn hR hAlg g
  obtain ⟨hL, h₁⟩ := hIn g
  refine ⟨Nat.mul_pos hL (hR g), fun M hM argumentInProof_7 d => ?_⟩
  have hdvd : L g ∣ M := (dvd_mul_right _ _).trans argumentInProof_7
  have hrel : R g ∣ M := (dvd_mul_left _ _).trans argumentInProof_7
  obtain ⟨hN₁, hb₀, hSpaceHchart_2, finrankLog_3, iSupConstZero_3, lKCondition, iSupConstZero⟩ := h₁ M hM hdvd
  have hloc := topFormModelNeHeightOneSpectrum hM hN₁ hb₀ finrankLog_3 iSupConstZero_3 lKCondition iSupConstZero
  have hN : 0 < N g M * (δ g M).factorial ^ (4 * g) :=
    Nat.mul_pos hN₁ (pow_pos (Nat.factorial_pos _) _)
  have hb : 0 < (2 * Real.pi) ^ g * Real.sqrt (b g M) :=
    mul_pos (pow_pos (by positivity) _) (Real.sqrt_pos.mpr hb₀)
  intro τ hτ K _ _ i y hd hy hζ hdefImpl F _ _ ρ hρ m hm
  obtain ⟨K₁, _, _, _, i₁, hi₁, -, hallImpl⟩ := hSpaceHchart_2 τ hτ K i y hy hζ hdefImpl
  have hclosed : ∀ k : intermediateFieldInProof_4 hM ρ, IsAlgebraic K k →
      k ∈ Set.range (algebraMap K (intermediateFieldInProof_4 hM ρ)) :=
    hAlg g M hM hrel τ hτ K i y hy hdefImpl hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, hSizeLePow, hByIdentity_21, hcomp⟩ :=
    idealIdentityMvPolynomial g M hM τ K i K₁ i₁ F ρ hτ hi₁ hρ hdefImpl hclosed
  obtain ⟨m', hm', hle⟩ := arithmeticAbelianHeights_45 hcoordHcoeff_3
    algebraMapToAlgebra sumFiberwiseUniv
    (hmEReal hcoordHcoeff hfHeightOneSpectrum)
    g K K₁ (intermediateFieldInProof_4 hM ρ) (intermediateFieldInProof_4 hM ρ₁) φ hcomp
    (fun x hx => hclosed x hx.isAlgebraic) m hm
  have hy₁ : ArithmeticAbelianHeightsCondition i₁ (expInProof M τ) (algebraMap K K₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : K₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap K K₁ ζ, hζ.map_of_injective (algebraMap K K₁).injective⟩
  obtain ⟨hy0, a, ha, hfin, hExpBound_8⟩ :=
    hloc τ hτ K₁ i₁ _ hy₁ hζ₁ hByIdentity_21 F₁ ρ₁ hSizeLePow (hallImpl F₁ ρ₁ hSizeLePow) m' hm'
  have key := hNCastNeZero g K₁ _ m' (CharZeroDerivationRankGermData g M) _ a _ _ hy0 ha hN hb
    hfin hExpBound_8
  rw [logHeightEqLogMulHeightLogPow K K₁ _ y] at key
  have hn : (0 : ℝ) < Module.finrank K K₁ := Nat.cast_pos.mpr Module.finrank_pos
  have htower : (Module.finrank ℚ K₁ : ℝ) = d * Module.finrank K K₁ := by
    rw [← hd, ← Module.finrank_mul_finrank ℚ K K₁]
    push_cast
    ring
  apply xLeEReal hn
  refine hle.trans (key.trans (le_of_eq ?_))
  congr 1
  rw [htower, logFactorial_2]
  ring

end Arithmetic.AbelianHeights
