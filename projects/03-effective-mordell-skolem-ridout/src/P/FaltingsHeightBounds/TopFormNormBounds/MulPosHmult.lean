module

public import P.FaltingsHeightBounds.NeronModels.ArithmeticAbelianHeightsCondition
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.LamBoundAlgebraMap
import P.FaltingsHeightBounds.TopFormNormBounds.HformDifferentiable
import P.FaltingsHeightBounds.TopFormNormBounds.HagreeEqOn
import P.FaltingsHeightBounds.HeightConjectureDefs.IntermediateFieldDifferentiable
import P.FaltingsHeightBounds.TopFormNormBounds.HquotCIdentity
import P.FaltingsHeightBounds.TopFormNormBounds.CharZeroIntermediateField
import P.FaltingsHeightBounds.TopFormNormBounds.IsFractionRingEqOrNe
import P.FaltingsHeightBounds.TopFormNormBounds.MvPolynomialAlgebraMap
import P.FaltingsHeightBounds.TopFormNormBounds.DetNormIdentity
import P.FaltingsHeightBounds.TopFormNormBounds.IdealIdentityMvPolynomial
import P.FaltingsHeightBounds.TopFormNormBounds.LogHeightEqLogMulHeightLogPow
import P.FaltingsHeightBounds.HeightBaseChange.AlgebraMapToAlgebra

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.Neron

open MvPolynomial IsDedekindDomain NumberField MeasureTheory Module Height ThetaEmbeddingBounds
open scoped Nat

private theorem logHeightFinrank_7 (iSupConstZero_4 : NumberFieldMvPolynomialCondition_4) (iSupConstZero_2 : NumberFieldTopFormModelCondition_2)
    {g M : ℕ} (hM : 0 < M) {N₁ δ : ℕ} {b₀ : ℝ}
    (hN₁ : 0 < N₁) (hb₀ : 0 < b₀) (finrankLog_3 : MatrixSiegelCondition_60 g M b₀)
    (iSupConstZero_3 : MatrixSiegelCondition_10 g M hM) (lKCondition : MatrixSiegelCondition_56 g M hM δ)
    (iSupConstZero : MatrixSiegelCondition_33 g M hM) (hAlg : MatrixSiegelCondition_14 g M hM)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : SiegelImpl τ) (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L) (hy : ArithmeticAbelianHeightsCondition i (expInProof M τ) y)
    (hζ : ∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) (hdefImpl : IdealMvPolynomialCondition_10 L i τ M)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F)
    (hρ : RingHomKerCondition L i τ M F ρ) (hnorm : TopFormModelIntermediateField hM ρ y N₁)
    (m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g) (hm : m.Regular) (hmult : EventuallySmoothMultipliersCondition m) :
    EventuallyDegreeBelowCondition m (2 * logHeight y / finrank ℚ L + Real.log ((N₁ * δ ! ^ (6 * g) : ℕ) : ℝ) -
      Real.log ((2 * Real.pi) ^ g * Real.sqrt b₀)) := by
  have hNZ := lamBoundAlgebraMap
  have hclosedInProof_2 := hformDifferentiable
  have hclosedInProof_10 := hquotCIdentity hagreeEqOn
    intermediateFieldDifferentiable
  have hclosedInProof_8 := charZeroIntermediateField
  have hclosedInProof_9 := isFractionRingEqOrNe
  have injectiveAlgebraMap_27 := mvPolynomialAlgebraMap
  have hclosedInProof_5 := detNormIdentity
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
  have hN : 0 < N₁ * δ ! ^ (6 * g) := Nat.mul_pos hN₁ (pow_pos (Nat.factorial_pos _) _)
  have hb : 0 < (2 * Real.pi) ^ g * Real.sqrt b₀ :=
    mul_pos (pow_pos (by positivity) _) (Real.sqrt_pos.mpr hb₀)
  have hISupConstZero := iSupConstZero_4 g M hM L y F ρ m m₀ a N₁ δ hClosedBallMembership hy0 hN₁ hBI
    (lKCondition τ hτ L i y hy F ρ hρ) hform (hAlg τ hτ L i y hy hdefImpl hζ F ρ hρ)
  refine iSupConstZero_2 g L (intermediateFieldInProof_4 hM ρ) (CharZeroDerivationRankGermData g M) m y a (N₁ * δ ! ^ (6 * g)) _
    hy0 ha hN hb hm hmult hISupConstZero fun s => ?_
  obtain ⟨τ', σ, ε, κ, hτ', hε, hkerImpl, hκ, helimInProof⟩ := hs s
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
  linarith

public theorem mulPosHmult : LogSqrtCondition := by
  intro iSupConstZero_4 iSupConstZero_2 dualInProof_79 L R N δ b hIn hR hAlg g
  obtain ⟨hL, h₁⟩ := hIn g
  refine ⟨Nat.mul_pos hL (hR g),
    fun M hM argumentInProof_7 τ hτ K _ _ i y hy hζ hdefImpl F _ _ ρ hρ m hm hmult => ?_⟩
  have hdvd : L g ∣ M := (dvd_mul_right _ _).trans argumentInProof_7
  have hrel : R g ∣ M := (dvd_mul_left _ _).trans argumentInProof_7
  obtain ⟨hN₁, hb₀, hSpaceHchart_2, finrankLog_3, iSupConstZero_3, lKCondition, iSupConstZero⟩ := h₁ M hM hdvd
  obtain ⟨K₁, _, _, _, i₁, hi₁, -, hallImpl⟩ := hSpaceHchart_2 τ hτ K i y hy hζ hdefImpl
  have hclosed := hAlg g M hM hrel τ hτ K i y hy hdefImpl hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, ψ, hSizeLePow, hByIdentity_21, hcomp⟩ :=
    idealIdentityMvPolynomial g M hM τ K i K₁ i₁ F ρ hτ hi₁ hρ hdefImpl hclosed
  obtain ⟨m', hcoord, hcoeff, hExpBound_8⟩ := algebraMapToAlgebra g K K₁ _ _ ψ hcomp m
  have hm' : m'.Regular := fun s => by
    rw [hExpBound_8 s]
    exact hm _
  obtain ⟨hiff, hdownImpl⟩ := dualInProof_79 g K K₁ _ _ ψ m m' hcomp hcoord hcoeff hExpBound_8
  have hy₁ : ArithmeticAbelianHeightsCondition i₁ (expInProof M τ) (algebraMap K K₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : K₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap K K₁ ζ, hζ.map_of_injective (algebraMap K K₁).injective⟩
  have key := logHeightFinrank_7 iSupConstZero_4 iSupConstZero_2 hM hN₁ hb₀ finrankLog_3 iSupConstZero_3 lKCondition iSupConstZero
    (hAlg g M hM hrel) τ hτ K₁ i₁ _ hy₁ hζ₁ hByIdentity_21 F₁ ρ₁ hSizeLePow (hallImpl F₁ ρ₁ hSizeLePow) m' hm'
    (hiff.mpr hmult)
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hn : (0 : ℝ) < finrank K K₁ := Nat.cast_pos.mpr Module.finrank_pos
  have hH : 2 * logHeight (algebraMap K K₁ ∘ y) / finrank ℚ K₁ +
      Real.log ((N g M * (δ g M)! ^ (6 * g) : ℕ) : ℝ) -
        Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M)) =
      2 * logHeight y / finrank ℚ K + (Real.log ((N g M * (δ g M)! ^ (6 * g) : ℕ) : ℝ) -
        Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M))) := by
    rw [logHeightEqLogMulHeightLogPow K K₁ _ y, ← Module.finrank_mul_finrank ℚ K K₁]
    push_cast
    field_simp
    ring
  exact hdownImpl _ (hH ▸ key)

end Arithmetic.AbelianHeights.Neron
