module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.SqrtDistanceBounds.ElimNeZeroCondition3
public import P.ResidueBoxProfiles.SqrtDistanceBounds.ElimNeZeroCondition7
public import P.ResidueBoxProfiles.SqrtDistanceBounds.ElimNeZeroCondition8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones

def ElimNeZeroCondition_4 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U envInProof US zc : ℝ} {FixMemMvPolynomialSymplecticGroup Q q₁ elimInProof_9 : ℕ} [NeZero FixMemMvPolynomialSymplecticGroup] [NeZero Q] [NeZero q₁] [NeZero elimInProof_9],
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * Q ≤ FixMemMvPolynomialSymplecticGroup → 4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * elimInProof_9 ≤ q₁ →
    sc.T ^ C * elimInProof_9 ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → envInProof ≤ Real.log FixMemMvPolynomialSymplecticGroup → Real.log FixMemMvPolynomialSymplecticGroup + Real.log h + 40 * Real.log sc.T ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log elimInProof_9 → envInProof ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η),
      ∀ ζ : ∀ x : SubringOrderExponentTestData Φ β r, NeZeroFamZModCellData w sc q₁ ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η), (∀ x, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ x)) →
        ∀ (v : Fin 3) (B' : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q) (Z : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => elimInProof_9),
          IsUniformLocal (fun o => (B' o, Z o)) →
            dist ((setoidInProof (some (onePointZMod_3 v)) Q (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y
                  (fun o => zMod_2 (B' o) (Z o)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B')
              ((setoidInProof (some (onePointZMod_3 v)) elimInProof_9 (FamImpl.productSubmodules fun x => (ζ x).toFamImpl)).Y Z ⊞₂ entropyFiltration w.A.toGaussianGeometry B') ≤
              C * ResidueFamilyEstimates.oneInProof sc 6 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r))

theorem distLeAdd_55 {w : ZeroFreeHalfPlane.PairMemDomUpperData} (s o F : w.A.M.F) {eA eB eCImpl : ℝ}
    (hA : radius o ^ 2 ≤ radius s ^ 2 + eA) (hB : radius s ^ 2 - eB ≤ conePairing (o ⊞₂ F) s) (hC : conePairing s F ≤ eCImpl) :
    dist (s ⊞₂ F) (o ⊞₂ F) ^ 2 ≤ eA + 2 * eB + 2 * eCImpl := by
  have h1 := integrableOnEqIoi (s ⊞₂ F) (o ⊞₂ F)
  have h2 := powEqMatrix s F
  have h3 := powEqMatrix o F
  have h4 := matrixBound (o ⊞₂ F) s F
  have h5 := matrixBound F o F
  have h6Impl := matrixIdentity (s ⊞₂ F) (o ⊞₂ F)
  have h7 := matrixIdentity (o ⊞₂ F) F
  have h8Impl := matrixEqPow F
  have h9Impl := matrixIdentity o F
  linarith

theorem hCMax_2 : ElimNeZeroCondition_4 := by
  obtain ⟨c₁, C₁, h₁⟩ := EnvBoxTheory.logBoundMax_2
  obtain ⟨c₂, C₂, h₂⟩ := EnvBoxTheory.algebraMapSublatticeSub
  obtain ⟨c₃, C₃, h₃⟩ := EnvBoxTheory.matrixLogBound_2
  set C' : ℝ := |C₁| + 2 * |C₂| + 2 * |C₃| with hC'
  refine ⟨max c₁ (max c₂ c₃), max (Real.sqrt C') (max C₁ (max C₂ C₃)), ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc FixMemMvPolynomialSymplecticGroup Q q₁ elimInProof_9 _ _ _ _ hN hR hOneLeMul_3 hq₁ hQ hY hl₁ hl₂ wrapInProof boxAnti elimInProof_180 lamBoundCBound
    J ζ hζ v B' Z hU
  have hR₁ := hR.mono (le_max_left c₁ (max c₂ c₃))
  have hR₂ := hR.mono ((le_max_left c₂ c₃).trans (le_max_right c₁ (max c₂ c₃)))
  have hMonoIdentity_6 := hR.mono ((le_max_right c₂ c₃).trans (le_max_right c₁ (max c₂ c₃)))
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hl₂' : Real.log FixMemMvPolynomialSymplecticGroup ≤ US := by
    have := Real.log_nonneg coefficientNormInProof
    have := Real.log_nonneg ((one_le_pow₀ coefficientNormInProof).trans hR.env.maxBound)
    linarith
  have hQi : ∀ Ci : ℝ, Ci ≤ max (Real.sqrt C') (max C₁ (max C₂ C₃)) → sc.T ^ Ci * (elimInProof_9 : ℝ) ≤ Q := fun Ci hi =>
    le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof hi) (Nat.cast_nonneg _)) hQ
  have hQ₁ := hQi C₁ ((le_max_left _ _).trans (le_max_right _ _))
  have hQ₂ := hQi C₂ (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hLeMaxRightIdentity_6 := hQi C₃ (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hA := h₁ hN hR₁ hOneLeMul_3 hq₁ hQ₁ hY hl₁ hl₂' wrapInProof boxAnti elimInProof_180 lamBoundCBound J ζ hζ v B' Z hU
  have hB := h₂ hN hR₂ hOneLeMul_3 hq₁ hQ₂ hY hl₁ hl₂ wrapInProof boxAnti elimInProof_180 lamBoundCBound J ζ hζ v B' Z hU
  have hC := h₃ hN hMonoIdentity_6 hOneLeMul_3 hq₁ hLeMaxRightIdentity_6 hY hl₁ hl₂' wrapInProof boxAnti elimInProof_180 lamBoundCBound J ζ hζ v B' Z hU
  clear hY
  have hsq := distLeAdd_55 _ _ _ hA hB hC
  set M : ℝ := (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) with hM
  have hM0Impl : 0 ≤ M := Nat.cast_nonneg _
  have hValueNonneg_40 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 6 := by unfold ResidueFamilyEstimates.oneInProof; exact Real.rpow_nonneg (by linarith [sc.tEqLeSelfPowLe]) _
  have coreInProof_94 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * M := mul_nonneg (sq_nonneg _) hM0Impl
  have hC0Impl : 0 ≤ C' := by positivity
  have key : ∀ d : ℝ, 0 ≤ d →
      d ^ 2 ≤ C₁ * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * M + 2 * (C₂ * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * M) + 2 * (C₃ * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * M) →
      d ≤ max (Real.sqrt C') (max C₁ (max C₂ C₃)) * ResidueFamilyEstimates.oneInProof sc 6 * Real.sqrt M := by
    intro d hd0Impl hd
    have k₁ : C₁ * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * M ≤ |C₁| * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * M := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) coreInProof_94
    have k₂ : C₂ * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * M ≤ |C₂| * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * M := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) coreInProof_94
    have k₃ : C₃ * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * M ≤ |C₃| * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * M := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) coreInProof_94
    have hK : (Real.sqrt C' * ResidueFamilyEstimates.oneInProof sc 6 * Real.sqrt M) ^ 2 = C' * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * M := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hC0Impl, Real.sq_sqrt hM0Impl]
    have hK0 : 0 ≤ Real.sqrt C' * ResidueFamilyEstimates.oneInProof sc 6 * Real.sqrt M := by positivity
    have hd2Impl : d ^ 2 ≤ (Real.sqrt C' * ResidueFamilyEstimates.oneInProof sc 6 * Real.sqrt M) ^ 2 := by
      have hsplit : (|C₁| + 2 * |C₂| + 2 * |C₃|) * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * M = |C₁| * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * M +
          2 * (|C₂| * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * M) + 2 * (|C₃| * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * M) := by ring
      rw [hK, hC', hsplit]; linarith [k₁, k₂, k₃, hd]
    have hFinrankLeFactorial : d ≤ Real.sqrt C' * ResidueFamilyEstimates.oneInProof sc 6 * Real.sqrt M := by
      nlinarith [hd2Impl, hd0Impl, hK0]
    exact hFinrankLeFactorial.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hValueNonneg_40)
      (Real.sqrt_nonneg _))
  exact key _ dist_nonneg hsq

end ArtinLSeries.CutOutInWeightImpl
