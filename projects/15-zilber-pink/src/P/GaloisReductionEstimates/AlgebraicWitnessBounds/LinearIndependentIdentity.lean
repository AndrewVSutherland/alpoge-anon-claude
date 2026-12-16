module
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.SubmoduleExpIdentity
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.MeasurableConditionAlgebraic
public import P.GaloisPrimeEstimates.WitnessUpdates.LamCondition
public import P.GaloisReductionEstimates.LiftingModels.LocEqPos
public import P.GaloisReductionEstimates.LiftingModels.ExistsValuationSubringAlgebraic8
public import P.GaloisReductionEstimates.LiftingModels.ExistsValuationSubringAlgebraic2
public import P.GaloisReductionEstimates.LiftingModels.TopIdentity
public import P.GaloisReductionEstimates.LiftingModels.TopHy
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.ExistsValuationSubringAlgebraic
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.MatrixLeDist

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem yLeMatrix {Y κ' υ d A PullBindCondition subfieldInProof_2 finiteIndexInProof_14 e hVariableChangeA realInProof matrixInProof_24 : ℝ} (hd0Impl : 0 ≤ d)
    (hd : d ^ 2 ≤ 2 * finiteIndexInProof_14 + 2 * (50 * e) * (PullBindCondition + subfieldInProof_2)) (hcap : Y ≤ κ' - υ + 0 + d * A + hVariableChangeA * PullBindCondition)
    (he0 : 0 ≤ e) (hPU : PullBindCondition + subfieldInProof_2 ≤ 3 * realInProof ^ 3 + realInProof ^ 2) (hP : PullBindCondition ≤ 2 * realInProof ^ 3 + realInProof ^ 2)
    (hA : A ≤ realInProof) (hA0Impl : 0 ≤ A) (he : 100 * e * (3 * realInProof ^ 3 + realInProof ^ 2) ≤ matrixInProof_24)
    (resInProof_23 : hVariableChangeA * (2 * realInProof ^ 3 + realInProof ^ 2) ≤ matrixInProof_24) (hValueNonneg_150 : 0 ≤ hVariableChangeA) :
    Y ≤ κ' - υ + realInProof * √(2 * finiteIndexInProof_14 + matrixInProof_24) + matrixInProof_24 := by
  have h1 : 2 * (50 * e) * (PullBindCondition + subfieldInProof_2) ≤ 100 * e * (3 * realInProof ^ 3 + realInProof ^ 2) := by
    have := mul_le_mul_of_nonneg_left hPU (by positivity : (0 : ℝ) ≤ 100 * e)
    linarith
  have hds : d ≤ √(2 * finiteIndexInProof_14 + matrixInProof_24) := Real.le_sqrt_of_sq_le (by linarith)
  have h2 : d * A ≤ realInProof * √(2 * finiteIndexInProof_14 + matrixInProof_24) := by
    calc d * A ≤ √(2 * finiteIndexInProof_14 + matrixInProof_24) * realInProof := mul_le_mul hds hA hA0Impl (Real.sqrt_nonneg _)
      _ = realInProof * √(2 * finiteIndexInProof_14 + matrixInProof_24) := mul_comm _ _
  have h3 : hVariableChangeA * PullBindCondition ≤ matrixInProof_24 := le_trans (mul_le_mul_of_nonneg_left hP hValueNonneg_150) resInProof_23
  linarith

theorem linearIndependentIdentity (hH : NeZeroMeasurableConditionCondition L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (realInProof : ℝ) (σ : L ≃ₐ[ℚ] L) (p : valuationSubringInProof L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbersImpl : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (bindInProof : ℝ) (Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof), bindInProof ≤ (sc.T ^ 5)⁻¹ →
      K.MeasurableConditionAlgebraic AlgebraicNumbersImpl a → (Fintype.card ν : ℝ) ≤ realInProof ^ 4 →
    ∀ X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ), IsUniformLocal (fun o γ => X γ o) → radius (Λ.mvPolynomialEqAeval X) ^ 2 ≤ realInProof ^ 6 →
    ∀ (pos : κ → ν), Function.Injective pos → ∀ (hpos : K.U.IntegralIdentityLogCondition fun α => AlgebraicNumbersImpl (pos α)),
    ∀ (ω : ℕ) [NeZero ω] (W : κ → MixedSampleSpace → expIdentity w.D ω),
      IsUniformLocal (fun o => ((fun γ => X γ o), (fun α => W α o))) → quantitativeInProof p ∣ ω →
      (∀ α, (Fintype.card w.D : ℝ) * ω ≤ sc.τ * AlgebraicNumbersImpl (pos α) / 4) →
    ∀ u : (w.A.res p.1.P).M.F,
      (u = 0 ∨ u = w.resInProof p (K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (pos α)) hpos fun α => X (pos α))) →
    ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) → ∀ finiteIndexInProof_14 υ : ℝ, 0 ≤ finiteIndexInProof_14 →
      conePairing (w.resInProof p (Λ.mvPolynomialEqAeval X)) u ≤ conePairing u (w.resInProof p (Λ.mvPolynomialEqAeval (submoduleExpIdentity w X pos W))) + finiteIndexInProof_14 →
      υ ≤ conePairing u (resInProof_3 w p X pos t) →
      conePairing (w.resInProof p (Λ.mvPolynomialEqAeval X)) (resInProof_3 w p X pos t) ≤
        ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) - υ +
          realInProof * √(2 * finiteIndexInProof_14 + sc.T ^ (-10 : ℤ)) + sc.T ^ (-10 : ℤ) := by
  obtain ⟨c₁, h₁⟩ := MaxCandidateOrderCondition.existsValuationSubringAlgebraic_3 hH
  obtain ⟨c₂, h₂⟩ := MaxCandidateOrderCondition.existsValuationSubringAlgebraic_4 hH
  obtain ⟨c₃, h₃⟩ := MaxCandidateOrderCondition.existsValuationSubringAlgebraic_11 (L := L)
  refine ⟨max 1000 (max c₁ (max c₂ c₃)), le_max_left _ _, ?_⟩
  intro c hc cF hcF w sc g realInProof σ p κ _ _ K ν _ _ AlgebraicNumbersImpl _ a bindInProof Λ hBindLeSubmoduleZMod hok hν X hX hΦ pos hinj hpos ω _ W indepInProof_38 hSingleIdentity_9
    hValueEqZero_44 u hu t ht finiteIndexInProof_14 υ hONonneg_3 hyuImpl hArithmeticIdentity
  have hG : MaxCandidateOrderCondition.ValuationSubringAlgebraicNumbersNe K AlgebraicNumbersImpl a Λ X pos ω W := ⟨hBindLeSubmoduleZMod, hok, hν, hX, hΦ, hinj, indepInProof_38, hSingleIdentity_9, hValueEqZero_44⟩
  obtain ⟨k, TrdegSubmoduleCondition, BallEvalCondition, hk, hAddIdentity_12, hBX, hBMemW, hGt_11, hRangeGt⟩ := MaxCandidateOrderCondition.locEqPos hG
  obtain ⟨nonnegativeGt, hMulHeight_2, hdy, uInProof_2, distInProof_15, hyCImpl⟩ :=
    h₁ c (by omega) cF hcF w sc g realInProof σ p κ K ν AlgebraicNumbersImpl a bindInProof Λ X pos ω W hG k TrdegSubmoduleCondition BallEvalCondition hk hAddIdentity_12 hBX hBMemW hGt_11 hRangeGt
  obtain ⟨huF, hRes_8, hdu, huX, hContDiffAtIdentity_4, hunImpl⟩ :=
    h₂ c (by omega) cF hcF w sc g realInProof σ p κ K ν AlgebraicNumbersImpl a bindInProof Λ X pos ω W hG k TrdegSubmoduleCondition BallEvalCondition hk hAddIdentity_12 hBX hBMemW hGt_11 hRangeGt hpos u hu
  obtain ⟨hFn, han, he, hCardEqBy⟩ :=
    h₃ c (by omega) cF hcF w sc g realInProof σ p κ K ν AlgebraicNumbersImpl a bindInProof Λ X pos ω W hG BallEvalCondition hBMemW t ht
  obtain ⟨constantHImpl, artinLSeriesCutOutInWeight_3, C, hCm, hC, hκ, isometryInProof_10, hConstantHTopIdentity, distInProof_14, hFa⟩ := MaxCandidateOrderCondition.topIdentity_28 hG hk hAddIdentity_12 hBX hBMemW hGt_11 hRangeGt t ht
  have hg : Isometry (fun z : (w.A.res p.1.P).M.F => k • z) := isometry_smul _ k
  have prodMulDistribHprod : ∀ x x' : (w.A.res p.1.P).M.F, k • (x ⊞₂ x') = k • x ⊞₂ k • x' := fun x x' => by
    simp only [GaussianGeometry.arithmeticActionLeftMulMatrix]; exact GaussianGeometry.subgroupEquivNatAbsEq_2 _ k x x'
  have h0 : k • (0 : (w.A.res p.1.P).M.F) = 0 := by
    simp only [GaussianGeometry.arithmeticActionLeftMulMatrix]; exact GaussianGeometry.existsFilter _ k
  have hResIdentity_15 := MaxCandidateOrderCondition.topInProof_15 (w.A.res p.1.P) BallEvalCondition
  have hResIdentity_13 := MaxCandidateOrderCondition.topInProof_15 (w.A.res p.1.P) TrdegSubmoduleCondition
  have hFV : L2Filtration.PairingsCancelOnSteps (BallEvalCondition.top (w.A.res p.1.P)) (BallEvalCondition.existsCharZeroIsAlgClosed (w.A.res p.1.P)) 0 := by
    rw [hResIdentity_15.sEqStep]; simp
  have submoduleInProof_687 : L2Filtration.IsOpposite (0 : (w.A.res p.1.P).M.F) 0 := by unfold L2Filtration.IsOpposite; simp
  have hAbsLeIdentity_3 : conePairing (w.resInProof p (Λ.mvPolynomialEqAeval X)) u ≤ conePairing u (k • w.resInProof p (Λ.mvPolynomialEqAeval X)) + finiteIndexInProof_14 := by rw [uInProof_2]; exact hyuImpl
  have hdist := OrderLinearOrderCondition.distLeAdd_33 (fun z => k • z) hg prodMulDistribHprod h0 hResIdentity_15 nonnegativeGt huF constantHImpl hMulHeight_2 hRes_8 hdy hdu hAbsLeIdentity_3
  have isometryInProof_9 := MaxCandidateOrderCondition.topInProof_24 _ TrdegSubmoduleCondition (MaxCandidateOrderCondition.topInProof_24 _ TrdegSubmoduleCondition distInProof_15 huX) hConstantHTopIdentity
  have hC' : artinLSeriesCutOutInWeight_3 ⊞₂ C = 0 ⊞₂ BallEvalCondition.top (w.A.res p.1.P) := by rw [xIdentity]; exact hC
  have hcap := OrderLinearOrderCondition.matrixLeDist_7 (fun z => k • z) hg prodMulDistribHprod h0 (H := 0) (υ := υ) hResIdentity_15 nonnegativeGt huF constantHImpl hResIdentity_13 isometryInProof_9 isometryInProof_10
    distInProof_14 hC' hFV submoduleInProof_687 hFa (hyCImpl C hCm) (hContDiffAtIdentity_4 C hCm) (by simp) (by simp) hMulHeight_2.le hRes_8.le hκ (by simp) hArithmeticIdentity
  have hRealBound_5 : (0 : ℝ) ≤ realInProof := by linarith [K.hRealBound]
  have hy3Impl : radius (w.resInProof p (Λ.mvPolynomialEqAeval X)) ≤ realInProof ^ 3 := by
    rw [(w.resIdentity_2 p (Λ.mvPolynomialEqAeval X)).2]
    have h0Impl : 0 ≤ radius (Λ.mvPolynomialEqAeval X) := by simp [radius]
    exact (pow_le_pow_iff_left₀ h0Impl (by positivity) two_ne_zero).1 (by rw [← pow_mul]; simpa using hΦ)
  have nb : ∀ x y : (w.A.res p.1.P).M.F, radius (x ⊞₂ y) ≤ radius x + radius y := fun x y => by
    have h := dist_triangle (x ⊞₂ y) x 0
    rw [dist_comm (x ⊞₂ y) x, distIdentity_4] at h
    have e1 : radius (x ⊞₂ y) = dist (x ⊞₂ y) 0 := rfl
    have e2 : radius x = dist x 0 := rfl
    linarith
  have hP1 := nb (w.resInProof p (Λ.mvPolynomialEqAeval X) ⊞₂ u) (BallEvalCondition.top (w.A.res p.1.P))
  have hP2 := nb (w.resInProof p (Λ.mvPolynomialEqAeval X)) u
  have he0 : 0 ≤ sc.e := by linarith [dist_nonneg.trans hdy]
  have hValueNonneg_150 : 0 ≤ (Fintype.card κ : ℝ) * (2 * binEntropyBound (sc.τ / 4) sc.T) := by unfold binEntropyBound; positivity
  have hRes_5 : 0 ≤ radius u := by simp [radius]
  exact yLeMatrix dist_nonneg hdist hcap he0 (by nlinarith) (by nlinarith) han (by simp [radius]) he hCardEqBy hValueNonneg_150

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
