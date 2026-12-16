module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ResidueField
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.PowEqRange
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.IndicatorOfNotMemIfNeg

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.MLeNIsGaloisTheory.IsGaloisMeasureTheoryTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : LocalResolutionData L}

theorem logIdentity_52 (x : (L ≃ₐ[ℚ] L) × ℕ) : E.logInProof_8 (E.logInProof_8 x) = E.logInProof_8 x := by
  have hm : 0 < E.m₁ := E.hOneBound_2
  have hq : (E.intermediateFieldAlgebraicClosure - 1 - (E.logInProof_8 x).2) / E.m₁ = 0 := by
    show (E.intermediateFieldAlgebraicClosure - 1 - (x.2 + (E.intermediateFieldAlgebraicClosure - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁ = 0
    rw [← Nat.sub_sub]
    generalize E.intermediateFieldAlgebraicClosure - 1 - x.2 = a
    apply Nat.div_eq_of_lt
    have h1 := Nat.div_add_mod a E.m₁
    have h2 := Nat.mod_lt a hm
    rw [mul_comm] at h1
    generalize a / E.m₁ * E.m₁ = t at h1 ⊢
    omega
  rw [show E.logInProof_8 (E.logInProof_8 x) = (E.frameInProof⁻¹ ^ ((E.intermediateFieldAlgebraicClosure - 1 - (E.logInProof_8 x).2) / E.m₁) * (E.logInProof_8 x).1,
    (E.logInProof_8 x).2 + (E.intermediateFieldAlgebraicClosure - 1 - (E.logInProof_8 x).2) / E.m₁ * E.m₁) from rfl, hq]
  simp

theorem divPosMulPosLt (F : E.NeZeroSubmoduleExpIdentityMLeNData) : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.hOneBound_2
  have hq : 0 < (E.intermediateFieldAlgebraicClosure - 1 - F.i) / E.m₁ := Nat.div_pos (by have := F.fderivIdentityLtPow; omega) hm
  show F.i < F.i + (E.intermediateFieldAlgebraicClosure - 1 - F.i) / E.m₁ * E.m₁
  have h := Nat.mul_pos hq hm
  generalize (E.intermediateFieldAlgebraicClosure - 1 - F.i) / E.m₁ * E.m₁ = t at h ⊢
  omega

theorem residueIdentityEqPow (F : E.NeZeroSubmoduleExpIdentityMLeNData) : F.residueIdentity = F.polynomialMvPolynomial + F.c := by
  funext τ k μ
  simp only [NeZeroSubmoduleExpIdentityMLeNData.residueIdentity, NeZeroSubmoduleExpIdentityMLeNData.polynomialMvPolynomial, NeZeroSubmoduleExpIdentityMLeNData.c, LocalResolutionData.coneAckMembershipNe, Pi.add_apply,
    ← Finset.sum_add_distrib, ← add_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  congr 1
  by_cases h : (τ, j) = F.V
  · have hj' := Finset.mem_range.mp hj
    have hV : E.logInProof_8 (τ, j) = (τ, j) := by
      rw [h]
      exact logIdentity_52 (F.τ, F.i)
    rw [if_pos h, add_zero, AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.logIdentity_31]
    simp only [LocalResolutionData.toNNRealInProof_13]
    by_cases hk : k < F.r
    · rw [if_pos ⟨hj', hV, hk⟩, if_pos ⟨h, hk⟩]
    · rw [if_neg (fun hc => hk hc.2.2), if_neg (fun hc => hk hc.2)]
  · have h0 : E.toNNRealInProof_13 F.σ F.r F.V τ j k = 0 := by
      simp only [LocalResolutionData.toNNRealInProof_13]
      rw [if_neg (fun hc => h hc.1)]
    rw [if_neg h, h0, zero_add]

theorem subringInProof_147 (F : E.NeZeroSubmoduleExpIdentityMLeNData) : MeasurableBddAboveCarrier.subringInProof_3 E.g F.m F.polynomialMvPolynomial := by
  unfold NeZeroSubmoduleExpIdentityMLeNData.polynomialMvPolynomial
  refine AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.subringInProof_53 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · simp only [LocalResolutionData.toNNRealInProof_13]
    split_ifs
    · exact (Real.toNNReal_le_toNNReal (div_le_one_of_le₀ (F.hMulBound k) E.A.coe_nonneg)).trans_eq
        Real.toNNReal_one
    · exact zero_le_one
  · simp only [LocalResolutionData.toNNRealInProof_13]
    by_cases hc : (τ, j) = F.V ∧ k + 1 < F.r
    · rw [if_pos hc, if_pos ⟨hc.1, by have := hc.2; omega⟩]
      exact Real.toNNReal_le_toNNReal
        (div_le_div_of_nonneg_right (F.antitoneInProof (Nat.le_succ k)) E.A.coe_nonneg)
    · rw [if_neg hc]
      exact zero_le
  · simp only [LocalResolutionData.toNNRealInProof_13]
    rw [if_neg]
    rintro ⟨_, h⟩
    have := F.r_le
    omega

theorem subringInProof_91 (F : E.NeZeroSubmoduleExpIdentityMLeNData) : MeasurableBddAboveCarrier.subringInProof_3 E.g F.m F.c := by
  unfold NeZeroSubmoduleExpIdentityMLeNData.c
  refine AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.subringInProof_53 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · split_ifs
    · exact zero_le_one
    · exact AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.oneBound_37 E F.r (fun _ _ k => F.hMulBound k) τ j k
  · split_ifs
    · exact le_rfl
    · exact AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.addBound_53 E F.r (fun _ _ => F.antitoneInProof) τ j k
  · split_ifs
    · rfl
    · exact AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.valueEqZero_107 E _ (F.r_le.trans hk) τ j

theorem subringInProof_81 (F : E.NeZeroSubmoduleExpIdentityMLeNData) : MeasurableBddAboveCarrier.subringInProof_3 E.g F.m F.y := by
  refine IsGaloisNeZeroTheory_2.subringIdealInclusion E (fun τ j => ?_)
  simp only [artinLSeriesLocalResolutionData]
  split_ifs
  · exact F.valuationLeOne_2.trans F.r_le
  · exact Nat.zero_le _

theorem subringInProof_113 (F : E.NeZeroSubmoduleExpIdentityMLeNData) : MeasurableBddAboveCarrier.subringInProof_3 E.g F.m F.s := by
  refine IsGaloisNeZeroTheory_2.subringIdealInclusion E (fun τ j => ?_)
  have hV := divPosMulPosLt F
  have hf := F.valuationLeOne_2
  have hr := F.r_le
  simp only [Pi.add_apply, artinLSeriesLocalResolutionData]
  split_ifs with h1 h2 <;> omega

end ArtinLSeries.LocalResolutionData.MLeNIsGaloisTheory.IsGaloisMeasureTheoryTheory

end
