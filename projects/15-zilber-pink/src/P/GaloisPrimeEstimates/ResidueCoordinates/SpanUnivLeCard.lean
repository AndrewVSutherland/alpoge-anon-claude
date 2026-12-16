module
public import P.GaloisPrimeEstimates.ResidueCoordinates.Quantitative
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.AddMonoidAlgebraCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {lab : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → DepTauCardDepData g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.AtTopMeasureCondition sc lab (q α) (S α).of_applyInProof}
  {p : valuationSubringInProof L} {s : σ → ℝ} {cS : ℕ}

theorem spanUnivLeCard_2 (ST : LabNeZeroOfApplyScData w sc g lab S hi q J p s cS)
    (xInProof_13 : ∀ α, (S α).BelowInProof (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (realInProof_68 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T)
    (U : ∀ α, MixedSampleSpace → expIdentity w.D (ST.hLogBound_2 α)) (hU : IsUniformLocal fun ω α => U α ω)
    (Y : ∀ α, MixedSampleSpace → expIdentity w.D (ST.D α * ST.h ^ 2)) (hY : IsUniformLocal fun ω α => Y α ω)
    (Z : MixedSampleSpace → ∀ α, expIdentity w.D (q α)) (hZImpl : IsUniformLocal Z) :
    radius ((w.spanUniv_6 ST.lab_2 (fun α => (s α).toNNReal) U ⊞₂ w.spanUniv_6 ST.MatrixSuccCondition (fun α => (s α).toNNReal) Y) ⊞₂
            normLeBoundedContinuousFunction w.W (fun α ω => Z ω α) (fun α => (s α).toNNReal)) ≤
      10 * s₀ * √(Fintype.card σ * z) := by
  obtain ⟨h1, h2⟩ := spanUnivLeCard ST xInProof_13 hf hP hσ hs hs₀ realInProof_68 hq hz U hU Y hY
  set s' : σ → ℝ≥0 := fun α => (s α).toNNReal with cRkInProof
  have hs' : ∀ α, (s' α : ℝ) ≤ s₀ := fun α => by
    exact_mod_cast Real.toNNReal_le_iff_le_coe.2 (hs₀ α)
  have hZ' : IsUniformLocal fun ω α => (fun α ω => Z ω α) α ω := hZImpl
  obtain ⟨hXIdentity_5, hI⟩ := iffCardSubmoduleIndep.mp hZ'
  have hL : ∀ α, Loc (fun ω => Z ω α) := fun α => (hXIdentity_5 α).1
  have hK : ∃ a : L, a ≠ 0 ∧ a ≠ 1 := ⟨2, two_ne_zero, by
    intro h
    have h2 : ((2 : ℕ) : L) = ((1 : ℕ) : L) := by exact_mod_cast h
    exact absurd (Nat.cast_injective h2) (by norm_num)⟩
  have hm2Impl : radius (normLeBoundedContinuousFunction w.W (fun α ω => Z ω α) s') ^ 2 ≤ (s₀ : ℝ) ^ 2 * (Fintype.card σ * z) := by
    rw [← matrixEqPow, matrixEqAdd w.W hK hI hL s' s']
    calc ∑ α, (s' α : ℝ) * s' α * H (fun ω => Z ω α) ≤ ∑ _α : σ, (s₀ : ℝ) * s₀ * z := by
          refine Finset.sum_le_sum fun α _ => ?_
          have hH : H (fun ω => Z ω α) = (Fintype.card w.D : ℝ) * Real.log (q α) := by
            rw [(hXIdentity_5 α).H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
          have hH0 : 0 ≤ H (fun ω => Z ω α) := by
            rw [hH]; exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
          have hss : (s' α : ℝ) * s' α ≤ s₀ * s₀ :=
            mul_le_mul (hs' α) (hs' α) (s' α).2 s₀.2
          exact mul_le_mul hss (hH ▸ hq α) hH0 (mul_nonneg s₀.2 s₀.2)
      _ = (s₀ : ℝ) ^ 2 * (Fintype.card σ * z) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hm : radius (normLeBoundedContinuousFunction w.W (fun α ω => Z ω α) s') ≤ s₀ * √(Fintype.card σ * z) := by
    calc radius (normLeBoundedContinuousFunction w.W (fun α ω => Z ω α) s')
        = √(radius (normLeBoundedContinuousFunction w.W (fun α ω => Z ω α) s') ^ 2) := (Real.sqrt_sq (valueNonneg _)).symm
      _ ≤ √((s₀ : ℝ) ^ 2 * (Fintype.card σ * z)) := Real.sqrt_le_sqrt hm2Impl
      _ = s₀ * √(Fintype.card σ * z) := by
          rw [Real.sqrt_mul (sq_nonneg _)]
          congr 1
          exact Real.sqrt_sq s₀.2
  have hsq2 : √(2 * Fintype.card σ * z) ≤ 2 * √(Fintype.card σ * z) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have : √(2 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
  have hR : 0 ≤ (s₀ : ℝ) * √(Fintype.card σ * z) := mul_nonneg s₀.2 (Real.sqrt_nonneg _)
  have hCardEqBy_36 : (s₀ : ℝ) * √(2 * Fintype.card σ * z) ≤ 2 * (s₀ * √(Fintype.card σ * z)) := by
    calc (s₀ : ℝ) * √(2 * Fintype.card σ * z) ≤ s₀ * (2 * √(Fintype.card σ * z)) :=
          mul_le_mul_of_nonneg_left hsq2 s₀.2
      _ = 2 * (s₀ * √(Fintype.card σ * z)) := by ring
  calc _ ≤ radius (w.spanUniv_6 ST.lab_2 s' U ⊞₂ w.spanUniv_6 ST.MatrixSuccCondition s' Y) + radius (normLeBoundedContinuousFunction w.W (fun α ω => Z ω α) s') :=
        ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition.spanLeCard _ _
    _ ≤ (radius (w.spanUniv_6 ST.lab_2 s' U) + radius (w.spanUniv_6 ST.MatrixSuccCondition s' Y)) + radius (normLeBoundedContinuousFunction w.W (fun α ω => Z ω α) s') := by
        gcongr; exact ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition.spanLeCard _ _
    _ ≤ 10 * s₀ * √(Fintype.card σ * z) := by linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
