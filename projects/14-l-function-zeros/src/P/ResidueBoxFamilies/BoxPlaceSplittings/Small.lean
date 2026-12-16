module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.GaloisReductionEstimates.EquivariantFamilies.SubmoduleMatrix2
import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

namespace InvLeInvMulLtMulTheory

theorem submoduleMatrix_45 {Γ Δ : Type} {Y : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (h : IsDeterminedBy Y Z) {y : w.A.M.F} (hy : IsFixedByStabilizer Y y) :
    IsFixedByStabilizer Z y := by
  intro r hr
  apply hy r
  funext ω
  exact h _ _ (congrFun hr ω)

theorem submoduleMatrix_12 {Γ : Type} (Z : MixedSampleSpace → Γ) : IsFixedByStabilizer Z (0 : w.A.M.F) := fun r _ => valueEqZero_4 r

theorem spanLeCard (u v : w.A.M.F) : radius (u ⊞₂ v) ≤ radius u + radius v := by
  have h := distBound u v 0 0
  rw [boxEqTop] at h
  exact h

theorem small (T e : ℝ) (hT : (10 : ℝ) ^ 5000 ≤ T) (he : e ≤ T ^ (-20 : ℝ)) :
    100 * e * T ≤ 1 ∧ 100 * e * T + 3 * √T / T ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hT0Impl : (0 : ℝ) < T := lt_of_lt_of_le one_pos coefficientNormInProof
  set u := T ^ (1 / 6 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hT0Impl _
  have hUBound_2 : u ^ 6 = T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num
  have hPowIdentity_60 : 1000 ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h1 : u ^ 6 < 1000 ^ 6 := pow_lt_pow_left₀ hlt hu0.le (by norm_num)
    have memComplSingletonIff_4 : (1000 : ℝ) ^ 6 ≤ 10 ^ 5000 :=
      calc (1000 : ℝ) ^ 6 = 10 ^ 18 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h6Impl : (10 : ℝ) ^ 5000 ≤ u ^ 6 := hUBound_2 ▸ hT
    exact absurd (h1.trans_le (memComplSingletonIff_4.trans h6Impl)) (lt_irrefl _)
  have hsq : √T = u ^ 3 := by
    rw [← hUBound_2, show u ^ 6 = (u ^ 3) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hErrBound : T ^ (-((1 / 3 : ℝ) ^ 1)) = (u ^ 2)⁻¹ := by
    rw [show ((1 / 3 : ℝ)) ^ 1 = 1 / 3 by norm_num, Real.rpow_neg hT0Impl.le]
    congr 1
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num
  have heImpl : T ^ (-20 : ℝ) = (u ^ 120)⁻¹ := by
    rw [Real.rpow_neg hT0Impl.le]
    congr 1
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num
  rw [heImpl] at he
  rw [hErrBound, hsq, ← hUBound_2]
  have hu1 : (1 : ℝ) ≤ u := le_trans (by norm_num) hPowIdentity_60
  have h10Impl : u ^ 10 ≤ u ^ 120 := pow_le_pow_right₀ hu1 (by norm_num)
  have h9Impl : u ^ 6 * (1000 * u ^ 3) ≤ u ^ 120 := by
    have : u ^ 6 * (1000 * u ^ 3) ≤ u ^ 6 * (u * u ^ 3) := by gcongr
    nlinarith [show u ^ 6 * (u * u ^ 3) = u ^ 10 by ring]
  have hA : e * u ^ 6 ≤ (1000 * u ^ 3)⁻¹ := by
    calc e * u ^ 6 ≤ (u ^ 120)⁻¹ * u ^ 6 := by gcongr
      _ ≤ (1000 * u ^ 3)⁻¹ := by
        rw [inv_mul_eq_div, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        linarith
  have hB : 3 * u ^ 3 / u ^ 6 = 3 * (u ^ 3)⁻¹ := by
    field_simp
  have hC : (u ^ 3)⁻¹ ≤ (u ^ 2)⁻¹ / 1000 := by
    rw [div_eq_mul_inv, ← mul_inv, inv_le_inv₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hu0 2]
  have hD : (1000 * u ^ 3)⁻¹ = (u ^ 3)⁻¹ / 1000 := by
    field_simp
  rw [hD] at hA
  have h2 : 0 ≤ (u ^ 2)⁻¹ := by positivity
  constructor
  · have : (u ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
    nlinarith
  · rw [hB]
    nlinarith

theorem algLeCard {T : ℝ} (hTBound_2 : (100 : ℝ) ≤ T) : T ^ (1 / 1000 : ℝ) ≤ T / 2 := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (by norm_num) hTBound_2
  have hT0Impl : (0 : ℝ) < T := lt_of_lt_of_le one_pos coefficientNormInProof
  have h1 : T ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  rw [← Real.sqrt_eq_rpow] at h1
  have hs := Real.sq_sqrt hT0Impl.le
  have hs0 := Real.sqrt_nonneg T
  have h2 : 2 ≤ √T := by
    by_contra hc2Impl
    push_neg at hc2Impl
    have h4 := mul_lt_mul'' hc2Impl hc2Impl hs0 hs0
    have h5 : √T ^ 2 < 4 := by rw [sq]; linarith
    rw [hs] at h5
    linarith
  nlinarith [mul_nonneg hs0 (sub_nonneg.2 h2)]

theorem matrixIdentity_82 {κ : Type} [Fintype κ] {Γ : κ → Type} {submoduleExpIdentity_31 : ∀ k, MixedSampleSpace → Γ k} (hX : MutuallyIndependent submoduleExpIdentity_31)
    {x x' : κ → w.A.M.F} (hx : ∀ k, x k ∈ submoduleMatrix_14 w.A (submoduleExpIdentity_31 k)) (hx' : ∀ k, x' k ∈ submoduleMatrix_14 w.A (submoduleExpIdentity_31 k)) :
    conePairing (boxSum Finset.univ x) (boxSum Finset.univ x') = ∑ k, conePairing (x k) (x' k) := by
  obtain ⟨-, -, hip, -⟩ := matrixConditionEqDist (W := w.A.toGaussianGeometry) (Z' := fun _ : MixedSampleSpace => ()) hX
    (AbsSubLeExpectEqSumDivCardTheory.indepGt (Loc.productSubmodules hX.1)) (fun k => submoduleMatrix_19 w.A (submoduleExpIdentity_31 k))
    (fun k y hy => ⟨matrixCondition_2 hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (submoduleMatrix_12 (w := w) _) (submoduleMatrix_12 (w := w) _)
  simpa using hip

theorem nBound_12 (N : ℕ) : √(N : ℝ) ≤ N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ N := by exact_mod_cast h
    have hs := Real.sq_sqrt (le_trans zero_le_one h1)
    have hs0 := Real.sqrt_nonneg (N : ℝ)
    nlinarith

end InvLeInvMulLtMulTheory

end ArtinLSeries.ResidueFamilyEstimates

