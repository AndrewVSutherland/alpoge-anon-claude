module

public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec
import P.GaloisPrimeEstimates.ScaleParameters.DistHS
import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies.MeasureTheoryBigOperatorsTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations ArtinLSeries.ShiftedCoefficientFamilies

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

private theorem powLtOne_8 {G Λ coreInProof_107 coreInProof_109 : ℝ} (hG : 100 ≤ G) (hΛ : G ^ 100 ≤ Λ) (hε : coreInProof_107 + coreInProof_109 ≤ 1 / 2) :
    coreInProof_107 + coreInProof_109 + 1 / 8 + (G ^ 30 + G ^ 30 + 2000 * (2 * G ^ 4) * (2 * (2 * G ^ 4) / (1 / G))) /
        (1 / (16 * G ^ 6) * Λ) < 1 := by
  have hG0Impl : 0 < G := by linarith
  have hValueNonneg_23 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hden : 0 < 1 / (16 * G ^ 6) * Λ := by positivity
  have e1 : 2000 * (2 * G ^ 4) * (2 * (2 * G ^ 4) / (1 / G)) = 16000 * G ^ 9 := by field_simp; ring
  have hPowEqPowLePowRight_58 : (16000 : ℝ) ≤ G ^ 21 := by
    have : (100 : ℝ) ^ 21 ≤ G ^ 21 := pow_le_pow_left₀ (by norm_num) hG 21
    norm_num at this ⊢; linarith
  have hPowEqBy_346 : (192 : ℝ) ≤ G ^ 64 := by
    have : (100 : ℝ) ^ 64 ≤ G ^ 64 := pow_le_pow_left₀ (by norm_num) hG 64
    norm_num at this ⊢; linarith
  have hnum : G ^ 30 + G ^ 30 + 16000 * G ^ 9 ≤ 3 * G ^ 30 := by
    have : 16000 * G ^ 9 ≤ G ^ 21 * G ^ 9 := mul_le_mul_of_nonneg_right hPowEqPowLePowRight_58 (by positivity)
    have e : G ^ 21 * G ^ 9 = G ^ 30 := by ring
    linarith
  have hValuationIdentity : (G ^ 30 + G ^ 30 + 2000 * (2 * G ^ 4) * (2 * (2 * G ^ 4) / (1 / G))) /
      (1 / (16 * G ^ 6) * Λ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hden, e1]
    have h1 : 1 / 4 * (1 / (16 * G ^ 6) * Λ) = Λ / (64 * G ^ 6) := by field_simp; ring
    rw [h1, le_div_iff₀ (by positivity)]
    have h2 : 3 * G ^ 30 * (64 * G ^ 6) = 192 * G ^ 36 := by ring
    have h3 : 192 * G ^ 36 ≤ G ^ 64 * G ^ 36 := mul_le_mul_of_nonneg_right hPowEqBy_346 (by positivity)
    have h4 : G ^ 64 * G ^ 36 = G ^ 100 := by ring
    nlinarith [mul_le_mul_of_nonneg_right hnum (show (0 : ℝ) ≤ 64 * G ^ 6 by positivity)]
  linarith

private theorem logLeMax {T G : ℝ} (hT : 1000 ≤ T) (hIndepGt : T ≤ G) : 9 / G ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have hT0Impl : 0 < T := by linarith
  set t := T ^ (1 / 3 : ℝ) with ht
  have ht0Impl : 0 < t := Real.rpow_pos_of_pos hT0Impl _
  have coefficientNormMvPolynomial : T = t ^ 3 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]; norm_num
  have hneg : T ^ (-((1 / 3 : ℝ) ^ 1)) = t⁻¹ := by
    rw [pow_one, Real.rpow_neg hT0Impl.le]
  have h10Impl : (10 : ℝ) ≤ t := by
    have h := Real.rpow_le_rpow (by norm_num) hT (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    have e : (1000 : ℝ) ^ (1 / 3 : ℝ) = 10 := by
      rw [show (1000 : ℝ) = (10 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [e] at h
    exact h
  rw [hneg]
  have hG0Impl : 0 < G := by linarith
  calc 9 / G ≤ 9 / T := div_le_div_of_nonneg_left (by norm_num) hT0Impl hIndepGt
    _ = 9 / t ^ 3 := by rw [coefficientNormMvPolynomial]
    _ ≤ t⁻¹ := by
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ ht0Impl]
      have h9Impl : (9 : ℝ) ≤ t ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h9Impl ht0Impl.le]

theorem maxBoundLeTrans {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) {τ' : ℝ} (hτ : 0 < τ')
    (tendstoAtTop_25 : τ' ≤ sc.τ) (cardInProof_127 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {ξ y : FamImpl w (∀ α, ZMod (q α))} {famZMod_39 matrixIndicatorIdentity : ℝ} (rationalPoint_11 : FamilyOperations.RationalPointInProof ξ (sc.G ^ 4) (sc.G ^ 30) famZMod_39)
    (hyR : FamilyOperations.RationalPointInProof y (sc.G ^ 4) (sc.G ^ 30) matrixIndicatorIdentity)
    {primesSubmodule_3 yp : ∀ P : Nat.Primes, (MixedSampleSpace → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} {coreInProof_107 coreInProof_109 δ₀ : ℝ}
    (hε : coreInProof_107 + coreInProof_109 ≤ 1 / 2) (hξ : FullImpl.ArithmeticSearchHeightsCondition sc τ' ξ primesSubmodule_3 coreInProof_107) (hy : FullImpl.ArithmeticSearchHeightsCondition sc τ' y yp coreInProof_109)
    (hD : sc.ω.EvalGtNcardCondition (1 / 8) fun P =>
      ∀ E : MixedSampleSpace → σ → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal E → dist (primesSubmodule_3 P E) (yp P E) ≤ δ₀) :
    CondSuccCondition ξ y (δ₀ + coreInProof_107 + coreInProof_109 + 2 * famZMod_39 + 2 * matrixIndicatorIdentity + ResidueFamilyEstimates.oneInProof sc 1) := by
  intro X hX
  have hG : 100 ≤ sc.G := sc.tEqLeSelfPowLe.trans sc.maxBound
  have hG0Impl : 0 < sc.G := by linarith
  have hT0Impl : 0 < sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hτ1 : τ' ≤ 1 := by
    refine tendstoAtTop_25.trans (le_trans sc.hPowBound_2 (pow_le_one₀ (div_nonneg sc.valuePos.le hT0Impl.le) ?_))
    rw [div_le_one hT0Impl]
    exact sc.addLeLog.trans (by rw [div_le_iff₀ hT0Impl]; nlinarith [sc.tEqLeSelfPowLe])
  have hallImpl := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (hξ X hX) (hy X hX)) hD
  have hred : sc.ω.EvalGtNcardCondition (coreInProof_107 + coreInProof_109 + 1 / 8) fun P =>
      dist (w.A.reduceFiltration P (ξ.Y X)) (w.A.reduceFiltration P (y.Y X)) ≤ δ₀ + coreInProof_107 + coreInProof_109 := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω hallImpl le_rfl fun P hP h => ?_
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hPY : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (sc.existsComputableEffectiveCase P hP).2 _
    have hMultiplicityEqBy : ∀ α, 10 * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) ≤ τ' * q α := fun α => by
      push_cast; linarith [hq α]
    have hm : ∀ α, (P : ℕ) ^ sc.n ≤ q α := fun α => by
      have h0 : τ' * q α ≤ q α := mul_le_of_le_one_left (Nat.cast_nonneg _) hτ1
      have : ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) ≤ q α := by
        have := hMultiplicityEqBy α
        have hc : (0 : ℝ) ≤ (((P : ℕ) ^ sc.n : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      exact_mod_cast this
    obtain ⟨E, squarefreeInProof_10, hValuePos_60⟩ := zModLePow_2 (X := fun α o => X o α) hX hm
    have hpr : ∀ α, eventProbability (fun o => (fun o α => E α o) o α ≠
        submoduleInProof_2 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ τ' := fun α => by
      refine (hValuePos_60 α).trans ?_
      have hq0Impl : (0 : ℝ) < q α := by
        have := (NeZero.ne (q α)); positivity
      rw [div_le_iff₀ hq0Impl]
      have := hMultiplicityEqBy α
      have hc : (0 : ℝ) ≤ (((P : ℕ) ^ sc.n : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have d1 := h1 (fun o α => E α o) squarefreeInProof_10 hpr
    have d2 := h2 (fun o α => E α o) squarefreeInProof_10 hpr
    have d3 := h3 (fun o α => E α o) squarefreeInProof_10
    have hDistEqBy_13 : dist ((w.core P).evalEqZero_2 (primesSubmodule_3 P fun o α => E α o)) ((w.core P).evalEqZero_2 (yp P fun o α => E α o)) ≤ δ₀ := by
      rw [(w.core P).isometryInProof.dist_eq]; exact d3
    have t := dist_triangle4 (w.A.reduceFiltration P (ξ.Y X)) ((w.core P).evalEqZero_2 (primesSubmodule_3 P fun o α => E α o))
      ((w.core P).evalEqZero_2 (yp P fun o α => E α o)) (w.A.reduceFiltration P (y.Y X))
    rw [dist_comm ((w.core P).evalEqZero_2 (yp P fun o α => E α o))] at t
    linarith
  have hS : sc.G ^ 4 + 2 * (1 / sc.G) ≤ 2 * sc.G ^ 4 := by
    have h1 : 1 / sc.G ≤ 1 := by rw [div_le_one hG0Impl]; linarith
    have h2 : (2 : ℝ) ≤ sc.G ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hG 4]
    linarith
  have key := w.distLeSqrt (δ := 1 / sc.G) (S := 2 * sc.G ^ 4) (K := 1 / (16 * sc.G ^ 6))
    (rationalPoint_11 X hX) (hyR X hX) (by positivity) hS hS (by positivity) sc.ω hred (powLtOne_8 hG hΛ hε)
  have hsq : Real.sqrt (8 * (2 * sc.G ^ 4) * (1 / (16 * sc.G ^ 6))) = 1 / sc.G := by
    rw [show 8 * (2 * sc.G ^ 4) * (1 / (16 * sc.G ^ 6)) = (1 / sc.G) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  have coefficientNormMvPolynomial : (1000 : ℝ) ≤ sc.T := le_trans ((by norm_num : (1000 : ℝ) ≤ 10 ^ 3).trans
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) hscImpl.1
  have hErrBound := logLeMax coefficientNormMvPolynomial sc.maxBound
  have e : ResidueFamilyEstimates.oneInProof sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  rw [hsq] at key
  rw [e]
  have intermediateFieldIndepConditionMap : 9 / sc.G = 9 * (1 / sc.G) := by ring
  linarith

end ArtinLSeries.ShiftedCoefficientFamilies.MeasureTheoryBigOperatorsTheory_2
