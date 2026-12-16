module
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import P.ResidueConePoints.ProfileSpans.SpanRangeIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem binEntropyLePow {τ : ℝ} (h₀ : 0 ≤ τ) (h₁ : τ ≤ 1) : Real.binEntropy τ ≤ 3 * τ ^ ((3 : ℝ) / 4) := by
  rcases h₀.eq_or_lt with rfl | hτ
  · simp
  have ltTransPolynomialIdentityLt : τ ^ ((3 : ℝ) / 4) = τ * τ ^ (-(1 : ℝ) / 4) := by
    rw [show (3 : ℝ) / 4 = 1 + (-(1 : ℝ) / 4) by norm_num, Real.rpow_add hτ, Real.rpow_one]
  have hneg : 0 < τ ^ (-(1 : ℝ) / 4) := Real.rpow_pos_of_pos hτ _
  have he : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have differentiableOnEqExp : -Real.log τ ≤ 2 * τ ^ (-(1 : ℝ) / 4) := by
    have h := Real.log_le_sub_one_of_pos (x := τ ^ (-(1 : ℝ) / 4) / Real.exp 1) (by positivity)
    rw [Real.log_div hneg.ne' (Real.exp_pos 1).ne', Real.log_exp, Real.log_rpow hτ] at h
    have hd : τ ^ (-(1 : ℝ) / 4) / Real.exp 1 ≤ τ ^ (-(1 : ℝ) / 4) / 2 :=
      div_le_div_of_nonneg_left hneg.le (by norm_num) he
    nlinarith
  have hA : -(τ * Real.log τ) ≤ 2 * τ ^ ((3 : ℝ) / 4) := by
    rw [ltTransPolynomialIdentityLt]; nlinarith
  have hB : -((1 - τ) * Real.log (1 - τ)) ≤ τ := by
    rcases h₁.eq_or_lt with rfl | hlt
    · simp
    have h1 : 0 < 1 - τ := by linarith
    have h2 := Real.one_sub_inv_le_log_of_pos h1
    have h3 : (1 - τ) * (1 - (1 - τ)⁻¹) = -τ := by field_simp; ring
    nlinarith
  have hC : τ ≤ τ ^ ((3 : ℝ) / 4) := by
    have := Real.rpow_le_rpow_of_exponent_ge hτ h₁ (show (3 : ℝ) / 4 ≤ 1 by norm_num)
    simpa using this
  have hdefImpl : Real.binEntropy τ = -(τ * Real.log τ) + -((1 - τ) * Real.log (1 - τ)) := by
    simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog]; ring
  rw [hdefImpl]; linarith

theorem mulLePow_5 {S τ' h : ℝ} (hS : 100 ≤ S) (isSymmInProof_32 : 0 ≤ τ') (hτ : τ' ≤ 5 * rankLeMinpoly S) (hh₀ : 0 ≤ h)
    (hh : h ≤ S) : 4 * S * S * toFunToLex τ' h ≤ S⁻¹ ^ 4 := by
  have hSp : 0 < S := by linarith
  set u := S⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 hSp
  have hu1 : u ≤ 1 / 100 := by rw [hu]; exact inv_le_of_inv_le₀ (by norm_num) (by simpa using hS)
  have factInProof_2 : S = u⁻¹ := by rw [hu, inv_inv]
  have hSupportedEqBy : τ' ≤ 5 * u ^ 20 := by simpa [rankLeMinpoly, hu] using hτ
  have hr : τ' ^ ((3 : ℝ) / 4) ≤ 5 * u ^ 15 := by
    calc τ' ^ ((3 : ℝ) / 4) ≤ (5 * u ^ 20) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow isSymmInProof_32 hSupportedEqBy (by norm_num)
      _ = 5 ^ ((3 : ℝ) / 4) * u ^ 15 := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast u 20, ← Real.rpow_mul hu0.le]
        norm_num
      _ ≤ 5 * u ^ 15 := by
        gcongr
        calc (5 : ℝ) ^ ((3 : ℝ) / 4) ≤ 5 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 5 := Real.rpow_one 5
  have intermediateFieldAdjoin_53 : τ' * h ≤ 5 * u ^ 19 := by
    calc τ' * h ≤ 5 * u ^ 20 * S := mul_le_mul hSupportedEqBy hh hh₀ (by positivity)
      _ = 5 * u ^ 19 := by rw [factInProof_2]; field_simp
  have hPowIdentity_10 : u ^ 19 ≤ u ^ 15 / 5 := by
    have : u ^ 4 ≤ 1 / 5 := by
      calc u ^ 4 ≤ (1 / 100) ^ 4 := by gcongr
        _ ≤ 1 / 5 := by norm_num
    have depInProof_131 : 0 < u ^ 15 := by positivity
    calc u ^ 19 = u ^ 15 * u ^ 4 := by ring
      _ ≤ u ^ 15 * (1 / 5) := by gcongr
      _ = u ^ 15 / 5 := by ring
  have hx : 3 * τ' ^ ((3 : ℝ) / 4) + τ' * h ≤ 16 * u ^ 15 := by nlinarith
  have hx0 : 0 ≤ 3 * τ' ^ ((3 : ℝ) / 4) + τ' * h := by positivity
  have hk : toFunToLex τ' h ≤ u ^ 6 / 4 := by
    rw [toFunToLex, Real.sqrt_le_left]
    · have h3 : u ^ 3 ≤ 1 / 256 := by
        calc u ^ 3 ≤ (1 / 100) ^ 3 := by gcongr
          _ ≤ 1 / 256 := by norm_num
      calc 3 * τ' ^ ((3 : ℝ) / 4) + τ' * h ≤ 16 * u ^ 15 := hx
        _ = 16 * u ^ 3 * u ^ 12 := by ring
        _ ≤ 16 * (1 / 256) * u ^ 12 := by gcongr
        _ = (u ^ 6 / 4) ^ 2 := by ring
    · positivity
  calc 4 * S * S * toFunToLex τ' h ≤ 4 * S * S * (u ^ 6 / 4) := by gcongr
    _ = u ^ 4 := by rw [factInProof_2]; field_simp

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem PairMemDomUpperData.distLeCard (w : PairMemDomUpperData) (P : Nat.Primes) {n : ℕ} {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, MeasurableCondition n (a α))
    {ϱ : ℝ} (hLamBound_3 : ∀ α m μ, (a α m μ : ℝ) ≤ ϱ) {E E' : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal fun o α => E α o)
    (hEImpl : IsUniformLocal fun o α => E' α o) {τ' : ℝ} (isSymmInProof_32 : 0 ≤ τ') (hτ₁ : τ' ≤ 1) (hτ : ∀ α, eventProbability (fun o => E α o ≠ E' α o) ≤ τ') :
    dist (w.lNeCard P n a E) (w.lNeCard P n a E') ≤ 4 * ϱ * Fintype.card σ * toFunToLex τ' (n * Real.log P) := by
  have hu := (iffCardSubmoduleIndep.1 hE).1
  have hu' := (iffCardSubmoduleIndep.1 hEImpl).1
  have htermImpl : ∀ α, dist (w.coneImpl P n (a α) (E α)) (w.coneImpl P n (a α) (E' α)) ≤
      4 * ϱ * toFunToLex τ' (n * Real.log P) := by
    intro α
    have hValueNonneg_43 : 0 ≤ ϱ := le_trans (a α 0 0).2 (hLamBound_3 α 0 0)
    have hk0Impl : 0 ≤ toFunToLex τ' (n * Real.log P) := Real.sqrt_nonneg _
    unfold PairMemDomUpperData.coneImpl
    split_ifs with h7
    · rw [(Core.isometryInProof _).dist_eq]
      have hm := ZeroFreeHalfPlane.Cone.distLeMul_5 (S := w.sys P h7) (ha α) (ϱ := ϱ.toNNReal)
        (fun μ _ => (Real.le_toNNReal_iff_coe_le hValueNonneg_43).2 (hLamBound_3 α 0 μ)) (hu α) (hu' α)
      rw [Real.coe_toNNReal _ hValueNonneg_43] at hm
      refine hm.trans ?_
      gcongr
      have hloc : Loc fun o => E α o - E' α o :=
        ((hu α).1.evalEqZero (hu' α).1).comp fun x : ZMod ((P : ℕ) ^ n) × ZMod ((P : ℕ) ^ n) => x.1 - x.2
      have hF := binEntropyBound_2 hloc 0
      have hpr : (eventProbability fun o => E α o - E' α o ≠ 0) = eventProbability fun o => E α o ≠ E' α o :=
        ExportDependsOnTheory.propextSubmoduleEq fun o => sub_ne_zero
      rw [hpr, ZMod.card, Nat.cast_pow, Real.log_pow] at hF
      have h0 := ExportDependsOnTheory.valueNonneg_6 (fun o => E α o ≠ E' α o)
      have h1 := ExportDependsOnTheory.oneBound_8 (fun o => E α o ≠ E' α o)
      have hb := binEntropyLePow h0 h1
      have hr : (eventProbability fun o => E α o ≠ E' α o) ^ ((3 : ℝ) / 4) ≤ τ' ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow h0 (hτ α) (by norm_num)
      have hl : 0 ≤ (n : ℝ) * Real.log P := mul_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg _)
      rw [toFunToLex]
      apply Real.sqrt_le_sqrt
      nlinarith [mul_le_mul_of_nonneg_right (hτ α) hl]
    · rw [dist_self]; positivity
  calc dist (w.lNeCard P n a E) (w.lNeCard P n a E')
      ≤ ∑ α ∈ Finset.univ, dist (w.coneImpl P n (a α) (E α)) (w.coneImpl P n (a α) (E' α)) := distBound_7 _ _ _
    _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), 4 * ϱ * toFunToLex τ' (n * Real.log P) := Finset.sum_le_sum fun α _ => htermImpl α
    _ = 4 * ϱ * Fintype.card σ * toFunToLex τ' (n * Real.log P) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end Family

theorem distLeLog_2 {K : Type} [Field K] (W : GaussianGeometry K) {Γ : Type} {Z Z' : MixedSampleSpace → Γ} (hZImpl : Loc Z)
    (hZ' : Loc Z') {N : ℕ} (hN : (Set.range Z).ncard ≤ N) (hN' : (Set.range Z').ncard ≤ N) {τ' : ℝ} (isSymmInProof_32 : 0 ≤ τ')
    (hτ₁ : τ' ≤ 1) (hτ : eventProbability (fun o => Z o ≠ Z' o) ≤ τ') :
    dist (entropyFiltration W Z) (entropyFiltration W Z') ≤ 2 * toFunToLex τ' (Real.log N) := by
  have hq : ∀ {A B : MixedSampleSpace → Γ}, Loc A → Loc B → (Set.range A).ncard ≤ N → eventProbability (fun o => A o ≠ B o) ≤ τ' →
      H (pairVariables A B) - H B ≤ 3 * τ' ^ ((3 : ℝ) / 4) + τ' * Real.log N := by
    intro A B hA hB hNoetherian hAB
    have hf := subLeBinEntropy hA hB hNoetherian
    have h0 := ExportDependsOnTheory.valueNonneg_6 (fun o => A o ≠ B o)
    have h1 := ExportDependsOnTheory.oneBound_8 (fun o => A o ≠ B o)
    have hb := binEntropyLePow h0 h1
    have hr : (eventProbability fun o => A o ≠ B o) ^ ((3 : ℝ) / 4) ≤ τ' ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h0 hAB (by norm_num)
    have hl : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    nlinarith [mul_le_mul_of_nonneg_right hAB hl]
  have hswap : H (pairVariables Z' Z) = H (pairVariables Z Z') := by
    apply le_antisymm
    · exact logIdentityCardBoundLe (hZImpl.evalEqZero hZ') fun ω ω' h => by
        simp only [pairVariables, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
    · exact logIdentityCardBoundLe (hZ'.evalEqZero hZImpl) fun ω ω' h => by
        simp only [pairVariables, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
  have h1 := hq hZImpl hZ' hN hτ
  have hτ' : eventProbability (fun o => Z' o ≠ Z o) ≤ τ' := by
    rw [ExportDependsOnTheory.propextSubmoduleEq fun o => ne_comm]; exact hτ
  have h2 := hq hZ' hZImpl hN' hτ'
  rw [hswap] at h2
  calc dist (entropyFiltration W Z) (entropyFiltration W Z') ≤ √(H (pairVariables Z Z') - H Z') + √(H (pairVariables Z Z') - H Z) := dist_entropyFiltration_le_sqrt_condEntropy_add hZImpl hZ'
    _ ≤ √(3 * τ' ^ ((3 : ℝ) / 4) + τ' * Real.log N) + √(3 * τ' ^ ((3 : ℝ) / 4) + τ' * Real.log N) :=
        add_le_add (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2)
    _ = 2 * toFunToLex τ' (Real.log N) := by rw [toFunToLex]; ring

end ZeroFreeHalfPlane
