module
public import P.DiophantineApplications.RationalDistanceSets.CorollariesCondition
import P.DiophantineApplications.RationalDistanceSets.CharZeroAlgebraicClosure

public section

noncomputable section

namespace Corollaries.IsSquareCosphericalTheory

open NumberField Height IsDedekindDomain Real AbcStatement Corollaries.CharZeroTrdegCondition MulIndicatorMulIndicatorOfMemTheory

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
private lemma addIdentity_720 {M : ℕ} [NeZero M] {e : Fin M → K} {x : K} (hx : ∀ a, x ≠ e a)
    {k : Fin M} (hk : e k ≠ e (k + 1)) :
    mvPolynomialGtBit (e k) (e (k + 1)) (e (k + 2)) x = (encardInProof_2 e x k - encardInProof_2 e x (k + 2)) /
      (encardInProof_2 e x k - encardInProof_2 e x (k + 1)) := by
  have h0 := sub_ne_zero.mpr (hx k)
  have h1 := sub_ne_zero.mpr (hx (k + 1))
  have h2 := sub_ne_zero.mpr (hx (k + 2))
  have h01Impl := sub_ne_zero.mpr hk
  simp only [encardInProof_2]
  rw [subEqMul_5 (hx k) (hx (k + 2)), subEqMul_5 (hx k) (hx (k + 1)), mvPolynomialGtBit]
  field_simp

theorem neZeroFinrank_2 : NumberFieldInjectiveCondition_3 := by
  intro K _ _ M e e' x hM he hx
  have : NeZero M := ⟨by omega⟩
  set d : ℕ := Module.finrank ℚ K
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  set u := encardInProof_2 e x
  set P := ∏ᶠ v : FinitePlace K, charZeroAlgebraicClosure (ValuationConditionValuationCondition_11 e e' x) (FinitePlace.maximalIdeal v)
  set S := ∏ᶠ v : FinitePlace K, charZeroAlgebraicClosure (ValuationConditionValuationCondition_12 e e' x) (FinitePlace.maximalIdeal v)
  have hP1 : 1 ≤ P := one_le_finprod fun _ ↦ oneBound_160 _ _
  have hS1 : 1 ≤ S := one_le_finprod fun _ ↦ oneBound_160 _ _
  have hk := kNeAdd (by omega) (M := M)
  have hu : u ≠ 0 := fun h ↦ inv_ne_zero (sub_ne_zero.mpr (hx 0)) (congrFun h 0)
  have hW : ∀ k, encardInProof_4 e x k ≠ 0 := fun k h ↦ by
    have h1 := congrFun h 1
    simp only [encardInProof_4, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply,
      sub_eq_zero, encardInProof_2, inv_inj, sub_right_inj] at h1
    exact (hk k).1 (he.1 h1)
  have hI0 : ∀ y : Fin 2 → K, ∀ v : InfinitePlace K, 0 ≤ ⨆ j, v (y j) :=
    fun y v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _
  have hinf : ∏ k, ∏ v : InfinitePlace K, (⨆ j, v (encardInProof_4 e x k j)) ^ v.mult ≤
      (2 ^ d * ∏ v : InfinitePlace K, (⨆ a, v (u a)) ^ v.mult) ^ M := by
    have h2 : (2 : ℝ) ^ d = ∏ v : InfinitePlace K, (2 : ℝ) ^ v.mult := by
      rw [Finset.prod_pow_eq_pow_sum, ← NumberField.totalWeight_eq_sum_mult,
        NumberField.totalWeight_eq_finrank]
    rw [Finset.prod_comm, h2, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
    refine Finset.prod_le_prod₀ (fun v _ ↦ Finset.prod_nonneg fun k _ ↦ pow_nonneg (hI0 _ v) _)
      fun v _ ↦ ?_
    rw [← mul_pow]
    refine (Finset.prod_le_prod₀ (fun k _ ↦ pow_nonneg (hI0 _ v) _) fun k _ ↦
      pow_le_pow_left₀ (hI0 _ v) (mulBoundInProof_242 e x v k) _).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hfin : (∏ k, ∏ᶠ v : FinitePlace K, ⨆ j, v (encardInProof_4 e x k j)) * P ^ M ≤
      (∏ᶠ v : FinitePlace K, ⨆ a, v (u a)) ^ M * S ^ 3 := by
    have hsWImpl : ∀ k, (fun v : FinitePlace K ↦ ⨆ j, v (encardInProof_4 e x k j)).HasFiniteMulSupport :=
      fun k ↦ finitePlaceHasFiniteMulSupport (hW k)
    have hsuImpl := finitePlaceHasFiniteMulSupport hu
    have hsP := finitePlaceMaximalIdeal_3 hx (ValuationConditionValuationCondition_11 e e' x) fun Q ⟨hg, _, h⟩ ↦
      h.elim (fun hp ↦ ⟨0, by
        rw [Valuation.map_sub_eq_of_lt_left _ (by rw [(hg 0).1]; exact hp)]
        exact hp.ne'⟩) fun ⟨a, ha⟩ ↦ ⟨a, ha.ne⟩
    have hsS := finitePlaceMaximalIdeal_3 hx (ValuationConditionValuationCondition_12 e e' x) fun Q ⟨_, _, a, ha⟩ ↦
      ⟨a, by simp [ha]⟩
    have hFinitePlaceIdentity_11 : (fun v : FinitePlace K ↦ ∏ k, ⨆ j, v (encardInProof_4 e x k j)).HasFiniteMulSupport :=
      Function.HasFiniteMulSupport.prod hsWImpl _
    have hFinitePlace_20 : (fun v : FinitePlace K ↦
        charZeroAlgebraicClosure (ValuationConditionValuationCondition_11 e e' x) (FinitePlace.maximalIdeal v) ^ M).HasFiniteMulSupport :=
      hsP.pow M
    have hFinitePlaceIdentity_6 : (fun v : FinitePlace K ↦ (⨆ a, v (u a)) ^ M).HasFiniteMulSupport := hsuImpl.pow M
    have hPresheafIdentity_3 : (fun v : FinitePlace K ↦
        charZeroAlgebraicClosure (ValuationConditionValuationCondition_12 e e' x) (FinitePlace.maximalIdeal v) ^ 3).HasFiniteMulSupport :=
      hsS.pow 3
    rw [prod_finprod_comm _ _ fun k _ ↦ hsWImpl k, finprod_pow hsP, finprod_pow hsuImpl, finprod_pow hsS,
      ← finprod_mul_distrib hFinitePlaceIdentity_11 hFinitePlace_20, ← finprod_mul_distrib hFinitePlaceIdentity_6 hPresheafIdentity_3]
    refine finprod_le_finprod₀ (hFinitePlaceIdentity_11.mul hFinitePlace_20)
      (fun v ↦ mul_nonneg (Finset.prod_nonneg fun k _ ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)
        (pow_nonneg (zero_le_one.trans (oneBound_160 _ _)) _))
      (hFinitePlaceIdentity_6.mul hPresheafIdentity_3) fun v ↦ ?_
    obtain ⟨Q, rfl⟩ : ∃ Q, v = FinitePlace.mk Q := ⟨_, (FinitePlace.mk_maximalIdeal v).symm⟩
    simpa only [FinitePlace.maximalIdeal_mk] using finitePlaceBound_4 hM hx Q
  have key : (∏ k, mulHeight (encardInProof_4 e x k)) * P ^ M ≤ (2 ^ d * mulHeight u) ^ M * S ^ 3 := by
    rw [Finset.prod_congr rfl fun k _ ↦ NumberField.mulHeight_eq (hW k), Finset.prod_mul_distrib,
      NumberField.mulHeight_eq hu, mul_assoc]
    calc _ ≤ (2 ^ d * ∏ v : InfinitePlace K, (⨆ a, v (u a)) ^ v.mult) ^ M *
          ((∏ᶠ v : FinitePlace K, ⨆ a, v (u a)) ^ M * S ^ 3) :=
          mul_le_mul hinf hfin (mul_nonneg (Finset.prod_nonneg fun k _ ↦ finprod_nonneg
            fun v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _) (by positivity))
            (pow_nonneg (mul_nonneg (by positivity)
              (Finset.prod_nonneg fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun _ ↦
                apply_nonneg _ _) _)) _)
      _ = _ := by ring
  have differentiableOnEqExp : ∑ k, logHeight (encardInProof_4 e x k) + M * log P ≤
      M * (d * log 2 + logHeight u) + 3 * log S := by
    have hprodImpl : 0 < ∏ k, mulHeight (encardInProof_4 e x k) :=
      Finset.prod_pos fun k _ ↦ mulHeight_pos _
    have h := Real.log_le_log (mul_pos hprodImpl (by positivity)) key
    rw [Real.log_mul hprodImpl.ne' (by positivity), Real.log_prod
      fun k _ ↦ (mulHeight_pos _).ne', Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_mul (by positivity) (mulHeight_pos _).ne', Real.log_pow] at h
    simpa [logHeight_eq_log_mulHeight] using h
  have hFinrankIdentity : ∀ k, ht (mvPolynomialGtBit (e k) (e (k + 1)) (e (k + 2)) x) = logHeight (encardInProof_4 e x k) / d :=
    fun k ↦ by rw [addIdentity_720 hx (he.1.ne (hk k).1), ht, logHeight₁_div_eq_logHeight]; rfl
  have hex : integralIdentityCoeffIdentity e e' x = logHeight u / d - log P / d := by
    rw [← heightOneSpectrumEqLog_2]
    rfl
  have hsmImpl : valuationWithZero e e' x = log S / d := by
    rw [← heightOneSpectrumEqLog_2]
    rfl
  have hsum : ∑ k, ht (mvPolynomialGtBit (e k) (e (k + 1)) (e (k + 2)) x) ≤
      ∑ _k : Fin M, (integralIdentityCoeffIdentity e e' x + 3 * valuationWithZero e e' x / M + log 2) := by
    have hM0Impl : (0 : ℝ) < M := by positivity
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [hFinrankIdentity, hex, hsmImpl]
    rw [← Finset.sum_div, div_le_iff₀ hd]
    have hidImpl : (M : ℝ) * (logHeight u / d - log P / d + 3 * (log S / d) / M + log 2) * d =
        M * (d * log 2 + logHeight u) + 3 * log S - M * log P := by
      field_simp
      ring
    linarith
  obtain ⟨k, -, hk'⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨k, k + 1, k + 2, (hk k).1, (hk k).2.1, (hk k).2.2, hk'⟩

end Corollaries.IsSquareCosphericalTheory
