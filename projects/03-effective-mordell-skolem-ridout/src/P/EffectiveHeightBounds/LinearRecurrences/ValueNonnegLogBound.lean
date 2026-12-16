module

public import P.EffectiveHeightBounds.LinearRecurrences.NumberFieldPolynomialCondition
public import P.EffectiveHeightBounds.LinearRecurrences.HeightIdentity

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

variable {K : Type} [Field K] [NumberField K]

private lemma finrankStrictBound_17 : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
  exact_mod_cast Module.finrank_pos

private lemma finrankEqHeight_2 (x : K) :
    (Module.finrank ℚ K : ℝ) * formHeightInProof x = Height.logHeight₁ x := by
  have hd := (finrankStrictBound_17 (K := K)).ne'
  rw [heightIdentity_3.1 K x]
  field_simp

private lemma logBound_73 (n : ℕ) : Real.log n ≤ n * Real.log 2 := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · simp [h0]
  · rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast (Nat.lt_two_pow_self).le)

private lemma sumLeCard_42 (ι : Type) (S : Finset ι) (x : ι → K) :
    formHeightInProof (∑ i ∈ S, x i) ≤ ∑ i ∈ S, formHeightInProof (x i) + S.card * Real.log 2 := by
  have hd := finrankStrictBound_17 (K := K)
  have h := Height.logHeight₁_sum_le S x
  rw [totalWeight_eq_finrank K] at h
  refine le_of_mul_le_mul_left ?_ hd
  rw [finrankEqHeight_2]
  calc Height.logHeight₁ (∑ i ∈ S, x i)
      ≤ (Module.finrank ℚ K : ℝ) * Real.log S.card + ∑ i ∈ S, Height.logHeight₁ (x i) := h
    _ = (Module.finrank ℚ K : ℝ) * (Real.log S.card + ∑ i ∈ S, formHeightInProof (x i)) := by
        simp_rw [← finrankEqHeight_2, mul_add, Finset.mul_sum]
    _ ≤ _ := by
        have := logBound_73 S.card
        exact mul_le_mul_of_nonneg_left (by linarith) hd.le

private lemma prodLeSum_14 (ι : Type) (S : Finset ι) (x : ι → K) :
    formHeightInProof (∏ i ∈ S, x i) ≤ ∑ i ∈ S, formHeightInProof (x i) := by
  refine le_of_mul_le_mul_left ?_ (finrankStrictBound_17 (K := K))
  rw [finrankEqHeight_2, Finset.mul_sum]
  simp_rw [finrankEqHeight_2]
  exact Height.logHeight₁_prod_le S x

private lemma valueNonneg_375 (x : K) : 0 ≤ formHeightInProof x := by
  rw [heightIdentity_3.1 K x]
  exact div_nonneg (Height.zero_le_logHeight₁ x) (finrankStrictBound_17 (K := K)).le

private lemma oneBound_52 (v : FinitePlace K) (z : ℤ) : v (z : K) ≤ 1 := by
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply, map_intCast]
  exact IsUltrametricDist.norm_intCast_le_one _ z

private lemma logBound_592 (z : ℤ) : formHeightInProof (z : K) ≤ Real.log (|(z : ℝ)| + 1) := by
  have hd := finrankStrictBound_17 (K := K)
  have hfin : ∑ᶠ v : FinitePlace K, Real.posLog (v (z : K)) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg v _)]
    exact oneBound_52 v z
  have hinf : ∀ w : InfinitePlace K, w (z : K) = |(z : ℝ)| := fun w => by
    rw [InfinitePlace.map_intCast, Int.norm_eq_abs]
  refine le_of_mul_le_mul_left ?_ hd
  rw [finrankEqHeight_2, logHeight₁_eq, hfin, add_zero]
  simp_rw [hinf]
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  refine mul_le_mul_of_nonneg_left ?_ hd.le
  rw [add_comm]
  exact Real.posLog_le_log_one_add (abs_nonneg _)

private lemma bijectiveInProof_9 (τ : K →+* K) : Function.Bijective τ :=
  Algebra.IsAlgebraic.algHom_bijective τ.toRatAlgHom

omit [NumberField K] in
private lemma comap_comap_symm (e : K ≃+* K) (w : InfinitePlace K) :
    (w.comap (e : K →+* K)).comap (e.symm : K →+* K) = w := by
  ext x
  simp

omit [NumberField K] in
private lemma comap_symm_comap (e : K ≃+* K) (w : InfinitePlace K) :
    (w.comap (e.symm : K →+* K)).comap (e : K →+* K) = w := by
  ext x
  simp

private def infinitePlaceInProof_33 (e : K ≃+* K) : InfinitePlace K ≃ InfinitePlace K where
  toFun w := w.comap (e : K →+* K)
  invFun w := w.comap (e.symm : K →+* K)
  left_inv w := comap_comap_symm e w
  right_inv w := comap_symm_comap e w

omit [NumberField K] in
private lemma comapEqMult (e : K ≃+* K) (w : InfinitePlace K) :
    (w.comap (e : K →+* K)).mult = w.mult := by
  refine le_antisymm (InfinitePlace.mult_comap_le _ w) ?_
  calc w.mult = ((w.comap (e : K →+* K)).comap (e.symm : K →+* K)).mult := by
        rw [comap_comap_symm]
    _ ≤ _ := InfinitePlace.mult_comap_le _ _

private lemma absNormIdentity (e : 𝓞 K ≃+* 𝓞 K) (I : Ideal (𝓞 K)) :
    (I.map e).absNorm = I.absNorm := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv I (I.map e) e rfl).toEquiv.symm

private lemma heightEqInfinitePlace_2 (y : Fin 2 → 𝓞 K) (hy : y ≠ 0) :
    Height.mulHeight (fun i => (y i : K)) * ((Ideal.span (Set.range y)).absNorm : ℝ) =
      ∏ w : InfinitePlace K, (⨆ i, w (y i)) ^ w.mult := by
  have hy' : (fun i => (y i : K)) ≠ 0 := fun h =>
    hy (funext fun i => by simpa using congrFun h i)
  rw [mulHeight_eq hy', mul_assoc, mul_comm (∏ᶠ _ : FinitePlace K, _),
    absNorm_mul_finprod_finitePlace_eq_one hy, mul_one]

private lemma heightIdentity_13 (e : K ≃+* K) (x : K) :
    Height.mulHeight₁ (e x) = Height.mulHeight₁ x := by
  obtain ⟨n, hn, a, ha, -⟩ := exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow x
  set oMembership := RingOfIntegers.mapRingEquiv e with hOMembership_5
  set y : Fin 2 → 𝓞 K := ![a, (n : 𝓞 K)] with hydef
  have hNatDegreeNeCastNeZero : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hIsIntegralIdentity : (fun i => (y i : K)) = (n : K) • ![x, 1] := by
    ext i
    fin_cases i <;> simp [y, ha]
  have hAdjoinMembership_2 : (fun i => ((oMembership (y i) : 𝓞 K) : K)) = (n : K) • ![e x, 1] := by
    ext i
    fin_cases i <;> simp [y, oMembership, RingOfIntegers.mapRingEquiv_apply, ← ha]
  have hy : y ≠ 0 := fun h => hNatDegreeNeCastNeZero (by simpa [y] using congrArg (fun f => ((f 1 : 𝓞 K) : K)) h)
  have hz : (fun i => oMembership (y i)) ≠ 0 := fun h =>
    hNatDegreeNeCastNeZero (by simpa [y, oMembership, RingOfIntegers.mapRingEquiv_apply] using
                     congrArg   (fun f => ((f 1 : 𝓞 K) : K)) h)
  have hN : ((Ideal.span (Set.range y)).absNorm : ℝ) ≠ 0 :=
    left_ne_zero_of_mul_eq_one (absNorm_mul_finprod_finitePlace_eq_one hy)
  have hspanImpl : Ideal.span (Set.range fun i => oMembership (y i)) = (Ideal.span (Set.range y)).map oMembership := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [Height.mulHeight₁_eq_mulHeight, Height.mulHeight₁_eq_mulHeight,
    ← Height.mulHeight_smul_eq_mulHeight ![e x, 1] hNatDegreeNeCastNeZero,
    ← Height.mulHeight_smul_eq_mulHeight ![x, 1] hNatDegreeNeCastNeZero, ← hIsIntegralIdentity, ← hAdjoinMembership_2]
  refine mul_right_cancel₀ hN ?_
  rw [heightEqInfinitePlace_2 y hy, ← absNormIdentity oMembership, ← hspanImpl,
    heightEqInfinitePlace_2 _ hz]
  refine Fintype.prod_equiv (infinitePlaceInProof_33 e) _ _ fun w => ?_
  simp [infinitePlaceInProof_33, comapEqMult, oMembership, RingOfIntegers.mapRingEquiv_apply]

private lemma ringEquivOfBijectiveEq (τ : K →+* K) (x : K) : formHeightInProof (τ x) = formHeightInProof x := by
  set e := RingEquiv.ofBijective τ (bijectiveInProof_9 τ)
  have hτ : τ x = e x := rfl
  rw [hτ, heightIdentity_3.1 K, heightIdentity_3.1 K x, Height.logHeight₁_eq_log_mulHeight₁,
    Height.logHeight₁_eq_log_mulHeight₁, heightIdentity_13]

private lemma normLeExp_15 (σ : K →+* ℂ) (x : K) :
    ‖σ x‖ ≤ Real.exp (Module.finrank ℚ K * formHeightInProof x) := by
  rw [finrankEqHeight_2, logHeight₁_eq]
  set w := InfinitePlace.mk σ
  have hw : w x = ‖σ x‖ := InfinitePlace.apply σ x
  have h1 : Real.posLog (w x) ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v x) := by
    calc Real.posLog (w x) ≤ (w.mult : ℝ) * Real.posLog (w x) :=
          le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
      _ ≤ _ := Finset.single_le_sum
          (f := fun v : InfinitePlace K => (v.mult : ℝ) * Real.posLog (v x))
          (fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
  have h2 : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v x) :=
    finsum_nonneg fun _ => Real.posLog_nonneg
  calc ‖σ x‖ ≤ max 1 ‖σ x‖ := le_max_right _ _
    _ = Real.exp (Real.posLog (w x)) := by
        rw [hw, Real.posLog_eq_log_max_one (norm_nonneg _), Real.exp_log (by positivity)]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem valueNonnegLogBound : NumberFieldCardCondition_7 := fun _ _ _ =>
  ⟨sumLeCard_42, prodLeSum_14, valueNonneg_375, logBound_592,
    ringEquivOfBijectiveEq, normLeExp_15⟩

end Arithmetic.Roth.Subspace
