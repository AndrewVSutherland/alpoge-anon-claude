import P.AbcRelativeForms.FinitePlaceNorms.BelowFinitePlace
import P.AbcRelativeForms.TaylorHenselLifting.ApplyIntCastLeOneMapNeg

noncomputable section
namespace Arithmetic.RelativeForm
open Polynomial NumberField Module Arithmetic.One

private theorem valuationIdentityEqAlgebraMap_3 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] {d : ℕ}
    (x₀ : F) (π : k) (u : Fin d → k) : valuationIdentity_5 x₀ (π • u) = algebraMap k F π * valuationIdentity_5 x₀ u := by
  have hsum : (∑ i, C ((π • u) i) * X ^ (i : ℕ)) = π • ∑ i, C (u i) * X ^ (i : ℕ) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, C_mul, smul_eq_C_mul, mul_assoc]
  simp only [valuationIdentity_5]
  rw [hsum, map_smul, map_smul, Algebra.smul_def]
  ring

private theorem valuationIdentityIdentity_22 {k : Type} [Field k] [NumberField k] {d : ℕ} (t u : Fin d → k) (π : k) (f : MvPolynomial (Fin d) ℚ) :
    valuationIdentity_9 t (π • u) f = π * valuationIdentity_9 t u f := by
  simp only [valuationIdentity_9, Pi.smul_apply, smul_eq_mul]
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem valuationIdentityEqZero_17 {k : Type} [Field k] [NumberField k] {d : ℕ} (t u : Fin d → k) (f : MvPolynomial (Fin d) ℚ)
    (h : MvPolynomial.aeval t f = 0) : valuationIdentity_9 t u f = 0 := by
  simp only [valuationIdentity_9, h, div_zero]

private theorem isNonarchimedeanInProof_6 {K : Type} [Field K] [NumberField K] (v : FinitePlace K) :
    IsNonarchimedean v.1 :=
  fun x y => v.add_le x y

private theorem oneBound_52 {K : Type} [Field K] [NumberField K] (v : FinitePlace K) (n : ℤ) :
    v (n : K) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := v.1) (by simp) (by simp) (fun a => by simp)
    (isNonarchimedeanInProof_6 v)

theorem idealAbsNorm_7 : ArithmeticVariantsCondition_19 := by
  intro hSB valuationAlgebraMap_6 k F _ _ _ _ _ d x₀ P w π u c e hd hx0 hx1 hIsLocalRingEqBy hπ lmulCharpoly_4 hc hint
  obtain ⟨m, hm, hMvPolynomialEqZero_2⟩ := hIsLocalRingEqBy
  have hN1 : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  set N : ℝ := ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : ℝ)
  have inlInr : 0 < N := zero_lt_one.trans hN1
  have hProdEqProdNonneg : ∀ z : F, 0 ≤ P z := fun z => P.1.nonneg z
  have hInfinitePlace_5 : ∀ z : k, 0 ≤ w z := fun z => w.1.nonneg z
  have hslImpl : P (valuationIdentity_5 x₀ u) * P (algebraMap k F π) = P (valuationIdentity_5 x₀ (π • u)) := by
    rw [valuationIdentityEqAlgebraMap_3, map_mul, mul_comm]
  by_cases hValueNeZero : π = 0
  · have h0 : P (algebraMap k F π) = 0 := by simp [hValueNeZero]
    simp only [h0, mul_zero]
    have hb : 0 ≤ min (P x₀) (P (1 - x₀)) := le_min (hProdEqProdNonneg _) (hProdEqProdNonneg _)
    exact ⟨mul_nonneg (pow_nonneg (by positivity) _) hb, fun _ _ _ _ => ⟨hb, fun _ => zero_lt_one⟩⟩
  have hValuationDistinct_5 : w π = N⁻¹ := by
    rw [(valuationAlgebraMap_6 k w).1 π hValueNeZero, hπ, zpow_neg_one]
  obtain ⟨γ, hγ⟩ := lmulCharpoly_4 π
  have hbound : ∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      P.1 (algebraMap k F (valuationIdentity_9 (lmulCharpoly k d x₀) (π • u) f)) ≤ 1 := by
    intro f hf
    change P _ ≤ 1
    rw [valuationIdentityIdentity_22, hMvPolynomialEqZero_2]
    refine pow_le_one₀ (hInfinitePlace_5 _) ?_
    by_cases ha : MvPolynomial.aeval (lmulCharpoly k d x₀) f = 0
    · simp [valuationIdentityEqZero_17 _ _ _ ha]
    have h := hint f hf ha
    set L := valuationIdentity_9 (lmulCharpoly k d x₀) u f
    set o : ℤ := order w ((d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpoly k d x₀) f)
    have hL : w L ≤ N := by
      calc w L = w ((L - c * o) + c * o) := by rw [sub_add_cancel]
        _ ≤ max (w (L - c * o)) (w (c * o)) := w.add_le _ _
        _ ≤ N := by
          refine max_le (h.trans hN1.le) ?_
          rw [map_mul]
          calc w c * w (o : k) ≤ N * 1 :=
                mul_le_mul hc (oneBound_52          w o) (hInfinitePlace_5 _) inlInr.le
            _ = N := mul_one N
    rw [map_mul, hValuationDistinct_5]
    calc N⁻¹ * w L ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hL (inv_nonneg.2 inlInr.le)
      _ = 1 := inv_mul_cancel₀ inlInr.ne'
  obtain ⟨h1, h2⟩ := hSB k F P.1 d x₀ (π • u) γ hd hx0 hx1 hγ (Or.inl (isNonarchimedeanInProof_6 P)) hbound
  refine ⟨by rw [hslImpl]; exact h1, fun q hq hDLtQ realInProof_31 => ?_⟩
  obtain ⟨h2aImpl, h2b⟩ := h2 q hq hDLtQ realInProof_31
  refine ⟨by rw [hslImpl]; exact h2aImpl, fun hx => ?_⟩
  rw [hslImpl]
  have hFactorialIdentity_13 : P (d.factorial : F) = 1 :=
    Arithmetic.RelativeForm.applyIntCastLeOneMapNeg F P.1 q d.factorial hq (isNonarchimedeanInProof_6 P) realInProof_31
      (by rw [hq.dvd_factorial, not_le]; exact hDLtQ)
  have hFactorialIdentity_15 : w (d.factorial : k) = 1 := by
    have h := hMvPolynomialEqZero_2 (d.factorial : k)
    rw [map_natCast, hFactorialIdentity_13] at h
    exact (pow_eq_one_iff_of_nonneg (hInfinitePlace_5 _) hm.ne').1 h.symm
  refine h2b (N ^ m) (π * c) (one_lt_pow₀ hN1 hm.ne') ?_ ?_ hx
  · change P _ ≤ 1
    rw [hMvPolynomialEqZero_2, map_mul, hValuationDistinct_5]
    refine pow_le_one₀ (mul_nonneg (inv_nonneg.2 inlInr.le) (hInfinitePlace_5 _)) ?_
    calc N⁻¹ * w c ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hc (inv_nonneg.2 inlInr.le)
      _ = 1 := inv_mul_cancel₀ inlInr.ne'
  intro f hf ha
  have hordImpl : order w ((d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpoly k d x₀) f) =
      order w (MvPolynomial.aeval (lmulCharpoly k d x₀) f) := by
    have hNeInProof : (d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpoly k d x₀) f ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 d.factorial_ne_zero)) ha
    have hvImpl := (valuationAlgebraMap_6 k w).1 _ hNeInProof
    rw [map_mul, map_pow, hFactorialIdentity_15, one_pow, one_mul, (valuationAlgebraMap_6 k w).1 _ ha] at hvImpl
    have := zpow_right_injective₀ inlInr hN1.ne' hvImpl
    omega
  refine ⟨order w (MvPolynomial.aeval (lmulCharpoly k d x₀) f), ?_, ?_⟩
  · change P _ = _
    rw [hMvPolynomialEqZero_2, (valuationAlgebraMap_6 k w).1 _ ha, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  · change P _ < 1
    have h := hint f hf ha
    rw [valuationIdentityIdentity_22, hMvPolynomialEqZero_2, show π * valuationIdentity_9 (lmulCharpoly k d x₀) u f -
        π * c * (order w (MvPolynomial.aeval (lmulCharpoly k d x₀) f) : k) = π * (valuationIdentity_9 (lmulCharpoly k d x₀) u f -
        c * (order w ((d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpoly k d x₀) f) : k)) by rw [hordImpl]; ring,
      map_mul, hValuationDistinct_5]
    refine pow_lt_one₀ (mul_nonneg (inv_nonneg.2 inlInr.le) (hInfinitePlace_5 _)) ?_ hm.ne'
    calc N⁻¹ * w _ ≤ N⁻¹ * 1 := mul_le_mul_of_nonneg_left h (inv_nonneg.2 inlInr.le)
      _ = N⁻¹ := mul_one _
      _ < 1 := inv_lt_one_of_one_lt₀ hN1

end Arithmetic.RelativeForm
