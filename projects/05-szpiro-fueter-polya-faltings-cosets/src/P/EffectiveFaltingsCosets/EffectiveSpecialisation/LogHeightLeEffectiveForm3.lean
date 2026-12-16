module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.AbvLeMax
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.FinitePlaceBound
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.LogHeightLeEffectiveForm
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.LogNonneg

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.AevalMvPowerSeriesTheory
open NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm GeneratedCotangent GeneratedCotangent.AevalMvPowerSeriesTheory

private theorem mulSupportGtMax {F : Type} [Field F] [NumberField F] (θ : F) :
    (Function.mulSupport fun w : FinitePlace F => max 1 (w θ)).Finite := by
  by_cases h0 : θ = 0
  · simp [h0]
  · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport h0) fun w hw => ?_
    simp only [Function.mem_mulSupport] at hw ⊢
    intro h1
    exact hw (by rw [h1, max_self])

private theorem oneLeMax_7 (r g n : ℕ) (t : ℝ) :
    1 ≤ (((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 t ^ g) ^ n :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (by have := r.cast_nonneg (α := ℝ); linarith) (one_le_pow₀ one_le_two))
    (one_le_pow₀ (le_max_left _ _)))

private theorem infinitePlaceLeFinrank_8 {F : Type} [Field F] [NumberField F] {r g n m : ℕ} (hr : r + 1 ≤ m)
    (hn : n ≤ m) (hg : g ≤ m) (θ : F) :
    ∑ w : InfinitePlace F,
        (w.mult : ℝ) * Real.log ((((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 (w θ) ^ g) ^ n) +
      ∑ᶠ w : FinitePlace F, Real.log (max 1 (w θ) ^ (g * n)) ≤
      2 * (m + 1) ^ 2 * (finrank ℚ F + logHeight₁ θ) := by
  have hA0Impl : (0 : ℝ) < r + 1 := by positivity
  have hB0 : (0 : ℝ) < 2 ^ (g + 1) := by positivity
  have hc0 : 0 ≤ Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2 := by
    have h1 : 0 ≤ Real.log ((r : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(r.cast_nonneg : (0 : ℝ) ≤ r)])
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hcmImpl : Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2 ≤ 2 * m := by
    have h1 := Real.log_le_sub_one_of_pos hA0Impl
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have h3 : ((r : ℝ) + 1) ≤ m := by exact_mod_cast hr
    have h4 : (g : ℝ) ≤ m := by exact_mod_cast hg
    have h5 : (0 : ℝ) ≤ g := g.cast_nonneg
    nlinarith
  have hLogLeAdd_3 : ∀ w : InfinitePlace F,
      Real.log ((((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 (w θ) ^ g) ^ n) =
        n * (Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2) + (n * g) * Real.posLog (w θ) := by
    intro w
    have hw0 : 0 ≤ w θ := by rw [InfinitePlace.coe_apply]; exact w.1.nonneg θ
    have h1 : (0 : ℝ) < max 1 (w θ) := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [Real.log_pow, Real.log_mul (mul_pos hA0Impl hB0).ne' (pow_pos h1 g).ne',
      Real.log_mul hA0Impl.ne' hB0.ne', Real.log_pow, Real.log_pow,
      ← Real.posLog_eq_log_max_one hw0]
    push_cast
    ring
  have hsum : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hA : ∑ w : InfinitePlace F,
        (w.mult : ℝ) * Real.log ((((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 (w θ) ^ g) ^ n) =
      n * (Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2) * finrank ℚ F +
        (n * g) * ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w θ) := by
    simp_rw [hLogLeAdd_3]
    rw [← hsum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  have hsupp : Function.HasFiniteSupport fun w : FinitePlace F => Real.posLog (w θ) := by
    refine (mulSupportGtMax θ).subset fun w hw => ?_
    have hw0 : 0 ≤ w θ := by rw [FinitePlace.coe_apply]; exact w.1.nonneg θ
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    intro h
    exact hw (by rw [Real.posLog_eq_log_max_one hw0, h, Real.log_one])
  have hB : ∑ᶠ w : FinitePlace F, Real.log (max 1 (w θ) ^ (g * n)) =
      ((g * n : ℕ) : ℝ) * ∑ᶠ w : FinitePlace F, Real.posLog (w θ) := by
    rw [mul_finsum' _ _ hsupp]
    refine finsum_congr fun w => ?_
    have hw0 : 0 ≤ w θ := by rw [FinitePlace.coe_apply]; exact w.1.nonneg θ
    rw [Real.log_pow, ← Real.posLog_eq_log_max_one hw0]
  have hH := NumberField.logHeight₁_eq θ
  have hA1 : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w θ) :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have hB1 : 0 ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w θ) :=
    finsum_nonneg fun w => Real.posLog_nonneg
  have hn' : (n : ℝ) ≤ m := by exact_mod_cast hn
  have hg' : (g : ℝ) ≤ m := by exact_mod_cast hg
  have hn0Impl : (0 : ℝ) ≤ n := n.cast_nonneg
  have hg0 : (0 : ℝ) ≤ g := g.cast_nonneg
  have hd0Impl : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hconst : (n : ℝ) * (Real.log ((r : ℝ) + 1) + (g + 1) * Real.log 2) ≤ 2 * (m + 1) ^ 2 := by
    nlinarith
  have hng : (n : ℝ) * g ≤ 2 * (m + 1) ^ 2 := by nlinarith
  have hconst' := mul_le_mul_of_nonneg_right hconst hd0Impl
  have hMulLeMulOfNonnegRightIdentity_31 := mul_le_mul_of_nonneg_right hng (add_nonneg hA1 hB1)
  rw [hA, hB, hH]
  push_cast
  nlinarith

theorem logHeightLeEffectiveForm {G : ℕ → ℕ} (hLinearIndependentGt : MvPolynomialCardCondition_4 G (atSum G)) {g : ℕ} {k : Type}
    [Field k] [NumberField k] {θ : k} {r : ℕ} {carrierInProof_17 : Type} [Fintype carrierInProof_17]
    {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k} (ω : LogForms ρ) (hD : LogCotangent.IntermediateFieldAdjoinCondition_2 g θ ρ ω)
    {F : Type} [Field F] [NumberField F] [Algebra k F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (hzo : z o = 1) (ho : ω.Λ o = ∅)
    (hz : ∀ i, aeval z (ρ i) = 0) {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Finset ι) (mvPolynomialInProof_19 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : AevalPderivCondition T mvPolynomialInProof_19 x) (m : ℕ)
    (hm : ∀ i ∉ T, Bounded m (mvPolynomialInProof_19 i)) (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m)
    (pointSubmodule : Fin (r + 1) → ι) (realInProof_69 : ι) (hxc : ∀ l, x (pointSubmodule l) = z l) (hAlgebraMapIdentity_14 : x realInProof_69 = algebraMap k F θ)
    (hcov : ∀ i, i = realInProof_69 ∨ ∃ l, i = pointSubmodule l) (v : T → ι → F)
    (hv1 : ∀ s t : T, v s t = if s = t then 1 else 0)
    (hvImpl : ∀ s, ∀ i ∉ T, ∑ j, v s j * aeval x (pderiv j (mvPolynomialInProof_19 i)) = 0)
    (hvT : ∀ s, Arithmetic.AmpleCotangent.Tangent ρ z (fun l => v s (pointSubmodule l))) {n : ℕ} (ν : Fin n ≃ T)
    (I₀ : Fin n → Fin ω.g) (hI₀ : matrixAeval_2 ω.mvPolynomialInProof_64 z o v pointSubmodule ν I₀ ≠ 0)
    (hminImpl : ¬ Exceptional (G (EffectiveFormImpl.effectiveForm_3 G m)) fun t : T => x t) :
    logHeight (matrixAeval_2 ω.mvPolynomialInProof_64 z o v pointSubmodule ν) ≤
      1 / ((EffectiveFormImpl.effectiveForm_3 G m : ℝ) + 1) *
          (5 * m * ∑ l, logHeight₁ (z l) + logHeight₁ (algebraMap k F θ) + m ^ 2 * finrank ℚ F) +
        atSum G (EffectiveFormImpl.effectiveForm_3 G m) (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) +
        2 * (m + 1) ^ 2 * (finrank ℚ F + logHeight₁ (algebraMap k F θ)) + ω.heightOneSpectrumValuation_2 z := by
  classical
  have hr : r + 1 ≤ m := hD.mvPolynomialInProof_64.addLeG.trans hgm
  have hn : n ≤ m := by
    have h1 := Fintype.card_congr ν
    rw [Fintype.card_fin, Fintype.card_coe] at h1
    have h2 := T.card_le_univ
    omega
  choose a ha using fun w : InfinitePlace F =>
    abvLeMax ω hD z o hzo ho hz T x pointSubmodule v hvT ν I₀ hI₀ w.1
  choose b hb using fun w : FinitePlace F =>
    abvLeMax ω hD z o hzo ho hz T x pointSubmodule v hvT ν I₀ hI₀ w.1
  have hna : ∀ w : FinitePlace F, IsNonarchimedean w.1 := fun w p q => FinitePlace.add_le w p q
  have hfin := mulSupportGtMax (algebraMap k F θ)
  have errInProof_14 := logHeightNeLog (matrixAeval_2 ω.mvPolynomialInProof_64 z o v pointSubmodule ν) I₀ hI₀
    (matrixDet_3 (inlInr_38 T x z) (inlInr_49 T v pointSubmodule z)) (fun J t => inlInr_38 T x z (J t)) a b
    (fun w => (ha w).1) (fun w => (hb w).1) (fun w t => (hb w).2.1 t)
    (fun w : InfinitePlace F =>
      (((r : ℝ) + 1) * 2 ^ (g + 1) * max 1 (w (algebraMap k F θ)) ^ g) ^ n)
    (fun w => oneLeMax_7 r g n _) (fun w I => ((ha w).2.2.2 I).1)
    (fun w : FinitePlace F => max 1 (w (algebraMap k F θ)) ^ (g * n))
    (fun w => one_le_pow₀ (le_max_left _ _))
    (hfin.subset fun w hw => by
      simp only [Function.mem_mulSupport] at hw ⊢
      intro h; exact hw (by rw [h, one_pow]))
    (fun w I => ((hb w).2.2.2 I).2 (hna w))
  beta_reduce at errInProof_14
  have hbdImpl := finitePlaceBound ω z o hzo ho
    (fun w : FinitePlace F => ∃ t, w (inlInr_38 T x z (b w t)) ≠ 1)
    (fun w hw => (hb w).2.2.1 (hna w) hw)
  have hsize : m + 3 ≤ EffectiveFormImpl.effectiveForm_3 G m := by
    unfold EffectiveFormImpl.effectiveForm_3
    have h1 : m + 1 ≤ (m + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    calc m + 3 ≤ 8 * (m + 1) ^ 3 := by omega
      _ ≤ 8 * (m + 1) ^ 3 * (EffectiveFormImpl.effectiveForm_4 G m + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hCardEqFinrank : Fintype.card (T ⊕ CorollariesGeneratedCotangentCarrier ι T r) ≤ EffectiveFormImpl.effectiveForm_3 G m := by
    rw [cardEqFinrank_5 T r]
    have h1 : (r + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hr 2
    unfold EffectiveFormImpl.effectiveForm_3
    have h2 : (m + 1) ^ 2 ≤ (m + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h3 : m + 2 * m ^ 2 ≤ 3 * (m + 1) ^ 2 := by nlinarith
    calc Fintype.card ι + 2 * (r + 1) ^ 2 ≤ 8 * (m + 1) ^ 3 := by omega
      _ ≤ 8 * (m + 1) ^ 3 * (EffectiveFormImpl.effectiveForm_4 G m + 1) := Nat.le_mul_of_pos_right _ (by omega)
  rcases hLinearIndependentGt (EffectiveFormImpl.effectiveForm_3 G m) T (CorollariesGeneratedCotangentCarrier ι T r) (mvPolynomialInProof_420 T mvPolynomialInProof_19 pointSubmodule z) hCardEqFinrank
      (fun i => (boundedDegreeMvPolynomial_39 T mvPolynomialInProof_19 hm pointSubmodule z i).mono hsize) F (inlInr_38 T x z)
      (inlInr_49 T v pointSubmodule z) (arithmeticEffectiveForm_18 T mvPolynomialInProof_19 x hx pointSubmodule z hxc v hv1 hvImpl) with hex | hfr
  · exact (hminImpl hex).elim
  have hF := hfr a b (fun w => (ha w).1) (fun w => (hb w).1)
  have hE := logHeightBound_39 T x z pointSubmodule realInProof_69 hxc hcov hr
  rw [hAlgebraMapIdentity_14] at hE
  have hEImpl := mul_le_mul_of_nonneg_left hE
    (by positivity : (0 : ℝ) ≤ 1 / ((EffectiveFormImpl.effectiveForm_3 G m : ℝ) + 1))
  have hS := infinitePlaceLeFinrank_8 hr hn hgm (algebraMap k F θ)
  linarith

end Corollaries.LogCotangent.AevalMvPowerSeriesTheory
