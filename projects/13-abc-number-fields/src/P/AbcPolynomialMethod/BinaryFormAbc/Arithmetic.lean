import P.AbcPolynomialMethod.BinaryFormAbc.NumberFieldMvPolynomialCondition
import P.NumberFieldHouses.IdealNormBounds.Split
import P.NumberFieldHouses.IdealNormBounds.FinrankBoundFinrankNonneg

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.DataImpl
open NumberField Module Arithmetic.modularFormCard Arithmetic.AllDegreesForm
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex)
open scoped nonZeroDivisors

namespace NumberFieldLogCondition_4
variable {F : Type} [Field F] [NumberField F]

theorem logBound_238 (x : 𝓞 F) {B : ℝ} (hB : 1 ≤ B)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ B) :
    varLocalHeight x ≤ Real.log B := by
  have hh : house (x : F) ≤ B := by
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun φ => ?_
    have e1 : (canonicalEmbedding F (x : F)) φ = φ (x : F) := by simp
    rw [e1]
    have := h (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at this
  exact Real.log_le_log (by positivity) (max_le hB hh)

theorem expBound_26 (w : InfinitePlace F) (x : 𝓞 F) : w (x : F) ≤ Real.exp (varLocalHeight x) := by
  rw [varLocalHeight, Real.exp_log (by positivity), ← InfinitePlace.norm_embedding_eq]
  exact (Arithmetic.F.NormEqProdEmbeddingsHxyTheory.normLeHouse _ _).trans (le_max_right _ _)

theorem idealLeFinrank (x : 𝓞 F) {B : ℝ} (h : ∀ w : InfinitePlace F, w (x : F) ≤ B) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) ≤ B ^ finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
  have h1 : (((Algebra.norm ℤ x : ℤ) : ℚ)) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← h1, Rat.cast_abs, Rat.cast_intCast]
  rw [h3, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ =>
      pow_le_pow_left₀ (by positivity) (h w) _

theorem uNeIdeal (hB : NumberFieldFractionalIdealCondition) (hC : NumberFieldLogCondition_3) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    ∃ (u : 𝓞 F) (m : Ideal (𝓞 F)), u ≠ 0 ∧ Ideal.span {u} = I * m ∧
        (∀ w : InfinitePlace F, 1 ≤ w (u : F)) ∧
      varLocalHeight u ≤ logInProof_25 F + Real.log (Ideal.absNorm I : ℝ) / finrank ℚ F ∧ 0 < Ideal.absNorm m ∧
      Real.log (Ideal.absNorm m : ℝ) ≤ finrank ℚ F * logInProof_25 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 2 ≤ finrankExp F := (hC F).2.1
  have hIdealEqPosOfNeZero_2 : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  have hN : (0 : ℝ) < Ideal.absNorm I := Nat.cast_pos.2 hIdealEqPosOfNeZero_2
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm I := Nat.one_le_cast.2 hIdealEqPosOfNeZero_2
  set t : ℝ := (Ideal.absNorm I : ℝ) ^ ((1 : ℝ) / finrank ℚ F) with adicAbvAddLeMax_2
  have ht : 0 < t := Real.rpow_pos_of_pos hN _
  have ht1Impl : 1 ≤ t := Real.one_le_rpow hN1 (by positivity)
  have htd : t ^ finrank ℚ F = Ideal.absNorm I := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, one_div_mul_cancel hd.ne', Real.rpow_one]
  obtain ⟨v, hSupportEqBy_2, hw⟩ := hB F (I : FractionalIdeal (𝓞 F)⁰ F) (fun _ => t)
    (FractionalIdeal.coeIdeal_ne_zero.2 hI) (fun _ => ht) (by
      rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
          htd]; simp)
  obtain ⟨u, hIntegerIdentity_2, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hSupportEqBy_2
  have hw1 : ∀ w : InfinitePlace F, 1 ≤ w (u : F) := fun w =>
    le_trans (by nlinarith) (hw w).1
  have hu0 : u ≠ 0 := by
    rintro rfl
    have := hw1 (Classical.arbitrary _)
    norm_num at this
  have hupImpl : ∀ w : InfinitePlace F, w (u : F) ≤ 3 * finrankExp F * t := fun w => (hw w).2
  have hB1 : 1 ≤ 3 * finrankExp F * t := by nlinarith
  have hLogIdentity_5 : Real.log (3 * finrankExp F * t) =
      logInProof_25 F + Real.log (Ideal.absNorm I : ℝ) / finrank ℚ F := by
    rw [Real.log_mul (by positivity) ht.ne', adicAbvAddLeMax_2, Real.log_rpow hN, logInProof_25]
    ring
  have hspImpl : Ideal.span {u} ≤ I := (Ideal.span_singleton_le_iff_mem _).2 hIntegerIdentity_2
  obtain ⟨m, hm⟩ := Ideal.dvd_iff_le.2 hspImpl
  have hubImpl : Ideal.span {u} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hmb : m ≠ ⊥ := by
    rintro rfl
    exact hubImpl (by rw [hm, Ideal.mul_bot])
  have hMatrixBound_9 : 0 < Ideal.absNorm m := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  refine ⟨u, m, hu0, hm, hw1, hLogIdentity_5 ▸ logBound_238 u hB1 hupImpl, hMatrixBound_9, ?_⟩
  have hnorm := idealLeFinrank u hupImpl
  rw [hm, map_mul, Nat.cast_mul, mul_pow, htd] at hnorm
  have hm' : (Ideal.absNorm m : ℝ) ≤ (3 * finrankExp F) ^ finrank ℚ F := by
    rw [mul_comm] at hnorm
    exact le_of_mul_le_mul_right (by linarith) hN
  calc Real.log (Ideal.absNorm m : ℝ) ≤ Real.log ((3 * finrankExp F) ^ finrank ℚ F) :=
        Real.log_le_log (Nat.cast_pos.2 hMatrixBound_9) hm'
    _ = finrank ℚ F * logInProof_25 F := by rw [Real.log_pow, logInProof_25]

omit [NumberField F] in
theorem oneLeProd_3 {ι : Type} [Fintype ι] (w : InfinitePlace F) (u : ι → 𝓞 F) (k : ι → ℕ)
    (h : ∀ j, 1 ≤ w (u j : F)) : 1 ≤ w ((∏ j, u j ^ k j : 𝓞 F) : F) := by
  push_cast
  rw [map_prod]
  exact Finset.one_le_prod₀ fun j _ => by rw [map_pow]; exact one_le_pow₀ (h j)

end NumberFieldLogCondition_4

open NumberFieldLogCondition_4 in
theorem arithmeticInProof_133 : NumberFieldFractionalIdealCondition → Arithmetic.F.PairwiseCoprimeCondition → NumberFieldLogCondition_3 → NumberFieldNormFinrankCondition →
    NumberFieldLogCondition_4 := by
  intro hB hS hC hL F _ _ r hr y hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hℓ : 0 ≤ logInProof_25 F := Real.log_nonneg (by linarith [(hC F).2.1])
  have hyb : Ideal.span {y} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  obtain ⟨U, hdvd, hineq⟩ := hS F r hr _ hyb
  have hex : ∀ j, 1 ≤ ex r j := fun j => (ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory.mulMemBall (by omega) j).1
  have hU : ∀ j, U j ≠ ⊥ := by
    intro j hj
    apply hyb
    have h : U j ^ ex r j ∣ Ideal.span {y} :=
      (Finset.dvd_prod_of_mem (fun i => U i ^ ex r i) (Finset.mem_univ j)).trans hdvd
    rw [hj, ← Ideal.zero_eq_bot, zero_pow (by have := hex j; omega), zero_dvd_iff] at h
    rw [h, Ideal.zero_eq_bot]
  have hInfinitePlaceIdentity_2 : ∀ j, 0 < Ideal.absNorm (U j) := fun j =>
    Nat.pos_of_ne_zero (by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hU j)
  have hAlgebraMapBound_8 : ∀ j, 0 ≤ Real.log (Ideal.absNorm (U j) : ℝ) := fun j =>
    Real.log_nonneg (Nat.one_le_cast.2 (hInfinitePlaceIdentity_2 j))
  choose u m hu0 hum hw1 hlh hm0 hmdImpl using fun j => uNeIdeal hB hC (U j) (hU j)
  have indepInProof_45 : Real.log (Ideal.absNorm (Ideal.span {y}) : ℝ) = finrank ℚ F * normFinrank y := by
    rw [← Arithmetic.F.normFinrankEqLog]
    exact (hL F y y hy hy).2.2.2.2
  have hAy : ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ) ≤ finrank ℚ F * normFinrank y := by
    have hpos : 0 < Ideal.absNorm (Ideal.span {y}) :=
      Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
    have hle : Ideal.absNorm (∏ j, U j ^ ex r j) ≤ Ideal.absNorm (Ideal.span {y}) :=
      Nat.le_of_dvd hpos (map_dvd Ideal.absNorm hdvd)
    have hc : (Ideal.absNorm (∏ j, U j ^ ex r j) : ℝ) = ∏ j,
        (Ideal.absNorm (U j) : ℝ) ^ ex r j := by
      rw [map_prod]; simp only [map_pow]; push_cast; rfl
    have hp : (0 : ℝ) < ∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j :=
      Finset.prod_pos fun j _ => pow_pos (Nat.cast_pos.2 (hInfinitePlaceIdentity_2 j)) _
    rw [← indepInProof_45]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)
        = Real.log (∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j) := by
          rw [Real.log_prod (fun j _ => (pow_pos (Nat.cast_pos.2 (hInfinitePlaceIdentity_2 j)) _).ne')]
          simp only [Real.log_pow]
      _ ≤ _ := Real.log_le_log hp (by rw [← hc]; exact_mod_cast hle)
  have hsum : ((∑ j, ex r j : ℕ) : ℝ) ≤ (r : ℝ) ^ 4 := by exact_mod_cast Arithmetic.F.sumLePow_8 hr
  set m' : Ideal (𝓞 F) := ∏ j, m j ^ ex r j with idealInProof_79
  have hIdealEqBy_19 : 0 < Ideal.absNorm m' := by
    rw [idealInProof_79, map_prod]
    exact Finset.prod_pos fun j _ => by rw [map_pow]; exact pow_pos (hm0 j) _
  have hNeEqDistinct : m' ≠ ⊥ := by rw [ne_eq, ← Ideal.absNorm_eq_zero_iff]; omega
  have hLogEqBy_116 : Real.log (Ideal.absNorm m' : ℝ) ≤ (r : ℝ) ^ 4 * (finrank ℚ F * logInProof_25 F) := by
    have differentiableOnEqExp : Real.log (Ideal.absNorm m' : ℝ) = ∑ j,
        (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ) := by
      rw [idealInProof_79, map_prod]
      push_cast
      rw [Real.log_prod (fun j _ => by rw [map_pow]; exact_mod_cast (pow_pos (hm0 j) _).ne')]
      simp only [map_pow, Nat.cast_pow, Real.log_pow]
    rw [differentiableOnEqExp]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ)
        ≤ ∑ j, (ex r j : ℝ) * (finrank ℚ F * logInProof_25 F) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hmdImpl j) (Nat.cast_nonneg _)
      _ = ((∑ j, ex r j : ℕ) : ℝ) * (finrank ℚ F * logInProof_25 F) := by push_cast; rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (mul_nonneg hd.le hℓ)
  obtain ⟨n₀, mm, hn0Impl, hAbsNorm_10, -, hAbsNorm_9, -, -⟩ := uNeIdeal hB hC m' hNeEqDistinct
  have hLogEqBy_166 : varLocalHeight n₀ ≤ ((r : ℝ) ^ 4 + 1) * logInProof_25 F := by
    have : Real.log (Ideal.absNorm m' : ℝ) / finrank ℚ F ≤ (r : ℝ) ^ 4 * logInProof_25 F := by
      rw [div_le_iff₀ hd]; linarith
    linarith
  have hspanImpl : Ideal.span {∏ j, u j ^ ex r j} = (∏ j, U j ^ ex r j) * m' := by
    rw [← Ideal.prod_span_singleton, idealInProof_79, ← Finset.prod_mul_distrib]
    simp only [← Ideal.span_singleton_pow, hum, mul_pow]
  have argumentInProof_7 : (∏ j, u j ^ ex r j) ∣ n₀ * y := by
    rw [← Ideal.span_singleton_dvd_span_singleton_iff_dvd, hspanImpl,
        ← Ideal.span_singleton_mul_span_singleton,
      mul_comm (Ideal.span {n₀})]
    exact mul_dvd_mul hdvd (by rw [hAbsNorm_10]; exact dvd_mul_right _ _)
  obtain ⟨y', hy'⟩ := argumentInProof_7
  have hwy' : ∀ w : InfinitePlace F, w (y' : F) ≤ Real.exp (varLocalHeight n₀) * Real.exp (varLocalHeight y) := by
    intro w
    have hP := oneLeProd_3 w u (fun j => ex r j) fun j => hw1 j w
    have he : w (n₀ : F) * w (y : F) = w ((∏ j, u j ^ ex r j : 𝓞 F) : F) * w (y' : F) := by
      calc w (n₀ : F) * w (y : F) = w ((n₀ * y : 𝓞 F) : F) := by rw [← map_mul w]; rfl
        _ = w (((∏ j, u j ^ ex r j) * y' : 𝓞 F) : F) := by rw [hy']
        _ = _ := by rw [← map_mul w]; rfl
    have hy0 : 0 ≤ w (y' : F) := apply_nonneg w _
    calc w (y' : F) ≤ w ((∏ j, u j ^ ex r j : 𝓞 F) : F) * w (y' : F) := le_mul_of_one_le_left hy0 hP
      _ = w (n₀ : F) * w (y : F) := he.symm
      _ ≤ _ := mul_le_mul (expBound_26 w n₀) (expBound_26 w y) (apply_nonneg w _)
          (Real.exp_pos _).le
  have hAddEqBy_83 : varLocalHeight y' ≤ varLocalHeight n₀ + varLocalHeight y := by
    have h := logBound_238 y' (one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp (Arithmetic.F.finrankBoundFinrankNonneg F n₀ 0).2.2.2.1)
          (Real.one_le_exp (Arithmetic.F.finrankBoundFinrankNonneg F y 0).2.2.2.1)) hwy'
    rwa [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h
  have hUy : ∀ j, Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F ≤ normFinrank y := by
    intro j
    rw [div_le_iff₀ hd, mul_comm]
    refine le_trans ?_ hAy
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hAlgebraMapBound_8 i))
        (Finset.mem_univ j))
    exact le_mul_of_one_le_left (hAlgebraMapBound_8 j) (Nat.one_le_cast.2 (hex j))
  have finsuppSingle_54 : (∏ j, u j ^ (ex r j - 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hu0 j)
  refine ⟨u, n₀, y', hn0Impl, hu0, hy', hLogEqBy_166, ?_, fun j => (hlh j).trans (by linarith [hUy j]), ?_, ?_,
      fun w j => hw1 j w⟩
  · linarith [(Arithmetic.F.finrankBoundFinrankNonneg F y 0).2.2.2.1]
  · refine (Arithmetic.F.prodLeSum_4 Arithmetic.F.finrankBoundFinrankNonneg Finset.univ u (fun j => ex r j - 1)).trans ?_
    have hj : ∀ j, ((ex r j - 1 : ℕ) : ℝ) * varLocalHeight (u j) ≤
        (ex r j : ℝ) * logInProof_25 F + (ex r j : ℝ) * Real.log
            (Ideal.absNorm (U j) : ℝ) / finrank ℚ F := by
      intro j
      have hb : 0 ≤ logInProof_25 F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F :=
        add_nonneg hℓ (div_nonneg (hAlgebraMapBound_8 j) hd.le)
      have hk : ((ex r j - 1 : ℕ) : ℝ) ≤ ex r j := by exact_mod_cast Nat.sub_le _ _
      calc ((ex r j - 1 : ℕ) : ℝ) * varLocalHeight (u j)
          ≤ ((ex r j - 1 : ℕ) : ℝ) * (logInProof_25 F + Real.log
              (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) :=
            mul_le_mul_of_nonneg_left (hlh j) (Nat.cast_nonneg _)
        _ ≤ (ex r j : ℝ) * (logInProof_25 F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) :=
            mul_le_mul_of_nonneg_right hk hb
        _ = _ := by ring
    refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
    have h1 : (∑ j, (ex r j : ℝ)) * logInProof_25 F ≤ (r : ℝ) ^ 4 * logInProof_25 F :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) hℓ
    have h2 : (∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)) / finrank ℚ F ≤
        normFinrank y := by
      rw [div_le_iff₀ hd, mul_comm]; exact hAy
    linarith
  · have hF : Arithmetic.F.normFinrank (∏ j, u j ^ (ex r j - 1)) =
        finrank ℚ F * normFinrank (∏ j, u j ^ (ex r j - 1)) :=
      (hL F _ _ finsuppSingle_54 finsuppSingle_54).2.2.2.2
    have hG : ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (U j) : ℝ) ≤
        Arithmetic.F.normFinrank (∏ j, u j ^ (ex r j - 1)) := by
      rw [Arithmetic.F.normFinrankIdentity u (fun j => ex r j - 1) hu0]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Nat.cast_sub (hex j), Nat.cast_one]
      have hm1 : 0 ≤ Real.log (Ideal.absNorm (m j) : ℝ) :=
          Real.log_nonneg (Nat.one_le_cast.2 (hm0 j))
      have he1 : (1 : ℝ) ≤ ex r j := Nat.one_le_cast.2 (hex j)
      have hlu : Real.log (Ideal.absNorm (U j) : ℝ) ≤ Arithmetic.F.normFinrank (u j) := by
        rw [Arithmetic.F.normFinrankEqLog, hum j, map_mul, Nat.cast_mul,
          Real.log_mul (Nat.cast_pos.2 (hInfinitePlaceIdentity_2 j)).ne' (Nat.cast_pos.2 (hm0 j)).ne']
        linarith
      exact mul_le_mul_of_nonneg_left hlu (by linarith)
    have key := hineq.trans (hG.trans hF.le)
    rw [indepInProof_45] at key
    have e : (1 - 2 / (r : ℝ)) * normFinrank y - Arithmetic.F.uniqueFactorizationMonoidInProof (Ideal.span {y}) / finrank ℚ F =
        ((1 - 2 / (r : ℝ)) * (finrank ℚ F * normFinrank y) - Arithmetic.F.uniqueFactorizationMonoidInProof (Ideal.span {y})) / finrank
            ℚ F := by
      field_simp
    rw [e, div_le_iff₀ hd]
    linarith

end Arithmetic.AllDegreesForm.BinaryForms.DataImpl
