import P.ArithmeticMiyaokaYau.GaloisStablePoints.ArithmeticEffectiveFormCondition
import P.ArithmeticMiyaokaYau.PlaceIntegrality.HbasisInr

noncomputable section

namespace Arithmetic.Parshin.ConeFintypeDecEqLabelData.SubResPrimesWordData

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting PluricanonicalDegree Polynomial EffectiveFormImpl
open SmoothCurve (embeddingInProof IsPullbackSpecCondition CoeffConditionCondition supportLogHeight)
open scoped Classical

theorem funPropClear_2 (hL : Val.ModelCondition) (hT : LamAbsoluteValueCondition) (hV : CardFilterCardCondition) (hB : TagCondition_2) : LamAlgebraMapCondition_2 := by
  obtain ⟨c₁, t₁, hT⟩ := hT
  refine ⟨fun p => p.1 * (1 + (p.1 * (p.2.2 * p.1) + 1) * 2 ^ (p.1 * (p.2.2 * p.1)) * |c₁ p|),
    by fun_prop, fun N₀ N w => ?_⟩
  obtain ⟨A₁, e₁, hA₁⟩ := hT N₀ N w
  refine ⟨N₀ * (1 + (N₀ * (w * N₀) + 1) * 2 ^ (N₀ * (w * N₀)) * |A₁|), by rw [e₁], ?_⟩
  clear e₁
  intro K _ _ _ F s b hbasisInr hdegImpl hN hw χ r R φ hφ hEvalGtElim hLamMembership
  set B₁ : ℝ := (N₀ * (w * N₀) + 1) * 2 ^ (N₀ * (w * N₀)) * |A₁| with hB₁
  have hValueNonneg_78 : 0 ≤ B₁ := by positivity
  set σ : AlgebraicClosureCarrier →+* ℂ := χ.comp (algebraMap AlgebraicClosureCarrier K) with hσ
  let vA : AbsoluteValue AlgebraicClosureCarrier ℝ :=
    { toFun := fun a => ‖χ (algebraMap AlgebraicClosureCarrier K a)‖
      map_mul' := by intro a c; simp only [map_mul, norm_mul]
      nonneg' := fun a => norm_nonneg _
      eq_zero' := by intro a; simp
      add_le' := by intro a c; simp only [map_add]; exact norm_add_le _ _ }
  have algebraMapInProof_153 : ∀ a, vA a = ‖σ a‖ := fun a => rfl
  have hnatImpl : ∀ j : ℕ, vA j = j := by
    intro j; rw [algebraMapInProof_153, map_natCast, Complex.norm_natCast]
  obtain ⟨htrans, hfin, hDPos, -, -⟩ := hL.cardIffValuationIdentity AlgebraicClosureCarrier K F s b hbasisInr
  have hs2Impl := hbasisInr.two
  have hTr := hA₁ K F s b hbasisInr hdegImpl hN hw vA φ hφ hEvalGtElim
  set T : ℂ := χ F.x with hT
  have hEqInProof_35 : ∀ l, T - σ (b l) ≠ 0 := by
    intro l h
    have h' : χ (F.x - algebraMap AlgebraicClosureCarrier K (b l)) = 0 := by rw [map_sub]; exact h
    rw [map_eq_zero] at h'
    apply htrans
    rw [sub_eq_zero.mp h']
    exact isAlgebraic_algebraMap (b l)
  obtain ⟨i₀, -, hminImpl⟩ := Finset.exists_min_image Finset.univ (fun l => ‖T - σ (b l)‖)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨i₀, fun ρ hρ => ?_⟩
  have hLamBound_4 : ρ = ‖T - σ (b i₀)‖ := by rw [hρ, map_sub]; rfl
  have kInProof : 0 < ρ := by rw [hLamBound_4]; exact norm_pos_iff.mpr (hEqInProof_35 i₀)
  refine ⟨kInProof, ?_⟩
  have hNormEqBy_14 : OrderDualCondition (fun z : ℂ => ‖z‖) (fun l => σ (b l)) r R := by
    refine ⟨hLamMembership.1, fun i j hij => ?_⟩
    have h := hLamMembership.2 i j hij
    simp only [← map_sub σ]
    exact h
  have hR : 0 < R := by
    have h := hLamMembership.2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
    linarith [hLamMembership.1, h.1, h.2]
  set μ : ℝ := min 1 (min (ρ / r) (R / ρ)) with hμ
  have hμ0 : 0 ≤ μ := by
    have := hLamMembership.1
    exact le_min zero_le_one (le_min (by positivity) (by positivity))
  have hμ1 : μ ≤ 1 := min_le_left _ _
  set P : ℝ := ∏ l ∈ Finset.univ.erase i₀, ‖T - σ (b l)‖ with hP
  have hP0 : 0 < P := Finset.prod_pos fun l _ => norm_pos_iff.mpr (hEqInProof_35 l)
  set ψ : K := φ * endInProof_2 F b ^ w with hψ
  set L := IntermediateField.adjoin AlgebraicClosureCarrier {F.x} with hLdef
  have : CharZero AlgebraicClosureCarrier := inferInstance
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier L).injective
  have : FiniteDimensional L K := hfin
  set hLocDerivation : L →+* ℂ := χ.comp (algebraMap L K) with hAnalyticAtEqBy_2
  have htv : ∀ i, 1 ≤ i → i ≤ N₀ →
      ‖hLocDerivation (Algebra.trace L K (ψ ^ i))‖ ≤ B₁ * (P ^ w) ^ i * μ := by
    intro i hi1 hiN
    obtain ⟨hMvPolynomialIdentity_50, hPrimeDetIdentity⟩ := hL.mvPolynomialInProof_55 AlgebraicClosureCarrier K F s b hbasisInr w φ hφ i
    set p := algebraicIndependentEqZero F (ψ ^ i) with hp
    have hvalImpl : hLocDerivation (Algebra.trace L K (ψ ^ i)) = (p.map σ).eval T := by
      rw [← hMvPolynomialIdentity_50]
      show χ (algebraMap L K (aeval (IntermediateField.AdjoinSimple.gen AlgebraicClosureCarrier F.x) p)) = _
      rw [← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen,
        aevalEqAlgebraMap_16]
    have hAnalyticAtLeMax := ((hTr i hi1 hiN).2 hnatImpl)
    have hNormEqBy_17 : LstSubgroupCondition (fun z : ℂ => ‖z‖) (fun l => σ (b l)) (p.map σ) (w * i) 1 A₁ := by
      intro i' j hj
      have h := hAnalyticAtLeMax i' j hj
      simp only [algebraMapInProof_153] at h
      simp only [← map_sub σ]
      rw [normIdentity_46]
      exact h
    have hvan : (p.map σ).eval (σ (b i₀)) = 0 := by
      rw [eval_map, eval₂_at_apply, hV K F s b hbasisInr w i hw hi1 φ hφ i₀, map_zero]
    have hPairIdentityEqNatDegreeXPowSubC : (p.map σ).natDegree ≤ (s - 2) * (w * i) := by
      rw [← mul_assoc]; exact (natDegree_map_le).trans hPrimeDetIdentity
    have hbet := hB s (w * i) (fun l => σ (b l)) (p.map σ) A₁ r R T i₀ hs2Impl
      (Nat.mul_pos hw hi1) hNormEqBy_14 hPairIdentityEqNatDegreeXPowSubC hvan hNormEqBy_17 (fun l => hminImpl l (Finset.mem_univ _))
    rw [hvalImpl]
    have hMulMemAdjoin : s * (w * i) ≤ N₀ * (w * N₀) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hiN)
    have hc : ((s : ℝ) * ((w * i : ℕ) : ℝ) + 1) * 2 ^ (s * (w * i)) * A₁ ≤ B₁ := by
      have h1 : ((s : ℝ) * ((w * i : ℕ) : ℝ) + 1) ≤ (N₀ * (w * N₀) + 1 : ℝ) := by
        have h := (Nat.cast_le (α := ℝ)).mpr hMulMemAdjoin
        push_cast at h ⊢
        linarith
      have h2 : (2 : ℝ) ^ (s * (w * i)) ≤ 2 ^ (N₀ * (w * N₀)) :=
        pow_le_pow_right₀ (by norm_num) hMulMemAdjoin
      calc _ ≤ ((s : ℝ) * ((w * i : ℕ) : ℝ) + 1) * 2 ^ (s * (w * i)) * |A₁| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        _ ≤ B₁ := by
            rw [hB₁]
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
    rw [← hLamBound_4] at hbet
    refine le_trans hbet ?_
    rw [← pow_mul]
    apply mul_le_mul_of_nonneg_right _ hμ0
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact hc
  obtain ⟨e, he0, hrec, oneLeExpExp⟩ := hL.polynomialIdentity_7 L K ψ
  set d := Module.finrank L K with hd
  have hDLeN : d ≤ N₀ := by
    have : asIdealEqP F = d := rfl
    omega
  have hd1Impl : 1 ≤ d := hDPos
  have hAlgebraMapIdentity_129 : ∀ j : ℕ, (j : ℂ) * χ (algebraMap L K (e j)) =
      -∑ i ∈ Finset.range j, χ (algebraMap L K (e i)) *
        χ (algebraMap L K (Algebra.trace L K (ψ ^ (j - i)))) := by
    intro j
    have h := congrArg χ (congrArg (algebraMap L K) (hrec j))
    simp only [map_mul, map_natCast, map_neg, map_sum] at h
    exact h
  have hAlgebraMapEqMapOne : χ (algebraMap L K (e 0)) = 1 := by rw [he0, map_one, map_one]
  have hbnd := normLePow_24 (fun j => χ (algebraMap L K (e j)))
    (fun i => χ (algebraMap L K (Algebra.trace L K (ψ ^ i)))) d B₁ (P ^ w) μ hValueNonneg_78
    (pow_nonneg hP0.le w) hμ0 hμ1 hAlgebraMapEqMapOne hAlgebraMapIdentity_129 (fun i h1 h2 => htv i h1 (h2.trans hDLeN))
  set u : ℝ := μ ^ ((d : ℝ)⁻¹) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hμ0 _
  have hu1 : u ≤ 1 := Real.rpow_le_one hμ0 hμ1 (by positivity)
  have hud : u ^ d = μ := Real.rpow_inv_natCast_pow hμ0 (by omega)
  have hz : χ ψ ^ d = ∑ j ∈ Finset.range d,
      (-χ (algebraMap L K (e (j + 1)))) * χ ψ ^ (d - (j + 1)) := by
    have h := congrArg χ oneLeExpExp
    rw [map_sum, map_zero, Finset.sum_range_succ'] at h
    simp only [Algebra.smul_def, map_mul, map_pow] at h
    rw [he0, map_one, map_one, one_mul, Nat.sub_zero] at h
    simp only [neg_mul, Finset.sum_neg_distrib]
    linear_combination h
  have hGLeLam : 0 ≤ (1 + B₁) * P ^ w := mul_nonneg (by linarith) (pow_nonneg hP0.le w)
  have hzb := normLeMul_8 (χ ψ) d hd1Impl (fun j => -χ (algebraMap L K (e j)))
    ((1 + B₁) * P ^ w * u) (mul_nonneg hGLeLam hu0) (by
      intro j h1 h2
      show ‖-χ (algebraMap L K (e j))‖ ≤ _
      rw [norm_neg]
      calc ‖χ (algebraMap L K (e j))‖ ≤ ((1 + B₁) * P ^ w) ^ j * μ := hbnd j h1 h2
        _ ≤ ((1 + B₁) * P ^ w) ^ j * u ^ j := by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg hGLeLam j)
            rw [← hud]
            exact pow_le_pow_of_le_one hu0 hu1 h2
        _ = _ := (mul_pow _ _ _).symm) hz
  have hdel : χ (endInProof_2 F b) = ∏ l, (T - σ (b l)) := by
    unfold endInProof_2
    rw [map_prod]
    exact Finset.prod_congr rfl fun l _ => map_sub χ _ _
  have hnz : ‖χ ψ‖ = ‖χ φ‖ * ρ ^ w * P ^ w := by
    rw [hψ, map_mul, map_pow, norm_mul, norm_pow, hdel, norm_prod,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), ← hLamBound_4, mul_pow, mul_assoc]
  have hMvPolynomialEqZero_2 : 0 < P ^ w := pow_pos hP0 w
  have h1 : ‖χ φ‖ * ρ ^ w ≤ d * (1 + B₁) * u := by
    rw [hnz] at hzb
    have e' : (d : ℝ) * ((1 + B₁) * P ^ w * u) = (d * (1 + B₁) * u) * P ^ w := by ring
    rw [e'] at hzb
    exact le_of_mul_le_mul_right hzb hMvPolynomialEqZero_2
  have hHLInProof : (d : ℝ) ≤ N₀ := by exact_mod_cast hDLeN
  have hu' : u ≤ μ ^ (1 / (N₀ : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_ge' hμ0 hμ1 (by positivity)
    rw [← one_div]
    exact one_div_le_one_div_of_le (by exact_mod_cast hd1Impl) hHLInProof
  calc ‖χ φ‖ * ρ ^ w ≤ d * (1 + B₁) * u := h1
    _ ≤ N₀ * (1 + B₁) * μ ^ (1 / (N₀ : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hHLInProof (by linarith)) hu' hu0 (by positivity)

end Arithmetic.Parshin.ConeFintypeDecEqLabelData.SubResPrimesWordData
