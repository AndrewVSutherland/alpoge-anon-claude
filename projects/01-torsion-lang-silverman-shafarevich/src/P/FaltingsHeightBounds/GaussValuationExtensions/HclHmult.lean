module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.GaussValuationExtensions.HaveIOfAlgebraMapEq
public import P.FaltingsHeightBounds.GaussValuationExtensions.AlgebraMapEqFinrank
public import P.FaltingsHeightBounds.HeightBaseChange.AlgebraMapToAlgebra
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.LogProdNormNeZeroIff

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open Module NumberField IsDedekindDomain Neron
open scoped NNReal ENNReal nonZeroDivisors

namespace DepMatrixCondition

theorem algebraMapEqZero_2 {K L₁ : Type} [Field K] [NumberField K] [Field L₁] [NumberField L₁] (a : K →+* AlgebraicClosureCarrier)
    (e : L₁ →+* AlgebraicClosureCarrier) (c : AlgebraicClosureCarrier) : ∃ (L₂ : Type) (_ : Field L₂) (_ : NumberField L₂) (a₂ : L₂ →+* AlgebraicClosureCarrier)
      (i : K →+* L₂) (i₁ : L₁ →+* L₂) (c₀ : L₂), a₂.comp i = a ∧ a₂.comp i₁ = e ∧ a₂ c₀ = c := by
  let aQ := a.toRatAlgHom
  let eQImpl := e.toRatAlgHom
  haveI : FiniteDimensional ℚ aQ.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField aQ).toLinearEquiv
  haveI : FiniteDimensional ℚ eQImpl.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField eQImpl).toLinearEquiv
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {c}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral c)
  let F := aQ.fieldRange ⊔ eQImpl.fieldRange ⊔ IntermediateField.adjoin ℚ {c}
  haveI : NumberField F := { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ F).injective }
  refine ⟨F, inferInstance, inferInstance, algebraMap F AlgebraicClosureCarrier,
    a.codRestrict F.toSubfield fun x => (le_sup_left.trans le_sup_left : aQ.fieldRange ≤ F) ⟨x, rfl⟩,
    e.codRestrict F.toSubfield fun x => (le_sup_right.trans le_sup_left : eQImpl.fieldRange ≤ F) ⟨x, rfl⟩,
    ⟨c, (le_sup_right : IntermediateField.adjoin ℚ {c} ≤ F) (IntermediateField.mem_adjoin_simple_self ℚ c)⟩,
    ?_, ?_, rfl⟩
  · ext x; rfl
  · ext x; rfl

theorem fractionalIdeal {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {m : TopFormModel L K g} {H₁ H₂ : ℝ} (h : EventuallyDegreeBelowCondition m H₁) (hH : H₁ ≤ H₂) : EventuallyDegreeBelowCondition m H₂ := by
  obtain ⟨L₁, _, _, a, h⟩ := h
  refine ⟨L₁, inferInstance, inferInstance, a, fun L' K' _ _ _ _ _ b hb => ?_⟩
  obtain ⟨I, hI, hIs, hle⟩ := h L' K' b hb
  exact ⟨I, hI, hIs, hle.trans hH⟩

theorem logBound_7 {x : ℝ≥0} {A A' : ℝ≥0∞} {r : ℕ} (hx : 0 < x) (hA : 0 < A) (hA' : A < ⊤) (hB : 0 < A')
    (hB' : A' < ⊤) (h : (x : ℝ≥0∞) ^ 2 * A' ≤ A ^ r) :
    2 * Real.log x + Real.log A'.toReal ≤ r * Real.log A.toReal := by
  have h' := ENNReal.toReal_mono (ENNReal.pow_ne_top hA'.ne) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.coe_toReal] at h'
  have hToRealEqENNReal : 0 < A.toReal := ENNReal.toReal_pos hA.ne' hA'.ne
  have hToRealEqENNReal_2 : 0 < A'.toReal := ENNReal.toReal_pos hB.ne' hB'.ne
  have hxpos : (0 : ℝ) < x := hx
  have differentiableOnEqExp := Real.log_le_log (by positivity) h'
  rw [Real.log_mul (by positivity) hToRealEqENNReal_2.ne', Real.log_pow, Real.log_pow] at differentiableOnEqExp
  push_cast at differentiableOnEqExp
  linarith

theorem maxLeRange_4 {x y : ℝ≥0} {N N' : ℝ≥0∞} {r : ℕ} (hx : x ≠ 0) (h1 : 1 ≤ (y : ℝ≥0∞) * N')
    (h : (x : ℝ≥0∞) * N' ≤ N ^ r) : 1 ≤ ((x⁻¹ * y : ℝ≥0) : ℝ≥0∞) * N ^ r := by
  have hxy : x⁻¹ * y * x = y := by rw [mul_comm x⁻¹ y, mul_assoc, inv_mul_cancel₀ hx, mul_one]
  calc (1 : ℝ≥0∞) ≤ (y : ℝ≥0∞) * N' := h1
    _ = ((x⁻¹ * y : ℝ≥0) : ℝ≥0∞) * ((x : ℝ≥0∞) * N') := by
      rw [← mul_assoc, ← ENNReal.coe_mul, hxy]
    _ ≤ ((x⁻¹ * y : ℝ≥0) : ℝ≥0∞) * N ^ r := by gcongr

end DepMatrixCondition

public theorem hclHmult : FilterConditionCondition := by
  intro hclInProof powLePowRight_3 hclosedInProof_5 baseInProof_25 valuationCondition_92 lKCondition K E F _ _ _ _ _ _ a ψ hclImpl L E' F' _ _ _ _ _ _ b ψ' hcl'
    g g' r m m' c H hr hc hreg hIdealEqBy_3 hmult hloc hExpBound_8 hbelow
  classical
  obtain ⟨L₁, _, _, a₁, hm'⟩ := hbelow
  obtain ⟨e₁, he₁⟩ := (hclInProof L b).2.2.2 L₁ a₁
  obtain ⟨L₂, _, _, a₂, iK, i₁, c₀, hILeK, hi₁, hc₀⟩ := DepMatrixCondition.algebraMapEqZero_2 a e₁ c
  obtain ⟨⟨K₂, _, _, _, hK₂⟩, hψ₂⟩ := (powLePowRight_3 K E F a ψ hclImpl).2 L₂ iK a₂ hILeK
  obtain ⟨ψ₂, hIsClosedEqIsClosedOfMemIrreducible_2, hFractionalIdeal_12, -⟩ := hψ₂ K₂ hK₂
  letI : Algebra K L₂ := iK.toAlgebra
  obtain ⟨m₂, hx₂, hf₂, ha₂⟩ := algebraMapToAlgebra g K L₂ E K₂ (algebraMap E K₂) hK₂ m
  obtain ⟨hAddEqBy_29, hdownImpl⟩ := haveIOfAlgebraMapEq g K L₂ E K₂ (algebraMap E K₂) m m₂ hK₂ hx₂ hf₂ ha₂
  have hj : a₂.comp (i₁.comp a₁) = b := by rw [← RingHom.comp_assoc, hi₁, he₁]
  obtain ⟨⟨hHcl_2, _, _, _, hHcl_3⟩, hHcl⟩ := (powLePowRight_3 L E' F' b ψ' hcl').2 L₂ (i₁.comp a₁) a₂ hj
  obtain ⟨hFractionalIdeal_7, hFractionalIdeal_13, hFractionalIdeal_15, -⟩ := hHcl hHcl_2 hHcl_3
  obtain ⟨I, hI0, hIeq, hIH⟩ := hm' L₂ hHcl_2 i₁ hHcl_3
  have hpt' : ∀ e, hFractionalIdeal_7 (algebraMap E' hHcl_2 e) = ψ' e := fun e => congrArg (· e) hFractionalIdeal_15
  have hptImpl : ∀ e, ψ₂ (algebraMap E K₂ e) = ψ e := fun e => congrArg (· e) hFractionalIdeal_12
  have hPowerSeriesDistinct_2 : c₀ ≠ 0 := by rintro rfl; exact hc (by rw [← hc₀, map_zero])
  have hIsTranscendenceBasisEqBy : BijectiveOfRealCondition L₂ (algebraMap E' hHcl_2 ∘ fun j => (m'.coord j : E')) := by
    rw [(baseInProof_25 L₂ hHcl_2 F' a₂ hFractionalIdeal_7 hFractionalIdeal_13 g' 0 _).1]
    have h := (baseInProof_25 L E' F' b ψ' hcl' g' 0 (fun j => (m'.coord j : E'))).1.mp ((hclosedInProof_5 L E' g').1 m').1
    convert h using 1
    funext j
    simp [hpt']
  have hN := valuationCondition_92 L₂ hHcl_2 F' a₂ hFractionalIdeal_7 hFractionalIdeal_13 g' (algebraMap E' hHcl_2 m'.coeff)
    (algebraMap E' hHcl_2 ∘ fun j => (m'.coord j : E')) I hIsTranscendenceBasisEqBy hI0 (by rw [hIeq]; rfl)
  set J : FractionalIdeal (𝓞 L₂)⁰ L₂ := FractionalIdeal.spanSingleton (𝓞 L₂)⁰ c₀⁻¹ * I with hJdef
  have hJ0Impl : J ≠ 0 :=
    mul_ne_zero ((FractionalIdeal.spanSingleton_ne_zero_iff).mpr (inv_ne_zero hPowerSeriesDistinct_2)) hI0
  have hFractionalIdeal_3 : ∀ s : FieldPointAbsoluteValueStrictData, ∃ d ∈ J, 1 ≤ s.v (a₂ d) *
      valuationInProof_3 s (ψ₂ m₂.coeff) (fun j => ψ₂ (m₂.coord j)) ^ r := by
    intro s
    obtain ⟨c', hAddEqProd_2, h1⟩ := hN s
    refine ⟨c₀⁻¹ * c', FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hAddEqProd_2, ?_⟩
    have hx : s.v c ≠ 0 := (Valuation.ne_zero_iff s.v).mpr hc
    have hl := hloc s
    simp only [Function.comp_def, hpt'] at h1
    simp only [hf₂, hx₂, hptImpl]
    rw [map_mul, map_inv₀, hc₀, map_mul, map_inv₀]
    exact DepMatrixCondition.maxLeRange_4 hx h1 hl
  have hD := lKCondition L₂ K₂ F a₂ ψ₂ hIsClosedEqIsClosedOfMemIrreducible_2 g m₂ J r hJ0Impl hr (hAddEqBy_29.mpr hmult) hFractionalIdeal_3
  refine DepMatrixCondition.fractionalIdeal (hdownImpl _ hD) ?_
  have hσ : ∀ σ : L₂ →+* ℂ, 2 * Real.log ‖σ c₀‖ +
      Real.log (m'.eNNReal (σ.comp (i₁.comp a₁))).toReal ≤ r * Real.log (m.eNNReal (σ.comp iK)).toReal := by
    intro σ
    obtain ⟨τ, hτ⟩ := (hclInProof L₂ a₂).2.2.1 σ
    have h := hExpBound_8 τ
    have hb : τ.comp b = σ.comp (i₁.comp a₁) := by rw [← hj, ← RingHom.comp_assoc, hτ]
    have ha : τ.comp a = σ.comp iK := by rw [← hILeK, ← RingHom.comp_assoc, hτ]
    have hcc : τ c = σ c₀ := by rw [← hc₀, ← hτ]; rfl
    rw [hb, ha, hcc] at h
    have hx : 0 < ‖σ c₀‖₊ := nnnorm_pos.mpr ((map_ne_zero σ).mpr hPowerSeriesDistinct_2)
    have h' := DepMatrixCondition.logBound_7 hx (hreg _).1 (hreg _).2 (hIdealEqBy_3 _).1 (hIdealEqBy_3 _).2 h
    rwa [coe_nnnorm] at h'
  have hsum : 2 * (∑ σ : L₂ →+* ℂ, Real.log ‖σ c₀‖) +
      ∑ σ : L₂ →+* ℂ, Real.log (m'.eNNReal (σ.comp (i₁.comp a₁))).toReal ≤
      r * ∑ σ : L₂ →+* ℂ, Real.log (m.eNNReal (σ.comp iK)).toReal := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun σ _ => hσ σ
  rw [logProdNormNeZeroIff L₂ c₀ hPowerSeriesDistinct_2] at hsum
  have realInProof_78 : (∑ σ : L₂ →+* ℂ, Real.log (m'.eNNReal (σ.comp (i₁.comp a₁))).toReal) / finrank ℚ L₂ =
      (∑ t : L →+* ℂ, Real.log (m'.eNNReal t).toReal) / finrank ℚ L := by
    letI : Algebra L L₂ := (i₁.comp a₁).toAlgebra
    haveI : IsScalarTower ℚ L L₂ := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    haveI : FiniteDimensional L L₂ := Module.Finite.of_restrictScalars_finite ℚ L L₂
    exact NumberFieldTopFormModelCondition.algebraMapEqFinrank_3 (K := L) (L := L₂) fun t => Real.log (m'.eNNReal t).toReal
  have hNBound_5 : (Algebra.norm ℚ c₀ : ℝ) ≠ 0 := by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hPowerSeriesDistinct_2
  have hIdealEqPosOfNeZero_2 : (FractionalIdeal.absNorm I : ℝ) ≠ 0 := by
    exact_mod_cast FractionalIdeal.absNorm_eq_zero_iff.not.mpr hI0
  have hLogIdentity_9 : Real.log (FractionalIdeal.absNorm J) =
      -Real.log |(Algebra.norm ℚ c₀ : ℝ)| + Real.log (FractionalIdeal.absNorm I) := by
    have hinv : Algebra.norm ℚ c₀⁻¹ = (Algebra.norm ℚ c₀)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel₀ hPowerSeriesDistinct_2, map_one])
    rw [hJdef, map_mul, FractionalIdeal.absNorm_span_singleton, hinv, abs_inv, Rat.cast_mul, Rat.cast_inv,
      Rat.cast_abs, Real.log_mul (inv_ne_zero (abs_ne_zero.mpr hNBound_5)) hIdealEqPosOfNeZero_2, Real.log_inv]
  have hENNRealIdentity_17 : ∀ σ : L₂ →+* ℂ, m₂.eNNReal σ = m.eNNReal (σ.comp iK) := fun σ => ha₂ σ
  beta_reduce at hIH
  rw [← Finset.sum_div] at hIH
  simp only [hENNRealIdentity_17]
  rw [hLogIdentity_9, ← Finset.sum_div]
  have hn₂ : (0 : ℝ) < finrank ℚ L₂ := by exact_mod_cast Module.finrank_pos
  have hltImpl : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hrrImpl : (0 : ℝ) < r := by exact_mod_cast hr
  generalize (∑ σ : L₂ →+* ℂ, Real.log (m.eNNReal (σ.comp iK)).toReal) = S at hsum ⊢
  generalize (∑ σ : L₂ →+* ℂ, Real.log (m'.eNNReal (σ.comp (i₁.comp a₁))).toReal) = T₂ at hsum realInProof_78
  generalize (∑ t : L →+* ℂ, Real.log (m'.eNNReal t).toReal) = T at realInProof_78 hIH
  generalize Real.log |(Algebra.norm ℚ c₀ : ℝ)| = N₂ at hsum ⊢
  generalize Real.log (FractionalIdeal.absNorm I : ℝ) = memOfValuationLeOne_3 at hIH ⊢
  generalize (finrank ℚ L₂ : ℝ) = n₂ at hn₂ realInProof_78 hIH ⊢
  generalize (finrank ℚ L : ℝ) = idealInProof_5 at hltImpl realInProof_78 hIH
  generalize (r : ℝ) = rr at hrrImpl hsum ⊢
  have hT : T₂ = n₂ * (T / idealInProof_5) := by rw [← realInProof_78]; field_simp
  have key : -((-N₂ + memOfValuationLeOne_3) / rr + S / 2) / n₂ ≤ -(memOfValuationLeOne_3 / n₂ + T / 2 / idealInProof_5) / rr := by
    rw [div_le_div_iff₀ hn₂ hrrImpl]
    have e1 : ((-N₂ + memOfValuationLeOne_3) / rr + S / 2) * rr = -N₂ + memOfValuationLeOne_3 + rr * S / 2 := by
      rw [add_mul, div_mul_cancel₀ _ hrrImpl.ne']; ring
    have e2 : (memOfValuationLeOne_3 / n₂ + T / 2 / idealInProof_5) * n₂ = memOfValuationLeOne_3 + T₂ / 2 := by
      rw [add_mul, div_mul_cancel₀ _ hn₂.ne', hT]; ring
    rw [neg_mul, neg_mul, e1, e2]
    linarith
  have h2 := div_le_div_of_nonneg_right hIH hrrImpl.le
  linarith

end Arithmetic.AbelianHeights.Dual
