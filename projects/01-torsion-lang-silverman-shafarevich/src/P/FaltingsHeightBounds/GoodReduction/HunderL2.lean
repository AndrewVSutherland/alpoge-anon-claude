module
public import P.FaltingsHeightBounds.GoodReduction.ValuationSubring
public import P.FaltingsHeightBounds.GoodReduction.HaveIEssFiniteType2
public import P.FaltingsHeightBounds.GoodReduction.FiniteDimensionalOfRestrictScalars
public import P.FaltingsHeightBounds.GoodReduction.HunderL
public import P.FaltingsHeightBounds.GoodReduction.PushNegFractionalIdeal
public import P.FaltingsHeightBounds.GoodReduction.HeightOneSpectrum
public import P.FaltingsHeightBounds.GoodReduction.HspanKaehlerDifferential

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Neron
open NumberField IsDedekindDomain Module
open scoped nonZeroDivisors

namespace ArithmeticAbelianHeightsCondition_12

theorem logHeightBound_3 {n z P Q E logLeNatAbs : ℝ} (hE : 0 < E) (hQ : 0 < Q) (hP : 0 ≤ P) (hlg : 0 ≤ logLeNatAbs)
    (h : E * n ≤ -z) : n * P / Q * logLeNatAbs ≤ -(z * P / (E * Q)) * logLeNatAbs := by
  have e1 : n * P / Q = (E * n) * P / (E * Q) := by
    field_simp
  rw [e1, show -(z * P / (E * Q)) = (-z) * P / (E * Q) by ring]
  gcongr

theorem eRealIdentity_2 {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

theorem valueNeZero_325 {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    {ω : ⋀[K]^g Ω[K⁄L]} {I : FractionalIdeal (𝓞 L)⁰ L} (hI : (I : Set L) = smoothMultipliers L (𝓞 L) ω) :
    ω ≠ 0 := by
  rintro rfl
  have huniv : ∀ b : L, b ∈ I := by
    intro b
    have hb : b ∈ (I : Set L) := by
      rw [hI]
      intro O _ _
      rw [smul_zero]
      exact ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
    exact hb
  obtain ⟨a, ha, hint⟩ := I.isFractional
  have ha0 : algebraMap (𝓞 L) L a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 (nonZeroDivisors.ne_zero ha)
  apply RingOfIntegers.not_isField L
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {r} hr => ?_⟩
  have hr0 : algebraMap (𝓞 L) L r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 hr
  obtain ⟨t, ht⟩ := hint ((algebraMap (𝓞 L) L (a * r))⁻¹) (huniv _)
  refine ⟨t, IsFractionRing.injective (𝓞 L) L ?_⟩
  rw [map_mul, ht, Algebra.smul_def, map_mul, map_one]
  field_simp

theorem tBound_20 {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : TopFormModel L K g) {L₁ K₁ L₄ mvPolynomialInProof_61 : Type} [Field L₁] [NumberField L₁] [Algebra L L₁] [Field K₁]
    [Algebra L₁ K₁] [Algebra K K₁] [Field L₄] [NumberField L₄] [Field mvPolynomialInProof_61] [Algebra L L₄] [Algebra L₁ L₄]
    [Algebra L₄ mvPolynomialInProof_61] [Algebra K mvPolynomialInProof_61] [Algebra K₁ mvPolynomialInProof_61] [Algebra L₁ mvPolynomialInProof_61] [IsScalarTower L L₁ L₄]
    [IsScalarTower L₁ L₄ mvPolynomialInProof_61] [IsScalarTower L₁ K₁ mvPolynomialInProof_61] [IsScalarTower K K₁ mvPolynomialInProof_61]
    (submoduleSpanInProof_52 : ValuationSubringKaehlerCondition) (hvalImpl : NumberFieldHeightOneSpectrum_61)
    (w : HeightOneSpectrum (𝓞 L)) (w₁ : HeightOneSpectrum (𝓞 L₁)) (w₄ : HeightOneSpectrum (𝓞 L₄))
    (I : FractionalIdeal (𝓞 L₁)⁰ L₁) (O₁ : Subalgebra (𝓞 L₁) K₁) (subalgebraInProof_273 : Subalgebra (𝓞 L₄) mvPolynomialInProof_61) (T : Fin g → K₁)
    (hw₁ : IsAbovePlace w w₁) (hw₄ : IsAbovePlace w₁ w₄) (hT : CommGroupTopologicalSpaceOpenData w₁ O₁ T)
    (hT₄ : CommGroupTopologicalSpaceOpenData w₄ subalgebraInProof_273 (algebraMap K₁ mvPolynomialInProof_61 ∘ T)) (hsub : ∀ x ∈ O₁, algebraMap K₁ mvPolynomialInProof_61 x ∈ subalgebraInProof_273)
    (regularOnAlgebraMap_2 : ∀ c : L₁, c ≠ 0 → RegularOn L₁ O₁ (algebraMap L₁ K₁ c • m.algebraMapCoeff L₁ K₁) →
      FractionalIdeal.count L₁ w₁ I ≤ placeOrder w₁ c)
    (hNeInProof : m.algebraMapCoeff L₄ mvPolynomialInProof_61 ≠ 0) :
    ∀ t ∈ m.inLogLatticeAlgebraMap w w₄ (valuationSubringInProof_16 subalgebraInProof_273 hT₄.smooth.1), fractionalIdealCount w w₁ I ≤ t := by
  classical
  choose A hA using fun j : Fin g =>
    adjoinEqSum (L := L₁) (O₁ : Set K₁) hT.smooth.1 T hT.span (algebraMap K K₁ (m.coord j : K))
  have hAlgebraMapIdentity_63 : m.algebraMapCoeff L₁ K₁ = (algebraMap K K₁ (m.coeff : K) * (Matrix.of A).det) •
      exteriorPower.ιMulti K₁ g (fun i => KaehlerDifferential.D L₁ K₁ (T i)) := by
    unfold TopFormModel.algebraMapCoeff
    simp_rw [hA]
    rw [exteriorPowerEqMatrix, smul_smul]
  have hKaehlerDifferentialIdentity_2 : ∀ j, KaehlerDifferential.D L₄ mvPolynomialInProof_61 (algebraMap K mvPolynomialInProof_61 (m.coord j : K)) =
      ∑ i, algebraMap K₁ mvPolynomialInProof_61 (A j i) • KaehlerDifferential.D L₄ mvPolynomialInProof_61 (algebraMap K₁ mvPolynomialInProof_61 (T i)) := by
    intro j
    rw [IsScalarTower.algebraMap_apply K K₁ mvPolynomialInProof_61]
    exact kaehlerDifferentialEqAlgebraMap T _ (A j) (hA j)
  have hMvPolynomialEqAlgebraMap_4 : m.algebraMapCoeff L₄ mvPolynomialInProof_61 = algebraMap K₁ mvPolynomialInProof_61 (algebraMap K K₁ (m.coeff : K) * (Matrix.of A).det) •
      exteriorPower.ιMulti mvPolynomialInProof_61 g (fun i => KaehlerDifferential.D L₄ mvPolynomialInProof_61 ((algebraMap K₁ mvPolynomialInProof_61 ∘ T) i)) := by
    unfold TopFormModel.algebraMapCoeff
    simp_rw [hKaehlerDifferentialIdentity_2]
    rw [exteriorPowerEqMatrix, smul_smul, IsScalarTower.algebraMap_apply K K₁ mvPolynomialInProof_61 (m.coeff : K), map_mul,
      RingHom.map_det]
    rfl
  set h₁ := algebraMap K K₁ (m.coeff : K) * (Matrix.of A).det with algebraMapCoeff_6
  set W := exteriorPower.ιMulti mvPolynomialInProof_61 g (fun i => KaehlerDifferential.D L₄ mvPolynomialInProof_61 ((algebraMap K₁ mvPolynomialInProof_61 ∘ T) i))
  have hW : W ≠ 0 := fun h => hNeInProof (by rw [hMvPolynomialEqAlgebraMap_4, h, smul_zero])
  have hh₁ : algebraMap K₁ mvPolynomialInProof_61 h₁ ≠ 0 := fun h => hNeInProof (by rw [hMvPolynomialEqAlgebraMap_4, h, zero_smul])
  have hAddBound_45 : h₁ ≠ 0 := fun h => hh₁ (by rw [h, map_zero])
  rintro t ⟨c, hc0, eReal_37, rfl⟩
  have hMvPolynomialIdentity_127 := hvalImpl L₄ mvPolynomialInProof_61 w₄ subalgebraInProof_273 hT₄.smooth hT₄.above
  obtain ⟨a, ha, heq⟩ := submoduleSpanInProof_52 L₄ mvPolynomialInProof_61 g (valuationSubringInProof_16 subalgebraInProof_273 hT₄.smooth.1) (algebraMap K₁ mvPolynomialInProof_61 ∘ T) hT₄.span
    (fun y hy => by
      obtain ⟨c', hc', h1, h2⟩ := hMvPolynomialIdentity_127 y hy
      exact ⟨c', (map_ne_zero _).2 hc', h1, h2⟩) (algebraMap L₄ mvPolynomialInProof_61 c) _ eReal_37
  have hψ : algebraMap K₁ mvPolynomialInProof_61 h₁ = algebraMap L₄ mvPolynomialInProof_61 c * a := by
    have h0 : (algebraMap K₁ mvPolynomialInProof_61 h₁ - algebraMap L₄ mvPolynomialInProof_61 c * a) • W = 0 := by
      rw [sub_smul, mul_smul, ← heq, ← hMvPolynomialEqAlgebraMap_4, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right hW)
  obtain ⟨c₀, hc₀, hq1Impl, hq2Impl⟩ := hvalImpl L₁ K₁ w₁ O₁ hT.smooth hT.above h₁ hAddBound_45
  have hreg : RegularOn L₁ O₁ (algebraMap L₁ K₁ c₀⁻¹ • m.algebraMapCoeff L₁ K₁) := by
    refine ⟨1, fun _ => h₁ / algebraMap L₁ K₁ c₀, fun _ => T, fun _ => ⟨hq1Impl, hT.mem⟩, ?_⟩
    rw [hAlgebraMapIdentity_63, smul_smul, Fin.sum_univ_one, map_inv₀, div_eq_mul_inv, mul_comm]
  have hcountImpl := regularOnAlgebraMap_2 c₀⁻¹ (inv_ne_zero hc₀) hreg
  rw [placeOrderIdentity_2] at hcountImpl
  have hb0Impl : algebraMap L₁ L₄ c₀ ≠ 0 := (map_ne_zero _).2 hc₀
  have hmem : algebraMap L₄ mvPolynomialInProof_61 (algebraMap L₁ L₄ c₀ / c) ∈ subalgebraInProof_273 := by
    have h2 := mul_mem (hsub _ hq2Impl) ha
    convert h2 using 1
    have hc4Impl : algebraMap L₄ mvPolynomialInProof_61 c ≠ 0 := (map_ne_zero _).2 hc0
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hψ
      exact hh₁ hψ
    rw [map_div₀, ← IsScalarTower.algebraMap_apply L₁ L₄ mvPolynomialInProof_61, IsScalarTower.algebraMap_apply L₁ K₁ mvPolynomialInProof_61,
      map_div₀ (algebraMap K₁ mvPolynomialInProof_61), hψ]
    field_simp
  have hvImpl := (hT₄.above _).1 hmem
  rw [valuationIffNumberField _ (div_ne_zero hb0Impl hc0), div_eq_mul_inv, placeOrderIdentity _ hb0Impl (inv_ne_zero hc0),
    placeOrderIdentity_2] at hvImpl
  obtain ⟨e, he, hmul⟩ := placeOrderIdentity_5 hw₄
  rw [hmul c₀ hc₀] at hvImpl
  have inlInr := idealNeZero_2 w
  have hP := placeOrderPos w
  have hQ : 0 < placeOrder w₁ (algebraMap L L₁ (Ideal.absNorm w.asIdeal : L)) :=
    (valuationSubringIff _ ((map_ne_zero _).2 inlInr)).1 ((hw₁ _).2 ((valuationSubringIff w inlInr).2 hP))
  have differentiableOnEqExp : 0 ≤ Real.log (Ideal.absNorm w.asIdeal) := by
    have hn : Ideal.absNorm w.asIdeal ≠ 0 := fun h => inlInr (by simp [h])
    exact Real.log_nonneg (Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn))
  have hz : e * FractionalIdeal.count L₁ w₁ I ≤ -placeOrder w₄ c := by nlinarith
  have hLogLeR_2 : (e : ℝ) * FractionalIdeal.count L₁ w₁ I ≤ -(placeOrder w₄ c : ℝ) := by exact_mod_cast hz
  unfold fractionalIdealCount normalizedLogAbs
  rw [IsScalarTower.algebraMap_apply L L₁ L₄, hmul _ ((map_ne_zero _).2 inlInr)]
  rw [Int.cast_mul]
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hQR : (0 : ℝ) < placeOrder w₁ (algebraMap L L₁ (Ideal.absNorm w.asIdeal : L)) := by exact_mod_cast hQ
  have hPR : (0 : ℝ) < placeOrder w (Ideal.absNorm w.asIdeal : L) := by exact_mod_cast hP
  exact logHeightBound_3 heR hQR hPR.le differentiableOnEqExp hLogLeR_2


theorem algebraMapMembership_9 {L : Type} [Field L] [NumberField L] {L₄ mvPolynomialInProof_61 : Type} [Field L₄]
    [NumberField L₄] [Field mvPolynomialInProof_61] [Algebra L L₄] [Algebra L₄ mvPolynomialInProof_61]
    (hvalImpl : NumberFieldHeightOneSpectrum_61) (w : HeightOneSpectrum (𝓞 L)) (w₄ : HeightOneSpectrum (𝓞 L₄))
    (subalgebraInProof_273 : Subalgebra (𝓞 L₄) mvPolynomialInProof_61) (hw₄ : IsAbovePlace w w₄) (hsmImpl : IsSmoothPlace L₄ subalgebraInProof_273)
    (hAlgebraMapIffValuation : ∀ c : L₄, algebraMap L₄ mvPolynomialInProof_61 c ∈ subalgebraInProof_273 ↔ w₄.valuation L₄ c ≤ 1) :
    ∀ x : mvPolynomialInProof_61, ∃ k : ℕ, algebraMap L₄ mvPolynomialInProof_61 (algebraMap L L₄ ((Ideal.absNorm w.asIdeal : L) ^ k)) * x ∈ subalgebraInProof_273 := by
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simp⟩
  obtain ⟨c, hc, hxc, -⟩ := hvalImpl L₄ mvPolynomialInProof_61 w₄ subalgebraInProof_273 hsmImpl hAlgebraMapIffValuation x hx
  obtain ⟨e, he, hmul⟩ := placeOrderIdentity_5 hw₄
  have inlInr := idealNeZero_2 w
  have extInProof_11 : algebraMap L L₄ (Ideal.absNorm w.asIdeal : L) ≠ 0 := (map_ne_zero _).2 inlInr
  have hpo : 0 < placeOrder w₄ (algebraMap L L₄ (Ideal.absNorm w.asIdeal : L)) := by
    rw [hmul _ inlInr]
    exact mul_pos he (placeOrderPos w)
  refine ⟨(-placeOrder w₄ c).toNat, ?_⟩
  set k := (-placeOrder w₄ c).toNat
  have hc' : algebraMap L₄ mvPolynomialInProof_61 c ≠ 0 := (map_ne_zero _).2 hc
  have key : algebraMap L₄ mvPolynomialInProof_61 (algebraMap L L₄ ((Ideal.absNorm w.asIdeal : L) ^ k)) * x =
      algebraMap L₄ mvPolynomialInProof_61 (algebraMap L L₄ (Ideal.absNorm w.asIdeal : L) ^ k * c) * (x / algebraMap L₄ mvPolynomialInProof_61 c) := by
    rw [map_pow, map_mul]
    field_simp
  rw [key]
  refine mul_mem ?_ hxc
  rw [hAlgebraMapIffValuation, valuationIffNumberField _ (mul_ne_zero (pow_ne_zero _ extInProof_11) hc),
    placeOrderIdentity _ (pow_ne_zero _ extInProof_11) hc, ← zpow_natCast, placeOrderIdentity_3]
  have hk : -placeOrder w₄ c ≤ (k : ℤ) := Int.self_le_toNat _
  nlinarith

theorem hstabLetI (hupImpl : NumberFieldSubalgebraCondition_2) (hres : NumberFieldTopFormModelCondition_3) (hgeImpl : NumberFieldTopFormModelCondition_8)
    (hch : NumberFieldHeightOneSpectrum_64) (hvalImpl : NumberFieldHeightOneSpectrum_61) (hsum : NumberFieldTopFormModelCondition_18) (hnorm : NumberFieldFractionalIdealCondition_6)
    (hcomp : NumberFieldIsAlgebraicCondition_3) (eReal_13 : NumberFieldCondition_37) (regularOnAlgebraMap_2 : NumberFieldFractionalIdealCondition_7) (submoduleSpanInProof_52 : ValuationSubringKaehlerCondition) :
    NumberFieldTopFormModelCondition_5 := by
  intro g L K _ _ _ _ m H halg hreg hstab
  obtain ⟨L₁, _, _, a, logHeightLeFinrank⟩ := hstab
  letI : Algebra L L₁ := a.toAlgebra
  obtain ⟨K₁, _, _, _, hK₁, htbImpl⟩ := hcomp L K L₁ g (fun j => (m.coord j : K)) halg m.isTranscendenceBasis
  obtain ⟨I, hI0, fractionalIdeal_6, hIH⟩ := logHeightLeFinrank L₁ K₁ (RingHom.id L₁) hK₁
  obtain ⟨selImpl, hInrIdentity, hfin, hle⟩ := hnorm L L₁ I hI0
  have hloc : ∀ w, ((fractionalIdealCount w (selImpl w) I : ℝ) : EReal) ≤ m.eReal_2 w := by
    intro w
    apply hgeImpl g L K m w
    intro L₃ _ _ _ K₃ _ _ _ _ _ _ w₃ hinj hadj hw₃
    obtain ⟨L₄, mvPolynomialInProof_61, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, w₄, depCondition_6, ltTransPolynomialIdentityLt, hcKImpl, hc1⟩ :=
      eReal_13 L K L₁ K₁ L₃ K₃ w (selImpl w) w₃ halg hK₁ hinj hadj (hInrIdentity w) hw₃
    obtain ⟨O₁, hAway, hSel, hbdImpl⟩ := regularOnAlgebraMap_2 L₁ K₁ g (m.algebraMapCoeff L₁ K₁) I hI0 fractionalIdeal_6 (selImpl w)
    obtain ⟨T, hT⟩ := hch L₁ K₁ g (selImpl w) O₁ _ htbImpl hAway hSel
    obtain ⟨subalgebraInProof_273, hT₄, hsub⟩ := hupImpl L₁ K₁ g (selImpl w) O₁ T hT L₄ mvPolynomialInProof_61 w₄ hc1 depCondition_6
    have hIsCompositumEqBy : IsCompositum ((algebraMap L₁ L₄).comp a) (algebraMap L K) (algebraMap L₄ mvPolynomialInProof_61) (algebraMap K mvPolynomialInProof_61) := by
      rwa [show (algebraMap L₁ L₄).comp a = algebraMap L L₄ from (IsScalarTower.algebraMap_eq L L₁ L₄).symm]
    obtain ⟨hMvPolynomialAlgebraMap_2, -, hMvPolynomialAlgebraMap_3, -⟩ := logHeightLeFinrank L₄ mvPolynomialInProof_61 (algebraMap L₁ L₄) hIsCompositumEqBy
    have hNeInProof := valueNeZero_325 hMvPolynomialAlgebraMap_3
    obtain ⟨hIsAbovePlaceEqBy, hMvPolynomialValuationSubring⟩ := hres g L K m w _ L₃ L₄ K₃ mvPolynomialInProof_61 w₃ w₄ (valuationSubringInProof_16 subalgebraInProof_273 hT₄.smooth.1) ltTransPolynomialIdentityLt hT₄.above
      (tBound_20 m submoduleSpanInProof_52 hvalImpl w (selImpl w) w₄ I O₁ subalgebraInProof_273 T (hInrIdentity w) depCondition_6 hT hT₄ hsub hbdImpl hNeInProof)
    refine ⟨_, hIsAbovePlaceEqBy, ?_, hMvPolynomialValuationSubring⟩
    have hw₄ : IsAbovePlace w w₄ := fun c => by rw [IsScalarTower.algebraMap_apply L L₃ L₄, ltTransPolynomialIdentityLt, hw₃]
    intro x
    obtain ⟨k, hk⟩ := algebraMapMembership_9 hvalImpl w w₄ subalgebraInProof_273 hw₄ hT₄.smooth hT₄.above (algebraMap K₃ mvPolynomialInProof_61 x)
    refine ⟨k, ?_⟩
    rw [ValuationSubring.mem_comap, map_mul, IsScalarTower.algebraMap_apply L L₃ K₃,
      ← IsScalarTower.algebraMap_apply L₃ K₃ mvPolynomialInProof_61, IsScalarTower.algebraMap_apply L₃ L₄ mvPolynomialInProof_61,
      ← IsScalarTower.algebraMap_apply L L₃ L₄]
    exact hk
  have hS := hsum g L K m _ hfin hloc
  have hExpBound_8 : ∀ s, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.eNNReal s) =
      ((Real.log (m.eNNReal s).toReal / 2 : ℝ) : EReal) := by
    intro s
    rw [ENNReal.log_pos_real (hreg s).1.ne' (hreg s).2.ne, ← EReal.coe_mul]
    congr 1
    ring
  have hRangeEqInfinitePlace_2 : ∑ s : L →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.eNNReal s) =
      ((∑ s : L →+* ℂ, Real.log (m.eNNReal s).toReal / 2 : ℝ) : EReal) := by
    simp_rw [hExpBound_8]
    exact (eRealIdentity_2 _ _).symm
  unfold TopFormModel.eReal
  rw [hRangeEqInfinitePlace_2]
  set A := ∑ s : L →+* ℂ, Real.log (m.eNNReal s).toReal / 2
  set S := ∑ᶠ w, fractionalIdealCount w (selImpl w) I
  have hd : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hd₁ : (0 : ℝ) < finrank ℚ L₁ := by exact_mod_cast Module.finrank_pos
  have hRealEqTrue : -(S + A) ≤ finrank ℚ L * H := by
    have h2 := mul_le_mul_of_nonneg_left hIH hd.le
    have e1 : (finrank ℚ L : ℝ) * -(Real.log (FractionalIdeal.absNorm I) / finrank ℚ L₁ + A / finrank ℚ L) =
        -((finrank ℚ L : ℝ) / finrank ℚ L₁ * Real.log (FractionalIdeal.absNorm I)) - A := by
      field_simp
      ring
    linarith
  calc -(m.eReal_4 + (A : EReal)) ≤ -((S : EReal) + A) := EReal.neg_le_neg_iff.2 (add_le_add_left hS _)
    _ = ((-(S + A) : ℝ) : EReal) := by rw [EReal.coe_neg, EReal.coe_add]
    _ ≤ _ := EReal.coe_le_coe_iff.2 hRealEqTrue

end ArithmeticAbelianHeightsCondition_12

open ArithmeticAbelianHeightsCondition_12 in
public theorem hunderL : ArithmeticAbelianHeightsCondition_12 := fun hupImpl hres hgeImpl =>
  hstabLetI hupImpl hres hgeImpl haveIEssFiniteType_2 haveIEssFiniteType toFinsetFinsumEqSum haveIOfRestrictScalarsFinite
    finiteDimensionalOfRestrictScalars_2 hunderL_2 pushNegFractionalIdeal hspanKaehlerDifferential

end Arithmetic.AbelianHeights.Neron
