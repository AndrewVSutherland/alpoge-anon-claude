import P.EffectiveAbelianVarieties.ThetaValueHeights.Coord3

namespace ExplicitAbelianVarieties.ThetaHeights

open ThetaCharacteristics.K ChartsAndUniformization Matrix GaloisIsCommMonObjOfIsProperOfTheory NumberField Height Module CategoryTheory AlgebraicGeometry SubgroupRingAutMatrixActionData Filter MonObj
open AbelianSetting (Ground AbelianVariety)
open AbelianSetting.AbelianVariety

namespace GroundNumberFieldCondition_9

variable {K : Ground} [NumberField K] {A : AbelianVariety K} {m : ℕ}

private def valuationConditionIff (c : A.Charts m) : MatrixLinearIndependentCondition A.abelianVariety_4.grpProper_3.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

private def abelianVarietyGrpProper (P : A.AlgOfSizeQuotOfSizeCondition) : Pt A.abelianVariety_4.grpProper_3 (RingHom.id K) := Additive.ofMul P

private theorem existsAlgebraicNumbersDim (A : AbelianVariety K) : ∃ (ε : AlgebraicNumbers →+* ℂ) (U : _) (t : Fin (dim A.abelianVariety_4.grpProper_3) → _)
    (u : _ →+ Pt _ (ε.comp (algebraMap K AlgebraicNumbers))), OpensSurjSurjectiveData (X := A.abelianVariety_4.grpProper_3) (U := U) t u := by
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨ε⟩ : Nonempty (AlgebraicNumbers →+* ℂ) := ⟨(IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨_, u, U, t, -, h₁, h₂, h₃, h₄⟩ := ((AbelianSetting.abelianVarietyFactsAndExamples.1 K).2 A).2.2.2.1 (ε.comp (algebraMap K AlgebraicNumbers))
  exact ⟨ε, U, t, u, h₁, h₂, h₃, h₄⟩

private theorem xBound_24 {x c d : ℝ} (hd : 1 ≤ d) (h : x * d ≤ c) : x ≤ |c| := by
  rcases le_or_gt x 0 with hx | hx
  · exact hx.trans (abs_nonneg c)
  · nlinarith [le_abs_self c]

private theorem eqOrNe (un : AddSubgroupActionCondition) (rules : IndexAddSubgroupCondition) {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}
    {Y : SubgroupRingAutMatrixActionData g k Γ} {a : V (Fin g)} (fixed : Y.ArithmeticAbelianHeightsCondition_2 a) (j : ℕ) : Y.ArithmeticAbelianHeightsCondition_2 (j • a) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [zero_smul]
    intro σ
    have := (un _ _ _ Y σ).2.1 0 0 (by simp)
    have e : existsEncArr (0 : ZmultiplesCarrier (Fin g)) = 0 := by ext <;> simp [existsEncArr]
    rwa [e] at this
  · exact ((rules _ _ _ Y a 0 fixed).2 j (j • a) hj.ne' (by simp)).1

theorem existsLiftLaw (un : AddSubgroupActionCondition) (field : EvenValuationIdentityCondition) (free : NumberFieldLogHeightCondition_9) (compare : DepMatrixCondition)
    (rules : IndexAddSubgroupCondition) (lift : RealCondition) (law : RealCondition_3) (hMap_36 : RealCondition_4) (point : IsAlgClosedValuationCondition)
    (limit : MatrixNumberFieldCondition) (X : A.Charts m) (P : A.AlgOfSizeQuotOfSizeCondition) : ∃ q, X.TendstoHeightCondition P q := by
  obtain ⟨ε, U, t, u, hu⟩ := existsAlgebraicNumbersDim A
  obtain ⟨k, ⟨Z⟩⟩ := lift K _ ε m (valuationConditionIff X) U t u hu
  obtain ⟨Y, hY⟩ := law K _ ε m _ U t u hu k Z
  obtain ⟨mvPolynomialDistinct, ne, -⟩ := hMap_36 K _ ε m _ U t u hu k Z Y hY
  obtain ⟨a, fixed, ha⟩ := point K _ ε m _ U t u hu k Z Y (abelianVarietyGrpProper P) hY
  have index := submoduleMatrixDistinct (K := K) (e := ε)
  have xIdentity_26 := eqOrNe un rules fixed
  have key (j : ℕ) : ∃ w : (Fin 4 → Fin m) → K, IdealSpanCondition (ε.comp (algebraMap K AlgebraicNumbers)) w (Z.infinitePlaceEqZero · (j • a)) ∧
      X.heightImpl (P ^ j) + X.heightImpl (P ^ j)⁻¹ = logHeight w / (2 * finrank ℚ K) := by
    obtain ⟨x, hx⟩ := existsCoordNeZero X (P ^ j)
    obtain ⟨x', hx'⟩ := existsCoordNeZero X (P ^ j)⁻¹
    obtain ⟨w, hw, e⟩ := (ha j).2.2 x x' (by
      rw [natCast_zsmul]
      exact hx.imp fun _ h => ⟨h.1, h.2.1.isUnit, h.2.2⟩) (by
      rw [natCast_zsmul]
      exact hx'.imp fun _ h => ⟨h.1, h.2.1.isUnit, h.2.2⟩)
    rw [natCast_zsmul] at hw
    refine ⟨w, hw, ?_⟩
    rw [heightEqLogHeight X hx, heightEqLogHeight X hx', e]
    field_simp
  choose w hw derivationInProof_133 using key
  obtain ⟨mulMemToSubmodule, uniformPoints_10, natDegreeEqQ⟩ := field _ _ _ Y 4 (by norm_num) ⟨2, rfl⟩
  obtain ⟨L, _, _, i, -, hL⟩ := natDegreeEqQ _ index.1 le_rfl
  choose y hy using fun j : ℕ => hL (j • a) (xIdentity_26 j)
  obtain ⟨ℓ, hℓ⟩ := limit _ 4 Y.Ω (((4 : ℕ) : ℝ) • a) L i y Y.pNeEval (by norm_num) dvd_rfl fun j => by
    convert hy j using 1
    funext b
    simp only [valuationIdentity_18]
    rw [smul_comm]
  obtain ⟨L₁, _, _, i₁, c₁, h₁⟩ := compare _ _ _ Y 2 4 _ _ Z.infinitePlaceEqZero (valuationIdentity_18 4 Y.Ω) index.1 mvPolynomialDistinct mulMemToSubmodule ne
  obtain ⟨L₂, _, _, i₂, c₂, h₂⟩ := compare _ _ _ Y 4 2 _ _ (valuationIdentity_18 4 Y.Ω) Z.infinitePlaceEqZero index.1 mulMemToSubmodule mvPolynomialDistinct uniformPoints_10
  have d₁ : (1 : ℝ) ≤ finrank ℚ L₁ := Nat.one_le_cast.2 finrank_pos
  have d₂ : (1 : ℝ) ≤ finrank ℚ L₂ := Nat.one_le_cast.2 finrank_pos
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, ∀ j,
      D j = 16 * (logHeight (w j) / finrank ℚ K) - 4 * (logHeight (y j) / finrank ℚ L) := ⟨_, fun _ => rfl⟩
  have bound (j : ℕ) : |D j| ≤ |c₁| + |c₂| := by
    obtain ⟨x₁, y₁, hx₁, hy₁, le₁⟩ := h₁ _ (xIdentity_26 j)
    obtain ⟨x₂, y₂, hx₂, hy₂, le₂⟩ := h₂ _ (xIdentity_26 j)
    have e₁ := (div_eq_iff (by positivity)).1 (free _ L₁ K i₁ _ _ x₁ (w j) hx₁ (hw j))
    have e₂ := (div_eq_iff (by positivity)).1 (free _ L₁ L i₁ i _ y₁ (y j) hy₁ (hy j))
    have e₃ := (div_eq_iff (by positivity)).1 (free _ L₂ L i₂ i _ x₂ (y j) hx₂ (hy j))
    have e₄ := (div_eq_iff (by positivity)).1 (free _ L₂ K i₂ _ _ y₂ (w j) hy₂ (hw j))
    rw [e₁, e₂] at le₁
    rw [e₃, e₄] at le₂
    push_cast at le₁ le₂
    have a₁ := xBound_24 d₁ (x := - D j) (c := c₁) (by rw [hD]; linarith)
    have a₂ := xBound_24 d₂ (x := D j) (c := c₂) (by rw [hD]; linarith)
    rw [abs_le]
    constructor <;> linarith [abs_nonneg c₁, abs_nonneg c₂]
  have t₁ : Tendsto (fun j : ℕ => logHeight (y j) / (j : ℝ) ^ 2 / (16 * finrank ℚ L)) atTop
      (nhds (ℓ / (16 * finrank ℚ L))) :=
    hℓ.div_const _
  have t₂ : Tendsto (fun j : ℕ => D j / (64 * (j : ℝ) ^ 2)) atTop (nhds 0) := by
    have sq : Tendsto (fun j : ℕ => 64 * (j : ℝ) ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero_norm (fun j => ?_) ((tendsto_const_nhds (x := |c₁| + |c₂|)).div_atTop sq)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 64 * (j : ℝ) ^ 2)]
    exact div_le_div_of_nonneg_right (bound j) (by positivity)
  refine ⟨_, (t₁.add t₂).congr fun j => ?_⟩
  rw [derivationInProof_133 j, hD]
  ring

end GroundNumberFieldCondition_9

theorem uniformMordellCountSharpEqRoot : AddSubgroupActionCondition → EvenValuationIdentityCondition → NumberFieldLogHeightCondition_9 → DepMatrixCondition → IndexAddSubgroupCondition → RealCondition → RealCondition_3 → RealCondition_4 →
    IsAlgClosedValuationCondition → MatrixNumberFieldCondition → AbelianSetting.GroundNumberFieldCondition_9 :=
  fun un field free compare rules lift law hMap_36 point limit =>
    ⟨fun _ _ A => ⟨GroundNumberFieldCondition_9.mvPolynomialNeEqn A, fun P => ⟨GroundNumberFieldCondition_9.submoduleInclusion_5 P, fun _ X =>
      ⟨GroundNumberFieldCondition_9.existsCoordNeZero X P, fun _ hy => GroundNumberFieldCondition_9.heightEqLogHeight X hy,
        GroundNumberFieldCondition_9.existsLiftLaw un field free compare rules lift law hMap_36 point limit X P⟩⟩⟩,
      GroundNumberFieldCondition_9.abelianSettingGtTrue⟩

end ExplicitAbelianVarieties.ThetaHeights
