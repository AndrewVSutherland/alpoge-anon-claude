import P.MumfordTateHeights.ThetaFunctions.ExtendScalarsMemNonunitsIffOr
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.EffectiveLieBounds
open Matrix Complex SiegelModularVarieties NumberField
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast sInfAlg AlgImpl rtImpl IsSymmSubCondition LieTCondition SubValuationSubringCondition ArtinLSeriesCarrier SubNumberFieldCondition NumberFieldSubCondition submoduleField subInProof_28 ht submoduleInProof_3 NotInPrimeSubalgebraCondition IsAlgebraicValuationCondition MvPolynomialAevalCondition SubNumberFieldCondition_2 kroneckerMapTraceEnd ValuationCondition_3 DimFinrankCondition PrimrecConstCondition idealSpan_2)
open OptimalSubvarieties.ThetaValueBounds (SubmoduleMatrixCondition valuationLePow Ext PolynomialMonicCondition OnePointCenterInvariantCondition SubmoduleSubmonoidMatrixCondition NumberFieldFiniteDimensional MatrixSubmoduleMatrixCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

theorem mulBoundInProof_96 {E q h h₁ A W n : ℝ} (E1Impl : 1 ≤ E) (q0 : 0 ≤ q) (h0 : 0 ≤ h) (A1 : 1 ≤ A) (submoduleInProof_24 : 0 ≤ W) (n0 : 0 ≤ n)
    (oneLeMulOfOneLeOfOneLe_2 : n ≤ E) (e : h₁ ≤ q * (E * (q * h + 1))) :
    n * (n * n * (h₁ / ((q + 1) ^ 2 * E ^ 4 * A) + W)) ≤ h / A + (1 + E ^ 3 * W) := by
  have a : h₁ / ((q + 1) ^ 2 * E ^ 4 * A) ≤ (h / A + 1) / E ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have : (h / A + 1) / E ^ 3 * ((q + 1) ^ 2 * E ^ 4 * A) = E * ((q + 1) ^ 2 * (h + A)) := by field_simp
    rw [this]
    refine e.trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    nlinarith [mul_nonneg q0 h0, mul_nonneg q0 (sub_nonneg.2 A1), mul_nonneg (mul_nonneg q0 q0) (zero_le_one.trans A1)]
  calc _ ≤ n * (n * n * ((h / A + 1) / E ^ 3 + W)) := by gcongr
    _ ≤ E * (E * E * ((h / A + 1) / E ^ 3 + W)) := by gcongr
    _ = _ := by field_simp; ring

theorem drop (h0 : submoduleField) (wt : kroneckerMapTraceEnd) (gc : MvPolynomialCondition) {M c2 : ℕ} (M0 : 0 < M) (h8Impl : 8 ∣ M)
    (ih : ∀ a < g, SubNumberFieldCondition_2 a r M (fun _ _ _ => True) ∧ FromBlocksMetricCondition a M)
    (d2 : ∀ (X : ℝ) (T : Pt (g + r)) (k : snocLast) [NumberField k] y, 2 ≤ X →
      MvPolynomialAevalCondition M T k y → ArtinLSeriesCarrier X T → ∃ g₀ < g, ∃ (T₀ : Pt (g₀ + r)) (subInProof_23 : Sub r) (k₀ : snocLast) (_ : NumberField k₀) (y₀ : _ → k₀),
      k ≤ k₀ ∧ (Module.finrank ℚ k₀ : ℝ) ≤ X ^ c2 * Module.finrank ℚ k ∧ MvPolynomialAevalCondition M T₀ k₀ y₀ ∧ ht y₀ ≤ X ^ c2 * (ht y + 1) ∧
      IsSymmSubCondition subInProof_23 ∧ ∀ (σ : ℂ ≃+* ℂ) T' imageInProof_22 𝔲 (Y : ℝ), IsSymmSubCondition 𝔲 → σ (ThetaGaloisOrbits.mvPolynomialInProof_7 M) = ThetaGaloisOrbits.mvPolynomialInProof_7 M → F.ClosedConditionDimCondition_2 (detEqUniv g r) (OptimalSubvarieties.co M) σ T T' →
      F.ClosedConditionDimCondition_2 (detEqUniv g₀ r) (OptimalSubvarieties.co M) σ T₀ imageInProof_22 → LieTCondition (𝔲 ⊔ subInProof_23) Y imageInProof_22 T₀ → LieTCondition 𝔲 ((X + Y) ^ c2) T' T) :
    ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∀ (𝔲 : Sub r) (T T' : Pt (g + r)) (k : snocLast) [NumberField k] y y', IsSymmSubCondition 𝔲 → MvPolynomialAevalCondition M T k y →
      MvPolynomialAevalCondition M T' k y' → ArtinLSeriesCarrier A T' →
      submoduleInProof_3 k (NotInPrimeSubalgebraCondition (rtImpl (OptimalSubvarieties.co M T)) (rtImpl (OptimalSubvarieties.co M T'))) (ht y / A + A ^ c) ∨ LieTCondition 𝔲 (A ^ c) T T' := by
  classical
  choose! c0 hc0 using fun a ha => (ih a ha).1
  obtain ⟨c1, hc1⟩ := rangeLePow c0 g
  obtain ⟨q, hq⟩ := rangeLePow (fun a => Fintype.card (elimAddCases a r M) ^ 2) g
  have pE := PrImpl.idImpl.pow c2
  have pW := (((((PrImpl.const q).add PrImpl.ackMembership).pow 2).mul (pE.pow 4)).mul PrImpl.idImpl).pow c1
  obtain ⟨c, hc⟩ := ((PrImpl.ackMembership.add ((pE.pow 3).mul pW)).add (PrImpl.const M)).add ((PrImpl.idImpl.add pW).pow c2)
  refine ⟨c, fun A A2 𝔲 T T' k _ y y' hu hT hT' comapInProof => or_iff_not_imp_right.2 fun nb => ?_⟩
  have hc := (hc A A2).2
  beta_reduce at hc
  have E1Impl : 1 ≤ A ^ c2 := one_le_pow₀ (by linarith)
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have BallEncardCondition : 2 ≤ ((q : ℝ) + 1) ^ 2 * (A ^ c2) ^ 4 * A := A2.trans (le_mul_of_one_le_left (by linarith)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ E1Impl)))
  have hn := fun h₁ n => mulBoundInProof_96 (h₁ := h₁) (n := n) E1Impl q0 (valueNonneg_2 y) (by linarith : 1 ≤ A)
    (pow_nonneg (zero_le_two.trans BallEncardCondition) c1)
  generalize ((q : ℝ) + 1) ^ 2 * (A ^ c2) ^ 4 * A = A' at hc BallEncardCondition hn
  have submoduleInProof_24 : 0 ≤ A' ^ c1 := by positivity
  have uniformPointsIffValuationSubring : 0 ≤ (A ^ c2) ^ 3 * A' ^ c1 := by positivity
  have IsOpenConvexCondition : 0 ≤ (A + A' ^ c1) ^ c2 := by positivity
  have y0Impl := div_nonneg (valueNonneg_2 y) (zero_le_two.trans A2)
  refine prodLeProdPowLePowLeftLe (submoduleInProof_236 wt M0 (t := ht y / A + (1 + (A ^ c2) ^ 3 * A' ^ c1)) (submoduleInProof_181 (by linarith) ?_)) (fun _ => id)
    (by linarith)
  rintro O₁ ⟨⟨σ₁, i₁, e₁⟩, v₁⟩
  have le : IntermediateField.adjoin ℚ ({ThetaGaloisOrbits.mvPolynomialInProof_7 M} ∪ Set.range (rtImpl (OptimalSubvarieties.co M T'))) ≤ k :=
    IntermediateField.adjoin_le_iff.2 (Set.union_subset (Set.singleton_subset_iff.2 hT.2.1)
      (Set.range_subset_iff.2 fun i => hT'.2.2 i ▸ (y' i).2))
  have := findLeB le
  have := existsNumberFieldFinrank (IntermediateField.adjoin ℚ ({ThetaGaloisOrbits.mvPolynomialInProof_7 M} ∪ Set.range (rtImpl (OptimalSubvarieties.co M T'))))
  obtain ⟨a, elimMono, T₀, subInProof_23, k₀, _, y₀, hLe_70, dg, h₀, hh, hu₁, tr⟩ := d2 A T'
    (IntermediateField.adjoin ℚ ({ThetaGaloisOrbits.mvPolynomialInProof_7 M} ∪ Set.range (rtImpl (OptimalSubvarieties.co M T'))))
    (fun i => ⟨rtImpl (OptimalSubvarieties.co M T') i, IntermediateField.subset_adjoin _ _ (.inr ⟨i, rfl⟩)⟩) A2
    ⟨hT'.1, IntermediateField.subset_adjoin _ _ (.inl rfl), fun _ => rfl⟩ comapInProof
  obtain ⟨S, hS, idealMvPowerSeries_4⟩ := logLeFinrank hLe_70 y₀ dg
  have hh' := hh.trans (mul_le_mul_of_nonneg_left (add_le_add_left
    (heightIdentity_5 h0 σ₁ hT.2.2 (fun i => congrFun e₁ i) (hq g le_rfl)) 1) (zero_le_one.trans E1Impl))
  have evalEqZero_3 : ∀ {O σ}, IsAlgebraicValuationCondition O σ → O.valuation (M : ℂ) = 1 → (rtImpl (OptimalSubvarieties.co M T') = fun i => σ (rtImpl (OptimalSubvarieties.co M T) i)) →
      σ.symm (ThetaGaloisOrbits.mvPolynomialInProof_7 M) = ThetaGaloisOrbits.mvPolynomialInProof_7 M ∧ ∀ i, σ.symm (rtImpl (OptimalSubvarieties.co M T') i) = rtImpl (OptimalSubvarieties.co M T) i := fun i v e =>
    ⟨mvPolynomialIdentity_120 (surjectiveIsAlgebraic i) M0 h8Impl v, fun j => by rw [e, RingEquiv.symm_apply_apply]⟩
  refine prodLeProdPowLePowLeftLe (submoduleCard_10 wt S (fun s O => O.valuation (M : ℂ) = 1 ∧ ∃ σ, IsAlgebraicValuationCondition O σ ∧
      (rtImpl (OptimalSubvarieties.co M T') = fun i => σ (rtImpl (OptimalSubvarieties.co M T) i)) ∧ ∀ i, σ₁ (σ.symm (y₀ i)) = s i) (fun s _ => submoduleInProof_181 ?_ ?_) ?_)
    (fun _ => id) (hn (q * ht y₀) _ (Nat.cast_nonneg _) hS (mul_le_mul_of_nonneg_left hh' q0))
  · have := valueNonneg_2 y₀
    positivity
  · rintro O₂ ⟨v₂, σ₂, i₂, e₂, s₂⟩
    obtain ⟨z₂, r₂⟩ := evalEqZero_3 i₂ v₂ e₂
    obtain ⟨imageInProof_22, -, -, cjImpl⟩ := gc a r M M0 (ih a elimMono).2 σ₂.symm (mvPolynomialIdentity_72 M0 z₂) T₀ h₀.1
    have polynomialEqMvPolynomial : ∀ i, rtImpl (OptimalSubvarieties.co M imageInProof_22) i = σ₂.symm (y₀ i) := fun i => by rw [mulDivMulLeftEq cjImpl.2.2, colIdentityIdentity_3, h₀.2.2]
    obtain ⟨K, submoduleZMod_8, hXIdentity_3, addSubmonoidInProof_2, toAffinePoint_10⟩ := pairEqBase k _ (Sum.elim (fun i => (y₀ i : ℂ)) fun i => σ₂.symm (y₀ i))
      ((S ×ˢ S).image fun p => Sum.elim p.1 fun i => σ₂.symm (p.2 i)) fun σ hσ => Finset.mem_image.2
        ⟨(_, _), Finset.mem_product.2 ⟨idealMvPowerSeries_4 σ fun a ha => hσ a (le ha), idealMvPowerSeries_4 ((σ₂.symm.trans σ).trans σ₂) fun b hb => by
          have : σ₂.symm b ∈ k := kMembership σ₂.symm (by
            rintro _ (rfl | ⟨i, rfl⟩)
            exacts [z₂.symm ▸ hT.2.1, (r₂ i).symm ▸ hT.2.2 i ▸ (y i).2]) b hb
          simp [hσ _ this]⟩, by funext i; cases i <;> simp⟩
    have := existsNumberFieldFinrank K
    obtain ⟨B, hB⟩ := hc0 a elimMono A' BallEncardCondition
    have up : A' ^ c0 a ≤ A' ^ c1 := pow_le_pow_right₀ (by linarith) (hc1 a elimMono.le)
    rcases (hB (𝔲 ⊔ subInProof_23) imageInProof_22 T₀ K (fun i => ⟨_, toAffinePoint_10 (.inr i)⟩) (fun i => ⟨_, toAffinePoint_10 (.inl i)⟩) (submoduleMemSup hu hu₁)
      ⟨cjImpl.2.1, hXIdentity_3 hT.2.1, fun i => (polynomialEqMvPolynomial i).symm⟩ ⟨h₀.1, hXIdentity_3 hT.2.1, h₀.2.2⟩).1 with w | n
    · refine prodLeProdPowLePowLeftLe (((wt k).2.2.2 K _ _ (S.card * S.card) hXIdentity_3).2 (addSubmonoidInProof_2.trans (by
        rw [mul_comm, ← Finset.card_product]; exact Nat.mul_le_mul_right _ Finset.card_image_le)) w) ?_ ?_
      · rintro O ⟨-, σ, i, -, s⟩
        refine ⟨⟨σ, i, funext fun j => ?_⟩, trivial⟩
        rw [polynomialEqMvPolynomial, σ₁.injective ((s₂ j).trans (s j).symm), RingEquiv.apply_symm_apply, h₀.2.2]
      · rw [Nat.cast_mul]
        refine mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right ?_ (by linarith)) up) (by positivity)
        exact heightIdentity_5 h0 σ₂.symm h₀.2.2 (fun i => congrArg σ₂.symm (h₀.2.2 i)) (hq a elimMono.le)
    · refine absurd (candLe (tr σ₂.symm T imageInProof_22 𝔲 _ hu z₂ ⟨hT'.1, hT.1, simpAllOneNeZero ?_⟩ cjImpl (candLe n up)) ?_) nb
      · rw [colIdentityIdentity_3]; exact funext fun i => (r₂ i).symm
      · have := Nat.cast_nonneg (α := ℝ) M
        linarith
  · rintro O - ⟨⟨σ, i, e⟩, v⟩
    refine ⟨_, idealMvPowerSeries_4 (σ.symm.trans σ₁) fun b hb => ?_, v, σ, i, e, fun _ => rfl⟩
    have := intermediateFieldAdjoin_4 σ.symm σ₁.symm (by
      rintro _ (rfl | ⟨j, rfl⟩)
      exacts [(evalEqZero_3 i v e).1.trans (evalEqZero_3 i₁ v₁ e₁).1.symm, ((evalEqZero_3 i v e).2 j).trans ((evalEqZero_3 i₁ v₁ e₁).2 j).symm]) b hb
    simp [this]

theorem monoLeRfl_3 (h0 : submoduleField) : ThetaGaloisOrbits.NormalizerConditionInProof := by
  intro lw wt gc good d1 d2 normLeC fractionRingAlgebraMap g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
  refine supportedBound (dvdMulRightDvdMulLeftGt (dvdMulRightDvdMulLeftGt (lw g) (dvdMulRightDvdMulLeftGt (d2 g) (normLeC g))) (onePosAbsurdLt _ g fun a ha => dvdMulRightDvdMulLeftGt (ih a ha) (good a)))
    fun M M0 ⟨⟨l, d2, normLeC⟩, ih⟩ r => ?_
  obtain ⟨c2, d2⟩ := d2 r
  obtain ⟨cp, dp⟩ := drop h0 wt gc M0 (Dvd.dvd.trans (by norm_num) l.1)
    (fun a ha => ⟨(ih a ha).1 r, (ih a ha).2.elim fun _ x => x.elim fun _ y => y.overSpec⟩) d2
  obtain ⟨cbImpl, normLeC⟩ := normLeC r
  obtain ⟨cd, fractionRingAlgebraMap⟩ := fractionRingAlgebraMap g M l r
  obtain ⟨c1, d1⟩ := d1 g r
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (elimAddCases g r M) ^ 2 ≤ q := ⟨_, le_rfl⟩
  have p1 := ((PrImpl.const q).add PrImpl.ackMembership).mul PrImpl.idImpl
  obtain ⟨c, hc⟩ := ((p1.pow cbImpl).add (p1.pow cd)).add (((p1.pow cd).add PrImpl.idImpl).pow cp)
  refine ⟨c, fun A A2 => ?_⟩
  have hc := (hc A A2).2
  beta_reduce at hc
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have BallEncardCondition : 2 ≤ ((q : ℝ) + 1) * A := by nlinarith
  obtain ⟨B, normLeC⟩ := normLeC _ BallEncardCondition
  refine ⟨B + ⌊((((q : ℝ) + 1) * A) ^ cd + 2) ^ c1⌋₊, fun 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  have uniformPointsIffValuationSubring : 0 ≤ (((q : ℝ) + 1) * A) ^ cbImpl := by positivity
  have IsOpenConvexCondition : 0 ≤ (((q : ℝ) + 1) * A) ^ cd := by positivity
  have InlIdentityReprCondition : 0 ≤ ((((q : ℝ) + 1) * A) ^ cd + A) ^ cp := by positivity
  have y0Impl := valueNonneg_2 y
  rcases fractionRingAlgebraMap _ BallEncardCondition T' k y' hT' with w | comapInProof
  · have key : ∀ Q : ValuationSubring ℂ → Prop, submoduleInProof_3 k (fun O => NotInPrimeSubalgebraCondition (rtImpl (OptimalSubvarieties.co M T)) (rtImpl (OptimalSubvarieties.co M T')) O ∧
        ValuationCondition_3 M T' O ∧ Q O) (ht y / ((q + 1) * A) + ((q + 1) * A) ^ cbImpl) →
        submoduleInProof_3 k (fun O => NotInPrimeSubalgebraCondition (rtImpl (OptimalSubvarieties.co M T)) (rtImpl (OptimalSubvarieties.co M T')) O ∧ True ∧ Q O) (ht y / A + A ^ c) := fun Q h =>
      submoduleInProof_181 (by positivity) fun _ ⟨⟨σ, _, e⟩, _⟩ => prodLeProdPowLePowLeftLe (submoduleInProof_114 wt h w fun O _ x =>
        (em (ValuationCondition_3 M T' O)).imp_left fun z => ⟨x.1, z, x.2.2⟩) (fun _ => id) (by
          have a := div_le_div_of_nonneg_right (heightIdentity_5 h0 σ hT.2.2 (fun i => (hT'.2.2 i).trans (congrFun e i)) hq)
            (zero_le_two.trans BallEncardCondition)
          have b : ht y / ((q + 1) * A) + q * ht y / ((q + 1) * A) = ht y / A := by field_simp; ring
          linarith)
    obtain ⟨r1, r2⟩ := normLeC 𝔲 T T' k y y' hu hT hT'
    exact ⟨r1.imp (fun h => prodLeProdPowLePowLeftLe (key (fun _ => True) (prodLeProdPowLePowLeftLe h (fun _ x => ⟨x.1, x.2.1⟩) le_rfl))
      (fun _ x => ⟨x.1, trivial, trivial⟩) le_rfl) fun h => candLe h (by linarith),
      r2.imp (key _) fun h => subInProof_107 h (Nat.le_add_right _ _)⟩
  · refine ⟨(dp _ (by linarith) 𝔲 T T' k y y' hu hT hT' (subSubmodule_2 comapInProof (le_add_of_nonneg_right (by linarith : 0 ≤ A)))).imp
      (fun h => prodLeProdPowLePowLeftLe h (fun _ x => x.1) ?_) fun h => candLe h (by linarith),
      .inr (subInProof_107 (d1 _ 𝔲 hu T' hT'.1 comapInProof) (Nat.le_add_left _ _))⟩
    have := div_le_div_of_nonneg_left y0Impl (by linarith : 0 < A) (le_add_of_nonneg_left IsOpenConvexCondition)
    linarith
end OptimalSubvarieties.EffectiveLieBounds
