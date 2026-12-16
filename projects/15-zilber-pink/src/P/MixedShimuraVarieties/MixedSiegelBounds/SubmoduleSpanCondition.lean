import P.MixedShimuraVarieties.MixedSiegelBounds.LogBound
import P.MixedShimuraVarieties.MixedSiegelBounds.LogDiscrLeLog
import P.MixedShimuraVarieties.MixedSiegelBounds.OfAssociativeAlgebraOfAssociativeRing

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits
open Matrix Complex SiegelModularVarieties NumberField
open MixedSiegelBounds (subringInProof repEqTop MatrixPosCardBitsData SubringCondition_11 NumberFieldFinrankCondition_4 MatrixAttributeFromColsData ZModTailDistSigData SubringSubCondition_7)
open MixedSiegelBounds.P (prodMemF matrixInProof_16 CoeffWeightedHomogeneousComponent matrixLeT sumLeCardNsmulNsmulEqMul heightLogHeight_6 pNeNatDegree mvPolynomialCastRingHom_2 submoduleInProof_170 invNeZeroDivEqInvMul)
open SiegelOptimalBounds (E ContainsSpecialLinearImpl Le polynomialIdentity_2 integralBoundEqMin rBound up addIdentity_3)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def SubringConditionSubmoduleSubmodule : Prop := SubringCondition_11 6 fun g r M 𝔲 D R => ∀ p ∈ detEqUniv g r, ∃ T ∈ OptimalSubvarieties.submoduleSubmodule (detNeAlgebraMap g 𝔲) p, matrixInProof_2 M 𝔲 T ∧
  ∀ (k : snocLast) [NumberField k], ThetaGaloisOrbits.mvPolynomialInProof_7 M ∈ k → (∀ i, rtImpl (D.θ T) i ∈ k) →
    (∀ i, IsAlgebraic ℚ (rtImpl (OptimalSubvarieties.co M T) i)) ∧ (numberFieldHeight k (rtImpl (OptimalSubvarieties.co M T))).ncard ≤ E 9 R
def SubmoduleSpanCondition_15 : Prop := ∀ g r (𝔲 : Sub r) R, SubmoduleSpanCondition 𝔲 R → ∀ (𝔩 : Lie (g + r)) N, (∀ A ∈ 𝔩, LowLieCondition A) → TotalDegreeCondition 𝔩 N →
  TotalDegreeCondition (detNeAlgebraMap g 𝔲 ⊔ 𝔩) (N + R)

lemma leTransSubmodule {g r M R R' : ℕ} {𝔲 : Sub r} {D : distLeAdd g r M 𝔲} (h : MatrixPosCardBitsData D R) (l : R ≤ R') : MatrixPosCardBitsData D R' :=
  ⟨⟨h.1.1.trans l, h.1.2.trans l⟩, h.2.1.trans l, fun i => (h.2.2.1 i).trans l, h.2.2.2.trans (Submodule.span_mono
    fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Nat.cast_le.2 l), c⟩)⟩
lemma addBound_467 {R c : ℕ} (hAckBound : ContainsSpecialLinearImpl R) (h : c ≤ E 130 R) : 2 * (c + 1) ≤ E 131 R ∧ E 130 R ≤ E 30 (E 131 R) ∧
    E 170 (E 1 (E 30 (E 131 R))) + R ≤ E 350 R ∧ E 1 (E 1 (E 30 (E 131 R))) ≤ E 350 R := by
  simp only [addIdentity_3, Nat.reduceAdd]
  exact ⟨polynomialIdentity_2 hAckBound (Le.mul Le.ackBound (Le.add (Le.subInProof_2 h) Le.ackBound)), up le_rfl,
    up (polynomialIdentity_2 hAckBound (Le.add (Le.subInProof_2 le_rfl) (Le.subInProof_2 (rBound _ _)))), up le_rfl⟩
lemma powBoundInProof_1069 {U c M μ n B : ℕ} (containsSpecialLinear_16 : ContainsSpecialLinearImpl U) (h1 : c ≤ U) (h2 : M ≤ U) (h3 : μ ≤ U) (h4 : n ≤ U)
    (hB : B = 2 + 2 * U * (U ^ 3 * (1 + 4 * U) + U)) : B ^ 2 ≤ E 1 U ∧ 8 * M ^ 2 ≤ E 1 U ∧ 2 * c + 2 + 1 ≤ E 1 U ∧
      μ + n * n ≤ E 1 U ∧ U + 2 * U * (5 + ((U ^ 3 + U) * ((2 * B) ^ 2) ^ c + 1)) + 2 ≤ E 1 U := by
  subst hB
  have h5 := le_refl U
  refine ⟨integralBoundEqMin containsSpecialLinear_16 ?_, integralBoundEqMin containsSpecialLinear_16 ?_, integralBoundEqMin containsSpecialLinear_16 ?_, integralBoundEqMin containsSpecialLinear_16 ?_, integralBoundEqMin containsSpecialLinear_16 ?_⟩ <;>
  repeat' first | exact Le.subInProof_2 (by assumption) | (apply Le.mvPolynomialOfNat; decide) | apply Le.add | apply Le.mul | apply Le.pow

set_option maxHeartbeats 600000 in
attribute [local irreducible] SiegelOptimalBounds.E in
theorem idealMembershipMatrixCons (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (gc : MvPolynomialCondition) (wt : kroneckerMapTraceEnd) (h0 : submoduleField) (go : InfinitePlaceValuationCondition 8) (al : InfinitePlaceSpecCondition 8) (recInProof_15 : InfinitePlaceClosedCondition_4 8)
    (li : SubringConditionSubmoduleSubmodule) (starIdentityLie : SubmoduleSpanCondition_15) : SubringSubCondition_7 := by
  classical
  intro cutHsPolynomialIdentity hb idealMembership g M lv r 𝔲 D R finiteTypeEqSpec μ hμ 𝒢 pr a d H t p hp A1 A2 matrixCons
  have M0 := lv.1
  have powerSeriesCardLe : subringInProof 7 g M := lv.mono (by norm_num) le_rfl
  obtain ⟨c₀, 𝒯, hg⟩ := go g M lv
  have CoreConditionGeneralPosition : M ≤ R := (rBound 95 M).trans finiteTypeEqSpec.1.1
  have hAckBound : ContainsSpecialLinearImpl R := lv.arithmeticAllDegreesForm_3.mono CoreConditionGeneralPosition
  have A := SiegelModularVarieties.hPowIdentity_8.invMemNonunitsIff G.f.coeffX_5
  have hu : IsSymmSubCondition 𝔲 := D.symm
  have cut := mvPolynomialCastRingHom_2 (detEqUniv g r) D.θ pr (rBound 131 R) (a := a) (K := ⊤) fun _ => trivial
  have hV' : F.ClosedImpl (detEqUniv g r) D.isHomogeneousIdentity (ZModTailDistSigData (detEqUniv g r) D.θ 𝒢 a) := cut.nontrivialTensorProduct (Set.subset_univ _)
  let a' : Option (Fin μ) → ℂ := fun o => o.elim (ThetaGaloisOrbits.mvPolynomialInProof_7 M) a
  have hPowIdentity_145 : ∀ σ : ℂ ≃+* ℂ, (∀ o, σ (a' o) = a' o) → σ (ex (1 / (2 * M ^ 2))) = ex (1 / (2 * M ^ 2)) := fun σ h => by
    rw [powEqMvPolynomial M0, map_zpow₀]; exact congrArg (· ^ (4 : ℤ)) (h none)
  have cf : ∀ σ : ℂ ≃+* ℂ, (∀ o, σ (a' o) = a' o) → ∀ q q', F.ClosedConditionDimCondition_2 (detEqUniv g r) D.θ σ q q' → q ∈ ZModTailDistSigData (detEqUniv g r) D.θ 𝒢 a →
      ¬ D.ClosedConditionDimCondition (ZModTailDistSigData (detEqUniv g r) D.θ 𝒢 a) q → q' ∈ ZModTailDistSigData (detEqUniv g r) D.θ 𝒢 a ∧ D.zilberPinkConjectureEqToL (D.aevalIdentity_2 q') = D.zilberPinkConjectureEqToL (D.aevalIdentity_2 q) ∧
        ¬ D.ClosedConditionDimCondition (ZModTailDistSigData (detEqUniv g r) D.θ 𝒢 a) q' := fun σ s q q' c m n => by
    obtain ⟨j1Impl, j2Impl⟩ := ((G.f.subIff_5 _ _ _ D.θ D.𝒯 _ _ _ _ D.model (al g M lv r 𝔲 D).1).2.2 σ (hPowIdentity_145 σ s)).2 q q' c
    obtain ⟨hValuationSubringGtPowerSeries, hPowerSeriesGt⟩ := (j2Impl ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun y h => h).2 _
      ((mvPolynomialCastRingHom_2 _ _ pr le_rfl (K := (σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun i => s (some i)).nontrivialTensorProduct subset_rfl)
    exact ⟨hValuationSubringGtPowerSeries.1 m, j1Impl, fun k => n (hPowerSeriesGt k)⟩
  obtain ⟨c, subalgebraMatrixOfReal, idealMembership⟩ := idealMembership g M lv r R finiteTypeEqSpec.1
  obtain ⟨pairIdentity, f1, f2, f3Impl⟩ := addBound_467 hAckBound subalgebraMatrixOfReal
  have cutHsPolynomialIdentity := cutHsPolynomialIdentity g M powerSeriesCardLe r 𝔲 D _ (leTransSubmodule finiteTypeEqSpec (rBound 131 R)) g r (2 * (c + 1)) _ le_rfl le_rfl (by omega) pairIdentity cut
  have hb := hb g M powerSeriesCardLe r 𝔲 D _ (leTransSubmodule finiteTypeEqSpec (rBound 131 R)) μ (hμ.trans (rBound 131 R)) 𝒢
    fun F h => ⟨submoduleInProof_170 (pr F h).1 (rBound 131 R) (rBound 131 R), (pr F h).2⟩
  have pm : p ∈ detEqUniv g r := hp.1
  obtain ⟨T, subgroupInProof, nm, hn⟩ := li g M (lv.mono (by norm_num) le_rfl) r 𝔲 D R finiteTypeEqSpec p pm
  have instIsUltrametricDistMatrix : E 9 R ≤ E 30 (E 131 R) := (up le_rfl).trans f1
  have hRBoundIdentity := (rBound 130 R).trans f1
  have cUImpl := subalgebraMatrixOfReal.trans f1
  clear pairIdentity f1 subalgebraMatrixOfReal cut
  generalize E 30 (E 131 R) = U at *
  have containsSpecialLinear_16 := hAckBound.mono hRBoundIdentity
  obtain ⟨q0, q1Impl, q2Impl, q3Impl, q4Impl⟩ := powBoundInProof_1069 containsSpecialLinear_16 cUImpl (CoreConditionGeneralPosition.trans hRBoundIdentity) (hμ.trans hRBoundIdentity) (finiteTypeEqSpec.2.1.trans hRBoundIdentity) rfl
  have SubmoduleMatrixCondition_4 := hRBoundIdentity.trans (rBound 1 U)
  have bQ := containsSpecialLinear_16.E 1
  generalize E 1 U = Q at *
  obtain ⟨B, B2Impl, hB, q0, q4Impl⟩ : ∃ B : ℝ, 2 ≤ B ∧ 2 * |(U : ℝ)| * (U ^ 3 * (1 + 4 * |(U : ℝ)|) + U) ≤ B ∧ (B * 2 ^ 0) ^ 2 ≤ Q ∧
      U + 2 * U * (5 + ((U ^ 3 + U) * ((2 * B) ^ 2) ^ c + 1)) + 2 ≤ Q :=
    ⟨2 + 2 * U * (U ^ 3 * (1 + 4 * U) + U), le_add_of_nonneg_right (by positivity), by rw [Nat.abs_cast]; linarith,
      by rw [pow_zero, mul_one]; exact_mod_cast q0, by exact_mod_cast q4Impl⟩
  have hPowIdentity_619 : ∀ i : ℕ, 2 ≤ B * 2 ^ i ∧ 2 ≤ (B * 2 ^ i) ^ 2 := fun i => by
    have : B ≤ B * 2 ^ i := le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two)
    exact ⟨by linarith, by nlinarith⟩
  have hIdealMembershipIdentity := idealMembership _ (hPowIdentity_619 0).2 Q SubmoduleMatrixCondition_4 q0
  refine or_iff_not_imp_right.2 fun hGt_20 => ?_
  have hT := subgroupInProof.1
  have idealMvPolynomial_4 : IdealIndRenameBindData (D.θ p) (D.θ T) := (D.sep p pm T hT).2 (xMembership _ subgroupInProof)
  obtain ⟨IsCMConditionUniformBoundsCondition, -, ballInProof⟩ := cf (RingEquiv.refl ℂ) (fun _ => rfl) p T ⟨pm, hT, idealMvPolynomial_4⟩ hp matrixCons
  obtain ⟨dg, -, -⟩ := matrixLeT h0 A2
  obtain ⟨-, Ha, H0⟩ := matrixLeT h0 A1
  rw [← mulDivMulLeftEq idealMvPolynomial_4] at dg ⊢
  have algebraMapEqSingle := pNeNatDegree h0 (n := 8 * M ^ 2) (by positivity)
  rw [show ex (1 / ((8 * M ^ 2 : ℕ) : ℂ)) = ThetaGaloisOrbits.mvPolynomialInProof_7 M by rw [ThetaGaloisOrbits.mvPolynomialInProof_7]; push_cast; rfl] at algebraMapEqSingle
  have hAddEqBy_73 : ∀ o, prodMemF (a' o) ≤ H := by
    rintro (_ | i)
    exacts [algebraMapEqSingle.2.trans_le H0, Ha i]
  let ξ := Sum.elim a' (rtImpl (D.θ T))
  let η := rtImpl (OptimalSubvarieties.co M T)
  have nb : NumberField (⊥ : snocLast) := NumberField.of_module_finite ℚ _
  obtain ⟨k, _, hk, derivationMvPolynomial⟩ : ∃ (k : snocLast) (_ : NumberField k), k = ⊥ ⊔ IntermediateField.adjoin ℚ (Set.range ξ) ∧
      Module.finrank ℚ k ≤ Q * d := by
    obtain ⟨k₀, _, d0, m0⟩ := algebraMapEqSingle.1.elim dg
    have hOneIdentity_16 : ∀ i, ξ i ∈ k₀ := by
      rintro ((_ | i) | i)
      exacts [m0 (.inl ()), m0 (.inr (.inl i)), m0 (.inr (.inr i))]
    exact ⟨_, numberFieldIntermediateField ⊥ fun i => SiegelModularVarieties.hPowIdentity_8.isAlgebraicInProof k₀ (hOneIdentity_16 i), rfl, (IntermediateField.finrank_le_of_le_right (sup_le bot_le
      (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 hOneIdentity_16)))).trans (d0.trans (Nat.mul_le_mul_right d q1Impl))⟩
  have aIdentity_10 : ∀ (O : ValuationSubring ℂ) σ, O.valuation ((1 : ℕ) : ℂ) = 1 → IsAlgebraicValuationCondition O σ → ∀ a ∈ (⊥ : snocLast), σ a = a :=
    fun O σ _ _ x hx => by
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      simp
  have mk : ∀ i, ξ i ∈ k := fun i => hk ▸ adjoinIffMvPolynomial ⊥ ξ i
  have aevalIdentity_14 : ThetaGaloisOrbits.mvPolynomialInProof_7 M ∈ k := mk (.inl none)
  obtain ⟨isAlgebraicInProof_151, natAddEqOne⟩ := hn k aevalIdentity_14 fun i => mk (.inr i)
  replace natAddEqOne := natAddEqOne.trans instIsUltrametricDistMatrix
  obtain ⟨k₁, _, hSnocLastNumberField_2, hHMembership, hSnocLastNumberField⟩ : ∃ (k₁ : snocLast) (_ : NumberField k₁), k ≤ k₁ ∧ (∀ i, η i ∈ k₁) ∧
      Module.finrank ℚ k₁ ≤ U * Module.finrank ℚ k := ⟨_, numberFieldIntermediateField k isAlgebraicInProof_151, le_sup_left, adjoinIffMvPolynomial k η, valuationIffTotalDegree A k isAlgebraicInProof_151 natAddEqOne⟩
  obtain ⟨y, pts⟩ : ∃ y, MvPolynomialAevalCondition M T k₁ y := ⟨fun i => ⟨η i, hHMembership i⟩, hT, hSnocLastNumberField_2 aevalIdentity_14, fun _ => rfl⟩
  have hRec : ∀ (σ : ℂ ≃+* ℂ) T', (∀ o, σ (a' o) = a' o) → F.ClosedConditionDimCondition_2 (detEqUniv g r) (OptimalSubvarieties.co M) σ T T' → ¬ SubValuationSubringCondition 𝔲 (E 170 Q) T' := by
    rintro σ T' hσ cjImpl ⟨𝔫, n1, n2Impl, toNNRealSubmodule, powBoundInProof_3⟩
    obtain ⟨s1, s2, s3Impl⟩ := finrankLtMinpolyIdentity l hu n1 n2Impl
    refine hGt_20 ⟨σ, T', _, fun i => hσ (some i), hPowIdentity_145 σ hσ, ⟨pm, cjImpl.2.1, simpAllOneNeZero (fun z => D.evalIffFilter pm (funext fun i => by
      simpa using congrFun z i)) ?_⟩, s1, le_sup_left, s2, s3Impl toNNRealSubmodule, prodLeDegree (starIdentityLie g r 𝔲 R finiteTypeEqSpec.2.2.2 𝔫 _ n1.2.1 powBoundInProof_3) f2⟩
    rw [subNeIffGt (neIffDegree D cjImpl), mulDivMulLeftEq idealMvPolynomial_4]; ext i; simp [rtImpl]
  obtain ⟨integerInProof_28, hInl⟩ := ncardLeFinrank ⊥ k mk
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Module.finrank ℚ k := ⟨_, rfl⟩
  have naturalInProof_38 : 1 ≤ δ := hδ ▸ Module.finrank_pos
  let 𝒮 := (integerInProof_28.diff (t := {ξ})).toFinset
  have cS : 𝒮.card ≤ δ := by
    rw [← Set.ncard_eq_toFinset_card _ (integerInProof_28.diff (t := {ξ})), hδ]; exact (Set.ncard_le_ncard Set.diff_subset integerInProof_28).trans hInl
  let I := Nat.log 2 δ + 1
  have SubDegCondition : (δ : ℝ) ≤ 2 ^ I := by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two δ).le
  have countInProof : (2 : ℝ) ^ I ≤ 2 * δ := by
    rw [pow_succ']; exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  obtain ⟨j, hj, sj⟩ := oneLeLam_3 𝒮 (fun i finiteIndexInProof => ∃ T', (∃ σ : ℂ ≃+* ℂ, (∀ o, σ (a' o) = a' o) ∧
      F.ClosedConditionDimCondition_2 (detEqUniv g r) (OptimalSubvarieties.co M) σ T T') ∧ Sum.elim a' (rtImpl (D.θ T')) = finiteIndexInProof ∧ LieTCondition 𝔲 (((B * 2 ^ i) ^ 2) ^ c) T T') |(U : ℝ)| B I
    (by linarith) (abs_nonneg _) (fun i S _ hS => by
      rw [← Finset.card_image_of_injOn (f := fun x => x ∘ Sum.inr) fun x hx x' hx' e => by
        obtain ⟨_, -, rfl, -⟩ := hS x hx
        obtain ⟨_, -, rfl, -⟩ := hS x' hx'
        exact congrArg _ e]
      refine logLeFinrank D hT (hPowIdentity_619 i).1 (fun s hs k N S a b c d => cutHsPolynomialIdentity s hs k N S a b c (by rwa [one_div])) _
        (Finset.forall_mem_image.2 fun x hx => ?_)
      obtain ⟨T', ⟨σ, hσ, cjImpl⟩, rfl, nb⟩ := hS x hx
      obtain ⟨v1, v2, v3⟩ := cf σ hσ T T' (neIffDegree D cjImpl) IsCMConditionUniformBoundsCondition ballInProof
      exact ⟨T', v1, v2, v3, rfl, nb⟩)
    ((Nat.cast_le.2 cS).trans (SubDegCondition.trans (pow_le_pow_left₀ zero_le_two (by norm_num) I)))
  have h0Impl := valueNonneg_2 y
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ((2 * B) ^ 2) ^ c * (δ : ℝ) ^ (2 * c) := ⟨_, rfl⟩
  have ContainsSpecialLinearPtsCondition : 0 ≤ Y := by rw [hY]; positivity
  have hPowIdentity_8 : ∀ i ≤ I, ((B * 2 ^ i) ^ 2) ^ c ≤ Y := fun i hi => by
    rw [hY, pow_mul (δ : ℝ), ← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by linarith [(hPowIdentity_619 i).1]) ?_ 2) c
    nlinarith [pow_le_pow_right₀ (one_le_two (α := ℝ)) hi]
  obtain ⟨lamIdentity, hl⟩ : ∃ lamIdentity, lamIdentity = 3 * H + 1 := ⟨_, rfl⟩
  have e1 := ValuationAlgebraMapNatTraceDualData.logDiscrLeLog G.f.coeffX_5 ⊥ 1 one_pos aIdentity_10 _ ξ k 𝒮 (fun t => lamIdentity + U ^ 3 * (ht y * (1 / (B * 2 ^ j t) ^ 2) + Y)) hk
    (Set.Finite.coe_toFinset _) fun finiteIndexInProof h' k' _ kkImpl transApply => by
      obtain ⟨⟨σ₀, s0, rfl⟩, ne⟩ := (Set.Finite.mem_toFinset _).1 h'
      obtain ⟨j1Impl, j2Impl⟩ := hj fun a => σ₀ (ξ a)
      show submoduleInProof_3 k' _ (lamIdentity + U ^ 3 * (ht y * (1 / (B * 2 ^ j fun a => σ₀ (ξ a)) ^ 2) + Y))
      generalize j _ = i at j1Impl j2Impl ⊢
      by_cases fx : ∀ o, σ₀ (a' o) = a' o
      swap
      · obtain ⟨o, ho⟩ := not_forall.1 fx
        exact (submoduleEqAdd_4 wt h0 k' (kkImpl (mk (.inl o))) (transApply (.inl o)) ho (hAddEqBy_73 o)).mono
          (fun O ⟨σ, s1, s2⟩ => ⟨σ, s1, congrFun s2 (.inl o)⟩) (hl ▸ le_add_of_nonneg_right (by positivity))
      refine (submoduleGtLog A wt ⊥ k k' hk one_pos aIdentity_10 isAlgebraicInProof_151 natAddEqOne s0 kkImpl transApply (t := ht y * (1 / (B * 2 ^ i) ^ 2) + Y) (by positivity)
        fun σ _ s2 k₃ _ expLeNorm prodEqMul maxLeMaxRightMap => ?_).mono (fun _ x => x) (add_le_add (by rw [Nat.cast_one, Real.log_one]; linarith) le_rfl)
      have s1 : ∀ o, σ (a' o) = a' o := fun o => (s2 (.inl o)).trans (fx o)
      obtain ⟨T', -, -, cjImpl⟩ := gc g r M M0 hg.overSpec _ (hPowIdentity_145 _ s1) T hT
      have e' : Sum.elim a' (rtImpl (D.θ T')) = fun a => σ₀ (ξ a) := funext (by
        rintro (o | i)
        exacts [(fx o).symm, (congrFun (subNeIffGt (neIffDegree D cjImpl)) i).trans (s2 (.inr i))])
      have e'' : rtImpl (OptimalSubvarieties.co M T') = fun a => σ (η a) := subNeIffGt cjImpl
      have p1 : MvPolynomialAevalCondition M T k₃ fun a => ⟨η a, prodEqMul a⟩ := ⟨hT, expLeNorm aevalIdentity_14, fun _ => rfl⟩
      have p2 : MvPolynomialAevalCondition M T' k₃ fun a => ⟨_, maxLeMaxRightMap a⟩ := ⟨cjImpl.2.1, expLeNorm aevalIdentity_14, fun a => (congrFun e'' a).symm⟩
      have le : ht (k := k₃) (fun a => ⟨η a, prodEqMul a⟩) / (B * 2 ^ i) ^ 2 + ((B * 2 ^ i) ^ 2) ^ c ≤
          ht y * (1 / (B * 2 ^ i) ^ 2) + Y := by
        rw [mul_one_div, (logIdentity_2 h0 fun i => (pts.2.2 i).symm : ht (k := k₃) (fun a => ⟨η a, prodEqMul a⟩) = ht y)]
        exact add_le_add le_rfl (hPowIdentity_8 i j1Impl)
      rw [← e'']
      rcases j2Impl with rfl | instValuationSubringMax
      · exact ((hIdealMembershipIdentity 𝔲 T T' k₃ _ _ hu p1 p2).2.resolve_right (hRec _ _ s1 cjImpl)).mono (fun O x => ⟨x,
          .inl fun o => ne (e'.symm.trans (congrArg _ (mulDivMulLeftEq ((D.sep T hT T' cjImpl.2.1).2 o))))⟩) le
      · exact ((idealMembership _ (hPowIdentity_619 i).2 (R + ⌈(B * 2 ^ i) ^ 2⌉₊) (Nat.le_add_right _ _) ((Nat.le_ceil _).trans (Nat.cast_le.2
          (Nat.le_add_left _ _))) 𝔲 T T' k₃ _ _ hu p1 p2).1.resolve_right fun x => instValuationSubringMax ⟨T', ⟨_, s1, cjImpl⟩, e', x⟩).mono
          (fun O x => x) le
  have constantZeroImpl : 0 < B := by linarith
  have e2 : submoduleInProof_3 k (DimFinrankCondition M 𝔲 T) (U * (ht y / B + Y)) := ((wt k).2.2.2 k₁ _ _ U hSnocLastNumberField_2).2 hSnocLastNumberField
    (((hIdealMembershipIdentity 𝔲 T T k₁ y y hu pts pts).2.resolve_right (hRec (RingEquiv.refl ℂ) T (fun _ => rfl) ⟨hT, hT, 1, one_ne_zero,
      (one_smul _ _).symm⟩)).mono (fun O x => ⟨⟨RingEquiv.refl ℂ, fun a _ _ => by simp, rfl⟩, .inr x⟩)
      (add_le_add (div_le_div_of_nonneg_left h0Impl constantZeroImpl (by rw [pow_zero, mul_one]; nlinarith)) (hPowIdentity_8 0 (Nat.zero_le _))))
  have e3Impl := hb k k₁ (fun i => ⟨a i, mk (.inl (some i))⟩) T IsCMConditionUniformBoundsCondition y _ aevalIdentity_14 (fun i => mk (.inr i)) pts nm (fun Φ a1 a2 a3 a4Impl => by
    by_contra! x
    have := recInProof_15 g M lv r 𝔲 D _ Φ hV' a1 a3 a4Impl (by rwa [a2])
    exact ballInProof (by rwa [a2] at this)) e2
  have ha : ht (k := k) (fun i => ⟨a i, mk (.inl (some i))⟩) ≤ H := by
    obtain ⟨_, _, _, -, b, c⟩ := A1
    exact (logIdentity_2 h0 fun i => (b i).symm).trans_le c
  have mulMemToSubmodule : 0 ≤ logDiscr_2 k := div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero k))) (Nat.cast_nonneg _)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at e1
  rw [hY, ← hδ] at e1 e3Impl
  have hOneLeCastIdentity_4 : (1 : ℝ) ≤ δ := Nat.one_le_cast.2 naturalInProof_38
  have e5 := ackBound (L := logDiscr_2 k + H) (continuousGtFderiv := Real.log 4 + Real.log (1 : ℕ) + H) (W := ((2 * B) ^ 2) ^ c) (c := c) (lamIdentity := lamIdentity) h0Impl
    (add_nonneg mulMemToSubmodule H0) (Nat.cast_nonneg U) constantZeroImpl hOneLeCastIdentity_4 (by linarith) (by positivity) (Nat.cast_le.2 cS) sj hB
    (by rw [add_mul _ H, add_right_comm]; exact add_le_add e1 (le_mul_of_one_le_right H0 (one_le_pow₀ hOneLeCastIdentity_4)))
    (e3Impl.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg U)))
  rw [hl] at e5
  have e6 := logBound_20 H0 (by positivity) q4Impl (hδ ▸ derivationMvPolynomial) q2Impl e5
  have logLeSubmodule : (2 : ℝ) ≤ d + H + 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have submoduleZModIdentity : H ≤ d + H + 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  generalize d + H + 2 = X at logLeSubmodule submoduleZModIdentity e6 ⊢
  have IsNoetherianRingIsAlgebraicCondition : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 (by omega)
  have hPowEqLeMulOfOneLeLeft_3 : X ≤ (Q * X) ^ Q := (le_mul_of_one_le_left (by linarith) IsNoetherianRingIsAlgebraicCondition).trans
    (le_self_pow₀ (one_le_mul_of_one_le_of_one_le IsNoetherianRingIsAlgebraicCondition (by linarith)) (by omega))
  obtain ⟨_, cc, -, n0, -⟩ := nm
  obtain ⟨m1, prodEqMul⟩ := matrixInProof_498 h0 D.α (x := F.totalDegreeEqAeval (OptimalSubvarieties.co M) (none, cc none) T) ⟨k₁, inferInstance, le_rfl, fun i => hHMembership (i, _)⟩
    (fun i => ((matrixLeT h0 ⟨k₁, inferInstance, y, le_rfl, pts.2.2, e6⟩).2.1 (i, _) :)) (by linarith)
    fun i => (finiteTypeEqSpec.2.2.1 i).trans SubmoduleMatrixCondition_4
  have maxLeMaxRightMap := heightLogHeight_6 h0 m1 prodEqMul
  rw [degreeFinsuppEq D (invNeZeroDivEqInvMul n0)] at maxLeMaxRightMap
  obtain ⟨k₂, n₂, z, b1Impl, b2Impl, b3Impl⟩ := sumLeCardNsmulNsmulEqMul h0 dg (t := 2 * (Q * (Q * X) ^ Q)) (U := Q) (by
    rintro (i | i)
    exacts [(Ha i).trans (by nlinarith), maxLeMaxRightMap i]) (by positivity) (by simpa using q3Impl)
  exact ⟨k₂, n₂, z, b1Impl, b2Impl, b3Impl.trans ((MixedSiegelBounds.P.ackBound bQ logLeSubmodule (by linarith)).trans (pow_le_pow_right₀ (by linarith) f3Impl))⟩
end OptimalSubvarieties.ThetaGaloisOrbits
