module
public import P.DiophantineApplications.FunctionSizeBounds.InlMemRange
import P.DiophantineApplications.CurveDerivativeSizes.BoundedDegree

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Finset

private lemma addLePow_226 {a d g e mvPolynomialPadicAlgCl Uc : ℕ} (hΦ : mvPolynomialPadicAlgCl ≤ a * (4 * d + 1) + (2 * g + 1) + g + e)
    (hU : Uc ≤ g * (a * (4 * d + 1)) + g * (2 * g + 1) + g * g + 2 + g) :
    mvPolynomialPadicAlgCl + Uc ≤ (3 * g + 3) * ((a + 2 * g + 2) * (4 * d + 2) + e) + g ^ 2 + 2 := by
  have h1 : (g + 1) * (a * (4 * d + 1)) ≤ (3 * g + 3) * (a * (4 * d + 2)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
  have h2 : (2 * g + 2) * 2 ≤ (2 * g + 2) * (4 * d + 2) := Nat.mul_le_mul_left _ (by omega)
  have h2' : 3 * g ^ 2 + 5 * g + 3 ≤ (3 * g + 3) * ((2 * g + 2) * (4 * d + 2)) := by
    have : (3 * g + 3) * ((2 * g + 2) * 2) ≤ (3 * g + 3) * ((2 * g + 2) * (4 * d + 2)) :=
      Nat.mul_le_mul_left _ h2
    nlinarith
  have h3 : e ≤ (3 * g + 3) * e := Nat.le_mul_of_pos_left _ (by omega)
  have hexpImpl : (3 * g + 3) * ((a + 2 * g + 2) * (4 * d + 2) + e) = (3 * g + 3) * (a * (4 * d + 2)) +
      (3 * g + 3) * ((2 * g + 2) * (4 * d + 2)) + (3 * g + 3) * e := by ring
  have hsum : mvPolynomialPadicAlgCl + Uc ≤ (g + 1) * (a * (4 * d + 1)) + (3 * g ^ 2 + 5 * g + 3) + e := by
    have : (g + 1) * (a * (4 * d + 1)) = g * (a * (4 * d + 1)) + a * (4 * d + 1) := by ring
    have : g * (2 * g + 1) + g * g = 3 * g ^ 2 + g := by ring
    omega
  omega

open GCongrArgTheory in
public theorem unfoldHpreimageSub : CorollariesCurvesCondition_14 := by
  unfold CorollariesCurvesCondition_14 LiftConditionCondition_3 ArithmeticFrameCondition_2
  intro hInv wittVector_118 gInProof_8 hVal supportRenameOfInjective dvdTrans_2 gInProof_7 hPow gInProof_4 gInProof_3 finrankInProof_22 gInProof_9 gInProof_6
  intro hPG hpreimageSubConj_2 hAlgebraMapIdentity_8 hpreimageSub hEE hAddOrderOfEqN flatAlgebraMap mDifferentiableAt hBallMembership_3 conjInProof G G' liftInProof_39 hunitInProof_4 hHcardIdentity hRingOfIntegers hFH scaleInProof_6 naturalInProof_54
  unfold NumberFieldCardCarrierCondition_11
  intro F K _ _ _ _ 𝓑 P₀ y g k H₀ H q M _ _ P j hLogLeZ hH hq hpreimageSub_4 hIdx hM
  classical
  have hSizedIdentity_4 : SizedImpl 𝓑 P₀ y g H := sizedInProof hLogLeZ hH
  have filterInProof_55 : ValuationCondition G := liftInProof_39.1
  obtain ⟨hlt, -, -, -, -, -⟩ := hAlgebraMapIdentity_8 G filterInProof_55
  obtain ⟨PullBindCondition⟩ := hpreimageSub F K hLogLeZ.aevalEqAlgebraMap 𝓑.D (𝓑.CardCarrier ⊕ Empty)
  obtain ⟨instMaxInProof_2, hznImpl⟩ := hEE F K 𝓑.D (𝓑.CardCarrier ⊕ Empty) PullBindCondition (Sum.elim q Empty.elim) (by
    rintro (b | e) f hf
    · exact (hq b).1 f hf
    · exact e.elim)
  set k' : ℕ := 2 ^ Fintype.card 𝓑.CardCarrier * (k + 1) - 1 with hk'
  set D₀ : ℕ := G (g + k') with hFactorialIdentity
  set D₁ : ℕ := G (g + D₀) with hPowBound_73
  have hProdPosIdentity_4 : 1 ≤ D₀ := Nat.one_le_iff_ne_zero.2 (by
    have := hlt (g + k'); omega)
  have factorialInProof_190 : IsThetaGenEvalIdentityActionData ⊥ (D₁.factorial ^ 2) (mvPolynomialCardCarrier_3 PullBindCondition instMaxInProof_2 D₀ D₁) :=
    gInProof_7 hAddOrderOfEqN G hRingOfIntegers F K 𝓑 P₀ y g D₀ H q PullBindCondition instMaxInProof_2 hSizedIdentity_4 hq hpreimageSub_4 hznImpl hProdPosIdentity_4
  obtain ⟨Γ, hInstMax_2, hInstMax, hInstMax_3⟩ := scaleInProof_6 F K 𝓑 P₀ y g H q PullBindCondition instMaxInProof_2 hSizedIdentity_4 hq hpreimageSub_4 hznImpl
  obtain ⟨e₀, he₀, D, hGInProof_15, hGInProof_19, hφ⟩ :=
    gInProof_8 hVal hAddOrderOfEqN G hRingOfIntegers F K 𝓑 P₀ y g D₀ H q PullBindCondition instMaxInProof_2 hSizedIdentity_4 hq hpreimageSub_4 hznImpl hIdx hProdPosIdentity_4
  set rangeInProof_4 : MvPolynomial 𝓑.CardCarrier F := onePointZMod_6 instMaxInProof_2 (mvPolynomialCardCarrier PullBindCondition e₀ D) with hRankLtAleph0IffIdentity
  set φ : K := MvPolynomial.aeval 𝓑.s rangeInProof_4 with hDerivativeIdentity_4
  set p : ℕ := D₁.factorial ^ 2 / D ^ 2 with hp
  have hNNRealIdentity : 1 ≤ D := hProdPosIdentity_4.trans hGInProof_15
  have hpD : D ^ 2 * p = D₁.factorial ^ 2 :=
    Nat.mul_div_cancel' (pow_dvd_pow_of_dvd (Nat.dvd_factorial hNNRealIdentity hGInProof_19) 2)
  have hconstInProof : rangeInProof_4.IsHomogeneous (D ^ 2) := isHomogeneousInProof_26 instMaxInProof_2 ((hAddOrderOfEqN F K 𝓑 Empty PullBindCondition).2 e₀ D).1
  have hRangeEqBy_36 : rangeInProof_4 ^ p ∈ mvPolynomialCardCarrier_3 PullBindCondition instMaxInProof_2 D₀ D₁ := by
    unfold mvPolynomialCardCarrier_3
    exact Finset.mem_image.2 ⟨(e₀, D), Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le he₀),
      Finset.mem_Icc.2 ⟨hGInProof_15, hGInProof_19⟩⟩, rfl⟩
  obtain ⟨rangeCard_5, hGInProof_18, hGInProof_14, hIsIntegralEqBy_3⟩ :=
    gInProof_6 hVal hAddOrderOfEqN G G' liftInProof_39 hunitInProof_4 F K 𝓑 P₀ y g H q PullBindCondition instMaxInProof_2 hSizedIdentity_4 hq hpreimageSub_4 hznImpl
  set L : ℕ := 4 * D₁ with hL
  set g'' : ℕ := D₁.factorial ^ 2 + (g + 1) * (D₁ + 1) + 2 * g +
    D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g) with hAlgebraicIndependentEqBy
  set lamIdentity : ℕ := G g'' with hGLeLamIdentity
  set N : ℕ := 2 ^ lamIdentity * L.factorial ^ lamIdentity with hN
  have cardInProof_137 : Fintype.card 𝓑.CardCarrier ≤ g := hLogLeZ.card_le
  obtain ⟨constantZeroImpl, B1Impl, B2Impl, MatrixDetCondition, MvPowerSeriesMonomialCondition, IntermediateFieldFiniteDimensional_3⟩ := sqrtLeAdd hAlgebraMapIdentity_8 liftInProof_39 g k (Fintype.card 𝓑.CardCarrier) cardInProof_137
  have hAddIdentity_339 : G (g + D₁) + 2 * g + 1 ≤ G' (g + k) := MatrixDetCondition
  have hH0 : 0 ≤ H := by
    obtain ⟨b₀⟩ := hIdx
    exact (abcStatementNonneg_2 _).trans ((hq b₀).2.2 𝓑.t (Or.inl rfl)).2
  have hInstMaxEqBy : (mvPolynomialCardCarrier_3 PullBindCondition instMaxInProof_2 D₀ D₁).card ≤ (g + 1) * (D₁ + 1) := by
    unfold mvPolynomialCardCarrier_3
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range, Nat.card_Icc]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hg1 : D₁.factorial ^ 2 + (mvPolynomialCardCarrier_3 PullBindCondition instMaxInProof_2 D₀ D₁).card + Fintype.card 𝓑.CardCarrier ≤ g'' := by
    rw [hAlgebraicIndependentEqBy]; omega
  have hg2 : D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g) ≤ g'' := by rw [hAlgebraicIndependentEqBy]; omega
  have hMg : Fintype.card M + Fintype.card 𝓑.CardCarrier ≤ g'' := by rw [hAlgebraicIndependentEqBy]; omega
  have hHkIdentity : (k' : ℝ) + 1 = 2 ^ Fintype.card 𝓑.CardCarrier * ((k : ℝ) + 1) := by
    have h1 : 1 ≤ 2 ^ Fintype.card 𝓑.CardCarrier * (k + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [hk']; push_cast [Nat.cast_sub h1]; ring
  have hkk' : k ≤ k' := by
    rw [hk']
    have : k + 1 ≤ 2 ^ Fintype.card 𝓑.CardCarrier * (k + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  set rangeImage_9 : Finset K := (Γ ×ˢ Finset.range (L + 1)).image fun isHomogeneousIdentity => 𝓑.D^[isHomogeneousIdentity.2] isHomogeneousIdentity.1 with rangeImage_8
  set cs : Finset F := Finset.univ.image (fun b => valueImpl (q b) 𝓑.t) ∪
    (Finset.range (Fintype.card 𝓑.CardCarrier + 1)).image (fun e : ℕ => (e : F)) with hcs
  set DifferentiableExpSubmoduleDimData : Finset K := cs.image fun c => 𝓑.t - algebraMap F K c with hTs
  have hMemUnionRightIdentity_6 : (0 : F) ∈ cs := Finset.mem_union_right _ (Finset.mem_image.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), by simp⟩)
  set CsImpl : Finset K := rangeInProof_4.support.image fun β => algebraMap F K (rangeInProof_4.coeff β) with hCs
  set univImage_52 : Finset K := rangeImage_9 ∪ DifferentiableExpSubmoduleDimData ∪ Finset.univ.image 𝓑.s ∪ CsImpl with hCoeffIdentity_17
  set Φ : Fin univImage_52.card → K := fun f => (univImage_52.equivFin.symm f : K) with hΦ
  have hEquivFinIdentity : ∀ f, f ∈ univImage_52 → ∃ f', Φ f' = f := fun f hf => ⟨univImage_52.equivFin ⟨f, hf⟩, by simp [hΦ]⟩
  have hEquivFinIdentity_6 : ∀ f', Φ f' ∈ univImage_52 := fun f' => (univImage_52.equivFin.symm f').2
  set hh : M → P.L := fun i => P.x (.inr i) φ ^ p with permInProof_12
  set U1Impl : Finset P.L := (Finset.univ ×ˢ rangeImage_9.filter (· ≠ 0)).image fun iffIffDefMatrix => P.x (.inr iffIffDefMatrix.1) iffIffDefMatrix.2
  set U2Impl : Finset P.L := (Finset.univ ×ˢ DifferentiableExpSubmoduleDimData).image fun iffIffDefMatrix => P.x (.inr iffIffDefMatrix.1) iffIffDefMatrix.2
  set submonoidInProof_8 : Finset P.L := ((Finset.univ : Finset (M × M)).filter fun ilImpl => ilImpl.1 ≠ ilImpl.2).image
    fun ilImpl => P.x (.inr ilImpl.1) 𝓑.t - P.x (.inr ilImpl.2) 𝓑.t
  set matrixInr_6 : P.L := (Matrix.of fun b c => P.x (.inr (j c)) (𝓑.s b)).det with hDetDistinct_5
  set 𝒰 : Finset P.L := U1Impl ∪ U2Impl ∪ submonoidInProof_8 ∪ {matrixInr_6, 1} ∪ Finset.univ.image hh with h𝒰
  set Ξ : M → Finset P.L := fun i =>
    ((Γ ×ˢ Finset.range L).filter fun isHomogeneousIdentity => 𝓑.D^[isHomogeneousIdentity.2 + 1] isHomogeneousIdentity.1 ≠ 0).image
      (fun isHomogeneousIdentity => P.x (.inr i) (𝓑.D^[isHomogeneousIdentity.2] isHomogeneousIdentity.1)) ∪ DifferentiableExpSubmoduleDimData.image (P.x (.inr i)) with powerSeriesCoeff_13
  refine ⟨univImage_52.card, Φ, Γ, 𝒰, rangeCard_5, Ξ, hh, D₁.factorial ^ 2, N, ∅, ?_, ?_, ?_, ?_, ?_, hGInProof_18, hGInProof_14, ?_, ?_,
    by positivity, by positivity, ?_, by simp, ?_⟩
  ·
    have hLieEqLeSupLeft : (3 * g + 3) * ((G g + 2 * g + 2) * (4 * D₁ + 2) + (D₁ ^ 2 + 1) ^ g) + g ^ 2 + 2 ≤ G' (g + k) := B1Impl
    have hCardEqBy_146 : rangeImage_9.card ≤ G g * (4 * D₁ + 1) := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_range]
      exact Nat.mul_le_mul hInstMax_2 (by rw [hL])
    have hLeTransIdentity_68 : cs.card ≤ 2 * g + 1 := by
      refine (Finset.card_union_le _ _).trans ?_
      have h1 : (Finset.univ.image fun b => valueImpl (q b) 𝓑.t).card ≤ g :=
        Finset.card_image_le.trans (by simpa using cardInProof_137)
      have h2 : ((Finset.range (Fintype.card 𝓑.CardCarrier + 1)).image fun e : ℕ => (e : F)).card ≤ g + 1 :=
        Finset.card_image_le.trans (by simpa using cardInProof_137)
      omega
    have hCardEqCardImageLe_2 : DifferentiableExpSubmoduleDimData.card ≤ 2 * g + 1 := Finset.card_image_le.trans hLeTransIdentity_68
    have hscImpl : (Finset.univ.image 𝓑.s).card ≤ g := Finset.card_image_le.trans (by simpa using cardInProof_137)
    have hSubtypeIdentity_7 : CsImpl.card ≤ (D₁ ^ 2 + 1) ^ g := by
      refine Finset.card_image_le.trans ((supportLeCard_5 hconstInProof).trans ?_)
      exact (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.pow_le_pow_left hGInProof_19 2) 1) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) cardInProof_137)
    have coeffInProof_58 : univImage_52.card ≤ G g * (4 * D₁ + 1) + (2 * g + 1) + g + (D₁ ^ 2 + 1) ^ g := by
      rw [hCoeffIdentity_17]
      have := Finset.card_union_le (rangeImage_9 ∪ DifferentiableExpSubmoduleDimData ∪ Finset.univ.image 𝓑.s) CsImpl
      have := Finset.card_union_le (rangeImage_9 ∪ DifferentiableExpSubmoduleDimData) (Finset.univ.image 𝓑.s)
      have := Finset.card_union_le rangeImage_9 DifferentiableExpSubmoduleDimData
      omega
    have hUc : 𝒰.card ≤ g * (G g * (4 * D₁ + 1)) + g * (2 * g + 1) + g * g + 2 + g := by
      have e1 : U1Impl.card ≤ g * (G g * (4 * D₁ + 1)) := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, Finset.card_univ]
        exact Nat.mul_le_mul hM ((Finset.card_filter_le _ _).trans hCardEqBy_146)
      have e2 : U2Impl.card ≤ g * (2 * g + 1) := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, Finset.card_univ]
        exact Nat.mul_le_mul hM hCardEqCardImageLe_2
      have e3Impl : submonoidInProof_8.card ≤ g * g := by
        refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
        rw [Finset.card_univ, Fintype.card_prod]
        exact Nat.mul_le_mul hM hM
      have e4 : ({matrixInr_6, 1} : Finset P.L).card ≤ 2 := Finset.card_le_two
      have e5 : (Finset.univ.image hh).card ≤ g := Finset.card_image_le.trans (by simpa using hM)
      rw [h𝒰]
      have := Finset.card_union_le (U1Impl ∪ U2Impl ∪ submonoidInProof_8 ∪ {matrixInr_6, 1}) (Finset.univ.image hh)
      have := Finset.card_union_le (U1Impl ∪ U2Impl ∪ submonoidInProof_8) {matrixInr_6, 1}
      have := Finset.card_union_le (U1Impl ∪ U2Impl) submonoidInProof_8
      have := Finset.card_union_le U1Impl U2Impl
      omega
    exact (addLePow_226 coeffInProof_58 hUc).trans hLieEqLeSupLeft
  ·
    intro f'
    have hf := hEquivFinIdentity_6 f'
    generalize Φ f' = f at hf ⊢
    have hAddIdentity_141 : 2 * g + 1 ≤ G' (g + k) := by omega
    have hOneBound_40 : (1 : ℝ) ≤ G' (g + k) := by exact_mod_cast (by omega : 1 ≤ G' (g + k))
    have hAddIdentity_221 : ∀ {a : ℝ}, a ≤ H → a ≤ (G' (g + k) : ℝ) * (1 + H) := fun ha => xLeAdd_3 ha hH0 hOneBound_40
    simp only [hCoeffIdentity_17, Finset.mem_union] at hf
    rcases hf with ((hf | hf) | hf) | hf
    ·
      obtain ⟨⟨f₀, m⟩, hfm, rfl⟩ := Finset.mem_image.1 hf
      obtain ⟨hf₀, hm⟩ := Finset.mem_product.1 hfm
      rw [Finset.mem_range] at hm
      have hDerivativeIdentity_2 : g ≤ G g := (hlt g).le
      have hG1Impl : (1 : ℝ) ≤ G g := by exact_mod_cast (by have := hlt g; omega : 1 ≤ G g)
      have hdegImpl : DegreeLe P₀ (G g) := ⟨hLogLeZ.degree.1.trans hDerivativeIdentity_2, fun i => (hLogLeZ.degree.2 i).trans hDerivativeIdentity_2⟩
      have hFinrankIdentity : height P₀ ≤ G g * (1 + H) := xLeAdd_3 (hLogLeZ.height_le.trans hH) hH0 hG1Impl
      have hR := wittVector_118 hInv F K P₀ 𝓑.t y f₀ 𝓑.D (G g) (G g * (1 + H)) hLogLeZ.model 𝓑.hOneIdentity hdegImpl hFinrankIdentity
        (hInstMax f₀ hf₀) m
      simp only at hR
      set R : ℕ := corollariesCurves_2^[4] (G g + 1) with hSubmoduleConditionEqMaxSubmodule
      have hm' : m + 1 ≤ 4 * D₁ + 1 := by rw [hL] at hm; omega
      have hB2 : R * (4 * D₁ + 1) * (G g + 4 * D₁ + 2) ≤ G' (g + k) := B2Impl
      have heightLeFinrank : R * (m + 1) ≤ G' (g + k) := by
        calc R * (m + 1) ≤ R * (4 * D₁ + 1) * 1 := by rw [mul_one]; exact Nat.mul_le_mul_left _ hm'
          _ ≤ R * (4 * D₁ + 1) * (G g + 4 * D₁ + 2) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ _ := hB2
      exact inlCondition hR heightLeFinrank (logLeG hH0 hm' hB2)
    ·
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hf
      have hCLeH : ht c ≤ H ⊔ (g : ℝ) := by
        rcases Finset.mem_union.1 hc with hc | hc
        · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hc
          exact le_sup_of_le_left ((hq b).2.2 𝓑.t (Or.inl rfl)).2
        · obtain ⟨e', heImpl, rfl⟩ := Finset.mem_image.1 hc
          rw [Finset.mem_range] at heImpl
          refine le_sup_of_le_right ((abcStatementLeN e').trans ?_)
          exact_mod_cast (by omega : e' ≤ g)
      refine inlCondition (inlConditionAlgebraMap_2 𝓑.t y c hCLeH) (by omega) ?_
      refine sup_le (hAddIdentity_221 le_rfl) ?_
      exact aLeAdd_5 (by exact_mod_cast (by omega : g ≤ G' (g + k))) (Nat.cast_nonneg _) hH0
    ·
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hf
      have h1 := inlCondition_14 hH0 (hSizedIdentity_4.basis a.1).2 (a.2 : ℕ)
      have ha2Impl : (a.2 : ℕ) ≤ g := by
        have := a.2.2; have := hLogLeZ.cardBound_5 a.1; omega
      exact inlCondition h1 (by omega) (hAddIdentity_221 le_rfl)
    ·
      obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hf
      have hβ := hFH F K 𝓑 P₀ y g H q PullBindCondition instMaxInProof_2 hSizedIdentity_4 hq hpreimageSub_4 hznImpl e₀ he₀ D β
      refine inlCondition (repEqC 𝓑.t y _ hβ) (Nat.zero_le _) ?_
      have mDifferentiableAt : G (g + D) ≤ G' (g + k) := (filterInProof_55.1 (by omega : g + D ≤ g + D₁)).trans (by omega)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast mDifferentiableAt) (by linarith)
  · exact hInstMax_2.trans IntermediateFieldFiniteDimensional_3
  · intro f hf
    refine ⟨hEquivFinIdentity f ?_, inlCondition (hInstMax f hf) IntermediateFieldFiniteDimensional_3 ?_⟩
    · simp only [hCoeffIdentity_17, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨(f, 0), Finset.mem_product.2
        ⟨hf, Finset.mem_range.2 (Nat.succ_pos _)⟩, rfl⟩)))
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast IntermediateFieldFiniteDimensional_3) (by linarith)
  ·
    have addInProof : MvPolynomialBoundedDegreeCondition := boundedDegree_50
    have hOneBound_40 : 1 ≤ G' (g + k) := by omega
    have hFactorialIdentity_18 : D₁.factorial ^ 2 * (1 + g * D₁ ^ 2 + (D₁ ^ 2 + 1) ^ g) + g * (g + 1) + 2 ≤ G' (g + k) := MvPowerSeriesMonomialCondition
    set W : M × Fin univImage_52.card → P.L := fun p => P.x (.inr p.1) (Φ p.2) with hWdef
    have hW : ∀ i f (hf : f ∈ univImage_52), W (i, univImage_52.equivFin ⟨f, hf⟩) = P.x (.inr i) f := fun i f hf => by
      simp [hWdef, hΦ]
    have hinj : ∀ i, Function.Injective (P.x (.inr i)) := fun i => (P.x (.inr i)).toRingHom.injective
    have hvar : ∀ i f (hf : f ∈ univImage_52), f ≠ 0 → P.x (.inr i) f ≠ 0 ∧
        QuotOfSize (G' (g + k)) W (P.x (.inr i) f) := fun i f hf rEqZero => by
      refine ⟨(map_ne_zero_iff _ (hinj i)).2 rEqZero, ?_⟩
      have h := quotOfSizeMvPolynomial W (MvPolynomial.X (i, univImage_52.equivFin ⟨f, hf⟩))
        ((addInProof _ Empty 1 0 0 0).2.2.1 (i, univImage_52.equivFin ⟨f, hf⟩))
      rw [MvPolynomial.aeval_X, hW] at h
      exact explicitInequalities_4 h hOneBound_40
    have ht0Impl : 𝓑.t - algebraMap F K 0 ∈ univImage_52 := by
      simp only [hCoeffIdentity_17, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨0, hMemUnionRightIdentity_6, rfl⟩)))
    intro u hu
    simp only [h𝒰, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with ((((hu | hu) | hu) | hu | hu) | hu)
    · obtain ⟨⟨i, f⟩, hif, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨-, hf⟩ := Finset.mem_product.1 hif
      obtain ⟨hf, rEqZero⟩ := Finset.mem_filter.1 hf
      exact hvar i f (by simp only [hCoeffIdentity_17, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl hf))) rEqZero
    · obtain ⟨⟨i, f⟩, hif, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨-, hf⟩ := Finset.mem_product.1 hif
      refine hvar i f (by simp only [hCoeffIdentity_17, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr hf))) ?_
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hf
      refine sub_ne_zero.2 fun h => 𝓑.transcendental ?_
      rw [h]; exact isAlgebraic_algebraMap c
    · obtain ⟨⟨i, l⟩, hilImpl, rfl⟩ := Finset.mem_image.1 hu
      have hINeMemFilter : i ≠ l := (Finset.mem_filter.1 hilImpl).2
      refine ⟨subNeZero_10 mDifferentiableAt 𝓑 P (fun h => hINeMemFilter (Sum.inr_injective h)), ?_⟩
      have hb := (addInProof (M × Fin univImage_52.card) Empty 1 1 (MvPolynomial.X (i, univImage_52.equivFin ⟨_, ht0Impl⟩))
        (-MvPolynomial.X (l, univImage_52.equivFin ⟨_, ht0Impl⟩))).2.2.2.2.2.1 ((addInProof _ Empty 1 0 0 0).2.2.1 _)
        ((addInProof _ Empty 1 1 (MvPolynomial.X (l, univImage_52.equivFin ⟨_, ht0Impl⟩)) 0).2.2.2.2.1
          ((addInProof _ Empty 1 0 0 0).2.2.1 _))
      have h := explicitInequalities_4 (quotOfSizeMvPolynomial W _ hb) (by omega : 1 + 1 ≤ G' (g + k))
      rw [map_add, map_neg, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hW, hW, ← sub_eq_add_neg,
        map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, map_zero, sub_zero, sub_zero] at h
      exact h
    · rw [hu]
      refine ⟨matrixNeZero_25 mDifferentiableAt flatAlgebraMap 𝓑 P j, ?_⟩
      have hs : ∀ b, 𝓑.s b ∈ univImage_52 := fun b => by simp [hCoeffIdentity_17]
      have hb := (addInProof (M × Fin univImage_52.card) 𝓑.CardCarrier 1 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (Matrix.of fun b c => MvPolynomial.X (j c, univImage_52.equivFin ⟨_, hs b⟩))
        (fun b c => (addInProof _ Empty 1 0 0 0).2.2.1 _)
      have h := explicitInequalities_4 (g' := G' (g + k)) (quotOfSizeMvPolynomial W _ hb) (by
        have : Fintype.card 𝓑.CardCarrier * (1 + Fintype.card 𝓑.CardCarrier) ≤ g * (g + 1) := by
          rw [add_comm 1]; exact Nat.mul_le_mul cardInProof_137 (by omega)
        omega)
      have he : (Matrix.of fun b c => MvPolynomial.X (j c, univImage_52.equivFin ⟨_, hs b⟩)).map
          (MvPolynomial.aeval (R := ℤ) W) = Matrix.of fun b c => P.x (.inr (j c)) (𝓑.s b) := by
        ext b c; simp [hW]
      rw [AlgHom.map_det, AlgHom.mapMatrix_apply, he] at h
      exact h
    · rw [hu]
      refine ⟨one_ne_zero, ?_⟩
      have hb := (addInProof (M × Fin univImage_52.card) Empty 0 0 0 0).2.2.2.1 1 (by simp)
      have h := explicitInequalities_4 (g' := G' (g + k)) (quotOfSizeMvPolynomial W _ hb) (Nat.zero_le _)
      simpa using h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
      refine ⟨pow_ne_zero _ ((map_ne_zero_iff _ (hinj i)).2 hφ), ?_⟩
      obtain ⟨a₀⟩ := hIdx
      have hs : ∀ b, 𝓑.s b ∈ univImage_52 := fun b => by simp [hCoeffIdentity_17]
      have hcmImpl : ∀ β ∈ rangeInProof_4.support, algebraMap F K (rangeInProof_4.coeff β) ∈ univImage_52 := fun β hβ => by
        simp only [hCoeffIdentity_17, Finset.mem_union]; exact Or.inr (Finset.mem_image.2 ⟨β, hβ, rfl⟩)
      let xIdentity_15 : (𝓑.CardCarrier →₀ ℕ) → M × Fin univImage_52.card := fun β =>
        if h : β ∈ rangeInProof_4.support then (i, univImage_52.equivFin ⟨_, hcmImpl β h⟩) else (i, univImage_52.equivFin ⟨_, hs a₀⟩)
      have h := quotOfSizeCard_7 addInProof (P.x (.inr i)) 𝓑.s rangeInProof_4 hconstInProof W (fun a => (i, univImage_52.equivFin ⟨_, hs a⟩)) xIdentity_15
        (fun a => hW i _ _) (fun β hβ => by simp only [xIdentity_15, dif_pos hβ]; exact hW i _ _) p
      refine explicitInequalities_4 h ?_
      have hp1 : p ≤ D₁.factorial ^ 2 := Nat.div_le_self _ _
      have hD2Impl : D ^ 2 ≤ D₁ ^ 2 := Nat.pow_le_pow_left hGInProof_19 2
      have hpowImpl : (D ^ 2 + 1) ^ Fintype.card 𝓑.CardCarrier ≤ (D₁ ^ 2 + 1) ^ g :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) cardInProof_137)
      have hcd : Fintype.card 𝓑.CardCarrier * D ^ 2 ≤ g * D₁ ^ 2 := Nat.mul_le_mul cardInProof_137 hD2Impl
      calc p * (1 + Fintype.card 𝓑.CardCarrier * D ^ 2 + (D ^ 2 + 1) ^ Fintype.card 𝓑.CardCarrier)
          ≤ D₁.factorial ^ 2 * (1 + g * D₁ ^ 2 + (D₁ ^ 2 + 1) ^ g) := Nat.mul_le_mul hp1 (by omega)
        _ ≤ G' (g + k) := by omega
  ·
    intro i u hu
    simp only [powerSeriesCoeff_13, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hu
    rcases hu with ⟨⟨f, m⟩, ⟨⟨hf, hm⟩, hm1⟩, rfl⟩ | ⟨f, hf, rfl⟩
    · have hm0 : 𝓑.D^[m] f ≠ 0 := fun h0 => hm1 (by rw [Function.iterate_succ_apply', h0, map_zero])
      have hmem : ∀ m', m' ≤ L → 𝓑.D^[m'] f ≠ 0 → P.x (.inr i) (𝓑.D^[m'] f) ∈ 𝒰 := fun m' hm' h0 => by
        have hinImpl : (i, 𝓑.D^[m'] f) ∈ (Finset.univ ×ˢ rangeImage_9.filter (· ≠ 0)) :=
          Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_image.2
            ⟨(f, m'), Finset.mem_product.2 ⟨hf, Finset.mem_range.2 (by omega)⟩, rfl⟩, h0⟩⟩
        simp only [h𝒰, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨_, hinImpl, rfl⟩))))
      refine ⟨hmem m hm.le hm0, ?_, inlMemRange P _ _⟩
      simp only [P.hEqInProof, ↓reduceIte]
      rw [← Function.iterate_succ_apply' 𝓑.D m f]
      exact hmem (m + 1) hm hm1
    · have hU2Impl : P.x (.inr i) f ∈ 𝒰 := by
        have hinImpl : (i, f) ∈ (Finset.univ ×ˢ DifferentiableExpSubmoduleDimData) := Finset.mem_product.2 ⟨Finset.mem_univ _, hf⟩
        simp only [h𝒰, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨_, hinImpl, rfl⟩))))
      refine ⟨hU2Impl, ?_, inlMemRange P _ _⟩
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hf
      simp only [P.hEqInProof, ↓reduceIte, map_sub, 𝓑.hOneIdentity, Derivation.map_algebraMap, sub_zero, map_one]
      simp [h𝒰]
  · intro i; simp [h𝒰]
  · exact constantZeroImpl
  ·
    intro x z hx hz hU
    haveI : Nonempty M := ⟨j (Classical.arbitrary _)⟩
    have hGInProof_5 : ∀ i, ∀ f ∈ univImage_52, f ∈ (x i).1 := fun i f hf => by
      obtain ⟨f', rfl⟩ := hEquivFinIdentity f hf; exact (hx i).2.2 f'
    have hsx : ∀ i a, 𝓑.s a ∈ (x i).1 := fun i a =>
      hGInProof_5 i _ (by simp [hCoeffIdentity_17])
    have hstab : ∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1 := fun i => (hx i).2.1.1
    have hDetDistinct : ∀ i f, f ∈ (x i).1 → P.x (.inr i) f ∈ 𝒰 → valueImpl (x i) f ≠ 0 := fun i f hf hu => by
      have h := hz.mem (.inr i) f hf
      simp only [Sum.elim_inr] at h
      rw [← h.2]; exact hU _ hu
    have hdetImpl : (Matrix.of fun b c => valueImpl (x (j c)) (𝓑.s b)).det ≠ 0 := by
      have hm : ∀ b c, (Matrix.of fun b c => P.x (.inr (j c)) (𝓑.s b)) b c ∈ z.A := fun b c => by
        have h := hz.mem (.inr (j c)) _ (hsx (j c) b)
        simp only [Sum.elim_inr] at h
        exact h.1
      have hd := hU matrixInr_6 (by simp [h𝒰])
      rw [hDetDistinct_5, (detEqMatrix z _ hm).2] at hd
      convert hd using 2
      ext b c
      have h := hz.mem (.inr (j c)) _ (hsx (j c) b)
      simp only [Sum.elim_inr] at h
      simp [h.2]
    have hMem_44 : ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ) (ν : ℝ), (∀ i, ∀ f ∈ Γ, w (valueImpl (x i) f) ≤ ν) →
        (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) → (∀ i, 0 < μ i) →
        ∀ i, ∀ f ∈ Γ, f ∈ (x i).1 ∧ w (valueImpl (x i) f) ≤ ν ∧ ∀ m < 4 * D₁, 𝓑.D^[m] f ≠ 0 →
          valueImpl (x i) (𝓑.D^[m] f) ≠ 0 ∧
            w (valueImpl (x i) (𝓑.D^[m + 1] f) / valueImpl (x i) (𝓑.D^[m] f)) ≤ μ i := by
      intro w μ ν hΛ hZModIdentity_52 hμ i f hf
      have hfDImpl : ∀ m ≤ L, 𝓑.D^[m] f ∈ univImage_52 := fun m hm => by
        simp only [hCoeffIdentity_17, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨(f, m), Finset.mem_product.2
          ⟨hf, Finset.mem_range.2 (Nat.lt_succ_of_le hm)⟩, rfl⟩)))
      refine ⟨hGInProof_5 i f (by simpa using hfDImpl 0 (Nat.zero_le _)), hΛ i f hf, fun m hm hm0 => ?_⟩
      have hmem : 𝓑.D^[m] f ∈ (x i).1 := hGInProof_5 i _ (hfDImpl m hm.le)
      have extInProof : P.x (.inr i) (𝓑.D^[m] f) ∈ 𝒰 := by
        have hinImpl : (i, 𝓑.D^[m] f) ∈ (Finset.univ ×ˢ rangeImage_9.filter (· ≠ 0)) :=
          Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_image.2
            ⟨(f, m), Finset.mem_product.2 ⟨hf, Finset.mem_range.2 (by omega)⟩, rfl⟩, hm0⟩⟩
        simp only [h𝒰, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨_, hinImpl, rfl⟩))))
      have hNeInProof : valueImpl (x i) (𝓑.D^[m] f) ≠ 0 := hDetDistinct i _ hmem extInProof
      refine ⟨hNeInProof, ?_⟩
      by_cases h1 : 𝓑.D^[m + 1] f = 0
      · have : valueImpl (x i) (𝓑.D^[m + 1] f) = 0 := by
          rw [h1]
          have h0 := ((hVal F K).1 (x i)).choose_spec.2.1 0
          simpa using h0
        rw [this, zero_div, map_zero]; exact (hμ i).le
      · have hu : P.x (.inr i) (𝓑.D^[m] f) ∈ Ξ i := by
          simp only [powerSeriesCoeff_13, Finset.mem_union]
          exact Or.inl (Finset.mem_image.2 ⟨(f, m), Finset.mem_filter.2
            ⟨Finset.mem_product.2 ⟨hf, Finset.mem_range.2 hm⟩, h1⟩, rfl⟩)
        have := hZModIdentity_52 i _ hu
        rwa [inrEqValue hz i hmem (hstab i _ hmem) hNeInProof, ← Function.iterate_succ_apply' 𝓑.D m f] at this
    have honeImpl : ∀ i, valueImpl (x i) 1 = 1 := fun i => by
      have h1 := ((hVal F K).1 (x i)).choose_spec.2.1 1
      simpa using h1
    have hTs : ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
        (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
        ∀ i (c : F), c ∈ cs → valueImpl (x i) 𝓑.t ≠ c ∧ w (valueImpl (x i) 𝓑.t - c)⁻¹ ≤ μ i := by
      intro w μ hZModIdentity_52 i c hc
      have hmemT : 𝓑.t - algebraMap F K c ∈ DifferentiableExpSubmoduleDimData := Finset.mem_image.2 ⟨c, hc, rfl⟩
      have hmem : 𝓑.t - algebraMap F K c ∈ (x i).1 := hGInProof_5 i _ (by
        simp only [hCoeffIdentity_17, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr hmemT)))
      have hValueIdentity_14 : valueImpl (x i) (𝓑.t - algebraMap F K c) = valueImpl (x i) 𝓑.t - c := by
        obtain ⟨ψ, hψ, hc', -⟩ := (hVal F K).1 (x i)
        have ht : 𝓑.t ∈ (x i).1 := ((hx i).2.1.2.2 𝓑.t (Or.inl rfl)).1
        have hcmImpl : algebraMap F K c ∈ (x i).1 := (x i).2.1 c
        have e := hψ (⟨_, ht⟩ - ⟨_, hcmImpl⟩)
        rw [map_sub, hψ, hψ, hc'] at e
        exact e.symm
      have hU2Impl : P.x (.inr i) (𝓑.t - algebraMap F K c) ∈ 𝒰 := by
        have hinImpl : (i, 𝓑.t - algebraMap F K c) ∈ (Finset.univ ×ˢ DifferentiableExpSubmoduleDimData) :=
          Finset.mem_product.2 ⟨Finset.mem_univ _, hmemT⟩
        simp only [h𝒰, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨_, hinImpl, rfl⟩))))
      have hNeInProof := hDetDistinct i _ hmem hU2Impl
      have hne' := hNeInProof
      rw [hValueIdentity_14] at hne'
      refine ⟨sub_ne_zero.1 hne', ?_⟩
      have hu : P.x (.inr i) (𝓑.t - algebraMap F K c) ∈ Ξ i := by
        simp only [powerSeriesCoeff_13, Finset.mem_union]; exact Or.inr (Finset.mem_image.2 ⟨_, hmemT, rfl⟩)
      have hb := hZModIdentity_52 i _ hu
      have hD1 : 𝓑.D (𝓑.t - algebraMap F K c) = 1 := by
        rw [map_sub, 𝓑.hOneIdentity, Derivation.map_algebraMap, sub_zero]
      rw [inrEqValue hz i hmem (hstab i _ hmem) hNeInProof, hValueIdentity_14, hD1, honeImpl, one_div] at hb
      exact hb
    have hValueIdentity_12 : ∀ b, valueImpl (q b) 𝓑.t ∈ cs := fun b =>
      Finset.mem_union_left _ (Finset.mem_image.2 ⟨b, Finset.mem_univ _, rfl⟩)
    have hCardCardCarrier : ∀ e ≤ Fintype.card 𝓑.CardCarrier, ((e : ℕ) : F) ∈ cs := fun e he =>
      Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, Finset.mem_range.2 (Nat.lt_succ_of_le he), rfl⟩)
    have hAbsoluteValue_4 : ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
        (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
        (∀ i l, l ≠ i → w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ μ i) →
        ∀ i (c : F), (∃ l ≠ i, c = valueImpl (x l) 𝓑.t) ∨ (∃ j, c = valueImpl (q j) 𝓑.t) ∨
          (∃ e ≤ Fintype.card 𝓑.CardCarrier, c = (e : ℕ)) → valueImpl (x i) 𝓑.t ≠ c ∧ w (valueImpl (x i) 𝓑.t - c)⁻¹ ≤ μ i := by
      intro w μ hZModIdentity_52 hd i c hc
      rcases hc with ⟨l, hl, rfl⟩ | ⟨b, rfl⟩ | ⟨e, he, rfl⟩
      · have hti : 𝓑.t ∈ (x i).1 := ((hx i).2.1.2.2 𝓑.t (Or.inl rfl)).1
        have htlImpl : 𝓑.t ∈ (x l).1 := ((hx l).2.1.2.2 𝓑.t (Or.inl rfl)).1
        have h1 := hz.mem (.inr i) _ hti
        have h2 := hz.mem (.inr l) _ htlImpl
        simp only [Sum.elim_inr] at h1 h2
        have hsub : z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) = valueImpl (x i) 𝓑.t - valueImpl (x l) 𝓑.t := by
          rw [valuationBound_11 z h1.1 h2.1, h1.2, h2.2]
        have hNormLeExp : P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ 𝒰 := by
          have hinImpl : (i, l) ∈ (Finset.univ : Finset (M × M)).filter fun ilImpl => ilImpl.1 ≠ ilImpl.2 :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hl h.symm⟩
          simp only [h𝒰, Finset.mem_union]
          exact Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨_, hinImpl, rfl⟩)))
        have hNeInProof := hU _ hNormLeExp
        rw [hsub] at hNeInProof
        refine ⟨sub_ne_zero.1 hNeInProof, ?_⟩
        have := hd i l hl
        rwa [hsub] at this
      · exact hTs w μ hZModIdentity_52 i _ (hValueIdentity_12 b)
      · exact hTs w μ hZModIdentity_52 i _ (hCardCardCarrier e he)
    obtain ⟨c, m, e, hCardDistinct_2, hb⟩ := valueStrictBound hPG gInProof_3 gInProof_4 hVal hPow hBallMembership_3 conjInProof hAddOrderOfEqN finrankInProof_22 G filterInProof_55.1 naturalInProof_54 𝓑 y H
      q PullBindCondition instMaxInProof_2 Γ g k k' D₀ D₁ g'' lamIdentity hInstMax_3 le_rfl hProdPosIdentity_4 hHkIdentity factorialInProof_190 hg1 hg2 le_rfl M P j hM hMg x z
      (fun i => (hx i).2.1) hz hsx hdetImpl
    have hLamIdentityEqOneLeIffNeZero : 1 ≤ lamIdentity := Nat.one_le_iff_ne_zero.2 (by have := hlt g''; omega)
    have hlocNoeth : L.factorial ∣ N := Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
    refine ⟨c, m, e, hCardDistinct_2, fun w μ hw hμ => ⟨fun ν hν _ hΛ hZModIdentity_52 => ⟨fun i => ?_, fun hd a i => ?_⟩,
      fun hna hS1 hN1 periodPair => ⟨fun i => ?_, ?_⟩⟩⟩
    ·
      obtain ⟨θ, hOneLeExp, hIsNonarchimedeanBound, naturalInProof_59, hNBound_7⟩ := gInProof_3 F w L lamIdentity hw
      have hCardEqBy_11 : Fintype.card Unit ≤ g := by
        have := Fintype.card_pos (α := 𝓑.CardCarrier); simp; omega
      obtain ⟨S, hS, hConjInstMax⟩ := prodMemInstMax hPG gInProof_4 hVal hPow hBallMembership_3 conjInProof hAddOrderOfEqN G filterInProof_55.1 𝓑 q PullBindCondition instMaxInProof_2 Γ g k' D₀ D₁
        hInstMax_3 le_rfl hProdPosIdentity_4 Unit (fun _ => x i) hCardEqBy_11 (fun _ => hstab i) w (fun _ => μ i) ν θ
        (fun _ => hμ i) hν hOneLeExp hIsNonarchimedeanBound naturalInProof_59 (fun _ => hMem_44 w μ ν hΛ hZModIdentity_52 hμ i) (by
          intro u c hc
          rcases hc with ⟨l, hl, -⟩ | ⟨b, rfl⟩ | ⟨e', heImpl, rfl⟩
          · exact absurd (Subsingleton.elim l u) hl
          · exact hTs w μ hZModIdentity_52 i _ (hValueIdentity_12 b)
          · exact hTs w μ hZModIdentity_52 i _ (hCardCardCarrier e' heImpl))
      have hGInProof_10 := mvPolynomialLePow_11 w S (μ i) ν θ (fun α ρ l a => hS α ρ l a) hconstInProof
        (fun a => valueImpl (x i) (𝓑.s a)) (hConjInstMax _ hRangeEqBy_36)
      have hvv : ∀ a, z.val (inlIdentity P (.inr i) a) = valueImpl (x i) (𝓑.s a) := fun a => by
        have h := hz.mem (.inr i) _ (hsx i a)
        simp only [Sum.elim_inr] at h
        exact h.2
      have hvalImpl : z.val (hh i) = MvPolynomial.aeval (fun a => valueImpl (x i) (𝓑.s a)) rangeInProof_4 ^ p := by
        simp only [permInProof_12]
        rw [inrEqMvPolynomial hVal hz i (hsx i) rangeInProof_4 p]
        simp_rw [hvv]
      rw [hvalImpl, map_pow]
      rw [map_pow, hpD] at hGInProof_10
      have isIntegralUpdate_3 : θ ^ (D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g)) ≤ θ ^ lamIdentity :=
        pow_le_pow_right₀ hOneLeExp (hg2.trans (hlt g'').le)
      have hρ : ((D₁.factorial ^ 2 : ℕ) : ℝ) / (k' + 1) ≤ ((D₁.factorial ^ 2 : ℕ) : ℝ) / (k + 1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast Nat.succ_le_succ hkk')
      have hν' : ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k' + 1)) ≤ ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k + 1)) :=
        Real.rpow_le_rpow_of_exponent_le hν hρ
      have hMulLeD : 0 ≤ μ i ^ (D₁.factorial ^ 2) := pow_nonneg (hμ i).le _
      have hInjectiveGtZMod : 0 ≤ ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k' + 1)) := Real.rpow_nonneg (by linarith) _
      calc _ ≤ θ ^ (D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g)) * μ i ^ (D₁.factorial ^ 2) *
              ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k' + 1)) := hGInProof_10
        _ ≤ (max 1 (w (N : F)) * max 1 (w (N : F)⁻¹)) * μ i ^ (D₁.factorial ^ 2) *
              ν ^ (((D₁.factorial ^ 2 : ℕ) : ℝ) / (k + 1)) := by
            gcongr
            · exact isIntegralUpdate_3.trans (by simpa [hN] using hNBound_7)
    · exact (hb w μ hw hμ).1 ν hν (hMem_44 w μ ν hΛ hZModIdentity_52 hμ) (hAbsoluteValue_4 w μ hZModIdentity_52 hd) a i
    ·
      have hL1Impl : w (L.factorial : F) = 1 := oneIdentity_190 w hna hlocNoeth hN1
      have hc1 : ∀ β, w (rangeInProof_4.coeff β) ≤ 1 := fun β =>
        hIsIntegralEqBy_3 w L hna hS1 hL1Impl e₀ he₀ D β (by rw [hL]; omega)
      have := inrLePow hVal hz i (hsx i) w hna hconstInProof hc1 (hμ i).le (periodPair i) p
      rwa [hpD] at this
    · have hL1Impl : w (L.factorial : F) = 1 := oneIdentity_190 w hna hlocNoeth hN1
      exact (hb w μ hw hμ).2 hna (fun e' heImpl D' β hD' => hIsIntegralEqBy_3 w L hna hS1 hL1Impl e' heImpl D' β (by rw [hL]; omega))
        periodPair

end Corollaries.Curves
