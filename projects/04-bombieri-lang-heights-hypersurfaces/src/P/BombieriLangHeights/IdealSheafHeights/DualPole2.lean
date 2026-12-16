import P.BombieriLangHeights.IdealSheafHeights.Index
import P.BombieriLangHeights.IdealSheafHeights.DualPole

noncomputable section

namespace Arithmetic.MilnorWood.TupleHeightInequality
open AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.CompleteVarieties.IdealSheafHeights.LiftLiftConditionCondition

theorem algOfSizeLeValuation (dual : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5) (ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3)
    (pole : CompleteVarieties.IdealSheafHeights.CharZeroMvPolynomialCondition_7) {G : ℕ → ℕ} (hG : ValuationCondition G) (bGt : SizeCalculus.ModelCondition G) (hcardToFinset : CharZeroAlgebraicIndependent G)
    (alg : HeightTransferImpl.IsAlgClosedValuationSubringCondition G) (model : CharZeroIntermediateFieldCondition_4.IsAlgClosedValuationSubringCondition_2 G) {g e : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : AlgebraicIndependentAlgOfSize g P T) (hT : HeightBounds.ArithmeticEffectiveFormCondition P T) (he : e ≤ g) {f b : P.K}
    (hb : AlgOfSize g (P.x ∘ T) b) (hbiImpl : b ≠ 0) (O : ValuationSubring P.K) (hO : ∀ q : ℚ, (q : P.K) ∈ O)
    (hfb : f * b ∈ Submodule.span ℚ {a | AlgOfSize g (P.x ∘ T) a ∧ a ∈ O}) (hf : f ≠ 0)
    (hdivImpl : ∀ O₁, IsDivisorialImpl P.n O₁ → (∀ a ∈ O, AlgOfSize g (P.x ∘ T) a → a ∈ O₁) →
      ∃ u, O₁.valuation f ≤ O₁.valuation (P.matrixDet u) ^ e) :
    ∃ u, (∀ l, AlgOfSize (G (G (G^[4] g))) (P.x ∘ T) (u l)) ∧ O.valuation f ≤ O.valuation (P.matrixDet u) ^ e := by
  classical
  set α := algebraMap P.K (AlgebraicClosure P.K) with hα
  set g0Impl := G^[4] g with hg0
  have lv : ∀ i ≤ 4, G^[i] g ≤ g0Impl := fun i hi => powBoundInProof_6 hG g hi
  have hgA : g0Impl ≤ G g0Impl := (hG.valuationStrictBound_2 _).le
  obtain ⟨hn, hM⟩ := dimBound hP
  have hng : g ≤ g0Impl := lv 0 (by norm_num)
  set E₀ := arithmeticInProof_169 P T hP.2.1
  have cardInProof_138 : Fintype.card E₀.τ ≤ G (G g0Impl) := by
    change Fintype.card (Fin P.n) ≤ _
    rw [Fintype.card_fin]
    exact hn.trans (hng.trans (hgA.trans (hG.valuationStrictBound_2 _).le))
  obtain ⟨hSfinImpl, -⟩ := hcardToFinset E₀ (G (G g0Impl)) cardInProof_138
  have hcoord : ∀ c, AlgOfSize g0Impl (P.x ∘ T) (P.x (T c)) ∧ AlgOfSize g0Impl (P.x ∘ T) (P.x (T c))⁻¹ :=
    fun c => ⟨CharZeroIntermediateFieldCondition_4.TagMatrixIccData.algOfSize (algOfSize_23 bGt hP c).1 (lv 1 (by norm_num)),
      CharZeroIntermediateFieldCondition_4.TagMatrixIccData.algOfSize (algOfSize_23 bGt hP c).2 (lv 2 (by norm_num))⟩
  have hSMembership_3 : ∀ c, P.x (T c) ∈ {a : P.K | AlgOfSize (G (G g0Impl)) (P.x ∘ T) a} := fun c =>
    CharZeroIntermediateFieldCondition_4.TagMatrixIccData.algOfSize (hcoord c).1 (hgA.trans (hG.valuationStrictBound_2 _).le)
  have hMvPolynomialNeZero_2 : P.matrixDet (P.x ∘ T) ≠ 0 := by
    rw [matrixDetEqProd hT]
    exact Finset.prod_ne_zero_iff.2 fun c _ => inv_ne_zero (P.x_ne _)
  obtain ⟨u, hPMemS, hu0, hMatrixEqDet⟩ := valuationBound_46 P O hSfinImpl hSMembership_3 hMvPolynomialNeZero_2
  refine ⟨u, hPMemS, ?_⟩
  rw [← map_pow, ← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (pow_ne_zero _ hu0))), ← map_div₀,
    O.valuation_le_one_iff]
  obtain ⟨O', hO'⟩ := CharZeroIntermediateFieldCondition_4.TagMatrixIccData.algebraMapIff_7 O
  rw [← hO']
  have hTB := CharZeroIntermediateFieldCondition_4.TagMatrixIccData.isTranscendenceBasisAlgebraMap hP
  let E : FieldCharZeroCharZeroQuotData := ⟨AlgebraicClosure P.K, Fin P.n, α ∘ P.x ∘ T, hTB.1⟩
  have : IsAlgClosed E.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure P.K))
  have hQ' : ∀ q : ℚ, (q : E.K) ∈ O' := fun q => by
    rw [show (q : E.K) = α q from (map_ratCast _ q).symm, hO']
    exact hO q
  choose D hD using fun l => CharZeroIntermediateFieldCondition_4.TagMatrixIccData.algebraMapIdentity_86
    (CharZeroIntermediateFieldCondition_4.TagMatrixIccData.derivationInProof_17 P u l)
  have hMem_2 : ∀ l z, AlgOfSize (G g0Impl) (α ∘ P.x ∘ T) z → D l z / z ∈ O' := fun l z hz =>
    algebraicClosureAlgebraMapMem alg hTB O O' hO' hO (hn.trans (hng.trans hgA))
      (hM.trans (hng.trans hgA))
      (fun m => CharZeroIntermediateFieldCondition_4.TagMatrixIccData.algOfSize (hP.2.2.1 m) (hng.trans hgA)) _
      (fun a ha => hMatrixEqDet l a ha) (D l) (hD l) z hz
  obtain ⟨ι, hfin, ξ, R, hξ, hAlgOfSizeEqBy, succAboveInProof_3, hAintInProof, hNsmulMemIdentity, hOneLeValIff_2⟩ :=
    model E O' g0Impl hQ' hTB (by change Fintype.card (Fin P.n) ≤ _; rw [Fintype.card_fin]; exact hn.trans hng)
  have := Fintype.ofFinite ι
  have hCardEqHbound : Fintype.card ι = Fintype.card (Fin P.n) := cardIdentity_37 hξ hTB
  let eqv : Fin P.n ≃ ι := (Fintype.equivOfCardEq hCardEqHbound).symm
  obtain ⟨F, hDerivation_2, hLogBound_57⟩ := derivationEqSum_2 dual ext ξ hξ
  have injectiveAlgebraMap_26 : ∀ j, (∀ r ∈ R, IsIntegral R (F j r)) ∧
      ∀ z ∈ (Set.univ : Set E.K), AlgOfSize g0Impl E.y z → IsIntegral R (F j z / z) := fun j =>
    hOneLeValIff_2 (F j) fun k => ⟨if j = k then 1 else 0, by rw [hDerivation_2]; split_ifs <;> simp⟩
  have hAlgOfSize : ∀ (a : P.K) (m : ℕ), m ≤ g0Impl → AlgOfSize m (P.x ∘ T) a → α a ∈ O' → α a ∈ R :=
    fun a m hm ha hmem => hNsmulMemIdentity _ trivial
      ((CharZeroIntermediateFieldCondition_4.TagMatrixIccData.algOfSizeIff_3 _ _ _).2 (CharZeroIntermediateFieldCondition_4.TagMatrixIccData.algOfSize ha hm)) hmem
  let derivationAlgebraicClosure_2 : Fin P.n → Derivation ℚ (AlgebraicClosure P.K) (AlgebraicClosure P.K) := fun k => F (eqv k)
  let algebraicClosureEqv : Fin P.n → AlgebraicClosure P.K := fun k => ξ (eqv k)
  have hDEqRange : ∀ l z, D l z = ∑ k, D l (algebraicClosureEqv k) / algebraicClosureEqv k * derivationAlgebraicClosure_2 k z := fun l z => by
    rw [hLogBound_57 (D l) z]
    exact (Equiv.sum_comp eqv fun j => D l (ξ j) / ξ j * F j z).symm
  set X := matrixInProof_459 (K := AlgebraicClosure P.K) D algebraicClosureEqv with hX
  have hIsIntegralEqBy_5 : X.det ∈ O' := univMembership O' X fun k l => by
    simpa [hX, matrixInProof_459] using hMem_2 l (algebraicClosureEqv k) (hAlgOfSizeEqBy (eqv k))
  set natStarIdentityGt := (matrixInProof_459 derivationAlgebraicClosure_2 (P.x ∘ T)).det with hHcoordEachIdentity
  have hIsIntegralIdentity_31 : IsIntegral R natStarIdentityGt := isIntegralDet_2 R _ fun c j =>
    (injectiveAlgebraMap_26 (eqv j)).2 _ trivial ((CharZeroIntermediateFieldCondition_4.TagMatrixIccData.algOfSizeIff_3 _ _ _).2 (hcoord c).1)
  have hrel : α (P.matrixDet (P.x ∘ T) / P.matrixDet u) = natStarIdentityGt * X.det := by
    rw [← matrixEqAlgebraMap_3 u hu0 D hD, matrixIdentity_437 derivationAlgebraicClosure_2 D algebraicClosureEqv hDEqRange, Matrix.det_mul]
  have hcR : α (f * b) ∈ R := by
    refine Submodule.span_induction (p := fun a _ => α a ∈ R) ?_ ?_ ?_ ?_ hfb
    · exact fun a ha => hAlgOfSize a g hng ha.1 ((hO' _).2 ha.2)
    · simp
    · exact fun _ _ _ _ h₁ h₂ => by rw [map_add]; exact R.add_mem h₁ h₂
    · exact fun q _ _ h => by rw [map_rat_smul]; exact R.smul_mem h q
  have hMatrixDetNeMapNeZero : α (P.matrixDet (P.x ∘ T)) ≠ 0 := (map_ne_zero _).2 hMvPolynomialNeZero_2
  have hb' : α b ≠ 0 := (map_ne_zero _).2 hbiImpl
  set ρ := α (f * b) * α (b * P.matrixDet (P.x ∘ T) ^ e)⁻¹ * natStarIdentityGt ^ e with hρ
  have hAbsurdIdentity : ρ ∈ O' := by
    set DenEqvCondition := b * P.matrixDet (P.x ∘ T) ^ e with hLinearMapEqInfEqRight
    have hMulNeZeroDistinct_6 : DenEqvCondition ≠ 0 := mul_ne_zero hbiImpl (pow_ne_zero _ hMvPolynomialNeZero_2)
    have hPole : natStarIdentityGt ∈ O' := CharZeroIntermediateFieldCondition_4.OverValuationIdentityCondition.xMemO_2 O' R hAintInProof hIsIntegralIdentity_31
    by_cases hψ : DenEqvCondition⁻¹ ∈ O
    · exact O'.mul_mem _ _ (O'.mul_mem _ _ (hAintInProof _ hcR) ((hO' _).2 hψ)) (O'.pow_mem hPole e)
    have hMemOrInvMemIdentity_2 : DenEqvCondition ∈ O := by
      simpa using (O.mem_or_inv_mem DenEqvCondition⁻¹).resolve_left hψ
    have hAlgOfSizeEqBy_6 : AlgOfSize g0Impl (P.x ∘ T) DenEqvCondition := by
      have h := algOfSize_15 hG bGt hP he hb
      rw [← matrixDetEqProd hT] at h
      exact CharZeroIntermediateFieldCondition_4.TagMatrixIccData.algOfSize h (lv 3 (by norm_num))
    have computableInProof_142 : α DenEqvCondition ∈ R := hAlgOfSize DenEqvCondition g0Impl le_rfl hAlgOfSizeEqBy_6 ((hO' _).2 hMemOrInvMemIdentity_2)
    have hAlgOfSizeIdentity_10 : AlgOfSize g0Impl E.y (α DenEqvCondition) := (CharZeroIntermediateFieldCondition_4.TagMatrixIccData.algOfSizeIff_3 _ _ _).2 hAlgOfSizeEqBy_6
    by_cases hint : IsIntegral R ρ
    · exact CharZeroIntermediateFieldCondition_4.OverValuationIdentityCondition.xMemO_2 O' R hAintInProof hint
    exfalso
    have isIntegralInProof_189 : α DenEqvCondition * ρ = α (f * b) * natStarIdentityGt ^ e := by
      have : α DenEqvCondition ≠ 0 := (map_ne_zero _).2 hMulNeZeroDistinct_6
      rw [hρ, map_inv₀]
      field_simp
    have hAlgebraMapIdentity_56 : ∀ x : AlgebraicClosure P.K, IsAlgebraic R x :=
      isAlgebraicInProof_24 hTB R fun c => by
        show α (P.x (T c)) ∈ R ∨ (α (P.x (T c)))⁻¹ ∈ R
        rcases O'.mem_or_inv_mem (α (P.x (T c))) with h | h
        · exact Or.inl (hAlgOfSize _ g0Impl le_rfl (hcoord c).1 h)
        · rw [← map_inv₀] at h ⊢
          exact Or.inr (hAlgOfSize _ g0Impl le_rfl (hcoord c).2 h)
    obtain ⟨O₁, hPoleAlgebraicClosure_2, hPoleAlgebraicClosure_3, hPoleAlgebraicClosure, hF₁⟩ := pole P.K (AlgebraicClosure P.K) ι P.n (P.x ∘ T) R F
      (α DenEqvCondition) ρ (isTranscendenceBasisInProof_7 hP) (intermediateFieldGen P) inferInstance hAlgebraMapIdentity_56 succAboveInProof_3
      (fun j => (injectiveAlgebraMap_26 j).1) computableInProof_142 ((map_ne_zero _).2 hMulNeZeroDistinct_6) (fun j => (injectiveAlgebraMap_26 j).2 _ trivial hAlgOfSizeIdentity_10)
      (isIntegralInProof_189 ▸ (isIntegral_algebraMap (x := (⟨_, hcR⟩ : R))).mul (hIsIntegralIdentity_31.pow e)) hint
    obtain ⟨u', hu'⟩ := hdivImpl _ hPoleAlgebraicClosure_2 fun a ha h => hPoleAlgebraicClosure_3 _ (hAlgOfSize a g hng h ((hO' _).2 ha))
    have hJ0Impl : P.matrixDet u' ^ e ≠ 0 := fun h0 => by
      rw [← map_pow, h0, map_zero, le_zero_iff, Valuation.zero_iff] at hu'
      exact hf hu'
    rw [← map_pow, ← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 hJ0Impl)), ← map_div₀,
      ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap] at hu'
    have hMatrixEqUnivMembership : (matrixInProof_459 derivationAlgebraicClosure_2 u').det ∈ O₁ := univMembership O₁ _ fun a j => hF₁ (eqv j) (u' a)
    have hProdEqMatrixDet : ∏ c, α (P.x (T c)) = (α (P.matrixDet (P.x ∘ T)))⁻¹ := by
      rw [matrixDetEqProd hT, map_prod, ← Finset.prod_inv_distrib]
      simp only [map_inv₀, inv_inv]
    have hMvPolynomialEqCoeff : α (P.matrixDet u') ^ e ≠ 0 := by
      rw [← map_pow]
      exact (map_ne_zero _).2 hJ0Impl
    have key : ρ = α (f / P.matrixDet u' ^ e) * (matrixInProof_459 derivationAlgebraicClosure_2 u').det ^ e := by
      rw [matrixEqAlgebraMap_4 ext hP hT derivationAlgebraicClosure_2 u', ← hHcoordEachIdentity, hρ, hLinearMapEqInfEqRight, ← hα, hProdEqMatrixDet]
      simp only [map_inv₀, map_mul, map_pow, map_div₀, mul_pow, inv_pow]
      field_simp
    exact hPoleAlgebraicClosure (key ▸ O₁.mul_mem _ _ hu' (O₁.pow_mem hMatrixEqUnivMembership e))
  have formallyUnramifiedInProof_5 : α (P.matrixDet u) ≠ 0 := (map_ne_zero _).2 hu0
  have key : α (f / P.matrixDet u ^ e) = ρ * X.det ^ e := by
    rw [hρ, mul_assoc, ← mul_pow, ← hrel]
    simp only [map_inv₀, map_mul, map_pow, map_div₀, div_pow]
    field_simp
  rw [key]
  exact O'.mul_mem _ _ hAbsurdIdentity (O'.pow_mem hIsIntegralEqBy_5 e)

theorem dualPole_2 : LiftHeightTransferCondition_7 := by
  intro dual ext pole G G' hL bGt hcardToFinset alg model s d m N X e hy he hm f hfe differentiableOnEqExp O hO
  have hG := hL.1
  have hs : s ≤ G (G s) := hG.bLePow 2 s
  have h₀ : MvPolynomial.aeval (X.y ∘ Fin.succ) (1 : MvPolynomial (Fin (d + 1)) ℤ) ≠ 0 := by simp
  have hP := X.indexInProof (MvPolynomial.isHomogeneous_one _ _) h₀ (s := G (G s))
    ⟨hy.1.trans hs, fun a => CharZeroIntermediateFieldCondition_4.TagMatrixIccData.algOfSize (hy.2 a) hs⟩
    ⟨by simp, by simpa [MvPolynomial.support_one] using Nat.one_le_two_pow⟩
  have hn : X.n ≤ G' s := hL.le (i := 2) (dimBound hP).1 (by norm_num)
  by_cases hf : f = 0
  · exact ⟨X.τ, ⟨hn, fun i => CharZeroIntermediateFieldCondition_4.TagMatrixIccData.algOfSize (hy.2 _) (hL.le (i := 0) le_rfl (by norm_num))⟩,
      by simp [LocMeasureCondition.Le, hf]⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hfe
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  have : Nonempty (Fin N) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (e i)
  have heiImpl : e i ≠ 0 := fun h0 => by
    have h₁ := hi i₀
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    simp [h₁] at hi₀
  let E : FieldCharZeroCharZeroQuotData := ⟨X.K, Fin X.n, X.τ, X.basis.1⟩
  obtain ⟨u, hu, hle⟩ := algOfSizeLeValuation dual ext pole hG bGt hcardToFinset alg model hP (X.derivationInProof_14 _ h₀) (hm.trans hs)
    (b := (e i)⁻¹) (by simpa only [X.succIdentity_7] using
      CharZeroIntermediateFieldCondition_4.TagMatrixIccData.algOfSize (algOfSize_7 bGt E (he.2 i)) (hG.valuationStrictBound_2 _).le)
    (inv_ne_zero heiImpl) O hO (f := ∑ j, c j • e j) (by
      rw [Finset.sum_mul]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [smul_mul_assoc, ← div_eq_mul_inv]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨?_, ?_⟩)
      · simpa only [X.succIdentity_7] using algOfSizeAeval_2 hG bGt E (he.2 j) (he.2 i)
      · rw [← O.valuation_le_one_iff, map_div₀]
        exact div_le_one_of_le₀ (hi j) zero_le) hf
    (fun O₁ h _ => by simpa only [X.pairIdentity_4, LocMeasureCondition.Le] using differentiableOnEqExp O₁ h)
  refine ⟨u, ⟨hn, fun l => ?_⟩, by simpa only [X.pairIdentity_4, LocMeasureCondition.Le] using hle⟩
  simpa only [X.succIdentity_7] using CharZeroIntermediateFieldCondition_4.TagMatrixIccData.algOfSize (hu l) (hL.le (i := 8) le_rfl (by norm_num))

end Arithmetic.MilnorWood.TupleHeightInequality
