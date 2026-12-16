module
public import P.BombieriLangHeights.IdealSheafHeights.IntermediateFieldGen
public import P.BombieriLangHeights.IdealSheafHeights.Arithmetic
public import P.BombieriLangHeights.IdealSheafHeights.Matrix
public import P.BombieriLangHeights.IdealSheafHeights.IsIntegralDet

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.IdealSheafHeights
open AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl LiftLiftConditionCondition

private theorem powIdentity_245 {L : Type} [Field L] (x y z p d : L) (e : ℕ) (hy : y ≠ 0)
    (hz : z ^ e ≠ 0) : (x * p⁻¹ ^ e)⁻¹ * d ^ e = y / x * (z * p * d) ^ e * (y * z ^ e)⁻¹ := by
  have h₁ : y * y⁻¹ = 1 := mul_inv_cancel₀ hy
  have h₂ : z ^ e * (z ^ e)⁻¹ = 1 := mul_inv_cancel₀ hz
  calc (x * p⁻¹ ^ e)⁻¹ * d ^ e = x⁻¹ * p ^ e * d ^ e * (y * y⁻¹) * (z ^ e * (z ^ e)⁻¹) := by
        rw [h₁, h₂, inv_pow, mul_inv, inv_inv]
        ring
    _ = y / x * (z * p * d) ^ e * (y * z ^ e)⁻¹ := by ring

theorem dualPole : LiftLiftConditionCondition := by
  classical
  intro dual ext pole G G' hL bGt hcardToFinset alg model g P T s nb e t b hP hT he ht hb hb0Impl hdivImpl O hO
  have hG := hL.1
  set α := algebraMap P.K (AlgebraicClosure P.K) with hα
  set g0Impl := G^[4] g with hg0
  have lv : ∀ i ≤ 4, G^[i] g ≤ g0Impl := fun i hi => powBoundInProof_6 hG g hi
  have hgSImpl : G (G g0Impl) ≤ G' g := (powBoundInProof_6 hG g (by norm_num : 6 ≤ 99)).trans (hL.2 g)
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
  obtain ⟨i₀, hi₀⟩ := hb0Impl
  have : Nonempty (Fin nb) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (b i)
  have hbiImpl : b i ≠ 0 := by
    intro h0
    have h₁ := hi i₀
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    exact hi₀ h₁
  refine ⟨u, i, fun l => CharZeroIntermediateFieldCondition_4.TagMatrixIccData.algOfSize (hPMemS l) hgSImpl, hu0, ?_⟩
  have hNeInProof : b i * P.matrixDet u ^ e ≠ 0 := mul_ne_zero hbiImpl (pow_ne_zero _ hu0)
  rw [Valuation.one_le_val_iff _ hNeInProof, O.valuation_le_one_iff]
  obtain ⟨O', hO'⟩ := CharZeroIntermediateFieldCondition_4.TagMatrixIccData.algebraMapIff_7 O
  rw [← hO']
  have hTB := CharZeroIntermediateFieldCondition_4.TagMatrixIccData.isTranscendenceBasisAlgebraMap hP
  let E : FieldCharZeroCharZeroQuotData := ⟨AlgebraicClosure P.K, Fin P.n, α ∘ P.x ∘ T, hTB.1⟩
  have : IsAlgClosed E.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure P.K))
  have hQ' : ∀ q : ℚ, (q : E.K) ∈ O' := fun q => by
    rw [show (q : E.K) = α q from (map_ratCast _ q).symm, hO']
    exact hO.1 q
  choose D hD using fun l => CharZeroIntermediateFieldCondition_4.TagMatrixIccData.algebraMapIdentity_86
    (CharZeroIntermediateFieldCondition_4.TagMatrixIccData.derivationInProof_17 P u l)
  have hMem_2 : ∀ l z, AlgOfSize (G g0Impl) (α ∘ P.x ∘ T) z → D l z / z ∈ O' := fun l z hz =>
    algebraicClosureAlgebraMapMem alg hTB O O' hO' hO.1 (hn.trans (hng.trans hgA))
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
  set ρ := α (b i * P.matrixDet (P.x ∘ T) ^ e)⁻¹ * natStarIdentityGt ^ e with hρ
  have hAbsurdIdentity : ρ ∈ O' := by
    set DenEqvCondition := b i * P.matrixDet (P.x ∘ T) ^ e with hLinearMapEqInfEqRight
    have hMulNeZeroDistinct_6 : DenEqvCondition ≠ 0 := mul_ne_zero hbiImpl (pow_ne_zero _ hMvPolynomialNeZero_2)
    have hPole : natStarIdentityGt ∈ O' := CharZeroIntermediateFieldCondition_4.OverValuationIdentityCondition.xMemO_2 O' R hAintInProof hIsIntegralIdentity_31
    by_cases hψ : DenEqvCondition⁻¹ ∈ O
    · exact O'.mul_mem _ _ ((hO' _).2 hψ) (O'.pow_mem hPole e)
    have hMemOrInvMemIdentity_2 : DenEqvCondition ∈ O := by
      simpa using (O.mem_or_inv_mem DenEqvCondition⁻¹).resolve_left hψ
    have hAlgOfSizeEqBy_6 : AlgOfSize g0Impl (P.x ∘ T) DenEqvCondition := by
      have h := algOfSize_15 hG bGt hP he (hb i)
      rw [← matrixDetEqProd hT] at h
      exact CharZeroIntermediateFieldCondition_4.TagMatrixIccData.algOfSize h (lv 3 (by norm_num))
    have computableInProof_142 : α DenEqvCondition ∈ R := hAlgOfSize DenEqvCondition g0Impl le_rfl hAlgOfSizeEqBy_6 ((hO' _).2 hMemOrInvMemIdentity_2)
    have hAlgOfSizeIdentity_10 : AlgOfSize g0Impl E.y (α DenEqvCondition) :=
      (CharZeroIntermediateFieldCondition_4.TagMatrixIccData.algOfSizeIff_3 _ _ _).2 hAlgOfSizeEqBy_6
    by_cases hint : IsIntegral R ρ
    · exact CharZeroIntermediateFieldCondition_4.OverValuationIdentityCondition.xMemO_2 O' R hAintInProof hint
    exfalso
    have isIntegralInProof_189 : α DenEqvCondition * ρ = natStarIdentityGt ^ e := by
      rw [hρ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hMulNeZeroDistinct_6, map_one, one_mul]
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
      (isIntegralInProof_189 ▸ hIsIntegralIdentity_31.pow e) hint
    have hcont : ArithmeticCondition_2 (O₁.comap α) t := by
      refine ⟨fun q => ?_, fun j => ?_⟩
      · rw [ValuationSubring.mem_comap, map_ratCast]
        exact hPoleAlgebraicClosure_3 _ (by simpa using R.algebraMap_mem q)
      · rw [ValuationSubring.mem_comap]
        exact hPoleAlgebraicClosure_3 _ (hAlgOfSize _ g hng (ht j) ((hO' _).2 (hO.2 j)))
    obtain ⟨u', i', hu'⟩ := hdivImpl _ hPoleAlgebraicClosure_2 hcont
    set a' := b i' * P.matrixDet u' ^ e with ha'
    have hSubtypeDistinct : a' ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hu'
      exact absurd hu' (by simp)
    have hByIdentity_337 : α a'⁻¹ ∈ O₁ := by
      rw [Valuation.one_le_val_iff _ hSubtypeDistinct, ValuationSubring.valuation_le_one_iff,
        ValuationSubring.mem_comap] at hu'
      exact hu'
    have infinitePlaceInProof_41 : α (b i' / b i) ∈ O₁ := by
      refine hPoleAlgebraicClosure_3 _ (hAlgOfSize _ (G (G g)) (lv 2 (by norm_num)) (algOfSizeAeval_2 hG bGt E₀ (hb i') (hb i))
        ((hO' _).2 ?_))
      rw [← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hi i') zero_le
    have hMatrixEqUnivMembership : (matrixInProof_459 derivationAlgebraicClosure_2 u').det ∈ O₁ := univMembership O₁ _ fun a j => hF₁ (eqv j) (u' a)
    have hProdEqMatrixDet : α (P.matrixDet (P.x ∘ T)) = (∏ c, α (P.x (T c)))⁻¹ := by
      rw [matrixDetEqProd hT, map_prod, ← Finset.prod_inv_distrib]
      simp only [map_inv₀]
    have hCastLEEqLeIffValLeVal : α (b i') ≠ 0 := (map_ne_zero _).2 (left_ne_zero_of_mul hSubtypeDistinct)
    have hMvPolynomialEqCoeff : α (P.matrixDet u') ^ e ≠ 0 := by
      rw [← map_pow]
      exact (map_ne_zero _).2 (right_ne_zero_of_mul hSubtypeDistinct)
    have key : ρ = α (b i' / b i) * (matrixInProof_459 derivationAlgebraicClosure_2 u').det ^ e * α a'⁻¹ := by
      rw [matrixEqAlgebraMap_4 ext hP hT derivationAlgebraicClosure_2 u', ← hHcoordEachIdentity, hρ, hLinearMapEqInfEqRight, ha']
      simp only [hα, map_inv₀, map_mul, map_pow, map_div₀] at hProdEqMatrixDet ⊢
      rw [hProdEqMatrixDet]
      exact powIdentity_245 _ _ _ _ _ e hCastLEEqLeIffValLeVal hMvPolynomialEqCoeff
    exact hPoleAlgebraicClosure (key ▸ O₁.mul_mem _ _ (O₁.mul_mem _ _ infinitePlaceInProof_41 (O₁.pow_mem hMatrixEqUnivMembership e)) hByIdentity_337)
  have formallyUnramifiedInProof_5 : α (P.matrixDet u) ≠ 0 := (map_ne_zero _).2 hu0
  have hMatrixDetNeMapNeZero : α (P.matrixDet (P.x ∘ T)) ≠ 0 := (map_ne_zero _).2 hMvPolynomialNeZero_2
  have h₁ : (α (P.matrixDet u))⁻¹ = natStarIdentityGt * X.det / α (P.matrixDet (P.x ∘ T)) := by
    rw [← hrel, map_div₀]
    field_simp
  have key : α (b i * P.matrixDet u ^ e)⁻¹ = ρ * X.det ^ e := by
    rw [hρ, map_inv₀, map_inv₀, map_mul, map_mul, map_pow, map_pow, mul_inv, ← inv_pow, h₁, div_pow,
      mul_pow]
    ring
  rw [key]
  exact O'.mul_mem _ _ hAbsurdIdentity (O'.pow_mem hIsIntegralEqBy_5 e)

end Arithmetic.CompleteVarieties.IdealSheafHeights
