module
public import P.EffectiveFaltingsCosets.ExplicitCosetBounds.InlInr
public import P.EffectiveFaltingsCosets.ExplicitCosetBounds.ElimEqIsTranscendenceBasis
public import P.EffectiveFaltingsCosets.ExplicitCosetBounds.MvPolynomialIdentity
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CoeffConditionMemSubmodule
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic.V.EffectiveForm ValuationConditionFramesCondition

namespace ValuationConditionFramesCondition

theorem mvPolynomialNeZero {β K : Type} [Field K] [CharZero K] {y : β → K} (hy : AlgebraicIndependent ℚ y)
    {f : MvPolynomial β ℤ} (hf : f ≠ 0) : aeval y f ≠ 0 := by
  intro h
  have h' : aeval y (MvPolynomial.map (algebraMap ℤ ℚ) f) = 0 := by rw [aeval_map_algebraMap]; exact h
  exact hf (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
    ((hy.eq_zero_of_aeval_eq_zero _ h').trans (map_zero _).symm))

theorem isAlgebraicIntermediateField {β K : Type} [Field K] [CharZero K] {y : β → K} {a : K} {n : ℕ}
    (hy : AlgebraicIndependent ℚ y) (h : AlgOfSize n y a) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) a := by
  obtain ⟨H, hH0, -, hz⟩ := h
  have hnot : ¬ AlgebraicIndependent ℚ (fun o : Option β => o.elim a y) := fun hi =>
    mvPolynomialNeZero hi hH0 hz
  rw [hy.option_iff_transcendental, Transcendental, not_not] at hnot
  exact IntermediateField.isAlgebraic_adjoin_iff.2 hnot

theorem toRingHomIdentity {β charZeroInProof_12 E Ω : Type} [Field E] [CharZero E] [Field Ω] [CharZero Ω] [Algebra E Ω] (W : charZeroInProof_12 → Ω)
    (p : charZeroInProof_12 → E) (e : β → charZeroInProof_12) (y : β → Ω) (q : β → E) (hy : ∀ b, y b = W (e b)) (hq : ∀ b, q b = p (e b))
    (hind : AlgebraicIndependent ℚ y) {a : Ω} {n N : ℕ} (hnN : n ≤ N)
    (htrImpl : ∀ h : MvPolynomial charZeroInProof_12 ℤ, Bounded N h → aeval W h ≠ 0 → aeval p h ≠ 0) (ha : AlgOfSize n y a) :
    ∃ P : Polynomial (MvPolynomial β E), P.eval₂ (aeval y).toRingHom a = 0 ∧ aeval q P.leadingCoeff ≠ 0 := by
  obtain ⟨H, hH0, boundedDegree_138, cardFinset⟩ := ha
  set MatrixRootCondition := optionEquivLeft ℤ β H
  refine ⟨MatrixRootCondition.map (MvPolynomial.map (Int.castRingHom E)), (optionEquivLeftEqAeval_4 H a y).trans cardFinset, ?_⟩
  have hinj : Function.Injective (MvPolynomial.map (Int.castRingHom E) : MvPolynomial β ℤ →+* MvPolynomial β E) :=
    MvPolynomial.map_injective _ (Int.cast_injective)
  rw [Polynomial.leadingCoeff_map_of_injective hinj, ← algebraMap_int_eq, aeval_map_algebraMap]
  have hLeadingCoeffNeLeadingCoeffNeZero : MatrixRootCondition.leadingCoeff ≠ 0 := fun h =>
    hH0 ((optionEquivLeft ℤ β).injective ((Polynomial.leadingCoeff_eq_zero.1 h).trans (map_zero _).symm))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hopt, -⟩ := boundedDegree_2 β charZeroInProof_12 n N 0 0
  have hb : Bounded n MatrixRootCondition.leadingCoeff := (hopt H boundedDegree_138).2 _
  have isIntegralAdjoin_72 : Bounded N MatrixRootCondition.leadingCoeff := (boundedDegree_2 β charZeroInProof_12 n N MatrixRootCondition.leadingCoeff 0).1 hnN hb
  obtain ⟨-, -, -, -, -, -, -, -, -, hAevalIdentity_4, -⟩ := boundedDegree_2 β charZeroInProof_12 N N MatrixRootCondition.leadingCoeff MatrixRootCondition.leadingCoeff
  have hWe : W ∘ e = y := funext fun b => (hy b).symm
  have hpe : p ∘ e = q := funext fun b => (hq b).symm
  have h1 := htrImpl (rename e MatrixRootCondition.leadingCoeff) (hAevalIdentity_4 isIntegralAdjoin_72 e) (by
    rw [aeval_rename, hWe]; exact mvPolynomialNeZero hind hLeadingCoeffNeLeadingCoeffNeZero)
  rwa [aeval_rename, hpe] at h1

theorem algOfSizeElim {α β K : Type} [CommRing K] {y₁ : α → K} {y₂ : β → K} {a : K} {n : ℕ}
    (h : AlgOfSize n y₁ a) : AlgOfSize n (Sum.elim y₁ y₂) a := by
  obtain ⟨H, hH0, hb, hz⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, hAevalIdentity_4, -⟩ := boundedDegree_2 (Option α) (Option (α ⊕ β)) n n H H
  refine ⟨rename (Option.map Sum.inl) H, fun h0 => hH0 (rename_injective _ (Option.map_injective Sum.inl_injective)
    (by rw [h0, map_zero])), hAevalIdentity_4 hb _, ?_⟩
  have e : (fun o : Option (α ⊕ β) => o.elim a (Sum.elim y₁ y₂)) ∘ Option.map Sum.inl =
      fun o : Option α => o.elim a y₁ := by
    funext o; cases o <;> rfl
  rw [aeval_rename, e]
  exact hz

theorem aevalIdentity_162 {β L : Type} [Field L] [CharZero L] [Fintype β] [DecidableEq β] (D : Derivation ℚ L L)
    (P : MvPolynomial (Option β) ℤ) (a : L) (y : β → L) (b : β) (hD : ∀ s, D (y s) = if s = b then 1 else 0)
    (hP : aeval (fun o : Option β => o.elim a y) P = 0)
    (h0 : aeval (fun o : Option β => o.elim a y) (pderiv none P) ≠ 0) :
    D a = -aeval (fun o : Option β => o.elim a y) (pderiv (some b) P) /
      aeval (fun o : Option β => o.elim a y) (pderiv none P) := by
  have h := FiniteOfAlgebraicIndependentOreTheory.mvPolynomialIdentity_18 (D.restrictScalars ℤ) (fun o : Option β => o.elim a y) P
  rw [hP, map_zero, Fintype.sum_option] at h
  simp only [Option.elim_none, Option.elim_some, Derivation.restrictScalars_apply, hD, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  rw [eq_div_iff h0]
  linear_combination (-1 : L) * h

end ValuationConditionFramesCondition

theorem hcardElim : ValuationConditionFramesCondition := by
  intro G G' hG arithmeticSubmoduleMatrix_88 hL g γ ι E _ _ _ _ _ _ _ c x hcard
  classical
  obtain ⟨⟨-, -, integralNormalizationInProof, -, quotInProof_4, -, hCompInProof_10, -⟩, -⟩ := arithmeticSubmoduleMatrix_88
  obtain ⟨hlt, -, -, hitImpl, -⟩ := iterateSuccPos G hG
  obtain ⟨m₀, Ω, _, _, _, W', T', hgm, monicInProof_33, hspImpl, hEqInProof_35, heightLeFinrank, htrImpl⟩ :=
    hL g (γ ⊕ ι) E (Sum.elim c x) (by rw [Fintype.card_sum]; omega)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have hCeilLeIdentity : ∀ k ≤ 48, G^[k] (G (m₀ + 1)) ≤ G^[50] m₀ := by
    intro k hk
    have e1 : G^[k] (G (m₀ + 1)) = G^[k + 1] (m₀ + 1) := (Function.iterate_succ_apply G k (m₀ + 1)).symm
    have e2 : G^[k + 1] (G m₀) = G^[k + 2] m₀ := (Function.iterate_succ_apply G (k + 1) m₀).symm
    rw [e1]
    calc G^[k + 1] (m₀ + 1) ≤ G^[k + 1] (G m₀) := hitImpl _ _ _ _ le_rfl (hlt m₀)
      _ = G^[k + 2] m₀ := e2
      _ ≤ G^[50] m₀ := hitImpl _ _ _ _ (by omega) le_rfl
  have hAddEqLeTrans_2 : g ≤ G (m₀ + 1) := le_trans hgm (le_trans (Nat.le_succ m₀) (hlt (m₀ + 1)).le)
  obtain ⟨N, hN⟩ : ∃ N, G^[50] m₀ = N := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, G (m₀ + 1) = m := ⟨_, rfl⟩
  rw [hN] at monicInProof_33 htrImpl hCeilLeIdentity
  rw [hm] at hCeilLeIdentity hAddEqLeTrans_2
  have hmN : ∀ k ≤ 48, G^[k] m ≤ N := hCeilLeIdentity
  have hmm : ∀ k, m ≤ G^[k] m := fun k => hitImpl 0 k m m (Nat.zero_le k) le_rfl
  have hCardIdentity_14 : ∀ b, 2 * b ≤ G b := fun b => le_trans
    (le_trans (by nlinarith) (Nat.pow_le_pow_right (by omega : 0 < b + 2) (by omega : 2 ≤ b + 2))) (hG.2 b)
  have hMulEqLeTrans_15 : 2 * G m ≤ N := le_trans (hCardIdentity_14 (G m)) (hmN 2 (by omega))
  obtain ⟨U, T, hValuationLtOne_3, hInlInr_10, hInlInr_8⟩ := submoduleEqLinearMap (fun j => W' (.inl j)) (fun i => W' (.inr i))
  set v' : U ⊕ T → Ω := Sum.elim (fun u : U => W' (.inl u)) fun t : T => W' (.inr t) with hv'
  let e : U ⊕ T → γ ⊕ ι := Sum.elim (fun u => .inl u) fun t => .inr t
  have hMatrixMembership : ∀ s, v' s = W' (e s) := by rintro (s | s) <;> rfl
  have hdescInProof_2 : AlgebraicIndependent E v' := hValuationLtOne_3.extendScalars E
  have hvU : AlgebraicIndependent ℚ (fun u : U => W' (.inl u)) := hValuationLtOne_3.comp Sum.inl Sum.inl_injective
  have hCardEqCardLeUniv_4 : U.card ≤ Fintype.card γ := Finset.card_le_univ U
  have hcardTImpl : T.card ≤ Fintype.card ι := Finset.card_le_univ T
  have hCardEqBy_84 : T'.card ≤ Fintype.card γ + Fintype.card ι := by
    have := Finset.card_le_univ T'; rwa [Fintype.card_sum] at this
  let B : FieldCharZeroCharZeroQuotData := { K := Ω, τ := T', y := fun t => W' t, indep := hEqInProof_35.1.restrictScalars (algebraMap ℚ E).injective }
  have hAlgOfSizeEqBy_38 : ∀ j, AlgOfSize m (fun u : U => W' (.inl u)) (W' (.inl j)) := by
    intro j
    rw [← hm]
    refine integralNormalizationInProof B (m₀ + 1) (Option U) (fun o => o.elim (W' (.inl j)) fun u : U => W' (.inl u)) ⟨?_, ?_, ?_⟩ ?_
    · show Fintype.card T' ≤ m₀ + 1
      rw [Fintype.card_coe]; omega
    · rw [Fintype.card_option, Fintype.card_coe]; omega
    · rintro (_ | u) <;> exact algOfSize (Nat.le_succ _) (heightLeFinrank _)
    · rw [hvU.option_iff_transcendental, Transcendental, not_not]; exact hInlInr_10 j
  have hAlgOfSizeEqBy_25 : ∀ i, AlgOfSize m v' (W' i) := by
    rintro (j | i)
    · exact algOfSizeElim (hAlgOfSizeEqBy_38 j)
    · rw [← hm]
      refine integralNormalizationInProof B (m₀ + 1) (Option (U ⊕ T)) (fun o => o.elim (W' (.inr i)) v') ⟨?_, ?_, ?_⟩ ?_
      · show Fintype.card T' ≤ m₀ + 1
        rw [Fintype.card_coe]; omega
      · rw [Fintype.card_option, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]; omega
      · rintro (_ | s)
        · exact algOfSize (Nat.le_succ _) (heightLeFinrank _)
        · show AlgOfSize (m₀ + 1) (fun t : T' => W' t) (v' s)
          rw [hMatrixMembership]; exact algOfSize (Nat.le_succ _) (heightLeFinrank _)
      · rw [hValuationLtOne_3.option_iff_transcendental, Transcendental, not_not]; exact hInlInr_8 i
  have hinl : ∀ j, ∃ P : Polynomial (MvPolynomial U E),
      P.eval₂ (aeval fun u : U => W' (.inl u)).toRingHom (W' (.inl j)) = 0 ∧
        aeval (fun u : U => c u) P.leadingCoeff ≠ 0 := fun j =>
    toRingHomIdentity W' (Sum.elim c x) (fun u : U => .inl u) _ _ (fun _ => rfl) (fun _ => rfl) hvU (hmN 0 (by omega))
      htrImpl (hAlgOfSizeEqBy_38 j)
  have hinr : ∀ i, ∃ P : Polynomial (MvPolynomial (U ⊕ T) E),
      P.eval₂ (aeval v').toRingHom (W' (.inr i)) = 0 ∧
        aeval (Sum.elim (fun u : U => c u) fun t : T => x t) P.leadingCoeff ≠ 0 := fun i =>
    toRingHomIdentity W' (Sum.elim c x) e v' _ hMatrixMembership (by rintro (s | s) <;> rfl) hValuationLtOne_3 (hmN 0 (by omega)) htrImpl (hAlgOfSizeEqBy_25 (.inr i))
  obtain ⟨K₀, _, _, mvPolynomialInProof_1018, hCardCoe_2, hadj, hCardCoe, hSpecialisesEqBy⟩ := elimEqIsTranscendenceBasis W' c x U T hdescInProof_2 hspImpl hinl hinr
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap E K₀).injective
  set w : γ ⊕ ι → K₀ := Sum.elim (fun j => algebraMap E K₀ (c j)) mvPolynomialInProof_1018 with hw
  let F := gen W'
  let W : γ ⊕ ι → F := fun i => ⟨W' i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have hWa : ∀ f : MvPolynomial (γ ⊕ ι) ℤ, algebraMap F Ω (aeval W f) = aeval W' f := fun f =>
    (aevalIdentity_43 (algebraMap F Ω) W f).symm
  have hPolynomialGtAlgebraMap : ∀ f : MvPolynomial (γ ⊕ ι) ℤ, aeval W f ≠ 0 → aeval W' f ≠ 0 := fun f hf h0 =>
    hf ((algebraMap F Ω).injective ((hWa f).trans (h0.trans (map_zero _).symm)))
  have hgen : gen W = ⊤ := by
    have hmapImpl : (gen W).map F.val = F := by
      show (IntermediateField.adjoin ℚ (Set.range W)).map F.val = IntermediateField.adjoin ℚ (Set.range W')
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    rw [← IntermediateField.comap_map F.val (gen W), hmapImpl]
    exact eq_top_iff.2 fun y _ => y.2
  set v : U ⊕ T → F := Sum.elim (fun j : U => W (.inl j)) fun t : T => W (.inr t) with hvdef
  have hvv : algebraMap F Ω ∘ v = v' := by funext s; rcases s with s | s <;> rfl
  have hvImpl : AlgebraicIndependent ℚ v :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ F Ω) (by
      have hc : ⇑(IsScalarTower.toAlgHom ℚ F Ω) ∘ v = v' := by
        funext s; rcases s with s | s <;> rfl
      rw [hc]; exact hValuationLtOne_3)
  have hAlgebraicIndependentEqInl_2 : AlgebraicIndependent ℚ (fun u : U => W (.inl u)) := hvImpl.comp Sum.inl Sum.inl_injective
  have hsize : ∀ i, AlgOfSize m v (W i) := fun i =>
    algOfSize_12 (algebraMap F Ω) (algebraMap F Ω).injective (by rw [hvv]; exact hAlgOfSizeEqBy_25 i)
  have hAlgOfSizeIdentity_6 : ∀ j, AlgOfSize m (fun u : U => W (.inl u)) (W (.inl j)) := fun j =>
    algOfSize_12 (algebraMap F Ω) (algebraMap F Ω).injective (hAlgOfSizeEqBy_38 j)
  choose D hD using fun t : T => FiniteOfAlgebraicIndependentOreTheory.existsDerivation_2 (E := ℚ) (C := F) (K := F) hvImpl
    (Sum.elim (fun _ : U => (0 : F)) fun t' : T => if t = t' then 1 else 0)
  choose D₀ hFactorialIdentity using fun t : T => FiniteOfAlgebraicIndependentOreTheory.existsDerivation_2 (E := E) (C := K₀) (K := K₀) hCardCoe.1
    (fun t' : T => if t = t' then (1 : K₀) else 0)
  have hDinl : ∀ t j, D t (W (.inl j)) = 0 := by
    intro t j
    refine FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 (D t) (S := Set.range fun u : U => W (.inl u)) ?_
      (isAlgebraicIntermediateField hAlgebraicIndependentEqInl_2 (hAlgOfSizeIdentity_6 j))
    rintro _ ⟨u, rfl⟩
    exact hD t (.inl u)
  have hspec : Specialises W w := by
    intro f hf
    have h1 : aeval W' (MvPolynomial.map (algebraMap ℤ E) f) = 0 := by
      rw [aeval_map_algebraMap, ← hWa, hf, map_zero]
    have h2 := hCardCoe_2 _ h1
    rwa [aeval_map_algebraMap] at h2
  obtain ⟨z, hZcLeLog_2, hzDImpl⟩ := mvPolynomialIdentity_10 W w hspec
  have hnz : ∀ h : MvPolynomial (γ ⊕ ι) ℤ, Bounded N h → aeval W h ≠ 0 → aeval w h ≠ 0 := fun h hb hW hw0 =>
    htrImpl h hb (hPolynomialGtAlgebraMap h hW) (aevalEqZero_93 c mvPolynomialInProof_1018 x hSpecialisesEqBy h hw0)
  have hzWImpl : ∀ i, W i ∈ z.A ∧ z.val (W i) = w i := by
    intro i
    have := hZcLeLog_2 (X i) 1 (by simp)
    simpa using this
  have hquot : ∀ (a : F) (p q : MvPolynomial (γ ⊕ ι) ℤ), Bounded N p → Bounded N q → aeval W q ≠ 0 →
      aeval W q * a = aeval W p → a ∈ z.A ∧ (a ≠ 0 → z.val a ≠ 0) := by
    intro a p q hp hq hq0Impl hqa
    have ha : a = aeval W p / aeval W q := by rw [eq_div_iff hq0Impl, mul_comm]; exact hqa
    obtain ⟨hmem, hvalImpl⟩ := hZcLeLog_2 p q (hnz q hq hq0Impl)
    refine ⟨by rw [ha]; exact hmem, fun ha0 => ?_⟩
    have hp0 : aeval W p ≠ 0 := fun h0 => ha0 (by rw [ha, h0, zero_div])
    rw [ha, hvalImpl]
    exact div_ne_zero (hnz p hp hp0) (hnz q hq hq0Impl)
  let B' : FieldCharZeroCharZeroQuotData := { K := F, τ := U ⊕ T, y := v, indep := hvImpl }
  have isIntegralAdjoin_72 : ∀ k ≤ 48, ∀ h : MvPolynomial (γ ⊕ ι) ℤ, Bounded (G^[k] m) h → Bounded N h := fun k hk h hb =>
    (boundedDegree_2 _ Unit _ _ h h).1 (hmN k hk) hb
  have hcompat : ∀ t i, D t (W i) ∈ z.A ∧ z.val (D t (W i)) = D₀ t (w i) := by
    intro t i
    obtain ⟨P, hPb, hP, h0⟩ := hCompInProof_10 B' m (W i) (hsize i)
    let condInr : Option (U ⊕ T) → γ ⊕ ι := fun o => o.elim i e
    have hAevalIdentity_4 : ∀ {L : Type} [CommRing L] (Z : γ ⊕ ι → L) (Q : MvPolynomial (Option (U ⊕ T)) ℤ),
        aeval Z (rename condInr Q) = aeval (fun o : Option (U ⊕ T) => o.elim (Z i) fun s => Z (e s)) Q := by
      intro L _ Z Q
      have hc : Z ∘ condInr = fun o : Option (U ⊕ T) => o.elim (Z i) fun s => Z (e s) := by
        funext o; cases o <;> rfl
      rw [aeval_rename, hc]
    have hyv : (fun o : Option (U ⊕ T) => o.elim (W i) v) = fun o => o.elim (W i) fun s => W (e s) := by
      funext o; rcases o with _ | s | s <;> rfl
    have hP' : aeval (fun o : Option (U ⊕ T) => o.elim (W i) fun s => W (e s)) P = 0 := by rw [← hyv]; exact hP
    have h0Impl : aeval (fun o : Option (U ⊕ T) => o.elim (W i) fun s => W (e s)) (pderiv none P) ≠ 0 := by
      rw [← hyv]; exact h0
    have hb2 : ∀ o, Bounded N (rename condInr (pderiv o P)) := by
      intro o
      obtain ⟨-, -, -, -, -, -, -, -, hpd, -⟩ := boundedDegree_2 (Option (U ⊕ T)) (γ ⊕ ι) (G m) (G m) P P
      obtain ⟨hmono, -, -, -, -, -, -, -, -, hHhConj, -⟩ :=
        boundedDegree_2 (Option (U ⊕ T)) (γ ⊕ ι) N N (pderiv o P) (pderiv o P)
      exact hHhConj ((boundedDegree_2 (Option (U ⊕ T)) Unit (2 * G m) N (pderiv o P) 0).1 hMulEqLeTrans_15 (hpd hPb o)) condInr
    have hMulEqLeTrans_2 := aevalIdentity_162 (D t) P (W i) (fun s => W (e s)) (.inr t) (by
      rintro (u | t')
      · show D t (v (.inl u)) = _
        rw [hD t (.inl u)]
        simp
      · refine (hD t (.inr t')).trans ?_
        exact if_congr ⟨fun h => by rw [h], fun h => (Sum.inr_injective h).symm⟩ rfl rfl) hP' h0Impl
    have hB0 : aeval W (rename condInr (pderiv none P)) ≠ 0 := by rw [hAevalIdentity_4]; exact h0Impl
    have hDW : D t (W i) = aeval W (-rename condInr (pderiv (some (.inr t)) P)) / aeval W (rename condInr (pderiv none P)) := by
      rw [hMulEqLeTrans_2, map_neg, hAevalIdentity_4, hAevalIdentity_4]
    obtain ⟨hmem, hvalImpl⟩ := hZcLeLog_2 _ _ (hnz _ (hb2 none) hB0)
    refine ⟨by rw [hDW]; exact hmem, ?_⟩
    have hP0 : aeval (fun o : Option (U ⊕ T) => o.elim (w i) fun s => w (e s)) P = 0 := by
      rw [← hAevalIdentity_4]; exact hspec _ (by rw [hAevalIdentity_4]; exact hP')
    have h00Impl : aeval (fun o : Option (U ⊕ T) => o.elim (w i) fun s => w (e s)) (pderiv none P) ≠ 0 := by
      rw [← hAevalIdentity_4]; exact hnz _ (hb2 none) hB0
    have hK0 := aevalIdentity_162 ((D₀ t).restrictScalars ℚ) P (w i) (fun s => w (e s)) (.inr t) (by
      rintro (u | t')
      · show D₀ t (algebraMap E K₀ (c u)) = _
        rw [Derivation.map_algebraMap]
        simp
      · refine (hFactorialIdentity t t').trans ?_
        exact if_congr ⟨fun h => by rw [h], fun h => (Sum.inr_injective h).symm⟩ rfl rfl) hP0 h00Impl
    rw [hDW, hvalImpl]
    rw [Derivation.restrictScalars_apply] at hK0
    rw [hK0, map_neg, hAevalIdentity_4, hAevalIdentity_4]
  refine ⟨m, F, K₀, inferInstance, inferInstance, inferInstance, inferInstance, W, U, T, mvPolynomialInProof_1018, D, D₀, z, ?_⟩
  refine ⟨hAddEqLeTrans_2, ?_, hgen, hvImpl, hsize, fun t => ⟨hDinl t, fun t' => hD t (.inr t')⟩, ?_, ?_, hadj, hCardCoe, hSpecialisesEqBy,
    fun j => (hzWImpl (.inl j)).2, fun l => (hzWImpl (.inr l)).2, fun t a ha => hzDImpl (D t) ((D₀ t).restrictScalars ℚ)
      (fun i => hcompat t i) a ha, ?_⟩
  · calc G^[30] m ≤ N := hmN 30 (by omega)
      _ ≤ G' g := monicInProof_33
  · intro f hf
    have h1 : aeval W' (MvPolynomial.map (algebraMap ℤ E) f) = 0 := by
      rw [aeval_map_algebraMap, ← hWa, hf, map_zero]
    have h2 := hspImpl _ h1
    rwa [aeval_map_algebraMap] at h2
  · intro h hb hW
    exact htrImpl h (isIntegralAdjoin_72 30 (by omega) h hb) (hPolynomialGtAlgebraMap h hW)
  · intro a ha
    obtain ⟨p, q, hp, hq, hq0Impl, hqa⟩ := quotInProof_4 B' (G^[25] m) (γ ⊕ ι) W a
      ⟨by show Fintype.card (U ⊕ T) ≤ _; rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
          exact le_trans (by omega) (le_trans hAddEqLeTrans_2 (hmm 25)),
        by rw [Fintype.card_sum]; exact le_trans (by omega) (le_trans hAddEqLeTrans_2 (hmm 25)),
        fun l => algOfSize (hmm 25) (hsize l)⟩ ha (by rw [hgen]; exact IntermediateField.mem_top)
    have hPowEqIterateSuccApply_3 : G (G^[25] m) = G^[26] m := (Function.iterate_succ_apply' G 25 m).symm
    rw [hPowEqIterateSuccApply_3] at hp hq
    exact hquot a p q (isIntegralAdjoin_72 26 (by omega) p hp) (isIntegralAdjoin_72 26 (by omega) q hq) hq0Impl hqa

end Corollaries.LogCotangent
