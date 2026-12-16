module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.OrderReductionHypotheses
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CoeffConditionMemSubmodule
public import P.VarietiesOverNumberFields.LogWronskianCovers.UnfoldPoints

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.FramesCondition_2.MvPolynomialDenCondition
open NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm

variable {g r p : ℕ} {γ K : Type} [Fintype γ] [DecidableEq γ] [Field K] [CharZero K] (X : MvPolynomialDenCondition r p γ K)

private theorem sumIdentity_9 {ι : Type} (d : ι → Derivation ℚ K K) (s : Finset ι) (c : ι → K) (x : K) :
    (∑ a ∈ s, c a • d a) x = ∑ a ∈ s, c a * d a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]

private theorem algebraicIndependent_26 {ι : Type} [Fintype ι] [DecidableEq ι] (y : ι → K)
    (d : ι → Derivation ℚ K K) (h : (Matrix.of fun a i => d a (y i)).det ≠ 0) : AlgebraicIndependent ℚ y := by
  set A := Matrix.of fun a i => d a (y i)
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 h
  have hd : ∀ c i, (∑ a, A⁻¹ c a • d a) (y i) = if c = i then 1 else 0 := by
    intro c i
    rw [sumIdentity_9]
    have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul A hu) c) i
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    simpa [A] using h1
  set e := Fintype.equivFin ι
  have hw := Arithmetic.V.PairForm.algebraicIndependent_5 (y ∘ e.symm)
    (fun j => ∑ a, A⁻¹ (e.symm j) a • d a) fun i j => by
      rw [Function.comp_apply, hd]
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg fun h => hij (e.symm.injective h).symm, if_neg hij]
  have := hw.comp e e.injective
  convert this using 1
  funext i
  simp

private theorem matrixGtDet_8 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Q : ι → κ → K) (E : κ → ι → K) :
    (Matrix.of fun t t' => ∑ l, Q t l * E l t').det =
      ∑ φ : ι → κ, (∏ t, Q t (φ t)) * (Matrix.of fun t t' => E (φ t) t').det := by
  calc (Matrix.of fun t t' => ∑ l, Q t l * E l t').det
      = Matrix.detRowAlternating (fun t => ∑ l, Q t l • E l) := by
        show Matrix.detRowAlternating _ = _
        congr 1
        ext t t'
        simp [Finset.sum_apply]
    _ = ∑ φ : ι → κ, Matrix.detRowAlternating (fun t => Q t (φ t) • E (φ t)) :=
        Matrix.detRowAlternating.toMultilinearMap.map_sum _
    _ = _ := by
        refine Finset.sum_congr rfl fun φ _ => ?_
        rw [show Matrix.detRowAlternating (fun t => Q t (φ t) • E (φ t)) =
          Matrix.detRowAlternating.toMultilinearMap (fun t => Q t (φ t) • E (φ t)) from rfl,
          MultilinearMap.map_smul_univ, smul_eq_mul]
        rfl

private theorem isAlgebraicAdjoin_39 (hX : X.OrderReductionHypotheses g) (i : γ ⊕ Fin (r + 1)) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range X.v)) (X.W i) := by
  obtain ⟨H, hH, -, hH0⟩ := hX.size i
  have hn : ¬AlgebraicIndependent ℚ fun o : Option (X.U ⊕ X.T) => o.elim (X.W i) X.v := by
    intro h
    refine hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int ?_)
    rw [map_zero]
    refine algebraicIndependent_iff.1 h _ ?_
    rw [MvPolynomial.aeval_map_algebraMap]
    exact hH0
  rw [hX.indep.option_iff_transcendental] at hn
  by_contra h
  exact hn h

private theorem isTranscendenceBasisInProof_25 (hX : X.OrderReductionHypotheses g) : IsTranscendenceBasis ℚ X.v := by
  refine hX.indep.isTranscendenceBasis_iff_isAlgebraic.2 ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set L := IntermediateField.adjoin ℚ (Set.range X.v)
  have hgen : IntermediateField.adjoin L (Set.range X.W) = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    have hle : gen X.W ≤ (IntermediateField.adjoin L (Set.range X.W)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin L _ hx
    rw [hX.genEqAdjoin] at hle
    exact hle IntermediateField.mem_top
  have hA := IntermediateField.isAlgebraic_adjoin (K := L) (S := Set.range X.W) (by
    rintro _ ⟨i, rfl⟩
    exact (IntermediateField.isAlgebraic_adjoin_iff.2 (X.isAlgebraicAdjoin_39 hX i)).isIntegral)
  rw [hgen] at hA
  exact ⟨fun z => (hA.isAlgebraic ⟨z, trivial⟩).algHom (⊤ : IntermediateField L K).val⟩

private theorem inrIdentity_34 (hX : X.OrderReductionHypotheses g) (t : X.T) (a : X.U ⊕ X.T) :
    X.D t (X.v a) = if Sum.inr t = a then 1 else 0 := by
  cases a with
  | inl j => simp [v, (hX.dual t).1 j]
  | inr t' =>
    have h := (hX.dual t).2 t'
    simp only [submonoidEndRes] at h
    simp [v, h]

theorem derivationEqSum (hX : X.OrderReductionHypotheses g) : ∃ aevalEqPolynomial : Basis (X.U ⊕ X.T) K (Derivation ℚ K K), X.NumberFieldDimCondition aevalEqPolynomial := by
  classical
  have hT := X.isTranscendenceBasisInProof_25 hX
  obtain ⟨b, hb⟩ := FiniteOfAlgebraicIndependentOreTheory.matrixIdentity_42 (E := ℚ) (C := K) (K := K) hT
  refine ⟨b, fun j a => ?_, fun t => ?_⟩
  · rw [hb]
    by_cases h : a = .inl j
    · subst h; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg (Ne.symm h), if_neg h]
  · have hzeroImpl : X.D t - b (.inr t) = 0 := by
      ext x
      rw [Derivation.zero_apply]
      refine FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 (E := ℚ) (C := K) (K := K) _ ?_
        (hT.isAlgebraic_field.isAlgebraic x)
      rintro _ ⟨a, rfl⟩
      rw [Derivation.sub_apply, hb, X.inrIdentity_34 hX]
      split_ifs <;> simp_all
    exact (sub_eq_zero.1 hzeroImpl).symm

private theorem inrIdentityEq (hX : X.OrderReductionHypotheses g) {aevalEqPolynomial : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (hderImpl : X.NumberFieldDimCondition aevalEqPolynomial)
    (c a : X.U ⊕ X.T) : aevalEqPolynomial c (X.v a) = if a = c then 1 else 0 := by
  cases c with
  | inl j =>
    have h := hderImpl.1 j a
    split_ifs at h ⊢ <;> simp_all
  | inr t =>
    rw [hderImpl.2 t, X.inrIdentity_34 hX]
    split_ifs <;> simp_all

private theorem arithmeticEqMatrix (hX : X.OrderReductionHypotheses g) {aevalEqPolynomial : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)}
    (hderImpl : X.NumberFieldDimCondition aevalEqPolynomial) (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) :
    Arithmetic.V.matrixDet_2 (fun a => aevalEqPolynomial a) (X.fieldIdentity b ε φ) * ∏ j : X.U, X.W (.inl j) =
      (Matrix.of fun t t' : X.T => X.D t' (X.sizeZMod b ε (φ t)) / X.sizeZMod b ε (φ t)).det := by
  have hW : ∀ j : X.U, X.W (.inl j) ≠ 0 := fun j => hX.indep.ne_zero (.inl j)
  unfold Arithmetic.V.matrixDet_2
  set M := Matrix.of fun a i => aevalEqPolynomial a (X.fieldIdentity b ε φ i) / X.fieldIdentity b ε φ i
  have h21 : M.toBlocks₂₁ = 0 := by
    ext t j
    simp [M, Matrix.toBlocks₂₁, fieldIdentity, hderImpl.2 t, (hX.dual t).1 j]
  have h11Impl : M.toBlocks₁₁ = Matrix.diagonal fun j : X.U => (X.W (.inl j))⁻¹ := by
    ext j j'
    have h := X.inrIdentityEq hX hderImpl (.inl j) (.inl j')
    change aevalEqPolynomial (.inl j) (X.W (.inl j')) = _ at h
    simp only [M, Matrix.toBlocks₁₁, Matrix.of_apply, fieldIdentity, Sum.elim_inl, Matrix.diagonal_apply, h]
    by_cases hj : j = j'
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  have memComplSingletonIff_2 : M.toBlocks₂₂ =
      Matrix.transpose (Matrix.of fun t t' : X.T => X.D t' (X.sizeZMod b ε (φ t)) / X.sizeZMod b ε (φ t)) := by
    ext t t'
    simp [M, Matrix.toBlocks₂₂, fieldIdentity, hderImpl.2 t]
  rw [← Matrix.fromBlocks_toBlocks M, h21, Matrix.det_fromBlocks_zero₂₁, h11Impl, memComplSingletonIff_2, Matrix.det_diagonal,
    Matrix.det_transpose, mul_comm, ← mul_assoc, ← Finset.prod_mul_distrib]
  simp [fun j => mul_inv_cancel₀ (hW j)]

private theorem valuationEqCoeff (hX : X.OrderReductionHypotheses g) (b : Fin (r + 1)) (hb : X.submonoidEndRes b ≠ 0) (ε : Fin (r + 1) → Bool)
    (i : Fin p) (t' : X.T) :
    X.valuationInProof_2 i t' = ∑ l, (X.coeff b i l * X.expBound b ε l) * (X.D t' (X.sizeZMod b ε l) / X.sizeZMod b ε l) := by
  rw [((hX.chartImpl b hb).2 i t'), mvPolynomialDomain]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hr : X.submonoidEndRes l / X.submonoidEndRes b = X.matrixIdentity_3 b l := rfl
  have hDl : X.D t' (X.sizeZMod b ε l) = X.D t' (X.matrixIdentity_3 b l) := by
    unfold sizeZMod
    split_ifs
    · rw [map_add, Derivation.map_one_eq_zero, zero_add]
    · rfl
  rw [hr, show aeval (Sum.elim (fun j => X.W (.inl j)) fun j => X.submonoidEndRes j / X.submonoidEndRes b) (X.q i b l) = X.coeff b i l from rfl]
  by_cases hl : l ∈ X.Λ b
  · have hMulEqAlgebraMap : X.sizeZMod b ε l = X.matrixIdentity_3 b l := by simp [sizeZMod, hl]
    simp only [expBound, if_pos hl, hMulEqAlgebraMap, mul_one]
  · simp only [expBound, if_neg hl]
    rcases eq_or_ne (X.sizeZMod b ε l) 0 with h0 | h0
    · have : X.D t' (X.matrixIdentity_3 b l) = 0 := by rw [← hDl, h0, map_zero]
      rw [this, h0]; simp
    · rw [mul_assoc, mul_div_cancel₀ _ h0, hDl]

theorem coeffGtFieldIdentity (hX : X.OrderReductionHypotheses g) {aevalEqPolynomial : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (hderImpl : X.NumberFieldDimCondition aevalEqPolynomial)
    (b : Fin (r + 1)) (hb : X.submonoidEndRes b ≠ 0) (ε : Fin (r + 1) → Bool) (s : Option X.T) :
    X.f s = ∑ φ : X.T → Fin (r + 1), (∏ t, X.coeff b (X.J s t) (φ t) * X.expBound b ε (φ t)) *
      (∏ j : X.U, X.W (.inl j)) * Arithmetic.V.matrixDet_2 (fun a => aevalEqPolynomial a) (X.fieldIdentity b ε φ) := by
  have hf : X.f s = (Matrix.of fun t t' : X.T => ∑ l, (X.coeff b (X.J s t) l * X.expBound b ε l) *
      (X.D t' (X.sizeZMod b ε l) / X.sizeZMod b ε l)).det := by
    simp only [f, X.valuationEqCoeff hX b hb ε]
  rw [hf, matrixGtDet_8 (fun t l => X.coeff b (X.J s t) l * X.expBound b ε l)
    (fun l (t' : X.T) => X.D t' (X.sizeZMod b ε l) / X.sizeZMod b ε l)]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [mul_assoc, mul_comm (∏ j : X.U, X.W (.inl j)), X.arithmeticEqMatrix hX hderImpl b ε φ]

theorem matrixDetEqArithmetic (hX : X.OrderReductionHypotheses g) (aevalEqPolynomial : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) (b : Fin (r + 1))
    (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) :
    (X.evalEqZero hX aevalEqPolynomial).matrixDet (X.botTop hX aevalEqPolynomial b ε φ) = Arithmetic.V.matrixDet_2 (fun a => aevalEqPolynomial a) (X.fieldIdentity b ε φ) := by
  set e := Fintype.equivFin (X.U ⊕ X.T)
  set M := Matrix.of fun a i => aevalEqPolynomial a (X.fieldIdentity b ε φ i) / X.fieldIdentity b ε φ i
  change (Matrix.of fun i j => (aevalEqPolynomial.reindex e) j (X.fieldIdentity b ε φ (e.symm i)) / X.fieldIdentity b ε φ (e.symm i)).det = M.det
  refine Eq.trans ?_ ((Matrix.det_submatrix_equiv_self e.symm M.transpose).trans (Matrix.det_transpose M))
  congr 1
  ext i j
  simp [M, Basis.reindex_apply]

private theorem indexIdentity_4 (hX : X.OrderReductionHypotheses g) (a : X.U ⊕ X.T) : X.imLmEqReLm (X.index a) = X.v a := by
  have hva : X.W (Sum.map Subtype.val Subtype.val a) = X.v a := by cases a <;> rfl
  have hNeInProof : X.v a ≠ 0 := hX.indep.ne_zero a
  simp [imLmEqReLm, index, GPointConditionCondition.cardInProof_20, GPointConditionCondition.corollariesLogCotangent_2, hva, hNeInProof]

theorem derivationInProof_14 (hX : X.OrderReductionHypotheses g) {aevalEqPolynomial : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (hderImpl : X.NumberFieldDimCondition aevalEqPolynomial) :
    HeightBounds.ArithmeticEffectiveFormCondition (X.evalEqZero hX aevalEqPolynomial) (X.cardInProof_19 hX aevalEqPolynomial) := by
  set e := Fintype.equivFin (X.U ⊕ X.T)
  have key : ∀ i j : Fin (Fintype.card (X.U ⊕ X.T)),
      (aevalEqPolynomial.reindex e) j (X.imLmEqReLm (X.index (e.symm i))) = if i = j then 1 else 0 := by
    intro i j
    rw [Basis.reindex_apply, X.indexIdentity_4 hX, X.inrIdentityEq hX hderImpl]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg fun h => hij (e.symm.injective h), if_neg hij]
  exact key

theorem algebraicIndependentGt_4 (hX : X.OrderReductionHypotheses g) :
    AlgebraicIndependent ℚ (Sum.elim (fun j : X.U => X.W (.inl j)) fun s : X.T => X.f (some s) / X.f none) := by
  obtain ⟨aevalEqPolynomial, hderImpl⟩ := X.derivationEqSum hX
  refine algebraicIndependent_26 _ (fun a => aevalEqPolynomial a) ?_
  set N := Matrix.of fun a i => aevalEqPolynomial a (Sum.elim (fun j : X.U => X.W (.inl j))
    (fun s : X.T => X.f (some s) / X.f none) i)
  have h21 : N.toBlocks₂₁ = 0 := by
    ext t j
    simp [N, Matrix.toBlocks₂₁, hderImpl.2 t, (hX.dual t).1 j]
  have h11Impl : N.toBlocks₁₁ = 1 := by
    ext j j'
    have h := X.inrIdentityEq hX hderImpl (.inl j) (.inl j')
    change aevalEqPolynomial (.inl j) (X.W (.inl j')) = _ at h
    simp only [N, Matrix.toBlocks₁₁, Matrix.of_apply, Sum.elim_inl, h, Matrix.one_apply]
    by_cases hj : j = j'
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  have memComplSingletonIff_2 : N.toBlocks₂₂ = Matrix.transpose (Matrix.of fun s t : X.T => X.D t (X.f (some s) / X.f none)) := by
    ext t s
    simp [N, Matrix.toBlocks₂₂, hderImpl.2 t]
  rw [← Matrix.fromBlocks_toBlocks N, h21, Matrix.det_fromBlocks_zero₂₁, h11Impl, memComplSingletonIff_2, Matrix.det_one, one_mul,
    Matrix.det_transpose]
  exact hX.jacobian

end Corollaries.LogCotangent.FramesCondition_2.MvPolynomialDenCondition
