module
public import P.EffectiveFunctionFields.DivisorialForms.AlgebraicIndependentGt2
public import P.EffectiveFunctionFields.DivisorialForms.AlgebraicIndependentGt
public import P.EffectiveFunctionFields.DivisorialForms.AlgOfSizeGt
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SizedThetaPresentations
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Arithmetic.CharZeroOpensCondition Fintype
open scoped Nat

variable {g M : ℕ}
private theorem algOfSize_44 {τ τ' K : Type} [CommRing K] {e : τ' → τ} (he : Function.Injective e) {y : τ → K}
    {x : K} {a b : ℕ} (hab : a ≤ b) (h : AlgOfSize a (fun i => y (e i)) x) : AlgOfSize b y x := by
  classical
  obtain ⟨H, hH0, boundedDegree_138, hHEqSpan⟩ := h
  have hinj : Function.Injective (Option.map e) := Option.map_injective he
  refine ⟨rename (Option.map e) H, ?_, ⟨?_, ?_⟩, ?_⟩
  · exact fun h0 => hH0 (rename_injective _ hinj (h0.trans (map_zero _).symm))
  · exact (totalDegree_rename_le _ H).trans (boundedDegree_138.1.trans hab)
  · rw [support_rename_of_injective hinj,
      Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hinj h]
    simp only [coeff_rename_mapDomain _ hinj]
    exact boundedDegree_138.2.trans (Nat.pow_le_pow_right two_pos hab)
  · rw [aeval_rename]
    have hy : ((fun o : Option τ => o.elim x y) ∘ Option.map e) = fun o => o.elim x fun i => y (e i) := by
      funext o
      cases o <;> rfl
    rw [hy]
    exact hHEqSpan

private theorem algOfSizeInl {τ : Type} (y : τ → SubalgebraOpensCarrier g) (hM : 0 < M) {b : ℕ} (hb : 8 * M ^ 2 ≤ b) :
    AlgOfSize b y (submoduleField_2 g M (.inl none)) := by
  classical
  set k := 8 * M ^ 2 with hk
  have hk0Impl : k ≠ 0 := by positivity
  have oneLeExpExp : expInProof_7 M ^ k = 1 := by
    have h := (Complex.isPrimitiveRoot_exp k hk0Impl).pow_eq_one
    rw [expInProof_7]
    push_cast [hk] at h ⊢
    exact h
  have hNeInProof : (Finsupp.single (none : Option τ) k) ≠ 0 := Finsupp.single_ne_zero.2 hk0Impl
  have hsupp : (X none ^ k - 1 : MvPolynomial (Option τ) ℤ).support = {Finsupp.single none k, 0} := by
    ext m
    simp only [mem_support_iff, coeff_sub, coeff_X_pow, coeff_one, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : Finsupp.single none k = m
    · subst h1
      simp [hNeInProof, hNeInProof.symm]
    · by_cases h2 : (0 : Option τ →₀ ℕ) = m
      · subst h2
        simp [h1]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  refine ⟨X none ^ k - 1, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro h0
    have := congrArg (fun P : MvPolynomial (Option τ) ℤ => P.support) h0
    simp only [hsupp, support_zero] at this
    exact Finset.insert_ne_empty _ _ this
  · refine (totalDegree_sub _ _).trans ?_
    simp only [totalDegree_X_pow, totalDegree_one]
    omega
  · rw [hsupp, Finset.sum_pair hNeInProof]
    calc _ = 2 := by simp [coeff_X_pow, coeff_one, hNeInProof, hNeInProof.symm]
      _ ≤ 2 ^ b := Nat.le_self_pow (by omega) 2
  · simp only [map_sub, map_pow, aeval_X, map_one, Option.elim, submoduleField_2, Sum.elim_inl]
    rw [AlgHom.commutes, ← map_pow, oneLeExpExp, map_one, sub_self]

theorem valueNeZero_178 (h : ExpIdealCondition g M) :
    (∃ f : Frame g M, subalgebraOpens_3 M f ≠ 0) ∧ ∃ E : Fin g → CharZeroDerivationRankGermData g M, subalgebraOpens_4 M E ≠ 0 := by
  obtain ⟨t, ht⟩ := siegelMatrix (g := g)
  obtain ⟨x₀, hMatrixIdentity_238, hMatrixIdentity_237⟩ := matrixIdentity_48 (g := g) ht 1
  obtain ⟨σ, hσ, hστ⟩ := h.2 _ ht
  let ev : subalgebraSubalgebraOpens g M →+* ℂ :=
    (Arithmetic.MatrixConditionSubmonoidSingleData.subalgebraInProof_12.valueImpl x₀).toRingHom.comp (subalgebraSubalgebraOpens g M).val.toRingHom
  have hEvalIdentity_6 : ev (expInProof_16 M σ) ≠ 0 := by
    change Arithmetic.MatrixConditionSubmonoidSingleData.subalgebraInProof_12.valueImpl x₀ (expInProof_16 M σ).1 ≠ 0
    rw [expInProof_16, SubmonoidClass.coe_finsetProd, map_prod]
    rw [expInProof_27] at hστ
    convert hστ using 1
    refine Finset.prod_congr rfl fun s _ => ?_
    change (expInProof_5 M (σ s)).1 x₀ = _
    rw [expEqMatrix, hMatrixIdentity_237, hMatrixIdentity_238, one_mul]
  have key : ∀ {ι : Type} (v : ι → subalgebraSubalgebraOpens g M),
      expInProof_16 M σ ∈ (Ideal.span (Set.range v)).radical → ∃ i, (v i : subalgebraOpens g) ≠ 0 := by
    intro ι v hx
    by_contra hvImpl
    push Not at hvImpl
    have hle : Ideal.span (Set.range v) ≤ RingHom.ker ev :=
      Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; simp [ev, hvImpl i])
    exact hEvalIdentity_6 ((RingHom.ker_isPrime ev).radical_le_iff.2 hle hx)
  exact ⟨key _ (h.1 σ hσ).1, key _ (h.1 σ hσ).2⟩

theorem hgoodValuationCondition : LiftPairCondition_2 := by
  intro G G' hL g M s hgood hs hR
  obtain ⟨hg2, hM, -, -, -, -, -, hTR, -⟩ := hgood
  have hG : ValuationCondition G := hL.1
  obtain ⟨⟨f, hf⟩, ⟨E, hE⟩⟩ := valueNeZero_178 hTR
  obtain ⟨c, hy⟩ := algebraicIndependentGt_6 hM hf hE
  have hMs : M ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
  have hgs : g ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
  have h2s : 2 ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
  have h1 : 1 ≤ G^[1] s := hG.up (i := 0) (by simp only [Function.iterate_zero, id]; omega) (by norm_num)
  have hMg : M ^ g ≤ G^[1] s := hG.derivIdealSheafIterate_pow_le hMs hgs
  have hgg : g * g ≤ G^[1] s := hG.mulLeMax hgs hgs
  have pderivInProof_11 : Fintype.card (CharZeroDerivationRankGermData g M) ≤ G^[2] s := by
    have : Fintype.card (CharZeroDerivationRankGermData g M) = M ^ g * M ^ g := by simp [CharZeroDerivationRankGermData]
    rw [this]
    exact hG.mulLeMax hMg hMg
  have isIntegralInProof_185 : Fintype.card (arithmeticAbelianHeights g) ≤ g * g :=
    (Fintype.card_subtype_le _).trans (by simp)
  have hBI : Fintype.card (arithmeticAbelianHeights_4 g) ≤ G^[2] s := by
    rw [Fintype.card_option]
    exact hG.add_memInProof (isIntegralInProof_185.trans hgg) h1
  have hLinearIndependentGt : Fintype.card (Frame g M) ≤ G^[3] s := by
    rw [Fintype.card_fun]
    exact hG.derivIdealSheafIterate_pow_le pderivInProof_11 hBI
  have hOneLeMul_4 : Fintype.card (Fin g → CharZeroDerivationRankGermData g M) ≤ G^[3] s := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hG.derivIdealSheafIterate_pow_le pderivInProof_11 (hG.up hgs (by norm_num))
  have hCardIdentity_120 : Fintype.card (CharZeroDerivationRankGermData g M) ≤ G^[3] s := hG.up pderivInProof_11 (by norm_num)
  have hτ : Fintype.card (arithmeticAbelianHeights_4 g ⊕ Fin (g + 1)) ≤ G^[3] s := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact hG.add_memInProof hBI (hG.add_memInProof (hG.up hgs (by norm_num)) (hG.up h1 (by norm_num)))
  have hι : Fintype.card (Option (CharZeroDerivationRankGermData g M ⊕ Frame g M ⊕ (Fin g → CharZeroDerivationRankGermData g M)) ⊕
      CharZeroDerivationRankGermData g M) ≤ G^[7] s := by
    simp only [Fintype.card_sum, Fintype.card_option]
    have h4 := hG.add_memInProof hLinearIndependentGt hOneLeMul_4
    have h5 := hG.add_memInProof (hG.up hCardIdentity_120 (by norm_num)) h4
    have h6Impl := hG.add_memInProof h5 (hG.up h1 (by norm_num))
    exact hG.add_memInProof h6Impl (hG.up hCardIdentity_120 (by norm_num))
  have oneLeExpExp : 8 * M ^ 2 ≤ G^[3] s :=
    hG.mulLeMax ((by norm_num : 8 ≤ 1000).trans (hG.powBoundInProof_7 s)) (hG.up (hG.derivIdealSheafIterate_pow_le hMs h2s) (by norm_num))
  have hsG : s ≤ G' s := hL.le (i := 0) (by simp) (by norm_num)
  refine ⟨arithmeticAbelianHeights_4 g ⊕ Fin (g + 1), inferInstance, _, hy, hL.le hτ (by norm_num), hL.le hι (by norm_num), ?_⟩
  rintro ((_ | o) | a)
  · exact algOfSizeInl _ hM (hL.le oneLeExpExp (by norm_num))
  · exact algOfSize_44 Sum.inl_injective hsG (algOfSizeGtInl hR f o)
  · exact algOfSize_44 Function.injective_id hsG (algOfSizeGt_4 hR f c a)

end Arithmetic.AbelianHeights.SizedThetaPresentations
