module

public import P.BombieriLangHeights.GeneralTypeModels.ArithmeticConditionCondition

@[expose] public section

noncomputable section

namespace Arithmetic.V.SchemeSetting

open MvPolynomial Arithmetic.V.EffectiveForm

private lemma aevalGtElim {K : Type} [Field K] [CharZero K] {a : ℕ} (y : Fin a → K)
    (P : MvPolynomial (Fin a) ℤ) : aeval y P ∈ gen y := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp =>
    simpa using mul_mem hp (IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩)

private lemma aevalDistinct_15 {K : Type} [Field K] [CharZero K] {a : ℕ} (y : Fin a → K) {c : K}
    (hc : c ∈ gen y) :
    ∃ P D : MvPolynomial (Fin a) ℤ, aeval y D ≠ 0 ∧ aeval y P = aeval y D * c := by
  change c ∈ IntermediateField.adjoin ℚ (Set.range y) at hc
  induction hc using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨X i, 1, by simp, by simp⟩
  | algebraMap q =>
    have hd : ((q.den : ℤ) : K) ≠ 0 := by exact_mod_cast q.den_nz
    refine ⟨C q.num, C (q.den : ℤ), by simp, ?_⟩
    rw [aeval_C, aeval_C, algebraMap_int_eq, eq_intCast, eq_intCast, eq_ratCast, Rat.cast_def]
    push_cast at hd ⊢
    field_simp
  | add x z hx hz ihx ihz =>
    obtain ⟨P₁, D₁, h₁, e₁⟩ := ihx
    obtain ⟨P₂, D₂, h₂, e₂⟩ := ihz
    refine ⟨P₁ * D₂ + P₂ * D₁, D₁ * D₂, by simp [h₁, h₂], ?_⟩
    simp only [map_add, map_mul, e₁, e₂]
    ring
  | inv x hx ih =>
    obtain ⟨P, D, h, e⟩ := ih
    by_cases hx0 : x = 0
    · exact ⟨0, 1, by simp, by simp [hx0]⟩
    · refine ⟨D, P, ?_, ?_⟩
      · rw [e]
        exact mul_ne_zero h hx0
      · rw [e]
        field_simp
  | mul x z hx hz ihx ihz =>
    obtain ⟨P₁, D₁, h₁, e₁⟩ := ihx
    obtain ⟨P₂, D₂, h₂, e₂⟩ := ihz
    refine ⟨P₁ * P₂, D₁ * D₂, by simp [h₁, h₂], ?_⟩
    simp only [map_mul, e₁, e₂]
    ring

private lemma aevalDistinct_10 {K : Type} [Field K] [CharZero K] {a N : ℕ} (y : Fin a → K)
    (p : MvPolynomial (Fin N) (gen y)) :
    ∃ (D : MvPolynomial (Fin a) ℤ) (G : MvPolynomial (Fin N) (MvPolynomial (Fin a) ℤ)),
      aeval y D ≠ 0 ∧
        map (aeval y).toRingHom G = C (aeval y D) * map (algebraMap (gen y) K) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial u c =>
    obtain ⟨P, D, hD, e⟩ := aevalDistinct_15 y c.2
    refine ⟨D, monomial u P, hD, ?_⟩
    rw [map_monomial, map_monomial, C_mul_monomial]
    exact congrArg _ e
  | add p q hp hq =>
    obtain ⟨D₁, G₁, h₁, e₁⟩ := hp
    obtain ⟨D₂, G₂, h₂, e₂⟩ := hq
    refine ⟨D₁ * D₂, C D₂ * G₁ + C D₁ * G₂, by simp [h₁, h₂], ?_⟩
    simp only [map_add, map_mul, map_C, e₁, e₂]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring

private lemma pderivEqEval_3 {R V ι : Type} [CommRing R] [Fintype ι]
    (f : R →+* MvPolynomial V ℤ) (ξ : ι → MvPolynomial V ℤ) (z : V)
    (hz : ∀ r, pderiv z (f r) = 0) (p : MvPolynomial ι R) :
    pderiv z (eval₂Hom f ξ p) = ∑ j, eval₂Hom f ξ (pderiv j p) * pderiv z (ξ j) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r => simp [hz]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have h1 : ∀ i, pderiv i (p * X j) =
        p * Pi.single (M := fun _ => MvPolynomial ι R) i 1 j + X j * pderiv i p := by
      intro i
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul]
    simp only [h1, map_mul, map_add, eval₂Hom_X', Derivation.leibniz, smul_eq_mul, hp, add_mul,
      Finset.sum_add_distrib, Pi.single_apply, apply_ite (eval₂Hom f ξ), map_zero,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, Finset.mul_sum]
    ring_nf

private lemma valueEqZero_937 {α β : Type} (z : β) (r : MvPolynomial α ℤ) :
    pderiv (Sum.inr z) (rename (Sum.inl : α → α ⊕ β) r) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  have := vars_rename Sum.inl r h
  simp at this

theorem aevalDistinctMvPolynomial : CharZeroGenCondition_3 := by
  classical
  intro K _ _ a n N y x htop g e hg hΔ
  choose D G hD hG using fun i => aevalDistinct_10 y (g i)
  set φ : MvPolynomial (Fin a) ℤ →+* K := (aeval y).toRingHom with hφ
  set ψ : (gen y) →+* K := algebraMap (gen y) K with hψ
  set Dc : MvPolynomial (Fin a) ℤ := ∏ i, D i with hDrestrict
  have hXInProof_22 : φ Dc ≠ 0 := by
    rw [hDrestrict, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hD i
  set Gc : Fin (N - n) → MvPolynomial (Fin N) (MvPolynomial (Fin a) ℤ) :=
    fun k => C (∏ j ∈ Finset.univ.erase k, D j) * G k with univErase_23
  have hCoeffMemSubring : ∀ k, map φ (Gc k) = C (φ Dc) * map ψ (g k) := by
    intro k
    simp only [univErase_23, map_mul, map_C]
    rw [hG k, ← mul_assoc, ← C_mul]
    congr 2
    rw [hDrestrict, ← Finset.prod_erase_mul _ _ (Finset.mem_univ k), map_mul]
    rfl
  set ev : MvPolynomial (Fin N) (MvPolynomial (Fin a) ℤ) →+* K := eval₂Hom φ x with mvPolynomialEval_51
  have logHeightLeFinrank : ∀ q, ev q = eval x (map φ q) := fun q => (eval_map _ _ _).symm
  have hFilterGtMvPolynomial : ∀ q : MvPolynomial (Fin N) (gen y), aeval x q = eval x (map ψ q) := by
    intro q
    rw [aeval_def, eval_map]
  have hentry : ∀ k l, ev (pderiv (e l) (Gc k)) = φ Dc * aeval x (pderiv (e l) (g k)) := by
    intro k l
    rw [logHeightLeFinrank, ← pderiv_map, hCoeffMemSubring, pderiv_C_mul, pderiv_map, map_mul, eval_C, hFilterGtMvPolynomial]
  have hvalImpl : ∀ k, ev (Gc k) = 0 := by
    intro k
    rw [logHeightLeFinrank, hCoeffMemSubring, map_mul, eval_C, ← hFilterGtMvPolynomial, hg k, mul_zero]
  set matrixPderiv_2 := (Matrix.of fun k l => pderiv (e l) (Gc k)).det with hMvPolynomialAlgebraMap
  set δ := ev matrixPderiv_2 with hAddIdentity_8
  have hδ : δ = φ Dc ^ (N - n) * aeval x (Matrix.of fun i j => pderiv (e j) (g i)).det := by
    rw [hAddIdentity_8, hMvPolynomialAlgebraMap, RingHom.map_det, AlgHom.map_det]
    have : ev.mapMatrix (Matrix.of fun k l => pderiv (e l) (Gc k)) =
        φ Dc • (aeval x).mapMatrix (Matrix.of fun i j => pderiv (e j) (g i)) := by
      ext k l
      simp [hentry]
    rw [this, Matrix.det_smul, Fintype.card_fin]
  have hValueNonneg : δ ≠ 0 := by
    rw [hδ]
    exact mul_ne_zero (pow_ne_zero _ hXInProof_22) hΔ
  set zeroLocusGt : Fin N → ℤ := fun j => if x j = 0 then 1 else 0 with hcz
  set x' : Fin N → K := fun j => x j + zeroLocusGt j with truncateInProof_7
  have hMulNeZeroDistinct : ∀ j, x' j ≠ 0 := by
    intro j
    by_cases h : x j = 0 <;> simp [truncateInProof_7, hcz, h]
  have hcard : Fintype.card {j : Fin N // j ∉ Set.range e} ≤ n := by
    have hinj : Function.Injective
        (Sum.elim (fun j : {j : Fin N // j ∉ Set.range e} => j.1) e) :=
      Function.Injective.sumElim Subtype.val_injective e.injective
        (fun j l h => j.2 ⟨l, h.symm⟩)
    have := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this
    omega
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (hcard.trans (Fintype.card_fin n).symm.le)
  set ξ : Fin N → Fin n ⊕ Fin (N - n + 1) := fun j =>
    if h : j ∈ Set.range e then Sum.inr (Fin.succ (Classical.choose h)) else Sum.inl (ι ⟨j, h⟩)
    with intermediateFieldMemAdjoinSimple_2
  have hInlIdentity_6 : ∀ l, ξ (e l) = Sum.inr l.succ := by
    intro l
    have h : e l ∈ Set.range e := ⟨l, rfl⟩
    simp only [intermediateFieldMemAdjoinSimple_2, h, ↓reduceDIte, Sum.inr.injEq, Fin.succ_inj]
    exact e.injective (Classical.choose_spec h)
  have hξ : ∀ j l, ξ j = Sum.inr l.succ → j = e l := by
    intro j l hj
    by_cases h : j ∈ Set.range e
    · simp only [intermediateFieldMemAdjoinSimple_2, h, ↓reduceDIte, Sum.inr.injEq, Fin.succ_inj] at hj
      rw [← hj]
      exact (Classical.choose_spec h).symm
    · simp only [intermediateFieldMemAdjoinSimple_2, h, ↓reduceDIte, reduceCtorEq] at hj
  have hValueNeZero_17 : ∀ j, ξ j ≠ Sum.inr 0 := by
    intro j
    by_cases h : j ∈ Set.range e
    · simp only [intermediateFieldMemAdjoinSimple_2, h, ↓reduceDIte, ne_eq, Sum.inr.injEq]
      exact Fin.succ_ne_zero _
    · simp only [intermediateFieldMemAdjoinSimple_2, h, ↓reduceDIte, ne_eq, reduceCtorEq, not_false_eq_true]
  set u : Fin n → K := Function.extend (fun j : {j : Fin N // j ∉ Set.range e} => ι j)
    (fun j => x' j.1) (fun _ => 1) with hudef
  set X'' : Fin n ⊕ Fin (N - n + 1) → K :=
    Sum.elim u (Fin.cons δ⁻¹ (fun l => x' (e l)) : Fin (N - n + 1) → K) with elimCons
  have hRepEqPoint : ∀ j, X'' (ξ j) = x' j := by
    intro j
    by_cases h : j ∈ Set.range e
    · obtain ⟨l, rfl⟩ := h
      rw [hInlIdentity_6]
      simp [elimCons]
    · simp only [intermediateFieldMemAdjoinSimple_2, h, ↓reduceDIte, elimCons, Sum.elim_inl, hudef]
      exact ι.injective.extend_apply _ _ ⟨j, h⟩
  set Ψ : MvPolynomial (Fin N) (MvPolynomial (Fin a) ℤ) →+*
      MvPolynomial (Fin a ⊕ Fin n ⊕ Fin (N - n + 1)) ℤ :=
    eval₂Hom (rename Sum.inl).toRingHom (fun j => X (Sum.inr (ξ j)) - C (zeroLocusGt j)) with idxCen
  set v : Fin a ⊕ Fin n ⊕ Fin (N - n + 1) → K := Sum.elim y X'' with hvdef
  have hResolveLeftIdentity : ∀ q, aeval v (Ψ q) = ev q := by
    intro q
    have : (aeval v).toRingHom.comp Ψ = ev := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [idxCen, mvPolynomialEval_51, hφ, aeval_rename, hvdef]
      · intro j
        simp [idxCen, mvPolynomialEval_51, hvdef, hRepEqPoint, truncateInProof_7]
    exact RingHom.congr_fun this q
  have hIcoIdentity_3 : ∀ (z : Fin (N - n + 1)) q, pderiv (Sum.inr (Sum.inr z)) (Ψ q) =
      ∑ j, Ψ (pderiv j q) * (if ξ j = Sum.inr z then 1 else 0) := by
    intro z q
    rw [idxCen, pderivEqEval_3 _ _ _ (fun r => valueEqZero_937 _ r)]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp [pderiv_X, Pi.single_apply]
  have hPderivIdentity_9 : ∀ q, pderiv (Sum.inr (Sum.inr 0)) (Ψ q) = 0 := by
    intro q
    rw [hIcoIdentity_3]
    simp [hValueNeZero_17]
  have hPderivIdentity_11 : ∀ l q, pderiv (Sum.inr (Sum.inr l.succ)) (Ψ q) = Ψ (pderiv (e l) q) := by
    intro l q
    rw [hIcoIdentity_3, Finset.sum_eq_single (e l)]
    · simp [hInlIdentity_6]
    · intro j _ hj
      have hNeInProof : ¬ ξ j = Sum.inr l.succ := fun h => hj (hξ j l h)
      simp [hNeInProof]
    · simp
  set ρ : Fin (N - n + 1) → MvPolynomial (Fin a ⊕ Fin n ⊕ Fin (N - n + 1)) ℤ :=
    Fin.cons (X (Sum.inr (Sum.inr 0)) * Ψ matrixPderiv_2 - 1) (fun k => Ψ (Gc k)) with hMaxSqrtEqMax
  have hvw : v (Sum.inr (Sum.inr 0)) = δ⁻¹ := by simp [hvdef, elimCons]
  have oneLeExpExp : ∀ i, aeval v (ρ i) = 0 := by
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [hMaxSqrtEqMax, Fin.cons_zero, map_sub, map_mul, aeval_X, map_one, hResolveLeftIdentity, hvw]
      rw [← hAddIdentity_8, inv_mul_cancel₀ hValueNonneg, sub_self]
    · simp only [hMaxSqrtEqMax, Fin.cons_succ, hResolveLeftIdentity, hvalImpl]
  set M := Matrix.of fun i j : Fin (N - n + 1) => pderiv (Sum.inr (Sum.inr j)) (ρ i) with hM
  have hdetImpl : aeval v M.det = δ * δ := by
    rw [AlgHom.map_det, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hcol : ∀ k : Fin (N - n), (aeval v).mapMatrix M k.succ 0 = 0 := by
      intro k
      simp [hM, hMaxSqrtEqMax, hPderivIdentity_9]
    have h00Impl : (aeval v).mapMatrix M 0 0 = δ := by
      simp [hM, hMaxSqrtEqMax, Derivation.leibniz, hPderivIdentity_9, hResolveLeftIdentity, hAddIdentity_8]
    have hMatrixGt : (((aeval v).mapMatrix M).submatrix (Fin.succAbove 0) Fin.succ).det = δ := by
      rw [hAddIdentity_8, hMvPolynomialAlgebraMap, RingHom.map_det]
      congr 1
      ext k l
      simp [hM, hMaxSqrtEqMax, hPderivIdentity_11, hResolveLeftIdentity]
    simp only [hcol, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, h00Impl, hMatrixGt,
      Fin.val_zero, pow_zero, one_mul]
  have hunit : aeval v (X (Sum.inr (Sum.inr 0)) * X (Sum.inr (Sum.inr 0)) * M.det) = 1 := by
    rw [map_mul, hdetImpl, map_mul, aeval_X, hvw]
    field_simp
  have htop' : gen (Sum.elim y X'') = ⊤ := by
    rw [eq_top_iff, ← htop]
    apply IntermediateField.adjoin_le_iff.2
    rintro _ ⟨i, rfl⟩
    rcases i with i | j
    · exact IntermediateField.subset_adjoin ℚ _ ⟨Sum.inl i, rfl⟩
    · have h1 : X'' (ξ j) ∈ gen (Sum.elim y X'') :=
        IntermediateField.subset_adjoin ℚ _ ⟨Sum.inr (ξ j), rfl⟩
      rw [hRepEqPoint] at h1
      have h2 := sub_mem h1 (intCast_mem (gen (Sum.elim y X'')) (zeroLocusGt j))
      simpa [truncateInProof_7] using h2
  have hNeInProof : ∀ i, X'' i ≠ 0 := by
    rintro (i | z)
    · simp only [elimCons, Sum.elim_inl, hudef]
      by_cases h : ∃ j, ι j = i
      · obtain ⟨j, rfl⟩ := h
        rw [ι.injective.extend_apply]
        exact hMulNeZeroDistinct _
      · rw [Function.extend_apply' _ _ _ h]
        exact one_ne_zero
    · refine Fin.cases ?_ (fun l => ?_) z
      · simp [elimCons, hValueNonneg]
      · simp [elimCons, hMulNeZeroDistinct]
  refine ⟨⟨N - n + 1, X'', ρ, X (Sum.inr (Sum.inr 0)) * X (Sum.inr (Sum.inr 0)), hNeInProof, oneLeExpExp,
    hunit, htop'⟩, ?_⟩
  intro O hyO hxO hAevalEqArithmetic i
  change X'' i ∈ O
  have hOMembership_7 : ∀ j, x' j ∈ O := fun j => add_mem (hxO j) (intCast_mem O _)
  have hLe_84 : δ⁻¹ ∈ O := by
    rw [hδ, mul_inv, ← inv_pow]
    exact mul_mem (pow_mem (hyO _ (inv_mem (aevalGtElim y Dc))) _) hAevalEqArithmetic
  rcases i with i | z
  · simp only [elimCons, Sum.elim_inl, hudef]
    by_cases h : ∃ j, ι j = i
    · obtain ⟨j, rfl⟩ := h
      rw [ι.injective.extend_apply]
      exact hOMembership_7 _
    · rw [Function.extend_apply' _ _ _ h]
      exact one_mem O
  · refine Fin.cases ?_ (fun l => ?_) z
    · simpa [elimCons] using hLe_84
    · simpa [elimCons] using hOMembership_7 (e l)

end Arithmetic.V.SchemeSetting
