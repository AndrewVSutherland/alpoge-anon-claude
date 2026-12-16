module
public import P.ArithmeticVariants.EffectiveNumberFieldBounds.FoundationsLemmas

@[expose] public section

noncomputable section
namespace Corollaries.ModelValuationSubringFieldAdjoinData
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm

private theorem boundedDegreeMvPolynomial_13 {α β : Type} {g : ℕ} {f : α → β} (hf : Function.Injective f)
    {P : MvPolynomial α ℤ} (h : Bounded g P) : Bounded g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem pderivEqZero_31 {α β : Type} {f : α → β} {l : β} (hl : l ∉ Set.range f)
    (P : MvPolynomial α ℤ) : pderiv l (rename f P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p a hp =>
    have ha : f a ≠ l := fun h => hl ⟨a, h⟩
    classical
    simp only [map_mul, rename_X, Derivation.leibniz, hp, smul_zero, add_zero]
    rw [pderiv_X, Pi.single_eq_of_ne ha, smul_zero]

private theorem aevalIdentity_53 {α β F : Type} [Fintype α] [Fintype β] [Field F] {f : α → β}
    (hf : Function.Injective f) (x V : β → F) (P : MvPolynomial α ℤ) :
    ∑ l, V l * aeval x (pderiv l (rename f P)) = ∑ a, V (f a) * aeval (x ∘ f) (pderiv a P) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun l hl => ?_) fun a => ?_).symm
  · rw [pderivEqZero_31 hl, map_zero, mul_zero]
  · rw [pderiv_rename hf, aeval_rename]

private theorem mulVecEqB {n F : Type} [Fintype n] [DecidableEq n] [Field F]
    {M : Matrix n n F} (h : M.det ≠ 0) (b : n → F) : ∃ y, M.mulVec y = b :=
  Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 h)) b

private theorem matrixNeZero_19 {Z F : Type} [Fintype Z] [DecidableEq Z] [Field F] {U : Finset Z}
    {H : Z → MvPolynomial Z ℤ} {z : Z → F} (h : AevalPderivCondition U H z) :
    (Matrix.of fun j k : {j // j ∉ U} => aeval z (pderiv k.1 (H j.1))).det ≠ 0 := by
  intro hdetImpl
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdetImpl
  let v : Z → F := fun l => if hl : l ∈ U then 0 else w ⟨l, hl⟩
  have hvImpl : v = 0 := h.2 v (fun l hl => by simp [v, hl]) fun i hi => by
    have hn : ∀ x : {x // x ∉ U}, (x.1 ∈ U) = False := fun x => eq_false x.2
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ U)]
    simp [v, hn]
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hw ⟨i, hi⟩
  exact hw0 (funext fun k => by simpa [v, k.2] using congrFun hvImpl k.1)

private theorem aevalEqZero_109 {Z F : Type} [Fintype Z] [DecidableEq Z] [Field F] {U : Finset Z}
    {H : Z → MvPolynomial Z ℤ} {z : Z → F} (h : AevalPderivCondition U H z) {u : Z} (hu : u ∈ U) :
    ∃ c : Z → F, (∀ l ∈ U, c l = if l = u then 1 else 0) ∧
      ∀ j ∉ U, ∑ l, c l * aeval z (pderiv l (H j)) = 0 := by
  obtain ⟨w, hw⟩ := mulVecEqB (matrixNeZero_19 h)
    fun j => -aeval z (pderiv u (H j.1))
  refine ⟨fun l => if hl : l ∈ U then (if l = u then 1 else 0) else w ⟨l, hl⟩, fun l hl => by simp [hl],
    fun j hj => ?_⟩
  have hn : ∀ x : {x // x ∉ U}, (x.1 ∈ U) = False := fun x => eq_false x.2
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ U)]
  have hp : ∀ x : {x // x ∈ U}, (x.1 ∈ U) = True := fun x => eq_true x.2
  simp only [hn, hp, dite_true, dite_false, Subtype.coe_eta]
  rw [Finset.sum_eq_single ⟨u, hu⟩ (fun b _ hb => by
    simp [show b.1 ≠ u from fun e => hb (Subtype.ext e)]) (by simp)]
  have := congrFun hw ⟨j, hj⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at this
  have hw' : ∑ i, w i * aeval z (pderiv i.1 (H j)) = -aeval z (pderiv u (H j)) := by
    rw [← this]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp only [↓reduceIte, one_mul]
  linear_combination hw'

private theorem detEqMatrix_8 {ι α F : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    [CommRing F] (M : Matrix (ι × α) (ι × α) F) (h : ∀ i i' a a', i ≠ i' → M (i, a) (i', a') = 0) :
    M.det = ∏ i, (Matrix.of fun a a' => M (i, a) (i, a')).det := by
  have hM : M = (Matrix.blockDiagonal fun i => Matrix.of fun a a' => M (i, a) (i, a')).submatrix
      (Equiv.prodComm ι α) (Equiv.prodComm ι α) := by
    ext ⟨i, a⟩ ⟨i', a'⟩
    by_cases hi : i = i'
    · subst hi; simp [Matrix.blockDiagonal_apply_eq]
    · simp [Matrix.blockDiagonal_apply_ne _ _ _ hi, h _ _ _ _ hi]
  conv_lhs => rw [hM]
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]

theorem aevalElim_9 : MvPolynomialBoundedDegreeCondition_14 := by
  intro g r Z σ ν F _ _ _ _ _ _ _ ρ U H z x v hρ hH hE hV
  choose c hcU hCLeH using fun u : U => aevalEqZero_109 hE u.2
  have hy : ∀ (u : U) (i : Fin r), ∃ y : ν → F, ∀ n, ∑ m, y m * aeval (Sum.elim z (x i))
      (pderiv (.inr (.inr m)) (ρ n)) = -∑ l, c u l * aeval (Sum.elim z (x i)) (pderiv (.inl l) (ρ n)) := by
    intro u i
    obtain ⟨y, hy⟩ := mulVecEqB (hV i).2.1
      fun n => -∑ l, c u l * aeval (Sum.elim z (x i)) (pderiv (.inl l) (ρ n))
    refine ⟨y, fun n => ?_⟩
    rw [← congrFun hy n]
    simp [Matrix.mulVec, dotProduct, mul_comm]
  choose y hy using hy
  let eZ : Z → (U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν := fun j =>
    if h : j ∈ U then .inl (.inl ⟨j, h⟩) else .inr (.inl ⟨j, h⟩)
  let eCImpl : Fin r → σ ⊕ ν → (U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν := fun i =>
    Sum.elim (fun s => .inl (.inr (i, s))) fun n => .inr (.inr (i, n))
  let ePImpl : Fin r → Z ⊕ σ ⊕ ν → (U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν := fun i => Sum.elim eZ (eCImpl i)
  have hMulEqMulNonneg_6 : Function.Injective eZ := by
    intro a b hab
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> simp [eZ, ha, hb] at hab <;> exact hab
  have heC : ∀ i, Function.Injective (eCImpl i) := by
    intro i a b hab
    cases a <;> cases b <;> simp_all [eCImpl]
  have hDiteFalse : ∀ i a b, eZ a ≠ eCImpl i b := by
    intro i a b
    by_cases ha : a ∈ U <;> cases b <;> simp [eZ, eCImpl, ha]
  have hEqnEqBy : ∀ i, Function.Injective (ePImpl i) := by
    intro i a b hab
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg _ (hMulEqMulNonneg_6 hab)
    · exact absurd hab (hDiteFalse i a b)
    · exact absurd hab.symm (hDiteFalse i b a)
    · exact congrArg _ (heC i hab)
  let R : {j // j ∉ U} ⊕ Fin r × ν → MvPolynomial ((U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν) ℤ :=
    Sum.elim (fun j => rename eZ (H j.1)) fun p => rename (ePImpl p.1) (ρ p.2)
  let V : U ⊕ Fin r × σ → (U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν → F := Sum.elim
    (fun u => Sum.elim (Sum.elim (fun u' => c u u'.1) 0) (Sum.elim (fun k => c u k.1) fun p => y u p.1 p.2))
    fun q => Sum.elim (Sum.elim 0 fun p => if p.1 = q.1 then v q.1 q.2 (.inl p.2) else 0)
      (Sum.elim 0 fun p => if p.1 = q.1 then v q.1 q.2 (.inr p.2) else 0)
  refine ⟨R, V, ?_, ?_⟩
  · rintro (j | p)
    · exact boundedDegreeMvPolynomial_13 hMulEqMulNonneg_6 (hH _)
    · exact boundedDegreeMvPolynomial_13 (hEqnEqBy _) (hρ _)
  intro X
  have hXZ : X ∘ eZ = z := by
    funext j
    by_cases h : j ∈ U
    · simp only [Function.comp_apply, eZ, h, dite_true]; rfl
    · simp only [Function.comp_apply, eZ, h, dite_false]; rfl
  have hXC : ∀ i a, X (eCImpl i a) = x i a := by intro i a; cases a <;> rfl
  have polynomialInProof_119 : ∀ i, X ∘ ePImpl i = Sum.elim z (x i) := by
    intro i; funext a
    rcases a with a | a
    · exact congrFun hXZ a
    · exact hXC i a
  have hInlIdentity_68 : ∀ u l, V (.inl u) (eZ l) = c u l := by
    intro u l
    by_cases h : l ∈ U
    · simp only [eZ, h, dite_true]; rfl
    · simp only [eZ, h, dite_false]; rfl
  have hInrIdentity_66 : ∀ q l, V (.inr q) (eZ l) = 0 := by
    intro q l
    by_cases h : l ∈ U
    · simp only [eZ, h, dite_true]; rfl
    · simp only [eZ, h, dite_false]; rfl
  have hInrIdentity_48 : ∀ q i a, V (.inr q) (eCImpl i a) = if i = q.1 then v q.1 q.2 a else 0 := by
    intro q i a; cases a <;> rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun I => ?_⟩
  ·
    rintro (j | p)
    · show aeval X (rename eZ (H j.1)) = 0
      rw [aeval_rename, hXZ]; exact hE.1 j.1 j.2
    · show aeval X (rename (ePImpl p.1) (ρ p.2)) = 0
      rw [aeval_rename, polynomialInProof_119]; exact (hV p.1).1 p.2
  ·
    set M := Matrix.of fun (i j : {j // j ∉ U} ⊕ Fin r × ν) => aeval X (pderiv (.inr j) (R i)) with hM
    have h12 : M.toBlocks₁₂ = 0 := by
      ext j p
      show aeval X (pderiv (.inr (.inr p)) (rename eZ (H j.1))) = 0
      rw [pderivEqZero_31, map_zero]
      rintro ⟨l, hl⟩
      by_cases h : l ∈ U <;> simp [eZ, h] at hl
    rw [← Matrix.fromBlocks_toBlocks M, h12, Matrix.det_fromBlocks_zero₁₂]
    refine mul_ne_zero ?_ ?_
    · convert matrixNeZero_19 hE using 2
      ext j k
      show aeval X (pderiv (.inr (.inl k)) (rename eZ (H j.1))) = _
      rw [show (Sum.inr (Sum.inl k) : (U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν) = eZ k.1 by
        simp [eZ, k.2], pderiv_rename hMulEqMulNonneg_6, aeval_rename, hXZ]
      rfl
    · rw [detEqMatrix_8]
      · refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
        convert (hV i).2.1 using 2
        ext n m
        show aeval X (pderiv (ePImpl i (.inr (.inr m))) (rename (ePImpl i) (ρ n))) = _
        rw [pderiv_rename (hEqnEqBy i), aeval_rename, polynomialInProof_119]
        rfl
      · intro i i' n m hii'
        show aeval X (pderiv (.inr (.inr (i', m))) (rename (ePImpl i) (ρ n))) = 0
        rw [pderivEqZero_31, map_zero]
        rintro ⟨a, ha⟩
        rcases a with a | a | a
        · by_cases h : a ∈ U <;> simp [ePImpl, eZ, h] at ha
        · simp [ePImpl, eCImpl] at ha
        · simp [ePImpl, eCImpl] at ha; exact hii' ha.1
  ·
    rintro (u | ⟨i, s⟩) (u' | ⟨i', s'⟩)
    · show c u u'.1 = _
      rw [hcU u u'.1 u'.2]
      by_cases h : u = u'
      · subst h; simp
      · simp [h, show u'.1 ≠ u.1 from fun e => h (Subtype.ext e.symm)]
    · simp [V]
    · simp [V]
    · show (if i' = i then v i s (.inl s') else 0) = _
      by_cases h : i' = i
      · subst h; simp [(hV i').2.2.1]
      · simp [h, Ne.symm h]
  ·
    rintro (u | ⟨i', s⟩) (j | ⟨i, n⟩)
    · show ∑ l, V (.inl u) l * aeval X (pderiv l (rename eZ (H j.1))) = 0
      rw [aevalIdentity_53 hMulEqMulNonneg_6, hXZ]
      simp only [hInlIdentity_68]
      exact hCLeH u j.1 j.2
    · show ∑ l, V (.inl u) l * aeval X (pderiv l (rename (ePImpl i) (ρ n))) = 0
      rw [aevalIdentity_53 (hEqnEqBy _), polynomialInProof_119, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have h1 : ∀ l, V (.inl u) (ePImpl i (.inl l)) = c u l := hInlIdentity_68 u
      have h2 : ∀ s, V (.inl u) (ePImpl i (.inr (.inl s))) = 0 := fun _ => rfl
      have h3 : ∀ m, V (.inl u) (ePImpl i (.inr (.inr m))) = y u i m := fun _ => rfl
      simp only [h1, h2, h3, zero_mul, Finset.sum_const_zero, zero_add]
      rw [hy u i n, add_neg_cancel]
    · show ∑ l, V (.inr (i', s)) l * aeval X (pderiv l (rename eZ (H j.1))) = 0
      rw [aevalIdentity_53 hMulEqMulNonneg_6]
      simp [hInrIdentity_66]
    · show ∑ l, V (.inr (i', s)) l * aeval X (pderiv l (rename (ePImpl i) (ρ n))) = 0
      rw [aevalIdentity_53 (hEqnEqBy _), polynomialInProof_119, Fintype.sum_sum_type]
      have h1 : ∀ l, V (.inr (i', s)) (ePImpl i (.inl l)) = 0 := hInrIdentity_66 _
      have h2 : ∀ b, V (.inr (i', s)) (ePImpl i (.inr b)) = if i = i' then v i' s b else 0 := hInrIdentity_48 _ i
      simp only [h1, h2, zero_mul, Finset.sum_const_zero, zero_add]
      by_cases h : i = i'
      · subst h; simpa only [↓reduceIte] using (hV i).2.2.2 s n
      · simp [h]
  ·
    have key : ∀ M : Matrix (U ⊕ Fin r × σ) (U ⊕ Fin r × σ) F, M.toBlocks₂₁ = 0 →
        M.det = M.toBlocks₁₁.det * M.toBlocks₂₂.det := fun M h => by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks M, h]
      rw [Matrix.det_fromBlocks_zero₂₁]
    simp only [matrixDet_3]
    rw [key _ ?_]
    · congr 1
      · trans (Matrix.diagonal fun u : U => (z u.1)⁻¹).det
        · congr 1
          ext u u'
          show c u u'.1 / z u'.1 = _
          rw [hcU u u'.1 u'.2, Matrix.diagonal_apply]
          by_cases h : u = u'
          · subst h; simp
          · simp [h, show u'.1 ≠ u.1 from fun e => h (Subtype.ext e.symm)]
        · rw [Matrix.det_diagonal]
      · rw [detEqMatrix_8]
        · refine Finset.prod_congr rfl fun i _ => ?_
          congr 1
          ext s s'
          show V (.inr (i, s)) (eCImpl i (I i s')) / X (eCImpl i (I i s')) = v i s (I i s') / x i (I i s')
          rw [hInrIdentity_48, hXC]; simp
        · intro i i' s s' h
          show V (.inr (i, s)) (eCImpl i' (I i' s')) / X (eCImpl i' (I i' s')) = 0
          rw [hInrIdentity_48]; simp [Ne.symm h]
    · ext q u
      show V (.inr q) (.inl (.inl u)) / X (.inl (.inl u)) = 0
      simp [V]

end Corollaries.ModelValuationSubringFieldAdjoinData
