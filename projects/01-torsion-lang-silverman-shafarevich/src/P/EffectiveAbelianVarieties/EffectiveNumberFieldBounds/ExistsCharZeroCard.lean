import P.EffectiveAbelianVarieties.EffectiveNumberFieldBounds.RNatDegreeLinear

namespace ComputableAlgebraicNumbers

open Matrix

theorem computableGt_61 : ∃ F, Computable F ∧ Monotone F ∧ ∀ (K : Type) [Field K] [CharZero K],
    X.filterPadicAlgCl (fun n => {z : K | TotalDegreeCondition n z}) F := by
  obtain ⟨Φ, c, h⟩ := addLePow_36
  obtain ⟨F, a, b, d⟩ := X.filterEqLim c.1
  exact ⟨F, a, b, fun K _ _ => d K _ (fun k z a => TotalDegreeCondition.mono a k) (fun a k l => natAbsIdentity_20 k l)
    fun n a b p q => ⟨(h K n a b p q).1, (h K n a b p q).2.2.1⟩⟩

theorem existsCharZeroPolynomial_2 : ∃ Φ, MvPolynomialValuationCondition Φ ∧ ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (P : Polynomial K) (z : K),
    P.natDegree ≤ n → (∀ i, TotalDegreeCondition n (P.coeff i)) → TotalDegreeCondition n z → TotalDegreeCondition (Φ n) (P.eval z) := by
  obtain ⟨F, cF, -, hF⟩ := computableGt_61
  obtain ⟨Φ, c, h⟩ := existsRecMonotone (Φ := fun n => F (F (F n))) (by fun_prop)
  exact ⟨Φ, c, fun K _ _ n P z d s k => TotalDegreeCondition.mono ((hF K).eval ⟨d, s⟩ k) (h n n le_rfl)⟩

theorem sumUniv {K : Type} [Field K] {F : ℕ → ℕ} (h : X.filterPadicAlgCl (fun n => {z : K | TotalDegreeCondition n z}) F) {n : ℕ} {ι κ μ : Type} [Fintype κ]
    {A : Matrix ι κ K} {B : Matrix κ μ K} (c : Fintype.card κ ≤ n) (a : ∀ i j, TotalDegreeCondition n (A i j))
    (b : ∀ i j, TotalDegreeCondition n (B i j)) (i j) : TotalDegreeCondition (F (F n)) ((A * B) i j) :=
  h.sum Finset.univ (c.trans (by have := h.le n; omega)) fun k _ => h.mul (a i k) (b k j)

theorem subalgebraMatrix_25 {K : Type} [Field K] [CharZero K] {n : ℕ} {p : Prop} [Decidable p] :
    TotalDegreeCondition (n + 1) (if p then 1 else 0 : K) := by
  split_ifs
  · simpa using denCastNeZero (K := K) (n := n + 1) (q := 1) (by simp) (by simp)
  · simpa using denCastNeZero (K := K) (n := n + 1) (q := 0) (by simp) (by simp)

theorem existsCharZeroMatrix : ∃ Φ, MvPolynomialValuationCondition Φ ∧ ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K),
    Fintype.card ι ≤ n → (∀ i j, TotalDegreeCondition n (A i j)) → TotalDegreeCondition (Φ n) A.det ∧ (∀ i j, TotalDegreeCondition (Φ n) (A⁻¹ i j)) ∧
      ∀ (x : K) (y : ι → K), y ≠ 0 → A *ᵥ y = x • y → TotalDegreeCondition (Φ n) x := by
  obtain ⟨F, cF, mF, hF⟩ := computableGt_61
  obtain ⟨F', hAlgebraicClosureIdentity, -, hF'⟩ := X.existsComputableMonotone cF
  obtain ⟨G, hDLeG⟩ : ∃ G : ℕ → ℕ, G = fun n => F (F (F n) + n.factorial) := ⟨_, rfl⟩
  obtain ⟨G', hMulEqLam_2⟩ : ∃ G : ℕ → ℕ, G = fun n => F' (F' (F' n) + n.factorial) := ⟨_, rfl⟩
  have cG : Computable G := by rw [hDLeG]; fun_prop
  have computableInProof_144 : Computable G' := by rw [hMulEqLam_2]; fun_prop
  obtain ⟨R, matrixInProof_11, hR⟩ := existsCharZeroPolynomial
  have hMatrixIdentity_22 := matrixInProof_11.1
  obtain ⟨Φ, c, h⟩ := existsRecMonotone (Φ := fun n => F (G (n + 1)) + R (G' (F' (F' (F' (n + 1))))))
    (by fun_prop)
  refine ⟨Φ, c, fun K _ _ n ι _ _ A k a => ?_⟩
  replace hF := hF K
  replace hF' := hF' K _ hF
  have hG (n : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] (M : Matrix κ κ K) (hc : Fintype.card κ ≤ n)
      (hM : ∀ i j, TotalDegreeCondition n (M i j)) : TotalDegreeCondition (G n) M.det := by
    rw [hDLeG]; exact hF.det n κ M hc hM
  have hG' (n : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] (M : Matrix κ κ (Polynomial K))
      (hc : Fintype.card κ ≤ n) (hM : ∀ i j, M i j ∈ X.addSubmonoidInProof (fun n => {z : K | TotalDegreeCondition n z}) n) :
      M.det ∈ X.addSubmonoidInProof (fun n => {z : K | TotalDegreeCondition n z}) (G' n) := by
    rw [hMulEqLam_2]; exact hF'.det n κ M hc hM
  have l := h n n le_rfl
  have a' : ∀ i j, TotalDegreeCondition (n + 1) (A i j) := fun i j => (a i j).mono (by omega)
  have d : TotalDegreeCondition (G (n + 1)) A.det := hG _ ι A (by omega) a'
  refine ⟨TotalDegreeCondition.mono (hF.up d) (by omega), fun i j => ?_, fun x y y0Impl e => ?_⟩
  · rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
    refine TotalDegreeCondition.mono (hF.mul d.fderivIdentity.1 (hG _ ι _ (by omega) fun s t => ?_)) (by omega)
    rw [updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]; exact subalgebraMatrix_25
    · exact a' s t
  · have m := hG' (F' (F' (F' (n + 1)))) ι (charmatrix A) (by
      have := hF'.le (n + 1)
      have := hF'.le (F' (n + 1))
      have := hF'.le (F' (F' (n + 1)))
      omega) fun i j => by
        obtain ⟨p, q⟩ := hF.C (n := n + 1) (by omega) (a' i j)
        rw [charmatrix_apply]
        refine hF'.intermediateFieldGt ?_ p
        rw [diagonal_apply]
        split_ifs
        · exact q
        · simpa using hF'.int (n := n + 1) 0 (by omega) (by simp)
    refine TotalDegreeCondition.mono (hR K _ A.charpoly x A.charpoly_monic.ne_zero m.1 m.2 ?_) (by omega)
    rw [Polynomial.IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
    exact ⟨y, y0Impl, by simp [sub_mulVec, e]⟩

theorem submoduleIff_86 : ∃ Φ, MvPolynomialValuationCondition Φ ∧ ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (ι κ : Type) [Fintype ι]
    (A : κ → ι → K),
    Fintype.card ι ≤ n → (∀ k i, TotalDegreeCondition n (A k i)) → ∃ y : Fin n → ι → K, (∀ j i, TotalDegreeCondition (Φ n) (y j i)) ∧
      ∀ x, (∀ k, A k ⬝ᵥ x = 0) ↔ x ∈ Submodule.span K (Set.range y) := by
  classical
  obtain ⟨F, cF, mF, hF⟩ := computableGt_61
  obtain ⟨D, continuousGtFderiv, hD⟩ := existsCharZeroMatrix
  have hMulEqLeMulOfOneLeLeft_16 := continuousGtFderiv.1
  obtain ⟨Φ, c, h⟩ := existsRecMonotone (Φ := fun n => F (F (F (F (F (F (F (D (F (F n)))))))))) (by fun_prop)
  refine ⟨Φ, c, fun K _ _ n ι κ _ A k a => ?_⟩
  replace hF := hF K
  rcases isEmpty_or_nonempty ι with z | z
  · exact ⟨0, fun _ i => z.elim i, fun x => iff_of_true (fun _ => by simp [dotProduct])
      (Subsingleton.elim 0 x ▸ zero_mem _)⟩
  obtain ⟨μ, s, -, sp, li⟩ := exists_linearIndependent' K A
  have := li.finite
  have := Fintype.ofFinite μ
  have m : Fintype.card μ ≤ n := by simpa using li.fintype_card_le_finrank.trans (by simpa using k)
  let B : Matrix μ ι K := Matrix.of (A ∘ s)
  have b : ∀ i j, TotalDegreeCondition n (B i j) := fun i j => a _ _
  obtain ⟨S, b', u⟩ : ∃ S : Matrix ι μ K, (∀ i j, TotalDegreeCondition n (S i j)) ∧ IsUnit (B * S).det := by
    obtain ⟨ν, t, -, evalEqSuccAbove, tiImpl⟩ := exists_linearIndependent' K B.col
    have := tiImpl.finite
    have := Fintype.ofFinite ν
    have e : Fintype.card μ = Fintype.card ν := by
      rw [← finrank_span_eq_card tiImpl, evalEqSuccAbove, ← rank_eq_finrank_span_cols]
      exact (LinearIndependent.rank_matrix (M := B) li).symm
    let g := Fintype.equivOfCardEq e
    obtain ⟨n, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by have := Fintype.card_pos (α := ι); omega⟩
    refine ⟨Matrix.of fun i j => if i = t (g j) then 1 else 0, fun _ _ => subalgebraMatrix_25, ?_⟩
    rw [← isUnit_iff_isUnit_det, ← linearIndependent_cols_iff_isUnit]
    convert tiImpl.comp g g.injective using 1
    ext j i
    simp [mul_apply]
  have ker : ∀ x, (∀ k, A k ⬝ᵥ x = 0) ↔ B *ᵥ x = 0 := fun x =>
    ⟨fun e => funext fun i => e _, fun e k => by
      have : A k ∈ Submodule.span K (Set.range (A ∘ s)) := sp ▸ Submodule.subset_span ⟨k, rfl⟩
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 this
      rw [← hc, sum_dotProduct]
      exact Finset.sum_eq_zero fun i _ => by
        rw [smul_dotProduct, show (A ∘ s) i ⬝ᵥ x = 0 from congrFun e i, smul_zero]⟩
  obtain ⟨f⟩ : Nonempty (ι ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using k)
  have sj := Function.invFun_surjective f.injective
  have l1 := hF.le n
  have l2Impl := hF.le (F n)
  have expLeNorm := continuousGtFderiv.2.2 (F (F n))
  have logLeMul := hF.le (D (F (F n)))
  have addBound_3 := hF.le (F (D (F (F n))))
  have addLePow_2 := hF.le (F (F (D (F (F n)))))
  have powerSeriesCardLe := hF.le (F (F (F (D (F (F n))))))
  have i1Impl := (hD K _ μ (B * S) (by omega) (sumUniv hF k b b')).2.1
  have i2Impl := sumUniv hF (n := D (F (F n))) (by omega) i1Impl fun i j => (b i j).mono (by omega)
  have i3Impl := sumUniv hF (by omega) (fun i j => (b' i j).mono (by omega)) i2Impl
  refine ⟨(1 - S * ((B * S)⁻¹ * B)).col ∘ Function.invFun f, fun j i => ?_,
    fun x => ?_⟩
  · refine TotalDegreeCondition.mono (hF.intermediateFieldGt (TotalDegreeCondition.mono (m := 0 + 1) ?_ (by omega)) (i3Impl _ _)) (h n n le_rfl)
    rw [one_apply]
    exact subalgebraMatrix_25
  · rw [ker, sj.range_comp, ← range_mulVecLin]
    constructor
    · intro e
      exact ⟨x, by rw [mulVecLin_apply, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e,
        mulVec_zero, mulVec_zero, sub_zero]⟩
    · rintro ⟨w, rfl⟩
      rw [mulVecLin_apply, mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
        mul_nonsing_inv_cancel_left _ _ u, sub_self, zero_mulVec]

theorem existsCharZeroCard : ∃ Φ, MvPolynomialValuationCondition Φ ∧ ∀ (𝕜 : Type) [Field 𝕜] [CharZero 𝕜] (n : ℕ) (ι κ : Type) [Fintype ι]
    (A : κ → ι → 𝕜) (b : κ → 𝕜),
    Fintype.card ι ≤ n → (∀ k i, TotalDegreeCondition n (A k i)) → (∀ k, TotalDegreeCondition n (b k)) → (∃ x, ∀ k, A k ⬝ᵥ x = b k) →
      ∃ x, (∀ i, TotalDegreeCondition (Φ n) (x i)) ∧ ∀ k, A k ⬝ᵥ x = b k := by
  obtain ⟨K, toXInProof, hK⟩ := submoduleIff_86
  obtain ⟨R, matrixInProof_11, hR⟩ := addLePow_36
  have hToXIdentity := toXInProof.1
  have hMatrixIdentity_22 := matrixInProof_11.1
  obtain ⟨Φ, c, h⟩ := existsRecMonotone (Φ := fun n => R (K (n + 1))) (by fun_prop)
  refine ⟨Φ, c, fun 𝕜 _ _ n ι κ _ A b k a a' ⟨x, hx⟩ => ?_⟩
  obtain ⟨y, y1Impl, y2⟩ := hK 𝕜 (n + 1) (Option ι) κ (fun k o => o.elim (-b k) (A k)) (by simpa using k)
    fun k o => by
      cases o
      exacts [(a' k).fderivIdentity.2.mono (by omega), (a k _).mono (by omega)]
  have m := (y2 fun o => o.elim 1 x).1 fun k => by
    simp [dotProduct, Fintype.sum_option, ← hx k]
  obtain ⟨j, hj⟩ : ∃ j, y j none ≠ 0 := by
    by_contra! z
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).1 m
    simpa [z] using congrFun ht none
  refine ⟨fun i => y j (some i) / y j none,
    fun i => (hR 𝕜 _ _ _ (y1Impl j _) (y1Impl j _)).2.2.2.1.mono (h n n le_rfl), fun k => ?_⟩
  have := (y2 (y j)).2 (Submodule.subset_span ⟨j, rfl⟩) k
  simp only [dotProduct, Fintype.sum_option, Option.elim] at this
  simp only [dotProduct, ← mul_div_assoc, ← Finset.sum_div]
  rw [div_eq_iff hj]
  linear_combination this

end ComputableAlgebraicNumbers
