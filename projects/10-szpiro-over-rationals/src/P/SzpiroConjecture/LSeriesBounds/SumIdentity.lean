module
public import P.SzpiroConjecture.LSeriesBounds.CorollariesCondition

@[expose] public section

namespace Corollaries

open Matrix Finset

private noncomputable def arithmeticInProof_114 {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (x : Fin k → ℝ) : ℝ :=
  x ⬝ᵥ B *ᵥ x

private def corollariesInProof_353 {k : ℕ} (v : Fin k → ℤ) : Fin k → ℝ := fun i => (v i : ℝ)

private def ArithmeticCorollariesCondition {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ) : Prop :=
  ∀ v : Fin k → ℤ, v ≠ 0 → μ ≤ arithmeticInProof_114 B (corollariesInProof_353 v)

private lemma sumIdentity_609 {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℤ) :
    ∑ i, ∑ j, B i j * (v i : ℝ) * (v j : ℝ) = arithmeticInProof_114 B (corollariesInProof_353 v) := by
  simp only [arithmeticInProof_114, dotProduct, mulVec, corollariesInProof_353, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma castRingHomIdentity_23 {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ)
    (U : Matrix (Fin k) (Fin k) ℤ) (w : Fin k → ℤ) :
    arithmeticInProof_114 (U.map (Int.castRingHom ℝ) * B * (U.map (Int.castRingHom ℝ))ᵀ) (corollariesInProof_353 w) =
      arithmeticInProof_114 B (corollariesInProof_353 (Uᵀ *ᵥ w)) := by
  have hw : corollariesInProof_353 (Uᵀ *ᵥ w) = (U.map (Int.castRingHom ℝ))ᵀ *ᵥ corollariesInProof_353 w := by
    funext i
    rw [show corollariesInProof_353 w = ⇑(Int.castRingHom ℝ) ∘ w from rfl]
    simpa [corollariesInProof_353, transpose_map] using RingHom.map_mulVec (Int.castRingHom ℝ) Uᵀ w i
  rw [hw, arithmeticInProof_114, arithmeticInProof_114, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose]

private lemma sumIdentity_386 {k : ℕ} (V U : Matrix (Fin k) (Fin k) ℤ) (l : Fin k) :
    (V * U) l = Uᵀ *ᵥ V l := by
  funext m
  simp only [mul_apply, mulVec, dotProduct, transpose_apply]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

private lemma matrixNeZero_88 {k : ℕ} (U : GL (Fin k) ℤ) {w : Fin k → ℤ} (hw : w ≠ 0) :
    (U : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ w ≠ 0 := by
  intro h
  apply hw
  have h1 : ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ
      ((U : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ w) = w := by
    rw [mulVec_mulVec, ← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      transpose_one, one_mulVec]
  rw [← h1, h, mulVec_zero]

private lemma matrixEqV_3 {k : ℕ} (U : GL (Fin k) ℤ) (v : Fin k → ℤ) :
    (U : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ
      (((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ v) = v := by
  rw [mulVec_mulVec, ← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    transpose_one, one_mulVec]

private lemma matrixEqOne_135 {k : ℕ} (U : GL (Fin k) ℤ) :
    ((U : Matrix (Fin k) (Fin k) ℤ).det : ℝ) * ((U : Matrix (Fin k) (Fin k) ℤ).det : ℝ) = 1 := by
  have h : IsUnit (U : Matrix (Fin k) (Fin k) ℤ).det :=
    (isUnit_iff_isUnit_det _).mp U.isUnit
  rcases Int.isUnit_iff.mp h with h | h <;> simp [h]

private noncomputable def matrixInProof_907 {k : ℕ} (U : GL (Fin k) ℤ) (B : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  (U : Matrix (Fin k) (Fin k) ℤ).map (Int.castRingHom ℝ) * B *
    ((U : Matrix (Fin k) (Fin k) ℤ).map (Int.castRingHom ℝ))ᵀ

private lemma matrixIdentity_1177 {k : ℕ} (U : GL (Fin k) ℤ) (B : Matrix (Fin k) (Fin k) ℝ)
    (w : Fin k → ℤ) :
    arithmeticInProof_114 (matrixInProof_907 U B) (corollariesInProof_353 w) =
      arithmeticInProof_114 B (corollariesInProof_353 ((U : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ w)) :=
  castRingHomIdentity_23 B U w

private lemma matrixEqDet_36 {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ} {μ : ℝ} (U : GL (Fin k) ℤ)
    (hB : B.IsSymm) (hμ : ArithmeticCorollariesCondition B μ) :
    (matrixInProof_907 U B).IsSymm ∧ (matrixInProof_907 U B).det = B.det ∧ ArithmeticCorollariesCondition (matrixInProof_907 U B) μ := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [matrixInProof_907, IsSymm, transpose_mul, transpose_transpose, hB.eq, Matrix.mul_assoc]
  · have hd : ((U : Matrix (Fin k) (Fin k) ℤ).map (Int.castRingHom ℝ)).det =
        ((U : Matrix (Fin k) (Fin k) ℤ).det : ℝ) := (RingHom.map_det _ _).symm
    simp only [matrixInProof_907, det_mul, det_transpose, hd]
    linear_combination B.det * matrixEqOne_135 U
  · intro w hw
    rw [matrixIdentity_1177]
    exact hμ _ (matrixNeZero_88 U hw)

private def succInProof_11 {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Fin n → ℝ :=
  fun j => B 0 j.succ

private noncomputable def matrixInProof_798 {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => B i.succ j.succ - B 0 i.succ * B 0 j.succ / B 0 0

private lemma consIdentity_9 {n : ℕ} (x : ℤ) (y : Fin n → ℤ) :
    corollariesInProof_353 (Fin.cons x y : Fin (n + 1) → ℤ) = Fin.cons (x : ℝ) (corollariesInProof_353 y) := by
  funext i
  cases i using Fin.cases <;> rfl

private lemma consEqSucc_4 {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hB : B.IsSymm)
    (h0 : B 0 0 ≠ 0) (x : ℝ) (y : Fin n → ℝ) :
    arithmeticInProof_114 B (Fin.cons x y) =
      B 0 0 * (x + succInProof_11 B ⬝ᵥ y / B 0 0) ^ 2 + arithmeticInProof_114 (matrixInProof_798 B) y := by
  have hsym : ∀ i : Fin n, B i.succ 0 = B 0 i.succ := fun i => hB.apply 0 i.succ
  have key : arithmeticInProof_114 (matrixInProof_798 B) y =
      ∑ i, y i * ∑ j, B i.succ j.succ * y j - (succInProof_11 B ⬝ᵥ y) ^ 2 / B 0 0 := by
    have hsq : (succInProof_11 B ⬝ᵥ y) ^ 2 / B 0 0 =
        ∑ i, y i * ∑ j, B 0 i.succ * B 0 j.succ / B 0 0 * y j := by
      rw [sq, dotProduct, Finset.sum_mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [succInProof_11]; ring
    rw [hsq, ← Finset.sum_sub_distrib, arithmeticInProof_114, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    simp only [mulVec, dotProduct, matrixInProof_798, of_apply]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e1 : arithmeticInProof_114 B (Fin.cons x y) = B 0 0 * x ^ 2 + 2 * x * (succInProof_11 B ⬝ᵥ y) +
      ∑ i, y i * ∑ j, B i.succ j.succ * y j := by
    simp only [arithmeticInProof_114, dotProduct, mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      hsym, mul_add, Finset.sum_add_distrib, succInProof_11]
    have h3 : ∑ i, y i * (B 0 i.succ * x) = x * ∑ i, B 0 i.succ * y i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h3]
    ring
  rw [e1, key]
  field_simp
  ring

private lemma detEqMatrix_17 {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hB : B.IsSymm) (h0 : B 0 0 ≠ 0) : B.det = B 0 0 * (matrixInProof_798 B).det := by
  let c : Fin (n + 1) → ℝ := Fin.cons 0 fun i => -(B i.succ 0 / B 0 0)
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j => B i j + c i * B 0 j
  have hA : A.det = B.det := det_eq_of_forall_row_eq_smul_add_const c 0 rfl fun i j => rfl
  rw [← hA, det_succ_column_zero, Fin.sum_univ_succ]
  have hz : ∀ i : Fin n, A i.succ 0 = 0 := fun i => by
    simp only [A, c, of_apply, Fin.cons_succ]
    field_simp
    ring
  have hs : A.submatrix Fin.succ Fin.succ = matrixInProof_798 B := by
    ext i j
    simp only [A, c, matrixInProof_798, submatrix_apply, of_apply, Fin.cons_succ, hB.apply 0 i.succ]
    ring
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero, hs,
    Fin.val_zero, pow_zero, one_mul, A, c, of_apply, Fin.cons_zero]

private lemma matrixIsSymm_20 {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hB : B.IsSymm) : (matrixInProof_798 B).IsSymm := by
  ext i j
  simp only [matrixInProof_798, transpose_apply, of_apply, hB.apply i.succ j.succ]
  ring

private lemma roundBound (t : ℝ) : ((round (-t) : ℝ) + t) ^ 2 ≤ 1 / 4 := by
  have h2 := abs_sub_round (-t)
  rw [← abs_neg] at h2
  have h4 : |(round (-t) : ℝ) + t| ≤ 1 / 2 := by
    convert h2 using 2
    ring
  rw [← sq_abs]
  nlinarith [abs_nonneg ((round (-t) : ℝ) + t)]

private lemma matrixInProof_842 {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {μ : ℝ}
    (hB : B.IsSymm) (h0 : 0 < B 0 0) (hμ : ArithmeticCorollariesCondition B μ) :
    ArithmeticCorollariesCondition (matrixInProof_798 B) (μ - B 0 0 / 4) := by
  intro y hy
  have hvImpl : (Fin.cons (round (-(succInProof_11 B ⬝ᵥ corollariesInProof_353 y / B 0 0))) y : Fin (n + 1) → ℤ) ≠ 0 := by
    intro h
    apply hy
    funext i
    simpa using congrFun h i.succ
  have h1 := hμ _ hvImpl
  rw [consIdentity_9, consEqSucc_4 hB h0.ne'] at h1
  have h2 := roundBound (succInProof_11 B ⬝ᵥ corollariesInProof_353 y / B 0 0)
  nlinarith

private lemma consInProof_29 {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    arithmeticInProof_114 B (corollariesInProof_353 (Fin.cons 1 0 : Fin (n + 1) → ℤ)) = B 0 0 := by
  simp [arithmeticInProof_114, dotProduct, mulVec, Fin.sum_univ_succ, corollariesInProof_353]

private lemma vEqMatrix {n : ℕ} (v : Fin (n + 1) → ℤ) (hvImpl : v ≠ 0) :
    ∃ (U : GL (Fin (n + 1)) ℤ) (g : ℤ), v = g • (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) 0 := by
  classical
  obtain ⟨r, bM, bN, f, a, snf⟩ :=
    (Submodule.span ℤ {v}).smithNormalForm (Pi.basisFun ℤ (Fin (n + 1)))
  have hr : r ≤ 1 := by
    have h1 := Module.finrank_eq_card_basis bN
    have h2 := finrank_span_le_card (R := ℤ) ({v} : Set (Fin (n + 1) → ℤ))
    simp only [Fintype.card_fin, Set.toFinset_singleton, Finset.card_singleton] at h1 h2
    omega
  have hNMembership : v ∈ Submodule.span ℤ {v} := Submodule.subset_span rfl
  have hsum := congrArg Subtype.val (bN.sum_repr ⟨v, hNMembership⟩)
  obtain _ | _ | r := r
  · simp at hsum
    exact absurd hsum.symm hvImpl
  · rw [Fin.sum_univ_one, Submodule.coe_smul, snf, smul_smul] at hsum
    let bM' := bM.reindex (Equiv.swap 0 (f 0))
    let T := (Pi.basisFun ℤ (Fin (n + 1))).toMatrix bM'
    have hT : IsUnit T := by
      let _ := (Pi.basisFun ℤ (Fin (n + 1))).invertibleToMatrix bM'
      exact isUnit_of_invertible T
    have tendstoFilter_6 : IsUnit Tᵀ := by
      rw [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
      exact hT
    refine ⟨tendstoFilter_6.unit, bN.repr ⟨v, hNMembership⟩ 0 * a 0, hsum.symm.trans ?_⟩
    congr 1
    funext j
    simp [IsUnit.unit_spec, T, bM', Module.Basis.toMatrix_apply]
  · omega

private lemma consInProof_31 {n : ℕ} (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    Uᵀ *ᵥ (Fin.cons 1 0 : Fin (n + 1) → ℤ) = U 0 := by
  funext j
  simp [mulVec, dotProduct, Fin.sum_univ_succ]

private lemma valueNeZero_663 {n : ℕ} : (Fin.cons 1 0 : Fin (n + 1) → ℤ) ≠ 0 := fun h => by
  simpa using congrFun h 0

private lemma powIdentity_220 {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (g : ℤ) (w : Fin k → ℤ) :
    arithmeticInProof_114 B (corollariesInProof_353 (g • w)) = (g : ℝ) ^ 2 * arithmeticInProof_114 B (corollariesInProof_353 w) := by
  have : corollariesInProof_353 (g • w) = (g : ℝ) • corollariesInProof_353 w := by
    funext i
    simp [corollariesInProof_353]
  rw [this, arithmeticInProof_114, mulVec_smul, smul_dotProduct, dotProduct_smul, arithmeticInProof_114]
  simp only [smul_eq_mul]
  ring

private lemma matrixEqDet_35 {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {μ : ℝ}
    (hB : B.IsSymm) (hμ0 : 0 < μ) (hμ : ArithmeticCorollariesCondition B μ) (v : Fin (n + 1) → ℤ) (hvImpl : v ≠ 0) :
    ∃ U : GL (Fin (n + 1)) ℤ, (matrixInProof_907 U B).IsSymm ∧ (matrixInProof_907 U B).det = B.det ∧
      ArithmeticCorollariesCondition (matrixInProof_907 U B) μ ∧ matrixInProof_907 U B 0 0 ≤ arithmeticInProof_114 B (corollariesInProof_353 v) := by
  obtain ⟨U, g, hg⟩ := vEqMatrix v hvImpl
  obtain ⟨h1, h2, h3⟩ := matrixEqDet_36 U hB hμ
  refine ⟨U, h1, h2, h3, ?_⟩
  have hU0Impl : (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) 0 ≠ 0 := by
    intro h
    apply hvImpl
    rw [hg, h, smul_zero]
  have hg0 : g ≠ 0 := by
    rintro rfl
    apply hvImpl
    rw [hg, zero_smul]
  have hOneBound_24 : matrixInProof_907 U B 0 0 =
      arithmeticInProof_114 B (corollariesInProof_353 ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) 0)) := by
    rw [← consInProof_29 (matrixInProof_907 U B), matrixIdentity_1177, consInProof_31]
  have hpos := hμ _ hU0Impl
  have hg1 : (1 : ℝ) ≤ (g : ℝ) ^ 2 := by
    have h : (1 : ℝ) ≤ |(g : ℝ)| := by exact_mod_cast Int.one_le_abs hg0
    nlinarith [sq_abs (g : ℝ)]
  rw [hOneBound_24, hg, powIdentity_220]
  nlinarith

private lemma matrixIsSymm_9 : ∀ (k : ℕ) (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ), B.IsSymm →
    0 < μ → ArithmeticCorollariesCondition B μ → ∀ c : ℝ, {v : Fin k → ℤ | arithmeticInProof_114 B (corollariesInProof_353 v) ≤ c}.Finite
  | 0, _, _, _, _, _, _ => Set.toFinite _
  | n + 1, B, μ, hB, hμ0, hμ, c => by
    let S := {q : ℝ | ∃ v : Fin (n + 1) → ℤ, v ≠ 0 ∧ arithmeticInProof_114 B (corollariesInProof_353 v) = q}
    have hSneImpl : S.Nonempty := ⟨_, Fin.cons 1 0, valueNeZero_663, rfl⟩
    have hBddAboveEqBy : BddBelow S := ⟨μ, by rintro q ⟨v, hvImpl, rfl⟩; exact hμ v hvImpl⟩
    have hinf : μ ≤ sInf S := le_csInf hSneImpl (by rintro q ⟨v, hvImpl, rfl⟩; exact hμ v hvImpl)
    have hminImpl : ArithmeticCorollariesCondition B (sInf S) := fun v hvImpl => csInf_le hBddAboveEqBy ⟨v, hvImpl, rfl⟩
    obtain ⟨q, ⟨v, hvImpl, rfl⟩, hq⟩ :=
      exists_lt_of_csInf_lt hSneImpl (show sInf S < 4 / 3 * sInf S by linarith)
    obtain ⟨U, h1, h2, h3, h4⟩ := matrixEqDet_35 hB (by linarith) hminImpl v hvImpl
    have hm1 : sInf S ≤ matrixInProof_907 U B 0 0 := by
      have := h3 _ valueNeZero_663
      rwa [consInProof_29] at this
    have hm0 : 0 < matrixInProof_907 U B 0 0 := by linarith
    have hS := matrixInProof_842 h1 hm0 h3
    have hY := matrixIsSymm_9 n _ _ (matrixIsSymm_20 h1) (by linarith) hS c
    have hfin : {w : Fin (n + 1) → ℤ | arithmeticInProof_114 (matrixInProof_907 U B) (corollariesInProof_353 w) ≤ c}.Finite := by
      refine (hY.biUnion fun y _ => (Set.finite_Icc
        (-⌈|succInProof_11 (matrixInProof_907 U B) ⬝ᵥ corollariesInProof_353 y / matrixInProof_907 U B 0 0| + |c| / matrixInProof_907 U B 0 0 + 1⌉)
        ⌈|succInProof_11 (matrixInProof_907 U B) ⬝ᵥ corollariesInProof_353 y / matrixInProof_907 U B 0 0| + |c| / matrixInProof_907 U B 0 0 + 1⌉).image
          fun x : ℤ => (Fin.cons x y : Fin (n + 1) → ℤ)).subset ?_
      intro w hw
      simp only [Set.mem_ofPred_eq] at hw
      rw [← Fin.cons_self_tail w, consIdentity_9, consEqSucc_4 h1 hm0.ne'] at hw
      generalize ht : succInProof_11 (matrixInProof_907 U B) ⬝ᵥ corollariesInProof_353 (Fin.tail w) / matrixInProof_907 U B 0 0 = t at hw
      have hq0Impl : 0 ≤ arithmeticInProof_114 (matrixInProof_798 (matrixInProof_907 U B)) (corollariesInProof_353 (Fin.tail w)) := by
        by_cases h0 : Fin.tail w = 0
        · have : corollariesInProof_353 (Fin.tail w) = 0 := by funext i; simp [corollariesInProof_353, h0]
          simp [this, arithmeticInProof_114]
        · linarith [hS _ h0]
      have hsq : 0 ≤ matrixInProof_907 U B 0 0 * ((w 0 : ℝ) + t) ^ 2 := by positivity
      refine Set.mem_biUnion (x := Fin.tail w) (by simp only [Set.mem_ofPred_eq]; linarith)
        ⟨w 0, ?_, Fin.cons_self_tail w⟩
      rw [ht]
      have hc : 0 ≤ |c| / matrixInProof_907 U B 0 0 := div_nonneg (abs_nonneg c) hm0.le
      have hx : ((w 0 : ℝ) + t) ^ 2 ≤ |c| / matrixInProof_907 U B 0 0 := by
        rw [le_div_iff₀ hm0]
        nlinarith [le_abs_self c]
      have hx2 : |(w 0 : ℝ) + t| ≤ |c| / matrixInProof_907 U B 0 0 + 1 := by
        rcases le_or_gt (|(w 0 : ℝ) + t|) 1 with h | h
        · linarith
        · nlinarith [sq_abs ((w 0 : ℝ) + t)]
      have hx3 : |(w 0 : ℝ)| ≤ |t| + |c| / matrixInProof_907 U B 0 0 + 1 := by
        have := abs_sub ((w 0 : ℝ) + t) t
        rw [add_sub_cancel_right] at this
        linarith
      have hPowLeX_3 : ((|w 0| : ℤ) : ℝ) ≤ ((⌈|t| + |c| / matrixInProof_907 U B 0 0 + 1⌉ : ℤ) : ℝ) := by
        rw [Int.cast_abs]
        exact hx3.trans (Int.le_ceil _)
      exact abs_le.mp (by exact_mod_cast hPowLeX_3)
    refine (hfin.image fun w => (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ᵀ *ᵥ w).subset ?_
    intro v hvImpl
    refine ⟨((U⁻¹ : GL (Fin (n + 1)) ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ᵀ *ᵥ v, ?_,
      matrixEqV_3 U v⟩
    simp only [Set.mem_ofPred_eq, matrixIdentity_1177, matrixEqV_3]
    exact hvImpl

private lemma inlConditionIdentity {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {μ : ℝ}
    (hB : B.IsSymm) (hμ0 : 0 < μ) (hμ : ArithmeticCorollariesCondition B μ) :
    ∃ v : Fin (n + 1) → ℤ, v ≠ 0 ∧ ArithmeticCorollariesCondition B (arithmeticInProof_114 B (corollariesInProof_353 v)) := by
  let e : Fin (n + 1) → ℤ := Fin.cons 1 0
  let s := {v : Fin (n + 1) → ℤ | v ≠ 0 ∧ arithmeticInProof_114 B (corollariesInProof_353 v) ≤ arithmeticInProof_114 B (corollariesInProof_353 e)}
  have hs : s.Finite := (matrixIsSymm_9 _ B μ hB hμ0 hμ (arithmeticInProof_114 B (corollariesInProof_353 e))).subset
    fun v hvImpl => hvImpl.2
  obtain ⟨v, hvImpl, hminImpl⟩ := Set.exists_min_image s (fun v => arithmeticInProof_114 B (corollariesInProof_353 v)) hs
    ⟨e, valueNeZero_663, le_rfl⟩
  refine ⟨v, hvImpl.1, fun w hw => ?_⟩
  by_cases h : arithmeticInProof_114 B (corollariesInProof_353 w) ≤ arithmeticInProof_114 B (corollariesInProof_353 e)
  · exact hminImpl w ⟨hw, h⟩
  · linarith [hvImpl.2]

private lemma addIdentity_817 (n : ℕ) : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
  rw [Nat.add_sub_cancel]
  rcases n with _ | p
  · rfl
  · rw [show (p + 1 + 1) * (p + 1) = (p + 1) * (p + 1 - 1) + 2 * (p + 1) by
      rw [Nat.add_sub_cancel]; ring, Nat.add_mul_div_left _ _ two_pos]

private lemma matrixLeDet : ∀ (k : ℕ) (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ), B.IsSymm →
    0 < μ → ArithmeticCorollariesCondition B μ → ∃ U : GL (Fin k) ℤ,
      ∏ l, arithmeticInProof_114 B (corollariesInProof_353 ((U : Matrix (Fin k) (Fin k) ℤ) l)) ≤
        (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * B.det
  | 0, B, _, _, _, _ => ⟨1, by simp⟩
  | n + 1, B, μ, hB, hμ0, hμ => by
    obtain ⟨v, hvImpl, hTrivSqZeroExt_5⟩ := inlConditionIdentity hB hμ0 hμ
    have hValuationEqZeroLtIff_3 : 0 < arithmeticInProof_114 B (corollariesInProof_353 v) := lt_of_lt_of_le hμ0 (hμ v hvImpl)
    obtain ⟨U, h1, h2, h3, h4⟩ := matrixEqDet_35 hB hValuationEqZeroLtIff_3 hTrivSqZeroExt_5 v hvImpl
    have hm : ArithmeticCorollariesCondition (matrixInProof_907 U B) (matrixInProof_907 U B 0 0) := fun w hw => le_trans h4 (h3 w hw)
    have hm0 : 0 < matrixInProof_907 U B 0 0 := by
      have := h3 _ valueNeZero_663
      rw [consInProof_29] at this
      linarith
    have hS := matrixInProof_842 h1 hm0 hm
    obtain ⟨V, hV⟩ := matrixLeDet n (matrixInProof_798 (matrixInProof_907 U B)) _ (matrixIsSymm_20 h1)
      (by linarith) hS
    let x : Fin n → ℤ := fun l =>
      round (-(succInProof_11 (matrixInProof_907 U B) ⬝ᵥ corollariesInProof_353 ((V : Matrix (Fin n) (Fin n) ℤ) l) /
        matrixInProof_907 U B 0 0))
    let W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of
      (Fin.cons (Fin.cons 1 0) fun l => Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l))
    have hOneIdentity_15 : IsUnit (V : Matrix (Fin n) (Fin n) ℤ).det := (isUnit_iff_isUnit_det _).mp V.isUnit
    have hVl : ∀ l, (V : Matrix (Fin n) (Fin n) ℤ) l ≠ 0 := fun l h => by
      rw [det_eq_zero_of_row_eq_zero l fun j => congrFun h j] at hOneIdentity_15
      exact not_isUnit_zero hOneIdentity_15
    have hIsUnitEqOneMul : W.det = (V : Matrix (Fin n) (Fin n) ℤ).det := by
      rw [det_succ_row_zero, Fin.sum_univ_succ]
      simp [W, submatrix]
      rfl
    have hW : IsUnit W := by
      rw [isUnit_iff_isUnit_det, hIsUnitEqOneMul]
      exact hOneIdentity_15
    refine ⟨hW.unit * U, ?_⟩
    have mulLeAdd : ∀ l, arithmeticInProof_114 B (corollariesInProof_353 (((hW.unit * U : GL (Fin (n + 1)) ℤ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) l)) = arithmeticInProof_114 (matrixInProof_907 U B) (corollariesInProof_353 (W l)) := by
      intro l
      rw [Units.val_mul, IsUnit.unit_spec, sumIdentity_386, matrixIdentity_1177]
    simp only [mulLeAdd]
    rw [Fin.prod_univ_succ]
    have hPolynomialGtAlgebraMap : W 0 = Fin.cons 1 0 := rfl
    have hWs : ∀ l, W l.succ = Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l) := fun l => rfl
    simp only [hPolynomialGtAlgebraMap, hWs, consInProof_29]
    have hfac : ∀ l ∈ Finset.univ, arithmeticInProof_114 (matrixInProof_907 U B)
        (corollariesInProof_353 (Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l))) ≤
        4 / 3 * arithmeticInProof_114 (matrixInProof_798 (matrixInProof_907 U B))
          (corollariesInProof_353 ((V : Matrix (Fin n) (Fin n) ℤ) l)) := by
      intro l _
      have hq := hS _ (hVl l)
      rw [consIdentity_9, consEqSucc_4 h1 hm0.ne']
      have hr := roundBound
        (succInProof_11 (matrixInProof_907 U B) ⬝ᵥ corollariesInProof_353 ((V : Matrix (Fin n) (Fin n) ℤ) l) / matrixInProof_907 U B 0 0)
      nlinarith
    have hnn : ∀ l ∈ Finset.univ, 0 ≤ arithmeticInProof_114 (matrixInProof_907 U B)
        (corollariesInProof_353 (Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l))) := by
      intro l _
      refine hm0.le.trans (hm _ fun h => hVl l ?_)
      funext j
      simpa using congrFun h j.succ
    have hprodImpl := Finset.prod_le_prod₀ hnn hfac
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprodImpl
    rw [addIdentity_817, pow_add, ← h2, detEqMatrix_17 h1 hm0.ne']
    calc matrixInProof_907 U B 0 0 * ∏ l, arithmeticInProof_114 (matrixInProof_907 U B)
          (corollariesInProof_353 (Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l)))
        ≤ matrixInProof_907 U B 0 0 * ((4 / 3) ^ n * ∏ l, arithmeticInProof_114 (matrixInProof_798 (matrixInProof_907 U B))
          (corollariesInProof_353 ((V : Matrix (Fin n) (Fin n) ℤ) l))) :=
          mul_le_mul_of_nonneg_left hprodImpl hm0.le
      _ ≤ matrixInProof_907 U B 0 0 * ((4 / 3) ^ n * ((4 / 3 : ℝ) ^ (n * (n - 1) / 2) *
          (matrixInProof_798 (matrixInProof_907 U B)).det)) := by gcongr
      _ = (4 / 3 : ℝ) ^ (n * (n - 1) / 2) * (4 / 3) ^ n *
          (matrixInProof_907 U B 0 0 * (matrixInProof_798 (matrixInProof_907 U B)).det) := by ring

theorem sumIdentity_160 : MatrixIsSymmCondition_4 := by
  intro k B μ hB hμ0 hμ
  have hminImpl : ArithmeticCorollariesCondition B μ := fun v hvImpl => by
    rw [← sumIdentity_609]
    exact hμ v hvImpl
  obtain ⟨U, hU⟩ := matrixLeDet k B μ hB hμ0 hminImpl
  refine ⟨U, ?_⟩
  simpa only [sumIdentity_609] using hU

end Corollaries
