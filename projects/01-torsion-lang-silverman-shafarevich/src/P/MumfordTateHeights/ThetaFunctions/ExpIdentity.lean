import P.MumfordTateHeights.ThetaFunctions.TwoSmulTraceMulComm

set_option autoImplicit false
noncomputable section
namespace ThetaFunctions
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem cardAbsSumLeSumAbs_3 {A B : Matrix ι ι ℝ} {a b : ℝ} (hA : ∀ i j, |A i j| ≤ a) (hB : ∀ i j, |B i j| ≤ b) (i j : ι) :
    |(A * B) i j| ≤ Fintype.card ι * (a * b) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * b) fun l _ => (abs_mul _ _).trans_le
    (mul_le_mul (hA i l) (hB l j) (abs_nonneg _) ((abs_nonneg _).trans (hA i l)))).trans_eq (by simp))

theorem aBound_10 {A : Matrix ι ι ℝ} (h : A.PosSemidef) {a : ℝ} (ha : ∀ i, A i i ≤ a) (i j : ι) : |A i j| ≤ a := by
  have s : A j i = A i j := h.1.apply i j
  have p := h.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have q := h.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp only [star_trivial, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, single_dotProduct,
    mulVec_single_one, Pi.add_apply, Pi.sub_apply, col_apply, one_mul] at p q
  rw [abs_le]
  constructor <;> linarith [ha i, ha j]

theorem matrixEqZero_66 {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {W : Submodule ℝ (ι → ℝ)} (mNePolynomial : addSubmonoidInProof E J) (r : IsRat W)
    (st : ∀ x ∈ W, J *ᵥ x ∈ W) : ∃ P : Matrix ι ι ℚ, (∀ x, matrixInProof_4 P *ᵥ x ∈ W) ∧ ∀ w ∈ W, ∀ x, subringIdentity E w (x - matrixInProof_4 P *ᵥ x) = 0 := by
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℚ (ι → ℚ), ∀ x, x ∈ U ↔ (fun i => (x i : ℝ)) ∈ W :=
    ⟨(W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft ι), fun _ => Iff.rfl⟩
  have o : ∀ v ∈ LinearMap.BilinForm.orthogonal (toBilin' (isAlgebraicIff E)) U, ∀ w ∈ W, subringIdentity E w (fun i => (v i : ℝ)) = 0 := by
    refine fun v hvImpl w hw => (Submodule.span_le (p := LinearMap.ker
      ((toBilin' (E.map (Int.cast : ℤ → ℝ))).flip fun i => (v i : ℝ)))).2 ?_ (r hw) |> (toBilin'_apply' _ _ _).symm.trans
    rintro _ ⟨h, a, rfl⟩
    have : toBilin' (isAlgebraicIff E) _ v = 0 := hvImpl (fun i => a i) ((hU _).2 (by simp only [Rat.cast_intCast]; exact h))
    change toBilin' _ _ _ = 0
    simp only [toBilin'_apply, isAlgebraicIff, toSubmoduleInProof, map_apply] at this ⊢
    exact_mod_cast this
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (isAlgebraicIff E)) (W := U) fun x y h => by
      rw [toBilin'_apply'] at h ⊢
      rw [dotProduct_mulVec, ← mulVec_transpose, show (isAlgebraicIff E)ᵀ = isAlgebraicIff Eᵀ from rfl, mNePolynomial.equivPerm_3, matrixMapNegEq_2, neg_mulVec,
        dotProduct_comm, dotProduct_neg, h, neg_zero]).2 (Submodule.disjoint_def.2 fun x hx h => by
      by_contra x0
      exact (mNePolynomial.pos _ fun e => x0 (funext fun i => by exact_mod_cast (show (x i : ℝ) = 0 from congrFun e i))).ne'
        (o x h _ (st _ ((hU x).1 hx))))
  choose u hu v hvImpl e using fun j => Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := Pi.single j 1)))
  have m : ∀ (u : ι → ι → ℚ) x, matrixInProof_4 (of u)ᵀ *ᵥ x = ∑ j, x j • fun i => (u j i : ℝ) := fun u x => by
    ext i
    simp [matrixInProof_4, mulVec, dotProduct, mul_comm]
  refine ⟨(of u)ᵀ, fun x => m u x ▸ W.sum_mem fun j _ => W.smul_mem _ ((hU _).1 (hu j)), fun w hw x => ?_⟩
  have : (of u)ᵀ + (of v)ᵀ = 1 := Matrix.ext fun i j => (congrFun (e j) i).trans (by simp [one_apply, Pi.single_apply])
  rw [show x - matrixInProof_4 (of u)ᵀ *ᵥ x = matrixInProof_4 (of v)ᵀ *ᵥ x by
    rw [sub_eq_iff_eq_add', ← add_mulVec, ← show matrixInProof_4 _ = matrixInProof_4 _ + matrixInProof_4 _ from map_add matrixInProof_82 _ _, this,
      show matrixInProof_4 1 = 1 from map_one matrixInProof_82, one_mulVec], m, subringIdentity, mulVec_sum, dotProduct_sum]
  exact Finset.sum_eq_zero fun j _ => by
    rw [mulVec_smul, dotProduct_smul, ← subringIdentity, o _ (hvImpl j) w hw, smul_zero]

theorem expIdentity_5 : E1Impl := by
  refine fun ι _ _ => ⟨Fintype.card ι ^ 3 + 2, fun E J W X mNePolynomial hE hJImpl r st => ?_⟩
  obtain ⟨P, p1, p2⟩ := matrixEqZero_66 mNePolynomial r st
  obtain ⟨f1, f2⟩ := mNePolynomial.natDegreeIdentity
  have fix : ∀ x ∈ W, matrixInProof_4 P *ᵥ x = x := fun x hx => by
    by_contra h
    exact (mNePolynomial.pos _ (sub_ne_zero.2 (Ne.symm h))).ne' (p2 _ (st _ (sub_mem hx (p1 x))) x)
  have o : ∀ x y, subringIdentity E x y = x ⬝ᵥ matrixInProof_4 (isAlgebraicIff E) *ᵥ y := fun x y => by
    rw [subringIdentity]
    congr 2
  have sk : (matrixInProof_4 (isAlgebraicIff E))ᵀ = -matrixInProof_4 (isAlgebraicIff E) := (congrArg (fun x => matrixInProof_4 (isAlgebraicIff x)) mNePolynomial.equivPerm_3).trans (map_neg (matrixInProof_82.comp matrixInProof_222) E)
  have sq : matrixInProof_4 (isAlgebraicIff E) * matrixInProof_4 (isAlgebraicIff E) = -1 := by
    rw [← mulIdentity_4, ← mulIdentity_7, hE.1]
    exact (map_neg (matrixInProof_82.comp matrixInProof_222) 1).trans (congrArg _ (map_one _))
  have b : ∀ i j, |matrixInProof_4 (isAlgebraicIff E) i j| ≤ 1 := fun i j => by
    simp only [matrixInProof_4, isAlgebraicIff, map_apply, Rat.cast_intCast]
    exact_mod_cast hE.2 i j
  refine ⟨P, p1, fix, ?_⟩
  change _ ∧ J * matrixInProof_4 P = matrixInProof_4 P * J ∧ ∀ i j, |matrixInProof_4 P i j| ≤ _
  simp only [o] at p2 ⊢
  generalize matrixInProof_4 (isAlgebraicIff E) = e at *
  generalize matrixInProof_4 P = p at *
  have a1 : pᵀ * e = pᵀ * e * p := toBilin'.injective (LinearMap.ext₂ fun x y => by
    have := p2 _ (p1 x) y
    rwa [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_sub, dotProduct_sub, mulVec_mulVec, sub_eq_zero,
      ← toBilin'_apply', ← toBilin'_apply'] at this)
  have a2 : pᵀ * e = e * p := by
    have := congrArg transpose a1
    simp only [transpose_mul, transpose_transpose, sk, neg_mul, mul_neg, neg_inj, ← mul_assoc] at this
    exact a1.trans this.symm
  have a3 : p * (J * p) = J * p := ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, fix _ (st _ (p1 _))]
  have a4Impl : J * p = p * J := by
    have := congrArg (fun x => e * (xᵀ * e)) a3
    simp only [transpose_mul, mul_assoc, a2] at this
    simp only [← mul_assoc Jᵀ, f1, neg_mul, mul_neg, ← mul_assoc pᵀ, mul_assoc e J, a2] at this
    simp only [← mul_assoc e, sq, neg_mul, one_mul, neg_neg] at this
    exact a3.symm.trans this
  refine ⟨fun x y => by rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, a2], a4Impl, fun i j => ?_⟩
  have pp : p * p = p := ext_of_mulVec_single fun i => by rw [← mulVec_mulVec, fix _ (p1 _)]
  rw [f1] at f2
  have ackBound_2 : pᵀ * -(e * J) = -(e * J) * p := by rw [mul_neg, ← mul_assoc, a2, mul_assoc, ← a4Impl, neg_mul, mul_assoc]
  have s1 := f2.posSemidef.conjTranspose_mul_mul_same p
  have s2 := f2.posSemidef.conjTranspose_mul_mul_same (1 - p)
  rw [conjTranspose_eq_transpose_of_trivial] at s1 s2
  rw [ackBound_2, mul_assoc, pp] at s1
  rw [transpose_sub, transpose_one, sub_mul, ackBound_2, one_mul, mul_sub, mul_one, sub_mul, mul_assoc _ p, pp, sub_self,
    sub_zero] at s2
  have := cardAbsSumLeSumAbs_3 (cardAbsSumLeSumAbs_3 hJImpl b) (aBound_10 s1 fun l => (sub_nonneg.1 s2.diag_nonneg).trans
    ((neg_le_abs _).trans (cardAbsSumLeSumAbs_3 b hJImpl l l))) i j
  rw [neg_mul, mul_neg, mul_assoc, mul_assoc, ← mul_assoc e, sq, neg_one_mul, mul_neg, neg_neg, ← mul_assoc, mNePolynomial.sq,
    neg_one_mul, Matrix.neg_apply, abs_neg] at this
  have xNeZeroIsHomogeneousXNotMem := (abs_nonneg _).trans (hJImpl i j)
  refine this.trans (le_of_eq_of_le (b := (Fintype.card ι ^ 3 : ℕ) * X ^ 2) (by push_cast; ring) ?_)
  rw [pow_add]
  exact mul_le_mul (nLePow (by linarith) _) (by gcongr; linarith) (by positivity) (by positivity)

end ThetaFunctions
