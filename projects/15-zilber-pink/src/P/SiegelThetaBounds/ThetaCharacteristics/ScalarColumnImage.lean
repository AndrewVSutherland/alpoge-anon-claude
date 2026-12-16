import P.SiegelThetaBounds.ThetaCharacteristics.CastAddNatAdd
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.InrInlCondition
open Matrix Complex SiegelModularVarieties SiegelModularVarieties.ThetaGaloisAction SiegelModularVarieties.GaloisOrbitLemmas SiegelModularVarieties.InrInlCondition
variable {g r N : ℕ}

abbrev matrixInProof (g r : ℕ) : idealMvPowerSeries_2 g → idealMvPowerSeries_2 (g + r) := Sum.map (Fin.castAdd r) (Fin.castAdd r)
theorem injectiveMatrix_24 : Function.Injective (matrixInProof g r) := Sum.map_injective.2 ⟨Fin.castAdd_injective _ _, Fin.castAdd_injective _ _⟩
theorem matrixNeInl (i : idealMvPowerSeries_2 g) (j : Fin r) : matrixInProof g r i ≠ .inl (Fin.natAdd g j) ∧ matrixInProof g r i ≠ .inr (Fin.natAdd g j) := by
  rcases i with i | i <;> simp [Fin.ext_iff] <;> omega
theorem matrixEqInr_5 (x : idealMvPowerSeries_2 (g + r)) : (∃ i, x = matrixInProof g r i) ∨ (∃ j, x = .inl (Fin.natAdd g j)) ∨ ∃ j, x = .inr (Fin.natAdd g j) := by
  rcases x with x | x <;> induction x using Fin.addCases
  exacts [.inl ⟨.inl _, rfl⟩, .inr (.inl ⟨_, rfl⟩), .inl ⟨.inr _, rfl⟩, .inr (.inr ⟨_, rfl⟩)]
theorem valueEqZero_493 (c : ℂ) {a : LtImpl (g + r)} (e : evalGtIdentity a = 0) : evalGtIdentity (c • zeroLocusGt a) = 0 :=
  funext fun j => mul_eq_zero_of_right c (Int.cast_eq_zero.2 (congrFun e j))
theorem submatrixIdentity_24 (T : Pt (g + r)) {a : LtImpl (g + r)} (e : evalGtIdentity a = 0) (N : ℚ) : intermediateFieldSubmatrix T ((N : ℂ)⁻¹ • zeroLocusGt a) =
    polynomialMvPolynomial (T.submatrix (Fin.castAdd r) (Fin.castAdd r)) fun i => ((pPImpl a i : ℤ) : ℚ) / N := by
  rw [divEqInvMulAevalIdentityGt, intermediateFieldIdentity_22 _ (valueEqZero_493 _ e)]; rfl
theorem singleEqAevalIdentity (T : Pt (g + r)) (c : ℂ) (a : LtImpl (g + r)) (j : Fin r) : intermediateFieldSubmatrix T (c • zeroLocusGt (a + Pi.single (.inl (Fin.natAdd g j)) 1)) =
    ex (c * c * aevalIdentity_2 (Pi.single (.inl (Fin.natAdd g j)) 1) a / 2) * intermediateFieldSubmatrix T (c • zeroLocusGt a) := by
  rw [map_add, smul_add, addEqSubringIdentity T _ (n := 0) ?_ (valueEqZero_493 _ (a := Pi.single _ 1) (funext fun i => by simp)), subringIdentityIdentity, subringIdentityIdentity_2,
    aevalIdentityIdentity_28, show mvPolynomialPolynomial_3 (0 : LtImpl g) = 0 by simp [mvPolynomialPolynomial_3], Int.cast_zero, zero_div, zero_add, mul_assoc]
  funext i
  simp [matrixMatrixEq, (matrixNeInl i j).1]
theorem castNeZeroNeEq (T : Pt (g + r)) (h0 : 0 < N) {a b : LtImpl (g + r)} (d : ∀ i, ((2 * N ^ 2 : ℕ) : ℤ) ∣ a i - b i) (e : evalGtIdentity a = evalGtIdentity b) :
    intermediateFieldSubmatrix T ((N : ℂ)⁻¹ • zeroLocusGt a) = intermediateFieldSubmatrix T ((N : ℂ)⁻¹ • zeroLocusGt b) := by
  choose n hn using d
  have hc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have m0 : evalGtIdentity n = 0 := funext fun j => (mul_eq_zero.1 ((hn (.inr (Fin.natAdd g j))).symm.trans
    (sub_eq_zero.2 (congrFun e j)))).resolve_left (Int.natCast_ne_zero.2 (by positivity))
  obtain rfl : a = b + (N : ℤ) • (2 * N : ℤ) • n := funext fun i => by
    have := hn i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast at this
    linear_combination this
  rw [map_add, matrixMatrixEq_2, smul_add, Int.cast_natCast, inv_smul_smul₀ hc, matrixMatrixEq_2,
    addEqSubringIdentity T _ (n := (2 * N : ℤ) • pPImpl n) ?_ (valueEqZero_493 _ m0), subringIdentityIdentity_2, subringIdentityIdentity, aevalIdentityIdentity_28,
    mulOneMulRightCancelEq (b := 0) (2 * N ^ 2 * mvPolynomialPolynomial_3 (pPImpl n) + aevalIdentity_2 n b), oneIdentity, one_mul]
  · simp only [mvPolynomialPolynomial_3, Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm (2 * N : ℤ) _ (2 * N), ← Finset.mul_sum]
    push_cast; field_simp; ring
  · exact (matrixMatrixEq_2 _ _).symm
section
variable {A : matrixSymplecticGroup (g + r) ℤ}
theorem singleOneDotProductEquivPermEq (h : ∀ j, A (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1) (y : LtImpl (g + r)) :
    evalGtIdentity (A *ᵥ y) = evalGtIdentity y := funext fun j => (congrArg (· ⬝ᵥ y) (h j)).trans (single_one_dotProduct _ _)
theorem submatrixIdentity_28 {y : LtImpl (g + r)} (h1 : equivPerm_2 y = 0) (h2 : evalGtIdentity y = 0) : pPImpl (A *ᵥ y) = A.submatrix (matrixInProof g r) (matrixInProof g r) *ᵥ pPImpl y :=
  funext fun i => (Fintype.sum_of_injective _ injectiveMatrix_24 _ _ (fun x h => mul_eq_zero_of_right _ (by
    obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ := matrixEqInr_5 x
    exacts [(h ⟨i, rfl⟩).elim, congrFun h1 j, congrFun h2 j])) fun _ => rfl).symm
theorem inrEqSingle {G : ℕ} (γ : submoduleAddSubmonoid G) {j : Fin G} (h : γ.1 *ᵥ Pi.single (.inl j) 1 = Pi.single (.inl j) 1) :
    γ.1 (.inr j) = Pi.single (.inr j) 1 := by
  have a : Pi.single (.inl j) 1 ᵥ* J (Fin G) ℤ = -Pi.single (.inr j) 1 := by
    rw [single_one_vecMul]; ext (i | i) <;> simp [J, Matrix.one_apply, Pi.single_apply, eq_comm]
  have := congrArg (Pi.single (.inl j) 1 ᵥ* ·) (SymplecticGroup.mem_iff'.1 γ.2)
  simp only [← vecMul_vecMul] at this
  rwa [vecMul_transpose, h, a, neg_vecMul, single_one_vecMul, neg_inj] at this
def CorollariesLogCotangentCarrier (N : ℕ) (A : matrixSymplecticGroup (g + r) ℤ) : Prop := ∀ i x, (∀ j, x ≠ .inl (Fin.natAdd g j)) → (N : ℤ) ∣ (A - 1) i x
theorem scalarColumnImage {s : ℤ} (h1 : CoreCondition N (A.submatrix (matrixInProof g r) (matrixInProof g r)) 1)
    (h2 : ∀ j, A (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1)
    (h3 : ∀ j, A *ᵥ Pi.single (.inr (Fin.natAdd g j)) 1 = Pi.single (.inr (Fin.natAdd g j)) 1)
    (h4 : CoreCondition N (Aᵀ * J (Fin (g + r)) ℤ * A) (s • J (Fin (g + r)) ℤ)) : CorollariesLogCotangentCarrier N A := by
  intro i x hx
  simp only [mulVec_single_one] at h3
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ := matrixEqInr_5 x
  · obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ := matrixEqInr_5 i
    · exact (submatrix_one _ injectiveMatrix_24).symm.subst (motive := CoreCondition N _) h1 i x
    · have a : J (Fin (g + r)) ℤ (.inr (Fin.natAdd g i)) = Pi.single (.inl (Fin.natAdd g i)) 1 := by
        ext (j | j) <;> simp [J, Matrix.one_apply, Pi.single_apply, eq_comm]
      have := h4 (.inr (Fin.natAdd g i)) (matrixInProof g r x)
      rw [Matrix.sub_apply, mul_apply_eq_vecMul, mul_apply_eq_vecMul, show Aᵀ _ = _ from h3 i, single_one_vecMul, row, a,
        single_one_vecMul, Matrix.smul_apply, a, Pi.single_eq_of_ne (hx i), smul_zero] at this
      rwa [Matrix.sub_apply, one_apply_ne (hx i).symm]
    · rw [Matrix.sub_apply, h2, Pi.single_eq_of_ne (matrixNeInl x i).2, one_apply_ne (matrixNeInl x i).2.symm]
      exact dvd_zero _
  · exact (hx x rfl).elim
  · exact ⟨0, (sub_eq_zero.2 ((congrFun (h3 x) i).trans (Pi.single_apply _ _ _))).trans (mul_zero _).symm⟩
theorem CorollariesLogCotangentCarrier.inlIdentity (h : CorollariesLogCotangentCarrier N A) {y : LtImpl (g + r)} (e : equivPerm_2 y = 0) (i : idealMvPowerSeries_2 (g + r)) : (N : ℤ) ∣ (A *ᵥ y) i - y i := by
  rw [← sub_add_cancel A 1, add_mulVec, one_mulVec, Pi.add_apply, add_sub_cancel_right, mulVec, dotProduct]
  refine Finset.dvd_sum fun x _ => ?_
  by_cases! c : ∀ j, x ≠ .inl (Fin.natAdd g j)
  · exact (h i x c).mul_right _
  · obtain ⟨j, rfl⟩ := c
    exact Dvd.dvd.mul_left ⟨0, (congrFun e j).trans (mul_zero _).symm⟩ _
theorem CorollariesLogCotangentCarrier.mul (h : CorollariesLogCotangentCarrier N A) (B : matrixSymplecticGroup (g + r) ℤ) (i : idealMvPowerSeries_2 (g + r)) {x : idealMvPowerSeries_2 (g + r)} (hx : ∀ j, x ≠ .inl (Fin.natAdd g j)) :
    (N : ℤ) ∣ (B * A) i x - B i x := by
  rw [← Matrix.sub_apply, ← mul_sub_one]
  exact Finset.dvd_sum (s := Finset.univ) fun y _ => (h y x hx).mul_left _
end
theorem arithmeticActionIdentity_11 (A : matrixSymplecticGroup g ℤ) (T : Pt g) : arithmeticActionImpl (-A) T = arithmeticActionImpl A T := by
  have e : ∀ f : Fin g → idealMvPowerSeries_2 g, (matrixInProof_8 (-A)).submatrix f .inl * T + (matrixInProof_8 (-A)).submatrix f .inr =
      ((matrixInProof_8 A).submatrix f .inl * T + (matrixInProof_8 A).submatrix f .inr) * -1 := fun f => by
    rw [mul_neg_one, map_neg, neg_add, ← Matrix.neg_mul]; rfl
  refine (congrArg₂ (fun a b : Pt g => a * b⁻¹) (e .inl) (e .inr)).trans ?_
  beta_reduce
  rw [Matrix.mul_inv_rev, Matrix.inv_eq_left_inv (A := -1) (B := -1) (by simp), mul_neg_one, neg_one_mul, neg_mul_neg]; rfl
theorem coreCondition_18 {A : matrixSymplecticGroup g ℤ} (h : CoreCondition N A (-1)) : CoreCondition N (-A) 1 := fun i j =>
  (dvd_neg.2 (h i j)).trans (Eq.dvd (by simp only [Matrix.sub_apply, Matrix.neg_apply]; ring))
theorem subDivisibility_12 (h : 0 < N) {k : ℤ} (e : ex (k / N) = ex (1 / N)) : (N : ℤ) ∣ k - 1 := by
  obtain ⟨s, hs⟩ := expIdentity_7 e
  have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  exact ⟨s, Int.cast_injective (α := ℂ) (by push_cast; field_simp at hs; linear_combination hs)⟩
theorem coreCondition_39 {k : ℤ} (h : (N : ℤ) ∣ k - 1) (A : matrixSymplecticGroup g ℤ) : CoreCondition N (k • A) A := fun i j =>
  (h.mul_right (A i j)).trans (sub_one_mul k (A i j)).dvd
theorem coreConditionFromBlocks {k : ℤ} (h : (N : ℤ) ∣ k - 1) : CoreCondition N (fromBlocks (k • 1) 0 0 1 : matrixSymplecticGroup g ℤ) 1 := by
  rw [← fromBlocks_one]
  rintro (i | i) (j | j)
  exacts [(h.mul_right _).trans (sub_one_mul k ((1 : Matrix _ _ ℤ) i j)).dvd, dvd_zero _, dvd_zero _, by simp [Matrix.one_apply]]

end OptimalSubvarieties.InrInlCondition
