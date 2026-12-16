module
public import P.DiophantineApplications.RationalDistanceHeights.LiftCondition
public import P.DiophantineApplications.RationalDistanceHeights.PtsFinrank
public import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum

@[expose] public section

noncomputable section

namespace Corollaries.EffectiveNumberFieldBounds

open Polynomial Arithmetic.V.EffectiveForm AbcStatement HeightOneSpectrumIsDedekindDomainTheory

variable {F : Type} [Field F]

private def polynomialMvPolynomial_22 {k : ℕ} (x : Fin (k + 1) → F) : F[X] := ∑ j, C (x j) * X ^ (j : ℕ)

private theorem natDegreeLeK_2 {k : ℕ} (x : Fin (k + 1) → F) :
    (polynomialMvPolynomial_22 x).natDegree ≤ k :=
  natDegree_sum_le_of_forall_le _ _ fun j _ ↦
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 j.2)

private theorem coeffIdentity_357 {k : ℕ} (x : Fin (k + 1) → F) (j : Fin (k + 1)) :
    (polynomialMvPolynomial_22 x).coeff j = x j := by
  simp [polynomialMvPolynomial_22, finsetSum_coeff, Fin.val_inj]

private theorem coeffEqRange_3 {k : ℕ} (x : Fin (k + 1) → F) (n : ℕ) :
    (polynomialMvPolynomial_22 x).coeff n = 0 ∨ ∃ j, (polynomialMvPolynomial_22 x).coeff n = x j := by
  by_cases h : n < k + 1
  · exact Or.inr ⟨⟨n, h⟩, coeffIdentity_357 x ⟨n, h⟩⟩
  · exact Or.inl (coeff_eq_zero_of_natDegree_lt (by have := natDegreeLeK_2 x; omega))

private theorem coeffEqY {k : ℕ} {p : F[X]} (hp : p.natDegree ≤ k) :
    polynomialMvPolynomial_22 (fun j : Fin (k + 1) ↦ p.coeff j) = p := by
  rw [polynomialMvPolynomial_22, Fin.sum_univ_eq_sum_range (fun j ↦ C (p.coeff j) * X ^ j) (k + 1)]
  exact (as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)).symm

private def matrixInProof_734 (x y : Fin 20 → F) (j : Fin 11 ⊕ Fin 11) :
    Matrix (Option (Fin 20)) (Fin 11 ⊕ Fin 11) F :=
  fun r ↦ Option.elim r (Pi.single j 1)
    fun i ↦ Sum.elim (fun k ↦ x i * y i ^ (k : ℕ)) fun k ↦ y i ^ (k : ℕ)

private def elimInProof_160 : Option (Fin 20) → F := fun r ↦ Option.elim r 1 fun _ ↦ 0

private theorem matrixIdentity_1326 (x y : Fin 20 → F) (j : Fin 11 ⊕ Fin 11)
    (v : Fin 11 ⊕ Fin 11 → F) : (matrixInProof_734 x y j).mulVec v none = v j := by
  simp [matrixInProof_734, Matrix.mulVec]

private theorem matrixEqEval_7 (x y : Fin 20 → F) (j : Fin 11 ⊕ Fin 11)
    (v : Fin 11 ⊕ Fin 11 → F) (i : Fin 20) :
    (matrixInProof_734 x y j).mulVec v (some i) =
      evalInProof_4 (polynomialMvPolynomial_22 (v ∘ Sum.inl)) (polynomialMvPolynomial_22 (v ∘ Sum.inr)) (x i) (y i) := by
  simp only [matrixInProof_734, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Option.elim,
    Sum.elim_inl, Sum.elim_inr, evalInProof_4, polynomialMvPolynomial_22, eval_finsetSum, eval_mul, eval_C, eval_pow,
    eval_X, Function.comp_apply, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ by ring

section NumberField

variable [NumberField F]

private theorem opensCondition_2 {k b : ℕ} (x : Fin (k + 1) → F) (hk : k ≤ b)
    (hx : ∀ j, ht (x j) ≤ b) : OpensCondition b (polynomialMvPolynomial_22 x) := by
  refine ⟨(natDegreeLeK_2 x).trans hk, fun n ↦ ?_⟩
  rcases coeffEqRange_3 x n with h | ⟨j, h⟩ <;> rw [h]
  · simp
  · exact hx j

private theorem matrixLeMul_22 {g : ℕ} {x y : Fin 20 → F} (hx : ∀ i, ht (x i) ≤ g)
    (hy : ∀ i, ht (y i) ≤ g) (j : Fin 11 ⊕ Fin 11) (r : Option (Fin 20))
    (k : Fin 11 ⊕ Fin 11) : ht (matrixInProof_734 x y j r k) ≤ 11 * g := by
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hpowImpl (i : Fin 20) (k : Fin 11) : ht (y i ^ (k : ℕ)) ≤ 10 * g := by
    rw [powEqMul_3]
    exact mul_le_mul (by exact_mod_cast Nat.lt_succ_iff.1 k.2) (hy i) (valueNonneg_2 _)
      (by norm_num)
  rcases r with _ | i
  · by_cases hk : k = j <;> simp [matrixInProof_734, hk, hg]
  · rcases k with k | k
    · exact (mulLeAdd_2 _ _).trans (by linarith [hx i, hpowImpl i k])
    · exact (hpowImpl i k).trans (by linarith)

private theorem powBoundInProof_946 {G : ℕ → ℕ} (h : ValuationCondition G) (g : ℕ) :
    184 ^ 21 * (11 * g + 1) ≤ G^[5] g := by
  have h₃ : g + 1000 ≤ G^[3] g := h.add_memInProof (h.bLePow 2 g) (h.powBoundInProof_7 g)
  have h₄ : 184 ^ 21 ≤ G^[4] g := h.derivIdealSheafIterate_pow_le (le_trans (by omega) h₃) (le_trans (by omega) h₃)
  have hPowDvdAdd : 11 * g + 1 ≤ G^[4] g := le_trans (by nlinarith) (h.mulLeMax h₃ h₃)
  exact h.mulLeMax h₄ hPowDvdAdd

theorem ptsFinrankElim : LiftCondition_166 := by
  intro G G' hG hUnivIdentity_2 g F _ _ x y hx hy
  obtain ⟨A₀, B₀, hAB₀, hA₀, hB₀, h₀⟩ :=
    HeightOneSpectrumIsDedekindDomainTheory.ptsFinrank F 20 10 (fun i ↦ (x i, y i)) (by norm_num)
  set v₀ : Fin 11 ⊕ Fin 11 → F := Sum.elim (fun k ↦ A₀.coeff k) fun k ↦ B₀.coeff k
  obtain ⟨j, hj⟩ : ∃ j, v₀ j ≠ 0 := by
    by_contra! hvImpl
    refine hAB₀.elim (fun h ↦ h ?_) fun h ↦ h ?_
    · rw [← coeffEqY hA₀]
      simp [polynomialMvPolynomial_22, show ∀ k : Fin 11, A₀.coeff k = 0 from fun k ↦ hvImpl (Sum.inl k)]
    · rw [← coeffEqY hB₀]
      simp [polynomialMvPolynomial_22, show ∀ k : Fin 11, B₀.coeff k = 0 from fun k ↦ hvImpl (Sum.inr k)]
  obtain ⟨v, hvImpl, hvb⟩ := hUnivIdentity_2 F _ _ (matrixInProof_734 x y j) elimInProof_160
    (11 * g) (by positivity) (matrixLeMul_22 hx hy j) (fun r ↦ by
      rcases r with _ | i <;> simp [elimInProof_160])
    ⟨(v₀ j)⁻¹ • v₀, funext fun r ↦ by
      rcases r with _ | i
      · simp [matrixIdentity_1326, hj, elimInProof_160]
      · rw [Matrix.mulVec_smul, Pi.smul_apply, matrixEqEval_7]
        simp only [v₀, Sum.elim_comp_inl, Sum.elim_comp_inr, coeffEqY hA₀,
          coeffEqY hB₀]
        simp [h₀ i, elimInProof_160]⟩
  have hN := hG.le (powBoundInProof_946 hG.1 g) (by norm_num)
  have hTendstoEqBy : 10 ≤ G' g := hG.le (le_trans (by norm_num) (hG.1.powBoundInProof_7 g)) (by norm_num)
  have hbound (k) : ht (v k) ≤ G' g := by
    refine (hvb k).trans ?_
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_option]
    calc (8 * (((11 + 11 : ℕ) : ℝ) + 1)) ^ (20 + 1) * (11 * (g : ℝ) + 1)
        = ((184 ^ 21 * (11 * g + 1) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ G' g := by exact_mod_cast hN
  have hvj : v j = 1 := by
    simpa [matrixIdentity_1326, elimInProof_160] using congrFun hvImpl none
  refine ⟨polynomialMvPolynomial_22 (v ∘ Sum.inl), polynomialMvPolynomial_22 (v ∘ Sum.inr), ?_, natDegreeLeK_2 _,
    natDegreeLeK_2 _, opensCondition_2 _ hTendstoEqBy fun k ↦ hbound _,
    opensCondition_2 _ hTendstoEqBy fun k ↦ hbound _, fun i ↦ ?_⟩
  · rcases j with k | k
    · refine Or.inl fun h ↦ ?_
      simpa [h, hvj] using coeffIdentity_357 (v ∘ Sum.inl) k
    · refine Or.inr fun h ↦ ?_
      simpa [h, hvj] using coeffIdentity_357 (v ∘ Sum.inr) k
  · rw [← matrixEqEval_7 x y j, hvImpl]
    rfl

end NumberField

end Corollaries.EffectiveNumberFieldBounds
