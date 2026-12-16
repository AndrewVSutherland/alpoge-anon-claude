module

public import P.BinaryFormInterpolation.RationalMapPullbacks.Matrix

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane
namespace NatDegreeMulLeReflectMulTheory
open ArithmeticProofFramework Polynomial

section IsHomogeneousEvalCondition_4
variable {A : ArithmeticGaussianGeometry} {k : ℕ} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) {s : Fin k → ℕ} {e : ℕ}

def inlInr_69 (c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ) : ℚ[X] :=
  subInProof_47 E s * ∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ) +
    ∑ p, C (c (Sum.inr p)) * supportCoeff_4 s e (reflectMul E) p

theorem mulVecEqInlInr (c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ) (r : Fin (e + ∑ v, s v)) :
    (intMatrixCast ℚ (matrixInProof_142 E s e)).mulVec c r = (inlInr_69 E c).coeff r := by
  have h1 : ∀ j : Fin e, subInProof_47 E s * (C (c (Sum.inl j)) * X ^ (j : ℕ)) =
      C (c (Sum.inl j)) * (subInProof_47 E s * X ^ (j : ℕ)) := fun j => by ring
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, matrixEqSupportMonomial_6, matrixEqSupportCoeff_2, BinaryForms.polyMulMatrix,
    inlInr_69, Finset.mul_sum, h1, coeff_add, finsetSum_coeff, coeff_C_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem inlInrLeSum (he : 2 * ∑ v, s v + 1 ≤ e) (c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ) :
    (inlInr_69 E c).natDegree ≤ e + ∑ v, s v - 1 := by
  unfold inlInr_69
  refine natDegree_add_le_of_degree_le ?_ ?_
  · have h1 := natDegreeLeSum Finset.univ (fun v => reflectMul E v 0) s
    have h2 : (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)).natDegree ≤ e - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    rw [reflectMulIdentity]
    exact natDegree_mul_le.trans (by omega)
  · exact natDegree_sum_le_of_forall_le _ _ fun p _ => (natDegree_C_mul_le _ _).trans (supportCoeffLeSum he _ p)

theorem reflectIdentity_3 {ι : Type} [DecidableEq ι] (N : ℕ) (t : Finset ι) (f : ι → ℚ[X]) :
    reflect N (∑ p ∈ t, f p) = ∑ p ∈ t, reflect N (f p) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, reflect_add, ih]

theorem reflectIdentity_2 (he : 2 * ∑ v, s v + 1 ≤ e) (c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ) :
    reflect (e + ∑ v, s v - 1) (inlInr_69 E c) =
      (∏ v, natDegreeLinearLe ((reflectMul E v 0).2, (reflectMul E v 0).1) ^ s v) *
          reflect (e - 1) (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)) +
        ∑ p, C (c (Sum.inr p)) * supportCoeff_4 s e (fun v a => ((reflectMul E v a).2, (reflectMul E v a).1)) p := by
  unfold inlInr_69
  rw [reflect_add]
  congr 1
  · have h2 : (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)).natDegree ≤ e - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    rw [show e + ∑ v, s v - 1 = ∑ v, s v + (e - 1) by omega, reflectMulIdentity,
      reflect_mul _ _ (natDegreeLeSum _ _ _) h2, reflectEqProd]
  · rw [reflectIdentity_3]
    exact Finset.sum_congr rfl fun p _ => by rw [reflect_C_mul, reflectEqSupportCoeff he]

theorem valueNeZero_75 (h₀ : E.subalgebraMvPolynomial (0, 1)) (v : Fin k) : E.g v 0 1 ≠ 0 := by
  have := h₀.2 v
  simpa [BinaryForms.Data.natDegreeNeEval] using this

theorem cEqZero_8 (h₀ : E.subalgebraMvPolynomial (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e) {c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ}
    (hc : inlInr_69 E c = 0) : c = 0 := by
  have hrel := reflectIdentity_2 E he c
  rw [hc, reflect_zero] at hrel
  have hd := dEqZero_2 (fun v => ((reflectMul E v 0).2, (reflectMul E v 0).1))
    (fun v => ((reflectMul E v 1).2, (reflectMul E v 1).1)) s (reflectMul_2 s e) (fun v => valueNeZero_75 E h₀ v)
    (fun v => isCoprimeInProof fun h => E.det v (by
      simp only [reflectMul] at h
      rw [Matrix.det_fin_two]
      linear_combination -h))
    (fun v u hvu => isCoprimeInProof fun h => E.pairwise_point_ne hvu (by
      simp only [reflectMul] at h
      linear_combination -h))
    _ (fun p => c (Sum.inr p)) hrel.symm
  have hr : ∀ p, c (Sum.inr p) = 0 := fun p => congrFun hd p
  have hx : subInProof_47 E s * ∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ) = 0 := by
    simpa [inlInr_69, hr] using hc
  have hπ : subInProof_47 E s ≠ 0 := by
    rw [reflectMulIdentity]
    refine Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ fun h0 => valueNeZero_75 E h₀ v ?_
    have := congrArg (coeff · 0) h0
    simpa [natDegreeLinearLe, reflectMul] using this
  have hx0 := (mul_eq_zero.1 hx).resolve_left hπ
  funext i
  rcases i with j | p
  · have := congrArg (coeff · (j : ℕ)) hx0
    simpa [finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using this
  · exact hr p

theorem cEqZero_5 (h₀ : E.subalgebraMvPolynomial (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e)
    {c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ} (hc : (intMatrixCast ℚ (matrixInProof_142 E s e)).mulVec c = 0) : c = 0 := by
  apply cEqZero_8 E h₀ he
  ext r
  by_cases hr : r < e + ∑ v, s v
  · have := congrFun hc ⟨r, hr⟩
    rw [mulVecEqInlInr] at this
    simpa using this
  · rw [coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (by have := inlInrLeSum E he c; omega)

theorem injectiveMatrix_21 (h₀ : E.subalgebraMvPolynomial (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e) :
    Function.Injective (matrixInProof_142 E s e).mulVec := by
  intro a b hab
  have h : (intMatrixCast ℚ (matrixInProof_142 E s e)).mulVec (Int.castRingHom ℚ ∘ (a - b)) = 0 := by
    funext r
    have := RingHom.map_mulVec (Int.castRingHom ℚ) (matrixInProof_142 E s e) (a - b) r
    rw [Matrix.mulVec_sub, hab, sub_self] at this
    have e2 : intMatrixCast ℚ (matrixInProof_142 E s e) = (matrixInProof_142 E s e).map (Int.castRingHom ℚ) := rfl
    rw [e2, ← this]
    simp
  have h' := cEqZero_5 E h₀ he h
  funext i
  have hi := congrFun h' i
  simp only [Function.comp_apply, Pi.zero_apply, Pi.sub_apply, map_sub, eq_intCast] at hi
  exact_mod_cast sub_eq_zero.1 hi

theorem xEqZero_8 (h₀ : E.subalgebraMvPolynomial (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e)
    {x : Fin e ⊕ (Σ v, Fin (s v)) → A.M.W} (hx : arithmeticAction A.M.W (intMatrixCast ℚ (matrixInProof_142 E s e)) x = 0) : x = 0 := by
  have hkerImpl : LinearMap.ker (Matrix.toLin' (intMatrixCast ℚ (matrixInProof_142 E s e))) = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun c hc => cEqZero_5 E h₀ he (by simpa [Matrix.toLin'_apply] using hc)
  obtain ⟨g, hg⟩ := (Matrix.toLin' (intMatrixCast ℚ (matrixInProof_142 E s e))).exists_leftInverse_of_injective hkerImpl
  have hst : LinearMap.toMatrix' g * intMatrixCast ℚ (matrixInProof_142 E s e) = 1 := by
    conv_lhs => rw [← LinearMap.toMatrix'_toLin' (intMatrixCast ℚ (matrixInProof_142 E s e))]
    rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  calc x = arithmeticAction A.M.W (LinearMap.toMatrix' g * intMatrixCast ℚ (matrixInProof_142 E s e)) x := by rw [hst]; simp
    _ = arithmeticAction A.M.W (LinearMap.toMatrix' g) (arithmeticAction A.M.W (intMatrixCast ℚ (matrixInProof_142 E s e)) x) := arithmeticActionIdentity _ _ _
    _ = 0 := by rw [hx, map_zero]


theorem matrixInProof_536 (hk : 1 ≤ k) (he : 2 * ∑ v, s v + 1 ≤ e) :
    StepLogCondition_2 (intMatrixCast ℚ (matrixInProof_142 E s e)) ((2 * E.H) ^ (e + ∑ v, s v - 1)) := by
  have hNormLeX : ∀ v a b, |E.existsIsUnitFactorial v a b| ≤ (E.H : ℤ) := by
    intro v a b
    have h1 : (E.existsIsUnitFactorial v a b).natAbs ≤ maxEntryNatAbs (E.existsIsUnitFactorial v) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.existsIsUnitFactorial v p.1 p.2).natAbs) (Finset.mem_univ (a, b))
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1.trans (E.bound v)
  have hH : (1 : ℤ) ≤ E.H := by
    by_contra hH
    have hz : ∀ a b, E.existsIsUnitFactorial ⟨0, hk⟩ a b = 0 := fun a b => abs_nonpos_iff.1 ((hNormLeX _ a b).trans (by omega))
    have := E.one ⟨0, hk⟩
    rw [Matrix.det_fin_two, hz, hz, hz, hz] at this
    simp at this
  have h1 : ∀ v a, |(reflectMul_3 E v a).1| ≤ E.H := fun v a => hNormLeX v a 0
  have h2 : ∀ v a, |(reflectMul_3 E v a).2| ≤ E.H := fun v a => hNormLeX v a 1
  have honeImpl : ∀ m, |(1 : ℤ[X]).coeff m| ≤ 1 := fun m => by
    rw [coeff_one]
    split_ifs <;> simp
  have hLogEqLogLeLog_2 : (1 : ℤ) ≤ 2 * E.H := by omega
  have hint : ∀ r c, |matrixInProof_142 E s e r c| ≤ (2 * (E.H : ℤ)) ^ (e + ∑ v, s v - 1) := by
    intro r c
    rcases c with j | p
    · simp only [matrixInProof_142, Sum.elim_inl, coeff_mul_X_pow']
      split_ifs
      · have := coeffInductionOn Finset.univ (fun v => reflectMul_3 E v 0) s (fun v => h1 v 0)
          (fun v => h2 v 0) honeImpl (r - j)
        rw [mul_one, mul_one] at this
        exact this.trans (pow_le_pow_right₀ hLogEqLogLeLog_2 (by omega))
      · simp only [abs_zero]
        positivity
    · have hp : ∀ m, |(∏ u ∈ Finset.univ.erase p.1, natDegreeLinearLe (reflectMul_3 E u 0) ^ (3 * s u)).coeff m| ≤
          (2 * (E.H : ℤ)) ^ (∑ u ∈ Finset.univ.erase p.1, 3 * s u) := fun m => by
        simpa using coeffInductionOn (Finset.univ.erase p.1) (fun v => reflectMul_3 E v 0)
          (fun u => 3 * s u) (fun v => h1 v 0) (fun v => h2 v 0) honeImpl m
      have hq := coeffLePow_6 (h1 p.1 1) (h2 p.1 1) hp (reflectMul_2 s e p.1 - p.2)
      have hl := coeffLePow_6 (h1 p.1 0) (h2 p.1 0) hq p.2 r
      simp only [matrixInProof_142, Sum.elim_inr, supportCoeff_4, mul_assoc]
      rw [← univEqSum he p, pow_add, pow_add, mul_assoc]
      exact hl
  intro r c
  simp only [intMatrixCast, Matrix.map_apply, Rat.cast_intCast]
  exact_mod_cast hint r c

end IsHomogeneousEvalCondition_4

end NatDegreeMulLeReflectMulTheory

end ZeroFreeHalfPlane
