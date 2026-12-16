module

public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.GradedFamily

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace submoduleInProof_28
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem degreeLtE {f : K[X]} {e : ℕ} (h : f.natDegree < e) : f.degree < e :=
  degree_le_natDegree.trans_lt (by exact_mod_cast h)

theorem degreeLtE_5 {f : K[X]} {e : ℕ} (h : f ≠ 0 → f.natDegree < e) : f.degree < e := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · exact degreeLtE (h hf)

theorem degreeStrictBound {u f : K[X]} {e m e' : ℕ} (hu : u.natDegree ≤ m) (hf : f.degree < e)
    (h : e + m ≤ e') :
    (u * f).degree < e' := by
  refine degreeLtE_5 fun h0 => ?_
  have := (natDegree_lt_iff_degree_lt (right_ne_zero_of_mul h0)).2 hf
  have := natDegree_mul_le (p := u) (q := f)
  omega

theorem degreeLtE_2 {i e : ℕ} (h : i < e) : (X ^ i : K[X]).degree < e :=
  degreeLtE (by rw [natDegree_X_pow]; exact h)

theorem natDegreeLeOne_2 (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : (rowPolynomial g i).natDegree ≤ 1 :=
  natDegree_linear_le

theorem natDegreeLeN (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) (n : ℕ) :
    (rowPolynomial g i ^ n).natDegree ≤ n :=
  by simpa using natDegree_pow_le_of_le n (natDegreeLeOne_2 g i)

def linearIndependentMemSubmodule (g : Matrix (Fin 2) (Fin 2) K) (e j : ℕ) : K[X] := rowPolynomial g 0 ^ j * rowPolynomial g 1 ^ (e - 1 - j)

theorem degreeLtSub (g : Matrix (Fin 2) (Fin 2) K) {e j : ℕ} (h : j < e) :
    (rowPolynomial g 1 ^ (e - 1 - j)).degree < (e - j : ℕ) :=
  degreeLtE ((natDegreeLeN g 1 _).trans_lt (by omega))

theorem degreeLtE_4 (g : Matrix (Fin 2) (Fin 2) K) {e j : ℕ} (h : j < e) : (linearIndependentMemSubmodule g e j).degree < e :=
  degreeStrictBound (natDegreeLeN g 0 j) (degreeLtSub g h) (by omega)

theorem sumIdentity_290 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {f : K[X]}
    (hf : f.degree < e) :
    ∃ c : Fin e → K, f = ∑ j, c j • linearIndependentMemSubmodule g e j := by
  classical
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (matrixNeZero_2 hg e)))
    fun i : Fin e => f.coeff i
  refine ⟨c, ext fun n => ?_⟩
  rw [finsetSum_coeff]
  simp only [coeff_smul, smul_eq_mul]
  by_cases hn : n < e
  · simp [← congrFun hc ⟨n, hn⟩, Matrix.mulVec, dotProduct, symPowMatrix, linearIndependentMemSubmodule, mul_comm]
  · have hn : (e : WithBot ℕ) ≤ n := by exact_mod_cast not_lt.1 hn
    simp [coeff_eq_zero_of_degree_lt (hf.trans_le hn),
      fun j : Fin e => coeff_eq_zero_of_degree_lt ((degreeLtE_4 g j.2).trans_le hn)]

def inlIdentity (e : ℕ) (f : K[X]) (w : M.W) : Fin e → M.W := fun r => f.coeff r • w
def matrixInProof_279 (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) : Matrix (Fin e') (Fin e) K :=
  fun r i => (T (X ^ (i : ℕ))).coeff r

theorem inlIdentityIff (e : ℕ) (c : K) (f : K[X]) (w : M.W) : inlIdentity e (c • f) w = c • inlIdentity e f w := by
  funext r
  simp [inlIdentity, mul_smul]

theorem inlIdentityIdentity_9 {J : Type*} (s : Finset J) (e : ℕ) (f : J → K[X]) (w : M.W) :
    inlIdentity e (∑ j ∈ s, f j) w = ∑ j ∈ s, inlIdentity e (f j) w := by
  funext r
  simp [inlIdentity, finsetSum_coeff, Finset.sum_smul]

theorem matrixIdentity_180 (u : K[X]) (e e' : ℕ) : polyMulMatrix u e e' = matrixInProof_279 (LinearMap.mulLeft K u) e e' := rfl

theorem coeffIdentity_55 (T : K[X] →ₗ[K] K[X]) {e : ℕ} {f : K[X]} (hf : f.degree < e) (r : ℕ) :
    ∑ i : Fin e, (T (X ^ (i : ℕ))).coeff r * f.coeff i = (T f).coeff r := by
  by_cases h0 : f = 0
  · simp [h0]
  have hn := (natDegree_lt_iff_degree_lt h0).2 hf
  conv_rhs => rw [as_sum_range' f e hn]
  simp [finsetSum_coeff, Finset.sum_range, ← smul_X_eq_monomial, mul_comm]

theorem arithmeticActionEqInlIdentity (T : K[X] →ₗ[K] K[X]) {e : ℕ} (e' : ℕ) {f : K[X]} (hf : f.degree < e)
    (w : M.W) :
    arithmeticAction M.W (matrixInProof_279 T e e') (inlIdentity e f w) = inlIdentity e' (T f) w := by
  funext r
  simp only [arithmeticActionEqSum, matrixInProof_279, inlIdentity, smul_smul, ← Finset.sum_smul, coeffIdentity_55 T hf]

theorem matrixIdentity_164 (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ)
    (h : ∀ i < e, (T (X ^ i)).degree < e') :
    matrixInProof_279 S e' e'' * matrixInProof_279 T e e' = matrixInProof_279 (S ∘ₗ T) e e'' := by
  ext r i
  simp only [Matrix.mul_apply, matrixInProof_279, LinearMap.comp_apply]
  exact coeffIdentity_55 S (h i i.2) r

theorem matrixIdentity_367 (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ)
    (h : ∀ i < e, (T (X ^ i)).degree < e')
    (A : M.Sub (Fin e)) :
    (A.map (matrixInProof_279 T e e')).map (matrixInProof_279 S e' e'') = A.map (matrixInProof_279 (S ∘ₗ T) e e'') := by
  rw [SubmoduleSystem.Sub.hIdentity, matrixIdentity_164 S T e'' h]

theorem eIdentity_13 (u v : K[X]) {e e' : ℕ} (e'' : ℕ) (h : e + u.natDegree ≤ e')
    (A : M.Sub (Fin e)) :
    (A.map (polyMulMatrix u e e')).map (polyMulMatrix v e' e'') = A.map (polyMulMatrix (v * u) e e'') := by
  simp only [matrixIdentity_180]
  rw [matrixIdentity_367 _ _ e'' fun i hi => degreeStrictBound le_rfl (degreeLtE_2 hi) h]
  congr 2
  exact LinearMap.ext fun p => by simp

theorem matrixEqOne_23 (e : ℕ) : matrixInProof_279 (LinearMap.id : K[X] →ₗ[K] K[X]) e e = 1 := by
  ext r i
  simp [matrixInProof_279, Matrix.one_apply, coeff_X_pow, Fin.val_inj]

theorem matrixIdentity_343 {J : Type*} (s : Finset J) (T : J → K[X] →ₗ[K] K[X]) (e e' : ℕ) :
    matrixInProof_279 (∑ j ∈ s, T j) e e' = ∑ j ∈ s, matrixInProof_279 (T j) e e' := by
  ext r i
  simp [matrixInProof_279, Matrix.sum_apply, LinearMap.sum_apply, finsetSum_coeff]

theorem arithmeticActionIdentity_44 {ι κ J : Type} [Fintype ι] (s : Finset J) (t : J → Matrix κ ι K) (x : ι → M.W) :
    arithmeticAction M.W (∑ j ∈ s, t j) x = ∑ j ∈ s, arithmeticAction M.W (t j) x := by
  ext k
  simp only [arithmeticActionEqSum, Finset.sum_apply, Matrix.sum_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem arithmeticActionEqInlIdentity_2 (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) (x : Fin e → M.W) :
    arithmeticAction M.W (symPowMatrix g e) x = ∑ i : Fin e, inlIdentity e (linearIndependentMemSubmodule g e i) (x i) := by
  funext r
  rw [arithmeticActionEqSum, Finset.sum_apply]
  rfl

def maximalIdealMembership (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) (e : ℕ) : M.Sub (Fin e) :=
  (piSubspace fun j : Fin e => A j).map (symPowMatrix g e)

theorem submoduleSystemSubGt_2 (A : ℕ → M.Sub Unit) (e : ℕ) : maximalIdealMembership 1 A e = piSubspace fun j : Fin e => A j := by
  simp only [maximalIdealMembership, matrixEqOne_3, SubmoduleSystem.Sub.matrixEqS]

theorem inlIdentityMembership_2 (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) {e j : ℕ} (hj : j < e)
    {w : M.W}
    (hw : (fun _ => w) ∈ (A j).1) : inlIdentity e (linearIndependentMemSubmodule g e j) w ∈ (maximalIdealMembership g A e).1 := by
  classical
  rw [maximalIdealMembership, SubmoduleSystem.Sub.specIffTop]
  refine ⟨Pi.single (⟨j, hj⟩ : Fin e) w, (iffEquivIdentity _ _).2 fun i => ?_, ?_⟩
  · rcases eq_or_ne i ⟨j, hj⟩ with rfl | hi
    · simpa using hw
    · convert (A i).1.zero_mem using 1
      exact funext fun _ => by simp [Pi.single_eq_of_ne hi]
  · rw [arithmeticActionEqInlIdentity_2, Fintype.sum_eq_single (⟨j, hj⟩ : Fin e)]
    · simp
    exact fun i hi => funext fun r => by simp [inlIdentity, Pi.single_eq_of_ne hi]

theorem inlIdentityMembership {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit)
    {e i : ℕ} {w : M.W}
    (hw : ∀ r, i ≤ r → (fun _ => w) ∈ (A r).1) {f : K[X]} (hf : f.degree < (e - i : ℕ)) :
    inlIdentity e (rowPolynomial g 0 ^ i * f) w ∈ (maximalIdealMembership g A e).1 := by
  obtain ⟨c, rfl⟩ := sumIdentity_290 hg hf
  rw [Finset.mul_sum, inlIdentityIdentity_9]
  refine (maximalIdealMembership g A e).1.sum_mem fun k _ => ?_
  have hk : i + k < e := by have := k.2; omega
  have hb : rowPolynomial g 0 ^ i * (c k • linearIndependentMemSubmodule g (e - i) k) = c k • linearIndependentMemSubmodule g e (i + k) := by
    simp only [mul_smul_comm, linearIndependentMemSubmodule, ← mul_assoc, ← pow_add,
      show e - i - 1 - (k : ℕ) = e - 1 - (i + k) by omega]
  rw [hb, inlIdentityIff]
  exact (maximalIdealMembership g A e).1.smul_mem _ (inlIdentityMembership_2 g A hk (hw _ (Nat.le_add_right i k)))

theorem matrixLeB_2 (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) (T : K[X] →ₗ[K] K[X])
    {e e' : ℕ}
    {B : M.Sub (Fin e')}
    (h : ∀ i < e, ∀ w, (fun _ => w) ∈ (A i).1 → inlIdentity e' (T (linearIndependentMemSubmodule g e i)) w ∈ B.1) :
    (maximalIdealMembership g A e).map (matrixInProof_279 T e e') ≤ B := by
  rw [maximalIdealMembership, SubmoduleSystem.Sub.hIdentity, SubmoduleSystem.Sub.comapSubmoduleIff, SubmoduleSystem.Sub.iffIffConst]
  intro x hx
  rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, arithmeticActionIdentity, arithmeticActionEqInlIdentity_2, map_sum]
  refine B.1.sum_mem fun i _ => ?_
  rw [arithmeticActionEqInlIdentity T e' (degreeLtE_4 g i.2)]
  exact h i i.2 _ ((iffEquivIdentity _ x).1 hx i)

theorem matrixBound_27 (g : Matrix (Fin 2) (Fin 2) K) {g' : Matrix (Fin 2) (Fin 2) K}
    (hg' : g'.det ≠ 0)
    {A A' : ℕ → M.Sub Unit} (T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (σ : ℕ → ℕ)
    (hA : ∀ i r, σ i ≤ r → A i ≤ A' r)
    (h : ∀ i < e, ∃ f : K[X], f.degree < (e' - σ i : ℕ) ∧ T (linearIndependentMemSubmodule g e i) = rowPolynomial g' 0 ^ σ i * f) :
    (maximalIdealMembership g A e).map (matrixInProof_279 T e e') ≤ maximalIdealMembership g' A' e' := by
  refine matrixLeB_2 g A T fun i hi w hw => ?_
  obtain ⟨f, hf, hT⟩ := h i hi
  rw [hT]
  exact inlIdentityMembership hg' A' (fun r hr => SubmoduleSystem.Sub.iffIffConst.1 (hA i r hr) hw) hf

private theorem matrixEqOne_130 (e : ℕ) : polyMulMatrix (1 : K[X]) e e = 1 := by
  rw [matrixIdentity_180, LinearMap.mulLeft_one, matrixEqOne_23]

private theorem matrixLeAdd_6 {a : GradedFamily M} {v : K[X]} (hvImpl : v.natDegree ≤ 1)
    (h : ∀ n, (a n).map (polyMulMatrix v n (n + 1)) ≤ a (n + 1)) (e d : ℕ) :
    (a e).map (polyMulMatrix (v ^ d) e (e + d)) ≤ a (e + d) := by
  induction d with
  | zero => rw [pow_zero, add_zero, matrixEqOne_130, SubmoduleSystem.Sub.matrixEqS]
  | succ d ih =>
    have := natDegree_pow_le_of_le d hvImpl
    rw [pow_succ', ← eIdentity_13 (e' := e + d) _ _ _ (by omega)]
    exact (SubmoduleSystem.Sub.monoIdentity _ ih).trans (h _)

theorem leInductionBaseLe_2 {a : GradedFamily M} (h : a.FamIsSaturatedCondition) {e e' : ℕ} (he : e ≤ e') :
    (a e).map (polyMulMatrix 1 e e') ≤ a e' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  simpa using matrixLeAdd_6 (v := 1) (by simp) (fun n => by simpa [matrixIdentity_30] using h 0 1 n) e d

theorem powBoundInProof_881 {a : GradedFamily M} (h : a.FamIsSaturatedCondition) (i : ℕ) {e e' : ℕ} (he : e + i ≤ e') :
    (a e).map (polyMulMatrix (X ^ i) e e') ≤ a e' := by
  rw [← one_mul (X ^ i : K[X]), ← eIdentity_13 (e' := e + i) _ _ _ (by simp)]
  exact (SubmoduleSystem.Sub.monoIdentity _ (matrixLeAdd_6 natDegree_X_le
    (fun n => by simpa [matrixIdentity_30] using h 1 0 n) e i)).trans (leInductionBaseLe_2 h he)

theorem rangeNatDegreeLe {a : GradedFamily M} (h : a.FamIsSaturatedCondition) {u : K[X]} {e e' : ℕ} (he : e + u.natDegree ≤ e') :
    (a e).map (polyMulMatrix u e e') ≤ a e' := by
  have hdec : polyMulMatrix u e e' =
      ∑ k ∈ Finset.range (u.natDegree + 1), u.coeff k • polyMulMatrix (X ^ k) e e' := by
    ext r i
    simp only [polyMulMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    conv_lhs => rw [u.as_sum_range_C_mul_X_pow]
    simp only [Finset.sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul]
  rw [SubmoduleSystem.Sub.comapSubmoduleIff, SubmoduleSystem.Sub.iffIffConst]
  intro x hx
  rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, hdec, arithmeticActionIdentity_44]
  refine (a e').1.sum_mem fun k hk => ?_
  rw [actIdentity]
  refine (a e').1.smul_mem _
    (SubmoduleSystem.Sub.iffIffConst.1 (powBoundInProof_881 h k ?_) (SubmoduleSystem.Sub.specIffTop.2 ⟨x, hx, rfl⟩))
  have := Finset.mem_range.1 hk
  omega

end submoduleInProof_28
end BinaryForms
end ArithmeticProofFramework
