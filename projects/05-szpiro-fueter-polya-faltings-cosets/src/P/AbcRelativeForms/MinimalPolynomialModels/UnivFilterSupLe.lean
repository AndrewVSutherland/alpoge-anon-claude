module
public import P.AbcRelativeForms.MinimalPolynomialModels.MonotoneConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide
open MvPolynomial IntermediateField Equiv

section Pivot
open scoped Matrix
variable {K : Type} [Field K] {s : ℕ}

def matrixInProof_226 (r : Fin s → Fin s → K) (π : Perm (Fin s)) (k : ℕ) : Matrix (Fin s) (Fin s) K :=
  Matrix.of fun b => if b.val < k then r (π b) else Pi.single b 1

theorem submatrixNeZero_6 {M : Matrix (Fin s) (Fin s) K} (σ : Perm (Fin s)) (h : M.det ≠ 0) :
    (M.submatrix σ id).det ≠ 0 := by
  rw [Matrix.det_permute]
  rcases Int.units_eq_one_or (Perm.sign σ) with hσ | hσ <;> simp [hσ, h]

theorem matrixNeZero_60 (r : Fin s → Fin s → K) (π : Perm (Fin s)) {k : ℕ} (hk : k < s)
    (h : ∀ k', k + 1 ≤ k' → (matrixInProof_226 r π k').det ≠ 0) :
    ∃ π' : Perm (Fin s), ∀ k', k ≤ k' → (matrixInProof_226 r π' k').det ≠ 0 := by
  classical
  obtain ⟨kkImpl, hkkImpl⟩ : ∃ kkImpl : Fin s, kkImpl.val = k := ⟨⟨k, hk⟩, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin s) (Fin s) K, M = matrixInProof_226 r π (k + 1) := ⟨_, rfl⟩
  have hM0Impl : M.det ≠ 0 := hM ▸ h (k + 1) le_rfl
  obtain ⟨x, hx⟩ : ∃ x : Fin s → K, x = Pi.single kkImpl 1 := ⟨_, rfl⟩
  have hsum : ∑ b, (x ᵥ* M⁻¹) b • M b = x := by
    have h1 : (x ᵥ* M⁻¹) ᵥ* M = x := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM0Impl), Matrix.vecMul_one]
    conv_rhs => rw [← h1]
    ext j
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
  obtain ⟨a, hak, hca⟩ : ∃ a : Fin s, a.val < k + 1 ∧ (x ᵥ* M⁻¹) a ≠ 0 := by
    by_contra hno
    push Not at hno
    have h1 := congrFun hsum kkImpl
    rw [Finset.sum_apply] at h1
    have h0 : ∑ b, ((x ᵥ* M⁻¹) b • M b) kkImpl = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : b.val < k + 1
      · simp [hno b hb]
      · have hbkImpl : kkImpl ≠ b := by rintro rfl; omega
        have hMb : M b kkImpl = 0 :=     by
          rw [hM, matrixInProof_226, Matrix.of_apply, ite_eq_right hb, Pi.single_apply, ite_eq_right hbkImpl]
        rw [Pi.smul_apply, hMb, smul_zero]
    rw [h0, hx, Pi.single_eq_same] at h1
    exact zero_ne_one h1
  have hdetImpl : (M.updateRow a x).det = (x ᵥ* M⁻¹) a * M.det := by
    conv_lhs => rw [← hsum]
    rw [Matrix.det_updateRow_sum, smul_eq_mul]
  have hswap : ∀ k', k + 1 ≤ k' →
      matrixInProof_226 r (π * swap a kkImpl) k' = (matrixInProof_226 r π k').submatrix (swap a kkImpl) id := by
    intro k' hk'
    ext b j
    simp only [matrixInProof_226, Matrix.submatrix_apply, Matrix.of_apply, Perm.mul_apply, id]
    by_cases hb : b.val < k'
    · have hsbImpl : (swap a kkImpl b).val < k' := by
        rcases eq_or_ne b a with h1 | h1
        · rw [h1, swap_apply_left]; omega
        rcases eq_or_ne b kkImpl with h2 | h2
        · rw [h2, swap_apply_right]; omega
        · rw [swap_apply_of_ne_of_ne h1 h2]; exact hb
      simp [hb, hsbImpl]
    · have h1 : b ≠ a := by rintro rfl; omega
      have h2 : b ≠ kkImpl := by rintro rfl; omega
      rw [swap_apply_of_ne_of_ne h1 h2]
  have hsub : matrixInProof_226 r (π * swap a kkImpl) k = (M.updateRow a x).submatrix (swap a kkImpl) id := by
    ext b j
    simp only [matrixInProof_226, Matrix.submatrix_apply, Matrix.of_apply, Perm.mul_apply, id, Matrix.updateRow_apply]
    rcases eq_or_ne b kkImpl with rfl | hbkImpl
    · simp [hkkImpl, hx]
    rcases eq_or_ne b a with rfl | hba
    · have hbv : b.val < k := by
        have : b.val ≠ k := fun e => hbkImpl (Fin.ext (e.trans hkkImpl.symm))
        omega
      simp [hbv, hM, matrixInProof_226, Ne.symm hbkImpl, hkkImpl]
    · have hbv : b.val ≠ k := fun e => hbkImpl (Fin.ext (e.trans hkkImpl.symm))
      rw [swap_apply_of_ne_of_ne hba hbkImpl]
      simp only [hba, ite_false, hM, matrixInProof_226, Matrix.of_apply]
      by_cases hb : b.val < k
      · simp [hb, show b.val < k + 1 by omega]
      · simp [hb, show ¬ b.val < k + 1 by omega]
  refine ⟨π * swap a kkImpl, fun k' hk' => ?_⟩
  rcases eq_or_lt_of_le hk' with rfl | hlt
  · rw [hsub]
    exact submatrixNeZero_6 _ (by rw [hdetImpl]; exact mul_ne_zero hca hM0Impl)
  · rw [hswap k' hlt]
    exact submatrixNeZero_6 _ (h k' hlt)

theorem matrixNeZero_82 (r : Fin s → Fin s → K) (hr : (Matrix.of r).det ≠ 0) :
    ∃ π : Perm (Fin s), ∀ k, (matrixInProof_226 r π k).det ≠ 0 := by
  have key : ∀ m ≤ s, ∃ π : Perm (Fin s), ∀ k', s - m ≤ k' → (matrixInProof_226 r π k').det ≠ 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨1, fun k' hk' => ?_⟩
      have hr' : matrixInProof_226 r 1 k' = Matrix.of r := by
        ext b j
        have := b.isLt
        simp [matrixInProof_226, show b.val < k' by omega]
      rw [hr']
      exact hr
    | succ m ih =>
      intro hm
      obtain ⟨π, hπ⟩ := ih (by omega)
      exact matrixNeZero_60 r π (k := s - (m + 1)) (by omega) fun k' hk' => hπ k' (by omega)
  obtain ⟨π, hπ⟩ := key s le_rfl
  exact ⟨π, fun k => hπ k (by omega)⟩

end Pivot

section Frames
variable {s : ℕ} {subringMvPolynomial : Type}

def arithmeticSubmoduleMatrix_85 (k : ℕ) (β : Fin s → Option subringMvPolynomial) : Fin s → Option subringMvPolynomial := fun i => if i.val < k then β i else none

def univFilter_57 (β : Fin s → Option subringMvPolynomial) : ℕ :=
  (Finset.univ.filter fun i => (β i).isSome).sup fun i => i.val + 1

def univFilterSupLe (hs : 0 < s) (β : Fin s → Option subringMvPolynomial) : Fin s :=
  ⟨univFilter_57 β - 1, by
    have : univFilter_57 β ≤ s := Finset.sup_le fun i _ => i.isLt
    omega⟩

theorem noneIdentity {β : Fin s → Option subringMvPolynomial} {i : Fin s} (h : univFilter_57 β ≤ i.val) : β i = none := by
  by_contra hNeInProof
  have : i.val + 1 ≤ univFilter_57 β :=
    Finset.le_sup (f := fun i : Fin s => i.val + 1)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, Option.isSome_iff_ne_none.2 hNeInProof⟩)
  omega

theorem noneDistinct_2 (hs : 0 < s) {β : Fin s → Option subringMvPolynomial} (h : ∃ i, β i ≠ none) :
    β (univFilterSupLe hs β) ≠ none := by
  obtain ⟨i, hi⟩ := h
  have hNeInProof : (Finset.univ.filter fun i => (β i).isSome).Nonempty :=
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, Option.isSome_iff_ne_none.2 hi⟩⟩
  obtain ⟨j, hj, hjs⟩ := Finset.exists_mem_eq_sup _ hNeInProof fun i : Fin s => i.val + 1
  have hlj : univFilterSupLe hs β = j := Fin.ext (by simp [univFilterSupLe, univFilter_57, hjs])
  rw [hlj]
  exact Option.isSome_iff_ne_none.1 (Finset.mem_filter.1 hj).2

theorem updateEqMin (hs : 0 < s) (β : Fin s → Option subringMvPolynomial) (k : ℕ) :
    arithmeticSubmoduleMatrix_85 k (Function.update β (univFilterSupLe hs β) none) = arithmeticSubmoduleMatrix_85 (min k (univFilterSupLe hs β).val) β := by
  funext i
  simp only [arithmeticSubmoduleMatrix_85]
  by_cases hi : i = univFilterSupLe hs β
  · subst hi
    simp
  rw [Function.update_of_ne hi]
  have hvImpl : i.val ≠ (univFilterSupLe hs β).val := fun e => hi (Fin.ext e)
  have hp : (univFilterSupLe hs β).val = univFilter_57 β - 1 := rfl
  by_cases hlt : i.val < (univFilterSupLe hs β).val
  · by_cases hk : i.val < k
    · simp [hk, show i.val < min k (univFilterSupLe hs β).val by omega]
    · simp [hk, show ¬ i.val < min k (univFilterSupLe hs β).val by omega]
  · have hnone : β i = none := noneIdentity (by omega)
    simp [hnone, show ¬ i.val < min k (univFilterSupLe hs β).val by omega]

theorem isLtEq {k : ℕ} (hk : s ≤ k) (β : Fin s → Option subringMvPolynomial) : arithmeticSubmoduleMatrix_85 k β = β := by
  funext i
  simp [arithmeticSubmoduleMatrix_85, show i.val < k by have := i.isLt; omega]

variable {K : intermediateFieldInProof_17 s}

theorem elimEqUpdate_3 (v : subringMvPolynomial → K) (β : Fin s → Option subringMvPolynomial) (p : Fin s) :
    elimInProof_37 v (Function.update β p none) = Function.update (elimInProof_37 v β) p (algebraMapMvPolynomial K p) := by
  funext i
  by_cases hi : i = p
  · subst hi
    simp [elimInProof_37]
  · simp [elimInProof_37, Function.update_of_ne hi]

theorem detEqOne_16 (𝒟 : IntermediateFieldDerivationCoordData K) (v : subringMvPolynomial → K) : 𝒟.det (elimInProof_37 v fun _ => none) = 1 := by
  have h : (Matrix.of fun a i => 𝒟.D i (elimInProof_37 v (fun _ : Fin s => (none : Option subringMvPolynomial)) a)) = 1 := by
    ext a i
    simp [elimInProof_37, 𝒟.coord, Matrix.one_apply, eq_comm]
  unfold IntermediateFieldDerivationCoordData.det
  rw [h, Matrix.det_one]

theorem derivationMvPolynomial_11 {X b : ℕ} (hX : 2 ≤ X) (hb : 1 ≤ b) (i : Fin s) : ArithmeticSubmoduleMatrixCondition X b (algebraMapMvPolynomial K i) := by
  have hAlgebraMapIdentity_10 : ∀ r : ℝ, 1 ≤ r → (1 : ℝ) ≤ X * r := fun r hr => by
    have : (2 : ℝ) ≤ X := by exact_mod_cast hX
    nlinarith
  have hcoe : ((derivationInProof_4 (MvPolynomial.X i) : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) =
      algebraMap (fractionRingAlgebraicClosure s) (algebraicClosureIntegralClosure s) (algebraMap (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s) (MvPolynomial.X i)) := by
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  refine ⟨derivationInProof_4 (MvPolynomial.X i), 1, ?_, ?_, ?_, ?_, one_ne_zero, ?_⟩
  · rw [hcoe]
    exact K.algebraMap_mem _
  · simp
  · intro χ r hr hχ
    calc ‖χ (derivationInProof_4 (MvPolynomial.X i))‖ ≤ r := hχ i
      _ ≤ X * r := by
        have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
        nlinarith [mul_nonneg (sub_nonneg.2 hX2) (sub_nonneg.2 hr)]
      _ ≤ (X * r) ^ b := le_self_pow₀ (hAlgebraMapIdentity_10 r hr) (by omega)
  · intro χ r hr _
    rw [map_one, norm_one]
    exact one_le_pow₀ (hAlgebraMapIdentity_10 r hr)
  · rw [hcoe, OneMemClass.coe_one, mul_one]
    rfl

end Frames

theorem matrixEqAeval_10 (hC : DerivationMvPolynomialCondition_2) {F : Type} [Field F] {s : ℕ} (D : Fin s → Derivation ℤ F F)
    (u : Fin s → F) (t : F) (p : Fin s) (P : MvPolynomial (Option (Fin s)) ℤ)
    (hP : aeval (fun o => o.elim t u) P = 0) :
    (Matrix.of fun a i => D i (Function.update u p t a)).det * aeval (fun o => o.elim t u) (pderiv none P) =
      -(aeval (fun o => o.elim t u) (pderiv (some p) P) * (Matrix.of fun a i => D i (u a)).det) := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin s) (Fin s) F, M = Matrix.of fun a i => D i (u a) := ⟨_, rfl⟩
  have mulLeAdd : aeval (fun o => o.elim t u) (pderiv none P) • (fun i => D i t) =
      ∑ a, (-aeval (fun o => o.elim t u) (pderiv (some a) P)) • M a := by
    funext i
    have h := hC F (Option (Fin s)) (D i) (fun o => o.elim t u) P
    rw [hP, map_zero, Fintype.sum_option] at h
    simp only [Option.elim_none, Option.elim_some] at h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hM, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib]
    linear_combination -h
  have hupd : (Matrix.of fun a i => D i (Function.update u p t a)) = M.updateRow p (fun i => D i t) := by
    ext a i
    by_cases ha : a = p
    · subst ha
      simp [Matrix.updateRow_apply]
    · simp [Matrix.updateRow_apply, ha, hM]
  have hsum := Matrix.det_updateRow_sum M p fun a => -aeval (fun o => o.elim t u) (pderiv (some a) P)
  rw [hupd, ← hM, mul_comm (Matrix.det _), ← Matrix.det_updateRow_smul, mulLeAdd, hsum, smul_eq_mul]
  ring

theorem univFilter_47 (G : ℕ → ℕ) (hC : DerivationMvPolynomialCondition_2) (hE : MinpolyNatDegreeCondition_2 G) : MinpolyNatDegreeCondition G := by
  classical
  intro X b s subringMvPolynomial _ _ Θ 𝒟 v hX hs hsbImpl hΘ hdegImpl hvImpl
  have hb1 : 1 ≤ b := by omega
  set S : Finset (Fin s → Option subringMvPolynomial) :=
    Finset.univ.filter fun β => ∀ k, 𝒟.det (elimInProof_37 v (arithmeticSubmoduleMatrix_85 k β)) ≠ 0 with hS
  have hmem : ∀ β, β ∈ S ↔ ∀ k, 𝒟.det (elimInProof_37 v (arithmeticSubmoduleMatrix_85 k β)) ≠ 0 := fun β => by simp [hS]
  have hIsSomeIffNeNone : (fun _ => none) ∈ S := (hmem _).2 fun k => by
    have h0 : arithmeticSubmoduleMatrix_85 k (fun _ : Fin s => (none : Option subringMvPolynomial)) = fun _ => none := by
      funext i
      simp [arithmeticSubmoduleMatrix_85]
    rw [h0, detEqOne_16]
    exact one_ne_zero
  have hPMemUniv : ∀ β ∈ S, Function.update β (univFilterSupLe hs β) none ∈ S := fun β hβ => (hmem _).2 fun k => by
    rw [updateEqMin]
    exact (hmem β).1 hβ _
  have hDetDistinct_7 : ∀ β ∈ S, 𝒟.det (elimInProof_37 v β) ≠ 0 := fun β hβ => by
    have h := (hmem β).1 hβ s
    rwa [isLtEq le_rfl] at h
  let root : S := ⟨fun _ => none, hIsSomeIffNeNone⟩
  let pos : S → Fin s := fun β => univFilterSupLe hs β.1
  let par : S → S := fun β => ⟨Function.update β.1 (univFilterSupLe hs β.1) none, hPMemUniv β.1 β.2⟩
  have hValuationIdentity : ∀ (β : S) (o : Option (Fin s)), ArithmeticSubmoduleMatrixCondition X b (o.elim (algebraMapMvPolynomial _ (pos β)) (elimInProof_37 v β.1)) := by
    intro β o
    rcases o with _ | i
    · exact derivationMvPolynomial_11 hX hb1 _
    · show ArithmeticSubmoduleMatrixCondition X b (elimInProof_37 v β.1 i)
      unfold elimInProof_37
      rcases β.1 i with _ | σ
      · exact derivationMvPolynomial_11 hX hb1 _
      · exact hvImpl σ
  have hrel : ∀ β : S, ∃ P : MvPolynomial (Option (Fin s)) ℤ, MatrixDerivationCondition X (G b) P ∧ (β ≠ root →
      aeval (fun o => o.elim (algebraMapMvPolynomial _ (pos β)) (elimInProof_37 v β.1)) P = 0 ∧
      aeval (fun o => o.elim (algebraMapMvPolynomial _ (pos β)) (elimInProof_37 v β.1)) (pderiv none P) ≠ 0 ∧
      aeval (fun o => o.elim (algebraMapMvPolynomial _ (pos β)) (elimInProof_37 v β.1)) (pderiv (some (pos β)) P) ≠ 0) := by
    intro β
    by_cases hβ : β = root
    · exact ⟨0, by simp [MatrixDerivationCondition, supportCoeff], fun h => absurd hβ h⟩
    · have hupImpl : 𝒟.det (Function.update (elimInProof_37 v β.1) (pos β) (algebraMapMvPolynomial _ (pos β))) ≠ 0 := by
        rw [← elimEqUpdate_3]
        exact hDetDistinct_7 _ (par β).2
      obtain ⟨P, hPs, hP0, hSumMemRange, hPp⟩ := hE X b s Θ 𝒟 (fun o => o.elim (algebraMapMvPolynomial _ (pos β)) (elimInProof_37 v β.1))
        (pos β) hX hsbImpl hΘ hdegImpl (hValuationIdentity β) (hDetDistinct_7 _ β.2) hupImpl
      exact ⟨P, hPs, fun _ => ⟨hP0, hSumMemRange, hPp⟩⟩
  choose P hPs hMvPolynomialIdentity_21 using hrel
  refine ⟨S, root, par, pos, P, rfl, fun β => ⟨hDetDistinct_7 _ β.2, hPs β⟩, fun β hβ => ?_, fun H hH => ?_⟩
  · obtain ⟨hP0, hSumMemRange, hPp⟩ := hMvPolynomialIdentity_21 β hβ
    have hNeInProof : ∃ i, β.1 i ≠ none := by
      by_contra hallImpl
      push Not at hallImpl
      exact hβ (Subtype.ext (funext hallImpl))
    refine ⟨noneDistinct_2 hs hNeInProof, rfl, hP0, hSumMemRange, hPp, ?_⟩
    have h := matrixEqAeval_10 hC 𝒟.D (elimInProof_37 v β.1) (algebraMapMvPolynomial _ (pos β)) (pos β) (P β) hP0
    rw [← elimEqUpdate_3] at h
    exact h
  · obtain ⟨π, hπ⟩ := matrixNeZero_82 (fun a i => 𝒟.D i (v (H a))) hH
    refine ⟨π, (hmem _).2 fun k => ?_⟩
    have hm : (Matrix.of fun a i => 𝒟.D i (elimInProof_37 v (arithmeticSubmoduleMatrix_85 k fun a => some (H (π a))) a)) =
        matrixInProof_226 (fun a i => 𝒟.D i (v (H a))) π k := by
      ext a i
      by_cases ha : a.val < k
      · simp [matrixInProof_226, arithmeticSubmoduleMatrix_85, elimInProof_37, ha]
      · simp [matrixInProof_226, arithmeticSubmoduleMatrix_85, elimInProof_37, ha, 𝒟.coord, Pi.single_apply]
    unfold IntermediateFieldDerivationCoordData.det
    rw [hm]
    exact hπ k

theorem matrixZeroMul_2 : MonotoneConditionCondition_4 := by
  rintro hC ⟨G₀, hG₀⟩
  exact ⟨G₀, fun G hG hle => univFilter_47 G hC (hG₀ G hG hle)⟩

end Arithmetic.WittVectorMethod.NumberFieldSide
