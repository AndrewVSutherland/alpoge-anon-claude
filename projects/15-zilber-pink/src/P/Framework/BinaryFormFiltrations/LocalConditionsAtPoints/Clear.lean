module
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.BaseChange
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SatTendstoAtTopCiSup
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.MaximalIdealMembership

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.RatFuncOnePointTheory
open BinaryForms
variable {K : Type} [Field K]

section Module
variable {W : Type} [AddCommGroup W] [Module K W]

private theorem mapSmulToAlgHomEq_2 (c : K) (p : K[X]) : c • mNePolynomial p = mNePolynomial (c • p) :=
  (map_smul (IsScalarTower.toAlgHom K K[X] (RatFunc K)) c p).symm
private theorem coeffIdentity_14 {f : K[X]} {e : ℕ} (hf : f.degree < e) :
    ∑ r : Fin e, f.coeff r • mNePolynomial (X ^ (r : ℕ)) = mNePolynomial f := by
  rw [sum_fin (fun i a => a • mNePolynomial (X ^ i)) (by simp) hf, Polynomial.sum]
  simp only [mapSmulToAlgHomEq_2, smul_X_eq_monomial, ← map_sum]
  exact congrArg mNePolynomial (sum_monomial_eq f)
variable (K) in
def supIdentity (e : ℕ) : (Fin e → W) →ₗ[K] RatFunc K ⊗[K] W :=
  ∑ i : Fin e, TensorProduct.mk K (RatFunc K) W (mNePolynomial (X ^ (i : ℕ))) ∘ₗ LinearMap.proj i
theorem supIdentityEqAlgebraMap (e : ℕ) (x : Fin e → W) : supIdentity K e x = ∑ i : Fin e, mNePolynomial (X ^ (i : ℕ) : K[X]) ⊗ₜ x i := by
  simp [supIdentity]

theorem supIdentityEqSum_2 {J : Type} [Fintype J] {e : ℕ} (f : J → K[X]) (t : Matrix (Fin e) J K)
    (ht : ∀ r j, t r j = (f j).coeff r) (x : J → W) (h : ∀ j, (f j).degree < e ∨ x j = 0) :
    supIdentity K e (arithmeticAction W t x) = ∑ j, mNePolynomial (f j) ⊗ₜ x j := by
  simp only [supIdentityEqAlgebraMap, arithmeticActionEqSum, tmul_sum, tmul_smul, ht]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h j with hd | h0
  · simp only [smul_tmul', ← sum_tmul, coeffIdentity_14 hd]
  · simp [h0]

theorem supIdentityIdentity_7 {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') (x : Fin e → W) :
    supIdentity K e' (arithmeticAction W (polyMulMatrix q e e') x) = mNePolynomial q • supIdentity K e x := by
  rw [supIdentityEqSum_2 (fun j : Fin e => q * X ^ (j : ℕ)) (polyMulMatrix q e e') (fun _ _ => rfl) x
    fun j => Or.inl (submoduleInProof_28.degreeStrictBound le_rfl (submoduleInProof_28.degreeLtE_2 j.2) h), supIdentityEqAlgebraMap, Finset.smul_sum]
  simp only [map_mul, smul_tmul', smul_eq_mul]

theorem supIdentityEqSum (c : K) (e : ℕ) (u : Fin e → W) :
    supIdentity K e (arithmeticAction W (symPowMatrix (toZeroMatrix (c : OnePoint K)) e) u) = ∑ j : Fin e, mNePolynomial ((X - C c) ^ (j : ℕ)) ⊗ₜ u j :=
  supIdentityEqSum_2 _ _ (fun r j => by simp [symPowMatrix, toZeroMatrix, rowPolynomial, sub_eq_add_neg]) u
    fun j => Or.inl (submoduleInProof_28.degreeLtE (by simp))

theorem supIdentityArithmeticAction (c : K) (e : ℕ) (x : Fin e → W) : OnePointSubmoduleCondition c (supIdentity K e x) (arithmeticAction W (monomialRow (c, 1) e) x ()) := by
  rw [supIdentityEqAlgebraMap, arithmeticActionEqSum]
  exact sumMembership_15 _ fun i _ => by simpa [monomialRow] using evalInProof_12 c (X ^ (i : ℕ)) (x i)

theorem supIdentityIdentity_8 {e' : ℕ} (y : Fin e' → W) {q : K[X]} (hq : q ≠ 0) {c : ℤ} {e : ℕ}
    (he : (q.natDegree : ℤ) < c + e)
    (h : (RatFunc.X ^ c * (mNePolynomial q)⁻¹) • supIdentity K e' y ∈ submoduleRatFunc_2 OnePoint.infty (⊤ : Submodule K W)) :
    ∃ x : Fin e → W, supIdentity K e x = supIdentity K e' y := by
  have hy : ∀ i : Fin e', e ≤ (i : ℕ) → y i = 0 := fun i hi => by
    refine (Module.forall_dual_apply_eq_zero_iff K (y i)).1 fun φ => ?_
    have hc : (∑ j : Fin e', φ (y j) • (X : K[X]) ^ (j : ℕ)).coeff i = φ (y i) := by
      simp [finsetSum_coeff, coeff_X_pow, Fin.val_inj]
    rcases eq_or_ne (∑ j : Fin e', φ (y j) • (X : K[X]) ^ (j : ℕ)) 0 with h0 | h0
    · rw [← hc, h0, coeff_zero]
    have hm := coneLam φ h
    rw [LinearMap.map_smul, supIdentityEqAlgebraMap, monomialIdentity, smul_eq_mul, mul_assoc, ← div_eq_inv_mul,
      ratFuncIffNatDegree c h0 hq] at hm
    exact hc ▸ coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨arithmeticAction W (BinaryForms.trunc K e e') y, ?_⟩
  rw [supIdentityEqSum_2 (fun j : Fin e' => X ^ (j : ℕ)) (BinaryForms.trunc K e e') (fun r j => (coeff_X_pow _ _).symm) y
    fun j => (lt_or_ge (j : ℕ) e).imp submoduleInProof_28.degreeLtE_2 (hy j), supIdentityEqAlgebraMap]
end Module

variable {M : FiniteMassSubmoduleSystem.{0} K} {a : GradedFamily M}

def SupIdentityCondition_2 (a : GradedFamily M) (w : RatFunc K ⊗[K] M.W) : Prop := ∃ e, ∃ y ∈ (a e).1, w = supIdentity K e y

theorem SupIdentityCondition_2.hyHw (h : a.FamIsSaturatedCondition) {w w'} (hw : SupIdentityCondition_2 a w) (hw' : SupIdentityCondition_2 a w') (q q' : K[X]) :
    SupIdentityCondition_2 a (mNePolynomial q • w + mNePolynomial q' • w') := by
  obtain ⟨e, y, hy, rfl⟩ := hw
  obtain ⟨e', y', hy', rfl⟩ := hw'
  have h1 : e + q.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  have h2 : e' + q'.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  refine ⟨_, _, add_mem (submoduleInProof_28.rangeNatDegreeLe h h1 (Submodule.mem_map_of_mem hy))
    (submoduleInProof_28.rangeNatDegreeLe h h2 (Submodule.mem_map_of_mem hy')), ?_⟩
  rw [map_add, supIdentityIdentity_7 h1, supIdentityIdentity_7 h2]

theorem SupIdentityCondition_2.injRatFunc (h : a.IsSaturated) {c : K} {w} (hw : w ∈ submoduleRatFunc_2 (c : OnePoint K) (⊤ : Submodule K M.W))
    (h' : SupIdentityCondition_2 a (aevalIdentity c • w)) : SupIdentityCondition_2 a w := by
  obtain ⟨e, y, hy, he⟩ := h'
  have h0 : arithmeticAction M.W (monomialRow (c, 1) e) y = 0 := by
    funext u; cases u
    exact ((he ▸ aevalIdentity_142 hw).isomorphicImpl (supIdentityArithmeticAction c e y)).symm
  cases e with
  | zero =>
    refine ⟨0, y, hy, smul_right_injective _ (aevalIdentityNeZero c) ?_⟩
    simp [he, supIdentityEqAlgebraMap]
  | succ e =>
    have hk : y ∈ (SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem) (monomialRow (c, 1) (e + 1)) ⊥).1 :=
      Submodule.mem_comap.2 ((Submodule.mem_bot K).2 h0)
    rw [submoduleSystemSub_2 (by simp) e] at hk
    obtain ⟨z, -, hz⟩ := hk
    dsimp only at hz
    have hl : (C 1 * X + C (-c) : K[X]) = X - C c := by simp [sub_eq_add_neg]
    refine ⟨e, z, ?_, ?_⟩
    · rw [← h 1 (-c) e (by simp)]
      exact Submodule.mem_comap.2 (hz ▸ hy)
    · refine smul_right_injective _ (aevalIdentityNeZero c) ?_
      show aevalIdentity c • w = aevalIdentity c • supIdentity K e z
      rw [he, ← hz, matrixIdentity_30, supIdentityIdentity_7 (by have := natDegree_linear_le (a := (1 : K)) (b := -c); omega), hl,
        subEqAevalIdentity]

theorem SupIdentityCondition_2.squareAlt [IsAlgClosed K] (h : a.IsSaturated) {q : K[X]} (hq : q ≠ 0) {w}
    (hw : ∀ c, q.eval c = 0 → w ∈ submoduleRatFunc_2 (c : OnePoint K) (⊤ : Submodule K M.W)) (h' : SupIdentityCondition_2 a (mNePolynomial q • w)) :
    SupIdentityCondition_2 a w := by
  induction hn : q.natDegree generalizing q with
  | zero =>
    obtain ⟨d, rfl⟩ := natDegree_eq_zero.1 hn
    have hd : d ≠ 0 := by rintro rfl; exact hq C_0
    obtain ⟨e, y, hy, he⟩ := h'
    refine ⟨e, d⁻¹ • y, Submodule.smul_mem _ _ hy, ?_⟩
    rw [map_smul, ← he, ← mul_one (C d), ← smul_eq_C_mul, ← mapSmulToAlgHomEq_2, map_one, smul_assoc, one_smul, smul_smul,
      inv_mul_cancel₀ hd, one_smul]
  | succ n ih =>
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q (by rw [degree_eq_natDegree hq, hn]; exact_mod_cast n.succ_ne_zero)
    obtain ⟨q', rfl⟩ := dvd_iff_isRoot.2 hc
    have hq' : q' ≠ 0 := right_ne_zero_of_mul hq
    refine ih hq' (fun c' hc' => hw c' (by simp [hc']))
      (SupIdentityCondition_2.injRatFunc h (nMembershipLinearMapMem (onePointMembership c q') (hw c (by simp))) ?_) ?_
    · rwa [smul_smul, ← subEqAevalIdentity, ← map_mul]
    · rw [natDegree_mul (X_sub_C_ne_zero c) hq', natDegree_X_sub_C] at hn; omega

private theorem SupIdentityCondition_2.succSmulSmul (h : a.IsSaturated) {c : K} {w} (hw : w ∈ submoduleRatFunc_2 (c : OnePoint K) (⊤ : Submodule K M.W))
    (q : K[X]) (k : ℕ) (h' : SupIdentityCondition_2 a (mNePolynomial ((X - C c) ^ k * q) • w)) : SupIdentityCondition_2 a (mNePolynomial q • w) := by
  induction k with
  | zero => simpa using h'
  | succ k ih =>
    refine ih (SupIdentityCondition_2.injRatFunc h (nMembershipLinearMapMem (onePointMembership c _) hw) ?_)
    rwa [smul_smul, ← subEqAevalIdentity, ← map_mul, ← mul_assoc, ← pow_succ']

def clear (h : a.FamIsSaturatedCondition) : Submodule (RatFunc K) (RatFunc K ⊗[K] M.W) where
  carrier := {w | ∃ q : K[X], q ≠ 0 ∧ SupIdentityCondition_2 a (mNePolynomial q • w)}
  zero_mem' := ⟨1, one_ne_zero, 0, 0, zero_mem _, by simp [supIdentityEqAlgebraMap]⟩
  add_mem' := by
    rintro w w' ⟨q, hq, hw⟩ ⟨q', hq', hw'⟩
    refine ⟨q * q', mul_ne_zero hq hq', ?_⟩
    convert hw.hyHw h hw' q' q using 1
    simp only [smul_add, smul_smul, map_mul, mul_comm]
  smul_mem' := by
    rintro r w ⟨q, hq, hw⟩
    refine ⟨q * r.denom, mul_ne_zero hq r.denom_ne_zero, ?_⟩
    convert hw.hyHw h hw r.num 0 using 1
    simp only [smul_smul, map_mul, map_zero, zero_mul, zero_smul, add_zero, ← denomEqNum r]
    congr 1; ring

theorem strictMonoEqValuation [IsAlgClosed K] {w : RatFunc K ⊗[K] M.W}
    (hw : ∀ c : K, w ∈ submoduleRatFunc_2 (c : OnePoint K) (⊤ : Submodule K M.W)) : ∃ e y, w = supIdentity K e y := by
  have hc : ∀ u, u ∈ clear (SaturatedFamily.const (⊤ : M.Sub Unit)).sat.mul := fun u => by
    induction u with
    | tmul r x =>
      have h1 : (1 : RatFunc K) ⊗ₜ x ∈ clear (SaturatedFamily.const (⊤ : M.Sub Unit)).sat.mul :=
        ⟨1, one_ne_zero, 1, fun _ => x, by rw [SaturatedFamily.constEqTop]; exact Submodule.mem_top, by simp [supIdentityEqAlgebraMap]⟩
      simpa [smul_tmul'] using Submodule.smul_mem _ r h1
    | add u v hu hvImpl => exact add_mem hu hvImpl
  obtain ⟨q, hq, hI⟩ := hc w
  exact (SupIdentityCondition_2.squareAlt (SaturatedFamily.const (⊤ : M.Sub Unit)).sat hq (fun c _ => hw c) hI).imp fun e ⟨y, _, he⟩ => ⟨y, he⟩

def analyticAtIdentity (A : M.Sub Unit) : Submodule K M.W := A.1.comap (LinearMap.pi fun _ => LinearMap.id)
theorem iffIffSub_4 {A : M.Sub Unit} {x : M.W} : x ∈ analyticAtIdentity A ↔ (fun _ => x) ∈ A.1 := Iff.rfl
theorem hALe {A B : M.Sub Unit} (h : A ≤ B) : analyticAtIdentity A ≤ analyticAtIdentity B := fun _ hx => (show A.1 ≤ B.1 from h) hx
theorem uLeV {A B : M.Sub Unit} (h : ∀ x ∈ analyticAtIdentity A, x ∈ analyticAtIdentity B) : A ≤ B :=
  show A.1 ≤ B.1 from fun y hy => iffIffSub_4.1 (h (y ()) (iffIffSub_4.2 hy))

theorem iffOrderEmbOfFin [IsAlgClosed K] (𝔟 : SaturatedFamily M) {s : K} {w} (hw : w ∈ clear 𝔟.sat.mul) {x : M.W} (hx : OnePointSubmoduleCondition s w x) :
    x ∈ analyticAtIdentity (𝔟.fiber (s, 1)) := by
  obtain ⟨q, hq, hI⟩ := hw
  obtain ⟨q₀, hq₀, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq s
  have hs : q₀.eval s ≠ 0 := fun h0 => hnd (dvd_iff_isRoot.2 h0)
  obtain ⟨e, y, hy, he⟩ := SupIdentityCondition_2.succSmulSmul 𝔟.sat (wMemOnePoint hx) q₀ _ (hq₀ ▸ hI)
  have hvImpl := (he ▸ evalInProof_8 q₀ hx).isomorphicImpl (supIdentityArithmeticAction s e y)
  refine hALe (le_iSup (fun e => (𝔟.b e).map (monomialRow (s, 1) e)) e)
    (iffIffSub_4.2 ⟨(q₀.eval s)⁻¹ • y, Submodule.smul_mem _ _ hy, ?_⟩)
  funext u; cases u
  rw [map_smul, Pi.smul_apply, ← hvImpl, smul_smul, inv_mul_cancel₀ hs, one_smul]

end ArithmeticProofFramework.ResidueGeometry.RatFuncOnePointTheory
