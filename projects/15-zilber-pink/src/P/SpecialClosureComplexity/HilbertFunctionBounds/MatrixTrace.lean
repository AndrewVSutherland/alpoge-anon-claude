import Mathlib
import P.SpecialClosureComplexity.HilbertFunctionBounds.SubmoduleConditionCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialClosureComplexity
open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

section
variable {n : ℕ} (L : LieLattice n)

theorem sumIdentity_548 (x : Fin n → ℂ) (a b : Fin n) : ad L ℂ x a b = ∑ i, x i * (L.c i a b : ℂ) := by
  simp [ad, Matrix.sum_apply]

theorem addIdentity_1036 (x y : Fin n → ℂ) : ad L ℂ (x + y) = ad L ℂ x + ad L ℂ y := by
  ext a b
  simp only [sumIdentity_548, Matrix.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem sumIdentityMatrixEq (c : ℂ) (x : Fin n → ℂ) : ad L ℂ (c • x) = c • ad L ℂ x := by
  ext a b
  simp only [sumIdentity_548, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem sumIdentity_757 (x y : Fin n → ℂ) (a : Fin n) :
    (ad L ℂ x *ᵥ y) a = ∑ i, ∑ b, x i * y b * (L.c i a b : ℂ) := by
  simp only [Matrix.mulVec, dotProduct, sumIdentity_548, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem negApplySumIdentityEq_2 (x y : Fin n → ℂ) : ad L ℂ x *ᵥ y = -(ad L ℂ y *ᵥ x) := by
  funext a
  rw [Pi.neg_apply, sumIdentity_757, sumIdentity_757]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [L.alt b i a]
  push_cast
  ring

theorem mulIdentity_1491 (x y : Fin n → ℂ) :
    ad L ℂ (ad L ℂ x *ᵥ y) = ad L ℂ x * ad L ℂ y - ad L ℂ y * ad L ℂ x := by
  set C : Fin n → Matrix (Fin n) (Fin n) ℂ := fun i => (L.c i).map (Int.cast : ℤ → ℂ) with hC
  have hSumIdentity_83 : ∀ z : Fin n → ℂ, ad L ℂ z = ∑ i, z i • C i := fun z => rfl
  have castGtEqOne_4 : ∀ i j, C i * C j - C j * C i = ∑ k, (L.c i k j : ℂ) • C k := by
    intro i j
    ext a b
    have := congrFun (congrFun (L.jac i j) a) b
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at this
    simp only [C, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.map_apply]
    exact_mod_cast this
  have e1 : ad L ℂ (ad L ℂ x *ᵥ y) = ∑ i, ∑ j, (x i * y j) • (C i * C j - C j * C i) := by
    rw [hSumIdentity_83 (ad L ℂ x *ᵥ y)]
    simp only [sumIdentity_757, castGtEqOne_4, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have e2 : ad L ℂ x * ad L ℂ y = ∑ i, ∑ j, (x i * y j) • (C i * C j) := by
    rw [hSumIdentity_83 x, hSumIdentity_83 y, Finset.sum_mul_sum]
    simp only [smul_mul_smul_comm]
  have e3Impl : ad L ℂ y * ad L ℂ x = ∑ i, ∑ j, (x i * y j) • (C j * C i) := by
    rw [hSumIdentity_83 x, hSumIdentity_83 y, Finset.sum_mul_sum, Finset.sum_comm]
    simp only [smul_mul_smul_comm, mul_comm (y _)]
  rw [e1, e2, e3Impl, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_sub]

theorem addIdentity_1108 (s x y : Fin n → ℂ) :
    ad L ℂ s *ᵥ (ad L ℂ x *ᵥ y) = ad L ℂ (ad L ℂ s *ᵥ x) *ᵥ y + ad L ℂ x *ᵥ (ad L ℂ s *ᵥ y) := by
  rw [mulIdentity_1491, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  abel

def endInProof_21 (x : Fin n → ℂ) : Module.End ℂ (Fin n → ℂ) := Matrix.toLinAlgEquiv' (ad L ℂ x)

theorem matrixToLinAlgEquiv'ApplyEq (x v : Fin n → ℂ) : endInProof_21 L x v = ad L ℂ x *ᵥ v := Matrix.toLinAlgEquiv'_apply _ _

theorem toEndEq (x v : Fin n → ℂ) : ⁅endInProof_21 L x, v⁆ = ad L ℂ x *ᵥ v := matrixToLinAlgEquiv'ApplyEq L x v

theorem lieDefMulIdentityEq_3 (x y : Fin n → ℂ) : ⁅endInProof_21 L x, endInProof_21 L y⁆ = endInProof_21 L (ad L ℂ x *ᵥ y) := by
  rw [Ring.lie_def, endInProof_21, endInProof_21, endInProof_21, mulIdentity_1491, map_sub, map_mul, map_mul]

theorem mapSmulEq (c : ℂ) (x : Fin n → ℂ) : endInProof_21 L (c • x) = c • endInProof_21 L x := by
  rw [endInProof_21, endInProof_21, sumIdentityMatrixEq, map_smul]

end

theorem valueNeZero_614 {G M : Type} [LieRing G] [LieAlgebra ℂ G] [AddCommGroup M] [Module ℂ M]
    [LieRingModule G M] [LieModule ℂ G M] [FiniteDimensional ℂ M] {h e f : G} {v : M}
    (t : IsSl2Triple h e f) (hvImpl : v ≠ 0) (μ : ℕ) (hμ : 0 < μ) (hhv : ⁅h, v⁆ = (μ : ℂ) • v) :
    ⁅f, v⁆ ≠ 0 := by
  intro H
  have P : t.symm.HasPrimitiveVectorWith v (-(μ : ℂ)) := ⟨hvImpl, by rw [neg_lie, hhv, neg_smul], H⟩
  obtain ⟨k, hk⟩ := P.exists_nat
  have h1 : ((k + μ : ℕ) : ℂ) = 0 := by push_cast; linear_combination -hk
  have h2 : k + μ = 0 := by exact_mod_cast h1
  omega

theorem valueNeZero_650 {G M : Type} [LieRing G] [LieAlgebra ℂ G] [AddCommGroup M] [Module ℂ M]
    [LieRingModule G M] [LieModule ℂ G M] [FiniteDimensional ℂ M] {h e f : G} {v : M}
    (t : IsSl2Triple h e f) (hvImpl : v ≠ 0) (μ : ℕ) (hμ : 0 < μ) (hhv : ⁅h, v⁆ = (μ : ℂ) • v)
    (hspImpl : ∀ r : ℕ, ((LieModule.toEnd ℂ G M f) ^ r) (((LieModule.toEnd ℂ G M e) ^ r) v) ∈ ℂ ∙ v) :
    ⁅e, ⁅f, v⁆⁆ ≠ 0 := by
  set E := LieModule.toEnd ℂ G M e with hE
  set F := LieModule.toEnd ℂ G M f with hF
  have hw : ∀ k : ℕ, ⁅h, (E ^ k) v⁆ = ((μ : ℂ) + 2 * k) • (E ^ k) v := t.lie_h_pow_toEnd_e hhv
  have hz : ∃ k, (E ^ k) v = 0 := by
    by_contra! contra
    let naturalInProof_95 (k : ℕ) : ℂ := (μ : ℂ) + 2 * (k : ℂ)
    have h_inj : Function.Injective naturalInProof_95 := fun a b hab => by
      simpa [naturalInProof_95, add_right_inj, mul_eq_mul_left_iff, Nat.cast_inj] using hab
    have aux (ν : Set.range naturalInProof_95) :
        (LieModule.toEnd ℂ G M h).HasEigenvector ν ((E ^ ν.property.choose) v) := by
      set k := ν.property.choose
      refine ⟨?_, contra k⟩
      rw [Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply, ← ν.property.choose_spec]
      exact hw k
    have _i := ((LieModule.toEnd ℂ G M h).eigenvectors_linearIndependent (Set.range naturalInProof_95) _ aux).finite
    exact (Set.infinite_range_of_injective h_inj) (Set.toFinite _)
  obtain ⟨r, hRNeConsNeNil, hExistsNotAndSuccOfNotZeroOfExists⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun k => (E ^ k) v = 0) (by simpa using hvImpl) hz
  have hex : ⁅e, (E ^ r) v⁆ = 0 := by
    rw [← LieModule.toEnd_apply_apply ℂ, ← hE, ← Module.End.mul_apply, ← pow_succ']
    exact hExistsNotAndSuccOfNotZeroOfExists
  have P : t.HasPrimitiveVectorWith ((E ^ r) v) ((μ : ℂ) + 2 * r) := ⟨hRNeConsNeNil, hw r, hex⟩
  obtain ⟨N, hN⟩ := P.exists_nat
  have hLogBound : μ + 2 * r = N := by exact_mod_cast hN
  have hfr : (F ^ r) ((E ^ r) v) ≠ 0 := P.pow_toEnd_f_ne_zero_of_eq_nat hN (by omega)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspImpl r)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hfr hc.symm
  have key := P.lie_e_pow_succ_toEnd_f r
  have hFs : (F ^ (r + 1)) ((E ^ r) v) = c • ⁅f, v⁆ := by
    rw [pow_succ', Module.End.mul_apply, ← hc, map_smul, hF, LieModule.toEnd_apply_apply]
  rw [hFs, lie_smul, ← hc, smul_smul] at key
  intro H
  rw [H, smul_zero] at key
  have hk : ((r : ℂ) + 1) * ((μ : ℂ) + 2 * r - r) * c ≠ 0 := by
    have : ((r : ℂ) + 1) * ((μ : ℂ) + 2 * r - r) = (((r + 1) * (μ + r) : ℕ) : ℂ) := by push_cast; ring
    rw [this]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by positivity)) hc0
  exact hk (smul_eq_zero.mp key.symm |>.resolve_right hvImpl)

section
variable {n : ℕ} {L : LieLattice n} {T : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)} (R : AdicIndexBounds.MemLineSpanInclData L T)

theorem valuationSubringMemT (i : Fin R.m) : ad L ℂ (R.z i) *ᵥ R.z (R.valuationSubringInProof_2 i) ∈ T := (R.co i).1
theorem valuationSubringIdentity_34 (i j : Fin R.m) : R.α j (ad L ℂ (R.z i) *ᵥ R.z (R.valuationSubringInProof_2 i)) = (R.A i j : ℂ) := ((R.co i).2.2 j).1
theorem valuationSubringInjEq (i : Fin R.m) : R.A i i = 2 := (R.co i).2.1
theorem valuationSubringInjMem (i : Fin R.m) : ∀ s ∈ T, ad L ℂ s *ᵥ R.z i = R.α i s • R.z i := fun s hs => ((R.mulEqDiagonal_2 s hs).2 i).1
theorem valuationSubringEqSub (i : Fin R.m) : ∀ s ∈ T, R.α (R.valuationSubringInProof_2 i) s = - R.α i s := fun s hs => ((R.mulEqDiagonal_2 s hs).2 i).2
theorem valuationSubringEqI_2 (i : Fin R.m) : R.valuationSubringInProof_2 (R.valuationSubringInProof_2 i) = i :=
  R.inj _ _ fun s hs => by rw [valuationSubringEqSub R _ s hs, valuationSubringEqSub R _ s hs, neg_neg]

theorem submoduleMembership_139 (l : MatrixMvPolynomialCondition n ℂ → ℂ) (y : MatrixMvPolynomialCondition n ℂ) (hy : ∀ s ∈ T, ad L ℂ s *ᵥ y = l s • y)
    (s₀ : MatrixMvPolynomialCondition n ℂ) (hs₀ : s₀ ∈ T) (hl : l s₀ ≠ 0) (hy0 : y ≠ 0) :
    ∃ k, (∀ s ∈ T, R.α k s = l s) ∧ y ∈ Submodule.span ℂ {R.z k} := by
  classical
  obtain ⟨ht, hπ⟩ := R.dec y
  choose c hc using fun i => Submodule.mem_span_singleton.mp (hπ i)
  set t := y - ∑ i, R.π i *ᵥ y with htdef
  have hyeq : y = t + ∑ i, c i • R.z i := by simp only [hc, htdef, sub_add_cancel]
  have hTraceIdentity_5 : ∀ b i, R.π b *ᵥ R.z i = if i = b then R.z b else 0 := by
    intro b i
    split_ifs with h
    · subst h; exact (R.continuousLinearMapProj i).2.1
    · exact (R.continuousLinearMapProj i).2.2.1 b (Ne.symm h)
  have hToEnd : ∀ b (t' : MatrixMvPolynomialCondition n ℂ) (d : Fin R.m → ℂ), t' ∈ T →
      R.π b *ᵥ (t' + ∑ i, d i • R.z i) = d b • R.z b := by
    intro b t' d ht'
    rw [Matrix.mulVec_add, (R.continuousLinearMapProj b).2.2.2 t' ht', zero_add, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, hTraceIdentity_5, smul_ite, smul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have hSumIdentity_30 : ∀ s ∈ T, ad L ℂ s *ᵥ y = ∑ i, (c i * R.α i s) • R.z i := by
    intro s hs
    rw [hyeq, Matrix.mulVec_add, (R.mulEqDiagonal_2 s hs).1 t ht, zero_add, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, valuationSubringInjMem R i s hs, smul_smul]
  have hcb : ∀ b, c b ≠ 0 → ∀ s ∈ T, R.α b s = l s := by
    intro b hb s hs
    have h1 : R.π b *ᵥ (ad L ℂ s *ᵥ y) = R.π b *ᵥ (l s • y) := by rw [hy s hs]
    rw [hSumIdentity_30 s hs, ← zero_add (∑ i, (c i * R.α i s) • R.z i), hToEnd b 0 _ T.zero_mem, hyeq,
      Matrix.mulVec_smul, hToEnd b t c ht, smul_smul] at h1
    have h2 : (c b * R.α b s - l s * c b) • R.z b = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · have : c b * (R.α b s - l s) = 0 := by linear_combination h3
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb)
    · exact absurd h3 (R.continuousLinearMapProj b).1
  have ht0Impl : t = 0 := by
    have h1 := hy s₀ hs₀
    rw [hSumIdentity_30 s₀ hs₀] at h1
    have h2 : ∑ i, (c i * R.α i s₀) • R.z i = l s₀ • ∑ i, c i • R.z i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
      by_cases hi : c i = 0
      · simp [hi]
      · rw [hcb i hi s₀ hs₀, mul_comm]
    have h4 : l s₀ • y = l s₀ • t + l s₀ • ∑ i, c i • R.z i := by rw [← smul_add, ← hyeq]
    rw [h2, h4] at h1
    have h3 : l s₀ • t = 0 := add_eq_right.mp h1.symm
    exact (smul_eq_zero.mp h3).resolve_left hl
  have hy' : y = ∑ i, c i • R.z i := by rw [hyeq, ht0Impl, zero_add]
  have hex : ∃ k, c k ≠ 0 := by
    by_contra! h0
    exact hy0 (by rw [hy']; simp [h0])
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, hcb k hk, ?_⟩
  have : y = c k • R.z k := by
    rw [hy', Finset.sum_eq_single k]
    · intro b _ hbkImpl
      by_cases hb : c b = 0
      · simp [hb]
      · exact absurd (R.inj b k fun s hs => by rw [hcb b hb s hs, hcb k hk s hs]) hbkImpl
    · simp
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

theorem yMemSubmodule_21 (i : Fin R.m) (y : MatrixMvPolynomialCondition n ℂ) (hy : ∀ s ∈ T, ad L ℂ s *ᵥ y = R.α i s • y) :
    y ∈ Submodule.span ℂ {R.z i} := by
  by_cases hy0 : y = 0
  · rw [hy0]; exact Submodule.zero_mem _
  have hl : R.α i (ad L ℂ (R.z i) *ᵥ R.z (R.valuationSubringInProof_2 i)) ≠ 0 := by
    rw [valuationSubringIdentity_34, valuationSubringInjEq]; norm_num
  obtain ⟨k, hk, hyk⟩ := submoduleMembership_139 R (R.α i) y hy _ (valuationSubringMemT R i) hl hy0
  rwa [R.inj k i hk] at hyk

theorem addIdentity_813 (x y : MatrixMvPolynomialCondition n ℂ) (a b : MatrixMvPolynomialCondition n ℂ → ℂ) (hx : ∀ s ∈ T, ad L ℂ s *ᵥ x = a s • x)
    (hy : ∀ s ∈ T, ad L ℂ s *ᵥ y = b s • y) :
    ∀ s ∈ T, ad L ℂ s *ᵥ (ad L ℂ x *ᵥ y) = (a s + b s) • (ad L ℂ x *ᵥ y) := by
  intro s hs
  rw [addIdentity_1108, hx s hs, hy s hs, sumIdentityMatrixEq, Matrix.smul_mulVec, Matrix.mulVec_smul, add_smul]

end

section
variable {n : ℕ} (L : LieLattice n)

def matrixTrace_2 (x y : MatrixMvPolynomialCondition n ℂ) : ℂ := Matrix.trace (ad L ℂ x * ad L ℂ y)

theorem matrixTraceIdentity_3 (x y w : MatrixMvPolynomialCondition n ℂ) : matrixTrace_2 L (ad L ℂ x *ᵥ y) w = matrixTrace_2 L x (ad L ℂ y *ᵥ w) := by
  unfold matrixTrace_2
  rw [mulIdentity_1491, mulIdentity_1491, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]
  have : Matrix.trace (ad L ℂ y * ad L ℂ x * ad L ℂ w) = Matrix.trace (ad L ℂ x * (ad L ℂ w * ad L ℂ y)) := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [this, Matrix.mul_assoc]

theorem matrixTraceIdentity_4 (x y : MatrixMvPolynomialCondition n ℂ) : matrixTrace_2 L x y = matrixTrace_2 L y x := Matrix.trace_mul_comm _ _

theorem matrixTraceIdentity_2 (x y : MatrixMvPolynomialCondition n ℂ) (c : ℂ) : matrixTrace_2 L x (c • y) = c * matrixTrace_2 L x y := by
  unfold matrixTrace_2
  rw [sumIdentityMatrixEq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

end

section
variable {n : ℕ} {L : LieLattice n} {T : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)} (R : AdicIndexBounds.MemLineSpanInclData L T)

theorem matrixTraceIdentity (j : Fin R.m) (s : MatrixMvPolynomialCondition n ℂ) (hs : s ∈ T) :
    matrixTrace_2 L (ad L ℂ (R.z j) *ᵥ R.z (R.valuationSubringInProof_2 j)) s = R.α j s * matrixTrace_2 L (R.z j) (R.z (R.valuationSubringInProof_2 j)) := by
  rw [matrixTraceIdentity_3, negApplySumIdentityEq_2 L (R.z (R.valuationSubringInProof_2 j)) s, valuationSubringInjMem R _ s hs, valuationSubringEqSub R j s hs, neg_smul, neg_neg,
    matrixTraceIdentity_2]

theorem matrixTraceEqSum (j : Fin R.m) :
    matrixTrace_2 L (ad L ℂ (R.z j) *ᵥ R.z (R.valuationSubringInProof_2 j)) (ad L ℂ (R.z j) *ᵥ R.z (R.valuationSubringInProof_2 j)) = ∑ a, ((R.A j a : ℂ)) ^ 2 := by
  set h := ad L ℂ (R.z j) *ᵥ R.z (R.valuationSubringInProof_2 j) with hh
  have hT : h ∈ T := valuationSubringMemT R j
  have hspanImpl : ∀ a (w : MatrixMvPolynomialCondition n ℂ), w ∈ Submodule.span ℂ {R.z a} → ad L ℂ h *ᵥ w = (R.A j a : ℂ) • w := by
    intro a w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [Matrix.mulVec_smul, valuationSubringInjMem R a h hT, hh, valuationSubringIdentity_34, smul_comm]
  have hH : ∀ y, ad L ℂ h *ᵥ y = ∑ a, (R.A j a : ℂ) • (R.π a *ᵥ y) := by
    intro y
    obtain ⟨ht, hπ⟩ := R.dec y
    have e : y = (y - ∑ a, R.π a *ᵥ y) + ∑ a, R.π a *ᵥ y := (sub_add_cancel _ _).symm
    conv_lhs => rw [e]
    rw [Matrix.mulVec_add, (R.mulEqDiagonal_2 h hT).1 _ ht, zero_add, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun a _ => hspanImpl a _ (hπ a)
  have hHH : ad L ℂ h * ad L ℂ h = ∑ a, ((R.A j a : ℂ)) ^ 2 • R.π a := by
    refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
    simp only [Matrix.toLin'_apply]
    rw [← Matrix.mulVec_mulVec, hH y, Matrix.mulVec_sum, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mulVec_smul, hspanImpl a _ ((R.dec y).2 a), smul_smul, Matrix.smul_mulVec, sq]
  have htrImpl : ∀ a, Matrix.trace (R.π a) = 1 := by
    intro a
    have hP : LinearMap.IsProj (Submodule.span ℂ {R.z a}) (Matrix.toLin' (R.π a)) :=
      ⟨fun y => by rw [Matrix.toLin'_apply]; exact (R.dec y).2 a, fun w hw => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
        rw [Matrix.toLin'_apply, Matrix.mulVec_smul, (R.continuousLinearMapProj a).2.1]⟩
    have := hP.trace
    rw [finrank_span_singleton (R.continuousLinearMapProj a).1, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n)),
      LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin'] at this
    exact_mod_cast this
  unfold matrixTrace_2
  rw [hHH, Matrix.trace_sum]
  simp only [Matrix.trace_smul, htrImpl, smul_eq_mul, mul_one]

theorem sumPos_3 (j : Fin R.m) : 0 < ∑ a, (R.A j a) ^ 2 := by
  have h1 : (R.A j j) ^ 2 ≤ ∑ a, (R.A j a) ^ 2 :=
    Finset.single_le_sum (f := fun a => (R.A j a) ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ j)
  rw [valuationSubringInjEq] at h1
  linarith

theorem sumIdentity_458 (i j : Fin R.m) : R.A j i * ∑ a, (R.A i a) ^ 2 = R.A i j * ∑ a, (R.A j a) ^ 2 := by
  have tiImpl : 2 * matrixTrace_2 L (R.z i) (R.z (R.valuationSubringInProof_2 i)) = ∑ a, ((R.A i a : ℂ)) ^ 2 := by
    rw [← matrixTraceEqSum R i, matrixTraceIdentity R i _ (valuationSubringMemT R i), valuationSubringIdentity_34, valuationSubringInjEq]; push_cast; ring
  have tj : 2 * matrixTrace_2 L (R.z j) (R.z (R.valuationSubringInProof_2 j)) = ∑ a, ((R.A j a : ℂ)) ^ 2 := by
    rw [← matrixTraceEqSum R j, matrixTraceIdentity R j _ (valuationSubringMemT R j), valuationSubringIdentity_34, valuationSubringInjEq]; push_cast; ring
  have k1Impl := matrixTraceIdentity R i _ (valuationSubringMemT R j)
  have k2Impl := matrixTraceIdentity R j _ (valuationSubringMemT R i)
  rw [valuationSubringIdentity_34] at k1Impl k2Impl
  have flipCondition := matrixTraceIdentity_4 L (ad L ℂ (R.z i) *ᵥ R.z (R.valuationSubringInProof_2 i)) (ad L ℂ (R.z j) *ᵥ R.z (R.valuationSubringInProof_2 j))
  rw [k1Impl, k2Impl] at flipCondition
  have : ((R.A j i * ∑ a, (R.A i a) ^ 2 : ℤ) : ℂ) = ((R.A i j * ∑ a, (R.A j a) ^ 2 : ℤ) : ℂ) := by
    push_cast
    rw [← tiImpl, ← tj]
    linear_combination 2 * flipCondition
  exact_mod_cast this

theorem valuePos_259 (i j : Fin R.m) (h : 0 < R.A i j) : 0 < R.A j i := by
  have e := sumIdentity_458 R i j
  have s1 := sumPos_3 R i
  have s2 := sumPos_3 R j
  by_contra hc
  push Not at hc
  nlinarith

theorem lieModuleToEnd_4 (x v : MatrixMvPolynomialCondition n ℂ) (a b : MatrixMvPolynomialCondition n ℂ → ℂ) (hx : ∀ s ∈ T, ad L ℂ s *ᵥ x = b s • x)
    (hvImpl : ∀ s ∈ T, ad L ℂ s *ᵥ v = a s • v) (k : ℕ) :
    ∀ s ∈ T, ad L ℂ s *ᵥ (((LieModule.toEnd ℂ (Module.End ℂ (Fin n → ℂ)) (Fin n → ℂ) (endInProof_21 L x)) ^ k) v)
      = (a s + k * b s) • (((LieModule.toEnd ℂ (Module.End ℂ (Fin n → ℂ)) (Fin n → ℂ) (endInProof_21 L x)) ^ k) v) := by
  induction k with
  | zero => intro s hs; simpa using hvImpl s hs
  | succ k ih =>
    intro s hs
    rw [pow_succ', Module.End.mul_apply, LieModule.toEnd_apply_apply, toEndEq,
      addIdentity_813 x _ b (fun s => a s + k * b s) hx ih s hs]
    congr 1
    push_cast
    ring

end

section
variable {n : ℕ} {L : LieLattice n} {T : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)} (R : AdicIndexBounds.MemLineSpanInclData L T)

theorem isSl2TripleValuationSubring (j : Fin R.m) :
    IsSl2Triple (endInProof_21 L (ad L ℂ (R.z j) *ᵥ R.z (R.valuationSubringInProof_2 j))) (endInProof_21 L (R.z j)) (endInProof_21 L (R.z (R.valuationSubringInProof_2 j))) where
  h_ne_zero := by
    intro h0
    have := congrArg (fun φ : Module.End ℂ (Fin n → ℂ) => φ (R.z j)) h0
    simp only [matrixToLinAlgEquiv'ApplyEq, LinearMap.zero_apply] at this
    rw [valuationSubringInjMem R j _ (valuationSubringMemT R j), valuationSubringIdentity_34, valuationSubringInjEq] at this
    exact (R.continuousLinearMapProj j).1 ((smul_eq_zero.mp this).resolve_left (by norm_num))
  lie_e_f := lieDefMulIdentityEq_3 L _ _
  lie_h_e_nsmul := by
    rw [lieDefMulIdentityEq_3, valuationSubringInjMem R j _ (valuationSubringMemT R j), valuationSubringIdentity_34, valuationSubringInjEq, mapSmulEq]
    push_cast
    rw [two_smul ℂ, two_nsmul]
  lie_h_f_nsmul := by
    rw [lieDefMulIdentityEq_3, valuationSubringInjMem R (R.valuationSubringInProof_2 j) _ (valuationSubringMemT R j), valuationSubringEqSub R j _ (valuationSubringMemT R j), valuationSubringIdentity_34, valuationSubringInjEq, mapSmulEq]
    push_cast
    rw [neg_smul, two_smul ℂ, two_nsmul]

theorem existsToNatToNatOfNonneg (V : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)) (hV : Lie.Sub L V) (i j : Fin R.m) (hij : i ≠ j)
    (hA : 0 < R.A j i) :
    ∃ k, (∀ s ∈ T, R.α k s = R.α i s - R.α j s) ∧ (R.z k ∈ V → R.z j ∈ V → R.z i ∈ V) := by
  have t := isSl2TripleValuationSubring R j
  set μ := (R.A j i).toNat with hμ
  have hNormBound_3 : ((μ : ℂ)) = (R.A j i : ℂ) := by
    rw [hμ]; exact_mod_cast Int.toNat_of_nonneg hA.le
  have hμ0 : 0 < μ := by omega
  have hv0Impl : R.z i ≠ 0 := (R.continuousLinearMapProj i).1
  have hhv : ⁅endInProof_21 L (ad L ℂ (R.z j) *ᵥ R.z (R.valuationSubringInProof_2 j)), R.z i⁆ = (μ : ℂ) • R.z i := by
    rw [toEndEq, valuationSubringInjMem R i _ (valuationSubringMemT R j), valuationSubringIdentity_34, hNormBound_3]
  have hf := valueNeZero_614 t hv0Impl μ hμ0 hhv
  rw [toEndEq] at hf
  have hwz : ∀ s ∈ T, ad L ℂ s *ᵥ (ad L ℂ (R.z (R.valuationSubringInProof_2 j)) *ᵥ R.z i) =
      (R.α i s - R.α j s) • (ad L ℂ (R.z (R.valuationSubringInProof_2 j)) *ᵥ R.z i) := by
    intro s hs
    rw [addIdentity_813 (R.z (R.valuationSubringInProof_2 j)) (R.z i) (R.α (R.valuationSubringInProof_2 j)) (R.α i) (valuationSubringInjMem R _) (valuationSubringInjMem R _) s hs,
      valuationSubringEqSub R j s hs]
    congr 1
    ring
  have hs₀ : ∃ s ∈ T, R.α i s - R.α j s ≠ 0 := by
    by_contra! hc
    exact hij (R.inj i j fun s hs => sub_eq_zero.mp (hc s hs))
  obtain ⟨s₀, hToEnd_2, hs₀⟩ := hs₀
  obtain ⟨k, hk, hwk⟩ := submoduleMembership_139 R (fun s => R.α i s - R.α j s) _ hwz s₀ hToEnd_2 hs₀ hf
  refine ⟨k, hk, fun hGenEqValuationLeOneIff hjVImpl => ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hwk
  have hspImpl : ∀ r : ℕ, ((LieModule.toEnd ℂ (Module.End ℂ (Fin n → ℂ)) (Fin n → ℂ) (endInProof_21 L (R.z (R.valuationSubringInProof_2 j)))) ^ r)
      (((LieModule.toEnd ℂ (Module.End ℂ (Fin n → ℂ)) (Fin n → ℂ) (endInProof_21 L (R.z j))) ^ r) (R.z i)) ∈
        ℂ ∙ R.z i := by
    intro r
    apply yMemSubmodule_21 R i
    intro s hs
    have h1 := lieModuleToEnd_4 (T := T) (R.z j) (R.z i) (R.α i) (R.α j) (valuationSubringInjMem R j) (valuationSubringInjMem R i) r
    have h2 := lieModuleToEnd_4 (T := T) (R.z (R.valuationSubringInProof_2 j)) _ (fun s => R.α i s + r * R.α j s) (R.α (R.valuationSubringInProof_2 j))
      (valuationSubringInjMem R _) h1 r s hs
    rw [h2, valuationSubringEqSub R j s hs]
    congr 1
    ring
  have hef := valueNeZero_650 t hv0Impl μ hμ0 hhv hspImpl
  rw [toEndEq, toEndEq] at hef
  have hu : ∀ s ∈ T, ad L ℂ s *ᵥ (ad L ℂ (R.z j) *ᵥ (ad L ℂ (R.z (R.valuationSubringInProof_2 j)) *ᵥ R.z i)) =
      R.α i s • (ad L ℂ (R.z j) *ᵥ (ad L ℂ (R.z (R.valuationSubringInProof_2 j)) *ᵥ R.z i)) := by
    intro s hs
    rw [addIdentity_813 (R.z j) _ (R.α j) (fun s => R.α i s - R.α j s) (valuationSubringInjMem R j) hwz s hs]
    congr 1
    ring
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp (yMemSubmodule_21 R i _ hu)
  have hd0Impl : d ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hd
    exact hef hd.symm
  have huV : ad L ℂ (R.z j) *ᵥ (ad L ℂ (R.z (R.valuationSubringInProof_2 j)) *ᵥ R.z i) ∈ V := by
    rw [← hc, Matrix.mulVec_smul]
    exact V.smul_mem c (hV _ hjVImpl _ hGenEqValuationLeOneIff)
  have e : R.z i = d⁻¹ • (ad L ℂ (R.z j) *ᵥ (ad L ℂ (R.z (R.valuationSubringInProof_2 j)) *ᵥ R.z i)) := by
    rw [← hd, smul_smul, inv_mul_cancel₀ hd0Impl, one_smul]
  rw [e]
  exact V.smul_mem _ huV

end

theorem vMembership_40 : ∀ n (L : LieLattice n) T (R : AdicIndexBounds.MemLineSpanInclData L T) (V : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)), (pts L).Nonempty →
    Lie.Sub L V → (∀ j, R.z j ∈ V → R.z (R.valuationSubringInProof_2 j) ∈ V) → ∀ i,
      (R.A · i) ∈ Submodule.span ℤ ((fun j => (R.A · j)) '' {j | R.z j ∈ V}) → R.z i ∈ V := by
  intro n L T R V _ hV hng i hi
  classical
  have hValuationSubringEqSub : ∀ l j, R.A l (R.valuationSubringInProof_2 j) = - R.A l j := fun l j => by
    have := valuationSubringEqSub R j _ (valuationSubringMemT R l)
    rw [valuationSubringIdentity_34, valuationSubringIdentity_34] at this
    exact_mod_cast this
  have key : ∀ N : ℕ, ∀ i (c : Fin R.m → ℤ), (∀ j, c j ≠ 0 → R.z j ∈ V) → (∑ j, (c j).natAbs) ≤ N →
      (fun k => R.A k i) = ∑ j, c j • (fun k => R.A k j) → R.z i ∈ V := by
    intro N
    induction N with
    | zero =>
      intro i c hc hN hu
      have h0 : ∀ j, c j = 0 := fun j => by
        have := Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hN) j (Finset.mem_univ j)
        exact Int.natAbs_eq_zero.mp this
      have := congrFun hu i
      simp [h0, valuationSubringInjEq] at this
    | succ N ih =>
      intro i c hc hN hu
      by_contra hzi
      have h2 : ∑ j, c j * R.A i j = 2 := by
        have := congrFun hu i
        rw [Finset.sum_apply] at this
        simp only [Pi.smul_apply, smul_eq_mul, valuationSubringInjEq] at this
        exact this.symm
      obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℤ))
        (g := fun j => c j * R.A i j) (by simp [h2])
      have hcj : c j ≠ 0 := by
        rintro h
        simp [h] at hj
      have hjVImpl := hc j hcj
      have gen : ∀ (j' : Fin R.m) (ε : ℤ), R.z j' ∈ V → 0 < R.A j' i →
          (fun k => R.A k j') = ε • (fun k => R.A k j) → (ε = 1 ∧ 0 < c j ∨ ε = -1 ∧ c j < 0) → R.z i ∈ V := by
        intro j' ε huInProof_5 hA hu' hε
        have hij : i ≠ j' := fun h => hzi (h ▸ huInProof_5)
        obtain ⟨k, hk, himp⟩ := existsToNatToNatOfNonneg R V hV i j' hij hA
        have hNIdentity_2 : (fun l => R.A l k) = (fun l => R.A l i) - (fun l => R.A l j') := funext fun l => by
          have := hk _ (valuationSubringMemT R l)
          rw [valuationSubringIdentity_34, valuationSubringIdentity_34, valuationSubringIdentity_34] at this
          simp only [Pi.sub_apply]
          exact_mod_cast this
        set c' : Fin R.m → ℤ := fun l => c l - if l = j then ε else 0 with hc'
        have hsum : ∑ l, c' l • (fun k => R.A k l) = ∑ l, c l • (fun k => R.A k l) - ε • (fun k => R.A k j) := by
          simp only [hc', sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true]
        have hByIdentity_308 : ∀ l, c' l ≠ 0 → R.z l ∈ V := by
          intro l hl
          by_cases hlj : l = j
          · rw [hlj]; exact hjVImpl
          · apply hc l
            simpa [hc', hlj] using hl
        have hlt : ∑ l, (c' l).natAbs < ∑ l, (c l).natAbs := by
          apply Finset.sum_lt_sum
          · intro l _
            by_cases hlj : l = j
            · subst hlj
              rcases hε with ⟨rfl, hp⟩ | ⟨rfl, hn⟩
              · simp only [hc', ite_true]; exact (Int.natAbs_lt_natAbs_of_nonneg_of_lt (by omega) (by omega)).le
              · simp only [hc', ite_true]
                rw [← Int.natAbs_neg, ← Int.natAbs_neg (c l)]
                exact (Int.natAbs_lt_natAbs_of_nonneg_of_lt (by omega) (by omega)).le
            · simp [hc', hlj]
          · refine ⟨j, Finset.mem_univ j, ?_⟩
            rcases hε with ⟨rfl, hp⟩ | ⟨rfl, hn⟩
            · simp only [hc', ite_true]; exact Int.natAbs_lt_natAbs_of_nonneg_of_lt (by omega) (by omega)
            · simp only [hc', ite_true]
              rw [← Int.natAbs_neg, ← Int.natAbs_neg (c j)]
              exact Int.natAbs_lt_natAbs_of_nonneg_of_lt (by omega) (by omega)
        have hGenEqValuationLeOneIff : R.z k ∈ V := ih k c' hByIdentity_308 (by omega) (by rw [hNIdentity_2, hsum, ← hu, hu'])
        exact himp hGenEqValuationLeOneIff huInProof_5
      rcases lt_or_gt_of_ne hcj with hneg | hpos
      · have hSumIdentity_38 : R.A i j < 0 := by nlinarith
        have hA' : 0 < R.A i (R.valuationSubringInProof_2 j) := by rw [hValuationSubringEqSub]; omega
        refine hzi (gen (R.valuationSubringInProof_2 j) (-1) (hng j hjVImpl) (valuePos_259 R i _ hA') ?_ (Or.inr ⟨rfl, hneg⟩))
        funext l
        simp [hValuationSubringEqSub]
      · have hSumIdentity_38 : 0 < R.A i j := by nlinarith
        exact hzi (gen j 1 hjVImpl (valuePos_259 R i j hSumIdentity_38) (by simp) (Or.inl ⟨rfl, hpos⟩))
  rw [Finsupp.mem_span_image_iff_linearCombination] at hi
  obtain ⟨l, hl, hli⟩ := hi
  refine key _ i (fun j => l j) (fun j hj => ?_) le_rfl ?_
  · have : j ∈ (l.support : Set (Fin R.m)) := Finsupp.mem_support_iff.mpr hj
    exact hl this
  · rw [← hli, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
    intro j
    exact zero_smul _ _

theorem vMembership_19 : ValuationSubringCondition_2 := vMembership_40

end PureShimura.SpecialClosureComplexity
