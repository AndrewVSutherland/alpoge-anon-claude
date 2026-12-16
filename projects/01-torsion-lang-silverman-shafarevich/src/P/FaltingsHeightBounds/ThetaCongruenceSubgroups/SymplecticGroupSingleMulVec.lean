module
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.MemToSubmonoidClosureToSubmonoidTheory

open Matrix

variable {g : ℕ}

lemma subIff_52 {ι : Type} [DecidableEq ι] {M : Matrix ι ι ℤ} :
    ArithmeticAbelianHeightsCondition_3 2 M ↔ ∀ i j, (2 : ℤ) ∣ (M - 1) i j := by
  simp only [ArithmeticAbelianHeightsCondition_3, Nat.cast_ofNat]

lemma subIffSubMul {ι : Type} [Fintype ι] [DecidableEq ι] {M N : Matrix ι ι ℤ}
    (hM : ArithmeticAbelianHeightsCondition_3 2 M) (hN : ArithmeticAbelianHeightsCondition_3 2 N) : ArithmeticAbelianHeightsCondition_3 2 (M * N) := by
  rw [subIff_52] at *
  intro i j
  have e : M * N - 1 = (M - 1) * N + (N - 1) := by rw [sub_mul, one_mul]; abel
  rw [e, Matrix.add_apply, mul_apply]
  exact dvd_add (Finset.dvd_sum fun k _ => (hM i k).mul_right _) (hN i j)

lemma subIffMulSub {ι : Type} [Fintype ι] [DecidableEq ι]
    {M N : Matrix ι ι ℤ} (hNM : N * M = 1) (hM : ArithmeticAbelianHeightsCondition_3 2 M) : ArithmeticAbelianHeightsCondition_3 2 N := by
  rw [subIff_52] at *
  intro i j
  have e : N - 1 = -(N * (M - 1)) := by rw [mul_sub, hNM, mul_one]; abel
  rw [e, neg_apply, dvd_neg, mul_apply]
  exact Finset.dvd_sum fun k _ => (hM k j).mul_left _

lemma subDivisibility_10 {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ}
    (hM : ArithmeticAbelianHeightsCondition_3 2 M) (v : ι → ℤ) (x : ι) : (2 : ℤ) ∣ (M *ᵥ v) x - v x := by
  have e : (M *ᵥ v) x - v x = ((M - 1) *ᵥ v) x := by simp [sub_mulVec]
  rw [e, mulVec, dotProduct]
  exact Finset.dvd_sum fun k _ => ((subIff_52.1 hM) x k).mul_right _

lemma MatrixIsSymmCondition_7.subIffOneApply {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : MatrixIsSymmCondition_7 γ) : ArithmeticAbelianHeightsCondition_3 2 γ := by
  rw [subIff_52]
  rcases h with ⟨B, -, rfl⟩ | ⟨B, -, rfl⟩ | ⟨U, hU, hU2Impl, rfl⟩
  · rintro (i | i) (j | j) <;> simp [one_apply, -nsmul_eq_mul]
  · rintro (i | i) (j | j) <;> simp [one_apply, -nsmul_eq_mul]
  · have hV := subIff_52.1 (subIffMulSub (nonsing_inv_mul U hU) hU2Impl)
    have hLogIdentity_95 := subIff_52.1 hU2Impl
    rintro (i | i) (j | j)
    · simpa [one_apply] using hLogIdentity_95 i j
    · simp
    · simp
    · have := hV j i
      simp only [Matrix.sub_apply, one_apply] at this
      simp only [Matrix.sub_apply, fromBlocks_apply₂₂, transpose_apply, one_apply, Sum.inr.injEq]
      by_cases hij : i = j
      · subst hij; simpa using this
      · simpa [hij, Ne.symm hij] using this

def subgroupSymplecticGroup_2 (g : ℕ) : Subgroup (symplecticGroup (Fin g) ℤ) :=
  Subgroup.closure {γ | MatrixIsSymmCondition_7 γ.1}

lemma subgroupClosureInduction {γ : symplecticGroup (Fin g) ℤ}
    (h : γ ∈ subgroupSymplecticGroup_2 g) : ArithmeticAbelianHeightsCondition_3 2 γ.1 := by
  induction h using Subgroup.closure_induction with
  | mem x hx => exact MatrixIsSymmCondition_7.subIffOneApply hx
  | one => intro i j; simp
  | mul x y _ _ hx hy => rw [MulMemClass.coe_mul]; exact subIffSubMul hx hy
  | inv x _ hx =>
    refine subIffMulSub ?_ hx
    rw [← MulMemClass.coe_mul, inv_mul_cancel, OneMemClass.coe_one]

lemma MatrixIsSymmCondition_7.fderivIdentity {γ : symplecticGroup (Fin g) ℤ} (h : MatrixIsSymmCondition_7 γ.1) :
    MatrixIsSymmCondition_7 (γ⁻¹).1 := by
  have key : ∀ N, γ.1 * N = 1 → (γ⁻¹).1 = N := fun N hN => by
    calc (γ⁻¹).1 = (γ⁻¹).1 * (γ.1 * N) := by rw [hN, mul_one]
      _ = N := by
        rw [← mul_assoc, ← MulMemClass.coe_mul, inv_mul_cancel, OneMemClass.coe_one, one_mul]
  rcases h with ⟨B, hB, hγ⟩ | ⟨B, hB, hγ⟩ | ⟨U, hU, hU2Impl, hγ⟩
  · refine Or.inl ⟨-B, hB.neg, key _ ?_⟩
    rw [hγ, fromBlocks_multiply]; simp
  · refine Or.inr (Or.inl ⟨-B, hB.neg, key _ ?_⟩)
    rw [hγ, fromBlocks_multiply]; simp
  · refine Or.inr (Or.inr ⟨U⁻¹, isUnit_nonsing_inv_det U hU,
      subIffMulSub (nonsing_inv_mul U hU) hU2Impl, key _ ?_⟩)
    rw [hγ, nonsing_inv_nonsing_inv U hU, fromBlocks_multiply]
    simp [mul_nonsing_inv U hU, ← transpose_mul]

lemma submonoidMembership_5 {γ : symplecticGroup (Fin g) ℤ} (h : γ ∈ subgroupSymplecticGroup_2 g) :
    γ.1 ∈ Submonoid.closure {δ | MatrixIsSymmCondition_7 δ} := by
  rw [subgroupSymplecticGroup_2, ← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid] at h
  induction h using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact Submonoid.subset_closure hx
    · have := MatrixIsSymmCondition_7.fderivIdentity (γ := x⁻¹) (Set.mem_inv.1 hx)
      rw [inv_inv] at this
      exact Submonoid.subset_closure this
  | one => exact one_mem _
  | mul x y _ _ hx hy => rw [MulMemClass.coe_mul]; exact mul_mem hx hy

def symplecticGroupInProof_3 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks 1 S 0 1,
    SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp [hS], by simp⟩⟩

def symplecticGroupInProof_9 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks 1 0 S 1,
    SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp [hS], by simp, by simp⟩⟩

def symplecticGroupInProof (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks U 0 0 Vᵀ, SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp, by
    rw [← transpose_mul, mul_eq_one_comm.1 h]; simp⟩⟩

lemma symplecticGroupMembership_6 (S S' : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (hS' : S'ᵀ = S') (h : S = 2 • S') : symplecticGroupInProof_3 S hS ∈ subgroupSymplecticGroup_2 g :=
  Subgroup.subset_closure (Or.inl ⟨S', hS', by subst h; rfl⟩)

lemma symplecticGroupMembership_12 (S S' : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (hS' : S'ᵀ = S') (h : S = 2 • S') : symplecticGroupInProof_9 S hS ∈ subgroupSymplecticGroup_2 g :=
  Subgroup.subset_closure (Or.inr (Or.inl ⟨S', hS', by subst h; rfl⟩))

lemma symplecticGroupMembership_4 (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1)
    (hU : ArithmeticAbelianHeightsCondition_3 2 U) : symplecticGroupInProof U V h ∈ subgroupSymplecticGroup_2 g :=
  Subgroup.subset_closure (Or.inr (Or.inr ⟨U, isUnit_det_of_right_inverse h, hU, by
    simp [symplecticGroupInProof, inv_eq_right_inv h]⟩))

lemma symplecticGroupEqElim (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (a c : Fin g → ℤ) :
    (symplecticGroupInProof_3 S hS).1 *ᵥ Sum.elim a c = Sum.elim (a + S *ᵥ c) c := by
  simp [symplecticGroupInProof_3, fromBlocks_mulVec]

lemma symplecticGroupEqElim_8 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (a c : Fin g → ℤ) :
    (symplecticGroupInProof_9 S hS).1 *ᵥ Sum.elim a c = Sum.elim a (S *ᵥ a + c) := by
  simp [symplecticGroupInProof_9, fromBlocks_mulVec]

lemma blockDiagonalIdentity (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1)
    (a c : Fin g → ℤ) :
    (symplecticGroupInProof U V h).1 *ᵥ Sum.elim a c = Sum.elim (U *ᵥ a) (Vᵀ *ᵥ c) := by
  simp [symplecticGroupInProof, fromBlocks_mulVec]

def ElimSingleCondition (F : Finset (Fin g)) (γ : symplecticGroup (Fin g) ℤ) : Prop :=
  ∀ j ∉ F, γ.1 *ᵥ Sum.elim (Pi.single j 1) 0 = Sum.elim (Pi.single j 1) 0 ∧
    γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) =
      Sum.elim (0 : Fin g → ℤ) (Pi.single j 1)

lemma ElimSingleCondition.mul {F : Finset (Fin g)} {γ δ : symplecticGroup (Fin g) ℤ}
    (hγ : ElimSingleCondition F γ) (hδ : ElimSingleCondition F δ) : ElimSingleCondition F (γ * δ) := by
  intro j hj
  simp only [MulMemClass.coe_mul, ← mulVec_mulVec, (hδ j hj).1, (hδ j hj).2, (hγ j hj).1,
    (hγ j hj).2, and_self]

lemma oneMemClassCoeOne (F : Finset (Fin g)) : ElimSingleCondition F 1 := by
  intro j _
  simp only [OneMemClass.coe_one, one_mulVec, and_self]

lemma singleIdentity_60 (j : Fin g) :
    (Sum.elim (Pi.single j 1) 0 : Fin g ⊕ Fin g → ℤ) = Pi.single (Sum.inl j) 1 := by
  funext x; cases x <;> simp [Pi.single_apply]

lemma singleIdentity_70 (j : Fin g) :
    (Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) : Fin g ⊕ Fin g → ℤ) =
      Pi.single (Sum.inr j) 1 := by
  funext x; cases x <;> simp [Pi.single_apply]

lemma inrEqInl_2 (γ : symplecticGroup (Fin g) ℤ) (j : Fin g)
    (h : γ.1 *ᵥ Sum.elim (Pi.single j 1) 0 = Sum.elim (Pi.single j 1) 0) (y : Fin g ⊕ Fin g) :
    γ.1 (Sum.inr j) y = J (Fin g) ℤ y (Sum.inl j) := by
  have key := SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrFun (congrArg (· *ᵥ Pi.single (Sum.inl j) (1 : ℤ)) key) y
  simp only [← mulVec_mulVec, ← singleIdentity_60, h] at h2
  rw [singleIdentity_60, mulVec_single_one] at h2
  simp [mulVec, dotProduct, Fintype.sum_sum_type, J, one_apply] at h2
  cases y <;> simp_all [J]

lemma inlEqInr_3 (γ : symplecticGroup (Fin g) ℤ) (j : Fin g)
    (h : γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) =
      Sum.elim (0 : Fin g → ℤ) (Pi.single j 1)) (y : Fin g ⊕ Fin g) :
    γ.1 (Sum.inl j) y = -J (Fin g) ℤ y (Sum.inr j) := by
  have key := SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrFun (congrArg (· *ᵥ Pi.single (Sum.inr j) (1 : ℤ)) key) y
  simp only [← mulVec_mulVec, ← singleIdentity_70, h] at h2
  rw [singleIdentity_70, mulVec_single_one] at h2
  simp [mulVec, dotProduct, Fintype.sum_sum_type, J, one_apply] at h2
  cases y <;> simp_all [J]

lemma ElimSingleCondition.inlIdentity_50 {F : Finset (Fin g)} {γ : symplecticGroup (Fin g) ℤ}
    (hγ : ElimSingleCondition F γ) (v : Fin g ⊕ Fin g → ℤ) {j : Fin g} (hj : j ∉ F) :
    (γ.1 *ᵥ v) (Sum.inl j) = v (Sum.inl j) ∧ (γ.1 *ᵥ v) (Sum.inr j) = v (Sum.inr j) := by
  constructor
  · simp [mulVec, dotProduct, inlEqInr_3 γ j (hγ j hj).2, J, Fintype.sum_sum_type,
      one_apply]
  · simp [mulVec, dotProduct, inrEqInl_2 γ j (hγ j hj).1, J, Fintype.sum_sum_type,
      one_apply]

def FamIsAlgebraicCondition (v : Fin g ⊕ Fin g → ℤ) : Prop :=
  ∀ d : ℤ, (∀ x, d ∣ v x) → IsUnit d

lemma FamIsAlgebraicCondition.hprimElim {v : Fin g ⊕ Fin g → ℤ} (hvImpl : FamIsAlgebraicCondition v)
    (γ : symplecticGroup (Fin g) ℤ) : FamIsAlgebraicCondition (γ.1 *ᵥ v) := by
  intro d hd
  apply hvImpl d
  have hv' : v = (γ⁻¹).1 *ᵥ (γ.1 *ᵥ v) := by
    rw [mulVec_mulVec, ← MulMemClass.coe_mul, inv_mul_cancel]; simp
  intro x
  rw [hv']
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun y _ => Dvd.dvd.mul_left (hd y) _

lemma elimEqInl_3 (γ : symplecticGroup (Fin g) ℤ) (p : Fin g)
    (x : Fin g ⊕ Fin g) : (γ.1 *ᵥ Sum.elim (Pi.single p 1) 0) x = γ.1 x (Sum.inl p) := by
  rw [singleIdentity_60, mulVec_single_one]; rfl

lemma singleEqInr_2 (γ : symplecticGroup (Fin g) ℤ) (p : Fin g)
    (x : Fin g ⊕ Fin g) :
    (γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1)) x = γ.1 x (Sum.inr p) := by
  rw [singleIdentity_70, mulVec_single_one]; rfl

def symplecticGroupInProof_12 (i : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  symplecticGroupInProof_3 (single i i (2 * k)) (by simp)

def symplecticGroupInProof_10 (i : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  symplecticGroupInProof_9 (single i i (2 * k)) (by simp)

def symplecticGroupInProof_17 (i j : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  symplecticGroupInProof_3 (single i j (2 * k) + single j i (2 * k)) (by simp [add_comm])

def symplecticGroupInProof_16 (i j : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  symplecticGroupInProof_9 (single i j (2 * k) + single j i (2 * k)) (by simp [add_comm])

def symplecticGroupInProof_6 (i j : Fin g) (k : ℤ) (hij : i ≠ j) : symplecticGroup (Fin g) ℤ :=
  symplecticGroupInProof (1 + single i j (2 * k)) (1 - single i j (2 * k)) (by
    have h0 : single i j (2 * k) * single i j (2 * k) = 0 := by simp [Ne.symm hij]
    rw [add_mul, one_mul, mul_sub, mul_one, h0]; abel)

def symplecticGroupInProof_11 (p : Fin g) : symplecticGroup (Fin g) ℤ :=
  symplecticGroupInProof (1 - single p p 2) (1 - single p p 2) (by
    ext x y
    by_cases hx : x = p <;> by_cases hy : y = p <;>
      simp [sub_mul, mul_sub, single_mul_single_same, hx, hy, one_apply, single_apply] <;> omega)

lemma symplecticGroupMembership_3 (i : Fin g) (k : ℤ) : symplecticGroupInProof_12 i k ∈ subgroupSymplecticGroup_2 g :=
  symplecticGroupMembership_6 _ (single i i k) _ (by simp) (by simp [smul_single])

lemma symplecticGroupMembership_5 (i : Fin g) (k : ℤ) : symplecticGroupInProof_10 i k ∈ subgroupSymplecticGroup_2 g :=
  symplecticGroupMembership_12 _ (single i i k) _ (by simp) (by simp [smul_single])

lemma symplecticGroupMembership_11 (i j : Fin g) (k : ℤ) : symplecticGroupInProof_17 i j k ∈ subgroupSymplecticGroup_2 g :=
  symplecticGroupMembership_6 _ (single i j k + single j i k) _ (by simp [add_comm])
    (by simp [smul_add, smul_single])

lemma symplecticGroupMembership_8 (i j : Fin g) (k : ℤ) : symplecticGroupInProof_16 i j k ∈ subgroupSymplecticGroup_2 g :=
  symplecticGroupMembership_12 _ (single i j k + single j i k) _ (by simp [add_comm])
    (by simp [smul_add, smul_single])

lemma symplecticGroupMembership_2 (i j : Fin g) (k : ℤ) (hij : i ≠ j) :
    symplecticGroupInProof_6 i j k hij ∈ subgroupSymplecticGroup_2 g := by
  refine symplecticGroupMembership_4 _ _ _ (subIff_52.2 fun x y => ?_)
  simp only [add_sub_cancel_left, single_apply]
  split_ifs <;> simp

lemma symplecticGroupMembership_13 (p : Fin g) : symplecticGroupInProof_11 p ∈ subgroupSymplecticGroup_2 g := by
  refine symplecticGroupMembership_4 _ _ _ (subIff_52.2 fun x y => ?_)
  simp only [sub_sub_cancel_left, neg_apply, single_apply]
  split_ifs <;> simp

lemma symplecticGroupEqElim_2 (i : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (symplecticGroupInProof_12 i k).1 *ᵥ Sum.elim a c = Sum.elim (a + Pi.single i (2 * k * c i)) c := by
  rw [symplecticGroupInProof_12, symplecticGroupEqElim]
  congr 1
  funext x
  simp [single_mulVec, Pi.single_apply, Function.update_apply]

lemma symplecticGroupEqElim_4 (i : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (symplecticGroupInProof_10 i k).1 *ᵥ Sum.elim a c = Sum.elim a (Pi.single i (2 * k * a i) + c) := by
  rw [symplecticGroupInProof_10, symplecticGroupEqElim_8]
  congr 1
  funext x
  simp [single_mulVec, Pi.single_apply, Function.update_apply]

lemma symplecticGroupEqElim_6 (i j : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (symplecticGroupInProof_17 i j k).1 *ᵥ Sum.elim a c =
      Sum.elim (a + Pi.single i (2 * k * c j) + Pi.single j (2 * k * c i)) c := by
  rw [symplecticGroupInProof_17, symplecticGroupEqElim]
  congr 1
  funext x
  simp [add_mulVec, single_mulVec, Pi.single_apply, Function.update_apply, add_assoc]

lemma symplecticGroupEqElim_5 (i j : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (symplecticGroupInProof_16 i j k).1 *ᵥ Sum.elim a c =
      Sum.elim a (c + Pi.single i (2 * k * a j) + Pi.single j (2 * k * a i)) := by
  rw [symplecticGroupInProof_16, symplecticGroupEqElim_8]
  congr 1
  funext x
  simp [add_mulVec, single_mulVec, Pi.single_apply, Function.update_apply]
  ring

lemma symplecticGroupEqElim_3 (i j : Fin g) (k : ℤ) (hij : i ≠ j) (a c : Fin g → ℤ) :
    (symplecticGroupInProof_6 i j k hij).1 *ᵥ Sum.elim a c =
      Sum.elim (a + Pi.single i (2 * k * a j)) (c - Pi.single j (2 * k * c i)) := by
  rw [symplecticGroupInProof_6, blockDiagonalIdentity]
  congr 1 <;> funext x <;>
    simp [add_mulVec, sub_mulVec, single_mulVec, Pi.single_apply, Function.update_apply]

lemma symplecticGroupEqElim_7 (p : Fin g) (a c : Fin g → ℤ) :
    (symplecticGroupInProof_11 p).1 *ᵥ Sum.elim a c =
      Sum.elim (a - Pi.single p (2 * a p)) (c - Pi.single p (2 * c p)) := by
  rw [symplecticGroupInProof_11, blockDiagonalIdentity]
  congr 1 <;> funext x <;>
    simp [sub_mulVec, single_mulVec, Pi.single_apply, Function.update_apply]

lemma symplecticGroupInProof_4 {F : Finset (Fin g)} {i : Fin g} (hi : i ∈ F) (k : ℤ) :
    ElimSingleCondition F (symplecticGroupInProof_12 i k) := by
  intro j hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  constructor <;> rw [symplecticGroupEqElim_2] <;> congr 1 <;> funext x <;> simp [Pi.single_apply, hij]

lemma symplecticGroupInProof_5 {F : Finset (Fin g)} {i : Fin g} (hi : i ∈ F) (k : ℤ) :
    ElimSingleCondition F (symplecticGroupInProof_10 i k) := by
  intro j hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  constructor <;> rw [symplecticGroupEqElim_4] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, hij]

lemma symplecticGroupInProof_13 {F : Finset (Fin g)} {i j : Fin g} (hi : i ∈ F) (hj : j ∈ F)
    (k : ℤ) : ElimSingleCondition F (symplecticGroupInProof_17 i j k) := by
  intro l hl
  have hilImpl : i ≠ l := fun h => hl (h ▸ hi)
  have hjl : j ≠ l := fun h => hl (h ▸ hj)
  constructor <;> rw [symplecticGroupEqElim_6] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, hilImpl, hjl]

lemma symplecticGroupInProof_7 {F : Finset (Fin g)} {i j : Fin g} (hi : i ∈ F) (hj : j ∈ F)
    (k : ℤ) : ElimSingleCondition F (symplecticGroupInProof_16 i j k) := by
  intro l hl
  have hilImpl : i ≠ l := fun h => hl (h ▸ hi)
  have hjl : j ≠ l := fun h => hl (h ▸ hj)
  constructor <;> rw [symplecticGroupEqElim_5] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, hilImpl, hjl]

lemma symplecticGroupInProof_2 {F : Finset (Fin g)} {i j : Fin g} (hi : i ∈ F) (hj : j ∈ F)
    (k : ℤ) (hij : i ≠ j) : ElimSingleCondition F (symplecticGroupInProof_6 i j k hij) := by
  intro l hl
  have hilImpl : i ≠ l := fun h => hl (h ▸ hi)
  have hjl : j ≠ l := fun h => hl (h ▸ hj)
  constructor <;> rw [symplecticGroupEqElim_3] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, hilImpl, hjl]

lemma symplecticGroupInProof_8 {F : Finset (Fin g)} {p : Fin g} (hp : p ∈ F) :
    ElimSingleCondition F (symplecticGroupInProof_11 p) := by
  intro l hl
  have hplImpl : p ≠ l := fun h => hl (h ▸ hp)
  constructor <;> rw [symplecticGroupEqElim_7] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, hplImpl]

end Arithmetic.AbelianHeights.MemToSubmonoidClosureToSubmonoidTheory
