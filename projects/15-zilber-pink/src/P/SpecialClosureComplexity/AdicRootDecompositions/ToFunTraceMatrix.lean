import Mathlib
import P.SpecialClosureComplexity.AdicRootDecompositions.RelativeInequalityAt

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds
open Matrix

section subEqIffEqAdd_8
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] {T : Submodule K (MatrixMvPolynomialCondition n K)} (R : MemLineSpanInclData L T)

theorem valueEqZero_248 (k : Fin R.m) {s : MatrixMvPolynomialCondition n K} (hs : s ∈ T) : R.π k *ᵥ s = 0 := (R.continuousLinearMapProj k).2.2.2 s hs

theorem subEqIffEqAddEq_2 (k j : Fin R.m) : R.π k *ᵥ R.z j = if k = j then R.z j else 0 := by
  split_ifs with h
  · subst h; exact (R.continuousLinearMapProj k).2.1
  · exact (R.continuousLinearMapProj j).2.2.1 k h

theorem existsSubmoduleMemSpanSingleton_2 (k : Fin R.m) (y : MatrixMvPolynomialCondition n K) : ∃ c : K, R.π k *ᵥ y = c • R.z k := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 k)
  exact ⟨c, hc.symm⟩

theorem mulVecSmulEq_2 (k j : Fin R.m) (y : MatrixMvPolynomialCondition n K) :
    R.π k *ᵥ (R.π j *ᵥ y) = if k = j then R.π j *ᵥ y else 0 := by
  obtain ⟨c, hc⟩ := existsSubmoduleMemSpanSingleton_2 R j y
  rw [hc, mulVec_smul, subEqIffEqAddEq_2]
  split_ifs <;> simp

theorem iffDec (y : MatrixMvPolynomialCondition n K) : y ∈ T ↔ ∀ k, R.π k *ᵥ y = 0 := by
  constructor
  · intro hy k; exact valueEqZero_248 R k hy
  · intro h
    have := (R.dec y).1
    simpa [h] using this

theorem sumIdentity_354 {s : MatrixMvPolynomialCondition n K} (hs : s ∈ T) (y : MatrixMvPolynomialCondition n K) :
    ad L K s *ᵥ y = ∑ j, R.α j s • (R.π j *ᵥ y) := by
  have ht := (R.dec y).1
  have e1 : y = (y - ∑ j, R.π j *ᵥ y) + ∑ j, R.π j *ᵥ y := by abel
  conv_lhs => rw [e1]
  rw [mulVec_add, (R.mulEqDiagonal_2 s hs).1 _ ht, zero_add, mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨c, hc⟩ := existsSubmoduleMemSpanSingleton_2 R j y
  rw [hc, mulVec_smul, ((R.mulEqDiagonal_2 s hs).2 j).1, smul_comm]

theorem sumIdentityMulVecSumEq_3 {s : MatrixMvPolynomialCondition n K} (hs : s ∈ T) (k : Fin R.m) (y : MatrixMvPolynomialCondition n K) :
    R.π k *ᵥ (ad L K s *ᵥ y) = R.α k s • (R.π k *ᵥ y) := by
  rw [sumIdentity_354 R hs, mulVec_sum]
  simp_rw [mulVec_smul, mulVecSmulEq_2]
  simp

theorem tMembership_8 (i : Fin R.m) : R.c i ∈ T := (R.co i).1
theorem subEqIffEqAddEq_3 (i j : Fin R.m) : R.α j (R.c i) = (R.A i j : K) := ((R.co i).2.2 j).1
theorem valueNeZero_133 (i : Fin R.m) : R.z i ≠ 0 := (R.continuousLinearMapProj i).1

theorem subEqIffEqAddEq [CharZero K] (i : Fin R.m) : R.α i (R.c i) = 2 := by
  rw [subEqIffEqAddEq_3, (R.co i).2.1]; norm_num

theorem valueNeZero_280 [CharZero K] (i : Fin R.m) : ∃ s ∈ T, R.α i s ≠ 0 :=
  ⟨R.c i, tMembership_8 R i, by rw [subEqIffEqAddEq]; norm_num⟩

theorem existsPushNegInj (i j : Fin R.m) (h : i ≠ j) : ∃ s ∈ T, R.α i s ≠ R.α j s := by
  by_contra hc
  push_neg at hc
  exact h (R.inj i j hc)

theorem yIdentity_29 [CharZero K] (i : Fin R.m) {y : MatrixMvPolynomialCondition n K} (hy : ∀ s ∈ T, ad L K s *ᵥ y = R.α i s • y) :
    ∃ c : K, y = c • R.z i := by
  have hk : ∀ k, k ≠ i → R.π k *ᵥ y = 0 := by
    intro k hk
    obtain ⟨s, hs, hNeInProof⟩ := existsPushNegInj R k i hk
    have h1 := sumIdentityMulVecSumEq_3 R hs k y
    rw [hy s hs, mulVec_smul] at h1
    have : (R.α i s - R.α k s) • (R.π k *ᵥ y) = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h).symm hNeInProof
    · exact h
  obtain ⟨c, hc⟩ := existsSubmoduleMemSpanSingleton_2 R i y
  refine ⟨c, ?_⟩
  obtain ⟨s, hs, hNeInProof⟩ := valueNeZero_280 R i
  have e1 := hy s hs
  have e2 : ad L K s *ᵥ y = R.α i s • (R.π i *ᵥ y) := by
    rw [sumIdentity_354 R hs, Finset.sum_eq_single i (fun k _ hki => by rw [hk k hki, smul_zero])
      (fun h => absurd (Finset.mem_univ i) h)]
  have : R.α i s • (y - R.π i *ᵥ y) = 0 := by rw [smul_sub, ← e1, ← e2, sub_self]
  rcases smul_eq_zero.1 this with h | h
  · exact absurd h hNeInProof
  · rw [← hc]; exact sub_eq_zero.1 h

theorem valuationSubringEqI_3 (i : Fin R.m) : R.valuationSubringInProof_2 (R.valuationSubringInProof_2 i) = i :=
  R.inj _ _ fun s hs => by rw [((R.mulEqDiagonal_2 s hs).2 (R.valuationSubringInProof_2 i)).2, ((R.mulEqDiagonal_2 s hs).2 i).2, neg_neg]

theorem valuationSubringNeI [CharZero K] (i : Fin R.m) : R.valuationSubringInProof_2 i ≠ i := by
  intro h
  obtain ⟨s, hs, hNeInProof⟩ := valueNeZero_280 R i
  have := ((R.mulEqDiagonal_2 s hs).2 i).2
  rw [h] at this
  exact hNeInProof (by linear_combination this / 2)

end subEqIffEqAdd_8

section subEqIffEqAdd_2
variable {K : Type} [Field K] {N : ℕ}

theorem mulVecDotProductEq_13 {M : ℕ} (c : K) (A : FlipCondition M K) (x : MatrixMvPolynomialCondition M K) : (c • A) *ᵥ x = c • (A *ᵥ x) := by
  ext i; simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem aEqB_70 {M : ℕ} {A B : FlipCondition M K} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun y => by simp only [Matrix.toLin'_apply, h])

theorem aEqB_92 {M M' : ℕ} {A B : Matrix (Fin M') (Fin M) K} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun y => by simp only [Matrix.toLin'_apply, h])

theorem mulVecMulVecEq_2 {M : ℕ} {A e : FlipCondition M K} (h : A * e = e * A) (y : MatrixMvPolynomialCondition M K) : A *ᵥ (e *ᵥ y) = e *ᵥ (A *ᵥ y) := by
  rw [mulVec_mulVec, h, ← mulVec_mulVec]

theorem valueEqZero_990 [CharZero K] {H E F : FlipCondition N K} (hef : E * F - F * E = H) (hHLeExp : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : MatrixMvPolynomialCondition N K} (hvImpl : H *ᵥ v = 0) (h1 : E *ᵥ (E *ᵥ v) = 0)
    (h2 : F *ᵥ (F *ᵥ v) = 0) (h3 : F *ᵥ (F *ᵥ (E *ᵥ v)) = 0) : E *ᵥ v = 0 := by
  have A : ∀ x, E *ᵥ (F *ᵥ x) = F *ᵥ (E *ᵥ x) + H *ᵥ x := fun x => by
    have := congrArg (fun M => M *ᵥ x) hef
    simp only [sub_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_iff_eq_add'.1 this
  have B : ∀ x, H *ᵥ (E *ᵥ x) = E *ᵥ (H *ᵥ x) + (2 : K) • (E *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) hHLeExp
    simp only [sub_mulVec, ← mulVec_mulVec, mulVecDotProductEq_13] at this
    exact sub_eq_iff_eq_add'.1 this
  have C : ∀ x, H *ᵥ (F *ᵥ x) = F *ᵥ (H *ᵥ x) + (-2 : K) • (F *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) hhf
    simp only [sub_mulVec, ← mulVec_mulVec, mulVecDotProductEq_13] at this
    exact sub_eq_iff_eq_add'.1 this
  have hu : H *ᵥ (F *ᵥ v) = (-2 : K) • (F *ᵥ v) := by rw [C, hvImpl, mulVec_zero, zero_add]
  have hContinuousIdentity : F *ᵥ (E *ᵥ v) = E *ᵥ (F *ᵥ v) := by rw [A v, hvImpl, add_zero]
  have A' := A (F *ᵥ v)
  rw [h2, mulVec_zero, hu] at A'
  have hSubEqIffEqAdd_5 : F *ᵥ (F *ᵥ (E *ᵥ v)) = (2 : K) • (F *ᵥ v) := by
    rw [hContinuousIdentity, eq_sub_of_add_eq A'.symm]; simp
  have hu0 : F *ᵥ v = 0 := by
    rw [h3] at hSubEqIffEqAdd_5
    exact (smul_eq_zero.1 hSubEqIffEqAdd_5.symm).resolve_left two_ne_zero
  have hMulVecZeroIdentity_2 : F *ᵥ (E *ᵥ v) = 0 := by rw [hContinuousIdentity, hu0, mulVec_zero]
  have hAevalEqAlgebraMap_4 : H *ᵥ (E *ᵥ v) = (2 : K) • (E *ᵥ v) := by rw [B, hvImpl, mulVec_zero, zero_add]
  have A2 := A (E *ᵥ v)
  rw [hMulVecZeroIdentity_2, mulVec_zero, h1, mulVec_zero, zero_add, hAevalEqAlgebraMap_4] at A2
  exact (smul_eq_zero.1 A2.symm).resolve_left two_ne_zero

end subEqIffEqAdd_2


section subEqIffEqAdd
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K] {T : Submodule K (MatrixMvPolynomialCondition n K)} (R : MemLineSpanInclData L T)

include R in
theorem tMembership_5 {e : FlipCondition n K} (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) {s : MatrixMvPolynomialCondition n K} (hs : s ∈ T) :
    e *ᵥ s ∈ T := by
  rw [iffDec R]
  intro k
  have h0 : ad L K (R.c k) *ᵥ (e *ᵥ s) = 0 := by
    rw [mulVecMulVecEq_2 (hT _ (tMembership_8 R k)), (R.mulEqDiagonal_2 _ (tMembership_8 R k)).1 s hs, mulVec_zero]
  have := sumIdentityMulVecSumEq_3 R (tMembership_8 R k) k (e *ᵥ s)
  rw [h0, mulVec_zero, subEqIffEqAddEq] at this
  exact (smul_eq_zero.1 this.symm).resolve_left two_ne_zero

theorem mulVecSmulMulVecMulVecEq {e : FlipCondition n K} (he : e * e = e) (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) (i : Fin R.m) :
    e *ᵥ R.z i = R.z i ∨ e *ᵥ R.z i = 0 := by
  obtain ⟨c, hc⟩ := yIdentity_29 R i (y := e *ᵥ R.z i) fun s hs => by
    rw [mulVecMulVecEq_2 (hT s hs), ((R.mulEqDiagonal_2 s hs).2 i).1, mulVec_smul]
  have h2 : e *ᵥ (e *ᵥ R.z i) = e *ᵥ R.z i := by rw [mulVec_mulVec, he]
  rw [hc, mulVec_smul, hc, smul_smul] at h2
  have : (c * c - c) • R.z i = 0 := by rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.1 this with h | h
  · have : c * (c - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h0 | h1
    · right; rw [hc, h0, zero_smul]
    · left; rw [hc, sub_eq_zero.1 h1, one_smul]
  · exact absurd h (valueNeZero_133 R i)

theorem uniformPointsTMembershipEq {e : FlipCondition n K} (hcomImpl : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) {s : MatrixMvPolynomialCondition n K} (hs : s ∈ T) :
    R.α i (e *ᵥ s) = R.α i s := by
  have uniformPoints := tMembership_5 R hT hs
  have h1 : ad L K (e *ᵥ s) *ᵥ R.z i = R.α i s • R.z i := by
    rw [PureShimura.L.mulVecDotProductEq (L := L) (e *ᵥ s) (R.z i), mulVecMulVecEq_2 (hcomImpl _ hi) s, PureShimura.L.mulVecDotProductEq (L := L) (R.z i) s,
      ((R.mulEqDiagonal_2 s hs).2 i).1, mulVec_neg, neg_neg, mulVec_smul, hi]
  have h2 := ((R.mulEqDiagonal_2 _ uniformPoints).2 i).1
  rw [h1] at h2
  have : (R.α i s - R.α i (e *ᵥ s)) • R.z i = 0 := by rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.1 this with h | h
  · exact (sub_eq_zero.1 h).symm
  · exact absurd h (valueNeZero_133 R i)

theorem valuationSubringIdentity_23 {e : FlipCondition n K} (he : e * e = e) (hcomImpl : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) :
    e *ᵥ R.z (R.valuationSubringInProof_2 i) = R.z (R.valuationSubringInProof_2 i) := by
  rcases mulVecSmulMulVecMulVecEq R he hT (R.valuationSubringInProof_2 i) with h | h
  · exact h
  · exfalso
    have h0 : e *ᵥ R.c i = 0 := by
      show e *ᵥ (ad L K (R.z i) *ᵥ R.z (R.valuationSubringInProof_2 i)) = 0
      rw [← mulVecMulVecEq_2 (hcomImpl _ hi), h, mulVec_zero]
    have := uniformPointsTMembershipEq R hcomImpl hT hi (tMembership_8 R i)
    rw [h0, map_zero, subEqIffEqAddEq] at this
    exact two_ne_zero this.symm

theorem valuationSubringEq {e : FlipCondition n K} (he : e * e = e) (hcomImpl : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) :
    e *ᵥ R.c i = R.c i := by
  show e *ᵥ (ad L K (R.z i) *ᵥ R.z (R.valuationSubringInProof_2 i)) = ad L K (R.z i) *ᵥ R.z (R.valuationSubringInProof_2 i)
  rw [← mulVecMulVecEq_2 (hcomImpl _ hi), valuationSubringIdentity_23 R he hcomImpl hT hi]

theorem mulVecSmulSubSmulMem {β : MatrixMvPolynomialCondition n K → K} {y : MatrixMvPolynomialCondition n K} (hy : ∀ s ∈ T, ad L K s *ᵥ y = β s • y) {s₀ : MatrixMvPolynomialCondition n K}
    (hs₀ : s₀ ∈ T) (hb : β s₀ ≠ 0) :
    y = ∑ k, R.π k *ᵥ y ∧ ∀ k, R.π k *ᵥ y ≠ 0 → ∀ s ∈ T, R.α k s = β s := by
  have hk : ∀ k, R.π k *ᵥ y ≠ 0 → ∀ s ∈ T, R.α k s = β s := by
    intro k hk s hs
    have h1 := sumIdentityMulVecSumEq_3 R hs k y
    rw [hy s hs, mulVec_smul] at h1
    have : (β s - R.α k s) • (R.π k *ᵥ y) = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.1 this with h | h
    · exact (sub_eq_zero.1 h).symm
    · exact absurd h hk
  refine ⟨?_, hk⟩
  have e1 := hy s₀ hs₀
  rw [sumIdentity_354 R hs₀] at e1
  have e2 : ∑ j, R.α j s₀ • (R.π j *ᵥ y) = β s₀ • ∑ j, R.π j *ᵥ y := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : R.π j *ᵥ y = 0
    · rw [h, smul_zero, smul_zero]
    · rw [hk j h s₀ hs₀]
  rw [e2] at e1
  have : β s₀ • (y - ∑ j, R.π j *ᵥ y) = 0 := by rw [smul_sub, e1, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left hb)

theorem valuationSubringIdentity_19 (i : Fin R.m) :
    ad L K (R.z i) * ad L K (R.z (R.valuationSubringInProof_2 i)) - ad L K (R.z (R.valuationSubringInProof_2 i)) * ad L K (R.z i) = ad L K (R.c i) ∧
    ad L K (R.c i) * ad L K (R.z i) - ad L K (R.z i) * ad L K (R.c i) = (2 : K) • ad L K (R.z i) ∧
    ad L K (R.c i) * ad L K (R.z (R.valuationSubringInProof_2 i)) - ad L K (R.z (R.valuationSubringInProof_2 i)) * ad L K (R.c i) = (-2 : K) • ad L K (R.z (R.valuationSubringInProof_2 i)) := by
  refine ⟨(PureShimura.L.mulIdentity_3 _ _).symm, ?_, ?_⟩
  · rw [← PureShimura.L.mulIdentity_3, ((R.mulEqDiagonal_2 _ (tMembership_8 R i)).2 i).1, subEqIffEqAddEq, PureShimura.L.matrixMapSmulEq]
  · rw [← PureShimura.L.mulIdentity_3, ((R.mulEqDiagonal_2 _ (tMembership_8 R i)).2 (R.valuationSubringInProof_2 i)).1, ((R.mulEqDiagonal_2 _ (tMembership_8 R i)).2 i).2, subEqIffEqAddEq, PureShimura.L.matrixMapSmulEq]
    all_goals norm_num

theorem mulEqZero_50 {e : FlipCondition n K} (he : e * e = e) (hcomImpl : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (hslImpl : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.valuationSubringInProof_2 i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    (i : Fin R.m) (h : ∀ s ∈ T, R.α i (e *ᵥ s) = 0) : ad L K (R.z i) * e = 0 := by
  have hi : e *ᵥ R.z i = 0 := by
    rcases mulVecSmulMulVecMulVecEq R he hT i with h1 | h1
    · have := uniformPointsTMembershipEq R hcomImpl hT h1 (tMembership_8 R i)
      rw [h (R.c i) (tMembership_8 R i), subEqIffEqAddEq] at this
      exact absurd this.symm two_ne_zero
    · exact h1
  have hz : ∀ j, e *ᵥ R.z j = R.z j → ad L K (R.z i) *ᵥ R.z j = 0 := by
    intro j hj
    have hng := valuationSubringIdentity_23 R he hcomImpl hT hj
    have hij : i ≠ j := fun h' => valueNeZero_133 R i (by rw [← h'] at hj; rw [← hj, hi])
    have hinj : i ≠ R.valuationSubringInProof_2 j := fun h' => valueNeZero_133 R i (by rw [← h'] at hng; rw [← hng, hi])
    have hcj : R.α i (R.c j) = 0 := by rw [← valuationSubringEq R he hcomImpl hT hj]; exact h _ (tMembership_8 R j)
    obtain ⟨t1, t2, t3Impl⟩ := valuationSubringIdentity_19 R j
    have hvImpl : ad L K (R.c j) *ᵥ R.z i = 0 := by rw [((R.mulEqDiagonal_2 _ (tMembership_8 R j)).2 i).1, hcj, zero_smul]
    have h1 : ad L K (R.z j) *ᵥ (ad L K (R.z j) *ᵥ R.z i) = 0 := hslImpl j i hj hij hinj
    have h2 : ad L K (R.z (R.valuationSubringInProof_2 j)) *ᵥ (ad L K (R.z (R.valuationSubringInProof_2 j)) *ᵥ R.z i) = 0 :=
      hslImpl (R.valuationSubringInProof_2 j) i hng hinj (by rw [valuationSubringEqI_3]; exact hij)
    set w := ad L K (R.z j) *ᵥ R.z i with hw
    have hwt : ∀ s ∈ T, ad L K s *ᵥ w = (R.α i s + R.α j s) • w := by
      intro s hs
      rw [hw, PureShimura.L.arithmeticEqMvPolynomial, ((R.mulEqDiagonal_2 s hs).2 j).1, PureShimura.L.matrixMapSmulEq, mulVecDotProductEq_13, ((R.mulEqDiagonal_2 s hs).2 i).1, mulVec_smul,
        add_smul]
      abel
    have h3 : ad L K (R.z (R.valuationSubringInProof_2 j)) *ᵥ (ad L K (R.z (R.valuationSubringInProof_2 j)) *ᵥ w) = 0 := by
      have hb : R.α i (R.c j) + R.α j (R.c j) ≠ 0 := by rw [hcj, subEqIffEqAddEq]; norm_num
      obtain ⟨d1, d2⟩ := mulVecSmulSubSmulMem R hwt (tMembership_8 R j) hb
      rw [d1, mulVec_sum, mulVec_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : R.π k *ᵥ w = 0
      · rw [hk, mulVec_zero, mulVec_zero]
      · have hak := d2 k hk
        obtain ⟨c, hc⟩ := existsSubmoduleMemSpanSingleton_2 R k w
        have hkj : k ≠ R.valuationSubringInProof_2 j := by
          intro h'
          have := hak _ (tMembership_8 R j)
          rw [h', ((R.mulEqDiagonal_2 _ (tMembership_8 R j)).2 j).2, hcj, subEqIffEqAddEq] at this
          norm_num at this
        have hkj' : k ≠ R.valuationSubringInProof_2 (R.valuationSubringInProof_2 j) := by
          rw [valuationSubringEqI_3]
          intro h'
          obtain ⟨s, hs, hNeInProof⟩ := valueNeZero_280 R i
          have := hak s hs
          rw [h'] at this
          exact hNeInProof (by linear_combination -this)
        rw [hc, mulVec_smul, mulVec_smul, hslImpl (R.valuationSubringInProof_2 j) k hng hkj hkj', smul_zero]
    rw [PureShimura.L.mulVecDotProductEq (L := L) (R.z i) (R.z j), valueEqZero_990 t1 t2 t3Impl hvImpl h1 h2 h3, neg_zero]
  refine aEqB_70 fun y => ?_
  rw [← mulVec_mulVec, zero_mulVec]
  have hd : e *ᵥ y = e *ᵥ (y - ∑ j, R.π j *ᵥ y) + ∑ j, e *ᵥ (R.π j *ᵥ y) := by
    rw [← mulVec_sum, ← mulVec_add, sub_add_cancel]
  rw [hd, mulVec_add, mulVec_sum]
  have ht : ad L K (R.z i) *ᵥ (e *ᵥ (y - ∑ j, R.π j *ᵥ y)) = 0 := by
    have hT' := tMembership_5 R hT (R.dec y).1
    rw [PureShimura.L.mulVecDotProductEq, ((R.mulEqDiagonal_2 _ hT').2 i).1, h _ (R.dec y).1, zero_smul, neg_zero]
  rw [ht, zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨c, hc⟩ := existsSubmoduleMemSpanSingleton_2 R j y
  rw [hc, mulVec_smul, mulVec_smul]
  rcases mulVecSmulMulVecMulVecEq R he hT j with hj | hj
  · rw [hj, hz j hj, smul_zero]
  · rw [hj, mulVec_zero, smul_zero]

end subEqIffEqAdd

section subEqIffEqAdd_7
variable {K : Type} [Field K] [CharZero K] {N : ℕ}

theorem linearIndependentEnd {H : FlipCondition N K} (a : K) (w : ℕ → MatrixMvPolynomialCondition N K) (hw : ∀ j, w j ≠ 0) (hH : ∀ j : ℕ, H *ᵥ w j = (a + 2 * j) • w j) :
    False := by
  have hli : LinearIndependent K w := by
    refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' H) (fun j : ℕ => a + 2 * j) ?_ w fun j => ?_
    · intro i j hij
      have : (2 : K) * i = 2 * j := by simpa using hij
      exact_mod_cast (mul_right_injective₀ (two_ne_zero : (2 : K) ≠ 0) this)
    · exact ⟨Module.End.mem_eigenspace_iff.2 (by rw [Matrix.toLin'_apply, hH]), hw j⟩
  have := hli.finite
  exact not_finite ℕ

theorem subMulVecMulVecMulVec {H E F : FlipCondition N K} (hef : E * F - F * E = H) (hHLeExp : H * E - E * H = (2 : K) • E)
    {u : MatrixMvPolynomialCondition N K} (hu : u ≠ 0) (lam : K) (hH : H *ᵥ u = lam • u) (hF : F *ᵥ u = 0)
    (hl : ∀ j : ℕ, ((j : K) + 1) * (lam + j) ≠ 0) : False := by
  have A : ∀ x, E *ᵥ (F *ᵥ x) = F *ᵥ (E *ᵥ x) + H *ᵥ x := fun x => by
    have := congrArg (fun M => M *ᵥ x) hef
    simp only [sub_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_iff_eq_add'.1 this
  have B : ∀ x, H *ᵥ (E *ᵥ x) = E *ᵥ (H *ᵥ x) + (2 : K) • (E *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) hHLeExp
    simp only [sub_mulVec, ← mulVec_mulVec, mulVecDotProductEq_13] at this
    exact sub_eq_iff_eq_add'.1 this
  let w : ℕ → MatrixMvPolynomialCondition N K := fun j => (E ^ j) *ᵥ u
  have hAsIdealIdentity : ∀ j, w (j + 1) = E *ᵥ w j := fun j => by
    simp only [w]; rw [pow_succ', ← mulVec_mulVec]
  have hAevalEqAlgebraMap_4 : ∀ j : ℕ, H *ᵥ w j = (lam + 2 * j) • w j := by
    intro j
    induction j with
    | zero => simpa [w] using hH
    | succ j ih =>
      rw [hAsIdealIdentity, B, ih, mulVec_smul, ← add_smul]
      congr 1; push_cast; ring
  have hContinuousIdentity : ∀ j : ℕ, F *ᵥ w (j + 1) = (-(((j : K) + 1) * (lam + j))) • w j := by
    intro j
    induction j with
    | zero =>
      rw [hAsIdealIdentity]
      have := A (w 0)
      simp only [w, pow_zero, one_mulVec] at this ⊢
      rw [hF, mulVec_zero] at this
      rw [hH] at this
      have h2 : F *ᵥ (E *ᵥ u) = -(lam • u) := by rw [eq_neg_iff_add_eq_zero, ← this]
      rw [h2]; simp
    | succ j ih =>
      rw [hAsIdealIdentity (j + 1)]
      have := A (w (j + 1))
      rw [ih, mulVec_smul, ← hAsIdealIdentity j, hAevalEqAlgebraMap_4] at this
      have h2 : F *ᵥ (E *ᵥ w (j + 1)) = (-(((j : K) + 1) * (lam + j))) • w (j + 1) - (lam + 2 * ((j + 1 : ℕ) : K)) • w (j + 1) := by
        rw [this]; abel
      rw [h2, ← sub_smul]
      congr 1
      push_cast; ring
  have hnz : ∀ j, w j ≠ 0 := by
    intro j
    induction j with
    | zero => simpa [w] using hu
    | succ j ih =>
      intro h0
      have := hContinuousIdentity j
      rw [h0, mulVec_zero] at this
      exact ih ((smul_eq_zero.1 this.symm).resolve_left (neg_ne_zero.2 (hl j)))
  exact linearIndependentEnd lam w hnz hAevalEqAlgebraMap_4

theorem mLeOne {H E F : FlipCondition N K} (hef : E * F - F * E = H) (hHLeExp : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : MatrixMvPolynomialCondition N K} (hv0Impl : v ≠ 0) (m : ℤ) (hvImpl : H *ᵥ v = (m : K) • v)
    (h1 : E *ᵥ (E *ᵥ v) = 0) (h2 : F *ᵥ (F *ᵥ v) = 0) : m ≤ 1 := by
  have A : ∀ x, E *ᵥ (F *ᵥ x) = F *ᵥ (E *ᵥ x) + H *ᵥ x := fun x => by
    have := congrArg (fun M => M *ᵥ x) hef
    simp only [sub_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_iff_eq_add'.1 this
  have B : ∀ x, H *ᵥ (E *ᵥ x) = E *ᵥ (H *ᵥ x) + (2 : K) • (E *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) hHLeExp
    simp only [sub_mulVec, ← mulVec_mulVec, mulVecDotProductEq_13] at this
    exact sub_eq_iff_eq_add'.1 this
  have C : ∀ x, H *ᵥ (F *ᵥ x) = F *ᵥ (H *ᵥ x) + (-2 : K) • (F *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) hhf
    simp only [sub_mulVec, ← mulVec_mulVec, mulVecDotProductEq_13] at this
    exact sub_eq_iff_eq_add'.1 this
  by_contra hm
  push_neg at hm
  have hlam : ∀ (k : ℤ), 1 ≤ k → ∀ j : ℕ, ((j : K) + 1) * ((k : K) + j) ≠ 0 := by
    intro k hk j
    have e1 : ((j : K) + 1) * ((k : K) + j) = (((j + 1 : ℤ) * (k + j) : ℤ) : K) := by push_cast; ring
    rw [e1, Int.cast_ne_zero]
    have : (0 : ℤ) < (j + 1) * (k + j) := by apply mul_pos <;> omega
    exact this.ne'
  have valuationAeval : H *ᵥ (F *ᵥ v) = ((m - 2 : ℤ) : K) • (F *ᵥ v) := by
    rw [C, hvImpl, mulVec_smul, ← add_smul]; congr 1; push_cast; ring
  by_cases hu : F *ᵥ v = 0
  · exact subMulVecMulVecMulVec hef hHLeExp hv0Impl (m : K) hvImpl hu (hlam m (by omega))
  by_cases hMBound : 3 ≤ m
  · exact subMulVecMulVecMulVec hef hHLeExp hu _ valuationAeval h2 (hlam (m - 2) (by omega))
  have hm2Impl : m = 2 := by omega
  subst hm2Impl
  have hHouse : H *ᵥ (F *ᵥ v) = 0 := by rw [valuationAeval]; all_goals norm_num
  have hSubEqIffEqAdd : F *ᵥ (E *ᵥ (F *ᵥ v)) = 0 := by
    have := A (F *ᵥ v)
    rw [h2, mulVec_zero, hHouse, add_zero] at this
    exact this.symm
  have hSubEqIffEqAdd_3 : H *ᵥ (E *ᵥ (F *ᵥ v)) = ((2 : ℤ) : K) • (E *ᵥ (F *ᵥ v)) := by
    rw [B, hHouse, mulVec_zero, zero_add]; all_goals norm_num
  have squarefreeInProof_10 : E *ᵥ (F *ᵥ v) = 0 := by
    by_contra hNeInProof
    exact subMulVecMulVecMulVec hef hHLeExp hNeInProof _ hSubEqIffEqAdd_3 hSubEqIffEqAdd (hlam 2 (by norm_num))
  have hContinuousIdentity : F *ᵥ (E *ᵥ v) = (-2 : K) • v := by
    have := A v
    rw [squarefreeInProof_10, hvImpl] at this
    have h' : F *ᵥ (E *ᵥ v) = -(((2 : ℤ) : K) • v) := by rw [eq_neg_iff_add_eq_zero, ← this]
    rw [h']; all_goals norm_num
  have hAevalEqAlgebraMap_4 : H *ᵥ (E *ᵥ v) = (4 : K) • (E *ᵥ v) := by
    rw [B, hvImpl, mulVec_smul, ← add_smul]; all_goals norm_num
  have hMulVecZeroIdentity : E *ᵥ (F *ᵥ (E *ᵥ v)) = (4 : K) • (E *ᵥ v) := by rw [A, h1, mulVec_zero, zero_add, hAevalEqAlgebraMap_4]
  have hSubEqIffEqAdd_8 : H *ᵥ (F *ᵥ (E *ᵥ v)) = (2 : K) • (F *ᵥ (E *ᵥ v)) := by
    rw [C, hAevalEqAlgebraMap_4, mulVec_smul, ← add_smul]; all_goals norm_num
  have hSubEqIffEqAdd_4 : E *ᵥ (F *ᵥ (F *ᵥ (E *ᵥ v))) = (6 : K) • (F *ᵥ (E *ᵥ v)) := by
    rw [A, hMulVecZeroIdentity, mulVec_smul, hSubEqIffEqAdd_8, ← add_smul]; all_goals norm_num
  have h0 : E *ᵥ (F *ᵥ (F *ᵥ (E *ᵥ v))) = 0 := by
    rw [hContinuousIdentity, mulVec_smul, mulVec_smul, squarefreeInProof_10, smul_zero]
  rw [h0, hContinuousIdentity, smul_smul] at hSubEqIffEqAdd_4
  have := (smul_eq_zero.1 hSubEqIffEqAdd_4.symm).resolve_right hv0Impl
  norm_num at this

theorem oneBound_331 {H E F : FlipCondition N K} (hef : E * F - F * E = H) (hHLeExp : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : MatrixMvPolynomialCondition N K} (hv0Impl : v ≠ 0) (m : ℤ) (hvImpl : H *ᵥ v = (m : K) • v)
    (h1 : E *ᵥ (E *ᵥ v) = 0) (h2 : F *ᵥ (F *ᵥ v) = 0) : |m| ≤ 1 := by
  have a1 := mLeOne hef hHLeExp hhf hv0Impl m hvImpl h1 h2
  have a2 := mLeOne (H := -H) (E := F) (F := E) (by rw [← hef]; abel)
    (by rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, hhf, neg_smul, neg_neg])
    (by rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, hHLeExp, neg_smul])
    hv0Impl (-m) (by rw [neg_mulVec, hvImpl]; push_cast; rw [neg_smul]) h2 h1
  rw [abs_le]; constructor <;> omega

end subEqIffEqAdd_7

section subEqIffEqAdd_5
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K] {T : Submodule K (MatrixMvPolynomialCondition n K)} (R : MemLineSpanInclData L T)

theorem oneBound_490 {e : FlipCondition n K} (he : e * e = e) (hcomImpl : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (hslImpl : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.valuationSubringInProof_2 i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) (j : Fin R.m) (h1 : j ≠ i) (h2 : j ≠ R.valuationSubringInProof_2 i) : |R.A i j| ≤ 1 := by
  obtain ⟨t1, t2, t3Impl⟩ := valuationSubringIdentity_19 R i
  have hng := valuationSubringIdentity_23 R he hcomImpl hT hi
  refine oneBound_331 t1 t2 t3Impl (valueNeZero_133 R j) (R.A i j) ?_ (hslImpl i j hi h1 h2) (hslImpl (R.valuationSubringInProof_2 i) j hng ?_ ?_)
  · rw [((R.mulEqDiagonal_2 _ (tMembership_8 R i)).2 j).1, subEqIffEqAddEq_3]
  · exact h2
  · rw [valuationSubringEqI_3]; exact h1

theorem valuationSubringIdentity_43 (i : Fin R.m) : R.A i (R.valuationSubringInProof_2 i) = -2 := by
  have h := subEqIffEqAddEq_3 R i (R.valuationSubringInProof_2 i)
  rw [((R.mulEqDiagonal_2 _ (tMembership_8 R i)).2 i).2, subEqIffEqAddEq] at h
  exact_mod_cast h.symm

theorem subEqIffEqAddEq_4 (i : Fin R.m) : R.A i i = 2 := (R.co i).2.1

theorem iccValuationSubring {e : FlipCondition n K} (he : e * e = e) (hcomImpl : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (hslImpl : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.valuationSubringInProof_2 i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) : Zd L 2 (R.c i) := by
  have hA : ∀ j, R.A i j ∈ Set.Icc (-(2 : ℕ) : ℤ) (2 : ℕ) := by
    intro j
    by_cases h1 : j = i
    · subst h1; rw [subEqIffEqAddEq_4]; norm_num
    by_cases h2 : j = R.valuationSubringInProof_2 i
    · subst h2; rw [valuationSubringIdentity_43]; norm_num
    have := oneBound_490 R he hcomImpl hT hslImpl hi j h1 h2
    rw [abs_le] at this
    constructor <;> push_cast <;> omega
  rw [Zd, eq_top_iff]
  intro y _
  have hy : y = (y - ∑ j, R.π j *ᵥ y) + ∑ j, R.π j *ᵥ y := by abel
  rw [hy]
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun j _ => ?_)
  · refine Submodule.mem_iSup_of_mem (0 : ℤ) (Submodule.mem_iSup_of_mem (by norm_num) ?_)
    rw [wt, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, (R.mulEqDiagonal_2 _ (tMembership_8 R i)).1 _ (R.dec y).1]
    simp
  · refine Submodule.mem_iSup_of_mem (R.A i j) (Submodule.mem_iSup_of_mem (hA j) ?_)
    rw [wt, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
    obtain ⟨c, hc⟩ := existsSubmoduleMemSpanSingleton_2 R j y
    rw [hc, mulVec_smul, ((R.mulEqDiagonal_2 _ (tMembership_8 R i)).2 j).1, subEqIffEqAddEq_3, smul_comm]

end subEqIffEqAdd_5

section subEqIffEqAdd_3
variable {n n' : ℕ} {L : LieLattice n} {L' : LieLattice n'} {K : Type} [Field K] [CharZero K]

theorem aEqZero_18 {e : FlipCondition n K} {e' : FlipCondition n' K} {ψ : Matrix (Fin n') (Fin n) K} (hp : matrixInProof_9 L L' e e' ψ) :
    ∀ a, e *ᵥ a = a → ψ *ᵥ a = 0 → a = 0 := by
  obtain ⟨⟨he, -, hcomImpl, -, mvPolynomialInProof_1025⟩, ⟨-, -, -, ⟨a', ha'⟩, -⟩, hpe, hr, hpa⟩ := hp
  let V : Submodule K (MatrixMvPolynomialCondition n K) := LinearMap.ker ψ.mulVecLin ⊓ LinearMap.range e.mulVecLin
  have hV : V ≤ LinearMap.range e.mulVecLin := inf_le_right
  have hinv : ∀ a, ∀ y ∈ V, ad L K (e *ᵥ a) *ᵥ y ∈ V := by
    intro a y hy
    obtain ⟨hy1, ⟨y', hy'⟩⟩ := hy
    have hCoeffIdentity_8 : ψ *ᵥ y = 0 := hy1
    have hBaseChangeEqAdd : e *ᵥ y' = y := hy'
    have hSingleIdentityDivisibility : e *ᵥ (e *ᵥ a) = e *ᵥ a := by rw [mulVec_mulVec, he]
    refine ⟨?_, ⟨ad L K (e *ᵥ a) *ᵥ y', ?_⟩⟩
    · show ψ *ᵥ (ad L K (e *ᵥ a) *ᵥ y) = 0
      rw [mulVec_mulVec, hpa, ← mulVec_mulVec, hCoeffIdentity_8, mulVec_zero]
    · show e *ᵥ (ad L K (e *ᵥ a) *ᵥ y') = ad L K (e *ᵥ a) *ᵥ y
      rw [← mulVecMulVecEq_2 (hcomImpl _ hSingleIdentityDivisibility), hBaseChangeEqAdd]
  rcases mvPolynomialInProof_1025 V hV hinv with h0 | h1
  · intro a ha hAddDistinct_3
    have : a ∈ V := ⟨hAddDistinct_3, ⟨a, ha⟩⟩
    rw [h0] at this
    exact (Submodule.mem_bot K).1 this
  · exfalso
    have hψ : ψ = 0 := by
      refine aEqB_92 fun y => ?_
      have : e *ᵥ y ∈ V := by rw [h1]; exact ⟨y, rfl⟩
      have h2 : ψ *ᵥ (e *ᵥ y) = 0 := this.1
      rw [← hpe, ← mulVec_mulVec, h2, zero_mulVec]
    have heImpl : e' = 0 := by
      refine aEqB_92 fun y => ?_
      have : e' *ᵥ y ∈ LinearMap.range e'.mulVecLin := ⟨y, rfl⟩
      rw [← hr, hψ] at this
      obtain ⟨x, hx⟩ := this
      have hx' : (0 : Matrix (Fin n') (Fin n) K) *ᵥ x = e' *ᵥ y := hx
      rw [zero_mulVec] at hx'
      rw [← hx', zero_mulVec]
    apply ha'
    rw [heImpl, zero_mulVec, PureShimura.L.valueEqZero, zero_mul]

end subEqIffEqAdd_3

section subEqIffEqAdd_4
variable {K : Type} [Field K] [CharZero K] {N : ℕ}

theorem powIdentity_1148 {H E : FlipCondition N K} (hHLeExp : H * E - E * H = (2 : K) • E) {v : MatrixMvPolynomialCondition N K} {μ : K} (hvImpl : H *ᵥ v = μ • v) :
    ∀ j : ℕ, H *ᵥ ((E ^ j) *ᵥ v) = (μ + 2 * j) • ((E ^ j) *ᵥ v) := by
  have B : ∀ x, H *ᵥ (E *ᵥ x) = E *ᵥ (H *ᵥ x) + (2 : K) • (E *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) hHLeExp
    simp only [sub_mulVec, ← mulVec_mulVec, mulVecDotProductEq_13] at this
    exact sub_eq_iff_eq_add'.1 this
  intro j
  induction j with
  | zero => simpa using hvImpl
  | succ j ih =>
    rw [pow_succ', ← mulVec_mulVec, B, ih, mulVec_smul, ← add_smul]
    congr 1; push_cast; ring

theorem powEqLam_2 {H E F : FlipCondition N K} (hef : E * F - F * E = H) (hHLeExp : H * E - E * H = (2 : K) • E)
    {u : MatrixMvPolynomialCondition N K} (lam : K) (hH : H *ᵥ u = lam • u) (hF : F *ᵥ u = 0) :
    ∀ j : ℕ, F *ᵥ ((E ^ (j + 1)) *ᵥ u) = (-(((j : K) + 1) * (lam + j))) • ((E ^ j) *ᵥ u) := by
  have A : ∀ x, E *ᵥ (F *ᵥ x) = F *ᵥ (E *ᵥ x) + H *ᵥ x := fun x => by
    have := congrArg (fun M => M *ᵥ x) hef
    simp only [sub_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_iff_eq_add'.1 this
  have hAevalEqAlgebraMap_4 := powIdentity_1148 hHLeExp hH
  have hAsIdealIdentity : ∀ j : ℕ, (E ^ (j + 1)) *ᵥ u = E *ᵥ ((E ^ j) *ᵥ u) := fun j => by rw [pow_succ', ← mulVec_mulVec]
  intro j
  induction j with
  | zero =>
    rw [hAsIdealIdentity]
    have := A u
    simp only [pow_zero, one_mulVec] at this ⊢
    rw [hF, mulVec_zero, hH] at this
    have h2 : F *ᵥ (E *ᵥ u) = -(lam • u) := by rw [eq_neg_iff_add_eq_zero, ← this]
    rw [h2]; simp
  | succ j ih =>
    rw [hAsIdealIdentity (j + 1)]
    have := A ((E ^ (j + 1)) *ᵥ u)
    rw [ih, mulVec_smul, ← hAsIdealIdentity j, hAevalEqAlgebraMap_4] at this
    have h2 : F *ᵥ (E *ᵥ ((E ^ (j + 1)) *ᵥ u)) = (-(((j : K) + 1) * (lam + j))) • ((E ^ (j + 1)) *ᵥ u) -
        (lam + 2 * ((j + 1 : ℕ) : K)) • ((E ^ (j + 1)) *ᵥ u) := by
      rw [this]; abel
    rw [h2, ← sub_smul]
    congr 1
    push_cast; ring

theorem powDistinct_18 {H E : FlipCondition N K} (hHLeExp : H * E - E * H = (2 : K) • E) {v : MatrixMvPolynomialCondition N K} (hv0Impl : v ≠ 0) (μ : K)
    (hvImpl : H *ᵥ v = μ • v) : ∃ k : ℕ, (E ^ k) *ᵥ v ≠ 0 ∧ E *ᵥ ((E ^ k) *ᵥ v) = 0 := by
  classical
  have hex : ∃ j, (E ^ j) *ᵥ v = 0 := by
    by_contra h
    push_neg at h
    exact linearIndependentEnd μ (fun j => (E ^ j) *ᵥ v) h (powIdentity_1148 hHLeExp hvImpl)
  have hj0 : (E ^ Nat.find hex) *ᵥ v = 0 := Nat.find_spec hex
  have hpos : Nat.find hex ≠ 0 := by
    intro h
    rw [h, pow_zero, one_mulVec] at hj0
    exact hv0Impl hj0
  refine ⟨Nat.find hex - 1, Nat.find_min hex (by omega), ?_⟩
  rw [mulVec_mulVec, ← pow_succ', Nat.sub_add_cancel (by omega)]
  exact hj0

theorem addIdentity_913 {H E F : FlipCondition N K} (hef : E * F - F * E = H) (hHLeExp : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : MatrixMvPolynomialCondition N K} (hv0Impl : v ≠ 0) (μ : K) (hvImpl : H *ᵥ v = μ • v) :
    ∃ k : ℤ, μ = k ∧ k + 1 ≤ N := by
  obtain ⟨k, hk0Impl, hk1Impl⟩ := powDistinct_18 hHLeExp hv0Impl μ hvImpl
  have hAevalEqAlgebraMap_4 : H *ᵥ ((E ^ k) *ᵥ v) = (μ + 2 * k) • ((E ^ k) *ᵥ v) := powIdentity_1148 hHLeExp hvImpl k
  have hMulEqAbel : F * E - E * F = -H := by rw [← hef]; abel
  have hMulIdentity_440 : (-H) * F - F * (-H) = (2 : K) • F := by
    rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, hhf, neg_smul, neg_neg]
  have hPowEqNegMulVec : (-H) *ᵥ ((E ^ k) *ᵥ v) = (-(μ + 2 * k)) • ((E ^ k) *ᵥ v) := by rw [neg_mulVec, hAevalEqAlgebraMap_4, neg_smul]
  have c2 := powEqLam_2 hMulEqAbel hMulIdentity_440 (-(μ + 2 * k)) hPowEqNegMulVec hk1Impl
  obtain ⟨J, hJ0Impl, hJ1⟩ := powDistinct_18 hMulIdentity_440 hk0Impl _ hPowEqNegMulVec
  have hPowEqPowSucc_10 : (F ^ (J + 1)) *ᵥ ((E ^ k) *ᵥ v) = 0 := by rw [pow_succ', ← mulVec_mulVec]; exact hJ1
  have hc := c2 J
  rw [hPowEqPowSucc_10, mulVec_zero] at hc
  have hcoefImpl : ((J : K) + 1) * (-(μ + 2 * k) + J) = 0 := by
    have := (smul_eq_zero.1 hc.symm).resolve_right hJ0Impl
    linear_combination -this
  have hAddNeSuccNeZero : (J : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero J
  have hμ : μ = (J : K) - 2 * k := by
    have := (mul_eq_zero.1 hcoefImpl).resolve_left hAddNeSuccNeZero
    linear_combination -this
  have hnz : ∀ j : Fin (J + 1), (F ^ (j : ℕ)) *ᵥ ((E ^ k) *ᵥ v) ≠ 0 := by
    intro j h0
    apply hJ0Impl
    have hj : (j : ℕ) ≤ J := Nat.lt_succ_iff.1 j.2
    rw [show J = (J - j) + j by omega, pow_add, ← mulVec_mulVec, h0, mulVec_zero]
  have hli : LinearIndependent K (fun j : Fin (J + 1) => (F ^ (j : ℕ)) *ᵥ ((E ^ k) *ᵥ v)) := by
    refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' (-H))
      (fun j : Fin (J + 1) => -(μ + 2 * k) + 2 * (j : ℕ)) ?_ _ fun j => ?_
    · intro i j hij
      have : (2 : K) * (i : ℕ) = 2 * (j : ℕ) := by simpa using hij
      have := mul_right_injective₀ (two_ne_zero : (2 : K) ≠ 0) this
      exact Fin.ext (by exact_mod_cast this)
    · exact ⟨Module.End.mem_eigenspace_iff.2 (by rw [Matrix.toLin'_apply, powIdentity_1148 hMulIdentity_440 hPowEqNegMulVec]), hnz j⟩
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fin_fun] at hcard
  refine ⟨(J : ℤ) - 2 * k, by rw [hμ]; push_cast; ring, by omega⟩

theorem addIdentity_1172 {H E F : FlipCondition N K} (hef : E * F - F * E = H) (hHLeExp : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : MatrixMvPolynomialCondition N K} (hv0Impl : v ≠ 0) (μ : K) (hvImpl : H *ᵥ v = μ • v) :
    ∃ k : ℤ, μ = k ∧ |k| + 1 ≤ N := by
  obtain ⟨k, hk, hk1Impl⟩ := addIdentity_913 hef hHLeExp hhf hv0Impl μ hvImpl
  obtain ⟨k', hk', hk1'⟩ := addIdentity_913 (H := -H) (E := F) (F := E) (by rw [← hef]; abel)
    (by rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, hhf, neg_smul, neg_neg])
    (by rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, hHLeExp, neg_smul])
    hv0Impl (-μ) (by rw [neg_mulVec, hvImpl, neg_smul])
  have : k' = -k := by
    have : ((k' : ℤ) : K) = ((-k : ℤ) : K) := by push_cast; rw [← hk', hk]
    exact_mod_cast this
  refine ⟨k, hk, ?_⟩
  rcases abs_cases k with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> omega

theorem existsSumMultiset {F : Type} [Field F] [CharZero F] (D : ℕ) (s : Multiset F) (h : ∀ ρ ∈ s, ∃ t : ℕ, t ≤ D ∧ ρ = t) :
    ∃ q : ℕ, s.sum = q ∧ q ≤ Multiset.card s * D ∧ ((4 : F) ∈ s → 4 ≤ q) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | cons a s ih =>
    obtain ⟨q, hq, coeffCondition_101, hq4⟩ := ih fun ρ hρ => h ρ (Multiset.mem_cons_of_mem hρ)
    obtain ⟨t, hRangeEqBy, rfl⟩ := h a (by simp)
    refine ⟨t + q, by rw [Multiset.sum_cons, hq]; push_cast; ring, ?_, ?_⟩
    · rw [Multiset.card_cons]
      calc t + q ≤ D + Multiset.card s * D := Nat.add_le_add hRangeEqBy coeffCondition_101
        _ = (Multiset.card s + 1) * D := by ring
    · intro h4
      rcases Multiset.mem_cons.1 h4 with h4 | h4
      · have : t = 4 := by exact_mod_cast h4.symm
        omega
      · have := hq4 h4
        omega

theorem mulVecDotProductEq_24 {F : Type} [Field F] (f : K →+* F) {M : ℕ} (S : FlipCondition M K) (v : MatrixMvPolynomialCondition M K) :
    S.map f *ᵥ (f ∘ v) = f ∘ (S *ᵥ v) := by
  funext i; simp [mulVec, dotProduct, map_sum]

theorem existsTrace (S : FlipCondition N K) (D : ℕ)
    (hS : ∀ (ρ : AlgebraicClosure K) (v : MatrixMvPolynomialCondition N (AlgebraicClosure K)), v ≠ 0 →
      S.map (algebraMap K (AlgebraicClosure K)) *ᵥ v = ρ • v → ∃ t : ℕ, t ≤ D ∧ ρ = t) :
    ∃ q : ℕ, S.trace = q ∧ q ≤ N * D ∧ ((∃ v : MatrixMvPolynomialCondition N K, v ≠ 0 ∧ S *ᵥ v = (4 : K) • v) → 4 ≤ q) := by
  classical
  haveI : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  set f := algebraMap K (AlgebraicClosure K)
  set S' := S.map f
  have logHeightLeFinrank : ∀ ρ : AlgebraicClosure K, S'.charpoly.IsRoot ρ → ∃ v, v ≠ 0 ∧ S' *ᵥ v = ρ • v := by
    intro ρ hρ
    rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hρ
    obtain ⟨v, hv0Impl, hvImpl⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hρ
    refine ⟨v, hv0Impl, ?_⟩
    rw [sub_mulVec, sub_eq_zero] at hvImpl
    rw [← hvImpl]
    ext i
    simp [Matrix.scalar_apply, mulVec_diagonal]
  have oneLeExpExp : ∀ ρ ∈ S'.charpoly.roots, ∃ t : ℕ, t ≤ D ∧ ρ = t := by
    intro ρ hρ
    obtain ⟨v, hv0Impl, hvImpl⟩ := logHeightLeFinrank ρ ((Polynomial.mem_roots (Matrix.charpoly_monic S').ne_zero).1 hρ)
    exact hS ρ v hv0Impl hvImpl
  obtain ⟨q, hq, coeffCondition_101, hq4⟩ := existsSumMultiset D _ oneLeExpExp
  have hcard : Multiset.card S'.charpoly.roots = N := by
    rw [Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits _), Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  have htrImpl : f S.trace = q := by
    rw [← hq, ← Matrix.trace_eq_sum_roots_charpoly]
    simp [S', Matrix.trace, map_sum]
  refine ⟨q, f.injective (by rw [htrImpl, map_natCast]), by rw [← hcard]; exact coeffCondition_101, ?_⟩
  rintro ⟨v, hv0Impl, hvImpl⟩
  apply hq4
  have hv' : S' *ᵥ (f ∘ v) = (4 : AlgebraicClosure K) • (f ∘ v) := by
    rw [mulVecDotProductEq_24, hvImpl]
    funext i
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_ofNat]
  have hNeInProof : f ∘ v ≠ 0 := by
    intro h
    apply hv0Impl
    funext i
    have := congrFun h i
    simpa using this
  rw [Polynomial.mem_roots (Matrix.charpoly_monic S').ne_zero, Polynomial.IsRoot, Matrix.eval_charpoly]
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨f ∘ v, hNeInProof, ?_⟩
  rw [sub_mulVec, hv', sub_eq_zero]
  ext i
  simp [Matrix.scalar_apply, mulVec_diagonal]

theorem mulIdentity_1230 {F : Type} [Field F] (f : K →+* F) {A B C : FlipCondition N K} (c : K) (h : A * B - B * A = c • C) :
    A.map f * B.map f - B.map f * A.map f = f c • C.map f := by
  ext i j
  have := congrArg (fun M => f (M i j)) h
  simpa [Matrix.mul_apply, map_sum, Matrix.sub_apply, Matrix.smul_apply] using this

theorem mulIdentity_1546 {F : Type} [Field F] (f : K →+* F) {A B C : FlipCondition N K} (h : A * B - B * A = C) :
    A.map f * B.map f - B.map f * A.map f = C.map f := by
  ext i j
  have := congrArg (fun M => f (M i j)) h
  simpa [Matrix.mul_apply, map_sum, Matrix.sub_apply] using this

theorem existsTrace_2 {H E F : FlipCondition N K} (hef : E * F - F * E = H) (hHLeExp : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) :
    ∃ q : ℕ, (H * H).trace = q ∧ q ≤ N ^ 3 ∧ ((∃ v : MatrixMvPolynomialCondition N K, v ≠ 0 ∧ H *ᵥ v = (2 : K) • v) → 4 ≤ q) := by
  classical
  haveI : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  set f := algebraMap K (AlgebraicClosure K)
  have t1 := mulIdentity_1546 f hef
  have t2 := mulIdentity_1230 f 2 hHLeExp
  have t3Impl := mulIdentity_1230 f (-2) hhf
  rw [map_ofNat] at t2
  rw [map_neg, map_ofNat] at t3Impl
  obtain ⟨q, hq, coeffCondition_101, hq4⟩ := existsTrace (H * H) (N ^ 2) fun ρ v hv0Impl hvImpl => by
    obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq ρ (n := 2) (by norm_num)
    rw [Matrix.map_mul, ← mulVec_mulVec] at hvImpl
    set CoeffWeightedHomogeneousComponent := H.map f
    have key : ∃ μ : AlgebraicClosure K, (μ = σ ∨ μ = -σ) ∧ ∃ w, w ≠ 0 ∧ CoeffWeightedHomogeneousComponent *ᵥ w = μ • w := by
      by_cases hw : CoeffWeightedHomogeneousComponent *ᵥ v + σ • v = 0
      · refine ⟨-σ, Or.inr rfl, v, hv0Impl, ?_⟩
        rw [neg_smul, eq_neg_iff_add_eq_zero]; exact hw
      · refine ⟨σ, Or.inl rfl, _, hw, ?_⟩
        rw [mulVec_add, mulVec_smul, hvImpl, ← hσ, smul_add, smul_smul, pow_two, add_comm]
    obtain ⟨μ, hμ, w, hw0, hw⟩ := key
    obtain ⟨k, hk, hk1Impl⟩ := addIdentity_1172 t1 t2 t3Impl hw0 μ hw
    refine ⟨k.natAbs ^ 2, ?_, ?_⟩
    · have h0 : (k.natAbs : ℤ) + 1 ≤ N := by rw [Int.natCast_natAbs]; exact hk1Impl
      have : k.natAbs + 1 ≤ N := by exact_mod_cast h0
      calc k.natAbs ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = N ^ 2 := rfl
    · rw [← hσ]
      have : σ ^ 2 = μ ^ 2 := by rcases hμ with h | h <;> rw [h]; ring
      rw [this, hk]
      have h1 : ((k.natAbs : ℕ) : AlgebraicClosure K) = ((|k| : ℤ) : AlgebraicClosure K) := by
        rw [← Int.cast_natCast, Int.natCast_natAbs]
      rw [Nat.cast_pow, h1, ← Int.cast_pow, ← Int.cast_pow, sq_abs]
  refine ⟨q, hq, by calc q ≤ N * N ^ 2 := coeffCondition_101
      _ = N ^ 3 := by ring, ?_⟩
  rintro ⟨v, hv0Impl, hvImpl⟩
  exact hq4 ⟨v, hv0Impl, by rw [← mulVec_mulVec, hvImpl, mulVec_smul, hvImpl, smul_smul]; norm_num⟩

end subEqIffEqAdd_4

section subEqIffEqAdd_9
variable {n n' : ℕ} {L : LieLattice n} {L' : LieLattice n'} {K : Type} [Field K] [CharZero K]

def traceMatrixInProof (L' : LieLattice n') (ψ : Matrix (Fin n') (Fin n) K) (a b : MatrixMvPolynomialCondition n K) : K :=
  (ψ *ᵥ a) ⬝ᵥ isKillingDistinct L' K *ᵥ (ψ *ᵥ b)
def traceMatrixInProof_2 (L : LieLattice n) (e : FlipCondition n K) (a b : MatrixMvPolynomialCondition n K) : K := (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace
def traceMatrixInProof_3 (L : LieLattice n) (L' : LieLattice n') (e : FlipCondition n K) (ψ : Matrix (Fin n') (Fin n) K) (q q' : ℕ) (a b : MatrixMvPolynomialCondition n K) : K :=
  (q : K) * traceMatrixInProof L' ψ a b - (q' : K) * traceMatrixInProof_2 L e a b

def toFunTraceMatrix (L : LieLattice n) (L' : LieLattice n') (e : FlipCondition n K) (ψ : Matrix (Fin n') (Fin n) K) (q q' : ℕ) (b : MatrixMvPolynomialCondition n K) :
    MatrixMvPolynomialCondition n K →ₗ[K] K where
  toFun a := traceMatrixInProof_3 L L' e ψ q q' a b
  map_add' x y := by
    simp only [traceMatrixInProof_3, traceMatrixInProof, traceMatrixInProof_2, mulVec_add, add_dotProduct, PureShimura.L.addIdentity_2, add_mul, Matrix.trace_add]
    ring
  map_smul' c x := by
    simp only [traceMatrixInProof_3, traceMatrixInProof, traceMatrixInProof_2, mulVec_smul, smul_dotProduct, PureShimura.L.matrixMapSmulEq, smul_mul_assoc, Matrix.trace_smul,
      smul_eq_mul, RingHom.id_apply]
    ring

theorem traceMatrixIdentity_3 (e : FlipCondition n K) (ψ : Matrix (Fin n') (Fin n) K) (q q' : ℕ) (a b : MatrixMvPolynomialCondition n K) :
    toFunTraceMatrix L L' e ψ q q' b a = traceMatrixInProof_3 L L' e ψ q q' a b := rfl

theorem traceMatrixIdentity_4 {e : FlipCondition n K} {ψ : Matrix (Fin n') (Fin n) K} (he : e * e = e)
    (hcomImpl : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hpa : ∀ a, ψ * ad L K (e *ᵥ a) = ad L' K (ψ *ᵥ a) * ψ) (q q' : ℕ) (x y b : MatrixMvPolynomialCondition n K) :
    traceMatrixInProof_3 L L' e ψ q q' (ad L K (e *ᵥ x) *ᵥ y) b = -traceMatrixInProof_3 L L' e ψ q q' y (ad L K (e *ᵥ x) *ᵥ b) := by
  have h1 : ∀ z, ψ *ᵥ (ad L K (e *ᵥ x) *ᵥ z) = ad L' K (ψ *ᵥ x) *ᵥ (ψ *ᵥ z) := fun z => by
    rw [mulVec_mulVec, hpa, ← mulVec_mulVec]
  have hex : e *ᵥ (e *ᵥ x) = e *ᵥ x := by rw [mulVec_mulVec, he]
  have hX := hcomImpl _ hex
  have h2 : ∀ z, e *ᵥ (ad L K (e *ᵥ x) *ᵥ z) = ad L K (e *ᵥ x) *ᵥ (e *ᵥ z) := fun z => (mulVecMulVecEq_2 hX z).symm
  have i1Impl : traceMatrixInProof L' ψ (ad L K (e *ᵥ x) *ᵥ y) b = -traceMatrixInProof L' ψ y (ad L K (e *ᵥ x) *ᵥ b) := by
    simp only [traceMatrixInProof]
    rw [h1, h1, PureShimura.L.vecMulTransposeDotProductMulVecEq]
  have i2Impl : traceMatrixInProof_2 L e (ad L K (e *ᵥ x) *ᵥ y) b = -traceMatrixInProof_2 L e y (ad L K (e *ᵥ x) *ᵥ b) := by
    simp only [traceMatrixInProof_2]
    rw [h2, h2, PureShimura.L.mulIdentity_3, PureShimura.L.mulIdentity_3]
    set X := ad L K (e *ᵥ x)
    set Y := ad L K (e *ᵥ y)
    set Z := ad L K (e *ᵥ b)
    have key : (Y * (Z * (X * e))).trace = (X * (Y * (Z * e))).trace := by
      rw [hX, ← mul_assoc Z e X, ← mul_assoc Y (Z * e) X, Matrix.trace_mul_comm]
    simp only [sub_mul, mul_sub, Matrix.trace_sub, mul_assoc]
    rw [key]; ring
  simp only [traceMatrixInProof_3]
  rw [i1Impl, i2Impl]; ring

theorem traceMatrixIdentity_2 {e : FlipCondition n K} (ψ : Matrix (Fin n') (Fin n) K) (he : e * e = e)
    (hcomImpl : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a) (q q' : ℕ) (a b : MatrixMvPolynomialCondition n K) :
    traceMatrixInProof_3 L L' e ψ q q' a b = traceMatrixInProof_3 L L' e ψ q q' b a := by
  have hA := hcomImpl _ (show e *ᵥ (e *ᵥ a) = e *ᵥ a by rw [mulVec_mulVec, he])
  have s2 : traceMatrixInProof_2 L e a b = traceMatrixInProof_2 L e b a := by
    simp only [traceMatrixInProof_2]
    rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc, ← hA, ← mul_assoc]
  have s1 : traceMatrixInProof L' ψ a b = traceMatrixInProof L' ψ b a := PureShimura.L.traceIdentityTraceMulCommEq _ _
  simp only [traceMatrixInProof_3]; rw [s1, s2]

theorem traceMatrixIdentity {e : FlipCondition n K} {ψ : Matrix (Fin n') (Fin n) K} (he : e * e = e) (hpe : ψ * e = ψ) (q q' : ℕ)
    (a b : MatrixMvPolynomialCondition n K) : traceMatrixInProof_3 L L' e ψ q q' (e *ᵥ a) b = traceMatrixInProof_3 L L' e ψ q q' a b := by
  have h1 : ψ *ᵥ (e *ᵥ a) = ψ *ᵥ a := by rw [mulVec_mulVec, hpe]
  have h2 : e *ᵥ (e *ᵥ a) = e *ᵥ a := by rw [mulVec_mulVec, he]
  simp only [traceMatrixInProof_3, traceMatrixInProof, traceMatrixInProof_2]
  rw [h1, h2]

theorem traceMatrixEqZero {e : FlipCondition n K} (ψ : Matrix (Fin n') (Fin n) K) (q q' : ℕ) (a : MatrixMvPolynomialCondition n K) :
    traceMatrixInProof_3 L L' e ψ q q' a 0 = 0 := by
  simp [traceMatrixInProof_3, traceMatrixInProof, traceMatrixInProof_2, PureShimura.L.valueEqZero]

theorem addIdentity_1130 {N : ℕ} (S : FlipCondition N K) (x w : MatrixMvPolynomialCondition N K) (a : K) (h1 : S *ᵥ x = a • w) (h2 : S *ᵥ w = a • w) :
    (S * S * S - (5 : K) • (S * S) + (4 : K) • S) *ᵥ x = (a * (a * a) - 5 * (a * a) + 4 * a) • w := by
  have e1 : S *ᵥ (S *ᵥ x) = (a * a) • w := by rw [h1, mulVec_smul, h2, smul_smul]
  have e2 : S *ᵥ (S *ᵥ (S *ᵥ x)) = (a * (a * a)) • w := by rw [e1, mulVec_smul, h2, smul_smul, mul_assoc]
  simp only [add_mulVec, sub_mulVec, mulVecDotProductEq_13, ← mulVec_mulVec]
  rw [e2, e1, h1]
  simp only [smul_smul, add_smul, sub_smul]

theorem tIdentity_22 {N : ℕ} (S : FlipCondition N K) (hP : S * S * S - (5 : K) • (S * S) + (4 : K) • S = 0) :
    ∀ (ρ : AlgebraicClosure K) (v : MatrixMvPolynomialCondition N (AlgebraicClosure K)), v ≠ 0 →
      S.map (algebraMap K (AlgebraicClosure K)) *ᵥ v = ρ • v → ∃ t : ℕ, t ≤ 4 ∧ ρ = t := by
  intro ρ v hv0Impl hvImpl
  set f := algebraMap K (AlgebraicClosure K)
  set S' := S.map f
  have hP' : S' * S' * S' - (5 : AlgebraicClosure K) • (S' * S') + (4 : AlgebraicClosure K) • S' = 0 := by
    ext i j
    have := congrArg (fun M => f (M i j)) hP
    simpa [S', Matrix.mul_apply, map_sum, Finset.sum_mul, Finset.mul_sum, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, map_ofNat] using this
  have := addIdentity_1130 S' v v ρ hvImpl hvImpl
  rw [hP', zero_mulVec] at this
  have hr := (smul_eq_zero.1 this.symm).resolve_right hv0Impl
  have h3 : ρ * ((ρ - 1) * (ρ - 4)) = 0 := by linear_combination hr
  rcases mul_eq_zero.1 h3 with h | h
  · exact ⟨0, by norm_num, by simp [h]⟩
  rcases mul_eq_zero.1 h with h | h
  · exact ⟨1, by norm_num, by simp [sub_eq_zero.1 h]⟩
  · exact ⟨4, le_refl _, by simp [sub_eq_zero.1 h]⟩

end subEqIffEqAdd_9

section subEqIffEqAdd_6
variable {n n' : ℕ} {L : LieLattice n} {L' : LieLattice n'} {K : Type} [Field K] [CharZero K] {T : Submodule K (MatrixMvPolynomialCondition n K)}
  (R : MemLineSpanInclData L T)

theorem valuationSubringOneBoundLe {e : FlipCondition n K} (he : e * e = e) (hcomImpl : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (hslImpl : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.valuationSubringInProof_2 i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) (j : Fin R.m) : -2 ≤ R.A i j ∧ R.A i j ≤ 2 := by
  by_cases h1 : j = i
  · subst h1; rw [subEqIffEqAddEq_4]; norm_num
  by_cases h2 : j = R.valuationSubringInProof_2 i
  · subst h2; rw [valuationSubringIdentity_43]; norm_num
  have := oneBound_490 R he hcomImpl hT hslImpl hi j h1 h2
  rw [abs_le] at this
  constructor <;> omega

theorem existsPushNegMulVecSum {e : FlipCondition n K} (he : e * e = e) (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (hnab : ∃ a, ad L K (e *ᵥ a) * e ≠ 0) : ∃ i, e *ᵥ R.z i = R.z i := by
  by_contra h
  push_neg at h
  obtain ⟨a, ha⟩ := hnab
  apply ha
  have hy : ∀ y, e *ᵥ y ∈ T := by
    intro y
    have hd : e *ᵥ y = e *ᵥ (y - ∑ j, R.π j *ᵥ y) + ∑ j, e *ᵥ (R.π j *ᵥ y) := by
      rw [← mulVec_sum, ← mulVec_add, sub_add_cancel]
    rw [hd]
    refine Submodule.add_mem _ (tMembership_5 R hT (R.dec y).1) (Submodule.sum_mem _ fun j _ => ?_)
    obtain ⟨c, hc⟩ := existsSubmoduleMemSpanSingleton_2 R j y
    rw [hc, mulVec_smul, (mulVecSmulMulVecMulVecEq R he hT j).resolve_left (h j), smul_zero]
    exact Submodule.zero_mem _
  refine aEqB_70 fun y => ?_
  rw [← mulVec_mulVec, zero_mulVec]
  exact (R.mulEqDiagonal_2 _ (hy a)).1 _ (hy y)

theorem mulVecMulVec {e : FlipCondition n K} (he : e * e = e) (hcomImpl : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (hslImpl : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.valuationSubringInProof_2 i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) :
    let S := ad L K (R.c i) * ad L K (R.c i) * e
    S * S * S - (5 : K) • (S * S) + (4 : K) • S = 0 := by
  intro S
  have hS : ∀ x, S *ᵥ x = ad L K (R.c i) *ᵥ (ad L K (R.c i) *ᵥ (e *ᵥ x)) := fun x => by
    simp only [S, ← mulVec_mulVec]
  have hSe : ∀ x, S *ᵥ (e *ᵥ x) = S *ᵥ x := fun x => by
    rw [hS, hS]
    have h2 : e *ᵥ (e *ᵥ x) = e *ᵥ x := by rw [mulVec_mulVec, he]
    rw [h2]
  refine aEqB_70 fun y => ?_
  rw [zero_mulVec]
  have hy : y = (y - ∑ j, R.π j *ᵥ y) + ∑ j, R.π j *ᵥ y := by abel
  rw [hy, mulVec_add, mulVec_sum]
  have ht : S *ᵥ (y - ∑ j, R.π j *ᵥ y) = (0 : K) • (y - ∑ j, R.π j *ᵥ y) := by
    rw [hS, (R.mulEqDiagonal_2 _ (tMembership_8 R i)).1 _ (tMembership_5 R hT (R.dec y).1), mulVec_zero, zero_smul]
  rw [addIdentity_1130 S _ _ 0 ht ht]
  simp only [mul_zero, sub_zero, add_zero, zero_smul, zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨c, hc⟩ := existsSubmoduleMemSpanSingleton_2 R j y
  rw [hc, mulVec_smul]
  have hzzImpl : ad L K (R.c i) *ᵥ (ad L K (R.c i) *ᵥ R.z j) = ((R.A i j : K) * R.A i j) • R.z j := by
    rw [((R.mulEqDiagonal_2 _ (tMembership_8 R i)).2 j).1, mulVec_smul, ((R.mulEqDiagonal_2 _ (tMembership_8 R i)).2 j).1, smul_smul, subEqIffEqAddEq_3]
  have h1 : S *ᵥ R.z j = ((R.A i j : K) * R.A i j) • (e *ᵥ R.z j) := by
    rw [hS]
    rcases mulVecSmulMulVecMulVecEq R he hT j with hj | hj
    · rw [hj, hzzImpl]
    · rw [hj, mulVec_zero, mulVec_zero, smul_zero]
  have h2 : S *ᵥ (e *ᵥ R.z j) = ((R.A i j : K) * R.A i j) • (e *ᵥ R.z j) := by rw [hSe, h1]
  rw [addIdentity_1130 S _ _ _ h1 h2]
  obtain ⟨b1Impl, b2Impl⟩ := valuationSubringOneBoundLe R he hcomImpl hT hslImpl hi j
  have hA : (R.A i j * R.A i j) * ((R.A i j * R.A i j) * (R.A i j * R.A i j)) - 5 * ((R.A i j * R.A i j) * (R.A i j * R.A i j)) +
      4 * (R.A i j * R.A i j) = 0 := by
    interval_cases (R.A i j) <;> norm_num
  have hA' : ((R.A i j : K) * R.A i j) * (((R.A i j : K) * R.A i j) * ((R.A i j : K) * R.A i j)) -
      5 * (((R.A i j : K) * R.A i j) * ((R.A i j : K) * R.A i j)) + 4 * ((R.A i j : K) * R.A i j) = 0 := by
    exact_mod_cast congrArg (Int.cast : ℤ → K) hA
  rw [hA', zero_smul, smul_zero]

theorem powEqTrace {e : FlipCondition n K} {e' : FlipCondition n' K} {ψ : Matrix (Fin n') (Fin n) K} (hp : matrixInProof_9 L L' e e' ψ) (hslImpl : R.submoduleInProof_25 e) :
    ∃ q q' : ℕ, 0 < q ∧ q ≤ 4 * n ∧ 0 < q' ∧ q' ≤ n' ^ 3 ∧ ∀ a b, (q : K) * (ψ *ᵥ a) ⬝ᵥ isKillingDistinct L' K *ᵥ ψ *ᵥ b =
      q' * (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace := by
  have hinj := aEqZero_18 hp
  obtain ⟨⟨he, -, hcomImpl, hnab, mvPolynomialInProof_1025⟩, -, hpe, -, hpa⟩ := hp
  obtain ⟨hT, hHsl, -⟩ := hslImpl
  obtain ⟨i, hi⟩ := existsPushNegMulVecSum R he hT hnab
  have hng := valuationSubringIdentity_23 R he hcomImpl hT hi
  have qIdentity := valuationSubringEq R he hcomImpl hT hi
  have hψ : ∀ a, e *ᵥ a = a → ∀ y, ψ *ᵥ (ad L K a *ᵥ y) = ad L' K (ψ *ᵥ a) *ᵥ (ψ *ᵥ y) := by
    intro a ha y
    have := hpa a
    rw [ha] at this
    rw [mulVec_mulVec, this, ← mulVec_mulVec]
  have hc2Impl : ad L K (R.c i) *ᵥ R.z i = (2 : K) • R.z i := by rw [((R.mulEqDiagonal_2 _ (tMembership_8 R i)).2 i).1, subEqIffEqAddEq]
  obtain ⟨q, hq, hqb, hq4⟩ := existsTrace (ad L K (R.c i) * ad L K (R.c i) * e) 4
    (tIdentity_22 _ (mulVecMulVec R he hcomImpl hT hHsl hi))
  have hHeightEqHq4 : 4 ≤ q := hq4 ⟨R.z i, valueNeZero_133 R i, by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hi, hc2Impl, mulVec_smul, hc2Impl, smul_smul]; norm_num⟩
  have hpc : ψ *ᵥ R.c i = ad L' K (ψ *ᵥ R.z i) *ᵥ (ψ *ᵥ R.z (R.valuationSubringInProof_2 i)) := hψ _ hi _
  have u1 : ad L' K (ψ *ᵥ R.z i) * ad L' K (ψ *ᵥ R.z (R.valuationSubringInProof_2 i)) - ad L' K (ψ *ᵥ R.z (R.valuationSubringInProof_2 i)) * ad L' K (ψ *ᵥ R.z i) =
      ad L' K (ψ *ᵥ R.c i) := by rw [hpc, PureShimura.L.mulIdentity_3]
  have primrecGtUnpair : ad L' K (ψ *ᵥ R.c i) * ad L' K (ψ *ᵥ R.z i) - ad L' K (ψ *ᵥ R.z i) * ad L' K (ψ *ᵥ R.c i) =
      (2 : K) • ad L' K (ψ *ᵥ R.z i) := by
    rw [← PureShimura.L.mulIdentity_3, ← hψ _ qIdentity, hc2Impl, mulVec_smul, PureShimura.L.matrixMapSmulEq]
  have wittVector : ad L' K (ψ *ᵥ R.c i) * ad L' K (ψ *ᵥ R.z (R.valuationSubringInProof_2 i)) - ad L' K (ψ *ᵥ R.z (R.valuationSubringInProof_2 i)) * ad L' K (ψ *ᵥ R.c i) =
      (-2 : K) • ad L' K (ψ *ᵥ R.z (R.valuationSubringInProof_2 i)) := by
    rw [← PureShimura.L.mulIdentity_3, ← hψ _ qIdentity, ((R.mulEqDiagonal_2 _ (tMembership_8 R i)).2 (R.valuationSubringInProof_2 i)).1, ((R.mulEqDiagonal_2 _ (tMembership_8 R i)).2 i).2, subEqIffEqAddEq,
      mulVec_smul, PureShimura.L.matrixMapSmulEq]
  obtain ⟨q', hq', hBoundedDegreeIdentity_8, hHqExistsTrace⟩ := existsTrace_2 u1 primrecGtUnpair wittVector
  have hSubEqIffEqAdd_2 : 4 ≤ q' := hHqExistsTrace ⟨ψ *ᵥ R.z i, fun h => valueNeZero_133 R i (hinj _ hi h), by
    rw [← hψ _ qIdentity, hc2Impl, mulVec_smul]⟩
  refine ⟨q, q', by omega, by omega, by omega, hBoundedDegreeIdentity_8, ?_⟩
  have hcc : traceMatrixInProof_3 L L' e ψ q q' (R.c i) (R.c i) = 0 := by
    simp only [traceMatrixInProof_3, traceMatrixInProof, traceMatrixInProof_2]
    rw [PureShimura.L.traceIdentity, hq', qIdentity, hq]; ring
  have fderivIdentity_6 := traceMatrixIdentity_4 (L' := L') he hcomImpl hpa q q'
  have hSubEqIffEqAdd_6 := traceMatrixIdentity_2 (L' := L') ψ he hcomImpl q q'
  have evalIdentity_117 : ∀ (c : K) a b, traceMatrixInProof_3 L L' e ψ q q' (c • a) b = c * traceMatrixInProof_3 L L' e ψ q q' a b := fun c a b => by
    rw [← traceMatrixIdentity_3, map_smul, traceMatrixIdentity_3, smul_eq_mul]
  have hTraceMatrixIdentity_2 : ∀ (c : K) a b, traceMatrixInProof_3 L L' e ψ q q' a (c • b) = c * traceMatrixInProof_3 L L' e ψ q q' a b := fun c a b => by
    rw [hSubEqIffEqAdd_6, evalIdentity_117, hSubEqIffEqAdd_6]
  have totalDegreeEqElim : ∀ b, traceMatrixInProof_3 L L' e ψ q q' 0 b = 0 := fun b => by rw [← traceMatrixIdentity_3, map_zero]
  have hD2Impl : ∀ a b, traceMatrixInProof_3 L L' e ψ q q' a (e *ᵥ b) = traceMatrixInProof_3 L L' e ψ q q' a b := fun a b => by
    rw [hSubEqIffEqAdd_6, traceMatrixIdentity he hpe, hSubEqIffEqAdd_6]
  have hzs : ∀ s ∈ T, traceMatrixInProof_3 L L' e ψ q q' (R.z i) s = 0 := by
    intro s hs
    have h := fderivIdentity_6 (R.c i) (R.z i) s
    rw [qIdentity, hc2Impl, (R.mulEqDiagonal_2 _ (tMembership_8 R i)).1 s hs, traceMatrixEqZero, neg_zero, evalIdentity_117] at h
    exact (mul_eq_zero.1 h).resolve_left two_ne_zero
  have hznImpl : traceMatrixInProof_3 L L' e ψ q q' (R.z i) (R.z (R.valuationSubringInProof_2 i)) = 0 := by
    have h := fderivIdentity_6 (R.z i) (R.z (R.valuationSubringInProof_2 i)) (R.c i)
    have e0 : ad L K (R.z i) *ᵥ R.z (R.valuationSubringInProof_2 i) = R.c i := rfl
    have e1 : ad L K (R.z i) *ᵥ R.c i = (-2 : K) • R.z i := by
      rw [PureShimura.L.mulVecDotProductEq, hc2Impl, neg_smul]
    rw [hi, e0, hcc, e1, hSubEqIffEqAdd_6, evalIdentity_117] at h
    have h2 : (2 : K) * traceMatrixInProof_3 L L' e ψ q q' (R.z i) (R.z (R.valuationSubringInProof_2 i)) = 0 := by linear_combination -h
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  have hzjImpl : ∀ j, e *ᵥ R.z j = R.z j → j ≠ R.valuationSubringInProof_2 i → traceMatrixInProof_3 L L' e ψ q q' (R.z i) (R.z j) = 0 := by
    intro j hj hj2
    have : ∃ s ∈ T, R.α i s + R.α j s ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hj2 (R.inj j (R.valuationSubringInProof_2 i) fun s hs => by rw [((R.mulEqDiagonal_2 s hs).2 i).2]; linear_combination hc s hs)
    obtain ⟨s, hs, hNeInProof⟩ := this
    have hs' := tMembership_5 R hT hs
    have h := fderivIdentity_6 s (R.z i) (R.z j)
    rw [((R.mulEqDiagonal_2 _ hs').2 i).1, ((R.mulEqDiagonal_2 _ hs').2 j).1, uniformPointsTMembershipEq R hcomImpl hT hi hs, uniformPointsTMembershipEq R hcomImpl hT hj hs, evalIdentity_117, hTraceMatrixIdentity_2] at h
    have h2 : (R.α i s + R.α j s) * traceMatrixInProof_3 L L' e ψ q q' (R.z i) (R.z j) = 0 := by linear_combination h
    exact (mul_eq_zero.1 h2).resolve_left hNeInProof
  have hTraceMatrixIdentity : ∀ b, traceMatrixInProof_3 L L' e ψ q q' (R.z i) b = 0 := by
    intro b
    rw [← hD2Impl, hSubEqIffEqAdd_6]
    have hd : e *ᵥ b = e *ᵥ (b - ∑ j, R.π j *ᵥ b) + ∑ j, e *ᵥ (R.π j *ᵥ b) := by
      rw [← mulVec_sum, ← mulVec_add, sub_add_cancel]
    rw [hd, ← traceMatrixIdentity_3, map_add, map_sum, traceMatrixIdentity_3, hSubEqIffEqAdd_6, hzs _ (tMembership_5 R hT (R.dec b).1), zero_add]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [traceMatrixIdentity_3]
    obtain ⟨c, hc⟩ := existsSubmoduleMemSpanSingleton_2 R j b
    rw [hc, mulVec_smul, evalIdentity_117]
    rcases mulVecSmulMulVecMulVecEq R he hT j with hj | hj
    · rw [hj, hSubEqIffEqAdd_6]
      by_cases hj2 : j = R.valuationSubringInProof_2 i
      · subst hj2; rw [hznImpl, mul_zero]
      · rw [hzjImpl j hj hj2, mul_zero]
    · rw [hj, totalDegreeEqElim, mul_zero]
  let V : Submodule K (MatrixMvPolynomialCondition n K) := LinearMap.range e.mulVecLin ⊓ ⨅ b, LinearMap.ker (toFunTraceMatrix L L' e ψ q q' b)
  have hInrIdentity_42 : ∀ y, y ∈ V ↔ e *ᵥ y = y ∧ ∀ b, traceMatrixInProof_3 L L' e ψ q q' y b = 0 := by
    intro y
    simp only [V, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.mem_range,
      Matrix.mulVecLin_apply, traceMatrixIdentity_3]
    constructor
    · rintro ⟨⟨y', hy'⟩, h⟩
      exact ⟨by rw [← hy', mulVec_mulVec, he], h⟩
    · rintro ⟨h1, h⟩
      exact ⟨⟨y, h1⟩, h⟩
  have hVleImpl : V ≤ LinearMap.range e.mulVecLin := inf_le_left
  have hMatrixDistinct_2 : ∀ a, ∀ y ∈ V, ad L K (e *ᵥ a) *ᵥ y ∈ V := by
    intro a y hy
    obtain ⟨hValueNonneg_46, hD⟩ := (hInrIdentity_42 y).1 hy
    have hSingleIdentityDivisibility : e *ᵥ (e *ᵥ a) = e *ᵥ a := by rw [mulVec_mulVec, he]
    refine (hInrIdentity_42 _).2 ⟨by rw [← mulVecMulVecEq_2 (hcomImpl _ hSingleIdentityDivisibility) y, hValueNonneg_46], fun b => ?_⟩
    rw [fderivIdentity_6, hD, neg_zero]
  have hSubEqIffEqAdd_7 : R.z i ∈ V := (hInrIdentity_42 _).2 ⟨hi, hTraceMatrixIdentity⟩
  rcases mvPolynomialInProof_1025 V hVleImpl hMatrixDistinct_2 with h0 | h1
  · exfalso
    rw [h0] at hSubEqIffEqAdd_7
    exact valueNeZero_133 R i ((Submodule.mem_bot K).1 hSubEqIffEqAdd_7)
  · intro a b
    have : e *ᵥ a ∈ V := by rw [h1]; exact ⟨a, rfl⟩
    have h2 := ((hInrIdentity_42 _).1 this).2 b
    rw [traceMatrixIdentity he hpe] at h2
    exact sub_eq_zero.1 h2

theorem hpHsl : ContinuousFderivCondition := by
  intro n n' L L' K _ _ T R e e' ψ _ _ hp hslImpl
  have hp' := hp
  have hsl' := hslImpl
  obtain ⟨hT, hHsl, -⟩ := hsl'
  obtain ⟨⟨he, -, hcomImpl, -, -⟩, -, -, -, -⟩ := hp'
  exact ⟨aEqZero_18 hp, powEqTrace R hp hslImpl, fun s hs => tMembership_5 R hT hs, fun i => ⟨mulVecSmulMulVecMulVecEq R he hT i,
    mulEqZero_50 R he hcomImpl hT hHsl i, fun hi => ⟨valuationSubringIdentity_23 R he hcomImpl hT hi, iccValuationSubring R he hcomImpl hT hHsl hi,
      fun j h1 h2 => oneBound_490 R he hcomImpl hT hHsl hi j h1 h2⟩⟩⟩

end subEqIffEqAdd_6

end PureShimura.AdicIndexBounds
