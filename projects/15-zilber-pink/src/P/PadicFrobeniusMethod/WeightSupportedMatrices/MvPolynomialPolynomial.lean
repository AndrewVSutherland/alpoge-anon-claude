import P.PadicFrobeniusMethod.WeightSupportedMatrices.SubmoduleSystem

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.FrobeniusMatrices
open Matrix
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Lie (IsUnitCondition)
variable {n l p : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k : FlipCondition n A} {x y Z Z' : MatrixMvPolynomialCondition n A}

theorem aevalEqU {ι : Type} (I : Ideal A) [IsAdicComplete I A] (T : (ι → A) → ι → A)
    (h : ∀ k v v', (∀ i, v i - v' i ∈ I ^ k) → ∀ i, T v i - T v' i ∈ I ^ (k + 1)) : ∃! v, T v = v := by
  have m : ∀ k (a b : A), a ≡ b [SMOD (I ^ k • ⊤ : Submodule A A)] ↔ a - b ∈ I ^ k := fun k a b => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have z : ∀ v v' : ι → A, (∀ k i, v i - v' i ∈ I ^ k) → v = v' := fun v v' e => funext fun i => sub_eq_zero.1
    (IsHausdorff.haus (I := I) inferInstance _ fun k => (m k _ _).2 ((sub_zero (v i - v' i)).symm ▸ e k i))
  have it : ∀ k v v' i, T^[k] v i - T^[k] v' i ∈ I ^ k := fun k v v' => by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact h k _ _ ih
  choose v hvImpl using fun i => IsPrecomplete.prec (I := I) inferInstance (f := fun k => T^[k] 0 i) fun {a b} e => (m _ _ _).2 (by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le e
    rw [Function.iterate_add_apply]; exact it a _ _ i)
  have e : T v = v := z _ _ fun k i => Ideal.pow_le_pow_right k.le_succ (by
    have := sub_mem ((m _ _ _).1 (hvImpl i (k + 1))) (h k _ _ (fun i => (m _ _ _).1 (hvImpl i k)) i)
    rwa [Function.iterate_succ_apply', sub_sub_sub_cancel_left] at this)
  exact ⟨v, e, fun w q => z _ _ fun k i => by
    simpa only [Function.iterate_fixed q, Function.iterate_fixed e] using it k w v i⟩
theorem evalIdentity_3 {K P P' Q Q' : FlipCondition n A} (u : IsUnit K.det) (hP : Pᵀ * K = K * P') (hQ : Qᵀ * K = K * Q') (hg : gᵀ * K = K * g') :
    Q * (g * P) = g * P ↔ P' * g' * Q' = P' * g' := by
  have e1 : (g * P)ᵀ * K = K * (P' * g') := by rw [transpose_mul, mul_assoc, hg, ← mul_assoc, hP, mul_assoc]
  have e2 : (Q * (g * P))ᵀ * K = K * (P' * g' * Q') := by rw [transpose_mul, mul_assoc, hQ, ← mul_assoc, e1, mul_assoc]
  have v := (isUnit_iff_isUnit_det K).2 u
  exact ⟨fun h => v.mul_left_cancel (by rw [← e2, ← e1, h]), fun h => transpose_injective (v.mul_right_cancel (by rw [e2, e1, h]))⟩
theorem mulIdentity_338 (a : DerivationSubmoduleDiagonalCondition H Λ g) : gᵀ * isKillingDistinct H.L A = isKillingDistinct H.L A * g⁻¹ :=
  (mul_nonsing_inv_cancel_right g _ (analyticAtGtDet a)).symm.trans (congrArg (· * g⁻¹) (L.MvPolynomialIsHomogeneousCondition.isKillingDistinct a.1.2 (mul_nonsing_inv _ (analyticAtGtDet a))))
theorem matrixEqZ (a : SubmoduleCondition H μ Λ Z) : matrixInProof_40 H μ A *ᵥ Z = Z := funext fun i => by
  by_cases z : Z i = 0
  · simp [matrixInProof_40, mulVec_diagonal, z]
  · simp [matrixInProof_40, mulVec_diagonal, (a i z).1]
theorem matrixMulVecDiagonal (e : matrixInProof_40 H μ A *ᵥ Z = Z) (a : submoduleInProof_32 H Λ Z) : SubmoduleCondition H μ Λ Z := fun i z =>
  ⟨by_contra fun c => z (by rw [← e]; simp [matrixInProof_40, mulVec_diagonal, c]), a i z⟩
theorem matrixIdentity_465 : renameEqCoeff H μ g * matrixInProof_40 H μ A = matrixInProof_40 H μ A * g * matrixInProof_40 H μ A ∧ matrixInProof_40 H μ A * renameEqCoeff H μ g = matrixInProof_40 H μ A * g * matrixInProof_40 H μ A := by
  rw [renameEqCoeff, add_mul, mul_add, sub_mul, mul_sub, mul_assoc _ _ (matrixInProof_40 H μ A), ← mul_assoc (matrixInProof_40 H μ A) (_ * g), ← mul_assoc _ _ g, weightProjectionIdempotent]
  simp
theorem matrixIdentity_777 (τ : A →+* B) : (matrixInProof_40 H μ A).map τ = matrixInProof_40 H μ B := (diagonal_map (map_zero τ)).trans (by simp [matrixInProof_40, apply_ite τ])
theorem sumIdentity_24 (τ : A →+* B) : (renameEqCoeff H μ g).map τ = renameEqCoeff H μ (g.map τ) := by
  have : τ.mapMatrix (matrixInProof_40 H μ A) = matrixInProof_40 H μ B := matrixIdentity_777 τ
  show τ.mapMatrix _ = _
  rw [renameEqCoeff, map_add, map_mul, map_mul, map_sub, map_one, this]; rfl
theorem isUnitInProof_32 (u : IsUnit (renameEqCoeff H μ g)) (τ : A →+* B) : IsUnit (renameEqCoeff H μ (g.map τ)) := by
  rw [← sumIdentity_24]; exact u.map τ.mapMatrix
theorem isUnitIdentity {I : Ideal A} (j : I ≤ Ideal.jacobson ⊥) {a : A} (h : IsUnit (Ideal.Quotient.mk I a)) : IsUnit a := by
  obtain ⟨b, e⟩ := h.exists_right_inv
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  have := Ideal.mem_jacobson_bot.1 (j (Ideal.Quotient.eq.1 (show Ideal.Quotient.mk I (a * b) = Ideal.Quotient.mk I 1 from e))) 1
  exact isUnit_of_mul_isUnit_left (y := b) (by simpa using this)
variable (p H μ) in
def mvPolynomialPolynomial_2 (f : FlipCondition n A) : FlipCondition n A := of fun i j => (p : A) ^ (H.wt i ⬝ᵥ μ - H.wt j ⬝ᵥ μ).toNat * f i j
theorem mapMatrixMemSubmodule (τ : A →+* B) : (mvPolynomialPolynomial_2 p H μ f).map τ = mvPolynomialPolynomial_2 p H μ (f.map τ) := Matrix.ext fun _ _ => by simp [mvPolynomialPolynomial_2]
theorem rightNeZeroOfMulDerivation {S} (a : submoduleAddSubmonoid H S f) : submoduleAddSubmonoid H S (mvPolynomialPolynomial_2 p H μ f) := fun i j e => a i j (right_ne_zero_of_mul e)
theorem derivationSubmoduleEqDet : coeffEqSum H μ (derivationSubmodule p H μ A * g) = (renameEqCoeff H (-μ) g).det := by
  rw [twoBlockTriangular_det _ (fun i => H.wt i ⬝ᵥ μ = 1) fun i a j b => by
    simp [renameEqCoeff, matrixInProof_40, a, one_apply_ne (ne_of_apply_ne (H.wt · ⬝ᵥ μ) (b ▸ a)), diagonal_apply_ne _ (ne_of_apply_ne (H.wt · ⬝ᵥ μ) (b ▸ a))],
    show toSquareBlockProp (renameEqCoeff H (-μ) g) (fun i => ¬ H.wt i ⬝ᵥ μ = 1) = 1 from Matrix.ext fun i j => by
      simp [renameEqCoeff, matrixInProof_40, toSquareBlockProp_def, i.2, one_apply, diagonal_apply, Subtype.ext_iff], det_one, mul_one]
  exact congrArg det (Matrix.ext fun i j => by
    simp [renameEqCoeff, matrixInProof_40, derivationSubmodule, toSquareBlockProp_def, i.2, j.2, one_apply, diagonal_apply])

namespace TwoFamGenSymData
variable (G : TwoFamGenSymData H μ A)
include G
theorem matrixIff_14 : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ f ↔ matrixInProof_40 H μ A * f * matrixInProof_40 H μ A = matrixInProof_40 H μ A * f ∧ matrixInProof_40 H (-μ) A * (f * matrixInProof_40 H (-μ) A) = f * matrixInProof_40 H (-μ) A := by
  simp only [AddSubgroupMonoEqZeroOfNegEqZeroOf, ← Matrix.ext_iff, ← forall_and, matrixInProof_40, diagonal_mul, mul_diagonal, dotProduct_neg, neg_inj]
  refine forall₂_congr fun i j => ?_
  obtain ⟨a, b⟩ := abs_le.1 (G.w i)
  obtain ⟨c, d⟩ := abs_le.1 (G.w j)
  generalize H.wt i ⬝ᵥ μ = u at *
  generalize H.wt j ⬝ᵥ μ = v at *
  interval_cases u <;> interval_cases v <;> simp [eq_comm]
theorem matrixEqZero_42 : matrixInProof_40 H μ A *ᵥ G.h = 0 := funext fun i => by
  by_cases z : G.h i = 0
  · simp [matrixInProof_40, mulVec_diagonal, z]
  · simp [matrixInProof_40, mulVec_diagonal, show H.wt i = 0 from G.submoduleInProof_174 i z]
theorem matrixEqZero_33 (a : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ f) : matrixInProof_40 H μ A *ᵥ f *ᵥ G.h = 0 := by
  rw [mulVec_mulVec, ← (G.matrixIff_14.1 a).1, ← mulVec_mulVec, matrixEqZero_42, mulVec_zero]
theorem existsMonicNatDegree (a : DerivationSubmoduleDiagonalCondition H Λ f) (u : IsUnit (renameEqCoeff H μ f)) (z : matrixInProof_40 H μ A *ᵥ f *ᵥ G.h = 0) : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ f := by
  have y : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (ad H.L A (f *ᵥ G.h)) := blockTriangularIff.2 (submoduleInProof_32.ad fun i e => by
    have : H.wt i ⬝ᵥ μ ≠ -1 := fun c => e (by simpa [matrixInProof_40, mulVec_diagonal, c] using congrFun z i)
    have := abs_le.1 (G.w i)
    show 0 ≤ _ ⬝ᵥ μ
    omega)
  have y1Impl := (G.matrixIff_14.1 y).1
  have e := a.1.2 G.h
  rw [G.submoduleMvPolynomialEq] at e
  have d : arithmeticInProof_3 H μ A * matrixInProof_40 H μ A = -matrixInProof_40 H μ A := by
    rw [arithmeticInProof_3, matrixInProof_40, diagonal_mul_diagonal, diagonal_neg]; congr; ext i; split_ifs with c <;> simp [*]
  have y2 : matrixInProof_40 H μ A * ad H.L A (f *ᵥ G.h) = -matrixInProof_40 H μ A := u.mul_right_cancel (by
    rw [← y1Impl, mul_assoc, neg_mul, matrixIdentity_465.2, ← mul_assoc, ← mul_assoc, y1Impl, mul_assoc _ _ f, ← e, mul_assoc, mul_assoc, d,
      mul_neg, mul_neg, mul_assoc])
  have hRLeY : matrixInProof_40 H μ A * f * arithmeticInProof_3 H μ A = -(matrixInProof_40 H μ A * f) := by rw [mul_assoc, e, ← mul_assoc, y2, neg_mul]
  have maxInProof : matrixInProof_40 H μ A * f * matrixInProof_40 H μ A = matrixInProof_40 H μ A * f := by
    generalize matrixInProof_40 H μ A * f = M at hRLeY
    ext i j
    have := congrFun₂ hRLeY i j
    obtain ⟨c, d⟩ := abs_le.1 (G.w j)
    simp only [arithmeticInProof_3, matrixInProof_40, mul_diagonal, Matrix.neg_apply] at this ⊢
    generalize H.wt j ⬝ᵥ μ = v at *
    interval_cases v
    · simp
    · simpa [eq_comm] using this
    · rw [Int.cast_one] at this
      simp only [Int.reduceNeg, reduceCtorEq, reduceIte]
      linear_combination (-Ring.inverse 2) * this + M i j * G.starIdentity
  refine G.matrixIff_14.2 ⟨maxInProof, (evalIdentity_3 G.k matrixIdentity_273 matrixIdentity_273 (mulIdentity_338 a)).2 (u.mul_left_cancel ?_)⟩
  rw [← mul_assoc, ← mul_assoc, matrixIdentity_465.1, maxInProof, mul_nonsing_inv_cancel_right _ _ (analyticAtGtDet a), weightProjectionIdempotent]
theorem coeffMembershipIdentity_5 (a : SubmoduleCondition H μ Λ Z) : ex H Z * matrixInProof_40 H μ A = matrixInProof_40 H μ A := Matrix.ext_of_mulVec_single fun j => by
  rw [← mulVec_mulVec]
  exact G.mulEqComap (Λ := ⊤) (fun i e => ⟨(a i e).1, trivial⟩) (matrixMulVecDiagonal (by rw [mulVec_mulVec, weightProjectionIdempotent]) fun _ _ => trivial)
theorem valuationIff_43 (a : DerivationSubmoduleDiagonalCondition H Λ g) (u : IsUnit (renameEqCoeff H μ g)) (z : SubmoduleCondition H μ Λ Z) :
    AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (g * ex H Z) ↔ renameEqCoeff H μ g *ᵥ Z = -(matrixInProof_40 H μ A *ᵥ g *ᵥ G.h) := by
  have e : matrixInProof_40 H μ A *ᵥ (g * ex H Z) *ᵥ G.h = renameEqCoeff H μ g *ᵥ Z + matrixInProof_40 H μ A *ᵥ g *ᵥ G.h := by
    rw [← mulVec_mulVec, G.addIdentity_65 z, mulVec_add, mulVec_add, add_comm, ← matrixEqZ z, mulVec_mulVec Z (renameEqCoeff H μ g), matrixIdentity_465.1,
      ← mulVec_mulVec, ← mulVec_mulVec]
  rw [eq_neg_iff_add_eq_zero, ← e]
  exact ⟨G.matrixEqZero_33, G.existsMonicNatDegree (addMemIsUnitNonsingInvIff a (G.submoduleIsUnitIffIsUnitDet z)) (by rwa [renameEqCoeff, mul_assoc, mul_assoc, G.coeffMembershipIdentity_5 z, ← mul_assoc])⟩
theorem coeffDistinct_2 (a : submoduleAddSubmonoid H Λ g) (u : IsUnit (renameEqCoeff H μ g)) (b : submoduleAddSubmonoid H Λ k) : SubmoduleCondition H μ Λ ((renameEqCoeff H μ g)⁻¹ *ᵥ matrixInProof_40 H μ A *ᵥ k *ᵥ G.h) := by
  have d := (isUnit_iff_isUnit_det _).1 u
  have s : submoduleAddSubmonoid H Λ (matrixInProof_40 H μ A) := diagonalInProof_2 Λ.zero_mem _
  have q : ∀ a ∈ (Λ : Set (Fin l → ℤ)), ∀ b ∈ (Λ : Set (Fin l → ℤ)), a + b ∈ (Λ : Set (Fin l → ℤ)) :=
    fun _ s _ t => Λ.add_mem s t
  have s1 : submoduleAddSubmonoid H Λ (1 - matrixInProof_40 H μ A) := by rw [matrixInProof_40, ← diagonal_one, diagonal_sub]; exact diagonalInProof_2 Λ.zero_mem _
  have cardGt : submoduleAddSubmonoid H Λ (renameEqCoeff H μ g) := ((s.mul a q).mul s q).add s1
  have s2 : submoduleAddSubmonoid H Λ (renameEqCoeff H μ g)⁻¹ := submoduleAddSubmonoid.fderivIdentity Λ.toAddSubmonoid cardGt d
  have s3Impl : submoduleInProof_32 H Λ G.h := fun i h => by rw [show H.wt i = 0 from G.submoduleInProof_174 i h]; exact Λ.zero_mem
  have e : matrixInProof_40 H μ A * ((renameEqCoeff H μ g)⁻¹ * matrixInProof_40 H μ A) = (renameEqCoeff H μ g)⁻¹ * matrixInProof_40 H μ A := u.mul_left_cancel (by
    rw [← mul_assoc, matrixIdentity_465.1.trans matrixIdentity_465.2.symm, mul_assoc, mul_nonsing_inv_cancel_left _ _ d, weightProjectionIdempotent])
  refine matrixMulVecDiagonal ?_ (s2.valuationStrictBound (s.valuationStrictBound (b.valuationStrictBound s3Impl q) q) q)
  generalize k *ᵥ G.h = v
  rw [mulVec_mulVec v, mulVec_mulVec v, e]
theorem factorialBound (a : DerivationSubmoduleDiagonalCondition H Λ g) (u : IsUnit (renameEqCoeff H μ g)) : ∃! Z, SubmoduleCondition H μ Λ Z ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (g * ex H Z) := by
  have d := (isUnit_iff_isUnit_det _).1 u
  have z : SubmoduleCondition H μ Λ _ := submoduleInProof_32.existsCharZeroIsAlgClosed (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) (G.coeffDistinct_2 a.2 u a.2)
  have b := fun Z => G.valuationIff_43 (Z := Z) a u
  generalize matrixInProof_40 H μ A *ᵥ g *ᵥ G.h = v at z b
  refine ⟨_, ⟨z, (b _ z).2 (by rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ d, one_mulVec])⟩, fun Z h => ?_⟩
  rw [← mulVec_neg, ← (b Z h.1).1 h.2, mulVec_mulVec, nonsing_inv_mul _ d, one_mulVec]
theorem isUnitInProof_14 (a : DerivationSubmoduleDiagonalCondition H Λ g) (h : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g) : IsUnit (renameEqCoeff H μ g) := (isUnit_iff_isUnit_det _).2 <| isUnit_det_of_right_inverse (B := renameEqCoeff H μ g⁻¹) (by
  rw [renameEqCoeff, renameEqCoeff, (G.matrixIff_14.1 h).1, add_mul, mul_add, mul_add, ← mul_assoc, ← mul_assoc, (G.matrixIff_14.1 h).1,
    mul_nonsing_inv_cancel_right _ _ (analyticAtGtDet a), ← (G.matrixIff_14.1 h).1]
  simp only [mul_sub, sub_mul, one_mul, mul_one, ← mul_assoc, weightProjectionIdempotent, (G.matrixIff_14.1 h).1]
  abel)
theorem isUnitInProof_17 {I : Ideal A} (j : I ≤ Ideal.jacobson ⊥) (h : IsUnit (renameEqCoeff H μ (g.map (Ideal.Quotient.mk I)))) : IsUnit (renameEqCoeff H μ g) :=
  (isUnit_iff_isUnit_det _).2 (isUnitIdentity j (by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, sumIdentity_24]; exact (isUnit_iff_isUnit_det _).1 h))
theorem isUnitInProof_24 (a : DerivationSubmoduleDiagonalCondition H Λ g) (u : IsUnit (renameEqCoeff H (-μ) g).det) : IsUnit (renameEqCoeff H μ g⁻¹) := by
  have : (renameEqCoeff H (-μ) g)ᵀ * isKillingDistinct H.L A = isKillingDistinct H.L A * renameEqCoeff H μ g⁻¹ := by
    rw [renameEqCoeff, renameEqCoeff, transpose_add, transpose_mul, transpose_mul, transpose_sub, transpose_one, add_mul, sub_mul, mul_assoc, mul_assoc,
      matrixIdentity_273, ← mul_assoc gᵀ, mulIdentity_338 a, ← mul_assoc, ← mul_assoc, matrixIdentity_273, mul_add, mul_sub, one_mul, mul_one, mul_assoc, mul_assoc, mul_assoc]
  have := congrArg det this
  rw [det_mul, det_mul, det_transpose, mul_comm] at this
  exact (isUnit_iff_isUnit_det _).2 (G.k.mul_left_cancel this ▸ u)
theorem existsIdealQuotient {π : A} (r : IsRegular π) (j : π ∈ Ideal.jacobson ⊥) (a : DerivationSubmoduleDiagonalCondition H Λ g)
    (h : ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ g i j) : ∃! Z, SubmoduleCondition H μ Λ Z ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (g * ex H (π • Z)) := by
  have G' := G.map (Ideal.Quotient.mk (Ideal.span {π}))
  have h' : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (g.map (Ideal.Quotient.mk (Ideal.span {π}))) := fun i j e =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (h i j e))
  have u' := G'.isUnitInProof_14 (aevalIdentity_7 a _) h'
  obtain ⟨Z, ⟨z, e⟩, u⟩ := G.factorialBound a (G.isUnitInProof_17 ((Ideal.span_singleton_le_iff_mem _).2 j) u')
  have := (G'.factorialBound (aevalIdentity_7 a _) u').unique (y₂ := 0) ⟨submoduleInProof_32.map (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) z _, by
    rw [← G.expIdentity_6, ← Matrix.map_mul]; exact kerRange e _⟩ ⟨fun _ e => (e rfl).elim, by rwa [oneIdentity, mul_one]⟩
  choose Y hY using fun i => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (congrFun this i))
  obtain rfl : Z = π • Y := funext hY
  exact ⟨Y, ⟨fun i c => z i fun q => c (r.left.mul_left_eq_zero_iff.1 q), e⟩, fun Y' h => funext fun i => r.left
    (congrFun (u (π • Y') ⟨submoduleInProof_32.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) h.1 π, h.2⟩) i)⟩
theorem derivationSubmoduleIdentity_3 (x : MatrixMvPolynomialCondition n A) : (p : A) • (derivationSubmodule p H μ A * ad H.L A x) = ad H.L A (derivationSubmodule p H μ A *ᵥ x) * derivationSubmodule p H μ A := by
  rw [← smul_mul_assoc, derivationSubmodule, ← diagonal_smul]
  refine matrixMembership (μ := μ) _ _ _ (fun q i j e => ?_) x
  have := abs_le.1 (G.w q); have := abs_le.1 (G.w i); have := abs_le.1 (G.w j)
  rw [Pi.smul_apply, smul_eq_mul, ← pow_succ', ← pow_add]
  congr 1; omega
theorem derivationSubmoduleEqPow : derivationSubmodule p H μ A * derivationSubmodule p H (-μ) A = (p : A) ^ 2 • 1 := by
  rw [derivationSubmodule, derivationSubmodule, diagonal_mul_diagonal, smul_one_eq_diagonal]
  congr; ext i
  have := abs_le.1 (G.w i)
  rw [← pow_add, dotProduct_neg]; congr 1; omega
theorem derivationSubmoduleIdentity_9 {s : ℤ} {a b : ℕ} (z : submoduleInProof_32 H {v | v ⬝ᵥ μ = s} Z) (e : s + b = a) :
    (p : A) ^ a • (derivationSubmodule p H μ A * ad H.L A Z) = (p : A) ^ b • (ad H.L A Z * derivationSubmodule p H μ A) := Matrix.ext fun i j => by
  by_cases c : ad H.L A Z i j = 0
  · simp [derivationSubmodule, c]
  have := z.ad i j c
  have := abs_le.1 (G.w i); have := abs_le.1 (G.w j)
  simp only [Set.mem_setOf, sub_dotProduct, derivationSubmodule, Matrix.smul_apply, diagonal_mul, mul_diagonal, smul_eq_mul] at *
  rw [mul_comm (ad H.L A Z i j), ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
  congr 2; omega
theorem derivationSubmoduleIdentity_2 (z : SubmoduleCondition H μ Λ Z) : derivationSubmodule p H μ A * ex H Z = ex H ((p : A) • Z) * derivationSubmodule p H μ A := by
  have := G.derivationSubmoduleIdentity_9 (p := p) (a := 0) (b := 1) (fun i e => (z i e).1) rfl
  rw [pow_zero, one_smul, pow_one, ← smul_mul_assoc, ← L.matrixMapSmulEq] at this
  simp only [ex, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, this]
  rw [mul_assoc _ (derivationSubmodule p H μ A), this, mul_assoc]
theorem derivationSubmoduleIdentity_6 (z : SubmoduleCondition H (-μ) Λ Z) : ex H Z * derivationSubmodule p H μ A = derivationSubmodule p H μ A * ex H ((p : A) • Z) := by
  have := G.derivationSubmoduleIdentity_9 (p := p) (s := 1) (a := 1) (b := 0) (fun i e => neg_inj.1 ((dotProduct_neg _ _).symm.trans (z i e).1)) rfl
  rw [pow_zero, one_smul, pow_one, ← mul_smul_comm, ← L.matrixMapSmulEq] at this
  simp only [ex, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, this]
  rw [mul_assoc _ (derivationSubmodule p H μ A), this, mul_assoc]
theorem mvPolynomialEq (a : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ f) : f * derivationSubmodule p H μ A = derivationSubmodule p H μ A * mvPolynomialPolynomial_2 p H μ f := Matrix.ext fun i j => by
  rw [derivationSubmodule, mul_diagonal, diagonal_mul, mvPolynomialPolynomial_2, of_apply]
  by_cases c : H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ
  · simp [a i j c]
  have := abs_le.1 (G.w i); have := abs_le.1 (G.w j)
  rw [mul_comm, ← mul_assoc, ← pow_add]
  congr 2; omega
theorem detDetMul (r : IsRegular (p : A)) (a : DerivationSubmoduleDiagonalCondition H Λ g) (e : g * derivationSubmodule p H μ A = derivationSubmodule p H μ A * g') : DerivationSubmoduleDiagonalCondition H Λ g' := by
  have d := congrArg det e
  rw [det_mul, det_mul, mul_comm, derivationSubmodule, det_diagonal, Finset.prod_pow_eq_pow_sum] at d
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 ((r.pow _).left d ▸ analyticAtGtDet a), fun x => gIdentity_3 (H := H) (μ := μ) r (gIdentity_2 r ?_)⟩,
    fun i j c => a.2 i j fun z => c ((r.pow _).left.mul_left_eq_zero_iff.1 ((diagonal_mul _ g' i j).symm.trans
      ((congrFun₂ e i j).symm.trans ((mul_diagonal _ g i j).trans (by rw [z, zero_mul])))))⟩
  rw [← mul_assoc, ← e, mul_assoc, ← mul_smul_comm, G.derivationSubmoduleIdentity_3, ← mul_assoc, a.1.2, mulVec_mulVec, mul_assoc, e, ← mul_assoc,
    ← mulVec_mulVec, ← G.derivationSubmoduleIdentity_3, smul_mul_assoc, mul_assoc]
theorem existsUnivIdentityConvLhs (r : IsRegular (p : A)) (j : (p : A) ∈ Ideal.jacobson ⊥) (a : DerivationSubmoduleDiagonalCondition H Λ g)
    (h : ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → (p : A) ∣ g i j) : ∃ g', DerivationSubmoduleDiagonalCondition H Λ g' ∧ g * derivationSubmodule p H μ A = derivationSubmodule p H μ A * g' := by
  obtain ⟨Z, ⟨z, e⟩, -⟩ := G.existsIdealQuotient r j a h
  have := G.mvPolynomialEq (p := p) e
  rw [mul_assoc, ← G.derivationSubmoduleIdentity_2 z, ← mul_assoc] at this
  have := (mul_nonsing_inv_cancel_right _ _ (analyticAtGtDet (G.submoduleIsUnitIffIsUnitDet z))).symm.trans ((congrArg (· * (ex H Z)⁻¹) this).trans (mul_assoc _ _ _))
  exact ⟨_, G.detDetMul r a this, this⟩
end TwoFamGenSymData

end PureShimura.PadicFrobenius.FrobeniusMatrices
