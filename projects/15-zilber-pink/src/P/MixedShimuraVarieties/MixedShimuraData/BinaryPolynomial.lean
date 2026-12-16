import P.MixedShimuraVarieties.MixedShimuraData.BijOnConnectedComponentIn
import P.PureShimuraVarieties.RootsAndWeights.ValueEqZero

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.S
open Matrix PureShimura PureShimura.L
variable {n : ℕ} {D : Datum n} {L : LieLattice n} {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R'] {a b c : Type}

def mvPolynomialInProof_5 (R : Type) [Field R] (A : Matrix a b ℚ) : Matrix a b R := A.map (Rat.cast : ℚ → R)
theorem mvPolynomialIdentity_15 [Fintype b] (A : Matrix a b ℚ) (B : Matrix b c ℚ) : mvPolynomialInProof_5 R (A * B) = mvPolynomialInProof_5 R A * mvPolynomialInProof_5 R B :=
  Matrix.map_mul (f := Rat.castHom R)
theorem mvPolynomialEqOne [DecidableEq a] : mvPolynomialInProof_5 R (1 : Matrix a a ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem mvPolynomialEqA (A : Matrix a b ℚ) : mvPolynomialInProof_5 ℚ A = A := rfl
theorem xIdentity_38 (x : MatrixMvPolynomialCondition n ℚ) : ofRealIdentity_3 ℚ x = x := rfl
theorem mapMatrixEqMvPolynomial (f : R →+* R') (A : Matrix a b ℚ) : (mvPolynomialInProof_5 R A).map f = mvPolynomialInProof_5 R' A := Matrix.ext fun _ _ => map_ratCast f _
theorem mapRatCastMatrixEq_2 (f : R →+* R') (x : MatrixMvPolynomialCondition n ℚ) : f ∘ ofRealIdentity_3 R x = ofRealIdentity_3 R' x := funext fun _ => map_ratCast f _
theorem mvPolynomialIdentity_34 (A : Matrix a (Fin n) ℚ) (x : MatrixMvPolynomialCondition n ℚ) : mvPolynomialInProof_5 R A *ᵥ ofRealIdentity_3 R x = fun i => ((A *ᵥ x) i : R) :=
  funext fun i => ((Rat.castHom R).map_mulVec A x i).symm
theorem algebraMapIdentity_2 (f : R →+* R') (x : MatrixMvPolynomialCondition n R) : (ad L R x).map f = ad L R' (f ∘ x) := by ext; simp [ad, Matrix.sum_apply]
theorem mvPolynomialIdentity_79 : mvPolynomialInProof_5 R (isKillingDistinct L ℚ) = isKillingDistinct L R := by ext; simp [mvPolynomialInProof_5, isKillingDistinct]
theorem mEqN {M N : Matrix a b R} (h : ∀ φ : R →ₗ[ℚ] ℚ, M.map φ = N.map φ) : M = N := Matrix.ext fun i j =>
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
    rw [map_sub, sub_eq_zero]; exact congrFun (congrFun (h φ) i) j)
theorem xEqZero_5 {x : a → R} (h : ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ x = 0) : x = 0 := funext fun i =>
  (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (h φ) i
section
variable (φ : R →ₗ[ℚ] ℚ)
theorem castHomIdentity_2 [Fintype b] (A : Matrix a b ℚ) (y : b → R) : φ ∘ (mvPolynomialInProof_5 R A *ᵥ y) = A *ᵥ (φ ∘ y) :=
  funext fun i => by simp [mvPolynomialInProof_5, mulVec, dotProduct, ← Rat.smul_def]
theorem algebraMapEqMul_2 [Fintype b] (A : Matrix a b ℚ) (M : Matrix b c R) : (mvPolynomialInProof_5 R A * M).map φ = A * M.map φ := by
  ext; simp [mvPolynomialInProof_5, mul_apply, ← Rat.smul_def]
theorem algebraMapEqMul_3 [Fintype b] (M : Matrix a b R) (A : Matrix b c ℚ) : (M * mvPolynomialInProof_5 R A).map φ = M.map φ * A := by
  ext; simp [mvPolynomialInProof_5, mul_apply, mul_comm (M _ _), ← Rat.smul_def, mul_comm (φ _)]
theorem matrixIdentityMapNegEq (x : MatrixMvPolynomialCondition n R) : (ad L R x).map φ = ad L ℚ (φ ∘ x) := by
  ext; simp [ad, Matrix.sum_apply, mul_comm (x _), ← zsmul_eq_mul, mul_comm (φ _)]
theorem mvPolynomialIdentity_39 (t : R) (A : Matrix a b ℚ) : (t • mvPolynomialInProof_5 R A).map φ = φ t • A := by
  ext; simp [mvPolynomialInProof_5, mul_comm t, ← Rat.smul_def, mul_comm (φ _)]
theorem dotProductMulCommEq (x : MatrixMvPolynomialCondition n R) (u : MatrixMvPolynomialCondition n ℚ) : φ (x ⬝ᵥ ofRealIdentity_3 R u) = (φ ∘ x) ⬝ᵥ u := by
  simp [dotProduct, ofRealIdentity_3, mul_comm (x _), ← Rat.smul_def, mul_comm (φ _)]
end

section
variable (D R)
def W : FlipCondition n R := ad D.L R (ofRealIdentity_3 R D.w)
def subgroupEquiv_4 : FlipCondition n R := (2 : R)⁻¹ • ((W D R - 1) * (W D R - 2))
def colIdentityMemValuationSubring : FlipCondition n R := W D R * (2 - W D R)
def BinaryPolynomialImpl : FlipCondition n R := (2 : R)⁻¹ • (W D R * (W D R - 1))
def G (k : ℕ) : Submodule R (MatrixMvPolynomialCondition n R) where
  carrier := grImpl D.L D.w R k
  add_mem' := fun h h' => (mulVec_add _ _ _).trans ((congrArg₂ (· + ·) h h').trans (smul_add _ _ _).symm)
  zero_mem' := (mulVec_zero _).trans (smul_zero _).symm
  smul_mem' := fun t _ h => (mulVec_smul _ _ _).trans ((congrArg (t • ·) h).trans (smul_comm _ _ _))
def mapDomainEqDegree (x : MatrixMvPolynomialCondition n R) : R := x ⬝ᵥ ofRealIdentity_3 R ((D.w ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ D.w)⁻¹ • isKillingDistinct D.L ℚ *ᵥ D.w)
end
theorem iffSubmoduleMemIInf {k : ℕ} {x : MatrixMvPolynomialCondition n R} : x ∈ G D R k ↔ W D R *ᵥ x = (k : R) • x := Iff.rfl
section
variable (f : R →+* R')
theorem mapMatrixIdentity_15 : f.mapMatrix (W D R) = W D R' := (algebraMapIdentity_2 f _).trans (by rw [mapRatCastMatrixEq_2, W])
theorem mapMatrixIdentity_17 (M : FlipCondition n R) : f.mapMatrix ((2 : R)⁻¹ • M) = (2 : R')⁻¹ • f.mapMatrix M := by ext; simp [map_ofNat]
theorem subgroupEquivIdentity_5 : (subgroupEquiv_4 D R).map f = subgroupEquiv_4 D R' :=
  show f.mapMatrix _ = _ by simp only [subgroupEquiv_4, mapMatrixIdentity_17, map_mul, map_sub, map_one, map_ofNat, mapMatrixIdentity_15]
theorem mapMatrixMapMulEq : (colIdentityMemValuationSubring D R).map f = colIdentityMemValuationSubring D R' := show f.mapMatrix _ = _ by simp only [colIdentityMemValuationSubring, map_mul, map_sub, map_ofNat, mapMatrixIdentity_15]
theorem binaryPolynomialIdentity : (BinaryPolynomialImpl D R).map f = BinaryPolynomialImpl D R' :=
  show f.mapMatrix _ = _ by simp only [BinaryPolynomialImpl, mapMatrixIdentity_17, map_mul, map_sub, map_one, mapMatrixIdentity_15]
theorem generalLinearGroupMembership {k : ℕ} {x : MatrixMvPolynomialCondition n R} (h : x ∈ G D R k) : f ∘ x ∈ G D R' k := funext fun i => by
  have := congrArg f (congrFun (iffSubmoduleMemIInf.1 h) i)
  rw [f.map_mulVec] at this
  exact (congrArg (fun M : FlipCondition n R' => (M *ᵥ f ∘ x) i) (mapMatrixIdentity_15 f)).symm.trans (this.trans (by simp))
theorem mapDotProductMvPolynomialEq (x : MatrixMvPolynomialCondition n R) : f (mapDomainEqDegree D R x) = mapDomainEqDegree D R' (f ∘ x) := by rw [mapDomainEqDegree, f.map_dotProduct, mapRatCastMatrixEq_2, mapDomainEqDegree]
end
theorem mvPolynomialEqSubgroupEquiv : mvPolynomialInProof_5 R (subgroupEquiv_4 D ℚ) = subgroupEquiv_4 D R := subgroupEquivIdentity_5 (Rat.castHom R)
theorem mvPolynomialIdentity_71 : mvPolynomialInProof_5 R (colIdentityMemValuationSubring D ℚ) = colIdentityMemValuationSubring D R := mapMatrixMapMulEq (Rat.castHom R)
theorem mvPolynomialEqBinaryPolynomial : mvPolynomialInProof_5 R (BinaryPolynomialImpl D ℚ) = BinaryPolynomialImpl D R := binaryPolynomialIdentity (Rat.castHom R)
theorem asIdealEqP : W D R * (W D R - 1) * (W D R - 2) = 0 := by
  simpa only [map_mul, map_sub, map_one, map_ofNat, map_zero, mapMatrixIdentity_15] using
    congrArg (Rat.castHom R).mapMatrix (show W D ℚ * (W D ℚ - 1) * (W D ℚ - 2) = 0 from D.deg)
theorem oneAddOneEqTwoAddMulVecEq (x : MatrixMvPolynomialCondition n R) : (2 : FlipCondition n R) *ᵥ x = (2 : R) • x := by rw [← one_add_one_eq_two, add_mulVec, one_mulVec, two_smul]
theorem subgroupEquivEqOne : subgroupEquiv_4 D R + colIdentityMemValuationSubring D R + BinaryPolynomialImpl D R = 1 := by
  refine smul_right_injective _ (two_ne_zero : (2 : R) ≠ 0) ?_
  simp only [subgroupEquiv_4, colIdentityMemValuationSubring, BinaryPolynomialImpl, smul_add, smul_inv_smul₀ (two_ne_zero : (2 : R) ≠ 0)]
  simp only [two_smul]
  noncomm_ring
theorem mulEqSubring (x : MatrixMvPolynomialCondition n R) : subgroupEquiv_4 D R *ᵥ x + colIdentityMemValuationSubring D R *ᵥ x + BinaryPolynomialImpl D R *ᵥ x = x := by rw [← add_mulVec, ← add_mulVec, subgroupEquivEqOne, one_mulVec]
theorem matrixEqZero_4 (x : MatrixMvPolynomialCondition n R) : subgroupEquiv_4 D R *ᵥ x ∈ G D R 0 := by
  rw [iffSubmoduleMemIInf, mulVec_mulVec, subgroupEquiv_4, mul_smul_comm, ← mul_assoc, asIdealEqP]; simp
theorem matrixEqOne_4 (x : MatrixMvPolynomialCondition n R) : colIdentityMemValuationSubring D R *ᵥ x ∈ G D R 1 := by
  rw [iffSubmoduleMemIInf, mulVec_mulVec, show W D R * colIdentityMemValuationSubring D R = colIdentityMemValuationSubring D R by
    rw [colIdentityMemValuationSubring]; linear_combination (norm := noncomm_ring) -asIdealEqP (D := D) (R := R), Nat.cast_one, one_smul]
theorem prodEqMul (x : MatrixMvPolynomialCondition n R) : BinaryPolynomialImpl D R *ᵥ x ∈ G D R 2 := by
  rw [iffSubmoduleMemIInf, mulVec_mulVec, BinaryPolynomialImpl, mul_smul_comm, show W D R * (W D R * (W D R - 1)) = 2 * (W D R * (W D R - 1)) by
    linear_combination (norm := noncomm_ring) asIdealEqP (D := D) (R := R), ← mul_smul_comm, ← mulVec_mulVec, oneAddOneEqTwoAddMulVecEq, Nat.cast_ofNat]
variable {x y z : MatrixMvPolynomialCondition n R} {j k : ℕ}
theorem subgroupEquivEqBinaryPolynomial_3 (h : x ∈ G D R k) : subgroupEquiv_4 D R *ᵥ x = (2⁻¹ * ((k - 1) * (k - 2)) : R) • x ∧ colIdentityMemValuationSubring D R *ᵥ x = (k * (2 - k) : R) • x ∧
    BinaryPolynomialImpl D R *ᵥ x = (2⁻¹ * (k * (k - 1)) : R) • x := by
  simp only [subgroupEquiv_4, colIdentityMemValuationSubring, BinaryPolynomialImpl, smul_mulVec, ← mulVec_mulVec, sub_mulVec, oneAddOneEqTwoAddMulVecEq, one_mulVec, mulVec_sub, mulVec_smul, iffSubmoduleMemIInf.1 h]
  refine ⟨?_, ?_, ?_⟩ <;> module
theorem subgroupEquivEqBinaryPolynomial_2 (h : x ∈ G D R 0) : subgroupEquiv_4 D R *ᵥ x = x ∧ colIdentityMemValuationSubring D R *ᵥ x = 0 ∧ BinaryPolynomialImpl D R *ᵥ x = 0 := by simpa using subgroupEquivEqBinaryPolynomial_3 h
theorem subgroupEquivEqBinaryPolynomial (h : x ∈ G D R 1) : subgroupEquiv_4 D R *ᵥ x = 0 ∧ colIdentityMemValuationSubring D R *ᵥ x = x ∧ BinaryPolynomialImpl D R *ᵥ x = 0 := by
  have := subgroupEquivEqBinaryPolynomial_3 h; norm_num at this; exact this
theorem mulEqE (h : x ∈ G D R 2) : subgroupEquiv_4 D R *ᵥ x = 0 ∧ colIdentityMemValuationSubring D R *ᵥ x = 0 ∧ BinaryPolynomialImpl D R *ᵥ x = x := by
  have := subgroupEquivEqBinaryPolynomial_3 h; norm_num at this; exact this
theorem addMembership_2 (h : x ∈ G D R j) (h' : y ∈ G D R k) : ad D.L R x *ᵥ y ∈ G D R (j + k) := by
  rw [iffSubmoduleMemIInf] at *
  rw [W, arithmeticEqMvPolynomial, ← W, h, h', matrixMapSmulEq, smul_mulVec, mulVec_smul, Nat.cast_add, add_smul]
theorem differentiableAtGtIntegral (h : x ∈ G D R (k + 3)) : x = 0 := by
  have := congrArg (· *ᵥ x) (asIdealEqP (D := D) (R := R))
  simp only [← mulVec_mulVec, sub_mulVec, oneAddOneEqTwoAddMulVecEq, one_mulVec, mulVec_sub, mulVec_smul, iffSubmoduleMemIInf.1 h, zero_mulVec] at this
  have e : (((k + 3) * (k + 2) * (k + 1) : ℕ) : R) • x = 0 := by rw [← this]; push_cast; module
  exact (smul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 (by positivity))
theorem valueEqZero_94 (h : x ∈ G D R 1) (h' : y ∈ G D R 2) : ad D.L R x *ᵥ y = 0 := have := addMembership_2 h h'; differentiableAtGtIntegral (k := 0) this
theorem valueEqZero_108 (h : x ∈ G D R 2) (h' : y ∈ G D R 1) : ad D.L R x *ᵥ y = 0 := have := addMembership_2 h h'; differentiableAtGtIntegral (k := 0) this
theorem valueEqZero_90 (h : x ∈ G D R 2) (h' : y ∈ G D R 2) : ad D.L R x *ᵥ y = 0 := have := addMembership_2 h h'; differentiableAtGtIntegral (k := 1) this
theorem finsuppStrictBound : ofRealIdentity_3 R D.w ∈ G D R 0 := by rw [iffSubmoduleMemIInf, W, valueEqZero_5]; simp
theorem toPIdentitySubgroupEquivEq (h : x ∈ G D R k) : ad D.L R x *ᵥ ofRealIdentity_3 R D.w = -((k : R) • x) := by rw [mulVecDotProductEq, ← W, iffSubmoduleMemIInf.1 h]
theorem toPIdentity (h0 : x ∈ G D R 0) (h1 : y ∈ G D R 1) (h2 : z ∈ G D R 2) :
    subgroupEquiv_4 D R *ᵥ (x + y + z) = x ∧ colIdentityMemValuationSubring D R *ᵥ (x + y + z) = y ∧ BinaryPolynomialImpl D R *ᵥ (x + y + z) = z := by
  simp [mulVec_add, subgroupEquivEqBinaryPolynomial_2 h0, subgroupEquivEqBinaryPolynomial h1, mulEqE h2]
theorem singleIdentity_5 (x y : MatrixMvPolynomialCondition n R) : subgroupEquiv_4 D R *ᵥ ad D.L R x *ᵥ y = ad D.L R (subgroupEquiv_4 D R *ᵥ x) *ᵥ subgroupEquiv_4 D R *ᵥ y ∧
    colIdentityMemValuationSubring D R *ᵥ ad D.L R x *ᵥ y = ad D.L R (subgroupEquiv_4 D R *ᵥ x) *ᵥ colIdentityMemValuationSubring D R *ᵥ y + ad D.L R (colIdentityMemValuationSubring D R *ᵥ x) *ᵥ subgroupEquiv_4 D R *ᵥ y ∧
    BinaryPolynomialImpl D R *ᵥ ad D.L R x *ᵥ y = ad D.L R (subgroupEquiv_4 D R *ᵥ x) *ᵥ BinaryPolynomialImpl D R *ᵥ y + ad D.L R (colIdentityMemValuationSubring D R *ᵥ x) *ᵥ colIdentityMemValuationSubring D R *ᵥ y +
      ad D.L R (BinaryPolynomialImpl D R *ᵥ x) *ᵥ subgroupEquiv_4 D R *ᵥ y := by
  have := toPIdentity (addMembership_2 (matrixEqZero_4 (D := D) x) (matrixEqZero_4 y)) (add_mem (addMembership_2 (matrixEqZero_4 x) (matrixEqOne_4 y)) (addMembership_2 (matrixEqOne_4 x) (matrixEqZero_4 y)))
    (add_mem (add_mem (addMembership_2 (matrixEqZero_4 x) (prodEqMul y)) (addMembership_2 (matrixEqOne_4 x) (matrixEqOne_4 y))) (addMembership_2 (prodEqMul x) (matrixEqZero_4 y)))
  refine (?_ : _ = ad D.L R x *ᵥ y) ▸ this
  conv_rhs => rw [← mulEqSubring (D := D) x, ← mulEqSubring (D := D) y]
  simp only [addIdentity_2, add_mulVec, mulVec_add (ad _ _ _), valueEqZero_94 (matrixEqOne_4 x) (prodEqMul y), valueEqZero_108 (prodEqMul x) (matrixEqOne_4 y), valueEqZero_90 (prodEqMul x) (prodEqMul y)]
  abel
theorem aEqB_2 [Fintype b] [DecidableEq b] {M N : Matrix a b R} (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N :=
  Matrix.ext fun i j => by simpa using congrFun (h (Pi.single j 1)) i
theorem subgroupEquivIdentity_3 : subgroupEquiv_4 D R * subgroupEquiv_4 D R = subgroupEquiv_4 D R := aEqB_2 fun v => by rw [← mulVec_mulVec, (subgroupEquivEqBinaryPolynomial_2 (matrixEqZero_4 v)).1]
theorem subgroupEquivIdentity_7 (x : MatrixMvPolynomialCondition n R) : subgroupEquiv_4 D R * ad D.L R x = ad D.L R (subgroupEquiv_4 D R *ᵥ x) * subgroupEquiv_4 D R :=
  aEqB_2 fun v => by rw [← mulVec_mulVec, (singleIdentity_5 x v).1, mulVec_mulVec]
theorem subgroupEquivIdentity_6 (x : MatrixMvPolynomialCondition n R) : subgroupEquiv_4 D R * ad D.L R x * subgroupEquiv_4 D R = subgroupEquiv_4 D R * ad D.L R x := by rw [subgroupEquivIdentity_7, mul_assoc, subgroupEquivIdentity_3]
theorem valueEqZero_52 : isKillingDistinct D.L R * W D R = 0 := by
  have e : (W D R)ᵀ * isKillingDistinct D.L R = -(isKillingDistinct D.L R * W D R) := mulIdentity_13 _
  have d := asIdealEqP (D := D) (R := R)
  have d' := congrArg transpose d
  simp only [transpose_mul, transpose_sub, transpose_one, transpose_ofNat, transpose_zero] at d'
  generalize (W D R)ᵀ = V at *
  generalize W D R = U, isKillingDistinct D.L R = K at *
  have h : K * U * (U + 1) * (U + 2) = 0 := by
    linear_combination (norm := noncomm_ring) (V - 2) * (V - 1) * e - (V - 2) * e * U + e * (U + 1) * U - d' * K
  refine smul_right_injective _ (by norm_num : (12 : R) ≠ 0) ?_
  have q : ∀ M : FlipCondition n R, (12 : R) • M = 12 * M := fun M => by
    rw [← Nat.cast_ofNat (R := R), Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
  simp only [q]
  linear_combination (norm := noncomm_ring) (h - K * d) * (3 - U) + 6 * (K * d)
theorem valueEqZero_566 (x y : MatrixMvPolynomialCondition n R) : (ad D.L R x *ᵥ y) ⬝ᵥ isKillingDistinct D.L R *ᵥ ofRealIdentity_3 R D.w = 0 := by
  rw [vecMulTransposeDotProductMulVecEq, mulVecDotProductEq, ← W, mulVec_neg, mulVec_mulVec, valueEqZero_52]; simp
theorem tailIdentity (x : MatrixMvPolynomialCondition n R) : mapDomainEqDegree D R x = (ofRealIdentity_3 R D.w ⬝ᵥ isKillingDistinct D.L R *ᵥ ofRealIdentity_3 R D.w)⁻¹ * (x ⬝ᵥ isKillingDistinct D.L R *ᵥ ofRealIdentity_3 R D.w) := by
  rw [← mvPolynomialIdentity_79, mvPolynomialIdentity_34]; simp [mapDomainEqDegree, ofRealIdentity_3, dotProduct, Finset.mul_sum, mul_left_comm]
theorem valueEqZero_154 (x y : MatrixMvPolynomialCondition n R) : mapDomainEqDegree D R (ad D.L R x *ᵥ y) = 0 := by rw [tailIdentity, valueEqZero_566, mul_zero]
theorem valueEqZero_193 (h : x ∈ G D R (k + 1)) : mapDomainEqDegree D R x = 0 := by
  have := valueEqZero_154 (D := D) (ofRealIdentity_3 R D.w) x
  rw [← W, iffSubmoduleMemIInf.1 h, mapDomainEqDegree, smul_dotProduct, smul_eq_zero] at this
  exact this.resolve_left (Nat.cast_ne_zero.2 k.succ_ne_zero)
def rangeFilter (D : Datum n) : Prop := D.w = 0 ∨ mapDomainEqDegree D ℚ D.w = 1
theorem minAnalyticAt {J : MatrixMvPolynomialCondition n ℝ} (h : SubRelCondition D J) : rangeFilter D := by
  by_contra! c
  rw [rangeFilter, not_or] at c
  have e : ofRealIdentity_3 ℝ D.w ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ ofRealIdentity_3 ℝ D.w = 0 := by
    by_contra e
    exact c.2 ((Rat.castHom ℝ).injective (((mapDotProductMvPolynomialEq _ _).trans (tailIdentity _)).trans ((inv_mul_cancel₀ e).trans (map_one _).symm)))
  have := (h.2.1 _ finsuppStrictBound).2 (fun z => c.1 (funext fun i => Rat.cast_eq_zero.1 (congrFun z i))) e
  rw [← mulVec_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, toPIdentitySubgroupEquivEq h.1] at this
  simp [e] at this
theorem mvPolynomialInProof_113 (h : D.w = 0) (x : MatrixMvPolynomialCondition n R) : x ∈ G D R 0 := by
  rw [iffSubmoduleMemIInf, W, h, show ofRealIdentity_3 R (0 : MatrixMvPolynomialCondition n ℚ) = 0 from funext fun _ => Rat.cast_zero, valueEqZero]; simp
theorem matrixInProof_78 (h : rangeFilter D) (x : MatrixMvPolynomialCondition n R) : (x - mapDomainEqDegree D R x • ofRealIdentity_3 R D.w) ⬝ᵥ isKillingDistinct D.L R *ᵥ ofRealIdentity_3 R D.w = 0 := by
  obtain h | h := h
  · rw [h, show ofRealIdentity_3 R (0 : MatrixMvPolynomialCondition n ℚ) = 0 from funext fun _ => Rat.cast_zero]; simp
  · have e := ((mapDotProductMvPolynomialEq (Rat.castHom R) _).trans (tailIdentity _)).symm.trans ((congrArg _ h).trans (map_one _))
    rw [sub_dotProduct, smul_dotProduct, tailIdentity, smul_eq_mul]
    change _ * (ofRealIdentity_3 R D.w ⬝ᵥ _) = 1 at e
    linear_combination -(x ⬝ᵥ isKillingDistinct D.L R *ᵥ ofRealIdentity_3 R D.w) * e
theorem binaryPolynomialIdentity_4 (h : rangeFilter D) (x : MatrixMvPolynomialCondition n R) : ad D.L R x * BinaryPolynomialImpl D R = (2 * mapDomainEqDegree D R x) • BinaryPolynomialImpl D R := mEqN fun φ => by
  rw [← mvPolynomialEqBinaryPolynomial, algebraMapEqMul_3, mvPolynomialIdentity_39, matrixIdentityMapNegEq, two_mul, map_add, mapDomainEqDegree, dotProductMulCommEq, ← two_mul]
  generalize φ ∘ x = u
  refine aEqB_2 fun v => ?_
  have := D.cen _ (sub_mem (matrixEqZero_4 (D := D) u) ((G D ℚ 0).smul_mem _ finsuppStrictBound)) (matrixInProof_78 h (subgroupEquiv_4 D ℚ *ᵥ u)) _ (prodEqMul v)
  rw [subIdentity, matrixMapSmulEq, sub_mulVec, smul_mulVec, ← W, iffSubmoduleMemIInf.1 (prodEqMul v), sub_eq_zero] at this
  change _ = ((2 * mapDomainEqDegree D ℚ u) • _) *ᵥ v
  conv_lhs => rw [← mulEqSubring (D := D) u]
  conv_rhs => rw [← mulEqSubring (D := D) u]
  rw [← mulVec_mulVec, addIdentity_2, addIdentity_2, add_mulVec, add_mulVec, this, valueEqZero_94 (matrixEqOne_4 u) (prodEqMul v), valueEqZero_90 (prodEqMul u) (prodEqMul v),
    mapDomainEqDegree, mapDomainEqDegree, add_dotProduct, add_dotProduct, ← mapDomainEqDegree, ← mapDomainEqDegree, ← mapDomainEqDegree, valueEqZero_193 (matrixEqOne_4 u), valueEqZero_193 (prodEqMul u), smul_mulVec]
  module
theorem mulIdentity_77 (h : rangeFilter D) (x : MatrixMvPolynomialCondition n R) (m : y ∈ G D R 2) : ad D.L R x *ᵥ y = (2 * mapDomainEqDegree D R x) • y := by
  rw [← (mulEqE m).2.2, mulVec_mulVec, binaryPolynomialIdentity_4 h, smul_mulVec]
end MixedShimura.S
