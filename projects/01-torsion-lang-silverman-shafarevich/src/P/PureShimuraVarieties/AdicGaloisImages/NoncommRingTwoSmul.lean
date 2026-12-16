import P.PureShimuraVarieties.AdicGaloisImages.YExt

set_option autoImplicit false
noncomputable section
namespace PureShimura.L
open Matrix Complex Finset
variable {n : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}

section
variable {R : Type} [CommRing R]

theorem mvPolynomialIdentity_4 {κ : Type} [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ R} (h : ∀ u v, u ⬝ᵥ A *ᵥ v = u ⬝ᵥ B *ᵥ v) : A = B := by
  ext i j
  simpa using h (Pi.single i 1) (Pi.single j 1)

theorem sumIdentity_20 {κ : Type} [Fintype κ] [DecidableEq κ] (M : Fin n → Matrix κ κ R)
    (h : ∀ i j, M i * M j - M j * M i = ∑ k, (L.c i k j : R) • M k) (x y : Fin n → R) :
    ∑ k, (ad L R x *ᵥ y) k • M k = (∑ i, x i • M i) * (∑ j, y j • M j) - (∑ j, y j • M j) * ∑ i, x i • M i := by
  have e : (∑ i, x i • M i) * (∑ j, y j • M j) - (∑ j, y j • M j) * ∑ i, x i • M i =
      ∑ i, ∑ j, (x i * y j) • (M i * M j - M j * M i) := by
    simp only [sum_mul_sum, smul_sub, sum_sub_distrib, smul_mul_smul_comm]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (y j)]
  rw [e]
  simp only [h, smul_sum, smul_smul, mulVec, dotProduct, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul,
    sum_mul, sum_smul]
  refine ((sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)).trans sum_comm).trans ?_
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [mul_right_comm]

variable (L R) in
def matrixInProof_14 : (Fin n → R) →ₗ[R] Matrix (Fin n) (Fin n) R := Fintype.linearCombination R fun i => (L.c i).map (Int.cast : ℤ → R)
theorem matrixIdentity_13 (x : Fin n → R) : ad L R x = matrixInProof_14 L R x := rfl

theorem mulIdentity_3 (x y : Fin n → R) : ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x :=
  sumIdentity_20 _ (fun i j => by
    have := congrArg (Int.castRingHom R).mapMatrix (L.jac i j)
    rw [map_sub, map_mul, map_mul, map_sum] at this
    exact this.trans (sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul R _ _).symm)) x y

theorem mulVecDotProductEq (x y : Fin n → R) : ad L R x *ᵥ y = -(ad L R y *ᵥ x) := funext fun k => by
  simp only [mulVec, dotProduct, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, sum_mul, Pi.neg_apply,
    ← sum_neg_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [L.alt i j k]; push_cast; ring

theorem traceIdentity (x y : Fin n → R) : x ⬝ᵥ isKillingDistinct L R *ᵥ y = (ad L R x * ad L R y).trace := by
  have e : ∀ i j, isKillingDistinct L R i j = ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace := fun i j => by
    simp [isKillingDistinct, trace, mul_apply]
  rw [ad, ad, sum_mul_sum]
  simp only [smul_mul_smul_comm, trace_sum, trace_smul]
  simp only [mulVec, dotProduct, mul_sum, e, smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem matrixCastEq : (isKillingDistinct L R)ᵀ = isKillingDistinct L R := Matrix.ext fun i j => congrArg Int.cast (trace_mul_comm _ _)

theorem addEqZero (x : Fin n → R) : (ad L R x)ᵀ * isKillingDistinct L R + isKillingDistinct L R * ad L R x = 0 := mvPolynomialIdentity_4 fun u v => by
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, traceIdentity, traceIdentity,
    mulIdentity_3, mulIdentity_3, zero_mulVec, dotProduct_zero, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, trace_mul_comm (ad L R x),
    mul_assoc, mul_assoc]
  ring

variable (R) in
abbrev idealIdentity (γ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) R := γ.1.map (Int.cast : ℤ → R)
theorem idealIdentityIdentity_2 (γ δ : GL (Fin n) ℤ) : idealIdentity R (γ * δ) = idealIdentity R γ * idealIdentity R δ := Matrix.map_mul (f := Int.castRingHom R)
theorem idealIdentityEqOne : idealIdentity R (1 : GL (Fin n) ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem idealIdentityIdentity (γ : GL (Fin n) ℤ) : idealIdentity R γ * idealIdentity R γ⁻¹ = 1 ∧ idealIdentity R γ⁻¹ * idealIdentity R γ = 1 :=
  ⟨by rw [← idealIdentityIdentity_2, mul_inv_cancel, idealIdentityEqOne], by rw [← idealIdentityIdentity_2, inv_mul_cancel, idealIdentityEqOne]⟩

theorem idealIdentityIdentity_3 {γ : GL (Fin n) ℤ} (h : ArithmeticActionCondition_2 L J₀ γ) (x : Fin n → R) :
    idealIdentity R γ * ad L R x = ad L R (idealIdentity R γ *ᵥ x) * idealIdentity R γ := by
  have mp : ∀ y : Fin n → ℤ, (ad L ℤ y).map (Int.cast : ℤ → R) = ad L R fun i => y i := fun y => by
    ext p q
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
  have e : ∀ i, idealIdentity R γ * matrixInProof_14 L R (Pi.single i 1) = matrixInProof_14 L R (idealIdentity R γ *ᵥ Pi.single i 1) * idealIdentity R γ := fun i => by
    have := congrArg (Int.castRingHom R).mapMatrix (h.1 (Pi.single i 1))
    rw [map_mul, map_mul] at this
    refine (congrArg _ ((congrArg _ (funext fun k => ?_)).trans (mp _).symm)).trans
      (this.trans (congrArg (· * idealIdentity R γ) ((mp _).trans (congrArg _ (funext fun k => ?_)))))
    · simp [Pi.single_apply]
    · simp
  rw [matrixIdentity_13, matrixIdentity_13, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]

theorem idealIdentityIdentity_5 {γ : GL (Fin n) ℤ} (h : ArithmeticActionCondition_2 L J₀ γ) (x : Fin n → R) :
    ad L R (idealIdentity R γ *ᵥ x) = idealIdentity R γ * ad L R x * idealIdentity R γ⁻¹ := by rw [idealIdentityIdentity_3 h, mul_assoc, (idealIdentityIdentity γ).1, mul_one]

theorem idealIdentityIdentity_4 {γ : GL (Fin n) ℤ} (h : ArithmeticActionCondition_2 L J₀ γ) : (idealIdentity R γ)ᵀ * isKillingDistinct L R * idealIdentity R γ = isKillingDistinct L R := mvPolynomialIdentity_4 fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, traceIdentity, traceIdentity, idealIdentityIdentity_5 h u, mul_assoc,
    idealIdentityIdentity_5 h v, ← mul_assoc (idealIdentity R γ⁻¹), ← mul_assoc (idealIdentity R γ⁻¹), (idealIdentityIdentity γ).2, one_mul, ← mul_assoc, trace_mul_comm,
    ← mul_assoc, ← mul_assoc, (idealIdentityIdentity γ).2, one_mul]
end

variable {R : Type} [Field R] [CharZero R]

theorem detNeZero (h : J₀ ∈ pts L) : (isKillingDistinct L R).det ≠ 0 := by
  have e : ∀ (S : Type) [CommRing S], (isKillingDistinct L S).det = ((isKillingDistinct L ℤ).det : ℤ) := fun S _ => (Int.cast_det (isKillingDistinct L ℤ)).symm
  have := h.2.det_pos.ne'
  rw [det_neg, det_mul, e] at this
  rw [e]
  exact Int.cast_ne_zero.2 (Int.cast_ne_zero.1 (left_ne_zero_of_mul (right_ne_zero_of_mul this)))

theorem xEqZero_2 (h : J₀ ∈ pts L) {x : Fin n → R} (e : ad L R x = 0) : x = 0 :=
  eq_zero_of_mulVec_eq_zero (detNeZero h) (funext fun i => by
    have := traceIdentity (L := L) (Pi.single i 1) x
    rwa [e, mul_zero, trace_zero, single_dotProduct, one_mul] at this)

theorem injectiveLieAlgebra (h : J₀ ∈ pts L) : Function.Injective (ad L R) := (injective_iff_map_eq_zero (matrixInProof_14 L R)).2 fun _ => xEqZero_2 h
theorem existsIsUnitTraceLinearMap (h : J₀ ∈ pts L) {δ : Matrix (Fin n) (Fin n) R} (d : ∀ x, ad L R (δ *ᵥ x) = δ * ad L R x - ad L R x * δ) :
    ∃ y, δ = ad L R y := by
  have u := (detNeZero (R := R) h).isUnit
  let φ : (Fin n → R) →ₗ[R] R := traceLinearMap _ R R ∘ₗ LinearMap.mulRight R δ ∘ₗ matrixInProof_14 L R
  obtain ⟨y, e⟩ : ∃ y, ∀ x, x ⬝ᵥ isKillingDistinct L R *ᵥ y = (ad L R x * δ).trace := ⟨(isKillingDistinct L R)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
    exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
  refine ⟨y, ((isUnit_iff_isUnit_det _).2 u).mul_left_cancel (mvPolynomialIdentity_4 fun a b => ?_)⟩
  have := e (ad L R b *ᵥ a)
  rw [traceIdentity, mulIdentity_3] at this
  rw [← mulVec_mulVec, ← mulVec_mulVec, traceIdentity, traceIdentity, d, mulIdentity_3]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L R a) _ (ad L R b)] at this ⊢
  exact this.symm

section
variable {R : Type} [CommRing R]
theorem addIdentity_2 (x y : Fin n → R) : ad L R (x + y) = ad L R x + ad L R y := (matrixInProof_14 L R).map_add x y
theorem subIdentity (x y : Fin n → R) : ad L R (x - y) = ad L R x - ad L R y := (matrixInProof_14 L R).map_sub x y
theorem matrixMapNegEq (x : Fin n → R) : ad L R (-x) = -ad L R x := (matrixInProof_14 L R).map_neg x
theorem matrixMapSmulEq (c : R) (x : Fin n → R) : ad L R (c • x) = c • ad L R x := (matrixInProof_14 L R).map_smul c x
theorem valueEqZero : ad L R 0 = 0 := (matrixInProof_14 L R).map_zero
theorem sumIdentity_2 {ι : Type} (s : Finset ι) (x : ι → Fin n → R) : ad L R (∑ i ∈ s, x i) = ∑ i ∈ s, ad L R (x i) := map_sum (matrixInProof_14 L R) x s
theorem arithmeticEqMvPolynomial (x y z : Fin n → R) :
    ad L R x *ᵥ ad L R y *ᵥ z = ad L R (ad L R x *ᵥ y) *ᵥ z + ad L R y *ᵥ ad L R x *ᵥ z := by
  rw [mulIdentity_3, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_add_cancel]
theorem traceIdentityTraceMulCommEq (x y : Fin n → R) : x ⬝ᵥ isKillingDistinct L R *ᵥ y = y ⬝ᵥ isKillingDistinct L R *ᵥ x := by rw [traceIdentity, traceIdentity, trace_mul_comm]
theorem mulIdentity_13 (x : Fin n → R) : (ad L R x)ᵀ * isKillingDistinct L R = -(isKillingDistinct L R * ad L R x) := eq_neg_of_add_eq_zero_left (addEqZero x)
theorem vecMulTransposeDotProductMulVecEq (x u v : Fin n → R) : (ad L R x *ᵥ u) ⬝ᵥ isKillingDistinct L R *ᵥ v = -(u ⬝ᵥ isKillingDistinct L R *ᵥ ad L R x *ᵥ v) := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulIdentity_13, neg_mulVec, dotProduct_neg, mulVec_mulVec]
variable (L) in
def MvPolynomialIsHomogeneousCondition (g : Matrix (Fin n) (Fin n) R) : Prop := ∀ x, g * ad L R x = ad L R (g *ᵥ x) * g
variable {g g' : Matrix (Fin n) (Fin n) R}
theorem MvPolynomialIsHomogeneousCondition.colIdentity (h : MvPolynomialIsHomogeneousCondition L g) (x y : Fin n → R) : g *ᵥ ad L R x *ᵥ y = ad L R (g *ᵥ x) *ᵥ g *ᵥ y := by
  rw [mulVec_mulVec, h, mulVec_mulVec]
theorem MvPolynomialIsHomogeneousCondition.mul (h : MvPolynomialIsHomogeneousCondition L g) (h' : MvPolynomialIsHomogeneousCondition L g') : MvPolynomialIsHomogeneousCondition L (g * g') := fun x => by
  rw [mul_assoc, h', ← mul_assoc, h, mulVec_mulVec, mul_assoc]
theorem MvPolynomialIsHomogeneousCondition.singleIdentity_3 (h : MvPolynomialIsHomogeneousCondition L g) (e : g * g' = 1) (x : Fin n → R) : ad L R (g *ᵥ x) = g * ad L R x * g' := by
  rw [h, mul_assoc, e, mul_one]
theorem MvPolynomialIsHomogeneousCondition.fderivIdentity (h : MvPolynomialIsHomogeneousCondition L g) (e : g * g' = 1) : MvPolynomialIsHomogeneousCondition L g' := fun x => by
  have := h.singleIdentity_3 e (g' *ᵥ x)
  rw [mulVec_mulVec, e, one_mulVec] at this
  rw [this, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
theorem MvPolynomialIsHomogeneousCondition.isKillingDistinct (h : MvPolynomialIsHomogeneousCondition L g) (e : g * g' = 1) : gᵀ * isKillingDistinct L R * g = isKillingDistinct L R := mvPolynomialIdentity_4 fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, traceIdentity, traceIdentity, h.singleIdentity_3 e v, ← mul_assoc,
    ← mul_assoc, ← h, trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
end
theorem valueEqZero_5 (x : Fin n → R) : ad L R x *ᵥ x = 0 := by
  have := mulVecDotProductEq (L := L) x x
  rw [eq_neg_iff_add_eq_zero, ← two_smul R] at this
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero
theorem submoduleCompletionSubring {y : Fin n → R} (h : ad L R y ^ 3 = -ad L R y) (x : Fin n → R) :
    ad L R y ^ 2 * ad L R x * ad L R y = ad L R y * ad L R x * ad L R y ^ 2 := by
  have a := congrArg (fun M => ad L R (M *ᵥ x)) h
  simp only [pow_three, ← mulVec_mulVec, neg_mulVec, matrixMapNegEq, mulIdentity_3] at a
  refine smul_right_injective _ (three_ne_zero : (3 : R) ≠ 0) ?_
  simp only [show (3 : R) = 1 + 1 + 1 by norm_num, add_smul, one_smul]
  linear_combination (norm := noncomm_ring) h * ad L R x - ad L R x * h - a
theorem powEqMul_13 {y : Fin n → R} (h : ad L R y ^ 3 = -ad L R y) (x : Fin n → R) :
    ad L R y ^ 2 * ad L R x * ad L R y ^ 2 = -(ad L R y * ad L R x * ad L R y) := by
  linear_combination (norm := noncomm_ring) h * ad L R x * ad L R y - ad L R y * submoduleCompletionSubring h x
variable (L) in
def matrixInProof_21 (y : Fin n → R) : Matrix (Fin n) (Fin n) R := 1 + (2 : R) • ad L R y ^ 2
section
variable {y : Fin n → R} (h : ad L R y ^ 3 = -ad L R y)
theorem matrixEqY : matrixInProof_21 L y *ᵥ y = y := by
  rw [matrixInProof_21, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, valueEqZero_5, mulVec_zero, smul_zero, add_zero, one_mulVec]
theorem MvPolynomialIsHomogeneousCondition.matrixInProof_21 {g g' : Matrix (Fin n) (Fin n) R} (a : MvPolynomialIsHomogeneousCondition L g) (e : g * g' = 1) : matrixInProof_21 L (g *ᵥ y) = g * matrixInProof_21 L y * g' := by
  have := mul_eq_one_comm.1 e
  simp only [PureShimura.L.matrixInProof_21, a.singleIdentity_3 e, two_smul]
  linear_combination (norm := noncomm_ring) 2 * (g * ad L R y * this * ad L R y * g') - e
include h
theorem matrixEqOne_6 : matrixInProof_21 L y * matrixInProof_21 L y = 1 := by
  simp only [matrixInProof_21, two_smul]
  linear_combination (norm := noncomm_ring) 4 * (ad L R y * h)
theorem matrixIdentity_213 : matrixInProof_21 L y * ad L R y = -ad L R y := by
  simp only [matrixInProof_21, two_smul]
  linear_combination (norm := noncomm_ring) 2 * h
theorem matrixIdentity_511 : ad L R y * matrixInProof_21 L y = -ad L R y := by
  simp only [matrixInProof_21, two_smul]
  linear_combination (norm := noncomm_ring) 2 * h
theorem matrixInProof_71 : MvPolynomialIsHomogeneousCondition L (matrixInProof_21 L y) := fun x => by
  have : ad L R (matrixInProof_21 L y *ᵥ x) = matrixInProof_21 L y * ad L R x * matrixInProof_21 L y := by
    simp only [matrixInProof_21, add_mulVec, one_mulVec, two_smul, pow_two, ← mulVec_mulVec, addIdentity_2, mulIdentity_3]
    linear_combination (norm := noncomm_ring) -4 * powEqMul_13 h x
  rw [this, mul_assoc, matrixEqOne_6 h, mul_one]
end
theorem comapIdentityEqOfRealHom (x : Fin n → ℝ) : ad L ℂ (comapIdentity x) = (ad L ℝ x).map ofReal := by
  ext p q; simp [ad, comapIdentity, Matrix.sum_apply]
theorem comapIdentityEqOfReal {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) : comapIdentity (A *ᵥ x) = A.map ofReal *ᵥ comapIdentity x := by
  ext i; simp [comapIdentity, mulVec, dotProduct]
theorem ofRealIdentity_10 : isKillingDistinct L ℂ = (isKillingDistinct L ℝ).map ofReal := by ext i j; simp [isKillingDistinct]
theorem comapIdentityIdentity {y : Fin n → ℝ} (h : y ∈ pts L) : ad L ℂ (comapIdentity y) ^ 3 = -ad L ℂ (comapIdentity y) := by
  have := congrArg ofRealHom.mapMatrix h.1
  rw [map_pow, map_neg] at this
  rw [comapIdentityEqOfRealHom]; exact this
theorem MvPolynomialIsHomogeneousCondition.pts {g g' : Matrix (Fin n) (Fin n) ℝ} (a : MvPolynomialIsHomogeneousCondition L g) (e : g * g' = 1) {y : Fin n → ℝ} (h : y ∈ pts L) : g *ᵥ y ∈ pts L := by
  have e' := mul_eq_one_comm.1 e
  refine ⟨?_, ?_⟩
  · rw [a.singleIdentity_3 e]
    linear_combination (norm := noncomm_ring) g * h.1 * g' + g * ad L ℝ y * e' * ad L ℝ y * g' * g * ad L ℝ y * g' +
      g * ad L ℝ y * ad L ℝ y * e' * ad L ℝ y * g'
  · have := h.2.conjTranspose_mul_mul_same (B := g') (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e'))
    change (g'ᵀ * -(PureShimura.isKillingDistinct L ℝ * PureShimura.L.matrixInProof_21 L y) * g').PosDef at this
    change (-(PureShimura.isKillingDistinct L ℝ * PureShimura.L.matrixInProof_21 L (g *ᵥ y))).PosDef
    convert this using 1
    rw [a.matrixInProof_21 e]
    linear_combination (norm := noncomm_ring) (a.fderivIdentity e).isKillingDistinct e' * g * PureShimura.L.matrixInProof_21 L y * g' - g'ᵀ * PureShimura.isKillingDistinct L ℝ * e' * PureShimura.L.matrixInProof_21 L y * g'

end PureShimura.L
