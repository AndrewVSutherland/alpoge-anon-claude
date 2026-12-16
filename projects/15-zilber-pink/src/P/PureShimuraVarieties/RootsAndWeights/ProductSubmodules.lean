import P.PureShimuraVarieties.ShimuraDatumOperations.Coord
import P.PureShimuraVarieties.HermitianSymmetricDomains.ExpMembership
import P.PureShimuraVarieties.LieLattices.LieTop

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.Top.U
open Matrix Module PureShimura.L NormedSpace
variable {n m k : ℕ} {L : LieLattice n} {L' : LieLattice m} {L'' : LieLattice k}

theorem existsFinrank {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (B : V →ₗ[ℚ] V →ₗ[ℚ] V)
    (a : ∀ x y, B x y = -B y x) (j : ∀ x y z, B x (B y z) - B y (B x z) = B (B x y) z) :
    ∃ (L : LieLattice (finrank ℚ V)) (e : V ≃ₗ[ℚ] MatrixMvPolynomialCondition (finrank ℚ V) ℚ), ∀ x y, e (B x y) = ad L ℚ (e x) *ᵥ e y := by
  let b₀ := finBasis ℚ V
  obtain ⟨⟨d, hd⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun p : Fin (finrank ℚ V) × Fin (finrank ℚ V) × Fin (finrank ℚ V) => b₀.repr (B (b₀ p.1) (b₀ p.2.2)) p.2.1)
  have d0 : (d : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hd)
  choose c hc using h
  let b := b₀.isUnitSMul fun _ => d0.isUnit
  have hb : ∀ i, b i = (d : ℚ) • b₀ i := fun i => b₀.isUnitSMul_apply _ i
  let Φ : V →ₗ[ℚ] FlipCondition (finrank ℚ V) ℚ := (LinearMap.toMatrix b b).toLinearMap ∘ₗ B
  have hvImpl : ∀ x y, Φ x *ᵥ b.equivFun y = b.equivFun (B x y) := fun x y => LinearMap.toMatrix_mulVec_repr b b (B x) y
  have e : ∀ i j, B (b i) (b j) = ∑ k, (c (i, k, j) : ℚ) • b k := fun i j => by
    have : ∀ k, (c (i, k, j) : ℚ) = d * b₀.repr (B (b₀ i) (b₀ j)) k := fun k => (hc (i, k, j)).trans (zsmul_eq_mul _ _)
    simp only [hb, this, map_smul, LinearMap.smul_apply]
    conv_lhs => rw [← b₀.sum_repr (B (b₀ i) (b₀ j))]
    simp only [Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun k _ => by congr 1; ring
  have r : ∀ i j k, (c (i, k, j) : ℚ) = b.repr (B (b i) (b j)) k := fun i j k => by rw [e, b.repr_sum_self]
  have p : ∀ i, (of fun k j => c (i, k, j)).map (Int.cast : ℤ → ℚ) = Φ (b i) := fun i => Matrix.ext fun k j =>
    (r i j k).trans (LinearMap.toMatrix_apply b b (B (b i)) k j).symm
  refine ⟨⟨fun i => of fun k j => c (i, k, j), fun i j k => Int.cast_injective (α := ℚ) ?_, fun i i' => ?_⟩, b.equivFun,
    fun x y => ?_⟩
  · simp only [of_apply, Int.cast_neg, r]
    rw [a]; simp
  · refine Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective ?_
    let F := (Int.castRingHom ℚ).mapMatrix (m := Fin (finrank ℚ V))
    have p' : ∀ i, F (of fun k j => c (i, k, j)) = Φ (b i) := p
    change F _ = F _
    simp only [map_sub, map_mul, map_sum, map_zsmul, p', of_apply, ← Int.cast_smul_eq_zsmul ℚ]
    simp only [← map_smul]
    rw [← map_sum, ← e]
    refine ext_of_mulVec_single fun l => ?_
    obtain ⟨z, hz⟩ := b.equivFun.surjective (Pi.single l 1)
    rw [← hz, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hvImpl, hvImpl, hvImpl, hvImpl, hvImpl, ← map_sub, j]
  · rw [← hvImpl, ad]
    simp only [p, ← map_smul]
    rw [← map_sum, b.sum_equivFun]

theorem weierstrassPIdentity : SubmoduleCondition_11 := fun 𝔤 _ _ _ =>
  ⟨_, existsFinrank (LinearMap.mk₂ ℚ (fun x y : 𝔤 => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul) (fun x y => (lie_skew x y).symm)
    fun x y z => (lie_lie x y z).symm⟩

section
variable (R : Type) [Field R] [CharZero R]
def mvPolynomialInProof_5 {a b : Type} (α : Matrix a b ℚ) : Matrix a b R := α.map (Rat.cast : ℚ → R)
def subIffIdeal (x : MatrixMvPolynomialCondition n ℚ) : MatrixMvPolynomialCondition n R := fun i => x i
variable {R}
theorem mvPolynomialIdentity_15 (α : Matrix (Fin k) (Fin m) ℚ) (β : Matrix (Fin m) (Fin n) ℚ) : mvPolynomialInProof_5 R (α * β) = mvPolynomialInProof_5 R α * mvPolynomialInProof_5 R β :=
  Matrix.map_mul (f := Rat.castHom R)
theorem mvPolynomialEqOne : mvPolynomialInProof_5 R (1 : FlipCondition n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem mvPolynomialEqZero_4 : mvPolynomialInProof_5 R (0 : Matrix (Fin m) (Fin n) ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
theorem mvPolynomialIdentity_51 {ι : Type} [Fintype ι] (f : ι → Matrix (Fin m) (Fin n) ℚ) : mvPolynomialInProof_5 R (∑ i, f i) = ∑ i, mvPolynomialInProof_5 R (f i) :=
  Matrix.ext fun a b => by simp [mvPolynomialInProof_5, Matrix.sum_apply]
theorem mvPolynomialIdentity_22 (α : Matrix (Fin m) (Fin n) ℚ) (x : MatrixMvPolynomialCondition n ℚ) : mvPolynomialInProof_5 R α *ᵥ subIffIdeal R x = subIffIdeal R (α *ᵥ x) :=
  funext fun i => by simp [mvPolynomialInProof_5, subIffIdeal, mulVec, dotProduct]
theorem mvPolynomialIdentity_24 (x : MatrixMvPolynomialCondition n ℚ) : ad L R (subIffIdeal R x) = mvPolynomialInProof_5 R (ad L ℚ x) := Matrix.ext fun i j => by simp [ad, mvPolynomialInProof_5, subIffIdeal, Matrix.sum_apply]
theorem gen {a b c : ℕ} {A : Matrix (Fin a) (Fin n) ℚ} {B : Matrix (Fin n) (Fin b) ℚ} {S : Matrix (Fin n) (Fin c) ℚ}
    {A' : Matrix (Fin a) (Fin m) ℚ} {B' : Matrix (Fin m) (Fin b) ℚ} {S' : Matrix (Fin m) (Fin c) ℚ}
    (h : ∀ x, A * ad L ℚ (S *ᵥ x) * B = A' * ad L' ℚ (S' *ᵥ x) * B') (y : MatrixMvPolynomialCondition c R) :
    mvPolynomialInProof_5 R A * ad L R (mvPolynomialInProof_5 R S *ᵥ y) * mvPolynomialInProof_5 R B = mvPolynomialInProof_5 R A' * ad L' R (mvPolynomialInProof_5 R S' *ᵥ y) * mvPolynomialInProof_5 R B' := by
  induction ((submoduleIff_3 (U := ⊤)).2 fun _ => trivial : y ∈ _) using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, -, rfl⟩ := a
    have := congrArg (mvPolynomialInProof_5 R) (h x)
    simp only [mvPolynomialIdentity_15, ← mvPolynomialIdentity_24, ← mvPolynomialIdentity_22] at this
    exact this
  | zero => simp [valueEqZero]
  | add x z _ _ a b => simp only [mulVec_add, addIdentity_2, Matrix.mul_add, Matrix.add_mul, a, b]
  | smul c x _ a => simp only [mulVec_smul, matrixMapSmulEq, Matrix.mul_smul, Matrix.smul_mul, a]

variable (L L') in
def SubalgebraMatrixCondition_2 {R : Type} [CommRing R] (α : Matrix (Fin m) (Fin n) R) : Prop := ∀ x, α * ad L R x = ad L' R (α *ᵥ x) * α
variable (R) in
theorem SubalgebraMatrixCondition_2.ofRealIdentity_3 {α : Matrix (Fin m) (Fin n) ℚ} (h : SubalgebraMatrixCondition_2 L L' α) : SubalgebraMatrixCondition_2 L L' (mvPolynomialInProof_5 R α) := fun y => by
  simpa only [mvPolynomialEqOne, one_mulVec, Matrix.mul_one, Matrix.one_mul] using
    gen (R := R) (L := L) (L' := L') (A := α) (S := 1) (B := 1) (A' := 1) (S' := α) (B' := α) (fun x => by simpa using h x) y
omit [CharZero R] in
theorem SubalgebraMatrixCondition_2.colIdentity {α : Matrix (Fin m) (Fin n) R} (h : SubalgebraMatrixCondition_2 L L' α) (x y) : α *ᵥ ad L R x *ᵥ y = ad L' R (α *ᵥ x) *ᵥ α *ᵥ y := by
  rw [mulVec_mulVec, h, mulVec_mulVec]
omit [CharZero R] in
theorem SubalgebraMatrixCondition_2.mul {α : Matrix (Fin m) (Fin n) R} {β : Matrix (Fin k) (Fin m) R} (h : SubalgebraMatrixCondition_2 L L' α) (h' : SubalgebraMatrixCondition_2 L' L'' β) :
    SubalgebraMatrixCondition_2 L L'' (β * α) := fun x => by rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h', Matrix.mul_assoc, mulVec_mulVec]

variable (L L') in
structure subringInProof_5 {R : Type} [CommRing R] (ι : Matrix (Fin n) (Fin m) R) (π : Matrix (Fin m) (Fin n) R) : Prop where
  one : π * ι = 1
  inc : ∀ a, ad L R (ι *ᵥ a) = ι * ad L' R a * π
  continuousLinearMapProj : SubalgebraMatrixCondition_2 L L' π
variable (R) in
theorem subringInProof_5.ofRealIdentity_3 {ι : Matrix (Fin n) (Fin m) ℚ} {π} (h : subringInProof_5 L L' ι π) : subringInProof_5 L L' (mvPolynomialInProof_5 R ι) (mvPolynomialInProof_5 R π) :=
  ⟨by rw [← mvPolynomialIdentity_15, h.one, mvPolynomialEqOne], fun y => by
    simpa only [mvPolynomialEqOne, one_mulVec, Matrix.mul_one, Matrix.one_mul] using
      gen (R := R) (L := L) (L' := L') (A := 1) (S := ι) (B := 1) (A' := ι) (S' := 1) (B' := π) (fun x => by simpa using h.inc x) y,
    h.continuousLinearMapProj.ofRealIdentity_3 R⟩
end

namespace subringInProof_5
variable {R : Type} [Field R] {ι : Matrix (Fin n) (Fin m) R} {π : Matrix (Fin m) (Fin n) R} (h : subringInProof_5 L L' ι π)
include h
theorem productSubmodules (a) : π *ᵥ ι *ᵥ a = a := by rw [mulVec_mulVec, h.one, one_mulVec]
theorem varLocalHeight : SubalgebraMatrixCondition_2 L' L ι := fun a => by rw [h.inc, Matrix.mul_assoc, h.one, Matrix.mul_one]
theorem algebraicIndependentElim (x) : ad L R x * ι = ι * ad L' R (π *ᵥ x) := ext_of_mulVec_single fun i => by
  rw [← mulVec_mulVec, mulVecDotProductEq, h.inc, ← mulVec_mulVec, ← mulVec_mulVec, mulVecDotProductEq, mulVec_neg, neg_neg, mulVec_mulVec]
theorem algebraMapMemV : ιᵀ * isKillingDistinct L R = isKillingDistinct L' R * π := by
  have : ∀ u v, u ⬝ᵥ (ιᵀ * isKillingDistinct L R) *ᵥ v = u ⬝ᵥ (isKillingDistinct L' R * π) *ᵥ v := fun u v => by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, traceIdentity, ← mulVec_mulVec, traceIdentity, h.inc, Matrix.mul_assoc,
      h.continuousLinearMapProj, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.one, Matrix.one_mul]
  exact Matrix.ext fun i j => by simpa using this (Pi.single i 1) (Pi.single j 1)
theorem finrankEqSubmodule (x) (s : ℕ) : π * ad L R x ^ s = ad L' R (π *ᵥ x) ^ s * π := by
  induction s with
  | zero => simp
  | succ s a => rw [pow_succ, ← Matrix.mul_assoc, a, Matrix.mul_assoc, h.continuousLinearMapProj, pow_succ, Matrix.mul_assoc]
theorem matrixInProof_17 (x) : ιᵀ * -(isKillingDistinct L R * matrixInProof_21 L x) = -(isKillingDistinct L' R * matrixInProof_21 L' (π *ᵥ x)) * π := by
  rw [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, h.algebraMapMemV, Matrix.mul_assoc, Matrix.mul_assoc, matrixInProof_21, matrixInProof_21, Matrix.mul_add π,
    Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, h.finrankEqSubmodule, Matrix.mul_one, Matrix.one_mul]
end subringInProof_5

theorem subringInProof_5.mvPolynomialEqAeval {ι : Matrix (Fin n) (Fin m) ℝ} {π} (h : subringInProof_5 L L' ι π) {y : MatrixMvPolynomialCondition n ℝ} (a : y ∈ pts L) : π *ᵥ y ∈ pts L' := by
  refine ⟨?_, ?_⟩
  · have := congrArg (· * ι) (h.finrankEqSubmodule y 3)
    simp only [a.1, Matrix.mul_neg, h.continuousLinearMapProj y, Matrix.neg_mul, Matrix.mul_assoc, h.one, Matrix.mul_one] at this
    exact this.symm
  · have := a.2.conjTranspose_mul_mul_same (B := ι) (Function.LeftInverse.injective h.productSubmodules)
    change (ιᵀ * -(isKillingDistinct L ℝ * matrixInProof_21 L y) * ι).PosDef at this
    rwa [h.matrixInProof_17, Matrix.mul_assoc, h.one, Matrix.mul_one] at this
theorem yMemPts_3 {κ : Type} [Fintype κ] {m : κ → ℕ} {L' : ∀ j, LieLattice (m j)} {ι : ∀ j, Matrix (Fin n) (Fin (m j)) ℝ}
    {π : ∀ j, Matrix (Fin (m j)) (Fin n) ℝ} (h : ∀ j, subringInProof_5 L (L' j) (ι j) (π j)) (e : ∑ j, ι j * π j = 1) {y : MatrixMvPolynomialCondition n ℝ}
    (a : ∀ j, π j *ᵥ y ∈ pts (L' j)) : y ∈ pts L := by
  refine ⟨?_, ?_⟩
  · rw [← one_mul (_ ^ 3), ← one_mul (-ad L ℝ y), ← e, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_assoc, (h j).finrankEqSubmodule, (a j).1, Matrix.mul_assoc, Matrix.mul_neg (π j), (h j).continuousLinearMapProj, Matrix.neg_mul]
  · have q : -(isKillingDistinct L ℝ * matrixInProof_21 L y) = ∑ j, (π j)ᴴ * -(isKillingDistinct (L' j) ℝ * matrixInProof_21 (L' j) (π j *ᵥ y)) * π j := by
      rw [← one_mul (-(isKillingDistinct L ℝ * _)), ← transpose_one, ← e, transpose_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [transpose_mul, Matrix.mul_assoc, (h j).matrixInProof_17, Matrix.mul_assoc]; rfl
    change (-(isKillingDistinct L ℝ * matrixInProof_21 L y)).PosDef
    have s := fun j => (a j).2.posSemidef.conjTranspose_mul_mul_same (π j)
    rw [q, posDef_iff_dotProduct_mulVec]
    refine ⟨(posSemidef_sum _ fun j _ => s j).1, fun v v0 => ?_⟩
    obtain ⟨j, hj⟩ : ∃ j, π j *ᵥ v ≠ 0 := not_forall.1 fun z => v0 (by
      rw [← one_mulVec v, ← e, sum_mulVec]
      exact Finset.sum_eq_zero fun j _ => by rw [← mulVec_mulVec, z, mulVec_zero])
    rw [sum_mulVec, dotProduct_sum]
    refine Finset.sum_pos' (fun i _ => (s i).dotProduct_mulVec_nonneg v) ⟨j, Finset.mem_univ j, ?_⟩
    have := (a j).2.dotProduct_mulVec_pos hj
    rwa [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this

theorem hyConnectedComponentInMem {α : Matrix (Fin m) (Fin n) ℝ} (h : ∀ y ∈ pts L, α *ᵥ y ∈ pts L') {J y : MatrixMvPolynomialCondition n ℝ} (b : y ∈ hermitianDomain L J) :
    α *ᵥ y ∈ hermitianDomain L' (α *ᵥ J) :=
  (isPreconnected_connectedComponentIn.image α.mulVec (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn
    ⟨J, mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, b⟩), rfl⟩
    (by rintro _ ⟨u, hu, rfl⟩; exact h u (connectedComponentIn_subset _ _ hu)) ⟨y, b, rfl⟩

open scoped Matrix.Norms.Operator in
theorem expIdentity_16 {φ : Matrix (Fin m) (Fin n) ℝ} {A : FlipCondition n ℝ} {B : FlipCondition m ℝ} (h : φ * A = B * φ) : φ * exp A = exp B * φ := by
  have p : ∀ s : ℕ, φ * A ^ s = B ^ s * φ := fun s => by
    induction s with
    | zero => simp
    | succ s a => rw [pow_succ, ← Matrix.mul_assoc, a, Matrix.mul_assoc, h, pow_succ, Matrix.mul_assoc]
  have a := (exp_series_hasSum_exp' (𝕂 := ℝ) A).map (Matrix.addMonoidHomMulLeft φ) (continuous_const.matrix_mul continuous_id)
  have b := (exp_series_hasSum_exp' (𝕂 := ℝ) B).map (Matrix.addMonoidHomMulRight φ) (continuous_id.matrix_mul continuous_const)
  refine a.unique (b.congr_fun ?_)
  intro s
  simp [p]
theorem SubalgebraMatrixCondition_2.zilberPinkConjectureEqToL (hc : Lie.PtsBijOnCondition) {α : Matrix (Fin m) (Fin n) ℝ} (h : SubalgebraMatrixCondition_2 L L' α) {J y : MatrixMvPolynomialCondition n ℝ} (a : α *ᵥ J ∈ pts L') (b : y ∈ hermitianDomain L J) :
    α *ᵥ y ∈ hermitianDomain L' (α *ᵥ J) := by
  obtain ⟨Y, -, -, rfl⟩ := (hc n L J (connectedComponentIn_nonempty_iff.1 ⟨y, b⟩)).2.2.2.2.2.1 y b
  rw [mulVec_mulVec, expIdentity_16 (h Y), ← mulVec_mulVec]
  exact expMembership _ (mem_connectedComponentIn a)
end PureShimura.Top.U
