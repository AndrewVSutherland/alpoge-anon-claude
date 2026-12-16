import Mathlib
import P.IntegralShimuraModels.MaximalSpecialFiniteness.MatCommute

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.IntegralExpansions
open Matrix

section weightInProof_15
variable {n : ℕ} (L : LieLattice n)

theorem castInProof_92 (R : Type) [CommRing R] (i j : Fin n) :
    (L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R) -
      (L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R) =
      ∑ k, ((L.c i k j : ℤ) : R) • (L.c k).map (Int.cast : ℤ → R) := by
  have h := congrArg (fun M => (Int.castRingHom R).mapMatrix M) (L.jac i j)
  simp only [map_sub, map_mul, map_sum, map_zsmul, RingHom.mapMatrix_apply, Int.coe_castRingHom] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Int.cast_smul_eq_zsmul R]

theorem castInProof_58 (R : Type) [CommRing R] (x : Fin n → R) :
    ad L R x = ∑ i, x i • (L.c i).map (Int.cast : ℤ → R) := rfl

theorem addIdentity_1259 (R : Type) [CommRing R] (x y : Fin n → R) : ad L R (x + y) = ad L R x + ad L R y := by
  simp only [castInProof_58, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem castSmulApplyEq (R : Type) [CommRing R] (c : R) (x : Fin n → R) : ad L R (c • x) = c • ad L R x := by
  simp only [castInProof_58, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem mulIdentity_890 (R : Type) [CommRing R] (x y : Fin n → R) :
    ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x := by
  have e1 : ad L R x * ad L R y - ad L R y * ad L R x =
      ∑ i, ∑ j, (x i * y j) • ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R) -
        (L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R)) := by
    simp only [castInProof_58, Finset.sum_mul_sum, smul_mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
  rw [e1]
  simp only [castInProof_92, Finset.smul_sum, smul_smul]
  rw [castInProof_58]
  have e2 : ∀ k, (ad L R x *ᵥ y) k = ∑ i, ∑ j, x i * y j * ((L.c i k j : ℤ) : R) := by
    intro k
    simp only [Matrix.mulVec, dotProduct, castInProof_58, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [e2, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

theorem valueEqZero_1273 (K : Type) [Field K] [CharZero K] (x : Fin n → K) : ad L K x *ᵥ x = 0 := by
  funext k
  have e : (ad L K x *ᵥ x) k = ∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) := by
    simp only [Matrix.mulVec, dotProduct, castInProof_58, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hS : (∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K)) = -∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := congrArg (fun t : ℤ => (t : K)) (L.alt j i k)
    simp only [Int.cast_neg] at h
    simp only [h]
    ring
  rw [e, Pi.zero_apply]
  have h2 : (2 : K) * ∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) = 0 := by linear_combination hS
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h two_ne_zero
  · exact h

def WeightCarrier (_L : LieLattice n) (K : Type) : Type := Fin n → K

variable (K : Type) [Field K] [CharZero K]

instance WeightCarrier.instAddCommGroupInProof_3 : AddCommGroup (WeightCarrier L K) := inferInstanceAs (AddCommGroup (Fin n → K))
instance WeightCarrier.instModuleInProof : Module K (WeightCarrier L K) := inferInstanceAs (Module K (Fin n → K))
instance WeightCarrier.instFiniteDimensional : FiniteDimensional K (WeightCarrier L K) := inferInstanceAs (FiniteDimensional K (Fin n → K))

def linearEquivRefl : (Fin n → K) ≃ₗ[K] WeightCarrier L K := LinearEquiv.refl K _

theorem addIdentity_826 (a b c : Fin n → K) : ad L K (a + b) *ᵥ c = ad L K a *ᵥ c + ad L K b *ᵥ c := by
  rw [addIdentity_1259, Matrix.add_mulVec]

theorem addIdentity_1031 (a b c : Fin n → K) :
    ad L K a *ᵥ (ad L K b *ᵥ c) = ad L K (ad L K a *ᵥ b) *ᵥ c + ad L K b *ᵥ (ad L K a *ᵥ c) := by
  rw [mulIdentity_890, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  abel

instance WeightCarrier.instLieRingInProof : LieRing (WeightCarrier L K) where
  bracket x y := (linearEquivRefl L K) (ad L K ((linearEquivRefl L K).symm x) *ᵥ (linearEquivRefl L K).symm y)
  add_lie x y z := addIdentity_826 L K x y z
  lie_add x y z := Matrix.mulVec_add (ad L K x) y z
  lie_self x := valueEqZero_1273 L K x
  leibniz_lie x y z := addIdentity_1031 L K x y z

instance WeightCarrier.instLieAlgebraInProof : LieAlgebra K (WeightCarrier L K) where
  lie_smul c x y := Matrix.mulVec_smul (ad L K x) c y

theorem weightEq_3 (x y : WeightCarrier L K) :
    ⁅x, y⁆ = linearEquivRefl L K (ad L K ((linearEquivRefl L K).symm x) *ᵥ (linearEquivRefl L K).symm y) := rfl

end weightInProof_15

section weightInProof_18
variable {n : ℕ} (L : LieLattice n) (K : Type) [Field K] [CharZero K]

theorem killingFormEqMatrix (x y : WeightCarrier L K) :
    killingForm K (WeightCarrier L K) x y =
      Matrix.trace (ad L K ((linearEquivRefl L K).symm x) * ad L K ((linearEquivRefl L K).symm y)) := by
  rw [killingForm_apply_apply]
  have h : LieAlgebra.ad K (WeightCarrier L K) x ∘ₗ LieAlgebra.ad K (WeightCarrier L K) y =
      (linearEquivRefl L K).conj (Matrix.toLin' (ad L K ((linearEquivRefl L K).symm x) * ad L K ((linearEquivRefl L K).symm y))) := by
    refine LinearMap.ext fun v => ?_
    exact (Matrix.mulVec_mulVec ((linearEquivRefl L K).symm v) (ad L K ((linearEquivRefl L K).symm x)) (ad L K ((linearEquivRefl L K).symm y)))
  rw [h, LinearMap.trace_conj', LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin n)),
    LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']

theorem matrixIdentity_882 (x y : Fin n → K) :
    Matrix.trace (ad L K x * ad L K y) = x ⬝ᵥ (isKillingDistinct L K *ᵥ y) := by
  have htrImpl : ∀ i j, ((L.c i).map (Int.cast : ℤ → K) * (L.c j).map (Int.cast : ℤ → K)).trace =
      (((L.c i * L.c j).trace : ℤ) : K) := by
    intro i j
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
  rw [castInProof_58, castInProof_58, Finset.sum_mul_sum, Matrix.trace_sum]
  simp only [smul_mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul, htrImpl, smul_eq_mul, dotProduct, Matrix.mulVec,
    isKillingDistinct, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem killingFormIdentity_4 (x y : WeightCarrier L K) :
    killingForm K (WeightCarrier L K) x y = ((linearEquivRefl L K).symm x) ⬝ᵥ (isKillingDistinct L K *ᵥ (linearEquivRefl L K).symm y) := by
  rw [killingFormEqMatrix]; exact matrixIdentity_882 L K _ _

theorem castRingHomIdentity_36 (R : Type) [CommRing R] : isKillingDistinct L R = (Int.castRingHom R).mapMatrix (isKillingDistinct L ℤ) := by
  ext i j; simp [isKillingDistinct]

theorem detNeZero_37 {J : Fin n → ℝ} (hJImpl : J ∈ pts L) : (isKillingDistinct L ℤ).det ≠ 0 := by
  intro h0
  have hp := hJImpl.2.det_pos
  rw [Matrix.det_neg, Matrix.det_mul, castRingHomIdentity_36, ← RingHom.map_det, h0] at hp
  simp at hp

theorem detNeZero_57 {J : Fin n → ℝ} (hJImpl : J ∈ pts L) : (isKillingDistinct L K).det ≠ 0 := by
  rw [castRingHomIdentity_36, ← RingHom.map_det]
  exact (Int.cast_ne_zero).mpr (detNeZero_37 L hJImpl)

theorem lieAlgebraIsKilling_12 {J : Fin n → ℝ} (hJImpl : J ∈ pts L) : LieAlgebra.IsKilling K (WeightCarrier L K) := by
  have hdetImpl := detNeZero_57 L K hJImpl
  refine ⟨?_⟩
  rw [eq_bot_iff]
  intro x hx
  rw [LieIdeal.mem_killingCompl] at hx
  have h1 : isKillingDistinct L K *ᵥ ((linearEquivRefl L K).symm x) = 0 := by
    funext i
    have := hx (linearEquivRefl L K (Pi.single i 1)) (LieSubmodule.mem_top _)
    rw [killingFormIdentity_4, LinearEquiv.symm_apply_apply, single_dotProduct, one_mul] at this
    exact this
  have h2 := Matrix.eq_zero_of_mulVec_eq_zero hdetImpl h1
  rw [LieSubmodule.mem_bot]
  simpa using h2

end weightInProof_18


section weightInProof_13
open Polynomial

theorem dotProductCommDotProductMulVecEq_2 {m : ℕ} {R : Type} [CommRing R] (M : Matrix (Fin m) (Fin m) R) (a b : Fin m → R) :
    (M *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (Mᵀ *ᵥ b) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

theorem powIdentity_505 {m : ℕ} (P A : Matrix (Fin m) (Fin m) ℝ) (hA : Aᵀ * P = -(P * A)) (k : ℕ) :
    Aᵀ ^ k * P = P * (-A) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, hA, pow_succ', ← mul_assoc, mul_neg]

theorem aevalIdentity_535 {m : ℕ} (P A : Matrix (Fin m) (Fin m) ℝ) (hA : Aᵀ * P = -(P * A)) (q : ℝ[X]) :
    (aeval A q)ᵀ * P = P * aeval (-A) q := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.transpose_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.transpose_smul, Matrix.transpose_pow, smul_mul_assoc, powIdentity_505 P A hA, mul_smul_comm]

theorem aevalEqZero_162 {m : ℕ} (P A : Matrix (Fin m) (Fin m) ℝ) (hP : P.PosDef) (hA : Aᵀ * P = -(P * A))
    (q : ℝ[X]) (x : Fin m → ℝ) (hx : aeval A q *ᵥ (aeval A q *ᵥ x) = 0) : aeval A q *ᵥ x = 0 := by
  have hA' : (-A)ᵀ * P = -(P * -A) := by
    rw [Matrix.transpose_neg, neg_mul, hA, mul_neg]
  have h1 : (aeval A q)ᵀ * P = P * aeval (-A) q := aevalIdentity_535 P A hA q
  have h2 : (aeval (-A) q)ᵀ * P = P * aeval A q := by
    have := aevalIdentity_535 P (-A) hA' q
    rwa [neg_neg] at this
  have hc : aeval A q * aeval (-A) q = aeval (-A) q * aeval A q := by
    have e : aeval (-A) q = aeval A (q.comp (-X)) := by
      rw [aeval_comp, map_neg, aeval_X]
    rw [e, ← map_mul, ← map_mul, mul_comm]
  have key : ∀ w : Fin m → ℝ, w ⬝ᵥ (P *ᵥ w) = 0 → w = 0 := by
    intro w hw
    by_contra hNeInProof
    have := hP.dotProduct_mulVec_pos hNeInProof
    simp only [star_trivial] at this
    linarith
  generalize aeval A q = T at h1 h2 hc hx ⊢
  generalize aeval (-A) q = T' at h1 h2 hc
  generalize hu : T *ᵥ x = u at hx ⊢
  have hvImpl : T' *ᵥ u = 0 := by
    apply key
    have e1 : (T' *ᵥ u) ⬝ᵥ (P *ᵥ (T' *ᵥ u)) = u ⬝ᵥ ((T'ᵀ * P * T') *ᵥ u) := by
      rw [dotProductCommDotProductMulVecEq_2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc]
    rw [e1, h2, mul_assoc, hc, ← mul_assoc, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, dotProduct_zero]
  apply key
  calc u ⬝ᵥ (P *ᵥ u) = (T *ᵥ x) ⬝ᵥ (P *ᵥ u) := by rw [hu]
    _ = x ⬝ᵥ ((Tᵀ * P) *ᵥ u) := by rw [dotProductCommDotProductMulVecEq_2,    Matrix.mulVec_mulVec]
    _ = 0 := by rw [h1, ← Matrix.mulVec_mulVec, hvImpl, Matrix.mulVec_zero, dotProduct_zero]

theorem aevalIdentity_870 {m : ℕ} (K : Type) [Field K] [CharZero K] (A : Matrix (Fin m) (Fin m) ℚ) (p : ℚ[X]) :
    (aeval A p).map (algebraMap ℚ K) = aeval (A.map (algebraMap ℚ K)) (p.map (algebraMap ℚ K)) := by
  rw [aeval_map_algebraMap]
  exact (aeval_algHom_apply ((Algebra.ofId ℚ K).mapMatrix) A p).symm

theorem squarefreeMinpoly_2 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (P : Matrix (Fin m) (Fin m) ℝ) (hP : P.PosDef)
    (hA : (A.map (algebraMap ℚ ℝ))ᵀ * P = -(P * A.map (algebraMap ℚ ℝ))) : Squarefree (minpoly ℚ A) := by
  have hint : IsIntegral ℚ A := Algebra.IsIntegral.isIntegral A
  intro q hq
  obtain ⟨r, hr⟩ := hq
  by_contra hLogBound_46
  have hμ : minpoly ℚ A ≠ 0 := minpoly.ne_zero hint
  have hq0Impl : q ≠ 0 := by rintro rfl; apply hμ; rw [hr]; ring
  have hr0 : r ≠ 0 := by rintro rfl; apply hμ; rw [hr]; ring
  have hT : aeval A (q * r) = 0 := by
    have hTT : aeval A (q * r) * aeval A (q * r) = 0 := by
      rw [← map_mul, show q * r * (q * r) = (q * q * r) * r by ring, ← hr, map_mul, minpoly.aeval, zero_mul]
    have hR : ∀ x : Fin m → ℝ, (aeval A (q * r)).map (algebraMap ℚ ℝ) *ᵥ x = 0 := by
      intro x
      rw [aevalIdentity_870]
      apply aevalEqZero_162 P _ hP hA
      rw [← aevalIdentity_870, Matrix.mulVec_mulVec, ← Matrix.map_mul, hTT, Matrix.map_zero _ (map_zero _),
        Matrix.zero_mulVec]
    have h0 : (aeval A (q * r)).map (algebraMap ℚ ℝ) = 0 := by
      have : Matrix.toLin' ((aeval A (q * r)).map (algebraMap ℚ ℝ)) = 0 := LinearMap.ext fun x => by
        rw [Matrix.toLin'_apply]; exact hR x
      exact Matrix.toLin'.map_eq_zero_iff.mp this
    exact Matrix.map_injective (algebraMap ℚ ℝ).injective (h0.trans (Matrix.map_zero _ (map_zero _)).symm)
  have hd := minpoly.dvd ℚ A hT
  have hle := Polynomial.natDegree_le_of_dvd hd (mul_ne_zero hq0Impl hr0)
  rw [hr, Polynomial.natDegree_mul (mul_ne_zero hq0Impl hq0Impl) hr0, Polynomial.natDegree_mul hq0Impl hq0Impl,
    Polynomial.natDegree_mul hq0Impl hr0] at hle
  apply hLogBound_46
  have hq1Impl : q.natDegree = 0 := by omega
  rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hq0Impl, hq1Impl]
  rfl

theorem endIsSemisimple_5 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (h : Squarefree (minpoly ℚ A)) (K : Type) [Field K]
    [CharZero K] : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' (A.map (algebraMap ℚ K))) := by
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    ((PerfectField.separable_iff_squarefree.mpr h).map (f := algebraMap ℚ K)).squarefree
  rw [aeval_algHom_apply, ← aevalIdentity_870, minpoly.aeval, Matrix.map_zero _ (map_zero _), map_zero]

theorem valueEqZero_884 {m : ℕ} (K : Type) [Field K] (M : Matrix (Fin m) (Fin m) K)
    (hM : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' M)) (k : ℕ) (v : Fin m → K) (hvImpl : (M ^ k) *ᵥ v = 0) :
    M *ᵥ v = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at hvImpl; simp [hvImpl]
  have hmem : v ∈ Module.End.genEigenspace (Matrix.toLinAlgEquiv' M) 0 k := by
    rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, zero_smul, sub_zero, ← map_pow,
      Matrix.toLinAlgEquiv'_apply]
    exact hvImpl
  rw [(Module.End.isFinitelySemisimple_iff_isSemisimple.mpr hM).genEigenspace_eq_eigenspace 0
    (by exact_mod_cast hk), Module.End.mem_eigenspace_iff, zero_smul, Matrix.toLinAlgEquiv'_apply] at hmem
  exact hmem

end weightInProof_13


section weightInProof_12
variable {n : ℕ} (L : LieLattice n) (K : Type) [Field K] [CharZero K]

def algebraMapInProof_91 {ι : Type} (x : ι → ℚ) : ι → K := fun i => algebraMap ℚ K (x i)

theorem valueEqZero_1277 {ι : Type} : algebraMapInProof_91 K (0 : ι → ℚ) = 0 := by funext i; simp [algebraMapInProof_91]

theorem algebraMapIdentity_334 (x : Fin n → ℚ) : ad L K (algebraMapInProof_91 K x) = (ad L ℚ x).map (algebraMap ℚ K) := by
  ext a b
  simp [castInProof_58, algebraMapInProof_91, Matrix.sum_apply, Matrix.map_apply, map_sum, map_mul]

theorem algebraMapIdentity_531 (x y : Fin n → ℚ) :
    ad L K (algebraMapInProof_91 K x) *ᵥ algebraMapInProof_91 K y = algebraMapInProof_91 K (ad L ℚ x *ᵥ y) := by
  rw [algebraMapIdentity_334]; funext i
  simp [algebraMapInProof_91, Matrix.mulVec, dotProduct, map_sum, map_mul]

def matrixInProof_694 (R : Type) [CommRing R] : (Fin n → R) →ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun := ad L R
  map_add' := addIdentity_1259 L R
  map_smul' := castSmulApplyEq L R

theorem sumIdentity_459 {ι : Type} (s : Finset ι) (f : ι → Fin n → K) :
    ad L K (∑ i ∈ s, f i) = ∑ i ∈ s, ad L K (f i) :=
  map_sum (matrixInProof_694 L K) f s

theorem addIdentityMatrixEq_2 (x y : Fin n → K) : ad L K x *ᵥ y = -(ad L K y *ᵥ x) := by
  have h := valueEqZero_1273 L K (x + y)
  rw [addIdentity_1259, Matrix.mulVec_add, Matrix.add_mulVec, Matrix.add_mulVec, valueEqZero_1273, valueEqZero_1273] at h
  linear_combination h

theorem linearIndependentEqAlgebraMap_3 {ι : Type} [Fintype ι] (x : ι → K) : ∃ (d : ℕ) (l : Fin d → K) (v : Fin d → ι → ℚ),
    LinearIndependent ℚ l ∧ x = ∑ k, l k • algebraMapInProof_91 K (v k) := by
  let W := Submodule.span ℚ (Set.range x)
  haveI : FiniteDimensional ℚ W := FiniteDimensional.span_of_finite ℚ (Set.finite_range x)
  let b := Module.finBasis ℚ W
  have hx : ∀ i, x i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  refine ⟨Module.finrank ℚ W, fun k => (b k : K), fun k i => b.repr ⟨x i, hx i⟩ k, ?_, ?_⟩
  · exact b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · funext i
    simp only [Finset.sum_apply, Pi.smul_apply, algebraMapInProof_91, smul_eq_mul]
    have h2 := congrArg Subtype.val (b.sum_repr ⟨x i, hx i⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    refine h2.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [Algebra.smul_def, mul_comm]

theorem valueEqZero_893 {ι : Type} {d : ℕ} (l : Fin d → K) (hl : LinearIndependent ℚ l) (w : Fin d → ι → ℚ)
    (h : ∑ k, l k • algebraMapInProof_91 K (w k) = 0) : ∀ k, w k = 0 := by
  intro k; funext i
  have hi := congrFun h i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, algebraMapInProof_91] at hi
  have := (Fintype.linearIndependent_iff.mp hl) (fun k => w k i) (by
    rw [← hi]; refine Finset.sum_congr rfl fun k _ => ?_; rw [Algebra.smul_def, mul_comm])
  exact this k

theorem linearIndependentGtAlgebraMap_3 {m : ℕ} (b : Fin m → Fin n → ℚ) (hb : LinearIndependent ℚ b) :
    LinearIndependent K (fun j => algebraMapInProof_91 K (b j)) := by
  rw [Fintype.linearIndependent_iff]
  intro μ hμ
  obtain ⟨d, l, v, hl, rfl⟩ := linearIndependentEqAlgebraMap_3 K μ
  have h1 : ∑ k, l k • algebraMapInProof_91 K (∑ j, v k j • b j) = 0 := by
    rw [← hμ]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, algebraMapInProof_91, map_sum, map_mul, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 := valueEqZero_893 K l hl _ h1
  have h3 : ∀ k j, v k j = 0 := fun k => (Fintype.linearIndependent_iff.mp hb) (v k) (h2 k)
  intro j
  simp [algebraMapInProof_91, h3]

variable (𝔱 : Submodule ℚ (Fin n → ℚ))

theorem submoduleSpanInProof_29 (hc : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0)
    (x : Fin n → K) (hx : ∀ b ∈ 𝔱, ad L K x *ᵥ algebraMapInProof_91 K b = 0) :
    x ∈ Submodule.span K (algebraMapInProof_91 K '' (𝔱 : Set (Fin n → ℚ))) := by
  obtain ⟨d, l, v, hl, rfl⟩ := linearIndependentEqAlgebraMap_3 K x
  have hvImpl : ∀ k, v k ∈ 𝔱 := by
    intro k
    rw [hc]
    intro b hb
    have h' : ∑ k, l k • algebraMapInProof_91 K (ad L ℚ (v k) *ᵥ b) = 0 := by
      rw [← hx b hb, sumIdentity_459, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [castSmulApplyEq, Matrix.smul_mulVec, algebraMapIdentity_531]
    exact valueEqZero_893 K l hl (fun k => ad L ℚ (v k) *ᵥ b) h' k
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨v k, hvImpl k, rfl⟩)

def algebraMapInProof_106 (x : Fin n → ℚ) : WeightCarrier L K := linearEquivRefl L K (algebraMapInProof_91 K x)

def submoduleInProof_549 : Submodule K (WeightCarrier L K) := Submodule.span K (algebraMapInProof_106 L K '' (𝔱 : Set (Fin n → ℚ)))

theorem algebraMapIdentity_355 (x y : Fin n → ℚ) : ⁅algebraMapInProof_106 L K x, algebraMapInProof_106 L K y⁆ = algebraMapInProof_106 L K (ad L ℚ x *ᵥ y) :=
  algebraMapIdentity_531 L K x y

theorem valueEqZero_998 : algebraMapInProof_106 L K (0 : Fin n → ℚ) = 0 := by
  show linearEquivRefl L K (algebraMapInProof_91 K 0) = 0
  rw [valueEqZero_1277, map_zero]


theorem valueEqZero_1323 (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) (x y : WeightCarrier L K) (hx : x ∈ submoduleInProof_549 L K 𝔱) (hy : y ∈ submoduleInProof_549 L K 𝔱) :
    ⁅x, y⁆ = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      rw [algebraMapIdentity_355, hab a ha b hb, valueEqZero_998]
    | zero => exact lie_zero _
    | add y z _ _ h1 h2 => rw [lie_add, h1, h2, add_zero]
    | smul c y _ h => rw [lie_smul, h, smul_zero]
  | zero => exact zero_lie _
  | add x z _ _ h1 h2 => rw [add_lie, h1, h2, add_zero]
  | smul c x _ h => rw [smul_lie, h, smul_zero]

def lieSubalgebra_8 (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) : LieSubalgebra K (WeightCarrier L K) :=
  { submoduleInProof_549 L K 𝔱 with
    lie_mem' := fun {x y} hx hy => by rw [valueEqZero_1323 L K 𝔱 hab x y hx hy]; exact (submoduleInProof_549 L K 𝔱).zero_mem }

theorem isLieAbelianLieSubalgebra (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) : IsLieAbelian (lieSubalgebra_8 L K 𝔱 hab) :=
  ⟨fun x y => by
    ext
    rw [LieSubalgebra.coe_bracket]
    exact valueEqZero_1323 L K 𝔱 hab x y x.2 y.2⟩

theorem lieModuleEqAlgebraMap (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) (b : Fin n → ℚ) (hb : algebraMapInProof_106 L K b ∈ lieSubalgebra_8 L K 𝔱 hab) (j : ℕ) (v : WeightCarrier L K) :
    ((LieModule.toEnd K (lieSubalgebra_8 L K 𝔱 hab) (WeightCarrier L K) ⟨algebraMapInProof_106 L K b, hb⟩) ^ j) v =
      linearEquivRefl L K (((ad L ℚ b).map (algebraMap ℚ K)) ^ j *ᵥ (linearEquivRefl L K).symm v) := by
  induction j generalizing v with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    show linearEquivRefl L K (ad L K (algebraMapInProof_91 K b) *ᵥ (((ad L ℚ b).map (algebraMap ℚ K)) ^ j *ᵥ (linearEquivRefl L K).symm v)) = _
    rw [algebraMapIdentity_334, Matrix.mulVec_mulVec, ← pow_succ']

theorem lieSubalgebraIsCartanSubalgebra_2 (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) (hc : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0)
    (hss : ∀ b ∈ 𝔱, Module.End.IsSemisimple (Matrix.toLinAlgEquiv' ((ad L ℚ b).map (algebraMap ℚ K)))) :
    (lieSubalgebra_8 L K 𝔱 hab).IsCartanSubalgebra := by
  have := isLieAbelianLieSubalgebra L K 𝔱 hab
  apply LieAlgebra.is_cartan_of_zeroRootSubalgebra_eq
  refine le_antisymm ?_ (LieAlgebra.le_zeroRootSubalgebra K (WeightCarrier L K) (lieSubalgebra_8 L K 𝔱 hab))
  intro x hx
  rw [LieAlgebra.mem_zeroRootSubalgebra] at hx
  have hcent : ∀ b ∈ 𝔱, ad L K ((linearEquivRefl L K).symm x) *ᵥ algebraMapInProof_91 K b = 0 := by
    intro b hb
    have hBDvdH : algebraMapInProof_106 L K b ∈ lieSubalgebra_8 L K 𝔱 hab := Submodule.subset_span ⟨b, hb, rfl⟩
    obtain ⟨k, hk⟩ := hx ⟨algebraMapInProof_106 L K b, hBDvdH⟩
    rw [lieModuleEqAlgebraMap L K 𝔱 hab b hBDvdH] at hk
    have hk' := (LinearEquiv.map_eq_zero_iff (linearEquivRefl L K)).mp hk
    have h1 := valueEqZero_884 K _ (hss b hb) k _ hk'
    rw [← algebraMapIdentity_334] at h1
    rw [addIdentityMatrixEq_2, h1, neg_zero]
  have hx' := submoduleSpanInProof_29 L K 𝔱 hc _ hcent
  have h2 := Submodule.apply_mem_span_image_of_mem_span (linearEquivRefl L K).toLinearMap hx'
  simp only [LinearEquiv.coe_coe, Set.image_image, LinearEquiv.apply_symm_apply] at h2
  exact h2

end weightInProof_12


section weightInProof_19
variable {n : ℕ} (L : LieLattice n)

theorem singleCast_7 (R : Type) [CommRing R] (i : Fin n) :
    ad L R (Pi.single i 1) = (L.c i).map (Int.cast : ℤ → R) := by
  rw [castInProof_58]
  simp [Pi.single_apply]

theorem mulIdentity_1160 (R : Type) [CommRing R] (x : Fin n → R) :
    (ad L R x)ᵀ * isKillingDistinct L R = -(isKillingDistinct L R * ad L R x) := by
  have hC : ∀ i, ∑ k, (ad L R x) k i • (L.c k).map (Int.cast : ℤ → R) =
      ad L R x * (L.c i).map (Int.cast : ℤ → R) - (L.c i).map (Int.cast : ℤ → R) * ad L R x := by
    intro i
    rw [← singleCast_7 L R i, ← mulIdentity_890, castInProof_58]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_single_one]
    rfl
  have hk : ∀ i j, isKillingDistinct L R i j =
      ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace := by
    intro i j
    simp only [isKillingDistinct, Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, Int.cast_sum,
      Int.cast_mul]
  ext i j
  rw [Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, hk]
  have e1 : ∑ k, (ad L R x) k i * ((L.c k).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace =
      ((ad L R x * (L.c i).map (Int.cast : ℤ → R) - (L.c i).map (Int.cast : ℤ → R) * ad L R x) *
        (L.c j).map (Int.cast : ℤ → R)).trace := by
    rw [← hC i, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have e2 : ∑ k, ((L.c i).map (Int.cast : ℤ → R) * (L.c k).map (Int.cast : ℤ → R)).trace * (ad L R x) k j =
      ((L.c i).map (Int.cast : ℤ → R) * (ad L R x * (L.c j).map (Int.cast : ℤ → R) -
        (L.c j).map (Int.cast : ℤ → R) * ad L R x)).trace := by
    rw [← hC j, Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]
  rw [e1, e2]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
  have hcyc : (ad L R x * ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R))).trace =
      ((L.c i).map (Int.cast : ℤ → R) * ((L.c j).map (Int.cast : ℤ → R) * ad L R x)).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  linear_combination hcyc

theorem powIdentity_440 (J : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hk : Aᵀ * isKillingDistinct L ℝ = -(isKillingDistinct L ℝ * A))
    (hcomm : A * ad L ℝ J = ad L ℝ J * A) :
    Aᵀ * (-(isKillingDistinct L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))) = -((-(isKillingDistinct L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))) * A) := by
  have hc : Commute A (ad L ℝ J) := hcomm
  have hc2Impl : Commute A (1 + (2 : ℝ) • ad L ℝ J ^ 2) :=
    (Commute.one_right A).add_right ((hc.pow_right 2).smul_right 2)
  rw [Matrix.mul_neg, ← Matrix.mul_assoc, hk, Matrix.neg_mul, Matrix.neg_mul, neg_neg, neg_neg, Matrix.mul_assoc,
    Matrix.mul_assoc, hc2Impl.eq]

theorem endIsSemisimple_4 (J : Fin n → ℝ) (hJImpl : J ∈ pts L) (𝔱 : Submodule ℚ (Fin n → ℚ))
    (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0)
    (hJt : J ∈ Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (𝔱 : Set (Fin n → ℚ))))
    (K : Type) [Field K] [CharZero K] (b : Fin n → ℚ) (hb : b ∈ 𝔱) :
    Module.End.IsSemisimple (Matrix.toLinAlgEquiv' ((ad L ℚ b).map (algebraMap ℚ K))) := by
  apply endIsSemisimple_5 _ _ K
  apply squarefreeMinpoly_2 _ _ hJImpl.2
  have hz : ad L ℝ (algebraMapInProof_91 ℝ b) *ᵥ J = 0 := by
    clear hJImpl
    induction hJt using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      have e : (fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) a = algebraMapInProof_91 ℝ a := by funext i; simp [algebraMapInProof_91]
      rw [e, algebraMapIdentity_531, hab b hb a ha, valueEqZero_1277]
    | zero => exact Matrix.mulVec_zero _
    | add x y _ _ h1 h2 => rw [Matrix.mulVec_add, h1, h2, add_zero]
    | smul c x _ h => rw [Matrix.mulVec_smul, h, smul_zero]
  have hcomm : ad L ℝ (algebraMapInProof_91 ℝ b) * ad L ℝ J = ad L ℝ J * ad L ℝ (algebraMapInProof_91 ℝ b) := by
    have := mulIdentity_890 L ℝ (algebraMapInProof_91 ℝ b) J
    rw [hz] at this
    have h0 : ad L ℝ (0 : Fin n → ℝ) = 0 := by simp [castInProof_58]
    rw [h0] at this
    exact (sub_eq_zero.mp this.symm)
  have := powIdentity_440 L J _ (mulIdentity_1160 L ℝ _) hcomm
  rwa [algebraMapIdentity_334] at this

end weightInProof_19


section finrankIdentity_139
open LieModule LieAlgebra Module

variable {K : Type} [Field K] [CharZero K] {pImpl : Type} [LieRing pImpl] [LieAlgebra K pImpl] [LieAlgebra.IsKilling K pImpl]
  [FiniteDimensional K pImpl] (H : LieSubalgebra K pImpl) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H pImpl]

theorem finrankEqWeight :
    finrank K pImpl = ∑ χ : Weight K H pImpl, finrank K ((genWeightSpace pImpl χ : LieSubmodule K H pImpl) : Submodule K pImpl) := by
  classical
  have hint : DirectSum.IsInternal
      (fun χ : Weight K H pImpl => ((genWeightSpace pImpl χ : LieSubmodule K H pImpl) : Submodule K pImpl)) := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace' K H pImpl), ?_⟩
    rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top', LieSubmodule.top_toSubmodule]
  let b := hint.collectedBasis
    (fun χ => Module.finBasis K ((genWeightSpace pImpl χ : LieSubmodule K H pImpl) : Submodule K pImpl))
  rw [Module.finrank_eq_card_basis b, Fintype.card_sigma]
  simp only [Fintype.card_fin]

theorem finrankIdentity_139 [Nontrivial H] :
    finrank K pImpl = finrank K H.toSubmodule + (Finset.univ.filter (fun χ : Weight K H pImpl => χ.IsNonZero)).card := by
  classical
  have h0 : genWeightSpace pImpl (0 : H → K) = H.toLieSubmodule := rootSpace_zero_eq K pImpl H
  haveI : Nontrivial (genWeightSpace pImpl (0 : H → K)) := by
    rw [h0]
    exact (inferInstance : Nontrivial H)
  rw [finrankEqWeight H, Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ (0 : Weight K H pImpl))]
  congr 1
  · show finrank K ((genWeightSpace pImpl (0 : H → K) : LieSubmodule K H pImpl) : Submodule K pImpl) = _
    rw [h0]
    rfl
  · have hs : (Finset.univ \ {(0 : Weight K H pImpl)}) = Finset.univ.filter (fun χ : Weight K H pImpl => χ.IsNonZero) := by
      ext χ
      simp [Weight.isNonZero_iff_ne_zero]
    rw [hs, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun χ hχ => ?_
    have := LieAlgebra.IsKilling.finrank_rootSpace_eq_one χ (Finset.mem_filter.mp hχ).2
    exact this

end finrankIdentity_139


section weightInProof_14
open LieModule LieAlgebra Module LieAlgebra.IsKilling

variable {K : Type} [Field K] [CharZero K] {pImpl : Type} [LieRing pImpl] [LieAlgebra K pImpl] [LieAlgebra.IsKilling K pImpl]
  [FiniteDimensional K pImpl] (H : LieSubalgebra K pImpl) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H pImpl]

def weightInProof_2 : Finset (Weight K H pImpl) :=
  Finset.univ.filter (fun χ => χ.IsNonZero ∧
    Fintype.equivFin (Weight K H pImpl) χ < Fintype.equivFin (Weight K H pImpl) (-χ))

theorem weightCoeNegNe (χ : Weight K H pImpl) (h : χ.IsNonZero) : -χ ≠ χ := by
  intro e
  apply h
  have e2 := congrArg (fun w : Weight K H pImpl => (w : H → K)) e
  simp only [Weight.coe_neg] at e2
  show (χ : H → K) = 0
  funext x
  have hx := congrFun e2 x
  simp only [Pi.neg_apply] at hx
  have h2 : (2 : K) * χ x = 0 := by linear_combination -hx
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 two_ne_zero
  · exact h3

theorem isNonZeroInProof (χ : Weight K H pImpl) (h : χ ∈ weightInProof_2 H) : χ.IsNonZero := by
  simp only [weightInProof_2, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h.1

theorem weightMembership (χ : Weight K H pImpl) (h : χ.IsNonZero) : χ ∈ weightInProof_2 H ∨ -χ ∈ weightInProof_2 H := by
  have hNeInProof := weightCoeNegNe H χ h
  rcases lt_or_gt_of_ne (fun e => hNeInProof ((Fintype.equivFin _).injective e).symm) with hl | hl
  · left
    simp only [weightInProof_2, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h, hl⟩
  · right
    simp only [weightInProof_2, Finset.mem_filter, Finset.mem_univ, true_and, neg_neg]
    exact ⟨h.neg, hl⟩

theorem weightMemFilter (χ : Weight K H pImpl) (h1 : χ ∈ weightInProof_2 H) (h2 : -χ ∈ weightInProof_2 H) : False := by
  simp only [weightInProof_2, Finset.mem_filter, Finset.mem_univ, true_and, neg_neg] at h1 h2
  exact absurd (h1.2.trans h2.2) (lt_irrefl _)

theorem univEqWeight :
    (Finset.univ.filter (fun χ : Weight K H pImpl => χ.IsNonZero)).card = 2 * (weightInProof_2 H).card := by
  classical
  have hu : Finset.univ.filter (fun χ : Weight K H pImpl => χ.IsNonZero) =
      weightInProof_2 H ∪ (weightInProof_2 H).image (fun χ => -χ) := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    constructor
    · intro h
      rcases weightMembership H χ h with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨-χ, h', neg_neg χ⟩
    · rintro (h' | ⟨ψ, hψ, rfl⟩)
      · exact isNonZeroInProof H χ h'
      · exact (isNonZeroInProof H ψ hψ).neg
  have hd : Disjoint (weightInProof_2 H) ((weightInProof_2 H).image (fun χ => -χ)) := by
    rw [Finset.disjoint_left]
    intro χ h1 h2
    obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp h2
    exact weightMemFilter H ψ hψ h1
  rw [hu, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ neg_injective, two_mul]

theorem weightEqFinrank [Nontrivial H] (hn : finrank K pImpl = 3 * finrank K H.toSubmodule) :
    (weightInProof_2 H).card = finrank K H.toSubmodule := by
  have := finrankIdentity_139 H
  rw [univEqWeight] at this
  omega

theorem topLeSubmodule_9 :
    ⊤ ≤ Submodule.span K (Set.range (fun σ : weightInProof_2 H => Weight.toLinear K H pImpl (σ : Weight K H pImpl))) := by
  rw [← LieAlgebra.IsKilling.span_weight_isNonZero_eq_top (K := K) (L := pImpl) (H := H)]
  apply Submodule.span_le.mpr
  rintro _ ⟨χ, hχ, rfl⟩
  rcases weightMembership H χ hχ with h | h
  · exact Submodule.subset_span ⟨⟨χ, h⟩, rfl⟩
  · have e : Weight.toLinear K H pImpl χ = -(Weight.toLinear K H pImpl (-χ)) := by
      ext x; simp
    rw [e]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨-χ, h⟩, rfl⟩)

theorem linearIndependentGtWeight [Nontrivial H] (hn : finrank K pImpl = 3 * finrank K H.toSubmodule) :
    LinearIndependent K (fun σ : weightInProof_2 H => Weight.toLinear K H pImpl (σ : Weight K H pImpl)) := by
  apply linearIndependent_of_top_le_span_of_card_eq_finrank (topLeSubmodule_9 H)
  rw [Fintype.card_coe, weightEqFinrank H hn, Subspace.dual_finrank_eq]
  rfl

theorem hcardCardNe [Nontrivial H] (hn : finrank K pImpl = 3 * finrank K H.toSubmodule) (σ τ : Weight K H pImpl)
    (hσ : σ ∈ weightInProof_2 H) (hτ : τ ∈ weightInProof_2 H) (hNeInProof : σ ≠ τ) (ε : K) (hε : ε = 1 ∨ ε = -1)
    (γ : Weight K H pImpl) : (γ : H → K) ≠ ε • (σ : H → K) + τ := by
  classical
  intro hγ
  have hcard : Fintype.card (weightInProof_2 H) = finrank K (Module.Dual K H) := by
    rw [Fintype.card_coe, weightEqFinrank H hn, Subspace.dual_finrank_eq]
    rfl
  have : Nonempty (weightInProof_2 H) := ⟨⟨σ, hσ⟩⟩
  let b := basisOfLinearIndependentOfCardEqFinrank (linearIndependentGtWeight H hn) hcard
  have hb : ∀ κ, b κ = Weight.toLinear K H pImpl (κ : Weight K H pImpl) := fun κ => by
    simp [b]
  have hστ : (⟨σ, hσ⟩ : weightInProof_2 H) ≠ ⟨τ, hτ⟩ := fun e => hNeInProof (congrArg Subtype.val e)
  have key : ∀ (ρ : weightInProof_2 H) (δ : K), (γ : H → K) = δ • ((ρ : Weight K H pImpl) : H → K) → False := by
    intro ρ δ hρ
    have hrel : δ • b ρ = ε • b ⟨σ, hσ⟩ + b ⟨τ, hτ⟩ := by
      rw [hb, hb, hb]
      ext x
      have := congrFun (hρ.symm.trans hγ) x
      simpa using this
    have h1 := congrArg (fun y => b.repr y ⟨τ, hτ⟩) hrel
    have h2 := congrArg (fun y => b.repr y ⟨σ, hσ⟩) hrel
    simp only [map_add, map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_apply,
      smul_eq_mul] at h1 h2
    by_cases hLe_113 : ρ = ⟨τ, hτ⟩
    · subst hLe_113
      simp only [hστ, Ne.symm hστ, if_true, if_false, mul_zero, mul_one, add_zero] at h2
      rcases hε with rfl | rfl
      · exact one_ne_zero h2.symm
      · exact neg_ne_zero.mpr one_ne_zero h2.symm
    · simp only [hLe_113, hστ, if_true, if_false, mul_zero, zero_add] at h1
      exact one_ne_zero h1.symm
  by_cases hz : γ.IsNonZero
  · rcases weightMembership H γ hz with h | h
    · exact key ⟨γ, h⟩ 1 (by simp)
    · exact key ⟨-γ, h⟩ (-1) (by ext x; simp)
  · have h0 : ε • (σ : H → K) + τ = 0 := by rw [← hγ]; exact not_not.mp hz
    rcases hε with rfl | rfl
    · apply weightMemFilter H σ hσ
      have e : τ = -σ := Weight.ext fun x => by
        have := congrFun h0 x
        simp only [Pi.add_apply, Pi.smul_apply, one_smul, Pi.zero_apply] at this
        simp only [Weight.coe_neg, Pi.neg_apply]
        linear_combination this
      rw [← e]
      exact hτ
    · apply hNeInProof
      exact Weight.ext fun x => by
        have := congrFun h0 x
        simp only [Pi.add_apply, Pi.smul_apply, neg_smul, one_smul, Pi.neg_apply, Pi.zero_apply] at this
        linear_combination -this

theorem corootEqZero [Nontrivial H] (hn : finrank K pImpl = 3 * finrank K H.toSubmodule) (σ τ : Weight K H pImpl)
    (hσ : σ ∈ weightInProof_2 H) (hτ : τ ∈ weightInProof_2 H) (hNeInProof : σ ≠ τ) : τ (coroot σ) = 0 := by
  classical
  have algebraMapInProof_146 : (σ : H → K) ≠ 0 := isNonZeroInProof H σ hσ
  have hNegNeZeroDistinct : (-(σ : H → K)) ≠ 0 := neg_ne_zero.mpr algebraMapInProof_146
  have htop : chainTopCoeff (σ : H → K) τ = 0 := by
    have h1 := chainTopCoeff_add_one (σ : H → K) τ algebraMapInProof_146
    have h2 : genWeightSpace pImpl ((1 : ℕ) • (σ : H → K) + (τ : H → K)) = ⊥ := by
      by_contra hne'
      exact hcardCardNe H hn σ τ hσ hτ hNeInProof 1 (Or.inl rfl) ⟨_, hne'⟩ (by ext x; simp)
    have h3 : Nat.find (eventually_genWeightSpace_smul_add_eq_bot pImpl (σ : H → K) τ algebraMapInProof_146).exists ≤ 1 :=
      Nat.find_le h2
    omega
  have hbot : chainBotCoeff (σ : H → K) τ = 0 := by
    have h1 := chainTopCoeff_add_one (-(σ : H → K)) τ hNegNeZeroDistinct
    have h2 : genWeightSpace pImpl ((1 : ℕ) • (-(σ : H → K)) + (τ : H → K)) = ⊥ := by
      by_contra hne'
      exact hcardCardNe H hn σ τ hσ hτ hNeInProof (-1) (Or.inr rfl) ⟨_, hne'⟩ (by ext x; simp)
    have h3 : Nat.find (eventually_genWeightSpace_smul_add_eq_bot pImpl (-(σ : H → K)) τ hNegNeZeroDistinct).exists ≤ 1 :=
      Nat.find_le h2
    show chainTopCoeff (-(σ : H → K)) τ = 0
    omega
  have hlen := chainTopCoeff_add_chainBotCoeff σ τ
  rw [htop, hbot] at hlen
  rw [apply_coroot_eq_cast', ← hlen, htop]
  simp

end weightInProof_14


section weightInProof_11
open LieModule LieAlgebra Module LieAlgebra.IsKilling

theorem linearIndependentInProof_44 {K pImpl : Type} [Field K] [CharZero K] [LieRing pImpl] [LieAlgebra K pImpl] {r : ℕ}
    (e : Fin r × Fin 3 → pImpl)
    (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = (if σ = i.1 then 1 - ((i.2 : ℕ) : K) else 0) • e i)
    (h0 : ∀ σ, e (σ, 0) ≠ 0) (h2 : ∀ σ, e (σ, 2) ≠ 0) : LinearIndependent K e := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : ∀ (τ : Fin r) (v : Fin r × Fin 3 → K), ⁅e (τ, 1), ∑ i, v i • e i⁆ =
      ∑ i, (v i * (if τ = i.1 then 1 - ((i.2 : ℕ) : K) else 0)) • e i := by
    intro τ v
    rw [lie_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lie_smul, ht, smul_smul]
  have hA : ∀ (τ : Fin r) (v : Fin r × Fin 3 → K), ⁅e (τ, 1), ∑ i, v i • e i⁆ =
      v (τ, 0) • e (τ, 0) - v (τ, 2) • e (τ, 2) := by
    intro τ v
    rw [hsum, Fintype.sum_prod_type, Finset.sum_eq_single τ]
    · simp only [Fin.sum_univ_three, if_true]
      simp
      module
    · intro σ _ hσ
      simp [Ne.symm hσ]
    · simp
  have e1 : ∀ τ, c (τ, 0) • e (τ, 0) - c (τ, 2) • e (τ, 2) = 0 := fun τ => by rw [← hA, hc, lie_zero]
  have e2 : ∀ τ, c (τ, 0) • e (τ, 0) + c (τ, 2) • e (τ, 2) = 0 := by
    intro τ
    have h := hA τ (fun i => c i * (if τ = i.1 then 1 - ((i.2 : ℕ) : K) else 0))
    rw [← hsum, hc, lie_zero, lie_zero] at h
    simp at h
    calc c (τ, 0) • e (τ, 0) + c (τ, 2) • e (τ, 2) =
        c (τ, 0) • e (τ, 0) - (c (τ, 2) * (1 - 2)) • e (τ, 2) := by module
      _ = 0 := h.symm
  have hc0 : ∀ τ, c (τ, 0) = 0 := by
    intro τ
    have h3 : (2 : K) • (c (τ, 0) • e (τ, 0)) = 0 := by
      rw [two_smul]
      calc c (τ, 0) • e (τ, 0) + c (τ, 0) • e (τ, 0) =
          (c (τ, 0) • e (τ, 0) - c (τ, 2) • e (τ, 2)) + (c (τ, 0) • e (τ, 0) + c (τ, 2) • e (τ, 2)) := by abel
        _ = 0 := by rw [e1, e2, add_zero]
    rcases smul_eq_zero.mp h3 with h | h
    · exact absurd h two_ne_zero
    · exact (smul_eq_zero.mp h).resolve_right (h0 τ)
  have hc2Impl : ∀ τ, c (τ, 2) = 0 := by
    intro τ
    have h := e1 τ
    rw [hc0 τ, zero_smul, zero_sub, neg_eq_zero] at h
    exact (smul_eq_zero.mp h).resolve_right (h2 τ)
  have hc1 : ∀ τ, c (τ, 1) = 0 := by
    intro τ
    have h := congrArg (fun y => ⁅y, e (τ, 0)⁆) hc
    simp only [sum_lie, zero_lie, smul_lie] at h
    rw [Fintype.sum_prod_type, Finset.sum_eq_single τ] at h
    · simp only [Fin.sum_univ_three, hc0, hc2Impl, zero_smul, zero_add, add_zero] at h
      rw [ht] at h
      simp at h
      exact h.resolve_right (h0 τ)
    · intro σ _ hσ
      simp only [Fin.sum_univ_three, hc0, hc2Impl, zero_smul, zero_add, add_zero]
      rw [ht]
      simp [hσ]
    · simp
  intro i
  obtain ⟨τ, k⟩ := i
  fin_cases k
  · exact hc0 τ
  · exact hc1 τ
  · exact hc2Impl τ

variable {K : Type} [Field K] [CharZero K] {pImpl : Type} [LieRing pImpl] [LieAlgebra K pImpl] [LieAlgebra.IsKilling K pImpl]
  [FiniteDimensional K pImpl] (H : LieSubalgebra K pImpl) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H pImpl]

theorem subIdentity_230 [Nontrivial H] (hn : finrank K pImpl = 3 * finrank K H.toSubmodule)
    (hab : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) :
    ∃ (e : Module.Basis (Fin (finrank K H.toSubmodule) × Fin 3) K pImpl) (α : Fin (finrank K H.toSubmodule) → H → K),
      (∀ σ, e (σ, 1) ∈ H) ∧
      (∀ σ i, ⁅e (σ, 1), e i⁆ = (if σ = i.1 then 1 - ((i.2 : ℕ) : K) else 0) • e i) ∧
      (∀ σ (h : H), ⁅(h : pImpl), e (σ, 0)⁆ = α σ h • e (σ, 0) ∧ ⁅(h : pImpl), e (σ, 2)⁆ = -(α σ h) • e (σ, 2)) ∧
      (∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) := by
  classical
  have hcard := weightEqFinrank H hn
  let eqv : Fin (finrank K H.toSubmodule) ≃ weightInProof_2 H :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let α : Fin (finrank K H.toSubmodule) → Weight K H pImpl := fun σ => (eqv σ : Weight K H pImpl)
  have hMemLpIdentity : ∀ σ, α σ ∈ weightInProof_2 H := fun σ => (eqv σ).2
  have hInjectiveEqEqv : Function.Injective α := fun a b h => eqv.injective (Subtype.ext h)
  choose hT x0 x2Impl hslImpl hMvPolynomialIdentity_44 hMvPolynomialIdentity_82 using fun σ => exists_isSl2Triple_of_weight_isNonZero (isNonZeroInProof H _ (hMemLpIdentity σ))
  have hx0 : ∀ σ, x0 σ ∈ rootSpace H (α σ) ∧ x0 σ ≠ 0 := fun σ => ⟨hMvPolynomialIdentity_44 σ, (hslImpl σ).e_ne_zero⟩
  have hx2 : ∀ σ, x2Impl σ ∈ rootSpace H (-(α σ)) ∧ x2Impl σ ≠ 0 := fun σ => ⟨hMvPolynomialIdentity_82 σ, (hslImpl σ).f_ne_zero⟩
  let hh : Fin (finrank K H.toSubmodule) → pImpl := fun σ => (2⁻¹ : K) • ((coroot (α σ) : H) : pImpl)
  have logDiscr_6 : ∀ σ, hh σ ∈ H := fun σ => H.smul_mem _ (coroot (α σ)).2
  have pairInProof_27 : ∀ σ τ, (α τ) (coroot (α σ)) = if σ = τ then 2 else 0 := by
    intro σ τ
    split_ifs with h
    · subst h
      exact root_apply_coroot (isNonZeroInProof H _ (hMemLpIdentity σ))
    · exact corootEqZero H hn _ _ (hMemLpIdentity σ) (hMemLpIdentity τ) (fun e => h (hInjectiveEqEqv e))
  have hact : ∀ σ (x : pImpl) (χ : H → K), x ∈ rootSpace H χ → ⁅hh σ, x⁆ = ((2⁻¹ : K) * χ (coroot (α σ))) • x := by
    intro σ x χ hx
    have := lie_eq_smul_of_mem_rootSpace hx (coroot (α σ))
    rw [LieSubalgebra.coe_bracket_of_module] at this
    show ⁅(2⁻¹ : K) • ((coroot (α σ) : H) : pImpl), x⁆ = _
    rw [smul_lie, this, smul_smul]
  let e : Fin (finrank K H.toSubmodule) × Fin 3 → pImpl := fun i => ![x0 i.1, hh i.1, x2Impl i.1] i.2
  have ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = (if σ = i.1 then 1 - ((i.2 : ℕ) : K) else 0) • e i := by
    intro σ i
    obtain ⟨τ, k⟩ := i
    fin_cases k
    · show ⁅hh σ, x0 τ⁆ = _
      rw [hact σ _ _ (hx0 τ).1, pairInProof_27]
      by_cases h : σ = τ <;> simp [h, e]
    · show ⁅hh σ, hh τ⁆ = _
      rw [hab _ (logDiscr_6 σ) _ (logDiscr_6 τ)]
      simp
    · show ⁅hh σ, x2Impl τ⁆ = _
      rw [hact σ _ _ (hx2 τ).1, Pi.neg_apply, pairInProof_27]
      by_cases h : σ = τ
      · simp [h, e]
        norm_num
      · simp [h, e]
  have hli : LinearIndependent K e := linearIndependentInProof_44 e ht (fun σ => (hx0 σ).2) (fun σ => (hx2 σ).2)
  have hc : Fintype.card (Fin (finrank K H.toSubmodule) × Fin 3) = finrank K pImpl := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hn, mul_comm]
  have : Nonempty (Fin (finrank K H.toSubmodule) × Fin 3) := ⟨(⟨0, Module.finrank_pos⟩, 0)⟩
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli hc, fun σ => α σ, ?_, ?_, ?_, ?_⟩
  · intro σ
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact logDiscr_6 σ
  · intro σ i
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact ht σ i
  · intro σ h
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    refine ⟨?_, ?_⟩
    · have := lie_eq_smul_of_mem_rootSpace (hx0 σ).1 h
      rw [LieSubalgebra.coe_bracket_of_module] at this
      exact this
    · have := lie_eq_smul_of_mem_rootSpace (hx2 σ).1 h
      rw [LieSubalgebra.coe_bracket_of_module, Pi.neg_apply] at this
      exact this
  · intro σ
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    show ⁅x0 σ, x2Impl σ⁆ = (2 : K) • hh σ
    rw [(hslImpl σ).lie_e_f, (hslImpl σ).h_eq_coroot (isNonZeroInProof H _ (hMemLpIdentity σ)) (hMvPolynomialIdentity_44 σ) (hMvPolynomialIdentity_82 σ)]
    simp only [hh, smul_smul]
    norm_num

end weightInProof_11


section weightInProof_17
open LieModule LieAlgebra Module

theorem isAlgClosedAlgebraicClosure_3 : IsAlgClosed (algebraicClosure ℚ ℂ) := IsAlgClosure.isAlgClosed ℚ

variable {n : ℕ} (L : LieLattice n) (K : Type) [Field K] [CharZero K]

theorem algebraMapIdentity_460 {ι : Type} (s : Finset ι) (c : ι → ℚ) (v : ι → Fin n → ℚ) :
    algebraMapInProof_91 K (∑ j ∈ s, c j • v j) = ∑ j ∈ s, algebraMap ℚ K (c j) • algebraMapInProof_91 K (v j) := by
  funext i
  simp [algebraMapInProof_91, map_sum, map_mul, Finset.sum_apply]

theorem finrankIdentity_99 (𝔱 : Submodule ℚ (Fin n → ℚ)) (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) :
    finrank K (lieSubalgebra_8 L K 𝔱 hab).toSubmodule = finrank ℚ 𝔱 := by
  let b := Module.finBasis ℚ 𝔱
  have hli : LinearIndependent K (fun j => algebraMapInProof_106 L K (b j : Fin n → ℚ)) := by
    have h1 := linearIndependentGtAlgebraMap_3 K (fun j => (b j : Fin n → ℚ))
      (b.linearIndependent.map' 𝔱.subtype (Submodule.ker_subtype _))
    exact h1.map' (linearEquivRefl L K).toLinearMap (LinearEquiv.ker _)
  have hspanImpl : Submodule.span K (Set.range fun j => algebraMapInProof_106 L K (b j : Fin n → ℚ)) = submoduleInProof_549 L K 𝔱 := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨b j, (b j).2, rfl⟩
    · rw [submoduleInProof_549, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      have hs := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at hs
      have e : algebraMapInProof_106 L K x = ∑ j, algebraMap ℚ K (b.repr ⟨x, hx⟩ j) • algebraMapInProof_106 L K (b j : Fin n → ℚ) := by
        show linearEquivRefl L K (algebraMapInProof_91 K x) = _
        conv_lhs => rw [← hs]
        rw [algebraMapIdentity_460, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul]
        rfl
      rw [e]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  show finrank K (submoduleInProof_549 L K 𝔱) = _
  rw [← hspanImpl, finrank_span_eq_card hli, Fintype.card_fin]

theorem algebraicClosureEqFinrank_2 (D : Dt) (𝔱 : CoeffConstantZeroCondition D.n) (h : One D 𝔱) (hpos : 0 < finrank ℚ 𝔱) :
    ∃ (r : ℕ) (e : Module.Basis (Fin r × Fin 3) (algebraicClosure ℚ ℂ) (WeightCarrier D.L (algebraicClosure ℚ ℂ)))
      (α : Fin r → WeightCarrier D.L (algebraicClosure ℚ ℂ) → algebraicClosure ℚ ℂ), r = finrank ℚ 𝔱 ∧
      (∀ σ, e (σ, 1) ∈ submoduleInProof_549 D.L (algebraicClosure ℚ ℂ) 𝔱) ∧
      (∀ σ i, ⁅e (σ, 1), e i⁆ = (if σ = i.1 then 1 - ((i.2 : ℕ) : algebraicClosure ℚ ℂ) else 0) • e i) ∧
      (∀ σ (x : WeightCarrier D.L (algebraicClosure ℚ ℂ)), x ∈ submoduleInProof_549 D.L (algebraicClosure ℚ ℂ) 𝔱 →
        ⁅x, e (σ, 0)⁆ = α σ x • e (σ, 0) ∧ ⁅x, e (σ, 2)⁆ = -(α σ x) • e (σ, 2)) ∧
      (∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : algebraicClosure ℚ ℂ) • e (σ, 1)) := by
  classical
  have hc : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := h.1.2.1
  have hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a ha => (hc a).mp ha
  have hJt : D.y₀ ∈ Submodule.span ℝ ((fun (x : Fin D.n → ℚ) (i : Fin D.n) => (x i : ℝ)) '' (𝔱 : Set (Fin D.n → ℚ))) :=
    h.1.1.2.2
  have := isAlgClosedAlgebraicClosure_3
  have := lieAlgebraIsKilling_12 D.L (algebraicClosure ℚ ℂ) D.mem
  have := lieSubalgebraIsCartanSubalgebra_2 D.L (algebraicClosure ℚ ℂ) 𝔱 hab hc
    (fun b hb => endIsSemisimple_4 D.L D.y₀ D.mem 𝔱 hab hJt (algebraicClosure ℚ ℂ) b hb)
  have hfH := finrankIdentity_99 D.L (algebraicClosure ℚ ℂ) 𝔱 hab
  have hnt : Nontrivial (lieSubalgebra_8 D.L (algebraicClosure ℚ ℂ) 𝔱 hab) :=
    Module.nontrivial_of_finrank_pos (R := algebraicClosure ℚ ℂ) (by
      show 0 < finrank (algebraicClosure ℚ ℂ) (lieSubalgebra_8 D.L (algebraicClosure ℚ ℂ) 𝔱 hab).toSubmodule
      rw [hfH]; exact hpos)
  have hn3 : D.n = 3 * finrank ℚ 𝔱 := by
    have h3 := h.2.2.2.1
    rw [finrank_top, Module.finrank_fin_fun, top_inf_eq] at h3
    exact h3
  have hn : finrank (algebraicClosure ℚ ℂ) (WeightCarrier D.L (algebraicClosure ℚ ℂ)) =
      3 * finrank (algebraicClosure ℚ ℂ) (lieSubalgebra_8 D.L (algebraicClosure ℚ ℂ) 𝔱 hab).toSubmodule := by
    rw [hfH, ← hn3]
    exact Module.finrank_fin_fun (algebraicClosure ℚ ℂ)
  obtain ⟨e, α, h1, h2, h3, h4⟩ := subIdentity_230 (lieSubalgebra_8 D.L (algebraicClosure ℚ ℂ) 𝔱 hab) hn
    (fun x hx y hy => valueEqZero_1323 D.L (algebraicClosure ℚ ℂ) 𝔱 hab x y hx hy)
  refine ⟨_, e, fun σ x => if hx : x ∈ lieSubalgebra_8 D.L (algebraicClosure ℚ ℂ) 𝔱 hab then α σ ⟨x, hx⟩ else 0,
    hfH, h1, h2, ?_, h4⟩
  intro σ x hx
  have hxH : x ∈ lieSubalgebra_8 D.L (algebraicClosure ℚ ℂ) 𝔱 hab := hx
  simp only [dif_pos hxH]
  exact h3 σ ⟨x, hxH⟩

end weightInProof_17

section weightInProof_10
open Module
variable {K : Type} [Field K] [CharZero K] {pImpl : Type} [LieRing pImpl] [LieAlgebra K pImpl] {r : ℕ}

abbrev weightInProof_5 (K : Type) [Field K] {r : ℕ} (σ : Fin r) (i : Fin r × Fin 3) : K :=
  if σ = i.1 then 1 - ((i.2 : ℕ) : K) else 0

theorem aIdentity_124 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide

theorem weightEq_2 : ((2 : Fin 3) : ℕ) = 2 := rfl

theorem unfoldAbsurdEq_2 {σ : Fin r} {i : Fin r × Fin 3} (h : weightInProof_5 K σ i ≠ 0) : σ = i.1 := by
  unfold weightInProof_5 at h
  split_ifs at h with h'
  · exact h'
  · exact absurd rfl h

theorem subNeZero_13 (a : Fin 3) (ha : a ≠ 1) : (1 : K) - ((a : ℕ) : K) ≠ 0 := by
  rcases aIdentity_124 a with rfl | rfl | rfl
  · simp
  · exact absurd rfl ha
  · rw [weightEq_2]; norm_num

theorem iIdentity_21 (s : Fin r) (i : Fin r × Fin 3) (h : weightInProof_5 K s i = 1) : i = (s, 0) := by
  obtain ⟨t, k⟩ := i
  unfold weightInProof_5 at h
  split_ifs at h with hst
  · subst hst
    rcases aIdentity_124 k with rfl | rfl | rfl
    · rfl
    · simp at h
    · rw [weightEq_2] at h; norm_num at h
  · norm_num at h

theorem iIdentity_27 (s : Fin r) (i : Fin r × Fin 3) (h : weightInProof_5 K s i = -1) : i = (s, 2) := by
  obtain ⟨t, k⟩ := i
  unfold weightInProof_5 at h
  split_ifs at h with hst
  · subst hst
    rcases aIdentity_124 k with rfl | rfl | rfl
    · simp at h; norm_num at h
    · simp at h
    · rfl
  · norm_num at h

theorem reprConvLhsEq (e : Basis (Fin r × Fin 3) K pImpl) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = weightInProof_5 K σ i • e i)
    (v : pImpl) (l : Fin r → K) (hvImpl : ∀ σ, ⁅e (σ, 1), v⁆ = l σ • v) (i : Fin r × Fin 3) (hi : e.repr v i ≠ 0)
    (σ : Fin r) : weightInProof_5 K σ i = l σ := by
  have h1 : ⁅e (σ, 1), v⁆ = ∑ j, (e.repr v j * weightInProof_5 K σ j) • e j := by
    conv_lhs => rw [← e.sum_repr v]
    rw [lie_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lie_smul, ht, smul_smul]
  have h2 := congrArg (fun w => e.repr w i) (hvImpl σ)
  simp only [h1, Basis.repr_sum_self, map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
  have h3 : (weightInProof_5 K σ i - l σ) * e.repr v i = 0 := by linear_combination h2
  rcases mul_eq_zero.mp h3 with h | h
  · linear_combination h
  · exact absurd h hi

theorem reprIdentity_33 (e : Basis (Fin r × Fin 3) K pImpl) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = weightInProof_5 K σ i • e i)
    (hAddSubgroupBound : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1))
    (w : pImpl →ₗ[K] pImpl) (hw : ∀ x y : pImpl, w ⁅x, y⁆ = ⁅x, w y⁆) (s : Fin r) :
    ∀ k, w (e (s, k)) = e.repr (w (e (s, 0))) (s, 0) • e (s, k) := by
  have honeImpl : ∀ (k : Fin 3) (c : K), weightInProof_5 K s (s, k) = c → (∀ i, weightInProof_5 K s i = c → i = (s, k)) →
      w (e (s, k)) = e.repr (w (e (s, k))) (s, k) • e (s, k) := by
    intro k c hc huniq
    have hvImpl : ∀ σ, ⁅e (σ, 1), w (e (s, k))⁆ = weightInProof_5 K σ (s, k) • w (e (s, k)) := by
      intro σ; rw [← hw, ht, map_smul]
    have hz : ∀ i, i ≠ (s, k) → e.repr (w (e (s, k))) i = 0 := by
      intro i hi
      by_contra hNeInProof
      exact hi (huniq i ((reprConvLhsEq e ht _ _ hvImpl i hNeInProof s).trans hc))
    conv_lhs => rw [← e.sum_repr (w (e (s, k)))]
    rw [Finset.sum_eq_single (s, k) (fun i _ hi => by rw [hz i hi, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h)]
  have h0 := honeImpl 0 1 (by simp [weightInProof_5]) (fun i hi => iIdentity_21 s i hi)
  have h2 := honeImpl 2 (-1) (by simp only [weightInProof_5]; rw [weightEq_2]; norm_num)
    (fun i hi => iIdentity_27 s i hi)
  set a := e.repr (w (e (s, 0))) (s, 0)
  set b := e.repr (w (e (s, 2))) (s, 2)
  have hNeInProof : e (s, 1) ≠ 0 := e.ne_zero _
  have hb : w (e (s, 1)) = b • e (s, 1) := by
    have h5 := hw (e (s, 0)) (e (s, 2))
    rw [hAddSubgroupBound, h2, lie_smul, hAddSubgroupBound, map_smul, smul_comm b (2 : K)] at h5
    exact smul_right_injective pImpl (two_ne_zero) h5
  have hab : a = b := by
    have h1 := hw (e (s, 2)) (e (s, 0))
    have hl : ⁅e (s, 2), e (s, 0)⁆ = -((2 : K) • e (s, 1)) := by rw [← lie_skew, hAddSubgroupBound]
    rw [hl, h0, lie_smul, hl, map_neg, map_smul, hb, smul_neg, smul_smul, smul_smul, neg_inj] at h1
    have h6Impl := smul_left_injective K hNeInProof h1
    linear_combination (-(1 : K) / 2) * h6Impl
  intro k
  rcases aIdentity_124 k with rfl | rfl | rfl
  · exact h0
  · rw [hb, hab]
  · rw [h2, hab]

theorem existsLieSkew (e : Basis (Fin r × Fin 3) K pImpl) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = weightInProof_5 K σ i • e i)
    (hAddSubgroupBound : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) (s : Fin r) (a b : Fin 3) :
    ∃ (c : K) (m : Fin 3), ⁅e (s, a), e (s, b)⁆ = c • e (s, m) := by
  rcases aIdentity_124 a with rfl | rfl | rfl <;> rcases aIdentity_124 b with rfl | rfl | rfl
  · exact ⟨0, 0, by simp⟩
  · exact ⟨-1, 0, by rw [← lie_skew, ht]; simp [weightInProof_5]⟩
  · exact ⟨2, 1, hAddSubgroupBound s⟩
  · exact ⟨1, 0, by rw [ht]; simp [weightInProof_5]⟩
  · exact ⟨0, 1, by simp⟩
  · exact ⟨-1, 2, by rw [ht]; simp only [weightInProof_5]; rw [weightEq_2]; norm_num⟩
  · exact ⟨-2, 1, by rw [← lie_skew, hAddSubgroupBound, neg_smul]⟩
  · exact ⟨1, 2, by rw [← lie_skew, ht]; simp only [weightInProof_5]; rw [weightEq_2]; norm_num⟩
  · exact ⟨0, 2, by simp⟩

theorem valueEqZero_1366 (e : Basis (Fin r × Fin 3) K pImpl) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = weightInProof_5 K σ i • e i)
    (s t : Fin r) (hst : s ≠ t) (a b : Fin 3) : ⁅e (s, a), e (t, b)⁆ = 0 := by
  by_cases ha : a = 1
  · subst ha; rw [ht]; simp [weightInProof_5, hst]
  by_cases hb : b = 1
  · subst hb; rw [← lie_skew, ht]; simp [weightInProof_5, Ne.symm hst]
  have hvImpl : ∀ σ, ⁅e (σ, 1), ⁅e (s, a), e (t, b)⁆⁆ =
      (weightInProof_5 K σ (s, a) + weightInProof_5 K σ (t, b)) • ⁅e (s, a), e (t, b)⁆ := by
    intro σ
    rw [leibniz_lie, ht, ht, smul_lie, lie_smul, add_smul]
  apply e.repr.injective
  ext i
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_contra hi
  have j := reprConvLhsEq e ht _ _ hvImpl i hi
  have h1 : weightInProof_5 K s i ≠ 0 := by
    rw [j s]; simp only [weightInProof_5, if_neg hst, add_zero]; exact subNeZero_13 a ha
  have h2 : weightInProof_5 K t i ≠ 0 := by
    rw [j t]; simp only [weightInProof_5, if_neg (Ne.symm hst), zero_add]; exact subNeZero_13 b hb
  exact hst ((unfoldAbsurdEq_2 h1).trans (unfoldAbsurdEq_2 h2).symm)

def constrInProof (e : Basis (Fin r × Fin 3) K pImpl) (s : Fin r) : pImpl →ₗ[K] pImpl :=
  e.constr K (fun i => if i.1 = s then e i else 0)

theorem constrIdentity (e : Basis (Fin r × Fin 3) K pImpl) (s : Fin r) (i : Fin r × Fin 3) :
    constrInProof e s (e i) = if i.1 = s then e i else 0 := by
  rw [constrInProof, Basis.constr_basis]

theorem constrIdentity_2 (e : Basis (Fin r × Fin 3) K pImpl) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = weightInProof_5 K σ i • e i)
    (hAddSubgroupBound : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) (s : Fin r) (x y : pImpl) :
    constrInProof e s ⁅x, y⁆ = ⁅x, constrInProof e s y⁆ := by
  have hb : ∀ i j, constrInProof e s ⁅e i, e j⁆ = ⁅e i, constrInProof e s (e j)⁆ := by
    rintro ⟨t, a⟩ ⟨t', b⟩
    rw [constrIdentity]
    by_cases httImpl : t = t'
    · subst httImpl
      obtain ⟨c, m, hcmImpl⟩ := existsLieSkew e ht hAddSubgroupBound t a b
      rw [hcmImpl, map_smul, constrIdentity]
      by_cases htsImpl : t = s
      · subst htsImpl; simp [hcmImpl]
      · simp [htsImpl]
    · rw [valueEqZero_1366 e ht t t' httImpl a b, map_zero]
      split_ifs <;> simp [valueEqZero_1366 e ht t t' httImpl a b]
  rw [← e.sum_repr x, ← e.sum_repr y]
  simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul, hb]

end weightInProof_10

section weightInProof_20
open Module
variable {n : ℕ} (L : LieLattice n) (K : Type) [Field K] [CharZero K]

theorem castMatrixGt_2 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : Fin n → R) :
    (ad L R x).map f = ad L S (fun i => f (x i)) := by
  ext a b
  simp [castInProof_58, Matrix.sum_apply, Matrix.map_apply, map_sum, map_mul]

def submoduleMatrix_182 : Submodule ℚ (Matrix (Fin n) (Fin n) ℚ) where
  carrier := {W | ∀ i, W * (L.c i).map (Int.cast : ℤ → ℚ) = (L.c i).map (Int.cast : ℤ → ℚ) * W}
  add_mem' {a b} ha hb i := by
    simp only [Set.mem_setOf_eq] at ha hb
    rw [add_mul, mul_add, ha i, hb i]
  zero_mem' i := by simp
  smul_mem' c W hW i := by
    simp only [Set.mem_setOf_eq] at hW
    rw [smul_mul_assoc, mul_smul_comm, hW i]

theorem iffSubmoduleMatrixCast (W : Matrix (Fin n) (Fin n) ℚ) :
    W ∈ submoduleMatrix_182 L ↔ ∀ i, W * (L.c i).map (Int.cast : ℤ → ℚ) = (L.c i).map (Int.cast : ℤ → ℚ) * W := Iff.rfl

theorem mulIdentity_1502 {R : Type} [CommRing R] (P : Matrix (Fin n) (Fin n) R)
    (hP : ∀ i, P * (L.c i).map (Int.cast : ℤ → R) = (L.c i).map (Int.cast : ℤ → R) * P) (x : Fin n → R) :
    P * ad L R x = ad L R x * P := by
  rw [castInProof_58, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, hP i]

theorem castAlgebraMap (i : Fin n) :
    (L.c i).map (Int.cast : ℤ → K) = ((L.c i).map (Int.cast : ℤ → ℚ)).map (algebraMap ℚ K) := by
  ext a b; simp

theorem algebraMapCast (W : Matrix (Fin n) (Fin n) ℚ) (hW : W ∈ submoduleMatrix_182 L) (i : Fin n) :
    W.map (algebraMap ℚ K) * (L.c i).map (Int.cast : ℤ → K) =
      (L.c i).map (Int.cast : ℤ → K) * W.map (algebraMap ℚ K) := by
  rw [castAlgebraMap L K, ← Matrix.map_mul, ← Matrix.map_mul, (iffSubmoduleMatrixCast L W).mp hW i]

def toLinearMapMulVecLin (P : Matrix (Fin n) (Fin n) K) : WeightCarrier L K →ₗ[K] WeightCarrier L K :=
  (linearEquivRefl L K).toLinearMap ∘ₗ P.mulVecLin ∘ₗ (linearEquivRefl L K).symm.toLinearMap

theorem weightEq (P : Matrix (Fin n) (Fin n) K) (v : WeightCarrier L K) :
    toLinearMapMulVecLin L K P v = linearEquivRefl L K (P *ᵥ (linearEquivRefl L K).symm v) := rfl

theorem matrixSmulMulVecEq (c : K) (P : Matrix (Fin n) (Fin n) K) (v : WeightCarrier L K) :
    toLinearMapMulVecLin L K (c • P) v = c • toLinearMapMulVecLin L K P v := by
  rw [weightEq, weightEq, Matrix.smul_mulVec, map_smul]

def matrixInProof_757 (v : WeightCarrier L K) : Matrix (Fin n) (Fin n) K →ₗ[K] WeightCarrier L K where
  toFun P := toLinearMapMulVecLin L K P v
  map_add' P Q := by rw [weightEq, weightEq, weightEq, Matrix.add_mulVec, map_add]
  map_smul' c P := by rw [matrixSmulMulVecEq, RingHom.id_apply]

theorem linearEquivSymmApplyApplyEq (P : Matrix (Fin n) (Fin n) K)
    (hP : ∀ i, P * (L.c i).map (Int.cast : ℤ → K) = (L.c i).map (Int.cast : ℤ → K) * P) (x y : WeightCarrier L K) :
    toLinearMapMulVecLin L K P ⁅x, y⁆ = ⁅x, toLinearMapMulVecLin L K P y⁆ := by
  rw [weightEq, weightEq, weightEq_3, weightEq_3, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mulIdentity_1502 L P hP]

theorem existsMatrixCast_3 (f : WeightCarrier L K →ₗ[K] WeightCarrier L K) (hf : ∀ x y : WeightCarrier L K, f ⁅x, y⁆ = ⁅x, f y⁆) :
    ∃ P : Matrix (Fin n) (Fin n) K, toLinearMapMulVecLin L K P = f ∧
      ∀ i, P * (L.c i).map (Int.cast : ℤ → K) = (L.c i).map (Int.cast : ℤ → K) * P := by
  refine ⟨LinearMap.toMatrix' ((linearEquivRefl L K).symm.toLinearMap ∘ₗ f ∘ₗ (linearEquivRefl L K).toLinearMap), ?_, ?_⟩
  · apply LinearMap.ext; intro v
    rw [weightEq, LinearMap.toMatrix'_mulVec]
    rfl
  · intro i
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro y
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    have h := hf (linearEquivRefl L K (Pi.single i 1)) (linearEquivRefl L K y)
    simp only [weightEq_3, LinearEquiv.symm_apply_apply, singleCast_7] at h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [h, LinearEquiv.symm_apply_apply]

theorem matrixEqAlgebraMap_5 (P : Matrix (Fin n) (Fin n) K)
    (hP : ∀ i, P * (L.c i).map (Int.cast : ℤ → K) = (L.c i).map (Int.cast : ℤ → K) * P) :
    ∃ (d : ℕ) (l : Fin d → K) (V : Fin d → Matrix (Fin n) (Fin n) ℚ), (∀ k, V k ∈ submoduleMatrix_182 L) ∧
      P = ∑ k, l k • (V k).map (algebraMap ℚ K) := by
  obtain ⟨d, l, v, hl, hvImpl⟩ := linearIndependentEqAlgebraMap_3 K (fun p : Fin n × Fin n => P p.1 p.2)
  let V : Fin d → Matrix (Fin n) (Fin n) ℚ := fun k => Matrix.of fun a b => v k (a, b)
  have hIntermediateFieldIdentity : P = ∑ k, l k • (V k).map (algebraMap ℚ K) := by
    ext a b
    have h1 := congrFun hvImpl (a, b)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, algebraMapInProof_91] at h1
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul, V]
    exact h1
  refine ⟨d, l, V, fun k => ?_, hIntermediateFieldIdentity⟩
  rw [iffSubmoduleMatrixCast]
  intro i
  have hC := castAlgebraMap L K i
  set C := (L.c i).map (Int.cast : ℤ → ℚ)
  have hsum : ∑ k, l k • (V k * C - C * V k).map (algebraMap ℚ K) = 0 := by
    have e1 : ∀ k, (V k * C - C * V k).map (algebraMap ℚ K) = (V k).map (algebraMap ℚ K) * C.map (algebraMap ℚ K) -
        C.map (algebraMap ℚ K) * (V k).map (algebraMap ℚ K) := fun k => by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul]
    have e2 : ∑ k, l k • (V k * C - C * V k).map (algebraMap ℚ K) = P * C.map (algebraMap ℚ K) - C.map (algebraMap ℚ K) * P := by
      rw [hIntermediateFieldIdentity, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [e1, smul_sub, smul_mul_assoc, mul_smul_comm]
    rw [e2, ← hC, hP i, sub_self]
  have hw := valueEqZero_893 K l hl (fun k (p : Fin n × Fin n) => (V k * C - C * V k) p.1 p.2) (by
    funext p
    have h2 := congrArg (fun M : Matrix (Fin n) (Fin n) K => M p.1 p.2) hsum
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.zero_apply, smul_eq_mul] at h2
    simp only [Finset.sum_apply, Pi.smul_apply, algebraMapInProof_91, Pi.zero_apply, smul_eq_mul]
    exact h2) k
  exact sub_eq_zero.mp (Matrix.ext fun a b => congrFun hw (a, b))

theorem existsMatrixCast_2 (W : Matrix (Fin n) (Fin n) ℚ) :
    ∃ (N : ℕ) (ω : Matrix (Fin n) (Fin n) ℤ), 0 < N ∧ ω.map (Int.cast : ℤ → ℚ) = (N : ℚ) • W := by
  classical
  refine ⟨∏ i, ∏ j, (W i j).den, Matrix.of fun i j => (W i j).num * (((∏ i, ∏ j, (W i j).den) / (W i j).den : ℕ) : ℤ),
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (W i j).den_pos, ?_⟩
  ext i j
  have hd : (W i j).den ∣ ∏ i, ∏ j, (W i j).den :=
    (Finset.dvd_prod_of_mem (fun j => (W i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, (W i j).den) (Finset.mem_univ i))
  obtain ⟨k, hk⟩ := hd
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hk, Nat.mul_div_cancel_left _ (W i j).den_pos]
  push_cast
  have h1 := Rat.mul_den_eq_num (W i j)
  linear_combination (-(k : ℚ)) * h1

variable {L K}
variable {r : ℕ} (e : Basis (Fin r × Fin 3) K (WeightCarrier L K))

def matrixInProof_846 (s : Fin r) : Matrix (Fin n) (Fin n) ℚ →ₗ[ℚ] K where
  toFun W := e.repr (toLinearMapMulVecLin L K (W.map (algebraMap ℚ K)) (e (s, 0))) (s, 0)
  map_add' W W' := by
    rw [Matrix.map_add _ (map_add _), weightEq, weightEq, weightEq, Matrix.add_mulVec, map_add, map_add,
      Finsupp.add_apply]
  map_smul' c W := by
    have h : (c • W).map (algebraMap ℚ K) = (algebraMap ℚ K c) • W.map (algebraMap ℚ K) := by
      ext a b; simp [Matrix.smul_apply, map_mul]
    rw [h, matrixSmulMulVecEq, map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, Algebra.smul_def]

theorem matrixEqRepr_3 (s : Fin r) (W : Matrix (Fin n) (Fin n) ℚ) :
    matrixInProof_846 e s W = e.repr (toLinearMapMulVecLin L K (W.map (algebraMap ℚ K)) (e (s, 0))) (s, 0) := rfl

theorem matrixDistinct_12 (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = weightInProof_5 K σ i • e i)
    (hAddSubgroupBound : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) (s t : Fin r) (hst : s ≠ t) :
    ∃ W ∈ submoduleMatrix_182 L, matrixInProof_846 e s W ≠ matrixInProof_846 e t W := by
  obtain ⟨P, hPf, hPc⟩ := existsMatrixCast_3 L K (constrInProof e s) (constrIdentity_2 e ht hAddSubgroupBound s)
  obtain ⟨d, l, V, hV, hIntermediateFieldIdentity⟩ := matrixEqAlgebraMap_5 L K P hPc
  by_contra hallImpl
  push Not at hallImpl
  have key : ∀ u : Fin r, constrInProof e s (e (u, 0)) = (∑ k, l k * matrixInProof_846 e u (V k)) • e (u, 0) := by
    intro u
    rw [← hPf, hIntermediateFieldIdentity]
    have h1 := map_sum (matrixInProof_757 L K (e (u, 0))) (fun k => l k • (V k).map (algebraMap ℚ K)) Finset.univ
    simp only [matrixInProof_757, LinearMap.coe_mk, AddHom.coe_mk] at h1
    rw [h1, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [matrixSmulMulVecEq, reprIdentity_33 e ht hAddSubgroupBound _ (linearEquivSymmApplyApplyEq L K _ (algebraMapCast L K _ (hV k))) u 0,
      smul_smul]
    rfl
  have hs := key s
  have httImpl := key t
  rw [constrIdentity, if_pos rfl] at hs
  rw [constrIdentity, if_neg (Ne.symm hst)] at httImpl
  have c1 := congrArg (fun v => e.repr v (s, 0)) hs
  simp only [Basis.repr_self, map_smul, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at c1
  have c2 : (∑ k, l k * matrixInProof_846 e t (V k)) = 0 := by
    rcases smul_eq_zero.mp httImpl.symm with h | h
    · exact h
    · exact absurd h (e.ne_zero _)
  have c3Impl : (∑ k, l k * matrixInProof_846 e s (V k)) = ∑ k, l k * matrixInProof_846 e t (V k) :=
    Finset.sum_congr rfl fun k _ => by rw [hallImpl (V k) (hV k)]
  rw [c3Impl, c2] at c1
  exact one_ne_zero c1

theorem matrixDistinct_13 (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = weightInProof_5 K σ i • e i)
    (hAddSubgroupBound : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) :
    ∃ W ∈ submoduleMatrix_182 L, ∀ s t : Fin r, s ≠ t → matrixInProof_846 e s W ≠ matrixInProof_846 e t W := by
  classical
  let p : {q : Fin r × Fin r // q.1 ≠ q.2} → Submodule ℚ (submoduleMatrix_182 L) := fun q =>
    LinearMap.ker ((matrixInProof_846 e q.1.1 - matrixInProof_846 e q.1.2).comp (submoduleMatrix_182 L).subtype)
  have hp : ∀ q, p q ≠ ⊤ := by
    intro q hq
    obtain ⟨W, hW, hNeInProof⟩ := matrixDistinct_12 e ht hAddSubgroupBound q.1.1 q.1.2 q.2
    have h1 : (⟨W, hW⟩ : submoduleMatrix_182 L) ∈ p q := by rw [hq]; exact Submodule.mem_top
    simp only [p, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sub_apply,
      sub_eq_zero] at h1
    exact hNeInProof h1
  obtain ⟨W, hW⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  refine ⟨W.1, W.2, fun s t hst h => hW ⟨(s, t), hst⟩ ?_⟩
  simp only [p, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sub_apply, sub_eq_zero]
  exact h

theorem existsMatrixInjective (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = weightInProof_5 K σ i • e i)
    (hAddSubgroupBound : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) :
    ∃ (ω : Matrix (Fin n) (Fin n) ℤ) (a : Fin r → K), Function.Injective a ∧
      (∀ x, ω * ad L ℤ x = ad L ℤ x * ω) ∧
      ∀ i, toLinearMapMulVecLin L K (ω.map (Int.cast : ℤ → K)) (e i) = a i.1 • e i := by
  obtain ⟨W, hW, hd⟩ := matrixDistinct_13 e ht hAddSubgroupBound
  obtain ⟨N, ω, hN, hω⟩ := existsMatrixCast_2 W
  have extInProof_15 : (N : K) ≠ 0 := by exact_mod_cast hN.ne'
  have hAlgebraMapIdentity_66 : ω.map (Int.cast : ℤ → K) = (N : K) • W.map (algebraMap ℚ K) := by
    have h1 : ω.map (Int.cast : ℤ → K) = (ω.map (Int.cast : ℤ → ℚ)).map (algebraMap ℚ K) := by
      ext a b; simp
    rw [h1, hω]
    ext a b; simp [Matrix.smul_apply, map_mul]
  have hm : ∀ A B : Matrix (Fin n) (Fin n) ℤ, (A * B).map (Int.cast : ℤ → ℚ) = A.map Int.cast * B.map Int.cast :=
    fun A B => by simpa using Matrix.map_mul (f := Int.castRingHom ℚ) (L := A) (M := B)
  refine ⟨ω, fun s => (N : K) * matrixInProof_846 e s W, ?_, ?_, ?_⟩
  · intro s t h
    by_contra hst
    exact hd s t hst (mul_left_cancel₀ extInProof_15 h)
  · intro x
    have hcWImpl := mulIdentity_1502 L W ((iffSubmoduleMatrixCast L W).mp hW) (fun i => ((x i : ℤ) : ℚ))
    have hCast : (ad L ℤ x).map (Int.cast : ℤ → ℚ) = ad L ℚ (fun i => ((x i : ℤ) : ℚ)) := by
      simpa using castMatrixGt_2 L (Int.castRingHom ℚ) x
    refine Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective ?_
    show (ω * ad L ℤ x).map (Int.cast : ℤ → ℚ) = (ad L ℤ x * ω).map (Int.cast : ℤ → ℚ)
    rw [hm, hm, hω, hCast, smul_mul_assoc, mul_smul_comm, hcWImpl]
  · rintro ⟨s, k⟩
    have hs := reprIdentity_33 e ht hAddSubgroupBound (toLinearMapMulVecLin L K (W.map (algebraMap ℚ K)))
      (linearEquivSymmApplyApplyEq L K _ (algebraMapCast L K W hW)) s k
    rw [hAlgebraMapIdentity_66, matrixSmulMulVecEq, hs, smul_smul]
    rfl

end weightInProof_20

section weightInProof_16
variable {F K : Type} [Field F] [Field K] [Algebra F K]

def algebraMapInProof_82 {ι : Type} (x : ι → F) : ι → K := fun i => algebraMap F K (x i)

theorem linearIndependentEqAlgebraMap_2 {ι : Type} [Fintype ι] (x : ι → K) : ∃ (d : ℕ) (l : Fin d → K) (v : Fin d → ι → F),
    LinearIndependent F l ∧ x = ∑ k, l k • algebraMapInProof_82 (K := K) (v k) := by
  let W := Submodule.span F (Set.range x)
  haveI : FiniteDimensional F W := FiniteDimensional.span_of_finite F (Set.finite_range x)
  let b := Module.finBasis F W
  have hx : ∀ i, x i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  refine ⟨Module.finrank F W, fun k => (b k : K), fun k i => b.repr ⟨x i, hx i⟩ k, ?_, ?_⟩
  · exact b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · funext i
    simp only [Finset.sum_apply, Pi.smul_apply, algebraMapInProof_82, smul_eq_mul]
    have h2 := congrArg Subtype.val (b.sum_repr ⟨x i, hx i⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    refine h2.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [Algebra.smul_def, mul_comm]

theorem sumApplySmulApply_2 {ι : Type} {d : ℕ} (l : Fin d → K) (hl : LinearIndependent F l) (w : Fin d → ι → F)
    (h : ∑ k, l k • algebraMapInProof_82 (K := K) (w k) = 0) : ∀ k, w k = 0 := by
  intro k; funext i
  have hi := congrFun h i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, algebraMapInProof_82] at hi
  have := (Fintype.linearIndependent_iff.mp hl) (fun k => w k i) (by
    rw [← hi]; refine Finset.sum_congr rfl fun k _ => ?_; rw [Algebra.smul_def, mul_comm])
  exact this k

theorem linearIndependentGtAlgebraMap_4 {ι' m : Type} [Fintype ι'] [Fintype m] (b : ι' → m → F) (hb : LinearIndependent F b) :
    LinearIndependent K (fun j => algebraMapInProof_82 (K := K) (b j)) := by
  rw [Fintype.linearIndependent_iff]
  intro μ hμ
  obtain ⟨d, l, v, hl, rfl⟩ := linearIndependentEqAlgebraMap_2 (F := F) μ
  have h1 : ∑ k, l k • algebraMapInProof_82 (K := K) (∑ j, v k j • b j) = 0 := by
    rw [← hμ]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, algebraMapInProof_82, map_sum, map_mul, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 := sumApplySmulApply_2 l hl _ h1
  have h3 : ∀ k j, v k j = 0 := fun k => (Fintype.linearIndependent_iff.mp hb) (v k) (h2 k)
  intro j
  simp [algebraMapInProof_82, h3]

theorem algebraMapInProof_107 {m : Type} [Fintype m] (A : Matrix m m F) (v : m → F) :
    A.map (algebraMap F K) *ᵥ algebraMapInProof_82 (K := K) v = algebraMapInProof_82 (K := K) (A *ᵥ v) := by
  funext i
  simp [algebraMapInProof_82, Matrix.mulVec, dotProduct, map_sum, map_mul]

theorem algebraMapInProof_131 {m : Type} (c : F) (v : m → F) : algebraMapInProof_82 (K := K) (c • v) = algebraMap F K c • algebraMapInProof_82 (K := K) v := by
  funext i; simp [algebraMapInProof_82]

theorem algebraMapInProof_85 {m : Type} (v w : m → F) : algebraMapInProof_82 (K := K) (v + w) = algebraMapInProof_82 (K := K) v + algebraMapInProof_82 (K := K) w := by
  funext i; simp [algebraMapInProof_82]

theorem algebraMapInProof_113 {m : Type} (v : m → F) : algebraMapInProof_82 (K := K) (-v) = -algebraMapInProof_82 (K := K) v := by
  funext i; simp [algebraMapInProof_82]

theorem algebraMapInProof_103 {m : Type} : algebraMapInProof_82 (K := K) (0 : m → F) = 0 := by
  funext i; simp [algebraMapInProof_82]

theorem algebraMapEqRank {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m F) : (A.map (algebraMap F K)).rank = A.rank := by
  classical
  let R := LinearMap.range A.mulVecLin
  let b := Module.finBasis F R
  have hli : LinearIndependent K (fun j => algebraMapInProof_82 (K := K) (b j : m → F)) :=
    linearIndependentGtAlgebraMap_4 (K := K) (fun j => (b j : m → F)) (b.linearIndependent.map' R.subtype (Submodule.ker_subtype R))
  have hspImpl : Submodule.span K (Set.range fun j => algebraMapInProof_82 (K := K) (b j : m → F)) =
      LinearMap.range (A.map (algebraMap F K)).mulVecLin := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      obtain ⟨v, hvImpl⟩ := (b j).2
      refine ⟨algebraMapInProof_82 (K := K) v, ?_⟩
      simp only [Matrix.mulVecLin_apply]
      rw [algebraMapInProof_107]
      rw [show A *ᵥ v = (b j : m → F) from hvImpl]
    · rintro _ ⟨w, rfl⟩
      simp only [Matrix.mulVecLin_apply]
      have hsingImpl : ∀ i, (Pi.single i (1 : K) : m → K) = algebraMapInProof_82 (K := K) (Pi.single i (1 : F)) := by
        intro i; funext j; by_cases h : j = i
        · subst h; simp [algebraMapInProof_82]
        · simp [algebraMapInProof_82, Pi.single_apply, h]
      have hByIdentity_448 : w = ∑ i, w i • (Pi.single i (1 : K) : m → K) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply, mul_ite]
      have hw : A.map (algebraMap F K) *ᵥ w = ∑ i, w i • algebraMapInProof_82 (K := K) (A *ᵥ Pi.single i 1) := by
        conv_lhs => rw [hByIdentity_448]
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mulVec_smul, hsingImpl, algebraMapInProof_107]
      rw [hw]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      have hmem : A *ᵥ Pi.single i 1 ∈ R := ⟨Pi.single i 1, rfl⟩
      have hr' : A *ᵥ Pi.single i 1 = ∑ j, b.repr ⟨_, hmem⟩ j • (b j : m → F) := by
        have hs0 := congrArg Subtype.val (b.sum_repr ⟨_, hmem⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul] at hs0
        exact hs0.symm
      rw [hr']
      have hs : algebraMapInProof_82 (K := K) (∑ j, b.repr ⟨_, hmem⟩ j • (b j : m → F)) =
          ∑ j, algebraMap F K (b.repr ⟨_, hmem⟩ j) • algebraMapInProof_82 (K := K) (b j : m → F) := by
        funext t; simp [algebraMapInProof_82, Finset.sum_apply, map_sum, map_mul, Algebra.smul_def]
      rw [hs]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  unfold Matrix.rank
  rw [← hspImpl, finrank_span_eq_card hli, Fintype.card_fin]

end weightInProof_16

section weightInProof_22
open Module
local notation "𝕜" => algebraicClosure ℚ ℂ

theorem algebraMapInProof_70 {n : ℕ} (L : LieLattice n) (x : Fin n → 𝕜) :
    ad L ℂ (algebraMapInProof_82 (K := ℂ) x) = (ad L 𝕜 x).map (algebraMap 𝕜 ℂ) :=
  (castMatrixGt_2 L (algebraMap 𝕜 ℂ) x).symm

theorem comapIdentityEqAlgebraMap {n : ℕ} (L : LieLattice n) (y : Fin n → ℚ) :
    comapIdentity (isAdicCompleteIdeal y) = algebraMapInProof_82 (K := ℂ) ((linearEquivRefl L 𝕜).symm (algebraMapInProof_106 L 𝕜 y)) := by
  funext j
  simp only [algebraMapInProof_106, LinearEquiv.symm_apply_apply, algebraMapInProof_82, algebraMapInProof_91, comapIdentity, isAdicCompleteIdeal]
  rw [← IsScalarTower.algebraMap_apply ℚ 𝕜 ℂ, eq_ratCast (algebraMap ℚ ℂ)]
  simp

theorem algebraMapInProof_102 {n : ℕ} (L : LieLattice n) (𝔱 : Submodule ℚ (Fin n → ℚ)) (v : WeightCarrier L 𝕜)
    (hvImpl : v ∈ submoduleInProof_549 L 𝕜 𝔱) : algebraMapInProof_82 (K := ℂ) ((linearEquivRefl L 𝕜).symm v) ∈ integralBound 𝔱 := by
  induction hvImpl using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    apply Submodule.subset_span
    exact ⟨y, hy, comapIdentityEqAlgebraMap L y⟩
  | zero => rw [map_zero, algebraMapInProof_103]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add, algebraMapInProof_85]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul, algebraMapInProof_131]; exact Submodule.smul_mem _ _ hx

theorem submoduleIdentity_241 {n : ℕ} (L : LieLattice n) (𝔱 : Submodule ℚ (Fin n → ℚ))
    (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) {r : ℕ} (hr : r = finrank ℚ 𝔱)
    (e : Module.Basis (Fin r × Fin 3) 𝕜 (WeightCarrier L 𝕜)) (he : ∀ σ, e (σ, 1) ∈ submoduleInProof_549 L 𝕜 𝔱) :
    submoduleInProof_549 L 𝕜 𝔱 = Submodule.span 𝕜 (Set.range fun σ => e (σ, 1)) := by
  have hli : LinearIndependent 𝕜 (fun σ => e (σ, 1)) :=
    e.linearIndependent.comp (fun σ => (σ, 1)) (fun a b h => (Prod.mk.inj h).1)
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]; rintro _ ⟨σ, rfl⟩; exact he σ
  · rw [finrank_span_eq_card hli, Fintype.card_fin, hr]
    exact (finrankIdentity_99 L 𝕜 𝔱 hab).symm

theorem integralBoundIdentity_8 (D : Dt) (𝔱 : CoeffConstantZeroCondition D.n) (h : One D 𝔱) (hpos : 0 < finrank ℚ 𝔱) :
    ∃ (r : ℕ) (e : Module.Basis (Fin r × Fin 3) ℂ (MatrixMvPolynomialCondition D.n ℂ)) (ω : FlipCondition D.n ℤ) (a : Fin r → ℂ),
      (∀ i j, IsAlgebraic ℚ (e i j)) ∧ (∀ σ, e (σ, 1) ∈ integralBound 𝔱) ∧
      (∀ σ i, ad D.L ℂ (e (σ, 1)) *ᵥ e i = (if σ = i.1 then 1 - (i.2.1 : ℂ) else 0) • e i) ∧
      (Function.Injective a ∧ (∀ x, ω * ad D.L ℤ x = ad D.L ℤ x * ω) ∧
        ∀ i, ω.map (Int.cast : ℤ → ℂ) *ᵥ e i = a i.1 • e i) ∧
      ∀ v ∈ integralBound 𝔱, v ∈ Submodule.span ℂ (Set.range fun σ => e (σ, 1)) := by
  classical
  obtain ⟨r, e₀, α, hr, h1, h2, h3, h4⟩ := algebraicClosureEqFinrank_2 D 𝔱 h hpos
  obtain ⟨ω, a₀, hinj, hcomm, weierstrassPInProof_12⟩ := existsMatrixInjective e₀ h2 h4
  have hc : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := h.1.2.1
  have hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a ha => (hc a).mp ha
  have hli : LinearIndependent ℂ (fun i => algebraMapInProof_82 (K := ℂ) ((linearEquivRefl D.L 𝕜).symm (e₀ i))) :=
    linearIndependentGtAlgebraMap_4 (K := ℂ) (fun i => (linearEquivRefl D.L 𝕜).symm (e₀ i))
      (e₀.linearIndependent.map' (linearEquivRefl D.L 𝕜).symm.toLinearMap (LinearEquiv.ker _))
  have hn3 : D.n = 3 * finrank ℚ 𝔱 := by
    have h3Impl := h.2.2.2.1
    rw [finrank_top, Module.finrank_fin_fun, top_inf_eq] at h3Impl
    exact h3Impl
  have hcard : Fintype.card (Fin r × Fin 3) = finrank ℂ (MatrixMvPolynomialCondition D.n ℂ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Module.finrank_fin_fun, hn3, hr, mul_comm]
  haveI : Nonempty (Fin r × Fin 3) := ⟨(⟨0, hr ▸ hpos⟩, 0)⟩
  have he : ∀ i, (basisOfLinearIndependentOfCardEqFinrank hli hcard) i =
      algebraMapInProof_82 (K := ℂ) ((linearEquivRefl D.L 𝕜).symm (e₀ i)) := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) i
  have hspanImpl := submoduleIdentity_241 D.L 𝔱 hab hr e₀ h1
  refine ⟨r, basisOfLinearIndependentOfCardEqFinrank hli hcard, ω, fun s => algebraMap 𝕜 ℂ (a₀ s),
    ?_, ?_, ?_, ⟨?_, hcomm, ?_⟩, ?_⟩
  · intro i j
    rw [he]
    exact mem_algebraicClosure_iff.mp (((linearEquivRefl D.L 𝕜).symm (e₀ i)) j).2
  · intro σ; rw [he]; exact algebraMapInProof_102 D.L 𝔱 _ (h1 σ)
  · intro σ i
    rw [he, he, algebraMapInProof_70, algebraMapInProof_107]
    have ht := h2 σ i
    rw [weightEq_3] at ht
    have ht' : ad D.L 𝕜 ((linearEquivRefl D.L 𝕜).symm (e₀ (σ, 1))) *ᵥ (linearEquivRefl D.L 𝕜).symm (e₀ i) =
        (if σ = i.1 then 1 - ((i.2 : ℕ) : 𝕜) else 0) • (linearEquivRefl D.L 𝕜).symm (e₀ i) := by
      have h5 := congrArg (linearEquivRefl D.L 𝕜).symm ht
      rw [LinearEquiv.symm_apply_apply, map_smul] at h5
      exact h5
    rw [ht', algebraMapInProof_131]
    congr 1
    split_ifs <;> simp
  · exact (algebraMap 𝕜 ℂ).injective.comp hinj
  · intro i
    rw [he]
    have hm : ω.map (Int.cast : ℤ → ℂ) = (ω.map (Int.cast : ℤ → 𝕜)).map (algebraMap 𝕜 ℂ) := by
      ext a b; simp
    rw [hm, algebraMapInProof_107]
    have hi := weierstrassPInProof_12 i
    rw [weightEq] at hi
    have hi' : ω.map (Int.cast : ℤ → 𝕜) *ᵥ (linearEquivRefl D.L 𝕜).symm (e₀ i) = a₀ i.1 • (linearEquivRefl D.L 𝕜).symm (e₀ i) := by
      have h5 := congrArg (linearEquivRefl D.L 𝕜).symm hi
      rw [LinearEquiv.symm_apply_apply, map_smul] at h5
      exact h5
    rw [hi', algebraMapInProof_131]
  · intro v hvImpl
    refine (Submodule.span_le.mpr ?_) hvImpl
    rintro _ ⟨y, hy, rfl⟩
    show comapIdentity (isAdicCompleteIdeal y) ∈ _
    have fractionInProof : algebraMapInProof_106 D.L 𝕜 y ∈ submoduleInProof_549 D.L 𝕜 𝔱 := Submodule.subset_span ⟨y, hy, rfl⟩
    rw [hspanImpl] at fractionInProof
    obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp fractionInProof
    rw [comapIdentityEqAlgebraMap D.L y, ← hc', map_sum]
    have hsum : ∀ (w : Fin r → Fin D.n → 𝕜), algebraMapInProof_82 (K := ℂ) (∑ σ, w σ) = ∑ σ, algebraMapInProof_82 (K := ℂ) (w σ) := by
      intro w; funext j; simp [algebraMapInProof_82, Finset.sum_apply, map_sum]
    rw [hsum]
    refine Submodule.sum_mem _ fun σ _ => ?_
    rw [map_smul, algebraMapInProof_131, ← he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)

end weightInProof_22

section weightInProof_21
open Module

def toFunMapAdd_42 {n : ℕ} (L : LieLattice n) (K : Type) [Field K] (v : Fin n → K) : (Fin n → K) →ₗ[K] (Fin n → K) where
  toFun x := ad L K x *ᵥ v
  map_add' x y := by rw [addIdentity_1259, Matrix.add_mulVec]
  map_smul' c x := by rw [castSmulApplyEq, Matrix.smul_mulVec, RingHom.id_apply]

theorem comapIdentityMemIntegralBound_4 {n : ℕ} (U : Submodule ℚ (Fin n → ℚ)) (y : Fin n → ℝ) (hy : y ∈ submoduleInProof_2 U) : comapIdentity y ∈ integralBound U := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, hz, rfl⟩ := hx
    exact Submodule.subset_span ⟨z, hz, rfl⟩
  | zero =>
    have h0 : comapIdentity (0 : Fin n → ℝ) = 0 := by funext j; simp [comapIdentity]
    rw [h0]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have h0 : comapIdentity (x + y) = comapIdentity x + comapIdentity y := by funext j; simp [comapIdentity]
    rw [h0]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have h0 : comapIdentity (c • x) = (c : ℂ) • comapIdentity x := by funext j; simp [comapIdentity]
    rw [h0]; exact Submodule.smul_mem _ _ hx

theorem rankEqCard {K : Type} [Field K] {m ι : Type} [Fintype m] [DecidableEq m] [Fintype ι]
    (e : Module.Basis ι K (m → K)) (B : Matrix m m K) (l : ι → K) (T : Finset ι) (hT : ∀ i, i ∈ T ↔ l i ≠ 0)
    (hB : ∀ i, B *ᵥ e i = l i • e i) : B.rank = T.card := by
  have hli : LinearIndependent K (e ∘ (Subtype.val : T → ι)) := e.linearIndependent.comp _ Subtype.val_injective
  have hspImpl : Submodule.span K (Set.range (e ∘ (Subtype.val : T → ι))) = LinearMap.range B.mulVecLin := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      have ht : l t.1 ≠ 0 := (hT t.1).mp t.2
      refine ⟨(l t.1)⁻¹ • e t.1, ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_smul, hB, smul_smul, inv_mul_cancel₀ ht, one_smul,
        Function.comp_apply]
    · rintro _ ⟨w, rfl⟩
      simp only [Matrix.mulVecLin_apply]
      rw [← e.sum_repr w, Matrix.mulVec_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [Matrix.mulVec_smul, hB, smul_smul]
      by_cases hi : l i = 0
      · rw [hi, mul_zero, zero_smul]; exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, (hT i).mpr hi⟩, rfl⟩)
  unfold Matrix.rank
  rw [← hspImpl, finrank_span_eq_card hli, Fintype.card_coe]

theorem cardIdentity_160 {r : ℕ} (c : Fin r → ℂ) (T : Finset (Fin r × Fin 3)) (S : Finset (Fin r))
    (hT : ∀ i, i ∈ T ↔ c i.1 * (1 - ((i.2 : ℕ) : ℂ)) ≠ 0) (hS : ∀ s, s ∈ S ↔ c s ≠ 0) : T.card = 2 * S.card := by
  have h : T = S ×ˢ ({0, 2} : Finset (Fin 3)) := by
    ext ⟨s, k⟩
    rw [hT, Finset.mem_product, hS]
    rcases aIdentity_124 k with rfl | rfl | rfl
    · simp
    · simp
    · simp only [weightEq_2]; norm_num
  rw [h, Finset.card_product, show ({0, 2} : Finset (Fin 3)).card = 2 by decide, mul_comm]

theorem cIdentity_63 (c : ℂ) (h : c ^ 3 = -c) : c = 0 ∨ c = Complex.I ∨ c = -Complex.I := by
  have h1 : c * ((c - Complex.I) * (c + Complex.I)) = 0 := by
    linear_combination h - c * Complex.I_sq
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact Or.inl h2
  · rcases mul_eq_zero.mp h2 with h3 | h3
    · exact Or.inr (Or.inl (sub_eq_zero.mp h3))
    · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h3))

theorem powIdentity_452 {K m : Type} [Field K] [Fintype m] [DecidableEq m] (B : Matrix m m K) (v : m → K) (μ : K)
    (h : B *ᵥ v = μ • v) : ∀ k : ℕ, (B ^ k) *ᵥ v = μ ^ k • v := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul]
    congr 1
    ring

def weightInProof_4 : Fin 3 → Fin 3 := ![2, 1, 0]

theorem weightEqK : ∀ k, weightInProof_4 (weightInProof_4 k) = k := by decide

theorem linearCombinationMulEqZeroNe : -Complex.I ≠ Complex.I := by
  intro h
  have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · norm_num at h3
  · exact Complex.I_ne_zero h3

theorem comapIdentityIntegralBound (D : Dt) (𝔱 : CoeffConstantZeroCondition D.n) (h : One D 𝔱) {r : ℕ} (e : Module.Basis (Fin r × Fin 3) ℂ (MatrixMvPolynomialCondition D.n ℂ))
    (ω : FlipCondition D.n ℤ) (a : Fin r → ℂ) (halg : ∀ i j, IsAlgebraic ℚ (e i j)) (hdescInProof : ∀ σ, e (σ, 1) ∈ integralBound 𝔱)
    (hwt : ∀ σ i, ad D.L ℂ (e (σ, 1)) *ᵥ e i = (if σ = i.1 then 1 - (i.2.1 : ℂ) else 0) • e i)
    (hcen : Function.Injective a ∧ (∀ x, ω * ad D.L ℤ x = ad D.L ℤ x * ω) ∧
      ∀ i, ω.map (Int.cast : ℤ → ℂ) *ᵥ e i = a i.1 • e i)
    (hspImpl : ∀ v ∈ integralBound 𝔱, v ∈ Submodule.span ℂ (Set.range fun σ => e (σ, 1))) : Nonempty (SubmoduleMatrixCondition D 𝔱) := by
  classical
  have hy : comapIdentity D.y₀ ∈ integralBound 𝔱 := comapIdentityMemIntegralBound_4 𝔱 D.y₀ h.1.1.2.2
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hspImpl _ hy)
  have hB : ∀ i, ad D.L ℂ (comapIdentity D.y₀) *ᵥ e i = (c i.1 * (1 - ((i.2 : ℕ) : ℂ))) • e i := by
    intro i
    rw [← hc]
    have h1 := map_sum (toFunMapAdd_42 D.L ℂ (e i)) (fun σ => c σ • e (σ, 1)) Finset.univ
    simp only [toFunMapAdd_42, LinearMap.coe_mk, AddHom.coe_mk] at h1
    rw [h1]
    simp only [castSmulApplyEq, Matrix.smul_mulVec, hwt, smul_smul]
    rw [Finset.sum_eq_single i.1 (fun σ _ hσ => by rw [if_neg hσ, mul_zero, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  have hm : ad D.L ℂ (comapIdentity D.y₀) = (ad D.L ℝ D.y₀).map Complex.ofRealHom :=
    (castMatrixGt_2 D.L Complex.ofRealHom D.y₀).symm
  have frameInProof_3 : ad D.L ℂ (comapIdentity D.y₀) ^ 3 = -ad D.L ℂ (comapIdentity D.y₀) := by
    rw [hm, ← Matrix.map_pow, D.mem.1]
    ext a b; simp
  have toIntegerInProof : ∀ s, c s = 0 ∨ c s = Complex.I ∨ c s = -Complex.I := by
    intro s
    apply cIdentity_63
    have h0 := hB (s, 0)
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero, mul_one] at h0
    have hvImpl := powIdentity_452 _ _ _ h0 3
    rw [frameInProof_3, Matrix.neg_mulVec, h0, ← neg_smul] at hvImpl
    exact (smul_left_injective ℂ (e.ne_zero (s, 0)) hvImpl).symm
  let π : Fin r × Fin 3 → Fin r × Fin 3 := fun i => if c i.1 = Complex.I then (i.1, weightInProof_4 i.2) else i
  have hπ : Function.Involutive π := by
    intro i
    by_cases hi : c i.1 = Complex.I
    · simp [π, hi, weightEqK]
    · simp [π, hi]
  have primrecSuccPolynomial : ∀ i, (π i).1 = i.1 := by
    intro i; by_cases hi : c i.1 = Complex.I
    · simp [π, hi]
    · simp [π, hi]
  let u : Fin r × Fin 3 → ℂˣ := fun i => if c i.1 = Complex.I ∧ i.2 = 1 then -1 else 1
  let e' := (e.reindex (hπ.toPerm π)).unitsSMul u
  have heImpl : ∀ i, e' i = ((u i : ℂˣ) : ℂ) • e (π i) := by
    intro i
    simp only [e', Basis.unitsSMul_apply, Basis.reindex_apply, Function.Involutive.toPerm_symm,
      Function.Involutive.coe_toPerm, Units.smul_def]
  have hσ1 : ∀ σ, e' (σ, 1) = (if c σ = Complex.I then -1 else 1 : ℂ) • e (σ, 1) := by
    intro σ
    rw [heImpl]
    by_cases hf : c σ = Complex.I
    · simp [u, π, hf, weightInProof_4]
    · simp [u, π, hf]
  let S := Finset.univ.filter fun s => c s ≠ 0
  have hS : ∀ s, s ∈ S ↔ c s ≠ 0 := fun s => by simp [S]
  let T := Finset.univ.filter fun i : Fin r × Fin 3 => c i.1 * (1 - ((i.2 : ℕ) : ℂ)) ≠ 0
  have hT : ∀ i, i ∈ T ↔ c i.1 * (1 - ((i.2 : ℕ) : ℂ)) ≠ 0 := fun i => by simp [T]
  have hm2Impl : (ad D.L ℝ D.y₀).map (algebraMap ℝ ℂ) = ad D.L ℂ (comapIdentity D.y₀) := by
    rw [hm]; rfl
  have hdm : complexDimension D.L D.y₀ = S.card := by
    show (ad D.L ℝ D.y₀).rank / 2 = S.card
    rw [← algebraMapEqRank (F := ℝ) (K := ℂ), hm2Impl, rankEqCard e _ _ T hT hB, cardIdentity_160 c T S hT hS]
    omega
  let E : Fin (complexDimension D.L D.y₀) ≃ S := (finCongr hdm).trans S.equivFin.symm
  refine ⟨⟨r, e', ?_, ?_, ?_, ω, a, ⟨hcen.1, hcen.2.1, ?_⟩,
    ⟨fun j => (E j).1, fun x y hxy => E.injective (Subtype.ext hxy)⟩, ?_⟩⟩
  · intro i j
    rw [heImpl]
    by_cases hu : c i.1 = Complex.I ∧ i.2 = 1
    · simp only [u, if_pos hu, Units.val_neg, Units.val_one, neg_smul, one_smul, Pi.neg_apply]
      exact (halg _ j).neg
    · simp only [u, if_neg hu, Units.val_one, one_smul]
      exact halg _ j
  · intro σ
    rw [hσ1]
    exact Submodule.smul_mem _ _ (hdescInProof σ)
  · rintro σ ⟨s, k⟩
    rw [hσ1, heImpl, castSmulApplyEq, Matrix.smul_mulVec, Matrix.mulVec_smul, hwt, smul_smul, smul_smul, smul_smul]
    congr 1
    by_cases hs : σ = s
    · subst hs
      by_cases hf : c σ = Complex.I
      · rcases aIdentity_124 k with rfl | rfl | rfl <;> simp [π, u, hf, weightInProof_4, weightEq_2] <;> norm_num
      · simp [π, u, hf]
    · have h1 : σ ≠ (π (s, k)).1 := by rw [primrecSuccPolynomial]; exact hs
      simp [h1, hs]
  · rintro ⟨s, k⟩
    rw [heImpl, Matrix.mulVec_smul, hcen.2.2, primrecSuccPolynomial, smul_comm]
  · have hfin : ∑ j, e' ((E j).1, 1) = ∑ σ ∈ S, e' (σ, 1) := by
      rw [← Finset.sum_coe_sort S]; exact Equiv.sum_comp E (fun x : S => e' (x.1, 1))
    show Complex.I • comapIdentity D.y₀ = ∑ j, e' ((E j).1, 1)
    rw [hfin, ← hc, Finset.smul_sum]
    simp only [S, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [smul_smul, hσ1]
    rcases toIntegerInProof σ with h0 | h0 | h0
    · simp [h0]
    · simp [h0]
    · simp [h0, linearCombinationMulEqZeroNe]

theorem finrankH3 : PolynomialSubringCondition := by
  intro D 𝔱 h
  by_cases hpos : 0 < finrank ℚ 𝔱
  · obtain ⟨r, e, ω, a, halg, hdescInProof, hwt, hcen, hspImpl⟩ := integralBoundIdentity_8 D 𝔱 h hpos
    exact comapIdentityIntegralBound D 𝔱 h e ω a halg hdescInProof hwt hcen hspImpl
  · have h0 : finrank ℚ 𝔱 = 0 := by omega
    have hn : D.n = 0 := by
      have h3Impl := h.2.2.2.1
      rw [finrank_top, Module.finrank_fin_fun, top_inf_eq, h0] at h3Impl
      simpa using h3Impl
    haveI : IsEmpty (Fin D.n) := by rw [hn]; infer_instance
    have hdm : complexDimension D.L D.y₀ = 0 := by
      show (ad D.L ℝ D.y₀).rank / 2 = 0
      have h1 := Matrix.rank_le_card_width (ad D.L ℝ D.y₀)
      rw [Fintype.card_fin] at h1
      omega
    exact ⟨⟨0, Module.Basis.empty _, fun i => isEmptyElim i, fun σ => σ.elim0, fun σ => σ.elim0, 0,
      fun σ => σ.elim0, ⟨fun x y _ => Subsingleton.elim x y, fun x => by simp, fun i => isEmptyElim i⟩,
      ⟨fun j => (Fin.cast hdm j).elim0, fun x => (Fin.cast hdm x).elim0⟩, Subsingleton.elim _ _⟩⟩

end weightInProof_21

end PureShimura.IntegralExpansions
