import P.MumfordTateHeights.EffectiveLieBounds.Submodule

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixTopCondition
open Matrix Complex SiegelModularVarieties OptimalSubvarieties.PolynomialBounds Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {m n : Type} [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {K : Type} [Field K] [CharZero K]

theorem submoduleMatrixIff_2 {A : Matrix m n K} : A ∈ submoduleMatrix_6 K U ↔ ∀ φ : K →ₗ[ℚ] ℚ, A.map φ ∈ U := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨B, hB, rfl⟩ := hx
      intro φ
      convert U.smul_mem (φ 1) hB using 1
      ext i j
      simpa [mul_comm] using φ.map_smul (B i j) 1
    | zero => intro φ; simp
    | add x y _ _ a b => intro φ; rw [Matrix.map_add _ (map_add φ)]; exact U.add_mem (a φ) (b φ)
    | smul t x _ a => exact fun φ => a (φ ∘ₗ LinearMap.mulLeft ℚ t)
  · let b := Basis.ofVectorSpace ℚ K
    have e : A = ∑ k ∈ Finset.univ.biUnion fun p : m × n => (b.repr (A p.1 p.2)).support,
        b k • (A.map (b.coord k)).map Rat.cast := by
      ext i j
      refine (b.linearCombination_repr (A i j)).symm.trans ?_
      rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
        (fun p : m × n => (b.repr (A p.1 p.2)).support) (Finset.mem_univ (i, j))) _ (by simp), Matrix.sum_apply]
      exact Finset.sum_congr rfl fun k _ => by simp [Rat.smul_def, mul_comm]
    exact e ▸ sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h _, rfl⟩)

theorem finrankIdentity_41 : finrank K (submoduleMatrix_6 K U) = finrank ℚ U := by
  let b := finBasis ℚ U
  have e : submoduleMatrix_6 K U = Submodule.span K (Set.range fun i => (b i).1.map (Rat.cast : ℚ → K)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨_, (b i).2, rfl⟩))
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : _ → ℚ, ∑ i, t i • b i = ⟨A, hA⟩ := ⟨_, b.sum_repr _⟩
    refine (Submodule.mem_span_range_iff_exists_fun K).2 ⟨fun i => t i, ?_⟩
    ext i j
    simpa [Matrix.sum_apply] using congrArg (fun x : U => ((x.1 i j : ℚ) : K)) ht
  rw [e, finrank_span_eq_card, Fintype.card_fin]
  refine Fintype.linearIndependent_iff.2 fun t ht k => (forall_dual_apply_eq_zero_iff ℚ _).1 fun φ =>
    Fintype.linearIndependent_iff.1 b.linearIndependent (fun k => φ (t k)) (Subtype.ext ?_) k
  ext i j
  have := congrArg φ (congrFun (congrFun ht i) j)
  simp only [Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, mul_comm (t _), ← Rat.smul_def, map_sum,
    map_smul] at this
  simpa [Matrix.sum_apply, mul_comm] using this

theorem matrixIffSubmoduleMatrix {x : Matrix m n ℝ} (h : x ∈ submoduleMatrix_6 ℝ U) : matrixInProof_12 x ∈ submoduleMatrix_6 ℂ U :=
  submoduleMatrixIff_2.2 fun φ => submoduleMatrixIff_2.1 h (φ ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)

theorem existsComapIdentityOfReal {X : Matrix m n ℂ} (h : X ∈ submoduleMatrix_6 ℂ U) : X.map re ∈ submoduleMatrix_6 ℝ U ∧ X.map im ∈ submoduleMatrix_6 ℝ U :=
  ⟨submoduleMatrixIff_2.2 fun φ => submoduleMatrixIff_2.1 h (φ ∘ₗ reLm.restrictScalars ℚ), submoduleMatrixIff_2.2 fun φ => submoduleMatrixIff_2.1 h (φ ∘ₗ imLm.restrictScalars ℚ)⟩

theorem mulMemIcc {x y : Matrix m n ℝ} : I • matrixInProof_12 x - matrixInProof_12 y ∈ submoduleMatrix_6 ℂ U ↔ x ∈ submoduleMatrix_6 ℝ U ∧ y ∈ submoduleMatrix_6 ℝ U := by
  refine ⟨fun h => ⟨?_, neg_mem_iff.1 ?_⟩, fun h => sub_mem (Submodule.smul_mem _ _ (matrixIffSubmoduleMatrix h.1)) (matrixIffSubmoduleMatrix h.2)⟩
  · convert (existsComapIdentityOfReal h).2 using 1; ext; simp [matrixInProof_12]
  · convert (existsComapIdentityOfReal h).1 using 1; ext; simp [matrixInProof_12]

theorem matrixIffSubmoduleMatrix_2 {x : Matrix m n ℝ} : matrixInProof_12 x ∈ submoduleMatrix_6 ℂ U ↔ x ∈ submoduleMatrix_6 ℝ U := ⟨fun h => (existsComapIdentityOfReal h).1, matrixIffSubmoduleMatrix⟩

omit [Fintype m] [Fintype n] [CharZero K] in
theorem vMembership_15 {W : Type} [AddCommGroup W] [Module K W] (f : Matrix m n K →ₗ[K] W) {V : Submodule K W}
    (h : ∀ A ∈ U, f (A.map Rat.cast) ∈ V) {x : Matrix m n K} (hx : x ∈ submoduleMatrix_6 K U) : f x ∈ V :=
  (Submodule.span_le.2 (by rintro _ ⟨A, hA, rfl⟩; exact h A hA) : _ ≤ V.comap f) hx
end

theorem mulIdentitySurjectiveEq {K K' : Type} [Field K] [Field K'] (f : K →+ K') (c : K) (a : matrixSymplecticGroup g K) (v : subringInProof_9 g r K) (S : subalgebraInProof_3 r K) :
    (analyticAtIdentity c a v S).map f = analyticAtIdentity (f c) (a.map f) (v.map f) (S.map f) := by
  ext x y
  obtain ⟨x, rfl⟩ := (e3Impl g r).surjective x
  obtain ⟨y, rfl⟩ := (e3Impl g r).surjective y
  rw [map_apply, analyticAtIdentity, analyticAtIdentity, fromBlocksIdentity_4, fromBlocksIdentity_4]
  rcases x with x | x | x <;> rcases y with (y | y) | y | y <;>
    simp [J, mul_apply, one_apply, Fintype.sum_sum_type, apply_ite f]

theorem castInProof_5 {K K' : Type} [Field K] [Field K'] (f : K →+* K') : (J (Fin g) K).map f = J (Fin g) K' := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]

theorem matrixMapSubEq {K K' : Type} [Field K] [Field K'] (f : K →+* K') (v w : subringInProof_9 g r K) :
    (bkImpl v w).map f = bkImpl (v.map f) (w.map f) := by
  simp only [bkImpl, Matrix.map_sub _ (map_sub f), Matrix.map_mul, castInProof_5, transpose_map]

theorem mapMatrixIdentity_5 {K K' : Type} [Field K] [Field K'] (f : K →+* K') {a : matrixSymplecticGroup g K} (h : SubringIsHomogeneousOneData a) : SubringIsHomogeneousOneData (a.map f) := by
  have := congrArg (·.map f) h
  simpa only [SubringIsHomogeneousOneData, Matrix.map_add _ (map_add f), Matrix.map_mul, castInProof_5, transpose_map, Matrix.map_zero _ (map_zero f)] using this

theorem mulIdentity_177 {a : matrixSymplecticGroup g ℝ} (h : SubringIsHomogeneousOneData a) (v w : subringInProof_9 g r ℝ) : bkImpl (a * v) w = -bkImpl v (a * w) := by
  have e : aᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * a) := eq_neg_of_add_eq_zero_left h
  simp only [bkImpl, transpose_mul, Matrix.mul_assoc _ aᵀ, e, Matrix.mul_neg, Matrix.neg_mul]
  simp only [Matrix.mul_assoc]
  abel

def laurentPolynomial (T : Pt (g + r)) : matrixSymplecticGroup (g + r) ℂ →ₗ[ℂ] Pt (g + r) where
  toFun A := matrixInProof_36 T * A * matrixInProof_37 T
  map_add' _ _ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem mulIdentity_219 {T : Pt (g + r)} (hT : (vEqZero T).det ≠ 0) (A : matrixSymplecticGroup (g + r) ℂ) :
    laurentPolynomial T ⁅grImpl T, A⁆ = -(2 * I) • laurentPolynomial T A ∧ (laurentPolynomial T A = 0 → ⁅grImpl T, ⁅grImpl T, A⁆⁆ = (2 * I) • ⁅grImpl T, A⁆) := by
  have e : grImpl T * vEqZero T = vEqZero T * fromBlocks (I • 1) 0 0 (-I • 1) := nonsing_inv_mul_cancel_right _ _ hT.isUnit
  have can : ∀ {k : Type} {X Y : Matrix k (idealMvPowerSeries_2 (g + r)) ℂ}, X * vEqZero T = Y * vEqZero T → X = Y := fun {k X Y} h => by
    rw [← mul_nonsing_inv_cancel_right _ X hT.isUnit, h, mul_nonsing_inv_cancel_right _ _ hT.isUnit]
  obtain ⟨X, hX⟩ : ∃ X, vEqZero T = fromCols (matrixInProof_37 T) X := ⟨_, rfl⟩
  rw [hX] at e can
  simp only [mul_fromCols, fromCols_ext_iff] at can
  rw [mul_fromCols, fromCols_mul_fromBlocks, fromCols_ext_iff] at e
  simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add] at e
  have z : matrixInProof_36 T * matrixInProof_37 T = 0 := by simp [matrixInProof_36, matrixInProof_37, fromCols_mul_fromRows]
  have e1 : matrixInProof_36 T * grImpl T = -I • matrixInProof_36 T := can (by
    simp only [Matrix.mul_assoc, e.1, e.2, Matrix.mul_smul, Matrix.smul_mul, z, smul_zero, and_self])
  generalize grImpl T = G at e e1
  refine ⟨?_, fun h => can ?_⟩
  · show matrixInProof_36 T * (G * A - A * G) * matrixInProof_37 T = -(2 * I) • (matrixInProof_36 T * A * matrixInProof_37 T)
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, e1, ← Matrix.mul_assoc, Matrix.mul_assoc _ G, e.1,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, ← sub_smul]
    congr 1
    ring
  have e2 : G * G = -1 := can (by
    simp only [Matrix.mul_assoc, e.1, e.2, Matrix.mul_smul, smul_smul]; simp)
  have e3Impl : G * (A * matrixInProof_37 T) = I • (A * matrixInProof_37 T) := by
    have h1 : matrixInProof_36 T * (A * matrixInProof_37 T) = 0 := (Matrix.mul_assoc _ _ _).symm.trans h
    rw [← fromRows_toRows (A * matrixInProof_37 T), matrixInProof_36, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul,
      add_neg_eq_zero] at h1
    have h2 : A * matrixInProof_37 T = matrixInProof_37 T * (A * matrixInProof_37 T).toRows₂ := by
      rw [matrixInProof_37.eq_1 T, fromRows_mul, Matrix.one_mul, ← matrixInProof_37.eq_1 T, ← h1, fromRows_toRows]
    rw [h2, ← Matrix.mul_assoc, e.1, Matrix.smul_mul]
  have e4 : G * (G * (A * X)) = -(A * X) := by rw [← Matrix.mul_assoc, e2, Matrix.neg_mul, Matrix.one_mul]
  simp only [Ring.lie_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_assoc, e.1, e.2,
    Matrix.mul_smul, e3Impl, e4]
  clear * -
  constructor
  · simp
  · match_scalars
    · linear_combination -I_mul_I
    · ring

end OptimalSubvarieties.MatrixTopCondition
