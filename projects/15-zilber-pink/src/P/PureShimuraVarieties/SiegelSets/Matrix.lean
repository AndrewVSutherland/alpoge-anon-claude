import P.PureShimuraVarieties.SymplecticEmbeddings.CastRingHomIdentity
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight
import P.PureShimuraVarieties.HermitianSymmetricDomains.ExpMembership
set_option autoImplicit false

noncomputable section
namespace PureShimura.R
open Matrix PureShimura.L
open SiegelModularVarieties (matrixInProof_33 submoduleInProof_3)
open scoped Kronecker
variable {n : ℕ} {L : LieLattice n} {y z : MatrixMvPolynomialCondition n ℝ}

def LieSubmonoidCondition : Prop := ∀ n (L : LieLattice n), ∀ y ∈ pts L, ∀ y' ∈ pts L,
  ∃ Y, ∃ z ∈ pts L, matrixInProof_21 L z = matrixInProof_21 L y ∧ y' = NormedSpace.exp (ad L ℝ Y) *ᵥ z
theorem existsRangeAtTop (h : y ∈ pts L) : {z ∈ pts L | matrixInProof_21 L z = matrixInProof_21 L y}.Finite := by
  have sq : ∀ z, matrixInProof_21 L z = matrixInProof_21 L y → ad L ℝ z * ad L ℝ z = ad L ℝ y * ad L ℝ y := fun z e => by
    rw [← pow_two, ← pow_two]; exact smul_right_injective _ (two_ne_zero' ℝ) (add_left_cancel e)
  have q : ∀ v, matrixInProof_21 L y *ᵥ v = v → v ⬝ᵥ (-(isKillingDistinct L ℝ * matrixInProof_21 L y)) *ᵥ v = -(ad L ℝ v * ad L ℝ v).trace := fun v e => by
    rw [neg_mulVec, ← mulVec_mulVec, e, dotProduct_neg, traceIdentity]
  refine valuationEqA (Q := -(isKillingDistinct L ℝ * matrixInProof_21 L y)) h.2 (fun z p => (q z (p.2 ▸ matrixEqY)).trans (by rw [sq z p.2]))
    fun z p w r d => by_contra fun ne => ?_
  have psImpl := h.2.dotProduct_mulVec_pos (sub_ne_zero.2 ne)
  have e := q (z - w) (by rw [mulVec_sub, show matrixInProof_21 L y *ᵥ z = z from p.2 ▸ matrixEqY, ← r.2, matrixEqY])
  have c0 : ad L ℝ z *ᵥ w = 0 := by
    have : ad L ℝ z ^ 3 *ᵥ w = 0 := by
      rw [pow_succ', pow_two, sq z p.2, ← sq w r.2, ← mulVec_mulVec, ← mulVec_mulVec, valueEqZero_5, mulVec_zero, mulVec_zero]
    rwa [p.1.1, neg_mulVec, neg_eq_zero] at this
  have c1 := mulIdentity_3 (L := L) z w
  rw [c0, valueEqZero, eq_comm, sub_eq_zero] at c1
  have c2 := (sq w r.2).trans (sq z p.2).symm
  have c3Impl := p.1.1
  have dvdRflAlg := r.1.1
  rw [subIdentity] at e
  generalize ad L ℝ z = A, ad L ℝ w = B at *
  have ofNatCond : A * (A * B) = -B := by rw [← mul_assoc, ← c2, ← dvdRflAlg, pow_three']
  obtain ⟨k, -, hk⟩ := cardEqK (e := (2 : ℝ)⁻¹ • (A * B - A * A)) (by
    have ofNatCond_2 : ∀ X, B * (A * X) = A * (B * X) := fun X => by rw [← mul_assoc, ← c1, mul_assoc]
    rw [pow_three] at c3Impl
    simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_assoc, ofNatCond_2, c2, ← c1, c3Impl, ofNatCond, mul_neg]
    module)
  rw [mul_sub, sub_mul, sub_mul, c2, ← c1] at e
  simp only [trace_sub, trace_smul, smul_eq_mul] at e hk
  have mvPolynomialInProof : (0 : ℝ) < k := by have := psImpl.trans_eq e; linarith
  have k1Impl : (1 : ℝ) ≤ k := by exact_mod_cast mvPolynomialInProof
  linarith
theorem connectedComponentInEqMulVecMem {g g' : FlipCondition n ℝ} (a : MvPolynomialIsHomogeneousCondition L g) (e : g * g' = 1) (h : y ∈ pts L) (p : g *ᵥ y ∈ hermitianDomain L z) {x} (hx : x ∈ hermitianDomain L y) :
    g *ᵥ x ∈ hermitianDomain L z := by
  rw [hermitianDomain, connectedComponentIn_eq p]
  have s : g.mulVec '' pts L ⊆ pts L := by rintro _ ⟨v, m, rfl⟩; exact a.pts e m
  exact connectedComponentIn_mono _ s
    (ContinuousOn.image_connectedComponentIn_subset (f := g.mulVec)
      g.mulVecLin.continuous_of_finiteDimensional.continuousOn h ⟨x, hx, rfl⟩)
theorem fderivIdentityMulEqOneCommMem {g g' : FlipCondition n ℝ} (a : MvPolynomialIsHomogeneousCondition L g) (e : g * g' = 1) (h : y ∈ pts L) (p : g *ᵥ y ∈ hermitianDomain L z) {x}
    (hx : x ∈ hermitianDomain L z) : g' *ᵥ x ∈ hermitianDomain L y :=
  connectedComponentInEqMulVecMem (a.fderivIdentity e) (mul_eq_one_comm.1 e) (a.pts e h)
    (by rw [mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec]; exact mem_connectedComponentIn h)
    (by rwa [hermitianDomain, ← connectedComponentIn_eq p])
variable (L) in
def matrixInProof_20 (R : Type) [CommRing R] : Matrix (Fin n) (Fin n × Fin n) R := of fun k p => (L.c p.1 k p.2 : R)
theorem mapMatrixIff {R : Type} [CommRing R] {g : FlipCondition n R} : MvPolynomialIsHomogeneousCondition L g ↔ g * matrixInProof_20 L R = matrixInProof_20 L R * (g ⊗ₖ g) := by
  have e1 : ∀ i k j, (g * ad L R (Pi.single i 1)) k j = (g * matrixInProof_20 L R) k (i, j) := fun i k j => by
    simp [ad, matrixInProof_20, mul_apply, Pi.single_apply]
  have e2 : ∀ i k j, (ad L R (g *ᵥ Pi.single i 1) * g) k j = (matrixInProof_20 L R * (g ⊗ₖ g)) k (i, j) := fun i k j => by
    simp [ad, matrixInProof_20, mul_apply, Matrix.sum_apply, Fintype.sum_prod_type_right, Finset.sum_mul, mul_assoc, mul_left_comm]
  refine ⟨fun h => by ext k ⟨i, j⟩; rw [← e1, h, e2], fun h x => ?_⟩
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, sumIdentity_2, matrixMapSmulEq, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (by ext k j; rw [e1, h, e2])
theorem mapMatrixInProof {g : FlipCondition n ℤ} (h : MvPolynomialIsHomogeneousCondition L g) : MvPolynomialIsHomogeneousCondition L (matrixInProof_33 g) := mapMatrixIff.2 (by
  ext k p; simpa [mul_apply, matrixInProof_20, matrixInProof_33] using congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun (mapMatrixIff.1 h) k) p))
theorem idealInProof_2 (h : y ∈ pts L) : (matrixInProof_21 L y)ᵀ * isKillingDistinct L ℝ = isKillingDistinct L ℝ * matrixInProof_21 L y := by
  rw [← mul_one (_ * isKillingDistinct L ℝ), ← matrixEqOne_6 h.1, ← mul_assoc, (matrixInProof_71 h.1).isKillingDistinct (matrixEqOne_6 h.1)]
theorem matrixIdentity_828 (s3Impl : SiegelModularVarieties.NumberFieldIndepConditionCondition) (cardGt : SiegelModularVarieties.NumberFieldFinrankCondition_7) (D : Dt) {c : ℝ} (hc : 0 < c) :
    {β | ∃ P y, D.KillingFormToSubmoduleCondition P c y ∧ β = P⁻¹.1 * matrixInProof_20 D.L ℤ * (P.1 ⊗ₖ P.1)}.Finite := by
  have m0 : 0 < min c (c ^ 2) := by positivity
  have kroneckerMapEqTrace : matrixInProof_33 (isKillingDistinct D.L ℤ) = isKillingDistinct D.L ℝ := by ext; simp [matrixInProof_33, isKillingDistinct]
  have kkImpl : ∀ A : FlipCondition D.n ℤ, matrixInProof_33 (A ⊗ₖ A) = matrixInProof_33 A ⊗ₖ matrixInProof_33 A := fun A => by ext; simp [matrixInProof_33]
  obtain ⟨d, K', d0, hK⟩ : ∃ (d : ℤ) (K' : Matrix _ _ ℤ), d ≠ 0 ∧ (isKillingDistinct D.L ℝ ⊗ₖ isKillingDistinct D.L ℝ) * matrixInProof_33 K' = (d : ℝ) • 1 :=
    ⟨(isKillingDistinct D.L ℤ ⊗ₖ isKillingDistinct D.L ℤ).det, adjugate (isKillingDistinct D.L ℤ ⊗ₖ isKillingDistinct D.L ℤ), by
      have : (isKillingDistinct D.L ℤ).det ≠ 0 := fun e => detNeZero (R := ℝ) D.mem (by rw [← kroneckerMapEqTrace, matrixInProof_33, ← Int.cast_det, e, Int.cast_zero])
      rw [det_kronecker]; positivity, by
      rw [← kroneckerMapEqTrace, ← kkImpl, ← matrixIdentity_141, mul_adjugate]
      generalize (isKillingDistinct D.L ℤ ⊗ₖ isKillingDistinct D.L ℤ).det = e
      ext a b; simp only [matrixInProof_33, map_apply, Matrix.smul_apply, one_apply, smul_eq_mul]; split_ifs <;> simp⟩
  obtain ⟨A, hA⟩ : ∃ A, A = fromBlocks 0 (-(K' * (matrixInProof_20 D.L ℤ)ᵀ * isKillingDistinct D.L ℤ)) (d • matrixInProof_20 D.L ℤ) 0 := ⟨_, rfl⟩
  obtain ⟨C, H⟩ := mulBoundInProof cardGt ((Fin D.n × Fin D.n) ⊕ Fin D.n) m0
  obtain ⟨N, hN⟩ := exists_nat_ge (C * (|(matrixInProof_33 A * matrixInProof_33 A).trace| + 1))
  refine (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-N : ℤ) N).subset ?_
  rintro _ ⟨P, y, ⟨hy, χ, w⟩, rfl⟩ i j
  have p := TorCondition.xMemPts hy
  have w2Impl := ((s3Impl _ _ c _ χ hc w).2 _ χ w).1
  have submoduleExpSym := ((s3Impl _ _ _ _ _ m0 ((s3Impl _ Unit _ _ _ (pow_pos hc 2) w2Impl).1 _ m0 (min_le_right _ _))).2 _ χ
    ((s3Impl _ Unit _ _ _ hc w).1 _ m0 (min_le_left _ _))).2
  have q : D.summableGtExp y = -((matrixInProof_21 D.L y)ᵀ * isKillingDistinct D.L ℝ) := by rw [idealInProof_2 p]; rfl
  have subIsSymm : (D.summableGtExp y)ᵀ = D.summableGtExp y := (TorCondition.posDefInProof hy).1
  have a1 : ((d : ℝ) • matrixInProof_20 D.L ℝ)ᵀ * D.summableGtExp y = (D.summableGtExp y ⊗ₖ D.summableGtExp y) * -(matrixInProof_33 K' * (matrixInProof_20 D.L ℝ)ᵀ * isKillingDistinct D.L ℝ) := by
    rw [q, show ∀ X : FlipCondition D.n ℝ, (-X) ⊗ₖ (-X) = X ⊗ₖ X from fun X => by ext; simp, mul_kronecker_mul, kroneckerMap_transpose,
      Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (matrixInProof_33 K'),
      hK, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← transpose_mul (matrixInProof_20 D.L ℝ), ← mapMatrixIff.1 (matrixInProof_71 p.1),
      transpose_mul, transpose_smul, Matrix.smul_mul]
  have := (H (fromBlocks (D.summableGtExp y ⊗ₖ D.summableGtExp y) 0 0 (D.summableGtExp y)) A (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1)
    (fromBlocks (P⁻¹.1 ⊗ₖ P⁻¹.1) 0 0 P⁻¹.1) _ _ (by
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul, Units.mul_inv,
        one_kronecker_one, fromBlocks_one]) (by
      rw [show matrixInProof_33 (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1) = fromBlocks (matrixInProof_33 P.1 ⊗ₖ matrixInProof_33 P.1) 0 0 (matrixInProof_33 P.1) by
        ext (a | a) (b | b) <;> simp [matrixInProof_33]]
      simpa only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, mul_kronecker_mul, kroneckerMap_transpose, matrixInProof_33] using submoduleExpSym) (by
      have := (TorCondition.posDefInProof hy).det_pos
      rw [det_fromBlocks_zero₂₁, det_kronecker]; positivity) (by
      have a2 := congrArg transpose a1
      rw [transpose_mul, transpose_mul, ← kroneckerMap_transpose, subIsSymm, transpose_transpose] at a2
      rw [show matrixInProof_33 A = fromBlocks 0 (-(matrixInProof_33 K' * (matrixInProof_20 D.L ℝ)ᵀ * isKillingDistinct D.L ℝ)) ((d : ℝ) • matrixInProof_20 D.L ℝ) 0 by
        rw [hA, ← kroneckerMapEqTrace]; ext (a | a) (b | b) <;> simp [matrixInProof_33, matrixInProof_20, mul_apply, -zsmul_eq_mul]]
      simp only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, a1, a2]) (by positivity) ((le_abs_self _).trans (lt_add_one _).le) (.inr i) (.inl j)).trans hN
  simp only [hA, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_apply₂₁,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at this
  rw [← Int.cast_abs, ← Int.cast_natCast, Int.cast_le, abs_mul] at this
  exact abs_le.1 ((le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d0)).trans this)

end PureShimura.R
