import P.PureShimuraVarieties.AdicGaloisImages.InvPowNormAddLeMax
import P.PureShimuraVarieties.HermitianSymmetricDomains.MulVecSumNil

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicGaloisImages.C
open Matrix PureShimura.L PureShimura.R PureShimura.E.IsRegularIsAdicCompleteCondition
open SiegelModularVarieties (matrixInProof_33 submoduleInProof_3)
open scoped Kronecker
variable {n : ℕ} {L L' : LieLattice n}

section
variable {R : Type} [CommRing R] {g g' : FlipCondition n R}
variable (L L') in
def IsAlgebraicAffineHeightCondition (g : FlipCondition n R) : Prop := ∀ x, g * ad L R x = ad L' R (g *ᵥ x) * g
theorem singleEqMatrix_7 (g : FlipCondition n R) (i k j) : (ad L R (g *ᵥ Pi.single i 1) * g) k j = (matrixInProof_20 L R * (g ⊗ₖ g)) k (i, j) := by
  simp [ad, matrixInProof_20, mul_apply, Matrix.sum_apply, Fintype.sum_prod_type_right, Finset.sum_mul, mul_assoc, mul_left_comm]
theorem matrixIff_42 : IsAlgebraicAffineHeightCondition L L' g ↔ g * matrixInProof_20 L R = matrixInProof_20 L' R * (g ⊗ₖ g) := by
  have e1 : ∀ i k j, (g * ad L R (Pi.single i 1)) k j = (g * matrixInProof_20 L R) k (i, j) := fun i k j => by
    simp [ad, matrixInProof_20, mul_apply, Pi.single_apply]
  refine ⟨fun h => by ext k ⟨i, j⟩; rw [← e1, h, singleEqMatrix_7], fun h x => ?_⟩
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, sumIdentity_2, matrixMapSmulEq, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (by ext k j; rw [e1, h, singleEqMatrix_7])
theorem IsAlgebraicAffineHeightCondition.singleIdentity_3 (h : IsAlgebraicAffineHeightCondition L L' g) (e : g * g' = 1) (x : MatrixMvPolynomialCondition n R) : ad L' R (g *ᵥ x) = g * ad L R x * g' := by
  rw [h, mul_assoc, e, mul_one]
theorem IsAlgebraicAffineHeightCondition.isKillingDistinct (h : IsAlgebraicAffineHeightCondition L L' g) (e : g * g' = 1) : gᵀ * isKillingDistinct L' R * g = isKillingDistinct L R := mvPolynomialIdentity_4 fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, traceIdentity, traceIdentity, h.singleIdentity_3 e v, ← mul_assoc,
    ← mul_assoc, ← h, trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
theorem detMemS_6 {S : Subring R} (h : subalgebraInProof S g) : g.det ∈ S := by
  rw [det_apply']
  exact S.sum_mem fun σ _ => S.mul_mem (intCast_mem S _) (S.prod_mem fun i _ => h _ _)
end
theorem IsAlgebraicAffineHeightCondition.pts {g g' : FlipCondition n ℝ} (a : IsAlgebraicAffineHeightCondition L L' g) (e : g * g' = 1) {y : MatrixMvPolynomialCondition n ℝ} (h : y ∈ pts L) : g *ᵥ y ∈ pts L' := by
  have e' := mul_eq_one_comm.1 e
  refine ⟨?_, ?_⟩
  · rw [a.singleIdentity_3 e]
    linear_combination (norm := noncomm_ring) g * h.1 * g' + g * ad L ℝ y * e' * ad L ℝ y * g' * g * ad L ℝ y * g' +
      g * ad L ℝ y * ad L ℝ y * e' * ad L ℝ y * g'
  · have := h.2.conjTranspose_mul_mul_same (B := g') (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e'))
    change (g'ᵀ * -(PureShimura.isKillingDistinct L ℝ * matrixInProof_21 L y) * g').PosDef at this
    change (-(PureShimura.isKillingDistinct L' ℝ * matrixInProof_21 L' (g *ᵥ y))).PosDef
    have t : matrixInProof_21 L' (g *ᵥ y) = g * matrixInProof_21 L y * g' := by
      simp only [matrixInProof_21, a.singleIdentity_3 e, two_smul]
      linear_combination (norm := noncomm_ring) 2 * (g * ad L ℝ y * e' * ad L ℝ y * g') - e
    convert this using 1
    rw [t, ← a.isKillingDistinct e]
    simp only [mul_neg, neg_mul, ← mul_assoc]
    rw [← transpose_mul, e, transpose_one, one_mul]
theorem IsAlgebraicAffineHeightCondition.existsEncArr {α α' : FlipCondition n ℚ} (a : IsAlgebraicAffineHeightCondition L L' α) (e : α * α' = 1) : IsAlgebraicAffineHeightCondition L L' (matrixInProof_4 α) ∧ matrixInProof_4 α * matrixInProof_4 α' = 1 :=
  ⟨matrixIff_42.2 (by ext k p; simpa [mul_apply, matrixInProof_20, matrixInProof_4] using congrArg (Rat.cast : ℚ → ℝ) (congrFun₂ (matrixIff_42.1 a) k p)),
    (map_mul (idealEqFinrank ℝ) α α').symm.trans (by rw [e, map_one])⟩
theorem IsAlgebraicAffineHeightCondition.topEqAlg {α α' : FlipCondition n ℚ} (a : IsAlgebraicAffineHeightCondition L L' α) (e : α * α' = 1) {J J'} (h : J ∈ PureShimura.pts L) (h' : J' ∈ PureShimura.pts L') (p : matrixInProof_4 α *ᵥ J ∈ hermitianDomain L' J') :
    Dt.subsemiringDep ⟨n, L, J, h⟩ ⟨n, L', J', h'⟩ α := by
  refine ⟨(rank_of_isUnit α (IsUnit.of_mul_eq_one _ e)).trans (Fintype.card_fin n), rfl, a, fun x hx => ?_⟩
  change matrixInProof_4 α *ᵥ x ∈ hermitianDomain L' J'
  rw [hermitianDomain, connectedComponentIn_eq p]
  have s : (matrixInProof_4 α).mulVec '' PureShimura.pts L ⊆ PureShimura.pts L' := by rintro _ ⟨v, m, rfl⟩; exact (a.existsEncArr e).1.pts (a.existsEncArr e).2 m
  exact connectedComponentIn_mono _ s (ContinuousOn.image_connectedComponentIn_subset (f := (matrixInProof_4 α).mulVec)
    (matrixInProof_4 α).mulVecLin.continuous_of_finiteDimensional.continuousOn h ⟨x, hx, rfl⟩)

theorem lieInProof_8 {e e' : FlipCondition n ℚ} (i : e * e' = 1) {β : Matrix (Fin n) (Fin n × Fin n) ℤ}
    (h : ∀ k p, (β k p : ℚ) = (e' * matrixInProof_20 L ℚ * (e ⊗ₖ e)) k p) : ∃ L', matrixInProof_20 L' ℤ = β ∧ IsAlgebraicAffineHeightCondition L L' e' := by
  obtain ⟨c, hc⟩ : ∃ c : Fin n → FlipCondition n ℤ, ∀ i k j, c i k j = β k (i, j) := ⟨fun i => of fun k j => β k (i, j), fun _ _ _ => rfl⟩
  have c2 : ∀ i, (c i).map (Int.cast : ℤ → ℚ) = e' * (ad L ℚ (e *ᵥ Pi.single i 1) * e) := fun i => Matrix.ext fun k j => by
    rw [map_apply, hc, h, Matrix.mul_assoc, mul_apply, mul_apply]
    simp only [singleEqMatrix_7]
  have smImpl : ∀ x : MatrixMvPolynomialCondition n ℚ, ∑ i, x i • (c i).map (Int.cast : ℤ → ℚ) = e' * (ad L ℚ (e *ᵥ x) * e) := fun x => by
    rw [congrArg e.mulVec (pi_eq_sum_univ' x)]
    simp only [matrixIdentity_13, map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, c2]
  have hw : ∀ i j, (fun a => (c i a j : ℚ)) = e' *ᵥ ad L ℚ (e *ᵥ Pi.single i 1) *ᵥ e *ᵥ Pi.single j 1 := fun i j => by
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← c2, mulVec_single_one]; rfl
  have k : ∀ X, e * (e' * X) = X := fun X => by rw [← mul_assoc, i, one_mul]
  refine ⟨⟨c, fun i j a => ?_, fun i j => Matrix.map_injective (Int.cast_injective (α := ℚ)) ?_⟩, Matrix.ext fun k p => hc _ _ _, fun x => ?_⟩
  · have := hw i j
    rw [mulVecDotProductEq, mulVec_neg, ← hw] at this
    exact_mod_cast show (c i a j : ℚ) = -(c j a i : ℚ) from congrFun this a
  · have s : (∑ a, c i a j • c a).map (Int.cast : ℤ → ℚ) = ∑ a, (c i a j : ℚ) • (c a).map (Int.cast : ℤ → ℚ) :=
      Matrix.ext fun p q => by simp only [map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
    have t : (c i * c j - c j * c i).map (Int.cast : ℤ → ℚ) = (c i).map (Int.cast : ℤ → ℚ) * (c j).map (Int.cast : ℤ → ℚ) -
        (c j).map (Int.cast : ℤ → ℚ) * (c i).map (Int.cast : ℤ → ℚ) := Matrix.ext fun p q => by simp [mul_apply]
    refine t.trans (Eq.trans ?_ (s.trans (smImpl _)).symm)
    rw [hw, mulVec_mulVec _ e, ‹e * e' = 1›, one_mulVec, mulIdentity_3, c2, c2]
    simp only [mul_sub, sub_mul, mul_assoc, k]
  · refine Eq.trans ?_ (congrArg (· * e') (smImpl _)).symm
    rw [mulVec_mulVec, i, one_mulVec, mul_assoc, mul_assoc, i, mul_one]

theorem fromBlocksEqPow (h : (isKillingDistinct L ℝ).det ≠ 0) {K : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} {d : ℝ} (hK : (isKillingDistinct L ℝ ⊗ₖ isKillingDistinct L ℝ) * K = d • 1) :
    (fromBlocks 0 (-(K * (matrixInProof_20 L ℝ)ᵀ * isKillingDistinct L ℝ)) (d • matrixInProof_20 L ℝ) 0 * fromBlocks 0 (-(K * (matrixInProof_20 L ℝ)ᵀ * isKillingDistinct L ℝ)) (d • matrixInProof_20 L ℝ) 0).trace =
      2 * d ^ 2 * n := by
  obtain ⟨M, m⟩ : ∃ M, M * isKillingDistinct L ℝ = 1 := ⟨_, nonsing_inv_mul _ h.isUnit⟩
  obtain rfl : K = d • (M ⊗ₖ M) := by
    rw [← Matrix.one_mul K, ← one_kronecker_one, ← m, mul_kronecker_mul, Matrix.mul_assoc, hK, Matrix.mul_smul, Matrix.mul_one]
  have g : ∀ i j i' j', ((matrixInProof_20 L ℝ)ᵀ * isKillingDistinct L ℝ * matrixInProof_20 L ℝ) (i, j) (i', j') =
      -(isKillingDistinct L ℝ * (ad L ℝ (Pi.single i 1) * ad L ℝ (Pi.single i' 1))) j j' := fun i j i' j' => by
    rw [← mul_assoc, ← Matrix.neg_apply, ← neg_mul, ← eq_neg_of_add_eq_zero_left (addEqZero _)]
    simp [ad, matrixInProof_20, mul_apply, Pi.single_apply]
  have g2 : ∀ i i', ∑ j', ∑ j, M j' j * ((matrixInProof_20 L ℝ)ᵀ * isKillingDistinct L ℝ * matrixInProof_20 L ℝ) (i, j) (i', j') = -isKillingDistinct L ℝ i i' := fun i i' => by
    have := traceIdentity (L := L) (R := ℝ) (Pi.single i 1) (Pi.single i' 1)
    rw [single_dotProduct, one_mul, mulVec_single_one, ← Matrix.one_mul (_ * _), ← m, Matrix.mul_assoc] at this
    simp only [g, mul_neg, Finset.sum_neg_distrib]
    exact congrArg Neg.neg this.symm
  have t : ((M ⊗ₖ M) * ((matrixInProof_20 L ℝ)ᵀ * isKillingDistinct L ℝ * matrixInProof_20 L ℝ)).trace = -n := by
    generalize (matrixInProof_20 L ℝ)ᵀ * isKillingDistinct L ℝ * matrixInProof_20 L ℝ = G at g2
    have := congrArg trace m
    rw [trace_one, Fintype.card_fin] at this
    rw [← this]
    simp only [trace, diag, mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, mul_assoc, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i' _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => ?_)
    simp only [← Finset.mul_sum, g2, mul_neg]
  have tb : ∀ (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (B : FlipCondition n ℝ), (fromBlocks A 0 0 B).trace = A.trace + B.trace := fun A B => by
    simp [trace]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, tb]
  rw [trace_mul_comm (d • matrixInProof_20 L ℝ)]
  simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, trace_neg, trace_smul, Matrix.mul_assoc, smul_eq_mul] at t ⊢
  rw [t]; ring

theorem matrixLeN_3 (s3Impl : SiegelModularVarieties.NumberFieldIndepConditionCondition) (cardGt : SiegelModularVarieties.NumberFieldFinrankCondition_7) (n : ℕ) (Δ : ℤ) {c : ℝ} (hc : 0 < c) : ∃ N : ℕ, ∀ D : Dt, D.n = n → (isKillingDistinct D.L ℤ).det = Δ →
    ∀ P y, D.KillingFormToSubmoduleCondition P c y → ∀ i j, |(P⁻¹.1 * matrixInProof_20 D.L ℤ * (P.1 ⊗ₖ P.1)) i j| ≤ N := by
  have m0 : 0 < min c (c ^ 2) := by positivity
  obtain ⟨C, H⟩ := mulBoundInProof cardGt ((Fin n × Fin n) ⊕ Fin n) m0
  obtain ⟨N, hN⟩ := exists_nat_ge (C * (|2 * ((Δ ^ n * Δ ^ n : ℤ) : ℝ) ^ 2 * n| + 1))
  refine ⟨N, ?_⟩
  rintro D rfl rfl P y ⟨hy, χ, w⟩ i j
  have kroneckerMapEqTrace : matrixInProof_33 (isKillingDistinct D.L ℤ) = isKillingDistinct D.L ℝ := by ext; simp [matrixInProof_33, isKillingDistinct]
  have kkImpl : ∀ A : FlipCondition D.n ℤ, matrixInProof_33 (A ⊗ₖ A) = matrixInProof_33 A ⊗ₖ matrixInProof_33 A := fun A => by ext; simp [matrixInProof_33]
  obtain ⟨d, K', d1, d0, hK⟩ : ∃ (d : ℤ) (K' : Matrix _ _ ℤ), d = (isKillingDistinct D.L ℤ).det ^ D.n * (isKillingDistinct D.L ℤ).det ^ D.n ∧ d ≠ 0 ∧
      (isKillingDistinct D.L ℝ ⊗ₖ isKillingDistinct D.L ℝ) * matrixInProof_33 K' = (d : ℝ) • 1 :=
    ⟨(isKillingDistinct D.L ℤ ⊗ₖ isKillingDistinct D.L ℤ).det, adjugate (isKillingDistinct D.L ℤ ⊗ₖ isKillingDistinct D.L ℤ), by rw [det_kronecker, Fintype.card_fin], by
      have : (isKillingDistinct D.L ℤ).det ≠ 0 := fun e => detNeZero (R := ℝ) D.mem (by rw [← kroneckerMapEqTrace, matrixInProof_33, ← Int.cast_det, e, Int.cast_zero])
      rw [det_kronecker]; positivity, by
      rw [← kroneckerMapEqTrace, ← kkImpl, ← matrixIdentity_141, mul_adjugate]
      generalize (isKillingDistinct D.L ℤ ⊗ₖ isKillingDistinct D.L ℤ).det = e
      ext a b; simp only [matrixInProof_33, map_apply, Matrix.smul_apply, one_apply, smul_eq_mul]; split_ifs <;> simp⟩
  obtain ⟨A, hA⟩ : ∃ A, A = fromBlocks 0 (-(K' * (matrixInProof_20 D.L ℤ)ᵀ * isKillingDistinct D.L ℤ)) (d • matrixInProof_20 D.L ℤ) 0 := ⟨_, rfl⟩
  have eA : matrixInProof_33 A = fromBlocks 0 (-(matrixInProof_33 K' * (matrixInProof_20 D.L ℝ)ᵀ * isKillingDistinct D.L ℝ)) ((d : ℝ) • matrixInProof_20 D.L ℝ) 0 := by
    rw [hA, ← kroneckerMapEqTrace]; ext (a | a) (b | b) <;> simp [matrixInProof_33, matrixInProof_20, mul_apply, -zsmul_eq_mul]
  rw [← d1, ← fromBlocksEqPow (detNeZero D.mem) hK, ← eA] at hN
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
      rw [eA]
      simp only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, a1, a2]) (by positivity) ((le_abs_self _).trans (lt_add_one _).le) (.inr i) (.inl j)).trans hN
  simp only [hA, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_apply₂₁,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at this
  rw [← Int.cast_abs, ← Int.cast_natCast, Int.cast_le, abs_mul] at this
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d0)).trans this


theorem ptsIdentity (fractionRingAlgebraMap : SiegelModularVarieties.SubmoduleIsHomogeneousCondition) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) (s3Impl : SiegelModularVarieties.NumberFieldIndepConditionCondition) (cardGt : SiegelModularVarieties.NumberFieldFinrankCondition_7) (n : ℕ) (Δ : ℤ) : ∃ 𝒟 : Set (LieLattice n × MatrixMvPolynomialCondition n ℝ), 𝒟.Finite ∧
    ∀ (L : LieLattice n) J (h : J ∈ pts L), (isKillingDistinct L ℤ).det = Δ →
      ∃ p ∈ 𝒟, ∃ (h' : p.2 ∈ pts p.1) (κ : memPts n), Dt.subsemiringDep ⟨n, L, J, h⟩ ⟨n, p.1, p.2, h'⟩ (algebraMapIffMul κ) := by
  obtain ⟨c, hc, H⟩ := castRingHomIdentity fractionRingAlgebraMap l2Impl n
  obtain ⟨N, hN⟩ := matrixLeN_3 s3Impl cardGt n Δ hc
  choose! y hy using fun (L : LieLattice n) (h : (pts L).Nonempty) => h
  have f : {L : LieLattice n | (pts L).Nonempty ∧ ∀ i j, |matrixInProof_20 L ℤ i j| ≤ N}.Finite := Set.Finite.of_finite_image (f := fun L => matrixInProof_20 L ℤ)
    ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-N : ℤ) N).subset
      (Set.image_subset_iff.2 fun L u i j => abs_le.1 (u.2 i j))) (by
      rintro ⟨c, _, _⟩ - ⟨c', _, _⟩ - e
      obtain rfl : c = c' := funext fun i => Matrix.ext fun k j => congrFun₂ e k (i, j)
      rfl)
  refine ⟨_, f.biUnion fun L u => (existsRangeAtTop (hy L u.1)).image (Prod.mk L), fun L J h d => ?_⟩
  have m : J ∈ Dt.X ⟨n, L, J, h⟩ := mem_connectedComponentIn h
  obtain ⟨P, χ, w⟩ := H _ (TorCondition.posDefInProof m)
  obtain ⟨L', e, a⟩ := lieInProof_8 (L := L) (idealIdentityIdentity (R := ℚ) P).1 (β := P⁻¹.1 * matrixInProof_20 L ℤ * (P.1 ⊗ₖ P.1)) fun k p => by
    simp only [mul_apply, matrixInProof_20, of_apply, map_apply, kroneckerMap_apply, Int.cast_sum, Int.cast_mul, Int.cast_id]
  have i := (idealIdentityIdentity (R := ℚ) P).2
  have p := (a.existsEncArr i).1.pts (a.existsEncArr i).2 h
  obtain ⟨Y, -, z, z1Impl, z2Impl, powMemAddSubmonoid⟩ := aevalIff_3 (hy L' ⟨_, p⟩) p
  exact ⟨(L', z), Set.mem_biUnion (x := L') ⟨⟨_, p⟩, e ▸ hN ⟨n, L, J, h⟩ rfl d P J ⟨m, χ, w⟩⟩ ⟨z, ⟨z1Impl, z2Impl⟩, rfl⟩, z1Impl, P⁻¹,
    a.topEqAlg i h z1Impl (powMemAddSubmonoid ▸ expMembership Y (mem_connectedComponentIn z1Impl))⟩

theorem totalDegreeLeCard_3 (ℓ : ℕ) [Fact ℓ.Prime] {J₀} (h₀ : J₀ ∈ pts L) (g : FlipCondition n ℚ_[ℓ]) (u : IsUnit g) (a : MvPolynomialIsHomogeneousCondition L g) : ∃ (L' : LieLattice n) (J : MatrixMvPolynomialCondition n ℝ)
    (h : J ∈ pts L') (e : ℕ) (A A' : FlipCondition n ℤ) (α : FlipCondition n ℚ), Dt.subsemiringDep ⟨n, L, J₀, h₀⟩ ⟨n, L', J, h⟩ α ∧ (isKillingDistinct L' ℤ).det = (isKillingDistinct L ℤ).det ∧
      A.map (Int.cast : ℤ → ℚ) = (ℓ ^ e : ℚ) • α ∧ A'.map (Int.cast : ℤ → ℚ) = (ℓ ^ e : ℚ) • α⁻¹ ∧
      (∀ i k, ‖(α.map Rat.cast * g⁻¹ : FlipCondition n ℚ_[ℓ]) i k‖ ≤ 1) ∧ ∀ i k, ‖(g * α⁻¹.map Rat.cast : FlipCondition n ℚ_[ℓ]) i k‖ ≤ 1 := by
  have i := mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 u)
  obtain ⟨e, e', j, s, s', b, b'⟩ := weierstrassPIdentity i
  replace b := normIffSubalgebra.1 b
  replace b' := normIffSubalgebra.1 b'
  have j' := mul_eq_one_comm.1 j
  choose β hβ using fun k p => xEqZ (sMembership_19 (L := L) (T := 0) s s' (.inl (k, p))) (by
    have := sMembership_19 (L := L) (T := 0) b b' (.inl (k, p))
    rwa [mulIdentity_435 a (mul_eq_one_comm.1 i) (by ext; simp [mulVec, dotProduct]), ← mapMatrixIdentity_19] at this)
  obtain ⟨L', -, a'⟩ := lieInProof_8 (L := L) j (β := of β) fun k p => (hβ k p).symm
  have p := (a'.existsEncArr j').1.pts (a'.existsEncArr j').2 h₀
  have dg : ‖g.det‖ = 1 := by
    have := congrArg det (a.isKillingDistinct i)
    rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (detNeZero h₀)] at this
    rcases mul_self_eq_one_iff.1 this with v | v <;> simp [v]
  have dq : ∀ X : FlipCondition n ℚ, (idealEqFinrank ℚ_[ℓ] X).det = (X.det : ℚ) := fun X => ((Rat.castHom ℚ_[ℓ]).map_det X).symm
  obtain ⟨z, hz⟩ := xEqZ (detMemS_6 s) (by
    have : ‖_‖ ≤ 1 := detMemS_6 b
    rwa [det_mul, norm_mul, dg, one_mul, dq] at this)
  obtain ⟨z', hz'⟩ := xEqZ (detMemS_6 s') (by
    have : ‖_‖ ≤ 1 := detMemS_6 b'
    rwa [det_mul, norm_mul, det_nonsing_inv, Ring.inverse_eq_inv, norm_inv, dg, inv_one, mul_one, dq] at this)
  have ex : ∀ X : FlipCondition n ℚ, subalgebraInProof (subringInProof_37 ℓ) X → ∀ᶠ m : ℕ in Filter.atTop, ∃ A : FlipCondition n ℤ, A.map (Int.cast : ℤ → ℚ) = (ℓ ^ m : ℚ) • X := fun X h => by
    choose k w hw using h
    filter_upwards [Filter.eventually_all.2 fun p => Filter.eventually_all.2 fun q => Filter.eventually_ge_atTop (k p q)] with m hm
    refine ⟨of fun p q => ℓ ^ (m - k p q) * w p q, Matrix.ext fun p q => ?_⟩
    rw [map_apply, of_apply, Int.cast_mul, ← hw, Int.cast_pow, Int.cast_natCast, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hm p q)]
    rfl
  obtain ⟨m, ⟨A, hA⟩, A', hA'⟩ := ((ex e' s').and (ex e s)).exists
  refine ⟨L', _, p, m, A, A', e', a'.topEqAlg j' h₀ p (mem_connectedComponentIn p), ?_, hA, ?_⟩
  · have k : ∀ L : LieLattice n, (isKillingDistinct L ℚ).det = (isKillingDistinct L ℤ).det := fun L => by rw [Int.cast_det]; rfl
    have t := congrArg det (a'.isKillingDistinct j')
    have t' := congrArg det j
    rw [det_mul, hz, hz', det_one] at t'
    rw [det_mul, det_mul, det_transpose, hz', k, k] at t
    norm_cast at t t'
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' t' with v | v <;> simpa [v.2]       using t
  · rw [inv_eq_left_inv j]
    exact ⟨hA', b', b⟩
end PureShimura.AdicGaloisImages.C
