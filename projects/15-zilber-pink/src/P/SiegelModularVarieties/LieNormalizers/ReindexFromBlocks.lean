import P.SiegelModularVarieties.LieNormalizers.LieNormalizer
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.PolynomialBounds
open Matrix Complex SiegelModularVarieties Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {R : Type}
abbrev submoduleInProof_53 (g r : ℕ) (R : Type) := Matrix (Fin r) (idealMvPowerSeries_2 g) R
def reindexFromBlocks (a : matrixSymplecticGroup g R) (u v : subringInProof_9 g r R) (w : submoduleInProof_53 g r R) (c S : subalgebraInProof_3 r R) (x : submoduleInProof_53 g r R) (y d : subalgebraInProof_3 r R) : matrixSymplecticGroup (g + r) R :=
  reindex (e3Impl g r) (e3Impl g r) (fromBlocks a (fromCols u v) (fromRows w x) (fromBlocks c S y d))
variable (a a' : matrixSymplecticGroup g R) (u v u' v' : subringInProof_9 g r R) (w w' x x' : submoduleInProof_53 g r R) (c S y d c' S' y' d' : subalgebraInProof_3 r R)
theorem fromBlocksIdentity_25 (p q) : reindexFromBlocks a u v w c S x y d (e3Impl g r p) (e3Impl g r q) =
    fromBlocks a (fromCols u v) (fromRows w x) (fromBlocks c S y d) p q := by
  simp only [reindexFromBlocks, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
theorem aEqB_85 {A B : matrixSymplecticGroup (g + r) R} (h : ∀ p q, A (e3Impl g r p) (e3Impl g r q) = B (e3Impl g r p) (e3Impl g r q)) : A = B := by
  ext i j
  obtain ⟨p, rfl⟩ := (e3Impl g r).surjective i
  obtain ⟨q, rfl⟩ := (e3Impl g r).surjective j
  exact h p q
theorem iffEmbeddingLikeApplyEqIffEq : reindexFromBlocks a u v w c S x y d = reindexFromBlocks a' u' v' w' c' S' x' y' d' ↔
    a = a' ∧ (u = u' ∧ v = v') ∧ (w = w' ∧ x = x') ∧ c = c' ∧ S = S' ∧ y = y' ∧ d = d' := by
  simp only [reindexFromBlocks, EmbeddingLike.apply_eq_iff_eq, fromBlocks_inj, fromCols_ext_iff, fromRows_ext_iff]
theorem aIdentity_175 (A : matrixSymplecticGroup (g + r) R) : ∃ a u v w c S x y d, A = reindexFromBlocks a u v w c S x y d := by
  obtain ⟨B, rfl⟩ := (reindex (e3Impl g r) (e3Impl g r)).surjective A
  exact ⟨_, _, _, _, _, _, _, _, _, by
    rw [reindexFromBlocks, fromCols_toCols, fromRows_toRows, fromBlocks_toBlocks B.toBlocks₂₂, fromBlocks_toBlocks]⟩
theorem transposeApplyEq : (reindexFromBlocks a u v w c S x y d)ᵀ = reindexFromBlocks aᵀ wᵀ xᵀ uᵀ cᵀ yᵀ vᵀ Sᵀ dᵀ := aEqB_85 fun p q => by
  rw [transpose_apply, fromBlocksIdentity_25, fromBlocksIdentity_25]
  rcases p with p | p | p <;> rcases q with q | q | q <;> rfl
theorem mapApplyCoeffMembershipEq {R' : Type} (f : R → R') : (reindexFromBlocks a u v w c S x y d).map f =
    reindexFromBlocks (a.map f) (u.map f) (v.map f) (w.map f) (c.map f) (S.map f) (x.map f) (y.map f) (d.map f) := aEqB_85 fun p q => by
  rw [map_apply, fromBlocksIdentity_25, fromBlocksIdentity_25]
  rcases p with p | p | p <;> rcases q with q | q | q <;> rfl
theorem coeffMembershipEqA_2 : coeffMembership (reindexFromBlocks a u v w c S x y d) = a := by
  ext (i | i) (j | j)
  exacts [fromBlocksIdentity_25 _ _ _ _ _ _ _ _ _ (.inl (.inl i)) (.inl (.inl j)), fromBlocksIdentity_25 _ _ _ _ _ _ _ _ _ (.inl (.inl i)) (.inl (.inr j)),
    fromBlocksIdentity_25 _ _ _ _ _ _ _ _ _ (.inl (.inr i)) (.inl (.inl j)), fromBlocksIdentity_25 _ _ _ _ _ _ _ _ _ (.inl (.inr i)) (.inl (.inr j))]
variable [CommRing R]
theorem mulEqAdd_100 : reindexFromBlocks a u v w c S x y d * reindexFromBlocks a' u' v' w' c' S' x' y' d' =
    reindexFromBlocks (a * a' + (u * w' + v * x')) (a * u' + (u * c' + v * y')) (a * v' + (u * S' + v * d'))
      (w * a' + (c * w' + S * x')) (w * u' + (c * c' + S * y')) (w * v' + (c * S' + S * d'))
      (x * a' + (y * w' + d * x')) (x * u' + (y * c' + d * y')) (x * v' + (y * S' + d * d')) := aEqB_85 fun p q => by
  rw [Matrix.mul_apply, ← (e3Impl g r).sum_comp, fromBlocksIdentity_25]
  simp only [fromBlocksIdentity_25]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type (α₁ := Fin r)]
  rcases p with p | p | p <;> rcases q with q | q | q <;> rfl
theorem addIdentity_1219 : (1 : matrixSymplecticGroup (g + r) R) = reindexFromBlocks 1 0 0 0 1 0 0 0 1 := by simp [reindexFromBlocks]
theorem addIdentity_806 : J (Fin (g + r)) R = reindexFromBlocks (J (Fin g) R) 0 0 0 0 (-1) 0 1 0 := aEqB_85 fun p q => by
  have h : ∀ p q : Fin g ⊕ Fin r, (1 : Matrix (Fin (g + r)) (Fin (g + r)) R) (finSumFinEquiv p) (finSumFinEquiv q) =
      (1 : Matrix _ _ R) p q := fun p q => by simp only [one_apply, EmbeddingLike.apply_eq_iff_eq]
  rw [← fromBlocks_one] at h
  rw [fromBlocksIdentity_25]
  rcases p with (p | p) | p | p <;> rcases q with (q | q) | q | q
  exacts [rfl, congrArg Neg.neg (h (.inl p) (.inl q)), rfl, (congrArg Neg.neg (h (.inl p) (.inr q))).trans neg_zero,
    h (.inl p) (.inl q), rfl, h (.inl p) (.inr q), rfl,
    rfl, (congrArg Neg.neg (h (.inr p) (.inl q))).trans neg_zero, rfl, congrArg Neg.neg (h (.inr p) (.inr q)),
    h (.inr p) (.inl q), rfl, h (.inr p) (.inr q), rfl]
theorem lowIff_3 : (∀ j, reindexFromBlocks a u v w c S x y d *ᵥ low R g j = low R g j) ↔ u = 0 ∧ c = 1 ∧ y = 0 := by
  have h : ∀ (A : matrixSymplecticGroup (g + r) R) j p, (A *ᵥ low R g j) (e3Impl g r p) = A (e3Impl g r p) (e3Impl g r (.inr (.inl j))) :=
    fun A j p => congrFun (mulVec_single_one A _) _
  have h1 : ∀ j, reindexFromBlocks a u v w c S x y d *ᵥ low R g j = low R g j ↔ ∀ p,
      (reindexFromBlocks a u v w c S x y d *ᵥ low R g j) (e3Impl g r p) = (reindexFromBlocks 1 0 0 0 1 0 0 0 1 *ᵥ low R g j) (e3Impl g r p) := fun j => by
    rw [← addIdentity_1219, one_mulVec, funext_iff, (e3Impl g r).surjective.forall]
  simp only [h1, h, fromBlocksIdentity_25]
  refine ⟨fun h => ⟨Matrix.ext fun i j => h j (.inl i), Matrix.ext fun i j => h j (.inr (.inl i)),
    Matrix.ext fun i j => h j (.inr (.inr i))⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩ j (p | p | p) <;> rfl
theorem symplecticGroupIff (α : matrixSymplecticGroup (g + r) R) : (α ∈ symplecticGroup (Fin (g + r)) R ∧ ∀ j, α *ᵥ low R g j = low R g j) ↔
    ∃ a ∈ symplecticGroup (Fin g) R, ∃ v S, Sᵀ = S + vᵀ * J (Fin g) R * v ∧
      α = reindexFromBlocks a 0 v (-(vᵀ * J (Fin g) R * a)) 1 S 0 0 1 := by
  simp only [SymplecticGroup.mem_iff']
  constructor
  · obtain ⟨a, u, v, w, c, S, x, y, d, rfl⟩ := aIdentity_175 α
    rintro ⟨h, h'⟩
    obtain ⟨rfl, rfl, rfl⟩ := (lowIff_3 ..).1 h'
    simp only [addIdentity_806, transposeApplyEq, mulEqAdd_100, iffEmbeddingLikeApplyEqIffEq, transpose_zero, transpose_one, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add, neg_eq_zero, neg_inj] at h
    obtain ⟨h1, -, ⟨rfl, h2⟩, -, rfl, -, h3⟩ := h
    simp only [transpose_zero, transpose_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
      neg_zero, add_zero] at h1 h2 h3
    refine ⟨a, h1, v, S, ?_, by rw [eq_neg_of_add_eq_zero_right h2]⟩
    rw [← add_assoc, add_neg_eq_zero] at h3
    rw [← h3, add_comm]
  · rintro ⟨a, h, v, S, hS, rfl⟩
    refine ⟨?_, (lowIff_3 ..).2 ⟨rfl, rfl, rfl⟩⟩
    simp [addIdentity_806, transposeApplyEq, mulEqAdd_100, iffEmbeddingLikeApplyEqIffEq, h, hS, J_transpose, Matrix.mul_assoc aᵀ _ v]
theorem mulIdentity_1408 : (vᵀ * J (Fin g) R * v)ᵀ = -(vᵀ * J (Fin g) R * v) := by
  simp only [transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
end
theorem mulMembershipEqMul_2 {R : Type} [Field R] (γ : matrixSymplecticGroup g R) (b : subringInProof_9 g r R) (c : subalgebraInProof_3 r R) : mulMembership γ b c =
  reindexFromBlocks γ 0 b (-(bᵀ * J (Fin g) R * γ)) 1 (c - (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b)) 0 0 1 := rfl
theorem subringEqFromBlocks_3 {R : Type} [Field R] (t : R) (a : matrixSymplecticGroup g R) (v : subringInProof_9 g r R) (S : subalgebraInProof_3 r R) : analyticAtIdentity t a v S =
  reindexFromBlocks a 0 v (-(vᵀ * J (Fin g) R)) (-t • 1) S 0 0 (t • 1) := rfl
theorem castInProof_42 {k : Type} (v : subringInProof_9 g r ℤ) (X : Matrix (idealMvPowerSeries_2 g) k ℤ) : (vᵀ * J (Fin g) ℤ * X).map (Int.cast : ℤ → ℚ) =
    (v.map (Int.cast : ℤ → ℚ))ᵀ * J (Fin g) ℚ * X.map (Int.cast : ℤ → ℚ) := by
  have hJImpl : (J (Fin g) ℤ).map (Int.castRingHom ℚ) = J (Fin g) ℚ := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [← hJImpl]
  exact (Matrix.map_mul (f := Int.castRingHom ℚ)).trans
    (congrArg (· * X.map (Int.castRingHom ℚ)) (Matrix.map_mul (f := Int.castRingHom ℚ)))
theorem derivationEqMulMembership_3 (a : matrixSymplecticGroup g ℤ) (v : subringInProof_9 g r ℤ) (S : subalgebraInProof_3 r ℤ) : derivationInProof (reindexFromBlocks a 0 v (-(vᵀ * J (Fin g) ℤ * a)) 1 S 0 0 1) =
    mulMembership (derivationInProof a) (v.map Int.cast) ((2 : ℚ)⁻¹ • (S + S + vᵀ * J (Fin g) ℤ * v).map Int.cast) := by
  rw [derivationInProof, mapApplyCoeffMembershipEq, mulMembershipEqMul_2, Matrix.map_neg _ Int.cast_neg, castInProof_42, Matrix.map_add _ Int.cast_add,
    Matrix.map_add _ Int.cast_add, castInProof_42]
  simp only [Matrix.map_zero _ Int.cast_zero, Matrix.map_one _ Int.cast_zero Int.cast_one]
  congr 1
  module

theorem charZeroSymplecticGroup : CharZeroSymplecticGroupCondition := by
  intro g r
  have h1 : ∀ (R : Type) [Field R] [CharZero R] (α : matrixSymplecticGroup (g + r) R),
      (α ∈ symplecticGroup (Fin (g + r)) R ∧ ∀ j, α *ᵥ low R g j = low R g j) ↔
      ∃ γ ∈ symplecticGroup (Fin g) R, ∃ b c, c.IsSymm ∧ α = mulMembership γ b c := fun R _ _ α => by
    rw [symplecticGroupIff]
    refine exists_congr fun γ => and_congr_right' (exists_congr fun b => ⟨?_, ?_⟩)
    · rintro ⟨S, h, rfl⟩
      refine ⟨S + (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b), ?_, by rw [mulMembershipEqMul_2, add_sub_cancel_right]⟩
      rw [IsSymm, transpose_add, transpose_smul, mulIdentity_1408, h]
      module
    · rintro ⟨c, h, rfl⟩
      refine ⟨_, ?_, mulMembershipEqMul_2 γ b c⟩
      rw [transpose_sub, transpose_smul, mulIdentity_1408, h.eq]
      module
  refine ⟨fun R _ _ => ⟨h1 R, by simp [mulMembershipEqMul_2, addIdentity_1219], fun γ hγ b c => ?_⟩, ?_, fun γ hγ => ?_, fun γ b x hx => ?_⟩
  · have j0Impl := SymplecticGroup.mem_iff'.1 hγ
    have j1Impl : γᵀ * (J (Fin g) R * γ) = J (Fin g) R := by rwa [← Matrix.mul_assoc]
    have j2Impl : ∀ {k : Type} (X : Matrix (idealMvPowerSeries_2 g) k R), γᵀ * (J (Fin g) R * (γ * X)) = J (Fin g) R * X := fun X => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, j0Impl]
    refine ⟨coeffMembershipEqA_2 .., fun γ' b' c' => ?_, fun t a v S ha => ?_⟩
    · simp only [mulMembershipEqMul_2, mulEqAdd_100, bkImpl, transpose_add, transpose_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.neg_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, j2Impl, add_zero, zero_add]
      congr 1 <;> module
    · have hu := SymplecticGroup.symplectic_det hγ
      have a1 : γ * a * γ⁻¹ * γ = γ * a := nonsing_inv_mul_cancel_right _ _ hu
      generalize γ * a * γ⁻¹ = a' at a1 ⊢
      have a2 : a'ᵀ * J (Fin g) R = -(J (Fin g) R * a') := by
        have u1 := (isUnit_iff_isUnit_det _).2 hu
        refine u1.mul_left_inj.1 (((isUnit_transpose _).2 u1).mul_right_inj.1 ?_)
        rw [neg_mul, mul_neg, Matrix.mul_assoc (J _ _), a1, j2Impl, Matrix.mul_assoc, ← Matrix.mul_assoc γᵀ,
          ← transpose_mul, a1, transpose_mul, Matrix.mul_assoc, j1Impl]
        exact eq_neg_of_add_eq_zero_left ha
      have a3 : ∀ {k : Type} (X : Matrix (idealMvPowerSeries_2 g) k R), a'ᵀ * (J (Fin g) R * X) = -(J (Fin g) R * (a' * X)) := fun X => by
        rw [← Matrix.mul_assoc, a2, Matrix.neg_mul, Matrix.mul_assoc]
      simp only [mulMembershipEqMul_2, subringEqFromBlocks_3, mulEqAdd_100, bkImpl, transpose_add, transpose_sub, transpose_smul, transpose_mul,
        Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, j1Impl, a3, a1, add_zero,
        zero_add]
      congr 1 <;> module
  · refine ⟨⟨⟨⟨{γ | baseVarInProof γ}, fun {γ δ} h h' j => ?_⟩, fun j => one_mulVec _⟩, fun {γ} h j => ?_⟩, fun _ => Iff.rfl⟩
    · rw [Submonoid.coe_mul, ← mulVec_mulVec, h', h]
    · conv_lhs => rw [← h j, mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel]
      exact one_mulVec _
  · obtain ⟨a, ha, v, S, hS, e⟩ := (symplecticGroupIff γ.1).1 ⟨γ.2, hγ⟩
    have e' := e ▸ derivationEqMulMembership_3 a v S
    refine ⟨(h1 ℚ _).2 ⟨_, ?_, _, _, IsSymm.smul (IsSymm.map ?_ _) _, e'⟩, ⟨a, ha⟩, v, _, by rw [e, coeffMembershipEqA_2], e'⟩
    · have hJImpl : (J (Fin g) ℤ).map (Int.castRingHom ℚ) = J (Fin g) ℚ := by
        ext (i | i) (j | j) <;> simp [J, one_apply]
      have := congrArg (·.map (Int.castRingHom ℚ)) (SymplecticGroup.mem_iff'.1 ha)
      simp only [Matrix.map_mul, hJImpl] at this
      exact SymplecticGroup.mem_iff'.2 this
    · rw [IsSymm, transpose_add, transpose_add, mulIdentity_1408, hS]
      abel
  · obtain ⟨K, hK⟩ : ∃ K, K = bᵀ * J (Fin g) ℤ * b := ⟨_, rfl⟩
    have k1Impl : ∀ i j, K j i = -K i j := fun i j => congrFun (congrFun (hK ▸ mulIdentity_1408 b : Kᵀ = -K) i) j
    let n : Fin r → Fin r → ℤ := fun i j => -round (x i j + K i j / 2)
    let S : subalgebraInProof_3 r ℤ := of fun i j => if i ≤ j then n i j else n j i + K j i
    obtain ⟨p1, p2⟩ := (symplecticGroupIff _).2 ⟨γ.1, γ.2, b, S, Matrix.ext fun i j => by
      rw [← hK]
      show (if j ≤ i then n j i else n i j + K i j) = (if i ≤ j then n i j else n j i + K j i) + K i j
      have := k1Impl i j
      split_ifs with a1 a2 a2
      · obtain rfl := le_antisymm a1 a2
        omega
      · omega
      · rfl
      · exact absurd (le_of_not_ge a1) a2, rfl⟩
    refine ⟨⟨_, p1⟩, p2, _, derivationEqMulMembership_3 _ b S, fun i j => ?_⟩
    rw [← hK]
    simp only [S, n, Matrix.smul_apply, map_apply, Matrix.add_apply, of_apply, smul_eq_mul]
    split_ifs
    · convert abs_sub_round (x i j + K i j / 2) using 2
      push_cast
      ring
    · rw [k1Impl j i, ← hx.apply i j]
      convert abs_sub_round (x j i + K j i / 2) using 2
      push_cast
      ring

end OptimalSubvarieties.PolynomialBounds
