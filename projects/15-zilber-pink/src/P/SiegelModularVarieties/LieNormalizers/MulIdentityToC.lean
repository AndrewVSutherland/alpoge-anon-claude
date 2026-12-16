import P.SiegelModularVarieties.LieNormalizers.LieNormalizer

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.GrpOverDetCondition.T
open Matrix Complex SiegelModularVarieties
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g r : ℕ}

theorem toCIdentity (A B : matrixSymplecticGroup G ℚ) : toC (A * B) = toC A * toC B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem toCEqOne : toC (1 : matrixSymplecticGroup G ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem mulIdentity_12 (A B : matrixSymplecticGroup G ℤ) : derivationInProof (A * B) = derivationInProof A * derivationInProof B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem oneIdentity_5 : derivationInProof (1 : matrixSymplecticGroup G ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem arithmeticActionEqEval (T : Pt G) : castToBlocks 1 T = T := by
  rw [castToBlocks, show (1 : matrixSymplecticGroup G ℚ).map (Rat.cast : ℚ → ℂ) = fromBlocks 1 0 0 1 from toCEqOne.trans fromBlocks_one.symm,
    toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  simp
theorem pNeNatDegree_2 {M : Type} [Monoid M] {a b : M} (h : b * a = 1) (A : M) : b * (a * A * b) * a = A := by
  rw [← mul_assoc, ← mul_assoc, h, one_mul, mul_assoc, h, mul_one]
theorem coeffMemW {M : Type} [Monoid M] {a b : M} (h : b * a = 1) (A B : M) : a * A * b * (a * B * b) = a * (A * B) * b := by
  rw [mul_assoc (a * A), ← mul_assoc b, ← mul_assoc b, h, one_mul, ← mul_assoc, mul_assoc a]

theorem mulMemU_2 {K : Type} [Field K] {s : Set (matrixSymplecticGroup G K)} {U : Submodule K (matrixSymplecticGroup G K)} (a b : matrixSymplecticGroup G K)
    (h : ∀ A ∈ s, a * A * b ∈ U) {X : matrixSymplecticGroup G K} (hX : X ∈ Submodule.span K s) : a * X * b ∈ U :=
  (Submodule.span_le (p := U.comap (LinearMap.mulLeftRight K (a, b)))).2 h hX

theorem toCMemIntegralBound_5 {𝔩 lieInProof_138 : Lie G} {a b : matrixSymplecticGroup G ℚ} (h : ∀ A ∈ 𝔩, a * A * b ∈ lieInProof_138) {X : matrixSymplecticGroup G ℂ} (hX : X ∈ integralBound 𝔩) :
    toC a * X * toC b ∈ integralBound lieInProof_138 := mulMemU_2 _ _ (by
  rintro _ ⟨A, hA, rfl⟩
  exact Submodule.subset_span ⟨_, h A hA, by rw [toCIdentity, toCIdentity]⟩) hX

theorem mulIdentity_446 {α : matrixSymplecticGroup (g + r) ℚ} (h : mapMatrixIdentity_2 α) : mapMatrixIdentity_2 α⁻¹ ∧ α * α⁻¹ = 1 ∧ α⁻¹ * α = 1 := by
  have h1 := SymplecticGroup.symplectic_det h.1
  refine ⟨⟨?_, fun j => ?_⟩, mul_nonsing_inv _ h1, nonsing_inv_mul _ h1⟩
  · exact SymplecticGroup.coe_inv' (⟨α, h.1⟩ : symplecticGroup (Fin (g + r)) ℚ) ▸ Subtype.property _
  · conv_lhs => rw [← h.2 j, mulVec_mulVec, nonsing_inv_mul _ h1, one_mulVec]

theorem mulVecMulVecMulVecSmul {α A : matrixSymplecticGroup (g + r) ℚ} (h : mapMatrixIdentity_2 α) (hA : LowLieCondition A) : LowLieCondition (α * A * α⁻¹) := by
  obtain ⟨h1, h2, -⟩ := mulIdentity_446 h
  obtain ⟨h3, c, h4⟩ := hA
  refine ⟨?_, c, fun j => by rw [← mulVec_mulVec, ← mulVec_mulVec, h1.2, h4, mulVec_smul, h.2]⟩
  have h5 := SymplecticGroup.mem_iff'.1 h.1
  have h6Impl : αᵀ * J (Fin (g + r)) ℚ = J (Fin (g + r)) ℚ * α⁻¹ := by
    conv_rhs => rw [← h5, mul_assoc, h2, mul_one]
  have h7 : J (Fin (g + r)) ℚ * α = α⁻¹ᵀ * J (Fin (g + r)) ℚ := by
    conv_rhs => rw [← h5, mul_assoc, ← mul_assoc, ← transpose_mul, h2, transpose_one, one_mul]
  have h8Impl := congrArg (fun X => α⁻¹ᵀ * X * α⁻¹) h3
  simp only [mul_add, add_mul, mul_zero, zero_mul] at h8Impl
  rw [SubringIsHomogeneousOneData, transpose_mul, transpose_mul, mul_assoc, mul_assoc, h6Impl, ← mul_assoc (J _ _), ← mul_assoc (J _ _), h7, ← h8Impl]
  simp only [mul_assoc]

theorem overEqLift {A : matrixSymplecticGroup G ℂ} (h : A.det ≠ 0) (B : Matrix (idealMvPowerSeries_2 G) (Fin G) ℂ) : A⁻¹ * (A * B) = B ∧ A * (A⁻¹ * B) = B := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ h.isUnit, mul_nonsing_inv _ h.isUnit, Matrix.one_mul]
  exact ⟨rfl, rfl⟩

theorem matrixIdentity_644 {T T' : Pt (g + r)} (h : (vEqZero T).det ≠ 0) (h' : (vEqZero T').det ≠ 0) {a : matrixSymplecticGroup (g + r) ℂ}
    (H : grImpl T' * a = a * grImpl T) : ∃ Y : Pt (g + r), a * matrixInProof_37 T = matrixInProof_37 T' * Y := by
  have h1 : ∀ T : Pt (g + r), matrixInProof_37 T = vEqZero T * fromRows (1 : Pt (g + r)) (0 : Pt (g + r)) := fun T => by
    rw [vEqZero, fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero]
  have h2 : grImpl T * matrixInProof_37 T = I • matrixInProof_37 T := by
    rw [grImpl, h1, Matrix.mul_assoc, (overEqLift h _).1, Matrix.mul_assoc, ← Matrix.mul_smul]
    congr 1
    ext (i | i) j <;> simp [fromBlocks_mul_fromRows]
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (idealMvPowerSeries_2 (g + r)) (Fin (g + r)) ℂ, a * matrixInProof_37 T = vEqZero T' * Y := ⟨_, (overEqLift h' _).2.symm⟩
  have h3 : (fromBlocks (I • 1) 0 0 (-I • 1) : matrixSymplecticGroup (g + r) ℂ) * Y = I • Y := by
    have := congrArg (· * matrixInProof_37 T) H
    simp only [Matrix.mul_assoc] at this
    rw [h2, Matrix.mul_smul, hY, grImpl, Matrix.mul_assoc, (overEqLift h' _).1, Matrix.mul_assoc,
      ← Matrix.mul_smul] at this
    rw [← (overEqLift h' (I • Y)).1, ← this, (overEqLift h' _).1]
  refine ⟨Y.toRows₁, ?_⟩
  have h4 : Y.toRows₂ = 0 := by
    rw [← fromRows_toRows Y, fromBlocks_mul_fromRows] at h3
    ext i j
    have := congrFun (congrFun h3 (.inr i)) j
    simpa [neg_eq_iff_add_eq_zero, ← two_mul] using this
  rw [hY, h1, Matrix.mul_assoc, fromRows_mul, Matrix.one_mul, Matrix.zero_mul, ← h4, fromRows_toRows]

theorem minpolyIdentityLeFinrank {T T' : Pt (g + r)} (h : (vEqZero T).det ≠ 0) (h' : (vEqZero T').det ≠ 0) {a b : matrixSymplecticGroup (g + r) ℚ} (differentiableOnIdentity : a * b = 1)
    (H : grImpl T' * toC a = toC a * grImpl T) (H' : grImpl T * toC b = toC b * grImpl T') {𝔩 lieInProof_138 : Lie (g + r)}
    (hl : ∀ A ∈ lieInProof_138, b * A * a ∈ 𝔩) : minpolyIdentity lieInProof_138 T' ≤ minpolyIdentity 𝔩 T := by
  obtain ⟨Y, hY⟩ := matrixIdentity_644 h h' H
  obtain ⟨Y', hY'⟩ := matrixIdentity_644 h' h H'
  obtain ⟨k, hk⟩ : ∃ k : Pt (g + r), matrixInProof_36 T' * toC a = k * matrixInProof_36 T := by
    have h1 : matrixInProof_36 T' * toC a * matrixInProof_37 T = 0 := by
      rw [Matrix.mul_assoc, hY, ← Matrix.mul_assoc, matrixInProof_36, matrixInProof_37, fromCols_mul_fromRows]; simp
    generalize matrixInProof_36 T' * toC a = M at h1
    refine ⟨M.toCols₁, ?_⟩
    rw [← fromCols_toCols M, matrixInProof_37, fromCols_mul_fromRows, Matrix.mul_one] at h1
    rw [matrixInProof_36, mul_fromCols, Matrix.mul_one, Matrix.mul_neg, ← eq_neg_of_add_eq_zero_right h1, fromCols_toCols]
  refine le_trans (Submodule.finrank_mono (Submodule.span_le.2 ?_))
    (Submodule.finrank_map_le (LinearMap.mulLeftRight ℂ (k, Y')) _)
  rintro _ ⟨A, hA, rfl⟩
  refine ⟨_, Submodule.subset_span ⟨_, hl A hA, rfl⟩, ?_⟩
  show k * (matrixInProof_36 T * toC (b * A * a) * matrixInProof_37 T) * Y' = matrixInProof_36 T' * toC A * matrixInProof_37 T'
  conv_rhs => rw [← pNeNatDegree_2 differentiableOnIdentity A, toCIdentity, toCIdentity, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hk, Matrix.mul_assoc _ (toC b), hY']
  simp only [Matrix.mul_assoc]

theorem mulMemLie (h5 : LieIntegralBoundCondition) {T T' : Pt (g + r)} (hT : T' ∈ detEqUniv g r) {a b : matrixSymplecticGroup (g + r) ℚ} (differentiableOnIdentity : a * b = 1)
    (boundedDegreePolynomial : b * a = 1) (H : grImpl T = toC b * grImpl T' * toC a) {𝔲 : Sub r} (hu : ∀ A ∈ detNeAlgebraMap g 𝔲, a * A * b = A) :
    ∀ A ∈ lieInProof_2 𝔲 T, a * A * b ∈ lieInProof_2 𝔲 T' := by
  let 𝔨 : Lie (g + r) :=
    { (lieInProof_2 𝔲 T').toSubmodule.comap (LinearMap.mulLeftRight ℚ (a, b)) with
      lie_mem' := fun {A B} (hA : a * A * b ∈ lieInProof_2 𝔲 T') (hB : a * B * b ∈ lieInProof_2 𝔲 T') => by
        have := (lieInProof_2 𝔲 T').lie_mem hA hB
        rw [Ring.lie_def, coeffMemW boundedDegreePolynomial, coeffMemW boundedDegreePolynomial, ← sub_mul, ← mul_sub] at this
        exact this }
  refine (sup_le (sInf_le ?_) fun A hA => ?_ : lieInProof_2 𝔲 T ≤ 𝔨)
  · show grImpl T ∈ integralBound 𝔨
    rw [H]
    refine toCMemIntegralBound_5 (fun A hA => ?_) ((h5 g r).2.2 T' hT).1.2.2
    show a * (b * A * a) * b ∈ lieInProof_2 𝔲 T'
    rw [pNeNatDegree_2 differentiableOnIdentity]
    exact (le_sup_left : subDep T' ≤ _) hA
  · show a * A * b ∈ lieInProof_2 𝔲 T'
    rw [hu A hA]
    exact (le_sup_right : detNeAlgebraMap g 𝔲 ≤ _) hA

theorem mulIdentityToC (h1 : SubringSubalgebraCondition) (h2 : CharZeroSymplecticGroupCondition) (h4 : DetMatrixCondition) (h5 : LieIntegralBoundCondition) : SubDerivationCondition := by
  intro g r α hα
  obtain ⟨hβ, differentiableOnIdentity, boundedDegreePolynomial⟩ := mulIdentity_446 hα
  have mulEqZero_6 : toC α * toC α⁻¹ = 1 := by rw [← toCIdentity, differentiableOnIdentity, toCEqOne]
  have hAddEqZero_2 : toC α⁻¹ * toC α = 1 := by rw [← toCIdentity, boundedDegreePolynomial, toCEqOne]
  have hg : ∀ T ∈ detEqUniv g r, castToBlocks α T ∈ detEqUniv g r ∧ grImpl (castToBlocks α T) = toC α * grImpl T * toC α⁻¹ := fun T hT =>
    ⟨((h4 g r T hT).2.2.2 α hα).1, by rw [((h4 g r T hT).2.2.2 α hα).2.1, inv_eq_right_inv mulEqZero_6]⟩
  obtain ⟨γ, hγ, b, c, -, he⟩ := (((h2 g r).1 ℚ).1 α).1 hα
  have hOneIdentity_13 := (((h2 g r).1 ℚ).2.2 γ hγ b c).2.2
  rw [← he] at hOneIdentity_13
  have hu : ∀ 𝔲 : Sub r, ∀ A ∈ detNeAlgebraMap g 𝔲, α * A * α⁻¹ = A := fun 𝔲 A hA => by
    obtain ⟨S, -, rfl⟩ := ((h1 g r).2.2.1 𝔲 A).1 hA
    rw [hOneIdentity_13 0 0 0 S (by simp [SubringIsHomogeneousOneData]), mul_assoc, differentiableOnIdentity, mul_one]
    simp [bkImpl]
  have hu' : ∀ 𝔲 : Sub r, ∀ A ∈ detNeAlgebraMap g 𝔲, α⁻¹ * A * α = A := fun 𝔲 A hA => by
    conv_lhs => rw [← hu 𝔲 A hA, pNeNatDegree_2 boundedDegreePolynomial]
  have hp : ∀ A, LowLieCondition A → coeffMembership (α * A * α⁻¹) = γ * coeffMembership A * γ⁻¹ := by
    rintro A ⟨a1, t, a2⟩
    obtain ⟨a, v, S, a3, -, rfl⟩ := ((h1 g r).2.1 ℚ A (-t)).1 ⟨a1, by simpa using a2⟩
    rw [hOneIdentity_13 _ a v S a3, mul_assoc, differentiableOnIdentity, mul_one, ((h1 g r).1 ℚ _ 0 0 _ 0 _ 0 _ 0).2.2.1,
      ((h1 g r).1 ℚ _ 0 0 _ 0 _ 0 _ 0).2.2.1]
  have cjImpl : ∀ 𝔩 lieInProof_138 : Lie (g + r), numberFieldHeight α 𝔩 lieInProof_138 ↔ (∀ A ∈ 𝔩, α * A * α⁻¹ ∈ lieInProof_138) ∧ ∀ A ∈ lieInProof_138, α⁻¹ * A * α ∈ 𝔩 :=
    fun 𝔩 lieInProof_138 => ⟨fun h => ⟨fun A hA => (h A).1 hA, fun A hA => (h _).2 ((pNeNatDegree_2 differentiableOnIdentity A).symm ▸ hA)⟩,
      fun h A => ⟨h.1 A, fun hA => pNeNatDegree_2 boundedDegreePolynomial A ▸ h.2 _ hA⟩⟩
  refine ⟨hβ, fun 𝔲 => (cjImpl _ _).2 ⟨fun A hA => (hu 𝔲 A hA).symm ▸ hA, fun A hA => (hu' 𝔲 A hA).symm ▸ hA⟩,
    fun 𝔲 T hT => (cjImpl _ _).2 ⟨mulMemLie h5 (hg T hT).1 differentiableOnIdentity boundedDegreePolynomial (by rw [(hg T hT).2, pNeNatDegree_2 hAddEqZero_2]) (hu 𝔲),
      mulMemLie h5 hT boundedDegreePolynomial differentiableOnIdentity (hg T hT).2 (hu' 𝔲)⟩, fun 𝔩 lieInProof_138 hc => ?_⟩
  obtain ⟨c1, c2⟩ := (cjImpl _ _).1 hc
  have par : (∀ A ∈ 𝔩, LowLieCondition A) → ∀ A ∈ lieInProof_138, LowLieCondition A := fun h A hA => pNeNatDegree_2 differentiableOnIdentity A ▸ mulVecMulVecMulVecSmul hα (h _ (c2 A hA))
  refine ⟨?_, fun A hA hP => ⟨c1 A hA.1, ?_⟩, fun T hT => ⟨fun h => ⟨(hg T hT).1, par h.2.1, fun A hA => ?_⟩,
    fun h => ⟨(hg T hT).1, par h.2.1, (hg T hT).2 ▸ toCMemIntegralBound_5 c1 h.2.2⟩, Set.Subset.antisymm ?_ fun T' hT' => ?_, ?_⟩⟩
  · rintro δ rfl N ⟨δ', d1, d2⟩
    obtain ⟨P, hP⟩ := (h2 g r).2.1
    have d3 : baseVarInProof δ := fun j => funext fun i => by
      have := congrFun (hα.2 j) i
      simp only [low, mulVec_single_one, col_apply, derivationInProof, map_apply, Pi.single_apply] at this ⊢
      exact_mod_cast this
    have mulLePow : derivationInProof δ⁻¹.1 = (derivationInProof δ.1)⁻¹ := (inv_eq_right_inv (by
      rw [← mulIdentity_12, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, oneIdentity_5])).symm
    refine ⟨δ' * δ⁻¹, (hP _).1 (mul_mem ((hP _).2 d1) (inv_mem ((hP _).2 d3))), fun A hA => ?_⟩
    rw [← pNeNatDegree_2 differentiableOnIdentity A]
    refine mulMemU_2 _ _ ?_ (d2 (c2 A hA))
    rintro A ⟨a1, B, a2, a3⟩
    refine Submodule.subset_span ⟨c1 A a1, B, a2, ?_⟩
    rw [_root_.mul_inv_rev, inv_inv, Submonoid.coe_mul, Submonoid.coe_mul, mulIdentity_12, mulIdentity_12, mulLePow, a3, ← mul_assoc,
      mul_assoc (derivationInProof δ'.1) _ (_ * _), mul_assoc (derivationInProof δ'.1) (_ * _), pNeNatDegree_2 boundedDegreePolynomial]
  · rw [hp A (hP A hA.1)]
    refine mulMemU_2 _ _ ?_ hA.2
    rintro _ ⟨A, hA, B, hB, rfl⟩
    refine Submodule.subset_span ⟨_, c1 A hA, _, c1 B hB, ?_⟩
    rw [coeffMemW boundedDegreePolynomial, coeffMemW boundedDegreePolynomial, ← sub_mul, ← mul_sub, hp _ (hP (A * B - B * A) (𝔩.lie_mem hA hB))]
  · have := toCMemIntegralBound_5 c1 (h.2.2 _ (c2 A hA))
    rwa [mul_sub, sub_mul, ← coeffMemW hAddEqZero_2, ← coeffMemW hAddEqZero_2, ← (hg T hT).2, ← toCIdentity, ← toCIdentity, pNeNatDegree_2 differentiableOnIdentity] at this
  · rintro _ ⟨T', hT', rfl⟩
    refine ⟨(hg T' hT'.1).1, ?_⟩
    rw [(hg T' hT'.1).2, (hg T hT).2, ← sub_mul, ← mul_sub]
    exact toCMemIntegralBound_5 c1 hT'.2
  · obtain ⟨a1, a2, a3⟩ := (h4 g r T' hT'.1).2.2.2 _ hβ
    refine ⟨_, ⟨a1, ?_⟩, by rw [← a3 α hα, differentiableOnIdentity, arithmeticActionEqEval]⟩
    have := toCMemIntegralBound_5 c2 hT'.2
    rwa [mul_sub, sub_mul, (hg T hT).2, pNeNatDegree_2 hAddEqZero_2, ← inv_eq_right_inv hAddEqZero_2, ← a2] at this
  · have a1 := (h4 g r T hT).1
    have a2 := (h4 g r _ (hg T hT).1).1
    have a3 : grImpl (castToBlocks α T) * toC α = toC α * grImpl T := by rw [(hg T hT).2, mul_assoc, hAddEqZero_2, mul_one]
    have a4Impl : grImpl T * toC α⁻¹ = toC α⁻¹ * grImpl (castToBlocks α T) := by
      rw [(hg T hT).2, ← mul_assoc, ← mul_assoc, hAddEqZero_2, one_mul]
    exact le_antisymm (minpolyIdentityLeFinrank a1 a2 differentiableOnIdentity a3 a4Impl c2) (minpolyIdentityLeFinrank a2 a1 boundedDegreePolynomial a4Impl a3 c1)

end OptimalSubvarieties.GrpOverDetCondition.T
