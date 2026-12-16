import P.PureShimuraVarieties.ShimuraDatumOperations.Coord

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.L
open Matrix Module

theorem xMemPts_2 {n : ℕ} {L L' : LieLattice n} {g g' : FlipCondition n ℝ} (e : g * g' = 1) (h : ∀ x, g * ad L ℝ x = ad L' ℝ (g *ᵥ x) * g)
    {x : MatrixMvPolynomialCondition n ℝ} (a : g *ᵥ x ∈ pts L') : x ∈ pts L := by
  have e' := mul_eq_one_comm.1 e
  have k : gᵀ * isKillingDistinct L' ℝ * g = isKillingDistinct L ℝ := mvPolynomialIdentity_4 fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, traceIdentity, traceIdentity, ← mul_one (_ * _), ← e,
      ← mul_assoc, trace_mul_comm, mul_assoc, ← h, ← mul_assoc _ g, ← h, mul_assoc g, ← mul_assoc g', e', one_mul]
  have p := fun m => (SemiconjBy.pow_right (h x) m).eq
  have u : IsUnit g := ⟨⟨g, g', e, e'⟩, rfl⟩
  refine ⟨u.mul_left_cancel (by rw [p, a.1, mul_neg, h, neg_mul]), ?_⟩
  convert a.2.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2 u) using 1
  rw [conjTranspose_eq_transpose_of_trivial, ← k]
  simp only [mul_neg, neg_mul, mul_assoc, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, p, mul_one, one_mul]

variable {D D' : Dt} {α : Matrix (Fin D'.n) (Fin D.n) ℚ}
theorem matrixIdentity_14 (h : D.Hom D' α) (x : MatrixMvPolynomialCondition D.n ℝ) : matrixInProof_4 α * ad D.L ℝ x = ad D'.L ℝ (matrixInProof_4 α *ᵥ x) * matrixInProof_4 α := by
  induction (yMemSubmodule : x ∈ _) using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, -, rfl⟩ := a
    rw [matrixIdentity_8, matrixIdentity_12, matrixIdentity_12, ← mulIdentity_4, h.1, mulIdentity_4]
  | zero => simp [valueEqZero]
  | add x z _ _ a b => rw [mulVec_add, addIdentity_2, addIdentity_2, Matrix.mul_add, Matrix.add_mul, a, b]
  | smul c x _ a => rw [mulVec_smul, matrixMapSmulEq, matrixMapSmulEq, Matrix.mul_smul, Matrix.smul_mul, a]
theorem bijectiveSubsetMatrix (h : D.subsemiringDep D' α) : Function.Bijective (matrixInProof_4 α).mulVec ∧ D'.X ⊆ (matrixInProof_4 α).mulVec '' D.X := by
  have k := matrixIdentity_14 h.2.2
  obtain ⟨⟨n, L, y, hy⟩, n', L', y', hy'⟩ := D, D'
  obtain ⟨h1, rfl : n = n', -, h2⟩ := h
  obtain ⟨u, hu⟩ := (mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
    (h1.trans (finrank_fin_fun ℚ).symm)))).map (Rat.castHom ℝ).mapMatrix
  replace hu : matrixInProof_4 α = u.1 := hu.symm
  replace h2 : matrixInProof_4 α *ᵥ y ∈ hermitianDomain L' y' := h2 y (mem_connectedComponentIn hy)
  rw [hu] at k h2 ⊢
  have e : ∀ x, u.1 *ᵥ u⁻¹.1 *ᵥ x = x := fun x => by rw [mulVec_mulVec, u.mul_inv, one_mulVec]
  exact ⟨⟨mulVec_injective_iff_isUnit.2 u.isUnit, mulVec_surjective_iff_isUnit.2 u.isUnit⟩, fun x a =>
    ⟨_, (isPreconnected_connectedComponentIn.image (u⁻¹.1 *ᵥ ·) (continuous_const.matrix_mulVec
      continuous_id).continuousOn).subset_connectedComponentIn (F := pts L) ⟨_, h2, (mulVec_mulVec _ _ _).trans (by
        rw [u.inv_mul, one_mulVec])⟩ (Set.image_subset_iff.2 fun z b => xMemPts_2 u.mul_inv k
          ((e z).symm ▸ connectedComponentIn_subset _ _ b :)) ⟨x, a, rfl⟩, e x⟩⟩

theorem injMatrix : F.SymplecticGroupSubDepCondition := by
  intro D D' α U y h hU
  obtain ⟨⟨inj, surjectiveMulVec⟩, on⟩ := bijectiveSubsetMatrix h
  have k : ∀ x z, matrixInProof_4 α *ᵥ ad D.L ℝ x *ᵥ z = ad D'.L ℝ (matrixInProof_4 α *ᵥ x) *ᵥ matrixInProof_4 α *ᵥ z := fun x z => by
    rw [mulVec_mulVec, matrixIdentity_14 h.2.2, mulVec_mulVec]
  have k' : ∀ x z, α *ᵥ ad D.L ℚ x *ᵥ z = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ z := fun x z => by
    rw [mulVec_mulVec, h.2.2.1, mulVec_mulVec]
  have s1 : ∀ U, D.Sub U → D'.Sub (U.map α.mulVecLin) := by
    rintro U a _ ⟨x, b, rfl⟩ _ ⟨z, c, rfl⟩
    exact ⟨_, a x b z c, k' x z⟩
  have s2 : ∀ U, D'.Sub U → D.Sub (U.comap α.mulVecLin) := fun U a x b z c =>
    (congrArg (· ∈ U) (k' x z)).mpr (a _ b _ c)
  have m : ∀ U x, matrixInProof_4 α *ᵥ x ∈ submoduleInProof_2 (Submodule.map α.mulVecLin U) ↔ x ∈ submoduleInProof_2 U := fun U x => by
    rw [submoduleIdentity_3]
    exact ⟨fun ⟨z, a, b⟩ => inj b ▸ a, fun a => ⟨x, a, rfl⟩⟩
  have p : submoduleInProof_2 (U.map α.mulVecLin) ⊓ D'.pp (matrixInProof_4 α *ᵥ y) = (submoduleInProof_2 U ⊓ D.pp y).map (matrixInProof_4 α).mulVecLin := by
    rw [Submodule.map_inf _ inj, submoduleIdentity_3]
    refine congrArg _ (le_antisymm ?_ ?_)
    · rintro _ ⟨z, rfl⟩
      obtain ⟨z, rfl⟩ := surjectiveMulVec z
      exact ⟨_, ⟨z, rfl⟩, k y z⟩
    · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨_, (k y z).symm⟩
  have N : D'.SubSubmoduleCondition (U.map α.mulVecLin) (matrixInProof_4 α *ᵥ y) := ⟨h.2.2.2 y hU.1, s1 U hU.2.1, by
    rintro _ ⟨x, a, rfl⟩
    rw [mulVecLin_apply, ← matrixIdentity_8, ← k, m]
    exact hU.2.2 x a⟩
  refine ⟨N, Set.Subset.antisymm ?_ fun x a => ?_, by
    rw [Dt.minpolyIdentity, p, ← (Submodule.equivMapOfInjective (matrixInProof_4 α).mulVecLin inj _).finrank_eq, Dt.minpolyIdentity],
    le_antisymm (sInf_le ⟨s1 _ (subDep_2 hU.1).2.1, (m _ _).2 (subDep_2 hU.1).2.2⟩) (Submodule.map_le_iff_le_comap.2
      (sInf_le ⟨s2 _ (subDep_2 N.1).2.1, submoduleIffMatrix.2 (subDep_2 N.1).2.2⟩)), fun t => ⟨N, fun U' a b =>
        Submodule.map_le_iff_le_comap.2 (t.2 _ (s2 _ a) fun x c => submoduleIffMatrix.2 (b (p.ge ⟨x, c, rfl⟩)))⟩⟩
  · rintro _ ⟨x, a, rfl⟩
    exact ⟨h.2.2.2 x a.1, mulVec_sub (matrixInProof_4 α) x y ▸ (m _ _).2 a.2⟩
  · obtain ⟨x, b, rfl⟩ := on a.1
    exact ⟨x, ⟨b, (m _ _).1 ((mulVec_sub (matrixInProof_4 α) x y).symm ▸ a.2)⟩, rfl⟩

end PureShimura.L
