import P.SiegelModularVarieties.LieNormalizers.MulRightInjectiveMulLeftInjective
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.LieSubmoduleSubmoduleCondition_5
open Matrix Complex SiegelModularVarieties
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r G : ℕ}

def EEImpl (g r : ℕ) : Matrix (Fin (g + r)) (Fin g) ℂ := (1 : Pt (g + r)).submatrix (Equiv.refl _) (Fin.castAdd r)
theorem mulEqSubmatrix_5 {κ : Type} (A : Matrix κ (Fin (g + r)) ℂ) : A * EEImpl g r = A.submatrix id (Fin.castAdd r) :=
  mul_submatrix_one _ _ _
theorem mulEqSubmatrix_4 (T : Pt (g + r)) : (EEImpl g r)ᵀ * T * EEImpl g r = T.submatrix (Fin.castAdd r) (Fin.castAdd r) := by
  rw [mulEqSubmatrix_5, ← transpose_transpose T, ← transpose_mul, mulEqSubmatrix_5]; rfl
theorem mulEqOne_83 : (EEImpl g r)ᵀ * EEImpl g r = 1 := by
  rw [← Matrix.mul_one (EEImpl g r)ᵀ, mulEqSubmatrix_4, submatrix_one _ (Fin.castAdd_injective _ _)]
theorem starRingEndIdentity_11 : (EEImpl g r).map (starRingEnd ℂ) = EEImpl g r := congrArg (submatrix · _ _) (map_one (comapIffValuation_2 (n := Fin (g + r))))
theorem depIdentity_6 (T : Pt (g + r)) (Q : Matrix (idealMvPowerSeries_2 (g + r)) (Fin (g + r)) ℂ)
    (h1 : ∀ a i, Q a (Fin.castAdd r i) = star (matrixInProof_37 T a (Fin.castAdd r i)))
    (h2 : ∀ a j, Q a (Fin.natAdd g j) = (Pi.single (.inl (Fin.natAdd g j)) 1 : idealMvPowerSeries_2 (g + r) → ℂ) a) :
    fromCols (matrixInProof_37 T) Q = finrankIdentity (EEImpl g r * (EEImpl g r)ᵀ) T := by
  have a : ∀ (A : Pt (g + r)) i j, (A * (EEImpl g r * (EEImpl g r)ᵀ)) i (Fin.castAdd r j) = A i (Fin.castAdd r j) := fun A i j =>
    congrFun₂ ((mulEqSubmatrix_5 (A * (EEImpl g r * (EEImpl g r)ᵀ))).symm.trans (Eq.trans (by rw [Matrix.mul_assoc, Matrix.mul_assoc, mulEqOne_83, Matrix.mul_one]) (mulEqSubmatrix_5 A))) i j
  have b : ∀ (A : Pt (g + r)) i j, (A * (EEImpl g r * (EEImpl g r)ᵀ)) i (Fin.natAdd g j) = 0 := fun A i j => by
    rw [← Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (one_apply_ne (i := Fin.natAdd g j) (j := Fin.castAdd r k)
      (Fin.ne_of_val_ne (by simp; omega)))
  have a1 := a 1
  have b1Impl := b 1
  rw [one_mul] at a1 b1Impl
  ext (i | i) (j | j)
  · rfl
  · induction j using Fin.addCases <;> simp [finrankIdentity, h1, h2, a, b, a1, b1Impl, matrixInProof_37, Matrix.one_apply, Pi.single_apply]
  · rfl
  · induction j using Fin.addCases <;> simp [finrankIdentity, h1, h2, a1, b1Impl, matrixInProof_37, Matrix.one_apply]
theorem subsemiringDepEqMul {F : matrixSymplecticGroup G ℂ} (h : F.det ≠ 0) : (-I • (F * fromBlocks (I • 1) 0 0 (-I • 1) * F⁻¹)) * F = F * submoduleField := by
  rw [smul_mul_assoc, nonsing_inv_mul_cancel_right _ _ h.isUnit, ← mul_smul_comm, fromBlocks_smul]
  simp [smul_smul]

abbrev idealEqFinrank : matrixSymplecticGroup G ℚ →+* matrixSymplecticGroup G ℂ := (Rat.castHom ℂ).mapMatrix
abbrev aevalIdentity_2 (𝔨 : Lie G) : Submodule ℂ (matrixSymplecticGroup G ℂ) := Submodule.span ℂ (idealEqFinrank '' (𝔨 : Set (matrixSymplecticGroup G ℚ)))
theorem supLeFull {𝔨 : Lie G} {A : matrixSymplecticGroup G ℂ} (h : ∀ B ∈ 𝔨, A * idealEqFinrank B - idealEqFinrank B * A ∈ aevalIdentity_2 𝔨) : ∀ B ∈ aevalIdentity_2 𝔨, A * B - B * A ∈ aevalIdentity_2 𝔨 :=
  (Submodule.span_le (p := (aevalIdentity_2 𝔨).comap (LinearMap.mulLeft ℂ A - LinearMap.mulRight ℂ A))).2 (Set.image_subset_iff.2 h)
theorem valuationLtOne {𝔨 : Lie G} {A : matrixSymplecticGroup G ℂ} (h : ∀ B ∈ 𝔨, A * idealEqFinrank B - idealEqFinrank B * A ∈ aevalIdentity_2 𝔨) : TwoFamGenSymData (-I • A) (aevalIdentity_2 𝔨) := by
  refine ⟨fun A a => supLeFull fun B b => neg_sub (idealEqFinrank B * A) _ ▸ neg_mem (supLeFull (fun C c => Submodule.subset_span
    ⟨_, 𝔨.lie_mem b c, by rw [Ring.lie_def, map_sub, map_mul, map_mul]⟩) A a), fun A a => ?_, fun B b => ?_⟩
  · induction a using Submodule.span_induction with
    | mem x h => obtain ⟨B, b, rfl⟩ := h; exact Submodule.subset_span ⟨B, b, by ext; simp⟩
    | zero => simp
    | add x y _ _ a b => exact (map_add comapIffValuation_2 x y).symm ▸ add_mem a b
    | smul c x _ a => exact (show comapIffValuation_2 (c • x) = starRingEnd ℂ c • comapIffValuation_2 x by ext; simp) ▸ Submodule.smul_mem _ _ a
  · rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]; exact Submodule.smul_mem _ _ (supLeFull h B b)
theorem evalEqElim (𝔨 : Lie G) (T : Pt G) :
    Submodule.span ℂ ((fun A => matrixInProof_36 T * idealEqFinrank A * matrixInProof_37 T) '' (𝔨 : Set (matrixSymplecticGroup G ℚ))) = (aevalIdentity_2 𝔨).map (ev T) := by
  rw [Submodule.map_span, Set.image_image]; rfl
theorem matrixIsSymm_7 {𝔨 : Lie G} (h : ∀ A ∈ 𝔨, SubringIsHomogeneousOneData A) {T : Pt G} (s : T.IsSymm) : ∀ Z ∈ (aevalIdentity_2 𝔨).map (ev T), Z.IsSymm := by
  rw [← evalEqElim]
  refine (Submodule.span_le (p := LinearMap.eqLocus (transposeLinearEquiv _ _ ℂ ℂ).toLinearMap .id)).2
    (Set.image_subset_iff.2 fun A a => ?_)
  have e : matrixInProof_36 T = (matrixInProof_37 T)ᵀ * J (Fin G) ℂ := by simp [matrixInProof_36, matrixInProof_37, J, transpose_fromRows, fromCols_mul_fromBlocks, s.eq]
  have := congrArg idealEqFinrank (h A a)
  rw [map_add, map_mul, map_mul, map_zero, show idealEqFinrank (J _ ℚ) = J _ ℂ by simp [J, fromBlocks_map, Matrix.map_neg],
    add_eq_zero_iff_neg_eq] at this
  change (matrixInProof_36 T * idealEqFinrank A * matrixInProof_37 T)ᵀ = matrixInProof_36 T * idealEqFinrank A * matrixInProof_37 T
  rw [e, Matrix.mul_assoc _ (J _ ℂ), transpose_mul, transpose_mul, transpose_mul, transpose_transpose, J_transpose, mul_neg,
    Matrix.mul_assoc]
  exact congrArg (_ * ·) (congrArg (· * matrixInProof_37 T) this)

end OptimalSubvarieties.LieSubmoduleSubmoduleCondition_5
