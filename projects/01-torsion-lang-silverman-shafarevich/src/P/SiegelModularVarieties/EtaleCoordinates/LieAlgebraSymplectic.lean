import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.SymFderiv
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.SequenceOfBlowupsCondition
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma lieAlgebraIff (A : matrixSymplecticGroup g ℚ) : A ∈ LieAlgebra.Symplectic.sp (Fin g) ℚ ↔ SubringIsHomogeneousOneData A := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, SubringIsHomogeneousOneData, Matrix.mul_neg, eq_neg_iff_add_eq_zero]

private lemma matrixFromBlocksMap {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {a : matrixSymplecticGroup g R}
    (h : SubringIsHomogeneousOneData a) : SubringIsHomogeneousOneData (a.map f) := by
  have hJImpl : (Matrix.J (Fin g) R).map f = Matrix.J (Fin g) S := by
    simp [Matrix.J, Matrix.fromBlocks_map, Matrix.map_neg, Matrix.map_one]
  unfold SubringIsHomogeneousOneData at h ⊢
  rw [← hJImpl, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add f), h,
    Matrix.map_zero _ (map_zero f)]

private lemma unfoldTransposeSub {R : Type} [CommRing R] {a b : matrixSymplecticGroup g R} (ha : SubringIsHomogeneousOneData a) (hb : SubringIsHomogeneousOneData b) :
    SubringIsHomogeneousOneData (a - b) := by
  unfold SubringIsHomogeneousOneData at ha hb ⊢
  rw [transpose_sub, sub_mul, Matrix.mul_sub, sub_add_sub_comm, ha, hb, sub_zero]

private lemma unfoldHa_2 {R : Type} [CommRing R] {a b : matrixSymplecticGroup g R} (ha : SubringIsHomogeneousOneData a) (hb : SubringIsHomogeneousOneData b) :
    SubringIsHomogeneousOneData (a * b - b * a) := by
  unfold SubringIsHomogeneousOneData at ha hb ⊢
  have ha' : aᵀ * Matrix.J (Fin g) R = -(Matrix.J (Fin g) R * a) := eq_neg_of_add_eq_zero_left ha
  have hb' : bᵀ * Matrix.J (Fin g) R = -(Matrix.J (Fin g) R * b) := eq_neg_of_add_eq_zero_left hb
  rw [transpose_sub, transpose_mul, transpose_mul, sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, ha', hb']
  simp only [Matrix.mul_neg, ← Matrix.mul_assoc, hb', ha', Matrix.neg_mul, neg_neg, Matrix.mul_sub]
  abel

private lemma submoduleSpanInduction_4 {a : matrixSymplecticGroup g ℝ} (h : a ∈ submoduleInProof_2 (LieAlgebra.Symplectic.sp (Fin g) ℚ)) :
    SubringIsHomogeneousOneData a := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact matrixFromBlocksMap (Rat.castHom ℝ) ((lieAlgebraIff A).1 hA)
  | zero => simp [SubringIsHomogeneousOneData]
  | add x y _ _ hx hy =>
    unfold SubringIsHomogeneousOneData at hx hy ⊢
    rw [transpose_add, add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul c x _ hx =>
    unfold SubringIsHomogeneousOneData at hx ⊢
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]

private lemma aMemSubmodule_16 (coreInProof_32 : IsOpenIsConnectedCondition_3) (coreInProof_36 : IsOpenIsConnectedCondition_4) {a : matrixSymplecticGroup g ℝ} (h : SubringIsHomogeneousOneData a) :
    a ∈ submoduleInProof_2 (LieAlgebra.Symplectic.sp (Fin g) ℚ) :=
  (coreInProof_32 g _ a).2 fun l => Submodule.subset_span ((lieAlgebraIff _).2 ((coreInProof_36 g ⊥ a l).2 h))

private lemma isSymmInProof_24 {τ : Pt g} (hτ : τ.IsSymm) {a : matrixSymplecticGroup g ℂ} (ha : SubringIsHomogeneousOneData a) : (ev τ a).IsSymm := by
  have hP : fromCols (1 : Pt g) (-τ) = (fromRows τ (1 : Pt g))ᵀ * Matrix.J (Fin g) ℂ := by
    rw [transpose_fromRows, Matrix.J, fromCols_mul_fromBlocks, hτ]
    simp
  have ha' : aᵀ * Matrix.J (Fin g) ℂ = -(Matrix.J (Fin g) ℂ * a) := eq_neg_of_add_eq_zero_left ha
  unfold ev Matrix.IsSymm
  rw [hP, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, J_transpose,
    Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc aᵀ, ha']
  simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]

private lemma symEqM {M : Pt g} (hM : M.IsSymm) : sym (isTranscendenceBasisEqTrdeg M) = M := by
  ext i j
  simp only [sym, isTranscendenceBasisEqTrdeg, of_apply]
  split_ifs
  · rfl
  · exact hM.apply i j

private def submoduleInProof_100 (g : ℕ) : submoduleInProof_9 g →ₗ[ℂ] Pt g where
  toFun := sym
  map_add' v w := by ext i j; simp only [sym, of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> rfl
  map_smul' c v := by ext i j; simp only [sym, of_apply, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> rfl

theorem lieAlgebraSymplectic : MatrixSpanBoundCondition_2 := by
  intro j1Impl _ coreInProof_32 coreInProof_36 coreInProof_44 g τ hτ
  have hJImpl : ∀ τ' ∈ pNeEval g, SubringIsHomogeneousOneData (ofRealIdentity τ') := fun τ' h => (j1Impl g τ' h).2.1.2.1
  refine ⟨LieAlgebra.Symplectic.sp (Fin g) ℚ, ⟨hτ, fun A hA => (lieAlgebraIff A).1 hA, fun A hA => ?_⟩,
    ?_, ?_⟩
  · exact aMemSubmodule_16 coreInProof_32 coreInProof_36 (unfoldHa_2 (hJImpl τ hτ) (matrixFromBlocksMap (Rat.castHom ℝ) ((lieAlgebraIff A).1 hA)))
  · ext τ'
    exact ⟨fun h => h.1, fun h => ⟨h, aMemSubmodule_16 coreInProof_32 coreInProof_36 (unfoldTransposeSub (hJImpl τ' h) (hJImpl τ hτ))⟩⟩
  · have hL : submoduleInProof_2 (LieAlgebra.Symplectic.sp (Fin g) ℚ) ⊓ normLeSingle τ ≤ pp (Jm τ) := fun a ha => by
      have h2 := ha.2
      simp only [normLeSingle, pp, LinearMap.mem_ker, LinearMap.add_apply] at h2 ⊢
      rw [add_comm]
      exact h2
    have hE := coreInProof_44 g τ hτ _ (LinearMap.range (submoduleInProof_100 g)) hL fun a ha =>
      ⟨isTranscendenceBasisEqTrdeg (ev τ (a.map ofReal)), symEqM (isSymmInProof_24 hτ.1
        (matrixFromBlocksMap Complex.ofRealHom (submoduleSpanInduction_4 ha.1)))⟩
    have hr : Module.finrank ℂ (LinearMap.range (submoduleInProof_100 g)) ≤ Fintype.card (matrixInProof_34 g) :=
      (LinearMap.finrank_range_le _).trans (by simp)
    unfold minpolyIdentity
    omega

end SiegelModularVarieties.SequenceOfBlowupsCondition
