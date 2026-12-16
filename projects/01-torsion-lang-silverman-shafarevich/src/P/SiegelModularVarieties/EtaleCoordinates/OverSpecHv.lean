import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.SymFderiv
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.SequenceOfBlowupsCondition
open Matrix Complex

variable {g : ℕ}

private lemma existsDenProdPos_2 {ι : Type} [Fintype ι] (y : ι → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : ι → ℤ, ∀ i, y i = (z i : ℚ) / N := by
  have hp : 0 < ∏ j, (y j).den := Finset.prod_pos fun j _ => (y j).den_pos
  refine ⟨∏ j, (y j).den, hp, fun i => (y i).num * ((∏ j, (y j).den) / (y i).den : ℕ), fun i => ?_⟩
  obtain ⟨k, hk⟩ : (y i).den ∣ ∏ j, (y j).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  rw [hk] at hp ⊢
  have hk0Impl : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; simp at hp)
  beta_reduce
  rw [Nat.mul_div_cancel_left k (y i).den_pos]
  push_cast
  rw [mul_div_mul_right _ _ hk0Impl, Rat.num_div_den]

private lemma intermediateFieldIdentity_58 (overSpec : CoreConditionRingEquivCondition) (coreInProof_43 : IntermediateFieldAnalyticAtCondition) (γ : submoduleAddSubmonoid g) (hγ : CoreCondition 4 γ.1 1) (τ : Pt g)
    (hτ : τ ∈ pNeEval g) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y : nonUnitalSubalgebra g → ℚ,
      intermediateFieldInProof_2 τ (fun i => (y i : ℂ)) = κ * intermediateFieldInProof_2 (arithmeticActionImpl γ.1 τ) (castMatrix ℂ γ *ᵥ fun i => (y i : ℂ)) := by
  obtain ⟨κ, hκ, hvalImpl⟩ := ((overSpec g).2 γ τ hτ (Or.inl hγ)).val
  refine ⟨κ, hκ, fun y => ?_⟩
  obtain ⟨N, hN, z, hz⟩ := existsDenProdPos_2 y
  have h := hvalImpl N (2 * N ^ 2) (by positivity) dvd_rfl z
  rw [RingEquiv.refl_apply, (coreInProof_43 g).1, (coreInProof_43 g).1] at h
  convert h using 3
  · simp [hz]
  · funext i
    simp [hz, castMatrix, mulVec, dotProduct, Finset.sum_div, mul_div_assoc, add_div]

private lemma symGt_3 (coreInProof_43 : IntermediateFieldAnalyticAtCondition) {v : submoduleInProof_9 g} (hvImpl : v ∈ submoduleInProof_11 g) (y : nonUnitalSubalgebra g → ℂ) :
    AnalyticAt ℂ (intermediateFieldInProof_2 (sym v)) y :=
  ((coreInProof_43 g).2 v hvImpl y).1.comp (analyticAt_const.prod analyticAt_id)

private lemma castMatrixEqMatrix_4 (γ : submoduleAddSubmonoid g) :
    castMatrix ℂ γ * Matrix.J (Fin g) ℂ * (castMatrix ℂ γ)ᵀ = Matrix.J (Fin g) ℂ := by
  have h := congrArg (fun M => M.map (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff.1 γ.2)
  simp only [Matrix.map_mul, Matrix.transpose_map] at h
  have hJImpl : (Matrix.J (Fin g) ℤ).map (Int.castRingHom ℂ) = Matrix.J (Fin g) ℂ := by
    ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply, apply_ite]
  rw [hJImpl] at h
  exact h

private lemma symIdentity_69 (coreInProof_43 : IntermediateFieldAnalyticAtCondition) (γ : submoduleAddSubmonoid g) {v v' : submoduleInProof_9 g} (hvImpl : v ∈ submoduleInProof_11 g) (hv' : v' ∈ submoduleInProof_11 g)
    (j : Pt g) (hP : castMatrix ℂ γ * fromRows (sym v) (1 : Pt g) = fromRows (sym v') (1 : Pt g) * j)
    (κ : ℂ) (intermediateFieldAdjoin_53 : ∀ y, intermediateFieldInProof_2 (sym v) y = κ * intermediateFieldInProof_2 (sym v') (castMatrix ℂ γ *ᵥ y)) (y : nonUnitalSubalgebra g → ℂ) :
    j *ᵥ inrSubmodule (sym v) y = κ • inrSubmodule (sym v') (castMatrix ℂ γ *ᵥ y) := by
  set A := castMatrix ℂ γ with hA
  set MatrixSuccCondition := Matrix.J (Fin g) ℂ with hJcImpl
  let L : (nonUnitalSubalgebra g → ℂ) →L[ℂ] (nonUnitalSubalgebra g → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  have hL : ∀ y, L y = A *ᵥ y := fun y => rfl
  have hd' : HasFDerivAt (intermediateFieldInProof_2 (sym v')) (fderiv ℂ (intermediateFieldInProof_2 (sym v')) (L y)) (L y) :=
    (symGt_3 coreInProof_43 hv' (L y)).differentiableAt.hasFDerivAt
  have hderImpl : ∀ η, fderiv ℂ (intermediateFieldInProof_2 (sym v)) y η = κ * fderiv ℂ (intermediateFieldInProof_2 (sym v')) (A *ᵥ y) (A *ᵥ η) := by
    intro η
    have hfunImpl : intermediateFieldInProof_2 (sym v) = fun y => κ * (intermediateFieldInProof_2 (sym v') ∘ L) y := funext fun y => intermediateFieldAdjoin_53 y
    rw [hfunImpl, ((hd'.comp y L.hasFDerivAt).const_mul κ).fderiv]
    rfl
  set X := fromRows (sym v) (1 : Pt g) *ᵥ inrSubmodule (sym v) y + (intermediateFieldInProof_2 (sym v) y / 2) • y with hX
  set X' := fromRows (sym v') (1 : Pt g) *ᵥ inrSubmodule (sym v') (A *ᵥ y) +
    (intermediateFieldInProof_2 (sym v') (A *ᵥ y) / 2) • (A *ᵥ y) with hX'
  have hc : -(2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  have hJX : MatrixSuccCondition *ᵥ X = κ • (Aᵀ *ᵥ (MatrixSuccCondition *ᵥ X')) := by
    apply dotProduct_eq
    intro u
    have e := hderImpl u
    rw [((coreInProof_43 g).2 v hvImpl y).2.2.1 u, ((coreInProof_43 g).2 v' hv' (A *ᵥ y)).2.2.1 (A *ᵥ u)] at e
    have k1Impl : (MatrixSuccCondition *ᵥ X) ⬝ᵥ u = u ⬝ᵥ (MatrixSuccCondition *ᵥ X) := dotProduct_comm _ _
    have k2Impl : (κ • (Aᵀ *ᵥ (MatrixSuccCondition *ᵥ X'))) ⬝ᵥ u = κ * ((A *ᵥ u) ⬝ᵥ (MatrixSuccCondition *ᵥ X')) := by
      rw [dotProduct_comm, dotProduct_smul, smul_eq_mul, dotProduct_mulVec, vecMul_transpose]
    rw [k1Impl, k2Impl]
    rw [← hJcImpl, ← hX, ← hX'] at e
    apply mul_left_cancel₀ hc
    rw [e]
    ring
  have modInProof : A *ᵥ X = κ • X' := by
    have h := congrArg (fun Z => (A * MatrixSuccCondition) *ᵥ Z) hJX
    simp only [mulVec_mulVec, mulVec_smul] at h
    have m1 : A * MatrixSuccCondition * MatrixSuccCondition = -A := by rw [mul_assoc, hJcImpl, J_squared, mul_neg, mul_one]
    have prodEqMul : A * MatrixSuccCondition * (Aᵀ * MatrixSuccCondition) = -1 := by rw [← mul_assoc, hA, hJcImpl, castMatrixEqMatrix_4, J_squared]
    rw [m1, prodEqMul, neg_mulVec, neg_mulVec, one_mulVec, smul_neg, neg_inj] at h
    exact h
  have hMvPolynomialEqZero_2 : fromRows (sym v') (1 : Pt g) *ᵥ (j *ᵥ inrSubmodule (sym v) y) =
      fromRows (sym v') (1 : Pt g) *ᵥ (κ • inrSubmodule (sym v') (A *ᵥ y)) := by
    rw [hX, hX', mulVec_add, mulVec_smul, smul_add, smul_smul, intermediateFieldAdjoin_53 y, mul_div_assoc] at modInProof
    rw [mulVec_mulVec, ← hP, ← mulVec_mulVec, mulVec_smul]
    exact add_right_cancel modInProof
  funext i
  have := congrFun hMvPolynomialEqZero_2 (Sum.inr i)
  simpa [fromRows_mulVec] using this

theorem overSpecHv : SymInrSubmoduleCondition := by
  intro overSpec j2Impl exactsSubmoduleIdentity coreInProof_43 coreInProof_53 g γ hγ v hvImpl
  obtain ⟨hden, hv', hP, -⟩ := (j2Impl g).2.2.2 γ v hvImpl
  have hτ' : sym (submoduleInProof_13 γ v) = arithmeticActionImpl γ.1 (sym v) := ((exactsSubmoduleIdentity g v).2 γ hden).2.1
  obtain ⟨κ, hκ, logHeightLeNum⟩ := intermediateFieldIdentity_58 overSpec coreInProof_43 γ hγ (sym v) hvImpl
  rw [← hτ'] at logHeightLeNum
  let L : (nonUnitalSubalgebra g → ℂ) →L[ℂ] (nonUnitalSubalgebra g → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin (castMatrix ℂ γ))
  have hL : ∀ y, L y = castMatrix ℂ γ *ᵥ y := fun y => rfl
  have intermediateFieldAdjoin_53 : ∀ y, intermediateFieldInProof_2 (sym v) y = κ * intermediateFieldInProof_2 (sym (submoduleInProof_13 γ v)) (castMatrix ℂ γ *ᵥ y) := by
    have h0 := coreInProof_53 (nonUnitalSubalgebra g) (fun y => intermediateFieldInProof_2 (sym v) y - κ * intermediateFieldInProof_2 (sym (submoduleInProof_13 γ v)) (L y))
      (fun y _ => (symGt_3 coreInProof_43 hvImpl y).sub
        (analyticAt_const.mul ((symGt_3 coreInProof_43 hv' (L y)).comp (L.analyticAt y))))
      (fun y => by simp only [hL]; exact sub_eq_zero.mpr (logHeightLeNum y))
    intro y
    simpa [hL, sub_eq_zero] using h0 y
  exact ⟨κ, hκ, fun y => ⟨intermediateFieldAdjoin_53 y, symIdentity_69 coreInProof_43 γ hvImpl hv' _ hP κ intermediateFieldAdjoin_53 y⟩⟩

end SiegelModularVarieties.SequenceOfBlowupsCondition
