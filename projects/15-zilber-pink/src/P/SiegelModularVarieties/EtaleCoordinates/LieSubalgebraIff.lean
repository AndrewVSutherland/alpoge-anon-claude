import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.IdealConditionCondition
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelModularVarieties.SequenceOfBlowupsCondition

variable {g : ℕ}

private def castSmulEqQsmul (R : Type) [CommRing R] (γ : submoduleAddSubmonoid g) : matrixSymplecticGroup g R → matrixSymplecticGroup g R :=
  fun b => castMatrixMatrix R γ b - b

private def submoduleInProof_573 (R : Type) [Field R] [CharZero R] (Γ : Subgroup (submoduleAddSubmonoid g)) :
    Submodule ℚ (matrixSymplecticGroup g R → matrixSymplecticGroup g R) :=
  Submodule.span ℚ (castSmulEqQsmul R '' (Γ : Set (submoduleAddSubmonoid g)))

private def castInProof_59 (R : Type) [Field R] [CharZero R] (a : matrixSymplecticGroup g ℚ) : matrixSymplecticGroup g R → matrixSymplecticGroup g R :=
  fun b => a.map (Rat.cast : ℚ → R) * b - b * a.map (Rat.cast : ℚ → R)

private lemma castHomIdentity_9 (R : Type) [Field R] [CharZero R] (a : matrixSymplecticGroup g ℚ) :
    a.map (Rat.cast : ℚ → R) = (Rat.castHom R).mapMatrix a := rfl

private lemma castMatrixIdentity (R : Type) [CommRing R] (γ δ : submoduleAddSubmonoid g) :
    castMatrix R (γ * δ) = castMatrix R γ * castMatrix R δ := by
  show (γ.1 * δ.1).map (Int.castRingHom R) = γ.1.map (Int.castRingHom R) * δ.1.map (Int.castRingHom R)
  exact Matrix.map_mul

private lemma mulIdentity_869 (R : Type) [CommRing R] (γ δ : submoduleAddSubmonoid g) (b : matrixSymplecticGroup g R) :
    castMatrixMatrix R (γ * δ) b = castMatrixMatrix R γ (castMatrixMatrix R δ b) := by
  simp only [castMatrixMatrix, _root_.mul_inv_rev, castMatrixIdentity, Matrix.mul_assoc]

private lemma addIdentity_1018 (R : Type) [CommRing R] (γ : submoduleAddSubmonoid g) (x y : matrixSymplecticGroup g R) :
    castMatrixMatrix R γ (x + y) = castMatrixMatrix R γ x + castMatrixMatrix R γ y := by
  simp only [castMatrixMatrix, Matrix.mul_add, Matrix.add_mul]

private lemma castSmulEqQsmulMatrixEq (R : Type) [Field R] [CharZero R] (γ : submoduleAddSubmonoid g) (q : ℚ) (x : matrixSymplecticGroup g R) :
    castMatrixMatrix R γ (q • x) = q • castMatrixMatrix R γ x := by
  simp only [castMatrixMatrix, ← Rat.cast_smul_eq_qsmul R, Matrix.mul_smul, Matrix.smul_mul]

private lemma mulIdentity_1317 (R : Type) [CommRing R] (γ δ : submoduleAddSubmonoid g) :
    castSmulEqQsmul R γ ∘ castSmulEqQsmul R δ = castSmulEqQsmul R (γ * δ) - castSmulEqQsmul R γ - castSmulEqQsmul R δ := by
  funext b
  simp only [Function.comp_apply, Pi.sub_apply, castSmulEqQsmul, mulIdentity_869]
  rw [show castMatrixMatrix R γ (castMatrixMatrix R δ b - b) = castMatrixMatrix R γ (castMatrixMatrix R δ b) - castMatrixMatrix R γ b by
    simp only [castMatrixMatrix, Matrix.mul_sub, Matrix.sub_mul]]
  abel

private lemma submoduleMembership_165 (R : Type) [Field R] [CharZero R] (Γ : Subgroup (submoduleAddSubmonoid g))
    {f h : matrixSymplecticGroup g R → matrixSymplecticGroup g R} (hf : f ∈ submoduleInProof_573 R Γ) (hh : h ∈ submoduleInProof_573 R Γ) :
    f ∘ h ∈ submoduleInProof_573 R Γ := by
  have generator : ∀ γ ∈ Γ, castSmulEqQsmul R γ ∘ h ∈ submoduleInProof_573 R Γ := by
    intro γ hγ
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨δ, hδ, rfl⟩ := hx
      rw [mulIdentity_1317]
      exact sub_mem (sub_mem (Submodule.subset_span ⟨_, Γ.mul_mem hγ hδ, rfl⟩)
        (Submodule.subset_span ⟨_, hγ, rfl⟩)) (Submodule.subset_span ⟨_, hδ, rfl⟩)
    | zero =>
      have hzeroImpl : castSmulEqQsmul R γ ∘ (0 : matrixSymplecticGroup g R → matrixSymplecticGroup g R) = 0 := by
        funext b
        simp [castSmulEqQsmul, castMatrixMatrix]
      rw [hzeroImpl]
      exact zero_mem _
    | add x y _ _ hx hy =>
      have haddImpl : castSmulEqQsmul R γ ∘ (x + y) = castSmulEqQsmul R γ ∘ x + castSmulEqQsmul R γ ∘ y := by
        funext b
        simp only [Function.comp_apply, Pi.add_apply, castSmulEqQsmul, addIdentity_1018]
        abel
      rw [haddImpl]
      exact add_mem hx hy
    | smul q x _ hx =>
      have hsmulImpl : castSmulEqQsmul R γ ∘ (q • x) = q • (castSmulEqQsmul R γ ∘ x) := by
        funext b
        simp only [Function.comp_apply, Pi.smul_apply, castSmulEqQsmul, castSmulEqQsmulMatrixEq, smul_sub]
      rw [hsmulImpl]
      exact Submodule.smul_mem _ q hx
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨γ, hγ, rfl⟩ := hx
    exact generator γ hγ
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul q x _ hx => exact Submodule.smul_mem _ q hx

private lemma castIff (R : Type) [Field R] [CharZero R] (Γ : Subgroup (submoduleAddSubmonoid g)) (a : matrixSymplecticGroup g ℚ) :
    CastCondition R Γ a ↔ castInProof_59 R a ∈ submoduleInProof_573 R Γ := by
  constructor
  · rintro ⟨s, c, hs, h⟩
    have hsum : castInProof_59 R a = ∑ γ ∈ s, c γ • castSmulEqQsmul R γ := by
      funext b
      rw [Finset.sum_apply]
      refine (h b).trans (Finset.sum_congr rfl fun γ _ => ?_)
      rw [Pi.smul_apply, Rat.cast_smul_eq_qsmul R]
      rfl
    rw [hsum]
    exact Submodule.sum_mem _ fun γ hγ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, hs γ hγ, rfl⟩)
  · intro h
    obtain ⟨l, hl, hLogLeLx⟩ := (Finsupp.mem_span_image_iff_linearCombination ℚ).1 h
    refine ⟨l.support, l, fun γ hγ => (Finsupp.mem_supported ℚ l).1 hl (Finset.mem_coe.2 hγ),
      fun b => ?_⟩
    have hb := congrFun hLogLeLx b
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] at hb
    refine hb.symm.trans (Finset.sum_congr rfl fun γ _ => ?_)
    rw [Pi.smul_apply, Rat.cast_smul_eq_qsmul R]
    rfl

private lemma castIdentity_47 (R : Type) [Field R] [CharZero R] (a a' : matrixSymplecticGroup g ℚ) :
    castInProof_59 R (a + a') = castInProof_59 R a + castInProof_59 R a' := by
  funext b
  simp only [castInProof_59, castHomIdentity_9, map_add, Pi.add_apply, Matrix.add_mul, Matrix.mul_add]
  abel

private lemma castIdentity_54 (R : Type) [Field R] [CharZero R] (q : ℚ) (a : matrixSymplecticGroup g ℚ) :
    castInProof_59 R (q • a) = q • castInProof_59 R a := by
  have hcast : (q • a).map (Rat.cast : ℚ → R) = (q : R) • a.map (Rat.cast : ℚ → R) := by
    ext i j
    simp
  funext b
  simp only [castInProof_59, hcast, Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub,
    Rat.cast_smul_eq_qsmul R]

private lemma castIdentity_48 (R : Type) [Field R] [CharZero R] (a a' : matrixSymplecticGroup g ℚ) :
    castInProof_59 R (a * a' - a' * a) =
      castInProof_59 R a ∘ castInProof_59 R a' - castInProof_59 R a' ∘ castInProof_59 R a := by
  funext b
  simp only [castInProof_59, castHomIdentity_9, map_sub, map_mul, Function.comp_apply, Pi.sub_apply]
  noncomm_ring

private lemma unfoldEqNegOfAddEqZeroLeft {a a' : matrixSymplecticGroup g ℚ} (ha : MatrixMatrixCondition a) (ha' : MatrixMatrixCondition a') :
    MatrixMatrixCondition (a * a' - a' * a) := by
  unfold MatrixMatrixCondition at *
  have left : aᵀ * J (Fin g) ℚ = -(J (Fin g) ℚ * a) := eq_neg_of_add_eq_zero_left ha
  have right : a'ᵀ * J (Fin g) ℚ = -(J (Fin g) ℚ * a') := eq_neg_of_add_eq_zero_left ha'
  rw [transpose_sub, transpose_mul, transpose_mul, Matrix.sub_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, left, right, Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, right, left]
  simp only [Matrix.neg_mul, neg_neg, Matrix.mul_sub, Matrix.mul_assoc]
  abel

private def lieSubalgebra_5 (Γ : Subgroup (submoduleAddSubmonoid g)) : LieSubalgebra ℚ (matrixSymplecticGroup g ℚ) where
  carrier := {a | MatrixMatrixCondition a ∧ CastCondition ℚ Γ a}
  add_mem' := by
    rintro a a' ⟨ha, hs⟩ ⟨ha', hs'⟩
    refine ⟨?_, ?_⟩
    · unfold MatrixMatrixCondition at *
      rw [transpose_add, Matrix.add_mul, Matrix.mul_add,
        show aᵀ * J (Fin g) ℚ + a'ᵀ * J (Fin g) ℚ + (J (Fin g) ℚ * a + J (Fin g) ℚ * a') =
          (aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * a) + (a'ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * a') by abel,
        ha, ha', add_zero]
    · rw [castIff] at *
      rw [castIdentity_47]
      exact add_mem hs hs'
  zero_mem' := by
    refine ⟨by simp [MatrixMatrixCondition], ?_⟩
    rw [castIff]
    have hzeroImpl : castInProof_59 ℚ (0 : matrixSymplecticGroup g ℚ) = 0 := by
      funext b
      simp [castInProof_59]
    rw [hzeroImpl]
    exact zero_mem _
  smul_mem' := by
    rintro q a ⟨ha, hs⟩
    refine ⟨?_, ?_⟩
    · unfold MatrixMatrixCondition at *
      rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, ha, smul_zero]
    · rw [castIff] at *
      rw [castIdentity_54]
      exact Submodule.smul_mem _ q hs
  lie_mem' := by
    rintro a a' ⟨ha, hs⟩ ⟨ha', hs'⟩
    rw [Ring.lie_def]
    refine ⟨unfoldEqNegOfAddEqZeroLeft ha ha', ?_⟩
    rw [castIff] at *
    rw [castIdentity_48]
    exact sub_mem (submoduleMembership_165 ℚ Γ hs hs') (submoduleMembership_165 ℚ Γ hs' hs)

private lemma castInProof_56 (R : Type) [Field R] [CharZero R] (γ : submoduleAddSubmonoid g) (b : matrixSymplecticGroup g ℚ) :
    (castMatrixMatrix ℚ γ b).map (Rat.cast : ℚ → R) = castMatrixMatrix R γ (b.map (Rat.cast : ℚ → R)) := by
  have hspImpl : ∀ δ : submoduleAddSubmonoid g, (castMatrix ℚ δ).map (Rat.cast : ℚ → R) = castMatrix R δ := by
    intro δ
    ext i j
    simp [castMatrix]
  simp only [castMatrixMatrix, castHomIdentity_9, map_mul] at hspImpl ⊢
  rw [hspImpl, hspImpl]

private lemma castLinearMap (R : Type) [Field R] [CharZero R] (Γ : Subgroup (submoduleAddSubmonoid g)) (a : matrixSymplecticGroup g ℚ)
    (h : CastCondition ℚ Γ a) : CastCondition R Γ a := by
  obtain ⟨s, c, hs, hq⟩ := h
  refine ⟨s, c, hs, fun b => ?_⟩
  set A := a.map (Rat.cast : ℚ → R)
  let F : matrixSymplecticGroup g R →ₗ[R] matrixSymplecticGroup g R := LinearMap.mulLeft R A - LinearMap.mulRight R A -
    ∑ γ ∈ s, (c γ : R) • (LinearMap.mulLeft R (castMatrix R γ) ∘ₗ LinearMap.mulRight R (castMatrix R γ⁻¹) -
      LinearMap.id)
  have hF : ∀ x, F x = A * x - x * A - ∑ γ ∈ s, (c γ : R) • (castMatrixMatrix R γ x - x) := by
    intro x
    simp [F, castMatrixMatrix, LinearMap.sum_apply, Matrix.mul_assoc]
  have hunit : ∀ i j, F (single i j 1) = 0 := by
    intro i j
    have hq' := congrArg (Rat.castHom R).mapMatrix (hq (single i j 1))
    have hself : (Rat.castHom ℚ).mapMatrix a = a := by
      ext k l
      simp
    have hsingle : (Rat.castHom R).mapMatrix (single i j (1 : ℚ)) = single i j 1 := by
      ext k l
      simp only [RingHom.mapMatrix_apply, single_apply, Matrix.map_apply]
      split_ifs <;> simp
    have hsmulImpl : ∀ (q : ℚ) (M : matrixSymplecticGroup g ℚ),
        (Rat.castHom R).mapMatrix (q • M) = (q : R) • (Rat.castHom R).mapMatrix M := by
      intro q M
      ext k l
      simp
    have hconj : ∀ (γ : submoduleAddSubmonoid g) (M : matrixSymplecticGroup g ℚ),
        (Rat.castHom R).mapMatrix (castMatrixMatrix ℚ γ M) = castMatrixMatrix R γ ((Rat.castHom R).mapMatrix M) :=
      fun γ M => castInProof_56 R γ M
    simp only [castHomIdentity_9, map_sub, map_mul, map_sum, hself, Rat.cast_id, hsmulImpl, hconj,
      hsingle] at hq'
    rw [hF, sub_eq_zero]
    exact hq'
  have hzeroImpl : F b = 0 := by
    rw [Matrix.matrix_eq_sum_single b, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [show single i j (b i j) = b i j • single i j (1 : R) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, hunit, smul_zero]
  rw [hF] at hzeroImpl
  exact sub_eq_zero.1 hzeroImpl

theorem lieSubalgebraIff : SubgroupLieSubalgebraCondition := by
  intro g Γ
  exact ⟨⟨lieSubalgebra_5 Γ, fun a => Iff.rfl⟩,
    fun a ha => ⟨castLinearMap ℝ Γ a ha, castLinearMap ℂ Γ a ha⟩⟩

end SiegelModularVarieties.SequenceOfBlowupsCondition
