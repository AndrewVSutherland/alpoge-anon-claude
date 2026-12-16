import Mathlib
import P.SiegelModularVarieties.SiegelSpaceAction.SymFromRows

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelModularVarieties.SequenceOfBlowupsCondition

variable {g : ℕ}

private def aevalDistinct_3 (γ : matrixSymplecticGroup g ℤ) (τ : Pt g) : Pt g :=
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂

private lemma symIdentity_2 (τ : Pt g) (hτ : τ.IsSymm) : sym (isTranscendenceBasisEqTrdeg τ) = τ := by
  ext i j
  by_cases h : i ≤ j
  · simp [sym, isTranscendenceBasisEqTrdeg, h]
  · simp only [sym, isTranscendenceBasisEqTrdeg, of_apply]
    rw [dite_eq_right_of_eq_false (eq_false h)]
    exact (hτ.apply j i).symm

private lemma symEqV (v : submoduleInProof_9 g) : isTranscendenceBasisEqTrdeg (sym v) = v := by
  funext p
  simp [sym, isTranscendenceBasisEqTrdeg, p.2]

private lemma symIsSymm_2 (v : submoduleInProof_9 g) : (sym v).IsSymm := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [sym, h.le, not_le.mpr h]
  · rfl
  · simp [sym, h.le, not_le.mpr h]

private lemma castFromRows (γ : submoduleAddSubmonoid g) (τ : Pt g) :
    castMatrix ℂ γ * fromRows τ (1 : Pt g) = fromRows (aevalDistinct_3 γ.1 τ) (den γ.1 τ) := by
  unfold castMatrix
  conv_lhs => rw [← fromBlocks_toBlocks (γ.1.map (Int.cast : ℤ → ℂ))]
  rw [fromBlocks_mul_fromRows]
  simp [den, aevalDistinct_3]

private lemma castMatrixEqMatrix_2 (γ : submoduleAddSubmonoid g) :
    (castMatrix ℂ γ)ᵀ * Matrix.J (Fin g) ℂ * castMatrix ℂ γ = Matrix.J (Fin g) ℂ := by
  have h := congrArg (fun M => M.map (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff'.mp γ.2)
  simp only [Matrix.map_mul, Matrix.transpose_map, Matrix.map_J] at h
  simpa [castMatrix] using h

private lemma fromRowsEqMul_3 (X N : Pt g) :
    (fromRows X N)ᵀ * Matrix.J (Fin g) ℂ * fromRows X N = Nᵀ * X - Xᵀ * N := by
  rw [transpose_fromRows, Matrix.J, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp [sub_eq_add_neg, add_comm]

private lemma denEqAevalDistinct (γ : submoduleAddSubmonoid g) (τ : Pt g) (hτ : τ.IsSymm) :
    (den γ.1 τ)ᵀ * aevalDistinct_3 γ.1 τ = (aevalDistinct_3 γ.1 τ)ᵀ * den γ.1 τ := by
  have e1 := fromRowsEqMul_3 (aevalDistinct_3 γ.1 τ) (den γ.1 τ)
  rw [← castFromRows, transpose_mul] at e1
  set P := fromRows τ (1 : Pt g)
  set G := castMatrix ℂ γ
  rw [← Matrix.mul_assoc (Pᵀ * Gᵀ * Matrix.J (Fin g) ℂ) G P, Matrix.mul_assoc Pᵀ Gᵀ,
    Matrix.mul_assoc Pᵀ (Gᵀ * Matrix.J (Fin g) ℂ) G, castMatrixEqMatrix_2, fromRowsEqMul_3, hτ.eq] at e1
  simp only [transpose_one, Matrix.one_mul, Matrix.mul_one, sub_self] at e1
  exact (sub_eq_zero.mp e1.symm)

private lemma arithmeticActionIsSymm (γ : submoduleAddSubmonoid g) (τ : Pt g) (hτ : τ.IsSymm) (hN : (den γ.1 τ).det ≠ 0) :
    (arithmeticActionImpl γ.1 τ).IsSymm := by
  have hu : IsUnit (den γ.1 τ).det := isUnit_iff_ne_zero.mpr hN
  have key := denEqAevalDistinct γ τ hτ
  change (aevalDistinct_3 γ.1 τ * (den γ.1 τ)⁻¹)ᵀ = aevalDistinct_3 γ.1 τ * (den γ.1 τ)⁻¹
  calc (aevalDistinct_3 γ.1 τ * (den γ.1 τ)⁻¹)ᵀ
      = ((den γ.1 τ)⁻¹)ᵀ * ((aevalDistinct_3 γ.1 τ)ᵀ * den γ.1 τ) * (den γ.1 τ)⁻¹ := by
        rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = (den γ.1 τ * (den γ.1 τ)⁻¹)ᵀ * aevalDistinct_3 γ.1 τ * (den γ.1 τ)⁻¹ := by
        rw [← key, transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = aevalDistinct_3 γ.1 τ * (den γ.1 τ)⁻¹ := by
        rw [mul_nonsing_inv _ hu, transpose_one, Matrix.one_mul]

private lemma castMatrixEqFromRows_2 (γ : submoduleAddSubmonoid g) (τ : Pt g) (hN : (den γ.1 τ).det ≠ 0) :
    castMatrix ℂ γ * fromRows τ (1 : Pt g) = fromRows (arithmeticActionImpl γ.1 τ) (1 : Pt g) * den γ.1 τ := by
  rw [castFromRows, fromRows_mul, Matrix.one_mul]
  change _ = fromRows (aevalDistinct_3 γ.1 τ * (den γ.1 τ)⁻¹ * den γ.1 τ) _
  rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hN), Matrix.mul_one]

private lemma castMatrixIdentity (γ' γ : submoduleAddSubmonoid g) : castMatrix ℂ (γ' * γ) = castMatrix ℂ γ' * castMatrix ℂ γ :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

private lemma castMatrixEqFromRows (γ' γ : submoduleAddSubmonoid g) (τ : Pt g) (hN : (den γ.1 τ).det ≠ 0) :
    castMatrix ℂ (γ' * γ) * fromRows τ (1 : Pt g) =
      fromRows (aevalDistinct_3 γ'.1 (arithmeticActionImpl γ.1 τ) * den γ.1 τ) (den γ'.1 (arithmeticActionImpl γ.1 τ) * den γ.1 τ) := by
  rw [castMatrixIdentity, Matrix.mul_assoc, castMatrixEqFromRows_2 γ τ hN, ← Matrix.mul_assoc,
    castFromRows, fromRows_mul]

private lemma symGt_2 (s : Set (submoduleInProof_9 g)) : AnalyticOnNhdMatrixCondition ℂ (fun w : submoduleInProof_9 g => sym w) s := by
  intro i j w _
  by_cases h : i ≤ j
  · simp only [sym, of_apply, dite_eq_left_of_eq_true (eq_true h)]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : matrixInProof_34 g => ℂ) ⟨(i, j), h⟩).analyticAt w
  · simp only [sym, of_apply, dite_eq_right_of_eq_false (eq_false h)]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : matrixInProof_34 g => ℂ) ⟨(j, i), le_of_not_ge h⟩).analyticAt w

private lemma submoduleGtSym (hU : U1Impl) (M K : Pt g) (s : Set (submoduleInProof_9 g)) :
    AnalyticOnNhdMatrixCondition ℂ (fun w : submoduleInProof_9 g => M * sym w + K) s := by
  have hM : AnalyticOnNhdMatrixCondition ℂ (fun _ : submoduleInProof_9 g => M) s := fun i j w _ => analyticAt_const
  have hp := ((hU ℂ (submoduleInProof_9 g) s).1 (Fin g) (Fin g) (Fin g) _ _ hM (symGt_2 s)).1
  intro i j w hw
  exact (hp i j w hw).add analyticAt_const

private lemma analyticAtSubmodule_2 (hU : U1Impl) (γ : submoduleAddSubmonoid g) (v : submoduleInProof_9 g) (hN : (den γ.1 (sym v)).det ≠ 0) :
    AnalyticAt ℂ (submoduleInProof_13 γ) v := by
  have hX := submoduleGtSym hU ((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₁)
    ((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) {v}
  have hD := submoduleGtSym hU ((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₁)
    ((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₂) {v}
  have hI := ((hU ℂ (submoduleInProof_9 g) {v}).2.2 (Fin g) _ hD).2.2 (fun w hw => by
    rw [Set.mem_singleton_iff.mp hw]; exact hN)
  have hP := ((hU ℂ (submoduleInProof_9 g) {v}).1 (Fin g) (Fin g) (Fin g) _ _ hX hI).1
  exact analyticAt_pi_iff.mpr fun p => hP p.1.1 p.1.2 v rfl

theorem arithmeticActionSym : IdealConditionIsOpenCondition := by
  intro hU g v
  refine ⟨?_, fun γ hN => ?_⟩
  · have h1 : arithmeticActionImpl (1 : submoduleAddSubmonoid g).1 (sym v) = sym v := by
      have e : ((1 : submoduleAddSubmonoid g).1).map (Int.cast : ℤ → ℂ) = fromBlocks 1 0 0 1 := by
        rw [fromBlocks_one]
        exact Matrix.map_one _ Int.cast_zero Int.cast_one
      simp only [arithmeticActionImpl, den]
      rw [e, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
        toBlocks_fromBlocks₂₂]
      simp
    simp only [submoduleInProof_13, h1, symEqV]
  have hsym : sym (submoduleInProof_13 γ v) = arithmeticActionImpl γ.1 (sym v) :=
    symIdentity_2 _ (arithmeticActionIsSymm γ _ (symIsSymm_2 v) hN)
  refine ⟨analyticAtSubmodule_2 hU γ v hN, hsym, ?_, fun γ' => ?_⟩
  · rw [hsym]
    exact castMatrixEqFromRows_2 γ (sym v) hN
  · have e := castMatrixEqFromRows γ' γ (sym v) hN
    rw [castFromRows] at e
    obtain ⟨e1, e2⟩ := fromRows_inj e
    refine ⟨by rw [hsym]; exact e2, ?_⟩
    show isTranscendenceBasisEqTrdeg _ = isTranscendenceBasisEqTrdeg (arithmeticActionImpl γ'.1 (sym (submoduleInProof_13 γ v)))
    rw [hsym]
    congr 1
    change aevalDistinct_3 (γ' * γ).1 (sym v) * (den (γ' * γ).1 (sym v))⁻¹ =
      aevalDistinct_3 γ'.1 (arithmeticActionImpl γ.1 (sym v)) * (den γ'.1 (arithmeticActionImpl γ.1 (sym v)))⁻¹
    rw [e1, e2, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (den γ.1 (sym v)),
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hN), Matrix.one_mul]

end SiegelModularVarieties.SequenceOfBlowupsCondition
