import Mathlib
import P.SiegelSubdomainBounds.SiegelReductionTheory.ToRIsCompact
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.Zmultiples
import P.SiegelSubdomainBounds.SiegelReductionTheory.KroneckerMap
import P.SiegelSubdomainBounds.SiegelReductionTheory.MvPolynomial
import P.SiegelSubdomainBounds.SiegelReductionTheory.HcMin
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties
open Matrix

variable {g : ℕ}

private lemma mulIdentity_21 {κ : Type} [Fintype κ] (A B : Matrix κ κ ℤ) :
    matrixInProof_33 (A * B) = matrixInProof_33 A * matrixInProof_33 B := by
  unfold matrixInProof_33
  exact Matrix.map_mul (f := Int.castRingHom ℝ) (L := A) (M := B)

private lemma matrixEqOne_63 {κ : Type} [DecidableEq κ] : matrixInProof_33 (1 : Matrix κ κ ℤ) = 1 := by
  unfold matrixInProof_33
  exact Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma castMatrixEqMatrix_2 (γ : submoduleAddSubmonoid g) :
    (matrixInProof_33 γ.1)ᵀ * J (Fin g) ℝ * matrixInProof_33 γ.1 = J (Fin g) ℝ := by
  have h := congrArg (fun M : matrixSymplecticGroup g ℤ => M.map (Int.castRingHom ℝ))
    (SymplecticGroup.mem_iff'.mp γ.2)
  simp only [Matrix.map_mul, transpose_map, map_J] at h
  simpa [matrixInProof_33] using h

private lemma toRCast (A : matrixSymplecticGroup g ℤ) : toR (derivationInProof A) = matrixInProof_33 A := by
  ext i j
  simp [toR, derivationInProof, matrixInProof_33]

theorem hsurjPushNeg : CharZeroSubmoduleCondition := by
  intro g c hc
  obtain ⟨c', hc', mvPolynomialInProof_11⟩ := mvPolynomialInProof_101 g c hc
  obtain ⟨C, hC⟩ := hcMin (idealMvPowerSeries_2 g ⊕ idealMvPowerSeries_2 g) c' hc'
  have hν : (0 : ℝ) < 4 * g + 1 := by positivity
  have key : ∀ γ ∈ {γ : submoduleAddSubmonoid g | ∃ τ, MatrixIsSymmHermiteHermiteData c τ ∧ MatrixIsSymmHermiteHermiteData c (arithmeticActionImpl γ.1 τ)}, ∀ i j,
      |(γ.1 i j : ℝ)| ≤ C * (4 * g + 1) := by
    rintro γ ⟨τ, hτ, hSiegelIdentity⟩ i j
    obtain ⟨hW, -⟩ := mvPolynomialInProof_11 τ hτ
    obtain ⟨hW', -⟩ := mvPolynomialInProof_11 _ hSiegelIdentity
    have hP := ((kroneckerMapInProof _ _ c' (matrixInProof_17 τ) _ hc' hW).2 (matrixInProof_17 (arithmeticActionImpl γ.1 τ)) _ hW').2
    set G := matrixInProof_33 γ.1 with hG
    set H := matrixInProof_33 (γ⁻¹).1 with hH
    set K := ofRealIdentity τ with hK
    have hGH : G * H = 1 := by
      rw [hG, hH, ← mulIdentity_21, ← matrixEqOne_63]
      exact congrArg (fun γ : submoduleAddSubmonoid g => matrixInProof_33 γ.1) (mul_inv_cancel γ)
    have hHG : H * G = 1 := by
      rw [hG, hH, ← mulIdentity_21, ← matrixEqOne_63]
      exact congrArg (fun γ : submoduleAddSubmonoid g => matrixInProof_33 γ.1) (inv_mul_cancel γ)
    obtain ⟨hZmultiples_9, hZmultiples_8, -, hZmultiples_7⟩ := zmultiplesInProof g
    have hcx : ofRealIdentity (arithmeticActionImpl γ.1 τ) = G * K * H := by
      rw [hZmultiples_9, (hZmultiples_7 _ (hZmultiples_8 γ).1).2 τ hτ.1 |>.2.1, toRCast, inv_eq_right_inv hGH]
    have hS := castMatrixEqMatrix_2 γ
    rw [← hG] at hS
    have hHJ : Hᵀ * J (Fin g) ℝ = J (Fin g) ℝ * G := by
      calc Hᵀ * J (Fin g) ℝ = Hᵀ * ((Gᵀ * J (Fin g) ℝ) * G) := by rw [hS]
        _ = (G * H)ᵀ * J (Fin g) ℝ * G := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
        _ = J (Fin g) ℝ * G := by rw [hGH, transpose_one, Matrix.one_mul]
    have h1 : Gᵀ * matrixInProof_17 (arithmeticActionImpl γ.1 τ) = matrixInProof_17 τ * H := by
      simp only [matrixInProof_17, hcx, ← hK]
      calc Gᵀ * -(J (Fin g) ℝ * (G * K * H)) = -((Gᵀ * J (Fin g) ℝ * G) * K * H) := by
            simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = -(J (Fin g) ℝ * K) * H := by rw [hS, Matrix.neg_mul]
    have h2 : Hᵀ * matrixInProof_17 τ = matrixInProof_17 (arithmeticActionImpl γ.1 τ) * G := by
      simp only [matrixInProof_17, hcx, ← hK]
      calc Hᵀ * -(J (Fin g) ℝ * K) = -((Hᵀ * J (Fin g) ℝ) * K) := by
            simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = -(J (Fin g) ℝ * (G * K * H)) * G := by
            rw [hHJ, Matrix.neg_mul]
            simp only [Matrix.mul_assoc, hHG, Matrix.mul_one]
    set A : Matrix (idealMvPowerSeries_2 g ⊕ idealMvPowerSeries_2 g) (idealMvPowerSeries_2 g ⊕ idealMvPowerSeries_2 g) ℤ := fromBlocks 0 (γ⁻¹).1 γ.1 0 with hA
    set P := fromBlocks (matrixInProof_17 τ) 0 0 (matrixInProof_17 (arithmeticActionImpl γ.1 τ)) with hPdef
    have hR : matrixInProof_33 A = fromBlocks 0 H G 0 := by
      simp only [hA, hG, hH, matrixInProof_33, fromBlocks_map, Matrix.map_zero _ Int.cast_zero]
    have hcomm : (matrixInProof_33 A)ᵀ * P = P * matrixInProof_33 A := by
      rw [hR, hPdef, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
      simp [h1, h2]
    have hCardLeR : matrixInProof_33 A * matrixInProof_33 A = 1 := by
      rw [hR, fromBlocks_multiply]
      simp [hGH, hHG]
    obtain ⟨hL1Impl, -⟩ := coefficientNormInProof_2 g
    have hdetImpl : IsUnit P.det := by
      rw [hPdef, det_fromBlocks_zero₂₁, (hL1Impl τ hτ.1).2.2.2.1, (hL1Impl _ hSiegelIdentity.1).2.2.2.1, mul_one]
      exact isUnit_one
    have htrImpl : ((matrixInProof_33 A)ᵀ * P * matrixInProof_33 A * P⁻¹).trace ≤ 4 * g + 1 := by
      rw [hcomm, Matrix.mul_assoc P, hCardLeR, Matrix.mul_one, mul_nonsing_inv P hdetImpl, trace_one]
      simp only [Fintype.card_sum, Fintype.card_fin]
      push_cast
      linarith
    have hspanImpl : P⁻¹ * (matrixInProof_33 A)ᵀ * P ∈ Submodule.span ℝ (matrixInProof_33 '' {A}) := by
      rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, nonsing_inv_mul P hdetImpl, Matrix.one_mul]
      exact Submodule.subset_span (Set.mem_image_of_mem _ rfl)
    have hb := hC P _ _ {A} hP hν (by rintro B rfl; exact htrImpl) A rfl hspanImpl (Sum.inr i) (Sum.inl j)
    simpa [hA] using hb
  obtain ⟨N, hN⟩ := exists_nat_ge (C * (4 * g + 1))
  have hfin : ((Set.univ : Set (idealMvPowerSeries_2 g)).pi fun _ =>
      (Set.univ : Set (idealMvPowerSeries_2 g)).pi fun _ => Set.Icc (-(N : ℤ)) N).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine (hfin.preimage (f := fun γ : submoduleAddSubmonoid g => (γ.1 : idealMvPowerSeries_2 g → idealMvPowerSeries_2 g → ℤ))
    Subtype.val_injective.injOn).subset ?_
  intro γ hγ i _ j _
  have h := (key γ hγ i j).trans hN
  rw [Set.mem_Icc, ← abs_le]
  exact_mod_cast h

end SiegelModularVarieties
