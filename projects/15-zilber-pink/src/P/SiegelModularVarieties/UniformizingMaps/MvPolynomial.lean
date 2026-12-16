import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.TorsionPoints
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps.subringInProof_36
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition OptimalSubvarieties.UniformizingMaps

theorem mulEqOne_54 {g : ℕ} (γ : submoduleAddSubmonoid g) : castMatrix ℝ γ⁻¹ * castMatrix ℝ γ = 1 := by
  have h : ((γ⁻¹ * γ : submoduleAddSubmonoid g) : matrixSymplecticGroup g ℤ) = 1 := by rw [inv_mul_cancel]; rfl
  have h2 : (((γ⁻¹ : submoduleAddSubmonoid g) : matrixSymplecticGroup g ℤ) * (γ : matrixSymplecticGroup g ℤ)).map (Int.castRingHom ℝ) = 1 := by
    rw [show ((γ⁻¹ : submoduleAddSubmonoid g) : matrixSymplecticGroup g ℤ) * (γ : matrixSymplecticGroup g ℤ) = ((γ⁻¹ * γ : submoduleAddSubmonoid g) : matrixSymplecticGroup g ℤ) from rfl, h]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [Matrix.map_mul] at h2
  exact h2

theorem matrixIdentity_1231 (g : ℕ) : (Matrix.J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = Matrix.J (Fin g) ℝ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply, apply_ite]

theorem castMatrixEqMatrix_3 {g : ℕ} (γ : submoduleAddSubmonoid g) : (castMatrix ℝ γ)ᵀ * Matrix.J (Fin g) ℝ * castMatrix ℝ γ = Matrix.J (Fin g) ℝ := by
  have h : (γ : matrixSymplecticGroup g ℤ)ᵀ * Matrix.J (Fin g) ℤ * (γ : matrixSymplecticGroup g ℤ) = Matrix.J (Fin g) ℤ :=
    SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrArg (fun M : matrixSymplecticGroup g ℤ => M.map (Int.castRingHom ℝ)) h
  simp only [Matrix.map_mul] at h2
  rw [Matrix.transpose_map] at h2
  have hJImpl : (Matrix.J (Fin g) ℤ).map (Int.castRingHom ℝ) = Matrix.J (Fin g) ℝ := matrixIdentity_1231 g
  rw [hJImpl] at h2
  exact h2

def mvPolynomialInProof_37 (g : ℕ) : nonUnitalSubalgebra g → nonUnitalSubalgebra g → MvPolynomial (nonUnitalSubalgebra g × nonUnitalSubalgebra g) ℝ :=
  fun i j => ∑ k, MvPolynomial.C ((-Matrix.J (Fin g) ℝ) i k) * MvPolynomial.X (k, j)

theorem mvPolynomialEqMatrix_13 {g : ℕ} (J : matrixSymplecticGroup g ℝ) : matrixMvPolynomial_6 (mvPolynomialInProof_37 g) J = -Matrix.J (Fin g) ℝ * J := by
  ext i j
  simp [matrixMvPolynomial_6, mvPolynomialInProof_37, Matrix.mul_apply, map_sum]

theorem submoduleSym_2 : IdealConditionFromBlocksCondition := by
  intro u1 j1Impl hValuationSubringGtPowerSeries hPowerSeriesGt g
  have hJJ : ∀ v ∈ submoduleInProof_11 g, castAddNatAdd v * castAddNatAdd v = -1 := fun v hvImpl => (j1Impl g (sym v) hvImpl).2.1.1
  have hpos : ∀ v ∈ submoduleInProof_11 g, (-(Matrix.J (Fin g) ℝ * castAddNatAdd v)).PosDef := fun v hvImpl => (j1Impl g (sym v) hvImpl).2.1.2.2
  refine ⟨⟨MatrixMatrixMvPolynomialSymData.mk (MonoidHom.mk (OneHom.mk (fun γ : submoduleAddSubmonoid g => (γ : matrixSymplecticGroup g ℤ)) rfl) fun _ _ => rfl) LinearMap.id
      (mvPolynomialInProof_37 g) ?_ ?_ ?_, fun _ => rfl, fun _ => rfl, fun v => ?_⟩,
    ⟨MatrixMatrixMvPolynomialSymData.mk 1 0 (fun _ _ => 1) ?_ ?_ ?_, fun _ => rfl, fun _ => rfl⟩⟩
  · intro v hvImpl
    rw [mvPolynomialEqMatrix_13, neg_mul]
    exact hpos v hvImpl
  · intro γ v hvImpl
    change (castMatrix ℝ γ)ᵀ * matrixMvPolynomial_6 (mvPolynomialInProof_37 g) (castAddNatAdd (submoduleInProof_13 γ v)) * castMatrix ℝ γ = matrixMvPolynomial_6 (mvPolynomialInProof_37 g) (castAddNatAdd v)
    rw [mvPolynomialEqMatrix_13, mvPolynomialEqMatrix_13, ((hValuationSubringGtPowerSeries g).2.2 γ).2 v hvImpl]
    unfold castMatrixMatrix
    have e : (castMatrix ℝ γ)ᵀ * (-Matrix.J (Fin g) ℝ * (castMatrix ℝ γ * castAddNatAdd v * castMatrix ℝ γ⁻¹)) * castMatrix ℝ γ =
        -((castMatrix ℝ γ)ᵀ * Matrix.J (Fin g) ℝ * castMatrix ℝ γ) * castAddNatAdd v * (castMatrix ℝ γ⁻¹ * castMatrix ℝ γ) := by noncomm_ring
    rw [e, castMatrixEqMatrix_3, mulEqOne_54, mul_one]
  · intro v hvImpl w
    have hf : ∀ y, matrixMvPolynomial_6 (mvPolynomialInProof_37 g) (castAddNatAdd y) = -Matrix.J (Fin g) ℝ * castAddNatAdd y := fun y => mvPolynomialEqMatrix_13 _
    simp only [hf]
    obtain ⟨-, hd⟩ := (u1 ℝ (submoduleInProof_9 g) (submoduleInProof_11 g)).1 (nonUnitalSubalgebra g) (nonUnitalSubalgebra g) (nonUnitalSubalgebra g) (fun _ => -Matrix.J (Fin g) ℝ) castAddNatAdd
      (fun i j => analyticOnNhd_const) (hValuationSubringGtPowerSeries g).2.1
    rw [hd v hvImpl w, (hPowerSeriesGt g v hvImpl w).1]
    have h0 : matrixInProof_35 ℝ (fun _ : submoduleInProof_9 g => -Matrix.J (Fin g) ℝ) v w = 0 := by
      ext i j
      simp [matrixInProof_35]
    rw [h0, zero_mul, zero_add]
    change -Matrix.J (Fin g) ℝ * matrixInProof_35 ℝ castAddNatAdd v w = -Matrix.J (Fin g) ℝ * castAddNatAdd v * -(castAddNatAdd v * matrixInProof_35 ℝ castAddNatAdd v w)
    have e : -Matrix.J (Fin g) ℝ * castAddNatAdd v * -(castAddNatAdd v * matrixInProof_35 ℝ castAddNatAdd v w) =
        Matrix.J (Fin g) ℝ * (castAddNatAdd v * castAddNatAdd v) * matrixInProof_35 ℝ castAddNatAdd v w := by noncomm_ring
    rw [e, hJJ v hvImpl]
    noncomm_ring
  · exact mvPolynomialEqMatrix_13 _ |>.trans (neg_mul _ _)
  · intro v _
    have : matrixMvPolynomial_6 (g := g) (fun _ _ : Unit => (1 : MvPolynomial (nonUnitalSubalgebra g × nonUnitalSubalgebra g) ℝ)) (castAddNatAdd v) = 1 := by
      ext i j
      simp [matrixMvPolynomial_6, Subsingleton.elim i j]
    rw [this]
    exact Matrix.PosDef.one
  · intro γ v _
    simp [matrixMvPolynomial_6]
  · intro v _ w
    simp [matrixMvPolynomial_6, matrixInProof_35] <;> rfl

end OptimalSubvarieties.UniformizingMaps.subringInProof_36
