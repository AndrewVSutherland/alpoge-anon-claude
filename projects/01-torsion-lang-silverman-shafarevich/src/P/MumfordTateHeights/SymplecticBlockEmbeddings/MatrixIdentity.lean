import P.MumfordTateHeights.SymplecticBlockEmbeddings.LieToR

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.MumfordTateBounds.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem toRIdentity_2 (A B : matrixSymplecticGroup g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem toRIdentity_5 (A B : matrixSymplecticGroup g ℚ) : toR (A - B) = toR A - toR B := by ext; simp [toR]
theorem toRIdentity_4 (A B : matrixSymplecticGroup g ℚ) : toR (A + B) = toR A + toR B := by ext; simp [toR]
theorem toRIdentity_3 (c : ℚ) (A : matrixSymplecticGroup g ℚ) : toR (c • A) = (c : ℝ) • toR A := by ext; simp [toR]
theorem toREqTrace (A : matrixSymplecticGroup g ℚ) : (toR A).trace = (A.trace : ℚ) := by simp [toR, trace]
theorem toRIdentity_7 : toR (J (Fin g) ℚ) = J (Fin g) ℝ := Matrix.map_J _ (Rat.castHom ℝ)
theorem mulIdentity_12 (A B : matrixSymplecticGroup g ℤ) : derivationInProof (A * B) = derivationInProof A * derivationInProof B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem derivationIdentity_5 (A B : matrixSymplecticGroup g ℤ) : derivationInProof (A - B) = derivationInProof A - derivationInProof B := by ext; simp [derivationInProof]
theorem derivationIdentity_9 (A B : matrixSymplecticGroup g ℤ) : derivationInProof (A + B) = derivationInProof A + derivationInProof B := by ext; simp [derivationInProof]
theorem mapApplyMatrixEq (c : ℤ) (A : matrixSymplecticGroup g ℤ) : derivationInProof (c • A) = (c : ℚ) • derivationInProof A :=
  Matrix.ext fun i j => Int.cast_mul c (A i j)
theorem derivationEqTrace (A : matrixSymplecticGroup g ℤ) : (derivationInProof A).trace = (A.trace : ℤ) := by simp [derivationInProof, trace]
theorem oneApplyCastInjectiveEq : derivationInProof (J (Fin g) ℤ) = J (Fin g) ℚ := Matrix.map_J _ (Int.castRingHom ℚ)
theorem oneIdentity_5 : derivationInProof (1 : matrixSymplecticGroup g ℤ) = 1 := Matrix.map_one _ (by simp) (by simp)
theorem injectiveInProof_6 {A B : matrixSymplecticGroup g ℤ} (h : derivationInProof A = derivationInProof B) : A = B := Matrix.ext fun i j => by
  simpa [derivationInProof] using congrFun (congrFun h i) j
theorem toRDerivation (A : matrixSymplecticGroup g ℤ) : toR (derivationInProof A) = matrixInProof_33 A := by ext; simp [toR, derivationInProof, matrixInProof_33]

theorem evalIff (A : matrixSymplecticGroup g ℚ) : ∃ (m : ℤ) (B : matrixSymplecticGroup g ℤ), (m : ℚ) ≠ 0 ∧ derivationInProof B = (m : ℚ) • A := by
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => A p.1 p.2
  choose c hc using hm
  exact ⟨m, of fun i j => c (i, j), Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero m.2),
    Matrix.ext fun i j => by simpa [derivationInProof] using hc (i, j)⟩

variable {𝔩 lieInProof_138 : Lie g} {τ : Pt g} {Y Z : matrixSymplecticGroup g ℝ}

theorem submoduleIff {P : Submodule ℝ (matrixSymplecticGroup g ℝ)} (h : ∀ A ∈ 𝔩, toR A ∈ P) : submoduleInProof_2 𝔩 ≤ P :=
  Submodule.span_le.2 (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)
theorem toRMemSubmodule {A} (h : A ∈ 𝔩) : toR A ∈ submoduleInProof_2 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem submoduleBound (h : 𝔩 ≤ lieInProof_138) : submoduleInProof_2 𝔩 ≤ submoduleInProof_2 lieInProof_138 := submoduleIff fun _ hA => toRMemSubmodule (h hA)
theorem mulMemSubmodule_2 (h : SubSubmoduleCondition 𝔩 τ) (hY : Y ∈ submoduleInProof_2 𝔩) : ofRealIdentity τ * Y - Y * ofRealIdentity τ ∈ submoduleInProof_2 𝔩 :=
  submoduleIff (P := (submoduleInProof_2 𝔩).comap (LinearMap.mulLeft ℝ (ofRealIdentity τ) - LinearMap.mulRight ℝ (ofRealIdentity τ))) h.2.2 hY
theorem mulIdentity_32 (h : ∀ A ∈ 𝔩, Z * toR A = toR A * Z) (hY : Y ∈ submoduleInProof_2 𝔩) : Z * Y = Y * Z :=
  submoduleIff (P := LinearMap.eqLocus (LinearMap.mulLeft ℝ Z) (LinearMap.mulRight ℝ Z)) h hY
theorem traceEqZero_4 (h : ∀ A ∈ 𝔩, (Z * toR A).trace = 0) (hY : Y ∈ submoduleInProof_2 𝔩) : (Z * Y).trace = 0 :=
  submoduleIff (P := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ Z)) h hY
theorem submoduleIffLinearMap (h : MatrixMatrixCondition 𝔩) (hY : Y ∈ submoduleInProof_2 𝔩) : SubringIsHomogeneousOneData Y :=
  submoduleIff (P := LinearMap.ker (LinearMap.mulRight ℝ (J (Fin g) ℝ) ∘ₗ
    (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap + LinearMap.mulLeft ℝ (J (Fin g) ℝ))) (fun A hA => by
      have := congrArg toR (h A hA)
      rw [toRIdentity_4, toRIdentity_2, toRIdentity_2, toRIdentity_7] at this
      exact this.trans (Matrix.map_zero _ (by simp))) hY
theorem submoduleIdentity_4 (h4 : ModelSequenceOfBlowupsCondition) (𝔩 lieInProof_138 : Lie g) : submoduleInProof_2 (𝔩 ⊓ lieInProof_138) = submoduleInProof_2 𝔩 ⊓ submoduleInProof_2 lieInProof_138 := by
  have := (h4 g).1 {𝔩, lieInProof_138}
  rwa [sInf_pair, iInf_pair] at this
theorem traceIdentity_7 {R : Type} [CommRing R] (a b c : matrixSymplecticGroup g R) :
    ((a * b - b * a) * c).trace = (a * (b * c - c * b)).trace := by
  rw [sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc b, trace_mul_comm b, mul_assoc, mul_assoc]
theorem matrixIdentity_255 (τ : Pt g) : J (Fin g) ℝ * matrixInProof_17 τ = ofRealIdentity τ := by simp [matrixInProof_17, ← mul_assoc, J_squared]

end SiegelModularVarieties.MumfordTateBounds.T
