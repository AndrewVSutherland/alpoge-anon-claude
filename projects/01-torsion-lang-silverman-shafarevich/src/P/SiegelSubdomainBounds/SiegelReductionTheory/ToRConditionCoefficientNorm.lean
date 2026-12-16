import Mathlib
import P.SiegelSubdomainBounds.SiegelReductionTheory.ToRIsCompact
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private def ToRCondition_2 (𝔩 : Lie g) (w : matrixSymplecticGroup g ℝ) : Prop := ∀ A ∈ 𝔩, w * toR A = toR A * w

private lemma ToRCondition_2.mulIdentity_32 {𝔩 : Lie g} {w : matrixSymplecticGroup g ℝ} (hw : ToRCondition_2 𝔩 w) :
    ∀ Y ∈ submoduleInProof_2 𝔩, w * Y = Y * w := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨A, hA, rfl⟩ := hY
    exact hw A hA
  | zero => simp
  | add Y Z _ _ hY hZImpl => rw [mul_add, add_mul, hY, hZImpl]
  | smul c Y _ hY => rw [mul_smul_comm, smul_mul_assoc, hY]

private lemma ToRCondition_2.add {𝔩 : Lie g} {v w : matrixSymplecticGroup g ℝ} (hvImpl : ToRCondition_2 𝔩 v) (hw : ToRCondition_2 𝔩 w) :
    ToRCondition_2 𝔩 (v + w) := fun A hA => by rw [add_mul, mul_add, hvImpl A hA, hw A hA]

private lemma ToRCondition_2.existsCharZeroIsAlgClosed {𝔩 : Lie g} {w : matrixSymplecticGroup g ℝ} (hw : ToRCondition_2 𝔩 w) : ToRCondition_2 𝔩 (-w) :=
  fun A hA => by rw [neg_mul, mul_neg, hw A hA]

private lemma ToRCondition_2.smul {𝔩 : Lie g} {w : matrixSymplecticGroup g ℝ} (c : ℝ) (hw : ToRCondition_2 𝔩 w) : ToRCondition_2 𝔩 (c • w) :=
  fun A hA => by rw [smul_mul_assoc, mul_smul_comm, hw A hA]

private lemma ToRCondition_2.mLeLog {𝔩 : Lie g} {τ : Pt g} (hN : SubSubmoduleCondition 𝔩 τ) {w : matrixSymplecticGroup g ℝ} (hw : ToRCondition_2 𝔩 w) :
    ToRCondition_2 𝔩 (ofRealIdentity τ * w - w * ofRealIdentity τ) := by
  intro A hA
  have h := hw.mulIdentity_32 _ (hN.2.2 A hA)
  have hA' := hw A hA
  calc (ofRealIdentity τ * w - w * ofRealIdentity τ) * toR A
      = ofRealIdentity τ * (w * toR A) - w * (ofRealIdentity τ * toR A - toR A * ofRealIdentity τ) - w * toR A * ofRealIdentity τ := by
        simp only [mul_sub, sub_mul, mul_assoc]; abel
    _ = toR A * (ofRealIdentity τ * w - w * ofRealIdentity τ) := by
        rw [h, hA']; simp only [mul_sub, sub_mul, mul_assoc]; abel

private lemma toRIdentity_7 : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by
  ext (i | i) (j | j) <;> simp [toR, Matrix.J, Matrix.one_apply, apply_ite]

private lemma toRIdentity_16 {A : matrixSymplecticGroup g ℚ} (hA : SubringIsHomogeneousOneData A) :
    J (Fin g) ℝ * toR A = -((toR A)ᵀ * J (Fin g) ℝ) := by
  have e : ∀ M : matrixSymplecticGroup g ℚ, (Rat.castHom ℝ).mapMatrix M = toR M := fun _ => rfl
  have etaleLam : toR Aᵀ = (toR A)ᵀ := rfl
  have h := congrArg (Rat.castHom ℝ).mapMatrix hA
  rw [map_add, map_mul, map_mul, map_zero] at h
  simp only [e, toRIdentity_7, etaleLam] at h
  exact eq_neg_of_add_eq_zero_right h

private lemma toRIdentity_22 {A : matrixSymplecticGroup g ℚ} (hA : SubringIsHomogeneousOneData A) :
    toR A * J (Fin g) ℝ = -(J (Fin g) ℝ * (toR A)ᵀ) := by
  have h2 := toRIdentity_16 hA
  have hJImpl := J_squared (Fin g) ℝ
  calc toR A * J (Fin g) ℝ = -(J (Fin g) ℝ * J (Fin g) ℝ) * toR A * J (Fin g) ℝ := by
        rw [hJImpl, neg_neg, one_mul]
    _ = -(J (Fin g) ℝ * (J (Fin g) ℝ * toR A) * J (Fin g) ℝ) := by
        simp only [neg_mul, mul_assoc]
    _ = -(J (Fin g) ℝ * (toR A)ᵀ) := by
        rw [h2]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc, hJImpl, mul_one]

private lemma ToRCondition_2.countableLeIntermediateField {𝔩 : Lie g} (hspImpl : MatrixMatrixCondition 𝔩) {z : matrixSymplecticGroup g ℝ} (hz : ToRCondition_2 𝔩 z) :
    ToRCondition_2 𝔩 (J (Fin g) ℝ * zᵀ * J (Fin g) ℝ) := by
  intro A hA
  have ha := toRIdentity_22 (hspImpl A hA)
  have hT : (toR A)ᵀ * zᵀ = zᵀ * (toR A)ᵀ := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hz A hA]
  have hb := toRIdentity_16 (hspImpl A hA)
  calc J (Fin g) ℝ * zᵀ * J (Fin g) ℝ * toR A
      = -(J (Fin g) ℝ * ((toR A)ᵀ * zᵀ) * J (Fin g) ℝ) := by
        rw [hT]; simp only [mul_assoc, hb, mul_neg]
    _ = toR A * (J (Fin g) ℝ * zᵀ * J (Fin g) ℝ) := by
        rw [← mul_assoc (J (Fin g) ℝ) (toR A)ᵀ, ← neg_neg (J (Fin g) ℝ * (toR A)ᵀ), ← ha]
        simp only [mul_assoc, neg_mul, neg_neg]

private lemma matrixEqMul_73 {τ : Pt g} (hτ : τ ∈ pNeEval g) (z : matrixSymplecticGroup g ℝ) :
    (matrixInProof_17 τ)⁻¹ * zᵀ * matrixInProof_17 τ = ofRealIdentity τ * (J (Fin g) ℝ * zᵀ * J (Fin g) ℝ) * ofRealIdentity τ := by
  have hc := ((coefficientNormInProof_2 g).1 τ hτ).1
  have hω := J_squared (Fin g) ℝ
  have hinv : (matrixInProof_17 τ)⁻¹ = -(ofRealIdentity τ * J (Fin g) ℝ) := by
    apply Matrix.inv_eq_left_inv
    calc -(ofRealIdentity τ * J (Fin g) ℝ) * matrixInProof_17 τ = ofRealIdentity τ * (J (Fin g) ℝ * J (Fin g) ℝ) * ofRealIdentity τ := by
          simp only [matrixInProof_17, neg_mul, mul_neg, neg_neg, mul_assoc]
      _ = 1 := by rw [hω, mul_neg_one, neg_mul, hc, neg_neg]
  rw [hinv]
  simp only [matrixInProof_17, neg_mul, mul_neg, neg_neg, mul_assoc]

private lemma mulIdentity_966 {J u : matrixSymplecticGroup g ℝ} (hJImpl : J * J = -1) :
    J * u * J = (1 / 2 : ℝ) • (-(2 : ℝ) • u - (J * (J * u - u * J) - (J * u - u * J) * J)) := by
  have h1 : J * (J * u) = -u := by rw [← mul_assoc, hJImpl, neg_one_mul]
  have h2 : u * J * J = -u := by rw [mul_assoc, hJImpl, mul_neg_one]
  rw [mul_sub, sub_mul, h1, h2]
  simp only [mul_assoc]
  module

theorem toRConditionCoefficientNorm : LieToRCondition := by
  intro g 𝔩 τ₀ z hN hz
  have hu : ToRCondition_2 𝔩 (J (Fin g) ℝ * zᵀ * J (Fin g) ℝ) := ToRCondition_2.countableLeIntermediateField hN.2.1 hz
  set u := J (Fin g) ℝ * zᵀ * J (Fin g) ℝ
  have hJ₀ := ((coefficientNormInProof_2 g).1 τ₀ hN.1).1
  have hD : ToRCondition_2 𝔩 (ofRealIdentity τ₀ * u - u * ofRealIdentity τ₀) := hu.mLeLog hN
  have hDD := hD.mLeLog hN
  refine ⟨fun A hA => ?_, fun τ hτ => ?_⟩
  · rw [matrixEqMul_73 hN.1, mulIdentity_966 hJ₀]
    have h := ((hu.smul (-(2 : ℝ))).add hDD.existsCharZeroIsAlgClosed).smul (1 / 2 : ℝ)
    rw [← sub_eq_add_neg] at h
    exact h A hA
  · obtain ⟨tendstoAtTop_25, hL⟩ := hτ
    have hJImpl := ((coefficientNormInProof_2 g).1 τ tendstoAtTop_25).1
    have hagImpl : ∀ w, ToRCondition_2 𝔩 w → ofRealIdentity τ * w - w * ofRealIdentity τ = ofRealIdentity τ₀ * w - w * ofRealIdentity τ₀ := by
      intro w hw
      have := hw.mulIdentity_32 _ hL
      rw [mul_sub, sub_mul] at this
      rw [← sub_eq_zero]
      calc ofRealIdentity τ * w - w * ofRealIdentity τ - (ofRealIdentity τ₀ * w - w * ofRealIdentity τ₀)
          = -(w * ofRealIdentity τ - w * ofRealIdentity τ₀ - (ofRealIdentity τ * w - ofRealIdentity τ₀ * w)) := by abel
        _ = 0 := by rw [this, sub_self, neg_zero]
    rw [matrixEqMul_73 tendstoAtTop_25, matrixEqMul_73 hN.1, mulIdentity_966 hJImpl, mulIdentity_966 hJ₀, hagImpl u hu, hagImpl _ hD]

end SiegelModularVarieties
