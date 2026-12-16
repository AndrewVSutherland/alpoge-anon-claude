module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SumIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry
namespace OneLeIsGaloisTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem toFEqDet (t : Matrix (Fin 2) (Fin 2) (𝓞 L)) :
    (toF t : Matrix (Fin 2) (Fin 2) L).det = ((t.det : 𝓞 L) : L) := by
  rw [toF, ← RingHom.mapMatrix_apply, ← RingHom.map_det]

theorem addDistinct_12 {a0 a1 b0Impl b1Impl hAddEqAddBound hLtInProof_14 valuePosOneNeZero arithmeticConstantTuple_3 : L} (hc : hAddEqAddBound * arithmeticConstantTuple_3 - hLtInProof_14 * valuePosOneNeZero = 1)
    (hab : a0 * b1Impl ≠ a1 * b0Impl) :
    (a0 * hAddEqAddBound + a1 * valuePosOneNeZero) * (b0Impl * hLtInProof_14 + b1Impl * arithmeticConstantTuple_3) ≠ (a0 * hLtInProof_14 + a1 * arithmeticConstantTuple_3) * (b0Impl * hAddEqAddBound + b1Impl * valuePosOneNeZero) := by
  intro hq
  apply hab
  linear_combination hq + (a1 * b0Impl - a0 * b1Impl) * hc

def move {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ) (hHImpl : 1 ≤ H')
    (hb : ∀ v i j, NumberField.house (((E.existsIsUnitFactorial v * γ) i j : 𝓞 L) : L) ≤ H') : h.SupportMonomialDataMatrixExtData k where
  g v := toF (E.existsIsUnitFactorial v * γ)
  det v := by
    rw [toFEqDet, Matrix.det_mul, E.one, hγ, mul_one]
    exact one_ne_zero
  pairwise_point_ne := by
    intro v w hvw
    have h1 := E.pairwise_point_ne hvw
    have hc : (toF γ : Matrix (Fin 2) (Fin 2) L).det = 1 := by
      rw [toFEqDet, hγ]; rfl
    rw [Matrix.det_fin_two] at hc
    simp only [E.cast] at h1
    simp only [toF, Matrix.map_mul] at h1 hc ⊢
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact addDistinct_12 hc h1
  z := E.z
  R := E.R
  int := E.int
  existsIsUnitFactorial v := E.existsIsUnitFactorial v * γ
  cast _ := rfl
  one v := by rw [Matrix.det_mul, E.one, hγ, one_mul]
  fin := E.fin
  H := H'
  one_le := hHImpl
  bound := hb

variable {h}

theorem moveIdentity_17 {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (hHImpl : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.existsIsUnitFactorial v * γ) i j : 𝓞 L) : L) ≤ H') :
    (move h E γ hγ H' hHImpl hb).sumR = E.sumR := rfl

theorem moveIdentity_15 {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (hHImpl : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.existsIsUnitFactorial v * γ) i j : 𝓞 L) : L) ≤ H') :
    (move h E γ hγ H' hHImpl hb).z = E.z := rfl

theorem moveIdentity_9 {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (hHImpl : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.existsIsUnitFactorial v * γ) i j : 𝓞 L) : L) ≤ H') :
    (move h E γ hγ H' hHImpl hb).H = H' := rfl

theorem imageIdentity_2 {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (hHImpl : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.existsIsUnitFactorial v * γ) i j : 𝓞 L) : L) ≤ H')
    (hp : E.subalgebraMvPolynomial (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L))) : (move h E γ hγ H' hHImpl hb).subalgebraMvPolynomial (0, 1) := by
  refine ⟨by simp, fun v => ?_⟩
  have h2 := hp.2 v
  simp only [BinaryForms.Data.natDegreeNeEval, E.cast] at h2
  simp only [BinaryForms.Data.natDegreeNeEval, move, toF, Matrix.map_mul, Matrix.mul_apply, Fin.sum_univ_two, mul_zero, zero_add,
    mul_one]
  simpa [Matrix.map_apply] using h2

theorem moveIdentity_16 {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (hHImpl : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.existsIsUnitFactorial v * γ) i j : 𝓞 L) : L) ≤ H')
    (hp : E.subalgebraMvPolynomial (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L))) :
    (move h E γ hγ H' hHImpl hb).ringHomBound (0, 1) = E.ringHomBound (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) := by
  have hoff := imageIdentity_2 E γ hγ H' hHImpl hb hp
  rw [← BinaryForms.Data.stepIdentityUnusedVariablesEq _ hoff, ← BinaryForms.Data.stepIdentityUnusedVariablesEq _ hp]
  have hdetImpl : (toF γ : Matrix (Fin 2) (Fin 2) L).det ≠ 0 := by
    rw [toFEqDet, hγ]; exact one_ne_zero
  rw [BinaryForms.addIdentity_63 E.toData (move h E γ hγ H' hHImpl hb).toData (toF γ) hdetImpl
    (fun v => by simp only [move, E.cast, toF, Matrix.map_mul]) rfl]
  simp [toF, Matrix.map_apply]

end OneLeIsGaloisTheory
end ZeroFreeHalfPlane.Field
