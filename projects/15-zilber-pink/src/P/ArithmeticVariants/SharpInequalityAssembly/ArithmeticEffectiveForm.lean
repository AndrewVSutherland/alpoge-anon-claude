import P.EffectiveVojtaInequality.FunctionFieldDerivations.VojtaBound
import P.EffectiveVojtaInequality.HeightBounds.ArithmeticEffectiveForm

noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
open AbcStatement MvPolynomial Arithmetic.V

theorem arithmeticEffectiveForm_4 : DualConditionCondition := by
  intro hD hE G hV g P T m k N f 𝒞 p q hP h𝒞 hp hq F _ _ y hy
  obtain ⟨b, hbt, hb⟩ := Arithmetic.V.EffectiveForm.HeightBounds.AbcStatementPairCondition.derivationEqSum hD hE
    (Arithmetic.V.EffectiveForm.HeightBounds.AbcStatementPairCondition.isTranscendenceBasisInProof_2 P T hP)
  have hδ := Arithmetic.V.EffectiveForm.HeightBounds.AbcStatementPairCondition.matrixNeZero_4 P.aevalEqPolynomial b hbt
  set δ := (Matrix.of fun l j => P.aevalEqPolynomial j ((P.x ∘ T) l)).det
  let P' : Pair := { P with aevalEqPolynomial := b }
  have hjacImpl : ∀ u, P.matrixDet u = P'.matrixDet u * δ := fun u =>
    Arithmetic.V.EffectiveForm.HeightBounds.AbcStatementPairCondition.matrixIdentity_259 P.aevalEqPolynomial b hb u
  let 𝒞' : PairForm.UniformlyEncardCondition P' m k fun i => f i / δ ^ m :=
    { measurableSetLeVolume := 𝒞.measurableSetLeVolume, algebraMapIff := 𝒞.algebraMapIff, chartImpl := 𝒞.chartImpl, s := 𝒞.s, r := 𝒞.r, den := 𝒞.den,
      den_pos := 𝒞.den_pos, partition := 𝒞.partition, c := 𝒞.c, u := 𝒞.u, unit := 𝒞.unit,
      expand := fun t i => by
        have h := 𝒞.expand t i
        simp only [hjacImpl, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
        change PairForm.specIdentity_3 P (𝒞.chartImpl t) (𝒞.s t) * (f i / δ ^ m / P.x (𝒞.chartImpl t) ^ k) = _
        rw [show PairForm.specIdentity_3 P (𝒞.chartImpl t) (𝒞.s t) * (f i / δ ^ m / P.x (𝒞.chartImpl t) ^ k) =
          PairForm.specIdentity_3 P (𝒞.chartImpl t) (𝒞.s t) * (f i / P.x (𝒞.chartImpl t) ^ k) / δ ^ m by ring, h, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_assoc, mul_div_assoc, div_self (pow_ne_zero _ hδ), mul_one]
        rfl }
  refine hV g P' T m k N _ 𝒞' p (q * δ ^ m) (fun i j => ?_) hP h𝒞 hp (fun i => ?_) F y hy
  · change b j (P.x (T i)) = _
    rw [show P.x (T i) = (P.x ∘ T) i from rfl, hbt]
    exact if_congr eq_comm rfl rfl
  · change q * δ ^ m * (f i / δ ^ m) = aeval P.x (p i)
    rw [← hq i]
    field_simp

end Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
