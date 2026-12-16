module
public import P.DiophantineApplications.CurveFunctionFields.ArithmeticCondition4
public import P.DiophantineApplications.CrossRatioHeights.LogHeightIdentity
public import P.DiophantineApplications.CrossRatioHeights.FinrankIntermediateField
public import P.DiophantineApplications.CrossRatioHeights.HcardAbsurd
public import P.DiophantineApplications.CrossRatioHeights.PrimitiveElementIffAlgHomEqOfEval
public import P.DiophantineApplications.CrossRatioHeights.FinrankCard
public import P.DiophantineApplications.CrossRatioHeights.BasisFinrank
public import P.DiophantineApplications.CrossRatioHeights.FinrankEquivFinOfCardEq
public import P.DiophantineApplications.CrossRatioHeights.LogHTcard
public import P.DiophantineApplications.CrossRatioHeights.MulSumSimpRw
public import P.DiophantineApplications.CrossRatioHeights.FinitePlaceCoeApply
public import P.DiophantineApplications.CrossRatioHeights.AlgebraMapInjective
public import P.DiophantineApplications.CrossRatioHeights.HAMax

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields.EffectiveCaseTorsionCondition
open NumberField Module IntermediateField AbcStatement Height

namespace NumberFieldFinrankCondition_20

theorem logHeightEqFinrank_6 {F : Type} [Field F] [NumberField F] (x : F) :
    logHeight₁ x = finrank ℚ F * ht x := by
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold ht
  field_simp

theorem rangeCoeffRange : Arithmetic.PreperiodicPoints.NumberFieldFinrankCondition_15 :=
  Arithmetic.PreperiodicPoints.logHTcard Arithmetic.PreperiodicPoints.finrankIntermediateField_2
    (Arithmetic.PreperiodicPoints.finrankCard_4 Arithmetic.PreperiodicPoints.hcardAbsurd
      Arithmetic.PreperiodicPoints.primitiveElementIffAlgHomEqOfEval)
    Arithmetic.PreperiodicPoints.basisFinrank_4 Arithmetic.PreperiodicPoints.finrankEquivFinOfCardEq

theorem finrankLeLog (d : ℕ) : ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (T : Set F) (H : ℝ),
    finrank ℚ F ≤ d → adjoin ℚ T = ⊤ → 0 ≤ H → (∀ x ∈ T, ht x ≤ H) →
      Real.log |(discr F : ℝ)| ≤ c * (1 + H) := by
  choose C hC using rangeCoeffRange
  refine ⟨∑ e ∈ Finset.range (d + 1), |C e| * e, fun F _ _ T H hd hT hH hx => ?_⟩
  have hpos : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hbound := hC (finrank ℚ F) F rfl T (finrank ℚ F * (1 + H)) (by nlinarith) (fun t htT => by
    rw [logHeightEqFinrank_6]
    have := hx t htT
    nlinarith) hT
  have hle : |C (finrank ℚ F)| * (finrank ℚ F : ℝ) ≤ ∑ e ∈ Finset.range (d + 1), |C e| * e :=
    Finset.single_le_sum (f := fun e : ℕ => |C e| * (e : ℝ)) (fun i _ => by positivity)
      (Finset.mem_range.2 (by omega))
  calc Real.log |(discr F : ℝ)| ≤ C (finrank ℚ F) * (finrank ℚ F * (1 + H)) := hbound
    _ ≤ |C (finrank ℚ F)| * finrank ℚ F * (1 + H) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (by linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_right hle (by linarith)

theorem ringHomLeT (d : ℕ) (H : ℝ) : ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    {x : F | ht x ≤ H}.encard ≤ B := by
  choose B hB using fun e : ℕ => Arithmetic.PreperiodicPoints.logHeightIdentity_7 e (e * H)
  refine ⟨∑ e ∈ Finset.range (d + 1), B e, fun F _ _ hd => ?_⟩
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hsetImpl : {x : F | ht x ≤ H} = {t : F | logHeight₁ t ≤ (finrank ℚ F : ℝ) * H} := by
    ext x
    simp only [Set.mem_ofPred_eq, logHeightEqFinrank_6]
    constructor <;> intro h <;> nlinarith
  rw [hsetImpl]
  calc _ ≤ (B (finrank ℚ F) : ℕ∞) := hB _ F rfl
    _ ≤ _ := by
        exact_mod_cast Finset.single_le_sum (f := B) (fun i _ => Nat.zero_le _)
          (Finset.mem_range.2 (by omega))

theorem toAlgebraFinrankEq (F₀ F : Type) [Field F₀] [NumberField F₀] [Field F] [NumberField F] (f : F₀ →+* F) (x : F₀) :
    ht (f x) = ht x := by
  let := f.toAlgebra
  have : Module.Finite F₀ F := Module.Finite.of_restrictScalars_finite ℚ F₀ F
  have hmul : finrank ℚ F₀ * finrank F₀ F = finrank ℚ F := Module.finrank_mul_finrank ℚ F₀ F
  have h := Arithmetic.SuperellipticCurves.Frame.HyperbolicUniformPointsCondition.ArithmeticFrameCondition.heightEqFinrank_3
    (Arithmetic.SuperellipticCurves.Frame.HyperbolicUniformPointsCondition.algebraMapInjective Arithmetic.SuperellipticCurves.Frame.HyperbolicUniformPointsCondition.mulSumSimpRw_2
      Arithmetic.SuperellipticCurves.Frame.HyperbolicUniformPointsCondition.finitePlaceCoeApply) F₀ F x
  have h0 : (0 : ℝ) < finrank F₀ F := by exact_mod_cast Module.finrank_pos
  have h1 : (0 : ℝ) < finrank ℚ F₀ := by exact_mod_cast Module.finrank_pos
  unfold ht
  change logHeight₁ (algebraMap F₀ F x) / _ = _
  rw [h, ← hmul]
  push_cast
  field_simp

end NumberFieldFinrankCondition_20

theorem fieldBaseChangeCompatibility : NumberFieldFinrankCondition_20 :=
  ⟨NumberFieldFinrankCondition_20.finrankLeLog, NumberFieldFinrankCondition_20.ringHomLeT, NumberFieldFinrankCondition_20.toAlgebraFinrankEq⟩

end Arithmetic.CurveFunctionFields.EffectiveCaseTorsionCondition
