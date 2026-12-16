module
public import P.GaloisGeometryBaseChange.BaseChangeData.Ext
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Data
public import Mathlib.NumberTheory.NumberField.House

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem isDense : h.W.IsDense :=
  ⟨fun κ _ => Set.eq_univ_of_forall fun S ε hε => h.dense κ S ε hε, ⟨2, two_ne_zero, by norm_num⟩⟩

def heightImpl (y : h.W.M.F) : ℝ := -∫ a, h.onePoint (y.step a)

structure IsRat (y : h.W.M.F) (R B : ℝ) : Prop where
  fin : h.RangeStepCondition y
  mean : y.firstMoment = 0
  range : ResidueGeometry.StepCondition y R
  ht : h.heightImpl y ≤ B

def IsHomogeneousSubalgebraCondition (x : h.W.M.F) (R B e : ℝ) : Prop := ∃ y, h.IsRat y R B ∧ dist y x ≤ e

end Ext

namespace SubmoduleMaskElimMaskData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

structure CharZeroInjectiveCondition where
  supp : Finset (valuationSubringInProof L)
  n : ∀ p : valuationSubringInProof L, (h.surjectiveIffValuation p).T.toLatticeSystem.X
  integralIdentity : ∀ p, (h.surjectiveIffValuation p).integralIdentity (n p) = 0

def suppLog (ν : h.CharZeroInjectiveCondition) (y : h.W.M.F) : ℝ :=
  h.heightImpl y - ∑ p ∈ ν.supp, h.logCard p * (h.surjectiveIffValuation p).b y (ν.n p)

structure SupportMonomialDataMatrixExtData (k : ℕ) extends BinaryForms.Data h.W.M k where
  existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)
  cast : ∀ v, g v = toF (existsIsUnitFactorial v)
  one : ∀ v, (existsIsUnitFactorial v).det = 1
  fin : ∀ v, h.RangeStepCondition (z v)
  H : ℕ
  one_le : 1 ≤ H
  bound : ∀ v i j, NumberField.house ((existsIsUnitFactorial v i j : 𝓞 L) : L) ≤ H

def SupportMonomialDataMatrixExtData.ResCondition {h : SubmoduleMaskElimMaskData L} {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (p : valuationSubringInProof L) (E' : BinaryForms.Data (h.A.res p.1.P).M k) : Prop :=
  (∀ v, E'.g v = (E.existsIsUnitFactorial v).map p.1.ι) ∧ (∀ v, E'.z v = h.resInProof p (E.z v)) ∧ E'.R = E.R

end SubmoduleMaskElimMaskData

end ZeroFreeHalfPlane.Field
