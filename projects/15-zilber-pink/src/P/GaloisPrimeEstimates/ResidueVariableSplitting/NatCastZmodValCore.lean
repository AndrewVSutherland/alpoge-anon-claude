module
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.DistGt2
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory

def zMod_63 (Ω v : ℕ) [NeZero Ω] [NeZero v] : ZMod (Ω * v) ≃ ZMod Ω × Fin v where
  toFun x := (((x.val % Ω : ℕ) : ZMod Ω), ⟨x.val / Ω, Nat.div_lt_of_lt_mul (ZMod.val_lt x)⟩)
  invFun p := ((p.1.val + Ω * p.2.val : ℕ) : ZMod (Ω * v))
  left_inv x := by
    simp only [ZMod.val_natCast, Nat.mod_mod]
    rw [Nat.mod_add_div, ZMod.natCast_zmod_val]
  right_inv p := by
    have mvPowerSeriesPderiv : 0 < Ω := Nat.pos_of_ne_zero (NeZero.ne Ω)
    have h1 : p.1.val < Ω := ZMod.val_lt p.1
    have hlt : p.1.val + Ω * p.2.val < Ω * v := by
      have h2 : p.2.val + 1 ≤ v := p.2.isLt
      nlinarith
    simp only [ZMod.val_cast_of_lt hlt]
    ext
    · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, ZMod.natCast_zmod_val]
    · simp only [Nat.add_mul_div_left _ _ mvPowerSeriesPderiv, Nat.div_eq_of_lt h1, zero_add]

variable {Ω v : ℕ} [NeZero Ω] [NeZero v]

theorem zModGt_15 {X : MixedSampleSpace → ZMod (Ω * v)} (hX : IsUniformLocal X) :
    IsUniformLocal (fun ω => (zMod_63 Ω v (X ω)).1) ∧ IsUniformLocal (fun ω => (zMod_63 Ω v (X ω)).2) ∧
      Indep (fun ω => (zMod_63 Ω v (X ω)).1) (fun ω => (zMod_63 Ω v (X ω)).2) :=
  indepIff.mp (submoduleIndep hX (zMod_63 Ω v))

variable (w : PairMemDomUpperData)

theorem PairMemDomUpperData.matrixEqZero_40 (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a)
    {E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) {Γ : Type} {Z : MixedSampleSpace → Γ} (hEZ : Indep E Z) :
    conePairing (entropyFiltration (w.A.res P) Z) (w.coneImpl P n a E) = 0 := by
  unfold PairMemDomUpperData.coneImpl
  split_ifs with h
  · rw [← (w.core P).rangeStepEq hEZ.2.1, ((w.core P).isometryDistEqEq_2 _ _).1, matrixIdentity]
    have hConeIdentity_3 := ZeroFreeHalfPlane.Cone.spanRange_4 (w.sys P h) ha
    exact matrixEqZero_3 hEZ (hConeIdentity_3.isCentered E hE) (hConeIdentity_3.eqv.aevalEqU hE) (submoduleMatrix_3 hEZ.2.1)
  · simp

end ZeroFreeHalfPlane
