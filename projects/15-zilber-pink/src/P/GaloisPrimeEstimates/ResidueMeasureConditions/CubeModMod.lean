module
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.NatCastZmodValCore
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.CardNeZero
public import P.GaloisPrimeEstimates.ModulusChanges.IndepLeCard

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory ZeroFreeHalfPlane.Field

section Cube
variable {D : Type} [Fintype D] [DecidableEq D] {Ω v : ℕ} [NeZero Ω] [NeZero v]

def zMod_63 (D : Type) (Ω v : ℕ) [NeZero Ω] [NeZero v] : expIdentity D (Ω * v) ≃ expIdentity D Ω × (D → Fin v) where
  toFun x := (fun j => (ZeroFreeHalfPlane.zMod_63 Ω v (x j)).1, fun j => (ZeroFreeHalfPlane.zMod_63 Ω v (x j)).2)
  invFun p := fun j => (ZeroFreeHalfPlane.zMod_63 Ω v).symm (p.1 j, p.2 j)
  left_inv x := by
    funext j
    simp
  right_inv p := by
    ext j
    · simp
    · simp

theorem zModEqElim (x : expIdentity D (Ω * v)) (j : D) :
    ((zMod_63 D Ω v x).2 j).val = elimInProof_10 Ω x j := rfl

theorem zModGt_15 {X : MixedSampleSpace → expIdentity D (Ω * v)} (hX : IsUniformLocal X) :
    IsUniformLocal (fun ω => (zMod_63 D Ω v (X ω)).1) ∧ IsUniformLocal (fun ω => (zMod_63 D Ω v (X ω)).2) ∧
      Indep (fun ω => (zMod_63 D Ω v (X ω)).1) (fun ω => (zMod_63 D Ω v (X ω)).2) :=
  indepIff.mp (submoduleIndep hX (zMod_63 D Ω v))

theorem zModIdentity_113 {O : Type} [CommRing O] (b : Module.Basis D ℤ O) (x : expIdentity D (Ω * v)) :
    lieLeNorm b x = lieLeNorm b (zMod_63 D Ω v x).1 + ∑ c, (((Ω * ((zMod_63 D Ω v x).2 c).val : ℕ) : ℤ)) • b c := by
  unfold lieLeNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← add_smul]
  congr 1
  show (((x c).val : ℕ) : ℤ) = (((((x c).val % Ω : ℕ) : ZMod Ω).val : ℕ) : ℤ) + ((Ω * ((x c).val / Ω) : ℕ) : ℤ)
  rw [ZMod.val_natCast, Nat.mod_mod]
  exact_mod_cast (Nat.mod_add_div _ _).symm

end Cube

namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

theorem matrixEqZero_40 (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a)
    {E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) {Γ : Type} {Z : MixedSampleSpace → Γ} (hEZ : Indep E Z) :
    conePairing (entropyFiltration (w.A.res P) Z) (w.derivationInProof.coneImpl P n a E) = 0 :=
  w.derivationInProof.matrixEqZero_40 P ha hE hEZ

end PairMemDomUpperData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
