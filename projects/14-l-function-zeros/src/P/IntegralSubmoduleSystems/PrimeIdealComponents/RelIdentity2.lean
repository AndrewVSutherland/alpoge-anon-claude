module
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.SubFib
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroFreeHalfPlane.Field.BigOperatorsLamTheory
open ArithmeticProofFramework

variable {T : ClosedSubmoduleSystem} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem relIdentity_8 (t : Matrix κ ι ℤ) {X Y : T.Sub ι} (h : Y ≤ X) :
    T.rel X Y = T.rel (X.map t) (Y.map t) +
      T.rel (X ⊓ (⊥ : T.Sub κ).comap t) (Y ⊓ (⊥ : T.Sub κ).comap t) := by
  rw [T.toMeasuredSubmoduleSystem.relIdentity_8 t h]
  congr 1
  refine T.toMeasuredSubmoduleSystem.relIdentity_3 ?_
  exact le_antisymm (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
    (le_inf inf_le_left (inf_le_right.trans inf_le_left))

theorem relIdentity_10 [DecidableEq ι] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : s * t = 1) (X Y : T.Sub ι) :
    T.rel (X.map t) (Y.map t) = T.rel X Y :=
  T.toMeasuredSubmoduleSystem.relIdentity_10 h X Y

end ZeroFreeHalfPlane.Field.BigOperatorsLamTheory
