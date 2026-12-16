import P.AbcPolynomialMethod.EffectiveRidoutTheorem.Poly
import P.AbcPolynomialMethod.TowerConstants.FoundationsLemmas
import P.AbcPolynomialMethod.AbcStatements.RotateLeftSelf
import P.AbcPolynomialMethod.AbcOverRationals.LogNatCastNonnegLogarithmicRadical
import P.AbcPolynomialMethod.TowerConstants.LeRflRelativeAbcWithCoarseTower
import P.EffectiveVojtaInequality.HeightBounds.AddGt
import P.EffectiveVojtaInequality.VojtaBoundAssembly.FoundationsLemmas2

namespace Arithmetic.ExplicitConstantsForm
open AbcStatement

def integerConstant (n : ℕ) : ℕ := tower 3 (12 * n + 90)

def lamIdentity_11 (d n : ℕ) : ℕ := tower 2 (2500 * 2 ^ d * (n + 2))

def sharpConstant (d n : ℕ) : ℕ := tower (100 * (d + 1)) (d + n)

theorem naturalInequalityAtIntegerConstant (n : ℕ) : NaturalInequalityAt (1 / (n + 1)) (integerConstant n) := abcInequalityRationals n

theorem relativeInequalityAtLamIdentity (d n : ℕ) : RelativeInequalityAt d (1 / (n + 1)) (lamIdentity_11 d n) := explicitRelativeAbc d n

theorem abcStatementSharpInequalityAt (d n : ℕ) : SharpInequalityAt d (1 / (n + 1)) (sharpConstant d n) := WittVectorMethod.abcStatement d n

theorem primrecTower_2 : Primrec₂ tower := by
  have e : ∀ h x, (fun y => 2 ^ y)^[h] x = tower h x := fun h x => by
    induction h with
    | zero => rfl
    | succ h ih => rw [Function.iterate_succ_apply', ih, tower]
  exact (Primrec.nat_iterate (h := fun (_ : ℕ × ℕ) y => 2 ^ y) .fst .snd
    ((DepZMODTheory.primrecTower 1).comp .snd).to₂).of_eq fun p => e p.1 p.2

theorem primrecIntegerConstant : Primrec integerConstant :=
  primrecTower_2.comp (.const 3) (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 12) .id) (.const 90))

theorem primrecLamIdentity : Primrec₂ lamIdentity_11 :=
  have top (c : ℕ) : Primrec₂ fun d n : ℕ => tower 2 (c * tower 1 d * (n + 2)) :=
    primrecTower_2.comp (.const 2) (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const c)
      (primrecTower_2.comp (.const 1) .fst)) (Primrec.nat_add.comp .snd (.const 2)))
  top 2500

theorem primrecSharpConstant : Primrec₂ sharpConstant :=
  have top (c : ℕ) : Primrec₂ fun d n : ℕ => tower (c * (d + 1)) (d + n) :=
    primrecTower_2.comp (Primrec.nat_mul.comp (.const c) (Primrec.succ.comp .fst)) Primrec.nat_add
  top 100

end Arithmetic.ExplicitConstantsForm
