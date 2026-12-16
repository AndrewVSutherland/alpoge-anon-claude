module

public import P.ResidueConePoints.GaloisConjugateShifts.ContainsSpecialLinear
public import P.ResidueConePoints.GaloisConjugateShifts.Submodule
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.CardLeOfSurjectiveHsurjTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem topLeMul_2 (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) {r : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν] {q₁ m : ℕ}
    [NeZero q₁] [NeZero m] (X : Fin (r + 1) × ν → MixedSampleSpace → expIdentity w.D q₁) (T : MixedSampleSpace → Fin (r + 1) × ν → expIdentity w.D m)
    (hU : IsUniformLocal (pairVariables (fun o x => X x o) T)) {S : ℝ} (hH : H (pairVariables (fun o x => X x o) T) ≤ S ^ 2) (B : FamElimInrDepNilData)
    (j : Fin (r + 1)) (hB : B.Is (pairVariables T fun o (x : {x : Fin (r + 1) × ν // x.1 < j}) => X x o)) :
    radius (B.top w.W) ^ 2 ≤ S ^ 2 := by
  rw [hB.top, radius_sq_entropyFiltration_eq_entropy hB.detLog]
  refine (ZeroFreeHalfPlane.logBound_3 hB.detLog).trans ?_
  have hsurj : Function.Surjective (fun p : (Fin (r + 1) × ν → expIdentity w.D q₁) ×
      (Fin (r + 1) × ν → expIdentity w.D m) =>
      (p.2, fun x : {x : Fin (r + 1) × ν // x.1 < j} => p.1 x.1)) := by
    rintro ⟨t, g⟩
    refine ⟨(fun x => if hx : x.1 < j then g ⟨x, hx⟩ else 0, t), Prod.ext rfl (funext fun x => ?_)⟩
    exact dif_pos x.2
  have hc := Fintype.card_le_of_surjective _ hsurj
  calc Real.log (Fintype.card ((Fin (r + 1) × ν → expIdentity w.D m) ×
        ({x : Fin (r + 1) × ν // x.1 < j} → expIdentity w.D q₁)))
      ≤ Real.log (Fintype.card ((Fin (r + 1) × ν → expIdentity w.D q₁) ×
        (Fin (r + 1) × ν → expIdentity w.D m))) :=
        Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hc)
    _ = H (pairVariables (fun o x => X x o) T) := (IsUniformLocal.H hU).symm
    _ ≤ S ^ 2 := hH

end ArtinLSeries.GaloisConjugateShifts.CardLeOfSurjectiveHsurjTheory
