module
public import P.SmallPlaneModels.AdmissibleFamilies.AevalAevalPoly

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction
open Arithmetic.V.EffectiveForm NumberField Polynomial AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

private theorem valuationConditionGtPow : ValuationCondition fun b => (b + 2) ^ (b + 2) :=
  ⟨fun _ _ hab => (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)),
    fun _ => le_rfl⟩

theorem wMemSubring {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)]
    [∀ o, NumberField (F o)] {H : Ω → ℝ} {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)]
    {x y w : ∀ o, K o} {n : ℕ} (h : ∀ o, SizeMaxSizeCondition (F o) (H o) (x o) (y o) n (w o)) :
    w ∈ subringInProof_64 F H x y := by
  choose P Q hP hQ hNeInProof hw using h
  obtain ⟨p, hp, -⟩ := sizeSizeZero_2.iciBound valuationConditionGtPow (i := 0) (b := n) P hP
  obtain ⟨q, hq, -⟩ := sizeSizeZero_2.iciBound valuationConditionGtPow (i := 0) (b := n) Q hQ
  refine ⟨p, q, fun o => ?_⟩
  rw [subringEqAevalAeval, subringEqAevalAeval, hp o, hq o]
  exact ⟨hNeInProof o, hw o⟩

theorem memSmall {g d c k n : ℕ} {Ω : Type} {X : Ω → BaseRedAlgebraMapOnFunData g d} {J : Ω → ℝ}
    {e : ∀ o, Fin (corollariesLogCotangent g d) → (X o).K} {la : Fin 3 → Fin (corollariesLogCotangent g d) → Fin (c + 1)}
    {t : ∀ o, (X o).K} (h : ∀ o, (X o).MemBijectiveKerSmallAevalAevalData (J o) (e o) la k n (t o)) :
    MemBijectiveKerBoundedLaData X J e la k t :=
  ⟨fun o => (h o).mem, wMemSubring fun o => (h o).small⟩

end Arithmetic.CurveReduction
