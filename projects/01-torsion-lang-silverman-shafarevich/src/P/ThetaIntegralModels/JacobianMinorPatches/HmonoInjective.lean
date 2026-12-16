module
public import P.ThetaIntegralModels.JacobianMinorPatches.ArithmeticAbelianHeightsCondition2

public section

namespace Arithmetic.AbelianHeights.MinorPatches

open Arithmetic.CharZeroOpensCondition

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

private theorem letIInProof_32 {A : Subalgebra R K} {h : R}
    [IsLocalization.Away h (localizationAwayMap K h)] (hle : A ≤ localizationAwayMap K h) :
    letI := (Subalgebra.inclusion hle).toAlgebra
    IsLocalization.Away (algebraMap R A h) (localizationAwayMap K h) := by
  let := (Subalgebra.inclusion hle).toAlgebra
  have hmapImpl : ∀ r : R, algebraMap A (localizationAwayMap K h) (algebraMap R A r) = algebraMap R (localizationAwayMap K h) r :=
    fun _ ↦ rfl
  refine IsLocalization.Away.mk _ ?_ (fun z ↦ ?_) (fun a b hab ↦ ⟨0, ?_⟩)
  · rw [hmapImpl]
    exact IsLocalization.Away.algebraMap_isUnit h
  · obtain ⟨⟨a, -, n, rfl⟩, hz⟩ := IsLocalization.surj (Submonoid.powers h) z
    exact ⟨n, algebraMap R A a, by simpa [hmapImpl] using hz⟩
  · simpa using (Subalgebra.inclusion_injective hle) hab

theorem hmonoInjective : ArithmeticAbelianHeightsCondition_305 := by
  intro hloc hframesInProof R K _ _ _ g F k _ ρ i h L _ _ _ _ hh hd hL
  obtain ⟨_, hmono⟩ := hloc R K F.injective h hh
  have hle : localizationAwayMap K (F.den i) ≤ localizationAwayMap K h := hmono _ hd
  let : Algebra (localizationAwayMap K (F.den i)) (localizationAwayMap K h) := (Subalgebra.inclusion hle).toAlgebra
  have : IsScalarTower (localizationAwayMap K (F.den i)) (localizationAwayMap K h) K :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra (localizationAwayMap K (F.den i)) L :=
    ((algebraMap (localizationAwayMap K h) L).comp (algebraMap (localizationAwayMap K (F.den i)) (localizationAwayMap K h))).toAlgebra
  have : IsScalarTower (localizationAwayMap K (F.den i)) (localizationAwayMap K h) L :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := letIInProof_32 hle
  exact (hframesInProof _ _ K _ (Submonoid.powers (algebraMap R _ h)) F.coord).2.1 L
    (ρ.regular i L hL)

end Arithmetic.AbelianHeights.MinorPatches
