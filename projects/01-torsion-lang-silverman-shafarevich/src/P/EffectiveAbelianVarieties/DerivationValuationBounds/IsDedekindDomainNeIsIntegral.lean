module
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Tangent2

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.RelativeForm.DualEqOfEqOnOfFieldClosureEqTopTheory
open Arithmetic.AbelianHeights.Neron Arithmetic.AbelianHeights.Dual Arithmetic.AbelianHeights.SmoothPlaces

theorem eNNRealEqCoeff {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra AlgebraicClosureCarrier F]
    {a : L →+* AlgebraicClosureCarrier} {ψ : K →+* F} {g : ℕ} (hL : TopFormModelCoordCondition) (hB : RelIndexCondition_2) (hψ : IsCompositumAlgebraMapCondition a ψ)
    (m : TopFormModel L K g) (σ : AlgebraicClosureCarrier →+* ℂ) :
    m.eNNReal (σ.comp a) = topFormModelCoeff σ (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  obtain ⟨hbasis, hnorm⟩ := (hL L K g).1 m
  have hNeInProof : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  rw [← hnorm (σ.comp a)]
  exact ((hB L K F a ψ hψ g _ _).2 hbasis hNeInProof σ).symm

theorem coeffGtCoord {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra AlgebraicClosureCarrier F]
    {a : L →+* AlgebraicClosureCarrier} {ψ : K →+* F} {g : ℕ} (hL : TopFormModelCoordCondition) (hB : RelIndexCondition_2) (hψ : IsCompositumAlgebraMapCondition a ψ)
    (m : TopFormModel L K g) (hm : m.Regular) : RelIndexCondition (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  have hNeInProof : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  refine ⟨(hB L K F a ψ hψ g (m.coeff : K) _).1.mp ((hL L K g).1 m).1, (map_ne_zero ψ).mpr hNeInProof, fun σ => ?_⟩
  rw [← eNNRealEqCoeff hL hB hψ m σ]
  exact hm _

theorem isDedekindDomainNeIsIntegral (k : DualDualConditionExpansionData) (K : GroundImpl) [NumberField K] (A : AbelianVariety K)
    (m : TopFormModel K A.functionField A.dim) (hm : m.Regular) (hg : A.dim ≠ 0) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra AlgebraicClosureCarrier F) (ψ : A.functionField →+* F),
      IsCompositumAlgebraMapCondition (algebraMap K AlgebraicClosureCarrier) ψ ∧ ValuationSubringRegularOnCondition (ψ m.coeff) (fun j => ψ (m.coord j)) ∧
      RelIndexCondition (ψ m.coeff) (fun j => ψ (m.coord j)) ∧ PointsAlgebraMapCondition A (algebraMap K AlgebraicClosureCarrier) ψ A.dim := by
  have K₀ := k.toDualDualConeConditionFreeRingData
  obtain ⟨R, C, hZImpl⟩ := k.factorialGtAck
  have hg' : 0 < A.dim := Nat.pos_of_ne_zero hg
  obtain ⟨_, τ, n, u, W, T, hn, hτ, -, hu, -⟩ := hZImpl 0 K A
  obtain ⟨M₀, hDual_33, hω⟩ := K₀.dualInProof
  have hM : 0 < 2 * n * M₀ A.dim := by have := hDual_33 A.dim; positivity
  have mulBoundInProof_3 : Even (2 * n * M₀ A.dim) := (even_two.mul_right n).mul_right _
  obtain ⟨E, _, _, x, hx⟩ := K₀.dualInProof_24 _ _ hM τ mulBoundInProof_3 hτ
  obtain ⟨φ₀, x₀, sp⟩ := hω _ _ hM τ mulBoundInProof_3 hτ E x hx hg' (dvd_mul_left _ _)
  obtain ⟨F, _, _, ψ, j, b⟩ := k.between _ _ hM τ mulBoundInProof_3 hτ E x hx K A _ n u hu ((dvd_mul_left n 2).mul_right _)
  obtain ⟨a⟩ := b.back
  have s := K₀.dualInProof_21 E F a j _ φ₀ x₀ sp
  have r := coeffGtCoord K₀.dualInProof_8 K₀.dualInProof_15 b.closure m hm
  obtain ⟨c, hc⟩ := (s.2.2 _ _).1 r
  exact ⟨F, _, _, ψ, b.closure, K₀.dualInProof_16.1 E F a _ φ₀ x₀ _ _ c sp.2.1 hc, r,
    k.factsHprodFreeRing _ _ hM τ mulBoundInProof_3 hτ E x hx K F A _ u ψ j hg' b⟩

end Arithmetic.AbelianHeights.RelativeForm.DualEqOfEqOnOfFieldClosureEqTopTheory
