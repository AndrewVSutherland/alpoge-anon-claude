module
public import P.EffectiveFaltingsCosets.RegularPowerSeries.IntermediateFieldAlgebraicClosure

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open MvPolynomial

private theorem algebraMapMemPointSubmodule {ι T F : Type} [Field F] {r d : ℕ}
    {w : ι → MvPowerSeries T F} {pointSubmodule : Fin (r + 1) → ι}
    {Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F)} (c : F) :
    algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (FractionRingMvPowerSeriesCarrier F d)
      (Φ (algebraMap F (MvPowerSeries T F) c)) ∈ intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule := by
  rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply F (AlgebraicClosure F) (FractionRingMvPowerSeriesCarrier F d)]
  exact IntermediateField.algebraMap_mem _ _

private theorem algebraMapMemPointSubmodule_2 {ι T F : Type} [Field F] {r d : ℕ}
    {w : ι → MvPowerSeries T F} {pointSubmodule : Fin (r + 1) → ι}
    {Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F)}
    (hw : ∀ i, algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (FractionRingMvPowerSeriesCarrier F d)
      (Φ (w i)) ∈ intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule) (P : MvPolynomial ι F) :
    algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (FractionRingMvPowerSeriesCarrier F d)
      (Φ (aeval w P)) ∈ intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C]
    exact algebraMapMemPointSubmodule a
  | add p q hp hq =>
    rw [map_add, map_add, map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, aeval_X]
    exact mul_mem hp (hw i)

theorem algebraMapIdentity_148 {ι T F : Type} [Field F] {r d : ℕ} {x : ι → F}
    {w : ι → MvPowerSeries T F} (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (pointSubmodule : Fin (r + 1) → ι) (realInProof_69 : ι) (hcov : ∀ i, i = realInProof_69 ∨ ∃ l, i = pointSubmodule l)
    (hAlgebraMapIdentity_13 : w realInProof_69 = algebraMap F (MvPowerSeries T F) (x realInProof_69))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (mvPowerSeriesConstantCoeff_4 : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f)) :
    ∃ ψ : subalgebraMvPowerSeries x w →ₐ[F] intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule,
      ∀ f, (ψ f : FractionRingMvPowerSeriesCarrier F d) = algebraMap _ (FractionRingMvPowerSeriesCarrier F d) (Φ f) := by
  set A := MvPowerSeries (Fin d) (AlgebraicClosure F)
  set M := FractionRingMvPowerSeriesCarrier F d
  have hmem : ∀ i, algebraMap A M (Φ (w i)) ∈ intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule := by
    intro i
    rcases hcov i with rfl | ⟨l, rfl⟩
    · rw [hAlgebraMapIdentity_13]
      exact algebraMapMemPointSubmodule _
    · exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
  have hreg : ∀ f : subalgebraMvPowerSeries x w, algebraMap A M (Φ f) ∈ intermediateFieldAlgebraicClosure_3 Φ w pointSubmodule := by
    rintro ⟨f, G, H, hH, hGH⟩
    have hAlgebraMapDistinct : algebraMap A M (Φ (aeval w H)) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective A M)]
      intro h0
      have hc := mvPowerSeriesConstantCoeff_4 (aeval w H)
      rw [h0, map_zero, eq_comm, map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective]
        at hc
      apply hH
      rw [← mvPowerSeriesEqEval hw0 (f := aeval w H) (G := H) (H := 1)
        (by simp), hc, zero_mul]
    have hq : algebraMap A M (Φ f) =
        algebraMap A M (Φ (aeval w G)) / algebraMap A M (Φ (aeval w H)) := by
      rw [eq_div_iff hAlgebraMapDistinct, ← map_mul, ← map_mul, hGH]
    change algebraMap A M (Φ f) ∈ _
    rw [hq]
    exact div_mem (algebraMapMemPointSubmodule_2 hmem G) (algebraMapMemPointSubmodule_2 hmem H)
  refine ⟨{ toFun := fun f => ⟨algebraMap A M (Φ f), hreg f⟩
            map_one' := ?_
            map_mul' := ?_
            map_zero' := ?_
            map_add' := ?_
            commutes' := ?_ }, fun f => rfl⟩
  · ext; simp
  · intro f g; ext; simp
  · ext; simp
  · intro f g; ext; simp
  · intro c; ext
    simp only [Subalgebra.coe_algebraMap, AlgHom.commutes]
    rw [← IsScalarTower.algebraMap_apply]
    rfl

end Corollaries.GeneratedCotangent
