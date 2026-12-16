module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.GCondition2
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.ValuationConditionPowBound
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.AlgebraicIndependentIff
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.ModelConditionNorm
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PointConditionCondition_3
open Arithmetic.V.EffectiveForm

theorem algOfSizeGtAlgebraMap_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (hT : BallEtaleSizedIteratesData G) {S : UltrafilterTendstoTendstoCharZero} {g : ℕ} {θ : S.k}
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {P : S.G.Point Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hbasis : IsTranscendenceBasis S.E fun t : T => ξ t)
    {C : IntermediateField S.E Ω} (Γ : S.CharZeroPointLamGData (G g) θ P o ξ C) {x : C} (hx : AlgOfSize (G (G g)) Γ.u x) :
    AlgOfSize (G^[3] g) (fun t : T => ξ t) (algebraMap C Ω x) := by
  have hL : SizeCalculus.ModelCondition G := hT.1
  let E : FieldCharZeroCharZeroQuotData :=
    { K := Ω
      τ := Fin Γ.a ⊕ Γ.T
      y := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) (fun t : Γ.T => ξ t)
      indep := Γ.basis.1 }
  have hcard := Γ.card
  have coefficientNormInProof : Γ.T.card ≤ S.r + 1 := by simpa using Finset.card_le_card (Finset.subset_univ Γ.T)
  have hT2Impl : T.card ≤ S.r + 1 := by simpa using Finset.card_le_card (Finset.subset_univ T)
  have liftInProof_38 : G g + 1 ≤ G (G g) := hG.addLeMax 1 (G g)
  have hfam : E.FamImpl (G (G g)) fun o : Option T => o.elim (algebraMap C Ω x) fun t : T => ξ t := by
    refine ⟨?_, ?_, fun o => ?_⟩
    · simp only [E, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
      omega
    · simp only [Fintype.card_option, Fintype.card_coe]
      omega
    · rcases o with _ | t
      · exact GConditionCondition_3.algOfSizeGtAlgebraMap (fun t : Γ.T => ξ t) hx
      · exact (Γ.size t).mono (by omega)
  have hDepPos_3 : ¬ AlgebraicIndependent ℚ fun o : Option T => o.elim (algebraMap C Ω x) fun t : T => ξ t := by
    intro hind
    have hE := (AlgebraicIndependent.option_iff.1 ((S.algebraicIndependentIff _).2 hind)).2
    exact hE (hbasis.isAlgebraic.isAlgebraic _)
  exact hL.dependent E (G (G g)) (Option T) _ hfam hDepPos_3

end Corollaries.LogCotangent.PointConditionCondition_3
