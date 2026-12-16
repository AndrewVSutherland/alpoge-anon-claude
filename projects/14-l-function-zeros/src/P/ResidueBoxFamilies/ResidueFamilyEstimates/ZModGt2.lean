module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EntryLoc
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.UniformVariables.ActGt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies.NeZeroMeasureTheoryTheory_3

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {a b c d : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (a α)] [∀ α, NeZero (b α)] [∀ α, NeZero (c α)] [∀ α, NeZero (d α)]

theorem zModGt_60 (v : SpecAlgebraicClosureCarrier) :
    SubmoduleCondition_3 (fun p : (∀ α, ZMod (a α)) × (∀ α, ZMod (b α)) => zMod_23 p.2 (polynomialIdentityGt_2 v (lift p.1))) := by
  intro x
  have e : {p : (∀ α, ZMod (a α)) × (∀ α, ZMod (b α)) // zMod_23 p.2 (polynomialIdentityGt_2 v (lift p.1)) = x} ≃
      (∀ α, ZMod (a α)) :=
    { toFun := fun p => p.1.1
      invFun := fun Z => ⟨(Z, fun α => x α - ((polynomialIdentityGt_2 v (lift Z) α : ℤ) : ZMod (b α))), by
        funext α; simp [zMod_23]⟩
      left_inv := by
        rintro ⟨⟨Z, A⟩, hp⟩
        apply Subtype.ext
        refine Prod.ext rfl ?_
        funext α
        have h1 := congrFun hp α
        simp only [zMod_23] at h1
        simp [← h1]
      right_inv := fun Z => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem zModGt_51 (v : SpecAlgebraicClosureCarrier) (P : MixedSampleSpace → (∀ α, ZMod (a α)) × (∀ α, ZMod (b α)))
    (R : MixedSampleSpace → (∀ α, ZMod (c α)) × (∀ α, ZMod (d α))) (hPR : IsUniformLocal fun o => (P o, R o)) :
    IsUniformLocal fun o => (zMod_23 (P o).2 (polynomialIdentityGt_2 v (lift (P o).1)), zMod_23 (R o).2 (polynomialIdentityGt_2 v (lift (R o).1))) := by
  have hg : ∀ {a' b' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (a' α)] [∀ α, NeZero (b' α)],
      SubmoduleCondition_3 (fun p : (∀ α, ZMod (a' α)) × (∀ α, ZMod (b' α)) => zMod_23 p.2 (polynomialIdentityGt_2 v (lift p.1))) :=
    fun {a' b'} _ _ => zModGt_60 (a := a') (b := b') v
  have hprodImpl : SubmoduleCondition_3 (fun natDegreeEqEval : ((∀ α, ZMod (a α)) × (∀ α, ZMod (b α))) × ((∀ α, ZMod (c α)) × (∀ α, ZMod (d α))) =>
      (zMod_23 natDegreeEqEval.1.2 (polynomialIdentityGt_2 v (lift natDegreeEqEval.1.1)), zMod_23 natDegreeEqEval.2.2 (polynomialIdentityGt_2 v (lift natDegreeEqEval.2.1)))) := by
    rintro ⟨x, y⟩
    have e : {natDegreeEqEval : ((∀ α, ZMod (a α)) × (∀ α, ZMod (b α))) × ((∀ α, ZMod (c α)) × (∀ α, ZMod (d α))) //
        (zMod_23 natDegreeEqEval.1.2 (polynomialIdentityGt_2 v (lift natDegreeEqEval.1.1)), zMod_23 natDegreeEqEval.2.2 (polynomialIdentityGt_2 v (lift natDegreeEqEval.2.1))) = (x, y)} ≃
        {p : (∀ α, ZMod (a α)) × (∀ α, ZMod (b α)) // zMod_23 p.2 (polynomialIdentityGt_2 v (lift p.1)) = x} ×
        {p : (∀ α, ZMod (c α)) × (∀ α, ZMod (d α)) // zMod_23 p.2 (polynomialIdentityGt_2 v (lift p.1)) = y} :=
      { toFun := fun natDegreeEqEval => (⟨natDegreeEqEval.1.1, congrArg Prod.fst natDegreeEqEval.2⟩, ⟨natDegreeEqEval.1.2, congrArg Prod.snd natDegreeEqEval.2⟩)
        invFun := fun st => ⟨(st.1.1, st.2.1), Prod.ext st.1.2 st.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 := hg (a' := a) (b' := b) x
    have h2 := hg (a' := c) (b' := d) y
    simp only [Fintype.card_prod] at h1 h2 ⊢
    rw [Nat.card_congr e, Nat.card_prod, ← h1, ← h2]
    ring
  exact comapGt hprodImpl (fun o => (P o, R o)) hPR

end ArtinLSeries.ShiftedCoefficientFamilies.NeZeroMeasureTheoryTheory_3
