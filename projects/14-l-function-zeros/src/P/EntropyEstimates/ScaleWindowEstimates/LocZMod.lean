module
public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.ProdAssocAddSubCancelRightTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem liftInProof_4 {κ m N N₁ : ℕ} [NeZero N] [NeZero N₁] {𝓔 : Finset (matrixInProof_2 κ m → ℤ)} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] (X₀ : MixedSampleSpace → CoeffEvalCondition 𝓔 N) (D : MixedSampleSpace → (matrixInProof_2 κ m → ZMod N₁)) (B' : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q)
    (h : IsUniformLocal (fun o => (X₀ o, D o, B' o))) :
    IsUniformLocal (pairVariables B' (fun o => zMod_15 (X₀ o) (D o))) ∧
    Loc X₀ ∧ Loc D ∧ Loc B' ∧ Loc (fun o => zMod_19 1 (B' o) (X₀ o)) ∧
    Indep (pairVariables X₀ D) B' ∧ Indep X₀ (pairVariables (fun o => zMod_19 1 (B' o) (X₀ o)) D) ∧
    IsDeterminedBy (pairVariables (fun o => zMod_19 1 (B' o) (X₀ o)) X₀) (pairVariables B' X₀) ∧
    IsDeterminedBy (pairVariables B' X₀) (pairVariables (fun o => zMod_19 1 (B' o) (X₀ o)) X₀) := by
  classical
  have hL : Loc (fun o => (X₀ o, D o, B' o)) := h.1
  have hback : ∀ (b : AffineHeightSubfieldCondition (κ := κ) Q) (x : CoeffEvalCondition 𝓔 N), zMod_19 (-1) (zMod_19 1 b x) x = b := by
    intro b x
    funext α
    simp only [zMod_19]
    push_cast
    ring
  have hfwdImpl : ∀ (b : AffineHeightSubfieldCondition (κ := κ) Q) (x : CoeffEvalCondition 𝓔 N), zMod_19 1 (zMod_19 (-1) b x) x = b := by
    intro b x
    funext α
    simp only [zMod_19]
    push_cast
    ring
  let e₁ : CoeffEvalCondition 𝓔 N × (matrixInProof_2 κ m → ZMod N₁) × AffineHeightSubfieldCondition (κ := κ) Q ≃
      (AffineHeightSubfieldCondition (κ := κ) Q × CoeffEvalCondition 𝓔 N) × (matrixInProof_2 κ m → ZMod N₁) :=
    { toFun := fun p => ((p.2.2, zMod_15 p.1 p.2.1), p.2.1)
      invFun := fun q => ((q.1.2.1, fun α => q.1.2.2 α - ((q.2 α).val : ZMod N)), q.2, q.1.1)
      left_inv := by
        rintro ⟨⟨e, r⟩, d, b⟩
        show ((e, fun α => r α + ((d α).val : ZMod N) - ((d α).val : ZMod N)), d, b) = ((e, r), d, b)
        simp only [add_sub_cancel_right]
      right_inv := by
        rintro ⟨⟨b, ⟨e, r⟩⟩, d⟩
        show ((b, (e, fun α => r α - ((d α).val : ZMod N) + ((d α).val : ZMod N))), d) = ((b, (e, r)), d)
        simp only [sub_add_cancel] }
  have h1 : IsUniformLocal (pairVariables (pairVariables B' (fun o => zMod_15 (X₀ o) (D o))) D) := submoduleIndep h e₁
  let e₂ : CoeffEvalCondition 𝓔 N × (matrixInProof_2 κ m → ZMod N₁) × AffineHeightSubfieldCondition (κ := κ) Q ≃
      CoeffEvalCondition 𝓔 N × AffineHeightSubfieldCondition (κ := κ) Q × (matrixInProof_2 κ m → ZMod N₁) :=
    { toFun := fun p => (p.1, zMod_19 1 p.2.2 p.1, p.2.1)
      invFun := fun q => (q.1, q.2.2, zMod_19 (-1) q.2.1 q.1)
      left_inv := by
        rintro ⟨x, d, b⟩
        show (x, d, zMod_19 (-1) (zMod_19 1 b x) x) = (x, d, b)
        rw [hback]
      right_inv := by
        rintro ⟨x, c, d⟩
        show (x, zMod_19 1 (zMod_19 (-1) c x) x, d) = (x, c, d)
        rw [hfwdImpl] }
  have h2 : IsUniformLocal (pairVariables X₀ (pairVariables (fun o => zMod_19 1 (B' o) (X₀ o)) D)) := submoduleIndep h e₂
  have h3 : IsUniformLocal (pairVariables (pairVariables X₀ D) B') := submoduleIndep h (Equiv.prodAssoc _ _ _).symm
  refine ⟨submoduleSubmoduleHA h1, Loc.rootSharpMordellConjecture hL (fun _ _ hh => congrArg Prod.fst hh),
    Loc.rootSharpMordellConjecture hL (fun _ _ hh => congrArg (fun p => p.2.1) hh),
    Loc.rootSharpMordellConjecture hL (fun _ _ hh => congrArg (fun p => p.2.2) hh),
    Loc.rootSharpMordellConjecture hL (fun _ _ hh => congrArg (fun p => zMod_19 1 p.2.2 p.1) hh),
    (indepIff.1 h3).2.2, (indepIff.1 h2).2.2, ?_, ?_⟩
  · intro ω ω' hh
    simp only [pairVariables, Prod.mk.injEq] at hh ⊢
    exact ⟨by rw [hh.1, hh.2], hh.2⟩
  · intro ω ω' hh
    simp only [pairVariables, Prod.mk.injEq] at hh ⊢
    refine ⟨?_, hh.2⟩
    rw [← hback (B' ω) (X₀ ω), hh.1, hh.2, hback]

end ArtinLSeries.Filter.ProdAssocAddSubCancelRightTheory
