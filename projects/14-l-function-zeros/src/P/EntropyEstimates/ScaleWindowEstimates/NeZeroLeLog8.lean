module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
public import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.BBijectiveTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem neZeroLeLog_9 (hH : NeZeroMeasurableConditionCondition) : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), Function.Injective (matrixInProof_47 𝓔 N) →
    ∀ qInProof : ℝ, (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) → Real.log qInProof ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, qInProof * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc (Q α.2) (icoIndicator_2 g i₀ kl hMap α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → (N : ℝ) ≤ 2 * N₁ * sc.T ^ 10 →
    ∀ (X₀ : MixedSampleSpace → CoeffEvalCondition 𝓔 N) (D : MixedSampleSpace → (matrixInProof_2 κ m → ZMod N₁)) (B' : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q),
      IsUniformLocal (fun o => (X₀ o, D o, B' o)) →
      ((arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y fun o => zMod_15 (X₀ o) (D o)).firstMoment = 0 ∧ IsPolarToInvariants ((arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y fun o => zMod_15 (X₀ o) (D o)) ∧ IsFixedByStabilizer (pairVariables X₀ D) ((arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y fun o => zMod_15 (X₀ o) (D o)) ∧
      ((FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y
            (fun o => zMod_2 (Q := fun α : matrixInProof_2 κ m => Q α.2) (q := fun _ => N₁) (zMod_19 1 (B' o) (X₀ o)) (D o))).firstMoment = 0 ∧
      IsFixedByStabilizer (pairVariables (fun o => zMod_19 1 (B' o) (X₀ o)) D) ((FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y
            (fun o => zMod_2 (Q := fun α : matrixInProof_2 κ m => Q α.2) (q := fun _ => N₁) (zMod_19 1 (B' o) (X₀ o)) (D o))) := by
  refine ⟨0, 0, ?_⟩
  intro w sc g _ ε Θ r κ m N _ ϖ i₀ kl hMap _ 𝓔 _ qInProof _ _ Q _ _ _ J N₁ _ _ _ X₀ D B' hU
  have hU' : IsUniformLocal (pairVariables B' (pairVariables X₀ D)) := by
    let e : CoeffEvalCondition 𝓔 N × ((matrixInProof_2 κ m → ZMod N₁) × AffineHeightSubfieldCondition (κ := κ) Q) ≃ AffineHeightSubfieldCondition (κ := κ) Q × (CoeffEvalCondition 𝓔 N × (matrixInProof_2 κ m → ZMod N₁)) :=
      { toFun := fun p => (p.2.2, p.1, p.2.1), invFun := fun p => (p.2.1, p.2.2, p.1),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact FamilyOperations.comapGt (cardOfBijectiveCardCongrGt e.bijective) _ hU
  obtain ⟨-, hXD, -⟩ := (indepIff).1 hU'
  have hf : Function.Bijective (fun p : CoeffEvalCondition 𝓔 N × (matrixInProof_2 κ m → ZMod N₁) => (zMod_15 p.1 p.2, p.2)) := by
    constructor
    · rintro ⟨x, d⟩ ⟨x', d'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      have h2 : x.2 = x'.2 := by
        funext α
        have h3 := congrFun (congrArg Prod.snd h1) α
        simp only [zMod_15, zMod_2] at h3
        exact add_right_cancel h3
      have h0Impl : (zMod_15 x d).1 = (zMod_15 x' d).1 := congrArg Prod.fst h1
      have h0 : x.1 = x'.1 := h0Impl
      exact Prod.ext (Prod.ext h0 h2) rfl
    · rintro ⟨z, d⟩
      refine ⟨((z.1, fun α => z.2 α - (((d α).val : ℕ) : ZMod N)), d), ?_⟩
      refine Prod.ext (Prod.ext rfl (funext fun α => ?_)) rfl
      simp only [zMod_15, zMod_2]
      exact sub_add_cancel _ _
  have hXLeExp : IsUniformLocal (fun o => zMod_15 (X₀ o) (D o)) :=
    ExportDependsOnTheory.submoduleSubmoduleHA (E := (fun o => zMod_15 (X₀ o) (D o))) (E' := D)
      (IsUniformLocal.comp hXD (cardOfBijectiveCardCongrGt hf))
  let B'' : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q := fun o => zMod_19 1 (B' o) (X₀ o)
  have hV : IsUniformLocal (pairVariables B'' (pairVariables X₀ D)) := by
    have h := IsUniformLocal.addGt hU' (fun p : CoeffEvalCondition 𝓔 N × (matrixInProof_2 κ m → ZMod N₁) =>
      (fun α => (((1 : ℤ) * matrixInProof_47 𝓔 N p.1 α : ℤ) : ZMod (Q α.2)) : AffineHeightSubfieldCondition (κ := κ) Q))
    exact h
  obtain ⟨hIndepIff_27, hIndepEqIndepIff_7, hIndepIff_21⟩ := (indepIff).1 hV
  obtain ⟨-, hValuationEqOne, -⟩ := (indepIff).1 hIndepEqIndepIff_7
  have hIndepEqMono_16 : Indep B'' D := hIndepIff_21.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [pairVariables, Prod.mk.injEq] at h; exact h.2)
  have hBEqIndepIff : IsUniformLocal (pairVariables B'' D) := (indepIff).2 ⟨hIndepIff_27, hValuationEqOne, hIndepEqMono_16⟩
  let F : ∀ α : matrixInProof_2 κ m, FamImpl w (ZMod (Q α.2)) := fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl
  let Vf : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q := fun o => zMod_2 (Q := fun α : matrixInProof_2 κ m => Q α.2) (q := fun _ => N₁) (B'' o) (D o)
  have hByIdentity_307 : IsUniformLocal Vf := by
    have h := IsUniformLocal.addGt hBEqIndepIff (fun d : matrixInProof_2 κ m → ZMod N₁ =>
      (fun α => (((d α).val : ℕ) : ZMod (Q α.2)) : AffineHeightSubfieldCondition (κ := κ) Q))
    exact ((indepIff).1 h).1
  refine ⟨(arithmeticSearchHeights (N := N) 𝓔 F).mean _ hXLeExp, matrixCondition_2 ((arithmeticSearchHeights (N := N) 𝓔 F).mean _ hXLeExp),
    IsFixedByStabilizer.mono ((arithmeticSearchHeights (N := N) 𝓔 F).fix _ hXLeExp) ?_, (FamImpl.productSubmodules F).mean Vf hByIdentity_307, IsFixedByStabilizer.mono ((FamImpl.productSubmodules F).fix Vf hByIdentity_307) ?_⟩
  · intro ω ω' h
    simp only [pairVariables, Prod.mk.injEq] at h
    show zMod_15 (X₀ ω) (D ω) = zMod_15 (X₀ ω') (D ω')
    rw [h.1, h.2]
  · intro ω ω' h
    have h1Impl : (pairVariables B'' D ω).1 = (pairVariables B'' D ω').1 := congrArg Prod.fst h
    have h2' : (pairVariables B'' D ω).2 = (pairVariables B'' D ω').2 := congrArg Prod.snd h
    have h1 : B'' ω = B'' ω' := h1Impl
    have h2 : D ω = D ω' := h2'
    show zMod_2 (Q := fun α : matrixInProof_2 κ m => Q α.2) (q := fun _ => N₁) (B'' ω) (D ω) =
      zMod_2 (Q := fun α : matrixInProof_2 κ m => Q α.2) (q := fun _ => N₁) (B'' ω') (D ω')
    rw [h1, h2]

end ArtinLSeries.Filter.BBijectiveTheory
