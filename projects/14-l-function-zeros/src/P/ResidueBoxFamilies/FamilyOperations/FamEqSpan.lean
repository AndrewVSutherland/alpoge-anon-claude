module
public import P.BoxTileEstimates.ModulusFrames.ZModNeZero
public import P.BoxTileEstimates.TiledBoxFamilies.NeZeroFamZModCellData
public import P.ResidueBoxFamilies.UniformVariables.AlgebraMapCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
public import P.GaloisPrimeEstimates.DigitExpansions.SpanIdentity
public import P.GaloisReductionEstimates.EquivariantFamilies.SubmoduleMatrix2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.NeZeroMeanTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries ArtinLSeries.FamilyOperations

variable {w : PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {N : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {ch : Finset σ}
  {q q' submoduleInProof_35 : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (submoduleInProof_35 α)]

theorem submoduleMatrix_189 {Γ Δ : Type} {A : MixedSampleSpace → Γ} (f : Γ → Δ) {y : w.A.M.F} (h : IsFixedByStabilizer (fun o => f (A o)) y) :
    IsFixedByStabilizer A y := by
  intro g hg
  refine h g (funext fun o => ?_)
  have h2 : A (g.1.symm o) = A o := congrFun hg o
  show f (A (g.1.symm o)) = f (A o)
  rw [h2]

theorem spanIdentity_144 {τ τ₁ τ₀ : Type} [Fintype τ] [DecidableEq τ] [Fintype τ₁]
    [DecidableEq τ₁] [Fintype τ₀] [DecidableEq τ₀] (e : τ ≃ τ₁ ⊕ τ₀) {Γ : τ → Type} [∀ α, Fintype (Γ α)]
    (A : MixedSampleSpace → ∀ α, Γ α) (hA : IsUniformLocal A) (u : τ → w.A.M.F)
    (hu : ∀ α, IsFixedByStabilizer (fun o => A o α) (u α) ∧ (u α).firstMoment = 0) :
    boxSum Finset.univ u =
      boxSum Finset.univ (fun i => u (e.symm (Sum.inl i))) ⊞₂ boxSum Finset.univ (fun j => u (e.symm (Sum.inr j))) := by
  obtain ⟨𝒦, spanInProof_19, hmem, -⟩ := matrixConditionMembership (W := w.A.toGaussianGeometry)
    ((iffCardSubmoduleIndep (E := fun α o => A o α)).1 hA).2 (x := u) (fun α => ⟨matrixCondition_2 (hu α).2, (hu α).1⟩)
  rw [spanInProof_19.spanIdentity_19 e.symm.toEmbedding hmem (fun a ha => absurd ⟨e a, by simp⟩ ha)]
  exact spanIdentity_30 spanInProof_19 (u := u ∘ e.symm) (fun s => hmem _)

theorem famEqSpan {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α))
    (ζ' : ∀ α, α ∈ ch → NeZeroFamZModCellData w sc (q' α) (a α)) (Z : MixedSampleSpace → SqrtFrameTheory.finrankIdentityLowRange N ch q q')
    (X₁ : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1)) (E : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (submoduleInProof_35 k.1))
    (X' : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q' k.1)) (hU : IsUniformLocal (fun ω k => (X₁ k ω, E k ω, X' k ω)))
    (hch : ∀ k (hk : k.1 ∈ ch) ω, X' k ω = (Z ω).1 ⟨k, hk⟩)
    (hoff : ∀ k (hk : k.1 ∉ ch) ω, X₁ k ω = (Z ω).2 ⟨k, hk⟩) :
    (FamImpl.box (FamImpl.productSubmodules fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toFamImpl)
        (FamImpl.productSubmodules fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toFamImpl)).Y Z =
      boxSum Finset.univ fun k : σ × Fin N =>
      if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k) := by
  have hc := ((iffCardSubmoduleIndep (E := fun k ω => (X₁ k ω, E k ω, X' k ω))).1 hU).1
  have hX' : ∀ k, IsUniformLocal (X' k) := fun k => IsUniformLocal.comp (IsUniformLocal.comp (hc k) toFunInvFunMap) toFunInvFunMap
  have hX₁ : ∀ k, IsUniformLocal (X₁ k) := fun k => IsUniformLocal.comp (hc k) toFunInvFunMap_2
  let e : σ × Fin N ≃ {k : σ × Fin N // k.1 ∈ ch} ⊕ {k : σ × Fin N // k.1 ∉ ch} :=
    (Equiv.sumCompl fun k : σ × Fin N => k.1 ∈ ch).symm
  have hsplit := spanIdentity_144 e (fun o k => (X₁ k o, E k o, X' k o)) hU
    (fun k => if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) (fun k => by
      by_cases h : k.1 ∈ ch
      · simp only [dif_pos h]
        exact ⟨submoduleMatrix_189 (fun t : ZMod (q k.1) × ZMod (submoduleInProof_35 k.1) × ZMod (q' k.1) => t.2.2)
          ((ζ' k.1 h).toFamImpl.fix _ (hX' k)), (ζ' k.1 h).toFamImpl.mean _ (hX' k)⟩
      · simp only [dif_neg h]
        exact ⟨submoduleMatrix_189 (fun t : ZMod (q k.1) × ZMod (submoduleInProof_35 k.1) × ZMod (q' k.1) => t.1)
          ((J k.1).fix _ (hX₁ k)), (J k.1).mean _ (hX₁ k)⟩)
  rw [hsplit]
  show boxSum Finset.univ (fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toFamImpl.Y (fun o => (Z o).1 k)) ⊞₂
      boxSum Finset.univ (fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toFamImpl.Y (fun o => (Z o).2 k)) = _
  congr 1
  · refine congrArg _ (funext fun i => ?_)
    show _ = (if h : i.1.1 ∈ ch then (ζ' i.1.1 h).Y (X' i.1) else (J i.1.1).Y (X₁ i.1))
    rw [dif_pos i.2]
    have hx : (fun o => (Z o).1 i) = X' i.1 := funext fun o => (hch i.1 i.2 o).symm
    rw [hx]
  · refine congrArg _ (funext fun i => ?_)
    show _ = (if h : i.1.1 ∈ ch then (ζ' i.1.1 h).Y (X' i.1) else (J i.1.1).Y (X₁ i.1))
    rw [dif_neg i.2]
    have hx : (fun o => (Z o).2 i) = X₁ i.1 := funext fun o => (hoff i.1 i.2 o).symm
    rw [hx]
    rfl

end ArtinLSeries.NeZeroMeanTheory
