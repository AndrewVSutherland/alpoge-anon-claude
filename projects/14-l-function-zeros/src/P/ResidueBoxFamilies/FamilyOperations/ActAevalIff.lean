module
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.FamilyOperations.AndTrueHITheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem actAevalIff {Θ carrierInProof : Type} [Fintype Θ] [Fintype carrierInProof] {act : Γ → Δ → Γ}
    (hact : ∀ d, Function.Bijective fun a => act a d) (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Δ → carrierInProof)
    (b : carrierInProof → Θ → Θ) (hb : ∀ e, Function.Injective (b e)) (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) :
    Le act (distDistBound ρ φ (aevalIff : FamImpl w Γ)) (distDistBound ρ ψ (aevalIff : FamImpl w Δ)) 0 := by
  refine ⟨hact, fun A X modInProof => ?_⟩
  have hg : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, rfl⟩ := he
      simp only [Prod.mk.injEq, and_true]
      exact (hact d).1 h1
    · rintro ⟨c, d⟩
      obtain ⟨a, ha⟩ := (hact d).2 c
      exact ⟨(a, d), by simp only at ha ⊢; rw [ha]⟩
  have hActIdentity_2 : IsUniformLocal (pairVariables (fun o => act (A o) (X o)) X) :=
    IsUniformLocal.comp modInProof (uniqueApplySymmApply (Equiv.ofBijective _ hg))
  have hI : Indep A X := (indepIff.1 modInProof).2.2
  have hI' : Indep (fun o => act (A o) (X o)) X := (indepIff.1 hActIdentity_2).2.2
  have hJImpl : Indep (fun o => φ (A o)) (fun o => ψ (X o)) :=
    hI.mono (fun ω ω' h => by simp only [h]) (fun ω ω' h => by simp only [h])
  have hJ' : Indep (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)) :=
    hI'.mono (fun ω ω' h => by simp only [h]) (fun ω ω' h => by simp only [h])
  have hC : entropyFiltration w.A.toGaussianGeometry (pairVariables (fun o => φ (act (A o) (X o))) (fun o => ψ (X o))) =
      entropyFiltration w.A.toGaussianGeometry (pairVariables (fun o => φ (A o)) (fun o => ψ (X o))) := by
    refine leAntisymmSetoidBoundEq (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      simp only [pairVariables, hφ, h1, h2]
    · simp only [pairVariables, Prod.mk.injEq, hφ] at h ⊢
      obtain ⟨h1, h2⟩ := h
      rw [h2] at h1
      exact ⟨hb _ h1, h2⟩
  have key : entropyFiltration w.A.toGaussianGeometry (fun o => φ (act (A o) (X o))) ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun o => ψ (X o)) =
      entropyFiltration w.A.toGaussianGeometry (fun o => φ (A o)) ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun o => ψ (X o)) := by
    rw [← (entropyFiltration_pair_and_orthogonal_of_indep hJImpl).1, ← (entropyFiltration_pair_and_orthogonal_of_indep hJ').1, hC]
  simp only [distDistBound, aevalIff, RadialMetricAction.xIdentity]
  rw [← RadialMetricAction.boxIdentity, ← RadialMetricAction.boxIdentity, key, dist_self]

end ArtinLSeries.FamilyOperations.AndTrueHITheory
