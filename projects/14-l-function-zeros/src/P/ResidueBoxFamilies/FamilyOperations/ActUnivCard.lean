module
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.FamilyOperations.EquivArrowProdEquivProdArrow

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.FamilyOperations.BijectiveIffInjectiveAndCardTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

private theorem actGt_8 {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d)
    {A : MixedSampleSpace → Γ} {X : MixedSampleSpace → Δ} (h : IsUniformLocal fun o => (A o, X o)) :
    IsUniformLocal fun o => (act (A o) (X o), X o) := by
  have hf : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, rfl⟩
    rintro ⟨a, d⟩ ⟨a', d'⟩ hh
    simp only [Prod.mk.injEq] at hh ⊢
    obtain ⟨h1, rfl⟩ := hh
    exact ⟨(hb d).1 h1, rfl⟩
  exact ExportDependsOnTheory.submoduleIndep h (Equiv.ofBijective _ hf)

theorem actUnivCard {act : Γ → Δ → Γ} {ξ : FamImpl w Γ} {y : FamImpl w Δ} {δ : ℝ} (h : Le act ξ y δ) (θ : ℝ≥0) :
    Le act (univCard θ ξ) (univCard θ y) δ := by
  refine ⟨h.1, fun A X modInProof => ?_⟩
  have hActIdentity_2 := actGt_8 h.1 modInProof
  have e1 := FamilyOperations.computableGtFixEq θ ξ y A X modInProof
  have e2 := FamilyOperations.computableGtFixEq θ ξ y (fun o => act (A o) (X o)) X hActIdentity_2
  have i1Impl := (FamImpl.submoduleMatrix_133 ξ y _ modInProof).impMono modInProof.1
  have i2Impl := (FamImpl.submoduleMatrix_133 ξ y _ hActIdentity_2).impMono hActIdentity_2.1
  show dist (aevalEqRange w.A.toGaussianGeometry θ (ξ.Y A) ⊞₂ aevalEqRange w.A.toGaussianGeometry θ (y.Y X))
      (aevalEqRange w.A.toGaussianGeometry θ (ξ.Y fun o => act (A o) (X o)) ⊞₂ aevalEqRange w.A.toGaussianGeometry θ (y.Y X)) ≤ δ
  rw [← e1, ← e2]
  exact (distBound_25 i1Impl i2Impl θ).trans (h.2 A X modInProof)

end ArtinLSeries.FamilyOperations.BijectiveIffInjectiveAndCardTheory
