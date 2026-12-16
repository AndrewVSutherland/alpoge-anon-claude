module
public import P.ResidueBoxFamilies.FamilyOperations.Restrict

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.FamilyOperations.AndTrueBijectiveTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

private theorem actGt_6 {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d) {A : MixedSampleSpace → Γ}
    {X : MixedSampleSpace → Δ} (h : IsUniformLocal fun o => (A o, X o)) : IsUniformLocal fun o => (act (A o) (X o), X o) := by
  have hg : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, rfl⟩ := he
      simp only [Prod.mk.injEq, and_true]
      exact (hb d).1 h1
    · rintro ⟨c, d⟩
      obtain ⟨a, ha⟩ := (hb d).2 c
      exact ⟨(a, d), by simp only at ha ⊢; rw [ha]⟩
  exact IsUniformLocal.comp h (uniqueApplySymmApply (Equiv.ofBijective _ hg))

private theorem indepIffAddIdentityEq {A : MixedSampleSpace → Γ} {X : MixedSampleSpace → Δ} (h : IsUniformLocal fun o => (A o, X o)) (ξ finiteIndexInProof : FamImpl w Γ)
    (y y' : FamImpl w Δ) :
    (ξ.Y A ⊞₂ finiteIndexInProof.Y A) ⊞₂ (y.Y X ⊞₂ y'.Y X) = (ξ.Y A ⊞₂ y.Y X) ⊞₂ (finiteIndexInProof.Y A ⊞₂ y'.Y X) := by
  obtain ⟨hA, hX, hi⟩ := indepIff.1 h
  have hm : (ξ.Y A ⊞₂ finiteIndexInProof.Y A).firstMoment = 0 := by rw [L2Filtration.addIdentity, ξ.mean A hA, finiteIndexInProof.mean A hA, add_zero]
  exact ((distIdentity_2 (W := w.A.toGaussianGeometry) hi (matrixCondition_2 (ξ.mean A hA)) (matrixCondition_2 (finiteIndexInProof.mean A hA))
    (matrixCondition_2 hm) (ξ.fix A hA) (finiteIndexInProof.fix A hA) (y.fix X hX) (y'.fix X hX)).2.2).symm

private theorem indepIffDistIdentityEq {A : MixedSampleSpace → Γ} {X : MixedSampleSpace → Δ} (h : IsUniformLocal fun o => (A o, X o)) (ξ : FamImpl w Γ)
    (y p : FamImpl w Δ) : ξ.Y A ⊞₂ (y.Y X ⊞₂ p.Y X) = (ξ.Y A ⊞₂ y.Y X) ⊞₂ p.Y X := by
  obtain ⟨hA, hX, hi⟩ := indepIff.1 h
  exact (distIdentity_3 (W := w.A.toGaussianGeometry) hi (matrixCondition_2 (ξ.mean A hA)) (ξ.fix A hA) (y.fix X hX)
    (p.fix X hX)).2

theorem eNNRealBound {act : Γ → Δ → Γ} {ξ finiteIndexInProof : FamImpl w Γ} {y y' : FamImpl w Δ} {δ δ' : ℝ} (h : Le act ξ y δ)
    (h' : Le act finiteIndexInProof y' δ') : Le act (add ξ finiteIndexInProof) (add y y') (δ + δ') := by
  refine ⟨h.1, fun A X modInProof => ?_⟩
  have hActIdentity_2 := actGt_6 h.1 modInProof
  show dist ((ξ.Y A ⊞₂ finiteIndexInProof.Y A) ⊞₂ (y.Y X ⊞₂ y'.Y X))
    ((ξ.Y (fun o => act (A o) (X o)) ⊞₂ finiteIndexInProof.Y (fun o => act (A o) (X o))) ⊞₂ (y.Y X ⊞₂ y'.Y X)) ≤ δ + δ'
  rw [indepIffAddIdentityEq modInProof, indepIffAddIdentityEq hActIdentity_2]
  exact (distBound _ _ _ _).trans (add_le_add (h.2 A X modInProof) (h'.2 A X modInProof))

theorem actInProof_6 {act : Γ → Δ → Γ} {ξ : FamImpl w Γ} {y : FamImpl w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (p : FamImpl w Δ) : Le act ξ (add y p) δ := by
  refine ⟨h.1, fun A X modInProof => ?_⟩
  have hActIdentity_2 := actGt_6 h.1 modInProof
  show dist (ξ.Y A ⊞₂ (y.Y X ⊞₂ p.Y X)) (ξ.Y (fun o => act (A o) (X o)) ⊞₂ (y.Y X ⊞₂ p.Y X)) ≤ δ
  rw [indepIffDistIdentityEq modInProof, indepIffDistIdentityEq hActIdentity_2]
  have h1 := distBound (ξ.Y A ⊞₂ y.Y X) (p.Y X) (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) (p.Y X)
  rw [dist_self, add_zero] at h1
  exact h1.trans (h.2 A X modInProof)

end ArtinLSeries.FamilyOperations.AndTrueBijectiveTheory
