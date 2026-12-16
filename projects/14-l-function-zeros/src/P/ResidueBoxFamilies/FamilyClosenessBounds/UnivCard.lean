module
public import P.ResidueBoxFamilies.CoefficientNets.ArtinLSeries
public import P.GaloisReductionEstimates.RationalBoxSums.UnivCardSmul2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.YTsubAddCancelOfLeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.Filter

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ Θ : Type} [Fintype Γ] [Fintype Θ]

theorem yIdentity_10 {y y' : FamImpl w Γ} (h : y.Y = y'.Y) : y = y' := by
  obtain ⟨Y, e, m, f⟩ := y
  obtain ⟨Y', e', m', f'⟩ := y'
  dsimp only at h
  subst h
  rfl

theorem valuationStrictBound_3 {y y' y'' : FamImpl w Γ} {e e' : ℝ} (h : FamilyOperations.CondSuccCondition y y' e) (h' : FamilyOperations.CondSuccCondition y' y'' e') :
    FamilyOperations.CondSuccCondition y y'' (e + e') := by
  intro X hX
  exact (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem existsEqAddOfLeIterateAddApplySubset {y y' : FamImpl w Γ} {e e' : ℝ} (h : FamilyOperations.CondSuccCondition y y' e) (he : e ≤ e') : FamilyOperations.CondSuccCondition y y' e' := by
  intro X hX
  exact (h X hX).trans he

theorem famIdentity_8 (c ρ : ℝ≥0) (φ : Γ → Θ) (y : FamImpl w Γ) :
    FamImpl.smul c (FamilyOperations.distDistBound ρ φ y) = FamilyOperations.distDistBound (c * ρ) φ (FamImpl.smul c y) := by
  apply yIdentity_10
  funext X
  show c • (y.Y X ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry fun o => φ (X o)) =
    c • y.Y X ⊞₂ (c * ρ) • entropyFiltration w.A.toGaussianGeometry fun o => φ (X o)
  rw [RadialMetricAction.boxIdentity, smul_smul]

theorem addIdentity_335 (ρ ρ' : ℝ≥0) (φ : Γ → Θ) (y : FamImpl w Γ) :
    FamilyOperations.distDistBound ρ φ (FamilyOperations.distDistBound ρ' φ y) = FamilyOperations.distDistBound (ρ' + ρ) φ y := by
  apply yIdentity_10
  funext X
  exact ArithmeticProofFramework.ResidueGeometry.addIdentity_28 _ _ _ _

theorem famIdentity_9 (ρ : ℝ≥0) (u : FamImpl w Γ) : FamilyOperations.distDistBound ρ id u = FamilyOperations.add (FamImpl.filterLocal ρ) u := by
  apply yIdentity_10
  funext X
  exact RadialMetricAction.boxMidIdentityEq _ _

theorem famEqAevalIff (ρ : ℝ≥0) : (FamImpl.filterLocal ρ : FamImpl w Γ) = FamilyOperations.distDistBound ρ id FamilyOperations.aevalIff := by
  apply yIdentity_10
  funext X
  exact (RadialMetricAction.xIdentity _).symm

theorem famIdentity_12 (P Q : FamImpl w Γ) (a b : ℝ≥0) :
    FamilyOperations.add (FamilyOperations.add P (FamImpl.smul a Q)) (FamImpl.smul b Q) = FamilyOperations.add P (FamImpl.smul (a + b) Q) := by
  apply yIdentity_10
  funext X
  exact ArithmeticProofFramework.ResidueGeometry.addIdentity_28 _ _ _ _

theorem univCard_2 (θ ρ : ℝ≥0) (hθ : 0 < θ) (hLe_99 : θ ≤ ρ) (y : FamImpl w Γ) :
    FamilyOperations.CondSuccCondition (FamilyOperations.univCard θ (FamilyOperations.distDistBound ρ id y)) (FamilyOperations.distDistBound (ρ - θ) id y) 0 := by
  set Z := FamilyOperations.distDistBound (ρ - θ) id y with hZImpl
  have hY : ∀ X, (FamImpl.smul θ (FamImpl.smul θ⁻¹ Z)).Y X = Z.Y X := by
    intro X
    show θ • θ⁻¹ • Z.Y X = Z.Y X
    rw [smul_smul, mul_inv_cancel₀ hθ.ne', one_smul]
  have h1 : FamilyOperations.distDistBound ρ id y = FamilyOperations.add (FamImpl.smul θ (FamImpl.smul θ⁻¹ Z)) (FamImpl.filterLocal θ) := by
    apply yIdentity_10
    funext X
    show _ = (FamImpl.smul θ (FamImpl.smul θ⁻¹ Z)).Y X ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry X
    rw [hY X]
    show y.Y X ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry (fun o => id (X o)) =
      (y.Y X ⊞₂ (ρ - θ) • entropyFiltration w.A.toGaussianGeometry (fun o => id (X o))) ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry (fun o => id (X o))
    rw [ArithmeticProofFramework.ResidueGeometry.addIdentity_28, tsub_add_cancel_of_le hLe_99]
  have key := ArtinLSeries.Filter.FixBoxTheory.univCardSmul (FamImpl.smul θ⁻¹ Z) θ
  rw [h1]
  intro X hX
  have h := key X hX
  rw [hY X] at h
  exact h

end ArtinLSeries.CoefficientNets.YTsubAddCancelOfLeTheory
