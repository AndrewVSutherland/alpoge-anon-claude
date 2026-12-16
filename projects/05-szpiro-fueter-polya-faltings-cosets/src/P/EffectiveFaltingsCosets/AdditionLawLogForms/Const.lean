module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.Derivation

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArithmeticCondition_23
open MvPolynomial

variable (S : UltrafilterTendstoTendstoCharZero) {K K₀ : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]

def LamAlgebraMapCondition (Y : S.G.Point K) (D : Derivation S.E K₀ K₀) (δ : S.G.Point K₀) : Prop :=
  ∀ lam : Fin S.ω.g → S.E,
    (∀ v : Fin S.ω.g → S.E, (∃ D', S.homogeneousRestrictScalars D' Y = fun a => algebraMap S.E K (v a)) → ∑ a, lam a * v a = 0) →
    ∑ a, lam a • S.homogeneousRestrictScalars D δ a = 0


theorem iffLam {Y : S.G.Point K} {δ : S.G.Point K₀} : S.StepSubmoduleSystemCondition Y δ ↔ ∀ D, LamAlgebraMapCondition S Y D δ :=
  ⟨fun h D lam hlam => h lam hlam D, fun h lam hlam D => h D lam hlam⟩

theorem addIdentity_102 (D : Derivation S.E K₀ K₀) (A B : S.G.Point K₀) :
    S.homogeneousRestrictScalars D (A + B) = S.homogeneousRestrictScalars D A + S.homogeneousRestrictScalars D B := by
  funext a
  simp only [UltrafilterTendstoTendstoCharZero.homogeneousRestrictScalars, map_add, Pi.add_apply]

theorem mapNegNegApplyEq (D : Derivation S.E K₀ K₀) (A : S.G.Point K₀) : S.homogeneousRestrictScalars D (-A) = -S.homogeneousRestrictScalars D A := by
  funext a
  simp only [UltrafilterTendstoTendstoCharZero.homogeneousRestrictScalars, map_neg, Pi.neg_apply]

namespace LamAlgebraMapCondition
variable {S} {Y : S.G.Point K} {D : Derivation S.E K₀ K₀}

theorem add {A B : S.G.Point K₀} (hA : LamAlgebraMapCondition S Y D A) (hB : LamAlgebraMapCondition S Y D B) : LamAlgebraMapCondition S Y D (A + B) := by
  intro lam hlam
  rw [addIdentity_102]
  simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, hA lam hlam, hB lam hlam, add_zero]

theorem existsCharZeroIsAlgClosed {A : S.G.Point K₀} (hA : LamAlgebraMapCondition S Y D A) : LamAlgebraMapCondition S Y D (-A) := by
  intro lam hlam
  rw [mapNegNegApplyEq]
  simp only [Pi.neg_apply, smul_neg, Finset.sum_neg_distrib, hA lam hlam, neg_zero]

theorem intermediateFieldGt {A B : S.G.Point K₀} (hA : LamAlgebraMapCondition S Y D A) (hB : LamAlgebraMapCondition S Y D B) : LamAlgebraMapCondition S Y D (A - B) := by
  rw [sub_eq_add_neg]
  exact hA.add hB.existsCharZeroIsAlgClosed

theorem const (c : S.G.Point S.E) : LamAlgebraMapCondition S Y D (S.const K₀ c) := by
  intro lam _
  simp [S.constEqZero_4]

end LamAlgebraMapCondition

theorem filterEqMvPolynomial {Y : S.G.Point K} {δ : S.G.Point K₀} (h : S.StepSubmoduleSystemCondition Y δ) (f : K₀ ≃ₐ[S.E] K₀) :
    S.StepSubmoduleSystemCondition Y (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) δ) := by
  rw [iffLam] at h ⊢
  intro D lam hlam
  have hvImpl : ∀ a, S.homogeneousRestrictScalars D (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) δ) a =
      f (S.homogeneousRestrictScalars (CorollariesLogCotangentCondition_6.derivationInProof_32 f D) δ a) := fun a => by
    simp only [UltrafilterTendstoTendstoCharZero.homogeneousRestrictScalars]
    refine S.G.algebraMapIdentity_11 S.homogeneous _ a _ _ (fun t => ?_) δ
    simp [CorollariesLogCotangentCondition_6.derivationIdentity_25]
  have h0 := h (CorollariesLogCotangentCondition_6.derivationInProof_32 f D) lam hlam
  calc ∑ a, lam a • S.homogeneousRestrictScalars D (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) δ) a
      = f (∑ a, lam a • S.homogeneousRestrictScalars (CorollariesLogCotangentCondition_6.derivationInProof_32 f D) δ a) := by
        simp only [hvImpl, map_sum, map_smul]
    _ = 0 := by rw [h0, map_zero]

theorem wittVectorIdentity_12 (f : K₀ ≃ₐ[S.E] K₀) (c : S.G.Point S.E) :
    S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) (S.const K₀ c) = S.const K₀ c := by
  simp only [UltrafilterTendstoTendstoCharZero.const]
  rw [LogForms.GroupLaw.hIdentity]
  have h : ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k S.E K₀) =
      IsScalarTower.toAlgHom S.k S.E K₀ := AlgHom.ext fun t => f.commutes t
  rw [h]

theorem homogeneousIdentity (f g : K₀ ≃ₐ[S.E] K₀) (P : S.G.Point K₀) :
    S.G.map S.homogeneous (((f.trans g : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) P =
      S.G.map S.homogeneous ((g : K₀ →ₐ[S.E] K₀).restrictScalars S.k)
        (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) P) := by
  rw [LogForms.GroupLaw.hIdentity]
  rfl

theorem homogeneousEqP_3 (f : K₀ ≃ₐ[S.E] K₀) (P : S.G.Point K₀) :
    S.G.map S.homogeneous ((f.symm : K₀ →ₐ[S.E] K₀).restrictScalars S.k)
      (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) P) = P := by
  rw [LogForms.GroupLaw.hIdentity]
  exact LogForms.Point.SrcCompatAevalIffTgtData.ext (S.G.pointGtHIdentityGt S.homogeneous _ (LogForms.Point.repInProof P)) (by simpa using LogForms.Point.repInProof P)

theorem homogeneousEqP_2 (f : K₀ ≃ₐ[S.E] K₀) (P : S.G.Point K₀) :
    S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k)
      (S.G.map S.homogeneous ((f.symm : K₀ →ₐ[S.E] K₀).restrictScalars S.k) P) = P := by
  simpa using homogeneousEqP_3 S f.symm P

end Corollaries.LogCotangent.ArithmeticCondition_23
