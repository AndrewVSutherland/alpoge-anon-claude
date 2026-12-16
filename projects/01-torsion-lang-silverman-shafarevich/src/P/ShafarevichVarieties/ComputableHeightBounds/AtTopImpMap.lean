import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.E
open MvPolynomial SmoothHypersurfaces.EffectiveFormImpl
open Filter hiding map

theorem NormedAddCommGroupNormedSpace_6.aevalElim (submoduleInProof_8 : AevalCondition_4) {s N : ℕ} {F : LieSubmoduleSubmoduleCondition_2 s N ℂ} (g : GL (Fin N) ℂ) (t : ∀ Y, instMulActionInProof Y F = 0 → Y = 0) (D : Derivation ℚ ℂ ℂ)
    (a1 : ∀ α, D (F.coeff α) = 0) (a2 : ∀ α, D ((aevalInProof g.val F).coeff α) = 0) : g.val.map D = 0 := by
  have totalDegreeEqElim : ∀ {F : LieSubmoduleSubmoduleCondition_2 s N ℂ}, (∀ α, D (F.coeff α) = 0) → supportMonomial_4 D F = 0 := fun {F} a =>
    MvPolynomial.ext _ _ fun α => (((submoduleInProof_8 s N ℂ F).2.2.2.2.2.2.2.2.2 ℚ D).1 α).trans (a α)
  have h2 := totalDegreeEqElim a2
  have z : ∀ w : Matrix (Fin N) (Fin N) ℂ, aevalInProof w (0 : LieSubmoduleSubmoduleCondition_2 s N ℂ) = 0 := fun w => map_zero _
  rw [((submoduleInProof_8 s N ℂ F).2.2.2.2.2.2.2.2.2 ℚ D).2.2.2 g, totalDegreeEqElim a1, z, zero_add, (submoduleInProof_8 s N ℂ F).2.2.2.2.2.2.2.1, ← Matrix.mul_assoc, Units.mul_inv,
    Matrix.one_mul] at h2
  have h3 := congrArg (aevalInProof (g⁻¹).val) h2
  rw [(submoduleInProof_8 s N ℂ _).2.1, Units.mul_inv, (submoduleInProof_8 s N ℂ _).1, z] at h3
  rw [← Matrix.mul_one (g.val.map D), ← g.inv_mul, ← Matrix.mul_assoc, t _ h3, Matrix.zero_mul]

theorem atTopImpMap : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → SubMonotoneRelRelMapData DetInrGtCondition := fun o e D => by
  suffices h : ∀ᶠ k in atTop, DetInrGtCondition D k 0 from h.exists.imp fun _ a _ => a
  simp only [DetInrGtCondition, eventually_imp_distrib_left, eventually_all]
  refine fun d t a b i j => ((e.sized _ ℂ D.y _).2 (((o.smoothHypersurfaces ℚ ℂ).1 _ _).2 fun δ z => ?_)).1
  have w : ∀ x ∈ existsNeZeroInjective D.y, δ x = 0 := fun x m => m.elim (fun q => q ▸ map_zero δ) (z x)
  exact congrFun (congrFun (NormedAddCommGroupNormedSpace_6.aevalElim o.aevalInProof (Matrix.GeneralLinearGroup.mkOfDetNeZero D.g d) t δ (fun α => w _ (a α)) fun α => w _ (b α)) i) j
end ProjectiveVarieties.E
