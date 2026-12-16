module
public import P.ThetaIntegralModels.JacobianMinorPatches.AlgebraMapCondition

public section

namespace Arithmetic.AbelianHeights.MinorPatches

open DirectSum

variable {A K : Type} [CommRing A] [Field K]

private def submoduleInProof_135 (i : A →+* K) (σ : K →+* K) (d : ℤ) : Submodule ℤ A :=
  (AddMonoidHom.eqLocus (σ.toAddMonoidHom.comp i.toAddMonoidHom)
    ((AddMonoidHom.mulLeft ((2 : K) ^ d)).comp i.toAddMonoidHom)).toIntSubmodule

private theorem submoduleIffPow_3 {i : A →+* K} {σ : K →+* K} {d : ℤ} {v : A} :
    v ∈ submoduleInProof_135 i σ d ↔ σ (i v) = 2 ^ d * i v := Iff.rfl

private theorem gradedMonoidSubmodule_2 [CharZero K] (i : A →+* K) (σ : K →+* K) :
    SetLike.GradedMonoid (submoduleInProof_135 i σ) where
  one_mem := by simp [submoduleIffPow_3]
  mul_mem := by
    intro d e a b ha hb
    rw [submoduleIffPow_3] at ha hb ⊢
    rw [map_mul, map_mul, ha, hb, zpow_add₀ two_ne_zero]
    ring

private theorem iSupIndepSubmodule_2 [CharZero K] {i : A →+* K} (hi : Function.Injective i)
    (σ : K →+* K) : iSupIndep (submoduleInProof_135 i σ) := by
  let E : ℤ → Submodule ℚ K := fun d ↦
    Module.End.eigenspace σ.toRatAlgHom.toLinearMap ((2 : ℚ) ^ d)
  have hE : iSupIndep E := (Module.End.eigenspaces_iSupIndep _).comp
    (zpow_right_injective₀ two_pos (by norm_num))
  have hmem : ∀ d, ∀ v ∈ submoduleInProof_135 i σ d, i v ∈ E d := fun d v hvImpl ↦ by
    simp [E, submoduleIffPow_3.1 hvImpl, Rat.smul_def]
  intro d
  rw [Submodule.disjoint_def]
  intro v hvImpl hv'
  have hsup : ⨆ e, ⨆ (_ : e ≠ d), submoduleInProof_135 i σ e ≤
      ((⨆ e, ⨆ (_ : e ≠ d), E e).restrictScalars ℤ).comap i.toIntAlgHom.toLinearMap :=
    iSup₂_le fun e he w hw ↦ le_iSup₂ (f := fun e (_ : e ≠ d) ↦ E e) e he (hmem e w hw)
  exact hi ((Submodule.disjoint_def.1 (hE d) _ (hmem d v hvImpl) (hsup hv')).trans (map_zero i).symm)

theorem iSupSubmodule : CharZeroInjectiveCondition := by
  intro A K _ _ _ i σ hi hA V _ ξ τ
  have htop : iSup (submoduleInProof_135 i σ) = ⊤ := by
    rw [eq_top_iff, ← Submodule.toAddSubgroup_le, Submodule.top_toAddSubgroup, ← hA]
    exact (AddSubgroup.closure_le _).2 <|
      Set.iUnion_subset fun d w hw ↦ Submodule.mem_iSup_of_mem d hw
  let := gradedMonoidSubmodule_2 i σ
  let := (isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndepSubmodule_2 hi σ)
    htop).chooseDecomposition
  let : GradedRing (submoduleInProof_135 i σ) := {}
  let f : ∀ d, submoduleInProof_135 i σ d →+ V := fun d ↦
    (AddMonoidHom.mulLeft ((τ ^ d : Vˣ) : V)).comp
      (ξ.toAddMonoidHom.comp (submoduleInProof_135 i σ d).subtype.toAddMonoidHom)
  have honeImpl : f 0 (GradedMonoid.GOne.one (A := fun n ↦ submoduleInProof_135 i σ n)) = 1 := by
    simp [f]
  have hmul : ∀ {d e : ℤ} (a : submoduleInProof_135 i σ d) (b : submoduleInProof_135 i σ e),
      f (d + e) (GradedMonoid.GMul.mul (A := fun n ↦ submoduleInProof_135 i σ n) a b) = f d a * f e b := by
    intro d e a b
    simp [f, zpow_add]
    ring
  refine ⟨(toSemiring f honeImpl hmul).comp (decomposeRingEquiv (submoduleInProof_135 i σ)).toRingHom,
    fun d v hvImpl ↦ ?_⟩
  change toSemiring f honeImpl hmul (decompose (submoduleInProof_135 i σ) v) = _
  rw [decompose_of_mem _ (submoduleIffPow_3.2 hvImpl), toSemiring_of]
  rfl

end Arithmetic.AbelianHeights.MinorPatches
