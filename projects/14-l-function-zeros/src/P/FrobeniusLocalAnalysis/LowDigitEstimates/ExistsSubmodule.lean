module
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.PrimeAlgebraicNumbers
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ExistsSubmodule2

@[expose] public section

noncomputable section
open MeasureTheory
namespace ArtinLSeries.LocalResolutionData.SubtypePiEquivPiProdPUnitTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

theorem existsSubmodule_34 {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] {q q' : ι → ℕ}
    [∀ z, NeZero (q z)] [∀ z, NeZero (q' z)] (Θ : ι → Type) [∀ z, Fintype (Θ z)] [∀ z, Nonempty (Θ z)]
    (f : ∀ z, expIdentity D (q z) → Θ z → expIdentity D (q' z))
    (hf : ∀ z (X : MixedSampleSpace → expIdentity D (q z)) (W : MixedSampleSpace → Θ z) {Γ : Type} [Fintype Γ] (V : MixedSampleSpace → Γ),
      IsUniformLocal (pairVariables (pairVariables X W) V) → IsUniformLocal (pairVariables (fun o => f z (X o) (W o)) V))
    (X : ∀ z, MixedSampleSpace → expIdentity D (q z)) (hX : IsUniformLocal (fun o z => X z o)) :
    ∃ W : ∀ z, MixedSampleSpace → Θ z, IsUniformLocal (fun o z => (X z o, W z o)) ∧ IsUniformLocal (fun o z => f z (X z o) (W z o)) := by
  classical
  obtain ⟨Wf, hWfImpl⟩ := OfPredFalseMeasureRealEmptyTheory.existsSubmodule (Θ := ∀ z, Θ z) (fun o z => X z o) hX
  let e : (∀ z, expIdentity D (q z)) × (∀ z, Θ z) ≃ ∀ z, expIdentity D (q z) × Θ z :=
    { toFun := fun p z => (p.1 z, p.2 z)
      invFun := fun p => (fun z => (p z).1, fun z => (p z).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have indepInProof_38 : IsUniformLocal (fun o z => (X z o, Wf o z)) := submoduleIndep hWfImpl e
  refine ⟨fun z o => Wf o z, indepInProof_38, ?_⟩
  have hE : ∀ z, IsUniformLocal (fun o => (X z o, Wf o z)) := (iffCardSubmoduleIndep.mp indepInProof_38).1
  have hbal_2 : ∀ z, SubmoduleCondition_3 (fun p : expIdentity D (q z) × Θ z => f z p.1 p.2) := by
    intro z c
    have h1 : IsUniformLocal (pairVariables (pairVariables (X z) (fun o => Wf o z)) (fun _ : MixedSampleSpace => ())) :=
      submoduleIndep (hE z) (Equiv.prodPUnit _).symm
    have h2 := submoduleSubmoduleHA (hf z (X z) (fun o => Wf o z) (fun _ : MixedSampleSpace => ()) h1)
    have h3 := h2.2 c
    have h4 := filterIdentityUnivGt (hE z) (fun p => f z p.1 p.2 = c)
    have h5 : ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun p : expIdentity D (q z) × Θ z => f z p.1 p.2 = c) =
        1 / Fintype.card (expIdentity D (q' z)) := h4.symm.trans h3
    simp only [ContinuousDifferentiableCondition.degreeOfEqMinpoly] at h5
    have hΓ : (0 : ℝ) < Fintype.card (expIdentity D (q z) × Θ z) := by exact_mod_cast Fintype.card_pos
    have hΔ : (0 : ℝ) < Fintype.card (expIdentity D (q' z)) := by exact_mod_cast Fintype.card_pos
    rw [div_eq_div_iff hΓ.ne' hΔ.ne', one_mul] at h5
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h6Impl : ((Finset.univ.filter fun p : expIdentity D (q z) × Θ z => f z p.1 p.2 = c).card : ℝ) *
        Fintype.card (expIdentity D (q' z)) = Fintype.card (expIdentity D (q z) × Θ z) := by
      convert h5 using 4
      ext p
      simp only [Finset.mem_filter]
    exact_mod_cast h6Impl
  have hG : SubmoduleCondition_3 (fun p : (∀ z, expIdentity D (q z) × Θ z) => fun z => f z (p z).1 (p z).2) := by
    intro c
    have e2 : {p : ∀ z, expIdentity D (q z) × Θ z // (fun z => f z (p z).1 (p z).2) = c} ≃
        ∀ z, {b : expIdentity D (q z) × Θ z // f z b.1 b.2 = c z} :=
      (Equiv.subtypeEquivRight (fun p => funext_iff)).trans
        (Equiv.subtypePiEquivPi (β := fun z => expIdentity D (q z) × Θ z) (p := fun z b => f z b.1 b.2 = c z))
    rw [Nat.card_congr e2, Nat.card_pi, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun z _ => hbal_2 z (c z)
  exact IsUniformLocal.comp indepInProof_38 hG

end ArtinLSeries.LocalResolutionData.SubtypePiEquivPiProdPUnitTheory

end
