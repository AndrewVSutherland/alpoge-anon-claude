module
public import P.GaloisPrimeEstimates.ModulusChanges.EuclideanSpaceSpace
public import P.ResidueConePoints.ProjectiveLinePoints.ZModBound
public import P.GaloisPrimeEstimates.ModulusChanges.IndepLeCard

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ResidueGeometry

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem locEqIndep {Γ Δ Θ : Type} [Fintype Γ] {X : MixedSampleSpace → Γ} (hX : IsUniformLocal X) {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z)
    (hXZ : Indep X Z) {E : MixedSampleSpace → Θ} (hE : Loc E) :
    ∃ g : mixedRenamingGroup, moveVar g Z = Z ∧ Indep X (pairVariables Z (moveVar g E)) := by
  classical
  obtain ⟨I, submoduleSize_26, hXI⟩ := ExportDependsOnTheory.existsDependsOn hZImpl hX.1
  have hci : ConditionallyIndependent Z E Z := by
    refine ⟨hZImpl, hE, hZImpl, fun c z e => ?_⟩
    by_cases hce : c = e
    · subst hce
      have h1 : eventProbability (fun ω => Z ω = c ∧ E ω = z ∧ Z ω = c) = eventProbability (fun ω => E ω = z ∧ Z ω = c) :=
        ExportDependsOnTheory.propextSubmoduleEq fun ω => ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2⟩⟩
      have h2 : eventProbability (fun ω => Z ω = c ∧ Z ω = c) = eventProbability (fun ω => Z ω = c) :=
        ExportDependsOnTheory.propextSubmoduleEq fun ω => ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
      rw [h1, h2, mul_comm]
    · have h1 : eventProbability (fun ω => Z ω = c ∧ E ω = z ∧ Z ω = e) = 0 :=
        ExportDependsOnTheory.valueEqZero_26 fun ω h => hce (h.1.symm.trans h.2.2)
      have h2 : eventProbability (fun ω => Z ω = c ∧ Z ω = e) = 0 :=
        ExportDependsOnTheory.valueEqZero_26 fun ω h => hce (h.1.symm.trans h.2)
      rw [h1, h2, zero_mul, zero_mul]
  obtain ⟨g, I₁, hd, hValueEqZero_21, hgEImpl⟩ := hci.algebraicNumbersEqConj (fun _ _ h => h) submoduleSize_26
  have hT : Indep (submoduleSize I₁) (pairVariables X Z) :=
    indepInProof (ExportDependsOnTheory.dependsOnSubmoduleSize I₁)
      (by simpa using ExportDependsOnTheory.dependsOnInProof hXI submoduleSize_26) hd.symm
  have hNormLeT : Indep X (pairVariables (submoduleSize I₁) Z) := (Indep.elimInProof hT hXZ).2
  refine ⟨g, hValueEqZero_21, hNormLeT.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule X) fun ω ω' h => ?_⟩
  simp only [pairVariables, Prod.mk.injEq] at h ⊢
  exact ⟨h.2, hgEImpl ω ω' (by simp only [pairVariables, Prod.mk.injEq]; exact ⟨h.2, h.1⟩)⟩

theorem zModLeCard {σ Γ T : Type} [Fintype σ] [DecidableEq σ] [Fintype T] [DecidableEq T] {Z : MixedSampleSpace → Γ}
    (hZImpl : Loc Z) {N m : ℕ} [NeZero N] [NeZero m] (hm : m ≤ N) (b : Module.Basis D ℤ O)
    (ρ : T → O →+* ZMod m) (mulLeAdd : Function.Bijective (euclideanSpaceSpace b ρ)) {X : MixedSampleSpace → expIdentity D N} (hX : IsUniformLocal X)
    (hXZ : Indep X Z) {t : σ → MixedSampleSpace → ZMod m} (ht : ∀ β, IsDeterminedBy (t β) Z) {E : σ → MixedSampleSpace → ZMod m}
    (hE : IsUniformLocal (fun ω β => E β ω)) :
    ∃ E' : σ ⊕ T → MixedSampleSpace → ZMod m, IsUniformLocal (fun ω α => E' α ω) ∧
      (∀ β, eventProbability (fun ω => E' (Sum.inl β) ω ≠ t β ω) ≤ eventProbability (fun ω => E β ω ≠ t β ω)) ∧
      eventProbability (fun ω => ∃ τ, E' (Sum.inr τ) ω ≠ ρ τ (lieLeNorm b (X ω))) ≤ Fintype.card D * (m : ℝ) / N := by
  classical
  set Et : MixedSampleSpace → (σ → ZMod m) := fun ω β => E β ω with hEt
  obtain ⟨g, hValueEqZero_21, hGDivisibility⟩ := locEqIndep hX hZImpl hXZ hE.1
  set E₁ : MixedSampleSpace → (σ → ZMod m) := moveVar g Et with hCoeffMemExpBound
  have hSubEqEquiv : IsUniformLocal E₁ := hE.locInProof g
  have dependsOnInProof_15 : Loc (pairVariables Z E₁) := Loc.evalEqZero hZImpl hSubEqEquiv.1
  have evalInProof_31 : IsUniformLocal fun o (_ : Unit) => X o := by
    exact ExportDependsOnTheory.submoduleIndep hX
      { toFun := fun x (_ : Unit) => x, invFun := fun f => f (), left_inv := fun _ => rfl,
        right_inv := fun f => funext fun u => by cases u; rfl }
  have hIndepIdentity_73 : Indep (fun o (_ : Unit) => X o) (pairVariables Z E₁) :=
    hGDivisibility.mono (fun ω ω' h => by simp only [h]) (ExportDependsOnTheory.submoduleInjectiveSubmodule _)
  obtain ⟨F, Q, hAevalEqDerivation, hind, hErrBound⟩ :=
    indepLeCard (σ := Unit) (q := fun _ => N) (fun _ => b) evalInProof_31 dependsOnInProof_15 hIndepIdentity_73 (fun _ => hm)
  have hByIdentity_252 : IsUniformLocal (pairVariables (F ()) (Q ())) := by
    exact ExportDependsOnTheory.submoduleIndep hAevalEqDerivation
      { toFun := fun f => f (), invFun := fun x (_ : Unit) => x, left_inv := fun f => funext fun u => by cases u; rfl,
        right_inv := fun _ => rfl }
  have hFu : IsUniformLocal (F ()) := ExportDependsOnTheory.submoduleSubmoduleHA hByIdentity_252
  have hIndep_3 : IsUniformLocal fun ω => euclideanSpaceSpace b ρ (F () ω) :=
    ExportDependsOnTheory.submoduleIndep hFu (Equiv.ofBijective _ mulLeAdd)
  have hIndepIdentity_89 : Indep (fun ω => euclideanSpaceSpace b ρ (F () ω)) E₁ :=
    hind.mono (fun ω ω' h => by
      have h' : F () ω = F () ω' := congrFun (congrArg (fun p => p.2.1) h) ()
      simp only [h']) fun ω ω' h => by
        simp only [pairVariables, Prod.mk.injEq] at h
        exact h.2
  have pairInProof_27 : IsUniformLocal (pairVariables E₁ fun ω => euclideanSpaceSpace b ρ (F () ω)) := indepIff.2 ⟨hSubEqEquiv, hIndep_3, hIndepIdentity_89.symm⟩
  have hgt : ∀ β, moveVar g (t β) = t β := fun β => funext fun ω => ht β _ _ (congrFun hValueEqZero_21 ω)
  refine ⟨fun α ω => Sum.elim (fun β => E₁ ω β) (fun τ => euclideanSpaceSpace b ρ (F () ω) τ) α, ?_, fun β => ?_, ?_⟩
  · have h := ExportDependsOnTheory.submoduleIndep pairInProof_27 (Equiv.sumArrowEquivProdArrow σ T (ZMod m)).symm
    convert h using 2 with ω
    funext α
    cases α <;> rfl
  · have hloc : Loc (fun ω => E β ω ≠ t β ω) :=
      (Loc.evalEqZero (hE.1.comp fun s => s β) (hZImpl.rootSharpMordellConjecture (ht β))).comp fun p : ZMod m × ZMod m => p.1 ≠ p.2
    have : (fun ω => (Sum.elim (fun β => E₁ ω β) (fun τ => euclideanSpaceSpace b ρ (F () ω) τ) (Sum.inl β)) ≠ t β ω) =
        moveVar g (fun ω => E β ω ≠ t β ω) := by
      funext ω
      simp only [Sum.elim_inl, hCoeffMemExpBound, moveVar, Function.comp_apply, hEt]
      rw [show t β (g.1.symm ω) = t β ω from congrFun (hgt β) ω]
    rw [this, locIdentity_2 g hloc]
  · refine le_trans (MeasureTheory.measureReal_mono fun ω
      (hω : ∃ τ, euclideanSpaceSpace b ρ (F () ω) τ ≠ ρ τ (lieLeNorm b (X ω))) => ?_) (hErrBound ())
    show lieLeNorm b (X ω) ≠ lieLeNorm b (F () ω) + (m : ℤ) • ∑ j, ((Q () ω j : ℕ) : ℤ) • b j
    intro h
    obtain ⟨τ, hτ⟩ := hω
    apply hτ
    rw [h, map_add, map_zsmul, zsmul_eq_mul, zModIdentity_17]
    simp [euclideanSpaceSpace, ZMod.natCast_zmod_val]

end ZeroFreeHalfPlane.Field
