module

public import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules

@[expose] public section

open MeasureTheory

namespace ArithmeticProofFramework.ResidueGeometry

variable {Γ Δ Θ : Type}

theorem submoduleSize_4 (I : Finset MixedAlphabetIndex) : IsUniformLocal (submoduleSize I) := ⟨ExportDependsOnTheory.locSubmoduleSize I, fun c => by
  rw [← ExportDependsOnTheory.submoduleSizeEqCard I c, MeasureTheory.map_measureReal_apply
    (ExportDependsOnTheory.measurableSubmoduleSize I) (measurableSet_singleton c)]; rfl⟩

theorem IsUniformLocal.locInProof [Fintype Γ] {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) (g : mixedRenamingGroup) : IsUniformLocal (moveVar g E) :=
  ⟨Loc.locInProof h.1 g, fun c => h.2 c ▸ locIdentity_2 g (Loc.comp h.1 (· = c))⟩

theorem IsUniformLocal.comp [Fintype Γ] [Fintype Δ] {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) {f : Γ → Δ} (hf : SubmoduleCondition_3 f) :
    IsUniformLocal (f ∘ E) := by
  classical
  refine ⟨Loc.comp h.1 f, fun c => ?_⟩
  have hc : (Nat.card {a // f a = c} : ℝ) * Fintype.card Δ = Fintype.card Γ := mod_cast hf c
  have : Nonempty Γ := ⟨E (Classical.arbitrary MixedSampleSpace)⟩; have : Nonempty Δ := ⟨c⟩
  rw [Function.comp_def, ExportDependsOnTheory.filterIdentity_3 h.1 (f · = c) (s := .univ) (by simp)]
  simp [h.2, Nat.card_eq_fintype_card, Fintype.card_subtype] at hc ⊢
  field_simp; linarith

theorem uniqueApplySymmApply [Fintype Γ] [Fintype Δ] (e : Γ ≃ Δ) : SubmoduleCondition_3 e := fun c => by
  simp [Nat.card_eq_fintype_card, Fintype.card_congr e, ← e.eq_symm_apply]

theorem cardEqFintypeCardCardSubtype [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] (f : Γ →+ Δ)
    (hf : Function.Surjective f) : SubmoduleCondition_3 f := fun c => by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_univ (α := Γ),
    Finset.card_eq_sum_card_fiberwise (f := f) (s := .univ) (t := .univ) (by simp),
    Finset.sum_congr rfl fun d _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf d) (hf c)]
  simp [mul_comm]

namespace ExportDependsOnTheory

theorem submoduleIndep [Fintype Γ] [Fintype Δ] {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) (e : Γ ≃ Δ) :
    IsUniformLocal fun ω => e (E ω) := IsUniformLocal.comp h (uniqueApplySymmApply e)

theorem mulIdentity_56 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') (P : Γ → Prop) (Q : Δ → Prop) :
    eventProbability (fun ω => P (Z ω) ∧ Q (Z' ω)) = eventProbability (fun ω => P (Z ω)) * eventProbability fun ω => Q (Z' ω) := by
  classical
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := And.intro (separableEqEval h.1) (separableEqEval h.2.1)
  change (eventProbability fun ω => P (pairVariables Z Z' ω).1 ∧ Q (pairVariables Z Z' ω).2) = _
  rw [filterIdentity_3 (Loc.evalEqZero h.1 h.2.1) (fun x => P x.1 ∧ Q x.2) (s := s ×ˢ t)
    (fun ω => Finset.mem_product.2 ⟨hs ω, ht ω⟩), filterIdentity_3 h.1 P hs, filterIdentity_3 h.2.1 Q ht,
    Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr (by ext; simp [and_and_and_comm]) fun x _ => ?_
  rw [← h.2.2]; exact propextSubmoduleEq fun ω => Prod.ext_iff

theorem submoduleInjectiveSubmodule (Z : MixedSampleSpace → Γ) : IsDeterminedBy Z Z := fun _ _ h => h

theorem submoduleInjective (Z : MixedSampleSpace → Γ) (Z' : MixedSampleSpace → Δ) : IsDeterminedBy Z (pairVariables Z Z') :=
  fun _ _ h => congrArg Prod.fst h

theorem submoduleInjective_2 (Z : MixedSampleSpace → Γ) (Z' : MixedSampleSpace → Δ) : IsDeterminedBy Z' (pairVariables Z Z') :=
  fun _ _ h => congrArg Prod.snd h

theorem submoduleSubmoduleHA [Fintype Γ] [Fintype Δ] {E : MixedSampleSpace → Γ} {E' : MixedSampleSpace → Δ} (h : IsUniformLocal (pairVariables E E')) :
    IsUniformLocal E := IsUniformLocal.comp h (f := Prod.fst) fun c => by
  rw [Nat.card_congr (⟨fun a => a.1.2, fun d => ⟨(c, d), rfl⟩, by rintro ⟨⟨_, _⟩, rfl⟩; rfl,
    fun _ => rfl⟩ : {a : Γ × Δ // a.1 = c} ≃ Δ), Nat.card_eq_fintype_card, Fintype.card_prod,
    mul_comm]

theorem submoduleHASubmodule [Fintype Γ] [Fintype Δ] {E : MixedSampleSpace → Γ} {E' : MixedSampleSpace → Δ} (h : IsUniformLocal (pairVariables E E')) :
    IsUniformLocal E' := submoduleSubmoduleHA (E' := E) (submoduleIndep h (Equiv.prodComm Γ Δ))

end ExportDependsOnTheory

theorem indepIff [Fintype Γ] [Fintype Δ] {E : MixedSampleSpace → Γ} {E' : MixedSampleSpace → Δ} :
    IsUniformLocal (pairVariables E E') ↔ IsUniformLocal E ∧ IsUniformLocal E' ∧ Indep E E' := by
  have hcard : (1 : ℝ) / Fintype.card (Γ × Δ) = 1 / Fintype.card Γ * (1 / Fintype.card Δ) := by
    rw [Fintype.card_prod, Nat.cast_mul, one_div_mul_one_div]
  have hDetNeContinuousAt (c : Γ) (z : Δ) : (eventProbability fun ω => pairVariables E E' ω = (c, z)) =
      eventProbability fun ω => E ω = c ∧ E' ω = z := ExportDependsOnTheory.propextSubmoduleEq fun _ => Prod.ext_iff
  refine ⟨fun h => ?_, fun ⟨h₁, h₂, _, _, hind⟩ => ⟨Loc.evalEqZero h₁.1 h₂.1, fun a => ?_⟩⟩
  · obtain ⟨h₁, h₂⟩ := And.intro (ExportDependsOnTheory.submoduleSubmoduleHA h) (ExportDependsOnTheory.submoduleHASubmodule h)
    exact ⟨h₁, h₂, h₁.1, h₂.1, fun c z => by rw [← hDetNeContinuousAt, h.2 (c, z), h₁.2 c, h₂.2 z, hcard]⟩
  · rw [hDetNeContinuousAt, hind a.1 a.2, h₁.2, h₂.2, hcard]

theorem iffCardSubmoduleIndep {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {E : ∀ α, MixedSampleSpace → Γ α} : IsUniformLocal (fun ω α => E α ω) ↔ (∀ α, IsUniformLocal (E α)) ∧ MutuallyIndependent E := by
  have hDetNeContinuousAt (c : (α : σ) → Γ α) : (eventProbability fun ω => (fun α => E α ω) = c) =
      eventProbability fun ω => ∀ α, E α ω = c α := ExportDependsOnTheory.propextSubmoduleEq fun _ => funext_iff
  have hcard : (1 : ℝ) / Fintype.card ((α : σ) → Γ α) = ∏ α, (1 : ℝ) / Fintype.card (Γ α) := by
    rw [Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
  refine ⟨fun h => ?_, fun ⟨hE, _, hind⟩ => ⟨Loc.productSubmodules fun α => (hE α).1, fun c => ?_⟩⟩
  · have hE : ∀ α, IsUniformLocal (E α) := fun α =>
      ExportDependsOnTheory.submoduleSubmoduleHA (E' := fun ω (j : {j // j ≠ α}) => E j ω)
        (ExportDependsOnTheory.submoduleIndep h (Equiv.piSplitAt α Γ))
    refine ⟨hE, fun α => (hE α).1, fun c => ?_⟩
    rw [← hDetNeContinuousAt, h.2 c, hcard]
    exact Finset.prod_congr rfl fun α _ => ((hE α).2 (c α)).symm
  · rw [hDetNeContinuousAt, hind c, hcard]
    exact Finset.prod_congr rfl fun α _ => (hE α).2 (c α)

theorem Indep.symm {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') : Indep Z' Z :=
  ⟨h.2.1, h.1, fun z c => by rw [ExportDependsOnTheory.propextSubmoduleEq fun _ => and_comm, h.2.2 c z, mul_comm]⟩

theorem Indep.locInProof {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') (g : mixedRenamingGroup) :
    Indep (moveVar g Z) (moveVar g Z') :=
  ⟨Loc.locInProof h.1 g, Loc.locInProof h.2.1 g, fun c z => (locIdentity_2 g (Loc.comp (Loc.evalEqZero h.1 h.2.1) fun a =>
    a.1 = c ∧ a.2 = z)).trans ((h.2.2 c z).trans (congrArg₂ (· * ·)
      (locIdentity_2 g (Loc.comp h.1 (· = c))).symm (locIdentity_2 g (Loc.comp h.2.1 (· = z))).symm))⟩

theorem Indep.mono {Γ' Δ' : Type} {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {Y : MixedSampleSpace → Γ'} {Y' : MixedSampleSpace → Δ'}
    (h : Indep Z Z') (hY : IsDeterminedBy Y Z) (hY' : IsDeterminedBy Y' Z') : Indep Y Y' := by
  refine ⟨Loc.rootSharpMordellConjecture h.1 hY, Loc.rootSharpMordellConjecture h.2.1 hY', fun c z => ?_⟩
  obtain ⟨P, hP⟩ := ExportDependsOnTheory.existsPropext (A := (Y · = c)) fun ω ω' hω =>
    congrArg (· = c) (hY ω ω' hω)
  obtain ⟨Q, hQ⟩ := ExportDependsOnTheory.existsPropext (A := (Y' · = z)) fun ω ω' hω =>
    congrArg (· = z) (hY' ω ω' hω)
  rw [hP, hQ, ← ExportDependsOnTheory.mulIdentity_56 h P Q]
  exact ExportDependsOnTheory.propextSubmoduleEq fun ω => by rw [congrFun hP ω, congrFun hQ ω]

theorem indepInProof {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {I I' : Finset MixedAlphabetIndex}
    (h : DependsOn Z (I : Set MixedAlphabetIndex)) (h' : DependsOn Z' (I' : Set MixedAlphabetIndex)) (hd : Disjoint I I') :
    Indep Z Z' := ⟨⟨I, h⟩, ⟨I', h'⟩, fun c z => ExportDependsOnTheory.mulIdentity_115
    (ExportDependsOnTheory.dependsOnInProof_3 h (ExportDependsOnTheory.dependsOnGt Z (· = c)))
    (ExportDependsOnTheory.dependsOnInProof_3 h' (ExportDependsOnTheory.dependsOnGt Z' (· = z))) hd⟩

theorem Indep.elimInProof {Z₁ : MixedSampleSpace → Γ} {Z₂ : MixedSampleSpace → Δ} {Z₃ : MixedSampleSpace → Θ} (h : Indep Z₁ (pairVariables Z₂ Z₃))
    (h' : Indep Z₂ Z₃) : Indep (pairVariables Z₁ Z₂) Z₃ ∧ Indep Z₂ (pairVariables Z₁ Z₃) := by
  have e₁ := fun a b c => h.2.2 a (b, c)
  have e₂ := (Indep.mono h (ExportDependsOnTheory.submoduleInjectiveSubmodule Z₁) (ExportDependsOnTheory.submoduleInjective Z₂ Z₃)).2.2
  have e₃ := (Indep.mono h (ExportDependsOnTheory.submoduleInjectiveSubmodule Z₁) (ExportDependsOnTheory.submoduleInjective_2 Z₂ Z₃)).2.2
  simp only [pairVariables, Prod.mk.injEq] at e₁ e₂ e₃
  refine ⟨⟨Loc.evalEqZero h.1 h'.1, h'.2.1, fun ⟨a, b⟩ c => ?_⟩,
    ⟨h'.1, Loc.evalEqZero h.1 h'.2.1, fun b ⟨a, c⟩ => ?_⟩⟩ <;>
    simp only [pairVariables, Prod.mk.injEq]
  · rw [e₂, mul_assoc, ← h'.2.2 b c, ← e₁]; exact ExportDependsOnTheory.propextSubmoduleEq fun _ => and_assoc
  · rw [e₃, mul_left_comm, ← h'.2.2 b c, ← e₁]
    exact ExportDependsOnTheory.propextSubmoduleEq fun _ => and_left_comm

theorem Indep.mvPolynomialDvdAeval [Fintype Γ] {E : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hE : IsUniformLocal E) (h : Indep E Z)
    (e : Δ → Γ ≃ Γ) : IsUniformLocal (fun ω => e (Z ω) (E ω)) ∧ Indep (fun ω => e (Z ω) (E ω)) Z := by
  have hF : Loc fun ω => e (Z ω) (E ω) := Loc.comp (Loc.evalEqZero hE.1 h.2.1) fun p => e p.2 p.1
  have meet : ∀ c z, (eventProbability fun ω => e (Z ω) (E ω) = c ∧ Z ω = z) =
      1 / Fintype.card Γ * eventProbability fun ω => Z ω = z := fun c z => by
    rw [← hE.2 ((e z).symm c), ← h.2.2]
    exact ExportDependsOnTheory.propextSubmoduleEq fun ω => and_congr_left fun hz => by
      rw [hz, Equiv.eq_symm_apply]
  obtain ⟨s, hs⟩ := ExportDependsOnTheory.separableEqEval h.2.1
  have valuationIdentity_2 : ∀ c, (eventProbability fun ω => e (Z ω) (E ω) = c) = 1 / Fintype.card Γ := fun c => by
    rw [← ExportDependsOnTheory.sumIdentity_27 (A := fun ω => e (Z ω) (E ω) = c) h.2.1 (Loc.comp hF (· = c))
      fun ω _ => hs ω, Finset.sum_congr rfl fun z _ => (ExportDependsOnTheory.propextSubmoduleEq fun _ =>
        and_comm).trans (meet c z), ← Finset.mul_sum, ExportDependsOnTheory.iccEqW h.2.1 hs, mul_one]
  exact ⟨⟨hF, valuationIdentity_2⟩, hF, h.2.1, fun c z => by rw [meet c z, valuationIdentity_2]⟩

namespace ExportDependsOnTheory

private theorem prodIdentity_101 {σ : Type} {A : σ → MixedSampleSpace → Prop} {I : σ → Finset MixedAlphabetIndex}
    (h : ∀ α, DependsOn (A α) (I α : Set MixedAlphabetIndex)) (hd : Pairwise fun α β => Disjoint (I α) (I β))
    (s : Finset σ) : eventProbability (fun ω => ∀ α ∈ s, A α ω) = ∏ α ∈ s, eventProbability (A α) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using oneIdentity_10 (A := fun _ => True) fun _ => trivial
  | insert a s ha ih =>
    have hs : DependsOn (fun ω => ∀ α ∈ s, A α ω) ((s.biUnion I : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
      fun x y hxy => propext (forall₂_congr fun α hα => Iff.of_eq ((h α) fun i hi =>
        hxy i (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨α, hα, hi⟩))))
    rw [Finset.prod_insert ha, ← ih, ← mulIdentity_115 (h a) hs
      ((Finset.disjoint_biUnion_right _ _ _).2 fun b hb => hd fun e => ha (e ▸ hb))]
    exact propextSubmoduleEq fun ω => by simp

theorem keyInductionOn {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, MixedSampleSpace → Γ α}
    {I : σ → Finset MixedAlphabetIndex} (h : ∀ α, DependsOn (Z α) (I α : Set MixedAlphabetIndex))
    (hd : Pairwise fun α β => Disjoint (I α) (I β)) : MutuallyIndependent Z :=
  ⟨fun α => ⟨I α, h α⟩, fun c => (propextSubmoduleEq fun _ => by simp).trans (prodIdentity_101
    (A := fun α ω => Z α ω = c α) (fun α => dependsOnInProof_3 (h α) (dependsOnGt (Z α) (· = c α)))
    hd _)⟩

theorem locInProof_6 {Z : MixedSampleSpace → Γ} (h : Loc Z) (g : mixedRenamingGroup) : SameLaw (moveVar g Z) Z :=
  fun c => locIdentity_2 g (Loc.comp h (· = c))

theorem bothInProof [Fintype Γ] {E E' : MixedSampleSpace → Γ} (h : IsUniformLocal E) (h' : IsUniformLocal E') :
    SameLaw E E' := fun c => (h.2 c).trans (h'.2 c).symm

theorem extIffHE {Z Y : MixedSampleSpace → Γ} {Z' Y' : MixedSampleSpace → Δ} (h : Indep Z Z') (h' : Indep Y Y')
    (l : SameLaw Z Y) (l' : SameLaw Z' Y') : SameLaw (pairVariables Z Z') (pairVariables Y Y') := fun ⟨a, b⟩ => by
  simp only [pairVariables, Prod.mk.injEq]; rw [h.2.2 a b, h'.2.2 a b, l a, l' b]

end ExportDependsOnTheory

end ArithmeticProofFramework.ResidueGeometry
