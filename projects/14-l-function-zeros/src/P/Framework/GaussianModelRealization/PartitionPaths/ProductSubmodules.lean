module

public import P.Framework.GaussianModelRealization.PartitionPaths.Coord

import P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

open MeasureTheory

open scoped BigOperators

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry

variable {Γ Δ Θ : Type}

namespace ExportDependsOnTheory

abbrev SizeCarrier_2 (I : Finset MixedAlphabetIndex) : Type := (n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))

theorem submoduleSizeEqX (I : Finset MixedAlphabetIndex) (x : SizeCarrier_2 I) : submoduleSize I (extendByZero I x) = x :=
  funext fun n => by simp [submoduleSize, extendByZero, n.2]

theorem submoduleSizeIdentity {Z : MixedSampleSpace → Γ} {I : Finset MixedAlphabetIndex} (h : DependsOn Z (I : Set MixedAlphabetIndex)) (ω : MixedSampleSpace) :
    Z (extendByZero I (submoduleSize I ω)) = Z ω :=
  h fun i hi => by simp [submoduleSize, extendByZero, Finset.mem_coe.mp hi]

theorem dependsOnSubmoduleSize (I : Finset MixedAlphabetIndex) : DependsOn (submoduleSize I) (I : Set MixedAlphabetIndex) :=
  fun _ _ h => funext fun n => h n n.2

theorem locSubmoduleSize (I : Finset MixedAlphabetIndex) : Loc (submoduleSize I) := ⟨I, dependsOnSubmoduleSize I⟩

theorem dependsOnInProof_3 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {S : Set MixedAlphabetIndex} (h : DependsOn Z S)
    (h' : IsDeterminedBy Z' Z) : DependsOn Z' S :=
  fun _ _ e => h' _ _ (h e)

theorem dependsOnInProof {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {I I' : Finset MixedAlphabetIndex}
    (h : DependsOn Z (I : Set MixedAlphabetIndex)) (h' : DependsOn Z' (I' : Set MixedAlphabetIndex)) :
    DependsOn (pairVariables Z Z') ((I ∪ I' : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
  fun _ _ e => Prod.ext (h fun i hi => e i (by simp [hi])) (h' fun i hi => e i (by simp [hi]))

theorem dependsOnGt (Z : MixedSampleSpace → Γ) (f : Γ → Δ) : IsDeterminedBy (fun ω => f (Z ω)) Z :=
  fun _ _ h => congrArg f h

theorem existsPropext {Z : MixedSampleSpace → Γ} {A : MixedSampleSpace → Prop} (h : IsDeterminedBy A Z) :
    ∃ P : Γ → Prop, A = fun ω => P (Z ω) :=
  ⟨fun c => ∃ ω, Z ω = c ∧ A ω, funext fun ω => propext
    ⟨fun hA => ⟨ω, rfl, hA⟩, fun ⟨ω', h₁, h₂⟩ => (h ω' ω h₁).mp h₂⟩⟩

theorem locIdentity_4 (g h : mixedRenamingGroup) (Z : MixedSampleSpace → Γ) : moveVar (g * h) Z = moveVar g (moveVar h Z) := rfl

theorem zIdentity_4 (g : mixedRenamingGroup) (Z : MixedSampleSpace → Γ) : moveVar g (moveVar g⁻¹ Z) = Z := by
  rw [← locIdentity_4, mul_inv_cancel]; rfl

private theorem iffDependsOn {p : MixedAlphabetIndex → Prop} {x y : MixedSampleSpace} :
    (fun n : {n // p n} => x n) = (fun n : {n // p n} => y n) ↔ ∀ n, p n → x n = y n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

theorem dependsOnInProof_5 {g : mixedRenamingGroup} {I : Finset MixedAlphabetIndex} (hg : Renaming g.1 I) {Z : MixedSampleSpace → Γ}
    (h : DependsOn Z (I : Set MixedAlphabetIndex)) : DependsOn (moveVar g Z) (I : Set MixedAlphabetIndex) :=
  fun x y hxy => h (iffDependsOn.1 (hg.fderivIdentity.2 x y (iffDependsOn.2 hxy)))

theorem polynomialNeNum {Z : MixedSampleSpace → Γ} (h : Loc Z) (g : mixedRenamingGroup) :
    ∃ I : Finset MixedAlphabetIndex, DependsOn Z (I : Set MixedAlphabetIndex) ∧ Renaming g.1 I :=
  let ⟨J, hJImpl⟩ := h; let ⟨K, hK⟩ := g.2; ⟨J ∪ K, hJImpl.mono (by simp), hK.mono (by simp)⟩

theorem existsDependsOn {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset MixedAlphabetIndex, DependsOn Z (I : Set MixedAlphabetIndex) ∧ DependsOn Z' (I : Set MixedAlphabetIndex) :=
  let ⟨J, hJImpl⟩ := h; let ⟨K, hK⟩ := h'; ⟨J ∪ K, hJImpl.mono (by simp), hK.mono (by simp)⟩

theorem measurableSubmoduleSize (I : Finset MixedAlphabetIndex) : Measurable (submoduleSize I) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem submoduleSizeEqCard (I : Finset MixedAlphabetIndex) (x : SizeCarrier_2 I) :
    (productUniformMeasure.map (submoduleSize I)).real {x} = 1 / Fintype.card (SizeCarrier_2 I) := by
  rw [show productUniformMeasure.map (submoduleSize I) = Measure.pi fun n : I =>
    (PMF.uniformOfFintype (Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex)))).toMeasure from
      Measure.infinitePi_map_restrict _, measureReal_def, ← Set.univ_pi_singleton, Measure.pi_pi]
  simp [PMF.uniformOfFintype_apply, ENNReal.toReal_prod, Fintype.card_pi, Finset.prod_inv_distrib]

theorem unfoldCardCongrGt {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (p : Y → Prop) :
    ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun x => p (e x)) = ContinuousDifferentiableCondition.degreeOfEqMinpoly p := by
  classical simp [ContinuousDifferentiableCondition.degreeOfEqMinpoly, Fintype.card_congr e, Finset.card_equiv e (t := Finset.univ.filter p)]

theorem valueNonneg_6 (A : MixedSampleSpace → Prop) : 0 ≤ eventProbability A := measureReal_nonneg

theorem oneBound_8 (A : MixedSampleSpace → Prop) : eventProbability A ≤ 1 := measureReal_le_one

theorem propextSubmoduleEq {A B : MixedSampleSpace → Prop} (h : ∀ ω, A ω ↔ B ω) : eventProbability A = eventProbability B :=
  congrArg eventProbability (funext fun ω => propext (h ω))

theorem oneIdentity_10 {A : MixedSampleSpace → Prop} (h : ∀ ω, A ω) : eventProbability A = 1 := by simp [eventProbability, h]

theorem valueEqZero_26 {A : MixedSampleSpace → Prop} (h : ∀ ω, ¬ A ω) : eventProbability A = 0 := by simp [eventProbability, h]

end ExportDependsOnTheory

theorem dependsOnIffElimInr {Z : MixedSampleSpace → Γ} {I : Finset MixedAlphabetIndex} :
    DependsOn Z (I : Set MixedAlphabetIndex) ↔ SamplePartition.IsSupportedOn (Setoid.ker Z) I :=
  ⟨fun h _ _ e => h fun i hi => congrFun e ⟨i, hi⟩, fun h _ _ e => h (funext fun n => e n n.2)⟩

theorem Loc.rootSharpMordellConjecture {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Loc Z) (h' : IsDeterminedBy Z' Z) : Loc Z' :=
  let ⟨I, hI⟩ := h; ⟨I, ExportDependsOnTheory.dependsOnInProof_3 hI h'⟩

theorem Loc.comp {Z : MixedSampleSpace → Γ} (h : Loc Z) (f : Γ → Δ) : Loc (f ∘ Z) :=
  h.rootSharpMordellConjecture (ExportDependsOnTheory.dependsOnGt Z f)

theorem Loc.evalEqZero {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') : Loc (pairVariables Z Z') :=
  let ⟨I, hI⟩ := h; let ⟨I', hI'⟩ := h'; ⟨I ∪ I', ExportDependsOnTheory.dependsOnInProof hI hI'⟩

theorem Loc.productSubmodules {σ : Type} [Finite σ] {Γ : σ → Type} {Z : ∀ α, MixedSampleSpace → Γ α} (h : ∀ α, Loc (Z α)) :
    Loc fun ω α => Z α ω := by
  classical
  have := Fintype.ofFinite σ
  choose I hI using h
  exact ⟨Finset.univ.biUnion I, fun x y e => funext fun α => hI α fun i hi =>
    e i (Finset.mem_biUnion.2 ⟨α, Finset.mem_univ α, hi⟩)⟩

theorem Loc.finiteDimensionalFieldRange {Z : MixedSampleSpace → Γ} (h : Loc Z) : (Set.range Z).Finite :=
  let ⟨I, hI⟩ := h
  (Set.finite_range fun x : ExportDependsOnTheory.SizeCarrier_2 I => Z (extendByZero I x)).subset
    (Set.range_subset_iff.2 fun ω => ⟨submoduleSize I ω, ExportDependsOnTheory.submoduleSizeIdentity hI ω⟩)

theorem setoidEqElimInr (g : mixedRenamingGroup) (Z : MixedSampleSpace → Γ) : Setoid.ker (moveVar g Z) = SamplePartition.move g.1 (Setoid.ker Z) := rfl

theorem setoidIdentity (I : Finset MixedAlphabetIndex) : Setoid.ker (submoduleSize I) = coordinatePartition I := rfl

theorem setoidIff_2 {g : mixedRenamingGroup} {Z : MixedSampleSpace → Γ} : moveVar g Z = Z ↔ g ∈ adjoinLeSubmodule (Setoid.ker Z) :=
  ⟨fun h ω => Setoid.ker_def.2 <| Eq.symm <| by simpa [moveVar] using congrFun h (g.1 ω),
    fun h => funext fun ω => by simpa [moveVar] using (Setoid.ker_def.1 (h (g.1.symm ω))).symm⟩

theorem Loc.locInProof {Z : MixedSampleSpace → Γ} (h : Loc Z) (g : mixedRenamingGroup) : Loc (moveVar g Z) :=
  (ExportDependsOnTheory.polynomialNeNum h g).imp fun _ h => ExportDependsOnTheory.dependsOnInProof_5 h.2 h.1

theorem submoduleSizeUnivEq {A : MixedSampleSpace → Prop} {I : Finset MixedAlphabetIndex} (h : DependsOn A (I : Set MixedAlphabetIndex)) :
    eventProbability A = sizeInProof_3 I A := by
  classical rw [eventProbability, sizeInProof_3, ContinuousDifferentiableCondition.degreeOfEqMinpoly, show {ω | A ω} = submoduleSize I ⁻¹' ↑({x | A (extendByZero I x)} : Finset _)
    by ext ω; simp [ExportDependsOnTheory.submoduleSizeIdentity h ω],
    ← map_measureReal_apply (ExportDependsOnTheory.measurableSubmoduleSize I) (Set.toFinite _).measurableSet,
    ← sum_measureReal_singleton]
  simp only [ExportDependsOnTheory.submoduleSizeEqCard, Finset.sum_const, nsmul_eq_mul, mul_one_div]

theorem locIdentity_2 (g : mixedRenamingGroup) {A : MixedSampleSpace → Prop} (h : Loc A) : eventProbability (moveVar g A) = eventProbability A := by
  open ExportDependsOnTheory in
  obtain ⟨I, hAI, hg⟩ := polynomialNeNum h g
  let e : SizeCarrier_2 I → SizeCarrier_2 I := fun x => moveVar g (submoduleSize I) (extendByZero I x)
  have he : Function.Surjective e := fun y => ⟨submoduleSize I ((g : Equiv.Perm MixedSampleSpace) (extendByZero I y)), by
    change moveVar g (submoduleSize I) (extendByZero I (submoduleSize I _)) = y
    rw [submoduleSizeIdentity (dependsOnInProof_5 hg (dependsOnSubmoduleSize I))]; simp [moveVar, submoduleSizeEqX]⟩
  rw [submoduleSizeUnivEq (dependsOnInProof_5 hg hAI), submoduleSizeUnivEq hAI, sizeInProof_3, sizeInProof_3, ← unfoldCardCongrGt
    (.ofBijective e ⟨Finite.injective_iff_surjective.mpr he, he⟩) fun y => A (extendByZero I y)]
  exact congrArg _ (funext fun x => (submoduleSizeIdentity hAI _).symm)

namespace ExportDependsOnTheory

theorem measurableSetInProof_2 {A : MixedSampleSpace → Prop} (h : Loc A) : MeasurableSet {ω | A ω} := by
  obtain ⟨I, hI⟩ := h
  convert measurableSubmoduleSize I (Set.toFinite {x | A (extendByZero I x)}).measurableSet
  exact Set.ext fun ω => by simp [submoduleSizeIdentity hI ω]

theorem valuePos_22 {A : MixedSampleSpace → Prop} (h : Loc A) {ω : MixedSampleSpace} (hω : A ω) : 0 < eventProbability A := by
  obtain ⟨I, hI⟩ := h
  rw [submoduleSizeUnivEq hI, sizeInProof_3, ContinuousDifferentiableCondition.degreeOfEqMinpoly]
  refine div_pos ?_ (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨submoduleSize I ω⟩)
  exact_mod_cast Finset.card_pos.mpr ⟨submoduleSize I ω, by simp [submoduleSizeIdentity hI ω, hω]⟩

theorem sumIdentity_27 {Z : MixedSampleSpace → Γ} {A : MixedSampleSpace → Prop} (hZImpl : Loc Z) (hA : Loc A) {s : Finset Γ}
    (hs : ∀ ω, A ω → Z ω ∈ s) : ∑ c ∈ s, eventProbability (fun ω => Z ω = c ∧ A ω) = eventProbability A := by
  have hU : {ω | A ω} = ⋃ c ∈ s, {ω | Z ω = c ∧ A ω} := Set.ext fun ω => by simpa using hs ω
  simp only [eventProbability]
  rw [hU, measureReal_biUnion_finset _ fun c _ =>
    measurableSetInProof_2 (A := fun ω => Z ω = c ∧ A ω) ((hZImpl.evalEqZero hA).comp fun p => p.1 = c ∧ p.2)]
  exact fun c _ d _ hcd => Set.disjoint_left.mpr fun ω h h' => hcd (h.1.symm.trans h'.1)

open Classical in
theorem filterIdentity_3 {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) (P : Γ → Prop) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    eventProbability (fun ω => P (Z ω)) = ∑ c ∈ s.filter P, eventProbability fun ω => Z ω = c := by
  rw [← sumIdentity_27 hZImpl (A := fun ω => P (Z ω)) (hZImpl.comp P) (s := s.filter P)
    fun ω h => Finset.mem_filter.mpr ⟨hs ω, h⟩]
  refine Finset.sum_congr rfl fun c hc => propextSubmoduleEq fun ω => ?_
  exact ⟨And.left, fun h => ⟨h, h ▸ (Finset.mem_filter.mp hc).2⟩⟩

theorem separableEqEval {Z : MixedSampleSpace → Γ} (h : Loc Z) : ∃ s : Finset Γ, ∀ ω, Z ω ∈ s :=
  ⟨h.finiteDimensionalFieldRange.toFinset, fun ω => by simp⟩

theorem iccEqW {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    ∑ c ∈ s, eventProbability (fun ω => Z ω = c) = 1 := by
  simpa [oneIdentity_10] using
    sumIdentity_27 hZImpl (A := fun _ => True) (hZImpl.comp fun _ => True) fun ω _ => hs ω

theorem filterIdentityUnivGt [Fintype Γ] {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) (P : Γ → Prop) :
    eventProbability (fun ω => P (E ω)) = ContinuousDifferentiableCondition.degreeOfEqMinpoly P := by
  rw [filterIdentity_3 h.1 P fun _ => Finset.mem_univ _]
  simp only [h.2, Finset.sum_const, nsmul_eq_mul, ContinuousDifferentiableCondition.degreeOfEqMinpoly, mul_one_div]

theorem mulIdentity_115 {A A' : MixedSampleSpace → Prop} {I I' : Finset MixedAlphabetIndex}
    (h : DependsOn A (I : Set MixedAlphabetIndex)) (h' : DependsOn A' (I' : Set MixedAlphabetIndex)) (hd : Disjoint I I') :
    eventProbability (fun ω => A ω ∧ A' ω) = eventProbability A * eventProbability A' := by
  have hind : ProbabilityTheory.IndepFun (submoduleSize I) (submoduleSize I') productUniformMeasure := by
    have : ProbabilityTheory.iIndepFun (fun n (ω : MixedSampleSpace) => id (ω n)) productUniformMeasure := by
      unfold productUniformMeasure; exact ProbabilityTheory.iIndepFun_infinitePi fun _ => measurable_id
    exact this.indepFun_finset I I' hd fun n => measurable_pi_apply n
  have hpre {B : MixedSampleSpace → Prop} {J : Finset MixedAlphabetIndex} (hB : DependsOn B (J : Set MixedAlphabetIndex)) :
      {ω | B ω} = submoduleSize J ⁻¹' {x | B (extendByZero J x)} := by
    ext ω; simp [submoduleSizeIdentity hB ω]
  simp only [eventProbability, Measure.real, Set.ofPred_and, hpre h, hpre h']
  rw [hind.measure_inter_preimage_eq_mul _ _ (Set.toFinite _).measurableSet
    (Set.toFinite _).measurableSet, ENNReal.toReal_mul]

end ExportDependsOnTheory

end ArithmeticProofFramework.ResidueGeometry
