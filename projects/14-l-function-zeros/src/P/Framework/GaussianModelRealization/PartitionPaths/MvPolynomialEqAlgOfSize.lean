module

public import P.Framework.GaussianModelRealization.PartitionPaths.Renaming

import P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

open MeasureTheory

open scoped BigOperators

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry

variable {Γ Δ Θ : Type}

namespace ExportDependsOnTheory

theorem setoidIff {J : Finset MixedAlphabetIndex} {E : MixedSampleSpace → Γ} :
    (FamElimInrDepNilData.cardLeMul J).Is E ↔ Setoid.ker E = coordinatePartition J := Iff.rfl

theorem dependsOnInProof_2 {J : Finset MixedAlphabetIndex} {E : MixedSampleSpace → Γ} (h : (FamElimInrDepNilData.cardLeMul J).Is E) : DependsOn E
    (J : Set MixedAlphabetIndex) := by
  intro x y hxy
  have hkerImpl : (coordinatePartition J) x y := funext fun n : J => hxy n n.2
  rwa [← setoidIff.mp h] at hkerImpl

theorem injInjective [Fintype Γ] {J : Finset MixedAlphabetIndex} {E : MixedSampleSpace → Γ} (h : (FamElimInrDepNilData.cardLeMul J).Is E)
    (card : Fintype.card (SizeCarrier_2 J) = Fintype.card Γ) : IsUniformLocal E := by
  let f : SizeCarrier_2 J → Γ := fun x => E (extendByZero J x)
  have hf : Function.Injective f := fun x y hxy => by
    have adicAbvInProof : submoduleSize J (extendByZero J x) = submoduleSize J (extendByZero J y) := (setoidIff.mp h ▸ hxy : coordinatePartition J _ _)
    rwa [submoduleSizeEqX, submoduleSizeEqX] at adicAbvInProof
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, card⟩)
  have hEqImpl : E = fun ω => e (submoduleSize J ω) := funext fun ω => (submoduleSizeIdentity (dependsOnInProof_2 h) ω).symm
  exact hEqImpl ▸ submoduleIndep (submoduleSize_4 J) e

theorem cardEqQ {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : Fintype.card (SizeCarrier_2 {coordIndex q l}) = q := by
  simp; exact Nat.sub_add_cancel hq

theorem disjointEqQ (I : Finset MixedAlphabetIndex) {q : ℕ} (hq : 0 < q) :
    ∃ J : Finset MixedAlphabetIndex, Disjoint I J ∧ Fintype.card (SizeCarrier_2 J) = q := by
  rcases Nat.lt_or_ge q 2 with h | h
  · exact ⟨∅, Finset.disjoint_empty_right I, by simp; omega⟩
  · exact ⟨{coordIndex q ((I.image Prod.snd).sup id + 1)}, Finset.disjoint_singleton_right.mpr fun hmem =>
      Nat.not_succ_le_self _ (Finset.le_sup (f := id) (Finset.mem_image_of_mem Prod.snd hmem)),
      cardEqQ h _⟩

end ExportDependsOnTheory

theorem finsuppIdentity (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset MixedAlphabetIndex) :
    ∃ (E : MixedSampleSpace → Γ) (J : Finset MixedAlphabetIndex), Disjoint I J ∧ IsUniformLocal E ∧ (FamElimInrDepNilData.cardLeMul J).Is E := by
  obtain ⟨J, hIJ, hcard⟩ := ExportDependsOnTheory.disjointEqQ I (Fintype.card_pos (α := Γ))
  let e : ExportDependsOnTheory.SizeCarrier_2 J ≃ Γ := Fintype.equivOfCardEq hcard
  have his : (FamElimInrDepNilData.cardLeMul J).Is fun ω => e (submoduleSize J ω) :=
    ExportDependsOnTheory.setoidIff.mpr (by ext x y; exact e.injective.eq_iff)
  exact ⟨_, J, hIJ, ExportDependsOnTheory.injInjective his hcard, his⟩

theorem isRatLeSqrt (Γ : Type) [Fintype Γ] [Nonempty Γ] {Z : MixedSampleSpace → Δ} (h : Loc Z) :
    ∃ E : MixedSampleSpace → Γ, IsUniformLocal E ∧ Indep E Z := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨E, J, hIJ, hunif, his⟩ := finsuppIdentity Γ I
  exact ⟨E, hunif, indepInProof (ExportDependsOnTheory.dependsOnInProof_2 his) hI hIJ.symm⟩

namespace ExportDependsOnTheory

theorem mulIdentity_570 {X : Type} [Fintype X]
    (p q : X → Prop) [Fintype {x // p x}] [Nonempty {x // p x}] :
    ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun x : {x // p x} => q x) * ContinuousDifferentiableCondition.degreeOfEqMinpoly p = ContinuousDifferentiableCondition.degreeOfEqMinpoly fun x => q x ∧ p x := by
  classical
  have hpos := (Fintype.card_pos (α := { x // p x })).ne'
  unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype,
    Fintype.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter p q).trans
      (Equiv.subtypeEquivRight fun _ => and_comm))]
  field_simp

private theorem sizeCarrierIdentity_2 {Z : MixedSampleSpace → Δ} {I : Finset MixedAlphabetIndex} (h : DependsOn Z (I : Set MixedAlphabetIndex))
    (P : Δ → Prop) :
    eventProbability (fun ω => P (Z ω)) = ContinuousDifferentiableCondition.degreeOfEqMinpoly fun x : SizeCarrier_2 I => P (Z (extendByZero I x)) := by
  rw [submoduleSizeUnivEq fun ω ω' hh => congrArg P (h hh)]; unfold sizeInProof_3; congr 1

private theorem iffSetoidKer {p : MixedAlphabetIndex → Prop} {ω ω' : MixedSampleSpace} :
    Setoid.ker (fun (ω : MixedSampleSpace) (n : {n // p n}) => ω n) ω ω' ↔ ∀ n, p n → ω n = ω' n :=
  Setoid.ker_def.trans (funext_iff.trans ⟨fun h n hn => h ⟨n, hn⟩, fun h n => h n n.2⟩)

theorem disjointIdentity {Z' : MixedSampleSpace → Δ} {E : MixedSampleSpace → Θ} (h' : Loc Z') (hE : Loc E) (I : Finset MixedAlphabetIndex) :
    ∃ (φ : Set.range E → MixedSampleSpace → Δ) (J : Finset MixedAlphabetIndex), Disjoint I J ∧
        (∀ e, DependsOn (φ e) (J : Set MixedAlphabetIndex)) ∧
      ∀ e z, eventProbability (fun ω => φ e ω = z) * eventProbability (fun ω => E ω = e) = eventProbability fun ω => Z' ω = z ∧ E ω = e := by
  classical
  have : Fintype (Set.range E) := (Loc.finiteDimensionalFieldRange hE).fintype
  obtain ⟨K, hK⟩ := Loc.evalEqZero h' hE
  have hBoundedDegreeMemUniv : DependsOn E (K : Set MixedAlphabetIndex) := fun _ _ h => congrArg Prod.snd (hK h)
  have _ : ∀ e : Set.range E, Nonempty {x : SizeCarrier_2 K // E (extendByZero K x) = e} :=
    fun ⟨_, ω, he⟩ => ⟨⟨submoduleSize K ω, (submoduleSizeIdentity hBoundedDegreeMemUniv ω).trans he⟩⟩
  obtain ⟨T, J, hIJ, hT, hIdealIdentity⟩ := finsuppIdentity
    ((e : Set.range E) → {x : SizeCarrier_2 K // E (extendByZero K x) = e}) I
  refine ⟨fun e ω => Z' (extendByZero K (T ω e).1), J, hIJ, fun e ω ω' h => congrArg
    (fun t => Z' (extendByZero K (t e).1)) (dependsOnInProof_2 hIdealIdentity h), fun e z => ?_⟩
  rw [filterIdentityUnivGt (((iffCardSubmoduleIndep (E := fun α ω => T ω α)).1 hT).1 e)
      (fun x => Z' (extendByZero K x.1) = z),
    sizeCarrierIdentity_2 hBoundedDegreeMemUniv (· = e.1), sizeCarrierIdentity_2 (Z := pairVariables Z' E) hK (fun c => c.1 = z ∧ c.2 = e.1)]
  convert mulIdentity_570 (fun x => E (extendByZero K x) = e.1) (fun x => Z' (extendByZero K x) = z) using 2

end ExportDependsOnTheory

theorem ConditionallyIndependent.algebraicNumbersEqConj {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {E : MixedSampleSpace → Θ} (h : ConditionallyIndependent Z Z' E)
    (hE : IsDeterminedBy E Z)
    {I : Finset MixedAlphabetIndex} (hI : DependsOn Z (I : Set MixedAlphabetIndex)) : ∃ (g : mixedRenamingGroup) (I₁ : Finset MixedAlphabetIndex),
        Disjoint I I₁ ∧
      moveVar g Z = Z ∧ IsDeterminedBy (moveVar g Z') (pairVariables E (submoduleSize I₁)) := by
  obtain ⟨hZImpl, hZ', hEImpl, hcondImpl⟩ := h
  obtain ⟨φ, J, hIJ, hPhaseIdentity, hφ⟩ := ExportDependsOnTheory.disjointIdentity hZ' hEImpl I
  let Y : MixedSampleSpace → Δ := fun ω => φ ⟨E ω, ω, rfl⟩ ω
  have hY : IsDeterminedBy Y (pairVariables E (submoduleSize J)) := fun ω ω' h => by
    have he : (⟨E ω, ω, rfl⟩ : Set.range E) = ⟨E ω', ω', rfl⟩ := Subtype.ext (congrArg Prod.fst h)
    exact (congrArg (φ · ω) he).trans (hPhaseIdentity _ fun n hn => congrFun (congrArg Prod.snd h) ⟨n, hn⟩)
  suffices hPowEqMatrix : SameLaw (pairVariables Z Z') (pairVariables Z Y) by
    obtain ⟨g, hg, hg'⟩ := ExportDependsOnTheory.residualByPowEqDecayLog (Loc.evalEqZero hZImpl hZ')
      (Loc.evalEqZero hZImpl (Loc.rootSharpMordellConjecture (Loc.evalEqZero hEImpl (ExportDependsOnTheory.locSubmoduleSize J)) hY)) hPowEqMatrix
    exact ⟨g, J, hIJ, hg, hg' ▸ hY⟩
  rintro ⟨a, z⟩
  obtain ⟨dimInProof_29, rfl⟩ | ha := em (∃ ω, Z ω = a)
  swap
  · rw [ExportDependsOnTheory.valueEqZero_26 fun ω h => ha ⟨ω, congrArg Prod.fst h⟩,
      ExportDependsOnTheory.valueEqZero_26 fun ω h => ha ⟨ω, congrArg Prod.fst h⟩]
  set e : Set.range E := ⟨E dimInProof_29, dimInProof_29, rfl⟩
  have hDifferentiableOnIdentity : ∀ ω, Z ω = Z dimInProof_29 → Y ω = φ e ω :=
    fun ω h => congrArg (φ · ω) (Subtype.ext (hE ω dimInProof_29 h) : (⟨E ω, ω, rfl⟩ : Set.range E) = e)
  have hleft : (eventProbability fun ω => pairVariables Z Z' ω = (Z dimInProof_29, z)) =
      eventProbability fun ω => Z ω = Z dimInProof_29 ∧ Z' ω = z ∧ E ω = E dimInProof_29 := ExportDependsOnTheory.propextSubmoduleEq fun ω =>
    ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h, hE ω dimInProof_29 (congrArg Prod.fst h)⟩,
      fun h => Prod.ext h.1 h.2.1⟩
  have hright : (eventProbability fun ω => pairVariables Z Y ω = (Z dimInProof_29, z)) =
      (eventProbability fun ω => Z ω = Z dimInProof_29) * eventProbability fun ω => φ e ω = z := by
    rw [← ExportDependsOnTheory.mulIdentity_115 (A := fun ω => Z ω = Z dimInProof_29)
      (fun ω ω' h => congrArg (· = Z dimInProof_29) (hI h)) (fun ω ω' h => congrArg (· = z) (hPhaseIdentity _ h)) hIJ]
    exact ExportDependsOnTheory.propextSubmoduleEq fun ω => ⟨fun h => ⟨congrArg Prod.fst h,
      (hDifferentiableOnIdentity ω (congrArg Prod.fst h)).symm.trans (congrArg Prod.snd h)⟩,
        fun h => Prod.ext h.1 ((hDifferentiableOnIdentity ω h.1).trans h.2)⟩
  have hZE : (eventProbability fun ω => Z ω = Z dimInProof_29) = eventProbability fun ω => Z ω = Z dimInProof_29 ∧ E ω = E dimInProof_29 :=
    ExportDependsOnTheory.propextSubmoduleEq fun ω => ⟨fun h => ⟨h, hE ω dimInProof_29 h⟩, And.left⟩
  rw [hleft, hright, hZE]
  refine mul_right_cancel₀ (?_ : 0 < eventProbability fun ω => E ω = E dimInProof_29).ne' ?_
  · exact ExportDependsOnTheory.valuePos_22 (Loc.comp hEImpl (· = E dimInProof_29)) rfl
  rw [hcondImpl, ← hφ e z, mul_assoc]

namespace ExportDependsOnTheory

theorem moveLoc {B : FamElimInrDepNilData} {Z : MixedSampleSpace → Γ} (h : B.Is Z) (g : mixedRenamingGroup) : (B.move g).Is (moveVar g Z) :=
  (setoidEqElimInr g Z).trans (congrArg _ h)

theorem moveLoc_2 {B : FamElimInrDepNilData} {Z : MixedSampleSpace → Γ} (h : B.SetoidKerCondition Z) (g : mixedRenamingGroup) : (B.move g).SetoidKerCondition (moveVar g Z) :=
  ((SamplePartition.moveIff g.1).2 h).trans_eq (setoidEqElimInr g Z).symm

theorem moveLoc_3 {B : FamElimInrDepNilData} {Z : MixedSampleSpace → Γ} (h : B.LocSetoidCondition Z) (g : mixedRenamingGroup) :
    (B.move g).LocSetoidCondition (moveVar g Z) :=
  ⟨Loc.locInProof h.1 g, ((SamplePartition.moveIff g.1).2 h.2).trans_eq (setoidEqElimInr g Z).symm⟩

theorem moveIdentity_10 (B : FamElimInrDepNilData) : B.move B.g⁻¹ = FamElimInrDepNilData.cardLeMul B.I :=
  congrArg (fun g => (⟨g, B.I⟩ : FamElimInrDepNilData)) (inv_mul_cancel B.g)

theorem elimConditionDisjointRight {I J : Finset MixedAlphabetIndex} (hd : Disjoint I J) {Z : MixedSampleSpace → Γ}
    (h : DependsOn Z (J : Set MixedAlphabetIndex)) :
    (FamElimInrDepNilData.cardLeMul I).LocSetoidCondition Z :=
  ⟨⟨J, h⟩, fun {_ _} h' => Setoid.ker_def.2 (h fun n hn =>
    iffSetoidKer.1 h' n (Finset.disjoint_right.1 hd hn))⟩

theorem valuationBoundIdentity_29 {I J : Finset MixedAlphabetIndex} (hd : Disjoint I J) : outsidePartition I = coordinatePartition J ⊓ outsidePartition (I ∪ J) := by
  ext ω ω'
  unfold outsidePartition coordinatePartition
  rw [Setoid.inf_iff_and, iffSetoidKer, iffSetoidKer, iffSetoidKer]
  refine ⟨fun h => ⟨fun n hn => h n (Finset.disjoint_right.1 hd hn),
    fun n hn => h n fun hI => hn (Finset.mem_union_left J hI)⟩, fun ⟨hJImpl, hIJ'⟩ n hn => ?_⟩
  exact if realInProof_56 : n ∈ J then hJImpl n realInProof_56 else hIJ' n (Finset.notMem_union.2 ⟨hn, realInProof_56⟩)

private theorem ltOfLtOfLeTwoPos_2 {Γ : Type} (Z : MixedSampleSpace → Γ) : Nonempty Γ :=
  ⟨Z fun n => ⟨0, lt_of_lt_of_le two_pos (CoordinateAlphabet.two_le n)⟩⟩

private theorem imageIdentity_2 {g : Equiv.Perm MixedSampleSpace} {K : Finset MixedAlphabetIndex} (hg : Renaming g K) :
    SamplePartition.move g (outsidePartition K) = outsidePartition K := by
  have e ω : outsidePartition K ω (g.symm ω) := by simpa using hg.1 (g.symm ω)
  exact Setoid.ext fun ω ω' => ⟨fun h => ((e ω).trans h).trans ((outsidePartition K).symm' (e ω')),
    fun h => ((outsidePartition K).symm' (e ω)).trans (h.trans (e ω'))⟩

private theorem locInProof_61 {B : FamElimInrDepNilData} {Z : MixedSampleSpace → Γ} (h : B.Is Z) : (FamElimInrDepNilData.cardLeMul B.I).Is
    (moveVar B.g⁻¹ Z) := by
  simpa [moveIdentity_10] using moveLoc h B.g⁻¹

theorem locEqMove [Fintype Γ] {I J : Finset MixedAlphabetIndex} (hd : Disjoint I J) {X Y : MixedSampleSpace → Γ}
    (hX : (FamElimInrDepNilData.cardLeMul I).Is X) (hY : (FamElimInrDepNilData.cardLeMul J).Is Y) (eqvInProof_51 : IsUniformLocal X) (setoidInProof_20 : IsUniformLocal Y) :
    ∃ g : mixedRenamingGroup, moveVar g Y = X ∧ (outsidePartition J).move g.1 = outsidePartition I := by
  obtain ⟨dX, detLaw⟩ := And.intro (dependsOnInProof_2 hX) (dependsOnInProof_2 hY)
  obtain ⟨g, hg, e⟩ := conj (dependsOnInProof detLaw dX)
    ((dependsOnInProof dX detLaw).mono (Finset.coe_subset.2 (Finset.union_comm I J).le))
    (extIffHE (indepInProof detLaw dX hd.symm) (indepInProof dX detLaw hd)
      (bothInProof setoidInProof_20 eqvInProof_51) (bothInProof eqvInProof_51 setoidInProof_20))
  have eXImpl : moveVar g X = Y := funext fun ω => congrArg Prod.snd (congrFun e ω)
  refine ⟨g, funext fun ω => congrArg Prod.fst (congrFun e ω), ?_⟩
  rw [valuationBoundIdentity_29 hd.symm, show ∀ A B : SamplePartition MixedAlphabetIndex, SamplePartition.move (↑g) (A ⊓ B) =
    SamplePartition.move ↑g A ⊓ SamplePartition.move ↑g B from fun _ _ => Setoid.ext fun _ _ => Iff.rfl,
    ← setoidIff.1 hX, ← setoidEqElimInr, eXImpl, setoidIff.1 hY, imageIdentity_2 hg, Finset.union_comm J I,
    ← valuationBoundIdentity_29 hd]

theorem locEqMove_2 [Fintype Γ] {B B' : FamElimInrDepNilData} {X Y : MixedSampleSpace → Γ} (hX : B.Is X)
    (hY : B'.Is Y) (eqvInProof_51 : IsUniformLocal X)
    (setoidInProof_20 : IsUniformLocal Y) : ∃ g : mixedRenamingGroup, moveVar g Y = X ∧ (B'.move g).evalEqFderiv = B.evalEqFderiv := by
  have := ExportDependsOnTheory.ltOfLtOfLeTwoPos_2 X
  obtain ⟨E, K, hK, subInProof_14, hE⟩ := finsuppIdentity Γ (B.I ∪ B'.I)
  obtain ⟨g₁, e₁, c₁⟩ := locEqMove (Finset.disjoint_union_left.1 hK).2.symm
    hE (locInProof_61 hY) subInProof_14 (IsUniformLocal.locInProof setoidInProof_20 B'.g⁻¹)
  obtain ⟨g₂, e₂, c₂⟩ := locEqMove (Finset.disjoint_union_left.1 hK).1
    (locInProof_61 hX) hE (IsUniformLocal.locInProof eqvInProof_51 B.g⁻¹) subInProof_14
  refine ⟨B.g * g₂ * g₁ * B'.g⁻¹, ?_, ?_⟩
  · simp only [locIdentity_4, e₁, e₂, zIdentity_4]
  · change SamplePartition.move (↑(B.g * g₂ * g₁ * B'.g⁻¹ * B'.g)) (outsidePartition B'.I) = SamplePartition.move (↑B.g) (outsidePartition B.I)
    rw [inv_mul_cancel_right, ← c₂, ← c₁]; rfl

theorem valuationBoundIdentity_3 (I J : Finset MixedAlphabetIndex) : coordinatePartition (I ∪ J) = coordinatePartition I ⊓ coordinatePartition J := by
  ext ω ω'
  unfold coordinatePartition
  simp only [Setoid.inf_iff_and, Setoid.ker_def, funext_iff, Subtype.forall, Finset.mem_union,
    or_imp, forall_and]

end ExportDependsOnTheory

theorem Indep.rangeIdentity {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ}
    (h : Indep Z Z') : ∃ B : FamElimInrDepNilData, B.SetoidKerCondition Z ∧ B.LocSetoidCondition Z' := by
  obtain ⟨hZImpl, hZ', -⟩ := id h
  obtain ⟨g₁, I₁, -, h₁⟩ := ExportDependsOnTheory.existsDisjointDependsOn hZImpl ∅
  obtain ⟨g₂, I₂, hI, h₂⟩ := ExportDependsOnTheory.existsDisjointDependsOn hZ' I₁
  have hi := indepInProof h₁ h₂ hI
  obtain ⟨g, e₁, e₂⟩ := ExportDependsOnTheory.residualByPowEqDecayLog (Loc.evalEqZero hi.1 hi.2.1) (Loc.evalEqZero hZImpl hZ')
    (ExportDependsOnTheory.extIffHE hi h (ExportDependsOnTheory.locInProof_6 hZImpl g₁)
      (ExportDependsOnTheory.locInProof_6 hZ' g₂))
  have hdiscInProof_2 : (FamElimInrDepNilData.cardLeMul I₁).SetoidKerCondition (ResidueGeometry.moveVar g₁ Z) := fun _ _ hω => h₁ fun i hi =>
      congrFun hω ⟨i, hi⟩
  exact ⟨FamElimInrDepNilData.move g (FamElimInrDepNilData.cardLeMul I₁), e₁ ▸ ExportDependsOnTheory.moveLoc_2 hdiscInProof_2 g,
    e₂ ▸ ExportDependsOnTheory.moveLoc_3 (ExportDependsOnTheory.elimConditionDisjointRight hI h₂) g⟩

theorem IsUniformLocal.rangeIdentity [Fintype Γ] {E : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hE : IsUniformLocal E) (h : Indep E Z) :
    ∃ B : FamElimInrDepNilData, B.Is E ∧ B.LocSetoidCondition Z := by
  obtain ⟨hLENeZero, ⟨I, hI⟩, -⟩ := id h
  have := ExportDependsOnTheory.ltOfLtOfLeTwoPos_2 E
  obtain ⟨E₀, J, hIJ, distInProof_12, hJImpl⟩ := finsuppIdentity Γ I
  have submoduleExpIdentity_5 := ExportDependsOnTheory.dependsOnInProof_2 hJImpl
  obtain ⟨g, e₁, e₂⟩ := ExportDependsOnTheory.residualByPowEqDecayLog (Loc.evalEqZero ⟨J, submoduleExpIdentity_5⟩ ⟨I, hI⟩) (Loc.evalEqZero hLENeZero ⟨I, hI⟩)
    (ExportDependsOnTheory.extIffHE (indepInProof submoduleExpIdentity_5 hI hIJ.symm) h
      (ExportDependsOnTheory.bothInProof distInProof_12 hE) fun _ => rfl)
  exact ⟨FamElimInrDepNilData.move g (FamElimInrDepNilData.cardLeMul J), e₁ ▸ ExportDependsOnTheory.moveLoc hJImpl g,
    e₂ ▸ ExportDependsOnTheory.moveLoc_3 (ExportDependsOnTheory.elimConditionDisjointRight hIJ.symm hI) g⟩

theorem FamElimInrDepNilData.fEqCoeff [Fintype Γ] [Fintype Δ] {B : FamElimInrDepNilData} {E : MixedSampleSpace → Γ} {E' : MixedSampleSpace → Δ}
    (h : B.Is (pairVariables E E'))
    (hu : IsUniformLocal (pairVariables E E')) : ∃ B₁ B₂, B.ArithmeticCondition B₁ B₂ ∧ B₁.Is E ∧ B₂.Is E' := by
  obtain ⟨_, _⟩ : Nonempty Γ ∧ Nonempty Δ :=
      ⟨ExportDependsOnTheory.ltOfLtOfLeTwoPos_2 E, ExportDependsOnTheory.ltOfLtOfLeTwoPos_2 E'⟩
  obtain ⟨E₁, J₁, -, u₁, h₁⟩ := finsuppIdentity Γ ∅
  obtain ⟨E₂, J₂, hJImpl, lamSubmodule, h₂⟩ := finsuppIdentity Δ J₁
  have h₁₂ : (FamElimInrDepNilData.cardLeMul (J₁ ∪ J₂)).Is (pairVariables E₁ E₂) := by
    rw [ExportDependsOnTheory.setoidIff, ExportDependsOnTheory.valuationBoundIdentity_3,
      ← ExportDependsOnTheory.setoidIff.1 h₁, ← ExportDependsOnTheory.setoidIff.1 h₂]
    exact Setoid.ext fun _ _ => Prod.ext_iff
  have u₁₂ := indepIff.2 ⟨u₁, lamSubmodule, indepInProof
    (ExportDependsOnTheory.dependsOnInProof_2 h₁) (ExportDependsOnTheory.dependsOnInProof_2 h₂) hJImpl⟩
  obtain ⟨g, e, c⟩ := ExportDependsOnTheory.locEqMove_2 h h₁₂ hu u₁₂
  have e₁ : moveVar g E₁ = E := funext fun ω => congrArg Prod.fst (congrFun e ω)
  have e₂ : moveVar g E₂ = E' := funext fun ω => congrArg Prod.snd (congrFun e ω)
  exact ⟨_, _, ⟨g * 1, J₁, J₂, hJImpl, rfl, rfl, rfl, rfl,
    h ▸ e ▸ ExportDependsOnTheory.moveLoc h₁₂ g, c.symm⟩,
    e₁ ▸ ExportDependsOnTheory.moveLoc h₁ g, e₂ ▸ ExportDependsOnTheory.moveLoc h₂ g⟩

theorem FamElimInrDepNilData.Is.detLog {B : FamElimInrDepNilData} {Z : MixedSampleSpace → Γ} (h : B.Is Z) : Loc Z := by
  rw [← ExportDependsOnTheory.zIdentity_4 B.g Z]
  exact Loc.locInProof ⟨B.I, ExportDependsOnTheory.dependsOnInProof_2 (ExportDependsOnTheory.locInProof_61 h)⟩ B.g

private theorem sizeEqQ {q : ℕ} (hq : 2 ≤ q) (k : ℕ) : CoordinateAlphabet.size (coordIndex q k) = q :=
  show q - 2 + 2 = q by omega

theorem coordInProof {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : (FamElimInrDepNilData.cardLeMul {coordIndex q l}).Is (coordVar q l) := by
  refine ExportDependsOnTheory.setoidIff.2 (Setoid.ext fun ω ω' => ?_)
  unfold coordinatePartition
  simp [coordVar, Setoid.ker_def, funext_iff, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt ((Fin.isLt _).trans_eq (sizeEqQ hq _)), Fin.val_inj]

private theorem univGtCoord {q : ℕ} (hq : 2 ≤ q) {σ : Type} [Fintype σ] (i : σ ↪ ℕ) :
    (FamElimInrDepNilData.cardLeMul (Finset.univ.image fun α => coordIndex q (i α))).Is fun ω α => coordVar q (i α) ω := by
  refine ExportDependsOnTheory.setoidIff.2 (Setoid.ext fun ω ω' => ?_)
  unfold coordinatePartition
  simp [coordVar, Setoid.ker_def, funext_iff, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt ((Fin.isLt _).trans_eq (sizeEqQ hq _)), Fin.val_inj]

theorem coordGt {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    IsUniformLocal fun ω α => coordVar q (i α) ω := by
  refine ExportDependsOnTheory.injInjective (univGtCoord hq i) ?_
  simp only [Fintype.card_pi, ZMod.card, Fintype.card_fin]
  rw [Finset.prod_coe_sort _ CoordinateAlphabet.size,
    Finset.prod_image (g := fun α => coordIndex q (i α)) fun _ _ _ _ h => i.injective (Prod.mk.inj h).2]
  simp [sizeEqQ hq]

theorem FamElimInrDepNilData.mvPolynomialEqAlgOfSize {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {σ : Type} [Fintype σ] [DecidableEq σ] {B : FamElimInrDepNilData}
    {E : σ → MixedSampleSpace → ZMod q} (hB : B.Is fun ω α => E α ω) (hE : IsUniformLocal fun ω α => E α ω) (i : σ ↪ ℕ) :
    ∃ g : mixedRenamingGroup, (∀ α, moveVar g (coordVar q (i α)) = E α) ∧
      (FamElimInrDepNilData.mk g (Finset.univ.image fun α => coordIndex q (i α))).evalEqFderiv = B.evalEqFderiv := by
  obtain ⟨g, hg, hcov⟩ := ExportDependsOnTheory.locEqMove_2 hB (univGtCoord hq i) hE
      (coordGt hq i)
  exact ⟨g, fun α => funext fun ω => congrFun (congrFun hg ω) α, by
      simpa [FamElimInrDepNilData.move, FamElimInrDepNilData.cardLeMul] using hcov⟩

end ArithmeticProofFramework.ResidueGeometry
