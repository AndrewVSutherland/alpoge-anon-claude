module

public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.ArakelovDegree
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubmoduleSystemSInf
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubTopSumPermData
import P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem subMembership_2 (A : ArithmeticGaussianGeometry) : (⊤ : A.M.Sub Unit) ∈ A.stepSubspaces := A.toGaussianGeometry.subMembership_2
theorem subMembership_3 (A : ArithmeticGaussianGeometry) : (⊥ : A.M.Sub Unit) ∈ A.stepSubspaces := A.toGaussianGeometry.subMembership_3
theorem submoduleSystemGen {U : A.M.Sub Unit} (h : U ∈ A.stepSubspaces) : A.IsStepGenerated U := .gen h
theorem subInProof_21 : A.IsStepGenerated (⊥ : A.M.Sub ι) := .bot ι
theorem subInProof_24 : A.IsStepGenerated (⊤ : A.M.Sub ι) := .top ι
theorem submoduleSystemInf {S S' : A.M.Sub ι} (h : A.IsStepGenerated S) (h' : A.IsStepGenerated S') : A.IsStepGenerated (S ⊓ S') := h.inf h'
theorem submoduleSystemSup {S S' : A.M.Sub ι} (h : A.IsStepGenerated S) (h' : A.IsStepGenerated S') : A.IsStepGenerated (S ⊔ S') := h.sup h'
theorem subInProof_16 (t : Matrix κ ι ℚ) {S : A.M.Sub ι} (h : A.IsStepGenerated S) : A.IsStepGenerated (S.map t : A.M.Sub κ) :=
  h.map t
theorem comapSubmoduleSub (t : Matrix κ ι ℚ) {S : A.M.Sub κ} (h : A.IsStepGenerated S) :
    A.IsStepGenerated (S.comap t : A.M.Sub ι) :=
  h.comap t
theorem subSubmoduleSystem (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.IsStepGenerated S) : A.IsStepGenerated (restrictedKernel t S) :=
  h.inf (.comap _ (.bot _))
theorem submoduleSystemDirectSumSubmodules {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : A.IsStepGenerated S) (h' : A.IsStepGenerated S') :
    A.IsStepGenerated (directSumSubspace S S') :=
  h.directSumSubmodules h'
theorem submoduleSystemSub_3 {J : Type} [Fintype J] {S : J → A.M.Sub ι} (h : ∀ j, A.IsStepGenerated (S j)) :
    A.IsStepGenerated (SubmoduleSystem.Sub.pi S : A.M.Sub (ι × J)) := .productSubmodules h
theorem submoduleSystemSub {J : Type} [Finite J] {S : J → A.M.Sub ι} (h : ∀ j, A.IsStepGenerated (S j)) :
    A.IsStepGenerated (⨅ j, S j) := by
  have := Fintype.ofFinite J; exact Finset.inf_univ_eq_iInf S ▸ .infGtPow _ fun j _ => h j
theorem submoduleSystem {U : ι → A.M.Sub Unit} (h : ∀ j, A.IsStepGenerated (U j)) : A.IsStepGenerated (BinaryForms.piSubspace U) :=
  submoduleSystemSub fun j => (h j).comap _
theorem actApp (g : renamingGroup MixedAlphabetIndex) {S : A.M.Sub ι} (h : A.IsStepGenerated S) : A.IsStepGenerated ((A.act.hom g).app ι S) :=
  h.arithmeticActionImpl g
theorem closedSub {P : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop}
    (step : ∀ U ∈ A.stepSubspaces, P Unit U)
    (hsum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ),
      A.IsStepGenerated S → A.IsStepGenerated S' →
      P ι S → P κ S' → P (ι ⊕ κ) (directSumSubspace S S'))
    (permInProof_11 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι),
      A.IsStepGenerated S → P ι S → P κ (reindexSubspace e S))
    (himgImpl : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι), A.IsStepGenerated S →
      Function.Injective g.mulVec → P ι S → P κ (rationalImage g S))
    (hCutEqMin : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)), A.IsStepGenerated S → P (ι ⊕ κ) S →
      P κ (flat S) ∧ P ι (firstProjection S))
    {S : A.M.Sub ι} (h : A.IsStepGenerated S) : P ι S := by
  have hQ : SubTopSumPermData fun ι [Fintype ι] S => A.IsStepGenerated S ∧ P ι S :=
    ⟨⟨subInProof_24, step _ A.toGaussianGeometry.subMembership_2⟩,
      fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a.directSumSubmodules b, hsum _ _ a b p q⟩,
      fun e _ ⟨a, p⟩ => ⟨a.map _, permInProof_11 e _ a p⟩, fun g _ hg ⟨a, p⟩ => ⟨a.map _, himgImpl g _ a hg p⟩,
      fun ⟨a, p⟩ => ⟨a.comap _, (hCutEqMin _ a p).1⟩, fun ⟨a, p⟩ => ⟨a.map _, (hCutEqMin _ a p).2⟩⟩
  exact (hQ.genBot (fun U hU => ⟨.gen hU, step U hU⟩) h).2
variable {y z : A.M.F}
theorem IsFiniteStepGenerated.totalDegreeEqC {s : Set (A.M.Sub Unit)} (fin : s.Finite) (hs : ∀ S ∈ s, A.IsStepGenerated S)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ y.step a ∈ s) : A.IsFiniteStepGenerated y :=
      ⟨((fin.insert ⊥).insert ⊤).subset (Set.range_subset_iff.2 fun a => by
  rcases h a with e | e | e <;> simp [e]),
  fun a => by rcases h a with e | e | e <;> simp_all [subInProof_24, subInProof_21]⟩
theorem IsFiniteStepGenerated.subBound_6 (hz : A.IsFiniteStepGenerated z)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, z.step b = y.step a) :
    A.IsFiniteStepGenerated y := IsFiniteStepGenerated.totalDegreeEqC hz.1 (Set.forall_mem_range.2 hz.2) h
theorem IsFiniteStepGenerated.aevalIff : A.IsFiniteStepGenerated 0 := IsFiniteStepGenerated.totalDegreeEqC Set.finite_empty (by simp) fun a => by
  rw [L2Filtration.stepEqBot]; split_ifs <;> simp
theorem IsFiniteStepGenerated.adjoinEqTop {S : A.M.Sub Unit} (h : A.IsStepGenerated S) : A.IsFiniteStepGenerated (L2Filtration.ofLatticeElement S) :=
  IsFiniteStepGenerated.totalDegreeEqC (Set.finite_singleton S) (by simpa) fun a => by
  rw [L2Filtration.stepEqBot_2]; aesop
theorem IsFiniteStepGenerated.smul (h : A.IsFiniteStepGenerated y) (ξ : ℝ≥0) : A.IsFiniteStepGenerated (ξ • y) := h.subBound_6 fun a => by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [RadialMetricAction.valueEqZero_3, L2Filtration.stepEqBot]; split_ifs <;> simp
  · exact .inr (.inr ⟨_, (L2Filtration.stepBoundInProof hξ y a).symm⟩)
theorem IsFiniteStepGenerated.natAbsInProof (h : A.IsFiniteStepGenerated y) (c : ℝ) : A.IsFiniteStepGenerated (y.shift c) :=
  h.subBound_6 fun a => .inr (.inr ⟨_, rfl⟩)
theorem IsFiniteStepGenerated.inlConditionLeDist (h : A.IsFiniteStepGenerated y) (a : ℝ≥0) : A.IsFiniteStepGenerated (y.truncate a) := h.subBound_6 fun a => by
  rw [L2Filtration.stepIdentity]; aesop
theorem IsFiniteStepGenerated.inlBound (h : A.IsFiniteStepGenerated y) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) : A.IsFiniteStepGenerated (y.discretize δ θ hδ) :=
  h.subBound_6 fun a => .inr (.inr ⟨_, rfl⟩)
theorem IsFiniteStepGenerated.valuationStrictBound (h : A.IsFiniteStepGenerated y) (g : renamingGroup MixedAlphabetIndex) : A.IsFiniteStepGenerated (A.toGaussianGeometry.actFiltration g y) :=
  ⟨(h.1.image _).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
    fun a => (h.2 a).arithmeticActionImpl g⟩
theorem IsFiniteStepGenerated.box (h : A.IsFiniteStepGenerated y) (h' : A.IsFiniteStepGenerated z) : A.IsFiniteStepGenerated (y ⊞₂ z) := ⟨L2Filtration.rangeStep_4 h.1 h'.1,
  L2Filtration.stepMembership (fun _ => FiniteMassSubmoduleSystem.submoduleSystemSSup) (fun _ => FiniteMassSubmoduleSystem.submoduleSystemSInf) h.1 h'.1 h.2 h'.2⟩
theorem atTopSubmoduleSystem {S : A.M.Sub ι} (h : A.IsStepGenerated S) :
    ∀ᶠ I : Finset MixedAlphabetIndex in atTop, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F I) ι S := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact eventually_atTop.2 ⟨I, fun J hJImpl => .gen ⟨x, a, ⟨I, on⟩, on.elimConditionMonoFinite hJImpl, e⟩⟩
  | bot => exact .of_forall fun _ => .bot _
  | inf _ _ a b => exact (a.and b).mono fun _ c => c.1.inf c.2
  | sup _ _ a b => exact (a.and b).mono fun _ c => c.1.sup c.2
  | map t _ a => exact a.mono fun _ c => c.map t
  | comap t _ a => exact a.mono fun _ c => c.comap t
theorem IsFiniteStepGenerated.existsElimInrSubring (h : A.IsFiniteStepGenerated y) :
    ∃ I : Finset MixedAlphabetIndex, ∀ I' ⊇ I, ∀ a, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F I') Unit (y.step a) := by
  have key : ∀ U ∈ Set.range y.step, ∀ᶠ I in atTop, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F I) Unit U := by
    rintro _ ⟨a, rfl⟩; exact atTopSubmoduleSystem (h.2 a)
  obtain ⟨I, hI⟩ := eventually_atTop.1 (h.1.eventually_all.2 key)
  exact ⟨I, fun I' hI' a => hI I' hI' _ ⟨a, rfl⟩⟩
variable (P : Nat.Primes)
theorem resEqRed (y : A.M.F) (a : ℝ) : (A.reduceFiltration P y).step a = A.red P (y.step a) := rfl
theorem resIdentity (ξ : ℝ≥0) (y : A.M.F) : A.reduceFiltration P (ξ • y) = ξ • A.reduceFiltration P y :=
  L2Filtration.lipschitzWithMkOneEq _ _ _ ξ y
theorem resIdentity_9 (y : A.M.F) (c : ℝ) : A.reduceFiltration P (y.shift c) = (A.reduceFiltration P y).shift c := rfl
theorem resIdentity_10 (y : A.M.F) (a : ℝ≥0) : A.reduceFiltration P (y.truncate a) = (A.reduceFiltration P y).truncate a :=
  L2Filtration.stepIdentityApplyIteEq_2 _ _ _ a y
theorem resIdentity_24 (y : A.M.F) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) :
    A.reduceFiltration P (y.discretize δ θ hδ) = (A.reduceFiltration P y).discretize δ θ hδ := rfl
theorem resIdentity_5 (g : renamingGroup MixedAlphabetIndex) (y : A.M.F) :
    A.reduceFiltration P (A.toGaussianGeometry.actFiltration g y) = (A.res P).actFiltration g (A.reduceFiltration P y) :=
  L2Filtration.ext (funext fun a => A.red_act P g Unit _)
theorem resIdentity_18 {x : PartitionPath MixedAlphabetIndex} (h : x.IsFinitelySupportedFiltration) : A.reduceFiltration P (A.F x) = (A.res P).F x := A.resIdentity_8 P h
theorem resEqRed_2 (S : A.M.Sub Unit) : A.reduceFiltration P (L2Filtration.ofLatticeElement S) = L2Filtration.ofLatticeElement (A.red P S) :=
  L2Filtration.stepIdentityApplyIteEq _ _ _ S
theorem resIdentity_20 (y : A.M.F) : (A.reduceFiltration P y).rankMeasure = y.rankMeasure := L2Filtration.stepIdentityEq _ _ _ y
theorem resIdentity_2 (y : A.M.F) : (A.reduceFiltration P y).firstMoment = y.firstMoment := L2Filtration.measurableSndEq _ _ _ y
theorem resIdentity_3 (y : A.M.F) : radius (A.reduceFiltration P y) = radius y := (L2Filtration.matrixIdentity_18 _ _ _ y y).2
theorem distBound_3 : LipschitzWith 1 (A.reduceFiltration P) := L2Filtration.lipschitzWithInProof _ (A.rank_red P) (A.redEqTop_2 P)
theorem matrixBound_4 (y z : A.M.F) : conePairing y z ≤ conePairing (A.reduceFiltration P y) (A.reduceFiltration P z) :=
  (L2Filtration.matrixIdentity_18 _ _ _ y z).1
theorem supportMonomialRes {y : A.M.F} {R : ℕ} (h : BinaryForms.IsIntegerStepWithin y R) : BinaryForms.IsIntegerStepWithin (A.reduceFiltration P y) R :=
  ⟨fun a => congrArg (A.red P) (h.1 a), (congrArg (A.red P) h.2.1).trans (A.redEqTop_2 P),
  (congrArg (A.red P) h.2.2).trans (L2Filtration.botIdentity_2 _ (A.rank_red P))⟩
end ArithmeticGaussianGeometry
end ArithmeticProofFramework
