import P.GaussianGeometryEstimates.IndependenceAndRenaming.ArithmeticCondition

open scoped BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterCondition.filterInProof.Indep
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry Arithmetic.E.UnivFilterCondition

def elimBound_3 (I : Finset MixedAlphabetIndex) (t : (n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))) (ω : MixedSampleSpace) : MixedSampleSpace :=
  fun n => if h : n ∈ I then t ⟨n, h⟩ else ω n

theorem elimBoundIdentity_20 (I : Finset MixedAlphabetIndex) (ω : MixedSampleSpace) : elimBound_3 I (submoduleSize I ω) ω = ω :=
  funext fun n => by
    unfold elimBound_3
    split_ifs with h
    · rfl
    · rfl

theorem elimBoundIdentity_19 {I : Finset MixedAlphabetIndex} {t : (n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))} {ω : MixedSampleSpace}
    (h : submoduleSize I ω = t) :
    elimBound_3 I t ω = ω := h ▸ elimBoundIdentity_20 I ω

theorem dependsOnGtElimBound {Γ : Type} {E : MixedSampleSpace → Γ} {I K : Finset MixedAlphabetIndex}
    (hE : DependsOn E ((I ∪ K : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex))
    (t : (n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))) :
    DependsOn (fun ω => E (elimBound_3 I t ω)) (K : Set MixedAlphabetIndex) := by
  intro ω ω' e
  apply hE
  intro n hn
  unfold elimBound_3
  split_ifs with h
  · rfl
  · exact e n ((Finset.mem_union.1 (Finset.mem_coe.1 hn)).resolve_left h)

theorem submoduleSizePos (I : Finset MixedAlphabetIndex) (t : (n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))) :
    0 < eventProbability (fun ω => submoduleSize I ω = t) :=
  ExportDependsOnTheory.valuePos_22 ((ExportDependsOnTheory.locSubmoduleSize I).comp (· = t)) (ω := extendByZero I t)
      (ExportDependsOnTheory.submoduleSizeEqX I t)

theorem disjointMonoRight : SubmoduleSubgroupEquivCondition_4 := by
  intro Γ E I K K' g hDisjointEqDisjointUnionRight hKInclusion hDepPos_3 hex hind
  classical
  have hIK : Disjoint I K := hDisjointEqDisjointUnionRight.mono_right Finset.subset_union_left
  have hGDivisibility : moveVar g (submoduleSize I) = submoduleSize I :=
    ResidueGeometry.Renaming.zIdentity_2 (ResidueGeometry.EquivPermCondition.renaming hex).1 hDisjointEqDisjointUnionRight.symm
        (ExportDependsOnTheory.dependsOnSubmoduleSize I)
  have hB : ∀ (b : Γ) (t : (n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))),
      DependsOn (fun ω => E (elimBound_3 I t ω) = b) (K : Set MixedAlphabetIndex) := fun b t =>
    ExportDependsOnTheory.dependsOnInProof_3 (dependsOnGtElimBound hDepPos_3 t) (ExportDependsOnTheory.dependsOnGt _ (· = b))
  have integralClosureAdjoin : ∀ (a : Γ) (t : (n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))),
      DependsOn (moveVar g fun ω => E (elimBound_3 I t ω) = a) (K' : Set MixedAlphabetIndex) := fun a t => by
    have := ResidueGeometry.EquivPermCondition.dependsOnInProof_4 hex (J := ∅) (Finset.disjoint_empty_left _)
      (Z := fun ω => E (elimBound_3 I t ω) = a) (by rw [Finset.empty_union]; exact hB a t)
    rw [Finset.empty_union] at this
    exact this
  have algebraicClosureInProof_18 : ∀ t : (n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex)),
      DependsOn (fun ω => submoduleSize I ω = t) (I : Set MixedAlphabetIndex) := fun t =>
    ExportDependsOnTheory.dependsOnInProof_3 (ExportDependsOnTheory.dependsOnSubmoduleSize I)
        (ExportDependsOnTheory.dependsOnGt _ (· = t))
  have pB : ∀ (b : Γ) (t : (n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))),
      eventProbability (fun ω => E (elimBound_3 I t ω) = b) = eventProbability (fun ω => E ω = b) := fun b t => by
    have h1 : eventProbability (fun ω => E ω = b ∧ submoduleSize I ω = t) =
        eventProbability (fun ω => E ω = b) * eventProbability (fun ω => submoduleSize I ω = t) :=
      hind.2.2 b t
    have h2 : eventProbability (fun ω => E ω = b ∧ submoduleSize I ω = t) =
        eventProbability (fun ω => submoduleSize I ω = t) * eventProbability (fun ω => E (elimBound_3 I t ω) = b) := by
      rw [← ExportDependsOnTheory.mulIdentity_115 (algebraicClosureInProof_18 t) (hB b t) hIK]
      exact ExportDependsOnTheory.propextSubmoduleEq fun ω => ⟨fun ⟨e, x⟩ => ⟨x, by rw [elimBoundIdentity_19 x]; exact e⟩,
        fun ⟨x, e⟩ => ⟨by rw [elimBoundIdentity_19 x] at e; exact e, x⟩⟩
    exact mul_left_cancel₀ (submoduleSizePos I t).ne' (h2.symm.trans (h1.trans (mul_comm _ _)))
  have triple : ∀ (a b : Γ) (t : (n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))),
      eventProbability (fun ω => submoduleSize I ω = t ∧ (moveVar g E ω = a ∧ E ω = b)) =
        eventProbability (fun ω => submoduleSize I ω = t) * (eventProbability (fun ω => E ω = a) * eventProbability (fun ω => E ω = b)) :=
                 fun a b t => by
    have hDependsOnEqLoc : DependsOn (fun ω => E (elimBound_3 I t ω) = b ∧ moveVar g (fun ω => E (elimBound_3 I t ω) = a) ω)
        ((K ∪ K' : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := fun ω ω' e =>
      congrArg₂ And (hB b t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_left _ hn)))
        (integralClosureAdjoin a t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_right _ hn)))
    have e1 : eventProbability (fun ω => submoduleSize I ω = t ∧ (moveVar g E ω = a ∧ E ω = b)) =
        eventProbability (fun ω => submoduleSize I ω = t ∧ (E (elimBound_3 I t ω) = b ∧ moveVar g (fun ω => E (elimBound_3 I t ω) = a) ω)) := by
      refine ExportDependsOnTheory.propextSubmoduleEq fun ω => and_congr_right fun x => ?_
      have x' : submoduleSize I (g.1.symm ω) = t := (congrFun hGDivisibility ω).trans x
      have s1 : (moveVar g E ω = a) ↔ moveVar g (fun ω => E (elimBound_3 I t ω) = a) ω := by
        show E (g.1.symm ω) = a ↔ E (elimBound_3 I t (g.1.symm ω)) = a
        rw [elimBoundIdentity_19 x']
      rw [s1, elimBoundIdentity_19 x, and_comm]
    rw [e1, ExportDependsOnTheory.mulIdentity_115 (algebraicClosureInProof_18 t) hDependsOnEqLoc hDisjointEqDisjointUnionRight,
      ExportDependsOnTheory.mulIdentity_115 (hB b t) (integralClosureAdjoin a t) hKInclusion.symm,
      locIdentity_2 g ⟨K, hB a t⟩, pB a t, pB b t, mul_comm (eventProbability fun ω => E ω = b)]
  have hLoc : ∀ a b : Γ, Loc (fun ω => moveVar g E ω = a ∧ E ω = b) := fun a b =>
    ((hind.1.locInProof g).evalEqZero hind.1).comp fun x => x.1 = a ∧ x.2 = b
  have valuationLtOne_7 : ∀ a b : Γ, eventProbability (fun ω => moveVar g E ω = a ∧ E ω = b) =
      eventProbability (fun ω => E ω = a) * eventProbability (fun ω => E ω = b) := fun a b => by
    rw [← ExportDependsOnTheory.sumIdentity_27 (ExportDependsOnTheory.locSubmoduleSize I) (hLoc a b)
        (s := Finset.univ) fun _ _ => Finset.mem_univ _,
      Finset.sum_congr rfl fun t _ => triple a b t, ← Finset.sum_mul,
      ExportDependsOnTheory.iccEqW (ExportDependsOnTheory.locSubmoduleSize I) fun _ => Finset.mem_univ _, one_mul]
  have subringInProof_22 : ∀ a : Γ, eventProbability (fun ω => moveVar g E ω = a) = eventProbability (fun ω => E ω = a) := fun a =>
    locIdentity_2 g (hind.1.comp (· = a))
  refine ⟨⟨hind.1.locInProof g, hind.1, fun a b => by rw [valuationLtOne_7, subringInProof_22]⟩,
    (hind.1.locInProof g).evalEqZero hind.1, ExportDependsOnTheory.locSubmoduleSize I, fun c t => ?_⟩
  obtain ⟨a, b⟩ := c
  have e2 : eventProbability (fun ω => ResidueGeometry.pairVariables (moveVar g E) E ω = (a, b) ∧ submoduleSize I ω = t) =
      eventProbability (fun ω => submoduleSize I ω = t ∧ (moveVar g E ω = a ∧ E ω = b)) :=
    ExportDependsOnTheory.propextSubmoduleEq fun ω => by rw [Prod.ext_iff, and_comm]
  have e3Impl : eventProbability (fun ω => ResidueGeometry.pairVariables (moveVar g E) E ω = (a, b)) =
      eventProbability (fun ω => moveVar g E ω = a ∧ E ω = b) :=
    ExportDependsOnTheory.propextSubmoduleEq fun ω => Prod.ext_iff
  rw [e2, e3Impl, triple, valuationLtOne_7, mul_comm]

theorem locInProof_39 : MetricSpaceMulActionCondition := by
  intro X _ _ _ Γ E w g g' hfix h1 h2
  have l : SameLaw (moveVar g E) (moveVar g' E) := fun c =>
    (ExportDependsOnTheory.locInProof_6 h1.2.1 g c).trans (ExportDependsOnTheory.locInProof_6 h1.2.1 g' c).symm
  obtain ⟨γ, hSubMemIdeal_2, vecMulVecInProof⟩ := ExportDependsOnTheory.residualByPowEqDecayLog (h1.1.evalEqZero h1.2.1) (h2.1.evalEqZero h2.2.1)
    (ExportDependsOnTheory.extIffHE h1 h2 l fun _ => rfl)
  have hw : γ • w = w := hfix γ vecMulVecInProof
  have hk : moveVar (g'⁻¹ * γ * g) E = E := by
    funext ω
    have := congrFun hSubMemIdeal_2 (g'.1 ω)
    show E (g.1.symm (γ.1.symm (g'.1 ω))) = E ω
    refine this.trans ?_
    show E (g'.1.symm (g'.1 ω)) = E ω
    rw [Equiv.symm_apply_apply]
  have hk' : (g'⁻¹ * γ * g) • w = w := hfix _ hk
  have hCardLeG_3 : γ • (g • w) = g' • w := by
    have := congrArg (g' • ·) hk'
    simpa [mul_smul] using this
  calc dist w (g • w) = dist (γ • w) (γ • (g • w)) := (dist_smul γ w (g • w)).symm
    _ = dist w (g' • w) := by rw [hw, hCardLeG_3]

theorem arithmeticCondition_31 : ArithmeticCondition_106 := fun _ _ => disjointMonoRight

theorem locInProof_31 : ArithmeticCondition_113 := fun _ _ => locInProof_39

end Arithmetic.E.UnivFilterCondition.filterInProof.Indep
