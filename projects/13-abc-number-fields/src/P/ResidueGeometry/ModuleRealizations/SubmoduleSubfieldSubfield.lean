import P.ResidueGeometry.ModuleRealizations.ArithmeticAllDegreesFormCondition5
import P.ResidueGeometry.ModuleRealizations.PrimeSubfieldCondition

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : SubfieldActSubgroupZModModulesData m Ω κ}

def OverAevalIdentityCondition (O : WordSubmoduleSubfieldSubfieldRule X) (v : IsUnitRealZMODConditionCarrier p) (j : ℕ) (y : Ω.F) : Prop :=
  X.Over {N | FinrankIdentityCondition 1 0 N} y ∧
    (y ⊞₂ X.ζ (isHomogeneousMemAlgebraMap (basisVec 0) (m + 1 - j))) ⊞₂ X.ζ (aevalIdentity_2 (basisVec 0)) =
        O.pt ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (aevalIdentity_2 (basisVec 0))

def EquivSwapCondition (g : stableGLModPow p m) (i : ℕ) : Prop := ∀ l, g.1 (basisVec l) = basisVec (Equiv.swap 0 i l)

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec)

def ArithmeticAllDegreesFormCondition_33 : Prop := ∀ (L : Type) [CompleteRankLattice L] (x y : L2Filtration L), CondSuccCondition x y 0 → x = y

def PrimeSubfieldCondition_17 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (κ : ℝ)
    (X : SubfieldActSubgroupZModModulesData m Ω κ) (x y : Ω.F) (k : ℕ) (c : ℝ),
  k ≤ m + 1 → X.Over {N | FinrankIdentityCondition 1 0 N} x → X.Over {N | FinrankIdentityCondition 1 0 N} y →
  CondSuccCondition ((x ⊞₂ X.ζ (isHomogeneousMemAlgebraMap (basisVec 0) k)) ⊞₂ X.ζ (aevalIdentity_2 (basisVec 0)))
      ((y ⊞₂ X.ζ (isHomogeneousMemAlgebraMap (basisVec 0) k)) ⊞₂ X.ζ (aevalIdentity_2 (basisVec 0))) c → CondSuccCondition x y c

def PrimeSubfieldCondition_15 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (κ : ℝ)
    (X : SubfieldActSubgroupZModModulesData m Ω κ) (𝒩 : Set (subringInProof_5 p m)) (x : ℕ → Ω.F) (y : Ω.F),
  (∀ D, X.Over 𝒩 (x D)) → AtTopCondition_2 p x y → X.Over 𝒩 y

def PrimeSubmoduleSubfieldCondition_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : IsUnitRealZMODConditionCarrier p), w 0 = 0 →
  ∃ u : List (VectorModPow p m × PrimeFieldClosure p), (∀ l ∈ u, l.1 0 = 0) ∧ (wittVectorTeichmuller u).RealZMODCondition (m + 1) w

def PrimeSubfieldCondition_12 : Prop := PrimeSubfieldCondition_2 → PrimeSubmoduleSubfieldCondition_2 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ)
    (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : SubfieldActSubgroupZModModulesData m Ω κ) (O : WordSubmoduleSubfieldSubfieldRule X) (w w' : IsUnitRealZMODConditionCarrier p),
  w 0 = 0 → w' 0 = 0 → w.RealZMODCondition (m + 1) w' → O.pt w = O.pt w'

def PrimeSubfieldCondition_7 : Prop := PrimeSubfieldCondition_2 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (κ : ℝ)
    (X : SubfieldActSubgroupZModModulesData m Ω κ) (O : WordSubmoduleSubfieldSubfieldRule X) (a : VectorModPow p m) (j : ℕ),
  a 0 = 0 → SubgroupZModFinrankIdentityCondition a → j ≤ m + 1 → OverAevalIdentityCondition O (mvPolynomialInProof_30 a) j (X.ζ (isHomogeneousMemAlgebraMap a j))

def PrimeSubfieldCondition_11 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (κ : ℝ)
    (X : SubfieldActSubgroupZModModulesData m Ω κ) (O : WordSubmoduleSubfieldSubfieldRule X) (g : stableGLModPow p m) (v : IsUnitRealZMODConditionCarrier p) (j : ℕ) (y : Ω.F),
  v 0 = 0 → g.1 (basisVec 0) = basisVec 0 → valuationStrictBound g (hyp 1 0) = hyp 1 0 → OverAevalIdentityCondition O v j y →
      OverAevalIdentityCondition O (sumMvPolynomial g v) j (X.a g • y)

def PrimeSubfieldCondition_13 : Prop := PrimeSubfieldCondition_2 → PrimeSubfieldCondition_17 → PrimeSubfieldCondition_15 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ)
    (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : SubfieldActSubgroupZModModulesData m Ω κ) (O : WordSubmoduleSubfieldSubfieldRule X) (a : ℕ) (t : (PrimeFieldClosure p)ˣ)
  (v : IsUnitRealZMODConditionCarrier p) (j : ℕ) (y : Ω.F), a ≠ 0 → v 0 = 0 → j ≤ m + 1 → OverAevalIdentityCondition O v j y →
  ∃ y', OverAevalIdentityCondition O (v.update a (WittVector.teichmuller p (t : PrimeFieldClosure p) * v a)) j y' ∧
    AtTopCondition_2 p (fun D => subgroupSub ((X.nlImpl a).tor p D (adjoinRoot D t)) • y) y'

def PrimeSubfieldCondition_14 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (κ : ℝ)
    (X : SubfieldActSubgroupZModModulesData m Ω κ) (g : stableGLModPow p m) (i : ℕ) (a : VectorModPow p m) (j : ℕ),
  a 0 = 0 → a i = 0 → EquivSwapCondition g i → X.a g • X.ζ (isHomogeneousMemAlgebraMap a j) = X.ζ (isHomogeneousMemAlgebraMap a j)

def PrimeSubgroupZModCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g s : stableGLModPow p m) (i : ℕ), EquivSwapCondition s i →
    g.1 (basisVec 0) = basisVec 0 →
  g.1 (basisVec i) = basisVec i → valuationStrictBound g (hyp 1 0) = hyp 1 0 → valuationStrictBound g (hyp 1 i) = hyp 1 i → s * g = g * s

def PrimeSubfieldCondition_10 : Prop := PrimeSubfieldCondition_2 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (κ : ℝ)
    (X : SubfieldActSubgroupZModModulesData m Ω κ) (s : stableGLModPow p m) (i a : ℕ) (t : (PrimeFieldClosure p)ˣ) (y y' : Ω.F),
  EquivSwapCondition s i → a ≠ 0 → a ≠ i → X.a s • y = y →
  AtTopCondition_2 p (fun D => subgroupSub ((X.nlImpl a).tor p D (adjoinRoot D t)) • y) y' → X.a s • y' = y'

def PrimeSubmoduleSubfieldCondition : Prop := PrimeMatrixCondition_8 → PrimeMatrixCondition_7 →
    ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (F : Finset ℕ)
  (C : Set (IsUnitRealZMODConditionCarrier p)),
  (∀ a : VectorModPow p m, SubgroupZModFinrankIdentityCondition a → (∀ f ∈ F, a f = 0) → mvPolynomialInProof_30 a ∈ C) →
  (∀ v v' : IsUnitRealZMODConditionCarrier p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.RealZMODCondition (m + 1) v' →
      v' ∈ C) →
  (∀ (g : stableGLModPow p m) (v : IsUnitRealZMODConditionCarrier p), v ∈ C → (∀ f ∈ F, v f = 0) →
    (∀ f ∈ F, g.1 (basisVec f) = basisVec f ∧ valuationStrictBound g (hyp 1 f) = hyp 1 f) → sumMvPolynomial g v ∈ C) →
  (∀ (a : ℕ) (t : (PrimeFieldClosure p)ˣ) (v : IsUnitRealZMODConditionCarrier p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
    v.update a (WittVector.teichmuller p (t : PrimeFieldClosure p) * v a) ∈ C) →
  ∀ v : IsUnitRealZMODConditionCarrier p, v.IsUnitRealZMODConditionCondition → (∀ f ∈ F, v f = 0) → v ∈ C

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition

def ArithmeticAllDegreesFormCondition_16 : Prop := PrimeSubfieldCondition_4 → PrimeSubmoduleSubfieldCondition_2

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec)

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem valueEqZero_360 {v : IsUnitRealZMODConditionCarrier p} {l : ℕ} (c : WittVectorSubfieldCarrier p) (h : v l = 0) :
    (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, _root_.smul_zero]

private theorem realZMODCondition_3 {v v' : IsUnitRealZMODConditionCarrier p} {n : ℕ} (c : WittVectorSubfieldCarrier p) (h : v.RealZMODCondition n v') :
    (c • v).RealZMODCondition n (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact Dvd.dvd.mul_left (h l) c

private theorem supportEqZero (v : IsUnitRealZMODConditionCarrier p) : v (v.support.sup id + 1) = 0 := by
  by_contra h
  exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h))

theorem limUniq (digits : PrimeSubfieldCondition_4) (zero : ArithmeticAllDegreesFormCondition_33) (cancel : PrimeSubfieldCondition_17)
    (cancelInProof_2 : PrimeSubfieldCondition_15)
    (uniformMordellCountSharpEqRoot : ArithmeticAllDegreesFormCondition_16) (existsIsAlgebraicFieldIntermediate : PrimeSubfieldCondition_12) (base : PrimeSubfieldCondition_7) (move : PrimeSubfieldCondition_11) (submoduleLeSum : PrimeSubfieldCondition_13)
    (spanBoundGt : PrimeSubfieldCondition_14) (cancelInProof : PrimeSubgroupZModCondition) (rangeIoc : PrimeSubfieldCondition_10) (relationGt : PrimeSubmoduleSubfieldCondition) :
        ArithmeticAllDegreesFormCondition_17 := by
  intro lim vAddRingChar traceEqZero p _ m Ω κ X _ ⟨O⟩
  have uniq : ∀ v j y y', OverAevalIdentityCondition O v j y → OverAevalIdentityCondition O v j y' → y = y' := fun v j y y' hy hy' =>
    zero _ y y' (cancel p m Ω κ X y y' (m + 1 - j) 0 (Nat.sub_le _ _) hy.1 hy'.1
      (by rw [hy.2, hy'.2]; exact CondSuccCondition.reflImpl _ le_rfl))
  let line : IsUnitRealZMODConditionCarrier p → ℕ → Ω.F := fun v j => @Classical.epsilon Ω.F ⟨0⟩ (OverAevalIdentityCondition O v j)
  have updateIdentity_5 : ∀ {v j y}, OverAevalIdentityCondition O v j y → line v j = y := fun {v j y} hy =>
    uniq v j _ y (@Classical.epsilon_spec Ω.F (OverAevalIdentityCondition O v j) ⟨y, hy⟩) hy
  have hRealZMODCondition : ∀ v v' j, v 0 = 0 → v' 0 = 0 → v.RealZMODCondition (m + 1) v' →
      O.pt ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v) = O.pt ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v') :=
          fun v v' j h0 h0Impl hc =>
    existsIsAlgebraicFieldIntermediate lim (uniformMordellCountSharpEqRoot digits) p m Ω κ X O _ _ (valueEqZero_360 _ h0) (valueEqZero_360 _ h0Impl)
            (realZMODCondition_3 _ hc)
  let C : ℕ → Set (IsUnitRealZMODConditionCarrier p) := fun i =>
      {v | v 0 = 0 → v i = 0 → ∀ j ≤ m + 1, ∃ y, OverAevalIdentityCondition O v j y ∧
    ∀ s : stableGLModPow p m, EquivSwapCondition s i → X.a s • y = y}
  have hGrpOverIdentity_9 : ∀ i (v : IsUnitRealZMODConditionCarrier p), v.IsUnitRealZMODConditionCondition → v 0 = 0 → v i = 0 → v ∈ C i := by
    intro i v hu h0 hi
    have subfieldInProof_4 : (0 : ℕ) ∈ ({0, i} : Finset ℕ) := by simp
    have AddSubgroupEncardCondition : i ∈ ({0, i} : Finset ℕ) := by simp
    refine relationGt vAddRingChar traceEqZero p m {0, i} (C i) ?_ ?_ ?_ ?_ v hu ?_
    · intro a ha hF _ _ j hj
      exact ⟨X.ζ (isHomogeneousMemAlgebraMap a j), base lim p m Ω κ X O a j (hF 0 subfieldInProof_4) ha hj,
        fun s hs => spanBoundGt p m Ω κ X s i a j (hF 0 subfieldInProof_4) (hF i AddSubgroupEncardCondition) hs⟩
    · intro v v' hvImpl hFInProof_2 hHBIdentity_2 hc _ _ j hj
      obtain ⟨y, hy, hs⟩ := hvImpl (hFInProof_2 0 subfieldInProof_4) (hFInProof_2 i AddSubgroupEncardCondition) j hj
      exact ⟨y, ⟨hy.1, by rw [hy.2, hRealZMODCondition v v' j (hFInProof_2 0 subfieldInProof_4) (hHBIdentity_2 0 subfieldInProof_4) hc]⟩, hs⟩
    · intro g v hvImpl hFInProof_2 hg _ _ j hj
      obtain ⟨y, hy, hs⟩ := hvImpl (hFInProof_2 0 subfieldInProof_4) (hFInProof_2 i AddSubgroupEncardCondition) j hj
      refine ⟨X.a g • y, move p m Ω κ X O g v j y (hFInProof_2 0 subfieldInProof_4) (hg 0 subfieldInProof_4).1 (hg 0 subfieldInProof_4).2 hy,
          fun s hs' => ?_⟩
      rw [← mul_smul, ← map_mul, cancelInProof p m g s i hs' (hg 0 subfieldInProof_4).1 (hg i AddSubgroupEncardCondition).1 (hg 0 subfieldInProof_4).2 (hg i AddSubgroupEncardCondition).2,
          map_mul,
        mul_smul, hs s hs']
    · intro a t v hvImpl hFInProof_2 ha _ _ j hj
      obtain ⟨y, hy, hs⟩ := hvImpl (hFInProof_2 0 subfieldInProof_4) (hFInProof_2 i AddSubgroupEncardCondition) j hj
      have ha0 : a ≠ 0 := fun e => ha (e ▸ subfieldInProof_4)
      have hai : a ≠ i := fun e => ha (e ▸ AddSubgroupEncardCondition)
      obtain ⟨y', hy', ht⟩ := submoduleLeSum lim cancel cancelInProof_2 p m Ω κ X O a t v j y ha0 (hFInProof_2 0 subfieldInProof_4) hj hy
      exact ⟨y', hy', fun s hs' => rangeIoc lim p m Ω κ X s i a t y y' hs' ha0 hai (hs s hs') ht⟩
    · intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact h0
      · rw [Finset.mem_singleton.1 hf]; exact hi
  have good : ∀ v j, v 0 = 0 → v.IsUnitRealZMODConditionCondition → j ≤ m + 1 → OverAevalIdentityCondition O v j (line v j) := by
    intro v j h0 hu hj
    obtain ⟨y, hy, -⟩ := hGrpOverIdentity_9 _ v hu h0 (supportEqZero v) h0 (supportEqZero v) j hj
    rw [updateIdentity_5 hy]
    exact hy
  refine ⟨{
    toWordSubmoduleSubfieldSubfieldRule := O
    line := line
    congr := ?_
    int := ?_
    hSubmoduleSubfieldIdentity := ?_
    hJLeAdd := ?_
    swap := ?_
    overLine := ?_
    cNePow := ?_ }⟩
  · intro v v' j h0 h0Impl hu hj hc
    have hg := good v j h0 hu hj
    exact (updateIdentity_5 (y := line v j) ⟨hg.1, by rw [hg.2, hRealZMODCondition v v' j h0 h0Impl hc]⟩).symm
  · intro a j h0 ha hj
    exact updateIdentity_5 (base lim p m Ω κ X O a j h0 ha hj)
  · intro g v j h0 hu hj hg0 hgh
    exact (updateIdentity_5 (move p m Ω κ X O g v j _ h0 hg0 hgh (good v j h0 hu hj))).symm
  · intro a t v j ha h0 hu hj
    obtain ⟨y', hy', ht⟩ := submoduleLeSum lim cancel cancelInProof_2 p m Ω κ X O a t v j _ ha h0 hj
        (good v j h0 hu hj)
    rw [updateIdentity_5 hy']
    exact ht
  · intro g i v j h0 hi hu hj hg
    obtain ⟨y, hy, hs⟩ := hGrpOverIdentity_9 i v hu h0 hi h0 hi j hj
    rw [updateIdentity_5 hy]
    exact hs g hg
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).1
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).2

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules

theorem subZeroLeAntisymm : ArithmeticAllDegreesFormCondition_33 := by
  intro L _ x y h
  obtain ⟨hxy, hyx⟩ := h
  ext a
  have h₁ := hxy a
  have h₂ := hyx a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec)

namespace PrimeSubfieldCondition_17

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : SubfieldActSubgroupZModModulesData m Ω κ}

theorem finsuppSingle_24 {N : subringInProof_5 p m} (h : FinrankIdentityCondition 1 0 N) : ConstantHAbcStatementCondition (Finsupp.single 0 1) N := by
  rcases h with ⟨-, le⟩ | ⟨-, mem⟩
  · simpa using SpanSingletonEqRangeMapComapEqSelfTheory.finsuppSingle_8 (N' := ⊥) le bot_le 1
  · have line : aevalIdentity_2 (basisVec 0) ≤ N := (Submodule.span_singleton_le_iff_mem _ _).2 mem
    have split : N = hyp 1 0 ⊓ N ⊔ aevalIdentity_2 (basisVec 0) := by
      rw [sup_comm, ← sup_inf_assoc_of_le _ line,
          (SpanSingletonEqRangeMapComapEqSelfTheory.isComplAevalIdentity (p := p) (m := m) 0).sup_eq_top,
        top_inf_eq]
    rw [split]
    exact SpanSingletonEqRangeMapComapEqSelfTheory.finsuppSingle_8 inf_le_left le_rfl 1

theorem comapBoundSubmoduleSystem {x : Ω.F} (hx : X.Over {N | FinrankIdentityCondition 1 0 N} x) : (X.nlImpl 0).DifferentiableOnIccCondition x := by
  have comapBound := hx Ω (SubmoduleSystem.Hom.idImpl Ω.toSubmoduleSystem) (FiniteMassSubmoduleSystem.SubAppCondition.idImpl Ω) (X.nlImpl 0) fun N hN =>
    X.powBoundInProof_24 hN.inlInr_11 (finsuppSingle_24 hN)
  have statement_eq_proof_type : isHomogeneousInProof (FiniteMassSubmoduleSystem.SubAppCondition.idImpl Ω) x = x := L2Filtration.ext rfl
  rwa [statement_eq_proof_type] at comapBound

theorem evalDistinctBotLe_2 (k : ℕ) : (X.nlImpl 0).DifferentiableOnIccCondition (X.ζ (isHomogeneousMemAlgebraMap (basisVec 0) k)) := by
  have evalDistinct_2 := SpanSingletonEqRangeMapComapEqSelfTheory.finsuppSingle_8 (p := p) (m := m) (N := ⊥) bot_le
      (SpanSingletonEqRangeMapComapEqSelfTheory.aevalIdentityBound_2 (basisVec 0) k) 1
  rw [bot_sup_eq] at evalDistinct_2
  exact X.powBoundInProof_24 (.inl (submoduleFgSpanSingleton _ _)) evalDistinct_2

end PrimeSubfieldCondition_17

open PrimeSubfieldCondition_17 in
theorem aevalIdentityTop : PrimeSubfieldCondition_17 := by
  intro p _ m Ω κ X x y k c hk hx hy h
  have hz : L2Filtration.IsOpposite (X.ζ (aevalIdentity_2 (basisVec 0))) (X.nlImpl 0).totalDegreeIffEval := X.aevalIdentityIdentity_2 0 ▸ (X.nlImpl 0).topInProof
  have topInProof_12 := (X.nlImpl 0).topInProof.stepInProof (comapBoundSubmoduleSystem hx) (evalDistinctBotLe_2 k)
  have topInProof_13 := (X.nlImpl 0).topInProof.stepInProof (comapBoundSubmoduleSystem hy) (evalDistinctBotLe_2 k)
  rw [X.aevalIdentityIdentity_2 0] at topInProof_12 topInProof_13
  have isOpenMemTarget := h.equivEqZero hz topInProof_12 topInProof_13
  have sup : (⊥ : subringInProof_5 p m) ⊔ isHomogeneousMemAlgebraMap (ResidueGeometry.column 1 0) k = isHomogeneousMemAlgebraMap (basisVec 0) k := bot_sup_eq _
  rw [← sup] at isOpenMemTarget
  have hSubmoduleIdentity_29 := SubfieldActSubgroupZModModulesData.hNTop (g := 1) (l := 0) hk Submodule.fg_bot bot_le hx hy isOpenMemTarget
  simpa [X.bGt.bot, boxEqTop] using hSubmoduleIdentity_29

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition

end

section

open Filter Topology
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

private theorem comapBoundCellIff (n : MatrixZModCondition M) {ι : Type} (S : ι → M.Sub Unit)
    (h : ∀ i, n.MeasurableSetCellCondition (S i)) :
    n.MeasurableSetCellCondition (⨅ i, S i) := by
  obtain ⟨C, -, -, comapBound⟩ := n.cellIff
  refine (comapBound _).1 (measurableSetStab fun E _ => ?_)
  refine le_iInf fun i => (SubmoduleSystem.Sub.monotoneLLe _ (iInf_le S i)).trans ?_
  exact stabInProof_11 ((comapBound (S i)).2 (h i)) _

private theorem stepIdentity_57 {L : Type} [CompleteRankLattice L] (z : ℕ → L2Filtration L) (w : L2Filtration L) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) (isOpenMemTarget : ∀ D, CondSuccCondition (z D) w (e D)) (a : ℝ) :
    w.step a = ⨅ D, (z D).step (a - e D) := by
  refine le_antisymm (le_iInf fun D => (isOpenMemTarget D).2 a) ?_
  rw [w.left a]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨D, hD⟩ := (he.eventually (gt_mem_nhds (half_pos (sub_pos.2 (Set.mem_Iio.1 hb))))).exists
  refine (iInf_le _ D).trans (((isOpenMemTarget D).1 (a - e D)).trans (w.anti ?_))
  linarith

private theorem limEventuallyAtTop {p : ℕ} (hp : 1 < p) (n : MatrixZModCondition M) {z : ℕ → M.F} {w : M.F}
    (hz : ∀ D, n.DifferentiableOnIccCondition (z D)) (lim : AtTopCondition_2 p z w) : n.DifferentiableOnIccCondition w := by
  obtain ⟨c, hc⟩ := lim
  obtain ⟨D₀, hFactorialIdentity⟩ := eventually_atTop.1 hc
  have pos : (1 : ℝ) < p := by exact_mod_cast hp
  have he : Tendsto (fun D : ℕ => |c| / (p : ℝ) ^ (D + D₀)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt pos).comp
        (tendsto_add_atTop_nat D₀))
  have isOpenMemTarget : ∀ D, CondSuccCondition (z (D + D₀)) w (|c| / (p : ℝ) ^ (D + D₀)) := fun D =>
    (hFactorialIdentity _ (Nat.le_add_left D₀ D)).mono (div_le_div_of_nonneg_right (le_abs_self c) (by positivity))
  intro a
  rw [stepIdentity_57 (fun D => z (D + D₀)) w _ he isOpenMemTarget a]
  exact comapBoundCellIff n _ fun D => hz (D + D₀) _

theorem limOut : PrimeSubfieldCondition_15 := by
  intro p _ m Ω κ X 𝒩 x y hx lim M Φ h n hn
  obtain ⟨c, hc⟩ := lim
  exact limEventuallyAtTop (Fact.out : p.Prime).one_lt n (fun D => hx D M Φ h n hn)
    ⟨c, hc.mono fun D hD => (isHomogeneousIff h).2 hD⟩

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow basisVec)

namespace ArithmeticAllDegreesFormCondition_16

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem addIdentity_118 (u v : List (VectorModPow p m × PrimeFieldClosure p)) : wittVectorTeichmuller (u ++ v) = wittVectorTeichmuller u + wittVectorTeichmuller v := by
  simp [wittVectorTeichmuller, List.map_append, List.sum_append]

theorem flatMapEqSum {ι : Type} (L : List ι) (f : ι → List (VectorModPow p m × PrimeFieldClosure p)) :
    wittVectorTeichmuller (L.flatMap f) = (L.map fun i => wittVectorTeichmuller (f i)).sum := by
  induction L with
  | nil => simp [wittVectorTeichmuller]
  | cons a L ih => simp [List.flatMap_cons, addIdentity_118, ih]

theorem mvPolynomialEqFinsupp (l c : ℕ) (hc : c < m + 1) :
    mvPolynomialInProof_30 (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c) : VectorModPow p m) =
        Finsupp.single l ((p : WittVectorSubfieldCarrier p) ^ c) := by
  have hlt : p ^ c < p ^ (m + 1) := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hc
  unfold mvPolynomialInProof_30
  rw [Finsupp.mapRange_single, ← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.cast_pow]

def submoduleSubfieldSubfield_3 (l : ℕ) (t : ℕ → PrimeFieldClosure p) (n : ℕ) : List (VectorModPow p m × PrimeFieldClosure p) :=
  (List.range n).map fun c => (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c), t c)

theorem finsuppSingle_11 (l : ℕ) (t : ℕ → PrimeFieldClosure p) (n : ℕ) (hn : n ≤ m + 1) :
    wittVectorTeichmuller (submoduleSubfieldSubfield_3 (m := m) l t n) =
      Finsupp.single l (∑ c ∈ Finset.range n,
          (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p (t c)) := by
  induction n with
  | zero => simp [submoduleSubfieldSubfield_3, wittVectorTeichmuller]
  | succ n ih =>
    have hlast := mvPolynomialEqFinsupp (p := p) (m := m) l n (by omega)
    rw [submoduleSubfieldSubfield_3, List.range_succ, List.map_append, addIdentity_118, ← submoduleSubfieldSubfield_3, ih (by omega),
      Finset.sum_range_succ, Finsupp.single_add]
    simp only [wittVectorTeichmuller, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hlast, Finsupp.smul_single, smul_eq_mul, mul_comm]

end ArithmeticAllDegreesFormCondition_16

open ArithmeticAllDegreesFormCondition_16 in
theorem supportToList_2 : ArithmeticAllDegreesFormCondition_16 := by
  intro hD p _ m w hw0
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => submoduleSubfieldSubfield_3 l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, submoduleSubfieldSubfield_3,
        List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    have hAlgebraMapNeZero : l ≠ 0 := fun h => hl (h ▸ hw0)
    simp [hAlgebraMapNeZero]
  · intro l
    rw [flatMapEqSum, Finset.sum_map_toList w.support fun i =>
        wittVectorTeichmuller (submoduleSubfieldSubfield_3 (m := m) i (t i) (m + 1))]
    simp only [finsuppSingle_11 _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition

end
