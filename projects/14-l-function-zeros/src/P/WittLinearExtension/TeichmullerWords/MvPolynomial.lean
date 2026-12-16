module
public import P.WittLinearExtension.TeichmullerWords.EvalEqZero
public import P.ResidueGeometry.GroupActionModules.FrangeAct
public import P.ResidueGeometry.GroupActionModules.SubringConditionFinsupp
public import P.ResidueGeometry.GroupActionModules.SubfieldActSubgroupZModModulesDataOver
public import P.ResidueGeometry.GroupActionModules.Congr
public import P.ResidueGeometry.GroupActionModules.HlSupportedEqSpanSingle

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ProjectiveLineCones.SingleNegSingleMemSupportedTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction

variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ)

theorem submoduleInProof_658 {w : ℕ → ℤ} {B : subringInProof_5 p m} (h : X.submoduleInProof_72 w B) : X.submoduleInProof_72 (-w) B := by
  refine ⟨h.1, fun k hk => ?_⟩
  have hk' : B ≤ subringInProof_85 p m {l | (-k) l = w l} := by
    refine le_trans hk (subringBound_6 ?_)
    intro l hl
    simp only [Set.mem_setOf_eq, Pi.neg_apply, Finsupp.coe_neg] at hl ⊢
    omega
  have h2 := h.2 (-k) hk'
  unfold SubfieldActSubgroupZModModulesData.SubringCondition_6 at h2 ⊢
  have h3 := SubfieldActSubgroupZModModulesData.powBoundInProof_180 h2
  rwa [neg_neg] at h3

def submoduleSubfield_54 (s : Finset ℕ) : VectorModPow p m := ∑ l ∈ s, (basisVec l : VectorModPow p m)

theorem submoduleSubfieldEqOne_2 {s : Finset ℕ} {a : ℕ} (ha : a ∈ s) : (submoduleSubfield_54 s : VectorModPow p m) a = 1 := by
  unfold submoduleSubfield_54
  rw [Finsupp.finset_sum_apply]
  simp [Finsupp.single_apply, ha]

theorem submoduleSubfieldMemSubring_3 (s : Finset ℕ) : (submoduleSubfield_54 s : VectorModPow p m) ∈ subringInProof_85 p m (s : Set ℕ) := by
  unfold submoduleSubfield_54
  exact Submodule.sum_mem _ fun l hl => submoduleSubfieldMemSubring (Finset.mem_coe.2 hl)

theorem submoduleAevalIdentity (s : Finset ℕ) (k : ℕ →₀ ℤ) : X.submoduleInProof_72 k (aevalIdentity_2 (submoduleSubfield_54 s : VectorModPow p m)) := by
  have hB : (aevalIdentity_2 (submoduleSubfield_54 s : VectorModPow p m)).FG := Submodule.fg_span_singleton _
  have hle : aevalIdentity_2 (submoduleSubfield_54 s : VectorModPow p m) ≤ subringInProof_85 p m (s : Set ℕ) :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (submoduleSubfieldMemSubring_3 s)
  induction k using Finsupp.induction_linear with
  | zero =>
    exact SubfieldActSubgroupZModModulesData.submoduleInProof_72.evalDistinct_2 hB (c := 0) (le_trans hle (subringBound_6 fun l _ => by simp))
  | add f g hf hg =>
    have h := SubfieldActSubgroupZModModulesData.submoduleInProof_72.add hf hg
    rwa [← Finsupp.coe_add] at h
  | single a c =>
    by_cases ha : a ∈ s
    · have h1 : X.submoduleInProof_72 (Finsupp.single a (1 : ℤ)) (aevalIdentity_2 (submoduleSubfield_54 s : VectorModPow p m)) :=
        SubfieldActSubgroupZModModulesData.submoduleInProof_72.submoduleInProof_207 hB (X.subringConditionFinsupp (submoduleSubfieldEqOne_2 ha))
      induction c using Int.induction_on with
      | zero => simpa using SubfieldActSubgroupZModModulesData.submoduleInProof_72.evalDistinct_2 hB (w := (0 : ℕ → ℤ)) (c := 0) (le_trans hle (subringBound_6 fun l _ => by simp))
      | succ n ih =>
        have h := SubfieldActSubgroupZModModulesData.submoduleInProof_72.add ih h1
        rwa [← Finsupp.coe_add, ← Finsupp.single_add] at h
      | pred n ih =>
        have h := SubfieldActSubgroupZModModulesData.submoduleInProof_72.add ih (submoduleInProof_658 X h1)
        rwa [← Finsupp.coe_neg, ← Finsupp.coe_add, ← Finsupp.single_neg, ← Finsupp.single_add,
          ← sub_eq_add_neg] at h
    · refine SubfieldActSubgroupZModModulesData.submoduleInProof_72.evalDistinct_2 hB (c := 0) (le_trans hle (subringBound_6 fun l hl => ?_))
      have hla : l ≠ a := fun e => ha (e ▸ Finset.mem_coe.1 hl)
      simp [Finsupp.single_apply, Ne.symm hla]

def mvPolynomialInProof_114 (v : VectorModPow p m) : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m :=
  Finsupp.linearCombination (ZMod (p ^ (m + 1))) fun l => Finsupp.single l (v l)

theorem mvPolynomialEqV (v : VectorModPow p m) : mvPolynomialInProof_114 v (submoduleSubfield_54 v.support) = v := by
  unfold mvPolynomialInProof_114 submoduleSubfield_54
  rw [map_sum]
  simp only [Finsupp.linearCombination_single, one_smul]
  exact Finsupp.sum_single v

theorem mvPolynomialInProof_861 (v : VectorModPow p m) (w : ℕ → ℤ) : SubalgebraEndIdemSupportIdentityData (mvPolynomialInProof_114 v) w w := by
  intro l
  unfold mvPolynomialInProof_114
  rw [Finsupp.linearCombination_single, one_smul]
  exact Finsupp.single_mem_supported _ _ (show l ∈ {l' | w l' = w l} from rfl)

theorem subringConditionAevalIdentity (v : VectorModPow p m) (k : ℕ →₀ ℤ) : X.SubringCondition_6 k (aevalIdentity_2 v) := by
  have h := SubfieldActSubgroupZModModulesData.submoduleInProof_72.map (submoduleAevalIdentity X v.support k) (mvPolynomialInProof_861 v k)
  rw [Submodule.map_span, Set.image_singleton, mvPolynomialEqV] at h
  exact SubfieldActSubgroupZModModulesData.submoduleInProof_72.subringCondition h

theorem powBoundGt_2 (k : ℕ →₀ ℤ) (w : VectorModPow p m) (j : ℕ) : AtTopOfForallCondition (X.powBoundInProof_16 k) p fun _ (_ : Unit) => X.ζ (isHomogeneousMemAlgebraMap w j) := by
  have h := subringConditionAevalIdentity X ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • w) k
  unfold SubfieldActSubgroupZModModulesData.SubringCondition_6 at h
  unfold isHomogeneousMemAlgebraMap
  exact h

end ArtinLSeries.ProjectiveLineCones.SingleNegSingleMemSupportedTheory
