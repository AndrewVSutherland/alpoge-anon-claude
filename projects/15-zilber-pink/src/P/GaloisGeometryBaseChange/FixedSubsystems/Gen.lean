module
public import P.GaloisGeometryBaseChange.FixedSubsystems.SubCondition
import P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData
import P.Framework.SubmoduleSystems.L2Filtrations.TopComapBoundConstData
import P.Framework.SubmoduleSystems.L2Filtrations.CompStep
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubmoduleSystemSInf
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace PowersetMonoImage2SubsetTheory_2

variable {X : Type*} [CompleteRankLattice X]

def gen (C : Set X) : ℕ → Set X
  | 0 => {⊤, ⊥}
  | n + 1 => sInf '' 𝒫 (sSup '' 𝒫 Set.image2 (· ⊓ ·) C (gen C n))

theorem genInProof_8 {C : Set X} (hC : C.Finite) : ∀ n, (gen C n).Finite
  | 0 => ((Set.finite_singleton _).insert _)
  | n + 1 => (((hC.image2 _ (genInProof_8 hC n)).powerset.image _).powerset.image _)

theorem genInclusion {𝒟 C : Set X} (hCf : C.Finite) (hC : C ⊆ 𝒟) (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟)
    (inf : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊓ b ∈ 𝒟) (sup : ∀ s : Set X, s.Finite → s ⊆ 𝒟 → sSup s ∈ 𝒟)
    (sInfEqVanishingIdeal : ∀ s : Set X, s.Finite → s ⊆ 𝒟 → sInf s ∈ 𝒟) : ∀ n, gen C n ⊆ 𝒟
  | 0 => by
    rintro _ (rfl | rfl)
    · exact top
    · exact bot
  | n + 1 => by
    have h2 : Set.image2 (· ⊓ ·) C (gen C n) ⊆ 𝒟 := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact inf a (hC ha) b (genInclusion hCf hC top bot inf sup sInfEqVanishingIdeal n hb)
    have f2 := hCf.image2 (· ⊓ ·) (genInProof_8 hCf n)
    have h1 : sSup '' 𝒫 Set.image2 (· ⊓ ·) C (gen C n) ⊆ 𝒟 := by
      rintro _ ⟨t, ht, rfl⟩
      exact sup t (f2.subset ht) (fun x hx => h2 (ht hx))
    have f1 := f2.powerset.image sSup
    rintro _ ⟨s, hs, rfl⟩
    exact sInfEqVanishingIdeal s (f1.subset hs) (fun x hx => h1 (hs hx))

theorem foldrMemGen {C : Set X} :
    ∀ (l : List (L2Filtration X)), (∀ x ∈ l, Set.range x.step ⊆ C) → ∀ a : ℝ,
      (l.foldr (· ⊞₂ ·) 0).step a ∈ gen C l.length
  | [], _, a => by
    rw [List.foldr_nil, L2Filtration.stepEqBot]
    split_ifs <;> simp [gen]
  | x :: l, hl, a => by
    have ih := foldrMemGen l (fun y hy => hl y (List.mem_cons_of_mem x hy))
    have hr : Set.range (l.foldr (· ⊞₂ ·) 0).step ⊆ gen C l.length := by
      rintro _ ⟨b, rfl⟩
      exact ih b
    have hx : Set.range x.step ⊆ C := hl x List.mem_cons_self
    have hm := L2Filtration.stepMemSInf x (l.foldr (· ⊞₂ ·) 0) a
    rw [List.foldr_cons, List.length_cons]
    exact Set.image_mono (Set.powerset_mono.2 (Set.image_mono (Set.powerset_mono.2
      (Set.image2_subset hx hr)))) hm

theorem rangeSubsetInsert (c : ℝ≥0) (S : X) :
    Set.range (c • L2Filtration.ofLatticeElement S).step ⊆ insert ⊤ (insert ⊥ {S}) := by
  rintro _ ⟨b, rfl⟩
  by_cases hc : c = 0
  · rw [hc, L2Filtration.arithmeticActionLeftMulMatrix, L2Filtration.evalIffEqConst, ← L2Filtration.constIdentity_2, L2Filtration.stepEqBot]
    split_ifs <;> simp
  · rw [L2Filtration.stepBoundInProof hc, L2Filtration.stepEqBot_2]
    split_ifs <;> simp

end PowersetMonoImage2SubsetTheory_2

namespace PowersetMonoImage2SubsetTheory
open Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem valuationDistinct_4 {k : ℕ} (T : Fin k → h.W.M.Sub Unit) (hT : ∀ j, h.W.IsStepGenerated (T j)) :
    ∃ F : Finset (h.W.M.Sub Unit), (∀ U ∈ F, h.W.IsStepGenerated U) ∧
      ∀ (c : Fin k → ℝ≥0) (a : ℝ), (boxSum Finset.univ fun j => c j • L2Filtration.ofLatticeElement (T j)).step a ∈ F := by
  classical
  set C : Set (h.W.M.Sub Unit) := insert ⊤ (insert ⊥ (Set.range T)) with hCdef
  have hCf : C.Finite := ((Set.finite_range T).insert _).insert _
  have top : h.W.IsStepGenerated (⊤ : h.W.M.Sub Unit) := SubmoduleSystem.GeneratedBy.gen h.W.subMembership_2
  have hsub : PowersetMonoImage2SubsetTheory_2.gen C k ⊆ {U | h.W.IsStepGenerated U} := by
    refine PowersetMonoImage2SubsetTheory_2.genInclusion hCf ?_ top (SubmoduleSystem.GeneratedBy.bot Unit)
      (fun _ ha _ hb => SubmoduleSystem.GeneratedBy.inf ha hb) (fun s hs hs' => FiniteMassSubmoduleSystem.submoduleSystemSSup hs hs')
      (fun s hs hs' => FiniteMassSubmoduleSystem.submoduleSystemSInf hs hs') k
    rintro _ (rfl | rfl | ⟨j, rfl⟩)
    · exact top
    · exact SubmoduleSystem.GeneratedBy.bot Unit
    · exact hT j
  refine ⟨(PowersetMonoImage2SubsetTheory_2.genInProof_8 hCf k).toFinset, fun U hU => hsub ((Set.Finite.mem_toFinset _).1 hU),
    fun c a => ?_⟩
  rw [Set.Finite.mem_toFinset]
  have hl : ∀ x ∈ (Finset.univ.toList.map fun j => c j • L2Filtration.ofLatticeElement (T j)), Set.range x.step ⊆ C := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    refine (PowersetMonoImage2SubsetTheory_2.rangeSubsetInsert (c j) (T j)).trans ?_
    rintro _ (rfl | rfl | rfl)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  have key := PowersetMonoImage2SubsetTheory_2.foldrMemGen _ hl a
  have hlen : (Finset.univ.toList.map fun j => c j • L2Filtration.ofLatticeElement (T j)).length = k := by simp
  rw [hlen] at key
  exact key

end PowersetMonoImage2SubsetTheory

end ZeroFreeHalfPlane.Field
