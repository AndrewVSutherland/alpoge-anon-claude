module

public import P.ResidueGeometry.AdaptedBases.FgSpanSingletonIsCompl
public import P.ResidueGeometry.AdaptedBases.SupportedEqSpanSingleCodisjointIff
import P.ResidueGeometry.AdaptedBases.Box

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.MeasureGeLeExpMulMgfCharFunDualTheory
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ} [Fact p.Prime]

abbrev subringInProof_141 (p m : ℕ) : subringInProof_5 p m := isHomogeneousMemAlgebraMap (basisVec 0) m ⊔ isHomogeneousMemAlgebraMap (basisVec 1) 1

theorem subringInProof_167 : (subringInProof_141 p m).FG := (submoduleFgSpanSingleton _ _).sup (submoduleFgSpanSingleton _ _)

omit [Fact p.Prime] in
theorem spanBound_20 (a : VectorModPow p m) (i : ℕ) : isHomogeneousMemAlgebraMap a i ≤ .span _ {a} :=
  Submodule.span_singleton_smul_le _ _ _

omit [Fact p.Prime] in
theorem spanBoundSubmoduleLe {a b : ℕ} (h : a ≠ b) (i : ℕ) : isHomogeneousMemAlgebraMap (basisVec a : VectorModPow p m) i ≤ hyp 1 b :=
  (spanBound_20 _ i).trans <| Submodule.span_le.2 <| Set.singleton_subset_iff.2 <|
    SupportedIUnionMemFrangeTheory.subgroupZModIff_2.2 (Finsupp.single_eq_of_ne' h)

theorem disjointInProof_6 (i i' : ℕ) : Disjoint (isHomogeneousMemAlgebraMap (basisVec 0 : VectorModPow p m) i) (isHomogeneousMemAlgebraMap (basisVec 1) i') :=
  (isComplSpan 1 0).disjoint.mono (spanBound_20 _ i) (spanBoundSubmoduleLe one_ne_zero i')

theorem zModEqSubring_3 :
    isHomogeneousMemAlgebraMap (basisVec 0 : VectorModPow p m) (m + 1) ⊔ isHomogeneousMemAlgebraMap (basisVec 0 + (p ^ m : ZMod (p ^ (m + 1))) • basisVec 1) (m + 1) =
    subringInProof_141 p m ⊔ isHomogeneousMemAlgebraMap (basisVec 0) (m + 1) := by
  rw [subringInProof_141, sup_right_comm, sup_eq_right.2 (powDvdPowZModLe _ m.le_succ), addEqSpan, addEqSpan, isHomogeneousMemAlgebraMap,
    Nat.add_sub_cancel]
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;>
    refine (Submodule.span_singleton_le_iff_mem _ _).2 ?_
  · exact add_mem (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  · exact Submodule.mem_sup.2 ⟨_, neg_mem (Submodule.mem_span_singleton_self _), _,
      Submodule.mem_span_singleton_self _, neg_add_cancel_left _ _⟩

theorem zModEqSubring_2 :
    isHomogeneousMemAlgebraMap (basisVec 0 : VectorModPow p m) (m + 1) ⊓ isHomogeneousMemAlgebraMap (basisVec 0 + (p ^ m : ZMod (p ^ (m + 1))) • basisVec 1) (m + 1) =
    subringInProof_141 p m ⊓ isHomogeneousMemAlgebraMap (basisVec 0) (m + 1) := by
  have e : (p : ZMod (p ^ (m + 1))) • (basisVec 0 + (p : ZMod (p ^ (m + 1))) ^ m • basisVec 1 : VectorModPow p m) =
      (p : ZMod (p ^ (m + 1))) • basisVec 0 := by
    rw [smul_add, smul_smul, ← pow_succ', AddOrderOfCoeIsComplIffTheory.zModEqZero le_rfl, zero_smul, add_zero]
  rw [subringInProof_141, sup_inf_assoc_of_le _ (powDvdPowZModLe _ m.le_succ), (disjointInProof_6 _ _).symm.eq_bot, sup_bot_eq,
    addEqSpan, addEqSpan, isHomogeneousMemAlgebraMap, Nat.add_sub_cancel_left, pow_one]
  refine le_antisymm (fun v ⟨h0, h1⟩ => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2
    ⟨Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), by
      rw [← e]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩)
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 h0
  have h1 := congrArg (· 1) hb
  simp at h1
  obtain ⟨c, rfl⟩ := (AddOrderOfCoeIsComplIffTheory.zModIff_2 le_rfl m a).1
    (AddOrderOfCoeIsComplIffTheory.zModIff_3.2 (by simpa [mul_comm] using h1.symm))
  rw [Nat.add_sub_cancel_left, pow_one, mul_comm, mul_smul, e]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

variable {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} {ζ : subringInProof_5 p m → M.F} (h : SubfieldSubringMassModulesData m κ ζ)
include h

theorem subringIdentity_16 : ζ (isHomogeneousMemAlgebraMap (basisVec 0) m) ⊞₂ ζ (isHomogeneousMemAlgebraMap (basisVec 1) 1) = ζ (subringInProof_141 p m) :=
  h.modHNEq (.inl (submoduleFgSpanSingleton _ _)) (.inl (submoduleFgSpanSingleton _ _)) (disjointInProof_6 _ _)

theorem zModEqSubring :
    ζ (isHomogeneousMemAlgebraMap (basisVec 0) (m + 1)) ⊞₂ ζ (isHomogeneousMemAlgebraMap (basisVec 0 + (p ^ m : ZMod (p ^ (m + 1))) • basisVec 1) (m + 1)) =
    ζ (subringInProof_141 p m) ⊞₂ ζ (isHomogeneousMemAlgebraMap (basisVec 0) (m + 1)) := by
  rw [h.mod _ _ (.inl (submoduleFgSpanSingleton _ _)) (.inl (submoduleFgSpanSingleton _ _)), zModEqSubring_3, zModEqSubring_2,
    ← h.mod _ _ (.inl subringInProof_167) (.inl (submoduleFgSpanSingleton _ _))]

theorem subringInProof_149 {l : ℕ} (hl : l = 0 ∨ l = 1) :
    L2Filtration.PairingsCancelOnSteps (ζ (isHomogeneousMemAlgebraMap (basisVec l) (m + 1))) (ζ (hyp 1 l)) (ζ (subringInProof_141 p m)) := by
  refine h.comapBound (submoduleFgSpanSingleton _ _) (filterUpwardsEventuallyNeAtTop 1 l) (by rw [addEqSpan]; exact isComplSpan 1 l) (.inl subringInProof_167)
    (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  rcases hl with rfl | rfl
  · exact sup_le_sup (le_inf le_sup_left (powDvdPowZModLe _ m.le_succ))
      (le_inf le_sup_right (spanBoundSubmoduleLe one_ne_zero 1))
  · rw [sup_comm (subringInProof_141 p m ⊓ _)]
    exact sup_le_sup (le_inf le_sup_left (spanBoundSubmoduleLe zero_ne_one m))
      (le_inf le_sup_right (powDvdPowZModLe _ (by omega)))

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.MeasureGeLeExpMulMgfCharFunDualTheory
