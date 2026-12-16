module

public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Cone

@[expose] public section

open Filter
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.SupportedIUnionMemFrangeTheory
open ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ}

abbrev co (p m : ℕ) (s : Set ℕ) : subringInProof_5 p m := Finsupp.supported _ _ s

theorem subgroupZModEqFinsupp (a : ℕ) : hyp (1 : stableGLModPow p m) a = co p m {a}ᶜ := by
  rw [co, Finsupp.supported_eq_span_single]; rfl

theorem submoduleIdentity_68 (a : ℕ) : Submodule.span _ {(basisVec a : VectorModPow p m)} = co p m {a} := by
  rw [co, Finsupp.supported_eq_span_single, Set.image_singleton]

theorem subgroupZModIff_2 {a : ℕ} {v : VectorModPow p m} : v ∈ hyp (1 : stableGLModPow p m) a ↔ v a = 0 := by
  simp [subgroupZModEqFinsupp, Finsupp.mem_supported']

theorem finsuppSupportedEqSpanSingle (s : Finset ℕ) : (co p m s).FG := by
  rw [co, Finsupp.supported_eq_span_single]
  exact Submodule.fg_span (s.finite_toSet.image _)

theorem cofiniteEqAtTopSubset {s : Set ℕ} (hs : sᶜ.Finite) : AtTopCondition_4 (co p m s) := by
  rw [AtTopCondition_4, ← Nat.cofinite_eq_atTop]
  exact mem_of_superset hs.compl_mem_cofinite fun l hl =>
    show basisVec l ∈ co p m s from Finsupp.single_mem_supported _ _ (by simpa using hl)

theorem isComplInProof_2 (s : Set ℕ) : IsCompl (co p m s) (co p m sᶜ) :=
  ⟨Finsupp.disjoint_supported_supported disjoint_compl_right, codisjoint_iff.2 (by
    rw [co, co, ← Finsupp.supported_union, Set.union_compl_self, Finsupp.supported_univ])⟩

theorem isComplSubmodule {a : ℕ} {v : VectorModPow p m} (h : v a = 1) :
    IsCompl (Submodule.span _ {v}) (hyp (1 : stableGLModPow p m) a) := by
  refine ⟨Submodule.disjoint_def.2 fun w hw hw' => ?_,
    codisjoint_iff.2 (eq_top_iff.2 fun w _ => ?_)⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    simp [(by simpa [h] using subgroupZModIff_2.1 hw' : c = 0)]
  · exact Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton.2 ⟨w a, rfl⟩, _,
      subgroupZModIff_2.2 (by simp [h]), add_sub_cancel _ w⟩

theorem subgroupZMod_11 (a : ℕ) : AtTopCondition_4 (hyp (1 : stableGLModPow p m) a) :=
  subgroupZModEqFinsupp a ▸ cofiniteEqAtTopSubset (by simp)

def adjoinEqTop (k : ℕ →₀ ℤ) (c : ℤ) : ℕ →₀ ℤ :=
  k.mapRange (fun z => if z = c ∧ z ≠ 0 then 1 else 0) (by simp)

theorem valueEqZero_113 (k : ℕ →₀ ℤ) : adjoinEqTop k 0 = 0 := by
  ext; simp [adjoinEqTop]

theorem finsuppMapRangeApplyEq (k : ℕ →₀ ℤ) {c : ℤ} (hc : c ≠ 0) (l : ℕ) :
    adjoinEqTop k c l = if k l = c then 1 else 0 := by
  by_cases h : k l = c <;> simp [adjoinEqTop, h, hc]

theorem sumEqCountP (k : ℕ →₀ ℤ) {s : Finset ℤ} (hs : k.frange ⊆ s) : ∑ c ∈ s, c • adjoinEqTop k c = k := by
  ext l
  rw [Finsupp.finset_sum_apply]
  by_cases h0 : k l = 0
  · exact (Finset.sum_eq_zero fun c _ => by simp [adjoinEqTop, h0]).trans h0.symm
  · rw [Finset.sum_eq_single_of_mem (k l) (hs (Finsupp.mem_frange.2 ⟨h0, l, rfl⟩))
      fun c _ hc => by simp [adjoinEqTop, Ne.symm hc]]
    simp [adjoinEqTop, h0]

theorem finsuppSupportedIUnionNe (k : ℕ →₀ ℤ) (c : ℤ) :
    co p m {l | k l = c}ᶜ = ⨆ c' : {c' // c' ≠ c}, co p m {l | k l = c'} := by
  rw [← Finsupp.supported_iUnion]; congr; ext; simp

theorem nIdentity_14 {k : ℕ →₀ ℤ} {N : subringInProof_5 p m} (e : N = ⨆ c, N ⊓ co p m {l | k l = c}) (c : ℤ) :
    N = N ⊓ co p m {l | k l = c} ⊔ N ⊓ co p m {l | k l = c}ᶜ := by
  refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  conv_lhs => rw [e]
  refine iSup_le fun c' => ?_
  rcases eq_or_ne c' c with rfl | h
  · exact le_sup_left
  · exact le_sup_of_le_right (inf_le_inf_left _
      (Finsupp.supported_mono fun _ hl => Eq.trans_ne hl h))

end ArithmeticProofFramework.PrimePowerModules.SupportedIUnionMemFrangeTheory
