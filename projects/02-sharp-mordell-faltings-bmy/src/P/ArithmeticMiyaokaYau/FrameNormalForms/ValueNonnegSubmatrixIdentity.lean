import P.ArithmeticMiyaokaYau.FrameNormalForms.HeightTransfer

noncomputable section

namespace Arithmetic.Parshin.SpecialisationHeights.CoeSortMemMulTheory

open Filter
open scoped Pointwise

variable {K : Type} (τ : IsCompactContDiffCondition K)

theorem valueNonneg_251 (S : Finset K) : 0 ≤ τ.submoduleEqTop S := by
  unfold IsCompactContDiffCondition.submoduleEqTop
  exact Real.iSup_nonneg fun _ => τ.v.nonneg _

theorem unfoldLeCiSupLe {S : Finset K} {a : K} (ha : a ∈ S) : τ.v (τ.φ a) ≤ τ.submoduleEqTop S := by
  unfold IsCompactContDiffCondition.submoduleEqTop
  exact le_ciSup (f := fun b : S => τ.v (τ.φ b)) (Set.finite_range _).bddAbove ⟨a, ha⟩

theorem degBoundInProof {S : Finset K} {c : ℝ} (hc : 0 ≤ c) (h : ∀ a ∈ S, τ.v (τ.φ a) ≤ c) : τ.submoduleEqTop S ≤ c := by
  unfold IsCompactContDiffCondition.submoduleEqTop
  exact Real.iSup_le (fun a => h a a.2) hc

theorem emptyEqZero_7 : τ.submoduleEqTop ∅ = 0 :=
  le_antisymm (degBoundInProof τ le_rfl fun a ha => absurd ha (Finset.notMem_empty a)) (valueNonneg_251 τ _)

theorem submatrixIdentity_5 {S : Finset K} (hS : S.Nonempty) : ∃ a ∈ S, τ.submoduleEqTop S = τ.v (τ.φ a) := by
  have : Nonempty S := hS.coe_sort
  obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := fun b : S => τ.v (τ.φ b))
  exact ⟨a, a.2, ha.symm⟩

theorem unionEqMax [DecidableEq K] (S T : Finset K) : τ.submoduleEqTop (S ∪ T) = max (τ.submoduleEqTop S) (τ.submoduleEqTop T) := by
  apply le_antisymm
  · refine degBoundInProof τ ((valueNonneg_251 τ S).trans (le_max_left _ _)) fun a ha => ?_
    rcases Finset.mem_union.mp ha with h | h
    · exact (unfoldLeCiSupLe τ h).trans (le_max_left _ _)
    · exact (unfoldLeCiSupLe τ h).trans (le_max_right _ _)
  · exact max_le (degBoundInProof τ (valueNonneg_251 τ _) fun a ha => unfoldLeCiSupLe τ (Finset.mem_union_left T ha))
      (degBoundInProof τ (valueNonneg_251 τ _) fun a ha => unfoldLeCiSupLe τ (Finset.mem_union_right S ha))

theorem leAntisymmDegBoundEq (a : K) : τ.submoduleEqTop {a} = τ.v (τ.φ a) :=
  le_antisymm (degBoundInProof τ (τ.v.nonneg _) fun b hb => by rw [Finset.mem_singleton.mp hb])
    (unfoldLeCiSupLe τ (Finset.mem_singleton_self a))

theorem supIdentity_4 [Field K] [DecidableEq K] {S T : Finset K}
    (hm : ∀ a ∈ S, ∀ b ∈ T, τ.φ (a * b) = τ.φ a * τ.φ b) : τ.submoduleEqTop (S * T) = τ.submoduleEqTop S * τ.submoduleEqTop T := by
  apply le_antisymm
  · refine degBoundInProof τ (mul_nonneg (valueNonneg_251 τ S) (valueNonneg_251 τ T)) fun c hc => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hc
    rw [hm a ha b hb, map_mul]
    exact mul_le_mul (unfoldLeCiSupLe τ ha) (unfoldLeCiSupLe τ hb) (τ.v.nonneg _) (valueNonneg_251 τ S)
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [emptyEqZero_7, zero_mul]
      exact valueNonneg_251 τ _
    rcases T.eq_empty_or_nonempty with rfl | hT
    · rw [emptyEqZero_7, mul_zero]
      exact valueNonneg_251 τ _
    obtain ⟨a, ha, singleIdentity⟩ := submatrixIdentity_5 τ hS
    obtain ⟨b, hb, evalIdentity⟩ := submatrixIdentity_5 τ hT
    rw [singleIdentity, evalIdentity, ← map_mul, ← hm a ha b hb]
    exact unfoldLeCiSupLe τ (Finset.mul_mem_mul ha hb)

theorem linearIndependentIff_3 [Field K] {S : Finset K} (h0 : τ.φ 0 = 0) (hNeInProof : ∀ a ∈ S, a ≠ 0 → τ.φ a ≠ 0) :
    0 < τ.submoduleEqTop S ↔ ∃ a ∈ S, a ≠ 0 := by
  constructor
  · intro hpos
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [emptyEqZero_7] at hpos
      exact absurd hpos (lt_irrefl 0)
    obtain ⟨a, ha, singleIdentity⟩ := submatrixIdentity_5 τ hS
    refine ⟨a, ha, fun h => ?_⟩
    rw [singleIdentity, h, h0, map_zero] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨a, ha, ha0⟩
    exact (τ.v.pos (hNeInProof a ha ha0)).trans_le (unfoldLeCiSupLe τ ha)

theorem searchProcedureMvPolynomial [Field K] (S T : Finset K) :
    ∀ᶠ τ in gen K, ∀ a ∈ S, ∀ b ∈ T, τ.φ (a * b) = τ.φ a * τ.φ b := by
  rw [eventually_all_finset]
  intro a _
  rw [eventually_all_finset]
  intro b _
  exact genGt.mul a b

theorem valueNeZero_167 [Field K] (S : Finset K) : ∀ᶠ τ in gen K, ∀ a ∈ S, a ≠ 0 → τ.φ a ≠ 0 := by
  rw [eventually_all_finset]
  intro a _
  by_cases ha : a = 0
  · exact .of_forall fun _ h => absurd ha h
  · exact (genGt.lamNeZero ha).mono fun _ h _ => h

end Arithmetic.Parshin.SpecialisationHeights.CoeSortMemMulTheory

namespace Arithmetic.Parshin.SpecialisationHeights

open Filter
open scoped Classical Pointwise

theorem valueNonnegSubmatrixIdentity : ValValuationConditionCondition := by
  intro K _ S T
  refine ⟨fun τ => ⟨CoeSortMemMulTheory.valueNonneg_251 τ S, CoeSortMemMulTheory.unionEqMax τ S T,
    fun a ha => CoeSortMemMulTheory.unfoldLeCiSupLe τ ha, CoeSortMemMulTheory.leAntisymmDegBoundEq τ, CoeSortMemMulTheory.submatrixIdentity_5 τ⟩, ?_⟩
  filter_upwards [CoeSortMemMulTheory.searchProcedureMvPolynomial S T, genGt.aevalIff, CoeSortMemMulTheory.valueNeZero_167 S] with τ hm h0 hNeInProof
  exact ⟨CoeSortMemMulTheory.supIdentity_4 τ hm, CoeSortMemMulTheory.linearIndependentIff_3 τ h0 hNeInProof⟩

end Arithmetic.Parshin.SpecialisationHeights
