module
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Matrix
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixBound
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.BinaryForms
open RadialMetricAction
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

section Res
variable (A B : M.Sub Unit) (h : B ≤ A)

theorem submoduleSystemIff_7 (S : M.Sub Unit) (x : Unit × Unit → M.W) :
    x ∈ SubmoduleSystem.submoduleInProof_129 A B (finrankBound A B h Unit S).1 ↔ (fun i => x (i, ())) ∈ (S ⊓ A ⊔ B).1 :=
  ((subgroupEquivEqApp A B h).choose_spec Unit S x).trans (by rw [uIdentity, uIdentity])
theorem finrankBoundIdentity_12 (S : M.Sub Unit) : finrankBound A B h Unit (S ⊓ A) = finrankBound A B h Unit S :=
  CompleteMeasuredSubmoduleSystem.injectiveGtCommute (SubmoduleSystem.Sub.ext fun x => ((submoduleSystemIff_7 A B h _ x).trans
    (by rw [inf_assoc, inf_idem])).trans (submoduleSystemIff_7 A B h S x).symm)
theorem finrankBoundEqTop_2 : finrankBound A B h Unit ⊤ = ⊤ := by rw [isLocalRingIffValuation_2]; exact FiniteMassSubmoduleSystem.topIdentity_6 h Unit
theorem finrankBoundEqBot : finrankBound A B h Unit ⊥ = ⊥ := by rw [isLocalRingIffValuation_2]; exact FiniteMassSubmoduleSystem.botIdentity_5 h Unit
theorem stepEqFinrankBound (x : M.F) (a : ℝ) : (constantCoeffMemRange A B h x).step a = finrankBound A B h Unit (x.step a) := IsL2Filtration.stepEqApp _ a
theorem lowInProof_6 {x : M.F} {R : ℝ} (hx : x.LowStepFtopData R) : (constantCoeffMemRange A B h x).LowStepFtopData R :=
  ⟨fun a ha => by rw [stepEqFinrankBound, hx.low a ha, finrankBoundEqTop_2],
    fun a ha => by rw [stepEqFinrankBound, hx.high a ha, finrankBoundEqBot]⟩
end Res

section Chain
variable (C : M.SubAntiAntitoneCastSuccLeSuccData)

theorem submoduleSystemIffCastSucc (S : M.Sub Unit) (x : Unit × Unit × Fin C.n → M.W) :
    x ∈ SubmoduleSystem.submoduleInProof_129 _ _ (C.subInProof_32 Unit S).1 ↔
      ∀ j, (fun i => x (i, (), j)) ∈ (S ⊓ C.c j.castSucc ⊔ C.c j.succ).1 :=
  ((C.submoduleSystemIff_2 Unit).choose_spec.2.2 S x).trans (by simp only [SubmoduleSystem.Sub.nIdentity])
def residueDistinct (K : Type) [Field K] {n : ℕ} (j : Fin n) : Matrix (Unit × Fin n) Unit K :=
  fun q _ => if q.2 = j then 1 else 0
theorem arithmeticActionIdentity_133 {n : ℕ} (j : Fin n) (y : Unit → M.W) (q : Unit × Fin n) :
    arithmeticAction M.W (residueDistinct K j) y q = if q.2 = j then y () else 0 := by
  by_cases hq : q.2 = j <;> simp [arithmeticActionEqSum, residueDistinct, hq]
theorem castSuccIffApp : ∃ ρ : ∀ j : Fin C.n, AppSubMatrixAppData (sNeMass (C.c j.castSucc) ⊥ bot_le) C.grImpl, ∀ S H,
    C.subInProof_32 Unit S ≤ H ↔ ∀ j, (ρ j).app Unit (finrankBound (C.c j.castSucc) ⊥ bot_le Unit S) ≤ H := by
  have hA : ∀ j : Fin C.n, (C.c j.castSucc).map (residueDistinct K j) ≤ SubmoduleSystem.Sub.pi fun j => C.c j.castSucc := by
    rintro j _ ⟨y, hy, rfl⟩; refine SubmoduleSystem.Sub.submoduleSystemIff.2 fun j' => ?_
    by_cases hj : j' = j
    · subst hj; simpa [arithmeticActionIdentity_133] using hy
    · simp only [arithmeticActionIdentity_133, hj, ↓reduceIte]; exact Submodule.zero_mem _
  have hB : ∀ j : Fin C.n, (⊥ : M.Sub Unit).map (residueDistinct K j) ≤ SubmoduleSystem.Sub.pi fun j => C.c j.succ := by
    rintro j _ ⟨y, hy, rfl⟩; obtain rfl : y = 0 := (Submodule.mem_bot K).1 hy
    rw [map_zero]; exact Submodule.zero_mem _
  choose ρ hρ using fun j => submoduleSystemIff_3 bot_le C.submoduleSystemBound (residueDistinct K j) (hA j) (hB j)
  refine ⟨ρ, fun S H => ⟨fun hCoeffInProof_8 j => le_trans (submoduleSystemIff_4.1 fun x hx => ?_) hCoeffInProof_8, fun hH => ?_⟩⟩
  · obtain ⟨y, hy, hxy⟩ := (hρ j _ x).1 hx
    have hy' := sup_bot_eq (S ⊓ _) ▸ (submoduleSystemIff_7 _ _ _ S y).1 hy
    refine (submoduleSystemIffCastSucc C S x).2 fun j' => ?_
    have hd := SubmoduleSystem.Sub.submoduleSystemIff.1 hxy j'
    by_cases hj : j' = j
    · subst hj
      have e : (fun i => x (i, (), j')) = (fun i => y (i, ())) + fun i =>
          ((fun k => x ((), k)) - arithmeticAction M.W (residueDistinct K j') fun k => y ((), k)) (i, j') := by
        funext i; simp [arithmeticActionIdentity_133]
      exact e ▸ Submodule.add_mem_sup hy' hd
    · exact Submodule.mem_sup_right (by simpa [arithmeticActionIdentity_133, hj] using hd)
  · refine submoduleSystemIff_4.1 fun x hx => ?_
    choose a ha b hb e using fun j => Submodule.mem_sup.1 ((submoduleSystemIffCastSucc C S x).1 hx j)
    have iteratedPreimage : ∀ j, (fun q : Unit × Unit × Fin C.n => if q.2.2 = j then x q else 0) ∈
        SubmoduleSystem.submoduleInProof_129 _ _ H.1 := by
      intro j; refine submoduleSystemIff_4.2 (hH j) ((hρ j _ _).2 ⟨fun p => a j p.1,
        (submoduleSystemIff_7 _ _ _ S _).2 (Submodule.mem_sup_left (ha j)), SubmoduleSystem.Sub.submoduleSystemIff.2 fun j' => ?_⟩)
      by_cases hj : j' = j
      · subst hj
        convert hb j' using 1
        funext i; simp only [arithmeticActionIdentity_133, Pi.sub_apply, ↓reduceIte]
        rw [← congrFun (e j') i, Pi.add_apply]; abel
      · simp only [arithmeticActionIdentity_133, hj, ↓reduceIte, Pi.sub_apply, sub_zero]; exact Submodule.zero_mem _
    have hsum : x = ∑ j, fun q : Unit × Unit × Fin C.n => if q.2.2 = j then x q else 0 := by
      funext q; simp [Finset.sum_apply]
    exact hsum ▸ Submodule.sum_mem _ fun j _ => iteratedPreimage j
end Chain

end ArithmeticProofFramework.BinaryForms
