module
public import P.GaloisPrimeEstimates.PiecewiseProfileBounds.HFFinCases
public import P.GaloisPrimeEstimates.PrimeFamilies.FamilyConditionDrop
public import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
namespace LocHeadConsTheory

def toFunInl : Fin 2 ≃ Unit ⊕ Unit where
  toFun i := if i = 0 then Sum.inl () else Sum.inr ()
  invFun := Sum.elim (fun _ => 0) fun _ => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ <;> rfl

theorem notNonemptyIffEqEmptySumEmpty_2 (w : PairMemDomUpperData) {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ} {V : Fin 2 → MixedSampleSpace → ℤ}
    {q HsImpl : ℕ} [NeZero q] (hR : SubmoduleZModCondition_3 ω S n V q HsImpl) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    MeasurableConditionCondition_3 w ω S G n V q := by
  obtain ⟨⟨U, hU, hV0⟩, ⟨g, hg0, hg1⟩, primeInProof_32⟩ := hR
  intro a c B e ha hc haS hca hB he h
  obtain ⟨hS, hSLeSubmoduleCompletion, hLogLeS_2, hΛ⟩ := id hreg
  have hNeInProof : ω.S.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    have h1 := ω.expLeAdd
    rw [hem, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P₀, hP₀⟩ := hNeInProof
  have hSumNonnegIdentity_6 : HsImpl ≠ 0 := by
    rintro rfl
    exact (primeInProof_32 P₀ hP₀).1 (dvd_zero _)
  have hLocEqBy_2 : Loc (V 0) := by
    rw [hV0]
    exact hU.1.comp fun x => (x.val : ℤ)
  have hLocEqBy_3 : Loc (V 1) := by
    have hL := ((hLocEqBy_2.locInProof g).evalEqZero hLocEqBy_2).comp fun p : ℤ × ℤ => (p.1 - p.2) / (HsImpl : ℤ)
    convert hL using 1
    funext o
    have h1 := congrFun hg0 o
    simp only [Function.comp_apply, pairVariables] at h1 ⊢
    rw [h1, add_sub_cancel_left, Int.mul_ediv_cancel_left _ (by exact_mod_cast hSumNonnegIdentity_6)]
  have hcSImpl : ∀ m μ, ((c m μ : ℝ≥0) : ℝ) ≤ S := fun m μ => (NNReal.coe_le_coe.2 (hca m μ)).trans (haS m μ)
  have hab : ∀ α, MeasurableCondition n (![a, c] α) := by
    intro α
    fin_cases α
    · exact ha
    · exact hc
  have hbdImpl : ∀ α m μ, ((![a, c] α m μ : ℝ≥0) : ℝ) ≤ S := by
    intro α m μ
    fin_cases α
    · exact haS m μ
    · exact hcSImpl m μ
  have hst : MeasurableConditionCardCondition ω S n (fun _ => ![a, c]) :=
    ⟨fun P _ => ⟨hab, hbdImpl⟩, by norm_num <;> linarith, hn⟩
  have hreImpl := PairMemDomUpperData.FamilyCondition.reindexImpl hst h toFunInl
  have hfam : (fun P => (fun _ : Nat.Primes => ![a, c]) P ∘ toFunInl.symm) =
      fun _ => Sum.elim (fun _ : Unit => a) fun _ : Unit => c := by
    funext P x
    rcases x with ⟨⟩ | ⟨⟩ <;> rfl
  have hvar : V ∘ toFunInl.symm = Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1 := by
    funext x
    rcases x with ⟨⟩ | ⟨⟩ <;> rfl
  rw [hfam, hvar] at hreImpl
  have pairInProof_27 : ∀ P ∈ ω.S, ∃ E : Fin 2 → MixedSampleSpace → ZMod ((P : ℕ) ^ n), SubmoduleCondition_2 (rankLeMinpoly S) E V ∧ Indep (E 1) (pairVariables (V 0) (E 0)) :=
    fun P hP => (primeInProof_32 P hP).2
  have hcoord : ∀ {m : ℕ} [NeZero m] {E : Fin 2 → MixedSampleSpace → ZMod m}, (IsUniformLocal fun o α => E α o) →
      IsUniformLocal (E 0) ∧ IsUniformLocal (E 1) := by
    intro m _ E hE
    have h1 := hE.comp (uniqueApplySymmApply (piFinTwoEquiv fun _ => ZMod m))
    have h2 : IsUniformLocal (pairVariables (E 0) (E 1)) := by
      convert h1 using 1
      funext o
      rfl
    exact ⟨(indepIff.1 h2).1, (indepIff.1 h2).2.1⟩
  have honeImpl : ∀ {m : ℕ} [NeZero m] {Z : MixedSampleSpace → ZMod m}, IsUniformLocal Z → IsUniformLocal fun o (_ : Unit) => Z o := by
    intro m _ Z hZImpl
    exact hZImpl.comp (uniqueApplySymmApply (Equiv.funUnique Unit (ZMod m)).symm)
  have coeffInProof_52 : lamInProof ω S n (fun _ => Sum.elim (fun _ : Unit => a) fun _ : Unit => c)
      (Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1) := by
    refine ⟨fun x => by rcases x with ⟨⟩ | ⟨⟩; exacts [hLocEqBy_2, hLocEqBy_3], by norm_num <;> linarith, fun P hP => ?_⟩
    obtain ⟨E, hE, -⟩ := pairInProof_27 P hP
    refine ⟨fun x => by rcases x with ⟨⟩ | ⟨⟩; exacts [ha, hc],
      fun x m μ => by rcases x with ⟨⟩ | ⟨⟩; exacts [haS m μ, hcSImpl m μ], hn P hP,
      Sum.elim (fun _ => E 0) (fun _ => E 1), ?_, ?_⟩
    · have h1 := hE.1.comp (uniqueApplySymmApply (toFunInl.arrowCongr (Equiv.refl (ZMod ((P : ℕ) ^ n)))))
      convert h1 using 1
      funext o x
      rcases x with ⟨⟩ | ⟨⟩ <;> rfl
    · intro x
      rcases x with ⟨⟩ | ⟨⟩
      · exact hE.2 0
      · exact hE.2 1
  have hsub : lamInProof ω S n (fun _ _ => a) fun _ : Unit => V 0 := by
    refine ⟨fun _ => hLocEqBy_2, by norm_num <;> linarith, fun P hP => ?_⟩
    obtain ⟨E, hE, -⟩ := pairInProof_27 P hP
    exact ⟨fun _ => ha, fun _ m μ => haS m μ, hn P hP, fun _ => E 0, honeImpl (hcoord hE.1).1, fun _ => hE.2 0⟩
  have hind : ∀ P ∈ ω.S, ∃ (E : Unit → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (E' : Unit → MixedSampleSpace → ZMod ((P : ℕ) ^ n)),
      SubmoduleCondition_2 (rankLeMinpoly S) (Sum.elim E E') (Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1) ∧
        Indep (fun o α => E' α o) (pairVariables (fun o (α : Unit) => (fun _ : Unit => V 0) α o) fun o α => E α o) := by
    intro P hP
    obtain ⟨E, hE, hI⟩ := pairInProof_27 P hP
    refine ⟨fun _ => E 0, fun _ => E 1, ⟨?_, ?_⟩, ?_⟩
    · have h1 := hE.1.comp (uniqueApplySymmApply (toFunInl.arrowCongr (Equiv.refl (ZMod ((P : ℕ) ^ n)))))
      convert h1 using 1
      funext o x
      rcases x with ⟨⟩ | ⟨⟩ <;> rfl
    · intro x
      rcases x with ⟨⟩ | ⟨⟩
      · exact hE.2 0
      · exact hE.2 1
    · exact hI.mono (dependsOnGt (E 1) fun x _ => x)
        (dependsOnGt (pairVariables (V 0) (E 0)) fun p => ((fun _ => p.1 : Unit → ℤ), (fun _ => p.2 : Unit → ZMod _)))
  have hdrop := PairMemDomUpperData.FamilyCondition.drop hreg coeffInProof_52 hsub hind
    (by have := pow_nonneg (by linarith : (0 : ℝ) ≤ S) 50; linarith) (by linarith) hreImpl
  have hX : IsUniformLocal fun o (_ : Unit) => U o := honeImpl hU
  have hArrowCongr : (fun _ : Unit => V 0) = fun α : Unit => lieLeNorm ((fun _ : Unit => U) α) := by
    funext _
    exact hV0
  rw [hArrowCongr] at hdrop
  have hPrimesGt : MeasurableConditionCardCondition ω S n (fun _ _ => a : Nat.Primes → Unit → ℕ → ℝ → ℝ≥0) :=
    ⟨fun P _ => ⟨fun _ => ha, fun _ m μ => haS m μ⟩, by norm_num <;> linarith, hn⟩
  exact PairMemDomUpperData.hXConj hPrimesGt hX hdrop

end LocHeadConsTheory
end ZeroFreeHalfPlane
