module
public import P.GaloisPrimeEstimates.PiecewiseProfileBounds.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ProfileRealization.FamilyConditionDrop
public import P.GaloisPrimeEstimates.ProfileRealization.Reindex3
public import P.GaloisPrimeEstimates.PiecewiseProfileBounds.ToFunInl
public import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory ZeroFreeHalfPlane.Field
namespace LocHeadConsTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem notNonemptyIffEqEmptySumEmpty_2 (w : PairMemDomUpperData L) {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ}
    {V : Fin 2 → MixedSampleSpace → 𝓞 L} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (hR : w.SubmoduleZModCondition_3 ω S n V β q)
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    w.MeasurableConditionCondition_3 ω S G n V β q := by
  obtain ⟨hloc, ⟨U, hU, hV0⟩, -, primeInProof_32⟩ := hR
  intro a c B e ha hc haS hca hB he h
  obtain ⟨hQ, hω, -⟩ := id hreg
  obtain ⟨hS, hSLeSubmoduleCompletion, hLogLeS_2, hΛ⟩ := id hQ
  have hLocEqBy_2 : Loc (V 0) := hloc 0
  have hLocEqBy_3 : Loc (V 1) := hloc 1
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
  have hreImpl := PairMemDomUpperData.FamilyCondition.reindexImpl hst h ZeroFreeHalfPlane.LocHeadConsTheory.toFunInl
  have hfam : (fun P => (fun _ : Nat.Primes => ![a, c]) P ∘ ZeroFreeHalfPlane.LocHeadConsTheory.toFunInl.symm) =
      fun _ => Sum.elim (fun _ : Unit => a) fun _ : Unit => c := by
    funext P x
    rcases x with ⟨⟩ | ⟨⟩ <;> rfl
  have hvar : V ∘ ZeroFreeHalfPlane.LocHeadConsTheory.toFunInl.symm = Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1 := by
    funext x
    rcases x with ⟨⟩ | ⟨⟩ <;> rfl
  rw [hfam, hvar] at hreImpl
  have hcoord : ∀ {m : ℕ} [NeZero m] {E : Fin 2 → MixedSampleSpace → ZMod m}, (IsUniformLocal fun o α => E α o) →
      IsUniformLocal (E 0) ∧ IsUniformLocal (E 1) := by
    intro m _ E hE
    have h1 := hE.comp (uniqueApplySymmApply (piFinTwoEquiv fun _ => ZMod m))
    have h2 : IsUniformLocal (pairVariables (E 0) (E 1)) := by
      convert h1 using 1
      funext o
      rfl
    exact ⟨(indepIff.1 h2).1, (indepIff.1 h2).2.1⟩
  have honeImpl : ∀ {Γ : Type} [Fintype Γ] {Z : MixedSampleSpace → Γ}, IsUniformLocal Z → IsUniformLocal fun o (_ : Unit) => Z o := by
    intro Γ _ Z hZImpl
    exact hZImpl.comp (uniqueApplySymmApply (Equiv.funUnique Unit Γ).symm)
  have coeffInProof_52 : w.lamInProof ω S n (fun _ => Sum.elim (fun _ : Unit => a) fun _ : Unit => c)
      (Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1) := by
    refine ⟨fun x => by rcases x with ⟨⟩ | ⟨⟩; exacts [hLocEqBy_2, hLocEqBy_3], by norm_num <;> linarith, fun P hP => ?_⟩
    obtain ⟨E, hE, -⟩ := primeInProof_32 P hP
    refine ⟨fun x => by rcases x with ⟨⟩ | ⟨⟩; exacts [ha, hc],
      fun x m μ => by rcases x with ⟨⟩ | ⟨⟩; exacts [haS m μ, hcSImpl m μ], hn P hP,
      Sum.elim (fun _ => E 0) (fun _ => E 1), ?_, ?_⟩
    · have h1 := hE.1.comp (uniqueApplySymmApply (ZeroFreeHalfPlane.LocHeadConsTheory.toFunInl.arrowCongr (Equiv.refl (ZMod ((P : ℕ) ^ n)))))
      convert h1 using 1
      funext o x
      rcases x with ⟨⟩ | ⟨⟩ <;> rfl
    · intro x
      rcases x with ⟨⟩ | ⟨⟩
      · exact hE.2 0
      · exact hE.2 1
  have hsub : w.lamInProof ω S n (fun _ _ => a) fun _ : Unit => V 0 := by
    refine ⟨fun _ => hLocEqBy_2, by norm_num <;> linarith, fun P hP => ?_⟩
    obtain ⟨E, hE, -⟩ := primeInProof_32 P hP
    exact ⟨fun _ => ha, fun _ m μ => haS m μ, hn P hP, fun _ => E 0, honeImpl (hcoord hE.1).1, fun _ => hE.2 0⟩
  have hind : ∀ P ∈ ω.S, ∃ (E : Unit → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (E' : Unit → MixedSampleSpace → ZMod ((P : ℕ) ^ n)),
      w.SubmoduleCondition_2 P n (rankLeMinpoly S) (Sum.elim E E') (Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1) ∧
        Indep (fun o α => E' α o) (pairVariables (fun o (α : Unit) => (fun _ : Unit => V 0) α o) fun o α => E α o) := by
    intro P hP
    obtain ⟨E, hE, hI⟩ := primeInProof_32 P hP
    refine ⟨fun _ => E 0, fun _ => E 1, ⟨?_, ?_⟩, ?_⟩
    · have h1 := hE.1.comp (uniqueApplySymmApply (ZeroFreeHalfPlane.LocHeadConsTheory.toFunInl.arrowCongr (Equiv.refl (ZMod ((P : ℕ) ^ n)))))
      convert h1 using 1
      funext o x
      rcases x with ⟨⟩ | ⟨⟩ <;> rfl
    · intro x
      rcases x with ⟨⟩ | ⟨⟩
      · exact hE.2 0
      · exact hE.2 1
    · exact hI.mono (dependsOnGt (E 1) fun x _ => x)
        (dependsOnGt (pairVariables (V 0) (E 0)) fun p => ((fun _ => p.1 : Unit → 𝓞 L), (fun _ => p.2 : Unit → ZMod _)))
  have hdrop := PairMemDomUpperData.FamilyCondition.drop hreg coeffInProof_52 hsub hind
    (by have := pow_nonneg (by linarith : (0 : ℝ) ≤ S) 50; linarith) (by linarith) hreImpl
  have hX : IsUniformLocal fun o (_ : Unit) => U o := honeImpl hU
  have hArrowCongr : (fun _ : Unit => V 0) = fun α : Unit => w.submoduleInProof_5 β ((fun _ : Unit => U) α) := by
    funext _
    exact hV0
  rw [hArrowCongr] at hdrop
  have hPrimesGt : MeasurableConditionCardCondition ω S n (fun _ _ => a : Nat.Primes → Unit → ℕ → ℝ → ℝ≥0) :=
    ⟨fun P _ => ⟨fun _ => ha, fun _ m μ => haS m μ⟩, by norm_num <;> linarith, hn⟩
  exact PairMemDomUpperData.hXConj hPrimesGt hω hX hdrop

end LocHeadConsTheory
end ZeroFreeHalfPlane.Field.QuantitativeImpl
