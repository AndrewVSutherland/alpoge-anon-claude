import P.AbcPolynomialMethod.GeneralPosition.ArithmeticAllDegreesFormCondition
import P.AbcPolynomialMethod.GeneralPosition.DepDepIdentity

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFrobeniusTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.WittCellGeometry Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (ResidueGaussianGeometry)

section Points
variable {ι V : Type} {p : ℕ} [Fact p.Prime]

open Classical in
private def atomSup_2 (y : V → ι → WittVectorSubfieldCarrier p) : submoduleInProof_6 (IhCases ι V) → Finset (ι → WittVectorSubfieldCarrier p)
  | .atom (.t v _ _) => {y v}
  | .atom (.c _ _) => ∅
  | .sup x x' => atomSup_2 y x ∪ atomSup_2 y x'
  | .inf x x' => atomSup_2 y x ∪ atomSup_2 y x'

private theorem sMembership_53 (y : V → ι → WittVectorSubfieldCarrier p) {q : IhCases ι V → Prop} {s : Finset (ι → WittVectorSubfieldCarrier p)} :
    ∀ {x : submoduleInProof_6 (IhCases ι V)}, x.ForAllDataInProof q → atomSup_2 y x ⊆ s →
      x.ForAllDataInProof fun a => q a ∧ ∀ v T θ, a = .t v T θ → y v ∈ s
  | .atom (.t v T θ), hx, hs => ⟨hx, fun v' T' θ' e => by
      cases e
      exact hs (by simp [atomSup_2])⟩
  | .atom (.c _ _), hx, _ => ⟨hx, fun _ _ _ e => by cases e⟩
  | .sup _ _, hx, hs => ⟨sMembership_53 y hx.1 (fun _ h => hs (by simp [atomSup_2, h])),
      sMembership_53 y hx.2 (fun _ h => hs (by simp [atomSup_2, h]))⟩
  | .inf _ _, hx, hs => ⟨sMembership_53 y hx.1 (fun _ h => hs (by simp [atomSup_2, h])),
      sMembership_53 y hx.2 (fun _ h => hs (by simp [atomSup_2, h]))⟩
end Points

theorem hzeroDep : ArithmeticAllDegreesFormCondition_80 := by
  classical
  intro hzeroDep_2 hzeroImpl hvalImpl hZModIdentity_6 hPowEqMatrix ι _ _ dep n k hNeInProof hDepPos_3 algebraMapInProof_179 ε hε hSubMemPow comapAlgebraMap_12 hFinrankEqBy_2 A ρ v₀ σ₀ hA hvImpl par
  have hne' : Nonempty (G.FamElimInrDepNilData dep) := ⟨⟨(hNeInProof.some, 0), (hDepPos_3 hNeInProof.some).1⟩⟩
  set b : ℝ := (Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℝ)
  have hAddIdentity_148 : 100 * (b + 1) * ε ≤ 1 := comapAlgebraMap_12
  intro p _ _ W ζ ξ σ l E V y hC hU hσ hp
  obtain ⟨P, InrGtCondition, EmptyCarrier, subringInProof_36, hEmptyCarrierSubring, ok, integralIdentity⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := Arithmetic.E.ConstantFamily.addLePow_80 (ρ := ρ) (a := ε * (ε / A)) σ ((le_max_right _ _).trans hσ)
  have hMulIdentity_53 : P.Δ = ε * P.N := hEmptyCarrierSubring ▸ ok.variableChangeEq
  have hCutEqMin : P.R + P.Δ + 3 ≤ p := by
    rw [subringInProof_36, hMulIdentity_53, EmptyCarrier, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  have hdn : ∀ i, dep i ≤ n := fun i => (hDepPos_3 i).2
  have base : ∀ (d : CardSubMembershipCondition ζ (σ ^ 2) (fIff dep) E) (D : ℕ) (m : distLeAdd d.aMemIntermediateField P D) (h : PrimeDepDepData p (dep := dep) m.a.T D P.N),
      relDep_2 ξ E (valuationDistinct_6 dep p) σ ⟨A, ε, hA, hε⟩ = (G.depInProof_50 d ok hCutEqMin h).X.analyticAtInProof (G.depInProof_50 d ok hCutEqMin h).P := by
    intro d D m h
    rw [(hzeroImpl dep p W n ζ ξ (σ ^ 2) l E hC hU σ ⟨A, ε, hA, hε⟩).2.2.1]
    exact congrArg₂ RealValuedLattice.rel (G.depDepIdentity.depInProof_25 d hne' InrGtCondition) (G.depDepIdentity.depInProof_24 d hne' InrGtCondition EmptyCarrier hMulIdentity_53)
  refine ⟨?_, fun x x' hx hx' hw => ?_⟩
  · obtain ⟨d, D, m, h, -⟩ := hzeroDep_2 dep p W n ζ ξ (σ ^ 2) l E P ok hCutEqMin ∅ hp2 hdn hC hU
    let S := G.depInProof_50 d ok hCutEqMin h
    have isOpenMemTarget := (abs_le.1 S.analyticAtLeCard).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [hEmptyCarrierSubring]; nlinarith
    have pos : 0 ≤ P.r * volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) P.N) := hvImpl.le.trans integralIdentity
    rw [base d D m h]
    change -(10 * b * P.ε * (P.r * volume.real (coeffCondition _ P.N))) ≤
      S.X.analyticAtInProof S.P - P.r * volume.real (coeffCondition _ P.N) at isOpenMemTarget
    nlinarith
  · obtain ⟨d, D, m, h, algebraMapInProof_147⟩ := hzeroDep_2 dep p W n ζ ξ (σ ^ 2) l E P ok hCutEqMin (atomSup_2 y x ∪ atomSup_2 y x') hp2 hdn
      hC hU
    let S := G.depInProof_50 d ok hCutEqMin h
    have pr : ∀ a : IhCases ι V, (a.SubringLamCondition k ∧ ∀ v T θ, a = .t v T θ → y v ∈ atomSup_2 y x ∪ atomSup_2 y x') →
        ExpAlgebraMapCondition S ((G.UltrafilterTendstoAtTopRepData.S dep ⟨A, ε, hA, hε⟩ (G.pointInProof (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
          (subInProof_29 ξ E (valuationDistinct_6 dep p) σ)) (submoduleSubfield_13 p dep P.N y a) := fun a ha =>
      hZModIdentity_6 dep p W n ζ ξ (σ ^ 2) l E d P ok hCutEqMin D m h ⟨A, ε, hA, hε⟩ σ k y a hzeroImpl hvalImpl hC hDepPos_3 InrGtCondition EmptyCarrier hMulIdentity_53 ha.1
        fun v T θ e hT => algebraMapInProof_147 _ (ha.2 v T θ e) T hT
    have key := hPowEqMatrix dep S ((le_of_eq hEmptyCarrierSubring).trans hSubMemPow) (IhCases ι V)
      (fun a => (G.UltrafilterTendstoAtTopRepData.S dep ⟨A, ε, hA, hε⟩ (G.pointInProof (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
        (subInProof_29 ξ E (valuationDistinct_6 dep p) σ)) (submoduleSubfield_13 p dep P.N y) x x'
      ((sMembership_53 y hx Finset.subset_union_left).mono pr)
      ((sMembership_53 y hx' Finset.subset_union_right).mono pr)
    have hPosIdentity_4 : UltrafilterTendstoAtTopRepData.N ⟨A, ε, hA, hε⟩ * σ = P.N := EmptyCarrier.symm
    simp only [subInProof_57, evalSubmoduleSubfield, submoduleInProof_6.evalIdentity_8]
    rw [hPosIdentity_4, base d D m h]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.analyticAtPos.le)
    change Arithmetic.E.ConstantFamily.maxInProof_15 (Arithmetic.E.ConstantFamily.subgroupEquivEval dep) * _ * P.ε ≤ 1 / (k : ℝ)
    rw [hEmptyCarrierSubring]
    have hw' : ((subalgebraMvPolynomial_2 x : ℝ) + subalgebraMvPolynomial_2 x') ≤ k := by exact_mod_cast hw
    have hw0 : (0 : ℝ) ≤ (subalgebraMvPolynomial_2 x : ℝ) + subalgebraMvPolynomial_2 x' := by positivity
    rcases le_or_gt 0 (Arithmetic.E.ConstantFamily.maxInProof_15 (Arithmetic.E.ConstantFamily.subgroupEquivEval dep)) with hC0Impl | hC0Impl
    · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' hC0Impl) hε.le).trans hFinrankEqBy_2
    · have : Arithmetic.E.ConstantFamily.maxInProof_15 (Arithmetic.E.ConstantFamily.subgroupEquivEval dep) * ((subalgebraMvPolynomial_2 x : ℝ) + subalgebraMvPolynomial_2 x') * ε ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hC0Impl.le hw0) hε.le
      exact this.trans (by positivity)

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFrobeniusTheory
