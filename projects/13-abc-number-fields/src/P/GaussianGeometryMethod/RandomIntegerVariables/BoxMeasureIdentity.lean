import P.GaussianGeometryMethod.RandomIntegerVariables.SubmoduleConditionZSubmodule
import P.GaussianGeometryMethod.RandomIntegerVariables.Box
import P.Framework.PrimePowerFiltrations.EquivariantRules.SubmoduleMatrix

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.elimInr
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits Arithmetic.E

open Classical in
theorem measureIdentity_28 {τ : Type} [Fintype τ] {w : τ → ℝ}
    {E : MixedSampleSpace → ∀ β, ArithmeticAbelianHeightsCondition_6.box (w β)}
    (hE : ArithmeticProofFramework.ResidueGeometry.IsUniformLocal E) :
    productUniformMeasure.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => measureInProof_4 (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) := measurableInProof (hE.1.comp fun x β => (x β : ℤ))
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hm MeasurableSet.of_discrete, Measure.pi_singleton]
  simp only [ArithmeticAbelianHeightsCondition_6.measureEqBox]
  by_cases hx : ∀ β, x β ∈ ArithmeticAbelianHeightsCondition_6.box (w β)
  · have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = {ω | E ω = fun β => ⟨x β, hx β⟩} := by
      ext ω
      simp [funext_iff, Subtype.ext_iff]
    have h : productUniformMeasure.real {ω | E ω = fun β => ⟨x β, hx β⟩} = _ := hE.2 _
    rw [e, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top fun β _ => by
      simp [hx β, Finset.ne_empty_of_mem (hx β)]), ← measureReal_def, h]
    simp [hx, ENNReal.toReal_prod]
  · obtain ⟨β, hβ⟩ := not_forall.1 hx
    have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hβ (congrFun hω β ▸ (E ω β).2)
    rw [e, measure_empty, Finset.prod_eq_zero (Finset.mem_univ β) (by simp [hβ])]

open Classical in
theorem boxMeasureIdentity : SubmoduleDisjointCondition := by
  intro τ _ I w
  have : Nonempty (∀ β, ArithmeticAbelianHeightsCondition_6.box (w β)) := ⟨fun β => ⟨0, ArithmeticAbelianHeightsCondition_6.zeroMemBox _⟩⟩
  obtain ⟨E, J, hd, hE, hDepPos_3⟩ := ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData.existsSubmoduleDisjoint (∀ β, ArithmeticAbelianHeightsCondition_6.box (w β)) I
  refine ⟨fun β ω => (E ω β : ℤ), J, hd, fun β => ?_, measureIdentity_28 hE⟩
  intro ω ω' h
  exact congrArg (fun e => ((e β : ArithmeticAbelianHeightsCondition_6.box (w β)) : ℤ)) (hDepPos_3 h)

end Arithmetic.E.elimInr
