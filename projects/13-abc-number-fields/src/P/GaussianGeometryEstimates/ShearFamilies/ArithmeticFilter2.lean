import P.GaussianGeometryEstimates.ShearFamilies.ArithmeticCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory.filterInProof.BaseRedAlgebraMapOnFunData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E Arithmetic.E.InlCondition Arithmetic.E.PminBigOperatorsTheory

theorem castInProof_19 : SubmoduleCondition_14 := by
  intro A σ _ _ Z α γ y ρ k H N π' F s hs
  obtain ⟨-, h2, hN⟩ := hs
  refine ⟨fun e => h2 (by simpa [atTopElim] using congrArg Prod.snd e), fun v => ?_⟩
  have hg : F.E.g v = intMatrixCast ℚ (PrimesMassTheory.existsIdealMvPolynomial (N v)) := by rw [F.E.cast v, F.existsIsUnitFactorial v]
  have hl := PrimesMassTheory.mulIdentity_160 F.E.toData hg s.1 s.2
  change F.E.toData.natDegreeNeEval v ((s.1 : ℚ), (s.2 : ℚ)) ≠ 0
  rw [hl]
  exact Int.cast_ne_zero.2 (sub_ne_zero.2 (hN v))

theorem castInProof_25 : SubmoduleConditionCondition_10 := fun _ _ _ => castInProof_19

theorem submoduleEqZ {σ : Type} [DecidableEq σ] (Z : σ → submoduleInProof_16) (α γ : σ) : submoduleInProof_42 Z α γ 1 0 = Z := by
  funext β ω
  by_cases h : β = α
  · subst h; simp [submoduleInProof_42]
  · simp [submoduleInProof_42, Function.update_of_ne h]

theorem keySubgroupEquiv (hV : SubmoduleConditionZSubmodule) : SubmoduleInjectiveCondition := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, primesCondition_5,
      botInProof_3, hEx⟩ := hV
  intro A σ _ _ Z z α γ y ρ k H N π hC hαγ hinj hle hH hfin hint
  classical
  have key : ∀ v, ∃ g : subgroupEquiv, subalgebraMvPolynomial (submoduleInProof_21 g Z) (submoduleInProof_42 Z α γ 1 (N v))
      (2 * π + 2 * H * Real.exp (z γ - z α)) := by
    intro v
    have h1 := botInProof_3 Z z π hC α γ hαγ (N v)
    have aevalInProof_81 : |((N v : ℤ) : ℝ)| ≤ (H : ℝ) := by
      have := hle v
      exact_mod_cast this
    have hexpImpl := Real.exp_pos (z γ - z α)
    have h2 := primesCondition_5 _ z _ (π + 2 * H * Real.exp (z γ - z α)) h1
      (by nlinarith [mul_le_mul_of_nonneg_right aevalInProof_81 hexpImpl.le])
    obtain ⟨g, hg⟩ := hEx Z _ z π _ hC h2
    refine ⟨g, ?_⟩
    convert hg using 1
    ring
  choose g0Impl hg0 using key
  let g : Fin k → subgroupEquiv := fun v => if N v = 0 then 1 else g0Impl v
  have hb : ∀ v, (N v).natAbs ≤ H := fun v => by
    have := hle v
    rw [← Int.natCast_natAbs] at this
    exact_mod_cast this
  let E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k :=
    { g := fun v => intMatrixCast ℚ (PrimesMassTheory.existsIdealMvPolynomial (N v))
      det := fun v => by simp [intMatrixCast, Matrix.det_fin_two]
      pairwise_point_ne := fun v w hvw e => hvw (hinj (by
        simp [intMatrixCast] at e
        first | exact_mod_cast e.symm | exact_mod_cast e))
      z := fun v => g v • y
      R := fun _ => ρ
      int := fun v => TransIsBigOCeilLtAddOneTheory.mapTopMapBot (A := A.toGaussianGeometry) hint (g v)
      existsIsUnitFactorial := fun v => PrimesMassTheory.existsIdealMvPolynomial (N v)
      cast := fun _ => rfl
      one := fun v => by simp [Matrix.det_fin_two]
      fin := fun v => hfin.valuationStrictBound (g v)
      H := H
      bound := fun v => by
        unfold maxEntryNatAbs
        refine Finset.sup_le fun p _ => ?_
        have h1 := hb v
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [PrimesMassTheory.existsIdealMvPolynomial, Int.natAbs_neg] <;> omega }
  refine ⟨⟨g, fun v h => if_pos h, fun v => ?_, E, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl,
      hinj, hle⟩⟩
  by_cases h : N v = 0
  · have e : g v = 1 := if_pos h
    have h0 : 0 ≤ 2 * π + 2 * H * Real.exp (z γ - z α) :=
      le_trans (by simp only [eventProbability]; exact MeasureTheory.measureReal_nonneg) (hg0 v)
    rw [e, h, submoduleEqZ]
    change eventProbability (fun ω => ∃ β, Z β ω ≠ Z β ω) ≤ _
    simpa [eventProbability] using h0
  · have e : g v = g0Impl v := if_neg h
    rw [e]
    exact hg0 v

theorem arithmeticFilter_4 : SubmoduleConditionCondition_5 := fun hV _ _ => keySubgroupEquiv hV

end Arithmetic.E.PminBigOperatorsTheory.filterInProof.BaseRedAlgebraMapOnFunData
