import P.NumberFieldHouses.GaussianGeometryEstimates.PrimesIntegralIdentityCondition

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.ConvIndexTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesScalarColumnImageCondition
variable {A : SubmoduleMaskElimMaskData} (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}

theorem comapMatrixEq (S S' : A.M.Sub Unit) : A.B.grpOver ℓ (S ⊓ S') = A.B.grpOver ℓ S ⊓ A.B.grpOver ℓ S' := by
  have h := A.B.grpOverIdentity ℓ (1 : Matrix Unit Unit ℤ) S S'
  have hc : intMatrixCast A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [hc] at h
  simpa only [SubmoduleSystem.Sub.comapIffValuation_4] using h

theorem subEqBot : A.B.grpOver ℓ (⊥ : A.M.Sub Unit) = ⊥ := by
  rw [A.B.hGrpOverIdentity_2, (A.natDegreeNeEval_2 ℓ).subEqBot]

theorem subEqBot_13 : cutOutInWeightGt (⊥ : A.M.Sub Unit) = ⊥ := Prod.ext rfl (funext fun ℓ => subEqBot ℓ)

theorem monotoneSub_2 : Monotone (cutOutInWeightGt : A.M.Sub Unit → InrInlCondition_3 A) := fun _ _ h => ⟨h, fun ℓ => (A.B.grpOver ℓ).mono h⟩

theorem monotoneSubCompAntitoneGt {r : ℕ} {Y : ℤ → A.M.Sub Unit} (hY : NumberFieldFinrankCondition_10.AntiAntitoneTopInfLeOfRightLeData r Y) :
    NumberFieldFinrankCondition_10.AntiAntitoneTopInfLeOfRightLeData r fun j => cutOutInWeightGt (Y j) :=
  ⟨monotoneSub_2.comp_antitone hY.anti, fun j => monotoneSub_2 (hY.top j), fun j hj => by rw [hY.bot j hj, subEqBot_13]⟩

theorem convIdentity {r : ℕ} {Y Z : ℤ → A.M.Sub Unit} (i : ℤ) : (convInProof r Y Z i).1 = NumberFieldFinrankCondition_10.conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp (fun a : InrInlCondition_3 A => a.1) (fun _ _ => rfl) rfl

theorem convEqIcc {r : ℕ} {Y Z : ℤ → A.M.Sub Unit} (i : ℤ) :
    (convInProof r Y Z i).2 ℓ = (Finset.Icc (-(r : ℤ)) r).sup fun j => A.B.grpOver ℓ (Y j ⊓ Z (i - j)) := by
  simp only [comapMatrixEq]
  exact Finset.apply_sup_eq_sup_comp (fun a : InrInlCondition_3 A => a.2 ℓ) (fun _ _ => rfl) rfl

def relGrpOver_9 (y z : A.M.F) (c : ℝ) : ℝ≥0∞ :=
  ⨅ s : Finset ℝ, (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ ((y ⊞₂ z).step c)) (s.sup fun a => A.B.grpOver ℓ (y.step a ⊓ z.step (c - a)))

theorem scalarColumnImageEqToReal (y z : A.M.F) : A.B.scalarColumnImage ℓ y z = ∫ c, (relGrpOver_9 ℓ y z c).toReal := rfl

theorem convIdentity_2 (hδ : 0 < δ) (hy : StepLogCondition y δ R) (hz : StepLogCondition z δ R) (c : ℝ) : relGrpOver_9 ℓ y z c =
    (convInProof ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) ⌈c / δ⌉).index ℓ := by
  classical
  rw [relGrpOver_9, InrInlCondition_3.index, convIdentity, ← hy.stepEqConv hδ hz]
  refine le_antisymm (iInf_le_of_le ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).image fun j : ℤ => j * δ) ?_)
    (le_iInf fun s => (A.natDegreeNeEval_2 ℓ).T.relBound _ (Finset.sup_le fun a _ => ?_))
  · simp only [convEqIcc, Finset.sup_image, Function.comp_def, hz.stepIdentity_27 hδ, le_refl]
  · refine ((A.B.grpOver ℓ).mono (hy.stepBoundInProof_11 hδ c a)).trans ?_
    rw [hz.stepIdentity_27 hδ, comapMatrixEq]
    exact (NumberFieldFinrankCondition_10.subLeConv (monotoneSubCompAntitoneGt (hy.stepEqTop_3 hδ le_rfl).1) (monotoneSubCompAntitoneGt (hz.stepEqTop_3 hδ le_rfl).1).anti _ _).2 ℓ

end PrimesScalarColumnImageCondition

open PrimesScalarColumnImageCondition in
theorem hyLeRfl_2 : PrimesScalarColumnImageCondition := by
  intro A ℓ y z δ R hδ hy hz
  obtain ⟨hY, hy'⟩ := hy.stepEqTop_3 hδ le_rfl
  obtain ⟨hZImpl, hz'⟩ := hz.stepEqTop_3 hδ le_rfl
  simp only [scalarColumnImageEqToReal, convIdentity_2 ℓ hδ hy hz]
  refine integralEqSum_2 hδ (fun i => ((convInProof _ _ _ i).index ℓ).toReal) _ fun i hi => ?_
  refine (congrArg _ ((A.natDegreeNeEval_2 ℓ).T.rel_eq_zero_of_le ?_)).trans ENNReal.toReal_zero
  rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
  · refine le_trans ?_ ((NumberFieldFinrankCondition_10.subLeConv (monotoneSubCompAntitoneGt hY) (monotoneSubCompAntitoneGt hZImpl).anti i (-⌊R / δ⌋₊)).2 ℓ)
    exact le_inf ((A.B.grpOver ℓ).mono (le_top.trans hy'.ge))
      ((A.B.grpOver ℓ).mono (le_top.trans (hz'.ge.trans (hZImpl.anti (by omega)))))
  · rw [convIdentity, NumberFieldFinrankCondition_10.convEqBot hZImpl (not_le.1 h), subEqBot]
    exact bot_le

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.ConvIndexTheory
