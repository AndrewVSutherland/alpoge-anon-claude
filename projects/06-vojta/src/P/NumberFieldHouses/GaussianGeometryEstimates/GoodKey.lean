import P.NumberFieldHouses.GaussianGeometryEstimates.PrimesIntegralIdentityCondition

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.ConvIndexTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

variable {A : SubmoduleMaskElimMaskData}

private theorem subEqBot_13 : cutOutInWeightGt (⊥ : A.M.Sub Unit) = ⊥ :=
  Prod.ext rfl (funext fun ℓ => (A.B.hGrpOverIdentity_2 ℓ ⊥).trans (A.natDegreeNeEval_2 ℓ).subEqBot)

private theorem monotoneSub_2 : Monotone (cutOutInWeightGt : A.M.Sub Unit → InrInlCondition_3 A) :=
  fun _ _ h => ⟨h, fun ℓ => (A.B.grpOver ℓ).mono h⟩

private theorem indexEqZero (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (cutOutInWeightGt S).index ℓ = 0 :=
  (A.natDegreeNeEval_2 ℓ).T.rel_eq_zero_of_le le_rfl

private theorem monotoneSubCompAntitoneGt {r : ℕ} {Y : ℤ → A.M.Sub Unit} (hY : NumberFieldFinrankCondition_10.AntiAntitoneTopInfLeOfRightLeData r Y) :
    NumberFieldFinrankCondition_10.AntiAntitoneTopInfLeOfRightLeData r fun j => cutOutInWeightGt (Y j) :=
  ⟨monotoneSub_2.comp_antitone hY.anti, fun j => monotoneSub_2 (hY.top j), fun j hj => by rw [hY.bot j hj, subEqBot_13]⟩

private theorem convIdentity {r : ℕ} {Y Z : ℤ → A.M.Sub Unit} (i : ℤ) :
    (convInProof r Y Z i).1 = NumberFieldFinrankCondition_10.conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp (fun a : InrInlCondition_3 A => a.1) (fun _ _ => rfl) rfl

theorem goodKey (good : SubValuationConditionCondition) : SubPrimesCondition_2 := by
  intro A r Y Z hY hZImpl q hq h0 h χ h₀ w c hw e hχ
  obtain ⟨hinImpl, hcmp⟩ := good A
  have key := NumberFieldFinrankCondition_10.iocBound (monotoneSubCompAntitoneGt hY) (monotoneSubCompAntitoneGt hZImpl) hq (congrArg cutOutInWeightGt h0) InrInlCondition_3.ValuationCondition
    (fun j => ⟨hinImpl _ (h j).1, hinImpl _ (h j).2⟩) (fun a b ha hb => (hcmp a b ha hb).1)
    (fun a b ha hb => (hcmp a b ha hb).2.1) (fun a => χ a.1 - ∑' ℓ, w ℓ * (InrInlCondition_3.index a ℓ).toReal)
    (by rw [← subEqBot_13]; simp only [indexEqZero]; simpa [cutOutInWeightGt] using h₀) e fun a b ha hb => by
      have h1 := hχ _ _ ha.word hb.word
      have h2 := (hcmp a b ha hb).2.2 w c hw
      simp only [Prod.fst_sup, Prod.fst_inf]
      linarith
  simp only [indexEqZero, ENNReal.toReal_zero, mul_zero, tsum_zero, sub_zero, Finset.sum_sub_distrib] at key
  simp only [← convIdentity]
  exact sub_le_iff_le_add.2 (by have := sub_le_iff_le_add.1 key; simp only [convInProof, cutOutInWeightGt] at this ⊢; linarith)

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.ConvIndexTheory
