module
public import P.WittLinearExtension.ProjectiveLineCones.MvPolynomialEqAeval
public import P.WittLinearExtension.ProjectiveLineCones.SubringEqSpan

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

omit [W.IsDense] in
theorem spanInProof_18 {Ξ hyInProof_2 : W.M.F} (h : L2Filtration.IsOpposite Ξ hyInProof_2) {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (u i)) : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (boxSum s u) := by
  unfold boxSum
  have hl : ∀ i ∈ s.toList, L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact h.constInProof_4 0
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.stepInProof (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

theorem spanRangeGam (hW : ZeroFreeHalfPlane.IooCondition) (hUo : IsOpen U) (hUI : U ⊆ windowRange p) (hok : SubringLamCondition p (gam U) lam) (v : SpecAlgebraicClosureCarrier) :
    L2Filtration.PairingsCancelOnSteps (S.spanRange_6 (gam U) lam ι 0 (r + 1)) (S.wittVector_4 (gam U) ι (low p 0 (r + 1)))
      (coneRev S 1 (coneInProof_6 r 1 (gam U)) (dNotMemAdjoin ι r) v) := by
  obtain ⟨c, N, hN, he⟩ := ArtinLSeries.ProjectiveLineCones.RangeOneSingleMemSupportedTheory.subringEqSpan S (ι := ι) (r := r) hW hUo hUI hok v
  rw [he]
  have ihInProof_2 := (S.wittVectorLow_2 (ι := ι) hok 0 (r + 1)).1
  refine L2Filtration.PairingsCancelOnSteps.symm (spanInProof_18 ihInProof_2 _ _ fun i _ => ihInProof_2.smulStep ?_ _)
  exact S.wittVectorLow_3 (ι := ι) hok (hN i)

end ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory
