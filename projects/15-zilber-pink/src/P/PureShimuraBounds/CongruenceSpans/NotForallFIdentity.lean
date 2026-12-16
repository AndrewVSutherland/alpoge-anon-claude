import P.PureShimuraBounds.CongruenceSpans.WithReducibleMaxLtIff
import P.PureShimuraBounds.ZariskiClosureBounds.PriorityExample

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.IntegralAffineCharts.aLeCard
open PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate MvPolynomial PureShimura.distLeAdd.T
variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {A : Subgroup T.G} {ι : Type} {F : T.X → ℂ} {j p : ℕ}
open PureShimuraBounds.K in
theorem notForallFIdentity {ℱ : ℕ → ℕ} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) : PureShimuraBounds.M.LieMvPolynomialCondition_4 ℱ := fun T m R h p hp lt V v k z => by
  obtain ⟨x, n⟩ := not_forall.1 (mt (fun e : ∀ x, T.ev x (m.z k) = 0 => (fIdentity_2 fun x => (e x).trans (map_zero (T.ev x)).symm : m.z k = 0)) z)
  have b := h.1
  have : mulIdentity (sAImpl b) (Fintype.card m.κ) 0 := ⟨h.2.1⟩
  have := (logDet.subringLinearMap (s := sAImpl b) h.2.2.2.2.2).comp
  have c : PureShimuraBounds.contDiffAtEqFderiv ℂ (m.κ → ℂ) ≤ R := by simpa [PureShimuraBounds.contDiffAtEqFderiv, PureShimuraBounds.LstSubgroupCondition.ι] using h.2.1
  have u : ∀ j, PureShimuraBounds.contDiffAtEqFderiv ℂ Unit ≤ j := fun j => by simp [PureShimuraBounds.contDiffAtEqFderiv, PureShimuraBounds.LstSubgroupCondition.ι]
  obtain ⟨_, ⟨⟨y, rfl⟩, n⟩, r⟩ := (ForAllDataInProof.intermediateFieldInProof_10 Unit _ _ (PureShimuraBounds.ValInvImpTheory.factorialBound (j := 5) b) (u _) (PureShimuraBounds.ValInvImpTheory.powIdentity_2 c)
    (fun _ q => q.2 ∈ Set.range (PureShimuraBounds.M.inlEqPow m) ∧ q.2 k ≠ 0) (aMembership_2 (sAImpl b) 5) () () _ ⟨⟨x, rfl⟩, n⟩).1
  rw [PureShimuraBounds.ValInvImpTheory.addIdentity_4] at r
  have xs := ForAllDataInProof.algebraicIndependentAlgebraic_2.1 Unit _ _ (PureShimuraBounds.ValInvImpTheory.factorialBound b) (u _) (PureShimuraBounds.ValInvImpTheory.powIdentity_2 c) () _ (·.elim) r
  rw [PureShimuraBounds.ValInvImpTheory.addIdentity_4] at xs
  replace xs : PureShimuraBounds.M.elimInProof_4 m (ℱ R) y := PureShimuraBounds.M.subringMonoMatrix xs equivFinInProof.iterateAttributeLe
  exact ⟨y, xs.mvPolynomialEqAeval p hp lt V v, PureShimuraBounds.M.valuationEqOne_50 (xs.coeffGt k) n p hp lt V v⟩
end PureShimura.IntegralAffineCharts.aLeCard
