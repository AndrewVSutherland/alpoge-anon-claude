import P.ShafarevichVarieties.SystemsOfHodgeBundles.GeneralPosition
import P.ShafarevichVarieties.SystemsOfHodgeBundles.NormRightIsBigOConstOne

set_option autoImplicit false

namespace ProjectiveVarieties.Hodge

theorem polynomialAevalMap : ProjectiveVarietiesCondition_7 → NormedRingNormedAlgebraCondition_2 := by
  intro pl B _ _ _ A _ _ _ n O N θ θ' mv k s hs
  obtain ⟨o, -, -, -, -, -, x, y, -⟩ := (pl A n (N s)).2.2.1 (mv.grImpl s hs)
  have e : ∀ T : A, Polynomial.aeval T (∑ j ∈ Finset.range k, Lagrange.basis (Finset.range (n + 1)) (existsIdealMvPolynomial n) j) = linearMapIff n k T := fun T => map_sum _ _ _
  refine (BallEncardCondition.starRingEndEqPadicAlgCl (N := N) ((BallEncardCondition.natDegreeNeEval (θ s) s).sub (BallEncardCondition.normLeSingle (θ' s) s)) ((mv.deriv s hs).congr_left fun t => ?_)
    (∑ j ∈ Finset.range k, Lagrange.basis (Finset.range (n + 1)) (existsIdealMvPolynomial n) j)).congr_left fun t => ?_
  · rw [BallEncardCondition.wt (mv.wt s hs _).1 (mv.wt s hs _).2]
  · obtain ⟨x0, x1, -⟩ := x _ (mv.wt s hs (t - s)).1
    obtain ⟨y0Impl, y1Impl, -⟩ := y _ (mv.wt s hs (t - s)).2
    rw [e, e, BallEncardCondition.vanishingIdealIff (fun j => degreeOfEqMinpoly n j (N s)) _ _ o x0 x1 y0Impl y1Impl k (P := linearMapIff n k (N s)) rfl]

end ProjectiveVarieties.Hodge
