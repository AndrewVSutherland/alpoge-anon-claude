import P.TranscendenceValuations.AckermannDegreeBounds.UncurryTotalDegree
import P.TranscendenceValuations.AckermannDegreeBounds.OptionEquivLeftIsIntegrallyClosedIn
import P.TranscendenceValuations.AckermannDegreeBounds.CharZeroMvPolynomialCondition
set_option autoImplicit false

namespace SmallPointsDescent.TotalDegreeOneMemRangeSuccIffTheory
open MvPolynomial IntermediateField ValuationHeightToolkit FunctionFieldHeights UniformBoundedness EffectiveElimination
attribute [local irreducible] EffectiveElimination.iteratedTower
noncomputable section
variable {M κ δ k G : ℕ} {D : IsSymmSubCondition M κ δ} {L : Type} [Field L] [Algebra AlgebraicClosureCarrier L] {x : Fin (M + 1) → L}

theorem top (ok : D.SubringLamCondition k G) (hx : colLeSpan AlgebraicClosureCarrier x = D.I) : ProjectiveDynamics.K.Top {P ∈ D.I | P.totalDegree ≤ k} x :=
  ProjectiveDynamics.K.topIffIdeal.2 ⟨⟨RingHom.ker_isPrime _, Ideal.span_le.2 fun _ a => hx.ge a.1⟩, fun Q q _ => hx.le.trans (le_trans (by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosureCarrier)]
    exact fun P a y hy => ok.cut y (fun P a b => hy P (Ideal.subset_span ⟨a, b⟩)) a) (q.1.radical_le_iff.2 q.2))⟩
theorem mvPolynomialNeZero_2 (ok : D.SubringLamCondition k G) (hx : colLeSpan AlgebraicClosureCarrier x = D.I) : ∃ l, x l ≠ 0 := by
  obtain ⟨p, ⟨p0, idealValuationSubring, -⟩, -⟩ := ok.dense 1 ⟨(Ideal.ne_top_iff_one _).1 D.prime.1, 0, G.zero_le, isHomogeneous_one _ _⟩
  exact (Function.ne_iff.1 p0).imp fun l analyticAtInProof z => analyticAtInProof ((aeval_X (R := AlgebraicClosureCarrier) p l).symm.trans
    (idealValuationSubring (hx.le ((aeval_X (R := AlgebraicClosureCarrier) x l).trans z))))
theorem aevalIdentity_844 (ok : D.SubringLamCondition k G) (hx : colLeSpan AlgebraicClosureCarrier x = D.I) (evalEqSuccAbove : LamMatrixCondition.Top AlgebraicClosureCarrier x) : ∃ Δ : subringInProof_4 M AlgebraicClosureCarrier, Δ.totalDegree ≤ T 20 k ∧ aeval x Δ ≠ 0 ∧
    ∀ a, (∀ O : ValuationSubring L, Over AlgebraicClosureCarrier O → ∃ j, O.valuation a ≤ O.valuation (x j)) → ∃ A : subringInProof_4 M AlgebraicClosureCarrier, aeval x Δ * a = aeval x A := by
  have l := ok.le
  have t2 := D.two
  obtain ⟨J, -, j1Impl, j2Impl⟩ := ProjectiveDynamics.K.submoduleEqLinearMap (k := AlgebraicClosureCarrier) x (J := ∅) algebraicIndependent_empty_type
  obtain ⟨c, c1, it⟩ := ProjectiveDynamics.K.submoduleMatrix_10.addGt_72 (Fin (M + 1)) J
  obtain ⟨c', c2, g2⟩ := ProjectiveDynamics.K.submoduleMatrix_10.mulGt_44 (Fin (M + 1)) (Option J)
  obtain ⟨r, r1, r2, addBound, -⟩ := it k _ L x Subtype.val 1 (by omega) (fun _ a => a.2) (top ok hx) j2Impl
    (totalDegree_one.trans_le k.zero_le) (by simp)
  simp only [Fintype.card_fin] at c1 c2
  refine (sMemEval evalEqSuccAbove Subtype.val j1Impl j2Impl r2 (fun O o d j => (O.valuation_le_one_iff _).1 ((addBound j O o).trans (pow_le_one' (max_le le_rfl
    (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (d i))) _))) (d := k ^ c + k) (N := (k ^ c + k) ^ c') (by omega)
    fun q fderivGt => g2 _ _ L x q (le_add_left (by omega)) (fun P a => a.2.trans (Nat.le_add_left _ _)) (top ok hx) fderivGt).imp
      fun Δ h => ⟨h.1.trans ?_, h.2⟩
  have hk : ∀ j, Le j (T 0 k) k := fun j => Le.subInProof_2 (xBound_2 0 k)
  have hc : ∀ a ≤ 8 * k, Le 1 (T 0 k) a := fun a u => (Le.mul Le.ackBound (hk 0)).lamInProof_2 u
  have hd : Le 4 (T 0 k) (k ^ c + k) := ((hk 1).pow (hc c (by omega))).add (hk 3)
  exact cMFieldProperties 8 0 (((hd.pow ((hc c' (by omega)).mono (k := 4))).mul (hd.mono (k := 6))).add (hd.mono (k := 7)))

theorem idealPos : IsHomogeneousAdjoinCondition := fun M κ δ D k G ok => by
  obtain ⟨L₁, _, _, _, x₁, h₁⟩ := ValuationHeightToolkit.D.valuationIdentity_4 D.prime
  have hx := LamMatrixCondition.idealAevalIffEq.trans h₁
  have evalEqSuccAbove := LamMatrixCondition.topInProof_17 (k := AlgebraicClosureCarrier) (x := x₁)
  generalize LamMatrixCondition.up AlgebraicClosureCarrier x₁ = x at hx evalEqSuccAbove
  obtain ⟨l, xl⟩ := mvPolynomialNeZero_2 ok hx
  have x0 : x ≠ 0 := Function.ne_iff.2 ⟨l, xl⟩
  have hh : Hom (colLeSpan AlgebraicClosureCarrier x) := hx.symm ▸ D.hom
  obtain ⟨Δ, d1, d0, h⟩ := aevalIdentity_844 ok hx evalEqSuccAbove
  obtain ⟨e, e1, e0⟩ : ∃ e ∈ Finset.range (Δ.totalDegree + 1), aeval x (homogeneousComponent e Δ) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rwa [← map_sum, sum_homogeneousComponent])
  refine ⟨e, (Finset.mem_range_succ_iff.1 e1).trans d1, homogeneousComponent e Δ, fun m => e0 (hx.ge m),
    homogeneousComponent_isHomogeneous _ _, fun L _ _ y a hy m v => ?_⟩
  obtain ⟨ψ, hψ⟩ := evalEqSuccAbove.existsLiftAeval (hy.trans hx.symm)
  obtain rfl : (fun i => ψ (x i)) = y := funext hψ
  obtain ⟨b, rfl⟩ : ∃ b, ψ b = a := let ⟨P, Q, u⟩ := (mem_adjoin_range_iff AlgebraicClosureCarrier _ a).1 m
    ⟨aeval x P / aeval x Q, by rw [map_div₀, comp_aeval_apply x ψ, comp_aeval_apply x ψ, u]⟩
  have hb := LamMatrixCondition.sMembership_16 (j := 1) ψ x0 fun O o => (v O o).trans_eq (pow_one _).symm
  obtain ⟨A, s⟩ := h b fun O o => (LamMatrixCondition.valuationBound_12 x0 hb O o).imp fun j t => t.trans_eq (congrArg _ (pow_one _))
  have := LamMatrixCondition.polynomialIdentity_25 (x := x) (G := A) (H := Δ * X l) (β := b / x l)
    ((Set.finite_singleton (0 : AlgebraicClosureCarrier)).infinite_compl.image (algebraMap AlgebraicClosureCarrier _).injective.injOn) (by
      rintro _ ⟨c, c0, rfl⟩
      obtain ⟨f, hf⟩ := evalEqSuccAbove.evalIff hh c0
      have := congrArg f s
      rw [map_mul, comp_aeval_apply x f, comp_aeval_apply x f, funext hf, evalEqSuccAbove.powIdentity_70 hh xl f ((map_ne_zero _).2 c0) hf hb] at this
      rw [← this, map_mul, aeval_X, pow_one, mul_left_comm (b / x l), mul_left_comm (b / x l), div_mul_cancel₀ _ xl])
  have ce : homogeneousComponent (e + 1) (Δ * X l) = homogeneousComponent e Δ * X l := by
    rw [← coeffEqHomogeneousComponent, ← coeffEqHomogeneousComponent, map_mul, polynomialIdentity_23 (isHomogeneous_X _ l), ← mul_assoc, Polynomial.coeff_mul_X_pow,
      Polynomial.coeff_mul_C]
  refine ⟨homogeneousComponent (e + 1) A, homogeneousComponent_isHomogeneous _ _, ?_⟩
  rw [← comp_aeval_apply x ψ, ← comp_aeval_apply x ψ, ← map_mul, ← LamMatrixCondition.coeffEqAeval_5 A, this, Polynomial.coeff_C_mul, LamMatrixCondition.coeffEqAeval_5, ce,
    map_mul (aeval x), aeval_X, mul_left_comm, div_mul_cancel₀ _ xl]

end
end SmallPointsDescent.TotalDegreeOneMemRangeSuccIffTheory
