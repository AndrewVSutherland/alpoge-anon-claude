import P.SiegelSubdomainBounds.SiegelReductionTheory.CardFactorial2
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.NormLePow

set_option autoImplicit false
namespace PureShimuraBounds.SizeBounds.TotalDegreeCRawTheory
theorem ContainsSpecialLinearCharZero (k R : ℕ) : SiegelOptimalBounds.E k R ≤ PureShimuraBounds.A k R := by
  have t : ∀ x j, SiegelOptimalBounds.iteratedTower j x ≤ ack 4 (x + j) := fun x j => by
    induction j with
    | zero => exact (lt_ack_right 4 x).le
    | succ j i =>
      have := Nat.pow_le_pow_right two_pos i
      have := Nat.two_pow_pos (ack 4 (x + j))
      rw [SiegelOptimalBounds.addEqPow, ← add_assoc, show ack 4 (x + j + 1) = ack 3 (ack 4 (x + j)) from ack_succ_succ 3 _, ack_three, pow_add]
      omega
  induction k with
  | zero => exact le_rfl
  | succ k i =>
    rw [SiegelOptimalBounds.addIdentity_47, PureShimuraBounds.ValInvImpTheory.addEqAck]
    refine ((t _ _).trans (le_trans ?_ (ack_succ_right_le_ack_succ_left 5 _))).trans (ack_mono_right 6 i)
    rw [ack_succ_succ 4]
    exact ack_mono_right 4 (le_trans (show _ ≤ ack 2 (SiegelOptimalBounds.E k R) by rw [ack_two]; omega) (ack_mono_left _ (by norm_num : 2 ≤ 5)))
variable [Sc] {c x : ℝ} {k R : ℕ}
omit [Sc] in
theorem lo (h : 0 < x) (l : x⁻¹ ≤ SiegelOptimalBounds.E k R) : (idealMvPolynomial_2 x).p (A k R) := (abs_of_pos (inv_pos.2 h)).trans_le (l.trans (Nat.cast_le.2 (ContainsSpecialLinearCharZero k R)))
theorem s4Impl (o : SiegelModularVarieties.mvPolynomialInProof_18) (g : ℕ) (h : 0 < c) : matrixInProof_7 ((subringInProof_5 g).depGt (idealMvPolynomial_2 c)) 4 idealMvPolynomial_2 (valuationLePow fun _ : True => o g c h) :=
  .langSilvermanConjectureArithmetic (j := 2) (o g c h) fun R b s => (SiegelModularVarieties.cardFactorial_3 g c h R b s.1 ((le_abs_self _).trans s.2)).imp fun _ t => ⟨lo t.2.1 t.1, t.2⟩
theorem intermediateFieldBound (o : SiegelModularVarieties.matrixInProof_59) (g : ℕ) (h : 0 < c) : matrixInProof_7 ((subringInProof_5 (g + g)).depGt (idealMvPolynomial_2 c)) 3 idealMvPolynomial_2 (valuationLePow fun _ : True => o (SiegelModularVarieties.idealMvPowerSeries_2 g) c h) :=
  .langSilvermanConjectureArithmetic (j := 1) (o _ c h) fun R b s => (SiegelModularVarieties.cardFactorial_6 (SiegelModularVarieties.idealMvPowerSeries_2 g) c h R b (le_trans (by simp) s.1) ((le_abs_self _).trans s.2)).imp
    fun _ t => ⟨lo t.2.1 t.1, t.2⟩
end PureShimuraBounds.SizeBounds.TotalDegreeCRawTheory
