import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.SiegelSubdomainBounds.MumfordTateBounds.SubmoduleMatrix2
import P.SiegelSubdomainBounds.MumfordTateBounds.CardFactorialCoefficientNorm
import P.SiegelSubdomainBounds.MumfordTateBounds.ExistsIsPrimitiveRootPowEqOneIffDvd
import P.SiegelSubdomainBounds.MumfordTateBounds.UnivPiFinset

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SizeBounds.AckAckLtAckMaxAddTwoAckTwoTheory
open SiegelModularVarieties SiegelModularVarieties.MumfordTateBounds Polynomial IntermediateField
theorem ContainsSpecialLinearCharZero (k R : ℕ) : SiegelOptimalBounds.E k R ≤ A k R := by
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
    rw [SiegelOptimalBounds.addIdentity_47, A, Function.iterate_succ_apply']
    exact (t _ _).trans ((ack_mono_right 4 (show _ ≤ ack 2 (A k R) by rw [ack_two]; omega)).trans (ack_ack_lt_ack_max_add_two 4 2 _).le)
theorem existsEquivPerm {z : ℂ} {n : ℕ} (h : IsPrimitiveRoot z n) (p : 0 < n) : Module.finrank ℚ ℚ⟮z⟯ ≤ n := by
  rw [adjoin.finrank (h.isIntegral p).tower_top]
  exact (natDegree_le_of_dvd (minpoly.dvd ℚ z (p := X ^ n - C 1) (by simp [h.pow_eq_one])) (X_pow_sub_C_ne_zero p 1)).trans_eq
    natDegree_X_pow_sub_C
theorem cardLeFactorial (g M : ℕ) : Fintype.card (Equiv.Perm (toLexInProof g M)) ≤ (M ^ (g + g)).factorial := by simp [Fintype.card_perm]
theorem matrixInProof_73 {g R : ℕ} (h : g + g ≤ R) : Fintype.card (idealMvPowerSeries_2 g) ≤ R := by simpa using h
variable [Sc]
theorem langSilvermanConjectureCanonical {S : EncArrTopEncData} {β : Type} {F : β → EncArrTopEncData} {P : β → Prop} (j : ℕ) (o : ∃ c, P c)
    (h : ∀ R, ContainsSpecialLinearImpl R → S.p R → ∃ c, (F c).p (SiegelOptimalBounds.E j R) ∧ P c) : matrixInProof_7 S (Nat.add j 2) F P :=
  .langSilvermanConjectureArithmetic o fun R b s => (h R b s).imp fun c x => ⟨(F c).mono x.1 (ContainsSpecialLinearCharZero j R), x.2⟩
theorem s4Impl (g : ℕ) (c : ℝ) (hc : 0 < c) : matrixInProof_7 ((subringInProof_5 g).depGt (idealMvPolynomial_2 c)) 4 idealMvPolynomial_2 (valuationLePow fun h : mvPolynomialInProof_18 => h g c hc) :=
  langSilvermanConjectureCanonical 2 (mvPolynomialInProof_101 g c hc) fun R b s => (cardFactorial_3 g c hc R b s.1 ((le_abs_self _).trans s.2)).imp fun _ h =>
    ⟨(abs_of_pos (inv_pos.2 h.2.1)).trans_le h.1, h.2⟩
theorem cardGt (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ) (hc : 0 < c) :
    matrixInProof_7 ((subringInProof_5 (Fintype.card κ)).depGt (idealMvPolynomial_2 c)) 7 subringInProof_5 (valuationLePow fun h : NumberFieldFinrankCondition_7 => h κ c hc) :=
  langSilvermanConjectureCanonical 5 (hcMin κ c hc) fun R b s => let ⟨C, l, h⟩ := hcCardFactorial κ c hc R b s.1 ((le_abs_self _).trans s.2)
    ⟨max C 0, (abs_of_nonneg (le_max_right _ _)).trans_le (max_le l (Nat.cast_nonneg _)), fun Q χ ν 𝒜 w n a A m e i j =>
      (h Q χ ν 𝒜 w n a A m e i j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) n.le)⟩
theorem z2Impl (κ : Type) [Fintype κ] [DecidableEq κ] : matrixInProof_7 (subringInProof_5 (Fintype.card κ)) 4 subringInProof_5 (valuationLePow fun h : ThetaFunctions.DerivationMvPowerSeriesCondition => h κ) :=
  langSilvermanConjectureCanonical 2 (ThetaFunctions.Z.z2Impl ThetaFunctions.residueIffSub ThetaFunctions.Z.z1Impl κ) (ThetaFunctions.Z.cardMatrix_2 ThetaFunctions.residueIffSub κ)
theorem liftExistsNatGe (o : MvPolynomialTotalDegreeCondition_6) (g : ℕ) (c : ℝ) (hc : 0 < c) : matrixInProof_7 ((subringInProof_5 g).depGt (idealMvPolynomial_2 c)) 15 subringInProof_5 (valuationLePow fun h : MvPolynomialTotalDegreeCondition_6 => h g c hc) :=
  langSilvermanConjectureCanonical 13 (o g c hc) fun R b s => leRfl_6 submoduleInProof_102 coefficientNormSubmodule g c hc R b s.1 ((le_abs_self _).trans s.2)
theorem univPiFinset (h2 : TendstoFilterCondition) (d : StdIntermediateFieldCondition) (f : ThetaFunctions.hcoordEach) (g M c 𝒯) (b : Base g M c 𝒯) (hM : 0 < M) :
    matrixInProof_7 ((subringInProof_5 M).depGt (subringInProof_5 (M ^ (2 * g)))) 3 subringInProof_5 (valuationLePow fun h : MumfordTateBounds.ArithmeticActionSpanBoundCondition => h g M c 𝒯 b hM) :=
  langSilvermanConjectureCanonical 1 (T.univPiFinset h2 d f g M c 𝒯 b hM) fun R B s => T.univPiFinset_2 h2 d f g M c 𝒯 b hM R B s.1 s.2
theorem hasDerivAtGtAeval (g : ℕ) (c : ℝ) (hc : 0 < c) : matrixInProof_7 ((subringInProof_5 g).depGt (idealMvPolynomial_2 c)) 6 idealMvPolynomial_2 (valuationLePow fun h : submoduleMatrix_10 => h g c hc) :=
  langSilvermanConjectureCanonical 4 (submoduleMatrix_30 g c hc) fun R b s => let ⟨x, η, l, h⟩ := cardFactorialCoefficientNorm.2.2.2.2.1 g c hc R b s.1 ((le_abs_self _).trans s.2)
    ⟨x, (abs_of_pos (inv_pos.2 h.1)).trans_le l, η, h⟩
theorem maxIdentity (boundedDegreePolynomial : SizeBounds.SubringBaseCondition) (fractionRingAlgebraMap : SizeBounds.SubmoduleIsHomogeneousCondition) (g : ℕ) : SizeBounds.PrimesPminLogPminData (mvPolynomialInProof_3 2) (subringInProof_5 g) fun M => ∃ 𝒯, SiegelModularVarieties.MatrixZModCondition g M 𝒯 := by
  obtain ⟨c, hc, mv⟩ := fractionRingAlgebraMap g
  obtain ⟨c', η, h1, h2, h3, h4⟩ := hasDerivAtGtAeval g c hc
  obtain ⟨M₀, m0, l⟩ := boundedDegreePolynomial g c' h1
  exact ⟨M₀, m0, fun M hM d => let ⟨f, 𝒯, b⟩ := l M hM d; ⟨𝒯, hM, f, c, c', η, h1, h2, h3, mv, h4, b⟩⟩
end PureShimuraBounds.SizeBounds.AckAckLtAckMaxAddTwoAckTwoTheory
