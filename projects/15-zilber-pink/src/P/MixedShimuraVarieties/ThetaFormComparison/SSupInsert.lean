import P.MixedShimuraVarieties.ThetaFormComparison.OneLeProd

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.commuteInProof
open Matrix Complex PureShimura PureShimura.L MixedShimura.S MvPolynomial
open MixedShimura hiding toLexInProof
open SiegelModularVarieties (Pt toLexInProof idealMvPowerSeries_2 pNeEval spanBound MatrixZModCondition univFilter_2)
open OptimalSubvarieties (co detEqUniv ssImpl rankLeMinpoly elimAddCases Ox)
open SiegelOptimalBounds (E Le ContainsSpecialLinearImpl polynomialIdentity_2 integralBoundEqMin cardLeMinpoly)
open PureShimuraBounds.B
variable {g M R : ℕ} {𝒯 : Finset (Finset (toLexInProof g M))}

theorem matrixInProof_186 {q : ℚ} (h : PureShimuraBounds.IsAlgebraicSubringCondition R q) : PureShimuraBounds.matrixInProof_38 R q := by
  obtain ⟨P, p0, d, c, e⟩ := h
  refine ⟨?_, PureShimuraBounds.K.OptMemAlgebraicClosureIffTheory.den p0 c e⟩
  obtain ⟨P', p1, -, c', e'⟩ := PureShimuraBounds.K.OptMemAlgebraicClosureIffTheory.fderivIdentity p0 c d e
  obtain rfl | z := eq_or_ne q 0
  exacts [Nat.zero_le _, Rat.den_inv_of_ne_zero z ▸ PureShimuraBounds.K.OptMemAlgebraicClosureIffTheory.den p1 c' e']
theorem sSupInsert (li : CardCondition_2) : mvPolynomialIdeal_2 := fun n D μ₀ h₀ g r B 𝔲 e R ⟨smImpl, grImpl, mulBoundInProof, sα, subalgebraInProof_270, _⟩ => by
  obtain ⟨hAckBound, sd, -⟩ : PureShimuraBounds.mvPowerSeries_3 B.D R := mulBoundInProof.1
  replace hAckBound : ContainsSpecialLinearImpl R := hAckBound
  refine ⟨cardLeMinpoly 3 smImpl.1, cardLeMinpoly 3 (le_add_self.trans grImpl), fun i p p' => logHeightBound_2 (matrixInProof_186 (subalgebraInProof_270 i p p')) (SiegelOptimalBounds.rBound 3 R), fun t h A A0Impl b i => ?_⟩
  have cd : Fintype.card ((idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r)) ⊕ Fin B.D.n) ≤ E 1 R := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact integralBoundEqMin hAckBound (.add (.mul (.add (.subInProof_2 grImpl) (.subInProof_2 grImpl)) (.add (.subInProof_2 grImpl) (.subInProof_2 grImpl))) (.subInProof_2 sd.1))
  obtain ⟨Q, hQ, ht⟩ := li _ _ _ (fromRows (of fun p i => e.ρ (Pi.single i 1) p.1 p.2) e.α) (hAckBound.E 1) cd
    ((Fintype.card_fin n).trans_le (cardLeMinpoly 1 smImpl.1)) (by
      rintro (p | p) j
      exacts [logHeightBound_2 (matrixInProof_186 (subalgebraInProof_270 j p.1 p.2)) (SiegelOptimalBounds.rBound 1 R), logHeightBound_2 (matrixInProof_186 (sα p j)) (SiegelOptimalBounds.rBound 1 R)])
  generalize hP : fromRows (of fun (p : idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r)) i => e.ρ (Pi.single i 1) p.1 p.2) e.α = P at hQ
  have inj : ∀ x, P *ᵥ x = 0 → x = 0 := fun x z => by
    subst hP
    refine e.inj.2.1 x (Matrix.ext fun p p' => Eq.trans ?_ (congrFun z (.inl (p, p')))) (funext fun j => congrFun z (.inr j))
    conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
    simp [Matrix.sum_apply, mulVec, dotProduct, mul_comm]
  have MvPolynomialIccCondition : Q * P = 1 := aEqB_2 fun v => sub_eq_zero.1 (inj _ (by
    rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, hQ, one_mulVec, sub_self]))
  have valuationLePow : ∀ p, |(mvPolynomialInProof_5 ℝ P *ᵥ t) p| ≤ A := by
    subst hP
    rintro (p | p)
    · simpa [mvPolynomialInProof_5, mulVec, dotProduct, mul_comm] using b p.1 p.2
    · have := congrFun (RankTransposeToCTheory.mvPolynomialEqZero_17 e (k := 1) (generalLinearGroupMembership ofRealHom h)) p
      refine (abs_eq_zero.2 (ofReal_eq_zero.1 ?_)).trans_le A0Impl
      simpa [mvPolynomialInProof_5, mulVec, dotProduct] using this
  rw [← one_mulVec t, ← show mvPolynomialInProof_5 ℝ (1 : FlipCondition n ℚ) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one, ← MvPolynomialIccCondition, mvPolynomialIdentity_15, ← mulVec_mulVec]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((E 2 R : ℝ) * A) fun p _ => ?_).trans ?_)
  · rw [abs_mul]
    refine mul_le_mul ?_ (valuationLePow p) (abs_nonneg _) (Nat.cast_nonneg _)
    have := arithmeticActionLeC (ht i p)
    rw [SiegelOptimalBounds.addIdentity_3] at this
    exact show |((Q i p : ℚ) : ℝ)| ≤ E 2 R by exact_mod_cast this
  · rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (polynomialIdentity_2 hAckBound (.mul (.subInProof_2 (SiegelOptimalBounds.up cd)) (.subInProof_2 le_rfl)))) A0Impl
end MixedShimuraBounds.commuteInProof
