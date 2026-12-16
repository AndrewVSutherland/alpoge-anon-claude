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

theorem freeAlgebraLePow (lv : F.CanonicalHeightsImpl) (go : MixedSiegelBounds.SubringSubCondition_2) (comapIffValuation : SubmonoidEndCardConditionCondition) (sp : ValuationConditionLieCondition) (mulIdentity_28 : SubmonoidEndIntermediateField_3) (mu : CardFactorialCondition) : ValuationConditionSubCondition := by
  intro n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R starIdentity_2 cs natDegreeEqQ q0 matrixInProof_82 bal valueEqZero_22
  have G := (go g' M (valueEqZero_22.mono (by norm_num) le_add_self)).good
  have l := G.maxIdentity
  obtain ⟨hAckBound, smImpl, -⟩ : PureShimuraBounds.mvPowerSeries_3 B.D R := starIdentity_2.2.2.1.1
  replace hAckBound : ContainsSpecialLinearImpl R := hAckBound
  obtain ⟨R', h⟩ := exists_nat_ge ‖B.D.y₀‖
  have finrankEqProd : CondSuccCondition B.D (R + R') := ⟨hAckBound.mono le_self_add, ⟨smImpl.1.trans le_self_add, fun i j k => (smImpl.2 i j k).trans (Int.ofNat_le.2 le_self_add)⟩,
    _, mem_connectedComponentIn B.D.mem, fun i => (norm_le_pi_norm _ i).trans (h.trans (Nat.cast_le.2 le_add_self))⟩
  obtain ⟨_, -, hc⟩ := comapIffValuation B.D g' m c _ finrankEqProd ⟨cs.1.trans le_self_add, cs.2.1.trans le_self_add,
    fun _ _ _ => logHeightBound_2 (cs.2.2.1 _ _ _) le_self_add, fun _ _ _ => logHeightBound_2 (cs.2.2.2 _ _ _) le_self_add⟩ q τ q0 bal natDegreeEqQ
  obtain ⟨y, u, tr, -⟩ := sp _ _ finrankEqProd
  obtain ⟨𝒥, polynomialMvPolynomial⟩ := mulIdentity_28 _ _ _ _ _ _ y u hc tr
  have ms := fun y u => (natDegreeEqQ y u).1.1
  obtain ⟨C, C0, hC⟩ := detDistinct_4 polynomialMvPolynomial ms
  have b1Impl := cardFactorial_2 (cs.1.trans (le_self_add : R ≤ R + M)) le_add_self
  have submoduleInProof_8 := (mu g' M _ l).1
  have M0 := valueEqZero_22.1
  have b0Impl : 0 < 8 * M ^ 2 * (Fintype.card (toLexInProof g' M)).factorial := by positivity
  have evalIdentity : Even (8 * M ^ 2 * (Fintype.card (toLexInProof g' M)).factorial) := ((show Even 8 from ⟨4, rfl⟩).mul_right _).mul_right _
  generalize 8 * M ^ 2 * (Fintype.card (toLexInProof g' M)).factorial = b at b1Impl submoduleInProof_8 b0Impl evalIdentity
  replace hAckBound := hAckBound.mono (le_self_add : R ≤ R + M)
  have k : ∀ y ∈ B.D.X, ‖𝒥 y ^ b‖ ^ 2 * AutomorphicForms.cardEqT B.D y ^ (2 * q * b) = (C * ((τ y).map im).det) ^ b := fun y u => by
    rw [norm_pow, pow_right_comm, pow_mul, ← mul_pow, (hC y u).2]
  refine ⟨2 * b, integralBoundEqMin hAckBound (.mul .ackBound b1Impl.mono), 2 * q * b, integralBoundEqMin hAckBound (.mul (.mul .ackBound (.subInProof_2 (matrixInProof_82.trans le_self_add))) b1Impl.mono),
    fun y => 𝒥 y ^ b, ⟨⟨by positivity, by positivity, (mvPolynomialInProof_2.differentiableAtGtTop _).pow_mem polynomialMvPolynomial.differentiableAtGtTop.1 b, fun i => matrixAIdentityGt_2 polynomialMvPolynomial ms (u := (spanBound M · i)) (G.base.differentiableAtGtTop i)⟩,
      ?_, ?_, fun y₁ u₁ => ?_⟩, ms⟩
  · rintro δ ⟨δ', v, t⟩
    refine ⟨mvPolynomialInProof_2.subgroupEquiv_2 lv t.1, fun y u => ?_⟩
    obtain ⟨s, -, hs⟩ := ((SiegelModularVarieties.submoduleMatrix_24 _ M _ l).1 δ').1 v _ (ms y u)
    exact ⟨s, (congrArg (spanBound M) (t.2 y u)).trans hs, arithmeticActionEqCastGt_2 polynomialMvPolynomial ms l (valueEqZero_22.aDvdM (by norm_num) (cardLeMinpoly 9 (by omega))) evalIdentity submoduleInProof_8 v t u hs⟩
  · obtain ⟨C₁, _, _, _, -, -, -, -, s⟩ := sqrtBound l
    refine ⟨(C₁ / C) ^ b, fun y u => (one_le_pow₀ (n := b) (s _ (ms y u)).1).trans_eq ?_⟩
    rw [k y u, show 2 * (2 * b) = 4 * b by ring, pow_mul, ← mul_pow, ← mul_pow, mul_left_comm _ C, ← mul_assoc (C₁ / C),
      div_mul_cancel₀ _ C0.ne']
  · obtain ⟨U, hU, u⟩ := G.base.aevalIdentity_3 _ (ms _ u₁)
    refine ⟨_, integralBoundEqMin hAckBound (.pow .ackBound (.subInProof_2 (cs.1.trans le_self_add))), _, SubdomainZilberPink.subringConditionYPairCondition_2.prodMemMvPolynomial l hU, by simpa only [map_prod, eval_X] using u,
      fun j => (spanBoundLeK l hU j).elim fun K hK => ⟨(C ^ (4 ^ g' + j) * K) ^ b, fun y u => ?_⟩⟩
    have := (ms y u).2.det_pos
    rw [k y u, ← mul_assoc 2, pow_mul, pow_right_comm (C * _), ← mul_pow, mul_pow C, mul_left_comm]
    simp only [map_prod, eval_X]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hK _ (ms y u)) (by positivity)) b

end MixedShimuraBounds.commuteInProof
