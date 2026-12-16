import P.PadicFrobeniusMethod.WeightSupportedMatrices.GrpRat
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveInputBounds.LogBound
import P.PadicFrobeniusMethod.FrobeniusProofAssembly.TopConditionCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.A
open Matrix Finset PureShimura.L
open Real (log log_pow log_le_self log_natCast_nonneg log_nonneg)
section
variable {n c c₀ q : ℕ} [Fact q.Prime] {L : LieLattice n} {h : MatrixMvPolynomialCondition n ℚ_[q]} {E : ℤ → FlipCondition n ℚ_[q]} {τ τ' κ κ' : FlipCondition n ℚ_[q]}
variable (H : CastCharZeroIntegerData L c h E)
include H
end
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p N N' : ℕ} {a b g : FlipCondition D.n (expAevalIdentity p)} {𝔱 : CoeffConstantZeroCondition D.n} {π : FlipCondition D.n ℚ}
theorem powBoundInProof_1132 (s c₁ c₂ : ℕ) : PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.Y.subringInProof_5 s).depGt ((PureShimuraBounds.Y.subringInProof_5 c₁).depGt (PureShimuraBounds.Y.subringInProof_5 c₂))) (PureShimuraBounds.Y.mvPolynomialInProof_3 1) PureShimuraBounds.Y.subringInProof_5 fun (K : ℕ) => ∀ (Z a l : ℝ) (N p : ℕ), Le Z a 1 → Le Z l 2 → Le Z p 1 → Le Z N 1 →
    (a + (p + ((p ^ s + 1) * ((3 * N * p) ^ c₁ + 1) : ℕ) * l) + 2) ^ c₂ ≤ Z ^ K :=
  ⟨_, fun _ _ _ _ _ a l p N => (((a.add (p.add ((((p.valuationIdentity_7 s).sumLeMul (Le.c a.1 1)).dNotMemAdjoin ((((((Le.c a.1 3).dNotMemAdjoin N).dNotMemAdjoin p).valuationIdentity_7 c₁).sumLeMul
    (Le.c a.1 1)))).mul l))).add (Le.c a.1 2)).pow c₂).2.2⟩
variable [Fact p.Prime]
omit [Fact p.Prime] in
theorem selGrp_8 (grp : MvPolynomialTopCondition_7) (withLpEqStar : MvPolynomialTopCondition_21) (logPos_2 : MvPolynomialTopCondition_37) (rat : MvPolynomialTopCondition_20) (wr : CharZeroCastCondition) (auImpl : SpecialPointFrobenius.DetMatrixCondition_2) (f1 : ThetaFunctions.hcoordEach) (hasDerivAtEqEta : SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldPrimeCondition)
    (valuationBound_5 : PureShimuraBounds.EffectiveWitnesses.AnalyticAtFderivCondition_3) (ch : NumberFieldDifferentiableOnCondition → E.MatrixTopCondition_2) : MvPolynomialTopCondition_143 := fun valuationSubringValuation D C g selImpl => by
  obtain ⟨c₀, c0, grp⟩ := grp D C g selImpl
  obtain ⟨c1, -, withLpEqStar⟩ := withLpEqStar D C g selImpl
  obtain ⟨c2, -, logPos_2⟩ := logPos_2 D C g selImpl
  obtain ⟨c3Impl, -, rat⟩ := rat D C g selImpl
  obtain ⟨c, c', logBound_260⟩ := logBound_260 wr auImpl f1 hasDerivAtEqEta valuationBound_5 (ch valuationSubringValuation) D
  obtain ⟨K₀, hK⟩ := powBoundInProof_1132 (g.s.N * g.s.N) c2 c'
  refine ⟨c₀ + c1 + c2 + c3Impl + K₀ + 3 + K₀ * (c₀ * c) * 4, by omega, fun p _ e he hc P b γ θ N a 𝔱 δ N₀ j bs cN hθ θy grpInProof_2
    ⟨isNonarchimedeanFactorial, ⟨x, mt⟩, tg⟩ i f inlInr_2 integrableGt totalDegreeIffEval => ?_⟩
  obtain ⟨submonoidInProof, G2, MvPolynomialIdealCondition, -, AddValuationCondition⟩ := grp p e he (by omega)
  obtain ⟨subringInProof_8, r1, r2⟩ := rat p e he (by omega) P b γ bs
  replace withLpEqStar := (withLpEqStar p e he (by omega)).2
  replace logPos_2 := logPos_2 p e he (by omega) 3 N γ (matrixInProof_10 p θ)
  subst he
  have h3 : 3 < p := by omega
  have existsNumberFieldFinrank := subringCover MvPolynomialIdealCondition
  have I := (submonoidInProof e.subfieldOneMem (.inl (.inr rfl))).2
  obtain ⟨π, pj, logBound_260⟩ := logBound_260 𝔱 x δ N₀ j mt i f inlInr_2 integrableGt totalDegreeIffEval
  have a0 := log_natCast_nonneg N₀
  have z1Impl : (p : ℝ) ≤ N * p := by exact_mod_cast Nat.le_mul_of_pos_left p hθ.1
  have z2Impl : (N : ℝ) ≤ N * p := by exact_mod_cast Nat.le_mul_of_pos_right N (by omega)
  have powMemAddSubmonoid : (K₀ : ℝ) + 3 ≤ p := by exact_mod_cast (by omega : K₀ + 3 ≤ p)
  have finCasesExacts := K₀.cast_nonneg (α := ℝ)
  generalize hZImpl : N * p + log N₀ = Z
  have DerivationMvPowerSeriesCondition : 2 ≤ Z := by linarith
  have hMap_4 := one_le_pow₀ (n := K₀) (show 1 ≤ Z by linarith)
  obtain ⟨s, sc, hs⟩ := lNeCard (fun q ⟨u, _⟩ => u.out.pos) (by omega) a0 hMap_4 logBound_260 (hK Z _ _ N p ⟨DerivationMvPowerSeriesCondition, a0, by linarith⟩
    ⟨DerivationMvPowerSeriesCondition, log_nonneg hMap_4, by
      rw [log_pow, pow_two]; exact mul_le_mul (by linarith) (log_le_self (by linarith)) (log_nonneg (by linarith)) (by linarith)⟩
    ⟨DerivationMvPowerSeriesCondition, by linarith, by linarith⟩ ⟨DerivationMvPowerSeriesCondition, N.cast_nonneg, by linarith⟩) _ le_rfl
  let ε := finProdFinEquiv.trans (equivFinOfCardEq sc).symm
  obtain ⟨Q, idealAddSubmonoid_3, hQ⟩ : ∃ Q : _ × _ → primesSubringMonomial p, Function.Injective Q ∧ ∀ t, InjInjectivePadicValNatData D c π (Q t).1.1 ∧ ((Q t).1.1 : ℝ) ≤ Z ^ K₀ :=
    ⟨fun t => ⟨⟨ε t, (hs _ (ε t).2).1.elim fun u _ => u.out⟩, (hs _ (ε t).2).2.1⟩,
      fun t t' u => ε.injective (Subtype.ext (congrArg (·.1.1) u)), fun t => ⟨(hs _ (ε t).2).1, (hs _ (ε t).2).2.2⟩⟩
  choose τ m t1 ta totalDegreeIffEval lc using fun t => rankLeMinpoly h3 G2 (fun g u => (withLpEqStar g u).1) c0 (Q t) (AddValuationCondition _) isNonarchimedeanFactorial pj (hQ t).1
  obtain ⟨a1, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -, hCopy, -⟩ := id bs
  have hMatrixIdentity_17 : KillingFormToSubmoduleCondition P (P.existsDetNatAbs (matrixInProof_10 p θ)) := polynomialIdentityEqIdeal SubmoduleSubalgebraMonoConditionData.reflImpl (SubmoduleSubalgebraMonoConditionData.symm ⟨N, θ, cN, hθ, θy.symm, by
    change P.a * _ = _; rw [a1, one_mul, mul_one]⟩) (a1 ▸ K.oneMemExistsSingle) (intermediateFieldFrame.reflImpl ok.1)
  have cjImpl : ∀ t z, τ t * z = z * τ t → (τ t)⁻¹ * z * τ t = z := fun t z u => by
    rw [mul_assoc, ← u, ← mul_assoc, K.mulEqOne_5 h3 (G2 (m t)), one_mul]
  choose i₁ _ i₂ _ ne κ hExistsSingleMembership_2 hOneBound_26 hNormEqBy hMulEqLeMulOfOneLeLeft_3 hLtInProof using fun k => logPos_2 _ univ (fun _ => P) (fun i => τ (k, i)) ⟨three_pos, dvd_rfl, K.c3Impl h3⟩
    (by simp) (K.matrixMemSubgroupZMod hθ) fun i _ => have u := (tg _ (m (k, i))).1.2 (ta _)
      ⟨subringInProof_8, hMatrixIdentity_17, G2 (m _), by rw [cjImpl _ _ u.1]; exact onePosOfMulEqOne h3 hCopy, by rw [cjImpl _ _ u.2]; exact matrixInProof_666 hθ⟩
  choose jjImpl st using fun k => r2 _ (hOneBound_26 k) (powBoundCoprimeMatrix h3 (hLtInProof k))
  have w := fun k => (r1 _ _ (st k)).2 (hNormEqBy k)
  have finiteSet_10 : ∀ g ∈ ChevalleyGroups.G e.H ⊤ e.W.toSubring, e.I g := fun g h => ChevalleyGroups.aMembership_3 (e.starIdentity (by omega)) h
  obtain ⟨F, hF⟩ := e.idealInclusion e.s.N
  obtain ⟨k₁, k₂, mulIdentity_16, algebraMapIdentity_6⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k => F (jjImpl k)) (by simp)
  have hPowBoundIdentity := fun k => mulPosCastMul_2 (mulPosCastMul_2 (totalDegreeIffEval (k, i₁ k)) (onePosOfMulEqOne h3 (hExistsSingleMembership_2 k))) (isUnitNonsingInvIffNonsingInv (totalDegreeIffEval (k, i₂ k)))
  have subIffIdeal : ev (Q (k₂, i₂ k₂)) ((τ (k₂, i₁ k₂) * κ k₂ * (τ (k₂, i₂ k₂))⁻¹)⁻¹ * (τ (k₁, i₁ k₁) * κ k₁ * (τ (k₁, i₂ k₁))⁻¹)) =
      ev _ (τ (k₂, i₂ k₂)) * ev _ ((κ k₂)⁻¹ * κ k₁) := by
    have o := fun i => t1 (k₁, i) _ (idealAddSubmonoid_3.ne (a₁ := (k₂, i₂ k₂)) fun u => mulIdentity_16 (congrArg Prod.fst u).symm)
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (K.mulEqOne_4 h3 (G2 (m (k₂, i₂ k₂))))]
    simp only [map_mul, (o _).1, (o _).2, (t1 (k₂, i₁ k₂) _ (idealAddSubmonoid_3.ne (a₁ := (k₂, i₂ k₂)) fun u => ne k₂ (congrArg Prod.snd u).symm)).2,
      mul_one, one_mul, mul_assoc]
  have L : ∀ t, Le Z ((Q t).1.1 ^ (c₀ * c) : ℕ) (K₀ * (c₀ * c)) := fun t => Le.valuationIdentity_7 ⟨DerivationMvPowerSeriesCondition, Nat.cast_nonneg _, (hQ t).2⟩ _
  have ddImpl := mulPosCastMul_2 (isUnitNonsingInvIffNonsingInv (hPowBoundIdentity k₂)) (hPowBoundIdentity k₁)
  obtain ⟨η, hη⟩ : ∃ η : _ → FlipCondition D.n (expAevalIdentity p), ∀ k, τ (k, i₁ k) * κ k * (τ (k, i₂ k))⁻¹ = η k := ⟨_, fun _ => rfl⟩
  simp only [hη] at hOneBound_26 hNormEqBy hMulEqLeMulOfOneLeLeft_3 hLtInProof st subIffIdeal ddImpl
  have ilImpl := K.mulEqOne_5 h3 (G2 (hOneBound_26 k₂))
  have ir := K.mulEqOne_4 h3 (G2 (hOneBound_26 k₂))
  have g1 := (I _ (hOneBound_26 k₂)).2.1
  have g2 := (I _ g1).2.2 _ (hOneBound_26 k₁)
  have cm : ∀ z, (∀ k, η k * z = z * η k) → (η k₂)⁻¹ * η k₁ * z = z * ((η k₂)⁻¹ * η k₁) := fun z u => by
    rw [mul_assoc, u, ← one_mul (z * (_ * _)), ← ilImpl, mul_assoc, ← mul_assoc (η k₂), u, mul_assoc z, ← mul_assoc (η k₂), ir, one_mul]
  have R1Impl := coprimeMatrix_3 h3 existsNumberFieldFinrank (hLtInProof k₂) (G2 g2)
  rw [mulIdentity_54, ← mul_assoc, ir, one_mul] at R1Impl
  obtain ⟨j', s'⟩ := r2 _ g2 (powBoundInProof_82 h3 (powBoundCoprimeMatrix h3 (hLtInProof k₁)) R1Impl)
  have e1 : jjImpl k₂ * j' = jjImpl k₁ := ((r1 _ _ ((r1 _ _ (st k₂)).1 _ _ s').1).1 _ _ (st k₁)).2.1 (by rw [← mul_assoc, ir, one_mul])
  have gi := emptyMembership e.hH.1 (w k₂).1
  have smImpl := Loc.S.mul (finiteSet_10 _ gi.1) (hF _ _ (finiteSet_10 _ (w k₁).1) (finiteSet_10 _ (w k₂).1) (w k₁).2.1 (w k₂).2.1 algebraMapIdentity_6)
  rw [← e1, mul_sub, ← mul_assoc, gi.2.2, one_mul] at smImpl
  have t' := (tg _ g2).1.1 ⟨cm _ hNormEqBy, cm _ hMulEqLeMulOfOneLeLeft_3⟩
  refine ⟨_, j', _, _, ⟨s', cm _ hNormEqBy, fun i => ?_⟩, t', ddImpl, ?_, lc _ _ _ (K.mulMemExistsSingle (K.existsSingleMembership h3 (hExistsSingleMembership_2 k₂)) (hExistsSingleMembership_2 k₁)) subIffIdeal t'⟩
  · rw [← pow_sub_one_mul i.pos.ne']
    exact Loc.S.mul (smImpl.i.pow _) smImpl i
  · rw [mul_one, mul_one]
    exact (((L _).dNotMemAdjoin (L _)).dNotMemAdjoin ((L _).dNotMemAdjoin (L _))).up (by omega)
end PureShimura.PadicFrobenius.A
