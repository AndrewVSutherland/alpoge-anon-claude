import P.IntegralShimuraModels.FrobeniusCongruences.AIdentityRationalPointCondition
import P.PureShimuraBounds.CongruenceSpans.DifferentialRatFunc

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.HeckeFrobenius.Q
open Matrix PureShimura.L PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate PureShimura.IntegralExpansions
open PureShimura.HeckeFrobenius.P hiding mvPolynomialInProof_3
open PureShimura.AdelicGaloisAction.ShimuraDatumOperations (mulIdentity_7 injectiveInProof_5)
open PureShimura.AdelicGaloisAction (PrimrecConstCondition isAlgebraicIff mapMatrixIdentity_8 expSym_3 isSymmInProof expSym_2 expSym_5 expSym_4 linExpSym matrixEqZero_4 subMembershipLePow)
open PureShimura.matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv subalgebraMvPolynomial DimFinrankCondition ContainsSpecialLinearImpl idealEqFinrank algebraicIndependentEqZero mvPolynomialInProof_3 ActValidCondition MvPolynomialIsHomogeneousCondition_4 submoduleAddSubmonoid)
variable {D : Dt} {p d M N j e : ℕ} {v : valuationSubringInProof p} {V : ValuationSubring ℂ} {C : D.BaseBaseIsAlgebraicYData} {T : subgroupInProof} {o : SubgroupMatRangeMatData T D} {m : T.AlgebraicNumbersMatrixIntermediate} {g g' : T.G}
  {γ γ' : memPts D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → FlipCondition D.n ℤ} {E : FlipCondition D.n ℂ} {c y y' : MatrixMvPolynomialCondition D.n ℝ} {𝔱 : CoeffConstantZeroCondition D.n}

theorem existsMvPowerSeriesMatrix {I τ} (c : OverValuationCondition m V x I τ) {t : ℂˣ} (u : V.valuation t.1 = 1) :
    ∃ τ', OverValuationCondition m V (t • x) I τ' := by
  obtain ⟨θ, h⟩ := linearIndependentGtSubmodule (constantCoeffEqAdd (a := fun b => (t.1⁻¹ • MvPowerSeries.X b : matrixInProof_9 T ℂ)) (fun b => by simp) τ) (MvPowerSeries.C t.1)
  obtain ⟨d, k, n⟩ := c.2.1
  have e : ∀ f, MvPowerSeries.constantCoeff (θ f) = T.ev (t • x) f := fun f => by
    rw [fEqRange f, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [h j _ (matrixGam f j), map_mul, map_pow, constantCoeffIdentity_10, c.2.2.1, MvPowerSeries.constantCoeff_C, mul_comm]; exact (matrixGam f j t x).symm
  refine ⟨θ, motiveMulMem c.1 u, ⟨d, k, ?_⟩, e, fun b => by
    rw [h 1 _ (m.z1Impl _), addIdentity_455 _ _ (c.2.2.2 b), show T.ev (t • x) _ = _ from m.z1Impl _ t x, pow_one, pow_one, add_mul, ← map_mul, mul_comm,
      mul_comm _ (MvPowerSeries.C _), ← MvPowerSeries.smul_eq_C_mul, smul_inv_smul₀ t.ne_zero]⟩
  rw [show T.ev (t • x) _ = _ from IntegralExpansions.P.matrixDegree_2 d I t x, map_mul, map_pow, u, one_pow, one_mul, n]
theorem detMatrixInj_2 (epImpl : GaloisActionOnPoints.IsAlgebraicSubringCondition_2) (e2 : GaloisActionOnPoints.OfRealCondition) (tendstoGtAtTop_2 : AdelicGaloisAction.ExpSymSubgroupCondition) : CardConditionSubmonoidEndCondition := by
  intro _ detMatrix subtypeEqIdeal _ _ inj matrixMemSubgroup tor factorialBoundRec factorialBoundIdentity fkImpl traceEqZero pderivGt t1 rec tyInProof denseInProof_3 tyInProof_2 tyInProof_3 S al D c 𝔱 factorialBound m₀ m0'
  obtain ⟨T, o, m, is⟩ := towerImpl detMatrix (S.C D)
  obtain ⟨b1Impl, b2Impl⟩ := factorialBoundIdentity D _ 3 T o m three_pos dvd_rfl is
  obtain ⟨x, rfl, r⟩ := b1Impl c (pderivGt D c 𝔱 factorialBound).1
  obtain ⟨E, P, idealSpan⟩ := continuousLinearMapProj epImpl e2 tendstoGtAtTop_2 D
  obtain ⟨f1, f2⟩ := aIdentity_5 fkImpl traceEqZero is r (pderivGt D _ 𝔱 factorialBound).1
  have R := rec D (S.C D) _ 𝔱 ⟨S⟩ factorialBound
  refine ⟨(tyInProof_2 S al D _ 𝔱 factorialBound).1, impValuationSubring (maxGt (maxGt (denseInProof_3 S al D _ 𝔱 factorialBound m₀ m0') (tyInProof S al D _ 𝔱 3 T o m factorialBound three_pos dvd_rfl is))
    (primeImp (coprimeGt three_pos))) fun l _ lp ⟨⟨d1, d2⟩, expLeNorm⟩ => impValuationSubring (maxGt (maxGt (maxGt (maxGt d1 (tor D _ 𝔱 (3 * m₀) factorialBound
      (by positivity))) (maxGt (tyInProof_2 S al D _ 𝔱 factorialBound).2 (tyInProof_3 S al D _ 𝔱 3 T o m factorialBound three_pos dvd_rfl is rfl)))
      (maxGt (maxGt R.1.2 R.2) (maxGt f2 (factorialBoundRec D _ 3 T o m three_pos dvd_rfl is _ 𝔱 l factorialBound R lp (lp.coprime_iff_not_dvd.1 expLeNorm.symm) d2))))
      (primeImp (maxGt_2 (maxGt_2 (maxGt_2 b2Impl idealSpan) (coprimeGt three_pos)) (maxGt_2 f1 (impPrimeGt ((subtypeEqIdeal T m m).2 x r)))))) ?_⟩
  rintro p v hp ⟨⟨⟨⟨totalDegreeIffEval, tr⟩, mapDomainEqDegree, fr⟩, ⟨rc, finsuppAntidiagIffDegree⟩, f2, toAffinePoint⟩, ⟨⟨⟨G, integrableGt, -, b3Impl, -⟩, i⟩, p3Impl⟩, f1, pt⟩
  obtain ⟨δ', ty⟩ := tr _ (t1 D _ 𝔱 factorialBound).1
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 ⟨_, ty.1.choose_spec⟩
  have ty' : PrimrecPrimrecRelCondition v (o.pr x) 𝔱 (o.mat δ) := matrixMapApply (Dvd.intro _ rfl) ty
  obtain ⟨I, τ₀, c₀⟩ := (inj T m v.V p G _).1 pt
  have z1Impl := (valuationIdentity_32 G c₀).2
  have z0 : T.ev x (m.z (I 0)) ≠ 0 := fun z => by simp [z] at z1Impl
  have q : ∀ l, T.ev ((Units.mk0 _ z0)⁻¹ • x) (m.z l) = (T.ev x (m.z (I 0)))⁻¹ * T.ev x (m.z l) := fun l => (m.z1Impl l _ x).trans (by simp)
  obtain ⟨τ, c⟩ := existsMvPowerSeriesMatrix c₀ (t := (Units.mk0 _ z0)⁻¹) (by simp [z1Impl])
  obtain ⟨s, Φ, B, h⟩ := toAffinePoint δ _ I τ ty' (secAdjoinIffEq _ x) (fun l => q l ▸ mul_mem (inv_mem (r _)) (r l)) c
  obtain ⟨w, W⟩ := matrixMemSubgroup T m v.V p G _ I τ c
  obtain ⟨j, f, specInProof, fd, pairIdentity, h⟩ := h w W
  obtain ⟨k, H, H1, H2⟩ := (b3Impl rfl).2 j f specInProof fd
  have singleMembership : ∀ {σ}, v.IsAlgebraicValuationCondition σ → IsAlgebraicCoeffCondition v.V 1 σ := fun F a h _ => by rw [pow_one]; exact F a h
  refine ⟨_, ⟨ty, fun h a b => tr h ⟨a, b⟩, fun σ F => (F.elim (fun F => f2 σ fun a h _ => F a h) fun F => f1 σ (singleMembership F)).imp_right And.left,
    totalDegreeIffEval.1, mapDomainEqDegree, ⟨fun σ y' u F n M j a => ?_, k, H, H1, secAdjoinIffEq _ x ▸ (H2 _ c.1).2 pairIdentity, fun y un => ?_⟩, fun σ u π F => finsuppAntidiagIffDegree σ u π (singleMembership F)⟩,
    totalDegreeIffEval.2, (b3Impl rfl).1⟩
  · obtain ⟨u₀, n₀⟩ := (f2 σ fun a h _ => F a h).2.1
    obtain ⟨β, b, rfl, e⟩ := existsSubMembershipY n₀ n
    have M0 := Nat.mul_pos three_pos (nPos hp a)
    obtain ⟨g, g1, g2⟩ := matIdentity_2 is b
    refine ⟨β, b, ?_, (powIffEqv P i hp M0 (zModIdentity n)).1 (eqvENoncommRing P i (eqvSubmodule_3 P i β.1 ((rc _ j (p3Impl.mul_left a)).2 _ ty' σ u₀ (fun a h _ => F a h) n₀))
      (mulIdentity_7 β.1 _ ▸ eqvExpSym P i (isSymmInProof (e _ (Nat.mul_pos M0 (pow_pos hp.pos j))))))⟩
    rw [← secAdjoinIffEq (Units.mk0 _ z0)⁻¹ x, ← o.eqv, ← secAdjoinIffEq s, B.pb.2, ← arithmeticActionIdentity_41 g2]
    exact impMulDivCancel ((integrableGt _).2 ⟨1, by rw [one_smul]; exact c.1.smul g1⟩)
  · obtain ⟨z, rfl⟩ := o.im.1.ge un.choose_spec.1.1
    obtain ⟨t, a⟩ := (integrableGt z).1 ⟨_, un.choose_spec.1⟩
    rw [← secAdjoinIffEq t z] at un ⊢
    obtain ⟨g, g1, -, g2⟩ := fr s δ Φ _ I τ w _ ty' (secAdjoinIffEq _ x) (by rw [q, inv_mul_cancel₀ z0]) B W a fun g b =>
      h _ (by rw [← m.fMembership_3 specInProof g b, T.algebraicNumbersIdentity]; exact (H2 _ a).1 un)
    obtain ⟨γ, b, b'⟩ := (subMembershipIff_3 is).1 g1
    exact ⟨γ, b, by rwa [map_mul, b'] at g2⟩

end PureShimura.HeckeFrobenius.Q
