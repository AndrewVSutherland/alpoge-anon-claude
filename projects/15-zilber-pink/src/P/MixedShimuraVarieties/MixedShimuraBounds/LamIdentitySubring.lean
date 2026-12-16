import P.MixedShimuraVarieties.MixedShimuraBounds.SubmoduleCompletionExplicitCondition
import P.MixedShimuraVarieties.MixedCaseAssembly.DerivInd
import P.SiegelSubdomainBounds.SubdomainZilberPink.CardPermSubgroup
import P.PureShimuraBounds.ZariskiClosureBounds.Range
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdelicGaloisAction.arithmeticActionSubring
open Matrix Complex SymplecticEmbeddingZilberPink.B PureShimura.mvPolynomialInProof_2 Filter Topology Metric
open SiegelModularVarieties (matrixSymplecticGroup Pt idealMvPowerSeries_2 toLexInProof submoduleAddSubmonoid SubringIsHomogeneousOneData pNeEval ofRealIdentity derivationInProof toR toC matrixInProof_37 den DifferentiableOnMatrixCondition spanBound polynomialMvPolynomial adjoinLeSubmodule IdealIndRenameBindData)
open SiegelModularVarieties.colIdentityMemValuationSubring (fractionRingAlgebraMap matrixIff coreCondition mulEqOne_16)
open PureShimura.AutomorphicForms (adjoinEqA)
variable {g : ℕ}
section
variable {D : Dt} {b : Fin D.n → matrixSymplecticGroup g ℤ} {π : Pt g → MatrixMvPolynomialCondition D.n ℝ} (h : AlgebraicNumbersMatrixIntermediate D b π)
include h
theorem AlgebraicNumbersMatrixIntermediate.frameEqArithmeticAction : ∃ (F : Pt g → FrameMatrix D.L D.y₀) (p q : ℕ), 0 < p ∧ (0 < q ∧ p + 2 * q ≤ 4 * (g * g) + g + 3) ∧ (∀ i j, ∃ (φ : matrixSymplecticGroup g ℂ →ₗ[ℂ] ℂ) (s : Pt g), ∀ τ,
    F τ i j = φ (submoduleInProof_37 τ s)) ∧ ∀ τ ∈ pNeEval g, IsFrame D.L D.y₀ (π τ) (F τ) ∧ ∀ (β : submoduleAddSubmonoid g) (γ : memPts D.n), subgroupInProof b β.1 γ.1 →
      ∃ u : Matrix _ _ ℂ, adjoinEqA D γ * of (F τ) = of (F (SiegelModularVarieties.arithmeticActionImpl β.1 τ)) * u ∧ u.det ^ p = (den β.1 τ).det ^ q := by
  obtain ⟨S, s, zMod_16⟩ := h.sym
  let B := Module.finBasisOfFinrankEq ℂ S zMod_16
  obtain ⟨l, hl⟩ := (rangeInclusion ℂ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.injectiveRangeInclusion)
  let cg : Pt g →* Module.End ℂ S := ⟨⟨fun a => (LinearMap.mulLeftRight ℂ (a, aᵀ)).restrict fun x u => (s _).2 (by
      rw [LinearMap.mulLeftRight_apply, IsSymm, transpose_mul, transpose_mul, transpose_transpose, ((s x).1 u).eq, mul_assoc]),
    LinearMap.ext fun x => Subtype.ext (show 1 * x.1 * 1ᵀ = x.1 by rw [transpose_one, one_mul, mul_one])⟩,
    fun a a' => LinearMap.ext fun x => Subtype.ext (show a * a' * x.1 * (a * a')ᵀ = a * (a' * x.1 * a'ᵀ) * aᵀ by
      simp only [transpose_mul, mul_assoc])⟩
  obtain ⟨p, q, p0, q0, natDegreeEqEval⟩ : ∃ p q : ℕ, 0 < p ∧ (0 < q ∧ p + 2 * q ≤ 4 * (g * g) + g + 3) ∧
      ∀ a : Pt g, a.det ≠ 0 → LinearMap.det (cg a) ^ p = a.det ^ q := by
    cases g with
    | zero => exact ⟨1, 1, one_pos, ⟨one_pos, le_rfl⟩, fun a _ => by rw [Subsingleton.elim a 1, map_one, map_one, det_one]⟩
    | succ m =>
      have : Nontrivial S := ⟨⟨1, (s _).2 isSymm_one⟩, 0, fun e => one_ne_zero (congrArg Subtype.val e)⟩
      have rk : Module.finrank ℂ S ≤ (m + 1) * (m + 1) := S.finrank_le.trans_eq (by rw [Module.finrank_matrix]; simp)
      refine ⟨m + 1, 2 * Module.finrank ℂ S, m.succ_pos, ⟨mul_pos two_pos Module.finrank_pos, by omega⟩,
        powEqDet_2 (LinearMap.det.comp cg) fun c => ?_⟩
      rw [MonoidHom.comp_apply, show cg (c • 1) = c ^ 2 • 1 from LinearMap.ext fun x => Subtype.ext
        (show c • 1 * x.1 * (c • 1)ᵀ = c ^ 2 • x.1 by
          rw [transpose_smul, transpose_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, pow_two]),
        LinearMap.det_smul, map_one, mul_one, pow_mul]
  have k : ∀ τ x, rangeInclusion ℂ b ((of fun i j => l (submoduleInProof_37 τ (B j)) i) *ᵥ x) = submoduleInProof_37 τ (B.equivFun.symm x) := fun τ x => by
    obtain ⟨z, e⟩ := h.rangeInclusionEqA (submoduleInProof_472 τ ((s _).1 (B.equivFun.symm x).2))
    rw [← e, ← show l (rangeInclusion ℂ b z) = z from LinearMap.congr_fun hl z, e, Module.Basis.equivFun_symm_apply, Submodule.coe_sum, map_sum,
      map_sum]
    exact congrArg _ (funext fun i => by simp [mulVec, dotProduct, Finset.sum_apply, mul_comm])
  have valuationBound : ∀ {A A' : Matrix (Fin D.n) (Fin (complexDimension D.L D.y₀)) ℂ}, (∀ x, rangeInclusion ℂ b (A *ᵥ x) = rangeInclusion ℂ b (A' *ᵥ x)) → A = A' := fun e =>
    Matrix.ext fun i j => by simpa using congrFun (h.injectiveRangeInclusion (e (Pi.single j 1))) i
  refine ⟨fun τ i j => l (submoduleInProof_37 τ (B j)) i, p, q, p0, q0, fun i j => ⟨LinearMap.proj i ∘ₗ l, B j, fun _ => rfl⟩, fun τ t =>
    ⟨⟨h.bij.1 t, valuationBound fun x => smul_right_injective _ (two_ne_zero (α := ℂ)) ?_, ?_⟩, fun β γ a =>
      ⟨LinearMap.toMatrix B B (cg (den β.1 τ)), valuationBound fun x => overEqLift (w := β.1.map (Int.castRingHom ℂ)) (w' := β⁻¹.1.map (Int.castRingHom ℂ))
        (by rw [← Matrix.map_mul, SiegelModularVarieties.colIdentityMemValuationSubring.mulEqOne_16]; exact map_one (Int.castRingHom ℂ).mapMatrix) ?_,
        by rw [LinearMap.det_toMatrix, natDegreeEqEval _ (((SiegelModularVarieties.zmultiplesInProof g).2.1 β).2 τ t).1]⟩⟩⟩
  · have e : toC (SiegelModularVarieties.ofRealIdentity τ) = (2 : ℂ) • rangeInclusion ℂ b fun i => π τ i := by
      rw [h.ofRealIdentity τ t, ← map_smul, ← map_smul]
      exact (rangeInclusionIdentity_2 ofRealHom _).trans (congrArg _ (funext fun i => by simp))
    change (2 : ℂ) • _ = (2 : ℂ) • _
    rw [← mulVec_mulVec, SymplecticEmbeddingZilberPink.ToROfAssociativeAlgebraTheory.castEqToC, h.colIdentity, smul_mulVec, map_smul, k, ← toCEqSubmodule t, e, smul_sub, smul_mul_assoc, mul_smul_comm]
  · refine (LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x e => ?_)).trans (Module.finrank_fin_fun ℂ)
    exact B.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext (injectiveSubmodule τ _ ((k τ x).symm.trans ((congrArg _ e).trans (map_zero _)))))
  · obtain ⟨z, rfl⟩ := B.equivFun.surjective x
    refine Eq.trans ?_ (congrArg (fun y => rangeInclusion ℂ b y * _) (mulVec_mulVec _ _ _))
    rw [← mulVec_mulVec, k, show LinearMap.toMatrix B B (cg (den β.1 τ)) *ᵥ B.equivFun z =
      B.equivFun (cg (den β.1 τ) z) from LinearMap.toMatrix_mulVec_repr B B _ z, LinearEquiv.symm_apply_apply]
    refine (a.map (Int.castRingHom ℂ) _).symm.trans ?_
    rw [k, LinearEquiv.symm_apply_apply, castRingHomEqSubmodule β t]
    rfl
variable {t : MatrixMvPolynomialCondition D.n ℝ → Pt g} (ht : ∀ τ ∈ pNeEval g, t (π τ) = τ)
include ht
theorem AlgebraicNumbersMatrixIntermediate.matrixSurjective (fr : SubringAddSubgroupCondition) (isHomogeneousIdentity : SymplecticEmbeddingZilberPink.MatrixIsHomogeneousCondition) : (∀ y, D.MetricBallCondition y → HasDerivAt (fun s i j => t (y s) i j) 0 0 →
    ∀ i, deriv (fun s => D.co D.y₀ (y s) i) 0 = 0) ∧ ∃ H ∈ mvPolynomialInProof_2.minpolyIdentity D, ∃ p q : ℕ, 0 < p ∧ (0 < q ∧ p + 2 * q ≤ 4 * (g * g) + g + 3) ∧
      ∀ τ ∈ pNeEval g, H (π τ) ≠ 0 ∧
      ∀ (β : submoduleAddSubmonoid g) (γ : memPts D.n), subgroupInProof b β.1 γ.1 →
        H (π (SiegelModularVarieties.arithmeticActionImpl β.1 τ)) ^ p * (den β.1 τ).det ^ q = D.castGt (adjoinEqA D γ) (π τ) ^ p * H (π τ) ^ p := by
  obtain ⟨F, p, q, p0, q0, f1, f2⟩ := h.frameEqArithmeticAction
  obtain ⟨B, T, d, _, -, analyticAtGtPolynomial, ⟨E, e⟩, k⟩ := fr D
  choose φ s f1 using f1
  have k' := fun τ m => (k _ (h.bij.1 m)).2.2.2.2.2 _ (f2 τ m).1
  have d0 : ∀ τ ∈ pNeEval g, d (F τ) ≠ 0 := fun τ m => let ⟨_, a, _, c⟩ := (k' τ m).2; c.trans_ne a
  refine ⟨fun y a z i => ?_, fun y => d (F (t y)), ?_, p, q, p0, q0, fun τ m => ⟨(congrArg (fun x => d (F x)) (ht τ m)).trans_ne (d0 τ m), fun β γ a => ?_⟩⟩
  · have m : ∀ r ∈ ball (0 : ℂ) 1, t (y r) ∈ pNeEval g ∧ D.co D.y₀ (y r) = T (F (t (y r))) := fun r u => by
      obtain ⟨τ, m, c⟩ := h.bij.2.2 (a.2.1 r u)
      rw [← c, ht τ m]
      exact ⟨m, (k' τ m).1.symm⟩
    have natStarIdentityGt : Differentiable ℂ fun x : Fin g → Fin g → ℂ => F (of x) := differentiable_pi.2 fun i => differentiable_pi.2 fun j => by
      simp only [f1]
      exact submoduleMemR (R := aevalDistinct _) (t := of) differentiable_const (fun i j => show Differentiable ℂ fun x : Fin g → Fin g → ℂ => x i j by
        fun_prop) _ _
    have natDegreeLeIffCoeffEqZeroCoeffEq : DifferentiableAt ℂ (T ∘ fun x : Fin g → Fin g → ℂ => F (of x)) fun i j => t (y 0) i j :=
      .comp _ ((analyticAtGtPolynomial _).2 (d0 _ (m 0 (mem_ball_self one_pos)).1)).differentiableAt (natStarIdentityGt _)
    have d2 := natDegreeLeIffCoeffEqZeroCoeffEq.hasFDerivAt.comp_hasDerivAt 0 z
    have := d2.congr_of_eventuallyEq (f₁ := fun r => D.co D.y₀ (y r))
      (mem_of_superset (ball_mem_nhds 0 one_pos) fun r u => (m r u).2)
    rw [map_zero] at this
    exact (hasDerivAt_pi.1 this i).deriv
  · simp only [e, det_apply', Matrix.mul_apply, of_apply, f1]
    exact sumIdentity_5 fun _ _ => mul_mem (minpolyIdentityMembership _) (prodDistinct fun _ _ => sumIdentity_5 fun _ _ => mul_mem (minpolyIdentityMembership _) (submoduleMemR minpolyIdentityMembership (h.existsNeZeroInjective ht fr isHomogeneousIdentity) _ _))
  · obtain ⟨u, u1, primrecGtUnpair⟩ := (f2 τ m).2 β γ a
    obtain ⟨w, -, w1Impl, w2Impl⟩ := (k' τ m).2
    beta_reduce
    rw [ht τ m, ht _ (SiegelModularVarieties.colIdentityMemValuationSubring.arithmeticActionMembership SiegelModularVarieties.zmultiplesInProof β m), ← primrecGtUnpair, ← mul_pow, ← mul_pow, w2Impl, ← (k _ (h.bij.1 m)).2.2.2.2.1, e,
      show d (adjoinEqA D γ * starIdentity_3 D B (π τ) :) = (E * (adjoinEqA D γ * starIdentity_3 D B (π τ))).det from e _, ← det_mul, ← det_mul]
    exact congrArg (fun M => det M ^ p) ((Matrix.mul_assoc _ _ _).trans ((congrArg (E * ·) (u1.symm.trans
      (by rw [w1Impl]; exact (Matrix.mul_assoc _ _ _).symm : _ = adjoinEqA D γ * starIdentity_3 D B (π τ) * w))).trans (Matrix.mul_assoc _ _ _).symm))
end
theorem comapDistinct {L : ℕ} (hLNonneg : 0 < L) {H : Subgroup (submoduleAddSubmonoid g)} (h : ∀ δ : submoduleAddSubmonoid g, SiegelModularVarieties.CoreCondition L δ.1 1 → δ ∈ H) : H.index ≤ (L ^ (g + g)) ^ (g + g) := by
  have : NeZero L := ⟨hLNonneg.ne'⟩
  refine (Nat.card_le_card_of_injective (β := idealMvPowerSeries_2 g → idealMvPowerSeries_2 g → ZMod L) (fun q : submoduleAddSubmonoid g ⧸ H => fractionRingAlgebraMap L q.out.1) fun a b e => ?_).trans_eq (by simp)
  refine (QuotientGroup.out_eq' a).symm.trans ((QuotientGroup.eq.2 (h _ (matrixIff.2 ?_))).trans (QuotientGroup.out_eq' b))
  rw [Submonoid.coe_mul, map_mul, ← show fractionRingAlgebraMap L a.out.1 = fractionRingAlgebraMap L b.out.1 from e, ← map_mul, ← Submonoid.coe_mul, inv_mul_cancel]
  rfl
open PureShimuraBounds PureShimuraBounds.ValInvImpTheory in
theorem lamIdentitySubring (a2 : SiegelModularVarieties.submoduleMatrix_4) (lc : SiegelModularVarieties.IsCompactSpanBoundCondition) (j2Impl : SiegelModularVarieties.SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (matrixInProof_8 : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleSymCondition) (isHomogeneousIdentity : SymplecticEmbeddingZilberPink.MatrixIsHomogeneousCondition) (fr : SubringAddSubgroupCondition) (lv : PureShimura.F.CanonicalHeightsImpl) : MixedShimuraBounds.H.SubgroupZModContainsSpecialLinear := by
  intro g D ρ π s N 𝒯 R lamIdentity maxLeMaxRightMap b0Impl matrixGeneralLinearGroup_2 subringInProof_45 _
  classical
  obtain ⟨b, rfl, h⟩ := rangeInclusionIdentity s
  have l1 := SiegelModularVarieties.coefficientNormInProof_2
  have l2Impl := SiegelModularVarieties.zmultiplesInProof
  obtain ⟨s1, -, s2, n0, -⟩ := a2 g N 𝒯 lamIdentity
  have addBound : R * (R * R) ≤ A 1 R := (pow_three R).ge.trans (finrankEqSubmodule b0Impl (j := 0) le_rfl (coeffEqSupport b0Impl (by decide)))
  have r2 : g + g ≤ AckLeAckLtAckRightTheory.finrankEqSubmodule R := by nlinarith [AckLeAckLtAckRightTheory.idealLeValuationBound R]
  have tendstoGtAtTop : 65536 ≤ R := b0Impl
  have n2Impl : N ^ 2 ≤ R * R := (pow_two N).trans_le (Nat.mul_le_mul subringInProof_45 subringInProof_45)
  obtain ⟨submoduleInProof_8, s4Impl⟩ := InvariantKernel.T.cardPermSubgroup g N 𝒯 lamIdentity
  obtain ⟨e, e0, evalIdentity, submoduleInProof_8⟩ : ∃ e, 0 < e ∧ e ≤ A 2 R ∧ ∀ (δ : submoduleAddSubmonoid g) (z : ℂ), ∀ τ ∈ pNeEval g, δ ∈ adjoinLeSubmodule g N →
      spanBound N (SiegelModularVarieties.arithmeticActionImpl δ.1 τ) = z • spanBound N τ → z ^ (2 * e) = (den δ.1 τ).det ^ e :=
    ⟨_, mul_pos (mul_pos (by decide) (pow_pos lamIdentity.1 2)) (Nat.factorial_pos _), evalGtIdentity b0Impl ((Nat.mul_le_mul (by omega) n2Impl).trans addBound)
      ((AckLeAckLtAckRightTheory.isUnitFactorial _).trans ((AckLeAckLtAckRightTheory.monotoneInProof (le_trans (by simp) (AckLeAckLtAckRightTheory.derivIdealSheafIterate_pow_le (a := N) (b := g + g) (by have := AckLeAckLtAckRightTheory.bLePow_2 R; omega)
        (by omega)))).trans (AckLeAckLtAckRightTheory.powBoundUnfold (k := 3) b0Impl))), submoduleInProof_8⟩
  have ixImpl := (comapDistinct (mul_pos two_pos (pow_pos lamIdentity.1 2)) s4Impl).trans (finrankEqSubmodule b0Impl (finrankEqSubmodule b0Impl ((Nat.mul_le_mul (by omega) n2Impl).trans addBound)
    (r2.trans (AckLeAckLtAckRightTheory.powBoundUnfold (k := 1) b0Impl))) (up (r2.trans (AckLeAckLtAckRightTheory.powBoundUnfold (k := 1) b0Impl))))
  replace lc := lc g N 𝒯 lamIdentity
  obtain ⟨inlInr_2, -, _, c', _, -, -, -, -, -, B⟩ := lamIdentity
  obtain ⟨t, ht⟩ : ∃ t : MatrixMvPolynomialCondition D.n ℝ → Pt g, ∀ τ ∈ pNeEval g, t (π τ) = τ := ⟨_, h.bij.2.1.leftInvOn_invFunOn⟩
  have ind : ∀ {P : MatrixMvPolynomialCondition D.n ℝ → Prop}, (∀ τ ∈ pNeEval g, P (π τ)) → ∀ y ∈ D.X, P y := fun a y m =>
    let ⟨τ, u, q⟩ := h.bij.2.2 m; q ▸ a τ u
  obtain ⟨im, H, h1, p, q, p0, ⟨q0, natDegreeEqEval⟩, h2⟩ := h.matrixSurjective ht fr isHomogeneousIdentity
  obtain ⟨r, hr⟩ : ∃ r, r + 1 = 2 * e * q := ⟨_, Nat.succ_pred_eq_of_pos (by positivity)⟩
  obtain ⟨Φ, f1, f2⟩ : ∃ Φ : submoduleAddSubmonoid g →* memPts D.n, (∀ β, ArithmeticActionCondition_2 D.L D.y₀ (Φ β)) ∧ ∀ β, subgroupInProof b β.1 (Φ β).1 := by
    choose Φ f1 f2 using h.existsIsAlgebraic l2Impl
    exact ⟨.mk' Φ fun β δ => Units.ext ((f2 _).toPIdentity h.inj (mulEqOne_16 _) ((f2 β).mul (f2 δ))), f1, f2⟩
  have le : (adjoinLeSubmodule g N).map Φ ≤ D.subMembership N := by
    rintro _ ⟨β, u, rfl⟩
    refine ((lv D N).1 _).2 ⟨f1 β, expSymIffCardIdentity.2 (((f2 β).polynomialIdentity N).toPIdentity (w' := fractionRingAlgebraMap N β⁻¹.1) (h.injectiveRangeInclusion_2 inlInr_2)
      (by rw [← map_mul, mulEqOne_16, map_one]) fun x => ?_)⟩
    rcases B.idealIdentity_2 β u with a | a <;> rw [matrixIff.1 (coreCondition (dvd_mul_left N 2) a)] <;> simp
  have nm : ∀ i, (fun y => spanBound N (t y) i) ∈ mvPolynomialInProof_2.minpolyIdentity D := fun i => h.minpolyIdentity ht fr isHomogeneousIdentity (f := fun τ => spanBound N τ i) (B.differentiableAtGtTop i)
    (SubdomainZilberPink.LieMvPolynomialCondition_3.normGt_4 j2Impl matrixInProof_8 _)
  have H0 : ∀ y ∈ D.X, H y ^ (p * e) ≠ 0 ∧ t y ∈ pNeEval g := ind fun τ m => ⟨pow_ne_zero _ (h2 τ m).1, (ht τ m).symm ▸ m⟩
  have coeffIffRange : ∀ M, D.subMembership M ≤ Φ.range := fun M γ u =>
    let ⟨β, a⟩ := h.xIdentity_6 l2Impl l1 (subgroupEquiv_2 lv u); ⟨β, Units.ext ((f2 β).toPIdentity h.inj (mulEqOne_16 _) a)⟩
  have nz := (Subgroup.finiteIndex_of_le (Subgroup.le_comap_map Φ (adjoinLeSubmodule g N))).index_ne_zero
  have nlImpl := (Subgroup.index_antitone (Subgroup.le_comap_map Φ (adjoinLeSubmodule g N))).trans ixImpl
  rw [Subgroup.index_comap] at nz nlImpl
  refine ⟨(adjoinLeSubmodule g N).map Φ, p * e, r + 1, fun y => H y ^ (p * e), t, ⟨le.trans (Subgroup.closure_mono fun _ a =>
      ⟨a.1, fun i j => (Int.natCast_dvd_natCast.2 maxLeMaxRightMap).trans (a.2 i j)⟩),
      Nat.pos_of_ne_zero fun z => nz (Subgroup.relIndex_eq_zero_of_le_right (coeffIffRange 3) z),
      (Subgroup.relIndex_le_of_le_right (coeffIffRange 3) nz).trans nlImpl⟩,
    le_trans (by rw [hr]; exact le_of_eq (by ring)) (evalGtIdentity b0Impl evalIdentity (up (natDegreeEqEval.trans (le_trans (by nlinarith [Nat.mul_le_mul matrixGeneralLinearGroup_2 matrixGeneralLinearGroup_2]) addBound)))), ht, fun y m => (H0 y m).1,
    ⟨mul_pos p0 e0, inlInr_2, maxLeMaxRightMap, ⟨le, ⟨fun z => nz (Subgroup.relIndex_eq_zero_of_le_right (coeffIffRange N) z)⟩⟩, fun I => ⟨mul_mem (pow_mem h1 _) (prodDistinct fun l _ => nm (I l)), ?_⟩⟩,
      ind fun τ m => ind fun τ' m' ⟨z, z0, a⟩ => ?_, fun y a z w => ?_, ind fun τ m => ?_⟩
  · rintro _ ⟨β, u, rfl⟩
    refine ind fun τ m => ?_
    obtain ⟨z, -, a⟩ := (s1 β).1 u τ m
    have w := submoduleInProof_8 β z τ m u a
    beta_reduce
    rw [← h.arithmeticActionImpl l2Impl (f2 β) m, ht τ m, ht _ (SiegelModularVarieties.colIdentityMemValuationSubring.arithmeticActionMembership l2Impl β m), a]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const]
    rw [show z ^ (r + 1) = ((den β.1 τ).det ^ q) ^ e by
      rw [hr, pow_mul, w, pow_right_comm], pow_mul, ← mul_assoc, ← mul_pow, (h2 τ m).2 β _ (f2 β)]
    ring
  · obtain ⟨c, c1, -⟩ := valuationBound (n0 τ m)
    have a' : ∀ i, spanBound N τ' i * (H (π τ') ^ (p * e) * spanBound N τ' c ^ r) = spanBound N τ i * (z * (H (π τ) ^ (p * e) * spanBound N τ c ^ r)) :=
      fun i => by
        have := congrFun a (Fin.cons i fun _ => c)
        simp only [Pi.smul_apply, smul_eq_mul, comapIffValuation, ht τ m, ht τ' m'] at this
        rw [this, mul_left_comm]
    have g0Impl := mul_ne_zero z0 (mul_ne_zero (pow_ne_zero (p * e) (h2 τ m).1) (pow_ne_zero r c1))
    obtain ⟨β, u, rfl⟩ := B.sep τ m τ' m' (evalIffAeval g0Impl (right_ne_zero_of_mul ((a' c).trans_ne (mul_ne_zero c1 g0Impl))) a')
    exact ⟨_, le ⟨β, u, rfl⟩, _, rfl, h.arithmeticActionImpl l2Impl (f2 β) m⟩
  · have o := H0 _ (a.2.1 0 (mem_ball_self one_pos))
    obtain ⟨c, c1, -⟩ := valuationBound (n0 _ o.2)
    exact im y a (hasDerivAtInProof_3 B (x := fun r => t (y r)) (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
      differentiableAtGt_2 a (h.existsNeZeroInjective ht fr isHomogeneousIdentity i j).1) (mem_of_superset (ball_mem_nhds 0 one_pos) fun r u => (H0 _ (a.2.1 r u)).2)
      (isHomogeneousEqEval (f := fun r => spanBound N (t (y r))) (fun x => H (y x) ^ (p * e) * spanBound N (t (y x)) c ^ r) (fun i => differentiableAtGt_2 a (nm i).1)
        (((differentiableAtGt_2 a h1.1).pow _).mul ((differentiableAtGt_2 a (nm c).1).pow r)) (mul_ne_zero o.1 (pow_ne_zero r c1))
        fun i => by simpa only [comapIffValuation] using w (Fin.cons i fun _ => c)))
  · obtain ⟨S, u, a⟩ := B.aevalIdentity_3 τ m
    have ev : ∀ y, MvPolynomial.eval (fun I : Fin (r + 1) → toLexInProof g N => H y ^ (p * e) * ∏ l, spanBound N (t y) (I l))
        (∏ i ∈ S, MvPolynomial.X fun _ => i) = (H y ^ (p * e)) ^ 4 ^ g * SiegelModularVarieties.aevalIdentity_3 N S (t y) ^ (r + 1) := fun y => by
      simp only [map_prod, MvPolynomial.eval_X, Fin.prod_const]
      rw [Finset.prod_mul_distrib, Finset.prod_const, B.card S u, Finset.prod_pow, SiegelModularVarieties.aevalIdentity_3]
    obtain ⟨l, hl⟩ := (rangeInclusion ℝ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.injectiveRangeInclusion)
    have pc : ContinuousOn π (pNeEval g) := ((l.continuous_of_finiteDimensional.comp_continuousOn (l1 g).2.2.1).const_smul
      (2 : ℝ)⁻¹).congr fun x v => by
        change _ = (2 : ℝ)⁻¹ • l (ofRealIdentity x)
        rw [h.ofRealIdentity x v, map_smul, inv_smul_smul₀ two_ne_zero]
        exact (LinearMap.congr_fun hl _).symm
    refine ⟨4 ^ g, ∏ i ∈ S, MvPolynomial.X fun _ => i, by positivity, ?_, (ev _).trans_ne (mul_ne_zero
      (pow_ne_zero _ (pow_ne_zero _ (h2 τ m).1)) (pow_ne_zero _ (by rw [ht τ m]; exact a))), fun ε ε0 => ?_⟩
    · rw [← B.card S u, Finset.card_eq_sum_ones]
      exact .prod _ _ _ fun i _ => MvPolynomial.isHomogeneous_X _ _
    obtain ⟨K, k1Impl, k2Impl, k3⟩ := lc _ (lt_min ε0 one_pos)
    refine ⟨π '' K, Set.forall_mem_image.2 fun x v => h.bij.1 (k1Impl v), k2Impl.image_of_continuousOn (pc.mono k1Impl), ind fun x v w _ => ?_⟩
    obtain ⟨β, o, x', v', rfl⟩ := k3 S u x v (rtImpl r.succ_ne_zero ε0 (by positivity) (norm_nonneg _) (by
      obtain ⟨c, -, c1⟩ := valuationBound (n0 x v)
      have := norm_le_pi_norm (fun I : Fin (r + 1) → toLexInProof g N => H (π x) ^ (p * e) * ∏ l, spanBound N x (I l)) fun _ => c
      rw [Fin.prod_const, norm_mul, norm_pow (spanBound N x c)] at this
      rw [ev, ht x v, norm_mul, norm_pow (_ ^ _), norm_pow (SiegelModularVarieties.aevalIdentity_3 N S x)] at w
      refine le_of_mul_le_mul_left (le_trans ?_ w) (pow_pos (norm_pos_iff.2 (pow_ne_zero _ (h2 x v).1)) _)
      rw [mul_left_comm, pow_right_comm ‖spanBound N x‖, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) c1 _) (norm_nonneg _)).trans this) _) ε0.le))
    exact ⟨_, ⟨β, o, rfl⟩, _, ⟨x', v', rfl⟩, h.arithmeticActionImpl l2Impl (f2 β) (k1Impl v')⟩
end PureShimura.AdelicGaloisAction.arithmeticActionSubring
