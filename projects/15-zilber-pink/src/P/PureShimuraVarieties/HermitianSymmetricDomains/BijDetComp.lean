import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.FintypeLinearCombinationInjectiveHasDerivAt
import P.PureShimuraVarieties.HermitianSymmetricDomains.AdjoinIffDetMatrix
import P.PureShimuraVarieties.HermitianSymmetricDomains.PullIffSubring
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights

set_option autoImplicit false
noncomputable section
namespace PureShimura.AlgebraicCoordinates.IsBoundedIffSelfDvdAbsTheory
open Matrix Complex Filter Topology PureShimura.L W InvariantKernel.A
open MonodromyFramework (MatrixIsOpenConvexIsConnectedData BasisDifferentiableCondition)
open AutomorphicForms (StarCastGtCondition cardEqT kroneckerMapEqTrace BasisAevalIdentityCondition)
open AutomorphicForms.P (mvPolynomialEqSum pullIff subalgebraInProof_6 powGtMem)
open InvariantKernel (mvPolynomialInProof_22)
open Z.submonoidCondition (idealIdentity_7)

section
variable {D : Dt} (c : MatrixIsOpenConvexIsConnectedData D) {e : ℕ}
theorem finrankIdentity (h : e = existsFderivContDiff D) {b : Fin e → MatrixMvPolynomialCondition D.n ℂ} (i : LinearIndependent ℂ b) (p : ∀ k, D.pm D.y₀ *ᵥ b k = b k) :
    ∃ T : (Fin e → ℂ) ≃L[ℂ] Fin c.N → ℂ, ∀ v, c.B *ᵥ T v = ∑ k, v k • b k := by
  choose w hw using fun k => MonodromyFramework.ExistsGtDetOneAddMulCommTheory.isUnitGtElim c lieInProof_3 lieInProof_6 (b k)
  have hPowEqLeMulOfOneLeLeft : ∀ v, c.B *ᵥ Fintype.linearCombination ℂ w v = ∑ k, v k • b k := fun v => by
    simp only [Fintype.linearCombination_apply, mulVec_sum, mulVec_smul, hw, p]
  exact ⟨(LinearMap.linearEquivOfInjective (Fintype.linearCombination ℂ w) (fun v v' q =>
    i.fintypeLinearCombination_injective (((hPowEqLeMulOfOneLeLeft v).symm.trans (congrArg _ q)).trans (hPowEqLeMulOfOneLeLeft v'))) (by
      rw [Module.finrank_fin_fun, Module.finrank_fin_fun, h, AntilipschitzIsBoundedPreimageTheory.mulVecLinRestrictScalarsEq lieInProof_3 lieInProof_6 c])).toContinuousLinearEquiv, hPowEqLeMulOfOneLeLeft⟩
theorem oneIdentity_20 {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} {y : MatrixMvPolynomialCondition D.n ℝ} (m : y ∈ D.X) {F : (Fin c.N → ℂ) →L[ℂ] ℂ}
    (d : HasFDerivAt (fun v => f (c.pt v)) F (c.cd y)) (w : Fin c.N → ℂ) : pderivEqTotalDegree D (c.B *ᵥ w) f y = F w := by
  have inj : Set.InjOn (D.co D.y₀) D.X := fun x hx y hy e => by
    rw [← (c.bij.2 x hx).2.1, ← (c.bij.2 y hy).2.1,
      c.op.2.2.2.1 ((c.bij.2 x hx).2.2.trans (e.trans (c.bij.2 y hy).2.2.symm))]
  have l : HasDerivAt (fun s : ℂ => c.cd y + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add (c.cd y)
  refine ((d.comp_hasDerivAt_of_eq 0 l (by simp)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [l.continuousAt.eventually (c.op.1.eventually_mem (by simpa using (c.bij.2 y m).1))] with s hs
  refine congrArg f ?_
  rw [← (c.bij.2 y m).2.2, ← mulVec_smul, ← mulVec_add, ← MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.submatrixEqMatrix c hs]
  exact inj.leftInvOn_invFunOn (c.bij.1 _ hs).1
theorem centerInvariant {O : Set (Fin e → ℂ)} (o : IsOpen O) (S T : (Fin e → ℂ) ≃L[ℂ] Fin c.N → ℂ) {p : (Fin e → ℂ) → MatrixMvPolynomialCondition D.n ℝ}
    (h : ∀ v ∈ O, p v ∈ D.X ∧ c.cd (p v) = T v) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ t, StarCastGtCondition D t → ∀ v ∈ O, ∃ A : (Fin e → ℂ) →L[ℂ] Fin e → ℂ,
      HasFDerivAt (fun v => S.symm (c.cd (t *ᵥ p v))) A v ∧ mvPolynomialInProof_22 D t (p v) * A.det = κ := by
  have q : ∀ v ∈ O, T v ∈ c.Ω ∧ c.pt (T v) = p v := fun v m =>
    (h v m).2 ▸ ⟨(c.bij.2 _ (h v m).1).1, (c.bij.2 _ (h v m).1).2.1⟩
  refine ⟨_, (T.trans S.symm).toLinearEquiv.isUnit_det'.ne_zero, fun t g v m => ?_⟩
  have j := Z.submonoidCondition.castGtEqOne_3 c g (q v m).1
  have d := (Z.submonoidCondition.analyticAtGt_13 c g (q v m).1).differentiableAt.hasFDerivAt
  generalize fderiv ℂ (fun v => c.cd (t *ᵥ c.pt v)) (T v) = F at j d
  refine ⟨_, (S.symm.hasFDerivAt.comp v (d.comp v T.hasFDerivAt)).congr_of_eventuallyEq
    ((o.eventually_mem m).mono fun x hx => by simp only [Function.comp, (q x hx).2]), ?_⟩
  rw [LinearMap.det_toMatrix', (q v m).2, ← LinearMap.det_conj _ T.symm.toLinearEquiv] at j
  rw [← mul_one (LinearMap.det _), ← j, mul_left_comm, ← LinearMap.det_comp]
  exact congrArg (_ * LinearMap.det ·) (LinearMap.ext fun x => by simp)
theorem invMemNonunitsIff {γ : memPts D.n} (r : StarCastGtCondition D (idealIdentity ℝ γ)) (r' : StarCastGtCondition D (idealIdentity ℝ γ⁻¹)) : ArithmeticActionCondition_2 D.L D.y₀ γ := by
  have mp : ∀ y : MatrixMvPolynomialCondition D.n ℤ, (Int.castRingHom ℝ).mapMatrix (ad D.L ℤ y) = ad D.L ℝ fun i => y i := fun y => by
    ext p q
    simp only [RingHom.mapMatrix_apply, eq_intCast, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_sum,
      Int.cast_mul, Int.cast_id]
  refine ⟨fun x => Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective ?_,
    Set.Subset.antisymm (Set.image_subset_iff.2 r.2) fun y m => ⟨_, r'.2 y m, ?_⟩⟩
  · change (Int.castRingHom ℝ).mapMatrix _ = (Int.castRingHom ℝ).mapMatrix _
    rw [map_mul, map_mul, mp, mp]
    exact (r.1.2 _).trans (congrArg (ad D.L ℝ · * _) (funext fun i => ((Int.castRingHom ℝ).map_mulVec γ.1 x i).symm))
  · rw [arithmeticAction, mulVec_mulVec, (idealIdentityIdentity γ).1, one_mulVec]
end

theorem lieAddBound (cn : BasisAevalIdentityCondition) (addBound_2 : BasisDifferentiableCondition) : DifferentiableOnMetricCondition_3 := fun D β hβ => by
  obtain ⟨cd, k⟩ := K.ex (AntilipschitzIsBoundedPreimageTheory.adjoinIffDetMatrix lieInProof_3 lieInProof_6 addBound_2) hβ
  obtain ⟨c, -⟩ := addBound_2 D
  obtain ⟨T, hT⟩ := finrankIdentity c rfl hβ.1 hβ.2
  obtain ⟨κ, padicAlgCl_21, hk⟩ := centerInvariant c k.op T T (p := mvPolynomialEqAeval D β) fun v m => ⟨(k.mem v m).1, c.op.2.2.2.1 (by
    rw [hT, (c.bij.2 _ (k.mem v m).1).2.2, ← k.co _ (k.mem v m).1, (k.mem v m).2])⟩
  obtain ⟨R, hR⟩ := Metric.isBounded_iff.1 (T.symm.toContinuousLinearMap.lipschitz.isBounded_image c.op.2.2.1)
  have := FiniteDimensional.proper ℂ ((Fin (existsFderivContDiff D) → ℂ) →L[ℂ] Fin (existsFderivContDiff D) → ℂ)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : (Fin (existsFderivContDiff D) → ℂ) →L[ℂ] Fin (existsFderivContDiff D) → ℂ) (R / 1)).exists_bound_of_continuousOn
    ContinuousLinearMap.continuous_det.continuousOn
  refine ⟨(C / ‖κ‖) ^ 2, fun φ d m => ?_⟩
  have z : (0 : Fin (existsFderivContDiff D) → ℂ) ∈ Metric.ball 0 1 := Metric.mem_ball_self one_pos
  obtain ⟨g, g', -, r, e, y⟩ := Z.submonoidCondition.mulIdentity_64 (k.mem _ (m z)).1
  have w := fun u hu => Set.mem_image_of_mem T.symm (c.bij.2 _ (r.2 _ (k.mem _ (@m u hu)).1)).1
  have s := Complex.norm_fderiv_le_div_of_mapsTo_ball (f := (fun v => T.symm (c.cd (g' *ᵥ mvPolynomialEqAeval D β v))) ∘ φ) (R₂ := R)
    (fun u hu => let ⟨_, a, _⟩ := hk g' r _ (m hu); a.differentiableAt.comp_differentiableWithinAt u (d u hu))
    (fun u hu => hR (w u hu) (w 0 z)) one_pos
  obtain ⟨A, a, j⟩ := hk g' r _ (m z)
  rw [(a.comp 0 (d.differentiableAt (Metric.ball_mem_nhds 0 one_pos)).hasFDerivAt).fderiv] at s
  have q := mvPolynomialIdentity_37 r (k.mem _ (m z)).1
  rw [show g' *ᵥ mvPolynomialEqAeval D β (φ 0) = D.y₀ by rw [← y, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec], AutomorphicForms.cardEqT, castGtEqOne_2 cn mvPolynomialEqSum, norm_one,
    mul_one] at q
  rw [← q, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.2 padicAlgCl_21), ← j, norm_mul, mul_left_comm, mul_comm, ← norm_mul, mul_comm _ A.det]
  exact mul_le_mul_of_nonneg_right ((congrArg norm (LinearMap.det_comp _ _).symm).trans_le (hC _ (mem_closedBall_zero_iff.2 s)))
    (norm_nonneg _)

theorem cjImpl {n N M : ℕ} {L L' : LieLattice n} {g g' : FlipCondition n ℝ} (i : Is L' L g g') {A γ : FlipCondition n ℤ} (a : A.map (↑) = (N : ℤ) • g)
    (h : expSym (M * N ^ 2 * (isKillingDistinct L' ℤ).det.natAbs) γ 1) : ∃ Z : FlipCondition n ℤ, expSym M Z 1 ∧ Z.map (↑) * g = g * γ.map (↑) := by
  choose E hE using fun p q => show (M * N ^ 2 * (isKillingDistinct L' ℤ).det : ℤ) ∣ (γ - 1) p q from
    Dvd.dvd.trans (by push_cast; exact mul_dvd_mul_left _ (self_dvd_abs _)) (h p q)
  let φ : FlipCondition n ℤ →+* FlipCondition n ℝ := (Int.castRingHom ℝ).mapMatrix
  have k : ∀ L : LieLattice n, φ (isKillingDistinct L ℤ) = isKillingDistinct L ℝ := fun _ => rfl
  have a1 : φ A = (N : ℤ) • g := a
  have a2 : φ Aᵀ = (N : ℤ) • gᵀ := congrArg transpose a
  have t : φ (adjugate (isKillingDistinct L' ℤ) * (Aᵀ * isKillingDistinct L ℤ)) * g = ((N : ℤ) * (isKillingDistinct L' ℤ).det) • 1 := by
    rw [map_mul, map_mul, a2, k, mul_assoc, smul_mul_assoc, smul_mul_assoc, i.isKillingDistinct, ← k, mul_smul_comm, ← map_mul, adjugate_mul,
      map_zsmul, map_one, smul_smul]
  refine ⟨1 + (M : ℤ) • (A * of E * (adjugate (isKillingDistinct L' ℤ) * (Aᵀ * isKillingDistinct L ℤ))), fun p q => ⟨_, by rw [add_sub_cancel_left]; rfl⟩, ?_⟩
  change φ _ * g = g * φ γ
  rw [eq_add_of_sub_eq' (Matrix.ext hE : γ - 1 = (_ : ℤ) • of E), map_add, map_add, map_zsmul, map_zsmul, map_mul, map_mul, map_one, add_mul,
    mul_add, smul_mul_assoc, mul_assoc, t, a1]
  simp only [smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_smul]
  congr 2
  ring

theorem vanishingIdealIff {u j s j' s' d κ : ℂ} (a : u * j * s = 1) (b : u * j' * s' = 1) (c : j' * d = κ) : d * j * s = κ * s' := by
  linear_combination d * j' * s' * a - d * j * s * b + s' * c

theorem arithmeticEqMvPolynomial (cn : BasisAevalIdentityCondition) (addBound_2 : BasisDifferentiableCondition) : CharZeroMvPolynomialCondition_3 := by
  intro D D' α N β β' hα den _ hβ hβ'
  have h2 := matrixIdentity_14 hα.2.2
  have u := (bijectiveSubsetMatrix hα).1.2
  have b : ∀ y ∈ D'.X, matrixInProof_4 α *ᵥ y ∈ D.X := hα.2.2.2
  obtain ⟨A₀, a0⟩ : ∃ A : Matrix _ _ ℤ, A.map Int.cast = (N : ℤ) • matrixInProof_4 α := by
    choose q hq using den
    refine ⟨of fun i k => q i k * (α i k).num, Matrix.ext fun i k => ?_⟩
    change (((q i k : ℤ) * (α i k).num : ℤ) : ℝ) = (N : ℤ) • (α i k : ℝ)
    rw [hq i k, zsmul_eq_mul]
    exact_mod_cast (by rw [← Rat.mul_den_eq_num]; ring : (q i k * (α i k).num : ℚ) = (α i k).den * q i k * α i k)
  rw [show aevalIff_2 α = fun x => matrixInProof_4 α *ᵥ x from rfl]
  generalize matrixInProof_4 α = g at h2 u b a0
  obtain ⟨cd, k⟩ := K.ex (AntilipschitzIsBoundedPreimageTheory.adjoinIffDetMatrix lieInProof_3 lieInProof_6 addBound_2) hβ'
  obtain ⟨c, -⟩ := addBound_2 D
  have T := algebraicIndependentEqZero cn addBound_2 D' D g
  have m0 : D'.y₀ ∈ D'.X := mvPolynomialEqSum
  obtain ⟨⟨n, L, a, m⟩, n', L', a', m'⟩ := D, D'
  obtain ⟨-, rfl : n' = n, -⟩ := hα
  replace u := mulVec_surjective_iff_isUnit.1 u
  have i : Is L' L g g⁻¹ := ⟨mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 u), h2⟩
  obtain ⟨bjImpl, -, -, hl, j, -, matrixMvPolynomial, matrixIdentityEqToP, evalInProof⟩ := T ⟨(rank_of_isUnit g u).trans (Fintype.card_fin _), rfl, h2, b _ m0⟩
  obtain ⟨h₀, G, G', r, s, e, eg⟩ := i.oneLtLog (m' := m) (b _ m0)
  have h : existsFderivContDiff ⟨n', L', a', m'⟩ = existsFderivContDiff ⟨n', L, a, m⟩ := show (ad L' ℝ a').rank / 2 = (ad L ℝ a).rank / 2 by
    rw [e, s.ad, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_left_inverse s.e),
      rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse s.e)]
  have mG : ∀ x ∈ hermitianDomain L' a', G *ᵥ x ∈ hermitianDomain L a := fun x => s.mvPolynomialEqAdjoin (by rw [← e]; exact mem_connectedComponentIn m) m'
  have mvPolynomialInProof_10 : ∀ x, g *ᵥ x = h₀ *ᵥ G *ᵥ x := fun x => by rw [mulVec_mulVec, ← eg]
  obtain ⟨S, hS⟩ := finrankIdentity c h (hβ.1.comp _ (Fin.cast_injective h)) fun _ => hβ.2 _
  obtain ⟨T, hT⟩ := finrankIdentity c h (b := fun k => G.map ofReal *ᵥ β' k) (hβ'.1.map' (G.map ofReal).mulVecLin (LinearMap.ker_eq_bot.2
    (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse s.polynomialEqMvPolynomial))))) fun k =>
      (congrArg (Dt.pm ⟨n', L, a, m⟩ · *ᵥ _) e).trans (by rw [s.pm (m := m'), s.ofRealIdentity_24, hβ'.2])
  obtain ⟨κ, padicAlgCl_21, hk⟩ := centerInvariant c k.op S T (p := fun v => G *ᵥ mvPolynomialEqAeval _ β' v) fun v o => ⟨mG _ (k.mem v o).1, c.op.2.2.2.1 (by
    rw [hT, (c.bij.2 _ (mG _ (k.mem v o).1)).2.2]
    have := s.co (m := m') (m' := m) a' (mvPolynomialEqAeval _ β' v)
    rw [← e] at this
    refine this.trans ?_
    rw [← k.co _ (k.mem v o).1, (k.mem v o).2, mulVec_sum]
    simp only [mulVec_smul])⟩
  choose! A hA mvPolynomialInProof_56 using hk h₀ r
  obtain ⟨κ', realInProof_50, submoduleExpIdentity_5⟩ : ∃ κ' : ℂ, κ' ≠ 0 ∧ ∀ y ∈ hermitianDomain L' a', (LinearMap.toMatrix' (A (cd y)).toLinearMap)ᵀ.det * j y = κ' := by
    have p1 := fun y hy => ((matrixIdentityEqToP y hy).2 _ m0).trans (castGtEqOne_2 cn hy)
    have p2 := fun y hy => (castGtIdentity_6 r (mG y hy) mvPolynomialEqSum).trans (castGtEqOne_2 cn (mG y hy))
    have s1 := right_ne_zero_of_mul_eq_one (p1 _ m0)
    refine ⟨_, div_ne_zero (mul_ne_zero padicAlgCl_21 (right_ne_zero_of_mul_eq_one (p2 _ m0))) s1, fun y hy => eq_div_of_mul_eq s1 ?_⟩
    have q1Impl := p1 y hy
    have q2Impl := p2 y hy
    have q3Impl := mvPolynomialInProof_56 _ (k.inv y hy).1
    rw [mvPolynomialInProof_10, mvPolynomialInProof_10 y, ← e] at q1Impl
    rw [(k.inv y hy).2, ContinuousLinearMap.det] at q3Impl
    rw [det_transpose, LinearMap.det_toMatrix']
    exact vanishingIdealIff q1Impl q2Impl q3Impl
  have j0Impl := fun y hy => right_ne_zero_of_mul (submoduleExpIdentity_5 y hy ▸ realInProof_50 :)
  have minpolyIdentity := powGtMem ((subalgebraInProof_6 _).smul_mem matrixMvPolynomial κ') fun y hy => (eq_mul_inv_iff_mul_eq₀ (j0Impl y hy)).2 (submoduleExpIdentity_5 y hy)
  refine ⟨bjImpl.surjOn, h, fun y => (LinearMap.toMatrix' (A (cd y)).toLinearMap)ᵀ, fun y hy => left_ne_zero_of_mul (submoduleExpIdentity_5 y hy ▸ realInProof_50 :),
    minpolyIdentity.1, fun f hf => ⟨(hl f).1 hf, fun y hy p => ?_⟩, fun M w f hf => ⟨(subalgebraInProof_6 _).mul_mem ((subalgebraInProof_6 _).pow_mem minpolyIdentity w) ?_, fun γ hγ y hy => ?_⟩⟩
  · have d := (((pullIff c).1 hf).differentiableAt (c.op.1.mem_nhds (c.bij.2 _ (b y hy)).1)).hasFDerivAt
    generalize fderiv ℂ (fun v => f (c.pt v)) (c.cd (g *ᵥ y)) = F at d
    have q := (HasFDerivAt.comp (cd y) (g := fun v => f (c.pt v)) (by
      rw [Function.comp, S.apply_symm_apply, (k.inv y hy).2, ← mvPolynomialInProof_10]; exact d)
        (S.hasFDerivAt.comp _ (hA _ (k.inv y hy).1))).congr_of_eventuallyEq (f₁ := fun v => f (g *ᵥ mvPolynomialEqAeval _ β' v))
          ((k.op.eventually_mem (k.inv y hy).1).mono fun v o => by
            simp only [Function.comp, S.apply_symm_apply, ← mvPolynomialInProof_10, (c.bij.2 _ (b _ (k.mem v o).1)).2.1])
    rw [k.fderivIdentity_3 ((hl f).1 hf) hy, q.fderiv]
    change F (S (A (cd y) (Pi.single p 1))) = _
    rw [pi_eq_sum_univ' (A (cd y) _), map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, map_smul, ← oneIdentity_20 c (b y hy) d, hS]
    simp [Pi.single_apply, ite_smul]
  · obtain ⟨o, C, l, t⟩ := hf.1
    obtain ⟨B, p, v⟩ := g.mulVecLin.toContinuousLinearMap.bound
    refine ⟨(hl f).1 o, |C| * (1 + B) ^ l, l, fun y hy => (t _ (b y hy)).trans ?_⟩
    have : ‖g *ᵥ y‖ ≤ B * ‖y‖ := v y
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) l) (by positivity) (abs_nonneg C)
  obtain ⟨a1, c1⟩ := ((canonicalHeights _ _).1 γ).1 hγ
  obtain ⟨a2, c2⟩ := ((canonicalHeights _ _).1 _).1 (inv_mem hγ)
  obtain ⟨Z, z0, z1Impl⟩ := cjImpl i a0 c1
  obtain ⟨Z', -, z2Impl⟩ := cjImpl i a0 c2
  have zzImpl : Z * Z' = 1 := Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective (u.mul_right_cancel (by
    change (Int.castRingHom ℝ).mapMatrix _ * g = (Int.castRingHom ℝ).mapMatrix _ * g
    rw [map_mul, map_one, mul_assoc]
    exact (congrArg _ z2Impl).trans ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) z1Impl).trans (by
      rw [mul_assoc, (idealIdentityIdentity γ).1, mul_one, one_mul])))))
  have r1 := (evalInProof _ _ z1Impl).1.2 (idealIdentity_7 a1)
  have t := hf.2 ⟨Z, Z', zzImpl, mul_eq_one_comm.1 zzImpl⟩ (((canonicalHeights _ _).1 _).2 ⟨invMemNonunitsIff r1 ((evalInProof _ _ z2Impl).1.2 (idealIdentity_7 a2)), z0⟩) _ (b y hy)
  have v := (evalInProof _ _ z1Impl).2.2 r1 y hy
  have o : ∀ Y : FlipCondition n' ℤ, (Y.map ((↑) : ℤ → ℝ)).map ofReal = Y.map (↑) := fun Y => Matrix.ext fun _ _ => ofReal_intCast _
  rw [mvPolynomialInProof_22, mvPolynomialInProof_22, o, o] at v
  rw [arithmeticAction, mulVec_mulVec, z1Impl, ← mulVec_mulVec] at t
  have d1 := submoduleExpIdentity_5 _ (AutomorphicForms.P.arithmeticActionMembership a1 hy)
  refine (congrArg _ t).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow]
  refine congrArg (· ^ w * _) (mul_right_cancel₀ (j0Impl y hy) ?_)
  rw [mul_assoc, v, mul_assoc, submoduleExpIdentity_5 y hy, ← mul_assoc, mul_comm]
  exact congrArg _ d1

end PureShimura.AlgebraicCoordinates.IsBoundedIffSelfDvdAbsTheory
