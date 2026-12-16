import P.PureShimuraBounds.PolydiscPointCounting.ExistsFderivContDiff

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolydiscPointCounting.PiNormLeIffOfNonnegAppendRightTheory
open PureShimura PureShimura.Dt Matrix MvPolynomial Complex Filter Topology
open scoped Real
variable {D : Dt} {a b r q m M R R' : ℕ} {y : V a → MatrixMvPolynomialCondition D.n ℝ} {T : Fin a → memPts D.n} {O : Set (MatrixMvPolynomialCondition D.n ℝ)} {ψ : MatrixMvPolynomialCondition D.n ℝ → V r}
  {G : MatrixMvPolynomialCondition D.n ℝ → matrixDim D.n q} {G' : MatrixMvPolynomialCondition D.n ℝ → matrixDim q D.n} {S₀ : PrimrecConstCondition q} {S₁ : matrixDim q D.n} {φ : V a → V r} {f : V a → V m} {ι : Fin r → Fin m}

theorem analyticAtGt_38 (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) (p : PderivGtCondition M y T) {z : V a} (u : z ∈ matrixInProof_55 1 a) {g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (h : GaloisActionOnPoints.AnalyticAtCondition_2 D g (y z)) :
    AnalyticAt ℂ (fun w => g (y w)) z := analyticOnNhdBall_2 c ((isOpenMatrix_2.eventually_mem u).mono fun _ v => p.2.1 v) (p.2.2.1 z u) h

theorem traceEndInlInjective (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) (p : PderivGtCondition M y T) (e : ∀ z ∈ matrixInProof_55 1 a, y z ∈ O) (fr : frameInProof D M b O ψ G G' S₀ S₁)
    (hT : ∀ j, (AutomorphicForms.adjoinEqA D (T j) - 1) ^ 3 = 0 ∧ subringMvPolynomial R (T j)) (d : a ≤ R ∧ D.n ≤ R ∧ q ≤ R)
    (grImpl : ∀ z ∈ matrixInProof_55 (3 / 4) a, (∀ j, |(z j).re| ≤ 1) → finrankEqSubmodule b (‖y z‖ + ‖ψ (y z)‖) ≤ R * Real.exp (R * ∑ j, ((z j).im + 1))) :
    distLeAdd R (fun z => G (y z)) (fun z => G' (y z)) fun j => AutomorphicForms.adjoinEqA D (T j) where
  dim := d
  analyticAtGtPolynomial i k := ⟨fun z u => analyticAtGt_38 c p (linearIndependentIff u) (fr.differentiableAtGtTop.2 _ (e z (linearIndependentIff u)) i k).1, fun z u => analyticAtGt_38 c p (linearIndependentIff u) (fr.differentiableAtGtTop.2 _ (e z (linearIndependentIff u)) i k).2⟩
  aevalIdentity j := ⟨(hT j).1, fun l => ((p.2.2.2 j).2.1 l).units_val.map (Int.castRingHom ℂ).mapMatrix, fun i k =>
    (Complex.norm_intCast ((T j).1 i k)).trans_le (by exact_mod_cast ((hT j).2 i k).1)⟩
  mapsToIdentity z u := ⟨(fr.fl _ (e z (linearIndependentIff u))).1, fun j => by
    simp only [(p.2.2.2 j).2.2 z (linearIndependentIff u)]
    exact fr.inv _ (p.2.2.2 j).1 (hT j).1 _ (e z (linearIndependentIff u))⟩
  grImpl z u v i k := (fr.grImpl _ (e z (linearIndependentIff u)) i k).imp (·.trans (grImpl z u v)) (·.trans (grImpl z u v))

theorem appendGt (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) (p : PderivGtCondition M y T) (e : ∀ z ∈ matrixInProof_55 1 a, y z ∈ O) (fr : frameInProof D M b O ψ G G' S₀ S₁) (oneLtValuation : PrimrecPredEncCondition R (RangeIsAlgClosedCondition 1000 a) f)
    (hι : ∀ z ∈ matrixInProof_55 (3 / 4) a, ∀ k, ψ (y z) k = f (eeImpl z) (ι k)) (l : 1 + R + b ≤ R') :
    EvenAevalIdentityValuationData R' (fun z => Fin.append (f (eeImpl z)) (eeImpl z)) fun z => G (y z) := fun j => by
  obtain ⟨Ω, d, h⟩ := fr.aevalEqPolynomial
  refine ⟨fun z => ∑ t, (2 * π * I * (eeImpl z j * fderiv ℂ f (eeImpl z) (Pi.single j 1) (ι t))) • (Ω t).map (eval (ψ (y z))),
    fun i k => ?_, fun z u i k => ?_⟩
  · refine (valuationSubringInProof.mprInProof (u := fun t z => 2 * π * I * (eeImpl z j * fderiv ℂ f (eeImpl z) (Pi.single j 1) (ι t)) * eval (ψ (y z)) (Ω t i k))
      Finset.univ fun t _ => ?_).congr fun z _ => Matrix.sum_apply ..
    exact ((((valuationSubringInProof.totalDegreeEqC (g := (eeImpl · j)) ⟨Fin.natAdd m j, fun z _ => (Fin.append_right (f (eeImpl z)) (eeImpl z) j).symm⟩).mul
      (((oneLtValuation.2 (ι t) j).pull mapsToMatrix).ext fun i => ⟨Fin.castAdd a i, fun z _ => (Fin.append_left (f (eeImpl z)) (eeImpl z) i).symm⟩)).coeffMemW _).mul
      (valuationSubringInProof.aevalEqEval (u := fun z => ψ (y z)) (d t i k) fun s => valuationSubringInProof.totalDegreeEqC ⟨Fin.castAdd a (ι s), fun z u =>
        (hι z u s).trans (Fin.append_left (f (eeImpl z)) (eeImpl z) _).symm⟩)).mono (by omega)
  · have n : AnalyticAt ℂ (fun w : ℂ => z + w • (Pi.single j 1 : V a)) 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have z0 : z + (0 : ℂ) • (Pi.single j 1 : V a) = z := by simp
    have ev : ∀ᶠ w : ℂ in 𝓝 0, z + w • (Pi.single j 1 : V a) ∈ matrixInProof_55 (3 / 4) a :=
      n.continuousAt.eventually (isOpenMatrix_2.eventually_mem (Set.mem_of_eq_of_mem z0 u))
    have k1Impl := h (fun w => y (z + w • Pi.single j 1)) (ev.mono fun w v => e _ (linearIndependentIff v)) ((p.2.2.1 z (linearIndependentIff u)).comp_of_eq n z0) i k
    have dl : ∀ t, deriv (fun w : ℂ => ψ (y (z + w • Pi.single j 1)) t) 0 =
        2 * π * I * (eeImpl z j * fderiv ℂ f (eeImpl z) (Pi.single j 1) (ι t)) := fun t => by
      have H : HasDerivAt (fun w : ℂ => f (eeImpl (z + w • Pi.single j 1))) (fderiv ℂ f (eeImpl z) (existsFderivContDiff z (Pi.single j 1))) 0 :=
        ((oneLtValuation.1 _ (mapsToMatrix u)).differentiableAt.hasFDerivAt.comp z (hasFDerivAtInProof z)).hasLineDerivAt _
      refine (EventuallyEq.deriv_eq (ev.mono fun w v => hι _ v t)).trans ((hasDerivAt_pi.1 H (ι t)).deriv.trans ?_)
      rw [singleIdentity_86, map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    simp only [dl, z0] at k1Impl
    exact (HasDerivAt.deriv ((analyticAtGt_38 c p (linearIndependentIff u) (fr.differentiableAtGtTop.2 _ (e z (linearIndependentIff u)) i k).1).differentiableAt.hasFDerivAt.hasLineDerivAt _)).symm.trans k1Impl

section
variable (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (subInProof_6 : ForAllDataMatrixCondition_2) (natDegreeEqQ : SubringMatrixCondition_3) (un : MatrixAnalyticOnNhdCondition) (no : MvPolynomialMonicCondition_2) (rangeLeStar : NumberFieldSubmoduleCondition) (algebraMapIdentity_3 : MatrixDimContainsSpecialLinear) (cn : MvPowerSeriesOrderCondition)
  {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} (M0 : 0 < M) (M3Impl : 3 ∣ M) (bs : D.Base M θ 𝒯)
  {s : ℕ} {ζ : V s} {F : ℕ → ℕ} (o : SubmoduleCompletionMvPolynomialData ζ F) (g : MatrixMvPolynomialMatrixZeroLocus D b) (l : b ≤ R) (ac : castInProof_2 D M θ ζ b O ψ) (fr : frameInProof D M b O ψ G G' S₀ S₁)
include o in
theorem ackBound_7 {j k : ℕ} (h : j ≤ k) (x : ℕ) : F^[j] x ≤ F^[k] x :=
  Function.monotone_iterate_of_id_le (fun x => (ValInvImpTheory.powIdentity_2 le_rfl).trans (o.grImpl.le x)) h x
include addBound_2 subInProof_6 natDegreeEqQ un no rangeLeStar algebraMapIdentity_3 cn M0 M3Impl bs o g l ac fr

theorem oneLeValuation (c : MatrixDimDimData ζ R 1000 φ) (mp : Set.MapsTo φ (RangeIsAlgClosedCondition 1000 a) (ψ '' O)) :
    ∃ 𝔉, PureShimuraBounds.F.UnivCastCondition D θ 𝔉 (fun δ e => iteratedTower (D.n ^ 2 + 40) (δ + e + A 12 (F^[2] R))) ∧
      ∀ x ∈ subalgebraInProof a, ∃ w ∈ O, 𝔉 w ∧ subringInProof_35 (A 8 (F^[2] R)) w ∧ ψ w = φ x := by
  obtain ⟨K, -⟩ := addBound_2 D
  have analyticAtGtPolynomial := c.1.analyticAtGtPolynomial
  have submoduleInProof_70 : ContainsSpecialLinearImpl R := le_trans g.smImpl.1 l
  have gp : ∀ k, ∀ x ∈ RangeIsAlgClosedCondition 900 a, ‖φ x k‖ * ∏ j, ‖x j‖ ^ R ≤ (F^[2] R : ℕ) := fun k =>
    subInProof_6 s ζ F R o submoduleInProof_70 a c.1.1 (φ · k) (fun x u => analyticAt_pi_iff.1 (analyticAtGtPolynomial x u) k) (c.1.elimMono k)
  have MvPolynomialTotalDegreeCondition_18 : R ≤ F^[2] R := ackBound_7 o (j := 0) zero_le_two R
  generalize F^[2] R = S at gp MvPolynomialTotalDegreeCondition_18
  obtain ⟨⟨constantSizeCInProof, -, m, matrixInProof_60, f, oneLtValuation, elimMono, hk⟩, im⟩ := c
  choose ι hι using hk
  have B : ContainsSpecialLinearImpl S := le_trans submoduleInProof_70 MvPolynomialTotalDegreeCondition_18
  have matrixOfApply := l.trans MvPolynomialTotalDegreeCondition_18
  have boxSubmoduleZMod := g.smImpl.2.1.trans matrixOfApply
  have oneMemPow : (1 : V a) ∈ subalgebraInProof a := fun j => ⟨one_ne_zero, norm_one.le⟩
  obtain ⟨y₀, u₀, e₀⟩ := mp (subalgebraInclusion (by norm_num) oneMemPow)
  obtain ⟨γ, hγ, cardInProof_147⟩ := ac.isOpenMemTarget y₀ u₀
  obtain ⟨y, T, p, y0Impl, e⟩ := natDegreeEqQ D M κ θ 𝒯 M0 M3Impl bs s ζ b r O ψ a φ ac analyticAtGtPolynomial mp _ (ac.inv γ hγ y₀ u₀).1 ((ac.inv γ hγ y₀ u₀).2.trans e₀)
  have n0 : ‖y 0‖ ≤ A 3 S := by
    have n1 : ‖ψ y₀‖ ≤ S := e₀ ▸ (pi_norm_le_iff_of_nonneg S.cast_nonneg).2 fun k => by simpa using gp k 1 (subalgebraInclusion (by norm_num) oneMemPow)
    have := addLeExp_2 (b := b) (B := S) (C := A 3 S) (norm_nonneg (ψ y₀)) le_rfl le_rfl (le_trans (by decide) B) (by simpa using n1) (by simp)
      (ValInvImpTheory.finrankEqSubmodule B (ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.powIdentity_2 matrixOfApply) (ValInvImpTheory.evalGtIdentity B (j := 0) (ValInvImpTheory.coeffEqSupport B (by decide)) le_rfl)) (ValInvImpTheory.powIdentity_2 matrixOfApply)) (ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.powIdentity_2 matrixOfApply) (ValInvImpTheory.powIdentity_2 le_rfl))
    rw [add_zero, mul_zero, Real.exp_zero, mul_one] at this
    exact y0Impl ▸ cardInProof_147.trans this
  obtain ⟨N, nlImpl, hT, gy⟩ := un D M (A 3 S) a y T (leTransCastLe_2 g (ValInvImpTheory.powIdentity_2 matrixOfApply)) (ValInvImpTheory.powIdentity_2 (constantSizeCInProof.trans MvPolynomialTotalDegreeCondition_18)) p n0
  rw [ValInvImpTheory.addIdentity_4] at nlImpl hT gy
  have hψ : ∀ z ∈ matrixInProof_55 (3 / 4) a, ∀ k, ψ (y z) k = f (eeImpl z) (ι k) := fun z u k => (congrFun (e z (linearIndependentIff u)).2 k).trans (hι k _ (mapsToMatrix u))
  have minpolyIdentity : distLeAdd (A 9 S) (fun z => G (y z)) (fun z => G' (y z)) fun j => AutomorphicForms.adjoinEqA D (T j) :=
    traceEndInlInjective K p (fun z u => (e z u).1) fr (fun j => ⟨(hT j).1 ▸ comapIdentityEqZero_4 (nlImpl.2.2 j j j).2, impCastLe (hT j).2 (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide))⟩)
      ⟨ValInvImpTheory.powIdentity_2 (constantSizeCInProof.trans MvPolynomialTotalDegreeCondition_18), ValInvImpTheory.powIdentity_2 boxSubmoduleZMod, ValInvImpTheory.powIdentity_2 (fr.differentiableAtGtTop.1.trans matrixOfApply)⟩ fun z u v =>
      addLeExp_2 (B := A 6 S) (norm_nonneg _) (norm_nonneg _) (Finset.sum_nonneg fun j _ => addNonneg_3 u j) (ValInvImpTheory.coeffEqSupport B (by decide))
        ((gy z u).trans (normLeExp_9 u v (ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide)) (ValInvImpTheory.finrankEqSubmodule B (ValInvImpTheory.coeffEqSupport B (by decide)) le_rfl)) (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide))))
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => (e z (linearIndependentIff u)).2 ▸
          xLeExp u (gp k _ (expNeZeroExpIdentityMem u)) (ValInvImpTheory.powIdentity_2 le_rfl) (ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.coeffEqSupport B (by decide)) (ValInvImpTheory.powIdentity_2 MvPolynomialTotalDegreeCondition_18)))
        (ValInvImpTheory.finrankEqSubmodule B (ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.powIdentity_2 matrixOfApply) (ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.coeffEqSupport B (by decide)) le_rfl)) (ValInvImpTheory.powIdentity_2 matrixOfApply)) (ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.powIdentity_2 matrixOfApply) (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide)))
  have fl : ∀ z ∈ matrixInProof_55 (3 / 4) a, dualNumber D S₀ S₁ (y z) (G (y z)) := fun z u => (fr.fl _ (e z (linearIndependentIff u)).1).2
  obtain ⟨psImpl, ho⟩ := no D M _ _ a q y T N _ _ S₀ S₁ (leTransCastLe_2 g (ValInvImpTheory.powIdentity_2 matrixOfApply)) p (n0.trans (Nat.cast_le.2 (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide)))) nlImpl
    (fun j => (hT j).1) minpolyIdentity fl
  obtain ⟨Γ, hHasStrictFDerivAtGt, hΓ⟩ := fr.idealIdentity
  have cl := algebraMapIdentity_3 s ζ (A 9 S) a D.n q m f _ _ _ (isKillingDistinct D.L ℂ) (ValInvImpTheory.factorialBound B) (ValInvImpTheory.powIdentity_2 (matrixInProof_60.trans MvPolynomialTotalDegreeCondition_18)) (oneLtValuation.mono (ValInvImpTheory.powIdentity_2 MvPolynomialTotalDegreeCondition_18) subset_rfl)
    (fun i => (elimMono i).mono (ValInvImpTheory.powIdentity_2 MvPolynomialTotalDegreeCondition_18) subset_rfl fun _ _ => rfl) minpolyIdentity
    (appendGt K p (fun z u => (e z u).1) fr oneLtValuation hψ (ValInvImpTheory.ad B (ValInvImpTheory.ad B (ValInvImpTheory.coeffEqSupport B (by decide)) (ValInvImpTheory.powIdentity_2 MvPolynomialTotalDegreeCondition_18)) (ValInvImpTheory.powIdentity_2 matrixOfApply))) (PureShimura.L.detNeZero D.mem)
    fun i k => ((valuationSubringInProof.aevalEqEval (u := fun z => ψ (y z)) (hHasStrictFDerivAtGt i k) fun t => valuationSubringInProof.totalDegreeEqC ⟨ι t, fun z u => hψ z u t⟩).mono
      ((mul_one b).trans_le (ValInvImpTheory.powIdentity_2 matrixOfApply))).congr fun z u => congrFun₂ (hΓ _ (e z (linearIndependentIff u)).1) i k
  rw [ValInvImpTheory.addIdentity_4] at cl ho
  obtain ⟨ι₀, h₀⟩ := ac.polynomialMvPolynomial
  refine ⟨_, cn D κ θ M _ a m q y T (fun z => f (eeImpl z)) (fun i => ι (ι₀ i)) _ S₀ S₁ (ValInvImpTheory.factorialBound B) (ValInvImpTheory.powIdentity_2 boxSubmoduleZMod) p
    (fun z u => (oneLtValuation.1 _ (mapsToMatrix (powBoundCastInjective u))).comp (analyticAtInProof_18 z)) (fun i k => (minpolyIdentity.analyticAtGtPolynomial i k).1.mono powBoundCastInjective) (fun z u => ⟨?_, fl z (powBoundCastInjective u), ?_⟩) cl,
    fun x u => ?_⟩
  · exact (h₀ _ (e z (linearIndependentIff (powBoundCastInjective u))).1).imp fun c w => ⟨w.1, fun i => (w.2 i).trans (congrArg (c * ·) (hψ z (powBoundCastInjective u) _))⟩
  · refine ((valueNeZero_13 (analyticAtGtPolynomial _ (mapsToMatrix (powBoundCastInjective u))).differentiableAt (im _ (mapsToMatrix (powBoundCastInjective u))) (φ (eeImpl z))).and
      (nhdsWithin_le_nhds (isOpenMatrix_2.mem_nhds (linearIndependentIff (powBoundCastInjective u))))).mono fun w v h => v.1 ?_
    rw [← (e w v.2).2, h, (e z (linearIndependentIff (powBoundCastInjective u))).2]
  · obtain ⟨z, hz, rfl⟩ := xIdentity_78 u
    have subringInProof_19 : z ∈ submoduleInProof_39 a := fun j => ⟨(hz j).1, lt_of_lt_of_le (by norm_num) (hz j).2⟩
    obtain ⟨x, hx, casesZero, tr⟩ := ho z fun j => ⟨(hz j).1.le, (hz j).2⟩
    have := rangeLeStar D _ a N (leTransCastLe_2 g (ValInvImpTheory.powIdentity_2 matrixOfApply)) (subringMonoMemPts nlImpl (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide))) psImpl (fun j => (z j).im) (fun j => (hz j).2) x hx casesZero _ tr
    rw [ValInvImpTheory.addIdentity_4] at this
    exact ⟨y z, (e z (linearIndependentIff (powBoundCastInjective subringInProof_19))).1, ⟨z, subringInProof_19, rfl⟩, this, (e z (linearIndependentIff (powBoundCastInjective subringInProof_19))).2⟩

theorem chartImpl (comapIffValuation : MvPolynomialSubmoduleSubgroupData ζ R (Set.univ : Set (V r)) (DifferentiableExpCondition_2 ζ b)) :
    ∃ 𝔉, PureShimuraBounds.F.UnivCastCondition D θ 𝔉 (fun δ e => R * iteratedTower (D.n ^ 2 + 40) (δ + e + A 12 (F^[2] R))) ∧
      ∀ x ∈ O, ∃ γ ∈ D.subMembership M, 𝔉 (arithmeticAction γ x) ∧ subringInProof_35 (A 8 (F^[2] R)) (arithmeticAction γ x) := by
  obtain ⟨N, hN, a, φ, c, comapIffValuation⟩ := comapIffValuation
  have : ∀ i, ∃ 𝔉, PureShimuraBounds.F.UnivCastCondition D θ 𝔉 (fun δ e => iteratedTower (D.n ^ 2 + 40) (δ + e + A 12 (F^[2] R))) ∧
      ∀ x ∈ subalgebraInProof (a i), φ i x ∈ ψ '' O → ∃ w ∈ O, 𝔉 w ∧ subringInProof_35 (A 8 (F^[2] R)) w ∧ ψ w = φ i x := fun i => by
    by_cases h : ∃ x ∈ subalgebraInProof (a i), φ i x ∈ ψ '' O
    · obtain ⟨x, u, w, v, e⟩ := h
      have u' : x ∈ RangeIsAlgClosedCondition 1000 (a i) := subalgebraInclusion (by norm_num) u
      exact (oneLeValuation addBound_2 subInProof_6 natDegreeEqQ un no rangeLeStar algebraMapIdentity_3 cn M0 M3Impl bs o g l ac fr (c i).1 fun x' u'' => ac.im w v _ fun Q z => e ▸ ((c i).2 Q z).elim
        (fun k => iff_of_true (k x u') (k x' u'')) fun k => iff_of_false (k x u') (k x' u'')).imp fun _ k => ⟨k.1, fun x u _ => k.2 x u⟩
    · exact ⟨_, mulGtEmptyGt, fun x u v => (h ⟨x, u, v⟩).elim⟩
  choose 𝔉 h h' using this
  refine ⟨_, mulGt_57 h ((Fintype.card_fin N).trans_le hN), fun x u => ?_⟩
  obtain ⟨i, z, v, e⟩ := comapIffValuation (ψ x) trivial
  obtain ⟨w, u', k, k', e'⟩ := h' i z v ⟨x, u, e.symm⟩
  obtain ⟨ι, t⟩ := ac.polynomialMvPolynomial
  obtain ⟨c, c0, d⟩ := t x u
  obtain ⟨c', hValueNonneg_32, d'⟩ := t w u'
  obtain ⟨γ, hγ, rfl⟩ := (bs.sep x (ac.op.2 x u).1 w (ac.op.2 w u').1).1 ⟨c' / c, div_ne_zero hValueNonneg_32 c0, funext fun j => by
    rw [Pi.smul_apply, d, d', e', e, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ c0]⟩
  exact ⟨γ, hγ, ⟨i, k⟩, k'⟩
end

theorem top (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (ce : ContainsSpecialLinearUnivCondition) (subInProof_6 : ForAllDataMatrixCondition_2) (natDegreeEqQ : SubringMatrixCondition_3) (un : MatrixAnalyticOnNhdCondition) (no : MvPolynomialMonicCondition_2) (rangeLeStar : NumberFieldSubmoduleCondition) (algebraMapIdentity_3 : MatrixDimContainsSpecialLinear) (cn : MvPowerSeriesOrderCondition) (fractionRingAlgebraMap : BaseConditionContainsSpecialLinear) : HImageDisjointAckConditionCondition := by
  intro D M κ _ θ 𝒯 M0 M3Impl bs s ζ F b o g ⟨𝒪, n, comapIffValuation, h⟩ P sp
  have B := g.smImpl.1
  have l : b ≤ F^[115 * b] b := ackBound_7 o (j := 0) (Nat.zero_le _) b
  have L : A 12 (F^[2] (F^[115 * b] b)) ≤ mvPolynomialPolynomial (casesZero F) b := by
    have b2Impl : b + b ≤ casesZero F b := ((ValInvImpTheory.ad B (ValInvImpTheory.powIdentity_2 le_rfl) (ValInvImpTheory.powIdentity_2 le_rfl)).trans (o.grImpl.le b)).trans (ackBound_7 o (j := 1) (k := 99) (by decide) b)
    have b1Impl : 1 ≤ b := le_trans (by decide) B
    have a2 : ∀ x, A 12 x ≤ F^[2] x := fun x =>
      (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (k := 9 + 9) (by decide)).trans (ValInvImpTheory.addIdentity_4.ge.trans ((o.grImpl.le _).trans (o.grImpl.mono (o.grImpl.le x))))
    refine (a2 _).trans ?_
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, mvPolynomialPolynomial]
    generalize casesZero F b = t at b2Impl
    rw [casesZero, ← Function.iterate_mul]
    exact ackBound_7 o (by omega) b
  have cl : ∀ r ≤ b, MvPolynomialSubmoduleSubgroupData ζ (F^[115 * b] b) (Set.univ : Set (V r)) (DifferentiableExpCondition_2 ζ b) := fun r k =>
    (ce s ζ F b r o B k).mono (ackBound_7 o (Nat.mul_le_mul_left _ k) b) subset_rfl
  generalize F^[115 * b] b = R at l L cl
  have : ∀ O : 𝒪, ∃ 𝔉, PureShimuraBounds.F.UnivCastCondition D θ 𝔉 (fun δ e => R * iteratedTower (D.n ^ 2 + 40) (δ + e + A 12 (F^[2] R))) ∧
      ∀ x ∈ O.1, ∃ γ ∈ D.subMembership M, 𝔉 (arithmeticAction γ x) ∧ subringInProof_35 (A 8 (F^[2] R)) (arithmeticAction γ x) := fun O =>
    let ⟨r, _, _, _, _, _, _, ac, fr⟩ := h O.1 O.2
    chartImpl addBound_2 subInProof_6 natDegreeEqQ un no rangeLeStar algebraMapIdentity_3 cn M0 M3Impl bs o g l ac fr (cl r ac.op.1)
  choose 𝔉 k k' using this
  have MvPolynomialTotalDegreeCondition_18 : R ≤ F^[2] R := ackBound_7 o (j := 0) zero_le_two R
  generalize F^[2] R = S at L k k' MvPolynomialTotalDegreeCondition_18
  have matrixOfApply : b ≤ A 8 S := ValInvImpTheory.powIdentity_2 (l.trans MvPolynomialTotalDegreeCondition_18)
  refine mulLeMulOfNonnegRightCastLe_5 (fractionRingAlgebraMap D M κ θ 𝒯 M0 M3Impl bs (A 8 S) _ _ P (le_trans B matrixOfApply) (g.smImpl.2.1.trans matrixOfApply) (impCastLe sp matrixOfApply) (fun x u => ?_)
    (mulGt_57 k ((Fintype.card_coe 𝒪).trans_le n))) (fun x u => impMulLeMulOfNonnegRight u (one_div_le_one_div_of_le
      (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) B)) (Nat.cast_le.2 matrixOfApply))) fun δ e => ?_
  · obtain ⟨O, v, w⟩ := comapIffValuation x u
    obtain ⟨γ, hγ, p, p'⟩ := k' ⟨O, v⟩ x w
    exact ⟨γ, hγ, ⟨_, p⟩, p'⟩
  · have t : ∀ x j, x ≤ A 12 S → x ≤ iteratedTower j (δ + e + mvPolynomialPolynomial (casesZero F) b) := fun x j p =>
      ((p.trans L).trans le_add_self).trans (monotoneNatOfLeSuccLtTwoPowSelfLe (j := 0) j.zero_le)
    exact (addEqMul_8 (t _ _ (ValInvImpTheory.addIdentity_4.le.trans (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide)))) (addEqMul_8 (t _ _ (ValInvImpTheory.powIdentity_2 (l.trans MvPolynomialTotalDegreeCondition_18))) (addEqMul_8 (t _ _ (ValInvImpTheory.powIdentity_2 MvPolynomialTotalDegreeCondition_18))
      (recPowLePowRightLe _ (Nat.add_le_add_left L _))))).trans (monotoneNatOfLeSuccLtTwoPowSelfLe (by omega))

end PureShimuraBounds.PolydiscPointCounting.PiNormLeIffOfNonnegAppendRightTheory
