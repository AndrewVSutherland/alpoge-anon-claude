import P.DiophantineApplications.TwoAdicOcticApproximation.TwoFourNeZero

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers.mvPowerSeries_2
open Arithmetic.FourTermSeventhPowers

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [ValuationTacticClass K t]
local notation "T" => sumIffAeval K t
variable {C : RealDepData K t} {μ π a δ s w b c r n Q : subringInProof_32 K t} (N : mvPowerSeries_2 C μ π a δ s w b c r n Q)
include N

theorem rangeEqIdeal {j₀ : subringInProof_32 K t} (c₀ : addSubgroupLam j₀) (h₀ : pairedWronskianRatio (C.p - j₀ * C.x * C.z) ≤ pairedWronskianRatio (μ ^ 2)) : ∃ e k l g L : subringInProof_32 K t,
    addSubgroupLam e ∧ addSubgroupLam k ∧ addSubgroupLam l ∧
    s ^ 2 + T + π ^ 2 * s - (e * Q + k * T ^ 2 + l * 1) = g ∧ pairedWronskianRatio L ≤ max (pairedWronskianRatio (μ ^ 2)) (pairedWronskianRatio ((π ^ 2) ^ 2 * μ)) ∧
    pairedWronskianRatio (g ^ 2) ≤ pairedWronskianRatio L ∧ pairedWronskianRatio (e ^ 2 + μ) ≤ pairedWronskianRatio L ∧ pairedWronskianRatio (μ * π ^ 2 + e ^ 3) ≤ pairedWronskianRatio L := by
  have := N.valuationLtIsAlgebraic; have := N.grImpl; have := N.twoInProof_3; have := N.padicIntDistinct; have := N.cc; have := N.cbImpl; have := N.twoInProof; have matrixGeneralLinearGroup_3 := N.matrixGeneralLinearGroup_3
  have := N.ga; have := N.subgroupEquiv_13; have := C.mvPolynomialInProof_10; have := C.existsIsUnitFactorial; have := C.gp
  have hμ := N.hμ
  have hE : pairedWronskianRatio (s ^ 2 + T + π ^ 2 * s) < 1 := (congrArg pairedWronskianRatio (by ring)).trans_lt (nonnegativeLtR (nonnegativeLtR N.hs
    ((nonnegativeBound 2 T).trans_lt (by rw [C.n2Impl]; norm_num))) ((nonnegativeBound π (π * s)).trans_lt N.hπ))
  obtain ⟨e, k, l, ce, matrixInProof_23, cl, ne, mulIdentity_16, nlImpl, ho⟩ := C.nonnegativeLtOne_3 (k := 2) (f' := T ^ 2) (f'' := 1) (g := s ^ 2 + T + π ^ 2 * s) matrixGeneralLinearGroup_3
    (by gg) (by gg) (fun R v x hx y hy z hz h => by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at h
      obtain ⟨h1, h2, h3⟩ := submoduleCompletion.aIdentity_97 (R.submoduleMembership_4 v) (N.submoduleInProof_2 R v) (pow_mem hx 2) (pow_mem hy 2) (pow_mem hz 2) (by
        c2 (R.G v).two, (x * R.ρ v Q + y * R.T v ^ 2 + z) * h + x ^ 2 * N.powIdentity_18 R v)
      exact ⟨pow_eq_zero_iff two_ne_zero |>.1 h1, pow_eq_zero_iff two_ne_zero |>.1 h2,
        pow_eq_zero_iff two_ne_zero |>.1 h3⟩) (by gg)
  replace ne := ne.trans_lt hE
  replace mulIdentity_16 := mulIdentity_16.trans_lt hE
  replace nlImpl := nlImpl.trans_lt hE
  obtain ⟨g, hg⟩ : ∃ g, s ^ 2 + T + π ^ 2 * s - (e * Q + k * T ^ 2 + l * 1) = g := ⟨_, rfl⟩
  have subgroupNormSq : subgroupEquiv 2 g := by rw [← hg]; gg
  have valuationSubringInProof_2 : pairedWronskianRatio g < 1 := hg ▸ nonnegativeLtR_2 hE (nonnegativeLtR (nonnegativeLtR ((nonnegativeBound _ _).trans_lt ne) ((nonnegativeBound _ _).trans_lt mulIdentity_16))
    ((nonnegativeBound _ _).trans_lt nlImpl))
  have sp : ∀ {x : subringInProof_32 K t} (m : ℕ), pairedWronskianRatio x < 1 → pairedWronskianRatio (x ^ (m + 1)) < 1 := fun m h =>
    (congrArg pairedWronskianRatio (pow_succ _ m)).trans_lt ((nonnegativeBound_3 _ _).trans_lt h)
  obtain ⟨L1, -, e1⟩ := primrecSuccNonneg_4 (g ^ 2) (e ^ 2 + μ)
  obtain ⟨L2, -, e2⟩ := primrecSuccNonneg_4 (k ^ 2 + l ^ 2 + (w + c) ^ 4 + μ * (k + l)) (μ * π ^ 2 + e ^ 3)
  obtain ⟨L, algebraMapInProof, eL⟩ := primrecSuccNonneg_4 L1 L2
  rw [e1, e2] at eL
  have b1Impl := ((le_max_left _ _).trans (le_max_left _ _)).trans eL.ge
  have b2Impl := ((le_max_right _ _).trans (le_max_left _ _)).trans eL.ge
  have b3Impl := ((le_max_left _ _).trans (le_max_right _ _)).trans eL.ge
  have b4Impl := ((le_max_right _ _).trans (le_max_right _ _)).trans eL.ge
  refine ⟨e, k, l, g, L, ce, matrixInProof_23, cl, hg, le_of_not_gt fun hL => ?_, b1Impl, b2Impl, b4Impl⟩
  have idealInProof_5 : pairedWronskianRatio L < 1 := eL.trans_lt (max_lt (max_lt (sp 1 valuationSubringInProof_2) (nonnegativeLtR (sp 1 ne) hμ)) (max_lt
    (nonnegativeLtR (nonnegativeLtR (nonnegativeLtR (sp 1 mulIdentity_16) (sp 1 nlImpl)) (sp 3 N.small)) ((nonnegativeBound _ _).trans_lt hμ))
    (nonnegativeLtR ((nonnegativeBound _ _).trans_lt hμ) (sp 2 ne))))
  obtain ⟨y, subIffAsIdeal, rfl⟩ := algebraMapInProof.pNeNatDegree two_pos
  have hn := N.hn.trans_lt hL
  obtain ⟨m1, prodEqMul⟩ := max_lt_iff.1 hL
  have p0 := (isOfFinOrderLeSpan _).trans_lt m1
  have y0Impl := nonnegativeNeZero p0
  have ny : pairedWronskianRatio y < 1 := (nonnegativeEqDet (g := 1) (by rwa [one_pow, nonnegativeEqOne])).trans_eq nonnegativeEqOne
  obtain ⟨G, rfl, -, hMulIdentityNonnegativeBound⟩ := subIffAsIdeal.mulIdentity_10 (nonnegativeBound_2 two_ne_zero b1Impl)
  replace subgroupNormSq := hMulIdentityNonnegativeBound 2 subgroupNormSq
  obtain ⟨i, h4, ci, -⟩ := algebraMapInProof.mulIdentity_10 b2Impl
  obtain ⟨j, h5, cjImpl, -⟩ := algebraMapInProof.mulIdentity_10 b3Impl
  obtain ⟨x, hx, ofRealIdentity, -⟩ := algebraMapInProof.mulIdentity_10 b4Impl
  replace ci := ci (by cn)
  replace cjImpl := cjImpl (by cn)
  replace ofRealIdentity := ofRealIdentity (by cn)
  obtain ⟨S, hS⟩ : ∃ S, S = i * T ^ 4 * (1 + T) ^ 2 + j * T ^ 5 + x * s * T ^ 3 * (1 + T) ^ 3 + (1 + T) ^ 4 * G ^ 2 * T :=
    ⟨_, rfl⟩
  obtain ⟨y₀, y₁, g₀, g₁, hW, he⟩ : ∃ y₀ y₁, subgroupEquiv 3 y₀ ∧ subgroupEquiv 3 y₁ ∧
      pairedWronskianRatio (Q ^ 4 * C.p - y ^ 2 * (j₀ * S) - T ^ 7 * y₀ - y₁) < pairedWronskianRatio (y ^ 2) ∧ pairedWronskianRatio (e ^ 4) < pairedWronskianRatio (y ^ 2) := by
    obtain ⟨B, _, ψ, hψ⟩ := tailGt (K := K) (t := t) p0
    have f := fun {z : subringInProof_32 K t} (h : pairedWronskianRatio z < 1) => (hψ _).2 (algebraMapInProof.valuationStrictBound_2 y0Impl h)
    have g1 := f N.hπ
    have g2 := f ne
    have continuousLinearMapInProof := f mulIdentity_16
    have subgroupInProof_2 := f nlImpl
    have decayLog := f N.small
    have liftExistsNatGe := f ny
    have impLieMem := (hψ _).2 (nonnegativeStrictBound (nonnegativeEqDet m1) le_rfl)
    have subDep_3 := (hψ _).2 m1
    have finrankPosTransLe := (hψ _).2 (nonnegativeStrictBound (nonnegativeEqDet m1) (nonnegativeEqDet hn).le)
    have hGBound := (hψ _).2 hn
    have mulVecMulVecMulVecSmulMem_2 := (hψ _).2 prodEqMul
    have subgroupEquiv_8 := (hψ _).2 (h₀.trans_lt m1)
    have a0 := congrArg ψ N.two
    have a1 := congrArg ψ N.hQ
    have a2 := congrArg ψ hg
    have a3 := congrArg ψ N.hr
    have a4Impl := congrArg ψ h4
    have ackBound_2 := congrArg ψ h5
    have ackBound_3 := congrArg ψ hx
    have a7 := congrArg ψ N.ha
    have ackBound_5 := congrArg ψ N.hd
    have valuationBoundContainsSpecialLe := congrArg ψ (congrArg₂ (· * ·) N.hx N.hz)
    refine ⟨j₀ * (1 + π ^ 4 * (s ^ 2 + π ^ 2 * r ^ 2 + (w + c) ^ 2) + k ^ 2 * T * (C.x * C.z) +
      e ^ 2 * ((w + c) ^ 2 + s ^ 2) + μ * π ^ 2 * Q + μ * k + μ * a + μ + μ * π ^ 2 * b),
      j₀ * (T ^ 3 + π ^ 4 * T * s ^ 2 + l ^ 2 * (C.x * C.z) + e ^ 2 * ((w + c) ^ 2 * T ^ 3 + T * s ^ 2) + μ * l * T ^ 3 +
      T ^ 2 * μ * (a + π ^ 2 * δ) + μ * (1 + π ^ 2 * w) * T ^ 3), by gg, by gg, ?_⟩
    rw [← hψ, ← hψ, hS]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 continuousLinearMapInProof subgroupInProof_2 decayLog liftExistsNatGe impLieMem subDep_3 finrankPosTransLe hGBound mulVecMulVecMulVecSmulMem_2 subgroupEquiv_8 a0 a1 a2 a3 a4Impl ackBound_2 ackBound_3 a7 ackBound_5 valuationBoundContainsSpecialLe ⊢
    have two : (2 : B) = 0 := by linear_combination a0 + ψ μ ^ 2 * ψ π ^ 16 * subDep_3
    refine ⟨?_, by linear_combination (ψ e ^ 2 - ψ μ) * a4Impl + ψ e * ψ i * g2 - ψ y * ψ i * impLieMem + subDep_3⟩
    linear_combination ψ j₀ * powIdentity_392 two a1 a2 a3 a4Impl ackBound_2 ackBound_3 a7 ackBound_5 rfl valuationBoundContainsSpecialLe g1 continuousLinearMapInProof subgroupInProof_2 decayLog liftExistsNatGe impLieMem subDep_3 finrankPosTransLe hGBound mulVecMulVecMulVecSmulMem_2 + ψ Q ^ 4 * subgroupEquiv_8
  obtain ⟨u, u', isUnitDet_2, hLogMax, e2⟩ := N.subgroupEquivEqPow_2 (S := G ^ 4 * C.p) (y := k ^ 4 * T * C.p + e ^ 4 * y₀)
    (y' := l ^ 4 * C.p + e ^ 4 * y₁) algebraMapInProof m1 prodEqMul (by gg) (by gg) (by
      obtain ⟨B, _, ψ, hψ⟩ := tailGt (K := K) (t := t) (nonnegativePos (pow_ne_zero 2 y0Impl))
      have g1 := (hψ _).2 (nonnegativeStrictBound he (addGt_3 hW.le (nonnegativeBound (y ^ 2) (j₀ * S))))
      have g2 := (hψ _).2 (nonnegativeStrictBound m1 m1.le)
      have a0 := congrArg ψ N.two
      rw [← hψ, show s ^ 2 + T + π ^ 2 * s = e * Q + k * T ^ 2 + l + y * G by linear_combination hg]
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 a0 ⊢
      have two : (2 : B) = 0 := by linear_combination a0 + ψ π ^ 16 * g2
      c2 two, g1)
  obtain ⟨R, ⟨o, addBoundMinpolyIdentity, hs, hG, hu, hu'⟩, z, z', hz, hz', e1⟩ := N.hw2Impl [(1, s), (2, G), (3, u), (3, u')]
    ⟨N.valuationLtIsAlgebraic, subgroupNormSq, isUnitDet_2, hLogMax⟩ algebraMapInProof m1 g₀ g₁ hW
  choose d hd e3Impl e4 e5 using fun v => submoduleCompletion.detNeZMod (R.submoduleMembership_4 v) (N.submoduleInProof_2 R v) (KillingFormToSubmoduleCondition.comapIdentity ci v) (KillingFormToSubmoduleCondition.comapIdentity cjImpl v) (KillingFormToSubmoduleCondition.comapIdentity ofRealIdentity v) (hs.1 v)
    (hG.1 v) (hz.1 v) (hz'.1 v) (hu.1 v) (hu'.1 v) (by
      have a1 := R.z (h₀.trans_lt (sp 1 hμ)) v
      have a2 := e1 v
      rw [hS] at a2
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2
      rw [N.residueEqZero, N.submatrixInProof, N.algebraMapEqSingle] at a1
      rwa [mul_right_cancel₀ (submoduleCompletion.detLogNeZero (R.submoduleMembership_4 v)) (show R.ρ v j₀ * R.T v = 1 * R.T v by linear_combination -a1),
        one_mul] at a2) (by
      have := e2 R v
      rwa [map_mul, map_pow, N.residueEqZero] at this)
  have hG' : R.ValuationCondition 2 fun v => R.ρ v G := hG
  have hu1 : R.ValuationCondition 3 fun v => R.ρ v u := hu
  have hValuationConditionIdentity_3 : R.ValuationCondition 1 fun v => R.T v := addBoundMinpolyIdentity
  have o' : R.ValuationCondition 0 fun _ => 1 := (KillingFormToSubmoduleCondition.ValuationCondition.distBound_5 addSubgroupLam.ackMembership).congr fun v => (map_one _).symm
  obtain ⟨d', cd, hd'⟩ := KillingFormToSubmoduleCondition.existsLtOrGeValuation (j := 3) (k := 4) (y := fun v => R.T v ^ 2) o addBoundMinpolyIdentity hd 1 0 (by valuationLtOne o)
    (fun v d b => submoduleCompletion.powEqOne_8 d b)
    (KillingFormToSubmoduleCondition.ValuationCondition.congr (y := fun v => R.ρ v u + R.ρ v i ^ 2) (by valuationLtOne o) fun v => by c2 (R.G v).two, e5 v)
    (KillingFormToSubmoduleCondition.ValuationCondition.congr (y := fun v => R.ρ v G ^ 2 + R.ρ v i * (R.T v * (1 + R.T v) ^ 2) + R.ρ v j) (by valuationLtOne o)
      fun v => by c2 (R.G v).two, e4 v)
  obtain ⟨d1, c1, f1⟩ := ci.pNeNatDegree two_pos
  obtain ⟨d2, hAddEqBy, f2⟩ := cd.pNeNatDegree two_pos
  obtain ⟨d3, c3Impl, f3Impl⟩ := (cd.add cjImpl).pNeNatDegree two_pos
  have realInProof_41 := ho y G d1 d2 d3 subIffAsIdeal (left_ne_zero_of_mul (pow_two y ▸ y0Impl)) hg c1 hAddEqBy c3Impl ((R.ker _).2 fun v => by
    have a1 := congrArg (R.ρ v) f1
    have a2 := congrArg (R.ρ v) f2
    have a3 := congrArg (R.ρ v) f3Impl
    have a4Impl := e4 v
    rw [hd' v] at a4Impl
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2 a3 a4Impl ⊢
    exact sub_eq_zero.2 ((R.G v).xEqY_15 (by
      c2 (R.G v).two, a4Impl + R.ρ v Q ^ 2 * a1 + R.T v ^ 4 * a2 + a3 + R.ρ v i * N.powIdentity_18 R v)))
  have a4Impl : R.ρ R.root G ^ 2 = _ := e4 R.root
  rw [R.z realInProof_41, zero_pow two_ne_zero] at a4Impl
  obtain ⟨z1Impl, z2Impl, powMemAddSubmonoid⟩ := submoduleCompletion.aIdentity_97 (R.submoduleMembership_4 _) (N.submoduleInProof_2 R _) (KillingFormToSubmoduleCondition.comapIdentity ci _) (hd _) (add_mem (hd _) (KillingFormToSubmoduleCondition.comapIdentity cjImpl _)) a4Impl.symm
  rw [z2Impl, zero_add] at powMemAddSubmonoid
  refine (max_lt (max_lt ?_ ?_) (max_lt ?_ ?_)).ne eL.symm
  · rw [mul_pow]; exact algebraMapInProof.valuationStrictBound_2 y0Impl (sp 1 realInProof_41)
  · rw [h4]; exact algebraMapInProof.valuationStrictBound_2 y0Impl (R.hOneStrictBound _ ci _ z1Impl)
  · rw [h5]; exact algebraMapInProof.valuationStrictBound_2 y0Impl (R.hOneStrictBound _ cjImpl _ powMemAddSubmonoid)
  · rw [hx]; exact algebraMapInProof.valuationStrictBound_2 y0Impl (R.hOneStrictBound _ ofRealIdentity _ (e3Impl R.root))

end Arithmetic.TwoAdicEighthPowers.mvPowerSeries_2
