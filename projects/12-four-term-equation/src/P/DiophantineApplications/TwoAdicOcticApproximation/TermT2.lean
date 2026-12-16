import P.DiophantineApplications.TwoAdicOcticApproximation.UEqPow
import P.DiophantineApplications.TwoAdicOcticApproximation.TermT

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Arithmetic.FourTermSeventhPowers

theorem powIdentity_686 {B : Type} [CommRing B] (m s t : B) (h : 2 = m ^ 4 * 1 ^ 8) :
    ∃ W, (t + m * s) ^ 8 - t ^ 8 = m ^ 8 * ((s ^ 2 + s * t) ^ 4 + m ^ 2 * s ^ 2 * t ^ 6 + m ^ 4 * W) :=
  ⟨m * s * t ^ 7 + 3 * m ^ 2 * s ^ 2 * t ^ 6 + 7 * m ^ 3 * s ^ 3 * t ^ 5 + 17 * s ^ 4 * t ^ 4 + 7 * m ^ 5 * s ^ 5 * t ^ 3 +
    7 * m ^ 2 * s ^ 6 * t ^ 2 + m ^ 7 * s ^ 7 * t - (2 * s ^ 7 * t + 3 * s ^ 6 * t ^ 2 + 2 * s ^ 5 * t ^ 3), by
    linear_combination ((m * s * t ^ 7 + 3 * m ^ 2 * s ^ 2 * t ^ 6 + 7 * m ^ 3 * s ^ 3 * t ^ 5 + 7 * m ^ 5 * s ^ 5 * t ^ 3 +
      m ^ 7 * s ^ 7 * t) * (4 + 2 * m ^ 4 + m ^ 8) + (m ^ 2 * s ^ 2 * t ^ 6 + 17 * m ^ 4 * s ^ 4 * t ^ 4 +
      7 * m ^ 6 * s ^ 6 * t ^ 2) * (2 + m ^ 4) + m ^ 4 * s ^ 4 * t ^ 4 -
      m ^ 8 * (2 * s ^ 7 * t + 3 * s ^ 6 * t ^ 2 + 2 * s ^ 5 * t ^ 3)) * h⟩
theorem powIdentity_664 {B : Type} [CommRing B] (two : (2 : B) = 0) {m s r t k l y G i h n N : B}
    (h1 : s ^ 2 + s = k * t ^ 2 + l + y * G) (h2 : (r ^ 2 + r * t) ^ 2 - (s ^ 2 + s) ^ 2 - m * (s + r * t ^ 3) = m ^ 2 * n)
    (h3 : k ^ 2 + l ^ 2 = y ^ 2 * i) (h4 : m = y ^ 2 * h) (hN : N = (t + m * r) * (1 + m * s)) (g1 : y ^ 2 * m = 0)
    (g2 : m ^ 2 = 0) : (s * (1 + t) + 1 * (r - s) * (t + m * s)) ^ 4 * N =
      y ^ 2 * (i * t ^ 5 + (1 + t) ^ 4 * G ^ 2 * t + h * (s ^ 3 * t + r ^ 3 * t ^ 6 + s * t ^ 5)) +
      t ^ 7 * (r ^ 2 + k ^ 2 * t * N + m * (r ^ 2 * s + r * t)) + (s ^ 2 * t + l ^ 2 * N + m * s ^ 2 * r) := by
  have a1 : (s * (1 + t) + 1 * (r - s) * (t + m * s)) ^ 4 = s ^ 2 + r ^ 2 * t ^ 6 + m * t ^ 4 * (s + r * t ^ 3) +
      k ^ 2 * t ^ 8 + l ^ 2 + y ^ 2 * (i * t ^ 4 + (1 + t) ^ 4 * G ^ 2) := by
    c2 two, (1 + t) ^ 4 * (s ^ 2 + s + k * t ^ 2 + l + y * G) * h1 + t ^ 4 * h2 + t ^ 4 * h3 +
      (t ^ 4 * n + m ^ 2 * ((r + s) * s) ^ 4) * g2
  have a2 : N = t + m * (s * t + r) := by linear_combination hN + r * s * g2
  rw [a1]
  linear_combination (s ^ 2 + r ^ 2 * t ^ 6 + m * t ^ 4 * (s + r * t ^ 3) + y ^ 2 * (i * t ^ 4 + (1 + t) ^ 4 * G ^ 2)) * a2 +
    (s ^ 3 * t + r ^ 3 * t ^ 6 + s * t ^ 5) * h4 + (s * t + r) * (i * t ^ 4 + (1 + t) ^ 4 * G ^ 2) * g1 +
    (s * t + r) * t ^ 4 * (s + r * t ^ 3) * g2
theorem submoduleCompletion.hEqPow {κ : Type} [Field κ] {G : submoduleCompletion κ} {t s r k i h g y y' u u' : κ} (ht : t ∉ G.C) (hk : k ∈ G.C)
    (mvPolynomialInProof : k ≠ 0) (hi : i ∈ G.C) (hh' : h ∈ G.C) (hs : G.H t 1 s) (hr : G.H t 1 r) (hg : G.H t 2 g) (hy : G.H t 3 y)
    (hy' : G.H t 3 y') (hu : G.H t 3 u) (hu' : G.H t 3 u') (mvPolynomialSubring : s ^ 2 + s = k * (1 + t) ^ 2)
    (erImpl : r ^ 2 + r * t = k * (1 + t) ^ 2)
    (e1 : i * t ^ 5 + (1 + t) ^ 4 * g ^ 2 * t + h * (s ^ 3 * t + r ^ 3 * t ^ 6 + s * t ^ 5) = t ^ 7 * y + y')
    (e2 : g ^ 4 * t = t ^ 7 * u + u') : ∃ c ∈ G.C, h = 0 ∧ g ^ 2 = c * t ^ 4 + (c + i) ∧ u = c ^ 2 * t ^ 2 := by
  have two := G.two
  obtain ⟨a, b, ha, hb, rfl, -, e3Impl⟩ := submoduleCompletion.l2Impl ht hg hu hu' e2
  rw [e3Impl] at e1
  obtain ⟨z, hz⟩ : ∃ z, z = i * t + a + t * b + t ^ 4 * a + t ^ 3 * y + h * (s * t + r ^ 3 * t ^ 2) := ⟨_, rfl⟩
  have existsIsUnitFactorial : G.H t 6 z := by rw [hz]; hh
  have h1 := (submoduleCompletion.equivEqZero (G := G) (t := t) (k := 7) (j := 0) (x := h * k * s + t * z)
    (y := y' + t * b + h * (s * t + k * t + k * t ^ 3 + k * s * t)) (submoduleCompletion.topInProof_8 3) (by hh) (by hh)
    (by c2 two, e1 + t ^ 4 * hz + h * t * (s + 1) * mvPolynomialSubring)).toC
  obtain ⟨c, hc⟩ : ∃ c, c = h * k * s + t * z := ⟨_, rfl⟩
  rw [← hc] at h1
  have h2 := (submoduleCompletion.equivEqZero (G := G) (t := t) (j := 0) (y := c + h * k * s) (submoduleCompletion.topInProof_8 1) existsIsUnitFactorial (by hh) (by c2 two, hc)).toC
  have hw := mul_mem hh' hk
  obtain ⟨-, b1Impl, b2Impl⟩ := submoduleCompletion.adjoinEqTop ht (add_mem (add_mem (pow_mem h1 2) (mul_mem hw h1)) (mul_mem (pow_mem hw 2) hk))
    (mul_mem hw h2) (add_mem (pow_mem h2 2) (mul_mem (pow_mem hw 2) hk))
    (by c2 two, (h * k) ^ 2 * mvPolynomialSubring + (c + h * k * s + t * z + h * k) * hc)
  obtain rfl : h = 0 := by
    have : h ^ 4 * k ^ 5 = 0 := by linear_combination (h * k) ^ 2 * b2Impl - h * k * z * b1Impl
    exact pow_eq_zero_iff four_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_right (pow_ne_zero 5 mvPolynomialInProof))
  obtain ⟨d, hd, e4, e5⟩ := submoduleCompletion.natDegreeNeEval ht ha hb hh' hi hh' (submoduleCompletion.expLeNorm (y := y + t * a) (y' := y' + t * b) ht (by hh) (by hh) (by hh)
    (by c2 two, e1))
  exact ⟨d, hd, rfl, by rw [e3Impl, e4, e5]; ring, by rw [e4]; ring⟩

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [ValuationTacticClass K t]
local notation "T" => sumIffAeval K t
theorem matrixInProof_2.aevalIdentity_8 {C : RealDepData K t} {m s r : subringInProof_32 K t} (N : matrixInProof_2 C m 1 s (r - s)) (grImpl : subgroupEquiv 1 r) : pairedWronskianRatio (r ^ 2 + r * T) < 1 := by
  by_contra signIdentity
  have valuationLtIsAlgebraic := N.ga; have cm := N.twoInProof; have := C.mvPolynomialInProof_10; have := C.existsIsUnitFactorial; have := C.gp; have := C.subgroupEquiv_12; have := C.subgroupEquiv_8
  have m0 := N.valueNeZero_2
  have hx : C.x = T + m * r := by linear_combination N.hx
  have hm : pairedWronskianRatio m < 1 := lt_of_pow_lt_pow_left₀ 4 zero_le_one (by
    rw [← primrecSuccNonneg_2, show m ^ 4 = 2 by linear_combination -N.two, C.n2Impl]; norm_num)
  have submatrixInProof : ∀ (R : KillingFormToSubmoduleCondition K t) v, R.ρ v C.x = R.T v := fun R v => by rw [hx, map_add, map_mul, R.z hm, zero_mul, add_zero]
  have algebraMapEqSingle : ∀ (R : KillingFormToSubmoduleCondition K t) v, R.ρ v C.z = 1 := fun R v => by
    rw [N.hz, map_add, map_mul, R.z hm, zero_mul, add_zero, map_one]
  have residueEqZero : ∀ (R : KillingFormToSubmoduleCondition K t) v, R.ρ v C.p = R.T v := fun R v => by
    have := R.z C.speed v
    rwa [map_sub, map_mul, submatrixInProof, algebraMapEqSingle, mul_one, sub_eq_zero] at this
  obtain ⟨W, hW⟩ := powIdentity_686 m s 1 N.two
  obtain ⟨W', hW'⟩ := powIdentity_686 m r T N.two
  rw [← N.hz, one_pow, one_pow, mul_one, mul_one] at hW
  rw [← hx] at hW'
  obtain ⟨n, hn, -⟩ := (cm.pow 2).mulIdentity_10 (g := (r ^ 2 + r * T) ^ 2 - (s ^ 2 + s) ^ 2 - m * (s + r * T ^ 3))
    (nonnegativeBound_2 two_ne_zero (by
      obtain ⟨B, _, ψ, g1, hψ⟩ := nonnegativeBound_8 ((m ^ 2) ^ 2)
      have a0 := congrArg ψ N.two
      have a1 := congrArg ψ (mul_left_cancel₀ (pow_ne_zero 8 m0) (hW.symm.trans
        ((show C.z ^ 8 - 1 = C.x ^ 8 - T ^ 8 by linear_combination -C.eq).trans hW')))
      refine hψ _ ?_
      generalize r ^ 2 + r * T = x at *
      generalize s ^ 2 + s = y at *
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 a0 a1 ⊢
      have two : (2 : B) = 0 := by linear_combination a0 + g1
      c2 two, a1 + (ψ W + ψ W') * g1))
  have hDLeG : ∀ (R : KillingFormToSubmoduleCondition K t) v, R.ρ v s ^ 2 + R.ρ v s = R.ρ v r ^ 2 + R.ρ v r * R.T v := fun R v => by
    have := congrArg (R.ρ v) hn
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [R.z hm] at this
    exact (R.G v).xEqY_15 (by linear_combination -this)
  have powMemAddSubmonoid : subgroupEquiv 3 (0 : subringInProof_32 K t) := (subgroupEquiv.distBound_5 addSubgroupLam.aevalIff).mono (by decide)
  obtain ⟨k, matrixInProof_23, hk⟩ : ∃ k, addSubgroupLam k ∧ pairedWronskianRatio (s ^ 2 + s - k ^ 2 * (1 + T) ^ 2) < 1 := by
    obtain ⟨u, u', isUnitDet_2, hLogMax, e2⟩ := C.logMax_2 (s := (s ^ 2 + s) ^ 4 * C.p) (cm.pow 8) powMemAddSubmonoid powMemAddSubmonoid
      ((congrArg pairedWronskianRatio (by rw [hW]; ring)).trans_lt ((cm.pow 8).valuationStrictBound_2 (pow_ne_zero 8 m0)
        ((nonnegativeBound m (m * (s ^ 2 + m ^ 2 * W) * C.p)).trans_lt hm)))
    obtain ⟨R, ⟨o, addBoundMinpolyIdentity, hs, hr, hu, hu'⟩, y, y', hy, hy', e1⟩ := N.affineHeightGt [(1, s), (1, r), (3, u), (3, u')]
      (s := (s * (1 + T) + 1 * (r - s) * (T + m * s)) ^ 4 * C.p) ⟨valuationLtIsAlgebraic, grImpl, isUnitDet_2, hLogMax⟩ addSubgroupLam.ackMembership
      (by rw [nonnegativeEqOne, one_pow, one_mul, pow_two]; exact (nonnegativeBound _ _).trans_lt hm) powMemAddSubmonoid powMemAddSubmonoid (by simp [evalEqZero_25, nonnegativeEqOne])
    replace hs : R.ValuationCondition 1 fun v => R.ρ v s := hs
    replace hu : R.ValuationCondition 3 fun v => R.ρ v u := hu
    have hValuationConditionIdentity_3 : R.ValuationCondition 1 fun v => R.T v := addBoundMinpolyIdentity
    choose c hc e3Impl e4 using fun v => submoduleCompletion.uEqPow (s := R.ρ v s) (s' := R.ρ v r) (u := R.ρ v u) (u' := R.ρ v u') (R.submoduleMembership_4 v)
      (hs.1 v) (hr.1 v) (hy.1 v) (hy'.1 v) (hu.1 v) (hu'.1 v) (hDLeG R v) (by
        have := e1 v
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
        rw [R.z hm, residueEqZero] at this
        linear_combination this) (by
        have := e2 R v
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
        rwa [residueEqZero] at this)
    obtain ⟨d, cd, hd⟩ := KillingFormToSubmoduleCondition.existsLtOrGeValuation (j := 3) (k := 8) (y := fun v => R.T v ^ 2) o addBoundMinpolyIdentity hc 1 1 (by valuationLtOne o)
      (fun v d b => submoduleCompletion.powEqOne_8 d b) (hu.congr fun v => (e3Impl v).symm) (KillingFormToSubmoduleCondition.ValuationCondition.congr (by valuationLtOne o) fun v => (e4 v).symm)
    obtain ⟨k, matrixInProof_23, rfl⟩ := cd.pNeNatDegree four_pos
    refine ⟨k, matrixInProof_23, (R.ker _).2 fun v => ?_⟩
    have := e4 v
    rw [hd v] at this
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
    exact sub_eq_zero.2 (KillingFormToSubmoduleCondition.valuationBound_3 (R.G v) 2 _ _ (by linear_combination this))
  have mvPolynomialSubring : ∀ (R : KillingFormToSubmoduleCondition K t) v, R.ρ v s ^ 2 + R.ρ v s = R.ρ v (k ^ 2) * (1 + R.T v) ^ 2 := fun R v => by
    have := R.z hk v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
    exact sub_eq_zero.1 this
  obtain ⟨R₀, -⟩ := C.red [] trivial
  have hk' : pairedWronskianRatio (r ^ 2 + r * T - k ^ 2 * (1 + T) ^ 2) < 1 := (R₀.ker _).2 fun v => by
    have := mvPolynomialSubring R₀ v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
    linear_combination this - hDLeG R₀ v
  have mulIdentity_16 : pairedWronskianRatio k = 1 := le_antisymm (succGt _) (le_of_not_gt fun b => signIdentity ((congrArg pairedWronskianRatio (by ring)).trans_lt
    (nonnegativeLtR hk' ((nonnegativeBound k (k * (1 + T) ^ 2)).trans_lt b))))
  obtain ⟨j, cjImpl, hj⟩ : ∃ j, addSubgroupLam j ∧ pairedWronskianRatio (C.p - j * C.x * C.z) ≤ pairedWronskianRatio (m ^ 2) := by
    have b0Impl : pairedWronskianRatio (m * k) = pairedWronskianRatio m := by rw [cm.primrecSuccNonneg_3, mulIdentity_16, mul_one]
    have b1Impl := (C.matrixInProof_104 (y := -(C.z * (T * C.x' - C.x * C.t'))) (y' := C.x * C.z') (by gg) (by gg)).trans
      ((congrArg pairedWronskianRatio (by rw [← C.eighthPowerDifference, hW]; ring)).trans_le
        (nonnegativeBound (m * m ^ 2) (m ^ 5 * ((s ^ 2 + s) ^ 4 + m ^ 2 * s ^ 2 + m ^ 4 * W) * C.p)))
    rw [nonnegativeIdentity, C.mvPolynomialIffMatrix fun R v => by rw [algebraMapEqSingle]; exact one_ne_zero,
      C.mvPolynomialIffMatrix fun R v => by rw [submatrixInProof]; exact submoduleCompletion.detLogNeZero (R.submoduleMembership_4 v), max_le_iff] at b1Impl
    have b2Impl : ∀ {x y : subringInProof_32 K t}, x = m ^ 2 * y → pairedWronskianRatio y < 1 → pairedWronskianRatio x < pairedWronskianRatio (m * k) ^ 2 := fun e h => by
      rw [b0Impl, ← primrecSuccNonneg_2, e]; exact (cm.pow 2).valuationStrictBound_2 (pow_ne_zero 2 m0) h
    obtain ⟨j, cjImpl, hj⟩ := C.nonnegativeBound_7 (cm.mul matrixInProof_23) cm addSubgroupLam.aevalIff addSubgroupLam.aevalIff (nonnegativeNeZero ((nonnegativePos m0).trans_eq b0Impl.symm)) b0Impl.ge (isOfFinOrderLeSpan _)
      (b2Impl (by rw [N.hz]; ring) hk) (b2Impl (by rw [hx]; ring) hk') (by simpa using b1Impl.1) (by simpa using b1Impl.2)
    rw [b0Impl, cm.primrecSuccNonneg_3, mul_div_cancel_left₀ _ (nonnegativePos m0).ne', add_zero, sub_zero] at hj
    exact ⟨j, cjImpl, hj⟩
  have sep : ∀ (n : ℕ) (R : KillingFormToSubmoduleCondition K t) w, ∀ x ∈ (R.G w).C, ∀ y ∈ (R.G w).C, x * R.T w ^ (n + 1) + y = 0 →
      x = 0 ∧ y = 0 := fun n R w x hx y hy e => by
    obtain ⟨b1Impl, b2Impl⟩ := submoduleCompletion.zero' (R.submoduleMembership_4 w) hy ((submoduleCompletion.H.comapIdentity hx).mul (submoduleCompletion.H.sumIffAeval.pow n)) (by c2 (R.G w).two, e)
    exact ⟨(mul_eq_zero.1 b2Impl).resolve_right (pow_ne_zero n (submoduleCompletion.detLogNeZero (R.submoduleMembership_4 w))), b1Impl⟩
  obtain ⟨k1Impl, k2Impl, c1, c3Impl, -, -, ho⟩ := C.nonnegativeStrictBound_3 (k := 2) (f := T ^ 2) (f' := 1) (g := s ^ 2 + s) (by gg) (by gg)
    (fun R w x hx y hy e => sep 1 R w x hx y hy (by rwa [map_pow, map_one, mul_one] at e)) (by gg)
  obtain ⟨g, hg⟩ : ∃ g, s ^ 2 + s - (k1Impl * T ^ 2 + k2Impl * 1) = g := ⟨_, rfl⟩
  have subgroupNormSq : subgroupEquiv 2 g := by rw [← hg]; gg
  obtain ⟨L1, -, e1⟩ := primrecSuccNonneg_4 (g ^ 2) (k1Impl ^ 2 + k2Impl ^ 2)
  obtain ⟨L, algebraMapInProof, eL⟩ := primrecSuccNonneg_4 L1 m
  rw [e1] at eL
  obtain ⟨y, subIffAsIdeal, rfl⟩ := algebraMapInProof.pNeNatDegree two_pos
  have b3Impl := (le_max_right _ _).trans eL.ge
  have p0 := (nonnegativePos m0).trans_le b3Impl
  have y0Impl := nonnegativeNeZero p0
  have m1 : pairedWronskianRatio (m ^ 2) < pairedWronskianRatio (y ^ 2) := ((congrArg pairedWronskianRatio (pow_two m)).trans_lt (cm.valuationStrictBound_2 m0 hm)).trans_le b3Impl
  obtain ⟨G, rfl, -, hMulIdentityNonnegativeBound⟩ := subIffAsIdeal.mulIdentity_10 (nonnegativeBound_2 two_ne_zero (((le_max_left _ _).trans (le_max_left _ _)).trans eL.ge))
  replace subgroupNormSq := hMulIdentityNonnegativeBound 2 subgroupNormSq
  obtain ⟨i, hi, ci, -⟩ := algebraMapInProof.mulIdentity_10 (((le_max_right _ _).trans (le_max_left _ _)).trans eL.ge)
  obtain ⟨h, hh', ch, -⟩ := algebraMapInProof.mulIdentity_10 b3Impl
  replace ci := ci (by cn)
  replace ch := ch cm
  have hg' : s ^ 2 + s = k1Impl * T ^ 2 + k2Impl + y * G := by linear_combination hg
  obtain ⟨u, u', isUnitDet_2, hLogMax, e2⟩ := C.logMax_2 (π := m ^ 8 * (y ^ 2) ^ 2) (s := G ^ 4 * C.p) (y := m ^ 8 * (k1Impl ^ 4 * T * C.p))
    (y' := m ^ 8 * (k2Impl ^ 4 * C.p + m ^ 2 * s ^ 2 * T)) (by cn) (by gg) (by gg)
    ((congrArg pairedWronskianRatio (by rw [hW]; ring)).trans_lt (N.up 8 (f := ((s ^ 2 + s) ^ 4 + m ^ 2 * s ^ 2 + m ^ 4 * W) * C.p -
      (y ^ 2) ^ 2 * (G ^ 4 * C.p) - T ^ 7 * (k1Impl ^ 4 * T * C.p) - (k2Impl ^ 4 * C.p + m ^ 2 * s ^ 2 * T)) (by
      obtain ⟨B, _, ψ, hψ⟩ := tailGt (K := K) (t := t) (nonnegativePos (pow_ne_zero 2 y0Impl))
      have g1 := (hψ _).2 (nonnegativeStrictBound m1 m1.le)
      have g2 := (hψ _).2 (nonnegativeStrictBound ((cm.valuationStrictBound_2 (g := C.p - T) m0 ((R₀.ker _).2 fun v => by
        rw [map_sub, residueEqZero, sub_self])).trans_le b3Impl) b3Impl)
      have a0 := congrArg ψ N.two
      rw [← hψ, hg']
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 a0 ⊢
      have two : (2 : B) = 0 := by linear_combination a0 + g1
      c2 two, ψ W * ψ C.p * g1 + ψ s ^ 2 * g2)))
  obtain ⟨R, ⟨o, addBoundMinpolyIdentity, hs, hr, hG, hu, hu'⟩, z, z', hz, hz', e1⟩ := N.affineHeightGt [(1, s), (1, r), (2, G), (3, u), (3, u')]
    (s := j * (i * T ^ 5 + (1 + T) ^ 4 * G ^ 2 * T + h * (s ^ 3 * T + r ^ 3 * T ^ 6 + s * T ^ 5)))
    (y₀ := j * (r ^ 2 + k1Impl ^ 2 * T * (C.x * C.z) + m * (r ^ 2 * s + r * T)))
    (y₁ := j * (s ^ 2 * T + k2Impl ^ 2 * (C.x * C.z) + m * s ^ 2 * r)) ⟨valuationLtIsAlgebraic, grImpl, subgroupNormSq, isUnitDet_2, hLogMax⟩ algebraMapInProof
    (by rwa [one_pow, one_mul]) (by gg) (by gg) (by
      obtain ⟨B, _, ψ, hψ⟩ := tailGt (K := K) (t := t) p0
      have g1 := (hψ _).2 (algebraMapInProof.valuationStrictBound_2 y0Impl hm)
      have g2 := (hψ _).2 m1
      have continuousLinearMapInProof := (hψ _).2 (hj.trans_lt m1)
      have a0 := congrArg ψ N.two
      have a1 := congrArg ψ hg'
      have a2 := congrArg ψ hn
      have a3 := congrArg ψ hi
      have a4Impl := congrArg ψ hh'
      have ackBound_2 := congrArg ψ (congrArg₂ (· * ·) hx N.hz)
      rw [← hψ]
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 continuousLinearMapInProof a0 a1 a2 a3 a4Impl ackBound_2 ⊢
      have two : (2 : B) = 0 := by linear_combination a0 + ψ m ^ 2 * g2
      have := powIdentity_664 two a1 a2 a3 a4Impl ackBound_2 g1 g2
      generalize (ψ s * (1 + ψ T) + 1 * (ψ r - ψ s) * (ψ T + ψ m * ψ s)) ^ 4 = q at this ⊢
      linear_combination ψ j * this + q * continuousLinearMapInProof)
  replace hG : R.ValuationCondition 2 fun v => R.ρ v G := hG
  replace hu : R.ValuationCondition 3 fun v => R.ρ v u := hu
  have hValuationConditionIdentity_3 : R.ValuationCondition 1 fun v => R.T v := addBoundMinpolyIdentity
  choose d hd e3Impl e4 e5 using fun v => submoduleCompletion.hEqPow (s := R.ρ v s) (r := R.ρ v r) (g := R.ρ v G) (u := R.ρ v u)
    (u' := R.ρ v u') (R.submoduleMembership_4 v) (KillingFormToSubmoduleCondition.comapIdentity (matrixInProof_23.pow 2) v) (R.nz (matrixInProof_23.pow 2) (by rw [primrecSuccNonneg_2, mulIdentity_16, one_pow]) v) (KillingFormToSubmoduleCondition.comapIdentity ci v)
    (KillingFormToSubmoduleCondition.comapIdentity ch v) (hs.1 v) (hr.1 v) (hG.1 v) (hz.1 v) (hz'.1 v) (hu.1 v) (hu'.1 v) (mvPolynomialSubring R v)
    ((hDLeG R v).symm.trans (mvPolynomialSubring R v)) (by
      have a1 := R.z ((hj.trans_lt m1).trans_le (succGt _)) v
      have a2 := e1 v
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2
      rw [residueEqZero, submatrixInProof, algebraMapEqSingle] at a1
      rwa [mul_right_cancel₀ (submoduleCompletion.detLogNeZero (R.submoduleMembership_4 v)) (show R.ρ v j * R.T v = 1 * R.T v by linear_combination -a1),
        one_mul] at a2) (by
      have := e2 R v
      rwa [map_mul, map_pow, residueEqZero] at this)
  obtain ⟨d', cd, hd'⟩ := KillingFormToSubmoduleCondition.existsLtOrGeValuation (j := 3) (k := 4) (y := fun v => R.T v ^ 2) o addBoundMinpolyIdentity hd 1 0 (by valuationLtOne o)
    (fun v d b => submoduleCompletion.powEqOne_8 d b) (hu.congr fun v => (e5 v).symm)
    (KillingFormToSubmoduleCondition.ValuationCondition.congr (y := fun v => R.ρ v G ^ 2 + R.ρ v i) (by valuationLtOne o) fun v => by c2 (R.G v).two, e4 v)
  obtain ⟨d1, ofNatCond, f1⟩ := cd.pNeNatDegree two_pos
  obtain ⟨d2, ofNatCond_2, f2⟩ := (cd.add ci).pNeNatDegree two_pos
  have realInProof_41 := ho y G d1 d2 subIffAsIdeal (left_ne_zero_of_mul (pow_two y ▸ y0Impl)) hg ofNatCond ofNatCond_2 ((R.ker _).2 fun v => by
    have a1 := congrArg (R.ρ v) f1
    have a2 := congrArg (R.ρ v) f2
    have a4Impl := e4 v
    rw [hd' v] at a4Impl
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2 a4Impl ⊢
    exact sub_eq_zero.2 ((R.G v).xEqY_15 (by c2 (R.G v).two, a4Impl + R.T v ^ 4 * a1 + a2)))
  have a4Impl := e4 R.root
  rw [R.z realInProof_41, zero_pow two_ne_zero] at a4Impl
  obtain ⟨z1Impl, z2Impl⟩ := sep 3 R _ _ (hd _) _ (add_mem (hd _) (KillingFormToSubmoduleCondition.comapIdentity ci _)) a4Impl.symm
  rw [z1Impl, zero_add] at z2Impl
  refine (max_lt (max_lt ?_ ?_) ?_).ne eL.symm
  · rw [mul_pow]; exact algebraMapInProof.valuationStrictBound_2 y0Impl ((congrArg pairedWronskianRatio (pow_two G)).trans_lt ((nonnegativeBound _ _).trans_lt realInProof_41))
  · rw [hi]; exact algebraMapInProof.valuationStrictBound_2 y0Impl (R.hOneStrictBound _ ci _ z2Impl)
  · exact (congrArg pairedWronskianRatio hh').trans_lt (algebraMapInProof.valuationStrictBound_2 y0Impl (R.hOneStrictBound _ ch _ (e3Impl R.root)))

end Arithmetic.TwoAdicEighthPowers
