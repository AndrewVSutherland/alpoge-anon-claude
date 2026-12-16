import P.DiophantineApplications.TwoAdicOcticApproximation.ForallSpeed

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

def EEImpl {B : Type} [CommRing B] (al Q w u : B) : B :=
  Q ^ 4 + 4 * al * w * Q ^ 3 + (6 * al ^ 2 * w ^ 2 - 4 * u ^ 2) * Q ^ 2 + (4 * al ^ 3 * w ^ 3 - 8 * al * w * u ^ 2) * Q

theorem powIdentity_847 {B : Type} [CommRing B] (x t z z1Impl z2Impl al : B) (eq : x ^ 8 + 1 = t ^ 8 + z ^ 8) (h1 : z1Impl ^ 8 = -1)
    (h2 : z2Impl ^ 8 = -1) (ha : al ^ 4 = 2) :
    EEImpl al (x ^ 2 + (z1Impl * t) ^ 2 - al * (z * z2Impl)) (z * z2Impl) (x * (z1Impl * t)) =
      EEImpl al (z ^ 2 + z2Impl ^ 2 - al * (x * (z1Impl * t))) (x * (z1Impl * t)) (z * z2Impl) := by
  unfold EEImpl
  linear_combination eq + t ^ 8 * h1 - h2 - ((z * z2Impl) ^ 4 - (x * (z1Impl * t)) ^ 4) * ha

theorem boxCondition_11 {F : Type} [Field F] (a : Fin 4 → F) (h3 : a 3 = 1) (z1Impl z2Impl al : F) (h1 : z1Impl ^ 8 = -1)
    (h2 : z2Impl ^ 8 = -1) (ha : al ^ 4 = 2) (q1Impl : a 0 ^ 2 + (z1Impl * a 1) ^ 2 - al * (a 2 * z2Impl) = 0)
    (q2Impl : a 2 ^ 2 + z2Impl ^ 2 - al * (a 0 * (z1Impl * a 1)) = 0) : BoxCondition_2 (algebraMapIff a) := by
  refine ⟨1, al, a 0, z1Impl * a 1, a 2, z2Impl, ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [algebraMapIff]
  · simp [algebraMapIff, mul_pow, h1]
  · simp [algebraMapIff]
  · simp [algebraMapIff, h2, h3]
  · linear_combination q1Impl
  · linear_combination q2Impl

section
variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [ValuationTacticClass K t]
local notation "A" => subringInProof_32 K t
local notation "T" => sumIffAeval K t

theorem nonnegativeEqOne_2 {z : A} (hz : z ^ 8 = -1) : pairedWronskianRatio z = 1 := by
  have := congrArg pairedWronskianRatio hz
  rw [primrecSuccNonneg_2, nonnegativeIdentity, nonnegativeEqOne] at this
  exact (pow_eq_one_iff_of_nonneg (isOfFinOrderLeSpan z) (by norm_num)).1 this

theorem nonnegativeIdentity_20 (C : RealDepData K t) {al : A} (ha : al ^ 4 = 2) : pairedWronskianRatio al ^ 4 = 1 / 2 ∧ 0 < pairedWronskianRatio al ∧ 1 / 2 < pairedWronskianRatio al ^ 2 := by
  have s4Impl : pairedWronskianRatio al ^ 4 = 1 / 2 := by rw [← primrecSuccNonneg_2, ha, C.n2Impl]
  have s0 : 0 < pairedWronskianRatio al := by
    rcases (isOfFinOrderLeSpan al).lt_or_eq with h | h
    · exact h
    · rw [← h] at s4Impl; norm_num at s4Impl
  have s1 := succGt al
  refine ⟨s4Impl, s0, ?_⟩
  by_contra h
  push_neg at h
  nlinarith [sq_nonneg (pairedWronskianRatio al), mul_nonneg (sq_nonneg (pairedWronskianRatio al)) (sub_nonneg.2 h)]

theorem mapSubMapOneEq (C : RealDepData K t) (hx : pairedWronskianRatio (C.x - T) < 1) (hz : pairedWronskianRatio (C.z - 1) < 1) (R : KillingFormToSubmoduleCondition K t) (v : R.V) :
    R.ρ v C.x = R.T v ∧ R.ρ v C.z = 1 := by
  have a := R.z hx v
  have b := R.z hz v
  rw [map_sub] at a
  rw [map_sub, map_one] at b
  exact ⟨sub_eq_zero.1 a, sub_eq_zero.1 b⟩

theorem generalType_3 (C : RealDepData K t) {z1Impl z2Impl al IsNoetherianRingIsAlgebraicCondition valuationSubringInProof_4 : A} (c1 : addSubgroupLam z1Impl) (c2 : addSubgroupLam z2Impl) (caImpl : addSubgroupLam al)
    (h1 : z1Impl ^ 8 = -1) (h2 : z2Impl ^ 8 = -1) (ha : al ^ 4 = 2) (hx : pairedWronskianRatio (C.x - T) < 1) (hz : pairedWronskianRatio (C.z - 1) < 1)
    (e1 : IsNoetherianRingIsAlgebraicCondition = C.x ^ 2 + (z1Impl * T) ^ 2 - al * (C.z * z2Impl)) (e2 : valuationSubringInProof_4 = C.z ^ 2 + z2Impl ^ 2 - al * (C.x * (z1Impl * T)))
    (b1Impl : pairedWronskianRatio IsNoetherianRingIsAlgebraicCondition < pairedWronskianRatio (2 * al)) (b2Impl : pairedWronskianRatio valuationSubringInProof_4 < pairedWronskianRatio (2 * al)) : IsNoetherianRingIsAlgebraicCondition = 0 ∧ valuationSubringInProof_4 = 0 := by
  have mvPolynomialInProof_10 := C.mvPolynomialInProof_10
  have existsIsUnitFactorial := C.existsIsUnitFactorial
  have g1 : subgroupEquiv 2 IsNoetherianRingIsAlgebraicCondition := by rw [e1]; gg
  have g2 : subgroupEquiv 2 valuationSubringInProof_4 := by rw [e2]; gg
  have e := powIdentity_847 C.x T C.z z1Impl z2Impl al C.eq h1 h2 ha
  rw [← e1, ← e2] at e
  obtain ⟨s4Impl, s0, hs2Impl⟩ := nonnegativeIdentity_20 C ha
  have coreInProof_15 : pairedWronskianRatio (2 * al) = pairedWronskianRatio al / 2 := by rw [(addSubgroupLam.contDiffAtEqFderiv_2 2).primrecSuccNonneg_3, C.n2Impl]; ring
  by_contra hNeInProof
  obtain ⟨π, twoInProof_3, hπ⟩ := primrecSuccNonneg_4 IsNoetherianRingIsAlgebraicCondition valuationSubringInProof_4
  have hp : 0 < pairedWronskianRatio π := by
    rw [hπ]
    by_cases q1Impl : IsNoetherianRingIsAlgebraicCondition = 0
    · exact (nonnegativePos fun q2Impl => hNeInProof ⟨q1Impl, q2Impl⟩).trans_le (le_max_right _ _)
    · exact (nonnegativePos q1Impl).trans_le (le_max_left _ _)
  have hAlgebraMapNeZero_2 : π ≠ 0 := nonnegativeNeZero hp
  have hm : pairedWronskianRatio π < pairedWronskianRatio al / 2 := by rw [hπ, ← coreInProof_15]; exact max_lt b1Impl b2Impl
  obtain ⟨q1Impl, valuationEqOne_5, -, hTwoMulIdentity⟩ := twoInProof_3.mulIdentity_10 ((le_max_left _ _).trans_eq hπ.symm : pairedWronskianRatio IsNoetherianRingIsAlgebraicCondition ≤ pairedWronskianRatio π)
  obtain ⟨q2Impl, toFunInvFun_2, -, hGt_30⟩ := twoInProof_3.mulIdentity_10 ((le_max_right _ _).trans_eq hπ.symm : pairedWronskianRatio valuationSubringInProof_4 ≤ pairedWronskianRatio π)
  have key : (2 ^ 2 * al ^ 3 * π) * ((C.z * z2Impl) ^ 3 * q1Impl - (C.x * (z1Impl * T)) ^ 3 * q2Impl) =
      -((2 ^ 3 * al * π) * ((C.x * (z1Impl * T)) * (C.z * z2Impl) ^ 2 * q2Impl - (C.z * z2Impl) * (C.x * (z1Impl * T)) ^ 2 * q1Impl) +
        (2 * al ^ 2 * π ^ 2) * (3 * ((C.z * z2Impl) ^ 2 * q1Impl ^ 2 - (C.x * (z1Impl * T)) ^ 2 * q2Impl ^ 2)) +
        (2 ^ 2 * π ^ 2) * ((C.z * z2Impl) ^ 2 * q2Impl ^ 2 - (C.x * (z1Impl * T)) ^ 2 * q1Impl ^ 2) +
        (2 ^ 2 * al * π ^ 3) * ((C.z * z2Impl) * q1Impl ^ 3 - (C.x * (z1Impl * T)) * q2Impl ^ 3) +
        π ^ 4 * (q1Impl ^ 4 - q2Impl ^ 4)) := by
    rw [valuationEqOne_5, toFunInvFun_2] at e
    unfold EEImpl at e
    linear_combination e
  have hc4Impl : addSubgroupLam (2 ^ 2 * al ^ 3 * π) := (((addSubgroupLam.contDiffAtEqFderiv_2 2).pow 2).mul (caImpl.pow 3)).mul twoInProof_3
  have ofNatCond : pairedWronskianRatio (2 ^ 2 * al ^ 3 * π) = pairedWronskianRatio al ^ 3 * pairedWronskianRatio π / 4 := by
    rw [(((addSubgroupLam.contDiffAtEqFderiv_2 2).pow 2).mul (caImpl.pow 3)).primrecSuccNonneg_3, ((addSubgroupLam.contDiffAtEqFderiv_2 2).pow 2).primrecSuccNonneg_3, primrecSuccNonneg_2, primrecSuccNonneg_2, C.n2Impl]; ring
  have t1 : ∀ g, pairedWronskianRatio ((2 ^ 3 * al * π) * g) < pairedWronskianRatio al ^ 3 * pairedWronskianRatio π / 4 := fun g => by
    refine (nonnegativeBound _ _).trans_lt ?_
    rw [(((addSubgroupLam.contDiffAtEqFderiv_2 2).pow 3).mul caImpl).primrecSuccNonneg_3, ((addSubgroupLam.contDiffAtEqFderiv_2 2).pow 3).primrecSuccNonneg_3, primrecSuccNonneg_2, C.n2Impl]
    nlinarith [mul_pos (mul_pos s0 hp) (sub_pos.2 hs2Impl)]
  have t2 : ∀ g, pairedWronskianRatio ((2 * al ^ 2 * π ^ 2) * g) < pairedWronskianRatio al ^ 3 * pairedWronskianRatio π / 4 := fun g => by
    refine (nonnegativeBound _ _).trans_lt ?_
    rw [((addSubgroupLam.contDiffAtEqFderiv_2 2).mul (caImpl.pow 2)).primrecSuccNonneg_3, (addSubgroupLam.contDiffAtEqFderiv_2 2).primrecSuccNonneg_3, primrecSuccNonneg_2, primrecSuccNonneg_2, C.n2Impl]
    nlinarith [mul_pos (mul_pos (pow_pos s0 2) hp) (by linarith : (0 : ℝ) < pairedWronskianRatio al - 2 * pairedWronskianRatio π)]
  have t3Impl : ∀ g, pairedWronskianRatio ((2 ^ 2 * π ^ 2) * g) < pairedWronskianRatio al ^ 3 * pairedWronskianRatio π / 4 := fun g => by
    refine (nonnegativeBound _ _).trans_lt ?_
    rw [((addSubgroupLam.contDiffAtEqFderiv_2 2).pow 2).primrecSuccNonneg_3, primrecSuccNonneg_2, primrecSuccNonneg_2, C.n2Impl]
    have : pairedWronskianRatio π < pairedWronskianRatio al ^ 3 := by nlinarith [mul_pos s0 (sub_pos.2 hs2Impl)]
    nlinarith [mul_pos hp (sub_pos.2 this)]
  have univPiFinset : ∀ g, pairedWronskianRatio ((2 ^ 2 * al * π ^ 3) * g) < pairedWronskianRatio al ^ 3 * pairedWronskianRatio π / 4 := fun g => by
    refine (nonnegativeBound _ _).trans_lt ?_
    rw [(((addSubgroupLam.contDiffAtEqFderiv_2 2).pow 2).mul caImpl).primrecSuccNonneg_3, ((addSubgroupLam.contDiffAtEqFderiv_2 2).pow 2).primrecSuccNonneg_3, primrecSuccNonneg_2, primrecSuccNonneg_2, C.n2Impl]
    nlinarith [mul_pos (mul_pos s0 hp) (mul_pos (by linarith : (0 : ℝ) < pairedWronskianRatio al - pairedWronskianRatio π)
      (by linarith : (0 : ℝ) < pairedWronskianRatio al + pairedWronskianRatio π))]
  have ltOfLeOfNeSubAddCancel : ∀ g, pairedWronskianRatio (π ^ 4 * g) < pairedWronskianRatio al ^ 3 * pairedWronskianRatio π / 4 := fun g => by
    refine (nonnegativeBound _ _).trans_lt ?_
    rw [primrecSuccNonneg_2]
    have hd : (0 : ℝ) < pairedWronskianRatio al / 2 - pairedWronskianRatio π := by linarith
    nlinarith [pow_pos hp 4, mul_pos (pow_pos hp 3) hd, mul_pos (pow_pos hp 2) (pow_pos hd 2), mul_pos hp (pow_pos hd 3)]
  have hw : pairedWronskianRatio ((C.z * z2Impl) ^ 3 * q1Impl - (C.x * (z1Impl * T)) ^ 3 * q2Impl) < 1 := by
    refine hc4Impl.nonnegativeLtOne ?_
    rw [key, nonnegativeIdentity, ofNatCond]
    exact nonnegativeLtR (nonnegativeLtR (nonnegativeLtR (nonnegativeLtR (t1 _) (t2 _)) (t3Impl _)) (univPiFinset _)) (ltOfLeOfNeSubAddCancel _)
  obtain ⟨R, -, -, r1, r2⟩ := C.red [(2, q1Impl), (2, q2Impl)] ⟨hTwoMulIdentity 2 g1, hGt_30 2 g2⟩
  have isAlgebraicIff : ∀ v, R.ρ v q1Impl = 0 ∧ R.ρ v q2Impl = 0 := fun v => by
    have e0 := R.z hw v
    obtain ⟨ex, ez⟩ := mapSubMapOneEq C hx hz R v
    simp only [map_sub, map_mul, map_pow, ex, ez, one_mul] at e0
    have n1 : R.ρ v z1Impl ≠ 0 := R.nz c1 (nonnegativeEqOne_2 h1) v
    have n2Impl : R.ρ v z2Impl ≠ 0 := R.nz c2 (nonnegativeEqOne_2 h2) v
    have mvPolynomialInProof := submoduleCompletion.aevalIff (y := R.ρ v z2Impl ^ 3 * R.ρ v q1Impl) (x := R.ρ v z1Impl ^ 3 * R.ρ v q2Impl) (R.submoduleMembership_4 v) (submoduleCompletion.topInProof_8 6)
      ((submoduleCompletion.H.comapIdentity (pow_mem (KillingFormToSubmoduleCondition.comapIdentity (R := R) c1 v) 3)).mul (r2.1 v))
      ((submoduleCompletion.H.comapIdentity (pow_mem (KillingFormToSubmoduleCondition.comapIdentity (R := R) c2 v) 3)).mul (r1.1 v)) (by linear_combination e0) (by norm_num)
    have k2Impl : R.ρ v q2Impl = 0 := (mul_eq_zero.1 mvPolynomialInProof).resolve_left (pow_ne_zero 3 n1)
    rw [k2Impl, mul_zero, sub_zero] at e0
    exact ⟨(mul_eq_zero.1 e0).resolve_left (pow_ne_zero 3 n2Impl), k2Impl⟩
  have l1 : pairedWronskianRatio IsNoetherianRingIsAlgebraicCondition < pairedWronskianRatio π := by rw [valuationEqOne_5]; exact twoInProof_3.valuationStrictBound_2 hAlgebraMapNeZero_2 ((R.ker q1Impl).2 fun v => (isAlgebraicIff v).1)
  have l2Impl : pairedWronskianRatio valuationSubringInProof_4 < pairedWronskianRatio π := by rw [toFunInvFun_2]; exact twoInProof_3.valuationStrictBound_2 hAlgebraMapNeZero_2 ((R.ker q2Impl).2 fun v => (isAlgebraicIff v).2)
  have := max_lt l1 l2Impl
  rw [← hπ] at this
  exact lt_irrefl _ this

theorem nonnegativeIdentity_10 (C : RealDepData K t) {z1Impl z2Impl : A} (c1 : addSubgroupLam z1Impl) (c2 : addSubgroupLam z2Impl) (h1 : z1Impl ^ 8 = -1) (h2 : z2Impl ^ 8 = -1)
    (hx : pairedWronskianRatio (C.x - T) < 1) (hz : pairedWronskianRatio (C.z - 1) < 1) :
    pairedWronskianRatio (C.z * z2Impl) = 1 ∧ pairedWronskianRatio (C.x * (z1Impl * T)) = 1 := by
  constructor
  · have := C.mvPolynomialIffMatrix (u := C.z * z2Impl) (g := 1) fun R v => by
      rw [map_mul, (mapSubMapOneEq C hx hz R v).2, one_mul]; exact R.nz c2 (nonnegativeEqOne_2 h2) v
    simpa [nonnegativeEqOne] using this
  · have := C.mvPolynomialIffMatrix (u := C.x * (z1Impl * T)) (g := 1) fun R v => by
      rw [map_mul, map_mul, (mapSubMapOneEq C hx hz R v).1]
      exact mul_ne_zero (submoduleCompletion.detLogNeZero (R.submoduleMembership_4 v)) (mul_ne_zero (R.nz c1 (nonnegativeEqOne_2 h1) v) (submoduleCompletion.detLogNeZero (R.submoduleMembership_4 v)))
    simpa [nonnegativeEqOne] using this

theorem qEqNonnegative {π Q e w : A} (twoInProof_3 : addSubgroupLam π) (ce : addSubgroupLam e) (hw : pairedWronskianRatio w = 1) (hQ : pairedWronskianRatio Q ≤ pairedWronskianRatio π)
    (h : pairedWronskianRatio (Q - e * w) < pairedWronskianRatio π) : ∃ q f, Q = π * q ∧ e = π * f ∧ addSubgroupLam f ∧ pairedWronskianRatio (q - f * w) < 1 := by
  have he : pairedWronskianRatio e ≤ pairedWronskianRatio π := by
    have : pairedWronskianRatio (e * w) ≤ pairedWronskianRatio π := by
      have := nonnegativeLeR hQ h.le
      rwa [sub_sub_cancel] at this
    rwa [ce.primrecSuccNonneg_3, hw, mul_one] at this
  obtain ⟨f, rfl, cf, -⟩ := twoInProof_3.mulIdentity_10 he
  obtain ⟨q, rfl, -, -⟩ := twoInProof_3.mulIdentity_10 hQ
  refine ⟨q, f, rfl, rfl, cf ce, twoInProof_3.nonnegativeLtOne ?_⟩
  rw [show π * (q - f * w) = π * q - π * f * w by ring]
  exact h

theorem powStrictBound_97 {s m : ℝ} (s0 : 0 < s) (hs2Impl : 1 / 2 < s ^ 2) (s4Impl : s ^ 4 = 1 / 2) (hp : s / 2 < m)
    (hsmImpl : 2 * s * m < 1) (m1 : m ≤ 1) :
    (1 / 2) ^ 2 * s ^ 3 * m < s ^ 2 * m ^ 2 / 2 ∧ (1 / 2) ^ 3 * s * m < s ^ 2 * m ^ 2 / 2 ∧
      (1 / 2) ^ 2 * m ^ 2 < s ^ 2 * m ^ 2 / 2 ∧ (1 / 2) ^ 2 * s * m ^ 3 < s ^ 2 * m ^ 2 / 2 ∧
      m ^ 4 < s ^ 2 * m ^ 2 / 2 := by
  have hp0 : 0 < m := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_pos (mul_pos (pow_pos s0 2) hp0) (by linarith : (0 : ℝ) < 2 * m - s)]
  · have : 0 < 4 * s * m - 1 := by nlinarith [mul_pos s0 (by linarith : (0 : ℝ) < m - s / 2)]
    nlinarith [mul_pos (mul_pos s0 hp0) this]
  · nlinarith [mul_pos (pow_pos hp0 2) (sub_pos.2 hs2Impl)]
  · have s1 : s ≤ 1 := by nlinarith
    have : 0 < 2 * s - m := by nlinarith
    nlinarith [mul_pos (mul_pos s0 (pow_pos hp0 2)) this]
  · have hMulLtN : 2 * m ^ 2 < s ^ 2 := by
      nlinarith [mul_pos (pow_pos s0 2) (pow_pos hp0 2), mul_pos (mul_pos s0 hp0) (by linarith : (0 : ℝ) < 1 - 2 * s * m)]
    nlinarith [mul_pos (pow_pos hp0 2) (by linarith : (0 : ℝ) < s ^ 2 - 2 * m ^ 2)]

theorem htdefLeTrans (C : RealDepData K t) {z1Impl z2Impl al e1 e2 : A} (c1 : addSubgroupLam z1Impl) (c2 : addSubgroupLam z2Impl) (caImpl : addSubgroupLam al) (k1InProof : addSubgroupLam e1)
    (k1InProof_2 : addSubgroupLam e2) (h1 : z1Impl ^ 8 = -1) (h2 : z2Impl ^ 8 = -1) (ha : al ^ 4 = 2) (hx : pairedWronskianRatio (C.x - T) < 1)
    (hz : pairedWronskianRatio (C.z - 1) < 1) (b1Impl : pairedWronskianRatio (al * e1) < pairedWronskianRatio (2 : A)) (b2Impl : pairedWronskianRatio (al * e2) < pairedWronskianRatio (2 : A))
    (r1 : pairedWronskianRatio (C.x ^ 2 + (z1Impl * T) ^ 2 - al * (C.z * z2Impl) - e1 * (C.z * z2Impl)) < pairedWronskianRatio (2 * al))
    (r2 : pairedWronskianRatio (C.z ^ 2 + z2Impl ^ 2 - al * (C.x * (z1Impl * T)) - e2 * (C.x * (z1Impl * T))) < pairedWronskianRatio (2 * al)) :
    ∃ w1Impl w2Impl : A, addSubgroupLam w1Impl ∧ addSubgroupLam w2Impl ∧ w1Impl ^ 8 = -1 ∧ w2Impl ^ 8 = -1 ∧ C.x ^ 2 + (w1Impl * T) ^ 2 - al * (C.z * w2Impl) = 0 ∧
      C.z ^ 2 + w2Impl ^ 2 - al * (C.x * (w1Impl * T)) = 0 := by
  have mvPolynomialInProof_10 := C.mvPolynomialInProof_10
  have existsIsUnitFactorial := C.existsIsUnitFactorial
  obtain ⟨s4Impl, s0, hs2Impl⟩ := nonnegativeIdentity_20 C ha
  have coreInProof_15 : pairedWronskianRatio (2 * al) = pairedWronskianRatio al / 2 := by rw [(addSubgroupLam.contDiffAtEqFderiv_2 2).primrecSuccNonneg_3, C.n2Impl]; ring
  have hMulIdentity_243 : addSubgroupLam (2 * al) := (addSubgroupLam.contDiffAtEqFderiv_2 2).mul caImpl
  have s1 : pairedWronskianRatio al < 1 := by nlinarith [succGt al]
  obtain ⟨nW, instIsUltrametricDistMatrix⟩ := nonnegativeIdentity_10 C c1 c2 h1 h2 hx hz
  set IsNoetherianRingIsAlgebraicCondition := C.x ^ 2 + (z1Impl * T) ^ 2 - al * (C.z * z2Impl) with k1InProof_4
  set valuationSubringInProof_4 := C.z ^ 2 + z2Impl ^ 2 - al * (C.x * (z1Impl * T)) with valuationSubringInProof_141
  have g1 : subgroupEquiv 2 IsNoetherianRingIsAlgebraicCondition := by rw [k1InProof_4]; gg
  have g2 : subgroupEquiv 2 valuationSubringInProof_4 := by rw [valuationSubringInProof_141]; gg
  have e := powIdentity_847 C.x T C.z z1Impl z2Impl al C.eq h1 h2 ha
  rw [← k1InProof_4, ← valuationSubringInProof_141] at e
  have hPowBoundIdentity_8 : pairedWronskianRatio e1 < 1 / (2 * pairedWronskianRatio al) := by
    rw [caImpl.primrecSuccNonneg_3, C.n2Impl] at b1Impl; rw [lt_div_iff₀ (by positivity)]; linarith
  have hAddBoundIdentity_5 : pairedWronskianRatio e2 < 1 / (2 * pairedWronskianRatio al) := by
    rw [caImpl.primrecSuccNonneg_3, C.n2Impl] at b2Impl; rw [lt_div_iff₀ (by positivity)]; linarith
  have hq1Impl : pairedWronskianRatio IsNoetherianRingIsAlgebraicCondition < 1 / (2 * pairedWronskianRatio al) := by
    have : pairedWronskianRatio (e1 * (C.z * z2Impl)) < 1 / (2 * pairedWronskianRatio al) := by rw [k1InProof.primrecSuccNonneg_3, nW, mul_one]; exact hPowBoundIdentity_8
    have hh := nonnegativeLtR (r1.trans_le (by rw [coreInProof_15]; rw [le_div_iff₀ (by positivity)]; nlinarith)) this
    rwa [sub_add_cancel] at hh
  have hq2Impl : pairedWronskianRatio valuationSubringInProof_4 < 1 / (2 * pairedWronskianRatio al) := by
    have : pairedWronskianRatio (e2 * (C.x * (z1Impl * T))) < 1 / (2 * pairedWronskianRatio al) := by rw [k1InProof_2.primrecSuccNonneg_3, instIsUltrametricDistMatrix, mul_one]; exact hAddBoundIdentity_5
    have hh := nonnegativeLtR (r2.trans_le (by rw [coreInProof_15]; rw [le_div_iff₀ (by positivity)]; nlinarith)) this
    rwa [sub_add_cancel] at hh
  rcases lt_trichotomy (max (pairedWronskianRatio IsNoetherianRingIsAlgebraicCondition) (pairedWronskianRatio valuationSubringInProof_4)) (pairedWronskianRatio (2 * al)) with hM | hM | hM
  · obtain ⟨a1, a2⟩ := generalType_3 C c1 c2 caImpl h1 h2 ha hx hz k1InProof_4 valuationSubringInProof_141 ((le_max_left _ _).trans_lt hM)
      ((le_max_right _ _).trans_lt hM)
    exact ⟨z1Impl, z2Impl, c1, c2, h1, h2, a1, a2⟩
  ·
    obtain ⟨q1Impl, f1, valuationEqOne_5, -, hLeMaxLeftTransEq, d1⟩ := qEqNonnegative hMulIdentity_243 k1InProof nW ((le_max_left _ _).trans_eq hM) r1
    obtain ⟨q2Impl, f2, toFunInvFun_2, -, hLeMaxRightTransEq, d2⟩ := qEqNonnegative hMulIdentity_243 k1InProof_2 instIsUltrametricDistMatrix ((le_max_right _ _).trans_eq hM) r2
    have key : (2 : A) ^ 4 * (((C.z * z2Impl) ^ 2 * q1Impl * (C.z * z2Impl + q1Impl) - (C.x * (z1Impl * T)) ^ 2 * q2Impl * (C.x * (z1Impl * T) + q2Impl)) +
        (2 * (q1Impl ^ 4 - q2Impl ^ 4) + 2 ^ 2 * ((C.z * z2Impl) * q1Impl ^ 3 - (C.x * (z1Impl * T)) * q2Impl ^ 3) +
          2 * ((C.z * z2Impl) ^ 2 * q1Impl ^ 2 - (C.x * (z1Impl * T)) ^ 2 * q2Impl ^ 2) -
          al ^ 2 * ((C.x * (z1Impl * T)) ^ 2 * q1Impl ^ 2 - (C.z * z2Impl) ^ 2 * q2Impl ^ 2) -
          al ^ 2 * ((C.z * z2Impl) * (C.x * (z1Impl * T)) ^ 2 * q1Impl - (C.x * (z1Impl * T)) * (C.z * z2Impl) ^ 2 * q2Impl))) = 0 := by
      rw [valuationEqOne_5, toFunInvFun_2] at e
      unfold EEImpl at e
      linear_combination e - (16 * (q1Impl ^ 4 - q2Impl ^ 4) + 32 * ((C.z * z2Impl) * q1Impl ^ 3 - (C.x * (z1Impl * T)) * q2Impl ^ 3) +
        24 * ((C.z * z2Impl) ^ 2 * q1Impl ^ 2 - (C.x * (z1Impl * T)) ^ 2 * q2Impl ^ 2) +
        8 * ((C.z * z2Impl) ^ 3 * q1Impl - (C.x * (z1Impl * T)) ^ 3 * q2Impl)) * ha
    have keyImpl := (mul_eq_zero.1 key).resolve_left (pow_ne_zero 4 C.valueNeZero_38)
    have smImpl : ∀ g : A, pairedWronskianRatio (2 * g) < 1 := fun g => (nonnegativeBound _ _).trans_lt (by rw [C.n2Impl]; norm_num)
    have uniformBounds_64 : ∀ g : A, pairedWronskianRatio (2 ^ 2 * g) < 1 := fun g => (nonnegativeBound _ _).trans_lt (by rw [primrecSuccNonneg_2, C.n2Impl]; norm_num)
    have hNonnegativeEqNonnegativeBound : ∀ g : A, pairedWronskianRatio (al ^ 2 * g) < 1 := fun g => (nonnegativeBound _ _).trans_lt (by
      rw [primrecSuccNonneg_2]; nlinarith [isOfFinOrderLeSpan al])
    have hw : pairedWronskianRatio ((C.z * z2Impl) ^ 2 * q1Impl * (C.z * z2Impl + q1Impl) - (C.x * (z1Impl * T)) ^ 2 * q2Impl * (C.x * (z1Impl * T) + q2Impl)) < 1 := by
      rw [eq_neg_of_add_eq_zero_left keyImpl, nonnegativeIdentity]
      exact nonnegativeLtR_2 (nonnegativeLtR_2 (nonnegativeLtR (nonnegativeLtR (smImpl _) (uniformBounds_64 _)) (smImpl _)) (hNonnegativeEqNonnegativeBound _)) (hNonnegativeEqNonnegativeBound _)
    obtain ⟨R, -⟩ := C.red [] trivial
    have v := R.root
    have e0 := R.z hw v
    have e1' := R.z d1 v
    have e2' := R.z d2 v
    obtain ⟨ex, ez⟩ := mapSubMapOneEq C hx hz R v
    simp only [map_sub, map_mul, map_add, map_pow, ex, ez, one_mul] at e0 e1' e2'
    rw [sub_eq_zero.1 e1', sub_eq_zero.1 e2'] at e0
    have n1 : R.ρ v z1Impl ≠ 0 := R.nz c1 (nonnegativeEqOne_2 h1) v
    have n2Impl : R.ρ v z2Impl ≠ 0 := R.nz c2 (nonnegativeEqOne_2 h2) v
    have mvPolynomialInProof := submoduleCompletion.aevalIff (y := R.ρ v z2Impl ^ 4 * (R.ρ v f1 * (1 + R.ρ v f1)))
      (x := R.ρ v z1Impl ^ 4 * (R.ρ v f2 * (1 + R.ρ v f2))) (R.submoduleMembership_4 v) (submoduleCompletion.topInProof_8 8)
      (submoduleCompletion.H.comapIdentity (mul_mem (pow_mem (KillingFormToSubmoduleCondition.comapIdentity (R := R) c1 v) 4) (mul_mem (KillingFormToSubmoduleCondition.comapIdentity (R := R) hLeMaxRightTransEq v)
        (add_mem (one_mem _) (KillingFormToSubmoduleCondition.comapIdentity (R := R) hLeMaxRightTransEq v)))))
      (submoduleCompletion.H.comapIdentity (mul_mem (pow_mem (KillingFormToSubmoduleCondition.comapIdentity (R := R) c2 v) 4) (mul_mem (KillingFormToSubmoduleCondition.comapIdentity (R := R) hLeMaxLeftTransEq v)
        (add_mem (one_mem _) (KillingFormToSubmoduleCondition.comapIdentity (R := R) hLeMaxLeftTransEq v))))) (by linear_combination e0) (by norm_num)
    have k2Impl := (mul_eq_zero.1 mvPolynomialInProof).resolve_left (pow_ne_zero 4 n1)
    have k1Impl : R.ρ v z2Impl ^ 4 * (R.ρ v f1 * (1 + R.ρ v f1)) = 0 := by
      linear_combination e0 + (R.T v) ^ 8 * R.ρ v z1Impl ^ 4 * k2Impl
    have k1' := (mul_eq_zero.1 k1Impl).resolve_left (pow_ne_zero 4 n2Impl)
    have ch : ∀ f q w : A, addSubgroupLam f → pairedWronskianRatio (q - f * w) < 1 → R.ρ v f * (1 + R.ρ v f) = 0 →
        pairedWronskianRatio q < 1 ∨ pairedWronskianRatio (q + w) < 1 := fun f q w cf d k => by
      rcases mul_eq_zero.1 k with k | k
      · left
        have existsNumberFieldFinrank : pairedWronskianRatio f < 1 := R.hOneStrictBound f cf v k
        have := nonnegativeLtR d ((nonnegativeBound f w).trans_lt existsNumberFieldFinrank)
        rwa [sub_add_cancel] at this
      · right
        have existsNumberFieldFinrank : pairedWronskianRatio (1 + f) < 1 := R.hOneStrictBound (1 + f) (addSubgroupLam.ackMembership.add cf) v (by rw [map_add, map_one]; exact k)
        have := nonnegativeLtR d ((nonnegativeBound (1 + f) w).trans_lt existsNumberFieldFinrank)
        rwa [show q - f * w + (1 + f) * w = q + w by ring] at this
    have hPowEqNegPow : ∀ {z : A}, z ^ 8 = -1 → (-z) ^ 8 = -1 := fun h => by rw [neg_pow, h]; norm_num
    obtain ⟨w2Impl, mvPolynomialSubmoduleMatrixGt, hw2Impl, sq2Impl, hLocBoundIdentity⟩ : ∃ w2Impl : A, addSubgroupLam w2Impl ∧ w2Impl ^ 8 = -1 ∧ w2Impl ^ 2 = z2Impl ^ 2 ∧
        pairedWronskianRatio (C.x ^ 2 + (z1Impl * T) ^ 2 - al * (C.z * w2Impl)) < pairedWronskianRatio (2 * al) := by
      rcases ch _ _ _ hLeMaxLeftTransEq d1 k1' with h | h
      · exact ⟨z2Impl, c2, h2, rfl, by rw [← k1InProof_4, valuationEqOne_5]; exact hMulIdentity_243.valuationStrictBound_2 (nonnegativeNeZero (by rw [coreInProof_15]; linarith)) h⟩
      · refine ⟨-z2Impl, c2.existsCharZeroIsAlgClosed, hPowEqNegPow h2, neg_sq z2Impl, ?_⟩
        rw [show C.x ^ 2 + (z1Impl * T) ^ 2 - al * (C.z * -z2Impl) = IsNoetherianRingIsAlgebraicCondition + 2 * al * (C.z * z2Impl) by rw [k1InProof_4]; ring, valuationEqOne_5,
          show 2 * al * q1Impl + 2 * al * (C.z * z2Impl) = 2 * al * (q1Impl + C.z * z2Impl) by ring]
        exact hMulIdentity_243.valuationStrictBound_2 (nonnegativeNeZero (by rw [coreInProof_15]; linarith)) h
    obtain ⟨w1Impl, submoduleSubmoduleGt, hw1, sq1Impl, hZModIdentity_8⟩ : ∃ w1Impl : A, addSubgroupLam w1Impl ∧ w1Impl ^ 8 = -1 ∧ w1Impl ^ 2 = z1Impl ^ 2 ∧
        pairedWronskianRatio (C.z ^ 2 + z2Impl ^ 2 - al * (C.x * (w1Impl * T))) < pairedWronskianRatio (2 * al) := by
      rcases ch _ _ _ hLeMaxRightTransEq d2 k2Impl with h | h
      · exact ⟨z1Impl, c1, h1, rfl, by rw [← valuationSubringInProof_141, toFunInvFun_2]; exact hMulIdentity_243.valuationStrictBound_2 (nonnegativeNeZero (by rw [coreInProof_15]; linarith)) h⟩
      · refine ⟨-z1Impl, c1.existsCharZeroIsAlgClosed, hPowEqNegPow h1, neg_sq z1Impl, ?_⟩
        rw [show C.z ^ 2 + z2Impl ^ 2 - al * (C.x * (-z1Impl * T)) = valuationSubringInProof_4 + 2 * al * (C.x * (z1Impl * T)) by rw [valuationSubringInProof_141]; ring, toFunInvFun_2,
          show 2 * al * q2Impl + 2 * al * (C.x * (z1Impl * T)) = 2 * al * (q2Impl + C.x * (z1Impl * T)) by ring]
        exact hMulIdentity_243.valuationStrictBound_2 (nonnegativeNeZero (by rw [coreInProof_15]; linarith)) h
    have s1' : (w1Impl * T) ^ 2 = (z1Impl * T) ^ 2 := by rw [mul_pow, mul_pow, sq1Impl]
    obtain ⟨a1, a2⟩ := generalType_3 C submoduleSubmoduleGt mvPolynomialSubmoduleMatrixGt caImpl hw1 hw2Impl ha hx hz rfl rfl (by rw [s1']; exact hLocBoundIdentity)
      (by rw [sq2Impl]; exact hZModIdentity_8)
    exact ⟨w1Impl, w2Impl, submoduleSubmoduleGt, mvPolynomialSubmoduleMatrixGt, hw1, hw2Impl, a1, a2⟩
  ·
    exfalso
    obtain ⟨π, twoInProof_3, hπ⟩ := primrecSuccNonneg_4 IsNoetherianRingIsAlgebraicCondition valuationSubringInProof_4
    have hp : pairedWronskianRatio (2 * al) < pairedWronskianRatio π := hπ ▸ hM
    have hp0 : 0 < pairedWronskianRatio π := (isOfFinOrderLeSpan _).trans_lt hp
    have hAlgebraMapNeZero_2 : π ≠ 0 := nonnegativeNeZero hp0
    have hm1 : pairedWronskianRatio π < 1 / (2 * pairedWronskianRatio al) := by rw [hπ]; exact max_lt hq1Impl hq2Impl
    rw [coreInProof_15] at hp
    have hsmImpl : 2 * pairedWronskianRatio al * pairedWronskianRatio π < 1 := by rwa [lt_div_iff₀ (by positivity), mul_comm] at hm1
    obtain ⟨q1Impl, f1, valuationEqOne_5, -, hLeMaxLeftTransEq, d1⟩ := qEqNonnegative twoInProof_3 k1InProof nW ((le_max_left _ _).trans_eq hπ.symm) (r1.trans (by rw [coreInProof_15]; exact hp))
    obtain ⟨q2Impl, f2, toFunInvFun_2, -, hLeMaxRightTransEq, d2⟩ := qEqNonnegative twoInProof_3 k1InProof_2 instIsUltrametricDistMatrix ((le_max_right _ _).trans_eq hπ.symm) (r2.trans (by rw [coreInProof_15]; exact hp))
    have key : (2 * al ^ 2 * π ^ 2) * (3 * ((C.z * z2Impl) ^ 2 * q1Impl ^ 2 - (C.x * (z1Impl * T)) ^ 2 * q2Impl ^ 2)) =
        -((2 ^ 2 * al ^ 3 * π) * ((C.z * z2Impl) ^ 3 * q1Impl - (C.x * (z1Impl * T)) ^ 3 * q2Impl) +
          (2 ^ 3 * al * π) * ((C.x * (z1Impl * T)) * (C.z * z2Impl) ^ 2 * q2Impl - (C.z * z2Impl) * (C.x * (z1Impl * T)) ^ 2 * q1Impl) +
          (2 ^ 2 * π ^ 2) * ((C.z * z2Impl) ^ 2 * q2Impl ^ 2 - (C.x * (z1Impl * T)) ^ 2 * q1Impl ^ 2) +
          (2 ^ 2 * al * π ^ 3) * ((C.z * z2Impl) * q1Impl ^ 3 - (C.x * (z1Impl * T)) * q2Impl ^ 3) + π ^ 4 * (q1Impl ^ 4 - q2Impl ^ 4)) := by
      rw [valuationEqOne_5, toFunInvFun_2] at e
      unfold EEImpl at e
      linear_combination e
    have hc6Impl : addSubgroupLam (2 * al ^ 2 * π ^ 2) := ((addSubgroupLam.contDiffAtEqFderiv_2 2).mul (caImpl.pow 2)).mul (twoInProof_3.pow 2)
    have dvdRflAlg : pairedWronskianRatio (2 * al ^ 2 * π ^ 2) = pairedWronskianRatio al ^ 2 * pairedWronskianRatio π ^ 2 / 2 := by
      rw [((addSubgroupLam.contDiffAtEqFderiv_2 2).mul (caImpl.pow 2)).primrecSuccNonneg_3, (addSubgroupLam.contDiffAtEqFderiv_2 2).primrecSuccNonneg_3, primrecSuccNonneg_2, primrecSuccNonneg_2, C.n2Impl]; ring
    have u1 : ∀ g, pairedWronskianRatio ((2 ^ 2 * al ^ 3 * π) * g) < pairedWronskianRatio al ^ 2 * pairedWronskianRatio π ^ 2 / 2 := fun g => by
      refine (nonnegativeBound _ _).trans_lt ?_
      rw [(((addSubgroupLam.contDiffAtEqFderiv_2 2).pow 2).mul (caImpl.pow 3)).primrecSuccNonneg_3, ((addSubgroupLam.contDiffAtEqFderiv_2 2).pow 2).primrecSuccNonneg_3, primrecSuccNonneg_2, primrecSuccNonneg_2, C.n2Impl]
      linarith only [(powStrictBound_97 s0 hs2Impl s4Impl hp hsmImpl (succGt π)).1]
    have primrecGtUnpair : ∀ g, pairedWronskianRatio ((2 ^ 3 * al * π) * g) < pairedWronskianRatio al ^ 2 * pairedWronskianRatio π ^ 2 / 2 := fun g => by
      refine (nonnegativeBound _ _).trans_lt ?_
      rw [(((addSubgroupLam.contDiffAtEqFderiv_2 2).pow 3).mul caImpl).primrecSuccNonneg_3, ((addSubgroupLam.contDiffAtEqFderiv_2 2).pow 3).primrecSuccNonneg_3, primrecSuccNonneg_2, C.n2Impl]
      linarith only [(powStrictBound_97 s0 hs2Impl s4Impl hp hsmImpl (succGt π)).2.1]
    have wittVector : ∀ g, pairedWronskianRatio ((2 ^ 2 * π ^ 2) * g) < pairedWronskianRatio al ^ 2 * pairedWronskianRatio π ^ 2 / 2 := fun g => by
      refine (nonnegativeBound _ _).trans_lt ?_
      rw [((addSubgroupLam.contDiffAtEqFderiv_2 2).pow 2).primrecSuccNonneg_3, primrecSuccNonneg_2, primrecSuccNonneg_2, C.n2Impl]
      linarith only [(powStrictBound_97 s0 hs2Impl s4Impl hp hsmImpl (succGt π)).2.2.1]
    have u4 : ∀ g, pairedWronskianRatio ((2 ^ 2 * al * π ^ 3) * g) < pairedWronskianRatio al ^ 2 * pairedWronskianRatio π ^ 2 / 2 := fun g => by
      refine (nonnegativeBound _ _).trans_lt ?_
      rw [(((addSubgroupLam.contDiffAtEqFderiv_2 2).pow 2).mul caImpl).primrecSuccNonneg_3, ((addSubgroupLam.contDiffAtEqFderiv_2 2).pow 2).primrecSuccNonneg_3, primrecSuccNonneg_2, primrecSuccNonneg_2, C.n2Impl]
      linarith only [(powStrictBound_97 s0 hs2Impl s4Impl hp hsmImpl (succGt π)).2.2.2.1]
    have hNLeT_2 : ∀ g, pairedWronskianRatio (π ^ 4 * g) < pairedWronskianRatio al ^ 2 * pairedWronskianRatio π ^ 2 / 2 := fun g => by
      refine (nonnegativeBound _ _).trans_lt ?_
      rw [primrecSuccNonneg_2]
      linarith only [(powStrictBound_97 s0 hs2Impl s4Impl hp hsmImpl (succGt π)).2.2.2.2]
    have hw : pairedWronskianRatio (3 * ((C.z * z2Impl) ^ 2 * q1Impl ^ 2 - (C.x * (z1Impl * T)) ^ 2 * q2Impl ^ 2)) < 1 := by
      refine hc6Impl.nonnegativeLtOne ?_
      rw [key, nonnegativeIdentity, dvdRflAlg]
      exact nonnegativeLtR (nonnegativeLtR (nonnegativeLtR (nonnegativeLtR (u1 _) (primrecGtUnpair _)) (wittVector _)) (u4 _)) (hNLeT_2 _)
    obtain ⟨R, -⟩ := C.red [] trivial
    have v := R.root
    have e0 := R.z hw v
    have e1' := R.z d1 v
    have e2' := R.z d2 v
    have hK1InProof_2 : R.ρ v (2 : A) = 0 := R.z (by rw [C.n2Impl]; norm_num) v
    have addBound : R.ρ v (3 : A) = 1 := by
      rw [show (3 : A) = 1 + 2 by norm_num, map_add, map_one, hK1InProof_2, add_zero]
    obtain ⟨ex, ez⟩ := mapSubMapOneEq C hx hz R v
    simp only [map_sub, map_mul, map_pow, ex, ez, one_mul, addBound] at e0 e1' e2'
    rw [sub_eq_zero.1 e1', sub_eq_zero.1 e2'] at e0
    have e3Impl := (R.G v).xEqY_15 (x := R.ρ v z2Impl * (R.ρ v f1 * R.ρ v z2Impl))
      (y := R.T v * (R.ρ v z1Impl * R.T v) * (R.ρ v f2 * (R.T v * (R.ρ v z1Impl * R.T v)))) (by linear_combination e0)
    have n1 : R.ρ v z1Impl ≠ 0 := R.nz c1 (nonnegativeEqOne_2 h1) v
    have n2Impl : R.ρ v z2Impl ≠ 0 := R.nz c2 (nonnegativeEqOne_2 h2) v
    have mvPolynomialInProof := submoduleCompletion.aevalIff (y := R.ρ v z2Impl ^ 2 * R.ρ v f1) (x := R.ρ v z1Impl ^ 2 * R.ρ v f2) (R.submoduleMembership_4 v) (submoduleCompletion.topInProof_8 4)
      (submoduleCompletion.H.comapIdentity (mul_mem (pow_mem (KillingFormToSubmoduleCondition.comapIdentity (R := R) c1 v) 2) (KillingFormToSubmoduleCondition.comapIdentity (R := R) hLeMaxRightTransEq v)))
      (submoduleCompletion.H.comapIdentity (mul_mem (pow_mem (KillingFormToSubmoduleCondition.comapIdentity (R := R) c2 v) 2) (KillingFormToSubmoduleCondition.comapIdentity (R := R) hLeMaxLeftTransEq v))) (by linear_combination e3Impl)
      (by norm_num)
    have k2Impl := (mul_eq_zero.1 mvPolynomialInProof).resolve_left (pow_ne_zero 2 n1)
    have k1Impl : R.ρ v z2Impl ^ 2 * R.ρ v f1 = 0 := by linear_combination e3Impl + (R.T v) ^ 4 * R.ρ v z1Impl ^ 2 * k2Impl
    have k1' := (mul_eq_zero.1 k1Impl).resolve_left (pow_ne_zero 2 n2Impl)
    have l1 : pairedWronskianRatio q1Impl < 1 := by
      have := nonnegativeLtR d1 ((nonnegativeBound f1 (C.z * z2Impl)).trans_lt (R.hOneStrictBound f1 hLeMaxLeftTransEq v k1'))
      rwa [sub_add_cancel] at this
    have l2Impl : pairedWronskianRatio q2Impl < 1 := by
      have := nonnegativeLtR d2 ((nonnegativeBound f2 (C.x * (z1Impl * T))).trans_lt (R.hOneStrictBound f2 hLeMaxRightTransEq v k2Impl))
      rwa [sub_add_cancel] at this
    have m1 : pairedWronskianRatio IsNoetherianRingIsAlgebraicCondition < pairedWronskianRatio π := by rw [valuationEqOne_5]; exact twoInProof_3.valuationStrictBound_2 hAlgebraMapNeZero_2 l1
    have prodEqMul : pairedWronskianRatio valuationSubringInProof_4 < pairedWronskianRatio π := by rw [toFunInvFun_2]; exact twoInProof_3.valuationStrictBound_2 hAlgebraMapNeZero_2 l2Impl
    have := max_lt m1 prodEqMul
    rw [← hπ] at this
    exact lt_irrefl _ this

end
end Arithmetic.TwoAdicEighthPowers
