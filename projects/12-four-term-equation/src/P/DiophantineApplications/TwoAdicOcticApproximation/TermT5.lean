import P.DiophantineApplications.TwoAdicOcticApproximation.MvPowerSeries2TermT

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Arithmetic.FourTermSeventhPowers

theorem powEqZero_45 {B : Type} [CommRing B] (two : (2 : B) = 0) {t s r p k l w b c G i h n Q u a d : B}
    (hs : s ^ 2 + t + p ^ 2 * s - (p ^ 2 * (1 + p ^ 2 * h) * Q + k * t ^ 2 + l * 1) = (p ^ 2) ^ 2 * G)
    (hr : r ^ 2 = Q + (p ^ 2) ^ 2 * n) (hu : (1 + p ^ 2 * h) ^ 2 + u = (p ^ 2) ^ 2 * i)
    (ha : a = 1 + t + p ^ 2 * (s + w)) (hd : d = b * t + c + p * r) (h8Impl : (p ^ 2) ^ 8 = 0) :
    (t + (p ^ 2) ^ 2 * u * (a + p ^ 2 * d)) ^ 2 + (1 + ((p ^ 2) ^ 2 * u) ^ 2 * (1 + (p ^ 2) ^ 2 * (k + b ^ 2))) * t ^ 2 -
      ((p ^ 2) ^ 2 * u) ^ 2 * ((1 + p ^ 2 * w) ^ 2 + (p ^ 2) ^ 2 * (l + c ^ 2 + (1 + p ^ 2 * w))) *
        (1 + (p ^ 2) ^ 2 * u * a) = 0 := by
  have hd2Impl : d ^ 2 = b ^ 2 * t ^ 2 + c ^ 2 + p ^ 2 * r ^ 2 := by c2 two, (d + b * t + c + p * r) * hd
  generalize p ^ 2 = f at *
  c2 two, f ^ 4 * u ^ 2 * ((a + 1 + t + f * (s + w) + f ^ 2) * ha + f ^ 2 * hd2Impl + f ^ 2 * hs + f ^ 3 * hr + f ^ 2 * a * hu) +
    u ^ 2 * (G + Q * h + a * c ^ 2 * u + a * f * u * w + a * h ^ 2 + a * i + a * l * u + a * u * w ^ 2 + a * u + f * n) * h8Impl
theorem eEqF {e f x : ℝ} (e0 : 0 < e) (e1 : e < 1) (pairIdentity : 0 < f) (f1 : f < 1)
    (h : x ≤ max ((e ^ 2) ^ 2) (f ^ 2 * e ^ 2)) (h1 : e ^ 3 < e ^ 2 * f → x = e ^ 2 * f)
    (h2 : e ^ 2 * f < e ^ 3 → x = e ^ 3) : e = f := by
  have p : 0 < e ^ 2 := by positivity
  have a : ∀ {u v : ℝ}, u < v → e ^ 2 * u < e ^ 2 * v := fun z => mul_lt_mul_of_pos_left z p
  rcases lt_trichotomy e f with b | b | b
  · rw [h1 (by linarith [a b])] at h
    exact (h.not_gt (max_lt (by linarith [a (show e ^ 2 < f by nlinarith)])
      (by linarith [a (show f ^ 2 < f by nlinarith)]))).elim
  · exact b
  · rw [h2 (by linarith [a b])] at h
    exact (h.not_gt (max_lt (by linarith [a (show e ^ 2 < e by nlinarith)])
      (by linarith [a (show f ^ 2 < e by nlinarith)]))).elim

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [ValuationTacticClass K t]
local notation "T" => sumIffAeval K t
theorem mvPowerSeries_2.fin {C : RealDepData K t} {μ π a δ s w b c r n Q : subringInProof_32 K t} (N : mvPowerSeries_2 C μ π a δ s w b c r n Q)
    (sp : ∀ k k' m, addSubgroupLam k → addSubgroupLam k' → addSubgroupLam m → m ≠ 0 → pairedWronskianRatio (T * C.x' - C.x * C.t' - k * C.x * T) ≤ pairedWronskianRatio (μ * m) →
      pairedWronskianRatio (C.z' - k' * C.z) ≤ pairedWronskianRatio (μ * m) → ∃ j, addSubgroupLam j ∧ pairedWronskianRatio (C.p - j * C.x * C.z) ≤ pairedWronskianRatio m) :
    pairedWronskianRatio ((π ^ 2) ^ 16) = 1 / 2 ∧ pairedWronskianRatio (μ ^ 8 - 2) < 1 / 2 ∧
    (∃ k k', addSubgroupLam k ∧ addSubgroupLam k' ∧ pairedWronskianRatio (C.z ^ 8 - k * T ^ 8 - k') ≤ pairedWronskianRatio ((π ^ 2) ^ 28)) ∧
    (∃ j, addSubgroupLam j ∧ pairedWronskianRatio (C.p - j * C.x * C.z) ≤ pairedWronskianRatio ((π ^ 2) ^ 24)) ∧ ∃ k k', addSubgroupLam k ∧ addSubgroupLam k' ∧ pairedWronskianRatio (k - 1) < 1 ∧
      pairedWronskianRatio (k' ^ 4 - 2) < 1 / 2 ∧ pairedWronskianRatio (C.x ^ 2 + k * T ^ 2 - k' * C.z) ≤ pairedWronskianRatio ((π ^ 2) ^ 8) := by
  have := N.twoInProof_3; have := N.padicIntDistinct; have := N.cc; have := N.cbImpl
  have twoInProof := N.twoInProof
  have twoInProof_2 := N.twoInProof_2
  have valueNeZero_2 := N.tomatrixInProof_2.valueNeZero_2
  have toOverBaseChange := N.tomatrixInProof_2.toOverBaseChange
  have hφ : pairedWronskianRatio (π ^ 2) < 1 := (congrArg pairedWronskianRatio (pow_two π)).trans_lt ((nonnegativeBound _ _).trans_lt N.hπ)
  obtain ⟨tendstoGtAtTop, h0⟩ := powIdentity_265 μ _ a N.two
  rw [← N.hz] at h0
  obtain ⟨j, cjImpl, hj⟩ : ∃ j, addSubgroupLam j ∧ pairedWronskianRatio (C.p - j * C.x * C.z) ≤ pairedWronskianRatio (μ ^ 7) := by
    obtain ⟨b1Impl, b2Impl⟩ := N.both (m := μ * μ ^ 7) addSubgroupLam.aevalIff addSubgroupLam.aevalIff addSubgroupLam.aevalIff (by
      rw [h0, zero_mul, zero_mul, sub_zero, mul_assoc, ← pow_succ']; exact nonnegativeBound _ _)
    exact sp _ _ _ (by cn) (by cn) (by cn) (pow_ne_zero 7 valueNeZero_2) b1Impl b2Impl
  obtain ⟨e, k, l, g, L, ce, matrixInProof_23, cl, hg, hL, b1Impl, b2Impl, b3Impl⟩ :=
    N.rangeEqIdeal cjImpl (hj.trans ((congrArg pairedWronskianRatio (by ring)).trans_le (nonnegativeBound (μ ^ 2) (μ ^ 5))))
  have ne : pairedWronskianRatio e ^ 2 = pairedWronskianRatio μ := by
    rw [← primrecSuccNonneg_2, ← nonnegativeIdentity μ]
    refine nonnegativeIdentity_2 ?_
    rw [sub_neg_eq_add, nonnegativeIdentity]
    refine (b2Impl.trans hL).trans_lt (max_lt ((congrArg pairedWronskianRatio (pow_two μ)).trans_lt (twoInProof.valuationStrictBound_2 valueNeZero_2 N.hμ)) ?_)
    exact (congrArg pairedWronskianRatio (by ring)).trans_lt (twoInProof.valuationStrictBound_2 valueNeZero_2 ((nonnegativeBound _ (π ^ 2)).trans_lt hφ))
  have efImpl : pairedWronskianRatio e = pairedWronskianRatio (π ^ 2) := by
    have a1 : pairedWronskianRatio (μ * π ^ 2) = pairedWronskianRatio e ^ 2 * pairedWronskianRatio (π ^ 2) := by rw [twoInProof.primrecSuccNonneg_3, ne]
    refine eEqF (x := pairedWronskianRatio (μ * π ^ 2 + e ^ 3)) (nonnegativePos fun z => (nonnegativePos valueNeZero_2).ne' (by rw [← ne, z, evalEqZero_25]; norm_num))
      (lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rw [ne, one_pow]; exact N.hμ)) (nonnegativePos toOverBaseChange) hφ ?_ (fun z => ?_) fun z => ?_
    · rw [ne, ← primrecSuccNonneg_2, ← primrecSuccNonneg_2, ← (twoInProof_2.pow 2).primrecSuccNonneg_3]; exact b3Impl.trans hL
    · rw [← a1] at z ⊢
      exact nonnegativeIdentity_2 (by rwa [add_sub_cancel_left, primrecSuccNonneg_2])
    · rw [← a1, ← primrecSuccNonneg_2] at z
      rw [← primrecSuccNonneg_2]; exact nonnegativeIdentity_2 (by rwa [add_sub_cancel_right])
  have nm : pairedWronskianRatio μ = pairedWronskianRatio ((π ^ 2) ^ 2) := by rw [← ne, efImpl, primrecSuccNonneg_2 (π ^ 2)]
  have valuationBound : max (pairedWronskianRatio (μ ^ 2)) (pairedWronskianRatio ((π ^ 2) ^ 2 * μ)) ≤ pairedWronskianRatio (((π ^ 2) ^ 2) ^ 2) := by
    rw [(twoInProof_2.pow 2).primrecSuccNonneg_3, primrecSuccNonneg_2 μ, primrecSuccNonneg_2 ((π ^ 2) ^ 2), nm, ← pow_two, max_self]
  replace hL := hL.trans valuationBound
  obtain ⟨η, rfl, commuteInProof_15, -⟩ := twoInProof_2.mulIdentity_10 efImpl.le
  replace commuteInProof_15 := commuteInProof_15 ce
  have hNonnegativeEqMatrixSubfield : pairedWronskianRatio η = 1 := by
    rw [twoInProof_2.primrecSuccNonneg_3] at efImpl; exact mul_left_cancel₀ (nonnegativePos toOverBaseChange).ne' (efImpl.trans (mul_one _).symm)
  obtain ⟨u, rfl, isUnitComap, -⟩ := (twoInProof_2.pow 2).mulIdentity_10 nm.le
  replace isUnitComap := isUnitComap twoInProof
  obtain ⟨G, rfl, -⟩ := (twoInProof_2.pow 2).mulIdentity_10 (nonnegativeBound_2 two_ne_zero (b1Impl.trans hL))
  obtain ⟨m, rfl, -⟩ := (twoInProof_2.pow 2).mulIdentity_10 (nonnegativeBound_2 two_ne_zero (N.hn.trans valuationBound))
  obtain ⟨i, h4, -⟩ := ((twoInProof_2.pow 2).pow 2).mulIdentity_10 (b2Impl.trans hL)
  obtain ⟨x, hx, -⟩ := ((twoInProof_2.pow 2).pow 2).mulIdentity_10 (b3Impl.trans hL)
  replace h4 : η ^ 2 + u = (π ^ 2) ^ 2 * i := mul_left_cancel₀ (pow_ne_zero 2 toOverBaseChange) (by linear_combination h4)
  replace hx : u + η ^ 3 = π ^ 2 * x := mul_left_cancel₀ (pow_ne_zero 3 toOverBaseChange) (by linear_combination hx)
  obtain ⟨h, hη, -⟩ := twoInProof_2.mulIdentity_10 (g := η - 1) (by
    have := nonnegativeBound (π ^ 2) (x - π ^ 2 * i)
    rwa [show π ^ 2 * (x - π ^ 2 * i) = η ^ 2 * (η - 1) by linear_combination h4 - hx, (commuteInProof_15.pow 2).primrecSuccNonneg_3, primrecSuccNonneg_2 η, hNonnegativeEqMatrixSubfield,
      one_pow, one_mul] at this)
  obtain rfl : η = 1 + π ^ 2 * h := by linear_combination hη
  obtain ⟨R, -⟩ := C.red [] trivial
  have powIdentity_6 : ∀ v, R.ρ v u = 1 := fun v => by
    have := congrArg (R.ρ v) h4
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [R.z N.hπ] at this
    c2 (R.G v).two, this
  have mulMemOfReal : ∀ {y z : subringInProof_32 K t}, y = 2 * z → (∀ v, R.ρ v z = 0) → pairedWronskianRatio y < 1 / 2 := fun a1 a2 =>
    ((congrArg pairedWronskianRatio a1).trans_lt ((addSubgroupLam.contDiffAtEqFderiv_2 2).valuationStrictBound_2 C.valueNeZero_38 ((R.ker _).2 a2))).trans_eq C.n2Impl
  obtain ⟨k1Impl, k2Impl, c1, hAddEqBy, hβ⟩ : ∃ k1Impl k2Impl, addSubgroupLam k1Impl ∧ addSubgroupLam k2Impl ∧ pairedWronskianRatio (C.z ^ 8 - ((π ^ 2) ^ 2 * u) ^ 8 * k1Impl * T ^ 8 -
      (1 + ((π ^ 2) ^ 2 * u) ^ 8 * k2Impl)) ≤ pairedWronskianRatio ((π ^ 2) ^ 28) := by
    refine ⟨1 + (π ^ 2) ^ 8 * k ^ 4, (1 + π ^ 2 * w) ^ 8 + (π ^ 2) ^ 8 * ((1 + π ^ 2 * w) ^ 4 + l ^ 4), by cn, by cn, ?_⟩
    obtain ⟨B, _, ψ, g1, hψ⟩ := nonnegativeBound_8 ((π ^ 2) ^ 12)
    obtain ⟨W, hW, -⟩ := (twoInProof_2.pow 12).mulIdentity_10 (hψ (a ^ 8 + (π ^ 2) ^ 8 * a ^ 4 - (1 + (π ^ 2) ^ 8 * k ^ 4) * T ^ 8 -
      ((1 + π ^ 2 * w) ^ 8 + (π ^ 2) ^ 8 * ((1 + π ^ 2 * w) ^ 4 + l ^ 4))) (by
        have a0 := congrArg ψ N.two
        have a1 := congrArg (fun y => ψ y ^ 4) (show s ^ 2 + T + π ^ 2 * s =
          k * T ^ 2 + l + π ^ 2 * ((1 + π ^ 2 * h) * Q + π ^ 2 * G) by linear_combination hg)
        rw [show a = T + (1 + π ^ 2 * w) + π ^ 2 * s by linear_combination N.ha]
        generalize (1 + π ^ 2 * h) * Q + π ^ 2 * G = y at a1
        generalize 1 + π ^ 2 * w = z
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 a0 a1 ⊢
        have two : (2 : B) = 0 := by linear_combination a0 + ψ u ^ 4 * ψ π ^ 8 * g1
        c2 two, ψ π ^ 16 * a1 + ψ y ^ 4 * g1))
    exact (congrArg pairedWronskianRatio (by linear_combination h0 + ((π ^ 2) ^ 2 * u) ^ 8 * hW)).trans_le
      (nonnegativeBound _ (u ^ 8 * (W + (π ^ 2) ^ 8 * u ^ 2 * tendstoGtAtTop)))
  have derivativeInProof_2 : pairedWronskianRatio u = 1 := le_antisymm (succGt _) (le_of_not_gt fun z => one_ne_zero ((powIdentity_6 R.root).symm.trans (R.z z _)))
  refine ⟨?_, mulMemOfReal (z := u ^ 4 - 1) (by linear_combination -u ^ 4 * N.two) fun v => ?_,
    ⟨_, _, (twoInProof.pow 8).mul c1, addSubgroupLam.ackMembership.add ((twoInProof.pow 8).mul hAddEqBy), hβ⟩, ?_,
    1 + ((π ^ 2) ^ 2 * u) ^ 2 * (1 + (π ^ 2) ^ 2 * (k + b ^ 2)),
    ((π ^ 2) ^ 2 * u) ^ 2 * ((1 + π ^ 2 * w) ^ 2 + (π ^ 2) ^ 2 * (l + c ^ 2 + (1 + π ^ 2 * w))), by cn, by cn, ?_, ?_, ?_⟩
  · rw [← C.n2Impl, show (2 : subringInProof_32 K t) = u ^ 4 * (π ^ 2) ^ 16 by linear_combination N.two, (isUnitComap.pow 4).primrecSuccNonneg_3, primrecSuccNonneg_2 u, derivativeInProof_2,
      one_pow, one_mul]
  · rw [map_sub, map_pow, powIdentity_6, map_one, one_pow, sub_self]
  · obtain ⟨W, hW, -⟩ := (twoInProof_2.pow 28).mulIdentity_10 hβ
    obtain ⟨V, hV, -⟩ := (twoInProof.pow 7).mulIdentity_10 hj
    obtain ⟨b1Impl, b2Impl⟩ := N.both (m := (π ^ 2) ^ 28) ((twoInProof.pow 8).mul c1) ((twoInProof.pow 8).mul hAddEqBy) cjImpl
      ((congrArg pairedWronskianRatio (by linear_combination C.p * hW + ((π ^ 2) ^ 2 * u) ^ 8 * (k1Impl * T ^ 8 + k2Impl) * hV)).trans_le
        (nonnegativeBound _ (W * C.p + (π ^ 2) ^ 2 * u ^ 15 * (k1Impl * T ^ 8 + k2Impl) * V)))
    have e : pairedWronskianRatio ((π ^ 2) ^ 28) = pairedWronskianRatio ((π ^ 2) ^ 2 * u * (π ^ 2) ^ 26) := by
      rw [show (π ^ 2) ^ 2 * u * (π ^ 2) ^ 26 = u * (π ^ 2) ^ 28 by ring, isUnitComap.primrecSuccNonneg_3, derivativeInProof_2, one_mul]
    obtain ⟨j', coreCondition_6, hj'⟩ := sp _ _ _ (by cn) (by cn) (by cn) (pow_ne_zero 26 toOverBaseChange) (b1Impl.trans e.le) (b2Impl.trans e.le)
    exact ⟨j', coreCondition_6, hj'.trans ((congrArg pairedWronskianRatio (by ring)).trans_le (nonnegativeBound ((π ^ 2) ^ 24) ((π ^ 2) ^ 2)))⟩
  · rw [add_sub_cancel_left, pow_two ((π ^ 2) ^ 2 * u), mul_assoc]; exact (nonnegativeBound _ _).trans_lt N.hμ
  · have a1 : ∀ v, R.ρ v ((1 + π ^ 2 * w) ^ 2 + (π ^ 2) ^ 2 * (l + c ^ 2 + (1 + π ^ 2 * w))) = 1 := fun v => by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
      rw [R.z N.hπ]; ring
    generalize (1 + π ^ 2 * w) ^ 2 + (π ^ 2) ^ 2 * (l + c ^ 2 + (1 + π ^ 2 * w)) = y at a1
    exact mulMemOfReal (z := u ^ 4 * y ^ 4 - 1) (by linear_combination -u ^ 4 * y ^ 4 * N.two) fun v => by
      rw [map_sub, map_mul, map_pow, map_pow, powIdentity_6, a1, map_one]; ring
  · obtain ⟨B, _, ψ, g1, hψ⟩ := nonnegativeBound_8 ((π ^ 2) ^ 8)
    refine hψ _ ?_
    have a0 := congrArg ψ N.two
    have a1 := congrArg ψ hg
    have a2 := congrArg ψ N.hr
    have a3 := congrArg ψ h4
    have a4Impl := congrArg ψ N.ha
    have ackBound_2 := congrArg ψ N.hd
    rw [N.hx, N.hz]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 a0 a1 a2 a3 a4Impl ackBound_2 ⊢
    exact powEqZero_45 (by rw [a0, g1, mul_zero]) a1 a2 a3 a4Impl ackBound_2 g1

end Arithmetic.TwoAdicEighthPowers
