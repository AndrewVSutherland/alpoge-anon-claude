import P.DiophantineApplications.TwoAdicOcticApproximation.TermT

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Arithmetic.FourTermSeventhPowers

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [ValuationTacticClass K t]
local notation "T" => sumIffAeval K t

structure mvPowerSeries_2 (C : RealDepData K t) (μ π a δ s w b c r n Q : subringInProof_32 K t) : Prop extends matrixInProof_2 C μ (π ^ 2) a δ where
  hμ : pairedWronskianRatio μ < 1
  hπ : pairedWronskianRatio π < 1
  twoInProof_3 : addSubgroupLam π
  padicIntDistinct : addSubgroupLam w
  cbImpl : addSubgroupLam b
  cc : addSubgroupLam c
  valuationLtIsAlgebraic : subgroupEquiv 1 s
  grImpl : subgroupEquiv 1 r
  ha : a = 1 + T + π ^ 2 * (s + w)
  hs : pairedWronskianRatio (s ^ 2 - T) < 1
  hd : δ = b * T + c + π * r
  hb : b ^ 2 = 1 + π ^ 2 * b
  hc : c ^ 2 = 1 + π ^ 2 * w
  hQ : Q = s * (1 + T) + π * r * T + (w + c) * T
  hr : r ^ 2 = Q + n
  hn : pairedWronskianRatio (n ^ 2) ≤ max (pairedWronskianRatio (μ ^ 2)) (pairedWronskianRatio ((π ^ 2) ^ 2 * μ))

variable {C : RealDepData K t} {μ π a δ s w b c r n Q : subringInProof_32 K t}
theorem matrixInProof_2.freeAlgebraLePow (N : matrixInProof_2 C μ (π ^ 2) a δ) (hμ : pairedWronskianRatio μ < 1) (hπ : pairedWronskianRatio π < 1) (twoInProof_3 : addSubgroupLam π) (padicIntDistinct : addSubgroupLam w) (valuationLtIsAlgebraic : subgroupEquiv 1 s)
    (ha : a = 1 + T + π ^ 2 * (s + w)) (hs : pairedWronskianRatio (s ^ 2 - T) < 1) : ∃ b c r n Q, mvPowerSeries_2 C μ π a δ s w b c r n Q := by
  have subgroupEquiv_13 := N.subgroupEquiv_13
  obtain ⟨b, cbImpl, hb⟩ := C.powEqAdd_6 N.twoInProof_2
  obtain ⟨c, cc, hc⟩ := (show addSubgroupLam (1 + π ^ 2 * w) by cn).pNeNatDegree two_pos
  obtain ⟨tendstoGtAtTop, h0⟩ := N.distBound_4
  obtain ⟨m, hm, -⟩ := N.twoInProof_2.mulIdentity_10 (nonnegativeBound_2 four_ne_zero ((congrArg pairedWronskianRatio (h0.trans
    (show _ = (π ^ 2) ^ 4 * ((π ^ 2) ^ 4 * μ ^ 2 * tendstoGtAtTop) by ring))).trans_le (nonnegativeBound _ _)))
  have h1 : (m ^ 2) ^ 2 = ((π ^ 2) ^ 2 * μ) ^ 2 * tendstoGtAtTop :=
    mul_left_cancel₀ (pow_ne_zero 4 N.toOverBaseChange) (by rw [hm] at h0; linear_combination h0)
  obtain ⟨z, hz⟩ : ∃ z, (δ - b * T - c) ^ 2 = π ^ 2 * (s * (1 + T) + (δ - b * T - c) * T + (w + c) * T + (μ * z + m)) :=
    ⟨δ * a + μ ^ 3 * (π ^ 2) ^ 7 * (c ^ 2 + b ^ 2 * T ^ 2 + T + b * c * T - δ * (b * T + c)), by
      linear_combination hm + (1 + T) * ha - hc - T ^ 2 * hb +
        (c ^ 2 + b ^ 2 * T ^ 2 + T + b * c * T - δ * (b * T + c)) * N.two⟩
  obtain ⟨r, hr, -, grImpl⟩ := twoInProof_3.mulIdentity_10 (nonnegativeBound_2 two_ne_zero ((congrArg pairedWronskianRatio hz).trans_le (nonnegativeBound _ _)))
  refine ⟨b, c, r, μ * z + m, _, N, hμ, hπ, twoInProof_3, padicIntDistinct, cbImpl, cc, valuationLtIsAlgebraic, grImpl 1 (by gg), ha, hs, by linear_combination hr, hb, hc,
    rfl, mul_left_cancel₀ N.toOverBaseChange (by rw [hr] at hz; linear_combination hz), ?_⟩
  have h2 := nonnegativeBound_2 two_ne_zero ((congrArg pairedWronskianRatio h1).trans_le (nonnegativeBound _ _))
  rcases le_total (pairedWronskianRatio m) (pairedWronskianRatio μ) with h | h
  · refine le_max_of_le_left ?_
    rw [primrecSuccNonneg_2, primrecSuccNonneg_2]; exact pow_le_pow_left₀ (isOfFinOrderLeSpan _) (addGt_3 (nonnegativeBound _ _) h) 2
  · refine le_max_of_le_right (le_trans ?_ h2)
    rw [primrecSuccNonneg_2, primrecSuccNonneg_2]; exact pow_le_pow_left₀ (isOfFinOrderLeSpan _) (addGt_3 ((nonnegativeBound _ _).trans h) le_rfl) 2

namespace mvPowerSeries_2
variable (N : mvPowerSeries_2 C μ π a δ s w b c r n Q)
include N
omit [IsAlgClosed K]
theorem matrixGeneralLinearGroup_3 : subgroupEquiv 2 Q := by
  have := N.valuationLtIsAlgebraic; have := N.grImpl; have := N.twoInProof_3; have := N.padicIntDistinct; have := N.cc
  rw [N.hQ]; gg
theorem hw2Impl (L : List (ℕ × subringInProof_32 K t)) {l S y₀ y₁ : subringInProof_32 K t} (hL : L.Forall fun q => subgroupEquiv q.1 q.2) (cl : addSubgroupLam l)
    (h1 : pairedWronskianRatio (μ ^ 2) < pairedWronskianRatio l) (g₀ : subgroupEquiv 3 y₀) (g₁ : subgroupEquiv 3 y₁) (h : pairedWronskianRatio (Q ^ 4 * C.p - l * S - T ^ 7 * y₀ - y₁) < pairedWronskianRatio l) :
    ∃ R : KillingFormToSubmoduleCondition K t, R.SrcCompatAevalIffTgtData L ∧ ∃ y y', R.ValuationCondition 3 y ∧ R.ValuationCondition 3 y' ∧ ∀ v, R.ρ v S = R.T v ^ 7 * y v + y' v := by
  have := N.twoInProof_3; have := N.cbImpl; have := N.cc; have := C.gp
  have u := fun {f g : subringInProof_32 K t} => (N.twoInProof_2.pow 4).up (f := f) (g := g) (pow_ne_zero 4 N.tomatrixInProof_2.toOverBaseChange)
  refine N.tomatrixInProof_2.affineHeightGt L (π := (π ^ 2) ^ 4 * l) (y₀ := (π ^ 2) ^ 4 * y₀ + b ^ 8 * T * C.p)
    (y₁ := (π ^ 2) ^ 4 * y₁ + c ^ 8 * C.p) hL (by cn)
    ((congrArg pairedWronskianRatio (by ring)).trans_lt (u ((nonnegativeBound_3 ((π ^ 2) ^ 4) _).trans_lt h1))) (by gg) (by gg) ?_
  obtain ⟨B, _, ψ, hψ⟩ := tailGt (K := K) (t := t) ((isOfFinOrderLeSpan _).trans_lt (u h))
  have g1 := (hψ _).2 (u h)
  have g2 := (hψ _).2 (u h1)
  have continuousLinearMapInProof := congrArg ψ N.two
  rw [← hψ, show a * (1 + T) + π ^ 2 * δ * (T + μ * a) = c ^ 2 + b ^ 2 * T ^ 2 + 2 * T + π ^ 2 * (Q + μ * (δ * a)) by
    linear_combination (1 + T) * N.ha + π ^ 2 * T * N.hd - N.hc - T ^ 2 * N.hb - π ^ 2 * N.hQ]
  generalize δ * a = x
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 continuousLinearMapInProof ⊢
  have two : (2 : B) = 0 := by linear_combination continuousLinearMapInProof + ψ μ ^ 2 * ψ π ^ 8 * g2
  c2 two, g1 + ψ μ ^ 2 * ψ x ^ 4 * ψ C.p * g2
theorem subgroupEquivEqPow_2 {l S y y' : subringInProof_32 K t} (cl : addSubgroupLam l) (h1 : pairedWronskianRatio (μ ^ 2) < pairedWronskianRatio l) (h2 : pairedWronskianRatio ((π ^ 2) ^ 2 * μ) < pairedWronskianRatio l) (hy : subgroupEquiv 3 y)
    (hy' : subgroupEquiv 3 y') (h : pairedWronskianRatio ((s ^ 2 + T + π ^ 2 * s) ^ 4 * C.p - l ^ 2 * S - T ^ 7 * y - y') < pairedWronskianRatio (l ^ 2)) :
    ∃ u u', subgroupEquiv 3 u ∧ subgroupEquiv 3 u' ∧ ∀ (R : KillingFormToSubmoduleCondition K t) v, R.ρ v S = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  have := N.twoInProof_3; have := N.padicIntDistinct; have := C.gp
  have u := fun {f g : subringInProof_32 K t} => (N.twoInProof_2.pow 8).up (f := f) (g := g) (pow_ne_zero 8 N.tomatrixInProof_2.toOverBaseChange)
  refine N.tomatrixInProof_2.logMax_2 (π := (π ^ 2) ^ 8 * l ^ 2) (y := (π ^ 2) ^ 8 * y + T * C.p)
    (y' := (π ^ 2) ^ 8 * y' + ((1 + π ^ 2 * w) ^ 8 + (π ^ 2) ^ 8 * (1 + π ^ 2 * w) ^ 4) * C.p) (by cn)
    ((congrArg pairedWronskianRatio (by ring)).trans_lt (u ((nonnegativeBound_3 ((π ^ 2) ^ 4) _).trans_lt (nonnegativeStrictBound h2 h2.le)))) (by gg) (by gg) ?_
  obtain ⟨B, _, ψ, hψ⟩ := tailGt (K := K) (t := t) ((isOfFinOrderLeSpan _).trans_lt (u h))
  have g1 := (hψ _).2 (u h)
  have g2 := (hψ _).2 (u (nonnegativeStrictBound h1 h1.le))
  have continuousLinearMapInProof := congrArg ψ N.two
  rw [← hψ, show a = T + (1 + π ^ 2 * w) + π ^ 2 * s by linear_combination N.ha]
  generalize 1 + π ^ 2 * w = x
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 continuousLinearMapInProof ⊢
  have two : (2 : B) = 0 := by linear_combination continuousLinearMapInProof + g2
  c2 two, g1
theorem submatrixInProof (R : KillingFormToSubmoduleCondition K t) (v : R.V) : R.ρ v C.x = R.T v := by
  rw [N.hx, map_add, map_mul, R.z N.hμ, zero_mul, add_zero]
theorem algebraMapEqSingle (R : KillingFormToSubmoduleCondition K t) (v : R.V) : R.ρ v C.z = 1 := by
  rw [N.hz, map_add, map_mul, R.z N.hμ, zero_mul, add_zero, map_one]
theorem residueEqZero (R : KillingFormToSubmoduleCondition K t) (v : R.V) : R.ρ v C.p = R.T v := by
  have := R.z C.speed v
  rwa [map_sub, map_mul, N.submatrixInProof, N.algebraMapEqSingle, mul_one, sub_eq_zero] at this
theorem submoduleInProof_2 (R : KillingFormToSubmoduleCondition K t) (v : R.V) : R.ρ v s ^ 2 = R.T v := by
  have := R.z N.hs v
  rwa [map_sub, map_pow, sub_eq_zero] at this
theorem small : pairedWronskianRatio (w + c) < 1 := by
  have z : subgroupEquiv 3 (0 : subringInProof_32 K t) := (subgroupEquiv.distBound_5 addSubgroupLam.aevalIff).mono (by decide)
  obtain ⟨R, -, y, y', hy, hy', e⟩ := N.hw2Impl [] (S := Q ^ 4 * C.p) trivial addSubgroupLam.ackMembership
    (by rw [nonnegativeEqOne, pow_two]; exact (nonnegativeBound _ _).trans_lt N.hμ) z z (by simp [evalEqZero_25, nonnegativeEqOne])
  refine (R.ker _).2 fun v => ?_
  have e1 := e v
  have h0 := KillingFormToSubmoduleCondition.comapIdentity (R := R) (N.padicIntDistinct.add N.cc) v
  have h1 := hy.1 v
  have h2 := hy'.1 v
  rw [N.hQ] at e1
  generalize w + c = h at *
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at e1
  rw [R.z N.hπ, N.residueEqZero] at e1
  have := submoduleCompletion.expLeNorm (x := R.ρ v h ^ 4 * R.T v) (y := y v + 1) (y' := y' v + R.T v ^ 3) (R.submoduleMembership_4 v) (by hh) (by hh) (by hh)
    (by c2 (R.G v).two, e1 + (R.ρ v s ^ 2 + R.T v) * (1 + R.T v) ^ 4 * R.T v * N.submoduleInProof_2 R v)
  exact pow_eq_zero_iff four_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_right (submoduleCompletion.detLogNeZero (R.submoduleMembership_4 v)))
theorem powIdentity_18 (R : KillingFormToSubmoduleCondition K t) (v : R.V) : R.ρ v Q ^ 2 = R.T v * (1 + R.T v) ^ 2 := by
  rw [N.hQ, map_add, map_add, map_mul, map_mul, map_mul, map_mul, R.z N.hπ, R.z N.small, map_add, map_one]
  linear_combination (1 + R.T v) ^ 2 * N.submoduleInProof_2 R v
theorem both {k k' j m : subringInProof_32 K t} (matrixInProof_23 : addSubgroupLam k) (computableInProof_146 : addSubgroupLam k') (cjImpl : addSubgroupLam j)
    (h : pairedWronskianRatio ((C.z ^ 8 - 1) * C.p - j * (k * T ^ 8 + k') * (C.x * C.z)) ≤ pairedWronskianRatio m) :
    pairedWronskianRatio (T * C.x' - C.x * C.t' - -(j * k) * C.x * T) ≤ pairedWronskianRatio m ∧ pairedWronskianRatio (C.z' - j * k' * C.z) ≤ pairedWronskianRatio m := by
  have := C.mvPolynomialInProof_10; have := C.existsIsUnitFactorial; have := C.subgroupEquiv_12; have := C.subgroupEquiv_8
  have h1 := (C.matrixInProof_104 (y := -(C.z * (T * C.x' - C.x * C.t' - -(j * k) * C.x * T))) (y' := C.x * (C.z' - j * k' * C.z))
    (by gg) (by gg)).trans ((congrArg pairedWronskianRatio (by rw [C.eighthPowerDifference]; ring)).trans_le h)
  rwa [nonnegativeIdentity, C.mvPolynomialIffMatrix fun R v => by rw [N.algebraMapEqSingle]; exact one_ne_zero,
    C.mvPolynomialIffMatrix fun R v => by rw [N.submatrixInProof]; exact submoduleCompletion.detLogNeZero (R.submoduleMembership_4 v), max_le_iff] at h1
end mvPowerSeries_2

end Arithmetic.TwoAdicEighthPowers
