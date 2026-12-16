import P.DiophantineApplications.TwoAdicOcticApproximation.TermA3
import P.DiophantineApplications.TwoAdicOcticApproximation.PowIdentity2
import P.DiophantineApplications.TwoAdicOcticApproximation.TermT

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Arithmetic.FourTermSeventhPowers

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [ValuationTacticClass K t]
local notation "T" => sumIffAeval K t

structure subringInProof_4 (C : RealDepData K t) (al p q k l r s j : subringInProof_32 K t) : Prop where
  caImpl : addSubgroupLam al
  cp : addSubgroupLam p
  isAdicCompleteIdeal : addSubgroupLam q
  matrixInProof_23 : addSubgroupLam k
  cl : addSubgroupLam l
  cjImpl : addSubgroupLam j
  h2 : al ^ 4 = 2
  one : ∀ (R : KillingFormToSubmoduleCondition K t) v, R.ρ v p = 1 ∧ R.ρ v q = 1 ∧ R.ρ v k = 1 ∧ R.ρ v l = 1 ∧ R.ρ v j = 1 ∧ R.ρ v C.x = R.T v ∧
    R.ρ v C.z = 1 ∧ R.ρ v al = 0
  grImpl : subgroupEquiv 2 r
  valuationLtIsAlgebraic : subgroupEquiv 2 s
  ha : C.x ^ 2 + k * T ^ 2 - al * p * C.z = al ^ 2 * r
  hc : C.z ^ 2 + l - al * q * (C.x * T) = al ^ 2 * s
  n1 : ∃ y y', subgroupEquiv 3 y ∧ subgroupEquiv 3 y' ∧ pairedWronskianRatio (j * C.x * C.z ^ 9 - (T ^ 7 * y + y')) ≤ pairedWronskianRatio (al ^ 13)
  n2Impl : ∃ y y', subgroupEquiv 3 y ∧ subgroupEquiv 3 y' ∧ pairedWronskianRatio (j * C.x ^ 9 * C.z - (T ^ 7 * y + y')) ≤ pairedWronskianRatio (al ^ 13)
  hw : ∀ (L : List (ℕ × subringInProof_32 K t)) (π S y₀ y₁ : subringInProof_32 K t), (L.Forall fun q => subgroupEquiv q.1 q.2) → addSubgroupLam π → pairedWronskianRatio (2 : subringInProof_32 K t) ≤ pairedWronskianRatio π →
    subgroupEquiv 3 y₀ → subgroupEquiv 3 y₁ → T ^ 4 * (C.x ^ 5 * C.z) - C.x * C.z ^ 5 = π * S + (T ^ 7 * y₀ + y₁) → ∃ R : KillingFormToSubmoduleCondition K t, R.SrcCompatAevalIffTgtData L ∧
      ∃ y y', R.ValuationCondition 3 y ∧ R.ValuationCondition 3 y' ∧ ∀ v, R.ρ v (j * S) = R.T v ^ 7 * y v + y' v
  rtImpl : ∃ S, pairedWronskianRatio (S ^ 2 - T) < 1
  oneMemPow : ∀ π g d d', addSubgroupLam π → π ≠ 0 → r = π * g → addSubgroupLam d → addSubgroupLam d' → pairedWronskianRatio (g - (d * T ^ 2 + d' * C.z)) < 1 → pairedWronskianRatio g < 1
  powBoundInProof : ∀ π g d d', addSubgroupLam π → π ≠ 0 → s = π * g → addSubgroupLam d → addSubgroupLam d' → pairedWronskianRatio (g - (d * 1 + d' * (C.x * T))) < 1 → pairedWronskianRatio g < 1

namespace subringInProof_4
variable {C : RealDepData K t} {al p q k l r s j : subringInProof_32 K t} (N : subringInProof_4 C al p q k l r s j)
include N
theorem aevalEqCoeff : al ≠ 0 := by rintro rfl; exact C.valueNeZero_38 (by simpa using N.h2.symm)
theorem hasDerivAtGtAeval : pairedWronskianRatio al < 1 := by
  obtain ⟨R, -⟩ := C.red [] trivial
  exact (R.ker _).2 fun v => (N.one R v).2.2.2.2.2.2.2
theorem subgroupEquivEqPow {y m f g : subringInProof_32 K t} (subIffAsIdeal : addSubgroupLam y) (hy : pairedWronskianRatio (al ^ 7) < pairedWronskianRatio y) (hM : p ^ 2 * q ^ 2 - k * l = y * m)
    (hr : al ^ 2 * r = y * f) (hs : al ^ 2 * s = y * g) :
    (∃ u u', subgroupEquiv 3 u ∧ subgroupEquiv 3 u' ∧ ∀ (R : KillingFormToSubmoduleCondition K t) v, R.T v * (R.ρ v m * R.T v ^ 4 +
      R.ρ v f * (R.T v ^ 2 + R.T v ^ 4 * R.ρ v r) + R.ρ v g * (R.T v ^ 4 + R.ρ v s ^ 3 + R.ρ v s)) =
        R.T v ^ 7 * R.ρ v u + R.ρ v u') ∧
    ∃ u u', subgroupEquiv 3 u ∧ subgroupEquiv 3 u' ∧ ∀ (R : KillingFormToSubmoduleCondition K t) v, R.T v * (R.ρ v m * R.T v ^ 4 +
      R.ρ v f * (R.T v ^ 2 + R.ρ v r ^ 3 + R.T v ^ 4 * R.ρ v r) + R.ρ v g * (R.T v ^ 4 + R.ρ v s)) =
        R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  have := N.caImpl; have := N.cp; have := N.isAdicCompleteIdeal; have := N.matrixInProof_23; have := N.cl; have := N.cjImpl; have := C.mvPolynomialInProof_10; have := C.existsIsUnitFactorial
  have lt : pairedWronskianRatio (al ^ 13) < pairedWronskianRatio (al ^ 6 * y) :=
    (congrArg pairedWronskianRatio (by ring)).trans_lt ((N.caImpl.pow 6).up (pow_ne_zero 6 N.aevalEqCoeff) hy)
  have key : ∀ {X S V y₀ y₁ : subringInProof_32 K t}, X = al ^ 6 * y * S + al ^ 13 * V + (T ^ 7 * y₀ + y₁) → subgroupEquiv 3 y₀ → subgroupEquiv 3 y₁ →
      (∃ z z', subgroupEquiv 3 z ∧ subgroupEquiv 3 z' ∧ pairedWronskianRatio (j * X - (T ^ 7 * z + z')) ≤ pairedWronskianRatio (al ^ 13)) →
      ∃ u u', subgroupEquiv 3 u ∧ subgroupEquiv 3 u' ∧ ∀ (R : KillingFormToSubmoduleCondition K t) v, R.ρ v (j * S) = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
    rintro X S V y₀ y₁ rfl g0Impl g1 ⟨z, z', existsIsUnitFactorial, subgroupEquiv_12, h⟩
    exact C.subInProof_6 (π := al ^ 6 * y) (y := z - j * y₀) (y' := z' - j * y₁) (by cn) (by gg) (by gg)
      (((congrArg pairedWronskianRatio (by ring)).trans_le (nonnegativeLeR h (nonnegativeBound _ (j * V)))).trans_lt lt)
  obtain ⟨W, V, e⟩ := powIdentity_364 N.h2 N.ha N.hc hM hr hs
  obtain ⟨W', V', e'⟩ := powIdentity_230 N.h2 N.ha N.hc hM hr hs
  obtain ⟨u, u', isUnitDet_2, hLogMax, h⟩ := key e (by gg) (by gg) (by simpa only [mul_assoc] using N.n1)
  obtain ⟨w, w', subInProof_6, hLocIdentity_35, h'⟩ := key e' (by gg) (by gg) (by simpa only [mul_assoc] using N.n2Impl)
  refine ⟨⟨u, u', isUnitDet_2, hLogMax, fun R v => ?_⟩, w, w', subInProof_6, hLocIdentity_35, fun R v => ?_⟩
  · obtain ⟨b1Impl, b2Impl, -, b4Impl, pointSubmoduleLePow, phiInProof, phiInProof_2, aclInProof⟩ := N.one R v
    have := h R v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [b1Impl, b2Impl, b4Impl, pointSubmoduleLePow, phiInProof, phiInProof_2, aclInProof] at this
    c2 (R.G v).two, this
  · obtain ⟨b1Impl, b2Impl, b3Impl, -, pointSubmoduleLePow, phiInProof, phiInProof_2, aclInProof⟩ := N.one R v
    have := h' R v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [b1Impl, b2Impl, b3Impl, pointSubmoduleLePow, phiInProof, phiInProof_2, aclInProof] at this
    c2 (R.G v).two, this
theorem isWeightedHomogeneousIffFilter (L : List (ℕ × subringInProof_32 K t)) {y m f : subringInProof_32 K t} (hL : L.Forall fun q => subgroupEquiv q.1 q.2) (subIffAsIdeal : addSubgroupLam y)
    (hM : k * q ^ 2 - l * p ^ 2 = y * m) (hr : al ^ 2 = y * f) : ∃ R : KillingFormToSubmoduleCondition K t, R.SrcCompatAevalIffTgtData L ∧
      ∃ z z', R.ValuationCondition 3 z ∧ R.ValuationCondition 3 z' ∧ ∀ v, R.T v * (R.ρ v m * R.T v ^ 4 + R.ρ v f * (R.T v ^ 4 * R.ρ v s +
        R.T v ^ 2 * R.ρ v r + R.T v ^ 4 * R.ρ v r ^ 2 + R.ρ v s ^ 2)) = R.T v ^ 7 * z v + z' v := by
  have := N.caImpl; have := N.cp; have := N.isAdicCompleteIdeal; have := N.matrixInProof_23; have := N.cl; have := C.mvPolynomialInProof_10; have := C.existsIsUnitFactorial
  obtain ⟨W, e⟩ := powIdentity_302 N.h2 N.ha N.hc hM hr
  obtain ⟨R, hR, z, z', existsIsUnitFactorial, subgroupEquiv_12, h⟩ := N.hw L _ _ _ _ hL (by cn)
    ((congrArg pairedWronskianRatio (by linear_combination al ^ 2 * hr - N.h2)).trans_le (nonnegativeBound (al ^ 2 * y) f)) (by gg) (by gg) e
  refine ⟨R, hR, z, z', existsIsUnitFactorial, subgroupEquiv_12, fun v => ?_⟩
  obtain ⟨b1Impl, b2Impl, -, -, pointSubmoduleLePow, phiInProof, phiInProof_2, aclInProof⟩ := N.one R v
  have := h v
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
  rw [b1Impl, b2Impl, pointSubmoduleLePow, phiInProof, phiInProof_2, aclInProof] at this
  c2 (R.G v).two, this
theorem topIdentity {R : KillingFormToSubmoduleCondition K t} (o : R.ValuationCondition 1 fun _ => 1) (addBoundMinpolyIdentity : R.ValuationCondition 1 R.T) {π f g a b d : subringInProof_32 K t} {i : ∀ v, R.κ v}
    (twoInProof_3 : addSubgroupLam π) (h0 : π ≠ 0) (hr : r = π * f) (hs : s = π * g) (caImpl : addSubgroupLam a) (cbImpl : addSubgroupLam b) (cd : addSubgroupLam d)
    (hi : ∀ v, i v ∈ (R.G v).C) (hf : R.ValuationCondition 2 fun v => R.ρ v f) (hg : R.ValuationCondition 2 fun v => R.ρ v g)
    (e1 : ∀ v, R.ρ v f = i v * R.T v ^ 2 + R.ρ v b) (e2 : ∀ v, R.ρ v g = R.ρ v a * R.T v ^ 2 + (i v + R.ρ v d)) :
    pairedWronskianRatio f < 1 ∧ pairedWronskianRatio g < 1 := by
  have hValuationConditionIdentity_3 : R.ValuationCondition 1 fun v => R.T v := addBoundMinpolyIdentity
  obtain ⟨c, cc, hc⟩ := KillingFormToSubmoduleCondition.existsLeTotalMulOne (j := 2) (k := 2) o addBoundMinpolyIdentity hi 0 0
    (KillingFormToSubmoduleCondition.ValuationCondition.congr (y := fun v => R.ρ v g + R.ρ v a * R.T v ^ 2 + R.ρ v d) (by valuationLtOne o) fun v => by c2 (R.G v).two, e2 v)
    (KillingFormToSubmoduleCondition.ValuationCondition.congr (y := fun v => R.ρ v f + R.ρ v b) (by valuationLtOne o) fun v => by c2 (R.G v).two, e1 v)
  refine ⟨N.oneMemPow π f c b twoInProof_3 h0 hr cc cbImpl ((R.ker _).2 fun v => ?_),
    N.powBoundInProof π g (c + d) a twoInProof_3 h0 hs (cc.add cd) caImpl ((R.ker _).2 fun v => ?_)⟩
  · simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
    rw [(N.one R v).2.2.2.2.2.2.1, ← hc v]; linear_combination e1 v
  · simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
    rw [(N.one R v).2.2.2.2.2.1, ← hc v]; linear_combination e2 v
theorem nonnegativeStrictBound_6 : pairedWronskianRatio (al ^ 7) < pairedWronskianRatio (al ^ 2) := (congrArg pairedWronskianRatio (by ring)).trans_lt
  ((N.caImpl.pow 2).valuationStrictBound_2 (pow_ne_zero 2 N.aevalEqCoeff) ((nonnegativeBound al (al ^ 4)).trans_lt N.hasDerivAtGtAeval))
theorem evalGtIdentity : ∃ m, addSubgroupLam m ∧ p ^ 2 * q ^ 2 - k * l = al ^ 2 * m := by
  have := N.cp; have := N.isAdicCompleteIdeal; have := N.matrixInProof_23; have := N.cl
  have countableMvPolynomial : addSubgroupLam (p ^ 2 * q ^ 2 - k * l) := by cn
  obtain ⟨m, hm, cm, -⟩ := (N.caImpl.pow 2).mulIdentity_10 (g := p ^ 2 * q ^ 2 - k * l) (le_of_not_gt fun h => by
    obtain ⟨θ, hθ, -⟩ := countableMvPolynomial.mulIdentity_10 h.le
    have hMulLeMulOfNonnegLeftIdentity_8 := countableMvPolynomial.nonnegativeLtOne ((congrArg pairedWronskianRatio hθ.symm).trans_lt h)
    obtain ⟨⟨u, u', isUnitDet_2, hLogMax, e⟩, -⟩ := N.subgroupEquivEqPow (f := θ * r) (g := θ * s) countableMvPolynomial (N.nonnegativeStrictBound_6.trans h) (mul_one _).symm
      (by linear_combination r * hθ) (by linear_combination s * hθ)
    obtain ⟨R, -, -, hu, hu'⟩ := C.red [(3, u), (3, u')] ⟨isUnitDet_2, hLogMax⟩
    have := e R R.root
    rw [map_mul, map_mul, R.z hMulLeMulOfNonnegLeftIdentity_8, map_one] at this
    exact submoduleCompletion.monoOneLeTwo (R.submoduleMembership_4 R.root) (hu.1 _) (hu'.1 _) (by linear_combination this))
  exact ⟨m, cm countableMvPolynomial, hm⟩
theorem mulMemOfReal [IsAlgClosed K] : pairedWronskianRatio r < 1 ∧ pairedWronskianRatio s < 1 := by
  have := N.cp; have := N.isAdicCompleteIdeal; have := N.matrixInProof_23; have := N.cl
  have continuousGtFderiv : addSubgroupLam (k * q ^ 2 - l * p ^ 2) := by cn
  obtain ⟨m, cm, hm⟩ := N.evalGtIdentity
  obtain ⟨d, hd, cd, -⟩ := (N.caImpl.pow 2).mulIdentity_10 (g := k * q ^ 2 - l * p ^ 2) (le_of_not_gt fun h => by
    obtain ⟨θ, hθ, -⟩ := continuousGtFderiv.mulIdentity_10 h.le
    obtain ⟨R, -, z, z', hz, hz', e⟩ := N.isWeightedHomogeneousIffFilter [] trivial continuousGtFderiv (mul_one _).symm hθ
    have := e R.root
    rw [R.z (continuousGtFderiv.nonnegativeLtOne ((congrArg pairedWronskianRatio hθ.symm).trans_lt h)), map_one] at this
    exact submoduleCompletion.monoOneLeTwo (R.submoduleMembership_4 R.root) (hz.1 _) (hz'.1 _) (by linear_combination this))
  replace cd := cd continuousGtFderiv
  obtain ⟨n, hContinuousIdIdentity, hn⟩ := (cm.intermediateFieldGt cd).pNeNatDegree four_pos
  obtain rfl : m = n ^ 4 + d := by linear_combination -hn
  obtain ⟨⟨u, u', isUnitDet_2, hLogMax, e1⟩, w, w', subInProof_6, hLocIdentity_35, e2⟩ := N.subgroupEquivEqPow (N.caImpl.pow 2) N.nonnegativeStrictBound_6 hm rfl rfl
  obtain ⟨R, ⟨o, addBoundMinpolyIdentity, hr, hs, hu, hu', hw, hw'⟩, z, z', hz, hz', e3Impl⟩ := N.isWeightedHomogeneousIffFilter
    [(2, r), (2, s), (3, u), (3, u'), (3, w), (3, w')] ⟨N.grImpl, N.valuationLtIsAlgebraic, isUnitDet_2, hLogMax, subInProof_6, hLocIdentity_35⟩ (N.caImpl.pow 2) hd (mul_one _).symm
  obtain ⟨S, hS⟩ := N.rtImpl
  replace hr : R.ValuationCondition 2 fun v => R.ρ v r := hr
  replace hs : R.ValuationCondition 2 fun v => R.ρ v s := hs
  replace hu' : R.ValuationCondition 3 fun v => R.ρ v u' := hu'
  replace hw : R.ValuationCondition 3 fun v => R.ρ v w := hw
  have hValuationConditionIdentity_3 : R.ValuationCondition 1 fun v => R.T v := addBoundMinpolyIdentity
  choose i hi a ha b hb f1 f2 f3Impl f4 f5 pairIdentity_2 using fun v => submoduleCompletion.powIdentity_347 (S := R.ρ v S) (f := R.ρ v r) (g := R.ρ v s)
    (u := R.ρ v u) (u' := R.ρ v u') (v := R.ρ v w) (v' := R.ρ v w') (R.submoduleMembership_4 v)
    (by have := R.z hS v; rwa [map_sub, map_pow, sub_eq_zero] at this) (hr.1 v) (hs.1 v) (KillingFormToSubmoduleCondition.comapIdentity hContinuousIdIdentity v) (KillingFormToSubmoduleCondition.comapIdentity cd v)
    (hu.1 v) (hu'.1 v) (hw.1 v) (hw'.1 v) (hz.1 v) (hz'.1 v)
    (by have := e1 R v; rwa [map_add, map_pow] at this) (by have := e2 R v; rwa [map_add, map_pow] at this)
    (by have := e3Impl v; rwa [map_one, one_mul] at this)
  obtain ⟨a', caImpl, singleIdentity⟩ := KillingFormToSubmoduleCondition.existsLeTotalMulOne (j := 6) (k := 9) o addBoundMinpolyIdentity ha 1 2 (KillingFormToSubmoduleCondition.ValuationCondition.congr (by valuationLtOne o) f3Impl)
    (KillingFormToSubmoduleCondition.ValuationCondition.congr (by valuationLtOne o) f4)
  obtain ⟨b', cbImpl, evalIdentity⟩ := KillingFormToSubmoduleCondition.existsLeTotalMulOne (j := 9) (k := 6) o addBoundMinpolyIdentity hb 2 1 (KillingFormToSubmoduleCondition.ValuationCondition.congr (by valuationLtOne o) f5)
    (KillingFormToSubmoduleCondition.ValuationCondition.congr (by valuationLtOne o) pairIdentity_2)
  exact N.topIdentity o addBoundMinpolyIdentity (d := d + a' ^ 2 + b' ^ 2) addSubgroupLam.ackMembership one_ne_zero (one_mul _).symm (one_mul _).symm caImpl cbImpl (by cn) hi hr hs
    (fun v => by rw [← evalIdentity v]; exact f1 v) fun v => by
      rw [map_add, map_add, map_pow, map_pow, ← singleIdentity v, ← evalIdentity v]; linear_combination f2 v
theorem natDegreeNeEval [IsAlgClosed K] : pairedWronskianRatio r ≤ pairedWronskianRatio (al ^ 5) ∧ pairedWronskianRatio s ≤ pairedWronskianRatio (al ^ 5) := by
  obtain ⟨m, cm, hm⟩ := N.evalGtIdentity
  obtain ⟨r1, s1⟩ := N.mulMemOfReal
  obtain ⟨y1Impl, -, e1⟩ := primrecSuccNonneg_4 r s
  obtain ⟨y, subIffAsIdeal, e⟩ := primrecSuccNonneg_4 y1Impl m
  rw [e1] at e
  have b1Impl := ((le_max_left _ _).trans (le_max_left _ _)).trans e.ge
  have b2Impl := ((le_max_right _ _).trans (le_max_left _ _)).trans e.ge
  suffices h : pairedWronskianRatio y ≤ pairedWronskianRatio (al ^ 5) from ⟨b1Impl.trans h, b2Impl.trans h⟩
  refine le_of_not_gt fun h => ?_
  have y0Impl := nonnegativeNeZero ((isOfFinOrderLeSpan _).trans_lt h)
  obtain ⟨f, hf, -, subInProof_11⟩ := subIffAsIdeal.mulIdentity_10 b1Impl
  obtain ⟨g, hg, -, gg'⟩ := subIffAsIdeal.mulIdentity_10 b2Impl
  obtain ⟨n, hn, hContinuousIdIdentity, -⟩ := subIffAsIdeal.mulIdentity_10 ((le_max_right _ _).trans e.ge)
  replace hContinuousIdIdentity := hContinuousIdIdentity cm
  obtain ⟨⟨u, u', isUnitDet_2, hLogMax, e2⟩, -⟩ := N.subgroupEquivEqPow (m := n) (f := f) (g := g) ((N.caImpl.pow 2).mul subIffAsIdeal)
    ((congrArg pairedWronskianRatio (by ring)).trans_lt ((N.caImpl.pow 2).up (pow_ne_zero 2 N.aevalEqCoeff) h)) (by rw [hm, hn, mul_assoc])
    (by linear_combination al ^ 2 * hf) (by linear_combination al ^ 2 * hg)
  obtain ⟨R, o, addBoundMinpolyIdentity, hr, hs, hu, hu'⟩ := C.red [(2, f), (2, g), (3, u), (3, u')] ⟨subInProof_11 _ N.grImpl, gg' _ N.valuationLtIsAlgebraic, isUnitDet_2, hLogMax⟩
  replace hr : R.ValuationCondition 2 fun v => R.ρ v f := hr
  replace hs : R.ValuationCondition 2 fun v => R.ρ v g := hs
  replace hu : R.ValuationCondition 3 fun v => R.ρ v u := hu
  replace hu' : R.ValuationCondition 3 fun v => R.ρ v u' := hu'
  have hValuationConditionIdentity_3 : R.ValuationCondition 1 fun v => R.T v := addBoundMinpolyIdentity
  have e3Impl : ∀ v, R.T v ^ 3 * (R.ρ v n * R.T v ^ 2 + R.ρ v f + R.T v ^ 2 * R.ρ v g) =
      R.T v ^ 7 * R.ρ v u + R.ρ v u' := fun v => by
    have := e2 R v
    rw [R.z r1, R.z s1] at this
    linear_combination this
  choose i hi a ha b hb f1 f2 f3Impl f4 using fun v => submoduleCompletion.powIdentity_288 (f := R.ρ v f) (g := R.ρ v g) (u := R.ρ v u)
    (u' := R.ρ v u') (R.submoduleMembership_4 v) (hr.1 v) (hs.1 v) (KillingFormToSubmoduleCondition.comapIdentity hContinuousIdIdentity v) (hu.1 v) (hu'.1 v) (e3Impl v)
  obtain ⟨a', caImpl, singleIdentity⟩ := KillingFormToSubmoduleCondition.existsLeTotalMulOne (j := 3) (k := 7) o addBoundMinpolyIdentity ha 0 0 (hu.congr fun v => by linear_combination -f3Impl v)
    (KillingFormToSubmoduleCondition.ValuationCondition.congr (y := fun v => R.T v ^ 3 * (R.ρ v n * R.T v ^ 2 + R.ρ v f + R.T v ^ 2 * R.ρ v g) + R.ρ v u')
      (by valuationLtOne o) fun v => by c2 (R.G v).two, e3Impl v + R.T v ^ 7 * f3Impl v)
  obtain ⟨b', cbImpl, evalIdentity⟩ := KillingFormToSubmoduleCondition.existsLeTotalMulOne (j := 4) (k := 3) o addBoundMinpolyIdentity hb 0 0
    (KillingFormToSubmoduleCondition.ValuationCondition.congr (y := fun v => R.ρ v n * R.T v ^ 2 + R.ρ v f + R.T v ^ 2 * R.ρ v g + R.ρ v a' * R.T v ^ 4)
      (by valuationLtOne o) fun v => by c2 (R.G v).two, f1 v + R.T v ^ 2 * f2 v + R.T v ^ 4 * singleIdentity v)
    (hu'.congr fun v => by linear_combination -f4 v)
  obtain ⟨c1, c3Impl⟩ := N.topIdentity o addBoundMinpolyIdentity subIffAsIdeal y0Impl hf hg caImpl cbImpl hContinuousIdIdentity hi hr hs (fun v => by rw [← evalIdentity v]; exact f1 v)
    fun v => by rw [← singleIdentity v]; exact f2 v
  have ofNatCond := e3Impl R.root
  rw [R.z c1, R.z c3Impl] at ofNatCond
  have z0 : (R.G R.root).H (R.T R.root) 3 0 := (submoduleCompletion.H.comapIdentity (zero_mem _)).mono (by decide)
  have ofNatCond_2 := R.hOneStrictBound _ hContinuousIdIdentity _ (submoduleCompletion.submoduleEqM (R.submoduleMembership_4 R.root) (KillingFormToSubmoduleCondition.comapIdentity hContinuousIdIdentity _) (hu.1 _) (hu'.1 _) z0 z0 (by linear_combination ofNatCond)).1
  exact (max_lt (max_lt ((congrArg pairedWronskianRatio hf).trans_lt (subIffAsIdeal.valuationStrictBound_2 y0Impl c1)) ((congrArg pairedWronskianRatio hg).trans_lt (subIffAsIdeal.valuationStrictBound_2 y0Impl c3Impl)))
    ((congrArg pairedWronskianRatio hn).trans_lt (subIffAsIdeal.valuationStrictBound_2 y0Impl ofNatCond_2))).ne e.symm
end subringInProof_4

end Arithmetic.TwoAdicEighthPowers
