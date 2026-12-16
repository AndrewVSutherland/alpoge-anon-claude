import P.DiophantineApplications.TwoAdicOcticApproximation.ForallSpeed

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

section
variable {B : Type} [CommRing B]
theorem powIdentity_850 (m u a d t : B) (h : 2 = m ^ 4 * u) : ∃ r, ((t + m * (a + d)) ^ 4 + 1 - t ^ 4 - (1 + m * a) ^ 4) *
    ((1 + m * a) ^ 4 - 1) + ((t + m * (a + d)) ^ 4 - t ^ 4) * t ^ 4 - ((1 + m * a) ^ 4 - 1) =
    m ^ 4 * (a * (1 + t) + d * (t + m * a)) ^ 4 + 2 * m ^ 2 * r :=
  ⟨-11*a^2 + m*(-26*a^3 + m*(-35*a^4 + m*(a*(a*(a*(a*(-26*a + 6*d) + 12*d^2) + 8*d^3) + 2*d^4) +
    m*(a^2*(a*(a*(a*(-11*a + 12*d) + 15*d^2) + 12*d^3) + 3*d^4) + m*(a^5*m*(a*(2*a*d + 3*d^2) + 2*d^3) +
    a^3*t*(a^2*(a*(2*a + 6*d) + 6*d^2) - 2*d^4) + a^3*(a*(a*(a*(-2*a + 8*d) + 12*d^2) + 6*d^3) +
    2*d^4)) + t*(a^3*(a*(a*(8*a + 24*d) + 18*d^2) + 2*d^3) + a^2*t*(a*(a^2*(3*a + 6*d) - 6*d^3) - 3*d^4))) +
    t*(a^2*(a*(a*(12*a + 30*d) + 30*d^2) + 12*d^3) + t*(a^2*(a^2*(12*a + 18*d) - 6*d^3) + a*t*(a*(a*(2*a^2 - 6*d^2) - 6*d^3) - 2*d^4)))) +
    t*(a*(a*(a*(6*a + 22*d) + 24*d^2) + 8*d^3) + t*(a^2*(a*(15*a + 30*d) + 15*d^2) + a*t*(a*(a*(6*a +
    2*d) - 6*d^2) - 2*d^3)))) + t^2*(a*(a*(12*a + 24*d) + 12*d^2) + t*(a^2*(12*a + 12*d) + t^2*(a*(a*(2*a +
    6*d) + 6*d^2) + 2*d^3)))) + t^3*(a*(8*a + 8*d) + t^3*(a*(3*a + 6*d) + 3*d^2)) +
    m ^ 3 * u * (a*t^7 - a + d*t^7), by linear_combination 2 * m * (a*t^7 - a + d*t^7) * h⟩
theorem powIdentity_215 (m u a d t : B) (h : 2 = m ^ 4 * u) : ∃ r, (t + m * (a + d)) ^ 4 + 1 - t ^ 4 - (1 + m * a) ^ 4 =
    m ^ 4 * d ^ 4 + 2 * m ^ 2 * r :=
  ⟨-3*a^2 + m*(-2*a^3 + a*m*(a*(2*a*d + 3*d^2) + 2*d^3) + t*(a*(a*(2*a + 6*d) + 6*d^2) + 2*d^3)) +
    t^2*(a*(3*a + 6*d) + 3*d^2) +
    m ^ 3 * u * (a*t^3 - a + d*t^3), by linear_combination 2 * m * (a*t^3 - a + d*t^3) * h⟩
theorem powIdentity_265 (m u a : B) (h : 2 = m ^ 4 * u) : ∃ r, (1 + m * a) ^ 8 - 1 = m ^ 8 * (a ^ 8 + u * a ^ 4 + u ^ 2 * m ^ 2 * r) :=
  ⟨7*a^2 + m*(14*a^3 + m*(17*a^4 + m*(14*a^5 + m*(2*a^7*m + 7*a^6)))) + m ^ 3 * u * a, by
    linear_combination (4 * m * a + m ^ 4 * a ^ 4 + (2 + m ^ 4 * u) * m ^ 2 *
      (7*a^2 + m*(14*a^3 + m*(17*a^4 + m*(14*a^5 + m*(2*a^7*m + 7*a^6)))) + m ^ 3 * u * a)) * h⟩
theorem powIdentity_377 (x y : B) : ∃ r, (x + y) ^ 8 = x ^ 8 + y ^ 8 + 2 * y * r := ⟨4*x^7 + 14*x^6*y + 28*x^5*y^2 + 35*x^4*y^3 + 28*x^3*y^4 + 14*x^2*y^5 + 4*x*y^6, by ring⟩
theorem powIdentity_341 (x y : B) : ∃ r, (x + y) ^ 8 = x ^ 8 + y ^ 8 + 2 * x ^ 4 * y ^ 4 + 4 * r := ⟨2*x^7*y + 7*x^6*y^2 + 14*x^5*y^3 + 17*x^4*y^4 + 14*x^3*y^5 + 7*x^2*y^6 + 2*x*y^7, by ring⟩
end

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [ValuationTacticClass K t]
local notation "A" => subringInProof_32 K t
local notation "T" => sumIffAeval K t

structure matrixInProof_2 (C : RealDepData K t) (μ φ a δ : A) : Prop where
  twoInProof : addSubgroupLam μ
  twoInProof_2 : addSubgroupLam φ
  ga : subgroupEquiv 1 a
  subgroupEquiv_13 : subgroupEquiv 1 δ
  hz : C.z = 1 + μ * a
  hx : C.x = T + μ * (a + φ * δ)
  two : 2 = μ ^ 4 * φ ^ 8

variable {C : RealDepData K t} {μ φ a δ : subringInProof_32 K t}
theorem RealDepData.cardInProof_30 (C : RealDepData K t) {u d : A} (h : 2 = μ ^ 4 * u) (hz : C.z = 1 + μ * a) (hx : C.x = T + μ * (a + d)) :
    ∃ r, d ^ 8 = u * (u * μ ^ 2 * r - (a * (1 + T) + d * (T + μ * a)) ^ 4) := by
  obtain ⟨r, hr⟩ := powIdentity_850 μ u a d T h
  obtain ⟨r', hr'⟩ := powIdentity_215 μ u a d T h
  rw [← hz, ← hx] at hr hr'
  have m0 : μ ≠ 0 := by rintro rfl; exact C.valueNeZero_38 (by simpa using h)
  refine ⟨-r - μ ^ 4 * d ^ 4 * r' - μ ^ 2 * r' ^ 2, mul_left_cancel₀ (pow_ne_zero 8 m0) ?_⟩
  generalize a * (1 + T) + d * (T + μ * a) = q at hr ⊢
  linear_combination C.eq - 2 * hr - (C.x ^ 4 + 1 - T ^ 4 - C.z ^ 4 + μ ^ 4 * d ^ 4 + 2 * μ ^ 2 * r') * hr' -
    (μ ^ 4 * q ^ 4 + (2 + μ ^ 4 * u) * μ ^ 2 * (r + μ ^ 4 * d ^ 4 * r' + μ ^ 2 * r' ^ 2)) * h
theorem RealDepData.dNotMemAdjoin [IsAlgClosed K] (C : RealDepData K t) (twoInProof : addSubgroupLam μ) (h : pairedWronskianRatio (2 : A) ≤ pairedWronskianRatio (μ ^ 4)) (hz : pairedWronskianRatio (C.z - 1) ≤ pairedWronskianRatio μ)
    (hx : pairedWronskianRatio (C.x - T) ≤ pairedWronskianRatio μ) : ∃ φ a δ, matrixInProof_2 C μ φ a δ := by
  have mvPolynomialInProof_10 := C.mvPolynomialInProof_10
  have existsIsUnitFactorial := C.existsIsUnitFactorial
  obtain ⟨u, hu, isUnitComap, -⟩ := (twoInProof.pow 4).mulIdentity_10 h
  obtain ⟨φ, twoInProof_2, rfl⟩ := (isUnitComap (addSubgroupLam.contDiffAtEqFderiv_2 2)).pNeNatDegree (n := 8) (by norm_num)
  obtain ⟨a, ha, -, ga⟩ := twoInProof.mulIdentity_10 hz
  obtain ⟨d, hd, -, valuationLtOne⟩ := twoInProof.mulIdentity_10 (nonnegativeLeR hx hz)
  have e1 : C.z = 1 + μ * a := by linear_combination ha
  have e2 : C.x = T + μ * (a + d) := by linear_combination ha + hd
  obtain ⟨r, hr⟩ := C.cardInProof_30 hu e1 e2
  obtain ⟨δ, rfl, -, subgroupEquiv_13⟩ := twoInProof_2.mulIdentity_10 (g := d) (le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (isOfFinOrderLeSpan _) (by
    rw [← primrecSuccNonneg_2, ← primrecSuccNonneg_2, hr]; exact nonnegativeBound _ _))
  exact ⟨φ, a, δ, twoInProof, twoInProof_2, ga 1 (by gg), subgroupEquiv_13 1 (valuationLtOne 1 (by gg)), e1, e2, hu⟩
namespace matrixInProof_2
variable (N : matrixInProof_2 C μ φ a δ)
include N
theorem valueNeZero_2 : μ ≠ 0 := by rintro rfl; exact C.valueNeZero_38 (by simpa using N.two)
theorem toOverBaseChange : φ ≠ 0 := by rintro rfl; exact C.valueNeZero_38 (by simpa using N.two)
theorem distBound_4 : ∃ r, (δ ^ 2 - (a * (1 + T) + φ * δ * (T + μ * a))) ^ 4 = φ ^ 8 * μ ^ 2 * r := by
  obtain ⟨r, hr⟩ := C.cardInProof_30 N.two N.hz N.hx
  generalize a * (1 + T) + φ * δ * (T + μ * a) = q at hr ⊢
  rw [mul_pow] at hr
  have := mul_left_cancel₀ (pow_ne_zero 8 N.toOverBaseChange) hr
  exact ⟨r + μ ^ 2 * (-2 * δ ^ 6 * q + 3 * δ ^ 4 * q ^ 2 - 2 * δ ^ 2 * q ^ 3), by
    linear_combination this + (-2 * δ ^ 6 * q + 3 * δ ^ 4 * q ^ 2 - 2 * δ ^ 2 * q ^ 3) * N.two⟩
theorem up (n : ℕ) {f g : A} (h : pairedWronskianRatio f < pairedWronskianRatio g) : pairedWronskianRatio (μ ^ n * f) < pairedWronskianRatio (μ ^ n * g) := by
  rw [(N.twoInProof.pow n).primrecSuccNonneg_3, (N.twoInProof.pow n).primrecSuccNonneg_3]
  exact mul_lt_mul_of_pos_left h (nonnegativePos (pow_ne_zero n N.valueNeZero_2))
theorem affineHeightGt (L : List (ℕ × A)) {π s y₀ y₁ : A} (hL : L.Forall fun q => subgroupEquiv q.1 q.2) (twoInProof_3 : addSubgroupLam π)
    (h1 : pairedWronskianRatio (φ ^ 8 * μ ^ 2) < pairedWronskianRatio π) (g₀ : subgroupEquiv 3 y₀) (g₁ : subgroupEquiv 3 y₁)
    (h : pairedWronskianRatio ((a * (1 + T) + φ * δ * (T + μ * a)) ^ 4 * C.p - π * s - T ^ 7 * y₀ - y₁) < pairedWronskianRatio π) :
    ∃ R : KillingFormToSubmoduleCondition K t, R.SrcCompatAevalIffTgtData L ∧ ∃ y y', R.ValuationCondition 3 y ∧ R.ValuationCondition 3 y' ∧ ∀ v, R.ρ v s = R.T v ^ 7 * y v + y' v := by
  have twoInProof := N.twoInProof
  obtain ⟨r, hr⟩ := powIdentity_850 μ _ a (φ * δ) T N.two
  rw [← N.hz, ← N.hx] at hr
  have e : 2 * μ ^ 2 = μ ^ 4 * (φ ^ 8 * μ ^ 2) := by linear_combination μ ^ 2 * N.two
  refine C.subInProof L μ (μ ^ 4 * π) s (μ ^ 4 * y₀) (μ ^ 4 * y₁) hL (by cn) ((congrArg pairedWronskianRatio N.two).le.trans (nonnegativeBound _ _))
    (by rw [N.hz, add_sub_cancel_left]; exact nonnegativeBound _ _) (by rw [N.hx, add_sub_cancel_left]; exact nonnegativeBound _ _)
    ((congrArg pairedWronskianRatio e).trans_lt (N.up 4 h1)) (by gg) (by gg) ?_
  exact (congrArg pairedWronskianRatio (by rw [g0Impl, hr, e]; ring)).trans_lt (N.up 4 (nonnegativeLtR h ((nonnegativeBound _ (r * C.p)).trans_lt h1)))
theorem logMax_2 {π s y y' : A} (twoInProof_3 : addSubgroupLam π) (h1 : pairedWronskianRatio (φ ^ 16 * μ ^ 2) < pairedWronskianRatio π) (hy : subgroupEquiv 3 y) (hy' : subgroupEquiv 3 y')
    (h : pairedWronskianRatio ((a ^ 8 + φ ^ 8 * a ^ 4) * C.p - π * s - T ^ 7 * y - y') < pairedWronskianRatio π) :
    ∃ u u', subgroupEquiv 3 u ∧ subgroupEquiv 3 u' ∧ ∀ (R : KillingFormToSubmoduleCondition K t) v, R.ρ v s = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  have twoInProof := N.twoInProof
  obtain ⟨r, hr⟩ := powIdentity_265 μ _ a N.two
  rw [← N.hz] at hr
  refine C.logMax_2 (π := μ ^ 8 * π) (y := μ ^ 8 * y) (y' := μ ^ 8 * y') (by cn) (by gg) (by gg) ?_
  exact (congrArg pairedWronskianRatio (by rw [hr]; ring)).trans_lt (N.up 8 (nonnegativeLtR h ((nonnegativeBound _ (r * C.p)).trans_lt h1)))
end matrixInProof_2

end Arithmetic.TwoAdicEighthPowers
