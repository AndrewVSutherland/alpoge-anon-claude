import Mathlib
import P.EllipticTranscendence.PeriodLattices.ExistsMulMemOfAlgebraMapMemMap
import P.EllipticTranscendence.IsogenyEstimates.SubmodulePointSubmodule2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory

open Polynomial WeierstrassCurve.Affine IsogenyEstimates.TranscendenceMethod.U

noncomputable section

theorem isAlgebraicPointSubmodule_2 (l : ℂ) (hl : IsAlgebraic ℚ l) (hAlgebraMapNeZero : l ≠ 0) (hl1Impl : l ≠ 1)
    (T : (weierstrassCurveSubmodule l).toAffine.Point) (n : ℕ) (hn : 0 < n) (hT : n • T = 0) (hT0Impl : T ≠ 0) :
    IsAlgebraic ℚ (pointSubmodule T) := by
  by_contra hx
  set R : Subring ℂ := (integralClosure ℚ ℂ).toSubring with hR
  have hxR : pointSubmodule T ∉ R := by
    intro hm
    exact hx (isAlgebraic_iff_isIntegral.mpr hm)
  obtain ⟨V, hVarsSubsetV, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxR
  have hDepEqAlgebraMap : l ∈ V := hVarsSubsetV (show l ∈ integralClosure ℚ ℂ from isAlgebraic_iff_isIntegral.mp hl)
  have hnR : ((n : ℂ)) ∈ V := hVarsSubsetV (show (n : ℂ) ∈ integralClosure ℚ ℂ from
    (integralClosure ℚ ℂ).natCast_mem n)
  have hn0Impl : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hValuationIdentityEqInvAnti : ((n : ℂ))⁻¹ ∈ V := hVarsSubsetV (show ((n : ℂ))⁻¹ ∈ integralClosure ℚ ℂ by
    have : ((n : ℂ))⁻¹ = algebraMap ℚ ℂ ((n : ℚ)⁻¹) := by simp
    rw [this]; exact (integralClosure ℚ ℂ).algebraMap_mem _)
  let u : Vˣ := ⟨⟨n, hnR⟩, ⟨_, hValuationIdentityEqInvAnti⟩, by ext; simp [hn0Impl], by ext; simp [hn0Impl]⟩
  have submoduleZMod_125 : V.valuation (n : ℂ) = 1 := V.valuation_unit u
  have hvl : V.valuation l ≤ 1 := (V.valuation_le_one_iff l).mpr hDepEqAlgebraMap
  have h := IsogenyEstimates.C.submodulePointSubmodule ℂ V.ValueGroup V.valuation l hAlgebraMapNeZero hl1Impl T n hn hT hT0Impl
  rw [submoduleZMod_125, one_pow, mul_one, max_eq_left hvl] at h
  exact hxV ((V.valuation_le_one_iff _).mp h)

section NodalReduction

variable (l r s m : ℂ)

theorem inlConditionMemPow (x1 x2Impl powBoundInProof_2 ε L c : ℂ)
    (hQ : ∀ t, (L * t + c) ^ 2 - (t - r) ^ 2 * (t - s) = -((t - x1) * (t - x2Impl) * (t - powBoundInProof_2)))
    (hm : m ^ 2 = r - s) (hε : ε ^ 2 = m ^ 2) :
    (L * x1 + c - ε * (x1 - r)) * (L * x2Impl + c - ε * (x2Impl - r)) * (L * powBoundInProof_2 + c - ε * (powBoundInProof_2 - r)) =
      (L * r + c) ^ 3 := by
  by_cases hα : L - ε = 0
  · have hL : L = ε := by linear_combination hα
    rw [hL]; ring
  · obtain ⟨α, hα'⟩ : ∃ α, α = L - ε := ⟨_, rfl⟩
    have hα0 : α ≠ 0 := by rw [hα']; exact hα
    obtain ⟨t0, ht0Impl⟩ : ∃ t0, t0 = -(c + ε * r) / α := ⟨_, rfl⟩
    have hc : c = -α * t0 - ε * r := by rw [ht0Impl]; field_simp; ring
    have hL : L = α + ε := by rw [hα']; ring
    subst hc hL
    have h0 := hQ t0
    have key : (t0 - x1) * (t0 - x2Impl) * (t0 - powBoundInProof_2) = (t0 - r) ^ 3 := by
      linear_combination h0 - (t0 - r) ^ 2 * hε - (t0 - r) ^ 2 * hm
    linear_combination (-α ^ 3) * key

variable (hf3Impl : ∀ x : ℂ, x ^ 3 + arrIdentity l * x ^ 2 + l * x = (x - r) ^ 2 * (x - s))
  (hd : 3 * r ^ 2 + 2 * arrIdentity l * r + l = 0) (hm : m ^ 2 = r - s)

include hf3Impl in
theorem setoidIdentity_16 {x y : ℂ} (h : (weierstrassCurveSubmodule l).toAffine.Equation x y) : y ^ 2 = (x - r) ^ 2 * (x - s) := by
  rw [equation_iff] at h
  simp only [weierstrassCurveSubmodule] at h
  rw [← hf3Impl]; linear_combination h

include hf3Impl hd hm in
theorem addNeZero_29 {x y : ℂ} (h : (weierstrassCurveSubmodule l).toAffine.Nonsingular x y) (ε : ℂ) (hε : ε ^ 2 = m ^ 2) :
    y + ε * (x - r) ≠ 0 := by
  intro h0
  have he := setoidIdentity_16 l r s hf3Impl h.1
  have hy : y = -ε * (x - r) := by linear_combination h0
  rw [hy] at he
  have hx3 : (x - r) ^ 3 = 0 := by linear_combination (-1 : ℂ) * he + (x - r) ^ 2 * hε + (x - r) ^ 2 * hm
  have hx : x = r := by have := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp hx3; linear_combination this
  rw [hx, sub_self, mul_zero] at hy
  rw [hx, hy] at h
  have := (mulEqPow_26 l r h).2
  apply this
  simp only [arrIdentity] at hd
  linear_combination hd

def toAffinePoint_37 : (weierstrassCurveSubmodule l).toAffine.Point → ℂ
  | .zero => 1
  | .some x y _ => (y - m * (x - r)) / (y + m * (x - r))

include hf3Impl hd hm in
theorem mulEqSubringIdentity (P Q : (weierstrassCurveSubmodule l).toAffine.Point) :
    toAffinePoint_37 l r m (P + Q) = toAffinePoint_37 l r m P * toAffinePoint_37 l r m Q := by
  have hm' : (-m) ^ 2 = m ^ 2 := by ring
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · show toAffinePoint_37 l r m (0 + Q) = toAffinePoint_37 l r m 0 * toAffinePoint_37 l r m Q
    rw [zero_add]; show _ = 1 * _; rw [one_mul]
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · show toAffinePoint_37 l r m (_ + 0) = _ * toAffinePoint_37 l r m 0
    rw [add_zero]; show _ = _ * 1; rw [mul_one]
  have d1 := addNeZero_29 l r s m hf3Impl hd hm h₁ m rfl
  have n1 := addNeZero_29 l r s m hf3Impl hd hm h₁ (-m) hm'
  have d2 := addNeZero_29 l r s m hf3Impl hd hm h₂ m rfl
  have n2Impl := addNeZero_29 l r s m hf3Impl hd hm h₂ (-m) hm'
  by_cases hxy : x₁ = x₂ ∧ y₁ = (weierstrassCurveSubmodule l).toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]
    obtain ⟨rfl, hy⟩ := hxy
    simp only [negY, weierstrassCurveSubmodule, zero_mul, sub_zero] at hy
    subst hy
    simp only [toAffinePoint_37]
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero d1 d2)]
    ring
  · rw [Point.add_some hxy]
    have h3 := nonsingular_add h₁ h₂ hxy
    have d3 := addNeZero_29 l r s m hf3Impl hd hm h3 m rfl
    have toNNRealSubmodule := addNeZero_29 l r s m hf3Impl hd hm h3 (-m) hm'
    have hQ := fun t => congrArg (Polynomial.eval t) (addPolynomial_slope h₁.1 h₂.1 hxy)
    have hy2 : y₂ = (weierstrassCurveSubmodule l).toAffine.slope x₁ x₂ y₁ y₂ * (x₂ - x₁) + y₁ := by
      by_cases hx : x₁ = x₂
      · have hy : y₁ ≠ (weierstrassCurveSubmodule l).toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
        have := Y_eq_of_Y_ne h₁.1 h₂.1 hx hy
        rw [← hx, ← this]; ring
      · rw [slope_of_X_ne hx]
        have : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
        field_simp; ring
    simp only [toAffinePoint_37]
    generalize (weierstrassCurveSubmodule l).toAffine.slope x₁ x₂ y₁ y₂ = L at d3 toNNRealSubmodule hQ hy2 ⊢
    have hy3Impl : (weierstrassCurveSubmodule l).toAffine.addY x₁ x₂ y₁ L =
        -(L * ((weierstrassCurveSubmodule l).toAffine.addX x₁ x₂ L - x₁) + y₁) := by
      simp only [addY, negY, negAddY]
      simp only [weierstrassCurveSubmodule]; ring
    rw [hy3Impl] at d3 toNNRealSubmodule ⊢
    generalize (weierstrassCurveSubmodule l).toAffine.addX x₁ x₂ L = x₃ at d3 toNNRealSubmodule hQ ⊢
    have hQ' : ∀ t, (L * t + (y₁ - L * x₁)) ^ 2 - (t - r) ^ 2 * (t - s) =
        -((t - x₁) * (t - x₂) * (t - x₃)) := by
      intro t
      have := hQ t
      simp only [addPolynomial_eq, Cubic.toPoly, weierstrassCurveSubmodule, eval_neg, eval_add, eval_mul, eval_pow,
        eval_C, eval_X, eval_sub] at this
      rw [← hf3Impl]
      linear_combination this
    have Pm := inlConditionMemPow r s m x₁ x₂ x₃ m L (y₁ - L * x₁) hQ' hm rfl
    have PpImpl := inlConditionMemPow r s m x₁ x₂ x₃ (-m) L (y₁ - L * x₁) hQ' hm hm'
    rw [div_mul_div_comm, div_eq_div_iff d3 (mul_ne_zero d1 d2), hy2]
    linear_combination Pm - PpImpl

include hf3Impl hd hm in
theorem powIdentity_859 (P : (weierstrassCurveSubmodule l).toAffine.Point) (n : ℕ) :
    toAffinePoint_37 l r m (n • P) = toAffinePoint_37 l r m P ^ n := by
  induction n with
  | zero => simp [toAffinePoint_37]
  | succ k ih => rw [succ_nsmul, mulEqSubringIdentity l r s m hf3Impl hd hm, ih, pow_succ]

include hf3Impl hd hm in
theorem isAlgebraicInProof_110 (hm0 : m ≠ 0) (charZeroSubEqZero : IsAlgebraic ℚ m) (hsa : IsAlgebraic ℚ s)
    (isAlgebraicInProof_152 : IsAlgebraic ℚ r)
    (x y : ℂ) (h : (weierstrassCurveSubmodule l).toAffine.Nonsingular x y)
    (hT : addOrderOf (Point.some x y h : (weierstrassCurveSubmodule l).toAffine.Point) ≠ 0) :
    IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y := by
  set n := addOrderOf (Point.some x y h : (weierstrassCurveSubmodule l).toAffine.Point)
  have hn : 0 < n := Nat.pos_of_ne_zero hT
  have hLogBound_39 := addOrderOf_nsmul_eq_zero (Point.some x y h : (weierstrassCurveSubmodule l).toAffine.Point)
  have hc := powIdentity_859 l r s m hf3Impl hd hm (Point.some x y h) n
  rw [hLogBound_39] at hc
  simp only [toAffinePoint_37] at hc
  set u := (y - m * (x - r)) / (y + m * (x - r)) with hu
  have hd1Impl := addNeZero_29 l r s m hf3Impl hd hm h m rfl
  have hn1 := addNeZero_29 l r s m hf3Impl hd hm h (-m) (by ring)
  have hua : IsAlgebraic ℚ u := by
    refine ⟨X ^ n - C 1, X_pow_sub_C_ne_zero hn 1, ?_⟩
    simp [← hc]
  have he := setoidIdentity_16 l r s hf3Impl h.1
  have hX : x - r ≠ 0 := by
    intro h0
    rw [h0] at hd1Impl he
    have : y = 0 := by simpa using he
    apply hd1Impl; rw [this]; ring
  set t := y / (x - r) with ht
  have hu1 : u ≠ 1 := by
    intro h1
    rw [hu, div_eq_one_iff_eq hd1Impl] at h1
    apply hm0
    have : 2 * m * (x - r) = 0 := by linear_combination -h1
    rcases mul_eq_zero.mp this with h2 | h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · norm_num at h3
      · exact h3
    · exact absurd h2 hX
  have htu : t = m * (1 + u) / (1 - u) := by
    generalize hD : y + m * (x - r) = D at hd1Impl hu
    have e1 : 1 - u = (2 * m * (x - r)) / D := by
      rw [hu, eq_div_iff hd1Impl, sub_mul, div_mul_cancel₀ _ hd1Impl, one_mul, ← hD]; ring
    have e2 : 1 + u = (2 * y) / D := by
      rw [hu, eq_div_iff hd1Impl, add_mul, div_mul_cancel₀ _ hd1Impl, one_mul, ← hD]; ring
    rw [e1, e2, ht]
    field_simp
  have hxt : x = t ^ 2 + s := by
    rw [ht, div_pow, he]
    field_simp
    ring
  have hytImpl : y = t * (x - r) := by rw [ht]; field_simp
  have mem : ∀ z : ℂ, IsAlgebraic ℚ z ↔ z ∈ algebraicClosure ℚ ℂ := fun z =>
    (mem_algebraicClosure_iff).symm
  have addBoundCls : t ∈ algebraicClosure ℚ ℂ := by
    rw [htu]
    have hu' := (mem u).mp hua
    have hm' := (mem m).mp charZeroSubEqZero
    exact div_mem (mul_mem hm' (add_mem (one_mem _) hu')) (sub_mem (one_mem _) hu')
  have hxa : x ∈ algebraicClosure ℚ ℂ := by
    rw [hxt]; exact add_mem (pow_mem addBoundCls 2) ((mem s).mp hsa)
  have hra : r ∈ algebraicClosure ℚ ℂ := (mem r).mp isAlgebraicInProof_152
  refine ⟨(mem x).mpr hxa, (mem y).mpr ?_⟩
  rw [hytImpl]; exact mul_mem addBoundCls (sub_mem hxa hra)

end NodalReduction

end

end IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory

namespace IsogenyEstimates.TranscendenceMethod

open Polynomial WeierstrassCurve.Affine IsogenyEstimates.TranscendenceMethod.U IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory

theorem memIsAlgebraic : IsogenyEstimates.TranscendenceMethod.U.IsAlgebraicToAffineCondition := by
  intro l hl x y h hT
  have mem : ∀ z : ℂ, IsAlgebraic ℚ z ↔ z ∈ algebraicClosure ℚ ℂ := fun z =>
    (mem_algebraicClosure_iff).symm
  have detIdentity_6 : IsAlgebraic ℚ (1 : ℂ) := isAlgebraic_one
  have aevalEqZero_6 : IsAlgebraic ℚ (0 : ℂ) := isAlgebraic_zero
  by_cases hAlgebraMapNeZero : l = 0
  · subst hAlgebraMapNeZero
    have hI : IsAlgebraic ℚ Complex.I :=
      ⟨X ^ 2 + C 1, X_pow_add_C_ne_zero (by norm_num) 1, by simp [Complex.I_sq]⟩
    exact isAlgebraicInProof_110 0 0 1 Complex.I (fun z => by simp only [arrIdentity]; ring) (by simp [arrIdentity])
      (by rw [Complex.I_sq]; ring) Complex.I_ne_zero hI detIdentity_6 aevalEqZero_6 x y h hT
  by_cases hl1Impl : l = 1
  · subst hl1Impl
    exact isAlgebraicInProof_110 1 1 0 1 (fun z => by simp only [arrIdentity]; ring) (by simp only [arrIdentity]; norm_num)
      (by norm_num) one_ne_zero detIdentity_6 aevalEqZero_6 detIdentity_6 x y h hT
  have hn : 0 < addOrderOf (Point.some x y h : (weierstrassCurveSubmodule l).toAffine.Point) := Nat.pos_of_ne_zero hT
  have hx := isAlgebraicPointSubmodule_2 l hl hAlgebraMapNeZero hl1Impl (Point.some x y h) _ hn
    (addOrderOf_nsmul_eq_zero _) (by simp)
  change IsAlgebraic ℚ x at hx
  refine ⟨hx, ?_⟩
  have he := h.1
  rw [equation_iff] at he
  simp only [weierstrassCurveSubmodule] at he
  have hy2 : y ^ 2 ∈ algebraicClosure ℚ ℂ := by
    have e : y ^ 2 = x ^ 3 + arrIdentity l * x ^ 2 + l * x := by linear_combination he
    have hxA := (mem x).mp hx
    have hlAImpl := (mem l).mp hl
    have ha2Impl : arrIdentity l ∈ algebraicClosure ℚ ℂ := by
      simp only [arrIdentity]; exact neg_mem (add_mem (one_mem _) hlAImpl)
    rw [e]
    exact add_mem (add_mem (pow_mem hxA 3) (mul_mem ha2Impl (pow_mem hxA 2))) (mul_mem hlAImpl hxA)
  exact IsAlgebraic.of_pow (n := 2) (by norm_num) ((mem _).mpr hy2)

end IsogenyEstimates.TranscendenceMethod
