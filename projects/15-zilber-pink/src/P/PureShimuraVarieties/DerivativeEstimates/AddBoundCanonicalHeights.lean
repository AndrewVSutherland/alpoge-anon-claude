import P.PureShimuraVarieties.DerivativeEstimates.BijAddSubmonoid
import P.PureShimuraVarieties.DerivativeEstimates.OneLeCastGt
import P.PureShimuraVarieties.DerivativeEstimates.LinearIndependentEqInl
import P.PureShimuraVarieties.DerivativeEstimates.BijPowLePowOfLeOne
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.InvariantKernel.onePoint_31
open Matrix Complex Filter Topology PureShimura.AutomorphicForms.P
open PureShimura.AutomorphicForms (adjoinEqA BasisAevalIdentityCondition idealInProof cardEqT)
open PureShimura.MonodromyFramework.AlgImpl (canonicalHeightsMulNonneg)
open W (IsStarProjectionCondition subgroupRingAut matrixInProof_6)
variable {D : Dt}

theorem arithmeticActionIff {Γ : Subgroup (memPts D.n)} {k : ℕ} {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} : mvPowerSeries_2 D Γ 1 k f ↔ f ∈ D.castGtDet ∧
    ∀ γ ∈ Γ, ∀ y ∈ D.X, f (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ k * f y := by
  have : subgroupRingAut D (matrixInProof_6 1) = D.X := Set.sep_eq_self_iff_mem_true.2 fun y _ => (congrArg (· *ᵥ y) L.matrixEqOne).trans (one_mulVec y)
  simp only [mvPowerSeries_2, distLeAdd, this, mul_one, one_mul, forall_const]
  rfl
theorem arithmeticActionLeNorm_2 (cn : BasisAevalIdentityCondition) (a : D.IsCompactIndLinearIndependentYData) {ψ : MatrixMvPolynomialCondition D.n ℝ → ℂ} {k : ℕ} {S : ℝ} (h : ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) →
    ‖val ψ k x (a.subringExt fun j => I * t j)‖ ≤ S) : ∀ᶠ n : ℕ in atTop, ∀ y ∈ D.X, ∀ γ, ArithmeticActionCondition_2 D.L D.y₀ γ → arithmeticAction γ y ∈ a.set →
      ‖ψ (arithmeticAction γ y)‖ ≤ n * (1 + ‖y‖) ^ n := by
  obtain ⟨B, b, constantZeroImpl, hB⟩ := AutomorphicForms.Y.castGtNonneg a cn
  obtain ⟨C₁, C1, h1⟩ := Z.idealMvPolynomial_2.trdegEqCardinal a
  obtain ⟨C₂, h2⟩ := Z.submonoidCondition.linearIndependentEqInl cn D a
  filter_upwards [eventually_ge_atTop (b * k), tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (S * (B * (1 + C₁ + C₁ * |C₂|) ^ b) ^ k)] with n n1 n2Impl y hy γ g m
  have l := (h2 y hy γ g m).trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) (by positivity))
  obtain ⟨t, t0, x, hx, tr⟩ := m
  have a1 := AutomorphicForms.Y.subringExt_2 L.comapIdentityConnectedComponentIn a fun j => I * t j
  have v := h x hx t t0
  have S0 := (norm_nonneg _).trans v
  rw [val, AutomorphicForms.Y.trdegIdentity L.comapIdentityConnectedComponentIn (a.existsValuationSubringAlgebraMap.2 hx) a1 tr, norm_div, norm_pow,
    div_le_iff₀ (pow_pos (norm_pos_iff.2 ((cn D).1 _ a1 x (a.existsValuationSubringAlgebraMap.2 hx) _ tr).1) k)] at v
  have z : ‖fun j => I * t j‖ ≤ ‖t‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg t)).2 fun j => by
    rw [norm_mul, norm_I, one_mul, norm_real]; exact norm_le_pi_norm t j
  have z' : 1 + ‖fun j => I * t j‖ ≤ (1 + C₁ + C₁ * |C₂|) * (1 + ‖y‖) := by
    linarith [(h1 t t0 x hx _ tr).1, mul_le_mul_of_nonneg_left l C1.le, norm_nonneg y, mul_nonneg C1.le (norm_nonneg y)]
  refine (v.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((hB _ x (a.existsValuationSubringAlgebraMap.2 hx)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) z' b) constantZeroImpl)) k) S0)).trans ?_
  rw [mul_pow _ (1 + ‖y‖), ← mul_assoc, mul_pow _ (_ ^ b), ← pow_mul, ← mul_assoc]
  exact mul_le_mul n2Impl (pow_le_pow_right₀ (logBound_2 y) n1) (by positivity) n.cast_nonneg

theorem addBoundCanonicalHeights (cn : BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (redMemPts : H.SubMembershipArithmeticAction_2) : ContainsSpecialLinearCondition_2 := fun D Γ Y k k' f g φ s b lv hf hg n0 hφ e => by
  rw [arithmeticActionIff] at hf hg ⊢
  obtain ⟨c, -⟩ := addBound_2 D
  have subringInProof_501 := (addBoundIdeal cn addBound_2 L.canonicalHeights D).2.2
  have auImpl : ∀ {γ}, γ ∈ Γ → ArithmeticActionCondition_2 D.L D.y₀ γ := fun h => canonicalHeightsMulNonneg (lv.1 h)
  have mvPolynomialSubring : ∀ {γ}, ArithmeticActionCondition_2 D.L D.y₀ γ → ∀ y ∈ D.X, idealInProof D γ (k + k') f y = idealInProof D γ k φ y * idealInProof D γ k' g y := fun a y hy => by
    rw [idealInProof, idealInProof, idealInProof, e _ (arithmeticActionMembership a hy), pow_add, mul_div_mul_comm]
  have l : ∀ γ ∈ Γ, ∀ y ∈ D.X, φ (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ k * φ y := fun γ m y hy => (idealIffArithmeticAction cn (auImpl m) hy).1
    (vanishingIdealEqIdeal_2 c (idealInProof_27 cn c (auImpl m) hφ) hφ hg.1.1 (fun y hy => by
      rw [← e y hy, ← (idealIffArithmeticAction cn (auImpl m) hy).2 (hf.2 γ m y hy), mvPolynomialSubring (auImpl m) y hy, (idealIffArithmeticAction cn (auImpl m) hy).2 (hg.2 γ m y hy)]) n0 y hy)
  refine ⟨⟨hφ, ?_⟩, l⟩
  have finrankEqSubmodule : ∀ u w, (∀ γ ∈ Γ, ∀ y ∈ D.X, u (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ w * u y) → ∀ δ ∈ D.subMembership 3, submoduleInProof_12 (idealInProof D δ w u) w Y.factorial :=
    fun u w h δ d γ m y hy => by
      have p := (Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd lv.2.1.ne' (mul_mem (mul_mem d m) (inv_mem d)) fun m m0 m1 =>
        Nat.dvd_factorial m0 (m1.trans lv.2.2)).1
      rw [updateEqArithmeticAction cn (canonicalHeightsMulNonneg (pow_mem m _)) hy, ← isSl2TripleInProof cn (auImpl p) (canonicalHeightsMulNonneg d) (h _ p) hy, conj_pow, inv_mul_cancel_right]
  obtain ⟨𝒞, fin, grImpl, evalEqFderiv⟩ := redMemPts D
  have : Finite (D.subMembership 3 ⧸ Γ.subgroupOf (D.subMembership 3)) := Nat.finite_of_card_ne_zero lv.2.1.ne'
  obtain ⟨n, hn⟩ := (eventually_all.2 fun q : D.subMembership 3 ⧸ Γ.subgroupOf (D.subMembership 3) => (eventually_all_finite fin).2 fun a ha => by
    have d := (q.out⁻¹).2
    have t := canonicalHeightsMulNonneg d
    obtain ⟨S, hS⟩ := spanBoundLeK a cn c Y.factorial_pos (idealInProof_27 cn c t hφ) ((subringInProof_501 _ _ f t).1 hf.1) ((subringInProof_501 _ _ g t).1 hg.1) (finrankEqSubmodule φ k l _ d)
      (finrankEqSubmodule f _ hf.2 _ d) (finrankEqSubmodule g _ hg.2 _ d) (mvPolynomialSubring t) (by
        obtain ⟨y, hy, n⟩ := n0
        obtain ⟨x, hx, rfl⟩ := t.2.ge hy
        exact ⟨x, hx, div_ne_zero n (pow_ne_zero _ (valuationSubringValuation cn t hx).1)⟩) s b (grImpl a ha)
    exact arithmeticActionLeNorm_2 cn a hS : ∀ᶠ n : ℕ in atTop, ∀ q : D.subMembership 3 ⧸ Γ.subgroupOf (D.subMembership 3), ∀ a ∈ 𝒞, ∀ y ∈ D.X, ∀ γ, ArithmeticActionCondition_2 D.L D.y₀ γ →
      arithmeticAction γ y ∈ a.set → ‖idealInProof D (q.out⁻¹ : D.subMembership 3) k φ (arithmeticAction γ y)‖ ≤ n * (1 + ‖y‖) ^ n).exists
  obtain ⟨C, r, C0, hC⟩ := oneLeCastGt (D := D) cn
  refine ⟨C ^ k * n, r * k + n, fun y hy => ?_⟩
  obtain ⟨γ, m, a, ha, p⟩ := evalEqFderiv y hy
  obtain ⟨h, submoduleGt_4⟩ := QuotientGroup.mk_out_eq_mul (Γ.subgroupOf (D.subMembership 3)) ⟨γ, m⟩
  have v := hn (QuotientGroup.mk ⟨γ, m⟩) a ha y hy γ (canonicalHeightsMulNonneg m) p
  have hi : (((⟨γ, m⟩ * h.1)⁻¹ : D.subMembership 3) : memPts D.n) * γ ∈ Γ := by
    rw [Subgroup.coe_inv, Subgroup.coe_mul, _root_.mul_inv_rev, inv_mul_cancel_right]
    exact inv_mem h.2
  rw [submoduleGt_4, updateEqArithmeticAction cn (canonicalHeightsMulNonneg m) hy, (idealIffArithmeticAction cn (auImpl hi) hy).2 (l _ hi y hy), norm_mul, norm_pow] at v
  refine (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (n := k) (hC γ (canonicalHeightsMulNonneg m) y hy))).trans ?_
  rw [mul_pow, mul_assoc, pow_add, mul_mul_mul_comm, pow_mul, ← mul_pow C]
  exact mul_le_mul_of_nonneg_left v (by positivity)

end PureShimura.InvariantKernel.onePoint_31
