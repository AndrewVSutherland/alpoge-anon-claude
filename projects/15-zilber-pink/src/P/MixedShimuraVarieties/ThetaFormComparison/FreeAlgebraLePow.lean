import P.MixedShimuraVarieties.ThetaFormComparison.DynamicalSetting
import P.PureShimuraBounds.AlgebraicPointConditions.DifferentiableOnIdentity
import P.PureShimuraVarieties.GaloisActionOnPoints.EvalEqProdRootsGrw
import P.PureShimuraVarieties.DerivativeEstimates.BijDifferentiableOn
import P.InvariantKernelsAndNorms.WeightFiltrations.SubMembershipArithmeticAction
import P.MixedShimuraVarieties.MixedCaseAssembly.C0Deriv

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.LeSelfAddLeOfAddLeftLeTheory
open Matrix Complex PureShimura MixedShimura Filter
open PureShimura.AutomorphicForms (cardEqT adjoinEqA)
open PureShimura.AutomorphicForms.P (valuationSubringValuation subalgebraInProof_6)

theorem ackBound {ε J F A T G g C : ℝ} {j k : ℕ} (j0Impl : j ≠ 0) (ε0 : 0 < ε) (J0Impl : 0 ≤ J) (g0Impl : 0 ≤ g) (EvalEvalCondition : 0 ≤ G) (h1 : ε * J ^ j ≤ F)
    (h2 : F ^ k ≤ A * T ^ j) (h3 : 1 ≤ G * (g * J ^ 2)) (h4 : 1 + G ^ (j * k) * A ^ 2 / (ε ^ k) ^ 2 ≤ C) : 1 ≤ C * (T ^ 2 * g ^ k) := by
  have a := pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity) h1 k).trans h2) 2
  have c : 1 ≤ G ^ (j * k) * A ^ 2 / (ε ^ k) ^ 2 * (T ^ 2 * g ^ k) ^ j := by
    rw [div_mul_eq_mul_div, one_le_div (by positivity)]
    calc (ε ^ k) ^ 2 ≤ (ε ^ k) ^ 2 * (G * (g * J ^ 2)) ^ (j * k) := le_mul_of_one_le_right (by positivity) (one_le_pow₀ h3)
      _ = (G * g) ^ (j * k) * ((ε * J ^ j) ^ k) ^ 2 := by ring
      _ ≤ (G * g) ^ (j * k) * (A * T ^ j) ^ 2 := mul_le_mul_of_nonneg_left a (by positivity)
      _ = _ := by ring
  have inlInr_2 : 0 ≤ T ^ 2 * g ^ k := by positivity
  have K0 : 0 ≤ G ^ (j * k) * A ^ 2 / (ε ^ k) ^ 2 := by positivity
  rcases le_total 1 (T ^ 2 * g ^ k) with n | n
  · exact one_le_mul_of_one_le_of_one_le (by linarith) n
  · exact c.trans (mul_le_mul (by linarith) (pow_le_of_le_one inlInr_2 n j0Impl) (pow_nonneg inlInr_2 j) (by linarith))

theorem freeAlgebraLePow (x : LieCanonicalHeightsAddBoundGraphData) (comapIffValuation : AutomorphicForms.IntermediateFieldAdjoinCondition.SubMembershipArithmeticAction) {D : Dt} {M k b r : ℕ} {θ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} (M0 : 0 < M) (maxLeMaxRightMap : 3 ∣ M) (b1Impl : 1 ≤ b)
    (h : GaloisActionOnPoints.BsImpl M k θ) : commuteInProof.mvPowerSeries_2 D θ (D.subMembership M) 1 k b 1 := by
  obtain ⟨⟨𝒯, boundedDegreePolynomial, one⟩, mvPolynomialInProof, isHomogeneousIdentity, -, full⟩ := h
  have auImpl : ∀ γ ∈ D.subMembership M, PureShimura.ArithmeticActionCondition_2 D.L D.y₀ γ := fun γ u => (((x.lv D M).1 γ).1 u).1
  have ta : ∀ γ ∈ D.subMembership M, ∀ y ∈ D.X, θ (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ k • θ y := fun γ u y v => funext fun i => (isHomogeneousIdentity i).2 γ u y v
  obtain ⟨C₀, c, grImpl, -⟩ := (x.cone D).2.2.2.2
  refine ⟨⟨one_pos, mvPolynomialInProof, (one_mem (subalgebraInProof_6 D)).1, fun i => (boundedDegreePolynomial.differentiableAtGtTop i).1⟩, fun δ u => ⟨auImpl δ u, fun y v => ⟨_, ta δ u y v, by simp⟩⟩, ?_,
    fun y₁ u => ?_⟩
  · obtain ⟨𝒞, singleMembership, evalEqFderiv, H⟩ := comapIffValuation D M M0 maxLeMaxRightMap
    obtain ⟨C, hC⟩ := ((eventually_all_finite (l := atTop) (p := fun (a : D.IsCompactIndLinearIndependentYData) (C : ℝ) => ∀ y ∈ a.set,
      1 ≤ C * (‖θ y‖ ^ 2 * cardEqT D y ^ k)) singleMembership).2 fun a u => by
      obtain ⟨j, f, j0Impl, rangeIdentity_3, ε, ε0, l⟩ := H a u
      obtain ⟨P, p, e⟩ := full j (f ^ k) ⟨(subalgebraInProof_6 D).pow_mem rangeIdentity_3.1 k, fun γ g y v => by
        rw [Pi.pow_apply, rangeIdentity_3.2 γ g y v, mul_pow, ← pow_mul, mul_comm j, Pi.pow_apply]⟩
      obtain ⟨A, -, hA⟩ := AdelicGaloisAction.DeprecatedSepTheory.logHeightBound p
      obtain ⟨R, hR⟩ := a.existsValuationSubringAlgebraMap.1.isBounded.exists_norm_le
      filter_upwards [eventually_ge_atTop (1 + (|C₀| * (1 + R) ^ c) ^ (j * k) * A ^ 2 / (ε ^ k) ^ 2)] with C hC
      rintro y ⟨t, t0, z, m, tr⟩
      have hz := a.existsValuationSubringAlgebraMap.2 m
      have tendstoGtAtTop := (norm_nonneg z).trans (hR z m)
      have i : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
      exact ackBound j0Impl.ne' ε0 (norm_nonneg _) (grImpl y tr.1).1.le (by positivity) (l z m _ y i tr)
        (((norm_pow _ _).symm.trans (congrArg norm (e y tr.1))).trans_le (hA _)) ((grImpl z hz).2.2.2.1.trans (mul_le_mul (mul_le_mul
          (le_abs_self _) (pow_le_pow_left₀ (by positivity) (by linarith [hR z m]) c) (by positivity) (abs_nonneg _))
          (AutomorphicForms.Y.low x.aut a x.cone i hz tr) (grImpl z hz).1.le (by positivity))) hC).exists
    refine ⟨C, fun y v => ?_⟩
    obtain ⟨γ, g, a, u, m⟩ := evalEqFderiv y v
    have := hC a u _ m
    rw [ta γ g y v, norm_smul, norm_pow] at this
    rw [← (valuationSubringValuation x.cone (auImpl γ g) v).2.2, Pi.one_apply, norm_one]
    exact this.trans_eq (by ring)
  · obtain ⟨T, t, n⟩ := boundedDegreePolynomial.model.aevalIdentity_3 y₁ u
    obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.1 (one T t)
    refine ⟨1, b1Impl, MvPolynomial.X i₀, MvPolynomial.isHomogeneous_X _ _, by simpa using n, fun m => ?_⟩
    choose C hC using fun i => mvPolynomialInProof_2.AlgebraicNumbersMatrixIntermediate.differentiableOnIdentity_2 x.lv x.mvPolynomialInProof_1035 (mvPolynomialInProof_2.ackBound x.lv x.cone x.existsIdealSpan) M0 boundedDegreePolynomial t (h := (θ · i) ^ m)
      ((mvPolynomialInProof_2.subringInProof_22 D.X ℂ).pow_mem (boundedDegreePolynomial.differentiableAtGtTop i).2 m) (w := k * (1 + m)) (f := fun y => θ y i₀ * θ y i ^ m)
      (fun γ g y v => by simp only [ta γ g y v, Pi.smul_apply, smul_eq_mul]; ring) fun _ => by simp
    refine ⟨∑ i, |C i|, fun y v => ?_⟩
    have : Nonempty (Fin r) := ⟨i₀⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖θ y i‖
    have := hC i y v
    rw [norm_mul, norm_pow] at this
    rw [MvPolynomial.eval_X, ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi).antisymm (norm_le_pi_norm _ i), Pi.one_apply, norm_one]
    exact le_of_eq_of_le (by ring) (this.trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))))
end MixedShimuraBounds.LeSelfAddLeOfAddLeftLeTheory
