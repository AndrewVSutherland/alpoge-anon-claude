import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.MvPolynomialIdentity
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.DifferentiableAtGtEval
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.RangeCoeff

noncomputable section

open Metric Set Filter Topology

namespace Arithmetic.Hyperbolic

open StepProofs.ArithmeticHyperbolicCondition_5.ApplyEqApplyOfBoundedSubSmulDslopeTheory StepProofs.ArithmeticHyperbolicCondition_5.DifferentiableAtApplyFunSumTheory
  StepProofs.ArithmeticHyperbolicCondition_5.SumOverRangeDerivativeEvalTheory

variable {n : ℕ}

private def polynomialMvPolynomial_55 (P : Polynomial (MvPolynomial (Fin n) ℂ)) (j : ℕ) : Polynomial (MvPolynomial (Fin n) ℂ) :=
  ∑ k ∈ Finset.range (P.natDegree + 1),
    if j < k then Polynomial.C (P.coeff k) * Polynomial.X ^ (k - 1 - j) else 0

private def polynomialAlgebraicClosure (P : Polynomial (MvPolynomial (Fin n) ℂ)) (ξ : Space n) : Polynomial ℂ :=
  P.map (MvPolynomial.eval ξ)

private def natDegreeIdentity_7 (Z : UniformlyEncardCondition n) (b : Polynomial (MvPolynomial (Fin n) ℂ)) (h : Space n × ℂ → ℂ) (j : ℕ)
    (ξ : Space n) : ℂ :=
  ∑ r ∈ (polynomialAlgebraicClosure Z.eqn ξ).roots.toFinset, h (ξ, r) * derivationInProof_2 b (ξ, r) * derivationInProof_2 (polynomialMvPolynomial_55 Z.eqn j) (ξ, r)

private theorem derivationEqRangeCoeff (P : Polynomial (MvPolynomial (Fin n) ℂ)) (j : ℕ) (ξ : Space n) (r : ℂ) :
    derivationInProof_2 (polynomialMvPolynomial_55 P j) (ξ, r) = rangeCoeff_11 (polynomialAlgebraicClosure P ξ) P.natDegree j r := by
  simp only [derivationInProof_2, polynomialMvPolynomial_55, rangeCoeff_11, polynomialAlgebraicClosure, Polynomial.eval₂_finsetSum, Polynomial.coeff_map]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

private theorem eqnIdentity (Z : UniformlyEncardCondition n) (ξ : Space n) :
    (polynomialAlgebraicClosure Z.eqn ξ).natDegree = Z.eqn.natDegree :=
  Z.monic.natDegree_map _

private theorem eqnNeZero_2 (Z : UniformlyEncardCondition n) (ξ : Space n) : polynomialAlgebraicClosure Z.eqn ξ ≠ 0 :=
  (Z.monic.map _).ne_zero

private theorem ptsMembership_3 (Z : UniformlyEncardCondition n) {ξ : Space n} {r : ℂ} (hξ : MvPolynomial.eval ξ Z.metricStrictBound ≠ 0)
    (hr : r ∈ (polynomialAlgebraicClosure Z.eqn ξ).roots.toFinset) : (ξ, r) ∈ Z.pts := by
  refine ⟨?_, hξ⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (eqnNeZero_2 Z ξ), Polynomial.IsRoot.def] at hr
  simpa [derivationInProof_2, polynomialAlgebraicClosure, Polynomial.eval_map] using hr

private theorem eqnMembership (Z : UniformlyEncardCondition n) {p : Space n × ℂ} (hp : p ∈ Z.pts) :
    p.2 ∈ (polynomialAlgebraicClosure Z.eqn p.1).roots.toFinset := by
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (eqnNeZero_2 Z p.1), Polynomial.IsRoot.def]
  simpa [derivationInProof_2, polynomialAlgebraicClosure, Polynomial.eval_map] using hp.1

private theorem rangeEqMvPolynomial (Z : UniformlyEncardCondition n) (a b : Polynomial (MvPolynomial (Fin n) ℂ))
    (hab : a * Z.eqn + b * Z.eqn.derivative = Polynomial.C Z.metricStrictBound) (h : Space n × ℂ → ℂ) (p : Space n × ℂ)
    (hp : p ∈ Z.pts) : ∑ j ∈ Finset.range Z.eqn.natDegree, natDegreeIdentity_7 Z b h j p.1 * p.2 ^ j =
      MvPolynomial.eval p.1 Z.metricStrictBound * h p := by
  have oneLeExpExp : (polynomialAlgebraicClosure Z.eqn p.1).IsRoot p.2 := by
    have := eqnMembership Z hp
    rwa [Multiset.mem_toFinset, Polynomial.mem_roots (eqnNeZero_2 Z p.1)] at this
  have hb : derivationInProof_2 b p * (polynomialAlgebraicClosure Z.eqn p.1).derivative.eval p.2 = MvPolynomial.eval p.1 Z.metricStrictBound := by
    have := congrArg (fun q => (q.map (MvPolynomial.eval p.1)).eval p.2) hab
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.map_C, Polynomial.eval_C, ← Polynomial.derivative_map] at this
    have h0 : (Z.eqn.map (MvPolynomial.eval p.1)).eval p.2 = 0 := oneLeExpExp
    rw [h0, mul_zero, zero_add] at this
    simpa [derivationInProof_2, polynomialAlgebraicClosure, Polynomial.eval_map] using this
  have key := rangeEqDerivative (eqnIdentity Z p.1).le (eqnNeZero_2 Z p.1)
    (fun r => h (p.1, r) * derivationInProof_2 b (p.1, r)) oneLeExpExp
  simp only [natDegreeIdentity_7, derivationEqRangeCoeff]
  rw [key, mul_assoc, Prod.mk.eta, hb, mul_comm]


private theorem valueNonneg_9 (ξ : Space n) : 0 ≤ detIdentity ξ :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem detIdentityLeCard (ξ : Space n) : detIdentity ξ ≤ n * (1 + ‖ξ‖) ^ 2 := by
  have h1 : detIdentity ξ ≤ n * ‖ξ‖ ^ 2 := by
    unfold detIdentity
    calc ∑ i, ‖ξ i‖ ^ 2 ≤ ∑ _i : Fin n, ‖ξ‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm ξ i) 2
      _ = n * ‖ξ‖ ^ 2 := by simp
  have h2 : ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  calc detIdentity ξ ≤ n * ‖ξ‖ ^ 2 := h1
    _ ≤ n * (1 + ‖ξ‖) ^ 2 := by gcongr

private theorem ptsIdentity_3 (hS : PolynomialMvPolynomialCondition) (Z : UniformlyEncardCondition n) : ∃ a₀ : ℕ, ∀ p ∈ Z.pts,
    ‖p.2‖ ≤ (2 + detIdentity p.1) ^ a₀ ∧ ∃ t, Z.IsOpenDifferentiableOnCondition (ball p.1 (Z.completionIdentity a₀ p.1)) t ∧ t p.1 = p.2 := by
  obtain ⟨-, -, logHeightLeFinrank⟩ := hS n 0 0 Z Fin.elim0
  obtain ⟨a₀, ha₀⟩ := logHeightLeFinrank.exists
  refine ⟨a₀, fun p hp => ⟨(ha₀ p hp).2.1, ?_⟩⟩
  obtain ⟨t, ht, ht₀, -⟩ := (ha₀ p hp).2.2
  exact ⟨t, ht, ht₀⟩

private theorem derivationLeNorm_2 (M : Polynomial (MvPolynomial (Fin n) ℂ)) (a₀ : ℕ) : ∃ (K : ℝ) (k : ℕ), 0 ≤ K ∧
    ∀ (ξ : Space n) (r : ℂ), ‖r‖ ≤ (2 + detIdentity ξ) ^ a₀ → ‖derivationInProof_2 M (ξ, r)‖ ≤ K * (1 + ‖ξ‖) ^ k := by
  obtain ⟨C, k, hC⟩ := evalLeNatDegree M
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (by simpa using hC 0 0)
  refine ⟨C * (2 * (n + 2) ^ a₀) ^ k, k + 2 * a₀ * k, by positivity, fun ξ r hr => ?_⟩
  have hu : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
  have h2 : 2 + detIdentity ξ ≤ (n + 2) * (1 + ‖ξ‖) ^ 2 := by
    have := detIdentityLeCard ξ
    nlinarith [one_le_pow₀ (n := 2) hu]
  have h3 : (2 + detIdentity ξ) ^ a₀ ≤ ((n + 2) * (1 + ‖ξ‖) ^ 2) ^ a₀ :=
    pow_le_pow_left₀ (by linarith [valueNonneg_9 ξ]) h2 a₀
  have h4 : 1 ≤ ((n + 2 : ℝ) * (1 + ‖ξ‖) ^ 2) ^ a₀ :=
    one_le_pow₀ (by nlinarith [one_le_pow₀ (n := 2) hu])
  have h5 : 1 + ‖r‖ ≤ 2 * (n + 2) ^ a₀ * (1 + ‖ξ‖) ^ (2 * a₀) := by
    rw [mul_pow, ← pow_mul] at h3 h4
    linarith
  calc ‖derivationInProof_2 M (ξ, r)‖ ≤ C * (1 + ‖ξ‖) ^ k * (1 + ‖r‖) ^ k := hC ξ r
    _ ≤ C * (1 + ‖ξ‖) ^ k * (2 * (n + 2) ^ a₀ * (1 + ‖ξ‖) ^ (2 * a₀)) ^ k := by gcongr
    _ = C * (2 * (n + 2) ^ a₀) ^ k * (1 + ‖ξ‖) ^ (k + 2 * a₀ * k) := by
      rw [mul_pow, ← pow_mul, pow_add]; ring

private theorem normBoundInProof_84 (hS : PolynomialMvPolynomialCondition) (Z : UniformlyEncardCondition n) (b : Polynomial (MvPolynomial (Fin n) ℂ))
    (h : Space n × ℂ → ℂ) (hg : ∃ (B : ℝ) (a : ℕ), ∀ p ∈ Z.pts, ‖h p‖ ≤ B * (1 + detIdentity p.1) ^ a) (j : ℕ) :
    ∃ (K : ℝ) (k : ℕ), ∀ ξ, MvPolynomial.eval ξ Z.metricStrictBound ≠ 0 → ‖natDegreeIdentity_7 Z b h j ξ‖ ≤ K * (1 + ‖ξ‖) ^ k := by
  obtain ⟨B, a, hB⟩ := hg
  obtain ⟨a₀, ha₀⟩ := ptsIdentity_3 hS Z
  obtain ⟨subfieldInProof, cardFactorial, hSubfieldCardFactorial, aevalPderiv_5⟩ := derivationLeNorm_2 b a₀
  obtain ⟨subalgebraInProof_37, matrixInProof_58, hSubalgebraMatrix, hKq⟩ := derivationLeNorm_2 (polynomialMvPolynomial_55 Z.eqn j) a₀
  set L : ℝ := |B| * (n + 1) ^ a * subfieldInProof * subalgebraInProof_37
  refine ⟨Z.eqn.natDegree * L, 2 * a + cardFactorial + matrixInProof_58, fun ξ hξ => ?_⟩
  have hu : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
  have htermImpl : ∀ r ∈ (polynomialAlgebraicClosure Z.eqn ξ).roots.toFinset,
      ‖h (ξ, r) * derivationInProof_2 b (ξ, r) * derivationInProof_2 (polynomialMvPolynomial_55 Z.eqn j) (ξ, r)‖ ≤ L * (1 + ‖ξ‖) ^ (2 * a + cardFactorial + matrixInProof_58) := by
    intro r hr
    have hp := ptsMembership_3 Z hξ hr
    have hr₀ : ‖r‖ ≤ (2 + detIdentity ξ) ^ a₀ := (ha₀ _ hp).1
    have hh : ‖h (ξ, r)‖ ≤ |B| * (n + 1) ^ a * (1 + ‖ξ‖) ^ (2 * a) := by
      have h1 : 1 + detIdentity ξ ≤ (n + 1) * (1 + ‖ξ‖) ^ 2 := by
        have := detIdentityLeCard ξ
        nlinarith [one_le_pow₀ (n := 2) hu]
      calc ‖h (ξ, r)‖ ≤ B * (1 + detIdentity ξ) ^ a := hB _ hp
        _ ≤ |B| * (1 + detIdentity ξ) ^ a := by
          gcongr
          · exact pow_nonneg (by linarith [valueNonneg_9 ξ]) a
          · exact le_abs_self B
        _ ≤ |B| * ((n + 1) * (1 + ‖ξ‖) ^ 2) ^ a := by
          gcongr
          linarith [valueNonneg_9 ξ]
        _ = |B| * (n + 1) ^ a * (1 + ‖ξ‖) ^ (2 * a) := by rw [mul_pow, ← pow_mul]; ring
    rw [norm_mul, norm_mul]
    calc ‖h (ξ, r)‖ * ‖derivationInProof_2 b (ξ, r)‖ * ‖derivationInProof_2 (polynomialMvPolynomial_55 Z.eqn j) (ξ, r)‖
        ≤ (|B| * (n + 1) ^ a * (1 + ‖ξ‖) ^ (2 * a)) * (subfieldInProof * (1 + ‖ξ‖) ^ cardFactorial) * (subalgebraInProof_37 * (1 + ‖ξ‖) ^ matrixInProof_58) := by
          gcongr
          · exact aevalPderiv_5 ξ r hr₀
          · exact hKq ξ r hr₀
      _ = L * (1 + ‖ξ‖) ^ (2 * a + cardFactorial + matrixInProof_58) := by simp only [L, pow_add]; ring
  have hcard : ((polynomialAlgebraicClosure Z.eqn ξ).roots.toFinset.card : ℝ) ≤ Z.eqn.natDegree := by
    have := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (polynomialAlgebraicClosure Z.eqn ξ))
    rw [eqnIdentity] at this
    exact_mod_cast this
  have hL : 0 ≤ L := by positivity
  calc ‖natDegreeIdentity_7 Z b h j ξ‖ ≤ ∑ r ∈ (polynomialAlgebraicClosure Z.eqn ξ).roots.toFinset,
        ‖h (ξ, r) * derivationInProof_2 b (ξ, r) * derivationInProof_2 (polynomialMvPolynomial_55 Z.eqn j) (ξ, r)‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ (polynomialAlgebraicClosure Z.eqn ξ).roots.toFinset, L * (1 + ‖ξ‖) ^ (2 * a + cardFactorial + matrixInProof_58) := Finset.sum_le_sum htermImpl
    _ = (polynomialAlgebraicClosure Z.eqn ξ).roots.toFinset.card * (L * (1 + ‖ξ‖) ^ (2 * a + cardFactorial + matrixInProof_58)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Z.eqn.natDegree * (L * (1 + ‖ξ‖) ^ (2 * a + cardFactorial + matrixInProof_58)) := by gcongr
    _ = Z.eqn.natDegree * L * (1 + ‖ξ‖) ^ (2 * a + cardFactorial + matrixInProof_58) := by ring

private theorem eqnSeparable (Z : UniformlyEncardCondition n) {ξ : Space n} (hξ : MvPolynomial.eval ξ Z.metricStrictBound ≠ 0) :
    (polynomialAlgebraicClosure Z.eqn ξ).Separable := by
  obtain ⟨a, b, hab⟩ := Z.normIdentity_2
  have hmapImpl := congrArg (Polynomial.map (MvPolynomial.eval ξ)) hab
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← Polynomial.derivative_map] at hmapImpl
  unfold Polynomial.Separable IsCoprime
  refine ⟨Polynomial.C (MvPolynomial.eval ξ Z.metricStrictBound)⁻¹ * a.map (MvPolynomial.eval ξ),
    Polynomial.C (MvPolynomial.eval ξ Z.metricStrictBound)⁻¹ * b.map (MvPolynomial.eval ξ), ?_⟩
  calc Polynomial.C (MvPolynomial.eval ξ Z.metricStrictBound)⁻¹ * a.map (MvPolynomial.eval ξ) * polynomialAlgebraicClosure Z.eqn ξ +
        Polynomial.C (MvPolynomial.eval ξ Z.metricStrictBound)⁻¹ * b.map (MvPolynomial.eval ξ) *
          Polynomial.derivative (polynomialAlgebraicClosure Z.eqn ξ)
      = Polynomial.C (MvPolynomial.eval ξ Z.metricStrictBound)⁻¹ * (a.map (MvPolynomial.eval ξ) * polynomialAlgebraicClosure Z.eqn ξ +
          b.map (MvPolynomial.eval ξ) * Polynomial.derivative (polynomialAlgebraicClosure Z.eqn ξ)) := by ring
    _ = Polynomial.C (MvPolynomial.eval ξ Z.metricStrictBound)⁻¹ * Polynomial.C (MvPolynomial.eval ξ Z.metricStrictBound) := by
      rw [polynomialAlgebraicClosure, hmapImpl]
    _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hξ, Polynomial.C_1]

private theorem differentiableAtInProof_12 (hS : PolynomialMvPolynomialCondition) (Z : UniformlyEncardCondition n) (b : Polynomial (MvPolynomial (Fin n) ℂ))
    (h : Space n × ℂ → ℂ) (hh : Z.DifferentiableOnCondition h) (j : ℕ) (mvPolynomialInProof_1018 : Space n) (hξ : MvPolynomial.eval mvPolynomialInProof_1018 Z.metricStrictBound ≠ 0) :
    DifferentiableAt ℂ (natDegreeIdentity_7 Z b h j) mvPolynomialInProof_1018 := by
  obtain ⟨a₀, ha₀⟩ := ptsIdentity_3 hS Z
  obtain ⟨R, hR⟩ : ∃ R, R = (polynomialAlgebraicClosure Z.eqn mvPolynomialInProof_1018).roots.toFinset := ⟨_, rfl⟩
  obtain ⟨ρ, hMaxSqrtEqMax⟩ : ∃ ρ, ρ = Z.completionIdentity a₀ mvPolynomialInProof_1018 := ⟨_, rfl⟩
  have hρ : 0 < ρ := by
    have h1 : 0 < ‖MvPolynomial.eval mvPolynomialInProof_1018 Z.metricStrictBound‖ := norm_pos_iff.2 hξ
    have h2 : 0 < 2 + detIdentity mvPolynomialInProof_1018 := by linarith [valueNonneg_9 mvPolynomialInProof_1018]
    rw [hMaxSqrtEqMax, UniformlyEncardCondition.completionIdentity]
    positivity
  have hcard : R.card = Z.eqn.natDegree := by
    rw [hR, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (eqnSeparable Z hξ)),
      IsAlgClosed.card_roots_eq_natDegree, eqnIdentity]
  have hex : ∀ r : R, ∃ t, Z.IsOpenDifferentiableOnCondition (ball mvPolynomialInProof_1018 ρ) t ∧ t mvPolynomialInProof_1018 = r := fun r => by
    obtain ⟨t, h1, h2⟩ := (ha₀ (mvPolynomialInProof_1018, r.1) (ptsMembership_3 Z hξ (hR ▸ r.2))).2
    exact ⟨t, hMaxSqrtEqMax ▸ h1, h2⟩
  choose t ht ht₀ using hex
  have hcont : ∀ r, ContinuousAt (t r) mvPolynomialInProof_1018 := fun r =>
    ((ht r).2.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).continuousAt
  have hNeInProof : ∀ᶠ ξ in 𝓝 mvPolynomialInProof_1018, ∀ r r' : R, r ≠ r' → t r ξ ≠ t r' ξ := by
    refine Filter.eventually_all.2 fun r => Filter.eventually_all.2 fun r' => ?_
    by_cases hrrImpl : r = r'
    · exact Filter.Eventually.of_forall fun _ h' => absurd hrrImpl h'
    · have : t r mvPolynomialInProof_1018 ≠ t r' mvPolynomialInProof_1018 := by
        rw [ht₀, ht₀]; exact fun e => hrrImpl (Subtype.ext e)
      exact ((hcont r).sub (hcont r')).eventually_ne (sub_ne_zero.2 this) |>.mono
        fun _ h' _ e => h' (sub_eq_zero.2 e)
  have hball : ∀ᶠ ξ in 𝓝 mvPolynomialInProof_1018, ξ ∈ ball mvPolynomialInProof_1018 ρ := isOpen_ball.mem_nhds (mem_ball_self hρ)
  have heq : natDegreeIdentity_7 Z b h j =ᶠ[𝓝 mvPolynomialInProof_1018] fun ξ => ∑ r : R,
      h (ξ, t r ξ) * derivationInProof_2 b (ξ, t r ξ) * derivationInProof_2 (polynomialMvPolynomial_55 Z.eqn j) (ξ, t r ξ) := by
    filter_upwards [hNeInProof, hball] with ξ hMatrixDetDistinct_2 hValueNeZero_22
    have hinj : Function.Injective fun r : R => t r ξ := fun r r' e => by
      by_contra hrrImpl; exact hMatrixDetDistinct_2 r r' hrrImpl e
    have hsub : Finset.univ.image (fun r : R => t r ξ) ⊆ (polynomialAlgebraicClosure Z.eqn ξ).roots.toFinset := by
      intro s hs
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hs
      have hp : (ξ, t r ξ) ∈ Z.pts := (ht r).2.2 ξ hValueNeZero_22
      show t r ξ ∈ (polynomialAlgebraicClosure Z.eqn ξ).roots.toFinset
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (eqnNeZero_2 Z ξ), Polynomial.IsRoot.def]
      simpa [derivationInProof_2, polynomialAlgebraicClosure, Polynomial.eval_map] using hp.1
    have hsetImpl : Finset.univ.image (fun r : R => t r ξ) = (polynomialAlgebraicClosure Z.eqn ξ).roots.toFinset := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe, hcard]
      exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (eqnIdentity Z ξ).le)
    unfold natDegreeIdentity_7
    rw [← hsetImpl, Finset.sum_image fun r _ r' _ e => hinj e]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  refine DifferentiableAt.fun_sum fun r _ => ?_
  have htd : DifferentiableAt ℂ (t r) mvPolynomialInProof_1018 := (ht r).2.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
  have hNatDegreeEqPolynomial : DifferentiableAt ℂ (fun ξ => h (ξ, t r ξ)) mvPolynomialInProof_1018 :=
    (hh _ _ (ht r)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
  exact (hNatDegreeEqPolynomial.mul (differentiableAtGtEval b htd)).mul (differentiableAtGtEval _ htd)

private theorem differentiableGtMvPolynomial_2 (f : Space n → ℂ) (D : MvPolynomial (Fin n) ℂ)
    (hd : ∀ ξ, MvPolynomial.eval ξ D ≠ 0 → DifferentiableAt ℂ f ξ) (K : ℝ) (k : ℕ)
    (hK : ∀ ξ, MvPolynomial.eval ξ D ≠ 0 → ‖f ξ‖ ≤ K * (1 + ‖ξ‖) ^ k) :
    Differentiable ℂ fun ξ => MvPolynomial.eval ξ D ^ 2 * f ξ := by
  intro mvPolynomialInProof_1018
  have hu := differentiableGtMvPolynomial D
  by_cases h₀ : MvPolynomial.eval mvPolynomialInProof_1018 D = 0
  · have hball : ∀ᶠ ξ in 𝓝 mvPolynomialInProof_1018, ‖MvPolynomial.eval ξ D * f ξ‖ ≤
        (|K| * (2 + ‖mvPolynomialInProof_1018‖) ^ k) * ‖MvPolynomial.eval ξ D‖ := by
      filter_upwards [Metric.ball_mem_nhds mvPolynomialInProof_1018 one_pos] with ξ hξ
      by_cases stepCondition_30 : MvPolynomial.eval ξ D = 0
      · simp [stepCondition_30]
      · rw [norm_mul, mul_comm]
        gcongr
        have hle : ‖ξ‖ ≤ ‖mvPolynomialInProof_1018‖ + 1 := by
          have := norm_le_norm_add_norm_sub' ξ mvPolynomialInProof_1018
          rw [mem_ball, dist_eq_norm] at hξ
          linarith
        calc ‖f ξ‖ ≤ K * (1 + ‖ξ‖) ^ k := hK ξ stepCondition_30
          _ ≤ |K| * (1 + ‖ξ‖) ^ k := by gcongr; exact le_abs_self K
          _ ≤ |K| * (2 + ‖mvPolynomialInProof_1018‖) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k) (abs_nonneg K)
    have withBoundary_2 : (fun ξ => MvPolynomial.eval ξ D * f ξ) =O[𝓝 mvPolynomialInProof_1018] fun ξ => MvPolynomial.eval ξ D :=
      Asymptotics.IsBigO.of_bound _ hball
    have ht : Tendsto (fun ξ => MvPolynomial.eval ξ D) (𝓝 mvPolynomialInProof_1018) (𝓝 0) := by
      simpa [h₀] using (hu mvPolynomialInProof_1018).continuousAt.tendsto
    have ho₁ : (fun ξ => MvPolynomial.eval ξ D) =o[𝓝 mvPolynomialInProof_1018] fun _ => (1 : ℝ) :=
      (Asymptotics.isLittleO_one_iff ℝ).2 ht
    have hOx : (fun ξ => MvPolynomial.eval ξ D) =O[𝓝 mvPolynomialInProof_1018] fun ξ => ‖ξ - mvPolynomialInProof_1018‖ := by
      simpa [h₀] using (hu mvPolynomialInProof_1018).hasFDerivAt.isBigO_sub.norm_right
    have hmainImpl : (fun ξ => MvPolynomial.eval ξ D ^ 2 * f ξ) =o[𝓝 mvPolynomialInProof_1018] fun ξ => ‖ξ - mvPolynomialInProof_1018‖ * 1 :=
      (hOx.mul_isLittleO (withBoundary_2.trans_isLittleO ho₁)).congr_left fun ξ => by ring
    have hfd : HasFDerivAt (fun ξ => MvPolynomial.eval ξ D ^ 2 * f ξ) (0 : Space n →L[ℂ] ℂ) mvPolynomialInProof_1018 := by
      rw [hasFDerivAt_iff_isLittleO]
      simp only [h₀, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero,
        zero_apply]
      have h₂ : (fun ξ : Space n => ‖ξ - mvPolynomialInProof_1018‖ * 1) =O[𝓝 mvPolynomialInProof_1018] fun ξ => ξ - mvPolynomialInProof_1018 := by
        simpa using (Asymptotics.isBigO_refl (fun ξ : Space n => ξ - mvPolynomialInProof_1018) (𝓝 mvPolynomialInProof_1018)).norm_left
      simpa using hmainImpl.trans_isBigO h₂
    exact hfd.differentiableAt
  · exact ((hu mvPolynomialInProof_1018).pow 2).mul (hd mvPolynomialInProof_1018 h₀)

private theorem mvPolynomialLeNorm_2 (f : Space n → ℂ) (D : MvPolynomial (Fin n) ℂ) (K : ℝ) (k : ℕ)
    (hK : ∀ ξ, MvPolynomial.eval ξ D ≠ 0 → ‖f ξ‖ ≤ K * (1 + ‖ξ‖) ^ k) :
    ∃ (K' : ℝ) (k' : ℕ), ∀ ξ, ‖MvPolynomial.eval ξ D ^ 2 * f ξ‖ ≤ K' * (1 + ‖ξ‖) ^ k' := by
  obtain ⟨C, m, hC⟩ := evalLeMultiset D
  refine ⟨C ^ 2 * |K|, 2 * m + k, fun ξ => ?_⟩
  have h1 : 0 ≤ 1 + ‖ξ‖ := by positivity
  by_cases hξ : MvPolynomial.eval ξ D = 0
  · simp only [hξ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, norm_zero]
    positivity
  · rw [norm_mul, norm_pow]
    have hf : ‖f ξ‖ ≤ |K| * (1 + ‖ξ‖) ^ k := (hK ξ hξ).trans (by gcongr; exact le_abs_self K)
    have hD : ‖MvPolynomial.eval ξ D‖ ^ 2 ≤ (C * (1 + ‖ξ‖) ^ m) ^ 2 := by
      gcongr
      exact hC ξ
    calc ‖MvPolynomial.eval ξ D‖ ^ 2 * ‖f ξ‖ ≤ (C * (1 + ‖ξ‖) ^ m) ^ 2 * (|K| * (1 + ‖ξ‖) ^ k) := by
          gcongr
      _ = C ^ 2 * |K| * (1 + ‖ξ‖) ^ (2 * m + k) := by ring

theorem normIdentityKey : ArithmeticHyperbolicCondition_5 := by
  intro _ hS n Z
  obtain ⟨a, b, hab⟩ := Z.normIdentity_2
  refine ⟨3, fun h hh hg => ?_⟩
  have key : ∀ j, ∃ M : MvPolynomial (Fin n) ℂ, ∀ ξ,
      MvPolynomial.eval ξ M = MvPolynomial.eval ξ Z.metricStrictBound ^ 2 * natDegreeIdentity_7 Z b h j ξ := by
    intro j
    obtain ⟨K, k, hK⟩ := normBoundInProof_84 hS Z b h hg j
    obtain ⟨K', k', hK'⟩ := mvPolynomialLeNorm_2 _ Z.metricStrictBound K k hK
    exact mvPolynomialIdentity_122 _
      (differentiableGtMvPolynomial_2 _ Z.metricStrictBound (differentiableAtInProof_12 hS Z b h hh j) K k hK) K' k' hK'
  choose M hM using key
  refine ⟨∑ j ∈ Finset.range Z.eqn.natDegree, Polynomial.C (M j) * Polynomial.X ^ j, ?_, ?_⟩
  · have hd := Z.degree_pos
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := Z.eqn.natDegree - 1) ?_) (by omega)
    intro j hj
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by simp at hj; omega)
  · intro p hp
    have := rangeEqMvPolynomial Z a b hab h p hp
    simp only [derivationInProof_2, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, hM]
    calc ∑ j ∈ Finset.range Z.eqn.natDegree, MvPolynomial.eval p.1 Z.metricStrictBound ^ 2 * natDegreeIdentity_7 Z b h j p.1 * p.2 ^ j
        = MvPolynomial.eval p.1 Z.metricStrictBound ^ 2 *
            ∑ j ∈ Finset.range Z.eqn.natDegree, natDegreeIdentity_7 Z b h j p.1 * p.2 ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [this]; ring

end Arithmetic.Hyperbolic
