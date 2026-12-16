import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.MatrixAIdentityGt
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.ZeroLocusNeEval
import P.InvariantKernelsAndNorms.WeightFiltrations.CanonicalHeights
import P.InvariantKernelsAndNorms.WeightFiltrations.SubmoduleSubmoduleSubMembership

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.U
open Matrix Complex
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity matrixInProof_36 toR SubringIsHomogeneousOneData coefficientNormInProof_2 zmultiplesInProof matrixInProof_17 spanBound)
open W (matrixInProof_6 aevalIff_2 subgroupRingAut idealEqLog IsStarProjectionCondition)
open AutomorphicForms (cardEqT adjoinEqA)
open AutomorphicForms.Y (grw arithmeticActionImage trdegIdentity mulIdentity_6 gam)
open AutomorphicForms.P (mulEqArithmeticAction)
open R (continuousLinearMapProj_2 castInProof_3)
open H (auImpl Yv G TopIsAlgebraicCondition matrixZModEqEval valuePos_19 oneBound_33)
open N (ComapIdentitySubmoduleCondition)
open FixedLocusForms.ModCastBetaReduceTheory (arithmeticActionIff subgroupEquiv_2)
open scoped N.endInProof
variable {D : Dt} {g B M p b k Y : ℕ} {q : ℚ} {r : Fin D.n → matrixSymplecticGroup g ℚ} {τ : MatrixMvPolynomialCondition D.n ℝ → Pt g} {x y : MatrixMvPolynomialCondition D.n ℝ} {𝒥 f : MatrixMvPolynomialCondition D.n ℝ → ℂ}
  {Γ : Subgroup (memPts D.n)} {S : Matrix (idealMvPowerSeries_2 g) (Fin g) ℝ}

abbrev MeasurableConditionSubsemiringDep (D : Dt) := grw (fun y : D.X => 1 + ‖y.1‖) fun y => AutomorphicForms.P.logBound_2 y.1
theorem iffAndCongrRightAbsNonneg : f ∈ D.castGtDet ↔ D.OpensDifferentiableAtToMulData f ∧ (fun y : D.X => f y) ∈ MeasurableConditionSubsemiringDep D := and_congr_right' ⟨fun ⟨C, e, h⟩ => ⟨|C|, e, abs_nonneg C,
  fun y => (h y y.2).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))⟩, fun ⟨C, e, _, h⟩ => ⟨C, e, fun y m => h ⟨y, m⟩⟩⟩
theorem addMemOneMemMem {φ : D.X → ℂ} {ψ : D.X → ℝ} (a : (fun y => (ψ y : ℂ)) ∈ MeasurableConditionSubsemiringDep D) (h : ∀ y, ‖φ y‖ ^ 2 ≤ ψ y) : φ ∈ MeasurableConditionSubsemiringDep D :=
  let ⟨C, e, c, k⟩ := add_mem (one_mem (MeasurableConditionSubsemiringDep D)) a
  ⟨C, e, c, fun y => le_trans (by
    refine le_trans ?_ (re_le_norm _)
    simp only [Pi.add_apply, Pi.one_apply, add_re, one_re, ofReal_re]
    nlinarith [h y]) (k y)⟩
theorem addLeNorm_4 {ι κ : Type} [Fintype ι] [Fintype κ] (F : MatrixMvPolynomialCondition D.n ℝ →ₗ[ℝ] ι → κ → ℝ) (c : ι → κ → ℝ) :
    ∃ C > 0, ∀ y i j, |(F y + c) i j| ≤ C * (1 + ‖y‖) := ⟨‖LinearMap.toContinuousLinearMap F‖ + ‖c‖ + 1, by positivity, fun y i j =>
  ((norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (norm_add_le_of_le ((LinearMap.toContinuousLinearMap F).le_opNorm y) le_rfl))).trans
    (by nlinarith [norm_nonneg (LinearMap.toContinuousLinearMap F), norm_nonneg y, mul_nonneg (norm_nonneg c) (norm_nonneg y)])⟩
theorem evalIdentity_80 {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} (h : P.IsHomogeneous k) : ∃ C, ∀ v, ‖MvPolynomial.eval v P‖ ≤ C * ‖v‖ ^ k :=
  ⟨∑ μ ∈ P.support, ‖P.coeff μ‖, fun v => by
    rw [MvPolynomial.eval_eq', Finset.sum_mul]
    refine norm_sum_le_of_le _ fun μ m => ?_
    rw [norm_mul, norm_prod, ← h (MvPolynomial.mem_support_iff.1 m), Finsupp.weight_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    simp only [norm_pow, Pi.one_apply, smul_eq_mul, mul_one]
    gcongr
    exact norm_le_pi_norm v _⟩

theorem arithmeticActionBound_4 (a : D.IsCompactIndLinearIndependentYData) (R : Finset (memPts D.n)) : ∃ ρ, ∀ δ ∈ R, ∀ c, ‖c‖ ≤ 6 → ∀ x ∈ a.K, ‖arithmeticAction δ (matrixZModEqEval ((1 : ℝ) • Yv a c) *ᵥ x)‖ ≤ ρ := by
  have ratFunc_6 : Continuous (Yv a) := continuous_finset_sum _ fun j _ => (continuous_apply j).smul continuous_const
  have isAdicCompleteIdeal_2 : Continuous (ad D.L ℝ) := (PureShimura.L.matrixInProof_14 D.L ℝ).continuous_of_finiteDimensional
  have subalgebraMatrixOfReal : Continuous (matrixZModEqEval (D := D)) := (continuous_const.add isAdicCompleteIdeal_2).add ((isAdicCompleteIdeal_2.pow 2).const_smul (2⁻¹ : ℝ))
  obtain ⟨ρ, h⟩ := ((isCompact_closedBall (0 : MatrixMvPolynomialCondition a.m ℝ) 6).prod a.existsValuationSubringAlgebraMap.1).exists_bound_of_continuousOn
    (f := fun u (δ : R) => arithmeticAction δ.1 (matrixZModEqEval ((1 : ℝ) • Yv a u.1) *ᵥ u.2)) (continuous_pi fun δ => continuous_const.matrix_mulVec
      ((subalgebraMatrixOfReal.comp ((ratFunc_6.comp continuous_fst).const_smul (1 : ℝ))).matrix_mulVec continuous_snd)).continuousOn
  exact ⟨ρ, fun δ d c l x m => (norm_le_pi_norm (fun δ : R => arithmeticAction δ.1 (matrixZModEqEval ((1 : ℝ) • Yv a c) *ᵥ x)) ⟨δ, d⟩).trans
    (h (c, x) ⟨mem_closedBall_zero_iff.2 l, m⟩)⟩
theorem cBound_38 (L : MatrixZModCondition D Γ Y) (hf : mvPowerSeries_2 D Γ 1 k f) (a : D.IsCompactIndLinearIndependentYData) : ∃ C, ∀ x ∈ a.K, ∀ c (s : ℝ) y, ComapIdentitySubmoduleCondition D (G a c s) x y → idealEqLog D k f y ≤ C := by
  obtain ⟨R, -, hR⟩ := cardBound_12 L
  obtain ⟨ρ, hρ⟩ := arithmeticActionBound_4 a R
  obtain ⟨A, e, a0, hA⟩ := (iffAndCongrRightAbsNonneg.1 (arithmeticActionIff.1 hf).1).2
  refine ⟨A * (1 + ρ) ^ e, fun x m c s y t₀ => ?_⟩
  have hx := a.existsValuationSubringAlgebraMap.2 m
  obtain ⟨γ, g1, g2, continuousLinearMapInProof⟩ := gam auImpl a 3 fun j => ⌊s * c j / 6⌋
  have t := H.traceEqSum_2 a (fun j => s * c j - ⌊s * c j / 6⌋ * 6) hx 1
  have t' := (mulIdentity_6 auImpl hx (H.lieInProof_4 _ _ _) t (mulEqArithmeticAction g2).1).1 ((mulEqArithmeticAction g2).2.2 _ t.1)
  rw [show adjoinEqA D γ * G a _ _ = G a c s by
    rw [continuousLinearMapInProof, G, G, ← (auImpl D).2.1]
    exact congrArg (fun z => D.e2 (a.subringExt z)) (funext fun j => by
      simp only [comapIdentity, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring)] at t'
  obtain ⟨δ, d1, d2, d3⟩ := hR _ (inv_mem g1)
  have m' := AutomorphicForms.P.arithmeticActionMembership (subgroupEquiv_2 d2) t.1
  rw [← FixedLocusForms.ModCastBetaReduceTheory.arithmeticActionIdentity_17 H.distBound_5 (L.1 d3) t₀.1 ((arithmeticActionIff.1 hf).2 _ d3 _ t₀.1), ← trdegIdentity auImpl hx (H.lieInProof_4 _ _ _) t₀,
    trdegIdentity auImpl hx (H.lieInProof_4 _ _ _) t', ← AutomorphicForms.P.arithmeticActionIdentity, inv_mul_cancel_right]
  refine (H.filterLeB m').trans ((hA ⟨_, m'⟩).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl
    (hρ δ d1 _ ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => ?_) x m)) e) a0))
  exact (abs_of_nonneg (Int.sub_floor_div_mul_nonneg _ (by norm_num))).trans_le (Int.sub_floor_div_mul_lt _ (by norm_num)).le

variable (h : submonoidEnd_2 D 1 r τ B q)
include h
theorem mulIdentity_1158 (u v : MatrixMvPolynomialCondition D.n ℝ) : SubringIsHomogeneousOneData (continuousLinearMapProj_2 r u) ∧ continuousLinearMapProj_2 r u * continuousLinearMapProj_2 r v - continuousLinearMapProj_2 r v * continuousLinearMapProj_2 r u = continuousLinearMapProj_2 r ⁅u, v⁆ := h.lie u v (powIdentityIdentity u) (powIdentityIdentity v)
theorem invEqRightInvEIdentityEq {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι (idealMvPowerSeries_2 g) ℝ) (E : Matrix (idealMvPowerSeries_2 g) κ ℝ) :
    ∃ C > 0, ∀ y ∈ D.X, ∀ i j, |(A * ofRealIdentity (τ y) * E) i j| ≤ C * (1 + ‖y‖) := by
  obtain ⟨ζ, -, -, -, e⟩ := h.cenImpl
  refine (addLeNorm_4 ⟨⟨fun y => A * (2 : ℝ) • continuousLinearMapProj_2 r y * E, fun u v => by rw [map_add, smul_add, Matrix.mul_add, Matrix.add_mul]; rfl⟩,
    fun c u => show A * (2 : ℝ) • continuousLinearMapProj_2 r (c • u) * E = c • (A * (2 : ℝ) • continuousLinearMapProj_2 r u * E) by
      rw [map_smul, smul_comm, Matrix.mul_smul, Matrix.smul_mul]⟩ (A * ζ * E)).imp fun C => And.imp_right fun k y m i j => ?_
  rw [(e y (aIdentity_5 m)).2, Matrix.mul_add, Matrix.add_mul]
  exact k y i j
theorem subgroupEquivMembership (S : Matrix (idealMvPowerSeries_2 g) (Fin g) ℝ) : (fun y : D.X => (subgroupEquiv (τ y) S : ℂ)) ∈ MeasurableConditionSubsemiringDep D := by
  obtain ⟨C, c0, k⟩ := invEqRightInvEIdentityEq h (-(Sᵀ * J (Fin g) ℝ)) S
  refine ⟨g.factorial * C ^ g, g, by positivity, fun y => ?_⟩
  have := det_le (abv := AbsoluteValue.abs) (k y y.2)
  rwa [Fintype.card_fin, nsmul_eq_mul, mul_pow, ← mul_assoc, Matrix.neg_mul, Matrix.mul_assoc Sᵀ, ← Matrix.mul_neg, AbsoluteValue.abs_apply,
    ← Real.norm_eq_abs, ← norm_real] at this

theorem mulEqZero_35 (a : D.IsCompactIndLinearIndependentYData) (m : x ∈ a.K) (i j : Fin a.m) : continuousLinearMapProj_2 r (cardIdentity_2 (a.N i)) * continuousLinearMapProj_2 r (cardIdentity_2 (a.N j)) = 0 := by
  obtain ⟨ζ, -, -, -, e⟩ := h.cenImpl
  obtain ⟨R, hR⟩ := a.valuationLePow
  have k : ∀ c : MatrixMvPolynomialCondition a.m ℝ, (∀ j, 0 ≤ c j) → continuousLinearMapProj_2 r (Yv a c) * continuousLinearMapProj_2 r (Yv a c) = 0 := fun c c0 => Matrix.ext fun u v => by
    have addBound_2 := (continuousLinearMapProj_2 r).continuous_of_finiteDimensional
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : MatrixMvPolynomialCondition D.n ℝ) R).exists_bound_of_continuousOn (f := fun w =>
      ((((2 : ℝ) • continuousLinearMapProj_2 r w + ζ) * continuousLinearMapProj_2 r (Yv a c) + continuousLinearMapProj_2 r (Yv a c) * ((2 : ℝ) • continuousLinearMapProj_2 r w + ζ)) u v,
        (((2 : ℝ) • continuousLinearMapProj_2 r w + ζ) * ((2 : ℝ) • continuousLinearMapProj_2 r w + ζ) + 1) u v)) (Continuous.continuousOn (by fun_prop))
    by_contra z
    have z0 := abs_pos.2 z
    obtain ⟨t, t1, t2⟩ : ∃ t : ℝ, 1 ≤ t ∧ 2 * |C| < t * |(continuousLinearMapProj_2 r (Yv a c) * continuousLinearMapProj_2 r (Yv a c)) u v| :=
      ⟨2 * |C| / _ + 1, le_add_of_nonneg_left (by positivity), by rw [add_mul, div_mul_cancel₀ _ z0.ne']; linarith⟩
    have p : ∀ j, 0 ≤ t * c j := fun j => mul_nonneg (by linarith) (c0 j)
    obtain ⟨y, hy⟩ := a.pos (fun j => I * (t * c j : ℝ)) (fun j => by simpa using p j) x (a.existsValuationSubringAlgebraMap.2 m)
    have k1Impl := norm_prod_le_iff.1 ((hC _ (mem_closedBall_zero_iff.2 (hR _ p x m y hy))).trans (le_abs_self C))
    have k2Impl := ((coefficientNormInProof_2 g).1 _ (singleInProof_4 h hy.1)).1
    rw [show (∑ j, (t * c j / 2) • fun i => (a.N j i : ℝ)) = (t / 2) • Yv a c by
      simp only [Yv, Finset.smul_sum, smul_smul, H.toREqCardIdentity, div_mul_eq_mul_div], show (2 : ℝ) • continuousLinearMapProj_2 r (y + (t / 2) • Yv a c) + ζ =
        ofRealIdentity (τ y) + t • continuousLinearMapProj_2 r (Yv a c) by rw [(e y (aIdentity_5 hy.1)).2, map_add, map_smul, castInProof_3]; module] at k1Impl
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, k2Impl, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_le] at k1Impl
    rcases abs_cases ((continuousLinearMapProj_2 r (Yv a c) * continuousLinearMapProj_2 r (Yv a c)) u v) with ⟨w, -⟩ | ⟨w, -⟩ <;> rw [w] at t2 <;>
      nlinarith [k1Impl.1.1, k1Impl.1.2, k1Impl.2.1, k1Impl.2.2, abs_nonneg C]
  have s : ∀ i j : Fin a.m, (0 : ℝ) ≤ (Pi.single i 1 : MatrixMvPolynomialCondition a.m ℝ) j := fun i j => by by_cases e : j = i <;> simp [e]
  have k1Impl := fun i => k _ (s i)
  have k2Impl := k (Pi.single i 1 + Pi.single j 1) fun l => add_nonneg (s i l) (s j l)
  have k3 := (mulIdentity_1158 h (cardIdentity_2 (a.N i)) (cardIdentity_2 (a.N j))).2
  rw [show Yv a _ = Yv a (Pi.single i 1) + Yv a (Pi.single j 1) by simp only [Yv, Pi.add_apply, add_smul, Finset.sum_add_distrib],
    map_add, add_mul, mul_add, mul_add, k1Impl, k1Impl, H.singleEqCardIdentity, H.singleEqCardIdentity] at k2Impl
  rw [cardIdentityIdentity_6, (a.mvPolynomialNeAeval i j i).1, show cardIdentity_2 0 = 0 from map_zero (mkCardIdentity _), map_zero] at k3
  linear_combination (norm := module) (2 : ℝ)⁻¹ • k2Impl + (2 : ℝ)⁻¹ • k3

theorem subgroupEquivIdentity_15 (a : D.IsCompactIndLinearIndependentYData) : ∃ S, submoduleInProof_23 S ∧ ∀ x ∈ a.K, ∀ c (s : ℝ) y, ComapIdentitySubmoduleCondition D (G a c s) x y → subgroupEquiv (τ y) S = subgroupEquiv (τ x) S := by
  have e : ∀ j, toR (∑ k, (a.N j k : ℚ) • r k) = continuousLinearMapProj_2 r (cardIdentity_2 (a.N j)) := fun j => Matrix.ext fun u v => by
    simp [toR, continuousLinearMapProj_2, Fintype.linearCombination_apply, Matrix.sum_apply]
  let ι : matrixSymplecticGroup g ℚ →+* matrixSymplecticGroup g ℝ := (Rat.castHom ℝ).mapMatrix
  have inj : Function.Injective ι := Matrix.map_injective Rat.cast_injective
  obtain ⟨S, s1, s2⟩ := zeroLocusNeEval (n := fun j : a.K × Fin a.m => ∑ k, (a.N j.2 k : ℚ) • r k) (fun j => inj (by
    rw [map_add, map_mul, map_mul, map_zero, show ι (J (Fin g) ℚ) = J (Fin g) ℝ by ext (i | i) (j | j) <;> simp [ι, J, one_apply, apply_ite]]
    exact (e j.2 ▸ (mulIdentity_1158 h _ 0).1 : SubringIsHomogeneousOneData (toR _)))) fun i j => inj ((map_mul ι _ _).trans
      ((congrArg₂ _ (e _) (e _)).trans ((mulEqZero_35 h a i.1.2 _ _).trans (map_zero ι).symm)))
  refine ⟨S, s1, fun x m c s y t => congrArg det (sub_eq_zero.1 ?_)⟩
  have z : continuousLinearMapProj_2 r (s • Yv a c) * S = 0 := by
    simp only [Yv, map_smul, map_sum, Matrix.smul_mul, Matrix.sum_mul, ← e, fun j => s2 (⟨x, m⟩, j), smul_zero, Finset.sum_const_zero]
  have k : ∀ v : MatrixMvPolynomialCondition D.n ℝ, Sᵀ * (J (Fin g) ℝ * continuousLinearMapProj_2 r ⁅s • Yv a c, v⁆) * S = 0 := fun v => by
    rw [← (mulIdentity_1158 h _ v).2, mul_sub, ← mul_assoc, eq_neg_of_add_eq_zero_right (mulIdentity_1158 h _ v).1]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, z, Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg]
    rw [← Matrix.mul_assoc, ← transpose_mul, z, transpose_zero, Matrix.zero_mul, neg_zero, sub_zero]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, matrixInProof_17, matrixInProof_17, neg_sub_neg, ← neg_sub, ← mul_sub, R.aevalDistinct h (aIdentity_5 t.1) (aIdentity_5 (a.existsValuationSubringAlgebraMap.2 m)),
    AutomorphicForms.Y.yIdentity_3 (H.starEqX a c s ▸ t :), H.addIdentity_202, add_assoc, add_sub_cancel_left]
  simp only [map_add, map_smul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, k,
    smul_zero, add_zero, neg_zero]

variable (polynomialMvPolynomial : intermediateFieldInProof D 1 τ p b 𝒥)
include polynomialMvPolynomial
theorem existsLog {𝒯 : _} (L : SiegelModularVarieties.MatrixZModCondition g M 𝒯) {P : MvPolynomial _ ℂ} (a : P.IsHomogeneous (2 * b)) :
    (fun y => 𝒥 y * MvPolynomial.eval (spanBound M (τ y)) P) ∈ D.castGtDet := by
  obtain ⟨C₀, c0, e⟩ := polynomialMvPolynomial.idealEqLog
  obtain ⟨_, -, C, c1, k⟩ := derivativeInProof_5 L
  obtain ⟨C₁, c2, k1Impl⟩ := invEqRightInvEIdentityEq h (1 : matrixSymplecticGroup g ℝ) (J (Fin g) ℝ)
  obtain ⟨C₂, k2Impl⟩ := evalIdentity_80 a
  obtain ⟨C₃, c, k3, -⟩ := (H.distBound_5 D).2.2.2.2
  simp only [Matrix.one_mul] at k1Impl
  refine iffAndCongrRightAbsNonneg.2 ⟨(mvPolynomialInProof_2.differentiableAtGtTop D).mul_mem polynomialMvPolynomial.differentiableAtGtTop.1 (matrixAIdentityGt h polynomialMvPolynomial ((SiegelModularVarieties.submoduleMatrix_24 g M 𝒯 L).2.2.2.2.2.2.2 _ P a).differentiableAtGtTop),
    addMemOneMemMem (ψ := fun y => C₀ * C₂ ^ 2 * (C * C₁ ^ g) ^ b * |C₃| ^ p * (1 + ‖y.1‖) ^ (g * b + c * p))
      ⟨_, _, by positivity, fun y => ((norm_real _).trans (abs_of_nonneg (by positivity))).le⟩ fun y => ?_⟩
  have n0 := (singleInProof_4 h y.2).2.det_pos
  have g0Impl := valuePos_19 y.2
  have n1 : 0 ≤ isUnitIffEval M (τ y) := by rw [isUnitIffEval]; positivity
  calc _ = ‖𝒥 y‖ ^ 2 * ‖MvPolynomial.eval (spanBound M (τ y)) P‖ ^ 2 * 1 ^ p := by rw [one_pow, mul_one, ← mul_pow, ← norm_mul]
    _ ≤ ‖𝒥 y‖ ^ 2 * (C₂ * ‖spanBound M (τ y)‖ ^ (2 * b)) ^ 2 * (|C₃| * (1 + ‖y.1‖) ^ c * cardEqT D y) ^ p := by
      gcongr
      exacts [k2Impl _, (k3 y y.2).2.2.2.1.trans (by gcongr; exact le_abs_self _)]
    _ = C₀ * C₂ ^ 2 * isUnitIffEval M (τ y) ^ b * (|C₃| * (1 + ‖y.1‖) ^ c) ^ p := by
      rw [mul_pow _ (cardEqT D y), mul_comm _ (cardEqT D y ^ p), mul_mul_mul_comm, e y (aIdentity_5 y.2), isUnitIffEval]
      ring
    _ ≤ C₀ * C₂ ^ 2 * (C * (C₁ * (1 + ‖y.1‖)) ^ g) ^ b * (|C₃| * (1 + ‖y.1‖) ^    c) ^ p := by
      gcongr
      exact (k _ (singleInProof_4 h y.2)).2 _ (by positivity) (k1Impl y y.2)
    _ = _ := by
      beta_reduce
      generalize 1 + ‖y.1‖ = t
      ring

theorem chartImpl (L : MatrixZModCondition D Γ Y) (hf : mvPowerSeries_2 D Γ 1 (p * k) f) (a : D.IsCompactIndLinearIndependentYData) : ∃ S C, submoduleInProof_23 S ∧ ∀ y ∈ a.set,
    idealEqLog D (p * k) f y ^ 2 * subgroupEquiv (τ y) S ^ (b * k) ≤ C := by
  obtain ⟨C₀, c0, e⟩ := polynomialMvPolynomial.idealEqLog
  obtain ⟨S, s1, s2⟩ := subgroupEquivIdentity_15 h a
  obtain ⟨C, k1Impl⟩ := cBound_38 L hf a
  obtain ⟨A, c, a0, k2Impl⟩ := subgroupEquivMembership h S
  obtain ⟨ρ, k3⟩ := a.existsValuationSubringAlgebraMap.1.isBounded.exists_norm_le
  have n := fun y m => R.valueNeZero_11 h c0 e (aIdentity_5 (y := y) m)
  have e1 : ∀ y ∈ D.X, ‖primrecGtEncode (τ y) S ^ b / 𝒥 y ^ 1‖ ^ 2 = C₀⁻¹ * subgroupEquiv (τ y) S ^ b * cardEqT D y ^ p := fun y m => by
    rw [norm_div, div_pow, pow_one, div_eq_iff (pow_ne_zero _ (norm_ne_zero_iff.2 (n y m))), mul_assoc, mul_comm (cardEqT D y ^ p), e y (aIdentity_5 m),
      norm_pow, pow_right_comm, ← valuationLtIsAlgebraic (singleInProof_4 h m) s1.1, mul_mul_mul_comm, inv_mul_cancel₀ c0.ne', one_mul, mul_pow]
  have m1 : (fun y => primrecGtEncode (τ y) S ^ b / 𝒥 y ^ 1) ∈ D.castGtDet := iffAndCongrRightAbsNonneg.2 ⟨AutomorphicForms.P.powGt ((mvPolynomialInProof_2.differentiableAtGtTop D).pow_mem (matrixAIdentityGt h polynomialMvPolynomial (u := (primrecGtEncode · S))
    (R.differentiableGtDet fun i j => by
      simp only [mul_apply, matrixInProof_36, Fintype.sum_sum_type, fromCols_apply_inl, fromCols_apply_inr, Matrix.neg_apply, of_apply]
      fun_prop).differentiableOn) b) polynomialMvPolynomial.differentiableAtGtTop.1 n 1, addMemOneMemMem (ψ := fun y => C₀⁻¹ * subgroupEquiv (τ y) S ^ b) (by
        simp only [ofReal_mul, ofReal_pow]
        exact (MeasurableConditionSubsemiringDep D).smul_mem ((MeasurableConditionSubsemiringDep D).pow_mem (subgroupEquivMembership h S) b) (C₀⁻¹ : ℝ)) fun y => (e1 y y.2).trans_le
          (mul_le_of_le_one_right (mul_nonneg (inv_pos.2 c0).le (pow_pos (subgroupEquivPos (singleInProof_4 h y.2) s1) b).le)
            (pow_le_one₀ (valuePos_19 y.2).le (oneBound_33 y.2)))⟩
  have prodEqMul : f * (fun y => primrecGtEncode (τ y) S ^ b / 𝒥 y ^ 1) ^ k ∈ D.castGtDet := (AutomorphicForms.P.subalgebraInProof_6 D).mul_mem (arithmeticActionIff.1 hf).1 ((AutomorphicForms.P.subalgebraInProof_6 D).pow_mem m1 k)
  refine ⟨S, C ^ 2 * (A * (1 + ρ) ^ c) ^ (b * k), s1, fun y ⟨t, t0, x, m, tr⟩ => ?_⟩
  have hx := a.existsValuationSubringAlgebraMap.2 m
  have u : ∀ ζ : ℂ, 0 ≤ ζ.im → ∃ y, ComapIdentitySubmoduleCondition D (G a t ζ) x y := fun ζ z =>
    a.pos (ζ • comapIdentity t) (fun j => by simpa [comapIdentity] using mul_nonneg z (t0 j)) x hx
  have e2 : ∀ ζ y, ComapIdentitySubmoduleCondition D (G a t ζ) x y → ‖TopIsAlgebraicCondition a t 0 (f * (fun y => primrecGtEncode (τ y) S ^ b / 𝒥 y ^ 1) ^ k) x ζ‖ ^ 2 =
      C₀⁻¹ ^ k * (idealEqLog D (p * k) f y ^ 2 * subgroupEquiv (τ y) S ^ (b * k)) := fun ζ y v => by
    rw [TopIsAlgebraicCondition, pow_zero, div_one, trdegIdentity auImpl hx (H.lieInProof_4 _ _ _) v, Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow, mul_pow, pow_right_comm,
      e1 y v.1, H.powEqFinrank]
    ring
  obtain ⟨A', e', grImpl⟩ := H.normBoundInProof_61 (k := 0) hx u prodEqMul
  have intermediateFieldFrame := (norm_nonneg _).trans (k3 x m)
  have := pow_le_pow_left₀ (norm_nonneg _) (H.matrixIdentity_203 (M := √(C₀⁻¹ ^ k * (C ^ 2 * (A * (1 + ρ) ^ c) ^ (b * k))))
    (fun ζ z => (u ζ z).elim fun _ v => (H.analyticAtInProof_16 hx v prodEqMul.1).differentiableAt) grImpl fun s => Real.le_sqrt_of_sq_le (by
      have v := H.traceEqSum_2 a t hx s
      have := (subgroupEquivPos (singleInProof_4 h hx) s1).le
      rw [e2 _ _ v, s2 x m _ _ _ v]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ H.valueNonneg_88 (k1Impl x m _ _ _ v) 2) (pow_le_pow_left₀ this
        ((re_le_norm (subgroupEquiv (τ x) S : ℝ)).trans ((k2Impl ⟨x, hx⟩).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (add_le_add le_rfl (k3 x m)) c) a0))) _) (by positivity) (sq_nonneg C)) (by positivity))) 2
  rw [Real.sq_sqrt (by positivity), e2 I y tr] at this
  exact le_of_mul_le_mul_left this (by positivity)

omit h polynomialMvPolynomial
theorem logHeightBound (boundedDegreePolynomial : SiegelModularVarieties.SubringBaseCondition) (fractionRingAlgebraMap : SiegelModularVarieties.SubmoduleIsHomogeneousCondition) (red : SubmoduleIsHomogeneousCondition) (sg : AnalyticAtFderivCondition) (up : CoreConditionArithmeticAction) : IsAlgClosedMvPolynomialCondition := fun g => (maxIdentity boundedDegreePolynomial fractionRingAlgebraMap g).imp fun M₀ =>
    And.imp_right fun lv M M0 d D r τ B q p b 𝒥 s h polynomialMvPolynomial => ⟨fun N n P => (lv _ (Nat.mul_pos M0 n) (d.mul_right N)).elim fun _ L =>
      existsLog h polynomialMvPolynomial L, fun Γ Y k f L hf => by
  obtain ⟨𝒯, L₀⟩ := lv M M0 d
  obtain ⟨Γ₁, Y₁, L₁, u⟩ := coreConditionEqArithmeticAction up s h one_pos
  obtain ⟨R, -, hR⟩ := cardBound_12 (infLeLeftPosOfNeZero L L₁)
  obtain ⟨c, PP, c0, r1⟩ := red D
  choose 𝒞 f1 f2 using fun P => sg D P c c0
  choose S C s1 s2 using chartImpl h polynomialMvPolynomial L hf
  obtain ⟨C', hC⟩ := (((R.finite_toSet.preimage (f := ((↑) : D.subMembership 3 → _)) Subtype.val_injective.injOn).prod
    (PP.finite_toSet.biUnion fun P _ => f1 P)).image fun z => C (arithmeticActionImage auImpl (subgroupEquiv_2 z.1.2) z.2)).bddAbove
  obtain ⟨ε, e0, _, -, mvPolynomialInProof⟩ := derivativeInProof_5 L₀
  obtain ⟨C₀, c1, e⟩ := polynomialMvPolynomial.idealEqLog
  refine ⟨√(|C'| / (ε ^ (b * k) * C₀ ^ k)), fun y m => ?_⟩
  obtain ⟨γ, g1, P, g2, continuousLinearMapInProof⟩ := r1 y m
  obtain ⟨a, a1, t, t0, x, a2, a3⟩ := f2 P _ continuousLinearMapInProof
  obtain ⟨δ, d1, d2, d3⟩ := hR γ g1
  obtain ⟨ε', -, mulLePow⟩ := u _ d3.2
  have k1Impl := (s2 (arithmeticActionImage auImpl (subgroupEquiv_2 d2) a) (arithmeticAction δ (arithmeticAction γ y)) ⟨t, t0, arithmeticAction δ x, Set.mem_image_of_mem _ a2, (AutomorphicForms.Y.subringExtIdentity auImpl (subgroupEquiv_2 d2) a _).symm.subst
    (motive := fun Z => D.subringInProof_7 Z _ _) (AutomorphicForms.Y.subringExtSubring auImpl (subgroupEquiv_2 d2) a _ (a.existsValuationSubringAlgebraMap.2 a2) a3).2⟩).trans
    ((hC ⟨(⟨δ, d2⟩, a), ⟨d1, Set.mem_biUnion g2 a1⟩, rfl⟩).trans (le_abs_self _))
  have k2Impl := (mvPolynomialInProof _ (fMemAdjoin ε' (singleInProof_4 h m))).1 _ (s1 (arithmeticActionImage auImpl (subgroupEquiv_2 d2) a))
  rw [← AutomorphicForms.P.arithmeticActionIdentity, FixedLocusForms.ModCastBetaReduceTheory.arithmeticActionIdentity_17 H.distBound_5 (L.1 d3.1) m ((arithmeticActionIff.1 hf).2 _ d3.1 _ m), mulLePow y m, H.powEqFinrank] at k1Impl
  rw [arithmeticActionEqNorm L₀ _ (singleInProof_4 h m)] at k2Impl
  generalize subgroupEquiv (SiegelModularVarieties.arithmeticActionImpl ε'.1 (τ y)) (S (arithmeticActionImage auImpl (subgroupEquiv_2 d2) a)) = w at k1Impl k2Impl
  haveI : Nonempty (SiegelModularVarieties.toLexInProof g M) := ⟨fun _ => ⟨0, M0⟩⟩
  have g0Impl := valuePos_19 m
  have n0 := (singleInProof_4 h m).2.det_pos
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (belowMax (spanBound M (τ y)) (𝒥 y) (2 * b)) k) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (pow_pos g0Impl (p * k))
  calc _ = ‖f y‖ ^ 2 * cardEqT D y ^ (p * k) * ε ^ (b * k) * C₀ ^ k := by ring
    _ ≤ ‖f y‖ ^ 2 * cardEqT D y ^ (p * k) * (isUnitIffEval M (τ y) * w) ^ (b * k) * C₀ ^ k := by gcongr
    _ = ‖f y‖ ^ 2 * cardEqT D y ^ (p * k) * w ^ (b * k) * (isUnitIffEval M (τ y) ^ (b * k) * C₀ ^ k) := by ring
    _ ≤ |C'| * (isUnitIffEval M (τ y) ^ (b * k) * C₀ ^ k) := mul_le_mul_of_nonneg_right k1Impl (by rw [isUnitIffEval]; positivity)
    _ = |C'| * ‖spanBound M (τ y)‖ ^ (4 * b * k) * (C₀ * ((τ y).map im).det ^ b) ^ k := by rw [isUnitIffEval]; ring
    _ = _ := by rw [← e y (aIdentity_5 m)]; ring⟩

end PureShimura.InvariantKernel.U
