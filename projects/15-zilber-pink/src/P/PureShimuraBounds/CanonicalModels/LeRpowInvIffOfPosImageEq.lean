import P.InvariantKernelsAndNorms.FixedLocusForms.SubringMatrixCondition
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.TendstoUniformlyOnHasSum
import P.IntegralShimuraModels.AutomorphicGradedModel.SpecIdentity

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CanonicalModels.TransLeTransEqTheory
open PureShimura PureShimura.Dt PureShimura.L PureShimura.AdelicGaloisAction.ShimuraDatumOperations Matrix Filter Topology MvPolynomial
open W (aevalIff_2 DenMatrixCondition matrixInProof_6)
open InvariantKernel (mvPowerSeries_2 MatrixZModCondition)
open AutomorphicForms.P (subalgebraInProof_6)
open AdelicGaloisAction (isAlgebraicIff castInProof)
variable {D : Dt} {β β' : FlipCondition D.n ℚ} {d d' M : ℕ}

theorem valuationEqAeval (h : ∀ i j, (β i j).den ∣ d) : ∃ A : FlipCondition D.n ℤ, isAlgebraicIff A = (d : ℚ) • β := by
  choose c hc using h
  refine ⟨of fun i j => c i j * (β i j).num, Matrix.ext fun i j => ?_⟩
  rw [Matrix.smul_apply, hc i j, Nat.cast_mul, smul_eq_mul, mul_right_comm, Rat.den_mul_eq_num, mul_comm]
  simp
theorem cjImpl (h : ∀ x, β * ad D.L ℚ x = ad D.L ℚ (β *ᵥ x) * β) (im : (matrixInProof_4 β).mulVec '' D.X = D.X) (i : β * β' = 1) (i' : β' * β = 1)
    (a : ∀ i j, (β i j).den ∣ d) (b : ∀ i j, (β' i j).den ∣ d') {γ} (g : γ ∈ D.subMembership (M * (d * d'))) :
    ∃ δ ∈ D.subMembership M, idealIdentity ℝ δ * matrixInProof_4 β = matrixInProof_4 β * idealIdentity ℝ γ := by
  obtain ⟨A, a⟩ := valuationEqAeval a
  obtain ⟨B, b⟩ := valuationEqAeval b
  have o : ∀ (c : ℕ) (Z : FlipCondition D.n ℤ), isAlgebraicIff (1 + (c : ℤ) • Z) = 1 + (c : ℚ) • isAlgebraicIff Z := fun c Z => by
    ext i j; simp [one_apply, -zsmul_eq_mul, -natCast_zsmul]
  have k : ∀ γ ∈ D.subMembership (M * (d * d')), ∃ G : FlipCondition D.n ℤ, expSym M G 1 ∧ isAlgebraicIff G = β * algebraMapIffMul γ * β' := fun γ g => by
    choose Z z using (((canonicalHeights D _).1 γ).1 g).2
    refine ⟨1 + (M : ℤ) • (A * of Z * B), fun i j => by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl, ?_⟩
    have : algebraMapIffMul γ = isAlgebraicIff (1 + ((M * (d * d') : ℕ) : ℤ) • of Z) := congrArg isAlgebraicIff (eq_add_of_sub_eq' (Matrix.ext z))
    rw [this, o, o, mulIdentity_7, mulIdentity_7, a, b]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, i, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Nat.cast_mul,
      mul_comm (d : ℚ)]
  obtain ⟨G, c, f⟩ := k γ g
  obtain ⟨G', -, f'⟩ := k _ (inv_mem g)
  have s : isAlgebraicIff G * β = β * algebraMapIffMul γ := by rw [f, Matrix.mul_assoc, i', Matrix.mul_one]
  have gg : G * G' = 1 := injectiveInProof_5 (by
    rw [mulIdentity_7, f', ← Matrix.mul_assoc, ← Matrix.mul_assoc, s, Matrix.mul_assoc β, show algebraMapIffMul γ * algebraMapIffMul γ⁻¹ = 1 from (idealIdentityIdentity γ).1,
      Matrix.mul_one, i]
    exact (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)
  have auImpl := (((canonicalHeights D _).1 γ).1 g).1
  have s' : idealIdentity ℝ (⟨G, G', gg, mul_eq_one_comm.1 gg⟩ : memPts D.n) * matrixInProof_4 β = matrixInProof_4 β * idealIdentity ℝ γ := by
    have q : ∀ γ : memPts D.n, idealIdentity ℝ γ = matrixInProof_4 (algebraMapIffMul γ) := fun γ => Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
    rw [q, q, ← mulIdentity_4, ← mulIdentity_4]; exact congrArg matrixInProof_4 s
  refine ⟨_, ((canonicalHeights D M).1 _).2 ⟨⟨fun x => injectiveInProof_5 ?_, ?_⟩, c⟩, s'⟩
  · rw [mulIdentity_7, mulIdentity_7, castRingHomEq_3, castRingHomEq_3, castInProof, f]
    exact mulLeAdd_4 (mulVecMulVecOneMulVec h i i') (mulLeAdd_4 ((canonicalHeights D M).2 γ auImpl).2.2.1 h) _
  · refine (congrArg _ im.symm).trans (.trans ?_ ((congrArg _ auImpl.2).trans im))
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun x _ => (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x) s').trans (mulVec_mulVec _ _ _).symm)
theorem ofRealMembership {g : FlipCondition D.n ℝ} (h : ∀ y ∈ D.X, g *ᵥ y ∈ D.X) {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} (m : f ∈ D.castGtDet) (a : D.OpensDifferentiableAtToMulData fun y => f (g *ᵥ y)) :
    (fun y => f (g *ᵥ y)) ∈ D.castGtDet := by
  obtain ⟨-, C, k, b⟩ := m
  obtain ⟨A, p, e⟩ := g.mulVecLin.toContinuousLinearMap.bound
  refine ⟨a, |C| * (1 + A) ^ k, k, fun y hy => (b _ (h y hy)).trans ?_⟩
  have : ‖g *ᵥ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg C)
theorem hslImpl (kroneckerMapEqTrace : InvariantKernel.ModelClosedConditionCondition) (tr : InvariantKernel.FlipClosedCondition) (D : Dt) (α : FlipCondition D.n ℚ) (N : ℕ) (h : D.subsemiringDep D α) (a : DenMatrixCondition N α) (b : DenMatrixCondition N α⁻¹) :
    ∃ (q : ℕ) (j : _ → ℂ), 0 < q ∧ q ≤ N ^ 2 ∧ (∀ y ∈ D.X, j y ≠ 0) ∧ ∀ M k f, D.subringInProof_4 M k f →
      (D.subringInProof_4 (M * q) k fun y => j y ^ k * f (aevalIff_2 α y)) ∧ ∃ g, D.subringInProof_4 (M * q) k g ∧ ∀ y ∈ D.X, f y = j y ^ k * g (aevalIff_2 α y) := by
  obtain ⟨d, d0, d1, a⟩ := a
  obtain ⟨d', hslInProof, hAlgebraMapEqHd, b⟩ := b
  obtain ⟨α', i, i'⟩ := subsemiringDepEqMul h.1 h.2.1
  rw [inv_eq_right_inv i] at b
  have v : ∀ y, matrixInProof_4 α' *ᵥ matrixInProof_4 α *ᵥ y = y := fun y => by rw [mulVec_mulVec, ← mulIdentity_4, i', matrixEqOne, one_mulVec]
  obtain ⟨bjImpl, -, -, ho, j, j1Impl, j2Impl, hValuationSubringGtPowerSeries, hPowerSeriesGt⟩ := tr D D (matrixInProof_4 α) ⟨(rank_of_isUnit _ (mulVec_injective_iff_isUnit.1 (bijectiveSubsetMatrix h).1.1)).trans
    (Fintype.card_fin _), rfl, matrixIdentity_14 h.2.2, h.2.2.2 _ AutomorphicForms.P.mvPolynomialEqSum⟩
  have instValuationSubring_2 : (matrixInProof_4 α').mulVec '' D.X = D.X := by
    conv_lhs => rw [← bjImpl.image_eq, Set.image_image]
    simp only [v, Set.image_id']
  have j0Impl : ∀ y ∈ D.X, j y ≠ 0 := fun y m z => ((kroneckerMapEqTrace D y m).2.2.1 y m).2.1 (by rw [(kroneckerMapEqTrace D y m).2.1, ← (hValuationSubringGtPowerSeries y m).1, z]; simp)
  have co : ∀ {L} γ, ∀ δ ∈ D.subMembership L, idealIdentity ℝ δ * matrixInProof_4 α = matrixInProof_4 α * idealIdentity ℝ γ → ∀ y ∈ D.X, arithmeticAction δ (matrixInProof_4 α *ᵥ y) = matrixInProof_4 α *ᵥ arithmeticAction γ y ∧
      D.castGt (idealIdentity ℂ δ) (matrixInProof_4 α *ᵥ y) * j y = j (arithmeticAction γ y) * D.castGt (idealIdentity ℂ γ) y := fun γ δ m e y hy => by
    have u := (((canonicalHeights D _).1 δ).1 m).1
    have := (hPowerSeriesGt _ _ e).2.2 ⟨AutomorphicForms.P.idealIdentity_19 u, fun y hy => u.2.le ⟨y, hy, rfl⟩⟩ y hy
    simp only [InvariantKernel.mvPolynomialInProof_22, idealIdentity, Matrix.map_map, Function.comp_def, Complex.ofReal_intCast] at this
    exact ⟨(mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ y) e).trans (mulVec_mulVec _ _ _).symm), this⟩
  refine ⟨d * d', fun y => (j y)⁻¹, Nat.mul_pos d0 hslInProof, (Nat.mul_le_mul d1 hAlgebraMapEqHd).trans_eq (sq N).symm, fun y m => inv_ne_zero (j0Impl y m),
    fun M k f m => ⟨⟨(subalgebraInProof_6 D).mul_mem ((subalgebraInProof_6 D).pow_mem j2Impl k) (ofRealMembership bjImpl.mapsTo m.1 ((ho f).1 m.1.1)), fun γ g y hy => ?_⟩,
      fun x => (j ^ k * f) (matrixInProof_4 α' *ᵥ x), ⟨?_, fun δ g x hx => ?_⟩, fun y hy => ?_⟩⟩
  · obtain ⟨δ, g', e⟩ := cjImpl h.2.2.1 bjImpl.image_eq i i' a b g
    obtain ⟨e1, e2⟩ := co γ δ g' e y hy
    have z := j0Impl _ (((((canonicalHeights D _).1 γ).1 g).1).2.le ⟨y, hy, rfl⟩)
    show _ * f (matrixInProof_4 α *ᵥ _) = _ * (_ * f (matrixInProof_4 α *ᵥ _))
    rw [← e1, m.2 δ g' _ (bjImpl.mapsTo hy), eq_mul_inv_iff_mul_eq₀ (j0Impl y hy) |>.2 e2, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow,
      mul_assoc (j _), inv_mul_cancel_left₀ z]
  · have u := (subalgebraInProof_6 D).mul_mem ((subalgebraInProof_6 D).pow_mem j1Impl k) m.1
    exact ofRealMembership (fun y hy => instValuationSubring_2.le ⟨y, hy, rfl⟩) u ((ho _).2 (by simpa only [v] using u.1))
  · obtain ⟨y, hy, rfl⟩ := bjImpl.surjOn hx
    obtain ⟨γ, g', e⟩ := cjImpl (mulVecMulVecOneMulVec h.2.2.1 i i') instValuationSubring_2 i' i b a (mul_comm d d' ▸ g)
    obtain ⟨e1, e2⟩ := co γ δ g (by
      rw [← mul_one (matrixInProof_4 α * _), ← matrixEqOne, ← i', mulIdentity_4, mul_assoc, ← mul_assoc (idealIdentity ℝ γ), e, ← mul_assoc, ← mul_assoc, ← mulIdentity_4, i, matrixEqOne,
        one_mul]) y hy
    simp only [e1, v, Pi.mul_apply, Pi.pow_apply]
    rw [m.2 γ g' y hy, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, e2]
  · show _ = _ * (j ^ k * f) (matrixInProof_4 α' *ᵥ matrixInProof_4 α *ᵥ y)
    rw [v, Pi.mul_apply, Pi.pow_apply, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero k (j0Impl y hy))]

theorem oneIdentity_20 (hc : Lie.PtsBijOnCondition) (D : Dt) (y) (hy : y ∈ D.X) : ∀ᶠ p in 𝓝 (y, y), p.1 ∈ D.X → ∀ γ ∈ D.subMembership 3, p.2 = arithmeticAction γ p.1 → γ = 1 := by
  obtain ⟨C, C0, h⟩ := AutomorphicForms.P.existsArithmeticActionSqrtBound (D := D) hc
  obtain ⟨B, hB⟩ := exists_nat_ge (C * ((1 + (‖y‖ + 1)) * (1 + (‖y‖ + 1))))
  have f : {γ : memPts D.n | ∀ i j, γ.1 i j ∈ Set.Icc (-B : ℤ) B}.Finite := (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ =>
    Set.finite_Icc (-B : ℤ) B).preimage (f := fun γ : memPts D.n => γ.1) Units.val_injective.injOn
  filter_upwards [(eventually_all_finite f).2 fun γ _ => eventually_all.2 fun n : y - arithmeticAction γ y ≠ 0 =>
    (show ContinuousAt (fun p : MatrixMvPolynomialCondition D.n ℝ × MatrixMvPolynomialCondition D.n ℝ => p.2 - idealIdentity ℝ γ *ᵥ p.1) (y, y) by fun_prop).eventually_ne n,
    (continuousAt_fst.norm.eventually_lt continuousAt_const (lt_add_one ‖y‖)),
    (continuousAt_snd.norm.eventually_lt continuousAt_const (lt_add_one ‖y‖))] with p a b c m γ g e
  refine congrArg Subtype.val (AutomorphicForms.P.vEqAlgebraicIndependent canonicalHeights dvd_rfl hy ⟨γ, g⟩ (by_contra fun n => a γ (fun i j => abs_le.1 ?_)
    (sub_ne_zero.2 (Ne.symm n)) (sub_eq_zero.2 e)))
  have := h γ (((canonicalHeights D 3).1 γ).1 g).1 _ m i j
  rw [← e] at this
  exact_mod_cast this.trans (le_trans (by gcongr) hB)

theorem evalIdentity_80 {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {k : ℕ} (h : P.IsHomogeneous k) (v : ι → ℂ) :
    ‖eval v P‖ ≤ (∑ m ∈ P.support, ‖P.coeff m‖) * ‖v‖ ^ k := by
  rw [eval_eq, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun m a => (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [h.degree_eq_sum_deg_support a, norm_prod, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) _)
theorem normLeRange_5 {n : ℕ} {a : ℕ → ℂ} {c : ℕ → ℝ} {z : ℂ} {t : ℝ} (t0 : 0 ≤ t) (c0 : ∀ m, 0 ≤ c m) (h : ∀ m, ‖a m‖ ≤ c m * t ^ (n - m))
    (e : ∑ m ∈ Finset.range n, a m * z ^ m + z ^ n = 0) : ‖z‖ ≤ (∑ m ∈ Finset.range n, c m + 1) * t := not_lt.1 fun l => by
  have s := mul_nonneg (Finset.sum_nonneg fun m (_ : m ∈ Finset.range n) => c0 m) t0
  rw [add_mul, one_mul] at l
  have z0 : 0 < ‖z‖ := by linarith
  have : ‖z‖ ^ n * ‖z‖ ≤ ‖z‖ ^ n * ((∑ m ∈ Finset.range n, c m) * t) := by
    conv_lhs => rw [← norm_pow, eq_neg_of_add_eq_zero_right e, norm_neg, ← norm_mul, Finset.sum_mul]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun m k => ?_
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 k)
    have := h m
    have u : t ^ r ≤ ‖z‖ ^ r := pow_le_pow_left₀ t0 (by linarith) r
    have := c0 m
    rw [show m + r + 1 - m = r + 1 by omega] at *
    calc _ = ‖a m‖ * (‖z‖ ^ m * ‖z‖) := by rw [norm_mul, norm_mul, norm_pow, mul_assoc]
      _ ≤ c m * (‖z‖ ^ r * t) * (‖z‖ ^ m * ‖z‖) := by gcongr; exact le_trans ‹_› (by rw [pow_succ]; gcongr)
      _ = _ := by ring
  linarith [le_of_mul_le_mul_left this (pow_pos z0 n)]
theorem normBoundInProof_27 (bs : SubringBaseCondition) (singleMembership : FixedLocusForms.SubringMatrixCondition_4) (D : Dt) (k : ℕ) (κ : Type) [Fintype κ] (u : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) (mvPolynomialInProof : 0 < k)
    (h : ∀ j f, D.subringInProof_4 3 (k * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖u y‖ ^ j) : (∀ y ∈ D.X, u y ≠ 0) ∧
    ∀ Γ Y j f, MatrixZModCondition D Γ Y → mvPowerSeries_2 D Γ 1 (k * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖u y‖ ^ j := by
  obtain ⟨r, θ, 𝒯, b⟩ := bs D 3 three_pos dvd_rfl
  obtain ⟨w, finsuppStrictBound, primeInProof⟩ := b.full
  choose C hC using fun i => h w (fun y => θ y i ^ k) (mul_comm w k ▸ (primeInProof k _).2 ⟨X i ^ k, isHomogeneous_X_pow i k, by simp⟩)
  have t : ∀ y ∈ D.X, ‖θ y‖ ^ k ≤ ‖C‖ * ‖u y‖ ^ w := fun y hy => (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (by positivity)
    (Nat.cast_pos.2 mvPolynomialInProof)).1 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (Real.le_rpow_inv_iff_of_pos (norm_nonneg _)
      (by positivity) (Nat.cast_pos.2 mvPolynomialInProof)).2 (by
        rw [Real.rpow_natCast, ← norm_pow]
        exact (hC i y hy).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (norm_le_pi_norm C i)) (by positivity))))
      |>.trans' (Real.rpow_natCast _ _).ge
  refine ⟨fun y hy z => b.model.ne y hy (by simpa [z, finsuppStrictBound.ne', mvPolynomialInProof.ne'] using (t y hy).antisymm (by simp [z, finsuppStrictBound.ne'])),
    fun Γ Y j f l s => ?_⟩
  obtain ⟨A, -, hA⟩ := singleMembership D 3 w r θ three_pos dvd_rfl finsuppStrictBound (fun i => mul_one w ▸ (primeInProof 1 _).2 ⟨X i, isHomogeneous_X ℂ i, by simp⟩)
    fun k f m => let ⟨_, p, e⟩ := (primeInProof k f).1 m; ⟨_, fun y hy => e y hy ▸ evalIdentity_80 p _⟩
  have fx : ∀ y ∈ D.X, y ∈ W.subgroupRingAut D (matrixInProof_6 1) := fun y m => ⟨m, by rw [show matrixInProof_6 1 = 1 from matrixEqOne, one_mulVec]⟩
  have m := (subalgebraInProof_6 D).pow_mem (show f ∈ D.castGtDet from ⟨s.1.1, s.1.2.imp fun _ h => h.imp fun _ h y m => h y (fx y m)⟩) w
  obtain ⟨P, p1, p2, p3Impl⟩ := hA Γ Y (k * j) (f ^ w) l ⟨⟨m.1, m.2.imp fun _ h => h.imp fun _ h y m => h y m.1⟩, fun γ g c y m => by
    rw [Pi.pow_apply, Pi.pow_apply, s.2 γ g c y m, mul_pow, ← pow_mul, mul_comm w]⟩
  obtain ⟨B, constantZeroImpl, hB⟩ := A.mulVecLin.toContinuousLinearMap.bound
  obtain ⟨E, subalgebraInProof_4, hE⟩ : ∃ E, 0 ≤ E ∧ ∀ y ∈ D.X, ‖f y ^ w‖ ≤ E * ‖A *ᵥ θ y‖ ^ (k * j) := ⟨_, by positivity, fun y hy =>
    normLeRange_5 (a := fun m => eval (A *ᵥ θ y) (P.coeff m)) (n := P.natDegree) (by positivity)
      (fun m => Finset.sum_nonneg fun μ (_ : μ ∈ (P.coeff m).support) => norm_nonneg ((P.coeff m).coeff μ))
      (fun m => by rw [← pow_mul, mul_comm (k * j)]; exact evalIdentity_80 (p2 m).1 _) (by
        simpa [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, p1.leadingCoeff] using p3Impl y hy)⟩
  refine ⟨E * (B ^ k * ‖C‖) ^ j + 1, fun y hy => le_of_pow_le_pow_left₀ finsuppStrictBound.ne' (by positivity) ?_⟩
  have a : ‖A *ᵥ θ y‖ ≤ B * ‖θ y‖ := hB _
  have := t y hy
  calc _ ≤ E * (B * ‖θ y‖) ^ (k * j) := (norm_pow _ _).ge.trans ((hE y hy).trans (by gcongr))
    _ ≤ E * (B ^ k * (‖C‖ * ‖u y‖ ^ w)) ^ j := by rw [pow_mul, mul_pow]; gcongr
    _ = E * (B ^ k * ‖C‖) ^ j * (‖u y‖ ^ j) ^ w := by ring
    _ ≤ _ := by
      rw [mul_pow _ _ w]; gcongr
      exact (le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (le_add_of_nonneg_left (by positivity)) finsuppStrictBound.ne')

end PureShimuraBounds.CanonicalModels.TransLeTransEqTheory
