import P.PureShimuraVarieties.LieLattices.FilterEqOne
import P.PureShimuraVarieties.GaloisActionOnPoints.EvalEqProdRootsGrw
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord

set_option autoImplicit false
noncomputable section
namespace PureShimura.AutomorphicForms.B
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties (ex)
open PureShimura.N (IsUnitCondition ComapIdentitySubmoduleCondition SubfieldCountableCondition EqvSymCondition)
open PureShimura.AutomorphicForms.P (mvPolynomialEqSum mulEqArithmeticAction)
open PureShimura.AutomorphicForms.Y (starRingEndEqPadicAlgCl mono subringExt_2 mulIdentity_6 oneIdentity_12)
variable {D : Dt}

def NormedAddCommGroupNormedSpace_2 (g : FlipCondition D.n ℂ) (C : ℝ) (c : ℕ) : Prop := ∀ y ∈ D.X,
  (∀ γ, ArithmeticActionCondition_2 D.L D.y₀ γ → 1 ≤ C * (1 + ‖y‖) ^ c * ‖D.castGt (g * adjoinEqA D γ) y‖) ∧ ∀ T : ℝ, 1 ≤ T → ∀ s : Finset (D.X → ℂ),
    (∀ φ ∈ s, ∃ γ, ArithmeticActionCondition_2 D.L D.y₀ γ ∧ (φ = fun x => D.castGt (g * adjoinEqA D γ) x.1) ∧ ‖D.castGt (g * adjoinEqA D γ) y‖ ≤ T) →
      (s.card : ℝ) ≤ C * ((1 + ‖y‖) * T) ^ c
abbrev toLexInProof (M : ℕ) (g : FlipCondition D.n ℂ) : Type := {φ : D.X → ℂ // ∃ γ ∈ D.subMembership M, φ = fun x => D.castGt (g * adjoinEqA D γ) x.1}
theorem castMatrix_2 (γ δ : memPts D.n) : adjoinEqA D (γ * δ) = adjoinEqA D γ * adjoinEqA D δ := SymplecticEmbeddingZilberPink.B.idealIdentityIdentity_2 γ δ
theorem maxNonnegative_2 : adjoinEqA D 1 = 1 := SymplecticEmbeddingZilberPink.B.idealIdentityEqOne

theorem powerSeriesEqTeichmuller (cn : BasisAevalIdentityCondition) (lv : F.CanonicalHeightsImpl) (smImpl : CastGtCardCondition) (M : ℕ) {g : FlipCondition D.n ℂ} {C : ℝ} {c : ℕ} (h : NormedAddCommGroupNormedSpace_2 g C c) :
    ∃ (ι : Type) (G : ι → FlipCondition D.n ℂ) (i₁ : ι), (∀ y ∈ D.X, D.castGt (G i₁) y = D.castGt g y ∧ ∀ i, D.castGt (G i) y ≠ 0) ∧
      ∀ k, 2 * c + 2 ≤ k → D.subringInProof_4 M k (fun y => ∑' i, 1 / D.castGt (G i) y ^ k) ∧
        ∀ y ∈ D.X, Summable fun i => ‖1 / D.castGt (G i) y ^ k‖ := by
  choose γ hγ eγ using fun φ : toLexInProof M g => φ.2
  have ia := fun δ (h : δ ∈ D.subMembership M) => (((lv D M).1 δ).1 h).1
  have ev : ∀ i y (hy : y ∈ D.X), D.castGt (g * adjoinEqA D (γ i)) y = i.1 ⟨y, hy⟩ := fun i y hy => (congrFun (eγ i) ⟨y, hy⟩).symm
  have co := fun δ h y hy => (cn D).1 _ (mulEqArithmeticAction (ia δ h)).1 y hy _ ((mulEqArithmeticAction (ia δ h)).2.2 y hy)
  have am := fun δ h y hy => ((mulEqArithmeticAction (ia δ h)).2.2 y hy).1
  refine ⟨_, fun i => g * adjoinEqA D (γ i), ⟨_, 1, one_mem _, rfl⟩, fun y hy => ⟨?_, fun i e => ?_⟩, fun k hk => ?_⟩
  · refine (ev _ y hy).trans ?_
    show D.castGt (g * adjoinEqA D 1) y = _
    rw [maxNonnegative_2, mul_one]
  · have := (h y hy).1 _ (ia _ (hγ i))
    rw [show D.castGt (g * adjoinEqA D (γ i)) y = 0 from e, norm_zero, mul_zero] at this
    exact absurd this (by norm_num)
  obtain ⟨s1, s2⟩ := smImpl D _ (fun i => g * adjoinEqA D (γ i)) (fun _ _ => 1) (max C 1) c
    (fun _ => ⟨fun _ => 1, differentiableOn_const _, fun _ _ => rfl⟩) (fun y hy => ⟨fun i =>
      ⟨((h y hy).1 _ (ia _ (hγ i))).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) (norm_nonneg _)), norm_one.le.trans (one_le_mul_of_one_le_of_one_le (le_max_right _ _)
          (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (norm_nonneg _))
            (le_add_of_nonneg_right (norm_nonneg _)))))⟩, fun T hT s hs => by
      have := (h y hy).2 T hT (s.map (Function.Embedding.subtype _)) fun φ hφ => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hφ
        exact ⟨_, ia _ (hγ i), eγ i, hs i hi⟩
      rw [Finset.card_map] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩) k hk
  refine ⟨⟨s1, fun δ hδ y hy => ?_⟩, fun y hy => (s2 {y} (Set.singleton_subset_iff.2 hy) isCompact_singleton 1
    one_pos).elim fun _ h => (h y rfl).1⟩
  obtain ⟨r, zMod_7⟩ : ∃ r : ∀ δ ∈ D.subMembership M, toLexInProof M g → toLexInProof M g, ∀ δ h i, ∀ x ∈ D.X,
      D.castGt (g * adjoinEqA D (γ (r δ h i))) x = D.castGt (g * adjoinEqA D (γ i * δ)) x :=
    ⟨fun δ h i => ⟨_, γ i * δ, mul_mem (hγ i) h, rfl⟩, fun δ h i x hx => ev _ x hx⟩
  have rr : ∀ δ δ' h h', δ * δ' = 1 → ∀ i, r δ' h' (r δ h i) = i := fun δ δ' h h' e i => Subtype.ext (funext fun x => by
    rw [← ev _ x.1 x.2, ← ev _ x.1 x.2, zMod_7 _ _ _ _ x.2, castMatrix_2, ← mul_assoc, (co δ' h' _ x.2).2.1, zMod_7 _ _ _ _ (am δ' h' _ x.2),
      ← (co δ' h' _ x.2).2.1, mul_assoc, ← castMatrix_2, mul_assoc, e, mul_one])
  show ∑' i, 1 / D.castGt (g * adjoinEqA D (γ i)) (arithmeticAction δ y) ^ k = D.castGt (adjoinEqA D δ) y ^ k * ∑' i, 1 / D.castGt (g * adjoinEqA D (γ i)) y ^ k
  rw [← (Equiv.mk (r δ hδ) (r δ⁻¹ (inv_mem hδ)) (rr _ _ _ _ (mul_inv_cancel _)) (rr _ _ _ _ (inv_mul_cancel _))).tsum_eq
    fun i => 1 / D.castGt (g * adjoinEqA D (γ i)) y ^ k, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [Equiv.coe_fn_mk, zMod_7 _ _ _ _ hy, castMatrix_2, ← mul_assoc, (co δ hδ y hy).2.1, mul_pow, one_div, one_div, mul_inv,
    mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ (co δ hδ y hy).1), mul_one]

theorem val (auImpl : SubfieldCountableCondition) (cn : BasisAevalIdentityCondition) (lv : F.CanonicalHeightsImpl) (smImpl : CastGtCardCondition) (M : ℕ) {g : FlipCondition D.n ℂ} {C : ℝ} {c : ℕ} (h : NormedAddCommGroupNormedSpace_2 g C c)
    (a : D.IsCompactIndLinearIndependentYData) (hg : ∀ z, D.natDegreeNeEval_2 D.y₀ * g * D.e2 (a.subringExt z) = D.natDegreeNeEval_2 D.y₀ * g) {x : MatrixMvPolynomialCondition D.n ℝ} (hx : x ∈ D.X) :
    ∃ k f l, 0 < k ∧ D.subringInProof_4 M k f ∧ l ≠ 0 ∧ ∀ y : ℝ → MatrixMvPolynomialCondition D.n ℝ, (∀ t : ℝ, 0 ≤ t → D.subringInProof_7 (a.subringExt fun _ => I * t) x (y t)) →
      Tendsto (fun t : ℝ => f (y t) / D.castGt (D.e2 (a.subringExt fun _ => I * t)) x ^ k) atTop (𝓝 l) := by
  obtain ⟨ι, G, i₁, h1, h2⟩ := powerSeriesEqTeichmuller cn lv smImpl M h
  choose p hp using fun i => starRingEndEqPadicAlgCl a (G i) 1 x
  have hp : ∀ i ζ, (p i).eval ζ = D.castGt (G i * D.e2 (a.subringExt fun _ => ζ)) x := fun i ζ => (hp i ζ).trans (by
    rw [show (ζ • 1 : Fin a.m → ℂ) = fun _ => ζ from funext fun _ => mul_one ζ])
  choose l hl using fun i => mvPolynomialIffHyperfilter (p i)
  have co := fun z y t => (cn D).1 _ (subringExt_2 auImpl a z) x hx y t
  have ne : ∀ i (ζ : ℂ), 0 ≤ ζ.im → (p i).eval ζ ≠ 0 := fun i ζ hζ => by
    obtain ⟨y, t⟩ := a.pos (fun _ => ζ) (fun _ => hζ) x hx
    rw [hp, (co _ y t).2.1]
    exact mul_ne_zero ((h1 y t.1).2 i) (co _ y t).1
  have valuationLePow : ∀ t : ℝ, 0 ≤ t → ∀ i, ‖((p i).eval (I * t))⁻¹‖ ≤ ‖D.castGt (G i) x‖⁻¹ := fun t ht i => by
    have := mono ((p i).comp (Polynomial.X * Polynomial.C (t : ℂ))) fun ζ hζ => by
      rw [Polynomial.eval_comp]
      exact ne i _ (by simpa using mul_nonneg ht hζ)
    simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, zero_mul] at this
    rw [hp i 0, show (a.subringExt fun _ => 0) = 0 by simp [Dt.IsCompactIndLinearIndependentYData.subringExt], oneIdentity_12, mul_one] at this
    rw [norm_inv]
    exact inv_anti₀ (norm_pos_iff.2 ((h1 x hx).2 i)) this
  have nm : ∀ k i, ‖D.castGt (G i) x‖⁻¹ ^ k = ‖1 / D.castGt (G i) x ^ k‖ := fun k i => by
    rw [one_div, norm_inv, norm_pow, inv_pow]
  have l1 : l i₁ ≠ 0 := by
    rw [tendsto_nhds_unique (hl i₁) (tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun t ht =>
      congrArg Inv.inv (show D.castGt g x = _ from ?_)))]
    · exact inv_ne_zero ((h1 x hx).1 ▸ (h1 x hx).2 i₁)
    · obtain ⟨y, t⟩ := a.pos (fun _ => I * t) (fun _ => by simpa using ht) x hx
      rw [hp, (co _ y t).2.1, (h1 y t.1).1, ← (co _ y t).2.1, Dt.castGt, Dt.castGt, ← mul_assoc (D.natDegreeNeEval_2 D.y₀), hg]
  obtain ⟨m, hm⟩ := finrankEqSubmodule l (2 * c + 2) (Summable.of_nonneg_of_le (fun _ => by positivity) (fun i =>
    (pow_le_pow_left₀ (norm_nonneg _) (le_of_tendsto (hl i).norm ((eventually_ge_atTop 0).mono fun t ht => valuationLePow t ht i))
      _).trans_eq (nm _ i)) ((h2 _ le_rfl).2 x hx)) l1
  obtain ⟨f1, f2⟩ := h2 (2 * c + 2 + m) (Nat.le_add_right _ _)
  refine ⟨_, _, _, by omega, f1, hm, fun y hy => (tendsto_tsum_of_dominated_convergence (f2 x hx)
    (fun i => (hl i).pow _) ((eventually_ge_atTop 0).mono fun t ht i => ?_)).congr'
      ((eventually_ge_atTop 0).mono fun t ht => ?_)⟩
  · rw [norm_pow, ← nm]
    exact pow_le_pow_left₀ (norm_nonneg _) (valuationLePow t ht i) _
  · refine Eq.trans (tsum_congr fun i => ?_) tsum_div_const
    rw [hp, (co _ _ (hy t ht)).2.1, inv_pow, mul_pow, div_div, one_div]

theorem normEqExp_4 (M : ℕ) (z : ℂ) : ‖ex (z / (2 * M))‖ = Real.exp (-(Real.pi / M * z.im)) := by
  rw [ex, norm_exp, show 2 * (Real.pi : ℂ) * I * (z / (2 * M)) = ((Real.pi / M : ℝ) : ℂ) * (I * z) by push_cast; ring,
    re_ofReal_mul]
  simp

theorem isOpenMemTarget (ch : EqvSymCondition) (auImpl : SubfieldCountableCondition) (cn : BasisAevalIdentityCondition) (matrixInProof_30 : IsCompactIsOpenCondition) {M : ℕ} (M0 : 0 < M) (a : D.IsCompactIndLinearIndependentYData) {x₀ : MatrixMvPolynomialCondition D.n ℝ}
    (hx : x₀ ∈ D.X) {k f} {l : ℂ} (hf : D.subringInProof_4 M k f) (analyticAtInProof : l ≠ 0)
    (h : ∀ y : ℝ → MatrixMvPolynomialCondition D.n ℝ, (∀ t : ℝ, 0 ≤ t → D.subringInProof_7 (a.subringExt fun _ => I * t) x₀ (y t)) →
      Tendsto (fun t : ℝ => f (y t) / D.castGt (D.e2 (a.subringExt fun _ => I * t)) x₀ ^ k) atTop (𝓝 l)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ x in 𝓝[D.X] x₀, ∀ z y, (∀ j, R ≤ (z j).im) → D.subringInProof_7 (a.subringExt z) x y →
      ‖l‖ / 2 * ‖D.castGt (D.e2 (a.subringExt z)) x‖ ^ k ≤ ‖f y‖ := by
  obtain ⟨η, hValuePos_3, O, oneMemPow, powBoundInProof, -, H⟩ := matrixInProof_30 D M a {x₀} M0 isCompact_singleton (Set.singleton_subset_iff.2 hx)
  obtain ⟨Θ, analyticAtGtPolynomial, e, -⟩ := H k f hf
  have oneBound : D.co D.y₀ x₀ ∈ O := powBoundInProof ⟨_, rfl, rfl⟩
  have addBound_2 := (analyticAtGtPolynomial (0, D.co D.y₀ x₀) ⟨mem_ball_self (Real.exp_pos _), oneBound⟩).continuousAt
  have pM : 0 < Real.pi / M := div_pos Real.pi_pos (Nat.cast_pos.2 M0)
  have mapMulMulNeZeroEq : Tendsto (fun t : ℝ => Real.exp (-(Real.pi / M * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop pM)
  choose! y hy using fun (t : ℝ) (ht : 0 ≤ t) => a.pos (fun _ => I * t) (fun _ => by simpa using ht) x₀ hx
  have v : Θ (0, D.co D.y₀ x₀) = l := by
    refine tendsto_nhds_unique ((addBound_2.tendsto.comp ((tendsto_pi_nhds.2 fun _ => ?_ :
      Tendsto (fun (t : ℝ) (_ : Fin a.m) => ex (I * t / (2 * M))) atTop (𝓝 0)).prodMk_nhds tendsto_const_nhds)).congr'
        ((eventually_ge_atTop 0).mono fun t ht => ?_)) (h y hy)
    · exact tendsto_zero_iff_norm_tendsto_zero.2 (mapMulMulNeZeroEq.congr fun t => by rw [normEqExp_4]; simp)
    · exact eq_div_of_mul_eq (pow_ne_zero _ ((cn D).1 _ (subringExt_2 auImpl a _) x₀ hx _ (hy t ht)).1)
        (e x₀ hx oneBound (fun _ => I * t) _ (fun _ => by simpa using (neg_lt_zero.2 hValuePos_3).trans_le ht) (hy t ht))
  have := addBound_2.norm.eventually (lt_mem_nhds (show ‖l‖ / 2 < ‖Θ (0, D.co D.y₀ x₀)‖ from v ▸ half_lt_self (norm_pos_iff.2 (v ▸ analyticAtInProof))))
  rw [nhds_prod_eq] at this
  obtain ⟨A, hA, B, hB, AB⟩ := eventually_prod_iff.1 this
  obtain ⟨r, tendstoGtAtTop, hr⟩ := Metric.eventually_nhds_iff.1 hA
  obtain ⟨R, intermediateFieldFrame, hR⟩ := ((eventually_ge_atTop 0).and (mapMulMulNeZeroEq.eventually (gt_mem_nhds tendstoGtAtTop))).exists
  refine ⟨R, intermediateFieldFrame, ?_⟩
  filter_upwards [(((ch D).1 _ mvPolynomialEqSum).1 x₀ hx).eventually (hB.and (oneMemPow.mem_nhds oneBound)), self_mem_nhdsWithin] with x b hX z y hz t
  rw [← e x hX b.2 z y (fun j => (neg_lt_zero.2 hValuePos_3).trans_le (intermediateFieldFrame.trans (hz j))) t, norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_right (AB (hr ?_) b.1).le (by positivity)
  rw [dist_zero_right, pi_norm_lt_iff tendstoGtAtTop]
  exact fun j => (normEqExp_4 M _).trans_lt
    ((Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hz j) pM.le))).trans_lt hR)

theorem comp (auImpl : SubfieldCountableCondition) (a : D.IsCompactIndLinearIndependentYData) {z z' : Fin a.m → ℂ} {x x' y} (hx : x ∈ D.X) (t : D.subringInProof_7 (a.subringExt z') x x') :
    D.subringInProof_7 (a.subringExt z) x' y ↔ D.subringInProof_7 (a.subringExt (z + z')) x y := by
  have := mulIdentity_6 auImpl hx (subringExt_2 auImpl a z') t (y' := y) (subringExt_2 auImpl a z)
  rwa [← (auImpl D).2.1] at this

def shift (hc : IsClosed D.X) (auImpl : SubfieldCountableCondition) (a : D.IsCompactIndLinearIndependentYData) {R : ℝ} (intermediateFieldFrame : 0 ≤ R) {K : Set (MatrixMvPolynomialCondition D.n ℝ)} (hK : IsCompact K)
    (s : K ⊆ a.K) : D.IsCompactIndLinearIndependentYData where
  m := a.m
  N := a.N
  K := {y | ∃ x ∈ K, D.subringInProof_7 (a.subringExt fun _ => I * R) x y}
  existsValuationSubringAlgebraMap := ⟨by
    obtain ⟨B, hB⟩ := a.valuationLePow
    have c1 : Continuous (comapIdentity : MatrixMvPolynomialCondition D.n ℝ → _) := continuous_pi fun i => continuous_ofReal.comp (continuous_apply i)
    have c2 : Continuous D.ofRealIdentity_2 := (SymplecticEmbeddingZilberPink.B.matrixInProof_14 D.L ℂ).continuous_of_finiteDimensional.comp c1
    have c3Impl : Continuous D.natDegreeNeEval_2 := (((c2.const_smul I).add (c2.pow 2)).const_smul (2 : ℂ)⁻¹).neg.congr fun _ => rfl
    have ofNatCond : Continuous fun p : MatrixMvPolynomialCondition D.n ℝ × MatrixMvPolynomialCondition D.n ℝ => comapIdentity p.2 - D.e2 (a.subringExt fun _ => I * R) *ᵥ comapIdentity p.1 :=
      (c1.comp continuous_snd).sub (continuous_const.matrix_mulVec (c1.comp continuous_fst))
    have := ((hK.prod (isCompact_closedBall (-∑ j, (R / 2) • fun i => (a.N j i : ℝ)) B)).inter_right
      ((hc.preimage continuous_snd).inter (isClosed_eq ((c3Impl.comp continuous_snd).matrix_mulVec ofNatCond) ofNatCond))).image
        continuous_snd
    refine (congrArg IsCompact (Set.ext fun y => ⟨?_, ?_⟩)).mp this
    · rintro ⟨p, ⟨m, t⟩, rfl⟩
      exact ⟨p.1, m.1, t⟩
    · rintro ⟨x, hx, t⟩
      refine ⟨(x, y), ⟨⟨hx, ?_⟩, t⟩, rfl⟩
      rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add]
      exact hB (fun _ => R) (fun _ => intermediateFieldFrame) x (s hx) y t, fun _ ⟨_, _, t⟩ => t.1⟩
  ind := a.ind
  mvPolynomialNeAeval := a.mvPolynomialNeAeval
  pos := a.pos
  valuationLePow := by
    obtain ⟨B, hB⟩ := a.valuationLePow
    refine ⟨B + ‖∑ j, (R / 2) • fun i => (a.N j i : ℝ)‖, fun t ht x' ⟨x, hx, t1⟩ y t2 => ?_⟩
    have t3Impl := (comp auImpl a (z := fun j => I * t j) (a.existsValuationSubringAlgebraMap.2 (s hx)) t1).1 t2
    rw [show ((fun j => I * t j) + fun _ => I * R : Fin a.m → ℂ) = fun j => I * (t j + R : ℝ) from funext fun j => by
      simp [mul_add]] at t3Impl
    refine le_trans (le_of_eq_of_le (congrArg _ ?_) (norm_sub_le _ _)) (add_le_add
      (hB (fun j => t j + R) (fun j => add_nonneg (ht j) intermediateFieldFrame) x (s hx) y t3Impl) le_rfl)
    simp only [add_div, add_smul, Finset.sum_add_distrib]
    abel

theorem mvPolynomialCondInr (hc : Lie.PtsBijOnCondition) (ch : EqvSymCondition) (auImpl : SubfieldCountableCondition) (lv : F.CanonicalHeightsImpl) (cn : BasisAevalIdentityCondition) (subringInProof_501 : SubalgebraCastGtCondition) (smImpl : CastGtCardCondition) (matrixInProof_30 : IsCompactIsOpenCondition) (sq : UltrafilterFilterCondition_2)
    (subringInProof_84 : MinpolyIdentitySliceCondition) (powEqRange : SubringExtCastGtCondition) : SubmoduleSubmoduleSubringCondition := by
  intro D M P c U y₁ M0 c0 hU
  refine (filterEqOne {y | y ∈ D.submoduleSubmodule U y₁ ∧ D.KillingFormToSubmoduleCondition P c y} {a : D.IsCompactIndLinearIndependentYData | a.K ⊆ D.submoduleSubmodule U y₁ ∧ (∀ j, zeroLocusGt (a.N j) ∈ U) ∧
    ∃ k f, 0 < k ∧ D.subringInProof_4 M k f ∧ SubmoduleCondition a k f} Dt.IsCompactIndLinearIndependentYData.set fun 𝒰 hS => ?_).imp fun 𝒞 h =>
      ⟨h.2.1, fun y a b => h.2.2 y ⟨a, b⟩, h.1⟩
  obtain ⟨a, b, x₀, h, pb, hN, hSubmoduleBound, algebraMapRatFunc, -, ev⟩ := sq D P c U y₁ 𝒰 c0 hU hS
  obtain ⟨g, C, c', g1, g2⟩ := powEqRange D b x₀ h pb
  have hx := pb.mem.1
  choose ρ hρ using fun j => (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((pb.top _).1 (hN j).2)
  obtain ⟨k, f, l, mvPolynomialInProof, hf, analyticAtInProof, tendstoGtCoeff⟩ := val auImpl cn lv smImpl M g2 a (fun z => by
    refine (congrArg (D.natDegreeNeEval_2 D.y₀ * g * D.e2 ·) (funext fun q => ?_)).trans (g1 fun i => ∑ j, z j * ρ j i)
    have : ∀ j, (a.N j q : ℂ) = ∑ i, ρ j i * (b.N i q : ℂ) := fun j => by
      simpa [isAdicCompleteIdeal, zeroLocusGt] using congrArg ofReal (congrFun (hρ j) q).symm
    simp only [Dt.IsCompactIndLinearIndependentYData.subringExt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, this, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm) hx
  obtain ⟨R, intermediateFieldFrame, finrankEqProd⟩ := isOpenMemTarget ch auImpl cn matrixInProof_30 M0 a hx hf analyticAtInProof tendstoGtCoeff
  have up := fun x hx => a.pos (fun _ => I * R) (fun _ => by simpa using intermediateFieldFrame) x hx
  have co := fun x hx y t => (cn D).1 _ (subringExt_2 auImpl a fun _ => I * R) x hx y t
  have j0Impl : 0 < ‖D.castGt (D.e2 (a.subringExt fun _ => I * R)) x₀‖ := (up x₀ hx).elim fun y t => norm_pos_iff.2 (co _ hx y t).1
  have cjImpl : ContinuousOn (D.castGt (D.e2 (a.subringExt fun _ => I * R))) D.X := by
    obtain ⟨φ, p1, p2⟩ := ((subringInProof_501 D).2.1 (D.e2 (a.subringExt fun _ => I * R))).1
    exact (p1.continuousOn.comp ((ch D).1 _ mvPolynomialEqSum).1 (Set.mapsTo_image _ _)).congr p2
  obtain ⟨r, tendstoGtAtTop, hr⟩ := (nhdsWithin_hasBasis nhds_basis_closedBall D.X).mem_iff.1
    (finrankEqProd.and ((cjImpl x₀ hx).norm.eventually (lt_mem_nhds (half_lt_self j0Impl))))
  obtain ⟨-, -, -, -, ws, -⟩ := subringInProof_84 D a U y₁ hU fun j => (hN j).1
  refine ⟨shift (hc _ _ _ D.mem).2.2.2.1 auImpl a intermediateFieldFrame (a.existsValuationSubringAlgebraMap.1.inter_left (isClosed_closedBall (x := x₀) (ε := r)))
    Set.inter_subset_right, ⟨fun y ⟨x, m, t⟩ => ws _ x y (hSubmoduleBound m.2) t, fun j => (hN j).1, k, f, mvPolynomialInProof, hf, _,
      mul_pos (half_pos (norm_pos_iff.2 analyticAtInProof)) (pow_pos (half_pos j0Impl) k), fun x' ⟨x, m, t⟩ (z : Fin a.m → ℂ) y
        (hz : ∀ j : Fin a.m, 0 ≤ (z j).im) (t' : D.subringInProof_7 (a.subringExt z) x' y) => (?_ : _ * ‖D.castGt (D.e2 (a.subringExt z)) x'‖ ^ k ≤ _)⟩,
    mem_of_superset (ev R _ (closedBall_mem_nhds x₀ tendstoGtAtTop)) fun y ⟨x, m, t, ht, tr⟩ => ?_⟩
  · have hX := a.existsValuationSubringAlgebraMap.2 m.2
    obtain ⟨n1, n2Impl⟩ := hr ⟨m.1, hX⟩
    refine le_trans ?_ (n1 _ y (fun j => by simpa using hz j) ((comp auImpl a (z := z) hX t).1 t'))
    rw [(auImpl D).2.1 a z fun _ => I * R, (co x hX x' t).2.1 (D.e2 (a.subringExt z)), norm_mul, mul_pow, mul_assoc, mul_comm (_ ^ k)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos j0Impl).le n2Impl.le k)
      (pow_nonneg (norm_nonneg _) k)) (half_pos (norm_pos_iff.2 analyticAtInProof)).le
  · obtain ⟨x', t'⟩ := up x (a.existsValuationSubringAlgebraMap.2 m.2)
    refine ⟨fun j => t j - R, fun j => sub_nonneg.2 (ht j), x', ⟨x, m, t'⟩,
      (comp auImpl a (z := fun j => I * (t j - R : ℝ)) (a.existsValuationSubringAlgebraMap.2 m.2) t').2 ?_⟩
    rwa [show ((fun j => I * (t j - R : ℝ)) + fun _ => I * R : Fin a.m → ℂ) = fun j => I * t j from funext fun j => by
      simp [mul_sub]]

theorem existsSubmoduleDual (sq : UltrafilterFilterCondition_2) : AnalyticAtFderivCondition := fun D P c c0 =>
  (filterEqOne {y | D.KillingFormToSubmoduleCondition P c y} Set.univ Dt.IsCompactIndLinearIndependentYData.set fun 𝒰 hS => by
    obtain ⟨a, -, x₀, -, -, -, -, -, -, ev⟩ := sq D P c ⊤ D.y₀ 𝒰 c0 ⟨mvPolynomialEqSum, fun _ _ _ _ => trivial, fun _ _ => L.yMemSubmodule⟩
      (mem_of_superset hS fun y h => ⟨⟨h.1, L.yMemSubmodule⟩, h⟩)
    exact ⟨a, trivial, mem_of_superset (ev 0 _ univ_mem) fun y ⟨x, m, t, ht, tr⟩ => ⟨t, ht, x, m.2, tr⟩⟩).imp
      fun _ h => h.2

end PureShimura.AutomorphicForms.B
