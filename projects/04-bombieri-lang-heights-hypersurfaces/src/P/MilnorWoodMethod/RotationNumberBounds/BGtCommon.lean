import P.MilnorWoodMethod.RotationNumberBounds.LevelBoundValuationIdentityOrderData

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.CoeffCondition
open Hyperbolic (Space detIdentity)
open CoversAndRothBounds

variable {X : Type} {n : ℕ}

private lemma univIdentity_30 (isOfFinOrderInProof_8 : Space n) (ρ : Fin n → ℝ) :
    starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ = univ.pi fun i => ball (isOfFinOrderInProof_8 i) (ρ i) := by
  ext ζ
  simp [starRingEndEqPadicAlgCl, dist_eq_norm]

private lemma isOpenInProof_8 (isOfFinOrderInProof_8 : Space n) (ρ : Fin n → ℝ) : IsOpen (starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ) := by
  rw [univIdentity_30]
  exact isOpen_set_pi finite_univ fun i _ => isOpen_ball

private lemma convexInProof_4 (isOfFinOrderInProof_8 : Space n) (ρ : Fin n → ℝ) : Convex ℝ (starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ) := by
  rw [univIdentity_30]
  exact convex_pi fun i _ => convex_ball _ _

private lemma ballInclusionInProof_4 {isOfFinOrderInProof_8 c : Space n} {ρ : Fin n → ℝ} {r : ℝ} (hr : 0 < r) (h₀ : isOfFinOrderInProof_8 ∈ ball c r)
    (hρ : ∀ i, ρ i ≤ r) : starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ ⊆ ball c (2 * r) := by
  intro ζ hζ
  rw [mem_ball, dist_pi_lt_iff (by linarith)]
  rw [mem_ball, dist_pi_lt_iff hr] at h₀
  intro i
  have h1 := hζ i
  have h2 := h₀ i
  rw [dist_eq_norm] at h2 ⊢
  calc ‖ζ i - c i‖ = ‖(ζ i - isOfFinOrderInProof_8 i) + (isOfFinOrderInProof_8 i - c i)‖ := by congr 1; ring
    _ ≤ ‖ζ i - isOfFinOrderInProof_8 i‖ + ‖isOfFinOrderInProof_8 i - c i‖ := norm_add_le _ _
    _ < ρ i + r := add_lt_add h1 h2
    _ ≤ 2 * r := by linarith [hρ i]

private lemma normEqProd_2 (a : Fin n → ℕ) (ζ : Space n) :
    ‖divNatInProof a ζ‖ = ∏ i, if 0 < a i then ‖ζ i‖ else 1 := by
  rw [divNatInProof, norm_prod, Finset.prod_filter]

private lemma valueNeZero_250 {a : Fin n → ℕ} {ζ : Space n} (h : divNatInProof a ζ ≠ 0) {i : Fin n}
    (hi : 0 < a i) : ζ i ≠ 0 := fun h0 =>
  h (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩) h0)

private lemma differentiableGtMvPolynomial (P : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ζ : Space n => MvPolynomial.eval ζ P := fun ζ =>
  ((AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℂ (Space n)) P) ζ
    (mem_univ _)).differentiableAt

private lemma isOpenInProof_9 (T : ValuationAlgebraMapNatTraceDualData X n) : IsOpen T.mvPolynomialEqAdjoin :=
  isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)

private lemma pullEqProj [TopologicalSpace X] (orderInProof_5 : TopologicalSpaceSpaceCondition_10) (orderInProof_6 : TopologicalSpaceMulActionCondition_9)
    {U : SpaceMvPolynomialIsCoveringMapOnData X n} {A : TowerConstantsImpl X} {T : ValuationAlgebraMapNatTraceDualData X n} {θ : X → ℝ} {a : Fin n → ℕ} (hU : U.IsConnectedCondition) (hT : T.MonoMonotoneFiniteSetoidData U)
    (hθ : T.IsomorphicImpl_2 θ fun ζ => (∏ i, ζ i ^ a i)⁻¹) (hdetImpl : A.LogConditionCondition_2 U θ) {isOfFinOrderInProof_8 : Space n} {ρ : Fin n → ℝ}
    (hsub : starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ ⊆ ball T.c (2 * T.r)) (hO : ∀ ζ ∈ starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ, ∀ i, 0 < a i → ζ i ≠ 0)
    (j : ℕ) (z : A.GenElimCondition j) (hz : A.proj j z = T.ι isOfFinOrderInProof_8) :
    ∃ τ, (T.V.pull (A.proj j)).IsOpenDifferentiableOnCondition (starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ ∩ T.mvPolynomialEqAdjoin) τ ∧ τ isOfFinOrderInProof_8 = z ∧
      ∀ ζ ∈ starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ ∩ T.mvPolynomialEqAdjoin, A.proj j (τ ζ) = T.ι ζ := by
  have circleMapInProof_4 := hT.2.2
  have hmono : ∀ ζ ∈ starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), MvPolynomial.eval (ζ + s • v) T.V.Δ ≠ 0) →
      ContinuousOnIccCondition A.G A.π (fun s => T.ι (ζ + s • v)) (· = 1) := by
    intro ζ hζ v hΔ
    have hLogBound_36 : Continuous fun s : ℂ => ζ + s • v := continuous_const.add (continuous_id.smul continuous_const)
    have hball : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ζ + s • v ∈ ball T.c (2 * T.r) := by
      refine nhdsWithin_le_nhds (hLogBound_36.continuousAt.preimage_mem_nhds ?_)
      simpa using isOpen_ball.mem_nhds (hsub hζ)
    have hdisc : AnalyticAtBallCondition T fun s => ζ + s • v :=
      ⟨analyticAt_const.add (analyticAt_id.smul analyticAt_const), by simpa using hsub hζ,
        (hball.and hΔ).mono fun s hs => ⟨hs.1, hs.2⟩⟩
    obtain ⟨lmulCharpoly_4, hordImpl⟩ := orderInProof_5 n X U T θ a _ hU hT hθ hdisc
    have hzeroImpl : ∑ i, a i * analyticOrderNatAt (fun s : ℂ => (ζ + s • v) i) 0 = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rcases Nat.eq_zero_or_pos (a i) with hi | hi
      · rw [hi, zero_mul]
      · have h0 : analyticOrderNatAt (fun s : ℂ => (ζ + s • v) i) 0 = 0 := by
          by_contra h
          exact hO ζ hζ i hi (by simpa using apply_eq_zero_of_analyticOrderNatAt_ne_zero h)
        rw [h0, mul_zero]
    have h := hdetImpl _ _ lmulCharpoly_4 hordImpl
    filter_upwards [h] with r hr γ hγ hπ g hg
    exact (hr γ hγ hπ g hg).2 (by rw [hzeroImpl]; simp)
  obtain ⟨-, hlift⟩ := orderInProof_6 n X A.Z A.G A.π T.ι (starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ) (fun ζ => MvPolynomial.eval ζ T.V.Δ)
    A.principal (isOpenInProof_8 isOfFinOrderInProof_8 ρ) (convexInProof_4 isOfFinOrderInProof_8 ρ) (differentiableGtMvPolynomial T.V.Δ).differentiableOn
    (circleMapInProof_4.2.1.mono fun ζ hζ => ⟨hsub hζ.1, hζ.2⟩) hmono
  obtain ⟨w, rfl⟩ := Quotient.exists_rep z
  obtain ⟨τ, hCardLeG, isSymmInProof_32, liftHomotopyInProof⟩ := hlift isOfFinOrderInProof_8 w hz
  refine ⟨fun ζ => (Quotient.mk'' (τ ζ) : A.GenElimCondition j), ⟨isOpenInProof_8 isOfFinOrderInProof_8 ρ |>.inter (isOpenInProof_9 T), ?_, ?_⟩,
    by simp [isSymmInProof_32], fun ζ _ => liftHomotopyInProof ζ⟩
  · exact continuous_quotient_mk'.comp_continuousOn (hCardLeG.mono fun ζ hζ => ⟨hζ.1, hζ.2.2⟩)
  · intro ζ hζ
    have hπ : A.proj j (Quotient.mk'' (τ ζ)) = T.ι ζ := liftHomotopyInProof ζ
    exact ⟨show A.proj j _ ∈ T.V.Ω by rw [hπ]; exact (circleMapInProof_4.2.2 ζ hζ.2).1,
      show T.V.p (A.proj j _) = ζ by rw [hπ]; exact (circleMapInProof_4.2.2 ζ hζ.2).2⟩

private lemma logHbound [TopologicalSpace X] (orderInProof_5 : TopologicalSpaceSpaceCondition_10) (orderInProof_6 : TopologicalSpaceMulActionCondition_9)
    {U : SpaceMvPolynomialIsCoveringMapOnData X n} {A : TowerConstantsImpl X} {T : ValuationAlgebraMapNatTraceDualData X n} {θ κ φ : X → ℝ} {a : Fin n → ℕ} (hU : U.IsConnectedCondition)
    (hT : T.MonoMonotoneFiniteSetoidData U) (hθ : T.IsomorphicImpl_2 θ fun ζ => (∏ i, ζ i ^ a i)⁻¹) (hdetImpl : A.LogConditionCondition_2 U θ) {j : ℕ}
    {f : A.GenElimCondition j → ℂ} {M C hfholInProof_5 : ℝ}
    (hcan : ∀ ζ ∈ T.mvPolynomialEqAdjoin, T.J (T.ι ζ) / divNatInProof a ζ ≠ 0 ∧
      |κ (T.ι ζ) - Real.log (‖T.J (T.ι ζ) / divNatInProof a ζ‖ ^ 2)| ≤ hfholInProof_5) (hC : 0 ≤ C * M)
    (hbound : ∀ (isOfFinOrderInProof_8 : Space n) (ρ : Fin n → ℝ) (τ : Space n → A.GenElimCondition j), (∀ i, 0 < ρ i) → isOfFinOrderInProof_8 ∈ T.mvPolynomialEqAdjoin →
      starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ ⊆ ball T.c (2 * T.r) → (T.V.pull (A.proj j)).IsOpenDifferentiableOnCondition (starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ ∩ T.mvPolynomialEqAdjoin) τ →
      (∀ ζ ∈ starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ ∩ T.mvPolynomialEqAdjoin, A.proj j (τ ζ) = T.ι ζ) →
        ‖f (τ isOfFinOrderInProof_8)‖ ^ 2 * ∏ i, ρ i ^ 2 ≤ C * M * Real.exp (φ (T.ι isOfFinOrderInProof_8)) * ‖T.J (T.ι isOfFinOrderInProof_8)‖ ^ 2)
    {z : A.GenElimCondition j} (hz : A.proj j z ∈ T.V.Ω) (hball : T.V.p (A.proj j z) ∈ ball T.c T.r)
    (hι : T.ι (T.V.p (A.proj j z)) = A.proj j z) :
    ‖f z‖ ^ 2 ≤ C * M * Real.exp hfholInProof_5 * ((‖T.c‖ + T.r + 1) / T.r) ^ (2 * n) *
      Real.exp (κ (A.proj j z) + φ (A.proj j z)) := by
  have hPullIdentity := hT.1.1
  have hr := hT.2.1
  set x := A.proj j z with hxdef
  set isOfFinOrderInProof_8 := T.V.p x
  set R := ‖T.c‖ + T.r + 1
  have hc0 := norm_nonneg T.c
  have hR1 : 1 ≤ R := by linarith
  have sqrtCard_3 : T.r ≤ R := by linarith
  set s := T.r / R with hsdef
  have hs0 : 0 < s := div_pos hr (by linarith)
  have hs1 : s ≤ 1 := (div_le_one (by linarith)).2 sqrtCard_3
  have hsr : s ≤ T.r := div_le_self hr.le hR1
  have hdom : isOfFinOrderInProof_8 ∈ T.mvPolynomialEqAdjoin := ⟨ball_subset_ball (by linarith) hball, hPullIdentity.2.1 _ hz⟩
  obtain ⟨hl, hκ⟩ := hcan isOfFinOrderInProof_8 hdom
  have hProdFilterIdentity : divNatInProof a isOfFinOrderInProof_8 ≠ 0 := fun h => hl (by rw [h, div_zero])
  have hnorm : ∀ i, ‖isOfFinOrderInProof_8 i‖ ≤ R := by
    intro i
    have h1 : ‖isOfFinOrderInProof_8 i - T.c i‖ < T.r := by
      rw [mem_ball, dist_pi_lt_iff hr] at hball
      simpa [dist_eq_norm] using hball i
    have h2 : ‖T.c i‖ ≤ ‖T.c‖ := norm_le_pi_norm T.c i
    calc ‖isOfFinOrderInProof_8 i‖ = ‖(isOfFinOrderInProof_8 i - T.c i) + T.c i‖ := by congr 1; ring
      _ ≤ ‖isOfFinOrderInProof_8 i - T.c i‖ + ‖T.c i‖ := norm_add_le      _ _
      _ ≤ R := by linarith
  set w : Fin n → ℝ := fun i => if 0 < a i then ‖isOfFinOrderInProof_8 i‖ else 1 with hw
  set ρ : Fin n → ℝ := fun i => s * w i with hρ
  have hDominantModulusEqLtOfLeOfNe : ∀ i, 0 < ρ i := by
    intro i
    refine mul_pos hs0 ?_
    simp only [hw]
    split_ifs with h
    · exact norm_pos_iff.2 (valueNeZero_250 hProdFilterIdentity h)
    · exact one_pos
  have hExpEqMinLeRight : ∀ i, ρ i ≤ T.r := by
    intro i
    simp only [hρ, hw]
    split_ifs with h
    · calc s * ‖isOfFinOrderInProof_8 i‖ ≤ s * R := mul_le_mul_of_nonneg_left (hnorm i) hs0.le
        _ = T.r := by rw [hsdef]; field_simp
    · linarith
  have hNormEqBy_8 : ∀ i, 0 < a i → ρ i ≤ ‖isOfFinOrderInProof_8 i‖ := by
    intro i hi
    simp only [hρ, hw, hi, ite_true]
    exact mul_le_of_le_one_left (norm_nonneg _) hs1
  have hsub : starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ ⊆ ball T.c (2 * T.r) := ballInclusionInProof_4 hr hball hExpEqMinLeRight
  have hO : ∀ ζ ∈ starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ, ∀ i, 0 < a i → ζ i ≠ 0 := by
    intro ζ hζ i hi h0
    have h1 := hζ i
    rw [h0, zero_sub, norm_neg] at h1
    linarith [hNormEqBy_8 i hi]
  obtain ⟨τ, hτ, isSymmInProof_32, liftHomotopyInProof⟩ := pullEqProj orderInProof_5 orderInProof_6 hU hT hθ hdetImpl hsub hO j z hι.symm
  have hB := hbound isOfFinOrderInProof_8 ρ τ hDominantModulusEqLtOfLeOfNe hdom hsub hτ liftHomotopyInProof
  rw [isSymmInProof_32, hι] at hB
  rw [hι] at hκ hl
  have hprodImpl : ∏ i, ρ i ^ 2 = s ^ (2 * n) * ‖divNatInProof a isOfFinOrderInProof_8‖ ^ 2 := by
    rw [normEqProd_2, ← Finset.prod_pow]
    simp only [hρ, mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, hw]
  have hValuePos_35 : ‖T.J x‖ ^ 2 ≤ Real.exp (κ x + hfholInProof_5) * ‖divNatInProof a isOfFinOrderInProof_8‖ ^ 2 := by
    have hpos : 0 < ‖T.J x / divNatInProof a isOfFinOrderInProof_8‖ ^ 2 := by positivity
    have differentiableOnEqExp : Real.log (‖T.J x / divNatInProof a isOfFinOrderInProof_8‖ ^ 2) ≤ κ x + hfholInProof_5 := by linarith [(abs_le.1 hκ).1]
    have h := (Real.log_le_iff_le_exp hpos).1 differentiableOnEqExp
    rw [norm_div, div_pow, div_le_iff₀ (by positivity)] at h
    exact h
  have hW : 0 < ‖divNatInProof a isOfFinOrderInProof_8‖ ^ 2 := by positivity
  have hkeyImpl : ‖f z‖ ^ 2 * s ^ (2 * n) ≤ C * M * Real.exp hfholInProof_5 * Real.exp (κ x + φ x) := by
    have h2 : ‖f z‖ ^ 2 * s ^ (2 * n) * ‖divNatInProof a isOfFinOrderInProof_8‖ ^ 2 ≤
        C * M * Real.exp hfholInProof_5 * Real.exp (κ x + φ x) * ‖divNatInProof a isOfFinOrderInProof_8‖ ^ 2 := by
      calc ‖f z‖ ^ 2 * s ^ (2 * n) * ‖divNatInProof a isOfFinOrderInProof_8‖ ^ 2 = ‖f z‖ ^ 2 * ∏ i, ρ i ^ 2 := by rw [hprodImpl]; ring
        _ ≤ C * M * Real.exp (φ x) * ‖T.J x‖ ^ 2 := hB
        _ ≤ C * M * Real.exp (φ x) * (Real.exp (κ x + hfholInProof_5) * ‖divNatInProof a isOfFinOrderInProof_8‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hValuePos_35 (mul_nonneg hC (Real.exp_pos _).le)
        _ = C * M * Real.exp hfholInProof_5 * Real.exp (κ x + φ x) * ‖divNatInProof a isOfFinOrderInProof_8‖ ^ 2 := by
          rw [show κ x + φ x = φ x + κ x by ring, Real.exp_add, Real.exp_add]; ring
    exact le_of_mul_le_mul_right h2 hW
  have hSMemR : (R / T.r) ^ (2 * n) = (s ^ (2 * n))⁻¹ := by rw [hsdef, ← inv_pow, inv_div]
  rw [hSMemR, mul_assoc (C * M * Real.exp hfholInProof_5), mul_comm ((s ^ (2 * n))⁻¹), ← mul_assoc, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  exact hkeyImpl

theorem bGtCommon_2 : ModelConditionCondition_35 := by
  intro bGt common bound logBound_18 orderInProof_6 orderInProof_5 n N X _ U A T θ κ Λ a hU hcov hContentIdentity hCardLePow_2 hT hdetImpl j f hf
  obtain ⟨hfhol, hfzero, hHfholHfzero⟩ := hf
  refine ⟨hfhol, hfzero, ?_⟩
  set π := A.proj j
  have hπ : U.ChartMvPolynomialChartAtSourceData π (A.N j).index := (logBound_18 X A j).2.1 n U
  set M : ℝ≥0 := ((U.pull π).eNNRealLeMetric fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Λ (π z)))).toNNReal
    with hMdefImpl
  have hM : ((U.pull π).eNNRealLeMetric fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Λ (π z)))) ≤ M := by
    rw [hMdefImpl]
    exact (ENNReal.coe_toNNReal hHfholHfzero.ne).ge
  have hSB := fun γ => bound n X U (T γ) Λ hU (hcov.1 γ) hCardLePow_2 (hT γ).2.1
  choose hfholInProof_2 hfholInProof_3 hfholInProof using hSB
  choose hfholInProof_5 hfholInProof_4 using fun γ => (hT γ).2.2
  set K : Fin N → ℝ := fun γ => hfholInProof_2 γ * M * Real.exp (hfholInProof_5 γ) *
    ((‖(T γ).c‖ + (T γ).r + 1) / (T γ).r) ^ (2 * n) with hLogIdentity_4
  have hK0 : ∀ γ, 0 ≤ K γ := by
    intro γ
    have hr := (hcov.1 γ).2.1
    have := hfholInProof_3 γ
    positivity
  have hkeyImpl : ∀ z, π z ∈ U.Ω → (∀ γ, π z ∈ (T γ).V.Ω) →
      ‖f z‖ ^ 2 ≤ (∑ γ, K γ) * Real.exp (κ (π z) + Λ (π z)) := by
    intro z hz hallImpl
    obtain ⟨γ, hb, hι⟩ := hcov.2 (π z) hz hallImpl
    have h := logHbound orderInProof_5 orderInProof_6 hU (hcov.1 γ) (hT γ).1 hdetImpl (hfholInProof_4 γ)
      (mul_nonneg (hfholInProof_3 γ) M.2)
      (fun isOfFinOrderInProof_8 ρ τ h1 h2 h3 h4 h5 => hfholInProof γ _ π _ f M isOfFinOrderInProof_8 ρ τ hπ hfhol hM h1 h2 h3 h4 h5) (hallImpl γ) hb hι
    exact h.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun γ _ => hK0 γ) (Finset.mem_univ γ))
      (Real.exp_pos _).le)
  have hPullIdentity := (bGt.cover n X _ U π _ hU.1 hπ).1
  have hfc : ContinuousOn f (π ⁻¹' U.Ω) := (bGt.fderivIdentity_2 n _ (U.pull π) hPullIdentity).2.2.2.2.2.1 f hfhol
  have hContinuousEqContinuousOnUniv : ContinuousOn π (π ⁻¹' U.Ω) := hπ.1.continuousOn
  have hgcImpl : ContinuousOn (fun z => (∑ γ, K γ) * Real.exp (κ (π z) + Λ (π z))) (π ⁻¹' U.Ω) :=
    continuousOn_const.mul ((hContentIdentity.comp hContinuousEqContinuousOnUniv fun _ hz => hz).add (hCardLePow_2.comp hContinuousEqContinuousOnUniv fun _ hz => hz)).rexp
  have hdenseImpl := (common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (hcov.1 γ).1).2.2 _ π _ hπ
  refine ⟨∑ γ, K γ, fun z hz => ?_⟩
  have hsub : π ⁻¹' {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω} ⊆ π ⁻¹' U.Ω := fun _ h => h.1
  exact ContinuousWithinAt.closure_le (hdenseImpl hz) (((hfc.norm.pow 2) z hz).mono hsub) ((hgcImpl z hz).mono hsub)
    fun z' hz' => hkeyImpl z' hz'.1 hz'.2

end Arithmetic.MilnorWood.CoeffCondition
