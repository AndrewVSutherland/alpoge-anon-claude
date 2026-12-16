import P.MilnorWoodMethod.NormalCrossingCharts.Isomorphic

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.CoversAndRothBounds
open Hyperbolic (Space detIdentity)

variable {X : Type} {n d : ℕ}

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

private lemma injectiveInProof_183 {y : Space d} (h : completionIdentity y ≠ 0) : Function.Injective y := by
  intro i j hij
  by_contra hNeInProof
  apply h
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hNeInProof, Finset.mem_univ j⟩) (by rw [hij, sub_self]))

private lemma normEqProd_2 (a : Fin n → ℕ) (ζ : Space n) :
    ‖divNatInProof a ζ‖ = ∏ i, if 0 < a i then ‖ζ i‖ else 1 := by
  rw [divNatInProof, norm_prod, Finset.prod_filter]

private lemma valueNeZero_250 {a : Fin n → ℕ} {ζ : Space n} (h : divNatInProof a ζ ≠ 0) {i : Fin n}
    (hi : 0 < a i) : ζ i ≠ 0 := fun h0 =>
  h (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩) h0)

private lemma prodNeZero_11 {a : Fin n → ℕ} {ζ : Space n} (h : ∀ i, 0 < a i → ζ i ≠ 0) :
    ∏ i, ζ i ^ a i ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => by
    rcases Nat.eq_zero_or_pos (a i) with hi | hi
    · simp [hi]
    · exact pow_ne_zero _ (h i hi)

private def comapEqOne (Y : Space (d + 2)) : Space (d + 2) := fun j => (Y j - Y 0) / (Y 1 - Y 0)

private lemma addNeZero_26 : (1 : Fin (d + 2)) ≠ 0 := by simp

private lemma injectiveInProof_265 {Y : Space (d + 2)} (h : Function.Injective Y) :
    Function.Injective (comapEqOne Y) := by
  have h01Impl : Y 1 - Y 0 ≠ 0 := sub_ne_zero.2 (h.ne addNeZero_26)
  intro i j hij
  apply h
  have hij' : (Y i - Y 0) / (Y 1 - Y 0) = (Y j - Y 0) / (Y 1 - Y 0) := hij
  rwa [div_left_inj' h01Impl, sub_left_inj] at hij'

private lemma yIdentity_50 {y Y : Space (d + 2)} {l : Fin (d + 2)} (h : y = y l • Y) (h0 : y 0 = 0)
    (h1 : y 1 = 1) : comapEqOne Y = y := by
  have argInProof : ∀ j, y j = y l * Y j := fun j => by
    have hj := congrFun h j
    rwa [Pi.smul_apply, smul_eq_mul] at hj
  have e1 : y l * Y 1 = 1 := by rw [← argInProof, h1]
  have hl : y l ≠ 0 := left_ne_zero_of_mul_eq_one e1
  have hY0Impl : Y 0 = 0 := (mul_eq_zero.1 (by rw [← argInProof, h0])).resolve_left hl
  have hHahnSeriesIdentity : Y 1 ≠ 0 := right_ne_zero_of_mul_eq_one e1
  funext j
  simp only [comapEqOne, hY0Impl, sub_zero]
  rw [argInProof j, div_eq_iff hHahnSeriesIdentity]
  linear_combination (-Y j) * e1

private lemma continuousOnGt_9 {O : Set (Space n)} {Y : Space n → Space (d + 2)} (hY : ContinuousOn Y O)
    (hinj : ∀ ζ ∈ O, Function.Injective (Y ζ)) : ContinuousOn (fun ζ => comapEqOne (Y ζ)) O := by
  have hc : ∀ j, ContinuousOn (fun ζ => Y ζ j) O := fun j => (continuous_apply j).comp_continuousOn hY
  refine continuousOn_pi.2 fun j => ?_
  exact ((hc j).sub (hc 0)).div ((hc 1).sub (hc 0)) fun ζ hζ => sub_ne_zero.2 ((hinj ζ hζ).ne addNeZero_26)

private lemma logHbound [TopologicalSpace X] {X' : Type} [TopologicalSpace X'] (lift : TopologicalSpaceSpaceCondition_15)
    {U : SpaceMvPolynomialIsCoveringMapOnData X n} {T : ValuationAlgebraMapNatTraceDualData X n} {y : X → Space (d + 2)} {κ φ : X → ℝ} {a : Fin n → ℕ} {π : X' → X} {e : ℕ}
    {f : X' → ℂ} {M C hfholInProof_5 : ℝ} (hT : T.MonoMonotoneFiniteSetoidData U) (hcover : T.V.ChartMvPolynomialChartAtSourceData π e) (hlift : ContinuousInjectiveCondition_2 y π)
    (hy : ∀ x, y x 0 = 0 ∧ y x 1 = 1) (hmono : T.DomainCases y a)
    (hcan : ∀ ζ ∈ T.mvPolynomialEqAdjoin, T.J (T.ι ζ) / divNatInProof a ζ ≠ 0 ∧
      |κ (T.ι ζ) - Real.log (‖T.J (T.ι ζ) / divNatInProof a ζ‖ ^ 2)| ≤ hfholInProof_5) (hC : 0 ≤ C * M)
    (hbound : ∀ (isOfFinOrderInProof_8 : Space n) (ρ : Fin n → ℝ) (τ : Space n → X'), (∀ i, 0 < ρ i) → isOfFinOrderInProof_8 ∈ T.mvPolynomialEqAdjoin →
      starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ ⊆ ball T.c (2 * T.r) → (T.V.pull π).IsOpenDifferentiableOnCondition (starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ ∩ T.mvPolynomialEqAdjoin) τ →
      (∀ ζ ∈ starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ ∩ T.mvPolynomialEqAdjoin, π (τ ζ) = T.ι ζ) →
        ‖f (τ isOfFinOrderInProof_8)‖ ^ 2 * ∏ i, ρ i ^ 2 ≤ C * M * Real.exp (φ (T.ι isOfFinOrderInProof_8)) * ‖T.J (T.ι isOfFinOrderInProof_8)‖ ^ 2)
    {z : X'} (hz : π z ∈ T.V.Ω) (hball : T.V.p (π z) ∈ ball T.c T.r) (hι : T.ι (T.V.p (π z)) = π z) :
    ‖f z‖ ^ 2 ≤ C * M * Real.exp hfholInProof_5 * ((‖T.c‖ + T.r + 1) / T.r) ^ (2 * n) * Real.exp (κ (π z) + φ (π z)) := by
  have hPullIdentity := hT.1.1
  obtain ⟨-, hr, circleMapInProof_4⟩ := hT
  set isOfFinOrderInProof_8 := T.V.p (π z)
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
  obtain ⟨l, Y, hHmono_22, hLocGt, hYEqInl, hYbEqLam⟩ := hmono
  have hinj : ∀ ζ ∈ starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ, Function.Injective (Y ζ) := by
    intro ζ hζ
    refine injectiveInProof_183 fun hg => ?_
    have h1 := (hYbEqLam ζ (hsub hζ)).2.1
    rw [hg, norm_zero, mul_zero] at h1
    exact prodNeZero_11 (hO ζ hζ) (norm_le_zero_iff.1 h1)
  have hMvPolynomialIdentity_106 : T.V.IsOpenDifferentiableOnCondition {ζ ∈ starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ | MvPolynomial.eval ζ T.V.Δ ≠ 0} T.ι :=
    ⟨(isOpenInProof_8 isOfFinOrderInProof_8 ρ).inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const),
      circleMapInProof_4.2.1.mono fun ζ hζ => ⟨hsub hζ.1, hζ.2⟩, fun ξ hξ => circleMapInProof_4.2.2 ξ ⟨hsub hξ.1, hξ.2⟩⟩
  have hsetImpl : {ζ ∈ starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ | MvPolynomial.eval ζ T.V.Δ ≠ 0} = starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ ∩ T.mvPolynomialEqAdjoin := by
    ext ζ
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, hsub h1, h2⟩
    · rintro ⟨h1, -, h2⟩
      exact ⟨h1, h2⟩
  have hmem : isOfFinOrderInProof_8 ∈ starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ := fun i => by simpa using hDominantModulusEqLtOfLeOfNe i
  obtain ⟨τ, hτ, isSymmInProof_32, liftHomotopyInProof⟩ := lift n (d + 2) e X X' T.V y π (starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ) T.ι (fun ζ => comapEqOne (Y ζ)) isOfFinOrderInProof_8 z hcover
    hlift (isOpenInProof_8 isOfFinOrderInProof_8 ρ) (convexInProof_4 isOfFinOrderInProof_8 ρ) hMvPolynomialIdentity_106 (continuousOnGt_9 (hLocGt.mono hsub) hinj)
    (fun ζ hζ => ⟨injectiveInProof_265 (hinj ζ hζ),
      fun hΔ => yIdentity_50 (hYEqInl ζ ⟨hsub hζ, hΔ⟩) (hy _).1 (hy _).2⟩) hmem hdom.2 hι.symm
  rw [hsetImpl] at hτ
  have hB := hbound isOfFinOrderInProof_8 ρ τ hDominantModulusEqLtOfLeOfNe hdom hsub hτ fun ζ hζ => liftHomotopyInProof ζ hζ.1 hζ.2.2
  rw [isSymmInProof_32, hι] at hB
  rw [hι] at hκ hl
  have hprodImpl : ∏ i, ρ i ^ 2 = s ^ (2 * n) * ‖divNatInProof a isOfFinOrderInProof_8‖ ^ 2 := by
    rw [normEqProd_2, ← Finset.prod_pow]
    simp only [hρ, mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, hw]
  have hValuePos_35 : ‖T.J (π z)‖ ^ 2 ≤ Real.exp (κ (π z) + hfholInProof_5) * ‖divNatInProof a isOfFinOrderInProof_8‖ ^ 2 := by
    have hpos : 0 < ‖T.J (π z) / divNatInProof a isOfFinOrderInProof_8‖ ^ 2 := by positivity
    have differentiableOnEqExp : Real.log (‖T.J (π z) / divNatInProof a isOfFinOrderInProof_8‖ ^ 2) ≤ κ (π z) + hfholInProof_5 := by linarith [(abs_le.1 hκ).1]
    have h := (Real.log_le_iff_le_exp hpos).1 differentiableOnEqExp
    rw [norm_div, div_pow, div_le_iff₀ (by positivity)] at h
    exact h
  have hW : 0 < ‖divNatInProof a isOfFinOrderInProof_8‖ ^ 2 := by positivity
  have hkeyImpl : ‖f z‖ ^ 2 * s ^ (2 * n) ≤ C * M * Real.exp hfholInProof_5 * Real.exp (κ (π z) + φ (π z)) := by
    have h2 : ‖f z‖ ^ 2 * s ^ (2 * n) * ‖divNatInProof a isOfFinOrderInProof_8‖ ^ 2 ≤
        C * M * Real.exp hfholInProof_5 * Real.exp (κ (π z) + φ (π z)) * ‖divNatInProof a isOfFinOrderInProof_8‖ ^ 2 := by
      calc ‖f z‖ ^ 2 * s ^ (2 * n) * ‖divNatInProof a isOfFinOrderInProof_8‖ ^ 2 = ‖f z‖ ^ 2 * ∏ i, ρ i ^ 2 := by rw [hprodImpl]; ring
        _ ≤ C * M * Real.exp (φ (π z)) * ‖T.J (π z)‖ ^ 2 := hB
        _ ≤ C * M * Real.exp (φ (π z)) * (Real.exp (κ (π z) + hfholInProof_5) * ‖divNatInProof a isOfFinOrderInProof_8‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hValuePos_35 (mul_nonneg hC (Real.exp_pos _).le)
        _ = C * M * Real.exp hfholInProof_5 * Real.exp (κ (π z) + φ (π z)) * ‖divNatInProof a isOfFinOrderInProof_8‖ ^ 2 := by
          rw [show κ (π z) + φ (π z) = φ (π z) + κ (π z) by ring, Real.exp_add, Real.exp_add]; ring
    exact le_of_mul_le_mul_right h2 hW
  have hSMemR : (R / T.r) ^ (2 * n) = (s ^ (2 * n))⁻¹ := by rw [hsdef, ← inv_pow, inv_div]
  rw [hSMemR, mul_assoc (C * M * Real.exp hfholInProof_5), mul_comm ((s ^ (2 * n))⁻¹), ← mul_assoc, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  exact hkeyImpl

theorem bGtCommon_4 : DerivativeConditionCondition_2 := by
  intro bGt common lift bound comb n d N c X _ U y κ T σ a hU hy hA v X' _ π e hπ hlift f hf
  obtain ⟨hfhol, hfzero, hHfholHfzero⟩ := hf
  refine ⟨hfhol, hfzero, ?_⟩
  have hCombIdentity := comb n d N c X U y κ T σ a hU hy hA
  have hφc : ContinuousOn (U.gramEqDet y κ v) U.Ω := (hCombIdentity v).2.1
  have hContentIdentity : ContinuousOn κ U.Ω := by
    have h := (hCombIdentity (0, 0, 1)).2.1
    convert h using 1
    funext x
    simp [SpaceMvPolynomialIsCoveringMapOnData.gramEqDet]
  set M : ℝ≥0 := ((U.pull π).eNNRealLeMetric fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-U.gramEqDet y κ v (π z)))).toNNReal
    with hMdefImpl
  have hM : ((U.pull π).eNNRealLeMetric fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-U.gramEqDet y κ v (π z)))) ≤ M := by
    rw [hMdefImpl]
    exact (ENNReal.coe_toNNReal hHfholHfzero.ne).ge
  have hSB := fun γ => bound n X U (T γ) (U.gramEqDet y κ v) hU (hA.covers.1 γ) hφc ((hCombIdentity v).2.2 γ)
  choose hfholInProof_2 hfholInProof_3 hfholInProof using hSB
  choose hfholInProof_5 hfholInProof_4 using hA.canonical
  set K : Fin N → ℝ := fun γ => hfholInProof_2 γ * M * Real.exp (hfholInProof_5 γ) *
    ((‖(T γ).c‖ + (T γ).r + 1) / (T γ).r) ^ (2 * n) with hLogIdentity_4
  have hK0 : ∀ γ, 0 ≤ K γ := by
    intro γ
    have hr := (hA.covers.1 γ).2.1
    have := hfholInProof_3 γ
    positivity
  have hkeyImpl : ∀ z, π z ∈ U.Ω → (∀ γ, π z ∈ (T γ).V.Ω) →
      ‖f z‖ ^ 2 ≤ (∑ γ, K γ) * Real.exp (κ (π z) + U.gramEqDet y κ v (π z)) := by
    intro z hz hallImpl
    obtain ⟨γ, hb, hι⟩ := hA.covers.2 (π z) hz hallImpl
    have hcover : (T γ).V.ChartMvPolynomialChartAtSourceData π e :=
      ((bGt.change n X U (T γ).V (T γ).J hU (hA.covers.1 γ).1).2.2.2 X' π e hπ).1
    have h := logHbound lift (hA.covers.1 γ) hcover hlift (fun x => (hy.2.1 x).2) (hA.monomial γ)
      (hfholInProof_4 γ) (mul_nonneg (hfholInProof_3 γ) M.2)
      (fun isOfFinOrderInProof_8 ρ τ h1 h2 h3 h4 h5 => hfholInProof γ X' π e f M isOfFinOrderInProof_8 ρ τ hπ hfhol hM h1 h2 h3 h4 h5) (hallImpl γ) hb hι
    exact h.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun γ _ => hK0 γ) (Finset.mem_univ γ))
      (Real.exp_pos _).le)
  have hPullIdentity := (bGt.cover n X X' U π e hU.1 hπ).1
  have hfc : ContinuousOn f (π ⁻¹' U.Ω) := (bGt.fderivIdentity_2 n X' (U.pull π) hPullIdentity).2.2.2.2.2.1 f hfhol
  have hContinuousEqContinuousOnUniv : ContinuousOn π (π ⁻¹' U.Ω) := hπ.1.continuousOn
  have hgcImpl : ContinuousOn (fun z => (∑ γ, K γ) * Real.exp (κ (π z) + U.gramEqDet y κ v (π z))) (π ⁻¹' U.Ω) :=
    continuousOn_const.mul ((hContentIdentity.comp hContinuousEqContinuousOnUniv fun _ hz => hz).add (hφc.comp hContinuousEqContinuousOnUniv fun _ hz => hz)).rexp
  have hdenseImpl := (common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (hA.covers.1 γ).1).2.2 X' π e hπ
  refine ⟨∑ γ, K γ, fun z hz => ?_⟩
  have hsub : π ⁻¹' {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω} ⊆ π ⁻¹' U.Ω := fun _ h => h.1
  exact ContinuousWithinAt.closure_le (hdenseImpl hz) (((hfc.norm.pow 2) z hz).mono hsub) ((hgcImpl z hz).mono hsub)
    fun z' hz' => hkeyImpl z' hz'.1 hz'.2

end Arithmetic.MilnorWood.CoversAndRothBounds
