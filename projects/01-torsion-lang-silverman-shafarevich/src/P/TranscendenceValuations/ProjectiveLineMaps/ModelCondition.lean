import P.TranscendenceValuations.ProjectiveLineMaps.MvPolynomial

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ProjectiveLineBounds
open ProjectiveLineDynamics ProjectiveLineDynamics.mvPolynomialInProof_2 ProjectiveLineDynamics.M Polynomial NumberField Module Height Filter Topology
open scoped Classical

def logInProof (de : ℕ) : ℕ := (4 * de + 1) * (4 * de + 2)

theorem oneLeMax_4 (de : ℕ) : (1 : ℝ) ≤ logInProof de := by
  exact_mod_cast Nat.mul_pos (by omega : 0 < 4 * de + 1) (by omega : 0 < 4 * de + 2)

theorem coeffLeCard {de : ℕ} (hde : 1 ≤ de) (K : Type) [Field K] [NumberField K] (f : ProjectiveLineEndomorphism K de) (v : Fin 2 → K)
    (hvImpl : v ≠ 0) : |logHeight (f.arithmeticActionImpl v) - de * logHeight v| ≤ logInProof de * logHeightLeFinrank_2 f := by
  have h4 := C.mvPolynomialInProof_142
  have h0 := mvPolynomialModel
  obtain ⟨n, rfl⟩ : ∃ n, de = n + 1 := ⟨de - 1, by omega⟩
  rw [show (logInProof (n + 1) : ℝ) = (4 * (n : ℝ) + 5) ^ 2 + 4 * n + 5 by rw [logInProof]; push_cast; ring]
  have hL := finitePlaceLeInfinitePlace h4 h0 n f v hvImpl
  have hU := logHeightLeFinrank_3 h0 n f v hvImpl
  have hJ0Impl : 0 ≤ formsHeight (n + 1) ![f.F, f.G] := logHeight_nonneg _
  have hd0Impl : (0 : ℝ) ≤ finrank ℚ K := by positivity
  have heightLeFinrank : mvPolynomialInProof_2.logHeightLeFinrank_2 f = finrank ℚ K + formsHeight (n + 1) ![f.F, f.G] := rfl
  have hl1Impl : Real.log (((n : ℝ) + 1) * 2) ≤ ((n : ℝ) + 1) * 2 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hl2Impl : Real.log ((n : ℝ) + 2) ≤ (n : ℝ) + 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hn0Impl : (0 : ℝ) ≤ n := by positivity
  rw [heightLeFinrank, abs_le]
  push_cast
  constructor
  · nlinarith [mul_nonneg hd0Impl hn0Impl, mul_nonneg hJ0Impl hn0Impl, mul_nonneg hd0Impl (mul_nonneg hn0Impl hn0Impl),
      mul_nonneg hJ0Impl (mul_nonneg hn0Impl hn0Impl), mul_le_mul_of_nonneg_left hl1Impl hd0Impl]
  · nlinarith [mul_nonneg hd0Impl hn0Impl, mul_nonneg hJ0Impl hn0Impl, mul_nonneg hd0Impl (mul_nonneg hn0Impl hn0Impl),
      mul_nonneg hJ0Impl (mul_nonneg hn0Impl hn0Impl), mul_le_mul_of_nonneg_left hl2Impl hd0Impl]

def ModelCondition (de : ℕ) (C : ℝ) : Prop := ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveLineEndomorphism K de)
  (v : Fin 2 → K), v ≠ 0 → Tendsto (fun n : ℕ => logHeight (f.arithmeticActionImpl^[n] v) / (de : ℝ) ^ n) atTop (𝓝 (hvImpl f v)) ∧
    0 ≤ hvImpl f v ∧ |hvImpl f v - logHeight v| ≤ C * logHeightLeFinrank_2 f ∧ hvImpl f (f.arithmeticActionImpl v) = de * hvImpl f v ∧
    (∀ c : K, c ≠ 0 → hvImpl f (c • v) = hvImpl f v) ∧ hvImpl f (homogeneousCoords (abelianVarietyGrpProper v)) = hvImpl f v

theorem bGt {de : ℕ} (hde : 2 ≤ de) : ModelCondition de (logInProof de) := by
  have m0 := mvPolynomialModel
  have prodEqMul := coeffLeCard (de := de) (by omega)
  rw [← max_eq_left (oneLeMax_4 de)]
  generalize (logInProof de : ℝ) = C at prodEqMul
  have D2 : (2 : ℝ) ≤ de := by exact_mod_cast hde
  have D0Impl : (0 : ℝ) < de := by linarith
  intro K _ _ f
  obtain ⟨-, -, -, -, -, -, -, ne, smImpl⟩ := m0 K de f
  have it : ∀ v, v ≠ 0 → ∀ n, f.arithmeticActionImpl^[n] v ≠ 0 := fun v hvImpl n => by
    induction n with
    | zero => exact hvImpl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ne _ ih
  have s0 : 0 ≤ logHeightLeFinrank_2 f := add_nonneg (Nat.cast_nonneg _) (logHeight_nonneg _)
  have constantZeroImpl : 0 ≤ max C 1 * logHeightLeFinrank_2 f := by positivity
  have step : ∀ v, v ≠ 0 → ∀ n : ℕ, dist (logHeight (f.arithmeticActionImpl^[n] v) / (de : ℝ) ^ n)
      (logHeight (f.arithmeticActionImpl^[n + 1] v) / (de : ℝ) ^ (n + 1)) ≤ max C 1 * logHeightLeFinrank_2 f / 2 / 2 ^ n := fun v hvImpl n => by
    have h := (prodEqMul K f _ (it v hvImpl n)).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) s0)
    rw [dist_comm, Real.dist_eq, Function.iterate_succ_apply', show logHeight (f.arithmeticActionImpl (f.arithmeticActionImpl^[n] v)) / (de : ℝ) ^ (n + 1) -
      logHeight (f.arithmeticActionImpl^[n] v) / (de : ℝ) ^ n = (logHeight (f.arithmeticActionImpl (f.arithmeticActionImpl^[n] v)) - de * logHeight (f.arithmeticActionImpl^[n] v)) /
        (de : ℝ) ^ (n + 1) by field_simp; ring, abs_div, abs_of_pos (pow_pos D0Impl _), div_div, ← pow_succ']
    exact div_le_div₀ constantZeroImpl h (by positivity) (pow_le_pow_left₀ zero_le_two D2 _)
  have lim : ∀ v, v ≠ 0 → Tendsto (fun n : ℕ => logHeight (f.arithmeticActionImpl^[n] v) / (de : ℝ) ^ n) atTop (𝓝 (hvImpl f v)) :=
    fun v hvImpl => (cauchySeq_of_le_geometric_two (step v hvImpl)).tendsto_limUnder
  have scale : ∀ v (c : K), c ≠ 0 → hvImpl f (c • v) = hvImpl f v := fun v c hc => by
    have : ∀ n, ∃ c' : K, c' ≠ 0 ∧ f.arithmeticActionImpl^[n] (c • v) = c' • f.arithmeticActionImpl^[n] v := fun n => by
      induction n with
      | zero => exact ⟨c, hc, rfl⟩
      | succ n ih =>
        obtain ⟨c', h', e⟩ := ih
        exact ⟨c' ^ de, pow_ne_zero _ h', by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, smImpl]⟩
    unfold hvImpl
    congr 1
    funext n
    obtain ⟨c', h', e⟩ := this n
    rw [e, logHeight_smul_eq_logHeight _ h']
  intro v h0
  refine ⟨lim v h0, ge_of_tendsto' (lim v h0) fun n => div_nonneg (logHeight_nonneg _) (by positivity), ?_, ?_,
    scale v, ?_⟩
  · have := dist_le_of_le_geometric_two_of_tendsto₀ (step v h0) (lim v h0)
    rwa [dist_comm, Real.dist_eq, Function.iterate_zero_apply, pow_zero, div_one] at this
  · refine tendsto_nhds_unique (lim _ (ne v h0)) ?_
    refine ((((tendsto_add_atTop_iff_nat 1).2 (lim v h0))).const_mul (de : ℝ)).congr fun n => ?_
    rw [Function.iterate_succ_apply, pow_succ]
    field_simp
  · obtain ⟨c, hc, e⟩ := Pt.existsAlgebraMapRange h0
    rw [e, scale v c hc]

theorem logInProof_10 {de : ℕ} (hde : 2 ≤ de) : NumberFieldFinrankCondition_9 de (4 * logInProof de) := by
  have t := mvPolynomialInProof_237
  have m0 := t.m0
  have sizeInProof := t.sizeInProof
  have modelInProof_3 := t.modelInProof_3 m0
  have sizeInProof_9 := t.sizeInProof_9
  have modelInProof_10 := t.modelInProof_10 m0 t.m1 (t.maxLeMaxRightMap m0 (t.prodEqMul binaryPolynomialSubIff.ofNatCond m0))
  have h3 := bGt hde
  have hC3 := oneLeMax_4 de
  generalize (logInProof de : ℝ) = fEqFinrank at h3 hC3
  have fac : ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveLineEndomorphism K de) (v : Fin 2 → K), v ≠ 0 →
      0 ≤ mvPolynomialInProof_2.hvImpl f v ∧ |mvPolynomialInProof_2.hvImpl f v - logHeight v| ≤ fEqFinrank * mvPolynomialInProof_2.logHeightLeFinrank_2 f ∧ mvPolynomialInProof_2.hvImpl f (f.arithmeticActionImpl v) = de * mvPolynomialInProof_2.hvImpl f v :=
    fun K _ _ f v hvImpl => ⟨(h3 K f v hvImpl).2.1, (h3 K f v hvImpl).2.2.1, (h3 K f v hvImpl).2.2.2.1⟩
  have hNeInProof : ∀ (K : Type) [Field K] (f : ProjectiveLineEndomorphism K de) (v : Fin 2 → K), v ≠ 0 → f.arithmeticActionImpl v ≠ 0 :=
    fun K _ f => (m0 K de f).2.2.2.2.2.2.2.1
  have hMvPolynomialEqBy_16 : ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveLineEndomorphism K de), 0 ≤ mvPolynomialInProof_2.logHeightLeFinrank_2 f := by
    intro K _ _ f
    unfold mvPolynomialInProof_2.logHeightLeFinrank_2 formsHeight
    have := logHeight_nonneg (formCoeffs de ![f.F, f.G])
    positivity
  intro K _ _ f U hU
  have hFinrankLeFactorial : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  refine ⟨fun i hi => mvPolynomialBound_20 sizeInProof modelInProof_3 hde f fEqFinrank _ (hNeInProof K f) (fac K f) (by linarith) i hi, ?_⟩
  intro P i₀ i₁ J X hs₀ hs₁ hE hX L _ _ s
  obtain ⟨g, hlift⟩ := sizeInProof_9 K L s de f
  obtain ⟨heightLeFinrank, -, hvs⟩ := modelInProof_10 de hde K L s f g hlift
  obtain ⟨g', hg'⟩ := sizeInProof L de J g
  obtain ⟨hNatDegreeLeN, hNatDegreeLeN_2, hcop, htop, -, -, hArithmeticActionIdentity_4, -, -⟩ := m0 L (de ^ J) g'
  have algebraMapInProof_150 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hUg : 4 * fEqFinrank * mvPolynomialInProof_2.logHeightLeFinrank_2 g ≤ U * finrank ℚ L := by
    have h : (finrank ℚ K : ℝ) * (4 * fEqFinrank * mvPolynomialInProof_2.logHeightLeFinrank_2 g) ≤ finrank ℚ K * (U * finrank ℚ L) := by
      calc (finrank ℚ K : ℝ) * (4 * fEqFinrank * mvPolynomialInProof_2.logHeightLeFinrank_2 g) = 4 * fEqFinrank * (finrank ℚ K * mvPolynomialInProof_2.logHeightLeFinrank_2 g) := by ring
        _ = 4 * fEqFinrank * (finrank ℚ L * mvPolynomialInProof_2.logHeightLeFinrank_2 f) := by rw [heightLeFinrank]
        _ = finrank ℚ L * (4 * fEqFinrank * mvPolynomialInProof_2.logHeightLeFinrank_2 f) := by ring
        _ ≤ finrank ℚ L * (U * finrank ℚ K) := mul_le_mul_of_nonneg_left hU algebraMapInProof_150.le
        _ = _ := by ring
    exact le_of_mul_le_mul_left h hFinrankLeFactorial
  have hE1 : 1 ≤ de ^ J := Nat.one_le_pow _ _ (by omega)
  obtain ⟨hB₁, hB₀⟩ := bNeMul_4 (mvPolynomialInProof_2.existsDifferentiableOnMetric g'.F) (mvPolynomialInProof_2.existsDifferentiableOnMetric g'.G) (de ^ J) hE1 hcop htop
  have hFacIdentity := fac L g
  have hiterImpl := arithmeticActionDistinct_4 g (hNeInProof L g) (fun v hvImpl => (hFacIdentity v hvImpl).2.2)
  have hi₀ : 1 ≤ i₀ := by
    rcases Nat.eq_zero_or_pos i₀ with h | h
    · exfalso
      have h1 := P.hm
      have h2 := P.hMBound
      rw [hs₀, h, pow_zero, one_pow] at h1
      omega
    · exact h
  have hi₁ : 1 ≤ i₁ := by
    rcases Nat.eq_zero_or_pos i₁ with h | h
    · exfalso
      have h1 := P.hs₁
      have h2 := P.hMBound
      rw [hs₁, h, pow_zero] at h1
      omega
    · exact h
  have hFac := hMvPolynomialEqBy_16 L g
  refine ⟨⟨fun x => mvPolynomialInProof_2.hvImpl g ![x, 1], fun x => (hFacIdentity _ (valueNeZero_10 x)).1, fun x => ?_,
    mvPolynomialInProof_2.existsDifferentiableOnMetric g'.F, mvPolynomialInProof_2.existsDifferentiableOnMetric g'.G, by rw [hE]; exact hNatDegreeLeN, by rw [hE]; exact hNatDegreeLeN_2, hB₁, hB₀,
    fun x hx => ?_, ?_, ?_⟩, ?_⟩
  ·
    show |mvPolynomialInProof_2.hvImpl g ![x, 1] - logHeight₁ x| ≤ U * finrank ℚ L
    rw [logHeight₁_eq_logHeight]
    have h := (hFacIdentity _ (valueNeZero_10 x)).2.1
    nlinarith
  ·
    have hw : (![(mvPolynomialInProof_2.existsDifferentiableOnMetric g'.F).eval x, (mvPolynomialInProof_2.existsDifferentiableOnMetric g'.G).eval x] : Fin 2 → L) ≠ 0 := fun h =>
      hx (by simpa using congrFun h 1)
    have e1 : (![(mvPolynomialInProof_2.existsDifferentiableOnMetric g'.F).eval x / (mvPolynomialInProof_2.existsDifferentiableOnMetric g'.G).eval x, 1] : Fin 2 → L) =
        ((mvPolynomialInProof_2.existsDifferentiableOnMetric g'.G).eval x)⁻¹ • ![(mvPolynomialInProof_2.existsDifferentiableOnMetric g'.F).eval x, (mvPolynomialInProof_2.existsDifferentiableOnMetric g'.G).eval x] := by
      funext i
      fin_cases i
      · simp [div_eq_inv_mul]
      · simp [hx]
    show mvPolynomialInProof_2.hvImpl g ![(mvPolynomialInProof_2.existsDifferentiableOnMetric g'.F).eval x / (mvPolynomialInProof_2.existsDifferentiableOnMetric g'.G).eval x, 1] = (P.E : ℝ) * mvPolynomialInProof_2.hvImpl g ![x, 1]
    rw [e1, (h3 L g _ hw).2.2.2.2.1 _ (inv_ne_zero hx), ← hArithmeticActionIdentity_4, hg', (hiterImpl J _ (valueNeZero_10 x)).2, hE]
    push_cast
    ring
  ·
    show TruncCarrier (U * finrank ℚ L) P.s₀ {x | (P.s₀ : ℝ) * mvPolynomialInProof_2.hvImpl g ![x, 1] ≤ U * finrank ℚ L}
    rw [hs₀]
    exact mvPolynomialBound_20 sizeInProof modelInProof_3 hde g fEqFinrank _ (hNeInProof L g) hFacIdentity hUg i₀ hi₀
  ·
    show TruncCarrier (U * finrank ℚ L) P.s₁ {x | (P.s₁ : ℝ) * mvPolynomialInProof_2.hvImpl g ![x, 1] ≤ U * finrank ℚ L}
    rw [hs₁]
    exact mvPolynomialBound_20 sizeInProof modelInProof_3 hde g fEqFinrank _ (hNeInProof L g) hFacIdentity hUg i₁ hi₁
  ·
    intro x hx
    obtain ⟨hx1, hxh⟩ := hX x hx
    obtain ⟨hvv, hitImpl⟩ := hvs ![x, 1] (valueNeZero_10 x)
    have mvPolynomialSubring : (fun i => s ((![x, 1] : Fin 2 → K) i)) = ![s x, 1] := by
      funext i
      fin_cases i <;> simp
    rw [mvPolynomialSubring] at hvv hitImpl
    obtain ⟨c, hc, hcvImpl⟩ := hitImpl J
    have hB : (![(mvPolynomialInProof_2.existsDifferentiableOnMetric g'.F).eval (s x), (mvPolynomialInProof_2.existsDifferentiableOnMetric g'.G).eval (s x)] : Fin 2 → L) =
        c • fun i => s (f.arithmeticActionImpl^[J] ![x, 1] i) := by
      rw [← hArithmeticActionIdentity_4, hg', hcvImpl]
    have hb1 := congrFun hB 1
    have hb0Impl := congrFun hB 0
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at hb0Impl hb1
    refine ⟨?_, ?_, ?_⟩
    · show (mvPolynomialInProof_2.existsDifferentiableOnMetric g'.G).eval (s x) ≠ 0
      rw [hb1]
      exact mul_ne_zero hc ((_root_.map_ne_zero s).mpr hx1)
    · show s (f.arithmeticActionImpl^[J] ![x, 1] 0 / f.arithmeticActionImpl^[J] ![x, 1] 1) =
        (mvPolynomialInProof_2.existsDifferentiableOnMetric g'.F).eval (s x) / (mvPolynomialInProof_2.existsDifferentiableOnMetric g'.G).eval (s x)
      rw [hb0Impl, hb1, map_div₀, mul_div_mul_left _ _ hc]
    · show (P.E : ℝ) * P.s₀ * mvPolynomialInProof_2.hvImpl g ![s x, 1] ≤ U * finrank ℚ L
      have h : (finrank ℚ K : ℝ) * ((P.E : ℝ) * P.s₀ * mvPolynomialInProof_2.hvImpl g ![s x, 1]) ≤
          finrank ℚ K * (U * finrank ℚ L) := by
        calc _ = (P.E : ℝ) * P.s₀ * (finrank ℚ K * mvPolynomialInProof_2.hvImpl g ![s x, 1]) := by ring
          _ = (P.E : ℝ) * P.s₀ * (finrank ℚ L * mvPolynomialInProof_2.hvImpl f ![x, 1]) := by rw [hvv]
          _ = finrank ℚ L * ((P.E : ℝ) * P.s₀ * mvPolynomialInProof_2.hvImpl f ![x, 1]) := by ring
          _ ≤ finrank ℚ L * (U * finrank ℚ K) := mul_le_mul_of_nonneg_left hxh         algebraMapInProof_150.le
          _ = _ := by ring
      exact le_of_mul_le_mul_left h hFinrankLeFactorial

end ProjectiveLineBounds
