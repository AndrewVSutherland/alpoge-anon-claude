import P.TranscendenceValuations.ProjectiveLineMaps.HcoordEach

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ProjectiveLineDynamics.M
open Polynomial NumberField Height Module

theorem valueNeZero_10 {E : Type} [Field E] (x : E) : (![x, 1] : Fin 2 → E) ≠ 0 := fun h => by
  simpa using congrFun h 1

theorem arithmeticActionDistinct_4 {K : Type} [Field K] [NumberField K] {de : ℕ} (f : ProjectiveLineEndomorphism K de)
    (hNeInProof : ∀ v : Fin 2 → K, v ≠ 0 → f.arithmeticActionImpl v ≠ 0)
    (hmul : ∀ v : Fin 2 → K, v ≠ 0 → mvPolynomialInProof_2.hvImpl f (f.arithmeticActionImpl v) = de * mvPolynomialInProof_2.hvImpl f v) :
    ∀ (i : ℕ) (v : Fin 2 → K), v ≠ 0 →
      f.arithmeticActionImpl^[i] v ≠ 0 ∧ mvPolynomialInProof_2.hvImpl f (f.arithmeticActionImpl^[i] v) = (de : ℝ) ^ i * mvPolynomialInProof_2.hvImpl f v := by
  intro i
  induction i with
  | zero => intro v hvImpl; simp [hvImpl]
  | succ i ih =>
    intro v hvImpl
    obtain ⟨h1, h2⟩ := ih v hvImpl
    rw [Function.iterate_succ_apply']
    exact ⟨hNeInProof _ h1, by rw [hmul _ h1, h2, pow_succ]; ring⟩

theorem mvPolynomialBound_20 (sizeInProof : mvPolynomialInProof_2.NumberFieldValuationCondition_2) (modelInProof_3 : mvPolynomialInProof_2.NumberFieldLogHeightCondition_2) {K : Type} [Field K] [NumberField K] {de : ℕ}
    (hde : 2 ≤ de) (f : ProjectiveLineEndomorphism K de) (fEqFinrank V : ℝ)
    (hNeInProof : ∀ v : Fin 2 → K, v ≠ 0 → f.arithmeticActionImpl v ≠ 0)
    (h3 : ∀ v : Fin 2 → K, v ≠ 0 → 0 ≤ mvPolynomialInProof_2.hvImpl f v ∧ |mvPolynomialInProof_2.hvImpl f v - logHeight v| ≤ fEqFinrank * mvPolynomialInProof_2.logHeightLeFinrank_2 f ∧
      mvPolynomialInProof_2.hvImpl f (f.arithmeticActionImpl v) = de * mvPolynomialInProof_2.hvImpl f v)
    (hV : 4 * fEqFinrank * mvPolynomialInProof_2.logHeightLeFinrank_2 f ≤ V) (i : ℕ) (hi : 1 ≤ i) :
    TruncCarrier V (de ^ i) {x : K | ((de ^ i : ℕ) : ℝ) * mvPolynomialInProof_2.hvImpl f ![x, 1] ≤ V} := by
  obtain ⟨g, hg⟩ := sizeInProof K de i f
  refine modelInProof_3 K (de ^ i) g V _ (Nat.one_le_pow _ _ (by omega)) fun x hx => ?_
  obtain ⟨hn, hitImpl⟩ := arithmeticActionDistinct_4 f hNeInProof (fun v hvImpl => (h3 v hvImpl).2.2) i _ (valueNeZero_10 x)
  obtain ⟨h0, hab, -⟩ := h3 _ (valueNeZero_10 x)
  obtain ⟨-, hab', -⟩ := h3 _ hn
  rw [hg, logHeight₁_eq_logHeight]
  have hx' : ((de ^ i : ℕ) : ℝ) * mvPolynomialInProof_2.hvImpl f ![x, 1] ≤ V := hx
  have h2 : (2 : ℝ) ≤ ((de ^ i : ℕ) : ℝ) := by
    have : 2 ≤ de ^ i := le_trans hde (Nat.le_self_pow (by omega) de)
    exact_mod_cast this
  push_cast at hx' h2
  rw [abs_le] at hab hab'
  rw [hitImpl] at hab'
  nlinarith [mul_le_mul_of_nonneg_right h2 h0]

theorem bNeMul_4 {E : Type} [Field E] (A B : E[X]) (N : ℕ) (hN : 1 ≤ N) (hcop : IsCoprime A B)
    (htop : A.coeff N ≠ 0 ∨ B.coeff N ≠ 0) : B ≠ 0 ∧ ∀ c : E, A - C c * B ≠ 0 := by
  have hconst : ∀ p : E[X], IsUnit p → p.coeff N = 0 := fun p hp => by
    rw [eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hp), coeff_C, if_neg (by omega)]
  refine ⟨fun h => ?_, fun c h => ?_⟩
  · subst h
    have hu : IsUnit A := isCoprime_zero_right.mp hcop
    rcases htop with h | h
    · exact h (hconst A hu)
    · exact h (by simp)
  · have hAB : A = C c * B := sub_eq_zero.mp h
    have hu : IsUnit B := by
      rw [hAB] at hcop
      obtain ⟨u, v, huv⟩ := hcop
      exact isUnit_iff_exists_inv.mpr ⟨u * C c + v, by rw [← huv]; ring⟩
    rcases htop with h' | h'
    · exact h' (by rw [hAB, coeff_C_mul, hconst B hu, mul_zero])
    · exact h' (hconst B hu)

theorem mvPolynomialInProof_538 (m0 : mvPolynomialInProof_2.modelInProof_2) (maxLeMaxRightMap : mvPolynomialInProof_2.M3Impl) (sizeInProof : mvPolynomialInProof_2.NumberFieldValuationCondition_2) (modelInProof_3 : mvPolynomialInProof_2.NumberFieldLogHeightCondition_2) (sizeInProof_9 : mvPolynomialInProof_2.NumberFieldCondition_34) (modelInProof_10 : mvPolynomialInProof_2.NumberFieldFinrankCondition_161) :
    mvPolynomialInProof_2.MvPolynomialCondition_2 := by
  intro de hde
  obtain ⟨fEqFinrank, hC3, h3⟩ := maxLeMaxRightMap de hde
  refine ⟨4 * fEqFinrank, by linarith, ?_⟩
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

end ProjectiveLineDynamics.M
