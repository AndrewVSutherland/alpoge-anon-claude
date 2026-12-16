module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition8

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private def elimInProof_103 : CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → Fin 2 :=
  Sum.elim (fun _ => 0) fun _ => 1

private def mvPolynomialInProof_166 (a c : ℕ)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ) :
    MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ :=
  weightedHomogeneousComponent (elimInProof_45 g M) a
    (weightedHomogeneousComponent (elimInProof_49 g M) c P)

private def mvPolynomialInProof_476 (y : CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℂ) :
    MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  aeval fun i => C (y i) * X (elimInProof_103 i)

private lemma evalIdentity_279 (y : CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℂ)
    (v : Fin 2 → ℂ) (P : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ) :
    eval v (mvPolynomialInProof_476 y P) = eval (fun i => y i * v (elimInProof_103 i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvPolynomialInProof_476]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [mvPolynomialInProof_476] at hp ⊢; exact Or.inl hp

private lemma elimIdentity_47 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (v : Fin 2 → ℂ) :
    elimInProof_13 M τ z (v 0) (v 1) = fun i => elimInProof_14 M τ z i * v (elimInProof_103 i) := by
  funext i
  cases i <;> simp [elimInProof_13, elimInProof_14, elimInProof_103, expInProof_4, mul_comm]

private lemma mvPolynomialEqMonomial_13 (y : CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℂ)
    (n : CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M →₀ ℕ) :
    mvPolynomialInProof_476 y (monomial n 1) =
      monomial (n.mapDomain elimInProof_103) (eval y (monomial n 1)) := by
  induction n using Finsupp.induction_linear with
  | zero => simp [mvPolynomialInProof_476]
  | add n₁ n₂ h₁ h₂ =>
    have e : (monomial (n₁ + n₂) (1 : ℂ) : MvPolynomial _ ℂ) = monomial n₁ 1 * monomial n₂ 1 := by
      rw [monomial_mul_monomial, one_mul]
    rw [e, map_mul, h₁, h₂, monomial_mul_monomial, Finsupp.mapDomain_add, map_mul (eval y)]
  | single i k =>
    rw [← X_pow_eq_monomial, map_pow, map_pow, eval_X]
    simp only [mvPolynomialInProof_476, aeval_X]
    rw [mul_pow, ← C_pow, X_pow_eq_monomial, C_mul_monomial, mul_one, Finsupp.mapDomain_single]

private lemma mapDomainEqFinsupp (n : CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M →₀ ℕ) :
    n.mapDomain elimInProof_103 0 = Finsupp.weight (elimInProof_45 g M) n ∧
      n.mapDomain elimInProof_103 1 = Finsupp.weight (elimInProof_49 g M) n := by
  simp only [Finsupp.mapDomain, Finsupp.weight_apply, Finsupp.sum_apply]
  constructor <;> refine Finsupp.sum_congr fun i _ => ?_ <;>
    cases i <;> simp [elimInProof_103, elimInProof_45, elimInProof_49]

private lemma weightedHomogeneousComponentEq_2
    (w : CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℕ) (k : ℕ) (n : CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M →₀ ℕ) (r : ℂ) :
    weightedHomogeneousComponent w k (monomial n r) =
      if Finsupp.weight w n = k then monomial n r else 0 := by
  classical
  ext d
  rw [coeff_weightedHomogeneousComponent]
  by_cases hn : n = d
  · subst hn; split_ifs <;> simp
  · split_ifs <;> simp [coeff_monomial, hn]

private lemma mvPolynomialEqEval_15 (y : CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℂ)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ) (m : Fin 2 →₀ ℕ) :
    (mvPolynomialInProof_476 y P).coeff m = eval y (mvPolynomialInProof_166 (m 0) (m 1) P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial n r =>
    have e : (monomial n r : MvPolynomial _ ℂ) = C r * monomial n 1 := by
      rw [C_mul_monomial, mul_one]
    have hm : n.mapDomain elimInProof_103 = m ↔
        Finsupp.weight (elimInProof_45 g M) n = m 0 ∧
          Finsupp.weight (elimInProof_49 g M) n = m 1 := by
      obtain ⟨h0, h1⟩ := mapDomainEqFinsupp (g := g) (M := M) n
      rw [← h0, ← h1]
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨a, b⟩
        ext j
        fin_cases j
        · exact a
        · exact b
    rw [mvPolynomialInProof_166, weightedHomogeneousComponentEq_2]
    conv_lhs => rw [e, map_mul, mvPolynomialEqMonomial_13, algHom_C, algebraMap_eq,
      coeff_C_mul, coeff_monomial]
    by_cases h2 : Finsupp.weight (elimInProof_49 g M) n = m 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), weightedHomogeneousComponentEq_2]
      by_cases h1 : Finsupp.weight (elimInProof_45 g M) n = m 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
          ite_eq_left_of_eq_true _ _ (eq_true (hm.2 ⟨h1, h2⟩)), e, map_mul, eval_C]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_right_of_eq_false _ _ (eq_false fun h => h1 (hm.1 h).1)]
        simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2),
        ite_eq_right_of_eq_false _ _ (eq_false fun h => h2 (hm.1 h).2)]
      simp
  | add p q hp hq => simp [hp, hq, mvPolynomialInProof_166]

private lemma mvPolynomialInProof_567 (a c : ℕ)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ) :
    IsWeightedHomogeneousElimCondition (mvPolynomialInProof_166 a c P) a c := by
  classical
  refine ⟨weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  intro n hn
  rw [mvPolynomialInProof_166, coeff_weightedHomogeneousComponent] at hn
  split_ifs at hn with h
  · exact weightedHomogeneousComponent_isWeightedHomogeneous _ _ hn
  · exact absurd rfl hn

private lemma evalIdentity_189 (y : CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℂ)
    (Q A : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ) (W κ : ℂ)
    (h : ∀ v : Fin 2 → ℂ, v 0 ≠ 0 → v 1 ≠ 0 →
      eval (fun i => y i * v (elimInProof_103 i)) Q * (v 0 ^ 2 * v 1 ^ (g + 1) * W) =
        κ * eval (fun i => y i * v (elimInProof_103 i)) A) (a c : ℕ) :
    eval y (mvPolynomialInProof_166 a c Q) * W =
      κ * eval y (mvPolynomialInProof_166 (a + 2) (c + (g + 1)) A) := by
  classical
  set e : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 (g + 1) with he
  set m : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 c with hm
  have hmono : (monomial e W : MvPolynomial (Fin 2) ℂ) = C W * X 0 ^ 2 * X 1 ^ (g + 1) := by
    simp [he, X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial]
  have aevalEqEvalEval : monomial e W * mvPolynomialInProof_476 y Q = C κ * mvPolynomialInProof_476 y A := by
    refine funext_set (fun _ => ({0}ᶜ : Set ℂ)) (fun _ => (Set.finite_singleton 0).infinite_compl)
      fun v hvImpl => ?_
    have h0 : v 0 ≠ 0 := hvImpl 0 (Set.mem_univ _)
    have h1 : v 1 ≠ 0 := hvImpl 1 (Set.mem_univ _)
    rw [hmono]
    simp only [map_mul, evalIdentity_279, map_pow, eval_C, eval_X]
    rw [← h v h0 h1]
    ring
  have hc := congrArg (fun p : MvPolynomial (Fin 2) ℂ => p.coeff (e + m)) aevalEqEvalEval
  simp only [coeff_monomial_mul, coeff_C_mul, mvPolynomialEqEval_15] at hc
  have e0 : (e + m) 0 = a + 2 := by simp [he, hm]; omega
  have e1 : (e + m) 1 = c + (g + 1) := by simp [he, hm]; omega
  have m0 : m 0 = a := by simp [hm]
  have m1 : m 1 = c := by simp [hm]
  rw [e0, e1, m0, m1] at hc
  rw [mul_comm]
  exact hc

private lemma elimMemZeroLocus {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ)
    (z : Fin g → ℂ) (s t : ℂ) :
    elimInProof_13 M τ z s t ∈ zeroLocus ℂ (idealMvPolynomial_10 g M) := by
  intro p hp
  exact (mem_vanishingIdeal_iff.mp hp) _ ⟨τ, hτ, z, s, t, rfl⟩

private lemma evalIdentity_71 {d : ℕ} (𝒢 : CoordMvPolynomialSepEqnData (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) d)
    (R : MvPolynomial (Fin d) ℂ) (x : CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℂ) :
    eval x (aeval 𝒢.coord R) = eval (𝒢.imLmEqReLm x) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X, CoordMvPolynomialSepEqnData.imLmEqReLm]

private lemma matrixElimDistinct (hAn : MatrixSiegelCondition) (hNZ : MatrixSiegelCondition_37)
    (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ)
    (I : Option (Fin g) → CharZeroDerivationRankGermData g M) {z : Fin g → ℂ} (hz : matrixElim M τ z I ≠ 0) :
    ∃ z₀, matrixElim M τ z₀ I ≠ 0 ∧ expInProof_2 M τ z₀ (I none) ≠ 0 := by
  have hcont : Continuous fun w => matrixElim M τ w I := by
    unfold matrixElim
    refine Continuous.matrix_det (continuous_matrix fun s t => ?_)
    cases t with
    | none =>
      exact continuousOn_univ.mp (hAn g M τ hτ (I s)).continuousOn
    | some j =>
      exact (continuousOn_univ.mp (hAn g M τ hτ (I s)).fderiv.continuousOn).clm_apply
        continuous_const
  by_contra hcon
  simp only [not_exists, not_and, ne_eq, not_not] at hcon
  have logHeightLeFinrank : (fun w => expInProof_2 M τ w (I none)) =ᶠ[nhds z] 0 := by
    filter_upwards [(isOpen_ne_fun hcont continuous_const).mem_nhds hz] with w hw
    exact hcon w hw
  have hzeroImpl := (hAn g M τ hτ (I none)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ z) logHeightLeFinrank
  obtain ⟨w, hw⟩ := hNZ g M τ hM hτ (I none)
  exact hw (hzeroImpl (Set.mem_univ w))

private lemma evalEqAeval_21 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂ) :
    (eval (elimInProof_13 M τ z s t)).comp
        (MvPolynomial.map (algebraMap ℚ ℂ) :
          MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℚ →+* _) =
      (aeval (Sum.elim (fun c => s * expInProof M τ c)
        (fun c => t * expInProof_2 M τ z c))).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp
  · intro i; cases i <;> simp [elimInProof_13, expInProof_4]

private lemma polynomialEqZero_17 (I : Option (Fin g) → CharZeroDerivationRankGermData g M)
    (q : Polynomial (MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℚ))
    (hq : ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂˣ), SiegelImpl τ →
      q.eval₂ (aeval (Sum.elim (fun c => (s : ℂ) * expInProof M τ c)
          (fun c => (t : ℂ) * expInProof_2 M τ z c))).toRingHom
        ((s : ℂ) ^ 2 * (t : ℂ) ^ (g + 1) * (matrixElim M τ z I / (2 * Real.pi * Complex.I) ^ g)) =
          0)
    (x : CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℂ) :
    ((Polynomial.X * q.map (MvPolynomial.map (algebraMap ℚ ℂ))).map (eval x)).eval
      (matrixSiegel_3 M I x) = 0 := by
  rw [Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.map_map, Polynomial.eval_map]
  unfold matrixSiegel_3
  split_ifs with h
  · obtain ⟨hτ, hx⟩ := h.choose_spec
    by_cases hs : h.choose.2.2.1 = 0
    · simp [hs]
    by_cases ht : h.choose.2.2.2 = 0
    · simp [ht]
    refine mul_eq_zero_of_right _ ?_
    have key := hq h.choose.1 h.choose.2.1 (Units.mk0 _ hs) (Units.mk0 _ ht) hτ
    have hring := evalEqAeval_21 (M := M) h.choose.1 h.choose.2.1 h.choose.2.2.1 h.choose.2.2.2
    rw [← hx] at hring
    rw [hring]
    simpa using key
  · simp

private lemma matrixSiegelEqMatrixElim (I : Option (Fin g) → CharZeroDerivationRankGermData g M)
    (hS : ∀ (I : Option (Fin g) → CharZeroDerivationRankGermData g M) (τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ)
      (z₁ z₂ : Fin g → ℂ) (s₁ t₁ s₂ t₂ : ℂ), SiegelImpl τ₁ → SiegelImpl τ₂ →
      elimInProof_13 M τ₁ z₁ s₁ t₁ = elimInProof_13 M τ₂ z₂ s₂ t₂ →
      s₁ ^ 2 * t₁ ^ (g + 1) * matrixElim M τ₁ z₁ I = s₂ ^ 2 * t₂ ^ (g + 1) * matrixElim M τ₂ z₂ I)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) (z : Fin g → ℂ) (s t : ℂ) :
    matrixSiegel_3 M I (elimInProof_13 M τ z s t) =
      s ^ 2 * t ^ (g + 1) * (matrixElim M τ z I / (2 * Real.pi * Complex.I) ^ g) := by
  have hex : ∃ p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ,
      SiegelImpl p.1 ∧ elimInProof_13 M τ z s t = elimInProof_13 M p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    ⟨(τ, z, s, t), hτ, rfl⟩
  unfold matrixSiegel_3
  rw [dite_eq_left hex]
  have h := hS I _ _ _ _ _ _ _ _ hex.choose_spec.1 hτ hex.choose_spec.2.symm
  rw [← mul_div_assoc, ← mul_div_assoc, h]

theorem lcmLcmPos : ArithmeticAbelianHeightsCondition_124 := by
  intro hCompInProof_9 hSV symplecticGroupInProof_19 errInProof_16 hpresInProof_2 hDD ihxInProof hNZ hAn hEvenInProof_4 argumentInProof_17 g
  obtain ⟨M₁, hM₁, hF⟩ := hCompInProof_9 g
  obtain ⟨M₂, hM₂, hS⟩ := hSV g
  obtain ⟨M₃, hComputable, hC⟩ := symplecticGroupInProof_19 g
  obtain ⟨M₄, hComputable_2, hG⟩ := errInProof_16 g
  refine ⟨Nat.lcm (Nat.lcm (Nat.lcm M₁ M₂) (Nat.lcm M₃ M₄)) 4,
    Nat.lcm_pos (Nat.lcm_pos (Nat.lcm_pos hM₁ hM₂) (Nat.lcm_pos hComputable hComputable_2)) (by norm_num), ?_⟩
  intro M hM hdvd τ hτ I b hb ⟨z, hz⟩
  have hL : Nat.lcm (Nat.lcm M₁ M₂) (Nat.lcm M₃ M₄) ∣ M := (Nat.dvd_lcm_left _ _).trans hdvd
  have d1 : M₁ ∣ M := ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)).trans hL
  have d2 : M₂ ∣ M := ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)).trans hL
  have d3 : M₃ ∣ M := ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)).trans hL
  have mulLePow : M₄ ∣ M := ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)).trans hL
  have valuationIdentity_8 : 4 ∣ M := (Nat.dvd_lcm_right _ _).trans hdvd
  obtain ⟨z₀, hHpres_8, hHpres_6⟩ := matrixElimDistinct hAn hNZ hM hτ I hz
  obtain ⟨ddImpl, 𝒢, h, hpres, hgood, hdisc⟩ := hG M hM mulLePow τ z₀ hτ ⟨I none, hHpres_6⟩
  obtain ⟨q, hqm, hq⟩ := hF M hM d1 I
  have hP := ihxInProof g M hM
  have hPolynomialIdentity_10 : (Polynomial.X * q.map (MvPolynomial.map (algebraMap ℚ ℂ))).Monic :=
    Polynomial.monic_X.mul (hqm.map _)
  have oneLeExpExp : ∀ x ∈ zeroLocus ℂ (idealMvPolynomial_10 g M), eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ≠ 0 →
      ((Polynomial.X * q.map (MvPolynomial.map (algebraMap ℚ ℂ))).map (eval x)).eval
        (matrixSiegel_3 M I x) = 0 :=
    fun x _ _ => polynomialEqZero_17 I q hq x
  have hSLeSubmoduleCompletion : {x | x ∈ zeroLocus ℂ (idealMvPolynomial_10 g M) ∧ eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ≠ 0} ⊆
      zeroLocusEval_2 g M := fun x hx => hgood x hx.1 (hpres.2.2.2.2.2.2.1 x hx.1 hx.2).1
  have hwc : ContinuousOn (matrixSiegel_3 M I) (zeroLocusEval_2 g M) := hC M hM d3 I
  obtain ⟨A, B, castInProof_95, hAB⟩ :=
    hpresInProof_2 _ _ h ddImpl 𝒢 hP hpres _ (matrixSiegel_3 M I) hPolynomialIdentity_10 oneLeExpExp (hwc.mono hSLeSubmoduleCompletion)
  obtain ⟨A', k, hA'⟩ :=
    hDD _ _ h ddImpl 𝒢 hP hpres _ (matrixSiegel_3 M I) A B hPolynomialIdentity_10 oneLeExpExp castInProof_95 hAB
  have fIdentity : ∀ x ∈ zeroLocusEval_2 g M,
      eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ^ k * matrixSiegel_3 M I x = eval x A' := by
    intro x hx
    have hcoords : Continuous fun y : CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℂ =>
        eval (𝒢.imLmEqReLm y) 𝒢.metricStrictBound :=
      (continuous_eval 𝒢.metricStrictBound).comp (continuous_pi fun j => continuous_eval (𝒢.coord j))
    have hFc : ContinuousOn (fun y => eval (𝒢.imLmEqReLm y) 𝒢.metricStrictBound ^ k * matrixSiegel_3 M I y -
        eval y A') (zeroLocusEval_2 g M) :=
      ((hcoords.pow k).continuousOn.mul hwc).sub (continuous_eval A').continuousOn
    have hZeroLocusDistinct : {y | y ∈ zeroLocus ℂ (idealMvPolynomial_10 g M) ∧ eval (𝒢.imLmEqReLm y) 𝒢.metricStrictBound ≠ 0 ∧
        eval y B ≠ 0} ⊆ zeroLocusEval_2 g M := fun y hy => hSLeSubmoduleCompletion ⟨hy.1, hy.2.1⟩
    have hclImpl := hEvenInProof_4 _ _ h ddImpl 𝒢 B hP hpres castInProof_95 hx.1
    have hmem := ((hFc x hx).mono hZeroLocusDistinct).mem_closure_image hclImpl
    have hsub : (fun y => eval (𝒢.imLmEqReLm y) 𝒢.metricStrictBound ^ k * matrixSiegel_3 M I y - eval y A') ''
        {y | y ∈ zeroLocus ℂ (idealMvPolynomial_10 g M) ∧ eval (𝒢.imLmEqReLm y) 𝒢.metricStrictBound ≠ 0 ∧
          eval y B ≠ 0} ⊆ {0} := by
      rintro _ ⟨y, hy, rfl⟩
      exact sub_eq_zero.mpr (hA' y hy.1 hy.2.1 hy.2.2)
    have h0 := closure_mono hsub hmem
    rw [closure_singleton, Set.mem_singleton_iff, sub_eq_zero] at h0
    exact h0
  set Q : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ := aeval 𝒢.coord 𝒢.metricStrictBound ^ k
    with hQ
  have hAevalEqErase : ∀ x, eval x Q = eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ^ k := fun x => by
    rw [hQ, map_pow, evalIdentity_71]
  have hidImpl : ∀ τ' : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ' → ∀ z' : Fin g → ℂ,
      expInProof_2 M τ' z' (I none) ≠ 0 → ∀ v : Fin 2 → ℂ, v 0 ≠ 0 → v 1 ≠ 0 →
      eval (fun i => elimInProof_14 M τ' z' i * v (elimInProof_103 i)) Q *
          (v 0 ^ 2 * v 1 ^ (g + 1) * matrixElim M τ' z' I) =
        (2 * Real.pi * Complex.I) ^ g *
          eval (fun i => elimInProof_14 M τ' z' i * v (elimInProof_103 i)) A' := by
    intro τ' hτ' z' hθ v h0 h1
    rw [← elimIdentity_47]
    obtain ⟨T, hT, hχ⟩ := argumentInProof_17 g M hM valuationIdentity_8 τ' hτ'
    have hxg : elimInProof_13 M τ' z' (v 0) (v 1) ∈ zeroLocusEval_2 g M := by
      refine ⟨elimMemZeroLocus hτ' z' _ _, ⟨T, hT, ?_⟩, ⟨I none, ?_⟩⟩
      · simp only [mvPolynomialInProof_24, map_prod, eval_X] at hχ ⊢
        rw [Finset.prod_ne_zero_iff] at hχ ⊢
        intro c hc
        simpa [elimInProof_13, expInProof_4, h0] using hχ c hc
      · simp [elimInProof_13, h1, hθ]
    have he := fIdentity _ hxg
    rw [matrixSiegelEqMatrixElim I (hS M hM d2) hτ'] at he
    rw [hAevalEqErase, ← he]
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ^ g ≠ 0 := by
      apply pow_ne_zero
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    field_simp
  have hAevalGtElim : mvPolynomialInProof_476 (elimInProof_14 M τ z₀) Q ≠ 0 := by
    intro h0
    have := congrArg (eval (fun _ => (1 : ℂ))) h0
    rw [evalIdentity_279, map_zero] at this
    simp only [mul_one] at this
    rw [hAevalEqErase] at this
    exact pow_ne_zero k hdisc this
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hAevalGtElim
  rw [mvPolynomialEqEval_15] at hm
  set a := m 0
  set c := m 1
  have tendstoInProof_16 := mvPolynomialInProof_567 (g := g) (M := M) a c Q
  refine ⟨mvPolynomialInProof_166 (a + 2) (c + (g + 1)) A',
    mvPolynomialInProof_166 a c Q * X (Sum.inl b) ^ 2 * X (Sum.inr (I none)) ^ (g + 1), a + 2,
    c + (g + 1), mvPolynomialInProof_567 _ _ _, ⟨?_, ?_⟩, ?_, z₀, ?_, hHpres_8⟩
  · convert (tendstoInProof_16.1.mul ((isWeightedHomogeneous_X ℂ _ (Sum.inl b)).pow 2)).mul
      ((isWeightedHomogeneous_X ℂ _ (Sum.inr (I none))).pow (g + 1)) using 1
    simp [elimInProof_45]
  · convert (tendstoInProof_16.2.mul ((isWeightedHomogeneous_X ℂ _ (Sum.inl b)).pow 2)).mul
      ((isWeightedHomogeneous_X ℂ _ (Sum.inr (I none))).pow (g + 1)) using 1
    simp [elimInProof_49]
  · intro τ' hτ' z'
    by_cases hθ : expInProof_2 M τ' z' (I none) = 0
    · simp [elimInProof_14, hθ]
    · have key := evalIdentity_189 (elimInProof_14 M τ' z') Q A' (matrixElim M τ' z' I)
        ((2 * Real.pi * Complex.I) ^ g) (hidImpl τ' hτ' z' hθ) a c
      simp only [map_mul, map_pow, eval_X, elimInProof_14, Sum.elim_inl, Sum.elim_inr]
      simp only [elimInProof_14] at key
      linear_combination (expInProof M τ' b ^ 2 * expInProof_2 M τ' z' (I none) ^ (g + 1)) * key
  · simp only [map_mul, map_pow, eval_X, elimInProof_14, Sum.elim_inl, Sum.elim_inr]
    exact mul_ne_zero (mul_ne_zero hm (pow_ne_zero _ hb)) (pow_ne_zero _ hHpres_6)

end Arithmetic.AbelianHeights
