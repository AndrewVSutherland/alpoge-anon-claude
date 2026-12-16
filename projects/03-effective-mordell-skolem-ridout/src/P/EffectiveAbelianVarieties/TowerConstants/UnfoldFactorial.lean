import P.EffectiveAbelianVarieties.TowerConstants.Factorial
import P.EffectiveAbelianVarieties.TowerConstants.Sized
import P.EffectiveAbelianVarieties.TowerConstants.UnivMembership
import P.EffectiveAbelianVarieties.TowerConstants.FoundationsLemmas

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex Arithmetic.AbelianHeights Arithmetic.AbelianHeights.ThetaEmbeddingBounds QExpansionSystems

open private cardLePow_14 normIdentity_19 normEqIntermediateField inlEqIntermediateField hasDerivAtDeriv from P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.TowerConstantsGt

variable {g M : ℕ}

private theorem baseEqFibre_3 (hL : factorialInProof g ≤ M) (h₄ : 4 ∣ M) {O : Subring ℂ}
    (hO : ∀ z : ℂ, z ^ (4 * M ^ 2) = 1 → z ∈ O) (f : Option (Fin g) → toLexInProof (Fin g) M) {P₀ : MatrixCarrier g} (h₀ : subringMvPolynomial P₀.1) :
    ∃ (S : Type) (_ : Fintype S) (X : DomainReducedBaseDomainData_2 (Sym2 (Fin g) ⊕ Fin g) (toLexInProof (Fin g) M) (toLexInProof (Fin g) M) (toLexInProof (Fin g) 2) S
      8 (4 * (g + 1))), X.SizedImpl (towerConstantsGt g M) ∧ X.Over O ∧ ∃ s : S, ∀ P : MatrixCarrier g, subringMvPolynomial P.1 → ∃ ξ ∈ X.domain,
        X.base s ξ = expInProof M P.1 ∧ X.fibre s ξ = expInProof_2 M P.1 P.2 ∧
          X.form s ξ = (M ^ (8 * (g + 1)) : ℕ) * inrInl_10 M f P ^ 4 := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold factorialInProof; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans h₄)
  obtain ⟨fin, card⟩ := cardLePow_14 (g := g) hM PhaseSurjectiveRelBoundPhaseData.NullConditionCondition
  let := Fintype.ofFinite {s : PhaseSurjectiveRelBoundPhaseData g M // s.NullConditionCondition}
  obtain ⟨χ, hχ, ne⟩ := intermediateFieldNeZero addCommInProof neIffEvenTwo hM h₄ h₀
  obtain ⟨o, o₁, o₂⟩ := PhaseSurjectiveRelBoundPhaseData.nullEqPow (g := g) (M := M)
  obtain ⟨intermediateFieldFrame, hR⟩ := factorialInProof_81 g
  have hC := normLePow_6 g hM (mul_ne_zero two_ne_zero intermediateFieldFrame)
  generalize hn : M ^ (8 * (g + 1)) = n
  let W (s : PhaseSurjectiveRelBoundPhaseData g M) (P : MatrixCarrier g) : ℂ :=
    (of fun i t : Option (Fin g) => s.mvPolynomialIffEval P (.inr (f i)) (.inl (t.elim (.inl true) .inr))).det
  have c₁ : Fintype.card (Sym2 (Fin g) ⊕ Fin g) ≤ (g + 2) ^ 2 := by
    have := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))
    rw [Fintype.card_prod, Fintype.card_fin] at this
    rw [Fintype.card_sum, Fintype.card_fin]
    nlinarith
  have c₂ : Fintype.card (toLexInProof (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  have c₃ : M ^ (2 * g) ≤ M ^ (2 * g * (g + 1)) := Nat.pow_le_pow_right hM.bot_lt (by nlinarith)
  have ex : ∀ s : PhaseSurjectiveRelBoundPhaseData g M, DegreeMvPowerSeriesCondition {ξ | subringMvPolynomial (matrixCarrier M ξ).1} (towerConstantsGt g M) fun ξ =>
      expInProof_13 (finsuppEquivFunOnFinite_2 g M) ξ ^ (4 * (g + 1)) * (n * W s (matrixCarrier M ξ) ^ 4) := fun s => by
    have k := s.cardGtUniv hM (fun i => .inr (f i)) fun t => .inl (t.elim (.inl true) .inr)
    simp only [Sum.isRight_inr, Finset.filter_true, Finset.card_univ, Fintype.card_option, Fintype.card_fin, hn] at k
    refine k.mono (le_trans ?_ (show 4 * ((g + 2) * (M ^ 2 + M + 2 + 2 * g + (g + 2) ^ 2) + (g + 1).factorial) ≤ _ by
      unfold towerConstantsGt; omega))
    nlinarith [Nat.mul_le_mul_left (g + 1) c₁]
  have up : ∀ (s : PhaseSurjectiveRelBoundPhaseData g M) ξ, MatrixCarrierPhaseData M (2 * factorialInProof_24 g) (matrixCarrier M ξ) →
      (∀ r t, ‖s.mvPolynomialIffEval (matrixCarrier M ξ) r t‖ ≤ towerConstantsGt g M) ∧
        ‖n * W s (matrixCarrier M ξ) ^ 4‖ ≤ towerConstantsGt g M := fun s ξ hξ => by
    have k := fun r t => (normIdentity_19 hM s _ r t).trans_le (hC _ (MatrixCarrierPhaseData.mvPolynomialPolynomial_3 (mul_ne_zero two_ne_zero intermediateFieldFrame) hξ) hξ _ _)
    have le : n * ((g + 1).factorial * (3 ^ ((g + 4) * (2 * factorialInProof_24 g)) * 4 ^ g) ^ (g + 1)) ^ 4 ≤ towerConstantsGt g M := by
      rw [← hn]
      exact Nat.le_add_left _ _
    generalize 3 ^ ((g + 4) * (2 * factorialInProof_24 g)) * 4 ^ g = C at k le
    refine ⟨fun r t => (k r t).trans (Nat.cast_le.2 (le_trans ?_ le)), le_trans ?_ (Nat.cast_le.2 le)⟩
    · exact (((Nat.le_self_pow g.succ_ne_zero C).trans (Nat.le_mul_of_pos_left _ (g + 1).factorial_pos)).trans
        (Nat.le_self_pow four_ne_zero _)).trans (Nat.le_mul_of_pos_left _ (hn ▸ pow_pos hM.bot_lt _))
    · rw [norm_mul, norm_pow, Complex.norm_natCast]
      push_cast
      gcongr
      exact (det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => k _ _).trans_eq (by simp)
  have both : ∀ {s t : PhaseSurjectiveRelBoundPhaseData g M} {P Q Z}, s.NullCondition P Q → t.NullCondition P Z → ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧
      (fun a => s.mvPolynomialIffEval Q (.inl a) (.inl (.inl false))) = c • (fun a => t.mvPolynomialIffEval Z (.inl a) (.inl (.inl false))) ∧
      (fun b => s.mvPolynomialIffEval Q (.inr b) (.inl (.inl true))) = d • (fun b => t.mvPolynomialIffEval Z (.inr b) (.inl (.inl true))) ∧
      n * W s Q ^ 4 = c ^ 8 * d ^ (4 * (g + 1)) * (n * W t Z ^ 4) := by
    rintro s t P Q Z ⟨c, d, hc, hd, h₁⟩ ⟨c', d', hc', hd', h₃⟩
    refine ⟨c' / c, d' / d, div_ne_zero hc' hc, div_ne_zero hd' hd, funext fun a => ?_, funext fun b => ?_, ?_⟩
    · have e : c * _ = c' * _ := (h₁.valueImpl (.inl a) false).symm.trans (h₃.valueImpl (.inl a) false)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hc]
    · have e : d * _ = d' * _ := (h₁.valueImpl (.inr b) true).symm.trans (h₃.valueImpl (.inr b) true)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hd]
    · rw [mul_left_comm, div_pow, div_pow, div_mul_div_comm, div_mul_eq_mul_div, ← h₃.detLogIff f, h₁.detLogIff f,
        mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hd))]
  let X : DomainReducedBaseDomainData_2 (Sym2 (Fin g) ⊕ Fin g) (toLexInProof (Fin g) M) (toLexInProof (Fin g) M) (toLexInProof (Fin g) 2)
      {s : PhaseSurjectiveRelBoundPhaseData g M // s.NullConditionCondition} 8 (4 * (g + 1)) :=
    { domain := {ξ | subringMvPolynomial (matrixCarrier M ξ).1}
      reduced := {ξ | MatrixCarrierReducedPhaseData M (matrixCarrier M ξ)}
      base := fun s ξ a => s.1.mvPolynomialIffEval (matrixCarrier M ξ) (.inl a) (.inl (.inl false))
      fibre := fun s ξ b => s.1.mvPolynomialIffEval (matrixCarrier M ξ) (.inr b) (.inl (.inl true))
      form := fun s ξ => n * W s.1 (matrixCarrier M ξ) ^ 4
      denominator := finsuppEquivFunOnFinite_2 g M
      differentiableOnIdentity_2 := χ
      isOpen := isOpenMatrixCarrier
      isPreconnected := isPreconnectedMatrixCarrier
      hReducedSubsetDomain := fun ξ hξ => (MatrixCarrierReducedPhaseData.reduced hξ).pNeEval
      lamMemIcc := fun ξ hξ t ht => matrixCarrierGtAdd hξ ht
      hDomainGtBase := fun s a => ⟨_, by simpa using s.1.mulGtIsRight hM (.inl a) false⟩
      hDomainGtExp := fun s b => ⟨_, by simpa using s.1.mulGtIsRight hM (.inr b) true⟩
      cardGt_4 := fun s => ⟨_, ex s.1⟩
      conjugate := fun s s' ξ hξ => by
        obtain ⟨P, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨Q, k₁, k₃⟩ := s'.2.1 P h₁
        obtain ⟨finiteIndexInProof, rfl⟩ := matrixCarrierEqP hM k₁.1
        exact ⟨finiteIndexInProof, k₁, both h₃ k₃⟩
      reduce := fun s ξ hξ => by
        obtain ⟨P, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨t, Q, k₁, k₂, k₃⟩ := addIdentity_115 hM h₂ h₁
        obtain ⟨finiteIndexInProof, rfl⟩ := matrixCarrierEqP hM k₂.reduced.symm
        exact ⟨⟨t, k₁⟩, finiteIndexInProof, k₂, both h₃ k₃⟩
      upper := ⟨M ^ 2 * (4 * g + 8) * factorialInProof_24 g, towerConstantsGt g M,
        {ξ | MatrixCarrierPhaseData M (2 * factorialInProof_24 g) (matrixCarrier M ξ)}, fun ξ hξ => (hR M hM _ hξ).adjoinIdentity_2 intermediateFieldFrame,
        fun ξ hξ => MatrixCarrierPhaseData.mvPolynomialPolynomial_3 (mul_ne_zero two_ne_zero intermediateFieldFrame) hξ, fun ξ hξ B hB t ht => (hR M hM _ hξ).shift intermediateFieldFrame hB ht,
        fun s ξ hξ => ⟨fun _ => (up s.1 ξ hξ).1 _ _, fun _ => (up s.1 ξ hξ).1 _ _, (up s.1 ξ hξ).2⟩⟩
      lower := fun s ξ hξ => by
        obtain ⟨a, ha⟩ := (MatrixCarrierReducedPhaseData.reduced hξ).normBoundInProof_2 hL
        obtain ⟨b, hb⟩ := MatrixCarrierReducedPhaseData.normBoundInProof_2 hξ hL
        obtain ⟨a, rfl⟩ := s.1.surjectiveInProof_4 a
        obtain ⟨b, rfl⟩ := s.1.surjectiveInProof_5 b
        exact ⟨⟨a, ha.trans_eq (inlEqIntermediateField hM _ (MatrixCarrierReducedPhaseData.reduced hξ).pNeEval a).symm⟩, b,
          hb.trans_eq (normIdentity_19 hM s.1 (matrixCarrier M ξ) (.inr b) (.inl (.inl true))).symm⟩
      compact := fun δ hδ => by
        obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.pi / (32 * (g + 1).factorial) := ⟨_, rfl⟩
        have t0 : 0 < t := by rw [ht]; positivity
        obtain ⟨K, k₁, k₂, k₃⟩ := pMemK (g := g) hM
          (12 ^ (2 * (g + 1).factorial * g) / δ / t)
        refine ⟨_, isCompactMembership hM k₁, fun ξ hξ => k₂ _ hξ, fun s ξ hξ h => k₃ _ hξ ?_⟩
        obtain ⟨c, hc⟩ := s.1.relBound_6 χ hχ (nNeValuation 4 (1, 0)) ⟨_, sub_zero _⟩
        have e := (h c).trans ((inlEqIntermediateField hM _ (MatrixCarrierReducedPhaseData.reduced hξ).pNeEval _).trans_le
          ((MatrixCarrierReducedPhaseData.reduced hξ).intermediateFieldLeFactorial hc))
        rw [← ht, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _), ← le_div_iff₀ hδ] at e
        rw [le_div_iff₀' t0]
        linarith [Real.add_one_le_exp (t * hermiteInProof (matrixCarrier M ξ).1)]
      finCasesSubNeZeroNe := by
        obtain ⟨ξ, rfl⟩ := matrixCarrierEqP hM h₀.1
        refine ⟨⟨o, o₁⟩, ξ, h₀, fun c => ?_⟩
        rw [o₂, ← norm_ne_zero_iff]
        exact (normEqIntermediateField hM h₀ _).trans_ne (norm_ne_zero_iff.2 (ne c))
      reducedInProof := fun s ξ hξ c d v hc hd => by
        have h4 : 4 * M ^ 2 ≠ 0 := by positivity
        simp only [matrixCarrierIdentity] at hc hd
        refine valueEqZero_150 hM ((MatrixCarrierReducedPhaseData.reduced hξ).qEqZero_3 hL
          (matrixCarrierIsSymm v) (c := c) (d := d) (fun b => ?_) fun b => ?_)
        · obtain ⟨a, rfl⟩ := s.1.surjectiveInProof_4 b
          exact hasDerivAtDeriv h4 (s.1.powEqOne (.inl a)) (hc a)
        · obtain ⟨a, rfl⟩ := s.1.surjectiveInProof_5 b
          exact hasDerivAtDeriv h4 (s.1.powEqOne (.inr a)) (hd a) }
  have two : (g + 2) ^ 2 + 2 * g ≤ towerConstantsGt g M := le_trans (by nlinarith [Nat.zero_le (M ^ 2 + M)])
    (show 4 * ((g + 2) * (M ^ 2 + M + 2 + 2 * g + (g + 2) ^ 2)) ≤ _ by unfold towerConstantsGt; omega)
  have sized : X.SizedImpl (towerConstantsGt g M) :=
    { card := ⟨by omega, by unfold towerConstantsGt; omega, by unfold towerConstantsGt; omega, by
        rw [← Nat.card_eq_fintype_card, towerConstantsGt]; omega⟩
      degree := le_trans (b := g * M ^ 2) (by simp [X, finsuppEquivFunOnFinite_2, Finsupp.degree_eq_sum])
        (by unfold towerConstantsGt; omega)
      base := fun s a => by simpa using (s.1.mulGtIsRight hM (.inl a) false).mono (B := towerConstantsGt g M) (by omega)
      fibre := fun s b => by simpa using (s.1.mulGtIsRight hM (.inr b) true).mono (B := towerConstantsGt g M) (by omega)
      form := fun s => ex s.1
      upper := fun ξ hξ B hB t ht => by
        have k := (hR M hM _ hξ).shift intermediateFieldFrame (le_trans (by unfold towerConstantsGt; omega) hB) ht
        exact ⟨MatrixCarrierPhaseData.mvPolynomialPolynomial_3 (mul_ne_zero two_ne_zero intermediateFieldFrame) k, fun s =>
          ⟨fun _ => (up s.1 _ k).1 _ _, fun _ => (up s.1 _ k).1 _ _, (up s.1 _ k).2⟩⟩ }
  have inside : X.Over O :=
    { base := fun s a => by simpa using s.1.isRightMembership hO (.inl a) false
      fibre := fun s b => by simpa using s.1.isRightMembership hO (.inr b) true
      form := fun s => by
        have k := s.1.univMembership hO (fun i => .inr (f i)) fun t => .inl (t.elim (.inl true) .inr)
        simp only [Sum.isRight_inr, Finset.filter_true, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
          hn] at k
        exact k }
  refine ⟨_, _, X, sized, inside, ⟨o, o₁⟩, fun P hP => ?_⟩
  obtain ⟨ξ, rfl⟩ := matrixCarrierEqP hM hP.1
  refine ⟨ξ, hP, ?_, ?_, ?_⟩ <;> simp only [X, W, o₂] <;> rfl

private theorem differentiableGt_13 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω) (b : toLexInProof (Fin g) M) :
    Differentiable ℂ fun z => expInProof_2 M Ω z b := by
  obtain ⟨f, f₁, f₂⟩ := h.differentiableAtGtTop.algebraicIndependentEqZero h (mvPolynomialEqAeval b)
  obtain ⟨P, hP⟩ := h.algebraMapEqAeval
  have e : (fun z => expInProof_2 M Ω z b) = fun z => phaseInProof_2 b * f z := by
    funext z
    obtain ⟨a, rfl⟩ := P.surjective z
    have e := congrFun (inrIdentity_4 (P := (Ω, mapsToIdentity Ω a)) h b) (.inl (.inl true))
    simp only [inlIsRight, elimInProof_22, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, inlInrTerm,
      inlInr_13, one_mul] at e
    have e' := (intermediateFieldEqTerm h.1 (mvPolynomialEqAeval b) a).symm.trans (f₂ a)
    rw [ofReal_one, one_mul] at e'
    rw [hP, e, mul_left_cancel₀ (valueNeZero_7 _) e']
  rw [e]
  exact f₁.const_mul _

private theorem powIdentity_179 {τ : Matrix (Fin g) (Fin g) ℂ} (h : SiegelImpl τ) (z : Fin g → ℂ)
    (f : Option (Fin g) → CharZeroDerivationRankGermData g M) :
    inrInl_10 M f (τ, z) = matrixElim M τ z f / (2 * Real.pi * Complex.I) ^ g := by
  have e := det_mul_row (fun t : Option (Fin g) => t.elim (1 : ℂ) fun _ => (2 * Real.pi * Complex.I)⁻¹)
    (of fun s t : Option (Fin g) => t.elim (expInProof_2 M τ z (f s)) fun j =>
      fderiv ℂ (fun w => expInProof_2 M τ w (f s)) z (Pi.single j 1))
  rw [Fintype.prod_option] at e
  simp only [Option.elim_none, Option.elim_some, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [div_eq_inv_mul, ← inv_pow, matrixElim, ← e, inrInl_10]
  congr 1
  ext s t
  cases t with
  | none => simp [inlIsRight, elimInProof_22]
  | some j =>
    have d := ((differentiableGt_13 h (f s)) z).hasFDerivAt.hasLineDerivAt (Pi.single j 1)
    simp only [HasLineDerivAt, ← Pi.single_smul, smul_eq_mul, mul_one] at d
    simp only [of_apply, Option.elim_some, inlIsRight, elimInProof_22, Sum.elim_inr, d.deriv, div_eq_inv_mul]

theorem unfoldFactorial_2 :
    ArithmeticAbelianHeightsCondition_33 factorialInProof_46 factorialInProof_61 := by
  intro g
  refine ⟨by unfold factorialInProof_46 factorialInProof; positivity, fun M hM hd => ⟨Nat.factorial_pos _, fun f => ?_⟩⟩
  have le : 4 * factorialInProof g ≤ M := Nat.le_of_dvd hM hd
  have h4 : 4 * M ^ 2 ≠ 0 := by positivity
  have hζ := Complex.isPrimitiveRoot_exp _ h4
  generalize exp (2 * Real.pi * I / (4 * M ^ 2 : ℕ)) = ζ at hζ
  have key : PolynomialMvPolynomialCondition_14 (systemInProof_6 g M) (systemInProof (towerConstantsGt_2 g M) * (4 * M ^ 2) * 4 ^ g * 4)
      {d : MatrixCarrier g × ℂˣ × ℂˣ | SiegelImpl d.1.1}
      (fun d => Sum.elim (fun c => (d.2.1 : ℂ) * expInProof M d.1.1 c)
        fun c => (d.2.2 : ℂ) * expInProof_2 M d.1.1 d.1.2 c)
      fun d => d.2.1 ^ 2 * d.2.2 ^ (g + 1) * inrInl_10 M f d.1 := by
    rcases Set.eq_empty_or_nonempty {P : MatrixCarrier g | SiegelImpl P.1} with e | ⟨P₀, h₀⟩
    · refine ⟨1, 1, one_ne_zero, Nat.succ_le_of_lt ?_, by simp, by simp,
        fun P hP => absurd hP (Set.eq_empty_iff_forall_notMem.1 e P.1)⟩
      unfold systemInProof_6 systemInProof_3
      positivity
    have := NeZero.mk h4
    obtain ⟨S, _, X, hA, hO, s, hX⟩ := baseEqFibre_3 (by omega) ((dvd_mul_right _ _).trans hd)
      (O := (Algebra.adjoin ℤ {ζ}).toSubring) (fun z hz => by
        obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
        exact pow_mem (Algebra.self_mem_adjoin_singleton ℤ ζ) i) f h₀
    refine PolynomialMvPolynomialCondition_14.mvPolynomialToRingHom (pow_ne_zero _ hM.ne') four_ne_zero ((X.domainGtForm hA h4 hζ.pow_eq_one hO (by omega)
      (by omega) (e := 4 ^ g) (by positivity) ?_ s).transfer MvPolynomial.X fun ⟨P, c, d⟩ hP => ?_)
    · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow, Nat.reduceMul]
      omega
    · obtain ⟨ξ, hξ, e₁, e₂, e₃⟩ := hX P hP
      refine ⟨(ξ, c, d), hξ, ?_, fun r => by simp only [e₁, e₂, MvPolynomial.aeval_X]⟩
      simp only [e₃]
      ring
  obtain ⟨q, h₁, h₂, h₃⟩ := key.monicEqZero_3
  refine ⟨q, h₁, h₂, fun τ z s t hτ => ?_⟩
  rw [← powIdentity_179 hτ]
  exact h₃ ((τ, z), s, t) hτ

end ExplicitAbelianVarieties
