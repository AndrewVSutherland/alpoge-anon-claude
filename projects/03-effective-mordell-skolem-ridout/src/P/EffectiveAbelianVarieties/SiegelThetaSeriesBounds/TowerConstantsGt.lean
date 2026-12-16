import P.EffectiveAbelianVarieties.QExpansionSystems.Sized
import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.FactorialPos
import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.AddIdentity
import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.IsRightDetFromBlocksZero
import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.Factorial
import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.QEqZero
import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.CardGtUniv

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex Arithmetic.AbelianHeights QExpansionSystems

def towerConstantsGt (g N : ℕ) : ℕ := (N ^ (2 * g) * (4 * N ^ 2)) ^ (2 * N ^ (2 * g)) + N ^ (2 * g * (g + 1)) + g * N ^ 2 +
  4 * ((g + 2) * (N ^ 2 + N + 2 + 2 * g + (g + 2) ^ 2) + (g + 1).factorial) + N ^ 2 * (4 * g + 8) * factorialInProof_24 g +
  N ^ (8 * (g + 1)) * ((g + 1).factorial * (3 ^ ((g + 4) * (2 * factorialInProof_24 g)) * 4 ^ g) ^ (g + 1)) ^ 4

variable {g N : ℕ}

private theorem cardLePow_14 (hN : N ≠ 0) (p : PhaseSurjectiveRelBoundPhaseData g N → Prop) :
    Finite {s // p s} ∧ Nat.card {s // p s} ≤ (N ^ (2 * g) * (4 * N ^ 2)) ^ (2 * N ^ (2 * g)) := by
  have h : 0 < 4 * N ^ 2 := by positivity
  let f : {s // p s} → IsRightCarrier_2 g N → toLexInProof (Fin g) N × Polynomial.nthRootsFinset (4 * N ^ 2) (1 : ℂ) := fun s b =>
    (b.elim s.1.left s.1.right, ⟨s.1.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.1.powEqOne b)⟩)
  have inj : Function.Injective f := fun s t e => Subtype.ext <| PhaseSurjectiveRelBoundPhaseData.ext
    (funext fun b => congrArg Prod.fst (congrFun e (.inl b))) (funext fun b => congrArg Prod.fst (congrFun e (.inr b)))
    (funext fun b => congrArg (·.2.1) (congrFun e b))
  refine ⟨.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  have e : Nat.card (toLexInProof (Fin g) N) = N ^ (2 * g) := by simp [two_mul, pow_add]
  rw [Nat.card_fun, Nat.card_prod, Nat.card_sum, e, Nat.card_eq_finsetCard, ← two_mul]
  gcongr
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

private theorem normIdentity_19 (hM : N ≠ 0) (s : PhaseSurjectiveRelBoundPhaseData g N) (P : MatrixCarrier g) (r : IsRightCarrier_2 g N)
    (t : IsRightCarrier g) : ‖s.mvPolynomialIffEval P r t‖ = ‖inlIsRight N P (r.map s.left s.right) t‖ := by
  rw [PhaseSurjectiveRelBoundPhaseData.mvPolynomialIffEval, Pi.smul_apply, norm_smul, norm_eq_one_of_pow_eq_one (s.powEqOne r) (by positivity),
    one_mul]

private theorem normEqIntermediateField (hM : N ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω) (b : toLexInProof (Fin g) N) :
    ‖expInProof N Ω b‖ = ‖intermediateFieldInProof Ω (mvPolynomialEqAeval b)‖ := by
  rw [mulIdentity_20 h.1, norm_mul, norm_eq_one_of_pow_eq_one (powEqOne_2 b) (by positivity),
    one_mul]

private theorem inlEqIntermediateField (hM : N ≠ 0) (s : PhaseSurjectiveRelBoundPhaseData g N) {P : MatrixCarrier g} (h : subringMvPolynomial P.1)
    (a : toLexInProof (Fin g) N) : ‖s.mvPolynomialIffEval P (.inl a) (.inl (.inl false))‖ = ‖intermediateFieldInProof P.1 (mvPolynomialEqAeval (s.left a))‖ :=
  (normIdentity_19 hM s P (.inl a) (.inl (.inl false))).trans (normEqIntermediateField hM h (s.left a))

private theorem hasDerivAtDeriv {F : ℂ → ℂ} {η c x : ℂ} {n : ℕ} (hn : n ≠ 0) (hη : η ^ n = 1)
    (h : HasDerivAt (fun t => η * F t) (c * (η * x)) 0) : HasDerivAt F (c * x) 0 := by
  have h0 : η ≠ 0 := fun e => by simp [e, hn] at hη
  simpa only [mul_left_comm c, inv_mul_cancel_left₀ h0] using h.const_mul η⁻¹

theorem baseEqFibre (hN : 2 * factorialInProof g ≤ N) (h₂ : Even N) : ∃ (S : Type) (_ : Fintype S)
    (X : DomainReducedBaseDomainData (Sym2 (Fin g) ⊕ Fin g) (toLexInProof (Fin g) N) (toLexInProof (Fin g) N) (Option (Fin g) → toLexInProof (Fin g) N) S 8
      (4 * (g + 1))) (r t : ℝ), X.SizedImpl (towerConstantsGt g N) ∧ 4 ^ g * r < t ∧
      (∀ χ, PhaseCondition χ → X.ReducedBaseCondition χ t) ∧ X.toAffinePoint_2 r ∧
      ∃ (s : S) (n : ℂ), ∀ P : MatrixCarrier g, subringMvPolynomial P.1 → ∃ ξ ∈ X.domain, X.base s ξ = expInProof N P.1 ∧
        X.fibre s ξ = expInProof_2 N P.1 P.2 ∧ X.form s ξ = fun f => n * inrInl_10 N f P ^ 4 := by
  have hL : factorialInProof g ≤ N := by omega
  have hM : N ≠ 0 := (lt_of_lt_of_le (by unfold factorialInProof; positivity) hL).ne'
  obtain ⟨fin, card⟩ := cardLePow_14 (g := g) hM PhaseSurjectiveRelBoundPhaseData.NullConditionCondition
  let := Fintype.ofFinite {s : PhaseSurjectiveRelBoundPhaseData g N // s.NullConditionCondition}
  obtain ⟨o, o₁, o₂⟩ := PhaseSurjectiveRelBoundPhaseData.nullEqPow (g := g) (M := N)
  obtain ⟨intermediateFieldFrame, hR⟩ := factorialInProof_81 g
  have hC := normLePow_6 g hM (mul_ne_zero two_ne_zero intermediateFieldFrame)
  obtain ⟨n, hn⟩ : ∃ n, n = N ^ (8 * Fintype.card (Option (Fin g))) := ⟨_, rfl⟩
  let W (s : PhaseSurjectiveRelBoundPhaseData g N) (P : MatrixCarrier g) (f : Option (Fin g) → toLexInProof (Fin g) N) : ℂ :=
    (of fun i t : Option (Fin g) => s.mvPolynomialIffEval P (.inr (f i)) (.inl (t.elim (.inl true) .inr))).det
  have c₁ : Fintype.card (Sym2 (Fin g) ⊕ Fin g) ≤ (g + 2) ^ 2 := by
    have := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))
    rw [Fintype.card_prod, Fintype.card_fin] at this
    rw [Fintype.card_sum, Fintype.card_fin]
    nlinarith
  have c₂ : Fintype.card (toLexInProof (Fin g) N) = N ^ (2 * g) := by simp [two_mul, pow_add]
  have c₃ : N ^ (2 * g) ≤ N ^ (2 * g * (g + 1)) := Nat.pow_le_pow_right hM.bot_lt (by nlinarith)
  have ex : ∀ (s : PhaseSurjectiveRelBoundPhaseData g N) f, DegreeMvPowerSeriesCondition {ξ | subringMvPolynomial (matrixCarrier N ξ).1} (towerConstantsGt g N) fun ξ =>
      expInProof_13 (finsuppEquivFunOnFinite_2 g N) ξ ^ (4 * (g + 1)) * (n * W s (matrixCarrier N ξ) f ^ 4) := fun s f => by
    have k := s.cardGtUniv hM (fun i => .inr (f i)) fun t => .inl (t.elim (.inl true) .inr)
    rw [← hn] at k
    simp only [Sum.isRight_inr, Finset.filter_true, Finset.card_univ, Fintype.card_option, Fintype.card_fin] at k
    refine k.mono (le_trans ?_ (show 4 * ((g + 2) * (N ^ 2 + N + 2 + 2 * g + (g + 2) ^ 2) + (g + 1).factorial) ≤ _ by
      unfold towerConstantsGt; omega))
    nlinarith [Nat.mul_le_mul_left (g + 1) c₁]
  have up : ∀ (s : PhaseSurjectiveRelBoundPhaseData g N) ξ, MatrixCarrierPhaseData N (2 * factorialInProof_24 g) (matrixCarrier N ξ) →
      (∀ r t, ‖s.mvPolynomialIffEval (matrixCarrier N ξ) r t‖ ≤ towerConstantsGt g N) ∧
        ∀ f, ‖n * W s (matrixCarrier N ξ) f ^ 4‖ ≤ towerConstantsGt g N := fun s ξ hξ => by
    have k := fun r t => (normIdentity_19 hM s _ r t).trans_le (hC _ (MatrixCarrierPhaseData.mvPolynomialPolynomial_3 (mul_ne_zero two_ne_zero intermediateFieldFrame) hξ) hξ _ _)
    have le : n * ((g + 1).factorial * (3 ^ ((g + 4) * (2 * factorialInProof_24 g)) * 4 ^ g) ^ (g + 1)) ^ 4 ≤ towerConstantsGt g N := by
      rw [hn, Fintype.card_option, Fintype.card_fin]
      exact Nat.le_add_left _ _
    generalize 3 ^ ((g + 4) * (2 * factorialInProof_24 g)) * 4 ^ g = C at k le
    refine ⟨fun r t => (k r t).trans (Nat.cast_le.2 (le_trans ?_ le)), fun f => le_trans ?_ (Nat.cast_le.2 le)⟩
    · exact (((Nat.le_self_pow g.succ_ne_zero C).trans (Nat.le_mul_of_pos_left _ (g + 1).factorial_pos)).trans
        (Nat.le_self_pow four_ne_zero _)).trans (Nat.le_mul_of_pos_left _ (hn ▸ pow_pos hM.bot_lt _))
    · rw [norm_mul, norm_pow, Complex.norm_natCast]
      push_cast
      gcongr
      exact (det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => k _ _).trans_eq (by simp)
  have both : ∀ {s t : PhaseSurjectiveRelBoundPhaseData g N} {P Q Z}, s.NullCondition P Q → t.NullCondition P Z → ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧
      (fun a => s.mvPolynomialIffEval Q (.inl a) (.inl (.inl false))) = c • (fun a => t.mvPolynomialIffEval Z (.inl a) (.inl (.inl false))) ∧
      (fun b => s.mvPolynomialIffEval Q (.inr b) (.inl (.inl true))) = d • (fun b => t.mvPolynomialIffEval Z (.inr b) (.inl (.inl true))) ∧
      (fun f => n * W s Q f ^ 4) = (c ^ 8 * d ^ (4 * (g + 1))) • fun f => n * W t Z f ^ 4 := by
    rintro s t P Q Z ⟨c, d, hc, hd, h₁⟩ ⟨c', d', hc', hd', h₃⟩
    refine ⟨c' / c, d' / d, div_ne_zero hc' hc, div_ne_zero hd' hd, funext fun a => ?_, funext fun b => ?_,
      funext fun f => ?_⟩
    · have e : c * _ = c' * _ := (h₁.valueImpl (.inl a) false).symm.trans (h₃.valueImpl (.inl a) false)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hc]
    · have e : d * _ = d' * _ := (h₁.valueImpl (.inr b) true).symm.trans (h₃.valueImpl (.inr b) true)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hd]
    · rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, div_pow, div_pow, div_mul_div_comm, div_mul_eq_mul_div,
        ← h₃.detLogIff f, h₁.detLogIff f, mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hd))]
  let X : DomainReducedBaseDomainData (Sym2 (Fin g) ⊕ Fin g) (toLexInProof (Fin g) N) (toLexInProof (Fin g) N) (Option (Fin g) → toLexInProof (Fin g) N)
      {s : PhaseSurjectiveRelBoundPhaseData g N // s.NullConditionCondition} 8 (4 * (g + 1)) :=
    { domain := {ξ | subringMvPolynomial (matrixCarrier N ξ).1}
      reduced := {ξ | MatrixCarrierReducedPhaseData N (matrixCarrier N ξ)}
      base := fun s ξ a => s.1.mvPolynomialIffEval (matrixCarrier N ξ) (.inl a) (.inl (.inl false))
      fibre := fun s ξ b => s.1.mvPolynomialIffEval (matrixCarrier N ξ) (.inr b) (.inl (.inl true))
      form := fun s ξ f => n * W s.1 (matrixCarrier N ξ) f ^ 4
      denominator := finsuppEquivFunOnFinite_2 g N
      size := fun ξ => hermiteInProof (matrixCarrier N ξ).1
      isOpen := isOpenMatrixCarrier
      isPreconnected := isPreconnectedMatrixCarrier
      hReducedSubsetDomain := fun ξ hξ => (MatrixCarrierReducedPhaseData.reduced hξ).pNeEval
      lamMemIcc := fun ξ hξ t ht => matrixCarrierGtAdd hξ ht
      hDomainGtBase := fun s a => ⟨_, by simpa using s.1.mulGtIsRight hM (.inl a) false⟩
      hDomainGtExp := fun s b => ⟨_, by simpa using s.1.mulGtIsRight hM (.inr b) true⟩
      cardGt_4 := fun s f => ⟨_, ex s.1 f⟩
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
      upper := ⟨N ^ 2 * (4 * g + 8) * factorialInProof_24 g, towerConstantsGt g N,
        {ξ | MatrixCarrierPhaseData N (2 * factorialInProof_24 g) (matrixCarrier N ξ)}, fun ξ hξ => (hR N hM _ hξ).adjoinIdentity_2 intermediateFieldFrame,
        fun ξ hξ => MatrixCarrierPhaseData.mvPolynomialPolynomial_3 (mul_ne_zero two_ne_zero intermediateFieldFrame) hξ, fun ξ hξ B hB t ht => (hR N hM _ hξ).shift intermediateFieldFrame hB ht,
        fun s ξ hξ => ⟨fun _ => (up s.1 ξ hξ).1 _ _, fun _ => (up s.1 ξ hξ).1 _ _, (up s.1 ξ hξ).2⟩⟩
      lower := fun s ξ hξ => by
        obtain ⟨a, ha⟩ := (MatrixCarrierReducedPhaseData.reduced hξ).normBoundInProof_2 hL
        obtain ⟨b, hb⟩ := MatrixCarrierReducedPhaseData.normBoundInProof_2 hξ hL
        obtain ⟨a, rfl⟩ := s.1.surjectiveInProof_4 a
        obtain ⟨b, rfl⟩ := s.1.surjectiveInProof_5 b
        exact ⟨⟨a, ha.trans_eq (inlEqIntermediateField hM _ (MatrixCarrierReducedPhaseData.reduced hξ).pNeEval a).symm⟩, b,
          hb.trans_eq (normIdentity_19 hM s.1 (matrixCarrier N ξ) (.inr b) (.inl (.inl true))).symm⟩
      compact := fun t => by
        obtain ⟨K, k₁, k₂, k₃⟩ := pMemK (g := g) hM t
        exact ⟨_, isCompactMembership hM k₁, fun ξ hξ => k₂ _ hξ, fun ξ hξ h => k₃ _ hξ h⟩
      reducedInProof := fun s ξ hξ c d v hc hd => by
        have h4 : 4 * N ^ 2 ≠ 0 := by positivity
        simp only [matrixCarrierIdentity] at hc hd
        refine valueEqZero_150 hM ((MatrixCarrierReducedPhaseData.reduced hξ).qEqZero_3 hL
          (matrixCarrierIsSymm v) (c := c) (d := d) (fun b => ?_) fun b => ?_)
        · obtain ⟨a, rfl⟩ := s.1.surjectiveInProof_4 b
          exact hasDerivAtDeriv h4 (s.1.powEqOne (.inl a)) (hc a)
        · obtain ⟨a, rfl⟩ := s.1.surjectiveInProof_5 b
          exact hasDerivAtDeriv h4 (s.1.powEqOne (.inr a)) (hd a) }
  obtain ⟨r, c, hc, hr, low⟩ := factorialPos hN
  have two : (g + 2) ^ 2 + 2 * g ≤ towerConstantsGt g N := le_trans (by nlinarith [Nat.zero_le (N ^ 2 + N)])
    (show 4 * ((g + 2) * (N ^ 2 + N + 2 + 2 * g + (g + 2) ^ 2)) ≤ _ by unfold towerConstantsGt; omega)
  have sized : X.SizedImpl (towerConstantsGt g N) :=
    { card := ⟨by omega, by unfold towerConstantsGt; omega, by unfold towerConstantsGt; omega, by
        rw [Fintype.card_fun, c₂, Fintype.card_option, Fintype.card_fin, ← pow_mul, towerConstantsGt]; omega, by
        rw [← Nat.card_eq_fintype_card, towerConstantsGt]; omega⟩
      degree := le_trans (b := g * N ^ 2) (by simp [X, finsuppEquivFunOnFinite_2, Finsupp.degree_eq_sum])
        (by unfold towerConstantsGt; omega)
      base := fun s a => by simpa using (s.1.mulGtIsRight hM (.inl a) false).mono (B := towerConstantsGt g N) (by omega)
      fibre := fun s b => by simpa using (s.1.mulGtIsRight hM (.inr b) true).mono (B := towerConstantsGt g N) (by omega)
      form := fun s f => ex s.1 f
      upper := fun ξ hξ B hB t ht => by
        have k := (hR N hM _ hξ).shift intermediateFieldFrame (le_trans (by unfold towerConstantsGt; omega) hB) ht
        exact ⟨MatrixCarrierPhaseData.mvPolynomialPolynomial_3 (mul_ne_zero two_ne_zero intermediateFieldFrame) k, fun s =>
          ⟨fun _ => (up s.1 _ k).1 _ _, fun _ => (up s.1 _ k).1 _ _, (up s.1 _ k).2⟩⟩ }
  refine ⟨_, _, X, r, _, sized, hr, fun χ hχ => ⟨12 ^ (2 * (g + 1).factorial * g), fun s ξ hξ => ?_⟩,
    ⟨c, hc, fun s ξ hξ => ?_⟩, ⟨o, o₁⟩, n, fun P hP => ?_⟩
  · obtain ⟨a, ha⟩ := s.1.relBound_6 χ hχ (nNeValuation 4 (1, 0)) ⟨_, sub_zero _⟩
    exact ⟨a, (inlEqIntermediateField hM _ (MatrixCarrierReducedPhaseData.reduced hξ).pNeEval _).trans_le ((MatrixCarrierReducedPhaseData.reduced hξ).intermediateFieldLeFactorial ha)⟩
  · obtain ⟨f, hf⟩ := low _ (MatrixCarrierReducedPhaseData.reduced hξ)
    obtain ⟨f, rfl⟩ := s.1.surjectiveInProof_5.comp_left f
    refine ⟨f, hf.trans ?_⟩
    have e : W s.1 (matrixCarrier N ξ) f =
        (∏ i, s.1.phase (.inr (f i))) * inrInl_10 N (s.1.right ∘ f) (matrixCarrier N ξ) := det_mul_column _ _
    change _ ≤ ‖n * W s.1 (matrixCarrier N ξ) f ^ 4‖
    rw [e, norm_mul, norm_pow, norm_mul, norm_prod, Complex.norm_natCast,
      Finset.prod_eq_one fun i _ => norm_eq_one_of_pow_eq_one (s.1.powEqOne _) (by positivity), one_mul]
    exact le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (hn ▸ Nat.pos_of_ne_zero (pow_ne_zero _ hM)))
  · obtain ⟨ξ, rfl⟩ := matrixCarrierEqP hM hP.1
    refine ⟨ξ, hP, ?_, ?_, ?_⟩ <;> simp only [X, W, o₂] <;> rfl

end ExplicitAbelianVarieties
