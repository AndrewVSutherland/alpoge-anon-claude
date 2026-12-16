import P.EffectiveAbelianVarieties.QExpansionSystems.DomainGtForm2
import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.AddIdentity
import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.IsRightDetFromBlocksZero
import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.Factorial
import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.QEqZero
import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.CardGtUniv
import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.MvPolynomialValuation

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex Arithmetic.AbelianHeights QExpansionSystems

variable {g M : ℕ}

private theorem ofInjectivePolynomial (hM : M ≠ 0) : Finite (PhaseSurjectiveRelBoundPhaseData g M) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  refine Finite.of_injective (β := (toLexInProof (Fin g) M → toLexInProof (Fin g) M) × (toLexInProof (Fin g) M → toLexInProof (Fin g) M) ×
    (IsRightCarrier_2 g M → Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ))) (fun s => (s.left, s.right,
      fun b => ⟨s.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.powEqOne b)⟩)) fun s t e => ?_
  exact PhaseSurjectiveRelBoundPhaseData.ext (congrArg (·.1) e) (congrArg (·.2.1) e)
    (funext fun b => congrArg Subtype.val (congrFun (congrArg (·.2.2) e) b))

private theorem normIdentity_19 (hM : M ≠ 0) (s : PhaseSurjectiveRelBoundPhaseData g M) (P : MatrixCarrier g) (r : IsRightCarrier_2 g M)
    (t : IsRightCarrier g) : ‖s.mvPolynomialIffEval P r t‖ = ‖inlIsRight M P (r.map s.left s.right) t‖ := by
  rw [PhaseSurjectiveRelBoundPhaseData.mvPolynomialIffEval, Pi.smul_apply, norm_smul, norm_eq_one_of_pow_eq_one (s.powEqOne r) (by positivity),
    one_mul]

private theorem normEqIntermediateField (hM : M ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω) (b : toLexInProof (Fin g) M) :
    ‖expInProof M Ω b‖ = ‖intermediateFieldInProof Ω (mvPolynomialEqAeval b)‖ := by
  rw [mulIdentity_20 h.1, norm_mul, norm_eq_one_of_pow_eq_one (powEqOne_2 b) (by positivity),
    one_mul]

private theorem inlEqIntermediateField (hM : M ≠ 0) (s : PhaseSurjectiveRelBoundPhaseData g M) {P : MatrixCarrier g} (h : subringMvPolynomial P.1)
    (a : toLexInProof (Fin g) M) : ‖s.mvPolynomialIffEval P (.inl a) (.inl (.inl false))‖ = ‖intermediateFieldInProof P.1 (mvPolynomialEqAeval (s.left a))‖ :=
  (normIdentity_19 hM s P (.inl a) (.inl (.inl false))).trans (normEqIntermediateField hM h (s.left a))

private theorem hasDerivAtDeriv {F : ℂ → ℂ} {η c x : ℂ} {n : ℕ} (hn : n ≠ 0) (hη : η ^ n = 1)
    (h : HasDerivAt (fun t => η * F t) (c * (η * x)) 0) : HasDerivAt F (c * x) 0 := by
  have h0 : η ≠ 0 := fun e => by simp [e, hn] at hη
  simpa only [mul_left_comm c, inv_mul_cancel_left₀ h0] using h.const_mul η⁻¹

theorem detGt_5 (hL : factorialInProof g ≤ M) (h₄ : 4 ∣ M) {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → IsRightCarrier_2 g M) (u : ι → IsRightCarrier g) {k m : ℕ} (hk : k ≠ 0) (hm : m ≠ 0)
    (hf : (Finset.univ.filter fun i => (f i).isRight).card = m)
    (law : ∀ (s : PhaseSurjectiveRelBoundPhaseData g M) c d P Q, s.IsRightCondition c d P Q →
      (of fun i j => inlIsRight M P (f i) (u j)).det ^ 4 =
        c ^ (4 * k) * d ^ (4 * m) * (of fun i j => s.mvPolynomialIffEval Q (f i) (u j)).det ^ 4) :
    MatrixCarrierSiegelCondition M k m fun P => (of fun i j => inlIsRight M P (f i) (u j)).det := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold factorialInProof; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans h₄)
  have := ofInjectivePolynomial (g := g) hM
  have := Fintype.ofFinite {s : PhaseSurjectiveRelBoundPhaseData g M // s.NullConditionCondition}
  rcases Set.eq_empty_or_nonempty {P : MatrixCarrier g | SiegelImpl P.1} with e | ⟨P₀, h₀⟩
  · exact ⟨1, Polynomial.monic_one, fun P hP => absurd hP (Set.eq_empty_iff_forall_notMem.1 e P.1)⟩
  obtain ⟨χ, hχ, ne⟩ := intermediateFieldNeZero addCommInProof neIffEvenTwo hM h₄ h₀
  obtain ⟨o, o₁, o₂⟩ := PhaseSurjectiveRelBoundPhaseData.nullEqPow (g := g) (M := M)
  obtain ⟨R, intermediateFieldFrame, hR⟩ := existsFactorial_2 g
  have hC := normLePow_6 g hM (mul_ne_zero two_ne_zero intermediateFieldFrame)
  generalize ((3 ^ ((g + 4) * (2 * R)) * 4 ^ g : ℕ) : ℝ) = C at hC
  obtain ⟨n, hn⟩ : ∃ n, n = M ^ (8 * Fintype.card ι) := ⟨_, rfl⟩
  have both : ∀ {s t : PhaseSurjectiveRelBoundPhaseData g M} {P Q Z}, s.NullCondition P Q → t.NullCondition P Z → ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧
      (fun a => s.mvPolynomialIffEval Q (.inl a) (.inl (.inl false))) = c • (fun a => t.mvPolynomialIffEval Z (.inl a) (.inl (.inl false))) ∧
      (fun b => s.mvPolynomialIffEval Q (.inr b) (.inl (.inl true))) = d • (fun b => t.mvPolynomialIffEval Z (.inr b) (.inl (.inl true))) ∧
      n * (of fun i j => s.mvPolynomialIffEval Q (f i) (u j)).det ^ 4 =
        c ^ (4 * k) * d ^ (4 * m) * (n * (of fun i j => t.mvPolynomialIffEval Z (f i) (u j)).det ^ 4) := by
    rintro s t P Q Z ⟨c, d, hc, hd, h₁⟩ ⟨c', d', hc', hd', h₃⟩
    refine ⟨c' / c, d' / d, div_ne_zero hc' hc, div_ne_zero hd' hd, funext fun a => ?_, funext fun b => ?_, ?_⟩
    · have e : c * _ = c' * _ := (h₁.valueImpl (.inl a) false).symm.trans (h₃.valueImpl (.inl a) false)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hc]
    · have e : d * _ = d' * _ := (h₁.valueImpl (.inr b) true).symm.trans (h₃.valueImpl (.inr b) true)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hd]
    · rw [mul_left_comm, div_pow, div_pow, div_mul_div_comm, div_mul_eq_mul_div, ← law _ _ _ _ _ h₃, law _ _ _ _ _ h₁,
        mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hd))]
  let X : DomainReducedBaseDomainData_2 (Sym2 (Fin g) ⊕ Fin g) (toLexInProof (Fin g) M) (toLexInProof (Fin g) M) (toLexInProof (Fin g) 2)
      {s : PhaseSurjectiveRelBoundPhaseData g M // s.NullConditionCondition} (4 * k) (4 * m) :=
    { domain := {ξ | subringMvPolynomial (matrixCarrier M ξ).1}
      reduced := {ξ | MatrixCarrierReducedPhaseData M (matrixCarrier M ξ)}
      base := fun s ξ a => s.1.mvPolynomialIffEval (matrixCarrier M ξ) (.inl a) (.inl (.inl false))
      fibre := fun s ξ b => s.1.mvPolynomialIffEval (matrixCarrier M ξ) (.inr b) (.inl (.inl true))
      form := fun s ξ => n * (of fun i j => s.1.mvPolynomialIffEval (matrixCarrier M ξ) (f i) (u j)).det ^ 4
      denominator := finsuppEquivFunOnFinite_2 g M
      differentiableOnIdentity_2 := χ
      isOpen := isOpenMatrixCarrier
      isPreconnected := isPreconnectedMatrixCarrier
      hReducedSubsetDomain := fun ξ hξ => (MatrixCarrierReducedPhaseData.reduced hξ).pNeEval
      lamMemIcc := fun ξ hξ t ht => matrixCarrierGtAdd hξ ht
      hDomainGtBase := fun s a => ⟨_, by simpa using s.1.mulGtIsRight hM (.inl a) false⟩
      hDomainGtExp := fun s b => ⟨_, by simpa using s.1.mulGtIsRight hM (.inr b) true⟩
      cardGt_4 := fun s => ⟨_, hf ▸ hn ▸ s.1.cardGtUniv hM f u⟩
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
      upper := by
        refine ⟨M ^ 2 * (4 * g + 8) * R, max C (n * ((Fintype.card ι).factorial • C ^ Fintype.card ι) ^ 4),
          {ξ | MatrixCarrierPhaseData M (2 * R) (matrixCarrier M ξ)}, fun ξ hξ => (hR M hM _ hξ).adjoinIdentity_2 intermediateFieldFrame,
          fun ξ hξ => MatrixCarrierPhaseData.mvPolynomialPolynomial_3 (mul_ne_zero two_ne_zero intermediateFieldFrame) hξ,
          fun ξ hξ B hB t ht => (hR M hM _ hξ).shift intermediateFieldFrame hB ht, fun s ξ hξ => ?_⟩
        have k : ∀ r t, ‖s.1.mvPolynomialIffEval (matrixCarrier M ξ) r t‖ ≤ C := fun r t =>
          (normIdentity_19 hM _ _ r t).trans_le (hC _ (MatrixCarrierPhaseData.mvPolynomialPolynomial_3 (mul_ne_zero two_ne_zero intermediateFieldFrame) hξ) hξ _ _)
        refine ⟨fun a => le_max_of_le_left (k _ _), fun b => le_max_of_le_left (k _ _), le_max_of_le_right ?_⟩
        rw [norm_mul, norm_pow, Complex.norm_natCast]
        gcongr
        exact det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => k _ _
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
  refine PolynomialMvPolynomialCondition_11.mvPolynomialToRingHom (n := n) (hn ▸ pow_ne_zero _ hM) four_ne_zero
    ((X.domainGtForm_2 (by omega) (by omega) ⟨o, o₁⟩).transfer MvPolynomial.X fun ⟨P, c, d⟩ hP => ?_)
  obtain ⟨ξ, rfl⟩ := matrixCarrierEqP (P := P) hM hP.1
  refine ⟨(ξ, c, d), hP, ?_, fun r => ?_⟩
  · simp only [X, o₂]
    ring
  · rw [MvPolynomial.aeval_X]
    cases r <;> simp only [X, o₂] <;> rfl

end ExplicitAbelianVarieties
