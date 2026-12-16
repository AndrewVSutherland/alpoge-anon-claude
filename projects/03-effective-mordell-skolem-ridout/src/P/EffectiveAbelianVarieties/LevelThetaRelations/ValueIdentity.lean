import P.EffectiveAbelianVarieties.HermiteReduction.IsCompactDomainCondition
import P.EffectiveAbelianVarieties.HermiteReduction.NullEqForm

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Arithmetic.AbelianHeights MvPolynomial QExpansionSystems

variable {g M : ℕ}

private theorem cardLePow_14 (hM : M ≠ 0) (p : PhaseSurjectiveSurjectivePhaseData g M → Prop) :
    Finite {s // p s} ∧ Nat.card {s // p s} ≤ (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  let f : {s // p s} → toLexInProof (Fin g) M → toLexInProof (Fin g) M × Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ) :=
    fun s b => (s.1.map b, ⟨s.1.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.1.powEqOne b)⟩)
  have inj : Function.Injective f := fun s t e => Subtype.ext <| PhaseSurjectiveSurjectivePhaseData.ext
    (funext fun b => congrArg Prod.fst (congrFun e b)) (funext fun b => congrArg (·.2.1) (congrFun e b))
  refine ⟨.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  have e : Nat.card (toLexInProof (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  rw [Nat.card_fun, Nat.card_prod, e, Nat.card_eq_finsetCard]
  gcongr
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

private theorem phaseEqOne_2 (hM : M ≠ 0) (s : PhaseSurjectiveSurjectivePhaseData g M) (b : toLexInProof (Fin g) M) :
    ‖s.phase b * phaseInProof_2 (s.map b)‖ = 1 := by
  rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one (s.powEqOne b) (by positivity),
    Complex.norm_eq_one_of_pow_eq_one (powEqOne_2 _) (by positivity), one_mul]

private theorem nullEqIntermediateField (hM : M ≠ 0) (s : PhaseSurjectiveSurjectivePhaseData g M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω)
    (b : toLexInProof (Fin g) M) : ‖s.null Ω b‖ = ‖intermediateFieldInProof Ω (mvPolynomialEqAeval (s.map b))‖ := by
  rw [PhaseSurjectiveSurjectivePhaseData.null, mulIdentity_20 h.1, ← mul_assoc, norm_mul, phaseEqOne_2 hM, one_mul]

private theorem nullBound_5 (hM : M ≠ 0) (hL : factorialInProof g ≤ M) (s : PhaseSurjectiveSurjectivePhaseData g M)
    {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixIsSymmHermiteHermiteData Ω) : 1 / 2 ≤ ‖s.null Ω‖ := by
  obtain ⟨b, hb⟩ := h.normBoundInProof_2 hL
  obtain ⟨a, rfl⟩ := s.surjective b
  exact (hb.trans_eq (nullEqIntermediateField hM _ h.pNeEval a).symm).trans (norm_le_pi_norm _ a)

private theorem cNeNull {s t : PhaseSurjectiveSurjectivePhaseData g M} {Ω W Z : Matrix (Fin g) (Fin g) ℂ} (hs : s.NullCondition Ω W)
    (ht : t.NullCondition Ω Z) : ∃ c : ℂ, c ≠ 0 ∧ s.null W = c • t.null Z := by
  obtain ⟨c, hc, h₁, -⟩ := hs
  obtain ⟨d, hd, k₁, -⟩ := ht
  exact ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, by rw [mul_smul, ← k₁, h₁, inv_smul_smul₀ hc]⟩

theorem valueIdentity_16 (hL : factorialInProof g ≤ M) (h₄ : 4 ∣ M) : ∃ (S : Type) (_ : Fintype S)
    (X : System (Sym2 (Fin g)) (CharZeroDerivationRankGermData g M) S (factorialInProof_29 g M)) (o : S), X.domain = {ξ | subringMvPolynomial (matrixInProof_94 M ξ)} ∧
      X.domain.Nonempty ∧ X.coneImpl = siegel_2 g M ∧ X.ReducedHasDerivAtCondition id ∧ (∀ χ, PhaseCondition χ → X.IsCompactDomainCondition χ) ∧
      (∀ ξ, X.value o ξ = expInProof M (matrixInProof_94 M ξ)) ∧
      ∀ s i, ∃ (c : ℂ) (j : CharZeroDerivationRankGermData g M), ∀ ξ, X.value o ξ i = c * X.value s ξ j := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold factorialInProof; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄)
  obtain ⟨fin, card⟩ := cardLePow_14 (g := g) hM PhaseSurjectiveSurjectivePhaseData.NullConditionCondition
  let := Fintype.ofFinite {s : PhaseSurjectiveSurjectivePhaseData g M // s.NullConditionCondition}
  have intermediateFieldFrame : 4 * (g + 1).factorial ≠ 0 := by positivity
  let X : System (Sym2 (Fin g)) (CharZeroDerivationRankGermData g M) {s : PhaseSurjectiveSurjectivePhaseData g M // s.NullConditionCondition} (factorialInProof_29 g M) :=
    { domain := {ξ | subringMvPolynomial (matrixInProof_94 M ξ)}
      reduced := {ξ | MatrixIsSymmHermiteHermiteData (matrixInProof_94 M ξ)}
      value := fun s ξ => s.1.null (matrixInProof_94 M ξ)
      pos := by unfold factorialInProof_29; positivity
      cardLePow_3 := by
        refine (Fintype.card_le_of_surjective _ Sym2.mk_surjective).trans (le_add_left ?_)
        rw [Fintype.card_prod, Fintype.card_fin]
        nlinarith
      cardBound_10 := by
        rw [← Nat.card_eq_fintype_card, factorialInProof_29]
        omega
      isOpen := isOpenMatrix
      isPreconnected := isPreconnectedMatrix
      hReducedSubsetDomain := fun ξ hξ => MatrixIsSymmHermiteHermiteData.pNeEval hξ
      lamMemIcc := fun ξ hξ t ht => matrixGtAdd hξ ht
      domainGtNull := fun s b => by
        refine ((((keyElim g M (s.1.map b) none).mulGt_2 (isOfFinOrder_iff_pow_eq_one.2
          ⟨_, by positivity, powEqOne_2 (s.1.map b)⟩)).mulGt_2 (isOfFinOrder_iff_pow_eq_one.2
            ⟨_, by positivity, s.1.powEqOne b⟩)).congr fun ξ hξ => ?_).mono (le_add_left (by nlinarith))
        rw [PhaseSurjectiveSurjectivePhaseData.null, mulIdentity_20 hξ.1, intermediateFieldIdentity_3 hξ.1, Option.elim_none, one_mul]
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := s'.2.1 Ω h₁
        obtain ⟨finiteIndexInProof, rfl⟩ := matrixIdentity_89 hM k₁.1
        exact ⟨finiteIndexInProof, k₁, cNeNull h₃ k₃⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := sNeFractionalIdeal h₁
        obtain ⟨t, k₃, k₄⟩ := existsNullCondition_2 hM h₂ h₁ k₂
        obtain ⟨finiteIndexInProof, rfl⟩ := matrixIdentity_89 hM k₁.symm
        exact ⟨⟨t, k₃⟩, finiteIndexInProof, k₁, cNeNull h₃ k₄⟩
      lower := fun ξ hξ t ht => by
        have im := ((factorialMatrix g).phaseInProof_3 _ hξ).shift (by simpa using intermediateFieldFrame) (B := factorialInProof_29 g M)
          (by rw [factorialInProof_29]; omega) ht
        have k := PhaseCondition_2.mvPolynomialPolynomial_3 (by positivity) im
        refine ⟨k, fun s => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_⟩
        rw [nullEqIntermediateField hM _ k, ← elimIdentityEq k.1]
        have e : ((2 * 12 ^ (4 * (g + 1).factorial * g) : ℕ) : ℝ) ≤ factorialInProof_29 g M :=
          Nat.cast_le.2 (by rw [factorialInProof_29]; omega)
        push_cast at e
        refine (normLePow_4 intermediateFieldFrame im _ _).trans (le_trans ?_
          (mul_le_mul_of_nonneg_left (nullBound_5 hM hL s.1 hξ) (Nat.cast_nonneg _)))
        linarith }
  obtain ⟨o, o₁, o₂⟩ := PhaseSurjectiveSurjectivePhaseData.nullEqPow (g := g) (M := M)
  refine ⟨_, inferInstance, X, ⟨o, o₁⟩, rfl, ?_, Set.ext fun p => ⟨?_, ?_⟩, fun s ξ hξ u v hd => ?_,
    fun χ hχ s δ hδ => ?_, fun ξ => (o₂ _).1, fun s i => ?_⟩
  · have h : subringMvPolynomial (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := ⟨Matrix.isSymm_one.smul _, by
      convert Matrix.PosDef.one (n := Fin g) (R := ℝ) using 1
      ext i j
      by_cases e : i = j <;> simp [Matrix.one_apply, e]⟩
    obtain ⟨ξ, hξ⟩ := matrixIdentity_89 hM h.1
    exact ⟨ξ, show subringMvPolynomial (matrixInProof_94 M ξ) from hξ.symm ▸ h⟩
  · rintro ⟨s, ξ, hξ, c, hc, rfl⟩
    obtain ⟨Ω, h₁, d, hd, h₃, -⟩ := s.2.2 _ hξ
    exact ⟨Ω, h₁, c * d⁻¹, mul_ne_zero hc (inv_ne_zero hd), by rw [mul_smul, h₃, inv_smul_smul₀ hd]⟩
  · rintro ⟨Ω, h, c, hc, rfl⟩
    obtain ⟨ξ, rfl⟩ := matrixIdentity_89 hM h.1
    exact ⟨⟨o, o₁⟩, ξ, h, c, hc, congrArg (c • ·) (o₂ _).1.symm⟩
  · refine valueEqZero_80 hM (MatrixIsSymmHermiteHermiteData.vEqZero_2 hξ hL (matrixIsSymm_2 v) (c := u) fun b => ?_)
    obtain ⟨a, rfl⟩ := s.1.surjective b
    have p0 : s.1.phase a * phaseInProof_2 (s.1.map a) ≠ 0 := by
      rw [← norm_ne_zero_iff, phaseEqOne_2 hM]
      exact one_ne_zero
    have k := (hd a).const_mul (s.1.phase a * phaseInProof_2 (s.1.map a))⁻¹
    simp only [X, id, PhaseSurjectiveSurjectivePhaseData.null, mulIdentity_20 (matrixIsSymm_2 _), ← mul_assoc (s.1.phase a),
      mul_left_comm u, inv_mul_cancel_left₀ p0] at k
    simpa only [matrixIdentity_105] using k
  · obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 12 ^ (2 * (g + 1).factorial * g) := ⟨_, rfl⟩
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Real.pi / (32 * (g + 1).factorial) := ⟨_, rfl⟩
    have ρ₀ : 0 < ρ := by rw [hρ]; positivity
    refine ⟨_, matrixMembership_5 hM (isCompactBound g (C / (δ * (1 / 2)) / ρ)), fun ξ hξ => hξ.1.pNeEval,
      fun ξ hξ => norm_pos_iff.1 (one_half_pos.trans_le (nullBound_5 hM hL s.1 hξ.1)), fun ξ hξ h => ⟨hξ, ?_⟩⟩
    obtain ⟨a, ha⟩ := s.1.relBound_6 χ hχ (nNeValuation 4 (1, 0)) ⟨_, sub_zero _⟩
    have e := ((mul_le_mul_of_nonneg_left (nullBound_5 hM hL s.1 hξ) hδ.le).trans (h a)).trans
      ((nullEqIntermediateField hM _ (MatrixIsSymmHermiteHermiteData.pNeEval hξ) _).trans_le (MatrixIsSymmHermiteHermiteData.intermediateFieldLeFactorial hξ ha))
    rw [← hC, ← hρ, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _), ← le_div_iff₀ (by positivity)] at e
    rw [le_div_iff₀' ρ₀]
    linarith [Real.add_one_le_exp (ρ * hermiteInProof (matrixInProof_94 M ξ))]
  · obtain ⟨j, rfl⟩ := s.1.surjective i
    refine ⟨(s.1.phase j)⁻¹, j, fun ξ => (congrFun (o₂ _).1 _).trans (inv_mul_cancel_left₀ (fun e => ?_) _).symm⟩
    simpa [e] using phaseEqOne_2 hM s.1 j

end ExplicitAbelianVarieties
