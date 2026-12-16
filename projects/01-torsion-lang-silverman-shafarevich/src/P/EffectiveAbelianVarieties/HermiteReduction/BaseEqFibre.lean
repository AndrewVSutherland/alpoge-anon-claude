import P.EffectiveAbelianVarieties.HermiteReduction.MatrixLeNorm
import P.EffectiveAbelianVarieties.HermiteReduction.NullEqForm

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex Arithmetic.AbelianHeights QExpansionSystems

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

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

private theorem phaseEqOne_2 (hM : M ≠ 0) (s : PhaseSurjectiveSurjectivePhaseData g M) (b c : toLexInProof (Fin g) M) :
    ‖s.phase b‖ = 1 ∧ ‖phaseInProof_2 c‖ = 1 :=
  ⟨norm_eq_one_of_pow_eq_one (s.powEqOne b) (by positivity), norm_eq_one_of_pow_eq_one (powEqOne_2 c) (by positivity)⟩

private theorem nullEqIntermediateField (hM : M ≠ 0) (s : PhaseSurjectiveSurjectivePhaseData g M) (h : subringMvPolynomial Ω) (b : toLexInProof (Fin g) M) :
    ‖s.null Ω b‖ = ‖intermediateFieldInProof Ω (mvPolynomialEqAeval (s.map b))‖ := by
  rw [PhaseSurjectiveSurjectivePhaseData.null, mulIdentity_20 h.1, norm_mul, norm_mul, (phaseEqOne_2 hM s b b).1,
    (phaseEqOne_2 hM s b _).2, one_mul, one_mul]

private theorem injectiveEqSum (hM : M ≠ 0) (s : PhaseSurjectiveSurjectivePhaseData g M) (h : subringMvPolynomial Ω) (f : Frame g M) :
    ‖s.natDegreeIdentity Ω f‖ = ‖mvPolynomialDet Ω fun i => mvPolynomialEqAeval (s.map (f i))‖ ^ 4 := by
  rw [PhaseSurjectiveSurjectivePhaseData.natDegreeIdentity, exponentIdentity h, norm_pow, norm_mul, norm_mul, norm_prod, norm_prod,
    Finset.prod_eq_one fun i _ => (phaseEqOne_2 hM s (f i) (f i)).1,
    Finset.prod_eq_one fun i _ => (phaseEqOne_2 hM s (f i) _).2, one_mul, one_mul]
  rfl

private theorem cNeNull {s t : PhaseSurjectiveSurjectivePhaseData g M} {W Z : Matrix (Fin g) (Fin g) ℂ} (hs : s.NullCondition Ω W)
    (ht : t.NullCondition Ω Z) (n : ℂ) : ∃ c : ℂ, c ≠ 0 ∧ s.null W = c • t.null Z ∧
      n • s.natDegreeIdentity W = c ^ (4 * arithmeticAbelianHeights_2 g) • n • t.natDegreeIdentity Z := by
  obtain ⟨c, hc, h₁, h₂⟩ := hs
  obtain ⟨d, hd, k₁, k₂⟩ := ht
  refine ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, ?_, ?_⟩
  · rw [mul_smul, ← k₁, h₁, inv_smul_smul₀ hc]
  · rw [smul_comm, mul_pow, mul_smul, ← k₂, h₂, inv_pow, inv_smul_smul₀ (pow_ne_zero _ hc)]

private theorem matrixGtMvPolynomial_3 (b : toLexInProof (Fin g) M) (t : Option (arithmeticAbelianHeights g)) :
    DegreeMvPowerSeriesCondition {ξ | subringMvPolynomial (matrixInProof_94 M ξ)} (M ^ 2 + 2 + 2 * g) fun ξ =>
      M ^ 2 * mvPolynomialInProof_140 (matrixInProof_94 M ξ) (mvPolynomialEqAeval b) t := by
  have key := addGtTerm (A := M ^ 2 + 2) b (p := fun v => t.elim (M ^ 2) fun q => v q.1.1 * v q.1.2)
    (w := fun l => M ^ 2 * t.elim 1 fun q => mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l q.1.1 * mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l q.1.2) (fun v n h => ?_)
    (fun v l h => ?_) fun Ω h => ?_
  · exact key.congr fun ξ _ => by simp only [elimIdentity_11, mul_assoc, tsum_mul_left]
  · cases t with
    | none =>
      rw [Option.elim_none, Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.le_add_right _ 2).trans (Nat.lt_pow_self (by omega)).le
    | some q =>
      rw [Option.elim_some, Int.natAbs_mul]
      refine (Nat.mul_le_mul (h _) (h _)).trans (le_trans ?_ (Nat.pow_le_pow_right (by omega) (Nat.le_add_left 2 _)))
      nlinarith
  · cases t with
    | none => simp
    | some q =>
      simp only [Option.elim_some, Int.cast_mul, ← h]
      ring
  · simp only [mul_assoc]
    refine Summable.mul_left _ ?_
    cases t with
    | none => simpa using (summableGtProd h.2 (mvPolynomialEqAeval b) []).of_norm
    | some q => simpa using (summableGtProd h.2 (mvPolynomialEqAeval b) [q.1.1, q.1.2]).of_norm

private theorem isOfFinOrderInProof (hM : M ≠ 0) (b : toLexInProof (Fin g) M) : IsOfFinOrder (phaseInProof_2 b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, powEqOne_2 b⟩

private theorem isOfFinOrderPhase_2 (hM : M ≠ 0) (s : PhaseSurjectiveSurjectivePhaseData g M) (b : toLexInProof (Fin g) M) :
    IsOfFinOrder (s.phase b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.powEqOne b⟩

private theorem cardEqMatrix_2 (g : ℕ) : Fintype.card (Option (arithmeticAbelianHeights g)) = matrixInProof_226 g := by
  rw [Fintype.card_option, cardEqAdd_2, matrixInProof_226]

private theorem cardLePow_3 (g : ℕ) : Fintype.card (Sym2 (Fin g)) ≤ (g + 1) ^ 2 := by
  rw [Sym2.card, Fintype.card_fin]
  exact Nat.choose_le_pow _ _

private theorem nullGt (hM : M ≠ 0) (s : PhaseSurjectiveSurjectivePhaseData g M) (b : toLexInProof (Fin g) M) :
    DegreeMvPowerSeriesCondition {ξ | subringMvPolynomial (matrixInProof_94 M ξ)} (infinitePlaceInProof_3 g M) fun ξ => s.null (matrixInProof_94 M ξ) b := by
  refine ((((keyElim g M (s.map b) none).mulGt_2 (isOfFinOrderInProof hM (s.map b))).mulGt_2
    (isOfFinOrderPhase_2 hM s b)).congr fun ξ hξ => ?_).mono (le_trans ?_
      (show (matrixInProof_226 g + 1) * (M ^ 2 + 2 + 2 * g + (g + 1) ^ 2) ≤ _ by unfold infinitePlaceInProof_3; omega))
  · rw [PhaseSurjectiveSurjectivePhaseData.null, mulIdentity_20 hξ.1, intermediateFieldIdentity_3 hξ.1, Option.elim_none, one_mul]
  · exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

private theorem cardGt_4 (hM : M ≠ 0) (s : PhaseSurjectiveSurjectivePhaseData g M) (f : Frame g M) :
    DegreeMvPowerSeriesCondition {ξ | subringMvPolynomial (matrixInProof_94 M ξ)} (infinitePlaceInProof_3 g M) fun ξ =>
      (M ^ (8 * matrixInProof_226 g) : ℕ) * s.natDegreeIdentity (matrixInProof_94 M ξ) f := by
  have hdetImpl := DegreeMvPowerSeriesCondition.det (F := fun ξ => of fun i j => M ^ 2 * mvPolynomialInProof_140 (matrixInProof_94 M ξ) (mvPolynomialEqAeval (s.map (f i))) j)
    fun i j => matrixGtMvPolynomial_3 (s.map (f i)) j
  have h1 : IsOfFinOrder (∏ i, s.phase (f i)) :=
    Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one fun i _ => isOfFinOrderPhase_2 hM s _
  have h2 : IsOfFinOrder (∏ i, phaseInProof_2 (s.map (f i))) :=
    Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one fun i _ => isOfFinOrderInProof hM _
  refine ((((hdetImpl.mulGt_2 h2).mulGt_2 h1).pow 4).congr fun ξ hξ => ?_).mono (le_trans ?_
    (show 4 * ((matrixInProof_226 g + 1) * (M ^ 2 + 2 + 2 * g + (g + 1) ^ 2) + (matrixInProof_226 g).factorial) ≤ _ by
      unfold infinitePlaceInProof_3; omega))
  · have e : (of fun i j => (M : ℂ) ^ 2 * mvPolynomialInProof_140 (matrixInProof_94 M ξ) (mvPolynomialEqAeval (s.map (f i))) j) =
        (M : ℂ) ^ 2 • of fun i j => mvPolynomialInProof_140 (matrixInProof_94 M ξ) (mvPolynomialEqAeval (s.map (f i))) j := rfl
    rw [e, det_smul, PhaseSurjectiveSurjectivePhaseData.natDegreeIdentity, exponentIdentity hξ, mvPolynomialDet, cardEqMatrix_2]
    simp only [Function.comp]
    push_cast
    ring
  · rw [cardEqMatrix_2]
    nlinarith [cardLePow_3 g, Nat.mul_le_mul_left (matrixInProof_226 g) (cardLePow_3 g), Nat.zero_le (M ^ 2)]

private theorem nullLeInfinitePlace (hM : M ≠ 0) (s : PhaseSurjectiveSurjectivePhaseData g M) {ξ : Sym2 (Fin g) → ℂ}
    (h : PhaseCondition_2 (1 / (4 * (g + 1).factorial : ℕ)) (matrixInProof_94 M ξ)) :
    (∀ b, ‖s.null (matrixInProof_94 M ξ) b‖ ≤ infinitePlaceInProof_3 g M) ∧
      ∀ f, ‖(((M ^ (8 * matrixInProof_226 g) : ℕ) : ℂ) • s.natDegreeIdentity (matrixInProof_94 M ξ)) f‖ ≤ infinitePlaceInProof_3 g M := by
  have intermediateFieldFrame : 4 * (g + 1).factorial ≠ 0 := by positivity
  have k := h.mvPolynomialPolynomial_3 (by positivity)
  generalize matrixInProof_94 M ξ = Ω at h k ⊢
  have valuationLePow : ∀ a t, ‖mvPolynomialInProof_140 Ω a t‖ ≤ (12 ^ (4 * (g + 1).factorial * g) : ℕ) := fun a t =>
    (normLePow_4 intermediateFieldFrame h a t).trans_eq (by rw [Nat.cast_pow, Nat.cast_ofNat])
  have le : M ^ (8 * matrixInProof_226 g) * ((matrixInProof_226 g).factorial *
      (12 ^ (4 * (g + 1).factorial * g)) ^ matrixInProof_226 g) ^ 4 ≤ infinitePlaceInProof_3 g M := by
    unfold infinitePlaceInProof_3
    omega
  have tendstoGtAtTop : matrixInProof_226 g ≠ 0 := Nat.succ_ne_zero _
  generalize 12 ^ (4 * (g + 1).factorial * g) = C at valuationLePow le
  generalize infinitePlaceInProof_3 g M = A at le ⊢
  refine ⟨fun b => ?_, fun f => le_trans ?_ (Nat.cast_le.2 le)⟩
  · rw [nullEqIntermediateField hM _ k, ← elimIdentityEq k.1]
    exact (valuationLePow _ _).trans (Nat.cast_le.2 (le_trans ((((Nat.le_self_pow tendstoGtAtTop C).trans
      (Nat.le_mul_of_pos_left _ (matrixInProof_226 g).factorial_pos)).trans (Nat.le_self_pow four_ne_zero _)).trans
        (Nat.le_mul_of_pos_left _ (pow_pos hM.bot_lt _))) le))
  · rw [Pi.smul_apply, norm_smul, injectiveEqSum hM _ k, Complex.norm_natCast]
    have d : ‖mvPolynomialDet Ω fun i => mvPolynomialEqAeval (s.map (f i))‖ ≤ ((matrixInProof_226 g).factorial * C ^ matrixInProof_226 g : ℕ) :=
      (det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => valuationLePow _ _).trans_eq (by
        rw [cardEqMatrix_2, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow])
    rw [Nat.cast_mul, Nat.cast_pow _ 4]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) d 4) (Nat.cast_nonneg _)

theorem baseEqFibre_2 (hL : factorialMatrix_2 g ≤ M) (h₂ : Even M) : ∃ (S : Type) (_ : Fintype S)
    (X : DomainReducedBaseDomainData (Sym2 (Fin g)) (toLexInProof (Fin g) M) Unit (Frame g M) S (4 * arithmeticAbelianHeights_2 g) 0),
      X.SizedImpl (infinitePlaceInProof_3 g M) ∧ (∀ χ, PhaseCondition χ → X.ReducedBaseCondition χ (Real.pi / (32 * (g + 1).factorial))) ∧
      X.toAffinePoint_2 (16 * Real.pi * matrixInProof_226 g * g ^ 2 / M ^ 2) ∧ ∃ (s : S) (n : ℂ), ∀ Ω, subringMvPolynomial Ω → ∃ ξ ∈ X.domain,
        X.base s ξ = expInProof M Ω ∧ X.fibre s ξ = 1 ∧ X.form s ξ = fun f => n * genFinsuppMembership M Ω f ^ 4 := by
  have low := fun Ω => matrixLeNorm_3 hL (Ω := Ω)
  replace hL : factorialInProof g ≤ M := le_trans (Nat.le_add_right _ _) hL
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold factorialInProof; positivity) hL).ne'
  obtain ⟨fin, card⟩ := cardLePow_14 (g := g) hM PhaseSurjectiveSurjectivePhaseData.NullConditionCondition
  let := Fintype.ofFinite {s : PhaseSurjectiveSurjectivePhaseData g M // s.NullConditionCondition}
  have intermediateFieldFrame : 4 * (g + 1).factorial ≠ 0 := by positivity
  have im : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, MatrixIsSymmHermiteHermiteData Ω → PhaseCondition_2 (2 / (4 * (g + 1).factorial : ℕ)) Ω :=
    (factorialMatrix g).phaseInProof_3
  have two : (g + 1) ^ 2 ≤ infinitePlaceInProof_3 g M :=
    le_trans (le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
      (show (matrixInProof_226 g + 1) * (M ^ 2 + 2 + 2 * g + (g + 1) ^ 2) ≤ _ by unfold infinitePlaceInProof_3; omega)
  have one : (1 : ℝ) ≤ infinitePlaceInProof_3 g M := Nat.one_le_cast.2 (le_trans (Nat.one_le_pow _ _ g.succ_pos) two)
  have unit : ∀ B, DegreeMvPowerSeriesCondition {ξ | subringMvPolynomial (matrixInProof_94 M ξ)} B fun ξ => expInProof_13 (0 : Sym2 (Fin g) →₀ ℕ) ξ * 1 := fun B =>
    ((DegreeMvPowerSeriesCondition.const IsOfFinOrder.one).congr fun ξ _ => by simp [expInProof_13]).mono B.zero_le
  let X : DomainReducedBaseDomainData (Sym2 (Fin g)) (toLexInProof (Fin g) M) Unit (Frame g M) {s : PhaseSurjectiveSurjectivePhaseData g M // s.NullConditionCondition}
      (4 * arithmeticAbelianHeights_2 g) 0 :=
    { domain := {ξ | subringMvPolynomial (matrixInProof_94 M ξ)}
      reduced := {ξ | MatrixIsSymmHermiteHermiteData (matrixInProof_94 M ξ)}
      base := fun s ξ => s.1.null (matrixInProof_94 M ξ)
      fibre := fun _ _ => 1
      form := fun s ξ => ((M ^ (8 * matrixInProof_226 g) : ℕ) : ℂ) • s.1.natDegreeIdentity (matrixInProof_94 M ξ)
      denominator := 0
      size := fun ξ => hermiteInProof (matrixInProof_94 M ξ)
      isOpen := isOpenMatrix
      isPreconnected := isPreconnectedMatrix
      hReducedSubsetDomain := fun ξ hξ => MatrixIsSymmHermiteHermiteData.pNeEval hξ
      lamMemIcc := fun ξ hξ t ht => matrixGtAdd hξ ht
      hDomainGtBase := fun s b => ⟨_, nullGt hM s.1 b⟩
      hDomainGtExp := fun _ _ => ⟨0, unit 0⟩
      cardGt_4 := fun s f => ⟨_, (cardGt_4 hM s.1 f).congr fun _ _ => (one_mul _).symm⟩
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := s'.2.1 Ω h₁
        obtain ⟨finiteIndexInProof, rfl⟩ := matrixIdentity_89 hM k₁.1
        obtain ⟨c, hc, e₁, e₂⟩ := cNeNull h₃ k₃ (M ^ (8 * matrixInProof_226 g) : ℕ)
        exact ⟨finiteIndexInProof, k₁, c, 1, hc, one_ne_zero, e₁, (one_smul _ _).symm, by rw [e₂, pow_zero, mul_one]⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := sNeFractionalIdeal h₁
        obtain ⟨t, k₃, k₄⟩ := existsNullCondition_2 hM h₂ h₁ k₂
        obtain ⟨finiteIndexInProof, rfl⟩ := matrixIdentity_89 hM k₁.symm
        obtain ⟨c, hc, e₁, e₂⟩ := cNeNull h₃ k₄ (M ^ (8 * matrixInProof_226 g) : ℕ)
        exact ⟨⟨t, k₃⟩, finiteIndexInProof, k₁, c, 1, hc, one_ne_zero, e₁, (one_smul _ _).symm, by rw [e₂, pow_zero, mul_one]⟩
      upper := ⟨M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial), infinitePlaceInProof_3 g M,
        {ξ | PhaseCondition_2 (1 / (4 * (g + 1).factorial : ℕ)) (matrixInProof_94 M ξ)},
        fun ξ hξ x => le_trans (mul_le_mul_of_nonneg_right (by gcongr; norm_num)
          (Finset.sum_nonneg fun i _ => mul_self_nonneg _)) (im _ hξ x),
        fun ξ hξ => PhaseCondition_2.mvPolynomialPolynomial_3 (by positivity) hξ, fun ξ hξ B hB t ht => (im _ hξ).shift intermediateFieldFrame hB ht,
        fun s ξ hξ => ⟨(nullLeInfinitePlace hM s.1 hξ).1, fun _ => norm_one.trans_le one,
          (nullLeInfinitePlace hM s.1 hξ).2⟩⟩
      lower := fun s ξ hξ => by
        obtain ⟨b, hb⟩ := MatrixIsSymmHermiteHermiteData.normBoundInProof_2 hξ hL
        obtain ⟨a, rfl⟩ := s.1.surjective b
        exact ⟨⟨a, hb.trans_eq (nullEqIntermediateField hM _ (MatrixIsSymmHermiteHermiteData.pNeEval hξ) a).symm⟩, (), by norm_num⟩
      compact := fun t => ⟨_, matrixMembership_5 hM (isCompactBound g t), fun ξ hξ => hξ.1.pNeEval,
        fun ξ hξ k => ⟨hξ, k⟩⟩
      reducedInProof := fun s ξ hξ u _ v hd _ => by
        refine valueEqZero_80 hM (MatrixIsSymmHermiteHermiteData.vEqZero_2 hξ hL (matrixIsSymm_2 v) (c := u) fun b => ?_)
        obtain ⟨a, rfl⟩ := s.1.surjective b
        have p := phaseEqOne_2 hM s.1 a (s.1.map a)
        have p0 : s.1.phase a * phaseInProof_2 (s.1.map a) ≠ 0 := by
          rw [← norm_ne_zero_iff, norm_mul, p.1, p.2]
          norm_num
        have k := (hd a).const_mul (s.1.phase a * phaseInProof_2 (s.1.map a))⁻¹
        simp only [PhaseSurjectiveSurjectivePhaseData.null, mulIdentity_20 (matrixIsSymm_2 _), ← mul_assoc (s.1.phase a),
          mul_left_comm u, inv_mul_cancel_left₀ p0] at k
        simpa only [matrixIdentity_105] using k }
  have c₂ : Fintype.card (toLexInProof (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  have c₃ : M ^ (2 * g) ≤ M ^ (2 * g * matrixInProof_226 g) :=
    Nat.pow_le_pow_right hM.bot_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have sized : X.SizedImpl (infinitePlaceInProof_3 g M) :=
    { card := ⟨(cardLePow_3 g).trans two, by unfold infinitePlaceInProof_3; omega, Nat.one_le_cast.1 one, by
        rw [Fintype.card_fun, cardEqMatrix_2, show Fintype.card (CharZeroDerivationRankGermData g M) = _ from c₂, ← pow_mul, infinitePlaceInProof_3]
        omega, by rw [← Nat.card_eq_fintype_card, infinitePlaceInProof_3]; omega⟩
      degree := by simp [X]
      base := fun s a => nullGt hM s.1 a
      fibre := fun _ _ => unit _
      form := fun s f => (cardGt_4 hM s.1 f).congr fun _ _ => (one_mul _).symm
      upper := fun ξ hξ B hB t ht => by
        have k := (im _ hξ).shift intermediateFieldFrame (le_trans (by unfold infinitePlaceInProof_3; omega) hB) ht
        exact ⟨PhaseCondition_2.mvPolynomialPolynomial_3 (by positivity) k, fun s => ⟨(nullLeInfinitePlace hM s.1 k).1,
          fun _ => norm_one.trans_le one, (nullLeInfinitePlace hM s.1 k).2⟩⟩ }
  obtain ⟨s, s₁, s₂⟩ := PhaseSurjectiveSurjectivePhaseData.nullEqPow (g := g) (M := M)
  refine ⟨_, _, X, sized, fun χ hχ => ⟨12 ^ (2 * (g + 1).factorial * g), fun t ξ hξ => ?_⟩,
    ⟨(1 / 2 * (1 / M ^ 2) ^ matrixInProof_226 g) ^ 4, by positivity, fun t ξ hξ => ?_⟩,
    ⟨s, s₁⟩, (M ^ (8 * matrixInProof_226 g) : ℕ), fun Ω mvPowerSeriesPderiv => ?_⟩
  · obtain ⟨a, ha⟩ := t.1.relBound_6 χ hχ (nNeValuation 4 (1, 0)) ⟨_, sub_zero _⟩
    exact ⟨a, (nullEqIntermediateField hM _ (MatrixIsSymmHermiteHermiteData.pNeEval hξ) _).trans_le (MatrixIsSymmHermiteHermiteData.intermediateFieldLeFactorial hξ ha)⟩
  · obtain ⟨f, hf⟩ := low _ hξ
    obtain ⟨f, rfl⟩ := t.1.surjective.comp_left f
    refine ⟨f, ?_⟩
    change _ * Real.exp (-(_ * hermiteInProof (matrixInProof_94 M ξ))) ≤ ‖((M ^ (8 * matrixInProof_226 g) : ℕ) : ℂ) • t.1.natDegreeIdentity (matrixInProof_94 M ξ) f‖
    rw [norm_smul, injectiveEqSum hM _ (MatrixIsSymmHermiteHermiteData.pNeEval hξ), Complex.norm_natCast]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (pow_pos hM.bot_lt _)))
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) hf 4)
    rw [mul_pow _ (Real.exp _), ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  · obtain ⟨ξ, rfl⟩ := matrixIdentity_89 hM mvPowerSeriesPderiv.1
    exact ⟨ξ, mvPowerSeriesPderiv, (s₂ _).1, rfl, congrArg (((M ^ (8 * matrixInProof_226 g) : ℕ) : ℂ) • ·) (s₂ _).2⟩

end ExplicitAbelianVarieties
