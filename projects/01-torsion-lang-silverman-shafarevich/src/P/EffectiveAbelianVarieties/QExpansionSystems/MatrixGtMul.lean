import P.EffectiveAbelianVarieties.QExpansionSystems.DomainGtForm2
import P.EffectiveAbelianVarieties.QExpansionSystems.FactorialComputable

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex Arithmetic.AbelianHeights NumberField Module MvPolynomial

variable {g M k : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

open QExpansionSystems Filter Topology

private theorem relativeInequalityAtGtInl {ι : Type} [Finite ι] {L : ℕ} (hL : L ≠ 0) (h₂ : Even L) {p : ι → V (Fin g)}
    (hp : ∀ x, ArithmeticActionToGrpCondition L (p x) 0) : ∃ (S : Type) (_ : Fintype S) (δ : S → PhaseMapZeroEvenPhaseData (Fin g)), (∀ s, (δ s).NullConditionCondition) ∧
      ∀ γ : PhaseMapZeroEvenPhaseData (Fin g), γ.NullConditionCondition → ∃ s, ∀ Ω, subringMvPolynomial Ω → ∀ x, γ.phaseInProof Ω (p x) none = (δ s).phaseInProof Ω (p x) none := by
  let Φ (γ : PhaseMapZeroEvenPhaseData (Fin g)) (x : ι) (Ω : {Ω : Matrix (Fin g) (Fin g) ℂ // subringMvPolynomial Ω}) : ℂ := γ.phaseInProof Ω (p x) none
  have fin : (Φ '' {γ | γ.NullConditionCondition}).Finite := by
    refine (Set.Finite.pi' fun _ : ι => Set.finite_range
      fun (q : toLexInProof (Fin g) L × Polynomial.nthRootsFinset (4 * L) (1 : ℂ))
        (Ω : {Ω : Matrix (Fin g) (Fin g) ℂ // subringMvPolynomial Ω}) => q.2 * supportMemIdeal Ω.1 (mvPolynomialEqAeval q.1) none).subset ?_
    rintro _ ⟨γ, -, rfl⟩ x
    obtain ⟨b, η, hη, h⟩ := γ.phaseEqMul addCommInProof hL h₂ (hp x)
    exact ⟨(b, ⟨η, (Polynomial.mem_nthRootsFinset (by omega) 1).2 hη⟩), funext fun Ω => (h Ω Ω.2 none).symm⟩
  refine ⟨_, fin.fintype, fun s => s.2.choose, fun s => s.2.choose_spec.1, fun γ hγ => ⟨⟨Φ γ, γ, hγ, rfl⟩, ?_⟩⟩
  intro Ω mvPowerSeriesPderiv x
  exact (congrFun (congrFun (Exists.choose_spec (⟨γ, hγ, rfl⟩ : Φ γ ∈ Φ '' {γ | γ.NullConditionCondition})).2 x) ⟨Ω, mvPowerSeriesPderiv⟩).symm

private theorem PhaseMapZeroEvenPhaseData.NullCondition.cNeIntermediateField {γ : PhaseMapZeroEvenPhaseData (Fin g)} {W : Matrix (Fin g) (Fin g) ℂ} (h : γ.NullCondition Ω W)
    (hW : subringMvPolynomial W) : ∃ c : ℂ, c ≠ 0 ∧ ∀ a, intermediateFieldInProof Ω a = c * γ.phaseInProof W a none := by
  obtain ⟨c, hc, h, -⟩ := h
  exact ⟨c, hc, fun a => by rw [h, PhaseMapZeroEvenPhaseData.phaseInProof, (addCommInProof g W hW _).1, mul_assoc]⟩

private theorem cNePhase {γ δ : PhaseMapZeroEvenPhaseData (Fin g)} {W Z : Matrix (Fin g) (Fin g) ℂ} (h : γ.NullCondition Ω W)
    (hW : subringMvPolynomial W) (h' : δ.NullCondition Ω Z) (hZImpl : subringMvPolynomial Z) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ a, γ.phaseInProof W a none = c * δ.phaseInProof Z a none := by
  obtain ⟨c, hc, e⟩ := h.cNeIntermediateField hW
  obtain ⟨d, hd, e'⟩ := h'.cNeIntermediateField hZImpl
  exact ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, fun a => by rw [mul_assoc, ← e', e, inv_mul_cancel_left₀ hc]⟩

private theorem PhaseMapZeroEvenPhaseData.phaseEqIntermediateField (γ : PhaseMapZeroEvenPhaseData (Fin g)) (hM : M ≠ 0) (h₂ : Even M) (b : toLexInProof (Fin g) M) :
    ∃ (a : toLexInProof (Fin g) M) (η : ℂ), ‖η‖ = 1 ∧ ∀ Ω, subringMvPolynomial Ω → γ.phaseInProof Ω (mvPolynomialEqAeval a) none = η * intermediateFieldInProof Ω (mvPolynomialEqAeval b) := by
  obtain ⟨a, ha⟩ := γ.existsEquivApplySymmApply hM h₂ (actionInProof_5 hM dvd_rfl b)
  obtain ⟨η, hη, -, h⟩ := ha.mulIdentity_215 addCommInProof
  exact ⟨a, γ.phase (mvPolynomialEqAeval a) * η, by rw [norm_mul, γ.phaseEqOne, hη, one_mul], fun Ω mvPowerSeriesPderiv => by
    rw [PhaseMapZeroEvenPhaseData.phaseInProof, h Ω mvPowerSeriesPderiv, (addCommInProof g Ω mvPowerSeriesPderiv _).1, mul_assoc]⟩

private theorem PhaseMapZeroEvenPhaseData.phaseGt_2 (γ : PhaseMapZeroEvenPhaseData (Fin g)) {L : ℕ} (hL : L ≠ 0) (h₂ : Even L) {a : V (Fin g)}
    (ha : ArithmeticActionToGrpCondition L a 0) : ∃ B, DegreeMvPowerSeriesCondition {ξ | subringMvPolynomial (matrixInProof_94 L ξ)} B fun ξ => γ.phaseInProof (matrixInProof_94 L ξ) a none := by
  obtain ⟨b, η, hη, h⟩ := γ.phaseEqMul addCommInProof hL h₂ ha
  refine ⟨_, ((keyElim g L b none).mulGt_2 (isOfFinOrder_iff_pow_eq_one.2 ⟨4 * L, by omega, hη⟩)).congr
    fun ξ hξ => ?_⟩
  rw [h _ hξ, Option.elim, one_mul]

private theorem PhaseMapZeroEvenPhaseData.existsEquivApplySymmApply_3 (γ : PhaseMapZeroEvenPhaseData (Fin g)) {χ : toLexInProof (Fin g) 2 → toLexInProof (Fin g) M} (hχ : PhaseCondition χ) :
    ∃ c, ArithmeticActionToGrpCondition 2 (γ.map (mvPolynomialEqAeval (χ c))) (nNeValuation 4 (1, 0)) := by
  obtain ⟨c, hc⟩ := hχ (γ.map.symm (nNeValuation 4 (1, 0))) <| (γ.hIff _ _ _).1 <| by
    rw [Equiv.apply_symm_apply]
    exact (iffSubZero.2 ⟨_, rfl⟩).trans (γ.map_zero.actionInProof four_ne_zero (by norm_num)).symm
  exact ⟨c, by simpa only [Equiv.apply_symm_apply] using (γ.hIff _ _ _).2 hc⟩

theorem matrixGtMul_2 (hL : factorialInProof g ≤ M) (h₄ : 4 ∣ M) (hk : k ≠ 0) (r : toLexInProof (Fin g) (M * k)) :
    PolynomialMvPolynomialCondition_11 {d : Matrix (Fin g) (Fin g) ℂ × ℂˣ | subringMvPolynomial d.1} (fun d a => d.2 * intermediateFieldInProof_3 M d.1 a)
      fun d => d.2 * intermediateFieldInProof_3 (M * k) d.1 r := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold factorialInProof; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans h₄)
  have analyticAtInProof : M * k ≠ 0 := mul_ne_zero hM hk
  have l₂ : Even (M * k) := h₂.mul_right k
  have p₁ (a : toLexInProof (Fin g) M) : ArithmeticActionToGrpCondition (M * k) (mvPolynomialEqAeval a) 0 := actionInProof_5 analyticAtInProof (dvd_mul_right M k) a
  have p₂ (b : toLexInProof (Fin g) (M * k)) : ArithmeticActionToGrpCondition (M * k) (mvPolynomialEqAeval b) 0 := actionInProof_5 analyticAtInProof dvd_rfl b
  obtain ⟨S, _, δ, mod, all⟩ := relativeInequalityAtGtInl (p := Sum.elim mvPolynomialEqAeval mvPolynomialEqAeval) analyticAtInProof l₂ (Sum.rec p₁ p₂)
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * (g + 1).factorial := ⟨_, rfl⟩
  have intermediateFieldFrame : R ≠ 0 := by rw [hR]; positivity
  have im : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, MatrixIsSymmHermiteHermiteData Ω → PhaseCondition_2 (2 / R) Ω := hR ▸ (factorialMatrix g).phaseInProof_3
  let X : DomainReducedNullDomainData (Sym2 (Fin g)) (toLexInProof (Fin g) M) (toLexInProof (Fin g) (M * k)) S 1 :=
    { domain := {ξ | subringMvPolynomial (matrixInProof_94 (M * k) ξ)}
      reduced := {ξ | MatrixIsSymmHermiteHermiteData (matrixInProof_94 (M * k) ξ)}
      null := fun s ξ a => (δ s).phaseInProof (matrixInProof_94 (M * k) ξ) (mvPolynomialEqAeval a) none
      form := fun s ξ b => (δ s).phaseInProof (matrixInProof_94 (M * k) ξ) (mvPolynomialEqAeval b) none
      size := fun ξ => hermiteInProof (matrixInProof_94 (M * k) ξ)
      isOpen := isOpenMatrix
      isPreconnected := isPreconnectedMatrix
      hReducedSubsetDomain := fun ξ hξ => MatrixIsSymmHermiteHermiteData.pNeEval hξ
      lamMemIcc := fun ξ hξ t ht => matrixGtAdd hξ ht
      nullGt := fun s a => (δ s).phaseGt_2 analyticAtInProof l₂ (p₁ a)
      cardGt_4 := fun s b => (δ s).phaseGt_2 analyticAtInProof l₂ (p₂ b)
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := (mod s).2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := (mod s').1 Ω h₁
        obtain ⟨finiteIndexInProof, rfl⟩ := matrixIdentity_89 analyticAtInProof k₁.1
        obtain ⟨c, hc, e⟩ := cNePhase h₃ hξ k₃ k₁
        exact ⟨finiteIndexInProof, k₁, c, hc, funext fun a => e _, funext fun b => by rw [pow_one]; exact e _⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := (mod s).2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := sNeFractionalIdeal h₁
        obtain ⟨γ, k₃, k₄⟩ := reflTail g Ω W h₁ k₂
        obtain ⟨t, ht⟩ := all γ k₃
        obtain ⟨finiteIndexInProof, rfl⟩ := matrixIdentity_89 analyticAtInProof k₁.symm
        obtain ⟨c, hc, e⟩ := cNePhase h₃ hξ k₄ k₁.pNeEval
        refine ⟨t, finiteIndexInProof, k₁, c, hc, funext fun a => (e _).trans (congrArg (c * ·) (ht _ k₁.pNeEval (.inl a))),
          funext fun b => ?_⟩
        rw [pow_one]
        exact (e _).trans (congrArg (c * ·) (ht _ k₁.pNeEval (.inr b)))
      upper := by
        refine ⟨(M * k) ^ 2 * (2 * g + 2) * R, (10 * R) ^ (g + 1), {ξ | PhaseCondition_2 (1 / R) (matrixInProof_94 (M * k) ξ)},
          fun ξ hξ x => le_trans ?_ (im _ hξ x), fun ξ hξ => PhaseCondition_2.mvPolynomialPolynomial_3 (by positivity) hξ,
          fun ξ hξ B hB t ht => (im _ hξ).shift intermediateFieldFrame hB ht, fun s ξ hξ => ?_⟩
        · exact mul_le_mul_of_nonneg_right (by gcongr; norm_num) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
        have valuationLePow (a) : ‖(δ s).phaseInProof (matrixInProof_94 (M * k) ξ) a none‖ ≤ (10 * R) ^ (g + 1) := by
          rw [PhaseMapZeroEvenPhaseData.phaseInProof, norm_mul, (δ s).phaseEqOne, one_mul]
          exact matrixCondition_15 g R _ intermediateFieldFrame hξ _ _
        exact ⟨fun a => valuationLePow _, fun b => valuationLePow _⟩
      lower := fun s ξ hξ => by
        obtain ⟨b, hb⟩ := MatrixIsSymmHermiteHermiteData.normBoundInProof_2 hξ hL
        obtain ⟨a, η, hη, e⟩ := (δ s).phaseEqIntermediateField hM h₂ b
        exact ⟨a, by rwa [e _ (MatrixIsSymmHermiteHermiteData.pNeEval hξ), norm_mul, hη, one_mul]⟩
      compact := fun t => ⟨_, matrixMembership_5 analyticAtInProof (isCompactBound g t), fun ξ hξ => hξ.1.pNeEval,
        fun ξ hξ k => ⟨hξ, k⟩⟩
      reducedInProof := fun s ξ hξ u v hd => by
        refine valueEqZero_80 analyticAtInProof (MatrixIsSymmHermiteHermiteData.vEqZero_2 hξ hL (matrixIsSymm_2 v) (c := u) fun b => ?_)
        obtain ⟨a, η, hη, e⟩ := (δ s).phaseEqIntermediateField hM h₂ b
        have hValuePos_3 : η ≠ 0 := norm_ne_zero_iff.1 (hη.trans_ne one_ne_zero)
        have line : ContinuousAt (fun t : ℂ => ξ + t • v) 0 := by fun_prop
        have isOpenMemTarget : ∀ᶠ t : ℂ in 𝓝 0, subringMvPolynomial (matrixInProof_94 (M * k) (ξ + t • v)) :=
          line.eventually (isOpenMatrix.mem_nhds (by simpa using MatrixIsSymmHermiteHermiteData.pNeEval hξ))
        have k := (hd a).const_mul η⁻¹
        rw [e _ (MatrixIsSymmHermiteHermiteData.pNeEval hξ), mul_left_comm u, inv_mul_cancel_left₀ hValuePos_3] at k
        refine k.congr_of_eventuallyEq (isOpenMemTarget.mono fun t ht => ?_)
        simp only [e _ ht, inv_mul_cancel_left₀ hValuePos_3, ← matrixIdentity_105] }
  by_cases mvPowerSeriesPderiv : ∃ Ω : Matrix (Fin g) (Fin g) ℂ, subringMvPolynomial Ω
  swap
  · exact ⟨1, Polynomial.monic_one, fun d hd => (mvPowerSeriesPderiv ⟨_, hd⟩).elim⟩
  obtain ⟨Ω, mvPowerSeriesPderiv⟩ := mvPowerSeriesPderiv
  obtain ⟨γ, hγ, -⟩ := reflTail g Ω Ω mvPowerSeriesPderiv .refl
  obtain ⟨s, -⟩ := all γ hγ
  have back (Ω) (mvPowerSeriesPderiv : subringMvPolynomial Ω) : ∃ ξ, subringMvPolynomial (matrixInProof_94 (M * k) ξ) ∧ ∃ c : ℂ, c ≠ 0 ∧
      ∀ a, intermediateFieldInProof Ω a = c * (δ s).phaseInProof (matrixInProof_94 (M * k) ξ) a none := by
    obtain ⟨W, hW, h⟩ := (mod s).1 Ω mvPowerSeriesPderiv
    obtain ⟨ξ, rfl⟩ := matrixIdentity_89 analyticAtInProof hW.1
    exact ⟨ξ, hW, h.cNeIntermediateField hW⟩
  obtain ⟨χ, hχ, hYIdentity⟩ := intermediateFieldNeZero addCommInProof neIffEvenTwo hM h₄ mvPowerSeriesPderiv
  have decay : X.ReducedBaseCondition χ (Real.pi / (32 * (g + 1).factorial)) := by
    refine ⟨12 ^ (2 * (g + 1).factorial * g), fun t ξ hξ => ?_⟩
    obtain ⟨c, hc⟩ := (δ t).existsEquivApplySymmApply_3 hχ
    refine ⟨c, le_trans (le_of_eq ?_) (MatrixIsSymmHermiteHermiteData.intermediateFieldLeFactorial hξ hc)⟩
    change ‖(δ t).phaseInProof _ _ none‖ = _
    rw [PhaseMapZeroEvenPhaseData.phaseInProof, norm_mul, (δ t).phaseEqOne, one_mul, (addCommInProof g _ (MatrixIsSymmHermiteHermiteData.pNeEval hξ) _).1]
  refine (X.domainGtForm_2 one_ne_zero decay (by positivity) s ?_ r).transfer MvPolynomial.X fun d hd => ?_
  · obtain ⟨ξ, hξ, c, -, e⟩ := back Ω mvPowerSeriesPderiv
    exact ⟨ξ, hξ, fun a => right_ne_zero_of_mul (e _ ▸ hYIdentity a)⟩
  · obtain ⟨ξ, hξ, c, hc, e⟩ := back d.1 hd
    refine ⟨(ξ, d.2 * Units.mk0 c hc), hξ, ?_, fun a => ?_⟩
    · simp only [X, intermediateFieldInProof_3, e, pow_one, Units.val_mul, Units.val_mk0, mul_assoc]
    · simp only [X, intermediateFieldInProof_3, e, aeval_X, Units.val_mul, Units.val_mk0, mul_assoc]

end ExplicitAbelianVarieties
