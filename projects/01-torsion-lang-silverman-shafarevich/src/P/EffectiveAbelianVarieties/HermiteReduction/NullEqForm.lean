import P.EffectiveAbelianVarieties.QExpansionSystems.ToAffinePoint
import P.EffectiveAbelianVarieties.ThetaNullHeights.ExistsNullCondition
import P.EffectiveAbelianVarieties.HermiteReduction.ExpLeNorm
import P.EffectiveAbelianVarieties.QExpansionSystems.CardGt
import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.Shift
import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.MvPolynomialValuation

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex Arithmetic.AbelianHeights QExpansionSystems

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem ofInjectivePolynomial (hM : M ≠ 0) : Finite (PhaseSurjectiveSurjectivePhaseData g M) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  refine Finite.of_injective (β := (toLexInProof (Fin g) M → toLexInProof (Fin g) M) ×
    (toLexInProof (Fin g) M → Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ)))
    (fun s => (s.map, fun b => ⟨s.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.powEqOne b)⟩)) fun s t e => ?_
  exact PhaseSurjectiveSurjectivePhaseData.ext (congrArg Prod.fst e) (funext fun b => congrArg Subtype.val (congrFun (congrArg Prod.snd e) b))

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

theorem nullEqForm (g : ℕ) {r : ℝ} (hr : 0 < r) : ∃ N : ℕ, ∀ M, N ≤ M → Even M →
    ∃ (S : Type) (_ : Fintype S) (X : DomainReducedNullDomainData (Sym2 (Fin g)) (toLexInProof (Fin g) M) (Frame g M) S (4 * arithmeticAbelianHeights_2 g)),
      (∀ χ, PhaseCondition χ → X.ReducedBaseCondition χ (Real.pi / (32 * (g + 1).factorial))) ∧ X.toAffinePoint_2 (fun f _ z => z f) r ∧
      ∃ (s : S) (n : ℕ), n ≠ 0 ∧ ∀ Ω, subringMvPolynomial Ω → ∃ ξ ∈ X.domain, X.null s ξ = expInProof M Ω ∧
        X.form s ξ = fun f => n * genFinsuppMembership M Ω f ^ 4 := by
  obtain ⟨N, hN⟩ := expLeNorm_6 g (r := r / 4) (by positivity)
  refine ⟨N + factorialInProof g + 1, fun M hNM h₂ => ?_⟩
  have hM : M ≠ 0 := by omega
  have hL : factorialInProof g ≤ M := by omega
  have := ofInjectivePolynomial (g := g) hM
  obtain ⟨c, hc, low⟩ := hN M (by omega)
  obtain ⟨n, hn⟩ : ∃ n, n = M ^ (8 * Fintype.card (Option (arithmeticAbelianHeights g))) := ⟨_, rfl⟩
  have n0 : n ≠ 0 := hn ▸ pow_ne_zero _ hM
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * (g + 1).factorial := ⟨_, rfl⟩
  have intermediateFieldFrame : R ≠ 0 := by rw [hR]; positivity
  have im : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, MatrixIsSymmHermiteHermiteData Ω → PhaseCondition_2 (2 / R) Ω := hR ▸ (factorialMatrix g).phaseInProof_3
  let X : DomainReducedNullDomainData (Sym2 (Fin g)) (toLexInProof (Fin g) M) (Frame g M) {s : PhaseSurjectiveSurjectivePhaseData g M // s.NullConditionCondition}
      (4 * arithmeticAbelianHeights_2 g) :=
    { domain := {ξ | subringMvPolynomial (matrixInProof_94 M ξ)}
      reduced := {ξ | MatrixIsSymmHermiteHermiteData (matrixInProof_94 M ξ)}
      null := fun s ξ => s.1.null (matrixInProof_94 M ξ)
      form := fun s ξ => (n : ℂ) • s.1.natDegreeIdentity (matrixInProof_94 M ξ)
      size := fun ξ => hermiteInProof (matrixInProof_94 M ξ)
      isOpen := isOpenMatrix
      isPreconnected := isPreconnectedMatrix
      hReducedSubsetDomain := fun ξ hξ => MatrixIsSymmHermiteHermiteData.pNeEval hξ
      lamMemIcc := fun ξ hξ t ht => matrixGtAdd hξ ht
      nullGt := fun s b => s.1.nullGt hM b
      cardGt_4 := fun s f => by
        simpa only [hn, Nat.cast_pow, Pi.smul_apply, smul_eq_mul] using s.1.cardGt_4 hM f
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := s'.2.1 Ω h₁
        obtain ⟨finiteIndexInProof, rfl⟩ := matrixIdentity_89 hM k₁.1
        exact ⟨finiteIndexInProof, k₁, cNeNull h₃ k₃ n⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := sNeFractionalIdeal h₁
        obtain ⟨t, k₃, k₄⟩ := existsNullCondition_2 hM h₂ h₁ k₂
        obtain ⟨finiteIndexInProof, rfl⟩ := matrixIdentity_89 hM k₁.symm
        exact ⟨⟨t, k₃⟩, finiteIndexInProof, k₁, cNeNull h₃ k₄ n⟩
      upper := by
        refine ⟨M ^ 2 * (2 * g + 2) * R, max (12 ^ (R * g)) (n * ((Fintype.card (Option (arithmeticAbelianHeights g))).factorial •
          (12 ^ (R * g)) ^ Fintype.card (Option (arithmeticAbelianHeights g))) ^ 4), {ξ | PhaseCondition_2 (1 / R) (matrixInProof_94 M ξ)},
          fun ξ hξ x => le_trans ?_ (im _ hξ x), fun ξ hξ => PhaseCondition_2.mvPolynomialPolynomial_3 (by positivity) hξ,
          fun ξ hξ B hB t ht => (im _ hξ).shift intermediateFieldFrame hB ht, fun s ξ hξ => ?_⟩
        · exact mul_le_mul_of_nonneg_right (by gcongr; norm_num) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
        have k : subringMvPolynomial (matrixInProof_94 M ξ) := PhaseCondition_2.mvPolynomialPolynomial_3 (by positivity) hξ
        refine ⟨fun b => le_max_of_le_left ?_, fun f => le_max_of_le_right ?_⟩
        · rw [nullEqIntermediateField hM _ k, ← elimIdentityEq k.1]
          exact normLePow_4 intermediateFieldFrame hξ _ _
        · rw [Pi.smul_apply, norm_smul, injectiveEqSum hM _ k, Complex.norm_natCast]
          gcongr
          exact det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => normLePow_4 intermediateFieldFrame hξ _ _
      lower := fun s ξ hξ => by
        obtain ⟨b, hb⟩ := MatrixIsSymmHermiteHermiteData.normBoundInProof_2 hξ hL
        obtain ⟨a, rfl⟩ := s.1.surjective b
        exact ⟨a, hb.trans_eq (nullEqIntermediateField hM _ (MatrixIsSymmHermiteHermiteData.pNeEval hξ) a).symm⟩
      compact := fun t => ⟨_, matrixMembership_5 hM (isCompactBound g t), fun ξ hξ => hξ.1.pNeEval,
        fun ξ hξ k => ⟨hξ, k⟩⟩
      reducedInProof := fun s ξ hξ u v hd => by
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
  obtain ⟨s, s₁, s₂⟩ := PhaseSurjectiveSurjectivePhaseData.nullEqPow (g := g) (M := M)
  refine ⟨_, Fintype.ofFinite _, X, fun χ hχ => ⟨12 ^ (2 * (g + 1).factorial * g), fun t ξ hξ => ?_⟩,
    ⟨c ^ 4, by positivity, fun t ξ hξ => ?_⟩,
    ⟨s, s₁⟩, n, n0, fun Ω mvPowerSeriesPderiv => ?_⟩
  · obtain ⟨a, ha⟩ := t.1.relBound_6 χ hχ (nNeValuation 4 (1, 0)) ⟨_, sub_zero _⟩
    exact ⟨a, (nullEqIntermediateField hM _ (MatrixIsSymmHermiteHermiteData.pNeEval hξ) _).trans_le (MatrixIsSymmHermiteHermiteData.intermediateFieldLeFactorial hξ ha)⟩
  · obtain ⟨f, hf⟩ := low _ hξ
    obtain ⟨f, rfl⟩ := t.1.surjective.comp_left f
    refine ⟨f, ?_⟩
    change _ ≤ ‖(n : ℂ) • t.1.natDegreeIdentity (matrixInProof_94 M ξ) f‖
    rw [norm_smul, injectiveEqSum hM _ (MatrixIsSymmHermiteHermiteData.pNeEval hξ), Complex.norm_natCast]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 n0.bot_lt))
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) hf 4)
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  · obtain ⟨ξ, rfl⟩ := matrixIdentity_89 hM mvPowerSeriesPderiv.1
    exact ⟨ξ, mvPowerSeriesPderiv, (s₂ _).1, congrArg ((n : ℂ) • ·) (s₂ _).2⟩

end ExplicitAbelianVarieties
