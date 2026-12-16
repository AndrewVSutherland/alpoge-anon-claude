module
public import P.ResidueGeometry.TowerStepDistances.PowBoundAddBoundLamSqLeData
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
open RadialMetricAction

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {s : Sc} {n C₀ : ℕ}
  (h : PowBoundAddBoundLamSqLeData s n C₀ p)

omit [NeZero p] in
theorem addIdentity_56 {Γ Δ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] {y : (MixedSampleSpace → Γ) → W.M.F}
    (hy : Eqv y) (l : ℝ≥0) {E L : MixedSampleSpace → Γ} {Q : MixedSampleSpace → Δ} (hu : IsUniformLocal (pairVariables E Q)) (hL : IsUniformLocal L)
    (hi : Indep (pairVariables E Q) L) :
    projFixedByStabilizer L (y (fun ω => E ω - L ω) ⊞₂ l • entropyFiltration W (pairVariables E Q)) = shiftProj W l y L := by
  obtain ⟨subInProof_14, subalgebraInProof_21, hESubtypeRange⟩ := indepIff.1 hu
  obtain ⟨uD, hIndepGtMono⟩ := indepGt_6 subInProof_14 (hi.mono (submoduleInjective E Q) (submoduleInjectiveSubmodule L)) (submoduleInjectiveSubmodule L)
  have logMvPolynomial : Indep Q (pairVariables L E) := (hi.symm.elimInProof hESubtypeRange).1.symm
  have mvPolynomialLam : IsDeterminedBy (fun ω => E ω - L ω) (pairVariables L E) := by traceDivisibilityY
  have hMulLeQ : IsPolarToInvariants (l • entropyFiltration W Q) := (matrixCondition subalgebraInProof_21.1).smul l
  have mvPolynomialEval_2 : IsFixedByStabilizer Q (l • entropyFiltration W Q) := submoduleMatrix_7 (submoduleMatrix_3 subalgebraInProof_21.1) l
  have xEqZero : IsFixedByStabilizer (pairVariables L E) (y fun ω => E ω - L ω) := (hy.aevalEqU uD).mono mvPolynomialLam
  have submoduleZMod : IsFixedByStabilizer (pairVariables L E) (l • entropyFiltration W E) := submoduleMatrix_7 ((submoduleMatrix_3 subInProof_14.1).mono (submoduleInjective_2 L E)) l
  have sum : (fun ω => L ω + (E ω - L ω)) = E := funext fun ω => add_sub_cancel _ _
  rw [(entropyFiltration_pair_and_orthogonal_of_indep hESubtypeRange).1, boxIdentity, boxMidIdentityEq (l • entropyFiltration W E), ← indepIndepGtEq logMvPolynomial hMulLeQ mvPolynomialEval_2 xEqZero submoduleZMod,
    projectionToBaseCongrMatrixEq logMvPolynomial (submoduleInjective L E) hMulLeQ mvPolynomialEval_2 (submoduleMatrixGt xEqZero submoduleZMod), addIdentity_17 hy l (finTwoArrowEquivLinearIndependent hL uD hIndepGtMono.symm),
    sum]

include h
omit [NeZero p] [W.IsDense] in
theorem zModIdentity_30 {q m : ℕ} [NeZero q] [NeZero m] (hq : Real.log q ≤ s.J) {X : MixedSampleSpace → ZMod q}
    {E : MixedSampleSpace → ZMod m} {Q : MixedSampleSpace → Fin (q / m)} (hX : Loc X) (hu : Loc (pairVariables E Q))
    (hpr : eventProbability (fun ω => lieLeNorm X ω ≠ lieLeNorm E ω + m * (Q ω : ℕ)) ≤ s.J⁻¹ ^ 3) :
    dist (entropyFiltration W X) (entropyFiltration W (pairVariables E Q)) ≤ 2 * zilberPinkHeightsIdentity s := by
  let f : ZMod m × Fin (q / m) → ℕ := fun e => e.1.val + m * e.2
  have lt : ∀ e, f e < q := fun e => show e.1.val + m * e.2 < q by
    nlinarith [e.1.val_lt, Nat.mul_le_mul_left m e.2.isLt, Nat.mul_div_le q m]
  have u : ∀ e, f e / m = e.2 ∧ f e % m = e.1.val := fun e =>
    (Nat.div_mod_unique (NeZero.pos m)).2 ⟨rfl, e.1.val_lt⟩
  have inj : Function.Injective f := fun e e' h => Prod.ext
    (ZMod.val_injective m (by rw [← (u e).2, h, (u e').2]))
    (Fin.ext (by rw [← (u e).1, h, (u e').1]))
  let Z : MixedSampleSpace → ZMod q := fun ω => (f (pairVariables E Q ω) : ZMod q)
  have statement_eq_proof_type : entropyFiltration W (pairVariables E Q) = entropyFiltration W Z := by
    refine leAntisymmSetoidBoundEq (fun ω ω' e => inj ?_) (fun ω ω' e => by simp only [Z, e])
    rw [← Nat.mod_eq_of_lt (lt _), ← Nat.mod_eq_of_lt (lt (pairVariables E Q ω'))]
    exact (ZMod.natCast_eq_natCast_iff' _ _ q).1 e
  have card : ∀ Y : MixedSampleSpace → ZMod q, (Set.range Y).ncard ≤ q := fun Y =>
    (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp [Set.ncard_univ])
  rw [statement_eq_proof_type]
  refine distLeMul_14 (by linarith [h.powBoundInProof_9]) hX (hu.comp fun e => (f e : ZMod q)) (card X) (card Z) hq
    ((measureRealMonoSubmoduleLe fun ω hNeInProof heq => hNeInProof ?_).trans hpr)
  rw [← zModIdentity_13 X ω, heq]; simp [Z, f, lieLeNorm]

theorem maximalIdealIdentity_2 {T : TowerConstantsImpl W n s.lam s.subringMembership} {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q]
    (hq : Real.log q ≤ s.J) (realInProof_31 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hle : p ^ n ≤ q) {ρ : ℝ≥0}
    (hρ : 1 ≤ ρ) (hLamBound_4 : ρ ≤ s.lam)
    {X' : MixedSampleSpace → ZMod q} {V : MixedSampleSpace → ℤ} (hX : IsUniformLocal X') (hi : Indep X' V) {m : ℝ}
    (hm : ∀ ω, |(V ω : ℝ)| ≤ m) (hmqImpl : m / q ≤ s.J⁻¹ ^ 5) {X₀ L₀ : MixedSampleSpace → ZMod (p ^ n)}
    (eInProof_3 : IsUniformLocal X₀)
    (hSubmoduleDistinct_5 : eventProbability (fun ω => X₀ ω ≠ submoduleInProof_2 _ (lieLeNorm X') ω) ≤ 2 * s.J⁻¹ ^ 5) (eInProof_2 : IsUniformLocal L₀)
    (hSubmoduleDistinct_3 : eventProbability (fun ω => L₀ ω ≠ submoduleInProof_2 _ V ω) ≤ 2 * s.J⁻¹ ^ 5) :
    ∃ E₀, FilterPrimesPrimesCondition s E₀ (lieLeNorm X') ∧ ∀ E, FilterPrimesPrimesCondition s E V →
      dist (projFixedByStabilizer V (ρ • T.q j E₀ ⊞₂ s.lamIdentity • entropyFiltration W (mvPolynomialPolynomial_2 X' V))) (s.lamIdentity • T.G (j + 1) E) ≤
        √(s.lam ^ 2 / ρ) + 3 := by
  obtain ⟨setoidInProof_20, hIndep_18⟩ := indepInProof_7 hX hi (submoduleInjectiveSubmodule V)
  have fVImpl : IsDeterminedBy (submoduleInProof_2 (p ^ n) V) V := by traceDivisibilityY
  obtain ⟨L, affineInProof, hLie_8, lieInProof_7⟩ := existsSubmoduleZMod hIndep_18.symm fVImpl eInProof_2
  obtain ⟨E, Q, hESubtypeRange_2, hESubtypeRange, pS⟩ := fEqCoeff hle setoidInProof_20 hLie_8.symm
  have hIndepEqMono_31 : Indep (pairVariables E Q) V := hESubtypeRange.mono (submoduleInjectiveSubmodule _) (submoduleInjective_2 L V)
  have subInProof_14 := (indepIff.1 hESubtypeRange_2).1
  obtain ⟨eqvInProof_53, -⟩ := indepGt_6 subInProof_14 (hIndepEqMono_31.mono (submoduleInjective E Q) (submoduleInjectiveSubmodule V)) fVImpl
  obtain ⟨uD, -⟩ := indepGt_6 subInProof_14 (hESubtypeRange.mono (submoduleInjective E Q) (submoduleInjective L V)) (submoduleInjectiveSubmodule L)
  obtain ⟨p₄, h4⟩ := h.ncardCard 3; obtain ⟨p₅, h5⟩ := h.ncardCard 4
  have hJImpl := h.powBoundLamLe; have hl := h.logBound_27
  have hPowIdentity_557 : eventProbability (fun ω => lieLeNorm (mvPolynomialPolynomial_2 X' V) ω ≠ lieLeNorm E ω + ((p ^ n : ℕ) : ℤ) * (Q ω : ℕ)) ≤ s.J⁻¹ ^ 5 :=
    pS.trans (by push_cast; exact realInProof_31)
  have z : (((p ^ n : ℕ) : ℤ) : ZMod (p ^ n)) = 0 := by rw [Int.cast_natCast, ZMod.natCast_self]
  refine ⟨fun ω => E ω - submoduleInProof_2 (p ^ n) V ω, ⟨eqvInProof_53, (addBound_5 hPowIdentity_557 ((submoduleZModLePow hX hi hm).trans hmqImpl)
    fun ω e₁ e₂ => not_not.2 ?_).trans (by linarith)⟩, fun optionInProof_2 idealSpan_49 => ?_⟩
  · have e : lieLeNorm E ω = lieLeNorm X' ω + V ω - ((p ^ n : ℕ) : ℤ) * (Q ω : ℕ) := by
      linarith [not_not.1 e₁, not_not.1 e₂]
    show E ω - ((V ω : ℤ) : ZMod (p ^ n)) = ((lieLeNorm X' ω : ℤ) : ZMod (p ^ n))
    rw [← zModIdentity_13 E ω, e]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, z, zero_mul, sub_zero,
      add_sub_cancel_right]
  have hy : Eqv fun E' => ρ • T.q j E' := eqvSmul (T.hLtInProof_2 j hj).eqv ρ
  have hSubmoduleMatrixIdentity_60 : IsFixedByStabilizer (pairVariables E Q) (s.lamIdentity • entropyFiltration W (pairVariables E Q)) := submoduleMatrix_7 (submoduleMatrix_3 hESubtypeRange_2.1) _
  have mvPolynomialLam : IsDeterminedBy (fun ω => E ω - L ω) (pairVariables (pairVariables E Q) L) := by traceDivisibilityY
  have f₀ : IsDeterminedBy (fun ω => E ω - submoduleInProof_2 (p ^ n) V ω) (pairVariables (pairVariables E Q) (submoduleInProof_2 (p ^ n) V)) := by traceDivisibilityY
  have primeInProof := submoduleMatrixGt (submoduleMatrix_33 (T.hLtInProof_2 j hj).eqv uD mvPolynomialLam ρ) (hSubmoduleMatrixIdentity_60.mono (submoduleInjective _ L))
  have hSubmoduleMatrixIdentity_51 := submoduleMatrixGt (submoduleMatrix_33 (T.hLtInProof_2 j hj).eqv eqvInProof_53 f₀ ρ)
    (hSubmoduleMatrixIdentity_60.mono (submoduleInjective _ (submoduleInProof_2 (p ^ n) V)))
  have hSubmoduleIdentity_85 : IsDeterminedBy (submoduleInProof_2 (p ^ n) V) (pairVariables L V) := by traceDivisibilityY
  have d₂ : dist (projFixedByStabilizer V (ρ • T.q j (fun ω => E ω - submoduleInProof_2 (p ^ n) V ω) ⊞₂ s.lamIdentity • entropyFiltration W (pairVariables E Q)))
      (shiftProj W s.lamIdentity (fun E' => ρ • T.q j E') L) ≤ ρ * (2 * 0 + 4 * hiN s.subringMembership s.lam * zilberPinkHeightsIdentity s) := by
    rw [← addIdentity_56 hy s.lamIdentity hESubtypeRange_2 affineInProof (hESubtypeRange.mono (submoduleInjectiveSubmodule _) (submoduleInjective L V)), resEq hIndepEqMono_31 fVImpl hSubmoduleMatrixIdentity_51,
      ← resEq hESubtypeRange hSubmoduleIdentity_85 hSubmoduleMatrixIdentity_51, ← resEq hESubtypeRange (submoduleInjective L V) primeInProof]
    refine (distBound_12 _ _ _).trans ((distBound_18 _ _ _).trans_eq (RadialMetricAction.distIdentity _ _ _) |>.trans
      (mul_le_mul_of_nonneg_left
        (isOpenMemTarget hJImpl hl (T.hLtInProof_2 j hj).eqv (valuationIffComap.1 (T.diagonalLePow j hj)) eqvInProof_53 uD ?_) ρ.2))
    exact (measureRealMonoSubmoduleLe fun ω hA hB => hA (by rw [hB])).trans (lieInProof_7.trans (by linarith))
  have d₃ : dist (shiftProj W s.lamIdentity (fun E' => ρ • T.q j E') L) (s.lamIdentity • T.G (j + 1) L) ≤
      √(s.lam ^ 2 / ρ) := (le_abs_self _).trans (Real.abs_le_sqrt (T.hLamGt j hj ρ hρ L affineInProof).2)
  have hPowEqAddBound_4 : eventProbability (fun ω => L ω ≠ optionInProof_2 ω) ≤ s.J⁻¹ ^ 3 := (addBound_5 lieInProof_7 idealSpan_49.2
    fun ω e e' ne => ne ((not_not.1 e).trans (not_not.1 e').symm)).trans (by linarith)
  have rationalInProof_4 := (RadialMetricAction.distIdentity s.lamIdentity (T.G (j + 1) L) (T.G (j + 1) optionInProof_2)).trans_le
    (mul_le_mul_of_nonneg_left
      (isOpenMemTarget hJImpl hl (T.eqvReflSubmoduleMatrix (j + 1) hj).eqv (oneSmulGe (T.diffHj (j + 1) hj)) affineInProof idealSpan_49.1 hPowEqAddBound_4) s.lamIdentity.2)
  have hRedIdentity_3 := zModIdentity_30 (W := W) h hq setoidInProof_20.1 hESubtypeRange_2.1 (hPowIdentity_557.trans (by linarith))
  have hl₂ : 2 ≤ s.lam := by linarith [h.powBoundInProof_15, h.hLe_6]
  have hGLeLamIdentity : (s.lamIdentity : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have ht := h.hLe_6; unfold Sc.t at ht
  have he : s.subringMembership ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have hhi : (hiN s.subringMembership s.lam : ℝ) ≤ 2 * s.lam := by
    rw [hiN, Real.coe_toNNReal', ArithmeticProofFramework.ResidueGeometry.hiEnd]; exact max_le (by nlinarith) (by linarith)
  have k₀ := valueNonneg_23 s
  have B : s.lam * zilberPinkHeightsIdentity s ≤ 32⁻¹ := by nlinarith [h.powLePowRightLeTransLe, mul_nonneg (by linarith : 0 ≤ s.lam) k₀]
  have C : (ρ : ℝ) * hiN s.subringMembership s.lam * zilberPinkHeightsIdentity s ≤ s.lam * (2 * s.lam) * zilberPinkHeightsIdentity s :=
    mul_le_mul_of_nonneg_right (mul_le_mul hLamBound_4 hhi (by positivity) (by linarith)) k₀
  refine ((dist_triangle _ _ _).trans (add_le_add ((dist_triangle4 _ _ _ _).trans
    (add_le_add (add_le_add ((distBound_12 V _ _).trans ((distBound_17 _ _ _).trans_eq
      (RadialMetricAction.distIdentity _ _ _))) d₂) d₃)) rationalInProof_4)).trans ?_
  have e₁ := mul_le_mul_of_nonneg_left hRedIdentity_3 (by linarith : (0 : ℝ) ≤ s.lam)
  rw [hGLeLamIdentity, NNReal.coe_one]
  linarith [h.powLePowRightLeTransLe]

theorem symDistinct {x x' : (MixedSampleSpace → ZMod (p ^ n)) → W.M.F} {X Y : MixedSampleSpace → ℤ} {Q : ℤ} {E' L₀ : MixedSampleSpace → ZMod (p ^ n)}
    (hx : IsCenteredEquivariant x) (hx' : IsCenteredEquivariant x') (le : Le x (entropyFiltration W)) (eInProof_2 : IsUniformLocal L₀)
    (hSubmoduleDistinct_3 : eventProbability (fun ω => L₀ ω ≠ submoduleInProof_2 _ (fun ω => X ω + Q * Y ω) ω) ≤ 2 * s.J⁻¹ ^ 5) (eInProof : IsUniformLocal E')
    (hi : Indep E' fun ω => X ω + Q * Y ω) (hSubmoduleDistinct_2 : eventProbability (fun ω => E' ω ≠ submoduleInProof_2 _ Y ω) ≤ s.J⁻¹ ^ 5) :
    ∃ E₁ E₂, IsUniformLocal (pairVariables E₁ E₂) ∧ eventProbability (fun ω => E₁ ω ≠ submoduleInProof_2 _ X ω ∨ E₂ ω ≠ submoduleInProof_2 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, FilterPrimesPrimesCondition s E (fun ω => X ω + Q * Y ω) →
        dist (projFixedByStabilizer (fun ω => X ω + Q * Y ω) (x (isHomogeneousMemAlgebraMap E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ 8 * zilberPinkHeightsIdentity s := by
  obtain ⟨p₄, h4⟩ := h.ncardCard 3; obtain ⟨p₅, h5⟩ := h.ncardCard 4
  have hJImpl := h.powBoundLamLe; have hl := h.logBound_27
  have dualInProof_2 : IsDeterminedBy (submoduleInProof_2 (p ^ n) fun ω => X ω + Q * Y ω) fun ω => X ω + Q * Y ω := by traceDivisibilityY
  obtain ⟨L, affineInProof, hLieDual, lieInProof_7⟩ := existsSubmoduleZMod hi.symm dualInProof_2 eInProof_2
  obtain ⟨hSubmodule_9, hIndepIdentity_15⟩ := indepGt_6 affineInProof (hLieDual.mono (submoduleInjective _ _) (submoduleInjectiveSubmodule _))
    (f := fun ω => (Q : ZMod (p ^ n)) * E' ω) (by traceDivisibilityY)
  have hLieIdentity_2 := lieInProof_7.trans hSubmoduleDistinct_3
  refine ⟨fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω, E', finTwoArrowEquivLinearIndependent hSubmodule_9 eInProof hIndepIdentity_15,
    (addBound_5 hLieIdentity_2 hSubmoduleDistinct_2 fun ω e₁ e₂ => ?_).trans (by linarith), fun E hE => ?_⟩
  · simp only [submoduleInProof_2, not_or, not_not, ne_eq] at e₁ e₂ ⊢
    refine ⟨?_, e₂⟩; rw [e₁, e₂]; push_cast; ring
  have hZModIdentity_75 : isHomogeneousMemAlgebraMap (fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω) E' Q = L :=
    funext fun ω => by simp only [isHomogeneousMemAlgebraMap]; ring
  rw [hZModIdentity_75, boxMidIdentityEq, projectionToBaseCongrMatrixEq hLieDual.symm (submoduleInjective_2 L _) (hx'.isCentered E' eInProof) (hx'.eqv.aevalEqU eInProof)
    ((hx.eqv.aevalEqU affineInProof).mono (submoduleInjective L _))]
  have d₁ := distLeAdd_6 hJImpl hl hx.eqv (oneSmulGe le) affineInProof hi.2.1 dualInProof_2 hLieIdentity_2 (by linarith)
  have d₂ := isOpenMemTarget hJImpl hl hx.eqv (oneSmulGe le) affineInProof hE.1 ((addBound_5 hLieIdentity_2 hE.2
    fun ω e e' => fun ne => ne ((not_not.1 e).trans (not_not.1 e').symm)).trans (by linarith))
  rw [dist_comm] at d₁; simp only [NNReal.coe_one] at d₁ d₂
  linarith [dist_triangle (projFixedByStabilizer (fun ω => X ω + Q * Y ω) (x L)) (x L) (x E)]

end ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
