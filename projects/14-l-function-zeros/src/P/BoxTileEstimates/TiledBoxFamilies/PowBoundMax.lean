module

public import P.BoxTileEstimates.TiledBoxFamilies.PowBound
public import P.ResidueConePoints.ProjectiveLinePoints.MvPolynomialDvdAeval
public import P.BoxTileEstimates.TiledBoxFamilies.NcardCard
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AddLeLog2
public import P.BoxTileEstimates.TiledBoxFamilies.SpanIdentity
public import P.BoxTileEstimates.TiledBoxFamilies.DistIdentity
public import P.GaloisPrimeEstimates.ParameterInequalities.ParWidthFactorialBoundTestDataMono
public import P.GaloisReductionEstimates.PrimeDigitCones.LocLocGt
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixEqZero
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound
public import P.GaloisReductionEstimates.RationalBoxSums.MoveHx
public import P.GaloisReductionEstimates.CoordinateRenamings.LocUnfold2
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry

private theorem hxDistIdentity_2 (w : PairMemDomUpperData) : ValuationSubringDistCondition w.A :=
  fun ℓ _ _ hx hx' => distIdentity_22 w.exact ℓ hx hx'

private def equivArrowProdEquivProdArrow {σ : Type} (Γ Δ : σ → Type) : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Γ α × Δ α) where
  toFun p α := (p.1 α, p.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

private def sizeZMod {σ : Type} {q v : σ → ℕ} (Ω : σ → ℕ) (P : ℕ) (α : σ)
    (p : (∀ α, ZMod (q α)) × (∀ α, Fin (v α))) : ZMod P × ℕ × Fin (v α) :=
  (((p.1 α).val : ZMod P), (p.1 α).val / Ω α, p.2 α)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q v : σ → ℕ} [∀ α, NeZero (q α)]

private theorem sizeZModGt (Ω : σ → ℕ) (P : ℕ) {E : MixedSampleSpace → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))}
    (hE : IsUniformLocal E) : MutuallyIndependent fun α ω => sizeZMod Ω P α (E ω) := by
  have h1 : IsUniformLocal fun ω α => ((E ω).1 α, (E ω).2 α) := ExportDependsOnTheory.submoduleIndep hE (equivArrowProdEquivProdArrow _ _)
  have h2 : MutuallyIndependent fun α ω => ((E ω).1 α, (E ω).2 α) :=
    ((iffCardSubmoduleIndep (E := fun α ω => ((E ω).1 α, (E ω).2 α))).mp h1).2
  exact locLocGt h2 fun α (p : ZMod (q α) × Fin (v α)) => (((p.1).val : ZMod P), p.1.val / Ω α, p.2)

private theorem zModGtSizeZMod (A : ArithmeticGaussianGeometry) (Ω : σ → ℕ) (P : ℕ) (s : σ → ℝ≥0) :
    IsCenteredEquivariant (fun E : MixedSampleSpace → (∀ α, ZMod (q α)) × (∀ α, Fin (v α)) =>
      normLeBoundedContinuousFunction A.toGaussianGeometry (fun α ω => sizeZMod Ω P α (E ω)) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · have hL : ∀ α, Loc fun ω => sizeZMod Ω P α (E ω) := fun α => hE.1.comp (sizeZMod Ω P α)
    unfold normLeBoundedContinuousFunction
    rw [spanIdentity_2]
    congr 1
    funext α
    rw [smul_comm g (s α), locIdentity g (hL α)]
    rfl
  · exact matrixCondition_4 A.prod (valueEqZero_96 (fun α => hE.1.comp (sizeZMod Ω P α)) s)

private theorem sizeZModGt_2 (A : ArithmeticGaussianGeometry) (Ω : σ → ℕ) (P : ℕ) (s : σ → ℝ≥0)
    {E : MixedSampleSpace → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))} (hE : IsUniformLocal E) :
    QuantitativeCondition A (normLeBoundedContinuousFunction A.toGaussianGeometry (fun α ω => sizeZMod Ω P α (E ω)) s) :=
  DisjointEmptyLeftDisjointUnionLeftTheory.locUnfold _ (sizeZModGt Ω P hE) s

private theorem spanIdentity_69 (w : PairMemDomUpperData) {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : σ × ι → Type}
    {Z : ∀ k, MixedSampleSpace → Γ k} (hZImpl : MutuallyIndependent Z) (u : σ × ι → w.A.M.F) (hu : ∀ k, (u k).firstMoment = 0 ∧ IsFixedByStabilizer (Z k) (u k)) :
    boxSum Finset.univ u = boxSum Finset.univ fun i => boxSum Finset.univ fun α => u (α, i) := by
  obtain ⟨K, hK, hmem, -⟩ := matrixConditionMembership hZImpl (x := u) fun k => ⟨matrixCondition_4 w.A.prod (hu k).1, (hu k).2⟩
  exact spanIdentity_35 hK u hmem

theorem powBoundMax (h : NeZeroMeasurableConditionCondition) : CardBelowCondition := by
  obtain ⟨c₀, scaleInProof_5⟩ := powBoundInProof_128 h (mvPolynomialDvdAeval h)
  refine ⟨max c₀ 12, ?_⟩
  intro w sc g hAddLeFoldl σ _ _ cardInProof_130 S hSfLeMul hi xInProof_13 q _ z hq hqz hzT J R D ε scInProof_7 hR1 isOfFinAddOrderInProof_5 hcompG hε0 hSubMemPow Ω hOneBound_33 hScIdentity_9 hAevalIdentity_12
    Ps valuationSubringInProof_126 s valuationSubringInProof_6 hs hOneLeSM hSqrtEqSqrtNonneg_2 N cardInProof_125 hMulMemO v _ hValuationEqOne_3 X Rx hU ν hνs hMem_29
  have hc0 : c₀ ≤ max c₀ 12 := le_max_left _ _
  have hMaxEqLeMaxRight_4 : 12 ≤ max c₀ 12 := le_max_right _ _
  have hTBound_2 : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  have hScEqHT_2 : 1 ≤ sc.T ^ max c₀ 12 := one_le_pow₀ coefficientNormInProof
  have hPowBound_72 : sc.T ^ max c₀ 12 ≤ g.β := hAddLeFoldl.2.2.2.1
  have hAddBound_15 : 1 ≤ g.β := le_trans hScEqHT_2 hPowBound_72
  have hBaseIdentity_4 : 1 ≤ g.β * sc.T := by nlinarith
  have hN1 : (1 : ℝ) ≤ N := le_trans hScEqHT_2 cardInProof_125
  have hLogEqDivLeSelf : 1 ≤ N := by exact_mod_cast hN1
  have hLogBoundEqPow : ParWidthFactorialBoundTestData c₀ sc g := ParWidthFactorialBoundTestData.mono hc0 hAddLeFoldl
  have hMaxEqPowLePowRight : sc.T ^ c₀ ≤ sc.T ^ max c₀ 12 := pow_le_pow_right₀ coefficientNormInProof hc0
  have hMaxEqPowLePowRight_2 : (g.β * sc.T) ^ c₀ ≤ (g.β * sc.T) ^ max c₀ 12 := pow_le_pow_right₀ hBaseIdentity_4 hc0
  have hq0Impl : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ q α := by
    intro α
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left hMaxEqPowLePowRight_2 hY) (hq α)
    · have h0 : sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hY.le (by positivity)
      exact le_trans h0 (Nat.cast_nonneg _)
  have hPowEqLeTrans_59 : ∀ α, sc.T ^ c₀ ≤ Ω α := fun α => le_trans hMaxEqPowLePowRight (hScIdentity_9 α)
  have hPowIdentity_207 : ∀ α, (Ω α : ℝ) * sc.T ^ c₀ ≤ q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left hMaxEqPowLePowRight (Nat.cast_nonneg _)) (hAevalIdentity_12 α)
  have hMulEqBy_46 : 1 ≤ (N : ℝ) * R * sc.T := by
    have h1 : 1 ≤ (N : ℝ) * R := one_le_mul_of_one_le_of_one_le hN1 hR1
    exact one_le_mul_of_one_le_of_one_le h1 coefficientNormInProof
  have hExpLeMul_5 : Real.exp 1 ≤ g.β * sc.G := by
    have hG : 100 ≤ sc.G := le_trans hTBound_2 sc.maxBound
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith
  have hL1Impl : 1 ≤ Real.log (g.β * sc.G) := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hExpLeMul_5)]
    exact hExpLeMul_5
  have hLogEqOneLeMulOfOneLeOfOneLe : 1 ≤ (N : ℝ) * R * sc.T * Real.log (g.β * sc.G) := one_le_mul_of_one_le_of_one_le hMulEqBy_46 hL1Impl
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    have hD : 0 ≤ D := GenusTailGtCondition.valueNonneg_3 w scInProof_7
    refine ⟨0, ?_, ?_, ?_⟩
    · exact (IsRat.aevalIff w.bGt).mono (pow_nonneg (by linarith) _)
        (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (pow_nonneg (by linarith) _))
    · have h0 : w.spanUniv_2 (fun k : σ × Fin N => J k.1) X = 0 := by
        unfold PairMemDomUpperData.spanUniv_2
        rw [Finset.univ_eq_empty, spanEqZero_8]
      rw [h0, dist_self]
      positivity
    · have h0 : w.d.suppLog ν 0 = 0 := by
        unfold ArakelovDegree.suppLog
        rw [ArakelovDegree.depEqOne, Finset.sum_eq_zero fun ℓ _ => by rw [GeometryPlace.boundedDegreeMvPolynomial_7, mul_zero], sub_zero]
      rw [h0]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, sub_zero]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (pow_nonneg (by linarith) _)
  set k : ℝ := (Fintype.card σ : ℝ) with hk
  have hk1Impl : 1 ≤ k := by
    rw [hk]
    exact_mod_cast Fintype.card_pos
  have hz0Impl : 0 ≤ z := by
    obtain ⟨α⟩ := hσ
    have hq1Impl : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    exact le_trans (Real.log_nonneg hq1Impl) (hqz α)
  have hPowEqLeTrans_38 : sc.T ^ 9 ≤ N := le_trans (pow_le_pow_right₀ coefficientNormInProof (by omega)) cardInProof_125
  set sM : Nat.Primes → ℝ := fun P => min (valuationSubringInProof_6 P) (g.β * sc.T) with valuationSubringMin
  have hLeMinIdentity_3 : ∀ P, 0 ≤ sM P := fun P => le_min (hSqrtEqSqrtNonneg_2 P) (by positivity)
  have hMulEqMinLeRight : ∀ P, sM P ≤ g.β * sc.T := fun P => min_le_right _ _
  have hByIdentity_102 : ∀ α P, s α P ≤ sM P := by
    intro α P
    refine le_min (hOneLeSM α P) ?_
    rcases hs α P with h0 | h0
    · rw [h0]; positivity
    · exact h0.2
  let castAddInProof : (MixedSampleSpace → ∀ α, ZMod (q α)) → w.A.M.F := fun E => w.spanUniv_2 J fun α ω => E ω α
  let tt : Nat.Primes → (MixedSampleSpace → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))) → w.A.M.F := fun P E =>
    normLeBoundedContinuousFunction w.A.toGaussianGeometry (fun α ω => sizeZMod Ω (P : ℕ) α (E ω)) fun α => (s α P).toNNReal
  let γ : Nat.Primes → ℝ := fun P => ∑ α, ((S α).mvPolynomialInProof_4 (hi α) (s α P) P - g.β / (2 * sc.T))
  let ϱ : Nat.Primes → ℝ := fun P => 10 * sM P * Real.sqrt (k * z)
  have hkeyImpl : ∀ P : Nat.Primes, ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (r : (MixedSampleSpace → Θ) → w.A.M.F),
      Eqv r ∧ (∀ G, IsUniformLocal G → (r G).firstMoment = 0) ∧ (P ∈ Ps → ∀ (E : MixedSampleSpace → ∀ α, ZMod (q α))
        (E' : MixedSampleSpace → ∀ α, Fin (v α)) (G : MixedSampleSpace → Θ), IsUniformLocal (pairVariables (pairVariables E E') G) →
        γ P ≤ (w.A.pl P).b (castAddInProof E) ((w.A.pl P).isUnitIffEval (tt P (pairVariables E E') ⊞₂ r G)) ∧
        radius (tt P (pairVariables E E') ⊞₂ r G) ≤ ϱ P ∧ radius (r G) ≤ ϱ P) := by
    intro P
    by_cases hP : P ∈ Ps
    · obtain ⟨Θ, i1Impl, i2Impl, r, hr, hr0, hm⟩ := scaleInProof_5 w sc g hLogBoundEqPow σ cardInProof_130 S hSfLeMul hi xInProof_13 q z hq0Impl hqz hzT J Ω hOneBound_33
        hPowEqLeTrans_59 hPowIdentity_207 P (valuationSubringInProof_126 P hP) (fun α => s α P) (sM P) (fun α => hs α P) (fun α => hByIdentity_102 α P) (hLeMinIdentity_3 P)
        (hMulEqMinLeRight P) v hValuationEqOne_3
      exact ⟨Θ, i1Impl, i2Impl, r, hr, hr0, fun _ E E' G hG => hm (fun α ω => E ω α) (fun α ω => E' ω α) G hG⟩
    · have hP2 : ((⟨2, Nat.prime_two⟩ : Nat.Primes) : ℝ) ≤ sc.T := by
        show ((2 : ℕ) : ℝ) ≤ sc.T
        norm_num
        linarith
      obtain ⟨Θ, i1Impl, i2Impl, r, hr, hr0, -⟩ := scaleInProof_5 w sc g hLogBoundEqPow σ cardInProof_130 S hSfLeMul hi xInProof_13 q z hq0Impl hqz hzT J Ω hOneBound_33
        hPowEqLeTrans_59 hPowIdentity_207 ⟨2, Nat.prime_two⟩ hP2 (fun α => s α P) (sM P) (fun α => hs α P) (fun α => hByIdentity_102 α P)
        (hLeMinIdentity_3 P) (hMulEqMinLeRight P) v hValuationEqOne_3
      exact ⟨Θ, i1Impl, i2Impl, r, hr, hr0, fun h => absurd h hP⟩
  choose Θ fractionRingMvPolynomial_13 iN r hr hr0 hm using hkeyImpl
  let _ : ∀ P, Fintype (Θ P) := fractionRingMvPolynomial_13
  have _ : ∀ P, Nonempty (Θ P) := iN
  let elimInProof_4 : Fin N → MixedSampleSpace → ∀ α, ZMod (q α) := fun i ω α => X (α, i) ω
  let submoduleInProof_680 : Fin N → MixedSampleSpace → ∀ α, Fin (v α) := fun i ω α => Rx (α, i) ω
  let matrixInProof_52 : (∀ k : σ × Fin N, ZMod (q k.1) × Fin (v k.1)) ≃ (Fin N → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))) :=
    { toFun := fun f i => (fun α => (f (α, i)).1, fun α => (f (α, i)).2)
      invFun := fun f k => ((f k.2).1 k.1, (f k.2).2 k.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hUs : IsUniformLocal fun ω i => (elimInProof_4 i ω, submoduleInProof_680 i ω) := ExportDependsOnTheory.submoduleIndep hU matrixInProof_52
  have hUkImpl := (iffCardSubmoduleIndep (E := fun k ω => (X k ω, Rx k ω))).mp hU
  have hBoundedDegreeIdentity : ∀ k, IsUniformLocal (X k) := fun k => ((indepIff (E := X k) (E' := Rx k)).1 (hUkImpl.1 k)).1
  have hnuImpl : ∀ P ∈ Ps, ν.n P = (w.A.pl P).isUnitIffEval (boxSum Finset.univ fun i => tt P (pairVariables (elimInProof_4 i) (submoduleInProof_680 i))) := by
    intro P hP
    rw [hMem_29 P hP]
    congr 1
    refine spanIdentity_69 w hUkImpl.2 _ fun k => ⟨?_, ?_⟩
    · exact ((setoidKer_2 (A := w.A) ((hUkImpl.1 k).1.comp
        fun p : ZMod (q k.1) × Fin (v k.1) => (((p.1).val : ZMod (P : ℕ)), p.1.val / Ω k.1, p.2))).smul _).valueEqZero_6
    · refine (submoduleMatrixIsClosed _).1.smul _ _ ((submoduleMatrix_3 ((hUkImpl.1 k).1.comp
        fun p : ZMod (q k.1) × Fin (v k.1) => (((p.1).val : ZMod (P : ℕ)), p.1.val / Ω k.1, p.2))).mono ?_)
      intro ω ω' e
      simp only [Function.comp, Prod.mk.injEq] at e ⊢
      rw [e.1, e.2]
      exact ⟨rfl, rfl, rfl⟩
  have hArtinLSeriesIdentity_3 : w.spanUniv_2 (fun k : σ × Fin N => J k.1) X = boxSum Finset.univ fun i => castAddInProof (elimInProof_4 i) := by
    refine spanIdentity_69 w hUkImpl.2 _ fun k => ⟨(J k.1).mean (X k) (hBoundedDegreeIdentity k), ?_⟩
    exact ((J k.1).fix (X k) (hBoundedDegreeIdentity k)).mono fun ω ω' e => congrArg Prod.fst e
  have hBj : Eqv castAddInProof := by
    intro g' E hE
    show g' • boxSum Finset.univ _ = boxSum Finset.univ _
    rw [spanIdentity_2]
    congr 1
    funext α
    rw [(J α).eqv g' (fun ω => E ω α) ((iffCardSubmoduleIndep (E := fun α ω => E ω α)).mp hE |>.1 α)]
    rfl
  have castAddInProof_8 : ∀ E, IsUniformLocal E → (castAddInProof E).firstMoment = 0 := fun E hE =>
    w.spanEqZero_5 Finset.univ _ fun α _ => (J α).mean _ ((iffCardSubmoduleIndep (E := fun α ω => E ω α)).mp hE |>.1 α)
  have hδ : (0 : ℝ) < 1 / (N * sc.T ^ 5) := by positivity
  have hδ1 : 1 / ((N : ℝ) * sc.T ^ 5) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ sc.T ^ 5 := one_le_pow₀ coefficientNormInProof
    nlinarith
  obtain ⟨y, hy1, hy2, hy3Impl⟩ := ncardCard w (hxDistIdentity_2 w) Θ Ps castAddInProof hBj castAddInProof_8 (R := R) (D := D) (ε' := ε * √k)
    (ζ := 2 * √sc.T * k) (δ := 1 / (N * sc.T ^ 5)) hR1 hδ hδ1 (fun E hE => scInProof_7 (fun α ω => E ω α) hE)
    (fun E hE => cardBound_17 w sc J (fun α ω => E ω α) hE) tt (fun P => zModGtSizeZMod w.A Ω P _)
    (fun P E hE => sizeZModGt_2 w.A Ω P _ hE) r hr hr0 γ ϱ (fun P hP E E' G hG => (hm P hP E E' G hG).1)
    (fun P hP E E' G hG => (hm P hP E E' G hG).2) hLogEqDivLeSelf elimInProof_4 submoduleInProof_680 hUs ν hνs hnuImpl
  obtain ⟨m1, prodEqMul, maxLeMaxRightMap, modelInProof⟩ := addLeLog_3 (N := N) (R := R) (T := sc.T) (β := g.β) (G := sc.G) (k := k)
    (ε := ε) (δ := 1 / (N * sc.T ^ 5)) hN1 hR1 hTBound_2 hExpLeMul_5 hk1Impl hε0 rfl
  have hRangeEqOneLePow : ((N : ℝ) * R * sc.T) ^ 12 ≤ ((N : ℝ) * R * sc.T) ^ max c₀ 12 := pow_le_pow_right₀ hMulEqBy_46 hMaxEqLeMaxRight_4
  have hpow2 : ((N : ℝ) * R * sc.T * Real.log (g.β * sc.G)) ^ 12 ≤
      ((N : ℝ) * R * sc.T * Real.log (g.β * sc.G)) ^ max c₀ 12 := pow_le_pow_right₀ hLogEqOneLeMulOfOneLeOfOneLe hMaxEqLeMaxRight_4
  have hMaxEqPowNonneg : 0 ≤ ((N : ℝ) * R * sc.T) ^ max c₀ 12 := pow_nonneg (by linarith) _
  have hper : ∀ P ∈ Ps, (N : ℝ) * (Real.log P * ∑ α, ((S α).mvPolynomialInProof_4 (hi α) (s α P) P - g.β / sc.T -
      100 * ε * valuationSubringInProof_6 P * Real.sqrt z)) ≤ Real.log P * (N * (γ P - ε * √k * ϱ P) -
        (√N * (2 * √sc.T * k + ε * √k) + 16 * N ^ 2 * (1 / (N * sc.T ^ 5))) * ϱ P) := by
    intro P _
    have differentiableOnEqExp : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have hnum := algebraMapBound_2 (T := sc.T) (N := N) (k := k) (z := z) (ε := ε) (β := g.β)
      (ζ := 2 * √sc.T * k) (valuationSubringInProof_6 := valuationSubringInProof_6 P) (δ := 1 / (N * sc.T ^ 5)) hTBound_2 hk1Impl cardInProof_130 hz0Impl hzT hε0 hSubMemPow hPowEqLeTrans_38 hMulMemO
      (by positivity) le_rfl (hSqrtEqSqrtNonneg_2 P) rfl
    have e1 : ∑ α, ((S α).mvPolynomialInProof_4 (hi α) (s α P) P - g.β / sc.T - 100 * ε * valuationSubringInProof_6 P * Real.sqrt z) =
        ∑ α, (S α).mvPolynomialInProof_4 (hi α) (s α P) P - k * (g.β / sc.T) - k * (100 * ε * valuationSubringInProof_6 P * Real.sqrt z) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
    have e2 : γ P = ∑ α, (S α).mvPolynomialInProof_4 (hi α) (s α P) P - k * (g.β / (2 * sc.T)) := by
      simp only [γ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
    have e3Impl : ϱ P = 10 * min (valuationSubringInProof_6 P) (g.β * sc.T) * √(k * z) := rfl
    rw [e1, e2, e3Impl]
    have hinImpl : (N : ℝ) * (∑ α, (S α).mvPolynomialInProof_4 (hi α) (s α P) P - k * (g.β / sc.T) -
        k * (100 * ε * valuationSubringInProof_6 P * Real.sqrt z)) ≤ N * (∑ α, (S α).mvPolynomialInProof_4 (hi α) (s α P) P -
          k * (g.β / (2 * sc.T)) - ε * √k * (10 * min (valuationSubringInProof_6 P) (g.β * sc.T) * √(k * z))) -
        (√N * (2 * √sc.T * k + ε * √k) + 16 * N ^ 2 * (1 / (N * sc.T ^ 5))) *
          (10 * min (valuationSubringInProof_6 P) (g.β * sc.T) * √(k * z)) := by
      have e4 : (N : ℝ) * k * g.β / (2 * sc.T) = N * (k * (g.β / (2 * sc.T))) := by ring
      have e5 : (N : ℝ) * k * (g.β / sc.T + 100 * ε * valuationSubringInProof_6 P * √z) =
          N * (k * (g.β / sc.T)) + N * (k * (100 * ε * valuationSubringInProof_6 P * √z)) := by ring
      have e6 : (N : ℝ) * (ε * √k) * (10 * min (valuationSubringInProof_6 P) (g.β * sc.T) * √(k * z)) =
          N * (ε * √k * (10 * min (valuationSubringInProof_6 P) (g.β * sc.T) * √(k * z))) := by ring
      linarith
    calc (N : ℝ) * (Real.log P * (∑ α, (S α).mvPolynomialInProof_4 (hi α) (s α P) P - k * (g.β / sc.T) -
          k * (100 * ε * valuationSubringInProof_6 P * Real.sqrt z)))
        = Real.log P * ((N : ℝ) * (∑ α, (S α).mvPolynomialInProof_4 (hi α) (s α P) P - k * (g.β / sc.T) -
          k * (100 * ε * valuationSubringInProof_6 P * Real.sqrt z))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinImpl differentiableOnEqExp
  have hsum := Finset.sum_le_sum hper
  rw [← Finset.mul_sum] at hsum
  refine ⟨y, hy1.mono (m1.trans hRangeEqOneLePow) (by linarith), ?_, ?_⟩
  · rw [hArtinLSeriesIdentity_3]
    exact hy2.trans modelInProof
  · linarith

end ZeroFreeHalfPlane
