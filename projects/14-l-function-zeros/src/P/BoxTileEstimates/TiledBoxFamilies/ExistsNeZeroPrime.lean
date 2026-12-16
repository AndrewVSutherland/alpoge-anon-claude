module
public import P.BoxTileEstimates.TiledBoxFamilies.TilesLeOne
public import P.BoxTileEstimates.RationalApproximation.MatrixBound
public import P.EntropyEstimates.ScaleWindowEstimates.ExistsPrimeExp
public import P.GaloisPrimeEstimates.ScaleParameters.ExistsNeZeroMeasurableCondition
public import P.GaloisPrimeEstimates.ScaleParameters.SpanUniv
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.DistBound
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixEqZero
public import P.GaloisPrimeEstimates.PrimeFamilies.ValueEqZero

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.BoxDepthTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates

private theorem memIocSuccLeOfLt {g : TendstoFinsetSumCondition} (hβ : 0 ≤ g.β) {i j : ℕ} (hij : i < j) {μ : ℝ}
    (hi : μ ∈ g.tendstoGtElimDistinct i) (hj : μ ∈ g.tendstoGtElimDistinct j) : False := by
  unfold TendstoFinsetSumCondition.tendstoGtElimDistinct at hi hj
  obtain ⟨hi1, hi2Impl⟩ := hi
  obtain ⟨hj1, hj2⟩ := hj
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  rcases le_or_gt 0 g.η with hη | hη
  · have h1 : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((j : ℝ) * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hij' hη)
    have h2 := mul_le_mul_of_nonneg_left h1 hβ
    linarith
  · have h1 : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((i : ℝ) * g.η) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h2 := mul_le_mul_of_nonneg_left h1 hβ
    linarith

private theorem iEqJ_2 {g : TendstoFinsetSumCondition} (hβ : 0 ≤ g.β) {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.tendstoGtElimDistinct i)
    (hj : μ ∈ g.tendstoGtElimDistinct j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (memIocSuccLeOfLt hβ h hi hj).elim
  · exact h
  · exact (memIocSuccLeOfLt hβ h hj hi).elim

private theorem icoIff {g : TendstoFinsetSumCondition} (hβ : 0 ≤ g.β) {l L i : ℕ} {μ : ℝ} (hμ : μ ∈ g.tendstoGtElimDistinct i) :
    μ ∈ (⋃ k ∈ Finset.Ico l (l + L), g.tendstoGtElimDistinct k) ↔ i ∈ Finset.Ico l (l + L) := by
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨k, hk, hk'⟩
    rwa [iEqJ_2 hβ hμ hk']
  · intro h
    exact ⟨i, h, hμ⟩

private theorem unfoldIco {g : TendstoFinsetSumCondition} (hβ : 0 ≤ g.β) {m l L : ℕ} (hK : l + L ≤ g.K) :
    g.LamCondition (icoInProof_6 g m l L) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · unfold icoInProof_6 ZeroFreeHalfPlane.elimEqMatrix
    split_ifs
    · by_cases h : i ∈ Finset.Ico l (l + L)
      · rw [Set.indicator_of_mem ((icoIff hβ hμ).2 h), Set.indicator_of_mem ((icoIff hβ hμ').2 h)]
        simp only [Pi.one_apply]
      · rw [Set.indicator_of_notMem (fun h' => h ((icoIff hβ hμ).1 h')),
          Set.indicator_of_notMem (fun h' => h ((icoIff hβ hμ').1 h'))]
    · rfl
  · unfold icoInProof_6 ZeroFreeHalfPlane.elimEqMatrix
    split_ifs
    · apply Set.indicator_of_notMem
      simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
      intro k hk hk'
      exact hμ k (by have := (Finset.mem_Ico.1 hk).2; omega) hk'
    · rfl

private theorem icoInProof_10 {g : TendstoFinsetSumCondition} {m l L : ℕ} :
    ∀ j μ, icoInProof_6 g m l L j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.tendstoGtElimDistinct i := by
  intro j μ h
  unfold icoInProof_6 ZeroFreeHalfPlane.elimEqMatrix at h
  split_ifs at h
  · by_contra hc
    apply h
    apply Set.indicator_of_notMem
    simp only [Set.mem_iUnion, exists_prop]
    exact hc
  · exact absurd rfl h

private theorem measurableSetMemIco (g : TendstoFinsetSumCondition) (l L : ℕ) :
    MeasurableSet (⋃ i ∈ Finset.Ico l (l + L), g.tendstoGtElimDistinct i) :=
  Finset.measurableSet_biUnion _ fun i _ => by unfold TendstoFinsetSumCondition.tendstoGtElimDistinct; exact measurableSet_Ioc

private theorem coefficientNormOneLePow_2 {c k j : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} (hW : SubringOrderExponentTestData c sc g sc.T) (hk : 1 ≤ k)
    (hkj : k * j ≤ c) : SubringOrderExponentTestData j sc g (sc.T ^ k) := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hAddBound_15 : (1 : ℝ) ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hW.2.2.1
  have hTT : sc.T ≤ sc.T ^ k := le_self_pow₀ coefficientNormInProof (by omega)
  have hpowImpl : (sc.T ^ k) ^ j ≤ sc.T ^ c := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ coefficientNormInProof hkj
  have hb : (g.β * sc.T ^ k) ^ j ≤ (g.β * sc.T) ^ c := by
    have h1 : g.β * sc.T ^ k ≤ (g.β * sc.T) ^ k := by
      rw [mul_pow]
      gcongr
      exact le_self_pow₀ hAddBound_15 (by omega)
    calc (g.β * sc.T ^ k) ^ j ≤ ((g.β * sc.T) ^ k) ^ j := by
          gcongr
      _ = (g.β * sc.T) ^ (k * j) := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof) hkj
  obtain ⟨h1, h2, h3, h4, h5, h6Impl, h7, h8Impl⟩ := hW
  refine ⟨h1.trans hTT, h2.trans hTT, hpowImpl.trans h3, hb.trans h4, hb.trans h5, h6Impl, fun P hP => ?_, h8Impl⟩
  obtain ⟨hl, hr⟩ := h7 P hP
  refine ⟨hl, hr.trans ?_⟩
  have : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ k) ^ j)⁻¹ := inv_anti₀ (by positivity) hpowImpl
  gcongr

private theorem spanIdentity_156 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {B' : MixedSampleSpace → Box Q} (hB : IsUniformLocal B') :
    entropyFiltration w.A.toGaussianGeometry B' = boxSum Finset.univ fun α => entropyFiltration w.A.toGaussianGeometry fun o => B' o α := by
  obtain ⟨hU, hI⟩ := (iffCardSubmoduleIndep (E := fun α o => B' o α)).1 hB
  have h := singleIdentity_15 w.A.toGaussianGeometry ⟨(2 : ℚ), by norm_num, by norm_num⟩ hI (fun α => (hU α).1)
    (e := id) Function.injective_id
  refine h.trans ?_
  unfold ZeroFreeHalfPlane.normLeBoundedContinuousFunction
  refine spanIdentity fun α _ => ?_
  simp [Finset.sum_apply, Pi.single_apply]

theorem existsNeZeroPrime (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)],
      q₀.Prime → (q₀ : ℝ) ≤ sc.T → l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) → m ≤ sc.n →
      (∀ α, (q₀ : ℝ) ^ m * sc.T ^ c ≤ N α) → (∀ α, (N α : ℝ) * sc.T ^ c ≤ Q α) →
      (∀ α, Real.log (Q α) ≤ sc.T / 100) → (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Q α) →
      (Fintype.card σ : ℝ) ≤ 2 →
    ∀ (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N), IsUniformLocal (pairVariables B' Z) →
    ∀ (x : w.A.M.F) (δ : ℝ), 0 ≤ δ →
      sc.ω.EvalGtNcardCondition (1 / 4) (fun P =>
        ∀ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal (fun ω α => E α ω) →
          (∀ α, eventProbability (fun ω => E α ω ≠ submoduleInProof_2 _ (lieLeNorm fun o => zMod_2 (B' o) (Z o) α) ω) ≤ sc.τ) →
          conePairing (w.A.reduceFiltration P x) (entropyFiltration (w.A.res P) B') ≤
            conePairing (boxSum Finset.univ fun α => w.coneImpl P sc.n (icoInProof_6 g m l L) (E α)) (entropyFiltration (w.A.res P) B') + δ) →
      conePairing x (entropyFiltration w.A.toGaussianGeometry B') ≤ (sc.T ^ c₁)⁻¹ + δ := by
  obtain ⟨cf, submoduleZMod_126⟩ := ArtinLSeries.MatrixDimDimData.existsPrimeExp hS (c₁ + 1)
  obtain ⟨cF, sinInProof_4⟩ := existsNeZeroMeasurableCondition_2 hS
  refine ⟨(c₁ + 10 + cf) * (cF + 1) + 10, ?_⟩
  intro c hc w sc g hR hG σ _ _ m l L q₀ N Q _ _ hq₀ hMulLeMulOfNonnegLeftIdentity_3 hK hexpImpl hm hLogBound_45 polynomialCondition_12 hLogLePow_12 hMulIdentity_19 hcard B' Z hU x δ hδ hP
  have hc1 : c₁ + 10 + cf ≤ c := by nlinarith
  have hc2Impl : (c₁ + 10 + cf) * cF ≤ c := by nlinarith
  have hc3 : 10 ≤ c := by omega
  have hcf : cf ≤ c := by omega
  have hT := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hR' := hR
  obtain ⟨⟨he, hArithmeticActionMemSubmodule⟩, hW⟩ := hR'
  have hAddBound_15 : (1 : ℝ) ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hW.2.2.1
  have hBaseIdentity_4 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  obtain ⟨P₀, hP₀⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w)
    (by rw [sc.ω.expLeAdd]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.existsComputableEffectiveCase P₀ hP₀).2
  have hSqrtBound_2 : 0 ≤ sc.Y ^ sc.n := pow_nonneg hY _
  have hAevalGtElim : ∀ α, (0 : ℝ) < Q α := fun α => by
    have := NeZero.ne (Q α)
    positivity
  have hpc : (0 : ℝ) < sc.T ^ (c₁ + 10 + cf) := by positivity
  have hee' : sc.e ≤ (sc.T ^ (c₁ + 10 + cf))⁻¹ :=
    he.trans (inv_anti₀ hpc (pow_le_pow_right₀ coefficientNormInProof hc1))
  have hEPos : 0 < (sc.T ^ (c₁ + 10 + cf))⁻¹ := inv_pos.2 hpc
  have hLtSuccIffIdentity_2 : (sc.T ^ (c₁ + 10 + cf))⁻¹ ≤ 1 / sc.T := by
    rw [one_div]
    exact inv_anti₀ hT0Impl (le_self_pow₀ coefficientNormInProof (by omega))
  have hLe_54 : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one hT0Impl]
      have := sc.addLeLog
      have : 1 / sc.T ≤ 1 := by rw [div_le_one hT0Impl]; exact coefficientNormInProof
      linarith
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg sc.valuePos.le hT0Impl.le
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.hPowBound_2
      _ ≤ sc.e / sc.T := pow_le_of_le_one h0 h1 (by norm_num)
      _ ≤ sc.e := div_le_self sc.valuePos.le coefficientNormInProof
  have hAddEqLeTrans : sc.τ ≤ ((sc.e / sc.T) ^ 4) := sc.hPowBound_2
  have hτ' : sc.τ ≤ ((sc.T ^ (c₁ + 10 + cf))⁻¹ / sc.T) ^ 4 :=
    hAddEqLeTrans.trans (pow_le_pow_left₀ (div_nonneg sc.valuePos.le hT0Impl.le)
      (div_le_div_of_nonneg_right hee' hT0Impl.le) 4)
  have hG0Impl : 0 ≤ sc.G := by linarith [sc.maxBound]
  have hValueNonneg_27 : (sc.G / (sc.T ^ (c₁ + 10 + cf))⁻¹) ^ 20 ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_left₀ (div_nonneg hG0Impl hEPos.le)
      (div_le_div_of_nonneg_left hG0Impl sc.valuePos hee') 20) sc.hPowBound
  let sc' : UltrafilterTendstoAtTopRepData := ⟨sc.ω, sc.n, sc.T, (sc.T ^ (c₁ + 10 + cf))⁻¹, sc.τ, sc.G, sc.lo, sc.Y, sc.existsComputableEffectiveCase,
    sc.nBound, sc.hLogLeT, sc.tEqLeSelfPowLe, sc.maxBound, hEPos, hLtSuccIffIdentity_2, sc.valuePos_2, hτ', hValueNonneg_27⟩
  have hbT : (g.β * sc.T ^ (c₁ + 10 + cf)) ^ cF ≤ (g.β * sc.T) ^ c := by
    have h1 : g.β * sc.T ^ (c₁ + 10 + cf) ≤ (g.β * sc.T) ^ (c₁ + 10 + cf) := by
      rw [mul_pow]
      gcongr
      exact le_self_pow₀ hAddBound_15 (by omega)
    calc (g.β * sc.T ^ (c₁ + 10 + cf)) ^ cF ≤ ((g.β * sc.T) ^ (c₁ + 10 + cf)) ^ cF := by
          gcongr
      _ = (g.β * sc.T) ^ ((c₁ + 10 + cf) * cF) := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_right₀ hBaseIdentity_4 hc2Impl
  have hIsSaturatedIdentity : MeasurableCondition sc.n (icoInProof_6 g m l L) := measurableConditionCone hm (measurableSetMemIco g l L)
  have hon : g.LamCondition (icoInProof_6 g m l L) := unfoldIco (by linarith) hK
  have hle1 : ∀ j μ, icoInProof_6 g m l L j μ ≤ 1 := fun j μ => oneBound_49 _ _ _ _
  have hJImpl : ∀ α, Nonempty (w.AtTopMeasureCondition sc' (Q α) (icoInProof_6 g m l L)) := fun α => by
    refine sinInProof_4 w sc' g (sc.T ^ (c₁ + 10 + cf)) (le_self_pow₀ coefficientNormInProof (by omega)) le_rfl
      (coefficientNormOneLePow_2 hW (by omega) hc2Impl) (hbT.trans hG) ?_ hArithmeticActionMemSubmodule _ (Q α) hIsSaturatedIdentity hon hle1 ?_ ?_
    · have h1 : sc.e ≤ ((sc.T ^ (c₁ + 10 + cf)) ^ cF)⁻¹ := by
        refine he.trans (inv_anti₀ (by positivity) ?_)
        rw [← pow_mul]
        exact pow_le_pow_right₀ coefficientNormInProof hc2Impl
      exact hLe_54.trans h1
    · exact (mul_le_mul_of_nonneg_left hbT hSqrtBound_2).trans (hMulIdentity_19 α)
    · rw [← Real.exp_log (hAevalGtElim α)]
      exact Real.exp_le_exp.2 (by linarith [hLogLePow_12 α])
  let J : ∀ α, w.AtTopMeasureCondition sc' (Q α) (icoInProof_6 g m l L) := fun α => (hJImpl α).some
  have hUp : IsUniformLocal fun ω α => (B' ω α, Z ω α) :=
    hU.comp (uniqueApplySymmApply (Equiv.arrowProdEquivProdArrow σ (fun α => ZMod (Q α)) (fun α => ZMod (N α))).symm)
  obtain ⟨hPowLeQ_3, overIndep_2⟩ := (iffCardSubmoduleIndep (E := fun α ω => (B' ω α, Z ω α))).1 hUp
  have hArg : ∀ α, IsUniformLocal (pairVariables (fun o => B' o α) (fun o => Z o α)) := hPowLeQ_3
  have hCells : ∀ α, IsUniformLocal fun o => B' o α := fun α => (indepIff.1 (hArg α)).1
  have hXLeExp : ∀ α, IsUniformLocal fun o => zMod_2 (B' o) (Z o) α := fun α => by
    obtain ⟨h1, -, h3⟩ := indepIff.1 (hArg α)
    exact (Indep.mvPolynomialDvdAeval h1 h3 fun d => Equiv.addRight ((d.val : ZMod (Q α)))).1
  have hfunImpl : ∀ α, IsDeterminedBy (fun o => zMod_2 (B' o) (Z o) α) (fun ω => (B' ω α, Z ω α)) := fun α ω ω' h => by
    have h1 : B' ω α = B' ω' α := congrArg Prod.fst h
    have h2 : Z ω α = Z ω' α := congrArg Prod.snd h
    simp only [zMod_2, h1, h2]
  have hCardNeZero : IsUniformLocal fun ω α => zMod_2 (B' ω) (Z ω) α := dependsOnLocGt hUp hfunImpl hXLeExp
  have hLoc : Loc B' := (indepIff.1 hU).1.1
  have hHV : H B' ≤ sc.T := by
    have hc0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    calc H B' ≤ Real.log (Fintype.card (Box Q)) := ZeroFreeHalfPlane.logBound_3 hLoc
      _ = ∑ α, Real.log (Q α) := by
          rw [Fintype.card_pi]
          push_cast
          simp only [ZMod.card]
          exact Real.log_prod fun α _ => (hAevalGtElim α).ne'
      _ ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hLogLePow_12 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ 2 * (sc.T / 100) := by gcongr
      _ ≤ sc.T := by linarith
  have hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc'.Y ^ sc'.n / Q α) ≤ sc'.τ / 4 := fun α => by
    show (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q α) ≤ sc.τ / 4
    have hD : (0 : ℝ) < (g.β * sc.T) ^ c := by positivity
    have hD1 : 100 * g.β ≤ (g.β * sc.T) ^ c := by
      calc 100 * g.β ≤ g.β * sc.T := by nlinarith
        _ = (g.β * sc.T) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hBaseIdentity_4 (by omega)
    have h1 : 10 * sc.Y ^ sc.n / Q α ≤ 10 / (g.β * sc.T) ^ c := by
      rw [div_le_div_iff₀ (hAevalGtElim α) hD]
      nlinarith [hMulIdentity_19 α]
    have h2 : 10 / (g.β * sc.T) ^ c ≤ g.β⁻¹ / 10 := by
      have hb0Impl : (0 : ℝ) < g.β := by linarith
      calc 10 / (g.β * sc.T) ^ c ≤ 10 / (100 * g.β) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hD1
        _ = g.β⁻¹ / 10 := by field_simp; norm_num
    have hc0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    calc (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q α) ≤ Fintype.card σ * (10 / (g.β * sc.T) ^ c) :=
          mul_le_mul_of_nonneg_left h1 hc0
      _ ≤ 2 * (10 / (g.β * sc.T) ^ c) := by gcongr
      _ ≤ 2 * (g.β⁻¹ / 10) := by gcongr
      _ ≤ sc.τ / 4 := by
          have : 0 ≤ g.β⁻¹ := inv_nonneg.2 (by linarith)
          linarith
  have hCardEqBy_26 : 10 * (Fintype.card σ : ℝ) ≤ sc'.T := by
    show 10 * (Fintype.card σ : ℝ) ≤ sc.T
    linarith
  have key := ArtinLSeries.MatrixDimDimData.matrixBound_107 w (sc := sc') (q := Q) (s := fun _ => icoInProof_6 g m l L) J
    (B := fun α ω => zMod_2 (B' ω) (Z ω) α) hCardNeZero hq hCardEqBy_26 hLoc hHV x zero_le_one hδ
    (by simp only [one_mul]; exact hP)
  have hfα : ∀ α, conePairing ((J α).Y fun o => zMod_2 (B' o) (Z o) α) (entropyFiltration w.A.toGaussianGeometry fun o => B' o α) ≤
      (sc.T ^ (c₁ + 1))⁻¹ := fun α => by
    have heq : (fun o => zMod_2 (B' o) (Z o) α) = mvPolynomialPolynomial_2 (fun o => B' o α) (lieLeNorm fun o => Z o α) := by
      funext o
      simp [zMod_2, mvPolynomialPolynomial_2, lieLeNorm]
    rw [heq]
    have invLeInv : ParWidthFactorialBoundTestData cf sc' g :=
      ⟨⟨inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega)), hArithmeticActionMemSubmodule⟩, SubringOrderExponentTestData.oneLePowOneLeMulOfOneLeOfOneLe hW coefficientNormInProof hcf⟩
    refine submoduleZMod_126 w sc' g invLeInv ((pow_le_pow_right₀ hBaseIdentity_4 hcf).trans hG) q₀ hq₀ hMulLeMulOfNonnegLeftIdentity_3 l L hK hexpImpl _ m hm
        (measurableConditionCone le_rfl (measurableSetMemIco g l L)) hle1 hon icoInProof_10 (N α) ?_ (Q α) ?_ ?_ (J α) _ _
        (hArg α)
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof hcf) (by positivity)) (hLogBound_45 α)
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by omega)) (Nat.cast_nonneg _))
        (polynomialCondition_12 α)
    · linarith [hLogLePow_12 α]
  have padicNormInProof : IsUniformLocal B' := (indepIff.1 hU).1
  have hArtinLSeriesIdentity_3 : conePairing (w.spanUniv_2 J fun α ω => zMod_2 (B' ω) (Z ω) α) (entropyFiltration w.A.toGaussianGeometry B') ≤
      Fintype.card σ * (sc.T ^ (c₁ + 1))⁻¹ := by
    have hx : ∀ α, ((J α).Y fun o => zMod_2 (B' o) (Z o) α).firstMoment = 0 ∧
        IsFixedByStabilizer (fun ω => (B' ω α, Z ω α)) ((J α).Y fun o => zMod_2 (B' o) (Z o) α) := fun α =>
      ⟨(J α).toNeZeroSubmoduleZModDigitsData.mean _ (hXLeExp α), ((J α).toNeZeroSubmoduleZModDigitsData.fix _ (hXLeExp α)).mono (hfunImpl α)⟩
    have hy : ∀ α, (entropyFiltration w.A.toGaussianGeometry fun o => B' o α).firstMoment = 0 ∧
        IsFixedByStabilizer (fun ω => (B' ω α, Z ω α)) (entropyFiltration w.A.toGaussianGeometry fun o => B' o α) := fun α =>
      ⟨ZeroFreeHalfPlane.valueEqZero_44 _ (hCells α).1, (submoduleMatrix_3 (hCells α).1).mono fun ω ω' h => congrArg Prod.fst h⟩
    have hreg := (ZeroFreeHalfPlane.zMod_8 overIndep_2 hx hy).2.2
    show conePairing (boxSum Finset.univ fun α => (J α).Y fun o => zMod_2 (B' o) (Z o) α) (entropyFiltration w.A.toGaussianGeometry B') ≤ _
    rw [spanIdentity_156 (w := w) padicNormInProof, hreg]
    calc ∑ α, conePairing ((J α).Y fun o => zMod_2 (B' o) (Z o) α) (entropyFiltration w.A.toGaussianGeometry fun o => B' o α)
        ≤ ∑ _α : σ, (sc.T ^ (c₁ + 1))⁻¹ := Finset.sum_le_sum fun α _ => hfα α
      _ = _ := by simp
  have hu : 0 < (sc.T ^ c₁)⁻¹ := by positivity
  have hA : (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ / 100 := by
    rw [pow_succ, mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hT) hu.le
  have hB : (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T ≤ (sc.T ^ c₁)⁻¹ / 10000 := by
    have h1 : (sc.T ^ (c₁ + 10 + cf))⁻¹ ≤ (sc.T ^ (c₁ + 3))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega))
    have h2 : (sc.T ^ (c₁ + 3))⁻¹ * sc.T = (sc.T ^ c₁)⁻¹ / sc.T ^ 2 := by
      field_simp
      ring
    have h3 : (sc.T ^ c₁)⁻¹ / sc.T ^ 2 ≤ (sc.T ^ c₁)⁻¹ / 10000 :=
      div_le_div_of_nonneg_left hu.le (by norm_num) (by nlinarith)
    calc (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T ≤ (sc.T ^ (c₁ + 3))⁻¹ * sc.T :=
          mul_le_mul_of_nonneg_right h1 hT0Impl.le
      _ = _ := h2
      _ ≤ _ := h3
  have hc0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hMatrixBound_20 : 1 * conePairing (w.spanUniv_2 J fun α ω => zMod_2 (B' ω) (Z ω) α) (entropyFiltration w.A.toGaussianGeometry B') ≤
      2 * ((sc.T ^ c₁)⁻¹ / 100) := by
    rw [one_mul]
    refine hArtinLSeriesIdentity_3.trans ?_
    have h0 : (0 : ℝ) ≤ (sc.T ^ (c₁ + 1))⁻¹ := by positivity
    calc (Fintype.card σ : ℝ) * (sc.T ^ (c₁ + 1))⁻¹ ≤ 2 * (sc.T ^ (c₁ + 1))⁻¹ := by gcongr
      _ ≤ 2 * ((sc.T ^ c₁)⁻¹ / 100) := by gcongr
  have hErrBound : 1000 * 1 * sc'.e * sc'.T * Fintype.card σ ≤ 1000 * ((sc.T ^ c₁)⁻¹ / 10000) * 2 := by
    show 1000 * 1 * (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T * Fintype.card σ ≤ _
    have h0 : 0 ≤ (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T := by positivity
    calc 1000 * 1 * (sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T * Fintype.card σ =
          1000 * ((sc.T ^ (c₁ + 10 + cf))⁻¹ * sc.T) * Fintype.card σ := by ring
      _ ≤ 1000 * ((sc.T ^ c₁)⁻¹ / 10000) * 2 := by gcongr
  refine key.trans ((add_le_add (add_le_add hMatrixBound_20 (le_refl δ)) hErrBound).trans ?_)
  linarith

end ArtinLSeries.BoxTileEstimates.BoxDepthTheory
