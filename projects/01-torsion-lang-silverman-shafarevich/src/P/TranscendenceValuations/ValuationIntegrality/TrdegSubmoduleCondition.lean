import P.TranscendenceValuations.ValuationIntegrality.OverValuation
import P.TranscendenceValuations.TrdegIntermediateFields.TyMvPowerSeries
import P.TranscendenceValuations.SeparableDerivations.Step2
set_option autoImplicit false

noncomputable section
namespace UniformPoints.TowLtSuccSelfTheory
open UniformBounds
section
open IntermediateField Submodule Set Filter Module MvPowerSeries UniformBounds.EssFiniteTypeIffFgTopIffTheory
def TrdegSubmoduleCondition (n₀ c : ℕ) : Prop := CharZeroCondition_5 fun k K _ _ _ => IntermediateFieldCharZeroCondition k K → NumberFieldHeightOneSpectrum k K → ∀ n ≤ n₀, Algebra.trdeg k K = (n : ℕ) → ∀ (U B : Submodule k K) b i, U.FG → B.FG → B ≠ ⊥ → AdjoinDerivationCondition k (B : Set K) →
  0 < b → 0 < i → b ^ n < finrank k U → ∃ F : IntermediateField k K, F ≠ ⊥ ∧ NumberFieldHeightOneSpectrum F K ∧ ∃ j > 0, ∃ N, Box k F (((U ^ i * B) ^ j :) : Set K) N ∧ b * i * j ≤ c * N
theorem powBoundCastInjective (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (aevalIdentity_6 : UniformBounds.AlgebrCondition) (ptsLeDetIdentity : UniformBounds.SubmoduleTrdegCondition) (uniformBoundsArtinLSeries : UniformBounds.ArtinLSeriesImpl) (ord : UniformBounds.BasisIntermediateFieldCondition) (completionIdentity : UniformBounds.OrderIntermediateFieldCondition) (isAlgebraicIff_2 : UniformBounds.MatrixZModCondition_3) (cn : UniformBounds.MvPowerSeriesOrderCondition) (n₀ : ℕ) : TrdegSubmoduleCondition n₀ (2 ^ n₀ * (3 * n₀ * (2 * isNonarchimedeanFactorial n₀))) := by
  intro k K _ _ _ _ f aMemIntermediateField n hn aevalLeMul U B b i fU specInProof_3 powBoundInProof_14 gBImpl b0Impl i0 hb
  obtain ⟨n', t, ht, e⟩ := isTranscendenceBasisEqQ f
  obtain rfl : n' = n := Nat.cast_injective (e.symm.trans aevalLeMul)
  obtain ⟨D, hD, -⟩ := (vEqZero k K f _ t ht).1
  obtain ⟨τ, ty⟩ := (aevalIdentity_6.1 k K f _ t D hD).1
  obtain ⟨s, ms, s0, hMap_291⟩ := (ord k K aMemIntermediateField _ t D τ U ty fU).1 b hb
  obtain ⟨β, depInProof_7, hValuePos_27⟩ := B.exists_mem_ne_zero_of_ne_bot powBoundInProof_14
  have instIsUltrametricDistMatrix : U ^ i ≠ ⊥ := pow_ne_zero i fun z : U = ⊥ => by
    rw [z, _root_.finrank_bot] at hb
    exact Nat.not_lt_zero _ hb
  have nV : U ^ i * B ≠ ⊥ := mul_ne_zero instIsUltrametricDistMatrix powBoundInProof_14
  have fVImpl := (fU.pow i).mul specInProof_3
  obtain ⟨j, j0Impl, a, ha, cp, hs⟩ := (ord k K aMemIntermediateField _ t D τ _ ty fVImpl).2.2 (b * i) (Nat.mul_pos b0Impl i0) (2 ^ n') (by positivity) ⟨s ^ i * C β, mulMembership_3 (powMembership_7 ms i) (mvPowerSeriesMem depInProof_7),
    mul_ne_zero (pow_ne_zero i s0) fun z => hValuePos_27 (by simpa using congrArg constantCoeff z), by
      refine le_trans ?_ (((le_order_pow i).trans le_self_add).trans le_order_mul)
      rw [Nat.cast_mul, mul_comm, ← nsmul_eq_mul]
      exact nsmul_le_nsmul_right hMap_291 i⟩
  have a0 : 0 < a := Nat.pos_of_mul_pos_left ((Nat.mul_pos (Nat.mul_pos b0Impl i0) j0Impl).trans_le ha)
  obtain ⟨F, hLamEqLamSubmodule, equivFinInProof, hF⟩ := completionIdentity k K aMemIntermediateField _ t D τ _ ty (fVImpl.pow j) a a0 hs
  have submoduleZMod_2 : IntermediateFieldCharZeroCondition k F := fg_top_iff.2 (essFiniteType_iff.2 (GT.PolynomialAevalOfTranscendentalTheory.essFiniteTypeIffIntermediateField le_top f))
  obtain ⟨q, t', ht', e'⟩ := isTranscendenceBasisEqQ submoduleZMod_2
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := q) (by
    rintro rfl
    exact hLamEqLamSubmodule (bot_unique fun x m => aMemIntermediateField x ((ht'.isEmpty_iff_isAlgebraic.1 inferInstance).isAlgebraic (⟨x, m⟩ : F)).algebraMap))
  obtain ⟨D', hD', -⟩ := (vEqZero k F submoduleZMod_2 _ t' ht').1
  obtain ⟨τ', ty'⟩ := (aevalIdentity_6.1 k F submoduleZMod_2 _ t' D' hD').1
  have ad : Algebra.trdeg k F + Algebra.trdeg F K ≤ n₀ := ((trdeg_add_eq k F).trans aevalLeMul).le.trans (Nat.cast_le.2 hn)
  obtain ⟨j', p', N, powBoundCastInjective, l⟩ := low ptsLeDetIdentity uniformBoundsArtinLSeries isAlgebraicIff_2 cn f aMemIntermediateField ty' hn (Nat.cast_le.1 (e'.ge.trans (le_self_add.trans ad))) (le_add_self.trans ad) (fVImpl.pow j) (pow_ne_zero j nV)
    (existsEqAddOneOfNeZeroNe_2 nV (existsMemNeZeroOfNeBotTopUnique instIsUltrametricDistMatrix gBImpl) j0Impl) a0 (hF _ t' D' τ' ty').1 ((hF _ t' D' τ' ty').2 _ cp)
  refine ⟨F, hLamEqLamSubmodule, equivFinInProof, j * j', Nat.mul_pos j0Impl p', N, by rwa [pow_mul], ?_⟩
  calc b * i * (j * j') = b * i * j * j' := by ring
    _ ≤ 2 ^ n' * a * j' := Nat.mul_le_mul_right _ ha
    _ = 2 ^ n' * (a * j') := by ring
    _ ≤ 2 ^ n₀ * (3 * n₀ * (2 * isNonarchimedeanFactorial n₀) * N) := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hn) l
    _ = _ := by ring
end
open IntermediateField GT ValuationHeightToolkit UniformBoundedness.ReductionModP.J Submodule Set Filter Module UniformBounds.TrdegEqZeroIffSpanEqTheory
open Fintype (card)
open DynamicalSetting (AlgebraicClosureCarrier)
theorem intermediateFieldEqSubmodule (elimEqMonomial : UniformBounds.IntermediateFieldInrInlCondition) (uniformBounds_3 : UniformBounds.SubringIsAlgebraicCondition) {n c : ℕ} (hc : TrdegSubmoduleCondition n c) : ∀ (k F K σ : Type) [Field k] [CharZero k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K]
    [IsScalarTower k F K] [Fintype σ] [DecidableEq σ] (z : σ → K) (D : σ → Derivation k K K), subringInProof_4 z D → GeneralType k K → NumberFieldHeightOneSpectrum F K → ∀ d μ : ℕ, d ≤ n →
    Algebra.trdeg F K = d → submoduleInProof_39 F D μ → submoduleInProof_19 F D d μ →
      ∃ E : IntermediateField F K, NumberFieldHeightOneSpectrum E K ∧ (∃ d' < d, Algebra.trdeg E K = (d' : ℕ)) ∧ submoduleInProof_39 E D (μ + (μ + 1) * c) := by
  rintro k F K σ _ _ _ _ _ _ _ _ _ _ z D f gt g d μ totalDegreeIffEval e ⟨w, finsuppStrictBound, N, inlInr_2, hNMembership_2, B⟩ ⟨m, b, b0Impl, submoduleInProof_8, L⟩
  have := zeroLocusGt k F
  have R := uniformBounds_3 k K f.fg σ z D f
  obtain ⟨i, i0, ne, ge⟩ := (R 0).2.2.2.2.2 gt
  have fg : ∀ m, (span F (ratFuncSubmodule D m : Set K)).FG := fun m => by
    obtain ⟨S, h⟩ := (R m).1
    exact ⟨S, by rw [← h, span_span_of_tower]⟩
  obtain ⟨E, subalgebraInProof_4, AevalCondition_6, j, j0Impl, M, B', l⟩ := hc F K (IntermediateFieldCharZeroCondition.top F f.fg) g d totalDegreeIffEval e _ _ b i (fg m) (fg i)
    (fun h => ne (eq_bot_iff.2 fun x hx => (span_eq_bot.1 h x hx :))) (intermediateFieldAdjoin_14 ge subset_span) b0Impl i0 L
  have M0 : 0 < M := Nat.pos_of_ne_zero (by
    rintro rfl
    have := Nat.mul_pos (Nat.mul_pos b0Impl i0) j0Impl
    omega)
  refine ⟨E, AevalCondition_6, drop g E subalgebraInProof_4 e, M * w + N * (j * (i * m + i)), by positivity, M * N, by positivity, ?_, ?_⟩
  · have a : m + 1 ≤ (μ + 1) * b := by nlinarith
    calc _ = M * w + N * (i * j * (m + 1)) := by ring
      _ ≤ M * (μ * N) + N * (i * j * ((μ + 1) * b)) := by gcongr
      _ = M * (μ * N) + N * ((μ + 1) * (b * i * j)) := by ring
      _ ≤ M * (μ * N) + N * ((μ + 1) * (c * M)) := by gcongr
      _ = _ := by ring
  · have p := ((elimEqMonomial k F K (ratFuncSubmodule D w) N).2 B).1 M (M * N) le_rfl
    have q := ((elimEqMonomial F E K _ M).2 B').1 N (M * N) (mul_comm _ _).le
    have r := ((elimEqMonomial k F K (ratFuncSubmodule D (M * w)) (M * N)).2 (boxInclusion p (powLeMul_14 _ _))).2.2 E (ratFuncSubmodule D (N * (j * (i * m + i))))
      (boxInclusion q (prodGt_9 (prodGt_9 ((mul_le_mul' (prodGt_9 le_rfl i) le_rfl).trans (spanBound_13 _ _)) j) N))
    exact boxInclusion r ((R _).2.1 _)
theorem subringGt_4 (sub : UniformBounds.GeneralTypeIsAlgebraicCondition) (elimEqMonomial : UniformBounds.IntermediateFieldInrInlCondition) (uniformBounds_3 : UniformBounds.SubringIsAlgebraicCondition) (tow : UniformBounds.BoxConditionLamCondition) {n m c a : ℕ} (hc : TrdegSubmoduleCondition n c) (ha : a = 1 + 2 * c) (m0 : 0 < m) (h : ∀ d < n, H d m) (s : ℕ) :
    ∀ (k F K σ : Type) [Field k] [CharZero k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K]
    [IsScalarTower k F K] [Algebra AlgebraicClosureCarrier k] [Fintype σ] [DecidableEq σ] (z : σ → K) (D : σ → Derivation k K K), IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k → subringInProof_4 z D → NumberFieldHeightOneSpectrum k K → GeneralType k K →
    NumberFieldHeightOneSpectrum F K → ∀ d < s, d ≤ n → Algebra.trdeg F K = (d : ℕ) → ∀ μ > 0, submoduleInProof_39 F D μ → submoduleInProof_19 F D d μ →
      ∃ l > 0, l ≤ (2 * a + 2 + ((2 * a + 2) * m * n + 1 + a)) ^ s * μ ∧ subringInProof k K l := by
  induction s with
  | zero => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d p => absurd p d.not_lt_zero
  | succ s hC =>
    intro k F K σ _ _ _ _ _ _ _ _ _ _ _ z D q f matrixValuationSubring gt g d morSubalgebraEndGt totalDegreeIffEval e μ valueNeZero_2 B L
    obtain ⟨E, AevalCondition_6, ⟨d', ddImpl, e'⟩, B'⟩ := intermediateFieldEqSubmodule elimEqMonomial uniformBounds_3 hc k F K σ z D f gt g d μ totalDegreeIffEval e B L
    haveI : IsScalarTower k E K := .of_algebraMap_eq fun _ => rfl
    replace B' : submoduleInProof_39 E D (a * μ) := B'.mono (by subst ha; nlinarith)
    have p : 2 * (a * μ) + 2 ≤ (2 * a + 2) * μ := by nlinarith
    rcases step2Impl sub elimEqMonomial tow q f matrixValuationSubring gt AevalCondition_6 m0 (h d' (by omega)) e' B' with r | r
    · exact ⟨_, by positivity, p.trans (Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans (Nat.le_self_pow s.succ_ne_zero _))), r⟩
    · obtain ⟨l, analyticAtInProof, t, r⟩ := hC k E K σ z D q f matrixValuationSubring gt AevalCondition_6 d' (by omega) (by omega) e' (((2 * a + 2) * m * n + 1 + a) * μ) (by positivity)
        (B'.mono (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))) (r.mono (by
          have : d' ≤ n := by omega
          have y : 1 ≤ μ + a * μ := lt_of_lt_of_le valueNeZero_2 (Nat.le_add_right _ _)
          exact (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_right m p) this) y).trans_eq (by ring)))
      exact ⟨l, analyticAtInProof, t.trans (by rw [← mul_assoc, Nat.pow_succ]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))), r⟩
theorem coeffEqSupport (cp : SmoothHypersurfaces.EffectiveFormImpl.PrimrecFactorialCondition) : ∃ a : ℕ → ℕ, Primrec a ∧ ∀ n, a n = 1 + 2 * (2 ^ n * (3 * n * (2 * EssFiniteTypeIffFgTopIffTheory.isNonarchimedeanFactorial n))) := by
  have ad := fun f g a b => ((cp f g).1 a b).1
  have mu := fun f g a b => ((cp f g).1 a b).2.1
  have finrankEqSubmodule := fun f g a b => ((cp f g).1 a b).2.2.1
  have k : Primrec EssFiniteTypeIffFgTopIffTheory.isNonarchimedeanFactorial := mu _ _ (mu _ _ ((cp id id).1 .id .id).2.2.2 (mu _ _ (.const 2) (finrankEqSubmodule _ _ (.const 3) .id)))
    (finrankEqSubmodule _ _ (ad _ _ (mu _ _ (mu _ _ (.const 2) (finrankEqSubmodule _ _ (.const 2) .id)) (.const 3)) (.const 1)) .id)
  exact ⟨_, ad _ _ (.const 1) (mu _ _ (.const 2) (mu _ _ (finrankEqSubmodule _ _ (.const 2) .id) (mu _ _ (mu _ _ (.const 3) .id) (mu _ _ (.const 2) k)))), fun _ => rfl⟩
theorem uniformPoints_35 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (aevalIdentity_6 : UniformBounds.AlgebrCondition) (ptsLeDetIdentity : UniformBounds.SubmoduleTrdegCondition) (uniformBoundsArtinLSeries : UniformBounds.ArtinLSeriesImpl) (ord : UniformBounds.BasisIntermediateFieldCondition) (completionIdentity : UniformBounds.OrderIntermediateFieldCondition) (isAlgebraicIff_2 : UniformBounds.MatrixZModCondition_3) (cn : UniformBounds.MvPowerSeriesOrderCondition) (sub : UniformBounds.GeneralTypeIsAlgebraicCondition) (elimEqMonomial : UniformBounds.IntermediateFieldInrInlCondition) (uniformBounds_3 : UniformBounds.SubringIsAlgebraicCondition)
    (tow : UniformBounds.BoxConditionLamCondition) (cp : SmoothHypersurfaces.EffectiveFormImpl.PrimrecFactorialCondition) : UniformPoints.ComputableGeneralTypeCondition := by
  obtain ⟨a, pa, ha⟩ := coeffEqSupport cp
  have q : Primrec fun p : ℕ × ℕ => a p.1 := pa.comp .fst
  have x : Primrec fun p : ℕ × ℕ => 2 * a p.1 + 2 := Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) q) (.const 2)
  refine ⟨fun n m => (2 * a n + 2 + ((2 * a n + 2) * m * n + 1 + a n)) ^ (n + 1), ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.nat_add.comp x (Primrec.nat_add.comp
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp x .snd) .fst)) q)) (Primrec.succ.comp .fst)).to_comp, ?_⟩
  intro n m m0 h k K _ _ _ _ fg σ _ _ z D f _ idealSpan_3 g gt cd μ valueNeZero_2 w b b0Impl l r
  obtain ⟨i, i0, ne, -⟩ := (uniformBounds_3 k K fg σ z D f 0).2.2.2.2.2 gt
  exact subringGt_4 sub elimEqMonomial uniformBounds_3 tow (powBoundCastInjective vEqZero aevalIdentity_6 ptsLeDetIdentity uniformBoundsArtinLSeries ord completionIdentity isAlgebraicIff_2 cn n) (ha n) m0 h (n + 1) k k K σ z D idealSpan_3 f g gt g n n.lt_succ_self le_rfl
    (f.tb.cardinalMk_eq_trdeg.symm.trans ((Cardinal.mk_fintype σ).trans (congrArg _ cd))) μ valueNeZero_2 ⟨i, i0, i, i0, Nat.le_mul_of_pos_left _ valueNeZero_2, (elimEqMonomial k k K _ i).1 ne⟩
    ⟨w, b, b0Impl, l, by rwa [finrankLeMinpoly, span_eq]⟩
end UniformPoints.TowLtSuccSelfTheory
