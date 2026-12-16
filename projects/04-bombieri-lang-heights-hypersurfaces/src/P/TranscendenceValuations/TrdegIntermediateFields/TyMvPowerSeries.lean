import P.TranscendenceValuations.TaylorEmbeddings.ArtinLSeries
import P.TranscendenceValuations.TaylorEmbeddings.OfVectorSpaceAlgebraicIndependentIffInjectiveAeval
import P.TranscendenceValuations.TrdegIntermediateFields.Shift

set_option autoImplicit false
noncomputable section
namespace UniformBounds.EssFiniteTypeIffFgTopIffTheory
open IntermediateField Submodule Set Filter Module MvPowerSeries

theorem powLtMul_4 {A I c M q B κ : ℕ} (h : A ^ (q + 1) ≤ c * I) (hB : B + 1 ≤ M * A) (hκ : c * M ^ q ≤ κ) (l : κ < A) (p : 0 < κ) : ∃ N, N * (B + 1) ^ q < I ∧ A ≤ 2 * κ * N := by
  obtain ⟨N, a, b, d⟩ : ∃ N, N * κ ≤ A - 1 ∧ A - 1 < κ * (N + 1) ∧ 0 < N := ⟨(A - 1) / κ, Nat.div_mul_le_self _ _, Nat.lt_mul_div_succ _ p, Nat.div_pos (by omega) p⟩
  refine ⟨N, lt_of_not_ge fun e => h.not_gt ?_, ?_⟩
  · calc c * I ≤ c * (N * (M * A) ^ q) := Nat.mul_le_mul_left _ (e.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB q)))
      _ = N * (c * M ^ q) * A ^ q := by ring
      _ ≤ N * κ * A ^ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hκ)
      _ < A * A ^ q := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
      _ = A ^ (q + 1) := (pow_succ' A q).symm
  · have : κ * (N + 1) ≤ 2 * κ * N := by nlinarith
    omega

variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k K] {U U' : Submodule k K}
theorem isTranscendenceBasisEqQ (f : IntermediateFieldCharZeroCondition k K) : ∃ (q : ℕ) (t : Fin q → K), IsTranscendenceBasis k t ∧ Algebra.trdeg k K = q := by
  obtain ⟨σ, _, z, hz⟩ := StopLinTheory.existsIsTranscendenceBasis f
  have h := (isTranscendenceBasis_equiv (Finite.equivFin σ).symm).2 hz
  exact ⟨_, _, h, h.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin _)⟩
theorem existsMemNeZeroOfNeBotTopUnique (n : U ≠ ⊥) (g : AdjoinDerivationCondition k (U' : Set K)) : AdjoinDerivationCondition k ((U * U' :) : Set K) := by
  obtain ⟨u, m, u0⟩ := U.exists_mem_ne_zero_of_ne_bot n
  exact top_unique (g.ge.trans (adjoin.mono _ _ _ fun _ ⟨a, measureInProof_2, b, submoduleInProof_8, e⟩ => ⟨_, Submodule.mul_mem_mul m measureInProof_2, _, Submodule.mul_mem_mul m submoduleInProof_8, e.trans (mul_div_mul_left a b u0).symm⟩))
theorem existsEqAddOneOfNeZeroNe_2 (n : U ≠ ⊥) (g : AdjoinDerivationCondition k (U : Set K)) {j : ℕ} (h : 0 < j) : AdjoinDerivationCondition k ((U ^ j :) : Set K) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h.ne'
  rw [_root_.pow_succ]
  exact existsMemNeZeroOfNeBotTopUnique (pow_ne_zero j n) g
variable [Algebra k F] [Algebra F K] {τ : F →ₐ[k] MvPowerSeries σ F}
omit [Algebra k K] in
theorem equivFinRangeSubsetIffMem {ι : Type} [Fintype ι] {S : Set K} {u : ι → K} (h : ∀ i, u i ∈ S) (c : ι → F) : freeAlgebraLePow τ u c ∈ mvPowerSeries_2 τ S :=
  ⟨_, u ∘ (Fintype.equivFin ι).symm, c ∘ (Fintype.equivFin ι).symm, range_subset_iff.2 fun _ => h _,
    ((Fintype.equivFin ι).symm.sum_comp fun i => C (u i) * MvPowerSeries.map (algebraMap F K) (τ (c i))).symm⟩
omit [Algebra k K] in
theorem mvPowerSeriesMem {S : Set K} {u : K} (h : u ∈ S) : C u ∈ mvPowerSeries_2 τ S := by
  simpa [freeAlgebraLePow] using equivFinRangeSubsetIffMem (τ := τ) (u := fun _ : Unit => u) (fun _ => h) fun _ => 1
theorem mulMembership_3 {s s' : MvPowerSeries σ K} (h : s ∈ mvPowerSeries_2 τ (U : Set K)) (h' : s' ∈ mvPowerSeries_2 τ (U' : Set K)) : s * s' ∈ mvPowerSeries_2 τ ((U * U' :) : Set K) := by
  obtain ⟨n, u, c, m, rfl⟩ := h
  obtain ⟨n', u', c', m', rfl⟩ := h'
  have : freeAlgebraLePow τ u c * freeAlgebraLePow τ u' c' = freeAlgebraLePow τ (fun p : Fin n × Fin n' => u p.1 * u' p.2) fun p => c p.1 * c' p.2 := by
    simp only [freeAlgebraLePow, Finset.sum_mul_sum, Fintype.sum_prod_type, _root_.map_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  rw [this]
  exact equivFinRangeSubsetIffMem (fun p : Fin n × Fin n' => Submodule.mul_mem_mul (m (mem_range_self p.1)) (m' (mem_range_self p.2))) _
theorem powMembership_7 {s : MvPowerSeries σ K} (h : s ∈ mvPowerSeries_2 τ (U : Set K)) (i : ℕ) : s ^ i ∈ mvPowerSeries_2 τ ((U ^ i :) : Set K) := by
  induction i with
  | zero =>
    rw [_root_.pow_zero, _root_.pow_zero, ← _root_.map_one C]
    exact mvPowerSeriesMem (Submodule.one_le.1 le_rfl)
  | succ i ih =>
    rw [_root_.pow_succ, _root_.pow_succ]
    exact mulMembership_3 ih h
theorem degreeLeMul [LinearOrder σ] {T j : ℕ} (h : OrderLinearOrderCondition τ U T) (j0Impl : 0 < j) : ∀ γ ∈ coeffToDegLex τ ((U ^ j :) : Set K), γ.degree ≤ T * j := fun γ ⟨s, m, n, l⟩ => by
  have c := h j j0Impl s m fun z => n (by rw [z, _root_.map_zero])
  by_contra! g
  exact (ENat.natCast_lt_natCast.2 g).not_ge ((MvPowerSeries.le_order fun d hd => by_contra fun e => hd.not_ge (Nat.cast_le.2 (Finsupp.DegLex.monotone_degree (l d e)))).trans c)
variable [IsScalarTower k F K]
theorem pNeNatDegree_6 (j : ℕ) : finrankLeMinpoly F ((U ^ j :) : Set K) = finrank F (span F (U : Set K) ^ j :) := by
  rw [finrankLeMinpoly, Submodule.pow_eq_span_pow_set, span_span_of_tower, Submodule.span_pow]

def isNonarchimedeanFactorial (n : ℕ) : ℕ := n.factorial * (2 * 3 ^ n) * (2 * 2 ^ n * 3 + 1) ^ n
theorem low (ptsLeDetIdentity : SubmoduleTrdegCondition) (uniformBoundsArtinLSeries : ArtinLSeriesImpl) (isAlgebraicIff_2 : MatrixZModCondition_3) (cn : MvPowerSeriesOrderCondition) [CharZero k] (f : IntermediateFieldCharZeroCondition k K) (aMemIntermediateField : NumberFieldHeightOneSpectrum k K) {n₀ n q a : ℕ} {t : Fin (q + 1) → F} {D : _} {τ : F →ₐ[k] MvPowerSeries (Fin (q + 1)) F}
    (ty : SubringDerivationMvPowerSeriesData t D τ) (hn : n ≤ n₀) (hq : q + 1 ≤ n₀) (hd : Algebra.trdeg F K ≤ n₀) (fg : U.FG) (ne : U ≠ ⊥) (g : AdjoinDerivationCondition k (U : Set K)) (a0 : 0 < a) (is : RangeOrderCondition τ U a) (cp : OrderLinearOrderCondition τ U (2 * 2 ^ n * a)) :
    ∃ j > 0, ∃ N, Box k F ((U ^ j :) : Set K) N ∧ a * j ≤ 3 * n₀ * (2 * isNonarchimedeanFactorial n₀) * N := by
  have := zeroLocusGt k F
  obtain ⟨j₁, p₁, S, N₁, hS, hX⟩ := isAlgebraicIff_2 k F K f aMemIntermediateField _ t D τ U ty fg a is
  have hValueNeZero_3 : span F ((U ^ j₁ :) : Set K) ≠ ⊥ := fun z => pow_ne_zero j₁ ne ((Submodule.eq_bot_iff _).2 (span_eq_bot.1 z))
  have hSpanEqElim : (span F ((U ^ j₁ :) : Set K)).FG := (fg.pow j₁).elim fun T h => ⟨T, by rw [← h, span_span_of_tower]⟩
  obtain ⟨j, h₁, h₂, h₃⟩ := (((ptsLeDetIdentity F K _ n₀ hSpanEqElim hd).2 hValueNeZero_3).and_eventually ((cn k F K f aMemIntermediateField _ t D τ _ ty (fg.pow j₁) (pow_ne_zero j₁ ne) (existsEqAddOneOfNeZeroNe_2 ne g p₁) q.succ_pos (a * j₁) N₁ S hS hX).and
    (eventually_gt_atTop (isNonarchimedeanFactorial n₀)))).exists
  have j0Impl : 0 < j := (Nat.zero_le _).trans_lt h₃
  have valuationLePow := degreeLeMul cp (j := j₁ * (3 * j)) (by positivity)
  rw [pow_mul] at valuationLePow
  have h₄ := (h₂ ((Finsupp.finite_of_degree_le _).subset valuationLePow)).trans (Nat.mul_le_mul_left _ ((pNeNatDegree_6 _).le.trans h₁))
  have tendstoGtAtTop : 0 < finrank F (span F ((U ^ j₁ :) : Set K) ^ j :) :=
    have := Module.Finite.iff_fg.2 (hSpanEqElim.pow j)
    Nat.pos_of_ne_zero fun z => pow_ne_zero j hValueNeZero_3 (Submodule.finrank_eq_zero.1 z)
  rw [pNeNatDegree_6, ← mul_assoc, mul_comm] at h₄
  have h₅ := (Nat.pow_succ_le_ascFactorial (a * j₁ * j) (q + 1)).trans ((Nat.ascFactorial_eq_factorial_mul_choose' _ _).le.trans
    (Nat.mul_le_mul (Nat.factorial_le hq) (Nat.le_of_mul_le_mul_right h₄ tendstoGtAtTop)))
  rw [mul_comm _ (2 * 3 ^ n₀), ← mul_assoc] at h₅
  have A0Impl : 0 < a * j₁ := Nat.mul_pos a0 p₁
  obtain ⟨N, h₆, h₇⟩ := powLtMul_4 (M := 2 * 2 ^ n₀ * 3 + 1) (B := 2 * 2 ^ n * a * (j₁ * (3 * j))) (κ := isNonarchimedeanFactorial n₀) h₅
    (by nlinarith [Nat.mul_le_mul_right (a * j₁ * j) (Nat.pow_le_pow_right two_pos hn), Nat.mul_pos A0Impl j0Impl])
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_of_succ_le hq))) (h₃.trans_le (Nat.le_mul_of_pos_left _ A0Impl)) (by unfold isNonarchimedeanFactorial; positivity)
  refine ⟨j₁ * (3 * j) * (q + 1), by positivity, N, ?_, ?_⟩
  · rw [pow_mul, pow_mul]
    exact (uniformBoundsArtinLSeries k F K f aMemIntermediateField _ t D τ _ ty ((fg.pow j₁).pow _)).2.2 _ N valuationLePow h₆
  · calc a * (j₁ * (3 * j) * (q + 1)) = 3 * (q + 1) * (a * j₁ * j) := by ring
      _ ≤ 3 * n₀ * (2 * isNonarchimedeanFactorial n₀ * N) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hq) h₇
      _ = _ := by ring

theorem uniformBounds_81 : UniformBounds.AlgebrConditionArtinLSeriesCondition := by
  intro vEqZero aevalIdentity_6 ptsLeDetIdentity uniformBoundsArtinLSeries ord completionIdentity isAlgebraicIff_2 cn n₀
  refine ⟨2 ^ n₀ * (3 * n₀ * (2 * isNonarchimedeanFactorial n₀)), fun k K _ _ _ _ f aMemIntermediateField n hn aevalLeMul U B b i fU specInProof_3 powBoundInProof_14 gBImpl b0Impl i0 hb => ?_⟩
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
end UniformBounds.EssFiniteTypeIffFgTopIffTheory
