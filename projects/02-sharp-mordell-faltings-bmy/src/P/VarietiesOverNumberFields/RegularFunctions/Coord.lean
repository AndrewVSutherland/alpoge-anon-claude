module
public import P.VarietiesOverNumberFields.RegularFunctions.PointConditionCondition
public import P.VarietiesOverNumberFields.RegularFunctions.LocalRing

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties
open AlgebraicGeometry NumberField Module TopologicalSpace Arithmetic.V.SchemeSetting Variety

namespace PointConditionCondition_7

private theorem cNeNull {k : Type} [Field k] (V : Variety k)
    (hrank : Module.rank V.K Ω[V.K⁄k] = V.dim) {dimInProof_29 : ⋀[V.K]^V.dim Ω[V.K⁄k]} (h₀ : dimInProof_29 ≠ 0)
    (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : ∃ f : V.K, f • dimInProof_29 = ω := by
  have : Module.Finite V.K Ω[V.K⁄k] := Module.finite_of_rank_eq_nat hrank
  have hfin : finrank V.K (⋀[V.K]^V.dim Ω[V.K⁄k]) = 1 := by
    rw [exteriorPower.finrank_eq, Module.finrank_eq_of_rank_eq hrank, Nat.choose_self]
  exact (finrank_eq_one_iff_of_nonzero' dimInProof_29 h₀).1 hfin ω

private theorem supportGtLog_15 (hPL : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F]
    {ι : Type} [Finite ι] [Nonempty ι] (x : ι → F) :
    (Function.support fun w : Place F => Real.log (⨆ i, w.norm (x i))).Finite := by
  refine (Set.finite_iUnion fun i : {i // x i ≠ 0} => ((hPL F).2.2.1 (x i) i.2).1).subset ?_
  intro w hw
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => w.norm (x i))
  rw [Function.mem_support, ← hi] at hw
  have hx : x i ≠ 0 := fun h => hw (by rw [h, ((hPL F).1 w 0 0).2.2.2.1.2 rfl, Real.log_zero])
  exact Set.mem_iUnion.2 ⟨⟨i, hx⟩, fun h => hw (by rw [h, Real.log_one])⟩

private theorem supportGtLog_16 (hPL : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F]
    (N : ℕ+) : (Function.support fun w : Place F => Real.log (w.bound N)).Finite := by
  refine ((hPL F).2.2.1 ((N : ℕ) : F) (Nat.cast_ne_zero.2 N.ne_zero)).1.subset ?_
  intro w hw h
  apply hw
  change Real.log (w.bound N) = 0
  rw [show w.bound N = 1 by simp only [Place.bound]; rw [h]; simp]
  exact Real.log_one

private theorem logNonneg_78 (hPL : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F]
    (w : Place F) (N : ℕ+) : 0 ≤ Real.log (w.bound N) :=
  Real.log_nonneg ((hPL F).2.1 w N N).1

private theorem sumIdentity_703 {α : Type} {f g h e : α → ℝ} (c : ℝ) (hf : f.support.Finite)
    (hg : g.support.Finite) (hh : h.support.Finite) (he : e.support.Finite) :
    ∑ᶠ x, (f x + g x + c * h x + e x) = ∑ᶠ x, f x + ∑ᶠ x, g x + c * ∑ᶠ x, h x + ∑ᶠ x, e x := by
  have hch : (Function.support fun x => c * h x).Finite :=
    hh.subset fun x hx => right_ne_zero_of_mul hx
  have hfg : (Function.support fun x => f x + g x).Finite :=
    (hf.union hg).subset (Function.support_add _ _)
  rw [finsum_add_distrib ((hfg.union hch).subset (Function.support_add _ _)) he,
    finsum_add_distrib hfg hch, finsum_add_distrib hf hg, mul_finsum]

private theorem supportGtAdd {α : Type} {f g h e : α → ℝ} (c : ℝ) (hf : f.support.Finite)
    (hg : g.support.Finite) (hh : h.support.Finite) (he : e.support.Finite) :
    (Function.support fun x => f x + g x + c * h x + e x).Finite := by
  refine ((hf.union hg).union (hh.union he)).subset fun x hx => ?_
  by_contra hn
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hn
  exact hx (by simp [hn.1.1, hn.1.2, hn.2.1, hn.2.2])

end PointConditionCondition_7

open PointConditionCondition_7 in
theorem coordInProof_14 : PointConditionCondition_7 := by
  intro hPL withTopInProof_5 hOverEqArithmetic hCE hSB hHG boundInProof_9 hMulDistinct_2 valuationSubringInProof_116 independentInProof_2 logHeightInProof_11 modMonomialInProof integerInProof_17 hAddBound_24 k _ _ V D hD a N ω hω r ε hε
  classical
  obtain ⟨-, K, dimInProof_29, hK⟩ := hCE k (toBaseDim_2 V)
  obtain ⟨D', hCoord_9, hCoord_14, hCoord_18⟩ := valuationSubringInProof_116 k (toBaseDim_2 V) D hD
  obtain ⟨A, hComputableGt_2, hCoord_15⟩ := independentInProof_2 k V
  obtain ⟨hXIdentity_3, hValueNonneg_38⟩ := withTopInProof_5 k (toBaseDim_2 V) K
  obtain ⟨logDiscr, hOneLeLogDiscr⟩ := withTopInProof_5 k (toBaseDim_2 V) D'
  obtain ⟨submoduleSubfield_3, hlAImpl⟩ := withTopInProof_5 k (toBaseDim_2 V) A
  choose f hf using fun i => cNeNull (toBaseDim_2 V) (hMulDistinct_2 k _) hK.1 (ω i)
  have hsecImpl : ∀ i x, RegAt x (f i * (K.eqn x * D'.eqn x * A.eqn x ^ a)) := fun i =>
    modMonomialInProof k V D K D' A dimInProof_29 a (f i) hK hCoord_9 hComputableGt_2 (by rw [hf i]; exact hω i)
  have hClosedsNeTop : ∀ i : {i // f i ≠ 0}, ∃ (Z : Closeds V.X) (M : ℕ+), Z ≠ ⊤ ∧
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : (toBaseDim_2 V).Point F)
        (w : Place F), P.pt ∉ Z → Real.log (w.norm (P.value (f i))) ≤
          hXIdentity_3 F P w + logDiscr F P w + a * submoduleSubfield_3 F P w + Real.log (w.bound M) := by
    intro i
    obtain ⟨Z, M, hZImpl, hb⟩ := hSB k (toBaseDim_2 V) (Fin 3) ![K, D', A] ![hXIdentity_3, logDiscr, submoduleSubfield_3]
      ![1, 1, (a : ℤ)] (f i) (by intro j; fin_cases j; exacts [hValueNonneg_38, hOneLeLogDiscr, hlAImpl]) i.2
      (by
        intro x
        rw [Fin.prod_univ_three]
        change RegAt x (f i * (K.eqn x ^ (1 : ℤ) * D'.eqn x ^ (1 : ℤ) * A.eqn x ^ (a : ℤ)))
        rw [zpow_one, zpow_one, zpow_natCast]
        exact hsecImpl i x)
    refine ⟨Z, M, hZImpl, fun F _ _ _ P w hP => ?_⟩
    have hbw := hb F P w hP
    rw [Fin.sum_univ_three] at hbw
    refine hbw.trans_eq ?_
    change ((1 : ℤ) : ℝ) * hXIdentity_3 F P w + ((1 : ℤ) : ℝ) * logDiscr F P w + ((a : ℤ) : ℝ) * submoduleSubfield_3 F P w + _ = _
    push_cast
    ring
  choose ZsImpl ModelElimCondition hZs hMs using hClosedsNeTop
  obtain ⟨extInProof, hU2Impl, hNormLeExp⟩ := boundInProof_9 k (toBaseDim_2 V)
  obtain ⟨subringDepGt, hZu, hu⟩ := extInProof ((Set.range fun i : {i // f i ≠ 0} => f i) ∪
      Set.range fun i => V.coord i / V.coord 0) ((Set.finite_range _).union (Set.finite_range _))
    (by
      rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact i.2 hi
      · exact div_ne_zero (V.coordNeZero i) (V.coordNeZero 0) hi)
  obtain ⟨hCoord_19, boundedDegree_145, hKs⟩ := hU2Impl K
  obtain ⟨monoidAlgebraColIdentity, hZord, hAs⟩ := hU2Impl A
  obtain ⟨MvPolynomialAevalCondition_44, mulIdentityEqMatrix, disjointSupport, hB⟩ := integerInProof_17 k V D D' logDiscr hD hCoord_9 hOneLeLogDiscr
  have hAx : ∀ x : V.X, ∃ b, x ∈ (V.chartImpl b).1 ∧
      IsUnitAt (V := toBaseDim_2 V) x ((V.coord 0 / V.coord b) / A.eqn x) := fun x =>
    let ⟨b, hb⟩ := V.hChartMembership x
    ⟨b, hb, hComputableGt_2 b x hb⟩
  have hCoordIdentity_4 : ∀ (x : V.X) (b i : Fin (V.M + 1)), V.coord i / V.coord 0 * A.eqn x =
      V.coord i / V.coord b * ((V.coord 0 / V.coord b) / A.eqn x)⁻¹ := by
    intro x b i
    have := V.coordNeZero 0
    have := V.coordNeZero b
    have := A.eqnNeZero x
    field_simp
  obtain ⟨EvalDetLogCondition, AlgSpanBoundCondition, EqvSymCondition, hZH, hH⟩ := hHG k (toBaseDim_2 V) A submoduleSubfield_3 (V.M + 1)
    (fun i => V.coord i / V.coord 0) hlAImpl
    (fun i x => by
      obtain ⟨b, hb, hu⟩ := hAx x
      rw [pow_one, hCoordIdentity_4 x b i]
      exact (localRingImpl x).mul_mem ((V.chartIffMvPolynomial b x).1 hb i) hu.2.2)
    (fun x => by
      obtain ⟨b, hb, hu⟩ := hAx x
      refine ⟨b, ?_⟩
      rw [hCoordIdentity_4 x b b, div_self (V.coordNeZero b), one_mul]
      exact hu.fderivIdentity)
  obtain ⟨hCoord_8, hCoord_11, hCoord_12⟩ := hNormLeExp {i // f i ≠ 0} ZsImpl hZs
  obtain ⟨SubringMatrixCondition_6, hZV, hCoord_17⟩ := hAddBound_24 k (toBaseDim_2 V) K A 1 (fun _ => D') ⟨dimInProof_29, hK⟩ hCoord_15
    (fun _ => hCoord_14) r ε hε
  obtain ⟨Z, hZImpl, hZLePow⟩ := hNormLeExp (Fin 7) ![SubringMatrixCondition_6, hCoord_8, subringDepGt, hCoord_19, monoidAlgebraColIdentity, MvPolynomialAevalCondition_44, EvalDetLogCondition]
    (by intro i; fin_cases i; exacts [hZV, hCoord_11, hZu, boundedDegree_145, hZord, disjointSupport, hZH])
  obtain ⟨C₁, hC₁⟩ := hCoord_17 hXIdentity_3 submoduleSubfield_3 (fun _ => logDiscr) hValueNonneg_38 hlAImpl (fun _ => hOneLeLogDiscr)
  refine ⟨Z, C₁ + 2 * finrank ℚ k * (Real.log ((∏ i, ModelElimCondition i : ℕ+) : ℕ) + Real.log (mulIdentityEqMatrix : ℕ)) +
    (a + ε) * EqvSymCondition, hZImpl, ?_⟩
  intro F _ _ _ hr P hAddLeZ hdInProof y z hy hz
  have hnot : ∀ i, P.pt ∉ ![SubringMatrixCondition_6, hCoord_8, subringDepGt, hCoord_19, monoidAlgebraColIdentity, MvPolynomialAevalCondition_44, EvalDetLogCondition] i := fun i h => hAddLeZ (hZLePow i h)
  obtain ⟨P', hHP_21, hP'⟩ := logHeightInProof_11 k V F P
  have hIntermediateFieldIdentity : P'.pt ∉ SubringMatrixCondition_6 := hHP_21 ▸ hnot 0
  have hCoord : P'.pt ∉ hCoord_8 := hHP_21 ▸ hnot 1
  have hAsIdealIff : P'.pt ∉ subringDepGt := hHP_21 ▸ hnot 2
  have hPK : P'.pt ∉ hCoord_19 := hHP_21 ▸ hnot 3
  have absoluteValueInProof_13 : P'.pt ∉ monoidAlgebraColIdentity := hHP_21 ▸ hnot 4
  have logHeightInProof_8 : P'.pt ∉ MvPolynomialAevalCondition_44 := hHP_21 ▸ hnot 5
  have coeffInProof_61 : P'.pt ∉ EvalDetLogCondition := hHP_21 ▸ hnot 6
  obtain ⟨c, hc, hyc⟩ := hP' (Fin (V.M + 1)) V.K (V.coord 0) (fun i => V.coord i / V.coord 0) y
    (V.coordNeZero 0) (fun i => Or.inr (hu _ (hnot 2) _ (Or.inr ⟨i, rfl⟩)))
    (by
      convert hy using 1
      funext i
      rw [smul_eq_mul, div_mul_cancel₀ _ (V.coordNeZero 0)])
  obtain ⟨c', hc', hzcImpl⟩ := hP' (Fin (N + 1)) _ dimInProof_29 f z hK.1
    (fun i => by
      by_cases h : f i = 0
      exacts [Or.inl h, Or.inr (hu _ (hnot 2) _ (Or.inl ⟨⟨i, h⟩, rfl⟩))])
    (by
      convert hz using 1
      funext i
      exact hf i)
  have hz0Impl : z ≠ 0 := by
    obtain ⟨-, b, -, -, ⟨i, hi⟩, hzb⟩ := hz
    intro h0
    have h1 := congr_fun h0 i
    rw [hzb i] at h1
    exact (hi.map (P.iso.toRingHom.comp (V.X.residue P.pt).hom)).ne_zero h1
  have hx0 : (fun i => P'.value (f i)) ≠ 0 := fun h => hz0Impl (by
    rw [hzcImpl]
    exact (congrArg (c' • ·) h).trans (smul_zero c'))
  have hDetDistinct : P'.value 0 = 0 := by simpa using P'.valueEqEval 0
  have hDPos : (0 : ℝ) < finrank k F := by
    have : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
    exact_mod_cast Module.finrank_pos
  have hMvPolynomialIdentity_8 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  have hsK := hOverEqArithmetic k _ K hXIdentity_3 hValueNonneg_38 F P' fun h => hPK (hKs h)
  have boundedDegree_140 := hOverEqArithmetic k _ D' logDiscr hOneLeLogDiscr F P' (by rw [hCoord_18, hHP_21]; exact hdInProof)
  have hsA := hOverEqArithmetic k _ A submoduleSubfield_3 hlAImpl F P' fun h => absoluteValueInProof_13 (hAs h)
  have hPlace_3 : ∀ (w : Place F) (j : {i // f i ≠ 0}),
      Real.log (w.bound (ModelElimCondition j)) ≤ Real.log (w.bound (∏ i, ModelElimCondition i)) := by
    intro w j
    rw [← Finset.mul_prod_erase Finset.univ ModelElimCondition (Finset.mem_univ j), ((hPL F).2.1 w _ _).2.1]
    have h1 := ((hPL F).2.1 w (ModelElimCondition j) 1).1
    have h2 := ((hPL F).2.1 w (∏ i ∈ Finset.univ.erase j, ModelElimCondition i) 1).1
    exact Real.log_le_log (by linarith) (le_mul_of_one_le_right (by linarith) h2)
  have hOverBound : ∀ w : Place F, Real.log (⨆ i, w.norm (P'.value (f i))) ≤
      hXIdentity_3 F P' w + logDiscr F P' w + a * submoduleSubfield_3 F P' w + Real.log (w.bound (∏ i, ModelElimCondition i)) := by
    intro w
    obtain ⟨i, hi⟩ : ∃ i, w.norm (P'.value (f i)) = ⨆ j, w.norm (P'.value (f j)) :=
      exists_eq_ciSup_of_finite
    rw [← hi]
    have hviImpl : P'.value (f i) ≠ 0 := by
      intro h0
      apply hx0
      funext j
      change P'.value (f j) = 0
      have hle : w.norm (P'.value (f j)) ≤ w.norm (P'.value (f i)) := by
        rw [hi]
        exact le_ciSup (Set.finite_range fun j => w.norm (P'.value (f j))).bddAbove j
      rw [h0, ((hPL F).1 w 0 0).2.2.2.1.2 rfl] at hle
      exact ((hPL F).1 w _ 0).2.2.2.1.1 (le_antisymm hle ((hPL F).1 w _ 0).2.2.1)
    have hfi : f i ≠ 0 := fun h => hviImpl (by rw [h, hDetDistinct])
    exact (hMs ⟨i, hfi⟩ F P' w fun h => hCoord (hCoord_12 ⟨i, hfi⟩ h)).trans
      (by linarith [hPlace_3 w ⟨i, hfi⟩])
  have hsN := supportGtLog_16 hPL (F := F) (∏ i, ModelElimCondition i)
  have e1 : Height.logHeight z = ∑ᶠ w : Place F, Real.log (⨆ i, w.norm (P'.value (f i))) := by
    rw [hzcImpl, Height.logHeight_smul_eq_logHeight _ hc']
    exact (hPL F).2.2.2.2 _ _ hx0
  have e2 : ∑ᶠ w : Place F, Real.log (⨆ i, w.norm (P'.value (f i))) ≤ ∑ᶠ w, hXIdentity_3 F P' w +
      ∑ᶠ w, logDiscr F P' w + a * ∑ᶠ w, submoduleSubfield_3 F P' w +
        2 * finrank ℚ F * Real.log ((∏ i, ModelElimCondition i : ℕ+) : ℕ) := by
    rw [← (hPL F).2.2.2.1 (∏ i, ModelElimCondition i), ← sumIdentity_703 (a : ℝ) hsK boundedDegree_140 hsA hsN]
    exact finsum_le_finsum (supportGtLog_15 hPL fun i => P'.value (f i))
      (supportGtAdd _ hsK boundedDegree_140 hsA hsN) hOverBound
  obtain ⟨hFinitePlaceIdentity_4, hLogBound_49⟩ := hB F P' c logHeightInProof_8 hc
  let T : Finset (Place F) :=
    Finset.univ.image Sum.inl ∪ hFinitePlaceIdentity_4.toFinset.image fun v => Sum.inr (FinitePlace.mk v)
  have hadmImpl : ∑ w ∈ T, w.logNorm = ∑ v ∈ hFinitePlaceIdentity_4.toFinset, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [Finset.sum_union (by
        rw [Finset.disjoint_left]
        intro w h1 h2
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨v, -, h⟩ := Finset.mem_image.1 h2
        exact Sum.inr_ne_inl h),
      Finset.sum_eq_zero (fun w hw => by
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hw
        rfl),
      zero_add, Finset.sum_image fun v _ v' _ h => FinitePlace.mk_eq_iff.1 (Sum.inr_injective h)]
    refine Finset.sum_congr rfl fun v _ => ?_
    change Real.log (Ideal.absNorm (FinitePlace.mk v).maximalIdeal.asIdeal) = _
    rw [FinitePlace.maximalIdeal_mk]
  have htc : V.heightOneSpectrumLog D y =
      (∑ v ∈ hFinitePlaceIdentity_4.toFinset, Real.log (Ideal.absNorm v.asIdeal)) / finrank k F := by
    rw [SchemeToBaseSpecToBaseData.heightOneSpectrumLog, hyc]
    congr 1
    exact finsum_mem_eq_finite_toFinset_sum _ hFinitePlaceIdentity_4
  have hLogDiscrLePlace : ∀ w, logDiscr F P' w ≤ (T : Set (Place F)).indicator (logDiscr F P') w +
      Real.log (w.bound mulIdentityEqMatrix) := by
    intro w
    by_cases hw : w ∈ T
    · rw [Set.indicator_of_mem (Finset.mem_coe.2 hw)]
      linarith [logNonneg_78 hPL w mulIdentityEqMatrix]
    · rw [Set.indicator_of_notMem (fun h => hw (Finset.mem_coe.1 h)), zero_add]
      rcases w with w | w
      · exact absurd (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ w))) hw
      · refine hLogBound_49 w fun hred => hw (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨w.maximalIdeal, hFinitePlaceIdentity_4.mem_toFinset.2 hred, ?_⟩))
        rw [FinitePlace.mk_maximalIdeal]
  have hsIImpl : (Function.support ((T : Set (Place F)).indicator (logDiscr F P'))).Finite :=
    T.finite_toSet.subset Set.support_indicator_subset
  have hCoord_2 := supportGtLog_16 hPL (F := F) mulIdentityEqMatrix
  have e3Impl : ∑ᶠ w, logDiscr F P' w ≤ ∑ w ∈ T, logDiscr F P' w + 2 * finrank ℚ F * Real.log (mulIdentityEqMatrix : ℕ) := by
    rw [← (hPL F).2.2.2.1 mulIdentityEqMatrix, ← finsum_mem_coe_finset, finsum_mem_def,
      ← finsum_add_distrib hsIImpl hCoord_2]
    exact finsum_le_finsum boundedDegree_140 ((hsIImpl.union hCoord_2).subset (Function.support_add _ _)) hLogDiscrLePlace
  have e4 : (∑ᶠ w, hXIdentity_3 F P' w) / finrank k F + (∑ w ∈ T, logDiscr F P' w - ∑ w ∈ T, w.logNorm) /
      finrank k F ≤ logDiscr_9 k F + ε * ((∑ᶠ w, submoduleSubfield_3 F P' w) / finrank k F) + C₁ := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_coe_sort T]
    exact hC₁ F hr P' hIntermediateFieldIdentity T fun _ => 0
  have e5 : (∑ᶠ w, submoduleSubfield_3 F P' w) / finrank k F ≤ Height.logHeight y / finrank k F + EqvSymCondition := by
    have h := (abs_le.1 (hH F P' coeffInProof_61).2).2
    unfold LocalHeight.height at h
    rw [hyc, Height.logHeight_smul_eq_logHeight _ hc]
    linarith
  unfold logDiscr_9 at e4
  rw [htc, e1, ← hadmImpl]
  have key : (∑ᶠ w : Place F, Real.log (⨆ i, w.norm (P'.value (f i)))) / finrank k F ≤
      (∑ᶠ w, hXIdentity_3 F P' w) / finrank k F + (∑ w ∈ T, logDiscr F P' w) / finrank k F +
        a * ((∑ᶠ w, submoduleSubfield_3 F P' w) / finrank k F) + 2 * finrank ℚ k *
          (Real.log ((∏ i, ModelElimCondition i : ℕ+) : ℕ) + Real.log (mulIdentityEqMatrix : ℕ)) := by
    rw [div_le_iff₀ hDPos, add_mul, add_mul, add_mul, div_mul_cancel₀ _ hDPos.ne',
      div_mul_cancel₀ _ hDPos.ne', mul_assoc (a : ℝ), div_mul_cancel₀ _ hDPos.ne']
    rw [hMvPolynomialIdentity_8] at e2 e3Impl
    nlinarith
  have e6 : (a + ε) * ((∑ᶠ w, submoduleSubfield_3 F P' w) / finrank k F) ≤
      (a + ε) * (Height.logHeight y / finrank k F) + (a + ε) * EqvSymCondition := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left e5 (by positivity)
  rw [sub_div] at e4
  linarith

end Arithmetic.CompleteVarieties
