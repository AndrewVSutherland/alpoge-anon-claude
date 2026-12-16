module
public import P.FlatIntegralEstimates.SignTypeTables.NotInPrime
public import P.GaussianGeometryMethod.UltralimitSequences.IsCMCondition
import P.FlatIntegralEstimates.SignTypeTables.LogBound
import P.FlatIntegralEstimates.SignTypeTables.MonoLeTrans
import P.AbcPolynomialMethod.NumberFieldAbcTriples.FactorizationRadicalPos

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.PrimePowerModules
open Ultralimits Ultralimits.UltrafilterFilterAtTopUniformOnData Ultralimits.SqueezeZeroNormDivAtTopTheory RadicalEqProdPrimeFactorsRadicalTheory UniqueFactorizationMonoid

private theorem addEqCoprime {ε : ℝ} (hε : 0 < ε) (h : ∀ K : ℝ, ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧
    a + b = c ∧ Nat.Coprime a b ∧ K * (radical (a * b * c) : ℕ) ^ (1 + ε) < (c : ℝ)) {k : ℕ}
    (hk : 2 ≤ k) :
    ∃ a b c : ℕ, (0 < a ∧ a < b) ∧ a + b = c ∧ Nat.Coprime a b ∧ k < c ∧
      (1 + ε) * Real.log (radical (a * b * c) : ℕ) ≤ Real.log c := by
  obtain ⟨a, b, c, ha, hb, habc, hcop, hlt⟩ := h k
  have h1 : (1 : ℝ) ≤ (radical (a * b * c) : ℕ) := by exact_mod_cast Nat.radical_pos _
  have hpowImpl : (1 : ℝ) ≤ ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) :=
    Real.one_le_rpow h1 (by linarith)
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have realInProof_40 : k < c := by exact_mod_cast (show (k : ℝ) < c by nlinarith)
  have hle : ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) ≤
      k * ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) :=
    le_mul_of_one_le_left (by linarith) (by exact_mod_cast (by omega : 1 ≤ k))
  have differentiableOnEqExp : (1 + ε) * Real.log (radical (a * b * c) : ℕ) ≤ Real.log c := by
    rw [← Real.log_rpow (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact ⟨a, b, c, ⟨ha, hab⟩, habc, hcop, realInProof_40, differentiableOnEqExp⟩
  · rw [Nat.coprime_self] at hcop
    omega
  · exact ⟨b, a, c, ⟨hb, hab⟩, by omega, hcop.symm, realInProof_40, by rwa [mul_comm b a]⟩

theorem hasSumGtIdeal_2 (h : ¬ RationalAbcWithUnspecifiedConstant) : ∃ (R : UltrafilterFilterAtTopUniformOnData) (δ : ℝ) (a b c : ℕ → ℕ), 0 < δ ∧ notInPrime R δ a b c := by
  rw [RationalAbcWithUnspecifiedConstant] at h
  push Not at h
  obtain ⟨ε, hε, hK⟩ := h
  choose a b c hab haddImpl hcop hk differentiableOnEqExp using fun i : ℕ => addEqCoprime hε hK (k := i + 2) (by omega)
  refine ⟨⟨hyperfilter ℕ, hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le,
    fun i => 2 * Real.log (c i), ?_, 0⟩, ε / (1 + ε), a, b, c, div_pos hε (by linarith),
    ⟨hab, haddImpl, hcop, fun i => rfl, fun i => ?_⟩⟩
  · refine (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ?_)).const_mul_atTop
      two_pos
    exact tendsto_atTop_mono (fun i => (by have := hk i; omega : i ≤ c i)) tendsto_id
  · have hc : (1 : ℝ) < c i := by exact_mod_cast (by have := hk i; omega : 1 < c i)
    have hl := differentiableOnEqExp i
    rw [show 1 - ε / (1 + ε) = 1 / (1 + ε) by field_simp; ring, div_mul_eq_mul_div, one_mul,
      le_div_iff₀ (by linarith)]
    linarith

private theorem tendstoMemIcc {R : UltrafilterFilterAtTopUniformOnData} {f : ℕ → ℝ} {lo hi : ℝ}
    (h : ∀ i, f i / R.J i ∈ Set.Icc lo hi) :
    Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 (R.logHeightLeFinrank_2 f)) ∧ R.logHeightLeFinrank_2 f ∈ Set.Icc lo hi := by
  obtain ⟨x, hx, hU⟩ := isCompact_Icc.ultrafilter_le_nhds (R.U.map fun i => f i / R.J i)
    (by rw [le_principal_iff, Ultrafilter.coe_map, Filter.mem_map]; exact Filter.univ_mem' h)
  have hT : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 x) := hU
  have e : R.logHeightLeFinrank_2 f = x := hT.limUnder_eq
  exact ⟨e ▸ hT, e ▸ hx⟩

private theorem sumIdentity_522 {ι : Type} [Fintype ι] {d : ι → ℝ} (hd : ∀ f, 0 ≤ d f) (g : ι → ℝ)
    [Fintype {f // 0 < d f}] : ∑ f : {f // 0 < d f}, d f * g f = ∑ f, d f * g f := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun f => 0 < d f) (by simp) (fun f => d f * g f),
    Finset.sum_filter_of_ne]
  exact fun f _ hf => lt_of_le_of_ne (hd f) fun e => hf (by rw [← e, zero_mul])

namespace notInPrime
variable {R : UltrafilterFilterAtTopUniformOnData} {δ : ℝ} {a b c : ℕ → ℕ} (h : notInPrime R δ a b c)
include h

private theorem zModIff (v : Fin 3) (i : ℕ) : 0 < ![a, b, c] v i ∧ ![a, b, c] v i ≤ c i := by
  have := h.pos i
  have := h.add i
  fin_cases v <;> simp <;> omega

private theorem coprimeInProof_3 (i : ℕ) : Nat.Coprime (a i) (c i) := by
  rw [← h.add i]
  exact Nat.coprime_self_add_right.2 (h.isRelPrimeBind i)

private theorem coprimeInProof_2 (i : ℕ) : Nat.Coprime (b i) (c i) := by
  rw [← h.add i]
  exact Nat.coprime_add_self_right.2 (h.isRelPrimeBind i).symm

private theorem pairwiseGtCoprime (i : ℕ) :
    Pairwise fun v v' : Fin 3 => Nat.Coprime (![a, b, c] v i) (![a, b, c] v' i) := by
  have := h.isRelPrimeBind i
  have := coprimeInProof_3 h i
  have := coprimeInProof_2 h i
  intro v v' hvImpl
  fin_cases v <;> fin_cases v' <;> simp at hvImpl ⊢ <;>
    first | assumption | exact Nat.Coprime.symm (by assumption)

private theorem logEqMul_4 (i : ℕ) : Real.log (c i) = 1 / 2 * R.J i := by
  rw [h.scale]; ring

private theorem valuePos_3 (i : ℕ) : 0 < R.J i := by
  have := h.pos i
  have := h.add i
  rw [h.scale]
  exact mul_pos two_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < c i)))

private theorem expIdentity_26 : R.FilterExpCondition_2 (coeffEqSupport c) :=
  ⟨1 / 2, Eventually.of_forall fun i => by
    have := (h.zModIff 2 i).1
    simp only [Matrix.cons_val] at this
    rw [← h.logEqMul_4, Real.exp_log (by exact_mod_cast this)]
    simp⟩

private theorem ratFuncMembership {u : ℕ → ℕ} (hu : ∀ i, 0 < u i ∧ u i ≤ c i) (i : ℕ) :
    Real.log (u i) / R.J i ∈ Set.Icc 0 (1 / 2) := by
  have hJImpl := h.valuePos_3 i
  have h1 : (1 : ℝ) ≤ u i := by exact_mod_cast (hu i).1
  refine ⟨div_nonneg (Real.log_nonneg h1) hJImpl.le, (div_le_iff₀ hJImpl).2 ?_⟩
  calc Real.log (u i) ≤ Real.log (c i) := Real.log_le_log (by linarith) (by exact_mod_cast (hu i).2)
    _ = 1 / 2 * R.J i := h.logEqMul_4 i

theorem valuationSubringIdentity_7 {u : ℕ → ℕ} (hu : ∀ i, 0 < u i ∧ u i ≤ c i) : R.FilterExpCondition_2 (coeffEqSupport u) ∧ 0 ≤ (valuationSubringInProof.fin u).depth R ∧
    (valuationSubringInProof.fin u).depth R ≤ 1 / 2 ∧ R.logHeightLeFinrank_2 (fun i => Real.log (max 1 |(coeffEqSupport u i : ℝ)|)) = (valuationSubringInProof.fin u).depth R := by
  obtain ⟨-, h0, h1⟩ := tendstoMemIcc (h.ratFuncMembership hu)
  refine ⟨monoLeTrans h.expIdentity_26 fun i => (hu i).2, h0, h1, ?_⟩
  refine congrArg R.logHeightLeFinrank_2 (funext fun i => ?_)
  have : (1 : ℝ) ≤ u i := by exact_mod_cast (hu i).1
  simp [max_eq_right this, valuationSubringInProof.u]

private theorem tendstoGtLog_33 : Tendsto (fun i => Real.log (b i) / R.J i) (R.U : Filter ℕ) (𝓝 (1 / 2)) :=
  tendstoGtFilter_8 (g := fun i => Real.log (c i)) (tendstoGtFilter_7 h.logEqMul_4) (Eventually.of_forall fun i => by
    have := logBound_384 (h.pos i).1 (h.pos i).2
    rwa [h.add i] at this)

theorem maximalIdealEqLog : (valuationSubringInProof.fin b).SubringLamCondition R ∧ (valuationSubringInProof.fin c).SubringLamCondition R ∧ (valuationSubringInProof.fin b).depth R = 1 / 2 ∧ (valuationSubringInProof.fin c).depth R = 1 / 2 ∧
    (valuationSubringInProof.fin b).LinearIndependentCondition_2 R (.fin c) := by
  have hb := fun i => h.zModIff 1 i
  simp only [Matrix.cons_val] at hb
  refine ⟨⟨Eventually.of_forall fun i => ?_, monoLeTrans h.expIdentity_26 fun i => (hb i).2,
    fun _ e => by cases e⟩, ⟨Eventually.of_forall fun i => ?_, h.expIdentity_26, fun _ e => by cases e⟩,
    (tendstoGtLog_33 h).limUnder_eq, (tendstoGtFilter_7 h.logEqMul_4).limUnder_eq, Eventually.of_forall h.coprimeInProof_2⟩
  · have := h.pos i
    show 2 ≤ b i
    omega
  · have := h.pos i
    have := h.add i
    show 2 ≤ c i
    omega

private theorem valuePos_171 {r : ℕ} (hr : 1 ≤ r) (f : Fin 3 × Fin (r ^ 2 + 1)) (i : ℕ) :
    0 < zMemRange r (![a, b, c] f.1 i) f.2 ∧ zMemRange r (![a, b, c] f.1 i) f.2 ≤ c i :=
  ⟨clsPos _,
    (Nat.le_of_dvd (h.zModIff f.1 i).1 (clsDvdNatAbs hr (h.zModIff f.1 i).1.ne' _)).trans (h.zModIff f.1 i).2⟩

private theorem pairwiseGtCoprime_3 {r : ℕ} (hr : 1 ≤ r) (i : ℕ) :
    Pairwise fun f f' : Fin 3 × Fin (r ^ 2 + 1) =>
    Nat.Coprime (zMemRange r (![a, b, c] f.1 i) f.2) (zMemRange r (![a, b, c] f'.1 i) f'.2) := by
  rintro ⟨v, j⟩ ⟨v', j'⟩ hNeInProof
  by_cases hvImpl : v = v'
  · subst hvImpl
    exact coprimeInProof_4 fun e => hNeInProof (Prod.ext rfl e)
  · exact Nat.Coprime.coprime_dvd_right (clsDvdNatAbs hr (h.zModIff v' i).1.ne' j')
      (Nat.Coprime.coprime_dvd_left (clsDvdNatAbs hr (h.zModIff v i).1.ne' j) (h.pairwiseGtCoprime i hvImpl))

private theorem logBound_7 (v : Fin 3) (i : ℕ) : Real.log (![a, b, c] v i) ≤ Real.log (c i) :=
  Real.log_le_log (by exact_mod_cast (h.zModIff v i).1) (by exact_mod_cast (h.zModIff v i).2)

private theorem infinitePlaceLeLogHeight {r : ℕ} (i : ℕ) : ∑ f : Fin 3 × Fin (r ^ 2 + 1),
    Real.log (zMemRange r (![a, b, c] f.1 i) f.2) * ex r f.2 ≤ 3 / 2 * R.J i := by
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun v _ => logBound_66.trans (h.logBound_7 v i)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h.logEqMul_4]
  ring

private theorem logBound_12 {r : ℕ} (hr : 1 ≤ r) (i : ℕ) :
    Real.log (a i) + Real.log (b i) + (δ / 2 - 3 / r) * R.J i ≤
      ∑ f : Fin 3 × Fin (r ^ 2 + 1),
        Real.log (zMemRange r (![a, b, c] f.1 i) f.2) * ((ex r f.2 : ℝ) - 1) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  have la := h.logBound_7 0 i
  have lb := h.logBound_7 1 i
  simp only [Matrix.cons_val] at la lb ⊢
  have e0 := logBound_234 (m := a i) hr
  have e1 := logBound_234 (m := b i) hr
  have e2 := logBound_234 (m := c i) hr
  have hradImpl := h.idealMembership i
  rw [logIdentity_55 (Nat.coprime_mul_iff_left.2 ⟨h.coprimeInProof_3 i, h.coprimeInProof_2 i⟩),
    logIdentity_55 (h.isRelPrimeBind i)] at hradImpl
  have hr0 : (0 : ℝ) ≤ 2 / r := by positivity
  have := mul_le_mul_of_nonneg_left la hr0
  have := mul_le_mul_of_nonneg_left lb hr0
  have k1Impl : (δ / 2 - 3 / (r : ℝ)) * (2 * Real.log (c i)) =
      δ * Real.log (c i) - 3 * (2 / r * Real.log (c i)) := by ring
  have k2Impl : (1 - δ) * Real.log (c i) = Real.log (c i) - δ * Real.log (c i) := by ring
  rw [k2Impl] at hradImpl
  rw [h.scale, k1Impl]
  linarith

theorem valuationSubringBound_5 {r₀ : ℕ} (hr : 1 ≤ r₀) : ∃ F : FinValuationSubringDepthAtomData R r₀ a b c,
    ∑ f, (valuationSubringInProof.fin (F.u f)).depth R * F.e f ≤ 3 / 2 ∧
    1 / 2 + (valuationSubringInProof.fin a).depth R + δ / 2 - 3 / r₀ ≤ ∑ f, (valuationSubringInProof.fin (F.u f)).depth R * (F.e f - 1) := by
  classical
  set U : Fin 3 × Fin (r₀ ^ 2 + 1) → ℕ → ℕ := fun f i => zMemRange r₀ (![a, b, c] f.1 i) f.2
  set d : Fin 3 × Fin (r₀ ^ 2 + 1) → ℝ := fun f => (valuationSubringInProof.fin (U f)).depth R
  have hT f : Tendsto (fun i => Real.log (U f i) / R.J i) (R.U : Filter ℕ) (𝓝 (d f)) :=
    (tendstoMemIcc (h.ratFuncMembership (h.valuePos_171 hr f))).1
  have hd f : 0 ≤ d f := (h.valuationSubringIdentity_7 (h.valuePos_171 hr f)).2.1
  let F : FinValuationSubringDepthAtomData R r₀ a b c :=
    { ι := {f // 0 < d f}
      v := fun f => f.1.1
      e := fun f => ex r₀ f.1.2
      u := fun f => U f.1
      u' := fun f i => ![a, b, c] f.1.1 i / U f.1 i ^ ex r₀ f.1.2
      he := fun f => mulMemBall hr _
      eq := fun f i => (Nat.mul_div_cancel' (powDvdM (h.zModIff _ i).1.ne' _)).symm
      ok := fun f =>
        ⟨⟨filterInProof_17 f.2 (hT f.1), (h.valuationSubringIdentity_7 (h.valuePos_171 hr f.1)).1, fun _ e => by cases e⟩, f.2⟩
      disjointSpan := fun f f' hNeInProof =>
        Eventually.of_forall fun i => h.pairwiseGtCoprime_3 hr i (Subtype.coe_ne_coe.2 hNeInProof) }
  refine ⟨F, ?_, ?_⟩
  · show ∑ f : {f // 0 < d f}, d f * (ex r₀ f.1.2 : ℝ) ≤ 3 / 2
    rw [sumIdentity_522 hd (fun f => (ex r₀ f.2 : ℝ))]
    refine le_of_tendsto'
      (tendsto_finsetSum Finset.univ fun f _ => (hT f).mul_const (ex r₀ f.2 : ℝ)) fun i =>
      le_of_eq_of_le ?_ ((div_le_iff₀ (h.valuePos_3 i)).2 (h.infinitePlaceLeLogHeight (r := r₀) i))
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun f _ => by ring
  · show 1 / 2 + R.logHeightLeFinrank_2 (fun i => Real.log (a i)) + δ / 2 - 3 / r₀ ≤
      ∑ f : {f // 0 < d f}, d f * ((ex r₀ f.1.2 : ℝ) - 1)
    rw [sumIdentity_522 hd (fun f => (ex r₀ f.2 : ℝ) - 1)]
    have ha := (tendstoMemIcc (h.ratFuncMembership (u := a) fun i =>
      ⟨(h.pos i).1, by have := h.add i; omega⟩)).1
    have hL := (ha.add (tendstoGtLog_33 h)).add_const (δ / 2 - 3 / r₀)
    have hR := tendsto_finsetSum Finset.univ fun f _ => (hT f).mul_const ((ex r₀ f.2 : ℝ) - 1)
    have key := le_of_tendsto_of_tendsto' hL hR fun i => ?_
    · linarith
    have hJImpl := h.valuePos_3 i
    calc _ = (Real.log (a i) + Real.log (b i) + (δ / 2 - 3 / r₀) * R.J i) / R.J i := by
          rw [add_div, add_div, mul_div_cancel_right₀ _ hJImpl.ne']
      _ ≤ (∑ f, Real.log (U f i) * ((ex r₀ f.2 : ℝ) - 1)) / R.J i :=
          div_le_div_of_nonneg_right (h.logBound_12 hr i) hJImpl.le
      _ = _ := by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun f _ => by ring

end notInPrime

theorem tendstoFilterGt (R : UltrafilterFilterAtTopUniformOnData) {τ : Fin 7 → ℝ≥0} (hτ : ∀ l, 0 < τ l) (y : Pt ℤ) : IntegralIdentityLogCondition R τ fun l => (y l : uniformOnInProof) := by
  have hJImpl : Tendsto R.J (R.U : Filter ℕ) atTop := R.hJImpl.mono_left R.hU
  intro l
  refine ⟨⟨|(y l : ℝ)|, (hJImpl.eventually_ge_atTop 1).mono fun i hi => ?_⟩, ?_⟩
  · have h0 : 0 ≤ |(y l : ℝ)| := abs_nonneg _
    have := Real.add_one_le_exp (|(y l : ℝ)| * R.J i)
    simp only [Pi.intCast_apply, Int.cast_id]
    nlinarith
  · have : Tendsto (fun i => Real.log (max 1 |((y l : uniformOnInProof) i : ℝ)|) / R.J i)
        (R.U : Filter ℕ) (𝓝 0) := by
      simp only [Pi.intCast_apply, Int.cast_id]
      exact tendsto_const_nhds.div_atTop hJImpl
    rw [show R.logHeightLeFinrank_2 _ = 0 from this.limUnder_eq]
    exact_mod_cast hτ l

end ArithmeticProofFramework.PrimePowerModules
