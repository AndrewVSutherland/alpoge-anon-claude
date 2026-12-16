module

public import P.GaussianGeometryEstimates.Ultralimits.ZeroSmulLast

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.ProbabilityTheoryMeasurableIdTheory
open UltrafilterFilterAtTopUniformOnData

variable {R : UltrafilterFilterAtTopUniformOnData} {τ : Type} [Fintype τ]

theorem belowInProof_2 {Y : submoduleProjectiveVarieties} {N N' : ℕ → ℝ} (h : R.BelowInProof Y N) {u : uniformOnInProof}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), |(u i : ℝ)| * N i ≤ N' i) : R.BelowInProof (u • Y) N' := by
  refine FilterRealCondition.mono' h (Eventually.of_forall fun _ => measureReal_nonneg) (hu.mono fun i hi => ?_)
  refine measureReal_mono fun ω (hω : N' i < _) => ?_
  simp only [mulIdentity_127, Int.cast_mul, abs_mul] at hω
  exact lt_of_mul_lt_mul_left (hi.trans_lt hω) (abs_nonneg _)

theorem expGt_4 {Z : submoduleProjectiveVarieties} {V : τ → submoduleProjectiveVarieties} (l : ∀ i, Loc (Z i)) (l' : ∀ β i, Loc (V β i))
    (h : R.ProdRealCondition Z V) (β : τ) :
    R.FilterRealCondition fun i =>
      fderivEqAdd (productUniformMeasure.map fun ω => (Z i ω, V β i ω)) ((productUniformMeasure.map (Z i)).prod (productUniformMeasure.map (V β i))) := by
  refine FilterRealCondition.mono h (fun _ => valueNonneg_27 _ _) fun i => ?_
  have hV := measurableGt_2 (l' · i)
  have key := ciSupLeMapMeasureRealApplyLe (productUniformMeasure.map fun ω => (Z i ω, fun α => V α i ω))
    ((productUniformMeasure.map (Z i)).prod (productUniformMeasure.map fun ω α => V α i ω)) (Prod.map id fun x : τ → ℤ => x β)
  rw [Measure.map_map Measurable.of_discrete ((measurableInProof (l i)).prodMk hV),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete hV] at key
  exact key

theorem addGtOneMul {Z : submoduleProjectiveVarieties} {z} {V : τ → submoduleProjectiveVarieties} (h : R.MeasureUniformOnCondition Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.ProdRealCondition Z V) (u : uniformOnInProof) (β : τ)
    (hb : R.BelowInProof (u • V β) fun i => Real.exp (z i) / R.J i) :
    R.MeasureUniformOnCondition (Z + u • V β) z ∧ R.ProdRealCondition (Z + u • V β) V :=
  addGt_9 h l hi (fun i x => u i * x β) ⟨1, by simp only [one_mul]; exact hb⟩

theorem measureRealNonneg_2 {Z Z' : submoduleProjectiveVarieties} {z} (h : R.MeasureUniformOnCondition Z z) (l : ∀ i, Loc (Z' i))
    (e : R.RealCondition_2 Z Z') : R.MeasureUniformOnCondition Z' z :=
  LocMeasureCondition_2.monoValueNonneg_2 h (fun _ => l) (monoValueNonneg_3 h.1 (fun _ => l) fun _ => e)

theorem realCondition_2 (V : submoduleProjectiveVarieties) {Z Z' : submoduleProjectiveVarieties} (e : R.RealCondition_2 Z Z') : R.RealCondition_2 (V + Z) (V + Z') := by
  simpa only [RealCondition_2, Pi.add_apply, ne_eq, add_right_inj] using e

theorem finCasesInProof {X Y : submoduleProjectiveVarieties} {x y} (h : R.LocMeasureCondition_2 ![X, Y] ![x, y]) :
    R.LocMeasureCondition_2 ![Y, X] ![y, x] := by
  convert h.comp (Equiv.swap (0 : Fin 2) 1).toEmbedding using 1 <;>
    funext j <;> fin_cases j <;> rfl

theorem measureRealNonneg {Z : submoduleProjectiveVarieties} {z} {V : τ → submoduleProjectiveVarieties} (h : R.MeasureUniformOnCondition Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.ProdRealCondition Z V) (β : τ) {v} (hvImpl : R.MeasureUniformOnCondition (V β) v) : R.LocMeasureCondition_2 ![Z, V β] ![z, v] := by
  have ho := LocMeasureCondition_2.option hvImpl h (hi.comp (h.1 ()) l fun (_ : Unit) _ x => x β)
  let e : Fin 2 ↪ Option Unit :=
    ⟨![none, some ()], fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all⟩
  convert ho.comp e using 1 <;> funext j <;> fin_cases j <;> rfl

theorem finInfLeExp {u : uniformOnInProof} (hu : ∀ i, 0 ≤ u i) {z : ℕ → ℕ → ℝ} {r : ℕ}
    (h : ∀ α < r, ∀ᶠ i in (R.U : Filter ℕ),
      R.J i * u i * Real.exp (z (α + 1) i) ≤ Real.exp (z α i)) :
    ∀ᶠ i in (R.U : Filter ℕ), |((u ^ r) i : ℝ)| * Real.exp (z r i) ≤ Real.exp (z 0 i) := by
  have step : ∀ k ≤ r, ∀ᶠ i in (R.U : Filter ℕ),
      (u i : ℝ) ^ k * Real.exp (z k i) ≤ Real.exp (z 0 i) := by
    intro k
    induction k with
    | zero => exact fun _ => Eventually.of_forall fun _ => by simp
    | succ k ih =>
      intro hk
      filter_upwards [ih (by omega), h k (by omega), tendstoFilter.eventually_ge_atTop 1]
        with i a b hJImpl
      have hu' : (0 : ℝ) ≤ u i := by exact_mod_cast hu i
      have hx : (u i : ℝ) * Real.exp (z (k + 1) i) ≤ Real.exp (z k i) :=
        (le_mul_of_one_le_left (by positivity) hJImpl).trans (by simpa only [mul_assoc] using b)
      calc (u i : ℝ) ^ (k + 1) * Real.exp (z (k + 1) i)
          = (u i : ℝ) ^ k * ((u i : ℝ) * Real.exp (z (k + 1) i)) := by ring
        _ ≤ (u i : ℝ) ^ k * Real.exp (z k i) := by gcongr
        _ ≤ _ := a
  filter_upwards [step r le_rfl] with i hi
  have hu' : (0 : ℝ) ≤ u i := by exact_mod_cast hu i
  simpa [Pi.pow_apply, abs_pow, abs_of_nonneg hu'] using hi

theorem finInfNonneg (𝔭 : valuationSubringInProof) (i : ℕ) : 0 ≤ 𝔭.finInf i := by
  cases 𝔭 <;> simp [valuationSubringInProof.finInf, coeffEqSupport]

noncomputable abbrev zModGtSub (R : UltrafilterFilterAtTopUniformOnData) (i : ℕ) : ℝ := Real.log (2 * R.J i ^ 2 * R.P₀ i)

theorem oneLePowLeCeilLe {i : ℕ} (hJImpl : 1 ≤ R.J i) : (1 : ℝ) ≤ R.P₀ i :=
  (one_le_pow₀ hJImpl).trans (Nat.le_ceil _)

theorem oneLePow_5 {i : ℕ} (hJImpl : 1 ≤ R.J i) : 1 ≤ 2 * R.J i ^ 2 * R.P₀ i := by
  have h₁ := oneLePowLeCeilLe hJImpl
  have h₂ : 1 ≤ R.J i ^ 2 := one_le_pow₀ hJImpl
  nlinarith

theorem expEqPow_3 {i : ℕ} (hJImpl : 1 ≤ R.J i) : Real.exp (zModGtSub R i) = 2 * R.J i ^ 2 * R.P₀ i :=
  Real.exp_log (by linarith [oneLePow_5 hJImpl])

theorem tendstoGtFilter_2 : Tendsto (fun i => zModGtSub R i / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have differentiableOnEqExp := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendstoFilter (R := R))).const_mul 13
  rw [mul_zero] at differentiableOnEqExp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds differentiableOnEqExp ?_ ?_ <;>
    filter_upwards [tendstoFilter.eventually_ge_atTop 4] with i hJImpl
  · exact div_nonneg (Real.log_nonneg (oneLePow_5 (by linarith))) (by linarith)
  have hP : (R.P₀ i : ℝ) ≤ 2 * R.J i ^ 10 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ R.J i ^ 10 by positivity)
    have := one_le_pow₀ (n := 10) (show 1 ≤ R.J i by linarith)
    unfold UltrafilterFilterAtTopUniformOnData.P₀
    linarith
  have hle : zModGtSub R i ≤ Real.log (R.J i ^ 13) := Real.log_le_log
    (by linarith [oneLePow_5 (R := R) (i := i) (by linarith)])
    (by nlinarith [pow_pos (show 0 < R.J i by linarith) 12])
  rw [Real.log_pow] at hle
  simp only [Function.comp_apply, id, mul_div_assoc']
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (by linarith)

theorem addGt_19 {z : ℕ → ℝ} (h : R.FilterLogCondition z) (k : ℕ) :
    R.FilterLogCondition fun i => z i + k * zModGtSub R i := by
  obtain ⟨h0, c, hc, h1⟩ := h
  have ht := (tendstoGtFilter_2 (R := R)).const_mul (k : ℝ)
  rw [mul_zero] at ht
  refine ⟨?_, (c + 2) / 2, by linarith, ?_⟩ <;>
    filter_upwards [h0, h1, tendstoFilter.eventually_ge_atTop 1,
      ht.eventually (gt_mem_nhds (show (0 : ℝ) < (2 - c) / 2 by linarith))] with i a b hJImpl d
  · have := Real.log_nonneg (oneLePow_5 hJImpl)
    nlinarith
  rw [← mul_div_assoc, div_lt_iff₀ (by linarith)] at d
  nlinarith

variable {P : ℕ → ℕ}

private theorem powBoundInProof_1905 {i p : ℕ} (hp : p ∈ R.subInProof i) (hJImpl : 2 ≤ R.J i) :
    (p : ℝ) ≤ R.J i ^ 11 := by
  nlinarith [(R.primeLePow hp (by linarith)).2.2.1, pow_pos (show 0 < R.J i by linarith) 10]

theorem finInProof_4 (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subInProof i) : (valuationSubringInProof.fin P).SubringLamCondition R := by
  refine ⟨hP.mono fun i hi => (Finset.mem_filter.1 hi).2.two_le, ⟨11, ?_⟩, fun _ h => by cases h⟩
  filter_upwards [hP, tendstoFilter.eventually_ge_atTop 2] with i hi hJImpl
  rw [show (11 : ℝ) * R.J i = ((11 : ℕ) : ℝ) * R.J i by norm_num, Real.exp_nat_mul]
  simp only [coeffEqSupport, valuationSubringInProof.u, Int.cast_natCast, Nat.abs_cast]
  exact (powBoundInProof_1905 hi hJImpl).trans (pow_le_pow_left₀ (by linarith)
    (by linarith [Real.add_one_le_exp (R.J i)]) 11)

theorem oneLeExp (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subInProof i) {z : ℕ → ℝ}
    (hz : R.FilterLogCondition z) (r : ℕ) :
    ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ P i ^ r ∧ R.J i * (P i ^ r : ℕ) ≤ Real.exp (z i) := by
  filter_upwards [hP, hz.1, tendstoFilter.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendstoFilter).eventually_ge_atTop ((11 * r + 1 : ℕ) : ℝ)]
    with i hi hminImpl hJImpl (hL : _ ≤ Real.log (R.J i))
  refine ⟨Nat.one_le_pow _ _ (Finset.mem_filter.1 hi).2.pos, ?_⟩
  calc R.J i * ((P i ^ r : ℕ) : ℝ) ≤ R.J i * (R.J i ^ 11) ^ r := by
        push_cast; gcongr; exact powBoundInProof_1905 hi hJImpl
    _ = Real.exp ((11 * r + 1 : ℕ) * Real.log (R.J i)) := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith)]; ring
    _ ≤ Real.exp (z i) := Real.exp_le_exp.2 (by
        nlinarith [show R.logInProof_17 i = Real.log (R.J i) ^ 2 from rfl,
          Real.log_nonneg (by linarith : (1 : ℝ) ≤ R.J i)])

def adjoinRootMaximalIdeal (Q : ℕ → ℕ) (X X₂ : submoduleProjectiveVarieties) : submoduleProjectiveVarieties := fun i ω => (X₂ i ω - X i ω) / Q i

theorem locInProof_20 (Q : ℕ → ℕ) {X X₂ : submoduleProjectiveVarieties} (l : ∀ i, Loc (X i)) (l₂ : ∀ i, Loc (X₂ i)) (i : ℕ) :
    Loc (adjoinRootMaximalIdeal Q X X₂ i) :=
  ((l₂ i).evalEqZero (l i)).comp fun p => (p.1 - p.2) / (Q i : ℤ)

theorem realCondition {Q : ℕ → ℕ} {X X₂ : submoduleProjectiveVarieties} (h : R.RealZMODCondition Q X X₂) :
    R.RealCondition_2 X₂ (X + coeffEqSupport Q • adjoinRootMaximalIdeal Q X X₂) := by
  refine FilterRealCondition.mono h (fun _ => measureReal_nonneg) fun i => measureReal_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  intro hc
  apply hω
  simp only [Pi.add_apply, mulIdentity_127, adjoinRootMaximalIdeal, coeffEqSupport, Int.mul_ediv_cancel' hc.dvd]
  ring

theorem belowInProof_6 (Q : ℕ → ℕ) {X X₂ : submoduleProjectiveVarieties} {z} (h : R.MeasureUniformOnCondition X z) (h₂ : R.MeasureUniformOnCondition X₂ z)
    {N : ℕ → ℝ} (hN : ∀ᶠ i in (R.U : Filter ℕ), 2 * Real.exp (z i) ≤ N i) :
    R.BelowInProof (adjoinRootMaximalIdeal Q X X₂) N := by
  refine FilterRealCondition.mono' (h.finitePlaceEqFinrank.add h₂.finitePlaceEqFinrank) (Eventually.of_forall fun _ => measureReal_nonneg)
    (hN.mono fun i hi => (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _))
  have hq : |adjoinRootMaximalIdeal Q X X₂ i ω| ≤ |X₂ i ω| + |X i ω| :=
    (Int.abs_ediv_le_abs _ _).trans (abs_sub _ _)
  have hq' : |(adjoinRootMaximalIdeal Q X X₂ i ω : ℝ)| ≤ |(X₂ i ω : ℝ)| + |(X i ω : ℝ)| := by exact_mod_cast hq
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra hc
  simp only [not_or, not_lt] at hc
  linarith [hc.1, hc.2]

end ArithmeticProofFramework.Ultralimits.ProbabilityTheoryMeasurableIdTheory
