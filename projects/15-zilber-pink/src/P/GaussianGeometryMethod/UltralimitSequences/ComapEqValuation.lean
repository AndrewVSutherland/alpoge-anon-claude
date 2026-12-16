module

public import P.GaussianGeometryMethod.UltralimitSequences.DistLePow
public import P.AbcPolynomialMethod.GeneralPosition.TightAtom
public import P.GaussianGeometryMethod.UltralimitSequences.DifferentiableOnIccCondition
import P.GaussianGeometryMethod.UltralimitSequences.AdjoinRootMaximalIdeal
import P.GaussianGeometryMethod.UltralimitSequences.SubfieldGtElim

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.PrimePowerModules.FramesWeightsTheory
open Ultralimits Ultralimits.UltrafilterFilterAtTopUniformOnData

section Frames
variable {n : ℕ}

theorem zIdentity_14 (Z : matrixInProof_2 n → submoduleProjectiveVarieties) : finrankIdentity (0 : Pt uniformOnInProof) Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [finrankIdentity]

def isTranscendenceBasisElim_2 (s : Finset (FamElimInrDepNilData n)) (y : Pt uniformOnInProof) (Z : matrixInProof_2 n → submoduleProjectiveVarieties) : matrixInProof_2 n → submoduleProjectiveVarieties
  | (β, false) => if β ∈ s then Z (β, false) + y β.submatrixIdentity • Z (β, true) else Z (β, false)
  | (β, true) => Z (β, true)

theorem emptyEqZ (y : Pt uniformOnInProof) (Z : matrixInProof_2 n → submoduleProjectiveVarieties) : isTranscendenceBasisElim_2 ∅ y Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [isTranscendenceBasisElim_2]

theorem univEqFinrankIdentity_2 (y : Pt uniformOnInProof) (Z : matrixInProof_2 n → submoduleProjectiveVarieties) : isTranscendenceBasisElim_2 Finset.univ y Z = finrankIdentity y Z := by
  funext ⟨β, b⟩
  cases b <;> simp [isTranscendenceBasisElim_2, finrankIdentity]

theorem insertIdentity_6 {s : Finset (FamElimInrDepNilData n)} {β : FamElimInrDepNilData n} (hβ : β ∉ s) (y : Pt uniformOnInProof) (Z : matrixInProof_2 n → submoduleProjectiveVarieties) :
    isTranscendenceBasisElim_2 (insert β s) y Z = MeasureRealNonnegMeasureRealMonoTheory.mvPolynomialDvdAeval (β, false) (β, true) (y β.submatrixIdentity) (isTranscendenceBasisElim_2 s y Z) := by
  funext ⟨α, b⟩
  cases b
  · by_cases h : α = β
    · subst h
      simp [isTranscendenceBasisElim_2, MeasureRealNonnegMeasureRealMonoTheory.mvPolynomialDvdAeval, hβ]
    · simp [isTranscendenceBasisElim_2, MeasureRealNonnegMeasureRealMonoTheory.mvPolynomialDvdAeval, h]
  · simp [isTranscendenceBasisElim_2, MeasureRealNonnegMeasureRealMonoTheory.mvPolynomialDvdAeval]

theorem finrankIdentityDep_3 {P : (matrixInProof_2 n → submoduleProjectiveVarieties) → Prop} {y : Pt uniformOnInProof} {Z : matrixInProof_2 n → submoduleProjectiveVarieties} (base : P Z)
    (step : ∀ V β, P V → P (MeasureRealNonnegMeasureRealMonoTheory.mvPolynomialDvdAeval (β, false) (β, true) (y β.submatrixIdentity) V)) : P (finrankIdentity y Z) := by
  have key : ∀ s : Finset (FamElimInrDepNilData n), P (isTranscendenceBasisElim_2 s y Z) := by
    intro s
    refine Finset.induction_on s (by simpa [emptyEqZ] using base) ?_
    intro β s hβ ih
    rw [insertIdentity_6 hβ]
    exact step _ _ ih
  simpa [univEqFinrankIdentity_2] using key Finset.univ

def matrixInProof_388 {A : Type} [CommRing A] (y : Pt A) : (matrixInProof_2 n → A) →+ (matrixInProof_2 n → A) where
  toFun := finrankIdentity y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [finrankIdentity]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [finrankIdentity, Pi.add_apply, smul_eq_mul]
      ring
    · rfl

theorem surjectiveDep {A : Type} [CommRing A] (y : Pt A) :
    Function.Surjective (matrixInProof_388 (n := n) y) := by
  intro v
  refine ⟨finrankIdentity (-y) v, ?_⟩
  funext ⟨β, b⟩
  cases b
  · show finrankIdentity y (finrankIdentity (-y) v) (β, false) = v (β, false)
    simp only [finrankIdentity, Pi.neg_apply, smul_eq_mul]
    ring
  · rfl

end Frames

section Weights
variable {n : ℕ}

theorem iffCastSuccLtLast {β : FamElimInrDepNilData n} : β.submatrixIdentity = 6 ↔ β = none := by
  rcases β with _ | ⟨a, j⟩
  · simp [FamElimInrDepNilData.submatrixIdentity]
  · have : a.castSucc ≠ (6 : Fin 7) := by fin_cases a <;> decide
    simp [FamElimInrDepNilData.submatrixIdentity, this]

theorem nStrictBound_2 (hn : 0 < n) (β : FamElimInrDepNilData n) : β.matrixDep < n := by
  rcases β with _ | ⟨a, j⟩
  · simpa [FamElimInrDepNilData.matrixDep] using hn
  · simp [FamElimInrDepNilData.matrixDep]

def valuationIdentity (hn : 0 < n) (β : FamElimInrDepNilData n) : Fin n := ⟨β.matrixDep, nStrictBound_2 hn β⟩

def comapEqValuation (s t : FamElimInrDepNilData n → ℝ≥0) (α : matrixInProof_2 n) : ℝ≥0 := if α.2 then t α.1 else s α.1

theorem depInProof_40 (hn : 0 < n) (s t : FamElimInrDepNilData n → ℝ≥0) :
    wt s t = elimInProof_19 (fun α => valuationIdentity hn α.1) (comapEqValuation s t) := by
  funext ⟨⟨β, b⟩, j⟩
  simp [wt, elimInProof_19, elimInProof_7, valuationIdentity, comapEqValuation, Fin.ext_iff]

theorem depEqElim (hn : 0 < n) (s t : FamElimInrDepNilData n → ℝ≥0) (β : FamElimInrDepNilData n) (j : Fin n) :
    wt s t ((β, false), j) = elimInProof_7 (valuationIdentity hn β) (s β) j := by
  simp [wt, elimInProof_7, valuationIdentity, Fin.ext_iff]

theorem depEqElim_2 (hn : 0 < n) (s t : FamElimInrDepNilData n → ℝ≥0) (β : FamElimInrDepNilData n) (j : Fin n) :
    wt s t ((β, true), j) = elimInProof_7 (valuationIdentity hn β) (t β) j := by
  simp [wt, elimInProof_7, valuationIdentity, Fin.ext_iff]

theorem depInProof_22 (s s' t t' : FamElimInrDepNilData n → ℝ≥0) : wt (s + s') (t + t') = wt s t + wt s' t' := by
  funext q
  simp only [wt, Pi.add_apply]
  split_ifs <;> simp

theorem depInProof_36 (ξ : ℝ≥0) (s t : FamElimInrDepNilData n → ℝ≥0) : wt (ξ • s) (ξ • t) = ξ • wt s t := by
  funext q
  simp only [wt, Pi.smul_apply]
  split_ifs <;> simp

theorem depInProof_38 (hn : 0 < n) {s t : FamElimInrDepNilData n → ℝ≥0} : wt s t = 0 ↔ s = 0 ∧ t = 0 := by
  constructor
  · intro h
    refine ⟨funext fun β => ?_, funext fun β => ?_⟩
    · simpa [depEqElim hn, elimInProof_7] using congrFun h ((β, false), valuationIdentity hn β)
    · simpa [depEqElim_2 hn, elimInProof_7] using congrFun h ((β, true), valuationIdentity hn β)
  · rintro ⟨rfl, rfl⟩
    funext q
    simp [wt]

theorem elimIdentity_20 (hn : 0 < n) {s : FamElimInrDepNilData n → ℝ≥0} (hs : ∀ β, s β = if FamElimInrDepNilData.submatrixIdentity β = 6 then 1 else 0) :
    wt s 0 = fun p => if p.1 = (none, false) then elimInProof_7 (valuationIdentity hn none) 1 p.2 else 0 := by
  funext ⟨⟨β, b⟩, j⟩
  cases b
  · rw [depEqElim hn, hs β]
    rcases β with _ | ⟨a, k⟩
    · simp [FamElimInrDepNilData.submatrixIdentity]
    · have : a.castSucc ≠ (6 : Fin 7) := by fin_cases a <;> decide
      simp [FamElimInrDepNilData.submatrixIdentity, this, elimInProof_7]
  · simp [wt]

end Weights

theorem aEqZero_7 {R : UltrafilterFilterAtTopUniformOnData} (W : ConeActMulActionDepthData R) {σ : Type} [Fintype σ] {Z : σ → submoduleProjectiveVarieties}
    (h : ConeActMulActionDepthData.FamImpl R Z)
    {a : σ × Fin R.n → ℝ≥0} (e : W.K Z a = 0) : a = 0 := by
  classical
  obtain ⟨c, hc⟩ := W.combIdentity_2 Z h.1 h.2
  have hs := c.distEqSum a 0
  rw [hc, e, ← hc, c.combEqZero, dist_self, sumEqMin] at hs
  simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero] at hs
  have nn : ∀ α (j j' : Fin R.n), 0 ≤ (a (α, j) : ℝ) * a (α, j') * ((min (j : ℕ) j' + 1) * W.κ) :=
    fun _ _ _ => by have := W.hValuePos_7; positivity
  have hS : ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (a (α, j) : ℝ) * a (α, j') * ((min (j : ℕ) j' + 1) * W.κ) = 0 := by simpa using hs.symm
  funext ⟨α, j⟩
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun α _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun j' _ => nn α j j').1 hS α (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Finset.sum_nonneg fun j' _ =>
    nn α j j').1 h1 j (Finset.mem_univ _)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => nn α j j').1 h2 j (Finset.mem_univ _)
  have hp : (0 : ℝ) < (min (j : ℕ) j + 1) * W.κ := by have := W.hValuePos_7; positivity
  have : (a (α, j) : ℝ) = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact mul_self_eq_zero.1 h
    · exact absurd h hp.ne'
  simpa using this

variable {R : UltrafilterFilterAtTopUniformOnData}

theorem tendstoGtLog_26 : Tendsto (fun i => R.logInProof_17 i / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
    (Ultralimits.UltrafilterFilterAtTopUniformOnData.tendstoFilter (R := R))
  refine h.congr fun i => ?_
  simp [Function.comp, UltrafilterFilterAtTopUniformOnData.logInProof_17]

theorem tendstoGtFilter_4 (t : ℝ) : Tendsto (fun i => t * R.J i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(Ultralimits.UltrafilterFilterAtTopUniformOnData.tendstoFilter (R := R)).eventually_gt_atTop 0] with i hi
  rw [mul_div_assoc, div_self hi.ne', mul_one]

theorem logEqZero : R.FilterLogCondition R.logInProof_17 ∧ R.logHeightLeFinrank_2 R.logInProof_17 = 0 := by
  exact Ultralimits.UltrafilterFilterAtTopUniformOnData.tIdentity_2 (Eventually.of_forall fun _ => le_rfl) (by norm_num)
    tendstoGtLog_26

theorem mulEqT {t : ℝ} (h0 : 0 < t) (h2 : t < 2) :
    R.FilterLogCondition (fun i => t * R.J i) ∧ R.logHeightLeFinrank_2 (fun i => t * R.J i) = t := by
  refine Ultralimits.UltrafilterFilterAtTopUniformOnData.tIdentity_2 ?_ h2 (tendstoGtFilter_4 t)
  filter_upwards [(tendstoGtLog_26 (R := R)).eventually (gt_mem_nhds h0),
    (Ultralimits.UltrafilterFilterAtTopUniformOnData.tendstoFilter (R := R)).eventually_gt_atTop 0] with i h1 hJImpl
  rw [div_lt_iff₀ hJImpl] at h1
  exact h1.le

theorem tendstoGtLog_4 {u : uniformOnInProof} (h : R.FilterExpCondition_2 u) :
    Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.logHeightLeFinrank_2 fun i => Real.log (max 1 |(u i : ℝ)|))) := by
  obtain ⟨C, hC⟩ := h
  refine Ultralimits.UltrafilterFilterAtTopUniformOnData.tendstoFilter_2 (C := |C|) ?_
  filter_upwards [hC, (Ultralimits.UltrafilterFilterAtTopUniformOnData.tendstoFilter (R := R)).eventually_gt_atTop 0] with i hi hJImpl
  have hAlgebraMapNeZero : 0 ≤ Real.log (max 1 |(u i : ℝ)|) := Real.log_nonneg (le_max_left _ _)
  have hl : Real.log (max 1 |(u i : ℝ)|) ≤ |C| * R.J i := by
    rcases le_total 1 |(u i : ℝ)| with h1 | h1
    · rw [max_eq_right h1]
      calc Real.log |(u i : ℝ)| ≤ C * R.J i := by
            rw [Real.log_le_iff_le_exp (by linarith)]; exact hi
        _ ≤ |C| * R.J i := mul_le_mul_of_nonneg_right (le_abs_self C) hJImpl.le
    · rw [max_eq_left h1, Real.log_one]; positivity
  rw [abs_div, abs_of_nonneg hAlgebraMapNeZero, abs_of_pos hJImpl, div_le_iff₀ hJImpl]
  exact hl

theorem tendstoGtLog_5 (c : ℤ) :
    Tendsto (fun i => Real.log (max 1 |(c : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop (Ultralimits.UltrafilterFilterAtTopUniformOnData.tendstoFilter (R := R))

theorem expBound_21 {u : uniformOnInProof} {r t : ℝ}
    (h : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 r))
    (ht : r < t) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (R.logInProof_17 i) ≤ Real.exp (t * R.J i) := by
  have hA := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (Ultralimits.UltrafilterFilterAtTopUniformOnData.tendstoFilter (R := R))
  have h2 : Tendsto (fun i => (Real.log (R.J i) + R.logInProof_17 i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
    have := hA.add (tendstoGtLog_26 (R := R))
    rw [add_zero] at this
    refine this.congr fun i => ?_
    simp [Function.comp, add_div]
  have h1 := h.eventually (gt_mem_nhds (show r < r + (t - r) / 2 by linarith))
  have h3 := h2.eventually (gt_mem_nhds (show (0 : ℝ) < (t - r) / 2 by linarith))
  filter_upwards [h1, h3, (Ultralimits.UltrafilterFilterAtTopUniformOnData.tendstoFilter (R := R)).eventually_gt_atTop 0] with i h1 h3 hJImpl
  rw [div_lt_iff₀ hJImpl] at h1 h3
  have hm : 0 < max 1 |(u i : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc R.J i * |(u i : ℝ)| * Real.exp (R.logInProof_17 i)
      ≤ R.J i * max 1 |(u i : ℝ)| * Real.exp (R.logInProof_17 i) := by gcongr; exact le_max_right _ _
    _ = Real.exp (Real.log (R.J i) + Real.log (max 1 |(u i : ℝ)|) + R.logInProof_17 i) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hJImpl, Real.exp_log hm]
    _ ≤ Real.exp (t * R.J i) := Real.exp_le_exp.2 (by linarith)

theorem filterUpwardsExpBound {X : submoduleProjectiveVarieties} (h : R.MeasureUniformOnCondition X R.logInProof_17) (c : ℤ) : R.MatrixDerivationCondition ((c : uniformOnInProof) • X) := by
  intro ε hε
  refine MeasureRealNonnegMeasureRealMonoTheory.belowInProof_2 h.finitePlaceEqFinrank _ ?_
  filter_upwards [expBound_21 (u := fun _ => c) (tendstoGtLog_5 c) hε,
    (Ultralimits.UltrafilterFilterAtTopUniformOnData.tendstoFilter (R := R)).eventually_ge_atTop 1] with i hi hJImpl
  have e : |((c : uniformOnInProof) i : ℝ)| = |(c : ℝ)| := by simp
  rw [e]
  calc |(c : ℝ)| * Real.exp (R.logInProof_17 i) ≤ R.J i * |(c : ℝ)| * Real.exp (R.logInProof_17 i) := by
        rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hJImpl
    _ ≤ _ := hi

theorem prodGt_11 {σ : Type} [Fintype σ] {Z : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z)
    {α γ : σ} (hNeInProof : γ ≠ α)
    (u : uniformOnInProof) : R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map fun ω => (Z α i ω, (u • Z γ) i ω))
      ((productUniformMeasure.map (Z α i)).prod (productUniformMeasure.map ((u • Z γ) i))) := by
  classical
  obtain ⟨hl, -, hn⟩ := h
  refine (hn.algebraMapInProof_6 3).mono (fun i => valueNonneg_27 _ _) fun i => ?_
  have hg : Measurable fun ω α => Z α i ω := measurableGt_2 fun α => hl α i
  set P := productUniformMeasure.map fun ω α => Z α i ω
  set Q := Measure.pi fun α => measureInProof_4 (z α i)
  let f : (σ → ℤ) → ℤ × ℤ := fun v => (v α, u i * v γ)
  let fa : (σ → ℤ) → ℤ := fun v => v α
  let traceEqZero : (σ → ℤ) → ℤ := fun v => u i * v γ
  have memSupportIffCoeffSum : Measurable f := Measurable.of_discrete
  have hMeasurableIdentity_10 : Measurable fa := Measurable.of_discrete
  have hMeasurableIdentity_7 : Measurable traceEqZero := Measurable.of_discrete
  have e1 : productUniformMeasure.map (fun ω => (Z α i ω, (u • Z γ) i ω)) = P.map f := by
    rw [Measure.map_map memSupportIffCoeffSum hg]; rfl
  have e2 : productUniformMeasure.map (Z α i) = P.map fa := by rw [Measure.map_map hMeasurableIdentity_10 hg]; rfl
  have e3Impl : productUniformMeasure.map ((u • Z γ) i) = P.map traceEqZero := by rw [Measure.map_map hMeasurableIdentity_7 hg]; rfl
  have mm : Measurable fun x : ℤ => u i * x := Measurable.of_discrete
  have e4 : Q.map f = (Q.map fa).prod (Q.map traceEqZero) := by
    have hf : f = Prod.map id (fun x : ℤ => u i * x) ∘ fun v => (v α, v γ) := rfl
    have hc : traceEqZero = (fun x : ℤ => u i * x) ∘ Function.eval γ := rfl
    rw [hf, ← Measure.map_map (measurable_id.prodMap mm) Measurable.of_discrete,
      Ultralimits.OfDiscreteFiniteIcoTheory.measureEqProd_2 _ hNeInProof.symm, ← Measure.map_prod_map _ _ measurable_id mm, hc,
      ← Measure.map_map mm (measurable_pi_apply γ)]
    simp [Q, fa, Measure.pi_map_eval]
  rw [e1, e2, e3Impl]
  have t1 : fderivEqAdd (P.map f) (Q.map f) ≤ fderivEqAdd P Q := ciSupLeMapMeasureRealApplyLe P Q f
  have t2 : fderivEqAdd (Q.map fa) (P.map fa) ≤ fderivEqAdd Q P := ciSupLeMapMeasureRealApplyLe Q P fa
  have t3Impl : fderivEqAdd (Q.map traceEqZero) (P.map traceEqZero) ≤ fderivEqAdd Q P := ciSupLeMapMeasureRealApplyLe Q P traceEqZero
  have univPiFinset := prodLeAdd (Q.map fa) (P.map fa) (Q.map traceEqZero) (P.map traceEqZero)
  have ltOfLeOfNeSubAddCancel := addBound_17 (P.map f) (Q.map f) ((P.map fa).prod (P.map traceEqZero))
  rw [e4] at t1 ltOfLeOfNeSubAddCancel
  rw [absSubCommMeasureEq Q P] at t2 t3Impl
  linarith

end ArithmeticProofFramework.PrimePowerModules.FramesWeightsTheory
