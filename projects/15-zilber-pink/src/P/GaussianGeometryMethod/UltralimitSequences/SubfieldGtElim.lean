module
public import P.GaussianGeometryMethod.RandomIntegerVariables.LinearIndependentIdentity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.OfDiscreteFiniteIcoTheory
open UltrafilterFilterAtTopUniformOnData IndexOfDiscreteTheory

variable {R : UltrafilterFilterAtTopUniformOnData} {σ κ τ : Type} [Fintype σ] [Fintype κ] [Fintype τ]

theorem tendstoGtLog_8 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendstoFilter

theorem oneLeLog_13 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Real.log (R.J i) := by
  filter_upwards [tendstoFilter.eventually_ge_atTop (Real.exp 1)] with i hi
  exact (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le hi)).2 hi

theorem expBound_138 {z : ℕ → ℝ} (hz : R.FilterLogCondition z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i ≤ Real.exp (z i) := by
  filter_upwards [hz.1, oneLeLog_13, valuePos_18] with i hz hl hJImpl
  rw [← Real.log_le_iff_le_exp hJImpl]
  unfold UltrafilterFilterAtTopUniformOnData.logInProof_17 at hz
  nlinarith

theorem expGt_4 {x y : ℕ → ℝ} {a c : ℕ → ℕ} (hx : R.FilterLogCondition x) (h : ∀ᶠ i in (R.U : Filter ℕ),
    1 ≤ c i ∧ R.J i * c i ≤ Real.exp (y i) ∧ R.J i * (a i * Real.exp (y i)) ≤ c i * Real.exp (x i)) :
    R.FilterRealCondition fun i => 2 * (a i * Real.exp (y i) / c i + 1) / Real.exp (x i) + 2 * c i / Real.exp (y i) +
      2 * c i / Real.exp (x i + Real.log (c i)) := by
  refine fIdentity_5 (mulOneDivIsBigOReflGt 8) (fun i => by positivity) ?_
  filter_upwards [h, expBound_138 hx, valuePos_18] with i ⟨hc, h1, h2⟩ hxJ hJImpl
  have hc0 : (0 : ℝ) < c i := Nat.cast_pos.2 (by omega)
  have hA : a i * Real.exp (y i) / c i * R.J i ≤ Real.exp (x i) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc0]
    linarith
  have t1 : 2 * (a i * Real.exp (y i) / c i + 1) / Real.exp (x i) ≤ 4 / R.J i := by
    rw [div_le_div_iff₀ (Real.exp_pos _) hJImpl]
    nlinarith
  have t2 : 2 * (c i : ℝ) / Real.exp (y i) ≤ 2 / R.J i := by
    rw [div_le_div_iff₀ (Real.exp_pos _) hJImpl]
    nlinarith
  have t3Impl : 2 * (c i : ℝ) / Real.exp (x i + Real.log (c i)) ≤ 2 / R.J i := by
    rw [Real.exp_add, Real.exp_log hc0, div_le_div_iff₀ (by positivity) hJImpl]
    nlinarith
  have : (8 : ℝ) / R.J i = 4 / R.J i + 2 / R.J i + 2 / R.J i := by ring
  linarith

theorem measureEqProd_2 (μ : σ → Measure ℤ) [∀ α, IsProbabilityMeasure (μ α)] {α γ : σ} (hNeInProof : α ≠ γ) :
    (Measure.pi μ).map (fun v => (v α, v γ)) = (μ α).prod (μ γ) := by
  have h := (iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id).indepFun hNeInProof
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply α).aemeasurable
    (measurable_pi_apply γ).aemeasurable] at h
  rw [h, (measurePreserving_eval μ α).map_eq, (measurePreserving_eval μ γ).map_eq]

theorem addGtLog_4 {Z : σ → submoduleProjectiveVarieties} {z : σ → ℕ → ℝ} (h : R.LocMeasureCondition_2 Z z) {α γ : σ} (hNeInProof : α ≠ γ) {a c : ℕ → ℕ}
    (hac : ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (a i) (c i))
    (hc : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ c i ∧ R.J i * c i ≤ Real.exp (z γ i) ∧
      R.J i * (a i * Real.exp (z γ i)) ≤ c i * Real.exp (z α i))
    (hs : R.FilterLogCondition fun i => z α i + Real.log (c i)) :
    R.MeasureUniformOnCondition (coeffEqSupport c • Z α + coeffEqSupport a • Z γ) fun i => z α i + Real.log (c i) := by
  have hm := h.measureGt_2 fun i v => (c i : ℤ) * v α + a i * v γ
  have hL : ∀ i, (coeffEqSupport c • Z α + coeffEqSupport a • Z γ) i = fun ω => (c i : ℤ) * Z α i ω + a i * Z γ i ω := fun i => by
    funext ω
    simp only [Pi.add_apply, mulIdentity_127]
  refine monoValueNonneg_4 (fun i => ?_) hs ?_
  · rw [hL i]
    exact ((h.1 α i).evalEqZero (h.1 γ i)).comp fun p : ℤ × ℤ => (c i : ℤ) * p.1 + a i * p.2
  refine fIdentity_5 (hm.add (expGt_4 (h.2.1 α) hc)) (fun _ => valueNonneg_27 _ _) ?_
  filter_upwards [hac, hc] with i hac hc
  have hmapImpl : (Measure.pi fun β => measureInProof_4 (z β i)).map (fun v => (c i : ℤ) * v α + a i * v γ) =
      ((measureInProof_4 (z α i)).prod (measureInProof_4 (z γ i))).map fun p : ℤ × ℤ => (c i : ℤ) * p.1 + a i * p.2 := by
    rw [← measureEqProd_2 (fun β => measureInProof_4 (z β i)) hNeInProof, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  refine (addBound_17 _ ((Measure.pi fun β => measureInProof_4 (z β i)).map fun v => (c i : ℤ) * v α + a i * v γ) _).trans
    (add_le_add (le_of_eq (by rw [hL i])) ?_)
  rw [hmapImpl]
  exact measureLeExp_7 _ _ hc.1 hac

theorem measureGt_3 {z : ℕ → ℝ} {t : ℝ} (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) {Q : ℕ → ℕ}
    (h1 : ∀ i, 1 ≤ Q i) (hE : R.FilterExpCondition_2 (coeffEqSupport Q)) (hQ : Q = 1 ∨ R.logHeightLeFinrank_2 (fun i => Real.log (Q i)) < t) :
    R.FilterRealCondition fun i => fderivEqAdd ((measureInProof_4 (z i)).map fun x => x % (Q i : ℤ)) (measureInProof_6 (Q i)) := by
  rcases hQ with rfl | hQ
  · simp only [Pi.one_apply, Nat.cast_one, measureIdentity_14, valueEqZero_39]
    exact zeroGt
  have differentiableOnEqExp := (tendstoGtLog_8 (R := R)).add hE.filterGtLog.1
  rw [zero_add] at differentiableOnEqExp
  refine fIdentity_5 (expGt_6 (z := z) (u := Q) ?_) (fun _ => valueNonneg_27 _ _)
    (Eventually.of_forall fun i => measureLeExp _ (h1 i))
  filter_upwards [differentiableOnEqExp.eventually_lt hz hQ, valuePos_18] with i hi hJImpl
  have hAevalGtElim : (0 : ℝ) < Q i := Nat.cast_pos.2 (h1 i)
  rw [← add_div, div_lt_div_iff_of_pos_right hJImpl] at hi
  calc R.J i * Q i = Real.exp (Real.log (R.J i) + Real.log (Q i)) := by
        rw [Real.exp_add, Real.exp_log hJImpl, Real.exp_log hAevalGtElim]
    _ ≤ Real.exp (z i) := Real.exp_le_exp.2 hi.le

theorem subfieldGtElim_2 {X Y : κ → submoduleProjectiveVarieties} {W : τ → submoduleProjectiveVarieties} {x y : ℕ → ℝ} {w : τ → ℕ → ℝ} {u : ℕ → ℕ}
    (h : R.LocMeasureCondition_2 (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w)))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (y i) ∧
      R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i)) {t t' : ℝ}
    (ht : Tendsto (fun i => (x i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t))
    (ht' : Tendsto (fun i => (y i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t')) :
    R.subfieldInProof_2 (Sum.elim (fun k => coeffEqSupport u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => t) (Sum.elim (fun _ => t') fun β => R.logHeightLeFinrank_2 (w β))) := by
  intro Q h1 hE hQ
  have hk := fun k : κ => (expGt_4 (a := fun _ => 1) (h.2.1 (.inl k)) hu).add
    ((measureGt_3 ht (h1 (.inl k)) (hE _) (hQ _)).add (measureGt_3 ht' (h1 (.inr (.inl k))) (hE _) (hQ _)))
  have hw := fun β : τ => measureGt_3 (h.2.1 (.inr (.inr β))).tendstoGtAtTop_5 (h1 (.inr (.inr β))) (hE _) (hQ _)
  unfold UltrafilterFilterAtTopUniformOnData.MeasureUniformOnCondition_3
  refine fIdentity_5 (h.2.2.add ((FilterRealCondition.mprInProof hk).add (FilterRealCondition.mprInProof hw))) (fun _ => valueNonneg_27 _ _) ?_
  filter_upwards [hu] with i hu
  have := fun s => isProbabilityMeasureMeasure (u := (Q s i : ℤ)) (by exact_mod_cast h1 s i)
  let φ : κ → ℤ × ℤ → ℤ × ℤ := fun k p =>
    ((u i * p.1 + p.2) % (Q (.inl k) i : ℤ), p.1 % (Q (.inr (.inl k)) i : ℤ))
  let ψ : τ → ℤ → ℤ := fun β v => v % (Q (.inr (.inr β)) i : ℤ)
  let F : (κ ⊕ κ ⊕ τ → ℤ) → κ ⊕ κ ⊕ τ → ℤ := fun v =>
    linearIndependentIdentity (fun k => φ k (v (.inl k), v (.inr (.inl k))), fun β => ψ β (v (.inr (.inr β))))
  have hF : (fun ω α => (Sum.elim (fun k => coeffEqSupport u • X k + Y k) (Sum.elim X W)) α i ω % (Q α i : ℤ)) =
      fun ω => F fun α => Sum.elim X (Sum.elim Y W) α i ω := by
    funext ω α
    rcases α with k | k | β <;> simp [F, φ, ψ, linearIndependentIdentity]
  rw [hF]
  refine (addBound_17 _ ((Measure.pi fun α => measureInProof_4
      (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w) α i)).map F) _).trans
    (add_le_add (discreteMeasurableSpaceLe (ResidueGeometry.Loc.productSubmodules fun α => h.1 α i) F _) ?_)
  refine (measureLeInl _ (fun α => measureInProof_6 (Q α i)) φ ψ).trans
    (add_le_add (Finset.sum_le_sum fun k _ => ?_) le_rfl)
  exact measureLeExp_5 (x i) (y i) hu.1 (by exact_mod_cast h1 _ i) (by exact_mod_cast h1 _ i)

end ArithmeticProofFramework.Ultralimits.OfDiscreteFiniteIcoTheory
