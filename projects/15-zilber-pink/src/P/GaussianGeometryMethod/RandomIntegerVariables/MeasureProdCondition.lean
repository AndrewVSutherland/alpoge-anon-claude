module

public import P.GaussianGeometryMethod.RandomIntegerVariables.Measure

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.IndexOfDiscreteTheory
open UltrafilterFilterAtTopUniformOnData

theorem fIdentity_5 {ι : Type} {l : Filter ι} {f a g : ι → ℝ} (ha : a =O[l] g) (h0 : ∀ i, 0 ≤ f i)
    (h : ∀ᶠ i in l, f i ≤ a i) : f =O[l] g := by
  have hfaImpl : f =O[l] a := by
    refine IsBigO.of_bound' ?_
    filter_upwards [h] with i hi
    rw [Real.norm_of_nonneg (h0 i)]
    exact le_trans hi (le_abs_self _)
  exact hfaImpl.trans ha

variable {R : UltrafilterFilterAtTopUniformOnData} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem mulOneDivIsBigOReflGt (C : ℝ) : R.FilterRealCondition fun i => C / R.J i := by
  have := (isBigO_refl (fun i => 1 / R.J i) (R.U : Filter ℕ)).const_mul_left C
  simpa only [mul_one_div, FilterRealCondition] using this

theorem valuePos_18 : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i :=
  Filter.Tendsto.eventually_gt_atTop tendstoFilter 0

theorem expGt_6 {z : ℕ → ℝ} {u : ℕ → ℕ} (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i ≤ Real.exp (z i)) :
    R.FilterRealCondition fun i => 2 * u i / Real.exp (z i) := by
  apply fIdentity_5 (mulOneDivIsBigOReflGt 2) (fun i => by positivity)
  filter_upwards [hu, valuePos_18] with i hi hJImpl
  rw [div_le_div_iff₀ (Real.exp_pos _) hJImpl]
  nlinarith

theorem measureMapMapGt {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] {Z : MixedSampleSpace → α}
    (l : Loc Z) (f : α → β) : (productUniformMeasure.map Z).map f = productUniformMeasure.map fun ω => f (Z ω) := by
  rw [Measure.map_map Measurable.of_discrete (measurableInProof l)]
  rfl

theorem discreteMeasurableSpaceLe {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] {Z : MixedSampleSpace → α} (l : Loc Z) (f : α → β) (p : Measure α) [IsProbabilityMeasure p] :
    fderivEqAdd (productUniformMeasure.map fun ω => f (Z ω)) (p.map f) ≤ fderivEqAdd (productUniformMeasure.map Z) p := by
  have := ciSupLeMapMeasureRealApplyLe (productUniformMeasure.map Z) p f
  rwa [measureMapMapGt l] at this

theorem measureIdentity_26 {Z : MixedSampleSpace → ℤ} (l : Loc Z) (p : Measure ℤ) [IsProbabilityMeasure p] :
    fderivEqAdd (productUniformMeasure.map fun ω (_ : Unit) => Z ω) (Measure.pi fun _ => p) = fderivEqAdd (productUniformMeasure.map Z) p := by
  have e := measurePreserving_funUnique p Unit
  apply le_antisymm
  · have h := discreteMeasurableSpaceLe l (MeasurableEquiv.funUnique Unit ℤ).symm p
    rw [e.symm.map_eq] at h
    exact h
  · have h := discreteMeasurableSpaceLe (l.comp fun x (_ : Unit) => x) (MeasurableEquiv.funUnique Unit ℤ) (Measure.pi fun _ => p)
    rw [e.map_eq] at h
    exact h

theorem locIff_2 {Z : submoduleProjectiveVarieties} {z} : R.MeasureUniformOnCondition Z z ↔
    (∀ i, Loc (Z i)) ∧ R.FilterLogCondition z ∧ R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map (Z i)) (measureInProof_4 (z i)) := by
  refine ⟨fun ⟨l, hz, h⟩ => ⟨l (), hz (), ?_⟩, fun ⟨l, hz, h⟩ => ⟨fun _ => l, fun _ => hz, ?_⟩⟩
  · simpa only [measureIdentity_26 (l () _)] using h
  · simpa only [measureIdentity_26 (l _)] using h

def MeasureProdCondition (R : UltrafilterFilterAtTopUniformOnData) (Z : submoduleProjectiveVarieties) (z : ℕ → ℝ) (V : τ → submoduleProjectiveVarieties) : Prop :=
  R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map fun ω => (Z i ω, fun β => V β i ω)) ((measureInProof_4 (z i)).prod (productUniformMeasure.map fun ω β => V β i ω))

theorem fIdentityLocIff {Z : submoduleProjectiveVarieties} {z} {V : τ → submoduleProjectiveVarieties} (h : R.MeasureUniformOnCondition Z z) (hi : R.ProdRealCondition Z V) : MeasureProdCondition R Z z V := by
  have hs := (locIff_2.1 h).2.2
  apply fIdentity_5 (hi.add hs) (fun _ => valueNonneg_27 _ _) (Eventually.of_forall fun i => ?_)
  set ElimSubmonoidCondition := productUniformMeasure.map fun ω β => V β i ω
  have step := addBound_17 (productUniformMeasure.map fun ω => (Z i ω, fun β => V β i ω)) ((productUniformMeasure.map (Z i)).prod ElimSubmonoidCondition)
    ((measureInProof_4 (z i)).prod ElimSubmonoidCondition)
  have hprodImpl : fderivEqAdd ((productUniformMeasure.map (Z i)).prod ElimSubmonoidCondition) ((measureInProof_4 (z i)).prod ElimSubmonoidCondition) ≤ fderivEqAdd (productUniformMeasure.map (Z i)) (measureInProof_4 (z i)) := by
    simpa using prodLeAdd (productUniformMeasure.map (Z i)) (measureInProof_4 (z i)) ElimSubmonoidCondition ElimSubmonoidCondition
  exact step.trans (add_le_add le_rfl hprodImpl)

theorem MeasureProdCondition.measureFIdentity {Z : submoduleProjectiveVarieties} {z} {V : τ → submoduleProjectiveVarieties} (h : MeasureProdCondition R Z z V) (l : ∀ i, Loc (Z i))
    (l' : ∀ β i, Loc (V β i)) (hz : R.FilterLogCondition z) : R.MeasureUniformOnCondition Z z ∧ R.ProdRealCondition Z V := by
  have hZImpl : R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map (Z i)) (measureInProof_4 (z i)) := by
    apply fIdentity_5 h (fun _ => valueNonneg_27 _ _) (Eventually.of_forall fun i => ?_)
    have hf := discreteMeasurableSpaceLe ((l i).evalEqZero (ResidueGeometry.Loc.productSubmodules fun β => l' β i)) Prod.fst
      ((measureInProof_4 (z i)).prod (productUniformMeasure.map fun ω β => V β i ω))
    rw [Measure.map_fst_prod, measure_univ, one_smul] at hf
    exact hf
  refine ⟨locIff_2.2 ⟨l, hz, hZImpl⟩, ?_⟩
  apply fIdentity_5 (h.add hZImpl) (fun _ => valueNonneg_27 _ _) (Eventually.of_forall fun i => ?_)
  set ElimSubmonoidCondition := productUniformMeasure.map fun ω β => V β i ω
  have step := addBound_17 (productUniformMeasure.map fun ω => (Z i ω, fun β => V β i ω)) ((measureInProof_4 (z i)).prod ElimSubmonoidCondition)
    ((productUniformMeasure.map (Z i)).prod ElimSubmonoidCondition)
  have hprodImpl : fderivEqAdd ((measureInProof_4 (z i)).prod ElimSubmonoidCondition) ((productUniformMeasure.map (Z i)).prod ElimSubmonoidCondition) ≤ fderivEqAdd (productUniformMeasure.map (Z i)) (measureInProof_4 (z i)) := by
    rw [absSubCommMeasureEq (productUniformMeasure.map (Z i))]
    simpa using prodLeAdd (measureInProof_4 (z i)) (productUniformMeasure.map (Z i)) ElimSubmonoidCondition ElimSubmonoidCondition
  exact step.trans (add_le_add le_rfl hprodImpl)

section Index
variable {β : Type} [MeasurableSpace β] [DiscreteMeasurableSpace β] [Countable β]

theorem measureBound_3 {Z : MixedSampleSpace → ℤ} {V : MixedSampleSpace → β} (l : Loc Z) (l' : Loc V) (z : ℝ) (f : β → ℤ) (N : ℝ) :
    fderivEqAdd (productUniformMeasure.map fun ω => (Z ω + f (V ω), V ω)) ((measureInProof_4 z).prod (productUniformMeasure.map V)) ≤
      fderivEqAdd (productUniformMeasure.map fun ω => (Z ω, V ω)) ((measureInProof_4 z).prod (productUniformMeasure.map V)) +
        (2 * |N| / Real.exp z + productUniformMeasure.real {ω | N < |(f (V ω) : ℝ)|}) := by
  set g : ℤ × β → ℤ × β := fun c => (c.1 + f c.2, c.2)
  have hOneBound_24 := discreteMeasurableSpaceLe (l.evalEqZero l') g ((measureInProof_4 z).prod (productUniformMeasure.map V))
  have hOneBound_31 : fderivEqAdd (((measureInProof_4 z).prod (productUniformMeasure.map V)).map g) ((measureInProof_4 z).prod (productUniformMeasure.map V)) ≤
      2 * |N| / Real.exp z + productUniformMeasure.real {ω | N < |(f (V ω) : ℝ)|} := by
    have prodMulDistribHprod : ∀ v ∉ {v | N < |(f v : ℝ)|}, fderivEqAdd ((measureInProof_4 z).map fun x => x + f v) (measureInProof_4 z) ≤ 2 * |N| / Real.exp z := by
      intro v hvImpl
      have hN : |(f v : ℝ)| ≤ |N| := le_trans (not_lt.1 hvImpl) (le_abs_self N)
      calc _ ≤ _ := measureLeExp_2 z (f v)
        _ ≤ _ := by gcongr
    refine (prodLeReal (measureInProof_4 z) (measureInProof_4 z) (productUniformMeasure.map V) (fun v x => x + f v) {v | N < |(f v : ℝ)|}
      (ε := 2 * |N| / Real.exp z) (by positivity) prodMulDistribHprod).trans (le_of_eq ?_)
    rw [map_measureReal_apply (measurableInProof l') MeasurableSet.of_discrete]
    rfl
  exact (addBound_17 _ _ _).trans (add_le_add hOneBound_24 hOneBound_31)

theorem prodBound_5 {α γ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [Countable α]
    [MeasurableSpace γ] [DiscreteMeasurableSpace γ] [Countable γ] {Z : MixedSampleSpace → α} {V : MixedSampleSpace → β} (l : Loc Z) (l' : Loc V)
    (p : Measure α) [IsProbabilityMeasure p] (p' : Measure γ) [IsProbabilityMeasure p'] (f : α → γ) :
    fderivEqAdd (productUniformMeasure.map fun ω => (f (Z ω), V ω)) (p'.prod (productUniformMeasure.map V)) ≤
      fderivEqAdd (productUniformMeasure.map fun ω => (Z ω, V ω)) (p.prod (productUniformMeasure.map V)) + fderivEqAdd (p.map f) p' := by
  have hOneBound_24 := discreteMeasurableSpaceLe (l.evalEqZero l') (Prod.map f id) (p.prod (productUniformMeasure.map V))
  have hOneBound_31 : fderivEqAdd ((p.prod (productUniformMeasure.map V)).map (Prod.map f id)) (p'.prod (productUniformMeasure.map V)) ≤ fderivEqAdd (p.map f) p' := by
    rw [← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id, Measure.map_id]
    simpa using prodLeAdd (p.map f) p' (productUniformMeasure.map V) (productUniformMeasure.map V)
  exact (addBound_17 _ _ _).trans (add_le_add hOneBound_24 hOneBound_31)

theorem prodLeMeasure {W X : MixedSampleSpace → ℤ} {V : MixedSampleSpace → β} (liftInProof : Loc W) (l : Loc X) (l' : Loc V) (x : ℝ) {Q : ℕ}
    (hQ : 1 ≤ Q) (hi : IndepFun W (fun ω => (X ω, V ω)) productUniformMeasure) :
    fderivEqAdd (productUniformMeasure.map fun ω => ((W ω / (Q : ℤ), X ω % (Q : ℤ)), V ω)) ((measureInProof_10 x Q).prod (productUniformMeasure.map V)) ≤
      (fderivEqAdd (productUniformMeasure.map W) (measureInProof_4 x) + 2 * Q / Real.exp x) +
        (fderivEqAdd (productUniformMeasure.map fun ω => (X ω, V ω)) ((measureInProof_4 x).prod (productUniformMeasure.map V)) + 2 * Q / Real.exp x) := by
  have := isProbabilityMeasureMeasure (u := Q) (by exact_mod_cast hQ)
  have lq : Loc fun ω => W ω / (Q : ℤ) := liftInProof.comp (· / (Q : ℤ))
  have mulMemToSubmodule : Loc fun ω => (X ω % (Q : ℤ), V ω) := (l.comp (· % (Q : ℤ))).evalEqZero l'
  have hind : IndepFun (fun ω => W ω / (Q : ℤ)) (fun ω => (X ω % (Q : ℤ), V ω)) productUniformMeasure :=
    hi.comp (φ := (· / (Q : ℤ))) (ψ := Prod.map (· % (Q : ℤ)) id) Measurable.of_discrete Measurable.of_discrete
  have hassoc := discreteMeasurableSpaceLe (lq.evalEqZero mulMemToSubmodule) MeasurableEquiv.prodAssoc.symm
    ((measureInProof_4 (x - Real.log Q)).prod ((measureInProof_6 Q).prod (productUniformMeasure.map V)))
  rw [← Measure.prodAssoc_prod, MeasurableEquiv.map_symm_map, Measure.prodAssoc_prod] at hassoc
  apply hassoc.trans
  rw [show productUniformMeasure.map (ResidueGeometry.pairVariables _ _) = _ from hind.map_prod_eq_prod_map_map (measurableInProof lq).aemeasurable
    (measurableInProof mulMemToSubmodule).aemeasurable]
  apply (prodLeAdd _ _ _ _).trans
  apply add_le_add
  · exact (addBound_17 _ _ _).trans (add_le_add (discreteMeasurableSpaceLe liftInProof (· / (Q : ℤ)) _) (measureLeExp_6 x hQ))
  · exact (prodBound_5 l l' _ _ (· % (Q : ℤ))).trans (add_le_add le_rfl (measureLeExp x hQ))
end Index

theorem optionFinCases_2 {X Y : submoduleProjectiveVarieties} {x y} (hX : R.MeasureUniformOnCondition X x) (hY : R.MeasureUniformOnCondition Y y) (h : R.ProdRealCondition X fun _ : Unit => Y) :
    R.LocMeasureCondition_2 ![X, Y] ![x, y] := by
  have hc := (LocMeasureCondition_2.option hY hX h).comp ⟨![none, some ()], by decide⟩
  convert hc using 1 <;> funext a <;> fin_cases a <;> rfl

end ArithmeticProofFramework.Ultralimits.IndexOfDiscreteTheory
