module
public import P.GaussianGeometryEstimates.Ultralimits.IsBigOCompTendsto
import P.GaussianGeometryMethod.RandomIntegerVariables.Box

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace ArithmeticProofFramework.Ultralimits.OfDiscreteFiniteIcoTheory

section General
variable {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] [DiscreteMeasurableSpace γ]

omit [DiscreteMeasurableSpace β] in
private theorem isProbabilityMeasureInProof_6 (p : Measure α) [IsProbabilityMeasure p] (f : α → β) :
    IsProbabilityMeasure (p.map f) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

theorem addBound_339 {p : Measure α} {q : Measure β} {r : Measure γ} [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure r] {f : α → β} {g : β → γ} {ε ε' : ℝ}
    (h : fderivEqAdd (p.map f) q ≤ ε) (h' : fderivEqAdd (q.map g) r ≤ ε') : fderivEqAdd (p.map fun x => g (f x)) r ≤ ε + ε' := by
  have := isProbabilityMeasureInProof_6 p f
  have := isProbabilityMeasureInProof_6 q g
  have := isProbabilityMeasureInProof_6 (p.map f) g
  rw [show p.map (fun x => g (f x)) = (p.map f).map g from
    (Measure.map_map Measurable.of_discrete Measurable.of_discrete).symm]
  exact (addBound_17 _ (q.map g) _).trans (add_le_add ((ciSupLeMapMeasureRealApplyLe _ _ g).trans h) h')

theorem uniformOnIdentity {A : Set α} (hA : A.Finite) {f : α → β} (hf : Set.InjOn f A) :
    (uniformOn A).map f = uniformOn (f '' A) := by
  ext S hS
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, map_measureReal_apply Measurable.of_discrete hS, uniformOnEqNcard hA,
    uniformOnEqNcard (hA.image f), ← Set.image_inter_preimage,
    (hf.mono Set.inter_subset_left).ncard_image, hf.ncard_image]

variable [Countable α] [Countable β] [Countable γ]

omit [Countable γ] in
theorem prodBound_20 (p : Measure α) (p' : Measure γ) (q : Measure β) [IsProbabilityMeasure p]
    [IsProbabilityMeasure p'] [IsProbabilityMeasure q] (f : α → γ) :
    fderivEqAdd ((p.prod q).map (Prod.map f id)) (p'.prod q) ≤ fderivEqAdd (p.map f) p' := by
  have := isProbabilityMeasureInProof_6 p f
  rw [← Measure.map_prod_map p q Measurable.of_discrete measurable_id, Measure.map_id]
  exact (prodLeAdd _ _ _ _).trans_eq (by rw [valueEqZero_39, add_zero])

theorem prodBound_23 (p : Measure α) (q : Measure β) (q' : Measure γ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure q'] (f : β → γ) :
    fderivEqAdd ((p.prod q).map (Prod.map id f)) (p.prod q') ≤ fderivEqAdd (q.map f) q' := by
  have := isProbabilityMeasureInProof_6 q f
  rw [← Measure.map_prod_map p q measurable_id Measurable.of_discrete, Measure.map_id]
  exact (prodLeAdd _ _ _ _).trans_eq (by rw [valueEqZero_39, zero_add])

theorem prodIdentity_83 (p : Measure α) (q : Measure β) (r : Measure γ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure r] :
    (p.prod (q.prod r)).map (fun v => ((v.1, v.2.2), v.2.1)) = (p.prod r).prod q := by
  refine Measure.ext_of_singleton fun ⟨⟨a, c⟩, b⟩ => ?_
  have e : (fun v : α × β × γ => ((v.1, v.2.2), v.2.1)) ⁻¹' {((a, c), b)} = {a} ×ˢ ({b} ×ˢ {c}) := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Prod.mk.injEq]
    tauto
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), e, Measure.prod_prod,
    Measure.prod_prod, ← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton,
    Measure.prod_prod, Measure.prod_prod]
  ring
end General

private theorem expHc {y : ℝ} {a c : ℕ} (hc : 1 ≤ c) {v : ℤ} (hvImpl : |(v : ℝ)| ≤ Real.exp y) :
    |((a * v / c : ℤ) : ℝ)| ≤ a * Real.exp y / c + 1 := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have h₁ : (((a * v / c : ℤ)) : ℝ) * c ≤ a * v := by exact_mod_cast Int.ediv_mul_le _ (by omega)
  have h₂ : (a * v : ℝ) < (((a * v / c : ℤ)) + 1) * c := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self _ (by omega)
  have h₃ := abs_le.mp hvImpl
  have h₄ : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h₅ := mul_le_mul_of_nonneg_left h₃.1 h₄
  have h₆ := mul_le_mul_of_nonneg_left h₃.2 h₄
  have key : |((a * v / c : ℤ) : ℝ) * c| ≤ a * Real.exp y + c := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [div_add_one hc'.ne', le_div_iff₀ hc']
  rwa [abs_mul, abs_of_pos hc'] at key

theorem measureIdentity_44 {Q a : ℤ} (hQ : 1 ≤ Q) (ha : IsCoprime Q a) (m : ℤ) :
    (measureInProof_6 Q).map (fun r => (a * r + m) % Q) = measureInProof_6 Q := by
  have hinj : Set.InjOn (fun r => (a * r + m) % Q) (Set.Ico 0 Q) := by
    intro r hr s hs h
    have h₁ : Q ∣ a * (s - r) := by
      have := Int.ModEq.dvd (h : Int.ModEq Q (a * r + m) (a * s + m))
      rwa [show a * s + m - (a * r + m) = a * (s - r) by ring] at this
    have h₂ : r % Q = s % Q := Int.modEq_iff_dvd.mpr (ha.dvd_of_dvd_mul_left h₁)
    rwa [Int.emod_eq_of_lt hr.1 hr.2, Int.emod_eq_of_lt hs.1 hs.2] at h₂
  have hmaps : Set.MapsTo (fun r => (a * r + m) % Q) (Set.Ico 0 Q) (Set.Ico 0 Q) :=
    fun r _ => ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  show (uniformOn (Set.Ico 0 Q)).map _ = uniformOn (Set.Ico 0 Q)
  rw [uniformOnIdentity (Set.finite_Ico 0 Q) hinj,
    (((Set.finite_Ico 0 Q).injOn_iff_bijOn_of_mapsTo hmaps).mp hinj).image_eq]

theorem measureBound_4 (p : Measure ℤ) [IsProbabilityMeasure p] {Q : ℤ} (hQ : 1 ≤ Q) (m : ℤ) :
    fderivEqAdd (p.map fun x => (m - x) % Q) (measureInProof_6 Q) ≤ fderivEqAdd (p.map fun x => x % Q) (measureInProof_6 Q) := by
  have := isProbabilityMeasureMeasure hQ
  have := isProbabilityMeasureInProof_6 p fun x => x % Q
  have e : p.map (fun x => (m - x) % Q) = (p.map fun x => x % Q).map fun r => (-1 * r + m) % Q := by
    rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    congr 1
    funext x
    rw [Function.comp_apply, show -1 * (x % Q) + m = m - x + Q * (x / Q) by
      linarith [Int.mul_ediv_add_emod x Q], Int.add_mul_emod_self_left]
  rw [e]
  conv_lhs => rw [← measureIdentity_44 hQ isCoprime_one_right.neg_right m]
  exact ciSupLeMapMeasureRealApplyLe _ _ _

theorem prodLeMeasure_2 (p q : Measure ℤ) [IsProbabilityMeasure p] [IsProbabilityMeasure q] {Q Q' : ℤ} (hQ : 1 ≤ Q)
    (hQ' : 1 ≤ Q') (g : ℤ → ℤ) :
    fderivEqAdd ((p.prod q).map fun v => (v.1 % Q, (g v.1 - v.2) % Q')) ((measureInProof_6 Q).prod (measureInProof_6 Q')) ≤
      fderivEqAdd (p.map fun x => x % Q) (measureInProof_6 Q) + fderivEqAdd (q.map fun x => x % Q') (measureInProof_6 Q') := by
  have := isProbabilityMeasureMeasure hQ
  have := isProbabilityMeasureMeasure hQ'
  set H : ℤ × ℤ → ℤ × ℤ := fun w => (w.2 % Q, w.1)
  have := isProbabilityMeasureInProof_6 (q.prod p) fun c => ((g c.2 - c.1) % Q', c.2)
  have := isProbabilityMeasureInProof_6 ((q.prod p).map fun c => ((g c.2 - c.1) % Q', c.2)) H
  have := isProbabilityMeasureInProof_6 ((measureInProof_6 Q').prod p) H
  have hS := prodLeReal q (measureInProof_6 Q') p (fun L t => (g L - t) % Q') ∅ (valueNonneg_27 _ _)
    fun L _ => measureBound_4 q hQ' (g L)
  rw [measureReal_empty, add_zero] at hS
  have e₁ : (p.prod q).map (fun v => (v.1 % Q, (g v.1 - v.2) % Q')) =
      ((q.prod p).map fun c => ((g c.2 - c.1) % Q', c.2)).map H := by
    rw [← Measure.prod_swap (μ := p) (ν := q), Measure.map_map Measurable.of_discrete
      Measurable.of_discrete, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  have e₂ : ((measureInProof_6 Q').prod p).map H = (p.prod (measureInProof_6 Q')).map (Prod.map (· % Q) id) := by
    rw [← Measure.prod_swap (μ := p) (ν := measureInProof_6 Q'), Measure.map_map Measurable.of_discrete
      Measurable.of_discrete]
    rfl
  have h₁ := (ciSupLeMapMeasureRealApplyLe _ _ H).trans hS
  have h₂ := prodBound_20 p (measureInProof_6 Q) (measureInProof_6 Q') (· % Q)
  rw [← e₂] at h₂
  rw [e₁]
  linarith [addBound_17 (((q.prod p).map fun c => ((g c.2 - c.1) % Q', c.2)).map H)
    (((measureInProof_6 Q').prod p).map H) ((measureInProof_6 Q).prod (measureInProof_6 Q'))]

theorem measureLeExp_9 (x y : ℝ) {a c : ℕ} (hc : 1 ≤ c) (hac : Nat.Coprime a c) :
    fderivEqAdd (((measureInProof_4 x).prod (measureInProof_4 y)).map fun v => ((c : ℤ) * v.1 + a * v.2, v.2 / (c : ℤ)))
      ((measureInProof_4 (x + Real.log c)).prod (measureInProof_4 (y - Real.log c))) ≤
      2 * (a * Real.exp y / c + 1) / Real.exp x + 2 * c / Real.exp y + 2 * c / Real.exp (x + Real.log c) := by
  have hc₀ : (1 : ℤ) ≤ c := by exact_mod_cast hc
  have := isProbabilityMeasureMeasure hc₀
  have := isProbabilityMeasureMeasure_2 y hc
  set P := (measureInProof_4 x).prod (measureInProof_4 y)
  set s : ℤ × ℤ → ℤ × ℤ := fun v => (v.1 + a * v.2 / c, v.2) with hs
  have h₁ : fderivEqAdd (P.map s) P ≤ 2 * (a * Real.exp y / c + 1) / Real.exp x := by
    have := prodLeReal (measureInProof_4 x) (measureInProof_4 x) (measureInProof_4 y) (fun v t => t + a * v / c)
      {v | Real.exp y < |(v : ℝ)|} (ε := 2 * (a * Real.exp y / c + 1) / Real.exp x) (by positivity)
      fun v hvImpl => (measureLeExp_2 x _).trans (by gcongr; exact expHc hc (not_lt.mp hvImpl))
    rwa [measureReal_def, ArithmeticAbelianHeightsCondition_6.measureEqZero_2, ENNReal.toReal_zero, add_zero] at this
  set G : ℤ × ℤ → ℤ × ℤ := fun w => (c * w.1 + a * w.2 % c, w.2 / c) with hG
  have hMvPolynomialEqZero : (fun v : ℤ × ℤ => ((c : ℤ) * v.1 + a * v.2, v.2 / (c : ℤ))) = G ∘ s := by
    funext v
    have := Int.mul_ediv_add_emod ((a : ℤ) * v.2) c
    simp only [hG, hs, Function.comp, Prod.mk.injEq, and_true]
    linarith
  set H : ℤ × (ℤ × ℤ) → ℤ × ℤ := fun w => (c * w.1 + a * w.2.2 % c, w.2.1) with hH
  have hGH :
      P.map G = ((measureInProof_4 x).prod ((measureInProof_4 y).map fun t => (t / (c : ℤ), t % (c : ℤ)))).map H := by
    conv_rhs => rw [← Measure.map_id (μ := measureInProof_4 x)]
    rw [Measure.map_prod_map _ _ measurable_id Measurable.of_discrete,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    congr 1
    funext w
    simp only [hG, hH, Function.comp, Prod.map, id, Prod.mk.injEq, and_true]
    rw [Int.mul_emod, Int.mul_emod (a : ℤ) (w.2 % c), Int.emod_emod]
  set M := (measureInProof_4 x).prod (measureInProof_10 y c)
  have h₂ : fderivEqAdd (P.map G) (M.map H) ≤ 2 * c / Real.exp y := by
    rw [hGH]
    refine ((ciSupLeMapMeasureRealApplyLe _ _ _).trans (prodLeAdd _ _ _ _)).trans ?_
    rw [valueEqZero_39, zero_add]
    exact measureLeExp_4 y hc
  have infinitePlaceInProof_45 : M.map H = (((measureInProof_4 x).prod (measureInProof_6 c)).map fun w => (c : ℤ) * w.1 + w.2).prod
      (measureInProof_4 (y - Real.log c)) := by
    have permInProof_11 : ((measureInProof_4 x).prod (measureInProof_6 c)).map (fun w => (c : ℤ) * w.1 + a * w.2 % c) =
        ((measureInProof_4 x).prod (measureInProof_6 c)).map fun w => (c : ℤ) * w.1 + w.2 := by
      conv_rhs => rw [← measureIdentity_44 hc₀ (Nat.isCoprime_iff_coprime.mpr hac.symm) 0,
        ← Measure.map_id (μ := measureInProof_4 x)]
      rw [Measure.map_prod_map _ _ measurable_id Measurable.of_discrete,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1
      funext w
      simp
    rw [← permInProof_11, ← Measure.map_id (μ := measureInProof_4 (y - Real.log c)),
      Measure.map_prod_map _ _ Measurable.of_discrete measurable_id, ← prodIdentity_83,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  have h₃ : fderivEqAdd (M.map H) ((measureInProof_4 (x + Real.log c)).prod (measureInProof_4 (y - Real.log c))) ≤
      2 * c / Real.exp (x + Real.log c) := by
    rw [infinitePlaceInProof_45]
    refine (prodLeAdd _ _ _ _).trans ?_
    rw [valueEqZero_39, add_zero]
    have := measureLeExp_3 (x + Real.log c) hc
    rwa [show measureInProof_10 (x + Real.log c) c = (measureInProof_4 (x + Real.log c - Real.log c)).prod (measureInProof_6 c)
      from rfl, add_sub_cancel_right] at this
  rw [hMvPolynomialEqZero, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  set T := (measureInProof_4 (x + Real.log c)).prod (measureInProof_4 (y - Real.log c))
  linarith [addBound_17 ((P.map s).map G) (P.map G) T, addBound_17 (P.map G) (M.map H) T,
    (ciSupLeMapMeasureRealApplyLe _ _ G).trans h₁]

theorem measureLeExp_7 (x y : ℝ) {a c : ℕ} (hc : 1 ≤ c) (hac : Nat.Coprime a c) :
    fderivEqAdd (((measureInProof_4 x).prod (measureInProof_4 y)).map fun v => (c : ℤ) * v.1 + a * v.2) (measureInProof_4 (x + Real.log c)) ≤
      2 * (a * Real.exp y / c + 1) / Real.exp x + 2 * c / Real.exp y + 2 * c / Real.exp (x + Real.log c) := by
  refine le_trans (le_of_eq ?_) ((ciSupLeMapMeasureRealApplyLe _ _ Prod.fst).trans (measureLeExp_9 x y hc hac))
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete, Measure.map_fst_prod,
    measure_univ, one_smul]
  rfl

theorem measureLeExp_5 (x y : ℝ) {u : ℕ} (hu : 1 ≤ u) {Q Q' : ℤ} (hQ : 1 ≤ Q) (hQ' : 1 ≤ Q') :
    fderivEqAdd (((measureInProof_4 x).prod (measureInProof_4 y)).map fun v => ((u * v.1 + v.2) % Q, v.1 % Q')) ((measureInProof_6 Q).prod (measureInProof_6 Q')) ≤
      (2 * ((1 : ℕ) * Real.exp y / u + 1) / Real.exp x + 2 * u / Real.exp y + 2 * u / Real.exp (x + Real.log u)) +
        (fderivEqAdd ((measureInProof_4 (x + Real.log u)).map fun t => t % Q) (measureInProof_6 Q) +
          fderivEqAdd ((measureInProof_4 (y - Real.log u)).map fun t => t % Q') (measureInProof_6 Q')) := by
  have := isProbabilityMeasureMeasure hQ
  have := isProbabilityMeasureMeasure hQ'
  have minimalPeriodInProof : (u : ℤ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
  set F : ℤ × ℤ → ℤ × ℤ := fun v => ((u : ℤ) * v.1 + ((1 : ℕ) : ℤ) * v.2, v.2 / (u : ℤ))
  set R : ℤ × ℤ → ℤ × ℤ := fun w => (w.1 % Q, (w.1 / (u : ℤ) - w.2) % Q')
  have injectiveAlgebraMap_26 : (fun v : ℤ × ℤ => ((u * v.1 + v.2) % Q, v.1 % Q')) = R ∘ F := by
    funext v
    simp only [R, F, Function.comp, Nat.cast_one, one_mul, Prod.mk.injEq, true_and]
    rw [add_comm, Int.add_mul_ediv_left _ _ minimalPeriodInProof]
    ring_nf
  rw [injectiveAlgebraMap_26, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  exact (addBound_17 _ (((measureInProof_4 (x + Real.log u)).prod (measureInProof_4 (y - Real.log u))).map R) _).trans
    (add_le_add ((ciSupLeMapMeasureRealApplyLe _ _ _).trans (measureLeExp_9 x y hu (Nat.coprime_one_left u)))
      (prodLeMeasure_2 _ _ hQ hQ' fun L => L / (u : ℤ)))

section MaxCandidateOrderCondition
variable {κ τ : Type} [Fintype κ] [Fintype τ]

def linearIndependentIdentity (c : (κ → ℤ × ℤ) × (τ → ℤ)) : κ ⊕ κ ⊕ τ → ℤ :=
  Sum.elim (fun k => (c.1 k).1) (Sum.elim (fun k => (c.1 k).2) c.2)

theorem measureIdentity_34 (μ : κ ⊕ κ ⊕ τ → Measure ℤ) [∀ s, IsProbabilityMeasure (μ s)] :
    ((Measure.pi fun k => (μ (.inl k)).prod (μ (.inr (.inl k)))).prod (Measure.pi fun β => μ (.inr (.inr β)))).map
      linearIndependentIdentity = Measure.pi μ := by
  refine (Measure.pi_eq fun s _ => ?_).symm
  have hpre : linearIndependentIdentity ⁻¹' Set.univ.pi s = (Set.univ.pi fun k => s (.inl k) ×ˢ s (.inr (.inl k))) ×ˢ
      Set.univ.pi fun β => s (.inr (.inr β)) := by
    ext c
    simp [linearIndependentIdentity, Sum.forall, forall_and, and_assoc]
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hpre, Measure.prod_prod,
    Measure.pi_pi, Measure.pi_pi, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Measure.prod_prod, Finset.prod_mul_distrib, mul_assoc]

theorem measureLeInl (μ ν : κ ⊕ κ ⊕ τ → Measure ℤ) [∀ s, IsProbabilityMeasure (μ s)] [∀ s, IsProbabilityMeasure (ν s)]
    (φ : κ → ℤ × ℤ → ℤ × ℤ) (ψ : τ → ℤ → ℤ) :
    fderivEqAdd ((Measure.pi μ).map fun v =>
             linearIndependentIdentity (fun k => φ k (v (.inl k), v (.inr (.inl k))), fun β => ψ β (v (.inr (.inr β))))) (Measure.pi ν) ≤
      ∑ k, fderivEqAdd (((μ (.inl k)).prod (μ (.inr (.inl k)))).map (φ k)) ((ν (.inl k)).prod (ν (.inr (.inl k)))) +
        ∑ β, fderivEqAdd ((μ (.inr (.inr β))).map (ψ β)) (ν (.inr (.inr β))) := by
  have e : (Measure.pi μ).map (fun v =>
        linearIndependentIdentity (fun k => φ k (v (.inl k), v (.inr (.inl k))), fun β => ψ β (v (.inr (.inr β))))) =
      ((Measure.pi fun k => ((μ (.inl k)).prod (μ (.inr (.inl k)))).map (φ k)).prod
        (Measure.pi fun β => (μ (.inr (.inr β))).map (ψ β))).map linearIndependentIdentity := by
    rw [← Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable,
      ← Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable,
      Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete, ← measureIdentity_34 μ,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  rw [e, ← measureIdentity_34 ν]
  exact (ciSupLeMapMeasureRealApplyLe _ _ _).trans ((prodLeAdd _ _ _ _).trans
    (add_le_add (measureLeSum _ _) (measureLeSum _ _)))
end MaxCandidateOrderCondition

end ArithmeticProofFramework.Ultralimits.OfDiscreteFiniteIcoTheory
