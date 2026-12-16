import P.GaussianGeometryMethod.LiftsAndGenerators.ArithmeticAllDegreesFormCondition
import P.GaussianGeometryMethod.LiftsAndGenerators.MulBound

open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits
open Arithmetic.E (castGtNeSec)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity)

namespace SubmoduleElimCondition

private theorem expBound_125 {a b x : ℝ} (h : a + x ≤ b) :
    Real.exp a / Real.exp b ≤ Real.exp (-x) := by
  rw [← Real.exp_sub]
  exact Real.exp_le_exp.2 (by linarith)

private theorem measureEqZero_4 (z₁ : ℝ) :
    (measureInProof_4 z₁).real {v : ℤ | Real.exp z₁ < |(v : ℝ)|} = 0 := by
  rw [measureInProof_4, uniformOnEqNcard (Set.finite_Icc _ _)]
  have e :
      Set.Icc (-⌊Real.exp z₁⌋) ⌊Real.exp z₁⌋ ∩ {v : ℤ | Real.exp z₁ < |(v : ℝ)|} = ∅ := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and, not_lt]
    rintro ⟨h1, h2⟩
    have h3 : |v| ≤ ⌊Real.exp z₁⌋ := abs_le.2 ⟨h1, h2⟩
    have h4 : ((|v| : ℤ) : ℝ) ≤ (⌊Real.exp z₁⌋ : ℝ) := by exact_mod_cast h3
    rw [Int.cast_abs] at h4
    exact h4.trans (Int.floor_le _)
  rw [e, Set.ncard_empty, Nat.cast_zero, zero_div]

private theorem mulLeAdd_28 (v : ℤ) {u : ℕ} (hu : 0 < u) :
    (u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + u := by
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  have e := Int.mul_ediv_add_emod v u
  have tendstoGtAtTop := Int.emod_nonneg v hu'.ne'
  have r1 := Int.emod_lt_of_pos v hu'
  have e' : (u : ℝ) * ((v / (u : ℤ) : ℤ) : ℝ) = v - ((v % (u : ℤ) : ℤ) : ℝ) := by
    have : ((u : ℤ) * (v / (u : ℤ)) : ℤ) = v - v % (u : ℤ) := by omega
    exact_mod_cast this
  have submoduleSubsetSpan : (0 : ℝ) ≤ ((v % (u : ℤ) : ℤ) : ℝ) := by exact_mod_cast tendstoGtAtTop
  have hOfRealEqDet : ((v % (u : ℤ) : ℤ) : ℝ) < u := by exact_mod_cast r1
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), ← abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), e']
  calc |(v : ℝ) - ((v % (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + |((v % (u : ℤ) : ℤ) : ℝ)| := abs_sub _ _
    _ ≤ |(v : ℝ)| + u := by rw [abs_of_nonneg submoduleSubsetSpan]; linarith

theorem measureLeExp_11 (z z₁ x : ℝ) {u : ℕ} (hu : 0 < u) (hx : 0 ≤ x) (h₁ : Real.log u + x ≤ z₁)
    (h₂ : z₁ + x ≤ z) :
    fderivEqAdd (((measureInProof_4 z₁).prod (measureInProof_4 (z - Real.log u))).map fun c => c.1 + (u : ℤ) * c.2) (measureInProof_4 z) ≤
      8 * Real.exp (-x) := by
  set p := measureInProof_4 (z - Real.log u)
  set q := measureInProof_4 z₁ with hq
  have hu1 : 1 ≤ u := hu
  have hSpecEqFromSpec : (0 : ℝ) < u := by exact_mod_cast hu
  have hres := isProbabilityMeasureMeasure (u := u) (by exact_mod_cast hu1)
  set sh : ℤ × ℤ → ℤ × ℤ := fun c => (c.1 + c.2 / (u : ℤ), c.2) with hsh
  set fractionRingAlgebraMap : ℤ × ℤ → ℤ × ℤ := fun c => (c.1, c.2 % (u : ℤ)) with hrd
  set cbImpl : ℤ × ℤ → ℤ := fun c => (u : ℤ) * c.1 + c.2 with hcb
  have hcomp : ((fun c : ℤ × ℤ => c.1 + (u : ℤ) * c.2) ∘ Prod.swap) = cbImpl ∘ fractionRingAlgebraMap ∘ sh := by
    funext c
    simp only [Function.comp, Prod.fst_swap, Prod.snd_swap, hcb, hrd, hsh]
    have := Int.mul_ediv_add_emod c.2 u
    linear_combination (-1 : ℤ) * this
  have hswap :
      (q.prod p).map (fun c => c.1 + (u : ℤ) * c.2) = ((p.prod q).map (fractionRingAlgebraMap ∘ sh)).map cbImpl := by
    rw [← Measure.prod_swap, Measure.map_map Measurable.of_discrete measurable_swap, hcomp,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hu_le : (u : ℝ) ≤ Real.exp z₁ := by
    rw [← Real.exp_log hSpecEqFromSpec]
    exact Real.exp_le_exp.2 (by linarith)
  have hE1 : Real.exp z₁ / Real.exp z ≤ Real.exp (-x) := expBound_125 h₂
  have hE2Impl : (u : ℝ) / Real.exp z₁ ≤ Real.exp (-x) := by
    rw [← Real.exp_log hSpecEqFromSpec]
    exact expBound_125 h₁
  have hMap_3 : (u : ℝ) / Real.exp z ≤ Real.exp (-x) :=
    (div_le_div_of_nonneg_right hu_le (Real.exp_pos z).le).trans hE1
  have hexpImpl : Real.exp (z - Real.log u) = Real.exp z / u := by
    rw [Real.exp_sub, Real.exp_log hSpecEqFromSpec]
  have hA : fderivEqAdd ((p.prod q).map sh) (p.prod q) ≤ 4 * Real.exp (-x) := by
    have h := prodLeReal p p q (fun v y => y + v / (u : ℤ)) {v : ℤ | Real.exp z₁ < |(v : ℝ)|}
      (ε := 4 * Real.exp (-x)) (by positivity) fun v hvImpl => ?_
    · rw [hq, measureEqZero_4, add_zero] at h
      exact h
    · simp only [Set.mem_ofPred_eq, not_lt] at hvImpl
      refine (measureLeExp_2 _ _).trans ?_
      rw [hexpImpl, div_div_eq_mul_div, mul_assoc, mul_comm (|_|) (u : ℝ)]
      have hm := mulLeAdd_28 v hu
      calc 2 * ((u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)|) / Real.exp z ≤
            2 * (Real.exp z₁ + Real.exp z₁) / Real.exp z := by
            gcongr
            linarith
        _ = 4 * (Real.exp z₁ / Real.exp z) := by ring
        _ ≤ 4 * Real.exp (-x) := by gcongr
  have hProdIdentity_9 : (p.prod q).map fractionRingAlgebraMap = p.prod (q.map fun y => y % (u : ℤ)) := by
    have e := Measure.map_prod_map p q measurable_id
      (Measurable.of_discrete (f := fun y : ℤ => y % (u : ℤ)))
    rw [Measure.map_id] at e
    rw [e]
    rfl
  have hB :
      fderivEqAdd ((p.prod q).map (fractionRingAlgebraMap ∘ sh)) (p.prod (q.map fun y => y % (u : ℤ))) ≤ 4 * Real.exp (-x) := by
    rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete, ← hProdIdentity_9]
    exact (ciSupLeMapMeasureRealApplyLe _ _ fractionRingAlgebraMap).trans hA
  have := isProbabilityMeasureMeasure_2 z hu1
  have hC : fderivEqAdd (p.prod (q.map fun y => y % (u : ℤ))) (measureInProof_10 z u) ≤ 2 * Real.exp (-x) := by
    refine (prodLeAdd _ _ _ _).trans ?_
    rw [valueEqZero_39, zero_add]
    refine (measureLeExp z₁ hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  have hD : fderivEqAdd ((measureInProof_10 z u).map cbImpl) (measureInProof_4 z) ≤ 2 * Real.exp (-x) := by
    refine (measureLeExp_3 z hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  rw [hswap]
  have hBC := (ciSupLeMapMeasureRealApplyLe _ _ cbImpl).trans ((addBound_17 _ _ _).trans (add_le_add hB hC))
  have := addBound_17 (((p.prod q).map (fractionRingAlgebraMap ∘ sh)).map cbImpl) ((measureInProof_10 z u).map cbImpl) (measureInProof_4 z)
  linarith

theorem measureIdentity_39 {𝒜 : Type} [Fintype 𝒜] (z z₁ : 𝒜 → ℝ) (u : ℕ) :
    (Measure.pi fun i => measureInProof_4 (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
        (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) =
      Measure.pi fun α => ((measureInProof_4 (z₁ α)).prod (measureInProof_4 (z α - Real.log u))).map
        fun c => c.1 + (u : ℤ) * c.2 := by
  have e1 : (Measure.pi fun i => measureInProof_4 (Sum.elim z₁ (fun α => z α - Real.log u) i)) =
      ((Measure.pi fun α => measureInProof_4 (z₁ α)).prod
        (Measure.pi fun α => measureInProof_4 (z α - Real.log u))).map fun c => Sum.elim c.1 c.2 := by
    rw [ArithmeticAbelianHeightsCondition_6.measureIdentity_15]
    congr 1
    funext i
    cases i <;> rfl
  have e2 := (measurePreserving_arrowProdEquivProdArrow ℤ ℤ 𝒜 (fun α => measureInProof_4 (z₁ α))
    (fun α => measureInProof_4 (z α - Real.log u))).map_eq
  have e3Impl := Measure.pi_map_pi (μ := fun α => (measureInProof_4 (z₁ α)).prod (measureInProof_4 (z α - Real.log u)))
    (f := fun _ (c : ℤ × ℤ) => c.1 + (u : ℤ) * c.2) fun _ => Measurable.of_discrete.aemeasurable
  rw [e1, ← e2, Measure.map_map Measurable.of_discrete (MeasurableEquiv.measurable _),
    Measure.map_map Measurable.of_discrete
      (Measurable.of_discrete.comp (MeasurableEquiv.measurable _)), ← e3Impl]
  rfl

end SubmoduleElimCondition

open SubmoduleElimCondition in
theorem isProbabilityMeasureUnfold : HeightTransferCondition_15 := by
  intro 𝒜 _ _ Z z z₁ u x hu hx hc hz
  have : IsProbabilityMeasure (castGtNeSec Z) := by
    unfold castGtNeSec
    infer_instance
  refine ⟨fun α => ((hc.1 (.inl α)).evalEqZero (hc.1 (.inr α))).comp fun c => c.1 + (u : ℤ) * c.2, ?_⟩
  have hPowEqMatrix : castGtNeSec (eNNRealIdentity (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) Z) =
      (castGtNeSec Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α) := by
    unfold castGtNeSec
    rw [Measure.map_map Measurable.of_discrete (measurableGt_2 hc.1)]
    rfl
  have h0 := (ciSupLeMapMeasureRealApplyLe _ _ fun (v : 𝒜 ⊕ 𝒜 → ℤ) α => v (.inl α) + (u : ℤ) * v (.inr α)).trans hc.2
  have h1 := (measureLeSum _ (fun α => measureInProof_4 (z α))).trans
    (Finset.sum_le_sum fun α _ => measureLeExp_11 (z α) (z₁ α) x hu hx (hz α).1 (hz α).2)
  rw [← measureIdentity_39] at h1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  rw [hPowEqMatrix]
  have h2 := addBound_17 ((castGtNeSec Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α))
    ((Measure.pi fun i => measureInProof_4 (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
      fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) (Measure.pi fun α => measureInProof_4 (z α))
  have h3 : (0 : ℝ) ≤ Fintype.card 𝒜 * Real.exp (-x) := by positivity
  nlinarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod
