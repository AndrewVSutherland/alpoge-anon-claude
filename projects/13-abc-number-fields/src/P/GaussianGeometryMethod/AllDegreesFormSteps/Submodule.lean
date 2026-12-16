import P.GaussianGeometryMethod.AllDegreesFormSteps.ArithmeticAllDegreesFormCondition
import P.GaussianGeometryMethod.LiftsAndGenerators.AffineHeight2
import P.GaussianGeometryMethod.RandomIntegerVariables.ArithmeticElimInr2

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition MeasureSubgroupEquivCondition SubmoduleExpCondition NeZeroSubmoduleCondition_6 SubmoduleDependsOnCondition_2 SubmoduleSubgroupEquivCondition_5)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity)

namespace SubmoduleFamCondition

variable {𝒜 : Type}

def submoduleInProof_364 [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → submoduleInProof_16) (t : Finset 𝒜) : 𝒜 → submoduleInProof_16 :=
  fun α ω => Z α ω + if α ∈ t then f (fun β => Z β ω) α else 0

theorem submoduleEqZ_5 [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → submoduleInProof_16) : submoduleInProof_364 f Z ∅ = Z := by
  funext α ω
  simp [submoduleInProof_364]

theorem submoduleEqAdd_6 [Fintype 𝒜] [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → submoduleInProof_16) :
    submoduleInProof_364 f Z Finset.univ = eNNRealIdentity (fun v => v + f v) Z := by
  funext α ω
  simp [submoduleInProof_364, eNNRealIdentity]

theorem submoduleIdentity_179 [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (rEqZero : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → submoduleInProof_16) (t : Finset 𝒜) (ω : MixedSampleSpace) {β : 𝒜} (hβ : β ∉ s) : submoduleInProof_364 f Z t β ω = Z β ω := by
  simp [submoduleInProof_364, rEqZero _ β hβ]

theorem submoduleEqUpdate [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (hfsImpl : ∀ α, DependsOn (fun v => f v α) sᶜ) (rEqZero : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → submoduleInProof_16) {a : 𝒜} {t : Finset 𝒜} (ha : a ∉ t) :
    submoduleInProof_364 f Z (insert a t) = Function.update (submoduleInProof_364 f Z t) a
      (fun ω => submoduleInProof_364 f Z t a ω + f (fun β => submoduleInProof_364 f Z t β ω) a) := by
  funext α ω
  have key : f (fun β => submoduleInProof_364 f Z t β ω) a = f (fun β => Z β ω) a :=
    hfsImpl a fun β hβ => submoduleIdentity_179 rEqZero Z t ω hβ
  by_cases h : α = a
  · subst h
    simp only [Function.update_self]
    rw [key]
    simp [submoduleInProof_364, ha]
  · simp [submoduleInProof_364, h]

theorem dependsOnGt_2 {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (hfsImpl : ∀ α, DependsOn (fun v => f v α) sᶜ) (rEqZero : ∀ v, ∀ α ∉ s, f v α = 0) (a : 𝒜) :
    DependsOn (fun v => f v a) ({a}ᶜ : Set 𝒜) := by
  by_cases ha : a ∈ s
  · refine (hfsImpl a).mono fun β hβ => ?_
    rintro rfl
    exact hβ ha
  · intro v w _
    simp only [rEqZero v a ha, rEqZero w a ha]

theorem submoduleCard_13 [Fintype 𝒜] [DecidableEq 𝒜] (hAdd : SubmoduleDependsOnCondition_2) {Z : 𝒜 → submoduleInProof_16} {z : 𝒜 → ℝ} {x : ℝ}
    (hZImpl : LocMeasureCondition Z z 0)
    {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (hfsImpl : ∀ α, DependsOn (fun v => f v α) sᶜ) (rEqZero : ∀ v, ∀ α ∉ s, f v α = 0)
    (prodMulDistribHprod : ∀ v : 𝒜 → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) →
      ∀ α, |(f v α : ℝ)| ≤ Real.exp (z α - x))
    (t : Finset 𝒜) : LocMeasureCondition (submoduleInProof_364 f Z t) z (t.card * (2 * Real.exp (-x))) := by
  induction t using Finset.induction_on with
  | empty => simpa [submoduleEqZ_5] using hZImpl
  | insert a t ha ih =>
    have h := hAdd (submoduleInProof_364 f Z t) z _ ih a (fun v => f v a)
      (dependsOnGt_2 hfsImpl rEqZero a) (Real.exp (z a - x)) fun v hvImpl => prodMulDistribHprod v hvImpl a
    rw [← submoduleEqUpdate hfsImpl rEqZero Z ha] at h
    have e : 2 * Real.exp (z a - x) / Real.exp (z a) = 2 * Real.exp (-x) := by
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 2
      ring
    refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
    rw [e, Finset.card_insert_of_notMem ha]
    push_cast
    ring

theorem powLeExp_2 {p : ℕ} (hp : 0 < p) {memOfValuationLeOne : ℝ} (h : Real.log p ≤ memOfValuationLeOne) (n : ℕ) :
    ((p ^ n : ℕ) : ℝ) ≤ Real.exp (n * memOfValuationLeOne) := by
  have h1 : (p : ℝ) ≤ Real.exp memOfValuationLeOne := (Real.log_le_iff_le_exp (by exact_mod_cast hp)).1 h
  rw [Real.exp_nat_mul]
  push_cast
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 n

theorem expLeCard_4 [Fintype 𝒜] {z : 𝒜 → ℝ} {x L : ℝ} (hx : ∀ α, x ≤ z α) {q : ℕ}
    (hq : (q : ℝ) ≤ Real.exp L) :
    ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Fintype.card 𝒜 * Real.exp (L - x) := by
  have term : ∀ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Real.exp (L - x) := by
    intro α
    split_ifs
    · positivity
    · calc 2 * (q : ℝ) / Real.exp (z α) ≤ 2 * (q : ℝ) / Real.exp x :=
            div_le_div_of_nonneg_left (by positivity) (Real.exp_pos x)
              (Real.exp_le_exp.2 (hx α))
        _ ≤ 2 * Real.exp L / Real.exp x := by gcongr
        _ = 2 * Real.exp (L - x) := by rw [Real.exp_sub]; ring
  calc ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α))
      ≤ ∑ _α : 𝒜, 2 * Real.exp (L - x) := Finset.sum_le_sum fun α _ => term α
    _ = 2 * Fintype.card 𝒜 * Real.exp (L - x) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end SubmoduleFamCondition

open SubmoduleFamCondition in
theorem arithmeticPos_3 : HeightTransferCondition_14 := by
  obtain ⟨-, -, -, -, -, -, hAdd, -, -, -, -, -, -, -, hclosedInProof_4, hHasDerivAtEqDifferentiableAt_2, -, -, -, -, -, -, -, -, -, -, -,
    -, -, arithmeticInProof_375⟩ := Arithmetic.E.arithmeticElimInr
  intro 𝒜 _ _ Z z x hZImpl
  refine ⟨fun {A} {n} S hx => ?_, fun s f hfsImpl rEqZero prodMulDistribHprod => ?_⟩
  · intro P hP
    have hp : 0 < (P.1 : ℕ) := P.1.2.pos
    have hR := hclosedInProof_4 Z z 0 hZImpl (fun _ => (P.1 : ℕ) ^ n) fun _ => Nat.one_le_pow _ _ hp
    have hR' : MeasureSubgroupEquivCondition Z (fun _ => (P.1 : ℕ) ^ n) (2 * Fintype.card 𝒜 * Real.exp (n * S.memOfValuationLeOne - x)) := by
      unfold MeasureSubgroupEquivCondition at hR ⊢
      refine hR.trans ?_
      rw [zero_add]
      exact expLeCard_4 hx (powLeExp_2 hp (S.hP P hP).2 n)
    exact hHasDerivAtEqDifferentiableAt_2 _ Z _ hZImpl.1 hR'
  · obtain ⟨g, hg⟩ := arithmeticInProof_375 Z _ z 0 _ hZImpl (submoduleCard_13 hAdd hZImpl hfsImpl rEqZero prodMulDistribHprod Finset.univ)
    refine ⟨g, ?_⟩
    rw [submoduleEqAdd_6] at hg
    unfold subalgebraMvPolynomial at hg ⊢
    refine hg.trans (le_of_eq ?_)
    rw [Finset.card_univ]
    ring

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end

section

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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 ZModCondition)

namespace SubmoduleCardCondition_7

variable {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n)

theorem valueNonneg_22 : 0 ≤ S.lamBinEntropy := by
  have := S.bGt.nonneg
  unfold SubReadSurjReadData.lamBinEntropy
  positivity

theorem contSmul {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {P : A.PrImpl}
    (hP : P ∈ S.W) (Z : 𝒜 → submoduleInProof_16) {w : σ → 𝒜 → A.idealMvPowerSeries} (hw : MatrixCondition_2 P w) (p : ℝ) :
    S.MatrixConditionZModCondition P Z w 0 0 0 p := by
  refine ⟨hw, fun E hE => ?_⟩
  have hptImpl : S.mvPolynomialEqAeval w 0 P E = 0 := by
    have h := (S.cont P hP).matrixNeZero.smul E (Matrix.of fun α l => P.2 (w α l)) 0 0 hE.1 hw
    rw [zero_smul, zero_smul'] at h
    exact h
  have hred : A.resInProof P 0 = 0 := by
    have h := A.resIdentity P 0 0
    rwa [zero_smul', zero_smul'] at h
  rw [hptImpl, hred, dist_self]

end SubmoduleCardCondition_7

open SubmoduleCardCondition_7 in
theorem hgoodHterm : HeightTransferCondition_9 := by
  intro parInProof_21 hTr _ lamInProof_85 A n S 𝒜 σ _ _ _ _ ι _ Z w a y R D e p m hy hR hD hgood
  classical
  have hK := parInProof_21 S
  have htermImpl : ∀ i, 0 ≤ D i + S.lamBinEntropy := fun i =>
    add_nonneg ((A.valueNonneg_4 (hy i).1).trans (hy i).2.2) (valueNonneg_22 S)
  have hsub : ∀ s : Finset ι, ∑ i ∈ s, (D i + S.lamBinEntropy) ≤ S.TrdegOverCondition := fun s =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => htermImpl i).trans hD
  have key : ∀ s : Finset ι, ∃ x, A.FamIsClosedIInterData (s.card * R) (∑ i ∈ s, (D i + S.lamBinEntropy)) x ∧
      S.EvalGtNcardCondition (m + s.card * S.lamBinEntropy_2) fun P => (MatrixCondition_2 P w ∧ ∀ i, S.MatrixConditionZModCondition P Z w (a i) (y i) (e i) p) ∧
        S.MatrixConditionZModCondition P Z w (∑ i ∈ s, a i) x (∑ i ∈ s, (e i + S.algebraicIndependentEqZero)) p := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, ⟨SubmoduleMaskElimMaskData.RangeStepCondition.aevalIff, by simpa using BinaryForms.IsIntegerStepWithin.aevalIff, by simp [A.depEqOne]⟩, ?_⟩
      refine hK.mono hgood (by simp) fun P hP hq => ⟨hq, ?_⟩
      simpa using contSmul S hP Z hq.1 p
    | @insert j s hj ih =>
      obtain ⟨x, ⟨fx, lx, derivationRatFunc_2⟩, hx⟩ := ih
      have hcard : s.card * R ≤ S.ratFuncSubmodule :=
        (Nat.mul_le_mul_right R (Finset.card_le_univ s)).trans hR
      have hMonoIdentity_32 : S.SubmoduleCondition x := ⟨fx, lx.mono hcard, derivationRatFunc_2.trans (hsub s)⟩
      have honeImpl : R ≤ S.ratFuncSubmodule :=
        (Nat.le_mul_of_pos_left R (Fintype.card_pos_iff.2 ⟨j⟩)).trans hR
      have hMonoIdentity_27 : S.SubmoduleCondition (y j) := ⟨(hy j).1, (hy j).2.1.mono honeImpl,
        (hy j).2.2.trans ((le_add_of_nonneg_right (valueNonneg_22 S)).trans
          ((Finset.single_le_sum (fun i _ => htermImpl i) (Finset.mem_univ j)).trans (hsub _)))⟩
      obtain ⟨hZeroSmul, -, htrImpl⟩ := hTr S x (y j) hMonoIdentity_32 hMonoIdentity_27
      refine ⟨x ⊞₂ y j, ⟨fx.box (hy j).1, ?_, ?_⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hj, Nat.succ_mul]
        exact lx.box (hy j).2.1
      · rw [Finset.sum_insert hj]
        linarith [(hy j).2.2]
      · refine hK.mono (hK.and hx htrImpl) ?_ fun P hP hq => ⟨hq.1.1, ?_⟩
        · rw [Finset.card_insert_of_notMem hj]
          push_cast
          linarith
        have h := (lamInProof_85 S P Z w _ x _ p hP hq.1.2).box (a j) (y j) (e j) S.algebraicIndependentEqZero (hq.1.1.2 j) hq.2.2.1
        rw [Finset.sum_insert hj, Finset.sum_insert hj, add_comm (a j)]
        convert h using 1
        ring
  obtain ⟨x, hx, hrep⟩ := key Finset.univ
  rw [Finset.card_univ] at hx hrep
  exact ⟨x, hx, hK.mono hrep le_rfl fun _ _ hq => hq.2⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard

private theorem subLeAdd_11 (hF : NumberFieldExpCondition_2) {F : Type} [Field F] [NumberField F]
    (s : 𝓞 F) {N : ℤ} {H : ℕ} (hN : |N| ≤ H) : varLocalHeight (s - (N : 𝓞 F)) ≤ varLocalHeight s + H + 1 := by
  obtain ⟨-, -, -, -, hneg, -, hint, -⟩ := hF (N : 𝓞 F) s
  obtain ⟨-, -, -, haddImpl, -⟩ := hF s (-(N : 𝓞 F))
  have realInProof_33 : |(N : ℝ)| ≤ (H : ℝ) := by exact_mod_cast hN
  have hexpImpl : (H : ℝ) ≤ Real.exp H := by linarith [Real.add_one_le_exp (H : ℝ)]
  have hN' := hint N H (Nat.cast_nonneg H) (realInProof_33.trans hexpImpl)
  rw [sub_eq_add_neg]
  linarith

private theorem aEqB_48 {p H : ℕ} {a b : ℤ} (hp : 2 * H < p) (ha : |a| ≤ H)
    (hb : |b| ≤ H) (e : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have hd : (p : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  obtain ⟨b1Impl, b2Impl⟩ := abs_le.1 hb
  have hlt : |b - a| < (p : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
  exact (Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd hd hlt)).symm

theorem bGtRed : HeightTransferCondition_12 := by
  intro hM hF A n S k R H N z C s X T hs hH hX hT
  have L := hM S
  obtain ⟨f, g, hfg, hg, hred⟩ := S.bGt.aevalEqAlgebraMap.red C
  have hValueEqZero_15 : (0 : ℝ) ≤ 2 * (k * R) := by positivity
  have hg' : PrimePadicValNatCondition g (2 * (k * R) * X) :=
    ⟨hg.1, fun t => (hg.2 t).trans (mul_le_mul_of_nonneg_left hX hValueEqZero_15)⟩
  have m1 := L.hMulGt hfg hg' S.hValuePos_2
  have differentiableOnEqExp : ∀ v, normFinrank (s - (N v : A.idealMvPowerSeries)) ≤ T := fun v =>
    (hF (s - (N v : A.idealMvPowerSeries)) 0).2.1.trans ((subLeAdd_11 hF s (C.le v)).trans hT)
  have prodEqMul := L.all Finset.univ (2 * T) (fun v P => IsUnit (P.2 (s - (N v : A.idealMvPowerSeries))))
    fun v _ => L.unit _ T (sub_ne_zero.2 (hs v)) (differentiableOnEqExp v)
  have maxLeMaxRightMap : S.EvalGtNcardCondition 0 fun P : A.PrImpl => Function.Injective fun v => (N v : ZMod P.1) :=
    L.of_forall fun P hP v w e =>
      C.inj (aEqB_48 (hH.trans_le (S.hP P hP).1) (C.le v) (C.le w) e)
  refine L.mono (L.and (L.and maxLeMaxRightMap prodEqMul) m1) ?_ ?_
  · simp only [Finset.card_univ, Fintype.card_fin]
    exact le_of_eq (by ring)
  · rintro P hP ⟨⟨hinj, hunit⟩, hfP⟩
    have hu : ∀ v, IsUnit (P.2 s - (N v : WittVectorSubfieldCarrier P.1)) := fun v => by
      simpa only [map_sub, map_intCast] using hunit v (Finset.mem_univ v)
    refine ⟨hinj, hu, Real.le_sqrt_of_sq_le ?_⟩
    calc _ ≤ 4 * (k * R) * f P := hred P s (hH.trans_le (S.hP P hP).1) hu
      _ ≤ 4 * (k * R) * S.η := mul_le_mul_of_nonneg_left hfP (by positivity)

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end
