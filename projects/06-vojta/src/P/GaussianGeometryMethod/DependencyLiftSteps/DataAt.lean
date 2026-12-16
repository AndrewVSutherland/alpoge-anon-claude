import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition)

namespace SubmoduleCardCondition

structure MetricSpaceCountablePolynomialDep (A : SubmoduleMaskElimMaskData) (n : ℕ) where
  V : Type
  R : Type
  gramInProof : Fintype V
  gramInProof_2 : DecidableEq V
  gramInProof_3 : Fintype R
  gramInProof_5 : DecidableEq R
  Z : V → submoduleInProof_16
  z : V → ℝ
  w : R → V → A.idealMvPowerSeries
  a : R × Fin n → ℝ≥0
  y : A.M.F
  e : ℝ
  c : ℕ

attribute [local instance] MetricSpaceCountablePolynomialDep.gramInProof MetricSpaceCountablePolynomialDep.gramInProof_2 MetricSpaceCountablePolynomialDep.gramInProof_3 MetricSpaceCountablePolynomialDep.gramInProof_5

variable {A : SubmoduleMaskElimMaskData} {n : ℕ}

def ElimInlInrCondition (K : RealDepData A n) (s : MetricSpaceCountablePolynomialDep A n) (p : subgroupEquiv × (s.V → submoduleInProof_16)) : Prop :=
  LocMeasureCondition (Sum.elim s.Z p.2) (Sum.elim s.z s.z) 0 ∧
    K.subsemiringMvPolynomial (Sum.elim s.Z p.2) (inlInr_4 s.w s.w) (inlInr_5 s.a s.a) (s.y ⊞₂ p.1 • s.y)
      (2 * s.e + 1) 100 (2 * s.c + 1) ∧
    valuationLtOne K.S (inlInr_5 s.a s.a) 0 = √2 * valuationLtOne K.S s.a 0

open Classical in
def comapEqValuation (K : RealDepData A n) (s : MetricSpaceCountablePolynomialDep A n) : subgroupEquiv × (s.V → submoduleInProof_16) :=
  if h : ∃ p, ElimInlInrCondition K s p then h.choose else (1, s.Z)

theorem unfoldInProof_11 {K : RealDepData A n} {s : MetricSpaceCountablePolynomialDep A n} (h : ∃ p, ElimInlInrCondition K s p) :
    ElimInlInrCondition K s (comapEqValuation K s) := by
  unfold comapEqValuation
  split
  · next h' => exact h'.choose_spec
  · contradiction

def next (K : RealDepData A n) (s : MetricSpaceCountablePolynomialDep A n) : MetricSpaceCountablePolynomialDep A n where
  V := s.V ⊕ s.V
  R := s.R ⊕ s.R
  gramInProof := inferInstance
  gramInProof_2 := inferInstance
  gramInProof_3 := inferInstance
  gramInProof_5 := inferInstance
  Z := Sum.elim s.Z (comapEqValuation K s).2
  z := Sum.elim s.z s.z
  w := inlInr_4 s.w s.w
  a := inlInr_5 s.a s.a
  y := s.y ⊞₂ (comapEqValuation K s).1 • s.y
  e := 2 * s.e + 1
  c := 2 * s.c + 1

def dataAt (K : RealDepData A n) (s₀ : MetricSpaceCountablePolynomialDep A n) : ℕ → MetricSpaceCountablePolynomialDep A n
  | 0 => s₀
  | l + 1 => next K (dataAt K s₀ l)

structure SizeCardRepGramData (K : RealDepData A n) (N : ℕ) (g : ℝ) (l : ℕ) (s : MetricSpaceCountablePolynomialDep A n) : Prop where
  hElimGt : LocMeasureCondition s.Z s.z 0
  size : ∀ α, K.realInProof_2 ≤ s.z α
  card : Fintype.card s.V ≤ 2 ^ l * N
  rep : K.subsemiringMvPolynomial s.Z s.w s.a s.y s.e 100 s.c
  err : s.e + 1 = 2 ^ l * (K.erImpl 60 + 1)
  logLeFinrank : s.c + 1 = 2 ^ (l + 1)
  gram : valuationLtOne K.S s.a 0 = √2 ^ l * g

theorem powLeExp {K : RealDepData A n} (hK : K.LamLowDepData) {l : ℕ} (hl : l ≤ K.j₀) :
    2 ^ (l + 1) ≤ 4 * K.Q ^ 42 := by
  have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
  rw [pow_succ]
  linarith [hK.depth.2.1]

theorem powBoundPowSucc {K : RealDepData A n} (hK : K.LamLowDepData) (hD : SubmoduleSubgroupEquivCondition_2) {N : ℕ} {g : ℝ} {l : ℕ}
    {s : MetricSpaceCountablePolynomialDep A n} (hl : l < K.j₀) (I : SizeCardRepGramData K N g l s) :
    SizeCardRepGramData K N g (l + 1) (next K s) := by
  have hc : 2 * s.c ≤ K.Q ^ 60 := by
    have h₁ : 2 ^ (l + 1 + 1) ≤ 4 * K.Q ^ 42 := powLeExp hK hl
    have h₂ := hK.powBoundInProof_13 (i := 42) (j := 60) (by norm_num)
    have h₃ : 2 ^ (l + 1 + 1) = 2 * 2 ^ (l + 1) := by rw [pow_succ, mul_comm]
    linarith [I.logLeFinrank]
  obtain ⟨g', Z', elimInProof_171, hrep, transvectionInProof_6⟩ := hD K hK s.Z s.z s.w s.a s.y s.e 100 s.c I.hElimGt I.rep hc
  obtain ⟨h₁, h₂, h₃⟩ := unfoldInProof_11 ⟨(g', Z'), elimInProof_171, hrep, transvectionInProof_6⟩
  refine ⟨h₁, ?_, ?_, h₂, ?_, ?_, ?_⟩
  · rintro (α | α) <;> exact I.size α
  · change Fintype.card (s.V ⊕ s.V) ≤ 2 ^ (l + 1) * N
    rw [Fintype.card_sum, pow_succ]
    linarith [I.card]
  · change 2 * s.e + 1 + 1 = 2 ^ (l + 1) * (K.erImpl 60 + 1)
    rw [pow_succ]
    linear_combination 2 * I.err
  · change 2 * s.c + 1 + 1 = 2 ^ (l + 1 + 1)
    rw [pow_succ 2 (l + 1)]
    linarith [I.logLeFinrank]
  · change valuationLtOne K.S (inlInr_5 s.a s.a) 0 = √2 ^ (l + 1) * g
    rw [h₃, I.gram, pow_succ]
    ring

theorem dataAt_3 {K : RealDepData A n} (hK : K.LamLowDepData) (hD : SubmoduleSubgroupEquivCondition_2) {N : ℕ} {g : ℝ} {s₀ : MetricSpaceCountablePolynomialDep A n}
    (h₀ : SizeCardRepGramData K N g 0 s₀) : ∀ l ≤ K.j₀, SizeCardRepGramData K N g l (dataAt K s₀ l)
  | 0, _ => h₀
  | l + 1, hl => powBoundPowSucc hK hD hl (dataAt_3 hK hD h₀ l (Nat.le_of_succ_le hl))

theorem submoduleConditionLePow {K : RealDepData A n} (hK : K.LamLowDepData) (hM : ArithmeticCondition_8) (hB : SubmoduleCardCondition_5) (hR : FamDistCondition)
    {N : ℕ} (hN : N ≤ K.Q ^ 15 * 2 ^ K.r) {g : ℝ} {l : ℕ} {s : MetricSpaceCountablePolynomialDep A n} (hl : l ≤ K.j₀)
    (I : SizeCardRepGramData K N g l s) :
    K.SubmoduleCondition_8 (K.Q ^ 43) s.y ∧ radius s.y.shiftByNegFirstMoment ≤ √2 ^ l * g + 2 ^ l * (2 * K.erImpl 60) := by
  have h₄ := powLeExp hK hl
  have indepInProof_50 := hK.powBoundInProof_13 (i := 42) (j := 43) (by norm_num)
  have hPowBoundIdentity_6 := hK.powBoundInProof_13 (i := 42) (j := 59) (by norm_num)
  have hPowBoundIdentity_4 := hK.powBoundInProof_13 (i := 57) (j := 60) (by norm_num)
  have hcnt := I.logLeFinrank
  refine ⟨(hM K hK).mono s.c _ s.y I.rep.1 (by linarith), ?_⟩
  have hcard : Fintype.card s.V ≤ K.Q ^ 60 * 2 ^ K.r := by
    have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
    calc Fintype.card s.V ≤ 2 ^ l * N := I.card
      _ ≤ 2 ^ K.j₀ * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul h₁ hN
      _ ≤ 2 * K.Q ^ 42 * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul_right _ hK.depth.2.1
      _ = 2 * K.Q ^ 57 * 2 ^ K.r := by ring
      _ ≤ K.Q ^ 60 * 2 ^ K.r := Nat.mul_le_mul_right _ (by linarith [Nat.zero_le (K.Q ^ 57)])
  have hfam := ((hB K hK).1 s.Z s.z 10 I.hElimGt I.size hcard (by norm_num)).1
  have sqrtLog_7 := (hR K hK s.Z s.w s.a s.a s.y s.y s.e s.e 100 100 s.c s.c hfam I.rep I.rep
    (by norm_num) (by norm_num) (by linarith)).2.2.1
  have torsionPoints_2 := hK.oneBound_7 (i := 60) le_rfl
  have h2 : (0 : ℝ) ≤ 2 ^ l := by positivity
  have hmul := mul_le_mul_of_nonneg_left torsionPoints_2 h2
  have hErrBound := I.err
  rw [I.gram] at sqrtLog_7
  linarith [(abs_sub_le_iff.1 sqrtLog_7).1]

end SubmoduleCardCondition

open SubmoduleCardCondition BlockCopies in
theorem hsizeHcard : DepConditionCondition := by
  intro hM _ hB hR hD A n K hK 𝒜 σ _ _ _ _ Z z w a y elimInProof_171 hsize hcard hrep
  let s₀ : MetricSpaceCountablePolynomialDep A n := ⟨𝒜, σ, inferInstance, inferInstance, inferInstance, inferInstance,
    Z, z, w, a, y, K.erImpl 60, 1⟩
  have h₀ : SizeCardRepGramData K (K.Q ^ 15 * 2 ^ K.r) (valuationLtOne K.S a 0) 0 s₀ :=
    ⟨elimInProof_171, hsize, by simpa using hcard, hrep, by simp [s₀], by simp [s₀], by simp [s₀]⟩
  refine ⟨fun l => (dataAt K s₀ l).y, fun l => (comapEqValuation K (dataAt K s₀ l)).1, rfl, fun _ => rfl, ?_⟩
  intro l hl
  exact submoduleConditionLePow hK hM hB hR le_rfl hl (dataAt_3 hK hD h₀ l hl)

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
