import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound
import P.GaussianGeometryMethod.RandomIntegerVariables.LocProductSubmodules

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity)

namespace SubmoduleCardCondition

structure MetricSpaceCountablePolynomialDep (A : SubmoduleMaskElimMaskData) (n : ℕ) (𝒮 : Type) where
  V : Type
  R : Type
  gramInProof : Fintype V
  gramInProof_2 : DecidableEq V
  gramInProof_3 : Fintype R
  gramInProof_5 : DecidableEq R
  Z : V → submoduleInProof_16
  z : V → ℝ
  w : R → 𝒮 ⊕ V → A.idealMvPowerSeries
  a : R × Fin n → ℝ≥0
  y : A.M.F
  e : ℝ
  c : ℕ
  I : Finset MixedAlphabetIndex

attribute [local instance] MetricSpaceCountablePolynomialDep.gramInProof MetricSpaceCountablePolynomialDep.gramInProof_2 MetricSpaceCountablePolynomialDep.gramInProof_3 MetricSpaceCountablePolynomialDep.gramInProof_5

variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {𝒮 : Type} [Fintype 𝒮] [DecidableEq 𝒮]

def ElimInlInrCondition (K : RealDepData A n) (Z₀ : 𝒮 → submoduleInProof_16) (z₀ : 𝒮 → ℝ) (I₀ : Finset MixedAlphabetIndex) (s : MetricSpaceCountablePolynomialDep A n 𝒮)
    (p : subgroupEquiv × (s.V → submoduleInProof_16) × Finset MixedAlphabetIndex) : Prop :=
  DifferentiableOnIccCondition I₀ p.1 ∧ Disjoint I₀ p.2.2 ∧ (∀ α, DependsOn (Sum.elim s.Z p.2.1 α) (p.2.2 : Set MixedAlphabetIndex)) ∧
    (∀ P, MatrixCondition_2 P fun α => inlElim s.w α ∘ Sum.inr) ∧
    LocMeasureCondition (Sum.elim Z₀ (Sum.elim s.Z p.2.1)) (Sum.elim z₀ (Sum.elim s.z s.z)) 0 ∧
    K.subsemiringMvPolynomial (Sum.elim Z₀ (Sum.elim s.Z p.2.1)) (inlElim s.w) (inlInr_5 s.a s.a) (s.y ⊞₂ p.1 • s.y)
      (2 * s.e + 1) 100 (2 * s.c + 1) ∧
    valuationLtOne K.S (inlInr_5 s.a s.a) 0 = √2 * valuationLtOne K.S s.a 0

open Classical in
def comapEqValuation (K : RealDepData A n) (Z₀ : 𝒮 → submoduleInProof_16) (z₀ : 𝒮 → ℝ) (I₀ : Finset MixedAlphabetIndex) (s : MetricSpaceCountablePolynomialDep A n 𝒮) :
    subgroupEquiv × (s.V → submoduleInProof_16) × Finset MixedAlphabetIndex :=
  if h : ∃ p, ElimInlInrCondition K Z₀ z₀ I₀ s p then h.choose else (1, s.Z, s.I)

theorem unfoldInProof_11 {K : RealDepData A n} {Z₀ : 𝒮 → submoduleInProof_16} {z₀ : 𝒮 → ℝ} {I₀ : Finset MixedAlphabetIndex}
    {s : MetricSpaceCountablePolynomialDep A n 𝒮} (h : ∃ p, ElimInlInrCondition K Z₀ z₀ I₀ s p) :
    ElimInlInrCondition K Z₀ z₀ I₀ s (comapEqValuation K Z₀ z₀ I₀ s) := by
  unfold comapEqValuation
  split
  · next h' => exact h'.choose_spec
  · contradiction

theorem baseInProof_10 (I₀ : Finset MixedAlphabetIndex) : DifferentiableOnIccCondition I₀ 1 := by
  unfold DifferentiableOnIccCondition
  exact ResidueGeometry.setoidIff_2.mpr (one_mem _)

theorem unfoldBase (K : RealDepData A n) (Z₀ : 𝒮 → submoduleInProof_16) (z₀ : 𝒮 → ℝ) (I₀ : Finset MixedAlphabetIndex)
    (s : MetricSpaceCountablePolynomialDep A n 𝒮) : DifferentiableOnIccCondition I₀ (comapEqValuation K Z₀ z₀ I₀ s).1 := by
  unfold comapEqValuation
  split
  · next h => exact h.choose_spec.1
  · exact baseInProof_10 I₀

def next (K : RealDepData A n) (Z₀ : 𝒮 → submoduleInProof_16) (z₀ : 𝒮 → ℝ) (I₀ : Finset MixedAlphabetIndex) (s : MetricSpaceCountablePolynomialDep A n 𝒮) :
    MetricSpaceCountablePolynomialDep A n 𝒮 where
  V := s.V ⊕ s.V
  R := s.R ⊕ s.R
  gramInProof := inferInstance
  gramInProof_2 := inferInstance
  gramInProof_3 := inferInstance
  gramInProof_5 := inferInstance
  Z := Sum.elim s.Z (comapEqValuation K Z₀ z₀ I₀ s).2.1
  z := Sum.elim s.z s.z
  w := inlElim s.w
  a := inlInr_5 s.a s.a
  y := s.y ⊞₂ (comapEqValuation K Z₀ z₀ I₀ s).1 • s.y
  e := 2 * s.e + 1
  c := 2 * s.c + 1
  I := (comapEqValuation K Z₀ z₀ I₀ s).2.2

def dataAt (K : RealDepData A n) (Z₀ : 𝒮 → submoduleInProof_16) (z₀ : 𝒮 → ℝ) (I₀ : Finset MixedAlphabetIndex) (s₀ : MetricSpaceCountablePolynomialDep A n 𝒮) :
    ℕ → MetricSpaceCountablePolynomialDep A n 𝒮
  | 0 => s₀
  | l + 1 => next K Z₀ z₀ I₀ (dataAt K Z₀ z₀ I₀ s₀ l)

structure SizeCardRepGramData (K : RealDepData A n) (Z₀ : 𝒮 → submoduleInProof_16) (z₀ : 𝒮 → ℝ) (I₀ : Finset MixedAlphabetIndex) (N : ℕ)
    (g : ℝ) (l : ℕ) (s : MetricSpaceCountablePolynomialDep A n 𝒮) : Prop where
  hElimGt : LocMeasureCondition (Sum.elim Z₀ s.Z) (Sum.elim z₀ s.z) 0
  size : ∀ α, K.realInProof_2 ≤ s.z α
  card : Fintype.card s.V ≤ 2 ^ l * N
  disjointSpan : Disjoint I₀ s.I
  dep : ∀ α, DependsOn (s.Z α) (s.I : Set MixedAlphabetIndex)
  frame : ∀ P, MatrixCondition_2 P fun α => s.w α ∘ Sum.inr
  rep : K.subsemiringMvPolynomial (Sum.elim Z₀ s.Z) s.w s.a s.y s.e 100 s.c
  err : s.e + 1 = 2 ^ l * (K.erImpl 60 + 1)
  logLeFinrank : s.c + 1 = 2 ^ (l + 1)
  gram : valuationLtOne K.S s.a 0 = √2 ^ l * g

theorem powLeExp {K : RealDepData A n} (hK : K.LamLowDepData) {l : ℕ} (hl : l ≤ K.j₀) :
    2 ^ (l + 1) ≤ 4 * K.Q ^ 42 := by
  have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
  rw [pow_succ]
  linarith [hK.depth.2.1]

theorem powBoundPowSucc {K : RealDepData A n} (hK : K.LamLowDepData) (hD : SubmoduleSubgroupEquivCondition_2) {Z₀ : 𝒮 → submoduleInProof_16} {z₀ : 𝒮 → ℝ}
    {I₀ : Finset MixedAlphabetIndex} (dependsOnInProof_13 : ∀ s, DependsOn (Z₀ s) (I₀ : Set MixedAlphabetIndex)) {N : ℕ} {g : ℝ} {l : ℕ}
    {s : MetricSpaceCountablePolynomialDep A n 𝒮} (hl : l < K.j₀) (I : SizeCardRepGramData K Z₀ z₀ I₀ N g l s) :
    SizeCardRepGramData K Z₀ z₀ I₀ N g (l + 1) (next K Z₀ z₀ I₀ s) := by
  have hc : 2 * s.c ≤ K.Q ^ 60 := by
    have h₁ : 2 ^ (l + 1 + 1) ≤ 4 * K.Q ^ 42 := powLeExp hK hl
    have h₂ := hK.powBoundInProof_13 (i := 42) (j := 60) (by norm_num)
    have h₃ : 2 ^ (l + 1 + 1) = 2 * 2 ^ (l + 1) := by rw [pow_succ, mul_comm]
    linarith [I.logLeFinrank]
  obtain ⟨g', Z', I', hk, hdisj, hDepPos_3, hframe, elimInProof_171, hrep, transvectionInProof_6⟩ :=
    hD K hK Z₀ s.Z z₀ s.z I₀ s.I s.w s.a s.y s.e 100 s.c I.hElimGt I.disjointSpan dependsOnInProof_13 I.dep I.frame I.rep hc
  obtain ⟨_, d₁, e₁, f₁, c₁, r₁, g₁⟩ :=
    unfoldInProof_11 ⟨(g', Z', I'), hk, hdisj, hDepPos_3, hframe, elimInProof_171, hrep, transvectionInProof_6⟩
  refine ⟨c₁, ?_, ?_, d₁, e₁, f₁, r₁, ?_, ?_, ?_⟩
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
    rw [g₁, I.gram, pow_succ]
    ring

theorem dataAt_3 {K : RealDepData A n} (hK : K.LamLowDepData) (hD : SubmoduleSubgroupEquivCondition_2) {Z₀ : 𝒮 → submoduleInProof_16} {z₀ : 𝒮 → ℝ}
    {I₀ : Finset MixedAlphabetIndex} (dependsOnInProof_13 : ∀ s, DependsOn (Z₀ s) (I₀ : Set MixedAlphabetIndex)) {N : ℕ} {g : ℝ}
    {s₀ : MetricSpaceCountablePolynomialDep A n 𝒮} (h₀ : SizeCardRepGramData K Z₀ z₀ I₀ N g 0 s₀) :
    ∀ l ≤ K.j₀, SizeCardRepGramData K Z₀ z₀ I₀ N g l (dataAt K Z₀ z₀ I₀ s₀ l)
  | 0, _ => h₀
  | l + 1, hl => powBoundPowSucc hK hD dependsOnInProof_13 hl (dataAt_3 hK hD dependsOnInProof_13 h₀ l (Nat.le_of_succ_le hl))

theorem submoduleConditionLePow {K : RealDepData A n} (hK : K.LamLowDepData) (hM : ArithmeticCondition_8) (hB : SubmoduleCardCondition_5) (hR : FamDistCondition)
    {Z₀ : 𝒮 → submoduleInProof_16} {z₀ : 𝒮 → ℝ} {I₀ : Finset MixedAlphabetIndex} (hz₀ : ∀ s, K.realInProof_2 ≤ z₀ s)
    (hS : Fintype.card 𝒮 ≤ K.Q ^ 15 * 2 ^ K.r) {N : ℕ} (hN : N ≤ K.Q ^ 15 * 2 ^ K.r) {g : ℝ}
    {l : ℕ} {s : MetricSpaceCountablePolynomialDep A n 𝒮} (hl : l ≤ K.j₀) (I : SizeCardRepGramData K Z₀ z₀ I₀ N g l s) :
    K.SubmoduleCondition_8 (K.Q ^ 43) s.y ∧ radius s.y.shiftByNegFirstMoment ≤ √2 ^ l * g + 2 ^ l * (2 * K.erImpl 60) := by
  have h₄ := powLeExp hK hl
  have indepInProof_50 := hK.powBoundInProof_13 (i := 42) (j := 43) (by norm_num)
  have hPowBoundIdentity_6 := hK.powBoundInProof_13 (i := 42) (j := 59) (by norm_num)
  have hPowBoundIdentity_4 := hK.powBoundInProof_13 (i := 57) (j := 60) (by norm_num)
  have hcnt := I.logLeFinrank
  refine ⟨(hM K hK).mono s.c _ s.y I.rep.1 (by linarith), ?_⟩
  have hcard : Fintype.card (𝒮 ⊕ s.V) ≤ K.Q ^ 60 * 2 ^ K.r := by
    have hValuationEqOne_4 : Fintype.card s.V ≤ 2 ^ l * (K.Q ^ 15 * 2 ^ K.r) :=
      I.card.trans (Nat.mul_le_mul_left _ hN)
    have honeImpl : K.Q ^ 15 * 2 ^ K.r ≤ 2 ^ l * (K.Q ^ 15 * 2 ^ K.r) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    calc Fintype.card (𝒮 ⊕ s.V) = Fintype.card 𝒮 + Fintype.card s.V := Fintype.card_sum
      _ ≤ 2 ^ (l + 1) * (K.Q ^ 15 * 2 ^ K.r) := by rw [pow_succ]; nlinarith
      _ ≤ 4 * K.Q ^ 42 * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul_right _ h₄
      _ = 4 * K.Q ^ 57 * 2 ^ K.r := by ring
      _ ≤ K.Q ^ 60 * 2 ^ K.r :=
        Nat.mul_le_mul_right _ (by linarith [Nat.zero_le (K.Q ^ 57)] : 4 * K.Q ^ 57 ≤ K.Q ^ 60)
  have hsize : ∀ α, K.realInProof_2 ≤ Sum.elim z₀ s.z α := by
    rintro (α | α)
    · exact hz₀ α
    · exact I.size α
  have hfam := ((hB K hK).1 (Sum.elim Z₀ s.Z) (Sum.elim z₀ s.z) 10 I.hElimGt hsize hcard
    (by norm_num)).1
  have sqrtLog_7 := (hR K hK (Sum.elim Z₀ s.Z) s.w s.a s.a s.y s.y s.e s.e 100 100 s.c s.c hfam I.rep
    I.rep (by norm_num) (by norm_num) (by linarith)).2.2.1
  have torsionPoints_2 := hK.oneBound_7 (i := 60) le_rfl
  have h2 : (0 : ℝ) ≤ 2 ^ l := by positivity
  have hmul := mul_le_mul_of_nonneg_left torsionPoints_2 h2
  have hErrBound := I.err
  rw [I.gram] at sqrtLog_7
  linarith [(abs_sub_le_iff.1 sqrtLog_7).1]

section Split
variable {K : RealDepData A n} {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ]

def split (K : RealDepData A n) (σ : Type) :
    {l : σ × K.C // l.2 ≠ ∅} ⊕ {l : σ × K.C // ¬l.2 ≠ ∅} ≃ σ × K.C :=
  Equiv.sumCompl fun l : σ × K.C => l.2 ≠ ∅

theorem cardBound_284 (p : σ × K.C → Prop) [DecidablePred p] :
    Fintype.card {l // p l} ≤ Fintype.card σ * 2 ^ K.r := by
  refine (Fintype.card_subtype_le p).trans (le_of_eq ?_)
  simp [Fintype.card_prod, Fintype.card_finset]

theorem matrixConditionGt_7 (P : A.PrImpl) :
    MatrixCondition_2 P fun (α : σ) (x : {l : σ × K.C // ¬l.2 ≠ ∅}) => K.mvPolynomialIffEval σ α x.1 := by
  refine Fintype.linearIndependent_iff.2 fun g hg α => ?_
  have h := congrFun hg ⟨(α, ∅), by simp⟩
  have hr : ∀ β, K.mvPolynomialIffEval σ β (α, ∅) = if α = β then 1 else 0 := fun β => by
    simp only [RealDepData.mvPolynomialIffEval, RealDepData.row]
    split_ifs <;> simp_all [K.hMonEqOne]
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.of_apply, hr] at h
  rw [Finset.sum_eq_single α (fun β _ hβ => by simp [Ne.symm hβ]) (by simp)] at h
  simpa using h

theorem submoduleGtMul_3 {τ : Type} [Fintype τ] (e : τ ≃ σ × K.C) (Z : σ × K.C → submoduleInProof_16) :
    subalgebraMvPolynomial (submoduleInProof_21 1 Z) (eNNRealIdentity (fun v => v ∘ e.symm) (Z ∘ e)) ((0 : ℕ) * K.π) := by
  have h : ∀ ω, ¬∃ x, submoduleInProof_21 1 Z x ω ≠ eNNRealIdentity (fun v => v ∘ e.symm) (Z ∘ e) x ω := by
    rintro ω ⟨x, hx⟩
    refine hx ?_
    simp only [submoduleInProof_21, eNNRealIdentity, ResidueGeometry.setoidIff_2.mpr (one_mem _), Function.comp_apply,
      Equiv.apply_symm_apply]
    first | rfl | simp
  simp only [subalgebraMvPolynomial, Nat.cast_zero, zero_mul]
  exact (ResidueGeometry.ExportDependsOnTheory.valueEqZero_26 h).le

theorem equivSumCompGt {τ : Type} [Fintype τ] (e : τ ≃ σ × K.C) :
    TopBotCondition (fun v => v ∘ e.symm) (K.mvPolynomialIffEval σ) (fun α => K.mvPolynomialIffEval σ α ∘ e) := by
  refine ⟨⟨fun _ _ => rfl, fun u => ⟨u ∘ e, by funext l; simp⟩⟩, fun α v => ?_⟩
  simp only [natDegreeIdentity]
  rw [← Equiv.sum_comp e]
  simp

end Split

end SubmoduleCardCondition

open SubmoduleCardCondition BlockCopies in
theorem hsizeHcard : DepConditionCondition := by
  intro hM hRK hB hR hD A n K hK σ _ _ _ Z z I₀ I a y elimInProof_171 hcard hdisj hcardHdisj_2 hDepPos_3 hrep
  let e := split K σ
  let Z₀ : {l : σ × K.C // l.2 ≠ ∅} → submoduleInProof_16 := fun s => Z s.1
  let z₀ : {l : σ × K.C // l.2 ≠ ∅} → ℝ := fun s => K.filterInProof_4 z s.1
  let s₀ : MetricSpaceCountablePolynomialDep A n {l : σ × K.C // l.2 ≠ ∅} :=
    ⟨{l : σ × K.C // ¬l.2 ≠ ∅}, σ, inferInstance, inferInstance, inferInstance, inferInstance,
      fun x => Z x.1, fun x => K.filterInProof_4 z x.1, fun α => K.mvPolynomialIffEval σ α ∘ e, a, y, K.erImpl 60, 1, I⟩
  have hZe : Sum.elim Z₀ s₀.Z = Z ∘ e := by
    funext x
    cases x <;> rfl
  have hSubringMemDep : Sum.elim z₀ s₀.z = K.filterInProof_4 z ∘ e := by
    funext x
    cases x <;> rfl
  have hOneBound_23 : Fintype.card σ * 2 ^ K.r ≤ K.Q ^ 15 * 2 ^ K.r := Nat.mul_le_mul_right _ hcard
  have dependsOnInProof_13 : ∀ s, DependsOn (Z₀ s) (I₀ : Set MixedAlphabetIndex) := by
    rintro ⟨⟨α, c⟩, hc⟩
    exact hcardHdisj_2 α c hc
  have hDepIdentity_8 : LocMeasureCondition (Sum.elim Z₀ s₀.Z) (Sum.elim z₀ s₀.z) 0 := by
    rw [hZe, hSubringMemDep]
    exact Arithmetic.E.elimInr.unfoldMeasure Z (K.filterInProof_4 z) 0 elimInProof_171 e.toEmbedding
  have hCastZeroIdentity : K.subsemiringMvPolynomial (Sum.elim Z₀ s₀.Z) s₀.w a y (K.erImpl 60) 100 1 := by
    rw [hZe]
    have h := (hRK K hK Z (K.mvPolynomialIffEval σ)).carry (Z ∘ e) (fun v => v ∘ e.symm)
      (fun α => K.mvPolynomialIffEval σ α ∘ e) 1 a y (K.erImpl 60) 100 0 1 elimInProof_171.1 (submoduleGtMul_3 e Z) (equivSumCompGt e)
      (by simpa using hrep)
    simpa using h
  have h₀ : SizeCardRepGramData K Z₀ z₀ I₀ (K.Q ^ 15 * 2 ^ K.r) (valuationLtOne K.S a 0) 0 s₀ :=
    { hElimGt := hDepIdentity_8
      size := fun _ => le_max_left _ _
      card := by
        show Fintype.card {l : σ × K.C // ¬l.2 ≠ ∅} ≤ 2 ^ 0 * (K.Q ^ 15 * 2 ^ K.r)
        rw [_root_.pow_zero, one_mul]
        exact (cardBound_284 (K := K) (fun l : σ × K.C => ¬l.2 ≠ ∅)).trans hOneBound_23
      disjointSpan := hdisj
      dep := by
        rintro ⟨⟨α, c⟩, hc⟩
        simp only [not_not] at hc
        subst hc
        exact hDepPos_3 α
      frame := matrixConditionGt_7
      rep := hCastZeroIdentity
      err := by simp [s₀]
      logLeFinrank := by simp [s₀]
      gram := by simp [s₀] }
  refine ⟨fun l => (dataAt K Z₀ z₀ I₀ s₀ l).y, fun l => (comapEqValuation K Z₀ z₀ I₀ (dataAt K Z₀ z₀ I₀ s₀ l)).1,
    fun l => unfoldBase K Z₀ z₀ I₀ _, rfl, fun _ => rfl, ?_⟩
  intro l hl
  exact submoduleConditionLePow hK hM hB hR (fun _ => le_max_left _ _)
    ((cardBound_284 (K := K) (fun l : σ × K.C => l.2 ≠ ∅)).trans hOneBound_23) le_rfl hl
    (dataAt_3 hK hD dependsOnInProof_13 h₀ l hl)

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
