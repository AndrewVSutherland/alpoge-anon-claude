module
public import P.GaloisPrimeEstimates.PrimeFamilies.LamMatrix
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.ExpAddCircle
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.ToFunInvFun

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction

theorem TotalDegreeRegularCondition.unfoldLeDivIffLe (ω : TotalDegreeRegularCondition) {f : Nat.Primes → ℝ} (hf : ∀ P, 0 ≤ f P) {B K : ℝ}
    (hK : 0 < K) (hB : ∑ P ∈ ω.S, ω.w P * f P ≤ B) : ω.EvalGtNcardCondition (B / K) fun P => f P ≤ K := by
  unfold TotalDegreeRegularCondition.EvalGtNcardCondition
  rw [Finset.sum_filter]
  refine (Finset.sum_le_sum (g := fun P => ω.w P * f P / K) fun P _ => ?_).trans ?_
  · by_cases h : f P ≤ K
    · simp only [h, not_true_eq_false, if_false]
      exact div_nonneg (mul_nonneg (ω.nonneg P) (hf P)) hK.le
    · simp only [h, not_false_eq_true, if_true]
      rw [le_div_iff₀ hK]
      exact mul_le_mul_of_nonneg_left (not_le.mp h).le (ω.nonneg P)
  · rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hB hK.le

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem volumeIco {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → MixedSampleSpace → ZMod (q α)}
    (hX : IsUniformLocal fun o α => X α o) (α : σ) : IsUniformLocal (X α) := by
  exact (iffCardSubmoduleIndep.mp hX).1 α

theorem zModLePow_2 {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → MixedSampleSpace → ZMod (q α)}
    (hX : IsUniformLocal fun o α => X α o) {m : ℕ} [NeZero m] (hm : ∀ α, m ≤ q α) :
    ∃ E : σ → MixedSampleSpace → ZMod m, IsUniformLocal (fun o α => E α o) ∧
      ∀ α, eventProbability (fun o => E α o ≠ submoduleInProof_2 m (lieLeNorm (X α)) o) ≤ (m : ℝ) / q α := by
  have hZImpl : Loc (fun _ : MixedSampleSpace => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have hind : Indep (fun o α => X α o) (fun _ : MixedSampleSpace => ()) := by
    refine ⟨hX.1, hZImpl, fun c z => ?_⟩
    cases z
    simp [eventProbability]
  obtain ⟨E, Q, hGt_9, -, hpr⟩ := expIdentityLePow hX hZImpl hind hm
  refine ⟨E, ?_, fun α => ?_⟩
  · have hbal_2 : SubmoduleCondition_3 (fun (x : (α : σ) → ZMod m × Fin (q α / m)) (α : σ) => (x α).1) := by
      intro c
      have e : {x : (α : σ) → ZMod m × Fin (q α / m) // (fun α => (x α).1) = c} ≃
          ((α : σ) → Fin (q α / m)) :=
        { toFun := fun x α => (x.1 α).2
          invFun := fun b => ⟨fun α => (c α, b α), rfl⟩
          left_inv := fun x => by
            obtain ⟨x, hx⟩ := x
            subst hx
            rfl
          right_inv := fun b => rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_pi, Fintype.card_pi,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun α _ => ?_
      rw [Fintype.card_prod, mul_comm]
    exact hGt_9.comp hbal_2
  · refine le_trans ?_ (hpr α)
    unfold eventProbability
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro o ho
    simp only [Set.mem_setOf_eq] at ho ⊢
    intro heq
    apply ho
    simp only [submoduleInProof_2, lieLeNorm] at heq ⊢
    rw [heq]
    push_cast
    simp

theorem Cone.coneLeLog_2 (p n : ℕ) [Fact p.Prime] {A B : ℕ → ℝ → ℝ≥0} (hA : ∀ m μ, A m μ ≤ 1)
    (hB : ∀ m μ, B m μ ≤ 1) : Cone.finrankZMod p n A B ≤ n * Real.log p := by
  unfold Cone.finrankZMod
  have differentiableOnEqExp : (logMeasure p).real Set.univ = Real.log p := by
    have h := ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.measureEqVolume (p := p)
    have h1 : (logMeasure p) Set.univ = ((logMeasure p).map Real.log) Set.univ := by
      rw [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ]
    have hlpImpl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    rw [Measure.real, h1, h, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico]
    simp [hlpImpl]
  have hfin : IsFiniteMeasure (logMeasure p) := by
    constructor
    have h := ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.measureEqVolume (p := p)
    have h1 : (logMeasure p) Set.univ = ((logMeasure p).map Real.log) Set.univ := by
      rw [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ]
    rw [h1, h, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
  have htermImpl : ∀ i, hasSumGtSum p (ZeroFreeHalfPlane.aevalEqRange p (A i)) (ZeroFreeHalfPlane.aevalEqRange p (B i)) ≤ Real.log p := fun i => by
    unfold hasSumGtSum
    have hle : ∀ μ, ((ZeroFreeHalfPlane.aevalEqRange p (A i) μ : ℝ) - ZeroFreeHalfPlane.aevalEqRange p (B i) μ) ^ 2 ≤ 1 := fun μ => by
      have ha : (ZeroFreeHalfPlane.aevalEqRange p (A i) μ : ℝ) ≤ 1 := by
        unfold ZeroFreeHalfPlane.aevalEqRange; by_cases hm : μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p
        · rw [Set.indicator_of_mem hm]; exact_mod_cast hA i μ
        · rw [Set.indicator_of_notMem hm]; simp
      have hb : (ZeroFreeHalfPlane.aevalEqRange p (B i) μ : ℝ) ≤ 1 := by
        unfold ZeroFreeHalfPlane.aevalEqRange; by_cases hm : μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p
        · rw [Set.indicator_of_mem hm]; exact_mod_cast hB i μ
        · rw [Set.indicator_of_notMem hm]; simp
      have ha0 : (0 : ℝ) ≤ ZeroFreeHalfPlane.aevalEqRange p (A i) μ := NNReal.coe_nonneg _
      have hb0Impl : (0 : ℝ) ≤ ZeroFreeHalfPlane.aevalEqRange p (B i) μ := NNReal.coe_nonneg _
      nlinarith
    by_cases hint : Integrable (fun μ => ((ZeroFreeHalfPlane.aevalEqRange p (A i) μ : ℝ) - ZeroFreeHalfPlane.aevalEqRange p (B i) μ) ^ 2) (logMeasure p)
    · calc ∫ μ, ((ZeroFreeHalfPlane.aevalEqRange p (A i) μ : ℝ) - ZeroFreeHalfPlane.aevalEqRange p (B i) μ) ^ 2 ∂logMeasure p ≤ ∫ _μ, (1 : ℝ) ∂logMeasure p :=
            integral_mono hint (integrable_const 1) hle
        _ = Real.log p := by rw [integral_const, smul_eq_mul, mul_one, differentiableOnEqExp]
    · rw [integral_undef hint]
      exact Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  calc ∑ i ∈ Finset.range n, hasSumGtSum p (ZeroFreeHalfPlane.aevalEqRange p (A i)) (ZeroFreeHalfPlane.aevalEqRange p (B i)) ≤ ∑ _i ∈ Finset.range n, Real.log p :=
        Finset.sum_le_sum fun i _ => htermImpl i
    _ = n * Real.log p := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem PairMemDomUpperData.distEqCone_2 (w : PairMemDomUpperData) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, MeasurableCondition n (A α)) (hB : ∀ α, MeasurableCondition n (B α))
    {E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal fun o α => E α o) :
    dist (w.lNeCard P n A E) (w.lNeCard P n B E) ^ 2 = ∑ α, Cone.finrankZMod (P : ℕ) n (A α) (B α) := by
  have mkRep : ∀ C : σ → ℕ → ℝ → ℝ≥0, w.lNeCard P n C E =
      (w.core P).evalEqZero_2 (Cone.lNeCard (w.sys P hP) n C fun o α => E α o) := fun C => by
    unfold PairMemDomUpperData.lNeCard Cone.lNeCard
    simp only [PairMemDomUpperData.coneImpl, dif_pos hP]
    exact (ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.spanIdentity_16 _ _ _ _).symm
  rw [mkRep A, mkRep B, (w.core P).isometryInProof.dist_eq]
  exact Cone.distEqCone (w.sys P hP) hA hB hE

end ZeroFreeHalfPlane
