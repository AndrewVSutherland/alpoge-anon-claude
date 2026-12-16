module
public import P.ResidueConePoints.ProjectiveLinePoints.RangeIoi
public import P.GaloisPrimeEstimates.ScaleParameters.RangeFinDet
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
public import P.PrimeDigitModels.DigitModelConstruction.Reindex
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane.HpIndepTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem expBound_67 (g : TendstoFinsetSumCondition) {i i' : ℕ} (h : i ≤ i') :
    g.β * Real.exp (i * g.η) ≤ g.β * Real.exp (i' * g.η) := by
  have : (i : ℝ) * g.η ≤ i' * g.η := mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.hValuePos_2.le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 this) g.hValuePos.le

theorem disjointInProof_13 (g : TendstoFinsetSumCondition) {i i' : ℕ} (h : i ≠ i') :
    Disjoint (g.tendstoGtElimDistinct i) (g.tendstoGtElimDistinct i') := by
  rw [Set.disjoint_left]
  intro μ hμ hμ'
  simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at hμ hμ'
  rcases Nat.lt_or_gt_of_ne h with hlt | hlt
  · have e := expBound_67 g (Nat.succ_le_of_lt hlt)
    rw [Nat.cast_succ] at e
    linarith [hμ.2, hμ'.1]
  · have e := expBound_67 g (Nat.succ_le_of_lt hlt)
    rw [Nat.cast_succ] at e
    linarith [hμ.1, hμ'.2]

theorem matrixEqFinDet (g : TendstoFinsetSumCondition) (S : DepTauCardDepData g) (hi s : ℝ) (P : ℕ) (matrixInProof_19 : ℝ) (k : ℕ) {i : ℕ}
    (hILeK : i < g.K) {μ : ℝ} (hμ : μ ∈ g.tendstoGtElimDistinct i) (m : ℕ) :
    rangeFinDet g S hi s P matrixInProof_19 k m μ =
      (((S.f i - (m + k) : ℕ) : ℝ) * finDet g S hi s P i / matrixInProof_19).toNNReal := by
  unfold rangeFinDet
  rw [Finset.sum_eq_single i]
  · simp [hμ]
  · intro i' _ hNeInProof
    have hn : μ ∉ g.tendstoGtElimDistinct i' := fun h' => Set.disjoint_left.1 (disjointInProof_13 g hNeInProof) h' hμ
    simp [hn]
  · intro h
    exact absurd (Finset.mem_range.2 hILeK) h

theorem matrixEqZero_46 (g : TendstoFinsetSumCondition) (S : DepTauCardDepData g) (hi s : ℝ) (P : ℕ) (matrixInProof_19 : ℝ) (k : ℕ)
    {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.tendstoGtElimDistinct i) (m : ℕ) : rangeFinDet g S hi s P matrixInProof_19 k m μ = 0 := by
  unfold rangeFinDet
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [hμ i (Finset.mem_range.1 hi)]

theorem finDetNonneg_2 (g : TendstoFinsetSumCondition) (S : DepTauCardDepData g) (hi : ℝ) {s : ℝ} (P i : ℕ) (hs : 0 ≤ s) :
    0 ≤ finDet g S hi s P i := by
  unfold finDet
  split_ifs
  · exact le_min (mul_nonneg g.hValuePos.le (Real.exp_pos _).le) (div_nonneg hs (Nat.cast_nonneg _))
  · exact le_rfl

theorem matrixBound_33 (g : TendstoFinsetSumCondition) (S : DepTauCardDepData g) (hi s : ℝ) (P : ℕ) {matrixInProof_19 : ℝ} (hs : 0 ≤ s)
    (isCoprimeAlgebraMap_2 : 0 < matrixInProof_19) (m : ℕ) (μ : ℝ) :
    rangeFinDet g S hi s P matrixInProof_19 1 m μ ≤ rangeFinDet g S hi s P matrixInProof_19 0 m μ ∧
      rangeFinDet g S hi s P matrixInProof_19 0 (m + 1) μ ≤ rangeFinDet g S hi s P matrixInProof_19 1 m μ := by
  by_cases hμ : ∃ i < g.K, μ ∈ g.tendstoGtElimDistinct i
  · obtain ⟨i, hILeK, hValuePos_29⟩ := hμ
    rw [matrixEqFinDet g S hi s P matrixInProof_19 1 hILeK hValuePos_29 m, matrixEqFinDet g S hi s P matrixInProof_19 0 hILeK hValuePos_29 m,
      matrixEqFinDet g S hi s P matrixInProof_19 0 hILeK hValuePos_29 (m + 1)]
    have hq : 0 ≤ finDet g S hi s P i / matrixInProof_19 := div_nonneg (finDetNonneg_2 g S hi P i hs) isCoprimeAlgebraMap_2.le
    refine ⟨?_, ?_⟩
    · apply Real.toNNReal_le_toNNReal
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show S.f i - (m + 1) ≤ S.f i - (m + 0) by omega)) hq
    · simp only [add_zero, le_refl]
  · push Not at hμ
    simp only [matrixEqZero_46 g S hi s P matrixInProof_19 _ hμ, le_refl, and_self]

theorem spanIdentity_115 {K : Type} [Field K] {W : GaussianGeometry K} (c : Core W) {ι : Type}
    (s : Finset ι) (u : ι → c.W'.M.F) : c.evalEqZero_2 (boxSum s u) = boxSum s fun i => c.evalEqZero_2 (u i) := by
  unfold boxSum
  generalize s.toList = l
  induction l with
  | nil => simp [c.valueEqZero_31]
  | cons x l ih => simp [c.coneIdentityMatrixEq, ih]

theorem spanEqZero_19 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {ι : Type}
    (s : Finset ι) {u : ι → X} (h : ∀ i, u i = 0) : boxSum s u = 0 := by
  unfold boxSum
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons x l ih => simp [h x, ih]

theorem spanIdentity_51 (w : PairMemDomUpperData) (P : Nat.Primes) (n : ℕ) {τ σ : Type} [Fintype τ]
    [DecidableEq τ] [Fintype σ] [DecidableEq σ] (e : τ ≃ σ) {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ k, MeasurableCondition n (a k)) {E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal fun ω k => E k ω) :
    (boxSum Finset.univ fun t => w.coneImpl P n (a (e t)) (E (e t))) =
      boxSum Finset.univ fun k => w.coneImpl P n (a k) (E k) := by
  by_cases hP : 7 ≤ (P : ℕ)
  · have hc : ∀ k, w.coneImpl P n (a k) (E k) = (w.core P).evalEqZero_2 (spanRange (w.sys P hP) n (a k) (E k)) := by
      intro k
      simp [PairMemDomUpperData.coneImpl, hP]
    simp only [hc]
    rw [← spanIdentity_115, ← spanIdentity_115]
    congr 1
    obtain ⟨ℒ, coneInProof_45, hmem, -, -⟩ := (w.sys P hP).matrixEqZero_5 hE
    have hu : ∀ k, spanRange (w.sys P hP) n (a k) (E k) ∈ ℒ := fun k => hmem k _ (Cone.coneSpanRange _ (ha k))
    rw [← Finset.map_univ_equiv e, IndepIsDenseTheory.spanIdentity_7 coneInProof_45 e.toEmbedding (fun i _ => hu _)]
    rfl
  · have hc : ∀ k, w.coneImpl P n (a k) (E k) = 0 := by
      intro k
      simp [PairMemDomUpperData.coneImpl, hP]
    rw [spanEqZero_19 _ (fun t => hc (e t)), spanEqZero_19 _ hc]

theorem monoLeRflGt (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) {τ σ : Type} [Fintype τ] [DecidableEq τ]
    [Fintype σ] [DecidableEq σ] (e : τ ≃ σ) {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ k, MeasurableCondition sc.n (a k))
    {V : σ → MixedSampleSpace → ℤ} {x : w.A.M.F} (h : w.SubmoduleZModCondition sc a V x) :
    w.SubmoduleZModCondition sc (fun t => a (e t)) (fun t => V (e t)) x := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ h2 le_rfl ?_⟩
  intro P _ hQ E squarefreeInProof_10 hMaxEqBy
  have hEImpl : IsUniformLocal fun ω k => E (e.symm k) ω := IsUniformLocal.reindexImpl squarefreeInProof_10 e.symm.injective
  have hp' : ∀ k, eventProbability (fun ω => E (e.symm k) ω ≠ submoduleInProof_2 _ (V k) ω) ≤ sc.τ := by
    intro k
    have := hMaxEqBy (e.symm k)
    simpa only [Equiv.apply_symm_apply] using this
  have hd := hQ (fun k => E (e.symm k)) hEImpl hp'
  have hb := spanIdentity_51 w P sc.n e ha hEImpl
  simp only [Equiv.symm_apply_apply] at hb
  rw [hb]
  exact hd

theorem zModBound_4 {hLogBound_2 qYImpl : ℕ} [NeZero hLogBound_2] [NeZero qYImpl] {X : MixedSampleSpace → ZMod hLogBound_2} {Y : MixedSampleSpace → ZMod qYImpl}
    (h : IsUniformLocal (pairVariables X Y)) (P : ℕ) {τ : ℝ} (h4 : 4 * (P : ℝ) * qYImpl ≤ τ * hLogBound_2) :
    eventProbability (fun ω => lieLeNorm (fun ω => X ω - ((P * (Y ω).val : ℕ) : ZMod hLogBound_2)) ω ≠ lieLeNorm X ω + (-(P : ℤ)) * lieLeNorm Y ω) ≤
      τ / 4 := by
  obtain ⟨hX, -, hXY⟩ := indepIff.1 h
  have hi : Indep X (fun ω => -(P : ℤ) * lieLeNorm Y ω) :=
    hXY.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule X) (ExportDependsOnTheory.dependsOnGt Y (fun y => -(P : ℤ) * ((y.val : ℕ) : ℤ)))
  have hm : ∀ ω, |(((fun ω => -(P : ℤ) * lieLeNorm Y ω) ω : ℤ) : ℝ)| ≤ (P : ℝ) * qYImpl := by
    intro ω
    have hvImpl : ((Y ω).val : ℝ) < qYImpl := by exact_mod_cast ZMod.val_lt (Y ω)
    simp only [lieLeNorm]
    push_cast
    rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left hvImpl.le (Nat.cast_nonneg _)
  have hw := ArithmeticProofFramework.ResidueGeometry.submoduleZModLePow hX hi hm
  have hsh : mvPolynomialPolynomial_2 X (fun ω => -(P : ℤ) * lieLeNorm Y ω) = fun ω => X ω - ((P * (Y ω).val : ℕ) : ZMod hLogBound_2) := by
    funext ω
    simp only [mvPolynomialPolynomial_2, lieLeNorm]
    push_cast
    ring
  rw [hsh] at hw
  refine hw.trans ?_
  have hq : (0 : ℝ) < hLogBound_2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne hLogBound_2)
  rw [div_le_iff₀ hq]
  linarith

def elimInProof_30 {σ : Type} (hLogBound_2 qYImpl : σ → ℕ) : σ ⊕ σ → ℕ := Sum.elim hLogBound_2 qYImpl

def submoduleZMod_59 {σ : Type} [DecidableEq σ] {hLogBound_2 qYImpl : σ → ℕ} (P : ℕ) (A : Finset σ) (U : ∀ α, MixedSampleSpace → ZMod (hLogBound_2 α))
    (Yv : ∀ α, MixedSampleSpace → ZMod (qYImpl α)) : ∀ k : σ ⊕ σ, MixedSampleSpace → ZMod (elimInProof_30 hLogBound_2 qYImpl k)
  | .inl β => if β ∈ A then (fun ω => U β ω - ((P * (Yv β ω).val : ℕ) : ZMod (hLogBound_2 β))) else U β
  | .inr β => Yv β

def inlInr_39 {σ : Type} [DecidableEq σ] (α : σ) :
    Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) ≃ σ ⊕ σ where
  toFun o := match o with
    | none => .inl α
    | some (.inl k) => k.1
    | some (.inr _) => .inr α
  invFun k := if h : k = .inl α then none else if h' : k = .inr α then some (.inr ()) else some (.inl ⟨k, h, h'⟩)
  left_inv o := by
    rcases o with _ | ⟨⟨k, h1, h2⟩⟩ | ⟨⟨⟩⟩ <;> simp [*]
  right_inv k := by
    by_cases h : k = .inl α
    · subst h; simp
    by_cases h' : k = .inr α
    · subst h'; simp
    simp [h, h']

end ZeroFreeHalfPlane.HpIndepTheory
