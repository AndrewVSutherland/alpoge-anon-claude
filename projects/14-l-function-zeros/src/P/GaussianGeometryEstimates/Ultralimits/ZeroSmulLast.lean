module

public import P.WittLinearExtension.WittFrames.DepthClip
public import P.GaussianGeometryEstimates.Ultralimits.IsBigOCompTendsto

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits

theorem topEqMul_2 {n : ℕ} (hn : 0 < n) (t : ℝ≥0) (f : ℕ → ℝ) :
    ∑ j : Fin n, (top n t j : ℝ) * f j = t * f (n - 1) := by
  rw [Fintype.sum_eq_single ⟨n - 1, by omega⟩ fun j hj => by
    have : (j : ℕ) + 1 ≠ n := fun e => hj (Fin.ext (by simp; omega))
    simp [top, this]]
  simp [top, Nat.sub_add_cancel hn]

theorem topEqMul {n : ℕ} (κ : ℝ) (t : ℝ≥0) : eNNRealLeMetric n κ (top n t) = t * (n * κ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [eNNRealLeMetric]
  · simp only [eNNRealLeMetric, mul_assoc]
    rw [topEqMul_2 hn t fun j => ((j : ℝ) + 1) * κ]
    push_cast [Nat.cast_sub hn]
    ring

theorem subMembershipEqZero_2 {n l : ℕ} (a : Fin n → ℝ≥0) (h : n ≤ l) : subMembership a l = 0 :=
  Finset.sum_eq_zero fun j _ => by have := j.isLt; simp only [ite_eq_right_iff]; omega

theorem subMembershipIdentity_3 {n : ℕ} (a : Fin n → ℝ≥0) (l : Fin n) : subMembership a l = a l + subMembership a (l + 1) := by
  simp only [subMembership, ← Fintype.sum_ite_eq' l a, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp_all [Fin.ext_iff] <;> omega

theorem subMembershipIdentity {n : ℕ} (a a' : Fin n → ℝ≥0) (l : ℕ) : subMembership (a + a') l = subMembership a l + subMembership a' l := by
  simp only [subMembership, Pi.add_apply, ← Finset.sum_add_distrib, ite_add_zero]

private theorem subMembershipBound_13 {n : ℕ} (a : Fin n → ℝ≥0) (l : ℕ) : subMembership a (l + 1) ≤ subMembership a l :=
  Finset.sum_le_sum fun j _ => by split_ifs <;> first | omega | simp

theorem subMembershipLeT (n : ℕ) (t : ℝ≥0) (l : ℕ) : subMembership (top n t) l ≤ t := by
  refine (Finset.sum_le_sum fun j _ => (ite_le_sup _ _ _).trans_eq (max_eq_left bot_le)).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact_mod_cast (by simpa using topEqMul_2 hn t 1 : ∑ j : Fin n, (top n t j : ℝ) = t).le

theorem addEqTop (n i : ℕ) : wt n (i + 1) = wt n i + top n 1 := by
  funext j; simp only [wt, top, Pi.add_apply]; split_ifs <;> simp

theorem subMembershipAddLeAdd (n i : ℕ) : SubMembershipCondition (wt n (i + 1)) (wt n i) := by
  intro l
  simp only [addEqTop, subMembershipIdentity]
  refine ⟨le_self_add, add_le_add le_rfl (subMembershipLeT n 1 l), ?_⟩
  by_cases hl : l + 1 < n
  · have e := subMembershipIdentity_3 (wt n i) ⟨l, by omega⟩
    have h1 : wt n i ⟨l, by omega⟩ = 1 := by simp only [wt, ite_eq_right_iff]; omega
    simp only [h1] at e
    rw [e, add_comm 1]
    exact add_le_add le_rfl (subMembershipLeT n 1 _)
  · rw [subMembershipEqZero_2 (top n 1) (by omega : n ≤ l + 1), add_zero]
    exact subMembershipBound_13 _ _

theorem sumEqMin {σ : Type} [Fintype σ] [DecidableEq σ] (n : ℕ) (κ : ℝ) (f g : σ × Fin n → ℝ) :
    ∑ p, ∑ q, f p * cardEqT σ n κ p q * g q =
      ∑ α, ∑ j : Fin n, ∑ j' : Fin n, f (α, j) * g (α, j') * ((min (j : ℕ) j' + 1) * κ) := by
  simp only [Fintype.sum_prod_type, cardEqT, mul_ite, ite_mul, mul_zero, zero_mul]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp [mul_right_comm]

theorem rangeEqAdd_8 (m : ℕ) :
    ∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m, ((min j j' : ℕ) + 1 : ℝ) =
    m * (m + 1) * (2 * m + 1) / 6 := by
  have row (m : ℕ) : ∑ j ∈ Finset.range m, ((min j m : ℕ) + 1 : ℝ) = m * (m + 1) / 2 := by
    rw [Finset.sum_congr rfl fun j hj => by rw [min_eq_left (Finset.mem_range.1 hj).le]]
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_congr rfl fun j _ => Finset.sum_range_succ _ m,
      Finset.sum_add_distrib, ih, row m, Finset.sum_range_succ, min_self]
    simp only [min_comm m, row m]
    push_cast
    ring

theorem topLePow_2 (n i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((wt n i j : ℝ) - top n i j) * (wt n i j' - top n i j') * (min (j : ℕ) j' + 1) ≤
      n ^ 3 / 3 := by
  have hc (j : Fin n) : ((wt n i j : ℝ) - top n i j) = if (j : ℕ) + 1 = n then 0 else 1 := by
    unfold wt top; split_ifs <;> simp
  simp only [hc]
  rcases n with _ | m
  · simp
  have hNeInProof (j : Fin m) : ¬ ((j : ℕ) + 1 = m + 1) := by have := j.isLt; omega
  simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, hNeInProof, ite_false, ite_true,
    one_mul, mul_one, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  have key := rangeEqAdd_8 m
  simp only [Finset.sum_range] at key
  rw [key]
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  push_cast
  nlinarith [mul_nonneg hm hm]

namespace ConeActMulActionDepthData
variable {R : UltrafilterFilterAtTopUniformOnData} (W : ConeActMulActionDepthData R)
def FamImpl {σ : Type} [Fintype σ] (R : UltrafilterFilterAtTopUniformOnData) (Z : σ → submoduleProjectiveVarieties) : Prop :=
  (∀ α, ∃ z, R.MeasureUniformOnCondition (Z α) z) ∧ R.MeasureUniformOnCondition_2 Z
variable {σ τ : Type} [Fintype σ] [Fintype τ] {Z : σ → submoduleProjectiveVarieties}

theorem FamImpl.famInProof_2 {z} (h : R.LocMeasureCondition_2 Z z) : FamImpl R Z :=
  ⟨fun α => ⟨z α, h.addGtLog α⟩, h.cardCompTendsto⟩

theorem FamImpl.detLog (h : FamImpl R Z) (α i) : Loc (Z α i) :=
  (h.1 α).choose_spec.1 () i

theorem FamImpl.comp (h : FamImpl R Z) (e : τ ↪ σ) : FamImpl R (Z ∘ e) :=
  ⟨fun β => h.1 (e β), h.2.comp h.detLog e⟩

theorem FamImpl.mvPolynomialDvdAeval [DecidableEq σ] (h : FamImpl R Z) {α γ : σ} (hNeInProof : α ≠ γ) {β χ : uniformOnInProof} (hβ : R.FilterExpCondition_2 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.MeasureUniformOnCondition (β • Z α + χ • Z γ) z) :
    FamImpl R (Function.update Z α (β • Z α + χ • Z γ)) := by
  refine ⟨fun δ => ?_, h.2.mvPolynomialDvdAeval h.detLog hNeInProof hβ h0⟩
  by_cases hδ : δ = α
  · subst hδ
    simpa using hs
  · rw [Function.update_of_ne hδ]
    exact h.1 δ

theorem valueEqZero_4 (g : ProjectiveVarietiesImpl) : g • (0 : W.X) = 0 := by
  simpa [MetricSpaceZeroMulActionCombClass.zero_smul'] using W.projectiveVarieties_8 g 0 0

theorem distIdentity_85 (g : ProjectiveVarietiesImpl) (x y : W.X) : dist (g • x) (g • y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricSpaceZeroMulActionCombClass.distEqSubmodule, MetricSpaceZeroMulActionCombClass.distEqSubmodule, W.matrixIdentity_11, W.matrixIdentity_11,
    W.matrixIdentity_11]

theorem addIdentity_24 (h : FamImpl R Z) (a b) : W.K Z (a + b) = W.K Z a ⊞ W.K Z b := by
  classical
  obtain ⟨c, hc⟩ := W.combIdentity_2 Z h.1 h.2
  exact hc ▸ c.addIdentity_7 a b

theorem combIdentityFamEq (h : FamImpl R Z) (t : ℝ≥0) (a) : W.K Z (t • a) = t • W.K Z a := by
  classical
  obtain ⟨c, hc⟩ := W.combIdentity_2 Z h.1 h.2
  exact hc ▸ c.spanIdentityEq t a

theorem valueEqZero_197 (h : FamImpl R Z) : W.K Z 0 = 0 := by
  simpa [MetricSpaceZeroMulActionCombClass.zero_smul'] using W.combIdentityFamEq h 0 0

theorem matrixEqMin (h : FamImpl R Z) (a b) : matrixInProof (W.K Z a) (W.K Z b) =
    ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (a (α, j) : ℝ) * b (α, j') * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.combIdentity_2 Z h.1 h.2
  rw [← hc, c.matrixIdentity_95, sumEqMin]

theorem distEqMin (h : FamImpl R Z) (a b) : dist (W.K Z a) (W.K Z b) ^ 2 = ∑ α, ∑ j : Fin R.n,
    ∑ j' : Fin R.n,
      ((a (α, j) : ℝ) - b (α, j)) * (a (α, j') - b (α, j')) * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.combIdentity_2 Z h.1 h.2
  rw [← hc, c.distEqSum, sumEqMin]

theorem continuousInProof_12 (h : FamImpl R Z) : Continuous (W.K Z) := by
  classical
  obtain ⟨c, hc⟩ := W.combIdentity_2 Z h.1 h.2
  exact hc ▸ c.continuousComb

theorem toEmbeddingAbsurdGt (h : FamImpl R Z) (e : τ ≃ σ) (a) :
    W.K (Z ∘ e) (fun p => a (e p.1, p.2)) = W.K Z a :=
  (W.locLamGt Z e.toEmbedding a h.1 h.2 fun p hp => absurd ⟨e.symm p.1, by simp⟩ hp).symm

theorem embeddingSubtypeEq {Z' : σ → submoduleProjectiveVarieties} (h : FamImpl R Z) (h' : FamImpl R Z') (a)
    (e : ∀ α, (∃ j, a (α, j) ≠ 0) → Z α = Z' α) : W.K Z a = W.K Z' a := by
  classical
  let ι : {α // ∃ j, a (α, j) ≠ 0} ↪ σ := Function.Embedding.subtype _
  have hvImpl (p : σ × Fin R.n) (hp : p.1 ∉ Set.range ι) : a p = 0 :=
    by_contra fun hNeInProof => hp ⟨⟨p.1, p.2, hNeInProof⟩, rfl⟩
  rw [W.locLamGt Z ι a h.1 h.2 hvImpl, W.locLamGt Z' ι a h'.1 h'.2 hvImpl,
    show Z ∘ ι = Z' ∘ ι from funext fun α => e α.1 α.2]

theorem iteEqRightIteEqLeftGt [DecidableEq σ] (h : FamImpl R Z) (α : σ) (y : Fin R.n → ℝ≥0) :
    W.K Z (fun p => if p.1 = α then y p.2 else 0) = W.K (fun _ : Unit => Z α) fun p => y p.2 := by
  let ι : Unit ↪ σ := ⟨fun _ => α, fun _ _ _ => rfl⟩
  have hvImpl (p : σ × Fin R.n) (hp : p.1 ∉ Set.range ι) : (if p.1 = α then y p.2 else 0) = 0 :=
    ite_eq_right_iff.2 fun hα => absurd ⟨(), hα.symm⟩ hp
  rw [W.locLamGt Z ι _ h.1 h.2 hvImpl]
  exact congrArg (W.K _) (funext fun p => ite_eq_left_iff.2 fun hα => absurd rfl hα)

theorem finCasesConvLhsGt {X Y : submoduleProjectiveVarieties} (h : FamImpl R ![X, Y]) (a : Fin 2 × Fin R.n → ℝ≥0) : W.K ![X, Y] a =
    W.K (fun _ : Unit => X) (fun p => a (0, p.2)) ⊞ W.K (fun _ : Unit => Y) fun p => a (1, p.2) :=
  by
  have hs : a = (fun p => if p.1 = 0 then a (0, p.2) else 0) +
      fun p => if p.1 = 1 then a (1, p.2) else 0 := by
    funext ⟨i, j⟩; fin_cases i <;> simp
  conv_lhs => rw [hs]
  rw [W.addIdentity_24 h, W.iteEqRightIteEqLeftGt h 0 fun j => a (0, j), W.iteEqRightIteEqLeftGt h 1 fun j => a (1, j)]
  rfl

theorem famFamEq {X z} (h : R.MeasureUniformOnCondition X z) (t : ℝ≥0) : W.ζ t X = t • W.ζ 1 X := by
  rw [ConeActMulActionDepthData.ζ, ConeActMulActionDepthData.ζ, ← W.combIdentityFamEq (FamImpl.famInProof_2 (z := fun _ => z) h)]
  congr 1; funext p; simp [top]

theorem matrixIdentity_218 (h : FamImpl R Z) (a) (α : σ) :
    matrixInProof (W.K Z a) (W.ζ 1 (Z α)) = eNNRealLeMetric R.n W.κ fun j => a (α, j) := by
  classical
  rw [ConeActMulActionDepthData.ζ, ← W.iteEqRightIteEqLeftGt h α (top R.n 1), W.matrixEqMin h, Fintype.sum_eq_single α fun β hβ => by
    simp [hβ]]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hn : 0 < R.n := j.pos
  rw [Fintype.sum_eq_single ⟨R.n - 1, by omega⟩ fun j' hj' => by
    have : (j' : ℕ) + 1 ≠ R.n := fun e => hj' (Fin.ext (by simp; omega))
    simp [top, this]]
  have hm : min (j : ℕ) (R.n - 1) = j := min_eq_left (by omega)
  simp [top, Nat.sub_add_cancel hn, hm, mul_assoc]

theorem mulIdentity_122 {X z} (h : R.MeasureUniformOnCondition X z) (t : ℝ≥0) : idealEqLog (W.ζ t X) = t * √W.z2Impl := by
  have h2 : idealEqLog (W.ζ 1 X) ^ 2 = W.z2Impl := by
    rw [MetricSpaceZeroMulActionCombClass.powEqFinrank]
    have := W.matrixIdentity_218 (FamImpl.famInProof_2 (z := fun _ => z) h) (fun p => top R.n 1 p.2) ()
    simp only [topEqMul, NNReal.coe_one, one_mul] at this
    exact this
  rw [W.famFamEq h, MetricSpaceZeroMulActionCombClass.valuationIdentity_3, ← h2, Real.sqrt_sq dist_nonneg]

theorem addBound_47 (x y : W.X) : W.D (x ⊞ y) ≤ W.D x + W.D y := by
  have := W.col (ι := Empty) Empty.elim (fun e => e.elim) x y (fun e => e.elim)
    (by intro e; exact e.elim)
  simp at this
  linarith

theorem depEqOne : W.D 0 = 0 := by
  simpa [MetricSpaceZeroMulActionCombClass.zero_smul'] using W.natAbsEqMul_2 0 0

theorem sumBound_48 {z : σ → ℕ → ℝ} (h : ∀ α, R.MeasureUniformOnCondition (Z α) (z α)) (hi : R.MeasureUniformOnCondition_2 Z) (a) :
    W.D (W.K Z a) ≤ ∑ α, eNNRealLeMetric R.n W.κ (fun j => a (α, j)) * R.logHeightLeFinrank_2 (z α) := by
  classical
  have hf : FamImpl R Z := ⟨fun α => ⟨z α, h α⟩, hi⟩
  let b : σ → σ × Fin R.n → ℝ≥0 := fun α p => if p.1 = α then a (α, p.2) else 0
  have hs (s : Finset σ) : W.D (W.K Z (∑ α ∈ s, b α)) ≤ ∑ α ∈ s, W.D (W.K Z (b α)) := by
    refine Finset.induction_on s (by simp [W.valueEqZero_197 hf, W.depEqOne]) ?_
    intro β s hβ ih
    rw [Finset.sum_insert hβ, Finset.sum_insert hβ, W.addIdentity_24 hf]
    exact (W.addBound_47 _ _).trans (add_le_add le_rfl ih)
  have ha : a = ∑ α, b α := by
    funext p; simp [b, Finset.sum_apply]
  calc W.D (W.K Z a) = W.D (W.K Z (∑ α, b α)) := by rw [← ha]
    _ ≤ _ := hs _
    _ ≤ _ := Finset.sum_le_sum fun α _ =>
      (congrArg W.D (W.iteEqRightIteEqLeftGt hf α fun j => a (α, j))).trans_le
        (W.mulBoundInProof_50 (Z α) (z α) (fun j => a (α, j)) (h α))

theorem fderivIdentity {Z' : σ → submoduleProjectiveVarieties} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.FilterLogCondition_2 Z Z') :
    ∃ g : ProjectiveVarietiesImpl, ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ),
      (∀ γ, ∃ y, R.MeasureUniformOnCondition (fun i ω => f γ i fun α => Z α i ω) y) → ∀ a,
      g • W.K (fun γ i ω => f γ i fun α => Z α i ω) a =
        W.K (fun γ i ω => f γ i fun α => Z' α i ω) a := by
  obtain ⟨g, hg⟩ := UltrafilterFilterAtTopUniformOnData.existsProjectiveVarietiesReal l l' hl
  refine ⟨g, fun f hy a => ?_⟩
  rw [W.impSmulGt _ g a hy]
  refine W.impLocEq _ _ a (fun γ => ?_) (fun γ i => (ResidueGeometry.Loc.productSubmodules (l' · i)).comp (f γ i))
    fun γ => UltrafilterFilterAtTopUniformOnData.RealCondition_2.comp hg (f γ)
  obtain ⟨y, hy⟩ := hy γ
  exact ⟨y, UltrafilterFilterAtTopUniformOnData.LocMeasureCondition_2.smul hy g⟩

end ConeActMulActionDepthData

end ArithmeticProofFramework.Ultralimits
