module
public import P.ResidueConePoints.ProfileSpans.LabSpanRange
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix
public import P.PrimeDigitModels.GoodRuleTowers.SpanRange
public import P.GaloisReductionEstimates.RationalBoxSums.IsGoodRule
public import P.PrimeDigitModels.DigitModelConstruction.MeasureIdentity
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.AsymptoticDist
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.PrimeDigitModels.DigitModelConstruction.SpanUnivGtAdd
public import P.PrimeDigitModels.DigitModelConstruction.MassSucc

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.FoldrConsFoldrTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {n : ℕ}

def coneInProof_22 (p : ℕ) (a : ℕ → ℝ → ℝ≥0) (m : ℕ) : ℝ → ℝ≥0 := ZeroFreeHalfPlane.aevalEqRange p (a m - a (m + 1))

def low (p : ℕ) (a : ℕ → ℝ → ℝ≥0) (m i : ℕ) : ℝ → ℝ≥0 := if i < m + 1 then coneInProof_22 p a m else 0

theorem filterInProof_7 {f : ℝ → ℝ≥0} (hf : Measurable f) {B : ℝ≥0} (hB : ∀ μ, f μ ≤ B) : IsWindowRangeWeight p (ZeroFreeHalfPlane.aevalEqRange p f) := by
  refine ⟨⟨hf.indicator (show MeasurableSet (windowRange p) from measurableSet_Ioo), ⟨B, ?_⟩⟩,
    fun μ hμ => Set.indicator_of_notMem hμ f⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self _ f μ).trans (hB μ)

theorem sumMembership_2 (s : Finset ℕ) {f : ℕ → ℝ → ℝ≥0} (h : ∀ q, IsBoundedWeight p (f q)) :
    IsBoundedWeight p (∑ q ∈ s, f q) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact IsBoundedWeight.const (p := p) 0
  | insert q s hq ih => rw [Finset.sum_insert hq]; exact (h q).add ih

omit [Fact p.Prime] in
theorem iccIdentity_2 {a : ℕ → ℝ → ℝ≥0} (hanti : ∀ m μ, a (m + 1) μ ≤ a m μ) (hzeroImpl : ∀ m, n ≤ m → a m = 0)
    {i : ℕ} (hi : i < n) (μ : ℝ) : ∑ m ∈ Finset.range n, low p a m i μ = ZeroFreeHalfPlane.aevalEqRange p (a i) μ := by
  have hLowEqAdd : ∀ m, low p a m i μ = if i ≤ m then ZeroFreeHalfPlane.aevalEqRange p (a m - a (m + 1)) μ else 0 := by
    intro m
    unfold low coneInProof_22
    by_cases h : i < m + 1
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
      rfl
  simp only [hLowEqAdd]
  by_cases hμ : μ ∈ windowRange p
  · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, Pi.sub_apply]
    have hA : Antitone fun m => a m μ := antitone_nat_of_succ_le fun m => hanti m μ
    have step : ∀ N, i ≤ N →
        ∑ m ∈ Finset.range N, (if i ≤ m then a m μ - a (m + 1) μ else 0) = a i μ - a N μ := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base =>
        rw [tsub_self]
        exact Finset.sum_eq_zero fun m hm => if_neg (by simp at hm; omega)
      | succ N hN ih =>
        rw [Finset.sum_range_succ, ih, if_pos hN, tsub_add_tsub_cancel (hA hN) (hA (Nat.le_succ N))]
    rw [step n hi.le, hzeroImpl n le_rfl]
    simp
  · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ, ite_self, Finset.sum_const_zero]

theorem spanEqRange {𝒦 : Set W.M.F} (h : SmulBoxMatrixInfixlData 𝒦) {u : ℕ → W.M.F} {z : W.M.F} (hz : z ∈ 𝒦) :
    ∀ k, (∀ i < k, u i ∈ 𝒦) →
      boxSum (Finset.range k) u ∈ 𝒦 ∧ conePairing z (boxSum (Finset.range k) u) = ∑ m ∈ Finset.range k, conePairing z (u m)
  | 0, _ => by simp [IndepIsDenseTheory.spanEqZero, h.zero, conePairing, radius]
  | k + 1, hu => by
    obtain ⟨hm, hs⟩ := spanEqRange h hz k fun i hi => hu i (by omega)
    rw [IndepIsDenseTheory.spanIdentity_22 h hu, Finset.sum_range_succ, h.add _ hm _ (hu k (by omega)) _ hz, hs]
    exact ⟨h.box _ hm _ (hu k (by omega)), rfl⟩

variable {W' : ResidueGaussianGeometry p}

theorem coneEq {𝒦 : Set W'.M.F} (h : SmulBoxMatrixInfixlData 𝒦) {x y z : W'.M.F} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦)
    (hz : z ∈ 𝒦) : (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have e := IndepIsDenseTheory.shiftElimEq h hy hz hx h.zero
  simp only [RadialMetricAction.boxEqTop] at e
  rw [RadialMetricAction.boxMidIdentityEq x (y ⊞₂ z), e, RadialMetricAction.boxMidIdentityEq y x]

theorem coneEqEq {𝒦 : Set W'.M.F} (h : SmulBoxMatrixInfixlData 𝒦) {x y r : W'.M.F} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦)
    (hr : r ∈ 𝒦) : x ⊞₂ (y ⊞₂ r) = y ⊞₂ (x ⊞₂ r) := by
  rw [← coneEq h hx hy hr, RadialMetricAction.boxMidIdentityEq x y, coneEq h hy hx hr]

theorem foldrMemK {𝒦 : Set W'.M.F} (h : SmulBoxMatrixInfixlData 𝒦) :
    ∀ {l : List W'.M.F}, (∀ x ∈ l, x ∈ 𝒦) → l.foldr (· ⊞₂ ·) 0 ∈ 𝒦
  | [], _ => h.zero
  | x :: l, hl => h.box _ (hl x List.mem_cons_self) _ (foldrMemK h fun y hy => hl y (List.mem_cons_of_mem _ hy))

theorem foldrIdentity {𝒦 : Set W'.M.F} (h : SmulBoxMatrixInfixlData 𝒦) {l₁ l₂ : List W'.M.F} (hp : l₁.Perm l₂) :
    (∀ x ∈ l₁, x ∈ 𝒦) → l₁.foldr (· ⊞₂ ·) 0 = l₂.foldr (· ⊞₂ ·) 0 := by
  induction hp with
  | nil => intro _; rfl
  | cons x _ ih =>
    intro hl
    simp only [List.foldr_cons]
    rw [ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
  | swap x y l =>
    intro hl
    simp only [List.foldr_cons]
    exact coneEqEq h (hl y (by simp)) (hl x (by simp)) (foldrMemK h fun z hz => hl z (by simp [hz]))
  | trans p₁ _ ih₁ ih₂ =>
    intro hl
    exact (ih₁ hl).trans (ih₂ fun z hz => hl z (p₁.symm.subset hz))

theorem spanMembership {σ : Type} {𝒦 : Set W'.M.F} (h : SmulBoxMatrixInfixlData 𝒦) {s : Finset σ} {u : σ → W'.M.F}
    (hu : ∀ i ∈ s, u i ∈ 𝒦) : boxSum s u ∈ 𝒦 := by
  unfold boxSum
  refine foldrMemK h fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hu i (Finset.mem_toList.1 hi)

theorem spanIdentity_61 {σ : Type} [DecidableEq σ] {𝒦 : Set W'.M.F} (h : SmulBoxMatrixInfixlData 𝒦) {s : Finset σ} {a : σ}
    (ha : a ∉ s) {u : σ → W'.M.F} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : boxSum (insert a s) u = u a ⊞₂ boxSum s u := by
  unfold boxSum
  rw [foldrIdentity h ((Finset.toList_insert ha).map u) fun x hx => ?_]
  · rfl
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact hu i (Finset.mem_toList.1 hi)

theorem spanIdentity_91 {σ : Type} [DecidableEq σ] {𝒦 : Set W'.M.F} (h : SmulBoxMatrixInfixlData 𝒦) {s t : Finset σ}
    (hd : Disjoint s t) {u : σ → W'.M.F} (hu : ∀ i ∈ s ∪ t, u i ∈ 𝒦) : boxSum (s ∪ t) u = boxSum s u ⊞₂ boxSum t u := by
  induction s using Finset.induction_on with
  | empty => simp [IndepIsDenseTheory.spanEqZero]
  | insert a s ha ih =>
    have hat : a ∉ t := Finset.disjoint_left.1 hd (Finset.mem_insert_self a s)
    have hd' : Disjoint s t := Finset.disjoint_of_subset_left (Finset.subset_insert a s) hd
    have hs : ∀ i ∈ s ∪ t, u i ∈ 𝒦 := fun i hi =>
      hu i (Finset.mem_union.2 ((Finset.mem_union.1 hi).imp_left (Finset.mem_insert_of_mem)))
    rw [Finset.insert_union, spanIdentity_61 h (by simp [ha, hat]) fun i hi => hu i (by rwa [Finset.insert_union]),
      ih hd' hs, spanIdentity_61 h ha fun i hi => hu i (Finset.mem_union_left _ hi)]
    exact (coneEq h (hu a (by simp)) (spanMembership h fun i hi => hs i (Finset.mem_union_left _ hi))
      (spanMembership h fun i hi => hs i (Finset.mem_union_right _ hi))).symm

theorem spanIdentity_37 {σ τ : Type} [DecidableEq σ] [DecidableEq τ] {𝒦 : Set W'.M.F} (h : SmulBoxMatrixInfixlData 𝒦)
    (s : Finset σ) (t : Finset τ) {u : σ × τ → W'.M.F} (hu : ∀ q, u q ∈ 𝒦) :
    boxSum (s ×ˢ t) u = boxSum s fun α => boxSum t fun β => u (α, β) := by
  induction s using Finset.induction_on with
  | empty => simp [IndepIsDenseTheory.spanEqZero]
  | insert a s ha ih =>
    let f : τ ↪ σ × τ := ⟨fun b => (a, b), fun b b' e => (Prod.mk.inj e).2⟩
    have hf : ∀ b, f b = (a, b) := fun _ => rfl
    have hsetImpl : insert a s ×ˢ t = t.map f ∪ s ×ˢ t := by
      ext ⟨x, y⟩
      simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_union, Finset.mem_map, hf, Prod.mk.injEq]
      aesop
    have hd : Disjoint (t.map f) (s ×ˢ t) := by
      rw [Finset.disjoint_left]
      rintro q hq hq'
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hq
      exact ha (Finset.mem_product.1 hq').1
    rw [hsetImpl, spanIdentity_91 h hd fun q _ => hu q, IndepIsDenseTheory.spanIdentity_7 h f fun i _ => hu (f i), ih,
      spanIdentity_61 h ha fun α _ => spanMembership h fun β _ => hu (α, β)]
    rfl

end ZeroFreeHalfPlane.Cone.FoldrConsFoldrTheory
