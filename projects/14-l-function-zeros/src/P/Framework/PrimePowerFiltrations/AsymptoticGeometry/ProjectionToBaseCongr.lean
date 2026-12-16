module

public import P.GaloisReductionEstimates.UniformModularVariables.FoundationsLemmas

import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.OrderDualCondition

import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.IRenamingCondition

import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ElimInr

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

section Cone

variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

structure SmulBoxSpanDisjointUnionRightData (𝒦 : Set X) : Prop where
  zero : (0 : X) ∈ 𝒦
  smul : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦
  box : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦

def succBoxMem (u : ℕ → X) : ℕ → X
  | 0 => 0
  | i + 1 => succBoxMem u i ⊞₂ u i

def spanToList (u : ℕ → X) (N : ℕ) : X := (N : ℝ≥0)⁻¹ • succBoxMem u N

def boxSum {σ : Type} (s : Finset σ) (u : σ → X) : X := (s.toList.map u).foldr (· ⊞₂ ·) 0

def grpOver (u : ℕ → X) (N : ℕ) : X := distBoundInter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) u

def subMembership (n n' : X) (α : ℝ) : X := α.toNNReal • n ⊞₂ (-α).toNNReal • n'

theorem SmulBoxSpanDisjointUnionRightData.projIdentitySmul {𝒦 : Set X} (h : SmulBoxSpanDisjointUnionRightData 𝒦) (hc : IsClosed 𝒦) : IsClosedConvexNonempty 𝒦 :=
  ⟨hc, RadialMetricAction.projIdentity_7 h.smul h.box, ⟨0, h.zero⟩⟩

theorem SmulBoxSpanDisjointUnionRightData.existsCharZeroIsAlgClosed_2 {𝒦 : Set X} (h : SmulBoxSpanDisjointUnionRightData 𝒦) : SmulBoxSpanDisjointUnionRightData (closure 𝒦) where
  zero := subset_closure h.zero
  smul c x hx := map_mem_closure (RadialMetricAction.continuousGe.comp (continuous_const.prodMk
    continuous_id)) hx fun y hy => h.smul c y hy
  box x hx y hy := map_mem_closure₂ (f := fun a b : X => RadialMetricAction.box a b)
    (RadialMetricAction.continuousGt.comp (continuous_fst.prodMk continuous_snd)) hx hy h.box

theorem matrixBound_29 (u : X) : SmulBoxSpanDisjointUnionRightData {x | 0 ≤ conePairing u x} ∧ IsClosed {x | 0 ≤ conePairing u x} := by
  refine ⟨⟨by simp, fun c x hx => ?_, fun x hx y hy => ?_⟩, isClosed_le
    continuous_const (RadialMetricAction.continuousGtMatrix.comp (continuous_const.prodMk continuous_id))⟩
  · simp only [Set.mem_ofPred_eq, RadialMetricAction.matrixIdentity_2] at hx ⊢; exact mul_nonneg c.2 hx
  · simp only [Set.mem_ofPred_eq] at hx hy ⊢; linarith [RadialMetricAction.matrixBound u x y]

theorem projIdentity {𝒦 : Set X} (h : SmulBoxSpanDisjointUnionRightData 𝒦) (hc : IsClosed 𝒦) (z : X) :
    proj 𝒦 z ∈ 𝒦 ∧ conePairing z (proj 𝒦 z) = radius (proj 𝒦 z) ^ 2 ∧ (∀ u ∈ 𝒦, conePairing z u ≤ conePairing (proj 𝒦 z) u) ∧
    (∀ u ∈ 𝒦, conePairing z u - radius u ^ 2 / 2 ≤ radius (proj 𝒦 z) ^ 2 / 2) ∧
    ∀ u ∈ 𝒦, dist u (proj 𝒦 z) ^ 2 ≤ radius (proj 𝒦 z) ^ 2 - (2 * conePairing z u - radius u ^ 2) := by
  obtain ⟨h₁, h₂⟩ := RadialMetricAction.projIdentity_6 (SmulBoxSpanDisjointUnionRightData.projIdentitySmul h hc) h.smul z
  have hd : ∀ u ∈ 𝒦, dist u (IsCompleteCAT0.proj 𝒦 z) ^ 2 ≤
      RadialMetricAction.radius (IsCompleteCAT0.proj 𝒦 z) ^ 2 - (2 * RadialMetricAction.conePairing z u - RadialMetricAction.radius u ^ 2) := fun u hu => by
    rw [RadialMetricAction.integrableOnEqIoi, RadialMetricAction.matrixIdentity]; linarith [h₂ u hu]
  exact ⟨IsCompleteCAT0.projMembership (SmulBoxSpanDisjointUnionRightData.projIdentitySmul h hc) z, h₁, h₂,
    fun u hu => by nlinarith [hd u hu, sq_nonneg (dist u (IsCompleteCAT0.proj 𝒦 z))], hd⟩

private theorem distLeMul_87 (u u' : ℕ → X) {δ : ℝ} :
    ∀ N : ℕ, (∀ i < N, dist (u i) (u' i) ≤ δ) → dist (succBoxMem u N) (succBoxMem u' N) ≤ N * δ
  | 0, _ => by simp [show succBoxMem u 0 = 0 from rfl, show succBoxMem u' 0 = 0 from rfl]
  | N + 1, h => (RadialMetricAction.distBound (succBoxMem u N) (u N) (succBoxMem u' N) (u' N)).trans <| by
      push_cast
      linarith [distLeMul_87 u u' N fun i hi => h i (Nat.lt_succ_of_lt hi), h N N.lt_succ_self]

private theorem distBound_49 {σ : Type} (u u' : σ → X) : ∀ l : List σ,
    dist ((l.map u).foldr RadialMetricAction.box 0) ((l.map u').foldr RadialMetricAction.box 0) ≤
      (l.map fun i => dist (u i) (u' i)).sum
  | [] => by simp
  | i :: l => (RadialMetricAction.distBound _ _ _ _).trans (add_le_add le_rfl (distBound_49 u u' l))

private theorem DependsOnIndATheory.projEqU {𝒦 : Set X} (hK : SmulBoxSpanDisjointUnionRightData 𝒦) (hc : IsClosed 𝒦)
    {z u : X} (hu : u ∈ 𝒦)
    (hle : ∀ v ∈ 𝒦, conePairing z v ≤ conePairing u v) (hn : radius u ^ 2 ≤ conePairing z u) : proj 𝒦 z = u := by
  obtain ⟨hp, h₁, h₂, -⟩ := projIdentity hK hc z
  have hsq : dist (proj 𝒦 z) u ^ 2 ≤ 0 := by
    rw [RadialMetricAction.integrableOnEqIoi]; linarith [hle _ hp, h₂ u hu, RadialMetricAction.matrixIdentity (proj 𝒦 z) u]
  exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := proj 𝒦 z) (y := u)])

private theorem DependsOnIndATheory.powEqProj {𝒦 : Set X} (hK : SmulBoxSpanDisjointUnionRightData 𝒦) (hc : IsClosed 𝒦) (z : X) :
    radius z ^ 2 = radius (proj 𝒦 z) ^ 2 + dist z (proj 𝒦 z) ^ 2 := by
  rw [RadialMetricAction.integrableOnEqIoi]; linarith [(projIdentity hK hc z).2.1]

theorem projectionToBase_congr {𝒦 : Set X} (h : SmulBoxSpanDisjointUnionRightData 𝒦) (hc : IsClosed 𝒦) {z z' : X}
    (e : ∀ u ∈ 𝒦, conePairing z u = conePairing z' u) :
    proj 𝒦 z = proj 𝒦 z' := by
  obtain ⟨hp, h₁, h₂, -⟩ := projIdentity h hc z'
  exact DependsOnIndATheory.projEqU h hc hp (fun v hvImpl => (e v hvImpl).trans_le (h₂ v hvImpl))
    (h₁.symm.trans (e _ hp).symm).le

open Finset in
theorem grpOverMembership (u : ℕ → X) (N : ℕ) :
    (∀ z, (∑ i ∈ Finset.range (N + 1), conePairing (u i) z) / (N + 1) ≤ conePairing (grpOver u N) z) ∧
    (∑ i ∈ Finset.range (N + 1), dist (grpOver u N) (u i) ^ 2) / (N + 1) =
      (∑ i ∈ Finset.range (N + 1), radius (u i) ^ 2) / (N + 1) - radius (grpOver u N) ^ 2 ∧
    (∀ u' : ℕ → X, dist (grpOver u N) (grpOver u' N) ≤
        (∑ i ∈ Finset.range (N + 1), dist (u i) (u' i)) / (N + 1)) ∧
    ∀ 𝒦 : Set X, IsClosedConvexNonempty 𝒦 → (∀ i ≤ N, u i ∈ 𝒦) → grpOver u N ∈ 𝒦 := by
  have h0 : ∀ i ∈ range (N + 1), (0 : ℝ) ≤ 1 / (N + 1) := fun _ _ => by positivity
  have h1 : ∑ _i ∈ range (N + 1), (1 / (N + 1 : ℝ)) = 1 := by simp; field_simp
  have hip := sumEqPow (range (N + 1)) _ u h0 h1
  refine ⟨fun z => ?_, ?_, fun u' => ?_, fun 𝒦 spanInProof_19 hu => IsCompleteCAT0.kMembership_3 _ _ u h0 h1 spanInProof_19
    fun i hi => hu i (Nat.lt_succ_iff.mp (mem_range.mp hi))⟩
  · simpa [← mul_sum, div_eq_inv_mul, ResidueGeometry.grpOver] using hip.1 z
  · unfold ResidueGeometry.grpOver
    set b := IsCompleteCAT0.distBoundInter (range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) u
    have hS : ∑ i ∈ range (N + 1), conePairing b (u i) = (N + 1) * radius b ^ 2 := by
      simp_rw [matrixIdentity b]; rw [← mul_sum] at hip; rw [← hip.2]; field_simp
    simp_rw [integrableOnEqIoi, sum_sub_distrib, sum_add_distrib, ← mul_sum, hS]
    simp; field_simp; ring
  · have := IsCompleteCAT0.distBound_58 _ _ u h0 h1 u'
    simpa [← mul_sum, div_eq_inv_mul, ResidueGeometry.grpOver] using this

theorem rangeLeMatrix (z : X) (u : ℕ → X) (N : ℕ) : ∑ i ∈ Finset.range N, conePairing z (u i) ≤ conePairing z
    (succBoxMem u N) := by
  convert RadialMetricAction.rangeLeMatrix z u N using 2
  induction N with
  | zero => rfl
  | succ n ih => simp only [ResidueGeometry.succBoxMem, RadialMetricAction.succBoxMem, ih]

theorem matrixBound_2 {σ : Type} (z : X) (s : Finset σ) (u : σ → X) : ∑ i ∈ s, conePairing z (u i) ≤ conePairing z
    (boxSum s u) := by
  suffices ∀ l : List X, (l.map (conePairing z)).sum ≤ conePairing z (l.foldr (· ⊞₂ ·) 0) by
    have h := this (s.toList.map u); rwa [List.map_map, Finset.sum_map_toList] at h
  intro l
  induction l with
  | nil => simp [matrixEqZero]
  | cons a l ih => simpa using by linarith [matrixBound z a (l.foldr (· ⊞₂ ·) 0)]

theorem distBound_113 (u u' : ℕ → X) (N : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h : ∀ i < N, dist (u i) (u' i) ≤ δ) :
    dist (spanToList u N) (spanToList u' N) ≤ δ := by
  rw [spanToList, spanToList, ArithmeticProofFramework.RadialMetricAction.dist_smul_eq_mul]
  rcases N.eq_zero_or_pos with rfl | hN
  · simpa using h0
  · simpa using (inv_mul_le_iff₀ (by exact_mod_cast hN)).2 (distLeMul_87 u u' N h)

theorem SmulBoxSpanDisjointUnionRightData.spanInProof {𝒦 : Set X} (h : SmulBoxSpanDisjointUnionRightData 𝒦) {σ : Type} {s : Finset σ} {u : σ → X}
    (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    boxSum s u ∈ 𝒦 :=
  ILeSqrtOfSqLeTheory.foldrMemK h.zero h.box
    (by simpa only [List.forall_mem_map, Finset.mem_toList] using hu)

theorem distBound_7 {σ : Type} (s : Finset σ) (u u' : σ → X) :
    dist (boxSum s u) (boxSum s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  rw [← Finset.sum_map_toList]
  exact distBound_49 u u' s.toList

theorem spanIdentity_4 {𝒦 : Set X} (h : SmulBoxMatrixInfixlData 𝒦) {σ : Type} [DecidableEq σ] {s : Finset σ}
    {a : σ} (ha : a ∉ s)
    {u : σ → X} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : boxSum (insert a s) u = u a ⊞₂ boxSum s u :=
  ILeSqrtOfSqLeTheory.foldrIdentity h (l' := (a :: s.toList).map u)
    (((Finset.cons_eq_insert a s ha) ▸ Finset.toList_cons ha).map u)
    (by simpa only [List.forall_mem_map, Finset.mem_toList] using hu)

theorem starIdentity {starIdentityIsClosed_2 starIdentityIsClosed_3 starIdentityIsClosed : Set X} (h₀ : SmulBoxSpanDisjointUnionRightData starIdentityIsClosed_2) (c₀ : IsClosed starIdentityIsClosed_2) (h₁ : SmulBoxSpanDisjointUnionRightData starIdentityIsClosed_3)
    (c₁ : IsClosed starIdentityIsClosed_3)
    (h₂ : SmulBoxSpanDisjointUnionRightData starIdentityIsClosed) (c₂ : IsClosed starIdentityIsClosed) (h : ∀ y ∈ starIdentityIsClosed, proj starIdentityIsClosed_3 y ∈ starIdentityIsClosed_2) (u : X) :
    radius (proj starIdentityIsClosed_3 u) ^ 2 + radius (proj starIdentityIsClosed u) ^ 2 ≤ radius u ^ 2 + radius (proj starIdentityIsClosed_2 u) ^ 2 := by
  have : dist u (proj starIdentityIsClosed_2 u) ^ 2 ≤ dist u (proj starIdentityIsClosed_3 (proj starIdentityIsClosed u)) ^ 2 := by
    gcongr; exact distBound_14 (SmulBoxSpanDisjointUnionRightData.projIdentitySmul h₀ c₀) u (h _ (projMembership (SmulBoxSpanDisjointUnionRightData.projIdentitySmul h₂ c₂) u))
  linarith [distBound_101 (SmulBoxSpanDisjointUnionRightData.projIdentitySmul h₁ c₁) u (proj starIdentityIsClosed u), DependsOnIndATheory.powEqProj h₀ c₀ u,
    DependsOnIndATheory.powEqProj h₁ c₁ u, DependsOnIndATheory.powEqProj h₂ c₂ u]

end Cone

section G

variable {X : Type} [MulAction mixedRenamingGroup X] {Γ Δ Θ : Type}

def IsFixedByStabilizer (Z : MixedSampleSpace → Γ) (y : X) : Prop := ∀ g : mixedRenamingGroup, moveVar g Z = Z → g • y = y

def IsRenamingInvariant (y : X) : Prop := ∀ g : mixedRenamingGroup, g • y = y

def RenamingDisjointCondition (I : Finset MixedAlphabetIndex) (y : X) : Prop :=
  ∀ (g : mixedRenamingGroup) (I' : Finset MixedAlphabetIndex), Renaming g.1 I' → Disjoint I I' → g • y = y

def FamElimInrDepNilData.subringInProof_3 (B : FamElimInrDepNilData) (y : X) : Prop := RenamingDisjointCondition B.I (B.g⁻¹ • y)

def SubmoduleMatrixSubmoduleSize_2 (y : X) : Prop := ∃ I, RenamingDisjointCondition I y

def SubmoduleMatrixSubmoduleSize (y : X) : Prop := ∃ I, IsFixedByStabilizer (submoduleSize I) y

def Eqv [Fintype Γ] (x : (MixedSampleSpace → Γ) → X) : Prop := ∀ (g : mixedRenamingGroup)
    (E : MixedSampleSpace → Γ), IsUniformLocal E → g • x E = x (moveVar g E)

open Classical in
def locInProof_3 (E₀ : MixedSampleSpace → Γ) (y : X) (E : MixedSampleSpace → Γ) : X := if h : ∃ g : mixedRenamingGroup, moveVar g E₀ = E then
    h.choose • y else y

theorem IsFixedByStabilizer.mono {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {y : X} (h : IsFixedByStabilizer Z y) (hZImpl : IsDeterminedBy Z Z') : IsFixedByStabilizer Z' y :=
  fun g hg => h g (funext fun ω => hZImpl _ _ (congrFun hg ω))

theorem IsFixedByStabilizer.smul {Z : MixedSampleSpace → Γ} {y : X} (h : IsFixedByStabilizer Z y) (g : mixedRenamingGroup) : IsFixedByStabilizer (moveVar g Z)
    (g • y) := fun k hh => by
  have hk := h (g⁻¹ * k * g) (funext fun ω => by
    have := congrFun hh (g.1 ω)
    simp only [moveVar, Function.comp_apply, Equiv.symm_apply_apply] at this
    exact this)
  nth_rw 2 [← hk]
  simp [smul_smul, mul_assoc]

theorem IsRenamingInvariant.aevalEqU {y : X} (h : IsRenamingInvariant y) (Z : MixedSampleSpace → Γ) : IsFixedByStabilizer Z y :=
  fun g _ => h g

theorem IsFixedByStabilizer.impMono {Z : MixedSampleSpace → Γ} {y : X} (h : IsFixedByStabilizer Z y) (hZImpl : Loc Z) : SubmoduleMatrixSubmoduleSize y :=
  hZImpl.imp fun _ hI => IsFixedByStabilizer.mono h fun _ _ h => hI fun n hn => congrFun h ⟨n, hn⟩

theorem IsFixedByStabilizer.renamingZIdentity {Z : MixedSampleSpace → Γ} {y : X} (h : IsFixedByStabilizer Z y) {I : Finset MixedAlphabetIndex}
    (hZImpl : DependsOn Z (I : Set MixedAlphabetIndex)) :
    RenamingDisjointCondition I y :=
  fun g _ hg hd => h g (Renaming.zIdentity_2 hg hd.symm hZImpl)

theorem IsFixedByStabilizer.on {Z : MixedSampleSpace → Γ} {y : X} (h : IsFixedByStabilizer Z y) {B : FamElimInrDepNilData} (hZImpl : B.SetoidKerCondition Z) : B.subringInProof_3 y := by
  refine IsFixedByStabilizer.renamingZIdentity (h.smul B.g⁻¹) ?_
  rw [dependsOnIffElimInr, setoidEqElimInr, ArithmeticProofFramework.SamplePartition.IsSupportedOn, Setoid.le_def]
  exact fun hab => hZImpl (show ArithmeticProofFramework.coordinatePartition B.I _ _ by simpa [Equiv.Perm.inv_def] using hab)

theorem RenamingDisjointCondition.mono {I J : Finset MixedAlphabetIndex} {y : X} (h : RenamingDisjointCondition I y) (hJImpl : I ⊆ J) : RenamingDisjointCondition J y :=
  fun g I' hg hd => h g I' hg (Disjoint.mono_left hJImpl hd)

theorem RenamingDisjointCondition.elimNeZero {I I₁ I₂ : Finset MixedAlphabetIndex} {y : X} (h : RenamingDisjointCondition (I ∪ I₁) y) {g : mixedRenamingGroup}
    (hg : EquivPermCondition g I₁ I₂)
    (hd : Disjoint I (I₁ ∪ I₂)) : RenamingDisjointCondition (I ∪ I₂) (g • y) := by
  intro k I' hh hd'
  rw [Finset.disjoint_union_left] at hd'
  obtain ⟨I'', hHeightEqHh, h₁, h₂⟩ := ILeSqrtOfSqLeTheory.existsIRenaming hg hh
  simpa [smul_smul, mul_assoc] using congrArg (g • ·) (h _ I'' hHeightEqHh
    (Finset.disjoint_union_left.2 ⟨h₂ I hd hd'.1, (h₁ hd'.2.symm).symm⟩))

private theorem iffElimCondition {I : Finset MixedAlphabetIndex} {a b : MixedSampleSpace} : outsidePartition I a b ↔ ∀ n, n ∉ I → a n = b n := by
  unfold outsidePartition; rw [Setoid.ker_def, funext_iff]; simp

private theorem valuationBoundIff {I : Finset MixedAlphabetIndex} {a b : MixedSampleSpace} : coordinatePartition I a b ↔ ∀ n ∈ I, a n = b n := by
  unfold coordinatePartition; rw [Setoid.ker_def, funext_iff]; simp

private theorem iffRenaming_2 {Y Y' : SamplePartition MixedAlphabetIndex} {q : Equiv.Perm MixedSampleSpace}
    (h : Y.move q = Y') (a b : MixedSampleSpace) :
    Y a b ↔ Y' (q a) (q b) := by
  subst h; show _ ↔ Y (q.symm (q a)) (q.symm (q b)); simp

private theorem valuationBoundIdentity_20 (A I : Finset MixedAlphabetIndex) : outsidePartition (A \ I) = coordinatePartition I ⊓ outsidePartition A :=
  Setoid.ext fun _ _ => by
    simp only [Setoid.inf_iff_and, valuationBoundIff, iffElimCondition, Finset.mem_sdiff]; grind

private theorem valuationBound_84 {g : Equiv.Perm MixedSampleSpace} {I' : Finset MixedAlphabetIndex} (hg : Renaming g I')
    {u v : MixedSampleSpace} (h : coordinatePartition I' (g u) (g v)) : coordinatePartition I' u v := by
  let w : MixedSampleSpace := fun n => if n ∈ I' then u n else v n
  have hw := valuationBoundIff.1 (hg.2 u w (valuationBoundIff.2 fun n hn => by simp [w, hn]))
  have := valuationBoundIff.1 h; have := iffElimCondition.1 (hg.1 w); have := iffElimCondition.1 (hg.1 v)
  have hwv : w = v := g.injective (funext fun n => by grind)
  exact valuationBoundIff.2 fun n hn => by simpa [w, hn] using congrFun hwv n

private theorem iffHdDisjointRight {g : Equiv.Perm MixedSampleSpace} {I I' : Finset MixedAlphabetIndex}
    (hg : Renaming g I') (hd : Disjoint I I') (u v : MixedSampleSpace) : outsidePartition I u v ↔ outsidePartition I (g u) (g v) := by
  have := iffElimCondition.1 (hg.1 u); have := iffElimCondition.1 (hg.1 v); have hd' := Finset.disjoint_right.1 hd
  simp only [iffElimCondition]; refine ⟨fun h => ?_, fun h => ?_⟩
  · have := valuationBoundIff.1 (hg.2 u v (valuationBoundIff.2 fun n hn => h n (hd' hn))); grind
  · have := valuationBoundIff.1 (valuationBound_84 hg (valuationBoundIff.2 fun n hn => h n (hd' hn))); grind

private theorem moveIdentity_14 {g : mixedRenamingGroup} {I I' : Finset MixedAlphabetIndex} (hg : Renaming (↑g) I')
    (hd : Disjoint I I') : SamplePartition.move (↑g) (outsidePartition I) = outsidePartition I :=
  Setoid.ext fun ω ω' => (iffHdDisjointRight hg hd _ _).trans <| by
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem renamingInProof_9 {k : Equiv.Perm MixedSampleSpace} {J I : Finset MixedAlphabetIndex} (hk : Renaming k J)
    (hfix : ∀ a, coordinatePartition I (k a) a) (hoff : ∀ a b, outsidePartition I a b → outsidePartition I (k a) (k b)) :
    Renaming k (J \ I) := by
  refine ⟨fun a => by rw [valuationBoundIdentity_20]; exact ⟨hfix a, hk.1 a⟩,
    fun a b hab => valuationBoundIff.2 fun n hn => ?_⟩
  let c : MixedSampleSpace := fun m => if m ∈ I then b m else a m
  refine (iffElimCondition.1 (hoff a c (iffElimCondition.2 fun m hm => by simp [c, hm])) n
    (Finset.mem_sdiff.1 hn).2).trans (valuationBoundIff.1 (hk.2 c b (valuationBoundIff.2 fun m hm => ?_)) n
    (Finset.mem_sdiff.1 hn).1)
  by_cases hmI : m ∈ I
  · simp [c, hmI]
  · simpa [c, hmI] using valuationBoundIff.1 hab m (Finset.mem_sdiff.2 ⟨hm, hmI⟩)

private theorem equivPerm_47 {I I' : Finset MixedAlphabetIndex} {z : X} (hz : RenamingDisjointCondition I z) {q : mixedRenamingGroup}
    (sinInProof_4 : (coordinatePartition I).move (q : Equiv.Perm MixedSampleSpace) = coordinatePartition I')
    (hoff : (outsidePartition I).move (q : Equiv.Perm MixedSampleSpace) = outsidePartition I') : RenamingDisjointCondition I' (q • z) := by
  intro h J hh hd
  set k : mixedRenamingGroup := q⁻¹ * h * q
  have hEquivIdentity_2 : ∀ a, (q : Equiv.Perm MixedSampleSpace) ((k : Equiv.Perm MixedSampleSpace) a) =
      (h : Equiv.Perm MixedSampleSpace) ((q : Equiv.Perm MixedSampleSpace) a) := fun a => by simp [k]
  have hm := moveIdentity_14 hh hd
  obtain ⟨J₀, hJ₀⟩ := (k.2 : IsRenaming (k : Equiv.Perm MixedSampleSpace))
  have hk := renamingInProof_9 (I := I) hJ₀ (fun a => (iffRenaming_2 sinInProof_4 _ _).2 (by
      rw [hEquivIdentity_2, valuationBoundIff]; exact fun m hm => iffElimCondition.1 (hh.1 _) m (Finset.disjoint_left.1 hd hm)))
    fun a b hab => by
      rw [iffRenaming_2 hoff, hEquivIdentity_2, hEquivIdentity_2, ← iffRenaming_2 hm]
      exact (iffRenaming_2 hoff a b).1 hab
  exact inv_smul_eq_iff.1 (by simpa [k, mul_smul] using hz k _ hk Finset.disjoint_sdiff)

theorem RenamingDisjointCondition.renaming {I : Finset MixedAlphabetIndex} {y : X} (h : RenamingDisjointCondition I y) {g : mixedRenamingGroup}
    (hg : Renaming g.1 I) :
    RenamingDisjointCondition I (g • y) :=
  equivPerm_47 h hg.valuationBoundIdentity.1 hg.valuationBoundIdentity.2

theorem FamElimInrDepNilData.subringInProof_3.monoSubsetUnionLeft {B : FamElimInrDepNilData} {y : X} (h : B.subringInProof_3 y) : SubmoduleMatrixSubmoduleSize_2 y := by
  obtain ⟨J, hJImpl⟩ := (B.g.2 : IsRenaming (B.g : Equiv.Perm MixedSampleSpace))
  exact ⟨B.I ∪ J, smul_inv_smul B.g y ▸ RenamingDisjointCondition.renaming (y := B.g⁻¹ • y)
    (fun g I' hg hd => h g I' hg (Disjoint.mono_left Finset.subset_union_left hd))
    (hJImpl.mono Finset.subset_union_right)⟩

theorem IsFixedByStabilizer.monoSubsetUnionLeft {Z : MixedSampleSpace → Γ} {y : X} (h : IsFixedByStabilizer Z y) (hZImpl : Loc Z) : SubmoduleMatrixSubmoduleSize_2 y :=
  ⟨_, IsFixedByStabilizer.renamingZIdentity h hZImpl.choose_spec⟩

private theorem subringInProof_429 {B B' : FamElimInrDepNilData} (hvImpl : B.existsArithmeticAbelianHeights = B'.existsArithmeticAbelianHeights) (hc : B.evalEqFderiv = B'.evalEqFderiv) {y : X}
    (hy : B.subringInProof_3 y) : B'.subringInProof_3 y := by
  have e : ∀ Y Y' : SamplePartition MixedAlphabetIndex, Y.move (B.g : Equiv.Perm MixedSampleSpace) = Y'.move (B'.g : Equiv.Perm MixedSampleSpace) →
      Y.move ((B'.g⁻¹ * B.g : mixedRenamingGroup) : Equiv.Perm MixedSampleSpace) = Y' := fun Y Y' h => by
    rw [Subgroup.coe_mul, SamplePartition.move_mul, h, ← SamplePartition.move_mul, ← Subgroup.coe_mul, inv_mul_cancel]; rfl
  simpa [FamElimInrDepNilData.subringInProof_3, mul_smul] using equivPerm_47 hy (e _ _ hvImpl) (e _ _ hc)

theorem FamElimInrDepNilData.subringIff_2 {B B' : FamElimInrDepNilData} (h : B.existsArithmeticAbelianHeights = B'.existsArithmeticAbelianHeights) (h' : B.evalEqFderiv = B'.evalEqFderiv)
    (y : X) : B.subringInProof_3 y ↔ B'.subringInProof_3 y :=
  ⟨subringInProof_429 h h', subringInProof_429 h.symm h'.symm⟩

theorem Eqv.aevalEqU [Fintype Γ] {x : (MixedSampleSpace → Γ) → X} (h : Eqv x) {E : MixedSampleSpace → Γ}
    (hE : IsUniformLocal E) : IsFixedByStabilizer E (x E) :=
  fun g hg => (h g E hE).trans (by rw [hg])

theorem Eqv.comp [Fintype Γ] [Fintype Δ] {x : (MixedSampleSpace → Δ) → X} (h : Eqv x) {f : Γ → Δ}
    (hf : SubmoduleCondition_3 f) :
    Eqv fun E : MixedSampleSpace → Γ => x (f ∘ E) :=
  fun g E hE => h g (f ∘ E) (IsUniformLocal.comp hE hf)

theorem locIdentity_6 {E₀ : MixedSampleSpace → Γ} {y : X} (h : IsFixedByStabilizer E₀ y) (g : mixedRenamingGroup) : locInProof_3 E₀ y
    (moveVar g E₀) = g • y := by
  have hex : ∃ g', moveVar g' E₀ = moveVar g E₀ := ⟨g, rfl⟩
  simp only [locInProof_3, hex, dite_true]
  have hfix : moveVar (g⁻¹ * hex.choose) E₀ = E₀ := (congrArg (moveVar g⁻¹) hex.choose_spec).trans
    (show moveVar (g⁻¹ * g) E₀ = E₀ by rw [inv_mul_cancel]; rfl)
  calc hex.choose • y = g • (g⁻¹ * hex.choose) • y := by rw [smul_smul, mul_inv_cancel_left]
    _ = g • y := by rw [h _ hfix]

theorem eqvEqY [Fintype Γ] {E₀ : MixedSampleSpace → Γ} {y : X} (h₀ : IsUniformLocal E₀) (h : IsFixedByStabilizer E₀ y) :
    Eqv (locInProof_3 E₀ y) ∧ locInProof_3 E₀ y E₀ = y := by
  refine ⟨fun g E hE => ?_, (locIdentity_6 h 1).trans (one_smul _ _)⟩
  obtain ⟨g', rfl⟩ := conj' h₀.1 hE.1
    (ExportDependsOnTheory.bothInProof h₀ hE)
  rw [locIdentity_6 h, show moveVar g (moveVar g' E₀) = moveVar (g * g') E₀ from rfl, locIdentity_6 h,
    mul_smul]

variable [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

def projFixedByStabilizer (Z : MixedSampleSpace → Γ) (u : X) : X := proj {y | IsFixedByStabilizer Z y} u

def polynomialIff (u : X) : X := proj {y | IsRenamingInvariant y} u

def projMatrix (I : Finset MixedAlphabetIndex) (u : X) : X := proj {y | RenamingDisjointCondition I y} u

def IsPolarToInvariants (x : X) : Prop := ∀ p : X, IsRenamingInvariant p → conePairing x p ≤ 0

variable [IsIsometricSMul mixedRenamingGroup X] [SMulCommClass mixedRenamingGroup ℝ≥0 X]

theorem valueEqZero_4 (g : mixedRenamingGroup) : g • (0 : X) = 0 := by
  rw [← RadialMetricAction.zero_smul' (0 : X), smul_comm, RadialMetricAction.zero_smul', RadialMetricAction.zero_smul']

theorem isometrySmulLipschitzWithEq (g : mixedRenamingGroup) (x y : X) : g • (x ⊞₂ y) = g • x ⊞₂ g • y := by
  simp only [box, mid]
  rw [smul_comm, isometrySmulClosureEq g x y ⟨by norm_num, by norm_num⟩]

theorem matrixIdentity_11 (g : mixedRenamingGroup) (x y : X) : conePairing (g • x) (g • y) = conePairing x y := by
  simp only [conePairing, radius]
  conv_lhs => rw [← valueEqZero_4 (X := X) g]
  simp only [_root_.dist_smul]

theorem spanIdentity_2 (g : mixedRenamingGroup) {σ : Type} (s : Finset σ)
    (u : σ → X) : g • boxSum s u = boxSum s fun i => g • u i := by
  change g • (s.toList.map u).foldr (· ⊞₂ ·) 0 = (s.toList.map fun i => g • u i).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact valueEqZero_4 g
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, isometrySmulLipschitzWithEq, ih]

theorem projIdentity_15 (g : mixedRenamingGroup) {𝒦 : Set X} (h : IsClosedConvexNonempty 𝒦) (u : X) : g • proj 𝒦 u = proj
    ((g • ·) '' 𝒦) (g • u) := by
  exact IsCompleteCAT0.projIdentity_5 (isometry_smul X g) h u

private theorem midIdentity_17 (g : mixedRenamingGroup) (x y : X) : g • IsCompleteCAT0.mid x y = IsCompleteCAT0.mid
    (g • x) (g • y) := by
  have hm := IsCompleteCAT0.distBound_20 (g • x) (g • y) (g • IsCompleteCAT0.mid x y)
  have hx := IsCompleteCAT0.distBound_20 x y x
  have hy := IsCompleteCAT0.distBound_20 x y y
  simp only [_root_.dist_smul, dist_self] at hm hx hy
  rw [dist_comm x, dist_comm y, dist_comm y x] at *
  exact dist_le_zero.mp (by
    nlinarith [@dist_nonneg X _ (g • IsCompleteCAT0.mid x y) (IsCompleteCAT0.mid (g • x) (g • y))])

private theorem submoduleMatrixIdentity_3 (g : mixedRenamingGroup) (Z : MixedSampleSpace → Γ) :
    (g • · : X → X) '' {y | IsFixedByStabilizer Z y} = {y | IsFixedByStabilizer (moveVar g Z) y} := by
  refine Set.ext fun y => ⟨?_, fun hy => ⟨g⁻¹ • y, ?_, smul_inv_smul g y⟩⟩
  · rintro ⟨x, hx, rfl⟩; exact IsFixedByStabilizer.smul hx g
  · have h := IsFixedByStabilizer.smul hy g⁻¹
    rwa [show moveVar g⁻¹ (moveVar g Z) = Z from funext fun i => by simp [moveVar, Equiv.Perm.inv_def]] at h

theorem isClosedIdentity_2 (S : Set mixedRenamingGroup) : SmulBoxSpanDisjointUnionRightData {y : X | ∀ g ∈ S, g • y = y} ∧ IsClosed
    {y : X | ∀ g ∈ S, g • y = y} := by
  refine ⟨⟨fun g _ => ?_, fun c x hx g hg => ?_, fun x hx y hy g hg => ?_⟩, ?_⟩
  · rw [← RadialMetricAction.zero_smul' (0 : X), smul_comm, RadialMetricAction.zero_smul', RadialMetricAction.zero_smul']
  · rw [smul_comm, hx g hg]
  · rw [RadialMetricAction.box, smul_comm, midIdentity_17, hx g hg, hy g hg]
  · simp only [Set.ofPred_forall]
    exact isClosed_biInter fun g _ => isClosed_eq (isometry_smul X g).continuous continuous_id

theorem submoduleMatrixIsClosed (Z : MixedSampleSpace → Γ) : SmulBoxSpanDisjointUnionRightData {y : X | IsFixedByStabilizer Z y} ∧ IsClosed {y : X | IsFixedByStabilizer Z y} :=
  isClosedIdentity_2 fun g => moveVar g Z = Z

theorem isClosedInProof_2 : SmulBoxSpanDisjointUnionRightData {y : X | IsRenamingInvariant y} ∧ IsClosed {y : X | IsRenamingInvariant y} := by
  simpa only [IsRenamingInvariant, Set.mem_univ, forall_const] using isClosedIdentity_2 (X := X) Set.univ

theorem isClosedInProof (I : Finset MixedAlphabetIndex) : SmulBoxSpanDisjointUnionRightData {y : X | RenamingDisjointCondition I y} ∧ IsClosed
    {y : X | RenamingDisjointCondition I y} := by
  simpa only [RenamingDisjointCondition, Set.mem_ofPred_eq, forall_exists_index, and_imp] using
    isClosedIdentity_2 (X := X) {g | ∃ I', Renaming g.1 I' ∧ Disjoint I I'}

theorem subringIsClosed (B : FamElimInrDepNilData) : SmulBoxSpanDisjointUnionRightData {y : X | B.subringInProof_3 y} ∧ IsClosed {y : X | B.subringInProof_3 y} := by
  obtain ⟨hc, hclImpl⟩ := isClosedInProof (X := X) B.I
  refine ⟨⟨?_, fun c x hx => ?_, fun x hx y hy => ?_⟩, hclImpl.preimage (continuous_const_smul B.g⁻¹)⟩
  · exact (congrArg (RenamingDisjointCondition B.I) (valueEqZero_4 B.g⁻¹)).mpr hc.zero
  · exact (congrArg (RenamingDisjointCondition B.I) (smul_comm B.g⁻¹ c x)).mpr (hc.smul c _ hx)
  · exact (congrArg (RenamingDisjointCondition B.I) (isometrySmulLipschitzWithEq B.g⁻¹ x y)).mpr (hc.box _ hx _ hy)

theorem locIdentity_3 (g : mixedRenamingGroup) (Z : MixedSampleSpace → Γ) (u : X) : g • projFixedByStabilizer Z u = projFixedByStabilizer (moveVar g Z) (g • u) := by
  have hS : SmulBoxSpanDisjointUnionRightData {y : X | IsFixedByStabilizer Z y} ∧ IsClosed {y : X | IsFixedByStabilizer Z y} :=
    isClosedIdentity_2 {h | moveVar h Z = Z}
  have h := IsCompleteCAT0.projIdentity_5 (isometry_smul X g) (SmulBoxSpanDisjointUnionRightData.projIdentitySmul hS.1 hS.2) u
  rwa [submoduleMatrixIdentity_3] at h

theorem polynomialIffIdentity (g : mixedRenamingGroup) (u : X) : polynomialIff (g • u) = polynomialIff u ∧ g • polynomialIff u = polynomialIff u := by
  obtain ⟨hc, hclImpl⟩ := isClosedInProof_2 (X := X)
  have hfix : g • polynomialIff u = polynomialIff u := (projIdentity hc hclImpl u).1 g
  have himgImpl : (fun x : X => g • x) '' {y | IsRenamingInvariant y} = {y | IsRenamingInvariant y} :=
    Set.ext fun y => ⟨by rintro ⟨x, hx, rfl⟩; exact show IsRenamingInvariant (g • x) by rw [hx g]; exact hx,
      fun hy => ⟨y, hy, hy g⟩⟩
  have hg := projIdentity_15 g (SmulBoxSpanDisjointUnionRightData.projIdentitySmul hc hclImpl) u
  rw [himgImpl] at hg
  exact ⟨hg.symm.trans hfix, hfix⟩

theorem projMonoEq {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : IsDeterminedBy Z Z') (h' : IsDeterminedBy Z' Z)
    (u : X) : projFixedByStabilizer Z u = projFixedByStabilizer Z' u := by
  unfold projFixedByStabilizer
  congr 1
  exact Set.ext fun _ => ⟨fun hy => IsFixedByStabilizer.mono hy h, fun hy => IsFixedByStabilizer.mono hy h'⟩

theorem polynomialIffIdentity_2 (c : Γ) (u : X) : projFixedByStabilizer (fun _ => c) u = polynomialIff u := by
  unfold projFixedByStabilizer polynomialIff
  congr 1
  exact Set.ext fun _ => ⟨fun hy g => hy g rfl, fun hy g _ => hy g⟩

theorem matrixConditionIffPolynomialIff (x : X) : IsPolarToInvariants x ↔ polynomialIff x = 0 := by
  obtain ⟨hc, hclImpl⟩ := isClosedInProof_2 (X := X)
  obtain ⟨hmem, hself, hle, -⟩ := projIdentity hc hclImpl x
  refine ⟨fun hx => ?_, fun h0 p hp => (hle p hp).trans_eq (by
    rw [show proj {y : X | IsRenamingInvariant y} x = 0 from h0, matrixEqZero_2])⟩
  have hsq : radius (polynomialIff x) ^ 2 = 0 := le_antisymm (hself ▸ hx _ hmem) (sq_nonneg _)
  exact iffDistEqZeroDistIdentity.1 (pow_eq_zero_iff two_ne_zero |>.1 hsq)

theorem IsPolarToInvariants.g {x : X} (h : IsPolarToInvariants x) (g : mixedRenamingGroup) : IsPolarToInvariants (g • x) := fun p hp =>
  (congrArg (conePairing (g • x)) (hp g)).symm.trans (matrixIdentity_11 g x p) ▸ h p hp

theorem IsPolarToInvariants.smul {x : X} (h : IsPolarToInvariants x) (c : ℝ≥0) : IsPolarToInvariants (c • x) := fun p hp => by
  rw [matrixIdentity_4]
  exact mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg (h p hp)

theorem isClosedMatrixCondition_2 : IsClosed {x : X | IsPolarToInvariants x} := by
  have hsetImpl : {x : X | IsPolarToInvariants x} = ⋂ p ∈ {p : X | IsRenamingInvariant p}, {x | conePairing x p ≤ 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rfl
  rw [hsetImpl]
  exact isClosed_biInter fun p _ => isClosed_le (by unfold RadialMetricAction.conePairing RadialMetricAction.radius; fun_prop)
    continuous_const

structure DepConditionCondition (I I₁ : Finset MixedAlphabetIndex) (σ : ℕ → mixedRenamingGroup) (J : ℕ → Finset MixedAlphabetIndex) : Prop where
  disjointInProof_8 : Disjoint I I₁
  elimNeZero : ∀ i, EquivPermCondition (σ i) I₁ (J i)
  indepFunGt : ∀ i, Disjoint (J i) (I ∪ I₁)
  disjointSpan : Pairwise fun i i' => Disjoint (J i) (J i')

theorem integralEqSum {I I₁ : Finset MixedAlphabetIndex} (h : Disjoint I I₁) (I₀ : Finset MixedAlphabetIndex) :
    ∃ σ J, DepConditionCondition I I₁ σ J ∧ ∀ i, Disjoint (J i) I₀ := by
  obtain ⟨σ, J, hex, hJImpl, hAevalEqPow⟩ := ILeSqrtOfSqLeTheory.disjointGt I₁ (I ∪ I₀)
  exact ⟨σ, J, ⟨h, hex, fun i => (hJImpl i).mono_right (Finset.union_subset
    (Finset.subset_union_left.trans Finset.subset_union_right) Finset.subset_union_left), hAevalEqPow⟩,
    fun i => (hJImpl i).mono_right (Finset.subset_union_right.trans Finset.subset_union_right)⟩

private def subgroupInProof_79 (Z : MixedSampleSpace → Γ) (I : Finset MixedAlphabetIndex) : Subgroup mixedRenamingGroup where
  carrier := {g | moveVar g Z = Z ∧ ∃ I', ArithmeticProofFramework.Renaming (g : Equiv.Perm MixedSampleSpace) I' ∧ Disjoint I' I}
  mul_mem' := fun ⟨hg, I₁, hr₁, hd₁⟩ ⟨hh, I₂, hr₂, hd₂⟩ =>
    ⟨show moveVar _ (moveVar _ Z) = Z by rw [hh, hg], I₁ ∪ I₂,
      Renaming.mul (hr₁.mono Finset.subset_union_left) (hr₂.mono Finset.subset_union_right),
      Finset.disjoint_union_left.2 ⟨hd₁, hd₂⟩⟩
  one_mem' := ⟨rfl, ∅, Renaming.ackMembership ∅, Finset.disjoint_empty_left I⟩
  inv_mem' := fun {g} ⟨hg, I', hr, hd⟩ =>
    ⟨by simpa [hg] using ILeSqrtOfSqLeTheory.eIdentity g Z, I', by simpa using hr.fderivIdentity, hd⟩

private theorem mulActionFixedPoints (S : Set mixedRenamingGroup) : IsClosedConvexNonempty {y : X | ∀ g ∈ S, g • y = y} :=
  SmulBoxSpanDisjointUnionRightData.projIdentitySmul (isClosedIdentity_2 S).1 (isClosedIdentity_2 S).2

private theorem projMemC_2 (H : Subgroup mixedRenamingGroup) {C : Set X} (hC : IsClosedConvexNonempty C) {u : X}
    (hu : ∀ h ∈ H, h • u ∈ C) : proj {y : X | ∀ g ∈ H, g • y = y} u ∈ C := by
  set C₀ := ⋂ h : H, {x : X | (h : mixedRenamingGroup)⁻¹ • x ∈ C}
  have hmem : ∀ {x}, x ∈ C₀ ↔ ∀ h ∈ H, h⁻¹ • x ∈ C := by simp [C₀]
  have minimalPeriodInProof : u ∈ C₀ := hmem.2 fun h hh => hu _ (H.inv_mem hh)
  have hC₀ : IsClosedConvexNonempty C₀ := by
    refine IsClosedConvexNonempty.memIInter (fun h => ⟨hC.closed.preimage (continuous_const_smul _), fun x hx y
        hy t ht => ?_,
      ⟨(h : mixedRenamingGroup) • u, by simpa using hu 1 H.one_mem⟩⟩) ⟨u, minimalPeriodInProof⟩
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    convert hC.convex _ hx _ hy t ht using 1
    exact isometrySmulClosureEq _ x y ht
  set y := proj {y : X | ∀ g ∈ H, g • y = y} u
  have nonnegativeGt : ∀ g ∈ H, g • y = y := projMembership (mulActionFixedPoints H) u
  have hy' : ∀ g ∈ H, g • proj C₀ y = proj C₀ y := fun g hg => by
    refine pEqProj hC₀ (hmem.2 fun h hh => ?_) (le_of_eq ?_)
    · rw [smul_smul]
      simpa [mul_inv_rev] using hmem.1 (projMembership hC₀ y) (g⁻¹ * h) (H.mul_mem (H.inv_mem hg) hh)
    rw [← _root_.dist_smul g y (proj C₀ y), nonnegativeGt g hg]
  have hle : dist u (proj C₀ y) ≤ dist u y := by
    simpa [projEqX hC₀ minimalPeriodInProof] using (lipschitzWithProj hC₀).dist_le_mul u y
  have hy₀ : y ∈ C₀ := (show proj C₀ y = y from pEqProj (mulActionFixedPoints H) hy' hle) ▸
      projMembership hC₀ y
  simpa using hmem.1 hy₀ 1 H.one_mem

private theorem projIdentity_22 (Z : MixedSampleSpace → Γ) (H : Subgroup mixedRenamingGroup) {F : Set X}
    (hF : ∀ y, y ∈ F ↔ ∀ g ∈ H, g • y = y) (hH : ∀ g ∈ H, moveVar g Z = Z) {K : Finset MixedAlphabetIndex → Set X}
    (hK : ∀ A, IsClosedConvexNonempty (K A)) (hmono : Monotone K) (u : X) (hu : ∀ h ∈ H, ∃ A, h • u ∈ K A)
    (hk : ∀ k : mixedRenamingGroup, moveVar k Z = Z → ∀ A, ∀ z ∈ K A, ∀ y : X, (∀ g ∈ H, g • y = y) →
      dist (k • y) y ≤ 4 * dist y z) :
    proj F u = projFixedByStabilizer Z u := by
  obtain rfl : F = {y | ∀ g ∈ (H : Set mixedRenamingGroup), g • y = y} := Set.ext hF
  set F := {y : X | ∀ g ∈ (H : Set mixedRenamingGroup), g • y = y}
  obtain ⟨hclImpl, -⟩ := closureGtProj hK hmono u
  have hy : proj F u ∈ _ := projMemC_2 H hclImpl fun h hh => subset_closure
      (Set.mem_iUnion.2 (hu h hh))
  refine (projIdentity_4 (mulActionFixedPoints {g | moveVar g Z = Z}) (mulActionFixedPoints H)
      (fun _ hy g hg => hy g (hH g hg))
    fun k hRingHomIdentity_3 => dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_)).symm
  obtain ⟨z, hz, hyz⟩ := Metric.mem_closure_iff.1 hy (ε / 4) (by positivity)
  obtain ⟨A, hz⟩ := Set.mem_iUnion.1 hz
  linarith [hk k hRingHomIdentity_3 A z hz (proj F u) (projMembership (mulActionFixedPoints H) u)]

private theorem submoduleSize_23 (Z : MixedSampleSpace → Γ) {W : MixedSampleSpace → Δ} {I B : Finset MixedAlphabetIndex}
    (hW : DependsOn W (I : Set MixedAlphabetIndex)) (hIB : I ⊆ B) : IsDeterminedBy (pairVariables Z W) (pairVariables Z (submoduleSize B)) :=
  fun _ _ h => Prod.ext (Prod.ext_iff.1 h).1
    (hW fun n hn => congrFun (Prod.ext_iff.1 h).2 ⟨n, hIB hn⟩)

theorem projMatrixIdentity {I I₁ : Finset MixedAlphabetIndex} (hd : Disjoint I I₁) {Z : MixedSampleSpace → Γ} {Z₁ : MixedSampleSpace → Δ}
    (hZImpl : DependsOn Z (I : Set MixedAlphabetIndex)) (dependsOnInProof_15 : DependsOn Z₁ (I₁ : Set MixedAlphabetIndex)) {u : X}
             (hu : IsFixedByStabilizer (pairVariables Z Z₁) u) :
    projMatrix I u = projFixedByStabilizer Z u := by
  have hHdIdentity_3 := hd
  refine projIdentity_22 Z (subgroupInProof_79 Z I)
    (by exact fun y => ⟨fun h g ⟨_, I', hr, hd⟩ => h g I' hr hd.symm,
    fun h g I' hr hd => h g ⟨Renaming.zIdentity_2 hr hd.symm hZImpl, I', hr, hd.symm⟩⟩)
    (fun g hg => hg.1) (K := fun A => {z | IsFixedByStabilizer (pairVariables Z (submoduleSize (A \ I))) z})
        (fun A => mulActionFixedPoints {g | moveVar g (pairVariables Z (submoduleSize (A \ I))) = _})
    (fun A A' hA z hz => IsFixedByStabilizer.mono hz (submoduleSize_23 Z
      (ExportDependsOnTheory.dependsOnSubmoduleSize _) (Finset.sdiff_subset_sdiff hA le_rfl))) u
    (fun h ⟨hLieSubalgebraIdentity, I', hr, hd⟩ => ⟨I₁ ∪ I', ?_⟩) fun k hk A z hz y hy => ?_
  · have hfix := IsFixedByStabilizer.smul hu h
    rw [ILeSqrtOfSqLeTheory.locIdentity_12, hLieSubalgebraIdentity] at hfix
    show IsFixedByStabilizer _ _
    rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_union_left.2 ⟨hHdIdentity_3.symm, hd⟩)]
    exact IsFixedByStabilizer.mono hfix (submoduleSize_23 Z (ExportDependsOnTheory.dependsOnInProof_5
      (hr.mono Finset.subset_union_right) (dependsOnInProof_15.mono (by simp))) le_rfl)
  obtain ⟨J, hJImpl⟩ := k.2
  obtain ⟨π, A', hA', hex⟩ := existsDisjoint (A \ I) (I ∪ J)
  have hNormEqBy_3 := (EquivPermCondition.renaming hex).1
  have hMulIdentity_30 : Disjoint (A \ I ∪ A') I := Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint,
    hA'.mono_right (Finset.subset_union_left.trans Finset.subset_union_right)⟩
  have hIsIrreducibleOfMemIntersection_3 := Renaming.zIdentity_2 hNormEqBy_3 hMulIdentity_30 hZImpl
  have hDepPos_3 : DependsOn (moveVar π (submoduleSize (A \ I))) (A' : Set MixedAlphabetIndex) := by
    simpa using EquivPermCondition.dependsOnInProof_4 hex (J := ∅) (by simp)
      (by simpa using ExportDependsOnTheory.dependsOnSubmoduleSize (A \ I))
  have hLogLeZ_2 : k • π • z = π • z := by
    have hfz := IsFixedByStabilizer.smul hz π
    rw [ILeSqrtOfSqLeTheory.locIdentity_12, hIsIrreducibleOfMemIntersection_3] at hfz
    refine hfz k ?_
    rw [ILeSqrtOfSqLeTheory.locIdentity_12, hk, Renaming.zIdentity_2 hJImpl
      (hA'.mono_right (Finset.subset_union_right.trans Finset.subset_union_right)).symm hDepPos_3]
  calc dist (k • y) y ≤ dist (k • y) (k • π • z) + dist (k • π • z) y := dist_triangle _ _ _
    _ = 2 * dist (π • y) (π • z) := by
      rw [hy π ⟨hIsIrreducibleOfMemIntersection_3, _, hNormEqBy_3, hMulIdentity_30⟩, _root_.dist_smul, hLogLeZ_2, dist_comm (π • z)]; ring
    _ ≤ 4 * dist y z := by rw [_root_.dist_smul]; linarith [dist_nonneg (x := y) (y := z)]

theorem projMatrixEqPolynomialIff {I₁ : Finset MixedAlphabetIndex} {u : X} (hu : RenamingDisjointCondition I₁ u) : projMatrix ∅ u = polynomialIff u :=
  congrArg (proj · u) (Set.ext fun _ => ⟨fun h g => h g _ g.2.choose_spec
    (Finset.disjoint_empty_left _), fun h g _ _ _ => h g⟩)

theorem mvPolynomialNeAeval {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {E : MixedSampleSpace → Θ} (h : ConditionallyIndependent Z Z' E) (hE : IsDeterminedBy E Z) {u : X}
    (hu : IsFixedByStabilizer Z' u) : projFixedByStabilizer Z u = projFixedByStabilizer E u := by
  obtain ⟨I, hI⟩ := h.1
  obtain ⟨g, I₁, hHdIdentity_3, hValueEqZero_21, hfunImpl⟩ := ConditionallyIndependent.algebraicNumbersEqConj h hE hI
  have hT := ExportDependsOnTheory.dependsOnSubmoduleSize I₁
  have hSubmoduleMatrixIdentity_10 : IsFixedByStabilizer (pairVariables E (submoduleSize I₁)) (g • u) := IsFixedByStabilizer.mono (IsFixedByStabilizer.smul hu g) hfunImpl
  refine MulAction.injective g ?_
  show g • projFixedByStabilizer Z u = g • projFixedByStabilizer E u
  rw [locIdentity_3, locIdentity_3, hValueEqZero_21, ILeSqrtOfSqLeTheory.locEqZ hE hValueEqZero_21,
    ← projMatrixIdentity hHdIdentity_3 hI hT (IsFixedByStabilizer.mono hSubmoduleMatrixIdentity_10 fun ω ω' h => Prod.ext (hE ω ω' (Prod.ext_iff.1 h).1)
      (Prod.ext_iff.1 h).2), projMatrixIdentity hHdIdentity_3 (ExportDependsOnTheory.dependsOnInProof_3 hI hE) hT hSubmoduleMatrixIdentity_10]

theorem polynomialIffIdentity_4 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') {u : X}
    (hu : IsFixedByStabilizer Z' u) : projFixedByStabilizer Z u = polynomialIff u := by
  rw [mvPolynomialNeAeval (ILeSqrtOfSqLeTheory.usedGt h) (fun _ _ _ => rfl) hu]
  exact congrArg (proj · u) (Set.ext fun _ => ⟨fun h g => h g rfl, fun h g _ => h g⟩)

private theorem isClosedDistSmul (I : Finset MixedAlphabetIndex) : IsClosedConvexNonempty {y : X | RenamingDisjointCondition I y} :=
  SmulBoxSpanDisjointUnionRightData.projIdentitySmul (isClosedInProof I).1 (isClosedInProof I).2

theorem projLoc {I I₀ : Finset MixedAlphabetIndex} (hd : Disjoint I I₀) {Z : MixedSampleSpace → Γ}
    (hZImpl : DependsOn Z (I : Set MixedAlphabetIndex)) {u : X}
    (hu : RenamingDisjointCondition I u) :
    proj {y : X | ∀ (g : mixedRenamingGroup) (I' : Finset MixedAlphabetIndex), moveVar g Z = Z → Renaming g.1 I' → Disjoint I' I₀ →
        g • y = y} u =
      projFixedByStabilizer Z u := by
  have hQ : ILeSqrtOfSqLeTheory.IRenamingCondition (fun g _ => moveVar g Z = Z) I := fun σ g S _ _ hσ hS _ hg => by
    have h1 := Renaming.zIdentity_2 hσ hS.symm hZImpl
    have h2 : moveVar σ⁻¹ Z = Z := by simpa [h1] using ILeSqrtOfSqLeTheory.eIdentity σ Z
    show moveVar σ⁻¹ (moveVar g (moveVar σ Z)) = Z
    rw [h1, hg, h2]
  refine (ILeSqrtOfSqLeTheory.projIdentity_10 valueEqZero_4 hQ hu hd.symm).trans
    (congrArg (proj · u) (Set.ext fun y => ⟨fun h g hg => ?_, fun h g _ hg _ _ => h g hg⟩))
  obtain ⟨J, hJImpl⟩ := g.2
  exact h g J hg hJImpl (Finset.disjoint_empty_right J)

theorem projIdentityRenamingZIdentity {I : Finset MixedAlphabetIndex} {Z : MixedSampleSpace → Γ} (hZImpl : DependsOn Z (I : Set MixedAlphabetIndex)) (u : X) :
    RenamingDisjointCondition I (projFixedByStabilizer Z u) := fun g _ hr hd =>
  projMembership (mulActionFixedPoints {g | moveVar g Z = Z}) u g (Renaming.zIdentity_2 hr hd.symm hZImpl)

private theorem addIdentity_487 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (u : ℕ → X) (n : ℕ) :
    spanToList u (n + 1) = IsCompleteCAT0.distLimUnder u n := by
  have h : ∀ n, ResidueGeometry.succBoxMem u n = RadialMetricAction.succBoxMem u n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => show RadialMetricAction.box _ _ = RadialMetricAction.box _ _; rw [ih]
  rw [RadialMetricAction.addIdentity_52, spanToList, h]
  push_cast
  rfl

private theorem projMatrixIdentity_5 {σ : mixedRenamingGroup} {I B : Finset MixedAlphabetIndex} (hσ : Renaming (↑σ) B) (hB : Disjoint I B)
    (u : X) : projMatrix I (σ • u) = projMatrix I u := by
  have hL := isClosedDistSmul (X := X) I
  have hK : (σ • ·) '' {y : X | RenamingDisjointCondition I y} = {y | RenamingDisjointCondition I y} := Set.ext fun y =>
    ⟨fun ⟨z, hz, e⟩ => by subst e; show σ • z ∈ _; rw [hz σ B hσ hB]; exact hz,
      fun hy => ⟨y, hy, hy σ B hσ hB⟩⟩
  rw [projMatrix, ← hK, ← projIdentity_15 σ hL]
  exact IsCompleteCAT0.projMembership hL u σ B hσ hB

private theorem projEqProjMatrix {I A F : Finset MixedAlphabetIndex} (hF : Disjoint F (I ∪ A)) {v : X}
    (hvImpl : RenamingDisjointCondition (I ∪ F) v) : IsCompleteCAT0.proj {y : X | RenamingDisjointCondition (I ∪ A) y} v = projMatrix I v := by
  have e : ∀ J, {y : X | RenamingDisjointCondition (I ∪ J) y} = ILeSqrtOfSqLeTheory.renamingDisjoint X (fun _ I' => Disjoint I I') J :=
    fun J => Set.ext fun y => ⟨fun h g I' hI hr hJImpl => h g I' hr
        (Finset.disjoint_union_left.2 ⟨hI, hJImpl.symm⟩),
      fun h g I' hr hd => h g I' (Finset.disjoint_union_left.1 hd).1 hr
          (Finset.disjoint_union_left.1 hd).2.symm⟩
  have hJImpl : Disjoint (A \ I) (I ∪ F) := Finset.disjoint_union_right.2 ⟨Finset.sdiff_disjoint,
    (Finset.disjoint_union_right.1 hF).2.symm.mono_left Finset.sdiff_subset⟩
  rw [projMatrix, ← Finset.union_sdiff_self_eq_union, e, ILeSqrtOfSqLeTheory.projIdentity_10 valueEqZero_4
    (fun _ _ _ _ _ _ _ hB h => hB I Finset.subset_union_left h) hvImpl hJImpl, ← e, Finset.union_empty]

private theorem projMatrixGt {I I₁ : Finset MixedAlphabetIndex} {σ : ℕ → mixedRenamingGroup} {J : ℕ → Finset MixedAlphabetIndex}
    (hC : DepConditionCondition I I₁ σ J) {u : X} (hu : RenamingDisjointCondition (I ∪ I₁) u) :
    ILeSqrtOfSqLeTheory.OrderDualCondition (fun i => σ i • u) (projMatrix I u) := by
  have hdisj : ∀ i, Disjoint I (I₁ ∪ J i) := fun i => Finset.disjoint_union_right.2
    ⟨hC.disjointInProof_8, (Finset.disjoint_union_right.1 (hC.indepFunGt i)).1.symm⟩
  have hlive : ∀ i, RenamingDisjointCondition (I ∪ J i) (σ i • u) := fun i => hu.elimNeZero (hC.elimNeZero i) (hdisj i)
  intro M i
  refine ⟨{y | RenamingDisjointCondition (I ∪ ((Finset.range (M + 1)).erase i).biUnion J) y}, isClosedDistSmul _,
    fun a y hy => (isClosedInProof _).1.smul a y hy, fun j hj hji => ?_, ?_⟩
  · exact (hlive j).mono (Finset.union_subset_union_right (Finset.subset_biUnion_of_mem J
      (Finset.mem_erase.2 ⟨hji, Finset.mem_range.2 (by omega)⟩)))
  · rw [projEqProjMatrix ?_ (hlive i),
      projMatrixIdentity_5 (EquivPermCondition.renaming (hC.elimNeZero i)).1 (hdisj i)]
    exact Finset.disjoint_union_right.2 ⟨(Finset.disjoint_union_right.1 (hC.indepFunGt i)).1,
      (Finset.disjoint_biUnion_right _ _ _).2 fun j hj => hC.disjointSpan (Finset.ne_of_mem_erase hj).symm⟩

private theorem valuationIdentity_3 (g : mixedRenamingGroup) (u : X) : radius (g • u) = radius u := by
  rw [RadialMetricAction.radius, RadialMetricAction.radius, ← _root_.dist_smul g u 0, valueEqZero_4]

private theorem distLePow_39 {x : ℕ → X} {p u : X} (hA : ILeSqrtOfSqLeTheory.OrderDualCondition x p)
    (hr : ∀ i, radius (x i) ≤ radius u) {N : ℕ} (hN : 0 < N) : dist (spanToList x N) p ^ 2 ≤ radius u ^ 2 / N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [addIdentity_487]
  push_cast
  exact ILeSqrtOfSqLeTheory.OrderDualCondition.eNNRealLeBall hA hr n

theorem distLePow_17 {I I₁ σ J} (h : DepConditionCondition I I₁ σ J) {u : X} (hu : RenamingDisjointCondition (I ∪ I₁) u) {N : ℕ}
    (hN : 0 < N) :
    dist (spanToList (fun i => σ i • u) N) (projMatrix I u) ^ 2 ≤ radius u ^ 2 / N :=
  distLePow_39 (projMatrixGt h hu) (fun i => (valuationIdentity_3 _ u).le) hN

structure SubmoduleKeepLocDisjointUnionRight (Z : MixedSampleSpace → Γ) (arithmeticRoth : ℕ → MixedSampleSpace → Δ) (g : ℕ → mixedRenamingGroup) : Prop where
  keep : ∀ i, moveVar (g i) Z = Z
  move : ∀ i, moveVar (g i) (arithmeticRoth 0) = arithmeticRoth i
  ind : ∀ i, Indep (arithmeticRoth i) (pairVariables Z fun ω (l : Fin i) => arithmeticRoth l ω)

theorem distLeTendsto {Z : MixedSampleSpace → Γ} {arithmeticRoth : ℕ → MixedSampleSpace → Δ} {g} (h : SubmoduleKeepLocDisjointUnionRight Z arithmeticRoth g) {u : X}
    (hu : IsFixedByStabilizer (pairVariables Z (arithmeticRoth 0)) u) :
    (∀ N : ℕ, 0 < N → dist (spanToList (fun i => g i • u) N) (projFixedByStabilizer Z u) ^ 2 ≤ radius u ^ 2 / N) ∧
    Tendsto (grpOver fun i => g i • u) atTop (𝓝 (projFixedByStabilizer Z u)) := by
  have hx : ∀ j, IsFixedByStabilizer (pairVariables Z (arithmeticRoth j)) (g j • u) := fun j => by
    have := IsFixedByStabilizer.smul hu (g j)
    rwa [ILeSqrtOfSqLeTheory.locIdentity_12, h.keep j, h.move j] at this
  have hZImpl := submoduleMatrixIsClosed (X := X) Z
  have hp : ∀ i, g i • projFixedByStabilizer Z u = projFixedByStabilizer Z u := fun i =>
    projMembership (SmulBoxSpanDisjointUnionRightData.projIdentitySmul hZImpl.1 hZImpl.2) u (g i) (h.keep i)
  have hA : ILeSqrtOfSqLeTheory.OrderDualCondition (fun i => g i • u) (projFixedByStabilizer Z u) := fun N i => by
    have hV := submoduleMatrixIsClosed (X := X) (ILeSqrtOfSqLeTheory.elimInr_4 Z arithmeticRoth i (N + 1))
    refine ⟨_, SmulBoxSpanDisjointUnionRightData.projIdentitySmul hV.1 hV.2, hV.1.smul, fun j hj hji =>
      IsFixedByStabilizer.mono (hx j) (ILeSqrtOfSqLeTheory.elimInr_34 (by omega) hji), ?_⟩
    have hF : IsDeterminedBy Z (ILeSqrtOfSqLeTheory.elimInr_4 Z arithmeticRoth i (N + 1)) := fun _ _ e => (Prod.ext_iff.1 e).1
    have := mvPolynomialNeAeval (ILeSqrtOfSqLeTheory.locMono
        (ILeSqrtOfSqLeTheory.indepElimInr h.ind i (N + 1)) hF) hF (hx i)
    refine this.trans ?_
    have := locIdentity_3 (g i) Z u
    rw [h.keep i, hp i] at this
    exact this.symm
  have hr : ∀ i, radius (g i • u) ≤ radius u := fun i => (valuationIdentity_3 _ u).le
  have : Nonempty X := ⟨0⟩
  exact ⟨fun N hN => distLePow_39 hA hr hN, ILeSqrtOfSqLeTheory.OrderDualCondition.tendstoGtRange hA hr⟩

theorem distLePow_16 (S : Subgroup mixedRenamingGroup) [Fintype S] (u : X) {N : ℕ} (hN : 0 < N) :
    (∑ g : Fin N → S, dist (spanToList (fun i => if h : i < N then (g ⟨i, h⟩).1 • u else u) N)
      (proj {y : X | ∀ s ∈ S, s • y = y} u) ^ 2) / (Fintype.card S : ℝ) ^ N ≤ radius u ^ 2 / N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have : IsIsometricSMul S X := ⟨fun g => isometry_smul X (g : mixedRenamingGroup)⟩
  have hfix : {y : X | ∀ s ∈ S, s • y = y} = MulAction.fixedPoints S X := by
    ext y
    simp [MulAction.mem_fixedPoints, Subgroup.smul_def]
  have hK := isClosedIdentity_2 (X := X) (S : Set mixedRenamingGroup)
  have hn := DependsOnIndATheory.powEqProj hK.1 hK.2 u
  simp only [addIdentity_487, hfix]
  refine (IsCompleteCAT0.distBound_76 (G := S) u n).trans ?_
  rw [← hfix]
  push_cast
  exact div_le_div_of_nonneg_right (by rw [hn]; exact le_add_of_nonneg_left (sq_nonneg _))
    (by positivity)

theorem existsDistProj {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε)
    (I₀ : Finset MixedAlphabetIndex) :
    ∃ I ⊇ I₀, ∀ I' ⊇ I, dist (proj {y : X | ∀ g : mixedRenamingGroup, moveVar g Z = Z → Renaming g.1 I' → g • y = y} u)
        (projFixedByStabilizer Z u) ≤ ε := by
  set K : Finset MixedAlphabetIndex → Set X := fun I => {y | ∀ g : mixedRenamingGroup, moveVar g Z = Z → Renaming g.1 I → g • y = y}
  have hK I : SmulBoxSpanDisjointUnionRightData (K I) ∧ IsClosed (K I) := by
    simpa [K, and_imp] using isClosedIdentity_2 (X := X) {g | moveVar g Z = Z ∧ Renaming g.1 I}
  have hI : ⋂ I, K I = {y | IsFixedByStabilizer Z y} := by
    ext y
    simp only [K, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h g hg => let ⟨I, hI⟩ := g.2; h I g hg hI, fun h _ g hg _ => h g hg⟩
  have ht := tendstoGtProj (fun I => SmulBoxSpanDisjointUnionRightData.projIdentitySmul (hK I).1 (hK I).2)
    (fun _ _ h _ hy g hg hI => hy g hg (hI.mono h)) ⟨0, Set.mem_iInter.2 fun I => (hK I).1.zero⟩ u
  rw [hI] at ht
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht ε hε
  exact ⟨N ∪ I₀, Finset.subset_union_right, fun I' hI' => (hN I' (Finset.union_subset_left hI')).le⟩

end G

end ArithmeticProofFramework.ResidueGeometry
