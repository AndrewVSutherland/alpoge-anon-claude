module

public import P.GaloisReductionEstimates.RationalPointHeights.ToExtLen
public import P.GaloisReductionEstimates.CoordinateRenamings.Matrix
public import P.RationalPointApproximation.PlaceApproximation.IsRatExt
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.AsymptoticDist
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LamDenseIsDenseLamData.PeelDisjointOfSubsetRightTheory
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

def isPrincipalInProof (h : Ext L) (K : Finset MixedAlphabetIndex) : Set h.W.M.F := {x | IsPolarToInvariants x ∧ RenamingDisjointCondition K x}

def algebraMapInProof (h : Ext L) (K : Finset MixedAlphabetIndex) : Set h.W.M.F := {x | RenamingDisjointCondition K x}

theorem isClosedSmul_2 (K : Finset MixedAlphabetIndex) : SmulBoxSpanDisjointUnionRightData (isPrincipalInProof h K) where
  zero := ⟨fun p _ => (RadialMetricAction.matrixEqZero_2 p).le, (isClosedInProof K).1.zero⟩
  smul c x hx := ⟨hx.1.smul c, (isClosedInProof K).1.smul c x hx.2⟩
  box x hx y hy := ⟨(Ext.isClosedMatrixCondition h).2.1 x y hx.1 hy.1, (isClosedInProof K).1.box x hx.2 y hy.2⟩

theorem algebraMapInProof_138 (K : Finset MixedAlphabetIndex) : SmulBoxSpanDisjointUnionRightData (algebraMapInProof h K) := (isClosedInProof K).1

theorem xMembership_53 {K K' : Finset MixedAlphabetIndex} (hK : K ⊆ K') {x : h.W.M.F} (hx : x ∈ isPrincipalInProof h K) : x ∈ isPrincipalInProof h K' :=
  ⟨hx.1, hx.2.mono hK⟩

theorem matrixEqZero_41 {K K' : Finset MixedAlphabetIndex} (hd : Disjoint K K') : ∀ x ∈ isPrincipalInProof h K, ∀ y ∈ algebraMapInProof h K', conePairing x y = 0 := by
  haveI := h.isDense
  intro x hx y hy
  exact matrixEqZero_6 hd hx.1 hx.2 hy

theorem inlMemInr {K K' : Finset MixedAlphabetIndex} (hd : Disjoint K K') {x x' y y' : h.W.M.F} (hx : x ∈ isPrincipalInProof h K)
    (hx' : x' ∈ isPrincipalInProof h K) (hy : y ∈ algebraMapInProof h K') (hy' : y' ∈ algebraMapInProof h K') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
      conePairing (x ⊞₂ y) (x' ⊞₂ y') = conePairing x x' + conePairing y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  distIdentity_39 (isClosedSmul_2 K) (algebraMapInProof_138 K') (matrixEqZero_41 hd) hx hx' hy hy'

theorem xIdentity_98 (x : h.W.M.F) : (0 : h.W.M.F) ⊞₂ x = x := by
  rw [boxMidIdentityEq, boxEqTop]

theorem distSmulHgEq (g : mixedRenamingGroup) (x : h.W.M.F) : radius (g • x) = radius x := by
  unfold radius
  conv_lhs => rw [← valueEqZero_4 (X := h.W.M.F) g]
  exact _root_.dist_smul g x 0

structure DependsOnMeasureCondition (h : Ext L) (I' : Finset MixedAlphabetIndex) (y : h.W.M.F) where
  σ : ℕ → mixedRenamingGroup
  J : ℕ → Finset MixedAlphabetIndex
  overLine : ∀ j, RenamingDisjointCondition (J j) (σ j • y)
  off : ∀ j, Disjoint (J j) I'
  disjointSpan : Pairwise fun j j' => Disjoint (J j) (J j')
  supportEqAlgebraMap : ∀ j, ∃ K : Finset MixedAlphabetIndex, Renaming (σ j).1 K ∧ Disjoint I' K

theorem finsuppIdentity {I I' : Finset MixedAlphabetIndex} (hd : Disjoint I I') {y : h.W.M.F} (hy : RenamingDisjointCondition I y) :
    Nonempty (DependsOnMeasureCondition h I' y) := by
  obtain ⟨σ, J, hc, -⟩ := integralEqSum (I := I') (I₁ := I) hd.symm ∅
  have hJImpl : ∀ j, Disjoint (J j) I' := fun j =>
    Finset.disjoint_of_subset_right Finset.subset_union_left (hc.indepFunGt j)
  refine ⟨⟨σ, J, fun j => ?_, hJImpl, hc.disjointSpan, fun j => ⟨I ∪ J j, (EquivPermCondition.renaming (hc.elimNeZero j)).1, ?_⟩⟩⟩
  · have := RenamingDisjointCondition.elimNeZero (I := ∅) (by rwa [Finset.empty_union]) (hc.elimNeZero j) (Finset.disjoint_empty_left _)
    rwa [Finset.empty_union] at this
  · exact Finset.disjoint_union_right.2 ⟨hc.disjointInProof_8, (hJImpl j).symm⟩

namespace DependsOnMeasureCondition
variable {I' : Finset MixedAlphabetIndex} {y : h.W.M.F} (F : DependsOnMeasureCondition h I' y)

theorem aevalEqU {X : Type} [MulAction mixedRenamingGroup X] {x : X} (hx : RenamingDisjointCondition I' x) (j : ℕ) : F.σ j • x = x := by
  obtain ⟨K, hK, hd⟩ := F.supportEqAlgebraMap j
  exact hx (F.σ j) K hK hd

def c (j : ℕ) : h.W.M.F := F.σ j • y

def K (n : ℕ) : Finset MixedAlphabetIndex := (Finset.range n).biUnion F.J

def P (n : ℕ) : h.W.M.F := ResidueGeometry.succBoxMem F.c n

def s (z : h.W.M.F) (n : ℕ) : h.W.M.F := F.P n ⊞₂ (n : ℝ≥0) • z

def a (z : h.W.M.F) (n : ℕ) : h.W.M.F := F.c n ⊞₂ z

theorem valueEqZero_37 : F.P 0 = 0 := rfl

theorem addIdentity_623 (n : ℕ) : F.P (n + 1) = F.P n ⊞₂ F.c n := rfl

theorem addEqUnion_2 (n : ℕ) : F.K (n + 1) = F.J n ∪ F.K n := by
  unfold K
  rw [Finset.range_add_one, Finset.biUnion_insert]

theorem addInclusion_4 (n : ℕ) : F.K n ⊆ F.K (n + 1) := by
  rw [addEqUnion_2]; exact Finset.subset_union_right

theorem addInclusion_5 (n : ℕ) : F.J n ⊆ F.K (n + 1) := by
  rw [addEqUnion_2]; exact Finset.subset_union_left

theorem disjointInProof_18 (n : ℕ) : Disjoint (F.K n) I' :=
  (Finset.disjoint_biUnion_left _ _ _).2 fun j _ => F.off j

theorem disjointInProof_12 (n : ℕ) : Disjoint (F.K n) (F.J n) :=
  (Finset.disjoint_biUnion_left _ _ _).2 fun j hj => F.disjointSpan (Finset.mem_range.1 hj).ne

theorem disjointBiUnionLeftEq (n : ℕ) : radius (F.c n) = radius y := distSmulHgEq _ _

theorem algebraMapMembership_39 (n : ℕ) : F.c n ∈ algebraMapInProof h (F.J n) := F.overLine n

variable (minpolyInProof_4 : IsPolarToInvariants y)
include minpolyInProof_4

theorem supportedMembership (n : ℕ) : F.c n ∈ isPrincipalInProof h (F.J n) := ⟨minpolyInProof_4.g (F.σ n), F.overLine n⟩

theorem coneSpanRange (n : ℕ) : F.P n ∈ isPrincipalInProof h (F.K n) := by
  induction n with
  | zero => exact (isClosedSmul_2 _).zero
  | succ n ih =>
    rw [addIdentity_623]
    exact (isClosedSmul_2 _).box _ (xMembership_53 (F.addInclusion_4 n) ih) _ (xMembership_53 (F.addInclusion_5 n) (F.supportedMembership minpolyInProof_4 n))

theorem powIdentity_1160 (n : ℕ) : radius (F.P n) ^ 2 = n * radius y ^ 2 := by
  induction n with
  | zero => simp [valueEqZero_37, radius]
  | succ n ih =>
    have := (inlMemInr (F.disjointInProof_12 n) (F.coneSpanRange minpolyInProof_4 n) (F.coneSpanRange minpolyInProof_4 n) (F.algebraMapMembership_39 n) (F.algebraMapMembership_39 n)).2.1
    rw [← matrixEqPow, addIdentity_623]
    change conePairing (F.P n ⊞₂ F.c n) (F.P n ⊞₂ F.c n) = _
    rw [this, matrixEqPow, matrixEqPow, ih, F.disjointBiUnionLeftEq]
    push_cast; ring

variable {z : h.W.M.F} (hz : RenamingDisjointCondition I' z)
include hz

theorem addIdentity_504 (n : ℕ) : F.s z (n + 1) = F.s z n ⊞₂ F.a z n := by
  have hd := F.disjointInProof_18 (n + 1)
  have e := (inlMemInr hd (xMembership_53 (F.addInclusion_4 n) (F.coneSpanRange minpolyInProof_4 n)) (xMembership_53 (F.addInclusion_5 n) (F.supportedMembership minpolyInProof_4 n))
    ((algebraMapInProof_138 I').smul (n : ℝ≥0) z hz) hz).2.2
  unfold s a
  rw [e, ← addIdentity_623]
  congr 1
  rw [show ((n + 1 : ℕ) : ℝ≥0) = (n : ℝ≥0) + 1 by push_cast; ring, ← addIdentity_5, one_smul]

theorem matrixEqPow_14 (n : ℕ) : conePairing (F.s z n) (F.a z n) = n * radius z ^ 2 := by
  have hd := F.disjointInProof_18 (n + 1)
  have e := (inlMemInr hd (xMembership_53 (F.addInclusion_4 n) (F.coneSpanRange minpolyInProof_4 n)) (xMembership_53 (F.addInclusion_5 n) (F.supportedMembership minpolyInProof_4 n))
    ((algebraMapInProof_138 I').smul (n : ℝ≥0) z hz) hz).2.1
  unfold s a
  rw [e, matrixEqZero_41 (F.disjointInProof_12 n) _ (F.coneSpanRange minpolyInProof_4 n) _ (F.algebraMapMembership_39 n), matrixIdentity_4, matrixEqPow]
  simp

theorem peel (n : ℕ) (t : ℝ≥0) : F.P (n + 1) ⊞₂ t • z = F.c n ⊞₂ (F.P n ⊞₂ t • z) := by
  have hd := F.disjointInProof_18 (n + 1)
  have e := (inlMemInr hd (xMembership_53 (F.addInclusion_5 n) (F.supportedMembership minpolyInProof_4 n)) (xMembership_53 (F.addInclusion_4 n) (F.coneSpanRange minpolyInProof_4 n))
    (algebraMapInProof_138 I').zero ((algebraMapInProof_138 I').smul t z hz)).2.2
  rw [boxEqTop, xIdentity_98] at e
  rw [e, boxMidIdentityEq (F.c n), addIdentity_623]

theorem isClosedBox_2 (n : ℕ) (t : ℝ≥0) : RenamingDisjointCondition (F.K n ∪ I') (F.P n ⊞₂ t • z) :=
  (isClosedInProof _).1.box _ ((F.coneSpanRange minpolyInProof_4 n).2.mono Finset.subset_union_left) _
    (((algebraMapInProof_138 I').smul t z hz).mono Finset.subset_union_right)

theorem distEqPow_10 (N : ℕ) : dist (F.s z N) ((N : ℝ≥0) • z) ^ 2 = N * radius y ^ 2 := by
  have e := (inlMemInr (F.disjointInProof_18 N) (F.coneSpanRange minpolyInProof_4 N) (isClosedSmul_2 _).zero
    ((algebraMapInProof_138 I').smul (N : ℝ≥0) z hz) ((algebraMapInProof_138 I').smul (N : ℝ≥0) z hz)).1
  rw [xIdentity_98, dist_self] at e
  unfold s
  rw [e, ← F.powIdentity_1160 minpolyInProof_4 N]
  simp [radius]

omit minpolyInProof_4 in
theorem closureIdentity (n : ℕ) : F.a z n = F.σ n • (y ⊞₂ z) := by
  rw [isometrySmulLipschitzWithEq, F.aevalEqU hz]; rfl

omit minpolyInProof_4 hz in
theorem unfoldEqInProof (z : h.W.M.F) : F.s z 1 = F.a z 0 := by
  unfold s a
  rw [show F.P 1 = F.P 0 ⊞₂ F.c 0 from rfl, valueEqZero_37, xIdentity_98]
  simp

omit minpolyInProof_4 hz in
theorem mulGe {z : h.W.M.F} {r o : ℝ} (natAddInProof_5 : subringPadicAlgCl h r o y) (toExtInProof_20 : subringPadicAlgCl h r o z) {n : ℕ} (hn : 1 ≤ n) :
    subringPadicAlgCl h (2 * r) (2 * o) (((n : ℝ≥0)⁻¹) • F.s z n) := by
  obtain ⟨y₀, hy₀, hdy⟩ := natAddInProof_5
  obtain ⟨z₀, hz₀, hDistStrictBound⟩ := toExtInProof_20
  set Q : ℕ → h.W.M.F := ResidueGeometry.succBoxMem fun j => F.σ j • y₀ with hQ
  have hQR : ∀ k : ℕ, StepCondition (Q k) (k * r) := by
    intro k
    induction k with
    | zero =>
      have := hy₀.smul 0
      rw [RadialMetricAction.valueEqZero_3] at this
      simpa [hQ, ResidueGeometry.succBoxMem] using this
    | succ k ih =>
      have hk : StepCondition (F.σ k • y₀) r := by
        rw [GaussianGeometry.arithmeticActionLeftMulMatrix]; exact IntegralNonposBasicTheory.stepCondition_9 h _ hy₀
      have := ih.box hk
      rw [show ((k + 1 : ℕ) : ℝ) * r = k * r + r by push_cast; ring]
      exact this
  have hNatDegreeLeN_2 : ∀ k : ℕ, dist (F.P k) (Q k) ≤ k * o := by
    intro k
    induction k with
    | zero => simp [valueEqZero_37, hQ, ResidueGeometry.succBoxMem]
    | succ k ih =>
      calc dist (F.P (k + 1)) (Q (k + 1)) ≤ dist (F.P k) (Q k) + dist (F.c k) (F.σ k • y₀) :=
            distBound _ _ _ _
        _ ≤ k * o + o := by
            have : dist (F.c k) (F.σ k • y₀) = dist y y₀ := _root_.dist_smul _ _ _
            linarith
        _ = ((k + 1 : ℕ) : ℝ) * o := by push_cast; ring
  have hn0Impl : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  refine ⟨((n : ℝ≥0)⁻¹) • (Q n ⊞₂ (n : ℝ≥0) • z₀), ?_, ?_⟩
  · have := ((hQR n).box (hz₀.smul (n : ℝ≥0))).smul ((n : ℝ≥0)⁻¹)
    convert this using 1
    push_cast
    field_simp
    ring
  · rw [RadialMetricAction.distIdentity]
    have h1 : dist (F.s z n) (Q n ⊞₂ (n : ℝ≥0) • z₀) ≤ n * o + n * o := by
      unfold s
      calc _ ≤ dist (F.P n) (Q n) + dist ((n : ℝ≥0) • z) ((n : ℝ≥0) • z₀) := distBound _ _ _ _
        _ ≤ n * o + n * o := by
            rw [RadialMetricAction.distIdentity]
            have := hNatDegreeLeN_2 n
            push_cast
            nlinarith [dist_nonneg (x := z) (y := z₀), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    calc (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * dist (F.s z n) (Q n ⊞₂ (n : ℝ≥0) • z₀)
        ≤ (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (n * o + n * o) := by gcongr
      _ = 2 * o := by push_cast; field_simp; ring

end DependsOnMeasureCondition

end ArtinLSeries.LamDenseIsDenseLamData.PeelDisjointOfSubsetRightTheory
