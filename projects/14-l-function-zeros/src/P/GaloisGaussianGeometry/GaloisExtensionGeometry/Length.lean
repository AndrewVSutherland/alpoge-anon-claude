module

public import P.GaloisReductionEstimates.RationalPointHeights.ToExtLen
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.ToNNRealCoeToNNReal
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.AppMem
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.Single
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.ExtDense
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.AtTopHQCondition
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.PolynomialIffLeMatrix
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.AddNonpos
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixEqMul

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.PlaceApproximation.ClosedImpl
open scoped NNReal NumberField

namespace FoldlNilBlockTheory

section Block

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓}

theorem closedNIdentityMem : (L2Point.o : B.T.toLatticeSystem.X) ∈ integralIdentity_15 B := by
  have hFinrankEqBy_5 : B.T.o.pow Unit ∈ B.T.L Unit := B.T.pow_mem Unit
  have hPrimrecSuccIdentity_3 : B.T.o ∈ B.T.C Unit := by
    have := B.T.L_le_C Unit hFinrankEqBy_5
    rwa [ClosedSubmoduleSystem.nIdentity] at this
  refine ⟨B.surjectiveIffValuation.integralIdentityEqZero, hFinrankEqBy_5, 0, ?_⟩
  show B.T.scale 0 B.T.o ≤ B.T.o.pow Unit ∧ B.T.o.pow Unit ≤ B.T.scale (-0) B.T.o
  rw [neg_zero, ClosedSubmoduleSystem.sIdentity hPrimrecSuccIdentity_3, ClosedSubmoduleSystem.nIdentity]
  exact ⟨le_rfl, le_rfl⟩

theorem atTopClosedMem {n : B.T.toLatticeSystem.X} (hn : n ∈ integralIdentity_15 B) {z : M.F} (hz : StepConditionCondition z) :
    mvPolynomialEqLam B n z ∈ integralIdentity_15 B := by
  obtain ⟨a, ha⟩ := hz
  exact ⟨by rw [integralIdentityIdentity_25 hn.2]; exact hn.1, divLeOneCastNonneg hn.2 ha⟩

theorem foldlMembership {logDetEqMax : List M.F} (hb : ∀ z ∈ logDetEqMax, StepConditionCondition z) {n : B.T.toLatticeSystem.X}
    (hn : n ∈ integralIdentity_15 B) : logDetEqMax.foldl (mvPolynomialEqLam B) n ∈ integralIdentity_15 B := by
  induction logDetEqMax generalizing n with
  | nil => exact hn
  | cons z logDetEqMax ih =>
    rw [List.foldl_cons]
    exact ih (fun w hw => hb w (List.mem_cons_of_mem z hw))
      (atTopClosedMem hn (hb z List.mem_cons_self))

theorem distBound_125 {logDetEqMax : List M.F} (hc : ∀ z ∈ logDetEqMax, CardFilterCondition z) (hb : ∀ z ∈ logDetEqMax, StepConditionCondition z)
    {n : B.T.toLatticeSystem.X} (hn : n ∈ integralIdentity_15 B) :
    dist (logDetEqMax.foldl (mvPolynomialEqLam B) n) L2Point.o ≤ dist n L2Point.o + (logDetEqMax.map radius).sum := by
  induction logDetEqMax generalizing n with
  | nil => simp
  | cons z logDetEqMax ih =>
    have h1 := ih (fun w hw => hc w (List.mem_cons_of_mem z hw))
      (fun w hw => hb w (List.mem_cons_of_mem z hw)) (atTopClosedMem hn (hb z List.mem_cons_self))
    have h2 := dist_triangle (mvPolynomialEqLam B n z) n L2Point.o
    have h3 := distIdentity_131 hn (hc z List.mem_cons_self)
    rw [List.foldl_cons, List.map_cons, List.sum_cons]
    linarith

theorem sumLeFoldl {logDetEqMax : List M.F} (hc : ∀ z ∈ logDetEqMax, CardFilterCondition z) (hb : ∀ z ∈ logDetEqMax, StepConditionCondition z)
    {y : M.F} (hy : CardFilterCondition y) (c : ℝ) (hip : ∀ z ∈ logDetEqMax, -(c * radius z) ≤ conePairing y z)
    {n : B.T.toLatticeSystem.X} (hn : n ∈ integralIdentity_15 B) :
    B.surjectiveIffValuation.b y n - c * (logDetEqMax.map radius).sum ≤ B.surjectiveIffValuation.b y (logDetEqMax.foldl (mvPolynomialEqLam B) n) := by
  induction logDetEqMax generalizing n with
  | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil, mul_zero, sub_zero]; exact le_rfl
  | cons z logDetEqMax ih =>
    have h1 := ih (fun w hw => hc w (List.mem_cons_of_mem z hw))
      (fun w hw => hb w (List.mem_cons_of_mem z hw)) (fun w hw => hip w (List.mem_cons_of_mem z hw))
      (atTopClosedMem hn (hb z List.mem_cons_self))
    have h2 := powBoundInProof_235 hn hy (hc z List.mem_cons_self)
    have h3 := hip z List.mem_cons_self
    have e : B.surjectiveIffValuation.b y (List.foldl (mvPolynomialEqLam B) n (z :: logDetEqMax)) =
        B.surjectiveIffValuation.b y (List.foldl (mvPolynomialEqLam B) (mvPolynomialEqLam B n z) logDetEqMax) := rfl
    rw [e, List.map_cons, List.sum_cons]
    linarith

theorem sumLeFoldl_2 {logDetEqMax : List M.F} (hc : ∀ z ∈ logDetEqMax, CardFilterCondition z) (hb : ∀ z ∈ logDetEqMax, StepConditionCondition z)
    {y : M.F} (hy : CardFilterCondition y) (c : ℝ) (hip : ∀ z ∈ logDetEqMax, -(c * radius z) ≤ conePairing y z) :
    -(c * (logDetEqMax.map radius).sum) ≤ B.surjectiveIffValuation.b y (logDetEqMax.foldl (mvPolynomialEqLam B) L2Point.o) :=
  calc -(c * (logDetEqMax.map radius).sum) = B.surjectiveIffValuation.b y L2Point.o - c * (logDetEqMax.map radius).sum := by
        rw [B.surjectiveIffValuation.valueEqZero_16]; ring
    _ ≤ _ := sumLeFoldl hc hb hy c hip closedNIdentityMem

end Block

section Host

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def inrIdentity (h : SubmoduleMaskElimMaskData L) : FiniteMassSubmoduleSystem.ClosedAppSubAppData (renamingGroup MixedAlphabetIndex) h.W.M := ⟨h.W.act, h.W.rank_act⟩

theorem inrIdentityEqZ {h : SubmoduleMaskElimMaskData L} (g : renamingGroup MixedAlphabetIndex) {z : h.W.M.F} (hz : ∃ I : Finset MixedAlphabetIndex, AtTopHQCondition I ∧ RenamingDisjointCondition I z) :
    (inrIdentity h).linearMapIff (supIdentity g) z = z := by
  obtain ⟨I, hI, hlive⟩ := hz
  obtain ⟨J, hJImpl⟩ := g.2
  have hAevalIdentity_4 : Renaming (supIdentity g).1 (J.image (MixedAlphabetIndex.supIdentity 0)) := renamingEquivPerm_4 hJImpl
  have hd : Disjoint I (J.image (MixedAlphabetIndex.supIdentity 0)) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn'
    exact hI _ hn m rfl
  exact hlive (supIdentity g) _ hAevalIdentity_4 hd

theorem foldlIdentity_4 {h : SubmoduleMaskElimMaskData L} {p : valuationSubringInProof L} (g : renamingGroup MixedAlphabetIndex) {logDetEqMax : List h.W.M.F}
    (hz : ∀ z ∈ logDetEqMax, (inrIdentity h).linearMapIff g z = z) {n : (h.detEqFromCols p).T.toLatticeSystem.X} (hn : (h.aevalEqValuationSubring p).shiftBoundSubtype g n = n) :
    (h.aevalEqValuationSubring p).shiftBoundSubtype g (logDetEqMax.foldl (mvPolynomialEqLam (h.detEqFromCols p)) n) = logDetEqMax.foldl (mvPolynomialEqLam (h.detEqFromCols p)) n := by
  induction logDetEqMax generalizing n with
  | nil => exact hn
  | cons z logDetEqMax ih =>
    rw [List.foldl_cons]
    refine ih (fun w hw => hz w (List.mem_cons_of_mem z hw)) ?_
    rw [hnAppEq (h.detEqFromCols p) (h.aevalEqValuationSubring p) (inrIdentity h) (h.actIdentity_2 p), hn, hz z List.mem_cons_self]

theorem inlIdentity_112 (h : Ext L) (y : h.W.M.F) : ((inlInProof_7 h).φ y).firstMoment = y.firstMoment := by
  show (coneInProof_23 (denseInProof_6 h) y).firstMoment = y.firstMoment
  simp only [coneInProof_23, L2Filtration.firstMoment, FiniteMassSubmoduleSystem.coneIdentity_3]

theorem matrixEqZero_169 (h : Ext L) {x : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) {z : h.W.M.F}
    (hz : ∃ J : Finset MixedAlphabetIndex, AtTopHQCondition J ∧ RenamingDisjointCondition J z) : conePairing ((inlInProof_7 h).φ (h.W.F x)) z = 0 := by
  haveI := h.isDense
  obtain ⟨J, hJImpl, hzJ⟩ := hz
  obtain ⟨I, hI⟩ := hx
  have hlive : RenamingDisjointCondition I (h.W.F x) := moveIdentity_13 (W := h.W) hI
  obtain ⟨g, hg⟩ := coneIdentity_27 (denseInProof_6 h) I
  have heq : (inlInProof_7 h).φ (h.W.F x) = g • h.W.F x := hg _ hlive
  have hN : IsPolarToInvariants ((inlInProof_7 h).φ (h.W.F x)) := by
    intro q hq
    rw [heq, ← hq g, GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.arithmeticActionLeftMulMatrix, h.W.matrixIdentity_34]
    exact matrixCondition_6 (W := h.W) ⟨I, hI⟩ q hq
  have hd : Disjoint (I.image (MixedAlphabetIndex.supIdentity 0)) J := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    exact hJImpl _ hn' m rfl
  exact matrixEqZero_6 (W := h.W) hd hN (imageSupIdentity (denseInProof_6 h) hlive) hzJ

end Host

end FoldlNilBlockTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure MvPolynomialSmallAevalIsLeftData (h : SubmoduleMaskElimMaskData L) (p : valuationSubringInProof L) where
  logDetEqMax : List h.W.M.F
  comapSubmodule_5 : ∀ z ∈ logDetEqMax, CardFilterCondition z
  bdd : ∀ z ∈ logDetEqMax, StepConditionCondition z
  signIdentity : ∀ z ∈ logDetEqMax, ∃ I : Finset MixedAlphabetIndex, AtTopHQCondition I ∧ RenamingDisjointCondition I z

namespace MvPolynomialSmallAevalIsLeftData

variable {h : SubmoduleMaskElimMaskData L} {p : valuationSubringInProof L} (s : MvPolynomialSmallAevalIsLeftData h p)

def mvPolynomialEqAeval : (h.detEqFromCols p).T.toLatticeSystem.X := s.logDetEqMax.foldl (mvPolynomialEqLam (h.detEqFromCols p)) L2Point.o

def lengthInProof : ℝ := (s.logDetEqMax.map radius).sum

theorem expNonneg : 0 ≤ s.lengthInProof :=
  List.sum_nonneg fun _ hx => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
    exact dist_nonneg

theorem elimMemRange : s.mvPolynomialEqAeval ∈ integralIdentity_15 (h.detEqFromCols p) :=
  FoldlNilBlockTheory.foldlMembership s.bdd FoldlNilBlockTheory.closedNIdentityMem

theorem aevalEqU (g : renamingGroup MixedAlphabetIndex) : (h.aevalEqValuationSubring p).app (supIdentity g) s.mvPolynomialEqAeval.pt.1 = s.mvPolynomialEqAeval.pt.1 :=
  congrArg (fun n : (h.detEqFromCols p).T.toLatticeSystem.X => n.pt.1)
    (FoldlNilBlockTheory.foldlIdentity_4 (supIdentity g) (fun z hz => FoldlNilBlockTheory.inrIdentityEqZ g (s.signIdentity z hz)) ((h.aevalEqValuationSubring p).baseIdentityMulActionEq (supIdentity g)))

theorem distLeAdd_17 : dist s.mvPolynomialEqAeval L2Point.o ≤ s.lengthInProof := by
  have := FoldlNilBlockTheory.distBound_125 s.comapSubmodule_5 s.bdd (FoldlNilBlockTheory.closedNIdentityMem (B := h.detEqFromCols p))
  rw [dist_self, zero_add] at this
  exact this

theorem polynomialIffLeInl {y : h.W.M.F} (hy : y.firstMoment = 0) :
    -(radius (polynomialIff y) * s.lengthInProof) ≤ (h.surjectiveIffValuation p).b ((inlInProof_7 h.toExt).φ y) s.mvPolynomialEqAeval := by
  have hc : CardFilterCondition ((inlInProof_7 h.toExt).φ y) := (FoldlNilBlockTheory.inlIdentity_112 h.toExt y).trans hy
  exact FoldlNilBlockTheory.sumLeFoldl_2 s.comapSubmodule_5 s.bdd hc (radius (polynomialIff y)) fun z hz => by
    obtain ⟨J, hJImpl, hzJ⟩ := s.signIdentity z hz
    exact ExtContinuousDistTheory.polynomialIffLeMatrix_2 h.toExt hy (s.comapSubmodule_5 z hz) hJImpl hzJ

theorem inlNonpos {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration)
    (ihInProof_2 : L2Filtration.IsOpposite (h.W.F x) (h.W.F x')) (n : (h.surjectiveIffValuation p).T.toLatticeSystem.X) (hn : (h.surjectiveIffValuation p).integralIdentity n = 0) :
    (h.surjectiveIffValuation p).b ((inlInProof_7 h.toExt).φ (h.W.F x)) n + (h.surjectiveIffValuation p).b ((inlInProof_7 h.toExt).φ (h.W.F x')) n ≤ 0 := by
  haveI := h.isDense
  obtain ⟨I, hI⟩ := hx
  obtain ⟨I', hI'⟩ := hx'
  obtain ⟨g, hg⟩ := coneIdentity_27 (denseInProof_6 h.toExt) (I ∪ I')
  have e1 : (inlInProof_7 h.toExt).φ (h.W.F x) = h.W.actFiltration g (h.W.F x) :=
    hg _ ((moveIdentity_13 (W := h.W) hI).mono Finset.subset_union_left)
  have e2 : (inlInProof_7 h.toExt).φ (h.W.F x') = h.W.actFiltration g (h.W.F x') :=
    hg _ ((moveIdentity_13 (W := h.W) hI').mono Finset.subset_union_right)
  obtain ⟨n', rfl⟩ : ∃ n' : (h.detEqFromCols p).T.toLatticeSystem.X, n' = n := ⟨n, rfl⟩
  have hvol : (h.surjectiveIffValuation p).integralIdentity ((h.aevalEqValuationSubring p).shiftBoundSubtype g⁻¹ n') = 0 := by
    rw [← hn]
    exact (h.aevalEqValuationSubring p).integralIdentity g⁻¹ n'.pt.2
  have k := HxsCoeEqZeroTheory.addNonpos_2 h p ⟨I, hI⟩ ⟨I', hI'⟩ ihInProof_2 _ hvol
  have e : (h.aevalEqValuationSubring p).shiftBoundSubtype g ((h.aevalEqValuationSubring p).shiftBoundSubtype g⁻¹ n') = n' := by
    rw [← (h.aevalEqValuationSubring p).mulIdentity_475, mul_inv_cancel, (h.aevalEqValuationSubring p).nIdentity_21]
  have k1Impl := h.sumCongrEq p g (h.W.F x) ((h.aevalEqValuationSubring p).shiftBoundSubtype g⁻¹ n')
  have k2Impl := h.sumCongrEq p g (h.W.F x') ((h.aevalEqValuationSubring p).shiftBoundSubtype g⁻¹ n')
  rw [e] at k1Impl k2Impl
  rw [e1, e2, k1Impl, k2Impl]
  exact k

theorem inlNonneg {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration)
    (ihInProof_2 : L2Filtration.IsOpposite (h.W.F x) (h.W.F x')) :
    0 ≤ (h.surjectiveIffValuation p).b ((inlInProof_7 h.toExt).φ (h.W.F x)) s.mvPolynomialEqAeval +
      (h.surjectiveIffValuation p).b ((inlInProof_7 h.toExt).φ (h.W.F x')) s.mvPolynomialEqAeval := by
  have key : ∀ {u : PartitionPath MixedAlphabetIndex}, u.IsFinitelySupportedFiltration → 0 ≤ (h.surjectiveIffValuation p).b ((inlInProof_7 h.toExt).φ (h.W.F u)) s.mvPolynomialEqAeval := by
    intro u hu
    have hc : CardFilterCondition ((inlInProof_7 h.toExt).φ (h.W.F u)) :=
      (FoldlNilBlockTheory.inlIdentity_112 h.toExt _).trans (h.W.normIdentity hu).1
    have := FoldlNilBlockTheory.sumLeFoldl_2 (B := h.detEqFromCols p) s.comapSubmodule_5 s.bdd hc 0
      (fun z hz => by rw [FoldlNilBlockTheory.matrixEqZero_169 h.toExt hu (s.signIdentity z hz)]; simp)
    rw [zero_mul, neg_zero] at this
    exact this
  exact add_nonneg (key hx) (key hx')

end MvPolynomialSmallAevalIsLeftData

end ArtinLSeries.PlaceApproximation
