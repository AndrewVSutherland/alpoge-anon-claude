module
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.IsTranscendenceBasis
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.ClosedEq
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.SubIdentity2
import P.Framework.GaussianModels.StepRankIntegrals.RangeGtRel
import P.Framework.SubmoduleSystems.CAT0Geometry.Isometry
import P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule2
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace ArtinLSeries.PlaceApproximation.InfMemInfLeInfLeftTheory

open ArithmeticProofFramework ArtinLSeries.PlaceApproximation ArtinLSeries.PlaceApproximation.ClosedImpl

section LocSubmoduleCondition_2

variable {L : Type*} [Lattice L] [ShiftLattice L]

theorem monotoneGtShift_4 {a : L} (ha : ∀ s, 0 ≤ s → a ≤ ShiftLattice.shift s a) :
    Monotone fun r : ℝ => ShiftLattice.shift r a := by
  intro r r' hr
  show ShiftLattice.shift r a ≤ ShiftLattice.shift r' a
  have e : ShiftLattice.shift r' a = ShiftLattice.shift r (ShiftLattice.shift (r' - r) a) := by
    rw [← ShiftLattice.shift_add, show r + (r' - r) = r' by ring]
  rw [e]
  exact (ShiftLattice.shift r).monotone (ha _ (sub_nonneg.2 hr))

theorem integrableOnGtRel_10 {p b c : L} {E : ℝ} (hb : ∀ s, 0 ≤ s → b ≤ ShiftLattice.shift s b)
    (hcb : c ≤ ShiftLattice.shift E b)
    (hi : IntegrableOn (fun r => RealValuedLattice.rel (ShiftLattice.shift E p) (ShiftLattice.shift r c)) (Set.Ioi 0)) :
    IntegrableOn (fun r => RealValuedLattice.rel p (ShiftLattice.shift r b)) (Set.Ioi 0) := by
  refine MeasureTheory.Integrable.mono' hi ?_ (ae_of_all _ fun r => ?_)
  · have anti : Antitone fun r : ℝ => RealValuedLattice.rel p (ShiftLattice.shift r b) :=
      fun r r' hr => RealValuedLattice.relBound p (monotoneGtShift_4 hb hr)
    exact anti.measurable.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (RealValuedLattice.relNonneg _ _)]
    calc RealValuedLattice.rel p (ShiftLattice.shift r b)
        = RealValuedLattice.rel (ShiftLattice.shift E p) (ShiftLattice.shift E (ShiftLattice.shift r b)) :=
          (ShiftLattice.relIdentity_14 E _ _).symm
      _ ≤ RealValuedLattice.rel (ShiftLattice.shift E p) (ShiftLattice.shift r c) := by
          refine RealValuedLattice.relBound _ ?_
          rw [ShiftLattice.shiftIdentity_5]
          exact (ShiftLattice.shift r).monotone hcb

theorem integrableOnGtRel_11 {p b c : L} {E : ℝ} (hp : ∀ s, 0 ≤ s → p ≤ ShiftLattice.shift s p)
    (hbc : b ≤ ShiftLattice.shift E c)
    (hi : IntegrableOn (fun r => RealValuedLattice.rel c (ShiftLattice.shift r (ShiftLattice.shift (-E) p))) (Set.Ioi 0)) :
    IntegrableOn (fun r => RealValuedLattice.rel b (ShiftLattice.shift r p)) (Set.Ioi 0) := by
  refine MeasureTheory.Integrable.mono' hi ?_ (ae_of_all _ fun r => ?_)
  · have anti : Antitone fun r : ℝ => RealValuedLattice.rel b (ShiftLattice.shift r p) :=
      fun r r' hr => RealValuedLattice.relBound b (monotoneGtShift_4 hp hr)
    exact anti.measurable.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (RealValuedLattice.relNonneg _ _)]
    calc RealValuedLattice.rel b (ShiftLattice.shift r p) ≤ RealValuedLattice.rel (ShiftLattice.shift E c) (ShiftLattice.shift r p) :=
          RealValuedLattice.relBound_3 hbc _
      _ = RealValuedLattice.rel (ShiftLattice.shift (-E) (ShiftLattice.shift E c)) (ShiftLattice.shift (-E) (ShiftLattice.shift r p)) :=
          (ShiftLattice.relIdentity_14 (-E) _ _).symm
      _ = RealValuedLattice.rel c (ShiftLattice.shift r (ShiftLattice.shift (-E) p)) := by
          rw [ShiftLattice.shiftEqA_2, ShiftLattice.shiftIdentity_5]

end LocSubmoduleCondition_2

variable {T : ClosedSubmoduleSystem} {Λ : T.Sub Unit}

theorem hSSIdentityMem : T.o ∈ T.C Unit := by
  have h := T.L_le_C Unit (T.pow_mem Unit)
  rwa [ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity] at h

theorem shiftIdentity_30 (E : ℝ) (A : T.L Unit) : (T.shift E Unit A).1 = T.scale (-E) A.1 := by
  rw [T.scale_eq_shift_neg (-E) A, neg_neg]

theorem relInProof_17 (h : ElimInrCondition T Λ) (a b : T.L Unit) :
    RealValuedLattice.rel (L := ↥((T.isTranscendenceBasisInProof Λ h).L Unit)) a b = RealValuedLattice.rel a b := by
  have e1 := LatticeSystem.relEqENNReal_2 (N := (T.isTranscendenceBasisInProof Λ h).toLatticeSystem) (ι := Unit) a b
  have e2 := LatticeSystem.relEqENNReal_2 (N := T.toLatticeSystem) (ι := Unit) a b
  exact (ENNReal.ofReal_eq_ofReal_iff (RealValuedLattice.relNonneg _ _) (RealValuedLattice.relNonneg _ _)).mp (e1.symm.trans e2)

theorem shiftInProof_4 (h : ElimInrCondition T Λ) (r : ℝ) (b : T.L Unit) :
    ShiftLattice.shift (L := ↥(T.L Unit)) r b = ShiftLattice.shift (L := ↥((T.isTranscendenceBasisInProof Λ h).L Unit)) r b :=
  (@id (ShiftLattice.shift (L := ↥(T.L Unit)) r b = T.shift r Unit b) rfl).trans
    (@id (ShiftLattice.shift (L := ↥((T.isTranscendenceBasisInProof Λ h).L Unit)) r b = T.shift r Unit b) rfl).symm

theorem relInProof_13 (h : ElimInrCondition T Λ) (a b : T.L Unit) (r : ℝ) :
    RealValuedLattice.rel (L := ↥(T.L Unit)) a (ShiftLattice.shift (L := ↥(T.L Unit)) r b) =
      RealValuedLattice.rel (L := ↥((T.isTranscendenceBasisInProof Λ h).L Unit)) a (ShiftLattice.shift (L := ↥((T.isTranscendenceBasisInProof Λ h).L Unit)) r b) :=
  (congrArg (RealValuedLattice.rel (L := ↥(T.L Unit)) a) (shiftInProof_4 h r b)).trans
    (relInProof_17 h a (ShiftLattice.shift (L := ↥((T.isTranscendenceBasisInProof Λ h).L Unit)) r b)).symm

theorem shiftBound_5 (h : ElimInrCondition T Λ) {E : ℝ} (hb : T.BoundedDegreeImpl Λ E) :
    (⟨Λ.pow Unit, subUnivIdentityMem h Unit⟩ : T.L Unit) ≤ T.shift E Unit ⟨T.o.pow Unit, T.pow_mem Unit⟩ := by
  show Λ.pow Unit ≤ (T.shift E Unit ⟨T.o.pow Unit, T.pow_mem Unit⟩).1
  rw [shiftIdentity_30]
  show Λ.pow Unit ≤ T.scale (-E) (T.o.pow Unit)
  rw [ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity, ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity]
  exact hb.2

theorem shiftBound_7 (h : ElimInrCondition T Λ) {E : ℝ} (hb : T.BoundedDegreeImpl Λ E) :
    (⟨T.o.pow Unit, T.pow_mem Unit⟩ : T.L Unit) ≤ T.shift E Unit ⟨Λ.pow Unit, subUnivIdentityMem h Unit⟩ := by
  show T.o.pow Unit ≤ (T.shift E Unit ⟨Λ.pow Unit, subUnivIdentityMem h Unit⟩).1
  rw [shiftIdentity_30]
  show T.o.pow Unit ≤ T.scale (-E) (Λ.pow Unit)
  rw [ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity, ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity]
  have hPrimrecSuccIdentity_3 : T.o ∈ T.C Unit := hSSIdentityMem
  have hCardEqRpowLeRpowOfExponentLe : Λ ∈ T.C Unit := T.L_le_C Unit h.1
  have e : T.scale (-E) (T.scale E T.o) = T.o := by
    rw [← ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul _ _ hPrimrecSuccIdentity_3, neg_add_cancel, ArithmeticProofFramework.ClosedSubmoduleSystem.sIdentity hPrimrecSuccIdentity_3]
  calc T.o = T.scale (-E) (T.scale E T.o) := e.symm
    _ ≤ T.scale (-E) Λ := (ArithmeticProofFramework.ClosedSubmoduleSystem.monotoneInProof (-E) (T.scale_mem_C E _ hPrimrecSuccIdentity_3) hCardEqRpowLeRpowOfExponentLe).mpr hb.1

end ArtinLSeries.PlaceApproximation.InfMemInfLeInfLeftTheory

namespace ArtinLSeries.PlaceApproximation.ClosedImpl

open ArithmeticProofFramework ArtinLSeries.PlaceApproximation.InfMemInfLeInfLeftTheory

variable {T : ClosedSubmoduleSystem} {Λ : T.Sub Unit} {ι : Type} [Fintype ι]

def valuationLePow (h : ElimInrCondition T Λ) : ℝ := max 0 h.2.choose

theorem valueNonneg_186 (h : ElimInrCondition T Λ) : 0 ≤ valuationLePow h := le_max_left _ _

theorem boundedDegree_63 (h : ElimInrCondition T Λ) : T.BoundedDegreeImpl Λ (valuationLePow h) := by
  have hPrimrecSuccIdentity_3 : T.o ∈ T.C Unit := hSSIdentityMem
  obtain ⟨h1, h2⟩ := h.2.choose_spec
  exact And.intro ((ArithmeticProofFramework.ClosedSubmoduleSystem.subAddCancelSubNonnegLe (le_max_right 0 _) hPrimrecSuccIdentity_3).trans h1)
    (h2.trans (ArithmeticProofFramework.ClosedSubmoduleSystem.subAddCancelSubNonnegLe (neg_le_neg (le_max_right 0 _)) hPrimrecSuccIdentity_3))

theorem integrableOnGtRel_9 (h : ElimInrCondition T Λ) (x : (T.isTranscendenceBasisInProof Λ h).toLatticeSystem.X) :
    IntegrableOn (fun r => RealValuedLattice.rel (⟨x.pt.1, x.pt.2⟩ : T.L Unit)
      (ShiftLattice.shift r (ShiftLattice.base : T.L Unit))) (Set.Ioi 0) ∧
    IntegrableOn (fun r => RealValuedLattice.rel (ShiftLattice.base : T.L Unit)
      (ShiftLattice.shift r (⟨x.pt.1, x.pt.2⟩ : T.L Unit))) (Set.Ioi 0) := by
  have hb := boundedDegree_63 h
  constructor
  · refine integrableOnGtRel_10 (E := valuationLePow h) (c := (ShiftLattice.base : (T.isTranscendenceBasisInProof Λ h).L Unit))
      (fun s hs => ShiftLattice.base_le_shift s hs) (shiftBound_5 h hb) ?_
    exact (L2Point.integrableOnGtRel_4 (valuationLePow h) x).1.congr_fun (by intro r _; exact relInProof_17 h _ _) measurableSet_Ioi
  · refine integrableOnGtRel_11 (E := valuationLePow h) (c := (ShiftLattice.base : (T.isTranscendenceBasisInProof Λ h).L Unit))
      (fun s hs => x.chain s hs) (shiftBound_7 h hb) ?_
    exact (L2Point.integrableOnGtRel_4 (-valuationLePow h) x).2.congr_fun (by intro r _; exact relInProof_17 h _ _) measurableSet_Ioi

theorem integrableOnGtRel (h : ElimInrCondition T Λ) (x : T.toLatticeSystem.X) :
    IntegrableOn (fun r => RealValuedLattice.rel (⟨x.pt.1, x.pt.2⟩ : (T.isTranscendenceBasisInProof Λ h).L Unit)
      (ShiftLattice.shift r (ShiftLattice.base : (T.isTranscendenceBasisInProof Λ h).L Unit))) (Set.Ioi 0) ∧
    IntegrableOn (fun r => RealValuedLattice.rel (ShiftLattice.base : (T.isTranscendenceBasisInProof Λ h).L Unit)
      (ShiftLattice.shift r (⟨x.pt.1, x.pt.2⟩ : (T.isTranscendenceBasisInProof Λ h).L Unit))) (Set.Ioi 0) := by
  have hb := boundedDegree_63 h
  constructor
  · refine integrableOnGtRel_10 (E := valuationLePow h) (c := (ShiftLattice.base : T.L Unit))
      (fun s hs => ShiftLattice.base_le_shift s hs) (shiftBound_7 h hb) ?_
    exact (L2Point.integrableOnGtRel_4 (valuationLePow h) x).1.congr_fun (by intro r _; exact (relInProof_17 h _ _).symm)
      measurableSet_Ioi
  · refine integrableOnGtRel_11 (E := valuationLePow h) (c := (ShiftLattice.base : T.L Unit))
      (fun s hs => x.chain s hs) (shiftBound_5 h hb) ?_
    exact (L2Point.integrableOnGtRel_4 (-valuationLePow h) x).2.congr_fun (by intro r _; exact (relInProof_17 h _ _).symm)
      measurableSet_Ioi

def chainInProof_2 (h : ElimInrCondition T Λ) (x : (T.isTranscendenceBasisInProof Λ h).toLatticeSystem.X) : T.toLatticeSystem.X :=
  ⟨⟨x.pt.1, x.pt.2⟩, x.chain, (integrableOnGtRel_9 h x).1, (integrableOnGtRel_9 h x).2⟩

def chainInProof (h : ElimInrCondition T Λ) (x : T.toLatticeSystem.X) : (T.isTranscendenceBasisInProof Λ h).toLatticeSystem.X :=
  ⟨⟨x.pt.1, x.pt.2⟩, x.chain, (integrableOnGtRel h x).1, (integrableOnGtRel h x).2⟩

theorem isometryChain (h : ElimInrCondition T Λ) : Isometry (chainInProof_2 h) := by
  refine Isometry.of_dist_eq fun x y => ?_
  have key : ∀ (u v : (T.isTranscendenceBasisInProof Λ h).toLatticeSystem.X) (r : ℝ),
      L2Point.shiftedRelativeRank (chainInProof_2 h u) (chainInProof_2 h v) r = L2Point.shiftedRelativeRank u v r := fun u v r =>
    calc L2Point.shiftedRelativeRank (chainInProof_2 h u) (chainInProof_2 h v) r
        = RealValuedLattice.rel (L := ↥(T.L Unit)) (⟨u.pt.1, u.pt.2⟩ : T.L Unit)
            (ShiftLattice.shift (L := ↥(T.L Unit)) r (⟨v.pt.1, v.pt.2⟩ : T.L Unit)) := rfl
      _ = RealValuedLattice.rel (L := ↥((T.isTranscendenceBasisInProof Λ h).L Unit)) (⟨u.pt.1, u.pt.2⟩ : T.L Unit)
            (ShiftLattice.shift (L := ↥((T.isTranscendenceBasisInProof Λ h).L Unit)) r (⟨v.pt.1, v.pt.2⟩ : T.L Unit)) :=
          relInProof_13 h _ _ r
      _ = L2Point.shiftedRelativeRank u v r := rfl
  rw [L2Point.distEqIoi, L2Point.distEqIoi]
  simp only [key]

theorem chainIdentity (h : ElimInrCondition T Λ) (x : (T.isTranscendenceBasisInProof Λ h).toLatticeSystem.X) : (chainInProof_2 h x).pt.1 = x.pt.1 :=
  congrArg Subtype.val (@id ((chainInProof_2 h x).pt = (⟨x.pt.1, x.pt.2⟩ : T.L Unit)) rfl)

theorem chainIdentity_2 (h : ElimInrCondition T Λ) (x : T.toLatticeSystem.X) : (chainInProof h x).pt.1 = x.pt.1 :=
  congrArg Subtype.val (@id ((chainInProof h x).pt = (⟨x.pt.1, x.pt.2⟩ : (T.isTranscendenceBasisInProof Λ h).L Unit)) rfl)

theorem chainEqX_2 (h : ElimInrCondition T Λ) (x : (T.isTranscendenceBasisInProof Λ h).toLatticeSystem.X) : chainInProof h (chainInProof_2 h x) = x :=
  L2Point.ext (Subtype.ext ((chainIdentity_2 h (chainInProof_2 h x)).trans (chainIdentity h x)))

theorem chainEqX (h : ElimInrCondition T Λ) (x : T.toLatticeSystem.X) : chainInProof_2 h (chainInProof h x) = x :=
  L2Point.ext (Subtype.ext ((chainIdentity h (chainInProof h x)).trans (chainIdentity_2 h x)))

def algebraicIndependentEqZero (h : ElimInrCondition T Λ) : (T.isTranscendenceBasisInProof Λ h).toLatticeSystem.X ≃ᵢ T.toLatticeSystem.X where
  toFun := chainInProof_2 h
  invFun := chainInProof h
  left_inv := chainEqX_2 h
  right_inv := chainEqX h
  isometry_toFun := isometryChain h

@[simp] theorem subtypeEqInProof (h : ElimInrCondition T Λ) (x : (T.isTranscendenceBasisInProof Λ h).toLatticeSystem.X) : (algebraicIndependentEqZero h x).pt.1 = x.pt.1 :=
  congrArg Subtype.val (@id ((algebraicIndependentEqZero h x).pt = (⟨x.pt.1, x.pt.2⟩ : T.L Unit)) rfl)

@[simp] theorem subtypeEqInProof_3 (h : ElimInrCondition T Λ) (x : T.toLatticeSystem.X) : ((algebraicIndependentEqZero h).symm x).pt.1 = x.pt.1 :=
  congrArg Subtype.val (@id (((algebraicIndependentEqZero h).symm x).pt = (⟨x.pt.1, x.pt.2⟩ : (T.isTranscendenceBasisInProof Λ h).L Unit)) rfl)

theorem subtypeEqClosedEq (h : ElimInrCondition T Λ) : (algebraicIndependentEqZero h L2Point.o).pt.1 = Λ :=
  (subtypeEqInProof h L2Point.o).trans (ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity Λ)

def subInProof_104 (h : ElimInrCondition T Λ) (S : T.Sub ι) : T.Sub ι := Λ.pow ι ⊓ T.scale (-valuationLePow h) S

theorem closedSubmoduleSystemEq (h : ElimInrCondition T Λ) {S : T.Sub ι} (hS : T.IsPure S) {E : ℝ} (hE : valuationLePow h ≤ E) :
    Λ.pow ι ⊓ T.scale (-E) S = subInProof_104 h S := by
  have hSC : S ∈ T.C ι := hS.1
  have hPrimrecSuccIdentity_3 : T.o.pow ι ∈ T.C ι := T.L_le_C ι (T.pow_mem ι)
  have hle : Λ.pow ι ≤ T.scale (-valuationLePow h) (T.o.pow ι) := by
    rw [ArithmeticProofFramework.ClosedSubmoduleSystem.univIdentitySupIdentityEq _ hSSIdentityMem]
    exact ArithmeticProofFramework.SubmoduleSystem.Sub.spanBound_2 (boundedDegree_63 h).2
  have key : T.scale (-E) S ⊓ T.scale (-valuationLePow h) (T.o.pow ι) = T.scale (-valuationLePow h) S := by
    have e := congrArg (T.scale (-E)) (hS.2.2 (E - valuationLePow h) (sub_nonneg.2 hE))
    rw [ArithmeticProofFramework.ClosedSubmoduleSystem.infMemHSEq _ hSC (T.scale_mem_C _ _ hPrimrecSuccIdentity_3), ← ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul _ _ hPrimrecSuccIdentity_3, ← ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul _ _ hSC,
      show -E + (E - valuationLePow h) = -valuationLePow h by ring] at e
    exact e
  unfold subInProof_104
  calc Λ.pow ι ⊓ T.scale (-E) S = (Λ.pow ι ⊓ T.scale (-valuationLePow h) (T.o.pow ι)) ⊓ T.scale (-E) S := by
        rw [inf_eq_left.2 hle]
    _ = Λ.pow ι ⊓ (T.scale (-E) S ⊓ T.scale (-valuationLePow h) (T.o.pow ι)) := by
        rw [inf_assoc, inf_comm (T.scale (-valuationLePow h) (T.o.pow ι))]
    _ = Λ.pow ι ⊓ T.scale (-valuationLePow h) S := by rw [key]

theorem infLeInfLeftClosedLe (h : ElimInrCondition T Λ) {S S' : T.Sub ι} (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (hle : S ≤ S') :
    subInProof_104 h S ≤ subInProof_104 h S' := by
  exact inf_le_inf_left _ ((ArithmeticProofFramework.ClosedSubmoduleSystem.monotoneInProof _ hS hS').mpr hle)

theorem closedEqValueNonneg (h : ElimInrCondition T Λ) {S : T.Sub ι} (hS : T.IsPure S) :
    (T.isTranscendenceBasisInProof Λ h).IsPure (subInProof_104 (T := T) h S) ∧ (T.isTranscendenceBasisInProof Λ h).localRank (subInProof_104 (T := T) h S) = T.localRank S := by
  exact closedEq h (valueNonneg_186 h) (boundedDegree_63 h) hS

theorem valueNonnegBoundedDegree (h : ElimInrCondition T Λ) {S : T.Sub ι} (hS : T.IsPure S) {n : T.Sub Unit} (hn : n ∈ T.L Unit) :
    (T.isTranscendenceBasisInProof Λ h).limUnderAtTop_2 (subInProof_104 (T := T) h S) n = T.limUnderAtTop_2 S n - T.limUnderAtTop_2 S Λ := by
  exact subIdentity_135 h (valueNonneg_186 h) (boundedDegree_63 h) hS hn

theorem directSumSubmodulesIdentity_23 (h : ElimInrCondition T Λ) {κ : Type} [Fintype κ] {S : T.Sub ι} {S' : T.Sub κ} (hS : T.IsPure S)
    (hS' : T.IsPure S') : subInProof_104 h (S.directSum S') = (subInProof_104 h S).directSum (subInProof_104 h S') := by
  unfold subInProof_104
  rw [ArithmeticProofFramework.ClosedSubmoduleSystem.directSumSubmodulesIdentity_7 _ hS.1 hS'.1, ArithmeticProofFramework.SubmoduleSystem.Sub.directSumSubmodulesIdentity_2, ArithmeticProofFramework.SubmoduleSystem.Sub.directSumSubmodulesIdentity_3]

end ArtinLSeries.PlaceApproximation.ClosedImpl
