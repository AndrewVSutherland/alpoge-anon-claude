module
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.BoundedDegree
import P.Framework.GaussianModels.StepRankIntegrals.RangeGtRel
import P.Framework.SubmoduleSystems.MeasuredSystems.OverValuationCondition
import P.Framework.SubmoduleSystems.MeasuredSystems.RelIdentity
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework

variable (T : ClosedSubmoduleSystem)

def ElimInrCondition (Λ : T.Sub Unit) : Prop := Λ ∈ T.L Unit ∧ ∃ φ, T.BoundedDegreeImpl Λ φ

namespace ClosedImpl

variable {T} {Λ : T.Sub Unit} {ι : Type} [Fintype ι]

theorem closedNIdentityMem_2 : T.o ∈ T.C Unit := by
  have h := T.L_le_C Unit (T.pow_mem Unit)
  rwa [ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity] at h

theorem boundedDegreeNonneg (h : ElimInrCondition T Λ) : ∃ ψ, 0 ≤ ψ ∧ T.BoundedDegreeImpl Λ ψ := by
  obtain ⟨φ, h1, h2⟩ := h.2
  refine ⟨max φ 0, le_max_right _ _, ?_, ?_⟩
  · exact (ArithmeticProofFramework.ClosedSubmoduleSystem.subAddCancelSubNonnegLe (le_max_left φ 0) closedNIdentityMem_2).trans h1
  · exact h2.trans (ArithmeticProofFramework.ClosedSubmoduleSystem.subAddCancelSubNonnegLe (neg_le_neg (le_max_left φ 0)) closedNIdentityMem_2)

theorem addBound_589 (hΛ : Λ ∈ T.L Unit) {ψ : ℝ} (hb : T.BoundedDegreeImpl Λ ψ) (a : ℝ) :
    T.scale (a + ψ) (T.o.pow ι) ≤ T.scale a (Λ.pow ι) := by
  have hZeroNeTop : T.o.pow ι ∈ T.C ι := T.L_le_C ι (T.pow_mem ι)
  have hClosedIdentity_2 : Λ.pow ι ∈ T.C ι := T.L_le_C ι (LatticeSystem.comapLinearMap hΛ)
  rw [ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul a ψ hZeroNeTop]
  refine (ArithmeticProofFramework.ClosedSubmoduleSystem.monotoneInProof a (T.scale_mem_C ψ _ hZeroNeTop) hClosedIdentity_2).mpr ?_
  rw [ArithmeticProofFramework.ClosedSubmoduleSystem.univIdentitySupIdentityEq ψ closedNIdentityMem_2]
  exact ArithmeticProofFramework.SubmoduleSystem.Sub.spanBound_2 hb.1

theorem subBound_67 (hΛ : Λ ∈ T.L Unit) {ψ : ℝ} (hb : T.BoundedDegreeImpl Λ ψ) (a : ℝ) :
    T.scale a (Λ.pow ι) ≤ T.scale (a - ψ) (T.o.pow ι) := by
  have hZeroNeTop : T.o.pow ι ∈ T.C ι := T.L_le_C ι (T.pow_mem ι)
  have hClosedIdentity_2 : Λ.pow ι ∈ T.C ι := T.L_le_C ι (LatticeSystem.comapLinearMap hΛ)
  rw [sub_eq_add_neg, ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul a (-ψ) hZeroNeTop]
  refine (ArithmeticProofFramework.ClosedSubmoduleSystem.monotoneInProof a hClosedIdentity_2 (T.scale_mem_C (-ψ) _ hZeroNeTop)).mpr ?_
  rw [ArithmeticProofFramework.ClosedSubmoduleSystem.univIdentitySupIdentityEq (-ψ) closedNIdentityMem_2]
  exact ArithmeticProofFramework.SubmoduleSystem.Sub.spanBound_2 hb.2

theorem subUnivIdentityMem (h : ElimInrCondition T Λ) (ι : Type) [Fintype ι] : Λ.pow ι ∈ T.L ι :=
  LatticeSystem.comapLinearMap h.1

theorem relDistinct_31 (h : ElimInrCondition T Λ) {A : T.Sub ι} (hA : A ∈ T.L ι) :
    T.rel A (Λ.pow ι) ≠ ∞ ∧ T.rel (Λ.pow ι) A ≠ ∞ :=
  ⟨LatticeSystem.relDistinct ⟨A, hA⟩ ⟨_, subUnivIdentityMem h ι⟩, LatticeSystem.relDistinct ⟨_, subUnivIdentityMem h ι⟩ ⟨A, hA⟩⟩

theorem shiftIdentity_32 (s : ℝ) {A : T.Sub ι} (hA : A ∈ T.L ι) : (T.shift s ι ⟨A, hA⟩).1 = T.scale (-s) A := by
  rw [T.scale_eq_shift_neg (-s) ⟨A, hA⟩, neg_neg]

theorem shiftEqENNReal (h : ElimInrCondition T Λ) (s : ℝ) (ι : Type) [Fintype ι] (hs : 0 ≤ s) :
    Λ.pow ι ≤ (T.shift s ι ⟨_, subUnivIdentityMem h ι⟩).1 ∧
      T.rel (T.shift s ι ⟨_, subUnivIdentityMem h ι⟩).1 (Λ.pow ι) = ENNReal.ofReal (s * Fintype.card ι) := by
  have hP := subUnivIdentityMem h ι
  have hPCImpl : Λ.pow ι ∈ T.C ι := T.L_le_C ι hP
  have hle : Λ.pow ι ≤ (T.shift s ι ⟨_, hP⟩).1 := by
    rw [shiftIdentity_32 s hP]
    have e : T.scale s (T.scale (-s) (Λ.pow ι)) = Λ.pow ι := by
      rw [← ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul s (-s) hPCImpl, add_neg_cancel, ArithmeticProofFramework.ClosedSubmoduleSystem.sIdentity hPCImpl]
    calc Λ.pow ι = T.scale s (T.scale (-s) (Λ.pow ι)) := e.symm
      _ ≤ T.scale (-s) (Λ.pow ι) := T.scale_le s hs _ (T.scale_mem_C (-s) _ hPCImpl)
  refine ⟨hle, ?_⟩
  have h1 := LatticeSystem.integralIdentityEqRel (T.shift s ι ⟨_, hP⟩) ⟨_, hP⟩
  have h2 := LatticeSystem.integralIdentityIdentity_9 (N := T.toLatticeSystem) (ι := ι) s ⟨_, hP⟩
  have h3 : T.rel (Λ.pow ι) (T.shift s ι ⟨_, hP⟩).1 = 0 := T.rel_eq_zero_of_le hle
  have hNeInProof := LatticeSystem.relDistinct (T.shift s ι ⟨_, hP⟩) ⟨_, hP⟩
  have h4 : (T.rel (T.shift s ι ⟨_, hP⟩).1 (Λ.pow ι)).toReal = s * Fintype.card ι := by
    have h1Impl : T.toLatticeSystem.logIndex (T.shift s ι ⟨_, hP⟩).1 - T.toLatticeSystem.logIndex (Λ.pow ι) =
        (T.rel (T.shift s ι ⟨_, hP⟩).1 (Λ.pow ι)).toReal - (T.rel (Λ.pow ι) (T.shift s ι ⟨_, hP⟩).1).toReal :=
      h1
    rw [h2, h3, ENNReal.toReal_zero] at h1Impl
    linarith
  rw [← h4, ENNReal.ofReal_toReal hNeInProof]

theorem subIdentity_331 (h : ElimInrCondition T Λ) (t φ : ℝ) {S : T.Sub ι} (hS : S ∈ T.C ι) :
    T.scale t S ⊔ T.scale φ (Λ.pow ι) = T.scale t (S ⊔ T.scale (φ - t) (Λ.pow ι)) := by
  have hPCImpl : Λ.pow ι ∈ T.C ι := T.L_le_C ι (subUnivIdentityMem h ι)
  rw [ArithmeticProofFramework.ClosedSubmoduleSystem.supMemHSEq t hS (T.scale_mem_C _ _ hPCImpl), ← ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul t (φ - t) hPCImpl,
    show t + (φ - t) = φ by ring]

theorem closedSupAssocMem (h : ElimInrCondition T Λ) (φ : ℝ) {S : T.Sub ι} (hS : S ∈ T.C ι) :
    S ⊔ T.scale φ (Λ.pow ι) ∈ T.L ι := by
  obtain ⟨ψ, -, hb⟩ := boundedDegreeNonneg h
  have hW := T.sup_scale_mem_L (φ + ψ) S hS
  have hAevalIdentity_13 : T.scale φ (Λ.pow ι) ∈ T.L ι := ArithmeticProofFramework.ClosedSubmoduleSystem.hSTendstoMem φ (subUnivIdentityMem h ι)
  have heq : S ⊔ T.scale φ (Λ.pow ι) = (S ⊔ T.scale (φ + ψ) (T.o.pow ι)) ⊔ T.scale φ (Λ.pow ι) := by
    rw [sup_assoc, sup_eq_right.mpr (addBound_589 h.1 hb φ)]
  rw [heq]
  exact Sublattice.sup_mem hW hAevalIdentity_13

theorem relBound_84 (S S' : T.Sub ι) {A A' : T.Sub ι} (hA : A ≤ A') :
    T.rel (S ⊔ S' ⊔ A') (S' ⊔ A') ≤ T.rel (S ⊔ S' ⊔ A) (S' ⊔ A) := by
  have h := MeasuredSubmoduleSystem.relLeENNReal _ (S ⊔ S' ⊔ A) (S' ⊔ A) A'
  rwa [sup_assoc (S ⊔ S') A A', sup_assoc S' A A', sup_eq_right.mpr hA] at h

theorem relIdentity_103 (h : ElimInrCondition T Λ) {S : T.Sub ι} (hS : S ∈ T.C ι) {S' : T.Sub ι}
    (hS' : S' ∈ T.C ι) :
    T.rel S S' = ⨆ φ : ℕ, T.rel (S ⊔ S' ⊔ T.scale φ (Λ.pow ι)) (S' ⊔ T.scale φ (Λ.pow ι)) := by
  obtain ⟨ψ, -, hb⟩ := boundedDegreeNonneg h
  have hZeroNeTop : T.o.pow ι ∈ T.C ι := T.L_le_C ι (T.pow_mem ι)
  rw [T.rel_eq_iSup_rel_sup_scale S hS S' hS']
  refine le_antisymm (iSup_le fun m => ?_) (iSup_le fun n => ?_)
  · refine le_iSup_of_le (m + ⌈ψ⌉₊) (relBound_84 S S' ?_)
    refine (subBound_67 h.1 hb _).trans (ArithmeticProofFramework.ClosedSubmoduleSystem.subAddCancelSubNonnegLe ?_ hZeroNeTop)
    have := Nat.le_ceil ψ
    push_cast
    linarith
  · refine le_iSup_of_le ⌈(n : ℝ) + ψ⌉₊ (relBound_84 S S' ?_)
    exact (ArithmeticProofFramework.ClosedSubmoduleSystem.subAddCancelSubNonnegLe (Nat.le_ceil _) hZeroNeTop).trans (addBound_589 h.1 hb _)

theorem existsLeCeilKey (h : ElimInrCondition T Λ) (S : ℕ → T.Sub ι) (hL : ∀ n, S n ∈ T.L ι)
    (hS : ∀ n, S n = S (n + 1) ⊔ T.scale n (Λ.pow ι)) :
    ∃ A ∈ T.C ι, ∀ n : ℕ, A ⊔ T.scale n (Λ.pow ι) = S n := by
  obtain ⟨ψ, -, hb⟩ := boundedDegreeNonneg h
  have hZeroNeTop : T.o.pow ι ∈ T.C ι := T.L_le_C ι (T.pow_mem ι)
  have hPCImpl : Λ.pow ι ∈ T.C ι := T.L_le_C ι (subUnivIdentityMem h ι)
  set k := ⌈ψ⌉₊ with hk
  have hEvalIdentity_15 : ψ ≤ k := Nat.le_ceil ψ
  have key : ∀ m : ℕ, T.scale ((m + k : ℕ) : ℝ) (Λ.pow ι) ≤ T.scale (m : ℝ) (T.o.pow ι) := fun m =>
    (subBound_67 h.1 hb _).trans (ArithmeticProofFramework.ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by push_cast; linarith) hZeroNeTop)
  have low : ∀ n : ℕ, T.scale ((n + k : ℕ) : ℝ) (T.o.pow ι) ≤ T.scale (n : ℝ) (Λ.pow ι) := fun n =>
    (ArithmeticProofFramework.ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by push_cast; linarith) hZeroNeTop).trans (addBound_589 h.1 hb _)
  have hmem : ∀ m : ℕ, S (m + k) ⊔ T.scale (m : ℝ) (T.o.pow ι) ∈ T.L ι := fun m =>
    Sublattice.sup_mem (hL _) (ArithmeticProofFramework.ClosedSubmoduleSystem.hSTendstoMem _ (T.pow_mem ι))
  have hstepImpl : ∀ m : ℕ, S (m + k) ⊔ T.scale (m : ℝ) (T.o.pow ι) =
      S (m + 1 + k) ⊔ T.scale ((m + 1 : ℕ) : ℝ) (T.o.pow ι) ⊔ T.scale (m : ℝ) (T.o.pow ι) := by
    intro m
    have hm1 : T.scale ((m + 1 : ℕ) : ℝ) (T.o.pow ι) ≤ T.scale (m : ℝ) (T.o.pow ι) :=
      ArithmeticProofFramework.ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by push_cast; linarith) hZeroNeTop
    rw [show m + 1 + k = m + k + 1 by omega, hS (m + k),
      sup_assoc (S (m + k + 1)) (T.scale ((m + k : ℕ) : ℝ) (Λ.pow ι)), sup_eq_right.mpr (key m),
      sup_assoc (S (m + k + 1)) (T.scale ((m + 1 : ℕ) : ℝ) (T.o.pow ι)), sup_eq_right.mpr hm1]
  obtain ⟨A, hA, hMvPolynomialIdentity_6⟩ := T.limit (fun m => S (m + k) ⊔ T.scale (m : ℝ) (T.o.pow ι)) hmem hstepImpl
  have hCsubN : ∀ n j : ℕ, S n = S (n + j) ⊔ T.scale (n : ℝ) (Λ.pow ι) := by
    intro n j
    induction j with
    | zero =>
      rw [Nat.add_zero, eq_comm, sup_eq_left]
      rw [hS n]
      exact le_sup_right
    | succ j ih =>
      have hj : T.scale ((n + j : ℕ) : ℝ) (Λ.pow ι) ≤ T.scale (n : ℝ) (Λ.pow ι) :=
        ArithmeticProofFramework.ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by push_cast; linarith) hPCImpl
      rw [ih, hS (n + j), sup_assoc, sup_eq_right.mpr hj, Nat.add_assoc]
  refine ⟨A, hA, fun n => ?_⟩
  have hlo := low n
  calc A ⊔ T.scale (n : ℝ) (Λ.pow ι)
      = A ⊔ (T.scale ((n + k : ℕ) : ℝ) (T.o.pow ι) ⊔ T.scale (n : ℝ) (Λ.pow ι)) := by
        rw [sup_eq_right.mpr hlo]
    _ = (A ⊔ T.scale ((n + k : ℕ) : ℝ) (T.o.pow ι)) ⊔ T.scale (n : ℝ) (Λ.pow ι) := (sup_assoc _ _ _).symm
    _ = (S (n + k + k) ⊔ T.scale ((n + k : ℕ) : ℝ) (T.o.pow ι)) ⊔ T.scale (n : ℝ) (Λ.pow ι) := by
        rw [hMvPolynomialIdentity_6 (n + k)]
    _ = S (n + k + k) ⊔ T.scale (n : ℝ) (Λ.pow ι) := by
        rw [sup_assoc, sup_eq_right.mpr hlo]
    _ = S n := by
        rw [show n + k + k = n + (k + k) by omega]
        exact (hCsubN n (k + k)).symm

theorem tendstoGtRel_21 (h : ElimInrCondition T Λ) {A : T.Sub ι} (hA : A ∈ T.L ι) :
    Tendsto (fun φ : ℝ => T.rel A (T.scale (-φ) (Λ.pow ι)) + T.rel (T.scale φ (Λ.pow ι)) A) atTop (𝓝 0) := by
  obtain ⟨ψ, -, hb⟩ := boundedDegreeNonneg h
  have hg := (T.tails A hA).comp (tendsto_atTop_add_const_right atTop (-ψ) tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun _ => zero_le) ?_
  intro φ
  simp only [Function.comp, id]
  refine add_le_add (RelAddEdistTheory.relBound _ A ?_) (RelAddEdistTheory.relBound_3 _ ?_ A)
  · have e := addBound_589 (ι := ι) h.1 hb (-φ)
    rwa [show -φ + ψ = -(φ + -ψ) by ring] at e
  · have e := subBound_67 (ι := ι) h.1 hb φ
    rwa [sub_eq_add_neg] at e

end ClosedImpl

def _root_.ArithmeticProofFramework.ClosedSubmoduleSystem.isTranscendenceBasisInProof (T : ClosedSubmoduleSystem) (Λ : T.Sub Unit) (h : ElimInrCondition T Λ) : ClosedSubmoduleSystem :=
  { T with
    o := Λ
    pow_mem := fun ι _ => ClosedImpl.subUnivIdentityMem h ι
    fin := fun _ hA => ClosedImpl.relDistinct_31 h hA
    pow_le_shift_and_rel_eq := fun s ι _ hs => ClosedImpl.shiftEqENNReal h s ι hs
    scale_sup_scale := fun t φ _ _ _ hS => ClosedImpl.subIdentity_331 h t φ hS
    sup_scale_mem_L := fun φ _ _ _ hS => ClosedImpl.closedSupAssocMem h φ hS
    rel_eq_iSup_rel_sup_scale := fun _ hS _ hS' => ClosedImpl.relIdentity_103 h hS hS'
    limit := fun S hL hS => ClosedImpl.existsLeCeilKey h S hL hS
    tails := fun _ hA => ClosedImpl.tendstoGtRel_21 h hA }

namespace ClosedImpl

variable {T} {Λ : T.Sub Unit} {ι : Type} [Fintype ι]

@[simp] theorem closedEq_6 (h : ElimInrCondition T Λ) : (T.isTranscendenceBasisInProof Λ h).o = Λ := rfl

@[simp] theorem closedEq_5 (h : ElimInrCondition T Λ) : (T.isTranscendenceBasisInProof Λ h).L ι = T.L ι := rfl

@[simp] theorem closedEq_4 (h : ElimInrCondition T Λ) : (T.isTranscendenceBasisInProof Λ h).C ι = T.C ι := rfl

@[simp] theorem closedEq_7 (h : ElimInrCondition T Λ) (t : ℝ) (S : T.Sub ι) : (T.isTranscendenceBasisInProof Λ h).scale t S = T.scale t S := rfl

@[simp] theorem relIdentity_109 (h : ElimInrCondition T Λ) (S S' : T.Sub ι) : (T.isTranscendenceBasisInProof Λ h).rel S S' = T.rel S S' := rfl

theorem integralIdentityEqCard_3 (U : T.Sub Unit) :
    T.toLatticeSystem.logIndex (U.pow ι) = Fintype.card ι * T.toLatticeSystem.logIndex U := by
  simp only [LatticeSystem.logIndex, ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity]
  rw [MeasuredSubmoduleSystem.relEqCard, MeasuredSubmoduleSystem.relEqCard, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast]
  ring

theorem integralIdentityIdentity_12 (h : ElimInrCondition T Λ) {A : T.Sub ι} (hA : A ∈ T.L ι) :
    (T.isTranscendenceBasisInProof Λ h).toLatticeSystem.logIndex A = T.toLatticeSystem.logIndex A - Fintype.card ι * T.toLatticeSystem.logIndex Λ := by
  have h1 := LatticeSystem.integralIdentityEqRel (N := T.toLatticeSystem) ⟨A, hA⟩ ⟨_, subUnivIdentityMem h ι⟩
  have h2 := integralIdentityEqCard_3 (T := T) (ι := ι) Λ
  show (T.rel A (Λ.pow ι)).toReal - (T.rel (Λ.pow ι) A).toReal = _
  have h1Impl : T.toLatticeSystem.logIndex A - T.toLatticeSystem.logIndex (Λ.pow ι) =
      (T.rel A (Λ.pow ι)).toReal - (T.rel (Λ.pow ι) A).toReal := h1
  linarith

end ClosedImpl

end ArtinLSeries.PlaceApproximation
