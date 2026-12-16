module
public import P.IntegralSubmoduleSystems.ScalarRestriction.SubCondition
public import P.GaloisGeometryBaseChange.BaseChangeData.ToFCast
public import P.Framework.GaussianModels.StepRankIntegrals.MatrixZMod

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

namespace IsLittleOLogRpowAtTopRpowLtRpowOfTheory

theorem addBound_461 (T : ClosedSubmoduleSystem) {ι μ : Type} [Fintype ι] [Fintype μ] (g h : Matrix μ ι ℤ) (S : T.Sub ι) :
    S.map (g + h) ≤ S.map g ⊔ S.map h := by
  rw [SubmoduleSystem.Sub.iffIffConst, SubmoduleSystem.Sub.subMatrixEq_2]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hy
  convert Submodule.add_mem_sup (SubmoduleSystem.Sub.specIffTop.2 ⟨x, hx, rfl⟩) (SubmoduleSystem.Sub.specIffTop.2 ⟨x, hx, rfl⟩) using 1
  funext k
  simp only [arithmeticAction, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Matrix.add_apply, add_smul,
    Finset.sum_add_distrib]

theorem matrixIdentity_1016 {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (n : ℕ) :
    idealMemAdjoin ω ((n : O) • (1 : Matrix κ κ O)) = (n : ℤ) • (1 : Matrix (κ × D) (κ × D) ℤ) := by
  induction n with
  | zero =>
    have h := dimInProof_7 ω (0 : Matrix κ κ O) 0
    rw [add_zero] at h
    simpa using h
  | succ n ih =>
    rw [Nat.cast_succ, add_smul, one_smul, dimInProof_7, ih, matrixEqOne_12, Nat.cast_succ, add_smul, one_smul]

theorem padicValIntEqN_3 (P : Nat.Primes) (N : ℕ) :
    padicValInt P (((P : ℕ) ^ N : ℕ) : ℤ) = N := by
  have := Fact.mk P.2
  rw [padicValInt.of_nat, padicValNat.prime_pow]

theorem addBound_649 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubmoduleSystem) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a b : O) (S : T.Sub (κ × D)) :
    subInProof_36 T ω (a + b) S ≤ subInProof_36 T ω a S ⊔ subInProof_36 T ω b S := by
  classical
  simp only [subInProof_36, subInProof_33]
  rw [add_smul, dimInProof_7]
  exact addBound_461 T _ _ S

theorem mulIdentity_1424 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubmoduleSystem) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a b : O) (S : T.Sub (κ × D)) :
    subInProof_36 T ω (a * b) S = subInProof_36 T ω a (subInProof_36 T ω b S) := by
  classical
  simp only [subInProof_36, subInProof_33]
  rw [SubmoduleSystem.Sub.hIdentity, ← polynomialIdentity_5, Matrix.smul_mul, Matrix.one_mul, smul_smul]

theorem padicValIntIdentity_7 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubmoduleSystem) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P) (n : ℕ) (hn : n ≠ 0)
    {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) :
    subInProof_36 T ω (n : O) S = T.scale (padicValInt P n) S := by
  classical
  simp only [subInProof_36, subInProof_33]
  rw [matrixIdentity_1016]
  exact hT S hS n (by exact_mod_cast hn)

theorem matrixMem {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubmoduleSystem) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) :
    subInProof_36 T ω a S ∈ T.C (κ × D) := T.map_mem_C _ S hS

theorem submoduleSystemSubLe_6 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubmoduleSystem) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) {S S' : T.Sub (κ × D)} (h : S ≤ S') :
    subInProof_36 T ω a S ≤ subInProof_36 T ω a S' := SubmoduleSystem.Sub.monoIdentity _ h

theorem submoduleSystemSubEq_4 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubmoduleSystem) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) (S S' : T.Sub (κ × D)) :
    subInProof_36 T ω a (S ⊔ S') = subInProof_36 T ω a S ⊔ subInProof_36 T ω a S' := SubmoduleSystem.Sub.subDirectSumSubmodules _ _ _

theorem closedEq_3 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubmoduleSystem) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) (r : ℝ) {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) :
    subInProof_36 T ω a (T.scale r S) = T.scale r (subInProof_36 T ω a S) :=
  (ClosedSubmoduleSystem.mapMatrixEqUnits r _ hS).symm

theorem basisLe {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubmoduleSystem) (ω : Module.Basis D ℤ O)
    {κ : Type} [Fintype κ] [DecidableEq κ] (a : O) {S : T.Sub (κ × D)} (h : S ≤ T.o.pow (κ × D)) :
    subInProof_36 T ω a S ≤ T.o.pow (κ × D) := SubalgebraIsFractionRingCondition.monoIdentityLe _ h

theorem idealMemSpanSingletonLe_2 {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubmoduleSystem)
    (ω : Module.Basis D ℤ O) {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P)
    {N : ℕ} {c : O} (hc : c ∈ Ideal.span {((P : ℕ) : O) ^ N}) {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D))
    (ho : S ≤ T.o.pow (κ × D)) :
    subInProof_36 T ω c S ≤ T.scale N (T.o.pow (κ × D)) := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hc
  have hy := matrixMem T ω y hS
  rw [mul_comm, ← Nat.cast_pow, mulIdentity_1424, padicValIntIdentity_7 T ω hT _ (pow_ne_zero _ P.2.ne_zero) hy,
    padicValIntEqN_3]
  exact (ClosedSubmoduleSystem.monotoneInProof _ hy ClosedSubmoduleSystem.hSSIdentityMem).2 (basisLe T ω y ho)

theorem leSupLeftMulIdentityLe {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubmoduleSystem)
    (ω : Module.Basis D ℤ O) {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P)
    {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : SubCondition T ω ε u) {N : ℕ} {c : O}
    (hc : c * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    subInProof_36 T ω c (u κ) ≤ T.scale N (T.o.pow (κ × D)) := by
  have hPrimrecSuccIdentity_3 : T.o.pow (κ × D) ∈ T.C (κ × D) := ClosedSubmoduleSystem.hSSIdentityMem
  calc subInProof_36 T ω c (u κ)
      ≤ subInProof_36 T ω c (subInProof_36 T ω (ε N) (T.o.pow (κ × D)) ⊔ T.scale N (T.o.pow (κ × D))) :=
        submoduleSystemSubLe_6 T ω c (le_sup_left.trans ((hu κ).2 N).le)
    _ = subInProof_36 T ω (c * ε N) (T.o.pow (κ × D)) ⊔ T.scale N (subInProof_36 T ω c (T.o.pow (κ × D))) := by
        rw [submoduleSystemSubEq_4, mulIdentity_1424, closedEq_3 T ω c _ hPrimrecSuccIdentity_3]
    _ ≤ T.scale N (T.o.pow (κ × D)) :=
        sup_le (idealMemSpanSingletonLe_2 T ω hT hc hPrimrecSuccIdentity_3 le_rfl)
          ((ClosedSubmoduleSystem.monotoneInProof _ (matrixMem T ω c hPrimrecSuccIdentity_3) hPrimrecSuccIdentity_3).2 (basisLe T ω c le_rfl))

end IsLittleOLogRpowAtTopRpowLtRpowOfTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubmoduleSystem) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

open IsLittleOLogRpowAtTopRpowLtRpowOfTheory in
theorem closedSBoundLe {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P) {ε : ℕ → O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : SubCondition T ω ε u) (S : T.Sub (κ × D))
    (hS : S ∈ T.C (κ × D)) (hst : SubCondition_2 T ω S) (φ : ℝ) (hle : S ≤ T.scale (-φ) (u κ)) (a b : O)
    (h : ∀ N : ℕ, ∃ c x : O, a = b * c + x ∧ x * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    subInProof_36 T ω a S ≤ subInProof_36 T ω b S := by
  have hPrimrecSuccIdentity_3 : T.o.pow (κ × D) ∈ T.C (κ × D) := ClosedSubmoduleSystem.hSSIdentityMem
  have hContDiffAtIdentity_4 : u κ ∈ T.C (κ × D) := (hu κ).1
  refine ClosedSubmoduleSystem.sBound (matrixMem T ω a hS) (matrixMem T ω b hS) fun n => ?_
  obtain ⟨c, x, rfl, hx⟩ := h (n + ⌈φ⌉₊)
  have hxS : subInProof_36 T ω x S ≤ T.scale n (T.o.pow (κ × D)) :=
    calc subInProof_36 T ω x S ≤ subInProof_36 T ω x (T.scale (-φ) (u κ)) := submoduleSystemSubLe_6 T ω x hle
      _ = T.scale (-φ) (subInProof_36 T ω x (u κ)) := closedEq_3 T ω x _ hContDiffAtIdentity_4
      _ ≤ T.scale (-φ) (T.scale ((n + ⌈φ⌉₊ : ℕ) : ℝ) (T.o.pow (κ × D))) :=
          (ClosedSubmoduleSystem.monotoneInProof _ (matrixMem T ω x hContDiffAtIdentity_4) (T.scale_mem_C _ _ hPrimrecSuccIdentity_3)).2 (leSupLeftMulIdentityLe T ω hT hu hx)
      _ = T.scale (-φ + ((n + ⌈φ⌉₊ : ℕ) : ℝ)) (T.o.pow (κ × D)) := (ClosedSubmoduleSystem.singleEqMul _ _ hPrimrecSuccIdentity_3).symm
      _ ≤ T.scale n (T.o.pow (κ × D)) :=
          ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by push_cast; linarith [Nat.le_ceil φ]) hPrimrecSuccIdentity_3
  simp only [ClosedSubmoduleSystem.subInProof]
  calc subInProof_36 T ω (b * c + x) S ≤ subInProof_36 T ω (b * c) S ⊔ subInProof_36 T ω x S := addBound_649 T ω _ _ S
    _ ≤ subInProof_36 T ω b S ⊔ T.scale n (T.o.pow (κ × D)) := by
        rw [mulIdentity_1424]
        exact sup_le_sup (submoduleSystemSubLe_6 T ω b (hst c)) hxS

end ZeroFreeHalfPlane.Field
