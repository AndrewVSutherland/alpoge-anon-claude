module
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.SubFib
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.RelLeENNReal2
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroFreeHalfPlane.Field.BigOperatorsLamTheory
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms

variable {𝔽 : Type} [Field 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽} {T : ClosedSubmoduleSystem} (b : ClosedGrpOverSubData M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem infMemMem (hn : n ∈ T.L Unit) (S : M.Sub ι) : aevalEqRange b n E S ∈ T.C ι :=
  (T.C ι).inf_mem (ClosedSubmoduleSystem.comapLinearMap (T.L_le_C Unit hn)) (T.scale_mem_C _ _ (b.pure S).1.1)

theorem closedAddCommEq {T : ClosedSubmoduleSystem} {ι : Type} [Fintype ι] {X : T.Sub ι} (hX : X ∈ T.C ι) (s t : ℝ) :
    T.scale t (T.scale s X) = T.scale s (T.scale t X) := by
  rw [← ClosedSubmoduleSystem.singleEqMul _ _ hX, ← ClosedSubmoduleSystem.singleEqMul _ _ hX, add_comm]

theorem closedSubmoduleSystemLe_3 {T : ClosedSubmoduleSystem} {ι : Type} [Fintype ι] {n : T.Sub Unit} {E : ℝ}
    (hNLtE : n ≤ T.scale (-E) T.o) : n.pow ι ≤ T.scale (-E) (T.o.pow ι) := by
  have hPrimrecSuccIdentity_3 : T.o ∈ T.C Unit := T.L_le_C Unit ArithmeticProofFramework.ZeroNeTopSupMemTheory.submoduleSystemSubMem_2
  rw [ClosedSubmoduleSystem.univIdentitySupIdentityEq _ hPrimrecSuccIdentity_3]
  exact SubmoduleSystem.Sub.spanBound_2 hNLtE

theorem grpOverBound_12 {𝔽 : Type} [Field 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽} {T : ClosedSubmoduleSystem} (b : ClosedGrpOverSubData M T) {n : T.Sub Unit}
    {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hon : T.o ≤ n) (S : M.Sub ι) : b.grpOver S ≤ aevalEqRange b n E S := by
  have hB := (b.pure S).1
  refine le_inf (hB.2.1.trans (SubmoduleSystem.Sub.spanBound_2 hon)) ?_
  have h := ClosedSubmoduleSystem.subAddCancelSubNonnegLe (show -E ≤ 0 by linarith) hB.1
  rwa [ClosedSubmoduleSystem.sIdentity hB.1] at h

theorem relNeTop_3 {𝔽 : Type} [Field 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽} {T : ClosedSubmoduleSystem} (b : ClosedGrpOverSubData M T)
    {n : T.Sub Unit} {E : ℝ} {ι : Type} [Fintype ι] (S : M.Sub ι) : T.rel (aevalEqRange b n E S) (b.grpOver S) ≠ ⊤ := by
  have h := MeasuredSubmoduleSystem.relBound_3 _ (inf_le_right : aevalEqRange b n E S ≤ T.scale (-E) (b.grpOver S)) (b.grpOver S)
  rw [ArithmeticProofFramework.ZeroNeTopSupMemTheory.relEqENNReal_27 (b.pure S).1] at h
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

theorem clearPureEq (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hNLtE : n ≤ T.scale (-E) T.o)
    (S : M.Sub ι) {t : ℝ} (ht : 0 ≤ t) :
    aevalEqRange b n E S ⊓ T.scale t (n.pow ι) = T.scale t (aevalEqRange b n E S) := by
  clear hE hon
  have hB := (b.pure S).1
  have hBC : b.grpOver S ∈ T.C ι := hB.1
  have hNormEqValuation : n.pow ι ∈ T.C ι := ClosedSubmoduleSystem.comapLinearMap (T.L_le_C Unit hn)
  have hPrimrecSuccIdentity_3 : T.o.pow ι ∈ T.C ι := ClosedSubmoduleSystem.hSSIdentityMem
  have hBEImpl : T.scale (-E) (b.grpOver S) ∈ T.C ι := T.scale_mem_C _ _ hBC
  have hnt : T.scale t (n.pow ι) ≤ T.scale (-E) (T.scale t (T.o.pow ι)) := by
    rw [← closedAddCommEq hPrimrecSuccIdentity_3]
    exact (ClosedSubmoduleSystem.monotoneInProof t hNormEqValuation (T.scale_mem_C _ _ hPrimrecSuccIdentity_3)).2 (closedSubmoduleSystemLe_3 hNLtE)
  have hptImpl : T.scale (-E) (T.scale t (b.grpOver S)) = T.scale (-E) (b.grpOver S) ⊓ T.scale (-E) (T.scale t (T.o.pow ι)) := by
    rw [← hB.2.2 t ht, ClosedSubmoduleSystem.infMemHSEq _ hBC (T.scale_mem_C _ _ hPrimrecSuccIdentity_3)]
  have hmono : T.scale (-E) (T.scale t (b.grpOver S)) ≤ T.scale (-E) (b.grpOver S) :=
    (ClosedSubmoduleSystem.monotoneInProof (-E) (T.scale_mem_C _ _ hBC) hBC).2 (T.scale_le t ht _ hBC)
  rw [aevalEqRange, ClosedSubmoduleSystem.infMemHSEq t hNormEqValuation hBEImpl, closedAddCommEq hBC]
  apply le_antisymm
  · refine le_inf inf_le_right ?_
    rw [hptImpl]
    exact le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans hnt)
  · exact le_inf (le_inf (inf_le_left.trans (T.scale_le t ht _ hNormEqValuation)) (inf_le_right.trans hmono)) inf_le_left

theorem relEqENNReal_31 (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hNLtE : n ≤ T.scale (-E) T.o)
    (S : M.Sub ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel (aevalEqRange b n E S) (T.scale t (n.pow ι)) = ENNReal.ofReal (t * FiniteMassSubmoduleSystem.rank S) := by
  have hB := (b.pure S).1
  have hBC : b.grpOver S ∈ T.C ι := hB.1
  have hX : aevalEqRange b n E S ∈ T.C ι := infMemMem b hn S
  have hBX : b.grpOver S ≤ aevalEqRange b n E S := grpOverBound_12 b hE hon S
  have hfin := relNeTop_3 b (n := n) (E := E) S
  have algebraicClosureInProof_18 : T.scale t (aevalEqRange b n E S) ≤ aevalEqRange b n E S := T.scale_le t ht _ hX
  have hBt : T.scale t (b.grpOver S) ≤ b.grpOver S := T.scale_le t ht _ hBC
  have hGrpOverEqClosed : T.scale t (b.grpOver S) ≤ T.scale t (aevalEqRange b n E S) := (ClosedSubmoduleSystem.monotoneInProof t hBC hX).2 hBX
  have e1 := T.rel_add hBt hBX
  have e2 := T.rel_add hGrpOverEqClosed algebraicClosureInProof_18
  rw [ClosedSubmoduleSystem.relEqENNReal t hX hBC, e1] at e2
  have e3Impl : T.rel (aevalEqRange b n E S) (T.scale t (n.pow ι)) = T.rel (aevalEqRange b n E S) (T.scale t (aevalEqRange b n E S)) := by
    apply MeasuredSubmoduleSystem.relIdentity_3
    rw [clearPureEq b hE hn hon hNLtE S ht, inf_eq_right.2 algebraicClosureInProof_18]
  rw [e3Impl, ← (b.pure S).2, ← ArithmeticProofFramework.ZeroNeTopSupMemTheory.relEqENNReal_28 hB t]
  rw [add_comm (T.rel (aevalEqRange b n E S) (T.scale t (aevalEqRange b n E S)))] at e2
  exact ((ENNReal.add_right_inj hfin).1 e2).symm

theorem relNeGrpOver (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hNLtE : n ≤ T.scale (-E) T.o)
    (S : M.Sub ι) :
    T.rel (aevalEqRange b n E S) (b.grpOver S) ≠ ⊤ ∧ T.limUnderAtTop_2 (b.grpOver S) n = (T.rel (aevalEqRange b n E S) (b.grpOver S)).toReal := by
  refine ⟨relNeTop_3 b S, ?_⟩
  rw [ClosedSubmoduleSystem.comapDistinctIdentity (b.pure S).1 hn hNLtE]
  exact ArithmeticProofFramework.ZeroNeTopSupMemTheory.comapDistinctEqRel (grpOverBound_12 b hE hon S)

end ZeroFreeHalfPlane.Field.BigOperatorsLamTheory
