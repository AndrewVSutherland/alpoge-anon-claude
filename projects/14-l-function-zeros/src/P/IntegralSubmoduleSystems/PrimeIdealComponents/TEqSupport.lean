module
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.RelNeGrpOver
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.SubIdentity
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.RelIdentity2
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.MatrixIdentity
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.RelLeENNReal2
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroFreeHalfPlane.Field.BigOperatorsLamTheory
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms

variable {𝔽 : Type} [Field 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽} {T : ClosedSubmoduleSystem} (b : ClosedGrpOverSubData M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

namespace PrimeNeZeroCondition_2

theorem grpOverBound_12 {𝔽 : Type} [Field 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽} {T : ClosedSubmoduleSystem} (b : ClosedGrpOverSubData M T) {n : T.Sub Unit}
    {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hon : T.o ≤ n) (S : M.Sub ι) : b.grpOver S ≤ aevalEqRange b n E S := by
  have hB := (b.pure S).1
  refine le_inf (hB.2.1.trans (SubmoduleSystem.Sub.spanBound_2 hon)) ?_
  have h := ClosedSubmoduleSystem.subAddCancelSubNonnegLe (show -E ≤ 0 by linarith) hB.1
  rwa [ClosedSubmoduleSystem.sIdentity hB.1] at h

theorem closedSIdentityLe {T : ClosedSubmoduleSystem} {E : ℝ} (hE : 0 ≤ E) : T.o ≤ T.scale (-E) T.o := by
  have hPrimrecSuccIdentity_3 : T.o ∈ T.C Unit := T.L_le_C Unit ArithmeticProofFramework.ZeroNeTopSupMemTheory.submoduleSystemSubMem_2
  have h := ClosedSubmoduleSystem.subAddCancelSubNonnegLe (show -E ≤ 0 by linarith) hPrimrecSuccIdentity_3
  rwa [ClosedSubmoduleSystem.sIdentity hPrimrecSuccIdentity_3] at h

theorem closedMonotoneLe {T : ClosedSubmoduleSystem} {n : T.Sub Unit} {E : ℝ} (hnCImpl : n ∈ T.C Unit) (hNLtE : n ≤ T.scale (-E) T.o) :
    T.scale E n ≤ T.o := by
  have hPrimrecSuccIdentity_3 : T.o ∈ T.C Unit := T.L_le_C Unit ArithmeticProofFramework.ZeroNeTopSupMemTheory.submoduleSystemSubMem_2
  have h := (ClosedSubmoduleSystem.monotoneInProof E hnCImpl (T.scale_mem_C _ _ hPrimrecSuccIdentity_3)).2 hNLtE
  rwa [← ClosedSubmoduleSystem.singleEqMul _ _ hPrimrecSuccIdentity_3, add_neg_cancel, ClosedSubmoduleSystem.sIdentity hPrimrecSuccIdentity_3] at h

theorem univInProof_2 {𝔽 : Type} [Field 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽} {T : ClosedSubmoduleSystem} (b : ClosedGrpOverSubData M T) (n : T.Sub Unit)
    (E : ℝ) {ι : Type} [Fintype ι] {S S' : M.Sub ι} (h : S ≤ S') : aevalEqRange b n E S ≤ aevalEqRange b n E S' :=
  inf_le_inf_left _ ((ClosedSubmoduleSystem.monotoneInProof (-E) (b.pure S).1.1 (b.pure S').1.1).2 (b.grpOver.monotone h))

theorem infLeInfRightSubmoduleSystemLe {𝔽 : Type} [Field 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽} {T : ClosedSubmoduleSystem} (b : ClosedGrpOverSubData M T)
    {n : T.Sub Unit} (E : ℝ) {ι : Type} [Fintype ι] (hon : T.o ≤ n) (S : M.Sub ι) :
    aevalEqRange b T.o E S ≤ aevalEqRange b n E S :=
  inf_le_inf_right _ (SubmoduleSystem.Sub.spanBound_2 hon)

theorem leInfInfLeRightLe {𝔽 : Type} [Field 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽} {T : ClosedSubmoduleSystem} (b : ClosedGrpOverSubData M T)
    {n : T.Sub Unit} {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    (hNLtE : n ≤ T.scale (-E) T.o) (S : M.Sub ι) : T.scale E (aevalEqRange b n E S) ≤ aevalEqRange b T.o E S := by
  have hnCImpl : n ∈ T.C Unit := T.L_le_C Unit hn
  rw [← clearPureEq b hE hn hon hNLtE S hE]
  refine le_inf (inf_le_right.trans ?_) (inf_le_left.trans inf_le_right)
  rw [ClosedSubmoduleSystem.univIdentitySupIdentityEq _ hnCImpl]
  exact SubmoduleSystem.Sub.spanBound_2 (closedMonotoneLe hnCImpl hNLtE)

theorem relEqENNReal_51 {𝔽 : Type} [Field 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽} {T : ClosedSubmoduleSystem} (b : ClosedGrpOverSubData M T)
    {n : T.Sub Unit} {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    (hNLtE : n ≤ T.scale (-E) T.o) (S : M.Sub ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel (aevalEqRange b n E S) (T.scale t (aevalEqRange b n E S)) = ENNReal.ofReal (t * FiniteMassSubmoduleSystem.rank S) := by
  rw [← relEqENNReal_31 b hE hn hon hNLtE S ht]
  apply MeasuredSubmoduleSystem.relIdentity_3
  rw [clearPureEq b hE hn hon hNLtE S ht, inf_eq_right.2 (T.scale_le t ht _ (infMemMem b hn S))]

theorem relNeTop_2 {𝔽 : Type} [Field 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽} {T : ClosedSubmoduleSystem} (b : ClosedGrpOverSubData M T)
    {n : T.Sub Unit} {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    (hNLtE : n ≤ T.scale (-E) T.o) (S : M.Sub ι) : T.rel (aevalEqRange b n E S) (aevalEqRange b T.o E S) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [relEqENNReal_51 b hE hn hon hNLtE S hE]; exact ENNReal.ofReal_ne_top)
    (MeasuredSubmoduleSystem.relBound _ _ (leInfInfLeRightLe b hE hn hon hNLtE S))

theorem matrixEqOne_105 (u : ℤ) (N : ℕ) : ∃ s : Matrix (Fin N) (Fin (N + 1)) ℤ, s * linearMulMatrix (1 : ℤ) (-u) N = 1 := by
  refine ⟨matrixInProof_500 (elimSplit u 1 1) N (N + 1), ?_⟩
  have h := (matrixIdentity_478 u 1 1 N).2.2.1
  have hq : polyMulMatrix (elimSplit u 1 1) N (N + 1) = linearMulMatrix (1 : ℤ) (-u) N := by
    have hp : elimSplit u 1 1 = Polynomial.X - Polynomial.C u := by simp [elimSplit]
    ext r i
    rw [hp]
    simp only [polyMulMatrix, linearMulMatrix, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, ← pow_succ',
      Polynomial.coeff_X_pow]
    split_ifs <;> simp_all
  rw [hq] at h
  exact h

theorem subEqMatrix_2 {𝔽 : Type} [Field 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽} {T : ClosedSubmoduleSystem} (b : ClosedGrpOverSubData M T)
    {n : T.Sub Unit} {E : ℝ} (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hNLtE : n ≤ T.scale (-E) T.o)
    (G : IsLocalRingIdealCondition M) (N : ℕ) (u : ℤ) :
    aevalEqRange b n E (G.S (N + 1)) ⊓ (⊥ : T.Sub Unit).comap (monomialRow ((u, 1) : ℤ × ℤ) (N + 1)) =
      (aevalEqRange b n E (G.S N)).map (linearMulMatrix (1 : ℤ) (-u) N) := by
  obtain ⟨s, hs⟩ := matrixEqOne_105 u N
  rw [subIdentity_156 b hE hn, G.valueEqZero_177 N u, matrixIdentity_565 b hE hn hon hNLtE _ s hs]

theorem relIdentity_114 {𝔽 : Type} [Field 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽} {T : ClosedSubmoduleSystem} (b : ClosedGrpOverSubData M T)
    {n : T.Sub Unit} {E : ℝ} (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hNLtE : n ≤ T.scale (-E) T.o)
    (G : IsLocalRingIdealCondition M) (N : ℕ) (u : ℤ) :
    T.rel (aevalEqRange b n E (G.S (N + 1))) (aevalEqRange b T.o E (G.S (N + 1))) =
      T.rel ((aevalEqRange b n E (G.S (N + 1))).map (monomialRow ((u, 1) : ℤ × ℤ) (N + 1)))
          ((aevalEqRange b T.o E (G.S (N + 1))).map (monomialRow ((u, 1) : ℤ × ℤ) (N + 1))) +
        T.rel (aevalEqRange b n E (G.S N)) (aevalEqRange b T.o E (G.S N)) := by
  obtain ⟨s, hs⟩ := matrixEqOne_105 u N
  rw [relIdentity_8 (monomialRow ((u, 1) : ℤ × ℤ) (N + 1)) (infLeInfRightSubmoduleSystemLe b E hon _),
    subEqMatrix_2 b hE hn hon hNLtE G N u,
    subEqMatrix_2 b hE ArithmeticProofFramework.ZeroNeTopSupMemTheory.submoduleSystemSubMem_2 le_rfl (closedSIdentityLe hE) G N u, relIdentity_10 _ s hs]

theorem relEqENNReal_53 {𝔽 : Type} [Field 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽} {T : ClosedSubmoduleSystem} (b : ClosedGrpOverSubData M T)
    {n : T.Sub Unit} {E : ℝ} (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hNLtE : n ≤ T.scale (-E) T.o)
    (G : IsLocalRingIdealCondition M) (N : ℕ) (u : ℤ) :
    T.rel ((aevalEqRange b n E (G.S (N + 1))).map (monomialRow ((u, 1) : ℤ × ℤ) (N + 1)))
        ((T.scale E (aevalEqRange b n E (G.S (N + 1)))).map (monomialRow ((u, 1) : ℤ × ℤ) (N + 1))) +
      ENNReal.ofReal (E * FiniteMassSubmoduleSystem.rank (G.S N)) = ENNReal.ofReal (E * FiniteMassSubmoduleSystem.rank (G.S (N + 1))) := by
  obtain ⟨s, hs⟩ := matrixEqOne_105 u N
  have hXC : aevalEqRange b n E (G.S (N + 1)) ∈ T.C (Fin (N + 1)) := infMemMem b hn _
  have hFib_2 : aevalEqRange b n E (G.S N) ∈ T.C (Fin N) := infMemMem b hn _
  have h1 := relIdentity_8 (monomialRow ((u, 1) : ℤ × ℤ) (N + 1)) (T.scale_le E hE _ hXC)
  have hk : T.scale E (aevalEqRange b n E (G.S (N + 1))) ⊓ (⊥ : T.Sub Unit).comap (monomialRow ((u, 1) : ℤ × ℤ) (N + 1)) =
      (T.scale E (aevalEqRange b n E (G.S N))).map (linearMulMatrix (1 : ℤ) (-u) N) := by
    rw [← ClosedSubmoduleSystem.mapMatrixEqUnits E _ hFib_2, ← subEqMatrix_2 b hE hn hon hNLtE G N u]
    have e := ClosedSubmoduleSystem.comapSubmoduleIdentity_8 E (monomialRow ((u, 1) : ℤ × ℤ) (N + 1)) hXC (T.bot_mem' Unit)
    rw [ClosedSubmoduleSystem.subEqBot_4] at e
    exact e.symm
  rw [hk, subEqMatrix_2 b hE hn hon hNLtE G N u, relIdentity_10 _ s hs, relEqENNReal_51 b hE hn hon hNLtE _ hE,
    relEqENNReal_51 b hE hn hon hNLtE _ hE] at h1
  exact h1.symm

theorem relEqENNReal_52 {𝔽 : Type} [Field 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽} {T : ClosedSubmoduleSystem} (b : ClosedGrpOverSubData M T)
    {n : T.Sub Unit} {E : ℝ} (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hNLtE : n ≤ T.scale (-E) T.o)
    (G : IsLocalRingIdealCondition M) (N : ℕ) (u : ℤ) :
    T.rel (aevalEqRange b n E (G.fib u))
        ((aevalEqRange b n E (G.S N)).map (monomialRow ((u, 1) : ℤ × ℤ) N) ⊔ T.scale E (aevalEqRange b n E (G.fib u))) +
      T.rel ((aevalEqRange b n E (G.S N)).map (monomialRow ((u, 1) : ℤ × ℤ) N)) (T.scale E n) = ENNReal.ofReal (E * G.rk) := by
  have hWithTopIdentity_2 : (aevalEqRange b n E (G.S N)).map (monomialRow ((u, 1) : ℤ × ℤ) N) ≤ aevalEqRange b n E (G.fib u) :=
    (matrixBound_118 b hE hn _ _).trans (univInProof_2 b n E (G.evalLeUniv_2 N u))
  have hXC : aevalEqRange b n E (G.fib u) ∈ T.C Unit := infMemMem b hn _
  have hpX := T.scale_le E hE _ hXC
  have e := T.rel_add (le_sup_right : T.scale E (aevalEqRange b n E (G.fib u)) ≤
    (aevalEqRange b n E (G.S N)).map (monomialRow ((u, 1) : ℤ × ℤ) N) ⊔ T.scale E (aevalEqRange b n E (G.fib u))) (sup_le hWithTopIdentity_2 hpX)
  rw [relEqENNReal_51 b hE hn hon hNLtE _ hE, G.tendstoNhdsUniqueEq, MeasuredSubmoduleSystem.relIdentity] at e
  rw [e]
  congr 1
  apply MeasuredSubmoduleSystem.relIdentity_3
  rw [← clearPureEq b hE hn hon hNLtE _ hE, ClosedSubmoduleSystem.nIdentity, ← inf_assoc, inf_eq_left.2 hWithTopIdentity_2]

end PrimeNeZeroCondition_2

open PrimeNeZeroCondition_2 in
theorem tEqSupport (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hNLtE : n ≤ T.scale (-E) T.o) (G : IsLocalRingIdealCondition M) (N : ℕ) (u : ℤ) :
    relToReal_4 b n E (G.S (N + 1)) - relToReal_4 b n E (G.S N) - rankLeMinpoly b T.o E G (N + 1) u E ≤
        T.limUnderAtTop_2 (b.grpOver (G.fib u)) n ∧
      T.limUnderAtTop_2 (b.grpOver (G.fib u)) n ≤
        relToReal_4 b n E (G.S (N + 1)) - relToReal_4 b n E (G.S N) + rankLeMinpoly b n E G (N + 1) u E := by
  classical
  have hFinrankEqBy_5 : T.o ∈ T.L Unit := ArithmeticProofFramework.ZeroNeTopSupMemTheory.submoduleSystemSubMem_2
  have hLeTransIdentity_29 : T.o ≤ T.scale (-E) T.o := closedSIdentityLe hE
  have hrk : 0 ≤ G.rk := by rw [← G.tendstoNhdsUniqueEq u]; unfold FiniteMassSubmoduleSystem.rank; exact ENNReal.toReal_nonneg
  have hMulEqJ : 0 ≤ E * G.rk := mul_nonneg hE hrk
  have hEqInProof_34 : T.limUnderAtTop_2 (b.grpOver (G.fib u)) n =
      (T.rel (aevalEqRange b n E (G.fib u)) (aevalEqRange b T.o E (G.fib u))).toReal := by
    have h0 := relNeGrpOver b hE hFinrankEqBy_5 le_rfl hLeTransIdentity_29 (G.fib u)
    rw [ClosedSubmoduleSystem.valueEqZero_163 (b.pure _).1] at h0
    have hz : T.rel (aevalEqRange b T.o E (G.fib u)) (b.grpOver (G.fib u)) = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).1 h0.2.symm with h | h
      · exact h
      · exact absurd h h0.1
    have hY : aevalEqRange b T.o E (G.fib u) = b.grpOver (G.fib u) := le_antisymm (T.strict hz) (grpOverBound_12 b hE le_rfl _)
    rw [(relNeGrpOver b hE hn hon hNLtE (G.fib u)).2, hY]
  have hXC : aevalEqRange b n E (G.fib u) ∈ T.C Unit := infMemMem b hn _
  have hClosedBallMembership_2 : aevalEqRange b T.o E (G.fib u) ∈ T.C Unit := infMemMem b hFinrankEqBy_5 _
  have hAddIdentity_215 : aevalEqRange b n E (G.S (N + 1)) ∈ T.C (Fin (N + 1)) := infMemMem b hn _
  have hCardEqRpowLeRpowOfExponentLe : (aevalEqRange b n E (G.S (N + 1))).map (monomialRow ((u, 1) : ℤ × ℤ) (N + 1)) ∈ T.C Unit :=
    T.map_mem_C _ _ hAddIdentity_215
  have hFibIdentity_4 : T.scale E (aevalEqRange b n E (G.fib u)) ≤ aevalEqRange b T.o E (G.fib u) := leInfInfLeRightLe b hE hn hon hNLtE _
  have hYX : aevalEqRange b T.o E (G.fib u) ≤ aevalEqRange b n E (G.fib u) := infLeInfRightSubmoduleSystemLe b E hon _
  have hMatrixIdentity_169 : (aevalEqRange b n E (G.S (N + 1))).map (monomialRow ((u, 1) : ℤ × ℤ) (N + 1)) ≤ aevalEqRange b n E (G.fib u) :=
    (matrixBound_118 b hE hn _ _).trans (univInProof_2 b n E (G.evalLeUniv_2 (N + 1) u))
  have hMatrixIdentity_140 : (aevalEqRange b T.o E (G.S (N + 1))).map (monomialRow ((u, 1) : ℤ × ℤ) (N + 1)) ≤ aevalEqRange b T.o E (G.fib u) :=
    (matrixBound_118 b hE hFinrankEqBy_5 _ _).trans (univInProof_2 b T.o E (G.evalLeUniv_2 (N + 1) u))
  have hMatrixBound_27 : (aevalEqRange b T.o E (G.S (N + 1))).map (monomialRow ((u, 1) : ℤ × ℤ) (N + 1)) ≤
      (aevalEqRange b n E (G.S (N + 1))).map (monomialRow ((u, 1) : ℤ × ℤ) (N + 1)) :=
    SubmoduleSystem.Sub.monoIdentity _ (infLeInfRightSubmoduleSystemLe b E hon _)
  have hMatrixBound_21 : (T.scale E (aevalEqRange b n E (G.S (N + 1)))).map (monomialRow ((u, 1) : ℤ × ℤ) (N + 1)) ≤
      (aevalEqRange b T.o E (G.S (N + 1))).map (monomialRow ((u, 1) : ℤ × ℤ) (N + 1)) :=
    SubmoduleSystem.Sub.monoIdentity _ (leInfInfLeRightLe b hE hn hon hNLtE _)
  have hMatrixBound_16 : (T.scale E (aevalEqRange b n E (G.S (N + 1)))).map (monomialRow ((u, 1) : ℤ × ℤ) (N + 1)) ≤
      T.scale E (aevalEqRange b n E (G.fib u)) := by
    rw [← ClosedSubmoduleSystem.mapMatrixEqUnits E _ hAddIdentity_215]
    exact (ClosedSubmoduleSystem.monotoneInProof E hCardEqRpowLeRpowOfExponentLe hXC).2 hMatrixIdentity_169
  have hFibIdentity_3 : T.scale E (aevalEqRange b T.o E (G.fib u)) ≤ T.scale E (aevalEqRange b n E (G.fib u)) :=
    (ClosedSubmoduleSystem.monotoneInProof E hClosedBallMembership_2 hXC).2 hYX
  have NumberFieldLamCondition := relIdentity_114 b hE hn hon hNLtE G N u
  have hMap_2 := relNeTop_2 b hE hn hon hNLtE (G.S (N + 1))
  have hAlgebraicClosure_2 := relNeTop_2 b hE hn hon hNLtE (G.S N)
  rw [NumberFieldLamCondition] at hMap_2
  have hg := (ENNReal.add_ne_top.1 hMap_2).1
  have hDLeG : relToReal_4 b n E (G.S (N + 1)) - relToReal_4 b n E (G.S N) =
      (T.rel ((aevalEqRange b n E (G.S (N + 1))).map (monomialRow ((u, 1) : ℤ × ℤ) (N + 1)))
        ((aevalEqRange b T.o E (G.S (N + 1))).map (monomialRow ((u, 1) : ℤ × ℤ) (N + 1)))).toReal := by
    unfold relToReal_4
    rw [NumberFieldLamCondition, ENNReal.toReal_add hg hAlgebraicClosure_2]
    ring
  have hscalarImpl := relEqENNReal_52 b hE hn hon hNLtE G (N + 1) u
  have FrameCondition_2 := relEqENNReal_52 b hE hFinrankEqBy_5 le_rfl hLeTransIdentity_29 G (N + 1) u
  have h3 := ENNReal.add_ne_top.1 (hscalarImpl ▸ ENNReal.ofReal_ne_top)
  have h4 := ENNReal.add_ne_top.1 (FrameCondition_2 ▸ ENNReal.ofReal_ne_top)
  have addBound := congrArg ENNReal.toReal hscalarImpl
  rw [ENNReal.toReal_add h3.1 h3.2, ENNReal.toReal_ofReal hMulEqJ] at addBound
  have zMod_4 := congrArg ENNReal.toReal FrameCondition_2
  rw [ENNReal.toReal_add h4.1 h4.2, ENNReal.toReal_ofReal hMulEqJ] at zMod_4
  have hAddEqMul_10 : rankLeMinpoly b n E G (N + 1) u E = E * G.rk -
      (T.rel ((aevalEqRange b n E (G.S (N + 1))).map (monomialRow ((u, 1) : ℤ × ℤ) (N + 1))) (T.scale E n)).toReal := rfl
  have hAddEqMul_9 : rankLeMinpoly b T.o E G (N + 1) u E = E * G.rk -
      (T.rel ((aevalEqRange b T.o E (G.S (N + 1))).map (monomialRow ((u, 1) : ℤ × ℤ) (N + 1))) (T.scale E T.o)).toReal := rfl
  have CardMvPolynomialCondition_2 : T.rel (aevalEqRange b n E (G.fib u)) (aevalEqRange b T.o E (G.fib u)) ≤
      T.rel (aevalEqRange b n E (G.fib u))
          ((aevalEqRange b n E (G.S (N + 1))).map (monomialRow ((u, 1) : ℤ × ℤ) (N + 1)) ⊔ T.scale E (aevalEqRange b n E (G.fib u))) +
        T.rel ((aevalEqRange b n E (G.S (N + 1))).map (monomialRow ((u, 1) : ℤ × ℤ) (N + 1)))
          ((aevalEqRange b T.o E (G.S (N + 1))).map (monomialRow ((u, 1) : ℤ × ℤ) (N + 1))) := by
    refine (MeasuredSubmoduleSystem.relBound_2 _ _ _ _).trans (add_le_add le_rfl ?_)
    calc _ ≤ T.rel ((aevalEqRange b n E (G.S (N + 1))).map (monomialRow ((u, 1) : ℤ × ℤ) (N + 1)) ⊔
            aevalEqRange b T.o E (G.fib u)) (aevalEqRange b T.o E (G.fib u)) :=
          MeasuredSubmoduleSystem.relBound_3 _ (sup_le_sup_left hFibIdentity_4 _) _
      _ = _ := MeasuredSubmoduleSystem.relIdentity _ _ _
      _ ≤ _ := MeasuredSubmoduleSystem.relBound _ _ hMatrixIdentity_140
  have hboundaryEq := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h3.1, hg⟩) CardMvPolynomialCondition_2
  rw [ENNReal.toReal_add h3.1 hg] at hboundaryEq
  have ClosedConditionSubmoduleCondition := T.rel_add hFibIdentity_4 hYX
  rw [relEqENNReal_51 b hE hn hon hNLtE _ hE, G.tendstoNhdsUniqueEq] at ClosedConditionSubmoduleCondition
  have h6Impl := ENNReal.add_ne_top.1 (ClosedConditionSubmoduleCondition ▸ ENNReal.ofReal_ne_top)
  have hideal := congrArg ENNReal.toReal ClosedConditionSubmoduleCondition
  rw [ENNReal.toReal_add h6Impl.1 h6Impl.2, ENNReal.toReal_ofReal hMulEqJ] at hideal
  have hFib := relEqENNReal_53 b hE hn hon hNLtE G N u
  have h10Impl := ENNReal.add_ne_top.1 (hFib ▸ ENNReal.ofReal_ne_top)
  have hENNRealIdentity_11 := congrArg ENNReal.toReal hFib
  rw [ENNReal.toReal_add h10Impl.1 h10Impl.2, ENNReal.toReal_ofReal (mul_nonneg hE (by unfold FiniteMassSubmoduleSystem.rank; exact ENNReal.toReal_nonneg)),
    ENNReal.toReal_ofReal (mul_nonneg hE (by unfold FiniteMassSubmoduleSystem.rank; exact ENNReal.toReal_nonneg))] at hENNRealIdentity_11
  have hRelAddIdentity := T.rel_add hMatrixBound_21 hMatrixBound_27
  have h9Impl := ENNReal.add_ne_top.1 (hRelAddIdentity ▸ h10Impl.1)
  have hENNRealIdentity_3 := congrArg ENNReal.toReal hRelAddIdentity
  rw [ENNReal.toReal_add h9Impl.1 h9Impl.2] at hENNRealIdentity_3
  have euclideanSpace : T.rel (aevalEqRange b T.o E (G.fib u)) (T.scale E (aevalEqRange b n E (G.fib u))) ≤
      T.rel (aevalEqRange b T.o E (G.fib u))
          ((aevalEqRange b T.o E (G.S (N + 1))).map (monomialRow ((u, 1) : ℤ × ℤ) (N + 1)) ⊔ T.scale E (aevalEqRange b T.o E (G.fib u))) +
        T.rel ((aevalEqRange b T.o E (G.S (N + 1))).map (monomialRow ((u, 1) : ℤ × ℤ) (N + 1)))
          ((T.scale E (aevalEqRange b n E (G.S (N + 1)))).map (monomialRow ((u, 1) : ℤ × ℤ) (N + 1))) := by
    refine (MeasuredSubmoduleSystem.relBound_2 _ _ _ _).trans (add_le_add le_rfl ?_)
    calc _ ≤ T.rel ((aevalEqRange b T.o E (G.S (N + 1))).map (monomialRow ((u, 1) : ℤ × ℤ) (N + 1)) ⊔
            T.scale E (aevalEqRange b n E (G.fib u))) (T.scale E (aevalEqRange b n E (G.fib u))) :=
          MeasuredSubmoduleSystem.relBound_3 _ (sup_le_sup_left hFibIdentity_3 _) _
      _ = _ := MeasuredSubmoduleSystem.relIdentity _ _ _
      _ ≤ _ := MeasuredSubmoduleSystem.relBound _ _ hMatrixBound_16
  have baseInProof_2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h4.1, h9Impl.2⟩) euclideanSpace
  rw [ENNReal.toReal_add h4.1 h9Impl.2] at baseInProof_2
  have hsucc := mul_le_mul_of_nonneg_left (G.hAddLeRk N) hE
  rw [hEqInProof_34, hDLeG, hAddEqMul_10, hAddEqMul_9]
  constructor <;> linarith [hsucc, addBound, zMod_4, hboundaryEq, hideal, baseInProof_2, hENNRealIdentity_3, hENNRealIdentity_11]

end ZeroFreeHalfPlane.Field.BigOperatorsLamTheory
