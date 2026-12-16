module
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.MulLeRel
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.RelBound
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.PadicValNatEqZero
import P.Framework.SubmoduleSystems.MeasuredSystems.RelIdentity
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.RelLeENNReal2
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroFreeHalfPlane.Field.BigOperatorsLamTheory
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms

variable {𝔽 : Type} [Field 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽} {T : ClosedSubmoduleSystem} (b : ClosedGrpOverSubData M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem comapSubmoduleBound_12 {T : ClosedSubmoduleSystem} (U : T.Sub Unit) (v : ℤ) (P J N : ℕ) (j : Fin J) :
    (U.pow (Fin J)).comap (matrixInProof_417 v P J N) ≤ U.comap (monomialRow ((v + (P : ℤ) * (j : ℕ), 1) : ℤ × ℤ) N) := by
  rw [SubmoduleSystem.Sub.iffIffConst]
  intro x hx
  rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.aevalMemSubmodule_3] at hx
  rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction]
  convert hx j using 1
  funext _
  simp [arithmeticActionEqSum, monomialRow, matrixInProof_417]

theorem aLeComapSubmodule_2 {T : ClosedSubmoduleSystem} (U : T.Sub Unit) (v : ℤ) (P J N : ℕ) (A : T.Sub (Fin N))
    (h : ∀ j : Fin J, A ≤ U.comap (monomialRow ((v + (P : ℤ) * (j : ℕ), 1) : ℤ × ℤ) N)) :
    A ≤ (U.pow (Fin J)).comap (matrixInProof_417 v P J N) := by
  rw [SubmoduleSystem.Sub.iffIffConst]
  intro x hx
  rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.aevalMemSubmodule_3]
  intro j
  have hj := (SubmoduleSystem.Sub.iffIffConst.mp (h j)) hx
  rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction] at hj
  convert hj using 1
  funext _
  simp [arithmeticActionEqSum, monomialRow, matrixInProof_417]

theorem relBound_89 {T : ClosedSubmoduleSystem} {ι K : Type} [Fintype ι] (A : T.Sub ι) (B : K → T.Sub ι) (s : Finset K) :
    T.rel A (s.inf B) ≤ ∑ j ∈ s, T.rel A (B j) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.inf_empty, Finset.sum_empty, ← T.rel_inf A ⊤, inf_top_eq, ArithmeticProofFramework.RelAddEdistTheory.relEqZero_2]
  · intro j s hj ih
    rw [Finset.inf_insert, Finset.sum_insert hj]
    calc T.rel A (B j ⊓ s.inf B) ≤ T.rel A (A ⊓ B j) + T.rel (A ⊓ B j) (B j ⊓ s.inf B) :=
          ArithmeticProofFramework.RelAddEdistTheory.relBound_2 _ _ _ _
      _ ≤ T.rel A (B j) + T.rel A (s.inf B) := by
          gcongr
          · rw [T.rel_inf]
          · have h := ArithmeticProofFramework.RelAddEdistTheory.relBound_7 _ A (s.inf B) (B j)
            rwa [inf_comm (s.inf B)] at h
      _ ≤ T.rel A (B j) + ∑ i ∈ s, T.rel A (B i) := by gcongr

theorem relLeDist {T : ClosedSubmoduleSystem} {ι : Type} [Fintype ι] {n : T.Sub Unit} (hn : n ∈ T.L Unit)
    (e : Matrix Unit ι ℤ) {Γ Γ' : T.Sub ι} (hLe_67 : Γ' ≤ Γ) {s : ℝ} (hs : 0 ≤ s)
    (he : Γ' ≤ (T.scale s n).comap e) :
    T.rel (Γ.map e) (T.scale s n) + T.rel Γ' ((T.scale (2 * s) n).comap e) ≤ T.rel (Γ.map e) (T.scale (2 * s) n) := by
  have hnCImpl : n ∈ T.C Unit := T.L_le_C Unit hn
  have hle : T.scale (2 * s) n ≤ T.scale s n := ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by linarith) hnCImpl
  have haddImpl := T.rel_add (A := Γ.map e) (B := Γ.map e ⊓ T.scale s n) (C := Γ.map e ⊓ T.scale (2 * s) n)
    (inf_le_inf_left _ hle) inf_le_left
  have k1Impl : T.rel (Γ.map e ⊓ T.scale s n) (Γ.map e ⊓ T.scale (2 * s) n) =
      T.rel (Γ.map e ⊓ T.scale s n) (T.scale (2 * s) n) := by
    rw [← T.rel_inf (Γ.map e ⊓ T.scale s n) (T.scale (2 * s) n), inf_assoc, inf_eq_right.2 hle]
  rw [T.rel_inf, T.rel_inf, k1Impl] at haddImpl
  rw [haddImpl, ← ArithmeticProofFramework.RelAddEdistTheory.relIdentity_6]
  gcongr
  exact ArithmeticProofFramework.RelAddEdistTheory.relBound_3 _ (le_inf (SubmoduleSystem.Sub.monoIdentity e hLe_67) (SubmoduleSystem.Sub.comapSubmoduleIff.2 he)) _

theorem sumLeMul_8 {P : ℕ} (hP : P.Prime) (isIntegralInProof_181 : T.SubmoduleSystemSubCondition P) (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hNLtE : n ≤ T.scale (-E) T.o) (G : IsLocalRingIdealCondition M) (v : ℤ) (J k : ℕ) {s : ℝ}
    (hw : (padicValNat P (factorialInProof_97 P J) : ℝ) ≤ s) :
    ∑ j : Fin J, (rankLeMinpoly b n E G (k + J) (v + P * (j : ℕ)) (2 * s) - rankLeMinpoly b n E G (k + J) (v + P * (j : ℕ)) s) ≤
      s * G.dg := by
  classical
  have hw0 : (0 : ℝ) ≤ (padicValNat P (factorialInProof_97 P J) : ℝ) := Nat.cast_nonneg _
  have hs : 0 ≤ s := hw0.trans hw
  have hnCImpl : n ∈ T.C Unit := T.L_le_C Unit hn
  have hClosedIdentity_7 : n.pow (Fin J) ∈ T.C (Fin J) := ClosedSubmoduleSystem.comapLinearMap hnCImpl
  have hClosedIdentity_6 : n.pow (Fin J) ∈ T.L (Fin J) := ClosedSubmoduleSystem.subUnivIdentityMem hn
  set Γ := aevalEqRange b n E (G.S (k + J)) with antidiagonalTupleInProof_8
  have hΓ : Γ ∈ T.C (Fin (k + J)) := infMemMem b hn _
  have hSupportHouseEqBy_3 : Γ ≤ n.pow (Fin (k + J)) := inf_le_left
  set V := matrixInProof_417 v P J J with hVdef
  set EvalDegreeCondition := matrixInProof_330 (elimSplit v P J) J (k + J) with matrixElimSplit
  have hVolumeBound : matrixInProof_417 v P J (k + J) = V * EvalDegreeCondition := matrixIdentity_810 v P J k
  set Ps := T.scale s (n.pow (Fin J)) with insertImage
  set BinaryPolynomialImpl := T.scale (2 * s) (n.pow (Fin J)) with binaryPolynomial_63
  have hRel_2 : Ps ∈ T.C (Fin J) := T.scale_mem_C _ _ hClosedIdentity_7
  have hBinaryPolynomialIdentity_2 : BinaryPolynomialImpl ∈ T.C (Fin J) := T.scale_mem_C _ _ hClosedIdentity_7
  have hScEqLeTrans_4 : Ps = (T.scale s n).pow (Fin J) := ClosedSubmoduleSystem.univIdentitySupIdentityEq s hnCImpl
  have hGoodIdentity : BinaryPolynomialImpl = (T.scale (2 * s) n).pow (Fin J) := ClosedSubmoduleSystem.univIdentitySupIdentityEq (2 * s) hnCImpl
  set Γ' := Γ ⊓ Ps.comap (matrixInProof_417 v P J (k + J)) with comapSubmoduleMatrix_3
  set R := Γ.map EvalDegreeCondition with hSubmoduleConditionEqMaxSubmodule
  have hR : R ∈ T.C (Fin J) := T.map_mem_C EvalDegreeCondition Γ hΓ
  have idealAbsNorm_16 : R ≤ n.pow (Fin J) := (SubmoduleSystem.Sub.monoIdentity EvalDegreeCondition hSupportHouseEqBy_3).trans (SubmoduleSystem.Sub.arithmeticActionSumMemLe EvalDegreeCondition n)
  set B := n.pow (Fin J) ⊓ Ps.comap V with hBdefImpl
  have hB : B ∈ T.C (Fin J) := T.inf_comap_mem_C V _ hClosedIdentity_7 Ps hRel_2
  have hAlgebraMapMemO : R ⊓ B ∈ T.C (Fin J) := (T.C (Fin J)).inf_mem hR hB
  have hLeInfIdentity_2 : Ps ≤ B := le_inf (T.scale_le s hs _ hClosedIdentity_7)
    (SubmoduleSystem.Sub.comapSubmoduleIff.1 (by rw [hScEqLeTrans_4]; exact SubmoduleSystem.Sub.arithmeticActionSumMemLe V _))
  have hfin : T.rel (R ⊓ n.pow (Fin J)) B ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ArithmeticProofFramework.ZeroNeTopSupMemTheory.relDistinct hClosedIdentity_7 (ClosedSubmoduleSystem.hSTendstoMem s hClosedIdentity_6)) ?_
    exact ArithmeticProofFramework.RelAddEdistTheory.relBound_11 _ inf_le_right hLeInfIdentity_2
  set X := (R ⊓ B) ⊓ BinaryPolynomialImpl.comap V with hAlgebraMapEqEval
  have hXC : X ∈ T.C (Fin J) := T.inf_comap_mem_C V _ hAlgebraMapMemO BinaryPolynomialImpl hBinaryPolynomialIdentity_2
  have hByIdentity_820 : X ≤ Ps := by
    obtain ⟨L, hL⟩ := matrixEqFactorial_2 v hP.pos J
    have hc : ((factorialInProof_97 P J : ℕ) : ℤ) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      exact mul_ne_zero (pow_ne_zero _ hP.ne_zero) (Nat.factorial_ne_zero _)
    have h1 : X.map (((factorialInProof_97 P J : ℕ) : ℤ) • (1 : Matrix (Fin J) (Fin J) ℤ)) ≤ BinaryPolynomialImpl := by
      rw [← hL, ← SubmoduleSystem.Sub.hIdentity]
      refine (SubmoduleSystem.Sub.monoIdentity L (SubmoduleSystem.Sub.comapSubmoduleIff.2 inf_le_right)).trans ?_
      rw [hGoodIdentity]
      exact SubmoduleSystem.Sub.arithmeticActionSumMemLe L _
    rw [isIntegralInProof_181 X hXC _ hc] at h1
    have hvImpl : padicValInt P ((factorialInProof_97 P J : ℕ) : ℤ) = padicValNat P (factorialInProof_97 P J) :=
      padicValInt.of_nat
    rw [hvImpl] at h1
    have e2 : BinaryPolynomialImpl = T.scale (padicValNat P (factorialInProof_97 P J) : ℝ)
        (T.scale (2 * s - padicValNat P (factorialInProof_97 P J)) (n.pow (Fin J))) := by
      rw [binaryPolynomial_63, ← ClosedSubmoduleSystem.singleEqMul _ _ hClosedIdentity_7]
      congr 1
      ring
    rw [e2, ClosedSubmoduleSystem.monotoneInProof _ hXC (T.scale_mem_C _ _ hClosedIdentity_7)] at h1
    exact h1.trans (ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by linarith) hClosedIdentity_7)
  set ev : Fin J → Matrix Unit (Fin (k + J)) ℤ := fun j => monomialRow ((v + (P : ℤ) * (j : ℕ), 1) : ℤ × ℤ) (k + J)
    with mvPolynomialEval_51
  have hsum : T.rel R Ps ≤ ∑ j : Fin J, T.rel Γ' ((T.scale (2 * s) n).comap (ev j)) := by
    have hmapImpl : Γ'.map EvalDegreeCondition = R ⊓ B := by
      rw [comapSubmoduleMatrix_3, hVolumeBound, ← SubmoduleSystem.Sub.comapEqV, SubmoduleSystem.Sub.comapSubmoduleIdentity_2, hBdefImpl, ← inf_assoc, inf_eq_left.2 idealAbsNorm_16]
    have hBinaryPolynomialIdentity_3 : T.scale s B = Ps ⊓ BinaryPolynomialImpl.comap V := by
      rw [hBdefImpl, ClosedSubmoduleSystem.comapSubmoduleIdentity_8 s V hClosedIdentity_7 hRel_2, insertImage, binaryPolynomial_63, ← ClosedSubmoduleSystem.singleEqMul _ _ hClosedIdentity_7, two_mul]
    calc T.rel R Ps = T.rel (R ⊓ n.pow (Fin J)) (T.scale s (n.pow (Fin J))) := by rw [inf_eq_left.2 idealAbsNorm_16]
      _ ≤ T.rel (R ⊓ B) (T.scale s B) := relBound_71 hR hB hClosedIdentity_7 inf_le_left hfin    hs
      _ = T.rel (R ⊓ B) (BinaryPolynomialImpl.comap V) := by
          refine ArithmeticProofFramework.RelAddEdistTheory.relIdentity_3 _ ?_
          rw [hBinaryPolynomialIdentity_3]
          exact le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_right))
            (le_inf inf_le_left (le_inf hByIdentity_820 inf_le_right))
      _ = T.rel Γ' ((BinaryPolynomialImpl.comap V).comap EvalDegreeCondition) := by rw [← hmapImpl, ArithmeticProofFramework.RelAddEdistTheory.relIdentity_6]
      _ = T.rel Γ' (BinaryPolynomialImpl.comap (matrixInProof_417 v P J (k + J))) := by rw [SubmoduleSystem.Sub.comapEqV, hVolumeBound]
      _ ≤ T.rel Γ' (Finset.univ.inf fun j => (T.scale (2 * s) n).comap (ev j)) := by
          refine ArithmeticProofFramework.RelAddEdistTheory.relBound _ _ ?_
          rw [hGoodIdentity]
          exact aLeComapSubmodule_2 _ v P J (k + J) _ (fun j => Finset.inf_le (Finset.mem_univ   j))
      _ ≤ ∑ j : Fin J, T.rel Γ' ((T.scale (2 * s) n).comap (ev j)) := relBound_89 _ _ _
  have hstepImpl : ∀ j : Fin J, T.rel (Γ.map (ev j)) (T.scale s n) + T.rel Γ' ((T.scale (2 * s) n).comap (ev j)) ≤
      T.rel (Γ.map (ev j)) (T.scale (2 * s) n) := fun j =>
    relLeDist hn (ev j) inf_le_left hs
      (inf_le_right.trans (by rw [hScEqLeTrans_4]; exact comapSubmoduleBound_12 _ v P J (k + J) j))
  have hRelNeTop : ∀ j : Fin J, ∀ t : ℝ, T.rel (Γ.map (ev j)) (T.scale t n) ≠ ⊤ := fun j t =>
    ArithmeticProofFramework.ZeroNeTopSupMemTheory.relDistinct (T.map_mem_C _ _ hΓ) (ClosedSubmoduleSystem.hSTendstoMem t hn)
  have hFiniteDimensionalEqBy : ∀ j : Fin J, T.rel Γ' ((T.scale (2 * s) n).comap (ev j)) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top (hRelNeTop j (2 * s)) (le_trans le_add_self (hstepImpl j))
  have hRealEqTrue : ∀ j : Fin J, (T.rel (Γ.map (ev j)) (T.scale s n)).toReal +
      (T.rel Γ' ((T.scale (2 * s) n).comap (ev j))).toReal ≤ (T.rel (Γ.map (ev j)) (T.scale (2 * s) n)).toReal := by
    intro j
    rw [← ENNReal.toReal_add (hRelNeTop j s) (hFiniteDimensionalEqBy j)]
    exact ENNReal.toReal_mono (hRelNeTop j _) (hstepImpl j)
  have hMinEqCard : (T.rel R Ps).toReal ≤ ∑ j : Fin J, (T.rel Γ' ((T.scale (2 * s) n).comap (ev j))).toReal := by
    rw [← ENNReal.toReal_sum (fun j _ => hFiniteDimensionalEqBy j)]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 (fun j _ => hFiniteDimensionalEqBy j)) hsum
  have hrem := mulLeRel b hE hn hon hNLtE G v hP.pos J k hs
  have hptImpl : ∀ j : Fin J, rankLeMinpoly b n E G (k + J) (v + P * (j : ℕ)) (2 * s) - rankLeMinpoly b n E G (k + J) (v + P * (j : ℕ)) s ≤
      s * G.rk - (T.rel Γ' ((T.scale (2 * s) n).comap (ev j))).toReal := by
    intro j
    have h := hRealEqTrue j
    simp only [rankLeMinpoly, lam]
    rw [← antidiagonalTupleInProof_8]
    change _ - (T.rel (Γ.map (ev j)) (T.scale (2 * s) n)).toReal - (s * G.rk - (T.rel (Γ.map (ev j)) (T.scale s n)).toReal) ≤ _
    linarith
  calc ∑ j : Fin J, (rankLeMinpoly b n E G (k + J) (v + P * (j : ℕ)) (2 * s) - rankLeMinpoly b n E G (k + J) (v + P * (j : ℕ)) s)
      ≤ ∑ j : Fin J, (s * G.rk - (T.rel Γ' ((T.scale (2 * s) n).comap (ev j))).toReal) := Finset.sum_le_sum fun j _ => hptImpl j
    _ = J * (s * G.rk) - ∑ j : Fin J, (T.rel Γ' ((T.scale (2 * s) n).comap (ev j))).toReal := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ s * G.dg := by
        have : s * (J * G.rk - G.dg) ≤ (T.rel R Ps).toReal := hrem
        nlinarith

end ZeroFreeHalfPlane.Field.BigOperatorsLamTheory
