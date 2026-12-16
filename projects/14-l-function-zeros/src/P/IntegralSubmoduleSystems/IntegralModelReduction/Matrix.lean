module

public import P.IntegralSubmoduleSystems.IntegralModelReduction.IntegralMatricesOverCommRings
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Shift
public import P.IntegralSubmoduleSystems.IntegralModelReduction.AddBound
public import P.IntegralSubmoduleSystems.IntegralModelReduction.RelIdentity
public import P.IntegralSubmoduleSystems.IntegralModelReduction.MatrixAddApplyLe
public import P.IntegralSubmoduleSystems.IntegralModelReduction.SubgroupEquivProd
public import P.IntegralSubmoduleSystems.IntegralModelReduction.ComapMatrixEq

@[expose] public section

noncomputable section
open Polynomial
namespace ZeroFreeHalfPlane.Field.PairCondition
open ArithmeticProofFramework
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PairCondition 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem powEqMul_108 {a : O} (ha : a ≠ 0) : ∀ k : ℕ, B.val (a ^ k) = k * B.val a
  | 0 => by
    have h := B.algebraMapInProof_2 (a := 1) (b := 1) one_ne_zero one_ne_zero
    simp only [mul_one] at h
    simp only [pow_zero, zero_mul]
    omega
  | k + 1 => by
    rw [pow_succ, B.algebraMapInProof_2 (pow_ne_zero k ha) ha, powEqMul_108 ha k]
    ring

theorem matrixEqBot_10 (S : B.T.Sub ι) : B.optionEquivLeftEqAeval_3 (0 : Matrix κ ι O) S = ⊥ := by
  show B.iso κ _ = ⊥
  rw [SubmoduleSystem.Sub.matrixEqBot, map_bot]

open Classical in
def matrixInProof_893 {R : Type} [CommRing R] {J : Type} (j : J) : Matrix Unit J R :=
  fun _ i => if i = j then 1 else 0

omit [CharZero 𝔽] [IsDomain O] in
theorem toFInProof_7 {n : ℕ} (j : Fin n) : toF (𝔽 := 𝔽) (matrixInProof_893 (R := O) j) = matrixInProof_893 j := by
  ext k i
  simp only [toF, Matrix.map_apply, matrixInProof_893]
  split_ifs <;> simp

omit [CharZero 𝔽] [IsDomain O] in
theorem toFInProof_9 (n : ℕ) : toF (𝔽 := 𝔽) (BinaryForms.polyMulMatrix (X : O[X]) n n) = BinaryForms.polyMulMatrix (X : 𝔽[X]) n n := by
  ext r i
  simp only [toF, Matrix.map_apply, BinaryForms.polyMulMatrix, ← pow_succ', Polynomial.coeff_X_pow]
  split_ifs <;> simp

theorem supportMonomialEqMatrix (a : O) (n : ℕ) : BinaryForms.monomialRow (a, 1) n =
    ∑ j : Fin n, a ^ (j : ℕ) • (matrixInProof_893 j : Matrix Unit (Fin n) O) := by
  ext k i
  rw [Matrix.sum_apply, Finset.sum_eq_single i]
  · simp [matrixInProof_893, BinaryForms.monomialRow]
  · intro b _ hb
    simp [matrixInProof_893, Ne.symm hb]
  · simp

theorem supportMonomialLeN {a : O} (ha : a ≠ 0) {n : ℕ} {U : ℕ → M.Sub Unit} {N : B.T.Sub Unit}
    (hN : ∀ i : ℕ, B.T.scale ((i * B.val a : ℕ) : ℝ) (B.grpOver (U i)) ≤ N) {Y : B.T.Sub (Fin n)}
    (hY : ∀ j : Fin n, B.optionEquivLeftEqAeval_3 (matrixInProof_893 j) Y ≤ B.grpOver (U j)) : B.optionEquivLeftEqAeval_3 (BinaryForms.monomialRow (a, 1) n) Y ≤ N := by
  classical
  rw [supportMonomialEqMatrix]
  refine Finset.sum_induction _ (fun t => B.optionEquivLeftEqAeval_3 t Y ≤ N) ?_ ?_ ?_
  · intro t t' h h'
    exact (B.addBound_224 t t' Y).trans (sup_le h h')
  · rw [matrixEqBot_10]
    exact bot_le
  · intro j _
    have hmul : B.optionEquivLeftEqAeval_3 (a ^ (j : ℕ) • (matrixInProof_893 j : Matrix Unit (Fin n) O)) Y =
        B.optionEquivLeftEqAeval_3 (a ^ (j : ℕ) • (1 : Matrix Unit Unit O)) (B.optionEquivLeftEqAeval_3 (matrixInProof_893 j) Y) := by
      rw [B.xIdentity_19, Matrix.smul_mul, Matrix.one_mul]
    rw [hmul]
    calc _ ≤ B.optionEquivLeftEqAeval_3 (a ^ (j : ℕ) • (1 : Matrix Unit Unit O)) (B.grpOver (U j)) :=
          (B.galoisConnectionInProof _).monotone_l (hY j)
      _ = B.T.scale (B.val (a ^ (j : ℕ)) : ℝ) (B.grpOver (U j)) :=
          B.scalar _ (pow_ne_zero _ ha) _ (B.hGrpOverIdentity _).1.1
      _ ≤ N := by
          rw [B.powEqMul_108 ha]
          exact hN j

omit [IsDomain O] in
theorem powDvdSupportMonomial (a : O) (n : ℕ) (k : Unit) (i : Fin n) :
    a ^ n ∣ (BinaryForms.monomialRow (a, 1) n * (a • (1 : Matrix (Fin n) (Fin n) O) - BinaryForms.polyMulMatrix (X : O[X]) n n)) k i -
      (0 : Matrix Unit (Fin n) O) k i := by
  have hs : (BinaryForms.monomialRow (a, 1) n * BinaryForms.polyMulMatrix (X : O[X]) n n) k i =
      ∑ r : Fin n, if (r : ℕ) = i + 1 then a ^ (r : ℕ) else 0 := by
    simp only [Matrix.mul_apply, BinaryForms.monomialRow, BinaryForms.polyMulMatrix, ← pow_succ', Polynomial.coeff_X_pow]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  rw [Matrix.mul_sub, Matrix.sub_apply, hs, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply]
  simp only [BinaryForms.monomialRow, one_pow, mul_one, smul_eq_mul, Matrix.zero_apply, sub_zero]
  by_cases h : (i : ℕ) + 1 < n
  · rw [Finset.sum_eq_single (⟨(i : ℕ) + 1, h⟩ : Fin n)
      (fun b _ hb => by
        split_ifs with h'
        · exact absurd (Fin.ext h') hb
        · rfl) (fun h' => absurd (Finset.mem_univ _) h')]
    simp only [ite_true, pow_succ]
    rw [mul_comm, sub_self]
    exact dvd_zero _
  · rw [Finset.sum_eq_zero fun r _ => by
      split_ifs with h'
      · omega
      · rfl]
    have hn : a ^ n = a * a ^ (i : ℕ) := (congrArg (fun m => a ^ m) (by omega : n = (i : ℕ) + 1)).trans (pow_succ' a _)
    rw [sub_zero, hn]

theorem grpOverBound_20 {a : O} (ha : a ≠ 0) {n : ℕ} {U : ℕ → M.Sub Unit} (top : U n = ⊤)
    {N : B.T.Sub Unit} (hN : ∀ i : ℕ, B.T.scale ((i * B.val a : ℕ) : ℝ) (B.grpOver (U i)) ≤ N)
    {H : M.Sub (Fin n)} (hsh : H.map (BinaryForms.polyMulMatrix (X : 𝔽[X]) n n) ≤ H) (i : ℕ) :
    B.T.scale (B.val a : ℝ) (B.grpOver (H ⊓ BinaryForms.piSubspace fun j : Fin n => U (j + (i + 1)))) ≤
      B.grpOver (H ⊓ BinaryForms.piSubspace fun j : Fin n => U (j + i)) ⊔ B.isRelPrimeBind (BinaryForms.monomialRow (a, 1) n) N := by
  classical
  have hS := (B.hGrpOverIdentity (H ⊓ BinaryForms.piSubspace fun j : Fin n => U (j + (i + 1)))).1
  have hscImpl : B.optionEquivLeftEqAeval_3 (a • (1 : Matrix (Fin n) (Fin n) O)) (B.grpOver (H ⊓ BinaryForms.piSubspace fun j : Fin n => U (j + (i + 1))))
      = B.T.scale (B.val a : ℝ) (B.grpOver (H ⊓ BinaryForms.piSubspace fun j : Fin n => U (j + (i + 1)))) := B.scalar a ha _ hS.1
  rw [← hscImpl]
  have hsplit : a • (1 : Matrix (Fin n) (Fin n) O) = BinaryForms.polyMulMatrix (X : O[X]) n n +
      (a • (1 : Matrix (Fin n) (Fin n) O) - BinaryForms.polyMulMatrix (X : O[X]) n n) := by abel
  rw [hsplit]
  refine (B.addBound_224 _ _ _).trans (sup_le_sup ?_ ?_)
  · refine le_trans (B.toLinearMapIdentity _ _) (B.grpOver.monotone ?_)
    rw [toFInProof_9]
    refine le_inf ((SubmoduleSystem.Sub.monoIdentity _ inf_le_left).trans hsh) ?_
    exact (SubmoduleSystem.Sub.monoIdentity _ inf_le_right).trans (PadicValIntPureTheory.addBound_108 U n i)
  · refine (B.galoisConnectionInProof (BinaryForms.monomialRow (a, 1) n)).le_u ?_
    rw [B.xIdentity_19]
    refine (B.matrixAddApplyLe (pow_ne_zero n ha) (powDvdSupportMonomial a n) hS.1 hS.2.1).trans ?_
    rw [matrixEqBot_10, bot_sup_eq, B.powEqMul_108 ha, ← B.subIdentity_2, ← top]
    exact hN n

theorem relLeENNReal_3 {a : O} (ha : a ≠ 0) {n : ℕ} {U : ℕ → M.Sub Unit} (mono : Monotone U) (top : U n = ⊤)
    {N : B.T.Sub Unit} (hN : ∀ i : ℕ, B.T.scale ((i * B.val a : ℕ) : ℝ) (B.grpOver (U i)) ≤ N)
    {H : M.Sub (Fin n)} (hsh : H.map (BinaryForms.polyMulMatrix (X : 𝔽[X]) n n) ≤ H) :
    B.T.rel (B.optionEquivLeftEqAeval_3 (BinaryForms.monomialRow (a, 1) n) (B.grpOver H)) N +
      ENNReal.ofReal (B.val a * FiniteMassSubmoduleSystem.rank (H ⊓ BinaryForms.piSubspace fun j : Fin n => U j)) ≤
      ENNReal.ofReal (B.val a * FiniteMassSubmoduleSystem.rank H) := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : ℕ → M.Sub (Fin n), ∀ i, F i = H ⊓ BinaryForms.piSubspace fun j : Fin n => U (j + i) :=
    ⟨_, fun _ => rfl⟩
  have pure : ∀ i, B.T.IsPure (B.grpOver (F i)) := fun i => (B.hGrpOverIdentity _).1
  have mono' : ∀ i, B.grpOver (F i) ≤ B.grpOver (F (i + 1)) := fun i => by
    rw [hF, hF]
    exact B.grpOver.monotone (inf_le_inf_left _ (BinaryForms.subTopUniqueLe fun j => mono (by omega)))
  have h₀ : B.grpOver (F 0) ≤ B.isRelPrimeBind (BinaryForms.monomialRow (a, 1) n) N := by
    refine (B.galoisConnectionInProof _).le_u (B.supportMonomialLeN ha hN fun j => (B.galoisConnectionInProof _).l_le ?_)
    have hle : F 0 ≤ ⊤ ⊓ (U j).comap (toF (matrixInProof_893 (R := O) j)) := by
      rw [toFInProof_7, top_inf_eq, hF]
      refine inf_le_right.trans ?_
      simp only [BinaryForms.piSubspace, add_zero]
      exact iInf_le (fun j' : Fin n => (U j').comap (matrixInProof_893 (R := 𝔽) j')) j
    exact (B.grpOver.monotone hle).trans ((B.grpOverIdentity _ _ _).le.trans inf_le_right)
  have step : ∀ i, B.T.scale (B.val a : ℝ) (B.grpOver (F (i + 1))) ≤ B.grpOver (F i) ⊔ B.isRelPrimeBind (BinaryForms.monomialRow (a, 1) n) N :=
    fun i => by
      rw [hF, hF]
      exact B.grpOverBound_20 ha top hN hsh i
  have hc := PadicValIntPureTheory.relLeENNReal_4 pure mono' h₀ (Nat.cast_nonneg _) step n
  have hFn : F n = H := by
    rw [hF]
    have hU : (fun j : Fin n => U (j + n)) = fun _ => ⊤ :=
      funext fun j => top_le_iff.mp (by rw [← top]; exact mono (by omega))
    rw [hU, BinaryForms.subEqTop, inf_top_eq]
  have hF0 : F 0 = H ⊓ BinaryForms.piSubspace fun j : Fin n => U j := by simp [hF]
  rw [hFn, hF0, (B.hGrpOverIdentity _).2, (B.hGrpOverIdentity _).2] at hc
  have e : B.T.rel (B.optionEquivLeftEqAeval_3 (BinaryForms.monomialRow (a, 1) n) (B.grpOver H)) N =
      B.T.rel (B.grpOver H) (B.isRelPrimeBind (BinaryForms.monomialRow (a, 1) n) N) := by
    rw [← B.relIdentity_84]
    exact (MeasuredSubmoduleSystem.relIdentity _ _ _).symm
  rw [e]
  exact hc

end ZeroFreeHalfPlane.Field.PairCondition
