module
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.SubFib
public import P.IntegralSubmoduleSystems.IntegralModelReduction.IntegralMatricesOverCommRings
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SatTendstoAtTopCiSup

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroFreeHalfPlane.Field.BigOperatorsLamTheory
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms

def matrixInProof_834 {A : Type} [CommRing A] (a : A) (N : ℕ) : Matrix (Fin N) (Fin (N + 1)) A :=
  fun j k => if (j : ℕ) < k then a ^ ((k : ℕ) - j - 1) else 0
def matrixInProof_787 {A : Type} [CommRing A] (a : A) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) A :=
  fun i k => if (i : ℕ) = 0 then a ^ (k : ℕ) else 0

theorem matrixEqOne_138 {A : Type} [CommRing A] (a : A) (N : ℕ) :
    linearMulMatrix (1 : A) (-a) N * matrixInProof_834 a N + matrixInProof_787 a N = 1 := by
  ext ⟨i, hi⟩ ⟨k, hk⟩
  simp only [Matrix.add_apply, Matrix.mul_apply, linearMulMatrix, matrixInProof_834, matrixInProof_787, Matrix.one_apply, add_mul,
    Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Fin.mk.injEq]
  rw [Fin.sum_univ_eq_sum_range (fun n => if i = n + 1 then (if n < k then a ^ (k - n - 1) else 0) else 0),
    Fin.sum_univ_eq_sum_range (fun n => if i = n then -a * (if n < k then a ^ (k - n - 1) else 0) else 0)]
  rcases i with _ | m
  · simp only [Finset.sum_ite_eq, Finset.mem_range]
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
      simp [show 0 < N by omega, pow_succ]
      ring
  · simp only [Nat.add_right_cancel_iff, Finset.sum_ite_eq, Finset.mem_range, Nat.add_one_ne_zero, ite_false,
      add_zero]
    rcases lt_trichotomy (m + 1) k with h | h | h
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [show m + 1 + t + 1 - m - 1 = t + 1 by omega, show m + 1 + t + 1 - (m + 1) - 1 = t by omega]
      simp [show m < N by omega, show m + 1 < N by omega, show m < m + 1 + t + 1 by omega,
        pow_succ]
      split_ifs with hh
      · omega
      · ring
    · subst h
      simp [show m < N by omega]
    · simp [show ¬ m < k by omega, show ¬ m + 1 < k by omega, show m + 1 ≠ k by omega]

theorem addIdentity_258 {A : Type} [CommRing A] (a : A) (N : ℕ) :
    monomialRow (a, 1) (N + 1) * linearMulMatrix (1 : A) (-a) N = 0 := by
  ext i j
  simp only [Matrix.mul_apply, linearMulMatrix, monomialRow, one_pow, mul_one, mul_add, mul_ite, mul_zero,
    Finset.sum_add_distrib, Matrix.zero_apply]
  rw [Fin.sum_univ_eq_sum_range (fun n => if n = (j:ℕ)+1 then a ^ n else 0),
    Fin.sum_univ_eq_sum_range (fun n => if n = (j:ℕ) then a ^ n * -a else 0)]
  have := j.isLt
  simp only [Finset.sum_ite_eq', Finset.mem_range, show (j : ℕ) + 1 < N + 1 by omega,
    show (j : ℕ) < N + 1 by omega, ite_true]
  ring

theorem arithmeticActionEqZero_6 {A : Type} [CommRing A] {W : Type} [AddCommGroup W] [Module A W] (a : A) (N : ℕ)
    (x : Fin (N + 1) → W) (hx : arithmeticAction W (monomialRow (a, 1) (N + 1)) x = 0) : arithmeticAction W (matrixInProof_787 a N) x = 0 := by
  funext i
  rw [arithmeticActionEqSum, Pi.zero_apply]
  have h := congrFun hx ()
  rw [arithmeticActionEqSum, Pi.zero_apply] at h
  by_cases hi : (i : ℕ) = 0
  · simpa [matrixInProof_787, monomialRow, hi] using h
  · simp [matrixInProof_787, hi]

theorem castRingHomEq {𝔽 : Type} [Field 𝔽] (u : ℤ) (N : ℕ) :
    intMatrixCast 𝔽 (monomialRow ((u, 1) : ℤ × ℤ) N) = monomialRow ((u : 𝔽), 1) N := by
  ext _ i
  simp [intMatrixCast, monomialRow]

theorem castRingHomEq_4 {𝔽 : Type} [Field 𝔽] (u : ℤ) (N : ℕ) :
    intMatrixCast 𝔽 (linearMulMatrix (1 : ℤ) (-u) N) = linearMulMatrix (1 : 𝔽) (-(u : 𝔽)) N := by
  ext i j
  simp only [intMatrixCast, linearMulMatrix, Matrix.map_apply]
  split_ifs <;> simp

theorem addBound_601 {𝔽 : Type} [Field 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽} (𝔟 : SaturatedFamily M) (N : ℕ) :
    FiniteMassSubmoduleSystem.rank (𝔟.b (N + 1)) - FiniteMassSubmoduleSystem.rank (𝔟.b N) ≤ 𝔟.rank := by
  have hp : ((0 : 𝔽), (1 : 𝔽)) ≠ 0 := by simp [Prod.ext_iff]
  have hmono : Monotone fun e : ℕ => FiniteMassSubmoduleSystem.rank (𝔟.b (e + 1)) - FiniteMassSubmoduleSystem.rank (𝔟.b e) := by
    intro m n hmn
    simp only [← SaturatedFamily.satAddSubCancelRight 𝔟 hp]
    exact FiniteMassSubmoduleSystem.strictMono_rank.monotone (SaturatedFamily.depMemFinsupp_2 𝔟 hp (Nat.succ_le_succ hmn))
  exact hmono.ge_of_tendsto 𝔟.tendstoGtAtTop_21 N

theorem valueNonpos_28 {𝔽 : Type} [Field 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽} (𝔟 : SaturatedFamily M) : FiniteMassSubmoduleSystem.rank (𝔟.b 0) ≤ 0 := by
  have h := FiniteMassSubmoduleSystem.strictMono_rank.monotone (le_top : 𝔟.b 0 ≤ ⊤)
  rw [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass] at h
  simpa using h

theorem mulBoundInProof_385 {𝔽 : Type} [Field 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽} (𝔟 : SaturatedFamily M) (N : ℕ) :
    FiniteMassSubmoduleSystem.rank (𝔟.b N) ≤ N * 𝔟.rank := by
  induction N with
  | zero => simpa using valueNonpos_28 𝔟
  | succ n ih =>
    have h := addBound_601 𝔟 n
    push_cast
    linarith

theorem mulBoundInProof_368 {𝔽 : Type} [Field 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽} (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) (N : ℕ) :
    N * 𝔟.rank - 𝔟.degree ≤ FiniteMassSubmoduleSystem.rank (𝔟.b N) := by
  have h1 : (N : ℝ) * 𝔟.rank - FiniteMassSubmoduleSystem.rank (𝔟.b N) ≤ 𝔟.degree := le_ciSup h N
  linarith

theorem subEqMatrix_3 {𝔽 : Type} [Field 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽} (𝔟 : SaturatedFamily M) (N : ℕ) (u : ℤ) :
    𝔟.b (N + 1) ⊓ (⊥ : M.Sub Unit).comap (intMatrixCast 𝔽 (monomialRow ((u, 1) : ℤ × ℤ) (N + 1))) =
      (𝔟.b N).map (intMatrixCast 𝔽 (linearMulMatrix (1 : ℤ) (-u) N)) := by
  rw [castRingHomEq, castRingHomEq_4]
  apply le_antisymm
  · rw [SubmoduleSystem.Sub.iffIffConst]
    intro x hx
    have hx2 : x ∈ (𝔟.b (N + 1)).1 ⊓ ((⊥ : M.Sub Unit).comap (monomialRow ((u : 𝔽), 1) (N + 1))).1 := by
      rw [← SubmoduleSystem.Sub.subMatrixEq]
      exact hx
    obtain ⟨hxS, hPowEqRpowNonneg_9⟩ := Submodule.mem_inf.mp hx2
    have hxe := SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.mp hPowEqRpowNonneg_9
    rw [SubmoduleSystem.Sub.subEqBot_3, Submodule.mem_bot] at hxe
    have hsatImpl := 𝔟.sat 1 (-(u : 𝔽)) N (by simp [Prod.ext_iff])
    have key : arithmeticAction M.W (linearMulMatrix (1 : 𝔽) (-(u : 𝔽)) N * matrixInProof_834 (u : 𝔽) N + matrixInProof_787 (u : 𝔽) N) x = x := by
      rw [matrixEqOne_138]
      simp
    rw [arithmeticActionIdentity_26, LinearMap.add_apply, arithmeticActionEqZero_6 _ _ x hxe, add_zero, ← arithmeticActionIdentity_4] at key
    refine SubmoduleSystem.Sub.specIffTop.mpr ⟨_, ?_, key⟩
    rw [← hsatImpl]
    refine SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.mpr ?_
    rw [key]
    exact hxS
  · refine le_inf (𝔟.sat.mul 1 (-(u : 𝔽)) N) ?_
    rw [SubmoduleSystem.Sub.comapSubmoduleIff, SubmoduleSystem.Sub.comapEqV, addIdentity_258, SubmoduleSystem.Sub.comapSubmoduleEqTop]
    exact le_top

theorem matrixBound_235 {𝔽 : Type} [Field 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽} (𝔟 : SaturatedFamily M) (N : ℕ) (u : ℤ) :
    (𝔟.b N).map (intMatrixCast 𝔽 (monomialRow ((u, 1) : ℤ × ℤ) N)) ≤ 𝔟.fiber ((u : 𝔽), 1) := by
  rw [castRingHomEq]
  exact le_iSup (fun e => (𝔟.b e).map (monomialRow ((u : 𝔽), 1) e)) N

theorem fibIdentity {𝔽 : Type} [Field 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽} (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) :
    ∃ G : IsLocalRingIdealCondition M, G.S = 𝔟.b ∧ (∀ u : ℤ, G.fib u = 𝔟.fiber ((u : 𝔽), 1)) ∧ G.rk = 𝔟.rank ∧ G.dg = 𝔟.degree :=
  ⟨{ S := 𝔟.b
     fib := fun u => 𝔟.fiber ((u : 𝔽), 1)
     rk := 𝔟.rank
     dg := 𝔟.degree
     logLePow := mulBoundInProof_385 𝔟
     hLiftBound := mulBoundInProof_368 𝔟 h
     hAddLeRk := addBound_601 𝔟
     valueEqZero_177 := subEqMatrix_3 𝔟
     evalLeUniv_2 := matrixBound_235 𝔟
     tendstoNhdsUniqueEq := fun _ => SaturatedFamily.tendstoNhdsUniqueEq 𝔟 (by simp [Prod.ext_iff]) }, rfl, fun _ => rfl, rfl, rfl⟩

theorem toFEqMatrix_5 {𝔽 O : Type} [Field 𝔽] [CommRing O] [Algebra O 𝔽] {ι κ : Type} (t : Matrix κ ι ℤ) :
    (toF (toidealMvPowerSeries t : Matrix κ ι O) : Matrix κ ι 𝔽) = intMatrixCast 𝔽 t := by
  ext i j
  simp [toF, toidealMvPowerSeries, intMatrixCast]

theorem subEqGrpOver {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    {M : FiniteMassSubmoduleSystem.{0} 𝔽} {P : Nat.Primes} {𝔓 : Ideal O} (B : ZeroFreeHalfPlane.Field.PairCondition 𝔽 O M P 𝔓) :
    ∃ ib : ClosedGrpOverSubData M B.T, ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), ib.grpOver S = B.grpOver S := by
  refine ⟨{ grpOver := B.grpOver, pure := B.hGrpOverIdentity, bot := ?_, directSumSubmodules := B.subInProof_17, comap := ?_, map := ?_ },
    fun _ _ _ => rfl⟩
  · intro ι _
    have h := B.hGrpOverIdentity (⊥ : M.Sub ι)
    rw [FiniteMassSubmoduleSystem.rank_bot] at h
    exact (ClosedSubmoduleSystem.IsPure.sIdentity_3 ClosedSubmoduleSystem.subEqZero_3.1 h.1 bot_le (by rw [h.2, ClosedSubmoduleSystem.subEqZero_3.2])).symm
  · intro ι κ _ _ t S S'
    have h := B.grpOverIdentity (toidealMvPowerSeries t) S S'
    rw [toFEqMatrix_5, B.matrixSub_5, OrderIso.apply_symm_apply] at h
    exact h
  · intro ι κ _ _ t S
    have h := B.toLinearMapIdentity (toidealMvPowerSeries t) S
    rw [toFEqMatrix_5, B.iso_map, OrderIso.apply_symm_apply] at h
    exact h

end ZeroFreeHalfPlane.Field.BigOperatorsLamTheory
