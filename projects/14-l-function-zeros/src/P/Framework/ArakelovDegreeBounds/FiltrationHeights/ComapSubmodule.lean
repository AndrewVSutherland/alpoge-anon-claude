module

public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.PowLeAdd
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound
import P.Framework.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace ResTrivTheory
open ArithmeticGaussianGeometry SubmoduleSystem.Sub Matrix
variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

section Sums
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem submoduleSystemEqCard (S T : M.Sub ι) :
    RealValuedLattice.rankDistance (SubmoduleSystem.Sub.pi fun _ : J => S : M.Sub (ι × J)) (SubmoduleSystem.Sub.pi fun _ : J => T) =
      Fintype.card J * RealValuedLattice.rankDistance S T := by
  simp only [RealValuedLattice.rankDistance, ← subIdentity_10, ← subIdentity_8, FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.submoduleSystemEqSum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring
theorem subIdentity_125 (S T : M.Sub κ) :
    RealValuedLattice.rankDistance ((⊤ : M.Sub ι).directSum S : M.Sub (ι ⊕ κ)) ((⊤ : M.Sub ι).directSum T) = RealValuedLattice.rankDistance S T := by
  simp only [RealValuedLattice.rankDistance, ← directSumSubmodulesIdentity_5, directSumSubmodulesIdentity_3, FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.rank_directSum, sup_idem, inf_idem]
  ring
end Sums

def logInProof (m n : ℕ) (N : ℝ) : ℝ := n * Real.log N + 2 * lamBinEntropy (m + n)

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {I : Nat.Primes → Type}

structure SubResPrimesWordData (S : A.M.Sub ι) (X : ∀ P, I P → (A.res P).M.Sub ι) (ε : Nat.Primes → ℝ) (β : ℝ) :
    Prop where
  word : A.IsStepGenerated S
  nonneg : ∀ P, 0 ≤ ε P
  sqrtLeAdd : ∀ s : Finset Nat.Primes, ∑ P ∈ s, ε P * Real.log P - d.deg S ≤ β
  isOpenMemTarget : ∀ P i, RealValuedLattice.rankDistance (A.red P S) (X P i) ≤ 2 * ε P

theorem degBoundInProof_12 {S : A.M.Sub ι} (hS : A.IsStepGenerated S) (t : Matrix κ ι ℤ) {N : ℝ} (hN : 1 ≤ N)
    (ht : StepLogCondition_2 (intMatrixCast ℚ t) N) (s : Finset Nat.Primes) :
    d.deg S + ∑ P ∈ s, A.localImageDefect P t S * Real.log P - logInProof (Fintype.card ι) (Fintype.card κ) N ≤
      d.deg (rationalImage t S) + d.deg (restrictedKernel t S) := by
  have integralIdentity := d.evalDistinctLeIntegralIdentity (CharZeroInjectiveCondition.triv A) t hS s (Finset.disjoint_empty_right _)
  simp only [d.trivEqDeg] at integralIdentity
  have law := d.logCardLe hS (zero_lt_one.trans_le hN) ht
  rw [d.integralIdentityIdentity_4 hS] at law
  have rank : FiniteMassSubmoduleSystem.rank (rationalImage t S) ≤ Fintype.card κ :=
    (FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe le_top).trans_eq (by rw [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.mass, mul_one])
  simp only [logInProof, mul_comm (A.localImageDefect _ _ _)]
  linarith [mul_le_mul_of_nonneg_right rank (Real.log_nonneg hN)]
namespace SubResPrimesWordData
variable {d} {S : A.M.Sub ι} {X : ∀ P, I P → (A.res P).M.Sub ι} {ε : Nat.Primes → ℝ} {β β' : ℝ}

theorem mono (h : SubResPrimesWordData d S X ε β) (le : β ≤ β') : SubResPrimesWordData d S X ε β' := by
  exact ⟨h.word, h.nonneg, fun s => (h.sqrtLeAdd s).trans le, h.isOpenMemTarget⟩
theorem congr {X' : ∀ P, I P → (A.res P).M.Sub ι} (h : SubResPrimesWordData d S X ε β)
    (eq : ∀ P i, X' P i = X P i) :
    SubResPrimesWordData d S X' ε β := by
  exact ⟨h.word, h.nonneg, h.sqrtLeAdd, fun P i => by rw [eq]; exact h.isOpenMemTarget P i⟩
theorem degBoundInProof_11 (h : SubResPrimesWordData d S X ε β) : -d.deg S ≤ β := by
  simpa using h.sqrtLeAdd ∅
theorem infinitePlaceLeLogHeight (h : SubResPrimesWordData d S X ε β) (s : Finset Nat.Primes) : ∑ P ∈ s, ε P * Real.log P ≤ β := by
  linarith [h.sqrtLeAdd s, d.nonpos S h.word]
theorem existsMatrixDiagonal (h : SubResPrimesWordData d S X ε β) (J : Type) [Fintype J] :
    SubResPrimesWordData d (SubmoduleSystem.Sub.pi fun _ : J => S : A.M.Sub (ι × J)) (fun P i => SubmoduleSystem.Sub.pi fun _ : J => X P i)
      (fun P => Fintype.card J * ε P) (Fintype.card J * β) := by
  have c0 : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
  refine ⟨submoduleSystemSub_3 fun _ => h.word, fun P => mul_nonneg c0 (h.nonneg P), fun s => ?_,
    fun P i => ?_⟩
  · simp only [d.subEqDeg fun _ => h.word, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_assoc, ← Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left (h.sqrtLeAdd s) c0]
  · rw [redEqSubmoduleSystem, submoduleSystemEqCard]
    nlinarith [mul_le_mul_of_nonneg_left (h.isOpenMemTarget P i) c0]
theorem subGtRes (h : SubResPrimesWordData d S X ε β) (κ : Type) [Fintype κ] :
    SubResPrimesWordData d (directSumSubspace (⊤ : A.M.Sub κ) S) (fun P i => (⊤ : (A.res P).M.Sub κ).directSum (X P i)) ε β := by
  refine ⟨submoduleSystemDirectSumSubmodules subInProof_24 h.word, h.nonneg, fun s => ?_, fun P i => ?_⟩
  · rw [d.directSum _ _ subInProof_24 h.word, d.degEqZero_2, zero_add]
    exact h.sqrtLeAdd s
  · simp only [directSumSubspace, A.red_directSum, redEqTop, subIdentity_125]
    exact h.isOpenMemTarget P i
variable (t : Matrix κ ι ℤ) {N : ℝ}

theorem evalDistinct (h : SubResPrimesWordData d S X ε β) (hN : 1 ≤ N) (ht : StepLogCondition_2 (intMatrixCast ℚ t) N) :
    SubResPrimesWordData d (rationalImage t S) (fun P i => (X P i).map (intMatrixCast _ t)) (fun P => ε P + A.localImageDefect P t S)
      (β + logInProof (Fintype.card ι) (Fintype.card κ) N) := by
  refine ⟨subInProof_16 _ h.word, fun P => add_nonneg (h.nonneg P) ENNReal.toReal_nonneg,
    fun s => ?_, fun P i => ?_⟩
  · simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.sqrtLeAdd s, degBoundInProof_12 d h.word t hN ht s, d.nonpos _ (subSubmoduleSystem t h.word)]
  · refine (le_add_of_nonneg_right (RealValuedLattice.valueNonneg_8 _ _)).trans ((redBound_5 P t S (X P i)
      (matrixDistinct P (d.summable t S h.word))).trans ?_)
    linarith [h.isOpenMemTarget P i]
theorem cardEqLinearMap (h : SubResPrimesWordData d S X ε β) (hN : 1 ≤ N) (ht : StepLogCondition_2 (intMatrixCast ℚ t) N) :
    SubResPrimesWordData d (restrictedKernel t S) (fun P i => X P i ⊓ comap (intMatrixCast _ t) ⊥) (fun P => ε P + A.localImageDefect P t S)
      (β + logInProof (Fintype.card ι) (Fintype.card κ) N) := by
  refine ⟨subSubmoduleSystem t h.word, fun P => add_nonneg (h.nonneg P) ENNReal.toReal_nonneg,
    fun s => ?_, fun P i => ?_⟩
  · simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.sqrtLeAdd s, degBoundInProof_12 d h.word t hN ht s, d.nonpos _ (subInProof_16 (intMatrixCast ℚ t) h.word)]
  · refine (le_add_of_nonneg_left (RealValuedLattice.valueNonneg_8 _ _)).trans ((redBound_5 P t S (X P i)
      (matrixDistinct P (d.summable t S h.word))).trans ?_)
    linarith [h.isOpenMemTarget P i]
private theorem matrixEqFromCols_2 (R : Type) [CommRing R] [DecidableEq κ] :
    intMatrixCast R (fromCols (1 : Matrix κ κ ℤ) (0 : Matrix κ ι ℤ)) = fromCols 1 0 := by
  ext k (j | j) <;> simp [Matrix.one_apply]
theorem comapSubmodule (t : Matrix ι κ ℤ) (h : SubResPrimesWordData d S X ε β) (hN : 1 ≤ N) (ht : StepLogCondition_2 (intMatrixCast ℚ t) N) :
    ∃ ε', SubResPrimesWordData d (S.comap (intMatrixCast ℚ t) : A.M.Sub κ) (fun P i => (X P i).comap (intMatrixCast _ t)) ε'
      (β + logInProof (Fintype.card κ + Fintype.card ι) (Fintype.card ι) N +
        logInProof (Fintype.card κ + Fintype.card ι) (Fintype.card κ) 1) := by
  classical
  have h2 := ((h.subGtRes κ).cardEqLinearMap (RedDisjointEmptyLeftTheory.evalDistinctElim t) hN (by
    rintro k (i | j)
    · simpa [RedDisjointEmptyLeftTheory.evalDistinctElim] using ht k i
    · simp [RedDisjointEmptyLeftTheory.evalDistinctElim, Matrix.one_apply]
      split_ifs <;> simp [hN, zero_le_one.trans hN])).evalDistinct (fromCols (1 : Matrix κ κ ℤ) 0) le_rfl (by
    rintro k (j | j) <;> simp [Matrix.one_apply]
    split_ifs <;> simp)
  rw [RedDisjointEmptyLeftTheory.topEqMatrix_4, ArithmeticGaussianGeometry.rationalImage, matrixEqFromCols_2, RedDisjointEmptyLeftTheory.fromColsEqComapSubmodule,
    Fintype.card_sum] at h2
  refine ⟨_, h2.congr fun P i => ?_⟩
  rw [RedDisjointEmptyLeftTheory.oneApplyEq, matrixEqFromCols_2]
  exact (RedDisjointEmptyLeftTheory.fromColsEqComapSubmodule _ _).symm
end SubResPrimesWordData
end ResTrivTheory
end ArithmeticProofFramework
