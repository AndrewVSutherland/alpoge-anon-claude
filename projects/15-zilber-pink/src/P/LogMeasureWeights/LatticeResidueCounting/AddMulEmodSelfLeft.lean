module
public import P.LogMeasureWeights.LatticeResidueCounting.NeZeroSubmoduleZModData
public import P.LogMeasureWeights.LatticeResidueCounting.DistLeMul

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

theorem valueNonneg_149 {q : ℕ} [NeZero q] (X : MixedSampleSpace → ZMod q) (o : MixedSampleSpace) : 0 ≤ lieLeNorm X o ∧ lieLeNorm X o < q := by
  unfold lieLeNorm
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _⟩

theorem iccMembership_4 {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') {v : ℤ} (hvImpl : |v| ≤ 3 * H) (o : MixedSampleSpace) :
    submoduleInProof_96 H N' v o ∈ Finset.Icc (-(3 * (H * N' : ℕ) : ℤ)) (4 * (H * N' : ℕ)) := by
  haveI : NeZero H := ⟨by omega⟩
  haveI : NeZero N' := ⟨by omega⟩
  obtain ⟨tendstoGtAtTop, r1⟩ := valueNonneg_149 (coordVar H 0) o
  obtain ⟨a0, a1⟩ := valueNonneg_149 (coordVar N' 1) o
  obtain ⟨b0Impl, b1Impl⟩ := valueNonneg_149 (coordVar N' 2) o
  have hH0 : (0 : ℤ) ≤ H := by positivity
  have hY : |lieLeNorm (coordVar N' 2) o - lieLeNorm (coordVar N' 1) o| ≤ (N' : ℤ) := by
    rw [abs_le]; constructor <;> linarith
  have hSmulMemIdentity : |v * (lieLeNorm (coordVar N' 2) o - lieLeNorm (coordVar N' 1) o)| ≤ 3 * H * N' := by
    rw [abs_mul]
    exact mul_le_mul hvImpl hY (abs_nonneg _) (by positivity)
  have hAnalyticOnNhdEqIsOpenBall : (H : ℤ) * lieLeNorm (coordVar N' 1) o ≤ H * N' := mul_le_mul_of_nonneg_left a1.le hH0
  have hCoordEqMulNonneg : 0 ≤ (H : ℤ) * lieLeNorm (coordVar N' 1) o := mul_nonneg hH0 a0
  obtain ⟨l1, l2Impl⟩ := abs_le.mp hSmulMemIdentity
  rw [Finset.mem_Icc]
  unfold submoduleInProof_96 submoduleInProof_92 submoduleInProof_95
  push_cast
  constructor <;> nlinarith

theorem iccLeMul {M : ℕ} (hM : 4 ≤ M) :
    (Finset.Icc (-(3 * M : ℤ)) (4 * M)).card ≤ 3 * M * M := by
  rw [Int.card_Icc]
  have : (4 * (M : ℤ) + 1 - -(3 * M)) ≤ 3 * M * M := by
    have : (4 : ℤ) ≤ M := by exact_mod_cast hM
    nlinarith
  have h2 : ((3 * M * M : ℕ) : ℤ) = 3 * M * M := by push_cast; ring
  omega

def addMulEmodSelfLeft (p n c : ℕ) (q : ZMod (p ^ (n + 1)) × Fin c) : ℤ :=
  ((q.1.val : ℕ) : ℤ) + (p : ℤ) ^ (n + 1) * ((q.2 : ℕ) : ℤ)

theorem injectiveInProof_105 {p n c : ℕ} [NeZero p] : Function.Injective (addMulEmodSelfLeft p n c) := by
  intro q q' h
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hQ : (0 : ℤ) < (p : ℤ) ^ (n + 1) := by positivity
  have hvImpl : ∀ x : ZMod (p ^ (n + 1)), ((x.val : ℕ) : ℤ) < (p : ℤ) ^ (n + 1) := by
    intro x
    have := ZMod.val_lt x
    exact_mod_cast this
  have h1 : ((q.1.val : ℕ) : ℤ) = ((q'.1.val : ℕ) : ℤ) := by
    have := congrArg (· % (p : ℤ) ^ (n + 1)) h
    simp only [addMulEmodSelfLeft] at this
    rwa [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (hvImpl _),
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (hvImpl _)] at this
  have e1 : q.1 = q'.1 := ZMod.val_injective _ (by exact_mod_cast h1)
  have h2 : (p : ℤ) ^ (n + 1) * ((q.2 : ℕ) : ℤ) = (p : ℤ) ^ (n + 1) * ((q'.2 : ℕ) : ℤ) := by
    simp only [addMulEmodSelfLeft] at h
    linarith
  have e2 : q.2 = q'.2 := Fin.ext (by exact_mod_cast mul_left_cancel₀ hQ.ne' h2)
  exact Prod.ext e1 e2

theorem sizeEqMul {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') :
    Fintype.card ((m : zMod_20 H N') → Fin (CoordinateAlphabet.size (m : MixedAlphabetIndex))) = H * (N' * N') := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_coe_sort (zMod_20 H N') fun m => CoordinateAlphabet.size m]
  unfold zMod_20
  rw [Finset.prod_insert (by
      rw [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> have := congrArg (Prod.snd : ℕ × ℕ → ℕ) h <;> simp [coordIndex] at this),
    Finset.prod_insert (by
      rw [Finset.mem_singleton]
      intro h
      have := congrArg (Prod.snd : ℕ × ℕ → ℕ) h
      simp [coordIndex] at this), Finset.prod_singleton]
  have e0 : CoordinateAlphabet.size (coordIndex H 0) = H := by show H - 2 + 2 = H; omega
  have e1 : CoordinateAlphabet.size (coordIndex N' 1) = N' := by show N' - 2 + 2 = N'; omega
  have e2 : CoordinateAlphabet.size (coordIndex N' 2) = N' := by show N' - 2 + 2 = N'; omega
  rw [e0, e1, e2]

theorem locInProof_16 (H N' : ℕ) (v : ℤ) : Loc (submoduleInProof_96 H N' v) := by
  have h0 : Loc (coordVar H 0) := ⟨_, dependsOnCoord H 0⟩
  have h1 : Loc (coordVar N' 1) := ⟨_, dependsOnCoord N' 1⟩
  have h2 : Loc (coordVar N' 2) := ⟨_, dependsOnCoord N' 2⟩
  exact AbsSubLeExpectEqSumDivCardTheory.locGt h0 (AbsSubLeExpectEqSumDivCardTheory.locGt h1 h2 Prod.mk)
    (fun r aaImpl => (((r.val : ℕ) : ℤ) + (H : ℤ) * ((aaImpl.1.val : ℕ) : ℤ)) + v * (((aaImpl.2.val : ℕ) : ℤ) - ((aaImpl.1.val : ℕ) : ℤ)))

theorem distLeLog_8 {K : Type} [Field K] (W : GaussianGeometry K) {p n c H N' : ℕ} [NeZero p] (hH : 2 ≤ H)
    (hN : 2 ≤ N') {Z : MixedSampleSpace → ℤ} (hZImpl : Loc Z)
    (hZs : ∀ o, Z o ∈ Finset.Icc (-(3 * (H * N' : ℕ) : ℤ)) (4 * (H * N' : ℕ)))
    {E : MixedSampleSpace → ZMod (p ^ (n + 1))} {R : MixedSampleSpace → Fin c} (hAlgebraMapMembership : Loc (pairVariables E R)) (hc : p ^ (n + 1) * c ≤ H * N')
    {τ : ℝ} (isSymmInProof_32 : 0 ≤ τ) (hdec : (eventProbability fun o => Z o ≠ addMulEmodSelfLeft p n c (E o, R o)) ≤ τ) :
    dist (entropyFiltration W Z) (entropyFiltration W (pairVariables E R)) ≤ 2 * toFunToLex τ (2 * Real.log (H * N') + 2) := by
  have finiteIndexInProof_14 : MixedSampleSpace := fun _ => 0
  haveI : Nonempty (ZMod (p ^ (n + 1)) × Fin c) := ⟨(E finiteIndexInProof_14, R finiteIndexInProof_14)⟩
  have hM : 4 ≤ H * N' := by nlinarith
  have differentiableOnEqExp : ∀ k : ℕ, k ≤ 3 * (H * N') * (H * N') → Real.log k ≤ 2 * Real.log (H * N') + 2 := by
    intro k hk
    have := logBound_93 (by omega : 1 ≤ H * N') hk
    push_cast at this
    exact this
  refine distLeMul_11 W hZImpl hAlgebraMapMembership (addMulEmodSelfLeft p n c) (Function.invFun (addMulEmodSelfLeft p n c))
    (Finset.Icc (-(3 * (H * N' : ℕ) : ℤ)) (4 * (H * N' : ℕ))) Finset.univ hZs (fun _ => Finset.mem_univ _) isSymmInProof_32
    hdec ?_ (differentiableOnEqExp _ (iccLeMul hM)) (differentiableOnEqExp _ ?_)
  · refine (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun o h1 h2 => h1 ?_).trans hdec
    rw [h2]
    exact (Function.leftInverse_invFun injectiveInProof_105 (E o, R o)).symm
  · rw [Finset.card_univ, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    nlinarith

end ZeroFreeHalfPlane
