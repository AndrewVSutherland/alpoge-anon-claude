module
public import P.ResidueConePoints.PrimewiseSpans.DistLeLog
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
public import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

variable {Γ Δ : Type}

theorem subLeBinEntropy_2 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (hZImpl : Loc Z) (hZ' : Loc Z') (f : Δ → Γ) (s : Finset Γ)
    (hs : ∀ o, Z o ∈ s) :
    H (pairVariables Z Z') - H Z' ≤ Real.binEntropy (eventProbability fun o => Z o ≠ f (Z' o)) +
      (eventProbability fun o => Z o ≠ f (Z' o)) * Real.log s.card := by
  obtain ⟨I, hI, hI'⟩ := AbsSubLeExpectEqSumDivCardTheory.polynomialNeNum hZImpl hZ'
  have hp := ExportDependsOnTheory.dependsOnInProof_9 hI hI'
  have hpr : (eventProbability fun o => Z o ≠ f (Z' o)) = ContinuousDifferentiableCondition.degreeOfEqMinpoly fun x => Z (extendByZero I x) ≠ f (Z' (extendByZero I x)) :=
    ExportDependsOnTheory.sizeCarrierIdentity_2 hp (fun q => q.1 ≠ f q.2)
  rw [ExportDependsOnTheory.sizeCarrierIdentity hp, ExportDependsOnTheory.sizeCarrierIdentity hI', hpr]
  exact ContinuousDifferentiableCondition.binEntropyBound_4 (fun x => Z (extendByZero I x)) (fun x => Z' (extendByZero I x)) f s (fun x => hs _)

theorem locLocGtEq {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (hZImpl : Loc Z) (hZ' : Loc Z') : H (pairVariables Z Z') = H (pairVariables Z' Z) := by
  have h₁ : Loc (pairVariables Z Z') := AbsSubLeExpectEqSumDivCardTheory.locGt hZImpl hZ' Prod.mk
  have h₂ : Loc (pairVariables Z' Z) := AbsSubLeExpectEqSumDivCardTheory.locGt hZ' hZImpl Prod.mk
  refine le_antisymm (logIdentityCardBoundLe h₂ ?_) (logIdentityCardBoundLe h₁ ?_)
  · intro o o' h
    simp only [pairVariables, Prod.mk.injEq] at h ⊢
    exact ⟨h.2, h.1⟩
  · intro o o' h
    simp only [pairVariables, Prod.mk.injEq] at h ⊢
    exact ⟨h.2, h.1⟩

theorem logBound_93 {k M : ℕ} (hM : 1 ≤ M) (hk : k ≤ 3 * M * M) :
    Real.log k ≤ 2 * Real.log M + 2 := by
  have hM0Impl : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    simp only [Nat.cast_zero, Real.log_zero]
    linarith
  · have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have h1 : Real.log k ≤ Real.log ((3 * M * M : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hk)
    have h2 : Real.log ((3 * M * M : ℕ) : ℝ) = Real.log 3 + 2 * Real.log M := by
      push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
      ring
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    linarith

theorem subLePow {X : MixedSampleSpace → Γ} {X' : MixedSampleSpace → Δ} (hX : Loc X) (hX' : Loc X') (φ : Δ → Γ) (t : Finset Γ)
    (ht : ∀ o, X o ∈ t) {τ h : ℝ} (isSymmInProof_32 : 0 ≤ τ) (hπ : (eventProbability fun o => X o ≠ φ (X' o)) ≤ τ)
    (differentiableOnEqExp : Real.log t.card ≤ h) : H (pairVariables X X') - H X' ≤ toFunToLex τ h ^ 2 := by
  have hF := subLeBinEntropy_2 hX hX' φ t ht
  have hValueNeZero : 0 ≤ eventProbability fun o => X o ≠ φ (X' o) := AbsSubLeExpectEqSumDivCardTheory.valueNonneg_6 _
  have primrecSuccPolynomial : (eventProbability fun o => X o ≠ φ (X' o)) ≤ 1 := AbsSubLeExpectEqSumDivCardTheory.oneBound_8 _
  have hb : Real.binEntropy (eventProbability fun o => X o ≠ φ (X' o)) ≤ 3 * τ ^ ((3 : ℝ) / 4) :=
    (binEntropyLePow hValueNeZero primrecSuccPolynomial).trans (by gcongr)
  have hcard : 0 ≤ Real.log t.card := by
    have finiteIndexInProof_14 : MixedSampleSpace := fun _ => 0
    have : 1 ≤ t.card := Finset.card_pos.mpr ⟨_, ht finiteIndexInProof_14⟩
    exact Real.log_nonneg (by exact_mod_cast this)
  have hl : (eventProbability fun o => X o ≠ φ (X' o)) * Real.log t.card ≤ τ * h := mul_le_mul hπ differentiableOnEqExp hcard isSymmInProof_32
  have hk : toFunToLex τ h ^ 2 = 3 * τ ^ ((3 : ℝ) / 4) + τ * h := by
    unfold toFunToLex
    have : 0 ≤ τ * h := mul_nonneg isSymmInProof_32 (hcard.trans differentiableOnEqExp)
    rw [Real.sq_sqrt (by positivity)]
  linarith

theorem distLeMul_11 {K : Type} [Field K] (W : GaussianGeometry K) {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (hZImpl : Loc Z)
    (hZ' : Loc Z') (f : Δ → Γ) (g : Γ → Δ) (s : Finset Γ) (s' : Finset Δ) (hs : ∀ o, Z o ∈ s)
    (hs' : ∀ o, Z' o ∈ s') {τ h : ℝ} (isSymmInProof_32 : 0 ≤ τ) (hf : (eventProbability fun o => Z o ≠ f (Z' o)) ≤ τ)
    (hg : (eventProbability fun o => Z' o ≠ g (Z o)) ≤ τ) (hh : Real.log s.card ≤ h) (hh' : Real.log s'.card ≤ h) :
    dist (entropyFiltration W Z) (entropyFiltration W Z') ≤ 2 * toFunToLex τ h := by
  have h1 := subLePow hZImpl hZ' f s hs isSymmInProof_32 hf hh
  have h2 := subLePow hZ' hZImpl g s' hs' isSymmInProof_32 hg hh'
  rw [← locLocGtEq hZImpl hZ'] at h2
  have hk0Impl : 0 ≤ toFunToLex τ h := Real.sqrt_nonneg _
  have e1 : √(H (pairVariables Z Z') - H Z') ≤ toFunToLex τ h :=
    (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hk0Impl)
  have e2 : √(H (pairVariables Z Z') - H Z) ≤ toFunToLex τ h :=
    (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq hk0Impl)
  have hd := dist_entropyFiltration_le_sqrt_condEntropy_add (W := W) hZImpl hZ'
  linarith

end ZeroFreeHalfPlane
