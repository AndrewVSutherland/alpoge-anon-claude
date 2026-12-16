module
public import P.LogMeasureWeights.LatticeResidueCounting.NeZeroSubmoduleZModData
public import P.ResidueConePoints.PrimewiseSpans.DistLeLog
public import P.LogMeasureWeights.LatticeResidueCounting.AddMulEmodSelfLeft

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

theorem NeZeroSubmoduleZModData_2.distLeLog {p n H N' H' : ℕ} [Fact p.Prime] (hH : 2 ≤ H) (hN : 2 ≤ N') (hHp : H ≤ p) {v : ℤ}
    (hvImpl : |v| ≤ H') (hv' : |v + p - H| ≤ 2 * H') (hHImpl : H' ≤ H) (hQ : p ^ (n + 1) ≤ H * N')
    {submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)} (toNNRealInProof_27 : IsUniformLocal (pairVariables submoduleZMod_135 submoduleZMod_136)) {τ : ℝ} (isSymmInProof_32 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (L : NeZeroSubmoduleZModData_2 p n H N' v submoduleZMod_135 submoduleZMod_136 τ) {K : Type} [Field K] (W : GaussianGeometry K) :
    dist (entropyFiltration W (submoduleInProof_96 H N' v)) (entropyFiltration W (pairVariables L.E₁ L.R)) ≤ 2 * toFunToLex τ (2 * Real.log (H * N') + 2) ∧
      dist (entropyFiltration W (submoduleInProof_96 H N' (v + p)))
        (entropyFiltration W (pairVariables (fun o => L.E₁ o + (p : ZMod (p ^ (n + 1))) * L.E₂ o) L.R')) ≤
          2 * toFunToLex τ (2 * Real.log (H * N') + 2) ∧
      dist (entropyFiltration W (submoduleSize (zMod_20 H N'))) (entropyFiltration W fun o => (L.E₁ o, submoduleZMod_136 o, L.R o, L.R' o)) ≤
        2 * toFunToLex τ (2 * Real.log (H * N') + 2) := by
  have hMulEqUnits_4 : (H' : ℤ) ≤ H := by exact_mod_cast hHImpl
  have hH0 : (0 : ℤ) ≤ H := by positivity
  have hValuePos_6 : (0 : ℤ) ≤ H' := by positivity
  have hc : p ^ (n + 1) * zMod_70 p n H N' ≤ H * N' := Nat.mul_div_le (H * N') (p ^ (n + 1))
  have hv1 : |v| ≤ 3 * (H : ℤ) := by linarith
  have hv2Impl : |v + (p : ℤ)| ≤ 3 * (H : ℤ) := by
    obtain ⟨a, b⟩ := abs_le.mp hv'
    rw [abs_le]
    constructor <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · exact distLeLog_8 W hH hN (locInProof_16 H N' v) (iccMembership_4 hH hN hv1) (E := L.E₁) (R := L.R)
      (AbsSubLeExpectEqSumDivCardTheory.locGt L.valuationIdentity_2.1 (AbsSubLeExpectEqSumDivCardTheory.locGtC ()) fun t _ => (t.1, t.2.2.1)) hc isSymmInProof_32 L.dec
  · exact distLeLog_8 W hH hN (locInProof_16 H N' (v + p)) (iccMembership_4 hH hN hv2Impl)
      (E := fun o => L.E₁ o + (p : ZMod (p ^ (n + 1))) * L.E₂ o) (R := L.R')
      (AbsSubLeExpectEqSumDivCardTheory.locGt L.valuationIdentity_2.1 (AbsSubLeExpectEqSumDivCardTheory.locGtC ()) fun t _ => (t.1 + (p : ZMod (p ^ (n + 1))) * t.2.1, t.2.2.2)) hc isSymmInProof_32
      L.bIdentity
  · obtain ⟨f, g, hf, hg⟩ := L.top
    have hT : Loc (submoduleSize (zMod_20 H N')) := ⟨zMod_20 H N', by
      intro x y h
      exact funext fun m => h m m.2⟩
    have hX : Loc fun o => (L.E₁ o, submoduleZMod_136 o, L.R o, L.R' o) :=
      AbsSubLeExpectEqSumDivCardTheory.locGt L.valuationIdentity_2.1 toNNRealInProof_27.1 fun t e => (t.1, e.2, t.2.2.1, t.2.2.2)
    have hM : 1 ≤ H * N' := by nlinarith
    have differentiableOnEqExp : ∀ k : ℕ, k ≤ 3 * (H * N') * (H * N') → Real.log k ≤ 2 * Real.log (H * N') + 2 := by
      intro k hk
      have := logBound_93 hM hk
      push_cast at this
      exact this
    refine distLeMul_11 W hT hX f g Finset.univ Finset.univ (fun _ => Finset.mem_univ _)
      (fun _ => Finset.mem_univ _) isSymmInProof_32 hf hg (differentiableOnEqExp _ ?_) (differentiableOnEqExp _ ?_)
    · rw [Finset.card_univ, sizeEqMul hH hN]
      calc H * (N' * N') = (H * N') * N' := by ring
        _ ≤ (H * N') * (H * N') := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left N' (by omega))
        _ ≤ 3 * (H * N') * (H * N') := (by rw [mul_assoc 3]; exact Nat.le_mul_of_pos_left _ (by norm_num))
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card,
        Fintype.card_fin]
      have hpn : p ^ n ≤ p ^ (n + 1) := Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne p)) (Nat.le_succ n)
      have h1 : p ^ n * zMod_70 p n H N' ≤ H * N' := (Nat.mul_le_mul_right _ hpn).trans hc
      have h2 := Nat.mul_le_mul hc h1
      calc p ^ (n + 1) * (p ^ n * (zMod_70 p n H N' * zMod_70 p n H N'))
          = (p ^ (n + 1) * zMod_70 p n H N') * (p ^ n * zMod_70 p n H N') := by ring
        _ ≤ (H * N') * (H * N') := h2
        _ ≤ 3 * (H * N') * (H * N') := (by rw [mul_assoc 3]; exact Nat.le_mul_of_pos_left _ (by norm_num))

end ZeroFreeHalfPlane
