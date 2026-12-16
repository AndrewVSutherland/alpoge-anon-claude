module
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.TEqSupport
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.RangeLePow

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroFreeHalfPlane.Field.BigOperatorsLamTheory
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms

variable {𝔽 : Type} [Field 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽} {T : ClosedSubmoduleSystem}

theorem rangeBound_41 (b : ClosedGrpOverSubData M T) (G : IsLocalRingIdealCondition M) {P : ℕ} (hP : P.Prime) (isIntegralInProof_181 : T.SubmoduleSystemSubCondition P) {K : ℕ}
    (hK : 1 ≤ K) {x : T.Sub Unit} (hx : x ∈ T.L Unit) {φ : ℝ} (hxb : T.BoundedDegreeImpl x φ)
    (hφ : 2 * φ ≤ 2 ^ (K + 1)) (v₀ v₁ : ℤ) :
    ∑ j ∈ Finset.range (2 ^ (K - 1)), T.limUnderAtTop_2 (b.grpOver (G.fib (v₀ + P * j))) x ≤
      ∑ j ∈ Finset.range (2 ^ (K - 1)), T.limUnderAtTop_2 (b.grpOver (G.fib (v₁ + P * j))) x +
        2 ^ (K - 1) * (4 * (K + 1) * G.dg) := by
  classical
  have hE : (0 : ℝ) ≤ 2 ^ (K + 1) := by positivity
  have hFinrankEqBy_5 : T.o ∈ T.L Unit := by
    have := T.pow_mem Unit
    rwa [ClosedSubmoduleSystem.nIdentity] at this
  have hPrimrecSuccIdentity_3 : T.o ∈ T.C Unit := T.L_le_C Unit hFinrankEqBy_5
  have hxC : x ∈ T.C Unit := T.L_le_C Unit hx
  have hltImpl : T.scale (-φ) x ∈ T.L Unit := ClosedSubmoduleSystem.hSTendstoMem _ hx
  have hon : T.o ≤ T.scale (-φ) x := by
    have h1 : T.scale (-φ) (T.scale φ T.o) ≤ T.scale (-φ) x :=
      (ClosedSubmoduleSystem.monotoneInProof (-φ) (T.scale_mem_C _ _ hPrimrecSuccIdentity_3) hxC).2 hxb.1
    rwa [← ClosedSubmoduleSystem.singleEqMul _ _ hPrimrecSuccIdentity_3, neg_add_cancel, ClosedSubmoduleSystem.sIdentity hPrimrecSuccIdentity_3] at h1
  have hNLtE : T.scale (-φ) x ≤ T.scale (-(2 ^ (K + 1))) T.o := by
    have h2 : T.scale (-φ) x ≤ T.scale (-φ) (T.scale (-φ) T.o) :=
      (ClosedSubmoduleSystem.monotoneInProof (-φ) hxC (T.scale_mem_C _ _ hPrimrecSuccIdentity_3)).2 hxb.2
    rw [← ClosedSubmoduleSystem.singleEqMul _ _ hPrimrecSuccIdentity_3] at h2
    exact h2.trans (ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by linarith) hPrimrecSuccIdentity_3)
  have hIsOpenIdentity : T.o ≤ T.scale (-(2 ^ (K + 1))) T.o := by
    have h3 := ClosedSubmoduleSystem.subAddCancelSubNonnegLe (show -(2 : ℝ) ^ (K + 1) ≤ 0 by linarith) hPrimrecSuccIdentity_3
    rwa [ClosedSubmoduleSystem.sIdentity hPrimrecSuccIdentity_3] at h3
  have key : ∀ j : ℕ, T.limUnderAtTop_2 (b.grpOver (G.fib (v₀ + P * j))) x ≤
      T.limUnderAtTop_2 (b.grpOver (G.fib (v₁ + P * j))) x +
        rankLeMinpoly b (T.scale (-φ) x) (2 ^ (K + 1)) G (2 ^ (K - 1) + 1) (v₀ + P * j) (2 ^ (K + 1)) +
        rankLeMinpoly b T.o (2 ^ (K + 1)) G (2 ^ (K - 1) + 1) (v₁ + P * j) (2 ^ (K + 1)) := by
    intro j
    have s₀ := (tEqSupport b hE hltImpl hon hNLtE G (2 ^ (K - 1)) (v₀ + P * j)).2
    have s₁ := (tEqSupport b hE hltImpl hon hNLtE G (2 ^ (K - 1)) (v₁ + P * j)).1
    have p₀ := ClosedSubmoduleSystem.addIdentity_30 (b.pure (G.fib (v₀ + P * j))).1 hx φ
    have p₁ := ClosedSubmoduleSystem.addIdentity_30 (b.pure (G.fib (v₁ + P * j))).1 hx φ
    have r₀ := (b.pure (G.fib (v₀ + P * j))).2
    have r₁ := (b.pure (G.fib (v₁ + P * j))).2
    rw [G.tendstoNhdsUniqueEq] at r₀ r₁
    rw [r₀] at p₀
    rw [r₁] at p₁
    linarith
  have a₀ := rangeLePow_11 b hP isIntegralInProof_181 hE hltImpl hon hNLtE G v₀ hK (N := 2 ^ (K - 1) + 1) (Nat.le_succ _)
  have a₁ := rangeLePow_11 b hP isIntegralInProof_181 hE hFinrankEqBy_5 le_rfl hIsOpenIdentity G v₁ hK (N := 2 ^ (K - 1) + 1) (Nat.le_succ _)
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (2 ^ (K - 1))) => key j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hsplit : (2 : ℝ) ^ (K - 1) * (4 * (K + 1) * G.dg) =
      2 ^ (K - 1) * (2 * (K + 1) * G.dg) + 2 ^ (K - 1) * (2 * (K + 1) * G.dg) := by ring
  linarith

end ZeroFreeHalfPlane.Field.BigOperatorsLamTheory
