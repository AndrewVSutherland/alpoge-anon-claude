module
public import P.GaloisPrimeEstimates.ResidueCoordinates.BasisRepr
public import P.GaloisPrimeEstimates.ResidueCoordinates.AddLeCard

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroFreeHalfPlane.Field.ReprSumSelfSubRightApplyTheory
open ArithmeticProofFramework ResidueGeometry ZeroFreeHalfPlane.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace CoeIcoValIntCastTheory

theorem addEqSum_18 (b : Module.Basis D ℤ O) {q M : ℕ} (s : ℕ) (y : expIdentity D q) (z : expIdentity D M) :
    lieLeNorm b y + (s : O) * lieLeNorm b z = ∑ c, (((y c).val : ℤ) + s * (z c).val) • b c := by
  simp only [lieLeNorm, Finset.mul_sum, add_smul, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem expIdentityEqSum (b : Module.Basis D ℤ O) {N : ℕ} [NeZero N] (n : D → ℤ)
    (h0 : ∀ c, 0 ≤ n c) (hN : ∀ c, n c < N) :
    lieLeNorm b (expIdentity_2 b N (∑ c, n c • b c)) = ∑ c, n c • b c := by
  simp only [lieLeNorm, expIdentity_2, b.repr_sum_self]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ZMod.val_intCast, Int.emod_eq_of_lt (h0 c) (hN c)]

theorem univFilter_3 {s M N₁ : ℕ} [NeZero M] (hSDivisibility_2 : s ∣ N₁) (hs : 0 < s) {a : ℕ} (ha : a < N₁)
    {_ : DecidablePred fun c : ZMod M => s * M ≤ a + s * c.val} :
    ((Finset.univ.filter fun c : ZMod M => s * M ≤ a + s * c.val).card : ℝ) ≤ (N₁ / s : ℕ) := by
  obtain ⟨k, rfl⟩ := hSDivisibility_2
  rw [Nat.mul_div_cancel_left k hs]
  have hle : (Finset.univ.filter fun c : ZMod M => s * M ≤ a + s * c.val).card ≤
      (Finset.Ico (M - k) M).card := by
    refine Finset.card_le_card_of_injOn (fun c => c.val) ?_ ?_
    · intro c hc
      have hc' : s * M ≤ a + s * c.val := (Finset.mem_filter.1 hc).2
      have hlt : c.val < M := ZMod.val_lt c
      have hMk : M < k + c.val + 1 := by
        by_contra hh
        push_neg at hh
        have h1 : s * (k + c.val + 1) ≤ s * M := Nat.mul_le_mul_left s hh
        nlinarith
      simp only [Finset.coe_Ico, Set.mem_Ico]
      omega
    · intro c _ c' _ h
      exact ZMod.val_injective M h
  rw [Nat.card_Ico] at hle
  exact_mod_cast hle.trans (by omega)

end CoeIcoValIntCastTheory

open CoeIcoValIntCastTheory ZeroFreeHalfPlane.Field.AbsEqNatAbsSumReprTheory in
theorem expIdentityLeCard_14 (b : Module.Basis D ℤ O) {s N N₁ M : ℕ} [NeZero N] [NeZero N₁] [NeZero M]
    (hNM : N = s * M) (hSDivisibility_2 : s ∣ N₁) {X₁ : MixedSampleSpace → expIdentity D N₁} {T : MixedSampleSpace → O} {Z' : MixedSampleSpace → expIdentity D M}
    (hZImpl : IsUniformLocal Z') (hi : Indep Z' fun ω => (X₁ ω, T ω)) :
    eventProbability (fun ω => lieLeNorm b (expIdentity_2 b N (lieLeNorm b (expIdentity_3 b (X₁ ω) (T ω)) + (s : O) * lieLeNorm b (Z' ω))) ≠
      lieLeNorm b (expIdentity_3 b (X₁ ω) (T ω)) + (s : O) * lieLeNorm b (Z' ω)) ≤ Fintype.card D * (N₁ : ℝ) / N := by
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · exact absurd (by rw [hNM, h, zero_mul]) (NeZero.ne N)
    · exact h
  have hInrGt_2 : ∀ j, eventProbability (fun ω => s * M ≤ (expIdentity_3 b (X₁ ω) (T ω) j).val + s * (Z' ω j).val) ≤
      (N₁ : ℝ) / N := by
    intro j
    have hij : Indep (fun ω => Z' ω j) (fun ω => (X₁ ω, T ω)) :=
      hi.mono (fun ω ω' h => by rw [h]) (fun ω ω' h => h)
    refine (AbsSubLeExpectEqSumDivCardTheory.cardBound_36 (coordGt hZImpl j) hij
      (fun matrixInProof_30 c => s * M ≤ (expIdentity_3 b matrixInProof_30.1 matrixInProof_30.2 j).val + s * c.val) (m := ((N₁ / s : ℕ) : ℝ))
      fun ω => univFilter_3 hSDivisibility_2 hs (ZMod.val_lt (expIdentity_3 b (X₁ ω) (T ω) j))).trans
      (le_of_eq ?_)
    rw [ZMod.card, Nat.cast_div hSDivisibility_2 (by exact_mod_cast hs.ne'), hNM, Nat.cast_mul]
    field_simp
  calc eventProbability _ ≤ eventProbability (fun ω => ∃ j ∈ (Finset.univ : Finset D),
        s * M ≤ (expIdentity_3 b (X₁ ω) (T ω) j).val + s * (Z' ω j).val) := by
        refine AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun ω hω => ?_
        by_contra hc
        push_neg at hc
        apply hω
        rw [addEqSum_18]
        refine expIdentityEqSum b _ (fun c => by positivity) fun c => ?_
        have := hc c (Finset.mem_univ c)
        rw [hNM]
        exact_mod_cast this
    _ ≤ ∑ j ∈ (Finset.univ : Finset D),
        eventProbability (fun ω => s * M ≤ (expIdentity_3 b (X₁ ω) (T ω) j).val + s * (Z' ω j).val) := sumBound_4 _ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset D), ((N₁ : ℝ) / N) := Finset.sum_le_sum fun j _ => hInrGt_2 j
    _ = Fintype.card D * (N₁ : ℝ) / N := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end ZeroFreeHalfPlane.Field.ReprSumSelfSubRightApplyTheory
