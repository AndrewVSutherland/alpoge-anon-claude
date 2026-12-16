module

public import P.GaloisPrimeEstimates.ResidueCoordinates.SumBound
public import P.GaloisPrimeEstimates.ResidueCoordinates.ZModBound
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroFreeHalfPlane.Field.PushNegValAddOfLtTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field MulAddModSelfRightAddMulModSelfTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem mulLeCard_8 (b : Module.Basis D ℤ O) {q N M : ℕ} [NeZero q] [NeZero N] [NeZero M] (π : O)
    {X X' : MixedSampleSpace → expIdentity D q} {Y : MixedSampleSpace → expIdentity D N} {W : MixedSampleSpace → expIdentity D M} (hY : IsUniformLocal Y)
    (hX' : ∀ ω, X' ω = X ω + expIdentity_2 b q (π * lieLeNorm b (Y ω)) -
      expIdentity_2 b q (π * lieLeNorm b (fun j => Y ω j + (((W ω j).val : ℕ) : ZMod N))))
    {τ : ℝ} (hM : (M : ℝ) ≤ τ * N) :
    eventProbability (fun ω => X' ω ≠ expIdentity_3 b (X ω) (-(π * lieLeNorm b (W ω)))) ≤ (Fintype.card D : ℝ) * τ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have key : ∀ ω, X' ω ≠ expIdentity_3 b (X ω) (-(π * lieLeNorm b (W ω))) → ∃ j, N - M ≤ (Y ω j).val := by
    intro ω hNeInProof
    by_contra hno
    push_neg at hno
    apply hNeInProof
    have hvImpl : ∀ j, (Y ω j + (((W ω j).val : ℕ) : ZMod N)).val = (Y ω j).val + (W ω j).val := by
      intro j
      have hW : (W ω j).val < M := ZMod.val_lt _
      have hlt := hno j
      have hsum : (Y ω j).val + (W ω j).val < N := by omega
      have hWDvdN : (W ω j).val < N := by omega
      rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_natCast, Nat.mod_eq_of_lt hWDvdN]
      exact hsum
    have hiv : lieLeNorm b (fun j => Y ω j + (((W ω j).val : ℕ) : ZMod N)) = lieLeNorm b (Y ω) + lieLeNorm b (W ω) := by
      simp only [ZeroFreeHalfPlane.Field.lieLeNorm, hvImpl, Nat.cast_add, add_smul, Finset.sum_add_distrib]
    have hneg : expIdentity_2 b q (-(π * lieLeNorm b (W ω))) = -expIdentity_2 b q (π * lieLeNorm b (W ω)) := by
      rw [← expIdentityIdentity_2, map_neg, expIdentityIdentity_2]
    rw [hX' ω, hiv, mul_add, expIdentityIdentity, expIdentity_3, hneg]
    abel
  have hY' : ∀ j, IsUniformLocal fun ω => Y ω j := fun j => ((iffCardSubmoduleIndep (E := fun j ω => Y ω j)).1 hY).1 j
  calc eventProbability _ ≤ eventProbability (fun ω => ∃ j, N - M ≤ (Y ω j).val) := MulModMulRightOfPredOrTheory.unfoldMeasureRealMonoLe_4 key
    _ ≤ ∑ j, eventProbability (fun ω => N - M ≤ (Y ω j).val) := sumBound_3 (fun j ω => N - M ≤ (Y ω j).val)
    _ ≤ ∑ _j : D, τ := by
        apply Finset.sum_le_sum
        intro j _
        have hMN : N - (N - M) ≤ M := by omega
        calc eventProbability _ ≤ ((N - (N - M) : ℕ) : ℝ) / N := MulModMulRightOfPredOrTheory.subBound_8 (hY' j) _
          _ ≤ (M : ℝ) / N := by
              apply div_le_div_of_nonneg_right _ hN.le
              exact_mod_cast hMN
          _ ≤ τ := by rw [div_le_iff₀ hN]; exact hM
    _ = (Fintype.card D : ℝ) * τ := by simp [Finset.sum_const, nsmul_eq_mul]

theorem zModLeCard_2 {h n : ℕ} [NeZero h] [NeZero n] [NeZero (n * h ^ 2)] [NeZero (h * n)]
    {V₀ : MixedSampleSpace → expIdentity D (h ^ 2)} {H : MixedSampleSpace → expIdentity D h} {Lt Y₀ : MixedSampleSpace → expIdentity D n} (hH : IsUniformLocal H) :
    eventProbability (fun ω => (fun j => (((V₀ ω j).val * n + (Y₀ ω j).val : ℕ) : ZMod (n * h ^ 2)) +
             ((((((H ω j).val * n + (Lt ω j).val : ℕ) : ZMod (h * n)) - (((Y₀ ω j).val : ℕ) : ZMod (h * n))).val : ℕ) :
               ZMod (n * h ^ 2))) ≠
      fun j => (((V₀ ω j + (((H ω j).val : ℕ) : ZMod (h ^ 2))).val * n + (Lt ω j).val : ℕ) : ZMod (n * h ^ 2))) ≤
      (Fintype.card D : ℝ) / h := by
  have gen : ∀ f g : MixedSampleSpace → expIdentity D (n * h ^ 2),
      eventProbability (fun ω => f ω ≠ g ω) ≤ ∑ j, eventProbability (fun ω => f ω j ≠ g ω j) := fun f g =>
    (MulModMulRightOfPredOrTheory.unfoldMeasureRealMonoLe_4 fun ω hfg => Function.ne_iff.mp hfg).trans
      (sumBound_3 (fun j ω => f ω j ≠ g ω j))
  have hHImpl : ∀ j, IsUniformLocal fun ω => H ω j := fun j => ((iffCardSubmoduleIndep (E := fun j ω => H ω j)).1 hH).1 j
  refine (gen _ _).trans ?_
  calc ∑ j, _ ≤ ∑ _j : D, (1 : ℝ) / h := by
        apply Finset.sum_le_sum
        intro j _
        exact MulModMulRightOfPredOrTheory.zModBound_13 (D := n) (V₀ := fun ω => V₀ ω j) (L := fun ω => Lt ω j)
          (Y₀ := fun ω => Y₀ ω j) (hHImpl j)
    _ = (Fintype.card D : ℝ) / h := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

end ZeroFreeHalfPlane.Field.PushNegValAddOfLtTheory
