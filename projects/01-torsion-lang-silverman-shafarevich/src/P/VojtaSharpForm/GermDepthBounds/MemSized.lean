module
public import P.VojtaSharpForm.GermDepthBounds.ArithmeticCondition
public import P.EffectiveVojtaInequality.SizeArithmetic.PowLePowRightTotalDegreeNeg2

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Arithmetic.WittVectorMethod.NumberFieldSide

namespace GermCondition_8

theorem sizeMvPolynomial_3 {σ : Type} {N L : ℕ} (hN : 2 ≤ N) (i : σ) (Q : MvPolynomial σ ℤ)
    (hd : Q.totalDegree ≤ 1) (hn : supportCoeff Q ≤ 1) : MatrixDerivationCondition N (size L) (MvPolynomial.X i - Q) := by
  have h1 : 1 ≤ size L := Nat.one_le_two_pow
  have hvar : supportCoeff (MvPolynomial.X i : MvPolynomial σ ℤ) = 1 := by
    rw [show (MvPolynomial.X i : MvPolynomial σ ℤ) = monomial (Finsupp.single i 1) 1 from rfl,
      SupportTsubTsubApplyTheory.supportCoeffLeNatAbs]
    rfl
  refine ⟨?_, ?_⟩
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X]
    exact (max_le le_rfl hd).trans h1
  · rw [sub_eq_add_neg]
    refine (SupportTsubTsubApplyTheory.supportCoeffBound_3 _ _).trans ?_
    rw [SupportTsubTsubApplyTheory.supportCoeffIdentity, hvar]
    calc 1 + supportCoeff Q ≤ N := by omega
      _ = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ size L := Nat.pow_le_pow_right (by omega) h1

theorem sizedInProof_28 {s : ℕ} {K : Type} [Field K] {N L : ℕ} (hN : 2 ≤ N) (T : Fin s → K)
    (n : ℤ) (hn : n.natAbs ≤ 1) : SizedImpl N L T (n : K) := by
  refine ⟨MvPolynomial.X none - C n, fun h => ?_, sizeMvPolynomial_3 hN none (C n) ?_ ?_, ?_⟩
  · have := congrArg (eval fun _ => (n + 1 : ℤ)) h
    simp at this
  · rw [totalDegree_C]; exact Nat.zero_le 1
  · rw [show (C n : MvPolynomial (Option (Fin s)) ℤ) = monomial 0 n from rfl,
      SupportTsubTsubApplyTheory.supportCoeffLeNatAbs]
    exact hn
  · simp

theorem sizedInProof_14 {s : ℕ} {K : Type} [Field K] {N L : ℕ} (hN : 2 ≤ N) (T : Fin s → K)
    (i : Fin s) : SizedImpl N L T (T i) := by
  classical
  refine ⟨MvPolynomial.X none - MvPolynomial.X (some i), fun h => ?_, sizeMvPolynomial_3 hN none _ ?_ ?_, ?_⟩
  · have := congrArg (eval fun o : Option (Fin s) => if o = none then (1 : ℤ) else 0) h
    simp at this
  · rw [totalDegree_X]
  · rw [show (MvPolynomial.X (some i) : MvPolynomial (Option (Fin s)) ℤ) = monomial (Finsupp.single (some i) 1) 1
      from rfl, SupportTsubTsubApplyTheory.supportCoeffLeNatAbs]
    rfl
  · simp

end GermCondition_8

open GermCondition_8 in
theorem memSized : GermCondition_8 := by
  intro F _ 𝒢 X L hX
  refine ⟨⟨?_, fun a i => ?_⟩, fun i => ⟨𝒢.mem i, sizedInProof_14 hX 𝒢.T i⟩⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg j
    have := congrArg (fun d : Derivation ℚ 𝒢.K 𝒢.K => Derivation.coeFnAddMonoidHom d (𝒢.T j)) hg
    simpa [map_sum, Finset.sum_apply, 𝒢.dual] using this
  · rw [𝒢.dual]
    split_ifs
    · exact ⟨𝒢.z.A.one_mem, by exact_mod_cast sizedInProof_28 hX 𝒢.T 1 le_rfl⟩
    · exact ⟨𝒢.z.A.zero_mem, by exact_mod_cast sizedInProof_28 hX 𝒢.T 0 (Nat.zero_le 1)⟩

end Arithmetic.V.SharpForm
