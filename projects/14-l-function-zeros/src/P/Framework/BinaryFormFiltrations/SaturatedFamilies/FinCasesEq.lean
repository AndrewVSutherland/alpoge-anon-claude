module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Chart
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Length

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace ComapEqTruncTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (𝔟 : SaturatedFamily M) (Λ : Frobenius K)

theorem pullEqSum_3 (e : ℕ) : rank ((𝔟.pull Λ).b e) = ∑ r : Fin Λ.q, rank (𝔟.b (lengthInProof Λ.q r e)) :=
  pullEqSum_2 Λ.q_pos 𝔟.b e

theorem pullEqAdd (e : ℕ) :
    rank ((𝔟.pull Λ).b (e + 1)) - rank ((𝔟.pull Λ).b e) = rank (𝔟.b (e / Λ.q + 1)) - rank (𝔟.b (e / Λ.q)) := by
  rw [pullEqSum_3, pullEqSum_3, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem ⟨e % Λ.q, Nat.mod_lt _ Λ.q_pos⟩ (Finset.mem_univ _)]
  · obtain ⟨h₁, h₂⟩ := (addIdentity_257 Λ.q_pos ⟨e % Λ.q, Nat.mod_lt _ Λ.q_pos⟩ e).1 rfl
    rw [h₁, h₂]
  · intro r _ hr
    rw [(addIdentity_257 Λ.q_pos r e).2 hr, sub_self]

theorem pullIdentity_11 : (𝔟.pull Λ).rank = 𝔟.rank := by
  have hs : Function.Surjective (· / Λ.q) := fun m => ⟨Λ.q * m, Nat.mul_div_cancel_left m Λ.q_pos⟩
  unfold SaturatedFamily.rank
  simp only [pullEqAdd]
  exact hs.iSup_comp fun m => rank (𝔟.b (m + 1)) - rank (𝔟.b m)

theorem pullEqMul_3 (m : ℕ) : ((Λ.q * m : ℕ) : ℝ) * (𝔟.pull Λ).rank - rank ((𝔟.pull Λ).b (Λ.q * m)) =
    Λ.q * (m * 𝔟.rank - rank (𝔟.b m)) := by
  rw [pullIdentity_11, pullEqSum_3, Finset.sum_congr rfl fun r _ => by rw [mulEqM r.2 m]]
  simp
  ring

theorem pullIff_2 : (𝔟.pull Λ).HasFiniteDegree ↔ 𝔟.HasFiniteDegree := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C / Λ.q, ?_⟩
    rintro _ ⟨m, rfl⟩
    rw [le_div_iff₀ hq, mul_comm, ← pullEqMul_3]
    exact hC ⟨_, rfl⟩
  · rintro ⟨C, hC⟩
    refine ⟨Λ.q * C, ?_⟩
    rintro _ ⟨e, rfl⟩
    exact ((𝔟.pull Λ).monotoneGtMul (Nat.le_mul_of_pos_left e Λ.q_pos)).trans <|
      (pullEqMul_3 𝔟 Λ e).trans_le (mul_le_mul_of_nonneg_left (hC ⟨e, rfl⟩) hq.le)

theorem pullIdentity_2 : (𝔟.pull Λ).degree = Λ.q * 𝔟.degree := by
  by_cases h : 𝔟.HasFiniteDegree
  · exact tendsto_nhds_unique ((((pullIff_2 𝔟 Λ).2 h).tendstoGtAtTop_5.comp
      (Filter.tendsto_id.const_mul_atTop' Λ.q_pos)).congr (pullEqMul_3 𝔟 Λ))
      (h.tendstoGtAtTop_5.const_mul _)
  · unfold SaturatedFamily.degree
    rw [Real.iSup_of_not_bddAbove h, Real.iSup_of_not_bddAbove (mt (pullIff_2 𝔟 Λ).1 h), mul_zero]

theorem submatrixEqPow (p : K × K) (e : ℕ) (r : Fin Λ.q) : (monomialRow p e).submatrix id (comapDistinct e r) =
    (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - Λ.q * (lengthInProof Λ.q r e - 1))) • monomialRow (Λ.φ p.1, Λ.φ p.2) (lengthInProof Λ.q r e) := by
  ext u j
  have hj : (j : ℕ) < lengthInProof Λ.q r e := j.2
  have hlast : Λ.q * (lengthInProof Λ.q r e - 1) + r < e := (addIff_13 r.2).1 (by omega)
  have hmul : Λ.q * (j : ℕ) ≤ Λ.q * (lengthInProof Λ.q r e - 1) := Nat.mul_le_mul_left _ (by omega)
  have e₂ : e - 1 - (Λ.q * (j : ℕ) + r) = (e - 1 - r - Λ.q * (lengthInProof Λ.q r e - 1)) + Λ.q * (lengthInProof Λ.q r e - 1 - j) := by
    rw [Nat.mul_sub_left_distrib _ _ (j : ℕ)]
    omega
  simp only [Matrix.submatrix_apply, monomialRow, comapDistinct, Matrix.smul_apply, smul_eq_mul, Λ.apply_eq_pow]
  rw [e₂, pow_add, pow_add, pow_mul, pow_mul]
  ring

theorem pullIdentity_3 {p : K × K} (hp : p ≠ 0) : (𝔟.pull Λ).fiber p = 𝔟.fiber (Λ.φ p.1, Λ.φ p.2) := by
  refine aEqB_9 ?_ (le_of_eq (by rw [SaturatedFamily.tendstoNhdsUniqueEq _ hp, SaturatedFamily.tendstoNhdsUniqueEq _ (valueNeZero_107 Λ hp), pullIdentity_11]))
  refine iSup_le fun e => ?_
  rw [show (𝔟.pull Λ).b e = _ from pullEqApprox 𝔟.b e]
  refine bBound_6 (bijectiveGtComapDistinct Λ.q_pos e) fun r => ?_
  rw [submatrixEqPow]
  exact (SubmoduleSystem.Sub.matrixLeS _ _ _).trans (le_iSup_of_le _ le_rfl)

theorem powEqExpand_3 (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : rowPolynomial g i ^ Λ.q = expand K Λ.q (rowPolynomial (g.map Λ.φ) i) := by
  simpa [rowPolynomial] using powEqExpand Λ _ _

theorem truncEqCoeff (g : Matrix (Fin 2) (Fin 2) K) (n m : ℕ) (r' r : Fin Λ.q) :
    (trunc K n (Λ.q * m) * symPowMatrix g (Λ.q * m)).submatrix (comapDistinct n r') (comapDistinct _ r) =
      (rowPolynomial g 0 ^ (r : ℕ) * rowPolynomial g 1 ^ (Λ.q - 1 - r)).coeff r' •
        (trunc K (lengthInProof Λ.q r' n) (lengthInProof Λ.q r (Λ.q * m)) * symPowMatrix (g.map Λ.φ) (lengthInProof Λ.q r (Λ.q * m)) :
          Matrix (Fin _) (Fin _) K) := by
  have hL : lengthInProof Λ.q r (Λ.q * m) = m := mulEqM r.2 m
  have hdegImpl : (rowPolynomial g 0 ^ (r : ℕ) * rowPolynomial g 1 ^ (Λ.q - 1 - r)).natDegree < Λ.q := by
    refine (natDegree_mul_le_of_le (natDegree_pow_le_of_le _ (natDegreeLeOne ..))
      (natDegree_pow_le_of_le _ (natDegreeLeOne ..))).trans_lt ?_
    have := r.2
    omega
  have hf : ∀ j : Fin (lengthInProof Λ.q r (Λ.q * m)),
      rowPolynomial g 0 ^ (Λ.q * (j : ℕ) + r) * rowPolynomial g 1 ^ (Λ.q * m - 1 - (Λ.q * j + r)) =
        (rowPolynomial g 0 ^ (r : ℕ) * rowPolynomial g 1 ^ (Λ.q - 1 - r)) * expand K Λ.q
          (rowPolynomial (g.map Λ.φ) 0 ^ (j : ℕ) * rowPolynomial (g.map Λ.φ) 1 ^ (lengthInProof Λ.q r (Λ.q * m) - 1 - j)) := by
    intro j
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (j.2.trans_eq hL)
    have hm := congrArg (Λ.q * ·) hk
    have := r.2
    simp only [Nat.mul_add, Nat.mul_one] at hm
    have e₁ : Λ.q * m - 1 - (Λ.q * j + r) = (Λ.q - 1 - r) + Λ.q * k := by omega
    have e₂ : lengthInProof Λ.q r (Λ.q * m) - 1 - j = k := by omega
    simp only [_root_.map_mul, _root_.map_pow, ← powEqExpand_3]
    rw [e₁, e₂, pow_add, pow_add, ← pow_mul, ← pow_mul]
    ring
  rw [truncEqDistBound, truncEqDistBound]
  exact submatrixEqCoeff hdegImpl hf n r'

theorem pullEqFam {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (n : ℕ) :
    (𝔟.pull Λ).supportMemIdeal g n = GradedFamily.pull Λ.q (𝔟.supportMemIdeal (g.map Λ.φ)) n := by
  have hBallMembership_11 : (g.map Λ.φ).det ≠ 0 := (RingEquiv.map_det Λ.φ g).symm.trans_ne ((_root_.map_ne_zero _).2 hg)
  have hinv : (g.map Λ.φ)⁻¹ = g⁻¹.map Λ.φ := Matrix.inv_eq_left_inv <| by
    simp [← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hg)]
  refine aEqB_9 ?_ (le_of_eq ?_)
  · rw [pullEqApprox]
    refine iSup_le fun e => ?_
    refine le_trans (monotoneGtTrunc (chartImpl (𝔟.pull Λ) hg) n (Nat.le_mul_of_pos_left e Λ.q_pos)) ?_
    change (((𝔟.pull Λ).b (Λ.q * e)).comap (symPowMatrix g (Λ.q * e))).map (trunc K n (Λ.q * e)) ≤ _
    rw [comapSubmoduleEqMatrix hg, SubmoduleSystem.Sub.hIdentity, show (𝔟.pull Λ).b (Λ.q * e) = _ from pullEqApprox 𝔟.b _]
    refine bBound_6 (bijectiveGtComapDistinct Λ.q_pos _) fun r => ?_
    refine iffAppLe (comapDistinct n) fun r' => ?_
    rw [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp, truncEqCoeff]
    refine (SubmoduleSystem.Sub.matrixLeS _ _ _).trans (le_iSup_of_le (lengthInProof Λ.q r (Λ.q * e)) (le_of_eq ?_))
    rw [comapSubmoduleEqMatrix hBallMembership_11, SubmoduleSystem.Sub.hIdentity, hinv]
  · rw [pullEqSum_2 Λ.q_pos, mulIdentity_17 _ hg, pullIdentity_11]
    simp only [mulIdentity_17 𝔟 hBallMembership_11, ← Finset.sum_mul, ← Nat.cast_sum, icoEqExp Λ.q_pos]

theorem finCasesEq_2 (s : OnePoint K) : toZeroMatrix (Λ.up 1 s) = (toZeroMatrix s).map Λ.φ := by
  induction s using OnePoint.rec <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [toZeroMatrix, Frobenius.up]

end ComapEqTruncTheory
end BinaryForms
end ArithmeticProofFramework
