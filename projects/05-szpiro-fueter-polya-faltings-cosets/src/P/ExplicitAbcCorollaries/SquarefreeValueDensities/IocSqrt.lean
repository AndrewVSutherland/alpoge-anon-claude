module
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.IccCardCondition

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries
open Polynomial

namespace IccEvalCondition

private theorem powDivisibility_108 {e d k : ℕ} (hk : 2 ≤ k) (he : e ∣ d) : (e : ℤ) ^ 2 ∣ (d : ℤ) ^ k :=
  (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr he) 2).trans (pow_dvd_pow _ hk)

private theorem iocMembership_4 (hD : PrimeFactorsCondition) (f : ℤ[X]) {k Y X m d : ℕ} (hk : 2 ≤ k) (hY : 1 ≤ Y)
    (realInProof_58 : m ≤ X) (hf : f.eval ((m : ℕ) : ℤ) ≠ 0) (differentiableOnBall_3 : Y < d) (hd : Squarefree d)
    (hdvd : (d : ℤ) ^ k ∣ f.eval ((m : ℕ) : ℤ)) :
    EvalPrimeCondition f m ∨ ∃ e ∈ Finset.Ioc Y (Y * Nat.sqrt X), Squarefree e ∧ (e : ℤ) ^ 2 ∣ f.eval ((m : ℕ) : ℤ) := by
  by_cases hbig : ∃ p ∈ d.primeFactors, Nat.sqrt X < p
  · obtain ⟨p, hp, hpX⟩ := hbig
    refine Or.inl ⟨hf, p, Nat.prime_of_mem_primeFactors hp, ?_, ?_⟩
    · exact lt_of_le_of_lt realInProof_58 (Nat.sqrt_lt'.mp hpX)
    · exact (powDivisibility_108 hk (Nat.dvd_of_mem_primeFactors hp)).trans hdvd
  · push Not at hbig
    obtain ⟨e, hed, hDifferentiableOnIdentity, hMulEqMulNonneg_6⟩ := hD d Y (Nat.sqrt X) hY differentiableOnBall_3 hbig
    exact Or.inr ⟨e, Finset.mem_Ioc.mpr ⟨hDifferentiableOnIdentity, hMulEqMulNonneg_6⟩, hd.squarefree_of_dvd hed, (powDivisibility_108 hk hed).trans hdvd⟩

end IccEvalCondition

open IccEvalCondition in
theorem iocSqrt (hD : PrimeFactorsCondition) : IccEvalCondition := by
  classical
  intro f k Y X hk hY
  set T := (Finset.Ioc Y (Y * Nat.sqrt X)).filter Squarefree with hT
  have hsub : {m ∈ Finset.Icc 1 X | f.eval ((m : ℕ) : ℤ) ≠ 0 ∧
        ∃ d : ℕ, Y < d ∧ Squarefree d ∧ (d : ℤ) ^ k ∣ f.eval ((m : ℕ) : ℤ)} ⊆
      {m ∈ Finset.Icc 1 X | EvalPrimeCondition f m} ∪
        T.biUnion fun e => {m ∈ Finset.Icc 1 X | ((e ^ 2 : ℕ) : ℤ) ∣ f.eval ((m : ℕ) : ℤ)} := by
    intro m hm
    obtain ⟨hmI, hf, d, differentiableOnBall_3, hd, hdvd⟩ := Finset.mem_filter.mp hm
    rcases iocMembership_4 hD f hk hY (Finset.mem_Icc.mp hmI).2 hf differentiableOnBall_3 hd hdvd with hb | ⟨e, he, hsq, hdivImpl⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmI, hb⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hsq⟩, ?_⟩)
      exact Finset.mem_filter.mpr ⟨hmI, by push_cast; exact hdivImpl⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  refine add_le_add le_rfl ((Finset.card_biUnion_le).trans ?_)
  rfl

end Arithmetic.PolynomialAbcCorollaries
