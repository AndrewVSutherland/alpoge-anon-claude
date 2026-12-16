module
public import P.ThetaIntegralModels.SiegelModularForms.HasSumFintypeSubfield

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData

private theorem leRflIdentity (m m' : arithmeticAbelianHeights g → ℤ) :
    leRfl_4 (m + m') = leRfl_4 m + leRfl_4 m' := by
  simp [leRfl_4, Finset.sum_add_distrib]

private theorem expIdentity_54 (M d d' : ℕ) (m m' : arithmeticAbelianHeights g → ℤ) (x : arithmeticAbelianHeights_4 g → ℂ) :
    expInProof_22 M (d + d') (m + m') x = expInProof_22 M d m x * expInProof_22 M d' m' x := by
  simp only [expInProof_22, pow_add, Pi.add_apply, Int.cast_add, add_mul, add_div, Finset.sum_add_distrib, mul_add,
    Complex.exp_add]
  ring

theorem LeRflOpensCondition.mul {L : Subfield ℂ} {M : ℕ} {F G : subalgebraOpens g} (hF : LeRflOpensCondition L M F)
    (hG : LeRflOpensCondition L M G) : LeRflOpensCondition L M (F * G) := by
  obtain ⟨I, d, m, a, ha, hm, hfin, hF⟩ := hF
  obtain ⟨J, d', m', b, hb, hm', hfin', hG⟩ := hG
  refine ⟨I × J, fun p => d p.1 + d' p.2, fun p => m p.1 + m' p.2, fun p => a p.1 * b p.2,
    fun p => L.mul_mem (ha p.1) (hb p.2), fun p => (hm p.1).add (hm' p.2), fun D B => ?_, fun x => ?_⟩
  · refine ((hfin D B).prod (hfin' D B)).subset ?_
    rintro ⟨i, j⟩ ⟨hd, ht⟩
    dsimp only at hd ht
    rw [leRflIdentity] at ht
    have h1 := leRflNonneg (hm i)
    have h2 := leRflNonneg (hm' j)
    simp only [Set.mem_prod, Set.mem_ofPred_eq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  · obtain ⟨hF1Impl, hMap_2⟩ := hF x
    obtain ⟨hG1Impl, hG2Impl⟩ := hG x
    have key : ∀ p : I × J, a p.1 * b p.2 * expInProof_22 M (d p.1 + d' p.2) (m p.1 + m' p.2) x.1 =
        a p.1 * expInProof_22 M (d p.1) (m p.1) x.1 * (b p.2 * expInProof_22 M (d' p.2) (m' p.2) x.1) := by
      intro p
      rw [expIdentity_54]
      ring
    simp only [key]
    refine ⟨?_, hMap_2.mul_norm hG2Impl⟩
    have hvImpl : (F * G).1 x = F.1 x * G.1 x := rfl
    rw [hvImpl, ← hF1Impl.tsum_eq, ← hG1Impl.tsum_eq, tsum_mul_tsum_of_summable_norm hMap_2 hG2Impl]
    exact (summable_mul_of_summable_norm hMap_2 hG2Impl).hasSum

end Arithmetic.AbelianHeights
