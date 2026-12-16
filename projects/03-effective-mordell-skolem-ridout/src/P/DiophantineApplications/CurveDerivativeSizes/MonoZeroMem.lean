module
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition6

@[expose] public section

noncomputable section

namespace Corollaries.Curves

open Arithmetic.V

namespace CharZeroPointCondition_7

variable {L F : Type} [Field L] [Field F] (z : PointImpl L F)

private theorem pointEq {a : L} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [PointImpl.val, h]

private theorem addNePadicValRat {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [pointEq z ha, pointEq z hb, pointEq z (z.A.add_mem ha hb), ← map_add]
  rfl

private theorem algebraMapInProof_2 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [pointEq z ha, pointEq z hb, pointEq z (z.A.mul_mem ha hb), ← map_mul]
  rfl

private theorem mapNegNegMemEq {a : L} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [pointEq z ha, pointEq z (z.A.neg_mem ha), ← map_neg]
  rfl

private theorem valueEqZero_2 : z.val 0 = 0 := by
  rw [pointEq z z.A.zero_mem, ← map_zero z.φ]
  rfl

private theorem valuationEqOne : z.val 1 = 1 := by
  rw [pointEq z z.A.one_mem, ← map_one z.φ]
  rfl

end CharZeroPointCondition_7

open CharZeroPointCondition_7 in
theorem monoZeroMem : CharZeroPointCondition_7 := by
  intro L F M _ _ _ _ N S z hz
  refine ⟨{
    V := fun α ρ l => {a | a ∈ z.A ∧ z.val a ∈ S.V α ρ l}
    mono := fun α ρ ρ' l l' hρ hl a ha => ⟨ha.1, S.mono α ρ ρ' l l' hρ hl ha.2⟩
    zero_mem := fun α ρ l => ⟨z.A.zero_mem, by rw [valueEqZero_2]; exact S.zero_mem α ρ l⟩
    one_mem := ⟨z.A.one_mem, by rw [valuationEqOne]; exact S.one_mem⟩
    neg_mem := fun α ρ l a ha => ⟨z.A.neg_mem ha.1, by rw [mapNegNegMemEq z ha.1]; exact S.neg_mem α ρ l _ ha.2⟩
    add_mem := fun α ρ l a b ha hb =>
      ⟨z.A.add_mem ha.1 hb.1, by rw [addNePadicValRat z ha.1 hb.1]; exact S.add_mem α ρ l _ _ ha.2 hb.2⟩
    mul_mem := fun α β ρ ρ' l l' a b ha hb =>
      ⟨z.A.mul_mem ha.1 hb.1, by rw [algebraMapInProof_2 z ha.1 hb.1]; exact S.mul_mem α β ρ ρ' l l' _ _ ha.2 hb.2⟩
    inv_mem := fun j hj => by
      have e : algebraMap ℚ L (j : ℚ)⁻¹ = (j : L)⁻¹ := by simp
      refine ⟨e ▸ (hz j hj).1, ?_⟩
      rw [e, (hz j hj).2]
      simpa using S.inv_mem j hj }, fun α ρ l a => Iff.rfl⟩

end Corollaries.Curves
