module
public import P.ThetaNullHeights.PDerivationLifts.MatrixConditionCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

private theorem MapAddDepMapMulLeftEqAddData.valueEqZero_813 {p : ℕ} {B A : Type} [CommRing B] [CommRing A]
    {ρ : B →+* A} {h : B → A} (hh : MapAddDepMapMulLeftEqAddData p ρ 0 h) (n : ℤ) : h n = 0 := by
  let G : B →+ A := AddMonoidHom.mk' h fun a b => by simp [hh.map_add]
  have : G.comp (Int.castAddHom B) = 0 := AddMonoidHom.ext_int (by simpa [G] using hh.matrixEqS)
  simpa [G] using DFunLike.congr_fun this n

theorem outPrime_13 : ArithmeticAbelianHeightsCondition_415 := by
  intro hTK p _ B R σ _ _ _ _ _ f W F π δ hδ
  have hp := (Fact.out : p.Prime).ne_zero
  have nonnegativeLeMax : ∀ i, MapAddDepMapMulLeftEqAddData p π 0 (F.partInProof p π i) := fun i => powGt_13 π (F.part i)
  refine ⟨?_, nonnegativeLeMax, fun j => ?_, fun i j => ?_, fun A _ _ x ε δ' hLe_2 b => ?_⟩
  · convert (hδ.algebraMapInProof_6 (π W ^ p)).intermediateFieldGt
      (MapAddDepMapMulLeftEqAddData.mprInProof Finset.univ (fun i => δ (f i)) 0 _ fun i _ => nonnegativeLeMax i) using 1
    · simp
    · rfl
  · simp [PartDerivationExpandOnFunData.partInProof_2, PartDerivationExpandOnFunData.partInProof, F.hPartIdentity, apply_ite, zero_pow hp, mul_comm]
  · simp only [PartDerivationExpandOnFunData.partInProof, F.hPartIdentity]
    split_ifs <;> simp [zero_pow hp]
  · have hh := hLe_2.intermediateFieldGt ((hδ.map x).algebraMapInProof_6 ε)
    rw [map_one, mul_one, sub_self] at hh
    obtain ⟨Λ, hΛ, hPowEqPowNonneg_11⟩ := hTK p ℤ B A (x.comp π) _ hh fun n => hh.valueEqZero_813 n
    have key := congrArg Λ (F.expand b)
    simp only [map_sum, hΛ, hPowEqPowNonneg_11, RingHom.comp_apply] at key
    have hsum : ∑ i, x (π (F.part i b)) ^ p * (δ' (f i) - ε * x (δ (f i))) =
        ∑ i, δ' (f i) * x (π (F.part i b)) ^ p - ε * ∑ i, x (δ (f i)) * x (π (F.part i b)) ^ p := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [PartDerivationExpandOnFunData.partInProof_2, PartDerivationExpandOnFunData.partInProof, map_sub, map_mul, map_pow, map_sum]
    linear_combination key + hsum

end Arithmetic.AbelianHeights.PDerivationLifts
