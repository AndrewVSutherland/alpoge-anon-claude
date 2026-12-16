module
public import P.ThetaNullHeights.PDerivationLifts.InfiniteConditionCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

open MvPolynomial

private theorem existsUnitPart {p : ℕ} [Fact p.Prime] {B R σ : Type} [CommRing B]
    [CommRing R] [CharP R p] [Fintype σ] [DecidableEq σ] (matrixInProof_959 : PrimeCharPCondition_49) {f : σ → B} {W : B}
    (F : PartDerivationExpandOnFunData ℤ f W) (π : B →+* R) {δ : B → R} (hδ : MapAddDepMapMulLeftEqAddData p π 1 δ) (hW : IsUnit (π W))
    (t : σ → R) : ∃ δ' : B → R, MapAddDepMapMulLeftEqAddData p π 1 δ' ∧ ∀ i, δ' (f i) = t i := by
  obtain ⟨hb, nonnegativeLeMax, hbf, hpf, -⟩ := matrixInProof_959 p B R σ f W F π δ hδ
  have hu := hW.pow p
  refine ⟨fun b => ↑hu.unit⁻¹ * (F.partInProof_2 p π δ b + ∑ i, t i * F.partInProof p π i b), ?_,
    fun j => ?_⟩
  · convert (hb.add (MapAddDepMapMulLeftEqAddData.mprInProof Finset.univ t (fun _ => 0) _ fun i _ => nonnegativeLeMax i)).algebraMapInProof_6
      (↑hu.unit⁻¹ : R) using 1
    rw [Finset.sum_eq_zero fun i _ => mul_zero (t i), add_zero, hu.val_inv_mul]
  · simp only [hbf, hpf, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      zero_add]
    rw [mul_left_comm, hu.val_inv_mul, mul_one]

theorem charPCharPOfInjectiveAlgebraMap_7 : ArithmeticAbelianHeightsCondition_373 := by
  intro matrixInProof_959 hFE hE hCF p _ k _ _ _ 𝒮 R _ _ _ M P l f Q κ hP hW hQ
  have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  have : CharP M.Total p := charP_of_injective_algebraMap M.subgroupGtArithmeticAction.injective p
  obtain ⟨δ₀, frameDim, ϖ, hδ₀, hϖ, hPl⟩ := hP
  rw [hPl l f]
  refine hCF k R 𝒮.Coord _ _ fun t => ?_
  obtain ⟨δ, hδ, hAevalAeval_2⟩ := existsUnitPart matrixInProof_959 (M.partDerivative f) M.subgroupGtArithmeticAction.base hδ₀
    (by rwa [M.hBaseEqCoord]) fun i => algebraMap k R (t i)
  obtain ⟨formsInProof_11, valuationAlgebraMap_7⟩ := hFE p _ _ _ _ _ _ _ _ M.subgroupGtArithmeticAction 1 δ hδ
  have logHeightLeFinrank := hE p 𝒮.dim 𝒮.order 𝒮.maxMaxCandidateOrder 𝒮.rank _ _ _ _ _ _ _ _ _ _ _ _ M.subgroupGtArithmeticAction M.subgroupGtArithmeticAction
    (.reflImpl _) M.funcDualNumber M.funcDualNumber 1 1 _ _ (M.partDerivative f) δ₀ (frameDim f) (ϖ f) δ formsInProof_11 l.1 l.2
    M.formForms ⟨fun _ => (one_smul _ _).symm, fun _ _ => by
      rw [BaseRedAlgebraMapOnFunData.OnFunMatrixMatrixOnFunData.reflIdentity, one_mul]; rfl⟩ hδ₀
    (hϖ f) (by rwa [BaseRedAlgebraMapOnFunData.OnFunMatrixMatrixOnFunData.reflImpl, RingHom.id_comp]) valuationAlgebraMap_7.reflImpl
  have hq := hQ δ formsInProof_11 hδ valuationAlgebraMap_7
  simp only [hAevalAeval_2] at hq logHeightLeFinrank
  simp only [BaseRedAlgebraMapOnFunData.OnFunMatrixMatrixOnFunData.reflImpl, one_pow, one_mul, Matrix.det_one, RingHom.id_apply,
    M.hBaseEqCoord] at logHeightLeFinrank
  rw [hq, eval_mul, eval_C, mul_assoc, ← logHeightLeFinrank]
  rfl

end Arithmetic.AbelianHeights.PDerivationLifts
