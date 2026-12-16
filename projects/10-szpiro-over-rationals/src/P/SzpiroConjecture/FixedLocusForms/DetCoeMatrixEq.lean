module
public import P.SzpiroConjecture.FixedLocusForms.MatrixGeneralLinearGroup

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem detCoeMatrixEq {N p : ℕ} [NeZero p] (g : ℍ → ℂ)
    (hg : ∀ γ ∈ Gamma0 (p * N), g ∣[(2 : ℤ)] γ = g) {δ : SL(2, ℤ)} (integerInProof_21 : (p : ℤ) ∣ δ 0 1)
    (hPowBound_86 : (N : ℤ) ∣ δ 1 0) :
    (g ∣[(2 : ℤ)] matrixGeneralLinearGroup_4 p) ∣[(2 : ℤ)] δ = g ∣[(2 : ℤ)] matrixGeneralLinearGroup_4 p := by
  obtain ⟨b, hb⟩ := integerInProof_21
  obtain ⟨c, hc⟩ := hPowBound_86
  have hdetImpl := δ.det_coe
  rw [Matrix.det_fin_two, hb, hc] at hdetImpl
  obtain ⟨δ', h00Impl, h01Impl, h10Impl, h11Impl⟩ : ∃ δ' : SL(2, ℤ), δ' 0 0 = δ 0 0 ∧ δ' 0 1 = b ∧
      δ' 1 0 = p * N * c ∧ δ' 1 1 = δ 1 1 :=
    ⟨⟨!![δ 0 0, b; p * N * c, δ 1 1], by rw [Matrix.det_fin_two_of]; linear_combination hdetImpl⟩,
      rfl, rfl, rfl, rfl⟩
  have hmem : δ' ∈ Gamma0 (p * N) := by
    rw [Gamma0_mem, h10Impl]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨c, by push_cast; ring⟩
  have hmat : matrixGeneralLinearGroup_4 p * (δ : GL (Fin 2) ℝ) = (δ' : GL (Fin 2) ℝ) * matrixGeneralLinearGroup_4 p := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrixIdentity_361, Matrix.mul_apply, Fin.sum_univ_two, hb, hc, h00Impl, h01Impl, h10Impl, h11Impl,
        Matrix.SpecialLinearGroup.map_apply_coe,
        RingHom.mapMatrix_apply, Matrix.map_apply] <;> ring
  rw [ModularForm.SL_slash, ← SlashAction.slash_mul, hmat, SlashAction.slash_mul,
    ← ModularForm.SL_slash, hg δ' hmem]

end Corollaries
