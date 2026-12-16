module
public import P.SzpiroConjecture.LSeriesBounds.SizeRoot
public import P.SzpiroConjecture.MinimalDiscriminants.GcdGcdPosOfNeZeroLeft
public import P.SzpiroConjecture.MinimalDiscriminants.OnePosFindGreatest
public import P.SzpiroConjecture.MinimalDiscriminants.CRelationKey
public import P.SzpiroConjecture.MinimalDiscriminants.SubNeZeroOneLeIffNeZero

@[expose] public section

namespace Corollaries

open AbcStatement Real

private theorem naturalInequalityAt_2 {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K)
    (h : NaturalInequalityAt ε K) : WeierstrassCurveIsGloballyMinimal_4 ε K :=
  onePosFindGreatest ε K hε hε' hK cRelationKey
    (subNeZeroOneLeIffNeZero ε K hε hε' hK (gcdGcdPosOfNeZeroLeft ε K h))

private theorem maxIdentity_88 (W : WeierstrassCurve ℤ) :
    maxInProof_4 (W.map (Int.castRingHom ℂ)) = max (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2) := by
  simp only [maxInProof_4, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Int.coe_castRingHom,
    Complex.norm_intCast, sq_abs]

private theorem maxLePow_36 {ε K : ℝ} (hG : WeierstrassCurveIsGloballyMinimal_4 ε K)
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hminImpl : IsGloballyMinimal W) :
    maxInProof_4 (W.map (Int.castRingHom ℂ)) ≤
      6 ^ 12 * (K * (36 * (corollariesInProof_3 W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) := by
  refine le_trans ?_ (hG W hΔ hminImpl)
  rw [maxIdentity_88]
  push_cast
  exact le_max_left _ _

private theorem powIdentity_512 {ε X : ℝ} (hε' : ε < 1 / 5) (hX : 0 ≤ X) :
    ((6 : ℝ) ^ 12 * X ^ (6 / (1 - 5 * ε))) ^ (1 / 12 : ℝ) =
      6 * X ^ (1 / (2 * (1 - 5 * ε))) := by
  have hNeInProof : (1 - 5 * ε) ≠ 0 := by linarith
  rw [mul_rpow (by positivity) (rpow_nonneg hX _), ← rpow_mul hX, ← rpow_natCast,
    ← rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
  congr 1
  · norm_num
  · congr 1
    field_simp
    ring

theorem mulNonnegRpowNonneg : NaturalInequalityAtWeierstrass := by
  intro ε K hε hε' hK hnatImpl W hΔ hminImpl
  have hS := maxLePow_36 (naturalInequalityAt_2 hε hε' hK hnatImpl) W hΔ hminImpl
  have hX : 0 ≤ K * (36 * (corollariesInProof_3 W : ℝ)) ^ (1 + ε) :=
    mul_nonneg (by linarith) (rpow_nonneg (by positivity) _)
  have hS0 : 0 ≤ maxInProof_4 (W.map (Int.castRingHom ℂ)) := by
    rw [maxIdentity_88]
    positivity
  calc maxInProof_4 (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ)
      ≤ (6 ^ 12 * (K * (36 * (corollariesInProof_3 W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε))) ^
          (1 / 12 : ℝ) := rpow_le_rpow hS0 hS (by norm_num)
    _ = sizeRoot ε K (corollariesInProof_3 W) := by
      rw [powIdentity_512 hε' hX, sizeRoot]

end Corollaries
