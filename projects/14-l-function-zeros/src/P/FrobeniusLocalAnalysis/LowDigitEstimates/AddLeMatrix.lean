module
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LocalResolutionDataLabAlgebraMapData

@[expose] public section

noncomputable section
namespace ArtinLSeries.NEqAdmTheory.AevalIffSymPosSingleDotProductData
open ArithmeticProofFramework RadialMetricAction

variable {X : Type*} [MetricSpace X] [RadialMetricAction X]

theorem matrixIdentity_1152 (x y : X) : conePairing x y = conePairing y x := by
  unfold conePairing; rw [dist_comm]; ring

theorem powLeMul_3 {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : |a - b| ≤ δ) :
    |a ^ 2 - b ^ 2| ≤ δ * (2 * a + δ) := by
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) h
  have h1 : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  rw [h1, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
  have hb' : b ≤ a + δ := by linarith [(abs_le.mp h).1]
  calc |a - b| * (a + b) ≤ δ * (a + b) := mul_le_mul_of_nonneg_right h (add_nonneg ha hb)
    _ ≤ δ * (2 * a + δ) := mul_le_mul_of_nonneg_left (by linarith) hδ

theorem matrixBound_131 {x y y' : X} {δ : ℝ} (h : dist y y' ≤ δ) :
    conePairing x y - δ * (radius x + 2 * radius y + δ) ≤ conePairing x y' := by
  have hn : |radius y - radius y'| ≤ δ := by
    unfold radius; exact le_trans (abs_dist_sub_le y y' 0) h
  have hd : |dist x y - dist x y'| ≤ δ := by
    rw [dist_comm x y, dist_comm x y']; exact le_trans (abs_dist_sub_le y y' x) h
  have hx : 0 ≤ radius x := dist_nonneg
  have hy : 0 ≤ radius y := dist_nonneg
  have h1 := powLeMul_3 hy (dist_nonneg : (0 : ℝ) ≤ dist y' 0) hn
  have h2 := powLeMul_3 (dist_nonneg : (0 : ℝ) ≤ dist x y) dist_nonneg hd
  have hxy : dist x y ≤ radius x + radius y := by
    unfold radius; calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle _ _ _
      _ = dist x 0 + dist y 0 := by rw [dist_comm 0 y]
  have hδ : 0 ≤ δ := le_trans dist_nonneg h
  have h2' : |dist x y ^ 2 - dist x y' ^ 2| ≤ δ * (2 * (radius x + radius y) + δ) :=
    le_trans h2 (mul_le_mul_of_nonneg_left (by linarith) hδ)
  unfold conePairing
  have e1 := (abs_le.mp h1).2
  have e2 := (abs_le.mp h2').1
  unfold radius at e1 e2 ⊢
  nlinarith [e1, e2]

theorem matrixBound_285 {x x' y : X} {δ : ℝ} (h : dist x x' ≤ δ) :
    conePairing x y - δ * (radius y + 2 * radius x + δ) ≤ conePairing x' y := by
  rw [matrixIdentity_1152 x y, matrixIdentity_1152 x' y]; exact matrixBound_131 h

theorem addLeMatrix_6 {Φ Φ' y y' : X} {δ₁ δ₂ G ε : ℝ} (h₁ : dist Φ' Φ ≤ δ₁) (h₂ : dist y' y ≤ δ₂)
    (h : G - ε ≤ conePairing Φ' y') :
    G - ε - δ₂ * (radius Φ' + 2 * radius y' + δ₂) - δ₁ * (radius y + 2 * radius Φ' + δ₁) ≤ conePairing Φ y := by
  have a := matrixBound_131 (x := Φ') h₂
  have b := matrixBound_285 (y := y) h₁
  linarith

end ArtinLSeries.NEqAdmTheory.AevalIffSymPosSingleDotProductData

end
