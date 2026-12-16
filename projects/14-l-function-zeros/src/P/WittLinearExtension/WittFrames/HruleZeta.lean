module

public import P.WittLinearExtension.WittFrames.ArithmeticAllDegreesFormCondition
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.Framework.SubmoduleSystems.CAT0Geometry.RadialMetricAction
public import P.WittLinearExtension.WittFrames.DepthClip
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ComapSubmodule2

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework.PrimePowerModules (SubMatrixLowRelEqCases CondSuccCondition isHomogeneousInProof)

namespace ArithmeticAllDegreesFormCondition_10

variable {p : ℕ} [Fact p.Prime]

theorem matrixInProof_136 (σ : Type) [Fintype σ] [DecidableEq σ] : OrthonormalCondition (1 : Matrix σ σ (WittVectorSubfieldCarrier p)) := by
  have key : (fun α l => ((1 : Matrix σ σ (WittVectorSubfieldCarrier p)) α l).coeff 0) = fun α => Pi.single α (1 : ResidueGeometry.PrimeFieldClosure p) := by
    funext α l
    by_cases h : α = l
    · subst h; simp
    · simp [Matrix.one_apply_ne h, Ne.symm h]
  unfold OrthonormalCondition
  rw [key]
  convert (Pi.basisFun (ResidueGeometry.PrimeFieldClosure p) σ).linearIndependent using 1
  funext α
  rw [Pi.basisFun_apply]

theorem tNonpos_2 {t c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (h : ∀ ε > 0, ε ≤ 1 → t ≤ c * ε + d * ε * ε) :
    t ≤ 0 := by
  refine le_of_forall_pos_le_add fun e he => ?_
  set ε := min 1 (e / (c + d + 1))
  have hpos : 0 < ε := lt_min one_pos (div_pos he (by linarith))
  have h1 : ε ≤ 1 := min_le_left _ _
  have h2 : ε ≤ e / (c + d + 1) := min_le_right _ _
  have h3 : ε * (c + d + 1) ≤ e := (le_div_iff₀ (by linarith)).1 h2
  have h4 : d * ε * ε ≤ d * ε := by
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hd hpos.le)
    linarith
  have := h ε hpos h1
  nlinarith

theorem matrixMulLeMulOfNonnegLeft {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (x y x' y' : X) {ε : ℝ} (hx : dist x' x ≤ ε) (hy : dist y' y ≤ ε) :
    |conePairing x y - conePairing x' y'| ≤ radius x * ε + (radius y + ε) * ε := by
  have first : |conePairing x y - conePairing x y'| ≤ radius x * ε :=
    (matrixLeDist_2 x y y').trans (mul_le_mul_of_nonneg_left (by rwa [dist_comm]) (valueNonneg x))
  have hny : radius y' ≤ radius y + ε := by
    have := dist_triangle y' y 0
    simp only [RadialMetricAction.radius] at *
    linarith
  have second : |conePairing x y' - conePairing x' y'| ≤ (radius y + ε) * ε := by
    rw [matrixIdentity x y', matrixIdentity x' y']
    exact (matrixLeDist_2 y' x x').trans
      (mul_le_mul hny (by rwa [dist_comm]) dist_nonneg ((valueNonneg y').trans hny))
  calc |conePairing x y - conePairing x' y'| = |(conePairing x y - conePairing x y') + (conePairing x y' - conePairing x' y')| := by ring_nf
    _ ≤ |conePairing x y - conePairing x y'| + |conePairing x y' - conePairing x' y'| := abs_add_le _ _
    _ ≤ radius x * ε + (radius y + ε) * ε := add_le_add first second

end ArithmeticAllDegreesFormCondition_10

open ArithmeticAllDegreesFormCondition_10 in
theorem hruleZeta : ArithmeticAllDegreesFormCondition_10 := by
  intro hNlt p _ _ W n ζ ξ κ _ _ hex hrule htrImpl A σ _ _ _ _ Z w a b hZImpl hw
  obtain ⟨κ₁, l, hZetaDistinct⟩ := hex.zeta
  obtain ⟨E, hE, valuationAlgebraMap_5⟩ := htrImpl (I := Bool) (τ := fun _ => σ) Z w (fun _ => (1 : Matrix σ σ (WittVectorSubfieldCarrier p)))
    (fun i => if i then a else b) hZImpl hw fun _ => matrixInProof_136 σ
  have hG := hZetaDistinct.gram E a b hE
  set G := ∑ x, ∑ y, (a x : ℝ) * Ultralimits.cardEqT σ n κ x y * b y
  have key : ∀ ε > 0, ε ≤ 1 → |conePairing (ξ Z w a) (ξ Z w b) - G| ≤
      (radius (ξ Z w a) + radius (ξ Z w b)) * ε + 1 * ε * ε := by
    intro ε hε _
    obtain ⟨Φ, Ψ, hΦ, hΨ, _, hN⟩ := valuationAlgebraMap_5 ε hε
    have hIsHomogeneousGe : ∀ c : σ × Fin n → ℝ≥0, CondSuccCondition (isHomogeneousInProof hΦ (ξ E 1 c)) (ξ Z w c) ε →
        dist (isHomogeneousInProof hΦ (ζ E c)) (ξ Z w c) ≤ ε := fun c h => by
      rw [hrule.base E c hE] at h
      exact (hNlt p W.M fun _ => isHomogeneousInProof hΦ (ζ E c)).2.2 _ _ ε W.mass hε.le h
    have uniformPointsSucc := hIsHomogeneousGe a (by simpa using hN true)
    have dbImpl := hIsHomogeneousGe b (by simpa using hN false)
    have hip : conePairing (isHomogeneousInProof hΦ (ζ E a)) (isHomogeneousInProof hΦ (ζ E b)) = G := by
      rw [FiniteMassSubmoduleSystem.matrixIdentity_43]; exact hG
    have := matrixMulLeMulOfNonnegLeft (ξ Z w a) (ξ Z w b) _ _ uniformPointsSucc dbImpl
    rw [hip] at this
    nlinarith
  have h0 := tNonpos_2 (add_nonneg (valueNonneg _) (valueNonneg _)) zero_le_one key
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

end ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
