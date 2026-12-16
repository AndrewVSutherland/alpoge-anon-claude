module
public import P.EllipticGaloisImages.LargeImageFrames.Frame
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.PosPole
import all P.EllipticGaloisImages.AuxiliaryFunctions.LamNeZero

@[expose] public section

namespace Corollaries.LargeModPImage

open UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : matrixZMod_3 p}
  {F : matrixZMod_2 p → matrixZMod_2 p → ℍ → ℂ} {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → subringInProof_6 p}
  {m : matrixZMod_2 p → Fin r → Fin r → subringInProof_6 p} {R : matrixZMod_2 p → ℍ → ℍ → ℂ}

theorem coeffEqRange_2 (H : DetModularGroupCondition t N₀ m₀ c F) (ht : t ≠ 0) {ψ ψ' : matrixZMod_2 p} (hψ : ψ.det = t)
    (hψ' : ψ'.det = t) (k : ℤ) : c ψ' k 0 = c ψ k 0 := by
  have hu : IsUnit ψ.det := (hψ ▸ ht).isUnit
  have hg : (ψ' * ψ⁻¹).det = 1 := by
    rw [det_mul, hψ', ← hψ, mul_comm, det_nonsing_inv_mul_det _ hu]
  have h := (H.2.2 ψ hψ).2.2.2.2.2.2.2.1 ⟨ψ' * ψ⁻¹, hg⟩ 1 k 0
  simpa [Matrix.mul_assoc, nonsing_inv_mul _ hu] using h

theorem outPrime_39 (hF : PrimeMatrixCondition_3) (hJImpl : CorollariesCondition) (hO : AnalyticOrderAtOfComplexCondition) (hS : CardCondition_13)
    (H : DetModularGroupCondition t N₀ m₀ c F) (ht : t ≠ 0) (h : CoreMatrixZModSubringQParamData c m₀ N₀ t A r b β n m R) :
    DetAnalyticOrderAtCondition t R := by
  intro ψ ψ' τ₁ τ₂ hψ hψ' hX
  obtain ⟨s, hs, hsum⟩ := nullConditionEqUniv hJImpl hS H τ₁ τ₂
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hprodImpl := analyticOrderAtIdentity (Finset.univ.filter fun ψ : matrixZMod_2 p => ψ.det = t)
    (fun ψ (z : ℂ) => R ψ τ₁ (ofComplex z)) τ₂
    fun ψ hψ => h.analyticAtGtOfComplex (Finset.mem_filter.mp hψ).2 τ₁ τ₂
  simp only [h.prod_eq hJImpl H ht τ₁] at hprodImpl
  rw [analyticOrderAtEqIcc hO τ₁ τ₂ (pow_ne_zero _ hp0), hsum] at hprodImpl
  have hle := fun (φ : matrixZMod_2 p) (hφ : φ.det = t) =>
    addSumEraseCastAddLe _ _ (fun ψ => (24 * ∑ X ∈ s, mvPolynomialInProof_27 c ψ X).toNat)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ φ, hφ⟩)
      (fun ψ' hψ' => h.mvPolynomialLeAnalyticOrderAt hF H (Finset.mem_filter.mp hψ').2 τ₁ τ₂ s hs) hprodImpl.ge
  refine ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hle ψ' hψ'), (hle ψ hψ).trans
    (le_trans ?_ (h.mvPolynomialLeAnalyticOrderAt hF H hψ' τ₁ τ₂ s hs))⟩
  refine Nat.cast_le.2 (Int.toNat_le_toNat (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun X hXs => ?_) (by norm_num)))
  by_cases hM : SupportedCondition ψ X
  · unfold mvPolynomialInProof_27
    rw [hX X (hs X hXs).1 hM, coeffEqRange_2 H ht hψ hψ']
  · rw [(mvPolynomialIdentity_145 H hψ (hs X hXs).1.1).2 hM]
    exact (mvPolynomialIdentity_145 H hψ' (hs X hXs).1.1).1

theorem posPole_2 (hE : DenCofCondition) (hF : PrimeMatrixCondition_3) (hJImpl : CorollariesCondition) (hO : AnalyticOrderAtOfComplexCondition)
    (hSt : CardCondition_13) (hI : RedMDifferentiableCondition) (hL : PrimeZModCondition_12) (hH : ModularGroupRangeFilterCondition)
    (hD : RangeArithmeticFunctionCondition) (hS : ModularGroupLogCondition) : PrimeZModCondition_29 := by
  intro p _ t hp ht
  obtain ⟨N₀, m₀, c, F, H⟩ := hE p t hp ht
  obtain ⟨A, r, b, β, n, m, R, h⟩ := H.existsMatrixZModDet_2 hF hp ht
  exact ⟨N₀ / 50, A, r, b, β, n, m, R,
    { pos := h.pos
      pole := h.pole
      expansion := h.expansion
      integerInProof := h.integerInProof
      level := h.level
      tensor := h.tensor
      twist := h.twist
      continuousPlaceEq := h.continuousPlaceEq
      differentiableOnIdentity_2 := h.differentiableOnIdentity_2
      order := fun ψ τ₁ τ₂ s hψ hs => h.order ψ τ₁ τ₂ s hψ hs
      ne_zero := fun ψ τ₁ τ₂ hψ hX => h.lamNeZero hF hJImpl hO hSt H ht ψ τ₁ τ₂ hψ hX
      size := fun ψ τ₁ τ₂ hψ => h.size hJImpl hI hL hH hD hS H hp ht ψ τ₁ τ₂ hψ },
    outPrime_39 hF hJImpl hO hSt H ht h⟩

end Corollaries.LargeModPImage
