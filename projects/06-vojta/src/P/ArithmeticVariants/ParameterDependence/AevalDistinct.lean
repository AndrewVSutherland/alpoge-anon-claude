module
public import P.ArithmeticVariants.ParameterDependence.ArithmeticVariantsCondition
public import P.ArithmeticVariants.ParameterDependence.IsClosedIsOpenCondition
public import P.ArithmeticVariants.ParameterDependence.Lift
public import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ParameterDependence.SystemValuationCondition
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.Variants.Toolkit.ParameterDependence.SmulModByMonicModByMonicHomApplyTheory Arithmetic.Variants.Toolkit.ParameterDependence.ConstantHAbcStatementCondition
  Arithmetic.Variants.Toolkit.ParameterDependence.LocLocalTensorTensorData
open Fintype (card)

namespace DerivationPointCondition

section Eval
variable {κ K : Type} {s : ℕ} [CommRing K] (c : κ → K) (t : Fin s → K) (ϑ : K)

theorem mulIdentity_228 (p q : Polynomial (MvPolynomial (κ ⊕ Fin s) ℤ)) :
    evalDerivation c t ϑ (p * q) = evalDerivation c t ϑ p * evalDerivation c t ϑ q := Polynomial.eval₂_mul _ _

theorem sumIdentity_524 {ι : Type} (u : Finset ι) (p : ι → Polynomial (MvPolynomial (κ ⊕ Fin s) ℤ)) :
    evalDerivation c t ϑ (∑ j ∈ u, p j) = ∑ j ∈ u, evalDerivation c t ϑ (p j) := Polynomial.eval₂_finsetSum _ _ _ _

theorem prodIdentity_180 {ι : Type} (u : Finset ι) (p : ι → Polynomial (MvPolynomial (κ ⊕ Fin s) ℤ)) :
    evalDerivation c t ϑ (∏ j ∈ u, p j) = ∏ j ∈ u, evalDerivation c t ϑ (p j) := Polynomial.eval₂_finsetProd _ _ _ _

end Eval

variable {γ σ π : Type} [Fintype γ] [Fintype σ] {s r : ℕ} (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (emb : γ → π)

def polynomialMvPolynomial_5 : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  LocLocalTensorTensorData.lift emb (Polynomial.derivative 𝒮.W * 𝒮.B * ∏ l, 𝒮.A l)

def aevalDistinct_3 (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) (D : ℕ) (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) :
    Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  ∑ l, LocLocalTensorTensorData.lift emb (evalDistinct_2 (pderiv l ρ) 𝒮.A 𝒮.B D) * polynomialMvPolynomial_24 𝒮 emb Z l

variable {K : Type} [Field K] (p : π → K) (t : Fin s → K) (ϑ : K)

omit [Fintype γ] in
theorem embIdentity : evalDerivation p t ϑ (polynomialMvPolynomial_5 𝒮 emb) = evalDerivation (p ∘ emb) t ϑ (Polynomial.derivative 𝒮.W) *
    evalDerivation (p ∘ emb) t ϑ 𝒮.B * ∏ l, evalDerivation (p ∘ emb) t ϑ (𝒮.A l) := by
  rw [polynomialMvPolynomial_5, LocLocalTensorTensorData.elimIdentity_17, mulIdentity_228, mulIdentity_228, prodIdentity_180]

theorem aevalDistinctEqEmb (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) {D : ℕ} (hD : ∀ l, (pderiv l ρ).totalDegree ≤ D)
    (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (hB : evalDerivation (p ∘ emb) t ϑ 𝒮.B ≠ 0)
    (hW : evalDerivation (p ∘ emb) t ϑ (Polynomial.derivative 𝒮.W) ≠ 0) (hA : ∀ l, evalDerivation (p ∘ emb) t ϑ (𝒮.A l) ≠ 0) :
    evalDerivation p t ϑ (aevalDistinct_3 𝒮 emb ρ D Z) = evalDerivation (p ∘ emb) t ϑ 𝒮.B ^ (D + 2) *
      evalDerivation (p ∘ emb) t ϑ (Polynomial.derivative 𝒮.W) * ∑ l, aeval (𝒮.coordImpl (p ∘ emb) t ϑ) (pderiv l ρ) *
        (𝒮.coordImpl (p ∘ emb) t ϑ l * 𝒮.valuationIdentity_9 (p ∘ emb) t ϑ (fun k => derivationInProof_2 p t (Z k)) l) := by
  rw [aevalDistinct_3, sumIdentity_524, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hH : evalDerivation (p ∘ emb) t ϑ (evalDistinct_2 (pderiv l ρ) 𝒮.A 𝒮.B D) =
      evalDerivation (p ∘ emb) t ϑ 𝒮.B ^ D * aeval (𝒮.coordImpl (p ∘ emb) t ϑ) (pderiv l ρ) :=
    evalDistinctEqEval (derivationInProof_2 (p ∘ emb) t) ϑ _ _ _ (hD l) hB
  rw [mulIdentity_228, LocLocalTensorTensorData.elimIdentity_17, hH, embEqValuationIdentity 𝒮 emb p t ϑ Z l hW (hA l) hB, FieldCharZeroCharZeroData.coordImpl]
  field_simp
  ring


theorem embNeAevalDistinct (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) {D : ℕ} (hD : ∀ l, (pderiv l ρ).totalDegree ≤ D)
    (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) :
    (𝒮.RegularImpl (p ∘ emb) t ϑ → ∑ l, aeval (𝒮.coordImpl (p ∘ emb) t ϑ) (pderiv l ρ) *
      (𝒮.coordImpl (p ∘ emb) t ϑ l * 𝒮.valuationIdentity_9 (p ∘ emb) t ϑ (fun k => derivationInProof_2 p t (Z k)) l) = 0) ↔
    (evalDerivation (p ∘ emb) t ϑ 𝒮.W = 0 → evalDerivation p t ϑ (polynomialMvPolynomial_5 𝒮 emb) ≠ 0 →
      evalDerivation p t ϑ (aevalDistinct_3 𝒮 emb ρ D Z) = 0) := by
  constructor
  · intro h hPolynomialGtAlgebraMap hden
    rw [embIdentity] at hden
    obtain ⟨supportCoeff_38, hA⟩ := mul_ne_zero_iff.mp hden
    obtain ⟨hW, hB⟩ := mul_ne_zero_iff.mp supportCoeff_38
    rw [Finset.prod_ne_zero_iff] at hA
    rw [aevalDistinctEqEmb 𝒮 emb p t ϑ ρ hD Z hB hW fun l => hA l (Finset.mem_univ l),
      h ⟨hPolynomialGtAlgebraMap, hW, fun l => div_ne_zero (hA l (Finset.mem_univ l)) hB⟩, mul_zero]
  · rintro h ⟨hPolynomialGtAlgebraMap, hW, hc⟩
    by_cases hB : evalDerivation (p ∘ emb) t ϑ 𝒮.B = 0
    · exact Finset.sum_eq_zero fun l _ => absurd (by rw [FieldCharZeroCharZeroData.coordImpl, hB, div_zero]) (hc l)
    have hA : ∀ l, evalDerivation (p ∘ emb) t ϑ (𝒮.A l) ≠ 0 := fun l => (div_ne_zero_iff.mp (hc l)).1
    have hnum := h hPolynomialGtAlgebraMap (by
      rw [embIdentity]
      exact mul_ne_zero (mul_ne_zero hW hB) (Finset.prod_ne_zero_iff.mpr fun l _ => hA l))
    rw [aevalDistinctEqEmb 𝒮 emb p t ϑ ρ hD Z hB hW hA] at hnum
    exact (mul_eq_zero.mp hnum).resolve_left (mul_ne_zero (pow_ne_zero _ hB) hW)

theorem powIdentity_501 {x k : ℕ} (hx : 1 ≤ x) (hk : k ≤ x) :
    1 ≤ x ^ 3 ∧ x ≤ x ^ 3 ∧ x * x ≤ x ^ 3 ∧ k * x ≤ x ^ 3 ∧ k * (k * x) ≤ x ^ 3 ∧ x * (x * x) = x ^ 3 := by
  have h2 : x * x ≤ x ^ 3 :=
    calc x * x = x * x * 1 := by ring
      _ ≤ x * x * x := Nat.mul_le_mul_left _ hx
      _ = x ^ 3 := by ring
  have h1 : x ≤ x * x := Nat.le_mul_of_pos_right _ hx
  have hkx : k * x ≤ x * x := Nat.mul_le_mul_right _ hk
  refine ⟨hx.trans (h1.trans h2), h1.trans h2, h2, hkx.trans h2, ?_, by ring⟩
  calc k * (k * x) ≤ x * (x * x) := Nat.mul_le_mul hk hkx
    _ = x ^ 3 := by ring

omit [Fintype γ] in
theorem sizedEmb (hembImpl : Function.Injective emb) {x : ℕ} (hx : 2 ≤ x)
    (hl : card (σ ⊕ Fin r) ≤ x) (hW : SizedImpl x x 𝒮.W) (hB : SizedImpl x x 𝒮.B) (hA : ∀ l, SizedImpl x x (𝒮.A l)) :
    SizedImpl (128 * x ^ 3) (128 * x ^ 3) (polynomialMvPolynomial_5 𝒮 emb) := by
  have hprodImpl : SizedImpl (card (σ ⊕ Fin r) * x) (card (σ ⊕ Fin r) * (x + card (σ ⊕ Fin r) * x + 1))
      (∏ l, 𝒮.A l) := by
    have h := sumMemProd_4 𝒮.A hA (fun _ => 1) Finset.univ
    simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
    exact h
  have h := LocLocalTensorTensorData.sizedLift hembImpl (sizedInProof_3 (sizedInProof_3 (sizedDerivative hW) hB) hprodImpl)
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := powIdentity_501 (by omega) hl
  refine sizedInProof h ?_ ?_
  · linarith
  · nlinarith

theorem sizedAevalDistinct (hembImpl : Function.Injective emb) {x : ℕ} (hx : 2 ≤ x) (hγ : card γ ≤ x) (hs : s ≤ x)
    (hl : card (σ ⊕ Fin r) ≤ x) (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) (hρ : Bounded x ρ)
    (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (hZImpl : ∀ k, Bounded x (Z k)) (hW : SizedImpl x x 𝒮.W)
    (hB : SizedImpl x x 𝒮.B) (hA : ∀ l, SizedImpl x x (𝒮.A l)) :
    SizedImpl (128 * x ^ 3) (128 * x ^ 3) (aevalDistinct_3 𝒮 emb ρ (2 * x) Z) := by
  have htermImpl : ∀ l ∈ (Finset.univ : Finset (σ ⊕ Fin r)), SizedImpl (2 * x * x + 3 * x)
      (2 * x * (x + 2 * x * x + 1) + 2 * x + (9 * x + 5 + (card γ + s)) + (2 * x * x + 1))
      (LocLocalTensorTensorData.lift emb (evalDistinct_2 (pderiv l ρ) 𝒮.A 𝒮.B (2 * x)) * polynomialMvPolynomial_24 𝒮 emb Z l) := fun l _ =>
    sizedInProof_3 (LocLocalTensorTensorData.sizedLift hembImpl (sizedEvalDistinct (pderiv l ρ) (MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_5 hρ l) 𝒮.A 𝒮.B hA hB))
      (sizedCard 𝒮 hembImpl hZImpl hW hB l (hA l))
  obtain ⟨h1, h2, h3, h4, h5, h6Impl⟩ := powIdentity_501 (by omega) hl
  refine sizedInProof (sizedMembership _ _ htermImpl) ?_ ?_
  · nlinarith
  · rw [Finset.card_univ]
    nlinarith

theorem powBoundInProof_50 {a g : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) : 128 * (a + g + 2) ^ 3 ≤ G g := by
  refine le_trans ?_ (hG.2 g)
  have hx : 2 ≤ a + g + 2 := by omega
  calc 128 * (a + g + 2) ^ 3 ≤ (a + g + 2) ^ 7 * (a + g + 2) ^ 3 :=
        Nat.mul_le_mul_right _ ((show 128 = 2 ^ 7 by norm_num).trans_le (Nat.pow_le_pow_left hx 7))
    _ = (a + g + 2) ^ 10 := by ring
    _ ≤ (a + g + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)

end DerivationPointCondition

open DerivationPointCondition in
theorem cardCardSum_2 : MvPolynomialCardCondition_31 := by
  intro a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hS b i
  obtain ⟨hγ, hW, hB, hA, hρ⟩ := hS
  have hl : card (σ ⊕ Fin r) ≤ a := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact (Nat.le_succ _).trans ((Nat.le_self_pow (Nat.succ_ne_zero _) _).trans ha)
  have hσ : card σ ≤ a := by
    rw [Fintype.card_sum] at hl
    omega
  have hembImpl : Function.Injective (Sum.inl : γ → γ ⊕ CardCarrier_3 γ σ s r n) := Sum.inl_injective
  let Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ CardCarrier_3 γ σ s r n) ⊕ Fin s) ℤ :=
    Sum.elim (fun k => X (Sum.inl (Sum.inr (Sum.inl (b, k))))) 0
  have hZImpl : ∀ k, Bounded (a + g + 2) (Z k) := by
    rintro (k | k)
    · exact MvPolynomialBoundedDegreeCondition.boundedDegree (by omega) (MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial _)
    · exact MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_3 _
  have hx : 2 ≤ a + g + 2 := by omega
  have hW' : SizedImpl (a + g + 2) (a + g + 2) 𝒮.W := sizedInProof hW (by omega) (by omega)
  have hB' : SizedImpl (a + g + 2) (a + g + 2) 𝒮.B := sizedInProof hB (by omega) (by omega)
  have hA' : ∀ l, SizedImpl (a + g + 2) (a + g + 2) (𝒮.A l) := fun l => sizedInProof (hA l) (by omega) (by omega)
  have hG' := powBoundInProof_50 (g := g) hG
  refine ⟨polynomialMvPolynomial_5 𝒮 Sum.inl, aevalDistinct_3 𝒮 Sum.inl (ρ i) (2 * (a + g + 2)) Z,
    sizedInProof (sizedEmb 𝒮 Sum.inl hembImpl hx (by omega) hW' hB' hA') hG' hG',
    sizedInProof (sizedAevalDistinct 𝒮 Sum.inl hembImpl hx (by omega) (by omega) (by omega) (ρ i)
      (MvPolynomialBoundedDegreeCondition.boundedDegree (by omega) (hρ i)) Z hZImpl hW' hB' hA') hG' hG', ?_⟩
  intro S _ S' _ _ c u t ϑ
  have hD : ∀ l, (pderiv l (ρ i)).totalDegree ≤ 2 * (a + g + 2) := fun l =>
    (MvPolynomialBoundedDegreeCondition.pderivEqZero _ _).trans ((hρ i).1.trans (by omega))
  have hz : (fun k => derivationInProof_2 (algebraMap S S' ∘ Sum.elim c u) t (Z k)) = Sum.elim (algebraMap S S' ∘ cardInProof_32 u b) 0 := by
    funext k
    rcases k with k | k <;> simp [Z, derivationInProof_2, cardInProof_32]
  have h := embNeAevalDistinct 𝒮 Sum.inl (algebraMap S S' ∘ Sum.elim c u) t ϑ (ρ i) hD Z
  rw [hz] at h
  exact h

end Arithmetic.Variants.Toolkit.ParameterDependence.SystemValuationCondition
