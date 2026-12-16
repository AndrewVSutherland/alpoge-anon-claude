import P.VojtaSharpForm.TangentSpaceHeights.ArithmeticCondition
import P.VojtaSharpForm.GermDepthBounds.GermCoeProp
import P.ArithmeticVariants.GrowthSteps.Specialise

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MvPolynomialBoundedDegreeCondition
open AbcStatement (ht)
open Fintype (card)

namespace VariantsHeightTransferCondition_2

theorem elimIdentity {R R' γ ι : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (c : γ → R) (x : ι → R) (Θ : R)
    (f : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : φ (evalDerivation c x Θ f) = evalDerivation (φ ∘ c) (φ ∘ x) (φ Θ) f := by
  unfold evalDerivation
  rw [Polynomial.hom_eval₂]
  congr 1
  refine MvPolynomial.ringHom_ext (fun m => by simp [derivationInProof_2]) fun i => ?_
  cases i <;> simp [derivationInProof_2]

section Point
variable {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PointImpl K F)

theorem algebraMapMulInvCancelMem_3 (hz : Arithmetic.V.EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData z) {y : K} (hy : y ∈ z.A) (h : z.val y ≠ 0) :
    y⁻¹ ∈ z.A ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have hi := hz y hy h
  have hy0 : y ≠ 0 := fun h0 => h (by rw [h0]; exact valueEqZero_2 z)
  have e := algebraMapInProof_2 z hy hi
  rw [mul_inv_cancel₀ hy0, valuationEqOne] at e
  exact ⟨hi, (inv_eq_of_mul_eq_one_right e.symm).symm⟩

theorem mvPolynomialIdentity_17 (hz : Arithmetic.V.EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData z) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) (h : z.val y ≠ 0) :
    x / y ∈ z.A ∧ z.val (x / y) = z.val x / z.val y := by
  obtain ⟨hi, hvImpl⟩ := algebraMapMulInvCancelMem_3 z hz hy h
  rw [div_eq_mul_inv, div_eq_mul_inv, algebraMapInProof_2 z hx hi, hvImpl]
  exact ⟨z.A.mul_mem hx hi, rfl⟩

theorem algebraMapIdentity_79 [CharZero K] [CharZero F] (hz : Arithmetic.V.EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData z) (q : ℚ) :
    algebraMap ℚ K q ∈ z.A ∧ z.val (algebraMap ℚ K q) = algebraMap ℚ F q := by
  have hd : ((q.den : ℕ) : K) ∈ z.A := natCast_mem z.A _
  have hRangeNotMem : z.val ((q.den : ℕ) : K) ≠ 0 := by rw [padicValNatIdentity]; exact Nat.cast_ne_zero.2 q.den_nz
  have hn : ((q.num : ℤ) : K) ∈ z.A := intCast_mem z.A _
  have e : algebraMap ℚ K q = (q.num : K) / (q.den : K) := by rw [← Rat.cast_def]; exact eq_ratCast _ q
  obtain ⟨h1, h2⟩ := mvPolynomialIdentity_17 z hz hn hd hRangeNotMem
  rw [e, h2, padicValIntIdentity, padicValNatIdentity, eq_ratCast (algebraMap ℚ F) q, Rat.cast_def]
  exact ⟨h1, rfl⟩

end Point

theorem elimIdentitySubtypeMem {K F γ ι : Type} [Field K] [Field F] (z : Arithmetic.V.PointImpl K F) (c : γ → K) (x : ι → K) (Θ : K)
    (hc : ∀ k, c k ∈ z.A) (hx : ∀ i, x i ∈ z.A) (hΘ : Θ ∈ z.A) (f : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalDerivation c x Θ f ∈ z.A ∧ z.val (evalDerivation c x Θ f) = evalDerivation (z.val ∘ c) (z.val ∘ x) (z.val Θ) f := by
  have e : ((evalDerivation (fun k => (⟨c k, hc k⟩ : z.A)) (fun i => ⟨x i, hx i⟩) ⟨Θ, hΘ⟩ f : z.A) : K) =
      evalDerivation c x Θ f := elimIdentity z.A.subtype _ _ _ f
  refine ⟨by rw [← e]; exact Subtype.coe_prop _, ?_⟩
  rw [← e, evalIdentity_13, elimIdentity]
  congr 1
  · funext k; exact (evalIdentity_13 z ⟨c k, hc k⟩).symm
  · funext i; exact (evalIdentity_13 z ⟨x i, hx i⟩).symm
  · exact (evalIdentity_13 z ⟨Θ, hΘ⟩).symm

def elimInr_69 {γ : Type} {s : ℕ} : Option (γ ⊕ Fin s) → γ ⊕ Option (Fin s) :=
  fun o => o.elim (.inr none) (Sum.map id some)

theorem evalDerivationEqDerivation_5 {γ S : Type} {s : ℕ} [CommRing S] (c : γ → S) (t : Fin s → S) (Θ : S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : evalDerivation c t Θ f =
      derivationInProof_2 c (fun o : Option (Fin s) => o.elim Θ t) (rename elimInr_69 ((optionEquivLeft ℤ (γ ⊕ Fin s)).symm f)) := by
  have hvImpl : Sum.elim c (fun o : Option (Fin s) => o.elim Θ t) ∘ elimInr_69 = fun o => o.elim Θ (Sum.elim c t) := by
    funext o
    rcases o with _ | k | i <;> rfl
  rw [Arithmetic.Variants.Toolkit.UniformEffectiveAlgebra.DegreeDerivativeLtTotalDegreeLeOfTheory.derivationEqAeval_3, aeval_rename, hvImpl,
    Arithmetic.Variants.Toolkit.UniformEffectiveAlgebra.DegreeDerivativeLtTotalDegreeLeOfTheory.aevalEqEvalDerivation]

theorem sizeIdentity_15 (L : ℕ) : size (L + 3) = size L ^ 8 := by
  unfold size
  rw [pow_add, pow_mul]
  norm_num

theorem mLeSize {L m : ℕ} (h : m ≤ 64 * size L ^ 2) : m ≤ size (L + 3) := by
  rw [sizeIdentity_15]
  have h6Impl : 64 ≤ size L ^ 6 := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ size L ^ 6 := Nat.pow_le_pow_left (sizeBound_4 L) 6
  calc m ≤ 64 * size L ^ 2 := h
    _ ≤ size L ^ 6 * size L ^ 2 := Nat.mul_le_mul_right _ h6Impl
    _ = size L ^ 8 := by ring

theorem sizeBoundPowLePowRight {F : Type} [Field F] (𝒢 : Germ F) {a X L L' k k' : ℕ} (h : 𝒢.IntermediateFieldValMaskMaskData a X L k) (ha : a ≤ L')
    (hL : L' + dimInProof a k' ≤ L + dimInProof a k) : 𝒢.IntermediateFieldValMaskMaskData a X L' k' :=
  ⟨h.1, ha, h.2.2.1, fun H hH hs => h.2.2.2 H hH (sizeInProof_2 (by have := h.2.2.1; omega) le_rfl (sizeBound_2 hL) hs)⟩

theorem evalDerivationNeZero_2 {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) (injectiveAlgebraMap_25 : CharZeroGermCondition) (hRP : CharZeroGermCondition_10)
    {γ : Type} [Fintype γ] {a X L s N : ℕ} (j : Fin s ≃ Fin 𝒢.s) (c : γ → ℚ) (ϑ : 𝒢.K) (hr : 𝒢.IntermediateFieldValMaskMaskData a X L 3)
    (hγ : card γ ≤ size (L + 3)) (hc : ∀ k, ht (c k) ≤ size L * Real.log X) (hValuePos_4 : 𝒢.CoeffEvalCondition X L ϑ)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (hf : NatDegreeBoundedDegreeCondition N f) (hN : 2 * N + 1 ≤ size (L + 3))
    (h0 : evalDerivation (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ f ≠ 0) :
    𝒢.z.val (evalDerivation (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ f) ≠ 0 := by
  have hX : 2 ≤ X := hr.2.2.1
  have hX1 : 1 ≤ X := by omega
  have hALeL : a ≤ L := hr.2.1
  have differentiableOnEqExp : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX1)
  have hsj : s = 𝒢.s := by simpa using Fintype.card_congr j
  have hT := ((injectiveAlgebraMap_25 F 𝒢 a X L).2.1 hX).2
  have hP := hRP F γ (Option (Fin s)) 𝒢 a X (L + 3) c (fun o => o.elim ϑ (𝒢.T ∘ j))
    (rename elimInr_69 ((optionEquivLeft ℤ (γ ⊕ Fin s)).symm f)) hr.1 (by omega) hX
    (by rw [Fintype.card_option, Fintype.card_fin]; have := hr.1; omega) hγ
    (fun k => (hc k).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast sizeBound_2 (by omega)) differentiableOnEqExp))
    (fun o => by
      rcases o with _ | i
      · exact 𝒢.sizedInProof_2 hX1 le_rfl (by omega) hValuePos_4
      · exact 𝒢.sizedInProof_2 hX1 le_rfl (by omega) (hT (j i)))
    (boundedDegree hN (boundedDegreeRename
      (Arithmetic.Variants.Toolkit.UniformEffectiveAlgebra.DegreeDerivativeLtTotalDegreeLeOfTheory.boundedDegreeOptionEquivLeft_3 hf) _))
  rw [← evalDerivationEqDerivation_5] at hP
  have pNat_3 : 𝒢.IntermediateFieldValMaskMaskData a X (L + 3 + dimInProof a 2) 0 := by
    refine sizeBoundPowLePowRight 𝒢 hr (by omega) ?_
    have h3 : dimInProof a 3 = 1000 * (a + 1) * dimInProof a 2 := dimIdentity_5 a 2
    have h1 := dimPos a 2
    have h2 : dimInProof a 2 ≤ (a + 1) * dimInProof a 2 := Nat.le_mul_of_pos_left _ (by omega)
    rw [dimEqOne, h3, mul_assoc]
    generalize (a + 1) * dimInProof a 2 = Q at h2 ⊢
    omega
  exact ((injectiveAlgebraMap_25 F 𝒢 a X (L + 3 + dimInProof a 2)).2.2.2.2.1 _ pNat_3 hP).1 h0

theorem coordEqValuationIdentity (hDS : Arithmetic.Variants.Toolkit.ParameterDependence.DerivationPolynomialCondition) {γ σ S : Type} [Fintype γ] [Fintype σ]
    [DecidableEq σ] [Field S] {s r : ℕ} (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (D : Derivation ℤ S S) (c : γ → S) (t : Fin s → S)
    (ϑ : S) (h : 𝒮.RegularImpl c t ϑ) (l : σ ⊕ Fin r) :
    D (𝒮.coordImpl c t ϑ l) / 𝒮.coordImpl c t ϑ l = 𝒮.valuationIdentity_9 c t ϑ (Sum.elim (D ∘ c) (D ∘ t)) l := by
  obtain ⟨hW, hW', hx⟩ := h
  have hB : evalDerivation c t ϑ 𝒮.B ≠ 0 := fun h0 => hx l (by simp [FieldCharZeroCharZeroData.coordImpl, h0])
  have hA : evalDerivation c t ϑ (𝒮.A l) ≠ 0 := fun h0 => hx l (by simp [FieldCharZeroCharZeroData.coordImpl, h0])
  have hxl := hx l
  have key : 𝒮.coordImpl c t ϑ l * evalDerivation c t ϑ 𝒮.B = evalDerivation c t ϑ (𝒮.A l) := by
    simp [FieldCharZeroCharZeroData.coordImpl, div_mul_cancel₀ _ hB]
  have hD := congrArg D key
  rw [D.leibniz, smul_eq_mul, smul_eq_mul] at hD
  simp only [FieldCharZeroCharZeroData.valuationIdentity_9, ← hDS γ σ S s r 𝒮 D c t ϑ _ hW hW']
  field_simp
  rw [← hD, ← key]
  ring

theorem valuationIdentityIdentity_114 {K F γ σ : Type} [Field K] [Field F] [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}
    (z : Arithmetic.V.PointImpl K F) (hz : Arithmetic.V.EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData z) (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → K) (t : Fin s → K)
    (ϑ : K) (hc : ∀ k, c k ∈ z.A) (ht : ∀ i, t i ∈ z.A) (hValuePos_4 : ϑ ∈ z.A) (hK : 𝒮.RegularImpl c t ϑ)
    (hF : 𝒮.RegularImpl (z.val ∘ c) (z.val ∘ t) (z.val ϑ)) (w : γ ⊕ Fin s → K) (hw : ∀ k, w k ∈ z.A) (l : σ ⊕ Fin r) :
    z.val (𝒮.valuationIdentity_9 c t ϑ w l) = 𝒮.valuationIdentity_9 (z.val ∘ c) (z.val ∘ t) (z.val ϑ) (z.val ∘ w) l := by
  have hvImpl := elimIdentitySubtypeMem z c t ϑ hc ht hValuePos_4
  rw [Arithmetic.Variants.Toolkit.ParameterDependence.MvPolynomialCharZeroCondition_2.valuationIdentityEqSum_2 𝒮 hK,
    Arithmetic.Variants.Toolkit.ParameterDependence.MvPolynomialCharZeroCondition_2.valuationIdentityEqSum_2 𝒮 hF]
  have hN := algebraMapEqSum z Finset.univ
    (fun k => w k * evalDerivation c t ϑ (Arithmetic.Variants.Toolkit.ParameterDependence.MvPolynomialCharZeroCondition_2.polynomialMvPolynomial_4 𝒮 k l))
    fun k _ => z.A.mul_mem (hw k) (hvImpl _).1
  have hm := z.A.mul_mem (hvImpl (𝒮.A l)).1 (hvImpl 𝒮.B).1
  have hMaxBound_2 : Arithmetic.Variants.Toolkit.ParameterDependence.MvPolynomialCharZeroCondition_2.valuationEqSubring 𝒮 c t ϑ l ∈ z.A ∧
      z.val (Arithmetic.Variants.Toolkit.ParameterDependence.MvPolynomialCharZeroCondition_2.valuationEqSubring 𝒮 c t ϑ l) =
        Arithmetic.Variants.Toolkit.ParameterDependence.MvPolynomialCharZeroCondition_2.valuationEqSubring 𝒮 (z.val ∘ c) (z.val ∘ t) (z.val ϑ) l := by
    unfold Arithmetic.Variants.Toolkit.ParameterDependence.MvPolynomialCharZeroCondition_2.valuationEqSubring
    refine ⟨z.A.mul_mem hm (hvImpl _).1, ?_⟩
    rw [algebraMapInProof_2 z hm (hvImpl _).1, algebraMapInProof_2 z (hvImpl _).1 (hvImpl _).1, (hvImpl _).2, (hvImpl _).2, (hvImpl _).2]
  have hD0 : z.val (Arithmetic.Variants.Toolkit.ParameterDependence.MvPolynomialCharZeroCondition_2.valuationEqSubring 𝒮 c t ϑ l) ≠ 0 := by
    rw [hMaxBound_2.2]
    exact Arithmetic.Variants.Toolkit.ParameterDependence.MvPolynomialCharZeroCondition_2.conjNeZero 𝒮 hF l
  rw [(mvPolynomialIdentity_17 z hz hN.1 hMaxBound_2.1 hD0).2, hN.2, hMaxBound_2.2]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [algebraMapInProof_2 z (hw k) (hvImpl _).1, (hvImpl _).2]; rfl

section Values
variable {F γ σ : Type} [Field F] [CharZero F] [Fintype γ] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F) {a X L s r : ℕ}
  (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K) (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K)

theorem evalDerivationIdentity_3 (hValuePos_4 : ϑ ∈ 𝒢.z.A) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalDerivation (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ f ∈ 𝒢.z.A ∧
      𝒢.z.val (evalDerivation (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ f) =
      evalDerivation (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) f := by
  have hq := fun q : ℚ => algebraMapIdentity_79 (K := 𝒢.K) 𝒢.z 𝒢.isLocal q
  have h := elimIdentitySubtypeMem 𝒢.z (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ (fun k => (hq (c k)).1) (fun i => 𝒢.mem (j i)) hValuePos_4 f
  have hcvImpl : 𝒢.z.val ∘ (algebraMap ℚ 𝒢.K ∘ c) = algebraMap ℚ F ∘ c := funext fun k => (hq (c k)).2
  rwa [hcvImpl] at h

theorem regularIdentity (injectiveAlgebraMap_25 : CharZeroGermCondition) (hRP : CharZeroGermCondition_10) (hr : 𝒢.IntermediateFieldValMaskMaskData a X L 3) (hu : 𝒢.FieldIdentitySubmatrixCondition a X L ξ)
    (hS : 𝒮.CardNatAbsCondition 0 (size L)) (hc : ∀ k, ht (c k) ≤ size L * Real.log X) (hValuePos_4 : 𝒢.CoeffEvalCondition X L ϑ)
    (hgen : AlgebraicIndependentAlgebraMap_2 𝒮 c (𝒢.T ∘ j) ϑ ξ) :
    𝒮.RegularImpl (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) ∧
      𝒮.coordImpl (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) = 𝒢.z.val ∘ ξ := by
  obtain ⟨-, -, hreg, hcoord⟩ := hgen
  have hvImpl := evalDerivationIdentity_3 𝒢 j c ϑ hValuePos_4.1
  have hγ : card γ ≤ size (L + 3) := hS.1.trans (sizeBound_2 (by omega))
  have hg := sizeBound_4 L
  have hIntermediateFieldIdentity_18 : ∀ l, 𝒮.coordImpl (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) l = 𝒢.z.val (ξ l) := by
    intro l
    have hx := hreg.2.2 l
    have hB : evalDerivation (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ 𝒮.B ≠ 0 := fun h0 => hx (by simp [FieldCharZeroCharZeroData.coordImpl, h0])
    have hOneBound_30 := evalDerivationNeZero_2 𝒢 injectiveAlgebraMap_25 hRP j c ϑ hr hγ hc hValuePos_4 _ hS.2.2.1
      (mLeSize (by nlinarith)) hB
    rw [← hcoord]
    simp only [FieldCharZeroCharZeroData.coordImpl]
    rw [(mvPolynomialIdentity_17 𝒢.z 𝒢.isLocal (hvImpl (𝒮.A l)).1 (hvImpl 𝒮.B).1 hOneBound_30).2, (hvImpl (𝒮.A l)).2, (hvImpl 𝒮.B).2]
  refine ⟨⟨?_, ?_, fun l => ?_⟩, funext hIntermediateFieldIdentity_18⟩
  · rw [← (hvImpl 𝒮.W).2, hreg.1, valueEqZero_2]
  · rw [← (hvImpl _).2]
    exact evalDerivationNeZero_2 𝒢 injectiveAlgebraMap_25 hRP j c ϑ hr hγ hc hValuePos_4 _
      (Arithmetic.Variants.Toolkit.UniformEffectiveAlgebra.DegreeDerivativeLtTotalDegreeLeOfTheory.polynomialDerivative hS.2.1) (mLeSize (by nlinarith))
      hreg.2.1
  · rw [hIntermediateFieldIdentity_18]
    exact (hu.2 l).2

end Values

section LocLocalTensorTensorData
variable {F γ σ : Type} [Field F] [CharZero F] [Fintype γ] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F) {a X L s r : ℕ}
  (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K) (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K)

theorem valuationIdentityIdentity_136 (hDS : Arithmetic.Variants.Toolkit.ParameterDependence.DerivationPolynomialCondition) (hgen : AlgebraicIndependentAlgebraMap_2 𝒮 c (𝒢.T ∘ j) ϑ ξ)
    (i : Fin s) (l : σ ⊕ Fin r) :
    𝒮.valuationIdentity_9 (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ (Sum.elim 0 (Pi.single i 1)) l = 𝒢.D (j i) (ξ l) / ξ l := by
  obtain ⟨-, -, hreg, hcoord⟩ := hgen
  have h := coordEqValuationIdentity hDS 𝒮 ((𝒢.D (j i)).restrictScalars ℤ) _ _ _ hreg l
  have hw : Sum.elim (((𝒢.D (j i)).restrictScalars ℤ) ∘ (algebraMap ℚ 𝒢.K ∘ c))
      (((𝒢.D (j i)).restrictScalars ℤ) ∘ (𝒢.T ∘ j)) = (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → 𝒢.K) := by
    funext k
    rcases k with k | i'
    · exact (𝒢.D (j i)).map_algebraMap (c k)
    · change 𝒢.D (j i) (𝒢.T (j i')) = (Pi.single i 1 : Fin s → 𝒢.K) i'
      rw [𝒢.dual, Pi.single_apply]
      by_cases h' : i' = i
      · subst h'
        simp
      · have hNeInProof : j i ≠ j i' := fun e => h' (j.injective e).symm
        simp [h', hNeInProof]
  rw [hw, hcoord] at h
  exact h.symm

theorem valuationIdentityIdentity_87 (hDS : Arithmetic.Variants.Toolkit.ParameterDependence.DerivationPolynomialCondition) (injectiveAlgebraMap_25 : CharZeroGermCondition) (hRP : CharZeroGermCondition_10)
    (hr : 𝒢.IntermediateFieldValMaskMaskData a X L 3) (hu : 𝒢.FieldIdentitySubmatrixCondition a X L ξ) (hS : 𝒮.CardNatAbsCondition 0 (size L)) (hc : ∀ k, ht (c k) ≤ size L * Real.log X)
    (hValuePos_4 : 𝒢.CoeffEvalCondition X L ϑ) (hgen : AlgebraicIndependentAlgebraMap_2 𝒮 c (𝒢.T ∘ j) ϑ ξ) (i : Fin s) (l : σ ⊕ Fin r) :
    𝒮.valuationIdentity_9 (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) (Sum.elim 0 (Pi.single i 1)) l =
      𝒢.mvPolynomialIffEval 𝒢.D ξ (j i) l / 𝒢.z.val (ξ l) := by
  have hX : 2 ≤ X := hr.2.2.1
  have hq := fun q : ℚ => algebraMapIdentity_79 (K := 𝒢.K) 𝒢.z 𝒢.isLocal q
  have hcvImpl : 𝒢.z.val ∘ (algebraMap ℚ 𝒢.K ∘ c) = algebraMap ℚ F ∘ c := funext fun k => (hq (c k)).2
  have hRegularIdentityIdentity := (regularIdentity 𝒢 j ξ 𝒮 c ϑ injectiveAlgebraMap_25 hRP hr hu hS hc hValuePos_4 hgen).1
  have hwA : ∀ k, (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → 𝒢.K) k ∈ 𝒢.z.A ∧
      𝒢.z.val ((Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → 𝒢.K) k) =
        (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → F) k := by
    intro k
    rcases k with k | i'
    · exact ⟨𝒢.z.A.zero_mem, valueEqZero_2 𝒢.z⟩
    · by_cases h : i' = i
      · subst h
        simp [valuationEqOne 𝒢.z]
      · simp [Pi.single_apply, h, valueEqZero_2 𝒢.z]
  have hwv : 𝒢.z.val ∘ (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → 𝒢.K) =
      (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → F) := funext fun k => (hwA k).2
  have transcendentalAlgebraMap_9 := (injectiveAlgebraMap_25 F 𝒢 a X L).2.1 hX
  have hD := (injectiveAlgebraMap_25 F 𝒢 a X L).2.2.2.2.2.1 (ξ l) (𝒢.D (j i)) (𝒢.sizeDim (by norm_num) hr) (hu.2 l).1
    fun i' => transcendentalAlgebraMap_9.1.2 (j i) i'
  rw [← hwv, ← hcvImpl, ← valuationIdentityIdentity_114 𝒢.z 𝒢.isLocal 𝒮 (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ (fun k => (hq (c k)).1)
    (fun i' => 𝒢.mem (j i')) hValuePos_4.1 hgen.2.2.1 (by rw [hcvImpl]; exact hRegularIdentityIdentity) (Sum.elim 0 (Pi.single i 1))
    (fun k => (hwA k).1) l, valuationIdentityIdentity_136 𝒢 j ξ 𝒮 c ϑ hDS hgen,
    (mvPolynomialIdentity_17 𝒢.z 𝒢.isLocal hD.1 (hu.2 l).1.1 (hu.2 l).2).2]
  rfl

end LocLocalTensorTensorData

open Arithmetic.Variants.Toolkit.ParameterDependence.MvPolynomialCharZeroCondition_2 in
theorem sizeGt_4 (hR : CharZeroGermCondition) (hP : CharZeroGermCondition_10) {F γ σ : Type} [Field F] [CharZero F]
    [Fintype γ] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F) (a X L s r : ℕ) (j : Fin s ≃ Fin 𝒢.s)
    (ξ : σ ⊕ Fin r → 𝒢.K) (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K) :
    𝒢.IntermediateFieldValMaskMaskData a X L 3 → 𝒢.FieldIdentitySubmatrixCondition a X L ξ → 𝒮.CardNatAbsCondition 0 (size L) → (∀ k, ht (c k) ≤ size L * Real.log X) →
      𝒢.CoeffEvalCondition X L ϑ → AlgebraicIndependentAlgebraMap_2 𝒮 c (𝒢.T ∘ j) ϑ ξ →
        ∀ z : Fin (card σ) → γ → ℤ, (∀ b k, ht (z b k : ℚ) ≤ size L * Real.log X) →
          (𝒮.ValuationIdentityElimCondition (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ fun b k => (z b k : 𝒢.K)) →
            𝒮.ValuationIdentityElimCondition (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) fun b k => (z b k : F) := by
  intro hr hu hS hc hValuePos_4 hgen z hz hspanImpl
  have hRegularIdentityIdentity := (regularIdentity 𝒢 j ξ 𝒮 c ϑ hR hP hr hu hS hc hValuePos_4 hgen).1
  set countableAlgebraicNumbers : γ ⊕ (Fin (card σ) × γ) → ℚ := Sum.elim c fun p => (z p.1 p.2 : ℚ) with hBoundedDegreeIdentity_3
  have hmapImpl : ∀ (E : Type) [Field E] [CharZero E], algebraMap ℚ E ∘ countableAlgebraicNumbers =
      Sum.elim (algebraMap ℚ E ∘ c) fun p : Fin (card σ) × γ => (z p.1 p.2 : E) := by
    intro E _ _
    rw [hBoundedDegreeIdentity_3, Sum.comp_elim]
    congr 1
    funext p
    simp
  obtain ⟨J, hJImpl⟩ := (submoduleMembership_25 𝒮 hgen.2.2.1 _).1 hspanImpl
  have hK : evalDerivation (algebraMap ℚ 𝒢.K ∘ countableAlgebraicNumbers) (𝒢.T ∘ j) ϑ (polynomialMvPolynomial_23 𝒮 J) ≠ 0 := by
    rw [hmapImpl 𝒢.K]
    exact (elimEqSubmatrix 𝒮 _ (fun b k => (z b k : 𝒢.K)) _ ϑ J).trans_ne hJImpl
  have hg := sizeBound_4 L
  have hσ : card σ ≤ size L := by
    have h1 := hu.1
    have h2 := hr.2.1
    have h3 := sizeBound_3 L
    rw [Fintype.card_sum] at h1
    omega
  have hγ : card γ ≤ size L := hS.1
  have hMulLeMulIdentity_4 := Nat.mul_le_mul hσ hγ
  have hσ2 := Nat.mul_le_mul_left (card σ) hσ
  have hCardEqBy_21 : card (γ ⊕ (Fin (card σ) × γ)) ≤ size (L + 3) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact mLeSize (by nlinarith)
  have hN : 2 * (card σ * (13 * size L + 6 + card σ)) + 1 ≤ size (L + 3) :=
    mLeSize (by nlinarith)
  have hSizeEqBy_10 : ∀ k, ht (countableAlgebraicNumbers k) ≤ size L * Real.log X := by
    rintro (k | p)
    · exact hc k
    · exact hz p.1 p.2
  have hvImpl := evalDerivationNeZero_2 𝒢 hR hP j countableAlgebraicNumbers ϑ hr hCardEqBy_21 hSizeEqBy_10 hValuePos_4 _
    (cardInProof_64 𝒮 hS J) hN hK
  rw [(evalDerivationIdentity_3 𝒢 j countableAlgebraicNumbers ϑ hValuePos_4.1 _).2, hmapImpl F] at hvImpl
  exact (submoduleMembership_25 𝒮 hRegularIdentityIdentity _).2 ⟨J, (elimEqSubmatrix 𝒮 _ (fun b k => (z b k : F)) _ _ J).symm.trans_ne hvImpl⟩


end VariantsHeightTransferCondition_2

theorem hcoordRegularIdentity : VariantsHeightTransferCondition_2 := by
  intro hDS injectiveAlgebraMap_25 _ hRP F γ σ _ _ _ _ _ 𝒢 a X L s r j ξ 𝒮 c ϑ hr hu hS hc hValuePos_4 hgen c' t
  obtain ⟨hreg, hcoord⟩ := VariantsHeightTransferCondition_2.regularIdentity 𝒢 j ξ 𝒮 c ϑ injectiveAlgebraMap_25 hRP hr hu hS hc hValuePos_4 hgen
  exact ⟨hreg, hcoord, fun i l => VariantsHeightTransferCondition_2.valuationIdentityIdentity_87 𝒢 j ξ 𝒮 c ϑ hDS injectiveAlgebraMap_25 hRP hr hu hS hc hValuePos_4 hgen i l,
    VariantsHeightTransferCondition_2.sizeGt_4 injectiveAlgebraMap_25 hRP 𝒢 a X L s r j ξ 𝒮 c ϑ hr hu hS hc hValuePos_4 hgen⟩

end Arithmetic.V.SharpForm
