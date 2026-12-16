import P.EffectiveLogDerivatives.TangentVectorBounds.SumGt
import P.EffectiveLogDerivatives.TangentVectorBounds.InrGt
import P.EffectiveLogDerivatives.TangentVectorBounds.MvPolynomialIdentity
import P.EffectiveLogDerivatives.TangentVectorBounds.MvPolynomialAevalEq
import P.EffectiveLogDerivatives.TangentVectorBounds.OneBound
import P.EffectiveLogDerivatives.TangentVectorBounds.BoundedDegreeMvPolynomial
import P.EffectiveLogDerivatives.TangentVectorBounds.SurjectiveIffValuation
import P.EffectiveLogDerivatives.TangentVectorBounds.Indep

noncomputable section

namespace Arithmetic.TangentVectorBounds

open AbcStatement NumberField Height MvPolynomial Module Matrix Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.Variants.LogDerivativeLemmas
open Arithmetic.Variants.LogDerivativeLemmas.Field.MatrixTranslateIsSymmPhaseCases
open Arithmetic.V.EffectiveLogDerivatives.mvPolynomialMatrix.MvPolynomialCardCondition_13 (mvPolynomialInProof_130 boundedDegreeMvPolynomial_20 aevalEqPolynomial_7 xEqZero_10 boundedDegree_18)
open Arithmetic.V.EffectiveLogDerivatives.mvPolynomialMatrix.EtaleCoordinatesPrimesCondition (sizeBound_2 algOfSize_13 algOfSize_20 algOfSize)
open Fintype (card)

theorem valuationConditionHg : LiftHeightTransferCondition_10 := by
  classical
  intro hclosedInProof_2 hMulLeExp_5 hEx G G' hL sz polynomialMvPolynomial_3 zeroRe hLE setInProof_2 hExpIdentity_3 X g J ι F _ _ _ x α hX hι hd hx0 hα
  have hG : ValuationCondition G := hL.1
  obtain ⟨hXs, -, g', hg', toNatInProof_17, hswapInProof⟩ := id hX
  have hJImpl : (G' g' : ℝ) ≤ J := toNatInProof_17.1
  have hNeInProof : ¬ Exceptional (G' g) (X.z.val ∘ X.y) := fun h => hswapInProof (Or.inl h)
  have algebraMapInProof_156 : ∀ k g₀, k ≤ 96 → g ≤ g₀ → g₀ ≤ G^[k] g → X.DisjointSubgroupEquivCondition G g₀ J := fun k g₀ hk h1 h2 =>
    hclosedInProof_2 G G' X g g₀ k J hG h1 h2 (fun b _ => (hG.powLeSize (by omega) le_rfl).trans (hL.2 b)) hX
  have h0 : g ≤ G^[0] g := le_rfl
  have hl1Impl : G g ≤ G^[1] g := hG.powBoundInProof_4 h0
  have hl2Impl : G (G g) ≤ G^[2] g := hG.powBoundInProof_4 hl1Impl
  have realInProof_36 : G (G (G g)) ≤ G^[3] g := hG.powBoundInProof_4 hl2Impl
  have hltInProof : G (G (G (G g))) ≤ G^[4] g := hG.powBoundInProof_4 realInProof_36
  have hDerivativeIdentity_2 : ∀ b, b ≤ G b := fun b => (hG.valuationStrictBound_2 b).le
  have h2g : 2 * g + 2 ≤ G g := by
    have h := hG.2 g
    have h' : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have hG1Impl := hDerivativeIdentity_2 (G g)
  have hG2Impl := hDerivativeIdentity_2 (G (G g))
  obtain ⟨A, hYLeS, hTB, hEqImpl⟩ := hMulLeExp_5 X g hXs
  set Y : EtaleCoordinates := A.chartImpl
  have heightLeFinrank : ∀ e f, AlgOfSize e Y.y f ↔ AlgOfSize e X.y f := fun e f => by
    simpa using (hEqImpl X.K id e).2 f
  have hExceptionalIff : ∀ e, Exceptional e (X.z.val ∘ Y.y) ↔ Exceptional e (X.z.val ∘ X.y) := fun e => (hEqImpl ℚ X.z.val e).1
  have hms : X.m + X.s ≤ 2 * g := by
    have h := hYLeS.card_le
    change _ + _ + _ + (X.m + X.s) ≤ 2 * g at h
    omega
  have hSizeBoundIdentity : ∀ e, 2 * g ≤ e → Y.CardNatAbsCondition e := fun e he => sizeBound_2 hYLeS he
  let f : ι → MvPolynomial (Y.ι ⊕ Unit) ℤ := fun l => mvPolynomialInProof_130 (finrank ℚ F + 1) fun k => Sum.inr (α l k)
  have hdegImpl : ∀ l, (minpoly ℚ (x l)).natDegree < finrank ℚ F + 1 := fun l =>
    (minpoly.natDegree_le (x l)).trans_lt (by omega)
  have hfx : ∀ l (t : F), aeval (Sum.elim (fun k => ((X.z.val (Y.w k) : ℚ) : F)) fun _ => t) (f l) =
        Polynomial.aeval t (minpoly ℚ (x l)) ∧
      aeval (Sum.elim (fun k => ((X.z.val (Y.w k) : ℚ) : F)) fun _ => t) (pderiv (.inr ()) (f l)) =
        Polynomial.aeval t (Polynomial.derivative (minpoly ℚ (x l))) := fun l t =>
    aevalEqPolynomial_7 (minpoly ℚ (x l)) (finrank ℚ F + 1) (hdegImpl l) (fun k => Sum.inr (α l k)) _ (fun k => by
      change ((X.z.val (X.w (α l k)) : ℚ) : F) = _
      rw [hα]) t
  have hsep : ∀ l (t : F), Polynomial.aeval t (minpoly ℚ (x l)) = 0 →
      Polynomial.aeval t (Polynomial.derivative (minpoly ℚ (x l))) ≠ 0 := fun l t h =>
    Polynomial.Separable.aeval_derivative_ne_zero (Algebra.IsSeparable.isSeparable ℚ (x l)) h
  obtain ⟨K₁, _, _, _, 𝒯, x', z, hoverImpl, hD, hx', hvalImpl, hgen⟩ := zeroRe Y (G g) ι F x f (hSizeBoundIdentity _ (by omega))
    (fun l => boundedDegree_18 (by omega) (boundedDegreeMvPolynomial_20 _ _))
    (fun l => ⟨(hfx l (x l)).1.trans (minpoly.aeval ℚ (x l)), by
      rw [(hfx l (x l)).2]
      exact hsep l _ (minpoly.aeval ℚ (x l))⟩) (by omega)
  have hAlgebraMapIdentity_283 : ∀ e, G g ≤ e → e ≤ G^[97] g → AlgOfSizeCondition e (algebraMap Y.K K₁ ∘ Y.y) z := fun e h1 h2 =>
    (hgen e h1).resolve_left fun h =>
      hNeInProof (WronskianSimpleTheory.exceptionalInProof ((hExceptionalIff _).1 h) (hL.le (hG.powBoundInProof_4 h2) (by norm_num)))
  have hyind : AlgebraicIndependent ℚ (algebraMap Y.K K₁ ∘ Y.y) :=
    hYLeS.indep.map' (f := (algebraMap Y.K K₁).toRatAlgHom) (algebraMap Y.K K₁).injective
  let E₁ : FieldCharZeroCharZeroQuotData := ⟨K₁, Fin 0 ⊕ Fin (X.m + X.s), algebraMap Y.K K₁ ∘ Y.y, hyind⟩
  have hToNatIdentity : AlgOfSizeCondition (G^[4] g) E₁.y z :=
    hAlgebraMapIdentity_283 _ (hG.up hl1Impl (by norm_num)) (hG.powLeSize (by norm_num) le_rfl)
  have hAlgebraMapMemSubfield : ∀ p e, e ≤ G^[4] g → AlgOfSize e E₁.y p → p ∈ z.A := fun p e he hp =>
    hToNatIdentity p (algOfSize hp he)
  have hxA : ∀ l, x' l ∈ z.A := fun l => hAlgebraMapMemSubfield _ _ (hG.up hl2Impl (by norm_num)) (hx' l).1
  have hSubmoduleSubfieldIdentity_2 : AlgOfSizeCondition (G^[7] g) X.y X.z :=
    ((polynomialMvPolynomial_3 X (G^[7] g) J).1 (algebraMapInProof_156 7 _ (by norm_num) (hG.bLePow 7 g) le_rfl)).2.2.2
  have hByIdentity_34 : ∀ p e, e ≤ G^[7] g → AlgOfSize e Y.y p → p ∈ X.z.A := fun p e he hp =>
    hSubmoduleSubfieldIdentity_2 p (algOfSize ((heightLeFinrank e p).1 hp) he)
  have hAlgOfSizeEqSize_2 : ∀ j, AlgOfSize (G g) Y.y (Y.w j) := fun j => algOfSize (hYLeS.size.2.1 j) (by omega)
  have hLInProof_2 : ∀ b j, Y.D b (Y.w j) ∈ X.z.A := fun b j =>
    hByIdentity_34 _ _ (hG.up realInProof_36 (by norm_num)) (algOfSize_13 sz hG (hSizeBoundIdentity _ (by omega)) b (hAlgOfSizeEqSize_2 j))
  obtain ⟨Φ, N, inlInr, hNle, naturalInProof_44, mvPowerSeriesConstantCoeff_4, hexpImpl⟩ := hLE Y (G (G g)) K₁ 𝒯 (hSizeBoundIdentity _ (by omega)) hoverImpl
  have hPowIdentity_931 : N ≤ G^[3] g := hNle.trans realInProof_36
  have hCardIdentity_180 : Φ.card ≤ G^[3] g := naturalInProof_44.1.trans realInProof_36
  have hAlgOfSizeIdentity_30 : ∀ φ : Φ, AlgOfSize (G^[3] g) X.y φ := fun φ =>
    algOfSize ((heightLeFinrank _ _).1 (naturalInProof_44.2 φ φ.2)) realInProof_36
  have hAbsNormIdentity : ∀ φ : Φ, (φ : X.K) ∈ X.z.A := fun φ =>
    hSubmoduleSubfieldIdentity_2 φ (algOfSize (hAlgOfSizeIdentity_30 φ) (hG.powLeSize (by norm_num) le_rfl))
  have hLInProof_6 : ∀ (φ : Φ) a, Y.D a φ / φ ∈ X.z.A := fun φ a =>
    hByIdentity_34 _ _ (hG.powBoundInProof_32 4 realInProof_36) (algOfSize_20 sz hG (hSizeBoundIdentity _ (by omega)) a (naturalInProof_44.2 φ φ.2))
  have pNat_3 : X.IntermediateFieldValMaskMaskData (G^[3] g) (G (G^[3] g)) J :=
    WronskianSimpleTheory.EtaleCoordinates.valuationConditionHk X hclosedInProof_2 polynomialMvPolynomial_3 hG (hG.bLePow 3 g) le_rfl
      (fun b _ => (hG.powLeSize (by norm_num) le_rfl).trans (hL.2 b)) hX
  have hfq : ∀ φ : Φ, X.z.val φ ≠ 0 := fun φ => ((polynomialMvPolynomial_3 X (G^[3] g) J).2 pNat_3 φ (hAlgOfSizeIdentity_30 φ)).1 (mvPowerSeriesConstantCoeff_4 φ φ.2)
  set E : Finset Nat.Primes := (Finset.range (N + 1)).subtype Nat.Prime
  obtain ⟨e, hdetImpl, valuationWithZero_4⟩ := setInProof_2 X A E Φ (G^[3] g) J (algebraMapInProof_156 3 _ (by norm_num) (hG.bLePow 3 g) le_rfl)
    ⟨hCardIdentity_180, fun φ hφ => hAlgOfSizeIdentity_30 ⟨φ, hφ⟩⟩ mvPowerSeriesConstantCoeff_4
  have hv1 : ∀ φ : Φ, z.val (algebraMap Y.K K₁ φ) = ((X.z.val φ : ℚ) : F) := fun φ => (hvalImpl _ (hAbsNormIdentity φ)).2
  have hv2Impl : ∀ (φ : Φ) a, z.val (𝒯.D a (algebraMap Y.K K₁ φ) / algebraMap Y.K K₁ φ) =
      ((X.row A.aevalEqPolynomial φ a : ℚ) : F) := by
    intro φ a
    rw [hD, ← map_div₀]
    exact (hvalImpl _ (hLInProof_6 φ a)).2
  have hExpIdentity_17 : ∀ l, UltrafilterLogDerivatives.mvPolynomialMatrix.InfinitePlaceFinitePlaceCondition N (x l) (fun a => z.val (𝒯.D a (x' l) / x' l))
      (fun φ : Φ => ((X.z.val φ : ℚ) : F)) fun φ a => ((X.row A.aevalEqPolynomial φ a : ℚ) : F) := fun l => by
    have h := hexpImpl F z (hAlgebraMapIdentity_283 _ (hG1Impl.trans hG2Impl) (hG.up realInProof_36 (by norm_num))) (x' l) (hx' l).1
    rw [(hx' l).2] at h
    simpa only [hv1, hv2Impl] using h
  have finsuppSingle_53 := hEx F ι Φ (Fin (X.m + X.s)) N E (eNNRealLeMetric E + J / (G^[3] g + 1)) x
    (fun l a => z.val (𝒯.D a (x' l) / x' l)) (fun φ : Φ => X.z.val φ) (fun φ : Φ => X.row A.aevalEqPolynomial φ) e
    inlInr hx0 hfq (fun q hq => Finset.mem_subtype.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd inlInr hq))))
    valuationWithZero_4 hExpIdentity_17
  haveI := 𝒯.isAlgebraicAdjoin
  haveI : FaithfulSMul Y.K K₁ :=
    (faithfulSMul_iff_algebraMap_injective Y.K K₁).2 (algebraMap Y.K K₁).injective
  have hIsTranscendenceBasisEqBy_7 : IsTranscendenceBasis ℚ Y.y := by
    refine (isTranscendenceBasis_equiv' ((Equiv.emptySum (Fin 0) (Fin (X.m + X.s))).trans finSumFinEquiv.symm)
      ?_).2 hTB
    funext i
    rcases i with k | b
    · exact k.elim0
    · rfl
  have hIsTranscendenceBasisEqAlgebraMap : IsTranscendenceBasis ℚ E₁.y := hIsTranscendenceBasisEqBy_7.algebraMap_comp
  let D' : E₁.τ → Derivation ℚ E₁.K E₁.K := Sum.elim (fun k => k.elim0) 𝒯.D
  have hSpanGtWithLp : ∀ i j, D' i (E₁.y j) = if i = j then 1 else 0 := by
    rintro (i | a) (j | b)
    · exact i.elim0
    · exact i.elim0
    · exact j.elim0
    · have h := 𝒯.dual a b
      rw [hoverImpl.2] at h
      simpa [D', E₁, EtaleCoordinates.y] using h
  have hCardinalEqCard : card E₁.τ ≤ G (G g) := by
    change card (Fin 0 ⊕ Fin (X.m + X.s)) ≤ _
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨differentiableOnEqExp, htan, hspanImpl⟩ := hExpIdentity_3 E₁ (G (G g)) ι F x' D' z hIsTranscendenceBasisEqAlgebraMap hSpanGtWithLp
    ⟨hCardinalEqCard, by omega, fun l => (hx' l).1⟩ (hAlgebraMapIdentity_283 _ (hG1Impl.trans hG2Impl) (hG.up realInProof_36 (by norm_num)))
  have hzx : z.val ∘ x' = x := funext fun l => (hx' l).2
  rw [hzx] at htan hspanImpl
  have hByIdentity_433 : ∀ b l, 𝒯.D b (x' l) ∈ z.A := by
    intro b l
    have hint : ∀ m : ℤ, m.natAbs ≤ 2 ^ G (G g) → AlgOfSize (G (G (G g))) E₁.y (m : K₁) := fun m hm =>
      (sz.1 E₁ (G (G g)) (x' l) (x' l) (hx' l).1 (hx' l).1).2.2.2.2.2 m hm
    have hfam : E₁.FamImpl (G (G (G g))) fun i => 𝒯.D b (E₁.y i) := by
      refine ⟨hCardinalEqCard.trans hG2Impl, hCardinalEqCard.trans hG2Impl, fun i => ?_⟩
      show AlgOfSize _ E₁.y (𝒯.D b (E₁.y i))
      have h := hSpanGtWithLp (.inr b) i
      change 𝒯.D b (E₁.y i) = _ at h
      rw [h]
      split_ifs
      · exact_mod_cast hint 1 (by simp [Nat.one_le_two_pow])
      · exact_mod_cast hint 0 (by simp)
    exact hAlgebraMapMemSubfield _ _ hltInProof (sz.2.2.2.2.2.2.2.1 E₁ _ (𝒯.D b) (x' l) hfam (algOfSize (hx' l).1 hG2Impl))
  have hrel : ∀ b l l'', minpoly ℚ (x l'') = minpoly ℚ (x l) →
      ∑ j, aeval (Sum.elim (fun j => ((X.z.val (Y.w j) : ℚ) : F)) fun _ => x l'') (pderiv (.inl j) (f l)) *
          ((X.z.val (Y.D b (Y.w j)) : ℚ) : F) +
        aeval (Sum.elim (fun j => ((X.z.val (Y.w j) : ℚ) : F)) fun _ => x l'') (pderiv (.inr ()) (f l)) *
          z.val (𝒯.D b (x' l'')) = 0 := by
    intro b l l'' hminImpl
    set fderivEqAdd : Y.ι ⊕ Unit → F := Sum.elim (fun j => ((X.z.val (Y.w j) : ℚ) : F)) fun _ => x l''
    let t₁ : Y.ι ⊕ Unit → K₁ := Sum.elim (fun j => algebraMap Y.K K₁ (Y.w j)) fun _ => x' l''
    have ht₁ : ∀ i, t₁ i ∈ z.A ∧ z.val (t₁ i) = fderivEqAdd i := by
      rintro (j | u)
      · exact hvalImpl _ (Y.mem.2.1 j)
      · exact ⟨hxA l'', (hx' l'').2⟩
    have htsImpl : ∀ i, AlgOfSize (G (G g)) E₁.y (t₁ i) := by
      rintro (j | u)
      · exact EtaleCoordinatesNumberFieldCondition.algOfSizeGtAlgebraMap (algebraMap Y.K K₁) (algOfSize (hAlgOfSizeEqSize_2 j) (hDerivativeIdentity_2 _))
      · exact (hx' l'').1
    have hP : AlgOfSize (G (G (G g))) E₁.y (aeval t₁ (f l)) :=
      (sz.2.1 E₁ (G (G g)) (Y.ι ⊕ Unit)).1 t₁ _ htsImpl
        ⟨f l, 1, boundedDegree_18 (by omega) (boundedDegreeMvPolynomial_20 _ _), EtaleCoordinatesNumberFieldCondition.boundedDegreeMvPolynomial_2 _, by simp, by simp⟩
    have hPi := (sz.1 E₁ _ _ _ hP hP).2.2.2.1
    have hv0Impl := CoeEtaCoeSubtypeTheory.mvPolynomialIdentity_16 z t₁ fderivEqAdd ht₁ (f l)
    have hzeroImpl : aeval t₁ (f l) = 0 :=
      xEqZero_10 z hv0Impl.1 (hAlgebraMapMemSubfield _ _ hltInProof hPi) (by
        rw [hv0Impl.2, (hfx l (x l'')).1, ← hminImpl]
        exact minpoly.aeval ℚ (x l''))
    have hderImpl := EtaleCoordinatesNumberFieldCondition.mvPolynomialIdentity_9 (𝒯.D b) t₁ (f l)
    rw [hzeroImpl, map_zero] at hderImpl
    have hdA : ∀ i, 𝒯.D b (t₁ i) ∈ z.A ∧ z.val (𝒯.D b (t₁ i)) =
        Sum.elim (fun j => ((X.z.val (Y.D b (Y.w j)) : ℚ) : F)) (fun _ => z.val (𝒯.D b (x' l''))) i := by
      rintro (j | u)
      · change 𝒯.D b (algebraMap Y.K K₁ (Y.w j)) ∈ z.A ∧ z.val (𝒯.D b (algebraMap Y.K K₁ (Y.w j))) = _
        rw [hD]
        exact hvalImpl _ (hLInProof_2 b j)
      · exact ⟨hByIdentity_433 b l'', rfl⟩
    have h0 : z.val (∑ i, aeval t₁ (pderiv i (f l)) * 𝒯.D b (t₁ i)) =
        ∑ i, z.val (aeval t₁ (pderiv i (f l))) * z.val (𝒯.D b (t₁ i)) :=
      EtaleCoordinatesNumberFieldCondition.sumIdentity_42 z _ _ (fun i => (CoeEtaCoeSubtypeTheory.mvPolynomialIdentity_16 z t₁ fderivEqAdd ht₁ _).1) fun i => (hdA i).1
    rw [← hderImpl, EffectiveLogDerivatives.mvPolynomialMatrix.MvPolynomialCardCondition_13.valueEqZero_2] at h0
    simp only [fun i => (CoeEtaCoeSubtypeTheory.mvPolynomialIdentity_16 z t₁ fderivEqAdd ht₁ (pderiv i (f l))).2, fun i => (hdA i).2,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, PUnit.default_eq_unit] at h0
    linear_combination -h0
  have hvImpl : ∀ (φ : F →+* F) l l', φ (x l) = x l' → ∀ b, φ (z.val (𝒯.D b (x' l))) = z.val (𝒯.D b (x' l')) := by
    intro φ l l' h b
    have hminImpl : minpoly ℚ (x l') = minpoly ℚ (x l) := by
      rw [← h]
      exact minpoly.algHom_eq φ.toRatAlgHom φ.injective (x l)
    refine EtaleCoordinatesNumberFieldCondition.mvPolynomialAevalEq φ (f l) (fun j => X.z.val (Y.w j)) (fun j => X.z.val (Y.D b (Y.w j))) h
      (hrel b l l rfl) (hrel b l l' hminImpl) ?_
    rw [(hfx l (x l')).2]
    exact hsep l _ (by rw [← hminImpl]; exact minpoly.aeval ℚ (x l'))
  have hℓ : ∀ l b, x l * z.val (𝒯.D b (x' l) / x' l) = z.val (𝒯.D b (x' l)) := by
    intro l b
    have h := differentiableOnEqExp (.inr b) l
    change z.val (𝒯.D b (x' l) / x' l) = z.val (𝒯.D b (x' l)) / z.val (x' l) at h
    rw [h, (hx' l).2]
    field_simp [hx0 l]
  have hu : (fun a l => (N : F) * ∑ b, (e a b : F) * (x l * z.val (𝒯.D b (x' l) / x' l))) =
      fun a l => ∑ b, (((N : ℚ) * e a b : ℚ) : F) * z.val (𝒯.D b (x' l)) := by
    funext a l
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hℓ]
    push_cast
    ring
  have hIsUnitIdentity_2 : MatrixDerivationCondition (eNNRealLeMetric E + J / (G^[3] g + 1) + 2 * N + card Φ) x
      fun a l => ∑ b, (((N : ℚ) * e a b : ℚ) : F) * z.val (𝒯.D b (x' l)) := by
    rw [← hu]
    exact finsuppSingle_53
  have hM : (Matrix.of fun a b => (((N : ℚ) * e a b : ℚ) : F)).det ≠ 0 := by
    have h : (Matrix.of fun a b => (((N : ℚ) * e a b : ℚ) : F)) = (Rat.castHom F).mapMatrix ((N : ℚ) • e) := by
      ext a b
      simp
    rw [h, ← RingHom.map_det, Matrix.det_smul]
    simp [hdetImpl, inlInr.ne']
  have hCardEqCardCoe : card Φ ≤ G^[3] g := by rw [Fintype.card_coe]; exact hCardIdentity_180
  have hnatImpl := EtaleCoordinatesNumberFieldCondition.oneBound_30 hL hg' hPowIdentity_931 hCardEqCardCoe
  have hA : ((g + 1) * (g + 2) : ℝ) * ((N + 1) * N + 2 * N + card Φ) ≤ J := by
    have h : (((g + 1) * (g + 2) * ((N + 1) * N + 2 * N + card Φ) : ℕ) : ℝ) ≤ G' g' := by exact_mod_cast hnatImpl
    push_cast at h
    linarith
  have hAddLeFoldl := EtaleCoordinatesNumberFieldCondition.addBound_302 (J := J) (A := (N + 1) * N + 2 * N + card Φ) (g₂ := G^[3] g)
    (by have := hG.addLeMax 3 g; omega) (by positivity) hA
  have hENNRealGt : eNNRealLeMetric E ≤ (N + 1) * N := EtaleCoordinatesNumberFieldCondition.rangeLeAdd N
  refine ⟨X.m + X.s, hL.le (i := 1) (by simp only [Function.iterate_one]; omega) (by norm_num),
    fun a l => ∑ b, (((N : ℚ) * e a b : ℚ) : F) * z.val (𝒯.D b (x' l)), fun a => ?_, ?_, ?_, ?_⟩
  · exact EtaleCoordinatesNumberFieldCondition.sumGt_45 _ fun b => EtaleCoordinatesNumberFieldCondition.boundedDegree_85 (htan (.inr b)) (by omega)
  · have h := EtaleCoordinatesNumberFieldCondition.inrGt_10 (g := g) (e := G' g) (Matrix.of fun a b => (((N : ℚ) * e a b : ℚ) : F)) hM hspanImpl
      (by omega) (hL.le realInProof_36 (by norm_num))
    simpa only [Matrix.of_apply, D', Sum.elim_inr] using h
  · exact EtaleCoordinatesNumberFieldCondition.sumGt_42 (fun a b => (N : ℚ) * e a b) hvImpl
  · exact EtaleCoordinatesNumberFieldCondition.sizeInProof_2 hIsUnitIdentity_2 (by linarith)

end Arithmetic.TangentVectorBounds
