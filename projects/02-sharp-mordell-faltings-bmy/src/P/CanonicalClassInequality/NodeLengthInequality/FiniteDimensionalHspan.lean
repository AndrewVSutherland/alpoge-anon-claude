import P.CanonicalClassInequality.NodeLengthInequality.Points
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

namespace Span

theorem valuationIffCoeff {F : Type} [Field F] (V : ValuationSubring F) {x : F} (hx : x ∈ V) :
    (x ≠ 0 ∧ x⁻¹ ∈ V) ↔ V.valuation x = 1 := by
  constructor
  · rintro ⟨h0, hi⟩
    have h1 := (V.valuation_le_one_iff x).2 hx
    have h2 := (V.valuation_le_one_iff x⁻¹).2 hi
    rw [map_inv₀] at h2
    have h3 : V.valuation x ≠ 0 := by simpa using h0
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h3)).1 h2)
  · intro h
    have h0 : x ≠ 0 := by rintro rfl; simp at h
    refine ⟨h0, (V.valuation_le_one_iff _).1 ?_⟩
    rw [map_inv₀, h, inv_one]

theorem specMapIdentity_3 {F ι : Type} [Field F] (V : ValuationSubring F) (s : Finset ι) (c w : ι → F)
    (hc : ∀ i ∈ s, c i ∈ V) (hw : ∀ i ∈ s, w i ∈ V) (h : V.valuation (∑ i ∈ s, c i * w i) = 1) :
    ∃ i ∈ s, V.valuation (w i) = 1 := by
  by_contra hNeInProof
  simp only [not_exists, not_and] at hNeInProof
  have hlt : V.valuation (∑ i ∈ s, c i * w i) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_
    rw [map_mul]
    have h1 := (V.valuation_le_one_iff _).2 (hc i hi)
    have h2 := lt_of_le_of_ne ((V.valuation_le_one_iff _).2 (hw i hi)) (hNeInProof i hi)
    calc V.valuation (c i) * V.valuation (w i) ≤ 1 * V.valuation (w i) := mul_le_mul' h1 le_rfl
      _ < 1 := by rwa [one_mul]
  rw [h] at hlt
  exact lt_irrefl _ hlt

theorem valuationEqWithZero {k K : Type} [Field k] [Field K] [Algebra k K] (P : PlaceImpl k K) : P.valuationIdentity 0 = 0 := by
  have h0 : (0 : K) ∈ P.R := P.R.zero_mem
  have hn : P.sSupIsLocalRing 0 = 0 := by
    unfold PlaceImpl.sSupIsLocalRing
    apply Nat.sSup_of_not_bddAbove
    rintro ⟨m, hm⟩
    have hmem : m + 1 ∈ {n : ℕ | ∃ h : (0 : K) ∈ P.R,
        (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} := ⟨h0, Ideal.zero_mem _⟩
    have := hm hmem
    omega
  simp [PlaceImpl.valuationIdentity, h0, hn]

theorem valuationIdentityDistinct_11 {k K : Type} [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K] (hC : CardInjectiveSupportMonomialPrimes)
    (Φ : Frame k K) (P : PlaceImpl k K) {z : K} (hz : P.valuationIdentity z = 1) :
    Φ.D z ≠ 0 ∧ P.valuationIdentity (Φ.D z) = -Φ.K P := by
  refine ⟨fun h0 => ?_, by have := hC.ratFunc_9 k K Φ P z hz; omega⟩
  have hnc : ∀ c : k, z ≠ algebraMap k K c := by
    rintro c rfl
    by_cases hc : c = 0
    · subst hc
      rw [map_zero, valuationEqWithZero] at hz
      exact absurd hz (by norm_num)
    · rw [hC.ratFunc k K P c hc] at hz
      exact absurd hz (by norm_num)
  obtain ⟨D', hD'⟩ := hC.frameCondition k K z hnc
  have hD := hC.derivationCondition k K D' Φ.D z hD'
  have h1 := Φ.hD
  rw [hD, h0, zero_smul] at h1
  simp at h1

end Span

theorem finiteDimensionalHspan : FactorialConditionMonicCondition := by
  intro hK hLK spanCondition_9 L Ω F _ _ _ _ _ _ t hB X b S M hM G hG hd
  have hC : CardInjectiveSupportMonomialPrimes := hK.aevalEqAlgebraMap
  obtain ⟨-, -, -, hsecImpl, -, submoduleSpanInProof_52⟩ := hLK.one L Ω F t hB X b S M hM G hG
  have : FiniteDimensional Ω (pImpl Ω (hdivImpl M G)) := hC.ratFunc_5 Ω F (hdivImpl M G)
  obtain ⟨r, e, hspanImpl, appendInProof_8⟩ := submoduleSpanInProof_52 (pImpl Ω (hdivImpl M G)) inferInstance
  have he : ∀ k, e k ∈ arithmeticInProof_51 M G := fun k => by
    rw [hsecImpl]
    refine ⟨by rw [← hspanImpl]; exact Submodule.subset_span ⟨k, rfl⟩, ?_⟩
    have h1 := appendInProof_8 fun j => if j = k then (1 : Ω) else 0
    have h2 : ∑ j, (if j = k then (1 : Ω) else 0) • e j = e k := by simp
    rw [h2] at h1
    rw [h1]
    refine Finset.sup_le fun j _ => ?_
    by_cases hj : j = k <;> simp [hj]
  have hcoefImpl : ∀ φ ∈ arithmeticInProof_51 M G, ∃ c : Fin r → Ω, (∀ j, b.1 (c j) ≤ 1) ∧ ∑ j, c j • e j = φ := by
    intro φ hφ
    rw [hsecImpl] at hφ
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (by rw [hspanImpl]; exact hφ.1)
    refine ⟨c, fun j => ?_, hc⟩
    have h1 := appendInProof_8 c
    rw [hc] at h1
    rw [h1] at hφ
    exact Finset.sup_le_iff.1 hφ.2 j (Finset.mem_univ _)
  obtain ⟨-, hR⟩ := hLK.rings L Ω F t hB X b S M hM
  have hbEq := hLK.reduceInProof L Ω F t hB X b S M hM G hG
  refine ⟨Finset.univ.image e, ?_, fun β => ?_⟩
  · intro a ha
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha
    exact he k
  obtain ⟨hRb, hComapSubmoduleIdentity_3, -, hAintInProof⟩ := hR β
  have hO : ∀ f ∈ arithmeticInProof_51 M G, f / G β ∈ M.idealMvPowerSeries β := fun f hf => hf β
  have subInProof_41 : ∀ a ∈ M.idealMvPowerSeries β, M.ev β a ≠ 0 → (valuationSubringInProof_17 M β).valuation a = 1 := fun a ha h => by
    obtain ⟨h0, hi⟩ := ((hAintInProof a ha).2.2.2).1 h
    exact (Span.valuationIffCoeff _ (hAintInProof a ha).1).1 ⟨h0, (hAintInProof a⁻¹ hi).1⟩
  have hADistinct_6 : ∀ a ∈ M.idealMvPowerSeries β, (valuationSubringInProof_17 M β).valuation a = 1 → a ≠ 0 ∧ a⁻¹ ∈ M.idealMvPowerSeries β := fun a ha h => by
    obtain ⟨h0, hi⟩ := (Span.valuationIffCoeff _ (hAintInProof a ha).1).2 h
    exact ⟨h0, (hAintInProof a ha).2.2.1 hi⟩
  obtain ⟨φ, hφ, logHeightLeFinrank⟩ := (hbEq β).1 fun i => by have := hd i; omega
  obtain ⟨c, hc, hAddBound_29⟩ := hcoefImpl φ hφ
  have hsum : φ / G β = ∑ j, algebraMap Ω F (c j) * (e j / G β) := by
    rw [← hAddBound_29, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, mul_div_assoc]
  have hRingHomEqBy := subInProof_41 _ (hO φ hφ) (by rw [logHeightLeFinrank]; exact one_ne_zero)
  rw [hsum] at hRingHomEqBy
  obtain ⟨k, -, hk⟩ := Span.specMapIdentity_3 (valuationSubringInProof_17 M β) Finset.univ _ _ (fun j _ => hComapSubmoduleIdentity_3 _ (hc j))
    (fun j _ => (hAintInProof _ (hO _ (he j))).1) hRingHomEqBy
  obtain ⟨hk0Impl, hCurIdentity⟩ := hADistinct_6 _ (hO _ (he k)) hk
  have mvPolynomialOptionEquivPolynomial : e k ≠ 0 := (div_ne_zero_iff.1 hk0Impl).1
  rw [inv_div] at hCurIdentity
  refine ⟨e k, Finset.mem_image_of_mem _ (Finset.mem_univ _), mvPolynomialOptionEquivPolynomial, hCurIdentity, fun hβ => ?_⟩
  obtain ⟨⟨A, hA⟩, -⟩ := hK.model.split L Ω F t hB X b S M hM β
  have hMulEqBy_121 : ∀ x ∈ M.idealMvPowerSeries β, ∀ y ∈ M.idealMvPowerSeries β, x * y ∈ M.idealMvPowerSeries β := by
    intro x hx y hy
    rw [← hA] at hx hy ⊢
    exact A.mul_mem hx hy
  have hDifferentiableOn : ∀ f ∈ arithmeticInProof_51 M G, f / e k ∈ M.idealMvPowerSeries β := fun f hf => by
    have h1 : f / e k = f / G β * (G β / e k) := by
      have := hG.ne β
      field_simp
    rw [h1]
    exact hMulEqBy_121 _ (hO f hf) _ hCurIdentity
  have edgeInProof_6 : ∀ o ∈ M.idealMvPowerSeries β, M.gen X β * X.D o ∈ M.idealMvPowerSeries β := fun o ho =>
    (((spanCondition_9 L Ω F t hB X b S M hM 0 0 (fun c => by simp) (fun c => by simp)).2 β).2 o ho).2
  obtain ⟨φ₂, hφ₂, hordImpl, -⟩ := (hbEq β).2 hd
  obtain ⟨c₂, hc₂, hHcoef⟩ := hcoefImpl φ₂ hφ₂
  have hψ : φ₂ / e k ∈ M.idealMvPowerSeries β := hDifferentiableOn _ hφ₂
  have hwO : M.gen X β * X.D (φ₂ / e k) ∈ M.idealMvPowerSeries β := edgeInProof_6 _ hψ
  have hw : (valuationSubringInProof_17 M β).valuation (M.gen X β * X.D (φ₂ / e k)) = 1 := by
    have hV := hM.toValuationAlgebraMapInjRedData
    have hparImpl := hM.par β
    obtain ⟨-, mvPolynomialEval_42, hz⟩ := hK.model.vertex L Ω F t hB X b S M hM β.1
    have hValuationIdentity_4 := ((hK.loc.localInProof_2 L Ω F t hB X b).1 _ _ mvPolynomialEval_42).2
    have hrd := hK.loc.localRedCondition L Ω F t hB X b S M hM
    have hgeImpl : ∀ a ∈ M.idealMvPowerSeries β, β.2.oneLeFinrank 0 (M.red β.1 a) := fun a ha => ((hRb a).1 (hAintInProof a ha).1).2
    have hRedIdentity_7 : M.red β.1 1 = 1 := by simpa using hV.polynomialIdentityEqAlgebraMap β.1 1
    have hu : e k / G β ∈ M.idealMvPowerSeries β := hO _ (he k)
    have hxy : M.red β.1 (G β / e k) * M.red β.1 (e k / G β) = 1 := by
      have h1 : G β / e k * (e k / G β) = 1 := by
        have := hG.ne β
        field_simp
      rw [← hV.polynomialIdentityIdentity _ _ _ hCurIdentity.2.1 hu.2.1, h1, hRedIdentity_7]
    have hx0 : M.red β.1 (G β / e k) ≠ 0 := left_ne_zero_of_mul_eq_one hxy
    have hy0 : M.red β.1 (e k / G β) ≠ 0 := right_ne_zero_of_mul_eq_one hxy
    have hord1 : β.2.valuationIdentity (M.red β.1 (G β / e k)) = 0 := by
      have h1 := hC.unfoldVAdd L (S.K β.1) β.2 _ _ hx0 hy0
      rw [hxy] at h1
      have h2 : β.2.valuationIdentity (1 : S.K β.1) = 0 := by
        simpa using hC.ratFunc L (S.K β.1) β.2 1 one_ne_zero
      have h3 := (hgeImpl _ hCurIdentity).resolve_left hx0
      have h4 := (hgeImpl _ hu).resolve_left hy0
      omega
    have hConstantCoeffEqZero : M.red β.1 (φ₂ / G β) ≠ 0 := fun h => by
      rw [h, Span.valuationEqWithZero] at hordImpl
      exact absurd hordImpl (by norm_num)
    have hValuationIdentityIdentity_47 : β.2.valuationIdentity (M.red β.1 (φ₂ / e k)) = 1 := by
      have h1 : φ₂ / e k = φ₂ / G β * (G β / e k) := by
        have := hG.ne β
        field_simp
      rw [h1, hV.polynomialIdentityIdentity _ _ _ (hO _ hφ₂).2.1 hCurIdentity.2.1, hC.unfoldVAdd L (S.K β.1) β.2 _ _ hConstantCoeffEqZero hx0, hordImpl,
        hord1, add_zero]
    have hA1 : M.v β.1 (X.D (φ₂ / e k) / X.D (M.z β.1)) ≤ 1 := (hValuationIdentity_4 _).trans hψ.2.1
    have hB1 : M.v β.1 (X.D (M.par β) / X.D (M.z β.1)) ≤ 1 := (hValuationIdentity_4 _).trans hparImpl.1.2.1
    have hABound_2 : M.red β.1 (X.D (φ₂ / e k) / X.D (M.z β.1)) = (S.X β.1).D (M.red β.1 (φ₂ / e k)) := by
      simpa [EtaleCoordinates.ratFuncEqTop] using hrd β.1 _ hψ.2.1
    have bInProof_3 : M.red β.1 (X.D (M.par β) / X.D (M.z β.1)) = (S.X β.1).D (M.red β.1 (M.par β)) := by
      simpa [EtaleCoordinates.ratFuncEqTop] using hrd β.1 _ hparImpl.1.2.1
    obtain ⟨hSpan_5, hDetIdentity_9⟩ := Span.valuationIdentityDistinct_11 hC (S.X β.1) β.2 hValuationIdentityIdentity_47
    obtain ⟨hPolynomialNonneg, hAdjoinMembership⟩ := Span.valuationIdentityDistinct_11 hC (S.X β.1) β.2 hparImpl.2.1
    have hB0 : X.D (M.par β) ≠ 0 := fun h => hPolynomialNonneg (by
      rw [← bInProof_3, h, zero_div]
      exact (hV.polynomialIdentityEqZero _ 0 (by simp)).2 (by simp))
    have hgen : M.gen X β = 1 / X.D (M.par β) := by simp [EtaleCoordinates.gen, hβ]
    have hMem_22 : X.D (φ₂ / e k) / X.D (M.z β.1) =
        M.gen X β * X.D (φ₂ / e k) * (X.D (M.par β) / X.D (M.z β.1)) := by
      rw [hgen]
      field_simp
    have hred : (S.X β.1).D (M.red β.1 (φ₂ / e k)) =
        M.red β.1 (M.gen X β * X.D (φ₂ / e k)) * (S.X β.1).D (M.red β.1 (M.par β)) := by
      rw [← hABound_2, ← bInProof_3, hMem_22]
      exact hV.polynomialIdentityIdentity _ _ _ hwO.2.1 hB1
    have hw0 : M.red β.1 (M.gen X β * X.D (φ₂ / e k)) ≠ 0 := fun h => hSpan_5 (by rw [hred, h, zero_mul])
    have hValuationIdentityEqWithZero : β.2.valuationIdentity (M.red β.1 (M.gen X β * X.D (φ₂ / e k))) = 0 := by
      have h1 := hC.unfoldVAdd L (S.K β.1) β.2 _ _ hw0 hPolynomialNonneg
      rw [← hred] at h1
      omega
    refine subInProof_41 _ hwO fun h0 => ?_
    have h1 := hC.ratFunc_2 L (S.K β.1) β.2 (M.red β.1 (M.gen X β * X.D (φ₂ / e k))) (Or.inr (by omega))
    change β.2.val (M.red β.1 _) = 0 at h0
    rw [h0, map_zero, sub_zero] at h1
    rcases h1 with h | h
    · exact hw0 h
    · omega
  have hMaxCard : M.gen X β * X.D (φ₂ / e k) =
      ∑ j, algebraMap Ω F (c₂ j) * (M.gen X β * X.D (e j / e k)) := by
    rw [← hHcoef, Finset.sum_div, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_div_assoc, Derivation.map_smul, Algebra.smul_def]
    ring
  rw [hMaxCard] at hw
  obtain ⟨j, -, hj⟩ := Span.specMapIdentity_3 (valuationSubringInProof_17 M β) Finset.univ _ _ (fun j _ => hComapSubmoduleIdentity_3 _ (hc₂ j))
    (fun j _ => (hAintInProof _ (edgeInProof_6 _ (hDifferentiableOn _ (he j)))).1) hw
  obtain ⟨hj0, hBBoundIdentity⟩ := hADistinct_6 _ (edgeInProof_6 _ (hDifferentiableOn _ (he j))) hj
  exact ⟨e j, Finset.mem_image_of_mem _ (Finset.mem_univ _), right_ne_zero_of_mul hj0,
    edgeInProof_6 _ (hDifferentiableOn _ (he j)), hBBoundIdentity⟩

end Arithmetic.Parshin.CanonicalClassInequality
