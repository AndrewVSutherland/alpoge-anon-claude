module
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableCondition
public import P.EffectiveHeightBounds.WittVectorHeights.LogHeightEqFinrank

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial NumberField Height Module PadicValNatData

open Arithmetic.AbelianHeights.OfIntPadicValRatTheory

private lemma finitePlaceEqSum {K : Type} [Field K] [NumberField K] {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) (f : FinitePlace K → ℝ) :
    ∑ᶠ (w : FinitePlace K) (_ : w ∈ finitePlace_2 K S), f w =
      ∑ w ∈ (finitePlace_10 (K := K) hS).toFinset, f w :=
  finsum_mem_eq_finite_toFinset_sum f (finitePlace_10 hS)

private lemma keyToFinsetEq {K : Type} [Field K] [NumberField K] {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) {ι : Type} [Finite ι] {l : K} {x : ι → K} (hl : l ≠ 0)
    (hprim : ∀ q ∈ S, IsDedekindDomainHeightOneSpectrum q (fun i => l * x i)) :
    finitePlaceFinitePlace_2 S l = -finitePlaceFinitePlace S x := by
  have key : ∀ w ∈ (finitePlace_10 (K := K) hS).toFinset,
      Real.log (w l) = -Real.log (⨆ i, w (x i)) := by
    intro w hw
    obtain ⟨q, hq, hqw⟩ := (Set.Finite.mem_toFinset _).mp hw
    have h1 := oneIdentity_68 (hprim q hq) w hqw
    simp only [map_mul] at h1
    rw [← Real.mul_iSup_of_nonneg (apply_nonneg w l)] at h1
    have hpos : 0 < w l := FinitePlace.pos_iff.mpr hl
    have h2 : (⨆ i, w (x i)) = (w l)⁻¹ := eq_inv_of_mul_eq_one_right h1
    rw [h2, Real.log_inv, neg_neg]
  unfold finitePlaceFinitePlace_2 finitePlaceFinitePlace
  rw [finitePlaceEqSum hS, finitePlaceEqSum hS, Finset.sum_congr rfl key,
    Finset.sum_neg_distrib]

private lemma addIdentity_288 {K : Type} [Field K] [NumberField K] {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) {ι : Type} [Finite ι] {l G : K} {W : ι → K} (hl : l ≠ 0)
    (hG : G ≠ 0) (k : ℕ) (hprim : ∀ q ∈ S, IsDedekindDomainHeightOneSpectrum q (fun i => l ^ k * W i / G)) :
    finitePlaceFinitePlace_2 S G = k * finitePlaceFinitePlace_2 S l + finitePlaceFinitePlace S W := by
  have key : ∀ w ∈ (finitePlace_10 (K := K) hS).toFinset,
      Real.log (w G) = k * Real.log (w l) + Real.log (⨆ i, w (W i)) := by
    intro w hw
    obtain ⟨q, hq, hqw⟩ := (Set.Finite.mem_toFinset _).mp hw
    have h1 := oneIdentity_68 (hprim q hq) w hqw
    have inlInProof_58 : 0 < w G := FinitePlace.pos_iff.mpr hG
    have hlpImpl : 0 < w l := FinitePlace.pos_iff.mpr hl
    have h3 : ∀ i, w (l ^ k * W i / G) = (w l ^ k * (w G)⁻¹) * w (W i) := by
      intro i
      rw [map_div₀, map_mul, map_pow]
      ring
    simp only [h3] at h1
    rw [← Real.mul_iSup_of_nonneg (by positivity)] at h1
    have h4 : (⨆ i, w (W i)) = w G / w l ^ k := by
      field_simp at h1 ⊢
      linarith
    rw [h4, Real.log_div inlInProof_58.ne' (by positivity), Real.log_pow]
    ring
  unfold finitePlaceFinitePlace_2 finitePlaceFinitePlace
  rw [finitePlaceEqSum hS, finitePlaceEqSum hS, finitePlaceEqSum hS,
    Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.mul_sum]

private lemma infinitePlaceBound {K : Type} [Field K] [NumberField K] {ι : Type} [Finite ι] {G : K}
    {W : ι → K} {B : ℝ} (hG : G ≠ 0) (hb : ∀ v : InfinitePlace K, ∀ i, v (W i / G) ≤ Real.exp B)
    (hpos : ∀ v : InfinitePlace K, ∃ i, 0 < v (W i)) :
    infinitePlaceMult_8 W ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (v G) + B * finrank ℚ K := by
  have key : ∀ v : InfinitePlace K,
      (v.mult : ℝ) * Real.log (⨆ i, v (W i)) ≤ (v.mult : ℝ) * Real.log (v G) + v.mult * B := by
    intro v
    obtain ⟨i₀, hi₀⟩ := hpos v
    have inlInProof_58 : 0 < v G := v.pos_iff.mpr hG
    have hbdd : BddAbove (Set.range fun i => v (W i)) := (Set.finite_range _).bddAbove
    have hsup : 0 < ⨆ i, v (W i) := lt_of_lt_of_le hi₀ (le_ciSup hbdd i₀)
    have hle : (⨆ i, v (W i)) ≤ v G * Real.exp B := by
      have : Nonempty ι := ⟨i₀⟩
      refine ciSup_le fun i => ?_
      have := hb v i
      rw [map_div₀, div_le_iff₀ inlInProof_58] at this
      linarith
    have := Real.log_le_log hsup hle
    rw [Real.log_mul inlInProof_58.ne' (Real.exp_pos B).ne', Real.log_exp] at this
    have hm : (0 : ℝ) ≤ v.mult := Nat.cast_nonneg _
    nlinarith
  unfold infinitePlaceMult_8
  calc ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (⨆ i, v (W i))
      ≤ ∑ v : InfinitePlace K, ((v.mult : ℝ) * Real.log (v G) + v.mult * B) :=
        Finset.sum_le_sum fun v _ => key v
    _ = _ := by
      have hsmImpl : (∑ v : InfinitePlace K, (v.mult : ℝ)) = finrank ℚ K := by
        exact_mod_cast InfinitePlace.sum_mult_eq
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsmImpl]
      ring

private lemma finrankBound_36 {K : Type} [Field K] [NumberField K] {ι : Type} [Finite ι]
    {x : ι → K} {B : ℝ} (hlowImpl : ∀ v : InfinitePlace K, ∃ i, Real.exp (-B) ≤ v (x i)) :
    -B * finrank ℚ K ≤ infinitePlaceMult_8 x := by
  have key : ∀ v : InfinitePlace K, (v.mult : ℝ) * -B ≤ (v.mult : ℝ) * Real.log (⨆ i, v (x i)) := by
    intro v
    obtain ⟨i₀, hi₀⟩ := hlowImpl v
    have hbdd : BddAbove (Set.range fun i => v (x i)) := (Set.finite_range _).bddAbove
    have h1 : Real.exp (-B) ≤ ⨆ i, v (x i) := hi₀.trans (le_ciSup hbdd i₀)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  unfold infinitePlaceMult_8
  have hsmImpl : (∑ v : InfinitePlace K, (v.mult : ℝ)) = finrank ℚ K := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  calc -B * finrank ℚ K = ∑ v : InfinitePlace K, (v.mult : ℝ) * -B := by
        rw [← Finset.sum_mul, hsmImpl]
        ring
    _ ≤ _ := Finset.sum_le_sum fun v _ => key v

private lemma powEqAdd_5 {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {A A' P Q P' Q' R : ℚ}
    (hA : A ≠ 0) (hA' : A' ≠ 0) (hP : P ≠ 0) (hQ : Q ≠ 0) (hP' : P' ≠ 0) (hQ' : Q' ≠ 0)
    (hR : R ≠ 0) (a' k m₁ m₂ : ℕ) :
    padicValRatLog S (A ^ a' * (P * Q) ^ k * R ^ m₁ / (A' ^ a' * (P' * Q') ^ k * R ^ m₂)) =
      a' * padicValRatLog S A + k * (padicValRatLog S P + padicValRatLog S Q) + m₁ * padicValRatLog S R -
        (a' * padicValRatLog S A' + k * (padicValRatLog S P' + padicValRatLog S Q') + m₂ * padicValRatLog S R) := by
  have hPQ := mul_ne_zero hP hQ
  have hPQ' := mul_ne_zero hP' hQ'
  rw [subIdentity_82 hS (by positivity) (by positivity), mulEqAdd_15 hS (by positivity) (by positivity),
    mulEqAdd_15 hS (by positivity) (by positivity), mulEqAdd_15 hS (by positivity) (by positivity),
    mulEqAdd_15 hS (by positivity) (by positivity), powEqMul_17 hS hA, powEqMul_17 hS hA',
    powEqMul_17 hS hPQ, powEqMul_17 hS hPQ', powEqMul_17 hS hR, powEqMul_17 hS hR, mulEqAdd_15 hS hP hQ,
    mulEqAdd_15 hS hP' hQ']

private lemma addLeX_3
    {a a' g e k m B ℓ d d₀ d' r ln hW hT δ MonotoneCharZeroCondition ProjectiveVarietiesImpl natDenominatorInProof_2 submoduleInProof_72 submoduleInProof_66 subgroupRingAut projectiveVarietiesSubmodule projectiveVarietiesSubmodule_2 X : ℝ}
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (hg : 0 ≤ g) (he : 0 ≤ e) (hB : 0 ≤ B) (hℓ : 0 ≤ ℓ)
    (hd₀ : 0 < d₀) (hr : 1 ≤ r) (hdr : d' = d₀ * r) (hDBound_6 : d' ≤ d) (hDBound_5 : d₀ ≤ d) (hrd : r ≤ d)
    (hX : X = a' * ln + g * a * (MonotoneCharZeroCondition + ProjectiveVarietiesImpl) + (m - (a * (e - g * k) + 1)) * -(-subgroupRingAut) -
      (a' * projectiveVarietiesSubmodule + g * a * (projectiveVarietiesSubmodule_2 + -(k * -subgroupRingAut + submoduleInProof_72)) + m * -(-subgroupRingAut)))
    (hSC : -d₀ * B * d' ≤ MonotoneCharZeroCondition) (hProjectiveVarietiesBound : natDenominatorInProof_2 ≤ ProjectiveVarietiesImpl + B * d') (hHWEqSubmodule : hW = natDenominatorInProof_2 + submoduleInProof_72)
    (hMulEqSubmodule : r * hT = submoduleInProof_66 + subgroupRingAut) (hAx : -B * d' ≤ submoduleInProof_66) (hLe_123 : projectiveVarietiesSubmodule ≤ ℓ)
    (hAddBound_37 : projectiveVarietiesSubmodule_2 ≤ r * (δ + 2 * ℓ)) :
    a' * ln + a * d' * (g * (hW / d') - e * (hT / d₀) - g * (δ / d₀)) - d' * (hT / d₀) -
      ((g * d * (d + 1) + e * d + d) * B + (2 * g * d + 1) * ℓ) * (a + a' + 1) ≤ X := by
  have hd' : 0 < d' := by
    rw [hdr]
    exact mul_pos hd₀ (by linarith)
  have hd0Impl : 0 ≤ d := by linarith
  have hMvPolynomialEqBy_6 : 0 ≤ d₀ := hd₀.le
  have hr0 : 0 ≤ r := by linarith
  have hHdIdentity : 0 ≤ d' := hd'.le
  have hga : 0 ≤ g * a := by positivity
  have hae : 0 ≤ a * e + 1 := by positivity
  have colIdentityMemValuationSubring := mul_le_mul_of_nonneg_left hSC hga
  have BinaryPolynomialImpl : g * a * (hW - B * d') ≤ g * a * (ProjectiveVarietiesImpl + submoduleInProof_72) := mul_le_mul_of_nonneg_left (by linarith) hga
  have subIff : (a * e + 1) * subgroupRingAut ≤ (a * e + 1) * (r * hT + B * d') :=
    mul_le_mul_of_nonneg_left (by linarith) hae
  have ModelSpecCondition := mul_le_mul_of_nonneg_left hLe_123 ha'
  have ModelSpecCondition_2 := mul_le_mul_of_nonneg_left hAddBound_37 hga
  have hL : a * d' * (g * (hW / d') - e * (hT / d₀) - g * (δ / d₀)) - d' * (hT / d₀) =
      a * g * hW - a * e * r * hT - a * g * r * δ - r * hT := by
    rw [hdr]
    field_simp
  have IsNoetherianRingIsAlgebraicCondition : g * a * (d₀ * B * d') ≤ g * a * (d * B * d) := by gcongr
  have hMulEqGcongr_2 : g * a * (B * d') ≤ g * a * (B * d) := by gcongr
  have valuationSubringInProof_4 : (a * e + 1) * (B * d') ≤ (a * e + 1) * (B * d) := by gcongr
  have MatrixIntermediateFieldCondition_4 : g * a * (r * (2 * ℓ)) ≤ g * a * (d * (2 * ℓ)) := by gcongr
  have submoduleMatrix : 0 ≤ g * d * (d + 1) * B * (a' + 1) := by positivity
  have N2 : 0 ≤ e * d * B * (a' + 1) := by positivity
  have onePoint_2 : 0 ≤ d * B * (a + a') := by positivity
  have AlgebraicNumbersIsCMCondition_2 : 0 ≤ 2 * g * d * ℓ * (a' + 1) := by positivity
  have SubmoduleSubmonoidMatrixCondition : 0 ≤ ℓ * (a + 1) := by positivity
  rw [hX]
  linarith [colIdentityMemValuationSubring, BinaryPolynomialImpl, subIff, ModelSpecCondition, ModelSpecCondition_2, IsNoetherianRingIsAlgebraicCondition, hMulEqGcongr_2, valuationSubringInProof_4, MatrixIntermediateFieldCondition_4, submoduleMatrix, N2, onePoint_2, AlgebraicNumbersIsCMCondition_2, SubmoduleSubmonoidMatrixCondition, hL]

private theorem logBound_369 (𝒞 : Cone) (g e d : ℕ) (K C₀ : ℝ) (c₀ : ℕ) (a₀ : 𝒞.θ)
    (α : 𝒞.A) (a a' : ℕ)
    (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (t : 𝒞.θ → L) (y : 𝒞.η → L') (D subringMvPowerSeries : PadicValNatData 𝒞 L L') (n boxSubmoduleZMod : ℤ) (S : Finset ℕ)
    (hgood : 𝒞.FinrankIntermediateFieldCondition d K a₀ α t y) (hD : D.IntermediateFieldAdjoinCondition_7 g t y)
    (hDb : D.ExpValuationIdentityCondition C₀ t y) (hS : ∀ q ∈ S, q.Prime) (hout : D.PrimeIsDedekindDomainCondition S n t y)
    (hn : 0 < n) (hDS : subringMvPowerSeries.IntermediateFieldAdjoinCondition_7 g t y) (hprim : subringMvPowerSeries.PadicValNatAdjoinCondition S c₀ t y) (hnS : 0 < boxSubmoduleZMod)
    (hvalImpl : ∀ q ∈ S, padicValInt q boxSubmoduleZMod ≤ padicValNat q c₀) :
    (a' : ℝ) * Real.log n + a * finrank ℚ L' * (g * (logHeight
        (fun f => aeval (𝒞.elimAlgebraMap t y) (𝒞.W f)) / finrank ℚ L') - e * logHeightFinrank t -
        g * (Real.log |(discr L : ℝ)| / finrank ℚ L)) - finrank ℚ L' * logHeightFinrank t -
        (((g * d * (d + 1) + e * d + d : ℕ) : ℝ) * |C₀| +
          ((2 * g * d + 1 : ℕ) : ℝ) * Real.log (c₀ + 1)) * (a + a' + 1) ≤
      Real.log (padicValIntInProof S (normAlgebraMap D subringMvPowerSeries n boxSubmoduleZMod g e a a').num) := by
  have : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  obtain ⟨hdd, -, -, -, ht0Impl, ⟨f₀, hf₀⟩, -⟩ := hgood
  obtain ⟨-, hHcompG, hDs, hcompG, -⟩ := hD
  obtain ⟨-, hPrimrec_4, hSMembership_2, hSLeSubmoduleCompletion, -⟩ := hDS
  obtain ⟨-, -, -, hPrimrec_3, hDx, hAlgebraMapIdentity_70, -⟩ := hDb
  obtain ⟨hIsIntegralEqBy_3, -, hProdMembership⟩ := hprim
  have hB : 0 ≤ |C₀| := abs_nonneg C₀
  have hExpIdentity_31 : Real.exp (-|C₀|) ≤ Real.exp (-C₀) :=
    Real.exp_le_exp.mpr (neg_le_neg (le_abs_self C₀))
  have hExpEqExpLeExp_7 : Real.exp C₀ ≤ Real.exp |C₀| := Real.exp_le_exp.mpr (le_abs_self C₀)
  have hℓ : 0 ≤ Real.log ((c₀ : ℝ) + 1) :=
    Real.log_nonneg (by have := c₀.cast_nonneg (α := ℝ); linarith)
  have hd₀ : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hr1 : (1 : ℝ) ≤ finrank L L' := by exact_mod_cast Module.finrank_pos
  have hFinrankEqFinrankPos_7 : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hdr : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ L L').symm
  have hDBound_6 : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast hdd
  have hDBound_5 : (finrank ℚ L : ℝ) ≤ d := by nlinarith
  have hrd : (finrank L L' : ℝ) ≤ d := by nlinarith
  have hsmImpl : (∑ v : InfinitePlace L', (v.mult : ℝ)) = finrank ℚ L' := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hValueNonneg_102 :
      algebraMap L L' (Polynomial.aeval D.polynomialMvPolynomial (Polynomial.derivative (minpoly ℚ D.polynomialMvPolynomial))) ≠ 0 :=
    (map_ne_zero _).mpr (polynomialNeZero_2 _)
  have hAlgebraMapDistinct_3 :
      algebraMap L L' (Polynomial.aeval subringMvPowerSeries.polynomialMvPolynomial (Polynomial.derivative (minpoly ℚ subringMvPowerSeries.polynomialMvPolynomial))) ≠ 0 :=
    (map_ne_zero _).mpr (polynomialNeZero_2 _)
  have hValueNonneg_23 : algebraMap L L' (subringMvPowerSeries.s / D.s) ≠ 0 := (map_ne_zero _).mpr (div_ne_zero hSMembership_2 hDs)
  have hptImpl : ∀ (E : PadicValNatData 𝒞 L L') (i : 𝒞.θ),
      E.valuationIdentity_4 t y (Sum.inl i) = algebraMap L L' (E.s * t i) := fun _ _ => rfl
  have hW : ∀ (E : PadicValNatData 𝒞 L L') (f : 𝒞.Φ), aeval (E.valuationIdentity_4 t y) (𝒞.W f) =
      algebraMap L L' E.s ^ 𝒞.k₁ * aeval (𝒞.elimAlgebraMap t y) (𝒞.W f) :=
    fun E f => aevalEqAlgebraMap_4 𝒞 E.s t y f
  have hsS : algebraMap L L' subringMvPowerSeries.s = algebraMap L L' (subringMvPowerSeries.s / D.s) * algebraMap L L' D.s := by
    rw [← map_mul, div_mul_cancel₀ _ hDs]
  have hxS : (fun i => subringMvPowerSeries.valuationIdentity_4 t y (Sum.inl i)) =
      fun i => algebraMap L L' (subringMvPowerSeries.s / D.s) * D.valuationIdentity_4 t y (Sum.inl i) := by
    funext i
    rw [hptImpl, hptImpl, map_mul, map_mul, hsS, mul_assoc]
  have hLogHeightAeval : subringMvPowerSeries.omega t y = fun f =>
      algebraMap L L' (subringMvPowerSeries.s / D.s) ^ 𝒞.k₁ * aeval (D.valuationIdentity_4 t y) (𝒞.W f) / subringMvPowerSeries.G := by
    funext f
    simp only [PadicValNatData.omega]
    rw [hW, hW, hsS, mul_pow, mul_assoc]
  have hlam : finitePlaceFinitePlace_2 S (algebraMap L L' (subringMvPowerSeries.s / D.s)) =
      -finitePlaceFinitePlace S (fun i => D.valuationIdentity_4 t y (Sum.inl i)) :=
    keyToFinsetEq hS hValueNonneg_23 fun q hq => by
      have := (hProdMembership q hq).1
      rw [hxS] at this
      exact this
  have hBallMembership_3 : finitePlaceFinitePlace_2 S subringMvPowerSeries.G = 𝒞.k₁ * finitePlaceFinitePlace_2 S (algebraMap L L' (subringMvPowerSeries.s / D.s)) +
      finitePlaceFinitePlace S (fun f => aeval (D.valuationIdentity_4 t y) (𝒞.W f)) :=
    addIdentity_288 hS hValueNonneg_23 hSLeSubmoduleCompletion 𝒞.k₁ fun q hq => by
      have := (hProdMembership q hq).2.2.2
      rw [hLogHeightAeval] at this
      exact this
  have hnotinImpl : ∀ w : FinitePlace L', w ∉ finitePlace_2 L' S →
      ∃ q, q.Prime ∧ q ∉ S ∧ (q : 𝓞 L') ∈ w.maximalIdeal.asIdeal := by
    intro w hw
    obtain ⟨q, hq, hqw⟩ := primeMemMaximalIdeal w
    exact ⟨q, hq, fun hqS => hw ⟨q, hqS, hqw⟩, hqw⟩
  have hWNotMem : ∀ w : FinitePlace L', w ∉ finitePlace_2 L' S →
      w (algebraMap L L' (Polynomial.aeval D.polynomialMvPolynomial (Polynomial.derivative (minpoly ℚ D.polynomialMvPolynomial)))) = 1 := by
    intro w hw
    obtain ⟨q, hq, hqS, hqw⟩ := hnotinImpl w hw
    exact (finitePlaceIffAsIdeal w _).mpr ((hout.2 q hq hqS).1 w.maximalIdeal hqw).1
  have hFinitePlace_9 : ∀ w : FinitePlace L', w ∉ finitePlace_2 L' S → w D.G = 1 := by
    intro w hw
    obtain ⟨q, hq, hqS, hqw⟩ := hnotinImpl w hw
    exact (finitePlaceIffAsIdeal w _).mpr ((hout.2 q hq hqS).1 w.maximalIdeal hqw).2
  have hWNotMem_2 : ∀ w : FinitePlace L', w ∉ finitePlace_2 L' S →
      ⨆ i, w (D.valuationIdentity_4 t y (Sum.inl i)) = 1 := by
    intro w hw
    obtain ⟨q, hq, hqS, hqw⟩ := hnotinImpl w hw
    exact oneIdentity_68 (hout.2 q hq hqS).2.1 w hqw
  have hWNotMem_3 : ∀ w : FinitePlace L', w ∉ finitePlace_2 L' S →
      ⨆ f, w (aeval (D.valuationIdentity_4 t y) (𝒞.W f)) = 1 := by
    intro w hw
    obtain ⟨q, hq, hqS, hqw⟩ := hnotinImpl w hw
    exact oneIdentity_68 (hout.2 q hq hqS).2.2.2 w hqw
  have hValuationIdentityDistinct : (fun i => D.valuationIdentity_4 t y (Sum.inl i)) ≠ 0 := by
    intro h
    have := congrFun h a₀
    simp [hptImpl, hDs, ht0Impl] at this
  have hAevalDistinct_14 : (fun f => aeval (D.valuationIdentity_4 t y) (𝒞.W f)) ≠ 0 := by
    intro h
    have := congrFun h f₀
    simp [hW, hDs, hf₀] at this
  have hhx : logHeight (fun i => D.valuationIdentity_4 t y (Sum.inl i)) = finrank L L' * logHeight t := by
    simp only [hptImpl]
    exact logHeightEqFinrank_3 hDs t
  have hLogHeightIdentity : logHeight (fun f => aeval (D.valuationIdentity_4 t y) (𝒞.W f)) =
      logHeight (fun f => aeval (𝒞.elimAlgebraMap t y) (𝒞.W f)) := by
    have : (fun f => aeval (D.valuationIdentity_4 t y) (𝒞.W f)) =
        (algebraMap L L' D.s ^ 𝒞.k₁) • (fun f => aeval (𝒞.elimAlgebraMap t y) (𝒞.W f)) := by
      funext f
      rw [hW]
      rfl
    rw [this, logHeight_smul_eq_logHeight _ (pow_ne_zero _ ((map_ne_zero _).mpr hDs))]
  have hMulEqSubmodule := logHeightEqAdd hS hValuationIdentityDistinct hWNotMem_2
  have hHWEqSubmodule := logHeightEqAdd hS hAevalDistinct_14 hWNotMem_3
  have hembImpl : ∀ (v : InfinitePlace L') (z : L'), v z = ‖v.embedding z‖ :=
    fun v z => (InfinitePlace.norm_embedding_eq v z).symm
  have hFinrankIdentity_27 : -|C₀| * finrank ℚ L' ≤ infinitePlaceMult_8 (fun i => D.valuationIdentity_4 t y (Sum.inl i)) :=
    finrankBound_36 fun v => by
      obtain ⟨i, hi⟩ := (hDx v.embedding).1
      exact ⟨i, by rw [hembImpl]; exact hExpIdentity_31.trans hi⟩
  have hAevalBound : infinitePlaceMult_8 (fun f => aeval (D.valuationIdentity_4 t y) (𝒞.W f)) ≤
      ∑ v : InfinitePlace L', (v.mult : ℝ) * Real.log (v D.G) + |C₀| * finrank ℚ L' := by
    refine infinitePlaceBound hcompG (fun v f => ?_) (fun v => ?_)
    · rw [hembImpl]
      exact ((hAlgebraMapIdentity_70 v.embedding).2 f).trans hExpEqExpLeExp_7
    · obtain ⟨f, hf⟩ := (hAlgebraMapIdentity_70 v.embedding).1
      refine ⟨f, ?_⟩
      have h1 : 0 < v (D.omega t y f) := by
        rw [hembImpl]
        exact lt_of_lt_of_le (Real.exp_pos _) hf
      simp only [PadicValNatData.omega, map_div₀] at h1
      by_contra hle
      have h0 : v (aeval (D.valuationIdentity_4 t y) (𝒞.W f)) = 0 :=
        le_antisymm (not_lt.mp hle) (apply_nonneg _ _)
      rw [h0, zero_div] at h1
      exact lt_irrefl _ h1
  have hExpIdentity_38 : ∀ φ ψ : L →+* ℂ, φ ≠ ψ → Real.exp (-|C₀|) ≤ ‖φ D.polynomialMvPolynomial - ψ D.polynomialMvPolynomial‖ :=
    fun φ ψ h => hExpIdentity_31.trans (hPrimrec_3 φ ψ h)
  have hFinrankLeInfinitePlace : -(finrank ℚ L : ℝ) * |C₀| * finrank ℚ L' ≤ ∑ v : InfinitePlace L', (v.mult : ℝ) *
      Real.log (v (algebraMap L L'
        (Polynomial.aeval D.polynomialMvPolynomial (Polynomial.derivative (minpoly ℚ D.polynomialMvPolynomial))))) := by
    calc -(finrank ℚ L : ℝ) * |C₀| * finrank ℚ L' =
          ∑ v : InfinitePlace L', (v.mult : ℝ) * (-(finrank ℚ L : ℝ) * |C₀|) := by
          rw [← Finset.sum_mul, hsmImpl]
          ring
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
          (finrankLeLog_3 hB hHcompG hExpIdentity_38 v) (Nat.cast_nonneg _)
  have hNormIdentityIdentity := normIdentity_22 hS hValueNonneg_102
  rw [infinitePlaceIdentity_6 hS hValueNonneg_102 hWNotMem, neg_neg] at hNormIdentityIdentity
  have hHcompGIdentity := normIdentity_22 hS hcompG
  rw [infinitePlaceIdentity_6 hS hcompG hFinitePlace_9, neg_neg] at hHcompGIdentity
  have hPrimrec := normLeFinrank_3 (L' := L') hS hPrimrec_4 hIsIntegralEqBy_3
  have hNormIdentityIdentity_2 := normIdentity_22 hS hSLeSubmoduleCompletion
  have realInProof_92 := normIdentity_22 hS hValueNonneg_23
  have hon := logIdentity_43 hS hn hout.1
  have hLogBoundIdentity_3 := logBound_120 hS hnS hvalImpl
  have hNeIdentity_2 := powEqAdd_5 hS (A := (n : ℚ)) (A' := (boxSubmoduleZMod : ℚ)) (by exact_mod_cast hn.ne')
    (by exact_mod_cast hnS.ne') (Algebra.norm_ne_zero_iff.mpr hValueNonneg_102)
    (Algebra.norm_ne_zero_iff.mpr hcompG) (Algebra.norm_ne_zero_iff.mpr hAlgebraMapDistinct_3)
    (Algebra.norm_ne_zero_iff.mpr hSLeSubmoduleCompletion) (Algebra.norm_ne_zero_iff.mpr hValueNonneg_23) a' (g * a)
    (-(depthInProof_4 (𝒞 := 𝒞) g e a)).toNat (depthInProof_4 (𝒞 := 𝒞) g e a).toNat
  have hX : normAlgebraMap D subringMvPowerSeries n boxSubmoduleZMod g e a a' = (n : ℚ) ^ a' * (Algebra.norm ℚ
      (algebraMap L L' (Polynomial.aeval D.polynomialMvPolynomial (Polynomial.derivative (minpoly ℚ D.polynomialMvPolynomial)))) *
      Algebra.norm ℚ D.G) ^ (g * a) * Algebra.norm ℚ (algebraMap L L' (subringMvPowerSeries.s / D.s)) ^
      (-(depthInProof_4 (𝒞 := 𝒞) g e a)).toNat / ((boxSubmoduleZMod : ℚ) ^ a' * (Algebra.norm ℚ
      (algebraMap L L' (Polynomial.aeval subringMvPowerSeries.polynomialMvPolynomial (Polynomial.derivative (minpoly ℚ subringMvPowerSeries.polynomialMvPolynomial)))) *
      Algebra.norm ℚ subringMvPowerSeries.G) ^ (g * a) * Algebra.norm ℚ (algebraMap L L' (subringMvPowerSeries.s / D.s)) ^
      (depthInProof_4 (𝒞 := 𝒞) g e a).toNat) := by
    simp only [normAlgebraMap, PadicValNatData.normAlgebraMap_2, map_mul]
  rw [← hX] at hNeIdentity_2
  have hClosedBallMembership : normAlgebraMap D subringMvPowerSeries n boxSubmoduleZMod g e a a' ≠ 0 := by
    rw [hX]
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr hValueNonneg_102
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr hcompG
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr hAlgebraMapDistinct_3
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr hSLeSubmoduleCompletion
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr hValueNonneg_23
    have : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have : (boxSubmoduleZMod : ℚ) ≠ 0 := by exact_mod_cast hnS.ne'
    positivity
  have hu := logBound_148 hS hClosedBallMembership
  have hm : (((-(depthInProof_4 (𝒞 := 𝒞) g e a)).toNat : ℕ) : ℝ) =
      (((depthInProof_4 (𝒞 := 𝒞) g e a).toNat : ℕ) : ℝ) - (a * ((e : ℝ) - g * 𝒞.k₁) + 1) := by
    generalize hw : depthInProof_4 (𝒞 := 𝒞) g e a = w
    have hLogLeR : (w : ℝ) = a * ((e : ℝ) - g * 𝒞.k₁) + 1 := by
      rw [← hw, depthInProof_4]
      push_cast
      ring
    have h := Int.toNat_sub_toNat_neg (-w)
    rw [neg_neg] at h
    have h' : (((-w).toNat : ℕ) : ℝ) - ((w.toNat : ℕ) : ℝ) = -(w : ℝ) := by exact_mod_cast h
    linarith
  rw [hm, Nat.cast_mul, hon, hNormIdentityIdentity_2, hBallMembership_3, realInProof_92, hlam, hNormIdentityIdentity, hHcompGIdentity] at hNeIdentity_2
  refine le_trans ?_ hu
  push_cast
  exact addLeX_3 (Nat.cast_nonneg a) (Nat.cast_nonneg a') (Nat.cast_nonneg g)
    (Nat.cast_nonneg e) hB hℓ hd₀ hr1 hdr hDBound_6 hDBound_5 hrd hNeIdentity_2 hFinrankLeInfinitePlace hAevalBound (hLogHeightIdentity.symm.trans hHWEqSubmodule)
    (hhx.symm.trans hMulEqSubmodule) hFinrankIdentity_27 hLogBoundIdentity_3 hPrimrec


def arithmeticAbelianHeights_295 (N c₀ : ℕ) : ℕ := (N * N * (N + 1) + N * N + N) * N + (2 * N * N + 1) * c₀

theorem primrecInProof_58 : Primrec₂ arithmeticAbelianHeights_295 := by
  have hN : Primrec fun x : ℕ × ℕ => x.1 := Primrec.fst
  have hc : Primrec fun x : ℕ × ℕ => x.2 := Primrec.snd
  have hNN : Primrec fun x : ℕ × ℕ => x.1 * x.1 := Primrec.nat_mul.comp hN hN
  have h1 : Primrec fun x : ℕ × ℕ => x.1 * x.1 * (x.1 + 1) :=
    Primrec.nat_mul.comp hNN (Primrec.nat_add.comp hN (Primrec.const 1))
  have h2 : Primrec fun x : ℕ × ℕ => (x.1 * x.1 * (x.1 + 1) + x.1 * x.1 + x.1) * x.1 :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_add.comp h1 hNN) hN) hN
  have h3 : Primrec fun x : ℕ × ℕ => (2 * x.1 * x.1 + 1) * x.2 :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hN) hN) (Primrec.const 1)) hc
  exact Primrec.nat_add.comp h2 h3

private lemma logBound_515 {N g e d C₀ c₀ : ℕ} (hg : g ≤ N) (he : e ≤ N)
    (hd : d ≤ N) (hC₀ : C₀ ≤ N) :
    ((g * d * (d + 1) + e * d + d : ℕ) : ℝ) * |(C₀ : ℝ)| +
        ((2 * g * d + 1 : ℕ) : ℝ) * Real.log (c₀ + 1) ≤ arithmeticAbelianHeights_295 N c₀ := by
  have differentiableOnEqExp : Real.log ((c₀ : ℝ) + 1) ≤ c₀ := by
    have := Real.log_le_sub_one_of_pos (x := (c₀ : ℝ) + 1) (by positivity)
    linarith
  have hLogNonneg : 0 ≤ Real.log ((c₀ : ℝ) + 1) :=
    Real.log_nonneg (by have := c₀.cast_nonneg (α := ℝ); linarith)
  have hA : g * d * (d + 1) + e * d + d ≤ N * N * (N + 1) + N * N + N := by gcongr
  have hB : 2 * g * d + 1 ≤ 2 * N * N + 1 := by gcongr
  have hA' : ((g * d * (d + 1) + e * d + d : ℕ) : ℝ) ≤ ((N * N * (N + 1) + N * N + N : ℕ) : ℝ) := by
    exact_mod_cast hA
  have hB' : ((2 * g * d + 1 : ℕ) : ℝ) ≤ ((2 * N * N + 1 : ℕ) : ℝ) := by exact_mod_cast hB
  have hC' : (C₀ : ℝ) ≤ N := by exact_mod_cast hC₀
  rw [abs_of_nonneg (Nat.cast_nonneg C₀)]
  unfold arithmeticAbelianHeights_295
  push_cast at hA' hB' ⊢
  have h1 := mul_le_mul hA' hC' (Nat.cast_nonneg _) (by positivity)
  have h2 := mul_le_mul hB' differentiableOnEqExp hLogNonneg (by positivity)
  linarith

theorem computableCondition_62 : ComputableCondition_108 := by
  refine ⟨arithmeticAbelianHeights_295, primrecInProof_58.to_comp, ?_⟩
  intro 𝒞 N g e d K C₀ c₀ a₀ α _ hg he hd _ hC₀ a a' _ L L' _ _ _ _ _ t y D subringMvPowerSeries n boxSubmoduleZMod S hgood hD
    hDb hS hout hn hDS hprim hnS hvalImpl
  refine le_trans ?_ (logBound_369 𝒞 g e d K C₀ c₀ a₀ α a a' L L' t y D subringMvPowerSeries n boxSubmoduleZMod S hgood
    hD hDb hS hout hn hDS hprim hnS hvalImpl)
  have hle := logBound_515 (c₀ := c₀) hg he hd hC₀
  have hpos : (0 : ℝ) ≤ a + a' + 1 := by positivity
  have := mul_le_mul_of_nonneg_right hle hpos
  linarith

end Arithmetic.AbelianHeights
