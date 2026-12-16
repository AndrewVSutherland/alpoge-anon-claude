module

public import P.ArtinLFunctions.ArtinLSeriesFactorization.ComplexEmbeddingEqOne
public import P.ArtinLFunctions.ArtinLSeriesFactorization.NormBound
public import P.ArtinLFunctions.ArtinLSeriesFactorization.DifferentiableEqGamma2
public import P.ArtinLFunctions.ArtinLSeriesFactorization.ValueNeZero2
public import P.ArtinLFunctions.ArtinLSeriesFactorization.SubgroupZpowers
public import P.ArtinLFunctions.ArtinLSeriesFactorization.OrderIdentity
public import P.ArtinLFunctions.ArtinLSeriesFactorization.ValueNeZero3
public import P.ArtinLFunctions.ArtinLSeriesFactorization.DifferentiableEqGamma
public import P.ArtinLFunctions.ArtinLSeriesFactorization.CardNonneg
public import P.ArtinLFunctions.ArtinLSeriesFactorization.ProdIdentity
public import P.ArtinLFunctions.ArtinLSeriesFactorization.ArtinLSeriesEqOne
public import P.ArtinLFunctions.ArtinLSeriesFactorization.NormLeC

@[expose] public section

namespace ArtinLSeries.FiniteDimensionalSubalgebraCondition

open NumberField

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem kNonneg_2 (k : ℤ) (z : ℂ) (h : (k : ℂ) = z) (hz : 0 ≤ z.re) : 0 ≤ k := by
  have h1 : ((k : ℂ)).re = z.re := by rw [h]
  have h2 : (0 : ℝ) ≤ k := by
    rw [← Complex.intCast_re k, h1]
    exact hz
  exact_mod_cast h2

theorem cardEqSum_11 (hMI : SubgroupCardCondition_2) {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ))
    (ψ : ∀ i, H i →* ℂˣ) (n : ι → ℤ) (χ : Gal(M/ℚ) → ℂ)
    (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * artinLSeries_3 (H i) (ψ i) g) :
    (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, χ g = ((∑ i, n i * (artinLSeries_14 (ψ i) : ℤ) : ℤ) : ℂ) := by
  classical
  simp_rw [hχ]
  rw [Finset.sum_comm, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, mul_left_comm, hMI Gal(M/ℚ) (H i) (ψ i)]
  unfold artinLSeries_14
  split_ifs <;> simp

theorem sumEqAdd_20 {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ)) (ψ : ∀ i, H i →* ℂˣ)
    (n : ι → ℤ) (χ : Gal(M/ℚ) → ℂ) (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * artinLSeries_3 (H i) (ψ i) g)
    (τ : Gal(M/ℚ)) (ε : ℂ) (a : ι → ℕ)
    (ha : ∀ i, (a i : ℂ) = (artinLSeries_3 (H i) (ψ i) 1 + ε * artinLSeries_3 (H i) (ψ i) τ) / 2) :
    ((∑ i, n i * (a i : ℤ) : ℤ) : ℂ) = (χ 1 + ε * χ τ) / 2 := by
  push_cast
  rw [hχ 1, hχ τ, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ha i]
  ring

theorem valueNeZero_401 {H : Subgroup Gal(M/ℚ)} {ψ : H →* ℂˣ} {F : ℂ → ℂ}
    (hSubIdentity_3 : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ artinLSeries_14 ψ * Complex.exp (artinLSeries_6 (artinLSeries_3 H ψ) s))
    (s : ℂ) (hs : 1 < s.re) : F s ≠ 0 := by
  rw [hSubIdentity_3 s hs]
  refine mul_ne_zero (pow_ne_zero _ ?_) (Complex.exp_ne_zero _)
  intro h
  have h1 : s = 1 := by linear_combination h
  rw [h1] at hs
  simp at hs

theorem prodEqExp {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ)) (ψ : ∀ i, H i →* ℂˣ)
    (n : ι → ℤ) (χ : Gal(M/ℚ) → ℂ) (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * artinLSeries_3 (H i) (ψ i) g)
    (m : ℕ) (hm : ∑ i, n i * (artinLSeries_14 (ψ i) : ℤ) = m) (F : ι → ℂ → ℂ)
    (hSubIdentity_3 : ∀ i, ∀ s : ℂ, 1 < s.re →
      F i s = (s - 1) ^ artinLSeries_14 (ψ i) * Complex.exp (artinLSeries_6 (artinLSeries_3 (H i) (ψ i)) s))
    (s : ℂ) (hs : 1 < s.re) :
    ∏ i, F i s ^ n i = (s - 1) ^ m * Complex.exp (artinLSeries_6 χ s) := by
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have h1 : s = 1 := by linear_combination h
    rw [h1] at hs
    simp at hs
  rw [Finset.prod_congr rfl fun i _ => by rw [hSubIdentity_3 i s hs],
    expIdentity_148 (s - 1) hs1 (fun i => artinLSeries_14 (ψ i)) (fun i => artinLSeries_6 (artinLSeries_3 (H i) (ψ i)) s) n]
  have hlinImpl : artinLSeries_6 χ s = ∑ i, (n i : ℂ) * artinLSeries_6 (artinLSeries_3 (H i) (ψ i)) s := by
    rw [show χ = fun g => ∑ i ∈ Finset.univ, (n i : ℂ) * artinLSeries_3 (H i) (ψ i) g from funext hχ]
    exact GalIsDedekindDomainTheory.sumIdentity_65 Finset.univ (fun i => (n i : ℂ)) (fun i => artinLSeries_3 (H i) (ψ i)) hs
  have hm' : ∑ i, (artinLSeries_14 (ψ i) : ℤ) * n i = m := by
    rw [← hm]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hlinImpl, hm', zpow_natCast]

theorem expEqPow_2 (hH : NumberFieldDifferentiableCondition) (hR : NumberFieldIsGaloisCondition) (hZImpl : NumberFieldDifferentiableCondition_2) (nhdsInProof : ZeroFreeHalfPlane.AllRegularizedZetaZeroFreeRightOfHalf)
    (errInProof_14 : FiniteDimensionalCharZeroCondition_2) (torsionPoints_3 : SubgroupZpowersCondition_2) (hMI : SubgroupCardCondition_2)
    (hE : ∀ D : MatrixInProof_3 (ZeroFreeHalfPlane.frobeniusWeight M), ∑ σ, D.aevalIdentity_4 0 σ = 0 →
      (∀ γ : ℝ, 0 ≤ (∑ σ, D.aevalIdentity_4 γ σ).re) → ∀ γ : ℝ, StarRingEndCondition (D.aevalIdentity_4 γ))
    {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ)) (ψ : ∀ i, H i →* ℂˣ) (n : ι → ℤ)
    (χ : Gal(M/ℚ) → ℂ) (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * artinLSeries_3 (H i) (ψ i) g)
    (hpos : ArtinLSeriesCondition_12 χ) (m : ℕ) (hm : (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, χ g = m) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      ∀ s : ℂ, 1 < s.re → Complex.exp (artinLSeries_6 χ s) = f s / (s - 1) ^ m := by
  classical
  obtain ⟨φ, τ, hτ, hdiagInProof⟩ := complexEmbeddingEqOne (M := M)
  choose F hF hSubIdentity_3 _ using fun i => normBoundInProof_25 hH hR (H i) (ψ i)
  choose a b ha hb Ξ powerSeriesCoeff_13 hGammaIdentity using fun i =>
    differentiableEqGamma hH hR (H i) (ψ i) (F i) (hF i) (hSubIdentity_3 i) φ τ hτ
  have hAnalyticOrderAtEqAnalyticOrderAtEq : ∀ i, ∀ s : ℂ, s.re ≠ 1 / 2 → Ξ i s ≠ 0 := fun i =>
    valueNeZero_191 hH hR hZImpl nhdsInProof errInProof_14 (H i) (ψ i) (F i) (hF i) (hSubIdentity_3 i) φ τ hτ (a i) (b i) (ha i)
      (hb i) (Ξ i) (powerSeriesCoeff_13 i) (hGammaIdentity i)
  obtain ⟨D⟩ := matrixPrimeDiscr (M := M) hH hR hZImpl nhdsInProof errInProof_14 torsionPoints_3 hMI
  obtain ⟨hcoordEach, hF1Impl, finSumFinEquivInProof_4, -⟩ := normBoundInProof_25 hH hR (⊤ : Subgroup Gal(M/ℚ)) 1
  have hθ : ∀ γ : ℝ, ∑ σ, D.aevalIdentity_4 γ σ = (analyticOrderNatAt hcoordEach (1 / 2 + γ * Complex.I) : ℂ) := by
    intro γ
    rw [orderIdentity_6 hR hMI D ⊤ 1 hcoordEach hF1Impl finSumFinEquivInProof_4 γ]
    simp [subgroupEqOne]
  have h0 : ∑ σ, D.aevalIdentity_4 0 σ = 0 := by
    rw [hθ 0]
    have hNeInProof : hcoordEach (1 / 2 + ((0 : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      simpa using valueNeZero_270 hcoordEach hF1Impl finSumFinEquivInProof_4
    have h00Impl : analyticOrderNatAt hcoordEach (1 / 2 + ((0 : ℝ) : ℂ) * Complex.I) = 0 := by
      by_contra h
      exact hNeInProof (apply_eq_zero_of_analyticOrderNatAt_ne_zero h)
    rw [h00Impl]
    simp
  have hnn : ∀ γ : ℝ, 0 ≤ (∑ σ, D.aevalIdentity_4 γ σ).re := fun γ => by
    rw [hθ γ]
    simp
  have hdInProof := hE D h0 hnn
  have hFibIdentity_2 : ∀ i, ∀ s : ℂ, 1 < s.re → F i s ≠ 0 := fun i => valueNeZero_401 (hSubIdentity_3 i)
  have spanUniv_33 := cardEqSum_11 hMI H ψ n χ hχ
  rw [hm] at spanUniv_33
  have realInProof_34 : ∑ i, n i * (artinLSeries_14 (ψ i) : ℤ) = m := by exact_mod_cast spanUniv_33.symm
  have hA := sumEqAdd_20 H ψ n χ hχ τ 1 a (fun i => by rw [ha i, one_mul])
  have hB := sumEqAdd_20 H ψ n χ hχ τ (-1) b (fun i => by rw [hb i]; ring)
  obtain ⟨hg1, hg2⟩ := cardNonneg_8 χ hpos τ hdiagInProof
  have hNatDegreeLeN_3 : 0 ≤ ∑ i, n i * (b i : ℤ) :=
    kNonneg_2 _ _ (by rw [hB]; ring) hg1
  have isCoprimeAlgebraMap_2 : 0 ≤ ∑ i, n i * (a i : ℤ) - m :=
    kNonneg_2 _ _ (by rw [Int.cast_sub, hA, Int.cast_natCast, ← hm]; ring) hg2
  have hordImpl : ∀ z : ℂ, 0 ≤ ∑ i, n i * (analyticOrderNatAt (F i) z : ℤ) := by
    intro z
    by_cases hz : z.re = 1 / 2
    · obtain ⟨γ, rfl⟩ : ∃ γ : ℝ, z = 1 / 2 + γ * Complex.I :=
        ⟨z.im, Complex.ext (by simp [hz]) (by simp)⟩
      have hsum : ((∑ i, n i * (analyticOrderNatAt (F i) (1 / 2 + γ * Complex.I) : ℤ) : ℤ) : ℂ) =
          ∑ g, D.aevalIdentity_4 γ g * χ g := by
        push_cast
        simp_rw [hχ, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [orderIdentity_6 hR hMI D (H i) (ψ i) (F i) (hF i) (hSubIdentity_3 i) γ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ => by ring
      exact kNonneg_2 _ _ hsum (hpos _ (hdInProof γ))
    · have key := fun i => analyticOrderNatAtEqAdd (F i) (Ξ i) (artinLSeries_14 (ψ i)) (a i) (b i) (hF i) (powerSeriesCoeff_13 i)
        (hFibIdentity_2 i) (hGammaIdentity i) z (hAnalyticOrderAtEqAnalyticOrderAtEq i z hz)
      have hCA : z = 0 → ∃ k : ℕ, z = -(2 * k : ℂ) := fun h => ⟨0, by simp [h]⟩
      have hk : ∀ i, (analyticOrderNatAt (F i) z : ℤ) =
          (if ∃ k : ℕ, z = -(2 * k : ℂ) then (1 : ℤ) else 0) * (a i : ℤ) +
            (if ∃ k : ℕ, z = -(2 * k + 1 : ℂ) then (1 : ℤ) else 0) * (b i : ℤ) -
            (if z = 0 then (1 : ℤ) else 0) * (artinLSeries_14 (ψ i) : ℤ) := by
        intro i
        rw [key i]
        split_ifs <;> ring
      simp_rw [hk]
      have hsum : ∀ countablePolynomial countableAlgebraicNumbers matrixInProof_11 : ℤ, ∑ i, n i * (countablePolynomial * (a i : ℤ) + countableAlgebraicNumbers * (b i : ℤ) - matrixInProof_11 * (artinLSeries_14 (ψ i) : ℤ)) =
          countablePolynomial * ∑ i, n i * (a i : ℤ) + countableAlgebraicNumbers * ∑ i, n i * (b i : ℤ) -
            matrixInProof_11 * ∑ i, n i * (artinLSeries_14 (ψ i) : ℤ) := by
        intro countablePolynomial countableAlgebraicNumbers matrixInProof_11
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, realInProof_34]
      have hm0 : (0 : ℤ) ≤ m := by positivity
      have hEvalRingHomDistinct : (0 : ℤ) ≤ if ∃ k : ℕ, z = -(2 * k : ℂ) then (1 : ℤ) else 0 := by
        split_ifs <;> norm_num
      have hRpowAdd_2 : (0 : ℤ) ≤ if ∃ k : ℕ, z = -(2 * k + 1 : ℂ) then (1 : ℤ) else 0 := by
        split_ifs <;> norm_num
      have hMulIdentity_336 : (if z = 0 then (1 : ℤ) else 0) ≤ if ∃ k : ℕ, z = -(2 * k : ℂ) then (1 : ℤ) else 0 := by
        by_cases hz0Impl : z = 0
        · rw [if_pos hz0Impl, if_pos (hCA hz0Impl)]
        · rw [if_neg hz0Impl]
          split_ifs <;> norm_num
      nlinarith [mul_nonneg hEvalRingHomDistinct isCoprimeAlgebraMap_2, mul_nonneg hRpowAdd_2 hNatDegreeLeN_3, mul_nonneg (sub_nonneg.mpr hMulIdentity_336) hm0]
  obtain ⟨f, hf, hfe⟩ := prodIdentity_84 F n hF hFibIdentity_2 hordImpl
  refine ⟨f, hf, ?_, ?_⟩
  · intro s hs hfsImpl
    by_contra hLogBound_36
    have hFs : ∀ i, F i s ≠ 0 := by
      intro i h0Impl
      apply hAnalyticOrderAtEqAnalyticOrderAtEq i s hLogBound_36
      rw [hGammaIdentity i s hs, h0Impl, mul_zero]
    rw [hfe s hFs] at hfsImpl
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hFs i)) hfsImpl
  · intro s hs
    have hs1 : (s - 1) ^ m ≠ 0 := by
      refine pow_ne_zero _ fun h => ?_
      have h1 : s = 1 := by linear_combination h
      rw [h1] at hs
      simp at hs
    rw [hfe s fun i => hFibIdentity_2 i s hs, prodEqExp H ψ n χ hχ m realInProof_34 F hSubIdentity_3 s hs]
    field_simp

theorem existsDifferentiableExp (hH : NumberFieldDifferentiableCondition) (hR : NumberFieldIsGaloisCondition) (hZImpl : NumberFieldDifferentiableCondition_2) (nhdsInProof : ZeroFreeHalfPlane.AllRegularizedZetaZeroFreeRightOfHalf)
    (errInProof_14 : FiniteDimensionalCharZeroCondition_2) (hMI : SubgroupCardCondition_2) {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ))
    (ψ : ∀ i, H i →* ℂˣ) (n : ι → ℤ) (χ : Gal(M/ℚ) → ℂ)
    (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * artinLSeries_3 (H i) (ψ i) g) (m : ℕ)
    (hm : (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, χ g = m)
    (hN : ∀ τ : Gal(M/ℚ), τ * τ = 1 → ∃ AevalMatrixCondition_2 matrixInProof_2 : ℕ, (χ 1 + χ τ) / 2 = AevalMatrixCondition_2 ∧
      (χ 1 - χ τ) / 2 = matrixInProof_2 ∧ m ≤ AevalMatrixCondition_2) :
    ∃ f g : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ g ∧ (∃ s, g s ≠ 0) ∧
      (∀ s : ℂ, g s = 0 → s.re = 1 / 2) ∧ (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      (∀ s : ℂ, 1 < s.re → Complex.exp (artinLSeries_6 χ s) = f s / (g s * (s - 1) ^ m)) ∧
      ((∀ i, 0 ≤ n i) → ∀ s, g s = 1) := by
  classical
  obtain ⟨φ, τ, hτ, hdiagInProof⟩ := complexEmbeddingEqOne (M := M)
  obtain ⟨AevalMatrixCondition_2, matrixInProof_2, hNLeP, hMatrixBound_9, hmN⟩ := hN τ hdiagInProof
  choose F hF hSubIdentity_3 _ using fun i => normBoundInProof_25 hH hR (H i) (ψ i)
  choose a b ha hb Ξ powerSeriesCoeff_13 hGammaIdentity using fun i =>
    differentiableEqGamma hH hR (H i) (ψ i) (F i) (hF i) (hSubIdentity_3 i) φ τ hτ
  have hAnalyticOrderAtEqAnalyticOrderAtEq : ∀ i, ∀ s : ℂ, s.re ≠ 1 / 2 → Ξ i s ≠ 0 := fun i =>
    valueNeZero_191 hH hR hZImpl nhdsInProof errInProof_14 (H i) (ψ i) (F i) (hF i) (hSubIdentity_3 i) φ τ hτ (a i) (b i) (ha i)
      (hb i) (Ξ i) (powerSeriesCoeff_13 i) (hGammaIdentity i)
  have spanUniv_33 := cardEqSum_11 hMI H ψ n χ hχ
  rw [hm] at spanUniv_33
  have realInProof_34 : ∑ i, n i * (artinLSeries_14 (ψ i) : ℤ) = m := by exact_mod_cast spanUniv_33.symm
  have hA := sumEqAdd_20 H ψ n χ hχ τ 1 a (fun i => by rw [ha i, one_mul])
  have hB := sumEqAdd_20 H ψ n χ hχ τ (-1) b (fun i => by rw [hb i]; ring)
  have hAZ : ∑ i, n i * (a i : ℤ) = AevalMatrixCondition_2 := by
    have h1 : ((∑ i, n i * (a i : ℤ) : ℤ) : ℂ) = ((AevalMatrixCondition_2 : ℤ) : ℂ) := by
      rw [hA, Int.cast_natCast, ← hNLeP]
      ring
    exact_mod_cast h1
  have hBZ : ∑ i, n i * (b i : ℤ) = matrixInProof_2 := by
    have h1 : ((∑ i, n i * (b i : ℤ) : ℤ) : ℂ) = ((matrixInProof_2 : ℤ) : ℂ) := by
      rw [hB, Int.cast_natCast, ← hMatrixBound_9]
      ring
    exact_mod_cast h1
  obtain ⟨W, hW, hWe⟩ := differentiableEqGamma_2 m AevalMatrixCondition_2 matrixInProof_2 hmN
  have hdiff : ∀ k : ι → ℕ, Differentiable ℂ fun s => ∏ i, Ξ i s ^ k i := fun k =>
    by
      convert Differentiable.finset_prod (u := Finset.univ) (fun i _ => (powerSeriesCoeff_13 i).pow (k i)) using 1
      ext s
      simp [Finset.prod_apply]
  refine ⟨fun s => (∏ i, Ξ i s ^ (n i).toNat) * W s, fun s => ∏ i, Ξ i s ^ (-n i).toNat,
    (hdiff _).mul hW, hdiff _, ⟨2, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      pow_ne_zero _ (hAnalyticOrderAtEqAnalyticOrderAtEq i 2 (by norm_num))
  · intro s hs
    by_contra hLogBound_36
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hAnalyticOrderAtEqAnalyticOrderAtEq i s hLogBound_36)) hs
  · intro s hs hfsImpl
    by_contra hLogBound_36
    rcases mul_eq_zero.mp hfsImpl with h | h
    · exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hAnalyticOrderAtEqAnalyticOrderAtEq i s hLogBound_36)) h
    · exact (hWe s hs).2 h
  · intro s hs
    have hs0 : (0 : ℝ) < s.re := by linarith
    have hLogBound_36 : s.re ≠ 1 / 2 := by intro h; linarith
    have hPeriodPairIdentity_6 : ∀ i, Ξ i s ≠ 0 := fun i => hAnalyticOrderAtEqAnalyticOrderAtEq i s hLogBound_36
    have hs1 : s - 1 ≠ 0 := by
      intro h
      have h1 : s = 1 := by linear_combination h
      rw [h1] at hs
      simp at hs
    have heightLeFinrank : s ≠ 0 := fun h => by
      rw [h, Complex.zero_re] at hs
      linarith
    have hG1Impl : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs0
    have hG2Impl : Complex.Gammaℝ (s + 1) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have hPQ := toNatEqProd (fun i => Ξ i s) hPeriodPairIdentity_6 n
    have hfac : ∏ i, Ξ i s ^ n i = s ^ (m : ℤ) * Complex.Gammaℝ s ^ (AevalMatrixCondition_2 : ℤ) * Complex.Gammaℝ (s + 1) ^ (matrixInProof_2 : ℤ) *
        ((s - 1) ^ m * Complex.exp (artinLSeries_6 χ s)) := by
      rw [Finset.prod_congr rfl fun i _ => by rw [hGammaIdentity i s hs0],
        prodEqSum_18 s (Complex.Gammaℝ s) (Complex.Gammaℝ (s + 1)) heightLeFinrank hG1Impl hG2Impl (fun i => artinLSeries_14 (ψ i)) a b
          (fun i => F i s) n, prodEqExp H ψ n χ hχ m realInProof_34 F hSubIdentity_3 s hs]
      have e1 : ∑ i, (artinLSeries_14 (ψ i) : ℤ) * n i = m := by
        rw [← realInProof_34]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have e2 : ∑ i, (a i : ℤ) * n i = AevalMatrixCondition_2 := by
        rw [← hAZ]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have e3Impl : ∑ i, (b i : ℤ) * n i = matrixInProof_2 := by
        rw [← hBZ]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [e1, e2, e3Impl]
    have hWs := (hWe s hs0).1
    have hQ : ∏ i, Ξ i s ^ (-n i).toNat ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hPeriodPairIdentity_6 i)
    simp only [zpow_natCast] at hfac
    dsimp only
    have hu : (s - 1) ^ m ≠ 0 := pow_ne_zero _ hs1
    have hC : s ^ m * Complex.Gammaℝ s ^ AevalMatrixCondition_2 * Complex.Gammaℝ (s + 1) ^ matrixInProof_2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ heightLeFinrank) (pow_ne_zero _ hG1Impl)) (pow_ne_zero _ hG2Impl)
    rw [show (∏ i, Ξ i s ^ (n i).toNat) * W s / ((∏ i, Ξ i s ^ (-n i).toNat) * (s - 1) ^ m) =
        ((∏ i, Ξ i s ^ (n i).toNat) / ∏ i, Ξ i s ^ (-n i).toNat) * W s / (s - 1) ^ m by
      field_simp, hPQ, hfac, hWs]
    field_simp
  · intro hn s
    refine Finset.prod_eq_one fun i _ => ?_
    rw [show (-n i).toNat = 0 by have := hn i; omega, pow_zero]

end ArtinLSeries.FiniteDimensionalSubalgebraCondition
