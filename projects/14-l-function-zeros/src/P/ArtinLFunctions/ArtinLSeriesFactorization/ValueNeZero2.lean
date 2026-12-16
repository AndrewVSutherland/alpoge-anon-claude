module

public import P.ArtinLFunctions.ArtinLSeriesFactorization.ArtinLSeriesCondition
public import P.ArtinLFunctions.ArtinLSeriesFactorization.DifferentiableEqGamma2
public import P.ArtinLFunctions.ArtinLSeriesFactorization.NormBound
public import P.ArtinLFunctions.ArtinLSeriesFactorization.ValueNeZero
public import P.ArtinLFunctions.ArtinLSeriesFactorization.ExpEqNrComplexPlaces
public import P.ArtinLFunctions.ArtinLSeriesFactorization.NormLeC

@[expose] public section

namespace ArtinLSeries.FiniteDimensionalSubalgebraCondition

open NumberField Complex

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem valueNeZero_191 (hH : NumberFieldDifferentiableCondition) (hR : NumberFieldIsGaloisCondition) (hZImpl : NumberFieldDifferentiableCondition_2)
    (nhdsInProof : ZeroFreeHalfPlane.AllRegularizedZetaZeroFreeRightOfHalf) (errInProof_14 : FiniteDimensionalCharZeroCondition_2) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hSubIdentity_3 : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ artinLSeries_14 ψ * Complex.exp (artinLSeries_6 (artinLSeries_3 H ψ) s))
    (φ : M →+* ℂ) (τ : Gal(M/ℚ)) (hτ : ComplexEmbedding.IsConj φ τ) (a b : ℕ)
    (ha : (a : ℂ) = (artinLSeries_3 H ψ 1 + artinLSeries_3 H ψ τ) / 2)
    (hb : (b : ℂ) = (artinLSeries_3 H ψ 1 - artinLSeries_3 H ψ τ) / 2) (Ξ : ℂ → ℂ) (powerSeriesCoeff_13 : Differentiable ℂ Ξ)
    (hGammaIdentity : ∀ s : ℂ, 0 < s.re → Ξ s = s ^ artinLSeries_14 ψ * Gammaℝ s ^ a * Gammaℝ (s + 1) ^ b * F s) :
    ∀ s : ℂ, s.re ≠ 1 / 2 → Ξ s ≠ 0 := by
  intro s hs
  classical
  have hfin : ψ ^ Nat.card H = 1 := by
    refine MonoidHom.ext fun h => ?_
    rw [MonoidHom.pow_apply, ← map_pow, pow_card_eq_one', map_one, MonoidHom.one_apply]
  have hn : 0 < orderOf ψ :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Nat.card_pos, hfin⟩)
  have hcont := fun j : ℕ => normBoundInProof_25 hH hR H (ψ ^ j)
  choose subfieldInProof_13 subfieldInProof_128 subfieldHcont _ using hcont
  have hxi := fun j : ℕ => differentiableEqGamma hH hR H (ψ ^ j) (subfieldInProof_13 j) (subfieldInProof_128 j) (subfieldHcont j) φ τ hτ
  choose evalFderiv bjImpl haj hbj evalFderiv_3 evalFderiv_4 evalFderiv_2 using hxi
  obtain ⟨M', fractionRingMvPolynomial_13, iN, hexpImpl, hA', hB'⟩ :=
    NrRealPlacesDedekindZetaTheory.expEqNrComplexPlaces hR (ψ.ker.map H.subtype) φ τ hτ
  obtain ⟨finiteIndexInProof, hAevalIffEval, hIsSymmEqMatrix, heImpl⟩ := hZImpl M'
  have hnz := NrRealPlacesDedekindZetaTheory.valueNeZero_294 M' (nhdsInProof M') finiteIndexInProof hAevalIffEval hIsSymmEqMatrix heImpl
  have hP1 : ∀ g, ∑ j ∈ Finset.range (orderOf ψ), artinLSeries_3 H (ψ ^ j) g =
      artinLSeries_3 (ψ.ker.map H.subtype) (1 : (ψ.ker.map H.subtype) →* ℂˣ) g :=
    fun g => errInProof_14 _ H ψ g
  have hInfinitePlaceEqFinrank : ∑ j ∈ Finset.range (orderOf ψ), artinLSeries_14 (ψ ^ j) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [artinLSeries_14]
    · intro j hj hj0
      simp only [artinLSeries_14, if_neg (pow_ne_one_of_lt_orderOf hj0 (Finset.mem_range.mp hj))]
    · intro h; exact absurd (Finset.mem_range.mpr hn) h
  have hRangeEqInfinitePlace_2 : ∑ j ∈ Finset.range (orderOf ψ), evalFderiv j = InfinitePlace.nrRealPlaces M' + InfinitePlace.nrComplexPlaces M' := by
    have h : ((∑ j ∈ Finset.range (orderOf ψ), evalFderiv j : ℕ) : ℂ) =
        ((InfinitePlace.nrRealPlaces M' + InfinitePlace.nrComplexPlaces M' : ℕ) : ℂ) := by
      rw [hA', Nat.cast_sum]
      simp only [haj, ← Finset.sum_div, Finset.sum_add_distrib, hP1]
    exact_mod_cast h
  have hRangeEqInfinitePlace : ∑ j ∈ Finset.range (orderOf ψ), bjImpl j = InfinitePlace.nrComplexPlaces M' := by
    have h : ((∑ j ∈ Finset.range (orderOf ψ), bjImpl j : ℕ) : ℂ) = ((InfinitePlace.nrComplexPlaces M' : ℕ) : ℂ) := by
      rw [hB', Nat.cast_sum]
      simp only [hbj, ← Finset.sum_div, Finset.sum_sub_distrib, hP1]
    exact_mod_cast h
  have hprodImpl : ∀ z : ℂ, 1 < z.re → ∏ j ∈ Finset.range (orderOf ψ), evalFderiv_3 j z =
      z * (z - 1) * Gammaℝ z ^ InfinitePlace.nrRealPlaces M' * Gammaℂ z ^ InfinitePlace.nrComplexPlaces M' *
        dedekindZeta M' z := by
    intro z hz
    have hz0Impl : 0 < z.re := by linarith
    rw [Finset.prod_congr rfl (fun j _ => evalFderiv_2 j z hz0Impl)]
    simp only [subfieldHcont _ z hz, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [← Complex.exp_sum]
    have differentiableOnEqExp : ∑ j ∈ Finset.range (orderOf ψ), artinLSeries_6 (artinLSeries_3 H (ψ ^ j)) z =
        artinLSeries_6 (artinLSeries_3 (ψ.ker.map H.subtype) (1 : (ψ.ker.map H.subtype) →* ℂˣ)) z := by
      have := GalIsDedekindDomainTheory.sumIdentity_65 (Finset.range (orderOf ψ)) (fun _ => (1 : ℂ))
        (fun j => artinLSeries_3 H (ψ ^ j)) hz
      simp only [one_mul] at this
      rw [← this]
      congr 1
      funext g
      exact hP1 g
    rw [hInfinitePlaceEqFinrank, hRangeEqInfinitePlace_2, hRangeEqInfinitePlace, differentiableOnEqExp, hexpImpl z hz, ← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_pow,
      pow_add]
    ring
  have hd0Impl : ((|(discr M' : ℝ)| : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (Int.cast_ne_zero.mpr (discr_ne_zero M')))
  have hNatDegreeLeN : Differentiable ℂ (fun z => ∏ j ∈ Finset.range (orderOf ψ), evalFderiv_3 j z) :=
    by
      have h := Differentiable.finset_prod (u := Finset.range (orderOf ψ)) (fun j _ => evalFderiv_4 j)
      convert h using 1
      funext z
      exact (Finset.prod_apply z _ _).symm
  have differentiableAtInProof_33 : Differentiable ℂ (fun z => (∏ j ∈ Finset.range (orderOf ψ), evalFderiv_3 j z) *
      Complex.exp (Complex.log ((|(discr M' : ℝ)| : ℝ) : ℂ) * (z / 2))) :=
    hNatDegreeLeN.mul ((differentiable_const _).mul (differentiable_id.div_const 2)).cexp
  have hopen : IsOpen {z : ℂ | (1 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} := by
    show (1 : ℝ) < (2 : ℂ).re
    norm_num
  have hGeq : (fun z => (∏ j ∈ Finset.range (orderOf ψ), evalFderiv_3 j z) *
      Complex.exp (Complex.log ((|(discr M' : ℝ)| : ℝ) : ℂ) * (z / 2))) = finiteIndexInProof := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => differentiableAtInProof_33.analyticAt z)
      (fun z _ => hAevalIffEval.analyticAt z) (Filter.eventually_of_mem (hopen.mem_nhds h2) ?_)
    intro z hz
    have hz' : 1 < z.re := hz
    beta_reduce
    rw [heImpl z hz', hprodImpl z hz', Complex.cpow_def_of_ne_zero hd0Impl]
    ring
  have hPs : ∏ j ∈ Finset.range (orderOf ψ), evalFderiv_3 j s ≠ 0 := by
    intro h0
    apply hnz s hs
    rw [← congrFun hGeq s]
    simp only [h0, zero_mul]
  obtain ⟨j0Impl, hj0⟩ : ∃ j0Impl, j0Impl = 1 % orderOf ψ := ⟨_, rfl⟩
  have hRangeEqBy_12 : j0Impl ∈ Finset.range (orderOf ψ) := by
    rw [hj0]; exact Finset.mem_range.mpr (Nat.mod_lt _ hn)
  have hMulEqPos : ψ ^ j0Impl = ψ := by rw [hj0, pow_mod_orderOf, pow_one]
  have hAnalyticOrderAtEqAnalyticOrderAtEq : evalFderiv_3 j0Impl s ≠ 0 := Finset.prod_ne_zero_iff.mp hPs j0Impl hRangeEqBy_12
  have hAEqAeval : evalFderiv j0Impl = a := by
    have h := haj j0Impl
    rw [hMulEqPos, ← ha] at h
    exact_mod_cast h
  have hbeqImpl : bjImpl j0Impl = b := by
    have h := hbj j0Impl
    rw [hMulEqPos, ← hb] at h
    exact_mod_cast h
  have hEqImpl : Ξ = evalFderiv_3 j0Impl := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => powerSeriesCoeff_13.analyticAt z)
      (fun z _ => (evalFderiv_4 j0Impl).analyticAt z) (Filter.eventually_of_mem (hopen.mem_nhds h2) ?_)
    intro z hz
    have hz' : 1 < z.re := hz
    rw [hGammaIdentity z (by linarith), evalFderiv_2 j0Impl z (by linarith), hSubIdentity_3 z hz', subfieldHcont j0Impl z hz', hMulEqPos, hAEqAeval, hbeqImpl]
  rw [hEqImpl]
  exact hAnalyticOrderAtEqAnalyticOrderAtEq

end ArtinLSeries.FiniteDimensionalSubalgebraCondition
