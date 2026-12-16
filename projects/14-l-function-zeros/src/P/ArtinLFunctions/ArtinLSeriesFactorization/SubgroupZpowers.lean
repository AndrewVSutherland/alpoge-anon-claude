module

public import P.ArtinLFunctions.ArtinLSeriesFactorization.NormBound
public import P.ArtinLFunctions.ArtinLSeriesFactorization.DifferentiableEqGamma2
public import P.ArtinLFunctions.ArtinLSeriesFactorization.ValueNeZero2
public import P.ArtinLFunctions.ArtinLSeriesFactorization.MulIdentity
public import P.ArtinLFunctions.ArtinLSeriesFactorization.SummablePrimeDiscr
public import P.ArtinLFunctions.ArtinLSeriesFactorization.NormLeC

@[expose] public section

namespace ArtinLSeries.FiniteDimensionalSubalgebraCondition.ExistsIsConjOfIsRamifiedIsComplexTheory

open NumberField Complex

theorem normEqOne_53 {H : Type*} [Group H] [Finite H] (ψ : H →* ℂˣ) (h : H) :
    ‖(ψ h : ℂ)‖ = 1 := by
  have h1 : (ψ h : ℂ) ^ orderOf h = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  have h2 : ‖(ψ h : ℂ)‖ ^ orderOf h = 1 := by rw [← norm_pow, h1, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (orderOf_pos h).ne').1 h2

theorem dualNumberPerm (H : Type*) [Group H] [Finite H] : Finite (H →* ℂˣ) := by
  have : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩
  let S := rootsOfUnity (Nat.card H) ℂ
  have : Finite (H →* S) := .of_injective _ DFunLike.coe_injective
  refine .of_surjective S.subtype.comp fun f => ?_
  have hS (a : H) : f a ∈ S := by
    rw [_root_.mem_rootsOfUnity, ← map_pow, pow_card_eq_one', map_one]
  exact ⟨.codRestrict f S hS, MonoidHom.ext fun _ => by simp⟩

@[instance_reducible]
noncomputable def subgroupInProof_93 (G : Type*) [Group G] [Finite G] : Fintype (Subgroup G) :=
  haveI : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  Fintype.ofFinite _

@[instance_reducible]
noncomputable def haveIOfFinite_4 (H : Type*) [Group H] [Finite H] : Fintype (H →* ℂˣ) :=
  haveI := dualNumberPerm H
  Fintype.ofFinite _

attribute [local instance] subgroupInProof_93 haveIOfFinite_4

section UniqueAlgEquivCarrier

variable {G : Type*} [Group G] [Fintype G]

open scoped Classical in
noncomputable def subgroupZpowers_2 (σ : G) (k : Σ H : Subgroup G, (H →* ℂˣ)) : ℂ :=
  if h : σ ∈ k.1 ∧ k.1 = Subgroup.zpowers σ then
    starRingEnd ℂ (k.2 ⟨σ, h.1⟩ : ℂ) / (Fintype.card G : ℂ) else 0

theorem subgroupZpowersEqStarRingEnd (σ : G) (k : Σ H : Subgroup G, (H →* ℂˣ)) :
    subgroupZpowers_2 σ⁻¹ k = starRingEnd ℂ (subgroupZpowers_2 σ k) := by
  obtain ⟨H, ψ⟩ := k
  by_cases h : σ ∈ H ∧ H = Subgroup.zpowers σ
  · have h' : σ⁻¹ ∈ H ∧ H = Subgroup.zpowers σ⁻¹ :=
      ⟨H.inv_mem h.1, h.2.trans Subgroup.zpowers_inv.symm⟩
    have he : (⟨σ⁻¹, h'.1⟩ : H) = (⟨σ, h.1⟩ : H)⁻¹ := rfl
    dsimp only [subgroupZpowers_2]
    rw [dite_eq_left h, dite_eq_left h', he, map_inv, Units.val_inv_eq_inv_val,
      inv_eq_conj (normEqOne_53 ψ _), map_div₀, map_natCast]
  · have h' : ¬ (σ⁻¹ ∈ H ∧ H = Subgroup.zpowers σ⁻¹) := fun h' =>
      h ⟨by simpa using H.inv_mem h'.1, h'.2.trans Subgroup.zpowers_inv⟩
    dsimp only [subgroupZpowers_2]
    rw [dite_eq_right h, dite_eq_right h', map_zero]

theorem subgroupZpowersEqSubgroup (σ : G) (g : (Σ H : Subgroup G, (H →* ℂˣ)) → ℂ) :
    ∑ k, subgroupZpowers_2 σ k * g k = ∑ ψ : Subgroup.zpowers σ →* ℂˣ,
      starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) / (Fintype.card G : ℂ) * g ⟨_, ψ⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single (Subgroup.zpowers σ)]
  · refine Finset.sum_congr rfl fun ψ _ => ?_
    dsimp only [subgroupZpowers_2]
    rw [dite_eq_left ⟨Subgroup.mem_zpowers σ, rfl⟩]
  · intro H _ hH
    refine Finset.sum_eq_zero fun ψ _ => ?_
    dsimp only [subgroupZpowers_2]
    rw [dite_eq_right fun h => hH h.2, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem subgroupEqOne_3 (σ : G) :
    ∑ ψ : Subgroup.zpowers σ →* ℂˣ,
      starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) * (artinLSeries_14 ψ : ℂ) = 1 := by
  rw [Finset.sum_eq_single 1]
  · simp [artinLSeries_14]
  · intro ψ _ h
    simp [artinLSeries_14, h]
  · intro h
    exact absurd (Finset.mem_univ _) h

end UniqueAlgEquivCarrier

theorem subgroupEqCard_2 {G : Type} [Group G] [Fintype G] (torsionPoints_3 : SubgroupZpowersCondition_2) (hMI : SubgroupCardCondition_2)
    (σ : G) (D : G → ℂ) (hD : ∀ x, D (x * σ * x⁻¹) = D σ) :
    ∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
      ∑ g, artinLSeries_3 (Subgroup.zpowers σ) ψ g * D g = (Fintype.card G : ℂ) * D σ := by
  have hN : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h1 : ∀ g, (∑ ψ : Subgroup.zpowers σ →* ℂˣ,
      starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) * artinLSeries_3 (Subgroup.zpowers σ) ψ g) * D g =
      (∑ ψ : Subgroup.zpowers σ →* ℂˣ,
      starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) * artinLSeries_3 (Subgroup.zpowers σ) ψ g) * D σ := by
    intro g
    have hW := torsionPoints_3 G σ g
    rw [finsum_eq_sum_of_fintype] at hW
    rw [hW]
    split_ifs with h
    · obtain ⟨x, hx⟩ := isConj_iff.1 h
      rw [← hx, hD]
    · rw [zero_mul, zero_mul]
  have hsplit : ∀ ψ : Subgroup.zpowers σ →* ℂˣ, ∑ g, artinLSeries_3 (Subgroup.zpowers σ) ψ g =
      (Nat.card G : ℂ) * ((Nat.card G : ℂ)⁻¹ * ∑ g, artinLSeries_3 (Subgroup.zpowers σ) ψ g) := fun ψ => by
    rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  have hsum : ∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
      ∑ g, artinLSeries_3 (Subgroup.zpowers σ) ψ g = (Fintype.card G : ℂ) := by
    rw [Finset.sum_eq_single 1]
    · rw [hsplit 1, hMI G, ite_eq_left rfl]
      simp [Nat.card_eq_fintype_card]
    · intro ψ _ h
      rw [hsplit ψ, hMI G, ite_eq_right h, mul_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  calc ∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
        ∑ g, artinLSeries_3 (Subgroup.zpowers σ) ψ g * D g
      = ∑ g, (∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
          artinLSeries_3 (Subgroup.zpowers σ) ψ g) * D g := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [mul_assoc]
    _ = ∑ g, (∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
          artinLSeries_3 (Subgroup.zpowers σ) ψ g) * D σ := Finset.sum_congr rfl fun g _ => h1 g
    _ = (∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
          ∑ g, artinLSeries_3 (Subgroup.zpowers σ) ψ g) * D σ := by
        rw [← Finset.sum_mul, Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ = (Fintype.card G : ℂ) * D σ := by rw [hsum]

theorem unfoldEqInProof_31 {H : Type*} [Group H] (ψ : H →* ℂˣ) : artinLSeries_14 ψ = 0 ∨ artinLSeries_14 ψ = 1 := by
  unfold artinLSeries_14
  split_ifs <;> simp

theorem logDerivIdentity {F E L : ℂ → ℂ} {L' s : ℂ} {t : ℕ} (ht : t = 0 ∨ t = 1) (hs : 1 < s.re)
    (hL : HasDerivAt L L' s) (hE : DifferentiableAt ℂ E s) (hE0 : E s ≠ 0)
    (hF : ∀ z : ℂ, 1 < z.re → F z = (z - 1) ^ t * Complex.exp (L z)) :
    deriv (fun z => F z * E z) s / (F s * E s) = (t : ℂ) / (s - 1) + L' + deriv E s / E s := by
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hX : Complex.exp (L s) ≠ 0 := Complex.exp_ne_zero _
  have hU : (fun z => F z * E z) =ᶠ[nhds s]
      fun z => (z - 1) ^ t * Complex.exp (L z) * E z := by
    have : ∀ᶠ z in nhds s, 1 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
    filter_upwards [this] with z hz
    rw [hF z hz]
  have hd := ((((hasDerivAt_id s).sub_const 1).pow t).mul hL.cexp).mul hE.hasDerivAt
  rw [(hd.congr_of_eventuallyEq hU).deriv, hF s hs]
  simp only [Pi.pow_apply, Pi.mul_apply, id]
  rcases ht with rfl | rfl
  · simp only [pow_zero, Nat.cast_zero, zero_mul, zero_add, one_mul, zero_div]
    field_simp
  · simp only [pow_one, Nat.cast_one, one_mul, mul_one, Nat.sub_self, pow_zero]
    field_simp

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem complexEmbeddingEqOne (φ : M →+* ℂ) : ∃ τ : Gal(M/ℚ), ComplexEmbedding.IsConj φ τ := by
  by_cases h : ComplexEmbedding.IsReal φ
  · exact ⟨1, ComplexEmbedding.isConj_one_iff.2 h⟩
  · refine InfinitePlace.exists_isConj_of_isRamified (k := ℚ) ?_
    rw [InfinitePlace.isRamified_iff]
    exact ⟨InfinitePlace.isComplex_mk_iff.2 h,
      InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (Subsingleton.elim _ _))⟩

end ArtinLSeries.FiniteDimensionalSubalgebraCondition.ExistsIsConjOfIsRamifiedIsComplexTheory

namespace ArtinLSeries.FiniteDimensionalSubalgebraCondition

open NumberField Complex ExistsIsConjOfIsRamifiedIsComplexTheory

attribute [local instance] ExistsIsConjOfIsRamifiedIsComplexTheory.subgroupInProof_93 ExistsIsConjOfIsRamifiedIsComplexTheory.haveIOfFinite_4

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem matrixPrimeDiscr (hH : NumberFieldDifferentiableCondition) (hR : NumberFieldIsGaloisCondition) (hZImpl : NumberFieldDifferentiableCondition_2)
    (nhdsInProof : ZeroFreeHalfPlane.AllRegularizedZetaZeroFreeRightOfHalf) (errInProof_14 : FiniteDimensionalCharZeroCondition_2) (torsionPoints_3 : SubgroupZpowersCondition_2) (hMI : SubgroupCardCondition_2) :
    Nonempty (MatrixInProof_3 (ZeroFreeHalfPlane.frobeniusWeight M)) := by
  choose F finiteDimensionalInProof_43 hSubIdentity_3 submoduleExt SubringEqvCondition modelInProof_49 using fun k : Σ H : Subgroup Gal(M/ℚ), (H →* ℂˣ) =>
    normBoundInProof_25 hH hR k.1 k.2
  choose E hE using fun k : Σ H : Subgroup Gal(M/ℚ), (H →* ℂˣ) =>
    GalIsDedekindDomainTheory.sumEqDeriv hR k.1 k.2
  choose detFinThree_13 hE0 hSwap_2 zpowersInProof submoduleSpanInProof_53 using hE
  choose etaleCoordinates hEb using hSwap_2
  choose subalgebraMatrixOfReal hMulLeJ zpowersInProof_2 using zpowersInProof
  choose IsDomainHenselianLocalRingCondition extInProof_5 using fun k : Σ H : Subgroup Gal(M/ℚ), (H →* ℂˣ) =>
    GalIsDedekindDomainTheory.normLeC_13 (artinLSeries_3 k.1 k.2)
  obtain ⟨φ⟩ := (inferInstance : Nonempty (M →+* ℂ))
  obtain ⟨τ, hτ⟩ := complexEmbeddingEqOne φ
  have hlowImpl : ∀ k (t : ℝ), Real.exp (-IsDomainHenselianLocalRingCondition k) * subalgebraMatrixOfReal k ≤ ‖F k (2 + t * I) * E k (2 + t * I)‖ := by
    intro k t
    have hreImpl : (2 + t * I : ℂ).re = 2 := by simp
    rw [norm_mul, hSubIdentity_3 k _ (by rw [hreImpl]; norm_num), norm_mul, Complex.norm_exp]
    have h1 : 1 ≤ ‖(2 + t * I - 1 : ℂ) ^ artinLSeries_14 k.2‖ := by
      rw [norm_pow]
      apply one_le_pow₀
      have h := Complex.abs_re_le_norm (2 + t * I - 1 : ℂ)
      have h' : (2 + t * I - 1 : ℂ).re = 1 := by simp; norm_num
      rw [h', abs_one] at h
      exact h
    have h2 : Real.exp (-IsDomainHenselianLocalRingCondition k) ≤ Real.exp (artinLSeries_6 (artinLSeries_3 k.1 k.2) (2 + t * I)).re := by
      apply Real.exp_le_exp.2
      have := extInProof_5 k (2 + t * I) (by rw [hreImpl])
      have := Complex.abs_re_le_norm (artinLSeries_6 (artinLSeries_3 k.1 k.2) (2 + t * I))
      have := neg_abs_le (artinLSeries_6 (artinLSeries_3 k.1 k.2) (2 + t * I)).re
      linarith
    have h3 := zpowersInProof_2 k (2 + t * I) (by rw [hreImpl])
    calc Real.exp (-IsDomainHenselianLocalRingCondition k) * subalgebraMatrixOfReal k
        ≤ (1 * Real.exp (artinLSeries_6 (artinLSeries_3 k.1 k.2) (2 + t * I)).re) * ‖E k (2 + t * I)‖ := by
          rw [one_mul]; exact mul_le_mul h2 h3 (hMulLeJ k).le (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
          (norm_nonneg _)
  have hValueNonneg_25 : ∀ k, 0 < Real.exp (-IsDomainHenselianLocalRingCondition k) * subalgebraMatrixOfReal k := fun k => mul_pos (Real.exp_pos _) (hMulLeJ k)
  obtain ⟨C, hC0Impl, hCF, hSubmoduleExtEtaleCoordinates⟩ : ∃ C : ℝ, 0 < C ∧ (∀ k, |submoduleExt k| * |etaleCoordinates k| ≤ C) ∧
      ∀ k, (Real.exp (-IsDomainHenselianLocalRingCondition k) * subalgebraMatrixOfReal k)⁻¹ ≤ C := by
    have hnn : ∀ k, 0 ≤ |submoduleExt k| * |etaleCoordinates k| + (Real.exp (-IsDomainHenselianLocalRingCondition k) * subalgebraMatrixOfReal k)⁻¹ := fun k =>
      add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.2 (hValueNonneg_25 k).le)
    have htermImpl : ∀ k, |submoduleExt k| * |etaleCoordinates k| + (Real.exp (-IsDomainHenselianLocalRingCondition k) * subalgebraMatrixOfReal k)⁻¹ ≤
        ∑ k, (|submoduleExt k| * |etaleCoordinates k| + (Real.exp (-IsDomainHenselianLocalRingCondition k) * subalgebraMatrixOfReal k)⁻¹) := fun k =>
      Finset.single_le_sum (f := fun k => |submoduleExt k| * |etaleCoordinates k| + (Real.exp (-IsDomainHenselianLocalRingCondition k) * subalgebraMatrixOfReal k)⁻¹)
        (fun k _ => hnn k) (Finset.mem_univ k)
    have hS : 0 ≤ ∑ k, (|submoduleExt k| * |etaleCoordinates k| + (Real.exp (-IsDomainHenselianLocalRingCondition k) * subalgebraMatrixOfReal k)⁻¹) :=
      Finset.sum_nonneg fun k _ => hnn k
    refine ⟨1 + ∑ k, (|submoduleExt k| * |etaleCoordinates k| + (Real.exp (-IsDomainHenselianLocalRingCondition k) * subalgebraMatrixOfReal k)⁻¹), by linarith,
      fun k => ?_, fun k => ?_⟩
    · have := htermImpl k
      have := inv_nonneg.2 (hValueNonneg_25 k).le
      linarith
    · have := htermImpl k
      have := mul_nonneg (abs_nonneg (submoduleExt k)) (abs_nonneg (etaleCoordinates k))
      linarith
  obtain ⟨B, topInProof_63⟩ : ∃ B : ℝ, ∀ k, SubringEqvCondition k ≤ B :=
    ⟨∑ k, |SubringEqvCondition k|, fun k => (le_abs_self _).trans
      (Finset.single_le_sum (f := fun k => |SubringEqvCondition k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k))⟩
  have differentiableOnEqExp : ∀ k {s : ℂ}, 1 < s.re → deriv (fun z => F k z * E k z) s / (F k s * E k s) =
      (artinLSeries_14 k.2 : ℂ) / (s - 1) + deriv (artinLSeries_6 (artinLSeries_3 k.1 k.2)) s + deriv (E k) s / E k s :=
    fun k s hs => logDerivIdentity (unfoldEqInProof_31 k.2) hs
      (GalIsDedekindDomainTheory.hasDerivAtHeightOneSpectrum (artinLSeries_3 k.1 k.2) hs).differentiableAt.hasDerivAt
      ((detFinThree_13 k) s) (hE0 k s (by linarith)) (hSubIdentity_3 k)
  exact ⟨{
    idx := Σ H : Subgroup Gal(M/ℚ), (H →* ℂˣ)
    fn := fun k s => F k s * E k s
    coef := subgroupZpowers_2
    C := C
    B := B
    polynomialEqEval_2 := fun k => (finiteDimensionalInProof_43 k).mul (detFinThree_13 k)
    hValueNeZero_4 := fun k s hs => by
      obtain ⟨a, b, ha, hb, Ξ, powerSeriesCoeff_13, hGammaIdentity⟩ := differentiableEqGamma hH hR k.1 k.2 (F k) (finiteDimensionalInProof_43 k) (hSubIdentity_3 k) φ τ hτ
      have hNeInProof := valueNeZero_191 hH hR hZImpl nhdsInProof errInProof_14 k.1 k.2 (F k) (finiteDimensionalInProof_43 k) (hSubIdentity_3 k) φ τ hτ a b ha hb Ξ powerSeriesCoeff_13
        hGammaIdentity s hs.ne'
      rw [hGammaIdentity s (by linarith)] at hNeInProof
      exact mul_ne_zero (right_ne_zero_of_mul hNeInProof) (hE0 k s (by linarith))
    rankLePow := fun k s hs => by
      have hX : (1 : ℝ) ≤ 1 + ‖s‖ := by have := norm_nonneg s; linarith
      have hF := modelInProof_49 k s (by linarith)
      have hE := hEb k s hs
      have hp : (1 + ‖s‖) ^ SubringEqvCondition k ≤ (1 + ‖s‖) ^ B := Real.rpow_le_rpow_of_exponent_le hX (topInProof_63 k)
      have hp0 : 0 ≤ (1 + ‖s‖) ^ SubringEqvCondition k := Real.rpow_nonneg (by linarith) _
      have hq0Impl : 0 ≤ (1 + ‖s‖) ^ B := Real.rpow_nonneg (by linarith) _
      show ‖F k s * E k s‖ ≤ C * (1 + ‖s‖) ^ B
      rw [norm_mul]
      calc ‖F k s‖ * ‖E k s‖ ≤ (|submoduleExt k| * (1 + ‖s‖) ^ B) * |etaleCoordinates k| := by
            refine mul_le_mul ?_ (hE.trans (le_abs_self _)) (norm_nonneg _)
              (mul_nonneg (abs_nonneg _) hq0Impl)
            calc ‖F k s‖ ≤ submoduleExt k * (1 + ‖s‖) ^ SubringEqvCondition k := hF
              _ ≤ |submoduleExt k| * (1 + ‖s‖) ^ SubringEqvCondition k := mul_le_mul_of_nonneg_right (le_abs_self _) hp0
              _ ≤ |submoduleExt k| * (1 + ‖s‖) ^ B := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
        _ = (|submoduleExt k| * |etaleCoordinates k|) * (1 + ‖s‖) ^ B := by ring
        _ ≤ C * (1 + ‖s‖) ^ B := mul_le_mul_of_nonneg_right (hCF k) hq0Impl
    lower := fun k t => by
      show 1 / C ≤ ‖F k (2 + t * I) * E k (2 + t * I)‖
      refine le_trans ?_ (hlowImpl k t)
      exact (one_div_le hC0Impl (hValueNonneg_25 k)).2 (by rw [one_div]; exact hSubmoduleExtEtaleCoordinates k)
    hCoefEqStarRingEnd := subgroupZpowersEqStarRingEnd
    rootIff := fun σ s hs => by
      show HasSum _ (1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1)) -
        ∑ k, subgroupZpowers_2 σ k * (deriv (fun z => F k z * E k z) s / (F k s * E k s)))
      convert (GalIsDedekindDomainTheory.PadicAlgClCondition_2.summablePrimeDiscr σ hs).hasSum using 1
      change _ = primeDiscr_2 σ s
      have hs1 : s - 1 ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        simp at this
        linarith
      have hN : (Fintype.card Gal(M/ℚ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      have hk : ∀ ψ : Subgroup.zpowers σ →* ℂˣ,
          deriv (fun z => F ⟨_, ψ⟩ z * E ⟨_, ψ⟩ z) s / (F ⟨_, ψ⟩ s * E ⟨_, ψ⟩ s) =
            (artinLSeries_14 ψ : ℂ) / (s - 1) -
              ∑ g, artinLSeries_3 (Subgroup.zpowers σ) ψ g * primeDiscr_2 g s := by
        intro ψ
        have h := submoduleSpanInProof_53 ⟨_, ψ⟩ s hs
        rw [differentiableOnEqExp ⟨_, ψ⟩ hs]
        dsimp only at h ⊢
        linear_combination h
      rw [subgroupZpowersEqSubgroup σ]
      simp only [hk]
      have e1 : ∑ ψ : Subgroup.zpowers σ →* ℂˣ,
          starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) / (Fintype.card Gal(M/ℚ) : ℂ) *
            ((artinLSeries_14 ψ : ℂ) / (s - 1) -
              ∑ g, artinLSeries_3 (Subgroup.zpowers σ) ψ g * primeDiscr_2 g s) =
          (∑ ψ : Subgroup.zpowers σ →* ℂˣ,
            starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) * (artinLSeries_14 ψ : ℂ)) /
              ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1)) -
          (∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
            ∑ g, artinLSeries_3 (Subgroup.zpowers σ) ψ g * primeDiscr_2 g s) /
              (Fintype.card Gal(M/ℚ) : ℂ) := by
        rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ψ _ => ?_
        field_simp
      have h2 := subgroupEqCard_2 torsionPoints_3 hMI σ (fun g => primeDiscr_2 g s)
        (fun x => GalIsDedekindDomainTheory.mulIdentity_822 σ x s)
      beta_reduce at h2
      rw [e1, subgroupEqOne_3, h2]
      field_simp
      ring }⟩

end ArtinLSeries.FiniteDimensionalSubalgebraCondition
