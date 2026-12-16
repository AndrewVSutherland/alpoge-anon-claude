module
public import P.FaltingsHeightBounds.GoodReduction.IsCompositumAlgebraMap
public import P.FaltingsHeightBounds.GoodReduction.FiniteDimensionalOfRestrictScalars2
public import P.FaltingsHeightBounds.GoodReduction.ArithmeticAbelianHeights2

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Neron.NumberFieldMvPolynomialCondition_4
open NumberField IsDedekindDomain Module MvPolynomial
open scoped Nat

namespace NumberFieldMvPolynomialCondition_10

theorem valuationIffNumberField {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}
    (h : IsAbovePlace w w') (c : L) :
    w'.valuation L' (algebraMap L L' c) ≤ 1 ↔ w.valuation L c ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [← not_lt, ← not_lt, (w'.valuation L').one_lt_val_iff ((map_ne_zero _).2 hc),
    (w.valuation L).one_lt_val_iff hc, ← map_inv₀]
  exact not_congr (h c⁻¹)

theorem isAbovePlaceToAlgebra {L L₂ L₃ : Type} [Field L] [NumberField L] [Field L₂] [NumberField L₂]
    [Field L₃] [NumberField L₃] (f : L →+* L₂) (f' : L₂ →+* L₃) {w : HeightOneSpectrum (𝓞 L)}
    {w₂ : HeightOneSpectrum (𝓞 L₂)} {w₃ : HeightOneSpectrum (𝓞 L₃)}
    (h : @IsAbovePlace L L₂ _ _ _ _ f.toAlgebra w w₂)
    (h' : @IsAbovePlace L₂ L₃ _ _ _ _ f'.toAlgebra w₂ w₃) :
    @IsAbovePlace L L₃ _ _ _ _ (f'.comp f).toAlgebra w w₃ :=
  fun c => (h' (f c)).trans (h c)

theorem xMemO_2 {K : Type} [Field K] (V : Subring K) (hV : ∀ x : K, x ∈ V ∨ x⁻¹ ∈ V)
    {S : Set K} (hS : S ⊆ V) {y : K} (hy : IsIntegral (Algebra.adjoin ℤ S) y) : y ∈ V := by
  let V' : ValuationSubring K := { V with mem_or_inv_mem' := hV }
  have hle : (Algebra.adjoin ℤ S).toSubring ≤ V'.toSubring := fun s hs =>
    Algebra.adjoin_le (S := subalgebraOfSubring V) hS hs
  obtain ⟨p, hp, hpy⟩ := hy
  have hyV : IsIntegral V' y :=
    ⟨p.map (Subring.inclusion hle), hp.map _, by rw [Polynomial.eval₂_map]; exact hpy⟩
  obtain ⟨v, hvImpl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hyV
  exact hvImpl ▸ v.2

variable {g M : ℕ} (hM : 0 < M) {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F)

theorem intermediateFieldEqTop_41 :
    IntermediateField.adjoin L (Set.range (expInProof_10 hM ρ)) = ⊤ := by
  apply IntermediateField.lift_injective (intermediateFieldInProof_4 hM ρ)
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

theorem oneIdentity_59 (hρ : ρ (X (arithmeticAbelianHeights_5 hM)) ≠ 0) :
    expInProof_10 hM ρ (arithmeticAbelianHeights_5 hM) = 1 :=
  Subtype.ext (div_self hρ)

theorem padicValNatDvdPow {l δ : ℕ} (hl : l.Prime) (hδ : l ≤ δ) (g : ℕ) :
    (l ^ (2 * padicValNat l δ ! + 4)) ^ g ∣ δ ! ^ (6 * g) := by
  haveI := Fact.mk hl
  have hvImpl : 1 ≤ padicValNat l δ ! :=
    one_le_padicValNat_of_dvd (Nat.factorial_ne_zero δ) (Nat.dvd_factorial hl.pos hδ)
  have h₁ : (l ^ (2 * padicValNat l δ ! + 4)) ^ g ∣ l ^ (padicValNat l δ ! * (6 * g)) := by
    rw [← pow_mul]
    exact pow_dvd_pow l (by nlinarith)
  have h₂ : l ^ (padicValNat l δ ! * (6 * g)) ∣ δ ! ^ (6 * g) := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd pow_padicValNat_dvd _
  exact h₁.trans h₂

end NumberFieldMvPolynomialCondition_10

open NumberFieldMvPolynomialCondition_10 in
theorem intermediateFieldInProof_89 (hTr : CharZeroFiniteDimensionalCondition_10) : NumberFieldMvPolynomialCondition_10 := by
  have updateInProof_19 := hcompLetI
  have scaleInProof_5 := finiteDimensionalOfRestrictScalars
  intro hclosedInProof_7 hUp initInProof_2 threeInProof g M hM L _ _ F _ _ ρ δ hρ hdegImpl halg ⟨x, hx⟩ w
  obtain ⟨L₂, _, _, _, K₂, _, _, _, _, _, _, w₂, a, hw₂, htop, ha, hx₀, hind, hint⟩ :=
    hclosedInProof_7 L (intermediateFieldInProof_4 hM ρ) g (CharZeroDerivationRankGermData g M) (expInProof_10 hM ρ) (arithmeticAbelianHeights_5 hM) x w
      (intermediateFieldEqTop_41 hM ρ) (oneIdentity_59 hM ρ hρ) hx
  obtain ⟨hfin, hle⟩ := hdegImpl L₂ K₂ a htop hind
  have : FiniteDimensional L L₂ := Module.Finite.of_restrictScalars_finite ℚ L L₂
  have hsq : (algebraMap L₂ K₂).comp (algebraMap L L₂) =
      (algebraMap (intermediateFieldInProof_4 hM ρ) K₂).comp (algebraMap L (intermediateFieldInProof_4 hM ρ)) := by
    rw [← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  have hreg := updateInProof_19 L (intermediateFieldInProof_4 hM ρ) L₂ K₂ (algebraMap _ K₂) halg hsq htop
  obtain ⟨l, hl, valuationInProof_86⟩ := primeMemAsIdeal w₂
  obtain ⟨r, hr0, hr, hD⟩ : ∃ r : ℕ, r ≠ 0 ∧ r ^ g ∣ δ ! ^ (6 * g) ∧ ¬NumberFieldIsCompositumCondition_6 K₂ w₂
      (fun L₃ K₃ _ _ _ _ _ w₃ => ¬∃ (u₀ : Fin g → L₃) (O : Subalgebra (𝓞 L₃) K₃),
        (∀ i, w₃.valuation L₃ (u₀ i) ≤ 1) ∧ CommGroupTopologicalSpaceOpenData w₃ O fun i =>
          (algebraMap K₂ K₃ (algebraMapIntermediateField hM ρ (a i.succ) / algebraMapIntermediateField hM ρ (a 0)) -
            algebraMap L₃ K₃ (u₀ i)) / (r : K₃)) := by
    rcases lt_or_ge δ l with hδ | hδ
    · exact ⟨1, one_ne_zero, by simp, initInProof_2 L₂ K₂ g δ l w₂ _ hl valuationInProof_86 hδ hreg hind hfin hle⟩
    · exact ⟨_, pow_ne_zero _ hl.ne_zero, padicValNatDvdPow hl hδ g,
        threeInProof L₂ K₂ g δ l w₂ _ hl valuationInProof_86 trivial hreg hind hfin hle⟩
  by_contra hgoal
  apply hD
  intro L₃ K₃ _ _ _ _ _ _ w₃ hcomp isAbovePlace_4 hP
  obtain ⟨u₀, O, minimalPeriodInProof, hO⟩ := hP
  apply hgoal
  letI : Algebra L L₃ := ((algebraMap L₂ L₃).comp (algebraMap L L₂)).toAlgebra
  have hw₃ : IsAbovePlace w w₃ := isAbovePlaceToAlgebra (algebraMap L L₂) (algebraMap L₂ L₃) hw₂ isAbovePlace_4
  obtain ⟨L₁, _, _, a₁, hL₁⟩ := scaleInProof_5 L L₃ w w₃ hw₃
  refine ⟨L₁, inferInstance, inferInstance, a₁, ?_⟩
  intro L' K' _ _ _ _ _ b hcompImpl j hj w' hw'
  have hjb : j = b.comp a₁ := RingHom.ext fun t =>
    (algebraMap L' K').injective (RingHom.congr_fun (hj.trans hcompImpl.1) t)
  subst hjb
  obtain ⟨β, hβ, hLogBound_62⟩ := hL₁ L' b w' hw'
  have : FiniteDimensional L L₃ := Module.Finite.of_restrictScalars_finite ℚ L L₃
  have hpq : (algebraMap L₃ K₃).comp (algebraMap L L₃) =
      ((algebraMap K₂ K₃).comp (algebraMap (intermediateFieldInProof_4 hM ρ) K₂)).comp
        (algebraMap L (intermediateFieldInProof_4 hM ρ)) := by
    ext t
    have h1 := RingHom.congr_fun hcomp.1 (algebraMap L L₂ t)
    have h2 := RingHom.congr_fun hsq t
    simp only [RingHom.comp_apply] at h1 h2 ⊢
    show algebraMap L₃ K₃ (algebraMap L₂ L₃ (algebraMap L L₂ t)) = _
    rw [← h1, h2]
  have hT₀ : ∀ e : L₂, algebraMap L₂ K₂ e ∈ (Subfield.closure (Set.range (algebraMap L₃ K₃) ∪
      Set.range ((algebraMap K₂ K₃).comp (algebraMap (intermediateFieldInProof_4 hM ρ) K₂)))).comap
        (algebraMap K₂ K₃) := fun e => by
    rw [Subfield.mem_comap, ← RingHom.comp_apply, hcomp.1, RingHom.comp_apply]
    exact Subfield.subset_closure (Or.inl ⟨_, rfl⟩)
  have hgen : IntermediateField.adjoin L₂ (Set.range (algebraMap (intermediateFieldInProof_4 hM ρ) K₂)) ≤
      Subfield.toIntermediateField _ hT₀ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨θ, rfl⟩
    exact Subfield.subset_closure (Or.inr ⟨θ, rfl⟩)
  have hclos : Subfield.closure (Set.range (algebraMap L₃ K₃) ∪
      Set.range ((algebraMap K₂ K₃).comp (algebraMap (intermediateFieldInProof_4 hM ρ) K₂))) = ⊤ := by
    rw [eq_top_iff, ← hcomp.2.2, Subfield.closure_le]
    rintro _ (⟨t, rfl⟩ | ⟨y, rfl⟩)
    · exact Subfield.subset_closure (Or.inl ⟨t, rfl⟩)
    · exact hgen (by rw [htop]; trivial)
  obtain ⟨κ, flatVleft_3, hMem_37, hContentIdentity⟩ := hTr L (intermediateFieldInProof_4 hM ρ) L₃ K₃ L' K' (algebraMap L₃ K₃)
    ((algebraMap K₂ K₃).comp (algebraMap _ K₂)) (b.comp a₁) (algebraMap L' K') (algebraMap _ K') β
    halg hpq hclos hcompImpl hβ
    (by letI := β.toAlgebra; exact Module.Finite.of_restrictScalars_finite ℚ L₃ L')
  letI : Algebra L₃ L' := β.toAlgebra
  letI : Algebra K₃ K' := κ.toAlgebra
  obtain ⟨O', hO', hHO⟩ := hUp L₃ K₃ g w₃ O _ hO L' K' w' hContentIdentity hLogBound_62
  have hlinImpl : ∀ j, (algebraMapIntermediateField hM ρ (fun c => β (algebraMap L₂ L₃ (a j c))) : K') =
      κ (algebraMap K₂ K₃ (algebraMapIntermediateField hM ρ (a j))) := by
    intro j
    simp only [algebraMapIntermediateField, map_sum, map_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    · have h1 := RingHom.congr_fun hMem_37 (algebraMap L₂ L₃ (a j c))
      have h2 := RingHom.congr_fun hcomp.1 (a j c)
      simp only [RingHom.comp_apply] at h1 h2
      rw [h2, h1]
    · exact (RingHom.congr_fun flatVleft_3 (expInProof_10 hM ρ c)).symm
  have : CharZero K₃ := charZero_of_injective_algebraMap (algebraMap L₃ K₃).injective
  have hV : ∀ y : K₂, y ∈ O.toSubring.comap (algebraMap K₂ K₃) ∨
      y⁻¹ ∈ O.toSubring.comap (algebraMap K₂ K₃) := fun y => by
    simp only [Subring.mem_comap, map_inv₀]
    exact hO.smooth.1 _
  have hSV : {t | ∃ e : L₂, w₂.valuation L₂ e ≤ 1 ∧ t = algebraMap L₂ K₂ e} ∪
      Set.range (fun j : Fin g => algebraMapIntermediateField hM ρ (a j.succ) / algebraMapIntermediateField hM ρ (a 0)) ⊆
        O.toSubring.comap (algebraMap K₂ K₃) := by
    rintro _ (⟨e, he, rfl⟩ | ⟨i, rfl⟩)
    · show algebraMap K₂ K₃ (algebraMap L₂ K₂ e) ∈ O
      rw [← RingHom.comp_apply, hcomp.1, RingHom.comp_apply]
      exact (hO.above _).2 ((valuationIffNumberField isAbovePlace_4 e).2 he)
    · show algebraMap K₂ K₃ (algebraMapIntermediateField hM ρ (a i.succ) / algebraMapIntermediateField hM ρ (a 0)) ∈ O
      have hr' : (r : K₃) ≠ 0 := Nat.cast_ne_zero.2 hr0
      rw [show algebraMap K₂ K₃ (algebraMapIntermediateField hM ρ (a i.succ) / algebraMapIntermediateField hM ρ (a 0)) =
        (r : K₃) * ((algebraMap K₂ K₃ (algebraMapIntermediateField hM ρ (a i.succ) / algebraMapIntermediateField hM ρ (a 0)) -
          algebraMap L₃ K₃ (u₀ i)) / r) + algebraMap L₃ K₃ (u₀ i) by field_simp; ring]
      exact O.add_mem (O.mul_mem (natCast_mem O r) (hO.mem i)) ((hO.above _).2 (minimalPeriodInProof i))
  have hCircleMapDistinct : ∀ c, algebraMap K₂ K₃ (algebraMap (intermediateFieldInProof_4 hM ρ) K₂ (expInProof_10 hM ρ c) /
      algebraMapIntermediateField hM ρ (a 0)) ∈ O := fun c => xMemO_2 _ hV hSV (hint c)
  refine ⟨fun j c => β (algebraMap L₂ L₃ (a j c)), fun i => β (u₀ i), r, O', hr,
    fun j c => (valuationIffNumberField hLogBound_62 _).2 ((valuationIffNumberField isAbovePlace_4 _).2 (ha j c)), ?_, ?_, ?_⟩
  · rw [hlinImpl]
    exact (map_ne_zero κ).2 ((map_ne_zero _).2 hx₀)
  · intro c
    rw [← (RingHom.congr_fun flatVleft_3 (expInProof_10 hM ρ c) :), hlinImpl]
    show κ _ / κ _ ∈ O'
    rw [← map_div₀]
    refine hHO _ ?_
    rw [RingHom.comp_apply, ← map_div₀]
    exact hCircleMapDistinct c
  · convert hO' using 1
    funext i
    have hAlgebraMapIdentity_164 : algebraMap L' K' (β (u₀ i)) = κ (algebraMap L₃ K₃ (u₀ i)) :=
      (RingHom.congr_fun hMem_37 (u₀ i)).symm
    simp only [Function.comp_apply, hlinImpl]
    rw [hAlgebraMapIdentity_164]
    show _ = κ _
    rw [map_div₀ κ, map_sub κ, map_div₀ (algebraMap K₂ K₃), map_div₀ κ, map_natCast]

public theorem intermediateFieldInProof_81 : NumberFieldMvPolynomialCondition_10 :=
  intermediateFieldInProof_89 NumberFieldMvPolynomialCondition_10.arithmeticAbelianHeights_173

end Arithmetic.AbelianHeights.Neron.NumberFieldMvPolynomialCondition_4
