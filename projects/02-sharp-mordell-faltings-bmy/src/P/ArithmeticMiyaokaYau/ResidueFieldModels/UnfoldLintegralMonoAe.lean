import P.ArithmeticMiyaokaYau.ResidueFieldModels.TowerConstants

noncomputable section

namespace Arithmetic.Parshin.Scheme

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace unfoldLintegralMonoAe

theorem sumBound_137 {ι : Type*} (s : Finset ι) (f : ι → ENNReal) {e : ℝ} (he : 0 < e)
    (he1 : e ≤ 1) : (∑ j ∈ s, f j) ^ e ≤ ∑ j ∈ s, f j ^ e := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [ENNReal.zero_rpow_of_pos he]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ENNReal.rpow_add_le_add_rpow _ _ he.le he1).trans (add_le_add le_rfl ih)

theorem eNNRealLeSum_2 {ι : Type*} [Fintype ι] (z : ι → ℂ) {m i : ℕ} (hm : 2 ≤ m) (hi : 0 < i) :
    ENNReal.ofReal (‖∑ j, z j ^ i‖ ^ (2 / (m * i) : ℝ)) ≤ ∑ j, ‖z j‖ₑ ^ (2 / m : ℝ) := by
  have hm2Impl : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hm0 : (0 : ℝ) < m := by linarith
  have hi0Impl : (0 : ℝ) < i := by linarith
  have he : (0 : ℝ) < 2 / (m * i) := by positivity
  have he1 : (2 / (m * i) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) he.le, ofReal_norm]
  calc ‖∑ j, z j ^ i‖ₑ ^ (2 / (m * i) : ℝ)
      ≤ (∑ j, ‖z j‖ₑ ^ i) ^ (2 / (m * i) : ℝ) := by
        refine ENNReal.rpow_le_rpow ?_ he.le
        exact (enorm_sum_le _ _).trans (le_of_eq (by simp [enorm_pow]))
    _ ≤ ∑ j, (‖z j‖ₑ ^ i) ^ (2 / (m * i) : ℝ) := sumBound_137 _ _ he he1
    _ = ∑ j, ‖z j‖ₑ ^ (2 / m : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        congr 1
        field_simp

theorem transcendentalInProof_18 {K : Type} [Field K] [Algebra AlgebraicClosureCarrier K] (X : Frame AlgebraicClosureCarrier K) :
    Transcendental AlgebraicClosureCarrier X.x := by
  show ¬IsAlgebraic AlgebraicClosureCarrier X.x
  intro halg
  have hint : IsIntegral AlgebraicClosureCarrier X.x := halg.isIntegral
  have hdegImpl := IsAlgClosed.degree_eq_one_of_irreducible AlgebraicClosureCarrier (minpoly.irreducible hint)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one AlgebraicClosureCarrier X.x hdegImpl
  have h1 := X.hD
  rw [← hc, Derivation.map_algebraMap] at h1
  exact zero_ne_one h1

theorem injectivePolynomial_3 (σ : AlgebraicClosureCarrier →+* ℂ) {T : ℂ} (hT : ¬IsAlgebraic ℚ T) :
    Function.Injective (Polynomial.eval₂RingHom σ T) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hp0
  let _ : Algebra AlgebraicClosureCarrier ℂ := σ.toAlgebra
  have : IsScalarTower ℚ AlgebraicClosureCarrier ℂ := IsScalarTower.of_algebraMap_eq fun r =>
    DFunLike.congr_fun (RingHom.ext_rat (algebraMap ℚ ℂ)
      ((algebraMap AlgebraicClosureCarrier ℂ).comp (algebraMap ℚ AlgebraicClosureCarrier))) r
  apply hT
  refine IsAlgebraic.restrictScalars ℚ (S := AlgebraicClosureCarrier) ⟨p, hp0, ?_⟩
  simpa [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra] using hp

theorem polynomialEqEval_8 {K : Type} [Field K] [Algebra AlgebraicClosureCarrier K] (x : K) (hx : Transcendental AlgebraicClosureCarrier x)
    (σ : AlgebraicClosureCarrier →+* ℂ) {T : ℂ} (hT : ¬IsAlgebraic ℚ T) : ∃ τ : AlgebraicClosureCarrier⟮x⟯ →+* ℂ,
      ∀ p : Polynomial AlgebraicClosureCarrier, τ (Polynomial.aeval (AdjoinSimple.gen AlgebraicClosureCarrier x) p) = p.eval₂ σ T := by
  refine ⟨(RatFunc.liftRingHom (Polynomial.eval₂RingHom σ T)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (injectivePolynomial_3 σ hT))).comp
    ((RatFunc.algEquivOfTranscendental x hx).symm : AlgebraicClosureCarrier⟮x⟯ →+* RatFunc AlgebraicClosureCarrier), fun p => ?_⟩
  simp [RatFunc.algEquivOfTranscendental_symm_aeval, RatFunc.liftRingHom_algebraMap]

theorem evalLeRoots {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F AlgebraicClosureCarrier]
    [Algebra K₀ K] [Algebra AlgebraicClosureCarrier K] [Algebra F K] [IsScalarTower F K₀ K] [IsScalarTower F AlgebraicClosureCarrier K]
    (X : Frame AlgebraicClosureCarrier K) (hadj : adjoin AlgebraicClosureCarrier (Set.range (algebraMap K₀ K)) = ⊤)
    (σ : AlgebraicClosureCarrier →+* ℂ) (m i : ℕ) (φ t : K₀) (q p : Polynomial AlgebraicClosureCarrier) (hm : 2 ≤ m) (hi : 0 < i)
    (ht : algebraMap K₀ K t = X.x)
    (hp : Polynomial.aeval (AdjoinSimple.gen AlgebraicClosureCarrier X.x) p =
      Algebra.trace AlgebraicClosureCarrier⟮X.x⟯ K ((algebraMap K₀ K φ * Polynomial.aeval X.x q ^ m) ^ i))
    (T : ℂ) (hT : ¬IsAlgebraic ℚ T) :
    ENNReal.ofReal (‖p.eval₂ σ T‖ ^ (2 / (m * i) : ℝ) / ‖q.eval₂ σ T‖ ^ 2) ≤
      ∑' χ : {χ : EmbeddingInProof K₀ (σ.comp (algebraMap F AlgebraicClosureCarrier)) // χ.1 t = T},
        ‖χ.1.1 φ‖ₑ ^ (2 / m : ℝ) := by
  classical
  have hx := transcendentalInProof_18 X
  obtain ⟨τ, hτ⟩ := polynomialEqEval_8 X.x hx σ hT
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hi0Impl : (0 : ℝ) < i := by exact_mod_cast hi
  have he : (0 : ℝ) < 2 / (m * i) := by positivity
  by_cases hq : q.eval₂ σ T = 0
  · simp [hq]
  by_cases hfin : FiniteDimensional AlgebraicClosureCarrier⟮X.x⟯ K
  swap
  · have h0 : Algebra.trace AlgebraicClosureCarrier⟮X.x⟯ K = 0 := Algebra.trace_eq_zero_of_not_exists_basis _
      (fun ⟨s, ⟨b⟩⟩ => hfin (Module.Finite.of_basis b))
    have hp0 : p.eval₂ σ T = 0 := by rw [← hτ p, hp, h0, LinearMap.zero_apply, map_zero]
    simp [hp0, Real.zero_rpow he.ne']
  have := hfin
  let _ : Algebra AlgebraicClosureCarrier⟮X.x⟯ ℂ := τ.toAlgebra
  have : CharZero AlgebraicClosureCarrier⟮X.x⟯ :=
    charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier AlgebraicClosureCarrier⟮X.x⟯).injective
  have : Algebra.IsIntegral AlgebraicClosureCarrier⟮X.x⟯ K := Algebra.IsIntegral.of_finite _ _
  have : Algebra.IsSeparable AlgebraicClosureCarrier⟮X.x⟯ K := Algebra.IsSeparable.of_integral _ _
  have hAlgebraMapIdentity_25 : ∀ (ψ : K →ₐ[AlgebraicClosureCarrier⟮X.x⟯] ℂ) (r : Polynomial AlgebraicClosureCarrier),
      ψ (algebraMap AlgebraicClosureCarrier⟮X.x⟯ K (Polynomial.aeval (AdjoinSimple.gen AlgebraicClosureCarrier X.x) r)) =
        r.eval₂ σ T := by
    intro ψ r
    rw [ψ.commutes, RingHom.algebraMap_toAlgebra, hτ]
  have hIdealIdentity_7 : ∀ (ψ : K →ₐ[AlgebraicClosureCarrier⟮X.x⟯] ℂ) (r : Polynomial AlgebraicClosureCarrier),
      ψ (Polynomial.aeval X.x r) = r.eval₂ σ T := by
    intro ψ r
    have h := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom AlgebraicClosureCarrier AlgebraicClosureCarrier⟮X.x⟯ K)
      (AdjoinSimple.gen AlgebraicClosureCarrier X.x) r
    simp only [IsScalarTower.coe_toAlgHom', AdjoinSimple.algebraMap_gen] at h
    rw [h, hAlgebraMapIdentity_25]
  have finsuppSingle_55 : ∀ (ψ : K →ₐ[AlgebraicClosureCarrier⟮X.x⟯] ℂ) (c : AlgebraicClosureCarrier), ψ (algebraMap AlgebraicClosureCarrier K c) = σ c := by
    intro ψ c
    have h := hIdealIdentity_7 ψ (Polynomial.C c)
    simpa using h
  have hIdealIdentity_3 : ∀ ψ : K →ₐ[AlgebraicClosureCarrier⟮X.x⟯] ℂ, ψ X.x = T := by
    intro ψ
    have h := hIdealIdentity_7 ψ Polynomial.X
    simpa using h
  have htrImpl := trace_eq_sum_embeddings ℂ (K := AlgebraicClosureCarrier⟮X.x⟯) (L := K)
    (x := (algebraMap K₀ K φ * Polynomial.aeval X.x q ^ m) ^ i)
  rw [← hp, RingHom.algebraMap_toAlgebra, hτ] at htrImpl
  simp only [map_pow, map_mul, hIdealIdentity_7] at htrImpl
  have hpvImpl : p.eval₂ σ T = q.eval₂ σ T ^ (m * i) *
      ∑ ψ : K →ₐ[AlgebraicClosureCarrier⟮X.x⟯] ℂ, ψ (algebraMap K₀ K φ) ^ i := by
    rw [htrImpl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    ring
  have hkeyImpl : ‖p.eval₂ σ T‖ ^ (2 / (m * i) : ℝ) / ‖q.eval₂ σ T‖ ^ 2 =
      ‖∑ ψ : K →ₐ[AlgebraicClosureCarrier⟮X.x⟯] ℂ, ψ (algebraMap K₀ K φ) ^ i‖ ^ (2 / (m * i) : ℝ) := by
    have hQ : 0 < ‖q.eval₂ σ T‖ := norm_pos_iff.2 hq
    rw [hpvImpl, norm_mul, norm_pow, Real.mul_rpow (by positivity) (norm_nonneg _),
      ← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
    have h2 : ((m * i : ℕ) : ℝ) * (2 / (m * i)) = 2 := by push_cast; field_simp
    rw [h2, Real.rpow_two]
    exact mul_div_cancel_left₀ _ (by positivity)
  let ι : (K →ₐ[AlgebraicClosureCarrier⟮X.x⟯] ℂ) → {χ : EmbeddingInProof K₀ (σ.comp (algebraMap F AlgebraicClosureCarrier)) // χ.1 t = T} :=
    fun ψ => ⟨⟨(ψ : K →+* ℂ).comp (algebraMap K₀ K), by
      ext a
      simp only [RingHom.comp_apply]
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F AlgebraicClosureCarrier K]
      exact finsuppSingle_55 ψ _⟩, by
      simp only [RingHom.comp_apply]
      rw [ht]
      exact hIdealIdentity_3 ψ⟩
  have hinj : Function.Injective ι := by
    intro ψ₁ ψ₂ h
    have h' : ∀ a, ψ₁ (algebraMap K₀ K a) = ψ₂ (algebraMap K₀ K a) := fun a =>
      congrArg (fun χ : {χ : EmbeddingInProof K₀ (σ.comp (algebraMap F AlgebraicClosureCarrier)) // χ.1 t = T} =>
        χ.1.1 a) h
    let E : IntermediateField AlgebraicClosureCarrier K :=
      ((ψ₁ : K →+* ℂ).eqLocusField (ψ₂ : K →+* ℂ)).toIntermediateField fun c => by
        rw [RingHom.mem_eqLocusField]
        exact (finsuppSingle_55 ψ₁ c).trans (finsuppSingle_55 ψ₂ c).symm
    have hle : adjoin AlgebraicClosureCarrier (Set.range (algebraMap K₀ K)) ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      exact RingHom.mem_eqLocusField.2 (h' a)
    rw [hadj] at hle
    ext y
    exact RingHom.mem_eqLocusField.1 (hle (IntermediateField.mem_top (x := y)))
  rw [hkeyImpl]
  calc ENNReal.ofReal (‖∑ ψ : K →ₐ[AlgebraicClosureCarrier⟮X.x⟯] ℂ, ψ (algebraMap K₀ K φ) ^ i‖ ^ (2 / (m * i) : ℝ))
      ≤ ∑ ψ : K →ₐ[AlgebraicClosureCarrier⟮X.x⟯] ℂ, ‖ψ (algebraMap K₀ K φ)‖ₑ ^ (2 / m : ℝ) :=
        eNNRealLeSum_2 (fun ψ : K →ₐ[AlgebraicClosureCarrier⟮X.x⟯] ℂ => ψ (algebraMap K₀ K φ)) hm hi
    _ = ∑ χ ∈ Finset.univ.image ι, ‖χ.1.1 φ‖ₑ ^ (2 / m : ℝ) := by
        rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
        rfl
    _ ≤ _ := ENNReal.sum_le_tsum _

end unfoldLintegralMonoAe

theorem unfoldLintegralMonoAe : TowerConstantsCondition_6 := by
  intro _ F K₀ _ _ _ _ _ K _ _ _ _ _ _ _ _ X d hadj _ _ σ m i φ t q p hm hi ht hp
  unfold embeddingInProof
  refine MeasureTheory.lintegral_mono_ae ?_
  have mvPolynomialInProof_1019 : MeasureTheory.volume {T : ℂ | IsAlgebraic ℚ T} = 0 :=
    (Algebraic.countable ℚ ℂ).measure_zero _
  have hae : ∀ᵐ T : ℂ, ¬IsAlgebraic ℚ T := MeasureTheory.ae_iff.2 (by simpa using mvPolynomialInProof_1019)
  filter_upwards [hae] with T hT
  exact unfoldLintegralMonoAe.evalLeRoots X hadj σ m i φ t q p hm hi ht hp T hT

end Arithmetic.Parshin.Scheme
