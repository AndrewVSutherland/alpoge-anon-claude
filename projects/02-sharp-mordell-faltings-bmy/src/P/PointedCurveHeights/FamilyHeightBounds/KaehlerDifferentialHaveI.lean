import P.PointedCurveHeights.FamilyHeightBounds.BranchTop

noncomputable section

namespace Arithmetic.SmoothCurve



section laurentSeries_12

open MilnorWood NumberField MeasureTheory KaehlerDifferential Polynomial
open LaurentSeries (derivative)
open scoped LaurentSeries ENNReal IntermediateField

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem valueEqZero_1222 (σ : F →+* ℂ) {m : ℕ} (hm : 0 < m) (t : K) :
    embeddingInProof σ m (0 : K) t = 0 := by
  have h : (0 : ℝ) < 2 / m := div_pos two_pos (Nat.cast_pos.mpr hm)
  simp [embeddingInProof, ENNReal.zero_rpow_of_pos h]

theorem pEqZero_53 [NumberField F] (σ : F →+* ℂ) :
    ∀ᵐ T : ℂ, ∀ p : F[X], p.eval₂ σ T = 0 → p = 0 := by
  letI : Algebra F ℂ := σ.toAlgebra
  haveI : Countable F :=
    Function.Injective.countable (Module.finBasis ℚ F).equivFun.injective
  have hc := Algebraic.countable F ℂ
  refine ae_iff.2 (Set.Countable.measure_zero (hc.mono ?_) _)
  intro T hT
  simp only [Set.mem_ofPred_eq, not_forall] at hT
  obtain ⟨p, hp, hNeInProof⟩ := hT
  exact ⟨p, hNeInProof, by rw [aeval_def]; exact hp⟩

theorem algebraMapNeg_2 (c : F) : ¬ (algebraMap F F⸨X⸩ c).order < 0 := by
  by_cases hc : c = 0
  · simp [hc]
  · simp [HahnSeries.algebraMap_apply', HahnSeries.order_single hc]

theorem algebraMapIdentity_467 [NumberField F] (σ : F →+* ℂ) (m : ℕ) (j : K →ₐ[F] F⸨X⸩)
    (hA : ∀ y, y ∈ regularOff j ↔ ∃ f, Field.ValuationSubringAlgebraMapCondition j f ∧ j f = y)
    (hfr : ∀ f : K, ∃ c ≠ 0, Field.ValuationSubringAlgebraMapCondition j c ∧ Field.ValuationSubringAlgebraMapCondition j (c * f)) (φ₀ a₀ b₀ : K)
    (halg : Algebra.IsAlgebraic F⟮φ₀⟯ K) (φ a b : regularOff j)
    (hEqInProof_44 : j φ₀ = φ) (hae : j a₀ = a) (hbe : j b₀ = b) :
    ∫⁻ T : ℂ, ∑' x : {x : regularOff j →+* ℂ //
        x.comp (algebraMap F (regularOff j)) = σ ∧ x φ = T},
      ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ) = embeddingInProof σ m (a₀ / b₀) φ₀ := by
  classical
  have hj : Function.Injective j := j.toRingHom.injective
  have hle : regularOff j ≤ j.range := fun y hy => by
    obtain ⟨f, -, rfl⟩ := (hA y).1 hy
    exact ⟨f, rfl⟩
  let r : regularOff j →ₐ[F] K :=
    (AlgEquiv.ofInjective j hj).symm.toAlgHom.comp (Subalgebra.inclusion hle)
  have hr : ∀ y : regularOff j, j (r y) = y := fun y => by
    rw [← AlgEquiv.ofInjective_apply j hj]
    simp [r]
  have hrj : ∀ (f : K) (hf : j f ∈ regularOff j), r ⟨j f, hf⟩ = f := fun f hf => hj (hr _)
  let B : Subalgebra F K := (regularOff j).comap j
  have hmemB : ∀ f, Field.ValuationSubringAlgebraMapCondition j f → f ∈ B := fun f hf => (hA _).2 ⟨f, hf, rfl⟩
  haveI : IsFractionRing B K := IsFractionRing.of_field B K fun z => by
    obtain ⟨c, hc, hc1, hc2Impl⟩ := hfr z
    exact ⟨⟨c * z, hmemB _ hc2Impl⟩, ⟨c, hmemB _ hc1⟩, (mul_div_cancel_left₀ z hc).symm⟩
  let ι : B →ₐ[F] regularOff j := (j.comp B.val).codRestrict (regularOff j) fun f => f.2
  have hIsFractionRingDistinct : ∀ f : B, r (ι f) = f := fun f => hrj f.1 f.2
  have hBBound_14 : φ₀ ∈ B := show j φ₀ ∈ regularOff j by rw [hEqInProof_44]; exact φ.2
  have hSubtypeIdentity_23 : ι ⟨φ₀, hBBound_14⟩ = φ := Subtype.ext hEqInProof_44
  have hContinuousIdentity_5 : r φ = φ₀ := by rw [← hSubtypeIdentity_23, hIsFractionRingDistinct]
  have hra : r a = a₀ := hj (by rw [hr, hae])
  have depGt_2 : r b = b₀ := hj (by rw [hr, hbe])
  have hinj : ∀ x : regularOff j →+* ℂ, x.comp (algebraMap F (regularOff j)) = σ →
      (∀ p : F[X], p.eval₂ σ (x φ) = 0 → p = 0) →
        Function.Injective (x.comp ι.toRingHom) := by
    intro x aevalInProof_84 hT
    rw [injective_iff_map_eq_zero]
    intro b' hb'
    by_contra hNeInProof
    let R := Algebra.adjoin F {φ₀}
    have hAlgebraMapMemO : R ≤ B := Algebra.adjoin_le (Set.singleton_subset_iff.2 hBBound_14)
    letI : Algebra R B := (Subalgebra.inclusion hAlgebraMapMemO).toRingHom.toAlgebra
    obtain ⟨p, hp0, hpb⟩ : IsAlgebraic R (b' : K) :=
      IntermediateField.isAlgebraic_adjoin_iff.1 (halg.isAlgebraic _)
    have hpb' : p.eval₂ (algebraMap R B) b' = 0 := by
      apply Subtype.val_injective
      have h1 := hom_eval₂ p (algebraMap R B) (B.val : B →+* K) b'
      refine h1.trans ?_
      rw [ZeroMemClass.coe_zero, ← hpb, aeval_def]
      rfl
    obtain ⟨i, hi, hmem⟩ :=
      Ideal.exists_coeff_ne_zero_mem_comap_of_root_mem hNeInProof (RingHom.mem_ker.2 hb') hp0 hpb'
    have hc : (p.coeff i : K) ∈ Algebra.adjoin F {φ₀} := (p.coeff i).2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hc
    obtain ⟨q, hq⟩ := hc
    replace hq : aeval φ₀ q = (p.coeff i : K) := hq
    have hAlgebraMapEqAeval_4 : ι (algebraMap R B (p.coeff i)) = aeval φ q := by
      apply Subtype.ext
      rw [aeval_subalgebra_coe, ← hEqInProof_44, aeval_algHom_apply, hq]
      rfl
    have hx0 : q.eval₂ σ (x φ) = 0 := by
      have h2 : x (aeval φ q) = 0 := by
        rw [← hAlgebraMapEqAeval_4]; exact RingHom.mem_ker.1 (Ideal.mem_comap.1 hmem)
      rw [aeval_def, hom_eval₂, aevalInProof_84] at h2
      exact h2
    have hq0Impl := hT q hx0
    apply hi
    apply Subtype.val_injective
    rw [← hq, hq0Impl, map_zero]
    rfl
  have hsum : ∀ T : ℂ, (∀ p : F[X], p.eval₂ σ T = 0 → p = 0) →
      ∑' x : {x : regularOff j →+* ℂ // x.comp (algebraMap F (regularOff j)) = σ ∧ x φ = T},
        ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ) =
      ∑' χ : {χ : EmbeddingInProof K σ // χ.1 φ₀ = T}, ‖χ.1.1 (a₀ / b₀)‖ₑ ^ (2 / m : ℝ) := by
    intro T hT
    let e : {χ : EmbeddingInProof K σ // χ.1 φ₀ = T} → {x : regularOff j →+* ℂ //
        x.comp (algebraMap F (regularOff j)) = σ ∧ x φ = T} := fun χ =>
      ⟨χ.1.1.comp r.toRingHom, RingHom.ext fun c => by
          show χ.1.1 (r (algebraMap F (regularOff j) c)) = σ c
          rw [r.commutes]
          exact RingHom.congr_fun χ.1.2 c,
        by show χ.1.1 (r φ) = T; rw [hContinuousIdentity_5]; exact χ.2⟩
    have he : Function.Bijective e := by
      constructor
      · intro χ₁ χ₂ h
        have h' : χ₁.1.1.comp r.toRingHom = χ₂.1.1.comp r.toRingHom := congrArg Subtype.val h
        have : χ₁.1.1 = χ₂.1.1 :=
          IsLocalization.ringHom_ext (nonZeroDivisors B) <| RingHom.ext fun f => by
            have := RingHom.congr_fun h' (ι f)
            simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, hIsFractionRingDistinct] at this
            exact this
        exact Subtype.ext (Subtype.ext this)
      · rintro ⟨x, aevalInProof_84, hxTImpl⟩
        have hi := hinj x aevalInProof_84 (hxTImpl ▸ hT)
        let χ : K →+* ℂ := IsFractionRing.lift hi
        have hχ : ∀ f : B, χ (f : K) = x (ι f) := fun f => IsFractionRing.lift_algebraMap hi f
        refine ⟨⟨⟨χ, RingHom.ext fun c => ?_⟩, ?_⟩, Subtype.ext (RingHom.ext fun y => ?_)⟩
        · show χ (algebraMap F K c) = σ c
          exact (hχ (algebraMap F B c)).trans
            ((congrArg x (ι.commutes c)).trans (RingHom.congr_fun aevalInProof_84 c))
        · show χ φ₀ = T
          exact (hχ ⟨φ₀, hBBound_14⟩).trans ((congrArg x hSubtypeIdentity_23).trans hxTImpl)
        · show χ (r y) = x y
          have hy : r y ∈ B := show j (r y) ∈ regularOff j by rw [hr]; exact y.2
          have hSubtypeIdentity_5 : ι ⟨r y, hy⟩ = y := Subtype.ext (hr y)
          exact (hχ ⟨r y, hy⟩).trans (congrArg x hSubtypeIdentity_5)
    refine (Equiv.tsum_eq (Equiv.ofBijective e he)
      (fun x : {x : regularOff j →+* ℂ // x.comp (algebraMap F (regularOff j)) = σ ∧ x φ = T} =>
        ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ))).symm.trans (tsum_congr fun χ => ?_)
    show ‖χ.1.1 (r a) / χ.1.1 (r b)‖ₑ ^ (2 / m : ℝ) = _
    rw [hra, depGt_2, map_div₀]
  unfold embeddingInProof
  exact lintegral_congr_ae ((pEqZero_53 σ).mono hsum)

end laurentSeries_12

theorem kaehlerDifferentialHaveI : ArithmeticSmoothCurveCondition_19 := by
  intro hG hMC pderivInProof_11 F K _ _ _ _ logHeightInProof_9 j t m hz ht hm σ s
  open MilnorWood KaehlerDifferential in
  · haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    obtain ⟨hfin, -, hbij⟩ := hG.dimensionInProof F K logHeightInProof_9.1
    have halg : ∀ u : K, Transcendental F u →
        Algebra.IsAlgebraic (IntermediateField.adjoin F {u}) K := fun u hu => by
      haveI := hfin u hu
      exact Algebra.IsAlgebraic.of_finite _ _
    have hsep : ∀ u : K, Transcendental F u → CoeffSubfieldCondition F u := fun u hu => by
      haveI := hfin u hu
      exact ⟨hu, inferInstance⟩
    have hgen := ((hG.dimensionInProof_7 F K).1 _).2 ⟨logHeightInProof_9, rfl⟩
    obtain ⟨hA, -⟩ := hG.haveIPrime F K _ j hgen hz
    obtain ⟨y₀, hy₀, hDimension_3⟩ := hG.dimensionInProof_3 F K _ j hgen hz
    obtain ⟨-, -, hfr⟩ := hG.cardLeDistBound F K _ j hgen hz
    obtain ⟨hjtImpl, hch⟩ := pderivInProof_11 F K logHeightInProof_9 j t m hz ht hm
    have hInjectiveEqToRingHom : Function.Injective j := j.toRingHom.injective
    have hLaurentSeriesNePowNeZero : LaurentSeries.derivative F (j t) ^ m ≠ 0 := pow_ne_zero _ hjtImpl
    have hbt := hbij t (hsep t ht)
    constructor
    · rintro ⟨φ, a, b, hb0Impl, heq, hint⟩
      obtain ⟨φ₀, -, hEqInProof_44⟩ := (hA φ).1 φ.2
      obtain ⟨a₀, -, hae⟩ := (hA a).1 a.2
      obtain ⟨b₀, -, hbe⟩ := (hA b).1 b.2
      obtain ⟨d, hd⟩ := hbt.2 (D F K φ₀)
      replace hd : d • D F K t = D F K φ₀ := hd
      have hderImpl : LaurentSeries.derivative F (j φ₀) = j d * LaurentSeries.derivative F (j t) :=
        (hch φ₀ d).1 hd.symm
      have hb₀ : b₀ ≠ 0 := by
        rintro rfl
        exact hb0Impl (Subtype.ext (by simp [← hbe]))
      have hs : s = a₀ / b₀ * d ^ m := by
        have h1 : j (b₀ * s) * LaurentSeries.derivative F (j t) ^ m =
            j (a₀ * d ^ m) * LaurentSeries.derivative F (j t) ^ m := by
          calc j (b₀ * s) * LaurentSeries.derivative F (j t) ^ m
              = b.1 * (j s * LaurentSeries.derivative F (j t) ^ m) := by
                rw [map_mul, hbe, mul_assoc]
            _ = a.1 * LaurentSeries.derivative F φ.1 ^ m := heq
            _ = j (a₀ * d ^ m) * LaurentSeries.derivative F (j t) ^ m := by
                rw [← hEqInProof_44, hderImpl, map_mul, map_pow, hae, mul_pow, mul_assoc]
        have h2 := hInjectiveEqToRingHom (mul_right_cancel₀ hLaurentSeriesNePowNeZero h1)
        rw [div_mul_eq_mul_div, eq_div_iff hb₀]
        linear_combination h2
      by_cases hφa : IsAlgebraic F φ₀
      · obtain ⟨c, rfl⟩ := logHeightInProof_9.2 φ₀ hφa
        have hd0Impl : d = 0 := by
          apply hbt.1
          show d • D F K t = (0 : K) • D F K t
          rw [hd, zero_smul]
          exact (D F K).map_algebraMap c
        rw [hs, hd0Impl, zero_pow hm.ne', mul_zero, valueEqZero_1222 σ hm]
        exact zero_le_one
      · rw [hs, ← hMC F K logHeightInProof_9 σ m t φ₀ _ d hm ht hd.symm,
          ← algebraMapIdentity_467 σ m j hA hfr φ₀ a₀ b₀ (halg φ₀ hφa) φ a b hEqInProof_44 hae hbe]
        exact hint
    · intro hle1
      have hTranscendentalIdentity_8 : Transcendental F y₀ := fun hy => by
        obtain ⟨c, rfl⟩ := logHeightInProof_9.2 y₀ hy
        rw [j.commutes] at hDimension_3
        exact algebraMapNeg_2 c hDimension_3
      obtain ⟨d, hd⟩ := hbt.2 (D F K y₀)
      replace hd : d • D F K t = D F K y₀ := hd
      have hd0Impl : d ≠ 0 := by
        rintro rfl
        have h1 := (hbij y₀ (hsep y₀ hTranscendentalIdentity_8)).1
          (show (1 : K) • D F K y₀ = (0 : K) • D F K y₀ by rw [← hd]; simp)
        exact one_ne_zero h1
      have hdm : d ^ m ≠ 0 := pow_ne_zero _ hd0Impl
      obtain ⟨c, hc, hc1, hc2Impl⟩ := hfr (s / d ^ m)
      refine ⟨⟨j y₀, (hA _).2 ⟨y₀, hy₀, rfl⟩⟩, ⟨j (c * (s / d ^ m)), (hA _).2 ⟨_, hc2Impl, rfl⟩⟩,
        ⟨j c, (hA _).2 ⟨_, hc1, rfl⟩⟩, ?_, ?_, ?_⟩
      · intro h
        apply hc
        apply hInjectiveEqToRingHom
        rw [map_zero]
        exact congrArg Subtype.val h
      · show j c * (j s * LaurentSeries.derivative F (j t) ^ m) =
          j (c * (s / d ^ m)) * LaurentSeries.derivative F (j y₀) ^ m
        have e1 : c * (s / d ^ m) * d ^ m = c * s := by rw [mul_assoc, div_mul_cancel₀ s hdm]
        calc j c * (j s * LaurentSeries.derivative F (j t) ^ m)
            = j (c * (s / d ^ m) * d ^ m) * LaurentSeries.derivative F (j t) ^ m := by
              rw [e1, map_mul, mul_assoc]
          _ = j (c * (s / d ^ m)) * LaurentSeries.derivative F (j y₀) ^ m := by
              rw [(hch y₀ d).1 hd.symm, mul_pow, map_mul j (c * (s / d ^ m)) (d ^ m), map_pow,
                mul_assoc]
      · rw [algebraMapIdentity_467 σ m j hA hfr y₀ (c * (s / d ^ m)) c (halg y₀ hTranscendentalIdentity_8) _ _ _
            rfl rfl rfl,
          mul_div_cancel_left₀ _ hc, hMC F K logHeightInProof_9 σ m t y₀ _ d hm ht hd.symm,
          div_mul_cancel₀ _ hdm]
        exact hle1

end Arithmetic.SmoothCurve
