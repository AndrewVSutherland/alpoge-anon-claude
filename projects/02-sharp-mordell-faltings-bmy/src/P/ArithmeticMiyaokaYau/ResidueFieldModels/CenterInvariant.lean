import P.ArithmeticMiyaokaYau.ResidueFieldModels.TowerConstants

noncomputable section

namespace Arithmetic.Parshin.Scheme

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace closedCondition_8

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem mvPolynomialEqZero {F K : Type} [Field F] [Field K] [Algebra F K] (hK : IsFunctionFieldImpl F K) (s b : K) :
    ∃ P : MvPolynomial (Fin 2) F, P ≠ 0 ∧ MvPolynomial.aeval ![s, b] P = 0 := by
  obtain ⟨⟨t, -, hfin⟩, -⟩ := hK
  have h1 : Algebra.trdeg F K ≤ 1 := by
    have : Algebra.IsAlgebraic F⟮t⟯ K := Algebra.IsAlgebraic.of_finite _ _
    have : Algebra.IsAlgebraic (Algebra.adjoin F ({t} : Set K)) K :=
      Algebra.IsAlgebraic.trans (Algebra.adjoin F ({t} : Set K)) F⟮t⟯ K
    simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk F ({t} : Set K)
  by_contra h
  push Not at h
  have hind : AlgebraicIndependent F ![s, b] := by
    rw [algebraicIndependent_iff]
    intro p hp
    by_contra hNeInProof
    exact h p hNeInProof hp
  have h2 := hind.cardinalMk_le_trdeg
  simp at h2
  have := h2.trans h1
  norm_num at this

theorem isLocalRingMaximalIdeal {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
    (B : Subalgebra O K)
    (hred : ∀ (k : Type) [Field k] [Algebra O k], _root_.IsReduced (k ⊗[O] B)) :
    ((IsLocalRing.maximalIdeal O).map (algebraMap O B)).IsRadical := by
  let _ : Field (O ⧸ IsLocalRing.maximalIdeal O) := Ideal.Quotient.field _
  have := hred (O ⧸ IsLocalRing.maximalIdeal O)
  rw [Ideal.isRadical_iff_quotient_reduced]
  exact isReduced_of_injective
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B (IsLocalRing.maximalIdeal O))
    (AlgEquiv.injective _)

theorem valuationIff_19 {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}
    {W : ValuationSubring K} (hW : HermiteCondition O W) (a : F) (ha : O.valuation a < 1) :
    W.valuation (algebraMap F K a) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at ha ⊢
  rcases ha with h | h
  · left
    simp [h]
  · right
    rw [← map_inv₀, hW]
    exact h

theorem valuationLeOne_8 {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}
    {W : ValuationSubring K} (hW : HermiteCondition O W) (a : F) (ha : a ∈ O) :
    W.valuation (algebraMap F K a) ≤ 1 :=
  (ValuationSubring.valuation_le_one_iff _ _).mpr ((hW a).mpr ha)

end closedCondition_8

namespace closedCondition_8

theorem centerInvariant {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}
    {W V : ValuationSubring K} (hW : HermiteCondition O W) {B : Subalgebra O K} {s b : K}
    (hs : s ∈ B) (hb : b ∈ B) (hBMemW : (B : Set K) ⊆ W) (hbasisInProof : (B : Set K) ⊆ V)
    (hVW : ∀ x ∈ B, V.valuation x < 1 → W.valuation x < 1)
    (valuationAlgebraMap_6 : ∀ a : F, a ∈ O → O.valuation a < 1 → V.valuation (algebraMap F K a) < 1)
    (hsWImpl : W.valuation s < 1) (hValuationEqOne_4 : V.valuation s = 1)
    (P : MvPolynomial (Fin 2) F) (hP0 : P ≠ 0) (hP : MvPolynomial.aeval ![s, b] P = 0) :
    ∃ p : Polynomial O, p.Monic ∧ Polynomial.aeval b p ∈ W.nonunits := by
  classical
  have hsupp : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    simpa using hP0
  obtain ⟨m₀, hMemFilterIdentity_9, hm₀⟩ := Finset.exists_max_image P.support
    (fun m => O.valuation (P.coeff m)) hsupp
  have hc0 : P.coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hMemFilterIdentity_9
  set c : (Fin 2 →₀ ℕ) → F := fun m => (P.coeff m₀)⁻¹ * P.coeff m with hCEqAdd
  have hOneBound_27 : ∀ m, c m ∈ O := by
    intro m
    by_cases hm : m ∈ P.support
    · rw [← ValuationSubring.valuation_le_one_iff, hCEqAdd, map_mul, map_inv₀]
      have hpos : O.valuation (P.coeff m₀) ≠ 0 := by simpa using hc0
      rw [inv_mul_le_iff₀ (zero_lt_iff.mpr hpos), mul_one]
      exact hm₀ m hm
    · simp [hCEqAdd, MvPolynomial.notMem_support_iff.mp hm]
  have hInvMulCancelIdentity_2 : c m₀ = 1 := inv_mul_cancel₀ hc0
  have hrel : ∑ m ∈ P.support, algebraMap F K (c m) * s ^ (m 0) * b ^ (m 1) = 0 := by
    have h1 : ∑ m ∈ P.support, algebraMap F K (P.coeff m) * s ^ (m 0) * b ^ (m 1) = 0 := by
      rw [← hP, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      simp [Fin.prod_univ_two, mul_assoc]
    simp only [hCEqAdd, map_mul, mul_assoc]
    rw [← Finset.mul_sum]
    simp only [← mul_assoc, h1, mul_zero]
  set S := P.support with hSdef
  set U := S.filter (fun m => O.valuation (c m) = 1) with hUdef
  have hcle : ∀ m, O.valuation (c m) ≤ 1 := fun m =>
    (ValuationSubring.valuation_le_one_iff _ _).mpr (hOneBound_27 m)
  have hnuImpl : ∀ m ∈ S, m ∉ U → O.valuation (c m) < 1 := by
    intro m hm hMeasurableSetIdentity
    refine lt_of_le_of_ne (hcle m) ?_
    intro h
    exact hMeasurableSetIdentity (Finset.mem_filter.mpr ⟨hm, h⟩)
  have hMemFilterIdentity_13 : m₀ ∈ U := Finset.mem_filter.mpr ⟨hMemFilterIdentity_9, by rw [hInvMulCancelIdentity_2, map_one]⟩
  obtain ⟨m₁, hExistsMinImage_7, hm₁⟩ := Finset.exists_min_image U (fun m => m 0) ⟨m₀, hMemFilterIdentity_13⟩
  set k := m₁ 0 with hLogHeight_12
  set E := U.filter (fun m => m 0 = k) with hBallIdentity_2
  have hMemFilterIdentity_27 : m₁ ∈ E := Finset.mem_filter.mpr ⟨hExistsMinImage_7, rfl⟩
  obtain ⟨m₂, hExistsMaxImage_4, hm₂⟩ := Finset.exists_max_image E (fun m => m 1) ⟨m₁, hMemFilterIdentity_27⟩
  set e := m₂ 1 with hedef
  obtain ⟨hMemFilter_2, hMemFilter_6⟩ := Finset.mem_filter.mp hExistsMaxImage_4
  obtain ⟨hMemFilter_3, hu1⟩ := Finset.mem_filter.mp hMemFilter_2
  set u := c m₂ with hudef
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, map_zero] at hu1
    exact zero_ne_one hu1
  have hUnitsIdentity : u⁻¹ ∈ O := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, hu1, inv_one]
  have hvb : W.valuation b ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).mpr (hBMemW hb)
  have hwb : V.valuation b ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).mpr (hbasisInProof hb)
  have hCBound_2 : ∀ m, algebraMap F K (c m) ∈ B := fun m => B.algebraMap_mem ⟨c m, hOneBound_27 m⟩
  set naturalInProof_43 := ∑ m ∈ S.filter (fun m => ¬ m 0 < k), algebraMap F K (c m) * s ^ (m 0 - k) * b ^ (m 1)
    with valuationInProof_107
  have hsplit : s ^ k * naturalInProof_43 =
      - ∑ m ∈ S.filter (fun m => m 0 < k), algebraMap F K (c m) * s ^ (m 0) * b ^ (m 1) := by
    rw [eq_neg_iff_add_eq_zero, ← hrel, ← Finset.sum_filter_add_sum_filter_not S (fun m => m 0 < k),
      add_comm, valuationInProof_107, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro m hm
    have hm' : k ≤ m 0 := not_lt.mp (Finset.mem_filter.mp hm).2
    rw [show s ^ (m 0) = s ^ k * s ^ (m 0 - k) by rw [← pow_add, Nat.add_sub_cancel' hm']]
    ring
  have hValuePos_33 : V.valuation
      (∑ m ∈ S.filter (fun m => m 0 < k), algebraMap F K (c m) * s ^ (m 0) * b ^ (m 1)) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun m hm => ?_
    obtain ⟨hmSImpl, hmkImpl⟩ := Finset.mem_filter.mp hm
    have hMeasurableSetIdentity : m ∉ U := fun h => (not_le.mpr hmkImpl) (hm₁ m h)
    have h1 := valuationAlgebraMap_6 (c m) (hOneBound_27 m) (hnuImpl m hmSImpl hMeasurableSetIdentity)
    rw [map_mul, map_mul, map_pow, hValuationEqOne_4, one_pow, mul_one]
    calc V.valuation (algebraMap F K (c m)) * V.valuation (b ^ (m 1))
        ≤ V.valuation (algebraMap F K (c m)) * 1 := by
          gcongr
          rw [map_pow]
          exact pow_le_one₀ zero_le hwb
      _ < 1 := by rw [mul_one]; exact h1
  have hSubalgebraIdentity_67 : naturalInProof_43 ∈ B := Subalgebra.sum_mem _ fun m _ =>
    mul_mem (mul_mem (hCBound_2 m) (pow_mem hs _)) (pow_mem hb _)
  have hSubalgebraEqLog : V.valuation naturalInProof_43 < 1 := by
    have h : V.valuation (s ^ k * naturalInProof_43) = V.valuation naturalInProof_43 := by
      rw [map_mul, map_pow, hValuationEqOne_4, one_pow, one_mul]
    rw [← h, hsplit, Valuation.map_neg]
    exact hValuePos_33
  have hValuationLtOne_3 := hVW naturalInProof_43 hSubalgebraIdentity_67 hSubalgebraEqLog
  set S' := S.filter (fun m => ¬ m 0 < k) with vecMulVecInProof_3
  set f : (Fin 2 →₀ ℕ) → K := fun m => algebraMap F K (c m) * s ^ (m 0 - k) * b ^ (m 1) with hfdefImpl
  have hSumFilterAddSumFilterNotIdentity_2 := Finset.sum_filter_add_sum_filter_not S' (fun m => m 0 = k) f
  have hv2Impl : W.valuation (∑ m ∈ S'.filter (fun m => ¬ m 0 = k), f m) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun m hm => ?_
    obtain ⟨hMemFilterIdentity_17, hmkImpl⟩ := Finset.mem_filter.mp hm
    have hmk' : k ≤ m 0 := not_lt.mp (Finset.mem_filter.mp hMemFilterIdentity_17).2
    have hpos : m 0 - k ≠ 0 := by omega
    rw [hfdefImpl, map_mul, map_mul, map_pow, map_pow]
    have ha := valuationLeOne_8 hW (c m) (hOneBound_27 m)
    have hspImpl : W.valuation s ^ (m 0 - k) < 1 := pow_lt_one₀ zero_le hsWImpl hpos
    have hbpImpl : W.valuation b ^ (m 1) ≤ 1 := pow_le_one₀ zero_le hvb
    calc W.valuation (algebraMap F K (c m)) * W.valuation s ^ (m 0 - k) * W.valuation b ^ (m 1)
        ≤ 1 * W.valuation s ^ (m 0 - k) * 1 := by gcongr
      _ < 1 := by rw [one_mul, mul_one]; exact hspImpl
  have hv1 : W.valuation (∑ m ∈ S'.filter (fun m => m 0 = k), f m) < 1 := by
    have h := Valuation.map_sub_lt _ (show W.valuation naturalInProof_43 < 1 from hValuationLtOne_3) hv2Impl
    rwa [valuationInProof_107, ← hSumFilterAddSumFilterNotIdentity_2, add_sub_cancel_right] at h
  set subalgebraInProof_4 := S'.filter (fun m => m 0 = k) with subalgebraSupport
  have hSumFilterAddSumFilterNotIdentity := Finset.sum_filter_add_sum_filter_not subalgebraInProof_4 (fun m => m 1 ≤ e) f
  have hPowEqAlgebraMap : W.valuation (∑ m ∈ subalgebraInProof_4.filter (fun m => ¬ m 1 ≤ e), f m) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun m hm => ?_
    obtain ⟨hIdealDistinct_10, hme⟩ := Finset.mem_filter.mp hm
    obtain ⟨hMemFilterIdentity_17, hmkImpl⟩ := Finset.mem_filter.mp hIdealDistinct_10
    have hmSImpl : m ∈ S := (Finset.mem_filter.mp hMemFilterIdentity_17).1
    have hMeasurableSetIdentity : m ∉ U := fun h => hme (hm₂ m (Finset.mem_filter.mpr ⟨h, hmkImpl⟩))
    have ha := valuationIff_19 hW (c m) (hnuImpl m hmSImpl hMeasurableSetIdentity)
    rw [hfdefImpl, map_mul, map_mul, map_pow, map_pow]
    have hspImpl : W.valuation s ^ (m 0 - k) ≤ 1 := pow_le_one₀ zero_le hsWImpl.le
    have hbpImpl : W.valuation b ^ (m 1) ≤ 1 := pow_le_one₀ zero_le hvb
    calc W.valuation (algebraMap F K (c m)) * W.valuation s ^ (m 0 - k) * W.valuation b ^ (m 1)
        ≤ W.valuation (algebraMap F K (c m)) * 1 * 1 := by gcongr
      _ < 1 := by rw [mul_one, mul_one]; exact ha
  have hOneIdentity_14 : W.valuation (∑ m ∈ subalgebraInProof_4.filter (fun m => m 1 ≤ e), f m) < 1 := by
    have h := Valuation.map_sub_lt _ hv1 hPowEqAlgebraMap
    rwa [← hSumFilterAddSumFilterNotIdentity, add_sub_cancel_right] at h
  set placeInProof_3 := subalgebraInProof_4.filter (fun m => m 1 ≤ e) with placeSubalgebra_2
  have hPlaceEqBy_3 : m₂ ∈ placeInProof_3 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hMemFilter_3, ?_⟩, hMemFilter_6⟩,
      le_rfl⟩
    omega
  have hPlace_18 : ∀ m ∈ placeInProof_3, m 0 = k ∧ m 1 ≤ e := fun m hm =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2, (Finset.mem_filter.mp hm).2⟩
  let isAdicCompleteSpan : (Fin 2 →₀ ℕ) → O := fun m => ⟨c m * u⁻¹, mul_mem (hOneBound_27 m) hUnitsIdentity⟩
  have hSubtypeIdentity_21 : isAdicCompleteSpan m₂ = 1 := Subtype.ext (by simp [isAdicCompleteSpan, ← hudef, mul_inv_cancel₀ hu0])
  set g : Polynomial O := ∑ m ∈ placeInProof_3, Polynomial.C (isAdicCompleteSpan m) * Polynomial.X ^ (m 1) with hgdef
  refine ⟨g, ?_, ?_⟩
  · rw [hgdef, ← Finset.add_sum_erase placeInProof_3 _ hPlaceEqBy_3, hSubtypeIdentity_21, map_one, one_mul]
    apply Polynomial.monic_X_pow_add
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe e)).mpr fun m hm => ?_
    obtain ⟨hmneImpl, hMemErase_4⟩ := Finset.mem_erase.mp hm
    obtain ⟨hmkImpl, hme⟩ := hPlace_18 m hMemErase_4
    have hNeInProof : m 1 ≠ e := by
      intro h
      apply hmneImpl
      ext i
      fin_cases i
      · simp [hmkImpl, hMemFilter_6]
      · simp [h, hedef]
    refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
    exact WithBot.coe_lt_coe.mpr (lt_of_le_of_ne hme hNeInProof)
  · have hg : Polynomial.aeval b g = algebraMap F K u⁻¹ * ∑ m ∈ placeInProof_3, f m := by
      rw [hgdef, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      obtain ⟨hmkImpl, -⟩ := hPlace_18 m hm
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, hfdefImpl]
      simp only [hmkImpl, Nat.sub_self, pow_zero, mul_one]
      change algebraMap F K (c m * u⁻¹) * b ^ (m 1) = _
      rw [map_mul]
      ring
    rw [ValuationSubring.mem_nonunits_iff, hg, map_mul]
    calc W.valuation (algebraMap F K u⁻¹) * W.valuation (∑ m ∈ placeInProof_3, f m)
        ≤ 1 * W.valuation (∑ m ∈ placeInProof_3, f m) := by gcongr; exact valuationLeOne_8 hW _ hUnitsIdentity
      _ < 1 := by rw [one_mul]; exact hOneIdentity_14

end closedCondition_8

theorem closedCondition_8 : ClosedCondition_4 := by
  intro hquotInProof hComp F K _ _ _ _ hK O d hO hd B θ hB
  have : IsDiscreteValuationRing O := (hquotInProof F O hO).1
  have := hB.fin
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing O B
  have := hB.mvPolynomialEqEval
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  set π : B := algebraMap O B ϖ with mvPolynomialSubalgebraOpens
  have hK0Membership : (π : K) = algebraMap F K (ϖ : F) := rfl
  have hspanImpl : (IsLocalRing.maximalIdeal O).map (algebraMap O B) = Ideal.span {π} := by
    rw [hmax, Ideal.map_span, Set.image_singleton]
  have hradImpl : (Ideal.span {π}).IsRadical := hspanImpl ▸ closedCondition_8.isLocalRingMaximalIdeal O B hB.red
  have hValueNeZero : π ≠ 0 := by
    intro h
    apply hϖ.ne_zero
    have h2 : algebraMap F K (ϖ : F) = 0 := by rw [← hK0Membership, h]; rfl
    rw [map_eq_zero_iff _ (algebraMap F K).injective] at h2
    exact Subtype.ext h2
  have hValuationEqBy_11 : O.valuation (ϖ : F) < 1 :=
    (ValuationSubring.valuation_lt_one_iff O ϖ).mp (hmax ▸ Ideal.mem_span_singleton_self ϖ)
  have hminImpl := Ideal.finite_minimalPrimes_of_isNoetherianRing B (Ideal.span {π})
  have hC : ∀ q ∈ (Ideal.span {π}).minimalPrimes, ∃ V : ValuationSubring K,
      (∀ f, f ∈ V ↔ ∃ a s : B, s ∉ q ∧ f = a / s) ∧ (∀ a : B, (a : K) ∈ V.nonunits ↔ a ∈ q) ∧
        IsCoatom V := by
    intro q hq
    obtain ⟨V, h1, h2, -, h4⟩ := hComp K B.toSubring π q inferInstance hB.mvPolynomialEqEval hValueNeZero hradImpl hq
    exact ⟨V, h1, h2, h4⟩
  choose! matrixSubmodule matrixSubmodule_20 matrixSubmodule_21 matrixSubmodule_19 using hC
  refine ⟨hminImpl.toFinset.image matrixSubmodule, ?_⟩
  intro W hWT hW hBMemW b hb
  have hWNeTop : W ≠ ⊤ := by
    intro h
    apply hO
    ext a
    exact ⟨fun _ => ValuationSubring.mem_top _, fun _ => (hW a).mp (h ▸ ValuationSubring.mem_top _)⟩
  have hToSubringIdentity_7 : B.toSubring ≤ W.toSubring := fun x hx => hBMemW hx
  set p : Ideal B := (IsLocalRing.maximalIdeal W).comap (Subring.inclusion hToSubringIdentity_7) with hSpanIdentity
  have hp : ∀ x : B, x ∈ p ↔ W.valuation (x : K) < 1 := fun x =>
    ValuationSubring.valuation_lt_one_iff W (Subring.inclusion hToSubringIdentity_7 x)
  have : p.IsPrime := Ideal.comap_isPrime _ _
  have hπp : Ideal.span {π} ≤ p := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (hp π).mpr (closedCondition_8.valuationIff_19 hW _ hValuationEqBy_11)
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le hπp
  have hIsPrimeIdentity : q.IsPrime := hq.1.1
  have integralClosureAdjoin : ∀ x : B, W.valuation (x : K) ≤ 1 := fun x =>
    (ValuationSubring.valuation_le_one_iff _ _).mpr (hBMemW x.2)
  by_cases hpq : p ≤ q
  · exfalso
    apply hWT
    have hle : matrixSubmodule q ≤ W := by
      intro f hf
      obtain ⟨a, t, ht, rfl⟩ := (matrixSubmodule_20 q hq f).mp hf
      have ht' : W.valuation (t : K) = 1 :=
        le_antisymm (integralClosureAdjoin t) (not_lt.mp fun h => ht (hpq ((hp t).mpr h)))
      rw [← ValuationSubring.valuation_le_one_iff, map_div₀, ht', div_one]
      exact integralClosureAdjoin a
    have heq : matrixSubmodule q = W := by
      by_contra hNeInProof
      exact hWNeTop ((matrixSubmodule_19 q hq).2 W (lt_of_le_of_ne hle hNeInProof))
    rw [Finset.mem_image]
    exact ⟨q, hminImpl.mem_toFinset.mpr hq, heq⟩
  · obtain ⟨s, hspImpl, hsq⟩ := Set.not_subset.mp hpq
    obtain ⟨P, hP0, hP⟩ := closedCondition_8.mvPolynomialEqZero hK (s : K) b
    have hbasisInProof : (B : Set K) ⊆ matrixSubmodule q := by
      intro x hx
      refine (matrixSubmodule_20 q hq x).mpr ⟨⟨x, hx⟩, 1, ?_, by simp⟩
      exact (Ideal.ne_top_iff_one q).mp hIsPrimeIdentity.ne_top
    have hwB : ∀ x : B, (matrixSubmodule q).valuation (x : K) ≤ 1 := fun x =>
      (ValuationSubring.valuation_le_one_iff _ _).mpr (hbasisInProof x.2)
    have hVW : ∀ x ∈ B, (matrixSubmodule q).valuation x < 1 → W.valuation x < 1 := by
      intro x hx hxv
      have h1 : (⟨x, hx⟩ : B) ∈ q := (matrixSubmodule_21 q hq ⟨x, hx⟩).mp
        ((ValuationSubring.mem_nonunits_iff _).mpr hxv)
      exact (hp ⟨x, hx⟩).mp (hqp h1)
    have hAlgebraMapEqIsPrime : (matrixSubmodule q).valuation (π : K) < 1 := by
      have h1 : π ∈ q := hq.1.2 (Ideal.mem_span_singleton_self π)
      exact (ValuationSubring.mem_nonunits_iff _).mp ((matrixSubmodule_21 q hq π).mpr h1)
    have valuationAlgebraMap_6 : ∀ a : F, a ∈ O → O.valuation a < 1 → (matrixSubmodule q).valuation (algebraMap F K a) < 1 := by
      intro a ha hav
      have ha' : (⟨a, ha⟩ : O) ∈ Ideal.span {ϖ} := by
        rw [← hmax]
        exact (ValuationSubring.valuation_lt_one_iff O ⟨a, ha⟩).mpr hav
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ha'
      have hac : algebraMap F K a = (algebraMap O B c : K) * (π : K) := by
        change algebraMap F K a = algebraMap F K (c : F) * algebraMap F K (ϖ : F)
        rw [← map_mul]
        exact congrArg (algebraMap F K) (congrArg Subtype.val hc).symm
      rw [hac, map_mul]
      calc (matrixSubmodule q).valuation (algebraMap O B c : K) * (matrixSubmodule q).valuation (π : K)
          ≤ 1 * (matrixSubmodule q).valuation (π : K) := by gcongr; exact hwB _
        _ < 1 := by rw [one_mul]; exact hAlgebraMapEqIsPrime
    have hsWImpl : W.valuation (s : K) < 1 := (hp s).mp hspImpl
    have hValuationEqOne_4 : (matrixSubmodule q).valuation (s : K) = 1 := le_antisymm (hwB s) (not_lt.mp fun h =>
      hsq ((matrixSubmodule_21 q hq s).mp ((ValuationSubring.mem_nonunits_iff _).mpr h)))
    exact closedCondition_8.centerInvariant hW s.2 hb hBMemW hbasisInProof hVW valuationAlgebraMap_6 hsWImpl hValuationEqOne_4 P hP0 hP

end Arithmetic.Parshin.Scheme
