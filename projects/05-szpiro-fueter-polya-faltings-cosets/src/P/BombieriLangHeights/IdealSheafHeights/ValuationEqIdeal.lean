module
public import P.BombieriLangHeights.IdealSheafHeights.LiftCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.IdealSheafHeights.GCondition_8
open MvPolynomial Arithmetic.CharZeroIntermediateFieldCondition_4.ExistsIntegralInjAlgHomOfFgIsUnitTheory

theorem oneIdentity_201 {L Γ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) {x : L}
    (hx0 : x ≠ 0) (hx : v x ≤ 1) (hinv : v x⁻¹ ≤ 1) : v x = 1 := by
  refine le_antisymm hx ?_
  calc (1 : Γ) = v x * v x⁻¹ := by rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
    _ ≤ v x * 1 := mul_le_mul' le_rfl hinv
    _ = v x := mul_one _

theorem renameDivisibility_2 {κ : Type} [Field κ] {s : ℕ} {q : MvPolynomial (Fin (s + 1)) κ} {i : Fin (s + 1)}
    (hi : i ∈ q.vars) (P : MvPolynomial (Fin s) κ) (hP : P ≠ 0) : ¬ q ∣ rename i.succAbove P := by
  rintro ⟨c, hc⟩
  have hR : rename i.succAbove P ≠ 0 := fun h =>
    hP (rename_injective _ (Fin.succAbove_right_injective) (h.trans (map_zero _).symm))
  have hq : q ≠ 0 := fun h => hR (by rw [hc, h, zero_mul])
  have hc0 : c ≠ 0 := fun h => hR (by rw [hc, h, mul_zero])
  have hdegImpl : degreeOf i (rename i.succAbove P) ≠ 0 := by
    rw [hc, degreeOf_mul_eq hq hc0]
    exact fun h => (mem_vars_iff_degreeOf_ne_zero.mp hi) (Nat.eq_zero_of_add_eq_zero_right h)
  obtain ⟨j, -, hj⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr hdegImpl)
  exact Fin.succAbove_ne i j hj

theorem iMemVars {κ : Type} [Field κ] {s : ℕ} {q : MvPolynomial (Fin s) κ} (hq : Prime q) :
    ∃ i, i ∈ q.vars := by
  by_contra! h
  have hC := vars_eq_empty_iff_eq_C.mp (Finset.eq_empty_of_forall_notMem h)
  by_cases h0 : q.coeff 0 = 0
  · exact hq.ne_zero (by rw [hC, h0, map_zero])
  · exact hq.not_isUnit (hC ▸ (isUnit_iff_ne_zero.mpr h0).map C)

theorem valuationEqIdeal (pole : Arithmetic.V.DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_12) (place : Arithmetic.CharZeroIntermediateFieldCondition_4.CharZeroValuationCondition) {L ι : Type}
    [Field L] [CharZero L] (R : Subalgebra ℚ L) (d : ι → Derivation ℚ L L) (H ρ : L)
    (hfin : (⊤ : IntermediateField ℚ L).FG) (halg : ∀ x : L, IsAlgebraic R x) (succAboveInProof_3 : R.FG)
    (hdR : ∀ j, ∀ r ∈ R, IsIntegral R (d j r)) (computableInProof_142 : H ∈ R) (hH0 : H ≠ 0) (isIntegralInProof_187 : ∀ j, IsIntegral R (d j H / H))
    (isIntegralInProof_189 : IsIntegral R (H * ρ)) (hρ : ¬ IsIntegral R ρ) :
    ∃ (s : ℕ) (T : Fin (s + 1) → L) (v : Valuation L (WithZero (Multiplicative ℤ))), IsTranscendenceBasis ℚ T ∧
      (∀ r ∈ R, v r ≤ 1) ∧ 1 < v ρ ∧ (∀ j x, v (d j x / x) ≤ 1) ∧ ∃ z : Fin s → L, (∀ i, v (z i) ≤ 1) ∧
        ∀ P : MvPolynomial (Fin s) ℚ, P ≠ 0 → v (aeval z P) = 1 := by
  classical
  have : Algebra.FiniteType ℚ R := (Subalgebra.fg_iff_finiteType R).mp succAboveInProof_3
  obtain ⟨s, φ, hInjectiveEqHahnSeries, hPullIdentity_2⟩ := exists_integral_inj_algHom_of_fg ℚ R
  let T : Fin s → L := fun i => (φ (X i) : L)
  have hTR : ∀ i, T i ∈ R := fun i => (φ (X i)).2
  have hComapAlgebraMap : (aeval T : MvPolynomial (Fin s) ℚ →ₐ[ℚ] L) = R.val.comp φ :=
    algHom_ext fun i => by simp [T]
  let S : Subalgebra ℚ L := Algebra.adjoin ℚ (Set.range T)
  let ψ : MvPolynomial (Fin s) ℚ →ₐ[ℚ] S := aeval fun i => ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hψ : S.val.comp ψ = R.val.comp φ := algHom_ext fun i => by simp [ψ, T]
  have hψ' : (algebraMap S L).comp (ψ : MvPolynomial (Fin s) ℚ →+* S) =
      (R.val : R →+* L).comp (φ : MvPolynomial (Fin s) ℚ →+* R) := congrArg AlgHom.toRingHom hψ
  have hint : ∀ y ∈ R, IsIntegral S y := by
    intro y hy
    obtain ⟨p, hpmImpl, hp⟩ := hPullIdentity_2 ⟨y, hy⟩
    refine ⟨p.map (ψ : MvPolynomial (Fin s) ℚ →+* S), hpmImpl.map _, ?_⟩
    rw [Polynomial.eval₂_map, hψ']
    have h := Polynomial.hom_eval₂ p (φ : MvPolynomial (Fin s) ℚ →+* R) (R.val : R →+* L) ⟨y, hy⟩
    rw [show Polynomial.eval₂ (φ : MvPolynomial (Fin s) ℚ →+* R) ⟨y, hy⟩ p = 0 from hp, map_zero] at h
    exact h.symm
  have hIsTranscendenceBasisEqBy_5 : IsTranscendenceBasis ℚ T := by
    have hind : AlgebraicIndependent ℚ T := by
      rw [algebraicIndependent_iff_injective_aeval, hComapAlgebraMap]
      exact Subtype.val_injective.comp hInjectiveEqHahnSeries
    rw [hind.isTranscendenceBasis_iff_isAlgebraic]
    exact ⟨fun z => isAlgebraicInProof_49 hint (halg z)⟩
  let κ : IntermediateField ℚ L := ⊥
  have hκ : ∀ c : κ, ∃ r : ℚ, algebraMap ℚ L r = c := fun c => IntermediateField.mem_bot.mp c.2
  have hsurj : Function.Surjective (algebraMap ℚ κ) := fun c => by
    obtain ⟨r, hr⟩ := hκ c
    exact ⟨r, Subtype.ext hr⟩
  have hmapImpl : ∀ p : MvPolynomial (Fin s) κ, ∃ p₀ : MvPolynomial (Fin s) ℚ, p = map (algebraMap ℚ κ) p₀ ∧
      aeval T p = R.val (φ p₀) := fun p => by
    obtain ⟨p₀, rfl⟩ := MvPolynomial.map_surjective _ hsurj p
    refine ⟨p₀, rfl, ?_⟩
    rw [MvPolynomial.aeval_map_algebraMap, hComapAlgebraMap]
    rfl
  let subalgebraAdjoin_2 : Subalgebra κ L := Algebra.adjoin κ (Set.range T)
  have hByIdentity_328 : ∀ y ∈ subalgebraAdjoin_2, y ∈ R := by
    intro y hy
    change y ∈ Algebra.adjoin κ (Set.range T) at hy
    rw [Algebra.adjoin_range_eq_range_aeval] at hy
    obtain ⟨p, rfl⟩ := hy
    obtain ⟨p₀, -, hp₀⟩ := hmapImpl p
    change aeval T p ∈ R
    rw [hp₀]
    exact (φ p₀).2
  have hByIdentity_256 : ∀ y ∈ S, y ∈ subalgebraAdjoin_2 := by
    intro y hy
    change y ∈ Algebra.adjoin ℚ (Set.range T) at hy
    rw [Algebra.adjoin_range_eq_range_aeval] at hy
    obtain ⟨p₀, rfl⟩ := hy
    change aeval T p₀ ∈ Algebra.adjoin κ (Set.range T)
    rw [← MvPolynomial.aeval_map_algebraMap κ, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩
  have hind : AlgebraicIndependent κ T := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro p hp
    obtain ⟨p₀, rfl, hp₀⟩ := hmapImpl p
    have h0 : φ p₀ = 0 := Subtype.ext (hp₀.symm.trans hp)
    rw [hInjectiveEqHahnSeries (h0.trans (map_zero φ).symm), map_zero]
  have hT : IsTranscendenceBasis κ T := by
    rw [hind.isTranscendenceBasis_iff_isAlgebraic]
    exact ⟨fun z => isAlgebraicInProof_49
      (fun r hr => isIntegralInProof_5 hByIdentity_256 (hint r hr)) (halg z)⟩
  have hfg : (⊤ : IntermediateField κ L).FG := by
    obtain ⟨t, ht⟩ := hfin
    refine ⟨t, eq_top_iff.mpr fun z _ => ?_⟩
    have hle : IntermediateField.adjoin ℚ (t : Set L) ≤
        (IntermediateField.adjoin κ (t : Set L)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin κ _)
    exact hle (ht ▸ IntermediateField.mem_top)
  have realInProof_71 : ¬ IsIntegral (Algebra.adjoin κ (Set.range T)) ρ := fun h =>
    hρ (isIntegralInProof_5 hByIdentity_328 h)
  obtain ⟨q, v, R', B, e, hq, shiftInProof_7, -, hR', hB, hBe, integralClosureAdjoin, hunit⟩ := pole L κ hfg s T hT ρ realInProof_71
  have hinj : ∀ p : MvPolynomial (Fin s) κ, aeval T p = 0 → p = 0 := fun p h =>
    hT.1 (h.trans (map_zero _).symm)
  have hNeInProof : ∀ b : MvPolynomial (Fin s) κ, ¬ q ∣ b → aeval T b ≠ 0 := fun b hb h =>
    hb (by rw [hinj b h]; exact dvd_zero q)
  have hAevalIdentity_49 : ∀ p : MvPolynomial (Fin s) κ, aeval T p ∈ R' := fun p =>
    (hR' _).mpr ⟨p, 1, fun h => hq.not_isUnit (isUnit_of_dvd_one h), by rw [map_one, mul_one]⟩
  have numberFieldHouse_3 : ∀ b : MvPolynomial (Fin s) κ, ¬ q ∣ b → (aeval T b)⁻¹ ∈ R' := fun b hb =>
    (hR' _).mpr ⟨1, b, hb, by rw [map_one, inv_mul_cancel₀ (hNeInProof b hb)]⟩
  have hAlgebraMapMemO : R' ≤ B := fun r hr => (hB r).mpr (isIntegral_algebraMap (R := R') (A := L) (x := ⟨r, hr⟩))
  have aevalPderiv_4 : ∀ r ∈ R', v r ≤ 1 := fun r hr => integralClosureAdjoin r (hAlgebraMapMemO hr)
  have hByIdentity_219 : ∀ y ∈ subalgebraAdjoin_2, y ∈ R' := by
    intro y hy
    change y ∈ Algebra.adjoin κ (Set.range T) at hy
    rw [Algebra.adjoin_range_eq_range_aeval] at hy
    obtain ⟨p, rfl⟩ := hy
    exact hAevalIdentity_49 p
  have hIB : ∀ y, IsIntegral R y → v y ≤ 1 := fun y hy => integralClosureAdjoin y ((hB y).mpr
    (isIntegralInProof_62 (fun r hr => isIntegralInProof_5 (fun z hz => hByIdentity_219 z (hByIdentity_256 z hz))
      (hint r hr)) hy))
  have hIsIntegralAlgebraMapIdentity : ∀ r ∈ R, v r ≤ 1 := fun r hr => hIB r (isIntegral_algebraMap (R := R) (A := L) (x := ⟨r, hr⟩))
  have hvH : v H < 1 := by
    by_contra h
    have h1 : v H = 1 := le_antisymm (hIsIntegralAlgebraMapIdentity H computableInProof_142) (not_lt.mp h)
    have h2 := hIB _ isIntegralInProof_189
    rw [map_mul, h1, one_mul] at h2
    exact absurd shiftInProof_7 (not_lt.mpr h2)
  have differentiableOnEqExp : ∀ j x, v (d j x / x) ≤ 1 := by
    intro j
    have hAevalIdentity_23 : ∀ p : MvPolynomial (Fin s) κ, v (d j (aeval T p)) ≤ 1 := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        obtain ⟨r, hr⟩ := hκ a
        rw [aeval_C, show algebraMap κ L a = algebraMap ℚ L r from hr.symm, (d j).map_algebraMap, map_zero]
        exact zero_le
      | add p p' hp hp' =>
        rw [map_add, map_add]
        exact v.map_add_le hp hp'
      | mul_X p i hp =>
        rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        refine v.map_add_le ?_ ?_
        · rw [map_mul]
          exact mul_le_one' (aevalPderiv_4 _ (hAevalIdentity_49 p)) (hIB _ (hdR j _ (hTR i)))
        · rw [map_mul]
          exact mul_le_one' (hIsIntegralAlgebraMapIdentity _ (hTR i)) hp
    have hByIdentity_370 : ∀ r ∈ R', v (d j r) ≤ 1 := by
      intro r hr
      obtain ⟨a, b, hb, hab⟩ := (hR' r).mp hr
      have h1 := congrArg (fun y => d j y) hab
      simp only [Derivation.leibniz, smul_eq_mul] at h1
      have h2 : d j r = (d j (aeval T a) - r * d j (aeval T b)) * (aeval T b)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq₀ (hNeInProof b hb)]
        linear_combination h1
      rw [h2, map_mul]
      refine mul_le_one' ((v.map_sub _ _).trans (max_le (hAevalIdentity_23 a) ?_)) (aevalPderiv_4 _ (numberFieldHouse_3 b hb))
      rw [map_mul]
      exact mul_le_one' (aevalPderiv_4 r hr) (hAevalIdentity_23 b)
    have hdB : ∃ N, ∀ b ∈ B, v (d j b) ≤ N := by
      refine ⟨max 1 (e.sup fun y => v (d j y)), fun b hb => ?_⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ((hBe b).mp hb)
      · intro y hy
        exact le_max_of_le_right (Finset.le_sup (f := fun y => v (d j y)) (Finset.mem_coe.mp hy))
      · simp
      · intro y z _ _ hy hz
        rw [map_add]
        exact v.map_add_le hy hz
      · intro r y hy ih
        rw [Algebra.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        refine v.map_add_le ?_ ?_
        · rw [map_mul]
          calc v (algebraMap R' L r) * v (d j y) ≤ 1 * max 1 (e.sup fun y => v (d j y)) :=
                mul_le_mul' (aevalPderiv_4 _ r.2) ih
            _ = _ := one_mul _
        · rw [map_mul]
          exact (mul_le_one' (integralClosureAdjoin y ((hBe y).mpr hy)) (hByIdentity_370 _ r.2)).trans (le_max_left _ _)
    exact place L v R' B hAlgebraMapMemO integralClosureAdjoin (fun b hb => (hB b).mp hb) hunit (d j) hByIdentity_370 hdB H hH0 hvH (hIB _ (isIntegralInProof_187 j))
  obtain ⟨i, hi⟩ := iMemVars hq
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by have := i.pos; omega⟩
  refine ⟨m, T, v, hIsTranscendenceBasisEqBy_5, hIsIntegralAlgebraMapIdentity, shiftInProof_7, differentiableOnEqExp, T ∘ i.succAbove, fun l => hIsIntegralAlgebraMapIdentity _ (hTR _), fun P hP => ?_⟩
  have hP' : map (algebraMap ℚ κ) P ≠ 0 := fun h =>
    hP (map_injective _ (algebraMap ℚ κ).injective (h.trans (map_zero _).symm))
  have hdvd := renameDivisibility_2 hi _ hP'
  have hvalImpl : aeval T (rename i.succAbove (map (algebraMap ℚ κ) P)) = aeval (T ∘ i.succAbove) P := by
    rw [aeval_rename, aeval_map_algebraMap]
  rw [← hvalImpl]
  exact oneIdentity_201 v (hNeInProof _ hdvd) (aevalPderiv_4 _ (hAevalIdentity_49 _)) (aevalPderiv_4 _ (numberFieldHouse_3 _ hdvd))

end Arithmetic.CompleteVarieties.IdealSheafHeights.GCondition_8
