module
public import P.ThetaIntegralModels.SiegelModularForms.ExistsArithmeticAbelianHeights2
public import P.ThetaIntegralModels.SiegelModularForms.InfG

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData

private theorem dNeAdjoin {A : Type*} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] {ι : Type*} (w : ι → A)
    (hint : ∀ a : A, ∃ ν : Polynomial (MvPolynomial ι ℂ), ν.Monic ∧
      Polynomial.eval₂ (MvPolynomial.aeval w).toRingHom a ν = 0) :
    ∃ y D : A, D ≠ 0 ∧ D ∈ Algebra.adjoin ℂ (Set.range w) ∧
      ∀ F : A, ∃ k : ℕ, D ^ k * F ∈ Algebra.adjoin ℂ (insert y (Set.range w)) := by
  classical
  let L := FractionRing A
  let K : IntermediateField ℂ L := IntermediateField.adjoin ℂ (Set.range (algebraMap A L ∘ w))
  have hcKImpl : ∀ r : ℂ, ∀ E : IntermediateField K L, algebraMap ℂ L r ∈ E := fun r E => by
    rw [IsScalarTower.algebraMap_apply ℂ K L]
    exact E.algebraMap_mem _
  have hIsIntegralEqIntermediateField : ∀ a : A, IsIntegral K (algebraMap A L a) := by
    intro a
    obtain ⟨ν, hm, hν⟩ := hint a
    let ρ : MvPolynomial ι ℂ →+* K := (MvPolynomial.aeval fun i =>
      (⟨algebraMap A L (w i), IntermediateField.subset_adjoin ℂ _ ⟨i, rfl⟩⟩ : K)).toRingHom
    refine ⟨ν.map ρ, hm.map ρ, ?_⟩
    have hcomp : (algebraMap K L).comp ρ = (algebraMap A L).comp (MvPolynomial.aeval w).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_C, ρ]
        rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      · simp [ρ]
    rw [Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, hν, map_zero]
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℂ) (A := A)
  have hAevalEqBy : ∀ a : A, a ∈ Algebra.adjoin ℂ (s : Set A) := fun a => hs ▸ Algebra.mem_top
  let S : Set L := algebraMap A L '' (s : Set A)
  have hallImpl : ∀ a : A, algebraMap A L a ∈ IntermediateField.adjoin K S := by
    intro a
    induction hAevalEqBy a using Algebra.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin K _ ⟨x, hx, rfl⟩
    | algebraMap r =>
      rw [← IsScalarTower.algebraMap_apply]
      exact hcKImpl r _
    | add x z _ _ hx hz => rw [map_add]; exact add_mem hx hz
    | mul x z _ _ hx hz => rw [map_mul]; exact mul_mem hx hz
  have htop : IntermediateField.adjoin K S = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    exact div_mem (hallImpl a) (hallImpl b)
  have hSfinImpl : Finite S := (s.finite_toSet.image _).to_subtype
  have hfin : FiniteDimensional K L := by
    have := IntermediateField.finiteDimensional_adjoin (K := K) (S := S)
      (by rintro _ ⟨a, _, rfl⟩; exact hIsIntegralEqIntermediateField a)
    rw [htop] at this
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  have hCharZeroEqCharZeroOfInjective : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  have hCharZeroEqCharZeroOfInjective_2 : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have hENNRealBound : Finite (IntermediateField K L) :=
    Field.finite_intermediateField_of_exists_primitive_element K L (Field.exists_primitive_element K L)
  have hsmulImpl : ∀ (c : ℂ) (a : A), algebraMap A L (c • a) = algebraMap ℂ L c * algebraMap A L a := by
    intro c a
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
  have step : ∀ y a : A, ∃ c : ℂ, algebraMap A L y ∈ IntermediateField.adjoin K {algebraMap A L (y + c • a)} ∧
      algebraMap A L a ∈ IntermediateField.adjoin K {algebraMap A L (y + c • a)} := by
    intro y a
    obtain ⟨c, c', hNeInProof, heq⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun c : ℂ => IntermediateField.adjoin K {algebraMap A L (y + c • a)})
    set E := IntermediateField.adjoin K {algebraMap A L (y + c • a)}
    have h1 : algebraMap A L (y + c • a) ∈ E := IntermediateField.mem_adjoin_simple_self K _
    have h2 : algebraMap A L (y + c' • a) ∈ E := by
      rw [heq]
      exact IntermediateField.mem_adjoin_simple_self K _
    have ha : algebraMap A L a ∈ E := by
      have hc : (c - c' : ℂ) ≠ 0 := sub_ne_zero.2 hNeInProof
      have : algebraMap A L a = algebraMap ℂ L (c - c')⁻¹ *
          (algebraMap A L (y + c • a) - algebraMap A L (y + c' • a)) := by
        rw [map_add, map_add, hsmulImpl, hsmulImpl, add_sub_add_left_eq_sub, ← sub_mul, ← map_sub, ← mul_assoc,
          ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
      rw [this]
      exact mul_mem (hcKImpl _ E) (sub_mem h1 h2)
    refine ⟨c, ?_, ha⟩
    have : algebraMap A L y = algebraMap A L (y + c • a) - algebraMap ℂ L c * algebraMap A L a := by
      rw [map_add, hsmulImpl, add_sub_cancel_right]
    rw [this]
    exact sub_mem h1 (mul_mem (hcKImpl c E) ha)
  have hgen : ∀ t : Finset A, ∃ y : A, ∀ a ∈ t,
      algebraMap A L a ∈ IntermediateField.adjoin K {algebraMap A L y} := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert b t _ ih =>
      obtain ⟨y, hy⟩ := ih
      obtain ⟨c, h1, h2⟩ := step y b
      refine ⟨y + c • b, fun a ha => ?_⟩
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact h2
      · exact (IntermediateField.adjoin_simple_le_iff.2 h1) (hy a ha)
  obtain ⟨y, hy⟩ := hgen s
  set Y := algebraMap A L y
  have hY : ∀ z : L, z ∈ Algebra.adjoin K {Y} := by
    intro z
    have hle : IntermediateField.adjoin K S ≤ IntermediateField.adjoin K {Y} := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, ha, rfl⟩
      exact hy a ha
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (hIsIntegralEqIntermediateField y).isAlgebraic]
    exact hle (htop ▸ IntermediateField.mem_top)
  let T : Subalgebra ℂ L := Algebra.adjoin ℂ (Set.range (algebraMap A L ∘ w))
  let U : Subalgebra ℂ L := Algebra.adjoin ℂ (insert Y (Set.range (algebraMap A L ∘ w)))
  have hTU : T ≤ U := Algebra.adjoin_mono (Set.subset_insert _ _)
  have hQ : ∀ z ∈ Algebra.adjoin K {Y}, ∃ d ∈ T, d ≠ 0 ∧ d * z ∈ U := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.1 hx]
      exact ⟨1, one_mem _, one_ne_zero, by rw [one_mul]; exact Algebra.subset_adjoin (Set.mem_insert _ _)⟩
    | algebraMap k =>
      obtain ⟨r, hr, t, ht, hk⟩ := IntermediateField.mem_adjoin_iff_div.1 k.2
      by_cases ht0Impl : t = 0
      · refine ⟨1, one_mem _, one_ne_zero, ?_⟩
        rw [IntermediateField.algebraMap_apply, hk, ht0Impl, div_zero, mul_zero]
        exact zero_mem _
      · refine ⟨t, ht, ht0Impl, ?_⟩
        rw [IntermediateField.algebraMap_apply, hk, mul_div_cancel₀ _ ht0Impl]
        exact hTU hr
    | add x z _ _ hx hz =>
      obtain ⟨d₁, hd₁, hMemEqualizer_2, h₁⟩ := hx
      obtain ⟨d₂, hd₂, hMemEqualizer_3, h₂⟩ := hz
      refine ⟨d₁ * d₂, mul_mem hd₁ hd₂, mul_ne_zero hMemEqualizer_2 hMemEqualizer_3, ?_⟩
      rw [show d₁ * d₂ * (x + z) = d₂ * (d₁ * x) + d₁ * (d₂ * z) by ring]
      exact add_mem (mul_mem (hTU hd₂) h₁) (mul_mem (hTU hd₁) h₂)
    | mul x z _ _ hx hz =>
      obtain ⟨d₁, hd₁, hMemEqualizer_2, h₁⟩ := hx
      obtain ⟨d₂, hd₂, hMemEqualizer_3, h₂⟩ := hz
      refine ⟨d₁ * d₂, mul_mem hd₁ hd₂, mul_ne_zero hMemEqualizer_2 hMemEqualizer_3, ?_⟩
      rw [show d₁ * d₂ * (x * z) = (d₁ * x) * (d₂ * z) by ring]
      exact mul_mem h₁ h₂
  let j := IsScalarTower.toAlgHom ℂ A L
  have hj : ∀ a, j a = algebraMap A L a := fun _ => rfl
  have hTmap : T = (Algebra.adjoin ℂ (Set.range w)).map j := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  have hUEqAdjoin : U = (Algebra.adjoin ℂ (insert y (Set.range w))).map j := by
    rw [AlgHom.map_adjoin, Set.image_insert_eq, ← Set.range_comp]
    rfl
  have hA : ∀ F : A, ∃ d ∈ Algebra.adjoin ℂ (Set.range w), d ≠ 0 ∧
      d * F ∈ Algebra.adjoin ℂ (insert y (Set.range w)) := by
    intro F
    obtain ⟨d, hd, hd0Impl, hdU⟩ := hQ _ (hY (algebraMap A L F))
    rw [hTmap] at hd
    rw [hUEqAdjoin] at hdU
    obtain ⟨d', hd', rfl⟩ := Subalgebra.mem_map.1 hd
    obtain ⟨u, hu, hu'⟩ := Subalgebra.mem_map.1 hdU
    refine ⟨d', hd', fun h0 => hd0Impl (by rw [h0, map_zero]), ?_⟩
    have : d' * F = u := IsFractionRing.injective A L (by rw [map_mul, ← hj, ← hj u, hu'])
    exact this ▸ hu
  choose d hdT hd0Impl hdU using hA
  set D := ∏ a ∈ s, d a
  have hbalanced : D ∈ Algebra.adjoin ℂ (Set.range w) := prod_mem fun a _ => hdT a
  have hWU : Algebra.adjoin ℂ (Set.range w) ≤ Algebra.adjoin ℂ (insert y (Set.range w)) :=
    Algebra.adjoin_mono (Set.subset_insert _ _)
  refine ⟨y, D, Finset.prod_ne_zero_iff.2 fun a _ => hd0Impl a, hbalanced, fun F => ?_⟩
  induction hAevalEqBy F using Algebra.adjoin_induction with
  | mem a ha =>
    refine ⟨1, ?_⟩
    show (∏ b ∈ s, d b) ^ 1 * a ∈ _
    rw [pow_one, ← Finset.mul_prod_erase s d ha, mul_comm (d a), mul_assoc]
    exact mul_mem (hWU (prod_mem fun b _ => hdT b)) (hdU a)
  | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x z _ _ hx hz =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨m, hm⟩ := hz
    refine ⟨k + m, ?_⟩
    rw [show D ^ (k + m) * (x + z) = D ^ m * (D ^ k * x) + D ^ k * (D ^ m * z) by ring]
    exact add_mem (mul_mem (pow_mem (hWU hbalanced) _) hk) (mul_mem (pow_mem (hWU hbalanced) _) hm)
  | mul x z _ _ hx hz =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨m, hm⟩ := hz
    refine ⟨k + m, ?_⟩
    rw [show D ^ (k + m) * (x * z) = (D ^ k * x) * (D ^ m * z) by ring]
    exact mul_mem hk hm

theorem subalgebraDistinct_3 {g M : ℕ} {c : ℝ} (hL : FactorialConditionCondition g c M) :
    ∃ δ : subalgebraInProof_40 g M, δ ≠ 0 ∧ ∀ φ : subalgebraInProof_40 g M →ₐ[ℂ] ℂ, φ δ ≠ 0 →
      ∃ x : opensInProof g, x.1 none ≠ 0 ∧ ∀ F : subalgebraInProof_40 g M, φ F = F.1.1 x := by
  have := finiteTypeSubalgebra_2 hL
  obtain ⟨N⟩ := expCard_3 hL
  have hvImpl := CoeffAlgebraicIndependentExpIhzData.mvPolynomialIdentity_127 hL N
  have hform : ∀ i, N.natDegreeIdentity i ∈ subalgebraInProof_40 g M := fun i =>
    Subalgebra.sum_mem _ fun a _ =>
      Subalgebra.smul_mem _ (Algebra.subset_adjoin (expMembership_3 M a)) _
  let w : arithmeticAbelianHeights_4 g → subalgebraInProof_40 g M := fun i => ⟨N.natDegreeIdentity i, hform i⟩
  have algebraMapInProof_149 : ∀ p, ((MvPolynomial.aeval w p : subalgebraInProof_40 g M) : subalgebraOpens g) = MvPolynomial.aeval N.natDegreeIdentity p :=
    fun p => DFunLike.congr_fun (MvPolynomial.comp_aeval w (subalgebraInProof_40 g M).val) p
  have algebraMapInProof_153 : ∀ a : subalgebraInProof_40 g M, ∃ (ν : Polynomial (MvPolynomial (arithmeticAbelianHeights_4 g) ℂ))
      (δ : MvPolynomial (arithmeticAbelianHeights_4 g) ℂ), ν.Monic ∧ δ ≠ 0 ∧
      Polynomial.eval₂ (MvPolynomial.aeval w).toRingHom a ν = 0 ∧
      ∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 → ∀ y₀ : ℂ, (ν.map (MvPolynomial.eval w₀)).eval y₀ = 0 →
        ∃ x : opensInProof g, (∀ i, (N.natDegreeIdentity i).1 x = w₀ i) ∧ a.1.1 x = y₀ := by
    intro a
    obtain ⟨ν, δ, hm, hδ, hν, hx⟩ := hvImpl a.1 a.2
    refine ⟨ν, δ, hm, hδ, Subtype.val_injective ?_, hx⟩
    have hc : ((subalgebraInProof_40 g M).val : subalgebraInProof_40 g M →+* subalgebraOpens g).comp
        (MvPolynomial.aeval w).toRingHom = (MvPolynomial.aeval N.natDegreeIdentity).toRingHom :=
      RingHom.ext fun p => algebraMapInProof_149 p
    have := Polynomial.hom_eval₂ ν (MvPolynomial.aeval w).toRingHom
      ((subalgebraInProof_40 g M).val : subalgebraInProof_40 g M →+* subalgebraOpens g) a
    rw [hc] at this
    exact this.trans (hν.trans (ZeroMemClass.coe_zero _).symm)
  obtain ⟨y, D, hD0, hDw, hk⟩ := dNeAdjoin w fun a =>
    let ⟨ν, _, hm, _, hν, _⟩ := algebraMapInProof_153 a
    ⟨ν, hm, hν⟩
  obtain ⟨ν, hSubmoduleZModIdentity_7, -, hMinpoly, hMemEqualizer, hSLeUniv⟩ := algebraMapInProof_153 y
  have hN : AlgebraicIndependent ℂ N.natDegreeIdentity := N.algebraicIndependent_3
  have hMvPolynomialDistinct : MvPolynomial.aeval w hSubmoduleZModIdentity_7 ≠ 0 := fun h0 =>
    hMinpoly (hN (by rw [← algebraMapInProof_149, h0, map_zero, ZeroMemClass.coe_zero]))
  have hwA : w none ≠ 0 := fun h0 => hN.ne_zero none (congrArg Subtype.val h0)
  refine ⟨D * MvPolynomial.aeval w hSubmoduleZModIdentity_7 * w none, mul_ne_zero (mul_ne_zero hD0 hMvPolynomialDistinct) hwA, fun φ hφ => ?_⟩
  rw [map_mul, map_mul] at hφ
  have hMvPolynomialEqAlgebraMap_2 : φ D ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hφ)
  have hMvPolynomialNeRightNeZeroOfMul : φ (MvPolynomial.aeval w hSubmoduleZModIdentity_7) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hφ)
  have hφw : φ (w none) ≠ 0 := right_ne_zero_of_mul hφ
  set w₀ : arithmeticAbelianHeights_4 g → ℂ := fun i => φ (w i)
  have logHeightLeFinrank : ∀ p, φ (MvPolynomial.aeval w p) = MvPolynomial.eval w₀ p := fun p => by
    rw [← MvPolynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have oneLeExpExp : (ν.map (MvPolynomial.eval w₀)).eval (φ y) = 0 := by
    have hc : (φ : subalgebraInProof_40 g M →+* ℂ).comp (MvPolynomial.aeval w).toRingHom = MvPolynomial.eval w₀ :=
      RingHom.ext fun p => logHeightLeFinrank p
    rw [Polynomial.eval_map, ← hc, show φ y = (φ : subalgebraInProof_40 g M →+* ℂ) y from rfl, ← Polynomial.hom_eval₂]
    change φ _ = 0
    rw [hMemEqualizer, map_zero]
  obtain ⟨x, hxw, hxy⟩ := hSLeUniv w₀ (by rwa [← logHeightLeFinrank]) (φ y) oneLeExpExp
  let ev : subalgebraInProof_40 g M →ₐ[ℂ] ℂ := (subalgebraInProof_12.valueImpl x).comp (subalgebraInProof_40 g M).val
  have hU : Algebra.adjoin ℂ (insert y (Set.range w)) ≤ AlgHom.equalizer φ ev := by
    refine Algebra.adjoin_le ?_
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact (AlgHom.mem_equalizer _ _ _).2 hxy.symm
    · exact (AlgHom.mem_equalizer _ _ _).2 (hxw i).symm
  refine ⟨x, fun hx0 => hφw ?_, fun F => ?_⟩
  · rw [show φ (w none) = subalgebraInProof_12.valueImpl x (N.natDegreeIdentity none) from (hxw none).symm, CoeffAlgebraicIndependentExpIhzData.natDegreeIdentity,
      map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [map_smul]
    change _ • (expInProof_5 M a).1 x = 0
    rw [expEqMatrix, hx0, zero_mul, smul_zero]
  · obtain ⟨k, hk'⟩ := hk F
    have h1 := (AlgHom.mem_equalizer _ _ _).1 (hU hk')
    have h2 := (AlgHom.mem_equalizer _ _ _).1 (hU (Algebra.adjoin_mono (Set.subset_insert _ _) hDw))
    rw [map_mul, map_mul, map_pow, map_pow, h2] at h1
    exact mul_left_cancel₀ (pow_ne_zero _ (h2 ▸ hMvPolynomialEqAlgebraMap_2)) h1

theorem subalgebraDistinct_8 (h : ArithmeticAbelianHeightsCondition_7) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    ∃ δ : subalgebraInProof_40 g M, δ ≠ 0 ∧ ∀ φ : subalgebraInProof_40 g M →ₐ[ℂ] ℂ, φ δ ≠ 0 →
      ∃ x : opensInProof g, x.1 none ≠ 0 ∧ ∀ F : subalgebraInProof_40 g M, φ F = F.1.1 x := by
  obtain ⟨c, M₀, hM⟩ := existsRangeMemRange h g
  exact ⟨M₀, fun M hM₁ hM0Impl h4 => subalgebraDistinct_3 (hM M hM₁ hM0Impl h4)⟩

end Arithmetic.AbelianHeights
