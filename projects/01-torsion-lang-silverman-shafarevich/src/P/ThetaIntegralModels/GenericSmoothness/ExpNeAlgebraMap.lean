module
public import P.ThetaIntegralModels.GenericSmoothness.MvPolynomial
public import P.ThetaIntegralModels.KrullDimension.IsSMulRegularIdealCondition
public import P.ThetaIntegralModels.GenericSmoothness.ExpIdealCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

variable {g M : ℕ}

private theorem cDistinct_16 {E : Type*} [AddCommGroup E] [Module ℚ E]
    (V : Submodule ℚ E) (F : Finset (Submodule ℚ E)) (hV : V ≠ ⊥) (hF : ∀ U ∈ F, ¬ V ≤ U) :
    ∃ c ∈ V, c ≠ 0 ∧ ∀ U ∈ F, c ∉ U := by
  classical
  let p : {U // U ∈ insert ⊥ F} → Submodule ℚ V := fun U => U.1.comap V.subtype
  have hp : ∀ U, p U ≠ ⊤ := by
    rintro ⟨U, hU⟩ h
    have hle : V ≤ U := Submodule.comap_subtype_eq_top.mp h
    rcases Finset.mem_insert.mp hU with rfl | hU
    · exact hV (le_bot_iff.mp hle)
    · exact hF U hU hle
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  refine ⟨x, x.2, fun h0 => hx ⟨⊥, Finset.mem_insert_self _ _⟩ ?_,
    fun U hU hxU => hx ⟨U, Finset.mem_insert_of_mem hU⟩ hxU⟩
  change (x : E) ∈ (⊥ : Submodule ℚ E)
  rw [h0]
  exact Submodule.zero_mem _

private theorem expNeZero_5 (hradImpl : ExpIdealCondition g M) :
    ∃ σ₀ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M, ArithmeticAbelianHeightsCondition_9 σ₀ ∧ (expInProof_16 M σ₀).1 ≠ 0 := by
  obtain ⟨t, ht⟩ := siegelMatrix (g := g)
  obtain ⟨σ₀, hValuationGt, hNeInProof⟩ := hradImpl.2 _ ht
  obtain ⟨x, hMulNonnegIdentity_3, hx1⟩ := matrixIdentity_48 ht 1
  refine ⟨σ₀, hValuationGt, fun h => hNeInProof ?_⟩
  have hvImpl : Arithmetic.MatrixConditionSubmonoidSingleData.subalgebraInProof_12.valueImpl x (expInProof_16 M σ₀).1 = 0 := by rw [h, map_zero]
  have hprodImpl : (expInProof_16 M σ₀).1 = ∏ s, expInProof_5 M (σ₀ s) := by
    simp [expInProof_16]
  rw [hprodImpl, map_prod] at hvImpl
  rw [← hvImpl, expInProof_27, ← hMulNonnegIdentity_3]
  refine Finset.prod_congr rfl fun s _ => ?_
  change _ = (expInProof_5 M (σ₀ s)).1 x
  rw [expEqMatrix, hx1, one_mul]

theorem GenRootAlgebraMapWeightedData.expNeAlgebraMap (hN2 : SubringCarrier.InfiniteIsDomainCondition_2) (hradImpl : ExpIdealCondition g M)
    (P : GenRootAlgebraMapWeightedData g M)
    (hQ : ∀ Q : Ideal P.ring, Q.IsPrime →
      (∀ σ, ArithmeticAbelianHeightsCondition_9 σ → ∀ x : P.ring,
        (x : FractionRingSubalgebraOpensCarrier g) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (expInProof_16 M σ).1 → x ∈ Q) →
      2 ≤ Q.height) :
    ∃ (σ₀ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) (n₂ : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ),
      ArithmeticAbelianHeightsCondition_9 σ₀ ∧ (∀ σ, n₂ σ ≠ 0 → ArithmeticAbelianHeightsCondition_9 σ) ∧ (expInProof_16 M σ₀).1 ≠ 0 ∧
      subalgebraOpens_6 M n₂ ≠ 0 ∧ ∀ x₁ x₂ : P.ring,
        (x₁ : FractionRingSubalgebraOpensCarrier g) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (expInProof_16 M σ₀).1 →
        (x₂ : FractionRingSubalgebraOpensCarrier g) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_6 M n₂) →
        IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂) := by
  classical
  have hmem : ∀ σ, algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (expInProof_16 M σ).1 ∈ P.ring := fun σ => by
    rw [← P.aevalCardCarrier_3 σ]
    exact P.aevalMembership_3 _
  have : IsNoetherianRing P.ring := isNoetherianRing_of_fg ⟨Finset.univ.image P.cardCarrier, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rfl⟩
  have : IsIntegrallyClosed P.ring := P.normal
  let χ : {σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M // ArithmeticAbelianHeightsCondition_9 σ} → P.ring :=
    fun σ => ⟨_, hmem σ.1⟩
  obtain ⟨σ₀, hValuationGt, h₀⟩ := expNeZero_5 (M := M) hradImpl
  have hSubmoduleIdentity_66 : ∀ i, χ i ∈ Submodule.span ℚ (Set.range χ) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hValueEqZero_20 : χ ⟨σ₀, hValuationGt⟩ ≠ 0 := by
    intro h
    apply h₀
    apply IsFractionRing.injective (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)
    rw [map_zero]
    exact congrArg Subtype.val h
  have hprime : ∀ Q : Ideal P.ring, Q.IsPrime → Ideal.span (Set.range χ) ≤ Q → 2 ≤ Q.height := by
    intro Q hQp hle
    refine hQ Q hQp fun σ hσ x hx => ?_
    rw [show x = χ ⟨σ, hσ⟩ from Subtype.ext hx]
    exact hle (Ideal.subset_span ⟨_, rfl⟩)
  obtain ⟨F, hFV, hreg, -⟩ := hN2 ℚ P.ring χ hprime (χ ⟨σ₀, hValuationGt⟩) (hSubmoduleIdentity_66 _) hValueEqZero_20
  obtain ⟨x, hxV, hx0, hxF⟩ := cDistinct_16 (Submodule.span ℚ (Set.range χ)) F
    (fun h => hValueEqZero_20 ((Submodule.mem_bot ℚ).mp (h ▸ hSubmoduleIdentity_66 _))) hFV
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hxV
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) Finset.univ q
  choose m hm using fun i => hb i (Finset.mem_univ i)
  have hb0Impl : ((b : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.coe_ne_zero b)
  let n₂ : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ := fun σ =>
    if h : ArithmeticAbelianHeightsCondition_9 σ then m ⟨σ, h⟩ else 0
  let c : P.ring := ((b : ℤ) : ℚ) • x
  have hcVImpl : c ∈ Submodule.span ℚ (Set.range χ) := Submodule.smul_mem _ _ hxV
  have hcF : ∀ U ∈ F, c ∉ U := fun U hU hc => hxF U hU ((U.smul_mem_iff hb0Impl).mp hc)
  have hc0 : c ≠ 0 := smul_ne_zero hb0Impl hx0
  have hmi : ∀ i, ((b : ℤ) : ℚ) * q i = (m i : ℚ) := fun i => by
    rw [← zsmul_eq_mul, ← hm i, eq_intCast]
  have e1 : (c : FractionRingSubalgebraOpensCarrier g) = ∑ i, ((m i : ℤ) : FractionRingSubalgebraOpensCarrier g) *
      algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (expInProof_16 M i.1).1 := by
    have hc : (c : FractionRingSubalgebraOpensCarrier g) = P.ring.val (∑ i, ((b : ℤ) : ℚ) • q i • χ i) := by
      rw [← Finset.smul_sum, hq]
      rfl
    rw [hc, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_smul, hmi, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
    rfl
  have e2 : algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_6 M n₂) = ∑ i, ((m i : ℤ) : FractionRingSubalgebraOpensCarrier g) *
      algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (expInProof_16 M i.1).1 := by
    rw [subalgebraOpens_6, map_sum, ← Fintype.sum_subtype_add_sum_subtype ArithmeticAbelianHeightsCondition_9]
    have hz : ∀ i : {σ // ¬ ArithmeticAbelianHeightsCondition_9 σ},
        algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) ((n₂ i.1 : subalgebraOpens g) * (expInProof_16 M i.1).1) = 0 :=
      fun i => by rw [show n₂ i.1 = 0 from dite_eq_right_iff.mpr fun h => absurd h i.2, Int.cast_zero, zero_mul, map_zero]
    rw [Finset.sum_eq_zero fun i _ => hz i, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show n₂ i.1 = m i from dite_eq_left_of_eq_true (eq_true i.2), map_mul, map_intCast]
  have hAlgebraMapIdentity_92 : (c : FractionRingSubalgebraOpensCarrier g) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_6 M n₂) := e1.trans e2.symm
  refine ⟨σ₀, n₂, hValuationGt, fun σ hσ => ?_, h₀, fun h => hc0 ?_, fun x₁ x₂ h₁ h₂ => ?_⟩
  · by_contra hp
    exact hσ (by simp [n₂, hp])
  · apply Subtype.ext
    rw [hAlgebraMapIdentity_92, h, map_zero]
    rfl
  · have e₁ : x₁ = χ ⟨σ₀, hValuationGt⟩ := Subtype.ext h₁
    have e₂ : x₂ = c := Subtype.ext (h₂.trans hAlgebraMapIdentity_92.symm)
    subst e₁ e₂
    rw [← Ideal.Quotient.algebraMap_eq]
    exact (isSMulRegular_algebraMap_iff _).mpr (hreg c hcVImpl hcF)

end Arithmetic.AbelianHeights
