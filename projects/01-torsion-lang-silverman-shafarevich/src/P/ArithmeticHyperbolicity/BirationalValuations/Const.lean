import P.ArithmeticHyperbolicity.SpecializationHeights.ArithmeticCondition
import P.ArithmeticHyperbolicity.BirationalValuations.LogBound
import P.ArithmeticHyperbolicity.BirationalValuations.MatrixDependentMemIntermediate
import P.ArithmeticHyperbolicity.BirationalValuations.MaxBound
import P.ArithmeticHyperbolicity.BirationalValuations.HeightLeInfinitePlace
import P.ArithmeticHyperbolicity.BirationalValuations.IsAdmissible

noncomputable section

open MvPolynomial Arithmetic.V Arithmetic.V.SchemeSetting NumberField Module Arithmetic.BombieriLang.CiSupLeHasFiniteMulSupportTheory

namespace Arithmetic.BombieriLang.IsSomeDetEqZeroOfColumnEqZeroTheory

def constInProof_15 {k K : Type} {p M c s : ℕ} : MonicCondition k K p M c s → Finset k
  | .const a => {a}
  | _ => ∅

theorem oneBound_362 {K F : Type} [Field K] [Field F] (z : PointImpl K F) (O : ValuationSubring K)
    (w : AbsoluteValue F ℝ) (hO : ∀ a ∈ z.A, (a ∈ O ↔ w (z.val a) ≤ 1) ∧ (O.valuation a < 1 ↔ w (z.val a) < 1))
    {a : K} (hd : a ∈ z.A ∨ (a⁻¹ ∈ z.A ∧ z.val a⁻¹ = 0)) (ha : a ∈ O) : a ∈ z.A ∧ w (z.val a) ≤ 1 := by
  rcases hd with h | ⟨h, h0⟩
  · exact ⟨h, (hO a h).1.1 ha⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · have h0Impl : z.val 0 = 0 := by rw [pointEq z (zero_mem _)]; exact map_zero z.φ
    exact ⟨zero_mem _, by rw [h0Impl, map_zero]; exact zero_le_one⟩
  exfalso
  have h1 : O.valuation a⁻¹ < 1 := (hO _ h).2.2 (by rw [h0, map_zero]; exact one_pos)
  have h2 : O.valuation a ≤ 1 := (O.valuation_le_one_iff a).2 ha
  have h3 : O.valuation a * O.valuation a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha0, map_one]
  have h4 : O.valuation a * O.valuation a⁻¹ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left zero_le h2) h1
  exact absurd h3 h4.ne

theorem oneStrictBound_99 {K F : Type} [Field K] [Field F] (z : PointImpl K F) (O : ValuationSubring K)
    (w : AbsoluteValue F ℝ) (hO : ∀ a ∈ z.A, (a ∈ O ↔ w (z.val a) ≤ 1) ∧ (O.valuation a < 1 ↔ w (z.val a) < 1))
    {a : K} (hd : a ∈ z.A ∨ (a⁻¹ ∈ z.A ∧ z.val a⁻¹ = 0)) (ha : O.valuation a < 1) : a ∈ z.A ∧ w (z.val a) < 1 := by
  have h := (oneBound_362 z O w hO hd ((O.valuation_le_one_iff a).1 ha.le)).1
  exact ⟨h, (hO a h).2.1 ha⟩

theorem oneLeMax_3 {F ι : Type} [Field F] (w : AbsoluteValue F ℝ) (S : Finset ι) (g : ι → F) :
    1 ≤ ∏ a ∈ S, max 1 (w (g a)) :=
  Finset.prod_induction _ (fun x => 1 ≤ x) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
    fun _ _ => le_max_left _ _

theorem maxBound_159 {F ι : Type} [Field F] (w : AbsoluteValue F ℝ) {S₁ S₂ : Finset ι} (g : ι → F)
    (h : S₁ ⊆ S₂) : ∏ a ∈ S₁, max 1 (w (g a)) ≤ ∏ a ∈ S₂, max 1 (w (g a)) := by
  classical
  rw [← Finset.prod_sdiff h]
  exact le_mul_of_one_le_left (zero_le_one.trans (oneLeMax_3 w S₁ g)) (oneLeMax_3 w _ g)

end Arithmetic.BombieriLang.IsSomeDetEqZeroOfColumnEqZeroTheory

namespace Arithmetic.BombieriLang

open IsSomeDetEqZeroOfColumnEqZeroTheory

theorem compactnessCharZero : ArithmeticCondition_453 := by
  intro compactness localFrameInProof logFinrankFinrank k K _ _ _ _ Y Δ p m τ f hSLeUniv
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨-, halg, D, hD, hAlgebraMapMemO⟩ := logFinrankFinrank k K Y Δ p m τ f hSLeUniv
  set E : IntermediateField k K := IntermediateField.adjoin k (Set.range τ ∪ Set.range f)
  have hcert := hNeIsHomogeneous Δ D (E : Set K) m f hAlgebraMapMemO
  obtain ⟨s, hs⟩ := compactness K (SpacePtsConditionCondition Δ (p := p)) (isAdmissibleUnitUniv Δ D E m f) (subringSubringExt Δ D E) fun O =>
    let ⟨c, _, hA, hB⟩ := hcert O
    ⟨c, hA, hB⟩
  obtain ⟨u₀, -, hMinimalPeriod, minimalPeriodInProof, -⟩ := hAlgebraMapMemO ⊤ fun _ => trivial
  have hvalid : ∀ (O : ValuationSubring K) c, (∀ b ∈ subringSubringExt Δ D E c, O.valuation b < 1) → IsAdmissibleImpl Δ D E c := by
    intro O c hB
    by_contra hvImpl
    have := hB 1 (by simp [subringSubringExt, hvImpl])
    simp at this
  set U : Finset (Fin p → K) :=
    insert u₀ ((s.filter (IsAdmissibleImpl Δ D E)).biUnion fun c => (fieldIdentity Δ c).toFinset) with hUdef
  have hU : ∀ u ∈ U, matrixDependent D u ≠ 0 ∧ ∀ i, u i ∈ E := by
    intro u hu
    rw [hUdef, Finset.mem_insert, Finset.mem_biUnion] at hu
    rcases hu with rfl | ⟨c, hc, hu⟩
    · exact ⟨minimalPeriodInProof, hMinimalPeriod⟩
    · exact isAdmissibleFieldIdentity_2 Δ D E (Finset.mem_filter.1 hc).2 (Option.mem_toFinset.1 hu)
  have hmemU : ∀ c ∈ s, ∀ u, IsAdmissibleImpl Δ D E c → fieldIdentity Δ c = some u → u ∈ U := fun c hc u hvImpl hu =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨c, Finset.mem_filter.2 ⟨hc, hvImpl⟩, Option.mem_toFinset.2 hu⟩)
  set e := U.equivFin
  set mvPolynomialEqDet : Fin U.card → Fin p → K := fun β => (e.symm β).1 with cardInProof_150
  have hIdealGtElim : ∀ β, matrixDependent D (mvPolynomialEqDet β) ≠ 0 := fun β => (hU _ (e.symm β).2).1
  have hMfInProof_2 : ∀ β i, mvPolynomialEqDet β i ∈ E := fun β => (hU _ (e.symm β).2).2
  have hMfInProof : ∀ β i, mvPolynomialEqDet β i ≠ 0 := by
    intro β i h0
    apply hIdealGtElim β
    refine Matrix.det_eq_zero_of_column_eq_zero i fun a => ?_
    simp [h0]
  have formalMultilinearSeries_3 : ∀ β, matrixDependent D (mvPolynomialEqDet β) ∈ E := fun β => matrixDependentMemIntermediate τ f D hD halg (mvPolynomialEqDet β) (hMfInProof_2 β)
  have hdom : ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) →
      ∃ β, f i / matrixDependent D (mvPolynomialEqDet β) ^ m ∈ O := by
    intro i O hk
    obtain ⟨c, hc, hA, hB⟩ := hs O
    have hvImpl := hvalid O c hB
    have hsome := isAdmissibleValuation Δ D (E : Set K) hk hvImpl hB
    have hu : fieldIdentity Δ c = some ((fieldIdentity Δ c).get hsome) := (Option.some_get hsome).symm
    refine ⟨e ⟨_, hmemU c hc _ hvImpl hu⟩, ?_⟩
    simp only [cardInProof_150, Equiv.symm_apply_apply]
    exact isAdmissibleFieldIdentity Δ D (E : Set K) m f hvImpl hu hA hB i
  choose Sc coreInProof_2 polynomialEqMvPolynomial hMc coreMaxBound using fun i => maxBound_43 (k := k) (fun β => matrixDependent D (mvPolynomialEqDet β) ^ m) (f i)
    (fun β => pow_ne_zero _ (hIdealGtElim β)) (hdom i)
  set valueEqZero_23 : Finset k := (s.filter (IsAdmissibleImpl Δ D E)).biUnion constInProof_15
  have hconst : ∀ a ∈ valueEqZero_23, ∃ c ∈ s, IsAdmissibleImpl Δ D E c ∧ c = .const a := by
    intro a ha
    obtain ⟨c, hc, ha⟩ := Finset.mem_biUnion.1 ha
    cases c with
    | const b =>
      simp only [constInProof_15, Finset.mem_singleton] at ha
      subst ha
      exact ⟨_, (Finset.mem_filter.1 hc).1, (Finset.mem_filter.1 hc).2, rfl⟩
    | _ => simp [constInProof_15] at ha
  have hADistinct_5 : ∀ a ∈ valueEqZero_23, a ≠ 0 := by
    intro a ha
    obtain ⟨c, -, hvImpl, rfl⟩ := hconst a ha
    exact hvImpl
  set S : Finset k := valueEqZero_23 ∪ valueEqZero_23.image (·⁻¹) ∪ Finset.univ.biUnion Sc
  have hScSubsetS : ∀ i, Sc i ⊆ S := fun i a ha =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ha⟩)
  have hcSImpl : ∀ a ∈ valueEqZero_23, a ∈ S := fun a ha => Finset.mem_union_left _ (Finset.mem_union_left _ ha)
  have hLeTransIdentity_17 : ∀ a ∈ valueEqZero_23, a⁻¹ ∈ S := fun a ha =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))
  set G₀ : Finset K := Finset.univ.image f ∪ Finset.univ.image (fun i => (f i)⁻¹) ∪
    Finset.univ.biUnion (fun β => {matrixDependent D (mvPolynomialEqDet β), (matrixDependent D (mvPolynomialEqDet β))⁻¹} ∪ Finset.univ.image (mvPolynomialEqDet β) ∪
      Finset.univ.image (fun i => (mvPolynomialEqDet β i)⁻¹)) ∪ S.image (algebraMap k K) with univImage_48
  set G : Finset K := s.biUnion fun c => isAdmissibleUnitUniv Δ D E m f c ∪ subringSubringExt Δ D E c
  set FlipCondition : ℕ := ∏ i, coreInProof_2 i
  have hByIdentity_782 : (1 : ℝ) ≤ FlipCondition := by
    have : 1 ≤ FlipCondition := Finset.prod_induction _ (fun x => 1 ≤ x) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb)
      le_rfl fun i _ => hMc i
    exact_mod_cast this
  have hByIdentity_435 : ∀ i, (coreInProof_2 i : ℝ) ≤ FlipCondition := by
    intro i
    have : coreInProof_2 i ∣ FlipCondition := Finset.dvd_prod_of_mem coreInProof_2 (Finset.mem_univ i)
    exact_mod_cast Nat.le_of_dvd (by have := hByIdentity_782; exact_mod_cast (zero_lt_one.trans_le this)) this
  set Et : ℕ := ∑ i, polynomialEqMvPolynomial i
  have hSingleLeSumIdentity : ∀ i, polynomialEqMvPolynomial i ≤ Et := fun i => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hL0Impl : 0 ≤ Real.log FlipCondition := Real.log_nonneg hByIdentity_782
  refine ⟨D, U.card, mvPolynomialEqDet, G, G₀, S, Real.log FlipCondition + Et + m, hD, fun β => ⟨hIdealGtElim β, fun i => ?_⟩, ?_, ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨β, Finset.mem_univ _,
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩))
  · intro a ha
    simp only [univImage_48, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨β, ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩⟩) | ⟨a, -, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
    · exact inv_mem (IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩))
    · exact formalMultilinearSeries_3 β
    · exact inv_mem (formalMultilinearSeries_3 β)
    · exact hMfInProof_2 β i
    · exact inv_mem (hMfInProof_2 β i)
    · exact IntermediateField.algebraMap_mem _ a
  intro F _ _ z T hdec hG₀ hgood
  have memSupportIffCoeffSum : ∀ i, f i ∈ z.A := fun i => hG₀ _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem f (Finset.mem_univ i)))))
  have mf' : ∀ i, (f i)⁻¹ ∈ z.A := fun i => hG₀ _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun i => (f i)⁻¹) (Finset.mem_univ i)))))
  have depInProof_7 : ∀ β, ∀ a ∈ ({matrixDependent D (mvPolynomialEqDet β), (matrixDependent D (mvPolynomialEqDet β))⁻¹} ∪ Finset.univ.image (mvPolynomialEqDet β) ∪
      Finset.univ.image (fun i => (mvPolynomialEqDet β i)⁻¹) : Finset K), a ∈ z.A := fun β a ha =>
    hG₀ _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨β, Finset.mem_univ _, ha⟩)))
  have prodApply : ∀ β, matrixDependent D (mvPolynomialEqDet β) ∈ z.A := fun β => depInProof_7 β _ (by simp)
  have hLeSupRightIdentity_2 : ∀ β, (matrixDependent D (mvPolynomialEqDet β))⁻¹ ∈ z.A := fun β => depInProof_7 β _ (by simp)
  have mu : ∀ β i, mvPolynomialEqDet β i ∈ z.A := fun β i => depInProof_7 β _ (by simp)
  have mu' : ∀ β i, (mvPolynomialEqDet β i)⁻¹ ∈ z.A := fun β i => depInProof_7 β _ (by simp)
  have idealMvPowerSeries_4 : ∀ a ∈ S, algebraMap k K a ∈ z.A := fun a ha =>
    hG₀ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))
  have mG : ∀ c ∈ s, ∀ a ∈ isAdmissibleUnitUniv Δ D E m f c ∪ subringSubringExt Δ D E c, a ∈ G := fun c hc a ha =>
    Finset.mem_biUnion.2 ⟨c, hc, ha⟩
  have rEqZero : f 0 ≠ 0 := by
    intro h0
    apply hSLeUniv.2.1.1
    simp [existsSubalgebraAlgebraicIndependent, h0]
  set J : Fin U.card → F := fun β => z.val (matrixDependent D (mvPolynomialEqDet β)) with hJdef
  set sizeInProof_5 : Fin U.card → Fin p → F := fun β i => z.val (mvPolynomialEqDet β i) with sizeCard
  have hJne : ∀ β, J β ≠ 0 := fun β => valuationNeZero z (prodApply β) (hLeSupRightIdentity_2 β) (hIdealGtElim β)
  have hUne : ∀ β i, sizeInProof_5 β i ≠ 0 := fun β i => valuationNeZero z (mu β i) (mu' β i) (hMfInProof β i)
  have hMfDistinct : z.val (f 0) ≠ 0 := valuationNeZero z (memSupportIffCoeffSum 0) (mf' 0) rEqZero
  have : Nonempty (Fin U.card) := ⟨⟨0, Finset.card_pos.2 ⟨u₀, Finset.mem_insert_self _ _⟩⟩⟩
  choose aI haI using fun v : InfinitePlace F => Finite.exists_max fun β => v (J β)
  choose hbmaxFinitePlace hbmax using fun w : FinitePlace F => Finite.exists_max fun β => w (J β)
  have hna : ∀ w : FinitePlace F, IsNonarchimedean (w.1 : F → ℝ) := fun w x y => w.add_le x y
  choose valuationSubringInProof_14 hProdEqBy_2 using fun w : FinitePlace F => localFrameInProof K F z w.1 (hna w)
  choose padicIntDistinct valuationSubringInProof_130 valuationSubringInProof_129 valuationSubringInProof_128 using fun w => hs (valuationSubringInProof_14 w)
  have hIsAdmissibleEqHvalid : ∀ w, IsAdmissibleImpl Δ D E (padicIntDistinct w) := fun w => hvalid _ _ (valuationSubringInProof_128 w)
  set good : FinitePlace F → Prop :=
    fun w => (∀ c ∈ T, w c ≤ 1) ∧ ∀ a ∈ valueEqZero_23, w (z.val (algebraMap k K a)) = 1
  have hsome : ∀ w, good w → (fieldIdentity Δ (padicIntDistinct w)).isSome := by
    intro w hw
    by_contra hn
    obtain ⟨a, ha⟩ := fieldIdentityConst Δ (Option.not_isSome_iff_eq_none.1 hn)
    have hvImpl := hIsAdmissibleEqHvalid w
    have hmem : a ∈ valueEqZero_23 := Finset.mem_biUnion.2 ⟨padicIntDistinct w, Finset.mem_filter.2 ⟨valuationSubringInProof_130 w, hvImpl⟩, by
      rw [ha]; simp [constInProof_15]⟩
    rw [ha] at hvImpl
    have hB : algebraMap k K a ∈ subringSubringExt Δ D E (padicIntDistinct w) := by
      rw [ha]; simp [subringSubringExt, hvImpl, unitSmall]
    have h1 := (hProdEqBy_2 w _ (idealMvPowerSeries_4 a (hcSImpl a hmem))).2.1 (valuationSubringInProof_128 w _ hB)
    exact absurd (hw.2 a hmem) h1.ne
  set idealValuationSubring_2 : FinitePlace F → Fin U.card := fun w => if hg : good w then
    e ⟨(fieldIdentity Δ (padicIntDistinct w)).get (hsome w hg), hmemU _ (valuationSubringInProof_130 w) _ (hIsAdmissibleEqHvalid w) (Option.some_get _).symm⟩ else hbmaxFinitePlace w
    with mfInProof
  set AddSubgroupMatrixWIdentityData : FinitePlace F → ℝ := fun w => Real.log (w (J (idealValuationSubring_2 w))) -
    if ∃ i, w (sizeInProof_5 (idealValuationSubring_2 w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 with sizeLog_2
  have supportInProof_11 : AddSubgroupMatrixWIdentityData.support.Finite := by
    convert finitePlaceNeLog J sizeInProof_5 hJne hUne idealValuationSubring_2
  have hLogBound_93 : ∀ w : FinitePlace F, ¬ good w → Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
      ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) + ∑ c ∈ T, Real.posLog (w c) := by
    intro w hw
    have hS0 : 0 ≤ ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) :=
      Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
    have hT0Impl : 0 ≤ ∑ c ∈ T, Real.posLog (w c) := Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
    by_cases hT : ∀ c ∈ T, w c ≤ 1
    · have : ∃ a ∈ valueEqZero_23, w (z.val (algebraMap k K a)) ≠ 1 := by
        by_contra h
        push Not at h
        exact hw ⟨hT, h⟩
      obtain ⟨a, ha, hNeInProof⟩ := this
      rcases hNeInProof.lt_or_gt with hlt | hgt
      · have hA := idealMvPowerSeries_4 a (hcSImpl a ha)
        have hA' : (algebraMap k K a)⁻¹ ∈ z.A := by rw [← map_inv₀]; exact idealMvPowerSeries_4 _ (hLeTransIdentity_17 a ha)
        have hne0 : z.val (algebraMap k K a) ≠ 0 :=
          valuationNeZero z hA hA' ((map_ne_zero (algebraMap k K)).2 (hADistinct_5 a ha))
        have hgtImpl : 1 < w (z.val (algebraMap k K a⁻¹)) := by
          rw [map_inv₀, eqOrNeInvZeroEq z hA hA', map_inv₀]
          exact one_lt_inv₀ (FinitePlace.pos_iff.2 hne0) |>.2 hlt
        have h1 := logLePosLog w hgtImpl
        have h2 := Finset.single_le_sum (f := fun a => Real.posLog (w (z.val (algebraMap k K a))))
          (fun _ _ => Real.posLog_nonneg) (hLeTransIdentity_17 a ha)
        linarith
      · have h1 := logLePosLog w hgt
        have h2 := Finset.single_le_sum (f := fun a => Real.posLog (w (z.val (algebraMap k K a))))
          (fun _ _ => Real.posLog_nonneg) (hcSImpl a ha)
        linarith
    · push Not at hT
      obtain ⟨c, hc, hgt⟩ := hT
      have h1 := logLePosLog w hgt
      have h2 := Finset.single_le_sum (f := fun c => Real.posLog (w c)) (fun _ _ => Real.posLog_nonneg) hc
      linarith
  have hfin : ∀ w : FinitePlace F, Real.log (⨆ i, w (z.val (f i))) ≤ m * AddSubgroupMatrixWIdentityData w +
      (Et + m) * ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) + m * ∑ c ∈ T, Real.posLog (w c) := by
    intro w
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hS0 : 0 ≤ ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) :=
      Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
    have hT0Impl : 0 ≤ ∑ c ∈ T, Real.posLog (w c) := Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
    have rEPred_3 : (0 : ℝ) ≤ Et + m := by positivity
    by_cases hg : good w
    · set u := (fieldIdentity Δ (padicIntDistinct w)).get (hsome w hg) with hudef
      have hu : fieldIdentity Δ (padicIntDistinct w) = some u := (Option.some_get _).symm
      have hbIImpl : mvPolynomialEqDet (idealValuationSubring_2 w) = u := by simp [mfInProof, hg, cardInProof_150, hudef]
      have hA : ∀ a ∈ isAdmissibleUnitUniv Δ D E m f (padicIntDistinct w), a ∈ z.A ∧ w (z.val a) ≤ 1 := fun a ha =>
        oneBound_362 z (valuationSubringInProof_14 w) w.1 (hProdEqBy_2 w) (hdec a (mG _ (valuationSubringInProof_130 w) a (Finset.mem_union_left _ ha))) (valuationSubringInProof_129 w a ha)
      have hB : ∀ b ∈ subringSubringExt Δ D E (padicIntDistinct w), b ∈ z.A ∧ w (z.val b) < 1 := fun b hb =>
        oneStrictBound_99 z (valuationSubringInProof_14 w) w.1 (hProdEqBy_2 w) (hdec b (mG _ (valuationSubringInProof_130 w) b (Finset.mem_union_right _ hb))) (valuationSubringInProof_128 w b hb)
      have key := finitePlaceLeLog Δ D (E : Set K) m f z w (padicIntDistinct w) u (hIsAdmissibleEqHvalid w) hu hA hB memSupportIffCoeffSum hMfDistinct (hbIImpl ▸ prodApply (idealValuationSubring_2 w))
        (hbIImpl ▸ hLeSupRightIdentity_2 (idealValuationSubring_2 w)) (fun i => hbIImpl ▸ ⟨mu (idealValuationSubring_2 w) i, mu' (idealValuationSubring_2 w) i⟩) (hgood w hg.1)
      have hT : AddSubgroupMatrixWIdentityData w = Real.log (w (z.val (matrixDependent D u))) -
          if ∃ i, w (z.val (u i)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
        simp only [sizeLog_2, hJdef, sizeCard, hbIImpl]
      rw [hT]
      nlinarith
    · have hbIImpl : idealValuationSubring_2 w = hbmaxFinitePlace w := by simp [mfInProof, hg]
      set P := ∏ a ∈ S, max 1 (w (z.val (algebraMap k K a)))
      have hP1 : 1 ≤ P := oneLeMax_3 w.1 S _
      have hJ0Impl : 0 < w (J (hbmaxFinitePlace w)) := FinitePlace.pos_iff.2 (hJne _)
      have hb : ∀ i, 1 * w (z.val (f i)) ≤ P ^ Et * w (J (hbmaxFinitePlace w)) ^ m := by
        intro i
        have h := (coreMaxBound i F z (memSupportIffCoeffSum i) (mf' i) (fun β => pow_mem (prodApply β) m) (fun a ha => idealMvPowerSeries_4 a (hScSubsetS i ha)) w.1).2
          (hna w)
        have hsup : (⨆ β, w.1 (z.val (matrixDependent D (mvPolynomialEqDet β) ^ m))) ≤ w (J (hbmaxFinitePlace w)) ^ m := by
          refine ciSup_le fun β => ?_
          rw [valuationEqUnder z (prodApply β), map_pow]
          exact pow_le_pow_left₀ (apply_nonneg _ _) (hbmax w β) m
        have hPi : (∏ a ∈ Sc i, max 1 (w.1 (z.val (algebraMap k K a)))) ^ polynomialEqMvPolynomial i ≤ P ^ Et :=
          (pow_le_pow_left₀ (zero_le_one.trans (oneLeMax_3 w.1 _ _)) (maxBound_159 w.1 _ (hScSubsetS i))
            _).trans (pow_le_pow_right₀ hP1 (hSingleLeSumIdentity i))
        rw [one_mul]
        refine h.trans (mul_le_mul hPi hsup (Real.iSup_nonneg fun _ => apply_nonneg _ _) (by positivity))
      have key := logBound_116 w.1 (fun i => z.val (f i)) hMfDistinct one_pos (by positivity) hJ0Impl m hb
      have hLogLeS : Real.log P = ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) :=
        logEqPosLog w.1 S fun a => z.val (algebraMap k K a)
      rw [Real.log_one, sub_zero, Real.log_pow, hLogLeS] at key
      have hT : Real.log (w (J (hbmaxFinitePlace w))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ AddSubgroupMatrixWIdentityData w := by
        have h0 : 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
          (Real.log_pos (idealStrictBound w)).le
        simp only [sizeLog_2, hbIImpl]
        split_ifs <;> linarith
      have hN := hLogBound_93 w hg
      have e1 := mul_le_mul_of_nonneg_left hT hm0
      have e2 := mul_le_mul_of_nonneg_left hN hm0
      have keyImpl : Real.log (⨆ i, w (z.val (f i))) ≤
          Et * ∑ a ∈ S, Real.posLog (w (z.val (algebraMap k K a))) + m * Real.log (w (J (hbmaxFinitePlace w))) := key
      rw [mul_sub] at e1
      rw [mul_add] at e2
      have e3Impl := mul_nonneg hm0 hS0
      rw [add_mul]
      linarith
  have hinf : ∀ v : InfinitePlace F, Real.log (⨆ i, v (z.val (f i))) ≤ Real.log FlipCondition +
      Et * ∑ a ∈ S, Real.posLog (v (z.val (algebraMap k K a))) + m * Real.log (v (J (aI v))) := by
    intro v
    set P := ∏ a ∈ S, max 1 (v.1 (z.val (algebraMap k K a)))
    have hP1 : 1 ≤ P := oneLeMax_3 v.1 S _
    have hJ0Impl : 0 < v (J (aI v)) := v.pos_iff.2 (hJne _)
    have hb : ∀ i, 1 * v.1 (z.val (f i)) ≤ (FlipCondition * P ^ Et) * v (J (aI v)) ^ m := by
      intro i
      have h := (coreMaxBound i F z (memSupportIffCoeffSum i) (mf' i) (fun β => pow_mem (prodApply β) m) (fun a ha => idealMvPowerSeries_4 a (hScSubsetS i ha)) v.1).1
      have hsup : (⨆ β, v.1 (z.val (matrixDependent D (mvPolynomialEqDet β) ^ m))) ≤ v (J (aI v)) ^ m := by
        refine ciSup_le fun β => ?_
        rw [valuationEqUnder z (prodApply β), map_pow]
        exact pow_le_pow_left₀ (apply_nonneg _ _) (haI v β) m
      have hPi : (∏ a ∈ Sc i, max 1 (v.1 (z.val (algebraMap k K a)))) ^ polynomialEqMvPolynomial i ≤ P ^ Et :=
        (pow_le_pow_left₀ (zero_le_one.trans (oneLeMax_3 v.1 _ _)) (maxBound_159 v.1 _ (hScSubsetS i))
          _).trans (pow_le_pow_right₀ hP1 (hSingleLeSumIdentity i))
      rw [one_mul]
      refine h.trans (mul_le_mul (mul_le_mul (hByIdentity_435 i) hPi (by positivity) (by positivity)) hsup
        (Real.iSup_nonneg fun _ => apply_nonneg _ _) (by positivity))
    have key := logBound_116 v.1 (fun i => z.val (f i)) hMfDistinct one_pos (by positivity) hJ0Impl m hb
    have hLogLeS : Real.log P = ∑ a ∈ S, Real.posLog (v (z.val (algebraMap k K a))) :=
      logEqPosLog v.1 S fun a => z.val (algebraMap k K a)
    rw [Real.log_one, sub_zero, Real.log_mul (by positivity) (by positivity), Real.log_pow, hLogLeS] at key
    exact key
  have hfinalImpl := heightLeInfinitePlace (fun i => z.val (f i)) hMfDistinct (fun v => Real.log (v (J (aI v)))) AddSubgroupMatrixWIdentityData supportInProof_11 S
    (fun a => z.val (algebraMap k K a)) T (Real.log FlipCondition) Et m hL0Impl (Nat.cast_nonneg _) (Nat.cast_nonneg _) hinf hfin
  refine ⟨aI, idealValuationSubring_2, hfinalImpl.trans_eq ?_⟩
  simp only [infinitePlaceMult, sizeLog_2, hJdef, sizeCard]

end Arithmetic.BombieriLang
