import P.ArithmeticHyperbolicity.SpecializationHeights.ArithmeticCondition
import P.ArithmeticHyperbolicity.BirationalValuations.HbaseCharZero
import P.ArithmeticHyperbolicity.BirationalValuations.GMemO
import P.ArithmeticHyperbolicity.BirationalValuations.IsAlgebraic

namespace Arithmetic.BombieriLang.IsAlgebraicOfIsAlgebraicBotMapTheory

open Arithmetic.V Arithmetic.V.SchemeSetting IsTranscendenceBasisMapAddTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem intermediateFieldAdjoinInductionEq {p : ℕ} (τ : Fin p → K) (D D' : Derivation k K K)
    (h : ∀ i, D (τ i) = D' (τ i)) {y : K} (hy : y ∈ IntermediateField.adjoin k (Set.range τ)) : D y = D' y := by
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
  | algebraMap x => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, Derivation.leibniz, hx, hy]
  | inv x _ hx => rw [Derivation.leibniz_inv, Derivation.leibniz_inv, hx]

theorem isTranscendenceBasisGtIntermediate {p : ℕ} (τ : Fin p → K) (hτ : AlgebraicIndependent k τ) :
    IsTranscendenceBasis k fun i =>
      (⟨τ i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ : IntermediateField.adjoin k (Set.range τ)) := by
  set E := IntermediateField.adjoin k (Set.range τ)
  let τ' : Fin p → E := fun i => ⟨τ i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have ind : AlgebraicIndependent k τ' := AlgebraicIndependent.of_comp E.val hτ
  refine ind.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun y => ?_⟩
  obtain ⟨y, hy⟩ := y
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact isAlgebraic_algebraMap (⟨τ' i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin k (Set.range τ'))
  | algebraMap x => exact isAlgebraic_algebraMap (algebraMap k (Algebra.adjoin k (Set.range τ')) x)
  | add x y _ _ hx hy => exact hx.add hy
  | inv x _ h => exact h.inv
  | mul x y _ _ hx hy => exact hx.mul hy

theorem algebraicIndependentIsAlgebraic (hLF : IsLocalRingValuationSubringCondition) (hVolumeBound : PrimeCharPCondition_17) [CharZero k] {Y : Model k K}
    (Δ : ModelCountSizeEqnData Y) {p m : ℕ} (τ : Fin p → K) (f : Fin (p + 1) → K) (hF : Δ.IndependentRatiosValuationSubring m τ f) :
    AlgebraicIndependent k τ ∧ ∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range τ)) (f i) := by
  obtain ⟨hp, ⟨h0, g, hg, hgf⟩, hreg⟩ := hF
  replace h0 : existsSubalgebraAlgebraicIndependent k m τ (f 0) ≠ 0 := h0
  replace hgf : ∀ i : Fin p, existsSubalgebraAlgebraicIndependent k m τ (f i.succ) = g i • existsSubalgebraAlgebraicIndependent k m τ (f 0) := hgf
  set W : PluriForm k K p m := PiTensorProduct.tprod K fun _ => wedgeD k p τ with hW
  have hpowImpl : ∀ y, existsSubalgebraAlgebraicIndependent k m τ y = y • W := fun _ => rfl
  have hPolynomialGtAlgebraMap : W ≠ 0 := fun h => h0 (by rw [hpowImpl, h, smul_zero])
  have rEqZero : f 0 ≠ 0 := fun h => h0 (by rw [hpowImpl, h, zero_smul])
  have hfsImpl : ∀ i : Fin p, f i.succ = g i * f 0 := by
    intro i
    have h := hgf i
    rw [hpowImpl, hpowImpl, smul_smul, ← sub_eq_zero, ← sub_smul] at h
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hPolynomialGtAlgebraMap)
  have hSuccIdentity_4 : ∀ i : Fin p, g i = f i.succ / f 0 := fun i => by
    rw [hfsImpl i, mul_div_cancel_right₀ _ rEqZero]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · exfalso
    subst hm
    have halImpl : ∀ i, f i ∈ algebraicClosure k K := by
      intro i
      have h := isAlgebraicInProof_21 (⊥ : IntermediateField k K) (f i) fun O hO =>
        gMemO Δ τ (f i) O
          (hreg i O fun a => hO _ (IntermediateField.algebraMap_mem _ a))
      exact mem_algebraicClosure_iff.mpr (Subalgebra.isAlgebraic_of_isAlgebraic_bot h)
    have h1 : g ⟨0, hp⟩ ∈ algebraicClosure k K := by
      rw [hSuccIdentity_4]
      exact div_mem (halImpl _) (halImpl _)
    exact hg.transcendental _ (mem_algebraicClosure_iff.mp h1)
  have hτ : AlgebraicIndependent k τ := by
    refine (hVolumeBound k K p).1 τ fun h => hPolynomialGtAlgebraMap ?_
    rw [hW]
    exact MultilinearMap.map_coord_zero _ (⟨0, hm⟩ : Fin m) h
  exact ⟨hτ, fun i => isAlgebraicInProof_21 _ (f i) fun O hO =>
    gMemO_2 hLF hVolumeBound Δ τ hτ (f i) O
      (fun a => hO _ (IntermediateField.algebraMap_mem _ a)) hO
      (hreg i O fun a => hO _ (IntermediateField.algebraMap_mem _ a))⟩

end Arithmetic.BombieriLang.IsAlgebraicOfIsAlgebraicBotMapTheory

namespace Arithmetic.BombieriLang

open Arithmetic.V Arithmetic.V.SchemeSetting ToRatAlgHomProdDivDistribTheory IsAlgebraicOfIsAlgebraicBotMapTheory

theorem intermediateFieldAdjoin_11 : ArithmeticCondition_598 := by
  intro hLF hVolumeBound k K _ _ _ _ Y Δ p m τ f hSLeUniv
  classical
  obtain ⟨hτ, hf⟩ := algebraicIndependentIsAlgebraic hLF hVolumeBound Δ τ f hSLeUniv
  set E := IntermediateField.adjoin k (Set.range τ) with hBallIdentity_2
  let τ' : Fin p → E := fun i => ⟨τ i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have hτ' : IsTranscendenceBasis k τ' := isTranscendenceBasisGtIntermediate τ hτ
  obtain ⟨-, D₀, -, hFactorialIdentity, -, -⟩ := hLF k K ⊤ E p τ' ∅ (fun _ => ValuationSubring.mem_top _) hτ'
  have hComapMembership : ∀ a i, D₀ a (τ i) = if a = i then 1 else 0 := hFactorialIdentity
  refine ⟨hτ, hf, D₀, hComapMembership, fun O hValuationIdentity_9 => ?_⟩
  choose t c z lab hlab hc heq using fun i => hSLeUniv.2.2 i O hValuationIdentity_9
  let T : Finset K := Finset.univ.biUnion fun i =>
    Finset.univ.image fun q : Fin (t i) × Fin m × Fin p => z i q.1 q.2.1 q.2.2
  have hT : ∀ i a e j, z i a e j ∈ T := fun i a e j =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨(a, e, j), Finset.mem_univ _, rfl⟩⟩
  obtain ⟨u, D, algebraMapRatFunc_6, hKaehlerDifferentialIdentity, hJ0Impl, hJImpl⟩ := hLF k K O E p τ' T hValuationIdentity_9 hτ'
  have hWeight_3 : ∀ a i, D a (τ i) = if a = i then 1 else 0 := hKaehlerDifferentialIdentity
  have hJeq : matrixDependent D₀ u = matrixDependent D u := by
    unfold matrixDependent
    congr 1
    ext a i
    simp only [Matrix.of_apply]
    rw [intermediateFieldAdjoinInductionEq τ (D₀ a) (D a) (fun i => by rw [hComapMembership, hWeight_3]) (algebraMapRatFunc_6 i)]
  set J := matrixDependent D u with hJdef
  have hIntermediateFieldIdentity_11 : ∀ i, u i ∈ IntermediateField.adjoin k (Set.range τ ∪ Set.range f) := fun i =>
    IntermediateField.adjoin.mono k _ _ Set.subset_union_left (algebraMapRatFunc_6 i)
  obtain ⟨-, logHeightLeFinrank⟩ := hVolumeBound k K p
  obtain ⟨ev, logHeightLeFinrank⟩ := logHeightLeFinrank m D
  have hf' : ∀ i, f i / J ^ m = ∑ a, c i a * ∏ e, (matrixDependent D (z i a e) / J) := fun i => by
    rw [fEqMatrixDependent D ev logHeightLeFinrank τ hWeight_3 (f i) (c i) (z i) (heq i), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_div_assoc]
  have hJvImpl : O.valuation J ≠ 0 := (map_ne_zero _).2 hJ0Impl
  have hz1Impl : ∀ i a e j, O.valuation (z i a e j) ^ (lab i a e j).elim 0 Δ.weight ≤ 1 := fun i a e j => by
    have := hlab i a e j
    cases hl : lab i a e j with
    | none => simp
    | some jjImpl =>
      rw [hl] at this
      rcases this with h | ⟨hw, -⟩
      · exact pow_le_one' (valuationLeOne_24 Δ O hValuationIdentity_9 h) _
      · simp [hw]
  have hq1Impl : ∀ i a e, O.valuation (matrixDependent D (z i a e) / J) ≤ 1 := fun i a e => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 hJvImpl)]
    exact (hJImpl _ fun j => hT i a e j).1
  have hValuationLab : ∀ i a e, (∏ j, O.valuation (z i a e j) ^ (lab i a e j).elim 0 Δ.weight) *
      O.valuation (matrixDependent D (z i a e) / J) ^ Δ.level ≤ 1 := fun i a e =>
    mul_le_one' (Finset.prod_le_one fun j _ => hz1Impl i a e j) (pow_le_one' (hq1Impl i a e) _)
  refine ⟨u, ?_⟩
  rw [hJeq]
  by_cases hunit : ∀ i, O.valuation (u i) = 1
  ·
    obtain ⟨y, rfl, hy0, hy⟩ := ptsLeEval O Δ.valuePos_15 c z (fun i a e j => (lab i a e j).elim 0 Δ.weight)
      (fun i a e => matrixDependent D (z i a e) / J) hc (· = 1) 1 one_ne_zero rfl
      fun i a e => ⟨1, rfl, by simpa using hValuationLab i a e⟩
    refine ⟨1, hIntermediateFieldIdentity_11, hJ0Impl, one_ne_zero, fun i => ?_, Or.inl ⟨hunit, rfl⟩⟩
    rw [hf']
    exact hy i
  · push Not at hunit
    obtain ⟨i₀, hi₀⟩ := hunit
    have hu0 : u i₀ ≠ 0 := fun h0 => hJ0Impl (Matrix.det_eq_zero_of_column_eq_zero i₀ fun a => by simp [h0])
    obtain ⟨x₀, hNeZeroOfMemUnitSphereDistinct, hx₀⟩ : ∃ x₀ : K, x₀ ≠ 0 ∧ O.valuation x₀ < 1 := by
      rcases lt_or_gt_of_ne hi₀ with hlt | hgt
      · exact ⟨u i₀, hu0, hlt⟩
      · refine ⟨(u i₀)⁻¹, inv_ne_zero hu0, ?_⟩
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ hgt
    let ValuationCondition : K → Prop := fun y => ∃ x, O.valuation x < 1 ∧
      (y = x ^ Δ.level ∨ ∃ j, Δ.GroundMvPolynomialMonicDownData O j x ∧ y = x ^ Δ.weight j)
    have mulLeAdd : ∀ i a e, ∃ y, ValuationCondition y ∧ (∏ j, O.valuation (z i a e j) ^ (lab i a e j).elim 0 Δ.weight) *
        O.valuation (matrixDependent D (z i a e) / J) ^ Δ.level ≤ O.valuation y := by
      intro i a e
      by_cases hex : ∃ j, O.valuation (z i a e j) ≠ 1
      ·
        obtain ⟨j, hj⟩ := hex
        have hlj := hlab i a e j
        cases hl : lab i a e j with
        | none => rw [hl] at hlj; exact absurd hlj hj
        | some jjImpl =>
          rw [hl] at hlj
          obtain hlj | ⟨hw, x, hx, hx1⟩ := hlj
          swap
          · exact ⟨x ^ Δ.weight jjImpl, ⟨x, hx1, Or.inr ⟨jjImpl, hx, rfl⟩⟩, by simpa [hw] using hValuationLab i a e⟩
          replace hj := lt_of_le_of_ne (valuationLeOne_24 Δ O hValuationIdentity_9 hlj) hj
          refine ⟨z i a e j ^ Δ.weight jjImpl, ⟨z i a e j, hj, Or.inr ⟨jjImpl, hlj, rfl⟩⟩, ?_⟩
          calc _ ≤ (∏ j', O.valuation (z i a e j') ^ (lab i a e j').elim 0 Δ.weight) * 1 :=
                mul_le_mul_right (pow_le_one' (hq1Impl i a e) _) _
            _ ≤ O.valuation (z i a e j) ^ (lab i a e j).elim 0 Δ.weight := by
                rw [mul_one]
                exact prodBound_25 _ (fun j' => hz1Impl i a e j') j
            _ = O.valuation (z i a e j ^ Δ.weight jjImpl) := by rw [hl, map_pow]; rfl
      ·
        push Not at hex
        have hu1 : ∀ j, O.valuation (z i a e j) = 1 := hex
        have hlt : O.valuation (matrixDependent D (z i a e) / J) < 1 := by
          rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 hJvImpl)]
          exact (hJImpl _ fun j => hT i a e j).2 ⟨i₀, hi₀⟩ hu1
        refine ⟨(matrixDependent D (z i a e) / J) ^ Δ.level, ⟨_, hlt, Or.inl rfl⟩, ?_⟩
        simp [hu1, map_pow]
    obtain ⟨y, hPowEqAeval, hy0, hy⟩ := ptsLeEval O Δ.valuePos_15 c z (fun i a e j => (lab i a e j).elim 0 Δ.weight)
      (fun i a e => matrixDependent D (z i a e) / J) hc ValuationCondition (x₀ ^ Δ.level) (pow_ne_zero _ hNeZeroOfMemUnitSphereDistinct)
      ⟨x₀, hx₀, Or.inl rfl⟩ mulLeAdd
    refine ⟨y, hIntermediateFieldIdentity_11, hJ0Impl, hy0, fun i => ?_, Or.inr hPowEqAeval⟩
    rw [hf']
    exact hy i

end Arithmetic.BombieriLang
