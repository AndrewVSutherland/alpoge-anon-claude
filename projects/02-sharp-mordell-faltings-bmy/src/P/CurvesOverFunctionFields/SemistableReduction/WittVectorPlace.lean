import P.CurvesOverFunctionFields.SemistableReduction.Subring

noncomputable section

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

section redInProof_22

variable {L K : Type} [Field L] [Field K] [Algebra L K] [IrreducibleSubmoduleCondition L K]

def wittVectorPlace_2 (n : ℕ) (y : K) : EqnLocallyOpensToBaseData L K :=
  EqnLocallyOpensToBaseData.wittVector_11 fun P : PlaceImpl L K => -((n : ℤ) * min 0 (P.valuationIdentity y))

theorem minIdentity_20 (hC : CardInjectiveSupportMonomialPrimes) {y : K} (hy : y ≠ 0) (n : ℕ) (P : PlaceImpl L K) :
    wittVectorPlace_2 n y P = -((n : ℤ) * min 0 (P.valuationIdentity y)) := by
  unfold wittVectorPlace_2
  refine EqnLocallyOpensToBaseData.wittVectorIdentity_3 _ ((hC.ratFunc_4 L K y hy).subset fun Q hQ => ?_) P
  rw [Function.mem_support] at hQ
  intro h0
  apply hQ
  simp [h0]

theorem placeIff_12 (hC : CardInjectiveSupportMonomialPrimes) {y : K} (hy : y ≠ 0) (n : ℕ) (q : K) :
    q ∈ pImpl L (wittVectorPlace_2 n y) ↔ ∀ P : PlaceImpl L K, P.oneLeFinrank ((n : ℤ) * min 0 (P.valuationIdentity y)) q := by
  rw [hC.placeCondition L K]
  simp only [minIdentity_20 hC hy, neg_neg]

theorem supportSubsetToFinset (hC : CardInjectiveSupportMonomialPrimes) {y : K} (hy : y ≠ 0) :
    (evalLePow L y).support ⊆ (hC.ratFunc_4 L K y hy).toFinset := by
  intro P hP
  rw [Finsupp.mem_support_iff, valuationIdentityIdentity_4 hC.ratFunc_4 hy] at hP
  rw [Set.Finite.mem_toFinset]
  exact hP

theorem mulIdentity_993 (hC : CardInjectiveSupportMonomialPrimes) {y : K} (hy : y ≠ 0) (n : ℕ) :
    (wittVectorPlace_2 n y : EqnLocallyOpensToBaseData L K).asIdealEqP = n * (evalLePow L y).sumMax := by
  have hE : (wittVectorPlace_2 n y : EqnLocallyOpensToBaseData L K).support ⊆ (hC.ratFunc_4 L K y hy).toFinset := by
    intro P hP
    rw [Finsupp.mem_support_iff, minIdentity_20 hC hy] at hP
    rw [Set.Finite.mem_toFinset]
    intro h0
    apply hP
    simp [h0]
  unfold EqnLocallyOpensToBaseData.asIdealEqP EqnLocallyOpensToBaseData.sumMax
  rw [Finsupp.sum_of_support_subset _ hE _ (fun _ _ => rfl),
    Finsupp.sum_of_support_subset _ (supportSubsetToFinset hC hy) _ (fun _ _ => by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [minIdentity_20 hC hy, valuationIdentityIdentity_4 hC.ratFunc_4 hy]
  rcases le_total (P.valuationIdentity y) 0 with h | h
  · rw [min_eq_right h, max_eq_right (by omega)]
    ring
  · rw [min_eq_left h, max_eq_left (by omega)]
    ring

theorem valuationIdentityStrictBound_4 (hC : CardInjectiveSupportMonomialPrimes) {y : K} (hy : ∀ l : L, y ≠ algebraMap L K l) :
    ∃ Q : PlaceImpl L K, Q.valuationIdentity y < 0 ∧ 1 ≤ (evalLePow L y).sumMax := by
  have hy0 : y ≠ 0 := by simpa using hy 0
  obtain ⟨Q, hQ⟩ := existsFinsuppSingle hC hy
  have hQ' : Q.valuationIdentity y < 0 := by
    have h := (not_or.1 hQ).2
    omega
  refine ⟨Q, hQ', ?_⟩
  unfold EqnLocallyOpensToBaseData.sumMax
  rw [Finsupp.sum_of_support_subset _ (supportSubsetToFinset hC hy0) _ (fun _ _ => by simp)]
  have hAevalNePoint : Q ∈ (hC.ratFunc_4 L K y hy0).toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ne_of_lt hQ'
  calc (1 : ℤ) ≤ max 0 (-(evalLePow L y Q)) := by
        rw [valuationIdentityIdentity_4 hC.ratFunc_4 hy0]
        exact le_max_of_le_right (by omega)
    _ ≤ _ := Finset.single_le_sum (f := fun P => max 0 (-(evalLePow L y P))) (fun P _ => le_max_left _ _) hAevalNePoint

theorem subGePlace (hC : CardInjectiveSupportMonomialPrimes) {y : K} (hy : ∀ l : L, y ≠ algebraMap L K l)
    (T : Finset (PlaceImpl L K)) (hT : ∀ P ∈ T, P.oneLeFinrank 0 y) (h : PlaceImpl L K → K) (hh : ∀ P : PlaceImpl L K, P.oneLeFinrank 0 (h P)) :
    ∃ f : K, ∃ m : ℕ, (∀ P ∈ T, P.oneLeFinrank 1 (f - h P)) ∧
      ∀ n ≥ m, ∀ P : PlaceImpl L K, P.oneLeFinrank ((n : ℤ) * min 0 (P.valuationIdentity y)) f := by
  obtain ⟨Q, hQ, -⟩ := valuationIdentityStrictBound_4 hC hy
  have hLogLePow_11 : Q ∉ T := fun hm => by
    rcases hT Q hm with h0 | h0
    · exact (hy 0) (by simp [h0])
    · omega
  obtain ⟨f, hf1, hf2⟩ := hC.placeCondition_3 L K T Q h (fun _ => 1) hLogLePow_11
  refine ⟨f, (-(Q.valuationIdentity f)).toNat, hf1, fun n hn P => ?_⟩
  have hminImpl : (n : ℤ) * min 0 (P.valuationIdentity y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
  by_cases hPQ : P = Q
  · rw [hPQ]
    rcases eq_or_ne f 0 with h0 | h0
    · exact Or.inl h0
    · right
      have h1 : min 0 (Q.valuationIdentity y) ≤ -1 := min_le_of_right_le (by omega)
      have h2 : (n : ℤ) * min 0 (Q.valuationIdentity y) ≤ (n : ℤ) * (-1) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : (-(Q.valuationIdentity f)).toNat ≤ n := hn
      omega
  · by_cases hPdimT : P ∈ T
    · have h1 : P.oneLeFinrank 1 (f - h P) := hf1 P hPdimT
      have h2 : P.oneLeFinrank 0 f := by
        have e : f = (f - h P) + h P := by ring
        rw [e]
        exact hC.addValuationWithTop L K P 0 _ _ (P.leTransInProof (by norm_num) h1) (hh P)
      exact P.leTransInProof hminImpl h2
    · exact P.leTransInProof hminImpl (hf2 P hPdimT hPQ)

theorem addIdentity_1151 (hC : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl L K) {a a' : K} (ha : P.oneLeFinrank 0 a) (ha' : P.oneLeFinrank 0 a') :
    P.val (a + a') = P.val a + P.val a' :=
  P.addNePadicValRat hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 ha ha'

theorem mulIdentity_1046 (hC : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl L K) {a : K} (ha : P.oneLeFinrank 0 a) (c : L) :
    P.val (c • a) = c * P.val a := by
  rw [Algebra.smul_def, P.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (P.algebraMapInProof_4 hC.ratFunc c) ha,
    P.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2]

end redInProof_22

theorem haveIPos : ModelConditionCondition_12 := by
  intro hC hIMembership hLF hRK extInProof_5 hDE hRD mDifferentiableAt
  intro L Ω F _ _ _ _ _ _ b S V hb hV
  intro f B π hf hB
  haveI := S.pos
  have hK : V.SchemeBranchSmoothCurveIntegralData b := hRK L Ω F b S V hb hV
  have hCK : V.AlgebraMapSubringSelfOffDiagData b f := extInProof_5 L Ω F b S V hb hV f hf
  have hgf : ∀ i, ContinuousOnPtsCondition b (V.v i) f := fun i => (hf (V.v i)).2 ⟨i, rfl⟩
  have hvf : ∀ i, V.v i f = 1 := fun i => ((hIMembership L Ω F b hb (V.v i) f).2 (hgf i)).1
  have hnc : ∀ i (l : L), V.red i f ≠ algebraMap L (S.K i) l := fun i => ((hK.algebraicIndependentIdentity i f).1 (hgf i)).2
  have rEqZero : f ≠ 0 := by
    intro h
    exact hCK.tNeAlgebraMap 0 (by simp [h])
  have hfi : GroundBasisCondition b V.v f⁻¹ := by
    intro w
    constructor
    · intro hw
      have h := ((hIMembership L Ω F b hb w f⁻¹).2 hw).2.1
      rw [inv_inv] at h
      exact (hf w).1 h
    · rintro ⟨i, rfl⟩
      exact ((hIMembership L Ω F b hb (V.v i) f).2 (hgf i)).2.1
  have hHomogeneousIdentity_3 : V.AlgebraMapSubringSelfOffDiagData b f⁻¹ := extInProof_5 L Ω F b S V hb hV f⁻¹ hfi
  have hviImpl : ∀ i, V.v i f⁻¹ = 1 := fun i => by rw [map_inv₀, hvf i, inv_one]
  have hRedIdentity_8 : ∀ β ∈ B, β.2.oneLeFinrank 0 (V.red β.1 f) ∧ (π β).2.oneLeFinrank 0 (V.red (π β).1 f) ∧ π β ∉ B :=
    fun β hβ => ⟨(hB β hβ).1.1, (hB β hβ).1.2.1, (hB β hβ).2⟩
  obtain ⟨n₀, hn₀⟩ := mDifferentiableAt L S (fun i => V.red i f) B π hnc hRedIdentity_8
  have hkeyImpl : ∀ (n : ℕ) (a : F), a ∈ pImpl Ω (wittVectorPlace_2 n f) → (∀ i, V.v i a ≤ 1) →
      a ∈ V.A Ω f ∧ ∀ β : S.endInProof, β.2.oneLeFinrank ((n : ℤ) * min 0 (β.2.valuationIdentity (V.red β.1 f))) (V.red β.1 a) := by
    intro n a ha hva
    have ha' := (placeIff_12 hC rEqZero n a).1 ha
    have hA : a ∈ V.A Ω f := by
      refine ⟨fun x hx => ?_, hva⟩
      rcases hx with h | h
      · exact absurd h rEqZero
      · have h' := ha' x
        rwa [min_eq_left h, mul_zero] at h'
    refine ⟨hA, fun β => ?_⟩
    have hminImpl : (n : ℤ) * min 0 (β.2.valuationIdentity (V.red β.1 f)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
    by_cases hr : V.CoeffEvalCondition f β
    · exact β.2.leTransInProof hminImpl (hCK.reg a hA β hr)
    · have hr' := not_or.1 hr
      have hRedIffValuation : V.red β.1 f ≠ 0 := hr'.1
      have hneg : β.2.valuationIdentity (V.red β.1 f) < 0 := by
        have h := hr'.2
        omega
      have hmem : a * f⁻¹ ^ n ∈ V.A Ω f⁻¹ := by
        refine ⟨fun x hx => ?_, fun i => ?_⟩
        · rcases eq_or_ne a 0 with h0 | h0
          · left
            simp [h0]
          · right
            have hxf : x.valuationIdentity f ≤ 0 := by
              rcases hx with h | h
              · exact absurd (inv_eq_zero.1 h) rEqZero
              · rw [x.orderIdentity hC.unfoldVAdd rEqZero] at h
                omega
            have hxa := ha' x
            rw [min_eq_right hxf] at hxa
            rcases hxa with h | h
            · exact absurd h h0
            · rw [hC.unfoldVAdd Ω F x a _ h0 (pow_ne_zero _ (inv_ne_zero rEqZero)),
                x.orderIdentity_3 hC.unfoldVAdd (inv_ne_zero rEqZero), x.orderIdentity hC.unfoldVAdd rEqZero]
              linarith
        · rw [map_mul, map_pow, hviImpl i, one_pow, mul_one]
          exact hva i
      have hIdealEqBy_3 : V.CoeffEvalCondition f⁻¹ β := by
        unfold ValuationRedRedData.CoeffEvalCondition
        rw [hK.inv β.1 f (hvf β.1)]
        right
        rw [β.2.orderIdentity hC.unfoldVAdd hRedIffValuation]
        omega
      have h1 := hHomogeneousIdentity_3.reg _ hmem β hIdealEqBy_3
      unfold ValuationRedRedData.CoeffEvalCondition at h1
      rw [hV.polynomialIdentityIdentity β.1 a _ (hva β.1) (by rw [map_pow, hviImpl, one_pow]),
        hK.pow β.1 _ n (le_of_eq (hviImpl β.1)), hK.inv β.1 f (hvf β.1)] at h1
      rcases eq_or_ne (V.red β.1 a) 0 with h0 | h0
      · exact Or.inl h0
      · right
        rcases h1 with h | h
        · exact absurd h (mul_ne_zero h0 (pow_ne_zero _ (inv_ne_zero hRedIffValuation)))
        · rw [hC.unfoldVAdd L (S.K β.1) β.2 _ _ h0 (pow_ne_zero _ (inv_ne_zero hRedIffValuation)),
            β.2.orderIdentity_3 hC.unfoldVAdd (inv_ne_zero hRedIffValuation), β.2.orderIdentity hC.unfoldVAdd hRedIffValuation] at h
          rw [min_eq_right hneg.le]
          linarith
  have hd := hDE L Ω F b S V hb hV f hf
  have hOneEqBy : ∀ n : ℕ, PeriodPairMatrixPrimData b (univSup_5 V.v) (pImpl Ω (wittVectorPlace_2 n f)) := fun n =>
    hLF L Ω F b hb f S.ι V.v (hC.sumMax Ω F f hCK.tNeAlgebraMap).1 hf _ (hC.ratFunc_5 Ω F _)
  obtain ⟨_, _, hd1Impl⟩ := valuationIdentityStrictBound_4 hC hCK.tNeAlgebraMap
  have hW : ∀ n : ℕ, 2 * genusImpl Ω F ≤ n →
      (finrank Ω (pImpl Ω (wittVectorPlace_2 n f)) : ℤ) = n * (evalLePow Ω f).sumMax + 1 - genusImpl Ω F := by
    intro n hn
    have hg' : (2 * genusImpl Ω F : ℤ) ≤ n := by exact_mod_cast hn
    have hn0Impl : (0 : ℤ) ≤ n := by positivity
    rw [hC.ratFunc_10 Ω F _ (by rw [mulIdentity_993 hC rEqZero]; nlinarith), mulIdentity_993 hC rEqZero]
  have hmainImpl : ∀ n : ℕ, n₀ ≤ n → ∃ U : Submodule L (∀ i, S.K i), Module.Finite L U ∧
      (∀ q, q ∈ U ↔ (∀ β : S.endInProof, β.2.oneLeFinrank (n * min 0 (β.2.valuationIdentity (V.red β.1 f))) (q β.1)) ∧
        ∀ β ∈ B, β.2.val (q β.1) = (π β).2.val (q (π β).1)) ∧
      (finrank L U + B.card + ∑ i, genusImpl L (S.K i) : ℤ) = n * ∑ i, (evalLePow L (V.red i f)).sumMax + S.n ∧
      finrank Ω (pImpl Ω (wittVectorPlace_2 n f)) ≤ finrank L U ∧
      (finrank L U ≤ finrank Ω (pImpl Ω (wittVectorPlace_2 n f)) → ∀ y ∈ U, ∃ a ∈ pImpl Ω (wittVectorPlace_2 n f),
        ∀ i, V.v i a ≤ 1 ∧ V.red i a = y i) := by
    intro n hn
    obtain ⟨U, hUf, measurableSetInProof_34, hUdImpl⟩ := hn₀ n hn
    have hmapImpl : ∀ a ∈ pImpl Ω (wittVectorPlace_2 n f), (∀ i, V.v i a ≤ 1) → (fun i => V.red i a) ∈ U := by
      intro a ha hva
      obtain ⟨hA, fMembership⟩ := hkeyImpl n a ha hva
      exact (measurableSetInProof_34 _).2 ⟨fMembership, fun β hβ => (hB β hβ).1.2.2 a hA⟩
    exact ⟨U, hUf, measurableSetInProof_34, hUdImpl, hRD L Ω F b S V hb hV _ U (hOneEqBy n) hUf hmapImpl⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨U, -, -, hUdImpl, hle, -⟩ := hmainImpl (n₀ + 2 * genusImpl Ω F) (Nat.le_add_right _ _)
    have h1 := hW (n₀ + 2 * genusImpl Ω F) (Nat.le_add_left _ _)
    have h2 : (finrank Ω (pImpl Ω (wittVectorPlace_2 (n₀ + 2 * genusImpl Ω F) f)) : ℤ) ≤ finrank L U := by
      exact_mod_cast hle
    rw [hd] at h1
    have h3 : ((∑ i, genusImpl L (S.K i) + B.card + 1 : ℕ) : ℤ) ≤ ((genusImpl Ω F + S.n : ℕ) : ℤ) := by
      push_cast at hUdImpl h1 ⊢
      linarith
    exact_mod_cast h3
  · intro hgeImpl q hq1Impl hq2Impl
    have hZImpl : ∀ i, {P : PlaceImpl L (S.K i) | P.valuationIdentity (V.red i f) ≠ 0}.Finite := fun i =>
      hC.ratFunc_4 L (S.K i) _ (fun h => hnc i 0 (by simp [h]))
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ∑ i, ∑ P ∈ (hZImpl i).toFinset, (-(P.valuationIdentity (q i))).toNat := ⟨_, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = n₀ + 2 * genusImpl Ω F + N := ⟨_, rfl⟩
    obtain ⟨U, -, measurableSetInProof_34, hUdImpl, -, carrierInProof_18⟩ := hmainImpl n (by omega)
    have hLogLeU : q ∈ U := by
      refine (measurableSetInProof_34 q).2 ⟨fun β => ?_, hq2Impl⟩
      have hminImpl : (n : ℤ) * min 0 (β.2.valuationIdentity (V.red β.1 f)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
      by_cases hr : V.CoeffEvalCondition f β
      · exact β.2.leTransInProof hminImpl (hq1Impl β hr)
      · have hr' := not_or.1 hr
        have hneg : β.2.valuationIdentity (V.red β.1 f) < 0 := by
          have h := hr'.2
          omega
        rcases eq_or_ne (q β.1) 0 with h0 | h0
        · exact Or.inl h0
        · right
          have hAddLeZ : β.2 ∈ (hZImpl β.1).toFinset := by
            rw [Set.Finite.mem_toFinset]
            exact ne_of_lt hneg
          have hle : (-(β.2.valuationIdentity (q β.1))).toNat ≤ N := by
            rw [hN]
            exact le_trans (Finset.single_le_sum (f := fun P => (-(P.valuationIdentity (q β.1))).toNat)
              (fun _ _ => Nat.zero_le _) hAddLeZ)
              (Finset.single_le_sum (f := fun i => ∑ P ∈ (hZImpl i).toFinset, (-(P.valuationIdentity (q i))).toNat)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ β.1))
          have h1 : min 0 (β.2.valuationIdentity (V.red β.1 f)) ≤ -1 := min_le_of_right_le (by omega)
          have h2 : (n : ℤ) * min 0 (β.2.valuationIdentity (V.red β.1 f)) ≤ (n : ℤ) * (-1) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          have h3 : N ≤ n := by omega
          omega
    have hle : finrank L U ≤ finrank Ω (pImpl Ω (wittVectorPlace_2 n f)) := by
      have h1 := hW n (by omega)
      rw [hd] at h1
      have hAlgebraMapEqNotLt : ((genusImpl Ω F + S.n : ℕ) : ℤ) ≤ ((∑ i, genusImpl L (S.K i) + B.card + 1 : ℕ) : ℤ) := by
        exact_mod_cast hgeImpl
      have h4 : (finrank L U : ℤ) ≤ finrank Ω (pImpl Ω (wittVectorPlace_2 n f)) := by
        push_cast at hAlgebraMapEqNotLt hUdImpl h1
        linarith
      exact_mod_cast h4
    obtain ⟨a, ha, hred⟩ := carrierInProof_18 hle q hLogLeU
    exact ⟨a, (hkeyImpl n a ha fun i => (hred i).1).1, fun i => (hred i).2⟩

end Arithmetic.FunctionFieldCurves.NodalReduction
