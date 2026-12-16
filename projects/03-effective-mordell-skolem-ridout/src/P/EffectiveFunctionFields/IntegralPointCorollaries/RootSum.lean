module
public import P.EffectiveFunctionFields.IntegralPointCorollaries.HPowNeZeroEq
public import P.EffectiveFunctionFields.IntegralPointCorollaries.EncardBound
public import P.EffectiveFunctionFields.IntegralPointCorollaries.RootFacts

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial AbcStatement Arithmetic.V.EffectiveForm Corollaries.ModelValuationSubringFieldAdjoinData Corollaries.Curves

private theorem cardLeFinrank_27 (rootInProof : NumberFieldCondition_10) (idxInProof : NumberFieldCondition_22)
    (sum : ErrNumberFieldCondition_3) {G : ℕ → ℕ} (hG : ValuationCondition G) (facts : NumberFieldIntermediateField G) (fibre : CorollariesCondition_5 G)
    {F : Type} [Field F] [NumberField F] (a b c : F) (H : ℕ) (hc : c ≠ 0) (hCLeH : ht c ≤ H)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (s : Finset (F × F))
    (hs : ∀ p ∈ s, p ∈ goodPlaceIntegralPoints a b c ∧ p.1 * p.2 ≠ 0) :
    s.card ≤ finrank ℚ F * (corollariesIntegral_6 G (finrank ℚ F) H + 1) := by
  obtain ⟨HasDerivAtCondition, pderivInProof_11, hh⟩ := id rootInProof
  set d := finrank ℚ F with hd
  set L := corollariesIntegral_6 G d H with hL
  by_contra hlt
  push Not at hlt
  obtain ⟨P, hInjectiveEqBy_2, hPs, hMonotoneIdentity_2⟩ := injectiveMemMonotone (fun p : F × F => logHeightFinrank_2 a b p.1) s
  have hn : 0 < s.card := by omega
  have hPeq : ∀ i, (P i).2 ^ 2 = (P i).1 ^ 3 + a * (P i).1 + b := fun i => (hs _ (hPs i)).1.1
  have hPle : ∀ i j, i ≤ j → logHeightFinrank_2 a b (P i).1 ≤ logHeightFinrank_2 a b (P j).1 :=
    fun i j hij => hMonotoneIdentity_2 hij
  set u := (P ⟨0, hn⟩).1 / (P ⟨0, hn⟩).2 with starProjectionInProof
  have hu : u ≠ 0 := by
    have h0 := (hs _ (hPs ⟨0, hn⟩)).2
    exact div_ne_zero (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)
  set a' := u ^ 4 * a with idxInProof_5
  set b' := u ^ 6 * b with idxInProof_6
  have hMapZeroDistinct_4 : 4 * a' ^ 3 + 27 * b' ^ 2 ≠ 0 := by
    have : 4 * a' ^ 3 + 27 * b' ^ 2 = u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
    rw [this]
    exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  let Q : Fin s.card → F × F := fun i => (u ^ 2 * (P i).1, u ^ 3 * (P i).2)
  have hQeq : ∀ i, (Q i).2 ^ 2 = (Q i).1 ^ 3 + a' * (Q i).1 + b' := fun i => by
    simp only [Q, a', b']
    linear_combination u ^ 6 * hPeq i
  have hAevalEqZero_2 : ∀ i, logHeightFinrank_2 a' b' (Q i).1 = logHeightFinrank_2 a b (P i).1 := fun i =>
    (hh F a b _ _ (hPeq i) hΔ).2.2.1 u hu
  have hnn : ∀ z : F, 0 ≤ ht z := fun z => div_nonneg (zero_le_logHeight₁ z) (Nat.cast_nonneg _)
  have hBaseChangeIdentity_3 : ∀ W, logHeightFinrank_2 a b (P ⟨0, hn⟩).1 ≤ W → ht a' + ht b' ≤ 100 * (1 + W) := by
    intro W hW
    calc ht a' + ht b' ≤ 100 * (1 + logHeightFinrank_2 a b (P ⟨0, hn⟩).1) :=
          (idxInProof F a b _ _ (hPeq ⟨0, hn⟩) hΔ).2
      _ ≤ 100 * (1 + W) := by linarith
  have hIdxInProof : ∀ i W, logHeightFinrank_2 a b (P ⟨0, hn⟩).1 ≤ W → logHeightFinrank_2 a b (P i).1 ≤ W →
      ht (Q i).1 + ht (Q i).2 ≤ 10100 * (1 + W) := by
    intro i W h0 hi
    have h := (idxInProof F a' b' _ _ (hQeq i) hMapZeroDistinct_4).1
    rw [hAevalEqZero_2] at h
    have hm := hBaseChangeIdentity_3 W h0
    linarith
  let S : ℕ → Set F := fun i => {a', b', c} ∪ {z | ∃ j : Fin s.card, j.val < i ∧ (z = (Q j).1 ∨ z = (Q j).2)}
  let CutOutInWeightContainsSpecial : ℕ → IntermediateField ℚ F := fun i => IntermediateField.adjoin ℚ (S i)
  have hmono : Monotone CutOutInWeightContainsSpecial := by
    intro i i' hii'
    apply IntermediateField.adjoin.mono
    rintro z (hz | ⟨j, hj, hz⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨j, lt_of_lt_of_le hj hii', hz⟩
  obtain ⟨j, hj, hKeq⟩ := mulEqAdd_32 CutOutInWeightContainsSpecial hmono (L + 1)
  have h2 : j * (L + 1) + L + 1 = (j + 1) * (L + 1) := by ring
  have h1 : (j + 1) * (L + 1) ≤ d * (L + 1) := Nat.mul_le_mul_right _ hj
  set i₀ := j * (L + 1) with idxInProof_7
  have hi₀ : i₀ + L < s.card := by omega
  set K := CutOutInWeightContainsSpecial i₀ with derivInProof_4
  have hAevalIdentity_55 : ∀ i : Fin s.card, i.val ≤ i₀ + L → (Q i).1 ∈ K ∧ (Q i).2 ∈ K := by
    intro i hi
    have hlt : i.val < (j + 1) * (L + 1) := by omega
    have hm : (Q i).1 ∈ CutOutInWeightContainsSpecial ((j + 1) * (L + 1)) ∧ (Q i).2 ∈ CutOutInWeightContainsSpecial ((j + 1) * (L + 1)) :=
      ⟨IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, hlt, Or.inl rfl⟩),
        IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, hlt, Or.inr rfl⟩)⟩
    rw [← hKeq] at hm
    exact hm
  have hIntermediateFieldIdentity_17 : a' ∈ K := IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_insert _ _))
  have hIntermediateFieldIdentity_19 : b' ∈ K :=
    IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hcKImpl : c ∈ K :=
    IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  let hSubmoduleBound : K := ⟨a', hIntermediateFieldIdentity_17⟩
  let wittVector_5 : K := ⟨b', hIntermediateFieldIdentity_19⟩
  let toXInProof : K := ⟨c, hcKImpl⟩
  let idx : Fin (L + 1) → Fin s.card := fun k => ⟨i₀ + k.val, by have := k.isLt; omega⟩
  have hidx : ∀ k, (idx k).val ≤ i₀ + L := fun k => by have := k.isLt; simp only [idx]; omega
  let pt : Fin (L + 1) → K × K := fun k =>
    (⟨(Q (idx k)).1, (hAevalIdentity_55 _ (hidx k)).1⟩, ⟨(Q (idx k)).2, (hAevalIdentity_55 _ (hidx k)).2⟩)
  have hinj : Function.Injective pt := by
    intro k k' h
    simp only [pt, Prod.mk.injEq, Subtype.mk.injEq, Q] at h
    have e1 : (P (idx k)).1 = (P (idx k')).1 := mul_left_cancel₀ (pow_ne_zero 2 hu) h.1
    have e2 : (P (idx k)).2 = (P (idx k')).2 := mul_left_cancel₀ (pow_ne_zero 3 hu) h.2
    have := congrArg Fin.val (hInjectiveEqBy_2 (Prod.ext e1 e2))
    simp only [idx] at this
    exact Fin.ext (by omega)
  set W := logHeightFinrank_2 a b (P (idx 0)).1 with spaceInProof_39
  have hPolynomialGtAlgebraMap : 0 ≤ W := (hh F a b _ _ (hPeq (idx 0)) hΔ).1
  have hLeDefIdentity : logHeightFinrank_2 a b (P ⟨0, hn⟩).1 ≤ W := hPle _ _ (by simp [Fin.le_def, idx])
  have hIdxEqLeDef_2 : ∀ k, W ≤ logHeightFinrank_2 a b (P (idx k)).1 := fun k => hPle _ _ (by simp [Fin.le_def, idx])
  have htKImpl : ∀ z : K, ht z = ht (z : F) := fun z => (hPowNeZeroEq rootInProof (algebraMap K F) z).symm
  have hm := hBaseChangeIdentity_3 W hLeDefIdentity
  have hab : ht hSubmoduleBound + ht wittVector_5 ≤ 10100 * (1 + W) := by
    rw [htKImpl, htKImpl]
    change ht a' + ht b' ≤ _
    linarith
  have hCastRingHomIdentity : 4 * hSubmoduleBound ^ 3 + 27 * wittVector_5 ^ 2 ≠ 0 := by
    intro h
    apply hMapZeroDistinct_4
    have hnum (m : ℕ) [m.AtLeastTwo] : ((OfNat.ofNat m : K) : F) = OfNat.ofNat m :=
      map_ofNat (algebraMap K F) m
    have h' := congrArg (fun z : K => (z : F)) h
    push_cast at h'
    rw [hnum, hnum] at h'
    exact h'
  have hSubtypeDistinct_7 : toXInProof ≠ 0 := fun h => hc (congrArg Subtype.val h)
  have hToXIdentity_2 : ht toXInProof ≤ H := by rw [htKImpl]; exact hCLeH
  have key := encardBound_9 idxInProof sum hG facts fibre d H hSubmoduleBound wittVector_5 toXInProof (((↑) : K → F) ⁻¹' S i₀)
    (Set.range pt) W (Submodule.finrank_le K.toSubalgebra.toSubmodule) hSubtypeDistinct_7 hToXIdentity_2 hCastRingHomIdentity
    (intermediateFieldEqTop_7 (S i₀)) hPolynomialGtAlgebraMap ?_ hab ?_
  · rw [hinj.encard_range] at key
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at key
    norm_cast at key
    omega
  ·
    intro z hz
    rw [htKImpl]
    have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
    rcases hz with hz | ⟨i, hi, hz | hz⟩
    · rcases hz with hz | hz | hz <;> rw [hz]
      · linarith [hnn b']
      · linarith [hnn a']
      · linarith
    · have hq := hIdxInProof i W hLeDefIdentity (hPle _ _ (by simp [Fin.le_def, idx]; omega))
      rw [hz]
      linarith [hnn (Q i).2]
    · have hq := hIdxInProof i W hLeDefIdentity (hPle _ _ (by simp [Fin.le_def, idx]; omega))
      rw [hz]
      linarith [hnn (Q i).1]
  ·
    rintro _ ⟨k, rfl⟩
    have hFractionRingIdentity : (pt k).2 ^ 2 = (pt k).1 ^ 3 + hSubmoduleBound * (pt k).1 + wittVector_5 := by
      apply Subtype.ext
      simpa [pt, hSubmoduleBound, wittVector_5] using hQeq (idx k)
    refine ⟨hFractionRingIdentity, ?_, fun w h6Impl algebraMapInProof_149 ha hb tableInProof_17 => ?_⟩
    · have hw := (hh K hSubmoduleBound wittVector_5 _ _ hFractionRingIdentity hCastRingHomIdentity).2.2.2.2 F (algebraMap K F)
      rw [← hw]
      change W ≤ logHeightFinrank_2 a' b' (Q (idx k)).1
      rw [hAevalEqZero_2]
      exact hIdxEqLeDef_2 k
    · exact oneBound_120 K (hs _ (hPs (idx k))).1.2 (a' := hSubmoduleBound) (b' := wittVector_5) (c' := toXInProof)
        (x' := (pt k).1) rfl rfl rfl rfl w h6Impl algebraMapInProof_149 ha hb tableInProof_17

theorem rootSum : LiftCondition_218 := by
  intro rootInProof idxInProof sum G G' hGG' facts fibre F _ _ a b c H hc hCLeH hΔ
  set L := corollariesIntegral_6 G (finrank ℚ F) H with hL
  have hsub : goodPlaceIntegralPoints a b c ⊆ {p ∈ goodPlaceIntegralPoints a b c | p.1 * p.2 ≠ 0} ∪
      {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ p.1 * p.2 = 0} := by
    intro p hp
    by_cases h : p.1 * p.2 = 0
    · exact Or.inr ⟨hp.1, h⟩
    · exact Or.inl ⟨hp, h⟩
  have hmainImpl : {p ∈ goodPlaceIntegralPoints a b c | p.1 * p.2 ≠ 0}.encard ≤ (finrank ℚ F * (L + 1) : ℕ) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨t, htsImpl, htc⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
    have htf : t.Finite := Set.finite_of_encard_eq_coe htc
    have hcard : htf.toFinset.card ≤ finrank ℚ F * (L + 1) := cardLeFinrank_27 rootInProof idxInProof sum hGG'.1 facts fibre a b c H hc hCLeH hΔ htf.toFinset
      (fun p hp => htsImpl ((Set.Finite.mem_toFinset htf).mp hp))
    have he : t.encard = (htf.toFinset.card : ℕ∞) := htf.encard_eq_coe_toFinset_card
    rw [htc] at he
    norm_cast at he
    omega
  calc (goodPlaceIntegralPoints a b c).encard
      ≤ ({p ∈ goodPlaceIntegralPoints a b c | p.1 * p.2 ≠ 0} ∪
          {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ p.1 * p.2 = 0}).encard := Set.encard_mono hsub
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ (finrank ℚ F * (L + 1) : ℕ) + 5 := add_le_add hmainImpl (encardBound_4 a b)
    _ = ((finrank ℚ F * (L + 1) + 5 : ℕ) : ℕ∞) := by push_cast; ring
    _ ≤ (G' (finrank ℚ F + H) : ℕ∞) := Nat.cast_le.mpr (addBound_386 hGG' _ H)

end Corollaries.Integral
