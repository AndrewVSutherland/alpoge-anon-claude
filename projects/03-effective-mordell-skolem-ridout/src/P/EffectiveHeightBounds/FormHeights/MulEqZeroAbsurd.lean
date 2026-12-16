module
public import P.EffectiveHeightBounds.FormHeights.AlgebraMap3
public import P.EffectiveHeightBounds.FormHeights.UnfoldLogNonneg

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem formHeightEqZero (hH : NumberFieldFormHeightCondition_3) : formHeight ![(1 : K)] = 0 := by
  have h := (hH K).2.1 (1 : K) 2 one_ne_zero
  have h2 : |((2 : ℤ) : ℝ)| = 2 := by norm_num
  rw [one_zpow, h2] at h
  linarith

private theorem formHeightEqZero_3 (hH : NumberFieldFormHeightCondition_3) : formHeight ![(-1 : K)] = 0 := by
  have h := (hH K).2.1 (-1 : K) 2 (neg_ne_zero.mpr one_ne_zero)
  have e : (-1 : K) ^ (2 : ℤ) = 1 := by norm_num
  have h2 : |((2 : ℤ) : ℝ)| = 2 := by norm_num
  rw [e, h2, formHeightEqZero hH] at h
  linarith

private theorem formHeightIdentity_4 (hH : NumberFieldFormHeightCondition_3) {a : K} (ha : a ≠ 0) : formHeight ![a⁻¹] = formHeight ![a] := by
  have h := (hH K).2.1 a (-1) ha
  have h1 : |((-1 : ℤ) : ℝ)| = 1 := by norm_num
  rw [zpow_neg_one, h1, one_mul] at h
  exact h

private theorem formHeightBound_7 (hH : NumberFieldFormHeightCondition_3) (a : K) {b : K} (hb : b ≠ 0) :
    formHeight ![a / b] ≤ formHeight ![a] + formHeight ![b] := by
  rw [div_eq_mul_inv, ← formHeightIdentity_4 hH hb]
  exact (hH K).1 a b⁻¹

private theorem formHeightZpowNeZero (hH : NumberFieldFormHeightCondition_3) {ci cjImpl bi bjImpl : K} (k : ℤ) (hci : ci ≠ 0)
    (hcj : cjImpl ≠ 0) (hbiImpl : bi ≠ 0) (hbj : bjImpl ≠ 0) :
    |(k : ℝ)| * formHeight ![bi / bjImpl] ≤ formHeight ![ci * bi ^ k / (cjImpl * bjImpl ^ k)] + formHeight ![ci] + formHeight ![cjImpl] := by
  have h1 : bjImpl ^ k ≠ 0 := zpow_ne_zero k hbj
  have h2 : cjImpl * bjImpl ^ k * ci ≠ 0 := mul_ne_zero (mul_ne_zero hcj h1) hci
  have hq : (bi / bjImpl) ^ k = ci * bi ^ k / (cjImpl * bjImpl ^ k) * (cjImpl / ci) := by
    rw [div_zpow, div_mul_div_comm, div_eq_div_iff h1 h2]
    ring
  rw [← (hH K).2.1 (bi / bjImpl) k (div_ne_zero hbiImpl hbj), hq]
  have h3 := (hH K).1 (ci * bi ^ k / (cjImpl * bjImpl ^ k)) (cjImpl / ci)
  have h4 := formHeightBound_7 hH cjImpl hci
  linarith

private theorem sumBound_232 {α ι : Type} [Fintype ι] (U : α → ℝ) (f : ι → α → ℝ)
    (hf : ∀ q, (Function.support (f q)).Finite)
    (hU : Function.support U ⊆ ⋃ q, Function.support (f q))
    (hptImpl : ∀ v, U v ≤ ∑ q, f q v) : ∑ᶠ v, U v ≤ ∑ q, ∑ᶠ v, f q v := by
  classical
  let S : Finset α := Finset.univ.biUnion fun q => (hf q).toFinset
  have hfSImpl : ∀ q, Function.support (f q) ⊆ (S : Set α) := fun q v hvImpl =>
    Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, (hf q).mem_toFinset.mpr hvImpl⟩)
  have hUS : Function.support U ⊆ (S : Set α) := by
    intro v hvImpl
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp (hU hvImpl)
    exact hfSImpl q hq
  rw [finsum_eq_sum_of_support_subset U hUS]
  calc ∑ v ∈ S, U v ≤ ∑ v ∈ S, ∑ q, f q v := Finset.sum_le_sum fun v _ => hptImpl v
    _ = ∑ q, ∑ v ∈ S, f q v := Finset.sum_comm
    _ = ∑ q, ∑ᶠ v, f q v :=
        Finset.sum_congr rfl fun q _ => (finsum_eq_sum_of_support_subset (f q) (hfSImpl q)).symm

private theorem formHeightBound_9 (hH : NumberFieldFormHeightCondition_3) {n : ℕ} (x : Fin (n + 1) → K) {ι : Type} [Fintype ι]
    (g : ι → K) (hg : ∀ q, g q ≠ 0)
    (hcov : ∀ v : FinitePlace K, (∃ i j, v (x i) ≠ v (x j)) → ∃ q, v (g q) ≠ 1) :
    logRadical x ≤ ∑ q, 2 * formHeight ![g q] := by
  have hL0Impl : ∀ v : FinitePlace K, 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
    fun v => Real.log_natCast_nonneg _
  have hd0Impl : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
  have hq : ∀ q, (∑ᶠ v : FinitePlace K, if v (g q) ≠ 1 then
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) / (Module.finrank ℚ K : ℝ) ≤
      2 * formHeight ![g q] := fun q => (hH K).2.2.2.2 (g q) (hg q)
  have hP0 : ∀ (q : ι) (v : FinitePlace K), 0 ≤ (if v (g q) ≠ 1 then
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) := by
    intro q v
    by_cases h : v (g q) ≠ 1
    · rw [ite_eq_left h]; exact hL0Impl v
    · rw [ite_eq_right h]
  unfold logRadical
  refine le_trans (div_le_div_of_nonneg_right (sumBound_232 _
    (fun q (v : FinitePlace K) => if v (g q) ≠ 1 then
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) ?_ ?_ ?_) hd0Impl) ?_
  · intro q
    have hfin : (Function.mulSupport fun v : FinitePlace K => v (g q)).Finite :=
      FinitePlace.hasFiniteMulSupport (hg q)
    refine hfin.subset ?_
    intro v hvImpl
    rw [Function.mem_support] at hvImpl
    rw [Function.mem_mulSupport]
    intro h1
    exact hvImpl (by simp [h1])
  · intro v hvImpl
    rw [Function.mem_support] at hvImpl
    by_cases hex : ∃ i j, v (x i) ≠ v (x j)
    · rw [ite_eq_left hex] at hvImpl
      obtain ⟨q, hq1Impl⟩ := hcov v hex
      refine Set.mem_iUnion.mpr ⟨q, ?_⟩
      rw [Function.mem_support]
      rw [ite_eq_left hq1Impl]
      exact hvImpl
    · rw [ite_eq_right hex] at hvImpl
      exact absurd rfl hvImpl
  · intro v
    by_cases hex : ∃ i j, v (x i) ≠ v (x j)
    · rw [ite_eq_left hex]
      obtain ⟨q, hq1Impl⟩ := hcov v hex
      calc Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
          = (if v (g q) ≠ 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) :=
            (ite_eq_left hq1Impl).symm
        _ ≤ ∑ q, (if v (g q) ≠ 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) :=
            Finset.single_le_sum (f := fun q => if v (g q) ≠ 1 then
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0)
              (fun q _ => hP0 q v) (Finset.mem_univ q)
    · rw [ite_eq_right hex]
      exact Finset.sum_nonneg fun q _ => hP0 q v
  · rw [Finset.sum_div]
    exact Finset.sum_le_sum fun q _ => hq q

theorem mulEqZeroAbsurd {A : ℕ → ℕ → ℕ → ℕ} (hN : ManyTermAbcWith A) (hM : CardCondition_42)
    (hH : NumberFieldFormHeightCondition_3) : NumberFieldFinrankCondition_163 A := by
  intro K _ _ d hd m c β k hβ hc hsum
  set y : Fin m → K := fun l => c l * β l ^ k with hy
  have hy0 : y ≠ 0 := by
    intro h
    apply hc
    funext l
    have h1 : c l * β l ^ k = 0 := congrFun h l
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact h2
    · exact absurd h2 (zpow_ne_zero k (hβ l))
  obtain ⟨I, hI2, hIneImpl, hInfinitePlaceBound, hHfinCompExistsMinImage⟩ := hM K m y hsum hy0
  have hCIdentity_3 : ∀ l ∈ I, c l ≠ 0 := fun l hl h0 =>
    hIneImpl l hl (show c l * β l ^ k = 0 by rw [h0, zero_mul])
  have hF0 : ∀ a : K, 0 ≤ formHeight ![a] := fun a => formHeightNonneg _
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := logNonneg
  have hT0Impl : 0 ≤ ∑ l, (formHeight ![c l] + formHeight ![β l]) :=
    Finset.sum_nonneg fun l _ => add_nonneg (hF0 _) (hF0 _)
  have hMatrixNonneg_3 : 0 ≤ (rangeSup A m d : ℝ) * (1 + Real.log |(discr K : ℝ)|) := by positivity
  have hm1 : (1 : ℝ) ≤ 2 * ((m : ℝ) ^ 2 + 2) := by nlinarith [sq_nonneg (m : ℝ)]
  have pairInProof_27 : ∀ i j, i ≠ j → formHeight ![c i] + formHeight ![c j] ≤ ∑ l, (formHeight ![c l] + formHeight ![β l]) := by
    intro i j hij
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l => formHeight ![c l] + formHeight ![β l])
      (Finset.subset_univ {i, j}) (fun l _ _ => add_nonneg (hF0 (c l)) (hF0 (β l)))
    rw [Finset.sum_pair hij] at h
    have := hF0 (β i)
    have := hF0 (β j)
    linarith
  rcases Nat.lt_or_ge I.card 3 with h3 | h3
  ·
    obtain ⟨i, j, hij, hIeq⟩ := Finset.card_eq_two.mp (by omega : I.card = 2)
    have hi : i ∈ I := by rw [hIeq]; exact Finset.mem_insert_self i {j}
    have hj : j ∈ I := by rw [hIeq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
    refine ⟨i, j, hij, hCIdentity_3 i hi, hCIdentity_3 j hj, ?_⟩
    have hk : |(k : ℝ)| * formHeight ![β i / β j] ≤ formHeight ![y i / y j] + formHeight ![c i] + formHeight ![c j] :=
      formHeightZpowNeZero hH k (hCIdentity_3 i hi) (hCIdentity_3 j hj) (hβ i) (hβ j)
    have hs : y i + y j = 0 := by
      have h := hInfinitePlaceBound
      rw [hIeq, Finset.sum_pair hij] at h
      exact h
    have hyqImpl : y i / y j = -1 := by
      rw [eq_neg_of_add_eq_zero_left hs, neg_div, div_self (hIneImpl j hj)]
    rw [hyqImpl, formHeightEqZero_3 hH] at hk
    have hT : ∑ l, (formHeight ![c l] + formHeight ![β l]) ≤
        2 * ((m : ℝ) ^ 2 + 2) * ∑ l, (formHeight ![c l] + formHeight ![β l]) :=
      le_mul_of_one_le_left hT0Impl hm1
    have := pairInProof_27 i j hij
    linarith
  ·
    obtain ⟨n, hn⟩ : ∃ n, I.card = n + 1 := ⟨I.card - 1, by omega⟩
    have hn2 : 2 ≤ n := by omega
    have hIm : I.card ≤ m := by
      have h := Finset.card_le_univ I
      rwa [Fintype.card_fin] at h
    have hnm : n < m := by omega
    let e : Fin (n + 1) ≃ I := (I.equivFinOfCardEq hn).symm
    let ι : Fin (n + 1) → Fin m := fun a => (e a : Fin m)
    have hInjectiveEqIsFractionRing : Function.Injective ι := fun a b h => e.injective (Subtype.ext h)
    have hMaximalIdeal : ∀ a, ι a ∈ I := fun a => (e a).2
    have hFieldEqPow : ∀ f : Fin m → K, ∑ a, f (ι a) = ∑ l ∈ I, f l := fun f =>
      (Equiv.sum_comp e (fun i : I => f i)).trans (Finset.sum_coe_sort I f)
    have hMinEqCard : ∀ f : Fin m → ℝ, ∑ a, f (ι a) = ∑ l ∈ I, f l := fun f =>
      (Equiv.sum_comp e (fun i : I => f i)).trans (Finset.sum_coe_sort I f)
    let x : Fin (n + 1) → K := fun a => y (ι a)
    have hxsum : ∑ a, x a = 0 := (hFieldEqPow y).trans hInfinitePlaceBound
    have hSumDistinct : NoVanishingSubsum x := by
      intro J hJImpl formallyUnramifiedInProof_5
      have hsJImpl : ∑ a ∈ J, x a = ∑ l ∈ J.image ι, y l :=
        (Finset.sum_image (f := y) (s := J) (g := ι) hInjectiveEqIsFractionRing.injOn).symm
      rw [hsJImpl]
      apply hHfinCompExistsMinImage
      · rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro l hl
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hl
          exact hMaximalIdeal a
        · intro hEqImpl
          apply formallyUnramifiedInProof_5
          ext a
          simp only [Finset.mem_univ, iff_true]
          have ha : ι a ∈ J.image ι := by rw [hEqImpl]; exact hMaximalIdeal a
          obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp ha
          exact hInjectiveEqIsFractionRing hba ▸ hb
      · exact hJImpl.image ι
    have hBN := hN n d 0 hn2 K hd x hxsum hSumDistinct
    have h01Impl : (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) = 1 := by norm_num
    rw [h01Impl] at hBN
    have hg : ∀ q, (Sum.elim (fun a => c (ι a)) (fun a => β (ι a)) q : K) ≠ 0 := by
      rintro (a | a)
      · exact hCIdentity_3 _ (hMaximalIdeal a)
      · exact hβ _
    have hcov : ∀ v : FinitePlace K, (∃ a b, v (x a) ≠ v (x b)) →
        ∃ q, v (Sum.elim (fun a => c (ι a)) (fun a => β (ι a)) q) ≠ 1 := by
      rintro v ⟨a, b, hab⟩
      by_contra hno
      push Not at hno
      have h1 : ∀ a, v (x a) = 1 := by
        intro a
        have hc1 : v (c (ι a)) = 1 := hno (Sum.inl a)
        have hb1 : v (β (ι a)) = 1 := hno (Sum.inr a)
        show v (c (ι a) * β (ι a) ^ k) = 1
        rw [map_mul, map_zpow₀, hc1, hb1, one_zpow, one_mul]
      exact hab (by rw [h1 a, h1 b])
    have hN1 : logRadical x ≤ 2 * ∑ l ∈ I, (formHeight ![c l] + formHeight ![β l]) := by
      refine (formHeightBound_9 hH x _ hg hcov).trans (le_of_eq ?_)
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
      exact congrArg (2 * ·) (hMinEqCard fun l => formHeight ![c l] + formHeight ![β l])
    have adicAbvInProof : ∑ l ∈ I, (formHeight ![c l] + formHeight ![β l]) ≤ ∑ l, (formHeight ![c l] + formHeight ![β l]) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
        (fun l _ _ => add_nonneg (hF0 (c l)) (hF0 (β l)))
    let a0 : Fin (n + 1) := ⟨0, by omega⟩
    let a1 : Fin (n + 1) := ⟨1, by omega⟩
    have ha01 : a0 ≠ a1 := fun h => absurd (congrArg Fin.val h) (by simp [a0, a1])
    have hij : ι a0 ≠ ι a1 := fun h => ha01 (hInjectiveEqIsFractionRing h)
    refine ⟨ι a0, ι a1, hij, hCIdentity_3 _ (hMaximalIdeal a0), hCIdentity_3 _ (hMaximalIdeal a1), ?_⟩
    have hk : |(k : ℝ)| * formHeight ![β (ι a0) / β (ι a1)] ≤
        formHeight ![x a0 / x a1] + formHeight ![c (ι a0)] + formHeight ![c (ι a1)] :=
      formHeightZpowNeZero hH k (hCIdentity_3 _ (hMaximalIdeal a0)) (hCIdentity_3 _ (hMaximalIdeal a1)) (hβ _) (hβ _)
    have hyx : formHeight ![x a0 / x a1] ≤ affineHeight x := (hH K).2.2.2.1 (n + 1) x a0 a1 (hIneImpl _ (hMaximalIdeal a1))
    have hA : (A n d 0 : ℝ) ≤ rangeSup A m d := by
      have h : A n d 0 ≤ rangeSup A m d :=
        Finset.le_sup (f := fun n => A n d 0) (Finset.mem_range.mpr hnm)
      exact_mod_cast h
    have hC : (n.choose 2 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have h : n.choose 2 ≤ m ^ 2 := by
        rw [Nat.choose_two_right, sq]
        calc n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
          _ ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
      exact_mod_cast h
    have hD1 : 0 ≤ 1 + Real.log |(discr K : ℝ)| := by linarith
    have h6Impl : (A n d 0 : ℝ) * (1 + Real.log |(discr K : ℝ)|) ≤
        (rangeSup A m d : ℝ) * (1 + Real.log |(discr K : ℝ)|) := mul_le_mul_of_nonneg_right hA hD1
    have hcomapImpl : (0 : ℝ) ≤ (n.choose 2 : ℝ) + 1 := by positivity
    have h7 : ((n.choose 2 : ℝ) + 1) * logRadical x ≤
        ((n.choose 2 : ℝ) + 1) * (2 * ∑ l, (formHeight ![c l] + formHeight ![β l])) :=
      mul_le_mul_of_nonneg_left (hN1.trans (by linarith)) hcomapImpl
    have h8Impl : 0 ≤ (2 * ((m : ℝ) ^ 2 + 2) - 2 * ((n.choose 2 : ℝ) + 1) - 1) *
        ∑ l, (formHeight ![c l] + formHeight ![β l]) := mul_nonneg (by linarith) hT0Impl
    have := pairInProof_27 _ _ hij
    nlinarith

end Arithmetic.Roth.Subspace
