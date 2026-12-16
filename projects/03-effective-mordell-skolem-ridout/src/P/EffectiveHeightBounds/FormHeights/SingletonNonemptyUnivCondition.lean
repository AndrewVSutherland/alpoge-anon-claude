module
public import P.EffectiveHeightBounds.FormHeights.ArithmeticRoth
public import P.EffectiveHeightBounds.FormHeights.AddDivDivLeDivOfNonnegRight
public import P.EffectiveHeightBounds.FormHeights.LeCiSupOfLeCons
public import P.EffectiveHeightBounds.FormHeights.FinrankFinrankPos

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem oneIdentity_439 (w : InfinitePlace K) : w (-1) = 1 := by
  rw [← w.norm_embedding_eq, map_neg, map_one, norm_neg, norm_one]

private theorem oneIdentity_489 (v : FinitePlace K) : v (-1) = 1 := by
  rw [map_neg_eq_map, map_one]

private theorem sumEqZero_41 {n : ℕ} (a x : Fin n → K) (h : ∑ i, a i * x i = 1) :
    ∑ j, consInProof_6 a x j = 0 := by
  rw [Fin.sum_univ_succ]
  simp [consInProof_6, h]

private theorem univCondition_5 {n : ℕ} (a x : Fin n → K) (h : ∑ i, a i * x i = 1)
    (hI : ∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, a i * x i ≠ 0) :
    NoVanishingSubsum (consInProof_6 a x) := by
  classical
  have tail : ∀ J : Finset (Fin (n + 1)), J.Nonempty → (0 : Fin (n + 1)) ∉ J →
      ∑ j ∈ J, consInProof_6 a x j ≠ 0 := by
    intro J hJImpl h0
    have hinj : Set.InjOn Fin.succ (Fin.succ ⁻¹' (J : Set (Fin (n + 1)))) :=
      (Fin.succ_injective n).injOn
    rw [← Finset.sum_preimage Fin.succ J hinj (consInProof_6 a x)
      (fun j hj hr => absurd (Set.mem_range.2 (Fin.exists_succ_eq.2 fun h' => h0 (h' ▸ hj))) hr)]
    simp only [consInProof_6, Fin.cons_succ]
    apply hI
    obtain ⟨j, hj⟩ := hJImpl
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 fun h' : j = 0 => h0 (h' ▸ hj)
    exact ⟨i, Finset.mem_preimage.2 hj⟩
  intro I hI0 hSupportMonomialIdentity
  by_cases h0 : (0 : Fin (n + 1)) ∈ I
  · have hc : (Iᶜ).Nonempty := Finset.nonempty_iff_ne_empty.2 fun he => hSupportMonomialIdentity ((Finset.compl_eq_empty_iff I).1 he)
    have hc0 : (0 : Fin (n + 1)) ∉ Iᶜ := by simpa [Finset.mem_compl] using h0
    have hs : ∑ j ∈ I, consInProof_6 a x j + ∑ j ∈ Iᶜ, consInProof_6 a x j = 0 := by
      rw [Finset.sum_add_sum_compl]
      exact sumEqZero_41 a x h
    intro hzeroImpl
    rw [hzeroImpl, zero_add] at hs
    exact tail _ hc hc0 hs
  · exact tail I hI0 h0

private theorem affineHeightCons {n : ℕ} (a : Fin n → K) :
    affineHeight (Fin.cons (-1) a : Fin (n + 1) → K) = affineHeight (Fin.cons 1 a : Fin (n + 1) → K) := by
  have hw : ∀ w : InfinitePlace K,
      infiniteNorm w (Fin.cons (-1) a : Fin (n + 1) → K) = infiniteNorm w (Fin.cons 1 a : Fin (n + 1) → K) := by
    intro w
    unfold infiniteNorm
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [oneIdentity_439]
    · simp
  have hvImpl : ∀ v : FinitePlace K,
      finiteNorm v (Fin.cons (-1) a : Fin (n + 1) → K) = finiteNorm v (Fin.cons 1 a : Fin (n + 1) → K) := by
    intro v
    unfold finiteNorm
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [oneIdentity_489]
    · simp
  simp only [affineHeight, relativeLogHeight, hw, hvImpl]

private theorem formHeightLeAffineHeight {n : ℕ} (a x : Fin n → K) (ha : ∀ i, a i ≠ 0) :
    formHeight x ≤ affineHeight (consInProof_6 a x) + n * formHeight a := by
  have ha' : ∀ i, (Fin.cons (-1) a : Fin (n + 1) → K) i ≠ 0 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using ha j
  have h := (finrankFinrankPos_16 K n (Fin.cons (-1) a) (Fin.cons 1 x) ha').2
  have e : (fun i => (Fin.cons (-1) a : Fin (n + 1) → K) i * (Fin.cons 1 x : Fin (n + 1) → K) i) =
      consInProof_6 a x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [consInProof_6]
  rw [e, affineHeightCons] at h
  exact h

private theorem gBound_7 {P : Prop} [Decidable P] {N G : ℝ} (hG : P → N ≤ G) (hG0Impl : 0 ≤ G) :
    (if P then N else 0) ≤ G := by
  split_ifs with h
  exacts [hG h, hG0Impl]

private theorem logBound_525 {n : ℕ} (T : Finset (FinitePlace K)) (a x : Fin n → K)
    (hx : ∀ i, FinitePlaceCondition T (x i)) (ha : ∀ i, a i ≠ 0) :
    logRadical (consInProof_6 a x) ≤ Real.log (idealAbsNorm T) / (Module.finrank ℚ K : ℝ) + 2 * n * formHeight a := by
  classical
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  let N : FinitePlace K → ℝ := fun v => Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have inlInr : ∀ v, 0 ≤ N v := fun v => Real.log_natCast_nonneg _
  let dualNumberModel : FinitePlace K → ℝ := fun v => if v ∈ T then N v else 0
  let g : Fin n → FinitePlace K → ℝ := fun i v => if v (a i) ≠ 1 then N v else 0
  have hg0 : ∀ i v, 0 ≤ g i v := fun i v => by
    dsimp only [g]
    split_ifs
    exacts [inlInr v, le_rfl]
  have hT0Impl : ∀ v, 0 ≤ dualNumberModel v := fun v => by
    dsimp only [dualNumberModel]
    split_ifs
    exacts [inlInr v, le_rfl]
  have hG0Impl : ∀ v, 0 ≤ dualNumberModel v + ∑ i, g i v := fun v =>
    add_nonneg (hT0Impl v) (Finset.sum_nonneg fun i _ => hg0 i v)
  have hgs : ∀ i, Function.HasFiniteSupport (g i) := by
    intro i
    have hS : (Function.mulSupport fun v : FinitePlace K => v (a i)).Finite :=
      FinitePlace.hasFiniteMulSupport (ha i)
    refine hS.subset fun v hvImpl => ?_
    by_contra h
    simp only [Function.mem_mulSupport, ne_eq, not_not] at h
    exact hvImpl (by simp [g, h])
  have hTs : Function.HasFiniteSupport dualNumberModel := by
    refine T.finite_toSet.subset fun v hvImpl => ?_
    by_contra h
    have h' : v ∉ T := fun hm => h (Finset.mem_coe.2 hm)
    exact hvImpl (by simp [dualNumberModel, h'])
  have hHasFiniteSupportIdentity_2 : Function.HasFiniteSupport fun v => ∑ i, g i v :=
    Function.HasFiniteSupport.sum (fun i => hgs i) Finset.univ
  have hMvPolynomialEqZero : Function.HasFiniteSupport fun v => dualNumberModel v + ∑ i, g i v := hTs.add hHasFiniteSupportIdentity_2
  have key : ∀ v : FinitePlace K, (∃ i j, v (consInProof_6 a x i) ≠ v (consInProof_6 a x j)) →
      N v ≤ dualNumberModel v + ∑ i, g i v := by
    intro v hNeInProof
    by_cases hT : v ∈ T
    · have e : dualNumberModel v = N v := if_pos hT
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hg0 i v
      linarith
    · have hex : ∃ i, v (a i) ≠ 1 := by
        by_contra hallImpl
        push_neg at hallImpl
        obtain ⟨i, j, hij⟩ := hNeInProof
        have h1 : ∀ k, v (consInProof_6 a x k) = 1 := by
          intro k
          refine Fin.cases ?_ (fun m => ?_) k
          · simp [consInProof_6, oneIdentity_489]
          · simp [consInProof_6, hallImpl m, (hx m).2 v hT]
        exact hij (by rw [h1, h1])
      obtain ⟨i, hi⟩ := hex
      have e : g i v = N v := if_pos hi
      have := Finset.single_le_sum (f := fun k => g k v) (fun k _ => hg0 k v) (Finset.mem_univ i)
      linarith [hT0Impl v]
  have hgT : ∑ᶠ v, dualNumberModel v = Real.log (idealAbsNorm T) := by
    rw [finsum_eq_sum_of_support_subset dualNumberModel (s := T) fun v hvImpl => ?_]
    · rw [idealAbsNorm, Real.log_prod fun v _ => ?_]
      · exact Finset.sum_congr rfl fun v hvImpl => if_pos hvImpl
      · have := HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
        exact Nat.cast_ne_zero.2 (by omega)
    · by_contra h
      have h' : v ∉ T := fun hm => h (Finset.mem_coe.2 hm)
      exact hvImpl (by simp [dualNumberModel, h'])
  have hgi : ∀ i, ∑ᶠ v, g i v ≤ 2 * formHeight a * (Module.finrank ℚ K : ℝ) := by
    intro i
    have h5 := (addDivDivLeDivOfNonnegRight_2 K).2.2.2.2 (a i) (ha i)
    have hc := consInProof_5 K n a i
    rw [div_le_iff₀ hd] at h5
    exact h5.trans (mul_le_mul_of_nonneg_right (by linarith) hd.le)
  unfold logRadical
  rw [div_le_iff₀ hd]
  refine le_trans (finsum_le_finsum ?_ hMvPolynomialEqZero fun v => gBound_7 (key v) (hG0Impl v)) ?_
  · refine hMvPolynomialEqZero.subset fun v hvImpl => ?_
    by_contra h
    have h0 : dualNumberModel v + ∑ i, g i v = 0 := by simpa using h
    apply hvImpl
    dsimp only
    split_ifs with hP
    · have := key v hP
      have aevalInProof_81 : N v = Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := rfl
      linarith [inlInr v]
    · rfl
  rw [finsum_add_distrib hTs hHasFiniteSupportIdentity_2, hgT,
    finsum_sum_comm Finset.univ (fun v i => g i v) fun i _ => hgs i]
  have hsum : ∑ i, ∑ᶠ v, g i v ≤ ∑ _i : Fin n, 2 * formHeight a * (Module.finrank ℚ K : ℝ) :=
    Finset.sum_le_sum fun i _ => hgi i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have e : (Real.log (idealAbsNorm T) / (Module.finrank ℚ K : ℝ) + 2 * n * formHeight a) * (Module.finrank ℚ K : ℝ) =
      Real.log (idealAbsNorm T) + n * (2 * formHeight a * (Module.finrank ℚ K : ℝ)) := by
    field_simp
  rw [e]
  linarith

theorem singletonNonemptyUnivCondition : NumberFieldFinitePlaceCondition_21 := by
  intro K _ _ n T a x hx hsum hI
  have ha : ∀ i, a i ≠ 0 := fun i h0 => hI {i} (Finset.singleton_nonempty i) (by simp [h0])
  exact ⟨univCondition_5 a x hsum hI, logBound_525 T a x hx ha,
    formHeightLeAffineHeight a x ha⟩

end Arithmetic.Roth.Subspace
