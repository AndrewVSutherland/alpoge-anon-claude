import Mathlib
import P.EllipticTranscendence.PeriodLattices.ToC
import P.EllipticTranscendence.ModularGroupAction.ArithmeticActionIdentity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.E.RelfinrankSelfToIsTorsionFreeTheory

open JInvariantUnlikelyIntersections

noncomputable section

theorem isUnitMatrix_25 {g : Matrix (Fin 2) (Fin 2) ℤ} {N : ℕ} (hg : JInvariantUnlikelyIntersections.J.SubgroupCondition g)
    (hd : g.det = (N : ℤ)) (h2 : 2 ≤ N) : JInvariantUnlikelyIntersections.H.MatrixScalarCondition g := by
  rintro ⟨m, rfl⟩
  have hu : IsUnit m := hg m (fun a b => by
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs <;> simp)
  have hdetImpl : (Matrix.scalar (Fin 2) m).det = m * m := by
    rw [Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_two]
  rw [hdetImpl] at hd
  rcases Int.isUnit_iff.mp hu with rfl | rfl <;> omega

theorem uMembership_20 (hJImpl : JInvariantUnlikelyIntersections.J.MatrixSubgroupConditionCondition) {n : ℕ} (P : cardCharZero n) (i k i' k' : Fin n) (X : ℝ) {u : ℂ}
    (hu : u ∈ R) {N N' : ℕ} (hN : (N : ℝ) ≤ X) (hN' : (N' : ℝ) ≤ X)
    (hr : ValuationSubmonoidCondition N (ballInProof (P.β u)) i k) (hr' : ValuationSubmonoidCondition N' (ballInProof (P.β u)) i' k') :
    u ∈ JInvariantUnlikelyIntersections.H.matrixDet_19 P i k i' k' X := by
  have hc : ∀ m, P.β u m ∈ HsInProof := fun m => JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.ltOfLtOfLeMem P (rInclusion hu) m
  obtain ⟨g, hg, hgd, hgm⟩ := hJImpl N _ _ (hc i) (hc k) hr.1
  obtain ⟨g', hg', hDepBound, hAddEqLeTrans_2⟩ := hJImpl N' _ _ (hc i') (hc k') hr'.1
  refine ⟨hu, g, g', ?_, ?_, hgm, hAddEqLeTrans_2, fun h => isUnitMatrix_25 hg hgd (hr.2 h),
    fun h => isUnitMatrix_25 hg' hDepBound (hr'.2 h)⟩
  · rw [hgd]; push_cast; exact hN
  · rw [hDepBound]; push_cast; exact hN'

theorem ncardEq {n : ℕ} (C : MvPolynomialPolynomialConstBallData n) (i k i' k' : Fin n) (X : ℝ) :
    toCInProof_2 C i k i' k' X = toCInProof_2 C i' k' i k X := by
  ext x
  constructor
  · rintro ⟨hx, N, N', h1, h2, h3, h4⟩
    exact ⟨hx, N', N, h2, h1, h4, h3⟩
  · rintro ⟨hx, N, N', h1, h2, h3, h4⟩
    exact ⟨hx, N', N, h2, h1, h4, h3⟩

theorem unfoldMemInsertEq {n : ℕ} (S : Finset (Fin n)) (i k i' k' : Fin n) :
    JInvariantUnlikelyIntersections.H.matrixInProof_121 S i k i' k' = JInvariantUnlikelyIntersections.H.matrixInProof_121 S i' k' i k := by
  unfold JInvariantUnlikelyIntersections.H.matrixInProof_121
  congr 1
  ext a
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem ncardBound_18 (ncardInProof_6 : JInvariantUnlikelyIntersections.P.ModelSpecCondition_2) (hJImpl : JInvariantUnlikelyIntersections.J.MatrixSubgroupConditionCondition) (ncardInProof_8 : JInvariantUnlikelyIntersections.H.IndepMatrixCondition) {n : ℕ} (C : MvPolynomialPolynomialConstBallData n)
    (i k i' k' v1 v2 : Fin n)
    (overIndep_2 : ∀ P : cardCharZero n, Over P C → Indep P (JInvariantUnlikelyIntersections.H.matrixInProof_121 C.S i k i' k'))
    (hV1Membership : v1 ∈ C.S) (hv1 : v1 = i ∨ v1 = k) (hV1Distinct_2 : v1 ≠ i') (hV1Distinct : v1 ≠ k')
    (hV2Membership : v2 ∈ C.S) (hv2Impl : v2 = i' ∨ v2 = k') (ε : ℝ) (hε : 0 < ε) :
    ∃ C0 : ℝ, ∀ X : ℝ, 1 ≤ X →
      (toCInProof_2 C i k i' k' X).Finite ∧ ((toCInProof_2 C i k i' k' X).ncard : ℝ) ≤ C0 * X ^ ε := by
  classical
  obtain ⟨B, hCardinalIdentity, hModularGroup_3, valueEqZero_27, hV0, hcov⟩ := ncardInProof_6 n C ⟨v1, hV1Membership⟩
  have hH : ∀ β ∈ B, ∃ Cb : ℝ, ∀ X : ℝ, 1 ≤ X →
      (JInvariantUnlikelyIntersections.H.matrixDet_19 β i k i' k' X).Finite ∧
        ((JInvariantUnlikelyIntersections.H.matrixDet_19 β i k i' k' X).ncard : ℝ) ≤ Cb * X ^ ε := fun β hβ =>
    ncardInProof_8 n β C.S i k i' k' v1 v2 (fun k₀ hk₀ => ((hModularGroup_3 β hβ).2.1 k₀ hk₀).2)
      (overIndep_2 β (hModularGroup_3 β hβ)) hV1Membership hv1 hV1Distinct_2 hV1Distinct hV2Membership hv2Impl ε hε
  choose! Cb sizesInProof_6 using hH
  set s : Finset (cardCharZero n) := hCardinalIdentity.toFinset with hs
  refine ⟨(valueEqZero_27.ncard : ℝ) + ∑ β ∈ s, max (Cb β) 0, fun X hX => ?_⟩
  set W : Set (Fin n → ℂ) :=
    valueEqZero_27 ∪ ⋃ β ∈ s, (fun u => ballInProof (β.β u)) '' JInvariantUnlikelyIntersections.H.matrixDet_19 β i k i' k' X with hW
  have hsub : toCInProof_2 C i k i' k' X ⊆ W := by
    rintro x ⟨hxV, N, N', hN, hN', hr, hr'⟩
    rcases hcov hxV with hx0 | hx
    · exact Or.inl hx0
    · right
      simp only [Set.mem_iUnion] at hx
      obtain ⟨β, hβ, z, ⟨u, hu, rfl⟩, rfl⟩ := hx
      exact Set.mem_biUnion (hCardinalIdentity.mem_toFinset.2 hβ) ⟨u, uMembership_20 hJImpl β i k i' k' X hu hN hN' hr hr', rfl⟩
  have hBallIdentity_7 : ∀ β ∈ s, ((fun u => ballInProof (β.β u)) '' JInvariantUnlikelyIntersections.H.matrixDet_19 β i k i' k' X).Finite :=
    fun β hβ => ((sizesInProof_6 β (hCardinalIdentity.mem_toFinset.1 hβ) X hX).1).image _
  have pullInProof_23 : (⋃ β ∈ s, (fun u => ballInProof (β.β u)) '' JInvariantUnlikelyIntersections.H.matrixDet_19 β i k i' k' X).Finite :=
    Set.Finite.biUnion s.finite_toSet fun β hβ => hBallIdentity_7 β hβ
  have hFiniteDimensionalIdentity : W.Finite := hV0.union pullInProof_23
  refine ⟨hFiniteDimensionalIdentity.subset hsub, ?_⟩
  have h1 : (toCInProof_2 C i k i' k' X).ncard ≤ W.ncard := Set.ncard_le_ncard hsub hFiniteDimensionalIdentity
  have h2 : W.ncard ≤ valueEqZero_27.ncard +
      (⋃ β ∈ s, (fun u => ballInProof (β.β u)) '' JInvariantUnlikelyIntersections.H.matrixDet_19 β i k i' k' X).ncard :=
    Set.ncard_union_le _ _
  have h3 := Finset.set_ncard_biUnion_le s
    (fun β => (fun u => ballInProof (β.β u)) '' JInvariantUnlikelyIntersections.H.matrixDet_19 β i k i' k' X)
  have h4 : ∀ β ∈ s, (((fun u => ballInProof (β.β u)) '' JInvariantUnlikelyIntersections.H.matrixDet_19 β i k i' k' X).ncard : ℝ) ≤
      max (Cb β) 0 * X ^ ε := by
    intro β hβ
    have hb := sizesInProof_6 β (hCardinalIdentity.mem_toFinset.1 hβ) X hX
    have hi : ((fun u => ballInProof (β.β u)) '' JInvariantUnlikelyIntersections.H.matrixDet_19 β i k i' k' X).ncard ≤
        (JInvariantUnlikelyIntersections.H.matrixDet_19 β i k i' k' X).ncard := Set.ncard_image_le hb.1
    have hXe : 0 ≤ X ^ ε := Real.rpow_nonneg (by linarith) ε
    calc (((fun u => ballInProof (β.β u)) '' JInvariantUnlikelyIntersections.H.matrixDet_19 β i k i' k' X).ncard : ℝ)
        ≤ (JInvariantUnlikelyIntersections.H.matrixDet_19 β i k i' k' X).ncard := by exact_mod_cast hi
      _ ≤ Cb β * X ^ ε := hb.2
      _ ≤ max (Cb β) 0 * X ^ ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hXe
  have hX1 : (1 : ℝ) ≤ X ^ ε := Real.one_le_rpow hX hε.le
  have h5 : ((toCInProof_2 C i k i' k' X).ncard : ℝ) ≤ (valueEqZero_27.ncard : ℝ) +
      ∑ β ∈ s, (((fun u => ballInProof (β.β u)) '' JInvariantUnlikelyIntersections.H.matrixDet_19 β i k i' k' X).ncard : ℝ) := by
    have := h1.trans (h2.trans (Nat.add_le_add_left h3 _))
    exact_mod_cast this
  calc ((toCInProof_2 C i k i' k' X).ncard : ℝ)
      ≤ (valueEqZero_27.ncard : ℝ) +
        ∑ β ∈ s, (((fun u => ballInProof (β.β u)) '' JInvariantUnlikelyIntersections.H.matrixDet_19 β i k i' k' X).ncard : ℝ) := h5
    _ ≤ (valueEqZero_27.ncard : ℝ) * X ^ ε + ∑ β ∈ s, max (Cb β) 0 * X ^ ε := by
        gcongr with β hβ
        · exact le_mul_of_one_le_right (Nat.cast_nonneg _) hX1
        · exact h4 β hβ
    _ = ((valueEqZero_27.ncard : ℝ) + ∑ β ∈ s, max (Cb β) 0) * X ^ ε := by
        rw [add_mul, Finset.sum_mul]

theorem constInProof_17 (isCMCondition_5 : JInvariantUnlikelyIntersections.J.IsCMCondition_3) {n : ℕ} (C : MvPolynomialPolynomialConstBallData n) (T : Fin n → Prop)
    (hValueNonneg_31 : ∀ a, T a → a ∉ C.S → ¬ IsCMImpl (C.c a))
    (naturalInProof_41 : ∀ a b, T a → T b → a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ DiscriminantCondition N (C.c a) (C.c b))
    {x : Fin n → ℂ} (hx : x ∈ C.V) {a b : Fin n} (ha : T a) (hb : T b) (haS : a ∉ C.S)
    (hbSImpl : b ∉ C.S) {M : ℕ} (hr : ValuationSubmonoidCondition M x a b) : False := by
  have hxa : x a = C.c a := C.const a haS x hx
  have hxb : x b = C.c b := C.const b hbSImpl x hx
  have hm := hr.1
  rw [hxa, hxb] at hm
  by_cases hab : a = b
  · subst hab
    exact hValueNonneg_31 a ha haS ((isCMCondition_5 _).2 ⟨M, hr.2 rfl, hm⟩)
  · exact naturalInProof_41 a b ha hb haS hbSImpl hab M hm

theorem sMemEval (hJcImpl : JInvariantUnlikelyIntersections.J.IsCMConditionCondition) (isCMCondition_5 : JInvariantUnlikelyIntersections.J.IsCMCondition_3) {n : ℕ} (C : MvPolynomialPolynomialConstBallData n) (T : Fin n → Prop)
    (hValueNonneg_31 : ∀ a, T a → a ∉ C.S → ¬ IsCMImpl (C.c a))
    (naturalInProof_41 : ∀ a b, T a → T b → a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ DiscriminantCondition N (C.c a) (C.c b))
    (i k i' k' : Fin n) (hTi : T i) (ncardInProof_5 : T k) (ncardInProof_7 : T i') (ncardInProof_9 : T k')
    {x : Fin n → ℂ} (hx : x ∈ C.V) {N N' : ℕ} (hr : ValuationSubmonoidCondition N x i k) (hr' : ValuationSubmonoidCondition N' x i' k')
    (a v : Fin n) (ha : a = i ∨ a = k) (ha1Impl : a ≠ i') (ha2Impl : a ≠ k') (haS : a ∉ C.S)
    (hvSImpl : v ∈ C.S) (hvImpl : v = i ∨ v = k) (hv' : v = i' ∨ v = k')
    (hback : ∀ w ∈ C.S, (w = i' ∨ w = k') → (w = i ∨ w = k)) : False := by
  have hEqInProof_37 : T a := by rcases ha with rfl | rfl <;> assumption
  have hav : a ≠ v := fun h => haS (h ▸ hvSImpl)
  have hva : DiscriminantCondition N (x v) (x a) := by
    rcases ha with rfl | rfl <;> rcases hvImpl with rfl | rfl
    · exact absurd rfl hav
    · exact hJcImpl.1 _ _ _ hr.1
    · exact hr.1
    · exact absurd rfl hav
  obtain ⟨a', ha', hPadicValIntIdentity_2, hrefl⟩ : ∃ a', (a' = i' ∨ a' = k') ∧ DiscriminantCondition N' (x v) (x a') ∧
      (v = a' → 2 ≤ N') := by
    rcases hv' with rfl | rfl
    · exact ⟨k', Or.inr rfl, hr'.1, hr'.2⟩
    · exact ⟨i', Or.inl rfl, hJcImpl.1 _ _ _ hr'.1, fun h => hr'.2 h.symm⟩
  have hHaIdentity_3 : T a' := by rcases ha' with rfl | rfl <;> assumption
  have hxa : x a = C.c a := C.const a haS x hx
  by_cases hvv : v = a'
  · have hcmImpl : IsCMImpl (x v) := (isCMCondition_5 _).2 ⟨N', hrefl hvv, by rw [hvv] at hPadicValIntIdentity_2 ⊢; exact hPadicValIntIdentity_2⟩
    have hIsCMIdentity : IsCMImpl (x a) := (hJcImpl.2.2 _ _ _ hva).1 hcmImpl
    rw [hxa] at hIsCMIdentity
    exact hValueNonneg_31 a hEqInProof_37 haS hIsCMIdentity
  · have hGerm_2 : a' ∉ C.S := by
      intro h
      have h1 := hback a' h ha'
      have : a' = a := by
        simp only [Fin.ext_iff] at *
        omega
      rw [this] at ha'
      rcases ha' with h | h
      · exact ha1Impl h
      · exact ha2Impl h
    have hLeRflIdentity_4 : a ≠ a' := by
      intro h
      rw [← h] at ha'
      rcases ha' with h | h
      · exact ha1Impl h
      · exact ha2Impl h
    obtain ⟨K, hK⟩ := hJcImpl.2.1 _ _ _ _ _ (hJcImpl.1 _ _ _ hva) hPadicValIntIdentity_2
    have hApproxIdentity : x a' = C.c a' := C.const a' hGerm_2 x hx
    rw [hxa, hApproxIdentity] at hK
    exact naturalInProof_41 a a' hEqInProof_37 hHaIdentity_3 haS hGerm_2 hLeRflIdentity_4 K hK

theorem swapInl (hJcImpl : JInvariantUnlikelyIntersections.J.IsCMConditionCondition) (isCMCondition_5 : JInvariantUnlikelyIntersections.J.IsCMCondition_3) {n : ℕ} (C : MvPolynomialPolynomialConstBallData n) (T : Fin n → Prop)
    (hValueNonneg_31 : ∀ a, T a → a ∉ C.S → ¬ IsCMImpl (C.c a))
    (naturalInProof_41 : ∀ a b, T a → T b → a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ DiscriminantCondition N (C.c a) (C.c b))
    (i k i' k' : Fin n) (hTi : T i) (ncardInProof_5 : T k) (ncardInProof_7 : T i') (ncardInProof_9 : T k')
    (hNeInProof : s(i, k) ≠ s(i', k'))
    (h1 : ¬ ∃ v1 v2 : Fin n, v1 ∈ C.S ∧ (v1 = i ∨ v1 = k) ∧ v1 ≠ i' ∧ v1 ≠ k' ∧
      v2 ∈ C.S ∧ (v2 = i' ∨ v2 = k'))
    (h2 : ¬ ∃ v1 v2 : Fin n, v1 ∈ C.S ∧ (v1 = i' ∨ v1 = k') ∧ v1 ≠ i ∧ v1 ≠ k ∧
      v2 ∈ C.S ∧ (v2 = i ∨ v2 = k))
    {x : Fin n → ℂ} (hx : x ∈ C.V) {N N' : ℕ} (hr : ValuationSubmonoidCondition N x i k) (hr' : ValuationSubmonoidCondition N' x i' k') :
    False := by
  by_cases hA : ∃ v, v ∈ C.S ∧ (v = i ∨ v = k)
  swap
  · have hi : i ∉ C.S := fun h => hA ⟨i, h, Or.inl rfl⟩
    have hk : k ∉ C.S := fun h => hA ⟨k, h, Or.inr rfl⟩
    exact constInProof_17 isCMCondition_5 C T hValueNonneg_31 naturalInProof_41 hx hTi ncardInProof_5 hi hk hr
  by_cases hB : ∃ v, v ∈ C.S ∧ (v = i' ∨ v = k')
  swap
  · have hi : i' ∉ C.S := fun h => hB ⟨i', h, Or.inl rfl⟩
    have hk : k' ∉ C.S := fun h => hB ⟨k', h, Or.inr rfl⟩
    exact constInProof_17 isCMCondition_5 C T hValueNonneg_31 naturalInProof_41 hx ncardInProof_7 ncardInProof_9 hi hk hr'
  obtain ⟨v, hvSImpl, hvImpl⟩ := hA
  obtain ⟨w, hwS, hw⟩ := hB
  have hfwdImpl : ∀ u ∈ C.S, (u = i ∨ u = k) → (u = i' ∨ u = k') := by
    intro u hu hu'
    by_contra hc
    exact h1 ⟨u, w, hu, hu', fun e => hc (Or.inl e), fun e => hc (Or.inr e), hwS, hw⟩
  have hbwd : ∀ u ∈ C.S, (u = i' ∨ u = k') → (u = i ∨ u = k) := by
    intro u hu hu'
    by_contra hc
    exact h2 ⟨u, v, hu, hu', fun e => hc (Or.inl e), fun e => hc (Or.inr e), hvSImpl, hvImpl⟩
  have four : ¬ ((i = i' ∨ i = k') ∧ (k = i' ∨ k = k') ∧ (i' = i ∨ i' = k) ∧
      (k' = i ∨ k' = k)) := by
    intro h
    apply hNeInProof
    rw [Sym2.eq_iff]
    simp only [Fin.ext_iff] at h ⊢
    omega
  by_cases c1 : i = i' ∨ i = k'
  · by_cases c2 : k = i' ∨ k = k'
    · by_cases c3Impl : i' = i ∨ i' = k
      · by_cases ofNatCond : k' = i ∨ k' = k
        · exact four ⟨c1, c2, c3Impl, ofNatCond⟩
        · replace ofNatCond := not_or.1 ofNatCond
          have hS : k' ∉ C.S := fun h => by
            rcases hbwd k' h (Or.inr rfl) with h' | h'
            · exact ofNatCond.1 h'
            · exact ofNatCond.2 h'
          exact sMemEval hJcImpl isCMCondition_5 C T hValueNonneg_31 naturalInProof_41 i' k' i k ncardInProof_7 ncardInProof_9 hTi ncardInProof_5 hx hr' hr k' w
            (Or.inr rfl) ofNatCond.1 ofNatCond.2 hS hwS hw (hbwd w hwS hw) hfwdImpl
      · replace c3Impl := not_or.1 c3Impl
        have hS : i' ∉ C.S := fun h => by
          rcases hbwd i' h (Or.inl rfl) with h' | h'
          · exact c3Impl.1 h'
          · exact c3Impl.2 h'
        exact sMemEval hJcImpl isCMCondition_5 C T hValueNonneg_31 naturalInProof_41 i' k' i k ncardInProof_7 ncardInProof_9 hTi ncardInProof_5 hx hr' hr i' w
          (Or.inl rfl) c3Impl.1 c3Impl.2 hS hwS hw (hbwd w hwS hw) hfwdImpl
    · replace c2 := not_or.1 c2
      have hS : k ∉ C.S := fun h => by
        rcases hfwdImpl k h (Or.inr rfl) with h' | h'
        · exact c2.1 h'
        · exact c2.2 h'
      exact sMemEval hJcImpl isCMCondition_5 C T hValueNonneg_31 naturalInProof_41 i k i' k' hTi ncardInProof_5 ncardInProof_7 ncardInProof_9 hx hr hr' k v
        (Or.inr rfl) c2.1 c2.2 hS hvSImpl hvImpl (hfwdImpl v hvSImpl hvImpl) hbwd
  · replace c1 := not_or.1 c1
    have hS : i ∉ C.S := fun h => by
      rcases hfwdImpl i h (Or.inl rfl) with h' | h'
      · exact c1.1 h'
      · exact c1.2 h'
    exact sMemEval hJcImpl isCMCondition_5 C T hValueNonneg_31 naturalInProof_41 i k i' k' hTi ncardInProof_5 ncardInProof_7 ncardInProof_9 hx hr hr' i v
      (Or.inl rfl) c1.1 c1.2 hS hvSImpl hvImpl (hfwdImpl v hvSImpl hvImpl) hbwd

end

end JInvariantUnlikelyIntersections.E.RelfinrankSelfToIsTorsionFreeTheory

namespace JInvariantUnlikelyIntersections.E

open JInvariantUnlikelyIntersections

theorem memInsertMemSingleton : GcdConditionCondition_8 := by
  intro ncardInProof_6 ncardInProof_10 ncardInProof_12 ncardInProof_11 ncardInProof_8 n C i k i' k' hNeInProof overIndep_2 hValueNonneg_31 naturalInProof_41 ε hε
  classical
  let T : Fin n → Prop := fun a => a = i ∨ a = k ∨ a = i' ∨ a = k'
  have hT : ∀ a, T a → a ∈ ({i, k, i', k'} : Finset (Fin n)) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ha
  have hMatrixIdentity_65 : ∀ a, T a → a ∉ C.S → ¬ IsCMImpl (C.c a) := fun a ha haS => hValueNonneg_31 a (hT a ha) haS
  have hNcardInProof_4 : ∀ a b, T a → T b → a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ,
      ¬ DiscriminantCondition N (C.c a) (C.c b) := fun a b ha hb haS hbSImpl hab =>
    naturalInProof_41 a (hT a ha) b (hT b hb) haS hbSImpl hab
  have hTi : T i := Or.inl rfl
  have ncardInProof_5 : T k := Or.inr (Or.inl rfl)
  have ncardInProof_7 : T i' := Or.inr (Or.inr (Or.inl rfl))
  have ncardInProof_9 : T k' := Or.inr (Or.inr (Or.inr rfl))
  by_cases h1 : ∃ v1 v2 : Fin n, v1 ∈ C.S ∧ (v1 = i ∨ v1 = k) ∧ v1 ≠ i' ∧ v1 ≠ k' ∧
      v2 ∈ C.S ∧ (v2 = i' ∨ v2 = k')
  · obtain ⟨v1, v2, a1, a2, a3, a4Impl, ackBound_2, ackBound_3⟩ := h1
    exact RelfinrankSelfToIsTorsionFreeTheory.ncardBound_18 ncardInProof_6 ncardInProof_10.2 ncardInProof_8 C i k i' k' v1 v2 overIndep_2 a1 a2 a3 a4Impl ackBound_2 ackBound_3 ε hε
  by_cases h2 : ∃ v1 v2 : Fin n, v1 ∈ C.S ∧ (v1 = i' ∨ v1 = k') ∧ v1 ≠ i ∧ v1 ≠ k ∧
      v2 ∈ C.S ∧ (v2 = i ∨ v2 = k)
  · obtain ⟨v1, v2, a1, a2, a3, a4Impl, ackBound_2, ackBound_3⟩ := h2
    have hIndepEqHNN : ∀ P : cardCharZero n, Over P C → Indep P (JInvariantUnlikelyIntersections.H.matrixInProof_121 C.S i' k' i k) := fun P hP => by
      rw [← RelfinrankSelfToIsTorsionFreeTheory.unfoldMemInsertEq]
      exact overIndep_2 P hP
    obtain ⟨C0, hC0Impl⟩ :=
      RelfinrankSelfToIsTorsionFreeTheory.ncardBound_18 ncardInProof_6 ncardInProof_10.2 ncardInProof_8 C i' k' i k v1 v2 hIndepEqHNN a1 a2 a3 a4Impl ackBound_2 ackBound_3 ε hε
    refine ⟨C0, fun X hX => ?_⟩
    rw [RelfinrankSelfToIsTorsionFreeTheory.ncardEq]
    exact hC0Impl X hX
  have hempty : ∀ X : ℝ, toCInProof_2 C i k i' k' X = ∅ := by
    intro X
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx, N, N', -, -, hr, hr'⟩
    exact RelfinrankSelfToIsTorsionFreeTheory.swapInl ncardInProof_12 ncardInProof_11.2.1 C T hMatrixIdentity_65 hNcardInProof_4 i k i' k' hTi ncardInProof_5 ncardInProof_7 ncardInProof_9 hNeInProof h1 h2
      hx hr hr'
  refine ⟨0, fun X _ => ?_⟩
  rw [hempty X]
  simp

end JInvariantUnlikelyIntersections.E
