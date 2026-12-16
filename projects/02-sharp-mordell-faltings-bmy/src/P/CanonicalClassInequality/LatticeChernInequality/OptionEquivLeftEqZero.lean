import P.CanonicalClassInequality.LatticeChernInequality.Count
import P.CanonicalClassInequality.LatticeChernInequality.StatementEqProofType

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

def optionEquivLeftEqZero (m j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 (m - j) + Finsupp.single 1 j

theorem rangeImage_6 {o : monomialOrder (Fin 2)} (ho : FinsuppSingleCondition o 0 1) {m k : ℕ} (hk : k ≤ m) :
    NumberFieldAddSubmonoidCondition o m ((Finset.range (k + 1)).image (optionEquivLeftEqZero m)) := fun α hα => by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hα
  have hj := Finset.mem_range.mp hj
  refine ⟨by simp [optionEquivLeftEqZero]; omega, fun β hβ h => Finset.mem_image.mpr ⟨β 1, Finset.mem_range.mpr ?_, ?_⟩⟩
  · rw [Fin.sum_univ_two] at hβ
    by_contra hn
    have e1 : optionEquivLeftEqZero m j = Finsupp.single 0 (β 0) + Finsupp.single 1 j + (β 1 - j) • Finsupp.single 0 1 := by
      ext i; fin_cases i <;> simp [optionEquivLeftEqZero]; omega
    have e2 : β = Finsupp.single 0 (β 0) + Finsupp.single 1 j + (β 1 - j) • Finsupp.single 1 1 := by
      ext i; fin_cases i <;> simp; omega
    refine h.not_ge ?_
    rw [e1]
    conv_rhs => rw [e2]
    rw [map_add, map_add o.toSyn (_ + _), map_nsmul, map_nsmul]
    exact add_le_add le_rfl (nsmul_le_nsmul_right (le_of_lt ho) _)
  · rw [Fin.sum_univ_two] at hβ
    ext i; fin_cases i <;> simp [optionEquivLeftEqZero]; omega

theorem mvPolynomialMapAdd : CountMatrixCondition := by
  intro boundsInProof midInProof_2 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ o G e M ho hc X h1 h2 h3
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (1 / 2 : ℚ) • (M 1 - M 0) := ⟨_, rfl⟩
  have mvPolynomialInProof_12 : M 1 - M 0 = Y + Y := by rw [hY]; module
  rw [mvPolynomialInProof_12] at h2 h3
  simp only [map_add, LinearMap.add_apply] at h2 h3
  choose C hC using midInProof_2 L Ω K t x ht hx B hB W _ o G e M hc ⟨0⟩
  obtain ⟨m, k, m0, hk, s, hs, k1Impl, k2Impl⟩ := boundsInProof (B X X) (B X Y) (B Y Y) (B (ringHomBound K t) X) (B (ringHomBound K t) Y)
    (max (C (X - (1 / 2 : ℚ) • (M 0 + M 1))) (C (-X - (1 / 2 : ℚ) • (M 0 + M 1)))) (by linarith) h1 (by linarith)
  obtain ⟨X', x1, x2Impl, powBoundInProof_2⟩ : ∃ X', (X' = X ∨ X' = -X) ∧ (∀ Z, B Z X' = s * B Z X) ∧ s * s = 1 := by
    rcases hs with rfl | rfl
    · exact ⟨X, .inl rfl, by simp, by simp⟩
    · exact ⟨-X, .inr rfl, by simp, by simp⟩
  have powBoundInProof_8 : C (X' - (1 / 2 : ℚ) • (M 0 + M 1)) ≤
      max (C (X - (1 / 2 : ℚ) • (M 0 + M 1))) (C (-X - (1 / 2 : ℚ) • (M 0 + M 1))) := by
    rcases x1 with rfl | rfl
    exacts [le_max_left _ _, le_max_right _ _]
  have matrixInProof_52 : ∀ j ≤ k, mono (fun i => M i + (X' - (1 / 2 : ℚ) • (M 0 + M 1))) (optionEquivLeftEqZero m j) =
      (m : ℚ) • X' + (2 * j - m : ℚ) • Y := fun j hj => by
    have a0 : optionEquivLeftEqZero m j 0 = m - j := by simp [optionEquivLeftEqZero]
    have a1 : optionEquivLeftEqZero m j 1 = j := by simp [optionEquivLeftEqZero]
    rw [mono, Fin.sum_univ_two, a0, a1, Nat.cast_sub (hj.trans hk), hY]
    module
  have inj : Function.Injective (optionEquivLeftEqZero m) := fun a b h => by simpa [optionEquivLeftEqZero] using DFunLike.congr_fun h 1
  refine ⟨m, m0, X', x1, hC _ m _ (rangeImage_6 ho hk) (fun α hα => ?_) ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hα
    have hj := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [matrixInProof_52 j hj, map_add, map_smul, map_smul, x2Impl, Rat.smul_def, Rat.smul_def]
    push_cast
    linarith [k1Impl j hj]
  · rw [Finset.card_image_of_injective _ inj, Finset.card_range, Finset.sum_image fun a _ b _ h => inj h]
    refine lt_of_le_of_lt (by push_cast; gcongr) (k2Impl.trans_eq (Finset.sum_congr rfl fun j hj => ?_))
    have b1Impl : B X' X' = B X X := by rw [x2Impl, hB.symm X', x2Impl, ← mul_assoc, powBoundInProof_2, one_mul]
    rw [matrixInProof_52 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Rat.smul_def, b1Impl, hB.symm X' Y, x2Impl Y,
      hB.symm Y X]
    push_cast
    ring

theorem factorialClosed : MatrixContainsSpecialLinearCondition_5 := by
  intro hOrdNonneg stepsInProof hMatrixIdentity_40 hclosedInProof argumentInProof_2 hFactorialEqBy_2 factorialInProof_9 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch hclImpl X h2 h1 h3
  have := hx.closed
  obtain ⟨⟨o, ho⟩, -⟩ := hOrdNonneg 2
  obtain ⟨e, he⟩ := hMatrixIdentity_40 K W (fun A w => w ∉ A ∧ B (ringHomBound K t) (c ⊤ - c A) ≤
    finrankLeMinpoly A ⊤ * (B (ringHomBound K t) (c (A ⊔ K ∙ w) - c A) + B (ringHomBound K t) X / 2)) (fun A hA =>
      ((argumentInProof_2 L Ω K t x ht hx B hB W G D c ch hclImpl).2 A hA _ (half_pos h1)).imp fun w h => ⟨h.1, h⟩) 2 h2
  choose M hM using fun i => (stepsInProof L Ω K t x ht hx W G _ (e i)).1 hclImpl.span (he i).1
  have hc : MvPolynomialReflMoveIntegerCases L Ω o G e M := fun i => by simpa only [ho] using hM i
  obtain ⟨s1, s2⟩ := hclosedInProof L Ω K t x ht hx B hB W G D c ch hclImpl 2 o e M ho hc
  rw [Fin.sum_univ_two] at s1 s2
  have a0 := (he 0).2
  rw [(hclImpl.step _ _ _ (hM 0)).1.right hB] at a0
  have e0 : Submodule.span K (e '' {j | j < 0}) = ⊥ := by simp
  rw [e0, hclImpl.bot.1, sub_zero, s1.right hB, finrankLeMinpoly, finrank_top, finrank_bot, h2] at a0
  rw [s1.both hB s1, s2] at h3
  obtain ⟨m, m0, X', x1, φ, h0, hφ⟩ := factorialInProof_9 L Ω K t x ht hx B hB W o G e M ((ho 0 1).mpr (by simp)) hc X h1 (by
    simp only [map_add, map_sub] at a0 ⊢
    push_cast at a0
    linarith) (by
    rw [show M 1 - M 0 = M 1 - D - (M 0 - D) by abel]
    generalize M 0 - D = P, M 1 - D = Q at h3 ⊢
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h3 ⊢
    linarith)
  obtain ⟨w, N, k1Impl, k2Impl⟩ := hFactorialEqBy_2 L Ω K t x ht hx W o G e M hc m _ φ h0 hφ
  have k3 : ProjectiveVarietiesCondition_3 L Ω (∑ i, c (K ∙ w i)) (∑ i, (N i - D)) := ProjectiveVarietiesCondition_3.mprInProof _ fun i _ => by
    simpa [hclImpl.bot.1] using (hclImpl.step _ _ _ (k1Impl i)).1
  have k4 : EffectiveFormImpl L Ω (∑ i, c (K ∙ w i) - (m : ℚ) • ((1 / 2 : ℚ) • c ⊤ - X')) := by
    convert effectiveForm_10 (effectiveForm_10 k3.effectiveForm_13 k2Impl) (effectiveForm_7 (q := m / 2) (by positivity) s1.symm.effectiveForm_13) using 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    module
  refine ⟨m, m0, fun i => K ∙ w i, fun i => finrank_span_singleton (by simpa using (k1Impl i).1), ?_⟩
  rcases x1 with rfl | rfl
  · exact .inl k4
  · exact .inr (by simpa only [sub_neg_eq_add] using k4)

theorem inertiaInProof : CharZeroValuationSubringCondition_6 := by
  intro ⟨_, hA⟩ hG leMaxRight L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch hclImpl
  have g := leMaxRight L Ω K t x ht hx B hB W G D c ch hclImpl
  beta_reduce at g
  have a := (hG Ω K x hx W G).1
  rw [hclImpl.span] at a
  generalize (fun p : FieldPointAbsoluteValueStrictData Ω x => expLen p.1 (G : Set W)) = ν at g a
  refine ⟨?_, fun A hNeInProof ε hε => ?_⟩
  · obtain ⟨r, hr⟩ := (hA.degree Ω K x hx W W W).bounded ν ⊤ a
    refine ⟨integralIdentity_2 ν ⊤ + (|r| + |B (ringHomBound K t) D|) * finrank K W, fun A => ?_⟩
    have h1 := hr A le_top
    have h2 : (finrank K A : ℝ) ≤ finrank K W := by exact_mod_cast A.finrank_le
    have h3 : (0 : ℝ) ≤ finrank K A := by positivity
    rw [finrank_top] at h1
    nlinarith [g A, mul_le_mul_of_nonneg_right (le_abs_self r) (sub_nonneg.mpr h2), mul_nonneg (abs_nonneg r) h3,
      mul_le_mul_of_nonneg_left (neg_abs_le (B (ringHomBound K t) D)) h3,
      mul_le_mul_of_nonneg_left h2 (abs_nonneg (B (ringHomBound K t) D))]
  have hD := hA.degree Ω K x hx W (W ⧸ A) W
  have hQ := hA.degree Ω K x hx (W ⧸ A) W W
  obtain ⟨q1Impl, q2Impl⟩ := hD.parEqShift ν A.mkQ ⊤ a
  rw [Submodule.map_top, A.range_mkQ] at q1Impl q2Impl
  rw [A.ker_mkQ, top_inf_eq] at q2Impl
  have := Submodule.Quotient.nontrivial_iff.mpr hNeInProof
  obtain ⟨v, -, v0, hvImpl⟩ := hQ.small _ ⊤ ε q1Impl top_ne_bot hε
  obtain ⟨w, rfl⟩ := A.mkQ_surjective v
  have finsuppStrictBound : w ∉ A := fun h => v0 ((Submodule.Quotient.mk_eq_zero A).mpr h)
  obtain ⟨-, q3Impl⟩ := hD.parEqShift ν A.mkQ (A ⊔ K ∙ w) (degreeInProof hA hx a le_top)
  have e1 : (A ⊔ K ∙ w).map A.mkQ = K ∙ A.mkQ w := by simp [Submodule.map_sup, Submodule.map_span]
  rw [A.ker_mkQ, inf_eq_right.mpr le_sup_left, e1, integralIdentityIdentity_11 (ν' := fun b => adjoinRootMaximalIdeal (ν b) A.mkQ ⊤) fun b z hz => by
    unfold adjoinRootMaximalIdeal
    congr 1
    ext s
    refine exists_congr fun u => ⟨fun h => ⟨trivial, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    have : u ∈ ((A ⊔ K ∙ w).map A.mkQ).comap A.mkQ := by rw [e1, Submodule.mem_comap, h.2.1]; exact hz
    rwa [Submodule.comap_map_mkQ, ← sup_assoc, sup_idem] at this, (hQ.line _ ⊤ _ q1Impl trivial v0).2] at q3Impl
  have r1 : (finrank K (⊤ : Submodule K (W ⧸ A)) : ℝ) = finrankLeMinpoly A ⊤ := by
    rw [finrankLeMinpoly, finrank_top, finrank_top, ← A.finrank_quotient_add_finrank]; push_cast; ring
  have tendstoGtAtTop : 0 < finrankLeMinpoly A ⊤ := by rw [← r1, finrank_top]; exact_mod_cast finrank_pos
  have r2 : finrank K ↥(A ⊔ K ∙ w) = finrank K A + 1 := by
    have := Submodule.finrank_sup_add_finrank_inf_eq A (K ∙ w)
    rwa [(Submodule.disjoint_span_singleton_of_notMem finsuppStrictBound).eq_bot, finrank_bot, add_zero,
      finrank_span_singleton (fun h => finsuppStrictBound (by simp [h]))] at this
  refine ⟨w, finsuppStrictBound, ?_⟩
  rw [r1, q2Impl, q3Impl, sub_le_iff_le_add, div_le_iff₀ tendstoGtAtTop, ← g, ← g, ← g, r2] at hvImpl
  rw [map_sub, map_sub]
  unfold finrankLeMinpoly at hvImpl ⊢
  push_cast at hvImpl
  linarith

end Arithmetic.Parshin.LatticeChernInequality
