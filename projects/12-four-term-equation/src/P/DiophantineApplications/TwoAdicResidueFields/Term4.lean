import P.DiophantineApplications.TwoAdicResidueFields.DirLen

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers.SupportMonomialCondition_2
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.TwoAdicEighthPowers Arithmetic.TwoAdicEighthPowers.elimInProof_16 Arithmetic.TwoAdicEighthPowers.StdElimCondition

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem logBound_5 (S : DualNumberInProof 2 K F D) (hN : InfDetFinDimData K S.finsuppStrictBound) {c : K} (hc : ‖c‖ ≤ 1) (d : S.Dir) :
    S.w d (ι c) ≤ 1 := by
  have : S.finsuppStrictBound (ι c) ≤ 1 := by
    have := (hN c 1).2 (by rw [norm_one]; exact hc); rwa [map_one, Valuation.map_one] at this
  exact oneBound_237 d this (S.const d c)

theorem valuationIff_14 (S : DualNumberInProof 2 K F D) {c : K} {d : S.Dir} (h : S.w d (ι c) < 1) (d' : S.Dir) :
    S.w d' (ι c) < 1 := by
  by_cases c0 : ι c = 0
  · rw [c0, Valuation.map_zero]; exact zero_lt_one
  have n : ∀ d, S.w d (ι c) ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 c0
  have l : logLeNatAbs (S.w d (ι c)) < 0 := by
    rcases (valueNonpos_10 (n d) h.le).lt_or_eq with h' | h'
    · exact h'
    · exact absurd (mvPolynomialEqAeval_8 (n d) one_ne_zero (by rw [h', valueEqZero_15]) (by rw [S.const, normRightCongrRight])) h.ne
  rw [S.size] at l
  exact zLtOne (n d') (by rw [S.size]; exact l)

theorem normLeOneInProof_21 (S : DualNumberInProof 2 K F D) (hN : InfDetFinDimData K S.finsuppStrictBound) {c : K} {d : S.Dir} (h : S.w d (ι c) ≤ 1) :
    ‖c‖ ≤ 1 := by
  by_cases c0 : ι c = 0
  · rw [(map_eq_zero_iff _ (algebraMap K F).injective).1 c0, norm_zero]; exact zero_le_one
  have n := (Valuation.ne_zero_iff S.finsuppStrictBound).2 c0
  have l := valueNonpos_10 ((Valuation.ne_zero_iff _).2 c0) h
  rw [S.size] at l
  have : S.finsuppStrictBound (ι c) ≤ 1 := aLeOne n l (by rw [S.hPrimrecSuccEqZero])
  have := (hN c 1).1 (by rwa [map_one, Valuation.map_one])
  rwa [norm_one] at this

section
variable {base : Set F} {algebraMapIff : (F → F) → Set F} (C : Complex 2 K F D base algebraMapIff)

theorem maxBound_188 {t g : F} (k : ℕ) (ht0Impl : t ≠ 0) (hg0 : g ≠ 0) (hb : g ∈ base ∧ t ∈ base)
    (hT : ∀ δ, g ∈ algebraMapIff δ ∧ t ∈ algebraMapIff δ ∧ t⁻¹ ∈ algebraMapIff δ) (hgl : g ∈ placeMax K t k)
    (hmax : ∀ z, existsMatrixTrace (C.S z) g t k ≤ 0) {x : C.V} (hx : ValuationCondition_21 C t x) (hle : (C.S x).finsuppStrictBound g ≤ 1)
    (d : (C.S x).Dir) : (C.S x).w d g ≤ max 1 ((C.S x).w d t) ^ k := by
  have genIdentity : ∀ (S : DualNumberInProof 2 K F D) d, S.w d g ≠ 0 := fun S d => (Valuation.ne_zero_iff _).2 hg0
  have matrixInProof_26 : ∀ (S : DualNumberInProof 2 K F D) d, S.w d t ≠ 0 := fun S d => (Valuation.ne_zero_iff _).2 ht0Impl
  have tendstoGtAtTop_10 : logLeNatAbs ((C.S x).w d t) = 0 := by rw [(C.S x).size, oneIdentity_83 hx, valueEqZero_15]
  have wIdentity_5 : logLeNatAbs ((C.S x).w d g) ≤ 0 := by
    rw [(C.S x).size]; exact valueNonpos_10 ((Valuation.ne_zero_iff _).2 hg0) hle
  rcases wIdentity_5.lt_or_eq with hl | hl
  · exact (zLtOne (genIdentity _ d) hl).le.trans (one_le_pow₀ (le_max_left _ _))
  have Q : (0 ≤ primrecSucc ((C.S x).w d t) → 0 ≤ primrecSucc ((C.S x).w d g)) ∧
      (primrecSucc ((C.S x).w d t) < 0 → k * primrecSucc ((C.S x).w d t) ≤ primrecSucc ((C.S x).w d g)) := by
    rcases C.kinds x d with ⟨⟨z', d'⟩, he⟩ | ⟨R, hR, hR'⟩ | ⟨n, -, u, hu1, hu2, -, -, hu⟩
    · obtain ⟨-, len, hlen, hl'⟩ := C.edge _ _ he
      have eg := (hl' g (hT _).1).2.1
      have etaleLam := (hl' t (hT _).2.1).2.1
      simp only [] at eg etaleLam
      rw [(C.S z').size] at eg etaleLam
      have hm := hmax z'
      unfold existsMatrixTrace at hm
      rw [eg, etaleLam, hl, tendstoGtAtTop_10] at hm
      constructor
      · intro h
        have : max 0 (0 - len * (primrecSucc ((C.S x).w d t) : ℝ)) = 0 :=
          max_eq_left (by have h0 : (0 : ℝ) ≤ primrecSucc ((C.S x).w d t) := (by exact_mod_cast h); nlinarith)
        rw [this] at hm
        have : (0 : ℝ) ≤ primrecSucc ((C.S x).w d g) := by by_contra b; push_neg at b; nlinarith
        exact_mod_cast this
      · intro h
        have h' : (primrecSucc ((C.S x).w d t) : ℝ) < 0 := by exact_mod_cast h
        have : max 0 (0 - len * (primrecSucc ((C.S x).w d t) : ℝ)) = 0 - len * primrecSucc ((C.S x).w d t) :=
          max_eq_right (by nlinarith)
        rw [this] at hm
        have : (k : ℝ) * primrecSucc ((C.S x).w d t) ≤ primrecSucc ((C.S x).w d g) := by
          by_contra b; push_neg at b; nlinarith
        exact_mod_cast this
    · have rationalPointAlgebraicNumbersMem := (hR' g (hR g hb.1).1).2.2
      have addBoundMinpolyIdentity := (hR' t (hR t hb.2).1).2.2
      have sumMemMulCommMem := (hR' t⁻¹ (hR t hb.2).2).2.2
      rw [map_inv₀, primrecSuccIdentity_4 (matrixInProof_26 _ d)] at sumMemMulCommMem
      exact ⟨fun _ => rationalPointAlgebraicNumbersMem, fun h => by omega⟩
    · have hP : PlaceImpl K u := ⟨hu1, hu2⟩
      have inlInrSubmodule := hgl u hP
      obtain ⟨eg, -⟩ := hu g (hT _).1
      obtain ⟨etaleLam, -⟩ := hu t (hT _).2.1
      have un : ∀ y : F, y ≠ 0 → u y ≠ 0 := fun y hy => (Valuation.ne_zero_iff _).2 hy
      rw [eg, etaleLam]
      constructor
      · intro h
        have : u t ≤ 1 := aLeOne (un t ht0Impl) (by rw [hu1]) h
        rw [max_eq_left this, one_pow] at inlInrSubmodule
        exact primrecSuccNonneg_6 (un g hg0) (hu1 g) inlInrSubmodule
      · intro h
        have hDir_2 : 1 ≤ u t := oneLeA (un t ht0Impl) (hu1 t) h.le
        rw [max_eq_right hDir_2] at inlInrSubmodule
        rcases (multiplicativeIff (un g hg0) (pow_ne_zero _ (un t ht0Impl))).1 inlInrSubmodule with h' | ⟨-, h'⟩
        · rw [hu1, subEqCard_2 (un t ht0Impl), hu1, mul_zero] at h'; exact absurd h' (lt_irrefl _)
        · rwa [primrecSuccIdentity_2 (un t ht0Impl)] at h'
  rcases le_or_gt 0 (primrecSucc ((C.S x).w d t)) with h | h
  · have : (C.S x).w d t ≤ 1 := aLeOne (matrixInProof_26 _ d) tendstoGtAtTop_10.le h
    rw [max_eq_left this, one_pow]
    exact aLeOne (genIdentity _ d) hl.le (Q.1 h)
  · have hDir_2 : 1 ≤ (C.S x).w d t := oneLeA (matrixInProof_26 _ d) tendstoGtAtTop_10 h.le
    rw [max_eq_right hDir_2]
    refine (multiplicativeIff (genIdentity _ d) (pow_ne_zero _ (matrixInProof_26 _ d))).2 (Or.inr ⟨?_, ?_⟩)
    · rw [subEqCard_2 (matrixInProof_26 _ d), tendstoGtAtTop_10, hl, mul_zero]
    · rw [primrecSuccIdentity_2 (matrixInProof_26 _ d)]; exact Q.2 h
end

theorem singleTail {α : Type*} {r : α → α → Prop} {P : α → Prop} (h : ∀ a b, r a b → P a → P b) {a b : α}
    (hab : Relation.TransGen r a b) (ha : P a) : P b := by
  induction hab with
  | single hs => exact h _ _ hs ha
  | tail _ hs ih => exact h _ _ hs ih

section steps
variable [IsUltrametricDist K] [IsAlgClosed K] {base : Set F} {algebraMapIff : (F → F) → Set F} (C : Complex 2 K F D base algebraMapIff)

theorem oneBound_394 {v : Valuation F Γ} {t : F} (ht0Impl : t ≠ 0) (h : v t⁻¹ ≤ 1) : 1 ≤ v t :=
  calc (1 : Γ) = v (t * t⁻¹) := by rw [mul_inv_cancel₀ ht0Impl, Valuation.map_one]
    _ = v t * v t⁻¹ := Valuation.map_mul _ _ _
    _ ≤ v t * 1 := mul_le_mul_right h _
    _ = v t := mul_one _

theorem inv_le_one' {v : Valuation F Γ} {t : F} (ht0Impl : t ≠ 0) (h : 1 ≤ v t) : v t⁻¹ ≤ 1 := by
  by_contra b
  rw [not_le] at b
  have : (1 : Γ) < v t * v t⁻¹ := lt_of_lt_of_le b (le_mul_of_one_le_left' h)
  rw [← Valuation.map_mul, mul_inv_cancel₀ ht0Impl, Valuation.map_one] at this
  exact lt_irrefl _ this

theorem maxIdentity_31 (hN : ∀ x, InfDetFinDimData K (C.S x).finsuppStrictBound) {t m : F} (ht0Impl : t ≠ 0) (tendstoFilter_6 : ∀ δ, t ∈ algebraMapIff δ ∧ t⁻¹ ∈ algebraMapIff δ)
    (hm : m = 1 ∨ m = t) {e1 e2 : Σ x, (C.S x).Dir} (hs : MatrixTranslateIsSymmPhaseCases C t e1 e2)
    (h : (C.S e1.1).w e1.2 m = max 1 ((C.S e1.1).w e1.2 t)) :
    (C.S e2.1).w e2.2 m = max 1 ((C.S e2.1).w e2.2 t) := by
  cases hs with
  | edge he =>
    obtain ⟨-, len, -, hl⟩ := C.edge _ _ he
    have c1 := (hl t (tendstoFilter_6 _).1).2.2
    have c2 := (hl t⁻¹ (tendstoFilter_6 _).2).2.2
    rcases hm with rfl | rfl
    · rw [Valuation.map_one] at h ⊢
      have : (C.S e1.1).w e1.2 t ≤ 1 := by
        have := le_max_right 1 ((C.S e1.1).w e1.2 t); rwa [← h] at this
      exact (max_eq_left (c1.1 this)).symm
    · have : 1 ≤ (C.S e1.1).w e1.2 m := by
        have := le_max_left 1 ((C.S e1.1).w e1.2 m); rwa [← h] at this
      exact (max_eq_right (oneBound_394 ht0Impl (c2.1 (inv_le_one' ht0Impl this)))).symm
  | toFunInvFun d d' hz =>
    dsimp only at h ⊢
    rename_i z
    have hns : ¬ ((C.S z).finsuppStrictBound t = 1 ∧ ∀ c : K, ¬ (C.S z).finsuppStrictBound (t - ι c) < 1) := fun ⟨a, b⟩ =>
      hz (valuationInProof_8 _ (hN z) a b)
    rcases iccBound (C.S z) hns with hl | hg
    · rw [max_eq_left (hl d)] at h; rw [max_eq_left (hl d')]
      rcases hm with rfl | rfl
      · exact Valuation.map_one _
      · have analyticAtInProof : logLeNatAbs ((C.S z).finsuppStrictBound m) = 0 := by rw [← (C.S z).size d, h, valueEqZero_15]
        exact flat (C.S z) ht0Impl hns analyticAtInProof d'
    · rw [max_eq_right (hg d).le] at h; rw [max_eq_right (hg d').le]
      rcases hm with rfl | rfl
      · rw [Valuation.map_one] at h; exact absurd h (hg d).ne
      · rfl

theorem powEqMul_29 {v : Valuation F Γ} {g m : F} (k : ℕ) (hg : v g ≠ 0) (hm : v m ≠ 0) :
    logLeNatAbs (v (g / m ^ k)) = logLeNatAbs (v g) - k * logLeNatAbs (v m) := by
  rw [map_div₀, Valuation.map_pow, div_eq_mul_inv, mulBoundInProof_5 hg (inv_ne_zero (pow_ne_zero _ hm)),
    logInvEq (pow_ne_zero _ hm), subEqCard_2 hm]; ring

theorem primrecSuccIdentity_145 {v : Valuation F Γ} {g m : F} (k : ℕ) (hg : v g ≠ 0) (hm : v m ≠ 0) :
    primrecSucc (v (g / m ^ k)) = primrecSucc (v g) - k * primrecSucc (v m) := by
  rw [map_div₀, Valuation.map_pow, div_eq_mul_inv, primrecSuccIdentity hg (inv_ne_zero (pow_ne_zero _ hm)),
    primrecSuccIdentity_4 (pow_ne_zero _ hm), primrecSuccIdentity_2 hm]; ring

theorem cNePolynomial (hN : ∀ x, InfDetFinDimData K (C.S x).finsuppStrictBound) {t g m : F} (k : ℕ) (ht0Impl : t ≠ 0) (hg0 : g ≠ 0)
    (hm : m = 1 ∨ m = t) {z : C.V} (hz : ¬ ValuationCondition_21 C t z) {d : (C.S z).Dir}
    (h : (C.S z).w d m = max 1 ((C.S z).w d t)) :
    logLeNatAbs ((C.S z).finsuppStrictBound (g / m ^ k)) = existsMatrixTrace (C.S z) g t k ∧ ∀ d'', primrecSucc ((C.S z).w d'' (g / m ^ k)) = lamToNNReal (C.S z) g t k d'' := by
  have hns : ¬ ((C.S z).finsuppStrictBound t = 1 ∧ ∀ c : K, ¬ (C.S z).finsuppStrictBound (t - ι c) < 1) := fun ⟨a, b⟩ =>
    hz (valuationInProof_8 _ (hN z) a b)
  have m0 : m ≠ 0 := by rcases hm with rfl | rfl; exacts [one_ne_zero, ht0Impl]
  have valuationLeOne : ∀ (v : Valuation F Γ) {y : F}, y ≠ 0 → v y ≠ 0 := fun v y hy => (Valuation.ne_zero_iff _).2 hy
  unfold existsMatrixTrace lamToNNReal
  rcases lt_trichotomy (logLeNatAbs ((C.S z).finsuppStrictBound t)) 0 with hl | hl | hl
  ·
    have valuationLtOne_10 : (C.S z).w d t < 1 := zLtOne (valuationLeOne _ ht0Impl) (by rw [(C.S z).size]; exact hl)
    have e1 : m = 1 := by
      rcases hm with rfl | rfl
      · rfl
      · rw [max_eq_left valuationLtOne_10.le] at h; exact absurd h valuationLtOne_10.ne
    subst e1
    simp only [one_pow, div_one, max_eq_left hl.le, mul_zero, sub_zero, if_neg (not_lt.2 hl.le), implies_true,
      and_self]
  · have fl := flat (C.S z) ht0Impl hns hl
    have w1Impl : (C.S z).finsuppStrictBound t = 1 := mvPolynomialEqAeval_8 (valuationLeOne _ ht0Impl) one_ne_zero (by rw [hl, valueEqZero_15]) (by rw [(C.S z).hPrimrecSuccEqZero, normRightCongrRight])
    refine ⟨?_, fun d'' => ?_⟩
    · rw [powEqMul_29 k (valuationLeOne _ hg0) (valuationLeOne _ m0), hl, max_self, mul_zero, sub_zero]
      rcases hm with rfl | rfl
      · rw [Valuation.map_one, valueEqZero_15, mul_zero, sub_zero]
      · rw [w1Impl, valueEqZero_15, mul_zero, sub_zero]
    · rw [primrecSuccIdentity_145 k (valuationLeOne _ hg0) (valuationLeOne _ m0), if_neg (by rw [hl]; exact lt_irrefl _), mul_zero, sub_zero]
      rcases hm with rfl | rfl
      · rw [Valuation.map_one, normRightCongrRight, mul_zero, sub_zero]
      · rw [fl d'', normRightCongrRight, mul_zero, sub_zero]
  ·
    have oneIdentity_150 : 1 < (C.S z).w d t := oneLtA (valuationLeOne _ ht0Impl) (by rw [(C.S z).size]; exact hl)
    have e1 : m = t := by
      rcases hm with rfl | rfl
      · rw [Valuation.map_one, max_eq_right oneIdentity_150.le] at h; exact absurd h.symm oneIdentity_150.ne'
      · rfl
    subst e1
    refine ⟨?_, fun d'' => ?_⟩
    · rw [powEqMul_29 k (valuationLeOne _ hg0) (valuationLeOne _ ht0Impl), max_eq_right hl.le]
    · rw [primrecSuccIdentity_145 k (valuationLeOne _ hg0) (valuationLeOne _ ht0Impl), if_pos hl]

theorem powLtOne_15 (hN : ∀ x, InfDetFinDimData K (C.S x).finsuppStrictBound) {t g m : F} (k : ℕ) (ht0Impl : t ≠ 0) (hg0 : g ≠ 0)
    (hb : g ∈ base ∧ t ∈ base) (hT : ∀ δ, g ∈ algebraMapIff δ ∧ t ∈ algebraMapIff δ ∧ t⁻¹ ∈ algebraMapIff δ)
    (hEvalGtInl : ∀ δ, g / m ^ k ∈ algebraMapIff δ) (hgl : g ∈ placeMax K t k) (hmax : ∀ z, existsMatrixTrace (C.S z) g t k ≤ 0)
    (hlast : ∀ e e', C.Edge e e' → ∀ g ∈ algebraMapIff ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
      (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1)
    (hm : m = 1 ∨ m = t) {c : K} (hc : ‖c‖ ≤ 1) {e1 e2 : Σ x, (C.S x).Dir} (hs : MatrixTranslateIsSymmPhaseCases C t e1 e2)
    (hI : (C.S e1.1).w e1.2 m = max 1 ((C.S e1.1).w e1.2 t))
    (hvImpl : (C.S e1.1).w e1.2 (g / m ^ k - ι c) < 1) : (C.S e2.1).w e2.2 (g / m ^ k - ι c) < 1 := by
  cases hs with
  | edge he =>
    refine hlast _ _ he _ (hEvalGtInl _) c ?_ hvImpl
    rw [show g / m ^ k = (g / m ^ k - ι c) + ι c by ring]
    exact (Valuation.map_add _ _ _).trans (max_le hvImpl.le (logBound_5 _ (hN _) hc _))
  | toFunInvFun d d' hz =>
    dsimp only at hI hvImpl ⊢
    rename_i z
    have m0 : m ≠ 0 := by rcases hm with rfl | rfl; exacts [one_ne_zero, ht0Impl]
    have x0 : g / m ^ k ≠ 0 := div_ne_zero hg0 (pow_ne_zero _ m0)
    have valuationLeOne : ∀ (v : Valuation F Γ) {y : F}, y ≠ 0 → v y ≠ 0 := fun v y hy => (Valuation.ne_zero_iff _).2 hy
    obtain ⟨hlg, subgroupZMod_3⟩ := cNePolynomial C hN k ht0Impl hg0 hm hz hI
    have hflatImpl : ∀ z : C.V, ¬ ValuationCondition_21 C t z → logLeNatAbs ((C.S z).finsuppStrictBound t) = 0 → ∀ d, primrecSucc ((C.S z).w d t) = 0 :=
      fun z hz h0 d => by rw [flat (C.S z) ht0Impl (fun ⟨a, b⟩ => hz (valuationInProof_8 _ (hN z) a b)) h0 d, normRightCongrRight]
    rcases (hmax z).lt_or_eq with hp | hp
    · have xl : ∀ d'', (C.S z).w d'' (g / m ^ k) < 1 := fun d'' =>
        zLtOne (valuationLeOne _ x0) (by rw [(C.S z).size, hlg]; exact hp)
      have cl : (C.S z).w d (ι c) < 1 := by
        rw [show ι c = g / m ^ k - (g / m ^ k - ι c) by ring]
        exact (Valuation.map_sub _ _ _).trans_lt (max_lt (xl d) hvImpl)
      exact (Valuation.map_sub _ _ _).trans_lt (max_lt (xl d') (valuationIff_14 _ cl d'))
    · have hmax' : ∀ z', existsMatrixTrace (C.S z') g t k ≤ existsMatrixTrace (C.S z) g t k := fun z' => (hmax z').trans hp.symm.le
      have hHmaxIdentity := relativeInequalityAt_15 C k hg0 ht0Impl hmax' hflatImpl hz hb hT hgl
      have x1 : ∀ d'', (C.S z).w d'' (g / m ^ k) ≤ 1 := fun d'' =>
        aLeOne (valuationLeOne _ x0) (by rw [(C.S z).size, hlg, hp]) (by rw [subgroupZMod_3, hHmaxIdentity])
      obtain ⟨c', hc'⟩ := (C.S z).regular _ x1
      have l' : ∀ d'', (C.S z).w d'' (g / m ^ k - ι c') < 1 := fun d'' => oneStrictBound_2 (S := C.S z) d'' hc'
      have cd : (C.S z).w d (ι (c' - c)) < 1 := by
        rw [map_sub, show ι c' - ι c = (g / m ^ k - ι c) - (g / m ^ k - ι c') by ring]
        exact (Valuation.map_sub _ _ _).trans_lt (max_lt hvImpl (l' d))
      have hContDiffOnEqBy := valuationIff_14 _ cd d'
      rw [map_sub] at hContDiffOnEqBy
      rw [show g / m ^ k - ι c = (g / m ^ k - ι c') + (ι c' - ι c) by ring]
      exact (Valuation.map_add _ _ _).trans_lt (max_lt (l' d') hContDiffOnEqBy)
end steps

section mulEqCard
variable [IsUltrametricDist K] [IsAlgClosed K] {base : Set F} {algebraMapIff : (F → F) → Set F}
  {C : Complex 2 K F D base algebraMapIff}

theorem completionIdentityGt (core : Core C) (hN : ∀ x, InfDetFinDimData K (C.S x).finsuppStrictBound) (hc : ∀ x, LevelSeven.PrimrecSuccBaseCondition (C.S x) ∅) {t : F}
    (hcov : ∀ w ∈ valuationInProof K t, ∃ x, (C.S x).finsuppStrictBound.IsEquiv w) (x0 : {x // ValuationCondition_21 C t x}) (G : Set (ℕ × F))
    (hD : D t ≠ 0) (h1 : (1 : F) ∈ base) (htbImpl : t ∈ base) (hBaseMembership : ∀ s ∈ G, s.2 ∈ base)
    (hT : ∀ δ, t ∈ algebraMapIff δ ∧ t⁻¹ ∈ algebraMapIff δ ∧ ∀ s ∈ G, s.2 ∈ algebraMapIff δ ∧ s.2 / t ^ s.1 ∈ algebraMapIff δ)
    (hlast : ∀ e e', C.Edge e e' → ∀ g ∈ algebraMapIff ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
      (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1) :
    (fieldIdentity hc hcov x0).SignIdentityWittVectorCondition G := by
  rintro ⟨k, g⟩ hs hgl hle
  dsimp only at hgl hle ⊢
  have ht0Impl : t ≠ 0 := fun h => hD (by rw [h, map_zero])
  have tendstoFilter_6 : ∀ δ, t ∈ algebraMapIff δ ∧ t⁻¹ ∈ algebraMapIff δ := fun δ => ⟨(hT δ).1, (hT δ).2.1⟩
  have hDirRelation : ∀ {m : F}, m = 1 ∨ m = t → ∀ {e1 e2 : Σ x, (C.S x).Dir}, Relation.TransGen (MatrixTranslateIsSymmPhaseCases C t) e1 e2 →
      (C.S e1.1).w e1.2 m = max 1 ((C.S e1.1).w e1.2 t) → (C.S e2.1).w e2.2 m = max 1 ((C.S e2.1).w e2.2 t) :=
by
    intro m hm e1 e2 p h
    exact singleTail (P := fun e : (Σ x, (C.S x).Dir) => (C.S e.1).w e.2 m = max 1 ((C.S e.1).w e.2 t))
      (fun _ _ s h => maxIdentity_31 C hN ht0Impl tendstoFilter_6 hm s h) p h
  have mem : ∀ {m : F}, m ∈ ({1, t} : Set F) → m = 1 ∨ m = t := fun hm => by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hm
  by_cases hg0 : g = 0
  · subst hg0
    refine ⟨fun x d => by rw [Valuation.map_zero]; exact zero_le', fun e e' he m hm h => ⟨hDirRelation (mem hm) he h, 0, ?_, ?_⟩⟩
    · rw [zero_div, map_zero, sub_zero, Valuation.map_zero]; exact zero_lt_one
    · rw [zero_div, map_zero, sub_zero, Valuation.map_zero]; exact zero_lt_one
  have hExpIdentity_3 : ∀ δ, g ∈ algebraMapIff δ ∧ t ∈ algebraMapIff δ ∧ t⁻¹ ∈ algebraMapIff δ := fun δ => ⟨((hT δ).2.2 _ hs).1, (hT δ).1, (hT δ).2.1⟩
  have hb : g ∈ base ∧ t ∈ base := ⟨hBaseMembership _ hs, htbImpl⟩
  have le1Impl : ∀ x, ValuationCondition_21 C t x → (C.S x).finsuppStrictBound g ≤ 1 := fun x hx => by
    have := hle _ hx 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this
  have hlg : ∀ x, ValuationCondition_21 C t x → logLeNatAbs ((C.S x).finsuppStrictBound g) ≤ 0 := fun x hx =>
    valueNonpos_10 ((Valuation.ne_zero_iff _).2 hg0) (le1Impl x hx)
  have hmax := isLocallyConstantInProof C core hN k hg0 hD h1 hb hExpIdentity_3 hgl hlg
  have g1 : ∀ (x : {x // ValuationCondition_21 C t x}) d, (C.S x.1).w d g ≤ max 1 ((C.S x.1).w d t) ^ k := fun x d =>
    maxBound_188 C k ht0Impl hg0 hb hExpIdentity_3 hgl hmax x.2 (le1Impl _ x.2) d
  refine ⟨fun x d => g1 x d, fun e e' he m hm h => ?_⟩
  change (C.S e.1.1).w e.2 m = max 1 ((C.S e.1.1).w e.2 t) at h
  change (C.S e'.1.1).w e'.2 m = max 1 ((C.S e'.1.1).w e'.2 t) ∧ ∃ c : K,
    (C.S e.1.1).w e.2 (g / m ^ k - ι c) < 1 ∧ (C.S e'.1.1).w e'.2 (g / m ^ k - ι c) < 1
  have hm' := mem hm
  have m0 : m ≠ 0 := by rcases hm' with rfl | rfl; exacts [one_ne_zero, ht0Impl]
  have hEvalGtInl : ∀ δ, g / m ^ k ∈ algebraMapIff δ := fun δ => by
    rcases hm' with rfl | rfl
    · rw [one_pow, div_one]; exact ((hT δ).2.2 _ hs).1
    · exact ((hT δ).2.2 _ hs).2
  have st : (C.S e.1.1).w e.2 (g / m ^ k) ≤ 1 := by
    have hw : (C.S e.1.1).w e.2 m ≠ 0 := (Valuation.ne_zero_iff _).2 m0
    rw [map_div₀, Valuation.map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ hw))]
    have := g1 e.1 e.2; rwa [← h] at this
  obtain ⟨c, hcvImpl⟩ := (C.S e.1.1).value e.2 _ st
  have hc : ‖c‖ ≤ 1 := by
    refine normLeOneInProof_21 (C.S e.1.1) (hN _) (d := e.2) ?_
    rw [show ι c = g / m ^ k - (g / m ^ k - ι c) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le st hcvImpl.le)
  have res := singleTail (P := fun e : (Σ x, (C.S x).Dir) => (C.S e.1).w e.2 m = max 1 ((C.S e.1).w e.2 t) ∧
      (C.S e.1).w e.2 (g / m ^ k - ι c) < 1)
    (fun _ _ s ⟨hI, hvImpl⟩ => ⟨maxIdentity_31 C hN ht0Impl tendstoFilter_6 hm' s hI,
      powLtOne_15 C hN k ht0Impl hg0 hb hExpIdentity_3 hEvalGtInl hgl hmax hlast hm' hc s hI hvImpl⟩) he ⟨h, hcvImpl⟩
  exact ⟨res.1, c, hcvImpl, res.2⟩
end mulEqCard

end Arithmetic.TwoAdicEighthPowers.SupportMonomialCondition_2
