import P.DiophantineApplications.TwoAdicResidueFields.Term4
import P.DiophantineApplications.TwoAdicResidueFields.DirEdge

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers.ArithmeticBoundConditionCondition
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.TwoAdicEighthPowers Arithmetic.TwoAdicEighthPowers.elimInProof_16 Arithmetic.TwoAdicEighthPowers.StdElimCondition Arithmetic.TwoAdicEighthPowers.SupportMonomialCondition_2 Arithmetic.TwoAdicEighthPowers.AlgEtaleCoordinatesCondition

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

variable [IsUltrametricDist K] [IsAlgClosed K] {base : Set F} {algebraMapIff : (F → F) → Set F}
  {C : Complex 2 K F D base algebraMapIff} {submoduleInProof_94 : (F → F) → F} {t : F} {k : ℕ} {θ : ℝ}

theorem submoduleLtOne_3 (hN : ∀ x, InfDetFinDimData K (C.S x).finsuppStrictBound) (hF : FamImpl C submoduleInProof_94 t k θ) (hθ : θ < 0) (ht0Impl : t ≠ 0)
    {m : F} (hm : m = 1 ∨ m = t) {z : C.V} {d : (C.S z).Dir}
    (hI : (C.S z).w d m = max 1 ((C.S z).w d t)) (hz : ¬ ValuationCondition_21 C t z ∨ logLeNatAbs ((C.S z).finsuppStrictBound t) = 0) (d' : (C.S z).Dir) :
    (C.S z).finsuppStrictBound ((submoduleInProof_94 ((C.S z).δ d') - submoduleInProof_94 (C.S z).δ0) / m ^ k) < 1 := by
  by_cases h0 : submoduleInProof_94 ((C.S z).δ d') - submoduleInProof_94 (C.S z).δ0 = 0
  · rw [h0, zero_div, map_zero]; exact zero_lt_one
  have cl := hF.cl z d'
  rcases cl with c | c
  · exact absurd ((Valuation.zero_iff _).1 c) h0
  have m0 : m ≠ 0 := by rcases hm with rfl | rfl; exacts [one_ne_zero, ht0Impl]
  have n := (Valuation.ne_zero_iff (C.S z).finsuppStrictBound).2 (div_ne_zero h0 (pow_ne_zero k m0))
  refine zLtOne n ?_
  rcases hz with hz | hz
  · rw [(cNePolynomial C hN k ht0Impl h0 hm hz hI).1]; unfold existsMatrixTrace; linarith
  · have matrixInProof_26 : (C.S z).finsuppStrictBound t ≠ 0 := (Valuation.ne_zero_iff _).2 ht0Impl
    have lm : logLeNatAbs ((C.S z).finsuppStrictBound m) = 0 := by
      rcases hm with rfl | rfl
      · rw [map_one, valueEqZero_15]
      · exact hz
    rw [powEqMul_29 k ((Valuation.ne_zero_iff _).2 h0) ((Valuation.ne_zero_iff _).2 m0)]
    rw [hz, max_self, mul_zero, add_zero] at c
    rw [lm, mul_zero, sub_zero]; linarith

theorem subLtOne_32 {w : Valuation F Γ} {a b : F} (ha : w a < 1) (hb : w b < 1) : w (a - b) < 1 :=
  lt_of_le_of_lt (w.map_sub a b) (max_lt ha hb)
theorem addLtOne_5 {w : Valuation F Γ} {a b : F} (ha : w a < 1) (hb : w b < 1) : w (a + b) < 1 :=
  lt_of_le_of_lt (w.map_add a b) (max_lt ha hb)

theorem submoduleLtOne_2 (hN : ∀ x, InfDetFinDimData K (C.S x).finsuppStrictBound) (hF : FamImpl C submoduleInProof_94 t k θ) (hθ : θ < 0) (ht0Impl : t ≠ 0) (htbImpl : t ∈ base)
    {m : F} (hm : m = 1 ∨ m = t) (hEvalGtInl : ∀ δ, submoduleInProof_94 δ / m ^ k ∈ algebraMapIff δ) (hb : ∀ z, submoduleInProof_415 C submoduleInProof_94 t k θ z ≤ 0)
    (hlast : ∀ e e', C.Edge e e' → ∀ g ∈ algebraMapIff ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
      (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1)
    {c : K} (hc : ‖c‖ ≤ 1) {e1 e2 : Σ x, (C.S x).Dir} (hs : MatrixTranslateIsSymmPhaseCases C t e1 e2)
    (hI : (C.S e1.1).w e1.2 m = max 1 ((C.S e1.1).w e1.2 t))
    (hvImpl : (C.S e1.1).w e1.2 (submoduleInProof_94 ((C.S e1.1).δ e1.2) / m ^ k - ι c) < 1) :
    (C.S e2.1).w e2.2 (submoduleInProof_94 ((C.S e2.1).δ e2.2) / m ^ k - ι c) < 1 := by
  cases hs with
  | edge he =>
    have hPowEqDivDiv : (C.S e1.1).δ e1.2 = (C.S e2.1).δ e2.2 := (C.edge _ _ he).1
    rw [← hPowEqDivDiv]
    refine hlast _ _ he _ (hEvalGtInl _) c ?_ hvImpl
    rw [show submoduleInProof_94 ((C.S e1.1).δ e1.2) / m ^ k = (submoduleInProof_94 ((C.S e1.1).δ e1.2) / m ^ k - ι c) + ι c by ring]
    exact (Valuation.map_add _ _ _).trans (max_le hvImpl.le (logBound_5 _ (hN _) hc _))
  | @toFunInvFun z d d' hz =>
    dsimp only at hI hvImpl ⊢
    have small : ∀ d1 d2, (C.S z).w d2 ((submoduleInProof_94 ((C.S z).δ d1) - submoduleInProof_94 (C.S z).δ0) / m ^ k) < 1 := fun d1 d2 =>
      oneStrictBound_2 (S := C.S z) d2 (submoduleLtOne_3 hN hF hθ ht0Impl hm hI (Or.inl hz) d1)
    have hNatDegreeStrictBound : (C.S z).w d (submoduleInProof_94 (C.S z).δ0 / m ^ k - ι c) < 1 := by
      rw [show submoduleInProof_94 (C.S z).δ0 / m ^ k - ι c = (submoduleInProof_94 ((C.S z).δ d) / m ^ k - ι c) -
        (submoduleInProof_94 ((C.S z).δ d) - submoduleInProof_94 (C.S z).δ0) / m ^ k by ring]
      exact subLtOne_32 hvImpl (small d d)
    have key : ∀ d2, (C.S z).w d2 (submoduleInProof_94 (C.S z).δ0 / m ^ k - ι c) < 1 := by
      by_cases g0Impl : submoduleInProof_94 (C.S z).δ0 = 0
      · rw [g0Impl, zero_div, zero_sub, Valuation.map_neg] at hNatDegreeStrictBound
        intro d2; rw [g0Impl, zero_div, zero_sub, Valuation.map_neg]; exact valuationIff_14 _ hNatDegreeStrictBound d2
      have sh := cNePolynomial C hN k ht0Impl g0Impl hm hz hI
      have hp : existsMatrixTrace (C.S z) (submoduleInProof_94 (C.S z).δ0) t k ≤ 0 := by
        have := hb z; unfold submoduleInProof_415 at this; rwa [if_neg g0Impl] at this
      have m0 : m ≠ 0 := by rcases hm with rfl | rfl; exacts [one_ne_zero, ht0Impl]
      have quantitativeInProof_4 : ∀ (v : Valuation F Γ), v (submoduleInProof_94 (C.S z).δ0 / m ^ k) ≠ 0 := fun v =>
        (Valuation.ne_zero_iff _).2 (div_ne_zero g0Impl (pow_ne_zero _ m0))
      rcases hp.lt_or_eq with hp | hp
      · have q1Impl : (C.S z).finsuppStrictBound (submoduleInProof_94 (C.S z).δ0 / m ^ k) < 1 := zLtOne (quantitativeInProof_4 _) (by rw [sh.1]; exact hp)
        have cd : (C.S z).w d (ι c) < 1 := by
          rw [show ι c = submoduleInProof_94 (C.S z).δ0 / m ^ k - (submoduleInProof_94 (C.S z).δ0 / m ^ k - ι c) by ring]
          exact subLtOne_32 (oneStrictBound_2 (S := C.S z) d q1Impl) hNatDegreeStrictBound
        exact fun d2 => subLtOne_32 (oneStrictBound_2 (S := C.S z) d2 q1Impl) (valuationIff_14 _ cd d2)
      · have hns : ¬ ((C.S z).finsuppStrictBound t = 1 ∧ ∀ c : K, ¬ (C.S z).finsuppStrictBound (t - ι c) < 1) := fun ⟨a, b⟩ =>
          hz (valuationInProof_8 _ (hN z) a b)
        have hflatImpl : logLeNatAbs ((C.S z).finsuppStrictBound t) = 0 → ∀ d, primrecSucc ((C.S z).w d t) = 0 := fun h0 d => by
          rw [flat (C.S z) ht0Impl hns h0 d, normRightCongrRight]
        have subringInProof_8 : submoduleInProof_415 C submoduleInProof_94 t k θ z = 0 := by unfold submoduleInProof_415; rw [if_neg g0Impl, hp]
        have zero := (submoduleIdentity_130 hF ht0Impl htbImpl hflatImpl (by rw [subringInProof_8]; exact hθ) (fun z' => by rw [subringInProof_8]; exact hb z')).1
        obtain ⟨c', hc'⟩ := (C.S z).regular (submoduleInProof_94 (C.S z).δ0 / m ^ k) fun d'' =>
          aLeOne (quantitativeInProof_4 _) (by rw [(C.S z).size, sh.1, hp]) (by rw [sh.2 d'', zero d''])
        have cd : (C.S z).w d (ι c' - ι c) < 1 := by
          rw [show ι c' - ι c = (submoduleInProof_94 (C.S z).δ0 / m ^ k - ι c) - (submoduleInProof_94 (C.S z).δ0 / m ^ k - ι c') by ring]
          exact subLtOne_32 hNatDegreeStrictBound (oneStrictBound_2 (S := C.S z) d hc')
        rw [← map_sub] at cd
        intro d2
        rw [show submoduleInProof_94 (C.S z).δ0 / m ^ k - ι c = (submoduleInProof_94 (C.S z).δ0 / m ^ k - ι c') + ι (c' - c) by rw [map_sub]; ring]
        exact addLtOne_5 (oneStrictBound_2 (S := C.S z) d2 hc') (valuationIff_14 _ cd d2)
    rw [show submoduleInProof_94 ((C.S z).δ d') / m ^ k - ι c = (submoduleInProof_94 (C.S z).δ0 / m ^ k - ι c) +
      (submoduleInProof_94 ((C.S z).δ d') - submoduleInProof_94 (C.S z).δ0) / m ^ k by ring]
    exact addLtOne_5 (key d') (small d' d')

theorem elimGtSubmodule (hN : ∀ x, InfDetFinDimData K (C.S x).finsuppStrictBound) (hc : ∀ x, LevelSeven.PrimrecSuccBaseCondition (C.S x) ∅)
    (hcov : ∀ w ∈ valuationInProof K t, ∃ x, (C.S x).finsuppStrictBound.IsEquiv w) (x0 : {x // ValuationCondition_21 C t x})
    (hF : FamImpl C submoduleInProof_94 t k θ) (hθ : θ < 0) (ht0Impl : t ≠ 0) (htbImpl : t ∈ base)
    (coefficientNormInProof : ∀ δ, submoduleInProof_94 δ / 1 ^ k ∈ algebraMapIff δ) (tendstoFilter_6 : ∀ δ, submoduleInProof_94 δ / t ^ k ∈ algebraMapIff δ) (hb : ∀ z, submoduleInProof_415 C submoduleInProof_94 t k θ z ≤ 0)
    (hlast : ∀ e e', C.Edge e e' → ∀ g ∈ algebraMapIff ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
      (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1) :
    (elimInProof_16.fieldIdentity hc hcov x0).ValuationCondition k fun x => submoduleInProof_94 (C.S x.1).δ0 := by
  refine ⟨fun x d => submoduleLeMax hF hθ ht0Impl htbImpl hb x.2 d, fun e e' he m hm hI => ?_⟩
  have hm' : m = 1 ∨ m = t := by simpa using hm
  have hEvalGtInl : ∀ δ, submoduleInProof_94 δ / m ^ k ∈ algebraMapIff δ := by rcases hm' with rfl | rfl; exacts [coefficientNormInProof, tendstoFilter_6]
  have hTT : ∀ δ, t ∈ algebraMapIff δ ∧ t⁻¹ ∈ algebraMapIff δ := fun δ => ⟨(hF.tm δ).2.1, (hF.tm δ).2.2⟩
  obtain ⟨x, d⟩ := e
  obtain ⟨x', d'⟩ := e'
  change (C.S x.1).w d m = max 1 ((C.S x.1).w d t) at hI
  change Relation.TransGen (MatrixTranslateIsSymmPhaseCases C t) ⟨x.1, d⟩ ⟨x'.1, d'⟩ at he
  change (C.S x'.1).w d' m = max 1 ((C.S x'.1).w d' t) ∧ ∃ c : K,
    (C.S x.1).w d (submoduleInProof_94 (C.S x.1).δ0 / m ^ k - ι c) < 1 ∧ (C.S x'.1).w d' (submoduleInProof_94 (C.S x'.1).δ0 / m ^ k - ι c) < 1
  have m0 : m ≠ 0 := by rcases hm' with rfl | rfl; exacts [one_ne_zero, ht0Impl]
  have scaledMinorValuationRatio : (C.S x.1).w d m ≠ 0 := (Valuation.ne_zero_iff _).2 m0
  have start : (C.S x.1).w d (submoduleInProof_94 (C.S x.1).δ0 / m ^ k) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 scaledMinorValuationRatio) _), hI]
    exact submoduleLeMax hF hθ ht0Impl htbImpl hb x.2 d
  obtain ⟨c, hcvImpl⟩ := (C.S x.1).value d _ start
  have hc1 : ‖c‖ ≤ 1 := by
    refine normLeOneInProof_21 _ (hN _) (d := d) ?_
    rw [show ι c = submoduleInProof_94 (C.S x.1).δ0 / m ^ k - (submoduleInProof_94 (C.S x.1).δ0 / m ^ k - ι c) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le start hcvImpl.le)
  have analyticAtInProof : ∀ y : {x // ValuationCondition_21 C t x}, logLeNatAbs ((C.S y.1).finsuppStrictBound t) = 0 := fun y => by rw [oneIdentity_83 y.2, valueEqZero_15]
  refine ⟨?_, c, hcvImpl, ?_⟩
  · exact singleTail (fun a b h hh => maxIdentity_31 C hN ht0Impl hTT hm' h hh) he hI
  · have P : ∀ a b : Σ x, (C.S x).Dir, MatrixTranslateIsSymmPhaseCases C t a b →
        ((C.S a.1).w a.2 m = max 1 ((C.S a.1).w a.2 t) ∧ (C.S a.1).w a.2 (submoduleInProof_94 ((C.S a.1).δ a.2) / m ^ k - ι c) < 1) →
        ((C.S b.1).w b.2 m = max 1 ((C.S b.1).w b.2 t) ∧ (C.S b.1).w b.2 (submoduleInProof_94 ((C.S b.1).δ b.2) / m ^ k - ι c) < 1) :=
      fun a b h hh => ⟨maxIdentity_31 C hN ht0Impl hTT hm' h hh.1, submoduleLtOne_2 hN hF hθ ht0Impl htbImpl hm' hEvalGtInl hb hlast hc1 h hh.1 hh.2⟩
    have s0 : (C.S x.1).w d (submoduleInProof_94 ((C.S x.1).δ d) / m ^ k - ι c) < 1 := by
      rw [show submoduleInProof_94 ((C.S x.1).δ d) / m ^ k - ι c = (submoduleInProof_94 (C.S x.1).δ0 / m ^ k - ι c) +
        (submoduleInProof_94 ((C.S x.1).δ d) - submoduleInProof_94 (C.S x.1).δ0) / m ^ k by ring]
      exact addLtOne_5 hcvImpl (oneStrictBound_2 (S := C.S x.1) d (submoduleLtOne_3 hN hF hθ ht0Impl hm' hI (Or.inr (analyticAtInProof x)) d))
    obtain ⟨hI', hv'⟩ := singleTail P he ⟨hI, s0⟩
    dsimp only at hI' hv'
    rw [show submoduleInProof_94 (C.S x'.1).δ0 / m ^ k - ι c = (submoduleInProof_94 ((C.S x'.1).δ d') / m ^ k - ι c) -
      (submoduleInProof_94 ((C.S x'.1).δ d') - submoduleInProof_94 (C.S x'.1).δ0) / m ^ k by ring]
    exact subLtOne_32 hv' (oneStrictBound_2 (S := C.S x'.1) d' (submoduleLtOne_3 hN hF hθ ht0Impl hm' hI' (Or.inr (analyticAtInProof x')) d'))

end Arithmetic.TwoAdicEighthPowers.ArithmeticBoundConditionCondition
