import P.ArithmeticMiyaokaYau.NodalCharts.SmoothCurveHeightOneSpectrum
import P.ArithmeticMiyaokaYau.PlaceIntegrality.MaximalIdealEmb

noncomputable section

namespace Arithmetic.Parshin.DerivationIntermediateFieldCondition

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain SmoothCurve IsLocalRing

theorem le (s : NumberFieldSmoothCurveCondition_13) {F : Type} [Field F] [NumberField F] {C : SmoothCurve F} {h : ℝ} (H : NumberFieldSmoothCurveCondition_21 C h) :
    NumberFieldSmoothCurveCondition_16 C h := fun E _ _ _ C' p S n hp hS =>
  H E C' p S n hp fun l hl => s E C' _ _ (ConeFintypeDecEqLabelData.maximalIdealInProof.comapAtTop _) (hS l hl)

theorem finitePlaceLeInfinitePlace (s : NumberFieldSmoothCurveCondition_13) (h : NumberFieldAddSubmonoidCondition) : ArithmeticCondition_274 :=
  fun g d ε a b => (h g d ε a b).imp fun _ h F _ _ C S N c d e f => le s (h F C S N c d e f)

theorem szpiroConjectureSharpOverField (s : NumberFieldSmoothCurveCondition_13) (h : SzpiroImpl) : ArithmeticCondition_178 :=
  fun g d ε a b => (h g d ε a b).imp fun _ h F _ _ C S N c d e f => le s (h F C S N c d e f)

theorem maximalIdealIdentity (s : NumberFieldSmoothCurveCondition_13) (h : LogDiscrCondition_2) : LogDiscrCondition_3 :=
  fun g d ε a b => (h g d ε a b).imp fun _ h F _ _ C S N c d e f => le s (h F C S N c d e f)

theorem existsSubalgebraDistCondition {F : Type} [Field F] {C : SmoothCurve F} {O : ValuationSubring F} {m : ℕ} (hm : 0 < m)
    (h : SchemeIsIntegralCondition_6 C O m) : ∃ ν : ℕ, SchemeIsIntegralCondition C O (ν / m) ∧ SchemeIsIntegralCondition_4 C O (ν * m) := by
  classical
  obtain ⟨ν, 𝒳, _, t, i, U, ω, c, hM, hA, h⟩ := h
  let p (n : ℕ) : Prop := ∃ (k : Type) (_ : Field k) (o : Spec (.of k) ⟶ Spec (.of O)) (T : Finset (Spec (.of k) ⟶ 𝒳)),
    (∀ p ∈ T, p ≫ t = o ∧ ¬(t.stalkMap (p (closedPoint k))).hom.FormallySmooth) ∧ T.card = n
  have polynomialMvPolynomial (y z) (hz : z ∈ U y) : PolynomialVleftCondition t (U y) (c y • ω) z (if (t.stalkMap z).hom.FormallySmooth then 1 else m) := by
    split_ifs with h'
    exacts [.inl rfl, ((h y).2.2 z hz).2 h']
  obtain ⟨k, _, o, T, hT, e⟩ : p (Nat.findGreatest p ν) :=
    Nat.findGreatest_spec ν.zero_le ⟨F, _, spec O.subtype, ∅, by simp, rfl⟩
  refine ⟨Nat.findGreatest p ν, ⟨ν, 𝒳, _, t, i, _, hM, fun z => by split_ifs <;> omega,
    fun y => ⟨_, _, (h y).1, (h y).2.1, polynomialMvPolynomial y⟩, fun k _ o T hT => ?_⟩, ν, 𝒳, _, t, i, _, U, ω, c, hM,
    fun y => ⟨(h y).1, (h y).2.1, polynomialMvPolynomial y y (h y).1, fun z hz => ((h y).2.2 z hz).1⟩, hA, k, _, o, T, hT, ?_⟩
  · have h1 : (T : Set (Spec (.of k) ⟶ 𝒳)).encard ≤ ν := (Set.encard_le_encard fun p hp => hT p hp).trans (hM.2.2.2.2 k o)
    rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at h1
    rw [Finset.sum_congr rfl fun p hp => by rw [if_neg (hT p hp).2], Finset.sum_const, nsmul_eq_mul, mul_one_div]
    gcongr
    exact Nat.le_findGreatest h1 ⟨k, _, o, T, hT, rfl⟩
  · rw [Finset.sum_congr rfl fun p hp => by rw [if_neg (hT p hp).2], Finset.sum_const, smul_eq_mul, e]

theorem adjoinIntegralClosure (s : NumberFieldSmoothCurveCondition_13) (h : NumberFieldSmoothCurveCondition_28) : NumberFieldSmoothCurveCondition_33 := fun F _ _ g m hg hm =>
  (h F g m hg hm).imp fun _ h => h.imp fun _ h C hC H => h C hC fun l hl =>
    (existsSubalgebraDistCondition (Nat.pos_of_ne_zero fun e => by simp [e] at hm) (H l hl)).imp fun _ h =>
      ⟨h.1, s F C _ _ (ConeFintypeDecEqLabelData.maximalIdealInProof.comapAtTop _) h.2⟩

end Arithmetic.Parshin.DerivationIntermediateFieldCondition
