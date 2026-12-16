import P.FunctionFieldValuations.UltraproductFunctionFields.BoundedDegree

noncomputable section
namespace Arithmetic.FunctionFieldValuations.SubringMapsCondition
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open SmoothCurve SmoothCurve.NodalFamilyLemmas SmoothCurve.FamilyHeightBounds

namespace CastInvNatKaehlerDifferentialTheory
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {q : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}
  {x y : X} {U : ValuationSubring L}

theorem toPIdentity (h : Value q f a) (h' : Value q f b) : a = b := by
  obtain ⟨φ, e, -⟩ := (locInProof_2.restrictInProof X L q).1
  obtain ⟨_, rfl⟩ := (e _ _).1 h
  obtain ⟨_, rfl⟩ := (e _ _).1 h'
  rfl

theorem ex (h : f ∈ localRing (comapAlgebraMap q)) : ∃ a, Value q f a := by
  obtain ⟨s, rfl⟩ := h
  exact ⟨_, s, rfl, rfl⟩

theorem mul (h : Value q f a) (h' : Value q g b) : Value q (f * g) (a * b) := by
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s * t, map_mul _ _ _, map_mul _ _ _⟩

theorem pow (h : Value q f a) (n : ℕ) : Value q (f ^ n) (a ^ n) := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact ⟨s ^ n, map_pow _ _ _, map_pow _ _ _⟩

theorem ackMembership : Value q 1 1 := ⟨1, map_one _, map_one _⟩

theorem evalIff_8 (h : Value q f a) : a ≠ 0 ↔ IsUnitAt (comapAlgebraMap q) f := by
  obtain ⟨φ, e, u⟩ := (locInProof_2.restrictInProof X L q).1
  obtain ⟨_, rfl⟩ := (e _ _).1 h
  exact u _

theorem fderivIdentity (h : Value q f a) (h0 : a ≠ 0) : Value q f⁻¹ a⁻¹ := by
  have u := (evalIff_8 h).1 h0
  obtain ⟨b, hb⟩ := ex u.2.2
  have := mul h hb
  rw [mul_inv_cancel₀ u.1] at this
  rwa [← eq_inv_of_mul_eq_one_right (toPIdentity this ackMembership)]

theorem le (h : x ⤳ y) : localRing y ≤ localRing x := (locInProof_2.restrictInProof_2 X).2.1 y x h

theorem isUnitIdentity (h : x ⤳ y) (u : IsUnitAt y f) : IsUnitAt x f := ⟨u.1, le h u.2.1, le h u.2.2⟩

theorem mulNeZeroMulMem (h : IsUnitAt y f) (h' : IsUnitAt y g) : IsUnitAt y (f * g) :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, by rw [mul_inv]; exact mul_mem h.2.2 h'.2.2⟩

theorem xDistinct (h : IsUnitAt y f) : IsUnitAt y f⁻¹ := ⟨inv_ne_zero h.1, h.2.2, by rw [inv_inv]; exact h.2.1⟩

theorem filterEventually {c : X → X.functionField} (h : ArithmeticConeCondition c) (s : x ⤳ y) : IsUnitAt x (c y / c x) :=
  (Filter.Eventually.filter_mono s (h y)).self_of_nhds

theorem valueNeZero_92 {c : X → X.functionField} (h : ArithmeticConeCondition c) (y : X) : c y ≠ 0 :=
  fun e => (h y).self_of_nhds.1 (by simp [e])

theorem valuationEqOne (h : a ≠ 0) (m : a ∈ U) (m' : a⁻¹ ∈ U) : U.valuation a = 1 := by
  have := (U.valuation_le_one_iff _).2 m'
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using h))] at this
  exact le_antisymm ((U.valuation_le_one_iff _).2 m) this

theorem coeffMemE (h : ∃ z ∈ U, Value q f z) (v : Value q f a) : a ∈ U := by
  obtain ⟨z, m, e⟩ := h
  exact toPIdentity e v ▸ m

theorem valuationEqOne_39 (n : CondSuccCondition q U y) (u : IsUnitAt y f) (v : Value q f a) : U.valuation a = 1 :=
  have h := (evalIff_8 v).2 (isUnitIdentity n.1 u)
  valuationEqOne h (coeffMemE (n.2 _ u.2.1) v) (coeffMemE (n.2 _ u.2.2) (fderivIdentity v h))

theorem hom (O : X.Opens) (g : genericPoint X ∈ O) (h : comapAlgebraMap q ∈ O) :
    ∃ ρ : Γ(X, O) →+* L, ∀ s, Value q (X.presheaf.germ O _ g s) (ρ s) := by
  obtain ⟨ρ, e⟩ := ((locInProof_2.restrictInProof_3 X O L).1 q).1 h
  exact ⟨ρ, fun s => ((locInProof_2.restrictInProof X L q).2.1 O g s _ h).2 (((e s).1 _).2 rfl)⟩

theorem bGt : ValuationBoundLocalRingCondition := filterUpwardsMemNhds locInProof_2

variable {K : Type} [Field K] [Algebra K L] {Φ : WeilFamily} {d : Derivation K L L} (S : NumberFieldCloseLogHeightSetupData Φ d)

theorem valuationLtOne_4 (h : RationalPointInProof U) : ∃ y, CondSuccCondition S.q U y :=
  locInProof_2.restrictInProof_143 Φ.X (Φ.π ≫ Φ.b) L S.q U fun n => by
    have := h ((n : ℚ)⁻¹)
    rwa [Rat.cast_inv_nat] at this

theorem existsLocalRingValuationBound : ∃ f ∈ localRing (comapAlgebraMap S.q), ∃ e, Φ.SubgroupEquivBoxPminData (Φ.valuationBound_8 (comapAlgebraMap S.q)) f e ∧ IsUnitAt (comapAlgebraMap S.q) e := by
  obtain ⟨f, m, e, s, u⟩ := S.smooth
  have v := ((bGt Φ.toPointedFamily).2.2 _).2.2 S.off
  refine ⟨f, m, e * Φ.f (comapAlgebraMap S.q), s.trans ?_, mulNeZeroMulMem u v⟩
  rw [PointedFamily.valuationBound_8, mul_assoc, mul_div_cancel₀ _ v.1]

variable {S} {γ : Φ.X → L} {y : Φ.X}

theorem size (g : S.BaseCondition_2 γ) (n : CondSuccCondition S.q U y) : S.CardNatAbsCondition U (γ y) := by
  obtain ⟨T, m, s⟩ := (g y n.1).2.2.2
  exact s U fun f h => n.2 f (m f h)

theorem valuationIdentity_5 (g : S.BaseCondition_2 γ) (n : comapAlgebraMap S.q ⤳ y) {f e : Φ.K} (s : Φ.SubgroupEquivBoxPminData (Φ.valuationBound_8 y) f e) (h : Value S.q f a)
    (h' : Value S.q e b) (U : ValuationSubring L) : U.valuation (d a) = U.valuation b * U.valuation (γ y) := by
  have := congrArg U.valuation ((g y n).2.2.1 f e a b s h h')
  rwa [map_pow, map_pow, pow_left_inj₀ zero_le zero_le Φ.pos.ne', map_mul] at this

end CastInvNatKaehlerDifferentialTheory
end Arithmetic.FunctionFieldValuations.SubringMapsCondition
