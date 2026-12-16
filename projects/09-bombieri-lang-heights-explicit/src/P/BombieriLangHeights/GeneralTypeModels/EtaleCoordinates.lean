import P.PureShimuraVarieties.AdelicGaloisAction.MvPolynomialEqAeval

noncomputable section

namespace Arithmetic.SearchHeights.ArithmeticSearchHeightsCondition_5

open MvPolynomial V.SchemeSetting

abbrev ValuationIdentityComapSubmodule : Type := (ℕ × SearchProcedure × List SearchProcedure × List SearchProcedure) × ℕ

def trunc (N : ℕ) (x : ℕ → ℂ) (i : ℕ) : ℂ := if i < N + 1 then x i else 0

def EtaleCoordinates (a : ValuationIdentityComapSubmodule) (x : ℕ → ℂ) : Prop :=
  (a.1.2.1.val fun _ => x 0) = 0 ∧ (∀ c ∈ a.1.2.2.1, c.val (trunc a.1.1 x) = 0) ∧
    (∃ c ∈ a.1.2.2.2, c.val (trunc a.1.1 x) ≠ 0) ∧ x (a.2 + 1) = 1

theorem etaleCoordinates_9 (hDL : PrimcodableComputablePureREPredData) (hAddOrderOfEqN : PrimcodableComputableVarREPredData_2) : ComputableEncodeBoundCondition EtaleCoordinates := by
  have hb : ComputablePred fun p : (ValuationIdentityComapSubmodule × SearchProcedure) × ℕ => p.2 < p.1.1.1.1 + 1 :=
    computablePredGt_14 Computable.snd
      (Computable.succ.comp (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))))
  have htrImpl : VarNatNegPairCases fun (p : (ValuationIdentityComapSubmodule × SearchProcedure) × ℕ) x => trunc p.1.1.1.1 x p.2 :=
    evalIdentity_37 (hAddOrderOfEqN.ite hb (hAddOrderOfEqN.var Computable.snd) (hAddOrderOfEqN.int (f := fun _ => (0 : ℤ)) (Computable.const 0)))
      fun p x => by simp [trunc]
  have hvImpl : VarNatNegPairCases fun (q : ValuationIdentityComapSubmodule × SearchProcedure) x => q.2.val (trunc q.1.1.1 x) :=
    evalIdentity_37 (hAddOrderOfEqN.val (c := Prod.snd) Computable.snd htrImpl) fun q x => rfl
  have h0 := hAddOrderOfEqN.eq hvImpl (hAddOrderOfEqN.int (f := fun _ => (0 : ℤ)) (Computable.const 0))
  have hG : ComputableEncodeBoundCondition fun (a : ValuationIdentityComapSubmodule) x => ∀ c ∈ a.1.2.2.1, c.val (trunc a.1.1 x) = 0 :=
    encodeInProof_2 (hDL.all h0.1 (l := fun a : ValuationIdentityComapSubmodule => a.1.2.2.1)
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))) fun a x => by simp
  have hH : ComputableEncodeBoundCondition fun (a : ValuationIdentityComapSubmodule) x => ∃ c ∈ a.1.2.2.2, c.val (trunc a.1.1 x) ≠ 0 :=
    encodeInProof_2 (hDL.any h0.2 (l := fun a : ValuationIdentityComapSubmodule => a.1.2.2.2)
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))) fun a x => by simp
  have hw : ComputableEncodeBoundCondition fun (a : ValuationIdentityComapSubmodule) x => (a.1.2.1.val fun _ => x 0) = 0 :=
    encodeInProof_2 (hAddOrderOfEqN.eq (hAddOrderOfEqN.val (c := fun a : ValuationIdentityComapSubmodule => a.1.2.1)
      (Computable.fst.comp (Computable.snd.comp Computable.fst))
      (hAddOrderOfEqN.var (f := fun _ : ValuationIdentityComapSubmodule × ℕ => 0) (Computable.const 0)))
      (hAddOrderOfEqN.int (f := fun _ : ValuationIdentityComapSubmodule => (0 : ℤ)) (Computable.const 0))).1 fun a x => by simp
  have h1 : ComputableEncodeBoundCondition fun (a : ValuationIdentityComapSubmodule) x => x (a.2 + 1) = 1 :=
    encodeInProof_2 (hAddOrderOfEqN.eq (hAddOrderOfEqN.var (f := fun a : ValuationIdentityComapSubmodule => a.2 + 1) (Computable.succ.comp Computable.snd))
      (hAddOrderOfEqN.int (f := fun _ : ValuationIdentityComapSubmodule => (1 : ℤ)) (Computable.const 1))).1 fun a x => by simp
  exact encodeInProof_2 (hDL.and hw (hDL.and hG (hDL.and hH h1))) fun a x => Iff.rfl

variable {N : ℕ} {w : SearchProcedure} {G H : List SearchProcedure} {θ : ℂ}

theorem truncEqAdd {x : ℕ → ℂ} : trunc N x = mvPolynomialEqAeval (x 0) (fun j : Fin N => x (j + 1)) := by
  funext i
  cases i with
  | zero => simp [trunc]
  | succ j =>
    rw [addIdentity_416, trunc]
    by_cases h : j < N
    · simp [h]
    · simp [h]

def starRingEndEqPadicAlgCl (θ : ℂ) (N : ℕ) (c : SearchProcedure) : MvPolynomial (Fin N) (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) :=
  c.val (mvPolynomialEqAeval (C (IntermediateField.AdjoinSimple.gen ℚ θ)) X)

theorem aevalEqSum_6 (c : SearchProcedure) (z : Fin N → ℂ) : aeval z (starRingEndEqPadicAlgCl θ N c) = c.val (mvPolynomialEqAeval θ z) := by
  have h := unfoldSearchProcedureGt (aeval z).toRingHom (mvPolynomialEqAeval (C (IntermediateField.AdjoinSimple.gen ℚ θ)) X) c
  have e : (aeval z).toRingHom ∘ mvPolynomialEqAeval (C (IntermediateField.AdjoinSimple.gen ℚ θ)) X = mvPolynomialEqAeval θ z := by
    funext i
    rw [Function.comp_apply, succAddIdentityEq_2 _ (map_zero _)]
    congr 1
    · simp
    · funext j; simp
  rw [starRingEndEqPadicAlgCl, ← e, ← h]
  rfl

theorem rangeIdentity_11 (c : SearchProcedure) (z : Fin N → ℂ) : c.val (mvPolynomialEqAeval θ z) =
    ∑ a ∈ Finset.range ((starRingEndEqPadicAlgCl θ N c).totalDegree + 1), aeval z (homogeneousComponent a (starRingEndEqPadicAlgCl θ N c)) := by
  rw [← aevalEqSum_6, ← map_sum, sum_homogeneousComponent]

theorem aevalEqZero_199 (hG : ∀ c : ℂ, ∀ y ∈ zerosOf θ N G, c • y ∈ zerosOf θ N G) {c : SearchProcedure} (hc : c ∈ G)
    {z : Fin N → ℂ} (hz : z ∈ zerosOf θ N G) (a : ℕ) : aeval z (homogeneousComponent a (starRingEndEqPadicAlgCl θ N c)) = 0 :=
  mvPolynomialEqZero_5 (fun s => by rw [aevalEqSum_6]; exact hG s z hz c hc) a

theorem truncDsimp (logMax_19 : NumberFieldCharZeroCondition_6) (hPG : IntermediateFieldNumberField_2)
    (hw : Irreducible (w.val fun _ => (Polynomial.X : Polynomial ℚ))) (hθ : w.val (fun _ => θ) = 0)
    (hG : ∀ c : ℂ, ∀ y ∈ zerosOf θ N G, c • y ∈ zerosOf θ N G)
    (hH : ∀ c : ℂ, ∀ y ∈ zerosOf θ N H, c • y ∈ zerosOf θ N H)
    (hyp : Hyperbolic.HyperbolicModulo (zerosOf θ N G \ {0}) (zerosOf θ N H)) {b : ℕ} (hb : b < N)
    {x : ℕ → ℂ} (hx : EtaleCoordinates ((N, w, G, H), b) x) (hx0 : x 0 = θ) : CharZeroIntermediateFieldCondition (intermediateFieldRatFunc (N + 1) x) := by
  set y : Fin N → ℂ := fun j => x (j + 1) with hy
  have htrImpl : trunc N x = mvPolynomialEqAeval θ y := by rw [truncEqAdd, hx0]
  obtain ⟨-, hSubalgebraEqLeTrans, ⟨c, hCLeH, hcyImpl⟩, hxb⟩ := hx
  dsimp only at hSubalgebraEqLeTrans hcyImpl hCLeH
  rw [htrImpl] at hSubalgebraEqLeTrans hcyImpl
  have hint : IsIntegral ℚ θ :=
    (show IsAlgebraic ℚ θ from ⟨_, hw.ne_zero, by rw [polynomialIdentity_19]; exact hθ⟩).isIntegral
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) :=
    IntermediateField.adjoin.finiteDimensional hint
  have : NumberField (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) := ⟨⟩
  have hPowEqAeval : y ∈ zerosOf θ N G := hSubalgebraEqLeTrans
  obtain ⟨e, he⟩ : ∃ e, aeval y (homogeneousComponent e (starRingEndEqPadicAlgCl θ N c)) ≠ 0 := by
    by_contra hNeInProof
    push Not at hNeInProof
    exact hcyImpl (by rw [rangeIdentity_11]; exact Finset.sum_eq_zero fun a _ => hNeInProof a)
  have hgen := hPG (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) N (zerosOf θ N G \ {0}) (zerosOf θ N H) y ⟨b, hb⟩ e
    (homogeneousComponent e (starRingEndEqPadicAlgCl θ N c)) hyp hxb (fun z hz0Impl hz => ⟨fun c' hc' => by
      show c'.val (mvPolynomialEqAeval θ z) = 0
      rw [rangeIdentity_11]
      exact Finset.sum_eq_zero fun a _ =>
        hz a _ (homogeneousComponent_isHomogeneous a _) (aevalEqZero_199 hG hc' hPowEqAeval a), hz0Impl⟩)
    (homogeneousComponent_isHomogeneous e _) (fun z hz => aevalEqZero_199 hH hCLeH hz e) he
  have himgImpl : x '' Set.Iio (N + 1) = {θ} ∪ Set.range y := by
    ext z
    constructor
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => exact Or.inl hx0
      | succ j => exact Or.inr ⟨⟨j, by have := Set.mem_Iio.mp hi; omega⟩, rfl⟩
    · rintro (h | ⟨j, rfl⟩)
      · exact ⟨0, Set.mem_Iio.mpr (Nat.succ_pos N), hx0.trans (Set.mem_singleton_iff.mp h).symm⟩
      · exact ⟨j + 1, Set.mem_Iio.mpr (by omega), rfl⟩
  have e1 : (IntermediateField.adjoin (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) (Set.range y)).restrictScalars ℚ =
      intermediateFieldRatFunc (N + 1) x := by
    rw [IntermediateField.adjoin_adjoin_left, intermediateFieldRatFunc, himgImpl]
  exact logMax_19.2 _ _ (IntermediateField.equivOfEq e1).toRingEquiv hgen

theorem polynomialIdentityHx (logMax_19 : NumberFieldCharZeroCondition_6) (hPG : IntermediateFieldNumberField_2) (hDL : PrimcodableComputablePureREPredData) (hAddOrderOfEqN : PrimcodableComputableVarREPredData_2)
    (hw : Irreducible (w.val fun _ => (Polynomial.X : Polynomial ℚ))) (hθ : w.val (fun _ => θ) = 0)
    (hG : ∀ c : ℂ, ∀ y ∈ zerosOf θ N G, c • y ∈ zerosOf θ N G)
    (hH : ∀ c : ℂ, ∀ y ∈ zerosOf θ N H, c • y ∈ zerosOf θ N H)
    (hyp : Hyperbolic.HyperbolicModulo (zerosOf θ N G \ {0}) (zerosOf θ N H)) {b : ℕ} (hb : b < N)
    {x : ℕ → ℂ} (hx : EtaleCoordinates ((N, w, G, H), b) x) : CharZeroIntermediateFieldCondition (intermediateFieldRatFunc (N + 1) x) := by
  obtain ⟨σ, hσ⟩ := algebraicNumbersEqConj hw (by rw [polynomialIdentity_19]; exact hx.1) (by rw [polynomialIdentity_19]; exact hθ)
  have hx' : EtaleCoordinates ((N, w, G, H), b) (σ.toRingHom ∘ x) := (hDL.map (etaleCoordinates_9 hDL hAddOrderOfEqN)) _ x σ.toRingHom hx
  have key := truncDsimp logMax_19 hPG hw hθ hG hH hyp hb hx' (by simp [hσ])
  have e : intermediateFieldRatFunc (N + 1) (σ.toRingHom ∘ x) = (intermediateFieldRatFunc (N + 1) x).map σ.toRingHom.toRatAlgHom := by
    simp only [intermediateFieldRatFunc, IntermediateField.adjoin_map, Set.image_comp]
    rfl
  exact logMax_19.2 _ _ ((IntermediateField.equivOfEq e).trans
    (IntermediateField.equivMap (intermediateFieldRatFunc (N + 1) x) σ.toRingHom.toRatAlgHom).symm).toRingEquiv key

end Arithmetic.SearchHeights.ArithmeticSearchHeightsCondition_5
