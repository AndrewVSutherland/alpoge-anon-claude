module
public import P.ThetaNullHeights.SymmetricForms.LiftCondition
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition
open MvPolynomial Arithmetic.V.EffectiveForm NumberField Height Module Fintype Matrix

theorem boundedDegree {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem boundedDegree_7 {σ : Type} {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : NatDegreeBoundedDegreeCondition g q) : NatDegreeBoundedDegreeCondition g' q :=
  ⟨hq.1.trans h, fun k => boundedDegree h (hq.2 k)⟩

theorem exceptionalInProof {σ F : Type} [CommRing F] {e e' : ℕ} (h : e ≤ e') {t : σ → F}
    (ht : Exceptional e t) : Exceptional e' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, boundedDegree h hb, hz⟩

theorem exceptionalGtAlgebraMap {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {e : ℕ} {t : σ → A}
    (ht : Exceptional e t) : Exceptional e (f ∘ t) := by
  obtain ⟨H, h0, hb, hz⟩ := ht
  refine ⟨H, h0, hb, ?_⟩
  have : aeval (f ∘ t) H = f (aeval t H) := by
    rw [aeval_def, aeval_def, eval₂_comp_left]
    congr 1
    exact RingHom.ext_int _ _
  rw [this, hz, map_zero]

theorem hspanDiteTrue {σ : Type} {g g' : ℕ} (h : g ≤ g') {I : Ideal (MvPolynomial σ ℤ)}
    (hI : EffectiveAlgebra.MvPolynomialTermMonomialIhaCases g I) : EffectiveAlgebra.MvPolynomialTermMonomialIhaCases g' I := by
  obtain ⟨f, hf, hspanImpl⟩ := hI
  refine ⟨fun j => if hj : (j : ℕ) < g then f ⟨j, hj⟩ else 0, fun j => ?_, fun F hF => ?_⟩
  · by_cases hj : (j : ℕ) < g
    · simp only [hj, dite_true]
      exact ⟨(hf _).1, boundedDegree h (hf _).2⟩
    · simp only [hj, dite_false]
      exact ⟨I.zero_mem, by simp [Bounded]⟩
  · obtain ⟨a, ha⟩ := hspanImpl F hF
    obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial h
    have hle : Ideal.span (Set.range f) ≤ Ideal.span (Set.range fun j : Fin g' =>
        if hj : (j : ℕ) < g then f ⟨j, hj⟩ else 0) := by
      refine Ideal.span_mono ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨⟨j, j.2.trans_le h⟩, ?_⟩
      simp [j.2]
    refine ⟨a, ?_⟩
    have : Nat.factorial g' ^ a • F = ((q ^ a : ℕ) : MvPolynomial σ ℤ) * (Nat.factorial g ^ a • F) := by
      rw [nsmul_eq_mul, nsmul_eq_mul, hq, mul_pow]
      push_cast
      ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (hle ha)

variable {𝒞 : Cone} {g : ℕ} {𝓗 : ConeFintypeDecEqLabelData 𝒞 g}

theorem sizedInProof {s s' : ℕ} (h : s ≤ s') (hS : 𝓗.SizedImpl s) : 𝓗.SizedImpl s' where
  addLtCard := hS.addLtCard.trans h
  formsImpl := ⟨fun f => boundedDegree h (hS.formsImpl.1 f), fun E => boundedDegree h (hS.formsImpl.2.1 E),
    fun a e e' c => boundedDegree h (hS.formsImpl.2.2.1 a e e' c), fun α => boundedDegree h (hS.formsImpl.2.2.2 α)⟩
  generated := hspanDiteTrue h hS.generated
  integral := fun y =>
    let ⟨q, hq, hb, hI⟩ := hS.integral y
    ⟨q, hq, boundedDegree_7 h hb, hI⟩

theorem transLt_4 {b s s' : ℕ} (h : s ≤ s') (hC : 𝓗.PrimeSubfieldCondition b s) : 𝓗.PrimeSubfieldCondition b s' :=
  fun p _ hp => hC p (h.trans_lt hp)

theorem filterCondition_2 {s s' : ℕ} (h : s ≤ s') {E : FieldCharZeroCharZeroQuotData} [DecidableEq E.τ] {ι F : Type} [Fintype ι] [Field F]
    {w : ι → E.K} {a₀ : ι} {T : E.τ → ι} {aevalEqPolynomial : E.τ → Derivation ℚ E.K E.K} {x : ι → F} {v : E.τ → ι → F}
    (hG : FilterCondition s E w a₀ T aevalEqPolynomial x v) : FilterCondition s' E w a₀ T aevalEqPolynomial x v where
  evalEqZero_3 := ⟨hG.evalEqZero_3.1.trans h, hG.evalEqZero_3.2.1.trans h, fun l => exceptionalInProof h (hG.evalEqZero_3.2.2 l)⟩
  one := hG.one
  free := hG.free
  dual := hG.dual
  specialisesGtElim := hG.specialisesGtElim

theorem specialisesInProof_4 {τ τ' K F : Type} [CommRing K] [CommRing F] (f : τ' → τ) {w : τ → K} {w' : τ → F}
    (h : Specialises w w') : Specialises (w ∘ f) (w' ∘ f) := fun P hP => by
  have := h (rename f P) (by rw [aeval_rename]; exact hP)
  rwa [aeval_rename] at this

theorem filterConditionGtInl {s : ℕ} {E : FieldCharZeroCharZeroQuotData} [DecidableEq E.τ] {θ η F : Type} [Fintype θ] [Fintype η] [Field F]
    {w : θ ⊕ η → E.K} {a₀ : θ} {T : E.τ → θ} {aevalEqPolynomial : E.τ → Derivation ℚ E.K E.K} {x : θ ⊕ η → F}
    {v : E.τ → θ ⊕ η → F} (hG : FilterCondition s E w (.inl a₀) (.inl ∘ T) aevalEqPolynomial x v) :
    FilterCondition s E (w ∘ .inl) a₀ T aevalEqPolynomial (x ∘ .inl) (fun t => v t ∘ .inl) where
  evalEqZero_3 := ⟨hG.evalEqZero_3.1, le_trans (by rw [Fintype.card_sum]; exact Nat.le_add_right _ _) hG.evalEqZero_3.2.1,
    fun l => hG.evalEqZero_3.2.2 (.inl l)⟩
  one := hG.one
  free := hG.free
  dual := hG.dual
  specialisesGtElim := by
    have := specialisesInProof_4 (Sum.map Sum.inl (Prod.map id Sum.inl)) hG.specialisesGtElim
    convert this using 1 <;> funext q <;> rcases q with q | q <;> rfl

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition
