import P.BombieriLangHeights.SearchProcedures.PrimrecNatAdd

noncomputable section

namespace Arithmetic.SearchHeights.GetDCondition

open MvPolynomial V.SchemeSetting V.EffectiveForm Height

theorem aevalEqEval_3 {σ R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (w : σ → R)
    (P : MvPolynomial σ ℤ) : f (aeval w P) = aeval (f ∘ w) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

def mvPolynomialInProof_719 (T : List ℕ) (D : SearchProcedure) : MvPolynomial ℕ ℤ := D.val (comapEqValuation T X)

theorem aevalIdentity_640 {E : Type} [CommRing E] (T : List ℕ) (D : SearchProcedure) (w : ℕ → E) :
    aeval w (mvPolynomialInProof_719 T D) = D.val (comapEqValuation T w) := by
  have hX : ((aeval w : MvPolynomial ℕ ℤ →ₐ[ℤ] E) : MvPolynomial ℕ ℤ →+* E) ∘ X = w :=
    funext fun i => aeval_X w i
  have h := unfoldSearchProcedureGt ((aeval w : MvPolynomial ℕ ℤ →ₐ[ℤ] E) : MvPolynomial ℕ ℤ →+* E) (comapEqValuation T X) D
  rw [compApplyGetIdentityEq _ (map_zero _), hX] at h
  exact h

def arithmeticSearchHeights {F : Type} [Zero F] {N : ℕ} (y : Fin N → F) (l : ℕ) : F := if h : l < N then y ⟨l, h⟩ else 0

theorem rangeIdentity_199 {F : Type} [Zero F] {N : ℕ} (y : Fin N → F) : comapEqValuation (List.range N) (arithmeticSearchHeights y) = arithmeticSearchHeights y := by
  funext l
  rw [rangeIdentity_15]
  split_ifs with h
  · rfl
  · simp [arithmeticSearchHeights, h]

variable {c : SpacePtsConditionCondition} {N : ℕ} {T : List ℕ} {η x : ℕ → ℂ}

theorem rangeIdentity_274 {F : Type} [Field F] (i : F →+* ℂ) {y : Fin N → F} (hy : ∀ j, i (y j) = x j) :
    i ∘ arithmeticSearchHeights y = comapEqValuation (List.range N) x := by
  funext l
  rw [Function.comp_apply, rangeIdentity_15, arithmeticSearchHeights]
  split_ifs with h
  · exact hy _
  · exact map_zero i

theorem mapZero {e : ℕ} {F : Type} [Field F] (i : F →+* ℂ) (u : Fin T.length → F)
    (hu : ∀ l, i (u l) = x (T.get l)) (h : Exceptional e u) : SubringMulVecCondition e T x := by
  obtain ⟨H, hH, hb, h0⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have h1 := congrArg i h0
  rw [aevalEqEval_3, map_zero] at h1
  rw [← h1]
  congr 2
  funext l
  exact (hu l).symm

theorem mvPolynomialHv (hC : PrimcodableComputableVarREPredData) (hB : MvPolynomialBoundedDegreeCondition) (hvImpl : c.IsAdmissibleImpl N T η) {e : ℕ}
    (he : size c.1 ≤ e) (hD : c.1.val (comapEqValuation T x) = 0) : SubringMulVecCondition e T x := by
  let v : ℕ → MvPolynomial (Fin T.length) ℤ := fun k => if h : k < T.length then X ⟨k, h⟩ else 0
  have hv' : ∀ w : ℕ → ℂ, c.1.val (comapEqValuation T w) = aeval (fun l => w (T.get l)) (c.1.val v) := by
    intro w
    rw [← AlgHom.coe_toRingHom, unfoldSearchProcedureGt]
    congr 1
    funext k
    by_cases h : k < T.length
    · simp [v, h, getIdentity_2 _ _ h]
    · simp [v, h, valueEqZero_754 _ _ (not_lt.1 h)]
  refine ⟨c.1.val v, fun h0 => hvImpl.1 ?_, boundedDegree hB he (hC.bounded c.1 v fun k => ?_), ?_⟩
  · rw [hv' η, h0, map_zero]
  · by_cases h : k < T.length
    · exact Or.inr ⟨⟨k, h⟩, by simp [v, h]⟩
    · exact Or.inl (by simp [v, h])
  · rw [← hv' x]
    exact hD

variable (hvImpl : c.IsAdmissibleImpl N T η) (hT : ∀ i ∈ T, i < N) (hbelow : BelowInProof N η x)
  (hD : c.1.val (comapEqValuation T x) ≠ 0) {F : Type} [Field F] (i : F →+* ℂ) {y : Fin N → F} (hy : ∀ j, i (y j) = x j)

include hvImpl hT hbelow hD hy in
theorem transfer (Φ : MvPolynomial ℕ ℤ)
    (h : aeval (logGtRec (1 / c.1.val (comapEqValuation T η)) (comapEqValuation (List.range N) η)) Φ = 0) :
    aeval (logGtRec (1 / c.1.val (comapEqValuation T (arithmeticSearchHeights y))) (arithmeticSearchHeights y)) Φ = 0 := by
  obtain ⟨k, Ψ, hΨ⟩ := aevalDistinct_22 (mvPolynomialInProof_719 T c.1) Φ
  have hη : aeval (comapEqValuation (List.range N) η) (mvPolynomialInProof_719 T c.1) = c.1.val (comapEqValuation T η) := by
    rw [aevalIdentity_640, rangeIdentity_134 hT]
  have h1 := hΨ ℂ (comapEqValuation (List.range N) η) (by rw [hη]; exact hvImpl.1)
  rw [hη, ← one_div, h, zero_mul] at h1
  let toAffinePoint_50 : MvPolynomial (Fin N) ℤ := aeval (fun l => if h : l < N then X ⟨l, h⟩ else 0) Ψ
  have hMulLeLam : ∀ w : ℕ → ℂ, aeval (fun j : Fin N => w j) toAffinePoint_50 = aeval (comapEqValuation (List.range N) w) Ψ := by
    intro w
    rw [aevalIdentity_52]
    congr 2
    funext l
    rw [rangeIdentity_15]
    split_ifs <;> simp
  have h2 : aeval (comapEqValuation (List.range N) x) Ψ = 0 := by
    rw [← hMulLeLam]
    exact hbelow toAffinePoint_50 (by rw [hMulLeLam]; exact h1.symm)
  have hd : c.1.val (comapEqValuation T (arithmeticSearchHeights y)) ≠ 0 := by
    intro e
    apply hD
    have h5 := congrArg i e
    rw [map_zero, unfoldSearchProcedureGt, compApplyGetIdentityEq _ (map_zero _), rangeIdentity_274 i hy, rangeIdentity_134 hT] at h5
    exact h5
  have h3 : aeval (arithmeticSearchHeights y) Ψ = 0 := by
    apply i.injective
    rw [aevalEqEval_3, rangeIdentity_274 i hy, h2, map_zero]
  have hHcoordEachIdentity : aeval (arithmeticSearchHeights y) (mvPolynomialInProof_719 T c.1) = c.1.val (comapEqValuation T (arithmeticSearchHeights y)) := aevalIdentity_640 _ _ _
  have h4 := hΨ F (arithmeticSearchHeights y) (by rw [hHcoordEachIdentity]; exact hd)
  rw [hHcoordEachIdentity, h3, ← one_div] at h4
  exact (mul_eq_zero.1 h4).resolve_right (pow_ne_zero _ hd)

include hvImpl hT hbelow hD hy in
theorem aevalIdentity_254 (Φ₁ Φ₂ : MvPolynomial ℕ ℤ)
    (h : aeval (logGtRec (1 / c.1.val (comapEqValuation T η)) (comapEqValuation (List.range N) η)) Φ₁ =
      aeval (logGtRec (1 / c.1.val (comapEqValuation T η)) (comapEqValuation (List.range N) η)) Φ₂) :
    aeval (logGtRec (1 / c.1.val (comapEqValuation T (arithmeticSearchHeights y))) (arithmeticSearchHeights y)) Φ₁ = aeval (logGtRec (1 / c.1.val (comapEqValuation T (arithmeticSearchHeights y))) (arithmeticSearchHeights y)) Φ₂ := by
  have := transfer hvImpl hT hbelow hD i hy (Φ₁ - Φ₂) (by rw [map_sub, h, sub_self])
  rwa [map_sub, sub_eq_zero] at this

end Arithmetic.SearchHeights.GetDCondition
