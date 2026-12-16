import P.BombieriLangHeights.SearchProcedures.ArithmeticSearchHeightsCondition
import P.PureShimuraVarieties.AdelicGaloisAction.Cardinal

noncomputable section

namespace Arithmetic.SearchHeights.ArithmeticSearchHeightsCondition_5

open MvPolynomial V.SchemeSetting

section Laws

variable {α : Type} [Primcodable α]

theorem encodeInProof_2 {R S : α → (ℕ → ℂ) → Prop} (h : ComputableEncodeBoundCondition R) (e : ∀ a x, R a x ↔ S a x) :
    ComputableEncodeBoundCondition S := by
  obtain ⟨E, hE, hR⟩ := h
  exact ⟨E, hE, fun a x => (e a x).symm.trans (hR a x)⟩

theorem evalIdentity_37 {φ ψ : α → (ℕ → ℂ) → ℂ} (h : VarNatNegPairCases φ) (e : ∀ a x, φ a x = ψ a x) : VarNatNegPairCases ψ := by
  have : φ = ψ := funext fun a => funext fun x => e a x
  exact this ▸ h

theorem computablePredGt_12 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a => f a ≤ g a := by
  obtain ⟨_, h⟩ := Primrec.nat_le
  exact ⟨inferInstance, (h.to_comp.comp (hf.pair hg)).of_eq fun a => by simp⟩

theorem computablePredGt_14 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a => f a < g a := by
  obtain ⟨_, h⟩ := Primrec.nat_lt
  exact ⟨inferInstance, (h.to_comp.comp (hf.pair hg)).of_eq fun a => by simp⟩

end Laws

theorem unfoldSearchProcedureGt {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : ℕ → R) (p : SearchProcedure) :
    φ (p.val x) = p.val (φ ∘ x) := by
  simp only [SearchProcedure.val, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  obtain ⟨b, l⟩ := m
  cases b <;> simp [map_list_prod, List.map_map]

theorem polynomialIdentity_19 {K : Type} [CommRing K] [Algebra ℚ K] (w : SearchProcedure) (u : K) :
    Polynomial.aeval u (w.val fun _ => (Polynomial.X : Polynomial ℚ)) = w.val fun _ => u := by
  have := unfoldSearchProcedureGt (R := Polynomial ℚ) (Polynomial.aeval (R := ℚ) u).toRingHom (fun _ => Polynomial.X) w
  simpa [Function.comp_def] using this

def mvPolynomialEqAeval {R : Type} [Zero R] {N : ℕ} (a : R) (y : Fin N → R) (i : ℕ) : R := (a :: List.ofFn y).getD i 0

@[simp] theorem onePointIdentity_7 {R : Type} [Zero R] {N : ℕ} (a : R) (y : Fin N → R) : mvPolynomialEqAeval a y 0 = a := rfl

theorem addIdentity_416 {R : Type} [Zero R] {N : ℕ} (a : R) (y : Fin N → R) (j : ℕ) :
    mvPolynomialEqAeval a y (j + 1) = if h : j < N then y ⟨j, h⟩ else 0 := by
  simp only [mvPolynomialEqAeval, List.getD_cons_succ]
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, not_lt.mp h]

theorem succAddIdentityEq_2 {R S : Type} [Zero R] [Zero S] {N : ℕ} (f : R → S) (hf : f 0 = 0) (a : R) (y : Fin N → R)
    (i : ℕ) : f (mvPolynomialEqAeval a y i) = mvPolynomialEqAeval (f a) (f ∘ y) i := by
  cases i with
  | zero => rfl
  | succ j => simp only [addIdentity_416]; split_ifs <;> simp [hf]

section Homogeneous

variable {ι : Type} {k : Type} [CommRing k] [Algebra k ℂ]

theorem aevalEqAlgebraMap_2 {P : MvPolynomial ι k} {m : ℕ} (h : P.IsHomogeneous m) (s : ℂ)
    (z : ι → ℂ) : aeval (s • z) P = s ^ m * aeval z P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl := h (mem_support_iff.mp hd)
  have hs : (d.prod fun _ e => s ^ e) = s ^ m := by
    rw [← hdegImpl]
    simp [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod_mul, hs]
  ring

theorem mvPolynomialEqZero_5 {P : MvPolynomial ι k} {z : ι → ℂ}
    (h : ∀ s : ℂ, aeval (s • z) P = 0) (a : ℕ) : aeval z (homogeneousComponent a P) = 0 := by
  set Q : Polynomial ℂ := ∑ i ∈ Finset.range (P.totalDegree + 1),
    Polynomial.monomial i (aeval z (homogeneousComponent i P)) with hQEqAdd
  have hQ : Q = 0 := by
    apply Polynomial.funext
    intro s
    rw [Polynomial.eval_zero, ← h s]
    conv_rhs => rw [← sum_homogeneousComponent P]
    simp only [hQEqAdd, Polynomial.eval_finsetSum, Polynomial.eval_monomial, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [aevalEqAlgebraMap_2 (homogeneousComponent_isHomogeneous i P), mul_comm]
  by_cases ha : a ≤ P.totalDegree
  · have := congrArg (fun q : Polynomial ℂ => q.coeff a) hQ
    simpa [hQEqAdd, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Nat.lt_succ_iff, ha] using this
  · rw [homogeneousComponent_eq_zero a P (not_le.mp ha), map_zero]

end Homogeneous

theorem polynomialEqZero_32 {K : Type} [Field K] [Algebra ℚ K] {p : Polynomial ℚ} (hp : Irreducible p) {u : K}
    (hu : Polynomial.aeval u p = 0) {θ : ℂ} (hθ : Polynomial.aeval θ p = 0) :
    Polynomial.aeval θ (minpoly ℚ u) = 0 := by
  rw [← minpoly.eq_of_irreducible hp hu]
  simp [hθ]

theorem injectiveEqTrace {F : Type} [Field F] [NumberField F] {p : Polynomial ℚ} (hp : Irreducible p) {t : F}
    (ht : Polynomial.aeval t p = 0) {θ : ℂ} (hθ : Polynomial.aeval θ p = 0) : ∃ σ : F →+* ℂ, σ t = θ := by
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval (F := ℚ) (E := F) (K := ℂ)
    (fun s => ⟨Algebra.IsIntegral.isIntegral s, IsAlgClosed.splits _⟩) (polynomialEqZero_32 hp ht hθ)
  exact ⟨φ.toRingHom, hφ⟩

theorem algebraicNumbersEqConj {p : Polynomial ℚ} (hp : Irreducible p) {u θ : ℂ} (hu : Polynomial.aeval u p = 0)
    (hθ : Polynomial.aeval θ p = 0) : ∃ σ : ℂ ≃+* ℂ, σ u = θ := by
  have hint : IsIntegral ℚ u := (show IsAlgebraic ℚ u from ⟨p, hp.ne_zero, hu⟩).isIntegral
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({u} : Set ℂ)) :=
    IntermediateField.adjoin.finiteDimensional hint
  have hc : Countable (IntermediateField.adjoin ℚ ({u} : Set ℂ)) :=
    (Module.finBasis ℚ (IntermediateField.adjoin ℚ ({u} : Set ℂ))).equivFun.injective.countable
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval (F := ℚ)
    (E := IntermediateField.adjoin ℚ ({u} : Set ℂ)) (K := ℂ) (x := IntermediateField.AdjoinSimple.gen ℚ u)
    (fun s => ⟨Algebra.IsIntegral.isIntegral s, IsAlgClosed.splits _⟩)
    (by rw [IntermediateField.minpoly_gen]; exact polynomialEqZero_32 hp hu hθ)
  obtain ⟨σ, hσ⟩ := (SiegelModularVarieties.F.cardinalInProof (IntermediateField.adjoin ℚ ({u} : Set ℂ)).toSubfield hc).1 φ.toRingHom
  exact ⟨σ, (hσ (IntermediateField.AdjoinSimple.gen ℚ u)).trans hφ⟩

end Arithmetic.SearchHeights.ArithmeticSearchHeightsCondition_5
