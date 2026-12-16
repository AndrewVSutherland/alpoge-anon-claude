import P.TranscendenceValuations.UltraproductPlaces.OfPrimeLocalSubring
import P.TranscendenceValuations.MordellLangCurves.AevalEqPolynomial
set_option autoImplicit false
set_option maxSynthPendingDepth 3


namespace ValuationHeightToolkit
open MvPolynomial IntermediateField Filter FunctionFieldHeights ENNReal
noncomputable section

structure SubringAppAlgCoeMkData (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] where
  w : ℕ → S.ι → Ω
  on : ∀ u, S.subringInProof_3 (w u)
  app : ∀ u, S.eNNRealIdentity (w (u + 1)) = w u
  hom : ∀ u, Hom (colLeSpan AlgebraicClosureCarrier (w u))
  alg : Algebra.IsAlgebraic (S.detIdentity_2 (w 0)) Ω
  Z : Finset Ω
  isAlgebraicAdjoin_20 : ∀ z ∈ Z, IsAlgebraic (adjoin AlgebraicClosureCarrier (totalDegreeEqAeval (w 0))) z
  t : ℕ
  valuePos_5 : 0 < t
  trdeg : algebraicIndependentEqZero AlgebraicClosureCarrier (totalDegreeEqAeval (w 0)) = t
  null : ∀ (e : ℕ) (P : S.R), P.IsHomogeneous e → P ∉ S.I → CompletionCondition {u | aeval (w u) P = 0}
  s : ℕ → Fin (t + 1) → Ω
  inlDualMem : ∀ u a, s u a ∈ Submodule.span AlgebraicClosureCarrier (Set.range (w u))
  dNeAdd : ∀ u i, IsIntegral (Algebra.adjoin AlgebraicClosureCarrier (Set.range (s u))) (w u i)
  D : ℕ → Fin (t + 1) → Derivation AlgebraicClosureCarrier Ω Ω
  dual : ∀ u a b, D u a (s u b) = if a = b then 1 else 0

namespace SubringAppAlgCoeMkData
variable {S : EvenAevalIdentityValuationData AlgebraicClosureCarrier} {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (T : SubringAppAlgCoeMkData S Ω)
def Φ (u : ℕ) : IntermediateField AlgebraicClosureCarrier Ω := adjoin AlgebraicClosureCarrier (totalDegreeEqAeval (T.w u) ∪ T.Z)
def polynomialMvPolynomial_6 (u : ℕ) : IntermediateField AlgebraicClosureCarrier Ω := adjoin AlgebraicClosureCarrier (Set.range (T.w u) ∪ T.Z)
def IsIntegralAdjoinCondition_2 (u : ℕ) (g : Ω) (m : ℤ) : Prop := g / T.s u 0 ^ m ∈ T.Φ u
def Int (u : ℕ) (g : Ω) : Prop := IsIntegral (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u))) g
def A (u n : ℕ) : Submodule AlgebraicClosureCarrier Ω := Submodule.span AlgebraicClosureCarrier {x | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ),
  (∀ p ∈ L, T.Int u p.2.1 ∧ T.IsIntegralAdjoinCondition_2 u p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ n ∧
    (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (n : ℤ) ∧ x = (L.map fun p => aevalEqPolynomial (T.D u) p.1 p.2.1).prod}
def SubmoduleLiftCondition (u β : ℕ) : Prop := ∃ c, ∀ n (a : (Fin T.t →₀ ℕ) →₀ Ω), (∀ α ∈ a.support, α.degree + c ≤ β * n) →
  (∀ g ∈ T.A u n, (a.sum fun α r => r * aevalEqPolynomial (fun i => T.D u i.succ) α.toMultiset.toList g) = 0) → a = 0
structure IntermediateFieldLargePosCoeMkData (s : Set ℕ) (E : ℕ → IntermediateField AlgebraicClosureCarrier Ω) (m β : ℕ) : Prop where
  largeImpl : ¬ CompletionCondition s
  pos : 0 < m
  le : ∀ u ∈ s, E u ≤ T.Φ u
  tr : ∀ u ∈ s, algebraicIndependentEqZero (E u) (totalDegreeEqAeval (T.w u)) = m
  closed : ∀ u ∈ s, ∀ a ∈ T.Φ u, IsAlgebraic (E u) a → a ∈ E u
  rank : ∀ u ∈ s, ∀ n, Module.rank (E u) (Submodule.span (E u) (T.A u n : Set Ω)) ≤ ((β * n + m).choose m : ℕ)
  mono : ∀ b, CompletionCondition {u | u ∈ s ∧ u + b ∈ s ∧ ¬ E u ≤ E (u + b)}

theorem aevalIdentity_357 {ι : Type} [Fintype ι] (P : MvPolynomial ι AlgebraicClosureCarrier) (d : ℕ)
    (hP : P.IsHomogeneous d) (y : ι → Ω) (c : Ω) (hc : c ≠ 0) :
    aeval (fun i => y i / c) P * c ^ d = aeval y P := by
  rw [aeval_eq_eval₂Hom, aeval_eq_eval₂Hom, coe_eval₂Hom, coe_eval₂Hom, eval₂_eq', eval₂_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdegImpl : ∑ i, m i = d := by
    have := hP (mem_support_iff.mp hm)
    have h2 : m.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact this
    rw [← h2, Finsupp.degree_eq_sum]
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  field_simp

theorem aevalMemE_3 {ι : Type} (E : IntermediateField AlgebraicClosureCarrier Ω)
    (P : MvPolynomial ι AlgebraicClosureCarrier) (y : ι → Ω) (hy : ∀ i, y i ∈ E) : aeval y P ∈ E := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact E.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact E.add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact E.mul_mem hp (hy i)

theorem addBound_319 (u : ℕ) : T.Φ u ≤ T.Φ (u + 1) := by
  unfold Φ
  rw [adjoin_le_iff]
  rintro a (⟨i, j, rfl⟩ | ha)
  · set y := T.w (u + 1) with hy
    have hw : ∀ l, T.w u l = aeval y (S.F l) := fun l => by rw [← T.app u]; rfl
    by_cases hj : T.w u j = 0
    · rw [hj, _root_.div_zero]; exact zero_mem _
    obtain ⟨k, hk⟩ : ∃ k, y k ≠ 0 := by
      by_contra h
      push Not at h
      apply hj
      rw [hw j, show y = 0 from funext h, aeval_zero]
      have := (S.isHomogeneousInProof j).coeff_eq_zero (d := 0) (by have := S.two_le; simp; omega)
      rw [constantCoeff, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at *
      simp [this]
    have hmem : ∀ l, (fun l => y l / y k) l ∈ adjoin AlgebraicClosureCarrier (totalDegreeEqAeval y ∪ T.Z) :=
      fun l => subset_adjoin _ _ (Or.inl ⟨l, k, rfl⟩)
    rw [hw i, hw j, ← aevalIdentity_357 (S.F i) S.d (S.isHomogeneousInProof i) y (y k) hk,
      ← aevalIdentity_357 (S.F j) S.d (S.isHomogeneousInProof j) y (y k) hk,
      _root_.mul_div_mul_right _ _ (_root_.pow_ne_zero _ hk)]
    exact div_mem (aevalMemE_3 _ _ _ hmem) (aevalMemE_3 _ _ _ hmem)
  · exact subset_adjoin _ _ (Or.inr ha)

theorem addBound_351 (u : ℕ) : T.polynomialMvPolynomial_6 u ≤ T.polynomialMvPolynomial_6 (u + 1) := by
  unfold polynomialMvPolynomial_6
  rw [adjoin_le_iff]
  rintro a (⟨i, rfl⟩ | ha)
  · have hw : T.w u i = aeval (T.w (u + 1)) (S.F i) := by rw [← T.app u]; rfl
    rw [hw]
    exact aevalMemE_3 _ _ _ fun l => subset_adjoin _           _ (Or.inl ⟨l, rfl⟩)
  · exact subset_adjoin _ _ (Or.inr ha)

theorem leInductionLeRflLe {u u' : ℕ} (h : u ≤ u') : T.Φ u ≤ T.Φ u' :=
  Nat.le_induction le_rfl (fun n _ ih => ih.trans (T.addBound_319 n)) u' h
theorem leInductionLeRflLe_2 {u u' : ℕ} (h : u ≤ u') : T.polynomialMvPolynomial_6 u ≤ T.polynomialMvPolynomial_6 u' :=
  Nat.le_induction le_rfl (fun n _ ih => ih.trans (T.addBound_351 n)) u' h
theorem unfoldAdjoinLeIffLe (u : ℕ) : T.Φ u ≤ T.polynomialMvPolynomial_6 u := by
  unfold Φ polynomialMvPolynomial_6
  rw [adjoin_le_iff]
  rintro a (⟨i, j, rfl⟩ | ha)
  · exact div_mem (subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)) (subset_adjoin _ _ (Or.inl ⟨j, rfl⟩))
  · exact subset_adjoin _ _ (Or.inr ha)
theorem submoduleSpanMem (u a) : T.s u a ∈ T.polynomialMvPolynomial_6 u := by
  have h : Submodule.span AlgebraicClosureCarrier (Set.range (T.w u)) ≤ (T.polynomialMvPolynomial_6 u).toSubalgebra.toSubmodule := by
    rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    exact subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)
  exact h (T.inlDualMem u a)
def placeValuationIdentity (u : ℕ) (a : Fin (T.t + 1)) : T.polynomialMvPolynomial_6 u := ⟨T.s u a, T.submoduleSpanMem u a⟩
def IsPrimitiveRootCondition (u : ℕ) (v : PlaceImpl AlgebraicClosureCarrier (T.polynomialMvPolynomial_6 u)) : Prop := RangePolynomialIdentityCondition (T.placeValuationIdentity u) v ∧ ∃ a : T.polynomialMvPolynomial_6 u, (a : Ω) ∈ T.Φ u ∧ v.valuationIdentity a ≠ 0
def ValuationCondition (u J e₀ θ : ℕ) (v : PlaceImpl AlgebraicClosureCarrier (T.polynomialMvPolynomial_6 u)) : Prop := T.IsPrimitiveRootCondition u v ∧
  (∀ n (g : T.polynomialMvPolynomial_6 u), (g : Ω) ∈ T.A u n → v.WithTopCondition g (-(θ * n : ℕ))) ∧
  ∃ (s : Finset (PlaceImpl AlgebraicClosureCarrier (T.polynomialMvPolynomial_6 (u + J)))) (e f : PlaceImpl AlgebraicClosureCarrier (T.polynomialMvPolynomial_6 (u + J)) → ℕ),
    (∀ w ∈ s, AlgebraMapIntermediateFieldCondition (inclusion (T.leInductionLeRflLe_2 (Nat.le_add_right u J))) w v (e w) ∧ 2 ≤ e w ∧ e w ≤ e₀ ∧
      ∃ ψ : MeasureSubgroupEquivCondition v →ₐ[AlgebraicClosureCarrier] MeasureSubgroupEquivCondition w, (∀ a, ψ (polynomialIdentity v a) = polynomialIdentity w (inclusion (T.leInductionLeRflLe_2 (Nat.le_add_right u J)) a)) ∧
        finrankLeMinpoly ψ = f w) ∧ (T.polynomialMvPolynomial_6 u).relfinrank (T.polynomialMvPolynomial_6 (u + J)) ≤ e₀ * ∑ w ∈ s, e w * f w
def ValuationSubringOverCondition_7 (c : ℕ) : Prop := ∀ (u n q : ℕ) (a : Finset Ω) (g : Ω) (m : ℤ), (∀ x ∈ a, x ∈ T.A u n) → 0 < n → 0 < q → g ≠ 0 →
  T.IsIntegralAdjoinCondition_2 u g m → ¬ ∀ O : ValuationSubring Ω, Over AlgebraicClosureCarrier O →
    O.valuation g * valueGroupInProof O (T.s u) ^ (c * n * q) ≤ a.sup O.valuation ^ q
end SubringAppAlgCoeMkData

end
end ValuationHeightToolkit
