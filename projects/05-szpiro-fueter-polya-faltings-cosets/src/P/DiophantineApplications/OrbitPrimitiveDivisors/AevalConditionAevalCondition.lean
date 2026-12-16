module
public import P.DiophantineApplications.OrbitPrimitiveDivisors.IsHomogeneous

@[expose] public section

noncomputable section

namespace Corollaries

open MvPolynomial IsHomogeneousSquarefreeCondition

namespace FormMvPolynomialHomogeneousFormData

variable {F : Type} [Field F] {d : ℕ} (f : FormMvPolynomialHomogeneousFormData F d) (β : F)

def AevalCondition_13 (i : ℕ) (a : AlgebraicClosure F) : Prop :=
  aeval ![a, 1] (f.mvPolynomialInProof_110 β i) = 0 ∧ ∀ s < i, aeval ![a, 1] (f.mvPolynomialInProof_110 β s) ≠ 0

def AevalConditionAevalCondition_3 (i : ℕ) (a : AlgebraicClosure F) : Prop :=
  f.AevalCondition_13 β i a ∧ aeval ![a, 1] (pderiv 0 (f.mvPolynomialInProof_110 β i)) ≠ 0

theorem iEqJ_6 {i j : ℕ} {a : AlgebraicClosure F} (hi : f.AevalCondition_13 β i a)
    (hj : f.AevalCondition_13 β j a) : i = j := by
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact hj.2 i h hi.1
  · exact hi.2 j h hj.1

theorem aevalConditionGe {E : Set (AlgebraicClosure F)} (hE : E.Finite) :
    ∃ L, ∀ i ≥ L, ∀ a ∈ E, ¬ f.AevalCondition_13 β i a := by
  have hfin : {i | ∃ a ∈ E, f.AevalCondition_13 β i a}.Finite := by
    refine (hE.biUnion fun a _ => Set.Subsingleton.finite (s := {i | f.AevalCondition_13 β i a})
      fun i hi j hj => f.iEqJ_6 β hi hj).subset ?_
    rintro i ⟨a, ha, h⟩
    exact Set.mem_biUnion ha h
  obtain ⟨L, hL⟩ := hfin.bddAbove
  exact ⟨L + 1, fun i hi a ha h => by have := hL ⟨a, ha, h⟩; omega⟩


theorem algebraMapIdentity_505 (k : ℕ) (x : Fin 2 → F) :
    algebraMap F (AlgebraicClosure F) ∘ (f.apply^[k] x) = f.algebraicClosureInProof_5^[k] (algebraMap F _ ∘ x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    funext e
    simp only [Function.comp_apply, apply, algebraicClosureInProof_5]
    rw [MvPolynomial.aeval_algebraMap_apply]
    rfl

theorem aevalIdentity_261 (s k : ℕ) (x : Fin 2 → AlgebraicClosure F) :
    aeval (f.algebraicClosureInProof_5^[k] x) (f.mvPolynomialInProof_110 β s) = aeval x (f.mvPolynomialInProof_110 β (s + k)) := by
  rw [addEqBind, aeval_bind₁, aevalEqPow_2]

theorem powNeAevalCondition : ∃ L, ∀ i ≥ L, ∀ k, (f.apply^[k] ![β, 1]) 1 ≠ 0 →
    ¬ f.AevalCondition_13 β i (algebraMap F _ (natDegreeLtDerivative (f.apply^[k] ![β, 1]))) := by
  set b : Fin 2 → AlgebraicClosure F := ![algebraMap F _ β, 1] with hb
  have key : ∀ i k, (f.apply^[k] ![β, 1]) 1 ≠ 0 →
      f.AevalCondition_13 β i (algebraMap F _ (natDegreeLtDerivative (f.apply^[k] ![β, 1]))) →
      aeval b (f.mvPolynomialInProof_110 β (i + k)) = 0 ∧ ∀ s < i, aeval b (f.mvPolynomialInProof_110 β (s + k)) ≠ 0 := by
    intro i k hk h
    have hz : f.algebraicClosureInProof_5^[k] b = algebraMap F _ ∘ (f.apply^[k] ![β, 1]) := by
      rw [algebraMapIdentity_505]
      congr 1
      funext e
      fin_cases e <;> simp [hb]
    have hz1Impl : (f.algebraicClosureInProof_5^[k] b) 1 ≠ 0 := by simpa [hz] using hk
    have hAlgebraicClosureIdentity_5 : f.algebraicClosureInProof_5^[k] b = (f.algebraicClosureInProof_5^[k] b) 1 •
        ![algebraMap F _ (natDegreeLtDerivative (f.apply^[k] ![β, 1])), 1] := by
      rw [hz]
      funext e
      fin_cases e
      · simp only [Function.comp_apply, natDegreeLtDerivative, map_div₀, Pi.smul_apply, smul_eq_mul]
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        field_simp [by simpa using hk]
      · simp
    have hscImpl : ∀ s, aeval b (f.mvPolynomialInProof_110 β (s + k)) = (f.algebraicClosureInProof_5^[k] b) 1 ^ d ^ s *
        aeval ![algebraMap F _ (natDegreeLtDerivative (f.apply^[k] ![β, 1])), 1] (f.mvPolynomialInProof_110 β s) := by
      intro s
      rw [← aevalIdentity_261, ← aevalEqAlgebraMap_2
        (f.isHomogeneousInProof_16 β s), ← hAlgebraicClosureIdentity_5]
    exact ⟨by rw [hscImpl, h.1, mul_zero], fun s hs => by
      rw [hscImpl]
      exact mul_ne_zero (pow_ne_zero _ hz1Impl) (h.2 s hs)⟩
  by_cases hper : ∃ m, 1 ≤ m ∧ aeval b (f.mvPolynomialInProof_110 β m) = 0
  · obtain ⟨m, hm1, hm⟩ := hper
    have hy : f.algebraicClosureInProof_5^[m] b = (f.algebraicClosureInProof_5^[m] b) 1 • b := by
      have hT := hm
      rw [show m = 0 + m by simp, ← aevalIdentity_261] at hT
      simp only [mvPolynomialInProof_110, mvPolynomialInProof_90, map_sub, map_mul, aeval_X, aeval_C] at hT
      funext e
      fin_cases e
      · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, hb,
          Matrix.cons_val_zero]
        linear_combination hT
      · simp [hb]
    have hmul : ∀ q, aeval b (f.mvPolynomialInProof_110 β (q * m)) = 0 := by
      intro q
      induction q with
      | zero => simp [hb, mvPolynomialInProof_110, mvPolynomialInProof_90]
      | succ q ih =>
        rw [Nat.succ_mul, ← aevalIdentity_261, hy,
          aevalEqAlgebraMap_2 (f.isHomogeneousInProof_16 β _), ih, mul_zero]
    refine ⟨m + 1, fun i hi k hk h => ?_⟩
    obtain ⟨-, hminImpl⟩ := key i k hk h
    have h1 : k < k / m * m + m := Nat.lt_div_mul_add (by omega)
    have h2 : k / m * m ≤ k := Nat.div_mul_le_self k m
    refine hminImpl ((k / m + 1) * m - k) (by rw [Nat.succ_mul]; omega) ?_
    rw [show (k / m + 1) * m - k + k = (k / m + 1) * m by rw [Nat.succ_mul]; omega]
    exact hmul _
  · push Not at hper
    exact ⟨1, fun i hi k hk h => hper (i + k) (by omega) (key i k hk h).1⟩

theorem natDegreeEqIsCoprime {i D : ℕ} {s : Finset (AlgebraicClosure F)}
    (hs : ∀ a ∈ s, f.AevalConditionAevalCondition_3 β i a) (hD : D ≤ s.card) (hNeInProof : s.Nonempty)
    (hfwdImpl : ∀ k, (f.apply^[k] ![β, 1]) 1 ≠ 0 →
      ¬ f.AevalCondition_13 β i (algebraMap F _ (natDegreeLtDerivative (f.apply^[k] ![β, 1])))) :
    ∃ g h : Polynomial F, D ≤ g.natDegree ∧ f.MonicSeparableCondition β i g ∧
      pNeTotalDegree (f.mvPolynomialInProof_110 β i) = g * h ∧ IsCoprime g h := by
  classical
  set P := pNeTotalDegree (f.mvPolynomialInProof_110 β i) with hPdef
  set Q := Polynomial.derivative P * ∏ s ∈ Finset.range i, pNeTotalDegree (f.mvPolynomialInProof_110 β s) with hQEqAdd
  have hQ : ∀ a : AlgebraicClosure F, Polynomial.aeval a Q ≠ 0 ↔
      Polynomial.aeval a (Polynomial.derivative P) ≠ 0 ∧
        ∀ s < i, Polynomial.aeval a (pNeTotalDegree (f.mvPolynomialInProof_110 β s)) ≠ 0 := fun a => by
    simp [hQEqAdd, Finset.prod_ne_zero_iff]
  obtain ⟨a₀, ha₀⟩ := hNeInProof
  have hP0 : P ≠ 0 := fun h => (hs a₀ ha₀).2 (by
    rw [← aevalIdentity_70, ← polynomialEqPderiv, ← hPdef, h]; simp)
  set g := ((UniqueFactorizationMonoid.normalizedFactors P).filter fun q => IsCoprime q Q).prod
    with hgdef
  have oneLeExpExp : ∀ a : AlgebraicClosure F, Polynomial.aeval a g = 0 ↔
      Polynomial.aeval a P = 0 ∧ Polynomial.aeval a Q ≠ 0 := fun a => by
    rw [hgdef, map_multiset_prod, Multiset.prod_eq_zero_iff]
    constructor
    · rintro hmem
      obtain ⟨q, hq, hqa⟩ := Multiset.mem_map.1 hmem
      obtain ⟨hq, hcop⟩ := Multiset.mem_filter.1 hq
      refine ⟨Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero
        (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq) hqa, ?_⟩
      exact ((Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F (AlgebraicClosure F) q
        Q).1 hcop a).resolve_left (not_not.mpr hqa)
    · rintro ⟨hPa, hQa⟩
      have hprodImpl : Polynomial.aeval a (UniqueFactorizationMonoid.normalizedFactors P).prod = 0 :=
        Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero
          (UniqueFactorizationMonoid.prod_normalizedFactors hP0).symm.dvd hPa
      rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at hprodImpl
      obtain ⟨q, hq, hqa⟩ := Multiset.mem_map.1 hprodImpl
      have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq
      have hcop : IsCoprime q Q := (Irreducible.coprime_iff_not_dvd hirr).2 fun hdvd =>
        hQa (Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hqa)
      exact Multiset.mem_map.2 ⟨q, Multiset.mem_filter.2 ⟨hq, hcop⟩, hqa⟩
  have hmonic : g.Monic := by
    rw [hgdef, ← Multiset.map_id' (Multiset.filter _ _)]
    refine Polynomial.monic_multiset_prod_of_monic _ _ fun q hq => ?_
    have hq := (Multiset.mem_filter.1 hq).1
    rw [← UniqueFactorizationMonoid.normalize_normalized_factor q hq]
    exact Polynomial.monic_normalize
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq).ne_zero
  obtain ⟨h, hgh⟩ : g ∣ P := (Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)).trans
    (UniqueFactorizationMonoid.prod_normalizedFactors hP0).dvd
  have hderiv : ∀ a : AlgebraicClosure F, Polynomial.aeval a g = 0 →
      Polynomial.aeval a (Polynomial.derivative g) * Polynomial.aeval a h ≠ 0 := fun a ha => by
    have := ((hQ a).1 ((oneLeExpExp a).1 ha).2).1
    rwa [hgh, Polynomial.derivative_mul, map_add, map_mul, map_mul, ha, zero_mul,
      add_zero] at this
  have hcop : ∀ p : Polynomial F, (∀ a : AlgebraicClosure F, Polynomial.aeval a g = 0 →
      Polynomial.aeval a p ≠ 0) → IsCoprime g p := fun p hp =>
    (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F (AlgebraicClosure F) g p).2 fun a =>
      (em (Polynomial.aeval a g = 0)).elim (fun ha => Or.inr (hp a ha)) Or.inl
  refine ⟨g, h, ?_, ⟨hmonic, ?_, ⟨h, hgh⟩, fun t ht => ?_, fun k hk hc => ?_⟩, hgh, ?_⟩
  · refine hD.trans ((Finset.card_le_card
      (t := (g.map (algebraMap F (AlgebraicClosure F))).roots.toFinset) fun a ha => ?_).trans
      ((Multiset.toFinset_card_le _).trans ?_))
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots', Polynomial.IsRoot.def,
        Polynomial.eval_map_algebraMap]
      refine ⟨Polynomial.map_ne_zero hmonic.ne_zero, (oneLeExpExp a).2 ⟨?_, (hQ a).2 ⟨?_, ?_⟩⟩⟩
      · rw [hPdef, aevalIdentity_70]
        exact (hs a ha).1.1
      · rw [hPdef, polynomialEqPderiv, aevalIdentity_70]
        exact (hs a ha).2
      · intro t ht
        rw [aevalIdentity_70]
        exact (hs a ha).1.2 t ht
    · exact (Polynomial.card_roots' _).trans (Polynomial.natDegree_map _).le
  · exact hcop _ fun a ha => left_ne_zero_of_mul (hderiv a ha)
  · exact hcop _ fun a ha => ((hQ a).1 ((oneLeExpExp a).1 ha).2).2 t ht
  · apply hfwdImpl k hk
    have hz : Polynomial.aeval (algebraMap F (AlgebraicClosure F)
        (natDegreeLtDerivative (f.apply^[k] ![β, 1]))) g = 0 := by
      rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, hc, map_zero]
    obtain ⟨hPa, hQa⟩ := (oneLeExpExp _).1 hz
    refine ⟨by rwa [hPdef, aevalIdentity_70] at hPa, fun t ht => ?_⟩
    rw [← aevalIdentity_70]
    exact ((hQ _).1 hQa).2 t ht
  · exact hcop _ fun a ha => right_ne_zero_of_mul (hderiv a ha)

end FormMvPolynomialHomogeneousFormData

end Corollaries
