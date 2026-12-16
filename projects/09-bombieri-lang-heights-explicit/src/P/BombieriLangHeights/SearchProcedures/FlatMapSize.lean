import P.BombieriLangHeights.SearchProcedures.SpecIdentity

noncomputable section

namespace Arithmetic.SearchHeights.ArithmeticSearchHeightsCondition_3

open MvPolynomial V.SchemeSetting V.EffectiveForm

def l1InProof {τ : Type} (P : MvPolynomial τ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem coeffIdentity_7 {τ : Type} (P : MvPolynomial τ ℤ) {s : Finset (τ →₀ ℕ)} (h : P.support ⊆ s) :
    l1InProof P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem addBound_126 {τ : Type} (P Q : MvPolynomial τ ℤ) : l1InProof (P + Q) ≤ l1InProof P + l1InProof Q := by
  classical
  have h1 := coeffIdentity_7 P (Finset.subset_union_left (s₂ := Q.support))
  have h2 := coeffIdentity_7 Q (Finset.subset_union_right (s₁ := P.support))
  rw [coeffIdentity_7 (P + Q) support_add, h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    rw [show (P + Q).coeff a = P.coeff a + Q.coeff a by simp]
    exact Int.natAbs_add_le _ _

theorem supportIdentity_4 {τ : Type} (P : MvPolynomial τ ℤ) : l1InProof (-P) = l1InProof P := by
  simp [l1InProof]

theorem monomialEqNatAbs {τ : Type} (d : τ →₀ ℕ) : l1InProof (monomial d (1 : ℤ)) = 1 := by
  classical
  simp [l1InProof, support_monomial]

theorem renameIdentity_9 {τ τ' : Type} {f : τ → τ'} (hf : Function.Injective f) (H : MvPolynomial τ ℤ) :
    l1InProof (rename f H) = l1InProof H := by
  classical
  unfold l1InProof
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain f hf]

theorem prodIdentity_103 {τ : Type} (v : ℕ → MvPolynomial τ ℤ) (hvImpl : ∀ i, v i = 0 ∨ ∃ t, v i = X t)
    (L : List ℕ) : (L.map v).prod = 0 ∨
      ∃ d : τ →₀ ℕ, (L.map v).prod = monomial d 1 ∧ (d.sum fun _ e => e) = L.length := by
  induction L with
  | nil => exact Or.inr ⟨0, by simp, by simp⟩
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons]
    rcases hvImpl i with h | ⟨t, ht⟩
    · exact Or.inl (by simp [h])
    rcases ih with h | ⟨d, hd, hdegImpl⟩
    · exact Or.inl (by simp [h])
    refine Or.inr ⟨Finsupp.single t 1 + d, by rw [ht, hd, X, monomial_mul_monomial, one_mul], ?_⟩
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hdegImpl, Finsupp.sum_single_index rfl,
      List.length_cons]
    omega

theorem idealEqCard {τ : Type} (v : ℕ → MvPolynomial τ ℤ) (hvImpl : ∀ i, v i = 0 ∨ ∃ t, v i = X t)
    (b : Bool) (L : List ℕ) :
    ((if b then -1 else 1) * (L.map v).prod).totalDegree ≤ L.length ∧
      l1InProof ((if b then -1 else 1) * (L.map v).prod) ≤ 1 := by
  have hLtInProof_10 : ∀ q : MvPolynomial τ ℤ, (if b then -1 else 1) * q = if b then -q else q := fun q => by
    cases b <;> simp
  rw [hLtInProof_10]
  rcases prodIdentity_103 v hvImpl L with h | ⟨d, hd, hdegImpl⟩
  · rw [h]; cases b <;> simp [l1InProof]
  · rw [hd]
    have h1 : (monomial d (1 : ℤ)).totalDegree ≤ L.length := by
      rw [totalDegree_monomial d one_ne_zero, hdegImpl]
    cases b
    · exact ⟨h1, (monomialEqNatAbs d).le⟩
    · simp only [ite_true]
      rw [totalDegree_neg, supportIdentity_4]
      exact ⟨h1, (monomialEqNatAbs d).le⟩

theorem boundedDegreeSearchHeights {τ : Type} (c : SearchProcedure) (v : ℕ → MvPolynomial τ ℤ) (hvImpl : ∀ i, v i = 0 ∨ ∃ t, v i = X t) :
    Bounded (SearchHeights.size c) (c.val v) := by
  have key : ∀ c : SearchProcedure, (c.val v).totalDegree ≤ SearchHeights.size c ∧ l1InProof (c.val v) ≤ SearchHeights.size c := by
    intro c
    induction c with
    | nil => simp [SearchProcedure.val, SearchHeights.size, l1InProof]
    | cons m c ih =>
      have hv' : SearchProcedure.val v (m :: c) = (if m.1 then -1 else 1) * (m.2.map v).prod + SearchProcedure.val v c := by
        simp [SearchProcedure.val]
      have hs : SearchHeights.size (m :: c) = m.2.length + 1 + SearchHeights.size c := by
        simp [SearchHeights.size]
      obtain ⟨t1, t2⟩ := idealEqCard v hvImpl m.1 m.2
      rw [hv', hs]
      refine ⟨(totalDegree_add _ _).trans (max_le (by omega) (by omega)), (addBound_126 _ _).trans (by omega)⟩
  exact ⟨(key c).1, (key c).2.trans (Nat.lt_two_pow_self).le⟩

theorem renameIdentity_14 (hC : SearchProcedureMvPolynomialCondition) (hE : PrimcodableREPredComputableData) : ∃ l : ℕ → List SearchProcedure, Computable l ∧
    ∀ s, ∀ n ≤ s, ∀ H : MvPolynomial (Fin n) ℤ, Bounded s H → ∃ c ∈ l s, c.val X = rename Fin.val H := by
  obtain ⟨t1, ht1Impl, hCoeffEqAlgebraMap⟩ := hE.flatMapInProof (β := ℕ)
  obtain ⟨t2, ht2Impl, hInfinitePlace_4⟩ := hE.flatMapInProof (β := Bool × List ℕ)
  refine ⟨fun s => (List.range (2 ^ s + 1)).flatMap fun k => t2 ([false, true].flatMap fun b =>
    ((List.range (s + 1)).flatMap fun k => t1 (List.range s, k)).map fun w => (b, w), k), by fun_prop, ?_⟩
  intro s n hn H hH
  obtain ⟨r, hr, hlen, hsupp⟩ := (hC [] []).2.2.2.2.2.2 (rename Fin.val H)
  refine ⟨r, ?_, hr⟩
  simp only [List.mem_flatMap, List.mem_range]
  refine ⟨r.length, ?_, (hInfinitePlace_4 _ _ _).2 ⟨rfl, fun m hm => ?_⟩⟩
  · rw [hlen]
    have := renameIdentity_9 Fin.val_injective H
    unfold l1InProof at this
    rw [this]
    exact Nat.lt_succ_of_le hH.2
  · obtain ⟨b, w⟩ := m
    have hm' := hsupp _ hm
    have hParTop : w.length ≤ s := by
      have h1 := le_totalDegree hm'
      rw [show ((Multiset.toFinsupp (w : Multiset ℕ)).sum fun _ e => e) = w.length from
        Multiset.toFinsupp_sum_eq _] at h1
      exact h1.trans ((totalDegree_rename_le _ _).trans hH.1)
    have hw : ∀ i ∈ w, i < s := by
      classical
      intro i hi
      have hiv : i ∈ (rename Fin.val H).vars :=
        (mem_vars_iff_mem_support i).2 ⟨_, hm', by rw [Multiset.toFinsupp_support]; simpa using hi⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (vars_rename Fin.val H hiv)
      exact j.isLt.trans_le hn
    simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.mem_range]
    exact ⟨b, by cases b <;> simp, w, ⟨w.length, Nat.lt_succ_of_le hParTop,
      (hCoeffEqAlgebraMap _ _ _).2 ⟨rfl, fun i hi => List.mem_range.2 (hw i hi)⟩⟩, rfl⟩

end Arithmetic.SearchHeights.ArithmeticSearchHeightsCondition_3
