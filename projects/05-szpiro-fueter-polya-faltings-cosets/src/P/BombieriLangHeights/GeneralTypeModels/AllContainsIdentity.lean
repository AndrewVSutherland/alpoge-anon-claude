module

public import P.BombieriLangHeights.GeneralTypeModels.MvPolynomial3

@[expose] public section

noncomputable section

namespace Arithmetic.V.SchemeSetting.ContainsIffMemToFinsuppSupportTheory

open MvPolynomial Encodable Arithmetic.V.EffectiveForm

section zipWithConsCons

lemma supportedMembership_11 {N : ℕ} (b : MvPolynomial (Fin N) ℤ) :
    rename (Fin.val : Fin N → ℕ) b ∈ supported ℤ (Set.Iio N) := by
  rw [mem_supported]
  refine (Finset.coe_subset.2 (vars_rename _ _)).trans ?_
  intro t ht
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ht
  obtain ⟨i, -, rfl⟩ := ht
  exact i.2

lemma spanUnivIdentity_7 {α β : Type} (p : β → α → Bool) (l : List α)
    (h : ∀ x ∈ l, ∃ y, p y x = true) :
    ∃ spanUniv_3 : List β, spanUniv_3.length = l.length ∧ (spanUniv_3.zip l).all (fun q => p q.1 q.2) = true := by
  induction l with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons x l ih =>
    obtain ⟨y, hy⟩ := h x List.mem_cons_self
    obtain ⟨spanUniv_3, hlen, hallImpl⟩ := ih fun x' hx' => h x' (List.mem_cons_of_mem _ hx')
    exact ⟨y :: spanUniv_3, by simp [hlen], by simp [hy, hallImpl]⟩

variable (hL : SearchProcedureMvPolynomialCondition)
include hL

lemma mvPolynomialEqZipWith (p q : List SearchProcedure) :
    mvPolynomialInProof_243 (SearchProcedure.inlIdentity_2 p q) = (List.zipWith (fun r s => mvPolynomialInProof_243 r * mvPolynomialInProof_243 s) p q).sum := by
  induction p generalizing q with
  | nil => simp [SearchProcedure.inlIdentity_2, SearchProcedure.val]
  | cons r p ih =>
    cases q with
    | nil => simp [SearchProcedure.inlIdentity_2, SearchProcedure.val]
    | cons s q =>
      have := ih q
      simp only [SearchProcedure.inlIdentity_2] at this ⊢
      rw [List.zipWith_cons_cons, List.flatten_cons, mvPolynomialIdentity_123 hL, mvPolynomialIdentity_141 hL, this,
        List.zipWith_cons_cons, List.sum_cons]

lemma mvPolynomialIdentity_224 {m : ℕ} (c d : Fin m → SearchProcedure) :
    mvPolynomialInProof_243 (SearchProcedure.inlIdentity_2 (List.ofFn c) (List.ofFn d)) = ∑ i, mvPolynomialInProof_243 (c i) * mvPolynomialInProof_243 (d i) := by
  rw [mvPolynomialEqZipWith hL]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.zipWith_cons_cons, List.sum_cons, Fin.sum_univ_succ,
      ih]


lemma mvPolynomialIdentity_529 {m : ℕ} (c : Fin m → SearchProcedure) (q : List SearchProcedure) (hq : q.length = m) :
    mvPolynomialInProof_243 (SearchProcedure.inlIdentity_2 (List.ofFn c) q) =
      ∑ i : Fin m, mvPolynomialInProof_243 (c i) * mvPolynomialInProof_243 (q[(i : ℕ)]'(by omega)) := by
  rw [mvPolynomialEqZipWith hL]
  induction m generalizing q with
  | zero => simp
  | succ m ih =>
    cases q with
    | nil => simp at hq
    | cons s q =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hq
      rw [List.ofFn_succ, List.zipWith_cons_cons, List.sum_cons, Fin.sum_univ_succ,
        ih (fun i => c i.succ) q hq]
      rfl

lemma certIdentity {K : Type} [Field K] (N : ℕ) (ζ : ℕ → K) (W : SearchProcedure)
    (fr : List (SearchProcedure × SearchProcedure))
    (hD : ∀ d : Fin fr.length, mvPolynomialInProof_243 fr[d].1 ∈ supported ℤ (Set.Iio N))
    (hp : ∀ d : Fin fr.length, mvPolynomialInProof_243 fr[d].2 ∈ supported ℤ (Set.Iio (N + 1)))
    (aevalMvPolynomial_21 : ∀ d : Fin fr.length, aeval ζ (mvPolynomialInProof_243 fr[d].1) ≠ 0) (hPolynomialGtAlgebraMap : aeval ζ (mvPolynomialInProof_243 W) = 0)
    (hζ : ∀ d : Fin fr.length,
      aeval ζ (mvPolynomialInProof_243 fr[d].1) * ζ (N + 1 + d) = aeval ζ (mvPolynomialInProof_243 fr[d].2))
    (hkerImpl : ∀ f ∈ supported ℤ (Set.Iio (N + 1)), aeval ζ f = 0 → mvPolynomialInProof_243 W ∣ f)
    (q : SearchProcedure) (hq : mvPolynomialInProof_243 q ∈ supported ℤ (Set.Iio (N + 1 + fr.length)))
    (hq0Impl : aeval ζ (mvPolynomialInProof_243 q) = 0) :
    ∃ cert : SearchProcedure × List SearchProcedure, cert.1.allContainsSearchProcedure N = true ∧
      ((cert.1.mul q).intermediateFieldGt (SearchProcedure.inlIdentity_2 cert.2
        (SearchProcedureCarrier_2.equations (W, fr, [], [], []) N))).allCountP = true := by
  classical
  obtain ⟨E, hE, hMvPolynomial_46, hmem⟩ := existsMvPolynomialSupported N fr.length ζ (mvPolynomialInProof_243 W)
    (fun d => mvPolynomialInProof_243 fr[d].1) (fun d => mvPolynomialInProof_243 fr[d].2) hD hp aevalMvPolynomial_21 hPolynomialGtAlgebraMap hζ hkerImpl _ hq hq0Impl
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hmem
  obtain ⟨matrixZModEqEval, hAevalIdentity_20, hZipWithConsCons⟩ := mvPolynomialEqAllContains hL E N [] (by
    intro i hi
    left
    have := (mem_supported.1 hE) hi
    simpa using this)
  choose rc hrc using fun i => encIdentity hL (c i)
  refine ⟨(matrixZModEqEval, List.ofFn rc), ?_, ?_⟩
  · simp only [SearchProcedure.allContainsSearchProcedure, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨hZipWithConsCons, ?_⟩
    have : ¬ matrixZModEqEval.allCountP = true := by
      rw [mvPolynomialEqZero_7 hL, hAevalIdentity_20]
      rintro rfl
      simp at hMvPolynomial_46
    simpa using this
  · rw [mvPolynomialEqZero_7 hL, mvPolynomialIdentity_100 hL, mvPolynomialIdentity_141 hL, sub_eq_zero, hAevalIdentity_20, ← hc]
    rw [mvPolynomialIdentity_529 hL rc _ (by simp [SearchProcedureCarrier_2.equations])]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    congr 1
    · simp [SearchProcedureCarrier_2.equations, (hrc 0).1]
    · refine Finset.sum_congr rfl fun d _ => ?_
      have heq : (SearchProcedureCarrier_2.equations (W, fr, [], [], []) N)[(d.succ : ℕ)]'(by
          simp [SearchProcedureCarrier_2.equations]) = (fr[d].1.mul [(false, [N + 1 + (d : ℕ)])]).intermediateFieldGt fr[d].2 := by
        simp [SearchProcedureCarrier_2.equations]
      have hX : mvPolynomialInProof_243 [(false, [N + 1 + (d : ℕ)])] = X (N + 1 + d) := by simp [SearchProcedure.val]
      rw [heq, (hrc d.succ).1, Fin.cons_succ, mvPolynomialIdentity_100 hL, mvPolynomialIdentity_141 hL, hX]

lemma allContainsIdentity {K : Type} [Field K] [CharZero K] (a B : ℕ) (ζ : ℕ → K)
    (ch : List ℕ) (hch : ∀ i ∈ ch, a ≤ i ∧ i < B) (hALeB : a ≤ B) (x : Fin ch.length → K)
    (hxz : ∀ j, x j * ζ ch[j] = 1)
    (hcov : ∀ O : ValuationSubring K, (∀ c ∈ gen fun i : Fin a => ζ i, c ∈ O) → ∃ j, x j ∈ O) :
    ∃ e P : SearchProcedure, e.allContainsSearchProcedure a = true ∧ P.allContains a ch = true ∧
      P.all (fun m => m.2.any (a ≤ ·)) = true ∧
      mvPolynomialInProof_243 (e.intermediateFieldGt P) ∈ supported ℤ (Set.Iio B) ∧ aeval ζ (mvPolynomialInProof_243 (e.intermediateFieldGt P)) = 0 := by
  classical
  obtain ⟨e₀, he₀, g, hg, hgeImpl⟩ := aevalNeMvPolynomial (fun i : Fin a => ζ i) x
    (fun j => ζ ch[j]) hxz hcov
  set ι : Fin a ⊕ Fin ch.length → ℕ := Sum.elim (fun i => (i : ℕ)) fun j => ch[j]
  have hι : ζ ∘ ι = Sum.elim (fun i : Fin a => ζ i) fun j => ζ ch[j] := by
    funext i
    rcases i with i | i <;> rfl
  have hByIdentity_869 : ∀ i ∈ (rename ι g).vars, i < a ∨ i ∈ ch := by
    intro i hi
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (vars_rename ι g hi)
    rcases k with k | k
    · exact Or.inl k.2
    · exact Or.inr (List.getElem_mem _)
  obtain ⟨re, hreImpl, hRename_5⟩ := mvPolynomialEqAllContains hL (rename (Fin.val : Fin a → ℕ) e₀) a [] (by
    intro i hi
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ e₀ hi)
    exact Or.inl k.2)
  obtain ⟨toLocInProof_2, asIdealInProof_4, hEncIdentityRename⟩ := encIdentity hL (rename ι g)
  have hAevalIdentity_140 : aeval ζ (mvPolynomialInProof_243 re) = aeval (fun i : Fin a => ζ i) e₀ := by
    rw [hreImpl, aeval_rename]
    rfl
  have hAevalIdentity_139 : aeval ζ (mvPolynomialInProof_243 toLocInProof_2) = aeval (fun i : Fin a => ζ i) e₀ := by
    rw [asIdealInProof_4, aeval_rename, hι, hgeImpl]
  have hspanImpl : rename ι g ∈ Ideal.span (X '' Set.range fun j : Fin ch.length => ch[j]) := by
    have := Ideal.mem_map_of_mem (rename ι : MvPolynomial _ ℤ →ₐ[ℤ] MvPolynomial ℕ ℤ) hg
    rw [Ideal.map_span] at this
    convert this using 2
    ext f
    simp only [Set.mem_image, Set.mem_range, exists_exists_and_eq_and, rename_X]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨_, ⟨j, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨_, ⟨j, rfl⟩, rfl⟩
  refine ⟨re, toLocInProof_2, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SearchProcedure.allContainsSearchProcedure, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨hRename_5, ?_⟩
    have : ¬ re.allCountP = true := by
      rw [mvPolynomialEqZero_7 hL]
      intro h0
      rw [h0, map_zero] at hAevalIdentity_140
      exact he₀ hAevalIdentity_140.symm
    simpa using this
  · simp only [SearchProcedure.allContains, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.contains_iff_mem]
    intro m hm i hi
    refine hByIdentity_869 i ((mem_vars_iff_mem_support i).2 ⟨_, hEncIdentityRename m hm, ?_⟩)
    simpa [Multiset.toFinsupp_support] using hi
  · simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
    intro m hm
    obtain ⟨i, hi, hmi⟩ := (mem_ideal_span_X_image.1 hspanImpl) _ (hEncIdentityRename m hm)
    obtain ⟨j, rfl⟩ := hi
    refine ⟨ch[j], ?_, (hch _ (List.getElem_mem _)).1⟩
    have : (m.2 : Multiset ℕ).count ch[j] ≠ 0 := by simpa [Multiset.toFinsupp_apply] using hmi
    simpa using Multiset.count_ne_zero.1 this
  · rw [mvPolynomialIdentity_100 hL]
    refine Subalgebra.sub_mem _ ?_ ?_
    · rw [hreImpl]
      exact supported_mono (Set.Iio_subset_Iio hALeB) (supportedMembership_11 e₀)
    · rw [asIdealInProof_4, mem_supported]
      intro i hi
      rcases hByIdentity_869 i hi with h | h
      · exact lt_of_lt_of_le h hALeB
      · exact (hch i h).2
  · rw [mvPolynomialIdentity_100 hL, map_sub, hAevalIdentity_140, hAevalIdentity_139, sub_self]

end zipWithConsCons

end Arithmetic.V.SchemeSetting.ContainsIffMemToFinsuppSupportTheory
