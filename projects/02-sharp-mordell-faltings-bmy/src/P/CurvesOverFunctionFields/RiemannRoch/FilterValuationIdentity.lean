import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity

namespace Arithmetic.FunctionFieldCurves

open scoped Classical
open Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

private theorem addNeValuationIdentity_9 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (P : PlaceImpl k F) {u w : F} {m : ℤ}
    (hu : u ≠ 0) (hum : P.valuationIdentity u = m) (hw : P.oneLeFinrank (m + 1) w) :
    u + w ≠ 0 ∧ P.valuationIdentity (u + w) = m := by
  have key : ¬ P.oneLeFinrank (m + 1) (u + w) := by
    intro h
    have h2 : P.oneLeFinrank (m + 1) (u + w - w) := P.subEqAddNeg hM hA h hw
    rw [add_sub_cancel_right] at h2
    rcases h2 with h2 | h2
    · exact hu h2
    · omega
  have hNeInProof : u + w ≠ 0 := fun h => key (Or.inl h)
  refine ⟨hNeInProof, ?_⟩
  have hgeImpl : P.oneLeFinrank m (u + w) := hA k F P m u w (Or.inr hum.ge) (P.leTransInProof (by omega) hw)
  have h1 := (P.valuationIdentityIff hNeInProof).mp hgeImpl
  have h3 : ¬ (m + 1 ≤ P.valuationIdentity (u + w)) := fun h => key (Or.inr h)
  omega

private theorem powMem (hM : PlaceValuationIdentityCondition_2) (hC : PlaceValuationIdentityCondition_3) (P : PlaceImpl k F) {t : F}
    (ht : P.oneLeFinrank 0 t) (n : ℕ) : P.oneLeFinrank 0 (t ^ n) := by
  induction n with
  | zero => simpa using P.algebraMapInProof_4 hC 1
  | succ n ih => simpa [pow_succ] using P.algebraMapInProof_3 hM ih ht

private theorem aevalInProof_63 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) (P : PlaceImpl k F) {x : F}
    (hx : P.oneLeFinrank 0 x) (q : k[X]) : P.oneLeFinrank 0 (aeval x q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hA k F P 0 _ _ hp hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    simpa using P.algebraMapInProof_3 hM (P.algebraMapInProof_4 hC c) (powMem hM hC P hx n)

omit [IrreducibleSubmoduleCondition k F] in
private theorem aevalEqAlgebraMap_71 (x : F) (p : k[X]) :
    aeval x p = algebraMap k F (p.coeff 0) + x * aeval x p.divX := by
  conv_lhs => rw [← Polynomial.X_mul_divX_add p]
  rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, add_comm]

private theorem coeffEqZero_61 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) {x : F}
    {ι : Type} [Fintype ι] (pl : ι → PlaceImpl k F) (a : ι → ℕ) (N : PlaceImpl k F → ℤ) (e : ι → F)
    (hx : ∀ i, (pl i).oneLeFinrank (N (pl i)) x) (ha : ∀ i, (a i : ℤ) < N (pl i))
    (he : ∀ i, e i ≠ 0) (hordImpl : ∀ i, (pl i).valuationIdentity (e i) = a i)
    (hotherImpl : ∀ i j, pl j ≠ pl i → (pl i).oneLeFinrank (N (pl i)) (e j))
    (hinj : ∀ i j, pl j = pl i → a j = a i → j = i)
    (p : ι → k[X]) (hp : ∑ i, aeval x (p i) * e i = 0) (i : ι) : (p i).coeff 0 = 0 := by
  by_contra hi0Impl
  obtain ⟨i, hi, hminImpl⟩ :=
    (Finset.univ.filter fun j => pl j = pl i ∧ (p j).coeff 0 ≠ 0).exists_min_image
      a ⟨i, by simp [hi0Impl]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hminImpl
  obtain ⟨hDivX_3, hc⟩ := hi
  set P := pl i
  set m : ℤ := (a i : ℤ)
  have hx0 : P.oneLeFinrank 0 x := P.leTransInProof (by have := ha i; omega) (hx i)
  have hreg : ∀ q : k[X], P.oneLeFinrank 0 (aeval x q) := aevalInProof_63 hM hA hC P hx0
  have hrestImpl : ∀ j ∈ Finset.univ.erase i, P.oneLeFinrank (m + 1) (aeval x (p j) * e j) := by
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hm : m + 1 ≤ N P := ha i
    by_cases hplImpl : pl j = P
    · have hej : P.oneLeFinrank 0 (e j) := by
        rw [← hplImpl]; exact Or.inr (by rw [hordImpl j]; omega)
      by_cases hcj : (p j).coeff 0 = 0
      · have hxq : P.oneLeFinrank (N P) (aeval x (p j)) := by
          rw [aevalEqAlgebraMap_71, hcj, map_zero, zero_add]
          simpa using P.algebraMapInProof_3 hM (hx i) (hreg (p j).divX)
        have h' : P.oneLeFinrank (N P) (aeval x (p j) * e j) := by simpa using P.algebraMapInProof_3 hM hxq hej
        exact P.leTransInProof (by omega) h'
      · have hle : a i ≤ a j := hminImpl j ⟨hplImpl.trans hDivX_3, hcj⟩
        have hNeInProof : a j ≠ a i := fun h => hji (hinj i j hplImpl h)
        have hInrIdentity_36 : P.oneLeFinrank (a j) (e j) := by rw [← hplImpl]; exact Or.inr (hordImpl j).ge
        have h' : P.oneLeFinrank (a j) (aeval x (p j) * e j) := by simpa using P.algebraMapInProof_3 hM (hreg (p j)) hInrIdentity_36
        exact P.leTransInProof (by omega) h'
    · have h' : P.oneLeFinrank (N P) (aeval x (p j) * e j) := by
        simpa using P.algebraMapInProof_3 hM (hreg (p j)) (hotherImpl i j hplImpl)
      exact P.leTransInProof (by omega) h'
  have hsum := P.sumMembership hA (Finset.univ.erase i) (m + 1) _ hrestImpl
  have hxNImpl : P.oneLeFinrank (N P) (x * aeval x (p i).divX) := by
    simpa using P.algebraMapInProof_3 hM (hx i) (hreg (p i).divX)
  have hx1 : P.oneLeFinrank 1 (x * aeval x (p i).divX) := P.leTransInProof (by have h : (a i : ℤ) + 1 ≤ N P := ha i; omega) hxNImpl
  obtain ⟨hq0Impl, hRootMapNeZero⟩ := addNeValuationIdentity_9 hM hA P ((_root_.map_ne_zero _).mpr hc)
    (hC k F P _ hc) (by simpa using hx1)
  rw [← aevalEqAlgebraMap_71] at hq0Impl hRootMapNeZero
  have htermImpl : P.valuationIdentity (aeval x (p i) * e i) = m := by
    rw [hM k F P _ _ hq0Impl (he i), hRootMapNeZero, hordImpl i, zero_add]
  obtain ⟨hNeInProof, -⟩ := addNeValuationIdentity_9 hM hA P (mul_ne_zero hq0Impl (he i)) htermImpl hsum
  have hsplit : aeval x (p i) * e i + ∑ j ∈ Finset.univ.erase i, aeval x (p j) * e j =
      ∑ j, aeval x (p j) * e j :=
    Finset.add_sum_erase _ (fun j => aeval x (p j) * e j) (Finset.mem_univ i)
  exact hNeInProof (hsplit.trans hp)

private theorem coeffEqZero_2 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) {x : F} (hx0 : x ≠ 0)
    {ι : Type} [Fintype ι] (pl : ι → PlaceImpl k F) (a : ι → ℕ) (N : PlaceImpl k F → ℤ) (e : ι → F)
    (hx : ∀ i, (pl i).oneLeFinrank (N (pl i)) x) (ha : ∀ i, (a i : ℤ) < N (pl i))
    (he : ∀ i, e i ≠ 0) (hordImpl : ∀ i, (pl i).valuationIdentity (e i) = a i)
    (hotherImpl : ∀ i j, pl j ≠ pl i → (pl i).oneLeFinrank (N (pl i)) (e j))
    (hinj : ∀ i j, pl j = pl i → a j = a i → j = i) (n : ℕ) :
    ∀ p : ι → k[X], ∑ i, aeval x (p i) * e i = 0 → ∀ i, (p i).coeff n = 0 := by
  induction n with
  | zero => exact coeffEqZero_61 hM hA hC pl a N e hx ha he hordImpl hotherImpl hinj
  | succ n ih =>
    intro p hp i
    have h0 := coeffEqZero_61 hM hA hC pl a N e hx ha he hordImpl hotherImpl hinj p hp
    have hsplit : ∀ j, aeval x (p j) = x * aeval x (p j).divX := fun j => by
      rw [aevalEqAlgebraMap_71, h0 j, map_zero, zero_add]
    have hp' : ∑ j, aeval x (p j).divX * e j = 0 := by
      have h : x * ∑ j, aeval x (p j).divX * e j = 0 := by
        rw [Finset.mul_sum, ← hp]
        exact Finset.sum_congr rfl fun j _ => by rw [hsplit j]; ring
      exact (mul_eq_zero.mp h).resolve_left hx0
    rw [← Polynomial.coeff_divX]
    exact ih (fun j => (p j).divX) hp' i

private theorem linearIndependentGtAlgebraMap_2 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) {x : F}
    (hx0 : x ≠ 0) {ι : Type} [Fintype ι] (pl : ι → PlaceImpl k F) (a : ι → ℕ) (N : PlaceImpl k F → ℤ)
    (e : ι → F) (hx : ∀ i, (pl i).oneLeFinrank (N (pl i)) x) (ha : ∀ i, (a i : ℤ) < N (pl i))
    (he : ∀ i, e i ≠ 0) (hordImpl : ∀ i, (pl i).valuationIdentity (e i) = a i)
    (hotherImpl : ∀ i j, pl j ≠ pl i → (pl i).oneLeFinrank (N (pl i)) (e j))
    (hinj : ∀ i j, pl j = pl i → a j = a i → j = i) :
    LinearIndependent (IntermediateField.adjoin k ({x} : Set F)) e := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hrep : ∀ y : IntermediateField.adjoin k ({x} : Set F),
      ∃ r s : k[X], aeval x s ≠ 0 ∧ (y : F) = aeval x r / aeval x s := by
    intro y
    obtain ⟨r, s, h⟩ := (IntermediateField.mem_adjoin_simple_iff k (y : F)).mp y.2
    by_cases hs : aeval x s = 0
    · exact ⟨0, 1, by simp, by rw [h, hs]; simp⟩
    · exact ⟨r, s, hs, h⟩
  choose r s hs hrs using hrep
  have hD : ∏ j, aeval x (s (g j)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hs (g j)
  have key : ∀ j, (g j : F) * ∏ l, aeval x (s (g l)) =
      aeval x (r (g j) * ∏ l ∈ Finset.univ.erase j, s (g l)) := by
    intro j
    rw [map_mul, map_prod, hrs (g j),
      ← Finset.mul_prod_erase Finset.univ (fun l => aeval x (s (g l))) (Finset.mem_univ j)]
    have := hs (g j)
    field_simp
  have hsum : ∑ j, aeval x (r (g j) * ∏ l ∈ Finset.univ.erase j, s (g l)) * e j = 0 := by
    have h : ∑ j, aeval x (r (g j) * ∏ l ∈ Finset.univ.erase j, s (g l)) * e j =
        (∑ j, g j • e j) * ∏ l, aeval x (s (g l)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← key j, Algebra.smul_def]
      simp only [IntermediateField.algebraMap_apply]
      ring
    rw [h, hg, zero_mul]
  have hzeroImpl : r (g i) * ∏ l ∈ Finset.univ.erase i, s (g l) = 0 :=
    Polynomial.ext fun n => by
      simpa using coeffEqZero_2 hM hA hC hx0 pl a N e hx ha he hordImpl hotherImpl hinj n _ hsum i
  have h1 : (g i : F) * ∏ l, aeval x (s (g l)) = 0 := by rw [key, hzeroImpl, map_zero]
  exact Subtype.ext ((mul_eq_zero.mp h1).resolve_right hD)

private theorem existsValuationIdentity (hW : PlaceCondition_5) (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition)
    (T : Finset (PlaceImpl k F)) (P : PlaceImpl k F) (hP : P ∈ T) (N : PlaceImpl k F → ℤ) {u : F}
    (hu : u ≠ 0) : ∃ f : F, f ≠ 0 ∧ P.valuationIdentity f = P.valuationIdentity u ∧ ∀ Q ∈ T, Q ≠ P → Q.oneLeFinrank (N Q) f := by
  obtain ⟨f, hf⟩ := hW k F T (fun Q => if Q = P then u else 0)
    (fun Q => if Q = P then P.valuationIdentity u + 1 else N Q)
  have hfP := hf P hP
  simp only [↓reduceIte] at hfP
  obtain ⟨hNeInProof, hordImpl⟩ := addNeValuationIdentity_9 hM hA P hu rfl hfP
  rw [add_sub_cancel] at hNeInProof hordImpl
  refine ⟨f, hNeInProof, hordImpl, fun Q hQ hQP => ?_⟩
  simpa [hQP] using hf Q hQ

theorem filterValuationIdentity : PlaceConditionCondition_38 := by
  intro hW hN hM hA hC _ hP _ k F _ _ _ _ x S hx
  have hx0 : x ≠ 0 := by simpa using hx 0
  have := (hN k F x hx).2
  set T := S.filter fun P => 0 < P.valuationIdentity x
  have hT : ∀ P ∈ T, 0 < P.valuationIdentity x := fun P hP => (Finset.mem_filter.mp hP).2
  have hst : ∀ P : T, ∃ st : F × F, st.1 ≠ 0 ∧ P.1.valuationIdentity st.1 = 0 ∧ st.2 ≠ 0 ∧
      P.1.valuationIdentity st.2 = 1 ∧ ∀ Q ∈ T, Q ≠ P.1 → Q.oneLeFinrank (Q.valuationIdentity x) st.1 ∧ Q.oneLeFinrank (Q.valuationIdentity x) st.2 := by
    intro P
    obtain ⟨s, hs0, hsP, hSMemQ⟩ :=
      existsValuationIdentity hW hM hA T P.1 P.2 (fun Q => Q.valuationIdentity x) (one_ne_zero (α := F))
    obtain ⟨t, ht0Impl, htP, hQMembership⟩ :=
      existsValuationIdentity hW hM hA T P.1 P.2 (fun Q => Q.valuationIdentity x) (P.1.aevalIffNeZero hP)
    refine ⟨(s, t), hs0, ?_, ht0Impl, ?_, fun Q hQ hQP => ⟨hSMemQ Q hQ hQP, hQMembership Q hQ hQP⟩⟩
    · rw [hsP, P.1.valuationIdentityIffExp hM]
    · rw [htP, P.1.evalIdentity_6 hP]
  choose st hst using hst
  let ι := Σ P : T, Fin (P.1.valuationIdentity x).toNat
  let e : ι → F := fun i => (st i.1).1 * (st i.1).2 ^ (i.2 : ℕ)
  have hli : LinearIndependent (IntermediateField.adjoin k ({x} : Set F)) e := by
    refine linearIndependentGtAlgebraMap_2 hM hA hC hx0 (fun i => i.1.1) (fun i => i.2)
      (fun Q => Q.valuationIdentity x) e (fun i => Or.inr le_rfl) (fun i => ?_) (fun i => ?_) (fun i => ?_)
      (fun i j hij => ?_) (fun i j hplImpl ha => ?_)
    · have h1 := i.2.isLt
      have h2 := hT _ i.1.2
      omega
    · obtain ⟨h1, -, h3, -⟩ := hst i.1
      exact mul_ne_zero h1 (pow_ne_zero _ h3)
    · obtain ⟨h1, h2, h3, h4, -⟩ := hst i.1
      show i.1.1.valuationIdentity (_ * _) = _
      rw [hM k F _ _ _ h1 (pow_ne_zero _ h3), i.1.1.orderIdentity_3 hM h3, h2, h4]
      ring
    · obtain ⟨hs, ht⟩ := (hst j.1).2.2.2.2 i.1.1 i.1.2 (Ne.symm hij)
      have ht0Impl : i.1.1.oneLeFinrank 0 (st j.1).2 := i.1.1.leTransInProof (hT _ i.1.2).le ht
      simpa using i.1.1.algebraMapInProof_3 hM hs (powMem hM hC i.1.1 ht0Impl (j.2 : ℕ))
    · obtain ⟨⟨P, hP⟩, a⟩ := i
      obtain ⟨⟨Q, hQ⟩, b⟩ := j
      simp only at hplImpl ha
      subst hplImpl
      cases Fin.ext ha
      rfl
  have hcard := hli.fintype_card_le_finrank
  have hCardEqHbound : (Fintype.card ι : ℤ) = ∑ P ∈ S, max 0 (P.valuationIdentity x) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    push_cast
    rw [Finset.sum_coe_sort T (fun P => ((P.valuationIdentity x).toNat : ℤ)), Finset.sum_filter]
    refine Finset.sum_congr rfl fun P _ => ?_
    split_ifs with h <;> omega
  rw [← hCardEqHbound]
  exact_mod_cast hcard

end Arithmetic.FunctionFieldCurves
