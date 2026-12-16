import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
import P.EffectiveFunctionFields.DivisorialForms.DegreeOfLeE
import P.EffectiveFunctionFields.DivisorialForms.TraceMemAdjoin
import P.EffectiveFunctionFields.DivisorialForms.IntermediateFieldIdentity
import P.EffectiveFunctionFields.DivisorialForms.CutOutInWeight

noncomputable section

namespace Arithmetic.MilnorWood.TupleHeightInequality

open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm
open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm

namespace finrankPos_3

theorem algOfSize {g g' : ℕ} {σ K : Type} [CommRing K] {y : σ → K} {x : K}
    (h : AlgOfSize g y x) (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

theorem unfoldInProof_7 {K : Type} [Field K] [CharZero K] {n s s' : ℕ} {τ : Fin n → K}
    {O : ValuationSubring K} (h : ValuationFilterCondition_3 s τ O) (hs : s ≤ s') : ValuationFilterCondition_3 s' τ O := by
  obtain ⟨z, hz, hs', hP⟩ := h
  exact ⟨z, hz, fun i => algOfSize (hs' i) hs, hP⟩

theorem famInProof_5 {d s s' N : ℕ} {X : LocMeasureCondition d} {e : Fin N → X.K} (h : X.FamImpl s e) (hs : s ≤ s') :
    X.FamImpl s' e :=
  ⟨h.1.trans hs, fun i => algOfSize (h.2 i) hs⟩

theorem impInProof_27 {d m : ℕ} {X : LocMeasureCondition d} {f : X.K} (h : X.IsFormImpl m f) : X.ValuationSubringAlgebraMapCondition_2 m f :=
  fun O hO => (h O hO).imp fun _ hu => hu.2

theorem monoMemSubmodule {K : Type} [Field K] [CharZero K] {N : ℕ} (e : Fin N → K) (c f : K)
    (hf : f ∈ isUnitGtElim e) : c * f ∈ isUnitGtElim (fun i => c * e i) := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hf ⊢
  obtain ⟨q, rfl⟩ := hf
  exact ⟨q, by rw [Finset.mul_sum]; simp⟩

theorem mulMembership_34 {K : Type} [Field K] [CharZero K] {N : ℕ} (e : Fin N → K) (a : ℤ)
    (i : Fin N) : (a : K) * e i ∈ isUnitGtElim e := by
  have : (a : K) * e i = (a : ℚ) • e i := by rw [Rat.smul_def, Rat.cast_intCast]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

abbrev indepInProof_4 {d : ℕ} (X : LocMeasureCondition d) : FieldCharZeroCharZeroQuotData :=
  { K := X.K, τ := Fin X.n, y := X.τ, indep := X.basis.1 }

end finrankPos_3

open finrankPos_3 in
theorem finrankPos_3 : LiftCondition := by
  intro G G' liftInProof_39 hS argumentInProof_3 subringMembership_2 schemeInProof_21 s d L m j N X e hy he hL0Impl hs hex
  obtain ⟨l, hl⟩ := hex
  have hG := liftInProof_39.1
  have phiInProof_4 := hS.1
  have toSInProof := hS.2.1
  have up : ∀ {x i k : ℕ}, x ≤ G^[i] s → i ≤ k → x ≤ G^[k] s := fun hx hik => hG.up hx hik
  have hs0 : s ≤ G^[0] s := le_rfl
  obtain ⟨c, O, l', hc, hO, hl', hout, hinImpl⟩ : ∃ (c : X.K) (O : ValuationSubring X.K) (l' : X.K),
      AlgOfSize (G^[3] s) X.τ c ∧ ValuationFilterCondition_3 (G^[3] s) X.τ O ∧ AlgOfSize (G^[3] s) X.τ l' ∧
      c * e l * l' ∉ O ∧ ∀ f ∈ isUnitGtElim e, (∀ a, X.IsFormImpl m (X.y a ^ j * f)) → c * f * l' ∈ O := by
    by_cases differentiableOnEqExp : ∀ a, X.ValuationSubringAlgebraMapCondition_2 m (X.y a ^ j * e l)
    · have hUnivGtGood : ∃ O, X.ValuationCondition O ∧ ¬ X.ValuationENNRealCondition O L m (e l) := by
        by_contra h
        push Not at h
        exact hl ⟨differentiableOnEqExp, h⟩
      obtain ⟨O, hgood, hreg⟩ := hUnivGtGood
      rcases schemeInProof_21 s d L m X (e l) O hy hL0Impl (by omega) (by omega) (he.2 l) hgood with h | h
      · exact absurd h hreg
      obtain ⟨O', l', hsmImpl, hl', hout, hinImpl⟩ := h
      have h1 : AlgOfSize (G s) X.τ ((1 : ℤ) : X.K) :=
        ((phiInProof_4 (indepInProof_4 X) s (e l) (e l) (he.2 l) (he.2 l)).2.2.2.2.2 1
          (by simpa using Nat.one_le_two_pow))
      have hMvPolynomialEqZero : G s ≤ G^[3] s := up (hG.powBoundInProof_4 hs0) (by norm_num)
      refine ⟨1, O', l', ?_, unfoldInProof_7 hsmImpl hMvPolynomialEqZero, algOfSize hl' hMvPolynomialEqZero, by simpa using hout, ?_⟩
      · simpa using algOfSize h1 hMvPolynomialEqZero
      · intro f _ hf
        have := hinImpl f (by simpa [X.one] using hf 1)
        simpa using this
    · push Not at differentiableOnEqExp
      obtain ⟨a, ha⟩ := differentiableOnEqExp
      have hq : QuotOfSize s X.y (X.y a ^ j) := by
        refine ⟨MvPolynomial.X a ^ j, 1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, by simp, by simp⟩
        · rw [totalDegree_X_pow]; omega
        · rw [X_pow_eq_monomial, support_monomial]; simpa using Nat.one_le_two_pow
        · simp
        · simpa [support_one] using Nat.one_le_two_pow
      have hc : AlgOfSize (G s) X.τ (X.y a ^ j) := (toSInProof (indepInProof_4 X) s (Fin (d + 2))).1 X.y _
        (fun i => hy.2 i) hq
      have hc1 : AlgOfSize (G^[1] s) X.τ (X.y a ^ j) := hc
      have he1 : ∀ i, AlgOfSize (G^[2] s) X.τ (X.y a ^ j * e i) := fun i =>
        algOfSize ((phiInProof_4 (indepInProof_4 X) (G^[1] s) _ _ hc1
          (algOfSize (he.2 i) (up hs0 (by norm_num)))).2.1) (hG.powBoundInProof_4 le_rfl)
      have hF := subringMembership_2 (G^[2] s) d m (N + 1) X (fun i => X.y a ^ j * e i) (X.y a ^ j * e l)
        (famInProof_5 hy (up hs0 (by norm_num)))
        ⟨he.1.trans (up hs0 (by norm_num)), he1⟩
        (by have := up hs0 (k := 2) (by norm_num); omega) ha
      obtain ⟨O', l', hsmImpl, hl', hout, hinImpl⟩ := hF
      have h3 : G (G^[2] s) ≤ G^[3] s := hG.powBoundInProof_4 le_rfl
      refine ⟨X.y a ^ j, O', l', algOfSize hc1 (up le_rfl (by norm_num)),
        unfoldInProof_7 hsmImpl h3, algOfSize hl' h3, hout, ?_⟩
      intro f hf idealSpan_48
      exact hinImpl _ ⟨monoMemSubmodule e _ f hf, impInProof_27 (idealSpan_48 a)⟩
  have hφ : ∀ i, AlgOfSize (G^[5] s) X.τ (c * e i * l') := fun i => by
    have h4 : AlgOfSize (G^[4] s) X.τ (c * e i) :=
      (phiInProof_4 (indepInProof_4 X) (G^[3] s) _ _ hc (algOfSize (he.2 i) (up hs0 (by norm_num)))).2.1
    exact (phiInProof_4 (indepInProof_4 X) (G^[4] s) _ _ h4 (algOfSize hl' (up le_rfl (by norm_num)))).2.1
  obtain ⟨A, hA0Impl, hAb, hSuccAbove_2⟩ := argumentInProof_3 (G^[5] s) d (N + 1) X (fun i => c * e i * l') O
    (famInProof_5 hy (up hs0 (by norm_num))) ⟨he.1.trans (up hs0 (by norm_num)), hφ⟩
    (unfoldInProof_7 hO (up le_rfl (by norm_num))) ⟨l, hout⟩
  obtain ⟨i0, hi0Impl⟩ := Function.ne_iff.mp hA0Impl
  have hMvPolynomialIdentity_9 : A i0 ≠ 0 := hi0Impl
  have hAK : ∀ i, AlgOfSize (G^[7] s) X.τ ((A i : ℤ) : X.K) := fun i =>
    (phiInProof_4 (indepInProof_4 X) (G^[6] s) (e l) (e l) (algOfSize (he.2 l) (up hs0 (by norm_num)))
      (algOfSize (he.2 l) (up hs0 (by norm_num)))).2.2.2.2.2 (A i)
      ((hAb i).trans (Nat.pow_le_pow_right (by norm_num) (hG.powBoundInProof_4 le_rfl)))
  refine ⟨fun k => (A i0 : X.K) * e (i0.succAbove k) - (A (i0.succAbove k) : X.K) * e i0,
    ⟨(Nat.le_succ N).trans (he.1.trans (liftInProof_39.le hs0 (by norm_num))), fun k => ?_⟩,
    fun k => sub_mem (mulMembership_34 e _ _) (mulMembership_34 e _ _), ?_⟩
  · have hp : ∀ (i i' : Fin (N + 1)), AlgOfSize (G^[8] s) X.τ ((A i : X.K) * e i') := fun i i' =>
      (phiInProof_4 (indepInProof_4 X) (G^[7] s) _ _ (hAK i) (algOfSize (he.2 i') (up hs0 (by norm_num)))).2.1
    have hn : AlgOfSize (G^[9] s) X.τ (-((A (i0.succAbove k) : X.K) * e i0)) :=
      (phiInProof_4 (indepInProof_4 X) (G^[8] s) _ _ (hp (i0.succAbove k) i0) (hp (i0.succAbove k) i0)).2.2.1
    have hsum := (phiInProof_4 (indepInProof_4 X) (G^[9] s) _ _
      (algOfSize (hp i0 (i0.succAbove k)) (up le_rfl (by norm_num))) hn).1
    rw [← sub_eq_add_neg] at hsum
    exact algOfSize hsum (liftInProof_39.le (hG.powBoundInProof_4 (i := 9) le_rfl) (by norm_num))
  · intro f hf idealSpan_48
    have hFMemO := hinImpl f hf idealSpan_48
    rw [Submodule.mem_span_range_iff_exists_fun] at hf ⊢
    obtain ⟨q, rfl⟩ := hf
    have hmem : ∑ i, q i • (c * e i * l') ∈ O := by
      convert hFMemO using 1
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Rat.smul_def, Rat.smul_def]; ring
    have hq := hSuccAbove_2 q hmem
    have hK : ∑ i, (q i : X.K) * (A i : X.K) = 0 := by
      have := congrArg (Rat.cast : ℚ → X.K) hq
      push_cast at this
      exact this
    have hA : (A i0 : X.K) ≠ 0 := Int.cast_ne_zero.mpr hMvPolynomialIdentity_9
    rw [Fin.sum_univ_succAbove _ i0] at hK
    refine ⟨fun k => q (i0.succAbove k) / A i0, ?_⟩
    rw [Fin.sum_univ_succAbove _ i0]
    simp only [Rat.smul_def]
    push_cast
    have hrel : ∑ k, (q (i0.succAbove k) : X.K) * (A (i0.succAbove k) : X.K) =
        -((q i0 : X.K) * (A i0 : X.K)) := by linear_combination hK
    calc ∑ k, (q (i0.succAbove k) : X.K) / (A i0 : X.K) *
          ((A i0 : X.K) * e (i0.succAbove k) - (A (i0.succAbove k) : X.K) * e i0)
        = ∑ k, (q (i0.succAbove k) : X.K) * e (i0.succAbove k) -
          (∑ k, (q (i0.succAbove k) : X.K) * (A (i0.succAbove k) : X.K)) / (A i0 : X.K) * e i0 := by
          rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          field_simp
      _ = (q i0 : X.K) * e i0 + ∑ k, (q (i0.succAbove k) : X.K) * e (i0.succAbove k) := by
          rw [hrel]
          field_simp
          ring

end Arithmetic.MilnorWood.TupleHeightInequality
