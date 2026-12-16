import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
import P.EffectiveFunctionFields.DivisorialForms.DegreeOfLeE
import P.EffectiveFunctionFields.DivisorialForms.TraceMemAdjoin
import P.EffectiveFunctionFields.DivisorialForms.IntermediateFieldIdentity
import P.EffectiveFunctionFields.DivisorialForms.AvoidsCenters

noncomputable section

namespace Arithmetic.MilnorWood.Cone

open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm TupleHeightInequality
open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm TupleHeightInequality

namespace leRflHl

theorem algOfSize {g g' : ℕ} {σ K : Type} [CommRing K] {y : σ → K} {x : K}
    (h : AlgOfSize g y x) (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩

theorem unfoldInProof_7 {K : Type} [Field K] [CharZero K] {n s s' : ℕ} {τ : Fin n → K}
    {O : ValuationSubring K} (h : ValuationFilterCondition_3 s τ O) (hs : s ≤ s') : ValuationFilterCondition_3 s' τ O := by
  obtain ⟨z, hz, hs', hP⟩ := h
  exact ⟨z, hz, fun i => algOfSize (hs' i) hs, hP⟩

theorem famInProof_5 {n r s s' : ℕ} {X : submoduleInProof_4 n} {e : Fin r → X.K} (h : X.FamImpl s e) (hs : s ≤ s') :
    X.FamImpl s' e :=
  ⟨h.1.trans hs, fun i => algOfSize (h.2 i) hs⟩

theorem huInProof_2 {K : Type} [Field K] [CharZero K] {n g g' : ℕ} {z : Fin n → K}
    (h : IndexMatrixCondition g z) (hg : g ≤ g') : IndexMatrixCondition g' z := by
  obtain ⟨hi, hn, s', hs', w, hw, hgen⟩ := h
  exact ⟨hi, hn.trans hg, s', hs'.trans hg, w, fun l => algOfSize (hw l) hg, hgen⟩

theorem mulMembership_34 {K : Type} [Field K] [CharZero K] {N : ℕ} (e : Fin N → K) (a : ℤ)
    (i : Fin N) : (a : K) * e i ∈ isUnitGtElim e := by
  have : (a : K) * e i = (a : ℚ) • e i := by rw [Rat.smul_def, Rat.cast_intCast]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

abbrev indepInProof_4 {n : ℕ} (X : submoduleInProof_4 n) : FieldCharZeroCharZeroQuotData :=
  { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }

theorem sumIdentity_197 {n N : ℕ} {B : submoduleInProof_4 n} (C : EtaleCoordinates B) (y : B.K) (e : Fin N → B.K)
    (q : Fin N → ℚ) (c : C.Y.K) :
    C.a * C.ι (y * ∑ j, q j • e j) * c = ∑ j, q j • (C.a * C.ι (y * e j) * c) := by
  simp only [Rat.smul_def, Finset.mul_sum, map_sum, map_mul, map_ratCast, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem mulMembership_72 {n N : ℕ} {B : submoduleInProof_4 n} (C : EtaleCoordinates B) (y : B.K) (e : Fin N → B.K)
    (f : B.K) (hf : f ∈ isUnitGtElim e) : C.a * C.ι (y * f) ∈ isUnitGtElim (fun j => C.a * C.ι (y * e j)) := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hf ⊢
  obtain ⟨q, rfl⟩ := hf
  exact ⟨q, by simpa using (sumIdentity_197 C y e q 1).symm⟩

theorem sqrtBound {G : ℕ → ℕ} (hG : ValuationCondition G) (hML : SubmoduleENNRealCondition) (hS : SizeCalculus.ModelCondition G) {s n N : ℕ}
    {P : SubmoduleLogEtaleCoordinatesRegData n} {e : Fin N → P.B.K} (hP : P.CardNatAbsCondition s) (he : P.B.FamImpl s e) :
    ∀ C ∈ P.log, ∀ i j, AlgOfSize (G^[2] s) C.Y.τ (C.a * C.ι (P.y i * e j)) := by
  intro C hC i j
  have hs : s ≤ G s := (hG.valuationStrictBound_2 s).le
  have h1 : AlgOfSize (G s) P.B.τ (P.y i * e j) :=
    (hS.1 (indepInProof_4 P.B) s _ _ (hP.2.1.2 i) (he.2 j)).2.1
  have h2 : AlgOfSize (G s) C.Y.τ (C.ι (P.y i * e j)) :=
    (((hML n C.Y).1 P.B C.ι C.map).2.2.1 (G s) _).2 h1
  exact (hS.1 (indepInProof_4 C.Y) (G s) _ _ (algOfSize (hP.2.2.2 C hC).2.2 hs) h2).2.1

theorem cardNeOne {G : ℕ → ℕ} (hG : ValuationCondition G) (hML : SubmoduleENNRealCondition) (hS : SizeCalculus.ModelCondition G)
    (hBallMembership : SubmoduleFamCondition_5 G) (hRS : SubmoduleValuationSubringCondition_5 G) {s n L N : ℕ} {P : SubmoduleLogEtaleCoordinatesRegData n}
    {e : Fin N → P.B.K} (hP : P.CardNatAbsCondition s) (he : P.B.FamImpl s e) (hL : L ≤ s) {l : Fin N}
    (hl : ¬ P.CharZeroIsHomogeneousCondition L (e l)) :
    ∃ C ∈ P.log, ∃ (i : Fin P.N) (O : ValuationSubring C.Y.K) (l' : C.Y.K),
      ValuationFilterCondition_3 (G^[3] s) C.Y.τ O ∧ AlgOfSize (G^[3] s) C.Y.τ l' ∧
      C.a * C.ι (P.y i * e l) * l' ∉ O ∧
      ∀ f ∈ isUnitGtElim e, (∀ k, P.SmoothMatrixMembershipCondition 1 (P.y k * f)) → C.a * C.ι (P.y i * f) * l' ∈ O := by
  have hs0 : s ≤ G^[0] s := le_rfl
  have h2 : s ≤ G^[2] s := hG.up hs0 (by norm_num)
  have h3 : G (G^[2] s) ≤ G^[3] s := hG.powBoundInProof_4 le_rfl
  have hw := sqrtBound hG hML hS hP he
  obtain ⟨i, hi⟩ := not_forall.mp hl
  by_cases differentiableOnEqExp : ∀ C ∈ P.log, C.Y.ValuationSubringAlgebraMapCondition_2 C.t P.m (C.a * C.ι (P.y i * e l))
  · have hUnivGtGood : ∃ C ∈ P.reg, ∃ O, ArithmeticCondition_2 O C.t ∧
        ¬ C.Y.ValuationENNRealCondition O L P.m (C.a * C.ι (P.y i * e l)) := by
      by_contra h
      push Not at h
      exact hi ⟨differentiableOnEqExp, h⟩
    obtain ⟨C, hC, O, hO, hnot⟩ := hUnivGtGood
    have hCs := hP.2.2.2 C (P.sub hC)
    rcases hRS (G^[2] s) n L P.m C.r C.Y C.t _ O (huInProof_2 hCs.1 h2) (famInProof_5 hCs.2.1 h2)
      (hL.trans h2) (hP.2.2.1.trans h2) (hw C (P.sub hC) i l) hO with h | h
    · exact absurd h hnot
    obtain ⟨O', l', hsmImpl, hl', hout, hinImpl⟩ := h
    refine ⟨C, P.sub hC, i, O', l', unfoldInProof_7 hsmImpl h3, algOfSize hl' h3, hout, ?_⟩
    intro f _ aevalElim_16
    exact hinImpl _ (by simpa using (aevalElim_16 i).2 C hC)
  · push Not at differentiableOnEqExp
    obtain ⟨C, hC, hnot⟩ := differentiableOnEqExp
    have hCs := hP.2.2.2 C hC
    obtain ⟨O', l', hsmImpl, hl', hout, hinImpl⟩ := hBallMembership (G^[2] s) n P.m N C.r C.Y
      (fun j => C.a * C.ι (P.y i * e j)) C.t _ (huInProof_2 hCs.1 h2)
      ⟨he.1.trans h2, fun j => hw C hC i j⟩ (famInProof_5 hCs.2.1 h2) (hP.2.2.1.trans h2) hnot
    refine ⟨C, hC, i, O', l', unfoldInProof_7 hsmImpl h3, algOfSize hl' h3, hout, ?_⟩
    intro f hf aevalElim_16
    exact hinImpl _ ⟨mulMembership_72 C _ e f hf, by simpa using (aevalElim_16 i).1 C hC⟩

end leRflHl

open leRflHl in
theorem leRflHl : ArithmeticFixedDegreeCondition_4 := by
  intro hML G G' liftInProof_39 hS hAlgebraMapIdentity_8 hBallMembership hRS s n L N P e hP he hL hex
  obtain ⟨l, hl⟩ := hex
  have hG := liftInProof_39.1
  have phiInProof_4 := hS.1
  have up : ∀ {x i k : ℕ}, x ≤ G^[i] s → i ≤ k → x ≤ G^[k] s := fun hx hik => hG.up hx hik
  have hs0 : s ≤ G^[0] s := le_rfl
  obtain ⟨C, hC, i, O, l', hO, hl', hout, hinImpl⟩ := cardNeOne hG hML hS hBallMembership hRS hP he hL hl
  have hCs := hP.2.2.2 C hC
  have hw := sqrtBound hG hML hS hP he C hC i
  have hφ : ∀ j, AlgOfSize (G^[4] s) C.Y.τ (C.a * C.ι (P.y i * e j) * l') := fun j =>
    (phiInProof_4 (indepInProof_4 C.Y) (G^[3] s) _ _ (algOfSize (hw j) (up le_rfl (by norm_num))) hl').2.1
  obtain ⟨A, hA0Impl, hAb, hSuccAbove_2⟩ := ((hAlgebraMapIdentity_8 (G^[4] s) n C.Y
    (huInProof_2 hCs.1 (up hs0 (by norm_num)))).2.2 (N + 1)
    (fun j => C.a * C.ι (P.y i * e j) * l') O
    ⟨he.1.trans (up hs0 (by norm_num)), hφ⟩).2
    (unfoldInProof_7 hO (up le_rfl (by norm_num))) ⟨l, hout⟩
  obtain ⟨i0, hi0Impl⟩ := Function.ne_iff.mp hA0Impl
  have hMvPolynomialIdentity_9 : A i0 ≠ 0 := hi0Impl
  have hAK : ∀ j, AlgOfSize (G^[7] s) P.B.τ ((A j : ℤ) : P.B.K) := fun j =>
    (phiInProof_4 (indepInProof_4 P.B) (G^[6] s) (e l) (e l) (algOfSize (he.2 l) (up hs0 (by norm_num)))
      (algOfSize (he.2 l) (up hs0 (by norm_num)))).2.2.2.2.2 (A j)
      ((hAb j).trans (Nat.pow_le_pow_right (by norm_num)
        (hG.powBoundInProof_4 (up le_rfl (by norm_num) : G^[4] s ≤ G^[5] s))))
  refine ⟨fun k => (A i0 : P.B.K) * e (i0.succAbove k) - (A (i0.succAbove k) : P.B.K) * e i0,
    ⟨(Nat.le_succ N).trans (he.1.trans (liftInProof_39.le hs0 (by norm_num))), fun k => ?_⟩,
    fun k => sub_mem (mulMembership_34 e _ _) (mulMembership_34 e _ _), ?_⟩
  · have hp : ∀ (j j' : Fin (N + 1)), AlgOfSize (G^[8] s) P.B.τ ((A j : P.B.K) * e j') :=
      fun j j' => (phiInProof_4 (indepInProof_4 P.B) (G^[7] s) _ _ (hAK j)
        (algOfSize (he.2 j') (up hs0 (by norm_num)))).2.1
    have hn : AlgOfSize (G^[9] s) P.B.τ (-((A (i0.succAbove k) : P.B.K) * e i0)) :=
      (phiInProof_4 (indepInProof_4 P.B) (G^[8] s) _ _ (hp (i0.succAbove k) i0) (hp (i0.succAbove k) i0)).2.2.1
    have hsum := (phiInProof_4 (indepInProof_4 P.B) (G^[9] s) _ _
      (algOfSize (hp i0 (i0.succAbove k)) (up le_rfl (by norm_num))) hn).1
    rw [← sub_eq_add_neg] at hsum
    exact algOfSize hsum (liftInProof_39.le (hG.powBoundInProof_4 (i := 9) le_rfl) (by norm_num))
  · intro f hf idealSpan_48
    have hFMemO := hinImpl f hf idealSpan_48
    rw [Submodule.mem_span_range_iff_exists_fun] at hf ⊢
    obtain ⟨q, rfl⟩ := hf
    have hmem : ∑ j, q j • (C.a * C.ι (P.y i * e j) * l') ∈ O := by
      rw [← sumIdentity_197]; exact hFMemO
    have hq := hSuccAbove_2 q hmem
    have hK : ∑ j, (q j : P.B.K) * (A j : P.B.K) = 0 := by
      have := congrArg (Rat.cast : ℚ → P.B.K) hq
      push_cast at this
      exact this
    have hA : (A i0 : P.B.K) ≠ 0 := Int.cast_ne_zero.mpr hMvPolynomialIdentity_9
    rw [Fin.sum_univ_succAbove _ i0] at hK
    refine ⟨fun k => q (i0.succAbove k) / A i0, ?_⟩
    rw [Fin.sum_univ_succAbove _ i0]
    simp only [Rat.smul_def]
    push_cast
    have hrel : ∑ k, (q (i0.succAbove k) : P.B.K) * (A (i0.succAbove k) : P.B.K) =
        -((q i0 : P.B.K) * (A i0 : P.B.K)) := by linear_combination hK
    calc ∑ k, (q (i0.succAbove k) : P.B.K) / (A i0 : P.B.K) *
          ((A i0 : P.B.K) * e (i0.succAbove k) - (A (i0.succAbove k) : P.B.K) * e i0)
        = ∑ k, (q (i0.succAbove k) : P.B.K) * e (i0.succAbove k) -
          (∑ k, (q (i0.succAbove k) : P.B.K) * (A (i0.succAbove k) : P.B.K)) /
            (A i0 : P.B.K) * e i0 := by
          rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          field_simp
      _ = (q i0 : P.B.K) * e i0 + ∑ k, (q (i0.succAbove k) : P.B.K) * e (i0.succAbove k) := by
          rw [hrel]
          field_simp
          ring

end Arithmetic.MilnorWood.Cone
