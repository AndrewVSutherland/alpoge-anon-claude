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

namespace monoMemIff_2

theorem algOfSize {ι L : Type} [CommRing L] {y : ι → L} {x : L} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hB, hz⟩ := hx
  exact ⟨H, hH, (boundedDegree_2 (Option ι) PUnit g g' H H).1 h hB, hz⟩

abbrev indepInProof_4 {d : ℕ} (X : LocMeasureCondition d) : FieldCharZeroCharZeroQuotData where
  K := X.K
  τ := Fin X.n
  y := X.τ
  indep := X.basis.1

theorem addBound_6 {d s : ℕ} (X : LocMeasureCondition d) (hy : X.FamImpl s X.y) : X.n ≤ s := by
  have hinj : Function.Injective X.T := X.basis.1.injective.of_comp
  have := Fintype.card_le_of_injective X.T hinj
  simp only [Fintype.card_fin] at this
  exact this.trans hy.1

theorem eNNRealNeZero {d : ℕ} (X : LocMeasureCondition d) : eNNReal_2 X.D X.τ ≠ 0 := by
  have hM : (Matrix.of fun a i => X.D a (X.τ i) / X.τ i) =
      Matrix.diagonal fun i => (X.τ i)⁻¹ := by
    ext a i
    rw [Matrix.of_apply, Matrix.diagonal_apply,
      show X.D a (X.τ i) = if a = i then 1 else 0 from X.dual a i]
    split_ifs with h
    · subst h; rw [one_div]
    · rw [zero_div]
  unfold eNNReal_2
  rw [hM, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (X.basis.1.ne_zero i)

theorem mulIffValuation {K : Type} [Field K] (O : ValuationSubring K) {x y : K} (hy : y ≠ 0) :
    x * y⁻¹ ∈ O ↔ O.valuation x ≤ O.valuation y := by
  rw [← O.valuation_le_one_iff, map_mul, map_inv₀]
  have hvImpl : O.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  constructor
  · intro h
    calc O.valuation x = O.valuation x * (O.valuation y)⁻¹ * O.valuation y := by
          rw [inv_mul_cancel_right₀ hvImpl]
      _ ≤ 1 * O.valuation y := mul_le_mul_left h _
      _ = O.valuation y := one_mul _
  · intro h
    calc O.valuation x * (O.valuation y)⁻¹ ≤ O.valuation y * (O.valuation y)⁻¹ :=
          mul_le_mul_left h _
      _ = 1 := mul_inv_cancel₀ hvImpl

variable {G : ℕ → ℕ}

theorem algOfSizeENNReal_2 (hG : ValuationCondition G) (hL : SizeCalculus.ModelCondition G) {d s : ℕ} (X : LocMeasureCondition d)
    (hy : X.FamImpl s X.y) (u : Fin X.n → X.K) (hu : ∀ i, AlgOfSize (G s) X.τ (u i)) :
    AlgOfSize (G^[4] s) X.τ (eNNReal_2 X.D u) := by
  obtain ⟨phiInProof_4, hR, -, -, -, -, -, hD, -⟩ := hL
  have hn : X.n ≤ s := addBound_6 X hy
  have hn1 : X.n ≤ G s := hn.trans (hG.valuationStrictBound_2 s).le
  have hc : ∀ j i, AlgOfSize (G s) X.τ (X.D j (X.τ i)) := by
    intro j i
    have hk := (phiInProof_4 (indepInProof_4 X) s (X.y 0) (X.y 0) (hy.2 0) (hy.2 0)).2.2.2.2.2
    rw [show X.D j (X.τ i) = if j = i then 1 else 0 from X.dual j i]
    split_ifs
    · simpa using hk 1 (by simpa using Nat.one_le_two_pow)
    · simpa using hk 0 (by simp)
  have hderImpl : ∀ j i, AlgOfSize (G (G s)) X.τ (X.D j (u i)) := fun j i =>
    hD (indepInProof_4 X) (G s) (X.D j) (u i)
      ⟨by show Fintype.card (Fin X.n) ≤ _; simpa using hn1,
        by show Fintype.card (Fin X.n) ≤ _; simpa using hn1, fun l => hc j l⟩ (hu i)
  have hNormLeX : ∀ j i, AlgOfSize (G (G (G s))) X.τ (X.D j (u i) / u i) := fun j i => by
    have h1 := (phiInProof_4 (indepInProof_4 X) (G s) (u i) (u i) (hu i) (hu i)).2.2.2.1
    have h2 := (phiInProof_4 (indepInProof_4 X) (G (G s)) (X.D j (u i)) (u i)⁻¹ (hderImpl j i)
      (algOfSize (le_refl _) h1)).2.1
    rw [div_eq_mul_inv]
    exact h2
  have hn3 : X.n ≤ G (G (G s)) := hn.trans (hG.bLePow 3 s)
  exact (hR (indepInProof_4 X) (G (G (G s))) (Fin X.n)).2 (Matrix.of fun a i => X.D a (u i) / u i)
    (by simpa using hn3) (fun a i => hNormLeX a i)

end monoMemIff_2

theorem monoMemIff_2 : LiftFamConditionCondition := by
  classical
  have mono := @monoMemIff_2.algOfSize
  have mem_iff := @monoMemIff_2.mulIffValuation
  intro G G' hGG' hL hC modMonomialInProof hPW s d m N X e b hy he hm hb
  have hG : ValuationCondition G := hGG'.1
  have hL' := hL
  obtain ⟨phiInProof_4, hR, -⟩ := hL'
  have hn : X.n ≤ s := monoMemIff_2.addBound_6 X hy
  obtain ⟨valuationSubringRatFunc_4, hSubalgebraEqSubmodule, hIsDivisorial⟩ : ∃ O, IsDivisorialImpl X.n O ∧ ∀ u, ¬ X.Le O m b u := by
    unfold LocMeasureCondition.ValuationSubringAlgebraMapCondition_2 at hb
    push_neg at hb
    exact hb
  obtain ⟨hfin, hcard⟩ := hC (monoMemIff_2.indepInProof_4 X) (G s)
    (by show Fintype.card (Fin X.n) ≤ _; simpa using hn.trans (hG.valuationStrictBound_2 s).le)
  obtain ⟨frameInProof, hLinearIndependentGt, hFrame_83⟩ : ∃ frameInProof : Finset (Fin X.n → X.K),
      (∀ u, u ∈ frameInProof ↔ ∀ i, AlgOfSize (G s) X.τ (u i)) ∧ frameInProof.card ≤ G^[3] s := by
    refine ⟨Fintype.piFinset fun _ => hfin.toFinset, fun u => ?_, ?_⟩
    · simp only [Fintype.mem_piFinset, Set.Finite.mem_toFinset]
      rfl
    · rw [Fintype.card_piFinset_const, ← Set.ncard_eq_toFinset_card _ hfin]
      exact hG.derivIdealSheafIterate_pow_le (i := 2) hcard (hn.trans (hG.bLePow 2 s))
  have hy0 := phiInProof_4 (monoMemIff_2.indepInProof_4 X) s (X.y 0) (X.y 0) (hy.2 0) (hy.2 0)
  have tendstoAtTop_25 : ∀ i, AlgOfSize (G s) X.τ (X.τ i) := fun i => hy0.2.2.2.2.1 i
  have hFrameIdentity_11 : X.τ ∈ frameInProof := (hLinearIndependentGt _).2 tendstoAtTop_25
  obtain ⟨u₀, minimalPeriodInProof, hmax⟩ := frameInProof.exists_max_image (fun u => valuationSubringRatFunc_4.valuation (eNNReal_2 X.D u))
    ⟨_, hFrameIdentity_11⟩
  set J := eNNReal_2 X.D u₀ with hJImpl
  have hJ0Impl : J ≠ 0 := by
    intro h0
    have h1 := hmax _ hFrameIdentity_11
    rw [h0, map_zero] at h1
    exact monoMemIff_2.eNNRealNeZero X
      ((Valuation.zero_iff _).1 (le_antisymm h1 zero_le))
  have hJs : AlgOfSize (G^[4] s) X.τ J :=
    monoMemIff_2.algOfSizeENNReal_2 hG hL X hy u₀ ((hLinearIndependentGt _).1 minimalPeriodInProof)
  have hls : AlgOfSize (G^[5] s) X.τ (J ^ m)⁻¹ := by
    have hXm : Bounded (G^[4] s) (MvPolynomial.X 0 ^ m : MvPolynomial (Fin 1) ℤ) := by
      have h1 :=
        (boundedDegree_2 (Fin 1) PUnit 1 1 (MvPolynomial.X 0) (MvPolynomial.X 0)).2.2.2.2.2.2.2.1
        ((boundedDegree_2 (Fin 1) PUnit 1 1 (MvPolynomial.X 0) (MvPolynomial.X 0)).2.2.1 0) m
      exact (boundedDegree_2 (Fin 1) PUnit _ _ (MvPolynomial.X 0 ^ m) 0).1
        (by rw [mul_one]; exact hm.trans (hG.bLePow 4 s)) h1
    have h1 : Bounded (G^[4] s) (1 : MvPolynomial (Fin 1) ℤ) := by
      have := (boundedDegree_2 (Fin 1) PUnit (G^[4] s) 0 0 0).2.2.2.1 1 (Nat.one_le_two_pow)
      simpa using this
    have := (hR (monoMemIff_2.indepInProof_4 X) (G^[4] s) (Fin 1)).1 (fun _ => J) (J ^ m)⁻¹
      (fun _ => hJs) ⟨1, MvPolynomial.X 0 ^ m, h1, hXm, by simp [pow_ne_zero _ hJ0Impl],
        by simp [pow_ne_zero _ hJ0Impl]⟩
    exact this
  let t : Fin X.n → X.K := fun i => if X.τ i ∈ valuationSubringRatFunc_4 then X.τ i else (X.τ i)⁻¹
  let wf : {u // u ∈ frameInProof} ⊕ Fin X.n → X.K := Sum.elim (fun u => eNNReal_2 X.D u.1 * J⁻¹) t
  let eqv := Fintype.equivFin ({u // u ∈ frameInProof} ⊕ Fin X.n)
  let w : Fin (Fintype.card ({u // u ∈ frameInProof} ⊕ Fin X.n)) → X.K := wf ∘ eqv.symm
  have hwf : ∀ c, ∃ k, w k = wf c := fun c => ⟨eqv c, by simp [w]⟩
  have hQ : ∀ q : ℚ, (q : X.K) ∈ valuationSubringRatFunc_4 := fun q => by simpa using hSubalgebraEqSubmodule.1 q
  have hcont : ArithmeticCondition_2 valuationSubringRatFunc_4 w := by
    refine ⟨hQ, fun k => ?_⟩
    show wf (eqv.symm k) ∈ valuationSubringRatFunc_4
    rcases eqv.symm k with u | i
    · exact (mem_iff valuationSubringRatFunc_4 hJ0Impl).2 (hmax _ u.2)
    · show (if X.τ i ∈ valuationSubringRatFunc_4 then X.τ i else (X.τ i)⁻¹) ∈ valuationSubringRatFunc_4
      split_ifs with h
      · exact h
      · exact (valuationSubringRatFunc_4.mem_or_inv_mem (X.τ i)).resolve_left h
  have hgen : ∀ i, X.τ i ∈ gen w := by
    intro i
    obtain ⟨k, hk⟩ := hwf (Sum.inr i)
    have ht : t i ∈ gen w := IntermediateField.subset_adjoin _ _ ⟨k, hk⟩
    by_cases h : X.τ i ∈ valuationSubringRatFunc_4
    · rwa [show t i = X.τ i by simp only [t, h, ↓reduceIte]] at ht
    · rw [show t i = (X.τ i)⁻¹ by simp only [t, h, ↓reduceIte]] at ht
      have := inv_mem ht
      rwa [inv_inv] at this
  have hsize : X.FamImpl (G^[6] s) w := by
    refine ⟨?_, fun k => ?_⟩
    · rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
      exact hG.up (hG.add_memInProof (hG.up hFrame_83 (by norm_num)) (hn.trans (hG.bLePow 3 s)))
        (by norm_num)
    · show AlgOfSize _ X.τ (wf (eqv.symm k))
      rcases eqv.symm k with u | i
      · have h1 := monoMemIff_2.algOfSizeENNReal_2 hG hL X hy u.1 ((hLinearIndependentGt _).1 u.2)
        have h2 := (phiInProof_4 (monoMemIff_2.indepInProof_4 X) (G^[4] s) J J hJs hJs).2.2.2.1
        exact (phiInProof_4 (monoMemIff_2.indepInProof_4 X) (G^[5] s) _ _
          (mono (hG.powLeSize (by norm_num) le_rfl) h1) h2).2.1
      · have h2 := (phiInProof_4 (monoMemIff_2.indepInProof_4 X) (G s) _ _ (tendstoAtTop_25 i) (tendstoAtTop_25 i)).2.2.2.1
        show AlgOfSize _ X.τ (if X.τ i ∈ valuationSubringRatFunc_4 then X.τ i else (X.τ i)⁻¹)
        split_ifs
        · exact mono (hG.powLeSize (i := 1) (by norm_num) le_rfl) (tendstoAtTop_25 i)
        · exact mono (hG.powLeSize (i := 2) (by norm_num) le_rfl) h2
  have hysImpl : X.FamImpl (G^[6] s) X.y :=
    ⟨hy.1.trans (hG.bLePow 6 s), fun i => mono (hG.bLePow 6 s) (hy.2 i)⟩
  have hbl : b * (J ^ m)⁻¹ ∉ valuationSubringRatFunc_4 := fun h =>
    hIsDivisorial u₀ ((mem_iff valuationSubringRatFunc_4 (pow_ne_zero _ hJ0Impl)).1 h |>.trans_eq (map_pow _ _ _))
  obtain ⟨O', finsuppSingle_53, hcont', hbl'⟩ := hPW (G^[6] s) d _ X w _ valuationSubringRatFunc_4 hysImpl hsize hgen hcont hbl
  have h7 : G (G^[6] s) ≤ G' s := hGG'.le (i := 7) (le_of_eq rfl) (by norm_num)
  refine ⟨O', (J ^ m)⁻¹, ?_, mono (hGG'.le le_rfl (by norm_num)) hls, hbl', ?_⟩
  · obtain ⟨z, hz, hzs, hind⟩ := finsuppSingle_53
    exact ⟨z, hz, fun i => mono h7 (hzs i), hind⟩
  · rintro f ⟨hfe, hFinrankEqBy_8⟩
    obtain ⟨u, hu, hle⟩ := modMonomialInProof s d m N X e hy he hm f hfe hFinrankEqBy_8 O' hcont'.1
    obtain ⟨k, hk⟩ := hwf (Sum.inl ⟨u, (hLinearIndependentGt _).2 hu.2⟩)
    have logHeightLeNum := hcont'.2 k
    rw [hk] at logHeightLeNum
    have formallyUnramifiedInProof_5 := (mem_iff O' hJ0Impl).1 logHeightLeNum
    refine (mem_iff O' (pow_ne_zero _ hJ0Impl)).2 ?_
    rw [map_pow]
    exact hle.trans (pow_le_pow_left' formallyUnramifiedInProof_5 m)

end Arithmetic.MilnorWood.TupleHeightInequality
