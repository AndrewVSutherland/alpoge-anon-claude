import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

private theorem submoduleSubsetSpanMem_9 (S : Finset (PlaceImpl k F)) (α : PlaceImpl k F → F)
    (hα : ∀ P ∉ S, α P = 0) : α ∈ submodulePlace k F := by
  apply Submodule.subset_span
  refine (S.finite_toSet).subset fun P hP => ?_
  by_contra hS
  exact hP (by rw [hα P hS]; exact P.inlInProof_5 0)

private theorem submoduleSpanInduction_12 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3)
    {E : EqnLocallyOpensToBaseData k F} {α : PlaceImpl k F → F} (hα : α ∈ submodulePlace_2 E) (P : PlaceImpl k F) :
    P.oneLeFinrank (-(E P)) (α P) := by
  induction hα using Submodule.span_induction with
  | mem x hx => exact hx P
  | zero => exact P.inlInProof_5 _
  | add x y _ _ hx hy => exact hA k F P _ _ _ hx hy
  | smul c x _ hx =>
    have h := P.algebraMapInProof_3 hM (P.algebraMapInProof_4 hC c) hx
    rw [zero_add, ← Algebra.smul_def] at h
    exact h

private theorem placeIff_5 (hI : PlaceCondition_2) (Φ : Frame k F) (E : EqnLocallyOpensToBaseData k F) (q : F) :
    q ∈ Φ.R 1 (-E) ↔ ∀ P : PlaceImpl k F, P.oneLeFinrank (E P - Φ.K P) q := by
  unfold Frame.R
  rw [hI k F]
  refine forall_congr' fun P => ?_
  have : -(((1 : ℤ) • Φ.K + -E) P) = E P - Φ.K P := by
    simp only [one_smul, Finsupp.add_apply, Finsupp.neg_apply]
    ring
  rw [this]

private theorem valuationIdentityIdentity_107 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hP : PlaceValuationIdentityCondition_5)
    (hV : PlaceAlgebraMapCondition) (Φ : Frame k F) (P : PlaceImpl k F) : ∃ z : F, P.valuationIdentity z = 1 ∧ Φ.D z ≠ 0 := by
  by_cases h0 : Φ.D P.aevalIff_4 ≠ 0
  · exact ⟨P.aevalIff_4, P.evalIdentity_6 hP, h0⟩
  push Not at h0
  obtain ⟨y, hy1, hDy⟩ : ∃ y : F, P.oneLeFinrank 1 y ∧ Φ.D y ≠ 0 := by
    by_cases hx : P.oneLeFinrank 0 Φ.x
    · refine ⟨Φ.x - algebraMap k F (P.val Φ.x), P.algebraMapInProof_8 hV hx, ?_⟩
      rw [map_sub, Derivation.map_algebraMap, Φ.hD, sub_zero]
      exact one_ne_zero
    · have hx0 : Φ.x ≠ 0 := fun h => hx (by rw [h]; exact P.inlInProof_5 0)
      have hordImpl : P.valuationIdentity Φ.x < 0 := by
        by_contra hle
        exact hx (Or.inr (by omega))
      refine ⟨Φ.x⁻¹, Or.inr (by rw [P.orderIdentity hM hx0]; omega), fun hD0 => ?_⟩
      have h1 := Φ.D.leibniz Φ.x Φ.x⁻¹
      rw [mul_inv_cancel₀ hx0, Derivation.map_one_eq_zero, hD0, Φ.hD, smul_zero, zero_add,
        smul_eq_mul, mul_one] at h1
      exact inv_ne_zero hx0 h1.symm
  have hy0 : y ≠ 0 := fun h => hDy (by rw [h, map_zero])
  have hValuationIdentityIdentity_21 : 1 ≤ P.valuationIdentity y := (P.valuationIdentityIff hy0).mp hy1
  have hu0 : (1 : F) + y ≠ 0 := by
    intro h
    have : y = -1 := by linear_combination h
    rw [this, P.valuationIdentityEqZero_5 hM] at hValuationIdentityIdentity_21
    omega
  have hu : P.valuationIdentity (1 + y) = 0 := by
    have hgeImpl : P.oneLeFinrank 0 (1 + y) :=
      hA k F P 0 1 y (Or.inr (by rw [P.valuationIdentityIffExp hM])) (P.leTransInProof (by norm_num) hy1)
    have h0le : 0 ≤ P.valuationIdentity (1 + y) := (P.valuationIdentityIff hu0).mp hgeImpl
    by_contra hNeInProof
    have h1 : P.oneLeFinrank 1 (1 + y) := Or.inr (by omega)
    have h2 := P.subEqAddNeg hM hA h1 hy1
    rw [add_sub_cancel_right] at h2
    rcases h2 with h2 | h2
    · exact one_ne_zero h2
    · rw [P.valuationIdentityIffExp hM] at h2
      omega
  have hz0Impl : P.aevalIff_4 ≠ 0 := P.aevalIffNeZero hP
  refine ⟨P.aevalIff_4 * (1 + y), ?_, ?_⟩
  · rw [hM k F P _ _ hz0Impl hu0, P.evalIdentity_6 hP, hu, add_zero]
  · rw [Derivation.leibniz, h0, smul_zero, add_zero, map_add, Derivation.map_one_eq_zero,
      zero_add, smul_eq_mul]
    exact mul_ne_zero hz0Impl hDy

private theorem resultantNeZero_2 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hP : PlaceValuationIdentityCondition_5) (hV : PlaceAlgebraMapCondition)
    (hK : FramePlaceCondition_2) (hS : FramePlaceCondition_5) (Φ : Frame k F) (P : PlaceImpl k F) {g : F} (hg : g ≠ 0)
    (hordImpl : P.valuationIdentity g = -(Φ.K P) - 1) : Φ.finrankBound P g ≠ 0 := by
  obtain ⟨z, hz, hDz⟩ := valuationIdentityIdentity_107 hM hA hP hV Φ P
  have hz0Impl : z ≠ 0 := fun h => hDz (by rw [h, map_zero])
  rw [hS k F Φ P z g hz (Or.inr (by omega))]
  have hKP := hK k F Φ P z hz
  have ha0 : g * z / Φ.D z ≠ 0 := div_ne_zero (mul_ne_zero hg hz0Impl) hDz
  have hValuationIdentityIdentity_50 : P.valuationIdentity (g * z / Φ.D z) = 0 := by
    rw [P.valuationIdentityIdentity_2 hM (mul_ne_zero hg hz0Impl) hDz, hM k F P g z hg hz0Impl, hordImpl, hz]
    omega
  intro hvalImpl
  have h1 := P.algebraMapInProof_8 hV (Or.inr (by omega) : P.oneLeFinrank 0 (g * z / Φ.D z))
  rw [hvalImpl, map_zero, sub_zero] at h1
  rcases h1 with h1 | h1
  · exact ha0 h1
  · omega

private noncomputable def placeInProof_22 (P : PlaceImpl k F) (g : F) : PlaceImpl k F → F :=
  fun Q => if Q = P then g else 0

private theorem placeMembership_2 (P : PlaceImpl k F) (g : F) : placeInProof_22 P g ∈ submodulePlace k F :=
  submoduleSubsetSpanMem_9 {P} _ fun Q hQ => by
    rw [Finset.mem_singleton] at hQ
    simp [placeInProof_22, hQ]

private theorem lamEqFinrankBound (Φ : Frame k F) (lam : (PlaceImpl k F → F) →ₗ[k] k)
    (hlam : ∀ α ∈ submodulePlace k F, ∀ S : Finset (PlaceImpl k F), (∀ P ∉ S, P.oneLeFinrank (-(Φ.K P)) (α P)) →
      lam α = ∑ P ∈ S, Φ.finrankBound P (α P)) (P : PlaceImpl k F) (g : F) :
    lam (placeInProof_22 P g) = Φ.finrankBound P g := by
  rw [hlam _ (placeMembership_2 P g) {P} fun Q hQ => by
    rw [Finset.mem_singleton] at hQ
    simp only [placeInProof_22, hQ, ↓reduceIte]
    exact Q.inlInProof_5 _]
  simp [placeInProof_22]

theorem lamHdiag : PlaceConditionCondition_22 := by
  intro hW schemeInProof_21 _ injectiveAlgebraMap_25 hCardLeR hRS hK hI _ _ hM hA hC _ hP hV k F _ _ _ _ Φ E S h
  obtain ⟨lam, hlam, hdiag⟩ := schemeInProof_21 k F Φ
  constructor
  · rintro ⟨f, hfSImpl, hToFinset_2⟩ q hq
    rw [placeIff_5 hI] at hq
    have hfq : ∀ P ∉ S, P.oneLeFinrank (-(Φ.K P)) (f * q) := fun P errInProof_14 => by
      have := P.algebraMapInProof_3 hM (hToFinset_2 P errInProof_14) (hq P)
      rwa [show -(E P) + (E P - Φ.K P) = -(Φ.K P) by ring] at this
    have hmem : (fun _ : PlaceImpl k F => f * q) ∈ submodulePlace k F := by
      apply Submodule.subset_span
      refine ((S ∪ Φ.K.support).finite_toSet).subset fun P hP => ?_
      by_contra errInProof_14
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or,
        Finsupp.mem_support_iff, not_not] at errInProof_14
      have := hfq P errInProof_14.1
      rw [errInProof_14.2, neg_zero] at this
      exact hP this
    have hsum : ∑ P ∈ S, Φ.finrankBound P (f * q) = 0 := by
      rw [← hlam _ hmem S hfq]
      exact hdiag _ ⟨f * q, rfl⟩
    rw [← hsum]
    refine Finset.sum_congr rfl fun P errInProof_14 => ?_
    have hsplit : h P * q = (h P - f) * q + f * q := by ring
    rw [hsplit, (injectiveAlgebraMap_25 k F Φ P _ _ 1).1]
    have hreg : P.oneLeFinrank (-(Φ.K P)) ((h P - f) * q) := by
      have h1 : P.oneLeFinrank (-(E P)) (h P - f) := by
        have := P.unfoldMapNeg hM (hfSImpl P errInProof_14)
        rwa [neg_sub] at this
      have := P.algebraMapInProof_3 hM h1 (hq P)
      rwa [show -(E P) + (E P - Φ.K P) = -(Φ.K P) by ring] at this
    rw [hCardLeR k F Φ P _ hreg, zero_add]
  · intro pairInProof_27
    by_contra hno
    set β : PlaceImpl k F → F := fun P => if P ∈ S then h P else 0 with hβ
    set W := submodulePlace_2 E ⊔ wittVector_3 k F with hWdef
    have hByIdentity_87 : β ∉ W := by
      intro hmem
      obtain ⟨a, ha, d, hd, sumBound⟩ := Submodule.mem_sup.mp hmem
      obtain ⟨g, rfl⟩ := hd
      apply hno
      refine ⟨g, fun P errInProof_14 => ?_, fun P errInProof_14 => ?_⟩
      · have hPa := congrFun sumBound P
        simp only [hβ, errInProof_14, ↓reduceIte, Pi.add_apply, LinearMap.pi_apply, LinearMap.id_apply] at hPa
        have : g - h P = -(a P) := by rw [← hPa]; ring
        rw [this]
        exact P.unfoldMapNeg hM (submoduleSpanInduction_12 hM hA hC ha P)
      · have hPa := congrFun sumBound P
        simp only [hβ, errInProof_14, ↓reduceIte, Pi.add_apply, LinearMap.pi_apply, LinearMap.id_apply] at hPa
        have : g = -(a P) := by linear_combination hPa
        rw [this]
        exact P.unfoldMapNeg hM (submoduleSpanInduction_12 hM hA hC ha P)
    obtain ⟨μ, hAevalEqCol, hμβ⟩ : ∃ μ : (PlaceImpl k F → F) →ₗ[k] k, (∀ α ∈ W, μ α = 0) ∧ μ β ≠ 0 := by
      have hq : W.mkQ β ≠ 0 := by
        rwa [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
      have := mt (Module.forall_dual_apply_eq_zero_iff k (W.mkQ β)).mp hq
      push Not at this
      obtain ⟨φ, hφ⟩ := this
      refine ⟨φ ∘ₗ W.mkQ, fun α hα => ?_, hφ⟩
      simp [(Submodule.Quotient.mk_eq_zero W).mpr hα]
    have filterInProof_54 : β ≠ 0 := fun h0 => hμβ (by rw [h0, map_zero])
    obtain ⟨P0, -⟩ := Function.ne_iff.mp filterInProof_54
    have hLamIdentity_51 : ∀ α ∈ submodulePlace_2 Φ.K ⊔ wittVector_3 k F, lam α = 0 := by
      intro α hα
      have hle : submodulePlace_2 Φ.K ⊔ wittVector_3 k F ≤ LinearMap.ker lam := by
        refine sup_le (Submodule.span_le.mpr fun x hx => ?_) fun x hx => hdiag x hx
        have hxa : x ∈ submodulePlace k F := by
          apply Submodule.subset_span
          refine (Φ.K.support.finite_toSet).subset fun P hP => ?_
          by_contra hPK
          simp only [Finset.mem_coe, Finsupp.mem_support_iff, not_not] at hPK
          have := hx P
          rw [hPK, neg_zero] at this
          exact hP this
        change lam x = 0
        rw [hlam x hxa ∅ fun P _ => hx P, Finset.sum_empty]
      exact hle hα
    have hLamDistinct_3 : ∃ α ∈ submodulePlace k F, lam α ≠ 0 := by
      obtain ⟨z, hz, hDz⟩ := valuationIdentityIdentity_107 hM hA hP hV Φ P0
      have hz0Impl : z ≠ 0 := fun h0 => hDz (by rw [h0, map_zero])
      refine ⟨placeInProof_22 P0 (z ^ (-(Φ.K P0) - 1)), placeMembership_2 _ _, ?_⟩
      rw [lamEqFinrankBound Φ lam hlam]
      refine resultantNeZero_2 hM hA hP hV hK hRS Φ P0 (zpow_ne_zero _ hz0Impl) ?_
      rw [P0.valuationIdentityIdentity hM hz0Impl, hz, mul_one]
    obtain ⟨f, hf⟩ := hW k F lam μ Φ.K E hLamIdentity_51 hAevalEqCol hLamDistinct_3
    have hfR : f ∈ Φ.R 1 (-E) := by
      rw [placeIff_5 hI]
      intro P
      by_contra hgeImpl
      have rEqZero : f ≠ 0 := fun h0 => hgeImpl (Or.inl h0)
      have hlt : P.valuationIdentity f < E P - Φ.K P := by
        by_contra hle
        exact hgeImpl (Or.inr (by omega))
      obtain ⟨z, hz, hDz⟩ := valuationIdentityIdentity_107 hM hA hP hV Φ P
      have hz0Impl : z ≠ 0 := fun h0 => hDz (by rw [h0, map_zero])
      set v : F := z ^ (-(P.valuationIdentity f) - Φ.K P - 1) with hvImpl
      have hv0Impl : v ≠ 0 := zpow_ne_zero _ hz0Impl
      have hValuationIdentityIdentity_14 : P.valuationIdentity v = -(P.valuationIdentity f) - Φ.K P - 1 := by
        rw [hvImpl, P.valuationIdentityIdentity hM hz0Impl, hz, mul_one]
      have hIsIntegralIdentity_21 : placeInProof_22 P v ∈ submodulePlace_2 E := by
        apply Submodule.subset_span
        intro Q
        by_cases hQ : Q = P
        · simp only [placeInProof_22, hQ, ↓reduceIte]
          exact Or.inr (by omega)
        · simp only [placeInProof_22, hQ, ↓reduceIte]
          exact Q.inlInProof_5 _
      have h1 : μ (placeInProof_22 P v) = 0 := hAevalEqCol _ (Submodule.mem_sup_left hIsIntegralIdentity_21)
      rw [hf _ (placeMembership_2 P v)] at h1
      have hloc : (fun Q => f * placeInProof_22 P v Q) = placeInProof_22 P (f * v) := by
        funext Q
        simp only [placeInProof_22]
        split_ifs <;> simp
      rw [hloc, lamEqFinrankBound Φ lam hlam] at h1
      refine resultantNeZero_2 hM hA hP hV hK hRS Φ P (mul_ne_zero rEqZero hv0Impl) ?_ h1
      rw [hM k F P f v rEqZero hv0Impl, hValuationIdentityIdentity_14]
      ring
    apply hμβ
    have hABound_5 : β ∈ submodulePlace k F := submoduleSubsetSpanMem_9 S β fun P hP => by simp [hβ, hP]
    have hSubmodulePlaceIdentity : (fun P => f * β P) ∈ submodulePlace k F :=
      submoduleSubsetSpanMem_9 S _ fun P hP => by simp [hβ, hP]
    rw [hf β hABound_5, hlam _ hSubmodulePlaceIdentity S fun P hP => by
      simp only [hβ, hP, ↓reduceIte, mul_zero]
      exact P.inlInProof_5 _]
    rw [← pairInProof_27 f hfR]
    refine Finset.sum_congr rfl fun P hP => ?_
    simp only [hβ, hP, ↓reduceIte, mul_comm]

end Arithmetic.FunctionFieldCurves
