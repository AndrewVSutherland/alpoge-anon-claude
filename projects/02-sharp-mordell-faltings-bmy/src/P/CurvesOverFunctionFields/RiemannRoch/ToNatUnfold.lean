import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

namespace QuotientQuotientEquivQuotientSubTheory

private noncomputable def aevalIff_65 (P : PlaceImpl k F) (n : ℤ) (α : PlaceImpl k F → F) : k :=
  P.val (P.aevalIff_4 ^ n * α P)

private noncomputable def placeInProof_17 (P : PlaceImpl k F) (n : ℤ) : PlaceImpl k F → F :=
  fun Q => if Q = P then P.aevalIff_4 ^ n else 0

private theorem placeIff_3 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) {E : EqnLocallyOpensToBaseData k F}
    {α : PlaceImpl k F → F} : α ∈ submodulePlace_2 E ↔ ∀ P : PlaceImpl k F, P.oneLeFinrank (-(E P)) (α P) := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => intro P; exact P.inlInProof_5 _
    | add x y _ _ hx hy => intro P; exact hA k F P _ _ _ (hx P) (hy P)
    | smul c x _ hx =>
      intro P
      have h := P.algebraMapInProof_3 hM (P.algebraMapInProof_4 hC c) (hx P)
      simp only [zero_add] at h
      simpa only [Pi.smul_apply, Algebra.smul_def] using h
  · intro h
    exact Submodule.subset_span h

private theorem submoduleSpanMonoLe_3 {D E : EqnLocallyOpensToBaseData k F} (h : D ≤ E) : submodulePlace_2 D ≤ submodulePlace_2 E :=
  Submodule.span_mono fun _ hα P => P.leTransInProof (neg_le_neg (h P)) (hα P)

omit [IrreducibleSubmoduleCondition k F] in
private theorem wittVectorIff_3 {g : PlaceImpl k F → F} : g ∈ wittVector_3 k F ↔ ∃ f : F, g = fun _ => f := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f, rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨f, rfl⟩

private theorem placeIff (hI : PlaceCondition_2) (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3)
    {E : EqnLocallyOpensToBaseData k F} {f : F} : f ∈ pImpl k E ↔ (fun _ : PlaceImpl k F => f) ∈ submodulePlace_2 E := by
  rw [hI k F, placeIff_3 hM hA hC]

private theorem aevalIffIffSub (hM : PlaceValuationIdentityCondition_2) (hP : PlaceValuationIdentityCondition_5) (P : PlaceImpl k F)
    {m n : ℤ} {x : F} : P.oneLeFinrank m (P.aevalIff_4 ^ n * x) ↔ P.oneLeFinrank (m - n) x := by
  by_cases hx : x = 0
  · simp [hx, PlaceImpl.oneLeFinrank]
  have ht := P.aevalIffNeZero hP
  have hNeInProof : P.aevalIff_4 ^ n * x ≠ 0 := mul_ne_zero (zpow_ne_zero n ht) hx
  rw [P.valuationIdentityIff hNeInProof, P.valuationIdentityIff hx, hM k F P _ _ (zpow_ne_zero n ht) hx, P.valuationIdentityIdentity hM ht,
    P.evalIdentity_6 hP]
  omega

private theorem algebraMapEqMul_14 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) (hV : PlaceAlgebraMapCondition)
    (P : PlaceImpl k F) {x y : F} (hx : P.oneLeFinrank 0 x) (hy : P.oneLeFinrank 0 y) (c : k) :
    P.val (x - algebraMap k F c * y) = P.val x - c * P.val y := by
  apply P.aevalEqC hM hA hC hV
  have h : x - algebraMap k F c * y - algebraMap k F (P.val x - c * P.val y) =
      (x - algebraMap k F (P.val x)) - algebraMap k F c * (y - algebraMap k F (P.val y)) := by
    rw [map_sub, map_mul]
    ring
  rw [h]
  refine P.subEqAddNeg hM hA (P.algebraMapInProof_8 hV hx) ?_
  simpa using P.algebraMapInProof_3 hM (P.algebraMapInProof_4 hC c) (P.algebraMapInProof_8 hV hy)

private theorem iffAlgebraMap (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) (hV : PlaceAlgebraMapCondition)
    (P : PlaceImpl k F) {y : F} (hy : P.oneLeFinrank 0 y) : P.val y = 0 ↔ P.oneLeFinrank 1 y := by
  constructor
  · intro h
    simpa [h] using P.algebraMapInProof_8 hV hy
  · intro h
    exact P.aevalEqC hM hA hC hV (by simpa using h)

private theorem aevalIffIdentity_21 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) (hP : PlaceValuationIdentityCondition_5)
    (hV : PlaceAlgebraMapCondition) {E : EqnLocallyOpensToBaseData k F} (P : PlaceImpl k F) {a b : PlaceImpl k F → F} (ha : a ∈ submodulePlace_2 E)
    (hb : b ∈ submodulePlace_2 E) (c : k) :
    aevalIff_65 P (E P) (a - c • b) = aevalIff_65 P (E P) a - c * aevalIff_65 P (E P) b := by
  rw [placeIff_3 hM hA hC] at ha hb
  have h0 : ∀ β : PlaceImpl k F → F, (∀ Q : PlaceImpl k F, Q.oneLeFinrank (-(E Q)) (β Q)) →
      P.oneLeFinrank 0 (P.aevalIff_4 ^ (E P) * β P) := fun β hβ => by
    rw [aevalIffIffSub hM hP]
    simpa using hβ P
  unfold aevalIff_65
  have h : P.aevalIff_4 ^ (E P) * (a - c • b) P =
      P.aevalIff_4 ^ (E P) * a P - algebraMap k F c * (P.aevalIff_4 ^ (E P) * b P) := by
    rw [Pi.sub_apply, Pi.smul_apply, Algebra.smul_def]
    ring
  rw [h, algebraMapEqMul_14 hM hA hC hV P (h0 a ha) (h0 b hb)]

private theorem aevalIffIff_2 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3)
    (hP : PlaceValuationIdentityCondition_5) (hV : PlaceAlgebraMapCondition) {A C : EqnLocallyOpensToBaseData k F} {P : PlaceImpl k F} (scaleInProof_5 : C P = A P + 1)
    (placeInProof_29 : ∀ Q : PlaceImpl k F, Q ≠ P → C Q = A Q) {α : PlaceImpl k F → F} (hα : α ∈ submodulePlace_2 C) :
    α ∈ submodulePlace_2 A ↔ aevalIff_65 P (C P) α = 0 := by
  rw [placeIff_3 hM hA hC] at hα ⊢
  have h0 : P.oneLeFinrank 0 (P.aevalIff_4 ^ (C P) * α P) := by
    rw [aevalIffIffSub hM hP]
    simpa using hα P
  unfold aevalIff_65
  rw [iffAlgebraMap hM hA hC hV P h0, aevalIffIffSub hM hP, scaleInProof_5,
    show (1 : ℤ) - (A P + 1) = -(A P) by ring]
  constructor
  · intro h
    exact h P
  · intro h Q
    by_cases hQ : Q = P
    · rw [hQ]
      exact h
    · rw [← placeInProof_29 Q hQ]
      exact hα Q

private theorem finiteDimensionalEqFinrank_2 (hLF : FiniteDimensionalCondition) (hSt : FinrankCondition_8) (hI : PlaceCondition_2) (hM : PlaceValuationIdentityCondition_2)
    (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) (hP : PlaceValuationIdentityCondition_5) (hV : PlaceAlgebraMapCondition) (A C : EqnLocallyOpensToBaseData k F)
    (P : PlaceImpl k F) (hCs : C = A + Finsupp.single P 1) (hfin : FiniteDimensional k (subringInProof_12 k A)) :
    FiniteDimensional k (subringInProof_12 k C) ∧ (finrankSubring k A : ℤ) - finrankSubring k C =
      1 - ((Module.finrank k (pImpl k C) : ℤ) - Module.finrank k (pImpl k A)) := by
  have scaleInProof_5 : C P = A P + 1 := by simp [hCs]
  have placeInProof_29 : ∀ Q : PlaceImpl k F, Q ≠ P → C Q = A Q := fun Q hQ => by
    simp [hCs, Ne.symm hQ]
  have hAC : A ≤ C := Finsupp.le_def.mpr fun Q => by
    by_cases hQ : Q = P
    · rw [hQ, scaleInProof_5]
      omega
    · rw [placeInProof_29 Q hQ]
  have hdegImpl : (C - A).asIdealEqP = 1 := by
    simp [hCs, EqnLocallyOpensToBaseData.asIdealEqP]
  have hstepImpl := hSt k F A C hAC
  rw [hdegImpl] at hstepImpl
  have := hLF k F A
  have := hLF k F C
  have hlength : pImpl k A ≤ pImpl k C := withZeroExpLeExpLe hI hAC
  have hmono := Submodule.finrank_mono hlength
  have hsup : submodulePlace_2 A ⊔ wittVector_3 k F ≤ submodulePlace_2 C ⊔ wittVector_3 k F := sup_le_sup_right (submoduleSpanMonoLe_3 hAC) _
  unfold finrankSubring
  by_cases hcaseImpl : pImpl k C ≤ pImpl k A
  ·
    have hLeq : pImpl k C = pImpl k A := le_antisymm hcaseImpl hlength
    have heC : placeInProof_17 P (-(C P)) ∈ submodulePlace_2 C := by
      rw [placeIff_3 hM hA hC]
      intro Q
      by_cases hQ : Q = P
      · rw [hQ]
        simp only [placeInProof_17, ↓reduceIte]
        refine Or.inr ?_
        rw [P.valuationIdentityIdentity hM (P.aevalIffNeZero hP), P.evalIdentity_6 hP, mul_one]
      · simp only [placeInProof_17, hQ, ↓reduceIte]
        exact Q.inlInProof_5 _
    have hAevalIffIdentity : aevalIff_65 P (C P) (placeInProof_17 P (-(C P))) = 1 := by
      simp only [aevalIff_65, placeInProof_17, ↓reduceIte]
      rw [← zpow_add₀ (P.aevalIffNeZero hP), add_neg_cancel, zpow_zero]
      simpa using P.algebraMapEqC hM hA hC hV (1 : k)
    have hPlaceEqBy_2 : placeInProof_17 P (-(C P)) ∈ submodulePlace k F := by
      apply Submodule.subset_span
      refine (Set.finite_singleton P).subset fun Q hQ => ?_
      rw [Set.mem_singleton_iff]
      by_contra hNeInProof
      apply hQ
      simp only [placeInProof_17, hNeInProof, ↓reduceIte]
      exact Q.inlInProof_5 0
    set aevalIdentityEqArithmeticAction := Submodule.comap (submodulePlace k F).subtype (submodulePlace_2 A ⊔ wittVector_3 k F) with hSA
    set MonotoneCharZeroCondition := Submodule.comap (submodulePlace k F).subtype (submodulePlace_2 C ⊔ wittVector_3 k F) with hSC
    have hS : aevalIdentityEqArithmeticAction ≤ MonotoneCharZeroCondition := Submodule.comap_mono hsup
    let e : submodulePlace k F := ⟨placeInProof_17 P (-(C P)), hPlaceEqBy_2⟩
    have hByIdentity_500 : e ∈ MonotoneCharZeroCondition := by
      rw [hSC, Submodule.mem_comap]
      exact Submodule.mem_sup_left heC
    have hByIdentity_343 : e ∉ aevalIdentityEqArithmeticAction := by
      intro h
      rw [hSA, Submodule.mem_comap, Submodule.mem_sup] at h
      obtain ⟨a, ha, g, hg, hagImpl⟩ := h
      obtain ⟨f, rfl⟩ := wittVectorIff_3.mp hg
      have hAlgebraMapEqAdd_2 : placeInProof_17 P (-(C P)) = a + fun _ => f := hagImpl.symm
      have hfC : (fun _ : PlaceImpl k F => f) ∈ submodulePlace_2 C := by
        have h' : (fun _ : PlaceImpl k F => f) = placeInProof_17 P (-(C P)) - a := by
          rw [hAlgebraMapEqAdd_2]
          abel
        rw [h']
        exact sub_mem heC (submoduleSpanMonoLe_3 hAC ha)
      have hfA : (fun _ : PlaceImpl k F => f) ∈ submodulePlace_2 A :=
        (placeIff hI hM hA hC).mp (hcaseImpl ((placeIff hI hM hA hC).mpr hfC))
      have germInProof_15 : placeInProof_17 P (-(C P)) ∈ submodulePlace_2 A := by
        rw [hAlgebraMapEqAdd_2]
        exact add_mem ha hfA
      have h0 := (aevalIffIff_2 hM hA hC hP hV scaleInProof_5 placeInProof_29 heC).mp germInProof_15
      rw [hAevalIffIdentity] at h0
      exact one_ne_zero h0
    have hK : MonotoneCharZeroCondition.map aevalIdentityEqArithmeticAction.mkQ = k ∙ aevalIdentityEqArithmeticAction.mkQ e := by
      apply le_antisymm
      · rintro _ ⟨x, hx, rfl⟩
        simp only [SetLike.mem_coe, hSC, Submodule.mem_comap, Submodule.mem_sup] at hx
        obtain ⟨a, ha, g, hg, hagImpl⟩ := hx
        rw [Submodule.mem_span_singleton]
        refine ⟨aevalIff_65 P (C P) a, (sub_eq_zero.mp ?_).symm⟩
        rw [← map_smul, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hSA,
          Submodule.mem_comap, Submodule.mem_sup]
        refine ⟨a - aevalIff_65 P (C P) a • placeInProof_17 P (-(C P)), ?_, g, hg, ?_⟩
        · rw [aevalIffIff_2 hM hA hC hP hV scaleInProof_5 placeInProof_29 (sub_mem ha (Submodule.smul_mem _ _ heC)),
            aevalIffIdentity_21 hM hA hC hP hV P ha heC, hAevalIffIdentity, mul_one, sub_self]
        · simp only [Submodule.subtype_apply, Submodule.coe_sub, Submodule.coe_smul, e]
          rw [show (x : PlaceImpl k F → F) = a + g from hagImpl.symm]
          abel
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact ⟨e, hByIdentity_500, rfl⟩
    have hNeInProof : aevalIdentityEqArithmeticAction.mkQ e ≠ 0 := by
      rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
      exact hByIdentity_343
    have hK1 : Module.finrank k (MonotoneCharZeroCondition.map aevalIdentityEqArithmeticAction.mkQ) = 1 := by
      rw [hK]
      exact finrank_span_singleton hNeInProof
    let eqv := Submodule.quotientQuotientEquivQuotient aevalIdentityEqArithmeticAction MonotoneCharZeroCondition hS
    have : FiniteDimensional k (subringInProof_12 k C) := LinearEquiv.finiteDimensional eqv
    refine ⟨this, ?_⟩
    have h1 := Submodule.finrank_quotient_add_finrank (MonotoneCharZeroCondition.map aevalIdentityEqArithmeticAction.mkQ)
    rw [LinearEquiv.finrank_eq eqv, hK1] at h1
    rw [hLeq]
    change ((Module.finrank k (submodulePlace k F ⧸ aevalIdentityEqArithmeticAction) : ℕ) : ℤ) - Module.finrank k (submodulePlace k F ⧸ MonotoneCharZeroCondition) = _
    omega
  ·
    obtain ⟨f, hfC, hfA⟩ := SetLike.not_le_iff_exists.mp hcaseImpl
    have hlt : Module.finrank k (pImpl k A) < Module.finrank k (pImpl k C) :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hlength fun h => hfA (h ▸ hfC))
    have hb := (placeIff hI hM hA hC).mp hfC
    have hMem_21 : (fun _ : PlaceImpl k F => f) ∉ submodulePlace_2 A := fun h => hfA ((placeIff hI hM hA hC).mpr h)
    have startInProof : aevalIff_65 P (C P) (fun _ : PlaceImpl k F => f) ≠ 0 := fun h =>
      hMem_21 ((aevalIffIff_2 hM hA hC hP hV scaleInProof_5 placeInProof_29 hb).mpr h)
    have heq : Submodule.comap (submodulePlace k F).subtype (submodulePlace_2 A ⊔ wittVector_3 k F) =
        Submodule.comap (submodulePlace k F).subtype (submodulePlace_2 C ⊔ wittVector_3 k F) := by
      refine le_antisymm (Submodule.comap_mono hsup) fun x hx => ?_
      rw [Submodule.mem_comap, Submodule.mem_sup] at hx ⊢
      obtain ⟨a, ha, g, hg, hagImpl⟩ := hx
      set r := aevalIff_65 P (C P) a / aevalIff_65 P (C P) (fun _ : PlaceImpl k F => f)
      refine ⟨a - r • (fun _ : PlaceImpl k F => f), ?_, r • (fun _ : PlaceImpl k F => f) + g, ?_, ?_⟩
      · rw [aevalIffIff_2 hM hA hC hP hV scaleInProof_5 placeInProof_29 (sub_mem ha (Submodule.smul_mem _ _ hb)),
          aevalIffIdentity_21 hM hA hC hP hV P ha hb, div_mul_cancel₀ _ startInProof, sub_self]
      · exact add_mem (Submodule.smul_mem _ _ (wittVectorIff_3.mpr ⟨f, rfl⟩)) hg
      · rw [← hagImpl]
        abel
    let eqv := Submodule.quotEquivOfEq _ _ heq
    have : FiniteDimensional k (subringInProof_12 k C) := LinearEquiv.finiteDimensional eqv
    refine ⟨this, ?_⟩
    have h2 : Module.finrank k (subringInProof_12 k A) = Module.finrank k (subringInProof_12 k C) := eqv.finrank_eq
    omega

omit [IrreducibleSubmoduleCondition k F] in
private theorem dEqZero_17 (D : EqnLocallyOpensToBaseData k F) (h0 : 0 ≤ D) (hd : D.asIdealEqP = 0) :
    D = 0 := by
  unfold EqnLocallyOpensToBaseData.asIdealEqP Finsupp.sum at hd
  rw [Finset.sum_eq_zero_iff_of_nonneg fun P _ => h0 P] at hd
  ext P
  by_cases hP : P ∈ D.support
  · exact hd P hP
  · simpa using Finsupp.notMem_support_iff.mp hP

private theorem finiteDimensionalEqFinrank_8 (hLF : FiniteDimensionalCondition) (hSt : FinrankCondition_8) (hI : PlaceCondition_2) (hM : PlaceValuationIdentityCondition_2)
    (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) (hP : PlaceValuationIdentityCondition_5) (hV : PlaceAlgebraMapCondition) (n : ℕ) :
    ∀ A B : EqnLocallyOpensToBaseData k F, A ≤ B → (B - A).asIdealEqP = n → FiniteDimensional k (subringInProof_12 k A) →
      FiniteDimensional k (subringInProof_12 k B) ∧ (finrankSubring k A : ℤ) - finrankSubring k B =
        (B - A).asIdealEqP - ((Module.finrank k (pImpl k B) : ℤ) - Module.finrank k (pImpl k A)) := by
  induction n with
  | zero =>
    intro A B hAB hd hfin
    have hBA : B - A = 0 :=
      dEqZero_17 _ (sub_nonneg.mpr hAB) (by simpa using hd)
    obtain rfl : B = A := sub_eq_zero.mp hBA
    exact ⟨hfin, by simp [EqnLocallyOpensToBaseData.asIdealEqP]⟩
  | succ n ih =>
    intro A B hAB hd hfin
    have hNeInProof : B - A ≠ 0 := by
      intro h
      rw [h] at hd
      simp [EqnLocallyOpensToBaseData.asIdealEqP] at hd
      omega
    obtain ⟨P, hPNeBot⟩ : ∃ P, (B - A) P ≠ 0 := by
      by_contra h
      exact hNeInProof (Finsupp.ext fun Q => not_not.mp fun hQ => h ⟨Q, hQ⟩)
    have hlt : A P < B P := by
      have h1 := hAB P
      have h2 : B P - A P ≠ 0 := by simpa using hPNeBot
      omega
    set C := A + Finsupp.single P 1 with hCs
    have hCB : C ≤ B := Finsupp.le_def.mpr fun Q => by
      by_cases hQ : Q = P
      · rw [hQ]
        simp [C]
        omega
      · have := hAB Q
        simp [C, Ne.symm hQ, this]
    have hdegImpl : (B - C).asIdealEqP = n := by
      rw [hCs, sub_add_eq_sub_sub, EqnLocallyOpensToBaseData.aevalLeTotalDegree, hd]
      simp [EqnLocallyOpensToBaseData.asIdealEqP]
    obtain ⟨hfC, h1⟩ := finiteDimensionalEqFinrank_2 hLF hSt hI hM hA hC hP hV A C P hCs hfin
    obtain ⟨hfB, h2⟩ := ih C B hCB hdegImpl hfC
    refine ⟨hfB, ?_⟩
    rw [hd]
    rw [hdegImpl] at h2
    push_cast
    omega

end QuotientQuotientEquivQuotientSubTheory

theorem toNatUnfold : PlaceConditionFinrankCondition_4 := by
  intro _ hLF hSt hI hM hA hC _ hP hV k F _ _ _ _ A B hAB hfin
  have hdn : (B - A).asIdealEqP = ((B - A).asIdealEqP.toNat : ℤ) := by
    have : 0 ≤ (B - A).asIdealEqP := by
      unfold EqnLocallyOpensToBaseData.asIdealEqP Finsupp.sum
      exact Finset.sum_nonneg fun P _ => sub_nonneg.mpr (hAB P)
    omega
  exact QuotientQuotientEquivQuotientSubTheory.finiteDimensionalEqFinrank_8 hLF hSt hI hM hA hC hP hV _ A B hAB hdn hfin

end Arithmetic.FunctionFieldCurves
