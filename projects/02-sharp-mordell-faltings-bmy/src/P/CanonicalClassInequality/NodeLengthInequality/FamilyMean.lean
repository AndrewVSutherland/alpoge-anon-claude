import P.CanonicalClassInequality.NodeLengthInequality.Uniform
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves
open scoped NNReal Classical

namespace TopIdentityGenusCondition

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem dropEqZero {V : Type} [AddCommGroup V] [Module Ω V] (ν ν' : V → ℝ≥0) (W : Submodule Ω V)
    (h : ∀ v ∈ W, ν' v = ν v) : drop ν ν' W = 0 := by
  have hb : ∀ j, algebraMapIdentity W j ∈ W := fun j => by
    unfold algebraMapIdentity
    split_ifs
    · exact (Module.finBasis Ω W j).2
    · exact W.zero_mem
  have hvImpl : integralIdentity Ω ν (algebraMapIdentity W) = integralIdentity Ω ν' (algebraMapIdentity W) := by
    unfold integralIdentity
    congr 1
    funext g
    refine Finset.prod_congr rfl fun i _ => (h _ ?_).symm
    exact W.sum_mem fun j _ => W.smul_mem _ (hb j)
  rw [drop, hvImpl, sub_self]

theorem oneBound_312 (X : Frame Ω F) (b : Valuation Ω ℝ≥0) {ρ r : ℕ} (η : Fin ρ → F) (ξ : Fin r → F →ₗ[Ω] Ω)
    (hspanImpl : Submodule.span Ω (Set.range η) = X.R 2 0) (appendInProof_8 : UnivSupCondition b (sSupInProof X 2 b) η)
    (hξ : ∀ a j, b (ξ a (η j)) ≤ 1) {q : F} (hq : q ∈ X.R 2 0) (hq1Impl : sSupInProof X 2 b q ≤ 1) (a : Fin r) :
    b (ξ a q) ≤ 1 := by
  rw [← hspanImpl, Submodule.mem_span_range_iff_exists_fun] at hq
  obtain ⟨c, rfl⟩ := hq
  rw [appendInProof_8 c] at hq1Impl
  rw [map_sum]
  refine Valuation.map_sum_le _ fun j _ => ?_
  rw [map_smul, smul_eq_mul, map_mul]
  exact mul_le_one' ((Finset.le_sup (f := fun i => b (c i)) (Finset.mem_univ j)).trans hq1Impl) (hξ a j)

omit [Algebra L Ω] in
theorem dimEqZero_4 {S : FintFieldAlgRedData L} (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (M : EtaleCoordinates Ω F S) {ρ r : ℕ}
    (η : Fin ρ → F) (ξ : Fin r → F →ₗ[Ω] Ω) (hspanImpl : Submodule.span Ω (Set.range η) = X.R 2 0)
    (appendInProof_8 : UnivSupCondition b (sSupInProof X 2 b) η) (hξ : ∀ a j, b (ξ a (η j)) ≤ 1) : dimInProof X b M ∅ ξ = 0 := by
  have hmem : ∀ j, η j ∈ sSupGen X b M ∅ := fun j => by
    refine ⟨hspanImpl ▸ Submodule.subset_span ⟨j, rfl⟩, ?_, by simp⟩
    have := appendInProof_8 (Pi.single j 1)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    rw [this]
    refine Finset.sup_le fun i _ => ?_
    split_ifs <;> simp
  have hle : ∀ v ∈ X.R 2 0, ∀ a, b (ξ a v) ≤ expLen b (sSupGen X b M ∅) v := by
    intro v hvImpl a
    have hNeInProof : {s | ∃ (n : ℕ) (c : Fin n → Ω) (q : Fin n → F), (∀ i, q i ∈ sSupGen X b M ∅) ∧
        (∀ i, b (c i) ≤ s) ∧ v = ∑ i, c i • q i}.Nonempty := by
      have hv' := hvImpl
      rw [← hspanImpl, Submodule.mem_span_range_iff_exists_fun] at hv'
      obtain ⟨c, hc⟩ := hv'
      exact ⟨Finset.univ.sup fun i => b (c i), ρ, c, η, hmem,
        fun i => Finset.le_sup (f := fun i => b (c i)) (Finset.mem_univ i), hc.symm⟩
    refine le_csInf hNeInProof ?_
    rintro s ⟨n, c, q, hq, hc, rfl⟩
    rw [map_sum]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [map_smul, smul_eq_mul, map_mul]
    simpa using mul_le_mul' (hc i) (oneBound_312 X b η ξ hspanImpl appendInProof_8 hξ (hq i).1 (hq i).2.1 a)
  unfold dimInProof
  rw [dropEqZero _ _ _ fun v hvImpl => ?_]
  · simp
  · simp only [Pi.sup_apply]
    exact sup_eq_left.2 (Finset.sup_le fun a _ => hle v hvImpl a)


theorem topRangeBound_2 (k : SchemeBranchSmoothCurveIntegralData) [IrreducibleSubmoduleCondition Ω F] {t : Ω} (ht : ElimInrCondition L t) (hg : 2 ≤ genusImpl Ω F) (X : Frame Ω F)
    (b : FieldPointAbsoluteValueStrictData L t) {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S} (hM : IdealMvPolynomialCutMoveData X b.1 M) (hn : S.rangeBound = ∅) : S.GenusRangeBoundCondition := by
  have ihInProof_2 : ∀ β, S.topInProof β = β := fun β => by
    by_contra h
    have : β ∈ S.rangeBound := by
      unfold FintFieldAlgRedData.rangeBound
      exact (Set.Finite.mem_toFinset _).2 h
    simp [hn] at this
  have hconn := k.conn L Ω F t ht hg X b S M hM
  have hdegImpl := k.model.degree L Ω F t ht X b S M hM.pre
  have honeImpl : ∀ i j : S.ι, i = j := fun i j => by
    have := hconn {i} ⟨i, rfl⟩ fun β hβ => by rw [ihInProof_2]; exact hβ
    have hj : j ∈ ({i} : Set S.ι) := this ▸ Set.mem_univ j
    exact (Set.mem_singleton_iff.1 hj).symm
  refine ⟨fun i => ?_, fun β hβ => by simp [hn] at hβ⟩
  have hsum : ∑ j, S.d j = S.d i := by
    rw [Fintype.sum_eq_single i fun j hj => absurd (honeImpl j i) hj]
  have : (2 : ℤ) ≤ genusImpl Ω F := by exact_mod_cast hg
  refine ⟨by omega, fun h => by omega⟩


theorem valuationEqUnder (hC : CardInjectiveSupportMonomialPrimes) [IrreducibleSubmoduleCondition Ω F] (P : PlaceImpl Ω F) {a : F} (ha : P.oneLeFinrank 0 a) (n : ℕ) :
    P.oneLeFinrank 0 (a ^ n) ∧ P.val (a ^ n) = P.val a ^ n := by
  induction n with
  | zero =>
    refine ⟨by simpa using P.algebraMapInProof_4 hC.ratFunc (1 : Ω), ?_⟩
    simpa using P.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (1 : Ω)
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine ⟨by simpa using P.algebraMapInProof_3 hC.unfoldVAdd ih.1 ha, ?_⟩
    rw [P.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 ih.1 ha, ih.2]

theorem unfoldVAddAlgebraMapEq (hC : CardInjectiveSupportMonomialPrimes) [IrreducibleSubmoduleCondition Ω F] (P : PlaceImpl Ω F) {a : F} (ha : P.oneLeFinrank 0 a) :
    P.val (-a) = -P.val a := by
  apply P.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2
  have h := P.unfoldMapNeg hC.unfoldVAdd (P.algebraMapInProof_8 hC.ratFunc_2 ha)
  rw [map_neg]
  convert h using 1
  ring


theorem tNeEquiv (k : SchemeBranchSmoothCurveIntegralData) [IrreducibleSubmoduleCondition Ω F] {t : Ω} (ht : ElimInrCondition L t) (hg : 2 ≤ genusImpl Ω F) (X : Frame Ω F)
    (b : FieldPointAbsoluteValueStrictData L t) {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S} (hM : IdealMvPolynomialCutMoveData X b.1 M) (hB : S.GenusRangeBoundCondition) (x : PlaceImpl Ω F) :
    ∃ s ∈ X.R 3 0, sSupInProof X 3 b.1 s ≤ 1 ∧ x.oneLeFinrank 0 (s * M.gen X (M.sp x) ^ 3) ∧
      b.1 (x.val (s * M.gen X (M.sp x) ^ 3)) = 1 := by
  have hC := k.aevalEqAlgebraMap
  obtain ⟨s, hs, hsn, h1⟩ := k.mvPolynomialInProof_271 L Ω F t ht hg X b S M hM hB x
  refine ⟨s, hs, hsn, ?_⟩
  simp only [Height.ringHomBound_2, LieDerivativeTraces.prodGt] at h1
  have hz1Impl : x.valuationIdentity x.aevalIff_4 = 1 := x.evalIdentity_6 hC.ratFunc_3
  obtain ⟨hD, hK⟩ := X.valuationIdentityDistinct hC.ratFunc hC.frameCondition hC.derivationCondition hC.ratFunc_9 x hz1Impl
  have hToNatIdentity : x.valuationIdentity (M.gen X (M.sp x)) = X.K x := (k.form.formsImpl L Ω F t ht hg X b S M hM).2.1 _ x (Or.inl rfl)
  have hsx : x.oneLeFinrank (-(3 * X.K x)) s := by simpa using (hC.placeCondition Ω F _ s).1 hs x
  have rEqZero : x.oneLeFinrank 0 (s / X.D x.aevalIff_4 ^ (3 : ℤ)) := by
    by_cases hs0 : s = 0
    · left; simp [hs0]
    right
    rw [x.valuationIdentityIdentity_2 hC.unfoldVAdd hs0 (zpow_ne_zero _ hD), x.valuationIdentityIdentity hC.unfoldVAdd hD]
    have := hsx.resolve_left hs0
    omega
  have listHeightLog : x.oneLeFinrank 0 (M.gen X (M.sp x) * X.D x.aevalIff_4) := by
    by_cases hg0 : M.gen X (M.sp x) = 0
    · left; simp [hg0]
    right
    rw [hC.unfoldVAdd Ω F x _ _ hg0 hD, hToNatIdentity]
    omega
  have hordImpl : x.valuationIdentity (s / X.D x.aevalIff_4 ^ (3 : ℤ)) = 0 := by
    by_cases hf' : s / X.D x.aevalIff_4 ^ (3 : ℤ) = 0
    · rw [hf', PlaceImpl.valuationEqWithZero]
    have hle : 0 ≤ x.valuationIdentity (s / X.D x.aevalIff_4 ^ (3 : ℤ)) := rEqZero.resolve_left hf'
    by_contra hNeInProof
    have hpos : 0 < x.valuationIdentity (s / X.D x.aevalIff_4 ^ (3 : ℤ)) := lt_of_le_of_ne hle (Ne.symm hNeInProof)
    simp only [PlaceImpl.aevalEqZero_4, hpos, ↓reduceIte, map_zero, zero_mul] at h1
    exact zero_ne_one h1
  simp only [PlaceImpl.aevalEqZero_4, hordImpl] at h1
  simp only [sub_zero, Int.toNat_zero, PlaceImpl.polynomialMvPolynomial_17, hordImpl, neg_zero, zpow_zero, mul_one] at h1
  have heq : s * M.gen X (M.sp x) ^ 3 =
      s / X.D x.aevalIff_4 ^ (3 : ℤ) * (M.gen X (M.sp x) * X.D x.aevalIff_4) ^ 3 := by
    field_simp
  have hp := valuationEqUnder hC x listHeightLog 3
  rw [heq]
  refine ⟨by simpa using x.algebraMapInProof_3 hC.unfoldVAdd rEqZero hp.1, ?_⟩
  rw [x.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 rEqZero hp.1, hp.2, map_mul, map_pow]
  exact h1


theorem sSupNeZero (k : SchemeBranchSmoothCurveIntegralData) [IrreducibleSubmoduleCondition Ω F] {t : Ω} (ht : ElimInrCondition L t) (hg : 2 ≤ genusImpl Ω F) (X : Frame Ω F)
    (b : FieldPointAbsoluteValueStrictData L t) {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S} (hM : IdealMvPolynomialCutMoveData X b.1 M) (hB : S.GenusRangeBoundCondition) (β : S.endInProof) :
    ∃ s ∈ X.R 3 0, sSupInProof X 3 b.1 s ≤ 1 ∧ β.2.val (M.red β.1 (s * M.gen X β ^ 3)) ≠ 0 := by
  have hC := k.aevalEqAlgebraMap
  obtain ⟨-, hMap_2, hmapSpan, frameCondition_2, -⟩ := k.form.formsImpl L Ω F t ht hg X b S M hM
  obtain ⟨x, hx⟩ := hM.hitImpl β
  obtain ⟨s, hs, hsn, hx0, h1⟩ := tNeEquiv k ht hg X b hM hB x
  refine ⟨s, hs, hsn, ?_⟩
  have hLtInProof_10 : s * M.gen X β ^ 3 = s * M.gen X (M.sp x) ^ 3 ∨
      s * M.gen X β ^ 3 = -(s * M.gen X (M.sp x) ^ 3) := by
    rcases hx with hx | hx
    · left; rw [hx]
    · by_cases ho : S.topInProof β = β
      · left; rw [hx, ho]
      · right
        have hn : β ∈ S.rangeBound := by
          unfold FintFieldAlgRedData.rangeBound
          exact (Set.Finite.mem_toFinset _).2 ho
        rw [hx, (k.model.parInProof L Ω F t ht X b S M hM.pre β hn).1]
        ring
  have hsx : ∀ P : PlaceImpl Ω F, P.oneLeFinrank (-(3 * X.K P)) s := fun P => by
    simpa using (hC.placeCondition Ω F _ s).1 hs P
  have hvImpl : ∀ i, M.mvPolynomialEqEval_2 X (-1) i (M.gen X β) = 1 → M.v i (s * M.gen X β ^ 3) ≤ 1 := fun i hi => by
    have hD := ((k.model.vertex L Ω F t ht X b S M hM.pre) i).2.2
    have he : s * M.gen X β ^ 3 =
        s / X.D (M.z i) ^ (3 : ℤ) * (M.gen X β / X.D (M.z i) ^ (-1 : ℤ)) ^ 3 := by
      rw [zpow_neg_one]
      field_simp
    unfold EtaleCoordinates.mvPolynomialEqEval_2 at hi
    rw [he, map_mul, map_pow, hi, one_pow, mul_one]
    calc M.v i (s / X.D (M.z i) ^ (3 : ℤ)) = M.mvPolynomialEqEval_2 X 3 i s := rfl
      _ ≤ sSupInProof X 3 b.1 s := by
        rw [frameCondition_2 3 (by norm_num) s hs]
        exact Finset.le_sup (f := fun i => M.mvPolynomialEqEval_2 X 3 i s) (Finset.mem_univ i)
      _ ≤ 1 := hsn
  have hO : s * M.gen X β ^ 3 ∈ M.idealMvPowerSeries β := by
    refine ⟨fun x' hx' => ?_, hvImpl _ (hmapSpan β).1, hvImpl _ (hmapSpan β).2.1⟩
    by_cases hg0 : M.gen X β = 0
    · left; simp [hg0]
    have h3 : x'.oneLeFinrank (3 * X.K x') (M.gen X β ^ 3) :=
      Or.inr (by rw [x'.orderIdentity_3 hC.unfoldVAdd hg0, hMap_2 β x' hx']; push_cast; rfl)
    simpa using x'.algebraMapInProof_3 hC.unfoldVAdd (hsx x') h3
  have honeImpl : b.1 (x.val (s * M.gen X β ^ 3)) = 1 := by
    rcases hLtInProof_10 with e | e
    · rw [e]; exact h1
    · rw [e, unfoldVAddAlgebraMapEq hC x hx0, Valuation.map_neg]; exact h1
  intro h0
  have hlt := (hM.value β _ hO).2 x hx
  rw [h0, map_zero, sub_zero, honeImpl] at hlt
  exact lt_irrefl _ hlt


end TopIdentityGenusCondition

open TopIdentityGenusCondition in
theorem familyMean : RulesConditionUniformCondition_2 := by
  intro k _ L Ω F _ _ _ _ _ _ t ht hg ρ r E η ξ hE
  obtain ⟨C, hCX⟩ := k.family L Ω F t ht E.X
  have aevalEqZero := k.meanInProof ht
  have hMulLeMulOfNonnegLeftIdentity_2 : ∀ (b : FieldPointAbsoluteValueStrictData L t) {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S}, IdealMvPolynomialCutMoveData E.X b.1 M → S.GenusRangeBoundCondition →
      ModelRangeBoundGenParData E.X b.1 M ∅ :=
    fun b S M hM hB => ⟨hM, Finset.empty_subset _, sSupNeZero k ht hg E.X b hM hB, by simp⟩
  refine ⟨fun b => ?_, ?_⟩
  · obtain ⟨S, M, hM, hB, -⟩ := k.intermediateFieldAlgebraicNumbers L Ω F t ht hg C b
    rw [hCX] at hM
    exact ⟨S, M, hMulLeMulOfNonnegLeftIdentity_2 b hM hB⟩
  · have h1 := (k.nodal L Ω F t ht hg C).2.1
    have h2 := k.bundleInProof_3 L Ω F t ht hg C 2 (by norm_num) ρ η hE.ind fun i => by
      rw [hCX, ← hE.span]
      exact Submodule.subset_span ⟨i, rfl⟩
    have h3 := oneNeZeroMem aevalEqZero (Finset.univ.image fun p : Fin r × Fin ρ => E.Ξ p.1 p.2)
    refine hNNInProof (aevalEqZero.both _ _ h1 (aevalEqZero.both _ _ h2 h3)) fun b ⟨hG, appendInProof_8, hI⟩ => ?_
    obtain ⟨S, M, hM, hn, -⟩ := hG
    rw [hCX] at hM
    refine ⟨S, M, hMulLeMulOfNonnegLeftIdentity_2 b hM (topRangeBound_2 k ht hg E.X b hM hn), hn, ?_⟩
    have hSumEqUniv : UnivSupCondition b.1 (sSupInProof E.X 2 b.1) η := by
      simpa [MvPolynomialDenCondition.ν, hCX] using appendInProof_8
    rw [dimEqZero_4 E.X b.1 M η ξ hE.span hSumEqUniv fun a j => ?_]
    rw [← hE.formsImpl]
    exact (hI _ (Finset.mem_image.2 ⟨(a, j), Finset.mem_univ _, rfl⟩)).1

end Arithmetic.Parshin.CanonicalClassInequality
