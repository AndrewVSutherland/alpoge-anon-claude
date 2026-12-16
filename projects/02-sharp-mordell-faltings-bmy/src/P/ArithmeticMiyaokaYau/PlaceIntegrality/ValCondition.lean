import P.ArithmeticMiyaokaYau.PlaceIntegrality.SchemeFrame

noncomputable section

namespace Arithmetic.Parshin.ConeFintypeDecEqLabelData

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting PluricanonicalDegree Polynomial
open SmoothCurve (embeddingInProof IsPullbackSpecCondition CoeffConditionCondition supportLogHeight)
open scoped Classical


namespace valCondition_4

section Ord

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (hC : CardInjectiveSupportMonomialPrimes)
include hC

theorem algebraMapInProof_3 {P : PlaceImpl k F} {m n : ℤ} {a b : F} (ha : P.oneLeFinrank m a) (hb : P.oneLeFinrank n b) :
    P.oneLeFinrank (m + n) (a * b) := by
  by_cases h0 : a = 0
  · left; simp [h0]
  by_cases h1 : b = 0
  · left; simp [h1]
  rcases ha with ha | ha
  · exact absurd ha h0
  rcases hb with hb | hb
  · exact absurd hb h1
  right
  rw [hC.unfoldVAdd k F P a b h0 h1]
  omega

theorem algebraMapInProof_4 (P : PlaceImpl k F) (c : k) : P.oneLeFinrank 0 (algebraMap k F c) := by
  by_cases h : c = 0
  · left; simp [h]
  · right; rw [hC.ratFunc k F P c h]

theorem nonunitsIff (P : PlaceImpl k F) : P.oneLeFinrank 0 (1 : F) := by
  simpa using algebraMapInProof_4 hC P 1

omit hC [IrreducibleSubmoduleCondition k F] in
theorem leTransInProof {P : PlaceImpl k F} {m n : ℤ} {a : F} (h : P.oneLeFinrank n a) (hmn : m ≤ n) : P.oneLeFinrank m a :=
  h.imp id (fun h => le_trans hmn h)

theorem unfoldMapNeg {P : PlaceImpl k F} {n : ℤ} {a : F} (h : P.oneLeFinrank n a) : P.oneLeFinrank n (-a) := by
  have := algebraMapInProof_3 hC (algebraMapInProof_4 hC P (-1 : k)) h
  simpa using this

theorem subEqAddNeg {P : PlaceImpl k F} {n : ℤ} {a b : F} (ha : P.oneLeFinrank n a) (hb : P.oneLeFinrank n b) :
    P.oneLeFinrank n (a - b) := by
  rw [sub_eq_add_neg]; exact hC.addValuationWithTop k F P n _ _ ha (unfoldMapNeg hC hb)

theorem succPowSucc_2 {P : PlaceImpl k F} {n : ℤ} {a : F} (h : P.oneLeFinrank n a) (i : ℕ) :
    P.oneLeFinrank (i * n) (a ^ i) := by
  induction i with
  | zero => simpa using nonunitsIff hC P
  | succ i ih =>
    rw [pow_succ]
    convert algebraMapInProof_3 hC ih h using 1
    push_cast; ring

theorem cardMembership_11 {P : PlaceImpl k F} {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.oneLeFinrank 0 (f i)) : P.oneLeFinrank 0 (∏ i ∈ s, f i) :=
  Finset.prod_induction _ (P.oneLeFinrank 0) (fun a b ha hb => by simpa using algebraMapInProof_3 hC ha hb)
    (nonunitsIff hC P) h

theorem sumMembership {P : PlaceImpl k F} {n : ℤ} {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.oneLeFinrank n (f i)) : P.oneLeFinrank n (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (P.oneLeFinrank n) (fun a b ha hb => hC.addValuationWithTop k F P n a b ha hb) (Or.inl rfl) h

theorem aevalEqC {P : PlaceImpl k F} {a : F} {c : k} (h : P.oneLeFinrank 1 (a - algebraMap k F c)) :
    P.val a = c := by
  have hex : ∃ c : k, P.oneLeFinrank 1 (a - algebraMap k F c) := ⟨c, h⟩
  have hvImpl : P.val a = Classical.choose hex := by
    simp [PlaceImpl.val, hex]
  have hs := Classical.choose_spec hex
  rw [hvImpl]
  by_contra hNeInProof
  have h2 : P.oneLeFinrank 1 (algebraMap k F (c - Classical.choose hex)) := by
    have := subEqAddNeg hC hs h
    convert this using 1
    simp [map_sub]
  rcases h2 with h2 | h2
  · apply hNeInProof
    have := (algebraMap k F).injective (h2.trans (map_zero _).symm)
    exact (sub_eq_zero.mp this).symm
  · rw [hC.ratFunc k F P _ (sub_ne_zero.mpr (Ne.symm hNeInProof))] at h2
    omega

theorem valueEqZero_2 {P : PlaceImpl k F} {a : F} (h : P.oneLeFinrank 1 a) : P.val a = 0 :=
  aevalEqC hC (by simpa using h)

end Ord


section SubgroupCoreConditionCondition

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K] (hC : CardInjectiveSupportMonomialPrimes)
  (hV : Val.ModelCondition) (X : Frame k K) {s : ℕ} (b : Fin s → k) (hb : AnalyticOnNhdSubfieldCondition X b)
include hC

omit [IrreducibleSubmoduleCondition k K] in
theorem placeCondition_8 [IrreducibleSubmoduleCondition k K] {w : ℕ} {φ : K} (hφ : φ ∈ X.R w 0) (y : PlaceImpl k K) :
    y.oneLeFinrank (-((w : ℤ) * X.K y)) φ := by
  have := (hC.placeCondition k K ((w : ℤ) • X.K + 0) φ).mp hφ y
  simpa using this

include hV hb

theorem algebraMapSubMem (w : ℕ) (y : PlaceImpl k K) (hy : y.oneLeFinrank 0 X.x) :
    y.oneLeFinrank ((w : ℤ) * X.K y) (endInProof_2 X b ^ w) := by
  obtain ⟨-, -, -, -, hordImpl⟩ := hV.cardIffValuationIdentity k K X s b hb
  have h1 : y.oneLeFinrank 1 (X.x - algebraMap k K (y.val X.x)) := hC.ratFunc_2 k K y _ hy
  obtain ⟨-, -, hK, aevalPderiv_5, hConstantZeroIdentity⟩ := (hordImpl y).2 _ h1
  by_cases hc : y.val X.x ∈ Set.range b
  · obtain ⟨i0, hi0Impl⟩ := hc
    have hdel : endInProof_2 X b = (X.x - algebraMap k K (b i0)) *
        ∏ i ∈ Finset.univ.erase i0, (X.x - algebraMap k K (b i)) :=
      (Finset.mul_prod_erase Finset.univ (fun i => X.x - algebraMap k K (b i))
        (Finset.mem_univ i0)).symm
    have hf : y.oneLeFinrank (X.K y + 1) (X.x - algebraMap k K (b i0)) := by
      right; rw [hi0Impl, hK]; omega
    have hr : y.oneLeFinrank 0 (∏ i ∈ Finset.univ.erase i0, (X.x - algebraMap k K (b i))) := by
      apply cardMembership_11 hC
      intro i hi
      right
      rw [hConstantZeroIdentity (b i) (fun h => (Finset.mem_erase.mp hi).1 (hb.inj (h.trans hi0Impl.symm)))]
    have hd : y.oneLeFinrank (X.K y + 1) (endInProof_2 X b) := by
      rw [hdel]; simpa using algebraMapInProof_3 hC hf hr
    have hw : (0 : ℤ) ≤ (w : ℤ) := by positivity
    refine leTransInProof (succPowSucc_2 hC hd w) ?_
    nlinarith
  · have hd : y.oneLeFinrank 0 (endInProof_2 X b) := by
      apply cardMembership_11 hC
      intro i _
      right
      rw [hConstantZeroIdentity (b i) (fun h => hc ⟨i, h⟩)]
    rw [aevalPderiv_5 hc]
    simpa using succPowSucc_2 hC hd w

theorem idealMemAdjoin (w : ℕ) {φ : K} (hφ : φ ∈ X.R w 0) (y : PlaceImpl k K) (hy : y.oneLeFinrank 0 X.x) :
    y.oneLeFinrank 0 (φ * endInProof_2 X b ^ w) := by
  simpa using algebraMapInProof_3 hC (placeCondition_8 hC X hφ y) (algebraMapSubMem hC hV X b hb w y hy)

theorem placeCondition_4 (w : ℕ) {φ : K} (hφ : φ ∈ X.R w 0) (y : PlaceImpl k K) {c : k}
    (hy : y.oneLeFinrank 1 (X.x - algebraMap k K c)) (hc : c ∉ Set.range b) : y.oneLeFinrank 0 φ := by
  obtain ⟨-, -, -, -, hordImpl⟩ := hV.cardIffValuationIdentity k K X s b hb
  obtain ⟨-, -, -, aevalPderiv_5, -⟩ := (hordImpl y).2 c hy
  simpa [aevalPderiv_5 hc] using placeCondition_8 hC X hφ y

end SubgroupCoreConditionCondition

section CardFilterCardCondition

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K] (hC : CardInjectiveSupportMonomialPrimes)
  (hV : Val.ModelCondition) (X : Frame k K) {s : ℕ} (b : Fin s → k) (hb : AnalyticOnNhdSubfieldCondition X b)
include hC hV hb

theorem evalEqZero_6 (N₀ N w : ℕ) (hN₀ : asIdealEqP X + s ≤ N₀) (hN : w * N₀ ^ 2 + N₀ ≤ N) {φ : K}
    (hφ : φ ∈ X.R w 0)
    (h0 : ∀ Q : PlaceImpl k K, ArithmeticCondition_54 X b N Q → Q.val X.x ∉ Set.range b → Q.val φ = 0) :
    φ = 0 := by
  obtain ⟨htrImpl, hfd, -, -, hordImpl⟩ := hV.cardIffValuationIdentity k K X s b hb
  have := hfd
  have : CharZero k := (‹IrreducibleSubmoduleCondition k K›).charZeroInProof
  have : CharZero k⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮X.x⟯).injective
  set ψ := φ * endInProof_2 X b ^ w with hψ
  have hs2Impl := hb.two
  set i0 : Fin s := ⟨0, by omega⟩
  set i1Impl : Fin s := ⟨1, by omega⟩
  have hd : b i1Impl - b i0 ≠ 0 := sub_ne_zero.mpr (fun h => by
    have := hb.inj h
    simp [i0, i1Impl, Fin.ext_iff] at this)
  set cc : ℕ → k := fun l => b i0 + (l : k) * (b i1Impl - b i0) with hcc
  have hinj : Function.Injective cc := by
    intro l l' h
    simp only [hcc, add_right_inj] at h
    exact_mod_cast mul_right_cancel₀ hd h
  have hTraceIntermediateField : ∀ i, 1 ≤ i → i ≤ asIdealEqP X → algebraicIndependentEqZero X (ψ ^ i) = 0 := by
    intro i hi1 hi2Impl
    obtain ⟨-, hMvPolynomial_63⟩ := hV.mvPolynomialInProof_55 k K X s b hb w φ hφ i
    set L := (Finset.range (N + 1)).filter (fun l => cc l ∉ Set.range b) with hL
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun l : L => cc l.1) (fun l l' h => Subtype.ext (hinj h))
    · rintro ⟨l, hl⟩
      have hl' := Finset.mem_filter.mp hl
      have hreg : ∀ y : PlaceImpl k K, y.oneLeFinrank 0 X.x → y.oneLeFinrank 0 (ψ ^ i) := fun y hy => by
        simpa using succPowSucc_2 hC (idealMemAdjoin hC hV X b hb w hφ y hy) i
      rw [hV.valuationInProof_7 k K X s b hb (ψ ^ i) hreg (cc l) hl'.2]
      apply finsum_eq_zero_of_forall_eq_zero
      intro y
      rw [finsum_eq_if]
      split_ifs with hy
      swap
      · rfl
      obtain ⟨hy0, hyv, -, -, -⟩ := (hordImpl y).2 _ hy
      have hspecInProof : ArithmeticCondition_54 X b N y :=
        ⟨hy0, i0, i1Impl, l, Nat.lt_succ_iff.mp (Finset.mem_range.mp hl'.1), hyv⟩
      have hv0Impl := h0 y hspecInProof (by rw [hyv]; exact hl'.2)
      have hφ1 : y.oneLeFinrank 1 φ := by
        have := hC.ratFunc_2 k K y φ (placeCondition_4 hC hV X b hb w hφ y hy hl'.2)
        simpa [hv0Impl] using this
      have hdel := algebraMapSubMem hC hV X b hb w y hy0
      obtain ⟨-, -, -, aevalPderiv_5, -⟩ := (hordImpl y).2 _ hy
      rw [aevalPderiv_5 hl'.2, mul_zero] at hdel
      have hCoeffEqU : y.oneLeFinrank 1 ψ := by simpa using algebraMapInProof_3 hC hφ1 hdel
      apply valueEqZero_2 hC
      refine leTransInProof (succPowSucc_2 hC hCoeffEqU i) ?_
      omega
    · rw [Fintype.card_coe]
      have hUnivGtGood : ((Finset.range (N + 1)).filter (fun l => ¬ cc l ∉ Set.range b)).card ≤ s := by
        calc _ = (((Finset.range (N + 1)).filter (fun l => ¬ cc l ∉ Set.range b)).image cc).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (Finset.univ.image b).card := by
              apply Finset.card_le_card
              intro c hc
              obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
              obtain ⟨j, hj⟩ := not_not.mp (Finset.mem_filter.mp hl).2
              exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
          _ ≤ s := by simpa using Finset.card_image_le (s := Finset.univ) (f := b)
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := Finset.range (N + 1)) (fun l => cc l ∉ Set.range b)
      rw [Finset.card_range] at hsplit
      have hA : (s - 2) * w * i ≤ w * N₀ ^ 2 := by
        calc (s - 2) * w * i ≤ N₀ * w * N₀ :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
          _ = w * N₀ ^ 2 := by ring
      have := hMvPolynomial_63
      rw [hL, hψ]
      generalize (s - 2) * w * i = A at *
      generalize w * N₀ ^ 2 = B at *
      omega
  have ringKrullDimInProof : ∀ i, 1 ≤ i → i ≤ finrank k⟮X.x⟯ K → Algebra.trace k⟮X.x⟯ K (ψ ^ i) = 0 := by
    intro i h1 h2
    obtain ⟨hIs, -⟩ := hV.mvPolynomialInProof_55 k K X s b hb w φ hφ i
    have hAevalIdentity_69 : aeval (AdjoinSimple.gen k X.x) (algebraicIndependentEqZero X (ψ ^ i)) =
        Algebra.trace k⟮X.x⟯ K (ψ ^ i) := hIs
    rw [← hAevalIdentity_69, hTraceIntermediateField i h1 h2, map_zero]
  obtain ⟨e, he0, hrec, hsum⟩ := hV.polynomialIdentity_7 k⟮X.x⟯ K ψ
  have he : ∀ j, 1 ≤ j → j ≤ finrank k⟮X.x⟯ K → e j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro h1 h2
      have hr := hrec j
      have hs0 : ∑ i ∈ Finset.range j, e i * Algebra.trace k⟮X.x⟯ K (ψ ^ (j - i)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have := Finset.mem_range.mp hi
        rw [ringKrullDimInProof (j - i) (by omega) (by omega), mul_zero]
      rw [hs0, neg_zero] at hr
      rcases mul_eq_zero.mp hr with h | h
      · exact absurd h (Nat.cast_ne_zero.mpr (by omega))
      · exact h
  rw [Finset.sum_range_succ'] at hsum
  rw [Finset.sum_eq_zero (fun j hj => by
    rw [he (j + 1) (by omega) (by have := Finset.mem_range.mp hj; omega), zero_smul])] at hsum
  rw [zero_add, he0, one_smul, Nat.sub_zero] at hsum
  have finsuppSingle_54 : ψ = 0 := eq_zero_of_pow_eq_zero hsum
  rw [hψ] at finsuppSingle_54
  rcases mul_eq_zero.mp finsuppSingle_54 with h | h
  · exact h
  · exfalso
    have h' := eq_zero_of_pow_eq_zero h
    simp only [endInProof_2] at h'
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h'
    apply htrImpl
    rw [sub_eq_zero.mp hi]
    exact isAlgebraic_algebraMap _

end CardFilterCardCondition

end valCondition_4

theorem valCondition_4 : ValCondition_9 := by
  intro hC hV N₀ N w K _ _ _ X s b hb hN₀ hN hw
  obtain ⟨-, -, -, hfin, hordImpl⟩ := hV.cardIffValuationIdentity AlgebraicClosureCarrier K X s b hb
  refine ⟨?_, ?_⟩
  · have hsub : {Q | ArithmeticCondition_54 X b N Q} ⊆ ⋃ (i : Fin s) (j : Fin s) (l : Fin (N + 1)),
        {y : PlaceImpl AlgebraicClosureCarrier K |
          y.oneLeFinrank 1 (X.x - algebraMap AlgebraicClosureCarrier K (b i + ((l : ℕ) : AlgebraicClosureCarrier) * (b j - b i)))} := by
      rintro Q ⟨hAevalGtElim, i, j, l, hl, hvImpl⟩
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨i, j, ⟨l, by omega⟩, ?_⟩
      have := hC.ratFunc_2 AlgebraicClosureCarrier K Q X.x hAevalGtElim
      rw [hvImpl] at this
      exact this
    exact (Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
      Set.finite_iUnion fun l => hfin _).subset hsub
  · intro r f hli hf
    let G := {Q : PlaceImpl AlgebraicClosureCarrier K | ArithmeticCondition_54 X b N Q ∧ Q.val X.x ∉ Set.range b}
    let v : G → (Fin r → AlgebraicClosureCarrier) := fun Q i => Q.1.val (f i)
    have hspanImpl : Submodule.span AlgebraicClosureCarrier (Set.range v) = ⊤ := by
      by_contra hNeInProof
      obtain ⟨ℓ, hℓ, hmapImpl⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
        (lt_top_iff_ne_top.mpr hNeInProof) inferInstance
      let c : Fin r → AlgebraicClosureCarrier := fun i => ℓ fun j => if i = j then 1 else 0
      have hDecIdentity : ∀ u, ℓ u = ∑ i, u i * c i := fun u => by
        rw [LinearMap.pi_apply_eq_sum_univ ℓ u]; rfl
      have hc : c ≠ 0 := by
        intro hc0
        apply hℓ
        refine LinearMap.ext fun u => ?_
        rw [hDecIdentity u]
        simp [hc0]
      have hzeroImpl : ∀ Q : G, ∑ i, Q.1.val (f i) * c i = 0 := by
        intro Q
        have hmem : ℓ (v Q) ∈ (Submodule.span AlgebraicClosureCarrier (Set.range v)).map ℓ :=
          Submodule.mem_map_of_mem (Submodule.subset_span ⟨Q, rfl⟩)
        rw [hmapImpl, Submodule.mem_bot, hDecIdentity] at hmem
        exact hmem
      set φ : K := ∑ i, c i • f i with hDerivativeIdentity_4
      have hφ : φ ∈ X.R w 0 := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf i)
      have hvalImpl : ∀ Q : PlaceImpl AlgebraicClosureCarrier K, ArithmeticCondition_54 X b N Q → Q.val X.x ∉ Set.range b → Q.val φ = 0 := by
        intro Q hQ hQb
        have h1 : Q.oneLeFinrank 1 (X.x - algebraMap AlgebraicClosureCarrier K (Q.val X.x)) := hC.ratFunc_2 AlgebraicClosureCarrier K Q X.x hQ.1
        have hsum : Q.oneLeFinrank 1 (φ - algebraMap AlgebraicClosureCarrier K (∑ i, c i * Q.val (f i))) := by
          have heq : φ - algebraMap AlgebraicClosureCarrier K (∑ i, c i * Q.val (f i)) =
              ∑ i, algebraMap AlgebraicClosureCarrier K (c i) * (f i - algebraMap AlgebraicClosureCarrier K (Q.val (f i))) := by
            simp [hDerivativeIdentity_4, Algebra.smul_def, map_sum, mul_sub, Finset.sum_sub_distrib]
          rw [heq]
          apply valCondition_4.sumMembership hC
          intro i _
          have := valCondition_4.algebraMapInProof_3 hC (valCondition_4.algebraMapInProof_4 hC Q (c i))
            (hC.ratFunc_2 AlgebraicClosureCarrier K Q (f i) (valCondition_4.placeCondition_4 hC hV X b hb w (hf i) Q h1 hQb))
          simpa using this
        rw [valCondition_4.aevalEqC hC hsum]
        have := hzeroImpl ⟨Q, hQ, hQb⟩
        simpa [mul_comm] using this
      have hConstantCoeffEqZero := valCondition_4.evalEqZero_6 hC hV X b hb N₀ N w hN₀ hN hφ hvalImpl
      exact hc (funext (Fintype.linearIndependent_iff.mp hli c hConstantCoeffEqZero))
    obtain ⟨B, hIicFilter, hExistsLinearIndependentGen, hLinearIndependentEqBy⟩ := exists_linearIndependent AlgebraicClosureCarrier (Set.range v)
    let β := Basis.mk hLinearIndependentEqBy (by rw [Subtype.range_coe, hExistsLinearIndependentGen, hspanImpl])
    let e : B ≃ Fin r := β.indexEquiv (Pi.basisFun AlgebraicClosureCarrier (Fin r))
    have hQ : ∀ j : Fin r, ∃ Q : G, v Q = (e.symm j).1 := fun j => hIicFilter (e.symm j).2
    choose Q comapAlgebraMap_11 using hQ
    refine ⟨fun j => (Q j).1, fun j => (Q j).2, ?_⟩
    have hcols : LinearIndependent AlgebraicClosureCarrier (Matrix.of fun i j => (Q j).1.val (f i)).col := by
      have : (Matrix.of fun i j => (Q j).1.val (f i)).col =
          fun j => ((e.symm j) : Fin r → AlgebraicClosureCarrier) := by
        funext j i
        rw [← comapAlgebraMap_11 j]
        rfl
      rw [this]
      exact hLinearIndependentEqBy.comp _ e.symm.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)).ne_zero

end Arithmetic.Parshin.ConeFintypeDecEqLabelData
