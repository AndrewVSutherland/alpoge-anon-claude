module
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition2
public import P.EffectiveVojtaInequality.IteratedDerivatives.EvalIdentity
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveVojtaInequality.IteratedDerivatives.MvPolynomialIdentity

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives
open AbcStatement Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.PlaceDeterminants
open Arithmetic.Variants.LogDerivativeLemmas
open Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants (surjectiveIffValuation NumberFieldPlaceCondition)
open Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData (matrixNeNatAbs)
open Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData.ValuationConditionCondition (matrixInProof_224 evalIdentity_3 aevalIdentity_64 evalIdentityEqMatrix mulLePow_75 addEqOne_7)

variable {G : ℕ → ℕ}

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (hab : a ≤ b)
    (h : AlgOfSize a y x) : AlgOfSize b y x := by
  obtain ⟨H, hH, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨H, hH, ⟨h1.trans hab, h2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩, h3⟩

private theorem valueNonneg_18 (x : ℚ) : 0 ≤ ht x := by
  unfold ht; positivity

private theorem sizeBound_2 {X : EtaleCoordinates} {g n : ℕ} (hgn : g ≤ n) (hX : X.CardNatAbsCondition g) : X.CardNatAbsCondition n :=
  ⟨hX.indep, hX.base, hX.top, hX.card_le.trans hgn,
    ⟨fun j => algOfSize hgn (hX.size.1 j), fun l => algOfSize hgn (hX.size.2.1 l),
      fun i => algOfSize hgn (hX.size.2.2 i)⟩⟩

private theorem arithmeticInProof_55 {X : EtaleCoordinates} {g n r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (hgn : g ≤ n)
    (hvImpl : X.LinearIndependentCondition g v) : X.LinearIndependentCondition n v :=
  ⟨hvImpl.1, hvImpl.2.1, fun a i => algOfSize hgn (hvImpl.2.2 a i)⟩

private theorem sizeDim {X : EtaleCoordinates} {g n e e' : ℕ} {J : ℝ} (hgn : g ≤ n) (he : e' ≤ e)
    (hX : X.IntermediateFieldValMaskMaskData g e J) : X.IntermediateFieldValMaskMaskData n e' J := by
  obtain ⟨hS, hT, toBlocksInProof_2, leMaxRight⟩ := hX
  have hJImpl : 0 ≤ J := le_trans (Nat.cast_nonneg _) toBlocksInProof_2.1
  have hCastLeIdentity_3 : (g : ℝ) ≤ n := Nat.cast_le.2 hgn
  have heImpl : (e' : ℝ) ≤ e := Nat.cast_le.2 he
  refine ⟨sizeBound_2 hgn hS, ⟨fun l => (hT.1 l).trans (mul_le_mul_of_nonneg_right hCastLeIdentity_3 hJImpl),
    fun i => (hT.2 i).trans (mul_le_mul_of_nonneg_right hCastLeIdentity_3 hJImpl)⟩,
    ⟨heImpl.trans toBlocksInProof_2.1, fun k => le_trans (mul_le_mul_of_nonneg_right heImpl (valueNonneg_18 _)) (toBlocksInProof_2.2 k)⟩,
    fun f hf => leMaxRight f (algOfSize he hf)⟩

private def indepInProof_4 (X : EtaleCoordinates) {g : ℕ} (hX : X.CardNatAbsCondition g) : FieldCharZeroCharZeroQuotData :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hX.indep }

private theorem algOfSize_39 (hS : SizeCalculus.ModelCondition G) (hD : EtaleCoordinatesDerivationCondition G) {X : EtaleCoordinates} {g n r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (hX : X.CardNatAbsCondition g) (hvImpl : X.LinearIndependentCondition g v) (hgn : g ≤ n) {h : X.K}
    (hh : AlgOfSize n X.y h) (a : Fin r) : AlgOfSize (G^[2] n) X.y (v a h / h) := by
  have hValuePos_32 := sizeBound_2 hgn hX
  have h1 : AlgOfSize (G n) X.y (v a h) := (hD X n (Fin r) v hValuePos_32 (arithmeticInProof_55 hgn hvImpl)).2.1 a h hh
  have h2 : AlgOfSize (G n) X.y h⁻¹ := (hS.1 (indepInProof_4 X hValuePos_32) n h h hh hh).2.2.2.1
  rw [div_eq_mul_inv]
  exact (hS.1 (indepInProof_4 X hValuePos_32) (G n) _ _ h1 h2).2.1

private theorem algOfSizeMatrixDet_2 (hG : ValuationCondition G) (hS : SizeCalculus.ModelCondition G) (hD : EtaleCoordinatesDerivationCondition G) {X : EtaleCoordinates} {g n r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (hX : X.CardNatAbsCondition g) (hvImpl : X.LinearIndependentCondition g v) (hgn : g ≤ n) {f : Fin r → X.K}
    (hf : ∀ k, AlgOfSize n X.y (f k)) : AlgOfSize (G^[3] n) X.y (matrixDet_2 v f) := by
  have hValuePos_32 := sizeBound_2 hgn hX
  have hr : r ≤ X.s := by simpa using (hD X g (Fin r) v hX hvImpl).1
  have hs : X.s ≤ g := by have := hX.card_le; omega
  have hr2Impl : Fintype.card (Fin r) ≤ G^[2] n := by
    rw [Fintype.card_fin]; exact (hr.trans hs).trans (hgn.trans (hG.bLePow 2 n))
  exact (hS.2.1 (indepInProof_4 X hValuePos_32) (G^[2] n) (Fin r)).2 _ hr2Impl fun a k => algOfSize_39 hS hD hX hvImpl hgn (hf k) a

private theorem evalIdentityEqZero_4 {X : EtaleCoordinates} {r : ℕ} {v : Fin r → Derivation ℚ X.K X.K}
    (hvImpl : ∀ a, ∀ x ∈ X.κ, v a x = 0) (f : Fin r → X.K) (b : Fin r) : ∀ x ∈ X.κ, evalIdentity_3 v f b x = 0 := by
  intro x hx
  rw [aevalIdentity_64]
  simp [hvImpl _ x hx]

private theorem algOfSizeEvalIdentity (hG : ValuationCondition G) (hS : SizeCalculus.ModelCondition G) (hD : EtaleCoordinatesDerivationCondition G) {X : EtaleCoordinates} {g n r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (hX : X.CardNatAbsCondition g) (hvImpl : X.LinearIndependentCondition g v) (hgn : g ≤ n) {f : Fin r → X.K}
    (hf : ∀ k, AlgOfSize n X.y (f k)) (rEqZero : matrixDet_2 v f ≠ 0) (b : Fin r) {h : X.K} (listHeightLog : h ≠ 0)
    (hh : AlgOfSize n X.y h) : AlgOfSize (G^[5] n) X.y (evalIdentity_3 v f b h) := by
  have hValuePos_32 := sizeBound_2 hgn hX
  have hidImpl : evalIdentity_3 v f b h * matrixDet_2 v f = h * matrixDet_2 v (Function.update f b h) := evalIdentityEqMatrix v f rEqZero b listHeightLog
  have heq : evalIdentity_3 v f b h = h * matrixDet_2 v (Function.update f b h) * (matrixDet_2 v f)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ rEqZero]; exact hidImpl
  have h1 := algOfSizeMatrixDet_2 hG hS hD hX hvImpl hgn (f := Function.update f b h) (fun k => by
    by_cases hk : k = b
    · subst hk; simpa using hh
    · simpa [Function.update_apply, hk] using hf k)
  have h2 := algOfSizeMatrixDet_2 hG hS hD hX hvImpl hgn hf
  have h3 : AlgOfSize (G^[3] n) X.y h := algOfSize (hG.bLePow 3 n) hh
  have h4 : AlgOfSize (G^[4] n) X.y (h * matrixDet_2 v (Function.update f b h)) :=
    (hS.1 (indepInProof_4 X hValuePos_32) _ _ _ h3 h1).2.1
  have h5 : AlgOfSize (G^[4] n) X.y (matrixDet_2 v f)⁻¹ := (hS.1 (indepInProof_4 X hValuePos_32) _ _ _ h2 h2).2.2.2.1
  rw [heq]
  exact (hS.1 (indepInProof_4 X hValuePos_32) _ _ _ h4 h5).2.1

private theorem derivationAlgOfSize (hG : ValuationCondition G) (hS : SizeCalculus.ModelCondition G) (hD : EtaleCoordinatesDerivationCondition G) (hW : EtaleCoordinatesDerivationCondition_5 G)
    {X : EtaleCoordinates} {g r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (hX : X.CardNatAbsCondition g) (hvImpl : X.LinearIndependentCondition g v)
    (hT : ∀ i, X.T i ≠ 0) {f : Fin r → X.K} (hf : ∀ k, AlgOfSize g X.y (f k)) (rEqZero : matrixDet_2 v f ≠ 0) {j : ℕ}
    (hj : j ≤ g) (a : Fin j → Fin r) {x : X.K} (hx : AlgOfSize g X.y x) :
    AlgOfSize (G^[6] g) X.y (matrixNeNatAbs (evalIdentity_3 v f ∘ a) x) := by
  have h5 : g ≤ G^[5] g := hG.bLePow 5 g
  exact hW X (G^[5] g) j (evalIdentity_3 v f ∘ a) x (sizeBound_2 h5 hX) (hj.trans h5)
    (fun l => ⟨evalIdentityEqZero_4 hvImpl.1 f (a l),
      fun i => algOfSizeEvalIdentity hG hS hD hX hvImpl le_rfl hf rEqZero (a l) (hT i) (hX.size.2.2 i)⟩)
    (algOfSize h5 hx)

private theorem mulIdentity_181 (maximalIdealEqLog : NumberFieldPlaceCondition) (w : Option Nat.Primes) (x y : ℚ) :
    elimPadicNorm w (x * y) = elimPadicNorm w x * elimPadicNorm w y := by
  rw [← maximalIdealEqLog.1, map_mul, maximalIdealEqLog.1, maximalIdealEqLog.1]

private theorem valueNonneg_92 (maximalIdealEqLog : NumberFieldPlaceCondition) (w : Option Nat.Primes) (x : ℚ) : 0 ≤ elimPadicNorm w x := by
  rw [← maximalIdealEqLog.1]; exact (surjectiveIffValuation w).nonneg x

private theorem mulLeMax_9 (X : EtaleCoordinates) (maximalIdealEqLog : NumberFieldPlaceCondition) (E : Finset Nat.Primes) (w : Option Nat.Primes)
    (Φ' : Finset X.K) (D : Derivation ℚ X.K X.K) (V V' : ℝ) (hV' : 0 ≤ V')
    (hkeyImpl : ∀ h ∈ Φ', X.CharZeroCondition_4 E w h → elimPadicNorm w (X.z.val (D h)) * V ≤ elimPadicNorm w (X.z.val h) * V')
    (y : X.K) (hmem : y ≠ 0 → y ∈ Φ' ∧ (1 + y ≠ 0 → 1 + y ∈ Φ') ∧ (1 + y⁻¹ ≠ 0 → 1 + y⁻¹ ∈ Φ'))
    (hyA : y ∈ X.z.A) (hDA : y ≠ 0 → D (1 + y⁻¹) ∈ X.z.A) :
    elimPadicNorm w (X.z.val (D y)) * V ≤ max 1 (elimPadicNorm w (X.z.val y)) ^ 2 * V' := by
  have hab : ∀ x, elimPadicNorm w x = surjectiveIffValuation w x := fun x => (maximalIdealEqLog.1 w x).symm
  simp only [hab] at hkeyImpl ⊢
  obtain ⟨t, htv⟩ : ∃ t, X.z.val y = t := ⟨_, rfl⟩
  rw [htv]
  have hM : 1 ≤ max 1 (surjectiveIffValuation w t) := le_max_left _ _
  have flipCondition_12 : surjectiveIffValuation w t ≤ max 1 (surjectiveIffValuation w t) := le_max_right _ _
  have hM2 : max 1 (surjectiveIffValuation w t) ≤ max 1 (surjectiveIffValuation w t) ^ 2 := by nlinarith
  by_cases hy : y = 0
  · rw [hy, map_zero, WronskianSimpleTheory.valueEqZero_2, map_zero, zero_mul]
    exact mul_nonneg (by positivity) hV'
  obtain ⟨hyΦ, hHV_50, h2Φ⟩ := hmem hy
  have hValuationBound : X.z.val (1 + y) = 1 + t := by
    rw [WronskianSimpleTheory.addNePadicValRat X.z X.z.A.one_mem hyA, WronskianSimpleTheory.valuationEqOne, htv]
  have hTEqMapNeg : y = -1 → t = -1 := fun h => by
    rw [← htv, h, WronskianSimpleTheory.mapNegNegMemEq X.z X.z.A.one_mem, WronskianSimpleTheory.valuationEqOne]
  by_cases hw : ∃ q, w = some q ∧ q ∉ E
  · obtain ⟨q, rfl, hq⟩ := hw
    have hna := maximalIdealEqLog.2.1 q
    have hByIdentity_327 : ∀ h, surjectiveIffValuation (some q) (X.z.val h) = 1 → X.CharZeroCondition_4 E (some q) h := by
      intro h h1 q' hq' _
      cases hq'
      rw [← maximalIdealEqLog.1]; exact h1
    rcases lt_trichotomy (surjectiveIffValuation (some q) t) 1 with hlt | heq | hgt
    · have hne1 : 1 + y ≠ 0 := by
        intro h
        have h' := hTEqMapNeg (by linear_combination h)
        rw [h', AbsoluteValue.map_neg, map_one] at hlt
        exact lt_irrefl _ hlt
      have hg : surjectiveIffValuation (some q) (X.z.val (1 + y)) = 1 := by
        rw [hValuationBound]; exact addEqOne_7 hna hlt
      have hk := hkeyImpl (1 + y) (hHV_50 hne1) (hByIdentity_327 _ hg)
      have hD : D (1 + y) = D y := by rw [map_add, Derivation.map_one_eq_zero, zero_add]
      rw [hD, hg, one_mul] at hk
      calc _ ≤ V' := hk
        _ ≤ _ := le_mul_of_one_le_left hV' (one_le_pow₀ hM)
    · have hk := hkeyImpl y hyΦ (hByIdentity_327 _ (by rw [htv]; exact heq))
      rw [htv, heq, one_mul] at hk
      calc _ ≤ V' := hk
        _ ≤ _ := le_mul_of_one_le_left hV' (one_le_pow₀ hM)
    · have ht0Impl : X.z.val y ≠ 0 := by
        intro h; rw [htv] at h; rw [h, map_zero] at hgt; linarith
      obtain ⟨hIABound, hiv⟩ := WronskianSimpleTheory.eqOrNeInvZeroEq X.z X.isLocal hyA ht0Impl
      have hne1 : 1 + y⁻¹ ≠ 0 := by
        intro h
        have hy' : y = -1 := by
          have : y⁻¹ = -1 := by linear_combination h
          rw [← inv_inv y, this, inv_neg, inv_one]
        rw [hTEqMapNeg hy', AbsoluteValue.map_neg, map_one] at hgt
        exact lt_irrefl _ hgt
      have hinv : surjectiveIffValuation (some q) t⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
      have hval2 : X.z.val (1 + y⁻¹) = 1 + t⁻¹ := by
        rw [WronskianSimpleTheory.addNePadicValRat X.z X.z.A.one_mem hIABound, WronskianSimpleTheory.valuationEqOne, hiv, htv]
      have hg : surjectiveIffValuation (some q) (X.z.val (1 + y⁻¹)) = 1 := by
        rw [hval2]; exact addEqOne_7 hna hinv
      have hk := hkeyImpl (1 + y⁻¹) (h2Φ hne1) (hByIdentity_327 _ hg)
      rw [hg, one_mul] at hk
      have hK : D y = -y ^ 2 * D (1 + y⁻¹) := by
        rw [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_inv, smul_eq_mul]
        field_simp
      have hy2 : y ^ 2 ∈ X.z.A := X.z.A.pow_mem hyA 2
      have hValueEqZero_23 : X.z.val (D y) = -t ^ 2 * X.z.val (D (1 + y⁻¹)) := by
        rw [hK, WronskianSimpleTheory.algebraMapInProof_2 X.z (X.z.A.neg_mem hy2) (hDA hy), WronskianSimpleTheory.mapNegNegMemEq X.z hy2,
          WronskianSimpleTheory.valuationEqUnder X.z hyA, htv]
      rw [hValueEqZero_23, map_mul, AbsoluteValue.map_neg, map_pow, max_eq_right hgt.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left hk (by positivity)
  · have hk := hkeyImpl y hyΦ (fun q hq hCoeffEqPolynomial => absurd ⟨q, hq, hCoeffEqPolynomial⟩ hw)
    rw [htv] at hk
    calc _ ≤ surjectiveIffValuation w t * V' := hk
      _ ≤ _ := mul_le_mul_of_nonneg_right (flipCondition_12.trans hM2) hV'

theorem liftCondition_188 : LiftCondition_49 := by
  intro maximalIdealEqLog _ G G' hL hS _ hD comonInProof hW X E Φ S r m g v J hR hΦ hvImpl hSfLeMul hm
  classical
  have hG := hL.1
  have hX := hR.1
  have hT0Impl : ∀ i, X.T i ≠ 0 := fun i => hΦ.2.1 _ (hΦ.2.2 i).1
  have hΦs : ∀ h ∈ Φ, AlgOfSize g X.y h := hΦ.1.2
  have hitImpl : ∀ i j, G^[i] (G^[j] g) = G^[i + j] g := fun i j => (Function.iterate_add_apply G i j g).symm
  have hAn : ∀ (k : ℕ) (x : X.K), AlgOfSize (G^[k] g) X.y x → k ≤ 99 → x ∈ X.z.A :=
    fun k x hx hk => hR.2.2.2 x (algOfSize (hL.le le_rfl hk) hx)
  have hr : r ≤ g := by
    have h1 : r ≤ X.s := by simpa using (hD X g (Fin r) v hX hvImpl).1
    have := hX.card_le; omega
  let P : Finset (Fin r → X.K) := (Fintype.piFinset fun _ => Φ).filter fun f => matrixDet_2 v f ≠ 0
  let Y : Finset X.K := P.biUnion fun f => (Finset.range m).biUnion fun j =>
    (Finset.univ : Finset (Fin j → Fin r)).biUnion fun a => S.image fun x => matrixNeNatAbs (evalIdentity_3 v f ∘ a) x
  let Φ' : Finset X.K := Φ ∪ (Y.biUnion fun y => {y, 1 + y, y⁻¹, 1 + y⁻¹}).filter (· ≠ 0)
  have hsub : Φ ⊆ Φ' := Finset.subset_union_left
  have hP : ∀ f ∈ P, (∀ k, f k ∈ Φ) ∧ matrixDet_2 v f ≠ 0 := fun f hf => by
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hf; exact hf
  have hHDistinct : ∀ h ∈ Φ', h ≠ 0 := by
    intro h hh
    rcases Finset.mem_union.1 hh with h1 | h1
    · exact hΦ.2.1 h h1
    · exact (Finset.mem_filter.1 h1).2
  have hAevalIdentity_47 : ∀ y ∈ Y, y ≠ 0 → y ∈ Φ' ∧ (1 + y ≠ 0 → 1 + y ∈ Φ') ∧ (1 + y⁻¹ ≠ 0 → 1 + y⁻¹ ∈ Φ') := by
    intro y hy hy0
    refine ⟨?_, fun h => ?_, fun h => ?_⟩ <;>
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨y, hy, by simp⟩, by assumption⟩)
  have hEvalIdentityIdentity_4 : ∀ f ∈ P, ∀ j < m, ∀ (a : Fin j → Fin r), ∀ x ∈ S, matrixNeNatAbs (evalIdentity_3 v f ∘ a) x ∈ Y :=
    fun f hf j hj a x hx => Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj,
      Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, Finset.mem_image.2 ⟨x, hx, rfl⟩⟩⟩⟩
  have hAlgOfSizeEqBy_17 : ∀ y ∈ Y, AlgOfSize (G^[6] g) X.y y := by
    intro y hy
    simp only [Y, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and] at hy
    obtain ⟨f, hf, j, hj, a, x, hx, rfl⟩ := hy
    exact derivationAlgOfSize hG hS hD hW hX hvImpl hT0Impl (fun k => hΦs _ ((hP f hf).1 k)) (hP f hf).2 (by omega) a
      (hSfLeMul.2 x hx)
  have hAlgOfSizeEqBy_42 : ∀ h ∈ Φ', AlgOfSize (G^[8] g) X.y h := by
    intro h hh
    rcases Finset.mem_union.1 hh with h1 | h1
    · exact algOfSize (hG.bLePow 8 g) (hΦs h h1)
    · obtain ⟨h2, -⟩ := Finset.mem_filter.1 h1
      obtain ⟨y, hy, h3⟩ := Finset.mem_biUnion.1 h2
      have synthInstanceCheckSynthOrder := hAlgOfSizeEqBy_17 y hy
      have GrpOverDetCondition := hS.1 (indepInProof_4 X hX) (G^[6] g) y y synthInstanceCheckSynthOrder synthInstanceCheckSynthOrder
      have s1 : AlgOfSize (G^[7] g) X.y 1 := by
        have h1 : ((1 : ℤ) : X.K) = 1 := Int.cast_one
        rw [← h1]
        exact GrpOverDetCondition.2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
      have hAlgOfSizeIdentity_20 : AlgOfSize (G^[7] g) X.y y⁻¹ := GrpOverDetCondition.2.2.2.1
      have valuationSubringMembership : AlgOfSize (G^[7] g) X.y y := algOfSize (hG.powLeSize (by norm_num) le_rfl) synthInstanceCheckSynthOrder
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with rfl | rfl | rfl | rfl
      · exact algOfSize (hG.powLeSize (by norm_num) le_rfl) synthInstanceCheckSynthOrder
      · exact (hS.1 (indepInProof_4 X hX) _ _ _ s1 valuationSubringMembership).1
      · exact algOfSize (hG.powLeSize (by norm_num) le_rfl) hAlgOfSizeIdentity_20
      · exact (hS.1 (indepInProof_4 X hX) _ _ _ s1 hAlgOfSizeIdentity_20).1
  have hinner : ∀ f : Fin r → X.K, ((Finset.range m).biUnion fun j =>
      (Finset.univ : Finset (Fin j → Fin r)).biUnion fun a => S.image fun x => matrixNeNatAbs (evalIdentity_3 v f ∘ a) x).card ≤
      m * ((r + 1) ^ m * S.card) := by
    intro f
    refine Finset.card_biUnion_le.trans ?_
    calc _ ≤ ∑ j ∈ Finset.range m, (r + 1) ^ m * S.card := Finset.sum_le_sum fun j hj => by
          refine Finset.card_biUnion_le.trans ?_
          calc _ ≤ ∑ a : Fin j → Fin r, S.card := Finset.sum_le_sum fun a _ => Finset.card_image_le
            _ = r ^ j * S.card := by simp
            _ ≤ (r + 1) ^ m * S.card := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.le_succ r) j).trans
                (Nat.pow_le_pow_right (Nat.succ_pos r) (Finset.mem_range.1 hj).le))
      _ = m * ((r + 1) ^ m * S.card) := by simp
  have hCardEqCardFilterLe : P.card ≤ Φ.card ^ r := (Finset.card_filter_le _ _).trans (by simp [Fintype.card_piFinset])
  have hCardEqBy_33 : Y.card ≤ Φ.card ^ r * (m * ((r + 1) ^ m * S.card)) := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun f _ => hinner f).trans ?_)
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hCardEqCardFilterLe
  have hcard : Φ'.card ≤ G^[8] g := by
    have h1 : Φ'.card ≤ Φ.card + 4 * Y.card := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
      refine (Finset.card_filter_le _ _).trans (Finset.card_biUnion_le.trans ?_)
      calc _ ≤ ∑ y ∈ Y, 4 := Finset.sum_le_sum fun y _ => Finset.card_le_four
        _ = 4 * Y.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hN : (g + 2) ^ (g + 2) ≤ G^[1] g := hG.2 g
    have coeffInProof_58 : Φ.card ≤ g := hΦ.1.1
    have hSc : S.card ≤ g := hSfLeMul.1
    have a1 : Φ.card ^ r ≤ G^[1] g := le_trans (le_trans (Nat.pow_le_pow_left (by omega) r)
      (Nat.pow_le_pow_right (by omega) (by omega))) hN
    have a2 : (r + 1) ^ m ≤ G^[1] g := le_trans (le_trans (Nat.pow_le_pow_left (by omega) m)
      (Nat.pow_le_pow_right (by omega) (by omega))) hN
    have a3 : S.card ≤ G^[1] g := hSc.trans (hG.bLePow 1 g)
    have a4Impl : (r + 1) ^ m * S.card ≤ G^[2] g := hG.mulLeMax a2 a3
    have ackBound_2 : m * ((r + 1) ^ m * S.card) ≤ G^[3] g := hG.mulLeMax (hm.trans (hG.bLePow 2 g)) a4Impl
    have ackBound_3 : Φ.card ^ r * (m * ((r + 1) ^ m * S.card)) ≤ G^[4] g := hG.mulLeMax (hG.up a1 (by norm_num)) ackBound_2
    have a7 : 4 * Y.card ≤ G^[5] g :=
      hG.mulLeMax ((Nat.le_add_left 4 g).trans (hG.addLeMax 4 g)) (hCardEqBy_33.trans ackBound_3)
    have ackBound_5 : Φ.card + 4 * Y.card ≤ G^[6] g := hG.add_memInProof (coeffInProof_58.trans (hG.bLePow 5 g)) a7
    exact h1.trans (hG.up ackBound_5 (by norm_num))
  have hlev : ∀ n, G^[8] g ≤ n → X.CharZeroCondition_2 n Φ' := fun n hn =>
    ⟨⟨hcard.trans hn, fun h hh => algOfSize hn (hAlgOfSizeEqBy_42 h hh)⟩, hHDistinct,
      fun i => ⟨hsub (hΦ.2.2 i).1, hsub (hΦ.2.2 i).2.1, hsub (hΦ.2.2 i).2.2⟩⟩
  have hRLeG : X.IntermediateFieldValMaskMaskData g (G g) J := sizeDim le_rfl (hL.le (i := 1) le_rfl (by norm_num)) hR
  have hHidealIdentity : X.IntermediateFieldValMaskMaskData (G^[8] g) (G (G^[8] g)) J := by
    refine sizeDim (hG.bLePow 8 g) ?_ hR
    have : G (G^[8] g) = G^[9] g := by rw [← Function.iterate_succ_apply' G 8 g]
    rw [this]; exact hL.le le_rfl (by norm_num)
  have inlInrAevalIdentity := (comonInProof X E Φ g (Fin r) v J hRLeG hΦ hvImpl).1
  have hLeRflIdentity_38 := (comonInProof X E Φ' (G^[8] g) (Fin r) v J hHidealIdentity (hlev _ le_rfl) (arithmeticInProof_55 (hG.bLePow 8 g) hvImpl)).1
  refine ⟨Φ', hlev _ (hL.le le_rfl (by norm_num)), hsub, ?_⟩
  intro w
  obtain ⟨hENNRealIdentity_2, ⟨pairIdentity, rEqZero, hdet0, hV0⟩, -⟩ := inlInrAevalIdentity w
  obtain ⟨-, -, hle'⟩ := hLeRflIdentity_38 w
  have hPairIdentityEqMemFilter : pairIdentity ∈ P := Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun k => (rEqZero k).1, hdet0⟩
  have hAlgOfSizeIdentity_34 : ∀ k, AlgOfSize (G^[8] g) X.y (pairIdentity k) :=
    fun k => algOfSize (hG.bLePow 8 g) (hΦs _ (rEqZero k).1)
  have hDiagonalEqDet : (matrixInProof_224 v pairIdentity).det ≠ 0 := hdet0
  refine ⟨pairIdentity, (matrixInProof_224 v pairIdentity)⁻¹, rEqZero, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hDiagonalEqDet), ?_⟩
  intro x hx hx1 a
  change elimPadicNorm w (X.z.val (matrixNeNatAbs (evalIdentity_3 v pairIdentity ∘ a) x)) * X.matrixDet_6 E Φ v w ^ 2 ^ m ≤
    X.matrixDet_6 E Φ' v w ^ 2 ^ m
  obtain ⟨V, hDerivBound⟩ : ∃ V, X.matrixDet_6 E Φ v w = V := ⟨_, rfl⟩
  obtain ⟨V', hMatrixDet_2⟩ : ∃ V', X.matrixDet_6 E Φ' v w = V' := ⟨_, rfl⟩
  rw [hDerivBound] at hENNRealIdentity_2 hV0
  rw [hDerivBound, hMatrixDet_2]
  simp only [hMatrixDet_2] at hle'
  have hVV : V ≤ V' := by
    rw [hV0]; exact hle' pairIdentity fun k => ⟨hsub (rEqZero k).1, (rEqZero k).2⟩
  have hDmem : ∀ b, ∀ h ∈ Φ', evalIdentity_3 v pairIdentity b h ∈ X.z.A := by
    intro b h hh
    have hs := algOfSizeEvalIdentity hG hS hD hX hvImpl (hG.bLePow 8 g) hAlgOfSizeIdentity_34 hdet0 b (hHDistinct h hh) (hAlgOfSizeEqBy_42 h hh)
    rw [hitImpl] at hs
    exact hAn (5 + 8) _ hs (by norm_num)
  have hkeyImpl : ∀ b : Fin r, ∀ h ∈ Φ', X.CharZeroCondition_4 E w h →
      elimPadicNorm w (X.z.val (evalIdentity_3 v pairIdentity b h)) * V ≤ elimPadicNorm w (X.z.val h) * V' := by
    intro b h hh isPrimeMemOrMem
    have listHeightLog := hHDistinct h hh
    have hupd : ∀ k, AlgOfSize (G^[8] g) X.y (Function.update pairIdentity b h k) := fun k => by
      by_cases hk : k = b
      · subst hk; simpa using hAlgOfSizeEqBy_42 h hh
      · simpa [Function.update_apply, hk] using hAlgOfSizeIdentity_34 k
    have prodEqMul : matrixDet_2 v pairIdentity ∈ X.z.A :=
      hAn 3 _ (algOfSizeMatrixDet_2 hG hS hD hX hvImpl le_rfl fun k => hΦs _ (rEqZero k).1) (by norm_num)
    have maxLeMaxRightMap : h ∈ X.z.A := hAn 8 _ (hAlgOfSizeEqBy_42 h hh) (by norm_num)
    have modelInProof : matrixDet_2 v (Function.update pairIdentity b h) ∈ X.z.A := by
      have hs := algOfSizeMatrixDet_2 hG hS hD hX hvImpl (hG.bLePow 8 g) hupd
      rw [hitImpl] at hs
      exact hAn (3 + 8) _ hs (by norm_num)
    have hidImpl : evalIdentity_3 v pairIdentity b h * matrixDet_2 v pairIdentity = h * matrixDet_2 v (Function.update pairIdentity b h) :=
      evalIdentityEqMatrix v pairIdentity hdet0 b listHeightLog
    have hv' := congrArg (fun z => elimPadicNorm w (X.z.val z)) hidImpl
    simp only [WronskianSimpleTheory.algebraMapInProof_2 X.z (hDmem b h hh) prodEqMul, WronskianSimpleTheory.algebraMapInProof_2 X.z maxLeMaxRightMap modelInProof, mulIdentity_181 maximalIdealEqLog] at hv'
    have hupImpl : elimPadicNorm w (X.z.val (matrixDet_2 v (Function.update pairIdentity b h))) ≤ V' := by
      refine hle' _ fun k => ?_
      by_cases hk : k = b
      · subst hk; simpa using ⟨hh, isPrimeMemOrMem⟩
      · simpa [Function.update_apply, hk] using (⟨hsub (rEqZero k).1, (rEqZero k).2⟩ : pairIdentity k ∈ Φ' ∧ X.CharZeroCondition_4 E w (pairIdentity k))
    rw [hV0, hv']
    exact mul_le_mul_of_nonneg_left hupImpl (valueNonneg_92 maximalIdealEqLog _ _)
  have hstepImpl : ∀ j < m, ∀ (a : Fin j → Fin r) (b : Fin r),
      elimPadicNorm w (X.z.val (evalIdentity_3 v pairIdentity b (matrixNeNatAbs (evalIdentity_3 v pairIdentity ∘ a) x))) ≤
        V' / V * max 1 (elimPadicNorm w (X.z.val (matrixNeNatAbs (evalIdentity_3 v pairIdentity ∘ a) x))) ^ 2 := by
    intro j hj a b
    have hYEqSingle := hEvalIdentityIdentity_4 pairIdentity hPairIdentityEqMemFilter j hj a x hx
    have hyA : matrixNeNatAbs (evalIdentity_3 v pairIdentity ∘ a) x ∈ X.z.A := hAn 6 _ (hAlgOfSizeEqBy_17 _ hYEqSingle) (by norm_num)
    have hDA : matrixNeNatAbs (evalIdentity_3 v pairIdentity ∘ a) x ≠ 0 → evalIdentity_3 v pairIdentity b (1 + (matrixNeNatAbs (evalIdentity_3 v pairIdentity ∘ a) x)⁻¹) ∈ X.z.A := by
      intro hy0
      by_cases h1 : 1 + (matrixNeNatAbs (evalIdentity_3 v pairIdentity ∘ a) x)⁻¹ = 0
      · rw [h1, map_zero]; exact X.z.A.zero_mem
      · exact hDmem b _ ((hAevalIdentity_47 _ hYEqSingle hy0).2.2 h1)
    have h := mulLeMax_9 X maximalIdealEqLog E w Φ' (evalIdentity_3 v pairIdentity b) V V' (hENNRealIdentity_2.le.trans hVV) (hkeyImpl b) _ (hAevalIdentity_47 _ hYEqSingle) hyA hDA
    rw [div_mul_eq_mul_div, le_div_iff₀ hENNRealIdentity_2]
    linarith
  have he : 1 ≤ V' / V := by rw [le_div_iff₀ hENNRealIdentity_2, one_mul]; exact hVV
  have hch := mulLePow_75 (evalIdentity_3 v pairIdentity) (fun z => elimPadicNorm w (X.z.val z)) (fun z => valueNonneg_92 maximalIdealEqLog _ _) he
    hx1 hstepImpl m le_rfl a
  have hA0Impl := valueNonneg_92 maximalIdealEqLog w (X.z.val (matrixNeNatAbs (evalIdentity_3 v pairIdentity ∘ a) x))
  have h1 : elimPadicNorm w (X.z.val (matrixNeNatAbs (evalIdentity_3 v pairIdentity ∘ a) x)) ≤ (V' / V) ^ 2 ^ m :=
    le_trans (le_mul_of_one_le_right hA0Impl he) hch
  calc elimPadicNorm w (X.z.val (matrixNeNatAbs (evalIdentity_3 v pairIdentity ∘ a) x)) * V ^ 2 ^ m
      ≤ (V' / V) ^ 2 ^ m * V ^ 2 ^ m := mul_le_mul_of_nonneg_right h1 (pow_pos hENNRealIdentity_2 _).le
    _ = V' ^ 2 ^ m := by rw [div_pow, div_mul_cancel₀ _ (pow_pos hENNRealIdentity_2 _).ne']

end Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives
