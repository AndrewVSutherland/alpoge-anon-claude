module
public import P.EffectiveFunctionFields.PlaceDeterminants.BoundConditionCondition
public import P.EffectiveFunctionFields.PlaceDeterminants.FinsetSumDerivationApply
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveVojtaInequality.IteratedDerivatives.MvPolynomialIdentity

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.PlaceDeterminants
open AbcStatement Module Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition
open Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants (surjectiveIffValuation NumberFieldPlaceCondition)
open Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory (detEqMatrix univMembership algebraMapInProof_2 addNePadicValRat valuationEqOne valueEqZero_2 eqOrNeInvZeroEq)
open Fintype (card)

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g h : ℕ} (hgh : g ≤ h)
    (hx : AlgOfSize g y x) : AlgOfSize h y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans hgh, hb.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩, he⟩

private theorem valueNonneg_166 (x : ℚ) : 0 ≤ ht x := by
  unfold ht
  positivity

private theorem sizeDim {X : EtaleCoordinates} {g h e e' : ℕ} {J : ℝ} (hgh : g ≤ h) (he : e' ≤ e)
    (hX : X.IntermediateFieldValMaskMaskData g e J) : X.IntermediateFieldValMaskMaskData h e' J := by
  obtain ⟨hS, hT, toBlocksInProof_2, hG⟩ := hX
  have hJImpl : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) toBlocksInProof_2.1
  have hAdjoinIdentity_4 : (g : ℝ) ≤ h := Nat.cast_le.2 hgh
  have heImpl : (e' : ℝ) ≤ e := Nat.cast_le.2 he
  unfold EtaleCoordinates.CardNatAbsCondition at hS
  refine ⟨?_, ⟨fun l => (hT.1 l).trans (mul_le_mul_of_nonneg_right hAdjoinIdentity_4 hJImpl),
    fun i => (hT.2 i).trans (mul_le_mul_of_nonneg_right hAdjoinIdentity_4 hJImpl)⟩,
    ⟨heImpl.trans toBlocksInProof_2.1, fun k => le_trans (mul_le_mul_of_nonneg_right heImpl (valueNonneg_166 _)) (toBlocksInProof_2.2 k)⟩,
    fun f hf => hG f (algOfSize he hf)⟩
  exact ⟨hS.indep, hS.base, hS.top, hS.card_le.trans hgh, fun j => algOfSize hgh (hS.size.1 j),
    fun l => algOfSize hgh (hS.size.2.1 l), fun i => algOfSize hgh (hS.size.2.2 i)⟩

private theorem matrixNeZero_72 (expansion : CharZeroIntermediateFieldCondition_6) (X : EtaleCoordinates) {κ : Type} [Fintype κ]
    [DecidableEq κ] {v : κ → Derivation ℚ X.K X.K} (h0 : ∀ a, ∀ x ∈ X.κ, v a x = 0)
    (hli : LinearIndependent X.K v) :
    ∃ σ : κ → Fin X.s, (Matrix.of fun a k => v a (X.T (σ k))).det ≠ 0 := by
  classical
  set V : Matrix κ (Fin X.s) X.K := Matrix.of fun a j => v a (X.T j) with hV
  have mulLeAdd : LinearIndependent X.K V.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcj : ∀ j, ∑ a, c a * v a (X.T j) = 0 := fun j => by
      have := congrFun hc j
      simpa [hV, Matrix.row, Finset.sum_apply] using this
    have hE : (∑ a, c a • v a) = 0 := by
      have h0Impl : ∀ x ∈ X.κ, (∑ a, c a • v a) x = 0 := fun x hx => by
        rw [Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants.ElimConditionValuationCondition.finset_sum_derivation_apply]
        exact Finset.sum_eq_zero fun a _ => by rw [Derivation.smul_apply, h0 a x hx, smul_zero]
      rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨X.vertical, X.dual⟩ _ h0Impl]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants.ElimConditionValuationCondition.finset_sum_derivation_apply]
      simp only [Derivation.smul_apply, smul_eq_mul]
      rw [hcj j, zero_smul]
    exact Fintype.linearIndependent_iff.1 hli c hE
  have hr : V.rank = card κ := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card mulLeAdd]
  obtain ⟨ι', p, hp, hspanImpl, linearIndependentInProof_54⟩ := exists_linearIndependent' X.K V.col
  have : Finite ι' := Finite.of_injective p hp
  let _ : Fintype ι' := Fintype.ofFinite ι'
  have hcard : card ι' = card κ := by
    rw [← finrank_span_eq_card linearIndependentInProof_54, hspanImpl, ← Matrix.rank_eq_finrank_span_cols, hr]
  let eq : κ ≃ ι' := (Fintype.equivOfCardEq hcard).symm
  refine ⟨p ∘ eq, ?_⟩
  have hunit := (Matrix.linearIndependent_cols_iff_isUnit
    (A := Matrix.of fun a k => v a (X.T ((p ∘ eq) k)))).1 (linearIndependentInProof_54.comp eq eq.injective)
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero

private def codRestrictSubfield (X : EtaleCoordinates) : Fin 3 → Fin X.s → X.K
  | 0, j => X.T j
  | 1, j => 1 + X.T j
  | 2, j => 1 + (X.T j)⁻¹

private def arithmeticInProof_240 (X : EtaleCoordinates) : Fin 3 → Fin X.s → X.K
  | 0, j => (X.T j)⁻¹
  | 1, j => (1 + X.T j)⁻¹
  | 2, j => -((X.T j)⁻¹ ^ 2) / (1 + (X.T j)⁻¹)

private theorem arithmeticMem_6 (X : EtaleCoordinates) {g : ℕ} {Φ : Finset X.K} (hΦ : X.CharZeroCondition_2 g Φ) (m : Fin 3)
    (j : Fin X.s) : codRestrictSubfield X m j ∈ Φ := by
  match m with
  | 0 => exact (hΦ.2.2 j).1
  | 1 => exact (hΦ.2.2 j).2.1
  | 2 => exact (hΦ.2.2 j).2.2

private theorem valueNeZero_301 (X : EtaleCoordinates) {g : ℕ} {Φ : Finset X.K} (hΦ : X.CharZeroCondition_2 g Φ) (m : Fin 3)
    (j : Fin X.s) : arithmeticInProof_240 X m j ≠ 0 := by
  have h0 := hΦ.2.1 _ (hΦ.2.2 j).1
  have h1 := hΦ.2.1 _ (hΦ.2.2 j).2.1
  have h2 := hΦ.2.1 _ (hΦ.2.2 j).2.2
  match m with
  | 0 => exact inv_ne_zero h0
  | 1 => exact inv_ne_zero h1
  | 2 => exact div_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero h0))) h2

private theorem mulIdentity_576 (X : EtaleCoordinates) (d : Derivation ℚ X.K X.K) (m : Fin 3) (j : Fin X.s) :
    d (codRestrictSubfield X m j) / codRestrictSubfield X m j = arithmeticInProof_240 X m j * d (X.T j) := by
  match m with
  | 0 => simp [codRestrictSubfield, arithmeticInProof_240, div_eq_inv_mul]
  | 1 => simp [codRestrictSubfield, arithmeticInProof_240, div_eq_inv_mul]
  | 2 =>
    simp only [codRestrictSubfield, arithmeticInProof_240, map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_inv,
      smul_eq_mul]
    ring

private theorem matrixDetNeZero_10 (X : EtaleCoordinates) {g : ℕ} {Φ : Finset X.K} (hΦ : X.CharZeroCondition_2 g Φ) {κ : Type}
    [Fintype κ] [DecidableEq κ] {v : κ → Derivation ℚ X.K X.K} {σ : κ → Fin X.s}
    (hσ : (Matrix.of fun a k => v a (X.T (σ k))).det ≠ 0) (ch : κ → Fin 3) :
    matrixDet_2 v (fun k => codRestrictSubfield X (ch k) (σ k)) ≠ 0 := by
  have hM : (Matrix.of fun a k => v a (codRestrictSubfield X (ch k) (σ k)) / codRestrictSubfield X (ch k) (σ k)) =
      Matrix.of fun a k => arithmeticInProof_240 X (ch k) (σ k) * (Matrix.of fun a k => v a (X.T (σ k))) a k := by
    ext a k
    simp only [Matrix.of_apply]
    exact mulIdentity_576 X (v a) _ _
  rw [matrixDet_2, hM, Matrix.det_mul_row]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => valueNeZero_301 X hΦ _ _) hσ

private theorem existsArithmeticHq (X : EtaleCoordinates) (E : Finset Nat.Primes) (w : Option Nat.Primes) (j : Fin X.s)
    (h1 : X.z.val (1 + X.T j) = 1 + X.z.val (X.T j))
    (h2 : X.z.val (1 + (X.T j)⁻¹) = 1 + (X.z.val (X.T j))⁻¹) :
    ∃ m : Fin 3, X.CharZeroCondition_4 E w (codRestrictSubfield X m j) := by
  rcases w with _ | q
  · exact ⟨0, fun q hq => by cases hq⟩
  · rcases Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants.ElimConditionValuationCondition.padicNormIdentity_6 q (X.z.val (X.T j)) with h' | h' | h'
    · refine ⟨0, fun q' hq' _ => ?_⟩
      obtain rfl := Option.some_inj.1 hq'
      simp [elimPadicNorm, codRestrictSubfield, h']
    · refine ⟨1, fun q' hq' _ => ?_⟩
      obtain rfl := Option.some_inj.1 hq'
      simp [elimPadicNorm, codRestrictSubfield, h1, h']
    · refine ⟨2, fun q' hq' _ => ?_⟩
      obtain rfl := Option.some_inj.1 hq'
      simp [elimPadicNorm, codRestrictSubfield, h2, h']

open Classical in
private def matrixDet_31 (X : EtaleCoordinates) (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type} [Fintype κ]
    [DecidableEq κ] (v : κ → Derivation ℚ X.K X.K) (w : Option Nat.Primes) (F : κ → Φ) : ℝ :=
  elimPadicNorm w (if ∀ k, X.CharZeroCondition_4 E w (F k) then X.z.val (matrixDet_2 v fun k => (F k : X.K)) else 0)

open Classical in
private theorem matrixDet_26 (maximalIdealEqLog : NumberFieldPlaceCondition) (X : EtaleCoordinates) (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type}
    [Fintype κ] [DecidableEq κ] (v : κ → Derivation ℚ X.K X.K) (w : Option Nat.Primes)
    (hA : ∀ a, ∀ f ∈ Φ, v a f / f ∈ X.z.A) :
    X.matrixDet_6 E Φ v w = ⨆ F : κ → Φ, matrixDet_31 X E Φ v w F := by
  simp only [EtaleCoordinates.matrixDet_6, addLeCard]
  refine iSup_congr fun F => ?_
  rw [maximalIdealEqLog.1, matrixDet_31]
  congr 1
  split_ifs with h
  · rw [matrixDet_2, detEqMatrix X.z (Matrix.of fun a k => v a (F k) / F k) (fun a k => hA a _ (F k).2),
      ← Matrix.det_transpose (Matrix.map _ _)]
    congr 1
    ext b a
    simp [h b, EtaleCoordinates.row]
  · obtain ⟨b, hb⟩ := not_forall.1 h
    exact Matrix.det_eq_zero_of_row_eq_zero b fun a => by simp [hb]

private theorem valueNonneg_393 (maximalIdealEqLog : NumberFieldPlaceCondition) (w : Option Nat.Primes) (x : ℚ) : 0 ≤ elimPadicNorm w x := by
  rw [← maximalIdealEqLog.1]
  exact AbsoluteValue.nonneg _ _

private theorem mulIdentity_1195 (maximalIdealEqLog : NumberFieldPlaceCondition) (w : Option Nat.Primes) (x y : ℚ) :
    elimPadicNorm w (x * y) = elimPadicNorm w x * elimPadicNorm w y := by
  rw [← maximalIdealEqLog.1, ← maximalIdealEqLog.1, ← maximalIdealEqLog.1, map_mul]

private theorem valuePos_208 (maximalIdealEqLog : NumberFieldPlaceCondition) (w : Option Nat.Primes) {x : ℚ} (hx : x ≠ 0) : 0 < elimPadicNorm w x := by
  rw [← maximalIdealEqLog.1]
  exact (surjectiveIffValuation w).pos hx

private theorem valueEqZero_1193 (maximalIdealEqLog : NumberFieldPlaceCondition) (w : Option Nat.Primes) : elimPadicNorm w 0 = 0 := by
  rw [← maximalIdealEqLog.1]
  exact map_zero _

private theorem matrixDetBound_2 (maximalIdealEqLog : NumberFieldPlaceCondition) (expansion : CharZeroIntermediateFieldCondition_6) {G G' : ℕ → ℕ}
    (liftInProof_38 : Lift G G') (sizes : SizeCalculus.ModelCondition G) (values : DerivationValuationCondition G) (foldrInProof_3 : EtaleCoordinatesDerivationCondition G) (X : EtaleCoordinates)
    (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : κ → Derivation ℚ X.K X.K) (J : ℝ) (hX : X.IntermediateFieldValMaskMaskData g (G' g) J) (hΦ : X.CharZeroCondition_2 g Φ)
    (hvImpl : X.LinearIndependentCondition g v) :
    (∀ f : κ → X.K, (∀ k, f k ∈ Φ) → matrixDet_2 v f ∈ X.z.A) ∧
    (∀ w, 0 < X.matrixDet_6 E Φ v w ∧ (∃ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.CharZeroCondition_4 E w (f k)) ∧ matrixDet_2 v f ≠ 0 ∧
        X.matrixDet_6 E Φ v w = elimPadicNorm w (X.z.val (matrixDet_2 v f))) ∧
      ∀ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.CharZeroCondition_4 E w (f k)) → elimPadicNorm w (X.z.val (matrixDet_2 v f)) ≤
        X.matrixDet_6 E Φ v w) ∧
    (Function.support fun w => Real.log (X.matrixDet_6 E Φ v w)).Finite ∧ |X.integralIdentity E Φ v| ≤ G' g * J := by
  classical
  have hG : ValuationCondition G := liftInProof_38.1
  have hJImpl : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) hX.2.2.1.1
  have hS : SizedImpl g X.toFieldCharZeroCharZeroContractionData X.y X.c X.w := hX.1
  have hsg : X.s ≤ g := by have := hS.card_le; omega
  have hCardIdentity_8 : card κ ≤ X.s := (foldrInProof_3 X g κ v hX.1 hvImpl).1
  let B : FieldCharZeroCharZeroQuotData := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hS.indep }
  have hentry : ∀ a, ∀ f ∈ Φ, AlgOfSize (G^[3] g) X.y (v a f / f) := by
    intro a f hf
    have rEqZero : AlgOfSize g X.y f := hΦ.1.2 f hf
    have hf1 : AlgOfSize (G g) X.y f := algOfSize (hG.valuationStrictBound_2 g).le rEqZero
    have hd : AlgOfSize (G g) X.y (v a f) := (foldrInProof_3 X g κ v hX.1 hvImpl).2.1 a f rEqZero
    have hi : AlgOfSize (G (G g)) X.y f⁻¹ := (sizes.1 B (G g) f f hf1 hf1).2.2.2.1
    have hd' : AlgOfSize (G (G g)) X.y (v a f) := algOfSize (hG.valuationStrictBound_2 _).le hd
    rw [div_eq_mul_inv]
    exact (sizes.1 B (G (G g)) (v a f) f⁻¹ hd' hi).2.1
  have hAlgOfSizeIdentity_15 : ∀ f : κ → X.K, (∀ k, f k ∈ Φ) → AlgOfSize (G^[4] g) X.y (matrixDet_2 v f) := fun f hf =>
    (sizes.2.1 B (G^[3] g) κ).2 (Matrix.of fun a k => v a (f k) / f k)
      ((hCardIdentity_8.trans hsg).trans (hG.bLePow 3 g)) fun a k => hentry a (f k) (hf k)
  have hAevalEqBy : ∀ x, ∀ i ≤ 99, AlgOfSize (G^[i] g) X.y x → x ∈ X.z.A := fun x i hi hx =>
    hX.2.2.2 x (algOfSize (liftInProof_38.le le_rfl hi) hx)
  have hHlocal : ∀ a, ∀ f ∈ Φ, v a f / f ∈ X.z.A := fun a f hf =>
    hAevalEqBy _ 3 (by norm_num) (hentry a f hf)
  have hMatrixDetIdentity_4 : ∀ f : κ → X.K, (∀ k, f k ∈ Φ) → matrixDet_2 v f ∈ X.z.A := fun f hf =>
    hAevalEqBy _ 4 (by norm_num) (hAlgOfSizeIdentity_15 f hf)
  have hCoeffEqBy : G (G^[4] g) = G^[5] g := (Function.iterate_succ_apply' G 4 g).symm
  have pNat_3 : X.IntermediateFieldValMaskMaskData (G^[4] g) (G (G^[4] g)) J :=
    sizeDim (hG.bLePow 4 g) (liftInProof_38.le (le_of_eq hCoeffEqBy) (by norm_num)) hX
  have hvalImpl := (values X (G^[4] g) J).2 pNat_3
  have hT : ∀ j, X.z.val (1 + X.T j) = 1 + X.z.val (X.T j) ∧
      X.z.val (1 + (X.T j)⁻¹) = 1 + (X.z.val (X.T j))⁻¹ := fun j => by
    have sumCondition_5 := X.mem.2.2 j
    have hT0Impl : X.z.val (X.T j) ≠ 0 :=
      (hvalImpl _ (algOfSize (hG.bLePow 4 g) (hΦ.1.2 _ (hΦ.2.2 j).1))).1 (hΦ.2.1 _ (hΦ.2.2 j).1)
    obtain ⟨hIABound, hiv⟩ := eqOrNeInvZeroEq X.z X.isLocal sumCondition_5 hT0Impl
    refine ⟨by rw [addNePadicValRat X.z X.z.A.one_mem sumCondition_5, valuationEqOne], ?_⟩
    rw [addNePadicValRat X.z X.z.A.one_mem hIABound, valuationEqOne, hiv]
  obtain ⟨σ, hσ⟩ := matrixNeZero_72 expansion X hvImpl.1 hvImpl.2.1
  have hpos : ∀ w, ∃ F : κ → Φ, (∀ k, X.CharZeroCondition_4 E w (F k)) ∧
      X.z.val (matrixDet_2 v fun k => (F k : X.K)) ≠ 0 := fun w => by
    choose m hm using fun j => existsArithmeticHq X E w j (hT j).1 (hT j).2
    have hf : ∀ k, codRestrictSubfield X (m (σ k)) (σ k) ∈ Φ := fun k => arithmeticMem_6 X hΦ _ _
    exact ⟨fun k => ⟨codRestrictSubfield X (m (σ k)) (σ k), hf k⟩, fun k => hm _,
      (hvalImpl _ (hAlgOfSizeIdentity_15 _ hf)).1 (matrixDetNeZero_10 X hΦ hσ fun k => m (σ k))⟩
  have hvol := fun w => matrixDet_26 maximalIdealEqLog X E Φ v w hHlocal
  have hbdd : ∀ w, BddAbove (Set.range (matrixDet_31 X E Φ v w)) := fun w => (Set.finite_range _).bddAbove
  have hminImpl : ∀ w (F : κ → Φ), (∀ k, X.CharZeroCondition_4 E w (F k)) →
      matrixDet_31 X E Φ v w F = elimPadicNorm w (X.z.val (matrixDet_2 v fun k => (F k : X.K))) := fun w F h => by
    simp only [matrixDet_31, h, implies_true, ↓reduceIte]
  have hlocal : ∀ w, 0 < X.matrixDet_6 E Φ v w ∧ ∃ F : κ → Φ, (∀ k, X.CharZeroCondition_4 E w (F k)) ∧
      X.z.val (matrixDet_2 v fun k => (F k : X.K)) ≠ 0 ∧
      X.matrixDet_6 E Φ v w = elimPadicNorm w (X.z.val (matrixDet_2 v fun k => (F k : X.K))) := fun w => by
    obtain ⟨F₀, hF₀, hPolynomialDistinct_15⟩ := hpos w
    have hlt : 0 < X.matrixDet_6 E Φ v w := by
      rw [hvol w]
      exact lt_of_lt_of_le (by rw [hminImpl w F₀ hF₀]; exact valuePos_208 maximalIdealEqLog w hPolynomialDistinct_15) (le_ciSup (hbdd w) F₀)
    refine ⟨hlt, ?_⟩
    have : Nonempty (κ → Φ) := ⟨F₀⟩
    obtain ⟨F, hF⟩ := exists_eq_ciSup_of_finite (f := matrixDet_31 X E Φ v w)
    have hVolumeIdentity : X.matrixDet_6 E Φ v w = matrixDet_31 X E Φ v w F := by rw [hvol w, hF]
    have hFa : ∀ k, X.CharZeroCondition_4 E w (F k) := by
      by_contra hn
      have h0 : matrixDet_31 X E Φ v w F = 0 := by simp only [matrixDet_31, hn, ↓reduceIte, valueEqZero_1193 maximalIdealEqLog]
      rw [hVolumeIdentity, h0] at hlt
      exact lt_irrefl _ hlt
    refine ⟨F, hFa, fun h0 => ?_, by rw [hVolumeIdentity, hminImpl w F hFa]⟩
    rw [hVolumeIdentity, hminImpl w F hFa, h0, valueEqZero_1193 maximalIdealEqLog] at hlt
    exact lt_irrefl _ hlt
  have hSqrtEqBy_12 : ∀ w, 0 < X.matrixDet_6 E Φ v w ∧ (∃ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.CharZeroCondition_4 E w (f k)) ∧
      matrixDet_2 v f ≠ 0 ∧ X.matrixDet_6 E Φ v w = elimPadicNorm w (X.z.val (matrixDet_2 v f))) ∧
      ∀ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.CharZeroCondition_4 E w (f k)) → elimPadicNorm w (X.z.val (matrixDet_2 v f)) ≤
        X.matrixDet_6 E Φ v w := fun w => by
    obtain ⟨hlt, F, hFa, hF0, hVolumeIdentity⟩ := hlocal w
    refine ⟨hlt, ⟨fun k => F k, fun k => ⟨(F k).2, hFa k⟩, fun h0 => hF0 (by rw [h0, valueEqZero_2]), hVolumeIdentity⟩, ?_⟩
    intro f hf
    rw [hvol w]
    refine le_ciSup_of_le (hbdd w) (fun k => ⟨f k, (hf k).1⟩) ?_
    rw [hminImpl w _ fun k => (hf k).2]
  let N : Finset (κ → Φ) := Finset.univ.filter fun F => X.z.val (matrixDet_2 v fun k => (F k : X.K)) ≠ 0
  obtain ⟨hfin, hsum, hbound⟩ := Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants.ElimConditionValuationCondition.supportEqLog_4 N
    (fun w => X.matrixDet_6 E Φ v w) (fun _ => 1) (fun w => X.matrixDet_6 E Φ v w)
    (fun F w => elimPadicNorm w (X.z.val (matrixDet_2 v fun k => (F k : X.K))))
    (fun F => 2 * ht (X.z.val (matrixDet_2 v fun k => (F k : X.K))))
    (fun w => (one_mul _).symm) (fun _ => one_pos) (fun w => (hlocal w).1)
    (fun w => by
      obtain ⟨-, F, -, hF0, hVolumeIdentity⟩ := hlocal w
      exact ⟨F, Finset.mem_filter.2 ⟨Finset.mem_univ _, hF0⟩, hVolumeIdentity⟩)
    (by simp) (by simp)
    (fun F hF => (maximalIdealEqLog.2.2 _ (Finset.mem_filter.1 hF).2).1)
    (fun F hF => (maximalIdealEqLog.2.2 _ (Finset.mem_filter.1 hF).2).2.2)
  refine ⟨hMatrixDetIdentity_4, hSqrtEqBy_12, hfin, ?_⟩
  have hx : card (κ → Φ) ≤ G^[1] g := by
    rw [Fintype.card_fun, Fintype.card_coe]
    exact hG.derivIdealSheafIterate_pow_le (i := 0) hΦ.1.1 (hCardIdentity_8.trans hsg)
  have h2 : 2 ≤ G^[5] g := by have := hG.addLeMax 5 g; omega
  have hprodImpl : card (κ → Φ) * (2 * G^[5] g) ≤ G' g :=
    liftInProof_38.le (hG.mulLeMax (i := 6) (hG.up hx (by norm_num)) (hG.mulLeMax (i := 5) h2 le_rfl)) (by norm_num)
  have hFinrankIdentity : ∀ F ∈ N, 2 * ht (X.z.val (matrixDet_2 v fun k => (F k : X.K))) ≤ 2 * ((G^[5] g : ℕ) * J) := by
    intro F _
    have := (hvalImpl _ (hAlgOfSizeIdentity_15 _ fun k => (F k).2)).2.1
    rw [hCoeffEqBy] at this
    linarith
  calc |X.integralIdentity E Φ v| = |∑ᶠ w, Real.log (X.matrixDet_6 E Φ v w)| := rfl
    _ ≤ ∑ F ∈ N, 2 * ht (X.z.val (matrixDet_2 v fun k => (F k : X.K))) := hbound
    _ ≤ ∑ F ∈ N, 2 * ((G^[5] g : ℕ) * J) := Finset.sum_le_sum hFinrankIdentity
    _ = N.card * (2 * ((G^[5] g : ℕ) * J)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ card (κ → Φ) * (2 * ((G^[5] g : ℕ) * J)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Finset.card_le_univ N)
    _ = ((card (κ → Φ) * (2 * G^[5] g) : ℕ) : ℝ) * J := by push_cast; ring
    _ ≤ G' g * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hprodImpl) hJImpl

private theorem matrixDetEqMatrix_5 {K : Type} [Field K] [CharZero K] {κ κ' : Type} [Fintype κ] [DecidableEq κ]
    [Fintype κ'] [DecidableEq κ'] (u : κ' → Derivation ℚ K K) (v : κ → Derivation ℚ K K) (e : κ' ≃ κ)
    (C : κ' → κ → K) (hC : ∀ a', ∑ a, C a' a • v a = u a') (f : κ' → K) :
    matrixDet_2 u f = (Matrix.of fun a' b' => C a' (e b')).det * matrixDet_2 v (f ∘ e.symm) := by
  have hM : (Matrix.of fun a' i => u a' (f i) / f i) =
      (Matrix.of fun a' b' => C a' (e b')) * Matrix.of fun b' i => v (e b') (f i) / f i := by
    ext a' i
    simp only [Matrix.of_apply, Matrix.mul_apply]
    rw [← hC a', Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants.ElimConditionValuationCondition.finset_sum_derivation_apply, Finset.sum_div]
    refine (Fintype.sum_equiv e _ _ fun b' => ?_).symm
    rw [Derivation.smul_apply, smul_eq_mul]
    ring
  have hN : (Matrix.of fun b' i => v (e b') (f i) / f i).det = matrixDet_2 v (f ∘ e.symm) := by
    rw [matrixDet_2, ← Matrix.det_submatrix_equiv_self e.symm (Matrix.of fun b' i => v (e b') (f i) / f i)]
    congr 1
    ext a k
    simp
  rw [matrixDet_2, hM, Matrix.det_mul, hN]

private theorem integralIdentityLeEvalDistinct (maximalIdealEqLog : NumberFieldPlaceCondition) (expansion : CharZeroIntermediateFieldCondition_6) {G G' : ℕ → ℕ}
    (liftInProof_38 : Lift G G') (sizes : SizeCalculus.ModelCondition G) (values : DerivationValuationCondition G) (foldrInProof_3 : EtaleCoordinatesDerivationCondition G) (X : EtaleCoordinates)
    (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ']
    [DecidableEq κ'] (v : κ → Derivation ℚ X.K X.K) (u : κ' → Derivation ℚ X.K X.K) (J : ℝ)
    (hX : X.IntermediateFieldValMaskMaskData g (G' g) J) (hΦ : X.CharZeroCondition_2 g Φ) (hvImpl : X.LinearIndependentCondition g v) (hu : X.LinearIndependentCondition g u)
    (hspanImpl : Submodule.span X.K (Set.range u) = Submodule.span X.K (Set.range v)) :
    X.integralIdentity E Φ u ≤ X.integralIdentity E Φ v := by
  classical
  obtain ⟨hAv, basisInProof_18, hFinitePlace_2, -⟩ := matrixDetBound_2 maximalIdealEqLog expansion liftInProof_38 sizes values foldrInProof_3 X E Φ g v J hX hΦ hvImpl
  obtain ⟨-, hValueNonneg_33, hExpansionSizes, -⟩ := matrixDetBound_2 maximalIdealEqLog expansion liftInProof_38 sizes values foldrInProof_3 X E Φ g u J hX hΦ hu
  have hcard : card κ' = card κ := by
    have h := congrArg (fun W : Submodule X.K (Derivation ℚ X.K X.K) => finrank X.K W) hspanImpl
    simp only [finrank_span_eq_card hu.2.1, finrank_span_eq_card hvImpl.2.1] at h
    exact h
  let e : κ' ≃ κ := Fintype.equivOfCardEq hcard
  have hmem : ∀ a', ∃ c : κ → X.K, ∑ a, c a • v a = u a' := fun a' =>
    (Submodule.mem_span_range_iff_exists_fun X.K).1 (hspanImpl ▸ Submodule.subset_span ⟨a', rfl⟩)
  choose C hC using hmem
  have hAlgOfSizeIdentity_40 : ∀ a' a, AlgOfSize (G g) X.y (C a' a) := fun a' =>
    (foldrInProof_3 X g κ v hX.1 hvImpl).2.2.1 (C a') fun i => by rw [hC a']; exact hu.2.2 a' i
  have hCA : ∀ a' a, C a' a ∈ X.z.A := fun a' a =>
    hX.2.2.2 _ (algOfSize (liftInProof_38.le (i := 1) le_rfl (by norm_num)) (hAlgOfSizeIdentity_40 a' a))
  have hdetA := univMembership X.z (Matrix.of fun a' b' => C a' (e b')) fun a' b' => hCA a' (e b')
  set c : ℚ := X.z.val (Matrix.of fun a' b' => C a' (e b')).det with hc
  have hlocal : ∀ w, X.matrixDet_6 E Φ u w ≤ elimPadicNorm w c * X.matrixDet_6 E Φ v w ∧ c ≠ 0 := fun w => by
    obtain ⟨hlt, ⟨f, hf, -, hfv⟩, -⟩ := hValueNonneg_33 w
    have hfe : ∀ k, (f ∘ e.symm) k ∈ Φ ∧ X.CharZeroCondition_4 E w ((f ∘ e.symm) k) := fun k => hf (e.symm k)
    have hvalImpl : X.z.val (matrixDet_2 u f) = c * X.z.val (matrixDet_2 v (f ∘ e.symm)) := by
      rw [matrixDetEqMatrix_5 u v e C hC f, algebraMapInProof_2 X.z hdetA (hAv _ fun k => (hfe k).1)]
    refine ⟨?_, fun h0 => ?_⟩
    · rw [hfv, hvalImpl, mulIdentity_1195 maximalIdealEqLog]
      exact mul_le_mul_of_nonneg_left ((basisInProof_18 w).2.2 _ hfe) (valueNonneg_393 maximalIdealEqLog w c)
    · rw [hfv, hvalImpl, h0, zero_mul, valueEqZero_1193 maximalIdealEqLog] at hlt
      exact lt_irrefl _ hlt
  have hc0 : c ≠ 0 := (hlocal none).2
  obtain ⟨hSupportGtLog, logInProof_168, -⟩ := maximalIdealEqLog.2.2 c hc0
  have hle : (fun w => Real.log (X.matrixDet_6 E Φ u w)) ≤
      fun w => Real.log (elimPadicNorm w c) + Real.log (X.matrixDet_6 E Φ v w) := fun w => by
    dsimp only
    rw [← Real.log_mul (valuePos_208 maximalIdealEqLog w hc0).ne' (basisInProof_18 w).1.ne']
    exact Real.log_le_log (hValueNonneg_33 w).1 (hlocal w).1
  calc X.integralIdentity E Φ u = ∑ᶠ w, Real.log (X.matrixDet_6 E Φ u w) := rfl
    _ ≤ ∑ᶠ w, (Real.log (elimPadicNorm w c) + Real.log (X.matrixDet_6 E Φ v w)) :=
        finsum_le_finsum hExpansionSizes ((hSupportGtLog.union hFinitePlace_2).subset (Function.support_add _ _)) hle
    _ = ∑ᶠ w, Real.log (elimPadicNorm w c) + ∑ᶠ w, Real.log (X.matrixDet_6 E Φ v w) := finsum_add_distrib hSupportGtLog hFinitePlace_2
    _ = X.integralIdentity E Φ v := by rw [logInProof_168, zero_add]; rfl

theorem liftCondition_150 : LiftCondition_107 := by
  intro maximalIdealEqLog expansion G G' liftInProof_38 sizes values foldrInProof_3 X E Φ g κ _ _ v J hX hΦ hvImpl
  obtain ⟨-, h1, h2, h3⟩ := matrixDetBound_2 maximalIdealEqLog expansion liftInProof_38 sizes values foldrInProof_3 X E Φ g v J hX hΦ hvImpl
  refine ⟨h1, h2, h3, fun κ' _ _ v' hv' hspanImpl => le_antisymm ?_ ?_⟩
  · exact integralIdentityLeEvalDistinct maximalIdealEqLog expansion liftInProof_38 sizes values foldrInProof_3 X E Φ g v v' J hX hΦ hvImpl hv' hspanImpl
  · exact integralIdentityLeEvalDistinct maximalIdealEqLog expansion liftInProof_38 sizes values foldrInProof_3 X E Φ g v' v J hX hΦ hv' hvImpl hspanImpl.symm

end Arithmetic.V.EffectiveLogDerivatives.PlaceDeterminants
