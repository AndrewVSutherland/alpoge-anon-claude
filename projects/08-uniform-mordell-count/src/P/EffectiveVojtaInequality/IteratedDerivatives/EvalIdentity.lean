module
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData.ValuationConditionCondition
open Module AbcStatement Filter Matrix Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants

section Algebra
variable {K : Type} [Field K] [CharZero K] {r : ℕ}

def matrixInProof_224 (v : Fin r → Derivation ℚ K K) (f : Fin r → K) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun a k => v a (f k) / f k

def evalIdentity_3 (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (a : Fin r) : Derivation ℚ K K :=
  ∑ b, (matrixInProof_224 v f)⁻¹ a b • v b

theorem matrixIdentity_1195 (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (a : Fin r) (g : K) :
    matrixInProof_224 v (Function.update f a g) = (matrixInProof_224 v f).updateCol a fun b => v b g / g := by
  ext b k
  by_cases h : k = a
  · subst h; simp [matrixInProof_224, Matrix.updateCol_apply]
  · simp [matrixInProof_224, Matrix.updateCol_apply, Function.update_apply, h]

theorem aevalIdentity_64 (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (a : Fin r) (g : K) :
    evalIdentity_3 v f a g = ∑ b, (matrixInProof_224 v f)⁻¹ a b * v b g := by
  have h := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℚ) (A := K) (M := K))
    (fun b => (matrixInProof_224 v f)⁻¹ a b • v b) Finset.univ) g
  simpa [evalIdentity_3, Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply, Derivation.smul_apply] using h

theorem evalIdentityEqMatrix (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (hf : (matrixInProof_224 v f).det ≠ 0) (a : Fin r)
    {g : K} (hg : g ≠ 0) :
    evalIdentity_3 v f a g * (matrixInProof_224 v f).det = g * (matrixInProof_224 v (Function.update f a g)).det := by
  have hc : ((matrixInProof_224 v f)⁻¹ *ᵥ fun b => v b g / g) a =
      ((matrixInProof_224 v f).det)⁻¹ * (matrixInProof_224 v (Function.update f a g)).det := by
    rw [Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec, matrixIdentity_1195]
    simp [Matrix.cramer_apply, Ring.inverse_eq_inv']
  have hs : ∑ b, (matrixInProof_224 v f)⁻¹ a b * v b g = g * ((matrixInProof_224 v f)⁻¹ *ᵥ fun b => v b g / g) a := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    field_simp
  rw [aevalIdentity_64, hs, hc]
  field_simp


theorem succIdentity_3 (D : Fin r → Derivation ℚ K K) {m : ℕ} (a : Fin (m + 1) → Fin r) (y : K) :
    matrixNeNatAbs (D ∘ a) y = D (a 0) (matrixNeNatAbs (D ∘ Fin.tail a) y) := by
  simp [matrixNeNatAbs, List.ofFn_succ, Function.comp_def, Fin.tail]

theorem linearMapIdentity_7 (D : Fin r → Derivation ℚ K K) (a : Fin 0 → Fin r) (y : K) : matrixNeNatAbs (D ∘ a) y = y := by
  simp [matrixNeNatAbs]

theorem mulLePow_75 (D : Fin r → Derivation ℚ K K) (φ : K → ℝ) (hφ : ∀ z, 0 ≤ φ z) {e : ℝ} (he : 1 ≤ e)
    {x : K} (hx : φ x ≤ 1) {m : ℕ}
    (hstepImpl : ∀ j < m, ∀ (a : Fin j → Fin r) (b : Fin r),
      φ (D b (matrixNeNatAbs (D ∘ a) x)) ≤ e * max 1 (φ (matrixNeNatAbs (D ∘ a) x)) ^ 2) :
    ∀ j ≤ m, ∀ a : Fin j → Fin r, φ (matrixNeNatAbs (D ∘ a) x) * e ≤ e ^ 2 ^ j := by
  intro j
  induction j with
  | zero =>
    intro _ a
    rw [linearMapIdentity_7, pow_zero, pow_one]
    exact mul_le_of_le_one_left (by linarith) hx
  | succ j ih =>
    intro hj a
    rw [succIdentity_3]
    have h1 := hstepImpl j (by omega) (Fin.tail a) (a 0)
    have h2 := ih (by omega) (Fin.tail a)
    have ht := hφ (matrixNeNatAbs (D ∘ Fin.tail a) x)
    have h3 : e * max 1 (φ (matrixNeNatAbs (D ∘ Fin.tail a) x)) ≤ e ^ 2 ^ j := by
      rw [mul_max_of_nonneg _ _ (by linarith), mul_one]
      exact max_le (le_self_pow₀ he (by positivity)) (by linarith [mul_comm (φ (matrixNeNatAbs (D ∘ Fin.tail a) x)) e])
    calc φ (D (a 0) (matrixNeNatAbs (D ∘ Fin.tail a) x)) * e
        ≤ e * max 1 (φ (matrixNeNatAbs (D ∘ Fin.tail a) x)) ^ 2 * e := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = (e * max 1 (φ (matrixNeNatAbs (D ∘ Fin.tail a) x))) ^ 2 := by ring
      _ ≤ (e ^ 2 ^ j) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (by linarith) (le_max_of_le_left zero_le_one)) h3 2
      _ = e ^ 2 ^ (j + 1) := by rw [← pow_mul, pow_succ]

end Algebra

theorem addEqOne_7 {q : Nat.Primes} (hna : IsNonarchimedean (surjectiveIffValuation (some q))) {s : ℚ}
    (hs : surjectiveIffValuation (some q) s < 1) : surjectiveIffValuation (some q) (1 + s) = 1 := by
  have h := IsNonarchimedean.add_eq_max_of_ne (f := surjectiveIffValuation (some q)) (hna := hna)
    (f_neg := fun z => AbsoluteValue.map_neg _ z) (a := 1) (b := s) (by rw [map_one]; exact hs.ne')
  rw [h, map_one]
  exact max_eq_left hs.le

theorem mulLeMax_9 {𝒮 : UltrafilterTendstoTendstoCharZero} (X : FieldCharZeroCharZeroData 𝒮) (maximalIdealEqLog : NumberFieldPlaceCondition) (i : ℕ) (w : Option Nat.Primes)
    (Φ' : Finset X.K) (D : Derivation ℚ X.K X.K) (V V' : ℝ) (hV' : 0 ≤ V')
    (hkeyImpl : ∀ g ∈ Φ', X.CharZeroCondition_4 i w g →
      surjectiveIffValuation w (𝒮.𝔸.val i (X.ι (D g))) * V ≤ surjectiveIffValuation w (𝒮.𝔸.val i (X.ι g)) * V')
    (y : X.K) (hmem : y ≠ 0 → y ∈ Φ' ∧ (1 + y ≠ 0 → 1 + y ∈ Φ') ∧ (1 + y⁻¹ ≠ 0 → 1 + y⁻¹ ∈ Φ'))
    (h0 : 𝒮.𝔸.val i 0 = 0) (hm1 : 𝒮.𝔸.val i (-1) = -1)
    (hy1 : 𝒮.𝔸.val i (X.ι (1 + y)) = 1 + 𝒮.𝔸.val i (X.ι y))
    (hy2 : 𝒮.𝔸.val i (X.ι (1 + y⁻¹)) = 1 + (𝒮.𝔸.val i (X.ι y))⁻¹)
    (hy3Impl : y ≠ 0 → 𝒮.𝔸.val i (X.ι (D y)) = -(𝒮.𝔸.val i (X.ι y)) ^ 2 * 𝒮.𝔸.val i (X.ι (D (1 + y⁻¹)))) :
    surjectiveIffValuation w (𝒮.𝔸.val i (X.ι (D y))) * V ≤ max 1 (surjectiveIffValuation w (𝒮.𝔸.val i (X.ι y))) ^ 2 * V' := by
  obtain ⟨t, ht⟩ : ∃ t, 𝒮.𝔸.val i (X.ι y) = t := ⟨_, rfl⟩
  rw [ht] at hy1 hy2 hy3Impl ⊢
  have hM : 1 ≤ max 1 (surjectiveIffValuation w t) := le_max_left _ _
  have flipCondition_12 : surjectiveIffValuation w t ≤ max 1 (surjectiveIffValuation w t) := le_max_right _ _
  have hM2 : max 1 (surjectiveIffValuation w t) ≤ max 1 (surjectiveIffValuation w t) ^ 2 := by nlinarith
  by_cases hy : y = 0
  · have hD : D y = 0 := by rw [hy, map_zero]
    rw [hD, map_zero, h0, map_zero, zero_mul]
    exact mul_nonneg (by positivity) hV'
  obtain ⟨hyΦ, hHV_50, h2Φ⟩ := hmem hy
  have hTEqMapNeg : y = -1 → t = -1 := fun h => by rw [← ht, h, map_neg, map_one, hm1]
  by_cases hw : ∃ q, w = some q ∧ q ∉ 𝒮.E i
  · obtain ⟨q, rfl, hq⟩ := hw
    have hna := maximalIdealEqLog.2.1 q
    have hByIdentity_327 : ∀ g, surjectiveIffValuation (some q) (𝒮.𝔸.val i (X.ι g)) = 1 → X.CharZeroCondition_4 i (some q) g := by
      intro g h q' hq' _
      cases hq'
      rw [← maximalIdealEqLog.1]
      exact h
    rcases lt_trichotomy (surjectiveIffValuation (some q) t) 1 with hlt | heq | hgt
    · have hne1 : 1 + y ≠ 0 := by
        intro h
        have h' := hTEqMapNeg (by linear_combination h)
        rw [h', AbsoluteValue.map_neg, map_one] at hlt
        exact lt_irrefl _ hlt
      have hg : surjectiveIffValuation (some q) (𝒮.𝔸.val i (X.ι (1 + y))) = 1 := by
        rw [hy1]; exact addEqOne_7 hna hlt
      have hk := hkeyImpl (1 + y) (hHV_50 hne1) (hByIdentity_327 _ hg)
      have hD : D (1 + y) = D y := by rw [map_add, Derivation.map_one_eq_zero, zero_add]
      rw [hD, hg, one_mul] at hk
      calc _ ≤ V' := hk
        _ ≤ _ := le_mul_of_one_le_left hV' (one_le_pow₀ hM)
    · have hk := hkeyImpl y hyΦ (hByIdentity_327 _ (by rw [ht]; exact heq))
      rw [ht, heq, one_mul] at hk
      calc _ ≤ V' := hk
        _ ≤ _ := le_mul_of_one_le_left hV' (one_le_pow₀ hM)
    · have ht0Impl : t ≠ 0 := by
        intro h; rw [h, map_zero] at hgt; linarith
      have hne1 : 1 + y⁻¹ ≠ 0 := by
        intro h
        have hy' : y = -1 := by
          have : y⁻¹ = -1 := by linear_combination h
          rw [← inv_inv y, this, inv_neg, inv_one]
        rw [hTEqMapNeg hy', AbsoluteValue.map_neg, map_one] at hgt
        exact lt_irrefl _ hgt
      have hinv : surjectiveIffValuation (some q) t⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
      have hg : surjectiveIffValuation (some q) (𝒮.𝔸.val i (X.ι (1 + y⁻¹))) = 1 := by
        rw [hy2]; exact addEqOne_7 hna hinv
      have hk := hkeyImpl (1 + y⁻¹) (h2Φ hne1) (hByIdentity_327 _ hg)
      rw [hg, one_mul] at hk
      rw [hy3Impl hy, map_mul, AbsoluteValue.map_neg, map_pow, max_eq_right hgt.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left hk (by positivity)
  · have hk := hkeyImpl y hyΦ (fun q hq hCoeffEqPolynomial => absurd ⟨q, hq, hCoeffEqPolynomial⟩ hw)
    rw [ht] at hk
    calc _ ≤ surjectiveIffValuation w t * V' := hk
      _ ≤ _ := mul_le_mul_of_nonneg_right (flipCondition_12.trans hM2) hV'


theorem _root_.Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData.liftCondition_53 : LiftCondition_49 := by
  intro values maximalIdealEqLog liftCondition_4 𝒮 X Φ S r m v hΦ hvImpl
  classical
  obtain ⟨hq, hneg, hinv, -, -, -, -, hdetImpl⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  let P : Finset (Fin r → X.K) := Fintype.piFinset fun _ => Φ
  let Y : Finset X.K := P.biUnion fun f => (Finset.range m).biUnion fun j =>
    (Finset.univ : Finset (Fin j → Fin r)).biUnion fun a => S.image fun x => matrixNeNatAbs (evalIdentity_3 v f ∘ a) x
  let Φ' : Finset X.K := Φ ∪ (Y.biUnion fun y => {y, 1 + y, y⁻¹, 1 + y⁻¹}).filter (· ≠ 0)
  let P' : Finset (Fin r → X.K) := Fintype.piFinset fun _ => Φ'
  have hsub : Φ ⊆ Φ' := Finset.subset_union_left
  have hHDistinct : ∀ g ∈ Φ', g ≠ 0 := by
    intro g hg
    rcases Finset.mem_union.1 hg with h | h
    · exact hΦ.1 g h
    · exact (Finset.mem_filter.1 h).2
  have hAevalIdentity_47 : ∀ y ∈ Y, y ≠ 0 → y ∈ Φ' ∧ (1 + y ≠ 0 → 1 + y ∈ Φ') ∧ (1 + y⁻¹ ≠ 0 → 1 + y⁻¹ ∈ Φ') := by
    intro y hy hy0
    refine ⟨?_, fun h => ?_, fun h => ?_⟩ <;>
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨y, hy, by simp⟩, by assumption⟩)
  have hEvalIdentityIdentity_4 : ∀ f ∈ P, ∀ j < m, ∀ (a : Fin j → Fin r), ∀ x ∈ S, matrixNeNatAbs (evalIdentity_3 v f ∘ a) x ∈ Y :=
    fun f hf j hj a x hx => Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj,
      Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, Finset.mem_image.2 ⟨x, hx, rfl⟩⟩⟩⟩
  refine ⟨Φ', fun f => (matrixInProof_224 v f)⁻¹,
    ⟨hHDistinct, fun k => ⟨hsub (hΦ.2 k).1, hsub (hΦ.2 k).2.1, hsub (hΦ.2 k).2.2⟩⟩, hsub, ?_⟩
  have hvol := (liftCondition_4 𝒮 X Φ (Fin r) v r v hΦ hvImpl hvImpl rfl).1
  have e0 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i 0 = 0 := by
    filter_upwards [hq 0] with i h
    simpa using h
  have hValuationIdentity_30 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (-1) = -1 := by
    filter_upwards [hq (-1)] with i h
    simpa using h
  have hMatrixIdentity_93 : ∀ᶠ i in 𝒮.U, ∀ f ∈ P', 𝒮.𝔸.val i (X.ι (matrixInProof_224 v f).det) =
      ((Matrix.of fun b a => X.ι (v a (f b) / f b)).map (𝒮.𝔸.val i)).det := by
    rw [Filter.eventually_all_finset]
    intro f _
    have hι : X.ι (matrixInProof_224 v f).det = (Matrix.of fun b a => X.ι (v a (f b) / f b)).det := by
      rw [RingHom.map_det, ← Matrix.det_transpose]
      congr 1
    rw [hι]
    exact hdetImpl (Fin r) _
  have hTailInProof_3 : ∀ᶠ i in 𝒮.U, ∀ f ∈ P, ∀ a : Fin r, ∀ g ∈ Φ',
      𝒮.𝔸.val i (X.ι (evalIdentity_3 v f a g) * X.ι (matrixInProof_224 v f).det) =
        𝒮.𝔸.val i (X.ι (evalIdentity_3 v f a g)) * 𝒮.𝔸.val i (X.ι (matrixInProof_224 v f).det) ∧
      𝒮.𝔸.val i (X.ι g * X.ι (matrixInProof_224 v (Function.update f a g)).det) =
        𝒮.𝔸.val i (X.ι g) * 𝒮.𝔸.val i (X.ι (matrixInProof_224 v (Function.update f a g)).det) := by
    rw [Filter.eventually_all_finset]
    intro f _
    rw [Filter.eventually_all]
    intro a
    rw [Filter.eventually_all_finset]
    intro g _
    exact (𝒮.𝔸.val_mul _ _).and (𝒮.𝔸.val_mul _ _)
  have eyImpl : ∀ᶠ i in 𝒮.U, ∀ y ∈ Y, 𝒮.𝔸.val i (X.ι (1 + y)) = 1 + 𝒮.𝔸.val i (X.ι y) ∧
      𝒮.𝔸.val i (X.ι (1 + y⁻¹)) = 1 + (𝒮.𝔸.val i (X.ι y))⁻¹ := by
    rw [Filter.eventually_all_finset]
    intro y _
    filter_upwards [𝒮.𝔸.val_add 1 (X.ι y), 𝒮.𝔸.val_add 1 (X.ι y)⁻¹, hinv (X.ι y), 𝒮.𝔸.val_one]
      with i h1 h2 h3 h4
    simp only [map_add, map_one, map_inv₀]
    exact ⟨by rw [h1, h4], by rw [h2, h3, h4]⟩
  have eD : ∀ᶠ i in 𝒮.U, ∀ f ∈ P, ∀ a : Fin r, ∀ y ∈ Y,
      𝒮.𝔸.val i (-(X.ι y) ^ 2 * X.ι (evalIdentity_3 v f a (1 + y⁻¹))) =
        -(𝒮.𝔸.val i (X.ι y)) ^ 2 * 𝒮.𝔸.val i (X.ι (evalIdentity_3 v f a (1 + y⁻¹))) := by
    rw [Filter.eventually_all_finset]
    intro f _
    rw [Filter.eventually_all]
    intro a
    rw [Filter.eventually_all_finset]
    intro y _
    filter_upwards [𝒮.𝔸.val_mul (-(X.ι y) ^ 2) (X.ι (evalIdentity_3 v f a (1 + y⁻¹))), hneg ((X.ι y) ^ 2),
      𝒮.𝔸.val_mul (X.ι y) (X.ι y)] with i h1 h2 h3
    rw [h1, h2, sq (X.ι y), h3]
    ring
  filter_upwards [hvol, e0, hValuationIdentity_30, hMatrixIdentity_93, hTailInProof_3, eyImpl, eD] with i hvol e0 hValuationIdentity_30 hMatrixIdentity_93 hTailInProof_3 eyImpl eD
  intro w
  obtain ⟨V, hDerivBound⟩ : ∃ V, addLeCard (surjectiveIffValuation w) (mvPolynomialIffEval X Φ (arithmeticInProof_54 X v) i w) = V := ⟨_, rfl⟩
  obtain ⟨V', hMatrixDet_2⟩ : ∃ V', addLeCard (surjectiveIffValuation w) (mvPolynomialIffEval X Φ' (arithmeticInProof_54 X v) i w) = V' := ⟨_, rfl⟩
  have hV : 0 < V := hDerivBound ▸ hvol.1 w
  have mulLeAdd : ∀ (Ψ : Finset X.K) (f : Fin r → Ψ), (∀ k, X.CharZeroCondition_4 i w (f k)) →
      (Matrix.of fun b a => mvPolynomialIffEval X Ψ (arithmeticInProof_54 X v) i w (f b) a) =
        (Matrix.of fun b a => X.ι (v a (f b) / f b)).map (𝒮.𝔸.val i) := by
    intro Ψ f hf
    ext b a
    simp [mvPolynomialIffEval, hf b, arithmeticInProof_54]
  have hNeInProof : Nonempty (Fin r → Φ) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : addLeCard (surjectiveIffValuation w) (mvPolynomialIffEval X Φ (arithmeticInProof_54 X v) i w) = 0 := Real.iSup_of_isEmpty _
    rw [hDerivBound] at h0
    linarith
  obtain ⟨pairIdentity, rEqZero⟩ := exists_eq_ciSup_of_finite
    (f := fun f : Fin r → Φ => surjectiveIffValuation w (Matrix.of fun b a => mvPolynomialIffEval X Φ (arithmeticInProof_54 X v) i w (f b) a).det)
  have hValueEqZero_26 : surjectiveIffValuation w (Matrix.of fun b a => mvPolynomialIffEval X Φ (arithmeticInProof_54 X v) i w (pairIdentity b) a).det = V := by
    rw [← hDerivBound]; exact rEqZero
  have hPairIdentityEqBy : ∀ k, X.CharZeroCondition_4 i w (pairIdentity k) := by
    intro k
    by_contra hk
    have h0 : (Matrix.of fun b a => mvPolynomialIffEval X Φ (arithmeticInProof_54 X v) i w (pairIdentity b) a).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero k fun a => by simp [mvPolynomialIffEval, hk]
    rw [h0, map_zero] at hValueEqZero_26
    linarith
  let subfieldInProof_4 : Fin r → X.K := fun k => pairIdentity k
  have hPairIdentityEqMemFilter : subfieldInProof_4 ∈ P := Fintype.mem_piFinset.2 fun k => (pairIdentity k).2
  have hSubfieldEqMemPiFinset : subfieldInProof_4 ∈ P' := Fintype.mem_piFinset.2 fun k => hsub (pairIdentity k).2
  have hdet0 : surjectiveIffValuation w (𝒮.𝔸.val i (X.ι (matrixInProof_224 v subfieldInProof_4).det)) = V := by
    rw [hMatrixIdentity_93 subfieldInProof_4 hSubfieldEqMemPiFinset, ← hValueEqZero_26, mulLeAdd Φ pairIdentity hPairIdentityEqBy]
  have hdetne : (matrixInProof_224 v subfieldInProof_4).det ≠ 0 := by
    intro h
    rw [h, map_zero, e0, map_zero] at hdet0
    linarith
  have hle : ∀ f ∈ P', (∀ k, X.CharZeroCondition_4 i w (f k)) → surjectiveIffValuation w (𝒮.𝔸.val i (X.ι (matrixInProof_224 v f).det)) ≤ V' := by
    intro f hf hfaImpl
    have hfkImpl : ∀ k, f k ∈ Φ' := Fintype.mem_piFinset.1 hf
    let f' : Fin r → Φ' := fun k => ⟨f k, hfkImpl k⟩
    rw [hMatrixIdentity_93 f hf, ← mulLeAdd Φ' f' hfaImpl, ← hMatrixDet_2]
    exact le_ciSup (f := fun f : Fin r → Φ' => surjectiveIffValuation w (Matrix.of fun b a => mvPolynomialIffEval X Φ' (arithmeticInProof_54 X v) i w (f b) a).det)
      (Set.finite_range _).bddAbove f'
  have hVV : V ≤ V' := by
    rw [← hdet0]; exact hle subfieldInProof_4 hSubfieldEqMemPiFinset hPairIdentityEqBy
  refine ⟨subfieldInProof_4, fun k => ⟨(pairIdentity k).2, hPairIdentityEqBy k⟩, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdetne), ?_⟩
  intro x hx hx1 a
  have hkeyImpl : ∀ b : Fin r, ∀ g ∈ Φ', X.CharZeroCondition_4 i w g →
      surjectiveIffValuation w (𝒮.𝔸.val i (X.ι (evalIdentity_3 v subfieldInProof_4 b g))) * V ≤ surjectiveIffValuation w (𝒮.𝔸.val i (X.ι g)) * V' := by
    intro b g hg hga
    have hidImpl := congrArg (fun z => surjectiveIffValuation w (𝒮.𝔸.val i (X.ι z))) (evalIdentityEqMatrix v subfieldInProof_4 hdetne b (hHDistinct g hg))
    simp only [map_mul] at hidImpl
    rw [(hTailInProof_3 subfieldInProof_4 hPairIdentityEqMemFilter b g hg).1, (hTailInProof_3 subfieldInProof_4 hPairIdentityEqMemFilter b g hg).2, map_mul, map_mul, hdet0] at hidImpl
    have hupImpl : Function.update subfieldInProof_4 b g ∈ P' := Fintype.mem_piFinset.2 fun k => by
      by_cases hk : k = b
      · subst hk; simpa using hg
      · simpa [Function.update_apply, hk] using hsub (pairIdentity k).2
    have hLeRflIdentity_11 : ∀ k, X.CharZeroCondition_4 i w (Function.update subfieldInProof_4 b g k) := by
      intro k
      by_cases hk : k = b
      · subst hk; simpa using hga
      · simpa [Function.update_apply, hk] using hPairIdentityEqBy k
    rw [hidImpl]
    exact mul_le_mul_of_nonneg_left (hle _ hupImpl hLeRflIdentity_11) ((surjectiveIffValuation w).nonneg _)
  have hstepImpl : ∀ j < m, ∀ (a : Fin j → Fin r) (b : Fin r),
      surjectiveIffValuation w (𝒮.𝔸.val i (X.ι (evalIdentity_3 v subfieldInProof_4 b (matrixNeNatAbs (evalIdentity_3 v subfieldInProof_4 ∘ a) x)))) ≤
        V' / V * max 1 (surjectiveIffValuation w (𝒮.𝔸.val i (X.ι (matrixNeNatAbs (evalIdentity_3 v subfieldInProof_4 ∘ a) x)))) ^ 2 := by
    intro j hj a b
    have hYEqSingle := hEvalIdentityIdentity_4 subfieldInProof_4 hPairIdentityEqMemFilter j hj a x hx
    have hy3Impl : matrixNeNatAbs (evalIdentity_3 v subfieldInProof_4 ∘ a) x ≠ 0 → 𝒮.𝔸.val i (X.ι (evalIdentity_3 v subfieldInProof_4 b (matrixNeNatAbs (evalIdentity_3 v subfieldInProof_4 ∘ a) x))) =
        -(𝒮.𝔸.val i (X.ι (matrixNeNatAbs (evalIdentity_3 v subfieldInProof_4 ∘ a) x))) ^ 2 *
          𝒮.𝔸.val i (X.ι (evalIdentity_3 v subfieldInProof_4 b (1 + (matrixNeNatAbs (evalIdentity_3 v subfieldInProof_4 ∘ a) x)⁻¹))) := by
      intro hy0
      have hK : evalIdentity_3 v subfieldInProof_4 b (matrixNeNatAbs (evalIdentity_3 v subfieldInProof_4 ∘ a) x) = -(matrixNeNatAbs (evalIdentity_3 v subfieldInProof_4 ∘ a) x) ^ 2 *
          evalIdentity_3 v subfieldInProof_4 b (1 + (matrixNeNatAbs (evalIdentity_3 v subfieldInProof_4 ∘ a) x)⁻¹) := by
        rw [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_inv, smul_eq_mul]
        field_simp
      rw [hK, map_mul, map_neg, map_pow, eD subfieldInProof_4 hPairIdentityEqMemFilter b _ hYEqSingle]
    have h := mulLeMax_9 X maximalIdealEqLog i w Φ' (evalIdentity_3 v subfieldInProof_4 b) V V' (hV.le.trans hVV) (hkeyImpl b) _ (hAevalIdentity_47 _ hYEqSingle) e0 hValuationIdentity_30
      (eyImpl _ hYEqSingle).1 (eyImpl _ hYEqSingle).2 hy3Impl
    rw [div_mul_eq_mul_div, le_div_iff₀ hV]
    linarith
  have he : 1 ≤ V' / V := by rw [le_div_iff₀ hV, one_mul]; exact hVV
  have hx1Impl : surjectiveIffValuation w (𝒮.𝔸.val i (X.ι x)) ≤ 1 := by rw [maximalIdealEqLog.1]; exact hx1
  have hch := mulLePow_75 (evalIdentity_3 v subfieldInProof_4) (fun z => surjectiveIffValuation w (𝒮.𝔸.val i (X.ι z))) (fun z => (surjectiveIffValuation w).nonneg _) he
    hx1Impl hstepImpl m le_rfl a
  rw [hDerivBound, hMatrixDet_2, ← maximalIdealEqLog.1]
  change surjectiveIffValuation w (𝒮.𝔸.val i (X.ι (matrixNeNatAbs (evalIdentity_3 v subfieldInProof_4 ∘ a) x))) * V ^ 2 ^ m ≤ V' ^ 2 ^ m
  have hA := (surjectiveIffValuation w).nonneg (𝒮.𝔸.val i (X.ι (matrixNeNatAbs (evalIdentity_3 v subfieldInProof_4 ∘ a) x)))
  have h1 : surjectiveIffValuation w (𝒮.𝔸.val i (X.ι (matrixNeNatAbs (evalIdentity_3 v subfieldInProof_4 ∘ a) x))) ≤ (V' / V) ^ 2 ^ m :=
    le_trans (le_mul_of_one_le_right hA he) hch
  calc surjectiveIffValuation w (𝒮.𝔸.val i (X.ι (matrixNeNatAbs (evalIdentity_3 v subfieldInProof_4 ∘ a) x))) * V ^ 2 ^ m
      ≤ (V' / V) ^ 2 ^ m * V ^ 2 ^ m := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = V' ^ 2 ^ m := by rw [div_pow, div_mul_cancel₀ _ (by positivity)]

end Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData.ValuationConditionCondition
