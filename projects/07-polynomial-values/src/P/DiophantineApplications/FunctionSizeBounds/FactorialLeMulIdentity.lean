module
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition4
import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum

@[expose] public section

noncomputable section
namespace Corollaries.Curves.InvertibleNatDegreeMulLeTheory
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData

variable {F : Type} [Field F] [NumberField F]

theorem sumLeCard_38 {ι : Type*} (s : Finset ι) (g : ι → F) :
    ht (∑ i ∈ s, g i) ≤ ∑ i ∈ s, ht (g i) + s.card * Real.log 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have := addLeLog_2 (g a) (∑ i ∈ s, g i)
    push_cast
    linarith

theorem prodLeSum_13 {ι : Type*} (s : Finset ι) (g : ι → F) :
    ht (∏ i ∈ s, g i) ≤ ∑ i ∈ s, ht (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have := mulLeAdd_2 (g a) (∏ i ∈ s, g i)
    linarith

theorem detLeCard_8 {r : ℕ} (X : Matrix (Fin r) (Fin r) F) {C : ℝ}
    (hX : ∀ i j, ht (X i j) ≤ C) : ht X.det ≤ r.factorial * (r * C + Real.log 2) := by
  rw [Matrix.det_apply]
  refine (sumLeCard_38 _ _).trans ?_
  have htermImpl : ∀ σ : Equiv.Perm (Fin r), ht (Equiv.Perm.sign σ • ∏ i, X (σ i) i) ≤ r * C := by
    intro σ
    have hsmulImpl : ht (Equiv.Perm.sign σ • ∏ i, X (σ i) i) = ht (∏ i, X (σ i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsmulImpl]
    refine (prodLeSum_13 _ _).trans ?_
    calc ∑ i, ht (X (σ i) i) ≤ ∑ _i : Fin r, C := Finset.sum_le_sum fun i _ => hX _ _
      _ = r * C := by simp
  calc ∑ σ, ht (Equiv.Perm.sign σ • ∏ i, X (σ i) i) +
        ((Finset.univ : Finset (Equiv.Perm (Fin r))).card : ℝ) * Real.log 2
      ≤ ∑ _σ : Equiv.Perm (Fin r), ((r : ℝ) * C) +
        ((Finset.univ : Finset (Equiv.Perm (Fin r))).card : ℝ) * Real.log 2 := by
        gcongr with σ; exact htermImpl σ
    _ = r.factorial * (r * C + Real.log 2) := by
        simp [Finset.card_univ, Fintype.card_perm]; ring

theorem submoduleLeCard_3 {ρ κ : Type} [Fintype κ] (M : Matrix ρ κ F) (C : ℝ)
    (hC : 0 ≤ C) (hM : ∀ a b, ht (M a b) ≤ C) :
    ∃ v : κ → κ → F, (∀ k, M.mulVec (v k) = 0) ∧
      (∀ x, M.mulVec x = 0 → x ∈ Submodule.span F (Set.range v)) ∧
      ∀ k l, ht (v k l) ≤ (Fintype.card κ).factorial * (Fintype.card κ * C + 1) := by
  classical
  set N := Fintype.card κ with hN
  let S : ℕ → Prop := fun r => ∃ (f : Fin r → ρ) (c : Fin r → κ), (M.submatrix f c).det ≠ 0
  have hinj : ∀ {r : ℕ} (f : Fin r → ρ) (c : Fin r → κ), (M.submatrix f c).det ≠ 0 →
      Function.Injective c := by
    intro r f c h i j hij
    by_contra hNeInProof
    exact h (Matrix.det_zero_of_column_eq hNeInProof (fun k => by simp [Matrix.submatrix_apply, hij]))
  have hSLeMul : ∀ r, S r → r ≤ N := by
    rintro r ⟨f, c, h⟩
    simpa using Fintype.card_le_of_injective c (hinj f c h)
  have hS0 : S 0 := ⟨Fin.elim0, Fin.elim0, by simp⟩
  set r := Nat.findGreatest S N with hr
  have hMatrixZModEqZMod : S r := Nat.findGreatest_spec (P := S) (Nat.zero_le N) hS0
  have hmax : ¬ S (r + 1) := by
    intro h
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self r) (hSLeMul _ h) h
  have hrN : r ≤ N := hSLeMul r hMatrixZModEqZMod
  obtain ⟨f, c, hΔ⟩ := hMatrixZModEqZMod
  have hc := hinj f c hΔ
  set A := M.submatrix f c with hA
  set Δ := A.det with hPeriodPairIdentity_2
  let u : κ → Fin r → F := fun k => A.cramer (fun i => M (f i) k)
  let v : κ → κ → F := fun k => if k ∈ Set.range c then 0 else
      Δ • (Pi.single k (1 : F) : κ → F) - ∑ i, u k i • (Pi.single (c i) (1 : F) : κ → F)
  have hdetImpl : ∀ X : Matrix (Fin r) (Fin r) F, (∀ i j, ht (X i j) ≤ C) →
      ht X.det ≤ N.factorial * (N * C + 1) := by
    intro X hX
    refine (detLeCard_8 X hX).trans ?_
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    have hf : (r.factorial : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_le hrN
    have hr' : (r : ℝ) ≤ N := by exact_mod_cast hrN
    have : (r : ℝ) * C + Real.log 2 ≤ N * C + 1 := by nlinarith
    have h0 : 0 ≤ (r : ℝ) * C + Real.log 2 := by
      have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); positivity
    calc (r.factorial : ℝ) * (r * C + Real.log 2) ≤ N.factorial * (r * C + Real.log 2) :=
          mul_le_mul_of_nonneg_right hf h0
      _ ≤ N.factorial * (N * C + 1) := mul_le_mul_of_nonneg_left this (by positivity)
  have hu : ∀ k i, ht (u k i) ≤ N.factorial * (N * C + 1) := by
    intro k i
    simp only [u, Matrix.cramer_apply]
    refine hdetImpl _ fun a b => ?_
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact hM _ _
    · exact hM _ _
  have hZInProof : ∀ k, k ∉ Set.range c → ∀ a,
      M.mulVec (v k) a = Δ * M a k - ∑ i, u k i * M a (c i) := by
    intro k hk a
    simp only [v]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hk)]
    simp [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sum, mul_comm]
  have hkerImpl : ∀ k, M.mulVec (v k) = 0 := by
    intro k
    by_cases hk : k ∈ Set.range c
    · simp only [v]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hk), Matrix.mulVec_zero]
    funext a
    rw [hZInProof k hk a, Pi.zero_apply]
    have : Invertible A := A.invertibleOfIsUnitDet (IsUnit.mk0 _ hΔ)
    let e : Fin (r + 1) ≃ Fin r ⊕ Unit :=
      (finSuccEquiv r).trans (Equiv.optionEquivSumPUnit.{0} (Fin r))
    let mvPolynomialIffEval : Fin r ⊕ Unit → ρ := Sum.elim f fun _ => a
    let detNeZero_2 : Fin r ⊕ Unit → κ := Sum.elim c fun _ => k
    set b : Fin r → F := fun i => M (f i) k with hb
    set matrixInProof_20 : Matrix (Fin r) Unit F := Matrix.of fun i _ => b i with hMatrixBound_2
    set subgroupEquiv_3 : Matrix Unit (Fin r) F := Matrix.of fun _ j => M a (c j) with hCm
    set TrdegOverCondition : Matrix Unit Unit F := Matrix.of fun _ _ => M a k with hMaxBound_2
    have h0 : (M.submatrix (mvPolynomialIffEval ∘ e) (detNeZero_2 ∘ e)).det = 0 := by
      by_contra h
      exact hmax ⟨mvPolynomialIffEval ∘ e, detNeZero_2 ∘ e, h⟩
    have h1 : (M.submatrix (mvPolynomialIffEval ∘ e) (detNeZero_2 ∘ e)).det = (M.submatrix mvPolynomialIffEval detNeZero_2).det := by
      rw [← Matrix.submatrix_submatrix, Matrix.det_submatrix_equiv_self]
    have h2 : M.submatrix mvPolynomialIffEval detNeZero_2 = Matrix.fromBlocks A matrixInProof_20 subgroupEquiv_3 TrdegOverCondition := by
      ext (i | i) (j | j) <;> rfl
    have h3 : (TrdegOverCondition - subgroupEquiv_3 * ⅟A * matrixInProof_20).det = (TrdegOverCondition - subgroupEquiv_3 * ⅟A * matrixInProof_20) () () :=
      Matrix.det_unique _
    have hinv : A⁻¹.mulVec b = Δ⁻¹ • u k := by
      have hu' : u k = A.adjugate.mulVec b := Matrix.cramer_eq_adjugate_mulVec A b
      rw [hu', Matrix.inv_def, Ring.inverse_eq_inv']
      funext i
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc, hPeriodPairIdentity_2]
    have h4 : (TrdegOverCondition - subgroupEquiv_3 * ⅟A * matrixInProof_20) () () =
        M a k - ∑ i, M a (c i) * (A⁻¹.mulVec b) i := by
      rw [Matrix.invOf_eq_nonsing_inv]
      simp only [Matrix.sub_apply, Matrix.mul_apply, hMaxBound_2, hCm, hMatrixBound_2, Matrix.of_apply,
        Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    rw [h1, h2, Matrix.det_fromBlocks₁₁, h3, h4, hinv] at h0
    have h5 : Δ * (M a k - ∑ i, M a (c i) * (Δ⁻¹ • u k) i) =
        Δ * M a k - ∑ i, u k i * M a (c i) := by
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
    rw [← h5]
    exact h0
  refine ⟨v, hkerImpl, ?_, ?_⟩
  ·
    intro x hx
    have hvx : ∀ l, l ∉ Set.range c → (∑ k, (x k / Δ) • v k) l = x l := by
      intro l hl
      have hs : ∀ i, (Pi.single (c i) (1 : F) : κ → F) l = 0 := fun i =>
        Pi.single_eq_of_ne (fun h => hl ⟨i, h.symm⟩) _
      rw [Finset.sum_apply, Finset.sum_eq_single l]
      · simp only [v]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hl)]
        simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul, hs,
          Pi.single_eq_same, mul_zero, Finset.sum_const_zero, sub_zero, mul_one]
        field_simp
      · intro k _ existsDenCast
        by_cases hk : k ∈ Set.range c
        · simp only [v]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hk)]
          simp
        · simp only [v]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hk)]
          simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul, hs,
            Pi.single_eq_of_ne (Ne.symm existsDenCast), mul_zero, Finset.sum_const_zero, sub_zero]
      · simp
    set w := x - ∑ k, (x k / Δ) • v k with hw
    have hInlIdentity_3 : M.mulVec w = 0 := by
      rw [hw, Matrix.mulVec_sub, Matrix.mulVec_sum, hx]
      simp [Matrix.mulVec_smul, hkerImpl]
    have hRange : ∀ l, l ∉ Set.range c → w l = 0 := fun l hl => by
      simp only [hw, Pi.sub_apply, hvx l hl, sub_self]
    have hwc : (fun i => w (c i)) = 0 := by
      apply Matrix.eq_zero_of_mulVec_eq_zero hΔ
      funext i'
      have h := congrFun hInlIdentity_3 (f i')
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h ⊢
      simp only [hA, Matrix.submatrix_apply]
      rw [← h, ← Finset.sum_image (s := Finset.univ) (g := c)
        (f := fun l => M (f i') l * w l) (fun i _ j _ hij => hc hij)]
      refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_
      rw [hRange l fun ⟨i, hi⟩ => hl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩), mul_zero]
    have hw0 : w = 0 := by
      funext l
      by_cases hl : l ∈ Set.range c
      · obtain ⟨i, rfl⟩ := hl; exact congrFun hwc i
      · exact hRange l hl
    have hxe : x = ∑ k, (x k / Δ) • v k := sub_eq_zero.mp hw0
    rw [hxe]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  ·
    intro k l
    by_cases hk : k ∈ Set.range c
    · simp only [v]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hk), Pi.zero_apply, valueEqZero_19]
      positivity
    simp only [v]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hk)]
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    by_cases hlk : l = k
    · subst hlk
      have : ∀ i, (Pi.single (c i) (1 : F) : κ → F) l = 0 := fun i =>
        Pi.single_eq_of_ne (fun h => hk ⟨i, h.symm⟩) _
      simp only [this, mul_zero, Finset.sum_const_zero, sub_zero, Pi.single_eq_same, mul_one]
      exact hdetImpl A fun i j => hM _ _
    · rw [Pi.single_eq_of_ne hlk, mul_zero, zero_sub, unfoldLogHeightEq_2]
      by_cases hl : l ∈ Set.range c
      · obtain ⟨i₀, rfl⟩ := hl
        rw [Finset.sum_eq_single i₀]
        · simp only [Pi.single_eq_same, mul_one]; exact hu k i₀
        · intro i _ hi
          rw [Pi.single_eq_of_ne (fun h => hi (hc h.symm)), mul_zero]
        · simp
      · have : ∀ i, (Pi.single (c i) (1 : F) : κ → F) l = 0 := fun i =>
          Pi.single_eq_of_ne (fun h => hl ⟨i, h.symm⟩) _
        simp only [this, mul_zero, Finset.sum_const_zero, valueEqZero_19]; positivity

theorem abcStatementLeLog_2 {ι : Type} (s : Finset ι) (f : ι → F) :
    ht (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ht (f i) + s.card * Real.log 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have := Corollaries.addLeLog_2 (f a) (∑ i ∈ s, f i)
    push_cast
    linarith

theorem coeffLeAdd_3 {p q : F[X]} {D : ℕ} {C₁ C₂ : ℝ} (hp : p.natDegree ≤ D)
    (hC₁ : ∀ j, ht (p.coeff j) ≤ C₁) (hC₂ : ∀ j, ht (q.coeff j) ≤ C₂)
    (hValueNonneg_73 : 0 ≤ C₂) (m : ℕ) : ht ((p * q).coeff m) ≤ (D + 1) * (C₁ + C₂ + 1) := by
  have hsum : (p * q).coeff m = ∑ i ∈ Finset.range (D + 1),
      p.coeff i * (if i ≤ m then q.coeff (m - i) else 0) := by
    conv_lhs => rw [p.as_sum_range' (D + 1) (Nat.lt_succ_of_le hp)]
    simp_rw [← C_mul_X_pow_eq_monomial]
    rw [Finset.sum_mul, finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  rw [hsum]
  refine (abcStatementLeLog_2 _ _).trans ?_
  have htermImpl : ∀ i ∈ Finset.range (D + 1),
      ht (p.coeff i * (if i ≤ m then q.coeff (m - i) else 0)) ≤ C₁ + C₂ := by
    intro i _
    refine (Corollaries.mulLeAdd_2 _ _).trans (add_le_add (hC₁ i) ?_)
    split_ifs
    · exact hC₂ _
    · simpa using hValueNonneg_73
  have differentiableOnEqExp : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h1 := Finset.sum_le_sum htermImpl
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  rw [Finset.card_range]
  push_cast at h1 ⊢
  nlinarith

theorem coeffLeH_2 {P : F[X][X]} {H : ℝ} (coeffInProof_61 : height P ≤ H)
    (hH : 0 ≤ H) (i j : ℕ) : ht ((P.coeff i).coeff j) ≤ H := by
  classical
  by_cases hi : i ∈ P.support
  · by_cases hj : j ∈ (P.coeff i).support
    · refine le_trans ?_ coeffInProof_61
      unfold height
      calc ht ((P.coeff i).coeff j) ≤ ∑ j' ∈ (P.coeff i).support, ht ((P.coeff i).coeff j') :=
            Finset.single_le_sum (f := fun j' => ht ((P.coeff i).coeff j'))
              (fun _ _ => Corollaries.valueNonneg_2 _) hj
        _ ≤ _ := Finset.single_le_sum
              (f := fun i' => ∑ j' ∈ (P.coeff i').support, ht ((P.coeff i').coeff j'))
              (fun _ _ => Finset.sum_nonneg fun _ _ => Corollaries.valueNonneg_2 _) hi
    · rw [Polynomial.notMem_support_iff.mp hj, Corollaries.valueEqZero_19]
      exact hH
  · rw [Polynomial.notMem_support_iff.mp hi, Polynomial.coeff_zero, Corollaries.valueEqZero_19]
    exact hH

theorem coeffIdentity_319 {P : F[X][X]} (hP : P.Monic) {g : ℕ} {H : ℝ}
    (boundedDegree_141 : DegreeLe P g) (coeffInProof_61 : ∀ i j, ht ((P.coeff i).coeff j) ≤ H) (hH : 0 ≤ H) (k : ℕ) :
    ∀ (D : ℕ) (C : ℝ) (A : F[X][X]), (∀ j, P.natDegree + k ≤ j → A.coeff j = 0) →
      (∀ j, (A.coeff j).natDegree ≤ D) → (∀ i j, ht ((A.coeff i).coeff j) ≤ C) → 0 ≤ C →
      ∃ Q R : F[X][X], A = P * Q + R ∧ (∀ j, P.natDegree ≤ j → R.coeff j = 0) ∧
        (∀ j, (R.coeff j).natDegree ≤ D + k * g) ∧
        ∀ i j, ht ((R.coeff i).coeff j) ≤ ((D + k * g + 2 : ℕ) : ℝ) ^ k * (C + k * (H + 1)) := by
  induction k with
  | zero =>
    intro D C A hA hD hC _
    refine ⟨0, A, by simp, fun j hj => hA j (by simpa using hj), fun j => by simpa using hD j,
      fun i j => by simpa using hC i j⟩
  | succ k ih =>
    intro D C A hA hD hC hC0Impl
    set n := P.natDegree
    set c := A.coeff (n + k)
    set A' := A - Polynomial.C c * X ^ k * P with hA'
    have hcoeff : ∀ j, A'.coeff j = A.coeff j - c * (if k ≤ j then P.coeff (j - k) else 0) := by
      intro j
      rw [hA', coeff_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    have hMatrixNeHA_2 : ∀ j, n + k ≤ j → A'.coeff j = 0 := by
      intro j hj
      rw [hcoeff]
      simp only [show k ≤ j by omega, ↓reduceIte]
      rcases hj.lt_or_eq with hj | hj
      · rw [hA j (by omega), coeff_eq_zero_of_natDegree_lt (by omega : n < j - k)]
        simp
      · subst hj
        rw [show n + k - k = n by omega, hP.coeff_natDegree, mul_one]
        exact sub_self _
    have hz : ∀ j i, ht ((if k ≤ j then P.coeff (j - k) else 0).coeff i) ≤ H := by
      intro j i
      split_ifs
      · exact coeffInProof_61 _ _
      · simpa using hH
    have hzDImpl : ∀ j, (if k ≤ j then P.coeff (j - k) else (0 : F[X])).natDegree ≤ g := by
      intro j
      split_ifs
      · exact boundedDegree_141.2 _
      · simp
    have hComputableGt : c.natDegree ≤ D := hD _
    have hD' : ∀ j, (A'.coeff j).natDegree ≤ D + g := by
      intro j
      rw [hcoeff]
      refine (natDegree_sub_le _ _).trans (max_le ((hD j).trans (by omega)) ?_)
      exact natDegree_mul_le.trans (add_le_add hComputableGt (hzDImpl j))
    have differentiableOnEqExp : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    have hC' : ∀ i j, ht ((A'.coeff i).coeff j) ≤ (D + 2) * (C + H + 1) := by
      intro i j
      rw [hcoeff, coeff_sub]
      refine (Corollaries.subLeLog _ _).trans ?_
      have h1 := hC i j
      have h2 := coeffLeAdd_3 (p := c) hComputableGt (fun j => hC _ j) (hz i) hH j
      nlinarith
    obtain ⟨Q, R, hQR, hR0Impl, hRD, injectiveAlgebraMap_27⟩ :=
      ih (D + g) ((D + 2) * (C + H + 1)) A' hMatrixNeHA_2 hD' hC' (by positivity)
    refine ⟨Q + Polynomial.C c * X ^ k, R, ?_, hR0Impl, fun j => (hRD j).trans (le_of_eq (by ring)),
      fun i j => (injectiveAlgebraMap_27 i j).trans ?_⟩
    · have : A = A' + Polynomial.C c * X ^ k * P := (sub_add_cancel A _).symm
      rw [this, hQR]
      ring
    · have hX : D + g + k * g + 2 = D + (k + 1) * g + 2 := by ring
      rw [hX]
      set Y : ℝ := ((D + (k + 1) * g + 2 : ℕ) : ℝ)
      have hOneIdentity_12 : (D : ℝ) + 2 ≤ Y := by
        simp only [Y]
        push_cast
        nlinarith [(Nat.cast_nonneg (k + 1 : ℕ) : (0 : ℝ) ≤ _), (Nat.cast_nonneg g : (0 : ℝ) ≤ _)]
      have hHahnSeriesIdentity : (1 : ℝ) ≤ Y := by
        have : (0 : ℝ) ≤ D := Nat.cast_nonneg _
        linarith
      have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have hinImpl : (D + 2) * (C + H + 1) + k * (H + 1) ≤ Y * (C + ((k + 1 : ℕ) : ℝ) * (H + 1)) := by
        push_cast
        have h1 : (D + 2) * (C + H + 1) ≤ Y * (C + H + 1) :=
          mul_le_mul_of_nonneg_right hOneIdentity_12 (by positivity)
        have h2 : (k : ℝ) * (H + 1) ≤ Y * (k * (H + 1)) := by
          have : 0 ≤ (k : ℝ) * (H + 1) := by positivity
          nlinarith
        nlinarith
      calc Y ^ k * ((D + 2) * (C + H + 1) + k * (H + 1))
          ≤ Y ^ k * (Y * (C + ((k + 1 : ℕ) : ℝ) * (H + 1))) :=
            mul_le_mul_of_nonneg_left hinImpl (by positivity)
        _ = Y ^ (k + 1) * (C + ((k + 1 : ℕ) : ℝ) * (H + 1)) := by ring

theorem qEqNatDegree {P A : F[X][X]} (hP : P.Monic) {g : ℕ} {H C : ℝ} (boundedDegree_141 : DegreeLe P g)
    (coeffInProof_61 : height P ≤ H) (hFactorialBound : DegreeLe A g) (hAC : ∀ i j, ht ((A.coeff i).coeff j) ≤ C)
    (hH : 0 ≤ H) (hC : 0 ≤ C) :
    ∃ Q R : F[X][X], A = P * Q + R ∧ (∀ j, P.natDegree ≤ j → R.coeff j = 0) ∧
      (∀ j, (R.coeff j).natDegree ≤ (g + 1) ^ 2) ∧
      ∀ i j, ht ((R.coeff i).coeff j) ≤ (g + 2) ^ (4 * (g + 2) ^ 2) * (1 + H + C) := by
  obtain ⟨Q, R, hQR, hR0Impl, hRD, injectiveAlgebraMap_27⟩ := coeffIdentity_319 hP boundedDegree_141
    (coeffLeH_2 coeffInProof_61 hH) hH (g + 1) g C A
    (fun j hj => coeff_eq_zero_of_natDegree_lt (by have := hFactorialBound.1; omega)) hFactorialBound.2 hAC hC
  refine ⟨Q, R, hQR, hR0Impl, fun j => (hRD j).trans (by nlinarith), fun i j => (injectiveAlgebraMap_27 i j).trans ?_⟩
  set Y : ℝ := (g : ℝ) + 2
  have hHahnSeriesIdentity : (1 : ℝ) ≤ Y := by
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg _
    simp only [Y]
    linarith
  have hb : ((g + (g + 1) * g + 2 : ℕ) : ℝ) ≤ Y ^ 2 := by
    simp only [Y]
    push_cast
    nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ _)]
  have hb0Impl : (0 : ℝ) ≤ ((g + (g + 1) * g + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : ((g + (g + 1) * g + 2 : ℕ) : ℝ) ^ (g + 1) ≤ Y ^ (2 * (g + 1)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ hb0Impl hb _
  have h2 : C + ((g + 1 : ℕ) : ℝ) * (H + 1) ≤ Y * (1 + H + C) := by
    simp only [Y]
    push_cast
    nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ _)]
  have h3 : Y ^ (2 * (g + 1) + 1) ≤ Y ^ (4 * (g + 2) ^ 2) :=
    pow_le_pow_right₀ hHahnSeriesIdentity (by nlinarith)
  have hpos : 0 ≤ C + ((g + 1 : ℕ) : ℝ) * (H + 1) := by positivity
  calc ((g + (g + 1) * g + 2 : ℕ) : ℝ) ^ (g + 1) * (C + ((g + 1 : ℕ) : ℝ) * (H + 1))
      ≤ Y ^ (2 * (g + 1)) * (Y * (1 + H + C)) :=
        mul_le_mul h1 h2 hpos (by positivity)
    _ = Y ^ (2 * (g + 1) + 1) * (1 + H + C) := by ring
    _ ≤ Y ^ (4 * (g + 2) ^ 2) * (1 + H + C) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (1 + H + C) := rfl

theorem sumLeLog_3 {α : Type} (s : Finset α) (a : α → F) :
    ht (∑ i ∈ s, a i) ≤ ∑ i ∈ s, ht (a i) + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have := addLeLog_2 (a i) (∑ j ∈ s, a j)
    push_cast
    linarith

theorem infinitePlaceEqFinrank_3 {ι : Type} (s : Finset ι) (B : ι → F[X]) {g : ℕ} {H : ℝ}
    (hH : 0 ≤ H) (hdegImpl : ∀ i, (B i).natDegree ≤ g) (hFinrankIdentity : ∀ i j, ht ((B i).coeff j) ≤ H) :
    (∏ i ∈ s, B i).natDegree ≤ s.card * g ∧
      ∀ m, ht ((∏ i ∈ s, B i).coeff m) ≤ ((g : ℝ) + 2) ^ (s.card + 1) * (H + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun m => ?_⟩
    simp only [Finset.prod_empty, coeff_one]
    split_ifs
    · rw [singleIdentity_7]; positivity
    · rw [valueEqZero_19]; positivity
  | insert i s hi ih =>
    obtain ⟨succInProof_14, hIteEqRightOfEqFalse_2⟩ := ih
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    refine ⟨?_, fun m => ?_⟩
    · calc _ ≤ (B i).natDegree + (∏ j ∈ s, B j).natDegree := natDegree_mul_le
        _ ≤ (s.card + 1) * g := by nlinarith [hdegImpl i]
    · have h1 := coeffLeAdd_3 (D := g) (hdegImpl i) (hFinrankIdentity i) hIteEqRightOfEqFalse_2 (by positivity) m
      set X : ℝ := ((g : ℝ) + 2) ^ (s.card + 1)
      have hX : (g : ℝ) + 2 ≤ X := le_self_pow₀ (by linarith) (by omega)
      have hp : ((g : ℝ) + 2) ^ (s.card + 1 + 1) = ((g : ℝ) + 2) * X := by rw [pow_succ]; ring
      rw [hp]
      calc _ ≤ ((g : ℝ) + 1) * (H + X * (H + 1) + 1) := by exact_mod_cast h1
        _ ≤ _ := by nlinarith

theorem factorialLeMulIdentity {N mulIdentity : ℕ} {C0 H : ℝ} (hN : N ≤ mulIdentity) (hC0Impl : 0 ≤ C0) (hH : 0 ≤ H) :
    (N : ℝ) * (C0 * (1 + H) + N.factorial * (N * (C0 * (1 + H)) + 1)) + N ≤
      mulIdentity * (C0 + mulIdentity.factorial * (mulIdentity * C0 + 1) + 1) * (1 + H) := by
  have hLogBound : (N : ℝ) ≤ mulIdentity := by exact_mod_cast hN
  have hf : (N.factorial : ℝ) ≤ mulIdentity.factorial := by exact_mod_cast Nat.factorial_le hN
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have rEqZero : (0 : ℝ) ≤ N.factorial := Nat.cast_nonneg _
  have h1 : (N.factorial : ℝ) * (N * (C0 * (1 + H)) + 1) ≤
      N.factorial * (N * C0 + 1) * (1 + H) := by
    have : (N : ℝ) * (C0 * (1 + H)) + 1 ≤ (N * C0 + 1) * (1 + H) := by nlinarith
    calc _ ≤ (N.factorial : ℝ) * ((N * C0 + 1) * (1 + H)) := mul_le_mul_of_nonneg_left this rEqZero
      _ = _ := by ring
  have h2 : (N : ℝ) * (C0 * (1 + H) + N.factorial * (N * (C0 * (1 + H)) + 1)) + N ≤
      N * (C0 + N.factorial * (N * C0 + 1) + 1) * (1 + H) := by
    have := mul_le_mul_of_nonneg_left h1 inlInr
    nlinarith
  refine h2.trans ?_
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  apply mul_le_mul hLogBound _ (by positivity) (by positivity)
  gcongr

end Corollaries.Curves.InvertibleNatDegreeMulLeTheory
