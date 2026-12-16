module
public import P.EffectiveHeightBounds.KappaConstants.MatrixIdentity

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace.CastLEProdNonnegTheory
open Matrix

variable {A : Type} [Field A] {n : ℕ}

def NumberFieldMatrixCondition_12 (v : AbsoluteValue A ℝ) (κ : ℕ → ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (f : ι → A) (c : ℝ), 0 ≤ c → (∀ i, v (f i) ≤ c) →
    v (∑ i, f i) ≤ κ (Fintype.card ι) * c

theorem absoluteValueSumLeGt (v : AbsoluteValue A ℝ) : NumberFieldMatrixCondition_12 v (fun m => (m : ℝ)) := by
  intro ι _ f c _ hf
  calc v (∑ i, f i) ≤ ∑ i, v (f i) := AbsoluteValue.sum_le v _ _
    _ ≤ ∑ _i : ι, c := Finset.sum_le_sum fun i _ => hf i
    _ = _ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem oneMulSumInductionGt (v : AbsoluteValue A ℝ) (hvImpl : ∀ p q : A, v (p + q) ≤ max (v p) (v q)) :
    NumberFieldMatrixCondition_12 v (fun _ => 1) := by
  intro ι _ f c hc hf
  rw [one_mul]
  exact Finset.sum_induction f (fun x => v x ≤ c)
    (fun p q hp hq => (hvImpl p q).trans (max_le hp hq)) (by simp [hc]) fun i _ => hf i

theorem equivIdentity_22 (v : AbsoluteValue A ℝ) {s : ℕ} (σ : Equiv.Perm (Fin s)) (x : A) :
    v (((Equiv.Perm.sign σ : ℤ) : A) * x) = v x := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem detLeFactorial {κ : ℕ → ℝ} {v : AbsoluteValue A ℝ} (hvImpl : NumberFieldMatrixCondition_12 v κ) {s : ℕ}
    (P : Matrix (Fin s) (Fin s) A) (α β : Fin s → ℝ) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hP : ∀ i j, v (P i j) ≤ α i * β j) :
    v P.det ≤ κ s.factorial * ((∏ i, α i) * ∏ j, β j) := by
  rw [Matrix.det_apply']
  have h := hvImpl (Equiv.Perm (Fin s))
    (fun σ => ((Equiv.Perm.sign σ : ℤ) : A) * ∏ i, P (σ i) i) ((∏ i, α i) * ∏ j, β j)
    (mul_nonneg (Finset.prod_nonneg fun i _ => hα i) (Finset.prod_nonneg fun j _ => hβ j))
    (fun σ => by
      rw [equivIdentity_22, map_prod]
      calc ∏ i, v (P (σ i) i) ≤ ∏ i, (α (σ i) * β i) :=
            Finset.prod_le_prod₀ (fun i _ => v.nonneg _) fun i _ => hP (σ i) i
        _ = (∏ i, α i) * ∏ j, β j := by
            rw [Finset.prod_mul_distrib, Equiv.prod_comp σ α])
  simpa [Fintype.card_perm, Fintype.card_fin] using h

theorem adjugateLeFactorial_2 {κ : ℕ → ℝ} {v : AbsoluteValue A ℝ} (hvImpl : NumberFieldMatrixCondition_12 v κ) {s : ℕ}
    (G : Matrix (Fin s) (Fin s) A) (α β : Fin s → ℝ) (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hG : ∀ i j, v (G i j) ≤ α i * β j) (i j : Fin s) :
    v (adjugate G i j) ≤ (κ s.factorial * ((∏ r, α r) * ∏ c, β c)) * ((β i)⁻¹ * (α j)⁻¹) := by
  classical
  rw [adjugate_apply]
  have h := detLeFactorial hvImpl (G.updateRow j (Pi.single i 1)) (Function.update α j (β i)⁻¹) β
    (fun r => by
      rcases eq_or_ne r j with rfl | hr
      · simp [(hβ i).le]
      · simp [hr, (hα r).le])
    (fun c => (hβ c).le) (fun r c => by
      rcases eq_or_ne r j with rfl | hr
      · rcases eq_or_ne c i with rfl | hc
        · simp [(hβ c).ne']
        · simp [hc]
          exact mul_nonneg (inv_nonneg.mpr (hβ i).le) (hβ c).le
      · simpa [hr] using hG r c)
  refine h.trans (le_of_eq ?_)
  rw [Finset.prod_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase,
    ← Finset.prod_erase_mul Finset.univ α (Finset.mem_univ j)]
  have hAEStronglyMeasurableIdentity := (hα j).ne'
  field_simp <;> ring

theorem matrixLeFactorial_2 {κ : ℕ → ℝ} {v : AbsoluteValue A ℝ} (hvImpl : NumberFieldMatrixCondition_12 v κ)
    (hκ : ∀ m, 0 ≤ κ m) (G : Matrix (Fin n) (Fin n) A) (α β : Fin n → ℝ) (hα : ∀ i, 0 < α i)
    (hβ : ∀ j, 0 < β j) (hG : ∀ i j, v (G i j) ≤ α i * β j) (k : ℕ) (I J : Fin (n.choose k)) :
    v (matrixInProof_120 k (adjugate G) I J) ≤
      κ k.factorial * (κ n.factorial * ((∏ r, α r) * ∏ c, β c)) ^ k *
        ((∏ a, β (cardOrderEmbOfFin n k I a))⁻¹ * (∏ b, α (cardOrderEmbOfFin n k J b))⁻¹) := by
  have hE0 : 0 ≤ κ n.factorial * ((∏ r, α r) * ∏ c, β c) :=
    mul_nonneg (hκ _) (mul_nonneg (Finset.prod_nonneg fun r _ => (hα r).le)
      (Finset.prod_nonneg fun c _ => (hβ c).le))
  have h := detLeFactorial hvImpl ((adjugate G).submatrix (cardOrderEmbOfFin n k I) (cardOrderEmbOfFin n k J))
    (fun a => (κ n.factorial * ((∏ r, α r) * ∏ c, β c)) * (β (cardOrderEmbOfFin n k I a))⁻¹)
    (fun b => (α (cardOrderEmbOfFin n k J b))⁻¹)
    (fun a => mul_nonneg hE0 (inv_nonneg.mpr (hβ _).le)) (fun b => inv_nonneg.mpr (hα _).le)
    (fun a b => by
      have := adjugateLeFactorial_2 hvImpl G α β hα hβ hG (cardOrderEmbOfFin n k I a) (cardOrderEmbOfFin n k J b)
      simp only [submatrix_apply]
      exact this.trans (le_of_eq (by ring)))
  refine h.trans (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_inv_distrib, Finset.prod_inv_distrib]
  ring

theorem matrixIdentity_549 {R : Type} [CommRing R] (k : ℕ) (c : R) (M : Matrix (Fin n) (Fin n) R) :
    matrixInProof_120 k (c • M) = c ^ k • matrixInProof_120 k M := by
  ext I J
  simp [matrixInProof_120, Matrix.submatrix_smul, Matrix.det_smul, Fintype.card_fin]

theorem detEqMatrix_5 (k : ℕ) (B X : Matrix (Fin n) (Fin n) A) :
    B.det ^ k • matrixInProof_120 k (adjugate X) = matrixInProof_120 k (adjugate (B * X)) * matrixInProof_120 k B := by
  rw [← (matrixIdentity_99 A n k (adjugate (B * X)) B).1, adjugate_mul_distrib, Matrix.mul_assoc,
    adjugate_mul, Matrix.mul_smul, Matrix.mul_one, matrixIdentity_549]

theorem matrixEqDet_6 (k : ℕ) (X : Matrix (Fin n) (Fin n) A) :
    matrixInProof_120 k X * matrixInProof_120 k (adjugate X) = X.det ^ k • (1 : Matrix _ _ A) := by
  rw [← (matrixIdentity_99 A n k X (adjugate X)).1, mul_adjugate, matrixIdentity_549,
    (matrixIdentity_99 A n k X X).2.1]

theorem matrixEqDet_23 (k : ℕ) (X : Matrix (Fin n) (Fin n) A) :
    matrixInProof_120 k (adjugate X) * matrixInProof_120 k X = X.det ^ k • (1 : Matrix _ _ A) := by
  rw [← (matrixIdentity_99 A n k (adjugate X) X).1, adjugate_mul, matrixIdentity_549,
    (matrixIdentity_99 A n k X X).2.1]

theorem yEqZero_5 {k : ℕ} {X : Matrix (Fin n) (Fin n) A} (hX : X.det ≠ 0)
    {y : Fin (n.choose k) → A} (hy : matrixInProof_120 k X *ᵥ y = 0) : y = 0 := by
  have h := congrArg (fun z => matrixInProof_120 k (adjugate X) *ᵥ z) hy
  simp only [Matrix.mulVec_mulVec, matrixEqDet_23, Matrix.mulVec_zero,
    Matrix.smul_mulVec, Matrix.one_mulVec] at h
  exact (smul_eq_zero.mp h).resolve_left (pow_ne_zero _ hX)

theorem matrixEqDim {R : ℕ} (L : Fin R → Fin n → A) (f : Fin n → Fin R) (k : ℕ)
    (ω : Fin (n.choose k) → A) (J : Fin (n.choose k)) :
    (matrixInProof_120 k (Matrix.of fun i j => L (f i) j) *ᵥ ω) J =
      dimInProof_6 L (fun a => f (cardOrderEmbOfFin n k J a)) ⬝ᵥ ω := by
  simp only [mulVec, dotProduct, matrixInProof_120, dimInProof_6, dimInProof_4]
  refine Finset.sum_congr rfl fun I _ => ?_
  congr 1
  rw [← Matrix.det_transpose]
  rfl

def explicitConstantsForm_2 (n k : ℕ) (hk : k ≤ n) : Finset (Fin n) := Finset.univ.map (Fin.castLEEmb hk)

theorem iffMemMapMemUniv {k : ℕ} {hk : k ≤ n} {i : Fin n} : i ∈ explicitConstantsForm_2 n k hk ↔ i.val < k := by
  simp only [explicitConstantsForm_2, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩
    simp
  · intro h
    exact ⟨⟨i.val, h⟩, Fin.ext (by simp)⟩

theorem cardEqK_4 {k : ℕ} (hk : k ≤ n) : (explicitConstantsForm_2 n k hk).card = k := by
  simp [explicitConstantsForm_2]

def cardInProof_38 (n k : ℕ) (hk : k ≤ n) : Fin (n.choose k) :=
  cardInProof_11 n k ⟨explicitConstantsForm_2 n k hk, cardEqK_4 hk⟩

theorem cardEqOrderEmbOfFin {k : ℕ} (s : cardInProof_27 n k) :
    cardOrderEmbOfFin n k (cardInProof_11 n k s) = s.1.orderEmbOfFin s.2 := by
  simp [cardOrderEmbOfFin]

theorem strictMonoInProof_2 {k : ℕ} (I : Fin (n.choose k)) : StrictMono (cardOrderEmbOfFin n k I) :=
  (Finset.orderEmbOfFin _ _).strictMono

theorem cardEqCastLE {k : ℕ} (hk : k ≤ n) : cardOrderEmbOfFin n k (cardInProof_38 n k hk) = Fin.castLE hk := by
  rw [cardInProof_38, cardEqOrderEmbOfFin]
  exact (Finset.orderEmbOfFin_unique _ (fun a => iffMemMapMemUniv.mpr (by simp))
    (Fin.strictMono_castLE hk)).symm

theorem injectiveInProof_58 {k : ℕ} {I J : Fin (n.choose k)} (h : cardOrderEmbOfFin n k I = cardOrderEmbOfFin n k J) :
    I = J := by
  have h1 : ((cardInProof_11 n k).symm I).1 = ((cardInProof_11 n k).symm J).1 := by
    have := congrArg Set.range h
    simp only [cardOrderEmbOfFin, Finset.range_orderEmbOfFin] at this
    exact_mod_cast this
  exact (cardInProof_11 n k).symm.injective (Subtype.ext h1)

theorem zeroLeSuccLe {k m : ℕ} {f : Fin k → Fin m} (hf : StrictMono f) (b : Fin k) :
    b.val ≤ (f b).val := by
  obtain ⟨b, hb⟩ := b
  induction b with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 : f ⟨j, by omega⟩ < f ⟨j + 1, hb⟩ := hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
    rw [Fin.lt_def] at h2
    simp only at h1 ⊢
    omega

theorem kLeSub {k : ℕ} (hk : k ≤ n) (hk1Impl : 1 ≤ k) {I : Fin (n.choose k)}
    (hI : I ≠ cardInProof_38 n k hk) : k ≤ (cardOrderEmbOfFin n k I ⟨k - 1, by omega⟩).val := by
  by_contra hlt
  push_neg at hlt
  apply hI
  apply injectiveInProof_58
  have hallImpl : ∀ a, cardOrderEmbOfFin n k I a ∈ explicitConstantsForm_2 n k hk := by
    intro a
    have hmono := (strictMonoInProof_2 I).monotone (show a ≤ ⟨k - 1, by omega⟩ from
      Fin.le_def.mpr (by simp only; omega))
    rw [Fin.le_def] at hmono
    exact iffMemMapMemUniv.mpr (by omega)
  rw [Finset.orderEmbOfFin_unique (cardEqK_4 hk) hallImpl (strictMonoInProof_2 I), cardInProof_38,
    cardEqOrderEmbOfFin]

theorem singleIdentity_54 {k : ℕ} (hk : k ≤ n) :
    dimInProof_4 (fun b : Fin k => (Pi.single (Fin.castLE hk b) (1 : A) : Fin n → A)) =
      Pi.single (cardInProof_38 n k hk) 1 := by
  funext I
  by_cases hI : I = cardInProof_38 n k hk
  · subst hI
    simp only [dimInProof_4, cardEqCastLE, Pi.single_eq_same]
    have : (Matrix.of fun a b : Fin k => (Pi.single (Fin.castLE hk b) (1 : A) : Fin n → A)
        (Fin.castLE hk a)) = 1 := by
      ext a b
      simp [Matrix.one_apply, Pi.single_apply, (Fin.castLE_injective hk).eq_iff]
    rw [this, Matrix.det_one]
  · rw [Pi.single_eq_of_ne hI]
    rcases Nat.eq_zero_or_pos k with rfl | hk1Impl
    · exfalso
      apply hI
      apply Fin.ext
      have h1 := I.isLt
      have h2 := (cardInProof_38 n 0 hk).isLt
      simp only [Nat.choose_zero_right] at h1 h2
      omega
    · refine Matrix.det_eq_zero_of_row_eq_zero ⟨k - 1, by omega⟩ fun b => ?_
      have hle := kLeSub hk hk1Impl hI
      have hNeInProof : cardOrderEmbOfFin n k I ⟨k - 1, by omega⟩ ≠ Fin.castLE hk b := by
        intro h
        rw [h] at hle
        simp at hle
        omega
      simp [Pi.single_apply, hNeInProof]

def mvPolynomialGtBit {M : ℕ} (u : Fin M → Fin (M + 1) → A) : Fin (M + 1) → A :=
  fun c => (-1) ^ (c : ℕ) * (Matrix.of fun i j => u i (c.succAbove j)).det

theorem matrixCons_6 {M : ℕ} (u : Fin M → Fin (M + 1) → A) (y : Fin (M + 1) → A) :
    y ⬝ᵥ mvPolynomialGtBit u = (Matrix.of (Fin.cons y u : Fin (M + 1) → Fin (M + 1) → A)).det := by
  rw [Matrix.det_succ_row_zero, dotProduct]
  refine Finset.sum_congr rfl fun c _ => ?_
  have : (Matrix.of (Fin.cons y u : Fin (M + 1) → Fin (M + 1) → A)).submatrix Fin.succ
      c.succAbove = Matrix.of fun i j => u i (c.succAbove j) := by
    ext i j
    simp
  simp only [mvPolynomialGtBit, Matrix.of_apply, Fin.cons_zero, this]
  ring

theorem valueEqZero_774 {M : ℕ} (u : Fin M → Fin (M + 1) → A) (i : Fin M) :
    u i ⬝ᵥ mvPolynomialGtBit u = 0 := by
  rw [matrixCons_6]
  exact Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm (by ext j; simp)

theorem valueNeZero_192 {M : ℕ} {u : Fin M → Fin (M + 1) → A} (hu : LinearIndependent A u) :
    mvPolynomialGtBit u ≠ 0 := by
  obtain ⟨y, hy⟩ := exists_linearIndependent_cons_of_lt_finrank hu (by simp)
  intro h0
  have hdetImpl : (Matrix.of (Fin.cons y u : Fin (M + 1) → Fin (M + 1) → A)).det ≠ 0 := by
    have := (Matrix.linearIndependent_rows_iff_isUnit
      (A := Matrix.of (Fin.cons y u : Fin (M + 1) → Fin (M + 1) → A))).mp hy
    exact ((Matrix.isUnit_iff_isUnit_det _).mp this).ne_zero
  exact hdetImpl (by rw [← matrixCons_6, h0, dotProduct_zero])

theorem detMemS_2 (S : Subring A) {s : ℕ} (P : Matrix (Fin s) (Fin s) A)
    (hP : ∀ i j, P i j ∈ S) : P.det ∈ S := by
  rw [Matrix.det_apply']
  exact S.sum_mem fun σ _ => S.mul_mem (intCast_mem S _) (S.prod_mem fun i _ => hP _ _)

theorem singleMemSubmodule_6 {M : ℕ} {ι : Type} [Fintype ι] (φ : ι → Fin (M + 1) → A)
    (hG : Submodule.span A (Set.range φ) ≠ ⊤) :
    ∃ u : Fin M → Fin (M + 1) → A, (∀ i, (∃ j, u i = φ j) ∨ ∃ c, u i = Pi.single c 1) ∧
      LinearIndependent A u ∧ ∀ j, φ j ∈ Submodule.span A (Set.range u) := by
  classical
  obtain ⟨κ, a, ha, hspanImpl, hli⟩ := exists_linearIndependent' A φ
  haveI : Finite κ := Finite.of_injective a ha
  haveI : Fintype κ := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  let u0 : Fin (Fintype.card κ) → Fin (M + 1) → A := (φ ∘ a) ∘ e.symm
  have hLinearIndependentEqEqv : LinearIndependent A u0 := hli.comp _ e.symm.injective
  have hrange0 : Set.range u0 = Set.range (φ ∘ a) := e.symm.surjective.range_comp _
  have hm0 : Fintype.card κ ≤ M := by
    have h1 : Module.finrank A (Submodule.span A (Set.range u0)) = Fintype.card κ := by
      simpa using finrank_span_eq_card hLinearIndependentEqEqv
    have h2 : Module.finrank A (Submodule.span A (Set.range u0)) < M + 1 := by
      rw [hrange0, hspanImpl]
      simpa using Submodule.finrank_lt hG
    omega
  have step : ∀ m, Fintype.card κ ≤ m → m ≤ M → ∃ u : Fin m → Fin (M + 1) → A,
      (∀ i, (∃ j, u i = φ j) ∨ ∃ c, u i = Pi.single c 1) ∧ LinearIndependent A u ∧
      ∀ j, φ j ∈ Submodule.span A (Set.range u) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _
      refine ⟨u0, fun i => Or.inl ⟨a (e.symm i), rfl⟩, hLinearIndependentEqEqv, fun j => ?_⟩
      rw [hrange0, hspanImpl]
      exact Submodule.subset_span ⟨j, rfl⟩
    | succ m _ ih =>
      intro hmM
      obtain ⟨u, hu1, hu2, hu3⟩ := ih (by omega)
      obtain ⟨y, hy⟩ : ∃ c : Fin (M + 1), Pi.single c (1 : A) ∉ Submodule.span A (Set.range u) := by
        by_contra! h
        have htop : Submodule.span A (Set.range u) = ⊤ := by
          rw [eq_top_iff, ← (Pi.basisFun A (Fin (M + 1))).span_eq, Submodule.span_le]
          rintro _ ⟨c, rfl⟩
          simpa using h c
        have h1 := finrank_span_eq_card hu2
        rw [htop, finrank_top] at h1
        simp at h1
        omega
      refine ⟨Fin.cons (Pi.single y 1) u, fun i => ?_, linearIndependent_fin_cons.mpr ⟨hu2, hy⟩,
        fun j => ?_⟩
      · refine Fin.cases ?_ (fun i => ?_) i
        · exact Or.inr ⟨y, rfl⟩
        · simpa using hu1 i
      · rw [Fin.range_cons]
        exact Submodule.span_mono (Set.subset_insert _ _) (hu3 j)
  exact step M hm0 le_rfl

theorem factorialBound_16 {N : ℕ} (hN : 1 ≤ N) {ι : Type} [Fintype ι] (φ : ι → Fin N → A)
    (hG : Submodule.span A (Set.range φ) ≠ ⊤) :
    ∃ y : Fin N → A, y ≠ 0 ∧ (∀ j, φ j ⬝ᵥ y = 0) ∧
      (∀ S : Subring A, (∀ j l, φ j l ∈ S) → ∀ l, y l ∈ S) ∧
      (∀ (v : AbsoluteValue A ℝ) (κ : ℕ → ℝ), NumberFieldMatrixCondition_12 v κ → ∀ c : ℝ, 1 ≤ c →
        (∀ j l, v (φ j l) ≤ c) → ∀ l, v (y l) ≤ κ (N - 1).factorial * c ^ (N - 1)) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  obtain ⟨u, hu1, hu2, hu3⟩ := singleMemSubmodule_6 φ hG
  refine ⟨mvPolynomialGtBit u, valueNeZero_192 hu2, fun j => ?_, fun S hS l => ?_, fun v κ hvImpl c hc hφ l => ?_⟩
  · refine Submodule.span_induction (p := fun z _ => z ⬝ᵥ mvPolynomialGtBit u = 0) ?_ ?_ ?_ ?_ (hu3 j)
    · rintro _ ⟨i, rfl⟩
      exact valueEqZero_774 u i
    · simp
    · intro a b _ _ ha hb
      rw [add_dotProduct, ha, hb, add_zero]
    · intro t a _ ha
      rw [smul_dotProduct, ha, smul_zero]
  · have mulLeAdd : ∀ i m, u i m ∈ S := by
      intro i m
      rcases hu1 i with ⟨j, hj⟩ | ⟨c, hc⟩
      · rw [hj]
        exact hS j m
      · rw [hc]
        by_cases h : m = c
        · subst h
          simp [S.one_mem]
        · simp [Pi.single_apply, h, S.zero_mem]
    exact S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _) (detMemS_2 S _ fun i j => mulLeAdd i _)
  · have mulLeAdd : ∀ i m, v (u i m) ≤ c * 1 := by
      intro i m
      rw [mul_one]
      rcases hu1 i with ⟨j, hj⟩ | ⟨c', hc'⟩
      · rw [hj]
        exact hφ j m
      · rw [hc']
        by_cases h : m = c'
        · subst h
          simp [hc]
        · simp only [Pi.single_apply, h, if_false, map_zero]
          linarith
    have h := detLeFactorial hvImpl (Matrix.of fun i j => u i (l.succAbove j)) (fun _ => c)
      (fun _ => 1) (fun _ => by linarith) (fun _ => zero_le_one) (fun i j => mulLeAdd i _)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow, mul_one] at h
    simp only [mvPolynomialGtBit, map_mul, map_pow, AbsoluteValue.map_neg, map_one, one_pow, one_mul,
      Nat.add_sub_cancel]
    exact h

end Arithmetic.Roth.Subspace.CastLEProdNonnegTheory
