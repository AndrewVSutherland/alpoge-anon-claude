module
public import P.FaltingsHeightBounds.ThetaTransformationFormula.ToAffinePoint

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.SuccAboveCasesInsertNthTheory

open Matrix Complex MvPolynomial Filter Topology

def expInProof_46 {g : ℕ} (L : ℕ) (a : (arithmeticAbelianHeights g → ℤ) → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (T : arithmeticAbelianHeights g → ℤ) : ℂ :=
  a T * exp (2 * Real.pi * I * (∑ p : arithmeticAbelianHeights g, (T p : ℂ) * τ p.1.1 p.1.2) / L)

theorem leRflNonneg_3 {g : ℕ} {T : arithmeticAbelianHeights g → ℤ}
    (hT : ArithmeticAbelianHeightsCondition_29 T) (i : Fin g) : 0 ≤ T ⟨(i, i), le_rfl⟩ := by
  have h := hT (Pi.single i 1)
  rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩] at h
  · simpa using h
  · intro q _ hq
    have hq' : ¬ (q.1.1 = i ∧ q.1.2 = i) := fun ⟨h1, h2⟩ => hq (Subtype.ext (Prod.ext h1 h2))
    by_cases h1 : q.1.1 = i
    · have h2 : q.1.2 ≠ i := fun h2 => hq' ⟨h1, h2⟩
      simp [Pi.single_apply, h2]
    · simp [Pi.single_apply, h1]
  · simp

theorem leRflIdentity_5 {g : ℕ} (T : arithmeticAbelianHeights g → ℤ) (i : Fin g) :
    ∑ q : arithmeticAbelianHeights g, (T q : ℝ) * ((Pi.single i (1 : ℝ) : Fin g → ℝ) q.1.1 *
      (Pi.single i (1 : ℝ) : Fin g → ℝ) q.1.2) = T ⟨(i, i), le_rfl⟩ := by
  rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩]
  · simp
  · intro q _ hq
    have hq' : ¬ (q.1.1 = i ∧ q.1.2 = i) := fun ⟨h1, h2⟩ => hq (Subtype.ext (Prod.ext h1 h2))
    by_cases h1 : q.1.1 = i
    · have h2 : q.1.2 ≠ i := fun h2 => hq' ⟨h1, h2⟩
      simp [Pi.single_apply, h2]
    · simp [Pi.single_apply, h1]
  · simp

theorem singleInProof_48 {g : ℕ} (T : arithmeticAbelianHeights g → ℤ) (p : arithmeticAbelianHeights g)
    (hp : p.1.1 ≠ p.1.2) :
    ∑ q : arithmeticAbelianHeights g, (T q : ℝ) * ((Pi.single p.1.1 (1 : ℝ) : Fin g → ℝ) q.1.1 *
      (Pi.single p.1.2 (1 : ℝ) : Fin g → ℝ) q.1.2 + (Pi.single p.1.2 (1 : ℝ) : Fin g → ℝ) q.1.1 *
      (Pi.single p.1.1 (1 : ℝ) : Fin g → ℝ) q.1.2) = T p := by
  rw [Finset.sum_eq_single p]
  · simp [Ne.symm hp]
  · intro q _ hq
    have h1 : ¬ (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) := fun ⟨a, b⟩ => hq (Subtype.ext (Prod.ext a b))
    have h2 : ¬ (q.1.1 = p.1.2 ∧ q.1.2 = p.1.1) := fun ⟨a, b⟩ =>
      hp (le_antisymm p.2 (by rw [← a, ← b]; exact q.2))
    simp only [Pi.single_apply]
    split_ifs <;> simp_all
  · simp

theorem bEqZero_9 {b : ℤ} {d : ℝ} (h : ∀ s : ℝ, 0 ≤ s * b + d) :
    b = 0 := by
  by_contra hb
  have h1 : (1 : ℝ) ≤ (b : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ b ^ 2 := by rcases lt_or_gt_of_ne hb with h | h <;> nlinarith
    exact_mod_cast this
  nlinarith [h 0, h (-(d + 1) * b)]

theorem valueEqZero_1219 {g : ℕ} {T : arithmeticAbelianHeights g → ℤ} (hT : ArithmeticAbelianHeightsCondition_29 T)
    {j : Fin g} (hj : T ⟨(j, j), le_rfl⟩ = 0) (p : arithmeticAbelianHeights g) (hp : p.1.1 = j ∨ p.1.2 = j) :
    T p = 0 := by
  rcases eq_or_ne p.1.1 p.1.2 with hpp | hpp
  · have : p = ⟨(j, j), le_rfl⟩ := by
      apply Subtype.ext
      rcases hp with h | h
      · exact Prod.ext h (hpp ▸ h)
      · exact Prod.ext (hpp.trans h) h
    rw [this]; exact hj
  · set u : Fin g → ℝ := Pi.single p.1.1 1
    set v : Fin g → ℝ := Pi.single p.1.2 1
    have hexpImpl : ∀ α β : ℝ, ∑ q : arithmeticAbelianHeights g, (T q : ℝ) * (α • u + β • v) q.1.1 *
        (α • u + β • v) q.1.2 = α ^ 2 * T ⟨(p.1.1, p.1.1), le_rfl⟩ + α * β * T p +
          β ^ 2 * T ⟨(p.1.2, p.1.2), le_rfl⟩ := by
      intro α β
      rw [← leRflIdentity_5 T p.1.1, ← singleInProof_48 T p hpp, ← leRflIdentity_5 T p.1.2,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, v]
      ring
    rcases hp with h | h
    · have h0 : (⟨(p.1.1, p.1.1), le_rfl⟩ : arithmeticAbelianHeights g) = ⟨(j, j), le_rfl⟩ :=
        Subtype.ext (by simp [h])
      refine bEqZero_9 (d := T ⟨(p.1.2, p.1.2), le_rfl⟩) fun s => ?_
      have := hT (s • u + (1 : ℝ) • v)
      rw [hexpImpl, h0, hj] at this
      simpa using this
    · have h0 : (⟨(p.1.2, p.1.2), le_rfl⟩ : arithmeticAbelianHeights g) = ⟨(j, j), le_rfl⟩ :=
        Subtype.ext (by simp [h])
      refine bEqZero_9 (d := T ⟨(p.1.1, p.1.1), le_rfl⟩) fun s => ?_
      have := hT ((1 : ℝ) • u + s • v)
      rw [hexpImpl, h0, hj] at this
      simp at this
      linarith

theorem expIdentity_189 {g : ℕ} (L : ℕ) (a : (arithmeticAbelianHeights g → ℤ) → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (T : arithmeticAbelianHeights g → ℤ) (j : Fin g) (y : ℝ) :
    expInProof_46 L a (matrixInProof_542 τ j y) T =
      (Real.exp (-(2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) * y) / L) : ℂ) *
        expInProof_46 L a τ T := by
  have hsum : ∑ p : arithmeticAbelianHeights g, (T p : ℂ) * matrixInProof_542 τ j y p.1.1 p.1.2 =
      ∑ p : arithmeticAbelianHeights g, (T p : ℂ) * τ p.1.1 p.1.2 +
        (T ⟨(j, j), le_rfl⟩ : ℂ) * ((y : ℂ) * I) := by
    simp only [matrixInProof_542, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single ⟨(j, j), le_rfl⟩]
    · simp
    · intro q _ hq
      have hq' : ¬ (j = q.1.1 ∧ j = q.1.2) := fun ⟨h1, h2⟩ =>
        hq (Subtype.ext (Prod.ext h1.symm h2.symm))
      simp [hq']
    · simp
  unfold expInProof_46
  rw [hsum]
  have he : 2 * Real.pi * I * (∑ p : arithmeticAbelianHeights g, (T p : ℂ) * τ p.1.1 p.1.2 +
      (T ⟨(j, j), le_rfl⟩ : ℂ) * ((y : ℂ) * I)) / L =
      2 * Real.pi * I * (∑ p : arithmeticAbelianHeights g, (T p : ℂ) * τ p.1.1 p.1.2) / L +
        ((-(2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) * y) / L : ℝ) : ℂ) := by
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [he, Complex.exp_add, Complex.ofReal_exp]
  ring

theorem tendstoGtAtTop_77 {g L : ℕ} (hL : 0 < L) {a : (arithmeticAbelianHeights g → ℤ) → ℂ}
    (ha : ∀ T, a T ≠ 0 → ArithmeticAbelianHeightsCondition_29 T) {F : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ τ, SiegelImpl τ → HasSum (expInProof_46 L a τ) (F τ)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelImpl τ) (j : Fin g) :
    Tendsto (fun y : ℝ => F (matrixInProof_542 τ j y)) atTop
      (𝓝 (∑' T, if T ⟨(j, j), le_rfl⟩ = 0 then expInProof_46 L a τ T else 0)) := by
  have hInfinitePlaceEqFinrank_2 : Summable fun T => ‖expInProof_46 L a τ T‖ :=
    summable_norm_iff.mpr (hF τ hτ).summable
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hlim := tendsto_tsum_of_dominated_convergence
    (𝓕 := atTop) (f := fun y T => expInProof_46 L a (matrixInProof_542 τ j y) T)
    (g := fun T => if T ⟨(j, j), le_rfl⟩ = 0 then expInProof_46 L a τ T else 0) hInfinitePlaceEqFinrank_2 ?_ ?_
  · refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with y hy
    exact (hF _ (siegelMatrix_4 hτ j hy)).tsum_eq
  · intro T
    by_cases ha0 : a T = 0
    · simp [expInProof_46, ha0]
    · have hd := leRflNonneg_3 (ha T ha0) j
      simp only [expIdentity_189]
      split_ifs with h0
      · simp [h0]
      · have hpos : (0 : ℝ) < T ⟨(j, j), le_rfl⟩ := by exact_mod_cast lt_of_le_of_ne hd (Ne.symm h0)
        have hk : 0 < 2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) / L := by positivity
        have hlinImpl : Tendsto (fun y : ℝ => -(2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) * y) / L)
            atTop atBot := by
          refine (tendsto_neg_atTop_atBot.comp ((tendsto_id (α := ℝ)).const_mul_atTop hk)).congr
            fun y => ?_
          simp only [Function.comp_apply, id]
          ring
        have hexpImpl := (Complex.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp hlinImpl)
        simpa using hexpImpl.mul_const (expInProof_46 L a τ T)
  · filter_upwards [eventually_ge_atTop 0] with y hy T
    rw [expIdentity_189, norm_mul]
    by_cases ha0 : a T = 0
    · simp [expInProof_46, ha0]
    · have hd : (0 : ℝ) ≤ T ⟨(j, j), le_rfl⟩ := by
        exact_mod_cast leRflNonneg_3 (ha T ha0) j
      have h1 : ‖(Real.exp (-(2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) * y) / L) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (mul_nonneg (mul_nonneg (by positivity) hd) hy)) hL'.le
      exact mul_le_of_le_one_left (norm_nonneg _) h1



def matrixInProof_923 {g : ℕ} (j : Fin (g + 1)) (τ' : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  Matrix.of fun a b => (finSuccEquiv' j a).elim ((finSuccEquiv' j b).elim I fun _ => 0)
    fun i => (finSuccEquiv' j b).elim 0 fun k => τ' i k

theorem siegelMatrix_9 {g : ℕ} (j : Fin (g + 1)) {τ' : Matrix (Fin g) (Fin g) ℂ}
    (hτ' : SiegelImpl τ') : SiegelImpl (matrixInProof_923 j τ') := by
  classical
  have hjj : matrixInProof_923 j τ' j j = I := by simp [matrixInProof_923, finSuccEquiv'_at]
  have hjk : ∀ k, matrixInProof_923 j τ' j (j.succAbove k) = 0 := by
    intro k; simp [matrixInProof_923, finSuccEquiv'_at, finSuccEquiv'_succAbove]
  have hkj : ∀ k, matrixInProof_923 j τ' (j.succAbove k) j = 0 := by
    intro k; simp [matrixInProof_923, finSuccEquiv'_at, finSuccEquiv'_succAbove]
  have hik : ∀ i k, matrixInProof_923 j τ' (j.succAbove i) (j.succAbove k) = τ' i k := by
    intro i k; simp [matrixInProof_923, finSuccEquiv'_succAbove]
  refine ⟨?_, ?_⟩
  · refine Matrix.IsSymm.ext fun a b => ?_
    induction a using Fin.succAboveCases j with
    | x =>
      induction b using Fin.succAboveCases j with
      | x => rfl
      | p k => rw [hjk, hkj]
    | p i =>
      induction b using Fin.succAboveCases j with
      | x => rw [hjk, hkj]
      | p k => rw [hik, hik, hτ'.1.apply]
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · refine Matrix.IsHermitian.ext fun a b => ?_
      simp only [Matrix.map_apply, star_trivial]
      induction a using Fin.succAboveCases j with
      | x =>
        induction b using Fin.succAboveCases j with
        | x => rfl
        | p k => rw [hjk, hkj]
      | p i =>
        induction b using Fin.succAboveCases j with
        | x => rw [hjk, hkj]
        | p k => rw [hik, hik, hτ'.1.apply]
    · have hq : star x ⬝ᵥ ((matrixInProof_923 j τ').map Complex.im *ᵥ x) =
          x j * x j + star (x ∘ j.succAbove) ⬝ᵥ
            ((τ'.map Complex.im) *ᵥ (x ∘ j.succAbove)) := by
        simp only [dotProduct, mulVec, star_trivial, Matrix.map_apply, Function.comp_apply,
          Fin.sum_univ_succAbove _ j, hjj, hjk, hkj, hik]
        simp
      rw [hq]
      by_cases hx' : x ∘ j.succAbove = 0
      · have hxj : x j ≠ 0 := by
          intro h0
          apply hx
          funext a
          induction a using Fin.succAboveCases j with
          | x => exact h0
          | p i => exact congrFun hx' i
        rw [hx']
        simp only [Matrix.mulVec_zero, dotProduct_zero, add_zero]
        exact mul_self_pos.mpr hxj
      · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (hτ'.2.dotProduct_mulVec_pos hx')

theorem matrixIdentity_1280 {g : ℕ} (j : Fin (g + 1)) (τ' : Matrix (Fin g) (Fin g) ℂ) :
    matrixInProof_156 j (matrixInProof_923 j τ') = τ' := by
  ext i k
  simp [matrixInProof_156, matrixInProof_923, finSuccEquiv'_succAbove]

def finSuccEquivElim {g : ℕ} (j : Fin (g + 1)) (T : arithmeticAbelianHeights g → ℤ) :
    arithmeticAbelianHeights (g + 1) → ℤ :=
  fun p => (finSuccEquiv' j p.1.1).elim 0 fun i => (finSuccEquiv' j p.1.2).elim 0 fun k =>
    if h : i ≤ k then T ⟨(i, k), h⟩ else 0

def succAboveSuccAboveLeSuccAboveIff {g : ℕ} (j : Fin (g + 1)) (q : arithmeticAbelianHeights g) : arithmeticAbelianHeights (g + 1) :=
  ⟨(j.succAbove q.1.1, j.succAbove q.1.2), Fin.succAbove_le_succAbove_iff.2 q.2⟩

theorem injectiveInProof_224 {g : ℕ} (j : Fin (g + 1)) :
    Function.Injective (succAboveSuccAboveLeSuccAboveIff (g := g) j) := by
  intro q q' h
  have h1 := congrArg (fun p : arithmeticAbelianHeights (g + 1) => p.1.1) h
  have h2 := congrArg (fun p : arithmeticAbelianHeights (g + 1) => p.1.2) h
  simp only [succAboveSuccAboveLeSuccAboveIff] at h1 h2
  exact Subtype.ext (Prod.ext (Fin.succAbove_right_injective h1)
    (Fin.succAbove_right_injective h2))

theorem inlInrEq_3 {g : ℕ} (j : Fin (g + 1))
    {p : arithmeticAbelianHeights (g + 1)} (hp : p ∉ Set.range (succAboveSuccAboveLeSuccAboveIff j)) : p.1.1 = j ∨ p.1.2 = j := by
  by_cases h1 : p.1.1 = j
  · exact Or.inl h1
  by_cases h2 : p.1.2 = j
  · exact Or.inr h2
  exfalso
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq h1
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h2
  have hik : i ≤ k := Fin.succAbove_le_succAbove_iff.1 (by rw [hi, hk]; exact p.2)
  exact hp ⟨⟨(i, k), hik⟩, Subtype.ext (Prod.ext hi hk)⟩

theorem finSuccEquiv'SuccAboveElimSomeEq {g : ℕ} (j : Fin (g + 1)) (T : arithmeticAbelianHeights g → ℤ)
    (q : arithmeticAbelianHeights g) : finSuccEquivElim j T (succAboveSuccAboveLeSuccAboveIff j q) = T q := by
  simp only [finSuccEquivElim, succAboveSuccAboveLeSuccAboveIff, finSuccEquiv'_succAbove, Option.elim_some]
  split_ifs with h
  · rfl
  · exact absurd q.2 h

theorem valueEqZero_1032 {g : ℕ} (j : Fin (g + 1))
    (T : arithmeticAbelianHeights g → ℤ) {p : arithmeticAbelianHeights (g + 1)} (hp : p ∉ Set.range (succAboveSuccAboveLeSuccAboveIff j)) :
    finSuccEquivElim j T p = 0 := by
  rcases inlInrEq_3 j hp with h | h
  · simp only [finSuccEquivElim, h, finSuccEquiv'_at, Option.elim_none]
  · simp only [finSuccEquivElim, h, finSuccEquiv'_at, Option.elim_none]
    cases finSuccEquiv' j p.1.1 <;> rfl

theorem sumEqSuccAbove {g : ℕ} {R : Type*} [CommRing R] (j : Fin (g + 1))
    (T : arithmeticAbelianHeights g → ℤ) (φ : Fin (g + 1) → Fin (g + 1) → R) :
    ∑ p : arithmeticAbelianHeights (g + 1), (finSuccEquivElim j T p : R) * φ p.1.1 p.1.2 =
      ∑ q : arithmeticAbelianHeights g, (T q : R) * φ (j.succAbove q.1.1) (j.succAbove q.1.2) := by
  symm
  refine Fintype.sum_of_injective (succAboveSuccAboveLeSuccAboveIff j) (injectiveInProof_224 j) _ _ ?_ ?_
  · intro p hp
    simp [valueEqZero_1032 j T hp]
  · intro q
    rw [finSuccEquiv'SuccAboveElimSomeEq]
    rfl

theorem injectiveInProof_188 {g : ℕ} (j : Fin (g + 1)) :
    Function.Injective (finSuccEquivElim (g := g) j) := by
  intro T T' h
  funext q
  rw [← finSuccEquiv'SuccAboveElimSomeEq j T q, ← finSuccEquiv'SuccAboveElimSomeEq j T' q, h]

theorem leRflFinSuccEquiv'At {g L : ℕ} {t : ℝ} {a : (arithmeticAbelianHeights (g + 1) → ℤ) → ℂ}
    (ha : ∀ T, a T ≠ 0 → ArithmeticAbelianHeightsCondition_29 T ∧ t ≤ leReflInProof T)
    {F : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ → ℂ}
    (hF : ∀ τ, SiegelImpl τ → HasSum (expInProof_46 L a τ) (F τ)) (j : Fin (g + 1))
    {F' : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF' : ∀ τ, SiegelImpl τ →
      (∑' T, if T ⟨(j, j), le_rfl⟩ = 0 then expInProof_46 L a τ T else 0) = F' (matrixInProof_156 j τ)) :
    LeReflMatrixCondition g L t F' := by
  have hjj : ∀ T' : arithmeticAbelianHeights g → ℤ, finSuccEquivElim j T' ⟨(j, j), le_rfl⟩ = 0 := by
    intro T'
    simp only [finSuccEquivElim, finSuccEquiv'_at, Option.elim_none]
  refine ⟨fun T' => a (finSuccEquivElim j T'), fun T' hT' => ?_, fun τ' hτ' => ?_⟩
  · obtain ⟨matrixInProof_957, htrImpl⟩ := ha _ hT'
    refine ⟨fun x' => ?_, ?_⟩
    · have key := sumEqSuccAbove (R := ℝ) j T'
        (fun a b => (finSuccEquiv' j a).elim 0 x' * (finSuccEquiv' j b).elim 0 x')
      have h0 := matrixInProof_957 (fun b => (finSuccEquiv' j b).elim 0 x')
      simp only [finSuccEquiv'_succAbove, Option.elim_some] at key
      simp only [mul_assoc] at h0 ⊢
      rw [key] at h0
      exact h0
    · have htrace : leReflInProof (finSuccEquivElim j T') = leReflInProof T' := by
        unfold leReflInProof
        rw [Fin.sum_univ_succAbove _ j, hjj, zero_add]
        exact Finset.sum_congr rfl fun i _ => finSuccEquiv'SuccAboveElimSomeEq j T' ⟨(i, i), le_rfl⟩
      rw [← htrace]
      exact htrImpl
  · set τ := matrixInProof_923 j τ' with matrixInProof_982
    have hτ : SiegelImpl τ := siegelMatrix_9 j hτ'
    have hm : ∀ i k, τ (j.succAbove i) (j.succAbove k) = τ' i k := fun i k =>
      congrFun (congrFun (matrixIdentity_1280 j τ') i) k
    have e := hF' τ hτ
    rw [matrixInProof_982, matrixIdentity_1280] at e
    have hs : Summable (fun T => if T ⟨(j, j), le_rfl⟩ = 0 then expInProof_46 L a τ T else 0) := by
      have := (hF τ hτ).summable.indicator {T | T ⟨(j, j), le_rfl⟩ = 0}
      convert this using 1
      funext T
      simp [Set.indicator_apply]
    have hsum : HasSum (fun T => if T ⟨(j, j), le_rfl⟩ = 0 then expInProof_46 L a τ T else 0)
        (F' τ') := by
      rw [← e]
      exact hs.hasSum
    have hoff : ∀ T ∉ Set.range (finSuccEquivElim j),
        (if T ⟨(j, j), le_rfl⟩ = 0 then expInProof_46 L a τ T else 0) = 0 := by
      intro T hT
      split_ifs with h
      · by_cases ha0 : a T = 0
        · simp [expInProof_46, ha0]
        · exfalso
          apply hT
          refine ⟨T ∘ succAboveSuccAboveLeSuccAboveIff j, ?_⟩
          funext p
          by_cases hp : p ∈ Set.range (succAboveSuccAboveLeSuccAboveIff j)
          · obtain ⟨q, rfl⟩ := hp
            rw [finSuccEquiv'SuccAboveElimSomeEq]
            rfl
          · rw [valueEqZero_1032 j _ hp]
            exact (valueEqZero_1219 (ha T ha0).1 h p
              (inlInrEq_3 j hp)).symm
      · rfl
    have := ((injectiveInProof_188 j).hasSum_iff hoff).2 hsum
    convert this using 1
    funext T'
    simp only [Function.comp_apply, hjj, ↓reduceIte, expInProof_46]
    congr 4
    rw [sumEqSuccAbove (R := ℂ) j T' (fun a b => τ a b)]
    simp only [hm]

def mvPolynomialInProof_410 {g M : ℕ} (j : Fin (g + 1))
    (σ : CharZeroDerivationRankGermData (g + 1) M ≃ CharZeroDerivationRankGermData (g + 1) M) (ζ : CharZeroDerivationRankGermData (g + 1) M → ℂ)
    (G : MvPolynomial (CharZeroDerivationRankGermData (g + 1) M ⊕ Frame (g + 1) M) ℂ) :
    MvPolynomial (CharZeroDerivationRankGermData g M) ℂ :=
  aeval (Sum.elim (fun c => if ((σ c).1 j : ℕ) = 0 then C (ζ c) * X (succAboveInProof j (σ c))
    else 0) fun _ => 0) G

def toFunInvFun_18 {g M : ℕ} (j : Fin (g + 1)) :
    CharZeroDerivationRankGermData (g + 1) M ≃ (Fin M × Fin M) × CharZeroDerivationRankGermData g M where
  toFun d := ((d.1 j, d.2 j), succAboveInProof j d)
  invFun q := (Fin.insertNth j q.1.1 q.2.1, Fin.insertNth j q.1.2 q.2.2)
  left_inv d := by
    obtain ⟨a, b⟩ := d
    ext i <;> induction i using Fin.succAboveCases j <;> simp [succAboveInProof]
  right_inv q := by
    obtain ⟨⟨x, y⟩, a, b⟩ := q
    simp [succAboveInProof, Function.comp_def]

def equivProdShear {g M : ℕ} (j : Fin (g + 1)) (σ' : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) :
    CharZeroDerivationRankGermData (g + 1) M ≃ CharZeroDerivationRankGermData (g + 1) M :=
  ((toFunInvFun_18 j).trans (Equiv.prodShear (Equiv.refl _)
    fun p => if (p.1 : ℕ) = 0 then σ' else Equiv.refl _)).trans (toFunInvFun_18 j).symm

theorem equivTransApplyEq {g M : ℕ} (j : Fin (g + 1))
    (σ' : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (d : CharZeroDerivationRankGermData (g + 1) M) :
    (equivProdShear j σ' d).1 j = d.1 j ∧
      ((d.1 j : ℕ) = 0 → succAboveInProof j (equivProdShear j σ' d) = σ' (succAboveInProof j d)) := by
  have h : toFunInvFun_18 j (equivProdShear j σ' d) =
      ((d.1 j, d.2 j), if (d.1 j : ℕ) = 0 then σ' (succAboveInProof j d) else succAboveInProof j d) := by
    simp only [equivProdShear, Equiv.trans_apply, Equiv.apply_symm_apply]
    simp only [toFunInvFun_18, Equiv.coe_fn_mk, Equiv.prodShear_apply, Equiv.coe_refl, id]
    split_ifs <;> rfl
  refine ⟨congrArg (fun q => q.1.1) h, fun hd => ?_⟩
  have h2 := congrArg Prod.snd h
  simpa [hd, toFunInvFun_18] using h2

theorem mvPolynomialIsHomogeneous_19 {g M k : ℕ} (j : Fin (g + 1))
    (σ : CharZeroDerivationRankGermData (g + 1) M ≃ CharZeroDerivationRankGermData (g + 1) M) (ζ : CharZeroDerivationRankGermData (g + 1) M → ℂ)
    {G : MvPolynomial (CharZeroDerivationRankGermData (g + 1) M ⊕ Frame (g + 1) M) ℂ}
    (hG : G.IsWeightedHomogeneous (frameInProof_22 (g + 1) M) k) :
    (mvPolynomialInProof_410 j σ ζ G).IsHomogeneous k := by
  classical
  set s : CharZeroDerivationRankGermData (g + 1) M ⊕ Frame (g + 1) M → MvPolynomial (CharZeroDerivationRankGermData g M) ℂ :=
    Sum.elim (fun c => if ((σ c).1 j : ℕ) = 0 then C (ζ c) * X (succAboveInProof j (σ c)) else 0)
      fun _ => 0 with hs
  have hsvImpl : ∀ v, (s v).IsHomogeneous (frameInProof_22 (g + 1) M v) := by
    rintro (c | f)
    · simp only [hs, Sum.elim_inl, frameInProof_22]
      split_ifs
      · exact isHomogeneous_C_mul_X _ _
      · exact isHomogeneous_zero _ _ _
    · exact isHomogeneous_zero _ _ _
  unfold mvPolynomialInProof_410
  rw [← hs, G.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [aeval_monomial]
  have hw := hG (mem_support_iff.mp hd)
  have hprodImpl : (d.prod fun v e => s v ^ e).IsHomogeneous
      (d.sum fun v e => e * frameInProof_22 (g + 1) M v) := by
    unfold Finsupp.prod Finsupp.sum
    refine IsHomogeneous.prod _ _ _ fun v _ => ?_
    simpa [mul_comm] using (hsvImpl v).pow (d v)
  have hk : (d.sum fun v e => e * frameInProof_22 (g + 1) M v) = k := by
    rw [← hw, Finsupp.weight_apply]
    simp [smul_eq_mul]
  rw [hk] at hprodImpl
  simpa [algebraMap_eq] using hprodImpl.C_mul (G.coeff d)

theorem evalEqAeval_22 {g M : ℕ} (j : Fin (g + 1))
    (σ : CharZeroDerivationRankGermData (g + 1) M ≃ CharZeroDerivationRankGermData (g + 1) M) (ζ : CharZeroDerivationRankGermData (g + 1) M → ℂ)
    (G : MvPolynomial (CharZeroDerivationRankGermData (g + 1) M ⊕ Frame (g + 1) M) ℂ)
    (x : CharZeroDerivationRankGermData g M → ℂ) :
    eval x (mvPolynomialInProof_410 j σ ζ G) = aeval (Sum.elim (fun c => ζ c *
      if ((σ c).1 j : ℕ) = 0 then x (succAboveInProof j (σ c)) else 0) fun _ => 0) G := by
  unfold mvPolynomialInProof_410
  change aeval x (aeval _ G) = _
  rw [comp_aeval_apply]
  refine congrArg (fun s => aeval s G) (funext fun v => ?_)
  rcases v with c | f
  · simp only [Sum.elim_inl]
    split_ifs <;> simp
  · simp

theorem matrixEqEval_4 {g M : ℕ} (j : Fin (g + 1))
    (σ : CharZeroDerivationRankGermData (g + 1) M ≃ CharZeroDerivationRankGermData (g + 1) M) (ζ : CharZeroDerivationRankGermData (g + 1) M → ℂ)
    (hζ : ∀ c, ζ c ^ (8 * M ^ 2) = 1) (σ' : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)
    (ζ' : CharZeroDerivationRankGermData g M → ℂ) (hζ' : ∀ c, ζ' c ^ (8 * M ^ 2) = 1)
    (G : MvPolynomial (CharZeroDerivationRankGermData (g + 1) M ⊕ Frame (g + 1) M) ℂ) :
    ∃ (σ₁ : CharZeroDerivationRankGermData (g + 1) M ≃ CharZeroDerivationRankGermData (g + 1) M)
      (ζ₁ : CharZeroDerivationRankGermData (g + 1) M → ℂ), (∀ c, ζ₁ c ^ (8 * M ^ 2) = 1) ∧
      ∀ τ' : Matrix (Fin g) (Fin g) ℂ, aeval (toAffinePoint_25 j σ₁ ζ₁ τ') G =
        eval (fun c => ζ' c * expInProof M τ' (σ' c)) (mvPolynomialInProof_410 j σ ζ G) := by
  refine ⟨σ.trans (equivProdShear j σ'), fun c => ζ c *
    if ((σ c).1 j : ℕ) = 0 then ζ' (succAboveInProof j (σ c)) else 1, fun c => ?_, fun τ' => ?_⟩
  · rw [mul_pow, hζ]
    split_ifs
    · rw [hζ', one_mul]
    · rw [one_pow, one_mul]
  · rw [evalEqAeval_22]
    refine congrArg (fun s => aeval s G) (funext fun v => ?_)
    rcases v with c | f
    · obtain ⟨h1, h2⟩ := equivTransApplyEq j σ' (σ c)
      simp only [toAffinePoint_25, Sum.elim_inl, Equiv.trans_apply, h1]
      split_ifs with hc
      · rw [h2 hc]
        ring
      · ring
    · simp [toAffinePoint_25]

end Arithmetic.AbelianHeights.SuccAboveCasesInsertNthTheory
