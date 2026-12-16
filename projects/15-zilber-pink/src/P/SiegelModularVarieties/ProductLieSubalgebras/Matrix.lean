import P.SiegelModularVarieties.ProductLieSubalgebras.ToSubmoduleLam
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.submonoidInProof_9
open Matrix OptimalSubvarieties SiegelModularVarieties
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def SubmonoidCondition_8 {m n : Type} (K : ℤ) (M : Matrix m n ℤ) : Prop := ∀ i j, |M i j| ≤ K

section
variable {m n p : Type}

theorem castIdentity_25 [Fintype n] (M : Matrix m n ℤ) (M' : Matrix n p ℤ) :
    (M * M').map (Int.cast : ℤ → ℚ) = M.map Int.cast * M'.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom ℚ)
theorem castIdentity_28 (t : ℤ) (M : Matrix m n ℤ) : (t • M).map (Int.cast : ℤ → ℚ) = (t : ℚ) • M.map Int.cast := by
  ext i j; simp
theorem castIdentity_18 (M : Matrix m n ℤ) : (-M).map (Int.cast : ℤ → ℚ) = -M.map Int.cast := by
  ext i j; simp
theorem castIdentity_44 (M M' : Matrix m n ℤ) : (M - M').map (Int.cast : ℤ → ℚ) = M.map Int.cast - M'.map Int.cast := by
  ext i j; simp
theorem castIdentity_45 (M : Matrix m n ℤ) : Mᵀ.map (Int.cast : ℤ → ℚ) = (M.map Int.cast)ᵀ := by
  ext i j; simp

theorem matrixInProof_805 {K K' : ℤ} {M : Matrix m n ℤ} (h : SubmonoidCondition_8 K M) (hK : K ≤ K') : SubmonoidCondition_8 K' M := fun i j => (h i j).trans hK
theorem matrixAbsAddLe {K : ℤ} {M : Matrix m n ℤ} (h : SubmonoidCondition_8 K M) : SubmonoidCondition_8 K (-M) := fun i j => by simpa using h i j
theorem matrixAbsAddLe_2 {K : ℤ} {M : Matrix m n ℤ} (h : SubmonoidCondition_8 K M) : SubmonoidCondition_8 K Mᵀ := fun i j => h j i
theorem absAddLeAddLeAdd {K K' : ℤ} {M M' : Matrix m n ℤ} (h : SubmonoidCondition_8 K M) (h' : SubmonoidCondition_8 K' M') : SubmonoidCondition_8 (K + K') (M + M') :=
  fun i j => (abs_add_le _ _).trans (add_le_add (h i j) (h' i j))
theorem absSubAddLeAdd {K K' : ℤ} {M M' : Matrix m n ℤ} (h : SubmonoidCondition_8 K M) (h' : SubmonoidCondition_8 K' M') : SubmonoidCondition_8 (K + K') (M - M') :=
  fun i j => (abs_sub _ _).trans (add_le_add (h i j) (h' i j))
theorem matrixSmulApply_7 {K T : ℤ} (t : ℤ) {M : Matrix m n ℤ} (h : SubmonoidCondition_8 K M) (ht : |t| ≤ T) (hK : 0 ≤ K) : SubmonoidCondition_8 (T * K) (t • M) :=
  fun i j => by rw [Matrix.smul_apply, smul_eq_mul, abs_mul]; exact mul_le_mul ht (h i j) (abs_nonneg _) ((abs_nonneg _).trans ht)
theorem cardInProof_67 [Fintype n] {K K' : ℤ} {M : Matrix m n ℤ} {M' : Matrix n p ℤ}
    (h : SubmonoidCondition_8 K M) (h' : SubmonoidCondition_8 K' M') : SubmonoidCondition_8 (Fintype.card n * K * K') (M * M') := by
  intro i j
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ k ∈ (Finset.univ : Finset n), |M i k * M' k j| ≤ K * K' := fun k _ => by
    rw [abs_mul]; exact mul_le_mul (h i k) (h' k j) (abs_nonneg _) ((abs_nonneg _).trans (h i k))
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

theorem matrixCard_7 [Fintype n] {Y : ℤ} {a b : ℕ} (hY : 0 ≤ Y) (hn : (Fintype.card n : ℤ) ≤ Y)
    {M : Matrix m n ℤ} {M' : Matrix n p ℤ} (h : SubmonoidCondition_8 (Y ^ a) M) (h' : SubmonoidCondition_8 (Y ^ b) M') : SubmonoidCondition_8 (Y ^ (a + b + 1)) (M * M') :=
  matrixInProof_805 (cardInProof_67 h h') (by
    rw [show Y ^ (a + b + 1) = Y * Y ^ a * Y ^ b by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (pow_nonneg hY _)) (pow_nonneg hY _))
theorem matrixPowLePowRight {Y : ℤ} {a b : ℕ} (hY : 1 ≤ Y) {M : Matrix m n ℤ} (h : SubmonoidCondition_8 (Y ^ a) M) (hab : a ≤ b) : SubmonoidCondition_8 (Y ^ b) M :=
  matrixInProof_805 h (pow_le_pow_right₀ hY hab)
theorem matrixPowSucc_2 {Y : ℤ} {a : ℕ} (hY : 2 ≤ Y) {M M' : Matrix m n ℤ} (h : SubmonoidCondition_8 (Y ^ a) M) (h' : SubmonoidCondition_8 (Y ^ a) M') :
    SubmonoidCondition_8 (Y ^ (a + 1)) (M + M') :=
  matrixInProof_805 (absAddLeAddLeAdd h h') (by rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℤ) ≤ Y by linarith) a])
theorem matrixPowSucc {Y : ℤ} {a : ℕ} (hY : 2 ≤ Y) {M M' : Matrix m n ℤ} (h : SubmonoidCondition_8 (Y ^ a) M) (h' : SubmonoidCondition_8 (Y ^ a) M') :
    SubmonoidCondition_8 (Y ^ (a + 1)) (M - M') :=
  matrixInProof_805 (absSubAddLeAdd h h') (by rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℤ) ≤ Y by linarith) a])
theorem powAddPowNonneg {Y : ℤ} {a s : ℕ} (hY : 0 ≤ Y) (t : ℤ) (ht : |t| ≤ Y ^ s) {M : Matrix m n ℤ} (h : SubmonoidCondition_8 (Y ^ a) M) :
    SubmonoidCondition_8 (Y ^ (s + a)) (t • M) := by
  rw [pow_add]; exact matrixSmulApply_7 t h ht (pow_nonneg hY _)
end

section
variable {g r : ℕ}
def reindexFromBlocks_3 (c : ℤ) (a : matrixSymplecticGroup g ℤ) (v : subringInProof_9 g r ℤ) (S : subalgebraInProof_3 r ℤ) : matrixSymplecticGroup (g + r) ℤ :=
  reindex (e3Impl g r) (e3Impl g r) (fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) ℤ)) 0)
    (fromBlocks (diagonal fun _ => -c) S 0 (diagonal fun _ => c)))
def matrixInProof_325 (p q : subringInProof_9 g r ℤ) : subalgebraInProof_3 r ℤ := qᵀ * J (Fin g) ℤ * p - pᵀ * J (Fin g) ℤ * q

theorem castInProof_5 : (J (Fin g) ℤ).map (Int.cast : ℤ → ℚ) = J (Fin g) ℚ := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply] <;> split_ifs <;> simp

theorem matrixOneApply_2 : SubmonoidCondition_8 1 (J (Fin g) ℤ) := by
  intro i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply] <;> split_ifs <;> simp

theorem castIdentity_20 (c : ℤ) (a : matrixSymplecticGroup g ℤ) (v : subringInProof_9 g r ℤ) (S : subalgebraInProof_3 r ℤ) :
    (reindexFromBlocks_3 c a v S).map (Int.cast : ℤ → ℚ) = analyticAtIdentity (c : ℚ) (a.map Int.cast) (v.map Int.cast) (S.map Int.cast) := by
  ext i j
  obtain ⟨x, rfl⟩ := (e3Impl g r).surjective i
  obtain ⟨y, rfl⟩ := (e3Impl g r).surjective j
  simp only [reindexFromBlocks_3, analyticAtIdentity, detEqFromCols, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases x with x | x | x <;> rcases y with y | y | y <;>
    simp [Matrix.mul_apply, ← castInProof_5, Matrix.one_apply, Matrix.smul_apply, Matrix.diagonal_apply] <;> (try split_ifs) <;> simp

theorem castIdentity_19 (p q : subringInProof_9 g r ℤ) : (matrixInProof_325 p q).map (Int.cast : ℤ → ℚ) = bkImpl (p.map Int.cast) (q.map Int.cast) := by
  simp only [matrixInProof_325, bkImpl, castIdentity_44, castIdentity_25, castIdentity_45, castInProof_5]
  rfl

section
variable {a b c d : Type}
theorem fromBlocksInProof_19 {K : ℤ} {A : Matrix a c ℤ} {B : Matrix a d ℤ} {C : Matrix b c ℤ} {D : Matrix b d ℤ}
    (hA : SubmonoidCondition_8 K A) (hB : SubmonoidCondition_8 K B) (hC : SubmonoidCondition_8 K C) (hD : SubmonoidCondition_8 K D) : SubmonoidCondition_8 K (fromBlocks A B C D) := by
  intro i j; rcases i with i | i <;> rcases j with j | j
  · exact hA i j
  · exact hB i j
  · exact hC i j
  · exact hD i j
theorem fromColsInProof_2 {K : ℤ} {A : Matrix a c ℤ} {B : Matrix a d ℤ} (hA : SubmonoidCondition_8 K A) (hB : SubmonoidCondition_8 K B) : SubmonoidCondition_8 K (fromCols A B) := by
  intro i j; rcases j with j | j
  · exact hA i j
  · exact hB i j
theorem fromRowsInProof_2 {K : ℤ} {A : Matrix a c ℤ} {B : Matrix b c ℤ} (hA : SubmonoidCondition_8 K A) (hB : SubmonoidCondition_8 K B) : SubmonoidCondition_8 K (fromRows A B) := by
  intro i j; rcases i with i | i
  · exact hA i j
  · exact hB i j
theorem matrixInProof_551 {K : ℤ} (hK : 0 ≤ K) : SubmonoidCondition_8 K (0 : Matrix a c ℤ) := fun i j => by simpa using hK
theorem diagonalGt [DecidableEq a] {K x : ℤ} (hK : 0 ≤ K) (hx : |x| ≤ K) : SubmonoidCondition_8 K (diagonal fun _ : a => x) := by
  intro i j; rw [diagonal_apply]; split_ifs
  · exact hx
  · simpa using hK
theorem reindexInProof {K : ℤ} {c' d' : Type} (e : a ≃ c') (f : b ≃ d') {M : Matrix a b ℤ} (h : SubmonoidCondition_8 K M) :
    SubmonoidCondition_8 K (reindex e f M) := fun i j => h _ _
end

theorem powNonnegCard {Y : ℤ} {k : ℕ} (hY : 0 ≤ Y) (hg : (2 * g + 1 : ℤ) ≤ Y) {c : ℤ} {a : matrixSymplecticGroup g ℤ} {v : subringInProof_9 g r ℤ} {S : subalgebraInProof_3 r ℤ}
    (hc : |c| ≤ Y ^ k) (ha : SubmonoidCondition_8 (Y ^ k) a) (hvImpl : SubmonoidCondition_8 (Y ^ k) v) (hS : SubmonoidCondition_8 (Y ^ k) S) : SubmonoidCondition_8 (Y ^ (k + 1)) (reindexFromBlocks_3 c a v S) := by
  have hK : (0 : ℤ) ≤ Y ^ k := pow_nonneg hY k
  have hSubmoduleIdentity_5 := cardInProof_67 (matrixAbsAddLe_2 hvImpl) (matrixOneApply_2 (g := g))
  have hKle : Y ^ k ≤ Y ^ (k + 1) := by rw [pow_succ]; nlinarith
  have hIdealEqBy_2 : (Fintype.card (idealMvPowerSeries_2 g) : ℤ) * Y ^ k * 1 ≤ Y ^ (k + 1) := by
    rw [pow_succ]; simp only [idealMvPowerSeries_2, Fintype.card_sum, Fintype.card_fin]; push_cast; nlinarith
  have h0 : (0 : ℤ) ≤ Y ^ (k + 1) := pow_nonneg hY _
  have hc' : |-c| ≤ Y ^ (k + 1) := by rw [abs_neg]; exact hc.trans hKle
  exact reindexInProof _ _ (fromBlocksInProof_19 (matrixInProof_805 ha hKle) (fromColsInProof_2 (matrixInProof_551 h0) (matrixInProof_805 hvImpl hKle))
    (fromRowsInProof_2 (matrixAbsAddLe (matrixInProof_805 hSubmoduleIdentity_5 hIdealEqBy_2)) (matrixInProof_551 h0))
    (fromBlocksInProof_19 (diagonalGt h0 hc') (matrixInProof_805 hS hKle) (matrixInProof_551 h0) (diagonalGt h0 (hc.trans hKle))))
end

theorem tMembership_9 {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (s : Set V) (f : V → W) (T : Submodule ℚ W) (h0 : f 0 = 0) (haddImpl : ∀ x y, f (x + y) = f x + f y)
    (hsmulImpl : ∀ (t : ℚ) x, f (t • x) = t • f x) (hs : ∀ x ∈ s, f x ∈ T) : ∀ x ∈ Submodule.span ℚ s, f x ∈ T := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => rw [h0]; exact T.zero_mem
  | add x y _ _ hx hy => rw [haddImpl]; exact T.add_mem hx hy
  | smul t x _ hx => rw [hsmulImpl]; exact T.smul_mem t hx

theorem submoduleSpanInProof_4 {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N' : ℕ} {Z : Matrix m n ℚ} (t : ℚ) (ht : t ≠ 0)
    (hZImpl : Z ∈ U) (B : Matrix m n ℤ) (hB : ∀ i j, |B i j| ≤ (N' : ℤ)) (hBZ : B.map Int.cast = t • Z) :
    Z ∈ Submodule.span ℚ {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N') ∧ B.map (Int.cast : ℤ → ℚ) = A} := by
  have hmem : t • Z ∈ Submodule.span ℚ {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N') ∧
      B.map (Int.cast : ℤ → ℚ) = A} :=
    Submodule.subset_span ⟨U.smul_mem t hZImpl, B, hB, hBZ⟩
  have := Submodule.smul_mem _ t⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ ht, one_smul] at this

theorem mulIdentity_610 {g r : ℕ} (s s' : ℚ) (p p' : subringInProof_9 g r ℚ) : bkImpl (s • p) (s' • p') = (s * s') • bkImpl p p' := by
  simp only [bkImpl, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul]
  congr 2 <;> ring

theorem valueEqZero_73 {g r : ℕ} (p : subringInProof_9 g r ℚ) : bkImpl p 0 = 0 := by simp [bkImpl]

theorem submonoidInProof_27 {g : ℕ} : SubringIsHomogeneousOneData (0 : matrixSymplecticGroup g ℚ) := by simp [SubringIsHomogeneousOneData]

theorem powBoundInProof_696 (g r N : ℕ) {k : ℕ} (hk : k ≤ 8) :
    (((2 * (g + r) + 2 : ℕ) : ℤ) * ((N : ℤ) + 2)) ^ k ≤ (((N + 2) ^ ((2 * (g + r) + 2 + 1) * 8) : ℕ) : ℤ) := by
  set C := 2 * (g + r) + 2
  have h1 : C < 2 ^ C := by
    first
      | exact Nat.lt_two_pow_self
      | exact Nat.nLtPow C
      | exact Nat.lt_pow_self (by norm_num) C
  have h2 : (C : ℤ) ≤ ((N : ℤ) + 2) ^ C := by
    have h3 : (C : ℤ) ≤ 2 ^ C := by exact_mod_cast h1.le
    refine h3.trans ?_
    exact pow_le_pow_left₀ (by norm_num) (by linarith [(Nat.cast_nonneg N : (0 : ℤ) ≤ N)]) C
  have hN : (1 : ℤ) ≤ (N : ℤ) + 2 := by linarith [(Nat.cast_nonneg N : (0 : ℤ) ≤ N)]
  have hY : (C : ℤ) * ((N : ℤ) + 2) ≤ ((N : ℤ) + 2) ^ (C + 1) := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_right h2 (by linarith)
  have hHahnSeriesIdentity : (1 : ℤ) ≤ (C : ℤ) * ((N : ℤ) + 2) := by
    have : (1 : ℤ) ≤ C := by simp [C]; omega
    nlinarith
  push_cast
  calc ((C : ℤ) * ((N : ℤ) + 2)) ^ k ≤ ((C : ℤ) * ((N : ℤ) + 2)) ^ 8 := pow_le_pow_right₀ hHahnSeriesIdentity hk
    _ ≤ (((N : ℤ) + 2) ^ (C + 1)) ^ 8 := pow_le_pow_left₀ (by linarith) hY 8
    _ = ((N : ℤ) + 2) ^ ((C + 1) * 8) := by rw [← pow_mul]

theorem subringInProof_215 (h1 : OptimalSubvarieties.SubringSubalgebraCondition) (h2 : OptimalSubvarieties.CharZeroSymplecticGroupCondition) : OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition.SubmoduleSubalgebraCondition_3 := by
  intro g r
  have hConjSmul := (h1 g r).1 ℚ
  have hmkImpl := (h1 g r).2.2.2
  obtain ⟨-, hConjSmul_3, hConjSmul_2⟩ := (h2 g r).1 ℚ
  have subringEqFromBlocks_2 : analyticAtIdentity (0 : ℚ) (0 : matrixSymplecticGroup g ℚ) (0 : subringInProof_9 g r ℚ) 0 = 0 := by
    have := (hConjSmul 0 0 1 0 0 0 0 0 0).1; simpa using this
  have mulIdentity_42 : ∀ (t c : ℚ) (a : matrixSymplecticGroup g ℚ) (v : subringInProof_9 g r ℚ) (S : subalgebraInProof_3 r ℚ), t • analyticAtIdentity c a v S = analyticAtIdentity (t * c) (t • a) (t • v) (t • S) := by
    intro t c a v S
    have := (hConjSmul 0 c t 0 a 0 v 0 S).1; rw [subringEqFromBlocks_2, zero_add] at this; simpa using this
  have addIdentity_33 : ∀ (c c' : ℚ) (a a' : matrixSymplecticGroup g ℚ) (v v' : subringInProof_9 g r ℚ) (S S' : subalgebraInProof_3 r ℚ), analyticAtIdentity c a v S + analyticAtIdentity c' a' v' S' = analyticAtIdentity (c + c') (a + a') (v + v') (S + S') := by
    intro c c' a a' v v' S S'
    have := (hConjSmul c c' 1 a a' v v' S S').1; simpa using this
  set C := 2 * (g + r) + 2 with hC
  refine ⟨(C + 1) * 8, ?_, ?_⟩
  ·
    intro N q V₀ S₀ 𝔥 matrixInProof_20 L 𝔮 hG
    obtain ⟨hq0Impl, hNatDegreeBound, -, locInl, hCardIdentity_4, hTypeInProof_8, hSubsetAdjoinIdentity, hLowIff, hMatrixBound_2, hL⟩ := hG
    set Y : ℤ := (C : ℤ) * ((N : ℤ) + 2) with hY
    have inlInr : (0 : ℤ) ≤ N := Nat.cast_nonneg N
    have submoduleMatrix_8 : (2 : ℤ) ≤ C := by simp [hC]; omega
    have hY0Impl : 0 ≤ Y := by positivity
    have hHahnSeriesIdentity : 1 ≤ Y := by nlinarith
    have hOneIdentity_12 : 2 ≤ Y := by nlinarith
    have hNLePow_3 : (N : ℤ) ≤ Y := by nlinarith
    have hPowBound_79 : (q : ℤ) ≤ N := by exact_mod_cast hNatDegreeBound
    have hConstantCoeffEqZero_2 : (0 : ℤ) < q := by exact_mod_cast hq0Impl
    have coreInProof_93 : 2 * (N : ℤ) ≤ Y := by nlinarith
    have hMulMemDep : (2 * g + 1 : ℤ) ≤ Y := by simp only [hY, hC]; push_cast; nlinarith
    have hcard : (Fintype.card (idealMvPowerSeries_2 g) : ℤ) ≤ Y := by
      simp only [idealMvPowerSeries_2, Fintype.card_sum, Fintype.card_fin]; simp only [hY, hC]; push_cast; nlinarith
    have hJImpl : SubmonoidCondition_8 (Y ^ 0) (J (Fin g) ℤ) := by rw [pow_zero]; exact matrixOneApply_2
    have hPowEqPowOne_4 : SubmonoidCondition_8 (Y ^ 1) V₀ := fun i j => by rw [pow_one]; exact (locInl i j).trans hNLePow_3
    have hPowEqPowOne_3 : SubmonoidCondition_8 (Y ^ 1) S₀ := fun i j => by rw [pow_one]; exact (hCardIdentity_4 i j).trans hNLePow_3
    have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq0Impl.ne'
    set b : subringInProof_9 g r ℚ := OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition.algebraMapIdentity_5 q V₀ with hb
    set c : subalgebraInProof_3 r ℚ := OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition.algebraMapIdentity_5 q S₀ with hc
    have hVbImpl : V₀.map (Int.cast : ℤ → ℚ) = (q : ℚ) • b := by
      rw [hb, OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition.algebraMapIdentity_5, smul_smul, mul_inv_cancel₀ hqQ, one_smul]
    have hSc : S₀.map (Int.cast : ℤ → ℚ) = (q : ℚ) • c := by
      rw [hc, OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition.algebraMapIdentity_5, smul_smul, mul_inv_cancel₀ hqQ, one_smul]
    obtain ⟨-, hprodImpl, hconj⟩ := hConjSmul_2 1 (one_mem _) b c
    have hIsIntegralIdentity_6 : mulMembership 1 b c * mulMembership 1 (-b) (-c) = 1 := by
      rw [hprodImpl]; simp [bkImpl, hConjSmul_3]
    have hMulMembershipIdentity_2 : mulMembership 1 (-b) (-c) * mulMembership 1 b c = 1 := by
      obtain ⟨-, hEquivIdentity_3, -⟩ := hConjSmul_2 1 (one_mem _) (-b) (-c)
      rw [hEquivIdentity_3]; simp [bkImpl, hConjSmul_3]
    have hinv : (mulMembership 1 b c)⁻¹ = mulMembership 1 (-b) (-c) := Matrix.inv_eq_right_inv hIsIntegralIdentity_6
    have hφ : ∀ (t : ℚ) (a : matrixSymplecticGroup g ℚ) (v : subringInProof_9 g r ℚ) (S : subalgebraInProof_3 r ℚ), SubringIsHomogeneousOneData a → mulMembership 1 b c * analyticAtIdentity t a v S * (mulMembership 1 b c)⁻¹ =
        analyticAtIdentity t a (v - a * b + t • b) (S + bkImpl b v - (2 : ℚ)⁻¹ • bkImpl b (a * b) + (2 * t) • c) := by
      intro t a v S ha
      rw [hconj t a v S ha, Matrix.mul_assoc, hinv, hIsIntegralIdentity_6, Matrix.mul_one]
      simp
    have hmkT := (hmkImpl true 𝔥 matrixInProof_20 L hTypeInProof_8).1
    have hSMembership_6 : ∀ (t : ℚ) (a : matrixSymplecticGroup g ℚ) (v : subringInProof_9 g r ℚ) (S : subalgebraInProof_3 r ℚ), a ∈ 𝔥 → v ∈ matrixInProof_20 → S ∈ L →
        mulMembership 1 b c * analyticAtIdentity t a v S * (mulMembership 1 b c)⁻¹ ∈ 𝔮.toSubmodule := by
      intro t a v S ha hvImpl hS
      exact (hSubsetAdjoinIdentity _).1 ((hmkT _).2 ⟨t, by simp, a, ha, v, hvImpl, S, hS, rfl⟩)
    have hbdImpl : ∀ {k : ℕ} (M : matrixSymplecticGroup (g + r) ℤ), k ≤ 8 → SubmonoidCondition_8 (Y ^ k) M →
        ∀ i j, |M i j| ≤ (((N + 2) ^ ((C + 1) * 8) : ℕ) : ℤ) :=
      fun M hk h i j => (h i j).trans (powBoundInProof_696 g r N hk)
    have hMulMembershipIdentity : ∀ P Q : matrixSymplecticGroup (g + r) ℚ, mulMembership 1 b c * (P + Q) * (mulMembership 1 b c)⁻¹ =
        mulMembership 1 b c * P * (mulMembership 1 b c)⁻¹ + mulMembership 1 b c * Q * (mulMembership 1 b c)⁻¹ := by
      intro P Q; simp [Matrix.mul_add, Matrix.add_mul]
    have conj_smul : ∀ (t : ℚ) (P : matrixSymplecticGroup (g + r) ℚ), mulMembership 1 b c * (t • P) * (mulMembership 1 b c)⁻¹ =
        t • (mulMembership 1 b c * P * (mulMembership 1 b c)⁻¹) := by
      intro t P; simp [Matrix.mul_smul, Matrix.smul_mul]
    have conjEqZero : mulMembership 1 b c * (0 : matrixSymplecticGroup (g + r) ℚ) * (mulMembership 1 b c)⁻¹ = 0 := by simp
    intro A hA
    have eqvInProof_52 : mulMembership 1 b c * (mulMembership 1 (-b) (-c) * A * mulMembership 1 b c) * (mulMembership 1 b c)⁻¹ = A := by
      rw [hinv]; simp only [← Matrix.mul_assoc]; rw [hIsIntegralIdentity_6, Matrix.one_mul, Matrix.mul_assoc, hIsIntegralIdentity_6, Matrix.mul_one]
    have hUnderIdentity : mulMembership 1 (-b) (-c) * A * mulMembership 1 b c ∈ mk true 𝔥 matrixInProof_20 L := (hSubsetAdjoinIdentity _).2 (by rw [eqvInProof_52]; exact hA)
    obtain ⟨t, -, a, ha, v, hvImpl, S, hS, hXe⟩ := (hmkT _).1 hUnderIdentity
    have hdec : analyticAtIdentity t a v S = t • analyticAtIdentity 1 0 0 0 + analyticAtIdentity 0 a 0 0 + analyticAtIdentity 0 0 v 0 + analyticAtIdentity 0 0 0 S := by
      rw [mulIdentity_42, addIdentity_33, addIdentity_33, addIdentity_33]; simp
    rw [← eqvInProof_52, hXe, hdec, hMulMembershipIdentity, hMulMembershipIdentity, hMulMembershipIdentity, conj_smul]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) ?_) ?_) ?_
    ·
      refine submoduleSpanInProof_4 (q : ℚ) hqQ (hSMembership_6 1 0 0 0 𝔥.zero_mem matrixInProof_20.zero_mem L.zero_mem) (reindexFromBlocks_3 q 0 V₀ ((2 : ℤ) • S₀)) ?_ ?_
      · have hPowEqLeRfl : SubmonoidCondition_8 (Y ^ 2) ((2 : ℤ) • S₀) := powAddPowNonneg hY0Impl 2 (by rw [pow_one]; norm_num; linarith) hPowEqPowOne_3
        refine hbdImpl _ (show 3 ≤ 8 by norm_num) (powNonnegCard hY0Impl hMulMemDep ?_ (matrixInProof_551 (pow_nonneg hY0Impl 2)) (matrixPowLePowRight hHahnSeriesIdentity hPowEqPowOne_4 (by norm_num)) hPowEqLeRfl)
        rw [abs_of_pos hConstantCoeffEqZero_2]; nlinarith
      · rw [castIdentity_20, hφ 1 0 0 0 submonoidInProof_27, mulIdentity_42, hVbImpl, castIdentity_28, hSc]
        congr 1 <;> simp [bkImpl] <;> module
    ·
      refine tMembership_9 _ (fun a => mulMembership 1 b c * analyticAtIdentity 0 a 0 0 * (mulMembership 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ a (hLowIff ha)
      · beta_reduce; rw [subringEqFromBlocks_2]; exact conjEqZero
      · intro x y; beta_reduce; rw [← hMulMembershipIdentity, addIdentity_33]; simp
      · intro s x; beta_reduce; rw [← conj_smul, mulIdentity_42]; simp
      rintro a₀ ⟨ha₀, A₀, hA₀, rfl⟩
      have hPowEqPowOne_5 : SubmonoidCondition_8 (Y ^ 1) A₀ := fun i j => by rw [pow_one]; exact (hA₀ i j).trans hNLePow_3
      refine submoduleSpanInProof_4 (2 * (q : ℚ) ^ 2) (by positivity) (hSMembership_6 0 _ 0 0 ha₀ matrixInProof_20.zero_mem L.zero_mem)
        (reindexFromBlocks_3 0 ((2 * (q : ℤ) ^ 2) • A₀) (-((2 * (q : ℤ)) • (A₀ * V₀))) (-matrixInProof_325 V₀ (A₀ * V₀))) ?_ ?_
      · have hstrictImpl : SubmonoidCondition_8 (Y ^ 3) (A₀ * V₀) := matrixCard_7 hY0Impl hcard hPowEqPowOne_5 hPowEqPowOne_4
        have h1Impl : SubmonoidCondition_8 (Y ^ 7) ((2 * (q : ℤ) ^ 2) • A₀) := matrixPowLePowRight hHahnSeriesIdentity (powAddPowNonneg hY0Impl _ (by
          rw [abs_of_pos (by positivity)]; nlinarith) hPowEqPowOne_5 : SubmonoidCondition_8 (Y ^ (2 + 1)) _) (by norm_num)
        have h2' : SubmonoidCondition_8 (Y ^ 7) (-((2 * (q : ℤ)) • (A₀ * V₀))) := matrixAbsAddLe (matrixPowLePowRight hHahnSeriesIdentity (powAddPowNonneg hY0Impl _ (by
          rw [pow_one, abs_of_pos (by positivity)]; nlinarith) hstrictImpl : SubmonoidCondition_8 (Y ^ (1 + 3)) _) (by norm_num))
        have hPowEqHcard : SubmonoidCondition_8 (Y ^ 6) ((A₀ * V₀)ᵀ * J (Fin g) ℤ * V₀) :=
          matrixCard_7 hY0Impl hcard (matrixCard_7 hY0Impl hcard (matrixAbsAddLe_2 hstrictImpl) hJImpl) hPowEqPowOne_4
        have hPowEqMatrixCard : SubmonoidCondition_8 (Y ^ 6) (V₀ᵀ * J (Fin g) ℤ * (A₀ * V₀)) :=
          matrixCard_7 hY0Impl hcard (matrixCard_7 hY0Impl hcard (matrixAbsAddLe_2 hPowEqPowOne_4) hJImpl) hstrictImpl
        have h3Impl : SubmonoidCondition_8 (Y ^ 7) (-matrixInProof_325 V₀ (A₀ * V₀)) := matrixAbsAddLe (matrixPowSucc hOneIdentity_12 hPowEqHcard hPowEqMatrixCard)
        exact hbdImpl _ (show 8 ≤ 8 by norm_num) (powNonnegCard hY0Impl hMulMemDep (by simp; positivity) h1Impl h2' h3Impl)
      · rw [castIdentity_20, hφ 0 _ 0 0 (hTypeInProof_8.1 _ ha₀), mulIdentity_42, castIdentity_28, castIdentity_18, castIdentity_28, castIdentity_25, castIdentity_18,
          castIdentity_19, castIdentity_25, hVbImpl]
        congr 1
        · simp
        · push_cast; rfl
        · erw [Matrix.mul_smul]; push_cast; module
        · erw [Matrix.mul_smul]; rw [mulIdentity_610, valueEqZero_73]; push_cast; module
    ·
      refine tMembership_9 _ (fun v => mulMembership 1 b c * analyticAtIdentity 0 0 v 0 * (mulMembership 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ v (hMatrixBound_2 hvImpl)
      · beta_reduce; rw [subringEqFromBlocks_2]; exact conjEqZero
      · intro x y; beta_reduce; rw [← hMulMembershipIdentity, addIdentity_33]; simp
      · intro s x; beta_reduce; rw [← conj_smul, mulIdentity_42]; simp
      rintro v₁ ⟨hv₁, V₁, hV₁, rfl⟩
      have hPowEqPowOne_2 : SubmonoidCondition_8 (Y ^ 1) V₁ := fun i j => by rw [pow_one]; exact (hV₁ i j).trans hNLePow_3
      refine submoduleSpanInProof_4 (q : ℚ) hqQ (hSMembership_6 0 0 _ 0 𝔥.zero_mem hv₁ L.zero_mem) (reindexFromBlocks_3 0 0 ((q : ℤ) • V₁) (matrixInProof_325 V₀ V₁)) ?_ ?_
      · have h1Impl : SubmonoidCondition_8 (Y ^ 5) ((q : ℤ) • V₁) := matrixPowLePowRight hHahnSeriesIdentity (powAddPowNonneg hY0Impl _ (by
          rw [pow_one, abs_of_pos hConstantCoeffEqZero_2]; linarith) hPowEqPowOne_2 : SubmonoidCondition_8 (Y ^ (1 + 1)) _) (by norm_num)
        have hPowEqHcard : SubmonoidCondition_8 (Y ^ 4) (V₁ᵀ * J (Fin g) ℤ * V₀) := matrixCard_7 hY0Impl hcard (matrixCard_7 hY0Impl hcard (matrixAbsAddLe_2 hPowEqPowOne_2) hJImpl) hPowEqPowOne_4
        have hPowEqMatrixCard : SubmonoidCondition_8 (Y ^ 4) (V₀ᵀ * J (Fin g) ℤ * V₁) := matrixCard_7 hY0Impl hcard (matrixCard_7 hY0Impl hcard (matrixAbsAddLe_2 hPowEqPowOne_4) hJImpl) hPowEqPowOne_2
        exact hbdImpl _ (show 6 ≤ 8 by norm_num) (powNonnegCard hY0Impl hMulMemDep (by simp; positivity) (matrixInProof_551 (pow_nonneg hY0Impl 5)) h1Impl
          (matrixPowSucc hOneIdentity_12 hPowEqHcard hPowEqMatrixCard))
      · rw [castIdentity_20, hφ 0 0 _ 0 submonoidInProof_27, mulIdentity_42, castIdentity_28, castIdentity_19, hVbImpl]
        congr 1
        · simp
        · simp
        · simp
        · rw [← one_smul ℚ (V₁.map (Int.cast : ℤ → ℚ)), mulIdentity_610]; simp [bkImpl]
    ·
      refine tMembership_9 _ (fun S => mulMembership 1 b c * analyticAtIdentity 0 0 0 S * (mulMembership 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ S (hL hS)
      · beta_reduce; rw [subringEqFromBlocks_2]; exact conjEqZero
      · intro x y; beta_reduce; rw [← hMulMembershipIdentity, addIdentity_33]; simp
      · intro s x; beta_reduce; rw [← conj_smul, mulIdentity_42]; simp
      rintro S₁ ⟨hS₁, S₂, hS₂, rfl⟩
      have hPowEqPowOne_6 : SubmonoidCondition_8 (Y ^ 1) S₂ := fun i j => by rw [pow_one]; exact (hS₂ i j).trans hNLePow_3
      refine submoduleSpanInProof_4 1 one_ne_zero (hSMembership_6 0 0 0 _ 𝔥.zero_mem matrixInProof_20.zero_mem hS₁) (reindexFromBlocks_3 0 0 0 S₂) ?_ ?_
      · exact hbdImpl _ (show 2 ≤ 8 by norm_num) (powNonnegCard hY0Impl hMulMemDep (by rw [abs_zero]; exact pow_nonneg hY0Impl _) (matrixInProof_551 (pow_nonneg hY0Impl 1))
          (matrixInProof_551 (pow_nonneg hY0Impl 1)) hPowEqPowOne_6)
      · rw [castIdentity_20, hφ 0 0 0 _ submonoidInProof_27, one_smul]; simp [bkImpl]
  ·
    intro N γ 𝔮 lieInProof_139 hγ hIsLtIdentity hSubsetAdjoinIdentity hS'
    set Y : ℤ := (C : ℤ) * ((N : ℤ) + 2) with hY
    have inlInr : (0 : ℤ) ≤ N := Nat.cast_nonneg N
    have submoduleMatrix_8 : (2 : ℤ) ≤ C := by simp [hC]; omega
    have hY0Impl : 0 ≤ Y := by positivity
    have hNLePow_3 : (N : ℤ) ≤ Y := by nlinarith
    have hcard : (Fintype.card (idealMvPowerSeries_2 (g + r)) : ℤ) ≤ Y := by
      simp only [idealMvPowerSeries_2, Fintype.card_sum, Fintype.card_fin]; push_cast; simp only [hC] at hY ⊢; push_cast at hY ⊢; nlinarith
    have hMDistinct : SubmonoidCondition_8 (Y ^ 1) γ.1 := fun i j => by
      have := hγ i j; rw [Int.norm_eq_abs] at this
      have : |γ.1 i j| ≤ (N : ℤ) := by exact_mod_cast this
      rw [pow_one]; exact this.trans hNLePow_3
    have hSubmonoidConditionIdentity : SubmonoidCondition_8 (Y ^ 1) γ⁻¹.1 := fun i j => by
      have := hIsLtIdentity i j; rw [Int.norm_eq_abs] at this
      have : |γ⁻¹.1 i j| ≤ (N : ℤ) := by exact_mod_cast this
      rw [pow_one]; exact this.trans hNLePow_3
    have hZImpl : γ⁻¹.1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
    have hZModIdentity_15 : derivationInProof γ⁻¹.1 * derivationInProof γ.1 = 1 := by
      rw [show derivationInProof γ⁻¹.1 * derivationInProof γ.1 = (γ⁻¹.1 * γ.1).map (Int.cast : ℤ → ℚ) from (castIdentity_25 _ _).symm, hZImpl]
      ext i j; rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    have hZ' : γ.1 * γ⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
    have hZModIdentity_14 : derivationInProof γ.1 * derivationInProof γ⁻¹.1 = 1 := by
      rw [show derivationInProof γ.1 * derivationInProof γ⁻¹.1 = (γ.1 * γ⁻¹.1).map (Int.cast : ℤ → ℚ) from (castIdentity_25 _ _).symm, hZ']
      ext i j; rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    have hinv : (derivationInProof γ.1)⁻¹ = derivationInProof γ⁻¹.1 := Matrix.inv_eq_left_inv hZModIdentity_15
    intro A hA
    have hA' : derivationInProof γ.1 * A * (derivationInProof γ.1)⁻¹ ∈ lieInProof_139.toSubmodule := (hSubsetAdjoinIdentity A).1 hA
    have hback : derivationInProof γ⁻¹.1 * (derivationInProof γ.1 * A * (derivationInProof γ.1)⁻¹) * derivationInProof γ.1 = A := by
      rw [hinv]; simp only [← Matrix.mul_assoc]; rw [hZModIdentity_15, Matrix.one_mul, Matrix.mul_assoc, hZModIdentity_15, Matrix.mul_one]
    rw [← hback]
    refine tMembership_9 _ (fun X => derivationInProof γ⁻¹.1 * X * derivationInProof γ.1) _
      (by simp) (fun x y => by simp [Matrix.mul_add, Matrix.add_mul])
      (fun t x => by simp [Matrix.mul_smul, Matrix.smul_mul]) ?_ _ (hS' hA')
    · rintro X ⟨hX, B, hB, rfl⟩
      have matrixInProof_88 : SubmonoidCondition_8 (Y ^ 1) B := fun i j => by rw [pow_one]; exact (hB i j).trans hNLePow_3
      refine submoduleSpanInProof_4 1 one_ne_zero ?_ (γ⁻¹.1 * B * γ.1) ?_ ?_
      · show _ ∈ 𝔮
        refine (hSubsetAdjoinIdentity _).2 ?_
        rw [hinv]; simp only [← Matrix.mul_assoc]; rw [hZModIdentity_14, Matrix.one_mul, Matrix.mul_assoc, hZModIdentity_14, Matrix.mul_one]
        exact hX
      · intro i j
        have hb := matrixCard_7 hY0Impl hcard (matrixCard_7 hY0Impl hcard hSubmonoidConditionIdentity matrixInProof_88) hMDistinct i j
        exact hb.trans (powBoundInProof_696 g r N (by norm_num))
      · rw [one_smul, castIdentity_25, castIdentity_25]; rfl
end OptimalSubvarieties.submonoidInProof_9
