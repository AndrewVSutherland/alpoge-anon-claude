import P.TranscendenceValuations.ProjectiveEndomorphisms.ValueGroupDegree
import P.TranscendenceValuations.ProjectiveEndomorphisms.LengthSingletonLengthAppend
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace DynamicalSmallPoints.ContainsSpecialLinearImpl.CardToMultisetToFinsuppTheory
open ProjectiveDynamics MvPolynomial Module ValuationHeightToolkit DynamicalSmallPoints.ContainsSpecialLinearImpl
noncomputable section
variable {κ K : Type} [Field κ] [CharZero κ] [Field K] [Algebra κ K] {ν : ℕ} {y : Fin ν → K} {D : Fin ν → Derivation κ K K}

theorem sumIdentity_678 {ι : Type} (M : ι → K) (D' : ι → Derivation κ K K) (s : Finset ι) (g : K) :
    (∑ c ∈ s, M c • D' c) g = ∑ c ∈ s, M c * D' c g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert c s hc ih =>
    rw [Finset.sum_insert hc, Finset.sum_insert hc, Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]

theorem derivationEqMul_3 (hy : IsTranscendenceBasis κ y) (hD : ∀ a b, D a (y b) = if a = b then 1 else 0) {u : Fin ν → K}
    (hu : arithmeticEqMvPolynomial D u ≠ 0) : ∃ D' : Fin ν → Derivation κ K K, (∀ a b, D' a (u b) = if a = b then 1 else 0) ∧ TopComapBoundConstData D' ∧
      ∀ u', arithmeticEqMvPolynomial D u' = arithmeticEqMvPolynomial D u * arithmeticEqMvPolynomial D' u' := by
  classical
  set M : Matrix (Fin ν) (Fin ν) K := Matrix.of fun a b => D a (u b) with hM
  have hdetImpl : IsUnit M.det := isUnit_iff_ne_zero.mpr hu
  set Q := M⁻¹ with hQ
  have hQdisj : Q * M = 1 := Matrix.nonsing_inv_mul M hdetImpl
  have logInProof_165 : M * Q = 1 := Matrix.mul_nonsing_inv M hdetImpl
  have hSpanGtWithLp : ∀ a b, (∑ c, Q a c • D c) (u b) = if a = b then 1 else 0 := by
    intro a b
    rw [sumIdentity_678]
    have := congrFun (congrFun hQdisj a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    exact this
  refine ⟨fun a => ∑ c, Q a c • D c, hSpanGtWithLp, ?_, ?_⟩
  · intro a b g
    show (∑ c, Q a c • D c) ((∑ c, Q b c • D c) g) = (∑ c, Q b c • D c) ((∑ c, Q a c • D c) g)
    set E := ⁅(∑ c, Q a c • D c), (∑ c, Q b c • D c)⁆ with hBallIdentity_2
    have squarefreeInProof_10 : ∀ b', E (u b') = 0 := by
      intro b'
      rw [hBallIdentity_2, Derivation.commutator_apply, hSpanGtWithLp a b', hSpanGtWithLp b b']
      split_ifs <;> simp
    let e : Fin ν → K := fun c => E (y c)
    have h0 : Matrix.vecMul e M = 0 := by
      funext b'
      show ∑ c, E (y c) * D c (u b') = 0
      rw [← (derivationEqSum_3 hy hD).2 E (u b')]
      exact squarefreeInProof_10 b'
    have he : e = Matrix.vecMul (Matrix.vecMul e M) Q := by
      rw [Matrix.vecMul_vecMul, logInProof_165, Matrix.vecMul_one]
    rw [h0, Matrix.zero_vecMul] at he
    have naturalInProof_39 : E g = 0 := by
      rw [(derivationEqSum_3 hy hD).2 E g]
      have : ∀ c, E (y c) = 0 := fun c => congrFun he c
      simp [this]
    rw [hBallIdentity_2, Derivation.commutator_apply, sub_eq_zero] at naturalInProof_39
    exact naturalInProof_39
  · intro u'
    have hm : (Matrix.of fun a b => (∑ c, Q a c • D c) (u' b)) = Q * Matrix.of fun a b => D a (u' b) := by
      ext a b
      rw [Matrix.of_apply, sumIdentity_678, Matrix.mul_apply]
      rfl
    show (Matrix.of fun a b => D a (u' b)).det = M.det * (Matrix.of fun a b => (∑ c, Q a c • D c) (u' b)).det
    rw [hm, Matrix.det_mul, ← mul_assoc, ← Matrix.det_mul, logInProof_165, Matrix.det_one, one_mul]

theorem powIdentity_831 (hD : ∀ a b, D a (y b) = if a = b then 1 else 0) (c : Fin (ν + 1)) :
    arithmeticEqMvPolynomial D (fun b => (Fin.cons 1 y : Fin (ν + 1) → K) (c.succAbove b) / (Fin.cons 1 y : Fin (ν + 1) → K) c) *
      (Fin.cons 1 y : Fin (ν + 1) → K) c ^ (ν + 1) = (-1) ^ (c : ℕ) := by
  have hy0 : ∀ b, y b ≠ 0 := fun b hb => by
    have h := hD b b
    rw [hb, map_zero, if_pos rfl] at h
    exact zero_ne_one h
  cases c using Fin.cases with
  | zero =>
    have e : arithmeticEqMvPolynomial D (fun b => (Fin.cons 1 y : Fin (ν + 1) → K) ((0 : Fin (ν + 1)).succAbove b) /
        (Fin.cons 1 y : Fin (ν + 1) → K) 0) = 1 := by
      unfold arithmeticEqMvPolynomial
      convert (Matrix.det_one : (1 : Matrix (Fin ν) (Fin ν) K).det = 1) using 2
      ext a b
      simp [hD, Matrix.one_apply]
    rw [e]
    simp
  | succ c' =>
    obtain ⟨n, rfl⟩ : ∃ n, ν = n + 1 := ⟨ν - 1, by have := c'.2; omega⟩
    have ht0Impl : y c' ≠ 0 := hy0 c'
    have hxc : (Fin.cons 1 y : Fin (n + 1 + 1) → K) c'.succ = y c' := Fin.cons_succ _ _ _
    rw [hxc]
    have e : arithmeticEqMvPolynomial D (fun b => (Fin.cons 1 y : Fin (n + 1 + 1) → K) (c'.succ.succAbove b) / y c') =
        (-1) ^ (c' : ℕ) * (-((y c')⁻¹ ^ 2)) * ((y c')⁻¹ ^ n) := by
      unfold arithmeticEqMvPolynomial
      rw [Matrix.det_succ_column_zero, Finset.sum_eq_single c']
      · have hminImpl : (Matrix.of fun a b => D a ((Fin.cons 1 y : Fin (n + 1 + 1) → K) (c'.succ.succAbove b) / y c')).submatrix
            c'.succAbove Fin.succ = (y c')⁻¹ • (1 : Matrix (Fin n) (Fin n) K) := by
          ext a b
          have hNeInProof : c'.succAbove a ≠ c' := Fin.succAbove_ne c' a
          simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.succ_succAbove_succ, Fin.cons_succ,
            Derivation.leibniz_div, smul_eq_mul, hD, if_neg hNeInProof, Fin.succAbove_right_inj, Matrix.smul_apply,
            Matrix.one_apply, mul_zero, sub_zero]
          split_ifs <;> simp only [mul_one, mul_zero, sub_zero, zero_mul] <;> field_simp
        rw [hminImpl, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
        simp only [Matrix.of_apply, Fin.succ_succAbove_zero, Fin.cons_zero, Derivation.leibniz_div, smul_eq_mul,
          Derivation.map_one_eq_zero, hD, if_pos rfl, ↓reduceIte]
        ring
      · intro i _ hi
        simp [Fin.succ_succAbove_zero, Derivation.leibniz_div, hD, hi]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [e, Fin.val_succ, pow_succ]
    have h2 : (y c')⁻¹ ^ (2 + n) * y c' ^ (2 + n) = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ht0Impl)]
    linear_combination (-(-1 : K) ^ (c' : ℕ)) * h2

theorem algebraMapIdentity_150 (D' : Fin ν → Derivation κ K K) (a : κ) (l : List (Fin ν)) (hl : l ≠ []) :
    aevalEqPolynomial D' l (algebraMap κ K a) = 0 := by
  induction l with
  | nil => exact absurd rfl hl
  | cons i l ih =>
    rw [toMultisetEq]
    by_cases h : l = []
    · subst h
      rw [gIdentity_27]
      exact (D' i).map_algebraMap a
    · rw [ih h, map_zero]
theorem toMultisetEqDegree_3 (α : Fin ν →₀ ℕ) : α.toMultiset.toList.length = α.degree := by
  rw [Multiset.length_toList, Finsupp.card_toMultiset, Finsupp.degree_apply]
  rfl
theorem prodEqDegree_2 (ρ : K) (α : Fin ν →₀ ℕ) : (α.prod fun _ m => ρ ^ m) = ρ ^ α.degree := by
  rw [Finsupp.degree_apply, Finsupp.prod]
  exact Finset.prod_pow_eq_pow_sum _ _ _
theorem existsSubmoduleAlgebraMap {D' : Fin ν → Derivation κ K K} (h : TopComapBoundConstData D') (ρ : K) : ∃ T : K →+* submoduleInProof_10 ν K,
    (∀ a : κ, T (algebraMap κ K a) = MvPowerSeries.C (algebraMap κ K a)) ∧ (∀ g, (T g).coeff 0 = g) ∧
    (∀ g a, (T g).coeff (Finsupp.single a 1) = ρ * D' a g) ∧ ∀ (O : ValuationSubring K) (N : ℕ) (g : K), (∀ q : ℚ, (q : K) ∈ O) →
      (∀ l : List (Fin ν), l.length ≤ N → O.valuation (ρ ^ l.length * aevalEqPolynomial D' l g) ≤ 1) → Bd O N (T g) 1 := by
  obtain ⟨powerSeries, hT0Impl⟩ := evalEqZero_17 (k := κ) h
  have := charZeroInProof_3 κ K
  have hc : ∀ g (α : Fin ν →₀ ℕ), MvPowerSeries.coeff α (powerSeries g) =
      aevalEqPolynomial D' α.toMultiset.toList g / ((α.prod fun _ n => n.factorial : ℕ) : K) := fun g α => by
    rw [eq_div_iff (prodNeZero_8 κ K α), mul_comm, hT0Impl]
  refine ⟨(MvPowerSeries.rescale (fun _ => ρ)).comp powerSeries, ?_, ?_, ?_, ?_⟩
  · intro a
    ext α
    rw [RingHom.comp_apply, MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_C, hc]
    by_cases hα : α = 0
    · subst hα
      simp [gIdentity_27]
    · simp only [hα, ↓reduceIte]
      rw [algebraMapIdentity_150 D' a _ (fun h' => hα (by simpa using congrArg Multiset.toFinsupp (Multiset.toList_eq_nil.mp h'))), zero_div, mul_zero]
  · intro g
    rw [RingHom.comp_apply, MvPowerSeries.coeff_rescale, hc]
    simp [gIdentity_27]
  · intro g a
    rw [RingHom.comp_apply, MvPowerSeries.coeff_rescale, hc, Finsupp.toMultiset_single]
    simp [toMultisetEq, gIdentity_27]
  · intro O N g hq hg α hα
    rw [RingHom.comp_apply, MvPowerSeries.coeff_rescale, hc, prodEqDegree_2, mul_div_assoc', div_eq_mul_inv]
    have h1 := hg α.toMultiset.toList (by rw [toMultisetEqDegree_3]; exact hα)
    rw [toMultisetEqDegree_3] at h1
    have h2 : (((α.prod fun _ n => n.factorial : ℕ) : K))⁻¹ ∈ O := by
      have := hq (((α.prod fun _ n => n.factorial : ℕ) : ℚ))⁻¹
      push_cast at this ⊢
      exact this
    exact (O.valuation_le_one_iff _).2 (mul_mem ((O.valuation_le_one_iff _).1 h1) h2)
theorem aevalEqProd (D₁ : Fin ν → Derivation κ K K) (u : Fin ν → K) :
    aevalInProof_3 D₁ u = (∏ i, (u i)⁻¹) * arithmeticEqMvPolynomial D₁ u := by
  rw [aevalInProof_3, arithmeticEqMvPolynomial, ← Matrix.det_mul_row]
  congr 1
  ext a i
  simp [div_eq_inv_mul]
theorem rightNeZeroOfMulLeftNeZeroOfMulNe (D₁ : Fin ν → Derivation κ K K) (u : Fin ν → K) (h : aevalInProof_3 D₁ u ≠ 0) :
    arithmeticEqMvPolynomial D₁ u ≠ 0 ∧ ∀ i, u i ≠ 0 := by
  rw [aevalEqProd] at h
  refine ⟨right_ne_zero_of_mul h, fun i hi => ?_⟩
  apply left_ne_zero_of_mul h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, inv_zero])
theorem valuationIdentity_194 (O : ValuationSubring K) (D₁ : Fin ν → Derivation κ K K) (u : Fin ν → K)
    (h : ∀ i, O.valuation (u i) = 1) : O.valuation (aevalInProof_3 D₁ u) = O.valuation (arithmeticEqMvPolynomial D₁ u) := by
  rw [aevalEqProd, map_mul, map_prod]
  simp [map_inv₀, h]
theorem valuationLeOne_9 (O : ValuationSubring K) (a b : K) (n : ℕ) (ha : a ≠ 0)
    (h : O.valuation b ≤ O.valuation a ^ (2 * n)) : O.valuation (((a ^ 2)⁻¹) ^ n * b) ≤ 1 := by
  have hvImpl : O.valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  rw [map_mul, map_pow, map_inv₀, map_pow]
  calc ((O.valuation a ^ 2)⁻¹) ^ n * O.valuation b ≤ ((O.valuation a ^ 2)⁻¹) ^ n * O.valuation a ^ (2 * n) :=
        by gcongr
    _ = 1 := by rw [inv_pow, ← pow_mul, inv_mul_cancel₀ (pow_ne_zero _ hvImpl)]
theorem evalEqZero_34 (T : K →+* submoduleInProof_10 ν K) (ρ : K) (D₁ : Fin ν → Derivation κ K K)
    (h0 : ∀ g, (T g).coeff 0 = g) (h1 : ∀ g a, (T g).coeff (Finsupp.single a 1) = ρ * D₁ a g)
    (r : Fin (ν + 1) → K) (c : Fin (ν + 1)) (hr : r c = 1) :
    (evalEqDerivation fun a => T (r a)).det = (-1) ^ (c : ℕ) * ρ ^ ν * arithmeticEqMvPolynomial D₁ (fun b => r (c.succAbove b)) := by
  rw [Matrix.det_succ_row _ c, Finset.sum_eq_single 0]
  · have mulLeAdd : (evalEqDerivation fun a => T (r a)) c 0 = 1 := by simp [evalEqDerivation, h0, hr]
    have hsub : (evalEqDerivation fun a => T (r a)).submatrix c.succAbove (0 : Fin (ν + 1)).succAbove =
        Matrix.transpose (ρ • Matrix.of fun a b => D₁ a      (r (c.succAbove b))) := by
      ext b i
      rw [Matrix.submatrix_apply, Matrix.transpose_apply,    Matrix.smul_apply, Fin.succAbove_zero]
      simp only [evalEqDerivation, Matrix.of_apply, Fin.cons_succ,    h1, smul_eq_mul]
    rw [mulLeAdd, hsub, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin]
    simp only [Fin.val_zero, add_zero, mul_one, arithmeticEqMvPolynomial]
    ring
  · intro j _ hj
    cases j using Fin.cases with
    | zero => exact absurd rfl hj
    | succ i => simp [evalEqDerivation, h1, hr]
  · intro h
    exact absurd (Finset.mem_univ _) h
theorem detEqSuccAbove (T : K →+* submoduleInProof_10 ν K) (ρ : K) (D₁ : Fin ν → Derivation κ K K)
    (h0 : ∀ g, (T g).coeff 0 = g) (h1 : ∀ g a, (T g).coeff (Finsupp.single a 1) = ρ * D₁ a g)
    (x : Fin (ν + 1) → K) (c : Fin (ν + 1)) (hc : x c ≠ 0) :
    (evalEqDerivation fun a => T (x a / x c)).det = (-1) ^ (c : ℕ) * ρ ^ ν * arithmeticEqMvPolynomial D₁ (fun b => x (c.succAbove b) / x c) :=
  evalEqZero_34 T ρ D₁ h0 h1 (fun a => x a / x c) c (div_self hc)
theorem oneLePow_36 (O : ValuationSubring K) (W r a b : O.ValueGroup) (j : ℕ)
    (h : W * r ^ (2 * ν) * a = 1) (hr : r ^ j ≤ b) (ha : a ≤ b) : 1 ≤ W ^ j * b ^ (j + 2 * ν) := by
  calc (1 : O.ValueGroup) = (W * r ^ (2 * ν) * a) ^ j := by rw [h, one_pow]
    _ = W ^ j * (r ^ j) ^ (2 * ν) * a ^ j := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (2 * ν) j]
    _ ≤ W ^ j * b ^ (2 * ν) * b ^ j := by gcongr
    _ = W ^ j * b ^ (j + 2 * ν) := by rw [pow_add, mul_assoc, mul_comm (b ^ (2 * ν))]

theorem existsCardGen (hy : IsTranscendenceBasis κ y) (hD : ∀ a b, D a (y b) = if a = b then 1 else 0) (S₀ : Set K)
    (hS : S₀.Finite) (N j : ℕ) (hj : 0 < j) (x : Fin (ν + 1) → K) (hx : x = Fin.cons 1 y) : ∃ U : Finset (Fin ν → K),
    (∀ u ∈ U, aevalInProof_3 D u ≠ 0) ∧ ∀ O : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ O) → ∀ c, (∀ a, x a / x c ∈ O) → ∃ u ∈ U,
      (∀ i, O.valuation (u i) = 1) ∧ ∃ T : K →+* submoduleInProof_10 ν K, (∀ a : κ, T (algebraMap κ K a) = MvPowerSeries.C (algebraMap κ K a)) ∧
        (∀ g, (T g).coeff 0 = g) ∧ (∀ a, Bd O N (T (x a / x c)) 1) ∧ (∀ g ∈ S₀, g ∈ O → Bd O N (T g) 1) ∧
        1 ≤ O.valuation (evalEqDerivation fun a => T (x a / x c)).det ^ j * O.valuation (aevalInProof_3 D u * x c ^ (ν + 1)) ^ (j + 2 * ν) := by
  classical
  subst hx
  set x : Fin (ν + 1) → K := Fin.cons 1 y with hxd
  have hy0 : ∀ b, y b ≠ 0 := fun b hb => by
    have h := hD b b
    rw [hb, map_zero, if_pos rfl] at h
    exact zero_ne_one h
  have hx0 : ∀ a, x a ≠ 0 := fun a => by
    refine Fin.cases ?_ (fun b => ?_) a
    · simp [x]
    · simp [x, hy0]
  have hjc : ∀ c : Fin (ν + 1), arithmeticEqMvPolynomial D (fun b => x (c.succAbove b) / x c) * x c ^ (ν + 1) = (-1) ^ (c : ℕ) :=
    fun c => powIdentity_831 hD c
  have hSuccAboveDistinct : ∀ c : Fin (ν + 1), arithmeticEqMvPolynomial D (fun b => x (c.succAbove b) / x c) ≠ 0 := fun c h => by
    have h' := hjc c
    rw [h, zero_mul] at h'
    exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero) h'.symm
  choose endInProof_3 hMatrixMatrixEqBy hLogEqBy_161 hLogEqBy_119 using
    (fun u hu => derivationEqMul_3 hy hD hu : ∀ u : Fin ν → K, arithmeticEqMvPolynomial D u ≠ 0 → ∃ D' : Fin ν → Derivation κ K K,
      (∀ a b, D' a (u b) = if a = b then 1 else 0) ∧ TopComapBoundConstData D' ∧ ∀ u', arithmeticEqMvPolynomial D u' = arithmeticEqMvPolynomial D u * arithmeticEqMvPolynomial D' u')
  obtain ⟨S', hS'⟩ : ∃ S' : Set K, S' = S₀ ∪ {1} ∪ Set.range (fun q : Fin (ν + 1) × Fin (ν + 1) => x q.1 / x q.2) :=
    ⟨_, rfl⟩
  have hHSIdentity_9 : S'.Finite := hS' ▸ (hS.union (Set.finite_singleton 1)).union (Set.finite_range _)
  have hHSIdentity_8 : (1 : K) ∈ S' := by rw [hS']; exact Or.inl (Or.inr rfl)
  have hHSIdentity_7 : ∀ a c, x a / x c ∈ S' := fun a c => by rw [hS']; exact Or.inr ⟨(a, c), rfl⟩
  have hHSIdentity : ∀ g ∈ S₀, g ∈ S' := fun g hg => by rw [hS']; exact Or.inl (Or.inl hg)
  choose rangeIoiDivisorsImage_2 succAboveInProof_6 succAboveInProof_4 using fun (u : Fin ν → K) (hu : arithmeticEqMvPolynomial D u ≠ 0) =>
    valuationBound_59 (endInProof_3 u hu) u (hMatrixMatrixEqBy u hu) ⊤ (fun _ _ _ => Subfield.mem_top _) (fun _ => Subfield.mem_top _) S' hHSIdentity_9
      (fun _ _ => Subfield.mem_top _) N
  obtain ⟨rangeEqD, hSuccAbove_3⟩ : ∃ rangeEqD : (Fin ν → K) → Finset (Fin ν → K),
      rangeEqD = fun u => if hu : arithmeticEqMvPolynomial D u ≠ 0 then rangeIoiDivisorsImage_2 u hu else ∅ := ⟨_, rfl⟩
  have hSuccAbove : ∀ u u', u' ∈ rangeEqD u → ∃ hu : arithmeticEqMvPolynomial D u ≠ 0, u' ∈ rangeIoiDivisorsImage_2 u hu := fun u u' h => by
    by_cases hu : arithmeticEqMvPolynomial D u ≠ 0
    · refine ⟨hu, ?_⟩
      have e : rangeEqD u = rangeIoiDivisorsImage_2 u hu := by rw [hSuccAbove_3]; exact dif_pos hu
      rwa [e] at h
    · have e : rangeEqD u = ∅ := by rw [hSuccAbove_3]; exact dif_neg hu
      rw [e] at h
      simp at h
  obtain ⟨Lv, hLogEqLogNonneg_61, hSuccAbove_4⟩ : ∃ Lv : Fin (ν + 1) → ℕ → Finset (Fin ν → K),
      (∀ c, Lv c 0 = {fun b => x (c.succAbove b) / x c}) ∧ ∀ c i, Lv c (i + 1) = (Lv c i).biUnion rangeEqD :=
    ⟨fun c i => Nat.rec {fun b => x (c.succAbove b) / x c} (fun _ s => s.biUnion rangeEqD) i, fun _ => rfl, fun _ _ => rfl⟩
  have hinv : ∀ c i, ∀ u ∈ Lv c i, arithmeticEqMvPolynomial D u ≠ 0 ∧ ∀ k, u k ≠ 0 := by
    intro c i
    induction i with
    | zero =>
      intro u hu
      rw [hLogEqLogNonneg_61, Finset.mem_singleton] at hu
      subst hu
      exact ⟨hSuccAboveDistinct c, fun k => div_ne_zero (hx0 _) (hx0 _)⟩
    | succ i ih =>
      intro u' hu'
      rw [hSuccAbove_4, Finset.mem_biUnion] at hu'
      obtain ⟨u, hu, h'⟩ := hu'
      obtain ⟨hu0, h''⟩ := hSuccAbove u u' h'
      obtain ⟨h1, h2⟩ := rightNeZeroOfMulLeftNeZeroOfMulNe _ _ (succAboveInProof_6 u hu0 u' h'').1
      exact ⟨by rw [hLogEqBy_119 u hu0 u']; exact mul_ne_zero hu0 h1, h2⟩
  refine ⟨Finset.univ.biUnion fun c => Lv c j, fun u hu => ?_, fun O hO c hc => ?_⟩
  · rw [Finset.mem_biUnion] at hu
    obtain ⟨c, -, hu⟩ := hu
    obtain ⟨h1, h2⟩ := hinv c j u hu
    rw [aevalEqProd]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => inv_ne_zero (h2 k)) h1
  have hstepImpl : ∀ u : Fin ν → K, ∃ u' : Fin ν → K, arithmeticEqMvPolynomial D u ≠ 0 → (∀ k, u k ∈ O) → ∃ hu : arithmeticEqMvPolynomial D u ≠ 0,
      u' ∈ rangeEqD u ∧ (∀ k, O.valuation (u' k) = 1) ∧ 1 ≤ O.valuation (aevalInProof_3 (endInProof_3 u hu) u') ∧
      ∀ l : List (Fin ν), l.length ≤ N → ∀ g ∈ S', g ∈ O →
        O.valuation (aevalEqPolynomial (endInProof_3 u hu) l g) ≤ O.valuation (aevalInProof_3 (endInProof_3 u hu) u') ^ (2 * l.length) := by
    intro u
    by_cases hu : arithmeticEqMvPolynomial D u ≠ 0
    · by_cases hO' : ∀ k, u k ∈ O
      · obtain ⟨u', hu', h1, h2, h3⟩ := succAboveInProof_4 u hu O hO' 1 hHSIdentity_8 one_ne_zero
        refine ⟨u', fun _ _ => ⟨hu, ?_, fun k => ?_, h2, fun l hl g hg hValuationBound_2 => (h3 l hl).1 g hg hValuationBound_2⟩⟩
        · have e : rangeEqD u = rangeIoiDivisorsImage_2 u hu := by rw [hSuccAbove_3]; exact dif_pos hu
          rw [e]
          exact hu'
        · rcases h1 k with e | e
          · exact e
          · rw [e, map_one]
      · exact ⟨u, fun _ h => absurd h hO'⟩
    · exact ⟨u, fun h => absurd h hu⟩
  choose f hf using hstepImpl
  obtain ⟨p, hp0, hpS⟩ : ∃ p : ℕ → Fin ν → K, p 0 = (fun b => x (c.succAbove b) / x c) ∧ ∀ i, p (i + 1) = f (p i) :=
    ⟨fun i => f^[i] (fun b => x (c.succAbove b) / x c), rfl, fun i => Function.iterate_succ_apply' f i _⟩
  have hQ : ∀ i, p i ∈ Lv c i ∧ ∀ k, p i k ∈ O := by
    intro i
    induction i with
    | zero => exact ⟨by rw [hp0, hLogEqLogNonneg_61]; exact Finset.mem_singleton_self _, fun k => by rw [hp0]; exact hc _⟩
    | succ i ih =>
      obtain ⟨hu, h1, h2, -⟩ := hf (p i) (hinv c i _ ih.1).1 ih.2
      rw [hpS]
      refine ⟨?_, fun k => (O.valuation_le_one_iff _).1 (h2 k).le⟩
      rw [hSuccAbove_4, Finset.mem_biUnion]
      exact ⟨p i, ih.1, h1⟩
  have hG : ∀ i, ∃ hu : arithmeticEqMvPolynomial D (p i) ≠ 0, p (i + 1) ∈ rangeEqD (p i) ∧ (∀ k, O.valuation (p (i + 1) k) = 1) ∧
      1 ≤ O.valuation (aevalInProof_3 (endInProof_3 (p i) hu) (p (i + 1))) ∧ ∀ l : List (Fin ν), l.length ≤ N → ∀ g ∈ S', g ∈ O →
        O.valuation (aevalEqPolynomial (endInProof_3 (p i) hu) l g) ≤ O.valuation (aevalInProof_3 (endInProof_3 (p i) hu) (p (i + 1))) ^ (2 * l.length) :=
    fun i => by rw [hpS]; exact hf (p i) (hinv c i _ (hQ i).1).1 (hQ i).2
  choose hu hnx hunit hR1 hderImpl using hG
  obtain ⟨ConstAlgebraMapMemCondition, hValueEqZero_16⟩ : ∃ ConstAlgebraMapMemCondition : ℕ → O.ValueGroup, ∀ i, ConstAlgebraMapMemCondition i = O.valuation (aevalInProof_3 (endInProof_3 (p i) (hu i)) (p (i + 1))) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨J, hJImpl⟩ : ∃ J : ℕ → O.ValueGroup, ∀ i, J i = O.valuation (arithmeticEqMvPolynomial D (p i)) * O.valuation (x c) ^ (ν + 1) :=
    ⟨_, fun _ => rfl⟩
  have hv1 : O.valuation ((-1 : K) ^ (c : ℕ)) = 1 := by rw [map_pow, Valuation.map_neg, map_one, one_pow]
  have hJ0Impl : J 0 = 1 := by rw [hJImpl, hp0, ← map_pow, ← map_mul, hjc, hv1]
  have hJSubsetIci : ∀ i, J (i + 1) = J i * ConstAlgebraMapMemCondition i := fun i => by
    rw [hJImpl, hJImpl, hValueEqZero_16, hLogEqBy_119 (p i) (hu i) (p (i + 1)), map_mul, ← valuationIdentity_194 O _ _ (hunit i)]
    exact mul_right_comm _ _ _
  have hLamBound_7 : ∀ i, 1 ≤ ConstAlgebraMapMemCondition i := fun i => by rw [hValueEqZero_16]; exact hR1 i
  have hRangeIdentity_41 : ∀ m, J m = ∏ i ∈ Finset.range m, ConstAlgebraMapMemCondition i := by
    intro m
    induction m with
    | zero => rw [hJ0Impl, Finset.prod_range_zero]
    | succ m ih => rw [hJSubsetIci, ih, Finset.prod_range_succ]
  have hMonotoneEqMonotoneNatOfLeSucc : Monotone J := monotone_nat_of_le_succ fun i => by
    rw [hJSubsetIci]
    exact le_mul_of_one_le_right' (hLamBound_7 i)
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨i0, hi0Impl, hminImpl⟩ := (Finset.range (j' + 1)).exists_min_image ConstAlgebraMapMemCondition ⟨0, by simp⟩
  have hpowImpl : ConstAlgebraMapMemCondition i0 ^ (j' + 1) ≤ J (j' + 1) := by
    rw [hRangeIdentity_41]
    have h := Finset.pow_card_le_prod (Finset.range (j' + 1)) ConstAlgebraMapMemCondition (ConstAlgebraMapMemCondition i0) hminImpl
    rwa [Finset.card_range] at h
  have hIdealEqBy_2 : J i0 ≤ J (j' + 1) := hMonotoneEqMonotoneNatOfLeSucc (Finset.mem_range.1 hi0Impl).le
  have hAevalDistinct_56 : aevalInProof_3 (endInProof_3 (p i0) (hu i0)) (p (i0 + 1)) ≠ 0 := by
    obtain ⟨hu', h'⟩ := hSuccAbove _ _ (hnx i0)
    exact (succAboveInProof_6 (p i0) hu' _ h').1
  obtain ⟨T, hTsubC, hT0Impl, coefficientNormInProof, hTB⟩ := existsSubmoduleAlgebraMap (hLogEqBy_161 (p i0) (hu i0)) ((aevalInProof_3 (endInProof_3 (p i0) (hu i0)) (p (i0 + 1)) ^ 2)⁻¹)
  have hbdImpl : ∀ g ∈ S', g ∈ O → Bd O N (T g) 1 := fun g hg hValuationBound_2 =>
    hTB O N g hO fun l hl => valuationLeOne_9 O _ _ _ hAevalDistinct_56 (hderImpl i0 l hl g hg hValuationBound_2)
  refine ⟨p (j' + 1), Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, (hQ _).1⟩, hunit j', T, hTsubC, hT0Impl,
    fun a => hbdImpl _ (hHSIdentity_7 a c) (hc a), fun g hg hValuationBound_2 => hbdImpl g (hHSIdentity g hg) hValuationBound_2, ?_⟩
  have hlast : O.valuation (aevalInProof_3 D (p (j' + 1)) * x c ^ (ν + 1)) = J (j' + 1) := by
    rw [hJImpl, map_mul, valuationIdentity_194 O _ _ (hunit j'), map_pow]
  rw [hlast]
  refine oneLePow_36 O _ (ConstAlgebraMapMemCondition i0) (J i0) _ _ ?_ hpowImpl hIdealEqBy_2
  rw [detEqSuccAbove T _ _ hT0Impl coefficientNormInProof x c (hx0 c), hJImpl, hValueEqZero_16]
  have hch := hjc c
  rw [hLogEqBy_119 (p i0) (hu i0) (fun b => x (c.succAbove b) / x c)] at hch
  have hvImpl := congrArg O.valuation hch
  rw [hv1, map_mul, map_mul, map_pow] at hvImpl
  have hr0 : O.valuation (aevalInProof_3 (endInProof_3 (p i0) (hu i0)) (p (i0 + 1))) ≠ 0 := (Valuation.ne_zero_iff _).2 hAevalDistinct_56
  simp only [map_mul, map_pow, map_inv₀, Valuation.map_neg, map_one, one_pow, one_mul]
  calc ((O.valuation (aevalInProof_3 (endInProof_3 (p i0) (hu i0)) (p (i0 + 1))) ^ 2)⁻¹) ^ ν *
        O.valuation (arithmeticEqMvPolynomial (endInProof_3 (p i0) (hu i0)) fun b => x (c.succAbove b) / x c) *
        O.valuation (aevalInProof_3 (endInProof_3 (p i0) (hu i0)) (p (i0 + 1))) ^ (2 * ν) *
        (O.valuation (arithmeticEqMvPolynomial D (p i0)) * O.valuation (x c) ^ (ν + 1))
      = (((O.valuation (aevalInProof_3 (endInProof_3 (p i0) (hu i0)) (p (i0 + 1))) ^ 2)⁻¹) ^ ν *
          O.valuation (aevalInProof_3 (endInProof_3 (p i0) (hu i0)) (p (i0 + 1))) ^ (2 * ν)) *
        (O.valuation (arithmeticEqMvPolynomial D (p i0)) * O.valuation (arithmeticEqMvPolynomial (endInProof_3 (p i0) (hu i0)) fun b => x (c.succAbove b) / x c) *
          O.valuation (x c) ^ (ν + 1)) := by ac_rfl
    _ = 1 := by rw [hvImpl, mul_one, inv_pow, ← pow_mul, inv_mul_cancel₀ (pow_ne_zero _ hr0)]

end
end DynamicalSmallPoints.ContainsSpecialLinearImpl.CardToMultisetToFinsuppTheory
