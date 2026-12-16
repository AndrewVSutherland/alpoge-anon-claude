module
public import P.ThetaIntegralModels.SiegelModularForms.SubalgebraOpens

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.SpecialLinearGroupData

open Matrix Complex

variable {g M : ℕ}

private def shiftIndex (M : ℕ) (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) (j : Fin g) : ℤ :=
  M * n j + ((c.1 j : ℕ) : ℤ)

private def shiftIndex_2 (M : ℕ) (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) (p : arithmeticAbelianHeights g) : ℤ :=
  shiftIndex M c n p.1.1 * shiftIndex M c n p.1.2

private def arithmeticAbelianHeights_194 (M : ℕ) (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) : ℤ :=
  8 * ∑ j, shiftIndex M c n j * ((c.2 j : ℕ) : ℤ)

private def shiftIndexProd (s : Multiset (Fin g)) (M : ℕ) (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) : ℤ :=
  (s.map fun j => shiftIndex M c n j).prod

private def polynomialMvPolynomial_43 (s : Multiset (Fin g)) (M : ℕ) (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) : ℂ :=
  prodInProof s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) * expInProof_7 M ^ arithmeticAbelianHeights_194 M c n

private theorem shiftIndexEqAdd (hM : 0 < M) (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) (j : Fin g) :
    (shiftIndex M c n j : ℂ) = M * (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  simp only [shiftIndex]
  push_cast
  field_simp

private theorem shiftIndex_3 (M : ℕ) (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) :
    LeRflCondition (shiftIndex_2 M c n) := by
  intro p
  simp only [shiftIndex_2, leRfl_7, abs_mul]
  have h := two_mul_le_add_sq |shiftIndex M c n p.1.1| |shiftIndex M c n p.1.2|
  rw [sq_abs, sq_abs] at h
  nlinarith [h]

private theorem shiftIndexLeRfl (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) (j : Fin g) :
    |shiftIndex M c n j| ≤ leRfl_4 (shiftIndex_2 M c n) := by
  have h1 : shiftIndex M c n j * shiftIndex M c n j ≤ leRfl_4 (shiftIndex_2 M c n) := by
    unfold leRfl_4 shiftIndex_2 leRfl_7
    exact Finset.single_le_sum (f := fun i => shiftIndex M c n i * shiftIndex M c n i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
  have h2 := Int.le_self_sq |shiftIndex M c n j|
  rw [sq_abs, sq] at h2
  exact h2.trans h1

private theorem leRflBound_2 (hM : 0 < M) (c : CharZeroDerivationRankGermData g M) (B : ℕ) :
    {n : Fin g → ℤ | leRfl_4 (shiftIndex_2 M c n) ≤ B}.Finite := by
  refine (Set.finite_Icc (fun _ => -((B : ℤ) + M)) fun _ => (B : ℤ) + M).subset fun n hn => ?_
  have hn : leRfl_4 (shiftIndex_2 M c n) ≤ B := hn
  have hj : ∀ j, |shiftIndex M c n j| ≤ B := fun j => (shiftIndexLeRfl c n j).trans hn
  refine ⟨fun j => ?_, fun j => ?_⟩ <;>
  · have h := abs_le.1 (hj j)
    have ha : (((c.1 j : ℕ) : ℤ)) < M := Nat.cast_lt.2 (c.1 j).isLt
    have ha0 : (0 : ℤ) ≤ ((c.1 j : ℕ) : ℤ) := Nat.cast_nonneg _
    have hM1 : (1 : ℤ) ≤ M := Nat.one_le_cast.2 hM
    have hB : (0 : ℤ) ≤ B := Nat.cast_nonneg _
    simp only [shiftIndex] at h
    rcases le_or_gt 0 (n j) with hn0Impl | hn0Impl
    · nlinarith [mul_le_mul_of_nonneg_right hM1 hn0Impl]
    · nlinarith [mul_le_mul_of_nonpos_right hM1 hn0Impl.le]

private theorem addGt_172 (hM : 0 < M) (s : Multiset (Fin g)) (c : CharZeroDerivationRankGermData g M)
    (n : Fin g → ℤ) (x : arithmeticAbelianHeights_4 g → ℂ) :
    polynomialMvPolynomial_43 s M c n * expInProof_22 M 0 (shiftIndex_2 M c n) x =
      prodInProof s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
        cexpInProof (matrixInProof_68 x) (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
          (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA := shiftIndexEqAdd hM c n
  have h1 : 2 * Real.pi * I * ∑ p, (shiftIndex_2 M c n p : ℂ) * x (some p) / (M : ℂ) ^ 2 =
      Real.pi * I * ∑ p, x (some p) * (2 * ((((n p.1.1 : ℝ) + ((c.1 p.1.1 : ℕ) : ℝ) / M : ℝ) : ℂ) *
        (((n p.1.2 : ℝ) + ((c.1 p.1.2 : ℕ) : ℝ) / M : ℝ) : ℂ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [shiftIndex_2, Int.cast_mul, hA, hA]
    field_simp
  have h2 : ((8 * ∑ j, shiftIndex M c n j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) =
      2 * Real.pi * I * ((fun j => (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) ⬝ᵥ
        fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) := by
    simp only [dotProduct, Pi.zero_apply, zero_add, Int.cast_mul, Int.cast_sum, Int.cast_ofNat, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA]
    push_cast
    field_simp
  rw [polynomialMvPolynomial_43, arithmeticAbelianHeights_194, expInProof_22, cexpInProof, matrixInProof_68, matrixEqSum_9, pow_zero, one_mul,
    Complex.exp_add, expInProof_7, ← Complex.exp_int_mul]
  rw [h1, h2]
  ring

private theorem hasSumGtNorm (hM : 0 < M) (s : Multiset (Fin g)) (c : CharZeroDerivationRankGermData g M) (x : opensInProof g) :
    HasSum (fun n => polynomialMvPolynomial_43 s M c n * expInProof_22 M 0 (shiftIndex_2 M c n) x.1) ((subalgebraOpens_9 s M c).1 x) ∧
      Summable fun n => ‖polynomialMvPolynomial_43 s M c n * expInProof_22 M 0 (shiftIndex_2 M c n) x.1‖ := by
  have hs := prodGt_4 s (τ := matrixInProof_68 x.1) x.2 (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
  simp only [addGt_172 hM]
  exact ⟨hs.of_norm.hasSum, hs⟩

private theorem shiftIndexEqSum (hM : 0 < M) (s : Multiset (Fin g)) (c : CharZeroDerivationRankGermData g M)
    (m : arithmeticAbelianHeights g → ℤ) : ∃ S : Finset (Fin g → ℤ), (∀ n ∈ S, shiftIndex_2 M c n = m) ∧
      toFunCard M 0 m (subalgebraOpens_9 s M c) = ∑ n ∈ S, polynomialMvPolynomial_43 s M c n := by
  classical
  have hfin : ∀ D B : ℕ,
      {n : Fin g → ℤ | (fun _ => 0) n ≤ D ∧ leRfl_4 (shiftIndex_2 M c n) ≤ B}.Finite := fun D B => by
    simp only [zero_le, true_and]
    exact leRflBound_2 hM c B
  rw [sumIdentity_70 hM (d := fun _ => 0) (shiftIndex_3 M c) hfin
    (hasSumGtNorm hM s c) 0 m]
  refine ⟨(leRflBound_2 hM c (leRfl_4 m).toNat).toFinset.filter fun n => shiftIndex_2 M c n = m,
    fun n hn => (Finset.mem_filter.1 hn).2, ?_⟩
  rw [tsum_eq_sum (s := (leRflBound_2 hM c (leRfl_4 m).toNat).toFinset) fun n hn => ?_,
    Finset.sum_filter]
  · simp
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hn
    split_ifs with h
    · rw [h.2] at hn
      exact absurd (Int.self_le_toNat _) hn
    · rfl

private theorem shiftIndexIdentity (j : Fin g) (s : Multiset (Fin g)) (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) :
    shiftIndexProd (j ::ₘ s) M c n = shiftIndex M c n j * shiftIndexProd s M c n := by
  simp [shiftIndexProd]

private theorem multisetIdentity_4 (hM : 0 < M) (s : Multiset (Fin g)) (c : CharZeroDerivationRankGermData g M)
    (n : Fin g → ℤ) :
    (M : ℂ) ^ Multiset.card s * prodInProof s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) = shiftIndexProd s M c n := by
  induction s using Multiset.induction_on with
  | empty => simp [prodInProof, shiftIndexProd]
  | cons j s ih =>
    rw [prodIdentity_46, Multiset.card_cons, pow_succ, shiftIndexIdentity, Int.cast_mul, ← ih, shiftIndexEqAdd hM]
    ring

private theorem multisetBound (s : Multiset (Fin g)) (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) {T : ℕ}
    (hT : ∀ j, |shiftIndex M c n j| ≤ T) : |shiftIndexProd s M c n| ≤ (T : ℤ) ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp [shiftIndexProd]
  | cons j s ih =>
    rw [shiftIndexIdentity, abs_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (hT j) ih (abs_nonneg _) (Int.natCast_nonneg T)

private theorem cardLePow_90 (hM : 0 < M) (c : CharZeroDerivationRankGermData g M) (m : arithmeticAbelianHeights g → ℤ)
    (S : Finset (Fin g → ℤ)) (hS : ∀ n ∈ S, shiftIndex_2 M c n = m) : S.card ≤ 2 ^ g := by
  classical
  have h := Finset.card_le_card_of_injOn (fun n (j : Fin g) => decide (0 ≤ shiftIndex M c n j))
    (s := S) (t := (Finset.univ : Finset (Fin g → Bool))) (fun _ _ => by simp) ?_
  · simpa using h
  · intro n hn n' hn' he
    funext j
    have h1 : shiftIndex M c n j * shiftIndex M c n j = shiftIndex M c n' j * shiftIndex M c n' j := by
      have := congrFun ((hS n hn).trans (hS n' hn').symm) (leRfl_7 j)
      simpa [shiftIndex_2, leRfl_7] using this
    have h2 := congrFun he j
    simp only [decide_eq_decide] at h2
    have h3 : shiftIndex M c n j = shiftIndex M c n' j := by
      rcases mul_self_eq_mul_self_iff.1 h1 with h | h
      · exact h
      · by_cases ha : 0 ≤ shiftIndex M c n j
        · have hb := h2.1 ha
          omega
        · have hb : ¬ 0 ≤ shiftIndex M c n' j := fun hb => ha (h2.2 hb)
          omega
    simp only [shiftIndex] at h3
    have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
    exact mul_left_cancel₀ hM' (by linarith)

private theorem powEqOne_58 (hM : 0 < M) : expInProof_7 M ^ (8 * M ^ 2) = 1 := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [expInProof_7, ← Complex.exp_nat_mul]
  convert Complex.exp_two_pi_mul_I using 2
  push_cast
  field_simp

private theorem powEqToNat_2 (hM : 0 < M) (e : ℤ) :
    expInProof_7 M ^ e = expInProof_7 M ^ (e % ((8 * M ^ 2 : ℕ) : ℤ)).toNat := by
  have h0 : expInProof_7 M ≠ 0 := Complex.exp_ne_zero _
  have hK : (0 : ℤ) < ((8 * M ^ 2 : ℕ) : ℤ) := by exact_mod_cast (by positivity : 0 < 8 * M ^ 2)
  conv_lhs => rw [← Int.emod_add_mul_ediv e ((8 * M ^ 2 : ℕ) : ℤ)]
  rw [zpow_add₀ h0, _root_.zpow_mul, zpow_natCast, powEqOne_58 hM, _root_.one_zpow, mul_one, ← zpow_natCast,
    Int.toNat_of_nonneg (Int.emod_nonneg _ hK.ne')]

private theorem multisetCard_2 (hM : 0 < M) (s : Multiset (Fin g)) (c : CharZeroDerivationRankGermData g M) :
    LeRflToNatCondition M 0 (2 ^ g) (Multiset.card s) (((M : ℂ) ^ Multiset.card s) • subalgebraOpens_9 s M c) := by
  classical
  refine ⟨(LeRflOpensCondition.mono le_top (subfieldSubalgebraOpens hM s c)).smul (Subfield.mem_top _),
    ⟨fun τ => (M : ℂ) ^ Multiset.card s * prodCexp s M τ 0 c, fun x => by rw [pow_zero, one_mul]; rfl⟩,
    fun m => ?_⟩
  obtain ⟨S, hS, hcoeff⟩ := shiftIndexEqSum hM s c m
  have hK : (0 : ℤ) < ((8 * M ^ 2 : ℕ) : ℤ) := by exact_mod_cast (by positivity : 0 < 8 * M ^ 2)
  let k : (Fin g → ℤ) → Fin (8 * M ^ 2) := fun n =>
    ⟨(arithmeticAbelianHeights_194 M c n % ((8 * M ^ 2 : ℕ) : ℤ)).toNat, by
      have h1 := Int.emod_lt_of_pos (arithmeticAbelianHeights_194 M c n) hK
      have h2 := Int.emod_nonneg (arithmeticAbelianHeights_194 M c n) hK.ne'
      omega⟩
  refine ⟨fun j => ∑ n ∈ S, if k n = j then shiftIndexProd s M c n else 0, ?_, ?_⟩
  · rw [map_smul, hcoeff, smul_eq_mul, Finset.mul_sum]
    simp only [Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Int.cast_ite, Int.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [polynomialMvPolynomial_43, ← mul_assoc, multisetIdentity_4 hM, powEqToNat_2 hM]
  · have hT : ∀ n ∈ S, |shiftIndexProd s M c n| ≤ (((leRfl_4 m).toNat + 1 : ℕ) : ℤ) ^ Multiset.card s :=
      fun n hn => multisetBound s c n fun j => (shiftIndexLeRfl c n j).trans (by
        rw [hS n hn]
        push_cast
        linarith [Int.self_le_toNat (leRfl_4 m)])
    have hcard := cardLePow_90 hM c m S hS
    calc ∑ j, |∑ n ∈ S, if k n = j then shiftIndexProd s M c n else 0|
        ≤ ∑ j, ∑ n ∈ S, |if k n = j then shiftIndexProd s M c n else 0| :=
          Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ n ∈ S, |shiftIndexProd s M c n| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => ?_
          simp only [apply_ite abs, abs_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ ≤ ∑ n ∈ S, (((leRfl_4 m).toNat + 1 : ℕ) : ℤ) ^ Multiset.card s := Finset.sum_le_sum hT
      _ = (S.card : ℤ) * (((leRfl_4 m).toNat + 1 : ℕ) : ℤ) ^ Multiset.card s := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 ^ g : ℕ) : ℤ) * (((leRfl_4 m).toNat : ℤ) + 1) ^ Multiset.card s := by
          push_cast
          gcongr
          exact_mod_cast hcard

private theorem cardIdentity_20 (g : ℕ) : Fintype.card (arithmeticAbelianHeights g) = evalSubmoduleSubfield g := by
  unfold evalSubmoduleSubfield
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

private def multisetInProof_4 : arithmeticAbelianHeights_4 g → Multiset (Fin g) := fun t => t.elim 0 fun p => p.1.1 ::ₘ p.1.2 ::ₘ 0

private def subalgebraOpens_48 (M : ℕ) (f : Frame g M) (s t : arithmeticAbelianHeights_4 g) : subalgebraOpens g :=
  ((M : ℂ) ^ Multiset.card (multisetInProof_4 t)) • subalgebraOpens_9 (multisetInProof_4 t) M (f s)

private theorem arithmeticEqElim (hM : 0 < M) (c : CharZeroDerivationRankGermData g M) (t : arithmeticAbelianHeights_4 g) :
    Arithmetic.MatrixConditionSubmonoidSingleData.subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1) (expInProof_5 M c) =
      (t.elim 1 fun _ => (2 * Real.pi * I / (M : ℂ) ^ 2) • subalgebraOpens_8 g) *
        ((M : ℂ) ^ Multiset.card (multisetInProof_4 t)) • subalgebraOpens_9 (multisetInProof_4 t) M c := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [expInProof_5, Derivation.leibniz, subalgebraIdentity_5]
  cases t with
  | none =>
    simp [subalgebraEqZero, multisetInProof_4]
  | some p =>
    have hc : Multiset.card (p.1.1 ::ₘ p.1.2 ::ₘ (0 : Multiset (Fin g))) = 2 := by simp
    simp only [subalgebraEqSubalgebraOpens, multisetInProof_4, Option.elim_some, hc, reduceCtorEq, ↓reduceIte,
      smul_zero, add_zero]
    rw [smul_eq_mul, mul_smul_comm, smul_mul_smul_comm, div_mul_cancel₀ _ (pow_ne_zero 2 hM')]

private theorem subalgebraOpensIdentity_10 (hM : 0 < M) (f : Frame g M) :
    ((M : ℂ) ^ (2 * evalSubmoduleSubfield g)) • subalgebraOpens_3 M f = subalgebraOpens_8 g ^ arithmeticAbelianHeights_23 g * (Matrix.of (subalgebraOpens_48 M f)).det := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hn := cardIdentity_20 g
  have hk : arithmeticAbelianHeights_23 g = evalSubmoduleSubfield g + (2 * g + 3) := by
    simp only [arithmeticAbelianHeights_23]
    ring
  have hA : (Matrix.of fun s t : arithmeticAbelianHeights_4 g =>
      Arithmetic.MatrixConditionSubmonoidSingleData.subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1) (expInProof_5 M (f s))) =
      Matrix.of fun s t => (fun t : arithmeticAbelianHeights_4 g => t.elim 1 fun _ => (2 * Real.pi * I / (M : ℂ) ^ 2) • subalgebraOpens_8 g) t *
        Matrix.of (subalgebraOpens_48 M f) s t := by
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, arithmeticEqElim hM]
    rfl
  have hJImpl : Arithmetic.MatrixConditionSubmonoidSingleData.subalgebraInProof_12.matrixDependent (fun s => expInProof_5 M (f s)) =
      ((2 * Real.pi * I / (M : ℂ) ^ 2) • subalgebraOpens_8 g) ^ evalSubmoduleSubfield g * (Matrix.of (subalgebraOpens_48 M f)).det := by
    rw [Arithmetic.MatrixConditionSubmonoidSingleData.subalgebraInProof_12.matrixDependent, hA, det_mul_row, Fintype.prod_option]
    simp only [Option.elim_none, Option.elim_some, one_mul, Finset.prod_const, Finset.card_univ, hn]
  have hs : (M : ℂ) ^ (2 * evalSubmoduleSubfield g) * ((2 * Real.pi * I) ^ evalSubmoduleSubfield g)⁻¹ * (2 * Real.pi * I / (M : ℂ) ^ 2) ^ evalSubmoduleSubfield g
      = 1 := by
    rw [div_pow, ← pow_mul]
    field_simp [Complex.two_pi_I_ne_zero]
  have key : algebraMap ℂ (subalgebraOpens g) ((M : ℂ) ^ (2 * evalSubmoduleSubfield g)) *
      algebraMap ℂ (subalgebraOpens g) ((2 * Real.pi * I) ^ evalSubmoduleSubfield g)⁻¹ *
      algebraMap ℂ (subalgebraOpens g) (2 * Real.pi * I / (M : ℂ) ^ 2) ^ evalSubmoduleSubfield g = 1 := by
    rw [← map_pow, ← map_mul, ← map_mul, hs, map_one]
  rw [subalgebraOpens_3, subalgebraOpens_5, hJImpl, hn, hk]
  simp only [Algebra.smul_def]
  linear_combination (subalgebraOpens_8 g ^ (evalSubmoduleSubfield g + (2 * g + 3)) * (Matrix.of (subalgebraOpens_48 M f)).det) * key

theorem factorialSubalgebraOpens (hM : 0 < M) (f : Frame g M) :
    LeRflToNatCondition M (arithmeticAbelianHeights_23 g) (factorialInProof_67 g) (arithmeticAbelianHeights_25 g) (((M : ℂ) ^ (2 * evalSubmoduleSubfield g)) • subalgebraOpens_3 M f) := by
  classical
  rw [subalgebraOpensIdentity_10 hM f]
  have hn := cardIdentity_20 g
  have hE : ∀ s t, LeRflToNatCondition M 0 (2 ^ g) 2 (subalgebraOpens_48 M f s t) := fun s t =>
    (multisetCard_2 hM (multisetInProof_4 t) (f s)).mono le_rfl (by cases t <;> simp [multisetInProof_4])
  have hP : ∀ σ : Equiv.Perm (arithmeticAbelianHeights_4 g), LeRflToNatCondition M 0 ((2 ^ evalSubmoduleSubfield g * 2 ^ g) ^ (evalSubmoduleSubfield g + 1))
      ((evalSubmoduleSubfield g + 1) * (2 + evalSubmoduleSubfield g)) (∏ i, Matrix.of (subalgebraOpens_48 M f) (σ i) i) := fun σ => by
    have h := sumMemCard_2 hM Finset.univ (fun _ => 0) (fun _ => 2 ^ g) (fun _ => 2)
      (fun i => Matrix.of (subalgebraOpens_48 M f) (σ i) i) fun i _ => hE _ _
    convert h using 2 <;> simp [Finset.card_univ, Fintype.card_option, hn]
  have hD : LeRflToNatCondition M 0 ((evalSubmoduleSubfield g + 1).factorial * (2 ^ evalSubmoduleSubfield g * 2 ^ g) ^ (evalSubmoduleSubfield g + 1))
      ((evalSubmoduleSubfield g + 1) * (2 + evalSubmoduleSubfield g)) (Matrix.of (subalgebraOpens_48 M f)).det := by
    rw [Matrix.det_apply]
    have h := sumMembership_24 Finset.univ (fun _ => (2 ^ evalSubmoduleSubfield g * 2 ^ g) ^ (evalSubmoduleSubfield g + 1))
      (fun σ : Equiv.Perm (arithmeticAbelianHeights_4 g) => Equiv.Perm.sign σ • ∏ i, Matrix.of (subalgebraOpens_48 M f) (σ i) i)
      fun σ _ => by
        rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]
        simpa [Int.units_natAbs] using (hP σ).natAbsInProof_5 (Equiv.Perm.sign σ : ℤ)
    convert h using 2
    simp [Finset.card_univ, Fintype.card_perm, Fintype.card_option, hn]
  have h := ((subalgebraOpens_27 (g := g) hM).pow hM (arithmeticAbelianHeights_23 g)).mul hM hD
  rw [hn, show 1 * arithmeticAbelianHeights_23 g + 0 = arithmeticAbelianHeights_23 g by ring] at h
  refine h.mono ?_ ?_
  · have h1 : 2 ^ evalSubmoduleSubfield g * (2 ^ evalSubmoduleSubfield g * 1) ^ arithmeticAbelianHeights_23 g *
        ((evalSubmoduleSubfield g + 1).factorial * (2 ^ evalSubmoduleSubfield g * 2 ^ g) ^ (evalSubmoduleSubfield g + 1)) =
        (evalSubmoduleSubfield g + 1).factorial * 2 ^ (evalSubmoduleSubfield g + evalSubmoduleSubfield g * arithmeticAbelianHeights_23 g + (evalSubmoduleSubfield g + g) * (evalSubmoduleSubfield g + 1)) := by
      ring
    rw [h1, factorialInProof_67]
    gcongr
    nlinarith [Nat.zero_le (evalSubmoduleSubfield g * arithmeticAbelianHeights_23 g), Nat.zero_le (g * arithmeticAbelianHeights_23 g), Nat.zero_le (evalSubmoduleSubfield g * g),
      Nat.zero_le (evalSubmoduleSubfield g * evalSubmoduleSubfield g)]
  · rw [arithmeticAbelianHeights_25]
    nlinarith [Nat.zero_le (evalSubmoduleSubfield g * arithmeticAbelianHeights_23 g), Nat.zero_le (evalSubmoduleSubfield g * evalSubmoduleSubfield g)]

end Arithmetic.AbelianHeights.SpecialLinearGroupData
