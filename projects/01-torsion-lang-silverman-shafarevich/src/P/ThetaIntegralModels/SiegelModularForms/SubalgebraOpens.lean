module
public import P.ThetaIntegralModels.SiegelModularForms.SumProductHasSumFintype
public import P.ThetaIntegralModels.SiegelModularForms.Subfield
public import P.ThetaIntegralModels.ThetaConstants.DerivExpEqProdCexp
public import P.ThetaIntegralModels.SiegelModularForms.BoundedDegree

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.SpecialLinearGroupData

open Matrix Complex

variable {g M : ℕ}

private def arithmeticAbelianHeights_153 (M : ℕ) (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) (j : Fin g) : ℤ :=
  M * n j + ((c.1 j : ℕ) : ℤ)

private def arithmeticAbelianHeights_213 (M : ℕ) (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) (p : arithmeticAbelianHeights g) : ℤ :=
  arithmeticAbelianHeights_153 M c n p.1.1 * arithmeticAbelianHeights_153 M c n p.1.2

private def prodExp (s : Multiset (Fin g)) (M : ℕ) (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) : ℂ :=
  prodInProof s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
    expInProof_7 M ^ (8 * ∑ j, arithmeticAbelianHeights_153 M c n j * ((c.2 j : ℕ) : ℤ))

private theorem cardIdentity_20 (g : ℕ) : Fintype.card (arithmeticAbelianHeights g) = evalSubmoduleSubfield g := by
  rw [evalSubmoduleSubfield, ← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin,
    Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

private theorem addIdentity_586 (hM : 0 < M) (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) (j : Fin g) :
    (arithmeticAbelianHeights_153 M c n j : ℂ) = M * (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  simp only [arithmeticAbelianHeights_153]
  push_cast
  field_simp

private theorem absMulTwoMulLeAddSq (M : ℕ) (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) :
    LeRflCondition (arithmeticAbelianHeights_213 M c n) := by
  intro p
  simp only [arithmeticAbelianHeights_213, leRfl_7, abs_mul]
  have h := two_mul_le_add_sq |arithmeticAbelianHeights_153 M c n p.1.1| |arithmeticAbelianHeights_153 M c n p.1.2|
  rw [sq_abs, sq_abs] at h
  nlinarith [h]

private theorem leRflEqMul (M : ℕ) (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) (j : Fin g) :
    arithmeticAbelianHeights_213 M c n (leRfl_7 j) = arithmeticAbelianHeights_153 M c n j * arithmeticAbelianHeights_153 M c n j :=
  rfl

private theorem mulBoundInProof_471 (M : ℕ) (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) (j : Fin g) :
    arithmeticAbelianHeights_153 M c n j * arithmeticAbelianHeights_153 M c n j ≤ leRfl_4 (arithmeticAbelianHeights_213 M c n) :=
  Finset.single_le_sum (f := fun i => arithmeticAbelianHeights_153 M c n i * arithmeticAbelianHeights_153 M c n i)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)

private theorem finiteIccSubsetLe (hM : 0 < M) (c : CharZeroDerivationRankGermData g M) (B : ℕ) :
    {n : Fin g → ℤ | leRfl_4 (arithmeticAbelianHeights_213 M c n) ≤ B}.Finite := by
  refine (Set.finite_Icc (fun _ => -((B : ℤ) + M)) fun _ => (B : ℤ) + M).subset fun n hn => ?_
  have hn : leRfl_4 (arithmeticAbelianHeights_213 M c n) ≤ B := hn
  have hj : ∀ j, arithmeticAbelianHeights_153 M c n j * arithmeticAbelianHeights_153 M c n j ≤ B := fun j =>
    (mulBoundInProof_471 M c n j).trans hn
  refine ⟨fun j => ?_, fun j => ?_⟩ <;>
  · have h := hj j
    have ha : (((c.1 j : ℕ) : ℤ)) < M := Nat.cast_lt.2 (c.1 j).isLt
    have ha0 : (0 : ℤ) ≤ ((c.1 j : ℕ) : ℤ) := Nat.cast_nonneg _
    have hM1 : (1 : ℤ) ≤ M := Nat.one_le_cast.2 hM
    have hB : (0 : ℤ) ≤ B := Nat.cast_nonneg _
    have h1 := Int.le_self_sq (arithmeticAbelianHeights_153 M c n j)
    have h2 := Int.le_self_sq (-arithmeticAbelianHeights_153 M c n j)
    simp only [arithmeticAbelianHeights_153] at h h1 h2
    rcases le_or_gt 0 (n j) with hn0Impl | hn0Impl
    · nlinarith [mul_le_mul_of_nonneg_right hM1 hn0Impl]
    · nlinarith [mul_le_mul_of_nonpos_right hM1 hn0Impl.le]

private theorem addGt_89 (hM : 0 < M) (s : Multiset (Fin g)) (c : CharZeroDerivationRankGermData g M)
    (n : Fin g → ℤ) (x : arithmeticAbelianHeights_4 g → ℂ) :
    prodExp s M c n * expInProof_22 M 0 (arithmeticAbelianHeights_213 M c n) x =
      prodInProof s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
        cexpInProof (matrixInProof_68 x) (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
          (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA := addIdentity_586 hM c n
  have h1 : 2 * Real.pi * I * ∑ p, (arithmeticAbelianHeights_213 M c n p : ℂ) * x (some p) / (M : ℂ) ^ 2 =
      Real.pi * I * ∑ p, x (some p) * (2 * ((((n p.1.1 : ℝ) + ((c.1 p.1.1 : ℕ) : ℝ) / M : ℝ) : ℂ) *
        (((n p.1.2 : ℝ) + ((c.1 p.1.2 : ℕ) : ℝ) / M : ℝ) : ℂ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [arithmeticAbelianHeights_213, Int.cast_mul, hA, hA]
    field_simp
  have h2 : ((8 * ∑ j, arithmeticAbelianHeights_153 M c n j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) =
      2 * Real.pi * I * ((fun j => (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) ⬝ᵥ
        fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) := by
    simp only [dotProduct, Pi.zero_apply, zero_add, Int.cast_mul, Int.cast_sum, Int.cast_ofNat, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA]
    push_cast
    field_simp
  rw [prodExp, expInProof_22, cexpInProof, matrixInProof_68, matrixEqSum_9, pow_zero, one_mul,
    Complex.exp_add, expInProof_7, ← Complex.exp_int_mul]
  rw [h1, h2]
  ring

private theorem hasSumGtNorm (hM : 0 < M) (s : Multiset (Fin g)) (c : CharZeroDerivationRankGermData g M)
    (x : opensInProof g) :
    HasSum (fun n => prodExp s M c n * expInProof_22 M 0 (arithmeticAbelianHeights_213 M c n) x.1) ((subalgebraOpens_9 s M c).1 x) ∧
      Summable fun n => ‖prodExp s M c n * expInProof_22 M 0 (arithmeticAbelianHeights_213 M c n) x.1‖ := by
  have hs := prodGt_4 s (τ := matrixInProof_68 x.1) x.2 (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
  simp only [addGt_89 hM]
  exact ⟨hs.of_norm.hasSum, hs⟩

private theorem powEqToNat_2 (hM : 0 < M) (e : ℤ) :
    expInProof_7 M ^ e = expInProof_7 M ^ (e % (8 * M ^ 2 : ℕ)).toNat := by
  have h1 : expInProof_7 M ^ (8 * M ^ 2) = 1 := by
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    rw [expInProof_7, ← Complex.exp_nat_mul]
    have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I := by
      push_cast
      field_simp
    rw [h, Complex.exp_two_pi_mul_I]
  have h0 : expInProof_7 M ≠ 0 := Complex.exp_ne_zero _
  have hN : ((8 * M ^ 2 : ℕ) : ℤ) ≠ 0 := by positivity
  have hk : (((e % (8 * M ^ 2 : ℕ)).toNat : ℕ) : ℤ) = e % (8 * M ^ 2 : ℕ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hN)
  conv_lhs => rw [← Int.emod_add_mul_ediv e (8 * M ^ 2 : ℕ)]
  rw [zpow_add₀ h0, _root_.zpow_mul, zpow_natCast, h1, _root_.one_zpow, mul_one]
  conv_lhs => rw [← hk, zpow_natCast]

private theorem sIdentity_82 {s s' : ℤ} (h : s * s = s' * s') (hs : 0 ≤ s ↔ 0 ≤ s') : s = s' := by
  rcases mul_self_eq_mul_self_iff.1 h with h | h
  · exact h
  · rcases le_or_gt 0 s with h0 | h0
    · have := hs.1 h0
      omega
    · have h1 : s' < 0 := by
        by_contra h1
        exact absurd (hs.2 (not_lt.1 h1)) (not_le.2 h0)
      omega

private theorem filterLePow_8 (hM : 0 < M) (c : CharZeroDerivationRankGermData g M) (S : Finset (Fin g → ℤ))
    (m : arithmeticAbelianHeights g → ℤ) : (S.filter fun n => arithmeticAbelianHeights_213 M c n = m).card ≤ 2 ^ g := by
  classical
  have h := Finset.card_le_card_of_injOn (fun n (j : Fin g) => decide (0 ≤ arithmeticAbelianHeights_153 M c n j))
    (s := S.filter fun n => arithmeticAbelianHeights_213 M c n = m) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
  · simpa using h
  · intro n hn n' hn' hsg
    have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hn)).2
    have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hn')).2
    funext j
    have hsq : arithmeticAbelianHeights_153 M c n j * arithmeticAbelianHeights_153 M c n j = arithmeticAbelianHeights_153 M c n' j * arithmeticAbelianHeights_153 M c n' j := by
      rw [← leRflEqMul, ← leRflEqMul, h1, h2]
    have hs := congrFun hsg j
    simp only [decide_eq_decide] at hs
    have hs' := sIdentity_82 hsq hs
    simp only [arithmeticAbelianHeights_153] at hs'
    have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
    exact mul_left_cancel₀ hM' (by linarith)

private theorem subsetSumIdentity (hM : 0 < M) (c : CharZeroDerivationRankGermData g M) {d K E : ℕ} {F : subalgebraOpens g}
    (a : (Fin g → ℤ) → ℂ) (w e : (Fin g → ℤ) → ℤ) (ha : ∀ n, a n = (w n : ℂ) * expInProof_7 M ^ e n)
    (hw : ∀ n, |w n| ≤ K * ((leRfl_4 (arithmeticAbelianHeights_213 M c n)).toNat + 1) ^ E)
    (hF : ∀ x : opensInProof g, HasSum (fun n => a n * expInProof_22 M d (arithmeticAbelianHeights_213 M c n) x.1) (F.1 x) ∧
      Summable fun n => ‖a n * expInProof_22 M d (arithmeticAbelianHeights_213 M c n) x.1‖)
    (hd : MatrixOpensCondition d F) : LeRflToNatCondition M d (2 ^ g * K) E F := by
  classical
  have hm := absMulTwoMulLeAddSq M c
  have hfin : ∀ D B : ℕ, {n | (fun _ => d) n ≤ D ∧ leRfl_4 (arithmeticAbelianHeights_213 M c n) ≤ B}.Finite :=
    fun D B => (finiteIccSubsetLe hM c B).subset fun n hn => hn.2
  refine ⟨⟨Fin g → ℤ, fun _ => d, arithmeticAbelianHeights_213 M c, a, fun _ => trivial, hm, hfin, hF⟩, hd, fun m => ?_⟩
  rw [sumIdentity_70 (d := fun _ => d) hM hm hfin hF]
  set S := (finiteIccSubsetLe hM c (leRfl_4 m).toNat).toFinset.filter
    (fun n => arithmeticAbelianHeights_213 M c n = m) with hS
  have hsum : (∑' n, if d = d ∧ arithmeticAbelianHeights_213 M c n = m then a n else 0) = ∑ n ∈ S, a n := by
    rw [tsum_eq_sum (s := S) ?_]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [ite_eq_left_iff]
      exact fun h => absurd ⟨rfl, (Finset.mem_filter.1 hn).2⟩ h
    · intro n hn
      rw [ite_eq_right_iff]
      rintro ⟨-, h⟩
      refine absurd ?_ hn
      refine Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 ?_, h⟩
      show leRfl_4 (arithmeticAbelianHeights_213 M c n) ≤ _
      rw [h]
      exact Int.self_le_toNat _
  have hr : ∀ n, (e n % (8 * M ^ 2 : ℕ)).toNat < 8 * M ^ 2 := by
    intro n
    have hpos : 0 < 8 * M ^ 2 := by positivity
    generalize 8 * M ^ 2 = N at hpos ⊢
    have h0 : (0 : ℤ) < N := by exact_mod_cast hpos
    have := Int.emod_lt_of_pos (e n) h0
    have := Int.emod_nonneg (e n) h0.ne'
    omega
  let r : (Fin g → ℤ) → Fin (8 * M ^ 2) := fun n => ⟨(e n % (8 * M ^ 2 : ℕ)).toNat, hr n⟩
  refine ⟨fun j => ∑ n ∈ S with r n = j, w n, ?_, ?_⟩
  · rw [hsum]
    have hj : ∀ j : Fin (8 * M ^ 2), ((∑ n ∈ S with r n = j, w n : ℤ) : ℂ) * expInProof_7 M ^ (j : ℕ) =
        ∑ n ∈ S with r n = j, (w n : ℂ) * expInProof_7 M ^ (r n : ℕ) := by
      intro j
      rw [Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [(Finset.mem_filter.1 hn).2]
    rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_fiberwise]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ha, powEqToNat_2 hM]
  · have hcard := filterLePow_8 hM c
      (finiteIccSubsetLe hM c (leRfl_4 m).toNat).toFinset m
    rw [← hS] at hcard
    calc ∑ j, |∑ n ∈ S with r n = j, w n| ≤ ∑ j, ∑ n ∈ S with r n = j, |w n| :=
          Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ n ∈ S, |w n| := Finset.sum_fiberwise S r _
      _ ≤ ∑ n ∈ S, (K * ((leRfl_4 m).toNat + 1) ^ E : ℤ) := Finset.sum_le_sum fun n hn => by
          have h := hw n
          rwa [(Finset.mem_filter.1 hn).2] at h
      _ = S.card * (K * ((leRfl_4 m).toNat + 1) ^ E : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ g * (K * ((leRfl_4 m).toNat + 1) ^ E : ℤ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hcard
      _ = _ := by push_cast; ring

private theorem toNatMulBound (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) (j : Fin g) :
    |arithmeticAbelianHeights_153 M c n j| ≤ ((leRfl_4 (arithmeticAbelianHeights_213 M c n)).toNat : ℤ) + 1 := by
  have h1 := mulBoundInProof_471 M c n j
  have h2 := Int.self_le_toNat (leRfl_4 (arithmeticAbelianHeights_213 M c n))
  have h3 : |arithmeticAbelianHeights_153 M c n j| ≤ arithmeticAbelianHeights_153 M c n j * arithmeticAbelianHeights_153 M c n j := by
    rw [← abs_mul_abs_self]
    rcases (abs_nonneg (arithmeticAbelianHeights_153 M c n j)).eq_or_lt with h | h
    · rw [← h]
      simp
    · nlinarith
  linarith

private theorem subalgebraOpens_49 (hM : 0 < M) (c : CharZeroDerivationRankGermData g M) (j : Fin g) :
    LeRflToNatCondition M 0 (2 ^ g * 1) 1 ((M : ℂ) • subalgebraOpens_9 {j} M c) := by
  refine subsetSumIdentity hM c (fun n => (M : ℂ) * prodExp {j} M c n) (fun n => arithmeticAbelianHeights_153 M c n j)
    (fun n => 8 * ∑ i, arithmeticAbelianHeights_153 M c n i * ((c.2 i : ℕ) : ℤ)) (fun n => ?_) (fun n => ?_) (fun x => ?_) ?_
  · simp only [prodExp, prodInProof, Multiset.map_singleton, Multiset.prod_singleton]
    rw [addIdentity_586 hM]
    ring
  · simpa using toNatMulBound c n j
  · obtain ⟨h1, h2⟩ := hasSumGtNorm hM {j} c x
    have hvImpl : ((M : ℂ) • subalgebraOpens_9 {j} M c).1 x = M * (subalgebraOpens_9 {j} M c).1 x := rfl
    refine ⟨?_, ?_⟩
    · rw [hvImpl]
      simpa only [mul_assoc] using h1.mul_left (M : ℂ)
    · simpa only [mul_assoc, norm_mul] using h2.mul_left ‖(M : ℂ)‖
  · refine ⟨fun τ => (M : ℂ) * prodCexp {j} M τ 0 c, fun x => ?_⟩
    rw [pow_zero, one_mul]
    rfl

theorem expInProof_67 (hM : 0 < M) (c : CharZeroDerivationRankGermData g M) : LeRflToNatCondition M 1 (2 ^ g) 0 (expInProof_5 M c) := by
  have h := subsetSumIdentity (d := 1) (K := 1) (E := 0) (F := expInProof_5 M c) hM c (prodExp 0 M c)
    (fun _ => 1) (fun n => 8 * ∑ j, arithmeticAbelianHeights_153 M c n j * ((c.2 j : ℕ) : ℤ))
    (fun n => by simp [prodExp, prodInProof]) (fun n => by simp) (fun x => ?_)
    (expInProof_23 M c)
  · simpa using h
  · obtain ⟨h1, h2⟩ := hasSumGtNorm hM 0 c x
    have hvImpl : (expInProof_5 M c).1 x = x.1 none * (subalgebraOpens_9 0 M c).1 x := rfl
    have ht : ∀ n, prodExp 0 M c n * expInProof_22 M 1 (arithmeticAbelianHeights_213 M c n) x.1 =
        x.1 none * (prodExp 0 M c n * expInProof_22 M 0 (arithmeticAbelianHeights_213 M c n) x.1) := fun n => by
      simp only [expInProof_22, pow_one, pow_zero]
      ring
    refine ⟨?_, (h2.mul_left ‖x.1 none‖).congr fun n => by rw [ht]; exact (norm_mul _ _).symm⟩
    rw [hvImpl]
    convert h1.mul_left (x.1 none) using 1
    funext n
    exact ht n

theorem subalgebraOpens_31 (hM : 0 < M) (E : Fin g → CharZeroDerivationRankGermData g M) :
    LeRflToNatCondition M (g + 2) (factorialInProof_69 g) (arithmeticAbelianHeights_27 g) (((M : ℂ) ^ g) • subalgebraOpens_4 M E) := by
  classical
  set A : Matrix (Fin g) (Fin g) (subalgebraOpens g) := Matrix.of fun i j => subalgebraOpens_9 {j} M (E i) with hA
  have heq : ((M : ℂ) ^ g) • subalgebraOpens_4 M E = subalgebraOpens_8 g ^ (g + 2) * ((M : ℂ) • A).det := by
    rw [Matrix.det_smul_of_tower, Fintype.card_fin, mul_smul_comm]
    rfl
  have hdetImpl : LeRflToNatCondition M 0 (g.factorial * (2 ^ evalSubmoduleSubfield g * (2 ^ g * 1)) ^ g) (g * (1 + evalSubmoduleSubfield g))
      ((M : ℂ) • A).det := by
    rw [Matrix.det_apply]
    have h := sumMembership_24 (M := M) (s := (Finset.univ : Finset (Equiv.Perm (Fin g)))) (d := 0)
      (E := g * (1 + evalSubmoduleSubfield g)) (H := fun _ => (2 ^ evalSubmoduleSubfield g * (2 ^ g * 1)) ^ g)
      (F := fun σ => Equiv.Perm.sign σ • ∏ i, ((M : ℂ) • A) (σ i) i) (hF := fun σ _ => ?_)
    · simpa [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using h
    · have hp := sumMemCard_2 hM (Finset.univ : Finset (Fin g)) (fun _ => 0) (fun _ => 2 ^ g * 1) (fun _ => 1)
        (fun i => ((M : ℂ) • A) (σ i) i) fun i _ => subalgebraOpens_49 hM (E (σ i)) i
      simp only [Finset.sum_const_zero, Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, cardIdentity_20] at hp
      have hz := hp.natAbsInProof_5 (Equiv.Perm.sign σ : ℤ)
      rw [Int.units_natAbs, one_mul, Int.cast_smul_eq_zsmul, ← Units.smul_def] at hz
      exact hz
  have hprodImpl := ((subalgebraOpens_27 (g := g) hM).pow hM (g + 2)).mul hM hdetImpl
  rw [cardIdentity_20] at hprodImpl
  have hd : 1 * (g + 2) + 0 = g + 2 := by ring
  rw [hd] at hprodImpl
  rw [heq]
  refine hprodImpl.mono ?_ ?_
  · rw [factorialInProof_69]
    have h1 : 2 ^ evalSubmoduleSubfield g * (2 ^ evalSubmoduleSubfield g * 1) ^ (g + 2) * (g.factorial * (2 ^ evalSubmoduleSubfield g * (2 ^ g * 1)) ^ g) =
        g.factorial * 2 ^ (evalSubmoduleSubfield g + evalSubmoduleSubfield g * (g + 2) + (evalSubmoduleSubfield g + g) * g) := by
      ring
    rw [h1]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by nlinarith [Nat.zero_le (g * g)]))
  · rw [arithmeticAbelianHeights_27]
    nlinarith [Nat.zero_le (g * evalSubmoduleSubfield g)]

end Arithmetic.AbelianHeights.SpecialLinearGroupData
