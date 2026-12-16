import P.PointedCurveHeights.PointedCurveCells.CellsTrunc

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.PointedCurveCells

open NormalForms
open HahnSeries (single)

section Exponential

private theorem powBoundInProof_121 (y : ℕ) : (y + 2) ^ 2 ≤ ex y :=
  Nat.pow_le_pow_right (by omega) (by omega)

private theorem mulBoundInProof_118 (y : ℕ) : 8 * y ≤ ex y := by
  have := powBoundInProof_121 y
  zify at this ⊢
  nlinarith [sq_nonneg ((y : ℤ) - 2)]

private theorem monotoneGenus : Monotone ex := fun x y h =>
  (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem powBoundInProof_644 (s : ℕ) {m n : ℕ} (h : m ≤ n) : ex^[m] s ≤ ex^[n] s := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [Function.iterate_succ_apply']
    have := mulBoundInProof_118 (ex^[n] s)
    omega

end Exponential

variable {R : Type} [CommRing R] {g : ℕ}

section ValuationConditionCondition

private def CoeffCondition_17 (N : ℕ) (y : R⸨X⸩) : Prop := ∀ k : ℕ, N ≤ k → y.coeff (-(k : ℤ)) = 0

private theorem CoeffCondition_17.coeffEqZero_2 {N : ℕ} {y : R⸨X⸩} (h : CoeffCondition_17 N y) (m : ℤ)
    (hm : m + N < 1) : y.coeff m = 0 := by
  have := h (-m).toNat (by omega)
  rwa [show (-(((-m).toNat : ℕ) : ℤ)) = m by omega] at this

private theorem coeffCondition_26 {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : CoeffCondition_4 μ Φ) {N : ℕ}
    {y : R⸨X⸩} (hy : CoeffCondition_17 N y) : CoeffCondition_17 N (Φ y) := fun k hk =>
  (hΦ (1 - N) y fun m hm => hy.coeffEqZero_2 m (by omega)).1 _ (by omega)

private theorem countEqG {G : Finset ℕ} (hG : CardCondition_8 g G) :
    Nat.count (· ∉ G) (2 * g) = g := by
  rw [Nat.count_eq_card_filter_range]
  have hsub : (Finset.range (2 * g)).filter (· ∈ G) = G := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact fun hi => (hG.2 i hi).2
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * g)) (· ∈ G)
  rw [hsub, Finset.card_range, hG.1] at h
  omega

private theorem nthNotMemG (G : Finset ℕ) (n : ℕ) : Nat.nth (· ∉ G) n ∉ G :=
  Nat.nth_mem_of_infinite G.finite_toSet.infinite_compl n

private theorem nthLtMul {G : Finset ℕ} (hG : CardCondition_8 g G) (a : Fin g) :
    Nat.nth (· ∉ G) a < 2 * g :=
  Nat.nth_lt_of_lt_count (by rw [countEqG hG]; exact a.2)

private theorem nthIff (G : Finset ℕ) {a b : Fin g} :
    Nat.nth (· ∉ G) a = Nat.nth (· ∉ G) b ↔ a = b :=
  (Nat.nth_injective G.finite_toSet.infinite_compl).eq_iff.trans Fin.val_inj

private theorem nthEqK {G : Finset ℕ} (hG : CardCondition_8 g G) {k : ℕ} (hk : k ∉ G)
    (hk2Impl : k < 2 * g) : ∃ a : Fin g, Nat.nth (· ∉ G) a = k :=
  ⟨⟨Nat.count (· ∉ G) k, countEqG hG ▸ Nat.count_strict_mono hk hk2Impl⟩, Nat.nth_count hk⟩

private theorem cardCondition_50 {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) : CardCondition_8 g C.cardLeDistBound :=
  ⟨hC.card, hC.range⟩

private theorem subsetAdjoinMem (C : MvPolynomialPolynomialConstBallData R g) (l : ℕ) : C.f l ∈ C.ring :=
  Algebra.subset_adjoin (Set.mem_range_self l)

private theorem coeffCondition_33 {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) {j N : ℕ} (hj : j ∉ C.cardLeDistBound)
    (hAddLeN : j < N) (hN : 2 * g ≤ N) : CoeffCondition_17 N (C.f j) := by
  intro k hk
  have hk' : k ∉ C.cardLeDistBound := fun h => by have := (hC.range k h).2; omega
  have hjk : k ≠ j := by omega
  simp [hC.mvPolynomialEqCoeff j hj k hk', hjk]

private theorem yEqZero_11 {C : MvPolynomialPolynomialConstBallData R g} (hB : IsAdmissibleCoeffCondition) (hC : C.IsAdmissibleImpl) {y : R⸨X⸩}
    (hy : y ∈ C.ring) (h : ∀ k ∉ C.cardLeDistBound, y.coeff (-(k : ℤ)) = 0) : y = 0 := by
  rw [((hB R g C hC).1 y).1 hy]
  have : (fun l : ℕ => y.coeff (-(l : ℤ)) • C.f l) = fun _ => 0 := by
    funext l
    by_cases hl : l ∈ C.cardLeDistBound
    · rw [hC.zero l hl, smul_zero]
    · rw [h l hl, zero_smul]
  rw [this, finsum_zero]

private theorem coeffIdentity_156 {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) (l : ℕ) {k : ℕ} (hk : k ∉ C.cardLeDistBound) :
    (C.f l).coeff (-(k : ℤ)) = if k = l then 1 else 0 := by
  by_cases hl : l ∈ C.cardLeDistBound
  · rw [hC.zero l hl, HahnSeries.coeff_zero]
    split_ifs with h
    · subst h
      exact absurd hl hk
    · rfl
  · exact hC.mvPolynomialEqCoeff l hl k hk

end ValuationConditionCondition

section FiniteDimensionalSubalgebraCondition

private theorem coeffEqZero_10 {x y : R⸨X⸩} {a b : ℤ} (hx : ∀ n < a, x.coeff n = 0)
    (hy : ∀ n < b, y.coeff n = 0) : ∀ n < a + b, (x * y).coeff n = 0 := by
  intro n hn
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ijImpl hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h : ijImpl.1 < a
  · rw [hx _ h, zero_mul]
  · rw [hy _ (by omega), mul_zero]

private theorem laurentSeriesEqZero {y : R⸨X⸩} {a : ℤ} (hy : ∀ n < a, y.coeff n = 0) :
    ∀ n < a - 1, (LaurentSeries.derivative R y).coeff n = 0 := by
  intro n hn
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, hy _ (by push_cast; omega), smul_zero]

end FiniteDimensionalSubalgebraCondition

section Identities

variable {C C' : MvPolynomialPolynomialConstBallData R g} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}

private def matrixInProof_541 (C : MvPolynomialPolynomialConstBallData R g) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (S : Finset ℕ) : Matrix (Fin g) (Fin g) R :=
  Matrix.of fun a b : Fin g => (Φ (C.f (Nat.nth (· ∉ C.cardLeDistBound) a))).coeff (-(Nat.nth (· ∉ S) b : ℤ))

private theorem subalgebraMemMapMem_3 {μ : Rˣ} (hiso : C.subsemiringDep C' μ Φ) (l : ℕ) : Φ (C.f l) ∈ C'.ring := by
  rw [← hiso.2]
  exact Subalgebra.mem_map.2 ⟨_, subsetAdjoinMem C l, rfl⟩

private theorem nthEqMatrix (hB : IsAdmissibleCoeffCondition) (hC : C.IsAdmissibleImpl) (hC' : C'.IsAdmissibleImpl) (hiso : C.subsemiringDep C' 1 Φ)
    {t : R} (ht : C.matrixNth Φ C'.cardLeDistBound * t = 1) (b : Fin g) :
    C'.f (Nat.nth (· ∉ C'.cardLeDistBound) b) = ∑ a : Fin g,
      (t * (matrixInProof_541 C Φ C'.cardLeDistBound).adjugate b a) • Φ (C.f (Nat.nth (· ∉ C.cardLeDistBound) a)) := by
  rw [← sub_eq_zero]
  refine yEqZero_11 hB hC' (sub_mem (subsetAdjoinMem C' _) (sum_mem fun a _ =>
    GenusImpl.aMembership_4 _ _ (subalgebraMemMapMem_3 hiso _))) fun k hk => ?_
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  by_cases hk2Impl : k < 2 * g
  · obtain ⟨b', rfl⟩ := nthEqK (cardCondition_50 hC') hk hk2Impl
    have hM : ∑ a : Fin g, t * (matrixInProof_541 C Φ C'.cardLeDistBound).adjugate b a *
        (Φ (C.f (Nat.nth (· ∉ C.cardLeDistBound) a))).coeff (-(Nat.nth (· ∉ C'.cardLeDistBound) b' : ℤ)) =
        t * ((matrixInProof_541 C Φ C'.cardLeDistBound).adjugate * matrixInProof_541 C Φ C'.cardLeDistBound) b b' := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      simp only [matrixInProof_541, Matrix.of_apply, mul_assoc]
    rw [hM, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ← mul_assoc,
      mul_comm t, show (matrixInProof_541 C Φ C'.cardLeDistBound).det = C.matrixNth Φ C'.cardLeDistBound from rfl, ht, one_mul,
      coeffIdentity_156 hC' _ (nthNotMemG _ _), sub_eq_zero]
    exact if_congr ((nthIff _).trans eq_comm) rfl rfl
  · rw [not_lt] at hk2Impl
    rw [coeffCondition_33 hC' (nthNotMemG _ _) (nthLtMul (cardCondition_50 hC') b) le_rfl k hk2Impl,
      Finset.sum_eq_zero, sub_zero]
    intro a _
    rw [coeffCondition_26 hiso.1 (coeffCondition_33 hC (nthNotMemG _ _)
      (nthLtMul (cardCondition_50 hC) a) le_rfl) k hk2Impl, mul_zero]

private theorem rangeIdentity_228 (hB : IsAdmissibleCoeffCondition) (hC : C.IsAdmissibleImpl) (hC' : C'.IsAdmissibleImpl) (hiso : C.subsemiringDep C' 1 Φ)
    {j : ℕ} (hj : 2 * g ≤ j) :
    C'.f j = Φ (C.f j) - ∑ l ∈ Finset.range j, (Φ (C.f j)).coeff (-(l : ℤ)) • C'.f l := by
  have hjC : j ∉ C.cardLeDistBound := fun h => by have := (hC.range j h).2; omega
  have hjC' : j ∉ C'.cardLeDistBound := fun h => by have := (hC'.range j h).2; omega
  have hFEqMvPolynomial := coeffCondition_33 hC hjC (Nat.lt_succ_self j) (by omega)
  have hlead : (Φ (C.f j)).coeff (-(j : ℤ)) = 1 := by
    rw [(hiso.1 (-(j : ℤ)) (C.f j) fun m hm => hFEqMvPolynomial.coeffEqZero_2 m (by push_cast; omega)).2,
      coeffIdentity_156 hC j hjC]
    simp
  rw [← sub_eq_zero]
  refine yEqZero_11 hB hC' (sub_mem (subsetAdjoinMem C' _) (sub_mem (subalgebraMemMapMem_3 hiso _)
    (sum_mem fun l _ => GenusImpl.aMembership_4 _ _ (subsetAdjoinMem C' _)))) fun k hk => ?_
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul, coeffIdentity_156 hC' _ hk, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  rcases lt_trichotomy k j with h | rfl | h
  · simp [h, h.ne]
  · simp [hlead]
  · simp [h.ne', show ¬k < j by omega, coeffCondition_26 hiso.1 hFEqMvPolynomial k h]

end Identities

section Bounds

variable {ν : RingSeminorm R} {C C' : MvPolynomialPolynomialConstBallData R g} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} {s : ℕ} {t : R}

private theorem boundedDegreeMvPolynomial_38 (ν : RingSeminorm R) (s : ℕ) : Bd ν s 0 :=
  ⟨fun _ _ => HahnSeries.coeff_zero, fun w => by rw [HahnSeries.coeff_zero, map_zero]; positivity⟩

private theorem nLePow_2 {n m : ℕ} (h : n ≤ m) : n ≤ 2 ^ m :=
  h.trans (Nat.lt_two_pow_self).le

private theorem nthNotMem (hB : IsAdmissibleCoeffCondition) (hL : SmoothHypersurfacesEffectiveForm) (onePoint_30 : ν 1 ≤ 1) (hs : 4 * g + 2 ≤ s)
    (hC : C.IsAdmissibleImpl) (hC' : C'.IsAdmissibleImpl) (hiso : C.subsemiringDep C' 1 Φ) (ht : C.matrixNth Φ C'.cardLeDistBound * t = 1)
    (hPowBound_97 : ν t ≤ 2 ^ s) (hΦ : ∀ j ≤ 4 * g + 1, Bd ν s (Φ (C.f j))) (b : Fin g) :
    Bd ν (ex^[3] s) (C'.f (Nat.nth (· ∉ C'.cardLeDistBound) b)) := by
  obtain ⟨-, hy, hsum, -, hdetImpl⟩ := hL R ν onePoint_30
  set σ := 2 * ex (ex s) with hσ
  have hs1 : s ≤ ex s := by have := mulBoundInProof_118 s; omega
  have hs2Impl : ex s ≤ ex (ex s) := by have := mulBoundInProof_118 (ex s); omega
  have hHouseIdentity_2 : ∀ a : Fin g, Bd ν s (Φ (C.f (Nat.nth (· ∉ C.cardLeDistBound) a))) := fun a =>
    hΦ _ (by have := nthLtMul (cardCondition_50 hC) a; omega)
  have hM : ∀ a b', ν (matrixInProof_541 C Φ C'.cardLeDistBound a b') ≤ 2 ^ ex s := fun a b' =>
    (hy s _ (hHouseIdentity_2 a)).2.2.2.2.2 _ (by omega)
  have hadj := (hdetImpl (Fin g) (matrixInProof_541 C Φ C'.cardLeDistBound) (ex s) (by simp; omega) hM).2
  have hcoefImpl : ∀ a, ν (t * (matrixInProof_541 C Φ C'.cardLeDistBound).adjugate b a) ≤ 2 ^ σ := fun a => by
    calc ν (t * _) ≤ ν t * ν _ := map_mul_le_mul ν _ _
      _ ≤ 2 ^ s * 2 ^ ex (ex s) := mul_le_mul hPowBound_97 (hadj b a) (apply_nonneg ν _) (by positivity)
      _ = 2 ^ (s + ex (ex s)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ σ := pow_le_pow_right₀ one_le_two (by omega)
  rw [nthEqMatrix hB hC hC' hiso ht b]
  have h4 := hsum (Fin g) Finset.univ _ (2 * σ)
    (by rw [Finset.card_univ, Fintype.card_fin]; exact nLePow_2 (by omega)) fun a _ =>
    (hy σ _ ((hy s _ (hHouseIdentity_2 a)).1 σ (by omega))).2.2.2.1 _ (hcoefImpl a)
  refine (hy _ _ h4).1 _ ?_
  show 2 * (2 * σ) ≤ ex (ex (ex s))
  have := mulBoundInProof_118 (ex (ex s))
  omega

private theorem strongInductionOnHCLe (hB : IsAdmissibleCoeffCondition) (hL : SmoothHypersurfacesEffectiveForm) (onePoint_30 : ν 1 ≤ 1) (hs : 4 * g + 2 ≤ s)
    (hC : C.IsAdmissibleImpl) (hC' : C'.IsAdmissibleImpl) (hiso : C.subsemiringDep C' 1 Φ) (ht : C.matrixNth Φ C'.cardLeDistBound * t = 1)
    (hPowBound_97 : ν t ≤ 2 ^ s) (hΦ : ∀ j ≤ 4 * g + 1, Bd ν s (Φ (C.f j))) :
    ∀ j ≤ 4 * g + 1, Bd ν (ex^[j + 3] s) (C'.f j) := by
  obtain ⟨-, hy, hsum, -, -⟩ := hL R ν onePoint_30
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  by_cases hjSImpl : j ∈ C'.cardLeDistBound
  · rw [hC'.zero j hjSImpl]
    exact boundedDegreeMvPolynomial_38 ν _
  by_cases hj2 : j < 2 * g
  · obtain ⟨b, rfl⟩ := nthEqK (cardCondition_50 hC') hjSImpl hj2
    exact (hy _ _ (nthNotMem hB hL onePoint_30 hs hC hC' hiso ht hPowBound_97 hΦ b)).1 _
      (powBoundInProof_644 s (by omega))
  rw [not_lt] at hj2
  set σ := ex^[j + 2] s with hσ
  have hSBound_9 : s ≤ σ := powBoundInProof_644 s (m := 0) (by omega)
  have hPowBoundIdentity_26 : ex s ≤ σ := powBoundInProof_644 s (m := 1) (by omega)
  have hlowImpl : ∀ l ∈ Finset.range j, Bd ν (2 * σ) ((Φ (C.f j)).coeff (-(l : ℤ)) • C'.f l) := by
    intro l hl
    rw [Finset.mem_range] at hl
    exact (hy σ _ ((hy _ _ (ih l hl (by omega))).1 σ (powBoundInProof_644 s (by omega)))).2.2.2.1 _
      (((hy s _ (hΦ j hj)).2.2.2.2.2 _ (by omega)).trans (pow_le_pow_right₀ one_le_two hPowBoundIdentity_26))
  have hlowerImpl := hsum ℕ (Finset.range j) _ (2 * σ)
    (by rw [Finset.card_range]; exact nLePow_2 (by omega)) hlowImpl
  have hOneBound_24 : Bd ν (2 * (2 * σ)) (Φ (C.f j)) := (hy s _ (hΦ j hj)).1 _ (by omega)
  have htwo := hsum (Fin 2) Finset.univ ![Φ (C.f j), -∑ l ∈ Finset.range j,
    (Φ (C.f j)).coeff (-(l : ℤ)) • C'.f l] (2 * (2 * σ))
    (by rw [Finset.card_univ, Fintype.card_fin]; exact nLePow_2 (by omega)) fun i _ => by
      fin_cases i
      · simpa using hOneBound_24
      · simpa using (hy _ _ hlowerImpl).2.1
  rw [Fin.sum_univ_two] at htwo
  rw [rangeIdentity_228 hB hC hC' hiso hj2, sub_eq_add_neg]
  refine (hy _ _ (by simpa using htwo)).1 _ ?_
  rw [show j + 3 = (j + 2) + 1 from rfl, Function.iterate_succ_apply', ← hσ]
  have := mulBoundInProof_118 σ
  omega

private theorem powBoundInProof_1652 (hL : SmoothHypersurfacesEffectiveForm) (onePoint_30 : ν 1 ≤ 1) (hC' : C'.IsAdmissibleImpl) {L : ℕ} (hAddLeL : 4 * g + 2 ≤ L)
    (hf : ∀ j ≤ 4 * g + 1, Bd ν L (C'.f j)) : ν C'.arithmeticEqMvPolynomial ≤ 2 ^ ex (3 * ex (4 * L + 3)) := by
  obtain ⟨hsingle, hy, -, -, hdetImpl⟩ := hL R ν onePoint_30
  set E := ex (4 * L + 3) with hE
  have hlength : L ≤ ex L := by have := mulBoundInProof_118 L; omega
  have hLE : ex L ≤ E := monotoneGenus (by omega)
  unfold MvPolynomialPolynomialConstBallData.arithmeticEqMvPolynomial
  refine (hdetImpl _ _ (3 * E) ((Fintype.card_subtype_le _).trans (by simp; omega)) ?_).1
  intro h h'
  rw [Matrix.of_apply]
  have hg : 2 * g ≠ 0 := fun h0 => by have := h.1.2; omega
  have htop : C'.top < 2 * g :=
    (Finset.sup_lt_iff (by rw [Nat.bot_eq_zero]; omega)).2 fun i hi => (hC'.range i hi).2
  have hltInProof_2 : C'.top + 2 * g - (h.1 : ℕ) < 4 * g := by omega
  set m := C'.top + 2 * g - (h.1 : ℕ) with hm
  set y := single (2 * g + 1 : ℤ) (1 : R) * C'.f (h'.1 : ℕ) * LaurentSeries.derivative R (C'.f m) with hydef
  have hyBImpl : Bd ν (4 * L + 3) y := by
    have h1 := hsingle L (2 * g + 1) 1 (by omega) (onePoint_30.trans (one_le_pow₀ one_le_two))
    have h2 := (hy _ _ h1).2.2.2.2.1 _ (hf (h'.1 : ℕ) (by omega))
    have h3 := (hy _ _ h2).2.2.2.2.1 _ ((hy _ _ (hf m (by omega))).2.2.1)
    exact (hy _ _ h3).1 _ (by omega)
  have hvan : ∀ l : ℕ, 4 * g ≤ l → y.coeff (-(l : ℤ)) = 0 := by
    intro l hl
    have hA : ∀ n < (2 * g + 1 : ℤ), (single (2 * g + 1 : ℤ) (1 : R)).coeff n = 0 := fun n hn => by
      rw [HahnSeries.coeff_single_of_ne (by omega)]
    have hB : ∀ n < (1 - 2 * g : ℤ), (C'.f (h'.1 : ℕ)).coeff n = 0 := fun n hn =>
      (coeffCondition_33 hC' h'.2 h'.1.2 le_rfl).coeffEqZero_2 n (by omega)
    have hD : ∀ n < (1 - 4 * g : ℤ), (C'.f m).coeff n = 0 := by
      by_cases hmSImpl : m ∈ C'.cardLeDistBound
      · intro n _
        rw [hC'.zero m hmSImpl, HahnSeries.coeff_zero]
      · exact fun n hn => (coeffCondition_33 hC' hmSImpl hltInProof_2 (by omega)).coeffEqZero_2 n (by push_cast; omega)
    exact coeffEqZero_10 (coeffEqZero_10 hA hB) (laurentSeriesEqZero hD) _ (by omega)
  have pairInProof_27 : C'.conjIdentity C'.top y = y.coeff (-(C'.top : ℤ)) -
      ∑ l ∈ Finset.range (4 * g), y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(C'.top : ℤ)) := by
    unfold MvPolynomialPolynomialConstBallData.conjIdentity
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (4 * g)) ?_]
    intro l hl
    rw [Function.mem_support] at hl
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hl'
    exact hl (by rw [hvan l (by omega), zero_mul])
  rw [pairInProof_27]
  have hcyImpl : ∀ n ≤ ((4 * L + 3 : ℕ) : ℤ), ν (y.coeff n) ≤ 2 ^ E := (hy _ _ hyBImpl).2.2.2.2.2
  have hcf : ∀ l ∈ Finset.range (4 * g), ν ((C'.f l).coeff (-(C'.top : ℤ))) ≤ 2 ^ E := fun l hl =>
    ((hy _ _ (hf l (by rw [Finset.mem_range] at hl; omega))).2.2.2.2.2 _ (by omega)).trans
      (pow_le_pow_right₀ one_le_two hLE)
  have hB1 : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  have hgEImpl : ((4 * g + 1 : ℕ) : ℝ) ≤ 2 ^ E := by exact_mod_cast nLePow_2 (by omega)
  push_cast at hgEImpl
  calc ν (y.coeff (-(C'.top : ℤ)) - ∑ l ∈ Finset.range (4 * g), y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(C'.top : ℤ)))
      ≤ ν (y.coeff (-(C'.top : ℤ))) + ν (∑ l ∈ Finset.range (4 * g), y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(C'.top : ℤ))) :=
        map_sub_le_add ν _ _
    _ ≤ 2 ^ E + ∑ l ∈ Finset.range (4 * g), 2 ^ E * 2 ^ E :=
        add_le_add (hcyImpl _ (by omega)) ((Finset.le_sum_of_subadditive ν (map_zero ν).le (map_add_le_add ν) _ _).trans (Finset.sum_le_sum fun l hl =>
          (map_mul_le_mul ν _ _).trans (mul_le_mul (hcyImpl _ (by omega)) (hcf l hl) (apply_nonneg ν _) (by positivity))))
    _ = 2 ^ E + (4 * g : ℕ) * (2 ^ E * 2 ^ E) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 2 ^ (3 * E) := by
        rw [pow_mul', show (2 : ℝ) ^ E * 2 ^ E = (2 ^ E) ^ 2 by ring]
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right hgEImpl (sq_nonneg ((2 : ℝ) ^ E)), hB1]

end Bounds

theorem hCGenus : ArithmeticGenusCondition_19 := by
  intro hS hL R _ ν g s t C C' Φ onePoint_30 hs hC hC' hiso ht hPowBound_97 hΦ
  have hf := strongInductionOnHCLe hS.genusInProof hL onePoint_30 hs hC hC' hiso ht hPowBound_97 hΦ
  have hmono := (hL R ν onePoint_30).2.1
  have hFLNePolynomial : ∀ j ≤ 4 * g + 1, Bd ν (ex^[4 * g + 4] s) (C'.f j) := fun j hj =>
    (hmono _ _ (hf j hj)).1 _ (powBoundInProof_644 s (by omega))
  refine ⟨fun j hj => (hmono _ _ (hFLNePolynomial j hj)).1 _ (powBoundInProof_644 s (by omega)), ?_⟩
  refine (powBoundInProof_1652 hL onePoint_30 hC' ((powBoundInProof_644 s (m := 0) (by omega)).trans' hs) hFLNePolynomial).trans
    (pow_le_pow_right₀ one_le_two ?_)
  set L := ex^[4 * g + 4] s with hLdef
  have h1 : 4 * L + 3 ≤ ex L := by
    have := powBoundInProof_121 L
    nlinarith
  have h3 : 3 * ex (ex L) ≤ ex (ex (ex L)) := by
    have := mulBoundInProof_118 (ex (ex L))
    omega
  have h4 : ex (3 * ex (4 * L + 3)) ≤ ex (ex (ex (ex L))) :=
    monotoneGenus ((Nat.mul_le_mul_left 3 (monotoneGenus h1)).trans h3)
  calc ex (3 * ex (4 * L + 3)) ≤ ex (ex (ex (ex L))) := h4
    _ = ex^[4 + (4 * g + 4)] s := by rw [Function.iterate_add_apply, hLdef]; rfl
    _ ≤ ex^[9 * (g + 2)] s := powBoundInProof_644 s (by omega)

end Arithmetic.MilnorWood.GenusImpl.PointedCurveCells
