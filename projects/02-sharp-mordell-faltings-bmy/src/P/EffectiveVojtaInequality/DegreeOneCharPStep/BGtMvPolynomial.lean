module
public import P.EffectiveVojtaInequality.DegreeOneTransfer.LogPos

@[expose] public section

noncomputable section
namespace Arithmetic.V.DegreeOneTransfer
open NumberField Module AbcStatement
open Arithmetic.modularFormCard (varLocalHeight logDiscr)

section Laws
variable {F : Type} [Field F] [NumberField F]

private lemma mulLeAdd_3 (bGt : NumberFieldMaxCondition) (x y : 𝓞 F) : varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := ((bGt F).2 x y).1

private lemma addLeMax_5 (bGt : NumberFieldMaxCondition) (x y : 𝓞 F) : varLocalHeight (x + y) ≤ max (varLocalHeight x) (varLocalHeight y) + 1 :=
  ((bGt F).2 x y).2.1

private lemma normEqInfinitePlace (bGt : NumberFieldMaxCondition) (x : 𝓞 F) (hx : x ≠ 0) :
    intLogHeight (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) :=
  ((bGt F).2 x x).2.2.2.2.2.2.2.1 hx

private lemma infinitePlaceIff (bGt : NumberFieldMaxCondition) (x : 𝓞 F) (L : ℝ) (hL : 0 ≤ L) :
    varLocalHeight x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ((bGt F).2 x x).2.2.2.2.2.2.2.2.1 L hL

private lemma arithmeticEqLog (bGt : NumberFieldMaxCondition) (n : ℤ) : varLocalHeight (n : 𝓞 F) = intLogHeight n := ((bGt F).2 0 0).2.2.2.2.2.2.2.2.2 n

private lemma valueEqZero_33 (bGt : NumberFieldMaxCondition) : varLocalHeight (0 : 𝓞 F) = 0 := by
  have h := arithmeticEqLog bGt (F := F) 0
  rw [Int.cast_zero] at h
  rw [h]
  norm_num [intLogHeight]

private lemma mulBoundInProof_99 (bGt : NumberFieldMaxCondition) (k : ℤ) {L : ℝ} (hL : 1 ≤ L) :
    varLocalHeight (k : 𝓞 F) ≤ (⌈intLogHeight k⌉₊ : ℝ) * L := by
  rw [arithmeticEqLog bGt]
  exact (Nat.le_ceil _).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hL)

private lemma addBound_274 (bGt : NumberFieldMaxCondition) {A B : 𝓞 F} {N₁ N₂ : ℕ} {L : ℝ} (h₁ : varLocalHeight A ≤ N₁ * L)
    (h₂ : varLocalHeight B ≤ N₂ * L) (hL : 1 ≤ L) : varLocalHeight (A + B) ≤ ((N₁ + N₂ + 1 : ℕ) : ℝ) * L := by
  refine (addLeMax_5 bGt A B).trans ?_
  have hMulEqMulNonneg_16 : 0 ≤ (N₁ : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hMulEqMulNonneg_24 : 0 ≤ (N₂ : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hm : max (varLocalHeight A) (varLocalHeight B) ≤ (N₁ : ℝ) * L + N₂ * L := max_le (by linarith) (by linarith)
  push_cast
  linarith

private lemma mulLeAdd_30 (bGt : NumberFieldMaxCondition) {A B : 𝓞 F} {N : ℕ} {L : ℝ} (h₁ : varLocalHeight A ≤ N * L) (h₂ : varLocalHeight B ≤ L) :
    varLocalHeight (A * B) ≤ ((N + 1 : ℕ) : ℝ) * L := by
  refine (mulLeAdd_3 bGt A B).trans ?_
  push_cast
  linarith

end Laws

section Substitution
variable {γ α R : Type} [CommRing R]

private lemma mvPolynomialIdentity_157 (c : γ → R) (k : ℤ) :
    specialize c (MvPolynomial.C k : MvPolynomial (γ ⊕ α) ℤ) = MvPolynomial.C (k : R) := by
  unfold Arithmetic.V.DegreeOneTransfer.specialize
  simp

private lemma addIdentity_571 (c : γ → R) (p q : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (p + q) = specialize c p + specialize c q := by
  unfold Arithmetic.V.DegreeOneTransfer.specialize
  simp

private lemma mvPolynomialIdentity_185 (c : γ → R) (p : MvPolynomial (γ ⊕ α) ℤ) (g : γ) :
    specialize c (p * MvPolynomial.X (.inl g)) = specialize c p * MvPolynomial.C (c g) := by
  unfold Arithmetic.V.DegreeOneTransfer.specialize
  simp

private lemma mvPolynomialIdentity_217 (c : γ → R) (p : MvPolynomial (γ ⊕ α) ℤ) (l : α) :
    specialize c (p * MvPolynomial.X (.inr l)) = specialize c p * MvPolynomial.X l := by
  unfold Arithmetic.V.DegreeOneTransfer.specialize
  simp

private lemma mvPolynomialLeOne_2 (l : α) : (MvPolynomial.X l : MvPolynomial α R).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_monomial_le (Finsupp.single l 1) (1 : R)).trans ?_
  simp

private lemma derivationEqMvPolynomial (c : γ → R) (x : α → R) (k : ℤ) :
    derivationInProof_2 c x (MvPolynomial.C k : MvPolynomial (γ ⊕ α) ℤ) = k := by
  simp [Arithmetic.V.derivationInProof_2]

private lemma derivationIdentity_95 (c : γ → R) (x : α → R) (g : γ) :
    derivationInProof_2 c x (MvPolynomial.X (.inl g) : MvPolynomial (γ ⊕ α) ℤ) = c g := by
  simp [Arithmetic.V.derivationInProof_2]

private lemma derivationIdentity_125 (c : γ → R) (x : α → R) (l : α) :
    derivationInProof_2 c x (MvPolynomial.X (.inr l) : MvPolynomial (γ ⊕ α) ℤ) = x l := by
  simp [Arithmetic.V.derivationInProof_2]

end Substitution

theorem mvPolynomialInductionOn_11 (bGt : NumberFieldMaxCondition) : MvPolynomialTotalDegreeCondition_37 := by
  intro γ α f
  classical
  induction f using MvPolynomial.induction_on with
  | C k =>
    refine ⟨⌈intLogHeight k⌉₊, ?_, ?_⟩
    · intro R _ c
      rw [mvPolynomialIdentity_157, MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    · intro F _ _ c L hL _
      refine ⟨fun a => ?_, fun x _ => ?_⟩
      · rw [mvPolynomialIdentity_157, MvPolynomial.coeff_C]
        split_ifs
        · exact mulBoundInProof_99 bGt k hL
        · rw [valueEqZero_33 bGt]
          exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
      · rw [derivationEqMvPolynomial]
        exact mulBoundInProof_99 bGt k hL
  | add p q hp hq =>
    obtain ⟨N₁, hd₁, hs₁⟩ := hp
    obtain ⟨N₂, hd₂, hs₂⟩ := hq
    refine ⟨N₁ + N₂ + 1, ?_, ?_⟩
    · intro R _ c
      rw [addIdentity_571]
      have h₁ := hd₁ R c
      have h₂ := hd₂ R c
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by omega) (by omega))
    · intro F _ _ c L hL hc
      refine ⟨fun a => ?_, fun x hx => ?_⟩
      · rw [addIdentity_571, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        exact addBound_274 bGt ((hs₁ F c L hL hc).1 a) ((hs₂ F c L hL hc).1 a) hL
      · rw [map_add]
        exact addBound_274 bGt ((hs₁ F c L hL hc).2 x hx) ((hs₂ F c L hL hc).2 x hx) hL
  | mul_X p i hp =>
    obtain ⟨N, hd, hs⟩ := hp
    rcases i with g | l
    · refine ⟨N + 1, ?_, ?_⟩
      · intro R _ c
        rw [mvPolynomialIdentity_185]
        have h := hd R c
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C]
        omega
      · intro F _ _ c L hL hc
        refine ⟨fun a => ?_, fun x hx => ?_⟩
        · rw [mvPolynomialIdentity_185, mul_comm, MvPolynomial.coeff_C_mul, mul_comm]
          exact mulLeAdd_30 bGt ((hs F c L hL hc).1 a) (hc g)
        · rw [map_mul, derivationIdentity_95]
          exact mulLeAdd_30 bGt ((hs F c L hL hc).2 x hx) (hc g)
    · refine ⟨N + 1, ?_, ?_⟩
      · intro R _ c
        rw [mvPolynomialIdentity_217]
        exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hd R c) (mvPolynomialLeOne_2 l))
      · intro F _ _ c L hL hc
        refine ⟨fun a => ?_, fun x hx => ?_⟩
        · rw [mvPolynomialIdentity_217, MvPolynomial.coeff_mul_X']
          split_ifs
          · refine ((hs F c L hL hc).1 _).trans ?_
            push_cast
            linarith
          · rw [valueEqZero_33 bGt]
            exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
        · rw [map_mul, derivationIdentity_125]
          exact mulLeAdd_30 bGt ((hs F c L hL hc).2 x hx) (hx l)

theorem finrankCastPos (bGt : NumberFieldMaxCondition) (cofInProof : NumberFieldIdealCondition_15) : NumberFieldIdealCondition := by
  intro F _ _ I hI t ht
  classical
  have hd0Impl : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hd1Impl : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.mpr Module.finrank_pos
  have hOneLeLogDiscr : 1 ≤ logDiscr F := (bGt F).1
  have hmult : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have inlInr : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
  have hNpos : (0 : ℝ) < Ideal.absNorm I := by exact_mod_cast Nat.pos_of_ne_zero inlInr
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ w : InfinitePlace F, (w.mult : ℝ) * t w - Real.log (Ideal.absNorm I) :=
    ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; linarith
  have hDBound : (finrank ℚ F : ℝ) * (D / finrank ℚ F) = D := by field_simp
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = ⌈Real.exp (D / finrank ℚ F)⌉₊ := ⟨_, rfl⟩
  have hy1 : 1 ≤ Real.exp (D / finrank ℚ F) := Real.one_le_exp (div_nonneg hD0 hd0Impl.le)
  have hExpEqLeCeil : Real.exp (D / finrank ℚ F) ≤ X := hX ▸ Nat.le_ceil _
  have hXPos : (0 : ℝ) < X := by linarith
  have hXLeMax : (X : ℝ) ≤ 2 * Real.exp (D / finrank ℚ F) := by
    have := hX ▸ Nat.ceil_lt_add_one (Real.exp_pos (D / finrank ℚ F)).le
    linarith
  have hLogEqLogLeLog_23 : D / finrank ℚ F ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) hExpEqLeCeil
    rwa [Real.log_exp] at this
  have hLogEqBy_158 : Real.log X ≤ D / finrank ℚ F + Real.log 2 := by
    have := Real.log_le_log hXPos hXLeMax
    rwa [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp, add_comm] at this
  have hprodImpl : ∏ w : InfinitePlace F, Real.exp (t w - D / finrank ℚ F) ^ w.mult = (Ideal.absNorm I : ℝ) := by
    have e1 : ∀ w : InfinitePlace F, Real.exp (t w - D / finrank ℚ F) ^ w.mult =
        Real.exp (w.mult * (t w - D / finrank ℚ F)) := fun w => (Real.exp_nat_mul _ _).symm
    have e2 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (t w - D / finrank ℚ F) = Real.log (Ideal.absNorm I) := by
      have e3Impl : ∀ w : InfinitePlace F, (w.mult : ℝ) * (t w - D / finrank ℚ F) =
          (w.mult : ℝ) * t w - (w.mult : ℝ) * (D / finrank ℚ F) := fun w => mul_sub _ _ _
      rw [Finset.sum_congr rfl (fun w _ => e3Impl w), Finset.sum_sub_distrib, ← Finset.sum_mul, hmult, hDBound, hD]
      ring
    rw [Finset.prod_congr rfl (fun w _ => e1 w), ← Real.exp_sum, e2, Real.exp_log hNpos]
  obtain ⟨u, hIntegerIdentity_2, hu0, hubImpl⟩ :=
    cofInProof F I hI (fun w => Real.exp (t w - D / finrank ℚ F)) (fun w => Real.exp_pos _) hprodImpl.ge
  have hKMembership_3 : (u : F) ≠ 0 := by exact_mod_cast hu0
  have hValuationEqZeroLtIff_2 : ∀ w : InfinitePlace F, 0 < w (u : F) := fun w => InfinitePlace.pos_iff.mpr hKMembership_3
  have hupImpl : ∀ w : InfinitePlace F, Real.log (w (u : F)) ≤ logDiscr F + (t w - D / finrank ℚ F) := by
    intro w
    have := Real.log_le_log (hValuationEqZeroLtIff_2 w) (hubImpl w)
    rwa [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at this
  have hnorm : Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (u : F)) := by
    rw [← normEqInfinitePlace bGt u hu0]
    have hdvd : Ideal.absNorm I ∣ Ideal.absNorm (Ideal.span {u}) :=
      Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem I).2 hIntegerIdentity_2)
    rw [Ideal.absNorm_span_singleton] at hdvd
    have hNeInProof : (Algebra.norm ℤ u).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hu0)
    have hle : (Ideal.absNorm I : ℝ) ≤ |((Algebra.norm ℤ u : ℤ) : ℝ)| := by
      have h := Nat.le_of_dvd (Nat.pos_of_ne_zero hNeInProof) hdvd
      have h' : ((Ideal.absNorm I : ℕ) : ℝ) ≤ (((Algebra.norm ℤ u).natAbs : ℕ) : ℝ) := by exact_mod_cast h
      rwa [Nat.cast_natAbs, Int.cast_abs] at h'
    unfold intLogHeight
    exact Real.log_le_log hNpos (hle.trans (le_max_right _ _))
  have hXne : X ≠ 0 := by exact_mod_cast hXPos.ne'
  have hClosedBallMembership : (X : 𝓞 F) ≠ 0 := by
    intro h
    have h' := congrArg (fun z : 𝓞 F => (z : F)) h
    simp only [map_natCast, map_zero] at h'
    exact hXne (by exact_mod_cast h')
  have hw : ∀ w : InfinitePlace F, w (((X : 𝓞 F) * u : 𝓞 F) : F) = X * w (u : F) := by
    intro w
    have e : (((X : 𝓞 F) * u : 𝓞 F) : F) = (X : F) * (u : F) := by push_cast; ring
    rw [e, map_mul, InfinitePlace.map_natCast]
  have hLogEqBy_18 : ∀ w : InfinitePlace F,
      Real.log (w (((X : 𝓞 F) * u : 𝓞 F) : F)) = Real.log X + Real.log (w (u : F)) := by
    intro w
    rw [hw w, Real.log_mul hXPos.ne' (hValuationEqZeroLtIff_2 w).ne']
  obtain ⟨e, he⟩ : ∃ e : InfinitePlace F → ℝ,
      ∀ w, e w = Real.log (w (((X : 𝓞 F) * u : 𝓞 F) : F)) - t w := ⟨_, fun _ => rfl⟩
  have hA0Impl : 0 ≤ logDiscr F + Real.log 2 := by linarith [Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)]
  have germInProof_15 : ∀ w, e w ≤ logDiscr F + Real.log 2 := by
    intro w
    rw [he, hLogEqBy_18]
    linarith [hupImpl w]
  have hsum : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * e w := by
    have e1 : ∀ w : InfinitePlace F, (w.mult : ℝ) * e w =
        (w.mult : ℝ) * Real.log X + ((w.mult : ℝ) * Real.log (w (u : F)) - (w.mult : ℝ) * t w) := by
      intro w
      rw [he, hLogEqBy_18]
      ring
    rw [Finset.sum_congr rfl (fun w _ => e1 w), Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hmult]
    have h1 : D ≤ (finrank ℚ F : ℝ) * Real.log X := by
      have := mul_le_mul_of_nonneg_left hLogEqLogLeLog_23 hd0Impl.le
      rwa [hDBound] at this
    rw [hD] at h1
    linarith
  have hlowImpl : ∀ w, -((finrank ℚ F : ℝ) * (logDiscr F + Real.log 2)) ≤ e w := by
    intro w
    have h1 := Finset.add_sum_erase Finset.univ (fun v : InfinitePlace F => (v.mult : ℝ) * e v) (Finset.mem_univ w)
    have h2 : ∑ v ∈ Finset.univ.erase w, (v.mult : ℝ) * e v ≤
        ∑ v : InfinitePlace F, (v.mult : ℝ) * (logDiscr F + Real.log 2) :=
      (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (germInProof_15 v) (Nat.cast_nonneg _)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun v _ _ => mul_nonneg (Nat.cast_nonneg _) hA0Impl)
    rw [← Finset.sum_mul, hmult] at h2
    have hm1 : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
    have h3 : -((finrank ℚ F : ℝ) * (logDiscr F + Real.log 2)) ≤ (w.mult : ℝ) * e w := by
      linarith
    by_cases hIsIntegralIdentity_3 : 0 ≤ e w
    · linarith [mul_nonneg hd0Impl.le hA0Impl]
    · have hNotLeIdentity := not_le.mp hIsIntegralIdentity_3
      nlinarith
  have hLogIdentity_3 : Real.log 2 ≤ logDiscr F := by linarith [Real.log_two_lt_d9]
  refine ⟨(X : 𝓞 F) * u, Ideal.mul_mem_left I _ hIntegerIdentity_2, mul_ne_zero hClosedBallMembership hu0, fun w => ?_⟩
  rw [← he, abs_le]
  constructor
  · have := hlowImpl w
    nlinarith
  · have := germInProof_15 w
    nlinarith

theorem mvPolynomialInProof_128 (bGt : NumberFieldMaxCondition) : NumberFieldLogCondition_2 := by
  intro F ι _ _ _ x
  classical
  choose n hn hy differentiableOnEqExp hw using fun i => logPos_9 (x i)
  choose y₀ hy₀ using hy
  have hFinrankIdentity : ∀ i, 0 ≤ ht (x i) := fun i => div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hH : ∀ i, ht (x i) ≤ ∑ j, ht (x j) := fun i => Finset.single_le_sum (fun j _ => hFinrankIdentity j) (Finset.mem_univ i)
  have hd0Impl : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hNpos : 0 < ∏ i, n i := Finset.prod_pos fun i _ => hn i
  have hLogBound_38 : Real.log ((∏ i, n i : ℕ) : ℝ) ≤ finrank ℚ F * ∑ i, ht (x i) := by
    rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (hn i).ne'), Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => differentiableOnEqExp i
  have hyx : ∀ i, ((((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i : 𝓞 F) : F) =
      ((∏ j, n j : ℕ) : F) * x i := by
    intro i
    have e : ((((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i : 𝓞 F) : F) =
        ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : F) * (y₀ i : F) := by
      change algebraMap (𝓞 F) F _ = _
      rw [map_mul, map_natCast]
    rw [e, hy₀ i, ← mul_assoc, ← Nat.cast_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  refine ⟨∏ i, n i, fun i => ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i, hNpos, hLogBound_38,
    fun i => ⟨hyx i, ?_⟩⟩
  have hL : 0 ≤ 2 * (finrank ℚ F : ℝ) * ∑ j, ht (x j) :=
    mul_nonneg (mul_nonneg zero_le_two hd0Impl) (Finset.sum_nonneg fun j _ => hFinrankIdentity j)
  rw [infinitePlaceIff bGt _ _ hL]
  intro w
  rw [hyx i, map_mul, InfinitePlace.map_natCast]
  have hExpEqLtOfLtOfLe : ((∏ j, n j : ℕ) : ℝ) ≤ Real.exp (finrank ℚ F * ∑ j, ht (x j)) := by
    have hpos : (0 : ℝ) < ((∏ j, n j : ℕ) : ℝ) := by exact_mod_cast hNpos
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr hLogBound_38
  have hwx : w (x i) ≤ Real.exp (finrank ℚ F * ∑ j, ht (x j)) := by
    have h1 := hw i w
    have h2 : Real.log (max 1 (w (x i))) ≤ finrank ℚ F * ∑ j, ht (x j) :=
      h1.trans (mul_le_mul_of_nonneg_left (hH i) hd0Impl)
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))] at h2
    exact (le_max_right _ _).trans h2
  calc ((∏ j, n j : ℕ) : ℝ) * w (x i)
      ≤ Real.exp (finrank ℚ F * ∑ j, ht (x j)) * Real.exp (finrank ℚ F * ∑ j, ht (x j)) :=
        mul_le_mul hExpEqLtOfLtOfLe hwx (apply_nonneg w _) (Real.exp_pos _).le
    _ = Real.exp (2 * (finrank ℚ F : ℝ) * ∑ j, ht (x j)) := by rw [← Real.exp_add]; ring_nf

theorem bGtMvPolynomial : SubmoduleMatrixCoreCondition_3 := fun bGt => ⟨finrankCastPos bGt, mvPolynomialInductionOn_11 bGt, mvPolynomialInProof_128 bGt⟩

end Arithmetic.V.DegreeOneTransfer
