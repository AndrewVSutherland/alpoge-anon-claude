module
public import P.AbcRelativeForms.MinimalPolynomialModels.MinpolyIsRoot

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide
open Polynomial

theorem prodLeMultiset (M : ℝ) (hM : 1 ≤ M) (Z : Multiset ℂ) (hZImpl : ∀ z ∈ Z, ‖z‖ ≤ M) :
    ∀ k, ‖((Z.map fun z => X - C z).prod).coeff k‖ ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z := by
  induction Z using Multiset.induction_on with
  | empty =>
    intro k
    rw [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero, pow_zero, mul_one, coeff_one]
    split_ifs <;> simp
  | cons a Z ih =>
    intro k
    have hQ := ih fun z hz => hZImpl z (Multiset.mem_cons_of_mem hz)
    have ha : ‖a‖ ≤ M := hZImpl a (Multiset.mem_cons_self a Z)
    have hB : 0 ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z := by positivity
    have hMBound_8 : 2 ^ Multiset.card Z * M ^ Multiset.card Z ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z * M :=
      le_mul_of_one_le_right hB hM
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_comm]
    rcases k with _ | k
    · rw [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, norm_mul, norm_neg]
      calc ‖((Z.map fun z => X - C z).prod).coeff 0‖ * ‖a‖
          ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z * M := mul_le_mul (hQ 0) ha (norm_nonneg _) hB
        _ ≤ 2 ^ (Multiset.card Z + 1) * M ^ (Multiset.card Z + 1) := by
          have : 0 ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z * M := by positivity
          rw [pow_succ, pow_succ]; nlinarith
    · rw [coeff_mul_X_sub_C]
      calc ‖((Z.map fun z => X - C z).prod).coeff k - ((Z.map fun z => X - C z).prod).coeff (k + 1) * a‖
          ≤ ‖((Z.map fun z => X - C z).prod).coeff k‖ + ‖((Z.map fun z => X - C z).prod).coeff (k + 1)‖ * ‖a‖ := by
            rw [← norm_mul]; exact norm_sub_le _ _
        _ ≤ 2 ^ Multiset.card Z * M ^ Multiset.card Z + 2 ^ Multiset.card Z * M ^ Multiset.card Z * M :=
            add_le_add (hQ k) (mul_le_mul (hQ _) ha (norm_nonneg _) hB)
        _ ≤ 2 ^ (Multiset.card Z + 1) * M ^ (Multiset.card Z + 1) := by
          rw [pow_succ, pow_succ]; nlinarith

theorem sumLeMultiset (M : ℝ) (W : Multiset ℂ) (hW : ∀ w ∈ W, ‖w‖ ≤ M) :
    ‖W.sum‖ ≤ Multiset.card W * M := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons a W ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]
    have h1 := ih fun w hw => hW w (Multiset.mem_cons_of_mem hw)
    have h2 := hW a (Multiset.mem_cons_self a W)
    push_cast
    linarith [norm_add_le a W.sum]

theorem powBoundInProof_444 {u : ℝ} (hu : 2 ≤ u) (N : ℕ) : (N : ℝ) ≤ u ^ N := by
  have h : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast (Nat.lt_two_pow_self).le
  exact h.trans (pow_le_pow_left₀ (by norm_num) hu N)

theorem powBoundInProof_939 {u : ℝ} (hu : 2 ≤ u) {d N : ℕ} (b : ℕ) (hd : d ≤ N) :
    2 ^ d * (u ^ b) ^ d ≤ u ^ (N * b + N) := by
  calc 2 ^ d * (u ^ b) ^ d ≤ u ^ d * (u ^ b) ^ d := by gcongr
    _ = u ^ (d + b * d) := by rw [← pow_mul, ← pow_add]
    _ ≤ u ^ (N * b + N) := pow_le_pow_right₀ (by linarith) (by nlinarith)

theorem nontrivialInProof_4.nextCoeffIdentity_2 {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] {p : R[X]}
    (hp : p.Monic) (f : R →+* S) : (p.map f).nextCoeff = f p.nextCoeff := by
  unfold nextCoeff
  rw [hp.natDegree_map]
  split_ifs <;> simp [coeff_map]

variable {s : ℕ}

theorem aIdentity_79 {y a : algebraicClosureIntegralClosure s} (hy : IsIntegral (mvPolynomialFractionRing_2 s) y)
    (ha : aeval a (minpoly (mvPolynomialFractionRing_2 s) y) = 0) : ∃ φ : algebraicClosureIntegralClosure s ≃ₐ[fractionRingAlgebraicClosure s] algebraicClosureIntegralClosure s, φ y = a := by
  have nonnegativeGt : IsIntegral (fractionRingAlgebraicClosure s) y := hy.tower_top
  have hF := minpoly.isIntegrallyClosed_eq_field_fractions' (fractionRingAlgebraicClosure s) hy
  have oneLeExpExp : aeval a (minpoly (fractionRingAlgebraicClosure s) y) = 0 := by
    rw [hF, aeval_map_algebraMap]
    exact ha
  exact minpoly.exists_algEquiv_of_root' nonnegativeGt.isAlgebraic oneLeExpExp

theorem minpolyEqProd (y : integralClosureIntermediateField s) :
    ∃ Z : Multiset (integralClosureIntermediateField s), (minpoly (mvPolynomialFractionRing_2 s) y).map derivationInProof_4 = (Z.map fun z => X - C z).prod ∧
      Multiset.card Z = (minpoly (mvPolynomialFractionRing_2 s) y).natDegree ∧
      ∀ z ∈ Z, ∃ φ : algebraicClosureIntegralClosure s ≃ₐ[fractionRingAlgebraicClosure s] algebraicClosureIntegralClosure s, φ (y : algebraicClosureIntegralClosure s) = (z : algebraicClosureIntegralClosure s) := by
  have hyCImpl : IsIntegral (mvPolynomialFractionRing_2 s) (y : algebraicClosureIntegralClosure s) := y.2
  have hqCImpl : minpoly (mvPolynomialFractionRing_2 s) (y : algebraicClosureIntegralClosure s) = minpoly (mvPolynomialFractionRing_2 s) y :=
    minpoly.algebraMap_eq Subtype.val_injective y
  have hqm : (minpoly (mvPolynomialFractionRing_2 s) (y : algebraicClosureIntegralClosure s)).Monic := minpoly.monic hyCImpl
  set p := (minpoly (mvPolynomialFractionRing_2 s) (y : algebraicClosureIntegralClosure s)).map (algebraMap (mvPolynomialFractionRing_2 s) (algebraicClosureIntegralClosure s)) with hSpanIdentity
  have hpmImpl : p.Monic := hqm.map _
  have hcard : Multiset.card p.roots = p.natDegree := splits_iff_card_roots.1 (IsAlgClosed.splits p)
  have hp : (p.roots.map fun a => X - C a).prod = p := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hpmImpl hcard
  have oneLeExpExp : ∀ a ∈ p.roots, aeval a (minpoly (mvPolynomialFractionRing_2 s) (y : algebraicClosureIntegralClosure s)) = 0 := fun a ha => by
    have h := (mem_roots'.1 ha).2
    rwa [IsRoot, hSpanIdentity, eval_map, ← aeval_def] at h
  have hint : ∀ a ∈ p.roots, IsIntegral (mvPolynomialFractionRing_2 s) a := fun a ha =>
    ⟨_, hqm, by rw [← aeval_def]; exact oneLeExpExp a ha⟩
  set Z : Multiset (integralClosureIntermediateField s) := p.roots.attach.map fun a => (⟨a.1, hint a.1 a.2⟩ : integralClosureIntermediateField s) with hZImpl
  refine ⟨Z, ?_, ?_, ?_⟩
  · apply Polynomial.map_injective (algebraMap (integralClosureIntermediateField s) (algebraicClosureIntegralClosure s)) Subtype.val_injective
    have hL : ((minpoly (mvPolynomialFractionRing_2 s) y).map derivationInProof_4).map (algebraMap (integralClosureIntermediateField s) (algebraicClosureIntegralClosure s)) = p := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, ← hqCImpl]
    have hR : ((Z.map fun z => X - C z).prod).map (algebraMap (integralClosureIntermediateField s) (algebraicClosureIntegralClosure s)) =
        (p.roots.map fun a => X - C a).prod := by
      rw [hZImpl, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map,
        ← Multiset.attach_map_val' p.roots (fun a => X - C a)]
      congr 1
      apply Multiset.map_congr rfl
      intro a _
      simp
    rw [hL, hR, hp]
  · rw [hZImpl, Multiset.card_map, Multiset.card_attach, hcard, hSpanIdentity, hqm.natDegree_map, hqCImpl]
  · intro z hz
    obtain ⟨⟨a, ha⟩, _, rfl⟩ := Multiset.mem_map.1 (hZImpl ▸ hz)
    exact aIdentity_79 hyCImpl (oneLeExpExp a ha)

end Arithmetic.WittVectorMethod.NumberFieldSide

open Polynomial IntermediateField Arithmetic.WittVectorMethod.NumberFieldSide in
theorem Arithmetic.WittVectorMethod.NumberFieldSide.arithmeticSubmoduleMatrix_28 : Arithmetic.WittVectorMethod.NumberFieldSide.ArithmeticSubmoduleMatrixCondition_21 := by
  intro PtsBijOnCondition YPairCondition artinLSeries_9 b N s K _ y hy hX hN hH
  obtain ⟨Z, hZp, hZc, hNextCoeff⟩ := minpolyEqProd y
  have hyI : IsIntegral (mvPolynomialFractionRing_2 s) y := integralClosure.isIntegral y
  have hyCImpl : IsIntegral (mvPolynomialFractionRing_2 s) (y : algebraicClosureIntegralClosure s) := y.2
  have hqm : (minpoly (mvPolynomialFractionRing_2 s) y).Monic := minpoly.monic hyI
  have hqCImpl : minpoly (mvPolynomialFractionRing_2 s) (y : algebraicClosureIntegralClosure s) = minpoly (mvPolynomialFractionRing_2 s) y :=
    minpoly.algebraMap_eq Subtype.val_injective y
  have hF : minpoly (fractionRingAlgebraicClosure s) (y : algebraicClosureIntegralClosure s) =
      (minpoly (mvPolynomialFractionRing_2 s) y).map (algebraMap (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s)) := by
    rw [← hqCImpl]
    exact minpoly.isIntegrallyClosed_eq_field_fractions' (fractionRingAlgebraicClosure s) hyCImpl
  have hK : minpoly (fractionRingAlgebraicClosure s) (⟨y, hy⟩ : K) = (minpoly (mvPolynomialFractionRing_2 s) y).map (algebraMap (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s)) := by
    rw [← hF]
    exact (minpoly.algebraMap_eq (algebraMap K (algebraicClosureIntegralClosure s)).injective ⟨y, hy⟩).symm
  have hIsIntegralIdentity : IsIntegral (fractionRingAlgebraicClosure s) (⟨y, hy⟩ : K) := IsIntegral.of_finite _ _
  have hdegImpl : (minpoly (mvPolynomialFractionRing_2 s) y).natDegree ≤ N := by
    have h := minpoly.natDegree_le (A := fractionRingAlgebraicClosure s) (⟨y, hy⟩ : K)
    rw [hK, hqm.natDegree_map] at h
    exact h.trans hN
  have hHZ : ∀ z ∈ Z, DerivationMvPolynomialCondition artinLSeries_9 b z := by
    intro z hz
    obtain ⟨φ, hφ⟩ := hNextCoeff z hz
    have hint : IsIntegral (mvPolynomialFractionRing_2 s) (φ (y : algebraicClosureIntegralClosure s)) := by
      rw [hφ]
      exact z.2
    have h := (PtsBijOnCondition s artinLSeries_9 b b y y hX).2.2.2.2.2.2 φ hint hH
    have e : (⟨φ (y : algebraicClosureIntegralClosure s), hint⟩ : integralClosureIntermediateField s) = z := Subtype.ext hφ
    rwa [e] at h
  have hmapImpl : ∀ χ : integralClosureIntermediateField s →+* ℂ,
      ((minpoly (mvPolynomialFractionRing_2 s) y).map derivationInProof_4).map χ = ((Z.map χ).map fun w => X - C w).prod := by
    intro χ
    rw [hZp, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro z _
    simp
  have hu : ∀ r : ℝ, 1 ≤ r → (2 : ℝ) ≤ artinLSeries_9 * r := fun r hr => by
    have : (2 : ℝ) ≤ artinLSeries_9 := by exact_mod_cast hX
    nlinarith
  have hbound : ∀ (χ : integralClosureIntermediateField s →+* ℂ) (r : ℝ), 1 ≤ r → (∀ i, ‖χ (derivationInProof_4 (MvPolynomial.X i))‖ ≤ r) →
      ∀ w ∈ Z.map χ, ‖w‖ ≤ ((artinLSeries_9 : ℝ) * r) ^ b := by
    intro χ r hr hχ w hw
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hw
    exact hHZ z hz χ r hr hχ
  have hcoeff : ∀ k, DerivationMvPolynomialCondition artinLSeries_9 (N * b + N) (derivationInProof_4 ((minpoly (mvPolynomialFractionRing_2 s) y).coeff k)) := by
    intro k χ r hr hχ
    have e : χ (derivationInProof_4 ((minpoly (mvPolynomialFractionRing_2 s) y).coeff k)) = (((Z.map χ).map fun w => X - C w).prod).coeff k := by
      rw [← hmapImpl, coeff_map, coeff_map]
    rw [e]
    refine (prodLeMultiset _ (one_le_pow₀ (by linarith [hu r hr])) _ (hbound χ r hr hχ) k).trans ?_
    rw [Multiset.card_map, hZc]
    exact powBoundInProof_939 (hu r hr) b hdegImpl
  refine ⟨⟨hdegImpl.trans ?_, fun k => ?_⟩, hdegImpl, ?_, ?_⟩
  · calc N ≤ N * b + N := Nat.le_add_left _ _
      _ ≤ (s + 1) * (N * b + N) := Nat.le_mul_of_pos_left _ (Nat.succ_pos s)
  · have h := (YPairCondition artinLSeries_9 (N * b + N) s _ hX (hcoeff k)).2.2
    have e : (s + 1) * (N * b + N) = N * b + N + s * (N * b + N) := by ring
    rw [e]
    exact h
  · have htrImpl := trace_eq_finrank_mul_minpoly_nextCoeff (fractionRingAlgebraicClosure s) (⟨y, hy⟩ : K)
    refine ⟨(Module.finrank (fractionRingAlgebraicClosure s)⟮(⟨y, hy⟩ : K)⟯ K : mvPolynomialFractionRing_2 s) * -(minpoly (mvPolynomialFractionRing_2 s) y).nextCoeff, ?_, ?_⟩
    · rw [htrImpl, hK, nextCoeff_map (IsFractionRing.injective (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s)), map_mul, map_neg, map_natCast]
    · intro χ r hr hχ
      have hu0 : (0 : ℝ) ≤ artinLSeries_9 * r := by linarith [hu r hr]
      have hfd : Module.finrank (fractionRingAlgebraicClosure s) (fractionRingAlgebraicClosure s)⟮(⟨y, hy⟩ : K)⟯ = (minpoly (mvPolynomialFractionRing_2 s) y).natDegree := by
        rw [IntermediateField.adjoin.finrank hIsIntegralIdentity, hK, hqm.natDegree_map]
      have : Module.Free (fractionRingAlgebraicClosure s) (fractionRingAlgebraicClosure s)⟮(⟨y, hy⟩ : K)⟯ := Module.Free.of_divisionRing _ _
      have : Module.Free (fractionRingAlgebraicClosure s)⟮(⟨y, hy⟩ : K)⟯ K := Module.Free.of_divisionRing _ _
      have hmul := Module.finrank_mul_finrank (fractionRingAlgebraicClosure s) (fractionRingAlgebraicClosure s)⟮(⟨y, hy⟩ : K)⟯ K
      have hnext : χ (derivationInProof_4 (minpoly (mvPolynomialFractionRing_2 s) y).nextCoeff) = -(Z.map χ).sum := by
        rw [← nontrivialInProof_4.nextCoeffIdentity_2 hqm, ← nontrivialInProof_4.nextCoeffIdentity_2 (hqm.map _), hmapImpl,
          multiset_prod_X_sub_C_nextCoeff]
      simp only [map_mul, map_neg, map_natCast]
      rw [hnext, neg_neg, norm_mul, Complex.norm_natCast]
      have hs := sumLeMultiset _ _ (hbound χ r hr hχ)
      rw [Multiset.card_map, hZc] at hs
      have hmdImpl : Module.finrank (fractionRingAlgebraicClosure s)⟮(⟨y, hy⟩ : K)⟯ K * (minpoly (mvPolynomialFractionRing_2 s) y).natDegree ≤ N := by
        rw [mul_comm, ← hfd, hmul]
        exact hN
      have hFinrankEqBy_4 : ((Module.finrank (fractionRingAlgebraicClosure s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) * ((minpoly (mvPolynomialFractionRing_2 s) y).natDegree : ℝ)) ≤ N := by
        exact_mod_cast hmdImpl
      calc (Module.finrank (fractionRingAlgebraicClosure s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) * ‖(Z.map χ).sum‖
          ≤ (Module.finrank (fractionRingAlgebraicClosure s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) *
            ((minpoly (mvPolynomialFractionRing_2 s) y).natDegree * ((artinLSeries_9 : ℝ) * r) ^ b) :=
            mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
        _ = ((Module.finrank (fractionRingAlgebraicClosure s)⟮(⟨y, hy⟩ : K)⟯ K : ℝ) * ((minpoly (mvPolynomialFractionRing_2 s) y).natDegree : ℝ)) *
            ((artinLSeries_9 : ℝ) * r) ^ b := by ring
        _ ≤ N * ((artinLSeries_9 : ℝ) * r) ^ b := mul_le_mul_of_nonneg_right hFinrankEqBy_4 (pow_nonneg hu0 _)
        _ ≤ ((artinLSeries_9 : ℝ) * r) ^ N * ((artinLSeries_9 : ℝ) * r) ^ b :=
            mul_le_mul_of_nonneg_right (powBoundInProof_444 (hu r hr) N) (pow_nonneg hu0 _)
        _ = ((artinLSeries_9 : ℝ) * r) ^ (b + N) := by rw [← pow_add, add_comm]
  · by_cases hy0 : y = 0
    · have h0 : ∀ c, DerivationMvPolynomialCondition artinLSeries_9 c (0 : integralClosureIntermediateField s) := fun c χ r hr _ => by
        rw [map_zero, norm_zero]
        exact pow_nonneg (by linarith [hu r hr]) _
      refine ⟨0, 0, by simp, by simp [hy0], fun h => absurd hy0 h, ?_, h0 _⟩
      rw [map_zero]
      exact h0 _
    · have hd0Impl : 0 < (minpoly (mvPolynomialFractionRing_2 s) y).natDegree := minpoly.natDegree_pos hyI
      refine ⟨(minpoly (mvPolynomialFractionRing_2 s) y).coeff 0, -aeval y (divX (minpoly (mvPolynomialFractionRing_2 s) y)), ?_, ?_,
        fun _ h => ?_,
        (PtsBijOnCondition s artinLSeries_9 (N * b + N) (2 * (N * b + N)) (derivationInProof_4 ((minpoly (mvPolynomialFractionRing_2 s) y).coeff 0)) y hX).1 (hcoeff 0) (by omega), ?_⟩
      · have e : ((-aeval y (divX (minpoly (mvPolynomialFractionRing_2 s) y)) : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) =
            -aeval (y : algebraicClosureIntegralClosure s) (divX (minpoly (mvPolynomialFractionRing_2 s) y)) := by
          rw [show ((-aeval y (divX (minpoly (mvPolynomialFractionRing_2 s) y)) : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) =
            -((aeval y (divX (minpoly (mvPolynomialFractionRing_2 s) y)) : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) from rfl]
          congr 1
          exact (aeval_algHom_apply (integralClosureIntermediateField s).val y _).symm
        have e2 : aeval (y : algebraicClosureIntegralClosure s) (divX (minpoly (mvPolynomialFractionRing_2 s) y)) =
            K.val (aeval (⟨y, hy⟩ : K) ((divX (minpoly (mvPolynomialFractionRing_2 s) y)).map (algebraMap (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s)))) := by
          rw [← aeval_algHom_apply, aeval_map_algebraMap]
          rfl
        rw [e, e2]
        exact neg_mem (aeval (⟨y, hy⟩ : K) _).2
      · have h0 := minpoly.aeval (mvPolynomialFractionRing_2 s) y
        have h := congrArg (aeval y) (divX_mul_X_add (minpoly (mvPolynomialFractionRing_2 s) y))
        rw [h0, map_add, map_mul, aeval_X, aeval_C] at h
        linear_combination h
      · have nonnegativeGt : IsIntegral (fractionRingAlgebraicClosure s) (y : algebraicClosureIntegralClosure s) := hyCImpl.tower_top
        have hSubtypeDistinct_2 : (y : algebraicClosureIntegralClosure s) ≠ 0 := fun h' => hy0 (Subtype.ext h')
        have h1 := minpoly.coeff_zero_ne_zero nonnegativeGt hSubtypeDistinct_2
        rw [hF, coeff_map, h, map_zero] at h1
        exact h1 rfl
      · intro χ r hr hχ
        have hu0 : (0 : ℝ) ≤ artinLSeries_9 * r := by linarith [hu r hr]
        have hsum : aeval y (divX (minpoly (mvPolynomialFractionRing_2 s) y)) =
            ∑ i ∈ Finset.range (minpoly (mvPolynomialFractionRing_2 s) y).natDegree, derivationInProof_4 ((minpoly (mvPolynomialFractionRing_2 s) y).coeff (i + 1)) * y ^ i := by
          rw [aeval_eq_sum_range' (show (divX (minpoly (mvPolynomialFractionRing_2 s) y)).natDegree < (minpoly (mvPolynomialFractionRing_2 s) y).natDegree by
            rw [natDegree_divX_eq_natDegree_tsub_one]; omega)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [coeff_divX, Algebra.smul_def]
        rw [hsum, map_neg, map_sum, norm_neg]
        calc ‖∑ i ∈ Finset.range (minpoly (mvPolynomialFractionRing_2 s) y).natDegree,
              χ (derivationInProof_4 ((minpoly (mvPolynomialFractionRing_2 s) y).coeff (i + 1)) * y ^ i)‖
            ≤ ∑ i ∈ Finset.range (minpoly (mvPolynomialFractionRing_2 s) y).natDegree,
              ‖χ (derivationInProof_4 ((minpoly (mvPolynomialFractionRing_2 s) y).coeff (i + 1)) * y ^ i)‖ := norm_sum_le _ _
          _ ≤ ∑ i ∈ Finset.range (minpoly (mvPolynomialFractionRing_2 s) y).natDegree,
              ((artinLSeries_9 : ℝ) * r) ^ (N * b + N) * ((artinLSeries_9 : ℝ) * r) ^ (N * b) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [map_mul, map_pow, norm_mul, norm_pow]
            refine mul_le_mul (hcoeff (i + 1) χ r hr hχ) ?_ (pow_nonneg (norm_nonneg _) _) (pow_nonneg hu0 _)
            calc ‖χ y‖ ^ i ≤ (((artinLSeries_9 : ℝ) * r) ^ b) ^ i := pow_le_pow_left₀ (norm_nonneg _) (hH χ r hr hχ) i
              _ ≤ (((artinLSeries_9 : ℝ) * r) ^ b) ^ N :=
                pow_le_pow_right₀ (one_le_pow₀ (by linarith [hu r hr])) (by have := Finset.mem_range.1 hi; omega)
              _ = ((artinLSeries_9 : ℝ) * r) ^ (N * b) := by rw [← pow_mul, Nat.mul_comm b N]
          _ = (minpoly (mvPolynomialFractionRing_2 s) y).natDegree * (((artinLSeries_9 : ℝ) * r) ^ (N * b + N) * ((artinLSeries_9 : ℝ) * r) ^ (N * b)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ((artinLSeries_9 : ℝ) * r) ^ N * (((artinLSeries_9 : ℝ) * r) ^ (N * b + N) * ((artinLSeries_9 : ℝ) * r) ^ (N * b)) :=
            mul_le_mul_of_nonneg_right ((Nat.cast_le.2 hdegImpl).trans (powBoundInProof_444 (hu r hr) N))
              (mul_nonneg (pow_nonneg hu0 _) (pow_nonneg hu0 _))
          _ = ((artinLSeries_9 : ℝ) * r) ^ (2 * (N * b + N)) := by
            rw [← pow_add, ← pow_add]
            congr 1
            ring
