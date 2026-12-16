import P.DiophantineApplications.PlaneOcticHeights.MixedExponentBounds

noncomputable section
namespace Arithmetic.SubIffFamCondition
open NumberField IsDedekindDomain Height Module WithZero IntermediateField Arithmetic.LevelSeven Arithmetic.LevelSeven.Field TwoAdicEighthPowers
open Arithmetic.LevelSeven.Field.equivIdentityAlgebraMap

section
variable {M : Type} [Field M] [NumberField M] {x y : M}

theorem logHeightBound_61 (x y : M) : logHeight₁ (x + y) ≤ logHeight₁ x + logHeight₁ y + finrank ℚ M := by
  have := logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at this
  nlinarith [Real.log_two_lt_d9, (Nat.cast_nonneg (finrank ℚ M) : (0 : ℝ) ≤ _)]

theorem logHeightLeFinrank_49 (n : ℕ) : logHeight₁ (n : M) ≤ n * finrank ℚ M := by
  induction n with
  | zero => simp
  | succ n ih => have := logHeightBound_61 (n : M) 1; rw [logHeight₁_one] at this; push_cast; linarith

theorem logHeightLeOfNat (n : ℕ) [n.AtLeastTwo] : logHeight₁ (ofNat(n) : M) ≤ ofNat(n) * finrank ℚ M := logHeightLeFinrank_49 n

theorem logHeightBound_63 {a b : M} (e : x ^ 2 = a * x + -b) : logHeight₁ x ≤ logHeight₁ a + logHeight₁ b + finrank ℚ M := by
  have := logHeightBound_61 (a * x) (-b)
  rw [← e, logHeight₁_pow, logHeight₁_neg] at this
  push_cast at this
  linarith [logHeight₁_mul_le a x]

theorem logHeightBound_62 (t : Fin 4 → M) : logHeight t ≤ ∑ j, logHeight₁ (t j) := by
  have k : ∀ j, logHeight (![t j, 1] ∘ fun i => if i = j then 0 else 1) ≤ logHeight₁ (t j) := fun j =>
    (logHeight_comp_le _ _).trans_eq (logHeight₁_eq_logHeight _).symm
  refine (congrArg logHeight (funext fun i => ?_)).trans_le (((logHeight_mul_le _ _).trans (add_le_add
    ((logHeight_mul_le _ _).trans (add_le_add ((logHeight_mul_le _ _).trans (add_le_add (k 0) (k 1))) (k 2)))
    (k 3))).trans_eq (Fin.sum_univ_four fun j => logHeight₁ (t j)).symm)
  fin_cases i <;> simp

theorem logHeightBound_102 (x y : M) (j : Fin 4) :
    logHeight₁ (expInj_2 x y j) ≤ 4 * (logHeight₁ x + logHeight₁ y) + 4 * finrank ℚ M := by
  have a0 := logHeightLeOfNat (M := M) 2
  have a1 := logHeightBound_61 x 1
  have a2 := logHeight₁_mul_le (2 * x ^ 4) (y ^ 2)
  have a3 := logHeight₁_mul_le 2 (x ^ 4)
  have a4Impl := logHeight₁_mul_le 2 (y ^ 2)
  have ackBound_2 := logHeight₁_mul_le (y ^ 4) ((x + 1) ^ 4)
  have := zero_le_logHeight₁ x
  have := zero_le_logHeight₁ y
  have := zero_le_logHeight₁ (2 : M)
  simp only [logHeight₁_pow, logHeight₁_one, Nat.cast_ofNat] at a1 a2 a3 a4Impl ackBound_2
  fin_cases j <;> simp [expInj_2, logHeight₁_pow, logHeight₁_neg] <;> linarith

theorem logHeightBound_78 (hx : x ≠ 0) (hy : y ≠ 0) (g : singleIdentityLeD x y) : logHeight₁ y ≤ 3 * logHeight₁ x + 8 * finrank ℚ M ∧
    logHeight₁ x + logHeight₁ y ≤ 2 * logHeight₁ (2 * x / (x + 1) ^ 2) + 10 * finrank ℚ M := by
  unfold singleIdentityLeD at g
  have x1 : x + 1 ≠ 0 := fun z => by simp [z, hx, hy] at g
  have a0 := logHeightLeOfNat (M := M) 2
  have a1 := logHeightBound_63 (x := y) (a := 2 * x / (x + 1) ^ 2 + -2) (b := 1) (by field_simp; linear_combination g)
  have a2 := logHeightBound_63 (x := x) (a := 2 * (2 * x / (x + 1) ^ 2)⁻¹ + -2) (b := 1) (by field_simp; ring)
  have a3 := logHeightBound_61 (2 * x / (x + 1) ^ 2) (-2)
  have a4Impl := logHeightBound_61 (2 * (2 * x / (x + 1) ^ 2)⁻¹) (-2)
  have ackBound_2 := logHeight₁_mul_le 2 (2 * x / (x + 1) ^ 2)⁻¹
  have ackBound_3 := logHeight₁_mul_le (2 * x) ((x + 1) ^ 2)⁻¹
  have a7 := logHeightBound_61 x 1
  simp only [logHeight₁_pow, logHeight₁_one, logHeight₁_neg, logHeight₁_inv, Nat.cast_ofNat] at a1 a2 a3 a4Impl ackBound_3 a7
  rw [logHeight₁_inv] at ackBound_2
  rw [← div_eq_mul_inv] at ackBound_3
  constructor <;> linarith [logHeight₁_mul_le 2 x]

theorem logHeightLeFinrank_43 (hx : x ≠ 0) (hy : y ≠ 0) (g : singleIdentityLeD x y) (h : Lw (2 * x / (x + 1) ^ 2) = 0 ∨ x ^ 8 = 1 ∨ y ^ 8 = 1) :
    logHeight₁ x + logHeight₁ y ≤ 36 * finrank ℚ M := by
  have u : ∀ z : M, z ^ 8 = 1 → logHeight₁ z = 0 := fun z e => by simpa [logHeight₁_pow] using congrArg logHeight₁ e
  have a0 := logHeightLeOfNat (M := M) 2
  have := zero_le_logHeight₁ (2 : M)
  obtain ⟨a1, a2⟩ := logHeightBound_78 hx hy g
  rcases h with h | h | h
  · generalize 2 * x / (x + 1) ^ 2 = w at h a2
    simp only [Lw, mul_eq_zero] at h
    rcases h with (h | h) | h
    · have := logHeightBound_63 (x := w) (a := 0) (b := 2) (by linear_combination h)
      rw [logHeight₁_zero] at this; linarith
    · linarith [logHeightBound_63 (x := w) (a := 4) (b := 8) (by linear_combination h), logHeightLeOfNat (M := M) 4, logHeightLeOfNat (M := M) 8]
    · have := logHeightBound_63 (x := w) (a := 1) (b := 2⁻¹) (by linear_combination h / 2)
      rw [logHeight₁_one, logHeight₁_inv] at this; linarith
  · linarith [u x h]
  · linarith [u y h, (logHeightBound_78 hy hx (unfoldLinearCombination x y g)).1]
end

variable {F : Type} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))} (hS : S.Finite)
include hS

theorem countLeLogHeight_3 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (hG : singleIdentityLeD x y) (hg : 2 * x ^ 2 + 3 * x + 2 ≠ 0)
    (h8Impl : ValuationWithZeroCondition S (expInj_2 x y)) : (count fun v : HeightOneSpectrum (𝓞 F) => 1 < v.valuation F x ∨
      v.valuation F (x * (2 * x ^ 2 + 3 * x + 2)) < 1) ≤ 7 / 4 * logHeight₁ x + count (· ∈ S) + 18 * finrank ℚ F := by
  have hI : logHeight₁ (2 * x ^ 2 + 3 * x + 2) ≤ 2 * logHeight₁ x + 32 * finrank ℚ F := by
    have a1 := logHeight₁_mul_le ((4 * x + 3) ^ 2 + 7) 8⁻¹
    have a2 := logHeightBound_61 ((4 * x + 3) ^ 2) 7
    rw [logHeight₁_inv, show ((4 * x + 3) ^ 2 + 7) * 8⁻¹ = 2 * x ^ 2 + 3 * x + 2 by ring] at a1
    rw [logHeight₁_pow, Nat.cast_ofNat] at a2
    linarith [logHeightBound_61 (4 * x) 3, logHeight₁_mul_le 4 x, logHeightLeOfNat (M := F) 3, logHeightLeOfNat (M := F) 4, logHeightLeOfNat (M := F) 7,
      logHeightLeOfNat (M := F) 8]
  have f2 := heightOneSpectrumDistinct_6 (2 : F) two_ne_zero
  have c1 := countBound_3 (· ∈ S) _ hS f2
  have c2 := (countLeLogHeight (2 : F) 1 (fun v => v.valuation F 2 ≠ 1) two_ne_zero fun v h => by
    obtain ⟨k, hk⟩ := valuationEqWithZero_2 v (two_ne_zero (α := F))
    have : v.valuation F 2 < 1 := lt_of_le_of_ne (v.valuation_le_one (K := F) 2) h
    rw [hk, ← exp_zero, exp_lt_exp] at this
    rw [hk, exp_le_exp]; omega).trans (logHeightLeOfNat 2)
  have argInProof_12 : {v | v ∈ S ∨ v.valuation F 2 ≠ 1}.Finite := hS.union f2
  rw [Nat.cast_one, one_mul] at c2
  obtain ⟨A, hA, c1⟩ : ∃ A : HeightOneSpectrum (𝓞 F) → Prop, (∀ v, A v ↔ (v ∈ S ∨ v.valuation F 2 ≠ 1)) ∧
      count A ≤ _ := ⟨_, fun v => Iff.rfl, c1⟩
  replace argInProof_12 : {v | A v}.Finite := argInProof_12.subset fun v hvImpl => (hA v).1 hvImpl
  have hoff : ∀ v, ¬ A v → v ∉ S ∧ v.valuation F 2 = 1 := fun v hvImpl => by
    rw [hA, not_or, not_not] at hvImpl; exact hvImpl
  obtain ⟨Z, hZImpl⟩ : ∃ Z : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, Z v ↔ (¬ A v ∧ v.valuation F x < 1) := ⟨_, fun v => Iff.rfl⟩
  obtain ⟨Pl, hPl⟩ : ∃ Pl : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, Pl v ↔ (¬ A v ∧ 1 < v.valuation F x) := ⟨_, fun v => Iff.rfl⟩
  obtain ⟨ContainsSpecialLinearPrimeCondition, mvPolynomialEval_42⟩ : ∃ ContainsSpecialLinearPrimeCondition : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, ContainsSpecialLinearPrimeCondition v ↔ (¬ A v ∧ v.valuation F (2 * x ^ 2 + 3 * x + 2) < 1) := ⟨_, fun v => Iff.rfl⟩
  have insertOnePoint : ∀ v, Z v → v.valuation F x ≤ WithZero.exp (-((4 : ℕ) : ℤ)) := by
    intro v hvImpl
    obtain ⟨algebraMapInProof_153, hlt⟩ := (hZImpl v).1 hvImpl
    obtain ⟨hvSImpl, h2⟩ := hoff v algebraMapInProof_153
    obtain ⟨m, hm, hxm, hPowIdentity_36⟩ := (valuationEqWithZero_4 v x y hx hy hG h2 hg).1 hlt
    have hm1 : m ≠ 1 := by
      rintro rfl
      simp only [Nat.cast_one, mul_one] at hPowIdentity_36
      exact h8Impl v hvSImpl hPowIdentity_36
    rw [hxm, WithZero.exp_le_exp]
    omega
  have hPb : ∀ v, Pl v → v.valuation F x⁻¹ ≤ WithZero.exp (-((2 : ℕ) : ℤ)) := by
    intro v hvImpl
    obtain ⟨algebraMapInProof_153, hlt⟩ := (hPl v).1 hvImpl
    obtain ⟨hvSImpl, h2⟩ := hoff v algebraMapInProof_153
    obtain ⟨m, hm, hxm⟩ := (valuationEqWithZero_4 v x y hx hy hG h2 hg).2.1 hlt
    rw [map_inv₀, hxm, ← WithZero.exp_neg, WithZero.exp_le_exp]
    omega
  have hBaseMembership : ∀ v, ContainsSpecialLinearPrimeCondition v → v.valuation F (2 * x ^ 2 + 3 * x + 2) ≤ WithZero.exp (-((2 : ℕ) : ℤ)) := by
    intro v hvImpl
    obtain ⟨algebraMapInProof_153, hlt⟩ := (mvPolynomialEval_42 v).1 hvImpl
    obtain ⟨hvSImpl, h2⟩ := hoff v algebraMapInProof_153
    obtain ⟨m, hm, hgm⟩ := (valuationEqWithZero_4 v x y hx hy hG h2 hg).2.2 hlt
    rw [hgm, WithZero.exp_le_exp]
    omega
  have submoduleMatrix_215 := countLeLogHeight x 4 Z hx insertOnePoint
  have hcP := countLeLogHeight x⁻¹ 2 Pl (inv_ne_zero hx) hPb
  have rangeConst := countLeLogHeight _ 2 ContainsSpecialLinearPrimeCondition hg hBaseMembership
  rw [logHeight₁_inv] at hcP
  have hxf := heightOneSpectrumDistinct_6 x hx
  have hSubsetIdentity : {v | Z v}.Finite := hxf.subset fun v hvImpl => ne_of_lt ((hZImpl v).1 hvImpl).2
  have hPf : {v | Pl v}.Finite := hxf.subset fun v hvImpl => ne_of_gt ((hPl v).1 hvImpl).2
  have hGf : {v | ContainsSpecialLinearPrimeCondition v}.Finite :=
    (heightOneSpectrumDistinct_6 _ hg).subset fun v hvImpl => ne_of_lt ((mvPolynomialEval_42 v).1 hvImpl).2
  have hUnionIdentity_7 : {v | Pl v ∨ ContainsSpecialLinearPrimeCondition v}.Finite := (hPf.union hGf).subset fun v hvImpl => hvImpl
  have hUnionIdentity_9 : {v | Z v ∨ (Pl v ∨ ContainsSpecialLinearPrimeCondition v)}.Finite := (hSubsetIdentity.union hUnionIdentity_7).subset fun v hvImpl => hvImpl
  have hUnionIdentity_8 : {v | A v ∨ (Z v ∨ (Pl v ∨ ContainsSpecialLinearPrimeCondition v))}.Finite := (argInProof_12.union hUnionIdentity_9).subset fun v hvImpl => hvImpl
  have hcov : ∀ v, (1 < v.valuation F x ∨ v.valuation F (x * (2 * x ^ 2 + 3 * x + 2)) < 1) →
      A v ∨ (Z v ∨ (Pl v ∨ ContainsSpecialLinearPrimeCondition v)) := by
    intro v hvImpl
    by_cases algebraMapInProof_153 : A v
    · exact Or.inl algebraMapInProof_153
    right
    rcases hvImpl with h | h
    · exact Or.inr (Or.inl ((hPl v).2 ⟨algebraMapInProof_153, h⟩))
    · rw [Valuation.map_mul] at h
      by_cases hx1 : v.valuation F x < 1
      · exact Or.inl ((hZImpl v).2 ⟨algebraMapInProof_153, hx1⟩)
      · refine Or.inr (Or.inr ((mvPolynomialEval_42 v).2 ⟨algebraMapInProof_153, ?_⟩))
        by_contra hg1
        push Not at hx1 hg1
        have : (1 : WithZero (Multiplicative ℤ)) ≤ _ :=
          (one_mul (1 : WithZero (Multiplicative ℤ))).symm.le.trans (mul_le_mul' hx1 hg1)
        exact absurd h (not_lt.2 this)
  have h1 := countBound_2 _ _ hUnionIdentity_8 hcov
  have h2 := countBound_3 A _ argInProof_12 hUnionIdentity_9
  have h3 := countBound_3 Z _ hSubsetIdentity hUnionIdentity_7
  have h4 := countBound_3 Pl ContainsSpecialLinearPrimeCondition hPf hGf
  push_cast at submoduleMatrix_215 hcP rangeConst
  linarith

theorem logHeightLeCount_2 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hA : CastRingHomSeparableCondition_4 A) {s : Fin 4 → F} (i : Fin 4) (s0 : ∀ j, s j ≠ 0)
    (hY : BoxCondition_2 fun j => algebraMap F (AlgebraicClosure F) (s j))
    (h8Impl : ∀ v ∉ S, v.valuation F (s i) ≠ exp (-8 : ℤ) * Finset.univ.sup fun j => v.valuation F (s j)) :
    logHeight s ≤ 512 * count (· ∈ S) +
      (finrank ℚ F * (84 ^ 2 * A 3 3 (finrank ℚ F) 8 + 84 ^ 3) : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
  have d0 : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have hLNonneg : 0 ≤ Real.log |(discr F : ℝ)| := by rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have c0 : 0 ≤ count (· ∈ S) := finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have p1 : 0 ≤ finrank ℚ F * (A 3 3 (finrank ℚ F) 8 * (1 + Real.log |(discr F : ℝ)|)) := by positivity
  have p2 := mul_nonneg d0.le hLNonneg
  push_cast
  obtain ⟨σ, X, Y, l, hX, hY0Impl, hl, hG, hs⟩ := xNeLam _ _ (fun j => (map_ne_zero _).2 (s0 j)) hY
  by_cases e : Lw (2 * X / (X + 1) ^ 2) = 0 ∨ X ^ 8 = 1 ∨ Y ^ 8 = 1
  · have := finiteDimensional_adjoin_pair (Algebra.IsIntegral.isIntegral (R := F) X) (Algebra.IsIntegral.isIntegral Y)
    have := NumberField.of_module_finite F F⟮X, Y⟯
    have m : X ∈ F⟮X, Y⟯ ∧ Y ∈ F⟮X, Y⟯ := ⟨subset_adjoin _ _ (by simp), subset_adjoin _ _ (by simp)⟩
    generalize F⟮X, Y⟯ = M at *
    lift X to M using m.1
    lift Y to M using m.2
    have b := logHeightLeFinrank_43 (x := X) (y := Y) (by simpa using hX) (by simpa using hY0Impl) (Subtype.ext hG)
      (e.imp Subtype.ext (Or.imp Subtype.ext Subtype.ext))
    have r : ∀ j, logHeight₁ (((s (σ 0))⁻¹ • s ∘ σ) j) ≤ 296 * finrank ℚ F := fun j => by
      have o : ∀ j, ((expInj_2 X Y j : M) : AlgebraicClosure F) = expInj_2 (X : AlgebraicClosure F) Y j := fun j => by
        fin_cases j <;> rfl
      have u := letIToAlgebra_4 F M (algebraMap F M) ((s (σ 0))⁻¹ * s (σ j))
      rw [show algebraMap F M ((s (σ 0))⁻¹ * s (σ j)) = (expInj_2 X Y 0)⁻¹ * expInj_2 X Y j from Subtype.ext (by
        show algebraMap F _ _ = ((expInj_2 X Y 0 : M) : AlgebraicClosure F)⁻¹ * (expInj_2 X Y j : M)
        rw [map_mul, map_inv₀, hs, hs, o, o, mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hl, one_mul])] at u
      have a := logHeight₁_mul_le (expInj_2 X Y 0)⁻¹ (expInj_2 X Y j)
      rw [logHeight₁_inv] at a
      refine (div_le_iff₀ d0).1 (u.symm.trans_le ((div_le_iff₀ (Nat.cast_pos.2 finrank_pos)).2 ?_))
      linarith [logHeightBound_102 X Y 0, logHeightBound_102 X Y j]
    have t := logHeightBound_62 ((s (σ 0))⁻¹ • s ∘ σ)
    rw [logHeight_smul_eq_logHeight _ (inv_ne_zero (s0 _)), logHeight_comp_equiv, Fin.sum_univ_four] at t
    linarith [r 0, r 1, r 2, r 3]
  rw [not_or, not_or] at e
  have hF := fun j => (⟨s (σ j), hs j⟩ : l * expInj_2 X Y j ∈ Set.range (algebraMap F (AlgebraicClosure F)))
  obtain ⟨hx, hy⟩ := rangeIdentity_167 _ X Y l hX hY0Impl hl hG hF ((rangeEqZero_16 _ X Y l hX hY0Impl hl hG hF).resolve_right e.1)
  obtain ⟨x, rfl⟩ := hx.resolve_right e.2.1
  obtain ⟨y, rfl⟩ := hy.resolve_right e.2.2
  obtain ⟨π, c, x, y, hπ, hc, hx, hy, g, e'⟩ := mulIdentity_664 _ s σ x y l (ne_zero_of_map hX) (ne_zero_of_map hY0Impl) hl
    hG hs i
  have t := logHeightBound_62 (expInj_2 x y)
  rw [← logHeight_smul_eq_logHeight _ hc, show c • expInj_2 x y = s ∘ π from funext fun j => (e' j).symm,
    logHeight_comp_equiv, Fin.sum_univ_four] at t
  have b : logHeight₁ x ≤ 8 * (count (· ∈ S) + 18 * finrank ℚ F +
      finrank ℚ F * (A 3 3 (finrank ℚ F) 8 * (1 + Real.log |(discr F : ℝ)|))) := by
    by_cases q : 2 * x ^ 2 + 3 * x + 2 = 0
    · have a1 := logHeightBound_63 (x := x) (a := -(3 * 2⁻¹)) (b := 1) (by linear_combination q / 2)
      have a2 := logHeight₁_mul_le (3 : F) 2⁻¹
      rw [logHeight₁_neg, logHeight₁_one] at a1
      rw [logHeight₁_inv] at a2
      linarith [logHeightLeOfNat (M := F) 2, logHeightLeOfNat (M := F) 3]
    have h1 := countLeLogHeight_3 hS hx hy g q (keyUniv_2 S s π c x y i hπ hc e' h8Impl)
    have h2 := mul_le_mul_of_nonneg_right (hA _ polynomialCastRingHom 3 _ 8 polynomialBound_39 F rfl x
      (by rw [polynomialEqPow]; exact mul_ne_zero hx q)) d0.le
    rw [← Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int polynomialInProof_55,
      polynomialIdentity_66, polynomialEqPow, ht, mul_assoc, div_mul_cancel₀ _ d0.ne', add_mul,
      div_mul_cancel₀ _ d0.ne', show ((3 : ℕ) : ℝ) - 1 - 1 / (((8 : ℕ) : ℝ) + 1) = 17 / 9 by norm_num] at h2
    linarith
  linarith [logHeightBound_102 x y 0, logHeightBound_102 x y 1, logHeightBound_102 x y 2, logHeightBound_102 x y 3, (logHeightBound_78 hx hy g).1]

open Arithmetic.V.EffectiveForm Corollaries VojtaEffective.ClosedImpl LevelSeven.ExplicitInequalitiesImpl in
theorem logHeightLeAck_2 {s : Fin 4 → F} (p : IsNondegenerateZeroSum s) (i : Fin 4) (h : ∀ v ∉ S, ∀ k,
      (∀ j, v.valuation F (s j) ≤ v.valuation F (s k)) → v.valuation F (s i / s k) ≠ exp (-8 : ℤ) ∧
        ∀ j, v.valuation F (s j / s k) = 1 ∨ v.valuation F (s j / s k) ≤ exp (-7 : ℤ)) :
    logHeight s ≤ ack 13 28 * count (· ∈ S) + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|) := by
  have h7 : countHeightOneSpectrum s ≤ count (· ∈ S) := countBound_2 _ _ hS fun v ⟨j, k, h1, h2, h3⟩ =>
    by_contra fun z => ((h v z k h1).2 j).elim h2.ne h3.not_ge
  have h8Impl : ∀ v ∉ S, v.valuation F (s i) ≠ exp (-8 : ℤ) * Finset.univ.sup fun j => v.valuation F (s j) :=
    fun v hvImpl e => by
      obtain ⟨k, -, algebraMapIdentity_6⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun j => v.valuation F (s j)
      refine (h v hvImpl k fun j => (Finset.le_sup (Finset.mem_univ j)).trans_eq algebraMapIdentity_6).1 ?_
      rwa [map_div₀, div_eq_iff ((Valuation.ne_zero_iff _).2 (p.2.1 k)), ← algebraMapIdentity_6]
  refine (boxConditionLeAck F s p).elim (fun y => (logHeightLeCount_2 hS (arithmeticLevelSeven_2 (corollariesInProof_85 abcStatementRelativeInequalityAt_4)) i p.2.1 y h8Impl).trans
    (add_le_add (mul_le_mul_of_nonneg_right (Nat.ofNat_le_cast.2 ((show 512 ≤ 8 ^ 8 by norm_num).trans
      ((addLeAck 6 le_rfl le_rfl).2.2.trans (ack_mono_right 13 (by norm_num)))))
      (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)) (mul_le_mul_of_nonneg_right
        (Nat.cast_le.2 ?_) (add_nonneg zero_le_one (by rw [Real.log_abs]; exact Real.log_intCast_nonneg _)))))
    fun b => b.trans (by gcongr)
  generalize finrank ℚ F = d
  have k : ∀ x, x = ack 12 (d + 8) → 84 ≤ x → d ≤ x →
      d * (84 ^ 2 * corollariesInProof_48 corollariesInProof_24 corollariesInProof_27 E.A0Impl 3 3 d 8 + 84 ^ 3) ≤ ack 13 (d + 28) := fun x e hx hd => by
    have c : ∀ e < x, ∀ n ≤ x, Le 5 11 x (corollariesInProof_48 corollariesInProof_24 corollariesInProof_27 E.A0Impl e e d n) := fun e he n hn => by
      obtain ⟨a, b⟩ := sizeBound_10 (show 4 ≤ x by omega) e 0 e (e + 1) n ⟨he.le⟩ ⟨he⟩ ⟨hn⟩
      have a : Le 5 5 x (corollariesInProof_24 e e n) := .polynomialIdentityAckLeAck (a.le.trans (ackBound_23 _ _ _)) (by omega) (by lLeSubring)
      have b : Le 5 5 x (corollariesInProof_27 e e n) := .polynomialIdentityAckLeAck (b.le.trans (ackBound_23 _ _ _)) (by omega) (by lLeSubring)
      have c : Le 5 10 x (E.A0Impl d (corollariesInProof_24 e e n)) :=
        .polynomialIdentityAckLeAck ((E.towerBoundInProof_4 _ _).trans (towerLeAck 9 _)) (by omega) (by lLeSubring)
      exact c.add (b.mono (by omega))
    replace c := c 3 (by omega) 8 (by omega)
    generalize corollariesInProof_48 corollariesInProof_24 corollariesInProof_27 E.A0Impl 3 3 d 8 = z at c ⊢
    have c : Le 5 19 x (d * (84 ^ 2 * z + 84 ^ 3)) := by lLeSubring
    exact c.le.trans (e ▸ (Function.iterate_succ_apply (ack 12) 19 (d + 8)).ge.trans (ackBound_23 12 20 (d + 8)))
  exact k _ rfl ((le_trans (by norm_num) (addLeAck (a := 8) (b := 8) 5 le_rfl le_rfl).2.2).trans
    (ack_mono_right 12 (Nat.le_add_left _ _))) ((Nat.le_add_right d 8).trans (lt_ack_right 12 _).le)

theorem logHeightLeAck (c x : Fin 4 → F) (n : Fin 4 → ℕ) (h7 : ∀ i, 7 ≤ n i) (h8Impl : ∃ i, n i ≠ 8)
    (p : IsNondegenerateZeroSum fun i => c i * x i ^ n i)
    (h : ∀ v ∉ S, (∀ i, v.valuation F (c i) = 1 ∧ v.valuation F (x i) ≤ 1) ∧ ∃ i, v.valuation F (x i) = 1) :
    logHeight (fun i => c i * x i ^ n i) ≤
      ack 13 28 * count (· ∈ S) + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|) := by
  obtain ⟨i, hi⟩ := h8Impl
  refine logHeightLeAck_2 hS p i fun v hvImpl k hk => ?_
  obtain ⟨h1, l, hl⟩ := h v hvImpl
  have g := fun j => heightOneSpectrumSupport_2.nIdentity_19 _ ((Valuation.ne_zero_iff _).2 (ne_zero_pow (by have := h7 j; omega)
    (right_ne_zero_of_mul (p.2.1 j)))) (h1 j).2 _ (h7 j)
  simp only [map_div₀, map_mul, map_pow, (h1 _).1, one_mul] at hk ⊢
  rw [le_antisymm (pow_le_one' (h1 k).2 _) (by simpa [hl] using hk l)]
  simp only [div_one]
  exact ⟨mt (g i).2 hi, fun j => (g j).1⟩

omit hS in
theorem logHeightBound_59 (N : ℕ) (h7 : 7 ≤ N) (h8Impl : N ≠ 8) (c x : Fin 4 → F) (p : IsNondegenerateZeroSum fun i => c i * x i ^ N) :
    N * logHeight x ≤ logHeight c⁻¹ + (ack 13 28 * (count fun v : HeightOneSpectrum (𝓞 F) =>
      ∃ i, v.valuation F (c i) ≠ 1) + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|)) := by
  have c0 := fun i => left_ne_zero_of_mul (p.2.1 i)
  rw [← logHeight_pow, show x ^ N = c⁻¹ * fun i => c i * x i ^ N from funext fun i =>
    (inv_mul_cancel_left₀ (c0 i) _).symm]
  refine (logHeight_mul_le _ _).trans (add_le_add le_rfl (logHeightLeAck_2 (heightOneSpectrumDistinct_4 c0) p 0 fun v hvImpl k hk => ?_))
  have g := fun j => matrixIdentity_3 h7 (t := 1) (i := j) (j := k) (fun i => div_ne_zero (p.2.1 i) one_ne_zero) hvImpl
    (by rw [div_one, div_one]) (by
      rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (p.2.1 k)))).2 (hk j) :
      v.valuation F (c j * x j ^ N / (c k * x k ^ N)) ≤ 1)
  exact ⟨mt (g 0).2 h8Impl, fun j => (g j).1⟩

end Arithmetic.SubIffFamCondition
