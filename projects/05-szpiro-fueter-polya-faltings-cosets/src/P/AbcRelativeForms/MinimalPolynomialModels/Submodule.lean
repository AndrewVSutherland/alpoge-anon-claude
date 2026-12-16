module
public import P.AbcRelativeForms.MinimalPolynomialModels.EmptyConj

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide
open MvPolynomial IntermediateField

private def rangeInProof_84 (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), f k

private theorem monotoneRange_3 (f : ℕ → ℕ) : Monotone (rangeInProof_84 f) := fun _ _ h =>
  Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))

private theorem rangeBound_30 (f : ℕ → ℕ) (n : ℕ) : f n ≤ rangeInProof_84 f n :=
  Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ n)

def arithmeticSubmoduleMatrix_81 (G : ℕ → ℕ) (b : ℕ) : ℕ := 2 * b + 1 + G b

def submoduleInProof_457 (submoduleInProof_65 submoduleInProof_152 : ℕ → ℕ) (b : ℕ) : ℕ := submoduleInProof_65 (arithmeticSubmoduleMatrix_81 submoduleInProof_152 b)

theorem powLePowLeftPowLePowRight {σ : Type} {X n m : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (h : MatrixDerivationCondition 2 n P)
    (hnm : n ≤ m) : MatrixDerivationCondition X m P :=
  ⟨h.1.trans hnm, h.2.trans ((Nat.pow_le_pow_left hX n).trans (Nat.pow_le_pow_right (by omega) hnm))⟩

theorem oneLePow_30 {X b s : ℕ} (hX : 2 ≤ X) {y : integralClosureIntermediateField s} (h : ∀ χ : integralClosureIntermediateField s →+* ℂ, ‖χ y‖ ≤ 1) :
    DerivationMvPolynomialCondition X b y := by
  intro χ r hr _
  refine (h χ).trans (one_le_pow₀ ?_)
  have : (2 : ℝ) ≤ X := by exact_mod_cast hX
  nlinarith

private theorem ncardLeNcardToFiniteMap (hH : MaxDerivationCondition) {X a b s : ℕ} (hX : 2 ≤ X) {K : intermediateFieldInProof_17 s} {f : K} (h : ArithmeticSubmoduleMatrixCondition X a f)
    (hab : a ≤ b) : ArithmeticSubmoduleMatrixCondition X b f := by
  obtain ⟨y, z, hy, hz, fractionInProof, hHsizeIdentity_2, hz0Impl, hf⟩ := h
  exact ⟨y, z, hy, hz, (hH s X a b y y hX).1 fractionInProof hab, (hH s X a b z z hX).1 hHsizeIdentity_2 hab, hz0Impl, hf⟩

private theorem oneMemOneNeZero {X b s : ℕ} (hX : 2 ≤ X) (K : intermediateFieldInProof_17 s) : ArithmeticSubmoduleMatrixCondition X b (1 : K) :=
  ⟨1, 1, by simp, by simp, oneLePow_30 hX fun χ => by simp,
    oneLePow_30 hX fun χ => by simp, one_ne_zero, by simp⟩

theorem unfoldInProof_10 {X b s : ℕ} (hX : 2 ≤ X) {K : intermediateFieldInProof_17 s} {f : K} (h : ArithmeticSubmoduleMatrixCondition X b f) : ArithmeticSubmoduleMatrixCondition X b (intermediateFieldElim f) := by
  unfold intermediateFieldElim
  split_ifs
  · exact oneMemOneNeZero hX K
  · exact h

theorem isIntegralInProof_177 {s : ℕ} (Θ : integralClosureIntermediateField s) : IsIntegral (fractionRingAlgebraicClosure s) (Θ : algebraicClosureIntegralClosure s) :=
  ((mem_integralClosure_iff (mvPolynomialFractionRing_2 s) (algebraicClosureIntegralClosure s)).1 Θ.2).tower_top

theorem finrankLeMinpoly_3 {s : ℕ} (Θ : integralClosureIntermediateField s) :
    Module.finrank (fractionRingAlgebraicClosure s) (intermediateFieldInProof_38 Θ) ≤ (minpoly (mvPolynomialFractionRing_2 s) Θ).natDegree := by
  have hi : IsIntegral (mvPolynomialFractionRing_2 s) (Θ : algebraicClosureIntegralClosure s) := (mem_integralClosure_iff (mvPolynomialFractionRing_2 s) (algebraicClosureIntegralClosure s)).1 Θ.2
  rw [intermediateFieldInProof_38, adjoin.finrank (isIntegralInProof_177 Θ)]
  have hm := minpoly.monic hi
  have hp : ((minpoly (mvPolynomialFractionRing_2 s) (Θ : algebraicClosureIntegralClosure s)).map (algebraMap (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s))) ≠ 0 :=
    (hm.map _).ne_zero
  have hd := minpoly.degree_le_of_ne_zero (fractionRingAlgebraicClosure s) (Θ : algebraicClosureIntegralClosure s) hp
    (by rw [Polynomial.aeval_map_algebraMap, minpoly.aeval])
  have := Polynomial.natDegree_le_natDegree hd
  rw [hm.natDegree_map] at this
  have heq : minpoly (mvPolynomialFractionRing_2 s) (Θ : algebraicClosureIntegralClosure s) = minpoly (mvPolynomialFractionRing_2 s) Θ :=
    minpoly.algebraMap_eq Subtype.val_injective Θ
  rwa [heq] at this

theorem factorialNormPow {X b₀ b s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ} (hX : 2 ≤ X) (𝔽 : MinpolyNatDegreeDerivationMinpoly X b₀ s d t c) :
    ArithmeticSubmoduleMatrixCondition X b 𝔽.castZeroMapZeroEq := by
  have hζ : DerivationMvPolynomialCondition X b 𝔽.ζ := oneLePow_30 hX fun χ => by
    have h1 : ‖χ 𝔽.ζ‖ ^ d.factorial = 1 := by rw [← norm_pow, ← map_pow, 𝔽.hζ.2.1, map_one, norm_one]
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.factorial_ne_zero d)).1 h1).le
  exact ⟨𝔽.ζ, 1, 𝔽.hζ.1, by simp, hζ, oneLePow_30 hX fun χ => by simp, one_ne_zero,
    by simp [MinpolyNatDegreeDerivationMinpoly.castZeroMapZeroEq]⟩

theorem conjInProof_97 {X b₀ s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ} (hX : 2 ≤ X) (𝔽 : MinpolyNatDegreeDerivationMinpoly X b₀ s d t c)
    (i : Fin d) : ArithmeticSubmoduleMatrixCondition X b₀ (𝔽.conj i) := by
  have hcast : ((𝔽.g₀ : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) = (𝔽.g₀ : algebraicClosureIntegralClosure s) := by simp
  have hz0Impl : (𝔽.g₀ : integralClosureIntermediateField s) ≠ 0 := by
    intro h
    have := congrArg 𝔽.χ h
    rw [map_intCast, map_zero, Int.cast_eq_zero] at this
    exact 𝔽.hg.1 this
  have hg0 : (𝔽.g₀ : algebraicClosureIntegralClosure s) ≠ 0 := by
    rw [← hcast]
    exact fun h => hz0Impl (Subtype.ext h)
  have hMulEqMulNonneg : DerivationMvPolynomialCondition X b₀ (𝔽.g₀ : integralClosureIntermediateField s) := by
    intro χ r hr _
    rw [map_intCast, Complex.norm_intCast]
    have h1 : |(𝔽.g₀ : ℝ)| ≤ (X : ℝ) ^ b₀ := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast 𝔽.hg.2
    refine h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _)
    have : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    nlinarith
  refine ⟨𝔽.y i, 𝔽.g₀, (𝔽.hy i).1, by rw [hcast]; exact intCast_mem _ _, (𝔽.hy i).2.1, hMulEqMulNonneg, hz0Impl, ?_⟩
  rw [hcast]
  simp only [MinpolyNatDegreeDerivationMinpoly.conj, IntermediateField.coe_div, SubringClass.coe_intCast]
  exact div_mul_cancel₀ _ hg0

theorem submoduleConj (hH : MaxDerivationCondition) (hG : IntermediateFieldFiniteDimensional_7) {submoduleInProof_65 submoduleInProof_152 : ℕ → ℕ} (hF : IntermediateFieldFiniteDimensional_6 submoduleInProof_65)
    (hS : MvPolynomialAevalCondition_19 submoduleInProof_152) (hBallMembership_3 : Monotone submoduleInProof_152) {X b₀ b s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ}
    (𝔽 : MinpolyNatDegreeDerivationMinpoly X b₀ s d t c) (hX : 2 ≤ X) (hb₀ : b₀ ≤ b) (hs : s ≤ b) (hd : d ≤ b) (a : PermEquivPermData d) :
    ArithmeticSubmoduleMatrixCondition X (submoduleInProof_457 submoduleInProof_65 submoduleInProof_152 b) (a.algebraMapIdentity 𝔽.castZeroMapZeroEq 𝔽.conj) ∧
      ArithmeticSubmoduleMatrixCondition X (submoduleInProof_457 submoduleInProof_65 submoduleInProof_152 b) (a.val 𝔽.castZeroMapZeroEq 𝔽.conj) := by
  haveI : FiniteDimensional (fractionRingAlgebraicClosure s) (intermediateFieldInProof_38 𝔽.Θ) := adjoin.finiteDimensional (isIntegralInProof_177 𝔽.Θ)
  obtain ⟨𝒟⟩ := hG s (intermediateFieldInProof_38 𝔽.Θ)
  have hStepEqLeISup : b ≤ arithmeticSubmoduleMatrix_81 submoduleInProof_152 b := by unfold arithmeticSubmoduleMatrix_81; omega
  have distCone := hF X (arithmeticSubmoduleMatrix_81 submoduleInProof_152 b) s (intermediateFieldInProof_38 𝔽.Θ) 𝒟 hX (hs.trans hStepEqLeISup)
    ((finrankLeMinpoly_3 𝔽.Θ).trans (𝔽.hΘ.2.trans (hb₀.trans hStepEqLeISup)))
  obtain ⟨P, P', hP, hP', logHeightLeFinrank⟩ := hS d a
  have hMvPolynomialIdentity_3 := logHeightLeFinrank (intermediateFieldInProof_38 𝔽.Θ) 𝔽.castZeroMapZeroEq 𝔽.conj
  have hconj : ∀ i, ArithmeticSubmoduleMatrixCondition X (arithmeticSubmoduleMatrix_81 submoduleInProof_152 b) (𝔽.conj i) := fun i =>
    ncardLeNcardToFiniteMap hH hX (conjInProof_97 hX 𝔽 i) (hb₀.trans hStepEqLeISup)
  have hargs : ∀ o : Option (Fin d × Bool), ArithmeticSubmoduleMatrixCondition X (arithmeticSubmoduleMatrix_81 submoduleInProof_152 b)
      (o.elim 𝔽.castZeroMapZeroEq fun p => if p.2 then (𝔽.conj p.1)⁻¹ else 𝔽.conj p.1) := by
    rintro (_ | ⟨i, _ | _⟩)
    · exact factorialNormPow hX 𝔽
    · exact hconj i
    · exact (distCone.1 _ (hconj i)).1
  have hcard : Fintype.card (Option (Fin d × Bool)) ≤ arithmeticSubmoduleMatrix_81 submoduleInProof_152 b := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, arithmeticSubmoduleMatrix_81]
    omega
  have hSubmoduleEqUnfold : submoduleInProof_152 d ≤ arithmeticSubmoduleMatrix_81 submoduleInProof_152 b := (hBallMembership_3 hd).trans (by unfold arithmeticSubmoduleMatrix_81; omega)
  refine ⟨?_, ?_⟩
  · rw [← hMvPolynomialIdentity_3.1]
    exact distCone.2.2 _ _ P hcard hargs (powLePowLeftPowLePowRight hX hP hSubmoduleEqUnfold)
  · rw [← hMvPolynomialIdentity_3.2]
    exact distCone.2.2 _ _ P' hcard hargs (powLePowLeftPowLePowRight hX hP' hSubmoduleEqUnfold)

end Arithmetic.WittVectorMethod.NumberFieldSide

open Arithmetic.WittVectorMethod.NumberFieldSide in
theorem Arithmetic.WittVectorMethod.NumberFieldSide.arithmeticSubmoduleMatrix_74 : Arithmetic.WittVectorMethod.NumberFieldSide.MonotoneConditionConjCondition_2 := by
  rintro hH hG ⟨submoduleInProof_65, errInProof_15⟩ ⟨submoduleInProof_152, hBallMembership_3⟩
  refine ⟨submoduleInProof_457 (rangeInProof_84 submoduleInProof_65) (rangeInProof_84 submoduleInProof_152), fun G _ hDetEqBy => ?_⟩
  have hF := errInProof_15 _ (monotoneRange_3 submoduleInProof_65) (rangeBound_30 submoduleInProof_65)
  have hS := hBallMembership_3 _ (monotoneRange_3 submoduleInProof_152) (rangeBound_30 submoduleInProof_152)
  intro X b₀ b s d t c 𝔽 hX hb₀ hs hd a
  obtain ⟨h1, h2⟩ := submoduleConj hH hG hF hS (monotoneRange_3 submoduleInProof_152) 𝔽 hX hb₀ hs hd a
  exact ⟨ncardLeNcardToFiniteMap hH hX (unfoldInProof_10 hX h2) (hDetEqBy b), ncardLeNcardToFiniteMap hH hX (unfoldInProof_10 hX h1) (hDetEqBy b)⟩
