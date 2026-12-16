import P.ArithmeticHyperbolicity.SpecializationHeights.ArithmeticCondition
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Resultant.Basic

noncomputable section

open Height

namespace Arithmetic.BombieriLang.DegreeOfDegreeOfMulLeTheory

theorem pEqZero_55 {r N : ℕ} (P : MvPolynomial (Fin r) ℚ)
    (hdegImpl : ∀ j, P.degreeOf j ≤ N)
    (logHeightLeFinrank : ∀ x : Fin r → Fin (N + 1), MvPolynomial.eval (fun j => (((x j : ℕ) : ℤ) : ℚ)) P = 0) :
    P = 0 := by
  classical
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P
    (fun _ => (Finset.range (N + 1)).image (fun k : ℕ => (k : ℚ))) ?_ ?_
  · intro j
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le (hdegImpl j)
  · intro y hy
    choose k hk uInProof_2 using fun j => Finset.mem_image.mp (hy j)
    have hy' : y = fun j => ((((⟨k j, Finset.mem_range.mp (hk j)⟩ : Fin (N + 1)) : ℕ) : ℤ) : ℚ) := by
      funext j
      simp [← uInProof_2 j]
    rw [hy']
    exact logHeightLeFinrank _

def AlgebraMapMvPolynomialCondition_2 {r : ℕ} {ι : Type} (h : MvPolynomial (Fin r) ℚ) (C : ℝ) (D : ℕ)
    (c : ι → FractionRing (MvPolynomial (Fin r) ℚ)) (a : ι → MvPolynomial (Fin r) ℚ)
    (b : MvPolynomial (Fin r) ℚ) : Prop :=
  b ≠ 0 ∧ (∀ i, c i * algebraMap _ _ b = algebraMap _ _ (a i)) ∧
    (∀ j, MvPolynomial.degreeOf j b ≤ D) ∧ (∀ i j, MvPolynomial.degreeOf j (a i) ≤ D) ∧
    ∀ t₀ : Fin r → ℤ, MvPolynomial.eval (fun j => (t₀ j : ℚ)) (h * b) ≠ 0 →
      ∀ i, logHeight₁ (MvPolynomial.eval (fun j => (t₀ j : ℚ)) (a i) /
        MvPolynomial.eval (fun j => (t₀ j : ℚ)) b) ≤ C * (1 + ∑ j, logHeight₁ (t₀ j : ℚ))

theorem mvPolynomialNeLogHeight {r : ℕ} (ι : Type) [Finite ι] (h : MvPolynomial (Fin r) ℚ) (hh : h ≠ 0)
    (C : ℝ) (D : ℕ) :
    {c : ι → FractionRing (MvPolynomial (Fin r) ℚ) | ∃ (a : ι → MvPolynomial (Fin r) ℚ)
      (b : MvPolynomial (Fin r) ℚ), b ≠ 0 ∧ (∀ i, c i * algebraMap _ _ b = algebraMap _ _ (a i)) ∧
      (∀ j, MvPolynomial.degreeOf j b ≤ D) ∧ (∀ i j, MvPolynomial.degreeOf j (a i) ≤ D) ∧
      ∀ t₀ : Fin r → ℤ, MvPolynomial.eval (fun j => (t₀ j : ℚ)) (h * b) ≠ 0 →
        ∀ i, logHeight₁ (MvPolynomial.eval (fun j => (t₀ j : ℚ)) (a i) /
          MvPolynomial.eval (fun j => (t₀ j : ℚ)) b) ≤ C * (1 + ∑ j, logHeight₁ (t₀ j : ℚ))}.Finite := by
  classical
  show {c | ∃ a b, AlgebraMapMvPolynomialCondition_2 h C D c a b}.Finite
  have hmem : ∀ c : ι → FractionRing (MvPolynomial (Fin r) ℚ),
      c ∈ {c | ∃ a b, AlgebraMapMvPolynomialCondition_2 h C D c a b} → ∃ a b, AlgebraMapMvPolynomialCondition_2 h C D c a b :=
    fun _ hc => hc
  choose! a b hab using hmem
  set N : ℕ := 3 * D + ∑ j, h.degreeOf j
  set B : ℝ := ∑ x : Fin r → Fin (N + 1),
    |C * (1 + ∑ j, logHeight₁ ((((x j : ℕ) : ℤ) : ℚ)))|
  let pt : (Fin r → Fin (N + 1)) → Fin r → ℚ := fun x j => (((x j : ℕ) : ℤ) : ℚ)
  let F : (ι → FractionRing (MvPolynomial (Fin r) ℚ)) → ι × (Fin r → Fin (N + 1)) → Option ℚ :=
    fun c p => if MvPolynomial.eval (pt p.2) (h * b c) ≠ 0 then
      some (MvPolynomial.eval (pt p.2) (a c p.1) / MvPolynomial.eval (pt p.2) (b c)) else none
  refine Set.Finite.of_injOn (f := F)
    (t := Set.pi Set.univ (fun _ => insert none (some '' {q : ℚ | logHeight₁ q ≤ B}))) ?_ ?_ ?_
  · intro c hc p _
    obtain ⟨-, -, -, -, hFinrankIdentity⟩ := hab c hc
    dsimp only [F]
    split_ifs with hp
    · refine Set.mem_insert_of_mem _ ⟨_, ?_, rfl⟩
      refine (hFinrankIdentity (fun j => ((p.2 j : ℕ) : ℤ)) hp p.1).trans ?_
      refine (le_abs_self _).trans ?_
      exact Finset.single_le_sum (f := fun x : Fin r → Fin (N + 1) =>
        |C * (1 + ∑ j, logHeight₁ ((((x j : ℕ) : ℤ) : ℚ)))|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ p.2)
    · exact Set.mem_insert _ _
  · intro c hc c' hc' hF
    obtain ⟨hb, hca, algebraMapInProof_157, hPowBound_85, -⟩ := hab c hc
    obtain ⟨hb', hCoeffDistinct, hStalkIdealBound_2, hHbHc, -⟩ := hab c' hc'
    funext i
    have hQ : (a c i * b c' - a c' i * b c) * (h * b c) = 0 := by
      refine pEqZero_55 (N := N) _ (fun j => ?_) (fun x => ?_)
      · have h1 := MvPolynomial.degreeOf_mul_le j (a c i * b c' - a c' i * b c) (h * b c)
        have h2 := MvPolynomial.degreeOf_sub_le j (a c i * b c') (a c' i * b c)
        have h3 := MvPolynomial.degreeOf_mul_le j (a c i) (b c')
        have h4 := MvPolynomial.degreeOf_mul_le j (a c' i) (b c)
        have h5 := MvPolynomial.degreeOf_mul_le j h (b c)
        have h6Impl : h.degreeOf j ≤ ∑ k, h.degreeOf k :=
          Finset.single_le_sum (f := fun k => h.degreeOf k) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ j)
        have := hPowBound_85 i j
        have := hHbHc i j
        have := algebraMapInProof_157 j
        have := hStalkIdealBound_2 j
        omega
      · have hx := congrFun hF (i, x)
        change MvPolynomial.eval (pt x) _ = 0
        dsimp only [F] at hx
        split_ifs at hx with hp hp'
        · rw [Option.some.injEq] at hx
          rw [map_mul] at hp hp'
          have hvImpl := right_ne_zero_of_mul hp
          have hv' := right_ne_zero_of_mul hp'
          rw [div_eq_div_iff hvImpl hv'] at hx
          simp only [map_mul, map_sub, hx, sub_self, zero_mul]
        · rw [not_not] at hp
          rw [map_mul, hp, mul_zero]
    have coneInProof_47 : h * b c ≠ 0 := mul_ne_zero hh hb
    have hab' : a c i * b c' = a c' i * b c :=
      sub_eq_zero.mp ((mul_eq_zero.mp hQ).resolve_right coneInProof_47)
    have hinj := IsFractionRing.injective (MvPolynomial (Fin r) ℚ)
      (FractionRing (MvPolynomial (Fin r) ℚ))
    have hB0 : algebraMap _ (FractionRing (MvPolynomial (Fin r) ℚ)) (b c) ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr hb
    have hB0' : algebraMap _ (FractionRing (MvPolynomial (Fin r) ℚ)) (b c') ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr hb'
    refine mul_right_cancel₀ (mul_ne_zero hB0 hB0') ?_
    calc c i * (algebraMap _ _ (b c) * algebraMap _ _ (b c'))
        = algebraMap _ _ (a c i * b c') := by rw [map_mul, ← hca i]; ring
      _ = algebraMap _ _ (a c' i * b c) := by rw [hab']
      _ = c' i * (algebraMap _ _ (b c) * algebraMap _ _ (b c')) := by
        rw [map_mul, ← hCoeffDistinct i]; ring
  · exact Set.Finite.pi (fun _ =>
      ((NumberField.finite_setOfPred_logHeight₁_le (K := ℚ) B).image _).insert none)

end Arithmetic.BombieriLang.DegreeOfDegreeOfMulLeTheory
