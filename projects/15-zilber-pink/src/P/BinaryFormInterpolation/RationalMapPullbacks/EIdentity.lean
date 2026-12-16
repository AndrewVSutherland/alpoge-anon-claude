module

public import P.BinaryFormInterpolation.RationalMapPullbacks.PrimeNeZeroCondition
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ExistsIdealMvPolynomial
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.TruncComapEq
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.AppSub
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SupportMonomialEq
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.WithBotHomogenize
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Trunc

@[expose] public section

noncomputable section
open Polynomial
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework BinaryForms DetFinTwoValSuccTheory

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem iffUnfoldForallCongr {J : Type} [Fintype J] {A : J → M.Sub Unit} {y : J → M.W} :
    y ∈ (piSubspace A).1 ↔ ∀ j, (fun _ : Unit => y j) ∈ (A j).1 := by
  classical
  unfold piSubspace
  rw [ComapEqTruncTheory.iffKeyInf]
  refine forall_congr' fun j => ?_
  have h : arithmeticAction M.W (fun (_ : Unit) (i : J) => if i = j then (1 : K) else 0) y = fun _ : Unit => y j := by
    funext u
    show ∑ i, (if i = j then (1 : K) else 0) • y i = y j
    simp
  show arithmeticAction M.W _ y ∈ (A j).1 ↔ _
  rw [h]

theorem comapSubmoduleEqAdd_3 (U : ℕ → M.Sub Unit) (e : ℕ) :
    (maximalIdealMembership U (e + 1)).comap (linearMulMatrix (1 : K) 0 e) = maximalIdealMembership (fun j => U (j + 1)) e := by
  have hX : linearMulMatrix (1 : K) 0 e = polyMulMatrix (X ^ 1 : K[X]) e (e + 1) := by
    rw [matrixIdentity_30]; simp
  ext x
  show arithmeticAction M.W (linearMulMatrix (1 : K) 0 e) x ∈ (maximalIdealMembership U (e + 1)).1 ↔ x ∈ (maximalIdealMembership (fun j => U (j + 1)) e).1
  rw [hX, arithmeticActionCons]
  simp only [maximalIdealMembership]
  rw [iffUnfoldForallCongr, iffUnfoldForallCongr, Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    exact (U 0).1.zero_mem

theorem comapSubmoduleEqAdd_2 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (U : ℕ → M.Sub Unit) (e : ℕ) :
    (existsIdealMvPolynomial g U (e + 1)).comap (linearMulMatrix (g 0 0) (g 0 1) e) = existsIdealMvPolynomial g (fun j => U (j + 1)) e := by
  have hF : ∀ n, IsUnit (symPowMatrix g n).det := fun n => (matrixNeZero_2 hg n).isUnit
  have key : linearMulMatrix (g 0 0) (g 0 1) e * symPowMatrix g e = symPowMatrix g (e + 1) * linearMulMatrix (1 : K) 0 e := by
    rw [matrixIdentity_458 hg]
    have h1 : (g 0 0 * g 1 1 - g 0 1 * g 1 0) / g.det = 1 := by
      rw [← Matrix.det_fin_two]; exact div_self hg
    have h2 : (g 0 0 * g 0 1 - g 0 1 * g 0 0) / g.det = 0 := by
      rw [mul_comm (g 0 0) (g 0 1), sub_self, zero_div]
    rw [h1, h2]
  have keyImpl : (symPowMatrix g (e + 1))⁻¹ * linearMulMatrix (g 0 0) (g 0 1) e = linearMulMatrix (1 : K) 0 e * (symPowMatrix g e)⁻¹ := by
    calc (symPowMatrix g (e + 1))⁻¹ * linearMulMatrix (g 0 0) (g 0 1) e
        = (symPowMatrix g (e + 1))⁻¹ * (linearMulMatrix (g 0 0) (g 0 1) e * symPowMatrix g e) * (symPowMatrix g e)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hF e), Matrix.mul_one]
      _ = linearMulMatrix (1 : K) 0 e * (symPowMatrix g e)⁻¹ := by
          rw [key, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hF (e + 1)), Matrix.one_mul]
  simp only [existsIdealMvPolynomial]
  rw [SubmoduleSystem.Sub.comapSubmoduleIdentity (Matrix.mul_nonsing_inv _ (hF (e + 1))) (Matrix.nonsing_inv_mul _ (hF (e + 1))),
    SubmoduleSystem.Sub.comapSubmoduleIdentity (Matrix.mul_nonsing_inv _ (hF e)) (Matrix.nonsing_inv_mul _ (hF e)),
    SubmoduleSystem.Sub.comapEqV, keyImpl, ← SubmoduleSystem.Sub.comapEqV, comapSubmoduleEqAdd_3]

theorem subEqE {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) :
    ∀ (m : ℕ) (U : ℕ → M.Sub Unit) (e e'' : ℕ), e'' = e + m →
      (existsIdealMvPolynomial g U e'').comap (polyMulMatrix (rowPolynomial g 0 ^ m) e e'') = existsIdealMvPolynomial g (fun j => U (j + m)) e := by
  intro m
  induction m with
  | zero =>
    intro U e e'' h
    subst h
    rw [pow_zero]
    rw [ComapEqTruncTheory.oneIdentity_11, SubmoduleSystem.Sub.comapIffValuation_4]
    rfl
  | succ m ih =>
    intro U e e'' h
    subst h
    have hp : (rowPolynomial g 0 ^ m).natDegree + e ≤ e + m := by
      have := ValInjValAddNatTheory.natDegreeLeN g 0 m; omega
    rw [pow_succ', ← ComapEqTruncTheory.eIdentity_2 (rowPolynomial g 0) hp (e + (m + 1)), ← SubmoduleSystem.Sub.comapEqV]
    have hl : polyMulMatrix (rowPolynomial g 0) (e + m) (e + (m + 1)) = linearMulMatrix (g 0 0) (g 0 1) (e + m) :=
      (matrixIdentity_30 _ _ _).symm
    rw [hl]
    erw [comapSubmoduleEqAdd_2 hg U (e + m)]
    rw [ih (fun j => U (j + 1)) e (e + m) rfl]
    congr 1

theorem eIdentity_22 {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {U : ℕ → M.Sub Unit}
    (hU : Monotone U) (h : g 0 0 * g' 0 1 - g 0 1 * g' 0 0 ≠ 0) :
    ∀ (m e e'' : ℕ), e'' = e + m → (existsIdealMvPolynomial g U e'').comap (polyMulMatrix (rowPolynomial g' 0 ^ m) e e'') = existsIdealMvPolynomial g U e := by
  intro m
  induction m with
  | zero =>
    intro e e'' h
    subst h
    rw [pow_zero]
    rw [ComapEqTruncTheory.oneIdentity_11, SubmoduleSystem.Sub.comapIffValuation_4]
  | succ m ih =>
    intro e e'' h
    subst h
    have hp : (rowPolynomial g' 0 ^ m).natDegree + e ≤ e + m := by
      have := ValInjValAddNatTheory.natDegreeLeN g' 0 m; omega
    rw [pow_succ', ← ComapEqTruncTheory.eIdentity_2 (rowPolynomial g' 0) hp (e + (m + 1)), ← SubmoduleSystem.Sub.comapEqV]
    have hl : polyMulMatrix (rowPolynomial g' 0) (e + m) (e + (m + 1)) = linearMulMatrix (g' 0 0) (g' 0 1) (e + m) :=
      (matrixIdentity_30 _ _ _).symm
    rw [hl]
    erw [comapSubmoduleIdentity_23 hg hU h (e + m)]
    exact ih e (e + m) rfl

theorem eIdentity_9 {k : ℕ} {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {U : ℕ → M.Sub Unit}
    (hU : Monotone U) (valuationLtIsAlgebraic : Fin k → Matrix (Fin 2) (Fin 2) K) (s : Fin k → ℕ) (S : Finset (Fin k))
    (hS : ∀ w ∈ S, g 0 0 * valuationLtIsAlgebraic w 0 1 - g 0 1 * valuationLtIsAlgebraic w 0 0 ≠ 0) :
    ∀ (e e'' : ℕ), e'' = e + ∑ w ∈ S, s w →
      (existsIdealMvPolynomial g U e'').comap (polyMulMatrix (∏ w ∈ S, rowPolynomial (valuationLtIsAlgebraic w) 0 ^ s w) e e'') = existsIdealMvPolynomial g U e := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro e e'' h
    simp only [Finset.sum_empty, add_zero] at h
    subst h
    rw [Finset.prod_empty, ComapEqTruncTheory.oneIdentity_11, SubmoduleSystem.Sub.comapIffValuation_4]
  | @insert a S ha ih =>
    intro e e'' h
    rw [Finset.sum_insert ha] at h
    rw [Finset.prod_insert ha]
    have hp : (∏ w ∈ S, rowPolynomial (valuationLtIsAlgebraic w) 0 ^ s w).natDegree + e ≤ e + ∑ w ∈ S, s w := by
      have h1 := Polynomial.natDegree_prod_le S (fun w => rowPolynomial (valuationLtIsAlgebraic w) 0 ^ s w)
      have h2 : ∑ w ∈ S, (rowPolynomial (valuationLtIsAlgebraic w) 0 ^ s w).natDegree ≤ ∑ w ∈ S, s w :=
        Finset.sum_le_sum fun w _ => ValInjValAddNatTheory.natDegreeLeN _ 0 _
      omega
    rw [← ComapEqTruncTheory.eIdentity_2 _ hp e'', ← SubmoduleSystem.Sub.comapEqV,
      eIdentity_22 hg hU (hS a (Finset.mem_insert_self a S)) (s a) (e + ∑ w ∈ S, s w) e''
        (by omega)]
    exact ih (fun w hw => hS w (Finset.mem_insert_of_mem hw)) e _ rfl

end ZeroFreeHalfPlane
