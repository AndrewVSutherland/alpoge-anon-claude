import P.ArithmeticVariants.ExplicitTowerBounds.TowerConditionTowerCondition
import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff

noncomputable section
namespace Arithmetic.PointsImpl
open Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open MvPolynomial Height Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MvPolynomialBoundedDegreeCondition
open Fintype (card)
open Arithmetic.RelativeForm (EtalePointTangentFrames DerivationPderivCondition heightImpl)
variable {F : Type} [Field F]

private theorem pderivEqAeval_9 {σ ι R : Type} [CommRing R] [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    (φ : σ → MvPolynomial ι R) (p : MvPolynomial σ ℤ) (j : ι) :
    pderiv j (aeval φ p) = ∑ l, aeval φ (pderiv l p) * pderiv j (φ l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    simp only [map_mul, aeval_X, Derivation.leibniz, h, smul_eq_mul, pderiv_X, Pi.single_apply]
    simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, apply_ite (aeval φ), ite_mul]

private theorem aevalIdentity_411 {σ ι : Type} (φ : σ → MvPolynomial ι ℤ) (y : ι → F) (p : MvPolynomial σ ℤ) :
    aeval y (aeval φ p) = aeval (fun l => aeval y (φ l)) p := by
  induction p using MvPolynomial.induction_on with
  | C b => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h => simp only [map_mul, aeval_X, h]

variable {σ ν : Type} {n : ℕ} (e : ν ≃ Fin n)

private def castSuccInProof : σ ⊕ ν → σ ⊕ Fin (n + 1) := Sum.map id fun j => (e j).castSucc

private theorem injectiveCastSucc : Function.Injective (castSuccInProof (σ := σ) e) :=
  Sum.map_injective.2 ⟨Function.injective_id, Fin.castSucc_injective _ |>.comp e.injective⟩

private theorem castSuccNeInr (l : σ ⊕ ν) : castSuccInProof e l ≠ .inr (Fin.last n) := by
  rcases l with s | j
  · simp [castSuccInProof]
  · simp [castSuccInProof, Fin.castSucc_ne_last]

private theorem sumEqCastSucc [Fintype σ] [Fintype ν] {M : Type} [AddCommMonoid M] (F : σ ⊕ Fin (n + 1) → M) :
    ∑ l, F l = ∑ l, F (castSuccInProof e l) + F (.inr (Fin.last n)) := by
  simp only [Fintype.sum_sum_type, Fin.sum_univ_castSucc, castSuccInProof, Sum.map_inl, Sum.map_inr, id]
  rw [← e.sum_comp (fun k => F (.inr k.castSucc)), add_assoc]

private def mvPolynomialInProof_801 (c : ν → ℤ) (l : σ ⊕ ν) : MvPolynomial (σ ⊕ Fin (n + 1)) ℤ :=
  X (castSuccInProof e l) - C (Sum.elim (fun _ => 0) c l)

private def mvPolynomialInProof_790 (c : ν → ℤ) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) : Fin (n + 1) → MvPolynomial (σ ⊕ Fin (n + 1)) ℤ :=
  Fin.lastCases (motive := fun _ => MvPolynomial (σ ⊕ Fin (n + 1)) ℤ) (X (.inr (Fin.last n)) - 1)
    fun k => aeval (mvPolynomialInProof_801 e c) (ρ (e.symm k))

private def matrixInProof_552 (c : ν → ℤ) (x : σ ⊕ ν → F) : σ ⊕ Fin (n + 1) → F :=
  Sum.elim (fun s => x (.inl s)) (Fin.lastCases (motive := fun _ => F) 1 fun k => x (.inr (e.symm k)) + c (e.symm k))

private def elimInl_24 (v : σ → σ ⊕ ν → F) (s : σ) : σ ⊕ Fin (n + 1) → F :=
  Sum.elim (fun t => v s (.inl t)) (Fin.lastCases (motive := fun _ => F) 0 fun k => v s (.inr (e.symm k)))

private theorem matrixEqElim_3 (c : ν → ℤ) (x : σ ⊕ ν → F) (l : σ ⊕ ν) :
    matrixInProof_552 e c x (castSuccInProof e l) = x l + (Sum.elim (fun _ => 0) c l : ℤ) := by
  rcases l with s | j <;> simp [matrixInProof_552, castSuccInProof]

private theorem elimInlIdentity_4 (v : σ → σ ⊕ ν → F) (s : σ) (l : σ ⊕ ν) :
    elimInl_24 e v s (castSuccInProof e l) = v s l := by
  rcases l with t | j <;> simp [elimInl_24, castSuccInProof]

private theorem aevalIdentity_443 (c : ν → ℤ) (x : σ ⊕ ν → F) (p : MvPolynomial (σ ⊕ ν) ℤ) :
    aeval (matrixInProof_552 e c x) (aeval (mvPolynomialInProof_801 e c) p) = aeval x p := by
  have h : (fun l => aeval (matrixInProof_552 e c x) (mvPolynomialInProof_801 e c l)) = x :=
    funext fun l => by simp [mvPolynomialInProof_801, matrixEqElim_3]
  rw [aevalIdentity_411, h]

private theorem pderivEqAeval_12 [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (c : ν → ℤ) (p : MvPolynomial (σ ⊕ ν) ℤ) (l : σ ⊕ ν) :
    pderiv (castSuccInProof e l) (aeval (mvPolynomialInProof_801 e c) p) = aeval (mvPolynomialInProof_801 e c) (pderiv l p) := by
  rw [pderivEqAeval_9]
  simp [mvPolynomialInProof_801, pderiv_X, Pi.single_apply, (injectiveCastSucc e).eq_iff]

private theorem pderivInr [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (c : ν → ℤ) (p : MvPolynomial (σ ⊕ ν) ℤ) :
    pderiv (.inr (Fin.last n)) (aeval (mvPolynomialInProof_801 (σ := σ) e c) p) = 0 := by
  rw [pderivEqAeval_9]
  refine Finset.sum_eq_zero fun l _ => ?_
  simp [mvPolynomialInProof_801, pderiv_X, (castSuccNeInr e l).symm]

private theorem boundedDegreeMvPolynomial_73 {τ : Type} (i : τ) {m : ℤ} (hm : m.natAbs ≤ 1) :
    Bounded 1 (X i - C m : MvPolynomial τ ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X i).le ((totalDegree_C m).le.trans zero_le_one)), ?_⟩
  have h := supportCoeffBound_3 (X i : MvPolynomial τ ℤ) (-C m)
  rw [supportCoeffIdentity, ← sub_eq_add_neg] at h
  have hX : supportCoeff (X i : MvPolynomial τ ℤ) = 1 := (supportCoeffLeNatAbs (Finsupp.single i 1) 1).trans Int.natAbs_one
  have hC : supportCoeff (C m : MvPolynomial τ ℤ) = m.natAbs := by rw [C_apply, supportCoeffLeNatAbs]
  change supportCoeff _ ≤ 2 ^ 1
  omega

private theorem polynomialLeNatDegree {τ κ : Type} {g : ℕ} {p : MvPolynomial τ ℤ} (hp : p.totalDegree ≤ g)
    (Q : τ → MvPolynomial κ ℤ) (hQ : ∀ i, Bounded 1 (Q i)) : (aeval Q p).totalDegree ≤ g := by
  rw [aeval_def, eval₂_eq, algebraMap_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  simpa using (idealEqCard p hp Q hQ hd).1

theorem hzeroEquivFin : NumberFieldMvPolynomialCondition_61 := by
  classical
  intro F _ _ g σ ν _ _ _ _ ρ x v hg hρ hT hx
  obtain ⟨hzeroImpl, hdetImpl, hvImpl, hkerImpl⟩ := hT
  set e := Fintype.equivFin ν
  set c : ν → ℤ := fun j => if x (.inr j) = 0 then 1 else 0 with hc
  have hshift : ∀ l, Bounded 1 (mvPolynomialInProof_801 (σ := σ) e c l) := by
    intro l
    refine boundedDegreeMvPolynomial_73 _ ?_
    rcases l with s | j
    · simp
    · simp only [Sum.elim_inr, hc]
      split_ifs <;> simp
  refine ⟨mvPolynomialInProof_790 e c ρ, matrixInProof_552 e c x, elimInl_24 e v, castSuccInProof e, fun i => ?_,
    ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩, fun l => ?_, rfl, ?_, fun l hl => ?_⟩
  · cases i using Fin.lastCases with
    | last =>
      have h := boundedDegreeMvPolynomial_73 (τ := σ ⊕ Fin (card ν + 1)) (.inr (Fin.last _)) (m := 1) (by simp)
      rw [C_1] at h
      simp only [mvPolynomialInProof_790, Fin.lastCases_last]
      exact ⟨h.1.trans hg, boundedDegree (by omega) h⟩
    | cast k =>
      simp only [mvPolynomialInProof_790, Fin.lastCases_castSucc]
      exact ⟨polynomialLeNatDegree (hρ _).1 _ hshift, boundedDegree (by omega) (aevalLeSupportCoeff (hρ _) _ hshift)⟩
  · cases i using Fin.lastCases with
    | last => simp [mvPolynomialInProof_790, matrixInProof_552]
    | cast k =>
      simp only [mvPolynomialInProof_790, Fin.lastCases_castSucc, aevalIdentity_443]
      exact hzeroImpl _
  · rw [Matrix.det_succ_row _ (Fin.last _), Fin.sum_univ_castSucc]
    have mulLeAdd : ∀ j, aeval (matrixInProof_552 e c x) (pderiv (.inr j) (mvPolynomialInProof_790 e c ρ (Fin.last _))) =
        if j = Fin.last _ then 1 else 0 := by
      intro j
      simp [mvPolynomialInProof_790, pderiv_X, Pi.single_apply, eq_comm]
    have hSumEqZero : (Matrix.of fun i j => aeval (matrixInProof_552 e c x) (pderiv (.inr j) (mvPolynomialInProof_790 e c ρ i))).submatrix
        (Fin.last _).succAbove (Fin.last _).succAbove =
        (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).submatrix e.symm e.symm := by
      ext i j
      have hj : (Sum.inr j.castSucc : σ ⊕ Fin (card ν + 1)) = castSuccInProof e (.inr (e.symm j)) := by simp [castSuccInProof]
      simp only [Fin.succAbove_last, Matrix.submatrix_apply, Matrix.of_apply, mvPolynomialInProof_790, Fin.lastCases_castSucc]
      rw [hj, pderivEqAeval_12, aevalIdentity_443]
    simp only [Matrix.of_apply] at hSumEqZero ⊢
    simp only [mulLeAdd, Fin.castSucc_ne_last, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero, zero_add,
      mul_one, hSumEqZero, Matrix.det_submatrix_equiv_self, Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    exact hdetImpl
  · simp [elimInl_24, hvImpl]
  · cases i using Fin.lastCases with
    | last =>
      rw [sumEqCastSucc e]
      simp [mvPolynomialInProof_790, elimInl_24, pderiv_X, fun l => (castSuccNeInr e l).symm]
    | cast k =>
      rw [sumEqCastSucc e]
      simp only [mvPolynomialInProof_790, Fin.lastCases_castSucc, pderivEqAeval_12, aevalIdentity_443, elimInlIdentity_4,
        pderivInr, map_zero, mul_zero, add_zero]
      exact hkerImpl s _
  · rcases l with s | k
    · simpa [matrixInProof_552] using hx s
    · cases k using Fin.lastCases with
      | last => simp [matrixInProof_552]
      | cast k => by_cases h : x (.inr (e.symm k)) = 0 <;> simp [matrixInProof_552, hc, h]
  · rw [sumEqCastSucc e]
    have hlast : matrixInProof_552 e c x (.inr (Fin.last _)) = 1 := by simp [matrixInProof_552]
    rw [hlast, logHeight₁_one, add_zero]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [matrixEqElim_3]
    rcases l with s | j
    · simp
    · by_cases h : x (.inr j) = 0 <;> simp [hc, h]
  · refine ⟨?_, fun s => elimInlIdentity_4 e v s l⟩
    rw [matrixEqElim_3]
    rcases l with s | j
    · simp
    · simp [hc, hl]

end Arithmetic.PointsImpl
