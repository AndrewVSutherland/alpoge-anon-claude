module
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubInfBotEq

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace RedDisjointEmptyLeftTheory
open BinaryForms SubmoduleSystem.Sub
variable {k : ℕ}

abbrev TruncCarrier (R : Fin k → ℕ) : Type := Σ v, Fin (2 * R v)

theorem cardEqSum_2 (R : Fin k → ℕ) : Fintype.card (TruncCarrier R) = 2 * ∑ v, R v := by
  simp [TruncCarrier, Fintype.card_sigma, Finset.mul_sum]

def co (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) (e : ℕ) : Matrix (TruncCarrier R) (Fin e) ℤ :=
  fun i j => (trunc ℤ (2 * R i.1) e * symPowMatrix (existsIsUnitFactorial i.1).adjugate e) i.2 j

section Field
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

def lam (z : Fin k → M.F) (R : Fin k → ℕ) : M.Sub (TruncCarrier R) := piSubspace fun i => (z i.1).step (R i.1 - i.2)

private theorem matrixEqCastRingHom_3 {ι κ : Type} (t : Matrix κ ι ℤ) : intMatrixCast K t = t.map (Int.castRingHom K) := rfl

theorem truncIdentity_12 {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (q e : ℕ) :
    intMatrixCast K (trunc ℤ q e * symPowMatrix g.adjugate e) = matrixInProof_66 (intMatrixCast K g) q e := by
  have hinv : (symPowMatrix (intMatrixCast K g) e)⁻¹ = intMatrixCast K (symPowMatrix g.adjugate e) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [matrixEqCastRingHom_3, matrixEqCastRingHom_3, ← matrixIdentity_35, ← Matrix.map_mul, ← matrixIdentity_16,
      Matrix.adjugate_mul, hg, one_smul, matrixEqOne_3, Matrix.map_one _ (map_zero _) (map_one _)]
  have htrunc : intMatrixCast K (trunc ℤ q e) = trunc K q e := by
    ext
    simp [intMatrixCast, trunc]
  rw [matrixInProof_66, hinv, matrixEqCastRingHom_3, Matrix.map_mul, ← matrixEqCastRingHom_3, ← matrixEqCastRingHom_3, htrunc]

variable (D : Data M k) {existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

theorem matrixIdentity_817 (hg : ∀ v, D.g v = intMatrixCast K (existsIsUnitFactorial v)) (one : ∀ v, (existsIsUnitFactorial v).det = 1) (e : ℕ) :
    intMatrixCast K (co existsIsUnitFactorial D.R e) = Matrix.of fun i j => matrixInProof_66 (D.g i.1) (2 * D.R i.1) e i.2 j := by
  ext ⟨v, j⟩ i
  rw [Matrix.of_apply, hg v, ← truncIdentity_12 (one v)]
  rfl

theorem lamIdentity_7 (hg : ∀ v, D.g v = intMatrixCast K (existsIsUnitFactorial v)) (one : ∀ v, (existsIsUnitFactorial v).det = 1) (e : ℕ) :
    D.sections e = (lam D.z D.R).comap (intMatrixCast K (co existsIsUnitFactorial D.R e)) := by
  have key : ∀ x : Fin e → M.W, x ∈ ((lam D.z D.R).comap (intMatrixCast K (co existsIsUnitFactorial D.R e))).1 ↔
      ∀ v, x ∈ ((mulEqPrime (D.z v) (D.R v)).comap (matrixInProof_66 (D.g v) (2 * D.R v) e)).1 := fun x => by
    simp only [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, lam, mulEqPrime, BinaryForms.iffEquivIdentity, Sigma.forall, arithmeticAction, LinearMap.coe_mk,
      AddHom.coe_mk, matrixIdentity_817 D hg one, Matrix.of_apply]
  rw [Data.comapSubmoduleIdentity_11]
  exact le_antisymm (fun x hx => (key x).2 fun v => iInf_le (fun w =>
    (mulEqPrime (D.z w) (D.R w)).comap (matrixInProof_66 (D.g w) (2 * D.R w) e)) v hx)
    (le_iInf fun v x hx => (key x).1 hx v)

theorem subEqTop_12 (hg : ∀ v, D.g v = intMatrixCast K (existsIsUnitFactorial v)) (one : ∀ v, (existsIsUnitFactorial v).det = 1) {e : ℕ} (he : 2 * D.sumR ≤ e) :
    (⊤ : M.Sub (Fin e)).map (intMatrixCast K (co existsIsUnitFactorial D.R e)) = ⊤ := by
  obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le' (show ∑ v, 2 * D.R v ≤ e by
    rwa [← Finset.mul_sum])
  convert (matrixInProof_160 (M := M) D.g D.det D.pairwise_point_ne (fun v => 2 * D.R v) e').1 using 2
  exact congrArg (SubmoduleSystem.Sub.map · ⊤) (matrixIdentity_817 D hg one _)
end Field

theorem coeffLeMul_5 {p : ℤ[X]} {B H a b : ℤ} (hp : ∀ i, |p.coeff i| ≤ B) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (i : ℕ) : |(p * (C a * X + C b)).coeff i| ≤ B * (2 * H) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hp 0)
  have hm : ∀ j {c : ℤ}, |c| ≤ H → |p.coeff j * c| ≤ B * H := fun j c hc => by
    rw [abs_mul]; exact mul_le_mul (hp j) hc (abs_nonneg _) hB
  rcases i with _ | i <;>
    simp only [mul_add, ← mul_assoc, coeff_add, coeff_mul_C, coeff_mul_X, coeff_mul_X_zero, zero_add]
  · linarith [hm 0 hb, abs_nonneg (p.coeff 0 * b)]
  · linarith [abs_add_le (p.coeff i * a) (p.coeff (i + 1) * b), hm i ha, hm (i + 1) hb]

theorem coeffLePow_4 {p : ℤ[X]} {B H a b : ℤ} (hp : ∀ i, |p.coeff i| ≤ B) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (n i : ℕ) : |(p * (C a * X + C b) ^ n).coeff i| ≤ B * (2 * H) ^ n := by
  induction n generalizing i with
  | zero => simpa using hp i
  | succ n ih =>
    rw [pow_succ (C a * X + C b), ← mul_assoc, pow_succ (2 * H), ← mul_assoc B]
    exact coeffLeMul_5 ih ha hb i

theorem coeffCoeffOne {g : Matrix (Fin 2) (Fin 2) ℤ} {H : ℤ} (hg : ∀ i j, |g i j| ≤ H) (e : ℕ) (i j : Fin e) :
    |symPowMatrix g e i j| ≤ (2 * H) ^ (e - 1) := by
  have h := coeffLePow_4 (p := 1 * rowPolynomial g 0 ^ (j : ℕ))
    (coeffLePow_4 (B := 1) (fun n => by rw [Polynomial.coeff_one]; split_ifs <;> simp)
      (hg 0 0) (hg 0 1) _) (hg 1 0) (hg 1 1) (e - 1 - j) i
  rwa [one_mul, one_mul, ← pow_add, Nat.add_sub_cancel' (by omega)] at h

open ArithmeticGaussianGeometry hiding X
variable {A : ArithmeticGaussianGeometry} (E : SupportMonomialDataMatrixDegData A k)
theorem natCastNatAbsCastLeLe (v : Fin k) (i j : Fin 2) : |E.existsIsUnitFactorial v i j| ≤ E.H := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.existsIsUnitFactorial v q.1 q.2).natAbs)
    (Finset.mem_univ (i, j))).trans (E.bound v)

theorem oneBound_4 (hR : 1 ≤ E.sumR) : 1 ≤ E.H := by
  rcases k with _ | k
  · simp [BinaryForms.Data.sumR] at hR
  by_contra! hH
  have hz : E.existsIsUnitFactorial 0 = 0 := by
    ext i j
    simpa [show E.H = 0 by omega] using natCastNatAbsCastLeLe E 0 i j
  simpa [hz] using E.one 0

theorem adjAdjugate (e : ℕ) : StepLogCondition_2 (intMatrixCast ℚ (co E.existsIsUnitFactorial E.R e)) ((2 * E.H) ^ (e - 1)) := by
  intro r j
  have hf := coeffCoeffOne (g := (E.existsIsUnitFactorial r.1).adjugate) (H := E.H) (fun a b => by
    rw [Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simp [natCastNatAbsCastLeLe E r.1]) e
  have hint : |co E.existsIsUnitFactorial E.R e r j| ≤ (2 * (E.H : ℤ)) ^ (e - 1) := by
    simp only [co, Matrix.mul_apply, trunc, ite_mul, one_mul, zero_mul]
    by_cases hr : (r.2 : ℕ) < e
    · rw [Finset.sum_eq_single_of_mem ⟨r.2, hr⟩ (Finset.mem_univ _)
        fun a _ ha => ite_eq_right fun h => ha (Fin.ext h.symm), ite_eq_left rfl]
      exact hf _ j
    · rw [Finset.sum_eq_zero fun a _ => ite_eq_right fun h => hr (by omega), abs_zero]
      positivity
  simpa [intMatrixCast] using (by exact_mod_cast hint : |((co E.existsIsUnitFactorial E.R e r j : ℤ) : ℝ)| ≤ _)

theorem lamInProof_20 : A.IsStepGenerated (lam E.z E.R) := submoduleSystem fun i => (E.fin i.1).2 _

theorem redEqLam (P : Nat.Primes) : A.red P (lam E.z E.R) = lam (fun v => A.reduceFiltration P (E.z v)) E.R := by
  rw [lam, lam, redEqSupportMonomial]
  rfl

theorem iocEqRange (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => ((R : ℤ) - i).toNat) (fun j => (R : ℤ) - j) ?_ ?_ ?_ ?_ ?_ <;>
    intro x hx <;> simp only [Finset.mem_Ioc, Finset.mem_range] at hx ⊢ <;> try omega
  · have h : ((((R : ℤ) - x).toNat : ℕ) : ℝ) = (R : ℝ) - x := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ R - x)
    rw [h, sub_sub_cancel]

theorem lamEqSum (d : ArakelovDegree A) (ν : CharZeroInjectiveCondition A) : d.degSupp ν (lam E.z E.R) = ∑ v, -d.suppLog ν (E.z v) := by
  rw [lam, d.supportMonomialEqSum_2 ν (U := fun i : TruncCarrier E.R => (E.z i.1).step ((E.R i.1 : ℝ) - ((i.2 : ℕ) : ℝ)))
    fun i => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [d.iocIdentity_2 ν (E.fin v) (E.int v), neg_neg, iocEqRange (E.R v) fun a => d.degSupp ν ((E.z v).step a),
    ← Fin.sum_univ_eq_sum_range (fun j => d.degSupp ν ((E.z v).step ((E.R v : ℝ) - j)))]

end RedDisjointEmptyLeftTheory
end ArithmeticProofFramework
