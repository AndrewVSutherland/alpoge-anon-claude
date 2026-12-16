module
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.TruncTerm
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedHull
public import Mathlib.NumberTheory.NumberField.House

@[expose] public section

noncomputable section
open Polynomial
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework BinaryForms RedDisjointEmptyLeftTheory

variable {O : Type} [CommRing O] {k : ℕ}

def matrixInProof_182 (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) O) (R : Fin k → ℕ) (e : ℕ) : Matrix (TruncCarrier R) (Fin e) O :=
  fun i j => (trunc O (2 * R i.1) e * symPowMatrix (existsIsUnitFactorial i.1).adjugate e) i.2 j

theorem truncIdentity_17 {A : Type} [CommRing A] {q e n : ℕ} (N : Matrix (Fin e) (Fin n) A) (a : Fin q)
    (j : Fin n) : (trunc A q e * N) a j = if h : (a : ℕ) < e then N ⟨a, h⟩ j else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨a, h⟩]
    · simp [trunc]
    · intro b _ hb
      have hab : (a : ℕ) ≠ b := fun hab => hb (Fin.ext hab.symm)
      simp [trunc, hab]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · refine Finset.sum_eq_zero fun b _ => ?_
    have hab : (a : ℕ) ≠ b := fun hab => h (hab ▸ b.2)
    simp [trunc, hab]

theorem truncIdentity_16 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (q e : ℕ) :
    (trunc A q e).map φ = trunc B q e := by
  ext a j
  simp only [Matrix.map_apply, trunc]
  split_ifs <;> simp

theorem truncIdentity_14 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {q e n : ℕ}
    (N : Matrix (Fin e) (Fin n) A) (a : Fin q) (j : Fin n) :
    φ ((trunc A q e * N) a j) = (trunc B q e * N.map φ) a j := by
  rw [← truncIdentity_16 φ, ← Matrix.map_mul]
  rfl

theorem coeffLeMul_16 {p : ℂ[X]} {B H : ℝ} {a b : ℂ} (hp : ∀ n, ‖p.coeff n‖ ≤ B) (ha : ‖a‖ ≤ H)
    (hb : ‖b‖ ≤ H) (n : ℕ) : ‖(p * (C a * X + C b)).coeff n‖ ≤ B * (2 * H) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hp 0)
  have hH : 0 ≤ H := (norm_nonneg _).trans ha
  have hm : ∀ m (c : ℂ), ‖c‖ ≤ H → ‖p.coeff m * c‖ ≤ B * H := fun m c hc => by
    rw [norm_mul]
    exact mul_le_mul (hp m) hc (norm_nonneg _) hB
  have e1 : p * (C a * X + C b) = p * C a * X + p * C b := by ring
  rw [e1, coeff_add, coeff_mul_C]
  rcases n with _ | n
  · rw [coeff_mul_X_zero, zero_add]
    nlinarith [hm 0 b hb]
  · rw [coeff_mul_X, coeff_mul_C]
    calc ‖p.coeff n * a + p.coeff (n + 1) * b‖ ≤ ‖p.coeff n * a‖ + ‖p.coeff (n + 1) * b‖ := norm_add_le _ _
      _ ≤ B * H + B * H := add_le_add (hm n a ha) (hm (n + 1) b hb)
      _ = B * (2 * H) := by ring

theorem coeffLePow_11 {p : ℂ[X]} {B H : ℝ} {a b : ℂ} (hp : ∀ n, ‖p.coeff n‖ ≤ B) (ha : ‖a‖ ≤ H)
    (hb : ‖b‖ ≤ H) (n m : ℕ) : ‖(p * (C a * X + C b) ^ n).coeff m‖ ≤ B * (2 * H) ^ n := by
  induction n generalizing m with
  | zero => simpa using hp m
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, pow_succ, ← mul_assoc]
    exact coeffLeMul_16 ih ha hb m

theorem matrixLePow_40 {g : Matrix (Fin 2) (Fin 2) ℂ} {H : ℝ} (hg : ∀ i j, ‖g i j‖ ≤ H) (e : ℕ)
    (i j : Fin e) : ‖symPowMatrix g e i j‖ ≤ (2 * H) ^ (e - 1) := by
  have h1 : ∀ n, ‖(1 : ℂ[X]).coeff n‖ ≤ 1 := by
    intro n
    rw [coeff_one]
    split_ifs <;> simp
  have h := coeffLePow_11 (coeffLePow_11 h1 (hg 0 0) (hg 0 1) j)
    (hg 1 0) (hg 1 1) (e - 1 - j) i
  have hj : (j : ℕ) + (e - 1 - j) = e - 1 := by
    have := j.2
    omega
  rw [one_mul, one_mul, ← pow_add, hj] at h
  exact h

theorem matrixIdentity_1038 {K : Type} [Field K] (φ : O →+* K) (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) O)
    (one : ∀ v, (existsIsUnitFactorial v).det = 1) (R : Fin k → ℕ) (e : ℕ) :
    (matrixInProof_182 existsIsUnitFactorial R e).map φ = Matrix.of fun i j => matrixInProof_66 ((existsIsUnitFactorial i.1).map φ) (2 * R i.1) e i.2 j := by
  ext i j
  have hK : ((existsIsUnitFactorial i.1).map φ).det = 1 := by
    rw [show ((existsIsUnitFactorial i.1).map φ).det = φ (existsIsUnitFactorial i.1).det from (φ.map_det _).symm, one, map_one]
  have hadj : (existsIsUnitFactorial i.1).adjugate.map φ = ((existsIsUnitFactorial i.1).map φ).adjugate := φ.map_adjugate _
  have hinv : symPowMatrix ((existsIsUnitFactorial i.1).map φ).adjugate e = (symPowMatrix ((existsIsUnitFactorial i.1).map φ) e)⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    rw [← matrixIdentity_16, Matrix.mul_adjugate, hK, one_smul, matrixEqOne_3]
  simp only [Matrix.map_apply, Matrix.of_apply, matrixInProof_182, matrixInProof_66]
  rw [truncIdentity_14, matrixIdentity_35, hadj, hinv]

theorem lamIdentity_13 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (φ : O →+* K) (D : Data M k)
    (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) O) (hg : ∀ v, D.g v = (existsIsUnitFactorial v).map φ) (one : ∀ v, (existsIsUnitFactorial v).det = 1)
    (e : ℕ) : D.sections e = (lam D.z D.R).comap ((matrixInProof_182 existsIsUnitFactorial D.R e).map φ) := by
  have mulLeAdd : (matrixInProof_182 existsIsUnitFactorial D.R e).map φ = Matrix.of fun i j => matrixInProof_66 (D.g i.1) (2 * D.R i.1) e i.2 j := by
    rw [matrixIdentity_1038 φ existsIsUnitFactorial one]
    ext i j
    simp only [Matrix.of_apply, hg]
  rw [mulLeAdd, D.comapSubmoduleIdentity_11]
  simp only [mulEqPrime, lam, piSubspace, FiniteMassSubmoduleSystem.comap_iInfImpl, SubmoduleSystem.Sub.comapEqV]
  rw [iInf_sigma]
  refine iInf_congr fun v => iInf_congr fun j => ?_
  refine (SubmoduleSystem.Sub.comapEqV _ _ _).trans ((congrArg (fun t => SubmoduleSystem.Sub.comap t _) ?_).trans
    (SubmoduleSystem.Sub.comapEqV _ _ _).symm)
  refine Matrix.ext fun x c => ?_
  erw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Fintype.sum_eq_single j (fun b hb => by simp [hb]),
    Fintype.sum_eq_single (⟨v, j⟩ : TruncCarrier D.R) (fun b hb => by simp [hb])]
  simp

theorem matrixLePow_37 (σ : O →+* ℂ) (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) O) {H : ℝ}
    (hg : ∀ v i j, ‖σ (existsIsUnitFactorial v i j)‖ ≤ H) (R : Fin k → ℕ) (e : ℕ) (i : TruncCarrier R) (j : Fin e) :
    ‖σ (matrixInProof_182 existsIsUnitFactorial R e i j)‖ ≤ (2 * H) ^ (e - 1) := by
  have hH : 0 ≤ H := (norm_nonneg _).trans (hg i.1 0 0)
  simp only [matrixInProof_182]
  rw [truncIdentity_14, matrixIdentity_35, truncIdentity_17]
  split_ifs with hi
  · refine matrixLePow_40 (fun a b => ?_) e _ j
    rw [Matrix.map_apply, Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simp [hg]
  · rw [norm_zero]
    exact pow_nonneg (by linarith) _

theorem numberFieldLePow {L : Type} [Field L] [NumberField L] (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) {H : ℝ}
    (hg : ∀ v i j, NumberField.house ((existsIsUnitFactorial v i j : 𝓞 L) : L) ≤ H) (R : Fin k → ℕ) (e : ℕ) (i : TruncCarrier R)
    (j : Fin e) : NumberField.house ((matrixInProof_182 existsIsUnitFactorial R e i j : 𝓞 L) : L) ≤ (2 * H) ^ (e - 1) := by
  rw [NumberField.house, NumberField.canonicalEmbedding.norm_le_iff]
  intro τ
  exact matrixLePow_37 (τ.comp (algebraMap (𝓞 L) L)) existsIsUnitFactorial
    (fun v a b => (NumberField.norm_embedding_le_house _ τ).trans (hg v a b)) R e i j

end ZeroFreeHalfPlane.Field
