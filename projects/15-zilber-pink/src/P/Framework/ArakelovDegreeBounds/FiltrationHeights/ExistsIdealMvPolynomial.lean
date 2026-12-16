module

public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.GeneralPosition
public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace FromColsSubTheory
open BinaryForms SubmoduleSystem.Sub

section Ring
variable {A : Type} [CommRing A] {g : Matrix (Fin 2) (Fin 2) A} {e : ℕ}

private theorem powDvdCoeff_2 (a b : A) (n k : ℕ) :
    b ^ (n - k) ∣ ((C a * X + C b) ^ n).coeff k := by
  induction n generalizing k with
  | zero => rcases k with _ | k <;> simp
  | succ n ih =>
    rw [pow_succ, mul_add, ← mul_assoc, coeff_add, coeff_mul_C]
    rcases k with _ | k
    · simpa [pow_succ] using mul_dvd_mul (ih 0) (dvd_refl b)
    · rw [coeff_mul_X, coeff_mul_C]
      refine dvd_add (by simpa using (ih k).mul_right a) ?_
      refine (pow_dvd_pow b (by omega : n + 1 - (k + 1) ≤ n - (k + 1) + 1)).trans ?_
      rw [pow_succ]
      exact mul_dvd_mul (ih (k + 1)) dvd_rfl

theorem powDvdMatrix_4 (i j : Fin e) : g 0 1 ^ ((j : ℕ) - i) ∣ symPowMatrix g e i j := by
  unfold symPowMatrix rowPolynomial
  rw [coeff_mul]
  refine Finset.dvd_sum fun x hx => Dvd.dvd.mul_right ?_ _
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  exact (pow_dvd_pow _ (by omega)).trans (powDvdCoeff_2 _ _ _ _)

theorem matrixEqZero_57 (h : g 0 1 = 0) {i j : Fin e} (hij : i < j) : symPowMatrix g e i j = 0 := by
  have hdvd := powDvdMatrix_4 (g := g) i j
  rwa [h, zero_pow (Nat.sub_ne_zero_of_lt hij), zero_dvd_iff] at hdvd

theorem matrixEqPow_7 (a c : A) (j i : Fin e) :
    symPowMatrix !![1, a; 0, c] e j i = a ^ ((i : ℕ) - j) * (i : ℕ).choose j * c ^ (e - 1 - i) := by
  simp only [symPowMatrix, rowPolynomial]
  simp
  rw [← C_pow, coeff_mul_C, coeff_X_add_C_pow]

def aevalIdentity_10 (a c : A) (q e : ℕ) : Matrix (Fin q) (Fin e) A := trunc A q e * symPowMatrix !![1, a; 0, c] e

private theorem truncEqSel {q : ℕ} (h : q ≤ e) : trunc A q e = selImpl A (Fin.castLE h) := by
  ext j i
  simp only [trunc, selImpl, Fin.ext_iff, Fin.val_castLE, eq_comm]

theorem truncEqCastLE {q : ℕ} (h : q ≤ e) {ι : Type} (t : Matrix (Fin e) ι A) (j : Fin q) (i : ι) :
    (trunc A q e * t) j i = t (j.castLE h) i := by
  simp [truncEqSel h, Matrix.mul_apply, selImpl]

theorem aevalIdentityEqPow {q : ℕ} (h : q ≤ e) (a c : A) (j : Fin q) (i : Fin e) :
    aevalIdentity_10 a c q e j i = a ^ (i.1 - j.1) * i.1.choose j * c ^ (e - 1 - i) := by
  rw [aevalIdentity_10, truncEqCastLE h, matrixEqPow_7]
  rfl

theorem aevalIdentityIdentity_45 {q : ℕ} (h : q ≤ e) (a c : ℕ) :
    intMatrixCast ℚ (aevalIdentity_10 (a : ℤ) c q e) = aevalIdentity_10 (a : ℚ) c q e := by
  ext j i
  simp [intMatrixCast, aevalIdentityEqPow h]

theorem powDvdAevalIdentity {q : ℕ} (h : q ≤ e) (a c : A) (j : Fin q) (i : Fin e) :
    (g 0 0 * a + g 0 1 * c) ^ (i.1 - j.1) ∣ (aevalIdentity_10 a c q e * symPowMatrix g e) j i := by
  have hg : (g * !![1, a; 0, c]) 0 1 = g 0 0 * a + g 0 1 * c := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [aevalIdentity_10, Matrix.mul_assoc, ← matrixIdentity_16, truncEqCastLE h, ← hg]
  exact powDvdMatrix_4 (j.castLE h) i

end Ring

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem truncLe {t : Matrix κ ι K} {U : ι → M.Sub Unit} {V : κ → M.Sub Unit}
    (h : ∀ k i, t k i ≠ 0 → U i ≤ V k) : (piSubspace U).map t ≤ piSubspace V := by
  rintro _ ⟨x, hx, rfl⟩
  refine (iffEquivIdentity V _).2 fun k => ?_
  simp only [arithmeticActionEqSum]
  rw [← Finset.sum_fn]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hki : t k i = 0
  · simp only [hki, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ (t k i) (h k i hki ((iffEquivIdentity U x).1 hx i))

def aevalEqZero_4 (z : M.F) (R e : ℕ) : M.Sub (Fin e) := piSubspace fun j : Fin e => z.step (R - j)
def existsIdealMvPolynomial (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R e : ℕ) : M.Sub (Fin e) :=
  (aevalEqZero_4 z R e).map (symPowMatrix g e)

variable {g g' γ : Matrix (Fin 2) (Fin 2) K} {z : M.F} {R e : ℕ}

theorem submoduleSystemSubEq_2 : existsIdealMvPolynomial 1 z R e = aevalEqZero_4 z R e := by
  simp [existsIdealMvPolynomial, matrixEqOne_3]

theorem zModBound_2 (hg : g.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) :
    existsIdealMvPolynomial g' z R e ≤ existsIdealMvPolynomial g z R e := by
  have hτ : (g' * g⁻¹) 0 1 = 0 := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-(g.det)⁻¹) * h
  unfold existsIdealMvPolynomial
  rw [← Matrix.nonsing_inv_mul_cancel_right g g' (isUnit_iff_ne_zero.2 hg), matrixIdentity_16,
    ← SubmoduleSystem.Sub.hIdentity]
  exact SubmoduleSystem.Sub.monoIdentity _ (truncLe fun _ _ hki => z.anti (sub_le_sub_left (Nat.cast_le.2
    (not_lt.1 fun hlt => hki (matrixEqZero_57 hτ hlt))) _))

theorem leAntisymmHgEq (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) :
    existsIdealMvPolynomial g' z R e = existsIdealMvPolynomial g z R e :=
  le_antisymm (zModBound_2 hg h) (zModBound_2 hg' (by linear_combination -h))

theorem comapSubmoduleIdentity_80 (hγ : γ.det ≠ 0) : (existsIdealMvPolynomial (g * γ) z R e).comap (symPowMatrix γ e) = existsIdealMvPolynomial g z R e := by
  have hu : IsUnit (symPowMatrix γ e).det := isUnit_iff_ne_zero.2 (matrixNeZero_2 hγ e)
  unfold existsIdealMvPolynomial
  rw [matrixIdentity_16, ← SubmoduleSystem.Sub.hIdentity,
    SubmoduleSystem.Sub.comapSubmoduleIdentity (Matrix.mul_nonsing_inv _ hu) (Matrix.nonsing_inv_mul _ hu),
    SubmoduleSystem.Sub.comapEqV, Matrix.nonsing_inv_mul _ hu, SubmoduleSystem.Sub.comapIffValuation_4]

theorem comapSubmoduleIdentity_54 (hz : IsIntegerStepWithin z R) (he : 2 * R ≤ e) :
    aevalEqZero_4 z R e = (mulEqPrime z R).comap (trunc K (2 * R) e) := by
  ext x
  rw [truncEqSel he, SubmoduleSystem.Sub.comapSubmoduleIff_2, mulEqPrime, iffEquivIdentity, aevalEqZero_4, iffEquivIdentity]
  refine ⟨fun hx i => by simpa using hx (i.castLE he), fun hx j => ?_⟩
  by_cases hj : (j : ℕ) < 2 * R
  · simpa using hx ⟨j, hj⟩
  · have hle : (2 * R : ℝ) ≤ (j : ℕ) := by exact_mod_cast not_lt.1 hj
    have htop : z.step (R - j) = ⊤ :=
      top_unique (hz.2.1.symm.le.trans (z.anti (by linarith)))
    rw [htop]
    trivial

theorem comapSubmoduleIdentity_38 {a c : K} (hc : c ≠ 0) (hg : g.det ≠ 0) (h : g 0 = ![c, -a])
    (hz : IsIntegerStepWithin z R) (he : 2 * R ≤ e) :
    existsIdealMvPolynomial g z R e = (mulEqPrime z R).comap (aevalIdentity_10 a c (2 * R) e) := by
  have hγ : (!![1, a; 0, c] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rw [Matrix.det_fin_two_of]; simpa using hc
  have h0 : (g * !![1, a; 0, c]) 0 1 = 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, h, mul_comm]
  have hdetImpl : (g * !![1, a; 0, c]).det ≠ 0 := by simpa [Matrix.det_mul] using mul_ne_zero hg hγ
  rw [aevalIdentity_10, ← comapSubmoduleIdentity_80 (g := g) hγ, leAntisymmHgEq (g := 1) (by simp) hdetImpl (by rw [h0]; simp),
    submoduleSystemSubEq_2, comapSubmoduleIdentity_54 hz he, SubmoduleSystem.Sub.comapEqV]

variable {k : ℕ} {D D' : Data M k}

theorem lamIdentity_7 (D : Data M k) (e : ℕ) : D.sections e = ⨅ v, existsIdealMvPolynomial (D.g v) (D.z v) (D.R v) e := rfl

theorem lamIdentityIInfCongrEq (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R) (e : ℕ) :
    D'.sections e = D.sections e := by
  rw [lamIdentity_7, lamIdentity_7, hz, hR]
  exact iInf_congr fun v => leAntisymmHgEq (D.det v) (D'.det v)
    (by simp [hg v, mul_comm])

theorem hpDataEq (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R)
    {p : K × K} (hp : D.subalgebraMvPolynomial p) : D'.subalgebraMvPolynomial p ∧ D'.ringHomBound p = D.ringHomBound p := by
  have hoff : D'.subalgebraMvPolynomial p :=
    ⟨hp.1, fun v => by simpa only [Data.natDegreeNeEval, congrFun (hg v) 0, congrFun (hg v) 1] using hp.2 v⟩
  have hidx : D'.sectionCoeffCountAt = D.sectionCoeffCountAt := funext fun a => by simp only [Data.sectionCoeffCountAt, Data.sumR, hR]
  refine ⟨hoff, L2Filtration.ext (funext fun a => ?_)⟩
  rw [D'.stepEqComapDistinct hoff, D.stepEqComapDistinct hp, hidx, lamIdentityIInfCongrEq hg hz hR]

theorem lastIdentity_3 (D : Data M (k + 1)) (D₀ : Data M k) (hg : ∀ v, D₀.g v 0 = D.g v.castSucc 0)
    (hz : ∀ v, D₀.z v = D.z v.castSucc) (hR : ∀ v, D₀.R v = D.R v.castSucc) (e : ℕ) :
    D.sections e = D₀.sections e ⊓ existsIdealMvPolynomial (D.g (Fin.last k)) (D.z (Fin.last k)) (D.R (Fin.last k)) e := by
  have h₀ : ∀ v, existsIdealMvPolynomial (D₀.g v) (D₀.z v) (D₀.R v) e =
      existsIdealMvPolynomial (D.g v.castSucc) (D.z v.castSucc) (D.R v.castSucc) e := fun v => by
    rw [hz, hR]
    exact leAntisymmHgEq (D.det _) (D₀.det v) (by simp [hg v, mul_comm])
  rw [lamIdentity_7, lamIdentity_7]
  simp only [h₀]
  refine le_antisymm (le_inf (le_iInf fun v => iInf_le _ _) (iInf_le _ _)) (le_iInf fun v => ?_)
  induction v using Fin.lastCases
  exacts [inf_le_right, inf_le_left.trans (iInf_le _ _)]

theorem sumIdentity_125 (D : Data M k) (he : 2 * D.sumR ≤ e) :
    FiniteMassSubmoduleSystem.rank (D.sections e) = (e - 2 * D.sumR) * M.mass + ∑ v, ((D.z v).firstMoment + D.R v * M.mass) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' he
  rw [D.addEqSum_2 d]
  push_cast
  ring

theorem addIdentity_204 (hz : IsIntegerStepWithin z R) : FiniteMassSubmoduleSystem.rank (mulEqPrime z R) = z.firstMoment + R * M.mass := by
  rw [hz.addEqRange, mulEqPrime, sumIdentity_7, Finset.sum_range]

end FromColsSubTheory
end ArithmeticProofFramework
