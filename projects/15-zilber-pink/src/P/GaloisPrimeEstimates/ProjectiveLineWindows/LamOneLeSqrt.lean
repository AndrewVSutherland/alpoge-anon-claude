module

public import P.GaloisPrimeEstimates.ProjectiveLineWindows.AddMonoidAlgebraCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction

theorem mulLePow_44 {a b Z S β m : ℝ} (hS : 0 ≤ S) (hSLeZ : S ≤ Z) (ha : |a - Z| ≤ β)
    (hb : |b - S| ≤ β) (hm : Z ^ 2 - S ^ 2 ≤ 2 * m) : b * (a - b) ≤ m + 2 * β * Z + 2 * β ^ 2 := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := And.intro (abs_le.1 ha) (abs_le.1 hb)
  nlinarith [sq_nonneg (Z - S), sq_nonneg (a - Z - 2 * (b - S))]

def existsIdealMvPolynomial (k : ℕ) (v : Fin k) : ℤ := -((v : ℕ) : ℤ)

theorem injectiveGtOnePoint (K : Type*) [Ring K] (p : ℕ) [CharP K p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v => (existsIdealMvPolynomial k v : K) := by
  intro v w h
  simp only [existsIdealMvPolynomial, Int.cast_neg, Int.cast_natCast, neg_inj] at h
  exact Fin.ext (((CharP.natCast_eq_natCast K p).1 h).eq_of_lt_of_lt (v.2.trans_le hk)
    (w.2.trans_le hk))

theorem onePointIdentity_8 (K : Type) [Field K] {k : ℕ} (v : Fin k) :
    intMatrixCast K !![1, ((v : ℕ) : ℤ); 0, 1] = BinaryForms.toZeroMatrix (((existsIdealMvPolynomial k v : ℤ) : K) : OnePoint K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [intMatrixCast, existsIdealMvPolynomial, BinaryForms.toZeroMatrix]

def dataInProof {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ}
    (hk : Function.Injective fun v => (existsIdealMvPolynomial k v : K))
    (z : Fin k → M.F) (R : ℕ) (hz : ∀ v, BinaryForms.IsIntegerStepWithin (z v) R) : BinaryForms.Data M k where
  g v := intMatrixCast K !![1, ((v : ℕ) : ℤ); 0, 1]
  det v := by simp [intMatrixCast, Matrix.det_fin_two]
  pairwise_point_ne v w h e := h (hk (by simpa [intMatrixCast, existsIdealMvPolynomial, eq_comm] using e))
  z := z
  R _ := R
  int := hz

theorem dataInProof_3 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ} (D : BinaryForms.Data M k)
    (hg : ∀ v, D.g v = intMatrixCast K !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ}
    (hQ : ∀ v : Fin k, ((Q + (v : ℕ) : ℤ) : K) ≠ 0) :
    D.subalgebraMvPolynomial ((Q : K), ((1 : ℤ) : K)) := by
  refine ⟨fun h => by simpa using congrArg Prod.snd h, fun v => ?_⟩
  simpa [BinaryForms.Data.natDegreeNeEval, hg, intMatrixCast, add_comm] using hQ v

variable {p : ℕ} [Fact p.Prime] [NeZero p] {submoduleInProof_29 : ResidueGaussianGeometry p} {n j k : ℕ} {lam η α : ℝ}
  (S : LamDenseIsDenseLamData submoduleInProof_29 n lam η)

theorem distBound_21 (hk : k ≤ p) (D : BinaryForms.Data submoduleInProof_29.M k)
    (hg : ∀ v, D.g v = intMatrixCast _ !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ}
    (hQ : D.subalgebraMvPolynomial (Q, (1 : ℤ))) (x : Fin k → S.W.M.F) :
    dist (D.ringHomBound (Q, (1 : ℤ))) (S.evalEqZero_2 (hZImpl p (existsIdealMvPolynomial k) x Q)) ≤ ∑ v, dist (D.z v) (S.evalEqZero_2 (x v)) := by
  have hc := injectiveGtOnePoint (PrimeFieldClosure p) p hk
  have h := rangeBoundOnePointEq p hc submoduleInProof_29.mass D (fun v => (hg v).trans (onePointIdentity_8 _ v)) Q
  rw [Int.cast_one] at hQ
  rw [BinaryForms.Data.h, D.stepIdentityUnusedVariablesEq hQ] at h
  rw [Int.cast_one, ← h, LamDenseIsDenseLamData.evalEqZero_2, ← appInProof p hc]
  exact distBound_19 p hc _ _ Q

def lab {W : ResidueGaussianGeometry p} (T : TowerConstantsImpl W n lam η) (j : ℕ) (α : ℝ) (E E' : MixedSampleSpace → ZMod (p ^ n)) : W.M.F :=
  toNNRealSubmodule_2 η lam • (T.ValuationMvPolynomialCondition j α E ⊞₂ T.G j E')

theorem distBound_48 {s : Sc} (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) {X Y : MixedSampleSpace → ℤ} (hX : Loc X)
    (hY : Loc Y) {z : submoduleInProof_29.M.F} {δ : ℝ}
    (h : ∀ E E', FilterPrimesPrimesCondition s E X → FilterPrimesPrimesCondition s E' Y → dist z (S.evalEqZero_2 (lab S.T j α E E')) ≤ δ) (g : mixedRenamingGroup)
    {E E' : MixedSampleSpace → ZMod (p ^ n)} (hE : FilterPrimesPrimesCondition s E (moveVar g X)) (hEImpl : FilterPrimesPrimesCondition s E' (moveVar g Y)) :
    dist (g • z) (S.evalEqZero_2 (lab S.T j α E E')) ≤ δ := by
  have back : ∀ F : MixedSampleSpace → ZMod (p ^ n), moveVar g (moveVar g⁻¹ F) = F := fun F => by
    simpa using eIdentity g⁻¹ F
  have h₁ := (S.T.zModGt_2 j hj α hα).eqv g _ (hE.1.locInProof g⁻¹)
  have h₂ := (S.T.eqvReflSubmoduleMatrix j hj.le).eqv g _ (hEImpl.1.locInProof g⁻¹)
  rw [back] at h₁ h₂
  have e : lab S.T j α E E' = g • lab S.T j α (moveVar g⁻¹ E) (moveVar g⁻¹ E') := by
    rw [lab, lab, smul_comm g, isometrySmulLipschitzWithEq, TowerConstantsImpl.ValuationMvPolynomialCondition, TowerConstantsImpl.ValuationMvPolynomialCondition, h₁, h₂]
  rw [e, LamDenseIsDenseLamData.appMapTopEq, _root_.dist_smul]
  exact h _ _ (locInProof_18 hE hX) (locInProof_18 hEImpl hY)

theorem toNNRealLePow_3 {W : ResidueGaussianGeometry p} (T : TowerConstantsImpl W n lam η) (hj : j < n)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ windowMass η) (hl : 0 ≤ lo η lam) {E E'} (hE : IsUniformLocal E)
    (hEImpl : IsUniformLocal E') : radius (lab T j α E E') ≤ 2 * lo η lam * √(n * windowMass η) := by
  rw [lab, valuationIdentity_3, toNNRealSubmodule_2, Real.coe_toNNReal _ hl]
  nlinarith [spanLeCard (T.ValuationMvPolynomialCondition j α E) (T.G j E'), mulBoundInProof_12 T hj hα hw hE, lamBound_19 T hj.le hw hEImpl]

theorem hLeAdd {k l η β Z τ ν ω : ℝ} (hk : 1 ≤ k) (hl : 0 ≤ l) (hτ : 1 ≤ τ) (hν : 1 ≤ ν)
    (hω : 0 ≤ ω) (hη : η ≤ 1 / τ) (hβ₀ : 0 ≤ β) (hβ : β ≤ l * ω / (8 * ν * τ)) (dependsOnInProof_13 : 0 ≤ Z)
    (hZImpl : Z ≤ k * (2 * l * (ν * ω))) :
    k * l * ((1 + η) * l * ω ^ 2) + 2 * β * Z + 2 * β ^ 2 ≤ (1 + 3 / τ) * (k * l ^ 2 * ω ^ 2) := by
  have isSymmInProof_32 : 0 < τ := by linarith
  have hA : 0 ≤ k * l ^ 2 * ω ^ 2 := by positivity
  have hβ' : β * ν * τ * 8 ≤ l * ω := by
    rw [le_div_iff₀ (by positivity)] at hβ; linarith
  have existsCongr : η * τ ≤ 1 := by rwa [le_div_iff₀ isSymmInProof_32] at hη
  rw [← mul_le_mul_iff_of_pos_left isSymmInProof_32]
  have e : τ * ((1 + 3 / τ) * (k * l ^ 2 * ω ^ 2)) = (τ + 3) * (k * l ^ 2 * ω ^ 2) := by
    field_simp
  rw [e]
  have hMulEqMulNonneg_47 : β * 8 ≤ l * ω := by nlinarith [mul_nonneg hβ₀ (by nlinarith : (0 : ℝ) ≤ ν * τ - 1)]
  nlinarith [mul_le_mul_of_nonneg_left existsCongr hA, mul_le_mul_of_nonneg_left hZImpl (mul_nonneg isSymmInProof_32.le hβ₀),
    mul_le_mul_of_nonneg_left hβ' (by positivity : 0 ≤ k * l * ω),
    mul_le_mul_of_nonneg_left hβ' hβ₀, mul_le_mul_of_nonneg_left hMulEqMulNonneg_47 (by positivity : 0 ≤ l * ω),
    mul_nonneg (by positivity : 0 ≤ β ^ 2 * τ) (by linarith : 0 ≤ ν - 1),
    mul_nonneg (by positivity : 0 ≤ l ^ 2 * ω ^ 2) (by linarith : 0 ≤ k - 1)]

variable (hw : AddMonoidAlgebraCondition η lam) (hl : 2 ≤ lam) (hj : j < n) (hk : 5 ≤ k) (hkp : k ≤ p) (hα : 1 / 2 ≤ α)
  (hα' : α ≤ 1) {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ E₂)) (Q : ℤ)
include hw hj hk hkp hα hα' hE

theorem labLam {W : ResidueGaussianGeometry p} (T : TowerConstantsImpl W n lam η) :
    let x := fun v : Fin k => lab T j α (isHomogeneousMemAlgebraMap E₁ E₂ (existsIdealMvPolynomial k v)) E₂
    (∀ v, (k * radius (x v)) ^ 2 - radius (hZImpl p (existsIdealMvPolynomial k) x Q) ^ 2 ≤
        2 * k * lo η lam * (hiEnd η lam - lo η lam)) ∧
    dist (((k : ℝ≥0) * toNNRealSubmodule_2 η lam)⁻¹ • hZImpl p (existsIdealMvPolynomial k) x Q)
      (T.ValuationMvPolynomialCondition j (α - 1 / k) (isHomogeneousMemAlgebraMap E₁ E₂ Q) ⊞₂ T.ValuationMvPolynomialCondition j (1 / k) E₂) ≤ η * √(2 * windowMass η) / k := by
  have h₅ : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hα₂ : 2 * Real.exp (windowMass η) / k ≤ α := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [hw.expBound_4, hw.small]
  exact T.toNNRealDist j hj k (existsIdealMvPolynomial k) Q α E₁ E₂ (by omega) (injectiveGtOnePoint _ p hkp) hα₂ hα' hE

include hl
theorem distLeAdd_9 {h : submoduleInProof_29.M.F} {e : ℝ}
    (hh : dist h (S.evalEqZero_2 (hZImpl p (existsIdealMvPolynomial k) (fun v => lab S.T j α (isHomogeneousMemAlgebraMap E₁ E₂ (existsIdealMvPolynomial k v)) E₂) Q)) ≤
      k * lo η lam * e) :
    dist (((k : ℝ≥0) * toNNRealSubmodule_2 η lam)⁻¹ • h)
      (S.evalEqZero_2 (S.T.ValuationMvPolynomialCondition j (α - 1 / k) (isHomogeneousMemAlgebraMap E₁ E₂ Q) ⊞₂ S.T.ValuationMvPolynomialCondition j (1 / k) E₂)) ≤
      e + 2 * η * √(windowMass η) / k := by
  have hlo : 0 < lo η lam := by linarith [hw.mulBoundInProof_2]
  have hk₀ : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hWLeD : 0 ≤ windowMass η := by linarith [hw.hLe_7, hw.pos]
  refine (dist_triangle _ (S.evalEqZero_2 (((k : ℝ≥0) * toNNRealSubmodule_2 η lam)⁻¹ • hZImpl p (existsIdealMvPolynomial k)
    (fun v => lab S.T j α (isHomogeneousMemAlgebraMap E₁ E₂ (existsIdealMvPolynomial k v)) E₂) Q)) _).trans (add_le_add ?_ ?_)
  · rw [LamDenseIsDenseLamData.isometryDistEqEq, RadialMetricAction.distIdentity, NNReal.coe_inv, NNReal.coe_mul, toNNRealSubmodule_2,
      Real.coe_toNNReal _ hlo.le, NNReal.coe_natCast, inv_mul_le_iff₀ (by positivity)]
    exact hh
  · rw [LamDenseIsDenseLamData.distIdentity_8]
    refine ((labLam hw hj hk hkp hα hα' hE Q S.T).2).trans ?_
    have : √(2 * windowMass η) ≤ 2 * √(windowMass η) :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [Real.sq_sqrt hWLeD]⟩
    rw [show 2 * η * √(windowMass η) = η * (2 * √(windowMass η)) by ring]
    have := hw.pos.le
    gcongr

theorem sumLeLam {W : ResidueGaussianGeometry p} (T : TowerConstantsImpl W n lam η) {t β b : ℝ} {a : Fin k → ℝ} (ht : 1 ≤ t)
    (hη : η ≤ 1 / √t) (hβ : β ≤ lo η lam * √(windowMass η) / (8 * √n * √t))
    (ha : ∀ v, k * |a v - radius (lab T j α (isHomogeneousMemAlgebraMap E₁ E₂ (existsIdealMvPolynomial k v)) E₂)| ≤ β)
    (hb : |b - radius (hZImpl p (existsIdealMvPolynomial k) (fun v => lab T j α (isHomogeneousMemAlgebraMap E₁ E₂ (existsIdealMvPolynomial k v)) E₂) Q)| ≤ β) :
    b * (∑ v, a v - b) ≤ (1 + 3 / √t) * (k * lo η lam ^ 2 * windowMass η) := by
  obtain ⟨h₁, -⟩ := labLam hw hj hk hkp hα hα' hE Q T
  set x := fun v : Fin k => lab T j α (isHomogeneousMemAlgebraMap E₁ E₂ (existsIdealMvPolynomial k v)) E₂
  have hk₀ : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : 0 ≤ lo η lam := by linarith [hw.mulBoundInProof_2]
  have hWLeD : 0 ≤ windowMass η := by linarith [hw.hLe_7, hw.pos]
  have hS := sumBound_9 p (injectiveGtOnePoint (PrimeFieldClosure p) p hkp) x Q
  have hsq := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h₁ v
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun v => radius (x v))
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => ha v
  simp only [Finset.sum_sub_distrib, mul_pow, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsq hcs hsum
  have hab : |∑ v, a v - ∑ v, radius (x v)| ≤ β := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_mul_le_mul_left hsum (by linarith))
  have hx : ∀ v, radius (x v) ≤ 2 * lo η lam * (√n * √(windowMass η)) := fun v => by
    rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
    exact toNNRealLePow_3 T hj ⟨by linarith, hα'⟩ hWLeD hlo (shiftZMod hE _) (indepIff.1 hE).2.1
  have hZImpl := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hx v
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hZImpl
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (j.zero_le.trans_lt hj)
  have key := hLeAdd (k := k) (l := lo η lam) (η := η) (by linarith) hlo
    (Real.one_le_sqrt.2 ht) (Real.one_le_sqrt.2 hn) (Real.sqrt_nonneg _) hη
    ((abs_nonneg _).trans hb) hβ (Finset.sum_nonneg fun v _ => valueNonneg _) hZImpl
  have hc := mulLePow_44 (valueNonneg _) hS hab hb (m := k * lo η lam * (hiEnd η lam - lo η lam))
    (by nlinarith)
  rw [Real.sq_sqrt hWLeD] at key
  nlinarith [mul_le_mul_of_nonneg_left hw.len (by positivity : (0 : ℝ) ≤ k * lo η lam)]

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
