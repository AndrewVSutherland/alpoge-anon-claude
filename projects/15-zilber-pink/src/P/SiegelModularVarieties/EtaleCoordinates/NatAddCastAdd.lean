import P.MumfordTateHeights.EffectiveLieBounds.WittVector
import P.SiegelModularVarieties.EtaleCoordinates.SymFderiv

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.B
open Matrix Complex SiegelModularVarieties

variable {g r : ℕ}

def mvPolynomialEqDet (y : idealMvPowerSeries_2 (g + r) → ℚ) (n : Fin g → ℤ) : Fin (g + r) → ℝ :=
  fun j => Fin.addCases (fun i => (n i : ℝ)) (fun _ => 0) j - y (.inr j)
def fderivEqZero {κ : Type} (u : κ → ℝ) : κ → ℂ := fun j => (u j : ℂ)
def submoduleMatrixProjectiveVarieties {κ : Type} (u : κ → ℚ) : κ → ℝ := fun j => (u j : ℝ)
def inlInr_98 (T : Pt (g + r)) (y : idealMvPowerSeries_2 (g + r) → ℚ) (n : Fin g → ℤ) : ℂ :=
  ex (fderivEqZero (mvPolynomialEqDet y n) ⬝ᵥ T *ᵥ fderivEqZero (mvPolynomialEqDet y n) / 2 + ((mvPolynomialEqDet y n ⬝ᵥ submoduleMatrixProjectiveVarieties (y ∘ .inl) + submoduleMatrixProjectiveVarieties (y ∘ .inr) ⬝ᵥ submoduleMatrixProjectiveVarieties (y ∘ .inl) / 2 : ℝ) : ℂ))
def matrixLog (y : idealMvPowerSeries_2 (g + r) → ℚ) : idealMvPowerSeries_2 g → ℚ := fun i => y (e3Impl g r (.inl i))
def bbImpl (y : idealMvPowerSeries_2 (g + r) → ℚ) : Fin r → ℚ := fun j => y (.inl (Fin.natAdd g j))
def ofRealIdentity_4 (y : idealMvPowerSeries_2 (g + r) → ℚ) : Fin r → ℚ := fun j => -y (.inr (Fin.natAdd g j))

theorem sumIdentity_90 {κ : Type} [Fintype κ] (u v : κ → ℝ) : ((u ⬝ᵥ v : ℝ) : ℂ) = fderivEqZero u ⬝ᵥ fderivEqZero v := by simp [dotProduct, fderivEqZero]

theorem matrixIdentity_510 {κ ι : Type} [Fintype κ] (A : Matrix ι κ ℝ) (v : κ → ℝ) : fderivEqZero (A *ᵥ v) = matrixInProof_12 A *ᵥ fderivEqZero v := by
  ext i; simp [mulVec, dotProduct, fderivEqZero, matrixInProof_12]

theorem matrixIdentity_769 {κ ι : Type} [Fintype κ] (A : Matrix ι κ ℚ) (v : κ → ℚ) : submoduleMatrixProjectiveVarieties (A *ᵥ v) = matrixInProof_4 A *ᵥ submoduleMatrixProjectiveVarieties v := by
  ext i; simp [mulVec, dotProduct, submoduleMatrixProjectiveVarieties, matrixInProof_4]

theorem inlInrIdentity_5 (T : Pt (g + r)) (y : idealMvPowerSeries_2 (g + r) → ℚ) : linearIndependentEqInl T y = ∑' n, inlInr_98 T y n := by
  refine tsum_congr fun n => ?_
  have hu : (fun j => Fin.addCases (motive := fun _ => ℂ) (fun i => (n i : ℂ)) (fun _ => 0) j + -(y (.inr j) : ℂ)) =
      fderivEqZero (mvPolynomialEqDet y n) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [fderivEqZero, mvPolynomialEqDet, sub_eq_add_neg]
  have ha : (fun j => -(y (.inr j) : ℂ)) = -fderivEqZero (submoduleMatrixProjectiveVarieties (y ∘ .inr)) := by funext j; simp [fderivEqZero, submoduleMatrixProjectiveVarieties]
  have hb : (fun j => (y (.inl j) : ℂ)) = fderivEqZero (submoduleMatrixProjectiveVarieties (y ∘ .inl)) := by funext j; simp [fderivEqZero, submoduleMatrixProjectiveVarieties]
  simp only []
  rw [hu, ha, hb, inlInr_98, ofReal_add, ofReal_div, sumIdentity_90, sumIdentity_90, neg_dotProduct]
  congr 1
  push_cast; ring

theorem castAddIdentity_9 {R : Type} [CommRing R] (u v : Fin (g + r) → R) :
    u ⬝ᵥ v = (u ∘ Fin.castAdd r) ⬝ᵥ (v ∘ Fin.castAdd r) + (u ∘ Fin.natAdd g) ⬝ᵥ (v ∘ Fin.natAdd g) :=
  Fin.sum_univ_add _

theorem inlInrEqMatrixLog {T : Pt (g + r)} (hT : T.IsSymm) (y : idealMvPowerSeries_2 (g + r) → ℚ) (n : Fin g → ℤ) :
    inlInr_98 T y n = coeffIdentityWittVector (rankLeMinpoly T) (submoduleMatrixProjectiveVarieties (matrixLog y)) (zzImpl T *ᵥ fderivEqZero (submoduleMatrixProjectiveVarieties (ofRealIdentity_4 y))) n *
      ex (fderivEqZero (submoduleMatrixProjectiveVarieties (ofRealIdentity_4 y)) ⬝ᵥ (T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ fderivEqZero (submoduleMatrixProjectiveVarieties (ofRealIdentity_4 y)) + fderivEqZero (submoduleMatrixProjectiveVarieties (bbImpl y))) / 2) := by
  have e1 : fderivEqZero (mvPolynomialEqDet y n) ∘ Fin.castAdd r = ofRealEqOne n - coeffIdentity_3 (submoduleMatrixProjectiveVarieties (matrixLog y)) := by
    funext i; simp only [fderivEqZero, mvPolynomialEqDet, Function.comp, Fin.addCases_left, ofReal_sub, ofReal_intCast]; rfl
  have e2 : fderivEqZero (mvPolynomialEqDet y n) ∘ Fin.natAdd g = fderivEqZero (submoduleMatrixProjectiveVarieties (ofRealIdentity_4 y)) := by funext i; simp [fderivEqZero, mvPolynomialEqDet, submoduleMatrixProjectiveVarieties, ofRealIdentity_4]
  have e3Impl : fderivEqZero (submoduleMatrixProjectiveVarieties (y ∘ .inr)) ∘ Fin.natAdd g = -fderivEqZero (submoduleMatrixProjectiveVarieties (ofRealIdentity_4 y)) := by funext i; simp [fderivEqZero, submoduleMatrixProjectiveVarieties, ofRealIdentity_4]
  have e4 : ∀ u : Fin (g + r) → ℂ, (T *ᵥ u) ∘ Fin.castAdd r =
      rankLeMinpoly T *ᵥ (u ∘ Fin.castAdd r) + zzImpl T *ᵥ (u ∘ Fin.natAdd g) := fun u => funext fun i => castAddIdentity_9 _ _
  have e5 : ∀ u : Fin (g + r) → ℂ, (T *ᵥ u) ∘ Fin.natAdd g = (zzImpl T)ᵀ *ᵥ (u ∘ Fin.castAdd r) +
      T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ (u ∘ Fin.natAdd g) := fun u => funext fun i => by
    refine (castAddIdentity_9 _ _).trans (congrArg (· + _) (Finset.sum_congr rfl fun k _ => ?_))
    exact congrArg (· * _) (hT.apply _ _)
  rw [inlInr_98, coeffIdentityWittVector, ← addEqMul, ofReal_add, ofReal_div, sumIdentity_90, sumIdentity_90, castAddIdentity_9, castAddIdentity_9 (fderivEqZero (mvPolynomialEqDet y n)),
    castAddIdentity_9 (fderivEqZero (submoduleMatrixProjectiveVarieties (y ∘ .inr))), e4, e5, e1, e2, e3Impl,
    show fderivEqZero (submoduleMatrixProjectiveVarieties (y ∘ .inl)) ∘ Fin.castAdd r = coeffEqConstantCoeff (submoduleMatrixProjectiveVarieties (matrixLog y)) from rfl,
    show fderivEqZero (submoduleMatrixProjectiveVarieties (y ∘ .inr)) ∘ Fin.castAdd r = coeffIdentity_3 (submoduleMatrixProjectiveVarieties (matrixLog y)) from rfl,
    show fderivEqZero (submoduleMatrixProjectiveVarieties (y ∘ .inl)) ∘ Fin.natAdd g = fderivEqZero (submoduleMatrixProjectiveVarieties (bbImpl y)) from rfl]
  generalize ofRealEqOne n - coeffIdentity_3 (submoduleMatrixProjectiveVarieties (matrixLog y)) = u
  generalize fderivEqZero (submoduleMatrixProjectiveVarieties (ofRealIdentity_4 y)) = m
  congr 1
  have h : m ⬝ᵥ (zzImpl T)ᵀ *ᵥ u = u ⬝ᵥ zzImpl T *ᵥ m := by rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]
  simp only [dotProduct_add, neg_dotProduct, h]
  push_cast; ring

theorem summableGtInlInr {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) (y : idealMvPowerSeries_2 (g + r) → ℚ) :
    Summable fun n => ‖inlInr_98 T y n‖ := by
  have e : ∀ (x : idealMvPowerSeries_2 g → ℝ) z n, coeffIdentityWittVector (rankLeMinpoly T) x z n =
      ThetaGaloisAction.term (rankLeMinpoly T) (Sum.elim (coeffEqConstantCoeff x + z) (coeffIdentity_3 x)) n * ex (-(coeffIdentity_3 x ⬝ᵥ z) / 2) := fun x z n => by
    show _ = ex ((ofRealEqOne n - coeffIdentity_3 x) ⬝ᵥ rankLeMinpoly T *ᵥ (ofRealEqOne n - coeffIdentity_3 x) / 2 + (ofRealEqOne n - coeffIdentity_3 x) ⬝ᵥ (coeffEqConstantCoeff x + z) +
      coeffIdentity_3 x ⬝ᵥ (coeffEqConstantCoeff x + z) / 2) * _
    rw [coeffIdentityWittVector, ← addEqMul, dotProduct_add (coeffIdentity_3 x)]
    congr 1; ring
  simp only [inlInrEqMatrixLog hT.1, e, norm_mul]
  exact ((ThetaGaloisAction.summableGtTerm hT.2 _).mul_right _).mul_right _

theorem morGtIdentity_16 {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) (m : Fin r → ℝ) : finSumFinEquivInProof (rankLeMinpoly T) (morGt T *ᵥ m) = zzImpl T *ᵥ fderivEqZero m := by
  have hu : IsUnit ((rankLeMinpoly T).map im).det := hT.2.2.det_pos.ne'.isUnit
  refine funext fun j => Complex.ext ((congrFun (inlIdentity_67 _ _) j).trans ?_) ((congrFun (inrIdentity_26 _ _) j).trans ?_)
  · show ((((zzImpl T).map re - (rankLeMinpoly T).map re * (((rankLeMinpoly T).map im)⁻¹ * (zzImpl T).map im)) *ᵥ m) -
      (rankLeMinpoly T).map re *ᵥ ((-(((rankLeMinpoly T).map im)⁻¹ * (zzImpl T).map im)) *ᵥ m)) j = _
    rw [mulVec_mulVec, ← sub_mulVec, Matrix.mul_neg, sub_neg_eq_add, sub_add_cancel]
    simp [mulVec, dotProduct, re_sum, fderivEqZero]
  · show (-((rankLeMinpoly T).map im *ᵥ ((-(((rankLeMinpoly T).map im)⁻¹ * (zzImpl T).map im)) *ᵥ m))) j = _
    rw [mulVec_mulVec, Matrix.mul_neg, neg_mulVec, neg_neg, mul_nonsing_inv_cancel_left _ _ hu]
    simp [mulVec, dotProduct, im_sum, fderivEqZero]

theorem matrixLogIdentity_2 {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) (y : idealMvPowerSeries_2 (g + r) → ℚ) :
    linearIndependentEqInl T y = valuationStrictBound_2 (rankLeMinpoly T) (submoduleMatrixProjectiveVarieties (matrixLog y)) (morGt T *ᵥ submoduleMatrixProjectiveVarieties (ofRealIdentity_4 y)) *
      ex (fderivEqZero (submoduleMatrixProjectiveVarieties (ofRealIdentity_4 y)) ⬝ᵥ (ssImpl T *ᵥ fderivEqZero (submoduleMatrixProjectiveVarieties (ofRealIdentity_4 y)) + fderivEqZero (submoduleMatrixProjectiveVarieties (bbImpl y))) / 2) := by
  rw [inlInrIdentity_5, tsum_congr (inlInrEqMatrixLog hT.1 y), tsum_mul_right, iioIdentity (τ := rankLeMinpoly T) hT.2.1, morGtIdentity_16 hT, mul_comm (ex _), mul_assoc,
    ← addEqMul, show coeffIdentity_3 (morGt T *ᵥ submoduleMatrixProjectiveVarieties (ofRealIdentity_4 y)) = fderivEqZero ((morGt T).toRows₂ *ᵥ submoduleMatrixProjectiveVarieties (ofRealIdentity_4 y)) from rfl, matrixIdentity_510, ssImpl]
  generalize fderivEqZero (submoduleMatrixProjectiveVarieties (ofRealIdentity_4 y)) = m
  generalize matrixInProof_12 (morGt T).toRows₂ = V
  have h1 : m ⬝ᵥ (Vᵀ * zzImpl T) *ᵥ m = V *ᵥ m ⬝ᵥ zzImpl T *ᵥ m := by rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have h2 : m ⬝ᵥ ((zzImpl T)ᵀ * V) *ᵥ m = V *ᵥ m ⬝ᵥ zzImpl T *ᵥ m := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  refine congrArg (wittVector_6 _ _ _ * ex ·) ?_
  simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, h1, h2, smul_eq_mul]
  ring

theorem matrixGt_44 (hA : SequenceOfBlowupsCondition.NormedAddCommGroupNormedSpace_7) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) (y : idealMvPowerSeries_2 (g + r) → ℚ) :
    AnalyticAt ℂ (fun T' : Fin (g + r) → Fin (g + r) → ℂ => linearIndependentEqInl (Matrix.of T') y) T := by
  obtain ⟨lam, hl, hY⟩ := ThetaGaloisAction.sumBound_22 hT.2.2
  let ℓ : (Fin g → ℤ) → (Fin (g + r) → Fin (g + r) → ℂ) →L[ℂ] ℂ := fun n => LinearMap.toContinuousLinearMap
    { toFun := fun T' => Real.pi * I * (fderivEqZero (mvPolynomialEqDet y n) ⬝ᵥ Matrix.of T' *ᵥ fderivEqZero (mvPolynomialEqDet y n))
      map_add' := fun A B => by rw [← Matrix.of_add_of, add_mulVec, dotProduct_add, mul_add]
      map_smul' := fun s A => by rw [← Matrix.smul_of, smul_mulVec, dotProduct_smul]; simp; ring }
  have hℓ : ∀ n T', ℓ n T' = Real.pi * I * (fderivEqZero (mvPolynomialEqDet y n) ⬝ᵥ Matrix.of T' *ᵥ fderivEqZero (mvPolynomialEqDet y n)) := fun _ _ => rfl
  let c : (Fin g → ℤ) → ℂ := fun n => ex ((mvPolynomialEqDet y n ⬝ᵥ submoduleMatrixProjectiveVarieties (y ∘ .inl) + submoduleMatrixProjectiveVarieties (y ∘ .inr) ⬝ᵥ submoduleMatrixProjectiveVarieties (y ∘ .inl) / 2 : ℝ) : ℂ)
  have e : ∀ T' n, inlInr_98 (Matrix.of T') y n = c n * exp (ℓ n T') := fun T' n => by
    rw [inlInr_98, addEqMul, mul_comm, hℓ]
    congr 1
    rw [ex]; congr 1; ring
  have hn : ∀ n, ‖ℓ n‖ ≤ Real.pi * ((g + r + 1 : ℕ) * (mvPolynomialEqDet y n ⬝ᵥ mvPolynomialEqDet y n)) := fun n => by
    have h0 : 0 ≤ mvPolynomialEqDet y n ⬝ᵥ mvPolynomialEqDet y n := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun A => ?_
    rw [hℓ, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
    have h1 : ‖fderivEqZero (mvPolynomialEqDet y n) ⬝ᵥ Matrix.of A *ᵥ fderivEqZero (mvPolynomialEqDet y n)‖ ≤ (∑ a, |mvPolynomialEqDet y n a|) ^ 2 * ‖A‖ := by
      rw [sq, mul_assoc, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [norm_mul, fderivEqZero, Complex.norm_real, Real.norm_eq_abs, Finset.sum_mul, mulVec, dotProduct]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)) (abs_nonneg _)
      rw [norm_mul, fderivEqZero, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (A a) b).trans (norm_le_pi_norm A a)) (abs_nonneg _)
    refine h1.trans (mul_le_mul_of_nonneg_right (sq_sum_le_card_mul_sum_sq.trans ?_) (norm_nonneg _))
    simp only [sq_abs, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul (by exact_mod_cast Nat.le_succ _) (le_of_eq (Finset.sum_congr rfl fun _ _ => sq _))
      (by positivity) (by positivity)
  have hT₁ : T - (I * (lam / 2 : ℝ)) • (1 : Pt (g + r)) ∈ detEqUniv g r := by
    have hs : (T - (I * (lam / 2 : ℝ)) • (1 : Pt (g + r))).IsSymm := hT.1.sub (isSymm_one.smul _)
    have e1 : ((T - (I * (lam / 2 : ℝ)) • (1 : Pt (g + r))).submatrix (Fin.castAdd r) (Fin.castAdd r)).map im =
        (T.submatrix (Fin.castAdd r) (Fin.castAdd r)).map im - (lam / 2) • 1 := by
      ext i j
      by_cases h : i = j <;> simp [h, Matrix.one_apply]
    refine ⟨hs, hs.submatrix _, ?_⟩
    rw [e1]
    refine PosDef.of_dotProduct_mulVec_pos (hT.2.2.isHermitian.sub (isHermitian_one.smul (IsSelfAdjoint.all _)))
      fun x hx => ?_
    have h1 : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      fun h => hx (dotProduct_self_eq_zero.1 h.symm)
    have h2 := hY x
    rw [show ∑ i, x i ^ 2 = x ⬝ᵥ x from Finset.sum_congr rfl fun _ _ => sq _] at h2
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    nlinarith
  simp only [inlInrIdentity_5, e]
  refine (hA _ _ c ℓ T (lam / 2 / (g + r + 1 : ℕ)) (by positivity)
    (Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (summableGtInlInr hT₁ y))).1
  rw [show inlInr_98 (T - (I * (lam / 2 : ℝ)) • (1 : Pt (g + r))) y n = _ from e _ n, norm_mul, norm_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  have e2 : ℓ n (T - (I * (lam / 2 : ℝ)) • (1 : Pt (g + r))) =
      ℓ n T + ((Real.pi * (lam / 2 * (mvPolynomialEqDet y n ⬝ᵥ mvPolynomialEqDet y n)) : ℝ) : ℂ) := by
    show Real.pi * I * (fderivEqZero (mvPolynomialEqDet y n) ⬝ᵥ (T - (I * (lam / 2 : ℝ)) • (1 : Pt (g + r))) *ᵥ fderivEqZero (mvPolynomialEqDet y n)) =
      Real.pi * I * (fderivEqZero (mvPolynomialEqDet y n) ⬝ᵥ T *ᵥ fderivEqZero (mvPolynomialEqDet y n)) + _
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, ← sumIdentity_90, smul_eq_mul]
    generalize mvPolynomialEqDet y n ⬝ᵥ mvPolynomialEqDet y n = w
    push_cast
    linear_combination (-(Real.pi : ℂ) * (lam / 2) * w) * I_mul_I
  refine le_trans ?_ (congrArg re e2).ge
  rw [add_re, ofReal_re]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (hn n) (by positivity)).trans (le_of_eq ?_))
  field_simp

end OptimalSubvarieties.B
