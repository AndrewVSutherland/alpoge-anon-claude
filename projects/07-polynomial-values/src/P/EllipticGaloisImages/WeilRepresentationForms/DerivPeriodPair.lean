module
public import P.EllipticGaloisImages.WeilRepresentationForms.Aeval
import P.EllipticGaloisImages.TorsionQExpansions.Corollaries
import P.EllipticGaloisImages.TorsionQExpansions.PeriodPairNeZero

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups Topology

variable {p : ℕ} [Fact p.Prime]

def matrixZMod_23 (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, -1; 1, 1]

private lemma mIdentity_65 {ι : Type*} [Fintype ι] (hι : Fintype.card ι < p)
    (U : ι → Matrix (Fin 2) (Fin 2) (ZMod p)) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h : ∀ a, a ≠ 0 → ∃ i, M *ᵥ a = U i *ᵥ a) : ∃ i, M = U i := by
  choose f hf using fun t : ZMod p => h ![1, t] (fun e => by simpa using congrFun e 0)
  obtain ⟨s, t, hst, e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by rwa [ZMod.card])
  refine ⟨f s, ?_⟩
  have hs := hf s
  have ht := e ▸ hf t
  have row : ∀ i, M i 0 = U (f s) i 0 ∧ M i 1 = U (f s) i 1 := by
    intro i
    have a := congrFun hs i
    have b := congrFun ht i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one] at a b
    have h1 : M i 1 = U (f s) i 1 :=
      mul_right_cancel₀ (sub_ne_zero.2 hst) (by linear_combination a - b)
    exact ⟨by linear_combination a - s * h1, h1⟩
  ext i j
  fin_cases j
  · exact (row i).1
  · exact (row i).2

theorem expIdentity_71 : Complex.exp (2 * π * Complex.I / 3) = (ρ : ℂ) := by
  have h : (2 * π * Complex.I / 3 : ℂ) = ((π - π / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  refine Complex.ext ?_ ?_
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num [ρ]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub, Real.sin_pi_div_three]
    norm_num [ρ]

private lemma modularGroupEqAdd_6 (τ : ℍ) :
    (((ModularGroup.S * ModularGroup.T) • τ : ℍ) : ℂ) = -((τ : ℂ) + 1)⁻¹ := by
  rw [mul_smul, modular_S_smul, modular_T_smul]
  simp only [coe_vadd, Complex.ofReal_one, inv_neg, add_comm]

private lemma addNeZero_34 : (ρ : ℂ) + 1 ≠ 0 := fun h =>
  pow_ne_zero 2 ρ.ne_zero (by linear_combination ρ_sq - h)

private lemma powNeOne_3 : (ρ : ℂ) ^ 2 ≠ 1 := fun h => by
  have h1 : (ρ : ℂ) = -2 := by linear_combination ρ_sq - h
  have h2 := ρ_sq
  rw [h1] at h2
  norm_num at h2

private lemma modularGroupIdentity_15 : (ModularGroup.S * ModularGroup.T) • ρ = ρ := by
  ext
  rw [modularGroupEqAdd_6]
  have := addNeZero_34
  field_simp
  linear_combination -ρ_sq

private lemma zModEqMatrixZMod_2 :
    (ModularGroup.S * ModularGroup.T).1.map ((↑) : ℤ → ZMod p) = matrixZMod_23 p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrixZMod_23, ModularGroup.coe_S, ModularGroup.coe_T]

private lemma matrixZModEqU (u : Fin 2 → ZMod p) :
    matrixZMod_23 p *ᵥ (matrixZMod_23 p).adjugate *ᵥ u = u := by
  rw [mulVec_mulVec, mul_adjugate]
  simp [matrixZMod_23, det_fin_two]

private lemma modularGroupEqAdd_5 : corollariesInProof_15 (ModularGroup.S * ModularGroup.T) ρ = ρ + 1 := by
  simp [corollariesInProof_15, ModularGroup.coe_S, ModularGroup.coe_T]

private lemma periodPairEqZero_3 : periodPair_6 ρ = 0 := by
  have h := (periodPairIdentity_2 (ModularGroup.S * ModularGroup.T) ρ).1
  rw [modularGroupIdentity_15, modularGroupEqAdd_5] at h
  refine (mul_eq_zero.1 (?_ : ((ρ : ℂ) ^ 2 - 1) * periodPair_6 ρ = 0)).resolve_left
    (sub_ne_zero.2 powNeOne_3)
  linear_combination -h - periodPair_6 ρ * ((ρ : ℂ) ^ 2 + 3 * ρ + 1) * ρ_sq

private lemma periodPairNeZero_6 : periodPair_8 ρ ≠ 0 := fun h =>
  periodPairNeZero ρ (by simp [periodPair_5, h, periodPairEqZero_3])

private lemma zModFinCasesEq (u : Fin 2 → ZMod p) (τ : ℍ) : periodPairWeierstrassP p (-u) τ = periodPairWeierstrassP p u τ := by
  have h := zModEqPow p (-1) u τ
  have hM : (-1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p) = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hM, ModularGroup.SL_neg_smul, one_smul, neg_mulVec, one_mulVec] at h
  simpa [corollariesInProof_15] using h

private lemma matrixZModEqPow_9 (u : Fin 2 → ZMod p) :
    periodPairWeierstrassP p ((matrixZMod_23 p).adjugate *ᵥ u) ρ = (ρ : ℂ) ^ 2 * periodPairWeierstrassP p u ρ := by
  have h := zModEqPow p (ModularGroup.S * ModularGroup.T) ((matrixZMod_23 p).adjugate *ᵥ u) ρ
  rw [zModEqMatrixZMod_2, matrixZModEqU, modularGroupIdentity_15, modularGroupEqAdd_5] at h
  rw [h]
  linear_combination (-periodPairWeierstrassP p ((matrixZMod_23 p).adjugate *ᵥ u) ρ * ((ρ : ℂ) ^ 2 + ρ - 1)) * ρ_sq

private lemma aIdentity_65 (hS : PrimeZModCondition_3) {a b : Fin 2 → ZMod p} (ha : a ≠ 0)
    (hb : b ≠ 0) (h : periodPairWeierstrassP p a ρ = periodPairWeierstrassP p b ρ) : a = b ∨ a = -b := by
  by_contra hNeInProof
  rw [not_or] at hNeInProof
  exact (hS p a b ha hb hNeInProof.1 hNeInProof.2).1 ρ h

private lemma matrixZModNeZero_2 {u : Fin 2 → ZMod p} (hu : u ≠ 0) :
    (matrixZMod_23 p).adjugate *ᵥ u ≠ 0 := fun h =>
  hu (by rw [← matrixZModEqU u, h, mulVec_zero])

private lemma valueNeZero_399 (hS : PrimeZModCondition_3) (hp : 3 < p) {u : Fin 2 → ZMod p}
    (hu : u ≠ 0) : periodPairWeierstrassP p u ρ ≠ 0 := by
  intro h0
  have h3 : (3 : ZMod p) ≠ 0 := fun h =>
    absurd (Nat.le_of_dvd three_pos ((ZMod.natCast_eq_zero_iff 3 p).1 (by exact_mod_cast h)))
      (by omega)
  have key : u 0 = 0 → u 1 = 0 → False := fun h0 h1 =>
    hu (by ext i; fin_cases i <;> simp [h0, h1])
  have matrixZMod_46 : (matrixZMod_23 p).adjugate *ᵥ u = ![u 0 + u 1, -u 0] := by
    ext i
    fin_cases i <;> simp [matrixZMod_23, adjugate_fin_two, mulVec, dotProduct, Fin.sum_univ_two]
  rcases aIdentity_65 hS (matrixZModNeZero_2 hu) hu
    (by rw [matrixZModEqPow_9, h0, mul_zero]) with e | e <;> rw [matrixZMod_46] at e
  · have e0 : u 0 + u 1 = u 0 := congrFun e 0
    have e1 : -u 0 = u 1 := congrFun e 1
    exact key (by linear_combination -e1 - e0) (by linear_combination e0)
  · have e0 : u 0 + u 1 = -u 0 := congrFun e 0
    have e1 : -u 0 = -u 1 := congrFun e 1
    have h : u 0 = 0 := mul_left_cancel₀ h3 (by linear_combination e0 - e1)
    exact key h (by linear_combination e1 + h)

def matrixZMod_45 (p : ℕ) (i : Bool × Fin 3) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  if i.1 then -matrixZMod_23 p ^ i.2.val else matrixZMod_23 p ^ i.2.val

private lemma adjugateIdentity_20 (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    (-M).adjugate = -M.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]

theorem matrixEqMatrixZMod (hS : PrimeZModCondition_3) (hp : 6 < p) (h : GL (Fin 2) (ZMod p))
    (hh : ∀ u : Fin 2 → ZMod p, u ≠ 0 →
      periodPair_2 2 p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u) ρ = periodPair_2 2 p u ρ) :
    ∃ i, (h : Matrix (Fin 2) (Fin 2) (ZMod p)) = matrixZMod_45 p i := by
  have hadj : ∃ i, (h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate = (matrixZMod_45 p i).adjugate := by
    refine mIdentity_65 (by simpa using hp) _ _ fun u hu => ?_
    have hu' := matrixNeZero_10 h hu
    have h3 := hh u hu
    simp only [periodPair_2, div_left_inj' (periodPairNeZero ρ),
      mul_right_inj' periodPairNeZero_6] at h3
    have hcaseImpl : ∀ j : Fin 3, (matrixZMod_23 p ^ j.val).adjugate *ᵥ u ≠ 0 →
        periodPairWeierstrassP p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u) ρ =
          periodPairWeierstrassP p ((matrixZMod_23 p ^ j.val).adjugate *ᵥ u) ρ →
        ∃ i, (h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u =
          (matrixZMod_45 p i).adjugate *ᵥ u := by
      intro j hj e
      rcases aIdentity_65 hS hu' hj e with e' | e'
      · exact ⟨(false, j), by simpa [matrixZMod_45] using e'⟩
      · exact ⟨(true, j), by rw [e', matrixZMod_45, ite_eq_left rfl, adjugateIdentity_20, neg_mulVec]⟩
    have hsq : (matrixZMod_23 p ^ 2).adjugate *ᵥ u =
        (matrixZMod_23 p).adjugate *ᵥ (matrixZMod_23 p).adjugate *ᵥ u := by
      rw [sq, adjugate_mul_distrib, mulVec_mulVec]
    generalize hx : periodPairWeierstrassP p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u) ρ = x at h3 hcaseImpl
    have hfac : (x - periodPairWeierstrassP p u ρ) * (x - (ρ : ℂ) ^ 2 * periodPairWeierstrassP p u ρ) *
        (x - (ρ : ℂ) ^ 2 * ((ρ : ℂ) ^ 2 * periodPairWeierstrassP p u ρ)) = 0 := by
      generalize periodPairWeierstrassP p u ρ = y at h3
      have hr : (ρ : ℂ) ^ 2 * ((ρ : ℂ) ^ 2 * y) = ρ * y := by
        linear_combination y * ((ρ : ℂ) ^ 2 - ρ) * ρ_sq
      rw [hr]
      linear_combination h3 + (x - y) * (-x * y + y ^ 2 * ((ρ : ℂ) - 1)) * ρ_sq
    rcases mul_eq_zero.1 hfac with e | e
    · rcases mul_eq_zero.1 e with e | e
      · exact hcaseImpl 0 (by simpa using hu) (by simpa using sub_eq_zero.1 e)
      · exact hcaseImpl 1 (by simpa using matrixZModNeZero_2 hu)
          (by rw [Fin.val_one, pow_one, matrixZModEqPow_9]; exact sub_eq_zero.1 e)
    · refine hcaseImpl 2 ?_ ?_
      · change (matrixZMod_23 p ^ 2).adjugate *ᵥ u ≠ 0
        rw [hsq]
        exact matrixZModNeZero_2 (matrixZModNeZero_2 hu)
      · change x = periodPairWeierstrassP p ((matrixZMod_23 p ^ 2).adjugate *ᵥ u) ρ
        rw [hsq, matrixZModEqPow_9, matrixZModEqPow_9]
        exact sub_eq_zero.1 e
  obtain ⟨i, hi⟩ := hadj
  refine ⟨i, ?_⟩
  simpa [adjugate_adjugate] using congrArg adjugate hi

theorem analyticAtGtPeriodPair (hE : PrimeZModCondition) (i : Fin 3) {u : Fin 2 → ZMod p}
    (hu : u ≠ 0) : AnalyticAt ℂ (fun z => periodPair_2 i p u (ofComplex z)) (ρ : ℂ) := by
  obtain ⟨β, -, hβ, -⟩ := hE i p u hu
  have hM : (corollariesInProof_2 i p : ℂ) ≠ 0 := by
    simp [corollariesInProof_2, (Fact.out : p.Prime).ne_zero]
  have h := (UpperHalfPlane.mdifferentiable_iff.1 hβ).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds ρ.im_pos)
  have h' := (analyticAt_const (v := (corollariesInProof_2 i p : ℂ)⁻¹)).mul h
  convert h' using 1
  funext z
  simp [hM]

omit [Fact p.Prime] in
theorem periodPairEqZero_2 (u : Fin 2 → ZMod p) : periodPair_2 0 p u ρ = 0 := by
  simp [periodPair_2, periodPairEqZero_3]

noncomputable def derivPeriodPair (u : Fin 2 → ZMod p) : ℂ :=
  deriv (fun z => periodPair_2 0 p u (ofComplex z)) (ρ : ℂ)

theorem valueNeZero_88 (hE : PrimeZModCondition) (hS : PrimeZModCondition_3) (hJImpl : PeriodPairCondition)
    (hR : PrimeZModCondition_4) (hO : AnalyticOrderAtOfComplexCondition) (hp : 3 < p) {u : Fin 2 → ZMod p} (hu : u ≠ 0) :
    derivPeriodPair u ≠ 0 := by
  have hj : modularFormDiscriminant ρ = 0 := by simp [← hJImpl ρ, periodPair_7, periodPairEqZero_3]
  have h3 : analyticOrderAt (fun z => modularFormDiscriminant (ofComplex z)) (ρ : ℂ) = 3 := by simpa [hj] using hO ρ
  have hjaImpl : AnalyticAt ℂ (fun z => modularFormDiscriminant (ofComplex z)) (ρ : ℂ) := by
    by_contra hn
    rw [analyticOrderAt_eq_zero.2 (Or.inl hn)] at h3
    exact absurd h3 (by norm_num)
  have h0 := analyticAtGtPeriodPair hE 0 hu
  have h2 := analyticAtGtPeriodPair hE 2 hu
  have hAnalyticAtEqAnalyticAtConst_2 : AnalyticAt ℂ (fun z => modularFormDiscriminant (ofComplex z) - 1728) (ρ : ℂ) := hjaImpl.sub analyticAt_const
  have hrel : (fun z => periodPair_2 0 p u (ofComplex z)) ^ 3 = (fun z => modularFormDiscriminant (ofComplex z)) *
      (fun z => modularFormDiscriminant (ofComplex z) - 1728) * fun z => periodPair_2 2 p u (ofComplex z) :=
    funext fun z => (hR p u (ofComplex z)).2
  have hordImpl := congrArg (analyticOrderAt · (ρ : ℂ)) hrel
  have e1 : analyticOrderAt (fun z => modularFormDiscriminant (ofComplex z) - 1728) (ρ : ℂ) = 0 :=
    analyticOrderAt_eq_zero.2 (Or.inr (by simp [hj]))
  have e2 : analyticOrderAt (fun z => periodPair_2 2 p u (ofComplex z)) (ρ : ℂ) = 0 :=
    analyticOrderAt_eq_zero.2 (Or.inr (by
      simp [periodPair_2, periodPairNeZero_6, periodPairNeZero, valueNeZero_399 hS hp hu]))
  simp only [analyticOrderAt_pow h0, analyticOrderAt_mul (hjaImpl.mul hAnalyticAtEqAnalyticAtConst_2) h2,
    analyticOrderAt_mul hjaImpl hAnalyticAtEqAnalyticAtConst_2, h3, e1, e2, add_zero] at hordImpl
  intro hd
  have hle : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z => periodPair_2 0 p u (ofComplex z)) (ρ : ℂ) := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h0]
    intro i hi
    interval_cases i
    · simp [periodPairEqZero_2]
    · rw [iteratedDeriv_one]
      exact hd
  have := nsmul_le_nsmul_right hle 3
  rw [hordImpl] at this
  exact absurd this (by decide)

private lemma periodPairEq (u : Fin 2 → ZMod p) : derivPeriodPair (-u) = derivPeriodPair u := by
  simp only [derivPeriodPair, periodPair_2, zModFinCasesEq]

private lemma matrixZModEqPow_10 (hW : PrimeZModCondition_2) (hE : PrimeZModCondition) {u : Fin 2 → ZMod p}
    (hu : u ≠ 0) : derivPeriodPair ((matrixZMod_23 p).adjugate *ᵥ u) = (ρ : ℂ) ^ 2 * derivPeriodPair u := by
  have hfix : -((ρ : ℂ) + 1)⁻¹ = ρ := by rw [← modularGroupEqAdd_6, modularGroupIdentity_15]
  have hinImpl : HasDerivAt (fun z : ℂ => -(z + 1)⁻¹) ((ρ : ℂ) ^ 2) ρ := by
    refine (((hasDerivAt_id (ρ : ℂ)).add_const 1).inv addNeZero_34).neg.congr_deriv ?_
    conv_rhs => rw [← hfix]
    simp [neg_div]
  have hout : HasDerivAt (fun z => periodPair_2 0 p u (ofComplex z)) (derivPeriodPair u)
      (-((ρ : ℂ) + 1)⁻¹) := by
    rw [hfix]
    exact (analyticAtGtPeriodPair hE 0 hu).differentiableAt.hasDerivAt
  have heq : (fun z => periodPair_2 0 p ((matrixZMod_23 p).adjugate *ᵥ u) (ofComplex z)) =ᶠ[𝓝 (ρ : ℂ)]
      (fun z => periodPair_2 0 p u (ofComplex z)) ∘ fun z : ℂ => -(z + 1)⁻¹ := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds ρ.im_pos] with z hz
    have h := hW 0 p (ModularGroup.S * ModularGroup.T) ((matrixZMod_23 p).adjugate *ᵥ u) ⟨z, hz⟩
    rw [zModEqMatrixZMod_2, matrixZModEqU] at h
    rw [ofComplex_apply_of_im_pos hz, ← h, Function.comp_apply,
      show -(z + 1)⁻¹ = _ from (modularGroupEqAdd_6 ⟨z, hz⟩).symm, ofComplex_apply]
  rw [derivPeriodPair, heq.deriv_eq, (hout.comp (ρ : ℂ) hinImpl).deriv, mul_comm]

theorem matrixZModIdentity_19 (hW : PrimeZModCondition_2) (hE : PrimeZModCondition) {k : ℕ}
    {w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hw : ∀ Y, w (-Y) = w Y)
    (matrixZMod_46 : ∀ Y, w (Y * matrixZMod_23 p) = (ρ : ℂ) ^ (2 * k) * w Y) (i : Bool × Fin 3)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) {u : Fin 2 → ZMod p} (hu : u ≠ 0) :
    w Y * derivPeriodPair ((matrixZMod_45 p i).adjugate *ᵥ u) ^ k =
      w (Y * matrixZMod_45 p i) * derivPeriodPair u ^ k := by
  have hpowImpl : ∀ j : ℕ, (matrixZMod_23 p ^ j).adjugate *ᵥ u ≠ 0 ∧
      w Y * derivPeriodPair ((matrixZMod_23 p ^ j).adjugate *ᵥ u) ^ k =
        w (Y * matrixZMod_23 p ^ j) * derivPeriodPair u ^ k := by
    intro j
    induction j with
    | zero => simpa using hu
    | succ j ih =>
      rw [pow_succ, adjugate_mul_distrib, ← mulVec_mulVec, matrixZModEqPow_10 hW hE ih.1,
        ← Matrix.mul_assoc, matrixZMod_46, mul_assoc, ← ih.2]
      exact ⟨matrixZModNeZero_2 ih.1, by ring⟩
  unfold matrixZMod_45
  split_ifs
  · rw [adjugateIdentity_20, neg_mulVec, periodPairEq, Matrix.mul_neg, hw]
    exact (hpowImpl _).2
  · exact (hpowImpl _).2

end Corollaries
