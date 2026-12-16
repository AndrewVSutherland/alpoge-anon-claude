import P.ArithmeticVariants.ExplicitTowerBounds.TowerCondition
import P.SiegelModularVarieties.TangentSpaceHeights.ForallMemUnionOptionIffTranscendental

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.K
open MvPolynomial NumberField Filter
open Arithmetic.V.EffectiveForm (Bounded)

theorem atTopBoundedDegree_2 {σ : Type} (P : MvPolynomial σ ℤ) : ∀ᶠ g in atTop, ∀ g', g ≤ g' → Bounded g' P :=
  (eventually_ge_atTop (P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs)).mono fun _ h _ h' =>
    ⟨((Nat.le_add_right _ _).trans h).trans h', (((Nat.le_add_left _ _).trans h).trans h').trans Nat.lt_two_pow_self.le⟩

theorem mvPolynomialNeBoundedDegree_2 {σ : Type} [Fintype σ] (e : ℕ) : {H : MvPolynomial σ ℤ | H ≠ 0 ∧ Bounded e H}.Finite := by
  classical
  refine Set.Finite.of_injOn (f := fun H (μ : σ → Fin (e + 1)) => H.coeff (Finsupp.equivFunOnFinite.symm fun i => (μ i : ℕ)))
    (t := Set.univ.pi fun _ => Set.Icc (-(2 ^ e : ℕ) : ℤ) (2 ^ e : ℕ)) (fun H h μ _ => ?_) (fun H h H' h' q => ?_)
    (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  · generalize (Finsupp.equivFunOnFinite.symm fun i => (μ i : ℕ)) = s
    have : (H.coeff s).natAbs ≤ 2 ^ e := by
      by_cases hs : s ∈ H.support
      · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hs).trans h.2.2
      · simp [notMem_support_iff.1 hs]
    constructor <;> omega
  · ext s
    by_cases hs : ∀ i, s i ≤ e
    · have a := congrFun q fun i => ⟨s i, Nat.lt_succ_of_le (hs i)⟩
      simpa using a
    · have z : ∀ P : MvPolynomial σ ℤ, P.totalDegree ≤ e → P.coeff s = 0 := fun P d => notMem_support_iff.1 fun m =>
        hs fun i => ((monomial_le_degreeOf i m).trans (degreeOf_le_totalDegree P i)).trans d
      rw [z H h.2.1, z H' h'.2.1]

theorem aevalEqMul {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (x v : ι → F) (k : ι) (c : F) :
    ∑ l, v l * (aeval x (pderiv l (X k : MvPolynomial ι ℤ)) * c) = v k * c := by
  rw [Finset.sum_eq_single k (fun l _ h => by rw [pderiv_X_of_ne h.symm]; simp) (by simp), pderiv_X_self]; simp

theorem intermediateFieldInProof_86 {E : ℕ → ℕ} (h : Arithmetic.PointsImpl.MvPolynomialCardCondition_8 E) : intermediateFieldInProof_16 := by
  intro σ ν _ _ _ _ ρ ε ε0
  classical
  obtain ⟨g, ⟨g1, g2⟩, ⟨continuousLinearMapInProof, subgroupInProof_2⟩, decayLog, liftExistsNatGe⟩ := (((eventually_all.2 fun i => atTopBoundedDegree_2 (ρ i)).and
    (eventually_all.2 fun l : σ ⊕ ν => atTopBoundedDegree_2 (X l))).and (((eventually_all.2 fun l : σ ⊕ ν => atTopBoundedDegree_2 (1 + X l)).and
    (atTopBoundedDegree_2 (σ := σ ⊕ ν) 1)).and ((eventually_ge_atTop (Fintype.card (σ ⊕ ν) + Fintype.card ((σ ⊕ ν) × Fin 3))).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_le_nhds ε0))))).exists
  refine ⟨_, E g * (3 * (E g).factorial), mvPolynomialNeBoundedDegree_2 (E g), fun a => a.1 rfl, fun F _ _ x v hT => ?_⟩
  refine (h g σ ν ((σ ⊕ ν) × Fin 3) ρ (fun k => ![X k.1, 1 + X k.1, if x k.1 = 0 then 1 else 1 + X k.1] k.2)
    (fun k => ![1, 1, if x k.1 = 0 then 1 else X k.1] k.2) decayLog
    (fun i => g1 i _ (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)) ?_ F x v (fun k => primeInProof (x k.1) k.2)
    (fun s k => v s k.1 * fderivIdentity_3 (x k.1) k.2) hT ?_ ?_).imp (fun ⟨H, a, b, c⟩ => ⟨H, ⟨a, b⟩, c⟩) fun a A B A1 B1Impl =>
      (a A B A1 B1Impl).trans (add_le_add (mul_le_mul_of_nonneg_right liftExistsNatGe (Finset.sum_nonneg fun _ _ =>
        Height.zero_le_logHeight₁ _)) (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  · rintro ⟨l, i⟩
    fin_cases i
    · exact ⟨g2 l g le_rfl, subgroupInProof_2 g le_rfl⟩
    · exact ⟨continuousLinearMapInProof l g le_rfl, subgroupInProof_2 g le_rfl⟩
    · change Bounded g (if _ then _ else _) ∧ Bounded g (if _ then _ else _)
      split_ifs
      exacts [⟨subgroupInProof_2 g le_rfl, subgroupInProof_2 g le_rfl⟩, ⟨continuousLinearMapInProof l g le_rfl, g2 l g le_rfl⟩]
  · rintro ⟨l, i⟩
    fin_cases i
    · simp [primeInProof]
    · simp [primeInProof]
    · by_cases z : x l = 0
      · simp [primeInProof, z]
      · simp [primeInProof, z, mul_add, add_comm]
  · rintro s ⟨l, i⟩
    fin_cases i
    · simpa [fderivIdentity_3, -pderiv_X] using (aevalEqMul x (v s) l 1).symm
    · simpa [fderivIdentity_3, -pderiv_X] using (aevalEqMul x (v s) l 1).symm
    · by_cases z : x l = 0
      · simp [fderivIdentity_3, z]
      · refine Eq.trans ?_ ((aevalEqMul x (v s) l (-(x l)⁻¹)).symm.trans (Finset.sum_congr rfl fun k _ => ?_))
        · simp [fderivIdentity_3, z]; field_simp
        · simp [primeInProof, z, -pderiv_X, mul_add]
  · have d1 : (1 : ℝ) ≤ Module.finrank ℚ F := Nat.one_le_cast.2 Module.finrank_pos
    have analyticAtInProof : 0 ≤ Real.log |(discr F : ℝ)| / Module.finrank ℚ F :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (by linarith)
    have f1 : (1 : ℝ) ≤ (E g).factorial := Nat.one_le_cast.2 (Nat.factorial_pos _)
    have h1 := Real.pow_div_factorial_le_exp _ (add_nonneg zero_le_one (Real.log_nonneg d1)) (E g)
    rw [Real.exp_add, Real.exp_log (by linarith), div_le_iff₀ (by linarith)] at h1
    have h2 := mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.le.trans (by norm_num : _ ≤ (3 : ℝ)))
      (show (0 : ℝ) ≤ Module.finrank ℚ F * (E g).factorial by positivity)
    rw [Arithmetic.AllDegreesForm.sizeMvPolynomial, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    change _ + Real.log |(discr F : ℝ)| / Module.finrank ℚ F ≤ _
    nlinarith

theorem intermediateFieldInProof_40 : intermediateFieldInProof_16 :=
  intermediateFieldInProof_86 (Arithmetic.PointsImpl.hcardHv Arithmetic.AllDegreesForm.UniformVojtaSteps.valueNonnegUnfold _ Arithmetic.PointsImpl.towerCondition)

end OptimalSubvarieties.ThetaGaloisOrbits.K
