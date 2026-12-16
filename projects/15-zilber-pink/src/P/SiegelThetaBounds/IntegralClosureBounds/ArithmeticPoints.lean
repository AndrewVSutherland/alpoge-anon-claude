import P.SiegelModularVarieties.TangentSpaceHeights.IdealValuationSubringCondition
import P.SiegelModularVarieties.PureShimuraAssembly.IntermediateField
import P.SiegelThetaBounds.IntegralClosureBounds.WithReducibleRepeat
import P.SiegelThetaBounds.IntegralClosureBounds.IsIntegralElemSuccMul
import P.SiegelThetaBounds.IntegralClosureBounds.BinaryPolynomial

set_option autoImplicit false

noncomputable section
namespace MixedSiegelBounds.G
open MvPolynomial NumberField SiegelModularVarieties SiegelOptimalBounds SiegelOptimalBounds.G OptimalSubvarieties.ThetaGaloisOrbits.K
open Arithmetic.V.EffectiveForm (Bounded)

theorem powBoundInProof_179 (p1 : IntegralClosureBounds.colIdentityMemValuationSubring) {σ : Type} [Fintype σ] {P : MvPolynomial σ ℤ} {D B Z s : ℕ} (h : IntegralClosureBounds.submoduleInProof_10 P D B)
    (hZImpl : Fintype.card σ ≤ Z) (h1 : D ≤ s) (h2 : (D + 1) ^ Z * B ≤ 2 ^ s) : Bounded s P := by
  classical
  obtain ⟨d, c⟩ := p1 σ P D B h
  have k : P.support.card ≤ (Fintype.piFinset fun _ : σ => Finset.range (D + 1)).card :=
    Finset.card_le_card_of_injOn (fun m => ⇑m) (fun m hm => Fintype.mem_piFinset.2 fun i => Finset.mem_range.2
      (Nat.lt_succ_of_le (((monomial_le_degreeOf i hm).trans (degreeOf_le_totalDegree P i)).trans d)))
      fun _ _ _ _ e => DFunLike.coe_injective e
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ] at k
  refine ⟨d.trans h1, (Finset.sum_le_card_nsmul _ _ B fun m _ => ?_).trans ((Nat.mul_le_mul_right B
    (k.trans (Nat.pow_le_pow_right D.succ_pos hZImpl))).trans h2)⟩
  have : |P.coeff m| ≤ B := by exact_mod_cast c m
  rw [Int.abs_eq_natAbs] at this
  exact_mod_cast this

theorem leMulOfPosRight (p1 : IntegralClosureBounds.colIdentityMemValuationSubring) {E₀ G : ℕ → ℕ} (h : Arithmetic.PointsImpl.MvPolynomialCardCondition_8 E₀)
    (hG : ∀ Z, ContainsSpecialLinearImpl Z → E₀ (4 * Z) * (3 * (E₀ (4 * Z)).factorial) ≤ G Z) : H.MvPolynomialContainsSpecialLinear_2 G := by
  intro σ ν _ _ _ _ ρ Z hZImpl hc hρ F _ _ x v hT hI A B A1 B1Impl
  classical
  have b2Impl := hG Z hZImpl
  have SubalgebraAddBoundMatrixIdentityData : 65536 ≤ Z := hZImpl
  obtain ⟨g, hg⟩ : ∃ g, g = 4 * Z := ⟨_, rfl⟩
  rw [← hg] at b2Impl
  have b1Impl : E₀ g ≤ G Z := (Nat.le_mul_of_pos_right _ (by positivity)).trans b2Impl
  have smImpl : ∀ P : MvPolynomial (σ ⊕ ν) ℤ, IntegralClosureBounds.submoduleInProof_10 P 1 (2 : ℕ) → Bounded g P := fun P hP => powBoundInProof_179 p1 hP hc (by omega) (by
    rw [← pow_succ]; exact Nat.pow_le_pow_right two_pos (by omega))
  have g2 : ∀ l, Bounded g (X l : MvPolynomial (σ ⊕ ν) ℤ) := fun l => smImpl _ fun t r h1 h2 => by
    rw [aeval_X, pow_one]; push_cast; linarith [h2 l]
  have continuousLinearMapInProof : ∀ l, Bounded g (1 + X l : MvPolynomial (σ ⊕ ν) ℤ) := fun l => smImpl _ fun t r h1 h2 => by
    rw [map_add, map_one, aeval_X, pow_one]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]; push_cast; linarith [h2 l]
  have subgroupInProof_2 : Bounded g (1 : MvPolynomial (σ ⊕ ν) ℤ) := smImpl _ fun t r h1 h2 => by
    rw [map_one, norm_one, pow_one]; push_cast; linarith
  have g0Impl : Z * Z + Z ≤ 2 ^ 2 ^ g := by
    have h1 := idealLeValuationBound hZImpl
    have h2 := Z.lt_two_pow_self
    have h3 : 2 ^ (Z + 1) ≤ 2 ^ 2 ^ g := Nat.pow_le_pow_right two_pos (le_trans (by omega) g.lt_two_pow_self.le)
    rw [pow_succ] at h3
    omega
  have g1 : ∀ i, Bounded (2 ^ 2 ^ g) (ρ i) := fun i => powBoundInProof_179 p1 (D := Z) (B := 2 ^ Z) (by exact_mod_cast hρ i) hc
    ((Nat.le_add_left _ _).trans g0Impl) ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Z.lt_two_pow_self Z)).trans (by
      rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right two_pos g0Impl))
  have liftExistsNatGe : (1 / (g + 1) : ℝ) * ∑ l, Height.logHeight₁ (x l) ≤ (∑ l, Height.logHeight₁ (x l)) / Z := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _)
      (Nat.cast_pos.2 (by omega)) (by exact_mod_cast (by omega : Z ≤ g + 1))
  refine (h g σ ν ((σ ⊕ ν) × Fin 3) ρ (fun k => ![X k.1, 1 + X k.1, if x k.1 = 0 then 1 else 1 + X k.1] k.2)
    (fun k => ![1, 1, if x k.1 = 0 then 1 else X k.1] k.2) (by rw [Fintype.card_prod, Fintype.card_fin]; omega)
    g1 ?_ F x v (fun k => primeInProof (x k.1) k.2) (fun s k => v s k.1 * fderivIdentity_3 (x k.1) k.2) hT ?_ ?_).elim
    (fun ⟨H, a, b, c⟩ => (a (hI H ((N.submoduleInProof_346 b).mono b1Impl (pow_le_pow_right₀ one_le_two b1Impl)) c)).elim) fun a =>
      (a A B A1 B1Impl).trans (add_le_add liftExistsNatGe (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  · rintro ⟨l, i⟩
    fin_cases i
    · exact ⟨g2 l, subgroupInProof_2⟩
    · exact ⟨continuousLinearMapInProof l, subgroupInProof_2⟩
    · change Bounded g (if _ then _ else _) ∧ Bounded g (if _ then _ else _)
      split_ifs
      exacts [⟨subgroupInProof_2, subgroupInProof_2⟩, ⟨continuousLinearMapInProof l, g2 l⟩]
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
    have f1 : (1 : ℝ) ≤ (E₀ g).factorial := Nat.one_le_cast.2 (Nat.factorial_pos _)
    have h1 := Real.pow_div_factorial_le_exp _ (add_nonneg zero_le_one (Real.log_nonneg d1)) (E₀ g)
    rw [Real.exp_add, Real.exp_log (by linarith), div_le_iff₀ (by linarith)] at h1
    have h2 := mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.le.trans (by norm_num : _ ≤ (3 : ℝ)))
      (show (0 : ℝ) ≤ Module.finrank ℚ F * (E₀ g).factorial by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b2Impl) (by linarith))
    push_cast
    rw [Arithmetic.AllDegreesForm.sizeMvPolynomial, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    change _ + Real.log |(discr F : ℝ)| / Module.finrank ℚ F ≤ _
    nlinarith

theorem arithmeticPoints_7 (p1 : IntegralClosureBounds.colIdentityMemValuationSubring) : H.MvPolynomialContainsSpecialLinear_2 (iteratedTower 40) :=
  leMulOfPosRight p1 (Arithmetic.PointsImpl.hcardHv Arithmetic.AllDegreesForm.UniformVojtaSteps.valueNonnegUnfold _ Arithmetic.PointsImpl.towerCondition) fun Z hZImpl => by
    have e : ∀ x, AbcStatement.tower 3 x = 2 ^ 2 ^ 2 ^ x := fun _ => rfl
    have hn := le_refl Z
    refine (?_ : Le 40 Z _) hZImpl
    beta_reduce
    rw [e]
    repeat' first | exact Le.subInProof_2 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.primrecGtFactorial | apply Le.max | apply Le.intermediateFieldGt | apply lamDivLeSelf) | exact Le.ackBound

end MixedSiegelBounds.G
