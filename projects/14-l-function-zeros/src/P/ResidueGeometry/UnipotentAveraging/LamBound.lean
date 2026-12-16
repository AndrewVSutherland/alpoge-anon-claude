module

public import P.ResidueGeometry.ScaleRegimes.SubIffFamCondition
public import P.ResidueGeometry.SplittingSteps.ArithmeticSubIff3
import P.ResidueGeometry.UnipotentAveraging.PrimeFactorsBound
import P.ResidueGeometry.UnipotentAveraging.DistBound
import P.ResidueGeometry.UnipotentAveraging.RankFuncCarrier

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction MatrixTranslateIsSymmPhaseCases

theorem EvalGtNcardCondition.addBound_154 {C₀ : ℕ} {J ε ε' : ℝ} {Θ : Type} [Fintype Θ] [Nonempty Θ] (f₀ : Θ → ℝ) (f : Θ
    → submoduleInProof_12 C₀ J → ℝ)
    {m B₀ B τ : ℝ} (h₀ : ∀ θ, -m ≤ f₀ θ) (h : ∀ θ p, 0 ≤ f θ p) (hB₀ : (𝔼 θ, f₀ θ) ≤ B₀) (hε : 0 <
        ε) (hτ : 0 < τ)
    (hB0 : 0 ≤ B) (hB : EvalGtNcardCondition ε' fun p => (𝔼 θ, f θ p) ≤ B) :
    ∃ θ, f₀ θ ≤ B₀ + τ * B ∧ EvalGtNcardCondition (ε + ε') fun p => f θ p ≤ (B + (B₀ + m) / τ) / ε := by
  classical
  have := Fintype.ofFinite (submoduleInProof_12 C₀ J)
  set good := Finset.univ.filter fun p : submoduleInProof_12 C₀ J => (𝔼 θ, f θ p) ≤ B
  have e₁ : (𝔼 θ, (f₀ θ + m) / τ) ≤ (B₀ + m) / τ := by
    rw [← Finset.expect_div, Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
    gcongr
  have e₂ : (𝔼 θ, (∑ p ∈ good, f θ p) / good.card) ≤ B := by
    rw [← Finset.expect_div, Finset.expect_sum_comm]
    refine div_le_of_le_mul₀ (Nat.cast_nonneg _) hB0 ?_
    rw [mul_comm, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun p hp => (Finset.mem_filter.1 hp).2
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty
    ((Finset.expect_add_distrib ..).trans_le (add_le_add e₁ e₂))
  have u₀ : 0 ≤ (f₀ θ + m) / τ := div_nonneg (by linarith [h₀ θ]) hτ.le
  have v₀ : 0 ≤ (∑ p ∈ good, f θ p) / good.card :=
    div_nonneg (Finset.sum_nonneg fun p _ => h θ p) (Nat.cast_nonneg _)
  refine ⟨θ, ?_, ?_⟩
  · have : (f₀ θ + m) / τ ≤ B + (B₀ + m) / τ := by linarith
    rw [div_le_iff₀ hτ, add_mul, div_mul_cancel₀ _ hτ.ne'] at this
    linarith
  set M := B + (B₀ + m) / τ
  have M₀ : 0 ≤ M := by linarith
  have hvImpl : ∑ p ∈ good, f θ p ≤ M / ε * (ε * good.card) := by
    rw [show M / ε * (ε * good.card) = M * good.card by field_simp]
    rcases (Nat.cast_nonneg (α := ℝ) good.card).eq_or_lt with h₁ | h₁
    · rw [← h₁, Nat.cast_eq_zero.1 h₁.symm |> Finset.card_eq_zero.1]
      simp
    · rw [← div_le_iff₀ h₁]
      linarith
  have card := UltrafilterTendstoAtTopRepData.filterLeM good (f θ) (fun p _ => h θ p) (div_nonneg M₀ hε.le)
    (by positivity) hvImpl
  refine ((EvalGtNcardCondition.imageLeTrans (Q := fun p => p ∈ good → f θ p ≤ M / ε) (good.filter fun p => M / ε < f
      θ p)
    (card.trans ?_) fun p hp hg => not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨hg, hlt⟩)).depGt
        hB).mono
    le_rfl fun p hp => hp.1 (Finset.mem_filter.2 ⟨Finset.mem_univ p, hp.2⟩)
  gcongr
  exact submoduleInProof_12.finrankLeNcard good
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ} (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem distLeMul_33 (a c : ℕ) (ha : 1 ≤ a) : ∀ᶠ s : Sc in subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCondition s n C₀ j) (G : A.M.F), InitCondition d 𝒮 B G (s.erImpl a) (s.lam ^ c) → dist G (projFixedByStabilizer B.Y G) ≤ 3 *
        s.erImpl a := by
  filter_upwards [bLeDist hA h₀ 1, arithmeticSubIff n (C₀ := C₀) (by omega), MatrixPosCardBitsData.hat, valuePos_13 h₀,
      aevalIdentity_9 2 1,
    lamBound 1 c, cBound 1, evalEqDep 4, mulBoundInProof_7 1 a, antitoneStrictBound] with s isOpenMemTarget mulEqCard hat instProperSpaceMatrix hl hJImpl hJ₁ ht tiImpl
        ⟨_, anti, _⟩
    𝒮 j hj B G hG
  have hY := (indepIff.1 (B.valuationIdentity_2 (s.leAddLeftLamIdentityLe _ _ _) (s.leAddLeftLamIdentityLe _ _ _))).2.1
  have submoduleZMod_11 := mulEqCard _ B.Y ((Nat.le_self_pow (by unfold ex; omega) _).trans (Nat.le_add_right _ _)) hY
  have e₁ : s.erImpl a ≤ 1 / 4 := (anti ha).trans (by rw [Sc.erImpl, pow_one, inv_eq_one_div]; gcongr)
  have hR : s.t + 1 ≤ s.lam ^ 1 := by rw [pow_one] at hl ⊢; linarith
  have hB : s.lam ^ c ≤ s.J ^ 3 := by linarith [le_self_pow₀ hJ₁ (show 3 ≠ 0 by norm_num)]
  refine distBound_30 B.Y G fun g hg => ?_
  have keep : moveVar g (lieLeNorm B.Y) = lieLeNorm B.Y := by rw [show moveVar g (lieLeNorm B.Y) = lieLeNorm (moveVar g B.Y) from rfl, hg]
  have L := keep ▸ hG.lift.g (fun p => ((𝒮 p).T.eqvReflSubmoduleMatrix j hj.le).eqv) (hY.1.comp fun x => (x.val :
      ℤ)) g
  obtain ⟨p, ⟨h₁, h₂⟩, h₃⟩ := ((L.depGt hG.lift).depGt (isOpenMemTarget _ _ _ _ (hG.rat.g hA g) hG.rat hR
      hB)).jLeFinrank
    (by linarith) instProperSpaceMatrix
  obtain ⟨E, hE⟩ := hat submoduleZMod_11 p
  linarith [dist_triangle_right (A.reduceFiltration p.1 (g • G)) (A.reduceFiltration p.1 G) ((𝒮 p).evalEqZero_2 ((𝒮 p).T.G j E)), h₁
      E hE,
    h₂ E hE]
omit hA h₀ in
set_option linter.unusedVariables false in
theorem logDetIdentity {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (hq : 2 ≤ q) (hq' : 2 ≤ q') {y G
    z₀ u : A.M.F}
    {ϱ : ℝ≥0} {κ ε m : ℝ} (hy : y.firstMoment = 0) (hG : G.firstMoment = 0) (distInProof_15 : dist y (projFixedByStabilizer B.X y) ≤ κ)
    (evalAlgebraMapInProof_5 : dist G (projFixedByStabilizer B.Y G) ≤ ε) (off : ∃ I, RenamingDisjointCondition I G ∧ coordIndex q B.naturalInProof_3 ∉ I) (hz : dist z₀ (y ⊞₂ ϱ •
        G) ≤ κ)
    (pos : conePairing z₀ (projFixedByStabilizer B.Y G) ≤ conePairing u (projFixedByStabilizer B.Y G)) (hu : |u.firstMoment| ≤ κ) (hκ : κ ≤ 1) (hm : radius y + ϱ *
        radius G + 1 ≤ m) :
    radius (projFixedByStabilizer B.X u) ^ 2 ≤ radius y ^ 2 - (radius z₀ ^ 2 - radius u ^ 2) + ϱ ^ 2 * ε ^ 2 + 20 * κ * m := by
  obtain ⟨-, -, ind⟩ := indepIff.1 (B.valuationIdentity_2 hq hq')
  obtain ⟨I, hI, hSumNeZero⟩ := off
  have infinitePlaceInProof : 0 ≤ κ := (abs_nonneg _).trans hu
  have realInProof_75 : (0 : ℝ) ≤ ϱ := ϱ.2
  have mvPolynomialBound_4 := submoduleMatrixIsClosed (X := A.M.F) B.X
  have ratFunc_6 := submoduleMatrixIsClosed (X := A.M.F) B.Y
  have c₀ := isClosedInProof_2 (X := A.M.F)
  set g := projFixedByStabilizer B.Y G
  have mvPolynomialInl_2 : IsFixedByStabilizer B.Y g := (projIdentity ratFunc_6.1 ratFunc_6.2 G).1
  have subringInProof_22 : conePairing G g = radius g ^ 2 := (projIdentity ratFunc_6.1 ratFunc_6.2 G).2.1
  have hN : IsPolarToInvariants (projFixedByStabilizer B.X y) := matrixCondition_4 A.prod (valueEqZero_100 B.X hy)
  have i₀ : conePairing (projFixedByStabilizer B.X y) g = 0 := by
    simpa using (distIdentity_2 ind hN (x' := 0) (y := 0) (fun p _ => (matrixEqZero_2 p).le)
        (by simpa using hN)
      (submoduleMatrix_11 B.X y) mvPolynomialBound_4.1.zero ratFunc_6.1.zero mvPolynomialInl_2).2.1
  have i₁ : conePairing (projFixedByStabilizer B.X y) G = 0 :=
    matrixEqZero_6 (Finset.disjoint_singleton_left.2 hSumNeZero) hN (projIdentityRenamingZIdentity (dependsOnCoord q B.naturalInProof_3) y) hI
  have split : radius (projFixedByStabilizer B.X u) ^ 2 + radius (projFixedByStabilizer B.Y u) ^ 2 ≤ radius u ^ 2 + radius (polynomialIff u) ^ 2 :=
    starIdentity c₀.1 c₀.2 mvPolynomialBound_4.1 mvPolynomialBound_4.2 ratFunc_6.1 ratFunc_6.2 (fun v hvImpl => by
      change projFixedByStabilizer B.X v ∈ _
      rw [polynomialIffIdentity_4 ind hvImpl]
      exact (projIdentity c₀.1 c₀.2 v).1) u
  have p₀ : radius (polynomialIff u) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (valueNonneg _) ((distBound_16 u).trans hu) 2
  have hValueNonnegIdentity_26 := valueNonneg g
  have d₁ := matrixLeDist g (y ⊞₂ ϱ • G) z₀
  have d₂ := matrixLeDist g (projFixedByStabilizer B.X y) y
  have d₃ := matrixBound g y (ϱ • G)
  rw [matrixIdentity_2, matrixIdentity g G, subringInProof_22] at d₃
  rw [dist_comm] at d₁ d₂
  have low : (ϱ : ℝ) * radius g ^ 2 - 2 * κ * radius g ≤ conePairing u g := by
    linarith [matrixIdentity g z₀, matrixIdentity g (projFixedByStabilizer B.X y), mul_le_mul_of_nonneg_left hz hValueNonnegIdentity_26,
      mul_le_mul_of_nonneg_left distInProof_15 hValueNonnegIdentity_26]
  have sq : (ϱ : ℝ) ^ 2 * radius g ^ 2 - 2 * (2 * κ) * ϱ * radius g ≤ radius (projFixedByStabilizer B.Y u) ^ 2 :=
    powLeProj ratFunc_6.1 ratFunc_6.2 mvPolynomialInl_2 realInProof_75 (by linarith) low
  have distIdentity_47 : (ϱ : ℝ) ^ 2 * radius g ^ 2 = ϱ ^ 2 * radius G ^ 2 - ϱ ^ 2 * dist G g ^ 2 := by
    rw [show radius g ^ 2 = radius G ^ 2 - dist G g ^ 2 from projEqDist ratFunc_6.1 ratFunc_6.2 G]
    ring
  have minAnalyticAt := powEqMatrix y (ϱ • G)
  rw [valuationIdentity_3, matrixIdentity_2] at minAnalyticAt
  have hMatrixEqMul_2 : conePairing y G ≤ κ * radius G := by
    linarith [matrixLeDist G y (projFixedByStabilizer B.X y), matrixIdentity G y, matrixIdentity G (projFixedByStabilizer B.X y),
      mul_le_mul_of_nonneg_left distInProof_15 (valueNonneg G)]
  have finsuppLeN : radius (y ⊞₂ ϱ • G) ≤ radius y + ϱ * radius G := (spanLeCard y _).trans_eq (by rw [valuationIdentity_3])
  have powBoundInProof_46 := pow_le_pow_left₀ (valueNonneg _)
    (show radius z₀ ≤ radius (y ⊞₂ ϱ • G) + κ by linarith [distBound_15 z₀ (y ⊞₂ ϱ • G)]) 2
  have genBound_6 : (ϱ : ℝ) * radius g ≤ ϱ * radius G := mul_le_mul_of_nonneg_left (projBound ratFunc_6.1 ratFunc_6.2 G) realInProof_75
  have m₁ : 1 ≤ m := by linarith [valueNonneg y, mul_nonneg realInProof_75 (valueNonneg G)]
  have t₁ : ϱ * radius G ≤ m := by linarith [valueNonneg y]
  nlinarith [mul_le_mul_of_nonneg_left (genBound_6.trans t₁) infinitePlaceInProof, mul_le_mul_of_nonneg_left t₁ infinitePlaceInProof,
    mul_le_mul_of_nonneg_left (finsuppLeN.trans (show radius y + ϱ * radius G ≤ m by linarith)) infinitePlaceInProof,
        mul_le_mul_of_nonneg_left (hκ.trans m₁) infinitePlaceInProof,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg evalAlgebraMapInProof_5 2) (sq_nonneg (ϱ : ℝ)),
    mul_le_mul_of_nonneg_left hMatrixEqMul_2 (by positivity : (0 : ℝ) ≤ 2 * ϱ), mul_nonneg infinitePlaceInProof
        (zero_le_one.trans m₁)]
omit hA in
private theorem injectiveLeErr : ∀ᶠ s : Sc in subIff_2, ∀ (r : ℕ) (z : Fin (s.boxSubmoduleZMod C₀ + 1) → A.M.F)
    (err : submoduleInProof_12 C₀ s.J → (Fin (2 * r) → Fin (s.boxSubmoduleZMod C₀ + 1)) → ℝ), (r : ℝ) * s.polynomialMvPolynomial 16 ≤ s.lam ^ 4 →
    (∀ i, StepStepConditionCondition (z i) (s.polynomialMvPolynomial 16) (r * s.polynomialMvPolynomial 16)) → (∀ p σ, 0 ≤ err p σ) →
    (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.polynomialMvPolynomial 16 : ℝ) ^ 2) → ∃ σ, Function.Injective (boxSubmoduleZMod_2 ℚ ∘ σ) ∧
      radius (injectiveData A.mass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r z σ 0) ^ 2 -
        (𝔼 i, conePairing (z i) (injectiveData A.mass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r z σ (boxSubmoduleZMod_2 ℚ i))) ≤ 1 ∧
      EvalGtNcardCondition (s.tiImpl 1) fun p => err p σ ≤ 1 ∧ Function.Injective (boxSubmoduleZMod_2 (AlgebraicClosureZMod p.1) ∘ σ) ∧
        ∀ v, boxSubmoduleZMod_2 (AlgebraicClosureZMod p.1) (σ v) ≠ 0 := by
  filter_upwards [mulLeLam_2 h₀, cLeLam 100, antitoneStrictBound] with s sizes hl ⟨_, _, i₀, _⟩ r z err hr
      hz e₀ e₁
  obtain ⟨-, -, factorialBound, prim⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = s.lam⁻¹ := ⟨_, rfl⟩
  have x₀ : 0 < x := hx ▸ inv_pos.2 l₀
  have xl : ∀ k : ℕ, s.lam ^ k * x ^ k = 1 := fun k => by
    rw [hx, ← mul_pow, mul_inv_cancel₀ l₀.ne', one_pow]
  have x₁ : x ≤ 1 / 100 := by rw [hx, inv_eq_one_div]; gcongr
  have polynomialMvPolynomial : (s.polynomialMvPolynomial 16 : ℝ) = x ^ 16 := by rw [hx]; exact lamIdentity_5 l₀.le 16
  have hPowEqBy_658 : (r : ℝ) * x ^ 20 ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hr (pow_nonneg x₀.le 4)
    rw [polynomialMvPolynomial, xl] at this
    linarith [show (r : ℝ) * x ^ 20 = r * x ^ 16 * x ^ 4 by ring]
  have sq₁ : ((r : ℝ) * x ^ 20) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hPowEqBy_658
  have x₂ := pow_le_pow_of_le_one x₀.le (show x ≤ 1 by linarith) (show 2 ≤ 10 by norm_num)
  have hPowLePowOfLeOneIdentity := pow_le_pow_of_le_one x₀.le (show x ≤ 1 by linarith) (show 2 ≤ 12 by norm_num)
  have matrixLog : x ^ 2 ≤ x / 100 := by nlinarith
  have small : (r : ℝ) * (s.polynomialMvPolynomial 16 : ℝ) ^ 2 ≤ x ^ 12 := by
    rw [polynomialMvPolynomial]; nlinarith [pow_pos x₀ 12, show (r : ℝ) * (x ^ 16) ^ 2 = r * x ^ 20 * x ^ 12 by ring]
  have r₁ : (r : ℝ) ≤ r ^ 2 ∧ (r : ℝ) ^ 2 ≤ r ^ 3 := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · simp
    · have : (1 : ℝ) ≤ r := by exact_mod_cast h
      constructor <;> nlinarith
  have hν := cardInProof_37 (ν := boxSubmoduleZMod_2 ℚ) (ι := Fin (s.boxSubmoduleZMod C₀ + 1)) fun i j h =>
    Fin.ext (by simpa [boxSubmoduleZMod_2] using h)
  rw [Fintype.card_fin, Nat.cast_succ] at hν
  have N₀ : (0 : ℝ) < s.boxSubmoduleZMod C₀ + 1 := by positivity
  have germInProof_16 : 0 < s.polynomialMvPolynomial 16 := by rw [← NNReal.coe_pos, polynomialMvPolynomial]; positivity
  have lo := injectiveDataLePow A.mass germInProof_16 hν (by rw [mul_one_div, div_le_one N₀]; exact factorialBound) hz
  have valuationLePow := ExpectSumCommExpectConstTheory.powBoundInProof_139 hν (r := r)
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : (Fin (2 * r) → Fin (s.boxSubmoduleZMod C₀ + 1)) → ℝ, ∀ σ, f₀ σ =
      radius (injectiveData A.mass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r z σ 0) ^ 2 -
        (𝔼 i, conePairing (z i) (injectiveData A.mass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r z σ (boxSubmoduleZMod_2 ℚ i))) +
        injectiveData_2 A.mass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r z σ + ExpectSumCommExpectConstTheory.supportLeLog (boxSubmoduleZMod_2 ℚ) σ := ⟨_, fun _ => rfl⟩
  have hAddIdentity_33 : ∀ σ : Fin (2 * r) → Fin (s.boxSubmoduleZMod C₀ + 1), 0 ≤ ExpectSumCommExpectConstTheory.supportLeLog (boxSubmoduleZMod_2 ℚ) σ := fun σ => by
    unfold ExpectSumCommExpectConstTheory.supportLeLog; split_ifs <;> norm_num
  have hMassIdentity_2 := fun σ => injectiveDataNonneg A.mass (ν := boxSubmoduleZMod_2 ℚ) (ϑ := s.polynomialMvPolynomial 16) (r := r) (z := z) σ
  have low : ∀ σ, -((r : ℝ) * s.polynomialMvPolynomial 16) ^ 2 ≤ f₀ σ := fun σ => by
    have : (𝔼 i, conePairing (z i) (injectiveData A.mass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r z σ (boxSubmoduleZMod_2 ℚ i))) ≤
        ((r : ℝ) * s.polynomialMvPolynomial 16) * ((r : ℝ) * s.polynomialMvPolynomial 16) :=
      Finset.expect_le Finset.univ_nonempty fun i _ => (le_abs_self _).trans ((matrixLeMul _ _).trans
        (mul_le_mul ((hz i).2.filterLeB A.mass).1 (ExpectSumCommExpectConstTheory.injectiveDataLeMul A.mass σ _) (valueNonneg _)
            (by positivity)))
    rw [hf₀]
    nlinarith [sq_nonneg (radius (injectiveData A.mass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r z σ 0)), hMassIdentity_2 σ, hAddIdentity_33 σ]
  have hByIdentity_361 : (𝔼 σ, f₀ σ) ≤ 1 / 8 := by
    simp only [hf₀, Finset.expect_add_distrib] at lo ⊢
    have : 2 * (r : ℝ) ^ 2 * (1 / (s.boxSubmoduleZMod C₀ + 1)) ≤ 1 / 40 := by
      rw [mul_one_div, div_le_iff₀ N₀]; linarith [r₁.2]
    linarith [pow_le_of_le_one x₀.le (show x ≤ 1 by linarith) (show 12 ≠ 0 by norm_num)]
  have mean : EvalGtNcardCondition 0 fun p => (𝔼 σ, (err p σ + 2 * injectiveInProof_38 (boxSubmoduleZMod_2 (AlgebraicClosureZMod p.1)) σ)) ≤ 6 * x ^ 12 :=
    EvalGtNcardCondition.filterCondition le_rfl fun p => by
    have P₀ : (0 : ℝ) < (p.1 : ℕ) := by exact_mod_cast p.1.2.pos
    have hP : 16 * (r : ℝ) ^ 2 ≤ (p.1 : ℕ) * x ^ 12 := by
      have := mul_le_mul_of_nonneg_right (prim p).1 (pow_nonneg x₀.le 52)
      rw [mul_assoc, xl] at this
      refine le_of_mul_le_mul_right ?_ (pow_pos x₀ 40)
      linarith [show (r : ℝ) ^ 2 * x ^ 40 = (r * x ^ 20) ^ 2 by ring]
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    refine add_le_add (e₁ p) (mul_le_mul_of_nonneg_left ((injectiveLePow_2 (ν := boxSubmoduleZMod_2 (AlgebraicClosureZMod p.1))
      (addGt_22 (p.1 : ℕ) p.1.2.pos (by have := (prim p).2; omega)) (2 * r)).trans
      (?_ : _ ≤ x ^ 12 / 2)) zero_le_two) |>.trans (by linarith)
    rw [mul_div_assoc', div_le_div_iff₀ P₀ two_pos]
    push_cast
    linarith [r₁.1]
  obtain ⟨σ, hValuationGt, hσ⟩ := EvalGtNcardCondition.addBound_154 f₀ (fun σ p => err p σ + 2 * injectiveInProof_38 (boxSubmoduleZMod_2 (AlgebraicClosureZMod p.1)) σ) low
    (fun σ p => add_nonneg (e₀ p σ) (mul_nonneg zero_le_two (injectiveNonneg σ))) hByIdentity_361 (i₀ 1)
        (pow_pos l₀ 10)
    (by positivity) mean
  rw [show s.lam ^ 10 * (6 * x ^ 12) = 6 * x ^ 2 by linear_combination (6 * x ^ 2) * xl 10] at hValuationGt
  have good : Function.Injective (boxSubmoduleZMod_2 ℚ ∘ σ) := by
    by_contra h
    have : f₀ σ = 1 := by
      rw [hf₀]; simp [ExpectSumCommExpectConstTheory.injectiveDataEqZero_2 A.mass h, ExpectSumCommExpectConstTheory.injectiveDataEqZero A.mass h, ExpectSumCommExpectConstTheory.supportLeLog, h]
    linarith
  refine ⟨σ, good, by linarith [hf₀ σ, hMassIdentity_2 σ, hAddIdentity_33 σ], hσ.mono (add_zero _).le fun p hp => ?_⟩
  have hp' : err p σ + 2 * injectiveInProof_38 (boxSubmoduleZMod_2 (AlgebraicClosureZMod p.1)) σ ≤ 1 := hp.trans (by
    rw [show s.tiImpl 1 = x by rw [hx]; exact pow_one _, div_le_one x₀, polynomialMvPolynomial,
      div_eq_mul_one_div _ (s.lam ^ 10), show 1 / s.lam ^ 10 = x ^ 10 by
      rw [hx, inv_pow, one_div]]
    nlinarith [mul_le_of_le_one_left (sq_nonneg x) sq₁, show ((r : ℝ) * x ^ 16) ^ 2 * x ^ 10 =
      (r * x ^ 20) ^ 2 * x ^ 2 by ring])
  have := injectiveNonneg (ν := boxSubmoduleZMod_2 (AlgebraicClosureZMod p.1)) σ
  exact ⟨by linarith [e₀ p σ], injectiveNeZero_2 (ν := boxSubmoduleZMod_2 (AlgebraicClosureZMod p.1)) (by linarith [e₀ p σ])⟩
set_option maxHeartbeats 800000 in
theorem lamBound_26 (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (j :
    ℕ), j < n →
    ∀ (B : boxInitCondition s n C₀ j) (G y : A.M.F) (R D ε : ℝ), InitCondition d 𝒮 B G (s.erImpl a) (s.lam ^ c) → MvPolynomialSmallAevalIsLeftData d 𝒮
        B y R D ε →
    R ≤ s.lam ^ 3 → D ≤ s.J → ε ≤ 1 / 2 → radius y ≤ 2 * s.t * s.lam →
    ∃ (y' : A.M.F) (Ψ : ℝ), 0 ≤ Ψ ∧ MvPolynomialSmallAevalIsLeftData d 𝒮 B y' (R + 4 * s.lam * s.t) (D + s.lam ^ C') (ε + s.erImpl
        a') ∧
      radius y' ^ 2 ≤ radius y ^ 2 - Ψ + s.erImpl a' * s.lam ^ 2 ∧ MatrixAlgCondition B y G (s.erImpl a') (3 * √Ψ + 1) := by
  refine ⟨a' + 1, fun c => ?_⟩
  obtain ⟨C₁, label⟩ := dLeLam hA h₀ c
  obtain ⟨C₂, proj⟩ := bLeIsRat (n := n) hA h₀ 16
  refine ⟨C₁ + C₂ + 42 + 1, ?_⟩
  filter_upwards [label, proj, injectiveLeErr h₀, arithmeticSubIff_12 n h₀ a', injectiveBound hA h₀, distLeMul_33 hA h₀
      (a' + 1) c
    (by omega), mulLeLam_2 h₀, evalEqDep 40, aevalIdentity_9 200 1, lamBound 1 (C₁ + C₂ + 42), cBound 4, mulBoundInProof_7 6 a',
    oneLeLam_2 (a' + 1), powBoundInProof_19 40 0 a', antitoneStrictBound] with s label proj nodes loc prodEqCard isOpenMemTarget sizes ht
        hl hJImpl primInProof_2 hti one hE
    ⟨e₀, anti, i₀, antiInProof_2⟩ 𝒮 j hj B G y R D ε hG hy hR hD hε hny
  rw [pow_one] at hl
  have l₀ : 0 < s.lam := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = s.lam⁻¹ := ⟨_, rfl⟩
  have x₀ : 0 < x := hx ▸ inv_pos.2 l₀
  have xl : x * s.lam = 1 := by rw [hx, inv_mul_cancel₀ l₀.ne']
  have idealInProof_2 : ∀ k, s.tiImpl k = x ^ k := fun k => by rw [hx]; rfl
  have x₈ : x ≤ 1 / 8000 := by
    linarith [mul_le_mul_of_nonneg_left (show 8000 ≤ s.lam by linarith) x₀.le]
  have x₁ : ∀ k, k ≠ 0 → x ^ k ≤ x := fun k => pow_le_of_le_one x₀.le (by linarith)
  have x₃ : x ^ 16 ≤ x ^ 2 / 8000 := by
    linarith [pow_le_pow_of_le_one x₀.le (show x ≤ 1 by linarith) (show 3 ≤ 16 by norm_num),
      mul_le_mul_of_nonneg_right x₈ (sq_nonneg x)]
  have matrixLog := mul_le_mul_of_nonneg_left x₈ x₀.le
  have hAddIdentity_237 : 40 * s.erImpl (a' + 1) ≤ s.erImpl a' := by simpa using hE
  have hMulLeMulOfNonnegRightIdentity_55 := mul_le_mul_of_nonneg_right hti l₀.le
  rw [idealInProof_2, pow_one, mul_assoc, xl] at hMulLeMulOfNonnegRightIdentity_55
  have finrankEqSubmodule : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ (by linarith) h
  have lt : 160 ≤ s.lam * s.t := by nlinarith
  have hSubringMembershipIdentity_4 : (hiN s.subringMembership s.lam : ℝ) ≤ 2 * s.lam := arithmeticLeLam l₀.le (by linarith)
  have t₁ : s.tiImpl 1 ≤ 1 / 8000 := by rw [idealInProof_2, pow_one]; exact x₈
  have hErr : s.tiImpl 16 ≤ s.tiImpl 1 := antiInProof_2 (by norm_num)
  have hPrim : s.tiImpl 21 ≤ s.tiImpl 1 := antiInProof_2 (by norm_num)
  obtain ⟨r, z₀, hz⟩ := label y G R D hy.rat hG.rat hR hD
  have hLamEqBy_25 : (r : ℝ) * s.polynomialMvPolynomial 16 ≤ s.lam ^ 4 := by
    have : s.lam ^ 3 * 5 ≤ s.lam ^ 4 := by
      rw [show s.lam ^ 4 = s.lam ^ 3 * s.lam by ring]; gcongr; linarith
    nlinarith [hz.high, one_le_pow₀ (n := 3) (show 1 ≤ s.lam by linarith), finrankEqSubmodule (show 2 ≤ 3
        by norm_num)]
  obtain ⟨b, hb, valuationLtOne⟩ := (hy.shadow.depGt hG.lift).depGt hz.red
  have pick : ∀ p : submoduleInProof_12 C₀ s.J, ∃ (u : (𝒮 p).W.M.F) (e : (Fin (2 * r) → Fin (s.boxSubmoduleZMod C₀ + 1)) → ℝ),
      (∀ σ, 0 ≤ e σ) ∧ (𝔼 σ, e σ) ≤ 5 * r * (s.polynomialMvPolynomial 16 : ℝ) ^ 2 ∧ (p.1.1 ∉ b →
      StepCondition u (R + 2 * s.lam * s.t) ∧ submoduleInProof_7 (𝒮 p).T j (ε * s.lam + s.erImpl a' * s.lam) (locInProof_3 B.X (projFixedByStabilizer
          B.X u)) ∧
        ∀ σ, Function.Injective (boxSubmoduleZMod_2 (AlgebraicClosureZMod p.1) ∘ σ) →
          dist (injectiveData (A.res p.1).mass (boxSubmoduleZMod_2 _) (s.polynomialMvPolynomial 16) r (fun i => B.g (i + 1) • A.reduceFiltration p.1 z₀)
              σ 0)
            ((𝒮 p).evalEqZero_2 u) ≤ √(e σ) + (ε * s.lam + hiN s.subringMembership s.lam * s.erImpl (a' + 1) + 3 * s.tiImpl 16) +
                1) := fun p => by
    by_cases hp : p.1.1 ∈ b
    · exact ⟨0, 0, fun _ => le_rfl,
        by simp only [Pi.zero_apply, Finset.expect_const_zero]; positivity,
        fun h => (h hp).elim⟩
    obtain ⟨⟨⟨yo, sh, coeffIffRange, d⟩, lift⟩, red⟩ := valuationLtOne p hp
    have n₁ := distBound_15 ((𝒮 p).evalEqZero_2 (yo B.X)) (A.reduceFiltration p.1 y)
    rw [((𝒮 p).coneIdentityMatrixIdentityEq _).2, (resIdentity_2 p.1 y).2, dist_comm] at n₁
    obtain ⟨u, e, e₀, e₁, h⟩ := loc p (A.res p.1) (𝒮 p) j hj B yo _ R
      (ε * s.lam + hiN s.subringMembership s.lam * s.erImpl (a' + 1) + 3 * s.tiImpl 16) r _ sh coeffIffRange
      (by nlinarith [mul_le_mul_of_nonneg_right hε l₀.le,
            mul_nonneg (sub_nonneg.2 ht) (mul_nonneg (by linarith : (0 : ℝ) ≤ s.t) l₀.le)])
      hz.low hLamEqBy_25 ((stepConditionRes p.1).2 hz.cellInProof) fun E hE => by
        rw [LamDenseIsDenseLamData.coneIdentityMatrixEq, LamDenseIsDenseLamData.isometryDistEqEq]
        have box := distBound (A.reduceFiltration p.1 y) (hiN s.subringMembership s.lam • A.reduceFiltration p.1 G) ((𝒮 p).evalEqZero_2 (yo B.X))
          (hiN s.subringMembership s.lam • (𝒮 p).evalEqZero_2 ((𝒮 p).T.G j E))
        rw [RadialMetricAction.distIdentity] at box
        exact ((dist_triangle _ _ _).trans (add_le_add red (box.trans (add_le_add d
          (mul_le_mul_of_nonneg_left (lift E hE) (NNReal.coe_nonneg _)))))).trans_eq (by ring)
    exact ⟨u, e, e₀, e₁, fun _ => h⟩
  choose u err realInProof_104 e₁' sh using pick
  obtain ⟨σ, inj, Q₁, good⟩ := nodes r (fun i => B.g (i + 1) • z₀) err hLamEqBy_25 (fun i => (stepCondition_3
      _).2 hz.cellInProof)
    realInProof_104 e₁'
  have hC₁ := finrankEqSubmodule (show C₁ ≤ C₁ + C₂ + 42 by omega)
  have h₄₂ := finrankEqSubmodule (show 42 ≤ C₁ + C₂ + 42 by omega)
  obtain ⟨fin, hFinFib_2, fib⟩ := prodEqCard r z₀ (fun i => B.g (i + 1)) σ hz.fin hz.cellInProof hLamEqBy_25
      (by nlinarith [hz.ht]) inj
  have germInProof_16 : 0 < s.polynomialMvPolynomial 16 := by rw [← NNReal.coe_pos, lamIdentity_5 l₀.le]; exact i₀ 16
  have spanUniv_33 := injectiveDataIdentity A.mass (z := fun i : Fin (s.boxSubmoduleZMod C₀ + 1) => B.g (i + 1) • z₀) germInProof_16 inj z₀
      hz.cellInProof
    (fun i a => by
      have e := congrArg L2Filtration.firstMoment (stepIdentity_22 (B.g (i + 1)) z₀ a)
      rwa [GaussianGeometry.arithmeticActionLeftMulMatrix (y := L2Filtration.ofLatticeElement (z₀.step a)), GaussianGeometry.subgroupEquivMatrixEq, L2Filtration.matrixIdentityEq,
          L2Filtration.matrixIdentityEq] at e) 0
  have hpos := matrixBound_38 A.mass (z := fun i : Fin (s.boxSubmoduleZMod C₀ + 1) => B.g (i + 1) • z₀) germInProof_16 inj z₀ (projFixedByStabilizer
      B.Y G)
    hz.cellInProof (fun i a => by conv_lhs => rw [stepIdentity_22, ← submoduleMatrix_11 B.Y G _ (B.mvPolynomialInl_2 (i + 1)), matrixIdentity_11]) 0
  have hvImpl := IsRat.isMaximalIffAlgebraMap hA fin (stepConditionInjectiveData A.mass σ 0)
  have hMeanEqIdentity := injectiveDataMass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r (fun i : Fin (s.boxSubmoduleZMod C₀ + 1) => B.g (i + 1)) z₀ σ
  dsimp only at hMeanEqIdentity
  set ξ := injectiveData A.mass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r (fun i : Fin (s.boxSubmoduleZMod C₀ + 1) => B.g (i + 1) • z₀) σ
  have m₀ : |(ξ 0).firstMoment| ≤ 2 * s.tiImpl 16 := by rw [spanUniv_33]; exact hz.mean
  have nu : radius (ξ 0) ≤ s.lam ^ 4 := (ExpectSumCommExpectConstTheory.injectiveDataLeMul A.mass σ 0).trans hLamEqBy_25
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = 𝔼 i : Fin (s.boxSubmoduleZMod C₀ + 1), dist (B.g (i + 1) • z₀) (ξ (boxSubmoduleZMod_2 ℚ i)) ^ 2 :=
      ⟨_, rfl⟩
  obtain ⟨w, hw, hValuationIdentity_7, hwP⟩ := proj 𝒮 B.X _ _ _ u
    (indepIff.1 (B.valuationIdentity_2 (s.leAddLeftLamIdentityLe _ _ _) (s.leAddLeftLamIdentityLe _ _ _))).1.1 hvImpl (by
      have : s.lam ^ 4 * 2 ≤ s.lam ^ 5 := by
        rw [show s.lam ^ 5 = s.lam ^ 4 * s.lam by ring]; gcongr; linarith
      linarith [finrankEqSubmodule (show 5 ≤ 16 by norm_num), one_le_pow₀ (n := 4) (show 1 ≤ s.lam by linarith)])
    (by nlinarith [hz.ht])
  refine ⟨w, Ψ, hΨ ▸ Finset.expect_nonneg fun i _ => sq_nonneg _, ⟨hw.mono (by linarith [hz.high])
      ?_,
    (IsCompleteCAT0.distBound_14 ((submoduleMatrixIsClosed B.X).1.projIdentitySmul (submoduleMatrixIsClosed B.X).2) w (submoduleMatrix_11 B.X _)).trans
      (hValuationIdentity_7.trans (antiInProof_2 (by norm_num))), ?_⟩, ?_, ?_⟩
  · linarith [hz.ht, finrankEqSubmodule (show C₂ ≤ C₁ + C₂ + 42 by omega), pow_succ s.lam (C₁ + C₂ + 42),
      mul_le_mul_of_nonneg_left (show 3 ≤ s.lam by linarith) (pow_nonneg l₀.le (C₁ + C₂ + 42))]
  · refine ((EvalGtNcardCondition.depGt ⟨b, hb, sh⟩ hwP).depGt (good.depGt fib)).mono (by linarith [e₀ a']) fun p hp => ?_
    obtain ⟨⟨⟨coeffIffRange, existsUnivIdentityConvLhs, isOpenMemTarget⟩, hw'⟩, ⟨hHw_2, hHw, nz⟩, hHw_3⟩ := hp
    have toPArithmeticAction : locInProof_3 B.X (projFixedByStabilizer B.X (u p)) B.X = projFixedByStabilizer B.X (u p) := by
      unfold locInProof_3
      split_ifs with h
      exacts [submoduleMatrix_11 B.X (u p) _ h.choose_spec, rfl]
    refine ⟨locInProof_3 B.X (projFixedByStabilizer B.X (u p)), by rw [add_mul]; exact existsUnivIdentityConvLhs,
      by rw [toPArithmeticAction]; exact (StepCondition.projSubmoduleMatrix B.X coeffIffRange).mono (by nlinarith), ?_⟩
    rw [toPArithmeticAction]
    have d₂ := hHw_3 hHw 0 fun v h => nz v (by rw [← h, Nat.cast_zero])
    simp only [Nat.cast_zero] at d₂
    have := (dist_triangle4 _ _ _ _).trans (add_le_add_three ((distBound_3 p.1 (ξ 0).shiftByNegFirstMoment (ξ 0)).trans
      ((distIdentity_7 _).trans_le m₀)) d₂ (isOpenMemTarget σ hHw))
    linarith [Real.sqrt_le_one.mpr hHw_2, mul_le_mul_of_nonneg_right hSubringMembershipIdentity_4 (e₀ (a' + 1)).le,
      mul_le_mul_of_nonneg_left hAddIdentity_237 l₀.le]
  ·
    have realInProof_41 := (hG.rat.range.filterLeB A.mass).1
    have contDiffAtIdentity := logDetIdentity B (s.leAddLeftLamIdentityLe _ _ _) (s.leAddLeftLamIdentityLe _ _ _) hy.rat.mean hG.rat.mean hy.hDistBound_3
      (isOpenMemTarget 𝒮 j hj B G hG) hG.off (hz.isOpenMemTarget.trans (by rw [idealInProof_2, idealInProof_2]; linarith [sq_nonneg x])) hpos
      (by rw [spanUniv_33, idealInProof_2]; exact hz.mean.trans (by rw [idealInProof_2]; linarith [sq_nonneg x]))
          (by rw [idealInProof_2]; linarith) le_rfl
    have hMetricIdentity_4 : radius w ≤ radius (projFixedByStabilizer B.X (ξ 0)) + 3 * s.tiImpl 16 := by
      linarith [distBound_15 w (projFixedByStabilizer B.X (ξ 0)), dist_triangle w (projFixedByStabilizer B.X (ξ 0).shiftByNegFirstMoment) (projFixedByStabilizer B.X (ξ
          0)),
        (distBound_34 B.X (ξ 0).shiftByNegFirstMoment (ξ 0)).trans_eq (distIdentity_7 (ξ 0))]
    have toExtInProof : radius (projFixedByStabilizer B.X (ξ 0)) ≤ s.lam ^ 4 := (projBound (submoduleMatrixIsClosed B.X).1 (submoduleMatrixIsClosed B.X).2
        _).trans nu
    have T₁ := mul_le_mul (pow_le_pow_left₀ (NNReal.coe_nonneg _) hSubringMembershipIdentity_4 2)
      (show (3 * s.erImpl (a' + 1)) ^ 2 ≤ s.erImpl (a' + 1) / 4 by
        nlinarith [e₀ (a' + 1), anti (Nat.zero_le a'), show s.erImpl 0 = 1 from pow_zero _]) (sq_nonneg
            _) (by positivity)
    have m₁ : radius y + hiN s.subringMembership s.lam * radius G + 1 ≤ 4 * s.t * s.lam + 2 * s.lam + 1 := by
      linarith [mul_le_mul hSubringMembershipIdentity_4 realInProof_41 (valueNonneg G) (by linarith : (0 : ℝ) ≤ 2 * s.lam)]
    have T₂ : 20 * s.tiImpl 2 * (radius y + hiN s.subringMembership s.lam * radius G + 1) ≤ 1 := by
      rw [idealInProof_2]
      have e : x ^ 2 * (4 * s.t * s.lam + 2 * s.lam + 1) = 4 * (x * s.t) + 2 * x + x ^ 2 := by
        linear_combination (4 * s.t * x + 2 * x) * xl
      linarith [mul_le_mul_of_nonneg_left m₁ (sq_nonneg x), mul_le_mul_of_nonneg_left hl x₀.le]
    have T₃ : s.tiImpl 16 * radius (projFixedByStabilizer B.X (ξ 0)) ≤ 1 / 6 := by
      have := mul_le_mul_of_nonneg_left toExtInProof (pow_nonneg x₀.le 16)
      rw [show x ^ 16 * s.lam ^ 4 = x ^ 12 * (x * s.lam) ^ 4 by ring, xl, one_pow, mul_one, ← idealInProof_2]
          at this
      linarith [x₁ 12 (by norm_num)]
    have hMulLeMulIdentity_3 := mul_le_mul one (show 1 ≤ s.lam by linarith) zero_le_one (by linarith)
    have hPowEqPowLeOne_9 : s.tiImpl 16 ^ 2 ≤ 1 := pow_le_one₀ (by rw [idealInProof_2]; positivity) (by linarith)
    linarith [pow_le_pow_left₀ (valueNonneg _) hMetricIdentity_4 2, mul_le_mul_of_nonneg_right hAddIdentity_237 (sq_nonneg
        s.lam),
      show Ψ ≤ radius z₀ ^ 2 - radius (ξ 0) ^ 2 + 2 by rw [hΨ, hMeanEqIdentity]; linarith [Q₁]]
  · refine (hz.red.depGt (good.depGt fib)).mono (by linarith [e₀ a']) fun p hp => ?_
    obtain ⟨red, ⟨-, hHw, -⟩, hHw_3⟩ := hp
    obtain ⟨logLeFinrank, -, -, prim⟩ := sizes r hLamEqBy_25
    have := distBound_56 p.1 (k := 2 * r) ((Nat.cast_le (α := ℝ)).1 (by
      push_cast; linarith [(prim p).1, finrankEqSubmodule (show 20 ≤ 52 by norm_num)])) (prim p).2 B.g_add z₀ ξ _
      (boxSubmoduleZMod_2 (AlgebraicClosureZMod p.1) ∘ σ) (hHw_3 hHw)
    rw [← hΨ] at this
    refine (dist_triangle4 _ (B.g p.1 • A.reduceFiltration p.1 z₀) (A.reduceFiltration p.1 z₀) _).trans ?_
    rw [_root_.dist_smul, dist_comm _ (A.reduceFiltration p.1 z₀)]
    linarith
end ArithmeticProofFramework.ResidueGeometry
