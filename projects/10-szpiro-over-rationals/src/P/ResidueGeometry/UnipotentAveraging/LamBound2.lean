module
public import P.ResidueGeometry.ScaleRegimes.SubIffFamCondition
public import P.ResidueGeometry.SplittingSteps.ArithmeticSubIff3
import P.ResidueGeometry.UnipotentAveraging.PrimeFactorsBound
import P.ResidueGeometry.UnipotentAveraging.DistBound
import P.ResidueGeometry.UnipotentAveraging.RankFuncCarrier
public import P.ResidueGeometry.ScaleRegimes.SitesLam
public import P.ResidueGeometry.ResidueFamilies.SubmoduleMatrixLeLam
public import P.ResidueGeometry.SplittingSteps.ArithmeticSubIff
public import P.ResidueGeometry.ResidueFamilies.SumLeData
public import P.ResidueGeometry.UnipotentAveraging.InjectiveBound
public import P.ResidueGeometry.UnipotentAveraging.MulLeLam2
public import P.ResidueGeometry.ScaleRegimes.AddNeLog
public import P.ResidueGeometry.UnipotentAveraging.LamBound

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
variable [Arithmetic.AbsoluteValueCastCondition.subringInProof]
open RadialMetricAction MatrixTranslateIsSymmPhaseCases
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ} (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.Arithmetic.AbsoluteValueCastCondition.distLeMul_33 (a c : ℕ) (ha : 1 ≤ a)
    [Arithmetic.AbsoluteValueCastCondition.Bd (n : ℝ)] [Arithmetic.AbsoluteValueCastCondition.Bd (C : ℝ)] (hAddLeArithmetic_2 : a + 1 ≤ Arithmetic.AbsoluteValueCastCondition.subringInProof.al) (hAddLeArithmetic : c + 1 ≤ Arithmetic.AbsoluteValueCastCondition.subringInProof.be) : ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCondition s n C₀ j) (G : A.M.F), InitCondition d 𝒮 B G (s.erImpl a) (s.lam ^ c) → dist G (projFixedByStabilizer B.Y G) ≤ 3 * s.erImpl a := by
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.bLeDist hA h₀ 1 (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.arithmeticSubIff n (le_trans (by norm_num) h₀),
    Arithmetic.AbsoluteValueCastCondition.arithmeticSubIff_6,
    Arithmetic.AbsoluteValueCastCondition.valuePos_13 h₀,
    Arithmetic.AbsoluteValueCastCondition.mulBoundInProof_7 1 a (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.antitoneStrictBound,
    Arithmetic.AbsoluteValueCastCondition.evalEqDep 4 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)),
    Arithmetic.AbsoluteValueCastCondition.aevalIdentity_9 2 1 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.lamBound 1 c (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.cBound 1 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num))] with s hd mulEqCard hat hP tiImpl erImpl ht hl hJImpl hJ₁ 𝒮 j hj B G hG
  clear hAddLeArithmetic_2 hAddLeArithmetic
  have size : s.algebraMapIdentity n C₀ ≤ s.logHeightLeFinrank_2 n C₀ (ex n j) := (Nat.le_self_pow (by unfold ex; omega) _).trans (Nat.le_add_right _ _)
  have valuationIdentity_2 : IsUniformLocal B.Y := (indepIff.1 (B.valuationIdentity_2 (s.leAddLeftLamIdentityLe ..) (s.leAddLeftLamIdentityLe ..))).2.1
  have hSizeIdentity_7 := mulEqCard _ B.Y size valuationIdentity_2
  refine distBound_30 B.Y G fun g hg => ?_
  have lift := hG.lift.g (fun p => ((𝒮 p).T.eqvReflSubmoduleMatrix j hj.le).eqv) hSizeIdentity_7.1 g
  rw [show moveVar g (lieLeNorm B.Y) = lieLeNorm (moveVar g B.Y) from rfl, hg] at lift
  have read := hd (g • G) G _ _ (hG.rat.g hA g) hG.rat (by linarith)
    (by linarith [le_self_pow₀ hJ₁ (by norm_num : 3 ≠ 0)])
  have xLeAdd_2 : s.erImpl a ≤ 1 / 4 := (erImpl.2.1 ha).trans (by rw [Sc.erImpl, pow_one, one_div]; gcongr)
  obtain ⟨p, ⟨h₁, h₂⟩, h₃⟩ := ((lift.depGt hG.lift).depGt read).jLeFinrank (by linarith) hP
  obtain ⟨E, hE⟩ := hat hSizeIdentity_7 p
  linarith [h₁ E hE, h₂ E hE, dist_triangle_right (A.reduceFiltration p.1 (g • G)) (A.reduceFiltration p.1 G) ((𝒮 p).evalEqZero_2 ((𝒮 p).T.G j E))]
omit hA in
private theorem _root_.Arithmetic.AbsoluteValueCastCondition.injectiveLeErr
    [Arithmetic.AbsoluteValueCastCondition.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ (r : ℕ) (z : Fin (s.boxSubmoduleZMod C₀ + 1) → A.M.F)
    (err : submoduleInProof_12 C₀ s.J → (Fin (2 * r) → Fin (s.boxSubmoduleZMod C₀ + 1)) → ℝ), (r : ℝ) * s.polynomialMvPolynomial 16 ≤ s.lam ^ 4 →
    (∀ i, StepStepConditionCondition (z i) (s.polynomialMvPolynomial 16) (r * s.polynomialMvPolynomial 16)) → (∀ p σ, 0 ≤ err p σ) →
    (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.polynomialMvPolynomial 16 : ℝ) ^ 2) → ∃ σ, Function.Injective (boxSubmoduleZMod_2 ℚ ∘ σ) ∧
      radius (injectiveData A.mass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r z σ 0) ^ 2 -
        (𝔼 i, conePairing (z i) (injectiveData A.mass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r z σ (boxSubmoduleZMod_2 ℚ i))) ≤ 1 ∧
      EvalGtNcardCondition (s.tiImpl 1) fun p => err p σ ≤ 1 ∧ Function.Injective (boxSubmoduleZMod_2 (AlgebraicClosureZMod p.1) ∘ σ) ∧
        ∀ v, boxSubmoduleZMod_2 (AlgebraicClosureZMod p.1) (σ v) ≠ 0 := by
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.mulLeLam_4 h₀,
    Arithmetic.AbsoluteValueCastCondition.cLeLam 11 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)),
    Arithmetic.AbsoluteValueCastCondition.valuePos_13 h₀,
    Arithmetic.AbsoluteValueCastCondition.antitoneStrictBound] with s sizes hl hP anti r z err hr hz e₀ e₁
  obtain ⟨count, -, many, prime⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have pos : 0 < s.polynomialMvPolynomial 16 := by rw [← NNReal.coe_pos, lamIdentity_5 l₀.le]; exact anti.2.2.1 16
  have inj : Function.Injective (boxSubmoduleZMod_2 ℚ : Fin (s.boxSubmoduleZMod C₀ + 1) → ℚ) := fun i i' e =>
    Fin.ext (Nat.succ_injective (Nat.cast_injective e))
  have cellInProof : 5 * r * (s.polynomialMvPolynomial 16 : ℝ) ^ 2 ≤ 5 * s.tiImpl 12 :=
    calc 5 * r * (s.polynomialMvPolynomial 16 : ℝ) ^ 2 = 5 * (s.polynomialMvPolynomial 16 * (r * s.polynomialMvPolynomial 16)) := by ring
      _ ≤ 5 * (s.polynomialMvPolynomial 16 * s.lam ^ 4) := by gcongr
      _ = 5 * s.tiImpl 12 := by rw [lamIdentity_5 l₀.le, lamIdentity_8 l₀ 12 4]
  have elimNeZero := (injectiveDataLePow A.mass pos (cardInProof_37 inj) (by
    rw [Fintype.card_fin, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast many) hz).trans cellInProof
  have low : ∀ σ, -s.lam ^ 8 ≤ radius (injectiveData A.mass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r z σ 0) ^ 2 -
      (𝔼 i, conePairing (z i) (injectiveData A.mass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r z σ (boxSubmoduleZMod_2 ℚ i))) +
      injectiveData_2 A.mass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r z σ := fun σ => by
    have : (𝔼 i, conePairing (z i) (injectiveData A.mass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r z σ (boxSubmoduleZMod_2 ℚ i))) ≤ s.lam ^ 4 * s.lam ^ 4 :=
      Finset.expect_le Finset.univ_nonempty fun i _ => ((le_abs_self _).trans (matrixLeMul _ _)).trans
        (mul_le_mul (((hz i).2.filterLeB A.mass).1.trans hr) (((stepConditionInjectiveData A.mass σ _).filterLeB A.mass).1.trans hr)
          (valueNonneg _) (by positivity))
    linarith [injectiveDataNonneg A.mass (ν := boxSubmoduleZMod_2 ℚ) (ϑ := s.polynomialMvPolynomial 16) (z := z) σ,
      sq_nonneg (radius (injectiveData A.mass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r z σ 0))]
  have mean : ∀ p : submoduleInProof_12 C₀ s.J, (𝔼 σ, (err p σ + 2 * injectiveInProof_38 (boxSubmoduleZMod_2 (AlgebraicClosureZMod p.1)) σ)) ≤ 6 * s.tiImpl 12 := fun p => by
    have p₀ : (0 : ℝ) < (p.1 : ℕ) := Nat.cast_pos.2 p.1.2.pos
    have hInjectiveIdentity_25 : (𝔼 σ : Fin (2 * r) → Fin (s.boxSubmoduleZMod C₀ + 1), injectiveInProof_38 (boxSubmoduleZMod_2 (AlgebraicClosureZMod p.1)) σ) ≤ _ :=
      injectiveLePow_2 (addGt_22 (K := AlgebraicClosureZMod p.1) p.1 p.1.2.pos (by have := (prime p).2; omega)) (2 * r)
    have nodes : (((2 * r : ℕ) : ℝ) ^ 2 / 2 + (2 * r : ℕ)) * (2 / (p.1 : ℕ)) ≤ s.tiImpl 12 / 2 := by
      have h₁ : (r : ℝ) ^ 2 ≤ s.lam ^ 40 := (pow_le_pow_left₀ r.cast_nonneg count 2).trans_eq (by ring)
      have h₂ : (r : ℝ) ≤ s.lam ^ 40 := count.trans (pow_le_pow_right₀ l₁ (by norm_num))
      have h₃ : s.tiImpl 12 * s.lam ^ 52 = s.lam ^ 40 := by unfold Sc.tiImpl; field_simp
      have h₄ := mul_le_mul_of_nonneg_left (prime p).1 (anti.2.2.1 12).le
      rw [← mul_div_assoc, div_le_iff₀ p₀]
      push_cast
      linarith
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    linarith [(e₁ p).trans cellInProof, hInjectiveIdentity_25.trans nodes]
  obtain ⟨σ, h₁, h₂⟩ := EvalGtNcardCondition.addBound_154 _ (fun σ p => err p σ + 2 * injectiveInProof_38 (boxSubmoduleZMod_2 (AlgebraicClosureZMod p.1)) σ) (τ := s.lam ^ 11) low
    (fun σ p => add_nonneg (e₀ p σ) (mul_nonneg two_pos.le (injectiveNonneg σ))) elimNeZero (anti.2.2.1 1) (by positivity)
    (mul_nonneg (by norm_num) (anti.2.2.1 12).le) (EvalGtNcardCondition.filterCondition le_rfl mean)
  have t₁ : s.tiImpl 12 * s.lam ^ 11 = s.tiImpl 1 := lamIdentity_8 l₀ 1 11
  have t₂ : s.tiImpl 1 * s.lam = 1 := by rw [Sc.tiImpl, pow_one, inv_mul_cancel₀ l₀.ne']
  have t₃ : s.tiImpl 12 ≤ s.tiImpl 1 := anti.2.2.2 (by norm_num)
  have t₄ : 11 * s.tiImpl 1 ≤ 1 := by nlinarith [anti.2.2.1 1]
  have small : (6 * s.tiImpl 12 + (5 * s.tiImpl 12 + s.lam ^ 8) / s.lam ^ 11) / s.tiImpl 1 ≤ 1 := by
    have h₃ : s.lam ^ 8 * 11 ≤ s.lam ^ 10 := by
      rw [show s.lam ^ 10 = s.lam ^ 8 * s.lam ^ 2 by ring]
      gcongr
      nlinarith
    have h₄ : s.tiImpl 1 * s.lam ^ 11 = s.lam ^ 10 := by rw [pow_succ', ← mul_assoc, t₂, one_mul]
    have h₅ : 1 ≤ s.lam ^ 8 := one_le_pow₀ l₁
    rw [div_le_one (anti.2.2.1 1), ← le_sub_iff_add_le', div_le_iff₀ (by positivity), sub_mul, mul_assoc, t₁, h₄]
    linarith
  have good : EvalGtNcardCondition (s.tiImpl 1) fun p => err p σ ≤ 1 ∧ Function.Injective (boxSubmoduleZMod_2 (AlgebraicClosureZMod p.1) ∘ σ) ∧
      ∀ v, boxSubmoduleZMod_2 (AlgebraicClosureZMod p.1) (σ v) ≠ 0 := h₂.mono (add_zero _).le fun p hp =>
    ⟨by linarith [injectiveNonneg (ν := boxSubmoduleZMod_2 (AlgebraicClosureZMod p.1)) σ], injectiveNeZero_2 (by linarith [e₀ p σ])⟩
  obtain ⟨p, -, hp, -⟩ := good.jLeFinrank (by linarith) hP
  refine ⟨σ, inj.comp hp.of_comp, ?_, good⟩
  linarith [injectiveDataNonneg A.mass (ν := boxSubmoduleZMod_2 ℚ) (ϑ := s.polynomialMvPolynomial 16) (z := z) σ]
omit hA in
private theorem _root_.Arithmetic.AbsoluteValueCastCondition.errGtLam (a' : ℕ)
    [Arithmetic.AbsoluteValueCastCondition.Bd (n : ℝ)] [Arithmetic.AbsoluteValueCastCondition.Bd (C₀ : ℝ)] (hAddLeArithmetic_2 : 2 * a' + 3 ≤ Arithmetic.AbsoluteValueCastCondition.subringInProof.al) : ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCondition s n C₀ j) (G y z₀ : A.M.F) (R D D' D'' ε ς : ℝ) (r : ℕ), InitCondition d 𝒮 B G ς D' → MvPolynomialSmallAevalIsLeftData d 𝒮 B y R D ε →
    RankFuncCarrier d C₀ s y G R D'' r z₀ → ε ≤ 1 / 2 → radius y ≤ 2 * s.t * s.lam → (r : ℝ) * s.polynomialMvPolynomial 16 ≤ s.lam ^ 4 →
    ∃ (u : ∀ p, (𝒮 p).W.M.F) (err : submoduleInProof_12 C₀ s.J → (Fin (2 * r) → Fin (s.boxSubmoduleZMod C₀ + 1)) → ℝ), (∀ p σ, 0 ≤ err p σ) ∧
      (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.polynomialMvPolynomial 16 : ℝ) ^ 2) ∧ EvalGtNcardCondition (ε + ς + s.tiImpl 16) fun p =>
        StepCondition (u p) (R + 2 * s.lam * s.t) ∧
        submoduleInProof_7 (𝒮 p).T j (ε * s.lam + s.erImpl a' * s.lam) (locInProof_3 B.X (projFixedByStabilizer B.X (u p))) ∧
        ∀ σ, Function.Injective (boxSubmoduleZMod_2 (AlgebraicClosureZMod p.1) ∘ σ) →
          dist (injectiveData (A.res p.1).mass (boxSubmoduleZMod_2 _) (s.polynomialMvPolynomial 16) r (fun i => B.g (i + 1) • A.reduceFiltration p.1 z₀) σ 0)
            ((𝒮 p).evalEqZero_2 (u p)) ≤ √(err p σ) + (ε * s.lam + hiN s.subringMembership s.lam * ς + 3 * s.tiImpl 16) + 1 := by
  classical
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.arithmeticSubIff_12 n h₀ a' (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.evalEqDep 3 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)),
    Arithmetic.AbsoluteValueCastCondition.cLeLam 0 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num))] with s loc ht hl 𝒮 j hj B G y z₀ R D D' D'' ε ς r
    hG hy hz hε hn hr
  clear hAddLeArithmetic_2
  obtain ⟨supportLeLog, card, good⟩ := (hy.shadow.depGt hG.lift).depGt hz.red
  have one : ∀ p : submoduleInProof_12 C₀ s.J, ∃ (u : (𝒮 p).W.M.F) (err : (Fin (2 * r) → Fin (s.boxSubmoduleZMod C₀ + 1)) → ℝ),
      (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (s.polynomialMvPolynomial 16 : ℝ) ^ 2 ∧ (p.1.1 ∉ supportLeLog →
        StepCondition u (R + 2 * s.lam * s.t) ∧ submoduleInProof_7 (𝒮 p).T j (ε * s.lam + s.erImpl a' * s.lam) (locInProof_3 B.X (projFixedByStabilizer B.X u)) ∧
        ∀ σ, Function.Injective (boxSubmoduleZMod_2 (AlgebraicClosureZMod p.1) ∘ σ) →
          dist (injectiveData (A.res p.1).mass (boxSubmoduleZMod_2 _) (s.polynomialMvPolynomial 16) r (fun i => B.g (i + 1) • A.reduceFiltration p.1 z₀) σ 0)
            ((𝒮 p).evalEqZero_2 u) ≤ √(err σ) + (ε * s.lam + hiN s.subringMembership s.lam * ς + 3 * s.tiImpl 16) + 1) := fun p => by
    by_cases hp : p.1.1 ∈ supportLeLog
    · exact ⟨0, 0, fun _ => le_rfl, by simpa using by positivity, fun h => absurd hp h⟩
    obtain ⟨⟨⟨yo, sh, range, isOpenMemTarget⟩, lift⟩, red⟩ := good p hp
    have size : radius (yo B.X) ≤ s.t ^ 2 * s.lam := by
      have h₁ := distBound_15 ((𝒮 p).evalEqZero_2 (yo B.X)) (A.reduceFiltration p.1 y)
      rw [((𝒮 p).coneIdentityMatrixIdentityEq _).2, (resIdentity_2 p.1 y).2, dist_comm] at h₁
      have h₂ : (2 * s.t + ε) * s.lam ≤ s.t ^ 2 * s.lam := by gcongr; nlinarith
      linarith
    obtain ⟨u, err, e₀, e₁, e₂⟩ := loc p (A.res p.1) (𝒮 p) j hj B yo _ R
      (ε * s.lam + hiN s.subringMembership s.lam * ς + 3 * s.tiImpl 16) r (A.reduceFiltration p.1 z₀) sh range size hz.low hr
      ((stepConditionRes p.1).2 hz.cellInProof) fun E hE => by
        have box := distBound (A.reduceFiltration p.1 y) (hiN s.subringMembership s.lam • A.reduceFiltration p.1 G) ((𝒮 p).evalEqZero_2 (yo B.X))
          (hiN s.subringMembership s.lam • (𝒮 p).evalEqZero_2 ((𝒮 p).T.G j E))
        rw [RadialMetricAction.distIdentity] at box
        rw [(𝒮 p).coneIdentityMatrixEq, (𝒮 p).isometryDistEqEq]
        refine (dist_triangle _ _ _).trans ((add_le_add red box).trans ?_)
        linarith [mul_le_mul_of_nonneg_left (lift E hE) (hiN s.subringMembership s.lam).coe_nonneg]
    exact ⟨u, err, e₀, e₁, fun _ => e₂⟩
  choose u err e₀ e₁ e₂ using one
  exact ⟨u, err, e₀, e₁, supportLeLog, card, e₂⟩
private theorem _root_.Arithmetic.AbsoluteValueCastCondition.powLeLam_10 (a c : ℕ) (ha : 1 ≤ a)
    [Arithmetic.AbsoluteValueCastCondition.Bd (n : ℝ)] [Arithmetic.AbsoluteValueCastCondition.Bd (C : ℝ)] (hAddLeArithmetic_2 : a + 1 ≤ Arithmetic.AbsoluteValueCastCondition.subringInProof.al) (hAddLeArithmetic : c + 1 ≤ Arithmetic.AbsoluteValueCastCondition.subringInProof.be) : ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCondition s n C₀ j) (G y z₀ u y' : A.M.F) (R D D' ε Ψ : ℝ) (r : ℕ), InitCondition d 𝒮 B G (s.erImpl a) (s.lam ^ c) →
    MvPolynomialSmallAevalIsLeftData d 𝒮 B y R D ε → RankFuncCarrier d C₀ s y G R D' r z₀ → radius y ≤ 2 * s.t * s.lam → radius u ≤ s.lam ^ 4 →
    u.firstMoment = z₀.firstMoment → conePairing z₀ (projFixedByStabilizer B.Y G) ≤ conePairing u (projFixedByStabilizer B.Y G) → dist y' (projFixedByStabilizer B.X u.shiftByNegFirstMoment) ≤ s.tiImpl 16 →
    Ψ ≤ radius z₀ ^ 2 - radius u ^ 2 + 2 → radius y' ^ 2 ≤ radius y ^ 2 - Ψ + 40 * s.erImpl a * s.lam ^ 2 := by
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.distLeMul_33 (n := n) hA h₀ a c ha (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.evalEqDep 3 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)),
    Arithmetic.AbsoluteValueCastCondition.aevalIdentity_9 140 1 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.cLeLam 10 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)),
    Arithmetic.AbsoluteValueCastCondition.oneLeLam_2 a (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.antitoneStrictBound]
    with s famZMod_3 ht hl hl' one anti 𝒮 j hj B G y z₀ u y' R D D' ε Ψ r hG hy hz hn hu mean pos isOpenMemTarget hΨ
  clear hAddLeArithmetic_2 hAddLeArithmetic
  have l₀ : 0 < s.lam := by linarith
  have ϱ := arithmeticLeLam l₀.le (by linarith)
  have t₁ : s.tiImpl 1 * s.lam = 1 := by rw [Sc.tiImpl, pow_one, inv_mul_cancel₀ l₀.ne']
  have t₂ : s.tiImpl 2 * s.lam = s.tiImpl 1 := by simpa using lamIdentity_8 l₀ 1 1
  have t₃ : s.tiImpl 3 * s.lam = s.tiImpl 2 := by simpa using lamIdentity_8 l₀ 2 1
  have t₄ : s.tiImpl 16 ≤ s.tiImpl 3 := anti.2.2.2 (by norm_num)
  have t₅ : s.tiImpl 16 * s.lam ^ 4 ≤ s.tiImpl 1 := (lamIdentity_8 l₀ 12 4).trans_le (anti.2.2.2 (by norm_num))
  have p₁ := anti.2.2.1 1
  have p₃ := anti.2.2.1 3
  have hAntiIdentity_2 := anti.2.2.1 16
  have hMulIdentity_85 : 10 * s.tiImpl 1 ≤ 1 := by nlinarith
  have cellInProof : 3 * s.tiImpl 16 ≤ s.tiImpl 2 := by nlinarith
  have realInProof_41 : radius G ≤ s.t + 1 := (hG.rat.range.filterLeB A.mass).1
  have total : radius y + hiN s.subringMembership s.lam * radius G + 1 ≤ 7 * s.t * s.lam := by
    have := mul_le_mul ϱ realInProof_41 (valueNonneg G) (by positivity)
    nlinarith
  have contDiffAtIdentity := logDetIdentity B (s.leAddLeftLamIdentityLe ..) (s.leAddLeftLamIdentityLe ..) hy.rat.mean hG.rat.mean hy.hDistBound_3 (famZMod_3 𝒮 j hj B G hG)
    hG.off (hz.isOpenMemTarget.trans cellInProof) pos (by rw [mean]; linarith [hz.mean]) (anti.2.2.2 (Nat.zero_le 2)) total
  have e₁ : 20 * s.tiImpl 2 * (7 * s.t * s.lam) ≤ 1 :=
    calc 20 * s.tiImpl 2 * (7 * s.t * s.lam) = s.tiImpl 2 * s.lam * (140 * s.t ^ 1) := by ring
      _ ≤ s.tiImpl 1 * s.lam := by rw [t₂]; gcongr
      _ = 1 := t₁
  have e₂ : (hiN s.subringMembership s.lam : ℝ) ^ 2 * (3 * s.erImpl a) ^ 2 ≤ 36 * s.erImpl a * s.lam ^ 2 :=
    have := anti.1 a
    calc _ = (hiN s.subringMembership s.lam : ℝ) ^ 2 * (9 * s.erImpl a * s.erImpl a) := by ring
      _ ≤ (2 * s.lam) ^ 2 * (9 * s.erImpl a * 1) := by gcongr; exact anti.2.1          (Nat.zero_le a)
      _ = 36 * s.erImpl a * s.lam ^ 2 := by ring
  have e₃ : 1 ≤ s.erImpl a * s.lam ^ 2 := by nlinarith
  have close : radius y' ≤ radius (projFixedByStabilizer B.X u) + 3 * s.tiImpl 16 := by
    have h₁ := (distBound_34 B.X u.shiftByNegFirstMoment u).trans_eq (distIdentity_7 u)
    rw [mean] at h₁
    linarith [distBound_15 y' (projFixedByStabilizer B.X u.shiftByNegFirstMoment), distBound_15 (projFixedByStabilizer B.X u.shiftByNegFirstMoment) (projFixedByStabilizer B.X u), hz.mean]
  have short : radius (projFixedByStabilizer B.X u) ≤ s.lam ^ 4 := (projBound (submoduleMatrixIsClosed B.X).1 (submoduleMatrixIsClosed B.X).2 u).trans hu
  have e₄ := pow_le_pow_left₀ (valueNonneg _) close 2
  have e₅ := mul_le_mul_of_nonneg_left short hAntiIdentity_2.le
  have e₆ : s.tiImpl 16 * s.tiImpl 16 ≤ s.tiImpl 1 * s.tiImpl 1 :=
    mul_self_le_mul_self hAntiIdentity_2.le (anti.2.2.2 (by norm_num))
  have e₇ : s.tiImpl 1 * (10 * s.tiImpl 1) ≤ s.tiImpl 1 * 1 := by gcongr
  linarith
theorem _root_.Arithmetic.AbsoluteValueCastCondition.lamBound_26 (a' : ℕ)
    [Arithmetic.AbsoluteValueCastCondition.Bd (n : ℝ)] [Arithmetic.AbsoluteValueCastCondition.Bd (C₀ : ℝ)] [Arithmetic.AbsoluteValueCastCondition.Bd (C : ℝ)] (hAddLeArithmetic_2 : 2 * a' + 3 ≤ Arithmetic.AbsoluteValueCastCondition.subringInProof.al) : ∃ a : ℕ, a = a' + 1 ∧ (∀ c : ℕ, c + 95 ≤ Arithmetic.AbsoluteValueCastCondition.subringInProof.be → ∃ C' : ℕ, C' = c + 622 ∧ (∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCondition s n C₀ j) (G y : A.M.F) (R D ε : ℝ), InitCondition d 𝒮 B G (s.erImpl a) (s.lam ^ c) → MvPolynomialSmallAevalIsLeftData d 𝒮 B y R D ε →
    R ≤ s.lam ^ 3 → D ≤ s.J → ε ≤ 1 / 2 → radius y ≤ 2 * s.t * s.lam →
    ∃ (y' : A.M.F) (Ψ : ℝ), 0 ≤ Ψ ∧ MvPolynomialSmallAevalIsLeftData d 𝒮 B y' (R + 4 * s.lam * s.t) (D + s.lam ^ C') (ε + s.erImpl a') ∧
      radius y' ^ 2 ≤ radius y ^ 2 - Ψ + s.erImpl a' * s.lam ^ 2 ∧ MatrixAlgCondition B y G (s.erImpl a') (3 * √Ψ + 1))) := by
  refine ⟨a' + 1, by omega, fun c hAddLeArithmetic => ?_⟩
  obtain ⟨C₁, hArithmetic_2, label⟩ := Arithmetic.AbsoluteValueCastCondition.dLeArithmetic hA h₀ c (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega))
  obtain ⟨C₂, hArithmeticLogBound, proj⟩ := Arithmetic.AbsoluteValueCastCondition.bLeIsRat (n := n) hA h₀ 16 (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 43, by omega, ?_⟩
  filter_upwards [label,
    proj,
    Arithmetic.AbsoluteValueCastCondition.errGtLam (d := d) (n := n) h₀ a' (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.injectiveLeErr (A := A) h₀,
    Arithmetic.AbsoluteValueCastCondition.injectiveBound hA h₀,
    Arithmetic.AbsoluteValueCastCondition.powLeLam_10 (n := n) hA h₀ (a' + 1) c (by omega) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.mulLeLam_4 h₀,
    Arithmetic.AbsoluteValueCastCondition.evalEqDep 2 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)),
    Arithmetic.AbsoluteValueCastCondition.aevalIdentity_9 4 1 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.cLeLam 10 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)),
    Arithmetic.AbsoluteValueCastCondition.lamBound 3 (C₁ + 42) (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.cBound 2 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)),
    Arithmetic.AbsoluteValueCastCondition.antitoneStrictBound,
    Arithmetic.AbsoluteValueCastCondition.powBoundInProof_19 40 0 a' (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)),
    Arithmetic.AbsoluteValueCastCondition.oneLeLam_2 (a' + 1) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.mulBoundInProof_7 4 (a' + 1) (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega))]
    with s label proj labelProj nodes prodEqCard drop sizes ht hl hl' hJImpl hJ' anti erImpl one tiImpl
      𝒮 j hj B G y R D ε hG hy hR hD hε hn
  clear hAddLeArithmetic_2 hAddLeArithmetic hArithmetic_2 hArithmeticLogBound
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have finrankEqSubmodule : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have pos : 0 < s.polynomialMvPolynomial 16 := by rw [← NNReal.coe_pos, lamIdentity_5 l₀.le]; exact anti.2.2.1 16
  have hMulIdentity_85 : ∀ k, 1 ≤ k → s.tiImpl k ≤ 1 / 10 := fun k hk =>
    (anti.2.2.2 hk).trans (by rw [Sc.tiImpl, pow_one, one_div]; gcongr)
  have hErr := hMulIdentity_85 16 (by norm_num)
  have lt : 20 ≤ s.lam * s.t := by nlinarith
  simp only [pow_zero, mul_one, add_zero, pow_one] at erImpl hl
  have hAntiIdentity := anti.1 (a' + 1)
  obtain ⟨r, z₀, hz⟩ := label y G R D hy.rat hG.rat hR hD
  have hr : (r : ℝ) * s.polynomialMvPolynomial 16 + 1 ≤ s.lam ^ 4 := by
    have h₁ : s.lam * (4 * s.t) ≤ s.lam ^ 2 := by rw [sq]; gcongr
    have h₂ : s.lam ^ 3 * 10 ≤ s.lam ^ 4 := by rw [pow_succ _ 3]; gcongr
    linarith [hz.high, finrankEqSubmodule (show 2 ≤ 3 by norm_num), pow_nonneg l₀.le 3]
  have hr' : (r : ℝ) * s.polynomialMvPolynomial 16 ≤ s.lam ^ 4 := by linarith
  obtain ⟨uo, err, e₀, e₁, shadow⟩ := labelProj 𝒮 j hj B G y z₀ R D _ _ ε _ r hG hy hz hε hn hr'
  obtain ⟨σ, inj, Q₁, good⟩ := nodes r (fun i => B.g (i + 1) • z₀) err hr'
    (fun i => (stepCondition_3 _).2 hz.cellInProof) e₀ e₁
  have c₁ := finrankEqSubmodule (show C₁ ≤ C₁ + 42 by omega)
  have c₂ := finrankEqSubmodule (show 42 ≤ C₁ + 42 by omega)
  have J₂ : s.J * 2 ≤ s.J ^ 2 := by rw [sq]; gcongr
  obtain ⟨fin, height, red⟩ := prodEqCard r z₀ (fun i => B.g (i + 1)) σ hz.fin hz.cellInProof hr'
    (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)]) inj
  have psi := injectiveDataMass (W := A.toGaussianGeometry) (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r (fun i => B.g (i + 1)) z₀ σ
  set ξ := injectiveData A.mass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r (fun i => B.g (i + 1) • z₀) σ
  have mean : (ξ 0).firstMoment = z₀.firstMoment := injectiveDataIdentity A.mass pos inj z₀ hz.cellInProof (fun i a => A.rank_act _ _ _) 0
  have small : |(ξ 0).firstMoment| ≤ 2 * s.tiImpl 16 := mean ▸ hz.mean
  have range : StepCondition (ξ 0) (r * s.polynomialMvPolynomial 16) := stepConditionInjectiveData A.mass σ 0
  obtain ⟨y', rat, isOpenMemTarget, lift⟩ := proj 𝒮 B.X (ξ 0).shiftByNegFirstMoment _ _ uo ⟨_, dependsOnCoord _ _⟩ (IsRat.isMaximalIffAlgebraMap hA fin range)
    (by linarith [finrankEqSubmodule (show 4 ≤ 16 by norm_num)]) (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)])
  refine ⟨y', 𝔼 i : Fin (s.boxSubmoduleZMod C₀ + 1), dist (B.g (i + 1) • z₀) (ξ (boxSubmoduleZMod_2 ℚ i)) ^ 2,
    Finset.expect_nonneg fun _ _ => sq_nonneg _, ⟨rat.mono (by linarith [hz.high]) ?_, ?_, ?_⟩, ?_, ?_⟩
  · have h₁ : s.lam ^ (C₁ + C₂ + 42) * 10 ≤ s.lam ^ (C₁ + C₂ + 43) := by rw [pow_succ _ (C₁ + C₂ + 42)]; gcongr
    linarith [hz.ht, finrankEqSubmodule (show C₁ + 42 ≤ C₁ + C₂ + 42 by omega), finrankEqSubmodule (show C₂ ≤ C₁ + C₂ + 42 by omega),
      pow_nonneg l₀.le C₂]
  · exact (IsCompleteCAT0.distBound_14 ((submoduleMatrixIsClosed B.X).1.projIdentitySmul (submoduleMatrixIsClosed B.X).2) y' (submoduleMatrix_11 B.X _)).trans
      (isOpenMemTarget.trans (anti.2.2.2 (by norm_num)))
  ·
    have valuationIdentity_2 : IsUniformLocal B.X := (indepIff.1 (B.valuationIdentity_2 (s.leAddLeftLamIdentityLe ..) (s.leAddLeftLamIdentityLe ..))).1
    refine (((shadow.depGt good).depGt red).depGt lift).mono ?_ fun p ⟨⟨⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩, h₇⟩, h₈⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num)]
    have read := (eqvEqY valuationIdentity_2 (submoduleMatrix_11 B.X (uo p))).2
    refine ⟨_, h₂.mono (add_mul _ _ _).ge, ?_, ?_⟩ <;> rw [read]
    · exact (h₁.projSubmoduleMatrix B.X).mono (by linarith)
    have d₁ := (distBound_3 p.1 (ξ 0).shiftByNegFirstMoment (ξ 0)).trans_eq (distIdentity_7 _)
    have d₂ := h₇ h₅ 0 fun v => Nat.cast_zero.trans_ne (h₆ v).symm
    have d₃ := h₃ σ h₅
    have rationalInProof_4 : √(err p σ) ≤ 1 := Real.sqrt_le_one.2 h₄
    have hRedIdentity_3 := mul_le_mul_of_nonneg_right (arithmeticLeLam l₀.le (by linarith)) hAntiIdentity.le
    have rationalInProof_5 := mul_le_mul_of_nonneg_right erImpl l₀.le
    rw [Nat.cast_zero, Nat.cast_zero] at d₂
    have chain := (dist_triangle4 _ _ _ _).trans (add_le_add_three (d₁.trans small) d₂ d₃)
    refine (h₈.trans (add_le_add_left chain _)).trans ?_
    linarith [hMulIdentity_85 21 (by norm_num)]
  ·
    have product : conePairing z₀ (projFixedByStabilizer B.Y G) ≤ conePairing (ξ 0) (projFixedByStabilizer B.Y G) :=
      matrixBound_38 A.mass pos inj z₀ _ hz.cellInProof (fun i a => by
        rw [stepIdentity_22, ← matrixIdentity_11 (B.g (i + 1)) (L2Filtration.ofLatticeElement (z₀.step a)), submoduleMatrix_11 B.Y G _ (B.mvPolynomialInl_2 _)]) 0
    refine (drop 𝒮 j hj B G y z₀ (ξ 0) y' R D _ ε _ r hG hy hz hn ((range.filterLeB A.mass).1.trans hr') mean product
      isOpenMemTarget (psi.trans_le (by linarith))).trans ?_
    linarith [mul_le_mul_of_nonneg_right erImpl (sq_nonneg s.lam)]
  ·
    obtain ⟨count, -, -, prime⟩ := sizes r hr'
    refine ((good.depGt red).depGt hz.red).mono ?_ fun p ⟨⟨⟨_, h₁, _⟩, h₂⟩, h₃⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num), anti.2.2.1 1]
    have mvPolynomialLeFinrank : 8 * (2 * r) ≤ (p.1 : ℕ) := by
      have : ((8 * (2 * r) : ℕ) : ℝ) ≤ (p.1 : ℕ) := by
        push_cast
        linarith [(prime p).1, finrankEqSubmodule (show 20 ≤ 52 by norm_num)]
      exact_mod_cast this
    have move := distBound_56 p.1 mvPolynomialLeFinrank (prime p).2 B.g_add z₀ ξ _ _ (h₂ h₁)
    refine (dist_triangle4 _ (B.g p.1 • A.reduceFiltration p.1 z₀) (A.reduceFiltration p.1 z₀) _).trans ?_
    rw [_root_.dist_smul, dist_comm _ (A.reduceFiltration p.1 z₀)]
    linarith [hMulIdentity_85 21 (by norm_num)]
end ArithmeticProofFramework.ResidueGeometry
