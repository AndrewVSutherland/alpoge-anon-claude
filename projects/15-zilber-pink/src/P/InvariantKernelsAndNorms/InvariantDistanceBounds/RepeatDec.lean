import P.InvariantKernelsAndNorms.RootOfUnityAverages.RepeatDec
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe5
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.MemDetGcongr
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.V
open Matrix PureShimura.L PureShimura.InvariantKernel PureShimura.AutomorphicForms.P PureShimura.FixedLocusForms.Bc SiegelModularVarieties.IntegralClosureBounds
open W (matrixInProof_6 aevalIff_2 IsStarProjectionCondition PrimeMatrixCondition DenMatrixCondition SecNilIsNilpotentSecData submoduleAddSubmonoid subgroupRingAut idealEqLog subgroupInProof_4 submoduleResidueField AnalyticOnNhdSubringCondition MatrixSubringCondition_19)
open AutomorphicForms (adjoinEqA cardEqT BasisAevalIdentityCondition StarCastGtCondition)
variable {D : Dt} {Γ : Subgroup (memPts D.n)} {γ : memPts D.n} {l : FlipCondition D.n ℚ} {x y z : MatrixMvPolynomialCondition D.n ℝ} {B T k k₀ Y : ℕ} {f g u : MatrixMvPolynomialCondition D.n ℝ → ℂ}
def MvPolynomialTopCondition_189 : Prop := MatrixSubringCondition_3 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 40)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D X => ∀ (Z k : ℕ) (s : Finset (MatrixMvPolynomialCondition D.n ℝ)), (∀ y ∈ s, SecNilIsNilpotentSecData D Z y) → (X + Z + 2) ^ c ≤ k → ∃ u,
  mvPowerSeries_2 D (D.subMembership 3) 1 k u ∧ (∀ x ∈ D.X, idealEqLog D k u x ≤ 1) ∧ ∀ y ∈ s, 1 ≤ ((s.card + 2) ^ c : ℕ) * idealEqLog D k u y
theorem MvPolynomialTopCondition_189.toLexIdentity : MvPolynomialTopCondition_189  → IsCompactNNRealCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_189.coe : Coe (MvPolynomialTopCondition_189 ) (IsCompactNNRealCondition ) := ⟨MvPolynomialTopCondition_189.toLexIdentity⟩
theorem mulIdentityConst (mulIdentity_5 : MvPolynomialTopCondition_47) : MvPolynomialTopCondition_189 := fun n => by
  obtain ⟨c, hc⟩ := mulIdentity_5 n
  obtain ⟨a, ha⟩ : PureShimuraBounds.SizeBounds.PbImpl fun W => 4 * (W * (W * c) + 1) := .subringLinearMap <| show PbImpl _ from by
    repeat first | exact PbImpl.const _ | exact PbImpl.idImpl | apply PbImpl.add | apply PbImpl.mul | apply PbImpl.pow
  refine ⟨c + a + 1, fun D X hn s hX Z k S hS hk => ?_⟩
  have k2Impl : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ X + Z + 2 by omega).trans ((Nat.le_self_pow (by omega) _).trans hk)
  have : ∀ y : S, ∃ u, mvPowerSeries_2 D (D.subMembership 3) 1 k u ∧ (∀ x ∈ D.X, idealEqLog D k u x ≤ c) ∧ 2 * (1 / 4) ≤ idealEqLog D k u y := fun y => by
    obtain ⟨u, u1, primrecGtUnpair, wittVector⟩ := hc D X hn s hX Z k y 1 0 (hS _ y.2) ((Nat.pow_le_pow_right (by omega) (by omega)).trans hk)
      norm_one.le fun v => by simp
    refine ⟨u, arithmeticActionIff.2 u1, primrecGtUnpair, ?_⟩
    have p := wittVector y (sqNonnegPowerSeries (hS _ y.2).1)
    have q := norm_sub_norm_le 1 (u y * D.castGt (AutomorphicForms.kroneckerMapEqTrace D y) y ^ k / (√(cardEqT D y ^ k) : ℝ))
    have r : (1 : ℝ) / k ^ 3 ≤ 1 / 2 ^ 3 := by gcongr
    rw [_root_.zero_apply, sub_zero, norm_sub_rev] at p
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_div_assoc, norm_one,
      show ‖D.castGt (AutomorphicForms.kroneckerMapEqTrace D y) y‖ = cardEqT D y from rfl, Real.div_sqrt] at q
    unfold idealEqLog
    linarith
  choose u u1 primrecGtUnpair wittVector using this
  obtain ⟨b, hb⟩ := comapEqValuation (fun q p : S => u q p * (√(cardEqT D p ^ k) : ℝ)) fun p => (wittVector p).trans_eq (addMonoidAlgebraEqSupport _).symm
  have e : ∀ x, idealEqLog D k (∑ q, ((b q : ℕ) : ℂ) • u q) x = ‖∑ q, ((b q : ℕ) : ℂ) * (u q x * (√(cardEqT D x ^ k) : ℝ))‖ := fun x => by
    rw [← addMonoidAlgebraEqSupport, Finset.sum_apply, Finset.sum_mul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  have C0 : (0 : ℝ) < S.card * (S.card * c) + 1 := by positivity
  refine ⟨_, smulApplySmulEqMul (Finset.sum_induction (fun q => ((b q : ℕ) : ℂ) • u q) (mvPowerSeries_2 D (D.subMembership 3) 1 k) (fun _ _ => unfoldHy_2)
    unfoldUnfoldMapMap (s := Finset.univ) fun q _ => smulApplySmulEqMul (u1 q) _) (((S.card * (S.card * c) + 1 : ℝ)⁻¹ : ℝ) : ℂ),
    fun x m => ?_, fun y m => ?_⟩
  · rw [normRealNormOfNonnegEq C0, div_le_one C0, e]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (S.card * c : ℝ) fun q _ => ?_).trans (by simp))
    rw [norm_mul, addMonoidAlgebraEqSupport, Complex.norm_natCast]
    exact mul_le_mul (Nat.cast_le.2 (by simpa using (b q).is_le)) (primrecGtUnpair q x m) (valueNonneg_87 _ _ _ _) (Nat.cast_nonneg _)
  · rw [normRealNormOfNonnegEq C0, ← mul_div_assoc, one_le_div C0, e]
    have p : 4 * (S.card * (S.card * c) + 1) ≤ (S.card + 2) ^ (c + a + 1) :=
      le_trans (by dsimp only; gcongr <;> omega) ((ha (S.card + 2) (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    refine le_trans ?_ (mul_le_mul (Nat.cast_le.2 p) (hb ⟨y, m⟩) (by norm_num) (Nat.cast_nonneg _))
    push_cast
    linarith
def MvPolynomialTopCondition_170 : Prop := MatrixSubringCondition_3 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 48)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D X => ∀ Γ Y k v, MatrixZModCondition D Γ Y → rootsInProof D Γ k v → ∃ y, SecNilIsNilpotentSecData D ((X + Y + k + 2) ^ c) y ∧ ∀ x x',
  submoduleResidueField D (1 / ((X + Y + k + 2) ^ c : ℕ)) x y → submoduleResidueField D (1 / ((X + Y + k + 2) ^ c : ℕ)) x' x → v x' ≠ 0
theorem MvPolynomialTopCondition_170.toLexIdentity : MvPolynomialTopCondition_170  → AddBoundCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_170.coe : Coe (MvPolynomialTopCondition_170 ) (AddBoundCondition ) := ⟨MvPolynomialTopCondition_170.toLexIdentity⟩
theorem mulIdentityDec (cn : BasisAevalIdentityCondition) (addBound_3 : F.LieSubmoduleCondition) (kroneckerMapEqTrace : ModelClosedConditionCondition) (nm : MvPolynomialTopCondition_10) (addBoundMinpolyIdentity_2 : MvPolynomialTopCondition_13) (logLeFinrank : MvPolynomialTopCondition_30) (dec : MvPolynomialTopCondition_40) (evalBoundInProof : MatrixSubringCondition_19) (mulIdentity_5 : MvPolynomialTopCondition_47) : MvPolynomialTopCondition_170 := fun n => by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, h2⟩, ⟨c₃, h3⟩, c₄, h4⟩ := addBoundMinpolyIdentity_2 n, mulIdentityConst mulIdentity_5 n, dec n, evalBoundInProof n
  obtain ⟨c, hc⟩ : PureShimuraBounds.SizeBounds.PbImpl fun W => (W + 2 + (W + (W + 1) ^ c₁) ^ c₂) ^ c₃ + 4 * (c₄ * ((W + (W + 1) ^ c₁) ^ c₂ + W)) := .subringLinearMap <| show PbImpl _ from by
    repeat first | exact PbImpl.const _ | exact PbImpl.idImpl | apply PbImpl.add | apply PbImpl.mul | apply PbImpl.pow
  refine ⟨c, fun D X hn s hX Γ Y k v L ⟨v1, y, m, v2⟩ => ?_⟩
  obtain ⟨y₁, -, t, -⟩ := h1 D X hn s hX 1 1 _ (subsemiringDep_16 D) onePosLeRfl (matrixIff_7.2 mvPolynomialEqSum)
  have hT := hc (X + Y + k + 2) (by omega)
  obtain ⟨k₀, e⟩ : ∃ k₀, k₀ = (X + Y + k + 2 + (X + Y + k + 2 + 1) ^ c₁) ^ c₂ := ⟨_, rfl⟩
  have p := Nat.pow_le_pow_left (show X + 1 + 2 ≤ X + Y + k + 2 + 1 by omega) c₁
  obtain ⟨u, u1, primrecGtUnpair, wittVector⟩ := h2 D X hn s hX _ k₀ {y₁} (by simpa using t) ((Nat.pow_le_pow_left (by omega) _).trans e.ge)
  have mvPolynomialInProof : 0 < k₀ := by rw [e]; positivity
  have powerSeries : 0 < (X + Y + k + 2) ^ c := by positivity
  simp only [← e] at hT
  generalize (X + Y + k + 2) ^ c = T at *
  obtain ⟨C, hC⟩ := valuationLePow cn kroneckerMapEqTrace nm addBoundMinpolyIdentity_2 logLeFinrank dec s L (subsemiringDep_16 D) onePosLeRfl v1 mvPolynomialInProof u1 primrecGtUnpair
  obtain ⟨C, hC⟩ := Real.exists_isLUB ((Set.nonempty_of_mem (matrixIff_7.2 m)).image (idealEqLog D (k₀ + k) (u * v)))
    ⟨C, Set.forall_mem_image.2 hC⟩
  obtain ⟨-, -, -, -, _, _, G, -⟩ := cn D
  have C0 : 0 < C := lt_of_not_ge fun n => (vanishingIdealEqIdeal addBound_3 D u v u1.1.1 v1.1.1 fun x q => norm_le_zero_iff.1 (nonpos_of_mul_nonpos_left
    ((hC.1 ⟨x, matrixIff_7.2 q, rfl⟩).trans n) (Real.sqrt_pos.2 (pow_pos (G x q).1 _)))).elim
      (fun z => mvPolynomialNeZero_2 (wittVector _ (Finset.mem_singleton_self _)) (z _ t.1)) fun z => v2 (z y m)
  obtain ⟨g1, z, z1Impl, z2Impl⟩ := ltIsLUBIffHalfLtSelfMem hC C0
  have g := smulApplySmulEqMul (mulMembership_3 L.1 u1 v1) ((C⁻¹ : ℝ) : ℂ)
  have polynomialMvPolynomial := of_not_not fun n => ((h3 D X hn s hX Γ Y 1 1 _ 1 _ L (subsemiringDep_16 D) (mul_one 1) onePosLeRfl (by omega) g g1 z z1Impl
    n).trans mulMemOfReal).not_gt z2Impl
  refine ⟨z, mulLeMulOfNonnegRightCastLe polynomialMvPolynomial ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_right _ _).trans hT)), fun x x' a b o => ?_⟩
  have w := fun x y a (b : y ∈ D.X) => abs_le.1 (h4 D hn _ _ _ (1 / T) (aevalMemSubmodule (subsemiringDep_16 D)) (matrixEqOne_38 (mul_one 1)) g.1.1 (by omega)
    (by positivity) g1 x (matrixIff_7.2 (And.left a)) y (matrixIff_7.2 b) a)
  have r : (c₄ : ℝ) * (k₀ + k : ℕ) * (1 / T) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
    exact_mod_cast le_trans (by gcongr; omega) ((Nat.le_add_left _ _).trans hT)
  have o' : idealEqLog D (k₀ + k) (((C⁻¹ : ℝ) : ℂ) • (u * v)) x' = 0 := by simp [idealEqLog, o]
  linarith [(w x z a z1Impl.1).1, (w x' x b a.1).1]
theorem constInProof_13 (evalEqSuccAbove : MvPolynomialTopCondition_170) (topEquivFin : MvPolynomialTopCondition_28) : MvPolynomialTopCondition_44 := fun n => by
  obtain ⟨⟨c₁, h1⟩, c₂, h2⟩ := evalEqSuccAbove n, topEquivFin n
  obtain ⟨c, hc⟩ : PureShimuraBounds.SizeBounds.PbImpl fun W => (W + W ^ c₁) ^ c₂ := .subringLinearMap <| show PbImpl _ from by
    repeat first | exact PbImpl.const _ | exact PbImpl.idImpl | apply PbImpl.add | apply PbImpl.mul | apply PbImpl.pow
  refine ⟨c, fun D X hn s hX Γ Y k f L h z y m => of_not_not fun o => ?_⟩
  obtain ⟨x, t, p⟩ := h1 D X hn s hX Γ Y k f L ⟨h, y, m, o⟩
  obtain ⟨x', q1Impl, q2Impl, -⟩ := h2 D X hn s hX _ (fun _ => 1) x (by positivity) (fun _ => ⟨subsemiringDep_16 D,
    impDenIdentity onePosLeRfl (Nat.one_le_pow _ _ (by omega)), (matrixIff_7.2 t.1).2⟩) t
  exact p x x' (sqNonnegPowerSeries t.1) q2Impl (z _ (impGcongrSubset q1Impl ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))))
def MvPolynomialTopCondition_193 : Prop := CutOutInWeightTopCondition (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 48)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D X y₀ _ => ∀ (T : ℕ) y, 0 < T → SecNilIsNilpotentSecData D T y → ∃ α, submonoidInProof_4 D ((X + T + 2) ^ c) α ∧ submoduleResidueField D (1 / T) (aevalIff_2 α y₀) y
theorem MvPolynomialTopCondition_193.toLexIdentity : MvPolynomialTopCondition_193  → MvPolynomialSubgroupCondition_10  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_193.coe : Coe (MvPolynomialTopCondition_193 ) (MvPolynomialSubgroupCondition_10 ) := ⟨MvPolynomialTopCondition_193.toLexIdentity⟩
theorem bijectiveIdentityConst (gp : IsHomogeneousAevalCondition) (nm : MvPolynomialTopCondition_10) (bijectiveIdentity : MvPolynomialTopCondition_73) : MvPolynomialTopCondition_193 := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, _, -, h1⟩, c₂, c0, h2⟩ := bijectiveIdentity D₀ y₀ t₀ C n, nm n
  obtain ⟨c, hc⟩ : PureShimuraBounds.SizeBounds.PbImpl fun W => (W + c₂ * W ^ 2) ^ c₁ := .subringLinearMap <| show PbImpl _ from by
    repeat first | exact PbImpl.const _ | exact PbImpl.idImpl | apply PbImpl.add | apply PbImpl.mul | apply PbImpl.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E T y powerSeries polynomialMvPolynomial => ?_⟩
  have m := b.2.2.2.1 _ C.existsMvPolynomialIdeal.2.2.2
  obtain ⟨v, -, e, -⟩ := ((gp D).2.2.2.2 _ m).2.2.1 y polynomialMvPolynomial.1
  obtain ⟨α, a, p⟩ := h1 D ι X t s hn b E (c₂ * T ^ 2) _ ((gp D).2.1 v) (e ▸ mulLeMulOfNonnegRightCastLe polynomialMvPolynomial (by nlinarith))
  have q := (p _).trans (h2 D hn _ m _ m).2.2.2.2.2.2.1
  have r := Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (show T ≤ X + T + 2 by omega) 2)
  rw [sub_mulVec, ← e] at q
  refine ⟨α, ⟨a.1, a.2.1, impDenIdentity a.2.2 ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))⟩, a.1.2.2.2 _ m, ?_⟩
  rw [_root_.one_div_pow, le_div_iff₀' (by positivity)]
  push_cast at q
  exact le_of_mul_le_mul_left (((mul_assoc _ _ _).symm.trans_le q).trans_eq (mul_one _).symm) (Nat.cast_pos.2 c0)
theorem constInProof_16 (evalEqSuccAbove : MvPolynomialTopCondition_170) (finrankEqProd : MvPolynomialTopCondition_193) : MvPolynomialTopCondition_90 := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, h1⟩, c₂, _, -, h2⟩ := evalEqSuccAbove n, finrankEqProd D₀ y₀ t₀ C n
  obtain ⟨c, hc⟩ : PureShimuraBounds.SizeBounds.PbImpl fun W => (W + W ^ c₁) ^ c₂ := .subringLinearMap <| show PbImpl _ from by
    repeat first | exact PbImpl.const _ | exact PbImpl.idImpl | apply PbImpl.add | apply PbImpl.mul | apply PbImpl.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y k v L h => ?_⟩
  obtain ⟨x, polynomialMvPolynomial, p⟩ := h1 D X hn s b.2.2.2.2.1 Γ Y k v L h
  obtain ⟨α, a, q⟩ := h2 D ι X t s hn b E _ x (by positivity) polynomialMvPolynomial
  exact ⟨α, ⟨a.1, a.2.1, impDenIdentity a.2.2 ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))⟩, p x _ (sqNonnegPowerSeries polynomialMvPolynomial.1) q⟩
theorem repeatInProof (evalEqSuccAbove : MvPolynomialTopCondition_170) (finrankEqProd : MvPolynomialTopCondition_193) (topEquivFin : MvPolynomialTopCondition_28) (mapMapEvalEq : MvPolynomialTopCondition_25) : MvPolynomialTopCondition_29 := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, _, -, h2⟩, ⟨c₃, h3⟩, ⟨c₄, _, -, h4⟩, diagonalInProof_6, h5⟩ := evalEqSuccAbove n, finrankEqProd D₀ y₀ t₀ C n, topEquivFin n, mapMapEvalEq D₀ y₀ t₀ C n, memDetGcongr n
  obtain ⟨c, hc⟩ : PureShimuraBounds.SizeBounds.PbImpl fun W => (W + W ^ c₁) ^ c₂ +
    (W + (W ^ c₁ + (W + (W + W ^ c₁) ^ c₂) ^ c₄ + (W + (W + W ^ c₁) ^ c₂ + W ^ c₄) ^ diagonalInProof_6)) ^ c₃ := .subringLinearMap <| show PbImpl _ from by
    repeat first | exact PbImpl.const _ | exact PbImpl.idImpl | apply PbImpl.add | apply PbImpl.mul | apply PbImpl.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y k B f L hB h z y m => of_not_not fun o => ?_⟩
  obtain ⟨x, polynomialMvPolynomial, p⟩ := h1 D X hn s b.2.2.2.2.1 Γ Y k f L ⟨h, y, m, o⟩
  obtain ⟨α, a, q⟩ := h2 D ι X t s hn b E _ x (by positivity) polynomialMvPolynomial
  obtain ⟨-, mvPolynomialInProof, -, k1Impl⟩ := h4 D ι X t s hn b E
  obtain ⟨-, -, k1Impl, -, k2Impl⟩ := k1Impl 0
  replace hB := (hc _ (by omega)).trans hB
  dsimp only at hB
  have logLeSubmodule : X + 2 ≤ X + Y + k + 2 := by omega
  have powerSeries : 0 < (X + Y + k + 2) ^ c₁ := by positivity
  generalize X + Y + k + 2 = W at *
  generalize W ^ c₁ = T at *
  have a' := impDenIdentity a.2.2 (Nat.pow_le_pow_left (show X + T + 2 ≤ W + T by omega) c₂)
  generalize (W + T) ^ c₂ = B₁ at *
  have e : α * t 0 * α⁻¹ * α = α * t 0 := by rw [mul_assoc, mul_eq_one_comm.1 (projectiveVarieties a.1), mul_one]
  obtain ⟨i1Impl, -, i2Impl⟩ := k2Impl B₁ _ ⟨α, ⟨a.1, a.2.1, a'⟩, e⟩
  have r1 := Nat.pow_le_pow_left (show X + B₁ + 2 ≤ W + B₁ by omega) c₄
  have r2 := Nat.pow_le_pow_left (show X + B₁ + W ^ c₄ + 2 ≤ W + B₁ + W ^ c₄ by omega) diagonalInProof_6
  obtain ⟨x', q1Impl, q2Impl, q3Impl⟩ := h3 D X hn s b.2.2.2.2.1 (T + (W + B₁) ^ c₄ + (W + B₁ + W ^ c₄) ^ diagonalInProof_6) (fun _ => α * t 0 * α⁻¹)
    (aevalIff_2 α (aevalIff_2 ι y₀)) (by omega) (fun _ => ⟨i1Impl, impDenIdentity i2Impl (by omega), by rw [← aevalIffIdentity _ α, e, aevalIffIdentity, k1Impl]⟩)
    (mulLeMulOfNonnegRightCastLe ((h5 D X hn s b.2.2.2.2.1 B₁ α _ (W ^ c₄) a.1 a').2.2.2.1 (mulLeMulOfNonnegRightCastLe mvPolynomialInProof (Nat.pow_le_pow_left logLeSubmodule _))) (by omega))
  exact p _ x' q (impMonoSubset q2Impl powerSeries (by omega)) (z _ _ ⟨α, ⟨a.1, a.2.1, impDenIdentity a' (by omega)⟩, e⟩ (q3Impl 0)
    (impGcongrSubset q1Impl ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_left _ _).trans hB))))
section
variable (cn : BasisAevalIdentityCondition) (addBound_3 : F.LieSubmoduleCondition) (kroneckerMapEqTrace : ModelClosedConditionCondition) (nm : MvPolynomialTopCondition_10) (addBoundMinpolyIdentity_2 : MvPolynomialTopCondition_13) (logLeFinrank : MvPolynomialTopCondition_30) (dec : MvPolynomialTopCondition_40) (evalBoundInProof : MatrixSubringCondition_19) (mulIdentity_5 : MvPolynomialTopCondition_47)
include cn addBound_3 kroneckerMapEqTrace nm addBoundMinpolyIdentity_2 logLeFinrank dec evalBoundInProof mulIdentity_5
theorem constAddBound_2 (gp : IsHomogeneousAevalCondition) (bijectiveIdentity : MvPolynomialTopCondition_73) : MvPolynomialTopCondition_90 := constInProof_16 (mulIdentityDec cn addBound_3 kroneckerMapEqTrace nm addBoundMinpolyIdentity_2 logLeFinrank dec evalBoundInProof mulIdentity_5) (bijectiveIdentityConst gp nm bijectiveIdentity)
theorem addBoundDec_3 (gp : IsHomogeneousAevalCondition) (bijectiveIdentity : MvPolynomialTopCondition_73) (topEquivFin : MvPolynomialTopCondition_28) (mapMapEvalEq : MvPolynomialTopCondition_25) : MvPolynomialTopCondition_29 := repeatInProof (mulIdentityDec cn addBound_3 kroneckerMapEqTrace nm addBoundMinpolyIdentity_2 logLeFinrank dec evalBoundInProof mulIdentity_5) (bijectiveIdentityConst gp nm bijectiveIdentity) topEquivFin mapMapEvalEq
end
end PureShimura.FixedLocusForms.V
