import P.InvariantKernelsAndNorms.InvariantDistanceBounds.InfDistIsBounded
import P.PureShimuraVarieties.HermitianSymmetricDomains.ReprLeOfAbsLe
import P.PureShimuraVarieties.HermitianSymmetricDomains.Subring
import P.PureShimuraVarieties.SiegelSets.Matrix
import P.PureShimuraVarieties.HermitianSymmetricDomains.InjMatrix
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.U
open Matrix PureShimura.L
open W (matrixInProof_6 aevalIff_2 DenMatrixCondition SecNilIsNilpotentSecData subgroupRingAut submoduleResidueField submoduleAddSubmonoid IsStarProjectionCondition)
open N.A (matrixInProof_56 AddSubgroupIsOpenDifferentiableOn dualNumber Dual submoduleInProof_29 TotalDegreeCondition grImpl bBound submoduleLeP antitoneSubmodule submoduleMembership_8 matrixIdentity_39)
open N.endInProof (mvPolynomialIff matrixGtEval inlInProof DifferentiableAtMatrixCondition idealIdentity_4 detNeSingle)
open scoped N.endInProof
scoped notation:max "𝐐[" D ", " y "]" => N.A.matrixInProof_56 (N.endInProof.mvPolynomialIff D) (N.endInProof.matrixGtEval D y)
variable {n : ℕ} {D : Dt} {x y u v h : MatrixMvPolynomialCondition D.n ℝ} {g : FlipCondition D.n ℝ} {P : memPts D.n} {T : ℝ}

theorem matrixIdentity_37 (y v : MatrixMvPolynomialCondition D.n ℝ) : instValuationSubringMax D y v = 𝐐[D, y] v v := (idealIdentity_4 y v v).symm
theorem denProdPos (D : Dt) : DifferentiableAtMatrixCondition D := N.endInProof.zilberPinkConjectureEqToL specInProof_9 connectedComponentInSubsetMatrix logSym N.AddMonoidHomLeftExpContinuousTheory.isNilpotentIdentity
  (N.HasStrictFDerivAtExpZeroMapExpTheory.valuationLtOne_13 continuousContinuous comapIdentityConnectedComponentIn (N.MatchScalarsInterMemTheory.fixedFieldMemIcc continuousContinuous comapIdentityConnectedComponentIn) N.AddMonoidHomLeftExpContinuousTheory.isNilpotentIdentity)
theorem addBound_2 (h : y ∈ D.X) : AddSubgroupIsOpenDifferentiableOn (mvPolynomialIff D) (matrixGtEval D y) := detNeSingle (yMemPts h)

theorem normLeHouse {m : ℕ} (l : m ≤ n) (t : 2 ≤ T) : (m : ℝ) + 1 ≤ T ^ n := by
  have : (m : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast l.trans_lt Nat.lt_two_pow_self
  exact this.trans (pow_le_pow_left₀ zero_le_two t n)
theorem powBoundInProof_40 {m : ℕ} (l : m ≤ n) (t : 2 ≤ T) : (m : ℝ) ≤ T ^ n := by linarith [normLeHouse l t]
theorem idealBound (t : 2 ≤ T) {i j : ℕ} (l : i ≤ j) : T ^ i ≤ T ^ j := pow_le_pow_right₀ (by linarith) l
theorem linearMapAddApply (t : 2 ≤ T) {i : ℕ} {a b : ℝ} (k : a ≤ T ^ i) (l : b ≤ T ^ i) : a + b ≤ T ^ (i + 1) := by
  have : 0 ≤ T ^ i := by positivity
  rw [pow_succ]
  nlinarith
theorem forallFinTwoSignIdentityMap (t : 2 ≤ T) {i j : ℕ} {a b : ℝ} (k : a ≤ T ^ i) (l : b ≤ T ^ j) (z : 0 ≤ b) : a * b ≤ T ^ (i + j) := by
  rw [pow_add]
  exact mul_le_mul k l z (by positivity)
theorem detLePow_2 {m : ℕ} (l : m ≤ n) (t : 2 ≤ T) {A : FlipCondition m ℝ} (k : ∀ i j, |A i j| ≤ T) : |A.det| ≤ T ^ (n * n + n) := by
  have := det_le (abv := AbsoluteValue.abs) k
  rw [Fintype.card_fin, nsmul_eq_mul] at this
  refine le_trans this (forallFinTwoSignIdentityMap t ?_ (idealBound t l) (by positivity))
  have e : (m.factorial : ℝ) ≤ m ^ m := by exact_mod_cast m.factorial_le_pow
  exact e.trans ((pow_le_pow_left₀ m.cast_nonneg (powBoundInProof_40 l t) m).trans ((pow_mul T n m).ge.trans (idealBound t (by gcongr))))
theorem sq1Impl {r : ℝ} (k : ∃ m : ℤ, r = m) (z : r ≠ 0) : 1 ≤ r ^ 2 := by
  obtain ⟨m, rfl⟩ := k
  exact_mod_cast sq_pos_of_ne_zero (Int.cast_ne_zero.1 z)

@[simp] theorem cardIdentityIdentity_2 (v : MatrixMvPolynomialCondition n ℤ) (i : Fin n) : cardIdentity_2 v i = v i := Rat.cast_intCast _
theorem cardIdentityCast {m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (v : MatrixMvPolynomialCondition n ℤ) : cardIdentity_2 (A *ᵥ v) = A.map (Int.cast : ℤ → ℝ) *ᵥ cardIdentity_2 v :=
  funext fun i => by simp [mulVec, dotProduct]
theorem injectiveCardIdentity : Function.Injective (cardIdentity_2 (n := n)) := fun a b e => funext fun i => by simpa using congrFun e i
theorem castRingHomIdentity_8 : isKillingDistinct D.L ℝ = (isKillingDistinct D.L ℤ).map (Int.cast : ℤ → ℝ) := rfl
theorem cardIdentityIdentity_6 (a b : MatrixMvPolynomialCondition D.n ℤ) : ⁅cardIdentity_2 a, cardIdentity_2 b⁆ = cardIdentity_2 (ad D.L ℤ a *ᵥ b) := (congrArg (· *ᵥ cardIdentity_2 b) (N.endInProof.subringExtEqCastHom a)).trans (cardIdentityCast _ b).symm
theorem cardIdentityIdentity_3 (a b : MatrixMvPolynomialCondition D.n ℤ) : mvPolynomialIff D (cardIdentity_2 a) (cardIdentity_2 b) = (a ⬝ᵥ isKillingDistinct D.L ℤ *ᵥ b : ℤ) := by
  show cardIdentity_2 a ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ cardIdentity_2 b = _
  rw [castRingHomIdentity_8, ← cardIdentityCast]
  simp [dotProduct]
def mkCardIdentity (n : ℕ) : MatrixMvPolynomialCondition n ℤ →+ MatrixMvPolynomialCondition n ℝ := .mk' cardIdentity_2 fun _ _ => funext fun _ => by simp
def laurentSeries (n : ℕ) : AddSubgroup (MatrixMvPolynomialCondition n ℝ) := (mkCardIdentity n).range
theorem cardIdentityMemLaurentSeries (a : MatrixMvPolynomialCondition n ℤ) : cardIdentity_2 a ∈ laurentSeries n := ⟨a, rfl⟩
theorem laurentSeriesMembership : u ∈ laurentSeries D.n → v ∈ laurentSeries D.n → ⁅u, v⁆ ∈ laurentSeries D.n := by
  rintro ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨_, (cardIdentityIdentity_6 a b).symm⟩
theorem mIdentity : u ∈ laurentSeries D.n → v ∈ laurentSeries D.n → ∃ m : ℤ, mvPolynomialIff D u v = m := by
  rintro ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨_, cardIdentityIdentity_3 a b⟩
theorem laurentSeriesMembership_3 (A : FlipCondition n ℤ) {u : MatrixMvPolynomialCondition n ℝ} : u ∈ laurentSeries n → A.map (Int.cast : ℤ → ℝ) *ᵥ u ∈ laurentSeries n := by
  rintro ⟨a, rfl⟩
  exact ⟨_, cardIdentityCast A a⟩
theorem laurentSeriesMembership_2 {c : ℝ} (k : ∃ m : ℤ, c = m) {u : MatrixMvPolynomialCondition n ℝ} (a : u ∈ laurentSeries n) : c • u ∈ laurentSeries n := by
  obtain ⟨m, rfl⟩ := k
  rw [Int.cast_smul_eq_zsmul]
  exact zsmul_mem a m
theorem matrixIdentity_153 {t : FlipCondition n ℚ} {q : ℕ} (k : ∀ i j, (t i j).den ∣ q) : ∃ A : FlipCondition n ℤ, A.map (Int.cast : ℤ → ℝ) = (q : ℝ) • matrixInProof_6 t := by
  choose c hc using k
  refine ⟨of fun i j => (t i j).num * c i j, Matrix.ext fun i j => ?_⟩
  have : (((t i j).num * c i j : ℤ) : ℚ) = q * t i j := by
    rw [hc i j]
    push_cast
    rw [← Rat.den_mul_eq_num]
    ring
  show (((t i j).num * c i j : ℤ) : ℝ) = q * (t i j : ℝ)
  exact_mod_cast this
theorem matrixMemLaurentSeries {t : FlipCondition n ℚ} {q : ℕ} (k : ∀ i j, (t i j).den ∣ q) {u : MatrixMvPolynomialCondition n ℝ} (a : u ∈ laurentSeries n) : (q : ℝ) • matrixInProof_6 t *ᵥ u ∈ laurentSeries n := by
  obtain ⟨A, e⟩ := matrixIdentity_153 k
  rw [← smul_mulVec, ← e]
  exact laurentSeriesMembership_3 A a

def elimInProof_5 (P : memPts D.n) : Module.Basis (Fin D.n) ℝ (MatrixMvPolynomialCondition D.n ℝ) := .ofEquivFun (toLin'OfInv (idealIdentityIdentity P).1 (idealIdentityIdentity P).2)
theorem elimEqIdealIdentity (x : MatrixMvPolynomialCondition D.n ℝ) (i : Fin D.n) : (elimInProof_5 P).repr x i = (idealIdentity ℝ P⁻¹ *ᵥ x) i := rfl
theorem mvPolynomialInProof_199 (i : Fin D.n) : elimInProof_5 P i = idealIdentity ℝ P *ᵥ Pi.single i 1 := congrFun (Module.Basis.coe_ofEquivFun _) i
theorem elimEqCardIdentity (i : Fin D.n) : elimInProof_5 P i = cardIdentity_2 (P.1ᵀ i) := (mvPolynomialInProof_199 i).trans (funext fun j => by simp)
theorem elimMemLaurentSeries (i : Fin D.n) : elimInProof_5 P i ∈ laurentSeries D.n := ⟨_, (elimEqCardIdentity i).symm⟩
theorem elimEqM (a : u ∈ laurentSeries D.n) (i : Fin D.n) : ∃ m : ℤ, (elimInProof_5 P).repr u i = m :=
  let ⟨b, e⟩ := laurentSeriesMembership_3 P⁻¹.1 a
  ⟨b i, (congrFun e i).symm.trans (cardIdentityIdentity_2 b i)⟩
theorem cardInProof_67 (γ : memPts D.n) (i : Fin D.n) : elimInProof_5 (γ * P) i = idealIdentity ℝ γ *ᵥ elimInProof_5 P i := by rw [mvPolynomialInProof_199, mvPolynomialInProof_199, mulVec_mulVec, idealIdentityIdentity_2]
theorem boundedDegreeLeRfl (c : MatrixMvPolynomialCondition D.n ℝ) : idealIdentity ℝ P *ᵥ c = ∑ i, c i • elimInProof_5 P i := by
  rw [← (elimInProof_5 P).sum_repr (idealIdentity ℝ P *ᵥ c)]
  simp only [elimEqIdealIdentity, mulVec_mulVec, (idealIdentityIdentity P).2, one_mulVec]
def totalDegreeEqElim (P : memPts D.n) (i : Fin D.n) : MatrixMvPolynomialCondition D.n ℝ := cardIdentity_2 ((isKillingDistinct D.L ℤ).adjugate *ᵥ P⁻¹.1 i)
def matrixIdentity_10 (D : Dt) : ℝ := ((isKillingDistinct D.L ℤ).det : ℤ)
theorem detIdentity_8 : matrixIdentity_10 D = (isKillingDistinct D.L ℝ).det := (Int.castRingHom ℝ).map_det _
theorem matrixIdentityNeZero_2 : matrixIdentity_10 D ≠ 0 := detIdentity_8.trans_ne (detNeZero D.mem)
theorem matrixIdentityIdentity_6 (x : MatrixMvPolynomialCondition D.n ℝ) (i : Fin D.n) : mvPolynomialIff D x (totalDegreeEqElim P i) = matrixIdentity_10 D * (elimInProof_5 P).repr x i := by
  rw [elimEqIdealIdentity]
  show x ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ cardIdentity_2 _ = _
  rw [castRingHomIdentity_8, ← cardIdentityCast, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  simp only [dotProduct, mulVec, matrixIdentity_10, Finset.mul_sum, cardIdentityIdentity_2, Pi.smul_apply, smul_eq_mul, Int.cast_mul, map_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem colIdentityVecMulTransposeEq (a : N.IsUnitCondition D g) (u v : MatrixMvPolynomialCondition D.n ℝ) : g *ᵥ ⁅u, v⁆ = ⁅g *ᵥ u, g *ᵥ v⁆ := MvPolynomialIsHomogeneousCondition.colIdentity a.2 u v
theorem vecMulTransposeDotProductMulVecEq_3 (a : N.IsUnitCondition D g) (u v : MatrixMvPolynomialCondition D.n ℝ) : mvPolynomialIff D (g *ᵥ u) (g *ᵥ v) = mvPolynomialIff D u v := by
  show (g *ᵥ u) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ g *ᵥ v = u ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v
  rw [← vecMul_transpose _ u, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, MvPolynomialIsHomogeneousCondition.isKillingDistinct a.2 (mul_nonsing_inv _ a.1)]
theorem mulVecAddMulVecSmulEq (a : N.IsUnitCondition D g) (y v : MatrixMvPolynomialCondition D.n ℝ) : matrixGtEval D (g *ᵥ y) (g *ᵥ v) = g *ᵥ matrixGtEval D y v := by
  rw [(denProdPos D).polynomialMvPolynomial, (denProdPos D).polynomialMvPolynomial, mulVec_add, mulVec_smul, colIdentityVecMulTransposeEq a, colIdentityVecMulTransposeEq a]
theorem idealIdentityMulVecMulVecEq (a : N.IsUnitCondition D g) (y u v : MatrixMvPolynomialCondition D.n ℝ) : 𝐐[D, g *ᵥ y] (g *ᵥ u) (g *ᵥ v) = 𝐐[D, y] u v := by
  rw [AddSubgroupIsOpenDifferentiableOn.idealIdentity_4, AddSubgroupIsOpenDifferentiableOn.idealIdentity_4, mulVecAddMulVecSmulEq a, vecMulTransposeDotProductMulVecEq_3 a]
theorem vIdentity_43 (a : N.IsUnitCondition D g) (v : MatrixMvPolynomialCondition D.n ℝ) : ∃ u, g *ᵥ u = v := ⟨g⁻¹ *ᵥ v, by rw [mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec]⟩
theorem subringMatrix_3 {l : FlipCondition D.n ℚ} (a : D.subsemiringDep D l) : AutomorphicForms.StarCastGtCondition D (matrixInProof_6 l) :=
  ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (bijectiveSubsetMatrix a).1.1), matrixIdentity_14 a.2.2⟩, a.2.2.2⟩
theorem subringIdealIdentity {M : ℕ} {γ : memPts D.n} (a : γ ∈ D.subMembership M) : AutomorphicForms.StarCastGtCondition D (idealIdentity ℝ γ) :=
  have b := ((canonicalHeights D M).1 γ).1 a
  ⟨⟨isUnit_det_of_right_inverse (idealIdentityIdentity γ).1, idealIdentityIdentity_3 b.1⟩, fun _ => TorCondition.aevalMemO b.1⟩

theorem negMulNegMulAssocLe (h : y ∈ pts D.L) : 𝐐[D, y] y y ≤ D.n := by
  obtain ⟨k, a, b⟩ := R.cardEqK (e := -(ad D.L ℝ y * ad D.L ℝ y)) (by
    rw [neg_mul_neg, mul_assoc, ← pow_three, h.1, mul_neg])
  rw [AddSubgroupIsOpenDifferentiableOn.idealIdentity_4, show matrixGtEval D y y = y from matrixEqY, show mvPolynomialIff D y y = _ from traceIdentity y y, ← trace_neg, b]
  exact_mod_cast a.trans_eq (Fintype.card_fin _)
theorem aevalIdentity_5 {θ : MatrixMvPolynomialCondition D.n ℝ →ₗ[ℝ] MatrixMvPolynomialCondition D.n ℝ} (C : AddSubgroupIsOpenDifferentiableOn (mvPolynomialIff D) θ) (x v : MatrixMvPolynomialCondition D.n ℝ) :
    𝐐[D, x] v v ≤ (1 + 2 * matrixInProof_56 (mvPolynomialIff D) θ x x) * matrixInProof_56 (mvPolynomialIff D) θ v v := by
  have k : ∀ u, |mvPolynomialIff D u u| ≤ matrixInProof_56 (mvPolynomialIff D) θ u u := fun u => abs_le_of_sq_le_sq' ((C.matrixInProof_58 u u).trans_eq (pow_two _).symm) (C.valueNonneg_12 u) |> abs_le.2
  have e := C.fderivIdentity x v ⁅x, v⁆
  rw [AddSubgroupIsOpenDifferentiableOn.idealIdentity_4, (denProdPos D).polynomialMvPolynomial, map_add, map_smul, smul_eq_mul]
  linarith [abs_le.1 (k v), abs_le.1 (k ⁅x, v⁆), C.mvPowerSeriesDvdDiagonal x v]

variable (D) in
def MatrixEncardCondition (x : MatrixMvPolynomialCondition D.n ℝ) (P : memPts D.n) (T : ℝ) : Prop := x ∈ D.X ∧ 2 ≤ T ∧ ∀ i, 𝐐[D, x] (elimInProof_5 P i) (elimInProof_5 P i) ≤ T
theorem MatrixEncardCondition.maximalIdealIdentity (s : MatrixEncardCondition D x P T) {Z : ℕ} (l : T ≤ Z) : SecNilIsNilpotentSecData D Z x := ⟨s.1, fun a a0 => by
  have C := addBound_2 s.1
  obtain ⟨i, k⟩ : ∃ i, mvPolynomialIff D (elimInProof_5 P i) (cardIdentity_2 a) ≠ 0 := not_forall.1 fun z => a0 (injectiveCardIdentity ((C.mulEqZero fun u =>
    LinearMap.congr_fun ((elimInProof_5 P).ext (f₁ := (mvPolynomialIff D).flip (cardIdentity_2 a)) (f₂ := 0) z) u).trans (map_zero (mkCardIdentity _)).symm))
  exact (sq1Impl (mIdentity (elimMemLaurentSeries i) (cardIdentityMemLaurentSeries a)) k).trans ((C.matrixInProof_58 _ _).trans ((mul_le_mul_of_nonneg_right ((s.2.2 i).trans l)
    (C.valueNonneg_12 _)).trans_eq (congrArg _ (idealIdentity_4 _ _ _))))⟩
theorem canonicalHeights_27 {Z : ℕ} (s : SecNilIsNilpotentSecData D Z x) (a : u ∈ laurentSeries D.n) (z : u ≠ 0) : 1 ≤ Z * 𝐐[D, x] u u := by
  obtain ⟨b, rfl⟩ := a
  exact (s.2 b fun e => z (e ▸ map_zero _)).trans_eq (congrArg _ (idealIdentity_4 _ _ _).symm)
theorem MatrixEncardCondition.mono (s : MatrixEncardCondition D x P T) {T' : ℝ} (l : T ≤ T') : MatrixEncardCondition D x P T' := ⟨s.1, s.2.1.trans l, fun i => (s.2.2 i).trans l⟩
theorem diagonalLePow (h : x ∈ D.X) {A : ℝ} (k : ∀ i, (elimInProof_5 P).repr v i ^ 2 * 𝐐[D, x] (elimInProof_5 P i) (elimInProof_5 P i) ≤ A) :
    𝐐[D, x] v v ≤ D.n ^ 2 * A := by
  have := (addBound_2 h).matrixLeCard_4 (s := Finset.univ) fun i _ => (matrixIdentity_39 _ _).trans_le (k i)
  rwa [(elimInProof_5 P).sum_repr, Finset.card_univ, Fintype.card_fin] at this
def eeImpl (n : ℕ) : ℕ := 2 * (n * n) + 4 * n + 1
theorem MatrixEncardCondition.evalIdentity_3 (s : MatrixEncardCondition D x P T) (l : D.n ≤ n) : matrixIdentity_10 D ^ 2 ≤ T ^ eeImpl n ∧ ∀ i, 𝐐[D, x] (totalDegreeEqElim P i) (totalDegreeEqElim P i) ≤ T ^ eeImpl n := by
  have C := addBound_2 s.1
  have t := s.2.1
  obtain ⟨K, hK⟩ : ∃ K, K = (idealIdentity ℝ P)ᵀ * isKillingDistinct D.L ℝ * idealIdentity ℝ P := ⟨_, rfl⟩
  have mvPolynomialInProof : ∀ c j, (K *ᵥ c) j = mvPolynomialIff D (elimInProof_5 P j) (idealIdentity ℝ P *ᵥ c) := fun c j => by
    show _ = elimInProof_5 P j ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ _
    rw [mvPolynomialInProof_199, ← vecMul_transpose _ (Pi.single j 1), ← dotProduct_mulVec, single_dotProduct, one_mul, mulVec_mulVec,
      mulVec_mulVec, hK]
  have k1Impl : ∀ i j, |K i j| ≤ T := fun i j => by
    have := mvPolynomialInProof (Pi.single j 1) i
    rw [← mvPolynomialInProof_199, mulVec_single_one] at this
    refine abs_le.2 (abs_le_of_sq_le_sq' (((congrArg (· ^ 2) this).trans_le (C.matrixInProof_58 _ _)).trans ?_) (by linarith))
    exact (mul_le_mul (s.2.2 i) (s.2.2 j) (C.valueNonneg_12 _) (by linarith)).trans_eq (pow_two _).symm
  have k2Impl : K.det = matrixIdentity_10 D := by
    have : (idealIdentity ℝ P).det * (idealIdentity ℝ P).det = 1 := by
      rw [show (idealIdentity ℝ P).det = ((P.1.det : ℤ) : ℝ) from ((Int.castRingHom ℝ).map_det _).symm]
      exact_mod_cast Int.isUnit_mul_self ((isUnit_iff_isUnit_det _).1 P.isUnit)
    rw [hK, det_mul, det_mul, det_transpose, detIdentity_8, mul_right_comm, this, one_mul]
  have sq : ∀ r, |r| ≤ T ^ (n * n + n) → r ^ 2 ≤ T ^ (n * n + n + (n * n + n)) := fun r a => by
    rw [← sq_abs, pow_two]
    exact forallFinTwoSignIdentityMap t a a (abs_nonneg _)
  refine ⟨(sq _ (k2Impl ▸ detLePow_2 l t k1Impl)).trans (idealBound t (by rw [eeImpl]; omega)), fun i => ?_⟩
  have k3 : K *ᵥ idealIdentity ℝ P⁻¹ *ᵥ totalDegreeEqElim P i = matrixIdentity_10 D • Pi.single i 1 := funext fun j => by
    rw [mvPolynomialInProof, mulVec_mulVec, (idealIdentityIdentity P).1, one_mulVec, matrixIdentityIdentity_6, Module.Basis.repr_self, Finsupp.single_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul]
  replace k3 := congrArg (K.adjugate *ᵥ ·) k3
  simp only [mulVec_mulVec _ K.adjugate, adjugate_mul, k2Impl, smul_mulVec, one_mulVec, mulVec_smul, mulVec_single_one] at k3
  replace k3 := smul_right_injective _ matrixIdentityNeZero_2 k3
  refine (diagonalLePow s.1 (P := P) fun j => forallFinTwoSignIdentityMap t (sq _ ?_) ((s.2.2 j).trans_eq (pow_one T).symm) (C.valueNonneg_12 _)).trans
    ((forallFinTwoSignIdentityMap t ((pow_two _).trans_le (forallFinTwoSignIdentityMap t (powBoundInProof_40 l t) (powBoundInProof_40 l t) (Nat.cast_nonneg _))) le_rfl (by positivity)).trans
      (idealBound t (by rw [eeImpl]; omega)))
  rw [elimEqIdealIdentity, k3, col_apply, adjugate_apply]
  refine detLePow_2 l t fun a b => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by rw [abs_one]; linarith, by rw [abs_zero]; linarith, k1Impl a b]
theorem isTranscendenceBasisEqTrdeg (h : x ∈ D.X) (v : MatrixMvPolynomialCondition D.n ℝ) (i : Fin D.n) : (elimInProof_5 P).repr v i ^ 2 ≤ 𝐐[D, x] v v * 𝐐[D, x] (totalDegreeEqElim P i) (totalDegreeEqElim P i) := by
  refine le_trans ?_ ((addBound_2 h).matrixInProof_58 _ _)
  rw [matrixIdentityIdentity_6, mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg _) (sq1Impl ⟨_, rfl⟩ matrixIdentityNeZero_2)

def elimSubmodule (a : Fin n → ℤ) (o : Option (Fin n)) : ℤ := o.elim 0 a
theorem submoduleIdentity_40 (a : Option (Fin D.n) → ℤ) (b : ℤ) : submoduleInProof_2 (Wf P (a ∘ some) b) = submoduleInProof_29 (elimInProof_5 P) a b :=
  le_antisymm (submoduleIff.2 ((Submodule.span_le (p := N.endInProof.constantCoeffEqAdd (submoduleInProof_29 (elimInProof_5 P) a b))).2 (Set.image_subset_iff.2 fun i l =>
    (elimEqCardIdentity (P := P) i ▸ antitoneSubmodule l (submoduleMembership_8 i) : cardIdentity_2 (P.1ᵀ i) ∈ submoduleInProof_29 (elimInProof_5 P) a b))))
    (submoduleLeP fun i l => (elimEqCardIdentity (P := P) i).symm ▸ submoduleMembership (Submodule.subset_span ⟨i, l, rfl⟩))
theorem matrixMatrixEq_4 (φ : ℝ →ₗ[ℚ] ℚ) (x : MatrixMvPolynomialCondition D.n ℝ) (z : MatrixMvPolynomialCondition D.n ℚ) : (φ ∘ x) ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ z = φ (mvPolynomialIff D (isAdicCompleteIdeal z) x) := by
  have : isKillingDistinct D.L ℝ = matrixInProof_4 (isKillingDistinct D.L ℚ) := Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  show _ = φ (isAdicCompleteIdeal z ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ x)
  rw [traceIdentityTraceMulCommEq, ← matrixIdentity_24, this]
  simp only [dotProduct, map_sum, isAdicCompleteIdeal, ← Rat.smul_def, map_smul, smul_eq_mul, Function.comp_apply]
theorem dualIff {W : ℤ → CoeffConstantZeroCondition D.n} {V : ℤ → Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ)} (e : ∀ b, submoduleInProof_2 (W b) = V b) :
    N.filterPadicAlgCl D W ↔ dualNumber V ∧ Dual (mvPolynomialIff D) V := by
  obtain rfl := funext e
  have z : submoduleInProof_2 (⊥ : CoeffConstantZeroCondition D.n) = ⊥ := le_bot_iff.1 (submoduleIff.2 fun x (k : x = 0) => funext fun i => by simp [k, isAdicCompleteIdeal])
  have k : ∀ (S : CoeffConstantZeroCondition D.n) x, (∀ u ∈ submoduleInProof_2 S, mvPolynomialIff D u x = 0) ↔ ∀ u ∈ S, mvPolynomialIff D (isAdicCompleteIdeal u) x = 0 := fun S x =>
    submoduleIff (W := LinearMap.ker ((mvPolynomialIff D).flip x))
  have k' : ∀ u x, mvPolynomialIff D (isAdicCompleteIdeal u) (isAdicCompleteIdeal x) = 0 ↔ x ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ u = 0 := fun u x => by
    rw [show mvPolynomialIff D (isAdicCompleteIdeal u) (isAdicCompleteIdeal x) = _ from TorCondition.mulVecDotProductEq_3 u x, Rat.cast_eq_zero, traceIdentityTraceMulCommEq]
  refine ⟨fun F => ⟨⟨fun _ _ l => submoduleIff_2.2 (F.anti l), F.topIdentity.imp fun b a => ⟨by rw [a.1, z], by
    rw [a.2]; exact top_le_iff.1 fun _ _ => yMemSubmodule⟩, fun b c => submoduleMembership_3 fun x m x' m' => submoduleMembership (F.colIdentity b c x m x' m')⟩,
    fun b x => ⟨fun m => (k _ _).2 fun u a => submoduleIff (W := LinearMap.ker (mvPolynomialIff D (isAdicCompleteIdeal u))).2
      (fun w r => (k' _ _).2 ((F.dual b w).1 r u a)) m, fun a => toRMemSubmodule.2 fun φ => (F.dual b _).2 fun u m => by
        rw [matrixMatrixEq_4, a _ (submoduleMembership m), map_zero]⟩⟩, fun ⟨F, E⟩ => ⟨fun _ _ l => submoduleIff_2.1 (F.anti l), F.topIdentity.imp fun b a =>
    ⟨le_bot_iff.1 (submoduleIff_2.1 (a.1.le.trans bot_le)), top_le_iff.1 (submoduleIff_2.1 (le_top.trans a.2.ge))⟩,
    fun b c x m x' m' => submoduleIff_8.1 ((congrArg (· ∈ submoduleInProof_2 (W (b + c))) (matrixIdentityMapNegEq_2 x x')).mp (F.colIdentity b c _ (submoduleMembership m) _ (submoduleMembership m'))), fun b x =>
      submoduleIff_8.symm.trans ((E b _).trans ((k _ _).trans (forall₂_congr fun u _ => k' u x)))⟩⟩

theorem elimEqInl {T C : ℕ} (s : subringMvPolynomial D T C y x h) : ∃ P a ψ, TotalDegreeCondition (mvPolynomialIff D) (matrixGtEval D x) (elimInProof_5 P) a ψ h (C * Real.log T) ∧ MatrixEncardCondition D x P T ∧
    y = inlInProof D h x := by
  obtain ⟨⟨t, m, p, e⟩, P, a, ψ, F, k, z, g⟩ := s
  have w : ∀ b, submoduleInProof_2 (Wf P a b) = submoduleInProof_29 (elimInProof_5 P) (elimSubmodule a) b := submoduleIdentity_40 (elimSubmodule a)
  have r : ∀ i, elimSubmodule a i ∈ insert 0 (Set.range a) := fun i => i.rec (.inl rfl) fun i => .inr ⟨i, rfl⟩
  obtain ⟨hcoordEach, NumberFieldLamCondition⟩ := (dualIff w).1 F
  simp only [w, ← elimEqCardIdentity, matrixIdentity_37] at k
  exact ⟨P, elimSubmodule a, ψ, ⟨addBound_2 m.1, hcoordEach, NumberFieldLamCondition, (iffMulVecLinApplyMulVecNeg (yMemPts m.1)).1 p, fun i => (k i).2, ⟨rfl, z, by positivity⟩,
    fun i j => g _ (r i) _ (r j)⟩, ⟨m.1, by exact_mod_cast t, fun i => (k i).1⟩, e⟩

variable {a : Option (Fin D.n) → ℤ} {ψ : ℤ → ℝ} {γ : ℝ}
theorem inlIdentity_38 (p : matrixGtEval D x h = -h) (e : ⁅u, h⁆ = 0) : matrixGtEval D (inlInProof D u x) h = -h := by
  have k := (denProdPos D).mulEqDiagonal_2 u 0 h (e.trans (zero_smul _ _).symm)
  rw [Real.exp_zero, one_smul] at k
  simpa only [p, map_neg, k] using (denProdPos D).mapAddMapSmulEq u x h
variable (S : TotalDegreeCondition (mvPolynomialIff D) (matrixGtEval D x) (elimInProof_5 P) a ψ h γ)
include S
theorem valuationStrictBound (m : x ∈ D.X) (e : ⁅u, h⁆ = 0) : TotalDegreeCondition (mvPolynomialIff D) (matrixGtEval D (inlInProof D u x)) (elimInProof_5 P) a ψ h γ :=
  ⟨addBound_2 ((denProdPos D).mem _ _ m), S.F, S.D, inlIdentity_38 S.p e, S.triImpl, S.z, S.completionIdentity⟩
theorem totalDegreeIffEval {b : ℤ} (m : v ∈ submoduleInProof_29 (elimInProof_5 P) a b) {μ : ℝ} (k : ∀ i, b ≤ a i → μ ≤ ψ (a i)) :
    𝐐[D, inlInProof D h x] v v ≤ Real.exp (-μ) ^ 2 * 𝐐[D, x] v v := by
  have e := (denProdPos D).xMembership_11 h x (inlInProof D (-h) v) (inlInProof D (-h) v)
  rw [(denProdPos D).inv] at e
  refine e.trans_le (N.A.xIdentity_6 S.C S.F S.D (N.A.valueEqZero_7 S.C S.F S.D) (f := fun b => Real.exp (-ψ b))
    (fun b w r => (denProdPos D).mulEqDiagonal_2 _ _ _ (by rw [neg_lie, S.ac b w r, neg_smul])) m fun c r l => ?_)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 r
  gcongr
  exact k i l
theorem inlLeExp (i : Option (Fin D.n)) (m : v ∈ submoduleInProof_29 (elimInProof_5 P) a (a i)) :
    𝐐[D, inlInProof D h x] v v ≤ Real.exp (-ψ (a i)) ^ 2 * 𝐐[D, x] v v := totalDegreeIffEval S m fun _ => S.mono
theorem canonicalHeights_10 (m : x ∈ D.X) {A : ℝ} (k : ∀ i, Real.exp (ψ (a i)) ^ 2 ≤ A) (v : MatrixMvPolynomialCondition D.n ℝ) :
    𝐐[D, x] v v ≤ A * 𝐐[D, inlInProof D h x] v v := by
  have S' := valuationStrictBound S m (lie_self h)
  obtain ⟨B, -, t⟩ := S.F.topIdentity
  refine ((denProdPos D).xMembership_11 h x v v).ge.trans (N.A.xIdentity_6 S'.C S.F S.D (N.A.valueEqZero_7 S'.C S.F S.D) (f := fun b => Real.exp (ψ b))
    (fun b w r => (denProdPos D).mulEqDiagonal_2 _ _ _ (S'.ac b w r)) (t.ge trivial) fun c r _ => ?_)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 r
  exact k i
theorem submoduleMembership_55 (i : Fin D.n) : totalDegreeEqElim P i ∈ submoduleInProof_29 (elimInProof_5 P) a (-a (some i)) := (S.D _ _).2 fun u m => by
  rw [matrixIdentityIdentity_6, mul_eq_zero]
  exact .inr (by_contra fun z => absurd (bBound.1 m i z) (by omega))

end PureShimura.InvariantKernel.U
