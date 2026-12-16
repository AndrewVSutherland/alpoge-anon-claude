import P.SiegelModularVarieties.AnalyticDiscs.UniqCondition
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas.G
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section ring
variable {R : Type} [CommRing R]
def comapIffValuation_3 (A : matrixSymplecticGroup g R) : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g → R := fun p => A p.1 p.2
def detNeAlgebraMap (x : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g → R) : matrixSymplecticGroup g R := Matrix.of fun i j => x (i, j)
theorem evalIdentity_218 (v : DerivationConstLinOrdCases g R) (A : matrixSymplecticGroup g R) : comapIffValuation_3 (eNNRealIdentity v A) = v *ᵥ comapIffValuation_3 A := rfl
theorem mulMemP (v w : DerivationConstLinOrdCases g R) (Y : matrixSymplecticGroup g R) : eNNRealIdentity (v * w) Y = eNNRealIdentity v (eNNRealIdentity w Y) :=
  congrArg detNeAlgebraMap (Matrix.mulVec_mulVec (comapIffValuation_3 Y) v w).symm
theorem yIdentity_34 (Y : matrixSymplecticGroup g R) : eNNRealIdentity (1 : DerivationConstLinOrdCases g R) Y = Y := congrArg detNeAlgebraMap (Matrix.one_mulVec (comapIffValuation_3 Y))
theorem subIdentity_52 (v w : DerivationConstLinOrdCases g R) (Y : matrixSymplecticGroup g R) : eNNRealIdentity (v - w) Y = eNNRealIdentity v Y - eNNRealIdentity w Y :=
  congrArg detNeAlgebraMap (Matrix.sub_mulVec v w (comapIffValuation_3 Y))
theorem addIdentity_51 (v w : DerivationConstLinOrdCases g R) (Y : matrixSymplecticGroup g R) : eNNRealIdentity (v + w) Y = eNNRealIdentity v Y + eNNRealIdentity w Y :=
  congrArg detNeAlgebraMap (Matrix.add_mulVec v w (comapIffValuation_3 Y))
theorem powIdentity_11 (a : R) (v : DerivationConstLinOrdCases g R) (Y : matrixSymplecticGroup g R) : eNNRealIdentity (a • v) Y = a • eNNRealIdentity v Y :=
  congrArg detNeAlgebraMap (Matrix.smul_mulVec a v (comapIffValuation_3 Y))
theorem valueEqZero_271 (Y : matrixSymplecticGroup g R) : eNNRealIdentity (0 : DerivationConstLinOrdCases g R) Y = 0 := congrArg detNeAlgebraMap (Matrix.zero_mulVec (comapIffValuation_3 Y))
theorem vEqW_2 {v w : DerivationConstLinOrdCases g R} (h : ∀ Y, eNNRealIdentity v Y = eNNRealIdentity w Y) : v = w := by
  refine Matrix.ext_iff_mulVec.2 fun x => ?_
  exact congrArg comapIffValuation_3 (h (detNeAlgebraMap x))
theorem mulIdentity_130 (a b Y : matrixSymplecticGroup g R) : eNNRealIdentity (a ⊗ₖ b) Y = a * Y * bᵀ := by
  ext i j
  simp only [eNNRealIdentity, of_apply, kroneckerMap_apply, Fintype.sum_prod_type, Matrix.mul_apply, transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem mulIdentity_125 (x A : matrixSymplecticGroup g R) : eNNRealIdentity (kroneckerMapCast x) A = x * A - A * x := by
  rw [kroneckerMapCast, subIdentity_52, mulIdentity_130, mulIdentity_130]; simp
theorem kroneckerMapApplyOneApplyEq {S : Type} [CommRing S] (f : R →+* S) (v : DerivationConstLinOrdCases g R) (Y : matrixSymplecticGroup g R) :
    (eNNRealIdentity v Y).map f = eNNRealIdentity (v.map f) (Y.map f) := by
  ext i j; simp [eNNRealIdentity]
theorem kroneckerMapApplyOneApplyEq_2 {S : Type} [CommRing S] (f : R →+* S) (x : matrixSymplecticGroup g R) : (kroneckerMapCast x).map f = kroneckerMapCast (x.map f) := by
  ext p q
  simp [kroneckerMapCast, kroneckerMap_apply, one_apply, apply_ite f]
def matrixInProof_14 (R : Type) [CommRing R] : matrixSymplecticGroup g R →ₗ[R] DerivationConstLinOrdCases g R where
  toFun := kroneckerMapCast
  map_add' x y := vEqW_2 fun A => by simp only [addIdentity_51, mulIdentity_125]; noncomm_ring
  map_smul' a x := vEqW_2 fun A => by simp [powIdentity_11, mulIdentity_125, smul_sub]
theorem subIdentity_36 (x y : matrixSymplecticGroup g R) : kroneckerMapCast (x - y) = kroneckerMapCast x - kroneckerMapCast y := (matrixInProof_14 R).map_sub x y
theorem addIdentity_910 (x y : matrixSymplecticGroup g R) : kroneckerMapCast (x + y) = kroneckerMapCast x + kroneckerMapCast y := (matrixInProof_14 R).map_add x y
theorem matrixMapSmulEq_2 (a : R) (x : matrixSymplecticGroup g R) : kroneckerMapCast (a • x) = a • kroneckerMapCast x := (matrixInProof_14 R).map_smul a x
theorem mulIdentity_279 (x y : matrixSymplecticGroup g R) : kroneckerMapCast (x * y - y * x) = kroneckerMapCast x * kroneckerMapCast y - kroneckerMapCast y * kroneckerMapCast x :=
  vEqW_2 fun A => by simp only [subIdentity_52, mulMemP, mulIdentity_125]; noncomm_ring
theorem mulIdentity_55 (a b : matrixSymplecticGroup g R) (y : DerivationConstLinOrdCases g R) : Dd a b y = kroneckerMapCast a * y - y * kroneckerMapCast b := rfl
theorem subIdentity_12 (a b a' b' : matrixSymplecticGroup g R) : Dd (a - a') (b - b') = Dd a b - Dd a' b' := by
  ext1 y; simp only [LinearMap.sub_apply, mulIdentity_55, subIdentity_36]; noncomm_ring
theorem addEqZero_18 (a : matrixSymplecticGroup g R) (h : a * a = -1) : kroneckerMapCast a * kroneckerMapCast a * kroneckerMapCast a + 4 • kroneckerMapCast a = 0 :=
  vEqW_2 fun A => by
    have : (4 • kroneckerMapCast a : DerivationConstLinOrdCases g R) = kroneckerMapCast a + kroneckerMapCast a + kroneckerMapCast a + kroneckerMapCast a := by abel
    simp only [this, addIdentity_51, mulMemP, mulIdentity_125, valueEqZero_271]
    linear_combination (norm := noncomm_ring) h * a * A - 3 * h * A * a + 3 * a * A * h - A * a * h
theorem powEqZero_9 (a : matrixSymplecticGroup g R) (h : a * a = -1) : Dd a a * (Dd a a ^ 2 + 4) * (Dd a a ^ 2 + 16) = 0 := by
  have k := addEqZero_18 a h
  ext1 y
  simp only [Module.End.mul_apply, pow_two, LinearMap.add_apply, mulIdentity_55, Module.End.ofNat_apply,
    LinearMap.zero_apply]
  generalize kroneckerMapCast a = E at k
  linear_combination (norm := noncomm_ring) (E * E + 16) * k * y - 5 * E * k * y * E + 10 * k * y * E * E
    - y * (E * E + 16) * k + 5 * E * y * E * k - 10 * E * E * y * k
theorem castMatrixIdentity (γ δ : submoduleAddSubmonoid g) : castMatrix R (γ * δ) = castMatrix R γ * castMatrix R δ := Matrix.map_mul (f := Int.castRingHom R)
theorem castMatrixEqOne : castMatrix R (1 : submoduleAddSubmonoid g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem castMatrixEqOne_4 (γ : submoduleAddSubmonoid g) : castMatrix R γ * castMatrix R γ⁻¹ = 1 := by rw [← castMatrixIdentity, mul_inv_cancel, castMatrixEqOne]
theorem castMatrixEqOne_2 (γ : submoduleAddSubmonoid g) : castMatrix R γ⁻¹ * castMatrix R γ = 1 := by rw [← castMatrixIdentity, inv_mul_cancel, castMatrixEqOne]
theorem castMatrixIdentity_2 (γ : submoduleAddSubmonoid g) : (castMatrix R γ)⁻¹ = castMatrix R γ⁻¹ := Matrix.inv_eq_right_inv (castMatrixEqOne_4 γ)
theorem mulIdentity_111 (γ δ : submoduleAddSubmonoid g) (x : matrixSymplecticGroup g R) : castMatrixMatrix R (γ * δ) x = castMatrixMatrix R γ (castMatrixMatrix R δ x) := by
  simp only [castMatrixMatrix, _root_.mul_inv_rev, castMatrixIdentity, mul_assoc]
theorem xIdentity_13 (x : matrixSymplecticGroup g R) : castMatrixMatrix R (1 : submoduleAddSubmonoid g) x = x := by simp [castMatrixMatrix, castMatrixEqOne]
theorem mulIdentity_98 (γ : submoduleAddSubmonoid g) (x y : matrixSymplecticGroup g R) : castMatrixMatrix R γ (x * y) = castMatrixMatrix R γ x * castMatrixMatrix R γ y := by
  have := castMatrixEqOne_2 (R := R) γ
  simp only [castMatrixMatrix]
  linear_combination (norm := noncomm_ring) -(castMatrix R γ * x * this * y * castMatrix R γ⁻¹)
theorem subIdentity_25 (γ : submoduleAddSubmonoid g) (x y : matrixSymplecticGroup g R) : castMatrixMatrix R γ (x - y) = castMatrixMatrix R γ x - castMatrixMatrix R γ y := by
  simp only [castMatrixMatrix]; noncomm_ring
theorem xIdentity_20 (γ : submoduleAddSubmonoid g) (x : matrixSymplecticGroup g R) : castMatrixMatrix R γ (castMatrixMatrix R γ⁻¹ x) = x := by rw [← mulIdentity_111, mul_inv_cancel, xIdentity_13]
theorem xIdentity_18 (γ : submoduleAddSubmonoid g) (x : matrixSymplecticGroup g R) : castMatrixMatrix R γ⁻¹ (castMatrixMatrix R γ x) = x := by rw [← mulIdentity_111, inv_mul_cancel, xIdentity_13]
theorem castInProof_16 (γ : submoduleAddSubmonoid g) (A : matrixSymplecticGroup g R) : eNNRealIdentity ((kroneckerMapCast_2 γ).map (Int.cast : ℤ → R)) A = castMatrixMatrix R γ A := by
  have : (kroneckerMapCast_2 γ).map (Int.cast : ℤ → R) = castMatrix R γ ⊗ₖ (castMatrix R γ⁻¹)ᵀ := by
    ext p q; simp [kroneckerMapCast_2, castMatrix, kroneckerMap_apply]
  rw [this, mulIdentity_130, transpose_transpose]; rfl
theorem castInProof_83 (γ : submoduleAddSubmonoid g) (A : matrixSymplecticGroup g R) :
    (kroneckerMapCast_2 γ).map (Int.cast : ℤ → R) * kroneckerMapCast A = kroneckerMapCast (castMatrixMatrix R γ A) * (kroneckerMapCast_2 γ).map (Int.cast : ℤ → R) :=
  vEqW_2 fun Y => by simp only [mulMemP, mulIdentity_125, castInProof_16, subIdentity_25, mulIdentity_98]
theorem castMatrixEqMatrix (γ : submoduleAddSubmonoid g) : (castMatrix R γ)ᵀ * J (Fin g) R * castMatrix R γ = J (Fin g) R := by
  have h := congrArg (fun M : matrixSymplecticGroup g ℤ => M.map (Int.castRingHom R)) (SymplecticGroup.mem_iff'.1 γ.2)
  simp only [Matrix.map_mul, transpose_map] at h
  have hJImpl : (J (Fin g) ℤ).map (Int.castRingHom R) = J (Fin g) R := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [hJImpl] at h; exact h
theorem transposeTransposeMul (γ : submoduleAddSubmonoid g) (x : matrixSymplecticGroup g R) (h : SubringIsHomogeneousOneData x) : SubringIsHomogeneousOneData (castMatrixMatrix R γ x) := by
  have h1 := castMatrixEqMatrix (R := R) γ
  have h2 := castMatrixEqOne_4 (R := R) γ
  have h3 := congrArg transpose h2
  rw [transpose_mul, transpose_one] at h3
  simp only [SubringIsHomogeneousOneData, castMatrixMatrix, transpose_mul] at h ⊢
  generalize castMatrix R γ⁻¹ = b at *
  generalize castMatrix R γ = a at *
  linear_combination (norm := noncomm_ring) bᵀ * h * b + bᵀ * xᵀ * h1 * b + bᵀ * h1 * x * b
    - bᵀ * xᵀ * aᵀ * J (Fin g) R * h2 - h3 * J (Fin g) R * a * x * b
theorem transposeSubLinearCombination {x y : matrixSymplecticGroup g R} (h : SubringIsHomogeneousOneData x) (k : SubringIsHomogeneousOneData y) : SubringIsHomogeneousOneData (x - y) := by
  simp only [SubringIsHomogeneousOneData, transpose_sub] at h k ⊢
  linear_combination (norm := noncomm_ring) h - k
end ring

theorem mulIdentity_89 (γ δ : submoduleAddSubmonoid g) : kroneckerMapCast_2 (γ * δ) = kroneckerMapCast_2 γ * kroneckerMapCast_2 δ := by
  simp only [kroneckerMapCast_2, ← mul_kronecker_mul, _root_.mul_inv_rev, Submonoid.coe_mul, transpose_mul]
theorem oneIdentity_74 : kroneckerMapCast_2 (1 : submoduleAddSubmonoid g) = 1 := by simp [kroneckerMapCast_2]
theorem mulEqOne_61 (γ : submoduleAddSubmonoid g) : kroneckerMapCast_2 γ * kroneckerMapCast_2 γ⁻¹ = 1 := by rw [← mulIdentity_89, mul_inv_cancel, oneIdentity_74]
theorem mulEqOne_30 (γ : submoduleAddSubmonoid g) : kroneckerMapCast_2 γ⁻¹ * kroneckerMapCast_2 γ = 1 := by rw [← mulIdentity_89, inv_mul_cancel, oneIdentity_74]
theorem mulIdentity_252 (γ : submoduleAddSubmonoid g) (A : matrixSymplecticGroup g ℤ) : eNNRealIdentity (kroneckerMapCast_2 γ) A = γ.1 * A * (γ⁻¹).1 := by
  rw [kroneckerMapCast_2, mulIdentity_130, transpose_transpose]
theorem mulEqOne_28 (γ : submoduleAddSubmonoid g) : γ.1 * (γ⁻¹).1 = 1 := by rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl
theorem mulEqOne_33 (γ : submoduleAddSubmonoid g) : (γ⁻¹).1 * γ.1 = 1 := by rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl
theorem mulIdentity_179 (γ : submoduleAddSubmonoid g) (x : matrixSymplecticGroup g ℤ) : kroneckerMapCast_2 γ * kroneckerMapCast x * kroneckerMapCast_2 γ⁻¹ = kroneckerMapCast (γ.1 * x * (γ⁻¹).1) :=
  vEqW_2 fun A => by
    have h := mulEqOne_28 γ
    simp only [mulMemP, mulIdentity_125, mulIdentity_252, inv_inv]
    linear_combination (norm := noncomm_ring) γ.1 * x * (γ⁻¹).1 * A * h - h * A * γ.1 * x * (γ⁻¹).1
section natDegreeBound
variable {m n k : Type} {l : ℕ}
theorem matrixMulApply_2 [Fintype n] (x : Matrix m n ℤ) {y : Matrix n k ℤ} (h : Dv l y) : Dv l (x * y) :=
  fun a b => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun c _ => (h c b).mul_left _
theorem matrixMulApply [Fintype n] {x : Matrix m n ℤ} (h : Dv l x) (y : Matrix n k ℤ) : Dv l (x * y) :=
  fun a b => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun c _ => (h a c).mul_right _
theorem matrixNegRight {x y : Matrix m n ℤ} (h : Dv l x) (h' : Dv l y) : Dv l (x + y) := fun a b => (h a b).add (h' a b)
theorem subEqEval_2 {x y : Matrix m n ℤ} (h : Dv l x) (h' : Dv l y) : Dv l (x - y) := fun a b => (h a b).sub (h' a b)
theorem negRightCoreCondition {x : Matrix m n ℤ} (h : Dv l x) : Dv l (-x) := fun a b => (h a b).neg_right
end natDegreeBound
theorem coreCondition_10 {N : ℕ} (γ : submoduleAddSubmonoid g) (h : CoreCondition N γ.1 1) : CoreCondition N (γ⁻¹).1 1 := by
  have : (γ⁻¹).1 - 1 = -((γ⁻¹).1 * (γ.1 - 1)) := by rw [mul_sub, mulEqOne_33]; simp
  have h2 : Dv N ((γ⁻¹).1 - 1) := this ▸ negRightCoreCondition (matrixMulApply_2 _ h)
  exact h2
theorem oneKroneckerOneMatrix (γ : submoduleAddSubmonoid g) (h : CoreCondition 4 γ.1 1) : Dv 4 (kroneckerMapCast_2 γ - 1) := by
  intro p q
  have e : (kroneckerMapCast_2 γ - 1) p q = (γ.1 - 1) p.1 q.1 * (γ⁻¹).1 q.2 p.2 + (1 : matrixSymplecticGroup g ℤ) p.1 q.1 * ((γ⁻¹).1 - 1) q.2 p.2 := by
    rw [← one_kronecker_one]
    simp only [kroneckerMapCast_2, Matrix.sub_apply, kroneckerMap_apply, transpose_apply, one_apply, eq_comm (a := q.2)]
    ring
  rw [e]
  exact ((h _ _).mul_right _).add ((coreCondition_10 γ h _ _).mul_left _)
theorem spanInsertIdentity (x y : DerivationConstLinOrdCases g ℤ) : spanInsert (x * y) = spanInsert x * spanInsert y := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem spanInsertIdentity_3 (x y : DerivationConstLinOrdCases g ℤ) : spanInsert (x - y) = spanInsert x - spanInsert y := by ext; simp [spanInsert]
theorem spanInsertEqOne : spanInsert (1 : DerivationConstLinOrdCases g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem toRDerivation (x : matrixSymplecticGroup g ℤ) : toR (derivationInProof x) = x.map (Int.cast : ℤ → ℝ) := by ext; simp [toR, derivationInProof]
theorem spanInsertCast (x : matrixSymplecticGroup g ℤ) : spanInsert (kroneckerMapCast x) = kroneckerMapCast (x.map (Int.cast : ℤ → ℝ)) := kroneckerMapApplyOneApplyEq_2 (Int.castRingHom ℝ) x
theorem spanInsertIdentity_4 (γ : submoduleAddSubmonoid g) (A : matrixSymplecticGroup g ℝ) : spanInsert (kroneckerMapCast_2 γ) * kroneckerMapCast A = kroneckerMapCast (castMatrixMatrix ℝ γ A) * spanInsert (kroneckerMapCast_2 γ) := castInProof_83 γ A
theorem spanInsertEqOne_2 (γ : submoduleAddSubmonoid g) : spanInsert (kroneckerMapCast_2 γ) * spanInsert (kroneckerMapCast_2 γ⁻¹) = 1 := by rw [← spanInsertIdentity, mulEqOne_61, spanInsertEqOne]
theorem spanInsertEqOne_3 (γ : submoduleAddSubmonoid g) : spanInsert (kroneckerMapCast_2 γ⁻¹) * spanInsert (kroneckerMapCast_2 γ) = 1 := by rw [← spanInsertIdentity, mulEqOne_30, spanInsertEqOne]
theorem spanInsertIdentity_2 (γ δ : submoduleAddSubmonoid g) (a b : matrixSymplecticGroup g ℝ) (y : DerivationConstLinOrdCases g ℝ) : Dd (castMatrixMatrix ℝ γ a) (castMatrixMatrix ℝ δ b) (spanInsert (kroneckerMapCast_2 γ) * y * spanInsert (kroneckerMapCast_2 δ⁻¹)) =
    spanInsert (kroneckerMapCast_2 γ) * Dd a b y * spanInsert (kroneckerMapCast_2 δ⁻¹) := by
  have h1 := spanInsertIdentity_4 γ a
  have h2 := spanInsertIdentity_4 δ⁻¹ (castMatrixMatrix ℝ δ b)
  rw [xIdentity_18] at h2
  simp only [mulIdentity_55]
  linear_combination (norm := noncomm_ring) -(h1 * y * spanInsert (kroneckerMapCast_2 δ⁻¹)) - spanInsert (kroneckerMapCast_2 γ) * y * h2
theorem toRIdentity (l2Impl : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) {τ : Pt g} (h : τ ∈ pNeEval g) :
    arithmeticActionImpl γ.1 τ ∈ pNeEval g ∧ ofRealIdentity (arithmeticActionImpl γ.1 τ) = castMatrixMatrix ℝ γ (ofRealIdentity τ) := by
  obtain ⟨a1, a2, -, a4Impl⟩ := l2Impl g
  obtain ⟨b1Impl, b2Impl, -⟩ := (a4Impl _ (a2 γ).1).2 τ h
  rw [a1, b2Impl, toRDerivation]
  exact ⟨b1Impl, congrArg (fun z => castMatrix ℝ γ * ofRealIdentity τ * z) (castMatrixIdentity_2 γ)⟩

theorem mulIdentityOneIdentity : CoreConditionSpanInsertCondition := fun _ => ⟨mulIdentity_89, oneIdentity_74, oneKroneckerOneMatrix, fun x => by rw [spanInsertCast, toRDerivation],
  fun x => kroneckerMapApplyOneApplyEq_2 ofRealHom x, fun R _ => ⟨mulMemP, fun _ _ => vEqW_2, mulIdentity_125,
    fun γ A => ⟨castInProof_16 γ A, castInProof_83 γ A⟩, ⟨matrixInProof_14 R, fun _ => rfl⟩, mulIdentity_279, powEqZero_9⟩⟩

section valuationLePow
variable {m n k R : Type} [SeminormedRing R] {a b : ℝ}
theorem xLePow {x : Matrix m n R} (h : Bd a x) (hab : a ≤ b) : Bd b x := fun i j => (h i j).trans hab
theorem cardInProof_3 [Fintype n] {x : Matrix m n R} {y : Matrix n k R} (h : Bd a x) (h' : Bd b y) :
    Bd (Fintype.card n * (a * b)) (x * y) := fun i j => by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * b) fun c _ => ?_).trans (by simp))
  exact (norm_mul_le _ _).trans (mul_le_mul (h _ _) (h' _ _) (norm_nonneg _) ((norm_nonneg _).trans (h i c)))
theorem powBoundInProof_75 {x y : Matrix m n R} (h : Bd a x) (h' : Bd b y) : Bd (a + b) (x + y) :=
  fun i j => (norm_add_le _ _).trans (add_le_add (h i j) (h' i j))
theorem normSubLeAddLeAdd {x y : Matrix m n R} (h : Bd a x) (h' : Bd b y) : Bd (a + b) (x - y) :=
  fun i j => (norm_sub_le _ _).trans (add_le_add (h i j) (h' i j))
theorem matrixNormOneClass {x : Matrix m n R} (h : Bd a x) : Bd a (-x) := fun i j => by simpa using h i j
theorem normOneClassMatrix {x : Matrix m n R} (h : Bd a x) : Bd a xᵀ := fun i j => h j i
theorem matrixInProof_122 [DecidableEq n] [NormOneClass R] : Bd 1 (1 : Matrix n n R) := fun i j => by
  rw [one_apply]; split_ifs <;> simp
theorem normMulLeMulLeMul {x : Matrix m m R} {y : Matrix n n R} (h : Bd a x) (h' : Bd b y) : Bd (a * b) (x ⊗ₖ y) :=
  fun p q => (norm_mul_le _ _).trans (mul_le_mul (h _ _) (h' _ _) (norm_nonneg _) ((norm_nonneg _).trans (h p.1 q.1)))
theorem iffCast {x : Matrix m n ℤ} : Bd a (x.map (Int.cast : ℤ → ℝ)) ↔ Bd a x := by
  simp only [Bd, map_apply, Int.norm_cast_real]
theorem ofRealIff {x : Matrix m n ℝ} : Bd a (x.map ofReal) ↔ Bd a x := by
  simp only [Bd, map_apply, Complex.norm_real]
end valuationLePow
theorem matrixPowBound {R : Type} [SeminormedCommRing R] [NormOneClass R] {a : ℝ} {x : matrixSymplecticGroup g R} (h : Bd a x) :
    Bd (2 * a) (kroneckerMapCast x) := xLePow (normSubLeAddLeAdd (normMulLeMulLeMul h matrixInProof_122) (normMulLeMulLeMul matrixInProof_122 (normOneClassMatrix h))) (by linarith)
theorem powBoundInProof_26 (C : ℝ) (k : ℕ) : ∃ c : ℕ, ∀ B : ℝ, 2 ≤ B → C * B ^ k ≤ B ^ c := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  refine ⟨n + k, fun B hB => ?_⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (hn.le.trans (pow_le_pow_left₀ (by norm_num) hB n)) (by positivity)

end SiegelModularVarieties.GaloisOrbitLemmas.G
