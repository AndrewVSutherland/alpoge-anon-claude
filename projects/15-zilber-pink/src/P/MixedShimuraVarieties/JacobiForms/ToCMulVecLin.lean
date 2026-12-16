import P.MixedShimuraVarieties.MixedShimuraData.BinaryPolynomial
import P.MixedShimuraVarieties.LieAlgebraLifts.Nonnegative
import P.MixedShimuraVarieties.CutOutByForms.ToRowsToR
import P.MixedShimuraVarieties.MixedShimuraData.AevalIdentity
import P.PureShimuraVarieties.HermitianSymmetricDomains.OfRealAmToLinearMap

set_option autoImplicit false
noncomputable section
namespace MixedShimura.EqTsubOfAddEqFromColsZeroTheory
open Matrix Complex PureShimura PureShimura.L MixedShimura.S MixedShimura.L SubmoduleFinAttributeCandData Module
open SiegelModularVarieties (Pt matrixSymplecticGroup matrixInProof_36 matrixInProof_37)
open OptimalSubvarieties (analyticAtIdentity coeffMembership toC LowLieCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem finrankIdentity {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] (f : V →ₗ[K] W)
    (E : Submodule K V) : finrank K (E.map f) + finrank K ↥(E ⊓ LinearMap.ker f) = finrank K E := by
  rw [← (f.domRestrict E).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
theorem finrankIdentity_16 {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] (f : V →ₗ[K] W)
    (E : Submodule K V) (h : ∀ x ∈ E, f x = 0 → x = 0) : finrank K (E.map f) = finrank K E := by
  rw [← finrankIdentity f E, show E ⊓ _ = ⊥ from eq_bot_iff.2 fun x k => h x k.1 k.2, finrank_bot, add_zero]
variable {n g r G : ℕ}
def ofRealIdentity (f : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] matrixSymplecticGroup G ℚ) : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] matrixSymplecticGroup G ℂ := Fintype.linearCombination ℂ fun i => toC (f (Pi.single i 1))
theorem piEqSumUnivMapSumEq_2 (f : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] matrixSymplecticGroup G ℚ) (φ : ℂ →ₗ[ℚ] ℚ) (μ : MatrixMvPolynomialCondition n ℂ) : (ofRealIdentity f μ).map φ = f (φ ∘ μ) := by
  rw [pi_eq_sum_univ' (φ ∘ μ), map_sum]
  ext i j
  simp [ofRealIdentity, Fintype.linearCombination_apply, Matrix.sum_apply, toC, OptimalSubvarieties.ModelSequenceOfBlowupsCondition.uniformPoints_19]
theorem mulCommMapSmulEq (φ : ℂ →ₗ[ℚ] ℚ) (x : MatrixMvPolynomialCondition n ℚ) : φ ∘ ofRealIdentity_3 ℂ x = φ 1 • x := funext fun i => by
  simpa [ofRealIdentity_3, mul_comm] using φ.map_smul (x i) 1
theorem mvPolynomialIdentity_144 (f : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] matrixSymplecticGroup G ℚ) (x : MatrixMvPolynomialCondition n ℚ) : ofRealIdentity f (ofRealIdentity_3 ℂ x) = mvPolynomialInProof_5 ℂ (f x) := mEqN fun φ => by
  rw [piEqSumUnivMapSumEq_2, mulCommMapSmulEq, map_smul, ← mvPolynomialIdentity_39, one_smul]
theorem mvPolynomialMatrixEq (φ : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (a : matrixSymplecticGroup g ℂ) (v : OptimalSubvarieties.subringInProof_9 g r ℂ) (S : OptimalSubvarieties.subalgebraInProof_3 r ℂ) :
    (analyticAtIdentity c a v S).map φ = analyticAtIdentity (φ c) (a.map φ) (v.map φ) (S.map φ) := by
  have : (vᵀ * J (Fin g) ℂ).map φ = (v.map φ)ᵀ * J (Fin g) ℚ := by
    rw [show J (Fin g) ℂ = mvPolynomialInProof_5 ℂ (J (Fin g) ℚ) from Matrix.ext fun i j => by
      rcases i with i | i <;> rcases j with j | j <;> simp [J, mvPolynomialInProof_5, one_apply, apply_ite], algebraMapEqMul_3]; rfl
  rw [analyticAtIdentity, analyticAtIdentity, ← this]
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (OptimalSubvarieties.e3Impl g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (OptimalSubvarieties.e3Impl g r).surjective j <;>
    simp [OptimalSubvarieties.detEqFromCols, one_apply, apply_ite φ]
theorem integralBoundLeLinearMap {U : CoeffConstantZeroCondition n} {V : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)} (h : ∀ u ∈ U, ofRealIdentity_3 ℂ u ∈ V) : integralBound U ≤ V :=
  Submodule.span_le.2 (Set.image_subset_iff.2 h)
theorem supportedMembership {U : CoeffConstantZeroCondition n} {u} (h : u ∈ U) : ofRealIdentity_3 ℂ u ∈ integralBound U := Submodule.subset_span ⟨u, h, rfl⟩
theorem xEqY_94 {x y : MatrixMvPolynomialCondition n ℂ} (h : I • x = I • y) : x = y := smul_right_injective _ I_ne_zero h
def E (M : FlipCondition n ℂ) : Submodule ℂ (MatrixMvPolynomialCondition n ℂ) := LinearMap.ker (M + 1).mulVecLin
theorem canonicalHeightsIdentity_2 {M : FlipCondition n ℂ} {x} : x ∈ E M ↔ M *ᵥ x = -x := by simp [E, add_eq_zero_iff_eq_neg]
def Q (M : FlipCondition n ℂ) (x : MatrixMvPolynomialCondition n ℂ) : MatrixMvPolynomialCondition n ℂ := (2 : ℂ)⁻¹ • (M *ᵥ M *ᵥ x - M *ᵥ x)
def ev (f : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] matrixSymplecticGroup G ℚ) (T : Pt G) : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] Pt G where
  toFun x := matrixInProof_36 T * ofRealIdentity f x * matrixInProof_37 T
  map_add' x y := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl
theorem algebraMapMemSubring (f : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] matrixSymplecticGroup G ℚ) (T : Pt G) (x : MatrixMvPolynomialCondition n ℚ) : ev f T (ofRealIdentity_3 ℂ x) = matrixInProof_36 T * toC (f x) * matrixInProof_37 T :=
  congrArg (fun A : matrixSymplecticGroup G ℂ => matrixInProof_36 T * A * matrixInProof_37 T) (mvPolynomialIdentity_144 f x)
theorem addEqZero_4 {T : Pt (g + r)} (d : (OptimalSubvarieties.vEqZero T).det ≠ 0) : OptimalSubvarieties.grImpl T * OptimalSubvarieties.grImpl T = -1 := by
  have : (fromBlocks (I • 1) 0 0 (-I • 1) : matrixSymplecticGroup (g + r) ℂ) * fromBlocks (I • 1) 0 0 (-I • 1) = -1 := by
    simp [fromBlocks_multiply, smul_smul, ← fromBlocks_one, fromBlocks_neg]
  rw [OptimalSubvarieties.grImpl, mul_assoc, mul_assoc, mul_assoc, nonsing_inv_mul_cancel_left _ _ d.isUnit, ← mul_assoc (fromBlocks _ _ _ _), this, neg_mul,
    one_mul, mul_neg, mul_nonsing_inv _ d.isUnit]
theorem gEqZero_2 {T : Pt (g + r)} (d : (OptimalSubvarieties.vEqZero T).det ≠ 0) {A : matrixSymplecticGroup (g + r) ℂ} (h : OptimalSubvarieties.grImpl T * A = A * OptimalSubvarieties.grImpl T - (2 * I) • A)
    (e : matrixInProof_36 T * A * matrixInProof_37 T = 0) : A = 0 := by
  obtain ⟨h1, h2⟩ := (OptimalSubvarieties.ModelSequenceOfBlowupsCondition.matrixIff_28 T _).1 ((OptimalSubvarieties.ModelSequenceOfBlowupsCondition.finsuppIdentity_27 d _).2 rfl)
  have a : A * matrixInProof_37 T = matrixInProof_37 T * (A * matrixInProof_37 T).toRows₂ := by
    rw [Matrix.mul_assoc, ← fromRows_toRows (A * matrixInProof_37 T), matrixInProof_36, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, add_neg_eq_zero] at e
    conv_rhs => rw [matrixInProof_37, fromRows_mul, Matrix.one_mul, ← matrixInProof_37, ← e, fromRows_toRows]
  have b : OptimalSubvarieties.grImpl T * (A * matrixInProof_37 T) = I • (A * matrixInProof_37 T) := by rw [a, ← Matrix.mul_assoc, h1, Matrix.smul_mul]
  rw [← Matrix.mul_assoc, h, Matrix.sub_mul, Matrix.mul_assoc, h1, Matrix.mul_smul, sub_eq_self, Matrix.smul_mul,
    smul_eq_zero_iff_right (by simp)] at b
  have c : OptimalSubvarieties.grImpl T * (A * OptimalSubvarieties.ModelSequenceOfBlowupsCondition.matrixInProof_2 T) = (-3 * I) • (A * OptimalSubvarieties.ModelSequenceOfBlowupsCondition.matrixInProof_2 T) := by
    rw [← Matrix.mul_assoc, h, Matrix.sub_mul, Matrix.mul_assoc, h2, Matrix.mul_smul, Matrix.smul_mul, ← sub_smul]; congr 1; ring
  have c' := congrArg (· * (A * OptimalSubvarieties.ModelSequenceOfBlowupsCondition.matrixInProof_2 T)) (addEqZero_4 d)
  simp only [Matrix.mul_assoc, Matrix.mul_smul, c, smul_smul, Matrix.neg_mul, Matrix.one_mul] at c'
  rw [← neg_one_smul ℂ (A * OptimalSubvarieties.ModelSequenceOfBlowupsCondition.matrixInProof_2 T), ← sub_eq_zero, ← sub_smul, smul_eq_zero_iff_right (by
    rw [show -3 * I * (-3 * I) - -1 = -8 by linear_combination 9 * I_mul_I]; simp)] at c'
  rw [← mul_nonsing_inv_cancel_right _ A d.isUnit, OptimalSubvarieties.ModelSequenceOfBlowupsCondition.charpolyIdentity_2, mul_fromCols, b, c', fromCols_zero, zero_mul]

variable {D : Datum n} {μ₀ μ ν : MatrixMvPolynomialCondition n ℂ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} (e : RankMatrixCondition D μ₀ r B 𝔲) {P : Matrix (Fin B.DsImpl.n) (Fin n) ℚ} {U : CoeffConstantZeroCondition n}
theorem mulVecMulVecColIdentityEq (x y : MatrixMvPolynomialCondition n ℚ) : e.α *ᵥ ad D.L ℚ x *ᵥ y = ad B.D.L ℚ (e.α *ᵥ x) *ᵥ e.α *ᵥ y := by
  rw [mulVec_mulVec, (e.colIdentity x).2.1, mulVec_mulVec]
theorem valueEqZero_759 {k : ℕ} {x : MatrixMvPolynomialCondition n ℚ} (h : x ∈ S.G D ℚ (k + 1)) : e.α *ᵥ x = 0 := by
  have o : ∀ j, ∀ u ∈ S.G D ℚ j, (e.α *ᵥ x) ⬝ᵥ isKillingDistinct B.D.L ℚ *ᵥ e.α *ᵥ u = 0 := fun j u t => by
    have := vecMulTransposeDotProductMulVecEq (L := B.D.L) (e.α *ᵥ D.w) (e.α *ᵥ x) (e.α *ᵥ u)
    rw [← mulVecMulVecColIdentityEq, ← mulVecMulVecColIdentityEq, show ad D.L ℚ D.w *ᵥ x = _ from h, show ad D.L ℚ D.w *ᵥ u = _ from t, mulVec_smul, mulVec_smul, mulVec_smul,
      smul_dotProduct, dotProduct_smul, ← add_eq_zero_iff_eq_neg, ← add_smul] at this
    exact (smul_eq_zero.1 this).resolve_left (by positivity)
  refine eq_zero_of_vecMul_eq_zero (detNeZero B.D.mem) (funext fun i => ?_)
  obtain ⟨u, t⟩ := (Submodule.eq_top_of_finrank_eq (e.inj.1.trans (finrank_fin_fun ℚ).symm)).ge (Submodule.mem_top (x := Pi.single i 1))
  have : (e.α *ᵥ x) ⬝ᵥ isKillingDistinct B.D.L ℚ *ᵥ e.α *ᵥ u = 0 := by
    rw [← mulEqSubring (D := D) u]; simp only [mulVec_add, dotProduct_add, o _ _ (matrixEqZero_4 u), o _ _ (matrixEqOne_4 u), o _ _ (prodEqMul u), add_zero]
  rwa [show e.α *ᵥ u = _ from t, dotProduct_mulVec, dotProduct_single, mul_one] at this
theorem xEqZero_65 {x : MatrixMvPolynomialCondition n ℂ} (h : ofRealIdentity e.ρ x = 0) (k : mvPolynomialInProof_5 ℂ e.α *ᵥ x = 0) : x = 0 := xEqZero_5 fun φ => e.inj.2.1 _
  (by rw [← piEqSumUnivMapSumEq_2, h, Matrix.map_zero _ φ.map_zero]) (by rw [← castHomIdentity_2, k]; exact funext fun _ => φ.map_zero)
theorem mulIdentity_216 (x y : MatrixMvPolynomialCondition n ℂ) : ofRealIdentity e.ρ (ad D.L ℂ x *ᵥ y) = ofRealIdentity e.ρ x * ofRealIdentity e.ρ y - ofRealIdentity e.ρ y * ofRealIdentity e.ρ x :=
  integralBoundLeLinearMap (U := ⊤) (V := LinearMap.eqLocus (ofRealIdentity e.ρ ∘ₗ (ad D.L ℂ x).mulVecLin)
    ((LinearMap.mulLeft ℂ (ofRealIdentity e.ρ x) - LinearMap.mulRight ℂ (ofRealIdentity e.ρ x)) ∘ₗ ofRealIdentity e.ρ)) (fun u _ => mEqN fun φ => by
      show (ofRealIdentity e.ρ (ad D.L ℂ x *ᵥ _)).map φ = (_ * ofRealIdentity e.ρ _ - ofRealIdentity e.ρ _ * _).map φ
      rw [mvPolynomialIdentity_144, Matrix.map_sub _ φ.map_sub, algebraMapEqMul_3, algebraMapEqMul_2, piEqSumUnivMapSumEq_2, piEqSumUnivMapSumEq_2, ← (e.colIdentity _).2.2, ← S.matrixIdentityMapNegEq]
      exact congrArg _ (funext fun i => dotProductMulCommEq φ _ u)) (toCMemIntegralBound.2 fun _ => trivial)
theorem iffLieSubalgebraLieSpanLe (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) {A} : A ∈ (e.lieSubalgebraLieSpan U).1 ↔ ∃ x ∈ U, e.ρ x = A :=
  ⟨fun h => (LieSubalgebra.lieSpan_le (K := ⟨U.map e.ρ, by
    rintro _ _ ⟨x, a, rfl⟩ ⟨y, b, rfl⟩
    exact ⟨_, s x a y b, (e.colIdentity x).2.2 y⟩⟩)).2 (fun _ k => k) h, fun h => LieSubalgebra.subset_lieSpan h⟩
variable (P) in
def H : Matrix (Fin B.E.n) (Fin n) ℚ := of fun i => Sum.elim P e.α (B.e.symm i)
theorem mvPolynomialEqSubgroupZMod {R : Type} [Field R] (x : MatrixMvPolynomialCondition n R) : mvPolynomialInProof_5 R (H e P) *ᵥ x = AdelicGaloisAction.degreeOfEqMinpoly B.e (mvPolynomialInProof_5 R P *ᵥ x) (mvPolynomialInProof_5 R e.α *ᵥ x) := funext fun i => by
  obtain ⟨i | i, rfl⟩ := B.e.surjective i <;> simp only [AdelicGaloisAction.degreeOfEqMinpoly, H, mvPolynomialInProof_5, mulVec, dotProduct, map_apply, of_apply, Function.comp_apply,
    Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Matrix.row] <;> rfl
theorem inlIdentity_3 {R : Type} {x x' : MatrixMvPolynomialCondition B.DsImpl.n R} {y y' : MatrixMvPolynomialCondition B.D.n R} : AdelicGaloisAction.degreeOfEqMinpoly B.e x y = AdelicGaloisAction.degreeOfEqMinpoly B.e x' y' ↔ x = x' ∧ y = y' :=
  ⟨fun h => ⟨funext fun i => by simpa [AdelicGaloisAction.degreeOfEqMinpoly] using congrFun h (B.e (.inl i)), funext fun i => by
    simpa [AdelicGaloisAction.degreeOfEqMinpoly] using congrFun h (B.e (.inr i))⟩, fun h => by rw [h.1, h.2]⟩
theorem mvPolynomialIff_8 {R : Type} [Field R] {x : MatrixMvPolynomialCondition n R} : mvPolynomialInProof_5 R (H e P) *ᵥ x = 0 ↔ mvPolynomialInProof_5 R P *ᵥ x = 0 ∧ mvPolynomialInProof_5 R e.α *ᵥ x = 0 := by
  rw [mvPolynomialEqSubgroupZMod, ← inlIdentity_3, show AdelicGaloisAction.degreeOfEqMinpoly B.e (0 : MatrixMvPolynomialCondition _ R) 0 = 0 from funext fun i => by obtain ⟨i | i, rfl⟩ := B.e.surjective i <;> simp [AdelicGaloisAction.degreeOfEqMinpoly]]
theorem filterEqLab {z : B.P r} : comapIdentity (B.filterInProof_4 z) = I • mvPolynomialInProof_5 ℂ (H e P) *ᵥ ν ↔ comapIdentity (B.π (OptimalSubvarieties.rankLeMinpoly z.1)) = I • mvPolynomialInProof_5 ℂ P *ᵥ ν ∧ comapIdentity z.2 = I • mvPolynomialInProof_5 ℂ e.α *ᵥ ν := by
  rw [← mulVec_smul, ← mulVec_smul, ← mulVec_smul, mvPolynomialEqSubgroupZMod, ← inlIdentity_3, show comapIdentity (B.filterInProof_4 z) = AdelicGaloisAction.degreeOfEqMinpoly B.e (comapIdentity (B.π (OptimalSubvarieties.rankLeMinpoly z.1))) (comapIdentity z.2) from
    funext fun i => by obtain ⟨i | i, rfl⟩ := B.e.surjective i <;> simp [AdelicGaloisAction.degreeOfEqMinpoly, filterInProof_4, comapIdentity]]
variable (a : SubmoduleFrameSubalgebraEmbGraphData)
include a
theorem coeffMembershipIdentity_5 : ∃ P : Matrix (Fin B.DsImpl.n) (Fin n) ℚ, ∀ x, B.ρ (P *ᵥ x) = coeffMembership (e.ρ x) := by
  choose c h using fun i => (B.singleIdentity_6.2.1 _).1 (coeffMembership_3 a (e.colIdentity (Pi.single i 1)).1)
  refine ⟨(of c)ᵀ, fun x => ?_⟩
  rw [pi_eq_sum_univ' x]
  ext i j
  simp [mulVec_sum, mulVec_smul, Matrix.sum_apply, show ∀ k, (of c).row k = c k from fun _ => rfl, h, coeffMembership]
theorem expGt_5 (m : μ ∈ existsSurjectiveMapRingHom D μ₀ U) : ∃ w ∈ U, e.α *ᵥ w = 0 ∧ ∃ v S, e.ρ w = analyticAtIdentity (-1) 0 v S := by
  obtain ⟨k, k1Impl, k2Impl⟩ := (e.pt μ _).1 ⟨m.1, rfl⟩
  obtain ⟨ψ, h⟩ := Module.Projective.exists_dual_eq_one ℚ (show (-1 : ℝ) ≠ 0 by simp)
  let φ : ℂ →ₗ[ℚ] ℚ := ψ ∘ₗ imLm.restrictScalars ℚ
  refine ⟨φ ∘ ((2 * I) • μ), toCMemIntegralBound.1 ((integralBound U).smul_mem _ m.2) φ, ?_, ?_⟩
  · rw [← castHomIdentity_2, mulVec_smul, mul_smul, show I • mvPolynomialInProof_5 ℂ e.α *ᵥ μ = _ from k1Impl.symm]
    exact funext fun i => by simp [φ, comapIdentity]
  · rw [← piEqSumUnivMapSumEq_2, map_smul, show (2 * I) • ofRealIdentity e.ρ μ = _ from k2Impl.symm, (a.l.extInProof_9 g r _ k.1).2.2.1, mvPolynomialMatrixEq]
    refine ⟨_, _, congrFun₂ (congrArg₂ analyticAtIdentity ?_ (Matrix.ext fun i j => by simp [φ, OptimalSubvarieties.matrixInProof_12])) _ _⟩
    simpa [φ, neg_eq_iff_eq_neg] using h
theorem split (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (m : μ ∈ existsSurjectiveMapRingHom D μ₀ U) {d} (h : d ∈ U) (k : coeffMembership (e.ρ d) = 0) :
    ∃ d' ∈ U, e.ρ d' = 0 ∧ e.α *ᵥ d' = e.α *ᵥ d := by
  obtain ⟨w, w1Impl, w2Impl, v₀, S₀, submoduleExpSym⟩ := expGt_5 e a m
  obtain ⟨c, b, v, S, -, -, q⟩ := (aevalIff_7 a).1 (e.colIdentity d).1
  obtain rfl : b = 0 := (coeffMembershipEqB a c b v S).symm.trans (q ▸ k)
  have M := (a.l.extInProof_7 g r).1 ℚ
  have st : ∀ (t : ℚ), ∀ x ∈ U, ∀ v S, e.ρ x = analyticAtIdentity 0 0 v S → ∃ y ∈ U, e.α *ᵥ y = e.α *ᵥ x ∧
      e.ρ y = analyticAtIdentity 0 0 (v + t • v) (S + t • (OptimalSubvarieties.bkImpl v₀ v + (2 : ℚ) • S)) := fun t x u v S q =>
    ⟨x + t • ad D.L ℚ w *ᵥ x, add_mem u (U.smul_mem t (s w w1Impl x u)), by simp only [mulVec_add, mulVec_smul, mulVecMulVecColIdentityEq, w2Impl, valueEqZero]; simp, by
      rw [map_add, map_smul, (e.colIdentity w).2.2, q, submoduleExpSym, (M _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [SiegelModularVarieties.SubringIsHomogeneousOneData]) (by simp [SiegelModularVarieties.SubringIsHomogeneousOneData]),
        (M _ _ _ _ _ _ _ _ _).1]; simp⟩
  obtain ⟨x, x1, x2Impl, powBoundInProof_2⟩ := st (-1) _ (add_mem h (U.smul_mem c w1Impl)) (v + c • v₀) (S + c • S₀) (by
    rw [map_add, map_smul, q, submoduleExpSym, (M _ _ _ _ _ _ _ _ _).1]; simp)
  obtain ⟨y, y1Impl, y2, hRLeY⟩ := st (-2⁻¹) x x1 _ _ powBoundInProof_2
  refine ⟨y, y1Impl, hRLeY.trans (.trans ?_ ((M 0 0 (-1) 0 0 0 0 0 0).1.symm.trans (by simp))), by
    rw [y2, x2Impl, mulVec_add, mulVec_smul, w2Impl, smul_zero, add_zero]⟩
  simp only [neg_smul, one_smul, add_neg_cancel, smul_zero, neg_zero, add_zero, mul_zero, show OptimalSubvarieties.bkImpl v₀ 0 = 0 by simp [OptimalSubvarieties.bkImpl], zero_add,
    inv_smul_smul₀ (two_ne_zero' ℚ)]
variable (p : ∀ x, B.ρ (P *ᵥ x) = coeffMembership (e.ρ x))
include p
theorem mulIdentity_414 (x : MatrixMvPolynomialCondition n ℚ) : H e P * ad D.L ℚ x = ad B.E.L ℚ (H e P *ᵥ x) * H e P := aEqB_2 fun y => by
  have h := mvPolynomialEqSubgroupZMod (R := ℚ) e (P := P)
  simp only [mvPolynomialEqA] at h
  rw [← mulVec_mulVec, ← mulVec_mulVec, h, h, h, B.prodIdentity_2.1, mulVecMulVecColIdentityEq, show P *ᵥ ad D.L ℚ x *ᵥ y = ad B.DsImpl.L ℚ (P *ᵥ x) *ᵥ P *ᵥ y from
    B.singleIdentity_6.1 (by rw [B.singleIdentity_6.2.2.2.1, p, p, p, (e.colIdentity x).2.2]; exact coeffMembershipIdentity_13 a (e.colIdentity x).1 (e.colIdentity y).1)]
  simp [AdelicGaloisAction.fromBlocksIdentity, AdelicGaloisAction.degreeOfEqMinpoly, submatrix_mulVec_equiv, fromBlocks_mulVec, Function.comp_assoc]
theorem mvPolynomialIdentity_290 (x y : MatrixMvPolynomialCondition n ℂ) : mvPolynomialInProof_5 ℂ (H e P) *ᵥ ad D.L ℂ x *ᵥ y = ad B.E.L ℂ (mvPolynomialInProof_5 ℂ (H e P) *ᵥ x) *ᵥ mvPolynomialInProof_5 ℂ (H e P) *ᵥ y := by
  rw [mulVec_mulVec, mulVec_mulVec]
  exact congrArg (· *ᵥ y) (mEqN fun φ => by rw [algebraMapEqMul_2, algebraMapEqMul_3, S.matrixIdentityMapNegEq, S.matrixIdentityMapNegEq, castHomIdentity_2, mulIdentity_414 e a p])
omit a in
theorem mulVecLinIdentity : (e.lieSubalgebraLieSpan U).2 = U.map (H e P).mulVecLin := le_antisymm (Submodule.span_le.2 fun _ ⟨x, u, _, h, k⟩ =>
  ⟨x, u, (mvPolynomialEqSubgroupZMod e x).trans (by rw [k, B.singleIdentity_6.1 (h.trans (p x).symm)]; rfl)⟩) fun _ ⟨x, u, h⟩ =>
    Submodule.subset_span ⟨x, u, _, p x, h.symm.trans (mvPolynomialEqSubgroupZMod e x)⟩
theorem subEqUniv {T : Pt (g + r)} (k : T ∈ OptimalSubvarieties.detEqUniv g r) (h : OptimalSubvarieties.grImpl T = (2 * I) • ofRealIdentity e.ρ ν) : comapIdentity (B.π (OptimalSubvarieties.rankLeMinpoly T)) = I • mvPolynomialInProof_5 ℂ P *ᵥ ν := by
  have := congrArg coeffMembership h
  rw [(a.l.extInProof_9 g r _ k).2.2.1, ((a.l.extInProof_7 g r).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1, B.singleIdentity_6.2.2.2.2.2 (OptimalSubvarieties.rankLeMinpoly T) k.2, ← map_smul,
    show coeffMembership (ofRealIdentity e.ρ _) = ofRealIdentity B.ρ (mvPolynomialInProof_5 ℂ P *ᵥ ((2 * I) • ν)) from mEqN fun φ => by rw [piEqSumUnivMapSumEq_2, castHomIdentity_2, p, ← piEqSumUnivMapSumEq_2]; rfl,
    show OptimalSubvarieties.matrixInProof_12 _ = ofRealIdentity B.ρ ((2 : ℂ) • comapIdentity (B.π (OptimalSubvarieties.rankLeMinpoly T))) from Matrix.ext fun i j => by
      simp [OptimalSubvarieties.matrixInProof_12, ofRealIdentity, Fintype.linearCombination_apply, Matrix.sum_apply, comapIdentity, SiegelModularVarieties.toR, toC, Finset.mul_sum, mul_assoc], ← sub_eq_zero, ← map_sub] at this
  have := xEqZero_5 fun φ => B.singleIdentity_6.1 ((piEqSumUnivMapSumEq_2 B.ρ φ _).symm.trans (by rw [this, Matrix.map_zero _ φ.map_zero, map_zero]))
  rwa [mulVec_smul, mul_smul, ← smul_sub, smul_eq_zero_iff_right two_ne_zero, sub_eq_zero] at this
theorem comapIdentityIdentity_21 (m : μ ∈ hermitianDomain D μ₀) : e.σ μ ∈ B.X r ∧ OptimalSubvarieties.grImpl (e.σ μ).1 = (2 * I) • ofRealIdentity e.ρ μ ∧ comapIdentity (B.filterInProof_4 (e.σ μ)) = I • mvPolynomialInProof_5 ℂ (H e P) *ᵥ μ :=
  let ⟨k, k1Impl, k2Impl⟩ := (e.pt μ _).1 ⟨m, rfl⟩; ⟨k, k2Impl, (filterEqLab e).2 ⟨subEqUniv e a p k.1 k2Impl, k1Impl⟩⟩
theorem subIff_2 {l : B.L r} (m : μ ∈ hermitianDomain D μ₀) : IntegralIdentityLogCondition l (e.σ μ) ↔ (∀ A ∈ l.1, LowLieCondition A) ∧ B.E.Sub l.2 ∧
    μ ∈ integralBound (l.1.toSubmodule.comap e.ρ ⊓ l.2.comap (H e P).mulVecLin) := by
  obtain ⟨k, k1Impl, k2Impl⟩ := comapIdentityIdentity_21 e a p m
  have h1 : OptimalSubvarieties.grImpl (e.σ μ).1 ∈ OptimalSubvarieties.integralBound l.1 ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, e.ρ (φ ∘ μ) ∈ l.1 := by
    rw [k1Impl, Submodule.smul_mem_iff _ (by simp)]
    exact (OptimalSubvarieties.ModelSequenceOfBlowupsCondition.aevalIdentityIffValuationBound (U := l.1.toSubmodule)).trans (forall_congr' fun φ => by rw [piEqSumUnivMapSumEq_2]; rfl)
  have h2 : B.filterInProof_4 (e.σ μ) ∈ submoduleInProof_2 l.2 ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, H e P *ᵥ (φ ∘ μ) ∈ l.2 := by
    simp only [← LT.A.comapIdentityIffSubmodule, k2Impl, Submodule.smul_mem_iff _ I_ne_zero, toCMemIntegralBound, castHomIdentity_2]
  exact ⟨fun h => ⟨h.1.2.1, h.2.2.1, toCMemIntegralBound.2 fun φ => ⟨h1.1 h.1.2.2 φ, h2.1 h.2.2.2 φ⟩⟩, fun h => ⟨⟨k.1, h.1, h1.2 fun φ =>
    (toCMemIntegralBound.1 h.2.2 φ).1⟩, (B.prodIdentity_2.2.1 _ _).2 ⟨B.singleIdentity_6.2.2.2.2.1.mapsTo k.1.2, k.2⟩, h.2.1, h2.2 fun φ => (toCMemIntegralBound.1 h.2.2 φ).2⟩⟩
theorem subIffColIdentity (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (m : μ ∈ existsSurjectiveMapRingHom D μ₀ U) : IntegralIdentityLogCondition (e.lieSubalgebraLieSpan U) (e.σ μ) :=
  (subIff_2 e a p m.1).2 ⟨fun A h => let ⟨x, _, k⟩ := (iffLieSubalgebraLieSpanLe e s).1 h; k ▸ (e.colIdentity x).1, by
    rw [mulVecLinIdentity e p]
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, s x u y v, by simp only [mulVecLin_apply, mulVec_mulVec, mulIdentity_414 e a p]⟩,
  toCMemIntegralBound.2 fun φ => have u := toCMemIntegralBound.1 m.2 φ; ⟨(iffLieSubalgebraLieSpanLe e s).2 ⟨_, u, rfl⟩, (mulVecLinIdentity e p).ge ⟨_, u, rfl⟩⟩⟩
omit a p in
theorem integralBoundBound {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : integralBound (U.map A.mulVecLin) ≤ (integralBound U).map (mvPolynomialInProof_5 ℂ A).mulVecLin :=
  integralBoundLeLinearMap (by rintro _ ⟨x, u, rfl⟩; exact ⟨_, supportedMembership u, mvPolynomialIdentity_34 A x⟩)
theorem lift (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (m : μ ∈ existsSurjectiveMapRingHom D μ₀ U) {z} (h : IntegralIdentityLogCondition (e.lieSubalgebraLieSpan U) z) :
    z ∈ e.σ '' existsSurjectiveMapRingHom D μ₀ U := by
  obtain ⟨x, x1, x2Impl⟩ := (Submodule.span_le (p := (integralBound U).map (ofRealIdentity e.ρ))).2 (by
    rintro _ ⟨A, k, rfl⟩
    obtain ⟨x, u, rfl⟩ := (iffLieSubalgebraLieSpanLe e s).1 k
    exact ⟨_, supportedMembership u, mvPolynomialIdentity_144 _ x⟩) ((OptimalSubvarieties.integralBound _).smul_mem (2 * I)⁻¹ h.1.2.2)
  obtain ⟨y, y1Impl, y2⟩ := integralBoundBound _ (mulVecLinIdentity e p ▸ (integralBound _).smul_mem I⁻¹ (LT.A.comapIdentityIffSubmodule.2 h.2.2.2))
  rw [eq_inv_smul_iff₀ (by simp), eq_comm] at x2Impl y2
  replace y2 := (filterEqLab e).1 y2
  obtain ⟨k, ⟨k1Impl, k2Impl⟩, k3⟩ := integralBoundLeLinearMap (U := U ⊓ LinearMap.ker P.mulVecLin) (V := ((integralBound U ⊓ LinearMap.ker (ofRealIdentity e.ρ)).map (mvPolynomialInProof_5 ℂ e.α).mulVecLin).comap
    (mvPolynomialInProof_5 ℂ e.α).mulVecLin) (fun d u => let ⟨d', b, c, q⟩ := split e a s m u.1 (by rw [← p, show P *ᵥ d = 0 from u.2, map_zero])
      ⟨_, ⟨supportedMembership b, (mvPolynomialIdentity_144 _ d').trans (c ▸ Matrix.map_zero _ Rat.cast_zero)⟩, (mvPolynomialIdentity_34 _ d').trans (q ▸ (mvPolynomialIdentity_34 _ d).symm)⟩)
    (toCMemIntegralBound.2 fun φ => ⟨toCMemIntegralBound.1 (sub_mem x1 y1Impl) φ, (castHomIdentity_2 φ P _).symm.trans (by
      rw [mulVec_sub, smul_right_injective _ I_ne_zero ((subEqUniv e a p h.1.1 x2Impl).symm.trans y2.1), sub_self]
      exact funext fun _ => φ.map_zero)⟩)
  have := (e.pt (x - k) z).2 ⟨⟨h.1.1, ((B.prodIdentity_2.2.1 _ _).1 h.2.1).2⟩, y2.2.trans (congrArg _ (show _ = mvPolynomialInProof_5 ℂ e.α *ᵥ _ by
    rw [mulVec_sub, show mvPolynomialInProof_5 ℂ e.α *ᵥ k = mvPolynomialInProof_5 ℂ e.α *ᵥ _ from k3, mulVec_sub, sub_sub_cancel])),
    x2Impl.trans (congrArg _ (show _ = ofRealIdentity e.ρ _ by rw [map_sub, show ofRealIdentity e.ρ k = 0 from k2Impl, sub_zero]))⟩
  exact ⟨_, ⟨this.1, sub_mem x1 k1Impl⟩, this.2.symm⟩
variable (m : μ ∈ hermitianDomain D μ₀)
include m
theorem affineHeightEqLogHeight (x) : (2 * I) • ofRealIdentity e.ρ (ad D.L ℂ μ *ᵥ x) = OptimalSubvarieties.grImpl (e.σ μ).1 * ofRealIdentity e.ρ x - ofRealIdentity e.ρ x * OptimalSubvarieties.grImpl (e.σ μ).1 := by
  rw [mulIdentity_216, (comapIdentityIdentity_21 e a p m).2.1, smul_sub, smul_mul_assoc, mul_smul_comm]
theorem evalIdentity_22 (x) : ad B.E.L ℂ (comapIdentity (B.filterInProof_4 (e.σ μ))) *ᵥ mvPolynomialInProof_5 ℂ (H e P) *ᵥ x = I • mvPolynomialInProof_5 ℂ (H e P) *ᵥ ad D.L ℂ μ *ᵥ x := by
  rw [mvPolynomialIdentity_290 e a p, (comapIdentityIdentity_21 e a p m).2.2, matrixMapSmulEq, smul_mulVec]
theorem top : IntegralIdentityLogCondition (e.lieSubalgebraLieSpan ⊤) (e.σ μ) := subIffColIdentity e a p (fun _ _ _ _ => trivial) ⟨m, toCMemIntegralBound.2 fun _ => trivial⟩
theorem vandermondeGtDet : (OptimalSubvarieties.vEqZero (e.σ μ).1).det ≠ 0 := (a.l.extInProof_9 g r _ (comapIdentityIdentity_21 e a p m).1.1).1
theorem q1Impl (x) : Q (ad D.L ℂ μ) x ∈ E (ad D.L ℂ μ) := canonicalHeightsIdentity_2.2 (by
  suffices ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ x = ad D.L ℂ μ *ᵥ x by rw [Q, mulVec_smul, mulVec_sub, ← smul_neg, neg_sub, this]
  refine sub_eq_zero.1 (xEqZero_65 e ?_ ((mvPolynomialIff_8 e (P := P)).1 ?_).2)
  · have := addEqZero_4 (vandermondeGtDet e a p m)
    rw [(comapIdentityIdentity_21 e a p m).2.1, smul_mul_smul_comm, show 2 * I * (2 * I) = -4 by linear_combination 4 * I_mul_I, neg_smul, neg_inj,
      ← eq_inv_smul_iff₀ (by simp)] at this
    simp only [map_sub, mulIdentity_216, mul_sub, sub_mul, ← mul_assoc, this]
    simp only [mul_assoc, this, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  · have := congrArg (· *ᵥ mvPolynomialInProof_5 ℂ (H e P) *ᵥ x) (comapIdentityIdentity (connectedComponentIn_subset _ _ (top e a p m).2.1))
    simp only [pow_succ, pow_zero, one_mul, ← mulVec_mulVec, neg_mulVec, evalIdentity_22 e a p m, mulVec_smul] at this
    rw [smul_smul, I_mul_I, neg_one_smul, neg_inj] at this
    rw [mulVec_sub, xEqY_94 this, sub_self])
theorem q2Impl (x) : B.E.pm (B.filterInProof_4 (e.σ μ)) *ᵥ mvPolynomialInProof_5 ℂ (H e P) *ᵥ x = mvPolynomialInProof_5 ℂ (H e P) *ᵥ Q (ad D.L ℂ μ) x := by
  simp only [Q, Dt.pm, Dt.ofRealIdentity_2, pow_two, smul_mulVec, sub_mulVec, ← mulVec_mulVec, evalIdentity_22 e a p m, mulVec_smul, mulVec_sub, smul_smul, I_mul_I]
  module
theorem q3Impl (x) : ev e.ρ (e.σ μ).1 (ad D.L ℂ μ *ᵥ x) = -ev e.ρ (e.σ μ).1 x := (smul_right_inj (show 2 * I ≠ 0 by simp)).1 (by
  have d := vandermondeGtDet e a p m
  simp only [ev, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, affineHeightEqLogHeight e a p m, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, OptimalSubvarieties.ModelSequenceOfBlowupsCondition.matrixIdentity_719 d, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (OptimalSubvarieties.grImpl _), ((OptimalSubvarieties.ModelSequenceOfBlowupsCondition.matrixIff_28 _ _).1 ((OptimalSubvarieties.ModelSequenceOfBlowupsCondition.finsuppIdentity_27 d _).2 rfl)).1, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
  module)
theorem expIdentity_5 : B.E.slice (e.lieSubalgebraLieSpan ⊤).2 (B.filterInProof_4 (e.σ μ)) = (E (ad D.L ℂ μ)).map (mvPolynomialInProof_5 ℂ (H e P)).mulVecLin := by
  rw [mulVecLinIdentity e p]
  refine le_antisymm (fun y h => ?_) ?_
  · obtain ⟨x, -, rfl⟩ := integralBoundBound _ h.1
    obtain ⟨u, t⟩ := h.2
    refine ⟨_, q1Impl e a p m x, (q2Impl e a p m x).symm.trans ?_⟩
    simp only [mulVecLin_apply] at t ⊢
    rw [← t, mulVec_mulVec, mulIdentity_150 (connectedComponentIn_subset _ _ (top e a p m).2.1)]
  · rintro _ ⟨x, h, rfl⟩
    refine ⟨toCMemIntegralBound.2 fun φ => ⟨_, trivial, (castHomIdentity_2 φ _ x).symm⟩, _, (q2Impl e a p m x).trans (congrArg (mvPolynomialInProof_5 ℂ (H e P) *ᵥ ·) ?_)⟩
    simp only [Q, canonicalHeightsIdentity_2.1 h, mulVec_neg]; module
theorem e2 : OptimalSubvarieties.minpolyIdentity ((e.lieSubalgebraLieSpan ⊤).1 ⊓ nonnegativeInProof g r) (e.σ μ).1 =
    finrank ℂ ((E (ad D.L ℂ μ) ⊓ LinearMap.ker (mvPolynomialInProof_5 ℂ (H e P)).mulVecLin).map (ev e.ρ (e.σ μ).1)) := by
  have s : ∀ x ∈ (⊤ : CoeffConstantZeroCondition n), ∀ y ∈ (⊤ : CoeffConstantZeroCondition n), ad D.L ℚ x *ᵥ y ∈ (⊤ : CoeffConstantZeroCondition n) := fun _ _ _ _ => trivial
  refine congrArg (fun W : Submodule ℂ _ => finrank ℂ W) (le_antisymm (Submodule.span_le.2 ?_) (Submodule.map_le_iff_le_comap.2 fun x h =>
    integralBoundLeLinearMap (U := LinearMap.ker (H e P).mulVecLin) (fun u t => ?_) (toCMemIntegralBound.2 fun φ => (castHomIdentity_2 φ _ x).symm.trans ?_)))
  · rintro _ ⟨A, ⟨u, v⟩, rfl⟩
    obtain ⟨x, -, rfl⟩ := (iffLieSubalgebraLieSpanLe e s).1 u
    have v := ((nonnegativeIffMatrixDim a).1 v).2
    obtain ⟨y, -, y1Impl, y2⟩ := split e a s ⟨m, toCMemIntegralBound.2 fun _ => trivial⟩ trivial v
    have t : H e P *ᵥ (x - y) = 0 := (mvPolynomialIff_8 e (R := ℚ)).2 ⟨B.singleIdentity_6.1 (by rw [mvPolynomialEqA, p, map_sub, y1Impl, sub_zero, v, map_zero]), by
      rw [mvPolynomialEqA, mulVec_sub, y2, sub_self]⟩
    refine ⟨_, ⟨q1Impl e a p m (ofRealIdentity_3 ℂ (x - y)), (q2Impl e a p m _).symm.trans (by rw [mvPolynomialIdentity_34, t]; simp [← Pi.zero_def])⟩, ?_⟩
    rw [Q, map_smul, map_sub, q3Impl e a p m, q3Impl e a p m, algebraMapMemSubring, map_sub, y1Impl, sub_zero]
    beta_reduce
    module
  · exact Submodule.subset_span ⟨e.ρ u, ⟨(iffLieSubalgebraLieSpanLe e s).2 ⟨u, trivial, rfl⟩, (nonnegativeIffMatrixDim a).2 ⟨(e.colIdentity u).1, by
      rw [← p, show P *ᵥ u = 0 from ((mvPolynomialIff_8 e (R := ℚ)).1 t).1, map_zero]⟩⟩, (algebraMapMemSubring _ _ u).symm⟩
  · rw [show mvPolynomialInProof_5 ℂ (H e P) *ᵥ x = 0 from h.2]; exact funext fun _ => φ.map_zero
theorem dim (addBound_3 : F.LieSubmoduleCondition) : minpolyIdentity (e.lieSubalgebraLieSpan ⊤) (e.σ μ) = n - (ad D.L ℂ μ + 1).rank := by
  have u : (e.lieSubalgebraLieSpan ⊤).2 ≤ Submodule.span ℚ {b | ∃ A ∈ (e.lieSubalgebraLieSpan ⊤).1, coeffMembership A = B.ρ fun i => b (B.e (.inl i))} := by
    rw [mulVecLinIdentity e p]
    rintro _ ⟨x, -, rfl⟩
    exact Submodule.subset_span ⟨_, (iffLieSubalgebraLieSpanLe e (U := ⊤) fun _ _ _ _ => trivial).2 ⟨x, trivial, rfl⟩, (p x).symm.trans (congrArg _ (funext fun i => by
      rw [mulVecLin_apply, show H e P *ᵥ x = _ from mvPolynomialEqSubgroupZMod (R := ℚ) e x]; simp [AdelicGaloisAction.degreeOfEqMinpoly, mvPolynomialEqA]))⟩
  have v := finrankIdentity_16 (ev e.ρ (e.σ μ).1) (E (ad D.L ℂ μ) ⊓ LinearMap.ker (mvPolynomialInProof_5 ℂ (H e P)).mulVecLin) fun x h z => xEqZero_65 e (gEqZero_2 (vandermondeGtDet e a p m) (by
    have := affineHeightEqLogHeight e a p m x
    rw [canonicalHeightsIdentity_2.1 h.1, map_neg, smul_neg] at this
    rw [sub_eq_add_neg, this, add_sub_cancel]) z) ((mvPolynomialIff_8 e).1 h.2).2
  have w := (ad D.L ℂ μ + 1).mulVecLin.finrank_range_add_finrank_ker.trans (finrank_fin_fun ℂ)
  rw [minpolyIdentity, inf_eq_left.2 u, ← (addBound_3 _ _ _ (submoduleSpanInduction (top e a p m).2)).2.2.2.2.2.2.1, expIdentity_5 e a p m, ← nonnegativeInProof, e2 e a p m, v, add_comm, finrankIdentity]
  exact eq_tsub_of_add_eq ((add_comm _ _).trans w)
omit p e m
theorem normBoundInProof_55 (x : LieCanonicalHeightsAddBoundGraphData) (l1 : LieMinpolyIdentityCondition) : IsAlgClosedDenCondition := by
  intro n D μ₀ m g r B 𝔲 e
  obtain ⟨P, p⟩ := coeffMembershipIdentity_5 e a
  have M := a.l.extInProof_7 g r
  have u0 : ∀ y ∈ D.u, e.α *ᵥ y = 0 := fun y h => valueEqZero_759 e (k := 1) (D.low h)
  refine ⟨dim e a p (mem_connectedComponentIn m) x.addBound_3, ?_, fun U s μ h => ⟨subIffColIdentity e a p s h, fun k A u => ?_, Set.ext fun z =>
    ((((l1 g r B).2 _ _).1 (subIffColIdentity e a p s h)).2 z).trans ⟨lift e a p s h, fun ⟨ν, b, c⟩ => c ▸ subIffColIdentity e a p s b⟩⟩, fun l μ h k u => ?_⟩
  · have z : analyticAtIdentity 0 0 0 0 = (0 : matrixSymplecticGroup (g + r) ℚ) := by simpa using (M.1 ℚ 0 0 (-1) 0 0 0 0 0 0).1.symm
    let f : OptimalSubvarieties.subalgebraInProof_3 r ℚ →ₗ[ℚ] matrixSymplecticGroup (g + r) ℚ :=
      { toFun := analyticAtIdentity 0 0 0
        map_add' := fun S S' => by simpa using (M.1 ℚ         0 0 1 0 0 0 0 S S').1.symm
        map_smul' := fun t S => by simpa [z] using (M.1       ℚ 0 0 t 0 0 0 0 0 S).1.symm }
    rw [← finrankIdentity_16 f 𝔲 fun S _ q => ((M.1 ℚ 0 0 0 0 0 0 0      S 0).2.1.1 (q.trans z.symm)).2.2.2, ← finrankIdentity_16 e.ρ D.u fun y h q => e.inj.2.1 y q (u0 y h),
      show 𝔲.map f = D.u.map e.ρ from Submodule.ext fun       A => by
        simpa only [Submodule.mem_map, eq_comm, f, LinearMap.coe_mk, AddHom.coe_mk] using (M.2.2.1 𝔲 A).symm.trans (e.subIsSymm.2 A)]
  · obtain ⟨y, b, rfl⟩ := (e.subIsSymm.2 A).1 u
    exact (iffLieSubalgebraLieSpanLe e s).2 ⟨y, k b, rfl⟩
  have t := (subIff_2 e a p h).1 k
  refine ⟨l.1.toSubmodule.comap e.ρ ⊓ l.2.comap (H e P).mulVecLin, fun y b z c => ⟨show e.ρ _ ∈ l.1 from (e.colIdentity y).2.2 z ▸ l.1.lie_mem b.1 c.1,
    show H e P *ᵥ _ ∈ l.2 by rw [mulVec_mulVec, mulIdentity_414 e a p, ← mulVec_mulVec]; exact t.2.1 _ b.2 _ c.2⟩, fun y b => ?_,
    Set.ext fun ν => and_congr_right fun c => .symm (((((l1 g r B).2 _ _).1 k).2 _).trans ((subIff_2 e a p c).trans
      ⟨fun q => q.2.2, fun q => ⟨t.1, t.2.1, q⟩⟩))⟩
  have c := (e.subIsSymm.2 _).2 ⟨y, b, rfl⟩
  obtain ⟨S, -, q⟩ := (M.2.2.1 𝔲 _).1 c
  exact ⟨u c, show H e P *ᵥ y ∈ l.2 from ((mvPolynomialIff_8 e (R := ℚ)).2 ⟨B.singleIdentity_6.1 (by rw [mvPolynomialEqA, p, q, coeffMembershipEqB a, map_zero]), u0 y b⟩).symm ▸ zero_mem _⟩

end MixedShimura.EqTsubOfAddEqFromColsZeroTheory
