import P.MixedShimuraVarieties.ThetaFormComparison.Congr
import P.MixedShimuraVarieties.MixedShimuraData.SumMulVecDotProductNeg
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.DifferentiableMulVecLin

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.RankTransposeToCTheory
open Matrix Complex PureShimura PureShimura.L MixedShimura.S SubmoduleFinAttributeCandData
open SiegelModularVarieties (idealMvPowerSeries_2 matrixSymplecticGroup Pt SubringIsHomogeneousOneData matrixInProof_36 matrixInProof_37)
open OptimalSubvarieties (analyticAtIdentity bkImpl subringInProof_9 subalgebraInProof_3 SubringSubalgebraCondition CharZeroSymplecticGroupCondition MorGtIsSymmCondition DetMatrixCondition e3Impl matrixInProof_12)

variable {n g r k : ℕ} {D : Datum n} {μ₀ μ x y s s' : MatrixMvPolynomialCondition n ℂ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} (e : RankMatrixCondition D μ₀ r B 𝔲)
theorem adjoinEqTop {P : MatrixMvPolynomialCondition n ℂ → Prop} (h : ∀ x, P (ofRealIdentity_3 ℂ x)) (a : ∀ x y (t : ℂ), P x → P y → P (x + t • y)) (x : MatrixMvPolynomialCondition n ℂ) : P x := by
  have z : P 0 := by convert h 0; ext; simp [ofRealIdentity_3]
  rw [pi_eq_sum_univ' x]
  refine Finset.sum_induction _ _ (fun x y p q => by simpa using a x y 1 p q) z fun i _ => ?_
  have := a 0 _ (x i) z (h (Pi.single i 1))
  rw [zero_add] at this
  convert this; ext j; simp [ofRealIdentity_3, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
def matrixZModIdentity : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] matrixSymplecticGroup (g + r) ℂ := Fintype.linearCombination ℂ fun i => OptimalSubvarieties.toC (e.ρ (Pi.single i 1))
theorem convRhsPiEqSumUnivEq_2 (φ : ℂ →ₗ[ℚ] ℚ) (x : MatrixMvPolynomialCondition n ℂ) : (matrixZModIdentity e x).map φ = e.ρ (φ ∘ x) := by
  conv_rhs => rw [pi_eq_sum_univ' (φ ∘ x), map_sum]
  ext a b
  simp [matrixZModIdentity, Fintype.linearCombination_apply, Matrix.sum_apply, OptimalSubvarieties.toC, mul_comm (x _), ← Rat.smul_def, mul_comm (φ _)]
theorem mvPolynomialIdentity_299 (x : MatrixMvPolynomialCondition n ℚ) : matrixZModIdentity e (ofRealIdentity_3 ℂ x) = mvPolynomialInProof_5 ℂ (e.ρ x) := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  ext a b; simp [matrixZModIdentity, Fintype.linearCombination_apply, Matrix.sum_apply, OptimalSubvarieties.toC, mvPolynomialInProof_5, ofRealIdentity_3]
theorem mulIdentity_1214 (x y : MatrixMvPolynomialCondition n ℂ) : matrixZModIdentity e (ad D.L ℂ x *ᵥ y) = matrixZModIdentity e x * matrixZModIdentity e y - matrixZModIdentity e y * matrixZModIdentity e x := by
  induction x using adjoinEqTop with
  | h x =>
    refine mEqN fun φ => ?_
    rw [convRhsPiEqSumUnivEq_2, show ad D.L ℂ (ofRealIdentity_3 ℂ x) = mvPolynomialInProof_5 ℂ (ad D.L ℚ x) from (algebraMapIdentity_2 (Rat.castHom ℂ) x).symm, castHomIdentity_2, (e.colIdentity x).2.2,
      Matrix.map_sub _ (map_sub φ), mvPolynomialIdentity_299, algebraMapEqMul_2, algebraMapEqMul_3, convRhsPiEqSumUnivEq_2]
  | a x z t p q =>
    rw [addIdentity_2, matrixMapSmulEq, add_mulVec, smul_mulVec, map_add, map_smul, p, q, map_add, map_smul]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
theorem mvPolynomialIdentity_246 (x : MatrixMvPolynomialCondition n ℂ) : mvPolynomialInProof_5 ℂ e.α * ad D.L ℂ x = ad B.D.L ℂ (mvPolynomialInProof_5 ℂ e.α *ᵥ x) * mvPolynomialInProof_5 ℂ e.α :=
  mEqN fun φ => by rw [algebraMapEqMul_2, algebraMapEqMul_3, S.matrixIdentityMapNegEq, S.matrixIdentityMapNegEq, castHomIdentity_2, (e.colIdentity _).2.1]
theorem mvPolynomialIdentity_220 (x y : MatrixMvPolynomialCondition n ℂ) : mvPolynomialInProof_5 ℂ e.α *ᵥ ad D.L ℂ x *ᵥ y = ad B.D.L ℂ (mvPolynomialInProof_5 ℂ e.α *ᵥ x) *ᵥ mvPolynomialInProof_5 ℂ e.α *ᵥ y := by
  rw [mulVec_mulVec, mvPolynomialIdentity_246, mulVec_mulVec]
theorem expEqX (h : matrixZModIdentity e x = 0) (h' : mvPolynomialInProof_5 ℂ e.α *ᵥ x = 0) : x = 0 := xEqZero_5 fun φ => e.inj.2.1 _
  (by rw [← convRhsPiEqSumUnivEq_2, h]; exact Matrix.map_zero _ (map_zero φ)) (by rw [← castHomIdentity_2, h']; exact funext fun _ => map_zero φ)
theorem inj (h : matrixZModIdentity e x = matrixZModIdentity e y) (h' : mvPolynomialInProof_5 ℂ e.α *ᵥ x = mvPolynomialInProof_5 ℂ e.α *ᵥ y) : x = y :=
  sub_eq_zero.1 (expEqX e (by rw [map_sub, h, sub_self]) (by rw [mulVec_sub, h', sub_self]))
theorem evalIff_9 (x : MatrixMvPolynomialCondition n ℂ) : SubringIsHomogeneousOneData (matrixZModIdentity e x) ∧ ∃ c : ℂ, ∀ j, matrixZModIdentity e x *ᵥ OptimalSubvarieties.low ℂ g j = -c • OptimalSubvarieties.low ℂ g j := by
  induction x using adjoinEqTop with
  | h x =>
    obtain ⟨a, c, b⟩ := (e.colIdentity x).1
    rw [mvPolynomialIdentity_299]
    refine ⟨mapMatrixIdentity_5 (Rat.castHom ℂ) a, -c, fun j => funext fun i => ?_⟩
    have := congrFun (b j) i
    simp [OptimalSubvarieties.low, mvPolynomialInProof_5, Pi.single_apply] at this ⊢
    rw [this]; split_ifs <;> simp
  | a x z t p q =>
    obtain ⟨p, c, p'⟩ := p
    obtain ⟨q, c', q'⟩ := q
    rw [map_add, map_smul]
    refine ⟨?_, c + t * c', fun j => by rw [add_mulVec, smul_mulVec, p', q']; module⟩
    rw [SubringIsHomogeneousOneData, transpose_add, transpose_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, add_add_add_comm, ← smul_add,
      show _ + _ = _ from p, show _ + _ = _ from q, smul_zero, add_zero]
theorem mvPolynomialEqOne_7 : ∃ β : Matrix (Fin n) (Fin B.D.n) ℂ, mvPolynomialInProof_5 ℂ e.α * β = 1 :=
  (matrixZModEqOne (e.inj.1.trans (Fintype.card_fin _).symm)).elim fun β b => ⟨mvPolynomialInProof_5 ℂ β, by rw [← mvPolynomialIdentity_15, b, mvPolynomialEqOne]⟩
theorem mvPolynomialEqZero_17 (h : x ∈ G D ℂ (k + 1)) : mvPolynomialInProof_5 ℂ e.α *ᵥ x = 0 := by
  obtain ⟨β, b⟩ := mvPolynomialEqOne_7 e
  have key : ∀ j, ∀ u ∈ G D ℂ j, (mvPolynomialInProof_5 ℂ e.α *ᵥ x) ⬝ᵥ isKillingDistinct B.D.L ℂ *ᵥ mvPolynomialInProof_5 ℂ e.α *ᵥ u = 0 := fun j u m => by
    have := vecMulTransposeDotProductMulVecEq (L := B.D.L) (mvPolynomialInProof_5 ℂ e.α *ᵥ ofRealIdentity_3 ℂ D.w) (mvPolynomialInProof_5 ℂ e.α *ᵥ x) (mvPolynomialInProof_5 ℂ e.α *ᵥ u)
    rw [← mvPolynomialIdentity_220, ← mvPolynomialIdentity_220, show ad D.L ℂ (ofRealIdentity_3 ℂ D.w) *ᵥ x = _ from h, show ad D.L ℂ (ofRealIdentity_3 ℂ D.w) *ᵥ u = _ from m] at this
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 (by push_cast at this ⊢; linear_combination this)).resolve_left
      (Nat.cast_ne_zero.2 (by omega) : ((k + 1 + j : ℕ) : ℂ) ≠ 0)
  refine eq_zero_of_mulVec_eq_zero (detNeZero B.D.mem) (funext fun i => ?_)
  rw [← single_one_dotProduct i (_ *ᵥ _), traceIdentityTraceMulCommEq, ← one_mulVec (Pi.single i 1), ← b, ← mulVec_mulVec, ← mulEqSubring (D := D) (β *ᵥ _)]
  simp only [mulVec_add, dotProduct_add, key _ _ (matrixEqZero_4 _), key _ _ (matrixEqOne_4 _), key _ _ (prodEqMul _), add_zero, Pi.zero_apply]
theorem valuationBound_7 (a : ad D.L ℂ μ *ᵥ x = -x) (h : mvPolynomialInProof_5 ℂ e.α *ᵥ x = 0) : subgroupEquiv_4 D ℂ *ᵥ x = 0 := by
  rw [← mulEqSubring (D := D) x, mulVec_add, mulVec_add, mvPolynomialEqZero_17 e (matrixEqOne_4 x), mvPolynomialEqZero_17 e (prodEqMul x), add_zero, add_zero] at h
  have : ad D.L ℂ (subgroupEquiv_4 D ℂ *ᵥ x) * mvPolynomialInProof_5 ℂ (subgroupEquiv_4 D ℚ) = 0 := mEqN fun φ => by
    rw [algebraMapEqMul_3, S.matrixIdentityMapNegEq, Matrix.map_zero _ (map_zero φ)]
    refine aEqB_2 fun v => ?_
    rw [← mulVec_mulVec, zero_mulVec]
    exact e.inj.2.2.2 _ (by rw [← mvPolynomialEqSubgroupEquiv, castHomIdentity_2]; exact matrixEqZero_4 _) (by rw [← castHomIdentity_2, h]; exact funext fun _ => map_zero φ) _ (matrixEqZero_4 v)
  rw [mvPolynomialEqSubgroupEquiv] at this
  rw [← neg_eq_zero, ← mulVec_neg, ← a, (singleIdentity_5 μ x).1, mulVecDotProductEq, mulVec_mulVec, this, zero_mulVec, neg_zero]
section
variable (M : SubringSubalgebraCondition)
include M
theorem evalIffAeval (x : MatrixMvPolynomialCondition n ℂ) : ∃ c a v S, SubringIsHomogeneousOneData a ∧ matrixZModIdentity e x = analyticAtIdentity c a v S := by
  obtain ⟨p, c, q⟩ := evalIff_9 e x
  obtain ⟨a, v, S, h, -, h'⟩ := ((M g r).2.1 ℂ _ c).1 ⟨p, q⟩
  exact ⟨c, a, v, S, h, h'⟩
theorem artinLSeriesCutOutInWeight {c a v S} (p : SubringIsHomogeneousOneData a) (h : matrixZModIdentity e x = analyticAtIdentity c a v S) : matrixZModIdentity e (W D ℂ *ᵥ x) = analyticAtIdentity 0 0 v ((2 : ℂ) • S) := by
  have : matrixZModIdentity e (ofRealIdentity_3 ℂ D.w) = analyticAtIdentity (-1) 0 0 0 := by
    rw [mvPolynomialIdentity_299, e.inj.2.2.1, mvPolynomialInProof_5, Matrix.map_neg _ Rat.cast_neg, ← neg_one_smul ℂ, OptimalSubvarieties.submatrixIdentity_2,
      show Matrix.map _ Rat.cast = _ from mulIdentitySurjectiveEq (Rat.castHom ℂ) _ _ _ _, mulIdentity_239 _ _ _ _ M]
    simp
  rw [W, mulIdentity_1214, this, h, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 spanIdentity_13 p]
  simp [bkImpl]
theorem cartanMatrixIdentity (h : x ∈ G D ℂ 1) : ∃ v S, matrixZModIdentity e x = analyticAtIdentity 0 0 v S := by
  obtain ⟨c, a, v, S, p, q⟩ := evalIffAeval e M x
  exact ⟨_, _, by rw [← artinLSeriesCutOutInWeight e M p q, iffSubmoduleMemIInf.1 h, Nat.cast_one, one_smul]⟩
theorem univIdentity_2 (h : x ∈ G D ℂ 2) : ∃ S, matrixZModIdentity e x = analyticAtIdentity 0 0 0 S := by
  obtain ⟨c, a, v, S, p, q⟩ := evalIffAeval e M x
  have b := artinLSeriesCutOutInWeight e M p q
  rw [iffSubmoduleMemIInf.1 h, map_smul, Nat.cast_ofNat] at b
  obtain rfl : v = 0 := Matrix.ext fun i j => by
    have := congrFun (congrFun b (e3Impl g r (.inl i))) (e3Impl g r (.inr (.inr j)))
    rw [Matrix.smul_apply, q, inlIdentity_18, inlIdentity_18, smul_eq_mul] at this
    rw [Matrix.zero_apply]; linear_combination this
  exact ⟨S, smul_right_injective _ (two_ne_zero' ℂ) (b.trans (by simp [mulIdentity_239 _ _ _ _ M]))⟩
end
theorem mvPolynomialEqComapIdentity (h : μ ∈ hermitianDomain D μ₀) : (e.σ μ).1 ∈ OptimalSubvarieties.detEqUniv g r ∧ (e.σ μ).2 ∈ B.D.X ∧ mvPolynomialInProof_5 ℂ e.α *ᵥ μ = -I • comapIdentity (e.σ μ).2 ∧
    OptimalSubvarieties.grImpl (e.σ μ).1 = (2 * I) • matrixZModIdentity e μ := by
  obtain ⟨a, b, c⟩ := (e.pt μ _).1 ⟨h, rfl⟩
  exact ⟨a.1, a.2, by rw [b, smul_smul]; simp [mvPolynomialInProof_5], c⟩
theorem matrixInProof_471 (l : SiegelModularVarieties.coefficientNormImpl) (h : μ ∈ hermitianDomain D μ₀) : SubringIsHomogeneousOneData (matrixInProof_12 (SiegelModularVarieties.ofRealIdentity (OptimalSubvarieties.rankLeMinpoly (e.σ μ).1))) :=
  mapMatrixIdentity_5 ofRealHom ((l g).1 _ (mvPolynomialEqComapIdentity e h).1.2).2.1
theorem countInProof : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
theorem mulIdentity_238 (h : μ ∈ hermitianDomain D μ₀) (x : MatrixMvPolynomialCondition n ℂ) :
    OptimalSubvarieties.grImpl (e.σ μ).1 * matrixZModIdentity e x - matrixZModIdentity e x * OptimalSubvarieties.grImpl (e.σ μ).1 = (2 * I) • matrixZModIdentity e (ad D.L ℂ μ *ᵥ x) := by
  rw [(mvPolynomialEqComapIdentity e h).2.2.2, mulIdentity_1214, smul_mul_assoc, mul_smul_comm, smul_sub]
def Y (T : Pt (g + r)) : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] Pt (g + r) where
  toFun x := matrixInProof_36 T * matrixZModIdentity e x * matrixInProof_37 T
  map_add' x y := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' t x := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl
theorem prodSingleGt (T : Pt (g + r)) (x : MatrixMvPolynomialCondition n ℂ) : Y e T x = matrixInProof_36 T * matrixZModIdentity e x * matrixInProof_37 T := rfl
section
variable (M : DetMatrixCondition) (h : μ ∈ hermitianDomain D μ₀)
include M h
theorem addEqZero_4 : OptimalSubvarieties.grImpl (e.σ μ).1 * OptimalSubvarieties.grImpl (e.σ μ).1 = -1 := by
  have u := (M g r _ (mvPolynomialEqComapIdentity e h).1).1.isUnit
  have d : (fromBlocks (I • 1) 0 0 (-I • 1) * fromBlocks (I • 1) 0 0 (-I • 1) : matrixSymplecticGroup (g + r) ℂ) = -1 := by
    rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]; simp [smul_smul]
  rw [OptimalSubvarieties.grImpl, mul_assoc, mul_assoc (OptimalSubvarieties.vEqZero _) _ (OptimalSubvarieties.vEqZero _)⁻¹, nonsing_inv_mul_cancel_left _ _ u, mul_assoc, ← mul_assoc (fromBlocks _ _ _ _), d,
    neg_mul, one_mul, mul_neg, mul_nonsing_inv _ u]
theorem mulEqMatrix : OptimalSubvarieties.grImpl (e.σ μ).1 * matrixInProof_37 (e.σ μ).1 = I • matrixInProof_37 (e.σ μ).1 := (((M g r _ (mvPolynomialEqComapIdentity e h).1).2.1 _).2 rfl).1
include e in
theorem split (x : MatrixMvPolynomialCondition n ℂ) : ∃ x' z, ad D.L ℂ μ *ᵥ x' = -x' ∧ x = x' + (ad D.L ℂ μ + 1) *ᵥ z := by
  have c : ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ x = ad D.L ℂ μ *ᵥ x := by
    refine inj e ?_ ?_
    · have q := addEqZero_4 e M h
      rw [(mvPolynomialEqComapIdentity e h).2.2.2, smul_mul_smul_comm, show 2 * I * (2 * I) = -4 by linear_combination 4 * I_mul_I, neg_smul, neg_inj,
        ← eq_inv_smul_iff₀ (by norm_num)] at q
      simp only [mulIdentity_1214]
      generalize matrixZModIdentity e μ = X at q ⊢
      generalize matrixZModIdentity e x = Z
      calc _ = X * X * (X * Z) - 3 • (X * X * (Z * X)) + 3 • (X * Z * (X * X)) - Z * X * (X * X) := by noncomm_ring
        _ = _ := by simp only [q, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
    · have q := comapIdentityIdentity (mvPolynomialInProof_2.mvPolynomialEqAeval (mvPolynomialEqComapIdentity e h).2.1)
      simp only [mvPolynomialIdentity_220, (mvPolynomialEqComapIdentity e h).2.2.1, matrixMapSmulEq, smul_mulVec, mulVec_smul, smul_smul]
      rw [mulVec_mulVec, mulVec_mulVec, ← pow_three' (ad _ _ _), q, neg_mulVec, smul_neg, ← neg_smul]
      congr 1; linear_combination I * I_mul_I
  refine ⟨(2 : ℂ)⁻¹ • (ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ x - ad D.L ℂ μ *ᵥ x), x - (2 : ℂ)⁻¹ • ad D.L ℂ μ *ᵥ x, ?_, ?_⟩ <;>
    simp only [mulVec_smul, mulVec_sub, add_mulVec, one_mulVec, c] <;> module
theorem addEqZero_8 (z : MatrixMvPolynomialCondition n ℂ) : Y e (e.σ μ).1 ((ad D.L ℂ μ + 1) *ᵥ z) = 0 := by
  have s : SubringIsHomogeneousOneData (OptimalSubvarieties.grImpl (e.σ μ).1) := by rw [(mvPolynomialEqComapIdentity e h).2.2.2, ← map_smul]; exact (evalIff_9 e _).1
  have l := matrixIdentity_439 (mvPolynomialEqComapIdentity e h).1.1 s
  rw [mulEqMatrix e M h, transpose_smul, Matrix.smul_mul, ← matrixIdentity_295 (mvPolynomialEqComapIdentity e h).1.1] at l
  refine (smul_eq_zero.1 ?_).resolve_left countInProof
  rw [add_mulVec, one_mulVec, map_add, smul_add, ← map_smul, prodSingleGt, map_smul, ← mulIdentity_238 e h, Matrix.mul_sub, Matrix.sub_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, l, Matrix.mul_assoc _ (OptimalSubvarieties.grImpl _), mulEqMatrix e M h, prodSingleGt]
  simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul]; module
theorem valueEqZero_676 (a : ad D.L ℂ μ *ᵥ x = -x) (b : Y e (e.σ μ).1 x = 0) : matrixZModIdentity e x = 0 := by
  have p := mulIdentity_238 e h x
  have q := addEqZero_4 e M h
  have o := mulEqMatrix e M h
  have l := matrixIdentity_439 (mvPolynomialEqComapIdentity e h).1.1 (evalIff_9 e x).1
  rw [a, map_neg] at p
  rw [prodSingleGt] at b
  generalize matrixZModIdentity e x = Z at *
  generalize OptimalSubvarieties.grImpl (e.σ μ).1 = X at *
  have c : X * Z = -I • Z := by
    have : (2 * I) • (X * Z + Z * X) = 0 := by
      calc _ = -(X * ((2 * I) • -Z) + ((2 * I) • -Z) * X) := by
            simp only [smul_mul_assoc, mul_smul_comm, mul_neg, neg_mul]; module
        _ = Z * (X * X) - X * X * Z := by rw [← p]; noncomm_ring
        _ = 0 := by rw [q]; noncomm_ring
    linear_combination (norm := module) (2 : ℂ)⁻¹ • p + (2 : ℂ)⁻¹ • (smul_eq_zero.1 this).resolve_left countInProof
  have k : ∀ u, matrixInProof_36 (e.σ μ).1 *ᵥ Z *ᵥ u = 0 → Z *ᵥ u = 0 := fun u => connectedComponentInMembership o (by rw [mulVec_mulVec, c, smul_mulVec])
  have z : Z * matrixInProof_37 (e.σ μ).1 = 0 := aEqB_2 fun u => by
    rw [← mulVec_mulVec, zero_mulVec]; exact k _ (by rw [mulVec_mulVec, mulVec_mulVec, b, zero_mulVec])
  exact aEqB_2 fun u => (k u (by rw [mulVec_mulVec, l, z]; simp)).trans (zero_mulVec u).symm
include e in
theorem valuationBound_18 (M' : SubringSubalgebraCondition) (l : SiegelModularVarieties.coefficientNormImpl) (m : s ∈ G D ℂ 2) : ad D.L ℂ μ *ᵥ s = -s := by
  obtain ⟨S, q⟩ := univIdentity_2 e M' m
  refine inj e (smul_right_injective _ countInProof ((mulIdentity_238 e h s).symm.trans ?_)) (by rw [mvPolynomialIdentity_220, mulVec_neg, mvPolynomialEqZero_17 e m]; simp)
  rw [(M g r _ (mvPolynomialEqComapIdentity e h).1).2.2.1, q, ((M' g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 (matrixInProof_471 e l h) spanIdentity_13]
  beta_reduce
  rw [map_neg, q, smul_neg, ← neg_smul, mulIdentity_239 _ _ _ _ M']
  simp [bkImpl]
end
section
variable {repEqZero : PureShimura.FrameMatrix B.D.L B.D.y₀} (h : μ ∈ hermitianDomain D μ₀) (f : PureShimura.IsFrame B.D.L B.D.y₀ (e.σ μ).2 repEqZero)
include h f
theorem mvPolynomialEqZero_29 : (of repEqZero)ᵀ * isKillingDistinct B.D.L ℂ * mvPolynomialInProof_5 ℂ e.α * (ad D.L ℂ μ + 1) = 0 := by
  have a := congrArg (fun Z => Zᵀ * isKillingDistinct B.D.L ℂ * mvPolynomialInProof_5 ℂ e.α) f.2.1
  simp only [← comapIdentityEqOfRealHom, transpose_mul, transpose_smul, Matrix.smul_mul, Matrix.mul_assoc (of repEqZero)ᵀ, mulIdentity_13, Matrix.neg_mul,
    Matrix.mul_neg, neg_eq_iff_eq_neg] at a
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc _ _ (ad D.L ℂ μ), mvPolynomialIdentity_246, (mvPolynomialEqComapIdentity e h).2.2.1, matrixMapSmulEq, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (isKillingDistinct _ _), a, Matrix.mul_assoc, smul_neg, smul_smul]
  simp
theorem mvPolynomialEqZero_35 (hc : Lie.PtsBijOnCondition) (a : ad D.L ℂ μ *ᵥ x = -x) (b : ((of repEqZero)ᵀ * isKillingDistinct B.D.L ℂ * mvPolynomialInProof_5 ℂ e.α) *ᵥ x = 0) : mvPolynomialInProof_5 ℂ e.α *ᵥ x = 0 := by
  have p := mvPolynomialInProof_2.mulIdentity_347 (mvPolynomialInProof_2.addEqSub hc f.1) (mvPolynomialInProof_2.mvPolynomialEqAeval f.1) f.2.1 f.2.2
  have c := mvPolynomialIdentity_220 e μ x
  rw [a, mulVec_neg, (mvPolynomialEqComapIdentity e h).2.2.1, matrixMapSmulEq, neg_smul, neg_mulVec, neg_inj, smul_mulVec] at c
  rw [← mulVec_mulVec] at b
  generalize mvPolynomialInProof_5 ℂ e.α *ᵥ x = z at *
  have d : ad B.D.L ℂ (comapIdentity (e.σ μ).2) *ᵥ z = -I • z := by
    conv_rhs => rw [c, smul_smul]
    simp
  have q : ((B.D.natDegreeNeEval_2 (e.σ μ).2)ᵀ * isKillingDistinct B.D.L ℂ) *ᵥ z = 0 := by
    rw [p, transpose_mul, Matrix.mul_assoc, ← mulVec_mulVec, b, mulVec_zero]
  refine eq_zero_of_mulVec_eq_zero (detNeZero B.D.mem) (Eq.trans ?_ q)
  simp only [Dt.natDegreeNeEval_2, Dt.ofRealIdentity_2, transpose_neg, transpose_smul, transpose_add, pow_two, transpose_mul, neg_mul, smul_mul_assoc, add_mul,
    mul_assoc, mulIdentity_13, mul_neg]
  rw [← mul_assoc _ᵀ, mulIdentity_13]
  simp only [neg_mul, neg_mulVec, smul_mulVec, add_mulVec, ← mulVec_mulVec, d, mulVec_smul, neg_neg, smul_neg, smul_smul]
  simp only [mul_neg, I_mul_I, neg_neg]; module
end
section
variable {R : Type} [Field R] [CharZero R] {s s' : MatrixMvPolynomialCondition n R}
theorem addLePow_6 (h : s ∈ G D R 2) (v : MatrixMvPolynomialCondition n R) : ad D.L R s *ᵥ v ∈ G D R 2 := by
  rw [← mulEqSubring (D := D) v, mulVec_add, mulVec_add, valueEqZero_108 h (matrixEqOne_4 v), valueEqZero_90 h (prodEqMul v), add_zero, add_zero]; simpa only [add_zero] using addMembership_2 h (matrixEqZero_4 v)
theorem mulEqZero_27 (h : s ∈ G D R 2) (h' : s' ∈ G D R 2) : ad D.L R s * ad D.L R s' = 0 :=
  aEqB_2 fun v => by rw [← mulVec_mulVec, valueEqZero_90 h (addLePow_6 h' v), zero_mulVec]
theorem addEqOne_10 (h : s ∈ G D R 2) : MvPolynomialIsHomogeneousCondition D.L (1 + ad D.L R s) ∧ (1 + ad D.L R s) * (1 + ad D.L R (-s)) = 1 := ⟨fun x => by
    rw [add_mulVec, one_mulVec, addIdentity_2, add_mul (ad D.L R x), mul_add (ad D.L R (_ *ᵥ _)), mulEqZero_27 (addLePow_6 h x) h, mulIdentity_3]
    noncomm_ring, by
  rw [add_mul, mul_add (ad D.L R s), mulEqZero_27 h (neg_mem h), matrixMapNegEq]; noncomm_ring⟩
end
theorem existsComapIdentityOfReal (x : MatrixMvPolynomialCondition n ℂ) : x = comapIdentity (re ∘ x) + I • comapIdentity (im ∘ x) := funext fun i => by simp [comapIdentity, mul_comm I]
theorem ofRealIdentity_25 {a b c : Type} [Fintype b] (A : Matrix a b ℝ) (A' : Matrix b c ℝ) : (A * A').map ofReal = A.map ofReal * A'.map ofReal :=
  Matrix.map_mul (f := ofRealHom)
theorem ofRealEqOne_3 {a : FlipCondition n ℝ} (h : ArithmeticActionCondition_2 D μ₀ a) : MvPolynomialIsHomogeneousCondition D.L (a.map ofReal) ∧ a.map ofReal * a⁻¹.map ofReal = 1 := ⟨fun x => by
    have e : ∀ u, a.map ofReal * ad D.L ℂ (comapIdentity u) = ad D.L ℂ (a.map ofReal *ᵥ comapIdentity u) * a.map ofReal := fun u => by
      rw [← comapIdentityEqOfReal, comapIdentityEqOfRealHom, comapIdentityEqOfRealHom, ← ofRealIdentity_25, ← ofRealIdentity_25, h.2.1]
    rw [existsComapIdentityOfReal x]
    simp only [mulVec_add, mulVec_smul, addIdentity_2, matrixMapSmulEq, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, e], by
  rw [← ofRealIdentity_25, mul_nonsing_inv _ h.1.isUnit]; exact Matrix.map_one _ ofReal_zero ofReal_one⟩
theorem rankIdentity_17 {c c' : FlipCondition n ℂ} (h : MvPolynomialIsHomogeneousCondition D.L c ∧ c * c' = 1) : (ad D.L ℂ (c *ᵥ μ) + 1).rank = (ad D.L ℂ μ + 1).rank := by
  rw [← rank_mul_eq_right_of_isUnit_det c (ad D.L ℂ μ + 1) (isUnit_det_of_right_inverse h.2),
    ← rank_mul_eq_left_of_isUnit_det c' (c * _) (isUnit_det_of_left_inverse h.2), h.1.singleIdentity_3 h.2, mul_add, add_mul, mul_one, h.2]
theorem finrankLeMinpoly (auImpl : SubfieldCountableCondition) (h₀ : μ₀ ∈ pts D) (h : μ ∈ hermitianDomain D μ₀) : (ad D.L ℂ μ + 1).rank + complexDimension D μ₀ = n := by
  obtain ⟨a, s, p, q, rfl⟩ := ((auImpl n D μ₀ h₀).2.1 μ h).2.1
  rw [← mulVec_mulVec, rankIdentity_17 (ofRealEqOne_3 p), rankIdentity_17 (addEqOne_10 q), complexDimension, Nat.add_sub_cancel' (rank_le_width _)]
theorem addIff_15 (auImpl : SubfieldCountableCondition) (h₀ : μ₀ ∈ pts D) {F : FrameMatrix D μ₀} (f : IsFrame D μ₀ μ F) :
    (of F)ᵀ *ᵥ x = 0 ↔ ∃ z, (ad D.L ℂ μ + 1) *ᵥ z = x := by
  have : LinearMap.range (ad D.L ℂ μ + 1).mulVecLin = LinearMap.ker (of F)ᵀ.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨z, rfl⟩
      have := congrArg transpose f.2.1
      rw [transpose_mul, transpose_transpose, transpose_neg] at this
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, Matrix.mul_add, this, Matrix.mul_one,
        neg_add_cancel, zero_mulVec]
    · have a := (of F)ᵀ.mulVecLin.finrank_range_add_finrank_ker
      have b := finrankLeMinpoly auImpl h₀ f.1
      have c := (rank_transpose (of F)).trans f.2.2
      rw [Module.finrank_fin_fun] at a
      unfold rank at b c
      omega
  exact (SetLike.ext_iff.1 this x).symm
theorem rankMulEqRightOfIsUnitDetDet {c c' : FlipCondition n ℂ} (h : MvPolynomialIsHomogeneousCondition D.L c ∧ c * c' = 1) {F : FrameMatrix D μ₀} (f : IsFrame D μ₀ μ F) (m : c *ᵥ μ ∈ hermitianDomain D μ₀) :
    IsFrame D μ₀ (c *ᵥ μ) (c'ᵀ * of F :) := by
  refine ⟨m, ?_, (rank_mul_eq_right_of_isUnit_det _ _ (by rw [det_transpose]; exact isUnit_det_of_left_inverse h.2)).trans f.2.2⟩
  change _ * (c'ᵀ * of F) = -(c'ᵀ * of F)
  rw [h.1.singleIdentity_3 h.2, ← Matrix.mul_assoc, ← transpose_mul, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 h.2, one_mul, transpose_mul,
    Matrix.mul_assoc, f.2.1, Matrix.mul_neg]
end MixedShimura.RankTransposeToCTheory
