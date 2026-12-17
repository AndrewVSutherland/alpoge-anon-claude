import P.IntegralShimuraModels.AutomorphicGradedModel.SubMembershipArithmeticAction
import P.IntegralShimuraModels.HeckeFrobenius.IsAlgebraic
import P.SiegelThetaBounds.ThetaNullValues.MemNonunitsIffOrValuationSubring
import P.PureShimuraVarieties.AdelicGaloisAction.TopK
import P.PureShimuraVarieties.AdelicGaloisAction.ValueEqZero
import P.PureShimuraVarieties.AdelicGaloisAction.FractionRingAlgebraMap
import P.PureShimuraVarieties.AdelicGaloisAction.NsmulApplyAddMonoidHom
import P.PureShimuraVarieties.HermitianSymmetricDomains.ReplicateRowSmulMulVec
import P.PureShimuraVarieties.AdelicGaloisAction.LinearMapProd
import P.PureShimuraVarieties.GaloisActionOnPoints.HasDerivAtPiOfReal
import P.PureShimuraVarieties.GaloisActionOnPoints.Shift
import P.PureShimuraVarieties.AdelicGaloisAction.Cardinal
import P.PureShimuraVarieties.AdelicGaloisAction.IsAlgebraicFinrankBoundMap

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.HeckeFrobenius.hRBoundIdentity
open Matrix PureShimura.L PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof
open PureShimura.LT.A (B fderivIdentityEvalEq adjoinEqA matrixInProof_49 mulVecDotProductEq_8 mulIdentity_14 singleIdentity_12 mulVecDotProductEq_4 comapIdentityIffSubmodule)
open PureShimura.matrixInProof_3.TopAdjoinIUnionTheory (integralBoundLeLinearMap integralBoundIff valueEqZero_49 aevalIff_2)
open PureShimura.AdelicGaloisAction (PrimrecConstCondition isAlgebraicIff castInProof injectiveMatrix existsElimInl existsElimInl_2 HdImpl ExpSymYData Pair subalgebraInProof_9 fromBlocksIdentity degreeOfEqMinpoly expSym_3)
open PureShimura.AdelicGaloisAction.ShimuraDatumOperations (mulIdentity_7 castRingHomEq_3)
open PureShimura.matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv subalgebraMvPolynomial DimFinrankCondition ValuationPrimesFinrankCondition ContainsSpecialLinearImpl idealEqFinrank)
open PureShimura.Top.U (mvPolynomialIdentity_22)

variable {n m N p : ℕ} {L : LieLattice n}
section
variable {P : ℕ → ValuationSubring ℂ → Prop} {R R' : ∀ p, valuationSubringInProof p → Prop}
theorem impPrimeGt (h : PrimeValuationSubringCondition P) : expAevalIdentity fun p v => P p v.V := h.imp fun _ a => ⟨a.1, fun p b c V d _ => a.2 p b c V d⟩
theorem impMulPos (h : expAevalIdentity R) (k : ∀ p v, p.Prime → R p v → R' p v) : expAevalIdentity R' :=
  h.imp fun _ a => ⟨a.1, fun p b c V d l => k p _ b (a.2 p b c V d l)⟩
theorem maxGt_2 (h : expAevalIdentity R) (k : expAevalIdentity R') : expAevalIdentity fun p v => R p v ∧ R' p v := let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l t => ⟨b p i (mt (·.mul_right N) j) V l t, d p i (mt (·.mul_left M) j) V l t⟩⟩
theorem ofFiniteProdPosGt {ι : Type} [Finite ι] {R : ι → ∀ p, valuationSubringInProof p → Prop} (h : ∀ i, expAevalIdentity (R i)) : expAevalIdentity fun p v => ∀ i, R i p v := by
  have := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l t i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l t⟩
theorem coprimeGt (h : 0 < N) : expAevalIdentity fun p _ => N.Coprime p := ⟨N, h, fun _ a b _ _ _ => ((Nat.Prime.coprime_iff_not_dvd a).2 b).symm⟩
theorem valuationEqOne_51 {v : valuationSubringInProof p} (hp : p.Prime) (h : N.Coprime p) : v.V.valuation N = 1 :=
  SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.valuationEqOne_16 v.V v.lt hp ((Nat.Prime.coprime_iff_not_dvd hp).1 h.symm)
theorem isFractionRingIsAlgebraicIffMem_2 {c : ℂ} (h : IsAlgebraic ℚ c) : expAevalIdentity fun _ v => c ∈ v.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine impMulPos (coprimeGt (Int.natAbs_pos.2 d0)) fun p v a b => ?_
  have := (v.V.valuation_le_one_iff _).2 (SiegelModularVarieties.hPowIdentity_8.isIntegralGtPow v.V (i.smul d.sign))
  rwa [smul_smul, Int.sign_mul_self_eq_natAbs, zsmul_eq_mul, map_mul, Int.cast_natCast, valuationEqOne_51 a b, one_mul,
    v.V.valuation_le_one_iff] at this
theorem maxGtLeISup {ι : Type} [Finite ι] {R : ι → ∀ p, valuationSubringInProof p → Prop} (h : ∀ i, FiniteDimensionalValuationSubring (R i)) (k : expAevalIdentity R') {Q : ∀ p, valuationSubringInProof p → Prop}
    (q : ∀ p v, p.Prime → (∀ i, R i p v) → R' p v → Q p v) : FiniteDimensionalValuationSubring Q := by
  choose K f a using h
  exact ⟨⨆ i, K i, inferInstance, impMulPos (maxGt_2 (ofFiniteProdPosGt a) k) fun p v b c s =>
    q p v b (fun i => c.1 i fun x t => s x (le_iSup K i t)) c.2⟩
end
theorem castEqMatrix (A B : FlipCondition n ℚ) : idealEqFinrank (A * B) = idealEqFinrank A * idealEqFinrank B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem subIdentity_18 (A B : FlipCondition n ℚ) : idealEqFinrank (A - B) = idealEqFinrank A - idealEqFinrank B := map_sub (Rat.castHom ℂ).mapMatrix A B
theorem singleIdentity_4 : idealEqFinrank (1 : FlipCondition n ℚ) = 1 := map_one (Rat.castHom ℂ).mapMatrix
theorem oMembership_9 (O : Subring ℂ) (i j : Fin n) : (1 : FlipCondition n ℂ) i j ∈ O := by by_cases q : i = j <;> simp [one_apply, q]
def intermediateFieldInProof_12 (D : Dt) (x : MatrixMvPolynomialCondition D.n ℂ) : Prop := ∀ y ∈ D.X, D.ofRealIdentity_2 y *ᵥ x = 0
theorem aevalIdentity_12 {y : MatrixMvPolynomialCondition n ℂ} (h : ad L ℂ y ^ 3 = -ad L ℂ y) {a b : ℂ} (e : a ^ 2 + b ^ 2 = 2 * b) :
    MvPolynomialIsHomogeneousCondition L (1 + a • ad L ℂ y + b • ad L ℂ y ^ 2) := fun x => by
  have g1 := submoduleCompletionSubring h x
  have g2 := powEqMul_13 h x
  simp only [add_mulVec, one_mulVec, smul_mulVec, pow_two, pow_three, ← mulVec_mulVec, addIdentity_2, matrixMapSmulEq, mulIdentity_3, mul_assoc] at h g1 g2 ⊢
  generalize ad L ℂ y = A at *
  generalize ad L ℂ x = X at *
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, h, g1, g2, mul_neg]
  match_scalars <;> first | ring1 | linear_combination e | linear_combination -e

theorem existsMatrix (U : CoeffConstantZeroCondition n) : ∃ P : FlipCondition n ℤ, ∀ x, isAlgebraicIff P *ᵥ x ∈ U ∧ (x ∈ U → isAlgebraicIff P *ᵥ x = x) := by
  let f : MatrixMvPolynomialCondition n ℤ →ₗ[ℤ] MatrixMvPolynomialCondition n ℚ ⧸ U := U.mkQ.restrictScalars ℤ ∘ₗ (Algebra.linearMap ℤ ℚ).compLeft (Fin n)
  have k : ∀ a, f.rangeRestrict a = 0 ↔ zeroLocusGt a ∈ U := fun a => Subtype.ext_iff.trans (Submodule.Quotient.mk_eq_zero U)
  have : IsAddTorsionFree (MatrixMvPolynomialCondition n ℚ ⧸ U) := .of_isTorsionFree ℚ _
  obtain ⟨s, e⟩ := Module.projective_lifting_property f.rangeRestrict .id f.surjective_rangeRestrict
  refine ⟨LinearMap.toMatrix' (.id - s ∘ₗ f.rangeRestrict), fun x => ?_⟩
  obtain ⟨d, a, -, d0, q, -⟩ := existsElimInl x x
  have d1 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
  rw [← U.smul_mem_iff d1, ← U.smul_mem_iff (x := x) d1, ← AdelicGaloisAction.overEqLift d0, ← mulVec_smul, ← q, ← castInProof, ← k, ← k,
    LinearMap.toMatrix'_mulVec, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
  exact ⟨sub_eq_zero.2 (LinearMap.congr_fun e _).symm, fun z => by rw [z, map_zero, sub_zero]; rfl⟩

structure SubringAddSubgroupToAddSubgroupMem where
  O : Subring ℂ
  I : AddSubgroup ℂ
  mul : ∀ a ∈ O, ∀ b ∈ I, a * b ∈ I
  le : ∀ a ∈ I, a ∈ O
def toAddSubgroupAddMonoidHom (O : Subring ℂ) (π : ℕ) : SubringAddSubgroupToAddSubgroupMem := ⟨O, O.toAddSubgroup.map (AddMonoidHom.mulLeft (π : ℂ)),
  by rintro a u _ ⟨w, v, rfl⟩; exact ⟨a * w, O.mul_mem u v, mul_left_comm _ _ _⟩, by rintro _ ⟨w, v, rfl⟩; exact mul_mem (natCast_mem O π) v⟩
def valuationBound (V : ValuationSubring ℂ) : SubringAddSubgroupToAddSubgroupMem := ⟨V.toSubring, ⟨⟨⟨{a | V.valuation a < 1}, fun u v => V.valuation.map_add_lt u v⟩, by simp⟩,
  fun u => by simpa using u⟩, fun a u b v => (map_mul V.valuation a b).trans_lt
    ((mul_le_of_le_one_left' ((V.valuation_le_one_iff a).2 u)).trans_lt v), fun a u => (V.valuation_le_one_iff a).1 (le_of_lt u)⟩
def residueIdentity (p : ℕ) : Subring ℂ where
  carrier := {a | ∃ (k : ℕ) (z : ℤ), (p : ℂ) ^ k * a = z}
  mul_mem' := fun ⟨k, z, e⟩ ⟨l, w, f⟩ => ⟨k + l, z * w, by rw [Int.cast_mul, ← e, ← f]; ring⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := fun ⟨k, z, e⟩ ⟨l, w, f⟩ => ⟨k + l, p ^ l * z + p ^ k * w, by push_cast; rw [← e, ← f]; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := fun ⟨k, z, e⟩ => ⟨k, -z, by rw [Int.cast_neg, ← e, mul_neg]⟩
theorem eqvIffResidueIdentity (p0 : p ≠ 0) {α β : FlipCondition n ℚ} : Eqv p N α β ↔ ∀ i j, (idealEqFinrank α - idealEqFinrank β) i j ∈ (toAddSubgroupAddMonoidHom (residueIdentity p) N).I := by
  have p1 : ∀ k : ℕ, (p : ℂ) ^ k ≠ 0 := fun k => pow_ne_zero k (Nat.cast_ne_zero.2 p0)
  refine ⟨fun ⟨k, A, e⟩ i j => ⟨A i j / p ^ k, ⟨k, _, mul_div_cancel₀ _ (p1 k)⟩, ?_⟩, fun h => ?_⟩
  · show (N : ℂ) * _ = _
    rw [← mul_div_assoc, div_eq_iff (p1 k), mul_comm _ (_ ^ k)]
    simpa using (congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j)).symm
  have : ∀ i j, ∃ (k : ℕ) (z : ℤ), (p : ℂ) ^ k * (idealEqFinrank α - idealEqFinrank β) i j = N * z := fun i j =>
    let ⟨w, ⟨k, z, e⟩, f⟩ := h i j; ⟨k, z, by rw [← f, ← e]; exact mul_left_comm _ _ _⟩
  choose k z e using this
  obtain ⟨K, b⟩ := (Set.finite_range fun x : Fin n × Fin n => k x.1 x.2).bddAbove
  refine ⟨K, of fun i j => p ^ (K - k i j) * z i j, Matrix.ext fun i j => Rat.cast_injective (α := ℂ) ?_⟩
  have := congrArg ((p : ℂ) ^ (K - k i j) * ·) (e i j)
  simp only [← mul_assoc, ← pow_add, Nat.sub_add_cancel (b ⟨(i, j), rfl⟩)] at this
  simpa [mul_assoc, mul_left_comm] using this
theorem matrixIdentity_805 {k : ℕ} (A : PrimrecConstCondition m n ℤ) (A' : PrimrecConstCondition n k ℤ) : matrixInProof_49 (A * A') = matrixInProof_49 A * matrixInProof_49 A' := Matrix.map_mul (f := Int.castRingHom ℂ)
theorem matrixIdentity_471 (A : FlipCondition n ℤ) : idealEqFinrank (isAlgebraicIff A) = matrixInProof_49 A := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem mulEqEval (A : PrimrecConstCondition m n ℤ) {x : MatrixMvPolynomialCondition n ℤ} {z : ℤ} (h : ∀ i, z ∣ x i) (i) : z ∣ (A *ᵥ x) i :=
  show z ∣ ∑ j, A i j * x j from Finset.dvd_sum fun j _ => (h j).mul_left _
theorem polynomialEqMvPolynomial {φ : PrimrecConstCondition n m ℤ} {δ : FlipCondition n ℚ} {δ₁ : FlipCondition m ℚ} (e : δ * isAlgebraicIff φ = isAlgebraicIff φ * δ₁) : idealEqFinrank δ * matrixInProof_49 φ = matrixInProof_49 φ * idealEqFinrank δ₁ := by
  rw [← show Top.U.mvPolynomialInProof_5 ℂ (isAlgebraicIff φ) = matrixInProof_49 φ from Matrix.ext fun _ _ => Rat.cast_intCast _]
  exact (Top.U.mvPolynomialIdentity_15 δ _).symm.trans ((congrArg (Top.U.mvPolynomialInProof_5 ℂ) e).trans (Top.U.mvPolynomialIdentity_15 _ δ₁))
theorem castMulInrBoundEq (k : ℤ) (a : MatrixMvPolynomialCondition n ℤ) : zeroLocusGt (k • a) = (k : ℚ) • zeroLocusGt a := funext fun _ => Int.cast_mul _ _
def inrBound (W : Submodule ℤ (MatrixMvPolynomialCondition n ℤ)) : CoeffConstantZeroCondition n where
  carrier := {x | ∃ d : ℕ, 0 < d ∧ ∃ a ∈ W, zeroLocusGt a = (d : ℚ) • x}
  add_mem' := by
    rintro x y ⟨d, d0, a, u, e⟩ ⟨d', d1, a', u', e'⟩
    refine ⟨d * d', mul_pos d0 d1, (d' : ℤ) • a + (d : ℤ) • a', add_mem (W.smul_mem _ u) (W.smul_mem _ u'), ?_⟩
    rw [show zeroLocusGt ((d' : ℤ) • a + (d : ℤ) • a') = zeroLocusGt _ + zeroLocusGt _ from funext fun _ => Int.cast_add _ _, castMulInrBoundEq, castMulInrBoundEq, e, e']
    push_cast; module
  zero_mem' := ⟨1, one_pos, 0, zero_mem _, by rw [AdelicGaloisAction.aevalIff_16, smul_zero]⟩
  smul_mem' := by
    rintro q x ⟨d, d0, a, u, e⟩
    exact ⟨d * q.den, mul_pos d0 q.den_pos, q.num • a, W.smul_mem _ u, by
      rw [castMulInrBoundEq, e, smul_smul, smul_smul, Nat.cast_mul, mul_assoc, Rat.den_mul_eq_num, mul_comm]⟩
theorem matrixIdentity_960 (a : MatrixMvPolynomialCondition n ℤ) : matrixInProof_49 (ad L ℤ a) = ad L ℂ (adjoinEqA a) := AdelicGaloisAction.mapMatrixIdentity_8 L (Int.castRingHom ℂ) a
theorem castIntCastCastEq (a : MatrixMvPolynomialCondition n ℤ) : LT.A.idealEqFinrank (zeroLocusGt a) = adjoinEqA a := funext fun _ => Rat.cast_intCast _
theorem castSubgroupZModEq (a b : MatrixMvPolynomialCondition n ℤ) : zeroLocusGt (ad L ℤ a *ᵥ b) = ad L ℚ (zeroLocusGt a) *ᵥ zeroLocusGt b :=
  (castInProof _ _).trans (congrArg (· *ᵥ zeroLocusGt b) (AdelicGaloisAction.mapMatrixIdentity_8 L (Int.castRingHom ℚ) a))

namespace SubringAddSubgroupToAddSubgroupMem
variable (J : SubringAddSubgroupToAddSubgroupMem) {A : PrimrecConstCondition m n ℂ} {x : MatrixMvPolynomialCondition n ℂ}
theorem subringIdentityColIdentity (a : ∀ i j, A i j ∈ J.O) (b : ∀ i, x i ∈ J.O) (i : Fin m) : (A *ᵥ x) i ∈ J.O :=
  show ∑ j, A i j * x j ∈ _ from sum_mem fun j _ => mul_mem (a i j) (b j)
theorem sumMemMulCommMem (a : ∀ i j, A i j ∈ J.O) (b : ∀ i, x i ∈ J.I) (i : Fin m) : (A *ᵥ x) i ∈ J.I :=
  show ∑ j, A i j * x j ∈ _ from sum_mem fun j _ => J.mul _ (a i j) _ (b j)
theorem matrixInProof_73 (a : ∀ i j, A i j ∈ J.I) (b : ∀ i, x i ∈ J.O) (i : Fin m) : (A *ᵥ x) i ∈ J.I :=
  show ∑ j, A i j * x j ∈ _ from sum_mem fun j _ => mul_comm (x j) _ ▸ J.mul _ (b j) _ (a i j)
theorem matrixMembership_4 (A : PrimrecConstCondition m n ℤ) (i j) : matrixInProof_49 A i j ∈ J.O := intCast_mem _ _
theorem matrixSumApplyMem (b : ∀ i, x i ∈ J.O) (i j) : ad L ℂ x i j ∈ J.O := by
  rw [ad, Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (b k) (intCast_mem _ _)
theorem matrixSumApplyMem_2 (b : ∀ i, x i ∈ J.I) (i j) : ad L ℂ x i j ∈ J.I := by
  rw [ad, Matrix.sum_apply]; exact sum_mem fun k _ => (mul_comm _ _).subst (motive := (· ∈ J.I)) (J.mul _ (intCast_mem _ (L.c k i j)) _ (b k))
variable (hN : (N : ℂ) ∈ J.I)
include hN
theorem natDegreeBound {z : ℤ} (h : (N : ℤ) ∣ z) : (z : ℂ) ∈ J.I := by
  obtain ⟨w, rfl⟩ := h
  rw [mul_comm, Int.cast_mul, Int.cast_natCast]; exact J.mul _ (intCast_mem _ w) _ hN
theorem continuousAtGt {A A' : PrimrecConstCondition m n ℤ} (h : expSym N A A') (i j) : (matrixInProof_49 A - matrixInProof_49 A') i j ∈ J.I := by
  have := J.natDegreeBound hN (h i j); rwa [Matrix.sub_apply, Int.cast_sub] at this
theorem matrixMembership_57 {u : FlipCondition n ℤ} (h : ∀ a, expSym N (u * ad L ℤ a) (ad L ℤ (u *ᵥ a) * u)) (b : ∀ i, x i ∈ J.O) (i j) :
    (matrixInProof_49 u * ad L ℂ x - ad L ℂ (matrixInProof_49 u *ᵥ x) * matrixInProof_49 u) i j ∈ J.I := by
  let F := LinearMap.mulLeft ℂ (matrixInProof_49 u) ∘ₗ matrixInProof_14 L ℂ - LinearMap.mulRight ℂ (matrixInProof_49 u) ∘ₗ matrixInProof_14 L ℂ ∘ₗ (matrixInProof_49 u).mulVecLin
  show F x i j ∈ _
  rw [pi_eq_sum_univ' x, map_sum, Matrix.sum_apply]
  refine sum_mem fun k _ => ?_
  have := J.continuousAtGt hN (h (Pi.single k 1)) i j
  rw [matrixIdentity_805, matrixIdentity_805, matrixIdentity_960, matrixIdentity_960, mulIdentity_14, singleIdentity_12] at this
  rw [map_smul]
  exact J.mul _ (b k) _ this
end SubringAddSubgroupToAddSubgroupMem

variable {D D₁ : Dt} {c : MatrixMvPolynomialCondition D.n ℝ} {𝔱 U : CoeffConstantZeroCondition D.n}
def ValuationCondition (c : MatrixMvPolynomialCondition D.n ℝ) (𝔱 : CoeffConstantZeroCondition D.n) (W : Submodule ℤ (MatrixMvPolynomialCondition D.n ℤ)) : Prop := (∀ x ∈ W, ∀ y ∈ W, ad D.L ℤ x *ᵥ y ∈ W) ∧
  (∀ a, (∀ y ∈ D.X, HdImpl D y (zeroLocusGt a)) → a ∈ W) ∧ ∀ U h x, ValuationPrimesFinrankCondition c 𝔱 U → zeroLocusGt h ∈ 𝔱 → zeroLocusGt x ∈ U → ad D.L ℤ h *ᵥ x ∈ W
def GeneralPositionImpl (c : MatrixMvPolynomialCondition D.n ℝ) (𝔱 : CoeffConstantZeroCondition D.n) (d : ℕ) : Prop := ∀ W, ValuationCondition c 𝔱 W → ∀ i, (d : ℤ) • (Pi.single i 1 : MatrixMvPolynomialCondition D.n ℤ) ∈ W
theorem gen (sp : AdelicGaloisAction.MvPolynomialSubgroupCondition) (b : ContainsSpecialLinearImpl D c 𝔱) : ∃ d, 0 < d ∧ GeneralPositionImpl c 𝔱 d := by
  let W₀ := sInf {W | ValuationCondition c 𝔱 W}
  have g : ValuationCondition c 𝔱 W₀ := ⟨fun x u y v => Submodule.mem_sInf.2 fun W k => k.1 x (Submodule.mem_sInf.1 u W k) y
    (Submodule.mem_sInf.1 v W k), fun a u => Submodule.mem_sInf.2 fun W k => k.2.1 a u,
      fun U h x r u v => Submodule.mem_sInf.2 fun W k => k.2.2 U h x r u v⟩
  have w : ∀ W, ValuationCondition c 𝔱 W → W₀ ≤ W := fun W k => sInf_le k
  clear_value W₀
  let U' := inrBound W₀
  have colIdentity : ∀ {d d' : ℕ} {a a' x x'}, 0 < d → 0 < d' → zeroLocusGt a = (d : ℚ) • x → zeroLocusGt a' = (d' : ℚ) • x' → ad D.L ℤ a *ᵥ a' ∈ W₀ →
      ad D.L ℚ x *ᵥ x' ∈ U' := fun d0 d1 e e' u =>
    ⟨_, mul_pos d0 d1, _, u, by rw [castSubgroupZModEq, e, e', matrixMapSmulEq, smul_mulVec, mulVec_smul, smul_smul, Nat.cast_mul]⟩
  obtain ⟨⟨U₀, isIntegrallyClosedMvPolynomial, ce, tiImpl⟩, -⟩ := sp D
  have t : ⊤ ≤ U' := isIntegrallyClosedMvPolynomial.sup_eq_top.ge.trans (sup_le ((tiImpl c b.1.1).1.2 U' (fun x ⟨_, d0, a, u, e⟩ x' ⟨_, d1, a', u', e'⟩ =>
      colIdentity d0 d1 e e' (g.1 a u a' u')) fun w k => by
    rw [← neg_mem_iff, ← mulVecLinApplyMulVecMulVecEq b.1.1 k.2]
    refine Submodule.mem_comap.1 (b.2.2.trans (iSup₂_le (a := (submoduleInProof_2 U').comap (ad D.L ℝ c).mulVecLin) fun U r x u =>
      submoduleMembership_3 (fun h s x s' => submoduleMembership ?_) c b.1.2.2 x u) (LinearMap.mem_range_self _ w) :)
    obtain ⟨d, a, a', d0, e, e'⟩ := existsElimInl h x
    exact colIdentity d0 d0 e e' (g.2.2 U a a' r (e ▸ 𝔱.smul_mem _ s) (e' ▸ U.smul_mem _ s'))) fun x u =>
      let ⟨d, a, _, d0, e, _⟩ := existsElimInl x x; ⟨d, d0, a, g.2.1 a ((ce _).1 (e ▸ Submodule.smul_mem _ _ u)), e⟩)
  choose d d0 a u e using fun i => t (x := zeroLocusGt (Pi.single i 1)) trivial
  refine ⟨∏ i, d i, Finset.prod_pos fun i _ => d0 i, fun W k i => ?_⟩
  obtain ⟨r, q⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  rw [q, mul_comm, Nat.cast_mul, mul_smul, ← injectiveMatrix ((e i).trans (castMulInrBoundEq (d i) _).symm)]
  exact W.smul_mem _ (w W k (u i))

section
variable (b : ContainsSpecialLinearImpl D c 𝔱) (s : ∀ a ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U)
include b s
theorem mulEqSubring {W : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ)} (h0 : integralBound 𝔱 ≤ W) (h1 : ∀ x ∈ integralBound U, x ≠ 0 →
    (∀ f : FlipCondition D.n ℂ, (∀ t ∈ integralBound 𝔱, f * ad D.L ℂ t = ad D.L ℂ t * f) → ∃ r : ℂ, r • x = f *ᵥ x) → x ∈ W) : integralBound U ≤ W := fun y u => by
  obtain ⟨I, _, β, χ, e, k⟩ := ProdInductionNonemptyIsAlgebraicTheory.wbImpl b.1 b.2.1
  refine LT.coeffMemE β fun j d => (k j).elim (@h0 _) fun z => h1 _ (ProdInductionNonemptyIsAlgebraicTheory.comapEqValuation β (fun i f => (z i f).elim fun t g => ⟨_, _, e t, g,
    fun _ => valueEqZero_49 (fun r r' w w' => mulVecDotProductEq_4 (L := D.L) r w ▸ integralBoundIff.2 (s r r' w w')) t.2⟩) u d) (β.ne_zero j) fun f cm => ?_
  exact Submodule.mem_span_singleton.1 (LT.coeffMemE β fun i q => by_contra fun o =>
    (z i fun w => o (w ▸ Submodule.mem_span_singleton_self _)).elim fun t g => g (ProdInductionNonemptyIsAlgebraicTheory.addIdentity_11 β (e t) (by
      rw [fderivIdentityEvalEq, mulVec_mulVec, ← cm _ t.2, ← mulVec_mulVec, ← fderivIdentityEvalEq, e, mulVec_smul]) q).symm)
theorem mvPolynomialIffMatrix {f : FlipCondition D.n ℂ} (cm : ∀ t ∈ integralBound 𝔱, f * ad D.L ℂ t = ad D.L ℂ t * f) (z : ∀ t ∈ integralBound 𝔱, f *ᵥ t = 0) :
    ∀ x ∈ integralBound U, f *ᵥ x ∈ integralBound U :=
  mulEqSubring b s (W := (integralBound U).comap f.mulVecLin) (fun t u => (z t u).symm.subst (motive := (· ∈ integralBound U)) (zero_mem _)) fun _ u _ h =>
    let ⟨r, e⟩ := h f cm; e.subst (motive := (· ∈ integralBound U)) (Submodule.smul_mem _ r u)
variable {α : FlipCondition D.n ℚ} (h : MvPolynomialIsHomogeneousCondition D.L α) (f : ∀ a ∈ 𝔱, α *ᵥ a = a)
include h f
omit b s in
theorem subEqMul : ∀ t ∈ integralBound 𝔱, (idealEqFinrank α - 1) *ᵥ t = 0 ∧ (idealEqFinrank α - 1) * ad D.L ℂ t = ad D.L ℂ t * (idealEqFinrank α - 1) := fun t u => by
  have e : idealEqFinrank α *ᵥ t = t := integralBoundLeLinearMap (V := LinearMap.eqLocus (idealEqFinrank α).mulVecLin .id).2 (fun a o => (mvPolynomialIdentity_22 α a).trans (congrArg _ (f a o))) u
  have : idealEqFinrank α * _ = ad D.L ℂ (idealEqFinrank α *ᵥ t) * idealEqFinrank α := Top.U.SubalgebraMatrixCondition_2.ofRealIdentity_3 ℂ h t
  rw [sub_mulVec, e, one_mulVec, sub_self, sub_mul, mul_sub, this, e, one_mul, mul_one]
  exact ⟨rfl, rfl⟩
theorem mvPolynomialIff {x} (u : x ∈ U) : α *ᵥ x ∈ U := by
  have := add_mem (mvPolynomialIffMatrix b s (fun t u => (subEqMul h f t u).2) (fun t u => (subEqMul h f t u).1) _ (integralBoundIff.2 u)) (integralBoundIff.2 u)
  rw [sub_mulVec, one_mulVec, sub_add_cancel] at this
  exact integralBoundIff.1 ((mvPolynomialIdentity_22 α x).subst (motive := (· ∈ integralBound U)) this)
end

theorem sumCongrDotProductSmulEq {v : valuationSubringInProof p} (pp : p.Prime) (p3Impl : Nat.Coprime 3 p) (b : ContainsSpecialLinearImpl D c 𝔱) {δ : FlipCondition D.n ℚ} (t : PrimrecPrimrecRelCondition v c 𝔱 δ) {a} (h : HdImpl D c a) :
    idealEqFinrank δ *ᵥ LT.A.idealEqFinrank a = LT.A.idealEqFinrank a := by
  obtain ⟨⟨j, -, hm, β, -, -, i, -⟩, f, ⟨k, A, e⟩, ty⟩ := t
  let H := aevalIff_2 (LinearMap.ker (B D.L (comapIdentity c)))
  have logInProof_21 : integralBound H ≤ LinearMap.ker (B D.L (comapIdentity c)) := integralBoundLeLinearMap.2 fun _ u => u
  have s : ∀ t ∈ 𝔱, ∀ x ∈ H, ad D.L ℚ t *ᵥ x ∈ H := fun t u x (w : ad D.L ℂ (comapIdentity c) *ᵥ LT.A.idealEqFinrank x = 0) => by
    show B D.L (comapIdentity c) (LT.A.idealEqFinrank _) = 0
    rw [mulVecDotProductEq_4, fderivIdentityEvalEq, fderivIdentityEvalEq, arithmeticEqMvPolynomial, w, show ad D.L ℂ (comapIdentity c) *ᵥ LT.A.idealEqFinrank t = 0 from ProdInductionNonemptyIsAlgebraicTheory.integralBoundEqZero_2 b.2.1 (comapIdentityIffSubmodule.2 b.1.2.2) (integralBoundIff.2 u), valueEqZero,
      zero_mulVec, mulVec_zero, add_zero]
  obtain ⟨P, hP⟩ := existsMatrix H
  have colIdentityMemValuationSubring : ∀ x, idealEqFinrank (isAlgebraicIff P) *ᵥ x ∈ integralBound H := LT.A.wMembership_3 fun j => by
    rw [← LT.A.singleIdentity_4]; exact (mvPolynomialIdentity_22 (isAlgebraicIff P) _).symm.subst (motive := (· ∈ integralBound H)) (integralBoundIff.2 (hP _).1)
  have BinaryPolynomialImpl : ∀ x ∈ integralBound H, idealEqFinrank (isAlgebraicIff P) *ᵥ x = x := integralBoundLeLinearMap (V := LinearMap.eqLocus (idealEqFinrank (isAlgebraicIff P)).mulVecLin .id).2 fun a o =>
    (mvPolynomialIdentity_22 _ a).trans (congrArg _ ((hP a).2 o))
  have q : ∀ x, idealEqFinrank ((3 : ℚ)⁻¹ • ((δ - 1) * isAlgebraicIff P)) *ᵥ x = (3 : ℂ)⁻¹ • ((idealEqFinrank δ - 1) *ᵥ idealEqFinrank (isAlgebraicIff P) *ᵥ x) := fun x => by
    rw [mulVec_mulVec, ← smul_mulVec, ← singleIdentity_4, ← subIdentity_18, ← castEqMatrix]
    exact congrArg (· *ᵥ x) (Matrix.ext fun i j => by simp)
  have F := subEqMul hm.1 f
  have z := @ProdInductionNonemptyIsAlgebraicTheory.small D ((3 : ℚ)⁻¹ • ((δ - 1) * isAlgebraicIff P)) p (SiegelModularVarieties.F.isAlgebraicFinrankBoundMap SiegelModularVarieties.F.cardinalInProof) v pp k (A * P) (by
    rw [smul_comm, ← smul_mul_assoc, e, smul_mul_assoc, smul_smul]; simpa using mulIdentity_7 A P) fun r ⟨x, x0, w⟩ => by
    obtain rfl | tendstoGtAtTop := eq_or_ne r 0
    · simp
    rw [q] at w
    have u : x ∈ integralBound H := (Submodule.smul_mem_iff _ tendstoGtAtTop).1 (w ▸ Submodule.smul_mem _ _
      (mvPolynomialIffMatrix b s (fun t u => (F t u).2) (fun t u => (F t u).1) _ (colIdentityMemValuationSubring x)))
    rw [BinaryPolynomialImpl x u, inv_smul_eq_iff₀ three_ne_zero, sub_mulVec, one_mulVec, sub_eq_iff_eq_add, smul_smul] at w
    replace w : idealEqFinrank δ *ᵥ x = (3 * r + 1) • x := by rw [w, add_smul, one_smul]
    have n1 := ProdInductionNonemptyIsAlgebraicTheory.mvPolynomialIdentity (s := 0) b.1.1 hm.1 i x0 w ((logInProof_21 u).trans (zero_smul _ _).symm)
    have n2Impl := ty x 0 _ x0 (by rw [matrixMapSmulEq, smul_mulVec, show ad D.L ℂ (comapIdentity c) *ᵥ x = 0 from logInProof_21 u]; simp) w
    have toNNRealSubmodule := norm_sub_le (3 * r + 1) 1
    rw [add_sub_cancel_right, n1, norm_mul, norm_one, Complex.norm_ofNat] at toNNRealSubmodule
    have powBoundInProof_3 := (v.V.valuation_le_one_iff _).2 (sub_mem ((v.V.valuation_le_one_iff _).1 (n2Impl.trans (zpow_zero _)).le) (one_mem _))
    rw [add_sub_cancel_right, map_mul, show v.V.valuation 3 = 1 from valuationEqOne_51 pp p3Impl, one_mul] at powBoundInProof_3
    exact ⟨(v.V.valuation_le_one_iff _).1 powBoundInProof_3, by linarith⟩
  have := mulEqSubring b s (W := LinearMap.ker (idealEqFinrank δ - 1).mulVecLin) (fun t u => (F t u).1) (fun x u x0 k => by
    obtain ⟨r, w⟩ := k _ fun t u => (F t u).2
    have := z (b := 3⁻¹ * r) ⟨x, x0, by rw [q, BinaryPolynomialImpl x u, ← w, smul_smul]⟩
    exact w.symm.trans (by rw [(mul_eq_zero.1 this).resolve_left (by norm_num), zero_smul]))
      (integralBoundIff (u := a).2 ((LT.A.comapIdentityIdentity_3 c (isAdicCompleteIdeal a)).symm.trans ((congrArg comapIdentity h).trans (funext fun _ => Complex.ofReal_zero))))
  rwa [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero] at this

def subalgebraMatrix (D : Dt) (E : FlipCondition D.n ℂ) : Prop := E * E = E ∧ ∀ x, E * ad D.L ℂ x = ad D.L ℂ (E *ᵥ x) ∧ ad D.L ℂ x * E = ad D.L ℂ (E *ᵥ x)
theorem continuousLinearMapProj (D : Dt) : ∃ E, subalgebraMatrix D E ∧ (∀ x, intermediateFieldInProof_12 D x ↔ E *ᵥ x = x) ∧ expAevalIdentity fun _ v => ∀ i j, E i j ∈ v.V := by
  obtain ⟨e, subIdentity_4, al, -⟩ := GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.epImpl GaloisActionOnPoints.MemIInfFiniteTendstoIInfTheory.isOpenMemTarget D
  obtain ⟨sq, singleIdentity, -⟩ := GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.epsilonMulVecMulVec D e subIdentity_4
  let r := Complex.ofRealHom.mapMatrix (m := Fin D.n)
  have polynomialEqMvPolynomial : ∀ y, r e *ᵥ comapIdentity y = comapIdentity (e *ᵥ y) := fun y => (comapIdentityEqOfReal e y).symm
  replace singleIdentity : ∀ x, r e * ad D.L ℂ x = ad D.L ℂ (r e *ᵥ x) ∧ ad D.L ℂ x * r e = ad D.L ℂ (r e *ᵥ x) := singleIdentity
  refine ⟨1 - r e, ⟨by rw [sub_mul, one_mul, mul_sub, mul_one, ← map_mul, sq, sub_self, sub_zero], fun x => by
    rw [sub_mul, mul_sub, sub_mulVec, subIdentity, (singleIdentity x).1, (singleIdentity x).2, one_mul, mul_one, one_mulVec]; exact ⟨rfl, rfl⟩⟩, fun x => ?_,
    impMulPos (ofFiniteProdPosGt fun i => ofFiniteProdPosGt fun j => isFractionRingIsAlgebraicIffMem_2 ((al i j).algHom (Complex.ofRealAm.restrictScalars ℚ))) fun p v _ h i j =>
      sub_mem (oMembership_9 v.V.toSubring i j) (h i j)⟩
  rw [sub_mulVec, one_mulVec, sub_eq_self]
  refine ⟨fun h => xEqZero_2 D.mem (Matrix.ext_of_mulVec_single fun i => ?_), fun h y t => by
    rw [Dt.ofRealIdentity_2, ← subIdentity_4.1 y t, ← polynomialEqMvPolynomial, ← (singleIdentity _).2, ← mulVec_mulVec, h, mulVec_zero]⟩
  rw [← (singleIdentity x).2, ← mulVec_mulVec, show (Pi.single i 1 : MatrixMvPolynomialCondition D.n ℂ) = comapIdentity (Pi.single i 1) from
    funext fun s => by by_cases q : s = i <;> simp [comapIdentity, q], polynomialEqMvPolynomial, zero_mulVec]
  exact Submodule.span_le (p := LinearMap.ker (((B D.L x).restrictScalars ℝ) ∘ₗ (Algebra.linearMap ℝ ℂ).compLeft (Fin D.n))).2
    (fun y t => (mulVecDotProductEq _ _).trans (neg_eq_zero.2 (h y t))) (subIdentity_4.2 _).1

theorem sMemEval (J : SubringAddSubgroupToAddSubgroupMem) (b : ContainsSpecialLinearImpl D c 𝔱) {d : ℕ} (G : GeneralPositionImpl c 𝔱 d) {u : FlipCondition D.n ℤ} (hN : (N : ℂ) ∈ J.I)
    (wf : ∀ a, expSym N (u * ad D.L ℤ a) (ad D.L ℤ (u *ᵥ a) * u) ∧ ((∀ y ∈ D.X, HdImpl D y (zeroLocusGt a)) → ∀ i, (N : ℤ) ∣ (u *ᵥ a - a) i))
    {g E : FlipCondition D.n ℂ} (hg : MvPolynomialIsHomogeneousCondition D.L g) (ce : subalgebraMatrix D E) (zMod_11 : ∀ i j, E i j ∈ J.O)
    (fx : ∀ a, (∀ y ∈ D.X, HdImpl D y (zeroLocusGt a)) → E *ᵥ adjoinEqA a = adjoinEqA a ∧ g *ᵥ adjoinEqA a = adjoinEqA a)
    (natDegreeEqQ : ∀ U, ValuationPrimesFinrankCondition c 𝔱 U → ∀ x ∈ integralBound U, (∀ i, x i ∈ J.O) → E *ᵥ x = x → ∀ i, ((g - matrixInProof_49 u) *ᵥ x) i ∈ J.I) (i j) :
    d * ((g - matrixInProof_49 u) * E) i j ∈ J.I := by
  let W : Submodule ℤ (MatrixMvPolynomialCondition D.n ℤ) := (Submodule.pi .univ fun _ => AddSubgroup.toIntSubmodule J.I).comap
    (((g - matrixInProof_49 u) * E).mulVecLin.restrictScalars ℤ ∘ₗ (Algebra.linearMap ℤ ℂ).compLeft _)
  have w : ∀ a, a ∈ W ↔ ∀ i, ((g - matrixInProof_49 u) *ᵥ E *ᵥ adjoinEqA a) i ∈ J.I := fun a => by
    rw [mulVec_mulVec]; exact ⟨fun h i => h i trivial, fun h i _ => h i⟩
  have o : ∀ a i, (E *ᵥ adjoinEqA a) i ∈ J.O := fun a => J.subringIdentityColIdentity zMod_11 fun _ => intCast_mem _ _
  have hE : MvPolynomialIsHomogeneousCondition D.L E := fun x => by rw [← (ce.2 x).2, mul_assoc, ce.1, (ce.2 x).1, (ce.2 x).2]
  have := (w _).1 (G W ⟨fun x r y s => (w _).2 fun i => ?_, fun a r => (w _).2 fun i => ?_, fun U h x r s t => (w _).2
    (natDegreeEqQ U r _ ?_ (o _) (by rw [mulVec_mulVec, ce.1]))⟩ j) i
  · rwa [show adjoinEqA ((d : ℤ) • Pi.single j 1) = (d : ℂ) • adjoinEqA (Pi.single j 1) from funext fun _ => by simp [adjoinEqA], singleIdentity_12, mulVec_mulVec,
      mulVec_smul, mulVec_single_one] at this
  · rw [w] at r s
    have hSubringIdentity_2 := o x
    have matrixIndicatorIdentity := o y
    rw [mulVecDotProductEq_8, fderivIdentityEvalEq, hE.colIdentity]
    generalize E *ᵥ adjoinEqA x = X at *
    generalize E *ᵥ adjoinEqA y = Y at *
    have gy : ∀ i, (g *ᵥ Y) i ∈ J.O := fun i => by
      simpa [sub_mulVec] using add_mem (J.le _ (s i)) (J.subringIdentityColIdentity (J.matrixMembership_4 u) matrixIndicatorIdentity i)
    rw [show (g - matrixInProof_49 u) *ᵥ ad D.L ℂ X *ᵥ Y = ad D.L ℂ ((g - matrixInProof_49 u) *ᵥ X) *ᵥ g *ᵥ Y + ad D.L ℂ (matrixInProof_49 u *ᵥ X) *ᵥ (g - matrixInProof_49 u) *ᵥ Y -
      (matrixInProof_49 u * ad D.L ℂ X - ad D.L ℂ (matrixInProof_49 u *ᵥ X) * matrixInProof_49 u) *ᵥ Y by
        simp only [sub_mulVec, hg.colIdentity, subIdentity, mulVec_sub, ← mulVec_mulVec]; abel]
    exact sub_mem (add_mem (J.matrixInProof_73 (J.matrixSumApplyMem_2 r) gy i) (J.sumMemMulCommMem (J.matrixSumApplyMem (J.subringIdentityColIdentity (J.matrixMembership_4 u) hSubringIdentity_2)) s i)) (J.matrixInProof_73 (J.matrixMembership_57 hN (fun a => (wf a).1) hSubringIdentity_2) matrixIndicatorIdentity i)
  · rw [(fx a r).1, sub_mulVec, (fx a r).2, ← mulIdentity_14]
    simpa [adjoinEqA] using neg_mem (J.natDegreeBound hN ((wf a).2 r i))
  · have k := castIntCastCastEq h ▸ integralBoundIff.2 s
    rw [mulVecDotProductEq_8, fderivIdentityEvalEq, mulVec_mulVec]
    exact mvPolynomialIffMatrix b r.2.1 (fun t q => by
      have := (mulIdentity_3 (L := D.L) (adjoinEqA h) t).symm
      rw [show ad D.L ℂ (adjoinEqA h) *ᵥ t = 0 from ProdInductionNonemptyIsAlgebraicTheory.integralBoundEqZero_2 b.2.1 k q, valueEqZero, sub_eq_zero] at this
      rw [mul_assoc, this, ← mul_assoc, (ce.2 t).1, ← (ce.2 t).2, mul_assoc]) (fun t q => by
      rw [← mulVec_mulVec, show ad D.L ℂ (adjoinEqA h) *ᵥ t = 0 from ProdInductionNonemptyIsAlgebraicTheory.integralBoundEqZero_2 b.2.1 k q, mulVec_zero]) _ (castIntCastCastEq x ▸ integralBoundIff.2 t)

theorem specIdentity_2 (addBound_3 : F.LieSubmoduleCondition) (addBound_2 : AdelicGaloisAction.TorsionValuationSubringCondition) {T₁ : ExpSymYData D₁} {T : ExpSymYData D} (p : Pair T₁ T) {U : CoeffConstantZeroCondition D₁.n} {α : PrimrecConstCondition D.n D₁.n ℚ} {y₁ y σ u u₁}
    (pderivGt : subalgebraInProof_9 D₁ D U α y₁ y) (m₁ : T₁.SrcTgtCoreConditionToRData σ y₁ y₁ u₁) (m : T.SrcTgtCoreConditionToRData σ y y u) (hN : 0 < N) {a A} (h : zeroLocusGt a ∈ U) (q : zeroLocusGt A = α *ᵥ zeroLocusGt a) :
    ∃ b A', zeroLocusGt b ∈ U ∧ zeroLocusGt A' = α *ᵥ zeroLocusGt b ∧ (∀ i, (N : ℤ) ∣ (u₁ N *ᵥ a - b) i) ∧ ∀ i, (N : ℤ) ∣ (u N *ᵥ A - A') i := by
  obtain ⟨E, e, P, valuationLtOne_3, matrixInProof, co⟩ := p
  obtain ⟨G, grImpl⟩ := (AdelicGaloisAction.RangeIsAlgClosedCondition.canonicalHeights_4 D₁ D E e valuationLtOne_3).1 U α
  obtain ⟨b, b1Impl, b2Impl⟩ := AdelicGaloisAction.CountGeneralPositionCondition.valuationPrimesExpSym AdelicGaloisAction.f3Impl addBound_3 AdelicGaloisAction.matrixEqZero_4 AdelicGaloisAction.k addBound_2 co ((matrixInProof σ _ _ fun N => fromBlocksIdentity e (u₁ N) (u N)).2
    ⟨_, _, _, _, _, _, m₁, m, rfl, rfl, fun _ _ => expSym_3⟩) ((((AdelicGaloisAction.RangeIsAlgClosedCondition.canonicalHeights_4 D₁ D E e valuationLtOne_3).2.2 _ _ G grImpl).2.2 _ _).2 pderivGt) N hN (degreeOfEqMinpoly e a A)
    ((grImpl _).2 ⟨zeroLocusGt a, h, by rw [← q]; exact funext fun i => by obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [degreeOfEqMinpoly, zeroLocusGt]⟩)
  obtain ⟨x, mulEqOneCommIsNilpotent, hx⟩ := (grImpl _).1 b1Impl
  obtain rfl : zeroLocusGt (fun i => b (e (.inl i))) = x := funext fun i => (congrFun hx _).trans (by simp [degreeOfEqMinpoly])
  exact ⟨_, fun i => b (e (.inr i)), mulEqOneCommIsNilpotent, funext fun i => (congrFun hx _).trans (by simp [degreeOfEqMinpoly]),
    fun i => by simpa [AdelicGaloisAction.fromBlocksIdentity, degreeOfEqMinpoly, mulVec, dotProduct, ← e.sum_comp] using b2Impl (e (.inl i)),
    fun i => by simpa [AdelicGaloisAction.fromBlocksIdentity, degreeOfEqMinpoly, mulVec, dotProduct, ← e.sum_comp] using b2Impl (e (.inr i))⟩
theorem matrixIdentity_528 {α : PrimrecConstCondition D.n D₁.n ℚ} {z} (l : Top.KInProof D₁ D α z) (y) : ad D.L ℝ (matrixInProof_4 α *ᵥ y + z) * matrixInProof_4 α = matrixInProof_4 α * ad D₁.L ℝ y := by
  rw [addIdentity_2, Matrix.add_mul, l.cenImpl.1, add_zero]; exact (Top.U.SubalgebraMatrixCondition_2.ofRealIdentity_3 ℝ l.lie y).symm
theorem subalgebraInProof_32 {α : PrimrecConstCondition D.n D₁.n ℚ} {z y} {U : CoeffConstantZeroCondition D₁.n} (l : Top.KInProof D₁ D α z) (t : D₁.valuationPrimes U y) : subalgebraInProof_9 D₁ D U α y (matrixInProof_4 α *ᵥ y + z) :=
  ⟨t, l.mem y t.1.1, fun x _ => ⟨fun x' _ => by rw [mulVec_mulVec, l.lie, mulVec_mulVec],
    by rw [← matrixIdentity_8, mulVec_mulVec, matrixIdentity_528 l, mulVec_mulVec]⟩⟩

end PureShimura.HeckeFrobenius.hRBoundIdentity
