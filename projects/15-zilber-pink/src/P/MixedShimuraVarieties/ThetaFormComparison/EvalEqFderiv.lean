import P.MixedShimuraVarieties.CutOutByForms.MatrixSubmoduleCompletionCondition
import P.MixedShimuraVarieties.ThetaFormComparison.MvPolynomialPowBound
import P.MixedShimuraVarieties.ThetaFormComparison.ImLmToC

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace MixedShimuraBounds.E
open Matrix Complex PureShimura PureShimura.L MixedShimura PureShimuraBounds.K PureShimuraBounds.AckLeAckLtAckRightTheory MixedShimura.ProjectiveVarietiesImpl
open MixedShimura.S hiding vEqZero_6 addSubmonoidInProof existsEndIsPrimitiveRoot
open PureShimuraBounds (A IsAlgebraicSubringCondition submoduleCompletion casesZero)
variable {s : Sc} {n m : ℕ} {D : Datum n} {L' : LieLattice m} {α : Matrix (Fin m) (Fin n) ℚ} {β : Matrix (Fin n) (Fin m) ℚ} {y : MatrixMvPolynomialCondition n ℝ}

theorem dEqZero_27 (a : InrInlCondition_2 D L' α β) (h : SubRelCondition D y) {d : MatrixMvPolynomialCondition n ℚ} (d0 : d ∈ G D ℚ 0) (q : α *ᵥ d = 0)
    (k : (subgroupEquiv_4 D ℚ - β * α)ᵀ *ᵥ isKillingDistinct D.L ℚ *ᵥ d = 0) : d = 0 := by
  have c : ∀ z ∈ G D ℚ 0, α *ᵥ z = 0 → ofRealIdentity_3 ℝ z ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ ofRealIdentity_3 ℝ d = 0 := fun z p q => by
    have := congrArg (dotProduct z) k
    rw [dotProduct_mulVec, vecMul_transpose, sub_mulVec, ← mulVec_mulVec, q, (subgroupEquivEqBinaryPolynomial_2 p).1, mulVec_zero, sub_zero] at this
    rw [← mvPolynomialIdentity_79, mvPolynomialIdentity_34]
    simpa [dotProduct, MixedShimura.ofRealIdentity_3] using congrArg (Rat.cast : ℚ → ℝ) this
  exact funext fun i => Rat.cast_eq_zero.1 (congrFun (a.zeroLocusGt (d := ofRealIdentity_3 ℝ d) h (generalLinearGroupMembership (Rat.castHom ℝ) d0)
    ((mvPolynomialIdentity_34 α d).trans (funext fun i => by simp [q])) (c D.w (finsuppStrictBound (R := ℚ)) (a.subringInProof_25 (R := ℚ))) (c d d0 q)) i)
theorem existsDimSubgroupEquiv [u : submoduleInProof_25 s D.L 0] [CsImpl ℚ s D.w 0] [mulIdentity s m 0] [CsImpl ℚ s α 0] [CsImpl ℚ s β 20] (a : InrInlCondition_2 D L' α β) (h : SubRelCondition D y) :
    ∃ β', CsImpl ℚ s β' 50 ∧ InrInlCondition_2 D L' α β' ∧ ∀ x z, ad D.L ℚ (β' *ᵥ x) *ᵥ β' *ᵥ z = β' *ᵥ ad L' ℚ x *ᵥ z := by
  have := u.dim
  have zeroLocusGt := @dEqZero_27 _ _ _ _ _ _ _ a h
  have q1Impl : α * (subgroupEquiv_4 D ℚ - β * α) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, a.inv, Matrix.one_mul]; exact sub_eq_zero.2 (a.mvPolynomialIdentity_75 (R := ℚ))
  have q2Impl : subgroupEquiv_4 D ℚ * (subgroupEquiv_4 D ℚ - β * α) = subgroupEquiv_4 D ℚ - β * α := by rw [mul_sub, ← Matrix.mul_assoc, a.b0Impl, subgroupEquivIdentity_3]
  have q3Impl : (subgroupEquiv_4 D ℚ - β * α)ᵀ * (subgroupEquiv_4 D ℚ - β * α)ᵀ = (subgroupEquiv_4 D ℚ - β * α)ᵀ := by
    rw [← transpose_mul, sub_mul, q2Impl, Matrix.mul_assoc, q1Impl, Matrix.mul_zero, sub_zero]
  have : CsImpl ℚ s (subgroupEquiv_4 D ℚ - β * α) 24 := ⟨integralBound s _⟩
  generalize subgroupEquiv_4 D ℚ - β * α = Q at *
  have q0 : ∀ v, Q *ᵥ v ∈ G D ℚ 0 ∧ α *ᵥ Q *ᵥ v = 0 := fun v =>
    ⟨by rw [← q2Impl, ← mulVec_mulVec]; exact matrixEqZero_4 _, by rw [mulVec_mulVec, q1Impl, zero_mulVec]⟩
  obtain ⟨N, _, q4Impl, d⟩ : ∃ N, CsImpl ℚ s N 30 ∧ Qᵀ * isKillingDistinct D.L ℚ * Q = Qᵀ * N ∧ ∀ v, Q *ᵥ v = 0 → v ⬝ᵥ N *ᵥ v = v ⬝ᵥ v :=
    ⟨Qᵀ * isKillingDistinct D.L ℚ * Q + (1 - Qᵀ), ⟨integralBound s _⟩, by linear_combination (norm := noncomm_ring) q3Impl * (1 - isKillingDistinct D.L ℚ * Q), fun v e => by
      simp [add_mulVec, sub_mulVec, ← mulVec_mulVec, e, dotProduct_mulVec v Qᵀ, vecMul_transpose]⟩
  replace d : N * N⁻¹ = 1 := mul_nonsing_inv _ (Ne.isUnit fun e => by
    obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 e
    refine v0 (dotProduct_self_eq_zero.1 ((d v (zeroLocusGt (q0 v).1 (q0 v).2 ?_)).symm.trans (by rw [e, dotProduct_zero])))
    rw [mulVec_mulVec, mulVec_mulVec, q4Impl, ← mulVec_mulVec, e, mulVec_zero])
  have a' : InrInlCondition_2 D L' α ((1 - Q * N⁻¹ * Qᵀ * isKillingDistinct D.L ℚ) * β) := ⟨by simp [← Matrix.mul_assoc, Matrix.mul_sub, q1Impl, a.inv],
    by simp [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, q2Impl, a.b0Impl], a.ker, a.hom⟩
  refine ⟨_, ⟨integralBound s _⟩, a', fun x z => sub_eq_zero.1 (zeroLocusGt (sub_mem (addMembership_2 (j := 0) (k := 0) (a'.mvPolynomialMembership_19 x) (a'.mvPolynomialMembership_19 z)) (a'.mvPolynomialMembership_19 _)) ?_ ?_)⟩
  · rw [← mvPolynomialEqA α, ← mvPolynomialEqA (_ * β), mulVec_sub, a'.mvPolynomialIdentity_40, a'.mvPolynomialEqU, a'.mvPolynomialEqU, a'.mvPolynomialEqU, sub_self]
  rw [mulVec_sub, mulVec_sub, sub_eq_zero]
  refine .trans (dotProduct_eq _ 0 fun v => ?_) ?_
  · rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, ← neg_inj, ← vecMulTransposeDotProductMulVecEq, mulVecDotProductEq, ← mvPolynomialEqA (_ * β),
      (a.existsMemPtsSubMembership (q0 v).1).1 (q0 v).2 _ (a'.mvPolynomialMembership_19 x)]
    simp
  · rw [← mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, show Qᵀ * isKillingDistinct D.L ℚ * (1 - Q * N⁻¹ * Qᵀ * isKillingDistinct D.L ℚ) = 0 by
      linear_combination (norm := noncomm_ring) -(q4Impl * N⁻¹ + Qᵀ * d) * Qᵀ * isKillingDistinct D.L ℚ - q3Impl * isKillingDistinct D.L ℚ, zero_mulVec]

theorem evalEqFderiv (x : SubmoduleFrameSubalgebraEmbGraphData) {F : ℕ → ℕ} (γ : submoduleCompletion F) : SubringCharZeroCondition (casesZero F) := by
  intro n D μ₀ h₀ g r B 𝔲 e f R ⟨smImpl, existsCastSubmatrix, ⟨sd, _⟩, c1, c2, _⟩
  obtain ⟨y₀, v, t, h, hvImpl, ht, rfl⟩ := id h₀
  obtain ⟨s, b, l⟩ : ∃ s : Sc, s.R = R ∧ s.mvPolynomialInProof_3 60 ≤ casesZero F R := ⟨sAImpl sd.1, rfl, powBoundInProof_5 γ (by omega) R⟩
  subst b
  obtain ⟨u, _⟩ := idealInProof (s := s) smImpl le_rfl
  have := u.dim
  have : mulIdentity s B.D.n 0 := ⟨sd.2.1.1⟩
  have : CsImpl ℚ s e.α 0 := existsNeZeroInjective c1
  have : ∀ i, CsImpl ℚ s (primrecEqAdd e (Pi.single i 1)) 0 := fun i => existsNeZeroInjective fun _ _ => c2 i _ _
  have c3Impl : ∀ z, CsImpl ℚ s z 56 → ∀ i j, PureShimuraBounds.matrixInProof_38 (casesZero F s.R) (primrecEqAdd e z i j) := fun z _ i j => by
    have := denLeNum ForAllDataInProof.denIsIntegral (subringMono (coeffGt s 60 (q := (∑ k, z k • primrecEqAdd e (Pi.single k 1)) i j)) l)
    simp only [← map_smul, ← map_sum, ← pi_eq_sum_univ'] at this
    exact ⟨Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le this.2), this.1⟩
  have : CsImpl ℚ s (e.α * e.αᵀ) 2 := ⟨integralBound s _⟩
  have : CsImpl ℚ s (subgroupEquiv_4 D ℚ * (e.αᵀ * (e.α * e.αᵀ)⁻¹)) 20 := ⟨integralBound s _⟩
  obtain ⟨β, _, a, hm⟩ := existsDimSubgroupEquiv (s := s) (L' := B.D.L) (α := e.α) (β := subgroupEquiv_4 D ℚ * (e.αᵀ * (e.α * e.αᵀ)⁻¹)) ⟨by
    obtain ⟨c, hc⟩ := freeAlgebraLePow e
    rw [← Matrix.mul_assoc, aevalEqCoeff fun _ => (subgroupEquivIff e).2, ← Matrix.mul_assoc]
    exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (PosDef.mul_conjTranspose_self _ fun p q o => by
      simpa [hc] using congrArg (· ᵥ* c) o).isUnit), by rw [← Matrix.mul_assoc, subgroupEquivIdentity_3], fun _ => subgroupEquivIff e, fun z => (e.colIdentity z).2.1⟩ h
  have k : ∀ y ∈ affineHeightIdeal D y₀, matrixMvPolynomial_3 D y v t ∈ hermitianDomain D (matrixMvPolynomial_3 D y₀ v t) ∧ (e.σ (matrixMvPolynomial_3 D y v t)).2 = mvPolynomialInProof_5 ℝ e.α *ᵥ y := fun y q => by
    have m := (normLeExp h hvImpl ht).2 ⟨y, q, v, hvImpl, t, ht, rfl⟩
    refine ⟨m, funext fun i => ofReal_injective (congrFun ((vMembership_4 e m).2.1.trans (?_ : _ = comapIdentity _)) i)⟩
    rw [mulVec_smul, ← a.mvPolynomialIdentity_75 (R := ℂ), ← mulVec_mulVec, (subgroupEquivEqComapIdentity (affineHeightIdeal.appIdentity_4 q) hvImpl ht).1, mulVec_sub, mulVec_smul, mulVec_smul, a.subringInProof_25, comapIdentityEqOfReal,
      ← mapMatrixEqMvPolynomial ofRealHom]
    rw [smul_zero, sub_zero, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]; rfl
  obtain ⟨m, o'⟩ := k y₀ (mem_connectedComponentIn h)
  obtain ⟨y, q, o, -⟩ := a.gEqInl h ((connectedComponentIn_eq (o' ▸ (vMembership_4 e m).1.2)).le (mem_connectedComponentIn B.D.mem))
  obtain ⟨μ, m, o⟩ : ∃ μ ∈ hermitianDomain D (matrixMvPolynomial_3 D y₀ v t), (e.σ μ).2 = B.D.y₀ := ⟨_, (k y q).1, (k y q).2.trans o⟩
  have colIdentity := fun p q => (idealSpanIdentity_10 e x h₀ p q).1.symm
  have smImpl : ∀ {k} (M : Matrix (Fin n) (Fin k) ℚ) (c : MatrixMvPolynomialCondition k ℚ), ∑ i, c i • primrecEqAdd e (M *ᵥ Pi.single i 1) = primrecEqAdd e (M *ᵥ c) := fun M c => by
    simp only [← map_smul, ← map_sum, ← mulVec_smul, ← mulVec_sum, ← pi_eq_sum_univ']
  have z0 : ∀ p, (subgroupEquiv_4 D ℚ - β * e.α) *ᵥ p ∈ G D ℚ 0 := fun p => by
    rw [sub_mulVec, ← mulVec_mulVec]; exact sub_mem (matrixEqZero_4 p) (a.mvPolynomialMembership_19 _)
  have z1Impl : ∀ p, ∀ q ∈ G D ℚ 0, primrecEqAdd e ((subgroupEquiv_4 D ℚ - β * e.α) *ᵥ p) * primrecEqAdd e q = primrecEqAdd e q * primrecEqAdd e ((subgroupEquiv_4 D ℚ - β * e.α) *ᵥ p) := fun p q o => by
    rw [← sub_eq_zero, colIdentity, e.inj.2.2.2 _ (z0 p) (by
      rw [sub_mulVec, mulVec_sub, subgroupEquivIdentity, mulVec_mulVec, ← Matrix.mul_assoc, a.inv, Matrix.one_mul, sub_self]) q o, map_zero]
  refine ⟨n, ⟨fun i => primrecEqAdd e (β *ᵥ Pi.single i 1), fun i => primrecEqAdd e ((subgroupEquiv_4 D ℚ - β * e.α) *ᵥ Pi.single i 1), mvPolynomialInProof_22 μ, OptimalSubvarieties.rankLeMinpoly (e.σ μ).1,
    Fintype.linearIndependent_iff.2 fun c o => congrFun (?_ : c = 0), fun i j => ?_, fun _ => (idealSpanIdentity_4 e x _).2.1, fun _ => (idealSpanIdentity_4 e x _).2.1,
    fun _ => ⟨fun _ => z1Impl _ _ (a.mvPolynomialMembership_19 _), fun _ => z1Impl _ _ (z0 _)⟩, (vMembership_4 e m).1.1.2, (((x.G.f.coefficientNormInProof_4 g).1 _ (vMembership_4 e m).1.1.2).2.2.2.2 _).2 (mEqN fun φ => ?_)⟩,
    (le_of_add_le_left existsCastSubmatrix).trans ((s.up (i := 0)).trans l), (subgroupEquivEval s _ _).trans l, fun i => c3Impl _ ⟨integralBound s _⟩, fun i => c3Impl _ ⟨integralBound s _⟩⟩
  · rw [smImpl] at o
    have := congrArg (e.α *ᵥ ·) (f (β *ᵥ c - mapDomainEqDegree D ℚ (β *ᵥ c) • D.w) (sub_mem (S := Submodule ℚ _) (a.mvPolynomialMembership_19 c) ((G D ℚ 0).smul_mem _ finsuppStrictBound)) ?_)
    · simpa [mulVec_sub, mulVec_smul, subringInProof_25 e, a.inv] using this
    rintro p (q | q) <;> rw [subIdentity, matrixMapSmulEq, sub_mulVec, smul_mulVec, show ad D.L ℚ D.w *ᵥ p = _ from q]
    · have i : _ ∈ G D ℚ 1 := sub_mem (addMembership_2 (j := 0) (k := 1) (a.mvPolynomialMembership_19 c) q) ((G D ℚ 1).smul_mem (mapDomainEqDegree D ℚ (β *ᵥ c)) q)
      rw [Nat.cast_one, one_smul]
      refine e.inj.2.1 _ ((cartanMatrixIdentity e x i).trans ?_) (valueEqZero_280 e i)
      rw [mvPolynomialEqA, ← avImpl e x h₀ _ (subgroupEquivEqBinaryPolynomial q).1, o]
      simpa using (mulIdentity_239 x 0 0 0 0 0).symm
    · rw [mulIdentity_77 (minAnalyticAt h) _ q, smul_smul, mul_comm, Nat.cast_ofNat, sub_self]
  · rw [colIdentity, hm, ← smImpl]
    simp [ad, Pi.single_apply]
  · have p : ∀ {k} (c : MatrixMvPolynomialCondition k ℝ) (M : Fin k → SiegelModularVarieties.matrixSymplecticGroup g ℚ), (∑ i, c i • mvPolynomialInProof_5 ℝ (M i)).map φ = ∑ i, (φ ∘ c) i • M i := fun c M =>
      (map_sum φ.mapMatrix _ _).trans (Finset.sum_congr rfl fun i _ => mvPolynomialIdentity_39 φ _ _)
    refine .trans ?_ (mvPolynomialIdentity_70 (e := e) x m φ).symm
    rw [Matrix.map_add _ φ.map_add, Finset.smul_sum]
    simp only [smul_smul]
    refine (congrArg₂ _ (p ((2 : ℝ) • B.D.y₀) _) (p _ _)).trans ?_
    rw [smImpl, smImpl, ← o, ← iioInProof e m, castHomIdentity_2, ← map_add, sub_mulVec, mulVec_mulVec, add_sub_cancel, (pPImpl e x _).1]
end MixedShimuraBounds.E
