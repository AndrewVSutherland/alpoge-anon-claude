import P.SpecialClosureComplexity.AdicCongruenceSubgroups.DivisorsDec
import P.SpecialClosureComplexity.HilbertFunctionBounds.ConstantZeroNumberField
import P.PureShimuraVarieties.HermitianSymmetricDomains.OfRealAmToLinearMap

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.CoeffConstantZeroCondition
open Matrix NumberField genSubgroupEquiv
open L (MvPolynomialIsHomogeneousCondition matrixInProof_21 mulVecDotProductEq matrixMapSmulEq subIdentity addIdentity_2 sumIdentity_2 valueEqZero traceIdentityTraceMulCommEq mulIdentity_13)
open E (snocLast)
open InvariantKernel (matrixInProof_8 instValuationSubringMax)
open W (aevalIff_2)

section
variable {n m : ℕ} {L : LieLattice n} {L₁ : LieLattice m} {T : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)} (R : MemLineSpanInclData L T) {e ε π : FlipCondition n ℂ}
  {J : Matrix (Fin m) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin m) ℂ} (p : MatrixCenDecData L L₁ J J' ε) {Y : MatrixMvPolynomialCondition m ℂ} {u : MatrixMvPolynomialCondition n ℂ}
def xiImpl (L : LieLattice n) (π : FlipCondition n ℂ) (u : MatrixMvPolynomialCondition n ℂ) : ℂ := u ⬝ᵥ isKillingDistinct L ℂ *ᵥ π *ᵥ u
theorem dotProductMulVecEq_2 (σ : ℂ ≃+* ℂ) : σ (xiImpl L π u) = xiImpl L (π.map σ) (σ ∘ u) := by simp [xiImpl, dotProduct, mulVec, isKillingDistinct, map_sum]
theorem mulIdentity_5 (k : Fin R.m) (a b : MatrixMvPolynomialCondition n ℂ) : (R.π (R.valuationSubringInProof_2 k) *ᵥ a) ⬝ᵥ isKillingDistinct L ℂ *ᵥ b = a ⬝ᵥ isKillingDistinct L ℂ *ᵥ R.π k *ᵥ b := by
  rw [mulVec_mulVec, ← valuationSubringEqMul, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
theorem mulBoundInProof_278 (polynomialIdentityLog : MatrixSubalgebraCondition) (v : Val ℂ) {b r : ℝ} (b0Impl : 0 ≤ b) (tendstoGtAtTop : 0 ≤ r) (h : matrixInProof_25 v b π) (q : subringInProof v r u) :
    v.ν (xiImpl L π u) ≤ r * (1 * (b * r)) := logBound_12 Finset.univ (by positivity) fun i _ => (map_mul v.ν _ _).trans_le (mul_le_mul (q i)
  (matrixInProof_25.inlIdentity (A := isKillingDistinct L ℂ) (fun _ _ => (polynomialIdentityLog 2).2.1 v _ (isIntegral_intCast _)) (h.inlIdentity q b0Impl tendstoGtAtTop) one_pos.le (by positivity) i) (v.ν.nonneg _) tendstoGtAtTop)
theorem commuteGtMul (d : (isKillingDistinct L ℂ).det ≠ 0) {x : MatrixMvPolynomialCondition n ℂ} (t : x - e *ᵥ x ∈ T) (k : Fin R.m) (h : ∀ j, R.π j *ᵥ u ≠ 0 → ad L ℂ (R.z j) * e = 0)
    (o : xiImpl L (R.π k) u ≠ 0) : ad L ℂ x * R.π k = R.π k * ad L ℂ x := by
  have a : ∀ j, R.π j *ᵥ u ≠ 0 → ad L ℂ (e *ᵥ x) * R.π j = 0 := fun j w => aEqB_2 fun y => by
    obtain ⟨c, q⟩ := existsSubmoduleMemSpanSingleton R j y
    rw [← mulVec_mulVec, ← q, mulVec_smul, mulVecDotProductEq, mulVec_mulVec, h j w, zero_mulVec, neg_zero, smul_zero, zero_mulVec]
  have b : R.π k * ad L ℂ (e *ᵥ x) = 0 := ((isUnit_iff_isUnit_det _).2 d.isUnit).mul_right_eq_zero.1 (by
    rw [← mul_assoc, ← valuationSubringEqMul, mul_assoc, ← neg_neg (isKillingDistinct L ℂ * _), ← mulIdentity_13, mul_neg, ← mul_assoc, ← transpose_mul,
      a _ fun w => o (by rw [xiImpl, ← mulIdentity_5, w, zero_dotProduct]), transpose_zero, zero_mul, neg_zero])
  rw [← sub_add_cancel x (e *ᵥ x), addIdentity_2, add_mul, mul_add, b, sumIdentity_85 R k t, sumIdentityMulVecSumEq R k t,
    a k fun w => o (by rw [xiImpl, w, mulVec_zero, dotProduct_zero])]
include p
theorem mulIdentityMatrixEq_5 : xiImpl L π (J' *ᵥ Y) = Y ⬝ᵥ isKillingDistinct L₁ ℂ *ᵥ J *ᵥ π *ᵥ J' *ᵥ Y := by rw [traceIdentityTraceMulCommEq, matrixIdentityEqToP p, traceIdentityTraceMulCommEq, xiImpl]
theorem mulIdentity_23 {ι : Matrix (Fin m) (Fin n) ℂ} (h : J * J' * ι = J) : J' * ι = ε := by
  rw [← p.c, ← p.a, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc J, h]
theorem mulVecMulVecSymEq {x : MatrixMvPolynomialCondition m ℂ} {t : GL (Fin m) ℂ} (h : MvPolynomialIsHomogeneousCondition L₁ t.1) (c : ∀ M, M * ad L₁ ℂ x = ad L₁ ℂ x * M → M * t.1 = t.1 * M)
    (q : ad L ℂ (J' *ᵥ x) * π = π * ad L ℂ (J' *ᵥ x)) : xiImpl L π (J' *ᵥ t.1 *ᵥ Y) = xiImpl L π (J' *ᵥ Y) := by
  have := congrArg (· *ᵥ Y) (c (J * π * J') (aEqB_2 fun y => by
    simp only [← mulVec_mulVec]; rw [symInProof p, mvPolynomialInProof_22 p, mulVec_mulVec _ π, ← q, ← mulVec_mulVec]))
  simp only [← mulVec_mulVec] at this
  rw [mulIdentityMatrixEq_5 p, mulIdentityMatrixEq_5 p, this, ← vecMul_transpose t.1 Y, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h.isKillingDistinct t.mul_inv]
theorem nil' (h : IsNilpotent (ad L₁ ℂ Y)) {w : MatrixMvPolynomialCondition n ℂ} {c : ℂ} (finsuppStrictBound : w ≠ 0) (q : ad L ℂ (J' *ᵥ Y) *ᵥ w = c • w) : c = 0 := by
  by_cases z : J *ᵥ w = 0
  · rw [mulVecDotProductEq, ← symMulVecMulVecEq p, z, valueEqZero, zero_mulVec, mulVec_zero, neg_zero, eq_comm, smul_eq_zero] at q
    exact q.resolve_right finsuppStrictBound
  · exact aevalEqZero_2 h z (by rw [mvPolynomialInProof_22 p, q, mulVec_smul])
theorem xEqZero_4 (z : SubmoduleSubalgebraMonoConditionData R e) (h : IsNilpotent (ad L₁ ℂ Y))
    (q : ∀ j, ad L ℂ (R.z j) * e ≠ 0 → ∀ a ∈ T, (R.π j * J' * ad L₁ ℂ Y * J) *ᵥ a = 0) :
    (∀ j, R.π j *ᵥ J' *ᵥ Y ≠ 0 → ad L ℂ (R.z j) * e = 0) ∧ ad L ℂ (J' *ᵥ Y) * e = 0 := by
  have a : ∀ j, R.π j *ᵥ J' *ᵥ Y ≠ 0 → ad L ℂ (R.z j) * e = 0 := fun j w => by_contra fun o => by
    have t : R.c j ∈ T := (R.co j).1
    have := q j o _ t
    simp only [← mulVec_mulVec] at this
    rw [mulVecDotProductEq, mulVec_neg, mulVec_neg, symMulVecMulVecEq p, primrecEqAdd R t, starIdentity, neg_eq_zero, smul_eq_zero] at this
    exact this.elim two_ne_zero w
  have t := (R.dec (J' *ᵥ Y)).1
  have b : ad L ℂ (J' *ᵥ Y - ∑ k, R.π k *ᵥ J' *ᵥ Y) * e = ad L ℂ (J' *ᵥ Y) * e := by
    rw [subIdentity, sumIdentity_2, sub_mul, Finset.sum_mul, Finset.sum_eq_zero fun k _ => ?_, sub_zero]
    obtain ⟨c, w⟩ := existsSubmoduleMemSpanSingleton R k (J' *ᵥ Y)
    by_cases o : R.π k *ᵥ J' *ᵥ Y = 0
    · rw [o, valueEqZero, zero_mul]
    · rw [← w, matrixMapSmulEq, smul_mul_assoc, a k o, smul_zero]
  refine ⟨a, b ▸ aEqB_2 fun y => (mulVec_mulVec _ _ _).symm.trans ((mvPolynomialIsHomogeneous_2 R z (LinearMap.ker (mulVecLin _)) (R.mulEqDiagonal_2 _ t).1
    (fun k w => (((R.mulEqDiagonal_2 _ t).2 k).1).trans ?_) y).trans (zero_mulVec y).symm)⟩
  have := congrArg (· *ᵥ R.z k) b
  simp only [← mulVec_mulVec, w] at this
  rw [nil' p h (R.continuousLinearMapProj k).1 (this.symm.trans ((R.mulEqDiagonal_2 _ t).2 k).1), zero_smul]
theorem valuationBound_14 {x r : MatrixMvPolynomialCondition m ℝ} (hx : x ∈ pts L₁) (t : J' *ᵥ comapIdentity x ∈ T) (a : J.map cjImpl = J) (a' : J'.map cjImpl = J') (k : Fin R.m)
    (c : (R.π k).map cjImpl = R.π (R.valuationSubringInProof_2 k)) : ‖xiImpl L (R.π k) (J' *ᵥ comapIdentity r)‖ ≤ r ⬝ᵥ (-(isKillingDistinct L₁ ℝ * matrixInProof_21 L₁ x)) *ᵥ r ∧
      (xiImpl L (R.π k) (J' *ᵥ comapIdentity r) = 0 → R.π k *ᵥ J' *ᵥ comapIdentity r = 0) := by
  have s : star (comapIdentity r) = comapIdentity r := funext fun i => Complex.conj_ofReal _
  have i : R.π k *ᵥ J' *ᵥ J *ᵥ R.π k *ᵥ J' *ᵥ comapIdentity r = R.π k *ᵥ J' *ᵥ comapIdentity r := by
    rw [mulVec_mulVec _ J' J, p.a, mulVec_mulVec, mulVec_mulVec, mulIdentity_293 R k p.e, ← mulVec_mulVec, mulVec_mulVec _ ε, p.c]
  have M : (-(isKillingDistinct L₁ ℝ * matrixInProof_21 L₁ x)).map Complex.ofReal = -(isKillingDistinct L₁ ℂ * matrixInProof_21 L₁ (comapIdentity x)) := by
    change Complex.ofRealHom.mapMatrix _ = _
    rw [matrixInProof_21, matrixInProof_21, two_smul, two_smul, map_neg, map_mul, map_add, map_add, map_one, map_pow, PureShimura.L.ofRealIdentity_10, PureShimura.L.comapIdentityEqOfRealHom]; rfl
  rw [mulIdentityMatrixEq_5 p]
  have b := mvPolynomialInProof_22 p (comapIdentity x) (R.π k *ᵥ J' *ᵥ comapIdentity r)
  have o : star (comapIdentity r - J *ᵥ R.π k *ᵥ J' *ᵥ comapIdentity r) ⬝ᵥ isKillingDistinct L₁ ℂ *ᵥ J *ᵥ R.π k *ᵥ J' *ᵥ comapIdentity r = 0 := by
    rw [star_sub, show star (J *ᵥ _) = _ from mulVecDotProductEq_7 cjImpl _ _, mulVecDotProductEq_7, mulVecDotProductEq_7, show cjImpl ∘ comapIdentity r = _ from s, s, a, a', c, sub_dotProduct,
      matrixIdentityEqToP p, mulIdentity_5, i, ← mulIdentityMatrixEq_5 p, xiImpl, sub_self]
  rw [mulVec_mulVec _ (ad L ℂ _), sumIdentity_85 R k t, smul_mulVec, mulVec_smul] at b
  obtain ⟨w, hw⟩ : ∃ w, w = J *ᵥ R.π k *ᵥ J' *ᵥ comapIdentity r := ⟨_, rfl⟩
  rw [← hw] at b o i ⊢
  obtain ⟨μ, q, u⟩ : ∃ μ : ℂ, isKillingDistinct L₁ ℂ *ᵥ w = μ • (-(isKillingDistinct L₁ ℂ * matrixInProof_21 L₁ (comapIdentity x))) *ᵥ w ∧ ‖μ‖ = 1 := by
    obtain rfl | finsuppStrictBound := eq_or_ne w 0
    · exact ⟨1, by simp, norm_one⟩
    obtain ⟨μ, q⟩ : ∃ μ : ℂ, matrixInProof_21 L₁ (comapIdentity x) *ᵥ w = μ • w := ⟨1 + 2 * R.α k (J' *ᵥ comapIdentity x) * R.α k (J' *ᵥ comapIdentity x), by
      rw [matrixInProof_21, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, b, mulVec_smul, b, smul_smul, smul_smul, add_smul,
        one_smul]⟩
    have h : μ * μ = 1 := smul_left_injective ℂ finsuppStrictBound (show _ • w = _ • w by
      rw [mul_smul, ← q, ← mulVec_smul, ← q, mulVec_mulVec, PureShimura.L.matrixEqOne_6 (PureShimura.L.comapIdentityIdentity hx), one_mulVec, one_smul])
    exact ⟨-μ, by rw [neg_mulVec, neg_smul_neg, ← mulVec_mulVec, q, mulVec_smul, smul_smul, h, one_smul], by
      rw [norm_neg]; exact (mul_self_eq_one_iff.1 h).elim (· ▸ norm_one) (· ▸ (norm_neg _).trans norm_one)⟩
  have := wIdentity_2 (r := r ⬝ᵥ (-(isKillingDistinct L₁ ℝ * matrixInProof_21 L₁ x)) *ᵥ r) (PureShimura.L.ofRealPosDef hx.2) (q.trans (congrArg (μ • · *ᵥ w) M.symm)) u o (by
    rw [s, ← PureShimura.L.comapIdentityEqOfReal]; simp only [dotProduct, comapIdentity, Complex.ofReal_sum, Complex.ofReal_mul]; rfl)
  rw [s] at this
  exact ⟨this.1, fun z => by rw [← i, this.2 z, mulVec_zero, mulVec_zero]⟩
end
theorem qBound_2 {D D₁ : Dt} {F : snocLast} {ε : FlipCondition D.n ℂ} {q : ℕ} (b : Bc D D₁ F ε q) {w : MatrixMvPolynomialCondition D₁.n ℂ}
    (h : ∀ σ : ℂ ≃+* ℂ, b.J'.map σ *ᵥ w = 0) : w = 0 := by
  rw [← one_mulVec w, ← b.rat.2.2.2.2.2, sum_mulVec]
  exact Finset.sum_eq_zero fun σ _ => by rw [valuationSubringGtMul, ← mulVec_mulVec, h, mulVec_zero]

variable {D D' : Dt} {i : subalgebraInProof D D'} {c q c₁ C C' q₁ : ℕ} {s : EmbeddingDimAddSubgroupToOverData i c q} {τ : periodPair_4 s} (κ : SubalgebraSubgroupFactorizationData τ c₁ C C' q₁)
theorem valuationLePow (polynomialIdentityLog : MatrixSubalgebraCondition) (v : Val ℂ) {r : ℝ} (tendstoGtAtTop : 0 ≤ r) {U : MatrixMvPolynomialCondition κ.D₁.n ℂ} (h : subringInProof v r U) (σ : ℂ ≃+* ℂ) (j : Fin s.R'.m) :
    v.ν (xiImpl D.L (s.R'.π j) (κ.b.J'.map σ *ᵥ U)) ≤ (v.ν q₁)⁻¹ ^ 3 * r ^ 2 :=
  have b0Impl := inv_nonneg.2 (v.ν.nonneg q₁)
  (mulBoundInProof_278 polynomialIdentityLog v b0Impl (mul_nonneg b0Impl tendstoGtAtTop) (matrixInProof_180 (.refl ℂ) polynomialIdentityLog v (s.rtImpl.2.1.pr j).2.1 κ.num.1 κ.b.toAffinePoint.2.1)
    ((matrixInProof_180 σ polynomialIdentityLog v κ.b.rat.2.2.2.1 dvd_rfl κ.b.toAffinePoint.2.1).inlIdentity h b0Impl tendstoGtAtTop)).trans_eq (by ring)
theorem powBoundInProof_755 (polynomialIdentityLog : MatrixSubalgebraCondition) {l : PrImpl} (m : l ∈ τ.𝓛) {y : MatrixMvPolynomialCondition κ.D₁.n ℚ_[l]} {r : ℝ} (tendstoGtAtTop : 0 ≤ r)
    (h : (∀ j, s.R'.π j *ᵥ κ.b.J' *ᵥ ((τ.v l).κ ∘ y) ≠ 0 → ad D.L ℂ (s.R'.z j) * i.e = 0) ∧
      ad D.L ℂ (κ.b.J' *ᵥ ((τ.v l).κ ∘ y)) * i.e = 0)
    (sp : ad κ.D₁.L ℚ_[l] y * (κ.d l m).e = 0 → subringInProof (subIffIdeal l) r ((κ.d l m).t₀⁻¹.1 *ᵥ y)) (σ : ℂ ≃+* ℂ) (j : Fin s.R'.m) :
    (τ.v l).ν (xiImpl D.L (s.R'.π j) (κ.b.J'.map σ *ᵥ ((τ.v l).κ ∘ y))) ≤ ((τ.v l).ν q₁)⁻¹ ^ 3 * r ^ 2 := by
  have prodEqZero := (κ.on l m).2.2.2.2.2.2
  generalize κ.d l m = d at *
  generalize τ.v l = v at *
  have p := integralBound_2 κ.b s.detBound.1.fa.2.2.1
  have elimMono : ∀ σ ρ, ValuationAlgebraMapCondition i.F σ ρ → κ.b.J'.map σ = κ.b.J'.map ρ := fun σ ρ a => Matrix.ext fun x y => a _ (κ.b.rat.2.1 x y)
  have U := valuationLePow κ polynomialIdentityLog v.toVal tendstoGtAtTop (U := v.κ ∘ (d.t₀⁻¹.1 *ᵥ y)) fun k => (v.nm _).trans_le (sp (aEqB_2 fun w => WeilRestrictionEmbeddings.subMemSubmodule_2 v.κ (by
    rw [zero_mulVec, WeilRestrictionEmbeddings.valueEqZero_36]
    refine qBound_2 κ.b fun σ => ?_
    by_cases supportEqUpdate : ∃ ρ, v.commuteInProof ρ ∧ ValuationAlgebraMapCondition i.F σ ρ
    · obtain ⟨ρ, supportEqUpdate, a⟩ := supportEqUpdate
      rw [elimMono σ ρ a, ← show ρ ∘ v.κ ∘ _ = v.κ ∘ _ from funext fun k => supportEqUpdate _, ← mulVecDotProductEq_7, mulVecDotProductEq_7 v.κ, valuationSubringGtMul, algebraMapIdentity_2, mulVec_mulVec,
        ← Matrix.mul_assoc, p.mulIdentity_250, Matrix.mul_assoc, prodEqZero.on.2.1, ← Matrix.mul_assoc, h.2, Matrix.zero_mul, zero_mulVec, WeilRestrictionEmbeddings.valueEqZero_36]
    · rw [← d.cut.2.2.1, ← mul_assoc, ← d.cut.1, mul_assoc, ← mulVec_mulVec, mulVecDotProductEq_7, mulVec_mulVec, (prodEqZero.off σ supportEqUpdate).1,
        zero_mulVec])) k)
  obtain ⟨t, analyticAtId, t1, t2⟩ := WeilRestrictionEmbeddings.tor ((WeilRestrictionEmbeddings.iffAevalIffSubIff v.κ).2 d.ty.1.cardIdentityEqZero.2.1) (u := (l.1 : ℂ) ^ (τ.a l : ℤ))
    (zpow_ne_zero _ (Nat.cast_ne_zero.2 l.2.ne_zero))
  have := WeilRestrictionEmbeddings.iccISupSubtypeEq d.ty.1.cardIdentityEqZero.2.1 (fun y => t.1 *ᵥ (v.κ ∘ y) = v.κ ∘ (d.t₀.1 *ᵥ y)) (by rw [mulVec_zero, WeilRestrictionEmbeddings.valueEqZero_36, mulVec_zero])
    (fun x y a b => by rw [mulVec_add, WeilRestrictionEmbeddings.addIdentity_269, WeilRestrictionEmbeddings.addIdentity_269, mulVec_add, a, b]) (fun k _ y a => by
      rw [t1 k _ ((WeilRestrictionEmbeddings.mulVecMulVecMulVecSmulMem_4 v.κ).2 a), d.tt.2.2 k y a, WeilRestrictionEmbeddings.mapsEq, map_zpow₀, map_natCast, _root_.zpow_mul]) (d.t₀⁻¹.1 *ᵥ y)
  simp only [mulVec_mulVec, Units.mul_inv, one_mulVec] at this
  by_cases supportEqUpdate : ∃ ρ, v.commuteInProof ρ ∧ ValuationAlgebraMapCondition i.F σ ρ
  · obtain ⟨ρ, supportEqUpdate, a⟩ := supportEqUpdate
    obtain ⟨k, hk⟩ := (s.rtImpl.2.1.pr j).2.2.2.2.2 ρ.symm
    rw [elimMono σ ρ a, ← show ρ ∘ v.κ ∘ y = v.κ ∘ y from funext fun k => supportEqUpdate _, ← mulVecDotProductEq_7,
      show s.R'.π j = (s.R'.π k).map ρ from Matrix.ext fun x y => by simp [← hk], ← dotProductMulVecEq_2, v.iso ρ supportEqUpdate]
    by_cases o : xiImpl D.L (s.R'.π k) (κ.b.J' *ᵥ (v.κ ∘ y)) = 0
    · rw [o, map_zero]; positivity
    rw [← this, mulVecMulVecSymEq p (WeilRestrictionEmbeddings.iffSubmoduleMemIInf.1 analyticAtId).1 t2 (commuteGtMul s.R' (L.detNeZero D.mem) ?_ k h.1 o)]
    · exact U (.refl ℂ) k
    rw [prodEqZero.on.2.2.2]
    obtain w | w := τ.evalEqSuccAbove.mem.2.2.2.2 <;> rw [w]
    exacts [Submodule.span_mono (Set.image_mono s.detBound.2.1) s.detBound.1.mu.2.2.2.2.1, (sub_self τ.x).symm ▸ zero_mem _]
  · rw [← this, mulVecMulVecSymEq (p.map σ) (WeilRestrictionEmbeddings.iffSubmoduleMemIInf.1 analyticAtId).1 t2 (by
      rw [← d.cut.2.2.2.1, mulVecDotProductEq_7, mulVec_mulVec, (prodEqZero.off σ supportEqUpdate).1, zero_mulVec, valueEqZero, zero_mul, mul_zero])]
    exact U σ j

theorem aevalEqPolynomial_2 (oneLtLog : MvPolynomialSubgroupCondition) (normBoundInProof_10 : NumberFieldPrimeCondition_8) (polynomialIdentityLog : MatrixSubalgebraCondition) (idealSpan_3 : ContinuousFderivCondition) : MonotoneCharZeroCondition := by
  intro c c₁
  refine (oneLtLog c₁).imp fun C₀ h C C' hC => (h C hC).elim fun E sp => ⟨2 * E + 3 + 2, ?_⟩
  intro D D' i q s τ q₁ κ q₂ a y y' tr e nlImpl pa smImpl
  replace sp := fun l m k h => (sp _ _ _ _ _ _ _ _ _ (κ.d l m) k h).2
  clear h
  have := fderivIdentity_3 s
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have p := integralBound_2 κ.b s.detBound.1.fa.2.2.1
  have q0 := κ.b.toAffinePoint.2.1
  have rangeInclusionDep : matrixInProof_8 (ad κ.D₁.L ℚ y') = ad κ.D₁.L ℂ (comapIdentity (isAdicCompleteIdeal y')) := algebraMapIdentity_2 (Rat.castHom ℂ) y'
  have oneLeMulOfOneLeOfOneLe : IsNilpotent (ad κ.D₁.L ℂ (comapIdentity (isAdicCompleteIdeal y'))) := rangeInclusionDep ▸ nlImpl.map (Rat.castHom ℂ).mapMatrix
  have ce := xEqZero_4 s.R' p (ez s idealSpan_3) oneLeMulOfOneLeOfOneLe (rangeInclusionDep ▸ pa)
  have sY : ∀ σ : ℂ ≃+* ℂ, σ ∘ (κ.b.J' *ᵥ comapIdentity (isAdicCompleteIdeal y')) = κ.b.J'.map σ *ᵥ comapIdentity (isAdicCompleteIdeal y') := fun σ =>
    (mulVecDotProductEq_7 σ _ (comapIdentity (isAdicCompleteIdeal y'))).trans (congrArg _ (funext fun k => map_ratCast σ (y' k)))
  have ar := fun (σ : ℂ ≃+* ℂ) k => valuationBound_14 s.R' (p.map σ) (r := isAdicCompleteIdeal y') (x := κ.x')
    (connectedComponentIn_subset _ _ (κ.b.toAffinePoint.2.2.1.2.2.2.1 _ s.rtImpl.2.1.pt.1.1)) (by
      rw [SubalgebraSubgroupFactorizationData.x', aevalIff_2, L.comapIdentityEqOfReal, show Matrix.map _ Complex.ofReal = (idealEqTop ℂ κ.b.ι).map σ from Matrix.ext fun x y => by simp [idealEqTop],
        mulVec_mulVec, ← valuationSubringGtMul, mulIdentity_23 p κ.b.jjImpl.2.2.2.1]
      exact xMembership_12 s.R' (p.map σ).e (L.toCMemIntegralBound.2 fun φ =>
        L.toRMemSubmodule.1 s.rtImpl.2.1.pt.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))
    (existsEncArr s κ.b.rat.1 σ) (existsEncArr s κ.b.rat.2.1 σ) k (s.rtImpl.2.1.pr k).2.2.2.2.1
  have sumLeMul : ∀ (l : PrImpl) (σ : ℂ ≃+* ℂ) j, (τ.v l).ν (xiImpl D.L (s.R'.π j) (κ.b.J'.map σ *ᵥ comapIdentity (isAdicCompleteIdeal y'))) ≤
      ((τ.v l).ν q₁)⁻¹ ^ 3 * (((τ.v l).ν q₁)⁻¹ ^ E * ((τ.v l).ν q₂)⁻¹) ^ 2 := fun l σ j => by
    have o : ∀ N : ℕ, 0 < N → 1 ≤ ((τ.v l).ν N)⁻¹ := fun N h => by rw [WeilRestrictionEmbeddings.factorizationIdentity_2 _ h]; exact one_le_pow₀ (expLeY l)
    have isIntegralZMod : subringInProof (subIffIdeal l) 1 (Rat.castHom ℚ_[l] ∘ zeroLocusGt y) := fun k => (congrArg norm (Rat.cast_intCast _)).trans_le (Padic.norm_int_le_one _)
    have eyImpl : Rat.castHom ℚ_[l] ∘ y' = (existsCastSubmatrix l a).1 *ᵥ (Rat.castHom ℚ_[l] ∘ zeroLocusGt y) := e ▸ mulVecDotProductEq_7 _ _ _
    rw [show comapIdentity (isAdicCompleteIdeal y') = (τ.v l).κ ∘ Rat.castHom ℚ_[l] ∘ y' from funext fun k => (map_ratCast (τ.v l).κ (y' k)).symm] at ce ⊢
    by_cases m : l ∈ τ.𝓛
    · obtain ⟨k, primeWittVector_2, kK⟩ := (tr.2.2 l).2 m
      rw [(κ.on l m).2.1] at kK
      refine powBoundInProof_755 κ polynomialIdentityLog m (by positivity) ce (fun z => subringInProof_39 (sp l m k ((κ.on l m).2.2.1 ▸ primeWittVector_2) _ z ?_) ?_) σ j
      · rw [eyImpl, mulVec_mulVec]; exact one_mul (1 : ℝ) ▸ matrixInProof_25.inlIdentity kK.1.2.1.1 isIntegralZMod one_pos.le one_pos.le
      · rw [pow_mul', ← WeilRestrictionEmbeddings.factorizationIdentity_2 (τ.v l) q0]; exact le_mul_of_one_le_right (by positivity) (o _ tr.2.1)
    · refine valuationLePow κ polynomialIdentityLog _ (by positivity) (fun k => ((τ.v l).nm _).trans_le ?_) σ j
      rw [eyImpl]
      refine (matrixInProof_25.inlIdentity ((tr.2.2 l).1 m).1 isIntegralZMod (by positivity) one_pos.le k).trans ?_
      rw [mul_one, ← normIdentity_8 (τ.v l)]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (o _ q0))
  have z : ∀ j, s.R'.π j *ᵥ κ.b.J' *ᵥ comapIdentity (isAdicCompleteIdeal y') = 0 := fun j => (ar (.refl ℂ) j).2 (by_contra fun o => by
    have inlInr_6 : ∀ k, (κ.b.J' *ᵥ comapIdentity (isAdicCompleteIdeal y')) k ∈ s.L ⊔ s.L' ⊔ i.F :=
      fderivIdentity (fun a b => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.2.1 a b)) fun k => SubfieldClass.ratCast_mem _ (y' k)
    let η : ↥(s.L ⊔ s.L' ⊔ i.F) := ⟨q₁ ^ (2 * E + 3) * q₂ ^ 2 * xiImpl D.L (s.R'.π j) (κ.b.J' *ᵥ comapIdentity (isAdicCompleteIdeal y')),
      mul_mem (mul_mem (pow_mem (natCast_mem _ _) _) (pow_mem (natCast_mem _ _) _)) (sum_mem (t := Finset.univ) fun k _ => mul_mem (inlInr_6 k)
        (fderivIdentity (A := isKillingDistinct D.L ℂ) (fun _ _ => intCast_mem _ _) (fderivIdentity (fun a b => (le_sup_right.trans le_sup_left : s.L' ≤ s.L ⊔ s.L' ⊔ i.F)
          ((s.rtImpl.2.1.pr j).2.2.1 a b)) inlInr_6) k))⟩
    have f : ∀ φ : ↥(s.L ⊔ s.L' ⊔ i.F) →+* ℂ, ∃ (σ : ℂ ≃+* ℂ) (k : _),
        φ η = q₁ ^ (2 * E + 3) * q₂ ^ 2 * xiImpl D.L (s.R'.π k) (κ.b.J'.map σ *ᵥ comapIdentity (isAdicCompleteIdeal y')) := fun φ => by
      obtain ⟨σ, h⟩ := SpecialClosureComplexity.expAevalIdentity.existsCountableFinBasis (algebraMap _ ℂ) φ
      obtain ⟨k, hk⟩ := (s.rtImpl.2.1.pr j).2.2.2.2.2 σ
      exact ⟨σ, k, (h η).symm.trans ((map_mul σ _ _).trans (by
        rw [dotProductMulVecEq_2, hk, sY, map_mul, map_pow, map_pow, map_natCast, map_natCast]))⟩
    have n0 : 0 ≤ instValuationSubringMax κ.D₁ κ.x' (isAdicCompleteIdeal y') := (norm_nonneg _).trans (ar (.refl ℂ) j).1
    have n1 : ∀ N : ℕ, 0 < N → (N : ℂ) ≠ 0 := fun N h => Nat.cast_ne_zero.2 h.ne'
    have := normBoundInProof_10 _ η 1 _ (fun h => mul_ne_zero (mul_ne_zero (pow_ne_zero _ (n1 _ q0)) (pow_ne_zero _ (n1 _ tr.2.1))) o
      (congrArg Subtype.val h)) one_ne_zero (fun φ => show _ ≤ ((q₁ : ℝ) + q₂) ^ (2 * E + 3 + 2) * instValuationSubringMax κ.D₁ κ.x' (isAdicCompleteIdeal y') by
        obtain ⟨σ, k, h⟩ := f φ
        rw [h, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast, pow_add _ (2 * E + 3)]
        exact mul_le_mul (by gcongr <;> simp) (ar σ k).1 (norm_nonneg _) (by positivity)) fun l _ => ⟨τ.v ⟨l, Fact.out⟩, by
        rw [Rat.cast_one, norm_one]
        refine Finset.prod_le_one₀ (fun φ _ => AbsoluteValue.nonneg _ _) fun φ _ => ?_
        obtain ⟨σ, k, h⟩ := f φ
        have a1 := (τ.v ⟨l, Fact.out⟩).ν.pos (n1 _ q0)
        have a2 := (τ.v ⟨l, Fact.out⟩).ν.pos (n1 _ tr.2.1)
        rw [h, map_mul, map_mul, map_pow, map_pow]
        exact (mul_le_mul_of_nonneg_left (sumLeMul ⟨l, Fact.out⟩ σ k) (by positivity)).trans_eq (by simp only [inv_pow]; field_simp; ring)⟩
    rw [Rat.cast_one, abs_one] at this
    exact (pow_lt_one₀ (by positivity) smImpl Module.finrank_pos.ne').not_ge this)
  have t := zModIff s.R' _ (s.R'.dec _).1 fun k h => (h (z k)).elim
  have u : κ.b.J' *ᵥ comapIdentity (isAdicCompleteIdeal y') = 0 := L.xEqZero_2 D.mem (aEqB_20 s.R' (fun b w => by rw [zero_mulVec, (s.R'.mulEqDiagonal_2 _ t).1 b w]) fun k => by
    rw [zero_mulVec, ((s.R'.mulEqDiagonal_2 _ t).2 k).1, nil' p oneLeMulOfOneLeOfOneLe (s.R'.continuousLinearMapProj k).1 ((s.R'.mulEqDiagonal_2 _ t).2 k).1, zero_smul])
  have : y' = 0 := funext fun k => Rat.cast_eq_zero.1 (Complex.ofReal_eq_zero.1
    (congrFun (qBound_2 κ.b fun σ => by rw [← sY, u, WeilRestrictionEmbeddings.valueEqZero_36]) k))
  have : zeroLocusGt y = 0 := by rw [← one_mulVec (zeroLocusGt y), ← a.inv_mul, ← mulVec_mulVec, ← e, this, mulVec_zero]
  exact funext fun k => Int.cast_eq_zero.1 (congrFun this k)
end PureShimura.AdicIndexBounds.CoeffConstantZeroCondition
