import P.PureShimuraBounds.SpreadingOutSubrings.RowPowThree

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralLieConnections.P
open Matrix Finset Complex Filter Topology PureShimura.L
open GaloisActionOnPoints (HasDerivAtCondition)
open matrixInProof_3 (DepTauCardDepData)
open MonodromyFramework.AlgImpl (yMemPts_2 addIdentityMulVecNegEq mulVecSmulMulVecSubEq vIdentity_6 ofRealIdentity_9 addIdentity_116)
variable {D : Dt} {K : HasDerivAtCondition D} {μ : IdealMembershipIsOpenIsCompactData K} {n N N' N'' : ℕ} {c : LstSubgroupCondition μ n} {y : MatrixMvPolynomialCondition D.n ℝ} {A B R : Type} [CommRing A] [CommRing B]
  [CommRing R]

theorem mulIdentity_878 (φ : A →+* B) (φ' : B →+* R) (g : Matrix (Fin N) (Fin N') B) (h : Matrix (Fin N') (Fin N'') R)
    (Q : MvPolynomial (Fin N) A) : constantCoeffEqAdd φ' h (constantCoeffEqAdd φ g Q) = constantCoeffEqAdd (φ'.comp φ) (g.map φ' * h) Q := by
  refine (MvPolynomial.eval₂_comp_left (MvPolynomial.eval₂Hom _ _) _ _ Q).trans (congrArg₂ (MvPolynomial.eval₂ · · Q)
    (RingHom.ext fun a => MvPolynomial.eval₂Hom_C _ _ _) ?_)
  rw [mapMatrixIdentity, Matrix.map_mul, ← mulVec_mulVec]
  exact congrArg₂ _ (Matrix.ext fun _ _ => MvPolynomial.eval₂Hom_C _ _ _) (funext fun _ => MvPolynomial.eval₂Hom_X' _ _ _)
theorem mvPolynomialIdentity_94 (φ : A →+* B) (Q : MvPolynomial (Fin N) A) : constantCoeffEqAdd φ 1 Q = MvPolynomial.map φ Q := by
  rw [constantCoeffEqAdd, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec, MvPolynomial.map_eq_eval₂Hom_C_comp]; rfl
theorem mvPolynomialIdentity_50 (φ : A →+* B) (φ' : B →+* R) (g : Matrix (Fin N) (Fin N') B) (Q : MvPolynomial (Fin N) A) :
    MvPolynomial.map φ' (constantCoeffEqAdd φ g Q) = constantCoeffEqAdd (φ'.comp φ) (g.map φ') Q := by rw [← mvPolynomialIdentity_94, mulIdentity_878, Matrix.mul_one]
theorem mulIdentity_71 (φ : A →+* B) (g : Matrix (Fin N) (Fin N') B) (h : Matrix (Fin N') (Fin N'') B) (Q : MvPolynomial (Fin N) A) :
    constantCoeffEqAdd φ (g * h) Q = constantCoeffEqAdd (.id B) h (constantCoeffEqAdd φ g Q) := (mulIdentity_878 φ (.id B) g h Q).symm
theorem mvPolynomialIdentity_43 (φ : A →+* B) (g : Matrix (Fin N) (Fin N') B) (Q : MvPolynomial (Fin N) A) :
    constantCoeffEqAdd (.id B) g (MvPolynomial.map φ Q) = constantCoeffEqAdd φ g Q := by rw [← mvPolynomialIdentity_94, ← mulIdentity_71, Matrix.one_mul]
theorem rankIdentity_12 {m : ℕ} {S : Matrix (Fin N) (Fin m) ℂ} {T : Matrix (Fin N') (Fin m) ℂ} (h : ∀ x, S *ᵥ x = 0 ↔ T *ᵥ x = 0) :
    S.rank = T.rank := add_right_cancel (S.mulVecLin.finrank_range_add_finrank_ker.trans
  ((Submodule.ext h : LinearMap.ker S.mulVecLin = LinearMap.ker T.mulVecLin) ▸ T.mulVecLin.finrank_range_add_finrank_ker.symm))
theorem famEqConstantCoeff {E : Matrix (Fin N) (Fin D.n) ℂ} {X : Matrix (Fin D.n) (Fin N) ℂ} {S : Matrix (Fin N') (Fin D.n) ℂ} (e : E * X = 1)
    (h : ∀ x, E *ᵥ x = 0 → S *ᵥ x = 0) : S * X * E = S := ext_iff_mulVec.2 fun x => by
  rw [← sub_eq_zero, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_sub]
  exact h _ (by rw [mulVec_sub, mulVec_mulVec, e, one_mulVec, sub_self])
theorem overEqLift {F : Type} [CommRing F] {m : ℕ} {ι : Type} {E : Matrix (Fin N) (Fin m) F} {X : Matrix (Fin m) (Fin N) F} (e : E * X = 1)
    {S T : Matrix ι (Fin N) F} (h : S * E = T * E) : S = T := by
  simpa only [Matrix.mul_assoc, e, Matrix.mul_one] using congrArg (· * X) h
theorem isUnitInProof_103 {a b : FlipCondition N B} (h : IsUnit (a * b)) : IsUnit a :=
  (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left (det_mul a b ▸ (isUnit_iff_isUnit_det _).1 h))
theorem powEqZero_11 (hy : y ∈ D.X) {s : ℂ} (hs : s * s = -1) {q : MatrixMvPolynomialCondition D.n ℂ} (e : D.ofRealIdentity_2 y *ᵥ q = s • q) : ad D.L ℂ q ^ 3 = 0 :=
  ext_iff_mulVec.2 fun x => by
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact MonodromyFramework.AlgImpl.submoduleExpSym (E := (D.ofRealIdentity_2 y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) hs (MonodromyFramework.AlgImpl.expIdentity (yMemPts_2 hy)) (MonodromyFramework.AlgImpl.shift e) x

section
variable {P : RangeIsAlgClosedCondition A N n} {φ : A →+* μ.M} {𝓔 : Matrix (Fin N) (Fin D.n) μ.M} (ok : P.SubringLamCondition) (re : Real c P φ 𝓔)
include ok re
theorem uMembership_10 (U : AddSubmonoid (MatrixMvPolynomialCondition D.n μ.M)) (s : ∀ a, ∀ r ∈ U, φ a • r ∈ U) (h : ∀ w b, c.row w b ∈ U) (i : Fin N) :
    𝓔 i ∈ U := by
  obtain ⟨k, z, r, e⟩ := Submodule.mem_span_set'.1 (ok.gen.ge trivial : Pi.single i 1 ∈ _)
  choose w b p using fun j => (r j).2
  refine (congrArg (· ∈ U) ?_).mp (U.sum_mem (t := univ) fun j _ => s (z j) _ (h (w j) (b j)))
  simp only [← rowIdentity_3 re, ← smul_vecMul, ← sum_vecMul]
  refine (congrArg (· ᵥ* 𝓔) (funext fun l => ?_)).trans (single_one_vecMul i 𝓔)
  simpa [p, Pi.single_apply, apply_ite φ] using congrArg φ (congrFun e l)
theorem uMembershipMemSetOfEqEq {u v : MatrixMvPolynomialCondition D.n μ.M} (h : ∀ w b, c.row w b ⬝ᵥ u = c.row w b ⬝ᵥ v) : 𝓔 *ᵥ u = 𝓔 *ᵥ v := funext fun i =>
  uMembership_10 ok re ⟨⟨{r | r ⬝ᵥ u = r ⬝ᵥ v}, fun a b => by simp only [Set.mem_setOf_eq, add_dotProduct] at *; rw [a, b]⟩, by simp⟩
    (fun _ _ a => (smul_dotProduct _ _ _).trans ((congrArg _ a).trans (smul_dotProduct _ _ _).symm)) h i
theorem rowIdentity_11 {Y : Matrix (Fin D.n) (Fin N) μ.M} (e : 𝓔 * Y = 1) : (∀ b, c.row [] b ⬝ᵥ Y *ᵥ (φ ∘ P.h) = 0) ∧
    ∀ i b, c.row [i] b ⬝ᵥ Y *ᵥ (φ ∘ P.h) = if i = b then -1 else 0 := by
  have : CharZero μ.M := charZero_of_injective_algebraMap (algebraMap ℂ μ.M).injective
  simp only [← rowIdentity_3 re, ← dotProduct_mulVec, mulVec_mulVec, e, one_mulVec, ← φ.map_dotProduct, ok.flipCondition]
  refine ⟨fun b => ?_, fun i b => by split_ifs <;> simp⟩
  have a := congrArg (· *ᵥ Y *ᵥ (φ ∘ P.h)) (re.lie.2 (Y *ᵥ (φ ∘ P.h)))
  simp only [← mulVec_mulVec, show ∀ x, ad D.L μ.M x *ᵥ x = 0 from fun x => funext fun k =>
    CharZero.eq_neg_self_iff.1 (congrFun (mulVecDotProductEq x x) k), mulVec_zero] at a
  have g := congrArg (fun M => φ ∘ (M *ᵥ P.h)) ok.grImpl.2
  simp only [mulVec_mulVec _ 𝓔, e, one_mulVec, RangeIsAlgClosedCondition.ad] at a
  simp only [← mulVec_mulVec, mapMatrixIdentity φ P.l (_ *ᵥ _), mapMatrixIdentity φ (continuousInProof_2 _ _), continuousIdentity, ← a, mulVec_zero, neg_mulVec] at g
  exact neg_eq_zero.1 ((map_neg φ _).symm.trans (congrFun g b).symm)
end
theorem lift (hy : y ∈ D.X) {ι κ : Type} {S : Matrix ι κ μ.M} {S'} (h : SubringMatrixCondition_7 μ y S S') {ε : μ.O y →ₐ[ℂ] ℂ} (e : ∀ a, ε a = μ.val y a) :
    ∃ S₁ : Matrix ι κ (μ.O y), S₁.map (μ.O y).val.toRingHom = S ∧ S₁.map ε.toRingHom = S' :=
  ⟨of fun i j => ⟨_, (h i j).1⟩, rfl, Matrix.ext fun i j => (e _).trans (h i j).2⟩

theorem existsIdealSpan (ch : PureShimura.N.EqvSymCondition) (auImpl : PureShimura.N.SubfieldCountableCondition) (jt : MvPolynomialSpanBoundCondition) : SubringAddSubgroupCondition :=
    fun D s l H ν 𝒬 E₀ sh ⟨_, ⟨rk, analyticAtInProof, mvPolynomialInProof, tendstoGtAtTop, _⟩, g0Impl⟩ K μ c A _ P φ 𝓔 y ε ok re r v => by
  have hy := r.1
  obtain ⟨⟨computableInProof_147, lieLeNorm⟩, -, i3Impl⟩ := sh.inv
  replace lieLeNorm := fun g => (lieLeNorm ℂ ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 computableInProof_147.factorial_ne_zero)⟩ g).1
  rw [← sh.hasFDerivAtIdentity.1] at lieLeNorm i3Impl
  have o : ∀ i k, 𝓔 i k ∈ μ.O y := uMembership_10 ok re ⟨⟨{r | ∀ k, r k ∈ μ.O y}, fun a b k => add_mem (a k) (b k)⟩, fun _ => zero_mem _⟩
    (fun a _ b k => mul_mem (v a).1 (b k)) (monomialMemK r)
  have ev : SubringMatrixCondition_7 μ y 𝓔 (𝓔.map (μ.val y)) := fun i k => ⟨o i k, rfl⟩
  refine ⟨o, ?_⟩
  generalize 𝓔.map (μ.val y) = V at ev
  have mv := fun (z : MatrixMvPolynomialCondition D.n ℂ) i => subringInProof_10.inlIdentity_2 hy (ev i) fun k => subringInProof_10.const hy (z k)
  have lm : ∀ z, V * ad D.L ℂ z = P.ad ε (V *ᵥ z) * V := fun z => Matrix.ext fun i j =>
    (ev.mul hy (SubringMatrixCondition_7.ad hy fun k => subringInProof_10.const hy (z k)) i j).2.symm.trans ((congrArg (fun M => μ.val y (M i j)) (re.lie.2 _)).trans
      ((SubringMatrixCondition_7.continuousInProof_2 hy (fun _ _ _ => v _) (mv z)).mul hy ev i j).2)
  have toPArithmeticAction : ∀ w b, μ.val y ∘ c.row w b = (ε ∘ P.supportMemIdeal w b) ᵥ* V := fun w b => rowIdentity_3 re w b ▸ funext fun k =>
    (subringInProof_10.inlIdentity_2 hy (fun i => v _) fun i => ev i k).2
  have kV : ∀ x, V *ᵥ x = 0 ↔ CutOutInWeightContainsSpecial D x := fun x => ⟨fun h => (((jt D K μ _ c).2 y r).1 x).2.2.1 fun w b _ => by
    rw [toPArithmeticAction, ← dotProduct_mulVec, h, dotProduct_zero], fun h => funext fun i => (mv x i).2.symm.trans ((congrArg _ (congrFun
      ((uMembershipMemSetOfEqEq ok re fun w b => ((jt D K μ _ c).1 x h w b).trans (dotProduct_zero _).symm).trans (mulVec_zero _)) i)).trans
        (subringInProof_10.aevalIff hy).2)⟩
  obtain ⟨Y, hY⟩ := mulEqOne_19 ((rankIdentity_12 fun x => (kV x).trans (mvPolynomialInProof x).symm).trans rk)
  obtain ⟨X, hX⟩ := mulEqOne_19 rk
  obtain ⟨FactorsThroughIffModuleFiniteTheory, hM⟩ := mulEqOne_19 re.lie.1
  have fIff : ∀ w b z, subringInProof_10 μ y (c.row w b ⬝ᵥ FactorsThroughIffModuleFiniteTheory *ᵥ (φ ∘ P.h)) z → (μ.val y ∘ c.row w b) ⬝ᵥ Y *ᵥ (ε ∘ P.h) = z := fun w b z e => by
    rw [← rowIdentity_3 re, ← dotProduct_mulVec, mulVec_mulVec, hM, one_mulVec] at e
    rw [toPArithmeticAction, ← dotProduct_mulVec, mulVec_mulVec, hY, one_mulVec]
    exact (subringInProof_10.inlIdentity_2 hy (fun i => v _) fun i => v _).2.symm.trans e.2
  obtain ⟨p, p1, -, -, -, primrecGt⟩ := hptImpl auImpl jt r (fun b => fIff _ _ _ ((rowIdentity_11 ok re hM).1 b ▸ subringInProof_10.aevalIff hy)) fun i b => fIff _ _ _ (by
    rw [(rowIdentity_11 ok re hM).2]; split_ifs; exacts [(subringInProof_10.ackMembership hy).existsCharZeroIsAlgClosed hy, subringInProof_10.aevalIff hy])
  rw [← kV, mulVec_sub, mulVec_mulVec, hY, one_mulVec, sub_eq_zero] at primrecGt
  have matrixSumApply := AutomorphicForms.P.chartMulIdentity ch auImpl hy
  have valuationLtOne_9 : V * X * E₀ = V := famEqConstantCoeff hX fun x h => (kV x).2 ((mvPolynomialInProof x).1 h)
  refine ⟨?_, fun g gi => ?_⟩
  · have ex : ∀ Z, ad D.L ℂ Z ^ 3 = 0 → Lie.expBound_7 s.L (E₀ *ᵥ Z) * E₀ = E₀ * D.e2 Z ∧ Lie.expBound_7 s.L (E₀ *ᵥ Z) ∈ ChevalleyGroups.G H ⊤ ⊤ := fun Z z =>
      ⟨by simp only [Lie.expBound_7, Dt.e2, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, sq, ← Matrix.mul_assoc E₀, analyticAtInProof, Matrix.mul_assoc (ad s.L ℂ _)], i3Impl _ (overEqLift hX (by
          simpa only [pow_three, ← Matrix.mul_assoc E₀, analyticAtInProof, Matrix.mul_assoc (ad s.L ℂ _), Matrix.mul_zero, Matrix.zero_mul]
            using congrArg (E₀ * ·) z))⟩
    have t := (AutomorphicForms.P.chartImpl ch auImpl hy).2.1.2
    have e1 : D.ofRealIdentity_2 D.y₀ *ᵥ D.co D.y₀ y = -I • D.co D.y₀ y := (((ch D).1 _ AutomorphicForms.P.mvPolynomialEqSum).2 y hy).1 ▸ mulVecSmulMulVecSubEq D.mem _
    obtain ⟨q, q1Impl, q2Impl⟩ : ∃ q, D.ofRealIdentity_2 y *ᵥ q = I • q ∧ AutomorphicForms.P.E D y *ᵥ (-I • comapIdentity D.y₀) = -I • comapIdentity y + p - q :=
      ⟨p - I • (comapIdentity y - AutomorphicForms.P.E D y *ᵥ comapIdentity D.y₀), by rw [mulVec_sub, p1, mulVec_smul, ← t, addIdentityMulVecNegEq (yMemPts_2 hy), smul_sub I p],
        by rw [mulVec_smul]; module⟩
    obtain ⟨a1, a2⟩ := ex (-D.co D.y₀ y) (powEqZero_11 AutomorphicForms.P.mvPolynomialEqSum MonodromyFramework.AlgImpl.memOfValuationLeOne_2 (by rw [mulVec_neg, e1, smul_neg]))
    obtain ⟨b1Impl, b2Impl⟩ := ex q (powEqZero_11 hy I_mul_I q1Impl)
    have m := mul_mem a2 b2Impl
    have z : (Lie.expBound_7 s.L (E₀ *ᵥ -D.co D.y₀ y) * Lie.expBound_7 s.L (E₀ *ᵥ q) * E₀) *ᵥ (-I • comapIdentity y + p) = E₀ *ᵥ (-I • comapIdentity D.y₀) := by
      have z0 : ∀ u, D.ofRealIdentity_2 y *ᵥ u = I • u → ad D.L ℂ q *ᵥ u = 0 := fun u e => by
        rw [← vIdentity_6 e, mulVec_mulVec, AutomorphicForms.P.differentiableOnIdentity hy q1Impl, zero_mulVec]
      have z1Impl : ad D.L ℂ q *ᵥ (-I • comapIdentity y + p) = -q := by
        rw [mulVec_add, z0 p p1, add_zero, mulVec_smul, mulVecDotProductEq, show ad D.L ℂ (comapIdentity y) *ᵥ q = _ from q1Impl, neg_smul_neg, smul_smul,
          I_mul_I, neg_one_smul]
      rw [Matrix.mul_assoc, b1Impl, ← Matrix.mul_assoc, a1, ← mulVec_mulVec, ← mulVec_mulVec, show D.e2 q *ᵥ _ = _ from Eq.trans (by
        rw [Dt.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, z1Impl, mulVec_neg, z0 q q1Impl, neg_zero,
          smul_zero, add_zero, sub_eq_add_neg]) q2Impl.symm, mulVec_mulVec _ (D.e2 _), MonodromyFramework.AlgImpl.mulEqOne_11 D.mem e1, one_mulVec]
    generalize Lie.expBound_7 s.L (E₀ *ᵥ -D.co D.y₀ y) * Lie.expBound_7 s.L (E₀ *ᵥ q) = k at m z
    obtain ⟨u, prodEqZero⟩ := ((lieLeNorm k).1 m).1
    have inrLeValuation : k * E₀ * Y * V = k * E₀ := famEqConstantCoeff hY fun x h => by rw [← mulVec_mulVec, (mvPolynomialInProof x).2 ((kV x).1 h), mulVec_zero]
    have logLeNatAbs : ∀ x, k * E₀ * Y * P.ad ε (V *ᵥ x) = ad s.L ℂ ((k * E₀) *ᵥ x) * (k * E₀ * Y) := fun x => overEqLift hY (by
      rw [Matrix.mul_assoc _ _ V, ← lm, ← Matrix.mul_assoc, Matrix.mul_assoc (ad _ _ _), inrLeValuation, Matrix.mul_assoc, analyticAtInProof,
        ← Matrix.mul_assoc, prodEqZero, mulVec_mulVec, Matrix.mul_assoc])
    refine ⟨k * E₀ * Y, k, m, ⟨isUnitInProof_103 (b := V * X) (by
      rwa [← Matrix.mul_assoc, inrLeValuation, Matrix.mul_assoc, hX, mul_one]), fun x => ?_, ?_⟩, inrLeValuation⟩
    · simpa only [mulVec_mulVec, hY, one_mulVec] using logLeNatAbs (Y *ᵥ x)
    · rw [primrecGt, logLeNatAbs, z, overEqLift hX ((analyticAtInProof _).symm.trans (((congrArg _ (matrixMapSmulEq _ _))).trans g0Impl))]
  have u := (isUnit_iff_isUnit_det _).1 gi.1
  have lE : ∀ x, g * V * ad D.L ℂ x = ad s.L ℂ ((g * V) *ᵥ x) * (g * V) := fun x => by
    rw [Matrix.mul_assoc, lm, ← Matrix.mul_assoc, gi.2.1, mulVec_mulVec, Matrix.mul_assoc]
  have vIdentity_4 : ∀ x, (g * V) *ᵥ x = 0 ↔ CutOutInWeightContainsSpecial D x := fun x => by
    rw [← kV, ← mulVec_mulVec]; exact ⟨eq_zero_of_mulVec_eq_zero u.ne_zero, fun h => by rw [h, mulVec_zero]⟩
  have inlInProof_2 := lE (-I • comapIdentity y + p)
  rw [← mulVec_mulVec, ← primrecGt, matrixMembershipIdentity_2 gi] at inlInProof_2
  have mvPolynomialInProof_12 : g * V * (Y * g⁻¹) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, hY, one_mul, mul_nonsing_inv _ u]
  have eXImpl : g * V * X * E₀ = g * V := by rw [Matrix.mul_assoc g, Matrix.mul_assoc g, valuationLtOne_9]
  refine ⟨?_, fun t => ?_⟩
  · generalize g * V = E at lE vIdentity_4 inlInProof_2 mvPolynomialInProof_12
    have residueEqZero : ∀ (E : Matrix (Fin s.N) (Fin D.n) ℂ) y, y ∈ D.X → (∀ x, E *ᵥ x = 0 ↔ CutOutInWeightContainsSpecial D x) → (E * D.natDegreeNeEval_2 y).rank = (D.natDegreeNeEval_2 y).rank :=
      fun E y m k => rankIdentity_12 fun x => by
        rw [← mulVec_mulVec, k]
        exact ⟨fun h => (smul_eq_zero_iff_right I_ne_zero).1 ((addIdentityMulVecNegEq (yMemPts_2 m) x).symm.trans (h y m)),
          fun h => h ▸ fun _ _ => mulVec_zero _⟩
    have sigmaInProof : ∀ a x, E a ⬝ᵥ ad D.L ℂ (-I • comapIdentity y + p) *ᵥ x = (((s.w a : ℕ) : ℂ) - 1) * (E a ⬝ᵥ x) := fun a x =>
      (congrFun (mulVec_mulVec x E _) a).trans (by rw [inlInProof_2, ← mulVec_mulVec, matrixMembership, mulVec_diagonal]; rfl)
    have w2Impl : ∀ a x, s.w a ≠ 2 → D.ofRealIdentity_2 y *ᵥ x = I • x → E a ⬝ᵥ x = 0 := fun a x h e => countableInProof (s := s) (two_ne_zero.isUnit)
      (Fin.lt_last_iff_ne_last.2 h) (by
        have := sigmaInProof a x
        rw [addIdentity_2, add_mulVec, ← vIdentity_6 e, mulVec_mulVec _ (ad _ _ p), AutomorphicForms.P.differentiableOnIdentity hy p1, zero_mulVec, add_zero, vIdentity_6 e, matrixMapSmulEq,
          smul_mulVec, show ad D.L ℂ (comapIdentity y) *ᵥ x = _ from e, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul] at this
        rw [Fin.val_last, Nat.cast_two]; linear_combination this)
    refine ⟨rankEqN mvPolynomialInProof_12, lE, vIdentity_4, ?_, fun a => ⟨fun h => dotProduct_eq_zero _ fun x => by
      rw [← dotProduct_mulVec, w2Impl a _ h (addIdentityMulVecNegEq (yMemPts_2 hy) x)], fun h => dotProduct_eq _ _ fun x => ?_⟩⟩
    · rw [residueEqZero E y hy vIdentity_4, ← tendstoGtAtTop, residueEqZero E₀ _ AutomorphicForms.P.mvPolynomialEqSum mvPolynomialInProof]
      exact le_antisymm ((congrArg rank ((mul_nonsing_inv_cancel_left _ _ matrixSumApply.u).symm.trans (congrArg _ matrixSumApply.b.symm))).trans_le
        ((rank_mul_le_right _ _).trans (rank_mul_le_left _ _))) ((congrArg rank ((nonsing_inv_mul_cancel_left _ _ matrixSumApply.u).symm.trans
          (congrArg _ matrixSumApply.a.symm))).trans_le ((rank_mul_le_right _ _).trans (rank_mul_le_left _ _)))
    · have a0 : ad D.L ℂ (comapIdentity y) *ᵥ (x - D.pm y *ᵥ x - D.natDegreeNeEval_2 y *ᵥ x) = 0 := by
        simp only [ofRealIdentity_9, addIdentity_116, Dt.ofRealIdentity_2, mulVec_sub, mulVec_add, mulVec_neg, mulVec_smul, MonodromyFramework.AlgImpl.expIdentity (yMemPts_2 hy)]
        module
      have n2Impl : s.w a ≠ 2 := by simp [h]
      have := sigmaInProof a (x - D.pm y *ᵥ x - D.natDegreeNeEval_2 y *ᵥ x)
      rw [addIdentity_2, add_mulVec, matrixMapSmulEq, smul_mulVec, a0, smul_zero, zero_add, w2Impl a _ n2Impl ((MonodromyFramework.AlgImpl.shift p1 _).trans (by
        rw [a0, mulVec_zero, zero_add])), dotProduct_sub, dotProduct_sub, w2Impl a _ n2Impl (addIdentityMulVecNegEq (yMemPts_2 hy) x), h] at this
      rw [← dotProduct_mulVec]
      simp only [Fin.val_zero, Nat.cast_zero] at this
      linear_combination -this
  have tV : ∀ Q ∈ 𝒬, constantCoeffEqAdd ε V (P.τ Q) = constantCoeffEqAdd (Int.castRingHom ℂ) E₀ Q := fun Q m => by
    obtain ⟨η, e⟩ := (μ.hom y hy).1
    obtain ⟨S, s1, s2⟩ := lift hy ev e
    obtain ⟨T, t1, t2⟩ := lift hy (SubringMatrixCondition_7.const hy E₀) e
    have := congrArg (MvPolynomial.map η.toRingHom) (MvPolynomial.map_injective (μ.O y).val.toRingHom Subtype.val_injective
      (a₁ := constantCoeffEqAdd (φ.codRestrict (μ.O y) fun a => (v a).1) S (P.τ Q)) (a₂ := constantCoeffEqAdd (Int.castRingHom _) T Q) (by
        rw [mvPolynomialIdentity_50, mvPolynomialIdentity_50, s1, t1, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _)]; exact t Q m))
    rwa [mvPolynomialIdentity_50, mvPolynomialIdentity_50, s2, t2, RingHom.ext_int (RingHom.comp _ (Int.castRingHom _)) (Int.castRingHom _),
      show η.toRingHom.comp _ = ε from RingHom.ext fun a => (e _).trans (v a).2] at this
  refine ⟨fun i => ⟨g * V * X, (lieLeNorm _).2 ⟨⟨.of_mul_eq_one (E₀ * (Y * g⁻¹)) (by rw [← Matrix.mul_assoc, eXImpl, mvPolynomialInProof_12]), fun x => overEqLift hX ?_⟩,
    fun Q m => by rw [mulIdentity_71, mulIdentity_71, i.2 Q m, mvPolynomialIdentity_43, tV Q m, ← mulIdentity_71, hX, mvPolynomialIdentity_94]⟩, eXImpl.symm⟩, fun ⟨k, m, e⟩ => ⟨gi, fun Q a => by
      rw [← mul_one g, ← hY, ← Matrix.mul_assoc, e, mulIdentity_71, mulIdentity_71, ((lieLeNorm k).1 m).2 Q a, mvPolynomialIdentity_43, ← tV Q a, ← mulIdentity_71, hY, mvPolynomialIdentity_94]⟩⟩
  have := analyticAtInProof (X *ᵥ x)
  rw [mulVec_mulVec, hX, one_mulVec] at this
  rw [Matrix.mul_assoc _ _ E₀, ← this, ← Matrix.mul_assoc, eXImpl, lE, Matrix.mul_assoc (ad _ _ _), eXImpl, mulVec_mulVec]

end PureShimura.IntegralLieConnections.P
