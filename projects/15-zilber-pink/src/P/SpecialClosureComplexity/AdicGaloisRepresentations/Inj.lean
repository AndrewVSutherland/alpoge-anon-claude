import P.PureShimuraVarieties.AdelicGaloisAction.ArithmeticAction
import P.SpecialClosureComplexity.AdicRootDecompositions.RelativeInequalityAt
import P.SpecialClosureComplexity.AdicGaloisRepresentations.IsIntegralCast

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.matrixPowerSeries
open Matrix
open L (mulVecDotProductEq detNeZero mvPolynomialIdentity_4 ofRealPosDef)
open LT (linearMapCompLeft unfoldIfNeg algebraMapIdentity_14 algebraMapMapMulVecEq powIdentity_23 coeffReverseNe)
open E.TraceCompCommExtIffMulVecTheory (prodGt mvPolynomialIff_2 mvPolynomialMemProdGt traceIdentityMulAssocEq countableLeIntermediateField)
open SpecialClosureComplexity (aevalIdentity_2 KeepKeepData MatrixOverCondition EvalElimCondition)
open SpecialClosureComplexity.R (subalgebraValuationSubring SubringCoeffCondition colIdentity lamNeZero_2 integralBoundIff_2 integralBoundAevalIdentity mulIff_9 submoduleLeW uLeAevalIdentity matrixMemIntegralBound integralBoundLeLinearMap integralBoundBound integralBoundMembership qParamIff matrixIdentity_62 colIdentity_2 matrixIdentity_94 integralBoundMembership_2 mulVecDotProduct)
open InvariantKernel (matrixInProof_8)
section
variable {n n' : ℕ} {L : LieLattice n} {L' : LieLattice n'} {S : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)} {e : FlipCondition n ℂ} {e' : FlipCondition n' ℂ}
  {ψ : Matrix (Fin n') (Fin n) ℂ}
theorem subringTotalDegree (h : subalgebraValuationSubring L S e) (s : SubringCoeffCondition L S) : subringInProof_5 L e := by
  refine ⟨h.id, mulIff_9.2 h.mulBoundInProof, fun a u => ext_iff_mulVec.2 fun x => ?_, by_contra fun z => ?_,
    fun V l i => or_iff_not_imp_left.2 fun d => le_antisymm l ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact (h.specIdentity_2 s (s.sub a (u ▸ h.le a)) x).symm
  · obtain ⟨x, x1, x2Impl⟩ := h.ex
    refine x2Impl (h.xEqZero_6 s x1 fun b u => ?_)
    rw [colIdentity, ← u, ← x1, mulVec_mulVec x, not_not.1 (not_exists.1 z b), zero_mulVec]
  · obtain ⟨x, m, x0⟩ := (Submodule.ne_bot_iff _).1 d
    obtain ⟨y, rfl⟩ := l m
    rintro _ ⟨b, rfl⟩
    exact h.min V (fun a u b v w => by rw [h.arithmeticActionImpl s (s.sub a u) w]; exact i a b v) _ m (h.eeImpl y) x0 b
theorem valuationLtOne_3 (p : ψ * e = ψ) {a b : MatrixMvPolynomialCondition n ℂ} (h : e *ᵥ a = e *ᵥ b) : ψ *ᵥ a = ψ *ᵥ b := by
  rw [← p, ← mulVec_mulVec, ← mulVec_mulVec, h]
theorem inj (p : matrixInProof_9 L L' e e' ψ) (a : MatrixMvPolynomialCondition n ℂ) (h : ψ *ᵥ a = 0) : e *ᵥ a = 0 := by
  obtain ⟨⟨i, -, c, -, m⟩, ⟨-, -, -, ⟨x, d⟩, -⟩, p, r, k⟩ := p
  refine (m (_ ⊓ LinearMap.ker ψ.mulVecLin) inf_le_left ?_).elim (fun z => z.le ⟨⟨a, rfl⟩, show ψ *ᵥ e *ᵥ a = 0 by
    rw [mulVec_mulVec, p, h]⟩) fun z => (d (ext_iff_mulVec.2 fun y => ?_)).elim
  · rintro b _ ⟨⟨y, rfl⟩, u⟩
    refine ⟨⟨ad L ℂ (e *ᵥ b) *ᵥ y, show e *ᵥ ad L ℂ (e *ᵥ b) *ᵥ y = ad L ℂ (e *ᵥ b) *ᵥ e *ᵥ y from ?_⟩,
      show ψ *ᵥ ad L ℂ (e *ᵥ b) *ᵥ e *ᵥ y = 0 from ?_⟩
    · rw [mulVec_mulVec, mulVec_mulVec, c _ (by rw [mulVec_mulVec, i])]
    · rw [mulVec_mulVec, k, ← mulVec_mulVec, show ψ *ᵥ e *ᵥ y = 0 from u, mulVec_zero]
  · obtain ⟨b, q⟩ := r.ge ⟨y, rfl⟩
    rw [← mulVec_mulVec, ← show ψ *ᵥ b = e' *ᵥ y from q, ← p, ← mulVec_mulVec, show ψ *ᵥ e *ᵥ b = 0 from (z.ge ⟨b, rfl⟩).2,
      mulVec_zero, zero_mulVec]
theorem matrixInProof_435 (h : subringInProof_5 L e) : matrixInProof_9 L L e e e := ⟨h, h, h.1, rfl, fun a => (h.2.2.1 _ (by rw [mulVec_mulVec, h.1])).symm⟩
theorem mulVecDotProductEq_20 (a b : MatrixMvPolynomialCondition n ℚ) : lamNeZero_2 L (linearMapCompLeft n a) (linearMapCompLeft n b) = ((a ⬝ᵥ isKillingDistinct L ℚ *ᵥ b : ℚ) : ℂ) := by
  simp [isKillingDistinct, mulVec, dotProduct, linearMapCompLeft]
theorem singleIdentity_112 (j : Fin n) : linearMapCompLeft n (zeroLocusGt (Pi.single j 1)) = Pi.single j 1 := funext fun k => by
  show ((((Pi.single j 1 : MatrixMvPolynomialCondition n ℤ) k : ℤ) : ℚ) : ℂ) = _
  rw [Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp
end
theorem eqCommMulVecSmul {n : ℕ} {L : LieLattice n} {D : Dt} {W : CoeffConstantZeroCondition D.n} {e : FlipCondition n ℂ} {e' : FlipCondition D.n ℂ} {ψ : Matrix (Fin D.n) (Fin n) ℂ} {N q q' c : ℕ}
    (p : matrixInProof_9 L D.L e e' ψ) (f : subalgebraValuationSubring D.L (integralBound W) e') (s : SubringCoeffCondition D.L (integralBound W)) (d : D.MatrixSubmoduleCondition W N) (k : ∀ a b, (q : ℂ) * (ψ *ᵥ a) ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ ψ *ᵥ b =
      q' * (ad L ℂ (e *ᵥ a) * ad L ℂ (e *ᵥ b) * e).trace) (v : q * (isKillingDistinct D.L ℤ).det.natAbs ∣ c) : MatrixCastCondition (c * N ^ 2) e' := by
  choose π isUnitInProof_122 hVNotMem using d.2
  have h1 : ∀ a, e' *ᵥ linearMapCompLeft D.n (zeroLocusGt (π a)) = (N : ℂ) • e' *ᵥ linearMapCompLeft D.n (zeroLocusGt a) := fun a => by
    rw [eq_comm, ← mulVec_smul, ← sub_eq_zero, ← mulVec_sub, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← map_sub,
      ← Nat.cast_smul_eq_nsmul ℚ]
    refine s.mulEqZero fun b => (f.mulBoundInProof _ _).trans ((toBilin'_apply' _ _ _).symm.trans ((integralBoundLeLinearMap (S := LinearMap.ker (toBilin' (isKillingDistinct D.L ℂ) _))).2
      (fun x m => (toBilin'_apply' _ _ _).trans ((mulVecDotProductEq_20 _ _).trans ?_)) (f.le b)))
    rw [hVNotMem a x m, Rat.cast_zero]
  have h2 : ∀ a, zeroLocusGt a ∈ W → ∃ a₀, ψ *ᵥ a₀ = e' *ᵥ linearMapCompLeft D.n (zeroLocusGt a) ∧
      ψ * ad L ℂ (e *ᵥ a₀) = (ad D.L ℤ a).map (algebraMap ℤ ℂ) * ψ := fun a m => by
    obtain ⟨a₀, w⟩ := p.2.2.2.1.ge ⟨linearMapCompLeft D.n (zeroLocusGt a), rfl⟩
    refine ⟨a₀, w, (p.2.2.2.2 a₀).trans (ext_iff_mulVec.2 fun x => ?_)⟩
    obtain ⟨y, u⟩ := p.2.2.2.1.le ⟨x, rfl⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec, show ψ *ᵥ a₀ = e' *ᵥ linearMapCompLeft D.n (zeroLocusGt a) from w, ← show e' *ᵥ y = ψ *ᵥ x from u]
    refine (f.arithmeticActionImpl s (s.sub _ (qParamIff m)) (f.eeImpl y)).symm.trans (congrArg (· *ᵥ _) (Matrix.ext fun i j => ?_))
    simp [ad, Matrix.sum_apply, linearMapCompLeft, zeroLocusGt, -zsmul_eq_mul]
  have h3 : ∀ a b, IsIntegral ℤ (((q * N ^ 2 : ℕ) : ℂ) * lamNeZero_2 D.L (linearMapCompLeft D.n (zeroLocusGt a)) (e' *ᵥ linearMapCompLeft D.n (zeroLocusGt b))) := fun a b => by
    obtain ⟨a₀, a1, a2⟩ := h2 _ (isUnitInProof_122 a)
    obtain ⟨b₀, b1Impl, b2Impl⟩ := h2 _ (isUnitInProof_122 b)
    have := (isIntegralInProof q').mul (traceIdentity_4 (bMemO (X := ad L ℂ (e *ᵥ a₀) * ad L ℂ (e *ᵥ b₀) * e)
      (algebraMapIdentity_94 (ad D.L ℤ (π a) * ad D.L ℤ (π b))) (by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a2, Matrix.mul_assoc _ ψ, b2Impl, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc,
          Matrix.mul_assoc, p.2.2.1]) fun x z => by rw [← mulVec_mulVec, inj p x z, mulVec_zero]))
    rw [Int.cast_natCast, ← k, a1, b1Impl, h1, h1, mulVec_smul, smul_dotProduct, dotProduct_smul,
      show _ ⬝ᵥ _ = _ from f.mulBoundInProof _ (e' *ᵥ linearMapCompLeft D.n (zeroLocusGt b)), f.eeImpl] at this
    convert this using 1
    simp only [smul_eq_mul]
    push_cast
    ring
  intro i j
  obtain ⟨m, hm⟩ : (q : ℤ) * (isKillingDistinct D.L ℤ).det ∣ c := Int.natAbs_dvd_natAbs.1 (by rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast])
  have kkImpl : (isKillingDistinct D.L ℤ).map (Int.cast : ℤ → ℂ) = isKillingDistinct D.L ℂ := Matrix.ext fun i j => by simp [isKillingDistinct]
  have := isIntegralCast (isKillingDistinct D.L ℤ).adjugate (x := (isKillingDistinct D.L ℤ).map (Int.cast : ℤ → ℂ) *ᵥ (((q * N ^ 2 : ℕ) : ℂ) • e' *ᵥ Pi.single j 1))
    (fun t => by
      have := h3 (Pi.single t 1) (Pi.single j 1)
      rwa [singleIdentity_112, singleIdentity_112, lamNeZero_2, single_one_dotProduct, ← smul_eq_mul, ← Pi.smul_apply, ← mulVec_smul, ← kkImpl] at this) i
  rw [← countableLeIntermediateField] at this
  convert (isIntegralInProof m).mul this using 1
  have hc : (c : ℂ) = q * ((isKillingDistinct D.L ℤ).det : ℤ) * m := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hm
  show ((c * N ^ 2 : ℕ) : ℂ) * e' i j = (m : ℂ) * (((isKillingDistinct D.L ℤ).det : ℤ) * (((q * N ^ 2 : ℕ) : ℂ) * (e' *ᵥ Pi.single j 1) i))
  rw [mulVec_single_one, col_apply, Nat.cast_mul, Nat.cast_mul, hc]
  ring
variable {D D' : Dt} {U : CoeffConstantZeroCondition D.n} {U' : CoeffConstantZeroCondition D'.n} {β : SpecialClosureComplexity.submoduleInProof_31 D D'} {e : FlipCondition D.n ℂ} {e' : FlipCondition D'.n ℂ} {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ}
theorem gEqInl {g : FlipCondition D.n ℂ} (h : ∀ ω ∈ prodGt D.L ℚ, ∃ z : ℂ, g * matrixInProof_8 ω = z • g) : ∀ b ∈ integralBound (aevalIdentity_2 D U), ∃ a ∈ integralBound U, g *ᵥ a = g *ᵥ b :=
  integralBoundBound (V := (integralBound U).map g.mulVecLin) ((submoduleLeW (V := ((((integralBound U).map g.mulVecLin).comap g.mulVecLin).restrictScalars
    ℚ).comap (linearMapCompLeft D.n))).2 fun ω u a v => (h ω u).elim fun z w => ⟨z • linearMapCompLeft D.n a, Submodule.smul_mem _ _ (qParamIff v),
      show g *ᵥ _ = g *ᵥ _ by rw [← matrixIdentity_62, mulVec_mulVec, w, smul_mulVec, mulVec_smul]⟩)
theorem isNonarchimedeanIff {ω : FlipCondition D.n ℚ} (u : ω ∈ prodGt D.L ℚ) {z : ℂ} (m : z ∈ spectrum ℂ (matrixInProof_8 ω)) : star z = z := by
  have c : ω.map (Rat.cast : ℚ → ℝ) ∈ prodGt D.L ℝ := mvPolynomialMemProdGt u
  refine starEqZ (ofRealPosDef D.mem.2) ?_ m
  generalize ω.map (Rat.cast : ℚ → ℝ) = r at c
  have k : rᵀ * isKillingDistinct D.L ℝ = isKillingDistinct D.L ℝ * r := mvPolynomialIdentity_4 fun a b => by
    rw [← mulVec_mulVec, dotProduct_mulVec a rᵀ, vecMul_transpose, traceIdentityMulAssocEq c, mulVec_mulVec]
  rw [mul_neg, neg_mul, ← mul_assoc, k, mul_assoc, ((Commute.one_right r).add_right
    (((show Commute r (ad D.L ℝ D.y₀) from mvPolynomialIff_2.1 c _).pow_right 2).smul_right (2 : ℝ))).eq, mul_assoc]
variable (t : KeepKeepData ψ U U' β e e')
include t
theorem submoduleSubsetSpanMem_6 : ∀ a ∈ integralBound U, matrixInProof_8 β *ᵥ a ∈ integralBound U' := integralBoundBound fun a u => matrixIdentity_62 β a ▸ qParamIff (t.iso.1.le ⟨a, u, rfl⟩)
theorem integralBoundEqB : ∀ b ∈ integralBound U', ∃ a ∈ integralBound U, matrixInProof_8 β *ᵥ a = b := (integralBoundLeLinearMap (S := (integralBound U).map (matrixInProof_8 β).mulVecLin)).2 fun b v => by
  obtain ⟨a, u, rfl⟩ := t.iso.1.ge v
  exact ⟨linearMapCompLeft D.n a, qParamIff u, matrixIdentity_62 β a⟩
theorem integralBoundEqMatrix_4 : ∀ b ∈ integralBound U, ∀ a ∈ integralBound U, matrixInProof_8 β *ᵥ ad D.L ℂ b *ᵥ a = ad D'.L ℂ (matrixInProof_8 β *ᵥ b) *ᵥ matrixInProof_8 β *ᵥ a := by
  have k : ∀ b, (∀ a ∈ U, matrixInProof_8 β *ᵥ ad D.L ℂ b *ᵥ linearMapCompLeft D.n a = ad D'.L ℂ (matrixInProof_8 β *ᵥ b) *ᵥ matrixInProof_8 β *ᵥ linearMapCompLeft D.n a) →
      ∀ a ∈ integralBound U, matrixInProof_8 β *ᵥ ad D.L ℂ b *ᵥ a = ad D'.L ℂ (matrixInProof_8 β *ᵥ b) *ᵥ matrixInProof_8 β *ᵥ a := fun b =>
    (integralBoundLeLinearMap (S := ((matrixInProof_8 β).mulVecLin ∘ₗ (ad D.L ℂ b).mulVecLin).eqLocus ((ad D'.L ℂ (matrixInProof_8 β *ᵥ b)).mulVecLin ∘ₗ (matrixInProof_8 β).mulVecLin))).2
  refine fun b v => k b fun a u => ?_
  rw [mulVecDotProductEq b, mulVec_neg, k _ (fun b v => by rw [← algebraMapMapMulVecEq, matrixIdentity_62, matrixIdentity_62, matrixIdentity_62, ← algebraMapMapMulVecEq, (t.iso.2 a u).2 b v]) b v, ← mulVecDotProductEq]
theorem submoduleSupport (hU : D.Sub U) (s : SubringCoeffCondition D.L (integralBound (aevalIdentity_2 D U))) (s' : SubringCoeffCondition D'.L (integralBound (aevalIdentity_2 D' U'))) : matrixInProof_9 D.L D'.L e e' ψ := by
  have f := integralBoundIff_2.1 t.fac.1
  have f' := integralBoundIff_2.1 t.fac.2
  have l : ∀ {D : Dt} {U : CoeffConstantZeroCondition D.n} {a}, a ∈ integralBound U → a ∈ integralBound (aevalIdentity_2 D U) := fun m => integralBoundLeLinearMap.2 (fun a u => qParamIff (uLeAevalIdentity u)) m
  refine ⟨subringTotalDegree f s, subringTotalDegree f' s', t.psi.1, le_antisymm ?_ ?_, fun a => ext_iff_mulVec.2 fun x => ?_⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨a, m, k⟩ := f.gEqInl s x
    exact ⟨matrixInProof_8 β *ᵥ a, (t.psi.2 a m).symm.trans (valuationLtOne_3 t.psi.1 k)⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨b, m, k⟩ := f'.gEqInl s' x
    obtain ⟨a, u, rfl⟩ := integralBoundEqB t b m
    exact ⟨a, (t.psi.2 a u).trans k⟩
  · obtain ⟨a₀, m, k⟩ := f.gEqInl s a
    obtain ⟨x₀, m', k'⟩ := f.gEqInl s x
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← valuationLtOne_3 t.psi.1 k, ← valuationLtOne_3 t.psi.1 k', t.psi.2 _ m, t.psi.2 _ m',
      valuationLtOne_3 t.psi.1 (b := colIdentity D.L a₀ x₀) ((f.hom s (s.sub _ (f.le a)) x).trans (by rw [f.hom s (s.sub _ (l m)), f.eeImpl, k, k'])),
      t.psi.2 _ (integralBoundMembership hU _ m _ m'), colIdentity, integralBoundEqMatrix_4 t _ m _ m']
    exact f'.hom s' (s'.sub _ (l (submoduleSubsetSpanMem_6 t _ m))) _
theorem overSpec (hU : D.Sub U) (s : SubringCoeffCondition D.L (integralBound (aevalIdentity_2 D U))) (s' : SubringCoeffCondition D'.L (integralBound (aevalIdentity_2 D' U'))) (σ : ℂ ≃+* ℂ) (a : e.map σ = e) {T : Set (FlipCondition D'.n ℚ)}
    (hT : Submodule.span ℚ T = Subalgebra.toSubmodule (prodGt D'.L ℚ)) (o : ∀ ω ∈ T, ∀ z ∈ spectrum ℂ (matrixInProof_8 ω), σ z = z) : ψ.map σ = ψ := by
  have f := integralBoundIff_2.1 t.fac.1
  have f' := integralBoundIff_2.1 t.fac.2
  have g' := f'.map σ fun τ _ => integralBoundMembership_2 τ
  have t' : KeepKeepData (ψ.map σ) U U' β e (e'.map σ) := ⟨⟨t.fac.1, integralBoundIff_2.2 g'⟩, t.iso, by rw [← a, ← Matrix.map_mul, t.psi.1],
    mulVecDotProduct σ fun a m => by rw [← matrixIdentity_94 σ, ← colIdentity_2, ← colIdentity_2, ← colIdentity_2, t.psi.2 a (unfoldIfNeg σ.symm a ▸ integralBoundMembership_2 σ.symm m)]⟩
  have q : e'.map σ = e' := by_contra fun d => by
    obtain ⟨x, x1, x2Impl⟩ := f'.ex
    have oneMemPow := g'.supportIdentity s' f' d
    have powBoundInProof_2 : e'.map σ *ᵥ x = 0 := by rw [← x1, mulVec_mulVec, oneMemPow, zero_mulVec]
    refine (gEqInl (U := U') (g := e' + e'.map σ) (fun ω u => ?_) x (x1 ▸ f'.le x)).elim fun b ⟨m, k⟩ => ?_
    swap
    · obtain ⟨b, u, rfl⟩ := integralBoundEqB t b m
      have k' := congrArg (e'.map σ *ᵥ ·) k
      simp only [add_mulVec, mulVec_add, x1, powBoundInProof_2, g'.eeImpl, mulVec_mulVec _ (e'.map σ) e', oneMemPow, zero_mulVec, mulVec_zero, zero_add] at k'
      have z := valuationLtOne_3 t.psi.1 ((inj (submoduleSupport t' hU s s') b ((t'.psi.2 b u).trans k')).trans (mulVec_zero e).symm)
      rw [add_mulVec, add_mulVec, k', powBoundInProof_2, x1, ← t.psi.2 b u, z, mulVec_zero, add_zero, add_zero] at k
      exact x2Impl k.symm
    · replace u : ω ∈ Submodule.span ℚ T := hT.ge u
      induction u using Submodule.span_induction with
      | mem ω u =>
        have c : ω ∈ prodGt D'.L ℚ := hT.le (Submodule.subset_span u)
        obtain ⟨z, z1Impl, z2Impl⟩ := f'.cenImpl s' (ω := matrixInProof_8 ω) (mvPolynomialMemProdGt c) (matrixMemIntegralBound c)
        have powMemAddSubmonoid := o ω u z (iffMinpolyRootSet.2 ⟨x, x2Impl, by rw [← x1, mulVec_mulVec, z1Impl, smul_mulVec]⟩)
        refine ⟨z, ?_⟩
        rw [add_mul, smul_add, z2Impl, ← matrixIdentity_94 σ, ← Matrix.map_mul, z2Impl]
        exact congrArg _ (Matrix.ext fun i j => (map_mul σ _ _).trans (congrArg (· * _) powMemAddSubmonoid))
      | zero => exact ⟨0, by rw [zero_smul, show matrixInProof_8 (0 : FlipCondition D'.n ℚ) = 0 from Matrix.ext fun _ _ => Rat.cast_zero, mul_zero]⟩
      | add a b _ _ p q =>
        obtain ⟨z, p⟩ := p
        obtain ⟨w, q⟩ := q
        exact ⟨z + w, by rw [show matrixInProof_8 (a + b) = matrixInProof_8 a + matrixInProof_8 b from Matrix.ext fun _ _ => Rat.cast_add _ _, mul_add, p, q, add_smul]⟩
      | smul c a _ p =>
        obtain ⟨z, p⟩ := p
        exact ⟨c * z, by rw [show matrixInProof_8 (c • a) = (c : ℂ) • matrixInProof_8 a from Matrix.ext fun _ _ => Rat.cast_mul _ _, mul_smul_comm, p, smul_smul]⟩
  refine ext_iff_mulVec.2 fun b => ?_
  obtain ⟨a, m, k⟩ := f.gEqInl s b
  rw [← valuationLtOne_3 t.psi.1 k, ← valuationLtOne_3 t'.psi.1 k, t.psi.2 a m, t'.psi.2 a m, q]
omit t
theorem maxLeRange (idealSpan_3 : ContinuousFderivCondition) (dimInProof_2 : F.LieValuationPrimesCondition) : RangeAlgebraMapCondition := fun D D' => by
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (Subalgebra.toSubmodule (prodGt D'.L ℚ))
  obtain ⟨F₀, f1, f2, f3Impl⟩ := detIdentity_2 (⋃ ω ∈ T, spectrum ℂ (matrixInProof_8 ω)) (T.finite_toSet.biUnion fun ω _ => finite_spectrum _) fun z m => by
    obtain ⟨ω, u, m⟩ := Set.mem_iUnion₂.1 m
    refine ⟨polynomialEqEval_3 (algebraMapIdentity_94 ω) m, isNonarchimedeanIff (hT.le (Submodule.subset_span u)) m, fun σ => Set.mem_iUnion₂.2 ⟨ω, u, ?_⟩⟩
    obtain ⟨x, d, e⟩ := iffMinpolyRootSet.1 m
    exact iffMinpolyRootSet.2 ⟨σ ∘ x, coeffReverseNe σ d, by rw [← matrixIdentity_94 σ, ← colIdentity_2, e, powIdentity_23]⟩
  have totalDegreeEqElim : ∀ D : Dt, 0 < (isKillingDistinct D.L ℤ).det.natAbs := fun D => Int.natAbs_pos.2 fun z => detNeZero (R := ℚ) D.mem (by
    rw [show isKillingDistinct D.L ℚ = (isKillingDistinct D.L ℤ).map (Int.cast : ℤ → ℚ) from Matrix.ext fun i j => by simp [isKillingDistinct], ← Int.cast_det, z, Int.cast_zero])
  refine ⟨(4 * D.n).factorial * ((isKillingDistinct D.L ℤ).det.natAbs * (isKillingDistinct D'.L ℤ).det.natAbs), F₀, f1, f2,
    fun y y' U U' β e e' ψ N N' h h' t d d' => ?_⟩
  have s := integralBoundAevalIdentity dimInProof_2 h
  have s' := integralBoundAevalIdentity dimInProof_2 h'
  have p := submoduleSupport t h.1.2.1 s s'
  refine ⟨p, fun σ a b => overSpec t h.1.2.1 s s' σ b hT fun ω u z m => a z (f3Impl (Set.mem_iUnion₂.2 ⟨ω, u, m⟩)), fun T R sl =>
    ⟨mul_pos (Nat.factorial_pos _) (mul_pos (totalDegreeEqElim D) (totalDegreeEqElim D')), ?_, ?_⟩⟩
  · obtain ⟨-, ⟨q, q', q0, q1Impl, -, -, k⟩, -⟩ := idealSpan_3 _ _ _ _ ℂ T R e e e (detNeZero D.mem) (detNeZero D.mem) (matrixInProof_435 p.1) sl
    exact eqCommMulVecSmul (matrixInProof_435 p.1) (integralBoundIff_2.1 t.fac.1) s d k (mul_dvd_mul (Nat.dvd_factorial q0 q1Impl) (dvd_mul_right _ _))
  · obtain ⟨-, ⟨q, q', q0, q1Impl, -, -, k⟩, -⟩ := idealSpan_3 _ _ _ _ ℂ T R e e' ψ (detNeZero D.mem) (detNeZero D'.mem) p sl
    exact eqCommMulVecSmul p (integralBoundIff_2.1 t.fac.2) s' d' k (mul_dvd_mul (Nat.dvd_factorial q0 q1Impl) (dvd_mul_left _ _))
end PureShimura.AdicIndexBounds.matrixPowerSeries
