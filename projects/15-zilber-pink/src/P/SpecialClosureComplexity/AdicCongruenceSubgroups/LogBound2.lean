import P.SpecialClosureComplexity.AdicCongruenceSubgroups.InvZpowDec
import P.PureShimuraVarieties.HermitianSymmetricDomains.SubringSubtype

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.ToValInvZpowTheory
open Matrix Finset DivisorsPrimePowOneMemDivisorsTheory ProdFilterNotMulProdFilterMemPrimeTheory IndexIInfLeIndexIInfNeZeroTheory PureShimura.L NumberField
open E (snocLast)
open InvariantKernel (matrixInProof_8)
open W (aevalIff_2)
section
variable {D D₁ : Dt} {F : snocLast} {ε : FlipCondition D.n ℂ} {q : ℕ} (b : Bc D D₁ F ε q) {A : subalgebraInProof_2 D₁.n}
theorem mulIdentity_707 {A₀ : FlipCondition D.n ℂ} (h : b.J' * matrixInProof_8 A.1 = A₀ * b.J') {l : PrImpl} (v : valuationSubringInProof l) (σ : ℂ ≃+* ℂ) :
    b.J'.map σ * (existsCastSubmatrix l A).1.map v.κ = A₀.map σ * b.J'.map σ := by
  rw [← Matrix.map_mul, ← h, Matrix.map_mul, matrixIdentity_80]
  exact congrArg _ (ext fun _ _ => map_ratCast v.κ _)
theorem lamInProof_35 {k : GL (Fin D.n) ℂ} (h : b.mvPolynomialInProof_6 A k.1) : b.J' * matrixInProof_8 A⁻¹.1 = k⁻¹.1 * b.J' :=
  equivPerm (X := GeneralLinearGroup.map (Rat.castHom ℂ) A) h.2
theorem oneIdentity_15 {n : ℕ} (A : FlipCondition n ℂ) (σ : ℂ ≃+* ℂ) : (A - 1).map σ = A.map σ - 1 := by
  rw [Matrix.map_sub _ (map_sub σ), Matrix.map_one _ (map_zero σ) (map_one σ)]
theorem boundedDegree_13 (pl : MatrixSubalgebraCondition) {k : GL (Fin D.n) ℂ} (h : b.mvPolynomialInProof_6 A k.1) {l : PrImpl} (v : valuationSubringInProof l) {r R : ℝ} (tendstoGtAtTop : 0 ≤ r)
    (a : ∀ σ : ℂ ≃+* ℂ, matrixInProof_25 v.toVal r ((k.1 - 1).map σ) ∧ matrixInProof_25 v.toVal r ((k⁻¹.1 - 1).map σ))
    (e : (v.ν q)⁻¹ * (r * (v.ν q)⁻¹) ≤ R) (R1Impl : 1 ≤ R) : Bd (subIffIdeal l) R (existsCastSubmatrix l A) :=
  xLePow ⟨aevalIdentity_5 b pl v tendstoGtAtTop fun σ => ⟨_, mulIdentity_707 b h.2 v σ, oneIdentity_15 _ σ ▸ (a σ).1⟩,
    aevalIdentity_5 b pl v tendstoGtAtTop fun σ => ⟨_, mulIdentity_707 b (lamInProof_35 b h) v σ, oneIdentity_15 _ σ ▸ (a σ).2⟩⟩ (max_le e R1Impl)
theorem xIdentity_30 (rankOfIsUnitIsUnit : SubsemiringDepAevalIffCondition) (e : ε ∈ cenImpl D.L ℂ) {k : GL (Fin D.n) ℂ} (g : k ∈ G D.L ℂ) (h : b.mvPolynomialInProof_6 A k.1) {𝔱 : CoeffConstantZeroCondition D.n} {x : MatrixMvPolynomialCondition D.n ℝ}
    (a : D.IntegralIdentityLogCondition 𝔱 x) (f : ∀ s ∈ integralBound 𝔱, k.1 *ᵥ s = s) : A ∈ Q D₁ ∧ aevalIff_2 A.1 (aevalIff_2 (idealEqTop ℚ b.ι) x) = aevalIff_2 (idealEqTop ℚ b.ι) x := by
  have : aevalIff_2 A.1 (aevalIff_2 (idealEqTop ℚ b.ι) x) = aevalIff_2 (idealEqTop ℚ b.ι) x := by
    change matrixInProof_4 _ *ᵥ matrixInProof_4 _ *ᵥ _ = matrixInProof_4 _ *ᵥ _
    rw [mulVec_mulVec, ← mulIdentity_4]
    refine AdelicGaloisAction.hMulEqZero_9.submoduleInProof_344 (fun s m => ?_) x a.2.2
    have := aEqB_22 b (A := A.1 * idealEqTop ℚ b.ι * replicateCol Unit s) (B := idealEqTop ℚ b.ι * replicateCol Unit s) (by
      rw [ofRealIdentity_7, ofRealIdentity_7, ofRealIdentity_7, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.2, Matrix.mul_assoc k.1, matrixIdentity_672,
        ← iffSubmoduleMemBot.1 g.2 ε e, Matrix.mul_assoc]
      exact congrArg _ (ext fun i _ => congrFun (f (fun i => (s i : ℂ)) (Submodule.subset_span ⟨s, m, funext fun _ =>
        Complex.ofReal_ratCast _⟩)) i))
    rw [matrixIdentity_8, matrixIdentity_8]
    exact congrArg isAdicCompleteIdeal (funext fun i => congrFun₂ this i ())
  exact ⟨((rankOfIsUnitIsUnit D₁).1 A h.1).2.2 ⟨_, b.toAffinePoint.2.2.1.2.2.2.1 x a.1, this.symm ▸ b.toAffinePoint.2.2.1.2.2.2.1 x a.1⟩, this⟩
end
theorem mulIdentity_218 {n : ℕ} {L : LieLattice n} {K : Type} [Field K] {k : GL (Fin n) K} (g : k ∈ G L K) {a : MatrixMvPolynomialCondition n K} (h : k.1 *ᵥ a = a) :
    k.1 * ad L K a = ad L K a * k.1 := by
  have : MvPolynomialIsHomogeneousCondition L k.1 := g.1.1
  rw [this a, h]
theorem algebraMapIdentity_2 {n : ℕ} {L : LieLattice n} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : MatrixMvPolynomialCondition n R) :
    ad L S (f ∘ x) = (ad L R x).map f := ext fun i j => by simp [ad, Matrix.sum_apply]
theorem mapMatrixIdentity {n : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : FlipCondition n R) (x : MatrixMvPolynomialCondition n R) :
    A.map f *ᵥ (f ∘ x) = f ∘ (A *ᵥ x) := funext fun i => (f.map_mulVec A x i).symm
theorem sumEqCommute {l : PrImpl} (v : valuationSubringInProof l) (N : ℕ) : v.ν N = ‖(N : ℚ_[l])‖ := by rw [← v.nm, map_natCast v.κ]
theorem mulBoundInProof_85 {x y m a : ℝ} (m0 : 0 < m) (a0 : 0 < a) (h : x ≤ 1) (k : m ≤ y * a) : x / y ≤ m⁻¹ * a := by
  have y0Impl : 0 < y := (mul_pos_iff_of_pos_right a0).1 (m0.trans_le k)
  rw [div_le_iff₀ y0Impl, mul_assoc, le_inv_mul_iff₀ m0, mul_comm a]
  exact (mul_le_of_le_one_right m0.le h).trans k

set_option maxHeartbeats 800000 in
theorem logBound_4 (cls : SubringNumberFieldCondition) (ex : PtsMatrixCondition) (rankOfIsUnitIsUnit : SubsemiringDepAevalIffCondition) (pl : MatrixSubalgebraCondition) : logBound_19 := by
  intro c₁
  obtain ⟨cc, cls⟩ := cls (c₁ * c₁)
  refine ⟨(6 + 1 + 1) * cc + c₁ + 5, fun D D' D₁ i c q q₁ s τ b qq hn hF sp => ?_⟩
  have q0 := b.toAffinePoint.2.1
  have hAevalIdentity_11 := s.detBound.1.fa.2.2.1
  have ex := (ex _ _ _ _ _ b hAevalIdentity_11).2.1
  have cm := TendstoImplicitFunctionOfProdTheory.lieInProof_20 s.rtImpl.1.pt.2.2 s.fl.1
  obtain ⟨_, idealInProof_5, matrixIdentityToLieHom⟩ := s.fl.2.2.2.2.2.2
  obtain ⟨submoduleInProof_71, hh⟩ := tor pl s.rtImpl.1 qq q0 τ.evalEqSuccAbove.mem.1 τ.evalEqSuccAbove.ty.cardIdentityEqZero.1
  obtain ⟨mvPolynomialInProof_10, hx⟩ := tor pl s.rtImpl.1 qq q0 τ.evalEqSuccAbove.mem.2.1 τ.evalEqSuccAbove.ty.cardIdentityEqZero.2.1
  obtain ⟨u1, primrecGtUnpair, wittVector, u4⟩ := s.un
  obtain ⟨w1Impl, -, w2Impl, -, submoduleExpSym, submoduleInProof_20, hValuationEqMax, -⟩ := s.detBound.1.ww
  have u0 := left_ne_zero_of_mul_eq_one primrecGtUnpair
  obtain ⟨co, f1, ⟨k₁, g1, e1, e1'⟩, i1Impl, n1⟩ := hh _ u0
  obtain ⟨δ, hPoly⟩ := ex k₁ g1 (e1 ▸ i1Impl.2 _ s.fl.1 s.fl.2.1 ((le_sup_left : s.L ≤ _) u1) primrecGtUnpair)
  obtain ⟨w, torZMod⟩ := ex _ w1Impl fun x y => have := s.fl.1.1; TendstoImplicitFunctionOfProdTheory.zMemF fun σ a =>
    congrFun₂ (hValuationEqMax σ (ext fun x y => a _ (s.fl.2.2.1 x y).2)) x y
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (i.p ^ q₁.factorization i.p * i.p' ^ q₁.factorization i.p') ^ 3 := ⟨_, rfl⟩
  obtain ⟨-, -, -, pp, hMulEqSubEqZero, -, natDegreeEqEval, -⟩ := s.hy
  have LatticeSubmoduleCondition : 0 < Q := hQ ▸ pow_pos (mul_pos (pow_pos pp.pos _) (pow_pos hMulEqSubEqZero.pos _)) 3
  obtain ⟨π, m, endRatFunc, m0, hm, -, isUnitInProof_122, hClsIntermediateField⟩ := cls (s.L ⊔ i.F) Q τ.𝓛 τ.a τ.v ((IntermediateField.finrank_sup_le _ _).trans
    (Nat.mul_le_mul (by
      have := s.rtImpl.1.pt.2.2.1
      have := s.rtImpl.2.1.pt.2.2.1
      exact (IntermediateField.finrank_le_of_le_right le_sup_left).trans (s.rtImpl.2.2.trans (by omega))) hF)) LatticeSubmoduleCondition fun l matrixIdentity_5 h =>
    (τ.pl l matrixIdentity_5).1 (((Nat.Prime.dvd_mul l.2).1 (l.2.dvd_of_dvd_pow (hQ ▸ h))).elim
      (fun h => (l.2.dvd_of_dvd_pow h).mul_right _) fun h => (l.2.dvd_of_dvd_pow h).mul_left _)
  have mp : ∀ l : PrImpl, 0 < (τ.v l).ν m := fun l => (τ.v l).ν.pos (Nat.cast_ne_zero.2 m0.ne')
  have lp : ∀ (l : PrImpl) k, (1 : ℝ) ≤ l.1 ^ k := fun l k => one_le_pow₀ (expLeY l).le
  have hMulIdentity_63 : ∀ l σ, ¬ (l ∈ τ.𝓛 ∧ ∃ ρ, (τ.v l).commuteInProof ρ ∧ ValuationAlgebraMapCondition (s.L ⊔ i.F) σ ρ) → (τ.v l).ν m ≤ (τ.v l).ν (σ π) * 1 := fun l σ h =>
    pow_zero (l.1 : ℝ) ▸ (hClsIntermediateField l σ 0 (Or.inr ⟨rfl, h⟩)).1
  have hAddEqMul_4 : ∀ l (σ : ℂ ≃+* ℂ), (τ.v l).ν (σ π) ≤ 1 ∧ (τ.v l).ν m ≤ (τ.v l).ν (σ π) * l.1 ^ τ.a l := fun l σ => by
    by_cases h : l ∈ τ.𝓛 ∧ ∃ ρ, (τ.v l).commuteInProof ρ ∧ ValuationAlgebraMapCondition (s.L ⊔ i.F) σ ρ
    · have := hClsIntermediateField l σ _ (Or.inl ⟨rfl, h⟩)
      exact ⟨(le_mul_of_one_le_right ((τ.v l).ν.nonneg _) (lp l _)).trans this.2, this.1⟩
    · exact ⟨by simpa using (hClsIntermediateField l σ 0 (Or.inr ⟨rfl, h⟩)).2, (hMulIdentity_63 l σ h).trans
        (mul_le_mul_of_nonneg_left (lp l _) ((τ.v l).ν.nonneg _))⟩
  have hAlgebraMapNeZero_2 : π ≠ 0 := fun h => (mp ⟨2, Nat.prime_two⟩).not_ge (by simpa [h] using (hAddEqMul_4 ⟨2, Nat.prime_two⟩ (.refl ℂ)).2)
  have naturalInProof_46 : π / star π ≠ 0 := div_ne_zero hAlgebraMapNeZero_2 (star_ne_zero.2 hAlgebraMapNeZero_2)
  obtain ⟨ofRealIdentity, f2, ⟨k₂, g2, e2, e2'⟩, i2Impl, -⟩ := hx _ naturalInProof_46
  obtain ⟨t, unitsEqMul⟩ := ex k₂ g2 (e2 ▸ i2Impl.2 _ s.fl.1 s.fl.2.1 (div_mem endRatFunc (cm.2.2 starRingAut π endRatFunc).1) (by
    rw [star_div₀, star_star, div_mul_div_cancel₀ (star_ne_zero.2 hAlgebraMapNeZero_2), div_self hAlgebraMapNeZero_2]))
  have casesZero : ∀ (l : PrImpl) (σ : ℂ ≃+* ℂ) ζ r, ζ ≠ 0 → 0 ≤ r → (∀ k : ℤ, |k| ≤ (2 : ℕ) → (τ.v l).ν (σ ζ ^ k - 1) ≤ r) →
      matrixInProof_25 (τ.v l).toVal (r * ((τ.v l).ν q₁)⁻¹) ((mvPolynomialInProof_10 ζ - 1).map σ) ∧ matrixInProof_25 (τ.v l).toVal (r * ((τ.v l).ν q₁)⁻¹) ((mvPolynomialInProof_10 ζ⁻¹ - 1).map σ) :=
    fun l σ ζ r z tendstoGtAtTop h => ⟨(hx ζ z).2.2.2.2 _ σ r tendstoGtAtTop h, (hx _ (inv_ne_zero z)).2.2.2.2 _ σ r tendstoGtAtTop fun k a => by
      rw [map_inv₀, _root_.inv_zpow']; exact h _ (by rwa [abs_neg])⟩
  have hMinGt_3 : ∀ (l : PrImpl) (σ : ℂ ≃+* ℂ) a, 1 ≤ a → (τ.v l).ν m ≤ (τ.v l).ν (σ π) * a → (τ.v l).ν m ≤ (τ.v l).ν (σ (star π)) * a →
      ∀ k : ℤ, |k| ≤ (2 : ℕ) → (τ.v l).ν (σ (π / star π) ^ k - 1) ≤ (((τ.v l).ν m)⁻¹ * a) ^ 2 := fun l σ a a1 h h' k =>
    powBoundInProof_509 _ (one_le_mul_of_one_le_of_one_le (logBound_2 _ pl m0) a1) (by
      rw [map_div₀, map_div₀]; exact mulBoundInProof_85 (mp l) (one_pos.trans_le a1) (hAddEqMul_4 l σ).1 h') (by
      rw [map_div₀, inv_div, map_div₀]; exact mulBoundInProof_85 (mp l) (one_pos.trans_le a1) (hAddEqMul_4 l (starRingAut.trans σ)).1 h)
  have fin : ∀ (l : PrImpl) (a : ℝ), 1 ≤ a → let R := ‖((q₁ * m : ℕ) : ℚ_[l]) ^ ((6 + 1 + 1) * cc + c₁ + 5)‖⁻¹ * a ^ 2
      ((τ.v l).ν q₁)⁻¹ * ((((τ.v l).ν m)⁻¹ * a) ^ 2 * ((τ.v l).ν q₁)⁻¹ * ((τ.v l).ν q₁)⁻¹) ≤ R ∧ 1 ≤ R := fun l a a1 => by
    have b1Impl := logBound_2 (τ.v l).toVal pl q0
    have b2Impl := logBound_2 (τ.v l).toVal pl m0
    have b3Impl := one_le_mul_of_one_le_of_one_le b1Impl b2Impl
    rw [norm_pow, ← inv_pow, ← sumEqCommute (τ.v l), Nat.cast_mul, map_mul, mul_inv]
    generalize ((τ.v l).ν q₁)⁻¹ = x at *
    generalize ((τ.v l).ν m)⁻¹ = y at *
    refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b3Impl (by omega : 3 ≤ _)) (sq_nonneg a)),
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ b3Impl) (one_le_pow₀ a1)⟩
    exact (le_mul_of_one_le_right (by positivity) b2Impl).trans_eq (by ring)
  have totalDegreeIffEval : ∀ (A : subalgebraInProof_2 D₁.n) (k : GL (Fin D.n) ℂ), b.mvPolynomialInProof_6 A k.1 → (∀ (v : Val ℂ) (σ : ℂ ≃+* ℂ), matrixInProof_25 v ((v.ν q₁)⁻¹ ^ (c + 1)) ((k.1 - 1).map σ) ∧
      matrixInProof_25 v ((v.ν q₁)⁻¹ ^ (c + 1)) ((k⁻¹.1 - 1).map σ)) → SubgroupZModCondition.MvPolynomialIsHomogeneousCondition_2 (q₁ ^ ((6 + 1 + 1) * cc + c₁ + 5)) A.1 := fun A k h a =>
    ((rankOfIsUnitIsUnit D₁).2.1 _ A (pow_pos q0 _)).1.1 fun l => by
      have b1Impl := logBound_2 (τ.v l).toVal pl q0
      rw [Nat.cast_pow, norm_pow, ← inv_pow, ← sumEqCommute (τ.v l)]
      exact boundedDegree_13 b pl h (τ.v l) (by positivity) (a _) (by
        rw [← pow_succ, ← pow_succ']; exact pow_le_pow_right₀ b1Impl (by omega)) (one_le_pow₀ b1Impl)
  have commuteGtMul : ∀ (A : subalgebraInProof_2 D₁.n) (k : GL (Fin D.n) ℂ), k ∈ G D.L ℂ → b.mvPolynomialInProof_6 A k.1 → k.1 *ᵥ τ.x = τ.x → A.1 * t.1 = t.1 * A.1 :=
    fun A k g h f => aEqB_22 b (by
      rw [ofRealIdentity_7, ofRealIdentity_7, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.2, unitsEqMul.2, Matrix.mul_assoc, Matrix.mul_assoc, h.2, unitsEqMul.2,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, e2, unfoldEndEq τ.evalEqSuccAbove.ty.cardIdentityEqZero.2.1 ofRealIdentity (mulIdentity_218 g f)])
  have hXIdentityIdentity := xIdentity_30 b rankOfIsUnitIsUnit hAevalIdentity_11 g1 hPoly s.rtImpl.1.pt.1 (e1 ▸ f1)
  have hPowEqMapPow := xIdentity_30 b rankOfIsUnitIsUnit hAevalIdentity_11 w1Impl torZMod s.rtImpl.1.pt.1 fun a m => (w2Impl a m).1
  refine ⟨δ, w, t, _, m, ?_, torZMod, hPoly, e1 ▸ co, m0, hm.trans ((derivIdealSheafIterate_pow_le (a := 6 + 1 + 1) ?_ _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))), ?_, ⟨(xIdentity_30 b rankOfIsUnitIsUnit hAevalIdentity_11 g2 unitsEqMul s.rtImpl.1.pt.1 (e2 ▸ f2)).1, iffSubmoduleMemBot.2 ?_⟩, fun l => ?_⟩
  · rintro rfl
    have k := congrArg (· * b.J) hPoly.2
    simp only [Units.val_one, matrixEqOne_20, Matrix.mul_one, Matrix.mul_assoc, b.jjImpl.1, ← iffSubmoduleMemBot.1 g1.2 _ hAevalIdentity_11] at k
    refine τ.evalEqSuccAbove.ty.mem.2.2.2.2.1 (xEqZero_2 D.mem ?_)
    rw [← τ.evalEqSuccAbove.ty.mem.1, ← s.detBound.1.fa.2.1, ← mulVec_mulVec, τ.evalEqSuccAbove.ty.mem.1, valueEqZero_120 hAevalIdentity_11]
    refine aEqB_13 τ.evalEqSuccAbove.ty.cardIdentityEqZero.1 fun j a y m => ?_
    have := congrArg (· *ᵥ y) k
    simp only [← mulVec_mulVec, e1, co j y m, mulVec_smul] at this
    rw [← mulVec_mulVec, addLeN.1 m, mulVec_smul, zero_mulVec, smul_eq_zero, Int.cast_eq_zero, or_iff_not_imp_left]
    refine fun j0Impl => (smul_eq_zero.1 (show (s.u ^ j - 1) • s.ε *ᵥ y = 0 by rw [sub_smul, one_smul, ← this, sub_self])).resolve_left
      (sub_ne_zero.2 fun e => u4 j.natAbs (Int.natAbs_pos.2 j0Impl) (by have := abs_le.1 a; omega) ?_)
    rcases j.natAbs_eq with h | h <;> rw [h] at e
    · rwa [zpow_natCast] at e
    · rwa [_root_.zpow_neg, inv_eq_one, zpow_natCast] at e
  · rw [add_assoc]
    refine addLePow_3 (by omega) ?_ (by have := Nat.le_of_dvd q0 qq; rw [pow_one]; omega)
    rw [hQ]
    exact derivIdealSheafIterate_pow_le (a := 2) (sq (q₁ + 2) ▸ Nat.mul_le_mul ((Nat.ordProj_le _ q0.ne').trans (by omega))
      ((Nat.ordProj_le _ q0.ne').trans (by omega))) 3
  · have ub : ∀ (v : Val ℂ) (σ : ℂ ≃+* ℂ), v.ν (σ s.u) ≤ (v.ν q₁)⁻¹ := fun v σ => mapIsIntegralIntMapMulLe v pl q0 σ (by
      obtain ⟨k, rfl⟩ := qq
      rw [Nat.cast_mul, mul_right_comm]; exact wittVector.mul (isIntegral_natCast k))
    have wbImpl : ∀ (v : Val ℂ) (σ : ℂ ≃+* ℂ) (A : FlipCondition D.n ℂ), MatrixCastCondition q A → matrixInProof_25 v ((v.ν q₁)⁻¹ ^ (c + 1)) ((A - 1).map σ) := fun v σ A h => by
      rw [oneIdentity_15, sub_eq_add_neg]
      exact matrixInProof_185 ((matrixInProof_180 v pl q0 σ (xMemZmultiples h qq)).add (matrixInProof_212 (matrixInProof_185 matrixMatrix_2 (logBound_2 v pl q0))))
        (le_self_pow₀ (logBound_2 v pl q0) (by omega))
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    · refine ⟨hXIdentityIdentity.1, totalDegreeIffEval _ _ hPoly fun v σ => ?_, hXIdentityIdentity.2⟩
      have p := pow_nonneg (inv_nonneg.2 (v.ν.nonneg q₁)) c
      have lamGt : v.ν (σ s.u)⁻¹ ≤ (v.ν q₁)⁻¹ := by rw [← map_inv₀ σ, ← eq_inv_of_mul_eq_one_right primrecGtUnpair]; exact ub v (starRingAut.trans σ)
      rw [e1, e1', pow_succ]
      exact ⟨n1 v σ _ p fun k => powBoundInProof_509 v (logBound_2 v pl q0) (ub v σ) lamGt, (hh _ (inv_ne_zero u0)).2.2.2.2 v σ _ p fun k =>
        powBoundInProof_509 v (logBound_2 v pl q0) (map_inv₀ σ s.u ▸ lamGt) (by rw [map_inv₀ σ, inv_inv]; exact ub v σ)⟩
    · exact ⟨hPowEqMapPow.1, totalDegreeIffEval _ _ torZMod fun v σ => ⟨wbImpl v σ _ submoduleExpSym, wbImpl v σ _ submoduleInProof_20⟩, hPowEqMapPow.2⟩
  · rintro _ (rfl | rfl)
    exacts [commuteGtMul _ _ g1 hPoly (e1 ▸ f1 _ τ.evalEqSuccAbove.mem.2.1), commuteGtMul _ _ w1Impl torZMod (w2Impl _ τ.evalEqSuccAbove.mem.2.1).1]
  have tb : ∀ r R, 0 ≤ r → (∀ (σ : ℂ ≃+* ℂ) (k : ℤ), |k| ≤ (2 : ℕ) → (τ.v l).ν (σ (π / star π) ^ k - 1) ≤ r) →
      ((τ.v l).ν q₁)⁻¹ * (r * ((τ.v l).ν q₁)⁻¹ * ((τ.v l).ν q₁)⁻¹) ≤ R ∧ 1 ≤ R → Bd (subIffIdeal l) R (existsCastSubmatrix l t) := fun r R tendstoGtAtTop h k =>
    boundedDegree_13 b pl unitsEqMul (τ.v l) (mul_nonneg tendstoGtAtTop (inv_nonneg.2 ((τ.v l).ν.nonneg _))) (fun σ => e2 ▸ e2' ▸ casesZero l σ _ r naturalInProof_46 tendstoGtAtTop (h σ)) k.1 k.2
  refine ⟨fun h => ?_, fun h => by
    simpa only [one_pow, mul_one] using tb _ _ (sq_nonneg _) (fun σ => hMinGt_3 l σ 1 le_rfl (hMulIdentity_63 l σ fun k => h k.1)
      (hMulIdentity_63 l (starRingAut.trans σ) fun k => h k.1)) (fin l 1 le_rfl), fun matrixIdentity_5 => ⟨pow_mul' (l.1 : ℝ) 2 _ ▸ tb _ _ (sq_nonneg _)
        (fun σ => hMinGt_3 l σ _ (lp l _) (hAddEqMul_4 l σ).2 (hAddEqMul_4 l (starRingAut.trans σ)).2) (fin l _ (lp l _)), fun β t₀ d prodEqZero => ?_⟩⟩
  · have b0Impl := (τ.v l).ν.pos (Nat.cast_ne_zero.2 q0.ne')
    have b1Impl : (τ.v l).ν q₁ ^ 3 < 1 := pow_lt_one₀ b0Impl.le (by
      rw [sumEqCommute, idealEqLog l q0]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (expLeY l) (l.2.factorization_pos_of_dvd q0.ne' (h.trans (natDegreeEqEval.trans qq))).ne')) three_ne_zero
    have b2Impl : ∀ σ : ℂ ≃+* ℂ, (τ.v l).ν (σ π - 1) ≤ (τ.v l).ν q₁ ^ 3 := fun σ => by
      have := (pl 2).2.1 (τ.v l).toVal _ (map_isIntegral_int σ isUnitInProof_122)
      rw [map_div₀, map_div₀, map_natCast, map_sub, map_one, div_le_one ((τ.v l).ν.pos (Nat.cast_ne_zero.2 LatticeSubmoduleCondition.ne'))] at this
      refine this.trans ?_
      rw [sumEqCommute, sumEqCommute, idealEqLog l q0, idealEqLog l LatticeSubmoduleCondition, inv_pow, ← pow_mul]
      refine inv_anti₀ (one_pos.trans_le (lp l _)) (pow_le_pow_right₀ (expLeY l).le ((l.2.pow_dvd_iff_le_factorization LatticeSubmoduleCondition.ne').1 ?_))
      rw [hQ, pow_mul]
      refine pow_dvd_pow_of_dvd ?_ 3
      rcases (Nat.Prime.dvd_mul l.2).1 h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq l.2 pp).1 h]; exact dvd_mul_right _ _
      · rw [(Nat.prime_dvd_prime_iff_eq l.2 hMulEqSubEqZero).1 h]; exact dvd_mul_left _ _
    have b3Impl : ∀ σ σ' : ℂ ≃+* ℂ, (τ.v l).ν (σ π / σ' π - 1) ≤ (τ.v l).ν q₁ ^ 3 := fun σ σ' => by
      have k := (τ.v l).sumLeMul (σ' π) (-(σ' π - 1))
      rw [(τ.v l).ν.map_neg, neg_sub, add_sub_cancel, map_one] at k
      replace k := (le_max_iff.1 k).resolve_right ((b2Impl σ').trans_lt b1Impl).not_ge
      rw [div_sub_one ((map_ne_zero σ').2 hAlgebraMapNeZero_2), map_div₀, show σ π - σ' π = σ π - 1 + -(σ' π - 1) by ring]
      exact (div_le_self ((τ.v l).ν.nonneg _) k).trans (((τ.v l).sumLeMul _ _).trans
        (max_le (b2Impl σ) (((τ.v l).ν.map_neg _).trans_le (b2Impl σ'))))
    exact tb _ _ (by positivity) (fun σ k _ => powLeR_3 _ b1Impl.le (by rw [map_div₀]; exact b3Impl σ (starRingAut.trans σ)) (by
      rw [map_div₀, inv_div]; exact b3Impl (starRingAut.trans σ) σ) k) ⟨by field_simp; rfl, le_rfl⟩
  have key : ∀ σ : ℂ ≃+* ℂ, ∃ (ρ : ℂ ≃+* ℂ) (ζ : ℂ), ζ ≠ 0 ∧ b.J'.map σ * (matrixValuationSubring (τ.v l) (d.t₀⁻¹ * existsCastSubmatrix l t)).1 = (mvPolynomialInProof_10 ζ).map ρ * b.J'.map σ ∧
      ∀ k : ℤ, |k| ≤ (2 : ℕ) → (τ.v l).ν (ρ ζ ^ k - 1) ≤ (((τ.v l).ν m)⁻¹ * 1) ^ 2 := fun σ => by
    have hMulEqMulIdentity : ∀ σ : ℂ ≃+* ℂ, b.J'.map σ * (matrixValuationSubring (τ.v l) (existsCastSubmatrix l t)).1 = k₂.1.map σ * b.J'.map σ := mulIdentity_707 b unitsEqMul.2 (τ.v l)
    rw [map_mul, map_inv, Units.val_mul, ← Matrix.mul_assoc]
    by_cases h : ∃ ρ, (τ.v l).commuteInProof ρ ∧ ValuationAlgebraMapCondition i.F σ ρ
    · obtain ⟨ρ, supportEqUpdate, elimMono⟩ := h
      have analyticAtInProof : (l.1 : ℂ) ^ τ.a l ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 l.2.ne_zero)
      obtain ⟨cl, -, ⟨k₃, -, e3Impl, e3'⟩, -⟩ := hx _ analyticAtInProof
      have powerSeries : b.J' * (matrixValuationSubring (τ.v l) d.t₀).1 = k₃.1 * b.J' := valuationBound fun j => by
        have := iccISupSubtypeEq d.ty.1.cardIdentityEqZero.2.1
          (f := (b.J' * d.t₀.1.map (τ.v l).κ).mulVecLin.toAddMonoidHom.comp ((τ.v l).κ.toAddMonoidHom.compLeft _))
          (g := (k₃.1 * b.J').mulVecLin.toAddMonoidHom.comp ((τ.v l).κ.toAddMonoidHom.compLeft _)) (fun i _ y m => by
            change _ *ᵥ ((τ.v l).κ ∘ y) = _ *ᵥ ((τ.v l).κ ∘ y)
            rw [← mulVec_mulVec, ← mulVec_mulVec, e3Impl, cl i _ (addLeN.2 (by
              rw [← prodEqZero.on.2.2.2, mulVec_mulVec, ← mulIdentity_411 b hAevalIdentity_11, ← mulVec_mulVec, algebraMapIdentity_2, mapMatrixIdentity, addLeN.1 m, ← mulVec_smul]
              exact congrArg _ (funext fun _ => by simp))), mapMatrixIdentity, d.tt.2.2 i y m, ← mulVec_smul]
            exact congrArg _ (funext fun _ => by simp [_root_.zpow_mul])) (Pi.single j 1)
        rwa [show (Pi.single j 1 : _ → ℂ) = (τ.v l).κ ∘ Pi.single j 1 from funext fun k => by
          simp [Pi.single_apply, apply_ite (τ.v l).κ]]
      have z0 := mul_ne_zero (inv_ne_zero analyticAtInProof) naturalInProof_46
      have o := hMulIdentity_63 l starRingAut fun ⟨_, ρ, supportEqUpdate, elimMono⟩ => by
        obtain ⟨a, ha, a0⟩ := s.rtImpl.1.pt.2.2.2.1
        exact a0 (Complex.conj_eq_iff_im.1 ((elimMono a ((le_sup_left : s.L ≤ _) ha)).trans (sp l matrixIdentity_5 ρ supportEqUpdate (fun z hz =>
          (elimMono z ((le_sup_right : i.F ≤ _) hz)).symm.trans (s.fl.1.2 z hz ρ).2) a ha)))
      have o' := hClsIntermediateField l (.refl ℂ) _ (Or.inl ⟨rfl, matrixIdentity_5, .refl ℂ, fun _ => rfl, fun _ _ => rfl⟩)
      have e : (τ.v l).ν (((l.1 : ℂ) ^ τ.a l)⁻¹ * (π / star π)) = (τ.v l).ν π * l.1 ^ τ.a l / (τ.v l).ν (star π) := by
        rw [map_mul, map_inv₀, map_pow, map_div₀, sumEqCommute, Padic.norm_p, inv_pow, inv_inv]; ring
      refine ⟨ρ, _, z0, ?_, fun k => powBoundInProof_509 _ (by simpa using logBound_2 _ pl m0) (by
        rw [(τ.v l).iso ρ supportEqUpdate, e]; exact mulBoundInProof_85 (mp l) one_pos o'.2 o) (by
        rw [map_inv₀, (τ.v l).iso ρ supportEqUpdate, e, inv_div]; exact mulBoundInProof_85 (mp l) one_pos (hAddEqMul_4 l starRingAut).1 (o'.1.trans_eq (mul_one _).symm))⟩
      rw [show b.J'.map σ = b.J'.map ρ from ext fun x y => elimMono _ (b.rat.2.1 x y), show (matrixValuationSubring (τ.v l) d.t₀)⁻¹.1 =
        (matrixValuationSubring (τ.v l) d.t₀)⁻¹.1.map ρ from ext fun _ _ => (supportEqUpdate _).symm, ← Matrix.map_mul, equivPerm powerSeries, Matrix.map_mul, Matrix.mul_assoc, hMulEqMulIdentity,
        ← Matrix.mul_assoc, ← Matrix.map_mul, e2, e3', addIdentity_11 τ.evalEqSuccAbove.ty.cardIdentityEqZero.2.1 (coeffEqConstantCoeff_3 (hx _ (inv_ne_zero analyticAtInProof)).1 ofRealIdentity) (hx _ z0).1]
    · have k : (1 - d.e₁) * d.t₀.1 = 1 - d.e₁ := by
        rw [unfoldEndEq d.ty.1.cardIdentityEqZero.2.1 d.tt.2.2 (by rw [sub_mul, mul_sub, d.cut.1, one_mul, mul_one])]
        refine valuationBound fun j => ?_
        rw [← mulVec_mulVec, d.tt.2.2 0 _ (addLeN.2 (by
          rw [mulVec_mulVec, mul_sub, ← d.cut.1, ← valueEqZero_120 d.cut.1, d.cut.2.2.2.1, mul_one, sub_self, zero_mulVec, Int.cast_zero,
            zero_smul])), mul_zero, zpow_zero, one_smul]
      have powerSeries : b.J'.map σ * (matrixValuationSubring (τ.v l) d.t₀).1 = (1 : GL _ ℂ).1 * b.J'.map σ := by
        have := congrArg (b.J'.map σ * (τ.v l).κ.mapMatrix ·) k
        simp only [map_mul, map_sub, map_one, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, RingHom.mapMatrix_apply,
          (prodEqZero.off σ h).1, sub_zero] at this
        exact this.trans (Matrix.one_mul _).symm
      exact ⟨σ, _, naturalInProof_46, by rw [equivPerm powerSeries, inv_one, Units.val_one, Matrix.one_mul, hMulEqMulIdentity, e2], hMinGt_3 l σ 1 le_rfl
        (hMulIdentity_63 l σ fun ⟨_, ρ, supportEqUpdate, elimMono⟩ => h ⟨ρ, supportEqUpdate, fun z hz => elimMono z ((le_sup_right : i.F ≤ _) hz)⟩)
        (hMulIdentity_63 l (starRingAut.trans σ) fun ⟨_, ρ, supportEqUpdate, elimMono⟩ => h ⟨ρ, supportEqUpdate, fun z hz =>
          (congrArg σ (s.fl.1.2 z hz ρ).2).symm.trans (elimMono z ((le_sup_right : i.F ≤ _) hz))⟩)⟩
  have tendstoGtAtTop := mul_nonneg (sq_nonneg (((τ.v l).ν m)⁻¹ * 1)) (inv_nonneg.2 ((τ.v l).ν.nonneg q₁))
  refine xLePow ⟨aevalIdentity_5 b pl (τ.v l) tendstoGtAtTop fun σ => ?_, aevalIdentity_5 b pl (τ.v l) tendstoGtAtTop fun σ => ?_⟩
    ((max_le (fin l 1 le_rfl).1 (fin l 1 le_rfl).2).trans_eq (by rw [one_pow, mul_one])) <;> obtain ⟨ρ, ζ, z0, e, h⟩ := key σ
  · exact ⟨_, e, oneIdentity_15 _ ρ ▸ (casesZero l ρ ζ _ z0 (sq_nonneg _) h).1⟩
  · obtain ⟨-, -, ⟨k₄, -, e4, hPowLePowLeft⟩, -⟩ := hx _ z0
    exact ⟨k₄⁻¹.1.map ρ, equivPerm (Y := GeneralLinearGroup.map ρ.toRingHom k₄) (e.trans (by rw [← e4]; rfl)),
      oneIdentity_15 _ ρ ▸ hPowLePowLeft ▸ (casesZero l ρ ζ _ z0 (sq_nonneg _) h).2⟩

end PureShimura.AdicIndexBounds.ToValInvZpowTheory
