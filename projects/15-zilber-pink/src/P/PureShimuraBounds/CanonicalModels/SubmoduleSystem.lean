import P.PureShimuraVarieties.GaloisActionOnPoints.SelfOfNhdsWithinF

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CanonicalModels.idealMvPowerSeries
open PureShimura PureShimura.Dt PureShimura.GaloisActionOnPoints PureShimura.GaloisActionOnPoints.UnivMemAnalyticAtTheory Matrix Complex Filter Topology
open SiegelModularVarieties (IdealIndRenameBindData)
open AutomorphicForms (adjoinEqA StarCastGtCondition)
open AutomorphicForms.P (mvPolynomialEqSum)
open MonodromyFramework.AlgImpl (canonicalHeightsMulNonneg)

section
variable {D : Dt} {K : HasDerivAtCondition D} (H : filterInProof_5) {k w r M : ℕ} {θ θ' θ₂ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {ψ ψ₂ : MatrixMvPolynomialCondition D.n ℝ → MatrixMvPolynomialCondition D.n ℝ} {J J₂ f f' : DerivationMatrixCondition D}
  {x y : MatrixMvPolynomialCondition D.n ℝ} {z z' : ℂ × MatrixMvPolynomialCondition D.n ℂ} {ξ : MatrixMvPolynomialCondition D.n ℂ} {d d₂ : numberFieldHeight D} {g e : FlipCondition D.n ℝ} {σ : ℂ ≃+* ℂ} {γ : memPts D.n}
variable (K k θ θ' ψ J x z ξ) in
def MvPolynomialCarrier_3 : Prop := ∀ i, mvPowerSeries_7 K k (θ' · i) z =ᶠ[𝓝[D.X] x] inrGtEqMatrix k ψ J (mvPowerSeries_7 K k (θ · i) (0, ξ))
variable (K k θ x ξ σ) in
def GaloisConjugateDerivative : Prop := ∃ (d : numberFieldHeight D) (θ' : _) (ψ : _) (J : _) (z : _), d.σ = σ ∧ K.idealInProof_4 d k θ θ' ∧ IsOpenIsConnectedCondition K k θ θ' ψ J d.y' ∧ ψ d.y' = x ∧ MvPolynomialCarrier_3 K k θ θ' ψ J d.y' z ξ
section
variable {R : Type} [Field R] [CharZero R]
theorem rep (l : MatrixMvPolynomialCondition D.n R →ₗ[R] R) : ∃ w, ∀ a, l a = w ⬝ᵥ isKillingDistinct D.L R *ᵥ a := by
  obtain ⟨w, h⟩ := vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (L.detNeZero (R := R) D.mem).isUnit) fun i => l (Pi.single i 1)
  exact ⟨w, fun a => by rw [dotProduct_mulVec, show w ᵥ* _ = _ from h, linearIndependentMemSubmodule a, map_sum, ← linearIndependentMemSubmodule a]; simp [dotProduct, mul_comm]⟩
theorem mulEqZero {w : MatrixMvPolynomialCondition D.n R} (h : ∀ a, w ⬝ᵥ isKillingDistinct D.L R *ᵥ a = 0) : w = 0 :=
  eq_zero_of_vecMul_eq_zero (L.detNeZero D.mem) (dotProduct_eq_zero _ fun a => (dotProduct_mulVec _ _ _).symm.trans (h a))
theorem perfectFieldResidueField (l : MatrixMvPolynomialCondition D.n R →ₗ[R] R) (h : ∀ u v, l (ad D.L R u *ᵥ v) = 0) (x : MatrixMvPolynomialCondition D.n R) : l x = 0 := by
  obtain ⟨w, e⟩ := rep l
  rw [e, L.traceIdentity, show ad D.L R w = 0 from mulVec_injective (funext fun u => by
    rw [L.mulVecDotProductEq, mulEqZero (w := ad D.L R u *ᵥ w) fun v => by rw [L.vecMulTransposeDotProductMulVecEq, ← e, h, neg_zero], neg_zero, zero_mulVec]), zero_mul, trace_zero]
end
theorem aevalNeElim {V : Submodule ℝ (MatrixMvPolynomialCondition r ℝ)} {A : FlipCondition r ℝ} {x : MatrixMvPolynomialCondition r ℝ} (h : ∀ t : ℝ, NormedSpace.exp (t • A) *ᵥ x - x ∈ V) : A *ᵥ x ∈ V :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V _).1 fun l m => (TraceZeroMulVecInjectiveTheory.derivationRatFunc_2 A x l).unique
    ((hasDerivAt_const 0 (l x)).congr_of_eventuallyEq (.of_forall fun t => sub_eq_zero.1 ((map_sub l _ _).symm.trans
      ((Submodule.mem_dualAnnihilator l).1 m _ (h t)))))
theorem comapIffValuation_2 (A B : FlipCondition r ℝ) : (A * B).map ofReal = A.map ofReal * B.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem idealIdentityIdentity_7 (γ : memPts D.n) : adjoinEqA D γ = (L.idealIdentity ℝ γ).map ofReal := Matrix.ext fun _ _ => (ofReal_intCast _).symm
theorem countableLeIntermediateField {A B : FlipCondition D.n ℂ} (h : Aᵀ * isKillingDistinct D.L ℂ = isKillingDistinct D.L ℂ * B) (u v : MatrixMvPolynomialCondition D.n ℂ) :
    (A *ᵥ u) ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ v = u ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ B *ᵥ v := by rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, h, mulVec_mulVec]
theorem eeImpl (subIdentity_4 : SubmoduleSpanCondition_4 D e) (v : MatrixMvPolynomialCondition D.n ℂ) : e.map ofReal *ᵥ (v - e.map ofReal *ᵥ v) = 0 := by
  rw [mulVec_sub, mulVec_mulVec, ← comapIffValuation_2, TraceZeroMulVecInjectiveTheory.sNeMass subIdentity_4, sub_self]
theorem valueEqZero_27 (subIdentity_4 : SubmoduleSpanCondition_4 D e) (h : e.map ofReal *ᵥ ξ = 0) (p) : K.V (0, ξ) p = 0 := by
  have c := TraceZeroMulVecInjectiveTheory.subalgebraMatrixOfReal subIdentity_4
  have b : e.map ofReal *ᵥ D.e2 (-(K.B *ᵥ p.2)) *ᵥ ξ = 0 := by
    rw [mulVec_mulVec, show _ * D.e2 _ = D.e2 _ * _ from (((Commute.one_left _).add_left (c _)).add_left
      ((Commute.pow_left (c _) 2).smul_left _)).symm, ← mulVec_mulVec, h, mulVec_zero]
  rw [submoduleIdentityEqvEq]
  generalize D.e2 (-(K.B *ᵥ p.2)) *ᵥ ξ = u at b ⊢
  rw [isLocalizationLift K (by rw [MonodromyFramework.AlgImpl.ofRealIdentity_9, show D.ofRealIdentity_2 D.y₀ *ᵥ u = 0 by rw [Dt.ofRealIdentity_2, ← TraceZeroMulVecInjectiveTheory.ofRealEqComapIdentity_2 subIdentity_4 mvPolynomialEqSum, c.ad, ← c, ← mulVec_mulVec, b, mulVec_zero]]; simp),
    show rankLeMinpoly D u = (D.natDegreeNeEval_2 D.y₀ * ad D.L ℂ u).trace from rfl, ← TraceZeroMulVecInjectiveTheory.ofRealIdentity_18 subIdentity_4 mvPolynomialEqSum, mul_assoc, trace_mul_comm, mul_assoc, c, ← c.ad, b, L.valueEqZero]
  simp
include H
theorem charpolyIdentity (subIdentity_4 : SubmoduleSpanCondition_4 D e) (hy : y ∈ D.X) {W : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ)} (a : ∀ γ ∈ D.subMembership 3, ∀ v ∈ W, adjoinEqA D γ *ᵥ v ∈ W)
    (b : ∀ v, D.pm y *ᵥ v ∈ W) (c : ∀ v, e.map ofReal *ᵥ v = 0 → v ∈ W) (v : MatrixMvPolynomialCondition D.n ℂ) : v ∈ W := by
  obtain ⟨U, -, u, u'⟩ := H.valuationLePow D 3 three_pos dvd_rfl
  let S : Submodule ℝ (FlipCondition D.n ℝ) :=
    { carrier := {A | ∀ v ∈ W, A.map ofReal *ᵥ v ∈ W}
      add_mem' := fun p q v m => by rw [Matrix.map_add _ ofReal_add, add_mulVec]; exact add_mem (p v m) (q v m)
      zero_mem' := fun v _ => by simp
      smul_mem' := fun t A p v m => by
        rw [show (t • A).map ofReal = (t : ℂ) • A.map ofReal from Matrix.ext fun _ _ => ofReal_mul _ _, smul_mulVec]; exact W.smul_mem _ (p v m) }
  have s1 : submoduleInProof_2 U ≤ S.comap (L.matrixInProof_14 D.L ℝ) := Submodule.span_le.2 (Set.forall_mem_image.2 fun x m => by
    refine (congrArg (· ∈ S) (L.matrixIdentity_12 x)).mpr (Submodule.span_induction (p := fun A _ => matrixInProof_4 A ∈ S) ?_ ?_ (fun A B _ _ p q => ?_)
      (fun t A _ p => ?_) (u' x m))
    · rintro _ ⟨γ, o, rfl⟩ v m
      rw [show (matrixInProof_4 (algebraMapIffMul γ - 1)).map ofReal = adjoinEqA D γ - 1 from Matrix.ext fun i j => by by_cases i = j <;> simp [matrixInProof_4, algebraMapIffMul, adjoinEqA, *], sub_mulVec, one_mulVec]
      exact sub_mem (a γ o v m) m
    · exact (congrArg (· ∈ S) (Matrix.ext fun _ _ => Rat.cast_zero)).mpr S.zero_mem
    · exact (congrArg (· ∈ S) (Matrix.ext fun _ _ => Rat.cast_add _ _)).mpr (S.add_mem p q)
    · exact (congrArg (· ∈ S) (Matrix.ext fun _ _ => Rat.cast_mul _ _)).mpr (S.smul_mem (t : ℝ) p))
  have s2 : ∀ Z, Z ∈ S.comap (L.matrixInProof_14 D.L ℝ) := fun Z => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun l m =>
    perfectFieldResidueField l (fun Z v => (Submodule.mem_dualAnnihilator l).1 m _ (by
      rw [← add_sub_cancel (e *ᵥ v) v, mulVec_add]
      refine add_mem (s1 ((Submodule.span_le (p := (submoduleInProof_2 U).comap (ad D.L ℝ Z).mulVecLin)).2 (fun y m => aevalNeElim (V := submoduleInProof_2 U) fun t => ?_) (subIdentity_4.2 v).1))
        fun w _ => c _ ?_
      · rw [← L.matrixMapSmulEq, ← sub_sub_sub_cancel_right _ _ D.y₀]
        exact sub_mem (u.ge (L.expMembership _ m)).2 (u.ge m).2
      · erw [← L.comapIdentityEqOfRealHom, mulVec_mulVec, ← (TraceZeroMulVecInjectiveTheory.subalgebraMatrixOfReal subIdentity_4).ad, ← L.comapIdentityEqOfReal, TraceZeroMulVecInjectiveTheory.val subIdentity_4 (zero_mem _) (by rw [sub_zero]; exact TraceZeroMulVecInjectiveTheory.ElimZeroCondition.colIdentity (subIdentity_4.2 v).2 Z)]
        rw [L.comapIdentityEqOfRealHom, L.valueEqZero]; simp)) Z
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun l m => ?_
  obtain ⟨w, h⟩ := rep l
  have t : ∀ a ∈ W, w ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ a = 0 := fun a o => (h a).symm.trans ((Submodule.mem_dualAnnihilator l).1 m a o)
  have := TraceZeroMulVecInjectiveTheory.colLeSpan subIdentity_4 hy I_ne_zero (W := {w | ∀ a ∈ W, w ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ a = 0}) (fun Z w p a o => by
    rw [L.vecMulTransposeDotProductMulVecEq, p _ (L.comapIdentityEqOfRealHom (L := D.L) Z ▸ s2 Z a o), neg_zero]) (fun w p => by
      have := mulEqZero fun a => (countableLeIntermediateField (mulIdentity_319 y) w a).trans (p _ (b a))
      simpa [Dt.natDegreeNeEval_2, neg_mulVec, smul_mulVec, add_mulVec, sq, Dt.ofRealIdentity_2, ← neg_add, ← smul_add] using this) w t
  rw [h, ← add_sub_cancel (e.map ofReal *ᵥ v) v, mulVec_add, dotProduct_add, t _ (c _ (eeImpl subIdentity_4 v)), ← countableLeIntermediateField (TraceZeroMulVecInjectiveTheory.subalgebraMatrixOfReal subIdentity_4).isKillingDistinct, this]
  simp
variable (B : BsImpl 3 k θ)
include B
theorem idealSubMembership (hx : x ∈ D.X) (i : Fin r) : AnalyticAtCondition_2 D (θ · i) x := differentiableAtGtTop H (B.2.2.1 i).1 hx
theorem pEqZero (j : K.idealInProof_4 d k θ θ') (l : IsOpenIsConnectedCondition K k θ θ' ψ J d.y') (j₂ : K.idealInProof_4 d₂ k θ θ₂) (l₂ : IsOpenIsConnectedCondition K k θ θ₂ ψ₂ J₂ d₂.y') (s : d₂.σ = d.σ)
    (m : γ ∈ D.subMembership 3) (e : ψ₂ d₂.y' = arithmeticAction γ (ψ d.y')) (p : MvPolynomialCarrier_3 K k θ θ₂ ψ₂ J₂ d₂.y' z (adjoinEqA D γ *ᵥ ξ)) : ∃ z', MvPolynomialCarrier_3 K k θ θ' ψ J d.y' z' ξ := by
  obtain ⟨_, b, -⟩ := B.1
  have aevalMemSubmodule := GaloisActionOnPoints.K.idealIdentity_7 H.cn m
  have fγ : ∀ u ∈ D.X, D.castGt (adjoinEqA D γ) u ^ k ≠ 0 ∧ θ (arithmeticAction γ u) = D.castGt (adjoinEqA D γ) u ^ k • θ u := fun u o =>
    ⟨pow_ne_zero _ (AutomorphicForms.P.valuationSubringValuation H.cn (canonicalHeightsMulNonneg m) o).1, funext fun i => (B.2.2.1 i).2 γ m u o⟩
  obtain ⟨β, o, e'⟩ := (b.sep _ d.ok.1 _ d₂.ok.1).1 (mapNeZeroInjectiveMap d.σ (mulNeZeroMulSmulMap (invNeZeroInvSmulSmulMap (mulNeZeroMulSmulMap l.evalIffAeval (EqOfNhdsWithinFgIffTheory.powNeZeroIdeal H.matrixIdentityEqToP j)))
    (mulNeZeroMulSmulMap ⟨_, fγ _ l.zModIff⟩ (mulNeZeroMulSmulMap (e ▸ l₂.evalIffAeval) (s ▸ EqOfNhdsWithinFgIffTheory.powNeZeroIdeal H.matrixIdentityEqToP j₂)))))
  obtain ⟨a, a1, a2, a3, -, -, a4Impl⟩ := (H.matrixIdentityEqToP D K d).2.2.2.2.2.2.1
  obtain ⟨n, n1, n2Impl, toNNRealSubmodule, powBoundInProof_3⟩ := EqOfNhdsWithinFgIffTheory.matrixEqExp (K := K) H.ofRealIdentity H.matrixIdentityEqToP d o d.ok.1
  obtain ⟨u, u1, primrecGtUnpair, wittVector, -, -, -, u4⟩ := (H.matrixIdentityEqToP D K a).2.2.2.2.2.2.2.1 n (n2Impl.trans a3.symm)
  obtain ⟨v, v1, v2, v3, -, -, -, gLePow⟩ := (H.matrixIdentityEqToP D K u).2.2.2.2.2.2.2.1 d₂ (e'.trans (wittVector.trans toNNRealSubmodule).symm)
  have j₃ : K.idealInProof_4 v k θ' θ₂ := fun i => gLePow _ _ _ _ (u4 _ _ _ _ ((a4Impl _ _ _).1 (j i)) (EqOfNhdsWithinFgIffTheory.eventuallyMemNhdsWithinMono H.matrixIdentityEqToP (powBoundInProof_3 k _ (idealSubMembership H B (e' ▸ d₂.ok.1) i))
    (fun _ => EqOfNhdsWithinFgIffTheory.existsSubringIdeal H.cn (B.2.2.1 i) o) fun _ _ => rfl)) (j₂ i)
  obtain ⟨t, q⟩ := (H.matrixIdentityEqToP D K v).2.2.2.2.2.2.2.2.1 (by rw [v1, u1, a1, n1, s]; exact RingEquiv.ext d.σ.apply_symm_apply)
  obtain ⟨z', rfl⟩ := (H.matrixIdentityEqToP D K v).2.1.2 z
  rw [v2, primrecGtUnpair, a2, v3] at t q
  have T : Tendsto (valuationStrictBound D v.h) (𝓝[D.X] d.y') (𝓝[D.X] d₂.y') := fun O o =>
    ((H.ofRealIdentity D K _ v.ok.2.2.1 _ l.m _ t).2.1 O o).curry.self_of_nhds.mono fun _ c => (c v.ok.2.2.1).2
  obtain ⟨O, oneMemPow, powBoundInProof⟩ := (H.psImpl D K 3 k r θ three_pos dvd_rfl B _ l₂.zModIff).2.1
  refine ⟨z', fun i => ?_⟩
  filter_upwards [l.isOpenMemTarget H, T.eventually l₂.e, T.eventually (p i), eventually_all.2 fun i => ((q _ _ _).1 (j₃ i)).2,
    ((q _ _ _).1 (analyticAtFIff H (j₃ i))).2, T (l₂.mvPolynomialIffHyperfilter H oneMemPow), l.mvPolynomialIffHyperfilter H (tendstoInProof_3 aevalMemSubmodule l.zModIff (e ▸ oneMemPow :))] with y y1Impl y2 hRLeY maxInProof ofRealInv hAddEqCastAdd hMulEqCastMul
  have c : θ' y = (K.lam v ^ k * J₂ (valuationStrictBound D v.h y) ^ k / D.castGt v.h y ^ k) • θ (ψ₂ (valuationStrictBound D v.h y)) := funext fun i => (maxInProof i).trans (by
    simp only [isHomogeneousEqEval_3, Pi.smul_apply, smul_eq_mul, y2.2]; ring)
  have n := b.model.ne _ y1Impl.zModIff
  have h := (y1Impl.e.self_of_nhdsWithin y1Impl.m).2
  have r : ψ₂ (valuationStrictBound D v.h y) = arithmeticAction γ (ψ y) :=
    powBoundInProof _ hAddEqCastAdd _ hMulEqCastMul (mulNeZeroMulSmulMap (zeroSmulMapNeZero (h ▸ smul_ne_zero (pow_ne_zero k y1Impl.n) n) c) (mulNeZeroMulSmulMap (invNeZeroInvSmulSmulMap y1Impl.evalIffAeval) ⟨_, fγ _ y1Impl.zModIff⟩))
  rw [r, (fγ _ y1Impl.zModIff).2, h, smul_smul] at c
  have w := ((eventuallyEventuallyNhdsWithinAndEq (K := K) (k := k) (z := (0, ξ)) (eventually_mem_nhdsWithin.mono fun _ m' => (congrFun (GaloisActionOnPoints.K.subringEqIdeal γ) _).symm.trans
    (EqOfNhdsWithinFgIffTheory.existsSubringIdeal H.cn (B.2.2.1 i) m m'))).self_of_nhdsWithin y1Impl.zModIff).symm.trans (idealIdentity_34 H aevalMemSubmodule y1Impl.zModIff (idealSubMembership H B (aevalMemSubmodule.2 _ y1Impl.zModIff) i))
  rw [← idealIdentityIdentity_7, ← GaloisActionOnPoints.K.subringEqIdeal] at w
  rw [ofRealInv, inrGtEqMatrix, smul_left_injective ℂ n c, w]
  simp only [isHomogeneousEqEval_3, Pi.smul_apply, smul_eq_mul, hRLeY, inrGtEqMatrix, r, AutomorphicForms.idealInProof]
  rw [mul_assoc, mul_div_cancel₀ _ (fγ _ y1Impl.zModIff).1]
  ring
theorem GaloisConjugateDerivative.subringLinearMap (p : GaloisConjugateDerivative K k θ (ψ d.y') ξ d.σ) (j : K.idealInProof_4 d k θ θ') (l : IsOpenIsConnectedCondition K k θ θ' ψ J d.y') : ∃ z, MvPolynomialCarrier_3 K k θ θ' ψ J d.y' z ξ :=
  let ⟨_, _, _, _, _, a, b, c, e, q⟩ := p
  pEqZero H B j l b c a (one_mem _) (e.trans (AutomorphicForms.P.arithmeticActionEqEval _).symm) (by rwa [show adjoinEqA D 1 = 1 from L.idealIdentityEqOne, one_mulVec])
variable (S : ProConditionSubmoduleCondition_2 d.σ θ)
include S
theorem expBound_6 (hx : x ∈ D.X) : ∃ (c : numberFieldHeight D) (θ' : _) (ψ : _) (J : _), c.σ = d.σ ∧ K.idealInProof_4 c k θ θ' ∧ IsOpenIsConnectedCondition K k θ θ' ψ J c.y' ∧ ψ c.y' = x := by
  obtain ⟨y, hy, p⟩ := (S x hx).2
  obtain ⟨t, t', -⟩ := ((H.ch D).1 y hy).2 _ d.ok.1
  obtain ⟨a, a1, rfl, a3, -⟩ := (H.matrixIdentityEqToP D K d).2.2.2.2.2.2.2.2.2 _ ((H.auImpl D).1 _ (((H.auImpl D).2.2 y hy).2.1 _ t)) y hy _ t'
  obtain ⟨c, c1, c2, -⟩ := (H.matrixIdentityEqToP D K a).2.2.2.2.2.2.2.1 d a3.symm
  replace c1 : c.σ = d.σ := by rw [c1, a1]; rfl
  rw [← c1] at p S
  obtain ⟨_, _, _, q⟩ := evalInProof_2 (K := K) H B (mul_one k).symm three_pos dvd_rfl B S hx (c2 ▸ p)
  exact ⟨c, _, _, _, c1, q⟩
theorem subtypeEqIdeal (hx : x ∈ D.X) (hy : y ∈ D.X) : GaloisConjugateDerivative K k θ x ξ d.σ → GaloisConjugateDerivative K k θ y ξ d.σ := by
  refine isPreconnected_connectedComponentIn.induction₂' (fun x y => GaloisConjugateDerivative K k θ x ξ d.σ → GaloisConjugateDerivative K k θ y ξ d.σ) (fun x hx => ?_)
    (fun _ _ _ _ _ _ p q => q ∘ p) hx hy
  obtain ⟨c, θ', ψ, J, s, j, l, rfl⟩ := expBound_6 (K := K) H B S hx
  rw [← s] at S ⊢
  obtain ⟨⟨𝒢, -, g2, continuousLinearMapInProof⟩, -⟩ := H.subIsSymm D K _ _ _ B
  obtain ⟨G, subgroupInProof_2, decayLog⟩ := continuousLinearMapInProof _ c.ok.1
  choose G' liftExistsNatGe using fun a b => (H.differentiableOnGtEval D K _ _ _ c.ok.1 ((H.pf D K _ _ _ B _ c.ok.1 _).2 _ (g2 G subgroupInProof_2) a b)).1 c rfl
  have h := fun a b => (H.it D _).2.1 _ l.m (fIff H (liftExistsNatGe a b)).2.1
  have n : ∀ᶠ x in 𝓝[D.X] c.y', (of fun a b => G' a b x).det ≠ 0 := ((continuous_id.matrix_det.tendsto _).comp (tendsto_pi_nhds.2 fun a =>
    tendsto_pi_nhds.2 fun b => (h a b).1)).eventually_ne fun z => decayLog ((map_eq_zero (c.σ : ℂ →+* ℂ)).1 (by
      rw [RingHom.map_det, show (c.σ : ℂ →+* ℂ).mapMatrix _ = c.s ^ (k * G.1) • of fun a b => G' a b c.y' from Matrix.ext fun a b =>
        ((H.matrixIdentityEqToP D K c).2.2.2.1 _ _ _ (liftExistsNatGe a b)).2.2.1, det_smul]
      exact mul_eq_zero_of_right _ z))
  obtain ⟨O, o, oneMemPow, powBoundInProof, oneBound⟩ := subgroupEquivEval H l.m (((l.isOpenMemTarget H).and n).and ((eventually_all.2 fun i => ((H.it D _).2.1 _ l.m (fIff H (j i)).2.1).2.1).and
    (eventually_all.2 fun a => eventually_all.2 fun b => (h a b).2.1)))
  have t : ∀ x ∈ O, ∀ y ∈ O, ∀ z, MvPolynomialCarrier_3 K k θ θ' ψ J x z ξ → MvPolynomialCarrier_3 K k θ θ' ψ J y z ξ := fun x m y m' z p i =>
    mem_of_superset (oneMemPow y m').2 ((H.it D _).2.2 _ _ oneMemPow powBoundInProof (fun u v => ⟨oneNeZeroAnalyticAt H (oneMemPow u v).1 ((o v).2.1 i),
      (o v).1.1.differentiableAtGtTop (oneNeZeroAnalyticAt H (o v).1.1.zModIff (idealSubMembership H B (o v).1.1.zModIff i))⟩) x m (p i))
  filter_upwards [l.idealMembership_2 (l.inj (idealSubMembership H B hx) ((starEqMul H three_pos dvd_rfl B c.ok.1).cjImpl H j)) (P := fun p => ∃ u ∈ O, p.2 = K.cd (ψ u))
    (((valuationStrictBound_4 l.m 1).eventually (oneMemPow _ oneBound).2).mono fun p m => ⟨_, m, rfl⟩), self_mem_nhdsWithin] with x ⟨u, m, e⟩ hx
  obtain rfl : x = ψ u := (K.bij.2 x hx).2.1.symm.trans ((congrArg K.pt e).trans (K.bij.2 _ (o m).1.1.zModIff).2.1)
  obtain ⟨y, hy, p⟩ := (S _ hx).2
  obtain ⟨a, a1, -, rfl, a2, -⟩ := (H.sp D K _ _ _ B c _ _ _ (fun x => of fun a b => G' a b x) _ (g2 G subgroupInProof_2) j liftExistsNatGe oneMemPow powBoundInProof oneBound
    (fun x v => (o v).2) u m).2 y hy (o m).1.2 (invNeZeroInvSmulSmulMap (mulNeZeroMulSmulMap p (o m).1.1.evalIffAeval))
  exact ⟨fun q => (q.subringLinearMap H B j l).elim fun z q => ⟨a, _, _, _, z, a1, a2, (o m).1.1, rfl, t _ oneBound _ m z q⟩,
    fun q => (GaloisConjugateDerivative.subringLinearMap H B (a1 ▸ q) a2 (o m).1.1).elim fun z q => ⟨c, _, _, _, z, rfl, j, l, rfl, t _ m _ oneBound z q⟩⟩
theorem all (subIdentity_4 : SubmoduleSpanCondition_4 D e) (hy : y ∈ D.X) (hx : x ∈ D.X) (h : ∀ v, GaloisConjugateDerivative K k θ x (D.pm y *ᵥ v) d.σ) (j : K.idealInProof_4 d k θ θ')
    (l : IsOpenIsConnectedCondition K k θ θ' ψ J d.y') (ξ : MatrixMvPolynomialCondition D.n ℂ) : ∃ z, MvPolynomialCarrier_3 K k θ θ' ψ J d.y' z ξ := by
  have z0 : ∀ ξ, e.map ofReal *ᵥ ξ = 0 → ∃ z, MvPolynomialCarrier_3 K k θ θ' ψ J d.y' z ξ := fun ξ u => ⟨(0, ξ), fun i => .of_forall fun y => by
    simp only [inrGtEqMatrix, mvPowerSeries_7, natDegreeBound, valueEqZero_27 subIdentity_4 u, map_zero, mul_zero]⟩
  refine charpolyIdentity H subIdentity_4 hy (W := .ofLinearComb {ξ | ∃ z, MvPolynomialCarrier_3 K k θ θ' ψ J d.y' z ξ} ⟨0, z0 0 (mulVec_zero _)⟩ ?_) (fun γ m v ⟨z, p⟩ => ?_)
    (fun v => (subtypeEqIdeal H B S hx l.zModIff (h v)).subringLinearMap H B j l) z0 ξ
  · rintro u ⟨z, p⟩ v ⟨z', q⟩ a b
    have := fun f z z' y => (addIdentity_496 (K := K) (k := k) (f := f) (z := z) (z' := b • z' + 0) (y := y) H a).trans (congrArg _ (addIdentity_496 H b))
    refine ⟨a • z + (b • z' + 0), fun i => ((p i).and (q i)).mono fun y m => ?_⟩
    rw [this, inrGtEqMatrix, show ((0, a • u + b • v) : ℂ × _) = a • (0, u) + (b • (0, v) + 0) by simp, this, m.1, m.2]
    simp only [inrGtEqMatrix, mvPowerSeries_7, natDegreeBound, show ∀ p, K.V 0 p = 0 from valueEqZero_27 subIdentity_4 (mulVec_zero _), map_zero]
    ring
  · obtain ⟨_, _, _, _, _, a, b, c, e, q⟩ := subtypeEqIdeal H B S l.zModIff (MonodromyFramework.AlgImpl.arithmeticActionMembership (canonicalHeightsMulNonneg (inv_mem m)) l.zModIff) ⟨d, _, _, _, z, rfl, j, l, rfl, p⟩
    exact pEqZero H B j l b c a (inv_mem m) e (by rwa [mulVec_mulVec, show adjoinEqA D _ * adjoinEqA D _ = 1 from (L.idealIdentityIdentity γ).2, one_mulVec])
end

end PureShimuraBounds.CanonicalModels.idealMvPowerSeries
