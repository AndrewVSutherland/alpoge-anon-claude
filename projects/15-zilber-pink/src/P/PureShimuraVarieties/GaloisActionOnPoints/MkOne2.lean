import P.PureShimuraVarieties.GaloisActionOnPoints.TransitionMap2
import P.PureShimuraVarieties.GaloisActionOnPoints.PostEventuallyAll
import P.PureShimuraVarieties.GaloisActionOnPoints.PosOfDvdOfPosIsPreconnectedConnectedComponentIn
import P.PureShimuraBounds.CanonicalModels.ValSpan
set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.IsPreconnectedConnectedComponentInTheory.ValMulIsPreconnectedConnectedTheory
open Matrix Complex Filter Topology EqLocusMemConsSelfTheory MapTraceIntCastEqIntCastIffDvdSubTheory
open PureShimura.AutomorphicForms.P (subalgebraInProof_6 valuationSubringValuation arithmeticActionIdentity arithmeticActionEqEval arithmeticActionMembership mulEqArithmeticAction)
open MonodromyFramework.AlgImpl (canonicalHeightsMulNonneg)
open AutomorphicForms (adjoinEqA)
open SiegelModularVarieties (IdealIndRenameBindData)
open EqOfNhdsWithinFgIffTheory (eventuallyMemNhdsWithinMono mapSubMapOne powNeZeroIdeal existsSubringIdeal)
variable {D : Dt} (K : HasDerivAtCondition D) (Y : PureShimuraBounds.CanonicalModels.IsSymmSubCondition D)
def sumLeIsNonarchimedean (N : ℕ) (γ : memPts D.n) (x : MatrixMvPolynomialCondition D.n ℝ) (i : Fin (Y.r N)) : ℂ := AutomorphicForms.idealInProof D γ (Y.w N) (Y.η N · i) x
def subringInProof_7 (c : numberFieldHeight D) (N : ℕ) (B : FlipCondition (Y.r N) ℂ) (γ : memPts D.n) (A : FlipCondition (Y.r N) ℂ) (β : memPts D.n) : Prop :=
  ∀ i, K.J c (Y.w N) (fun x => (B *ᵥ sumLeIsNonarchimedean Y N γ x) i) fun x => (A *ᵥ sumLeIsNonarchimedean Y N β x) i
def subalgebraInProof_9 (c : numberFieldHeight D) (N : ℕ) (u : FlipCondition D.n ℤ) (A : FlipCondition (Y.r N) ℂ) (γ β : memPts D.n) : Prop :=
  isAlgebraicIff (ZMod N) u * isAlgebraicIff (ZMod N) γ.1 = isAlgebraicIff (ZMod N) β.1 * isAlgebraicIff (ZMod N) u ∧ subringInProof_7 K Y c N 1 γ A β
structure intermediateFieldMatrix (ζ : ℂ) (c : numberFieldHeight D) (u : ℕ → FlipCondition D.n ℤ) : Prop where
  fix : c.σ ζ = ζ
  jjImpl : K.idealInProof_4 c (Y.w 3) (Y.η 3) (Y.η 3)
  one : expSym 3 (u 3) 1
  co : ∀ N N', 0 < N' → N ∣ N' → expSym N (u N) (u N')
  wr : ∀ N, 0 < N → submoduleInProof_53 (isAlgebraicIff (ZMod N) (u N))
  prodEqZero : ∀ N, 0 < N → 3 ∣ N → ∃ A, (∀ γ ∈ D.subMembership 3, ∃ β ∈ D.subMembership 3, subalgebraInProof_9 K Y c N (u N) A γ β) ∧
    ∀ β ∈ D.subMembership 3, ∃ γ ∈ D.subMembership 3, subalgebraInProof_9 K Y c N (u N) A γ β
variable {K Y} {N w : ℕ} {γ β δ γ' β' : memPts D.n} {x y : MatrixMvPolynomialCondition D.n ℝ} {c d : numberFieldHeight D} {A B A' B' : FlipCondition (Y.r N) ℂ} {f g : DerivationMatrixCondition D} {ζ : ℂ}
  {u v : ℕ → FlipCondition D.n ℤ} (cn : AutomorphicForms.BasisAevalIdentityCondition) (ofRealIdentity : ToRCondition) (matrixIdentityEqToP : LamBijectiveCondition) (it : DifferentiableAnalyticOnNhdCondition) (mulBoundInProof : AutomorphicForms.SubalgebraCastGtCondition) (c2 : F.C2Impl) (inlInr_2 : 0 < N) (onePoint_2 : 3 ∣ N)

include it in
theorem addGtCard (a : f ∈ D.castGtDet) (b : g ∈ D.castGtDet) (hy : y ∈ D.X) (e : f =ᶠ[𝓝[D.X] y] g) : ∀ x ∈ D.X, f x = g x :=
  (it D f).2.2 g _ EqOfNhdsWithinFgIffTheory.submoduleInProof_117 isPreconnected_connectedComponentIn (fun y m => ⟨(it D f).1.1 a.1 y m, (it D g).1.1 b.1 y m⟩) y hy e
include matrixIdentityEqToP in
theorem subringInProof_7.mul (h : subringInProof_7 K Y c N B γ A β) (C : FlipCondition (Y.r N) ℂ) : subringInProof_7 K Y c N (C * B) γ (C.map c.σ * A) β := fun i => by
  have : ∀ s : Finset (Fin (Y.r N)), K.J c (Y.w N) (∑ j ∈ s, C i j • fun x => (B *ᵥ sumLeIsNonarchimedean Y N γ x) j)
      (∑ j ∈ s, c.σ (C i j) • fun x => (A *ᵥ sumLeIsNonarchimedean Y N β x) j) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using mapSubMapOne matrixIdentityEqToP (h i) 0
    | insert j s n ih =>
      rw [Finset.sum_insert n, Finset.sum_insert n]
      exact (((matrixIdentityEqToP D K c).2.2.2.1 _ _ _ (h j)).2.2.2.2 _ _ _ _ ih).2 rfl
  refine eventuallyMemNhdsWithinMono matrixIdentityEqToP (this Finset.univ) (fun x _ => ?_) fun x _ => ?_ <;>
  · simp only [← mulVec_mulVec, Finset.sum_apply]; rfl
include inlInr_2 onePoint_2
theorem algebraMapLeMul {F : Fin (Y.r N) → DerivationMatrixCondition D} (h : ∀ i, D.subringInProof_4 N (Y.w N) (F i)) : ∃ A : FlipCondition (Y.r N) ℂ, ∀ x ∈ D.X, ∀ i, F i x = (A *ᵥ Y.η N x) i := by
  choose P p1 p2 using fun i => (Y.bs N inlInr_2 onePoint_2).2.2.2.2.2 1 (F i) ((mul_one (Y.w N)).symm ▸ h i)
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).1
    (MvPolynomial.homogeneousSubmodule_one_eq_span_X.le (p1 i))
  exact ⟨of a, fun x m i => by rw [p2 i x m, ← ha]; simp [mulVec, dotProduct]⟩
include mulBoundInProof in
theorem isHomogeneousIdentity (h : β ∈ D.subMembership 3) (A : FlipCondition (Y.r N) ℂ) (i) : D.subringInProof_4 N (Y.w N) fun x => (A *ᵥ sumLeIsNonarchimedean Y N β x) i := by
  have := fun j => ((mulBoundInProof D).2.2 β _ _ (canonicalHeightsMulNonneg h)).2.1 N ((Y.bs N inlInr_2 onePoint_2).2.2.2.1 j)
  refine ⟨?_, fun γ m y hy => ?_⟩
  · have := sum_mem (S := subalgebraInProof_6 D) fun j (_ : j ∈ Finset.univ) => (subalgebraInProof_6 D).smul_mem (this j).1 (A i j)
    rwa [Finset.sum_fn] at this
  · beta_reduce
    rw [show sumLeIsNonarchimedean Y N β (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ Y.w N • sumLeIsNonarchimedean Y N β y from funext fun j => (this j).2 γ m y hy, mulVec_smul]; rfl
include cn
omit inlInr_2 onePoint_2 in
theorem mulEqCastGt (h : γ ∈ D.subMembership 3) (hx : x ∈ D.X) : sumLeIsNonarchimedean Y N (β * γ) x = (D.castGt (adjoinEqA D γ) x ^ Y.w N)⁻¹ • sumLeIsNonarchimedean Y N β (arithmeticAction γ x) :=
  funext fun _ => (Ab.mulEqAdd_3 cn h hx).symm.trans (div_eq_inv_mul _ _)
omit inlInr_2 onePoint_2 in
theorem subringEqMul_3 (h : γ ∈ D.subMembership 3) (hx : x ∈ D.X) (i) :
    AutomorphicForms.idealInProof D γ (Y.w N) (fun x => (A *ᵥ sumLeIsNonarchimedean Y N β x) i) x = (A *ᵥ sumLeIsNonarchimedean Y N (β * γ) x) i := by
  rw [mulEqCastGt cn h hx, mulVec_smul]; exact div_eq_inv_mul _ _
theorem inlInrOnePointEq_2 (h : δ ∈ D.subMembership N) (hx : x ∈ D.X) : sumLeIsNonarchimedean Y N δ x = Y.η N x :=
  funext fun i => existsSubringIdeal cn ((Y.bs N inlInr_2 onePoint_2).2.2.2.1 i) h hx
theorem inlInrOnePointEq (h : γ ∈ D.subMembership 3) (h' : β ∈ D.subMembership 3) (e : isAlgebraicIff (ZMod N) γ.1 = isAlgebraicIff (ZMod N) β.1) (hx : x ∈ D.X) : sumLeIsNonarchimedean Y N γ x = sumLeIsNonarchimedean Y N β x :=
  funext fun i => EqOfNhdsWithinFgIffTheory.subringIdentity_9 cn ((Y.bs N inlInr_2 onePoint_2).2.2.2.1 i) h (ratLog (mul_mem h' (inv_mem h)) (by
    rw [Units.val_mul, map_mul, ← e, ← map_mul, Units.mul_inv, map_one])) hx
theorem adjoinEqTop (h : γ ∈ D.subMembership 3) (e : ∀ x ∈ D.X, A *ᵥ sumLeIsNonarchimedean Y N γ x = A' *ᵥ sumLeIsNonarchimedean Y N γ x) : A = A' := Matrix.ext fun i =>
  (Fintype.linearIndependent_iffₛ.1 (Y.bs N inlInr_2 onePoint_2).2.2.2.2.1) _ _ (funext fun x => by
    have := congrFun (congrArg ((D.castGt (adjoinEqA D γ⁻¹) x ^ Y.w N)⁻¹ • ·) (e _ (arithmeticActionMembership (canonicalHeightsMulNonneg (inv_mem h)) x.2))) i
    simp only [← mulVec_smul, ← mulEqCastGt cn (inv_mem h) x.2, mul_inv_cancel, inlInrOnePointEq_2 cn inlInr_2 onePoint_2 (one_mem _) x.2] at this
    rw [Finset.sum_apply, Finset.sum_apply]; exact this)
include c2 in
theorem totalDegreeEqAeval_2 (h : γ ∈ D.subMembership 3) (h' : β ∈ D.subMembership 3) (hx : x ∈ D.X) (a : IsUnit A) (e : A *ᵥ sumLeIsNonarchimedean Y N γ x = A *ᵥ sumLeIsNonarchimedean Y N β x) :
    isAlgebraicIff (ZMod N) γ.1 = isAlgebraicIff (ZMod N) β.1 := by
  obtain ⟨𝒯, b, -⟩ := (Y.bs N inlInr_2 onePoint_2).2.1
  have j1Impl := pow_ne_zero (Y.w N) (valuationSubringValuation cn (canonicalHeightsMulNonneg h) hx).1
  have j2Impl := pow_ne_zero (Y.w N) (valuationSubringValuation cn (canonicalHeightsMulNonneg h') hx).1
  obtain ⟨δ, d1, d2⟩ := (b.sep _ (arithmeticActionMembership (canonicalHeightsMulNonneg h) hx) _ (arithmeticActionMembership (canonicalHeightsMulNonneg h') hx)).1 ⟨_, div_ne_zero j2Impl j1Impl, funext fun i =>
    ((div_eq_iff j2Impl).1 (congrFun (mulVec_injective_of_isUnit a e) i).symm).trans (by
      rw [sumLeIsNonarchimedean, AutomorphicForms.idealInProof, Pi.smul_apply, smul_eq_mul]; ring)⟩
  rw [inv_mul_eq_one.1 (vEqAlgebraicIndependent c2 (mul_mem (inv_mem h') (mul_mem (subMembershipLePow onePoint_2 d1) h)) hx (by
    rw [arithmeticActionIdentity, arithmeticActionIdentity, ← d2, Ab.arithmeticActionIdentity_2])), Units.val_mul, map_mul, zModEqOne d1, one_mul]
include matrixIdentityEqToP it mulBoundInProof
omit cn in
theorem subringInProof_7.submatrixIdentity (h : γ ∈ D.subMembership 3) (h' : γ' ∈ D.subMembership 3) (a : subringInProof_7 K Y c N B γ A β) (b : subringInProof_7 K Y c N B' γ' A β) :
    ∀ x ∈ D.X, B *ᵥ sumLeIsNonarchimedean Y N γ x = B' *ᵥ sumLeIsNonarchimedean Y N γ' x := fun x m => funext fun i =>
  addGtCard it (isHomogeneousIdentity mulBoundInProof inlInr_2 onePoint_2 h B i).1 (isHomogeneousIdentity mulBoundInProof inlInr_2 onePoint_2 h' B' i).1 c.ok.1 ((Ab.iffSubMembershipSubring K matrixIdentityEqToP (a i)).1 (b i)) x m
omit cn in
theorem subringInProof_7.r (h : β ∈ D.subMembership 3) (h' : β' ∈ D.subMembership 3) (a : subringInProof_7 K Y c N B γ A β) (b : subringInProof_7 K Y c N B γ A' β') :
    ∀ x ∈ D.X, A *ᵥ sumLeIsNonarchimedean Y N β x = A' *ᵥ sumLeIsNonarchimedean Y N β' x := fun x m => funext fun i =>
  addGtCard it (isHomogeneousIdentity mulBoundInProof inlInr_2 onePoint_2 h A i).1 (isHomogeneousIdentity mulBoundInProof inlInr_2 onePoint_2 h' A' i).1 c.ok.2.1 ((NhdsWithinProdEqSinPosOfPosOfLeOneTheory.submoduleEqM matrixIdentityEqToP (a i)).1 (b i)) x m
theorem subringInProof_7.det (h : γ ∈ D.subMembership 3) (a : subringInProof_7 K Y c N 1 γ A β) : IsUnit A := (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => by
  obtain ⟨v, v0, e⟩ := exists_vecMul_eq_zero_iff.2 z
  have b := a.mul matrixIdentityEqToP (of fun _ j => c.σ.symm (v j))
  have b' := a.mul matrixIdentityEqToP 0
  rw [show (of fun _ j => c.σ.symm (v j)).map c.σ * A = (0 : FlipCondition (Y.r N) ℂ).map c.σ * A from Matrix.ext fun i j => by
    simpa [mul_apply, vecMul, dotProduct] using congrFun e j] at b
  have := adjoinEqTop cn inlInr_2 onePoint_2 h (b.submatrixIdentity matrixIdentityEqToP it mulBoundInProof inlInr_2 onePoint_2 h h b')
  exact v0 (funext fun j => by simpa using congrFun₂ this j j))
theorem subringInProof_7.isUnitSubring (h : β ∈ D.subMembership 3) (a : subringInProof_7 K Y c N A γ 1 β) : IsUnit A ∧ ∀ γ β, subringInProof_7 K Y c N A γ 1 β → subringInProof_7 K Y c N 1 γ (A⁻¹.map c.σ) β := by
  obtain ⟨d, -, -, -, -, -, i⟩ := (matrixIdentityEqToP D K c).2.2.2.2.2.2.1
  have := subringInProof_7.det (c := d) cn matrixIdentityEqToP it mulBoundInProof inlInr_2 onePoint_2 h fun j => (i _ _ _).1 (a j)
  exact ⟨this, fun γ β b => by simpa only [nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 this), mul_one] using b.mul matrixIdentityEqToP A⁻¹⟩
omit it mulBoundInProof in
theorem subalgebraInProof_9.ackMembership {u} (w : IsUnit (isAlgebraicIff (ZMod N) u)) (h : β ∈ D.subMembership 3) (a : subalgebraInProof_9 K Y c N u A 1 β) : subringInProof_7 K Y c N 1 1 A 1 := fun i =>
  eventuallyMemNhdsWithinMono matrixIdentityEqToP (a.2 i) (fun _ _ => rfl) fun x m => by
    rw [inlInrOnePointEq cn inlInr_2 onePoint_2 h (one_mem _) (w.mul_right_cancel (by rw [← a.1, Units.val_one, map_one, mul_one, one_mul])) m]
omit inlInr_2 onePoint_2

theorem intermediateFieldMatrix.fderivIdentity (h : intermediateFieldMatrix K Y ζ c u) : ∃ d v, d.σ = c.σ.symm ∧ d.y = c.y' ∧ d.y' = c.y ∧ intermediateFieldMatrix K Y ζ d v ∧
    ∀ N, 0 < N → isAlgebraicIff (ZMod N) (v N) * isAlgebraicIff (ZMod N) (u N) = 1 := by
  obtain ⟨d, d1, d2, d3, -, -, i⟩ := (matrixIdentityEqToP D K c).2.2.2.2.2.2.1
  obtain ⟨v, hvImpl⟩ : ∃ v : ℕ → FlipCondition D.n ℤ, ∀ N, isAlgebraicIff (ZMod N) (v N) = (isAlgebraicIff (ZMod N) (u N))⁻¹ :=
    ⟨fun N => (isAlgebraicIff (ZMod N) (u N))⁻¹.map (Function.surjInv ZMod.intCast_surjective), fun N => Matrix.ext fun _ _ => Function.surjInv_eq _ _⟩
  have e : ∀ N, 0 < N → isAlgebraicIff (ZMod N) (v N) * isAlgebraicIff (ZMod N) (u N) = 1 := fun N a => by rw [hvImpl, nonsing_inv_mul _ (h.wr N a).1.1]
  refine ⟨d, v, d1, d2, d3, ⟨d1 ▸ c.σ.symm_apply_eq.2 h.fix.symm, fun j => (i _ _ _).1 (h.jjImpl j), subalgebraIffIdeal.2 (by
    rw [hvImpl, subalgebraIffIdeal.1 h.one, map_one, inv_one]), fun N N' a b => subalgebraIffIdeal.2 (by
      rw [hvImpl, subalgebraIffIdeal.1 (h.co N N' a b)]
      exact inv_eq_left_inv ((map_mul _ _ _).symm.trans ((transitionMapImpl b ((map_mul _ _ _).trans ((e N' a).trans (map_one _).symm))).trans
        (map_one _)))), fun N a => hvImpl N ▸ (h.wr N a).fderivIdentity, fun N a b => ?_⟩, e⟩
  obtain ⟨A, l1, l2Impl⟩ := h.prodEqZero N a b
  have k : ∀ γ ∈ D.subMembership 3, ∀ β, subalgebraInProof_9 K Y c N (u N) A γ β → subalgebraInProof_9 K Y d N (v N) (A⁻¹.map d.σ) β γ := fun γ m β r =>
    have t : subringInProof_7 K Y d N A β 1 γ := fun j => (i _ _ _).1 (r.2 j)
    ⟨(isUnitInProof_9 (h.wr N a).1).mul_right_cancel (by rw [mul_assoc, ← r.1, ← mul_assoc, mul_assoc _ (isAlgebraicIff (ZMod N) (v N)), e N a, one_mul, mul_one]),
      (t.isUnitSubring cn matrixIdentityEqToP it mulBoundInProof a b m).2 _ _ t⟩
  exact ⟨_, fun β m => (l2Impl β m).imp fun γ r => ⟨r.1, k γ r.1 β r.2⟩, fun γ m => (l1 γ m).imp fun β r => ⟨r.1, k γ m β r.2⟩⟩
omit cn it mulBoundInProof in
theorem intermediateFieldMatrix.mul (h : intermediateFieldMatrix K Y ζ c u) (h' : intermediateFieldMatrix K Y ζ d v) (e : d.y = c.y') : ∃ b, b.σ = c.σ.trans d.σ ∧ b.y = c.y ∧ b.y' = d.y' ∧
    intermediateFieldMatrix K Y ζ b fun N => v N * u N := by
  obtain ⟨b, b1Impl, b2Impl, b3Impl, -, -, -, i⟩ := (matrixIdentityEqToP D K c).2.2.2.2.2.2.2.1 d e
  refine ⟨b, b1Impl, b2Impl, b3Impl, by rw [b1Impl, RingEquiv.trans_apply, h.fix, h'.fix], fun j => i _ _ _ _ (h.jjImpl j) (h'.jjImpl j), subalgebraIffIdeal.2 (by
    rw [map_mul, subalgebraIffIdeal.1 h.one, subalgebraIffIdeal.1 h'.one, ← map_mul, mul_one]), fun N N' a b => subalgebraIffIdeal.2 (by
      rw [map_mul, map_mul, subalgebraIffIdeal.1 (h.co N N' a b), subalgebraIffIdeal.1 (h'.co N N' a b)]), fun N a => by
      rw [map_mul]; exact (h'.wr N a).mul (h.wr N a), fun N a n => ?_⟩
  obtain ⟨A, l1, l2Impl⟩ := h.prodEqZero N a n
  obtain ⟨A', m1, prodEqMul⟩ := h'.prodEqZero N a n
  have k : ∀ γ β δ, subalgebraInProof_9 K Y c N (u N) A γ β → subalgebraInProof_9 K Y d N (v N) A' β δ → subalgebraInProof_9 K Y b N (v N * u N) (A.map d.σ * A') γ δ := fun γ β δ r s =>
    ⟨by rw [map_mul, mul_assoc, r.1, ← mul_assoc, s.1, mul_assoc], fun j => i _ _ _ _ (r.2 j) (by
      have := s.2.mul matrixIdentityEqToP A j
      rwa [mul_one] at this)⟩
  exact ⟨_, fun γ m => (l1 γ m).elim fun β r => (m1 β r.1).imp fun δ s => ⟨s.1, k _ _ _ r.2 s.2⟩,
    fun δ m => (prodEqMul δ m).elim fun β s => (l2Impl β s.1).imp fun γ r => ⟨r.1, k _ _ _ r.2 s.2⟩⟩
include ofRealIdentity in
theorem mk_one (el : IsAlgebraicSubDepCondition) (c : numberFieldHeight D) (h : δ ∈ D.subMembership 3) (hy : y ∈ D.X) (e : ∀ N, 0 < N → expSym N (u N) δ.1) :
    ∃ d : numberFieldHeight D, d.σ = .refl ℂ ∧ d.y = y ∧ d.y' = arithmeticAction δ y ∧ intermediateFieldMatrix K Y ζ d u := by
  obtain ⟨d, d1, d2, d3, -, -, mulLePow⟩ := NhdsWithinProdEqSinPosOfPosOfLeOneTheory.ackMembership (K := K) matrixIdentityEqToP c (mulEqArithmeticAction (canonicalHeightsMulNonneg h)).1 hy ((mulEqArithmeticAction (canonicalHeightsMulNonneg h)).2.2 y hy)
  have j : ∀ w, ∀ f ∈ D.castGtDet, ∀ g, (∀ x ∈ D.X, g x = AutomorphicForms.idealInProof D δ w f x) → K.J d w g f := fun w f m g k =>
    mulLePow w f ((it D f).1.1 m.1 _ (arithmeticActionMembership (canonicalHeightsMulNonneg h) hy)) g (eventually_nhdsWithin_of_forall fun x hx => by
      rw [k x hx, isHomogeneousEqEval_3, Ab.arithmeticActionIdentity_59 K ofRealIdentity h hx, AutomorphicForms.idealInProof])
  have b := (Y.bs 3 three_pos dvd_rfl).2.2.2.1
  refine ⟨d, d1, d2, d3, d1 ▸ rfl, fun i => j _ _ (b i).1 _ fun x m => (existsSubringIdeal cn (b i) h m).symm,
    subalgebraIffIdeal.2 ((subalgebraIffIdeal.1 (e 3 three_pos)).trans ((zModEqOne h).trans (map_one _).symm)), fun N N' a b => subalgebraIffIdeal.2
      ((subalgebraIffIdeal.1 (e N (Nat.pos_of_dvd_of_pos b a))).trans (transitionMapImpl b (subalgebraIffIdeal.1 (e N' a))).symm),
    fun N a => subalgebraIffIdeal.1 (e N a) ▸ submoduleInProof_338 el h, fun N a n => ?_⟩
  obtain ⟨A, hA⟩ := algebraMapLeMul a n (isHomogeneousIdentity (Y := Y) mulBoundInProof a n (inv_mem h) 1)
  have k : ∀ β ∈ D.subMembership 3, subalgebraInProof_9 K Y d N (u N) A (δ⁻¹ * (β * δ)) β := fun β m => ⟨by
    rw [subalgebraIffIdeal.1 (e N a), ← map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel_left, Units.val_mul], fun i =>
      j _ _ (isHomogeneousIdentity mulBoundInProof a n m A i).1 _ fun x hx => by
        have q := arithmeticActionMembership (canonicalHeightsMulNonneg (mul_mem m h)) hx
        rw [subringEqMul_3 cn h hx, mulEqCastGt cn (mul_mem m h) hx, mulVec_smul, funext (hA _ q), ← inlInrOnePointEq_2 cn a n (one_mem _) q, ← mulVec_smul,
          ← mulEqCastGt cn (mul_mem m h) hx, one_mul]⟩
  refine ⟨A, fun γ m => ⟨_, mul_mem (mul_mem h m) (inv_mem h), ?_⟩, fun β m => ⟨_, mul_mem (inv_mem h) (mul_mem m h), k β m⟩⟩
  have := k _ (mul_mem (mul_mem h m) (inv_mem h))
  rwa [inv_mul_cancel_right, inv_mul_cancel_left] at this

end PureShimura.GaloisActionOnPoints.IsPreconnectedConnectedComponentInTheory.ValMulIsPreconnectedConnectedTheory
