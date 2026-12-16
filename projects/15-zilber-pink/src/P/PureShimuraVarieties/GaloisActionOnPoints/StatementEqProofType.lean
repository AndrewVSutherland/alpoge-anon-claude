import P.PureShimuraVarieties.GaloisActionOnPoints.MkOne
set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints
open Matrix Complex Filter Topology EqLocusMemConsSelfTheory MapTraceIntCastEqIntCastIffDvdSubTheory
open PureShimura.AutomorphicForms.P (subalgebraInProof_6 valuationSubringValuation arithmeticActionIdentity arithmeticActionEqEval arithmeticActionMembership mulEqArithmeticAction)
open MonodromyFramework.AlgImpl (canonicalHeightsMulNonneg)
open AutomorphicForms (adjoinEqA)
open SiegelModularVarieties (IdealIndRenameBindData)
open EqOfNhdsWithinFgIffTheory (eventuallyMemNhdsWithinMono mapSubMapOne powNeZeroIdeal existsSubringIdeal)
def IdealCondition_2 : Prop := ∀ (D : Dt) (K : HasDerivAtCondition D), ∃ (C : D.BaseBaseIsAlgebraicYData) (w : ℕ → ℕ), (∀ M, 0 < M → 3 ∣ M → w 3 ∣ w M ∧ BsImpl M (w M) (C.θ M)) ∧
  ∀ σ y y' u, C.SrcTgtCoreConditionToRData σ y y' u → σ (C.ζ 3) = C.ζ 3 ∧ ∃ c : numberFieldHeight D, c.σ = σ ∧ c.y = y ∧ c.y' = y' ∧ K.idealInProof_4 c (w 3) (C.θ 3) (C.θ 3)
namespace IsPreconnectedConnectedComponentInTheory
variable {D : Dt} {K : HasDerivAtCondition D} {Y : IsSymmSubCondition D} {N w : ℕ} {x y : MatrixMvPolynomialCondition D.n ℝ} {c d : numberFieldHeight D} {f g : DerivationMatrixCondition D} {ζ : ℂ} {e : FlipCondition D.n ℝ}
  {u v : ℕ → FlipCondition D.n ℤ} (cn : AutomorphicForms.BasisAevalIdentityCondition) (ofRealIdentity : ToRCondition) (matrixIdentityEqToP : LamBijectiveCondition) (it : DifferentiableAnalyticOnNhdCondition) (mulBoundInProof : AutomorphicForms.SubalgebraCastGtCondition) (c2 : F.C2Impl) (un : MatrixIsNilpotentCondition) (ixImpl : mvPolynomialInProof_2.OneCardCondition)
theorem b3Impl (Y : IsSymmSubCondition D) : BsImpl 3 (Y.w 3) (Y.η 3) := (Y.bs 3 three_pos dvd_rfl).2.1
theorem invNeZeroInvSmulSmulMap {κ : Type} {a b : κ → ℂ} : IdealIndRenameBindData a b → IdealIndRenameBindData b a := fun ⟨s, h, e⟩ => ⟨s⁻¹, inv_ne_zero h, by rw [e, inv_smul_smul₀ h]⟩
theorem mulNeZeroMulSmulMap {κ : Type} {a b c : κ → ℂ} : IdealIndRenameBindData a b → IdealIndRenameBindData b c → IdealIndRenameBindData a c := fun ⟨s, h, e⟩ ⟨t, h', e'⟩ =>
  ⟨t * s, mul_ne_zero h' h, by rw [e', e, mul_smul]⟩
include matrixIdentityEqToP
include it in
theorem move (natDegreeEqQ : ProConditionSubmoduleCondition) (boundedDegreePolynomial : ContractibleSpaceIsPreconnected) (j : K.idealInProof_4 c (Y.w 3) (Y.η 3) (Y.η 3)) (T : inrIdentitySubmodule c.σ (K.idealInProof_4 · (Y.w 3) (Y.η 3) (Y.η 3))) {ι : Type}
    [Fintype ι] (w : ι → ℕ) (F F' : ι → DerivationMatrixCondition D) (h : ∀ i, Y.w 3 ∣ w i ∧ F i ∈ D.castGtDet ∧ CardMonoCondition D (w i) (F' i) ∧ K.J c (w i) (F i) (F' i))
    (hx : x ∈ D.X) : ∃ d : numberFieldHeight D, d.σ = c.σ ∧ d.y = x ∧ K.idealInProof_4 d (Y.w 3) (Y.η 3) (Y.η 3) ∧ ∀ i, K.J d (w i) (F i) (F' i) := by
  choose n hn using fun i => (h i).1
  obtain rfl : w = fun i => Y.w 3 * n i := funext hn
  obtain ⟨b, b1Impl, -, hInlIdentity_14, -, -, i⟩ := (matrixIdentityEqToP D K c).2.2.2.2.2.2.1
  obtain ⟨G, g1, g2⟩ := natDegreeEqQ D K _ _ _ (b3Impl Y) b _ D.X ι n F' EqOfNhdsWithinFgIffTheory.submoduleInProof_117 (boundedDegreePolynomial D x hx).2.1 (fun x m => by
    obtain ⟨a, a1, a2, a3⟩ := (T x m).1
    obtain ⟨a', a4Impl, -, ackBound_2, -, -, ackBound_3⟩ := (matrixIdentityEqToP D K a).2.2.2.2.2.2.1
    exact ⟨a', by rw [a4Impl, a1, b1Impl], ackBound_2.trans a2, fun l => (ackBound_3 _ _ _).1 (a3 l)⟩) b.ok.2.1 (fun l => (i _ _ _).1 (j l)) fun l => (h l).2.2.1
  obtain ⟨a, ⟨a1, a2, a3⟩, a4Impl⟩ := g2 x hx
  obtain ⟨d, d1, d2, -, -, -, d3⟩ := (matrixIdentityEqToP D K a).2.2.2.2.2.2.1
  refine ⟨d, by rw [d1, a1, b1Impl]; rfl, d2.trans a2, fun l => (d3 _ _ _).1 (a3 l), fun l => eventuallyMemNhdsWithinMono matrixIdentityEqToP ((d3 _ _ _).1 (a4Impl l))
    ((it D _).2.2 _ _ EqOfNhdsWithinFgIffTheory.submoduleInProof_117 isPreconnected_connectedComponentIn (fun y m => ⟨(g2 y m).elim fun _ k => k.1.2.1 ▸ NhdsWithinProdEqSinPosOfPosOfLeOneTheory.differentiableAtGtTop matrixIdentityEqToP (k.2 l),
      (it D _).1.1 (h l).2.1.1 y m⟩) _ b.ok.2.1 ((NhdsWithinProdEqSinPosOfPosOfLeOneTheory.submoduleEqM matrixIdentityEqToP (g1 l)).1 ((i _ _ _).1 (h l).2.2.2))) fun _ _ => rfl⟩
theorem yMemTarget (a : K.idealInProof_4 c (Y.w 3) (Y.η 3) (Y.η 3)) (hx : x ∈ D.X) (b : IdealIndRenameBindData (Y.η 3 x) (c.σ ∘ Y.η 3 c.y)) : ∃ δ ∈ D.subMembership 3, c.y' = arithmeticAction δ x :=
  (b3Impl Y).1.elim fun _ k => (k.1.sep _ hx _ c.ok.2.1).1 (mulNeZeroMulSmulMap b (invNeZeroInvSmulSmulMap (powNeZeroIdeal matrixIdentityEqToP a)))
include cn c2
include un in
theorem statement_eq_proof_type (he : SubmoduleSpanCondition_4 D e) (a : K.idealInProof_4 c (Y.w 3) (Y.η 3) (Y.η 3)) (b : K.idealInProof_4 d (Y.w 3) (Y.η 3) (Y.η 3)) (e1 : d.σ = c.σ) (e2 : d.y = c.y)
    (e3Impl : d.y' = c.y') (k : Y.w 3 ∣ w) (h : K.J d w f g) : K.J c w f g := by
  obtain ⟨j, rfl⟩ := k
  obtain ⟨-, β, b1Impl, b2Impl, -, b4Impl⟩ := un D K _ _ _ (b3Impl Y) e c d _ he a e1 e3Impl b
  obtain rfl := vEqAlgebraicIndependent c2 b1Impl c.ok.1 (b2Impl.symm.trans e2)
  exact eventuallyMemNhdsWithinMono matrixIdentityEqToP ((b4Impl j f g).1 h) (fun x m => by rw [GaloisActionOnPoints.K.subringEqIdeal, L.idealIdentityEqOne, GaloisActionOnPoints.K.subMemIdeal cn m]) fun _ _ => rfl
include it mulBoundInProof
theorem zModIdentity_9 (inlInr_2 : 0 < N) (onePoint_2 : 3 ∣ N) (h : intermediateFieldMatrix K Y ζ d v) {A γ β} (m : γ ∈ D.subMembership 3) (m' : β ∈ D.subMembership 3) (a : subringInProof_7 K Y d N 1 1 A 1)
    (b : subringInProof_7 K Y d N 1 γ A β) : isAlgebraicIff (ZMod N) (v N) * isAlgebraicIff (ZMod N) γ.1 = isAlgebraicIff (ZMod N) β.1 * isAlgebraicIff (ZMod N) (v N) := by
  obtain ⟨A', l, -⟩ := h.prodEqZero N inlInr_2 onePoint_2
  obtain ⟨β₁, p1, p2⟩ := l 1 (one_mem _)
  obtain rfl := adjoinEqTop cn inlInr_2 onePoint_2 (one_mem _) (a.r matrixIdentityEqToP it mulBoundInProof inlInr_2 onePoint_2 (one_mem _) (one_mem _) (p2.ackMembership cn matrixIdentityEqToP inlInr_2 onePoint_2 (isUnitInProof_9 (h.wr N inlInr_2).1) p1))
  obtain ⟨β', q1Impl, q2Impl⟩ := l γ m
  rw [q2Impl.1, totalDegreeEqAeval_2 cn c2 inlInr_2 onePoint_2 m' q1Impl d.ok.1 (b.det cn matrixIdentityEqToP it mulBoundInProof inlInr_2 onePoint_2 m) (b.r matrixIdentityEqToP it mulBoundInProof inlInr_2 onePoint_2 m' q1Impl q2Impl.2 _ d.ok.1)]
include ixImpl
theorem expBound_6 (el : IsAlgebraicSubDepCondition) (existsCastSubmatrix : PlaceMaxPrimeCondition) (hk : SubgroupSubsemiringDepCondition) (mk : lieInProof) (he : SubmoduleSpanCondition_4 D e) : ∃ N₀, 0 < N₀ ∧ ∀ M (c : numberFieldHeight D), 0 < M → 3 ∣ M → c.σ ζ = ζ →
    (∀ i j, c.σ (e i j) = e i j) → inrIdentitySubmodule c.σ (K.idealInProof_4 · (Y.w 3) (Y.η 3) (Y.η 3)) → TwoFamGenSymData K Y (N₀ * M) c → ∃ u, intermediateFieldMatrix K Y ζ c u ∧ expSym M (u M) 1 := by
  obtain ⟨N₀, inlInr_2, H⟩ := mk D e he
  refine ⟨N₀, inlInr_2, fun M c M0 M3Impl z s T G => ?_⟩
  obtain ⟨ν, t, hν⟩ := hk D K _ _ _ (b3Impl Y) e c he s G.1 T
  have nu : ∀ N, 0 < N → 3 ∣ N → ∀ f f', CardMonoCondition D (Y.w N) f → D.subringInProof_4 N (Y.w N) f' → K.J c (Y.w N) f f' → ∀ γ ∈ D.subMembership 3, ∀ β,
      ν N (algebraMapIffMul γ) = algebraMapIffMul β → K.J c (Y.w N) (AutomorphicForms.idealInProof D γ (Y.w N) f) (AutomorphicForms.idealInProof D β (Y.w N) f') := fun N a b f f' => by
    obtain ⟨j, k⟩ := (Y.bs N a b).1
    rw [k]
    intro p q r γ m β i
    have := hν N j f f' _ a b ((el D).2.2.1 γ m) p q r
    rwa [i, EqOfNhdsWithinFgIffTheory.idealEqSubring, EqOfNhdsWithinFgIffTheory.idealEqSubring] at this
  have oneLtValuation : ∀ N, 0 < N → 3 ∣ N → ∀ A B, subringInProof_7 K Y c N A 1 B 1 → ∀ γ ∈ D.subMembership 3, ∀ β ∈ D.subMembership 3, ν N (algebraMapIffMul γ) = algebraMapIffMul β → subringInProof_7 K Y c N A γ B β :=
    fun N a b A B p γ m β m' i l => eventuallyMemNhdsWithinMono matrixIdentityEqToP (nu N a b _ _ (EqOfNhdsWithinFgIffTheory.finrankLeMinpoly cn mulBoundInProof ixImpl a (isHomogeneousIdentity mulBoundInProof a b (one_mem _) A l) m).2
      (isHomogeneousIdentity mulBoundInProof a b (one_mem _) B l) (p l) γ m β i) (fun x q => by rw [subringEqMul_3 cn m q, one_mul]) fun x q => by rw [subringEqMul_3 cn m' q, one_mul]
  obtain ⟨u, u1, primrecGtUnpair, wittVector⟩ := H M ν M0 M3Impl t fun γ m => by
    have a := mul_pos inlInr_2 M0
    have b := M3Impl.mul_left N₀
    obtain ⟨τ, mvPowerSeriesConstantCoeff_5, p⟩ := G.2 _ b dvd_rfl
    have q : ∀ γ ∈ D.subMembership 3, subringInProof_7 K Y c (N₀ * M) 1 γ (τ • 1) γ := fun γ m l =>
      eventuallyMemNhdsWithinMono matrixIdentityEqToP (p γ m l) (fun x _ => by rw [one_mulVec]; rfl) fun x _ => by rw [smul_mulVec, one_mulVec]; rfl
    obtain ⟨β, b1Impl, b2Impl⟩ := (t.int _ a b γ m).1
    have := totalDegreeEqAeval_2 cn c2 a b m b1Impl c.ok.1 ((q γ m).det cn matrixIdentityEqToP it mulBoundInProof a b m)
      ((q γ m).r matrixIdentityEqToP it mulBoundInProof a b m b1Impl (oneLtValuation _ a b _ _ (q 1 (one_mem _)) γ m β b1Impl b2Impl) _ c.ok.1)
    exact ⟨β * γ⁻¹, ratLog (mul_mem b1Impl (inv_mem m)) (by
      rw [Units.val_mul, map_mul, ← this, ← map_mul, Units.mul_inv, map_one]), by rw [inv_mul_cancel_right, b2Impl]⟩
  have wr : ∀ N, 0 < N → submoduleInProof_53 (isAlgebraicIff (ZMod N) (u N)) := fun N a => subDivisibility_3.2 ⟨(wittVector N a).2.1.elim fun v k =>
    (isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse ((map_mul _ _ _).symm.trans ((subalgebraIffIdeal.1 k).trans (map_one _)))), (wittVector N a).1⟩
  refine ⟨u, ⟨z, G.1, subalgebraIffIdeal.2 ((subalgebraIffIdeal.1 (primrecGtUnpair 3 M M0 M3Impl)).trans (transitionMapImpl M3Impl (subalgebraIffIdeal.1 u1))), primrecGtUnpair, wr, fun N a b => ?_⟩, u1⟩
  have cg : ∀ γ ∈ D.subMembership 3, ∀ β, ν N (algebraMapIffMul γ) = algebraMapIffMul β → isAlgebraicIff (ZMod N) (u N) * isAlgebraicIff (ZMod N) γ.1 = isAlgebraicIff (ZMod N) β.1 * isAlgebraicIff (ZMod N) (u N) := fun γ m β i => by
    rw [← map_mul, ← map_mul]; exact subalgebraIffIdeal.1 ((wittVector N a).2.2 γ m β b i)
  have pairIdentity := (Y.bs N a b).2.1.2.2.1
  have : ∀ i, ∃ F, D.subringInProof_4 N (Y.w N) F ∧ K.J c (Y.w N) F (Y.η N · i) := fun i => by
    obtain ⟨j, k⟩ := (Y.bs N a b).1
    have := (existsCastSubmatrix D K _ _ _ (b3Impl Y) e c he s G.1 T).1 j (Y.η N · i)
    rw [← k] at this
    obtain ⟨F, p, q⟩ := (this (EqOfNhdsWithinFgIffTheory.finrankLeMinpoly cn mulBoundInProof ixImpl a (pairIdentity i) (one_mem _)).2).2
    refine ⟨F, ⟨p.1, fun γ m y hy => ?_⟩, q⟩
    have maxLeMaxRightMap := subMembershipLePow b m
    obtain ⟨β, b1Impl, b2Impl⟩ := (t.int N a b γ maxLeMaxRightMap).1
    have := addGtCard it p.1 (((mulBoundInProof D).2.2 γ _ _ (canonicalHeightsMulNonneg m)).1 p.1) c.ok.1 ((Ab.iffSubMembershipSubring K matrixIdentityEqToP q).1 (eventuallyMemNhdsWithinMono matrixIdentityEqToP (nu N a b _ _ p (pairIdentity i) q γ maxLeMaxRightMap β b2Impl)
      (fun _ _ => rfl) fun x r => existsSubringIdeal cn (pairIdentity i) (ratLog b1Impl ((isUnitInProof_9 (wr N a).1).mul_right_cancel (by
        rw [← cg γ maxLeMaxRightMap β b2Impl, zModEqOne m, mul_one, one_mul]))) r)) y hy
    rw [this]; exact (mul_div_cancel₀ _ (pow_ne_zero _ (valuationSubringValuation cn (canonicalHeightsMulNonneg m) hy).1)).symm
  choose F f1 f2 using this
  obtain ⟨A, hA⟩ := algebraMapLeMul a b f1
  have p : subringInProof_7 K Y c N A 1 1 1 := fun l => eventuallyMemNhdsWithinMono matrixIdentityEqToP (f2 l) (fun x q => by rw [inlInrOnePointEq_2 cn a b (one_mem _) q, hA x q])
    fun x q => by rw [inlInrOnePointEq_2 cn a b (one_mem _) q, one_mulVec]
  have q := oneLtValuation N a b _ _ ((p.isUnitSubring cn matrixIdentityEqToP it mulBoundInProof a b (one_mem _)).2 _ _ p)
  refine ⟨_, fun γ m => (t.int N a b γ m).1.imp fun β r => ⟨r.1, cg γ m β r.2, q γ m β r.1 r.2⟩, fun β m => ?_⟩
  obtain ⟨γ, g1, δ, g2, continuousLinearMapInProof⟩ := (t.int N a b β m).2
  have r : isAlgebraicIff (ZMod N) (δ * β).1 = isAlgebraicIff (ZMod N) β.1 := by rw [Units.val_mul, map_mul, zModEqOne g2, one_mul]
  have m' := mul_mem (subMembershipLePow b g2) m
  exact ⟨γ, g1, r ▸ cg γ g1 _ continuousLinearMapInProof, fun l => eventuallyMemNhdsWithinMono matrixIdentityEqToP (q γ g1 _ m' continuousLinearMapInProof l) (fun _ _ => rfl) fun x hx => by rw [inlInrOnePointEq cn a b m' m r hx]⟩

include ofRealIdentity un
theorem idealCondition_22 (addBound_3 : F.LieSubmoduleCondition) (valuationLePow : ExistsPowMemOfRelIndexNeZeroNeOrEqTheory.AnalyticOnNhdMetricCondition) (epImpl : IsAlgebraicSubringCondition_2) (epsilonMulVecMulVec : OfRealCondition) (el : IsAlgebraicSubDepCondition) (natDegreeEqQ : ProConditionSubmoduleCondition) (boundedDegreePolynomial : ContractibleSpaceIsPreconnected) (nm : PtsTailGtCondition) (cjImpl : IsAlgebraicCondition_4) (existsCastSubmatrix : PlaceMaxPrimeCondition)
    (hk : SubgroupSubsemiringDepCondition) (mk : lieInProof) : IdealCondition_2 := fun D K => by
  obtain ⟨Y⟩ := nm D
  obtain ⟨e, he, singleIdentity, -⟩ := epImpl D
  obtain ⟨N₁, ι, _, γ, n1, gcdInProof_2, zeroLocusGt⟩ := existsMemPtsSubMembership addBound_3 valuationLePow epImpl epsilonMulVecMulVec D
  choose N₀ n0 X using fun ζ => expBound_6 (K := K) (Y := Y) (ζ := ζ) cn matrixIdentityEqToP it mulBoundInProof c2 ixImpl el existsCastSubmatrix hk mk he
  choose! ξ hAlgebraMapEqIsLocalization finiteIndexInProof_36 using cjImpl D K Y
  obtain ⟨sqrtInProof_25, z1Impl, z2Impl⟩ := monicEqAlgebraMap (insert (ξ (N₀ 0 * 3)) (Set.range fun p : Fin D.n × Fin D.n => (e p.1 p.2 : ℂ)))
    ((Set.finite_range _).insert _) (by
      rintro _ (rfl | ⟨p, rfl⟩)
      exacts [hAlgebraMapEqIsLocalization _ (mul_pos (n0 0) three_pos), (singleIdentity _ _).algebraMap])
  have hz : ∀ M, ∃ ζ, (M = 3 → ζ = sqrtInProof_25) ∧ (0 < M → IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → σ sqrtInProof_25 = sqrtInProof_25 ∧ σ (ξ (N₀ 0 * M)) = ξ (N₀ 0 * M)) :=
    fun M => by
      by_cases h : M = 3
      · exact ⟨sqrtInProof_25, fun _ => rfl, fun _ => ⟨z1Impl, fun σ k => ⟨k, h ▸ z2Impl σ k _ (.inl rfl)⟩⟩⟩
      rcases M.eq_zero_or_pos with rfl | M0
      · exact ⟨0, fun k => absurd k h, fun k => absurd k (lt_irrefl 0)⟩
      obtain ⟨ζ, a, b⟩ := monicEqAlgebraMap {sqrtInProof_25, ξ (N₀ 0 * M)} (Set.toFinite _) (by
        rintro _ (rfl | rfl)
        exacts [z1Impl, hAlgebraMapEqIsLocalization _ (mul_pos (n0 0) M0)])
      exact ⟨ζ, fun k => absurd k h, fun _ => ⟨a, fun σ k => ⟨b σ k _ (.inl rfl), b σ k _ (.inr rfl)⟩⟩⟩
  choose ζ powMemAddSubmonoid finCasesExacts using hz
  obtain rfl := powMemAddSubmonoid 3 rfl
  have tt : ∀ {σ N}, inrIdentitySubmodule σ (TwoFamGenSymData K Y N) → inrIdentitySubmodule σ (K.idealInProof_4 · (Y.w 3) (Y.η 3) (Y.η 3)) := fun T y m =>
    ⟨(T y m).1.imp fun _ k => ⟨k.1, k.2.1, k.2.2.1⟩, (T y m).2.imp fun _ k => ⟨k.1, k.2.1, k.2.2.1⟩⟩
  have SubmonoidSubmoduleCondition : ∀ M (σ : ℂ ≃+* ℂ), 0 < M → 3 ∣ M → σ (ζ M) = ζ M → ∀ y ∈ D.X, ∃ c u, c.σ = σ ∧ c.y = y ∧ intermediateFieldMatrix K Y (ζ 3) c u ∧ expSym M (u M) 1 ∧
      IdealIndRenameBindData (σ ∘ Y.η M y) (Y.η M c.y') := fun M σ a b s y m => by
    have T := finiteIndexInProof_36 _ (mul_pos (n0 0) a) σ ((finCasesExacts M a).2 σ s).2
    obtain ⟨c, rfl, rfl, G⟩ := (T y m).1
    obtain ⟨u, u1, primrecGtUnpair⟩ := X 0 M c a b (map_zero _) (fun i j => z2Impl _ ((finCasesExacts M a).2 _ s).1 _ (.inr ⟨(i, j), rfl⟩)) (tt T) G
    obtain ⟨t, t0, p⟩ := G.2 M b (dvd_mul_left _ _)
    have pairIdentity := (Y.bs M a b).2.1.2.2.1
    exact ⟨c, u, rfl, rfl, { u1 with fix := ((finCasesExacts M a).2 _ s).1 }, primrecGtUnpair, invNeZeroInvSmulSmulMap (mulNeZeroMulSmulMap ⟨t, t0, rfl⟩ (powNeZeroIdeal matrixIdentityEqToP (θ' := fun x => t • Y.η M x)
      fun i => eventuallyMemNhdsWithinMono matrixIdentityEqToP (p 1 (one_mem _) i) (fun x q => existsSubringIdeal cn (pairIdentity i) (one_mem _) q) fun x q =>
        congrArg (t * ·) (existsSubringIdeal cn (pairIdentity i) (one_mem _) q)))⟩
  have QuotientSetoidCarrier : ∀ {c d u v} M, 0 < M → 3 ∣ M → intermediateFieldMatrix K Y (ζ 3) c u → intermediateFieldMatrix K Y (ζ 3) d v → ∀ A (β : ι → memPts D.n), subringInProof_7 K Y d (N₁ * M) 1 1 A 1 →
      (∀ i, β i ∈ D.subMembership 3 ∧ subalgebraInProof_9 K Y c _ (u (N₁ * M)) A (γ i) (β i) ∧ subringInProof_7 K Y d _ 1 (γ i) A (β i)) → expSym M (u M) (v M) :=
    fun M a b p q A β r s => have a' := mul_pos n1 a
      subalgebraIffIdeal.2 (((subalgebraIffIdeal.1 (p.co M _ a' (dvd_mul_left _ _))).trans (subalgebraIffIdeal.1 (zeroLocusGt M _ _ (p.wr _ a') (q.wr _ a') fun i => ⟨_, (s i).2.1.1,
        zModIdentity_9 cn matrixIdentityEqToP it mulBoundInProof c2 a' (b.mul_left _) q (gcdInProof_2 i) (s i).1 r (s i).2.2⟩))).trans (subalgebraIffIdeal.1 (q.co M _ a' (dvd_mul_left _ _))).symm)
  have SubgroupZModCondition : ∀ {c u} N, 0 < N → 3 ∣ N → intermediateFieldMatrix K Y (ζ 3) c u → ∃ A, ∃ β : ι → memPts D.n, subringInProof_7 K Y c N 1 1 A 1 ∧
      ∀ i, β i ∈ D.subMembership 3 ∧ subalgebraInProof_9 K Y c N (u N) A (γ i) (β i) := fun N a b p => by
    obtain ⟨A, l, -⟩ := p.prodEqZero N a b
    choose β hβ using fun i => l _ (gcdInProof_2 i)
    exact ⟨A, β, (l 1 (one_mem _)).elim fun _ k => k.2.ackMembership cn matrixIdentityEqToP a b (isUnitInProof_9 (p.wr N a).1) k.1, hβ⟩
  have SubringPullCondition_2 : ∀ {c u}, c.σ = .refl ℂ → intermediateFieldMatrix K Y (ζ 3) c u → ∃ δ ∈ D.subMembership 3, c.y' = arithmeticAction δ c.y ∧ ∀ N, 0 < N → expSym N (u N) δ.1 :=
    fun {c u} s p => by
      obtain ⟨δ, d1, d2⟩ := yMemTarget matrixIdentityEqToP p.jjImpl c.ok.1 ⟨1, one_ne_zero, by rw [s, one_smul]; rfl⟩
      obtain ⟨d, e1, e2, e3Impl, q⟩ := mk_one (K := K) (Y := Y) (ζ := ζ 3) (u := fun _ => δ.1) cn ofRealIdentity matrixIdentityEqToP it mulBoundInProof el c d1 c.ok.1
        fun _ _ => subalgebraIffIdeal.2 rfl
      refine ⟨δ, d1, d2, fun N a => ?_⟩
      have a' := mul_pos three_pos a
      have b := dvd_mul_right 3 N
      obtain ⟨A, β, r, t⟩ := SubgroupZModCondition _ (mul_pos n1 a') (b.mul_left N₁) p
      have k := fun {f g} => statement_eq_proof_type (f := f) (g := g) cn matrixIdentityEqToP c2 un he q.jjImpl p.jjImpl (s.trans e1.symm) e2.symm (d2.trans e3Impl.symm)
        (Y.bs _ (mul_pos n1 a') (b.mul_left N₁)).1
      exact subalgebraIffIdeal.2 ((subalgebraIffIdeal.1 (p.co N _ a' (dvd_mul_left _ _))).trans (transitionMapImpl (dvd_mul_left _ _) (subalgebraIffIdeal.1
        (QuotientSetoidCarrier _ a' b p q A β (fun l => k (r l)) fun i => ⟨(t i).1, (t i).2, fun l => k ((t i).2.2 l)⟩))))
  have MeasurableSpaceMeasureCondition : ∀ {c d u v} M, 0 < M → 3 ∣ M → d.σ = c.σ → d.y = c.y → intermediateFieldMatrix K Y (ζ 3) c u → intermediateFieldMatrix K Y (ζ 3) d v → expSym M (v M) (u M) →
      IdealIndRenameBindData (Y.η M c.y') (Y.η M d.y') := fun {c d u v} M a b s t p q k => by
    obtain ⟨i, u', i1Impl, i2Impl, i3Impl, i4Impl, powBoundInProof_12⟩ := p.fderivIdentity cn matrixIdentityEqToP it mulBoundInProof
    obtain ⟨j, j1Impl, j2Impl, hValuationSubringGtPowerSeries, hPowerSeriesGt⟩ := i4Impl.mul matrixIdentityEqToP q (t.trans i3Impl.symm)
    obtain ⟨δ, d1, d2, d3⟩ := SubringPullCondition_2 (by rw [j1Impl, i1Impl, s]; exact c.σ.symm_trans_self) hPowerSeriesGt
    exact (Y.bs M a b).2.1.1.elim fun _ r => (r.1.sep _ c.ok.2.1 _ d.ok.2.1).2 ⟨δ, ratLog d1 (by
      rw [← subalgebraIffIdeal.1 (d3 M a), map_mul, subalgebraIffIdeal.1 k, mul_eq_one_comm.1 (powBoundInProof_12 M a)]), by rw [← hValuationSubringGtPowerSeries, d2, j2Impl, i2Impl]⟩
  choose! 𝒯 degreeEqSum_2 using fun M a b => (Y.bs M a b).2.1.1
  refine ⟨⟨Y.r, Y.η, 𝒯, ζ, fun σ y y' u => ∃ c : numberFieldHeight D, c.σ = σ ∧ c.y = y ∧ c.y' = y' ∧ intermediateFieldMatrix K Y (ζ 3) c u,
    fun M a b => ⟨(degreeEqSum_2 M a b).1, (finCasesExacts M a).1⟩, ?_, fun M σ a b s => ⟨fun y m => ?_, ?_⟩, fun y m y' u => ⟨?_, ?_⟩, ?_, ?_, ?_⟩, Y.w,
    fun M a b => ⟨(Y.bs M a b).1, (Y.bs M a b).2.1⟩, ?_⟩
  · rintro _ _ _ u ⟨c, rfl, rfl, rfl, p⟩
    exact ⟨c.ok.1, c.ok.2.1, p.one, p.co, fun N a => (subDivisibility_3.1 (p.wr N a)).2⟩
  · obtain ⟨c, u, p1, p2, p3Impl, primrecGtPair, -⟩ := SubmonoidSubmoduleCondition M σ a b s y m
    exact ⟨_, u, ⟨c, p1, p2, rfl, p3Impl⟩, primrecGtPair⟩
  · rintro _ _ v ⟨d, rfl, rfl, rfl, q⟩ k
    obtain ⟨c, u, p1, p2, p3Impl, primrecGtPair, primrecGt⟩ := SubmonoidSubmoduleCondition M _ a b s _ d.ok.1
    exact ⟨d.ok.1, d.ok.2.1, mulNeZeroMulSmulMap primrecGt (MeasurableSpaceMeasureCondition M a b p1.symm p2.symm p3Impl q (subalgebraIffIdeal.2 ((subalgebraIffIdeal.1 k).trans (subalgebraIffIdeal.1 primrecGtPair).symm)))⟩
  · rintro ⟨c, s, rfl, rfl, p⟩
    exact SubringPullCondition_2 s p
  · rintro ⟨δ, d1, rfl, d2⟩
    obtain ⟨c, -⟩ := SubmonoidSubmoduleCondition 3 (.refl ℂ) three_pos dvd_rfl rfl y m
    exact mk_one cn ofRealIdentity matrixIdentityEqToP it mulBoundInProof el c d1 m d2
  · rintro _ _ _ u ⟨c, rfl, rfl, rfl, p⟩
    obtain ⟨d, v, i1Impl, i2Impl, i3Impl, i4Impl, powBoundInProof_12⟩ := p.fderivIdentity cn matrixIdentityEqToP it mulBoundInProof
    exact ⟨v, ⟨d, i1Impl, i2Impl, i3Impl, i4Impl⟩, fun N a => subalgebraIffIdeal.2 (by rw [map_mul, map_one, powBoundInProof_12 N a])⟩
  · rintro _ _ _ _ _ u v ⟨c, rfl, rfl, rfl, p⟩ ⟨d, rfl, t, rfl, q⟩
    exact p.mul matrixIdentityEqToP q t
  · rintro M _ _ _ u a b ⟨c, rfl, rfl, rfl, p⟩
    have a' := mul_pos n1 a
    have b' := b.mul_left N₁
    obtain ⟨A₀, -, r₀, -⟩ := SubgroupZModCondition M a b p
    obtain ⟨A, β, r, t⟩ := SubgroupZModCondition _ a' b' p
    refine ⟨A₀, ((isUnit_iff_isUnit_det _).1 (r₀.det cn matrixIdentityEqToP it mulBoundInProof a b (one_mem _))).ne_zero, fun x m => ?_⟩
    have o := one_mem (D.subMembership 3)
    obtain ⟨d, d1, d2, d3, mulLePow⟩ := move matrixIdentityEqToP it natDegreeEqQ boundedDegreePolynomial p.jjImpl (tt (finiteIndexInProof_36 _ (mul_pos (n0 0) three_pos) _ (z2Impl _ p.fix _ (.inl rfl))))
      (ι := Fin (Y.r M) ⊕ Option ι × Fin (Y.r (N₁ * M))) (Sum.elim (fun _ => Y.w M) fun _ => Y.w (N₁ * M))
      (Sum.elim (fun l x => ((1 : FlipCondition _ ℂ) *ᵥ sumLeIsNonarchimedean Y M 1 x) l) fun l x => ((1 : FlipCondition _ ℂ) *ᵥ sumLeIsNonarchimedean Y _ (l.1.elim 1 γ) x) l.2)
      (Sum.elim (fun l x => (A₀ *ᵥ sumLeIsNonarchimedean Y M 1 x) l) fun l x => (A *ᵥ sumLeIsNonarchimedean Y _ (l.1.elim 1 β) x) l.2) (by
        rintro (l | ⟨_ | i, l⟩)
        · exact ⟨(Y.bs M a b).1, (isHomogeneousIdentity mulBoundInProof a b o 1 l).1, (EqOfNhdsWithinFgIffTheory.finrankLeMinpoly cn mulBoundInProof ixImpl a (isHomogeneousIdentity mulBoundInProof a b o _ l) o).2, r₀ l⟩
        · exact ⟨(Y.bs _ a' b').1, (isHomogeneousIdentity mulBoundInProof a' b' o 1 l).1, (EqOfNhdsWithinFgIffTheory.finrankLeMinpoly cn mulBoundInProof ixImpl a' (isHomogeneousIdentity mulBoundInProof a' b' o _ l) o).2, r l⟩
        · exact ⟨(Y.bs _ a' b').1, (isHomogeneousIdentity mulBoundInProof a' b' (gcdInProof_2 i) 1 l).1, (EqOfNhdsWithinFgIffTheory.finrankLeMinpoly cn mulBoundInProof ixImpl a' (isHomogeneousIdentity mulBoundInProof a' b' (t i).1 _ l) o).2, (t i).2.2 l⟩) m
    obtain ⟨c₁, v₁, p1, p2, p3Impl, -⟩ := SubmonoidSubmoduleCondition 3 _ three_pos dvd_rfl p.fix x m
    obtain ⟨δ, e1, e2⟩ := yMemTarget matrixIdentityEqToP d3 c₁.ok.2.1 (by rw [d1, d2, ← p1, ← p2]; exact powNeZeroIdeal matrixIdentityEqToP p3Impl.jjImpl)
    obtain ⟨n, n2Impl, toNNRealSubmodule, powBoundInProof_3, addLePow⟩ := mk_one (K := K) (Y := Y) (ζ := ζ 3) (u := fun _ => δ.1) cn ofRealIdentity matrixIdentityEqToP it mulBoundInProof el c e1 c₁.ok.2.1
      fun _ _ => subalgebraIffIdeal.2 rfl
    obtain ⟨j, j1Impl, j2Impl, hValuationSubringGtPowerSeries, hPowerSeriesGt⟩ := p3Impl.mul matrixIdentityEqToP addLePow toNNRealSubmodule
    replace j1Impl : j.σ = c.σ := by rw [j1Impl, n2Impl, p1]; rfl
    replace hValuationSubringGtPowerSeries : d.y' = j.y' := e2.trans (hValuationSubringGtPowerSeries.trans powBoundInProof_3).symm
    have k := fun {f g} => statement_eq_proof_type (f := f) (g := g) cn matrixIdentityEqToP c2 un he hPowerSeriesGt.jjImpl d3 (d1.trans j1Impl.symm) (d2.trans (j2Impl.trans p2).symm) hValuationSubringGtPowerSeries
      (Y.bs _ a' b').1
    have q := subalgebraIffIdeal.1 (QuotientSetoidCarrier M a b p hPowerSeriesGt A β (fun l => k (mulLePow (.inr (none, l)))) fun i => ⟨(t i).1, (t i).2, fun l => k (mulLePow (.inr (some i, l)))⟩)
    refine ⟨⟨_, _, ⟨j, j1Impl, j2Impl.trans p2, rfl, hPowerSeriesGt⟩, subalgebraIffIdeal.2 q.symm⟩, ?_⟩
    rintro _ v ⟨i, i1Impl, i2Impl, rfl, i3Impl⟩ i4Impl
    obtain ⟨s, s0, s1⟩ := MeasurableSpaceMeasureCondition M a b (i1Impl.trans j1Impl.symm) (i2Impl.trans (j2Impl.trans p2).symm) hPowerSeriesGt i3Impl (subalgebraIffIdeal.2 ((subalgebraIffIdeal.1 i4Impl).trans q))
    have := powNeZeroIdeal matrixIdentityEqToP (θ := fun x => (1 : FlipCondition _ ℂ) *ᵥ sumLeIsNonarchimedean Y M 1 x) (θ' := fun x => A₀ *ᵥ sumLeIsNonarchimedean Y M 1 x) fun l => mulLePow (.inl l)
    simp only [one_mulVec, inlInrOnePointEq_2 cn a b (one_mem _) d.ok.1, inlInrOnePointEq_2 cn a b (one_mem _) d.ok.2.1] at this
    rw [d1, d2, hValuationSubringGtPowerSeries] at this
    exact mulNeZeroMulSmulMap (invNeZeroInvSmulSmulMap this) ⟨s, s0, by rw [s1, mulVec_smul]⟩
  · rintro _ _ _ u ⟨c, rfl, rfl, rfl, p⟩
    exact ⟨p.fix, c, rfl, rfl, rfl, p.jjImpl⟩
omit cn ofRealIdentity matrixIdentityEqToP it mulBoundInProof c2 un ixImpl in
theorem canonInProof (ch : AnalyticAtIsLinearMapCondition) (h : IdealCondition_2) : RCondition := fun D => (ch D).elim fun K => (h D K).elim fun C _ => ⟨C⟩

end IsPreconnectedConnectedComponentInTheory
end PureShimura.GaloisActionOnPoints
