import P.SiegelSubdomainBounds.SubdomainZilberPink.AMemRange

set_option autoImplicit false
namespace SubdomainZilberPink.Top
open Matrix SubdomainZilberPink.ColIdentityBallData Set
open SiegelModularVarieties hiding ClosedImpl ClosedCondition monotoneInProof_2 dim polynomialMvPolynomial_2 ClosedConditionCondition ClosedConditionCondition_2 ClosedConditionCondition_3 formsImpl ArithmeticActionCondition IsFormImpl OpensDifferentiableAtToMulData
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → Pt g → Pt g} {j : G → Pt g → ℂ} {w : ℕ}

open SubdomainZilberPink.IsDomainHenselianLocalRingCondition

theorem mulIdentity_12 (A B : matrixSymplecticGroup g ℤ) : derivationInProof (A * B) = derivationInProof A * derivationInProof B := by
  simpa [derivationInProof] using Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)

theorem arithmeticActionEqLinearMap (hL2 : TendstoFilterCondition) (τ : Pt g) : arithmeticActionImpl (1 : submoduleAddSubmonoid g).1 τ = τ := by
  rw [(hL2 g).1, show derivationInProof ((1 : submoduleAddSubmonoid g) : matrixSymplecticGroup g ℤ) = 1 by simp [derivationInProof]]
  exact ((hL2 g).2.2.1 τ).1

theorem arithmeticActionMembership (hL2 : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl γ.1 τ ∈ pNeEval g := by
  obtain ⟨hq, hspImpl, -, hα⟩ := hL2 g
  rw [hq]
  exact ((hα _ (hspImpl γ).1).2 τ hτ).1

theorem arithmeticActionIdentity_12 (hL2 : TendstoFilterCondition) (δ γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl (δ * γ).1 τ = arithmeticActionImpl δ.1 (arithmeticActionImpl γ.1 τ) := by
  obtain ⟨hq, hspImpl, -, hα⟩ := hL2 g
  simp only [hq]
  rw [show (δ * γ).1 = δ.1 * γ.1 from rfl, mulIdentity_12]
  exact ((hα _ (hspImpl γ).1).2 τ hτ).2.2 _ (hspImpl δ).1

theorem arithmeticActionIdentity_28 (hL2 : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl (-γ.1) τ = arithmeticActionImpl γ.1 τ := by
  obtain ⟨hq, hspImpl, h1, hα⟩ := hL2 g
  have hm : (-1 : matrixSymplecticGroup g ℚ) ∈ symplecticGroup (Fin g) ℚ :=
    SymplecticGroup.neg_mem (one_mem _)
  have e : derivationInProof (-γ.1) = -1 * derivationInProof γ.1 := by
    rw [neg_one_mul]
    exact Matrix.map_neg _ Int.cast_neg _
  rw [hq, hq, e, ((hα _ (hspImpl γ).1).2 τ hτ).2.2 _ hm]
  exact (h1 _).2

theorem denIdentity_2 (γ : matrixSymplecticGroup g ℤ) (τ : Pt g) : den (-γ) τ = -den γ τ := by
  ext i j; simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Matrix.add_apply]; ring

theorem arithmeticActionIdentity_2 (l2Impl : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) {τ : Pt g} (h : τ ∈ pNeEval g) : arithmeticActionImpl (γ⁻¹).1 (arithmeticActionImpl γ.1 τ) = τ := by
  rw [← arithmeticActionIdentity_12 l2Impl _ _ h, inv_mul_cancel, arithmeticActionEqLinearMap l2Impl]

structure subgroupRingAut : Prop where
  l1 : coefficientNormImpl
  l2Impl : TendstoFilterCondition
  logLeMul : ModelSequenceOfBlowupsCondition
  dimInProof_5 : LieSubmoduleSubmoduleCondition_3
  mulVecLinArithmeticAction : SymplecticGroupSubDepCondition
  a2 : submoduleMatrix_4
  fkImpl : IsCompactRelBoundCondition
  alg : LieSubmoduleSubmoduleCondition_6
  t0 : LieArithmeticActionCondition
  n1 : F.submoduleMatrix
  n2Impl : F.submoduleMatrix_16
  q : F.SubgroupClosedCondition
  zp : ∀ g, PrimesPminLogPminData fun M => ∃ 𝒯, MatrixZModCondition g M 𝒯 ∧ F.EmptyClosedUnionDimData (pNeEval g) (univSubgroup M) ∧
    F.ClosedConditionIsLeastCondition (pNeEval g) (univSubgroup M) (SiegelModularVarieties.ArithmeticActionCondition (adjoinLeSubmodule g M)) ∧ SiegelModularVarieties.ClosedConditionCondition_2 (univSubgroup M) (adjoinLeSubmodule g M)

theorem isDedekindDomainNeIsIntegral (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (del : LieCoreConditionCondition) (d : BaseRedAlgebraMapOnFunData 𝔥 a j w) :
    PrimesPminLogPminData fun M => ∀ 𝒯, MatrixZModCondition g M 𝒯 → ∃ G₀, mvPolynomialInProof_2 𝔥 a j w G₀ M 𝒯 := by
  obtain ⟨τ₀, h₀⟩ := d.ne
  obtain ⟨M₀, m0, hd⟩ := del g 𝔥 τ₀ (subIff_2 l1 d h₀)
  obtain ⟨G₀, N, n1, n2Impl, toNNRealSubmodule, powBoundInProof_3, addLePow⟩ := d.arith
  refine ⟨M₀ * N, Nat.mul_pos m0 toNNRealSubmodule, fun M _ hM 𝒯 l => ⟨G₀, d, l, n1, n2Impl, powBoundInProof_3, fun δ hδ τ h h' => ?_⟩⟩
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := l
  obtain ⟨t, t1, t2⟩ : ∃ t : submoduleAddSubmonoid g, CoreCondition (2 * M) t.1 1 ∧ ∀ σ ∈ pNeEval g, arithmeticActionImpl t.1 σ = arithmeticActionImpl δ.1 σ ∧
      (den t.1 σ).det ^ 2 = (den δ.1 σ).det ^ 2 := by
    rcases hB.idealIdentity_2 δ hδ with u | u
    · exact ⟨δ, u, fun _ _ => ⟨rfl, rfl⟩⟩
    refine ⟨⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩, fun p q => ?_, fun σ v => ⟨arithmeticActionIdentity_28 l2Impl δ v, ?_⟩⟩
    · have e : (-δ.1 - 1) p q = -((δ.1 - -1) p q) := by
        simp only [Matrix.sub_apply, Matrix.neg_apply]
        ring
      exact e.symm ▸ dvd_neg.2 (u p q)
    · show (den (-δ.1) σ).det ^ 2 = _
      rw [denIdentity_2, det_neg, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul]
  have natDegreeBound : ∀ n : ℕ, n ∣ M₀ * N → CoreCondition n t.1 1 := fun n u p q =>
    (Int.natCast_dvd_natCast.2 ((u.trans hM).mul_left 2)).trans (t1 p q)
  obtain ⟨γ, u, v⟩ := addLePow t (natDegreeBound N (dvd_mul_left _ _)) (hd t (natDegreeBound M₀ (dvd_mul_right _ _)) τ h ((t2 τ h.1).1.symm ▸ h'))
  exact ⟨γ, u, fun σ x => ⟨(v σ x).1.trans (t2 σ x.1).1, by
    rw [(v σ x).2, ← pow_mul, mul_comm w, pow_mul, (t2 σ x.1).2, ← pow_mul]⟩⟩

theorem finiteRangeOutMem (d : BaseRedAlgebraMapOnFunData 𝔥 a j w) {Λ : Subgroup G} (singleMembership : Λ.FiniteIndex) {W : Set (Pt g)} (h : W ⊆ existsSurjectiveMapRingHom 𝔥)
    (hW : ∀ s ∈ Λ, ∀ τ ∈ W, a s τ ∈ W) (Γ : Subgroup G) : {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite := by
  refine (finite_range fun q : G ⧸ Λ => a q.out '' W).subset ?_
  rintro _ ⟨γ, -, rfl⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul Λ γ
  refine ⟨(γ : G ⧸ Λ), ?_⟩
  simp only [hs]
  exact Subset.antisymm (fun _ ⟨τ, u, e⟩ => ⟨_, hW s s.2 τ u, (endMulApply d γ s (h u)).symm.trans e⟩) fun _ ⟨τ, u, e⟩ =>
    ⟨_, hW _ (Λ.inv_mem s.2) τ u, (endMulApply d _ _ (h u)).symm.trans (by rw [mul_inv_cancel_right, e])⟩

theorem subsetAntisymmWInclusionEq (d : BaseRedAlgebraMapOnFunData 𝔥 a j w) (Γ : Subgroup G) {W : Set (Pt g)} (h : W ⊆ existsSurjectiveMapRingHom 𝔥) :
    inrBound a ⊤ (inrBound a Γ W) = inrBound a ⊤ W :=
  Subset.antisymm (fun _ ⟨γ, _, _, ⟨δ, _, τ, u, e⟩, e'⟩ => ⟨γ * δ, trivial, τ, u, by rw [endMulApply d _ _ (h u), ← e, e']⟩)
    fun _ ⟨γ, _, τ, u, e⟩ => ⟨γ, trivial, τ, ⟨1, Γ.one_mem, τ, u, (d.mul τ (h u)).1.symm⟩, e⟩

theorem generalPositionDominates {𝔨 lieComap : Lie g} (h : 𝔨 ≤ lieComap) : existsSurjectiveMapRingHom 𝔨 ⊆ existsSurjectiveMapRingHom lieComap := fun _ ⟨u, Y, v, x⟩ =>
  ⟨u, Y, Submodule.span_mono (image_mono h) v, x⟩

theorem adjoinEqTop_3 (o : subgroupRingAut) : HImageDisjointAckConditionCondition := by
  intro del matrixMatrix_4 idealEqLog cl dom res g 𝔥 G _ a j w d τ hτ Y hY
  have l2Impl := o.l2Impl
  obtain ⟨M, m0, hM⟩ := (o.zp g).depGt (isDedekindDomainNeIsIntegral o.l1 l2Impl del d)
  obtain ⟨⟨𝒯, l, hN, hS, hO⟩, hs⟩ := hM M m0 dvd_rfl
  obtain ⟨G₀, st⟩ := hs 𝒯 l
  obtain ⟨-, inlEqMvPolynomial, -, -, mv, inv, -⟩ := o.a2 g M 𝒯 l
  obtain ⟨finrankEqProd, eD, -⟩ := (o.dimInProof_5 g τ).2.1 𝔥 (subIff_2 o.l1 d hτ)
  obtain ⟨Λ, singleMembership, hΛ, -⟩ := matrixMatrix_4 g 𝔥 G a j w G₀ M 𝒯 st
  replace cl := cl g 𝔥 G a j w G₀ M 𝒯 st
  have alg := (o.alg g M 𝒯 l).1
  have topIdentity_2 : ∀ E : Set (Pt g), E ⊆ fixedFieldMemIcc (adjoinLeSubmodule g M) E := fun E x u => ⟨1, one_mem _, x, u, (arithmeticActionEqLinearMap l2Impl x).symm⟩
  have om : ∀ E ⊆ existsSurjectiveMapRingHom 𝔥, fixedFieldMemIcc (adjoinLeSubmodule g M) E ⊆ fixedFieldMemIcc (adjoinLeSubmodule g M) (existsSurjectiveMapRingHom 𝔥) := fun E h _ ⟨s, u, x, v, e⟩ => ⟨s, u, x, h v, e⟩
  have hMap_291 : fixedFieldMemIcc (adjoinLeSubmodule g M) (existsSurjectiveMapRingHom 𝔥) ⊆ pNeEval g := fun _ ⟨s, _, x, v, e⟩ => e ▸ arithmeticActionMembership l2Impl s v.1
  obtain ⟨r1, r2, addBound, zMod_4, hboundaryEq⟩ := res _ (pNeEval g) (fixedFieldMemIcc (adjoinLeSubmodule g M) (existsSurjectiveMapRingHom 𝔥)) (existsSurjectiveMapRingHom 𝔥) (univSubgroup M) _ hN hS
    ⟨𝔥, d.ne, rfl⟩ (topIdentity_2 _) fun Z Z' z z' u v x hx => by
      obtain ⟨s, s1, y, y1Impl, rfl⟩ := u hx
      exact (inv Z' z').subset ⟨s, s1, y, v ⟨(inv Z z).subset ⟨s⁻¹, inv_mem s1, _, hx, (arithmeticActionIdentity_2 l2Impl s y1Impl.1).symm⟩, y1Impl⟩, rfl⟩
  have ci : ∀ W, Closed (existsSurjectiveMapRingHom 𝔥) (univSubgroup M) W ↔ ∃ Z, SiegelModularVarieties.ClosedImpl (univSubgroup M) Z ∧ W = Z ∩ existsSurjectiveMapRingHom 𝔥 := fun W =>
    ⟨fun ⟨T, t, e⟩ => ⟨_, ⟨T, t, rfl⟩, e.trans (Set.ext fun x => ⟨fun u => ⟨⟨u.1.1, u.2⟩, u.1⟩, fun u => ⟨u.2, u.1.2⟩⟩)⟩,
      fun ⟨Z, ⟨T, t, e⟩, e'⟩ => ⟨T, t, e'.trans (Set.ext fun x => ⟨fun u => ⟨u.2, (e.subset u.1).2⟩,
        fun u => ⟨e.superset ⟨u.1.1, u.2⟩, u.1⟩⟩)⟩⟩
  have evalDistinct : ∀ γ δ, InlCondition 𝔥 a j w γ δ → ∀ Z ⊆ pNeEval g, a γ '' (Z ∩ existsSurjectiveMapRingHom 𝔥) = arithmeticActionImpl δ.1 '' Z ∩ existsSurjectiveMapRingHom 𝔥 := fun γ δ r Z z =>
    Subset.antisymm (fun _ ⟨x, u, e⟩ => ⟨⟨x, u.1, (r x u.2).1.symm.trans e⟩, e ▸ invMulCancelMulInvCancMem d γ u.2⟩) fun y ⟨⟨x, u, e⟩, v⟩ => by
      have m := invMulCancelMulInvCancMem d γ⁻¹ v
      have e' : a γ⁻¹ y = x := by
        rw [← arithmeticActionIdentity_2 l2Impl δ m.1, ← (r _ m).1, mulInvCancelSubgroupEq d γ v, ← e, arithmeticActionIdentity_2 l2Impl δ (z u)]
      exact ⟨_, ⟨e'.symm ▸ u, m⟩, mulInvCancelSubgroupEq d γ v⟩
  have key : ∀ E ⊆ existsSurjectiveMapRingHom 𝔥, inrBound a G₀ (fixedFieldMemIcc (adjoinLeSubmodule g M) E ∩ existsSurjectiveMapRingHom 𝔥) = inrBound a G₀ E := fun E h =>
    Subset.antisymm (fun _ ⟨γ, u, _, ⟨⟨s, s1, x, v, e⟩, m⟩, e'⟩ => by
      obtain ⟨γ', y1Impl, y2⟩ := st.sep s s1 x (h v) (e ▸ m)
      exact ⟨γ * γ', mul_mem u y1Impl, x, v, by rw [endMulApply d _ _ (h v), (y2 x (h v)).1, ← e, e']⟩)
      fun _ ⟨γ, u, x, v, e⟩ => ⟨γ, u, x, ⟨topIdentity_2 E v, h v⟩, e⟩
  have ac := fun (Γ : Subgroup G) x hx => And.intro (d.mul x hx).1 fun γ (_ : γ ∈ Γ) =>
    And.intro (invMulCancelMulInvCancMem d γ hx) fun δ (_ : δ ∈ Γ) => endMulApply d δ γ hx
  obtain ⟨p1, p2, p3Impl, primrecGtPair, primrecGt⟩ := o.q _ G a G₀ (existsSurjectiveMapRingHom 𝔥) (univSubgroup M) (formsImpl 𝔥 a j w G₀) _ (ArithmeticActionCondition 𝔥 a G₀) r1 (ac _)
    (fun W h => by
      obtain ⟨Z, z, rfl⟩ := (ci W).1 h
      refine ⟨finiteRangeOutMem d singleMembership inter_subset_right (fun s u x v => ⟨?_, invMulCancelMulInvCancMem d s v.2⟩) _, fun γ u => ?_⟩
      · obtain ⟨δ, y1Impl, y2⟩ := hΛ s u
        exact (inv Z z).subset ⟨δ, y1Impl, x, v.1, y2 x v.2⟩
      · obtain ⟨δ, r⟩ := st.rep γ u
        exact (ci _).2 ⟨_, mv δ Z z, evalDistinct γ δ r Z (isClosedIffTop.1 z).1⟩)
    (cl G₀ le_rfl) (by
      rintro _ ⟨T, t1, t2, rfl⟩ γ u
      obtain ⟨δ, r⟩ := st.rep γ u
      refine ⟨_, (o.t0 g M 𝒯 l).2.1 T t1 δ, ?_, evalDistinct γ δ r T (t2.trans hMap_291)⟩
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨s, s1, y, y1Impl, rfl⟩ := t2 hx
      exact ⟨_, inlEqMvPolynomial.conj_mem s s1 δ, _, invMulCancelMulInvCancMem d γ y1Impl, by
        rw [(r y y1Impl).1, ← arithmeticActionIdentity_12 l2Impl _ _ y1Impl.1, ← arithmeticActionIdentity_12 l2Impl _ _ y1Impl.1, inv_mul_cancel_right]⟩)
    (fun S' => ⟨fun ⟨𝔨, k1Impl, k2Impl, e⟩ => ⟨_, ⟨fixedFieldMemIcc (adjoinLeSubmodule g M) (existsSurjectiveMapRingHom 𝔨), ⟨𝔨, k2Impl, rfl⟩, om _ (generalPositionDominates k1Impl), rfl⟩,
      e.trans (key _ (generalPositionDominates k1Impl)).symm⟩, by
      rintro ⟨_, ⟨T, t1, t2, rfl⟩, rfl⟩
      obtain ⟨𝔨, x, k1Impl, rfl⟩ := ((o.t0 g M 𝒯 l).1 T).1 t1
      obtain ⟨s, s1, s2⟩ := ((o.fkImpl g 𝔥 τ finrankEqProd).2 (adjoinLeSubmodule g M)).2 𝔨 x ((o.dimInProof_5 g x).2.1 𝔨 k1Impl).1 (eD ▸ (topIdentity_2 _).trans t2)
      obtain ⟨c1, -, c2⟩ := o.mulVecLinArithmeticAction g _ ((l2Impl g).2.1 s⁻¹).1
      obtain ⟨lieComap, c⟩ := c1 𝔨
      obtain ⟨-, -, b1Impl, b2Impl, -⟩ := (c2 𝔨 lieComap c).2.2 x k1Impl.1
      obtain ⟨-, b3Impl, -, b4Impl, -⟩ := (o.dimInProof_5 g _).2.1 lieComap (b1Impl k1Impl)
      rw [← b3Impl, ← funext ((l2Impl g).1 (s⁻¹).1)] at b2Impl
      rw [← eD] at s2
      have pointSubmoduleLePow : existsSurjectiveMapRingHom lieComap ⊆ existsSurjectiveMapRingHom 𝔥 := fun y u => by
        obtain ⟨z, z1Impl, rfl⟩ := b2Impl.superset u
        obtain ⟨z', z2Impl, rfl⟩ := s2 z1Impl
        rwa [arithmeticActionIdentity_2 l2Impl s z2Impl.1]
      have phiInProof : existsSurjectiveMapRingHom (lieComap ⊓ 𝔥) = existsSurjectiveMapRingHom lieComap := (generalPositionDominates inf_le_left).antisymm fun y u => by
        obtain ⟨m1, prodEqMul⟩ := (o.logLeMul g).2.2.2.2 y u.1
        exact generalPositionDominates (le_inf (prodEqMul _ ((b4Impl y).1 u).2.2) (prodEqMul _ (subIff_2 o.l1 d (pointSubmoduleLePow u)).2.2))
          ((((o.dimInProof_5 g y).2.1 _ m1).2.2.2.1 y).2 m1)
      have phiInProof_2 : fixedFieldMemIcc (adjoinLeSubmodule g M) (submoduleSubmodule 𝔨 x) = fixedFieldMemIcc (adjoinLeSubmodule g M) (existsSurjectiveMapRingHom lieComap) := Subset.antisymm
        (fun _ ⟨t, t1, y, y1Impl, e⟩ => ⟨t * s, mul_mem t1 s1, _, b2Impl.subset ⟨y, y1Impl, rfl⟩, by
          rw [← arithmeticActionIdentity_12 l2Impl _ _ y1Impl.1, mul_inv_cancel_right, e]⟩) fun _ ⟨t, t1, y, y1Impl, e⟩ => by
          obtain ⟨z, z1Impl, rfl⟩ := b2Impl.superset y1Impl
          exact ⟨t * s⁻¹, mul_mem t1 (inv_mem s1), z, z1Impl, e.trans (arithmeticActionIdentity_12 l2Impl _ _ z1Impl.1).symm⟩
      exact ⟨lieComap ⊓ 𝔥, inf_le_right, phiInProof.symm ▸ ⟨_, (b4Impl _).2 (b1Impl k1Impl)⟩, by rw [phiInProof, phiInProof_2]; exact key _ pointSubmoduleLePow⟩⟩) zMod_4
  obtain ⟨q1Impl, q2Impl, q3Impl, q4Impl, q5⟩ := o.q _ G a ⊤ (existsSurjectiveMapRingHom 𝔥) (formsImpl 𝔥 a j w G₀) (formsImpl 𝔥 a j w ⊤) _ (ArithmeticActionCondition 𝔥 a ⊤) p1 (ac _)
    (fun W h => by
      obtain ⟨h1, h2⟩ := isClosedIffTop.1 h
      refine ⟨finiteRangeOutMem d st.fin h1 ((inrBoundEqS d h1).1 ((cl G₀ le_rfl W).1 h).2) _, fun γ _ => isClosedIffTop.2
        ⟨fun _ ⟨x, u, e⟩ => e ▸ invMulCancelMulInvCancMem d γ (h1 u), fun x u n => ?_⟩⟩
      obtain ⟨f, f1, f2, f3Impl⟩ := h2 _ (invMulCancelMulInvCancMem d γ⁻¹ u) fun v => n ⟨_, v, mulInvCancelSubgroupEq d γ u⟩
      obtain ⟨f', v1, v2⟩ := (idealEqLog g 𝔥 G a j w d G₀ f f1).1 st.inlEqMvPolynomial γ⁻¹
      refine ⟨f', v1, mt (v2 x u).1 f2, ?_⟩
      rintro _ ⟨y, y1Impl, rfl⟩
      rw [v2 _ (invMulCancelMulInvCancMem d γ (h1 y1Impl)), isUnitNonsingInvDetIsUnit d γ (h1 y1Impl)]
      exact f3Impl y y1Impl)
    (fun W => (cl ⊤ le_top W).trans (and_congr_left fun e => ⟨fun h => (cl G₀ le_rfl W).2 ⟨h,
      (inrBoundEqS d (isClosedIffTop.1 h).1).2 fun γ _ => (inrBoundEqS d (isClosedIffTop.1 h).1).1 e γ trivial⟩,
        fun h => ((cl G₀ le_rfl W).1 h).1⟩))
    (by
      rintro _ ⟨𝔨, k1Impl, k2Impl, rfl⟩ γ -
      obtain ⟨lieComap, b1Impl, b2Impl⟩ := dom g 𝔥 G a j w d γ 𝔨 k1Impl
      refine ⟨lieComap, b1Impl, b2Impl ▸ k2Impl.image _, ?_⟩
      rw [← b2Impl]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨_, ⟨s, s1, x, u, rfl⟩, rfl⟩
        exact ⟨_, st.inlEqMvPolynomial.conj_mem s s1 γ, _, ⟨x, u, rfl⟩, by
          rw [← endMulApply d _ _ (generalPositionDominates k1Impl u), ← endMulApply d _ _ (generalPositionDominates k1Impl u), inv_mul_cancel_right]⟩
      · rintro _ ⟨s, s1, _, ⟨x, u, rfl⟩, rfl⟩
        exact ⟨_, ⟨_, st.inlEqMvPolynomial.conj_mem' s s1 γ, x, u, rfl⟩, by
          rw [← endMulApply d _ _ (generalPositionDominates k1Impl u), ← endMulApply d _ _ (generalPositionDominates k1Impl u), ← mul_assoc, mul_inv_cancel_left]⟩)
    (fun S' => ⟨fun ⟨𝔨, k1Impl, k2Impl, e⟩ => ⟨_, ⟨𝔨, k1Impl, k2Impl, rfl⟩, e.trans (subsetAntisymmWInclusionEq d G₀ (generalPositionDominates k1Impl)).symm⟩, by
      rintro ⟨_, ⟨𝔨, k1Impl, k2Impl, rfl⟩, rfl⟩
      exact ⟨𝔨, k1Impl, k2Impl, subsetAntisymmWInclusionEq d G₀ (generalPositionDominates k1Impl)⟩⟩) primrecGtPair
  have hu : ∀ W, isGaloisLeFinrank (fun p q => ∃ γ, q = a γ p) W = inrBound a ⊤ W := fun W => Set.ext fun _ =>
    ⟨fun ⟨x, u, γ, e⟩ => ⟨γ, trivial, x, u, e⟩, fun ⟨γ, _, x, u, e⟩ => ⟨x, u, γ, e⟩⟩
  have op := q5 (primrecGt (hboundaryEq hO))
  refine ⟨⟨fun x hx => ?_, fun W h => (hu W).trans ((cl ⊤ le_top W).1 h).2, q4Impl.1, ?_, q4Impl.2⟩, op, o.n2Impl _ _ _ _ q1Impl q4Impl op⟩
  · obtain ⟨b1Impl, b2Impl, -⟩ := (o.dimInProof_5 g x).2.2.2 hx.1
    have b := (alg ⊥ x b1Impl).1
    have s := singleton_subset_iff.2 hx
    rw [b2Impl] at b
    rw [hu, ← subsetAntisymmWInclusionEq d G₀ s, ← key _ s]
    exact q2Impl _ (p2 _ (r2 _ b (om _ s)))
  · obtain ⟨b1Impl, b2Impl⟩ := alg 𝔥 τ finrankEqProd
    rw [← eD] at b1Impl b2Impl
    have b := ((o.n1 _ _ _ hN).2.2.2.2 _ b1Impl).1
    obtain rfl := (((o.l1 g).1 τ hτ.1).2.2.2.2 Y).1 hY
    rw [show F.dim (pNeEval g) (univSubgroup M) _ = _ from b2Impl] at b
    rw [show chains _ _ _ = _ from (q3Impl.trans p3Impl).trans addBound]
    exact b

end SubdomainZilberPink.Top
