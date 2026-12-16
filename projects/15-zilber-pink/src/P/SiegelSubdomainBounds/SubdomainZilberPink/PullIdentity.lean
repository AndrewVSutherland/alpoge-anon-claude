import P.SiegelSubdomainBounds.SubdomainZilberPink.VanishingIdealLie
import P.MixedShimuraVarieties.CutOutByForms.IsPullbackSpec
import P.SiegelSubdomainBounds.SubdomainZilberPink.SubgroupRingAut
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.IdealIdentityEqMul
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B.NcardLeNcardElimNoneTheory
open Set MvPolynomial SubdomainZilberPink.Top
open SubdomainZilberPink.IsDomainHenselianLocalRingCondition (isClosedIffTop)
open SiegelOptimalBounds (SubfieldWittVectorCondition MvPolynomialEvalCondition_9)
open SiegelOptimalBounds.U (Sub NcardUnivCondition subringInProof)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
open SiegelModularVarieties
variable {g M b b' : ℕ} {Y : Set (Pt g)}
theorem univInProof_32 {κ : Type} {P : MvPolynomial κ ℂ} (l : b ≤ b') (h : SubfieldWittVectorCondition univ b P) : SubfieldWittVectorCondition univ b' P :=
  ⟨h.1.imp fun _ k => ⟨k.1.trans l, k.2⟩, h.2⟩
theorem univInProof_2 (l : b ≤ b') (h : MvPolynomialEvalCondition_9 univ M b Y) : MvPolynomialEvalCondition_9 univ M b' Y := h.imp fun _ k => ⟨fun P m => univInProof_32 l (k.1 P m), k.2⟩
theorem univIdentity_100 (h : MvPolynomialEvalCondition_9 univ M b Y) {Θ} (t : SubfieldWittVectorCondition univ b Θ) : MvPolynomialEvalCondition_9 univ M b {σ ∈ Y | eval (spanBound M σ) Θ = 0} := by
  obtain ⟨𝒢, a, rfl⟩ := h
  exact ⟨insert Θ 𝒢, forall_mem_insert.2 ⟨t, a⟩, Set.ext fun σ => ⟨fun m => ⟨m.1.1, forall_mem_insert.2 ⟨m.2, m.1.2⟩⟩,
    fun m => ⟨⟨m.1, fun P u => m.2 P (.inr u)⟩, m.2 Θ (.inl rfl)⟩⟩⟩
theorem closedUniv (h : MvPolynomialEvalCondition_9 univ M b Y) : ClosedImpl (univSubgroup M) Y := by
  obtain ⟨𝒢, a, rfl⟩ := h
  exact ⟨(fun P τ => eval (spanBound M τ) P) '' 𝒢, image_subset_iff.2 fun P m => let ⟨⟨k, _, u⟩, v⟩ := a P m; ⟨k, P, u, v, rfl⟩,
    Set.ext fun σ => and_congr_right fun _ => by rw [forall_mem_image]⟩
theorem existsUniv (no : F.EmptyClosedUnionDimData (pNeEval g) (univSubgroup M)) (h : ClosedImpl (univSubgroup M) Y) : ∃ b, MvPolynomialEvalCondition_9 univ M b Y := by
  obtain ⟨s, k⟩ := isClosedIffTop.1 h
  obtain ⟨Z, ⟨⟨b, c⟩, l⟩, m⟩ := no.wf {Z | (∃ b, MvPolynomialEvalCondition_9 univ M b Z) ∧ Y ⊆ Z} ⟨pNeEval g, ⟨0, ∅, by simp, by simp⟩, s⟩
    fun Z z => z.1.elim fun _ => closedUniv
  refine ⟨b, (l.antisymm fun σ u => by_contra fun n => ?_) ▸ c⟩
  obtain ⟨_, ⟨e, P, p, q, rfl⟩, v, w⟩ := k σ ((isClosedIffTop.1 (closedUniv c)).1 u) n
  exact v (m ⟨⟨_, univIdentity_100 (univInProof_2 (le_max_left b e) c) ⟨⟨e, le_max_right b e, p⟩, q⟩⟩, fun x y => ⟨l y, w x y⟩⟩ (sep_subset _ _) u).2
theorem topIdentity_2 (l2Impl : TendstoFilterCondition) (E : Set (Pt g)) : E ⊆ fixedFieldMemIcc (adjoinLeSubmodule g M) E := fun x u => ⟨1, one_mem _, x, u, (arithmeticActionEqLinearMap l2Impl x).symm⟩

theorem traceIdentity_3 (f : SiegelOptimalBounds.subgroupRingAut) (alg : LieSubmoduleSubmoduleCondition_6) : SubringContainsSpecialLinear_4 := fun g M a C S V L _ le mvPolynomialLeFinrank s c l o => by
  obtain ⟨-, n2Impl, toNNRealSubmodule, powBoundInProof_3, addLePow⟩ := f.submoduleMatrix_13 _ _ _ (f.coeffX_2 _ _ _ _ _ (f.coeffX_7 g M _ L.1)).1
  have d : dim (univSubgroup M) S < g ^ 2 + 2 := by
    obtain ⟨τ, t⟩ := s.2.1
    have u := (isClosedIffTop.1 s.1).1
    obtain ⟨-, -, 𝔰, a, b, e⟩ := (f.coeffX_8 g τ).2.2.2 (u t)
    obtain ⟨n, w, -⟩ := (f.coeffX_8 g τ).2.1 𝔰 a
    refine ((powBoundInProof_3 _ _ (u.trans ((b.symm.trans w).le.trans (topIdentity_2 f.coeffX _)))).trans_eq (((alg g M _ L.1).1 𝔰 τ n).2.trans e)).trans_lt
      (Nat.div_lt_of_lt_mul ?_)
    nlinarith [Nat.le_mul_self g]
  obtain ⟨t1, t2, t3Impl⟩ := ncardLePow (O := fun Z => {W | NcardUnivCondition M Z W}) (T := fun Y => {W | NcardUnivCondition M V W ∧ W ⊆ Y}) (P := fun Y => Sub M Y ∧ Y ⊆ S)
    (MvPolynomialTotalDegreeCondition := MvPolynomialEvalCondition_9 univ M) (r := dim (univSubgroup M)) (a := a) le univInProof_2 mvPolynomialLeFinrank (fun b Y u p y => (em (Y ⊆ V)).imp (fun v W w => ⟨w.1.1, w.2, fun W' i j k => w.1.2.2 W' i j (k.trans v)⟩)
      fun v => by
        obtain ⟨Θ, t, ⟨σ, m, n⟩, z⟩ := o.2 Y p.1 p.2 v
        have k := univIdentity_100 y (univInProof_32 u t)
        refine ⟨_, k, fun W w => have i := w.2.1.trans (sep_subset _ _)
          ⟨⟨w.1, i.trans p.2⟩, (addLePow W w.1).2 Y p.1 ⟨i, fun j => n (w.2.1 (j m)).2⟩⟩, fun W w => ?_⟩
        obtain ⟨q, e⟩ := n2Impl _ (closedUniv k)
        obtain ⟨Z, i, j⟩ := (toNNRealSubmodule _ q fun _ h => h.1.1.1).2 W w.1.1 fun x h => e.le ⟨w.2 h, z x ⟨w.2 h, w.1.2.1 h⟩⟩
        exact mem_biUnion (show NcardUnivCondition M _ Z from ⟨i.1.1, i.1.2, fun W' r s t => absurd (i.2 ⟨r, t⟩ s.1) s.2⟩) ⟨w.1, j⟩)
    _ a S le_rfl ⟨s, subset_rfl⟩ c d
  have e : {W | NcardUnivCondition M V W} ⊆ {W | NcardUnivCondition M V W ∧ W ⊆ S} := fun W w => ⟨w, w.2.1.trans l⟩
  exact ⟨t1.subset e, (ncard_le_ncard e t1).trans t2, fun W w => univInProof_2 (Nat.le_self_pow (by simp) _) (t3Impl W (e w))⟩

theorem mvPolynomialEqAeval_2 (f : SiegelOptimalBounds.subgroupRingAut) (logLeMul : ModelSequenceOfBlowupsCondition) (fkImpl : IsCompactRelBoundCondition) (L : subringInProof g M) {𝔥 : Lie g} {τ} (h : IntegralIdentityLogCondition 𝔥 τ) (t1 : ArithmeticActionCondition (adjoinLeSubmodule g M) Y)
    (t2 : Y ⊆ fixedFieldMemIcc (adjoinLeSubmodule g M) (existsSurjectiveMapRingHom 𝔥)) : ∃ 𝔨 ≤ 𝔥, (existsSurjectiveMapRingHom 𝔨).Nonempty ∧ Y = fixedFieldMemIcc (adjoinLeSubmodule g M) (existsSurjectiveMapRingHom 𝔨) := by
  have l2Impl := f.coeffX
  obtain ⟨finrankEqProd, eD, -, ad, -⟩ := (f.coeffX_8 g τ).2.1 𝔥 h
  obtain ⟨𝔨, x, k1Impl, rfl⟩ := ((f.coeffX_9 g M _ L.1).1 Y).1 t1
  obtain ⟨s, s1, s2⟩ := ((fkImpl g 𝔥 τ finrankEqProd).2 (adjoinLeSubmodule g M)).2 𝔨 x ((f.coeffX_8 g x).2.1 𝔨 k1Impl).1 (eD ▸ (topIdentity_2 l2Impl _).trans t2)
  obtain ⟨c1, -, c2⟩ := f.coeffX_6 g _ ((l2Impl g).2.1 s⁻¹).1
  obtain ⟨lieComap, c⟩ := c1 𝔨
  obtain ⟨-, -, b1Impl, b2Impl, -⟩ := (c2 𝔨 lieComap c).2.2 x k1Impl.1
  obtain ⟨-, b3Impl, -, b4Impl, -⟩ := (f.coeffX_8 g _).2.1 lieComap (b1Impl k1Impl)
  rw [← b3Impl, ← _root_.funext ((l2Impl g).1 (s⁻¹).1)] at b2Impl
  rw [← eD] at s2
  have phiInProof : existsSurjectiveMapRingHom (lieComap ⊓ 𝔥) = existsSurjectiveMapRingHom lieComap := (generalPositionDominates inf_le_left).antisymm fun y u => by
    obtain ⟨m1, prodEqMul⟩ := (logLeMul g).2.2.2.2 y u.1
    refine generalPositionDominates (le_inf (prodEqMul _ ((b4Impl y).1 u).2.2) (prodEqMul _ ((ad y).1 ?_).2.2)) ((((f.coeffX_8 g y).2.1 _ m1).2.2.2.1 y).2 m1)
    obtain ⟨z, z1Impl, rfl⟩ := b2Impl.superset u
    obtain ⟨z', z2Impl, rfl⟩ := s2 z1Impl
    rwa [arithmeticActionIdentity_2 l2Impl s z2Impl.1]
  refine ⟨lieComap ⊓ 𝔥, inf_le_right, phiInProof.symm ▸ ⟨_, (b4Impl _).2 (b1Impl k1Impl)⟩, phiInProof.symm ▸ Subset.antisymm
    (fun _ ⟨t, t1, y, y1Impl, e⟩ => ⟨t * s, mul_mem t1 s1, _, b2Impl.subset ⟨y, y1Impl, rfl⟩, by
      rw [← arithmeticActionIdentity_12 l2Impl _ _ y1Impl.1, mul_inv_cancel_right, e]⟩) fun _ ⟨t, t1, y, y1Impl, e⟩ => ?_⟩
  obtain ⟨z, z1Impl, rfl⟩ := b2Impl.superset y1Impl
  exact ⟨t * s⁻¹, mul_mem t1 (inv_mem s1), z, z1Impl, e.trans (arithmeticActionIdentity_12 l2Impl _ _ z1Impl.1).symm⟩
end

open PureShimura
open SiegelModularVarieties (adjoinLeSubmodule univSubgroup)
theorem cardIdentityIdentity_15 {D : Dt} {Λ : Subgroup (memPts D.n)} (auImpl : ∀ γ ∈ Λ, ArithmeticActionCondition_2 D.L D.y₀ γ) {k f} (h : IsForm D.L D.y₀ Λ k f) :
    fixedFieldMemIcc Λ (cardIdentity_2 D f) = cardIdentity_2 D f := by
  have o : ∀ y : MatrixMvPolynomialCondition D.n ℝ, arithmeticAction 1 y = y := fun y => by simp [arithmeticAction]
  refine Subset.antisymm ?_ fun y m => ⟨1, one_mem _, y, m, (o y).symm⟩
  rintro _ ⟨γ, l, y, m, rfl⟩
  refine ⟨(auImpl γ l).2.le ⟨y, m.1, rfl⟩, fun B b => (h.inv _ (inv_mem l) _ B b).symm.trans (m.2 _ ?_)⟩
  have := SymplecticEmbeddingZilberPink.ToROfAssociativeAlgebraTheory.ofRealIdentity_11 (auImpl _ (inv_mem l)) b
  rwa [← TorCondition.arithmeticActionIdentity, inv_mul_cancel, o] at this

theorem pullIdentity (f : SiegelOptimalBounds.subgroupRingAut) (l1 : SiegelModularVarieties.coefficientNormImpl) (logLeMul : SiegelModularVarieties.ModelSequenceOfBlowupsCondition) (fkImpl : SiegelModularVarieties.IsCompactRelBoundCondition) (lv : PureShimura.F.CanonicalHeightsImpl) (pts : SymplecticEmbeddingZilberPink.FamIsAlgClosedCondition) (mulIdentity_75 : SymplecticEmbeddingZilberPink.UniformBoundsIsTranscendenceBasis) : CharZeroIsAlgClosedCondition_3 := by
  intro D g m c τ M Λ a w F natDegreeEqQ L lam measureInProof_2 wl mulIdentity_9 off mvPolynomialLeFinrank
  have l2Impl := f.coeffX
  have minpolyIdentity := f.coeffX_7 g M _ L.1
  have no := (f.coeffX_2 _ _ _ _ _ minpolyIdentity).1
  have s0 := (f.subIff_5 _ _ _ _ _ _ _ _ _ minpolyIdentity (f.coeffX_12 g M _ L.1 L.2)).1
  have inv := (f.submoduleMatrix_17 g M _ L.1).2.2.2.2.2.1
  obtain ⟨x1, x2Impl, -⟩ := mulIdentity_75 _ _ _ _ _ c D.mem
  have y0Impl := natDegreeEqQ _ (mem_connectedComponentIn D.mem)
  have on : ∀ σ ∈ SiegelModularVarieties.existsSurjectiveMapRingHom c.prodMemF, ∃ x ∈ D.X, τ x = σ := fun σ h =>
    let ⟨x, u, o⟩ := pts _ _ _ _ _ c D.mem σ h; ⟨x, u, (l1 g).2.1 (natDegreeEqQ x u).1.1 h.1 ((natDegreeEqQ x u).2.trans o.2.symm)⟩
  have auImpl : ∀ γ ∈ Λ, ArithmeticActionCondition_2 D.L D.y₀ γ := fun γ h => let ⟨_, _, t⟩ := (lam.1 γ).1 h; (((lv D 3).1 γ).1 t.1).1
  have axImpl : ∀ γ ∈ Λ, ∀ x ∈ D.X, arithmeticAction γ x ∈ D.X := fun γ h x u => (auImpl γ h).2.le ⟨x, u, rfl⟩
  have key : ∀ E ⊆ D.X, isPullbackSpec D.X τ (SiegelModularVarieties.fixedFieldMemIcc (adjoinLeSubmodule g M) (τ '' E)) = fixedFieldMemIcc Λ E := fun E h => Set.ext fun x => by
    constructor
    · rintro ⟨u, δ, d, _, ⟨y, v, rfl⟩, e⟩
      obtain ⟨γ, t⟩ := lam.2 δ d y (h v) x u e
      have l := (lam.1 γ).2 ⟨δ, d, t⟩
      exact ⟨γ, l, y, v, SymplecticEmbeddingZilberPink.B.injectiveMatrix_4 c ((natDegreeEqQ x u).2.symm.trans ((congrArg SiegelModularVarieties.ofRealIdentity (e.trans (t.2 y (h v)).symm)).trans
        (natDegreeEqQ _ (axImpl γ l y (h v))).2))⟩
    · rintro ⟨γ, l, y, v, rfl⟩
      obtain ⟨δ, d, t⟩ := (lam.1 γ).1 l
      exact ⟨axImpl γ l y (h v), δ, d, _, ⟨y, v, rfl⟩, t.2 y (h v)⟩
  have im : ∀ 𝔨 ≤ c.prodMemF, ∀ U, (∀ σ x, c.subringMvPolynomial_3 σ x → (σ ∈ SiegelModularVarieties.existsSurjectiveMapRingHom 𝔨 ↔ x ∈ existsSurjectiveMapRingHom D.L D.y₀ U)) → τ '' existsSurjectiveMapRingHom D.L D.y₀ U = SiegelModularVarieties.existsSurjectiveMapRingHom 𝔨 :=
    fun 𝔨 l U k => Subset.antisymm (image_subset_iff.2 fun x u => (k _ x (natDegreeEqQ x u.1)).2 u) fun σ u => by
      obtain ⟨x, v, rfl⟩ := on σ (generalPositionDominates l u)
      exact ⟨x, (k _ x (natDegreeEqQ x v)).1 u, rfl⟩
  have hS : SiegelModularVarieties.ArithmeticActionCondition (adjoinLeSubmodule g M) (SiegelModularVarieties.fixedFieldMemIcc (adjoinLeSubmodule g M) (SiegelModularVarieties.existsSurjectiveMapRingHom c.prodMemF)) := ⟨_, ⟨_, y0Impl.1⟩, rfl⟩
  have RowSubmoduleCondition : ∀ x ∈ D.X, τ x ∈ SiegelModularVarieties.fixedFieldMemIcc (adjoinLeSubmodule g M) (SiegelModularVarieties.existsSurjectiveMapRingHom c.prodMemF) := fun x u => topIdentity_2 l2Impl _ (natDegreeEqQ x u).1
  have sp : ∀ Y, Special D.L D.y₀ Λ Y ↔ ∃ T, SiegelModularVarieties.ArithmeticActionCondition (adjoinLeSubmodule g M) T ∧ T ⊆ SiegelModularVarieties.fixedFieldMemIcc (adjoinLeSubmodule g M) (SiegelModularVarieties.existsSurjectiveMapRingHom c.prodMemF) ∧ Y = isPullbackSpec D.X τ T := by
    refine fun Y => ⟨fun ⟨U, s, n, e⟩ => ?_, fun ⟨T, t1, t2, e⟩ => ?_⟩
    · obtain ⟨𝔨, l, k⟩ := x1 U s
      have i := im 𝔨 l U k
      exact ⟨_, ⟨𝔨, i ▸ n.image τ, rfl⟩, fun _ ⟨s, u, x, v, e⟩ => ⟨s, u, x, generalPositionDominates l v, e⟩,
        e.trans ((key _ (sep_subset _ _)).symm.trans (congrArg (fun E => isPullbackSpec D.X τ (SiegelModularVarieties.fixedFieldMemIcc (adjoinLeSubmodule g M) E)) i))⟩
    · obtain ⟨𝔨, l, n, rfl⟩ := mvPolynomialEqAeval_2 f logLeMul fkImpl L (SymplecticEmbeddingZilberPink.B.subIff_2 logLeMul y0Impl) t1 t2
      obtain ⟨U, s, k⟩ := x2Impl 𝔨 l n
      rw [← im 𝔨 l U k] at n e
      exact ⟨U, s, n.of_image, e.trans (key _ (sep_subset _ _))⟩
  have le : ∀ Z Z', SiegelModularVarieties.ClosedImpl (univSubgroup M) Z → SiegelModularVarieties.ClosedImpl (univSubgroup M) Z' → Z ⊆ SiegelModularVarieties.fixedFieldMemIcc (adjoinLeSubmodule g M) (SiegelModularVarieties.existsSurjectiveMapRingHom c.prodMemF) →
      isPullbackSpec D.X τ Z ⊆ isPullbackSpec D.X τ Z' → Z ⊆ Z' := fun Z Z' z z' u v σ h => by
    obtain ⟨s, s1, y, y1Impl, rfl⟩ := u h
    obtain ⟨x, t, rfl⟩ := on y y1Impl
    exact (inv Z' z').subset ⟨s, s1, _, (v ⟨t, (inv Z z).subset ⟨s⁻¹, inv_mem s1, _, h, (arithmeticActionIdentity_2 l2Impl s y1Impl.1).symm⟩⟩).2, rfl⟩
  have cS := isClosedIffTop.1 (s0.1 _ hS).1
  generalize SiegelModularVarieties.fixedFieldMemIcc (adjoinLeSubmodule g M) (SiegelModularVarieties.existsSurjectiveMapRingHom c.prodMemF) = S at *
  have mk : ∀ T : Set (FrameMatrix D.L D.y₀ → ℂ), (∀ f ∈ T, ∃ k, IsForm D.L D.y₀ Λ k f) →
      SiegelModularVarieties.ClosedImpl (univSubgroup M) {σ ∈ S | ∀ f ∈ T, σ ∈ SiegelModularVarieties.fixedFieldMemIcc (adjoinLeSubmodule g M) (τ '' cardIdentity_2 D f)} ∧
      isPullbackSpec D.X τ {σ ∈ S | ∀ f ∈ T, σ ∈ SiegelModularVarieties.fixedFieldMemIcc (adjoinLeSubmodule g M) (τ '' cardIdentity_2 D f)} =
        {J ∈ hermitianDomain D.L D.y₀ | ∀ f ∈ T, ∀ B, IsFrame D.L D.y₀ J B → f B = 0} := fun T t => by
    have z : ∀ f ∈ T, isPullbackSpec D.X τ (SiegelModularVarieties.fixedFieldMemIcc (adjoinLeSubmodule g M) (τ '' cardIdentity_2 D f)) = cardIdentity_2 D f := fun f u => (t f u).elim fun _ k =>
      (key _ (sep_subset _ _)).trans (cardIdentityIdentity_15 auImpl k)
    refine ⟨isClosedIffTop.2 ⟨(sep_subset _ _).trans cS.1, fun σ u n => ?_⟩, Set.ext fun x => and_congr_right fun u =>
      ⟨fun v f i => ((z f i).le ⟨u, v.2 f i⟩).2, fun v => ⟨RowSubmoduleCondition x u, fun f i => ((z f i).ge ⟨u, v f i⟩).2⟩⟩⟩
    by_cases s : σ ∈ S
    · obtain ⟨f, i, j⟩ := not_forall₂.1 fun v => n ⟨s, v⟩
      obtain ⟨k, q⟩ := t f i
      exact ((isClosedIffTop.1 (off k f q).1).2 σ u j).imp fun _ v => ⟨v.1, v.2.1, fun y r => v.2.2 y (r.2 f i)⟩
    · exact (cS.2 σ u s).imp fun _ v => ⟨v.1, v.2.1, fun y r => v.2.2 y r.1⟩
  rintro V ⟨T₀, t₀, e₀⟩
  refine ⟨(existsUniv no (mk T₀ t₀).1).elim fun b k => ⟨_, (congrArg (CutOutInWeight D.L D.y₀ Λ (w b)) ((mk T₀ t₀).2.trans e₀.symm)).mp (mulIdentity_9 b _ k)⟩,
    fun δ ⟨T, t, e⟩ => ?_⟩
  clear e₀
  obtain ⟨v1, v2⟩ := mk T fun f u => (t f u).imp fun _ k => k.2
  obtain ⟨f1, f2, f3Impl⟩ := mvPolynomialLeFinrank δ _ (sep_subset _ _) ⟨v1, fun Y y s n => by
    obtain ⟨f, i, j⟩ := not_forall₂.1 fun v : ∀ f ∈ T, Y ⊆ SiegelModularVarieties.fixedFieldMemIcc (adjoinLeSubmodule g M) (τ '' cardIdentity_2 D f) => n fun σ u => ⟨s u, fun f i => v f i u⟩
    obtain ⟨k, l, q⟩ := t f i
    exact ((off k f q).2 Y y s j).imp fun Θ v => ⟨univInProof_32 (measureInProof_2 l) v.1, v.2.1, fun σ u => v.2.2 σ ⟨u.1, u.2.2 f i⟩⟩⟩
  have i := topEqAlg (X := D.X) (τ := τ) (submoduleResidueField := Closed D.L D.y₀ Λ) (subgroupInProof_128 := SiegelModularVarieties.ClosedImpl (univSubgroup M)) (S := S) (fun Z z => (existsUniv no z).elim fun b k => (mulIdentity_9 b Z k).imp fun _ u =>
    ⟨fun f i => (u.1 f i).imp fun _ k => k.2, u.2⟩) (fun Y ⟨T, t, e⟩ => ⟨_, (mk T t).1, sep_subset _ _, (mk T t).2.trans e.symm⟩)
    le no.empty no.union sp hS (fun T t => (s0.1 T t).1) s0.2 (f.submoduleMatrix_13 _ _ _ no).2.2.2.1 v1 (sep_subset _ _)
  rw [v2, ← e] at i
  refine ⟨(f1.image _).subset i, (ncard_le_ncard i (f1.image _)).trans ((ncard_image_le f1).trans (f2.trans (wl _))), fun Y y => ?_⟩
  obtain ⟨W, u, rfl⟩ := i y
  exact ⟨_, mulIdentity_9 _ W (f3Impl W u), ⟨y.1, subset_rfl⟩, fun _ v _ => v.2⟩

end PureShimuraBounds.B.NcardLeNcardElimNoneTheory
