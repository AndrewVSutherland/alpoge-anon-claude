import P.MixedShimuraVarieties.MixedLieSubalgebras.StatementEqProofType

set_option autoImplicit false
noncomputable section
namespace MixedShimura.J
open PureShimura MixedShimura.L SubmoduleFinAttributeCandData SiegelModularVarieties.F Matrix Metric MvPolynomial
open PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition (elimBoundEqX elimBoundIdentity elimBoundIff elimBoundIdentity_12 elimBoundEqElim)
open SiegelModularVarieties (IdealIndRenameBindData OpensDifferentiableAtToMulData MvPolynomialMetricCondition)
open OptimalSubvarieties (boundedDegreeMembership detNeAlgebraMap baseVarInProof elimBoxEq PrimesPminLogPminData.mono PrimesPminLogPminData.depGt mvPolynomialIdentity_2)
open OptimalSubvarieties.N (wSubsetX_2 ackMembershipMembership invNeZeroSmulSmul)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} {κ S : Type}

theorem tendstoBound_5 {f : ℂ → κ → ℂ} {m n : ℕ} (h : MvPolynomialMetricCondition m f) (u : m ≤ n) : MvPolynomialMetricCondition n f := fun j =>
  let ⟨P, a, b⟩ := h (j ∘ Fin.castLE (Nat.succ_le_succ u))
  ⟨rename (Fin.castLE (Nat.succ_le_succ u)) P, fun e => a (rename_injective _ (Fin.castLE_injective _) (e.trans (map_zero _).symm)),
    fun t m => (eval_rename _ _ _).trans (b t m)⟩
theorem countableMemPts : Countable (SiegelModularVarieties.submoduleAddSubmonoid (g + r) × memPts B.D.n) :=
  have : Countable (SiegelModularVarieties.matrixSymplecticGroup (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  have : Countable (FlipCondition B.D.n ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  have : Countable (memPts B.D.n) := Units.val_injective.countable
  inferInstance
def PosLinMonLinData (Θ : B.P r → κ → ℂ) (𝔲 : OptimalSubvarieties.Sub r) (PP : Finset (memPts B.D.n)) (c : ℝ) (Q : S → ℕ → B.P r → Prop) : Prop :=
  ∀ (f : Finset (MvPolynomial κ ℂ)) (ε : ℝ), (∀ P ∈ f, ∃ e, P.IsHomogeneous e) → 0 < ε → ∃ C : ℝ, ∀ s (k N : ℕ) (F : Finset (B.P r)),
    1 ≤ N → (∀ p ∈ F, mvPowerSeries PP c p ∧ (∀ P ∈ f, eval (Θ p) P = 0) ∧ minpolyIdentity (lieInProof_2 𝔲 p) p = k ∧ Q s N p) → C * (N : ℝ) ^ ε < F.card →
    ∃ x : ℂ → B.P r, MetricBallCondition x ∧ x 0 ∈ F ∧ (∀ t ∈ ball (0 : ℂ) 1, ∀ P ∈ f, eval (Θ (x t)) P = 0) ∧
      ∀ l, SubSubmoduleCondition l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ submoduleSubmodule l (x 0)) → MvPolynomialMetricCondition (1 + minpolyIdentity (l ⊓ lieInProof_2 𝔲 (x 0)) (x 0)) fun t => contDiffAtEqFderiv (x t)
theorem mvPowerSeries.zModIff {PP c} {p : B.P r} (h : mvPowerSeries PP c p) : p ∈ B.X r := ⟨h.1.1, h.2.elim fun _ u => u.2.1⟩
variable (a : SubmoduleFrameSubalgebraEmbGraphData) (x₀ : LieCanonicalHeightsAddBoundGraphData) (traceMemSpan : BaseVarSubMembershipCondition) (l1 : LieMinpolyIdentityCondition) (subIsSymm : OptimalSubvarieties.ThetaGaloisOrbits.IsSymmSubCondition 𝔲) {PP : Finset (memPts B.D.n)} {c : ℝ}
include a l1 subIsSymm
theorem submoduleSubmoduleGt_2 {Θ : B.P r → κ → ℂ} (h : ∀ (β : Type) [Fintype β] δ ε, 0 < ε → MvPolynomialTotalDegreeCondition Θ β δ ε {p | mvPowerSeries PP c p}) :
    PosLinMonLinData Θ 𝔲 PP c fun (_ : Unit) N p => ∃ l, IntegralIdentityLogCondition l p ∧ TotalDegreeCondition l N ∧ submoduleSubmodule l p ⊆ submoduleSubmodule (lieInProof_2 𝔲 p) p := fun f ε hf hε => by
  choose e he using fun P : f => hf P P.2
  obtain ⟨δ, hδ⟩ := Finite.exists_le e
  refine (h f δ ε hε).imp fun C h _ k N F n1 hF hc => ?_
  choose! l b1Impl b2Impl b3Impl using fun p m => (hF p m).2.2.2
  obtain ⟨_, m, p', m', u, x, u1, rfl, primrecGtUnpair, wittVector⟩ := h N F l (↑) n1 (fun P => ⟨_, hδ P, he P⟩)
    (fun p m => ⟨(hF p m).1, b1Impl p m, b2Impl p m, fun P => (hF p m).2.1 P P.2⟩) hc
  have L := (l1 g r B).2
  obtain ⟨n2Impl, toNNRealSubmodule, -⟩ := ((L _ _).2 ((L _ _).1 (b1Impl p' m')).1).2.2.1 _ u
  refine ⟨x, u1, m, fun t w P v => primrecGtUnpair t w ⟨P, v⟩, fun k v w => tendstoBound_5 (wittVector k v w) (Nat.add_le_add_left ?_ 1)⟩
  obtain ⟨⟨v1, v2⟩, v3, gLePow⟩ := And.intro (submoduleSubmoduleIdentity_4 a v n2Impl) (submoduleSubmoduleIdentity_4 a v ((L _ _).1 ((l1 g r B).1 𝔲 subIsSymm _ (hF _ m).1.zModIff).1).1)
  refine minpolyIdentityBound_4 l1 v1 v3 ?_
  rw [v2, gLePow, toNNRealSubmodule, ← statement_eq_proof_type a l1 subIsSymm (hF _ m').1.zModIff (b3Impl p' m' u) ((hF _ m').2.2.1.trans (hF _ m).2.2.1.symm).le]
  exact Set.inter_subset_inter_right _ (b3Impl p' m')
omit l1 subIsSymm
variable {B₂ : SubmoduleFinAttributeCandData (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : AdelicGaloisAction.SubgroupZModCondition_2 e) [Fintype κ] {θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ} {𝒯 finiteSet}
omit a in
theorem sIdentity_84 {s p s' p' : B.P r} (h : jjImpl e s p = jjImpl e s' p') : s = s' ∧ p = p' :=
  let ⟨u, v⟩ := sIdentity_15 (congrArg Prod.fst h)
  let ⟨u', v'⟩ := (AdelicGaloisAction.RangeIsAlgClosedCondition.elimBoundIff_2 _ _ _ _).1 (congrArg Prod.snd h)
  ⟨Prod.ext u u', Prod.ext v v'⟩
include q
theorem aevalNeEval {α : Type} [Fintype α] {η : SiegelModularVarieties.Pt (g + r) → α → ℂ} (n1 : ∀ T ∈ OptimalSubvarieties.detEqUniv g r, η T ≠ 0) (s1 : ∀ T ∈ OptimalSubvarieties.detEqUniv g r,
    ∀ T' ∈ OptimalSubvarieties.detEqUniv g r, IdealIndRenameBindData (η T) (η T') → ∃ γ ∈ OptimalSubvarieties.subgroupInProof_5 g r M, T' = SiegelModularVarieties.arithmeticActionImpl γ.1 T) (hb : B.D.Base M θ finiteSet) {f : Finset (MvPolynomial (α × κ) ℂ)} (hf : ∀ P ∈ f, ∃ e, P.IsHomogeneous e) :
    ∃ (β : Type) (_ : Fintype β) (δ : ℕ), ∀ s ∈ B.X r, ∃ f₂ : β → MvPolynomial _ ℂ, (∀ k, ∃ e ≤ δ, (f₂ k).IsHomogeneous e) ∧
      (∀ p, (∀ P ∈ f, eval (intermediateFieldIdentity η θ p) P = 0) → ∀ k, eval (intermediateFieldIdentity (artinLSeries_22 η) (AdelicGaloisAction.intermediateFieldIdentity e θ θ) (jjImpl e s p)) (f₂ k) = 0) ∧
      ∀ z ∈ B₂.X (r + r), (∀ k, eval (intermediateFieldIdentity (artinLSeries_22 η) (AdelicGaloisAction.intermediateFieldIdentity e θ θ) z) (f₂ k) = 0) → ∃ s' ∈ B.X r, ∃ p ∈ B.X r, z = jjImpl e s' p ∧
        (∃ γ : SiegelModularVarieties.submoduleAddSubmonoid (g + r) × memPts B.D.n, valuationStrictBound γ.1 γ.2 s = s') ∧ ∀ P ∈ f, eval (intermediateFieldIdentity η θ p) P = 0 := by
  choose d hd using fun P : f => hf P P.2
  obtain ⟨δ, hδ⟩ := Finite.exists_le d
  obtain ⟨ι, e1⟩ : ∃ ι : α × κ → α × κ → _, ∀ (s p : B.P r) i j, intermediateFieldIdentity (artinLSeries_22 η) (AdelicGaloisAction.intermediateFieldIdentity e θ θ) (jjImpl e s p) (ι i j) =
      intermediateFieldIdentity η θ s i * intermediateFieldIdentity η θ p j := ⟨fun i j => (some (i.1, j.1), i.2, j.2), fun s p i j => by
    simp only [intermediateFieldIdentity, jjImpl, artinLSeries_22, sIdentity_50, tIdentity_15, AdelicGaloisAction.intermediateFieldIdentity, inlIdentity_8, inrIdentity_3, Option.elim]
    ring⟩
  have e2 : ∀ (s p : B.P r) i (P : f), eval (intermediateFieldIdentity (artinLSeries_22 η) (AdelicGaloisAction.intermediateFieldIdentity e θ θ) (jjImpl e s p)) (rename (ι i) P.1) =
      intermediateFieldIdentity η θ s i ^ d P * eval (intermediateFieldIdentity η θ p) P.1 := fun s p i P => by
    rw [eval_rename, show intermediateFieldIdentity (artinLSeries_22 η) (AdelicGaloisAction.intermediateFieldIdentity e θ θ) (jjImpl e s p) ∘ ι i = intermediateFieldIdentity η θ s i • intermediateFieldIdentity η θ p from funext (e1 s p i), mvPolynomialIdentity_2 (hd P)]
  have n0 : ∀ p ∈ B.X r, ∃ i, intermediateFieldIdentity η θ p i ≠ 0 := fun p h =>
    let ⟨i, u⟩ := Function.ne_iff.1 (n1 _ h.1); let ⟨j, v⟩ := Function.ne_iff.1 (hb.model.ne _ h.2); ⟨(i, j), mul_ne_zero u v⟩
  refine ⟨(κ × κ) ⊕ ((α × κ) × f) ⊕ (α × κ) × (α × κ) × α × κ, inferInstance, δ + 1, fun s hs => ⟨Sum.elim (fun j => X (none, j)) (Sum.elim
      (fun i => rename (ι i.1) i.2.1) fun i => C (intermediateFieldIdentity η θ s i.1) * X (ι i.2.1 i.2.2) - C (intermediateFieldIdentity η θ s i.2.1) * X (ι i.1 i.2.2)),
    ?_, fun p m => ?_, ?_⟩⟩
  · rintro (j | i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    exacts [⟨1, le_add_self, isHomogeneous_X _ _⟩, ⟨_, (hδ i.2).trans le_self_add, (hd i.2).rename_isHomogeneous⟩,
      ⟨1, le_add_self, (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)⟩]
  · rintro (j | i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr, map_sub, map_mul, eval_C, eval_X, e1]
    · simp only [intermediateFieldIdentity, artinLSeries_22, jjImpl, sIdentity_50, tIdentity_15, Option.elim, if_true, zero_mul]
    · rw [e2, m _ i.2.2, mul_zero]
    · ring
  rintro ⟨T, y⟩ w u
  obtain ⟨y, y', rfl⟩ := uIdentity_2 e y
  obtain ⟨v2, v3⟩ := (q.2.1 _ _).1 w.2
  obtain ⟨T, T', rfl⟩ : ∃ s p, T = boundedDegreeMembership s p := ⟨_, _, by_contra fun v => by
    obtain ⟨⟨i, gLePow⟩, j, isDedekindDomainHeightOneSpectrum⟩ := And.intro (Function.ne_iff.1 (hb.model.ne _ v2)) (Function.ne_iff.1 (hb.model.ne _ v3))
    have := u (.inl (i, j))
    rw [Sum.elim_inl, eval_X, intermediateFieldIdentity, artinLSeries_22, Option.elim, if_neg v, one_mul] at this
    simp only [AdelicGaloisAction.intermediateFieldIdentity, inlIdentity_8, inrIdentity_3] at this
    exact mul_ne_zero gLePow isDedekindDomainHeightOneSpectrum this⟩
  obtain ⟨hCardEqCardFin, hAlgebraMapIdentity_21⟩ := ((a.l.lieCondition g r g r).1 _ _).1.1 w.1
  change ∀ k, eval (intermediateFieldIdentity _ _ (jjImpl e (T, y) (T', y'))) _ = 0 at u
  obtain ⟨⟨i, v1⟩, ⟨i', v6⟩, j, hResidue⟩ := And.intro (n0 s hs) (And.intro (n0 (T, y) ⟨hCardEqCardFin, v2⟩) (n0 (T', y') ⟨hAlgebraMapIdentity_21, v3⟩))
  refine ⟨(T, y), ⟨hCardEqCardFin, v2⟩, (T', y'), ⟨hAlgebraMapIdentity_21, v3⟩, rfl, ?_, fun P m => ?_⟩
  · have gLePow : intermediateFieldIdentity η θ (T, y) = (intermediateFieldIdentity η θ (T, y) i / intermediateFieldIdentity η θ s i) • intermediateFieldIdentity η θ s := funext fun k => by
      have := u (.inr (.inr (i, k, j)))
      simp only [Sum.elim_inr, map_sub, map_mul, eval_C, eval_X, e1] at this
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff v1]
      exact mul_right_cancel₀ hResidue (by linear_combination this)
    obtain ⟨v6, isDedekindDomainHeightOneSpectrum⟩ := neIffMulNeZeroIff (u := η s.1) (v := θ s.2) ⟨_, fun v => v6 (by rw [gLePow, v, zero_smul]; rfl), gLePow⟩ (n1 _ hCardEqCardFin)
      (hb.model.ne _ v2)
    obtain ⟨⟨γ, -, hAlgebraMapIdentity_21⟩, γ', -, hResidue⟩ := And.intro (s1 _ hs.1 _ hCardEqCardFin v6) ((hb.sep _ hs.2 _ v2).1 isDedekindDomainHeightOneSpectrum)
    exact ⟨(γ, γ'), Prod.ext hAlgebraMapIdentity_21.symm hResidue.symm⟩
  · have := u (.inr (.inl (i', ⟨P, m⟩)))
    rw [Sum.elim_inr, Sum.elim_inl, e2] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ v6)
include x₀
omit a in
theorem existsBall_2 {z : ℂ → B₂.P (r + r)} (u : MetricBallCondition z) {s p : B.P r} (u0 : z 0 = jjImpl e s p) {Q : B.P r → Prop} (h : ∀ t ∈ ball (0 : ℂ) 1,
    ∃ s' ∈ B.X r, ∃ p ∈ B.X r, z t = jjImpl e s' p ∧ (∃ γ : SiegelModularVarieties.submoduleAddSubmonoid (g + r) × memPts B.D.n, valuationStrictBound γ.1 γ.2 s = s') ∧ Q p) : ∃ x : ℂ → B.P r, MetricBallCondition x ∧
      p = x 0 ∧ (∀ t ∈ ball (0 : ℂ) 1, z t = jjImpl e s (x t) ∧ Q (x t)) ∧ ∀ n, MvPolynomialMetricCondition n (fun t => contDiffAtEqFderiv (z t)) → MvPolynomialMetricCondition n fun t => contDiffAtEqFderiv (x t) := by
  obtain ⟨φ, φ', k⟩ : ∃ φ φ' : _ → _, ∀ s ∈ B.X r, ∀ p ∈ B.X r, ∀ i, contDiffAtEqFderiv s i = contDiffAtEqFderiv (jjImpl e s p) (φ i) ∧ contDiffAtEqFderiv p i = contDiffAtEqFderiv (jjImpl e s p) (φ' i) :=
    ⟨Sum.map (Prod.map (elimBoxEq g r g r ∘ .inl) (elimBoxEq g r g r ∘ .inl)) (e ∘ .inl),
      Sum.map (Prod.map (elimBoxEq g r g r ∘ .inr) (elimBoxEq g r g r ∘ .inr)) (e ∘ .inr), fun s u p v => Sum.rec
        (fun i => ⟨congrFun₂ (sIdentity_50 s.1 p.1).symm i.1 i.2, congrFun₂ (tIdentity_15 s.1 p.1).symm i.1 i.2⟩) fun i =>
          ⟨((congrFun (elimBoundIdentity_12 q x₀.ch u.2 v.2) _).trans (elimBoundEqElim _ _ (.inl i))).symm,
            ((congrFun (elimBoundIdentity_12 q x₀.ch u.2 v.2) _).trans (elimBoundEqElim _ _ (.inr i))).symm⟩⟩
  choose! w w1Impl x x1 d1 d2 d3 using h
  replace k : ∀ t ∈ ball (0 : ℂ) 1, ∀ i, contDiffAtEqFderiv (w t) i = contDiffAtEqFderiv (z t) (φ i) ∧ contDiffAtEqFderiv (x t) i = contDiffAtEqFderiv (z t) (φ' i) := fun t m => by
    rw [d1 t m]; exact k _ (w1Impl t m) _ (x1 t m)
  have mulLePow : OpensDifferentiableAtToMulData fun t => contDiffAtEqFderiv (w t) := fun i => (recBallGt u _).congr fun t m => (k t m i).1
  have valuationIdentity_8 : OpensDifferentiableAtToMulData fun t => contDiffAtEqFderiv (x t) := fun i => (recBallGt u _).congr fun t m => (k t m i).2
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  obtain ⟨valueEqZero_18, eventuallyMem⟩ := sIdentity_84 (u0.symm.trans (d1 0 z0))
  have := countableMemPts (B := B) (r := r)
  have hPrimrecGtZip : ∀ t ∈ ball (0 : ℂ) 1, z t = jjImpl e s (x t) := fun t m => by
    rw [d1 t m, pEqZ x₀ (w1Impl t m) (w1Impl 0 z0) (funext fun i =>
      (Set.countable_range fun γ : SiegelModularVarieties.submoduleAddSubmonoid (g + r) × memPts B.D.n => contDiffAtEqFderiv (valuationStrictBound γ.1 γ.2 s) i).isTotallyDisconnected _
        (Set.image_subset_iff.2 fun t w => (d2 t w).imp fun _ e => congrArg (contDiffAtEqFderiv · i) e)
        ((convex_ball _ _).isPreconnected.image _ (mulLePow i).continuousOn) ⟨t, m, rfl⟩ ⟨0, z0, rfl⟩), ← valueEqZero_18]
  exact ⟨x, ⟨⟨fun i => valuationIdentity_8 (.inl i), fun t m => (x1 t m).1⟩, fun i => valuationIdentity_8 (.inr i), fun t m => (x1 t m).2,
    u.2.2.2.imp fun t m => ⟨m.1, fun v => m.2 (by rw [hPrimrecGtZip t m.1, v, hPrimrecGtZip 0 z0])⟩⟩, eventuallyMem, fun t m => ⟨hPrimrecGtZip t m, d3 t m⟩,
    fun n v j => (v (φ' ∘ j)).imp fun P o => ⟨o.1, fun t m => (congrArg (eval · P) (funext fun i => (k t m (j i)).2)).trans (o.2 t m)⟩⟩
include l1 subIsSymm
theorem twoOffGt (y₀ : SubgroupZModSpanIdentityDerivation) (two : MeasurableSpaceMeasureCondition) (submoduleInProof_8 : OptimalSubvarieties.OffMonoBaseVarTData g r M 𝒯) (hb : B.D.Base M θ finiteSet) (h : ∀ (β : Type) [Fintype β] δ ε, 0 < ε →
      MvPolynomialTotalDegreeCondition (intermediateFieldIdentity (artinLSeries_22 (OptimalSubvarieties.co M)) (AdelicGaloisAction.intermediateFieldIdentity e θ θ)) β δ ε {z | ∃ s p : B.P r, mvPowerSeries PP c s ∧ mvPowerSeries PP c p ∧ z = jjImpl e s p}) :
    PosLinMonLinData (intermediateFieldIdentity (OptimalSubvarieties.co M) θ) 𝔲 PP c fun (s : {s : B.P r // mvPowerSeries PP c s}) => SubmoduleSubmoduleLieCondition_3 e 𝔲 s.1 := fun f ε hf hε => by
  classical
  obtain ⟨E₂, e₂, q₂⟩ := y₀.pd B.E B.E
  obtain ⟨mapDomainEqDegree, -⟩ := two g r B B B₂ e E₂ e₂ q q₂
  obtain ⟨β, _, δ, k⟩ := aevalNeEval a q (fun T h => let ⟨i, u⟩ := (submoduleInProof_8.off T h).2 none; Function.ne_iff.2 ⟨_, u⟩) submoduleInProof_8.sep hb hf
  refine (h β δ ε hε).imp fun C h ⟨s, hs⟩ _ N F submoduleMatrix hF hc => ?_
  obtain ⟨f₂, f1, f2, f3Impl⟩ := k s hs.zModIff
  choose! l b1Impl b2Impl b3Impl using fun p m => (hF p m).2.2.2
  have ijImpl : Function.Injective (jjImpl e s) := fun _ _ v => (sIdentity_84 v).2
  obtain ⟨π, e2⟩ := ijImpl.hasLeftInverse
  obtain ⟨_, m₁, _, m₂, u, z, u1, u0, primrecGtUnpair, wittVector⟩ := h N (F.image (jjImpl e s)) (l ∘ π) f₂ submoduleMatrix f1 (Finset.forall_mem_image.2 fun p m => by
      rw [Function.comp_apply, e2]
      exact ⟨⟨s, p, hs, (hF p m).1, rfl⟩, b1Impl p m, b2Impl p m, f2 p (hF p m).2.1⟩) (by rwa [Finset.card_image_of_injective _ ijImpl])
  obtain ⟨⟨p, m, rfl⟩, p', m', rfl⟩ := And.intro (Finset.mem_image.1 m₁) (Finset.mem_image.1 m₂)
  rw [Function.comp_apply, e2] at u wittVector
  obtain ⟨x, x1, rfl, x2Impl, powBoundInProof_2⟩ := existsBall_2 x₀ q u1 u0 fun t w => f3Impl _ (ballInProof_3 u1 t w) (primrecGtUnpair t w)
  refine ⟨x, x1, m, fun t w => (x2Impl t w).2, fun k v w => ?_⟩
  have L := (l1 _ (r + r) B₂).2
  have ad := (((L _ _).1 (b1Impl p' m')).2 _).1 u
  obtain ⟨n2Impl, toNNRealSubmodule⟩ := (L _ _).1 ad
  obtain ⟨v3, gLePow⟩ := submoduleSubmoduleIdentity_4 a v (((l1 g r B).2 _ _).1 ((l1 g r B).1 𝔲 subIsSymm _ (hF _ m).1.zModIff).1).1
  obtain ⟨⟨k₂, k1Impl, k2Impl, -⟩, k₃, k3, k4, k5⟩ := And.intro (mapDomainEqDegree s hs.zModIff k _ v) (mapDomainEqDegree s hs.zModIff _ _ v3)
  obtain ⟨v1, v2⟩ := submoduleSubmoduleIdentity_4 a k1Impl n2Impl
  refine tendstoBound_5 (powBoundInProof_2 _ (wittVector k₂ k1Impl fun t o => k2Impl.ge ⟨_, w t o, (x2Impl t o).1.symm⟩)) (Nat.add_le_add_left ((minpolyIdentityBound_4 l1 v1 k3 ?_).trans k5.le) 1)
  rw [v2, k2Impl, k4, gLePow, ← statement_eq_proof_type a l1 subIsSymm (hF _ m').1.zModIff (b3Impl p' m' _ (hF _ m).1.zModIff ad) ((hF _ m').2.2.1.trans (hF _ m).2.2.1.symm).le]
  rintro _ ⟨⟨o, oneMemPow, rfl⟩, powBoundInProof⟩
  exact ⟨o, ⟨oneMemPow, b3Impl p' m' o ((((l1 g r B).2 _ _).2 v).2.1 oneMemPow) ((toNNRealSubmodule _).1 powBoundInProof)⟩, rfl⟩
end MixedShimura.J
