import P.MixedShimuraVarieties.MixedShimuraBounds.SubmoduleCompletionExplicitCondition
import P.MixedShimuraVarieties.CutOutByForms.DimSubfield
import P.PureShimuraVarieties.ShimuraDatumOperations.ResidualByPow
import P.MixedShimuraVarieties.MixedLieSubalgebras.Restrict
import P.MixedShimuraVarieties.MixedSiegelBounds.LeAddRightSelfLeFactorial
import P.PureShimuraBounds.ZariskiClosureBounds.AffineHeight
import P.PureShimuraBounds.ZariskiClosureBounds.PriorityExample

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.H.OfNatLePowThreeTheory
open Matrix PureShimura PureShimuraBounds.K PureShimuraBounds.K.P
open PureShimuraBounds (ContainsSpecialLinearImpl A submoduleCompletion casesZero ElimCardValuationSubringCondition mvPowerSeries_3 ExplicitInequalitiesImpl MatrixCardCondition intermediateFieldInProof_2 LstSubgroupCondition)
open SiegelModularVarieties (IdealIndRenameBindData spanBound)
open SiegelModularVarieties.F (isHomogeneousIdentity dim)

theorem ackMembership {P κ ι : Type} [Fintype κ] [Countable ι] {X W : Set P} {θ : P → κ → ℂ} {𝒯} (p2 : SiegelModularVarieties.F.BinaryPolynomialImpl) (k3 : SiegelModularVarieties.F.subgroupInProof_7)
    (m : SiegelModularVarieties.F.ModelInProof X θ 𝒯) (w : SiegelModularVarieties.F.Subvariety X (isHomogeneousIdentity θ) W) (C : ι → Set P) {d : ℕ}
    (h : ∀ p ∈ W, ∃ i, p ∈ C i ∧ SiegelModularVarieties.F.ClosedImpl X (isHomogeneousIdentity θ) (C i) ∧ dim X (isHomogeneousIdentity θ) (C i) ≤ d) : ∃ i, W ⊆ C i ∧ dim X (isHomogeneousIdentity θ) (C i) ≤ d := by
  choose! s hs using fun i (c : SiegelModularVarieties.F.ClosedImpl X (isHomogeneousIdentity θ) (C i)) => ((k3 _ _ X θ).1 _ c).1
  obtain ⟨p, a, b⟩ := (p2 _ _ X θ 𝒯 m).1 W (⋃ i, (Subfield.closure (s i : Set ℂ) : Set ℂ)) w (Set.countable_iUnion fun i =>
    Set.countable_coe_iff.1 (Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))))
  obtain ⟨i, c, d, e⟩ := h p a
  obtain ⟨T, t, o⟩ := hs i d
  refine ⟨i, fun z y => o.ge ⟨(b y).1, fun f u => (b y).2 f ?_ ((o.le c).2 f u)⟩, e⟩
  obtain ⟨k, Q, h1, h2, h3⟩ := t u
  exact ⟨k, Q, h1, fun m => Set.mem_iUnion.2 ⟨i, h2 m⟩, h3⟩
theorem grImpl {F S} (N : ExplicitInequalitiesImpl F S) {D E : Dt} {M R : ℕ} (d : mvPowerSeries_3 D R) (d' : mvPowerSeries_3 E R) (l : PureShimuraBounds.subringInProof M R) (c : Fin D.n → Fin E.n)
    (h : ∀ x y : MatrixMvPolynomialCondition E.n ℚ, (fun a => (ad E.L ℚ x *ᵥ y) (c a)) = ad D.L ℚ (fun a => x (c a)) *ᵥ fun a => y (c a))
    (m : ∀ z ∈ E.X, (fun a => z (c a)) ∈ D.X) : ElimCardValuationSubringCondition (F R) (MatrixCardCondition E.X ((S.C E).θ 3) fun z => (S.C D).θ M fun a => z (c a)) := by
  obtain ⟨α, e⟩ : ∃ α : Matrix (Fin D.n) (Fin E.n) ℚ, ∀ a k, α a k = if c a = k then 1 else 0 := ⟨of _, fun _ _ => rfl⟩
  have k : ∀ z, α *ᵥ z = fun a => z (c a) := fun z => funext fun a => by simp [e, mulVec, dotProduct]
  have k' : ∀ z, matrixInProof_4 α *ᵥ z + 0 = fun a => z (c a) := fun z => funext fun a => by
    simp [e, matrixInProof_4, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
  have p : 1 ≤ R := le_trans (by decide) d.1
  have := N.grImpl E D α 0 3 M R d' d ⟨three_pos, dvd_rfl, le_trans (by decide) d.1⟩ l (fun a k => by
      rw [e]; split_ifs
      exacts [PureShimuraBounds.AckLeAckLtAckRightTheory.subringInProof_14 (c := 1) (Int.ofNat_le.2 p) p, PureShimuraBounds.AckLeAckLtAckRightTheory.subringCard p]) (fun _ => PureShimuraBounds.AckLeAckLtAckRightTheory.subringCard p)
    ⟨fun x => ext_iff_mulVec.2 fun y => by rw [← mulVec_mulVec, ← mulVec_mulVec, k, k, k, h], ⟨by simp [ad],
      Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => by
        rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨fun _ _ _ z => by rw [(Submodule.mem_bot ℚ).1 z, mulVec_zero]; exact zero_mem _,
          zero_mem _⟩ : D.subDep 0 ≤ ⊥) u), mulVec_zero]⟩, fun z u => k' z ▸ m z u⟩
  simpa only [k'] using this
theorem lift {s : PureShimuraBounds.K.Sc} {β : Type} [LstSubgroupCondition ℂ β] {C : β → Prop} (h : ElimCardValuationSubringCondition (s.mvPolynomialInProof_3 4) C) (c : PureShimuraBounds.contDiffAtEqFderiv ℂ β ≤ s.mvPolynomialInProof_3 9) (α : Type) [LstSubgroupCondition ℂ α] (f : α → β)
    (j : ℕ) [MvPolynomialCarrier_3 ℂ s f j] : logDet intermediateFieldInProof_2 s (fun _ a => C (f a)) (max 9 j + 1) := logDet.comp (S := fun _ => C) ⟨c, eqvAddSubmonoid h s.up⟩ α f j
set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem coneImpl {s : PureShimuraBounds.K.Sc} [FInProof intermediateFieldInProof_2 s] {κ infinitePlaceInProof μ ν ν' : Type} [Fintype κ] [Fintype infinitePlaceInProof] [Fintype μ] [Fintype ν] [Fintype ν']
    [mulIdentity s (Fintype.card κ) 4] [mulIdentity s (Fintype.card infinitePlaceInProof) 4] [mulIdentity s (Fintype.card μ) 4] [mulIdentity s (Fintype.card ν) 4] [mulIdentity s (Fintype.card ν') 4]
    {C : (κ → ℂ) → Prop} {Q : (ν → ℂ) → Prop} {G₁ : (ν → ℂ) × (ν' → ℂ) → Prop} {G₂ : (ν → ℂ) × (μ → ℂ) → Prop}
    {G : (infinitePlaceInProof → ℂ) × (ν' → ℂ) → Prop} (ι : infinitePlaceInProof → κ) (c : ElimCardValuationSubringCondition (s.mvPolynomialInProof_3 4) C) (q : ElimCardValuationSubringCondition (s.mvPolynomialInProof_3 4) Q) (g₁ : ElimCardValuationSubringCondition (s.mvPolynomialInProof_3 4) G₁) (g₂ : ElimCardValuationSubringCondition (s.mvPolynomialInProof_3 4) G₂)
    (g : ElimCardValuationSubringCondition (s.mvPolynomialInProof_3 4) G) : ElimCardValuationSubringCondition (s.mvPolynomialInProof_3 40) fun z : κ × μ → ℂ =>
      ∃ u v w b, C u ∧ Q w ∧ G₁ (w, b) ∧ G₂ (w, v) ∧ G (u ∘ ι, b) ∧ ∀ i, z i = u i.1 * v i.2 := by
  have c := lift c (subgroupEquivEval s _ _)
  have q := lift q (subgroupEquivEval s _ _)
  have g₁ := lift g₁ (subgroupEquivEval s _ _)
  have g₂ := lift g₂ (subgroupEquivEval s _ _)
  have g := lift g (subgroupEquivEval s _ _)
  exact aMembership_2 s 40

open MixedShimura MixedShimura.SubmoduleFinAttributeCandData PureShimura.AdelicGaloisAction.ShimuraDatumOperations
theorem cmpCon (a : SubmoduleFrameSubalgebraEmbGraphData) (xs : LieCanonicalHeightsAddBoundGraphData) (lp : AdelicGaloisAction.SubMembershipMemPtsCondition) : SubmoduleCompletionExplicitCondition_10 := by
  rintro cmp con aevalIdentityElim powDvdEval monoBaseVar F S g0Impl N subMembershipAddBound addBoundMinpolyIdentity_2 tgt g M lv ⟨r, 𝔲, 𝒟, B⟩ - R ⟨⟨finiteTypeEqSpec, -⟩, mulBoundInProof⟩ l x ad sz
  dsimp only at finiteTypeEqSpec mulBoundInProof l x ad sz ⊢
  have maxLeMaxRightMap : 3 ∣ M := lv.aDvdM three_pos (le_trans (by omega) (SiegelOptimalBounds.rBound 8 _))
  have matrixInProof_60 : M ≤ R := (SiegelOptimalBounds.rBound 95 M).trans finiteTypeEqSpec.1
  have matrixGeneralLinearGroup_2 : g ≤ R := le_self_add.trans finiteTypeEqSpec.2
  have SubmoduleValuationConditionCondition : PureShimuraBounds.subringInProof M R := ⟨lv.1, maxLeMaxRightMap, matrixInProof_60⟩
  have b0Impl := ((S.C B.D).base M lv.1 maxLeMaxRightMap).1
  have b3Impl := ((S.C B.E).base 3 three_pos dvd_rfl).1
  have lm := aevalIdentityElim g M (lv.mono (by omega) le_rfl) r B _ _ _ b0Impl
  obtain ⟨U, valueNeZero_26, submoduleInProof_166, totalDegreeIffEval, H⟩ := tgt g r B R l x mulBoundInProof finiteTypeEqSpec.2 ad sz
  obtain ⟨G, instLogDetMax, hG⟩ := addBoundMinpolyIdentity_2 g B.DsImpl B.ρ B.π B.singleIdentity_6 M R lv finiteTypeEqSpec.1 matrixGeneralLinearGroup_2 mulBoundInProof.2.1 mulBoundInProof.2.2.2
  obtain ⟨𝒯, finsuppAntidiagIffDegree⟩ := lm.mod
  have n1 := a.G.f.submoduleMatrix_13 _ _ _ (a.G.f.coeffX_2 _ _ _ _ _ finsuppAntidiagIffDegree).1
  have finrankEqProd : ∀ {k}, IntegralIdentityLogCondition k x → SubSubmoduleCondition k x := fun h => ⟨(((a.l.extInProof_3 g r).2.2 _ h.1.1).2.2.1 _ h.1).1, PureShimura.L.submoduleSpanInduction h.2⟩
  have cW : AdelicGaloisAction.submoduleResidueField B.E 3 (PureShimura.fixedFieldMemIcc (B.E.subMembership 3) (B.E.submoduleSubmodule U (B.filterInProof_4 x))) := (xs.evalGt _ _ _ _ _ three_pos dvd_rfl b3Impl _).1
    (xs.alg _ _ _ _ _ three_pos dvd_rfl b3Impl U _ (PureShimura.L.submoduleSpanInduction valueNeZero_26.2)).1.1
  have nonnegativeStarIdentity : ∀ {P : Type} {X W : Set P} {𝓕}, SiegelModularVarieties.F.ClosedImpl X 𝓕 W → W ⊆ X := fun ⟨_, _, e⟩ => e ▸ Set.sep_subset _ _
  have πX : ∀ T ∈ OptimalSubvarieties.detEqUniv g r, B.π (OptimalSubvarieties.rankLeMinpoly T) ∈ B.DsImpl.X := fun T h => B.singleIdentity_6.2.2.2.2.1.1 h.2
  have xMembership_2 : ∀ z ∈ B.X r, B.filterInProof_4 z ∈ B.E.X := fun z h => (B.prodIdentity_2.2.1 _ _).2 ⟨πX _ h.1, h.2⟩
  have hFibIdentity : submoduleSubmodule l x ⊆ B.X r := fun z h => ⟨h.1.1, ((B.prodIdentity_2.2.1 _ _).1 h.2.1).2⟩
  have i1Impl : ∀ z ∈ B.X r, z ∈ SubmoduleFinAttributeCandData.fixedFieldMemIcc M (submoduleSubmodule (l.1, ⊤) x) ↔ z.1 ∈ SiegelModularVarieties.fixedFieldMemIcc (OptimalSubvarieties.subgroupInProof_5 g r M) (OptimalSubvarieties.submoduleSubmodule l.1 x.1) := fun z h =>
    ⟨fun ⟨γ, u, _, _, w, v, e⟩ => ⟨γ, u, w.1, v.1, congrArg Prod.fst e⟩, fun ⟨γ, u, T, v, e⟩ =>
      ⟨γ, u, 1, one_mem _, (T, z.2), ⟨v, xMembership_2 (T, z.2) ⟨v.1, h.2⟩, PureShimura.L.yMemSubmodule⟩, Prod.ext e (arithmeticActionEqY_3 _).symm⟩⟩
  have ratFunc_6 := n1.1 _ _ (lm.alg (l.1, ⊤) x (finrankEqProd ⟨ad.1, ad.2.1, fun _ _ _ _ => trivial, PureShimura.L.yMemSubmodule⟩)).1.1
    ((((monoBaseVar g M lv r 𝔲 𝒟 maxLeMaxRightMap B _ _ _ b0Impl).2.1 ⊤).1 _).1 (powDvdEval g M lv r 𝔲 𝒟 maxLeMaxRightMap B _ _ _ b0Impl _ cW)).1
  have posOfNeZero := lm.alg l x (finrankEqProd ad)
  have cn : ∀ T ∈ OptimalSubvarieties.detEqUniv g r, ∀ t : ℂ, t ≠ 0 → IdealIndRenameBindData (spanBound M (OptimalSubvarieties.rankLeMinpoly T)) ((t • OptimalSubvarieties.co M T) ∘ fun c => (none, c)) := fun T h t t0 =>
    ⟨t, t0, funext fun c => congrArg (t * ·) (((a.b.hB1 g r).1 T h).2.2.2 M (none, c)).2⟩
  let s := monoMvPolynomial g0Impl mulBoundInProof.1.1
  have u0 : R ≤ F R := s.up (i := 0) (j := 1)
  have u1 : F R ≤ s.mvPolynomialInProof_3 4 := s.up (i := 1)
  have := ForAllDataInProof.intermediateFieldInProof_11.monoMvPolynomial g0Impl mulBoundInProof.1.1
  have : PureShimuraBounds.K.mulIdentity s g 0 := ⟨matrixGeneralLinearGroup_2⟩
  have : PureShimuraBounds.K.mulIdentity s r 0 := ⟨le_add_self.trans finiteTypeEqSpec.2⟩
  have : PureShimuraBounds.K.mulIdentity s M 0 := ⟨matrixInProof_60⟩
  have k1Impl : PureShimuraBounds.K.mulIdentity s (Fintype.card (OptimalSubvarieties.elimAddCases g r M)) 4 := ⟨subgroupEquivEval s _ _⟩
  have k2Impl : PureShimuraBounds.K.mulIdentity s (Fintype.card (SiegelModularVarieties.toLexInProof g M)) 4 := ⟨subgroupEquivEval s _ _⟩
  have k3 := fun D M' (d : mvPowerSeries_3 D R) (v : PureShimuraBounds.subringInProof M' R) =>
    (⟨(Fintype.card_fin _).trans_le ((N.nm D M' R d v).r.trans u1)⟩ : PureShimuraBounds.K.mulIdentity s (Fintype.card (Fin ((S.C D).r M'))) 4)
  have := k3 _ _ mulBoundInProof.1 SubmoduleValuationConditionCondition
  have := k3 _ _ mulBoundInProof.2.1 SubmoduleValuationConditionCondition
  have := k3 _ 3 mulBoundInProof.2.2.1 ⟨three_pos, dvd_rfl, le_trans (by decide) mulBoundInProof.1.1⟩
  have g1 := grImpl N mulBoundInProof.2.1 mulBoundInProof.2.2.1 SubmoduleValuationConditionCondition (fun i => B.e (.inl i)) (fun x y => by
    obtain ⟨x, x', rfl⟩ := uIdentity_2 B.e x
    obtain ⟨y, y', rfl⟩ := uIdentity_2 B.e y
    simp only [B.prodIdentity_2.1, surjectiveMulVecEq, inlIdentity_8]) fun z m => by
      obtain ⟨x, x', rfl⟩ := uIdentity_2 B.e z
      simpa only [inlIdentity_8] using ((B.prodIdentity_2.2.1 _ _).1 m).1
  have g2 := grImpl N mulBoundInProof.1 mulBoundInProof.2.2.1 SubmoduleValuationConditionCondition (fun i => B.e (.inr i)) (fun x y => by
    obtain ⟨x, x', rfl⟩ := uIdentity_2 B.e x
    obtain ⟨y, y', rfl⟩ := uIdentity_2 B.e y
    simp only [B.prodIdentity_2.1, surjectiveMulVecEq, inrIdentity_3]) fun z m => by
      obtain ⟨x, x', rfl⟩ := uIdentity_2 B.e z
      simpa only [inrIdentity_3] using ((B.prodIdentity_2.2.1 _ _).1 m).2
  have detLaw := coneImpl (s := s) (fun c => (none, c)) (eqvAddSubmonoid (con g M lv r R finiteTypeEqSpec _ _ ad.1 sz.1) (powBoundInProof_5 g0Impl (n := 4) (by omega) R))
    (eqvAddSubmonoid (subMembershipAddBound B.E (F R) ⟨s.factorialBoundIdentity 1, ⟨mulBoundInProof.2.2.1.2.1.1.trans u0, fun i j k => (mulBoundInProof.2.2.1.2.1.2 i j k).trans (Int.ofNat_le.2 u0)⟩,
      fun j => PureShimuraBounds.AckLeAckLtAckRightTheory.subringMono (mulBoundInProof.2.2.1.2.2 j) u0⟩ U _ valueNeZero_26.2 totalDegreeIffEval) (s.up (i := 2))) (eqvAddSubmonoid g1 u1) (eqvAddSubmonoid g2 u1) (eqvAddSubmonoid instLogDetMax u1)
  refine eqvAddSubmonoid (cmp _ _ _ _ 𝒯 (s.mvPolynomialInProof_3 40) _ _ finsuppAntidiagIffDegree (s.factorialBoundIdentity 40) (subgroupEquivEval s _ _) ratFunc_6 ⟨⟨posOfNeZero.1, fun z h => ?_⟩, fun W ⟨w, intermediateFieldSubsetAdjoin_3⟩ inrEqPow => ?_⟩
    ((congrArg (ElimCardValuationSubringCondition _) (funext fun z => propext ⟨?_, ?_⟩)).mpr detLaw)) ((g0Impl.le _).trans ((s.succImpl 40).ge.trans (s.up (j := 99))))
  · have realInProof_2 := nonnegativeStarIdentity posOfNeZero.1.1 h
    obtain ⟨γ, u, δ, v, w, m, e⟩ := h
    exact OptimalSubvarieties.N.ackMembershipMembership ratFunc_6 ⟨xMembership ⟨m.1, m.2.1, PureShimura.L.yMemSubmodule⟩, hFibIdentity m, 1, one_mem _, _, (submoduleInProof_166.ge m).2, (arithmeticActionEqY_3 _).symm⟩ realInProof_2
      ((lm.sep w (hFibIdentity m) z realInProof_2).2 ⟨γ, u, δ, v, w, rfl, e⟩)
  · have : Countable (SiegelModularVarieties.matrixSymplecticGroup (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
    have : Countable (SiegelModularVarieties.submoduleAddSubmonoid (g + r)) := Subtype.countable
    have : Countable (FlipCondition B.E.n ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
    have : Countable (memPts B.E.n) := Units.val_injective.countable
    obtain ⟨i, analyticAtEqDet, le⟩ := ackMembership a.G.f.binaryPolynomial a.G.f.subgroupInProof_21 finsuppAntidiagIffDegree w (fun i : SiegelModularVarieties.submoduleAddSubmonoid (g + r) × memPts B.E.n => SubmoduleFinAttributeCandData.fixedFieldMemIcc M {w ∈ B.X r |
        w.1 ∈ SiegelModularVarieties.arithmeticActionImpl i.1.1 '' OptimalSubvarieties.submoduleSubmodule l.1 x.1 ∧ B.filterInProof_4 w ∈ arithmeticAction i.2 '' B.E.submoduleSubmodule U (B.filterInProof_4 x)}) (d := minpolyIdentity l x) fun p h => by
      obtain ⟨y1Impl, pXImpl, η, hη, y, hy, e⟩ := intermediateFieldSubsetAdjoin_3 h
      obtain ⟨γ, hγ, T, hT, e'⟩ := (i1Impl p pXImpl).1 y1Impl
      obtain ⟨k, mulIdentity_16, le, valuationSubringInProof_3⟩ := H γ (OptimalSubvarieties.baseVarInProof_2 a.l hγ) η hη p pXImpl ⟨T, hT, e'.symm⟩ ⟨y, hy, e.symm⟩
      have := lm.alg k p mulIdentity_16
      rw [valuationSubringInProof_3] at this
      exact ⟨(γ, η), xMembership ⟨pXImpl, ⟨T, hT, e'.symm⟩, y, hy, e.symm⟩, this.1.1, this.2.trans_le le⟩
    by_contra nn
    exact ((n1.2.2.2.2 _ posOfNeZero.1).2 W w ⟨inrEqPow, nn⟩).not_ge ((n1.2.2.2.1 _ _ analyticAtEqDet).trans (le.trans posOfNeZero.2.ge))
  · rintro ⟨p, ⟨y1Impl, pXImpl, derivationGt⟩, t, t0, rfl⟩
    exact ⟨t • OptimalSubvarieties.co M p.1, (S.C B.D).θ M p.2, (S.C B.E).θ 3 (B.filterInProof_4 p), (S.C B.DsImpl).θ M (B.π (OptimalSubvarieties.rankLeMinpoly p.1)),
      ⟨p.1, (i1Impl p pXImpl).1 y1Impl, t, t0, rfl⟩, ⟨_, derivationGt, 1, one_ne_zero, (one_smul _ _).symm⟩,
      ⟨B.filterInProof_4 p, xMembership_2 p pXImpl, 1, 1, one_ne_zero, one_ne_zero, by simp only [one_smul, filterInProof_4, inlIdentity_8]⟩,
      ⟨B.filterInProof_4 p, xMembership_2 p pXImpl, 1, 1, one_ne_zero, one_ne_zero, by simp only [one_smul, filterInProof_4, inrIdentity_3]⟩,
      (hG _ pXImpl.1.2 _ (πX _ pXImpl.1) _ _ (cn _ pXImpl.1 t t0) ⟨1, one_ne_zero, (one_smul _ _).symm⟩).2 ⟨1, one_mem _, _, rfl, (arithmeticActionEqY_3 _).symm⟩,
      fun i => (mul_assoc _ _ _).symm⟩
  rintro ⟨_, v, w, b, ⟨T, hT, t, t0, rfl⟩, ⟨y, derivationGt, t', t1, p0⟩, ⟨y1Impl, m1, s1, s1', n1, hNeZeroIffDistinct, e1⟩, ⟨y2, prodEqMul, s2, s2', n2Impl, hNeZeroIffDistinct_2, e2⟩, hg, hz⟩
  have hBaseVarIdentity : T ∈ OptimalSubvarieties.detEqUniv g r := let ⟨_, u, _, v, e⟩ := hT; e ▸ OptimalSubvarieties.arithmeticActionMembership a.G a.l (OptimalSubvarieties.baseVarInProof_2 a.l u) v.1
  obtain ⟨y, y', rfl⟩ := uIdentity_2 B.e y
  obtain ⟨l1, l2Impl, -⟩ := lp _ _ _ _ B.prodIdentity_2
  have k : ∀ z ∈ B.E.X, ∀ c : ℂ, c ≠ 0 → w = c • (S.C B.E).θ 3 z →
      ∃ α ∈ B.DsImpl.subMembership 3, ∃ β ∈ B.D.subMembership 3, z = AdelicGaloisAction.degreeOfEqMinpoly B.e (arithmeticAction α y) (arithmeticAction β y') := fun z m c c0 e => by
    obtain ⟨η, u, rfl⟩ := (b3Impl.sep _ (nonnegativeStarIdentity cW.1 derivationGt) z m).1 ⟨c⁻¹ * t', mul_ne_zero (inv_ne_zero c0) t1, by
      rw [mul_smul, eq_inv_smul_iff₀ c0, ← e, p0]⟩
    obtain ⟨α, u1, β, primrecGtUnpair, e⟩ := (l1 3 η dvd_rfl).1 u
    exact ⟨α, u1, β, primrecGtUnpair, arithmeticActionIdentity_36 e⟩
  obtain ⟨α, a1, _, -, rfl⟩ := k y1Impl m1 s1 n1 (congrArg Prod.fst e1 :)
  obtain ⟨_, -, β, a2, rfl⟩ := k y2 prodEqMul s2 n2Impl (congrArg Prod.fst e2 :)
  simp only [inlIdentity_8, inrIdentity_3, Prod.mk.injEq] at e1 e2
  obtain ⟨c, a3, _, rfl, e3Impl⟩ := (hG _ hBaseVarIdentity.2 _ ((B.prodIdentity_2.2.1 _ _).1 m1).1 _ _ (cn T hBaseVarIdentity t t0) ⟨s1', hNeZeroIffDistinct, e1.2⟩).1 hg
  obtain ⟨η, e4⟩ := l2Impl (c⁻¹ * α) β
  have pXImpl : (T, arithmeticAction β y') ∈ B.X r := ⟨hBaseVarIdentity, ((B.prodIdentity_2.2.1 _ _).1 prodEqMul).2⟩
  refine ⟨_, ⟨(i1Impl _ pXImpl).2 hT, pXImpl, cW.2.le ⟨η, (l1 3 η dvd_rfl).2 ⟨_, mul_mem (inv_mem (subMembershipLePow xs.lv _ maxLeMaxRightMap a3)) a1, β, a2, e4⟩, _, derivationGt, ?_⟩⟩,
    t * s2', mul_ne_zero t0 hNeZeroIffDistinct_2, funext fun i => ?_⟩
  · rw [arithmeticActionIdentity_36 e4, arithmeticActionIdentity_89, e3Impl, ← arithmeticActionIdentity_89, inv_mul_cancel, arithmeticActionEqY_3]; rfl
  · simp only [hz, e2.2, intermediateFieldIdentity, Pi.smul_apply, smul_eq_mul]; ring

end MixedShimuraBounds.H.OfNatLePowThreeTheory
