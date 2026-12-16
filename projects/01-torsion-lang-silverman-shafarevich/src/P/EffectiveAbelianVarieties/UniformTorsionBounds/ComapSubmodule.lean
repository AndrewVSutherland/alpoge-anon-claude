import P.EffectiveAbelianVarieties.UniformTorsionBounds.HImageDisjoint

set_option autoImplicit false
noncomputable section
namespace TorsionPoints
open Matrix Module
open SiegelModularVarieties.MumfordTateBounds (snocLast)
open Fintype (card)

structure SubmoduleMatrixFrameData : Prop where
  torsionPoints_11 : IsSaturatedAddSubmonoidCondition
  torsionPoints_14 : AddSubmonoidOneCondition_2
  avg : LamSurjectiveCondition
  key : hImageDisjoint
  tendstoLeSub : AddSubmonoidOneCondition
  adjoinMembership_2 : MvPolynomialCardCondition_6
  tor : TorsionPointsIsOfFinAddOrder
  sub : GeneralTypeIsAlgebraicCondition
  evalDistinct : OneSubCondition
  iso : ContainsSpecialLinearCardCondition_2
  ord : BasisIntermediateFieldCondition
  num : PrimrecPrimrecRelCondition_2
  leRflSubMembership : MatrixSubgroupCondition
  spanIdentity_17 : ContainsSpecialLinearMinpoly
  continuousLinearMapProj : MatrixContainsSpecialLinearCondition
  torsionPoints : MatrixCoreCondition
  rootMultiplicityEqD : SnocLastCondition
  torsionPoints_23 : GrpOverCondition_3
  torsionPoints_20 : SnocLastCondition_2
  matrixIdentity_63 : ElimInrGroundCondition

variable {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {L : EvenAevalIdentityValuationData Γ ι} {L' : EvenAevalIdentityValuationData Γ κ}
  {X Y R h : ℕ} {k : snocLast} {r : subgroupRingAut k →* Γ} {χ : Γ → subringZMod} {Δ : Subgroup Γ}

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem Small.mono {S : Set (Matrix κ ι ℤ)} (l : X ≤ Y) (s : Small X S) : Small Y S := fun _ m =>
  AddSubgroup.closure_mono (fun _ b => by exact ⟨b.1, fun i j => (b.2 i j).trans (Nat.cast_le.2 l)⟩) (s m)
theorem Order.mono {O : Subring (Matrix ι ι ℤ)} (l : X ≤ Y) (s : Order X O) : Order Y O :=
  ⟨s.1.mono l, s.2.imp fun _ => Exists.imp fun _ b => ⟨b.1, b.2.trans (Nat.cast_le.2 l)⟩⟩
theorem Datum.mono {x} (l : X ≤ Y) (s : Datum (ι := ι) X x) : Datum Y x :=
  ⟨s.1.mono l, fun i j => (s.2.1 i j).trans (Nat.cast_le.2 l), s.2.2.trans (Nat.cast_le.2 l)⟩
theorem FullImpl.mono (l : X ≤ Y) (s : FullImpl L Δ X) : FullImpl L Δ Y := fun L₁ i =>
  (s L₁ i).imp fun _ b => ⟨b.1.trans l, b.2⟩
theorem ValuationLamCondition.mono (l : X ≤ Y) : ValuationLamCondition L Δ X → ValuationLamCondition L Δ Y := fun ⟨γ, O, a, b⟩ => ⟨γ, O, a.mono l, b⟩
theorem BinaryPolynomialSourceConditionSub.mono {j : Matrix ι ι ℝ} (l : X ≤ Y) : BinaryPolynomialSourceConditionSub j X → BinaryPolynomialSourceConditionSub j Y := fun ⟨γ, j₁, E, a, b, c⟩ => ⟨γ, j₁, E, a, b, c.mono l⟩
theorem subsemiringDep.mono (l : X ≤ Y) (s : subsemiringDep L L' Δ X) : subsemiringDep L L' Δ Y := fun a =>
  let ⟨b, m, δ, c, d⟩ := s a; ⟨b, m, δ, c.trans l, d⟩
theorem HeightOneSpectrumAsIdealCondition.mono {c} (l : X ≤ Y) (p : HeightOneSpectrumAsIdealCondition L L' r c X) : HeightOneSpectrumAsIdealCondition L L' r c Y :=
  ⟨fun Δ => (p.ord Δ).mono l, p.torsionPoints.mono l, fun Δ => (p.iso Δ).mono l, p.canonicalHeights_22.imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩,
    fun n H s => let ⟨N, u, m, a, b, d⟩ := p.sub n H s; ⟨N, u, m, a, b.trans l, d⟩,
    fun n H s a b => p.adjoinMembership_2 n H s a (l.trans_lt b), fun n => (p.evalDistinct n).imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩,
    fun n => (p.tor n).imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩⟩
theorem botIdentity_43 : Hom L L' ⊥ = Hom (.stabInProof_5 L.j) (.stabInProof_5 L'.j) ⊥ := by
  ext a
  refine and_congr Iff.rfl (iff_of_true ?_ ?_) <;> intro s m <;> rw [Subgroup.mem_bot.1 m, map_one, map_one] <;> simp
theorem CardSubringZModCondition.comapSubmodule (i : CardSubringZModCondition L L') : CardSubringZModCondition (L.comapSubmodule r) (L'.comapSubmodule r) :=
  let ⟨a, T, m, b⟩ := i; ⟨a, T, ⟨m.1, fun s _ => m.2 (r s) trivial⟩, b⟩
theorem Sc.mono {h'} (s : Sc h R) (l : h' ≤ h) : Sc h' R := ⟨s.1, fun _ a => s.2 _ (a.trans l)⟩

namespace SubmoduleMatrixFrameData
variable (o : SubmoduleMatrixFrameData) (s : Sc h R) (f : FiniteDimensional ℚ k)
include o s f

theorem sMemEval {L : EvenAevalIdentityValuationData (subgroupRingAut k) ι} (l : 4 * card ι ≤ h) (m : intermediateFieldMatrix k L) :
    (∃ N ≤ finrankEqSubmodule 18 R (finrank ℚ k), Proj (Hom (.stabInProof_5 L.j) (.stabInProof_5 L.j) ⊥) N) ∧ BinaryPolynomialSourceConditionSub L.j (finrankEqSubmodule 25 R (finrank ℚ k)) := by
  obtain ⟨τ, a, b⟩ := o.matrixIdentity_63 k ι L m
  obtain ⟨γ, 𝔥, c, d, e⟩ := o.leRflSubMembership _ R k τ (s.mono l) f a
  have q := (s.2 _ l).2.2
  have b' := (o.continuousLinearMapProj ι _ R 0 τ _ s.1 q b a.1).1 γ
  have x : Core _ _ := ⟨c, o.spanIdentity_17 _ R _ _ 𝔥 s.1 q d e⟩
  have y := o.num.1 9 16 17 R _ (finrank ℚ k) s.1 (by omega) (by omega) le_rfl
  obtain ⟨N, n₁, n₂, -⟩ := (o.continuousLinearMapProj ι _ R _ _ _ s.1 q b' c.1).2 x
  exact ⟨⟨N, n₁.trans (o.num.1 4 17 18 R _ _ s.1 (by omega) (by omega) y), n₂⟩,
    (o.torsionPoints ι _ R _ _ _ (s.mono l) b' x).mono (o.num.1 24 17 25 R _ _ s.1 (by omega) (by omega) y)⟩

theorem submoduleMembership_2 (l : 4 * card ι ≤ h) (g : ValuationCondition k r χ L) (Δ) : FullImpl L Δ (finrankEqSubmodule 19 R (finrank ℚ k)) := fun L₁ i => by
  obtain ⟨N, a, b⟩ := (o.sMemEval s f l ((o.torsionPoints_20 k ι ι _).1 _ i.comapSubmodule g.dimEqDim)).1
  obtain ⟨m, c, d⟩ := o.avg _ _ L₁ χ N Δ (((o.torsionPoints_11 _ _ _ L₁ L).2.2.1 i).2.2 χ g.mNePolynomial) ((o.torsionPoints_14 _ _ _ L₁ L).1 i g.inlEqMvPolynomial)
    (botIdentity_43 (L := L₁) (L' := L₁) ▸ b)
  have q := (s.2 _ l).2.2
  exact ⟨_, ((Nat.mul_le_mul_right N c).trans ((o.num.2.1 0 R N s.1).2.2 _ (by omega)).1).trans
    (o.num.1 1 18 19 R _ _ s.1 (by omega) (by omega) a), d⟩

omit s f in
theorem mprInProof (g : ValuationCondition k r χ L) (g' : ValuationCondition k r χ L') (n : SubSubmoduleCondition L L') (n' : SubSubmoduleCondition L' L) : ValuationCondition k r χ (L.mprInProof L') :=
  let ⟨E, e⟩ := g.mNePolynomial; let ⟨E', e'⟩ := g'.mNePolynomial
  ⟨⟨_, (o.torsionPoints_11 _ _ _ L L').2.2.2.2 χ E E' e e'⟩, (o.torsionPoints_14 _ _ _ L L').2.1 g.inlEqMvPolynomial n n' g'.inlEqMvPolynomial, o.rootMultiplicityEqD k ι κ _ _ g.dimEqDim g'.dimEqDim⟩

theorem subFinrank (l : 8 * card ι ≤ h) (g : ValuationCondition k r χ L) : Sub L (finrankEqSubmodule 20 R (finrank ℚ k)) := o.sub _ _ L _ fun L₁ i => by
  have q := (s.2 _ l).2.2
  have a := o.submoduleMembership_2 s f (by rw [Fintype.card_sum]; omega) (o.mprInProof g g g.inlEqMvPolynomial g.inlEqMvPolynomial) ⊤
  have b := (o.torsionPoints_11 _ _ _ L L).2.2.2.1 L L₁ (o.torsionPoints_11 _ _ _ L L).2.1 i
  exact (o.iso _ _ _ L L₁ R _ χ ⊤ s.1 (by omega) g.mNePolynomial (((o.torsionPoints_11 _ _ _ L₁ L).2.2.1 i).2.2 χ g.mNePolynomial)
    fun L₂ c => a L₂ (((o.torsionPoints_11 _ _ _ _ _).2.2.1 b).2.1 L₂ c)).mono (o.num.1 16 19 20 R _ _ s.1 (by omega) (by omega) le_rfl)

end SubmoduleMatrixFrameData

theorem submoduleCondition_24 (o : SubmoduleMatrixFrameData) : SubmoduleCondition_11 := by
  intro Γ ι κ _ _ _ _ _ L L' g R k r c χ l l' s f hc G G' n n'
  have q := (s.2 _ le_rfl).2.2
  have up : ∀ a < 59, finrankEqSubmodule a R (finrank ℚ k) ≤ finrankEqSubmodule 60 R (finrank ℚ k) := fun a b =>
    o.num.1 a 0 60 R _ _ s.1 (by omega) (by omega) (o.num.2.1 0 R _ s.1).1
  have u := o.num.1 16 19 60 R _ (finrank ℚ k) s.1 (by omega) (by omega) le_rfl
  have e : 16 * g ≤ 32 * (g + 1) ^ 2 ∧ 8 * (card ι * card ι) ≤ 32 * (g + 1) ^ 2 := by
    have := Nat.mul_le_mul l l
    constructor <;> nlinarith
  have two := o.submoduleMembership_2 s f (by rw [Fintype.card_sum]; omega) (o.mprInProof G G' n n')
  have constantCoeffEqAdd : ∀ {μ : Type} [Fintype μ] [DecidableEq μ] {M : EvenAevalIdentityValuationData Γ μ}, Sub M (finrankEqSubmodule 20 R (finrank ℚ k)) →
      Sub M (finrankEqSubmodule 60 R (finrank ℚ k)) := fun p n H s =>
    let ⟨N, u, m, a, b, d⟩ := p n H s; ⟨N, u, m, a, b.trans (up _ (by omega)), d⟩
  have primrecGtEncode := (o.torsionPoints_14 _ _ _ L L).2.2 ι
  refine ⟨fun Δ => (o.ord _ _ L R _ χ Δ s.1 (by omega) G.mNePolynomial (o.submoduleMembership_2 s f (by omega) G Δ)).mono u,
    (o.sMemEval s f (by omega) G.dimEqDim).2.mono (up _ (by omega)),
    fun Δ => (o.iso _ _ _ L L' R _ χ Δ s.1 (by omega) G.mNePolynomial G'.mNePolynomial (two Δ)).mono u,
    o.tendstoLeSub _ _ _ L L' χ _ G.mNePolynomial G'.mNePolynomial (o.key _ _ _ _ _ ((two ⊤).mono (up _ (by omega)))),
    constantCoeffEqAdd (o.subFinrank s f (by omega) G), o.adjoinMembership_2 _ _ L χ _ G.mNePolynomial (o.key _ _ _ _ _ ((o.submoduleMembership_2 s f
      (by rw [Fintype.card_sum]; omega) (o.mprInProof G G G.inlEqMvPolynomial G.inlEqMvPolynomial) ⊤).mono (up _ (by omega)))),
    o.evalDistinct _ _ L _ (constantCoeffEqAdd (o.subFinrank s f (by rw [Fintype.card_prod]; exact e.2)
      ⟨primrecGtEncode.2 χ G.mNePolynomial, primrecGtEncode.1 G.inlEqMvPolynomial, (o.torsionPoints_20 k ι ι _).2 G.dimEqDim⟩)),
    o.tor _ _ _ c _ G.mNePolynomial.choose_spec.1 (o.key _ _ _ _ _ fun L₁ i => ?_)⟩
  obtain ⟨N, a, b⟩ := (o.sMemEval s f (by rw [Fintype.card_sum]; omega)
    ((o.torsionPoints_20 k _ _ _).1 L₁ i (o.rootMultiplicityEqD k ι ι _ _ G.dimEqDim (o.torsionPoints_23 k ι _ c hc G.dimEqDim)))).1
  exact ⟨N, a.trans (up _ (by omega)), botIdentity_43 (L := L₁) (L' := L₁) ▸ b⟩

end TorsionPoints
