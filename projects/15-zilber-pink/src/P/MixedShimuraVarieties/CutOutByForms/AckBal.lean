import P.MixedShimuraVarieties.CutOutByForms.MatrixSubmoduleCompletionCondition
import P.MixedShimuraVarieties.CutOutByForms.SubmoduleCompletion
import P.MixedShimuraVarieties.MixedShimuraData.SubgroupZModSpanIdentityDerivation
import P.MixedShimuraVarieties.CutOutByForms.CondSuccConditionMono
import P.MixedShimuraVarieties.CutOutByForms.ForallMemImageGood
import P.MixedShimuraVarieties.MixedSiegelBounds.ExistsNontriviallyNormedFieldIs

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.MapsIsHomogeneousXPowTheory
attribute [local irreducible] SiegelOptimalBounds.E SiegelOptimalBounds.iteratedTower
open PureShimuraBounds (submoduleCompletion IsAlgebraicSubringCondition mvPowerSeries_3)
open SiegelOptimalBounds (ContainsSpecialLinearImpl E Le rBound)
open SiegelOptimalBounds.U (A)
theorem ackBound {F : ℕ → ℕ} (g : submoduleCompletion F) (hF : ∀ R, PureShimuraBounds.ContainsSpecialLinearImpl R → F R ≤ ack 11 R) {s g₀ g' r R M b δ : ℕ} (hR : R = E 8 (F (F (s + 65536))))
    (l : g₀ + r ≤ R) (l' : g' ≤ R) (hM : M = (E 9 (g₀ + g' + 65536) + F R).factorial)
    (hb : b ≤ ((r + 0) * (r + 0) + 1) * M ^ (g₀ + g' + (g₀ + g'))) : ack 6 (F (ack 6 (ack 8 (F (ack 6 (δ + F (R + M)) + R + M) + M +
      (r + 0)) + (b + 65536)) + R + M) + F (R + M)) ≤ ack 14 (δ + s + 1) := by
  refine le_trans ?_ ((ack_le_ack (show 12 ≤ 13 by norm_num) ((lt_ack_right 10 _).le.trans ((PureShimuraBounds.B.fin (δ + s)).trans
    ((ack_succ_right_le_ack_succ_left 12 _).trans (ack_le_ack (show 13 ≤ 13 + 1 by norm_num) le_rfl))))).trans_eq (ack_succ_succ 13 _).symm)
  obtain ⟨x, hx⟩ : ∃ x, δ + s + 65536 = x := ⟨_, rfl⟩
  obtain ⟨powBoundCastInjective, d, t⟩ : ContainsSpecialLinearImpl x ∧ δ ≤ x ∧ s + 65536 ≤ x := ⟨(Nat.le_add_left _ _).trans_eq hx, by omega, by omega⟩
  rw [hx]
  have f : ∀ {k a}, A 6 x k a → A 6 x (k + 1) (F a) := fun h => (g.mono h).trans ((hF _ (A.factorialBound powBoundCastInjective)).trans (SiegelOptimalBounds.U.ackBound_19 11 le_rfl))
  have a0 : A 6 x 18 R := hR.trans_le (PureShimuraBounds.B.aE powBoundCastInjective (f (f (A.subInProof_2 (k := 0) t))) 8)
  have elimMono : A 6 x 20 (g₀ + g' + 65536) :=
    A.analyticAtIdentity powBoundCastInjective (Le.add (Le.add (Le.subInProof_2 ((Nat.le_of_add_right_le l).trans a0)) (Le.subInProof_2 (l'.trans a0))) Le.ackBound)
  have ackBound_5 : A 6 x 38 (E 9 (g₀ + g' + 65536)) := PureShimuraBounds.B.aE powBoundCastInjective elimMono 9
  have am : A 6 x 40 M := hM.trans_le (A.analyticAtIdentity powBoundCastInjective (Le.primrecGtFactorial (Le.add (Le.subInProof_2 ackBound_5) (Le.subInProof_2 (f a0).mono))))
  have ad : ∀ k {a}, A 6 x (40 + k) a → A 6 x (40 + k + 2 + 1) (F (a + R + M)) := fun k _ h =>
    f (A.analyticAtIdentity powBoundCastInjective (Le.add (Le.add (Le.subInProof_2 h) (Le.subInProof_2 (a0.mono (by omega)))) (Le.subInProof_2 (am.mono (by omega)))))
  have a1 : A 6 x 43 (F (R + M)) := f (A.analyticAtIdentity powBoundCastInjective (Le.add (Le.subInProof_2 a0.mono) (Le.subInProof_2 am)))
  have a3 : A 6 x 49 _ := ad 6 ((A.analyticAtIdentity powBoundCastInjective (Le.add (Le.subInProof_2 (A.subInProof_2 d)) (Le.subInProof_2 a1))).polynomialIdentityAckLeAck (r := 6))
  have ar : A 6 x 40 (r + 0) := (Nat.le_of_add_left_le l).trans a0.mono
  have a4Impl : A 6 x 52 _ := (A.analyticAtIdentity powBoundCastInjective (Le.add (Le.add (Le.subInProof_2 a3) (Le.subInProof_2 am.mono)) (Le.subInProof_2 ar.mono))).polynomialIdentityAckLeAck (r := 8)
  have decreasingByInProof : A 6 x 40 (g₀ + g') := (Nat.le_add_right _ _).trans elimMono.mono
  have differentiableOnIdentity : A 6 x 42 b := hb.trans (A.analyticAtIdentity powBoundCastInjective (Le.mul (Le.add (Le.mul (Le.subInProof_2 ar) (Le.subInProof_2 ar)) Le.ackBound)
    (Le.pow (Le.subInProof_2 am) (Le.add (Le.subInProof_2 decreasingByInProof) (Le.subInProof_2 decreasingByInProof)))))
  have ackBound_3 : A 6 x 58 _ := ad 15 ((A.analyticAtIdentity powBoundCastInjective (Le.add (Le.subInProof_2 a4Impl) (Le.add (Le.subInProof_2 differentiableOnIdentity.mono) (Le.mvPolynomialOfNat le_rfl)))).polynomialIdentityAckLeAck (r := 6))
  exact ((A.analyticAtIdentity powBoundCastInjective (Le.add (Le.subInProof_2 ackBound_3) (Le.subInProof_2 a1.mono))).polynomialIdentityAckLeAck (r := 6)).mono
open Matrix PureShimura MixedShimura
variable {n R R' : ℕ} {D : Datum n} {μ₀ : MatrixMvPolynomialCondition n ℂ} {Γ : Subgroup (memPts n)}
theorem ht {x : Fin n → ℚ} (h : matrixInProof_38 R x) (l : R ≤ R') : matrixInProof_38 R' x := fun i => ⟨(h i).1.trans l, (h i).2.trans l⟩
theorem aevalEqRange {V} (h : CutOutInWeight D μ₀ Γ R V) (l : R ≤ R') : CutOutInWeight D μ₀ Γ R' V := h.imp fun _ t => ⟨fun _ m =>
  let ⟨k, a, s, f, b, c⟩ := t.1 m; ⟨k, a.trans l, s, f, fun χ o => ⟨ht (b χ o).1 l, (b χ o).2⟩, c⟩, t.2⟩
theorem logHeightBound {C C' : ℕ → ℕ} (h : OptimalBound D μ₀ Γ C) (l : ∀ δ, C δ ≤ C' δ) : OptimalBound D μ₀ Γ C' := fun V v => ⟨(h V v).1, fun δ c =>
  let ⟨a, b, d⟩ := (h V v).2 δ c; ⟨a, b.trans (l δ), fun W w => (d W w).imp fun _ z => ⟨aevalEqRange z.1 (l δ), z.2⟩⟩⟩
theorem cardDistinct (h : MatrixDerivationCondition D R) (l : R ≤ R') : MatrixDerivationCondition D R' := ⟨h.1.trans l, fun i j k => (h.2.1 i j k).trans (Nat.cast_le.2 l), ht h.2.2.1 l,
  h.2.2.2.trans (Submodule.span_mono fun _ m => ⟨m.1, ht m.2 l⟩)⟩
theorem comapDistinct (h : Index D μ₀ Γ R) (l : R ≤ R') : Index D μ₀ Γ R' := ⟨h.1, h.2.imp fun _ a => ⟨a.1.trans l, a.2⟩⟩
theorem coeffGt {K : Type} [CommRing K] {z : K} (h : IsAlgebraicSubringCondition R z) (l : R ≤ R') : IsAlgebraicSubringCondition R' z :=
  let ⟨P, a, b, c, d⟩ := h; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩
theorem sd {D : Dt} (h : mvPowerSeries_3 D R) (l : R ≤ R') : mvPowerSeries_3 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, fun j => coeffGt (h.2.2 j) l⟩
theorem mulBoundInProof {g : ℕ} {B : SubmoduleFinAttributeCandData g} (h : genSubgroupEquiv B R) (l : R ≤ R') : genSubgroupEquiv B R' := ⟨sd h.1 l, sd h.2.1 l, sd h.2.2.1 l, fun x y z => coeffGt (h.2.2.2 x y z) l⟩
theorem starIdentity_2 {g r : ℕ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} {e : RankMatrixCondition D μ₀ r B 𝔲} (h : AevalIffMatrixCondition e R) (l : R ≤ R') : AevalIffMatrixCondition e R' :=
  let ⟨a, b, c, d, f, i⟩ := h
  ⟨cardDistinct a l, b.trans l, mulBoundInProof c l, fun x y => coeffGt (d x y) l, fun x y z => coeffGt (f x y z) l,
    i.trans (Submodule.span_mono fun _ m => ⟨m.1, m.2.imp fun _ k => ⟨fun x y => (k.1 x y).trans (Nat.cast_le.2 l), k.2⟩⟩)⟩
theorem isOpenMemTarget (denIsIntegral : PureShimuraBounds.K.IsIntegralFactorialCondition) {D : Dt} (h : mvPowerSeries_3 D R) (l : R < R') : PureShimuraBounds.B.CondSuccCondition D R' :=
  ⟨(sd h l.le).1, (sd h l.le).2.1, D.y₀, mem_connectedComponentIn D.mem, fun i => by
    obtain ⟨P, a, b, c, d⟩ := h.2.2 (i, ())
    have := (denIsIntegral R (algebraMap ℝ ℂ (D.y₀ i)) ⟨P, a, b, c, by
      rw [Polynomial.aeval_algebraMap_apply, show Polynomial.aeval (D.y₀ i) P = 0 from d, map_zero]⟩).1
    rw [norm_algebraMap'] at this
    exact this.trans (by exact_mod_cast l)⟩
theorem snd (u : SubmoduleFrameSubalgebraEmbGraphData) (go : MixedSiegelBounds.SubringSubCondition_2) (al : OptimalSubvarieties.InfinitePlaceSpecCondition 6) {g M : ℕ} (lv : MixedSiegelBounds.subringInProof 6 g M) (r : ℕ) :
    (∃ 𝒯, SiegelModularVarieties.F.ModelInProof (OptimalSubvarieties.detEqUniv g r) (OptimalSubvarieties.co M) 𝒯) ∧ SiegelModularVarieties.F.ClosedConditionIsLeastCondition (OptimalSubvarieties.detEqUniv g r) (SiegelModularVarieties.F.isHomogeneousIdentity (OptimalSubvarieties.co M)) (OptimalSubvarieties.matrixInProof_45.FinModelModelPData M) := by
  have valuationLtOne := (go g M lv).good
  obtain ⟨⟨𝒯, minpolyIdentity⟩, -⟩ := u.b.conjInProof_5 g r M _ _ valuationLtOne
  obtain ⟨D₀, ε, -, d⟩ := MixedSiegelBounds.BaseSubalgebraCondition.matrixGt_7 u.l.extInProof_3 (u.b.extInProof_2 g r M _ _ valuationLtOne) minpolyIdentity
  have topIdentity_2 : SiegelModularVarieties.F.ClosedConditionIsLeastCondition _ (SiegelModularVarieties.F.mvPolynomialIsHomogeneous_3 D₀.θ Set.univ) _ := (u.G.f.subIff_5 _ _ _ _ _ _ _ _ _ D₀.model (al g M lv r ⊥ D₀).1).1
  rw [OptimalSubvarieties.matrixInProof_45.formsEqEvalIff ε d] at topIdentity_2
  exact ⟨⟨𝒯, minpolyIdentity⟩, topIdentity_2⟩
theorem satBal (u : SubmoduleFrameSubalgebraEmbGraphData) (go : MixedSiegelBounds.SubringSubCondition_2) (al : OptimalSubvarieties.InfinitePlaceSpecCondition 6) (on : SymplecticEmbeddingZilberPink.ForAllDataFrameCondition_2) (denIsIntegral : PureShimuraBounds.K.IsIntegralFactorialCondition) : MatrixSubmoduleCompletionCondition :=
    fun rangeIdentityPderivIdentity sat ixImpl bal satBal_2 F grImpl hF emb evalEqFderiv mp up totalDegreeIffEval n D μ₀ Γ s h₀ h₁ h₂ h₃ => by
  have lt := rStrictBound grImpl
  obtain ⟨g, r, B, 𝔲, e, s1⟩ := emb n D μ₀ h₀ (s + 65536) (Nat.le_add_left _ _) (cardDistinct h₁ (Nat.le_add_right _ _))
  obtain ⟨m₀, c₀, s2⟩ := evalEqFderiv n D μ₀ h₀ g r B 𝔲 e h₃ _ s1
  obtain ⟨g', m, c, q, q0, q1Impl, cs, fromBlocksIdentity⟩ := bal B.D g m₀ c₀ _ (isOpenMemTarget denIsIntegral s1.2.2.1.1 (lt _)) s2
  choose! τ natDegreeEqQ using on g' _ m _ _ c B.D.mem
  replace s1 := starIdentity_2 s1 ((lt _).le.trans (rBound 8 _))
  have tendstoGtAtTop := (lt (s + 65536)).le.trans ((lt _).le.trans (rBound 8 _))
  generalize hR : SiegelOptimalBounds.E 8 (F (F (s + 65536))) = R at s1 tendstoGtAtTop q1Impl cs
  obtain ⟨M, hM⟩ : ∃ M, M = (SiegelOptimalBounds.E 9 (g + g' + 65536) + F R).factorial := ⟨_, rfl⟩
  have lv : ∀ k ≤ 9, MixedSiegelBounds.subringInProof k (g + g') M := fun k l => ⟨(Nat.factorial_pos _).trans_eq hM.symm,
    (Nat.factorial_dvd_factorial ((SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe l _).trans (Nat.le_add_right _ _))).trans hM.symm.dvd⟩
  obtain ⟨Λ, lb, i1Impl, m1⟩ := mp n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s1 cs natDegreeEqQ q0 q1Impl fromBlocksIdentity (lv 9 le_rfl)
    ((Nat.factorial_dvd_factorial (Nat.le_add_left _ _)).trans hM.symm.dvd)
  obtain ⟨⟨𝒯, minpolyIdentity⟩, topIdentity_2⟩ := snd u go al (lv 6 (by norm_num)) (r + 0)
  have finsuppAntidiagIffDegree : Monotone fun δ => F (δ + R + M) := fun _ _ l => grImpl.mono (by omega)
  have r1 : R ≤ F (R + M) := (Nat.le_add_right _ _).trans (lt _).le
  have k := rangeIdentityPderivIdentity n D μ₀ h₀ Λ _ _ _ _ 𝒯 _ _ (_ + 65536) _ (fun δ => ack 8 (δ + M + (r + 0))) lb.1 minpolyIdentity topIdentity_2 m1 (Nat.le_add_left _ _)
    (Nat.le_add_right _ _) finsuppAntidiagIffDegree (fun x => (by omega : x ≤ x + R + M).trans (lt _).le)
    (totalDegreeIffEval n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s1 cs natDegreeEqQ q0 q1Impl fromBlocksIdentity (lv 9 le_rfl) Λ lb m1)
    (up n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s1 cs natDegreeEqQ q0 q1Impl fromBlocksIdentity (lv 9 le_rfl) Λ lb) fun δ V v =>
      let ⟨ω, w, a, b, c⟩ := satBal_2 _ M (lv 9 le_rfl) _ δ V v
      have w := (Nat.le_mul_self ω).trans w
      ⟨a, b.trans w, fun W o i => (c W o i).imp fun _ p => ⟨p.1, PureShimuraBounds.B.isHomogeneousIdentity p.2.1 w, p.2.2⟩⟩
  exact logHeightBound (ixImpl n D μ₀ h₀ Λ Γ _ _ ((Nat.le_add_left _ _).trans (tendstoGtAtTop.trans r1)) (cardDistinct s1.1 r1) i1Impl (comapDistinct h₂ (by omega))
    (fun _ _ l => finsuppAntidiagIffDegree (ack_mono_right 6 (Nat.add_le_add_right (ack_mono_right 8 (Nat.add_le_add_right (Nat.add_le_add_right (finsuppAntidiagIffDegree l) _) _)) _)))
    (sat n D μ₀ h₀ Λ _ lb.1 k)) fun δ => ackBound grImpl hF hR.symm s1.2.1 cs.1 hM (MixedSiegelBounds.BaseSubalgebraCondition.cardLePow_10 _ _ _)
end MixedShimuraBounds.MapsIsHomogeneousXPowTheory
