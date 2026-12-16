import Mathlib
import P.PureShimuraBounds.AlgebraicPointConditions.HImageDisjoint
import P.MixedShimuraVarieties.CutOutByForms.FinSuccEquivDim
import P.SiegelModularVarieties.UniformOptimalBounds.RenameHomogeneousComponentHomogeneousComponentIsHomogeneous
import P.SiegelModularVarieties.UniformOptimalBounds.IocLeB
import P.EllipticTranscendence.UnlikelyIntersections.ReplaceLeSelfPowMap
import P.EllipticTranscendence.UnlikelyIntersections.AwayLeadingCoeff
import P.EllipticTranscendence.UnlikelyIntersections.ElimInlMap
import P.PureShimuraVarieties.LieLattices.UY
import P.PureShimuraVarieties.LieLattices.CanonicalHeights
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.U.idealMvPowerSeries
open PureShimura PureShimura.Dt MvPolynomial Finset SiegelOptimalBounds.U.SubringContainsSpecialLinear_4
open SiegelOptimalBounds (MvPolynomialEvalCondition_5 SubfieldWittVectorCondition)
open MixedSiegelBounds (MvPolynomialUnivCondition)

theorem ackBound_61 (k x : ℕ) : SiegelOptimalBounds.iteratedTower k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, SiegelOptimalBounds.addEqPow, pow_add]
    have h1 : 2 ^ SiegelOptimalBounds.iteratedTower k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    omega

theorem ackBound_57 (R : ℕ) : SiegelOptimalBounds.E 1 R ≤ ack 6 R := by
  show SiegelOptimalBounds.iteratedTower R R ≤ ack 6 R
  exact (ackBound_61 R R).trans ((ack_mono_right 4 (show R + R ≤ ack 2 R by rw [ack_two]; omega)).trans
    (ack_ack_lt_ack_max_add_two 4 2 R).le)

theorem castLe_2 {A κ : Type} {θ : A → κ → ℂ} {w ω : ℕ} {W : Set A} (h : SiegelOptimalBounds.U.SubringContainsSpecialLinear_4.subringMvPowerSeries θ w ω W) : MvPolynomialUnivCondition θ w ω W := fun c =>
  let ⟨_, P, p1, p2, ⟨⟨k, k1Impl, k2Impl⟩, p3Impl⟩, primrecGtPair⟩ := h c; ⟨P, p2, ⟨⟨k, k1Impl.trans (Nat.cast_le.1 p1), k2Impl⟩, p3Impl⟩, primrecGtPair⟩

theorem powBoundInProof_1863 {f : ℕ → ℕ} (f1 : Monotone f) (submoduleZMod : ∀ x, SiegelOptimalBounds.E 1 x ≤ f x) :
    ∀ k y, (fun e => SiegelOptimalBounds.E 1 (f e))^[k] y ≤ f^[2 * k] y := by
  intro k y
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    exact (submoduleZMod _).trans (f1 (f1 ih))

theorem pairIdentityMulIdentity (hX : ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData), SiegelModularVarieties.F.Subvariety D.X (SiegelModularVarieties.F.isHomogeneousIdentity (C.θ 3)) D.X) : SubringContainsSpecialLinear_4 := by
  rintro D C b f hb hr hd f1 pairIdentity mulIdentity_5 δ V ⟨𝒢, g1, hV⟩
  have hM : SiegelModularVarieties.F.ModelInProof D.X (C.θ 3) (C.𝒯 3) := (C.base 3 (by norm_num) (by norm_num)).1.model
  have fx : SiegelOptimalBounds.subgroupRingAut := SiegelOptimalBounds.rangeIdentity_2
  have hb' : SiegelOptimalBounds.ContainsSpecialLinearImpl b := hb
  have hn : Fintype.card (Fin (C.r 3)) ≤ b := by simpa using hr
  have hE := MixedSiegelBounds.A.cardInProof_33 fx hM (hX D C) (Nat.add_le_add_right hn 2) (MixedSiegelBounds.A.MvPolynomialUnivCondition.mono hd (Nat.le_add_right b 2))
  have b1Impl : (b + 2) ^ MixedSiegelBounds.A.kkImpl (Fintype.card (Fin (C.r 3))) + 1 ≤ SiegelOptimalBounds.E 1 b :=
    SiegelOptimalBounds.integralBoundEqMin hb' (SiegelOptimalBounds.Le.add (SiegelOptimalBounds.Le.pow (SiegelOptimalBounds.Le.add (.subInProof_2 le_rfl) .ackBound)
      (SiegelOptimalBounds.Le.mul (SiegelOptimalBounds.Le.pow .ackBound (SiegelOptimalBounds.Le.mul (SiegelOptimalBounds.Le.add (.subInProof_2 hn) .ackBound) (SiegelOptimalBounds.Le.add (.subInProof_2 hn) .ackBound)))
        (SiegelOptimalBounds.Le.pow (SiegelOptimalBounds.Le.add (.subInProof_2 hn) .ackBound) .ackBound))) .ackBound)
  generalize (b + 2) ^ MixedSiegelBounds.A.kkImpl (Fintype.card (Fin (C.r 3))) = b₀ at hE b1Impl
  have e : Fin (C.r 3) ≃ Fin (C.r 3) := Equiv.refl _
  have hn' : C.r 3 ≤ b := hr
  have f2 : ∀ x, x ≤ f x := fun x => (lt_ack_right 6 x).le.trans (pairIdentity x)
  have submoduleZMod : ∀ x, SiegelOptimalBounds.E 1 x ≤ f x := fun x => (ackBound_57 x).trans (pairIdentity x)
  have x1 : δ + b ≤ SiegelOptimalBounds.E 1 (δ + b) := SiegelOptimalBounds.rBound 1 (δ + b)
  have x2Impl : b₀ + 1 ≤ SiegelOptimalBounds.E 1 (δ + b) := b1Impl.trans (SiegelOptimalBounds.stepIffWIdentityLe 1 (Nat.le_add_left b δ))
  have b0Impl : 65536 ≤ b := hb
  generalize hx₀ : SiegelOptimalBounds.E 1 (δ + b) = x₀ at x1 x2Impl
  have u := SiegelOptimalBounds.U.SubringContainsSpecialLinear_4.ackBound (n := C.r 3) hb' hn' f1 f2 (show b ≤ x₀ by omega)
  have sY : ∀ W, SiegelModularVarieties.F.Optimal D.X (SiegelModularVarieties.F.isHomogeneousIdentity (C.θ 3)) D.subMembershipSubalgebra V W → W ⊆ D.X := fun W h τ t => (hV.le (h.2.1 t)).1
  choose! q q1Impl q2Impl q3Impl using fun W (h : SiegelModularVarieties.F.Optimal D.X (SiegelModularVarieties.F.isHomogeneousIdentity (C.θ 3)) D.subMembershipSubalgebra V W) => SiegelOptimalBounds.U.SubringContainsSpecialLinear_4.coneImpl fx hM e h.1
  have one : ∀ {d p} G, G ∉ p → G.totalDegree ≤ f d → 1 ≤ d →
      (∀ W, SiegelModularVarieties.F.Optimal D.X (SiegelModularVarieties.F.isHomogeneousIdentity (C.θ 3)) D.subMembershipSubalgebra V W → p < q W → G ∈ q W) →
      ∃ Fs : Finset (MvPolynomial (Fin (C.r 3)) ℂ), Fs.card ≤ f d ∧ (∀ F ∈ Fs, ModularOptimalSubvarieties.subringInProof_3 ((⊤ : IntermediateField ℚ ℂ) : Set ℂ) (f d)
        univ F ∧ F ∉ p) ∧ ∀ r ∈ q '' {W | SiegelModularVarieties.F.Optimal D.X (SiegelModularVarieties.F.isHomogeneousIdentity (C.θ 3)) D.subMembershipSubalgebra V W}, p < r → ∃ F ∈ Fs, F ∈ r :=
    fun {d p} G a1 a2 a3 a4Impl =>
    ⟨{G}, (card_singleton G).trans_le (a3.trans (f2 d)), fun F hF => by
      rw [mem_singleton.1 hF]
      exact ⟨⟨fun h => a1 (h ▸ p.zero_mem), a2, subset_univ _, fun _ => IntermediateField.mem_top⟩, a1⟩,
      Set.forall_mem_image.2 fun W h l => ⟨G, mem_singleton_self G, a4Impl W h l⟩⟩
  obtain ⟨t1, t2, t3Impl⟩ := ModularOptimalSubvarieties.replaceLeSelfPowMap (ModularOptimalSubvarieties.relLiftMap ModularOptimalSubvarieties.genSubmodule ModularOptimalSubvarieties.liftInProof_9) (C.r 3) x₀ ⊤ f
    (q '' {W | SiegelModularVarieties.F.Optimal D.X (SiegelModularVarieties.F.isHomogeneousIdentity (C.θ 3)) D.subMembershipSubalgebra V W}) (by omega) (by omega) f1 f2 (Set.forall_mem_image.2 q1Impl)
    fun d p hd hp hR => by
      by_cases ex : ∃ W, SiegelModularVarieties.F.Optimal D.X (SiegelModularVarieties.F.isHomogeneousIdentity (C.θ 3)) D.subMembershipSubalgebra V W ∧ p < q W
      swap
      · exact ⟨∅, Nat.zero_le _, fun _ h => absurd h (notMem_empty _),
          Set.forall_mem_image.2 fun W h l => absurd ⟨W, h, l⟩ ex⟩
      obtain ⟨W₀, w1Impl, w2Impl⟩ := ex
      obtain ⟨τ, hτ⟩ := w1Impl.1.2.1
      obtain ⟨G, a1, a2, a3⟩ | ⟨V', v1, v2, v3⟩ := SiegelOptimalBounds.U.SubringContainsSpecialLinear_4.existsIdealMvPolynomial fx hM hE (show b₀ + 1 ≤ d by omega) e hp hR hτ (sY _ w1Impl hτ) w2Impl.le
        (q3Impl _ w1Impl)
      · exact one G a1 (a2.trans (f2 d)) (by omega) fun W h l => a3 _ W (sY W h) (q2Impl W h) (q3Impl W h) l.le
      by_cases c : ∀ P ∈ 𝒢, rename e P ∈ p
      · obtain ⟨Θ, ⟨⟨k, k1Impl, k2Impl⟩, -⟩, ⟨σ, s1, s2⟩, s3Impl⟩ := mulIdentity_5 d V' v1 (castLe_2 v3)
        refine one (rename e Θ) (fun h => s2 ((v2 Θ k k2Impl).1 h σ s1)) ((totalDegree_rename_le _ _).trans
          (k2Impl.totalDegree_le.trans k1Impl)) (by omega) fun W h l => (q3Impl W h Θ k k2Impl).2 ?_
        have c1 : W ⊆ V' := SiegelOptimalBounds.U.SubringContainsSpecialLinear_4.gNeSpan v1.1 h.1.1 fun Q k a b => (q3Impl W h Q k a).1 (l.le ((v2 Q k a).2 b))
        refine s3Impl W h.1 c1 (h.2.2 V' v1 (c1.ssubset_of_ne fun z => l.not_ge (SiegelOptimalBounds.U.SubringContainsSpecialLinear_4.xLeY (q2Impl W h) (q3Impl W h) (z ▸ v2)))
          fun σ s => hV.ge ⟨by obtain ⟨T, -, rfl⟩ := v1.1; exact s.1, fun P a => ?_⟩)
        obtain ⟨⟨k, -, k2Impl⟩, -⟩ := g1 P a
        exact (v2 P k k2Impl).1 (c P a) σ s
      · obtain ⟨P, c⟩ := not_forall.1 c
        obtain ⟨a, c⟩ := Classical.not_imp.1 c
        obtain ⟨⟨k, k1Impl, k2Impl⟩, -⟩ := g1 P a
        exact one _ c ((totalDegree_rename_le _ _).trans (k2Impl.totalDegree_le.trans (le_trans (by omega) (f2 d))))
          (by omega) fun W h _ => (q3Impl W h P k k2Impl).2 fun σ s => (hV.le (h.2.1 s)).2 P a
  have eq : ∀ {W W' r}, SiegelModularVarieties.F.Subvariety D.X (SiegelModularVarieties.F.isHomogeneousIdentity (C.θ 3)) W → SiegelModularVarieties.F.Subvariety D.X (SiegelModularVarieties.F.isHomogeneousIdentity (C.θ 3)) W' →
      SiegelOptimalBounds.U.SubringContainsSpecialLinear_4.SrcCompatAevalIffTgtData (C.θ 3) e r W → SiegelOptimalBounds.U.SubringContainsSpecialLinear_4.SrcCompatAevalIffTgtData (C.θ 3) e r W' → W = W' := fun a b c d =>
    (SiegelOptimalBounds.U.SubringContainsSpecialLinear_4.gNeSpan b.1 a.1 fun Q k h z => (c Q k h).1 ((d Q k h).2 z)).antisymm
      (SiegelOptimalBounds.U.SubringContainsSpecialLinear_4.gNeSpan a.1 b.1 fun Q k h z => (d Q k h).1 ((c Q k h).2 z))
  have inj : Set.InjOn q {W | SiegelModularVarieties.F.Optimal D.X (SiegelModularVarieties.F.isHomogeneousIdentity (C.θ 3)) D.subMembershipSubalgebra V W} := fun W h W' h' z =>
    eq h.1 h'.1 (q3Impl W h) (z ▸ q3Impl W' h')
  have primrecGtUnpair : x₀ ≤ (fun e => SiegelOptimalBounds.E 1 (f e))^[b + 2] x₀ :=
    Function.monotone_iterate_of_id_le (f := fun e => SiegelOptimalBounds.E 1 (f e))
    (fun e => (f2 e).trans (SiegelOptimalBounds.rBound 1 _)) (Nat.zero_le (b + 2)) x₀
  have wittVector : (fun e => SiegelOptimalBounds.E 1 (f e))^[b + 2] x₀ ≤ f^[3 * b + 9] (δ + b) := by
    have h4 : x₀ ≤ f (δ + b) := by rw [← hx₀]; exact submoduleZMod _
    refine ((powBoundInProof_1863 f1 submoduleZMod (b + 2) x₀).trans ((f1.iterate _) h4)).trans ?_
    rw [← Function.iterate_succ_apply f]
    exact Function.monotone_iterate_of_id_le f2 (by omega) (δ + b)
  generalize mvPowerSeriesPderiv : (fun e => SiegelOptimalBounds.E 1 (f e))^[b + 2] x₀ = ω at u primrecGtUnpair wittVector
  refine ⟨t1.of_finite_image inj, ?_, fun W h => ?_⟩
  · have := (inj.ncard_image.ge.trans t2).trans (u.trans wittVector)
    exact_mod_cast this
  obtain ⟨τ, hτ⟩ := h.1.2.1
  obtain ⟨G, a1, -, a3⟩ | ⟨V', v1, v2, v3⟩ := SiegelOptimalBounds.U.SubringContainsSpecialLinear_4.existsIdealMvPolynomial fx hM hE (show b₀ + 1 ≤ ω by omega) e (q1Impl W h) (ModularOptimalSubvarieties.R.unfoldInProof_5
    ((Nat.le_self_pow (by positivity) _).trans u) (t3Impl _ ⟨W, h, rfl⟩)) hτ (sY W h hτ) le_rfl (q3Impl W h)
  · exact absurd (a3 _ W (sY W h) (q2Impl W h) (q3Impl W h) le_rfl) a1
  · obtain rfl := eq h.1 v1 (q3Impl W h) v2
    intro c
    obtain ⟨e', P, p1, p2, p3Impl, primrecGtPair⟩ := v3 c
    exact ⟨e', P, p1.trans (by exact_mod_cast wittVector), p2, p3Impl, primrecGtPair⟩

theorem closedCondition_17 (al : PureShimura.CharZeroFamCondition) (lv : PureShimura.F.CanonicalHeightsImpl) (D : Dt) (C : D.BaseBaseIsAlgebraicYData) :
    SiegelModularVarieties.F.Subvariety D.X (SiegelModularVarieties.F.isHomogeneousIdentity (C.θ 3)) D.X := by
  obtain ⟨B, -⟩ := C.base 3 (by norm_num) (by norm_num)
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have e : fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule ⊤ D.y₀) = D.X := by
    refine Set.Subset.antisymm ?_ fun x h => PureShimura.TorCondition.xInclusion _ _ ⟨h, PureShimura.L.yMemSubmodule⟩
    rintro _ ⟨γ, a, x, b, rfl⟩
    exact PureShimura.TorCondition.aevalMemO (((lv D 3).1 γ).1 a).1 b.1
  have h := (al D 3 _ _ _ (by norm_num) (by norm_num) B ⊤ D.y₀
    (PureShimura.L.submoduleSpanInduction ⟨x0, fun _ _ _ _ => trivial, PureShimura.L.yMemSubmodule⟩)).1
  rwa [e] at h

theorem closedCondition_14 (al : PureShimura.CharZeroFamCondition) (lv : PureShimura.F.CanonicalHeightsImpl) : SubringContainsSpecialLinear_4 := pairIdentityMulIdentity (closedCondition_17 al lv)

end PureShimuraBounds.U.idealMvPowerSeries
