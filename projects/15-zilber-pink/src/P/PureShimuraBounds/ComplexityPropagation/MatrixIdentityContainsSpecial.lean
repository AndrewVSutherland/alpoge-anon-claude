import P.PureShimuraBounds.ComplexityPropagation.HImageDisjointAckConditionCondition
import P.PureShimuraBounds.AlgebraicPointConditions.AckAckMonoLeft
import P.PureShimuraBounds.AlgebraicPointConditions.RankCondition
import P.PureShimuraBounds.ComplexityPropagation.OfNatLeMono

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.F.T2Impl
open PureShimura PureShimura.Dt PureShimuraBounds.U.idealMvPowerSeries

theorem matrixEqExp {n r M R k : ℕ} {L : LieLattice n} {J J' : Fin n → ℝ} (m : J' ∈ hermitianDomain L J) {θ' : Fin r → FrameMatrix L J' → ℂ} {ζ C c} (a : ModelInProof L J' θ' M R ζ)
    (b : NumberFieldFinrankCondition_5 L J' θ' M ζ C k) (d : SubmoduleSpanCondition_10 L J' θ' M c) : ∃ θ : Fin r → FrameMatrix L J → ℂ, ModelInProof L J θ M R ζ ∧ NumberFieldFinrankCondition_5 L J θ M ζ C k ∧ SubmoduleSpanCondition_10 L J θ M c := by
  have h := connectedComponentInEqEq L m
  have h' := isPreconnectedIsPreconnectedEq L m
  obtain ⟨θ, p, q⟩ : ∃ θ, MvPolynomialIsHomogeneousCondition_20 L (hermitianDomain L J) (complexDimension L J) (congruenceSubgroup L J) θ M R ζ ∧
      rankInProof_3 L (hermitianDomain L J) (complexDimension L J) θ = rankInProof_3 L (hermitianDomain L J') (complexDimension L J') θ' := by
    rw [← h, ← h', ← subMembershipIdentity_4 h]
    exact ⟨θ', (modelIffSubMembership_2 L).1 a, rfl⟩
  refine ⟨θ, (modelIffSubMembership_2 L).2 p, ?_⟩
  unfold NumberFieldFinrankCondition_5 FewOptimal CutOutOverField SubmoduleSpanCondition_10 CutOutOverIntegers at *
  rw [show cone L J θ = cone L J' θ' from q, ← h, ← subMembershipIdentity_4 h, ← closedIdentity_4 h h', ← unfoldEqInProof_4 h h', ← unfoldEqInProof_5 h h',
    ← unfoldUnfoldEqEq h, ← unfoldUnfoldEqEq_2 h]
  exact ⟨b, d⟩
theorem matrixInProof_58 {F : ℕ → ℕ} (g : submoduleCompletion F) (h : ∀ R, ContainsSpecialLinearImpl R → F R ≤ ack 18 R) (s : ℕ) : F (F (F (s + 65536))) ≤ ackermannBound s := by
  have b : ContainsSpecialLinearImpl (s + 65536) := le_add_self
  have b1Impl : ContainsSpecialLinearImpl (F (s + 65536)) := b.trans (PureShimuraBounds.J.idLeG g _)
  have u : s + 65536 ≤ ack 20 (s + 5) := by
    have := PureShimuraBounds.J.powLeAck_2 (m := 19) (i := 3) (by decide) (by decide) (s + 4)
    have := lt_ack_right (19 + 1) (s + 4)
    rw [ack_succ_succ]
    refine le_trans ?_ (ack_mono_left _ (show 2 ≤ 19 by decide))
    simp only [ack_two]
    omega
  have k : ∀ {x y}, x ≤ ack 20 y → ack 18 x ≤ ack 20 (y + 1) := fun l =>
    (ack_le_ack (by decide) l).trans_eq (ack_succ_succ 19 _).symm
  exact (h _ (b1Impl.trans (PureShimuraBounds.J.idLeG g _))).trans ((k ((h _ b1Impl).trans (k ((h _ b).trans (k u))))).trans (PureShimuraBounds.J.polynomialEqMatrix 20 (by omega)))
theorem matrixIdentityContainsSpecial : Q.HImageDisjointAckConditionCondition := fun sp fr cm F ok matrixIdentity_5 eq => by
  intro n L J M s m smImpl M0 M3Impl l
  have g := ok.grImpl.1.tosubmoduleCompletion
  have b : ContainsSpecialLinearImpl (s + 65536) := le_add_self
  have r := PureShimuraBounds.J.idLeG g
  have subgroupZMod_6 : ∀ {x}, s ≤ x → MatrixDerivationCondition L x := fun o => ⟨smImpl.1.trans o, fun a j k => (smImpl.2 a j k).trans (Int.ofNat_le.2 o)⟩
  obtain ⟨J', j1Impl, j2Impl⟩ := ok.y0Impl n L _ b (subgroupZMod_6 le_self_add) J m
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : Dt, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ j1Impl⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : mvPowerSeries_3 D (F (s + 65536)) := ⟨b.trans (r _), subgroupZMod_6 (le_self_add.trans (r _)), j2Impl⟩
  have l : subringInProof M (F (s + 65536)) := ⟨M0, M3Impl, l.trans (le_self_add.trans (r _))⟩
  obtain ⟨S, N, notBallCountable⟩ := existsExplicitInequalitiesSubfield ok.minpolyIdentity
  obtain ⟨a, a1, q, θ, ζ, z, finsuppAntidiagIffDegree, t, zeroLocusGt⟩ := matrixIdentity_5 D _ M _ sd (notBallCountable D) l
  have k := mvPolynomialIff g ok.grImpl.2 s
  have k' := sBound_7 (ackermannBound s)
  have b' : 65536 ≤ F (F (s + 65536)) := sd.1.trans (r _)
  obtain ⟨θ', u⟩ := matrixEqExp j1Impl (modelInProof_11 (b := ackermannBound s) finsuppAntidiagIffDegree (by omega)) (fin sp fr M0 M3Impl z finsuppAntidiagIffDegree t (ok.existsMvPolynomialIdeal D _ M _ sd (notBallCountable D) l)
    (ok.ofRealIdentity D _ M _ sd (notBallCountable D) l) (by omega) ((N.nm D M _ sd l).r.trans (ok.grImpl.1.pairIdentity _)) (k.trans k') (by omega))
    (c := fun ω => ackermannBound (ω + s)) fun Γ u v T => ⟨fun ω ⟨B, c, d⟩ => by
      have o : F (s + 65536) ≤ F (ω + s + 65536) := g.mono (by omega)
      have o' : ω ≤ F (ω + s + 65536) := le_trans (by omega) (r _)
      obtain ⟨η, ⟨P, p⟩, 𝓔, x, y⟩ := zeroLocusGt _ T (b'.trans (g.mono o)) (eq D _ M _ (ComplexityBounds.submoduleMono o sd) (notBallCountable D) ⟨M0, M3Impl, l.2.2.trans o⟩ Γ u v T
        ⟨B, fun a h i => (c a h i).trans (Nat.cast_le.2 o'), d⟩)
      have e := (g.le _).trans (matrixInProof_58 g ok.grImpl.2 (ω + s))
      have z : ∀ {σ} {P : MvPolynomial σ ℤ}, TotalDegreeCondition _ P → TotalDegreeCondition _ P := fun u => ⟨u.1.trans e, fun m => (u.2 m).trans (Nat.cast_le.2 e)⟩
      exact ⟨η, ⟨P, p.1, z p.2.1, p.2.2⟩, 𝓔, fun P h => z (x P h), y⟩, cm D M Γ M0 u v T⟩
  exact ⟨q, θ', ζ, u⟩

end PureShimuraBounds.F.T2Impl
