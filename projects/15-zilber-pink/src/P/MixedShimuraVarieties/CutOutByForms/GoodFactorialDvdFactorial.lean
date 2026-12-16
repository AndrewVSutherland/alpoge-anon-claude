import P.MixedShimuraVarieties.CutOutByForms.Subalgebra
import P.MixedShimuraVarieties.CutOutByForms.SubmoduleCompletion
import P.MixedShimuraVarieties.CutOutByForms.CondSuccConditionMono
import P.PureShimuraVarieties.GaloisActionOnPoints.TransitionMap2

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.ArithmeticActionDenCondition
attribute [local irreducible] SiegelOptimalBounds.E SiegelOptimalBounds.iteratedTower
open Matrix PureShimura PureShimura.L MixedShimura MixedShimura.S MixedShimura.ProjectiveVarietiesImpl
open SiegelModularVarieties (submoduleAddSubmonoid CoreCondition IdealIndRenameBindData derivationInProof adjoinLeSubmodule)
open OptimalSubvarieties (co subgroupInProof_5 baseVarInProof)
open SiegelOptimalBounds (E integralBoundEqMin rBound)
open PureShimuraBounds (submoduleCompletion casesZero)
open PureShimuraBounds.B (IsNeronIsProperCondition ArithmeticActionSubmoduleCondition CondSuccCondition)

def CoreConditionArithmeticAction_2 : Prop := PureShimuraBounds.B.FinrankConditionDimCondition fun D g _ c R => ArithmeticActionSubmoduleCondition g R → ∀ τ, PureShimuraBounds.B.KInProof c τ → ∃ N, 0 < N ∧ N ≤ E 20 R ∧ ∀ M, 0 < M → 3 ∣ M → ∀ δ : SiegelModularVarieties.submoduleAddSubmonoid g,
  CoreCondition (N * M) δ.1 1 → ∀ x ∈ D.X, ∀ x' ∈ D.X, τ x' = SiegelModularVarieties.arithmeticActionImpl δ.1 (τ x) → ∃ γ ∈ D.subMembership M, IsNeronIsProperCondition τ γ δ
theorem mono {F G : ℕ → ℕ} (h : MatrixMorGtCondition F) (l : ∀ R, F R ≤ G R) : MatrixMorGtCondition G := fun n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s k f p p' b v d =>
  (h n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s k f p p' b v ((Nat.factorial_dvd_factorial (l R)).trans d)).imp fun _ o =>
    ⟨o.1, ⟨o.2.1.1, o.2.1.2.imp fun _ t => ⟨t.1.trans (l _), t.2⟩⟩, o.2.2⟩
theorem prodLePow (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (pt : SymplecticEmbeddingZilberPink.FamIsAlgClosedCondition) (fromBlocksIdentity : OptimalSubvarieties.matrixInProof_45.CharZeroGeneralTypeCondition) (valuationLtOne : MixedSiegelBounds.SubringSubCondition_2) (denIsIntegral : PureShimuraBounds.K.IsIntegralFactorialCondition) (convexOnIcc : PureShimuraBounds.B.SubmonoidEndCardConditionCondition) (colLeSpan : PureShimuraBounds.B.ContainsSpecialLinearCardCondition)
    (mul : PureShimuraBounds.B.CardFactorialCondition) (sp : CoreConditionArithmeticAction_2) {F : ℕ → ℕ} (equivFinInProof : submoduleCompletion F) (gp : FactorialCardCarrierCondition F) : MatrixMorGtCondition (casesZero F) := by
  intro n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R starIdentity_2 cs natDegreeEqQ q0 q1Impl boundedDegreePolynomial ⟨M0, _⟩ natDegreeBound
  have sd := starIdentity_2.2.2.1.1
  have b : SiegelOptimalBounds.ContainsSpecialLinearImpl R := sd.1
  have b' : SiegelOptimalBounds.ContainsSpecialLinearImpl (R + M) := b.mono (Nat.le_add_right _ _)
  have i0 : ∀ k R, R ≤ F^[k] R := fun k R => powBoundInProof_28 equivFinInProof (Nat.zero_le k) R
  have bindEqAlgebraMap : 65536 ≤ F R := b.trans (i0 1 R)
  obtain ⟨L, hL⟩ : ∃ L, (F R).factorial = L := ⟨_, rfl⟩
  have hLNonneg : 0 < L := hL ▸ Nat.factorial_pos _
  have idealIdentity : ∀ G ≤ g + g', ∀ M, 0 < M → L ∣ M → MixedSiegelBounds.PureGoodValuationConditionLieData G M (E 95 M) := fun G l M o d => valuationLtOne G M ⟨o, .trans (hL ▸
    Nat.factorial_dvd_factorial ((SiegelOptimalBounds.stepIffWIdentityLe 6 (integralBoundEqMin b (.add (.lamInProof_2 l (.add (.subInProof_2 (le_of_add_le_left starIdentity_2.2.1)) (.subInProof_2 cs.1))) .ackBound))).trans
      ((SiegelOptimalBounds.addIdentity_3 6 1 R).trans_le (ackBoundPowBound (m := 0) equivFinInProof b le_rfl)))) d⟩
  have tendstoGtAtTop : R + 1 ≤ L := (rStrictBound equivFinInProof R).trans_le (hL ▸ Nat.self_le_factorial _)
  have r1 : R + 1 ≤ E 95 L := tendstoGtAtTop.trans (rBound _ _)
  have r2 : E 95 L ≤ F^[3] R := ackBoundPowBound equivFinInProof (b.trans (le_of_lt tendstoGtAtTop)) ((hL ▸ integralBoundEqMin bindEqAlgebraMap (.primrecGtFactorial (.subInProof_2 le_rfl))).trans (ackBoundPowBound (m := 1) equivFinInProof bindEqAlgebraMap le_rfl))
  have n1 : CondSuccCondition B.D (E 95 L) := PureShimuraBounds.B.CondSuccCondition.mono ⟨b.mono (Nat.le_succ R), ⟨sd.2.1.1.trans (Nat.le_succ R), fun i j k =>
    (sd.2.1.2 i j k).trans (Nat.cast_le.2 (Nat.le_succ R))⟩, _, AutomorphicForms.P.mvPolynomialEqSum, fun i => by
      obtain ⟨P, p1, p2, p3Impl, primrecGtPair⟩ := sd.2.2 (i, ())
      exact ((Complex.norm_real _).ge.trans (denIsIntegral R _ ⟨P, p1, p2, p3Impl, (Polynomial.aeval_algHom_apply Complex.ofRealHom.toIntAlgHom _ P).trans
        ((congrArg _ primrecGtPair).trans (map_zero _))⟩).1).trans_eq (Nat.cast_succ R).symm⟩ r1
  have c1 := PureShimuraBounds.B.comapDistinctCardCarrier cs (le_of_lt r1)
  have g0Impl := idealIdentity g' (Nat.le_add_left _ _) L hLNonneg dvd_rfl
  have fractionRingAlgebraMap : ∀ R', E 95 L ≤ R' → ArithmeticActionSubmoduleCondition g' R' := fun R' l => ⟨_, g0Impl.good.red.1, by
    rw [one_div, inv_inv]; exact_mod_cast g0Impl.pure.1.1.red.2.2.trans l, g0Impl.good.red.2⟩
  obtain ⟨Bd, b1Impl, comapIffValuation⟩ := convexOnIcc B.D g' m c _ n1 c1 q τ q0 boundedDegreePolynomial natDegreeEqQ
  obtain ⟨N, inlInr_2, submoduleMatrix, sp⟩ := sp B.D g' m c _ n1 c1 (fractionRingAlgebraMap _ le_rfl) τ natDegreeEqQ
  have b4Impl := b.mono (i0 4 R)
  replace natDegreeBound : N * L ∣ M := ((Nat.mul_dvd_mul (Nat.dvd_factorial inlInr_2 (submoduleMatrix.trans (ackBoundPowBound equivFinInProof n1.1 r2))) hL.symm.dvd).trans
    ((Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial ((integralBoundEqMin b4Impl (.add (.subInProof_2 le_rfl)
      (.subInProof_2 (powBoundInProof_28 equivFinInProof (m := 1) (by norm_num) R)))).trans ((ackBoundPowBound equivFinInProof b4Impl le_rfl).trans (powBoundInProof_28 equivFinInProof (by norm_num) R)))))).trans natDegreeBound
  have matrixIdentityToLieHom : L ∣ M := dvd_of_mul_left_dvd natDegreeBound
  have expLeNorm : 3 ∣ L := hL ▸ Nat.dvd_factorial three_pos (le_trans (by norm_num) bindEqAlgebraMap)
  have G' := (idealIdentity g' (Nat.le_add_left _ _) M M0 matrixIdentityToLieHom).good
  have m0 := a.b.extInProof_2 g r L _ _ (idealIdentity g (Nat.le_add_right _ _) L hLNonneg dvd_rfl).good
  have m1 := a.b.extInProof_2 g r M _ _ (idealIdentity g (Nat.le_add_right _ _) M M0 matrixIdentityToLieHom).good
  have fx : ∀ v : MatrixMvPolynomialCondition B.D.n ℝ, W.matrixInProof_6 1 *ᵥ v = v := fun v => by rw [show W.matrixInProof_6 1 = 1 from PureShimura.L.matrixEqOne, one_mulVec]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Subgroup (memPts B.D.n), ∀ γ, γ ∈ Λ ↔ ∃ δ ∈ adjoinLeSubmodule g' M, IsNeronIsProperCondition τ γ δ :=
    ⟨(InvariantKernel.R.PrImpl comapIffValuation 1 ⊓ (adjoinLeSubmodule g' M).comap (MonoidHom.snd _ _)).map (MonoidHom.fst _ _), fun γ =>
      ⟨by rintro ⟨a, ⟨m, m'⟩, rfl⟩; exact ⟨a.2, m', m.1, fun x hx => m.2.2.2 x ⟨hx, fx x⟩⟩, fun ⟨δ, m', m⟩ =>
        ⟨(γ, δ), ⟨⟨m.1, fun _ _ => one_dvd _, (mul_one _).trans (one_mul _).symm, fun x hx => m.2 x hx.1⟩, m'⟩, rfl⟩⟩⟩
  replace sp : ∀ δ ∈ adjoinLeSubmodule g' M, ∀ x ∈ B.D.X, ∀ x' ∈ B.D.X, τ x' = SiegelModularVarieties.arithmeticActionImpl δ.1 (τ x) → ∃ γ ∈ B.D.subMembership L, IsNeronIsProperCondition τ γ δ :=
    fun δ d x hx x' hx' e => by
      have natDegreeBound : ((N * L : ℕ) : ℤ) ∣ (2 * M : ℕ) := Int.natCast_dvd_natCast.2 (natDegreeBound.mul_left 2)
      obtain k | k := G'.base.idealIdentity_2 δ d
      · exact sp L hLNonneg expLeNorm δ (fun i j => natDegreeBound.trans (k i j)) x hx x' hx' e
      have valuationSubringInProof_2 := fun x hx => SubdomainZilberPink.Top.arithmeticActionIdentity_28 SiegelModularVarieties.zmultiplesInProof δ (natDegreeEqQ x hx).1.1
      obtain ⟨γ, o, t⟩ := sp L hLNonneg expLeNorm ⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩ (fun i j => natDegreeBound.trans (by
        rw [← dvd_neg, ← Matrix.neg_apply, neg_sub', neg_neg]; exact k i j)) x hx x' hx' (e.trans (valuationSubringInProof_2 x hx).symm)
      exact ⟨γ, o, t.1, fun x hx => (t.2 x hx).trans (valuationSubringInProof_2 x hx)⟩
  have zMod_4 : F^[4] R ≤ F^[4] (R + M) := equivFinInProof.mono.iterate 4 (Nat.le_add_right _ _)
  have hboundaryEq := (r2.trans (powBoundInProof_28 equivFinInProof (n := 4) (by norm_num) R)).trans zMod_4
  have i1Impl := colLeSpan B.D g' _ τ Bd q (2 * M ^ 2) _ Λ (n1.mono hboundaryEq) comapIffValuation (fractionRingAlgebraMap _ hboundaryEq) (c1.1.trans hboundaryEq) ((b1Impl.trans (ackBoundPowBound equivFinInProof n1.1 r2)).trans zMod_4)
    (q1Impl.trans ((le_of_lt r1).trans hboundaryEq)) (by positivity) ((integralBoundEqMin b' (.mul .ackBound (.pow (.subInProof_2 (Nat.le_add_left _ _)) .ackBound))).trans
      (ackBoundPowBound equivFinInProof b' (i0 3 _))) (fun γ h => ((hΛ γ).1 h).elim fun _ k => InvariantKernel.R.subgroupEquiv_2 k.2.1)
    fun γ δ k t => (hΛ γ).2 ⟨δ, (mul g' M _ G'.maxIdentity).2 δ k, t⟩
  obtain ⟨Γ₀, g1, -⟩ := gp n D μ₀ h₀ g r B 𝔲 e R starIdentity_2 L hLNonneg hL.dvd
  obtain ⟨Γ₁, g2, i2Impl⟩ := gp n D μ₀ h₀ g r B 𝔲 e R starIdentity_2 M M0 (hL.dvd.trans matrixIdentityToLieHom)
  obtain ⟨i3Impl, T, t1, t2⟩ := comapDistinct e a x.lv m1 g2 i2Impl i1Impl
  have pointSubmoduleLePow := b'.mono (i0 5 _)
  refine ⟨subalgebraInProof_8 e M Λ, ⟨⟨i3Impl, T, T.finite_toSet, t2⟩, fun γ ⟨β, s, δ, d, k⟩ => let ⟨δ', d1, d2⟩ := (hΛ δ).1 d; ⟨β, s, δ, δ', d1, d2, k⟩⟩,
    ⟨i3Impl, T, (t1.trans (integralBoundEqMin pointSubmoduleLePow (.mul (.subInProof_2 (powBoundInProof_28 equivFinInProof (m := 1) (by norm_num) _)) (.subInProof_2 (ackBoundPowBound equivFinInProof (n1.1.mono hboundaryEq) le_rfl))))).trans
      ((ackBoundPowBound equivFinInProof pointSubmoduleLePow le_rfl).trans (powBoundInProof_28 equivFinInProof (n := 99) (by norm_num) _)), t2⟩,
    aevalEquivEqMinpoly e a natDegreeEqQ pt (a.b.extInProof_2 _ _ M _ _ (idealIdentity _ le_rfl M M0 matrixIdentityToLieHom).good) h₀ (fun γ ⟨β, s, δ, d, k⟩ μ h =>
      mvPolynomialEqCast (R := ℂ) γ ▸ (k.matrixEqExp a ((m1.mem β).1 s).1 (i1Impl.1 δ d) h).1) fun μ h μ' h' => ?_⟩
  obtain ⟨⟨x1, x2Impl⟩, -⟩ := vMembership_4 e h
  obtain ⟨⟨y1Impl, y2⟩, -⟩ := vMembership_4 e h'
  refine (isPullbackSpec a m1 G'.maxIdentity x1 y1Impl (natDegreeEqQ _ x2Impl).1.1 (natDegreeEqQ _ y2).1.1).trans ⟨fun ⟨p, p'⟩ => ?_, ?_⟩
  · obtain ⟨β, s, w⟩ := m1.sep _ x1 _ y1Impl p
    obtain ⟨δ', d1, d2⟩ := G'.base.sep _ (natDegreeEqQ _ x2Impl).1.1 _ (natDegreeEqQ _ y2).1.1 p'
    obtain ⟨δ, d3, mulLePow⟩ := sp δ' d1 _ x2Impl _ y2 d2
    have valuationIdentity_8 : (e.σ μ').2 = arithmeticAction δ (e.σ μ).2 := SymplecticEmbeddingZilberPink.B.injectiveMatrix_4 c ((natDegreeEqQ _ y2).2.symm.trans ((congrArg _ (d2.trans (mulLePow.2 _ x2Impl).symm)).trans
      (natDegreeEqQ _ ((InvariantKernel.R.subgroupEquiv_2 mulLePow.1).2.le ⟨_, x2Impl, rfl⟩)).2))
    have s0 := subgroupBound_5 fromBlocksIdentity M0 matrixIdentityToLieHom s
    obtain ⟨γ, o, k⟩ := eqvIffCast_2.1 ((g1.2.2 μ h μ' h').1.1 ⟨β, s0, δ, d3, _, rfl, Prod.ext w valuationIdentity_8⟩)
    obtain ⟨β', s', δ₁, valueEqZero_18, R'⟩ := g1.2.1 γ o
    have matrixInProof : ∀ {β}, β ∈ subgroupInProof_5 g r L → baseVarInProof β := fun h => ((m0.mem _).1 h).1
    obtain ⟨hPrimrecGtZip, eventuallyMem⟩ := ((x.lv _ L).1 _).1 valueEqZero_18
    have v := (ValuationSubmonoidCondition.matrixEqExp a (matrixInProof s') hPrimrecGtZip (γ := algebraMapIffMul γ) R' h).2
    rw [mvPolynomialEqCast, ← k] at v
    have mm := mul_mem (inv_mem s0) s'
    have e1 := evalBoundInProof_3 a (matrixInProof mm) (coreConditionCoeffMembership_2 e a m0 (hL ▸ Nat.dvd_factorial two_pos (le_trans (by norm_num) bindEqAlgebraMap)) mm) x1 (by
      rw [(coeffEqZero a).addMemIsUnitNonsingInvIff (matrixInProof s') (matrixInProof (inv_mem s0)) x1, show SiegelModularVarieties.arithmeticActionImpl β'.1 _ = _ from (congrArg Prod.fst v).trans w,
        ← (coeffEqZero a).addMemIsUnitNonsingInvIff (matrixInProof s0) (matrixInProof (inv_mem s0)) x1, inv_mul_cancel, OptimalSubvarieties.arithmeticActionEqEval])
    have e2 := GaloisActionOnPoints.IsPreconnectedConnectedComponentInTheory.vEqAlgebraicIndependent x.c2 (mul_mem (inv_mem mulLePow.1) (((x.lv _ 3).1 _).2 ⟨hPrimrecGtZip, fun i j =>
      (Int.natCast_dvd_natCast.2 expLeNorm).trans (eventuallyMem i j)⟩)) x2Impl (by
        rw [arithmeticAction, show Matrix.map _ _ = _ from idealIdentityIdentity_2 _ _, ← mulVec_mulVec,
          show PureShimura.L.idealIdentity ℝ δ₁ *ᵥ _ = PureShimura.L.idealIdentity ℝ δ *ᵥ _ from (congrArg Prod.snd v).trans valuationIdentity_8, mulVec_mulVec, (idealIdentityIdentity δ).2, one_mulVec])
    rw [← inv_mul_eq_one.1 e1, ← inv_mul_eq_one.1 e2] at R'
    exact ⟨γ, ⟨β, s, δ, (hΛ δ).2 ⟨δ', d1, mulLePow⟩, R'⟩, k⟩
  · rintro ⟨γ, ⟨β, s, δ, d, R'⟩, k⟩
    obtain ⟨δ', d1, d2⟩ := (hΛ δ).1 d
    have v := (R'.matrixEqExp a ((m1.mem β).1 s).1 (i1Impl.1 δ d) h).2
    rw [mvPolynomialEqCast, ← k] at v
    rw [← v]
    exact ⟨((m1.mem β).1 s).2 _ x1, d2.2 _ x2Impl ▸ ((a.G.f.submoduleMatrix_17 g' M _ G'.maxIdentity).1 δ').1 d1 _ (natDegreeEqQ _ x2Impl).1.1⟩
end MixedShimuraBounds.ArithmeticActionDenCondition
