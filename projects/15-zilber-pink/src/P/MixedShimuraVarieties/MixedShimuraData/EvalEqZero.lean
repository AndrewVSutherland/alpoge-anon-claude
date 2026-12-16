import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.AevalEqRange
import P.MixedShimuraVarieties.MixedShimuraData.SumIdentity
import P.SiegelModularVarieties.UniformOptimalBounds.IteratedTower

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MixedShimuraBounds.SubalgebraEndFilterRelData
open Matrix Complex PureShimura MixedShimura Filter Topology MixedShimura.SubmoduleFinAttributeCandData MixedShimura.L MixedShimura.ModelSequenceOfBlowupsCondition
open SiegelModularVarieties.F (isHomogeneousIdentity)
open SiegelModularVarieties.SequenceOfBlowupsCondition (HsInProof)
open OptimalSubvarieties (co ssImpl)
open OptimalSubvarieties.UniformizingMaps (elimCard_4 elimCard_2)
open MvPolynomial (eval aeval)
open SiegelOptimalBounds (SubfieldWittVectorCondition)
theorem evalEqZero_178 (he : ∀ R, ∃ h, PureShimuraBounds.K.IsComplToBilinCondition.ContDiffPosOutBoundedContinuousData ℂ R h) (fill : SiegelModularVarieties.IdealMvPolynomialCondition_4) {G : MonodromyFramework.MatrixMvPolynomialMatrixZeroLocus} {m : Type} [Fintype m] (U : MonodromyFramework.IooCarrierCondition G m) {P} (zc : MonodromyFramework.IsPrimeMvPolynomialCondition_2 U P)
    (hc : IsPreconnected U.Ω) {v₀} (m₀ : v₀ ∈ U.Ω) {Ψ} (t : MonodromyFramework.lamInProof U Ψ) : ∃ c, ∀ φ, subfieldInProof_2 U.Ω U.x Ψ φ → ∀ v ∈ U.Ω, φ v ≠ 0 →
      ∃ R : MvPolynomial m ℂ, R.totalDegree ≤ c ∧ eval (U.x v) R ≠ 0 ∧ ∀ v' ∈ U.Ω, φ v' = 0 → eval (U.x v') R = 0 := by
  have cl : ∀ φ, subfieldInProof_2 U.Ω U.x Ψ φ → ∃ P' : Ideal (MvPolynomial (Option m) ℂ), P'.IsPrime ∧
      MvPolynomial.zeroLocus ℂ P' = Set.range (zMembership_4 (U.Ω.domRestrict U.x) (U.Ω.domRestrict φ)) := fun φ ⟨p1, p2, C, p3Impl⟩ => by
    obtain ⟨U', -, u1, primrecGtUnpair, P', u, wittVector⟩ := MonodromyFramework.P.existsAddSubgroup fill G _ U P U.Γ φ zc hc le_rfl (by rw [Subgroup.subgroupOf_self]; infer_instance) p1
      (fun γ u v m => p2 v m _ (U.intermediateFieldAlgebraicNumbers γ u v m).1 (U.intermediateFieldAlgebraicNumbers γ u v m).2.symm) fun β xl => expConditionIff.1 (sumLeCard
        ((ex mulEqDiagonal).smul_mem (expConditionIff.2 (t β xl)) (C : ℂ)) fun u _ m => (p3Impl _ (xl.2.1 m)).trans (by
          rw [Pi.smul_apply, norm_smul, norm_real]; gcongr; exact le_abs_self C))
    exact ⟨P', u, by rw [wittVector, u1, primrecGtUnpair, Set.image_eq_range]; rfl⟩
  have off : ∀ φ, subfieldInProof_2 U.Ω U.x Ψ φ → ∀ s (v : U.Ω), φ v ≠ s → zMembership_4 (U.Ω.domRestrict U.x) (fun _ => s) v ∉
      Set.range (zMembership_4 (U.Ω.domRestrict U.x) (U.Ω.domRestrict φ)) := fun φ p s v n ⟨v', e⟩ =>
    n ((p.2.1 _ v'.2 _ v.2 (funext fun j => congrFun e (some j))).trans (congrFun e none))
  obtain ⟨N, r⟩ := aevalIdentity U.isOpen (y := U.x) (Ψ := Ψ) fun φ p => by
    obtain ⟨P', -, e⟩ := cl φ p
    obtain ⟨R, i, n⟩ : ∃ R ∈ P', _ := by
      simpa only [← e, MvPolynomial.mem_zeroLocus_iff, not_forall, exists_prop] using off φ p (φ v₀ + 1) ⟨v₀, m₀⟩ (by simp)
    exact ⟨_, R, le_rfl, fun v => e.ge ⟨v, rfl⟩ R i, _, _, n⟩
  refine (aevalEqRange (U.Ω.domRestrict U.x) he N).imp fun c h φ p v i n => by_contra fun u => ?_
  obtain ⟨P', q, e⟩ := cl φ p
  refine off φ p 0 ⟨v, i⟩ n (h _ P' q e (r φ p) _ fun R d z => by_contra fun w => ?_)
  have ev : ∀ x, eval x (aeval (fun o => Option.elim o 0 MvPolynomial.X) R) = eval (fun o => Option.elim o 0 x) R := fun x =>
    (OptimalSubvarieties.evalIdentity_8 _ _ _).trans (congrArg (eval · R) (funext (Option.rec (map_zero _) fun _ => MvPolynomial.eval_X _)))
  exact u ⟨_, (PureShimuraBounds.K.IsComplToBilinCondition.aevalLeTotalDegree_3 (Option.rec (by simp) fun _ => (MvPolynomial.totalDegree_X _).le) R).trans d, (ev _).trans_ne w,
    fun v' i' y => (ev _).trans (by have := z ⟨v', i'⟩; rw [← y] at this ⊢; exact this)⟩
variable {n g r M : ℕ} {B : SubmoduleFinAttributeCandData g} {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ} {D : Datum n} {μ₀ : MatrixMvPolynomialCondition n ℂ} {𝔲 : OptimalSubvarieties.Sub r}
  (auImpl : SubfieldCountableCondition) (fx : CharZeroIntermediateFieldCondition_7) (im : ComapIdentityOfRealCondition) (h₀ : μ₀ ∈ pts D) (e : RankMatrixCondition D μ₀ r B 𝔲) (a : SubmoduleFrameSubalgebraEmbGraphData) (y : LieCanonicalHeightsAddBoundGraphData) (totalDegreeIffEval : IsAlgClosedMvPolynomialCondition_2) {Γ : Subgroup (memPts n)}
  (gp : e.SubgroupSubMembershipCondition M Γ) {c hMinpolyIdentityPar hBaseInProof_4} (valuationLtOne : OptimalSubvarieties.ValuationCondition g M c hMinpolyIdentityPar) (b : B.D.Base M θ hBaseInProof_4) (k : ℕ) (s : Finset (MatrixMvPolynomialCondition n ℚ)) {G : MonodromyFramework.MatrixMvPolynomialMatrixZeroLocus} {Φ π}
  (h : subalgebraInProof_8 M (e.σ '' hermitianDomain D μ₀) G Φ π)
include auImpl fx im h₀ a y totalDegreeIffEval gp valuationLtOne b h in
theorem evalEqZero_108 (he : ∀ R, ∃ h, PureShimuraBounds.K.IsComplToBilinCondition.ContDiffPosOutBoundedContinuousData ℂ R h) (subringInProof_19 : subringInProof_16) (M0 : 0 < M) {𝒯} (minpolyIdentity : SiegelModularVarieties.F.ModelInProof (B.X r) (intermediateFieldIdentity (co M) θ) 𝒯)
    (mvPolynomialInProof_9 : SiegelModularVarieties.F.Subvariety (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (co M) θ)) (fixedFieldMemIcc M (e.σ '' hermitianDomain D μ₀))) : ∀ᶠ d in atTop, ∀ f : MatrixMvPolynomialCondition n ℚ → FrameMatrix D μ₀ → ℂ,
      (∀ χ ∈ s, IsForm D μ₀ Γ k χ (f χ)) → ∀ p F, IsFrame D μ₀ p F → ∑ χ ∈ s, f χ F ≠ 0 → ∃ P, SubfieldWittVectorCondition Set.univ d P ∧
        eval (intermediateFieldIdentity (co M) θ (e.σ p)) P ≠ 0 ∧ ∀ μ F, IsFrame D μ₀ μ F → ∑ χ ∈ s, f χ F = 0 → eval (intermediateFieldIdentity (co M) θ (e.σ μ)) P = 0 := by
  have X := fun μ m => h.im.2 ⟨μ, m, rfl⟩
  refine (eventually_all.2 fun c₀ => eventually_all.2 fun 𝒰 => eventually_imp_distrib_left.2 fun
    ⟨c0, U, o, p₀, m₀, finiteIndexInProof_14⟩ => ?_).mono fun d (u : ∀ c₀ 𝒰, (c₀ ∈ 𝒰 ∧ ∃ U, Loc θ Φ c₀ 𝒰 U ∧ ∃ p ∈ hermitianDomain D μ₀, e.σ p ∈ elimCard_4 (B.X r) (intermediateFieldIdentity (co M) θ) 𝒰) →
      ∀ f, _ → ∀ p F, _ → _ → e.σ p ∈ elimCard_4 (B.X r) (intermediateFieldIdentity (co M) θ) 𝒰 → _) f f1 p F m z =>
        let ⟨c₀, 𝒰, c0, evalIdentity_4, un⟩ := valuationIdentity_2 a y subringInProof_19 M0 valuationLtOne b minpolyIdentity (X p m.1)
        u c₀ 𝒰 ⟨c0, (un _ G Φ π h mvPolynomialInProof_9).imp fun _ o => ⟨o, p, m.1, evalIdentity_4⟩⟩ f f1 p F m z evalIdentity_4
  have g1 : ∀ μ ∈ hermitianDomain D μ₀, e.σ μ ∈ elimCard_4 (B.X r) (intermediateFieldIdentity (co M) θ) 𝒰 → ∃ v ∈ U.Ω, Φ v = e.σ μ ∧ U.x v = elimCard_2 (intermediateFieldIdentity (co M) θ) c₀ 𝒰 (e.σ μ) :=
    fun μ m i => let ⟨v, l, l'⟩ := h.im.1.ge ⟨μ, m, rfl⟩
      ⟨v, o.om.ge ⟨l, l'.symm.subst (motive := (· ∈ _)) i⟩, l', (congrFun o.x v).trans (congrArg _ l')⟩
  obtain ⟨v₀, n₀, -⟩ := g1 p₀ m₀ finiteIndexInProof_14
  obtain ⟨P, zc⟩ := o.evalIdentity_18 ⟨v₀, n₀⟩
  obtain ⟨Ψ, t, q⟩ := sumIdentity_306 auImpl fx im h₀ e a y totalDegreeIffEval gp valuationLtOne b k s h c0 o
  obtain ⟨N, w⟩ := evalEqZero_178 he a.G.f.conjInProof_12 U zc o.conn n₀ t
  refine (eventually_ge_atTop ((1 + 𝒰.card) * (N + 1))).mono fun d l f f1 p F m z evalIdentity_4 => ?_
  obtain ⟨φ, q1Impl, q2Impl⟩ := q f f1
  obtain ⟨v, i, e1, e2⟩ := g1 p m.1 evalIdentity_4
  obtain ⟨R, r1, r2, addBound⟩ := w φ q1Impl v i (mt (q2Impl v i p F m e1).1 z)
  obtain ⟨Q, j1Impl, j2Impl⟩ := isHomogeneousMemEval (B.X r) (intermediateFieldIdentity (co M) θ) c0 r1
  refine ⟨Q, ⟨⟨_, l, j1Impl⟩, fun _ => trivial⟩, (j2Impl _ evalIdentity_4.1).2 ⟨evalIdentity_4, e2 ▸ r2⟩, fun μ F m z => by_contra fun u => ?_⟩
  obtain ⟨u1, primrecGtUnpair⟩ := (j2Impl _ (X μ m.1)).1 u
  obtain ⟨v, i, e1, e2⟩ := g1 μ m.1 u1
  exact primrecGtUnpair (e2 ▸ addBound v i ((q2Impl v i μ F m e1).2 z))
end MixedShimuraBounds.SubalgebraEndFilterRelData
