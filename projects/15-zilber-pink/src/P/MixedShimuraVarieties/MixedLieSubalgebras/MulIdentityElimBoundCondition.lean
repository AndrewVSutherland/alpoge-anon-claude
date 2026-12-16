import P.MixedShimuraVarieties.MixedLieSubalgebras.BallCondition
import P.MixedShimuraVarieties.MixedLieSubalgebras.RedL
import P.MixedShimuraVarieties.MixedLieSubalgebras.AddMem
import P.SiegelSubdomainBounds.MumfordTateBounds.SubmoduleContainsSpecialLinear
import P.SpecialClosureComplexity.HilbertFunctionBounds.AddBound2
import P.PureShimuraVarieties.RootsAndWeights.OutParamNoIndex
import P.PureShimuraVarieties.HermitianSymmetricDomains.ReplicateRowSmulMulVec
import P.PureShimuraVarieties.DerivativeEstimates.BijDifferentiableOn

set_option autoImplicit false
noncomputable section
namespace MixedShimura.J
section
open PureShimura PureShimura.L MixedShimura.L SubmoduleFinAttributeCandData Matrix Polynomial
open PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition (elimBound_2 toFunElimBound evalEqZero arithmeticActionEqElimBound subMembershipIff_2 uEqElimBound elimBoundIff_2 elimBoundIdentity_8 elimBoundIdentity_9 elimBoundIff)
open PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition (mono adjoinEqTop)
open OptimalSubvarieties (boundedDegreeMembership detNeAlgebraMap baseVarInProof)
open PureShimuraBounds.K (Sc subgroupEquivEval)
open PureShimuraBounds.ValInvImpTheory (submoduleMvPolynomial_6)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def ValuationSubringOverCondition (D : Dt) (C : ℕ) : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.subMembership 3, ∀ U N, D.SubSubmoduleCondition U (arithmeticAction γ y) → D.MatrixSubmoduleCondition U N → AdelicGaloisAction.SubmoduleSpanCondition U (C * N ^ 2)
theorem submoduleIdentity_27 {D : Dt} {b c : ℕ} (h : PureShimuraBounds.SubMembershipArithmeticAction_5 D b) (k : PureShimuraBounds.FlipConditionCondition D b c) : ValuationSubringOverCondition D c := fun y m => (h y m).imp fun _ u =>
  ⟨u.1, fun U N o d => by
    obtain ⟨v, p⟩ := AdelicGaloisAction.existsSingleMatrixIff d
    refine AdelicGaloisAction.LeAddOneMapMonoTheory.idealBound p o fun i => Submodule.subset_span ⟨(p.2 _).1, _, rfl, fun j => ?_⟩
    rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact_mod_cast k U _ N v u.2 o p j i⟩
def MulIdentityElimBoundCondition {E E₂ : Dt} (e : Fin E.n ⊕ Fin E.n ≃ Fin E₂.n) (c : ℕ) : Prop := ∀ (N : ℕ) y y', mulIdentity E N y y' → ∃ G, E₂.IntegralIdentityLogCondition G (elimBound_2 e y' y) ∧
  (∃ N' ≤ (N + 2) ^ c, E₂.MatrixSubmoduleCondition G N') ∧ ∀ w, E₂.IntegralIdentityLogCondition G (elimBound_2 e y' w) → w ∈ E.submoduleSubmodule (E.subDep y) y
theorem existsMulIdentity (𝔰 : Sc) {E E₂ : Dt} {e : Fin E.n ⊕ Fin E.n ≃ Fin E₂.n} (q : AdelicGaloisAction.SubgroupZModCondition_2 e) (x : LieCanonicalHeightsAddBoundGraphData) {c a b : ℕ} (R : ValuationSubringOverCondition E c) (ha : submoduleMvPolynomial_6 E a)
    (hb : submoduleMvPolynomial_6 E₂ b) (i1Impl : PureShimuraBounds.K.mulIdentity 𝔰 c 5) (i2Impl : PureShimuraBounds.K.mulIdentity 𝔰 a 5) (i3Impl : PureShimuraBounds.K.mulIdentity 𝔰 b 5) : ∃ k, PureShimuraBounds.K.mulIdentity 𝔰 k 12 ∧ MulIdentityElimBoundCondition e k := by
  obtain ⟨k, i4Impl, hk⟩ : ∃ k, PureShimuraBounds.K.mulIdentity 𝔰 k 12 ∧ ∀ N : ℕ, ((c * N ^ 2 + 2) ^ a + c * N ^ 2 + 2) ^ b ≤ (N + 2) ^ k :=
    ⟨((c * 2 ^ 2 + 2) ^ a + c * 2 ^ 2 + 2) ^ b, ⟨subgroupEquivEval 𝔰 _ _⟩, fun N => by
      have := (PureShimuraBounds.SubgroupEquivSubCondition.evalLePow_3 (((C c * .X ^ 2 + 2) ^ a + C c * .X ^ 2 + 2) ^ b) N).le
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at this
      exact this⟩
  refine ⟨k, i4Impl, ?_⟩
  rintro N y _ ⟨U, n, ⟨o, -⟩, hm, d, nN, η, hη, v, m, rfl⟩
  obtain ⟨γ, hγ, r⟩ := R y o.1
  have g := (((x.lv E 3).1 γ).1 hγ).1
  obtain ⟨o', t, -⟩ := TorCondition.algebraicIndependentEqZero x.lv x.mulVecLinArithmeticAction g o
  have s1 := mono (Y := c * N ^ 2) (r _ n o' (TorCondition.mulVecLinInProof g d)) (by gcongr; exact_mod_cast nN)
  obtain ⟨G, g1, g2, continuousLinearMapInProof⟩ := subIffSubmodule q o'.2.1 (mono s1 (Nat.le_add_left _ _)) (mono ((ha _ _ s1).2 _ s1).2 (Nat.le_add_right _ _))
  have m' := t.le ⟨v, m, rfl⟩
  have ad : E₂.IntegralIdentityLogCondition G (elimBound_2 e (arithmeticAction γ v) (arithmeticAction γ y)) := ⟨(elimBoundIff q _ _).2 ⟨m'.1, o'.1⟩, g1, (continuousLinearMapInProof _ _).2 ⟨o'.2.2, m'.2⟩⟩
  obtain ⟨N', nb, totalDegreeIffEval⟩ := (hb _ _ g2).1 _ (submoduleSpanInduction ad)
  have p := (((x.lv E₂ 3).1 _).1 ((subMembershipIff_2 q x.lv dvd_rfl _).2 ⟨_, mul_mem hη (inv_mem hγ), _, inv_mem hγ, rfl⟩)).1
  have e1 : arithmeticAction (evalEqZero e (η * γ⁻¹) γ⁻¹) (elimBound_2 e (arithmeticAction γ v) (arithmeticAction γ y)) = elimBound_2 e (arithmeticAction η v) y := by
    rw [arithmeticActionEqElimBound, ← TorCondition.arithmeticActionIdentity, ← TorCondition.arithmeticActionIdentity, inv_mul_cancel_right, inv_mul_cancel, TorCondition.arithmeticActionEqEval]
  have n2Impl := (TorCondition.algebraicIndependentEqZero x.lv x.mulVecLinArithmeticAction p (submoduleSpanInduction ad)).1
  refine ⟨_, e1 ▸ ⟨n2Impl.1, n2Impl.2.1, TorCondition.arithmeticActionMemSubmodule ad.2.2⟩, ⟨N', nb.trans (hk _), TorCondition.mulVecLinInProof p totalDegreeIffEval⟩, fun w u => ?_⟩
  have u1 := TorCondition.arithmeticActionMemSubmodule (γ := (evalEqZero e (η * γ⁻¹) γ⁻¹)⁻¹) u.2.2
  have e2 : elimBound_2 e (arithmeticAction η v) w = arithmeticAction (evalEqZero e (η * γ⁻¹) γ⁻¹) (elimBound_2 e (arithmeticAction γ v) (arithmeticAction γ w)) := by
    rw [arithmeticActionEqElimBound, ← TorCondition.arithmeticActionIdentity, ← TorCondition.arithmeticActionIdentity, inv_mul_cancel_right, inv_mul_cancel, TorCondition.arithmeticActionEqEval]
  rw [mulVecLinEqU, e2, ← TorCondition.arithmeticActionIdentity, inv_mul_cancel, TorCondition.arithmeticActionEqEval] at u1
  have w1Impl := ((elimBoundIff q _ _).1 u.1).2
  obtain ⟨w', w2Impl, submoduleExpSym⟩ := t.ge (show arithmeticAction γ w ∈ _ from ⟨TorCondition.aevalMemO g w1Impl, by simpa using sub_mem m'.2 ((continuousLinearMapInProof _ _).1 u1).2⟩)
  have := congrArg (arithmeticAction γ⁻¹) submoduleExpSym
  rw [← TorCondition.arithmeticActionIdentity, ← TorCondition.arithmeticActionIdentity, inv_mul_cancel, TorCondition.arithmeticActionEqEval, TorCondition.arithmeticActionEqEval] at this
  exact submoduleSubmoduleInclusion hm (this ▸ w2Impl)
variable {g r : ℕ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r}
theorem subMembershipMembership_3 (𝔰 : Sc) (a : SubmoduleFrameSubalgebraEmbGraphData) (l1 : LieMinpolyIdentityCondition) (subIsSymm : OptimalSubvarieties.ThetaGaloisOrbits.IsSymmSubCondition 𝔲) (x : LieCanonicalHeightsAddBoundGraphData) (traceMemSpan : BaseVarSubMembershipCondition) {B₂ : SubmoduleFinAttributeCandData (g + g)}
    {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : AdelicGaloisAction.SubgroupZModCondition_2 e) {E₂ : Dt} {e₂ : Fin B.E.n ⊕ Fin B.E.n ≃ Fin E₂.n} {c c' N₀ : ℕ} (hc : MulIdentityElimBoundCondition e₂ c)
    (mapDomainEqDegree : MixedShimuraBounds.SubgroupZModCondition_8 r B B B₂ e e₂ c') (isUnitEqMul : OptimalSubvarieties.SubmoduleSpanCondition 𝔲 N₀) (i1Impl : PureShimuraBounds.K.mulIdentity 𝔰 c 12) (i2Impl : PureShimuraBounds.K.mulIdentity 𝔰 c' 3) (i3Impl : PureShimuraBounds.K.mulIdentity 𝔰 N₀ 0) :
    ∃ k : ℕ, PureShimuraBounds.K.mulIdentity 𝔰 k 17 ∧ ∀ (N : ℕ), ∀ s ∈ B.X r, ∀ p ∈ B.X r, OptimalSubvarieties.ThetaGaloisOrbits.LieTCondition 𝔲 N s.1 p.1 → mulIdentity B.E N (B.filterInProof_4 p) (B.filterInProof_4 s) →
      ∀ z ∈ submoduleSubmodule (detNeAlgebraMap g 𝔲, ⊥) p, ∀ γ₁ γ, baseVarInProof γ₁ → baseVarInProof γ → ∀ δ₁ ∈ B.D.subMembership 3, ∀ δ ∈ B.D.subMembership 3,
        SubmoduleSubmoduleLieCondition_3 e 𝔲 (valuationStrictBound γ₁ δ₁ s) ((N + 2) ^ k) (valuationStrictBound γ δ z) := by
  have auImpl := OptimalSubvarieties.hFMembershipIdentity.addIffSubmoduleSubmodule (g := g) a.G a.l subIsSymm isUnitEqMul g r
  obtain ⟨k, i4Impl, hk⟩ : ∃ k, PureShimuraBounds.K.mulIdentity 𝔰 k 17 ∧ ∀ N : ℕ, ((N + 2) ^ c + 2) ^ c' + (N + N₀) ≤ (N + 2) ^ k :=
    ⟨((2 + 2) ^ c + 2) ^ c' + (2 + N₀), ⟨subgroupEquivEval 𝔰 _ _⟩, fun N => by
      simpa only [eval_add, eval_pow, eval_C, eval_X, eval_ofNat] using (PureShimuraBounds.SubgroupEquivSubCondition.evalLePow_3 (((.X + 2) ^ c + 2) ^ c' + (.X + C N₀)) N).le⟩
  refine ⟨k, i4Impl, ?_⟩
  rintro N s hs p hp ⟨𝔮, n, nN, a1, a2, a3⟩ hEdge z hz γ₁ γ i₁ i δ₁ d₁ δ d
  obtain ⟨G, g1, ⟨n', g2, continuousLinearMapInProof⟩, subgroupInProof_2⟩ := hc N _ _ hEdge
  obtain ⟨U, u1, primrecGtUnpair⟩ := mapDomainEqDegree G
  obtain ⟨n₂, wittVector, u4⟩ := u1 _ _ (submoduleSpanInduction g1) continuousLinearMapInProof
  obtain ⟨𝔥, h1, h2⟩ := auImpl 𝔮 _ n a1 a2
  obtain ⟨z1Impl, z2Impl, -⟩ := subfieldInProof_23 a l1 subIsSymm hp hz
  have b1Impl : IntegralIdentityLogCondition (𝔥, U) (jjImpl e s z) := (primrecGtUnpair 𝔥 s z).2 ⟨(h2 _ hs.1 _ z1Impl.1).2 ⟨p.1, ⟨hp.1, by simpa using neg_mem hz.1.2⟩, a1⟩,
    by rwa [sub_eq_zero.1 (xEqZero_3.le hz.2.2)]⟩
  have b2Impl : TotalDegreeCondition (B := B₂) (𝔥, U) ((N + 2) ^ k) := ⟨OptimalSubvarieties.prodLeDegree h1 (((Nat.add_le_add_right (by exact_mod_cast nN) _).trans le_add_self).trans (hk N)),
    n₂, ((wittVector.trans (by gcongr)).trans le_self_add).trans (hk N), u4⟩
  obtain ⟨γ₂, i₂, -, e1⟩ := (a.l.lieCondition g r g r).2.1 γ₁ γ i₁ i
  have e2 : ∀ w ∈ B.X r, valuationStrictBound γ₂ (evalEqZero e δ₁ δ) (jjImpl e s w) = jjImpl e (valuationStrictBound γ₁ δ₁ s) (valuationStrictBound γ δ w) := fun w h =>
    Prod.ext (e1 _ hs.1 _ h.1) (arithmeticActionEqElimBound _ _ _ _)
  obtain ⟨_, -, -, -, t⟩ := (traceMemSpan _ (r + r) B₂).1 γ₂ i₂ _ ((subMembershipIff_2 q x.lv dvd_rfl _).2 ⟨_, d₁, _, d, rfl⟩)
  obtain ⟨l, -, -, t1, t2⟩ := t (𝔥, U)
  have L := (l1 _ (r + r) B₂).2
  obtain ⟨n1, n2Impl⟩ := (L _ _).1 b1Impl
  obtain ⟨-, t3Impl, univPiFinset, -⟩ := t2 _ n1
  refine ⟨l, e2 z z1Impl ▸ t3Impl b1Impl, t1 _ b2Impl, fun w h u => ?_⟩
  have w1Impl := (submoduleSubmoduleIdentity_2 traceMemSpan l1 subIsSymm (OptimalSubvarieties.baseVarInProof_3 a.l i) (inv_mem d) h).1
  have w2Impl := subringEqNorm a (OptimalSubvarieties.baseVarInProof_3 a.l i) δ⁻¹ h
  rw [inv_inv, inv_inv] at w2Impl
  obtain ⟨v, v1, v2⟩ := univPiFinset.ge ((((L _ _).1 (t3Impl b1Impl)).2 _).2 u)
  have v3 := congrArg (valuationStrictBound γ₂⁻¹ (evalEqZero e δ₁ δ)⁻¹) v2
  rw [subringEqNorm a i₂ _ (((L _ _).2 n1).2.1 v1), ← w2Impl, ← e2 _ w1Impl, subringEqNorm a i₂ _ ⟨((a.l.lieCondition g r g r).1 _ _).1.2 ⟨hs.1, w1Impl.1⟩,
    (elimBoundIff q _ _).2 ⟨hs.2, w1Impl.2⟩⟩] at v3
  obtain ⟨gLePow, isDedekindDomainHeightOneSpectrum⟩ := (primrecGtUnpair 𝔥 s _).1 (v3 ▸ (n2Impl v).1 v1)
  obtain ⟨T, v6, hCardEqCardFin⟩ := (h2 _ hs.1 _ w1Impl.1).1 gLePow
  refine (submoduleSubmoduleIdentity_2 traceMemSpan l1 subIsSymm i d z1Impl).2.1.le ⟨_, z2Impl.ge ⟨⟨w1Impl.1, ?_⟩, subgroupInProof_2 _ isDedekindDomainHeightOneSpectrum⟩, w2Impl⟩
  simpa [lieInProof_2] using sub_mem (a3 _ (OptimalSubvarieties.yMemSubmoduleSubmodule _ hs.1) T v6.1 hCardEqCardFin).2 (OptimalSubvarieties.integralBoundBound_2 le_sup_right v6.2)
end

open PureShimura MixedShimura.L SubmoduleFinAttributeCandData MvPolynomial
open SiegelModularVarieties (IdealIndRenameBindData)
open OptimalSubvarieties (baseVarInProof mvPolynomialIdentity_2)
open OptimalSubvarieties.N (mvPolynomialIdentity_25)
open SiegelOptimalBounds (SubfieldWittVectorCondition MvPolynomialEvalCondition_5)
theorem evalIff_73 {α κ α' κ' : Type} {u : α' → MvPolynomial α ℂ} {w : κ' → MvPolynomial κ ℂ} {n k : ℕ} (hu : ∀ i, (u i).IsHomogeneous n)
    (hw : ∀ j, (w j).IsHomogeneous 1) {P : MvPolynomial (α' × κ') ℂ} (hP : P.IsHomogeneous k) : ∃ f : α × κ → MvPolynomial (α × κ) ℂ,
      (∀ c, (f c).IsHomogeneous ((n + 1) * k)) ∧ ∀ x y x' y', x ≠ 0 → y ≠ 0 → IdealIndRenameBindData (fun i => eval x (u i)) x' → IdealIndRenameBindData (fun j => eval y (w j)) y' →
        ((∀ c, eval (fun i => x i.1 * y i.2) (f c) = 0) ↔ eval (fun i => x' i.1 * y' i.2) P = 0) := by
  refine ⟨fun c => aeval (fun i => rename (·, c.2) (u i.1) * rename (Prod.mk c.1) (w i.2)) P,
    fun c => hP.aeval _ fun i => (hu _).rename_isHomogeneous.mul (hw _).rename_isHomogeneous, ?_⟩
  rintro x y _ _ x0 y0Impl ⟨s, s0, rfl⟩ ⟨t, t0, rfl⟩
  have e1 : ∀ c : α × κ, eval (fun i : α × κ => x i.1 * y i.2) (aeval (fun i => rename (·, c.2) (u i.1) * rename (Prod.mk c.1) (w i.2)) P) =
      (y c.2 ^ n * x c.1) ^ k * eval (fun i : α' × κ' => eval x (u i.1) * eval y (w i.2)) P := fun c => by
    rw [← mvPolynomialIdentity_2 hP]
    refine (eval₂Hom_bind₁ _ _ _ _).trans (congrArg (eval · P) (funext fun i => ?_))
    change eval (fun i : α × κ => x i.1 * y i.2) _ = _
    rw [map_mul, eval_rename, eval_rename, show (fun i : α × κ => x i.1 * y i.2) ∘ (·, c.2) = y c.2 • x from funext fun _ => mul_comm _ _,
      show (fun i : α × κ => x i.1 * y i.2) ∘ Prod.mk c.1 = x c.1 • y from rfl, mvPolynomialIdentity_2 (hu _), mvPolynomialIdentity_2 (hw _), Pi.smul_apply, smul_eq_mul]
    ring
  have e2 : eval (fun i : α' × κ' => (s • fun i => eval x (u i)) i.1 * (t • fun j => eval y (w j)) i.2) P =
      (s * t) ^ k * eval (fun i : α' × κ' => eval x (u i.1) * eval y (w i.2)) P := by
    rw [← mvPolynomialIdentity_2 hP]
    exact congrArg (eval · P) (funext fun i => mul_mul_mul_comm s (eval x (u i.1)) t (eval y (w i.2)))
  obtain ⟨⟨i, xiImpl⟩, j, yj⟩ := And.intro (Function.ne_iff.1 x0) (Function.ne_iff.1 y0Impl)
  rw [e2]
  simp only [e1]
  exact ⟨fun h => by rw [(mul_eq_zero.1 (h (i, j))).resolve_left (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ yj) xiImpl)), mul_zero],
    fun h c => by rw [(mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (mul_ne_zero s0 t0)), mul_zero]⟩
variable {g r M : ℕ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r}
theorem mvPolynomialMemEval (Y : OptimalSubvarieties.B.RealDepData) (hM : 0 < M) (h2 : 2 ∣ M) (D : OptimalSubvarieties.distLeAdd g r M 𝔲) {n : ℕ} (d : ∀ i, (D.α i).degree = n) {γ : SiegelModularVarieties.submoduleAddSubmonoid (g + r)}
    (h : baseVarInProof γ) : ∃ u : Fin D.n → MvPolynomial (OptimalSubvarieties.elimAddCases g r M) ℂ, (∀ i, (u i).IsHomogeneous n) ∧
      ∀ T ∈ OptimalSubvarieties.detEqUniv g r, IdealIndRenameBindData (fun i => eval (OptimalSubvarieties.co M T) (u i)) (D.θ (SiegelModularVarieties.arithmeticActionImpl γ.1 T)) := by
  obtain ⟨π, m, H⟩ := Y.arithmeticActionDistinct_3 hM h2 h
  refine ⟨fun i => aeval (fun k => C (SiegelModularVarieties.ex (m (k.1, π.symm k.2) / (4 * M))) * X (k.1, π.symm k.2)) (monomial (D.α i) (1 : ℂ)),
    fun i => by simpa only [one_mul] using (isHomogeneous_monomial (1 : ℂ) (d i)).aeval _ fun k => isHomogeneous_C_mul_X _ _, fun T hT => ?_⟩
  obtain ⟨s, s0, e⟩ := H T hT
  refine ⟨s ^ n, pow_ne_zero _ s0, funext fun i => ?_⟩
  have e' : OptimalSubvarieties.co M (SiegelModularVarieties.arithmeticActionImpl γ.1 T) = s • fun k => eval (OptimalSubvarieties.co M T) (C (SiegelModularVarieties.ex (m (k.1, π.symm k.2) / (4 * M))) * X (k.1, π.symm k.2)) :=
    funext fun k => by
      have := e (k.1, π.symm k.2)
      simp only [Equiv.apply_symm_apply] at this
      refine this.trans ?_
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, eval_C, eval_X, mul_assoc]
  rw [← OptimalSubvarieties.hFMembershipIdentity.inrIdentity_2, e']
  exact (mvPolynomialIdentity_2 (isHomogeneous_monomial (1 : ℂ) (d i)) _ _).trans (congrArg (s ^ n * ·) (eval₂Hom_bind₁ _ _ _ _).symm)
theorem mvPolynomialMemEval_2 (cn : AutomorphicForms.BasisAevalIdentityCondition) (subringInProof_501 : AutomorphicForms.SubalgebraCastGtCondition) {D : Dt} {k m : ℕ} {θ : MatrixMvPolynomialCondition D.n ℝ → Fin m → ℂ} (bs : GaloisActionOnPoints.BsImpl M k θ) {δ : memPts D.n}
    (h : PureShimura.ArithmeticActionCondition_2 D.L D.y₀ δ) : ∃ w : Fin m → MvPolynomial (Fin m) ℂ, (∀ j, (w j).IsHomogeneous 1) ∧
      ∀ y ∈ D.X, IdealIndRenameBindData (fun j => eval (θ y) (w j)) (θ (arithmeticAction δ y)) := by
  choose w w1Impl w2Impl using fun j => bs.2.2.2.2 1 (AutomorphicForms.idealInProof D δ k (θ · j)) (by rw [mul_one]; exact ((subringInProof_501 D).2.2 δ k _ h).2.1 M (bs.2.2.1 j))
  refine ⟨w, w1Impl, fun y m => ⟨_, pow_ne_zero k (AutomorphicForms.P.valuationSubringValuation cn h m).1, funext fun j => ?_⟩⟩
  rw [Pi.smul_apply, smul_eq_mul, ← w2Impl j y m, AutomorphicForms.idealInProof, mul_div_cancel₀ _ (pow_ne_zero k (AutomorphicForms.P.valuationSubringValuation cn h m).1)]
theorem mvPolynomialIffArithmeticAction (a : SubmoduleFrameSubalgebraEmbGraphData) (x₀ : LieCanonicalHeightsAddBoundGraphData) (traceMemSpan : BaseVarSubMembershipCondition) (l1 : LieMinpolyIdentityCondition) (subringInProof_501 : AutomorphicForms.SubalgebraCastGtCondition) (hM : 0 < M) (h2 : 2 ∣ M) {𝒯} (submoduleInProof_8 : OptimalSubvarieties.OffMonoBaseVarTData g r M 𝒯)
    (D : OptimalSubvarieties.distLeAdd g r M 𝔲) {k₀ m R d : ℕ} {θ : MatrixMvPolynomialCondition B.D.n ℝ → Fin m → ℂ} (bs : GaloisActionOnPoints.BsImpl M k₀ θ) (d1 : ∀ i, (D.α i).degree ≤ R) {V}
    (hV : MvPolynomialEvalCondition_5 (B.X r) (intermediateFieldIdentity D.θ θ) Set.univ R V) (d2 : 4 * M ≤ d) (d3 : (R + 1) * R ≤ d) (γ) (i : baseVarInProof γ) (δ) (j : δ ∈ B.D.subMembership 3)
    (Z : OptimalSubvarieties.mvPowerSeries_2 g r M 𝔲) (mulLePow : ∀ i, (Z.β' i).degree = 4 * M) : ∃ (β : Type) (f : β → MvPolynomial (OptimalSubvarieties.elimAddCases g r M × Fin m) ℂ),
      (∀ k, SubfieldWittVectorCondition Set.univ d (f k)) ∧ ∀ z ∈ B.X r, (∀ k, eval (intermediateFieldIdentity (OptimalSubvarieties.co M) θ z) (f k) = 0) ↔ z ∈ valuationStrictBound γ δ '' V ∧ z.1 ∈ Z.Z := by
  obtain ⟨𝒢, h1, rfl⟩ := hV
  obtain ⟨n, n1, n2Impl⟩ : ∃ n ≤ R, ∀ i, (D.α i).degree = n := by
    rcases isEmpty_or_nonempty (Fin D.n) with _ | ⟨⟨i⟩⟩
    exacts [⟨0, R.zero_le, isEmptyElim⟩, ⟨_, d1 i, fun j => (D.hom j i).1⟩]
  choose k k1Impl k2Impl using fun P : 𝒢 => (h1 P.1 P.2).1
  obtain ⟨u, u1, primrecGtUnpair⟩ := mvPolynomialMemEval (OptimalSubvarieties.hFMembershipIdentity.basicInProof a.G a.l a.b) hM h2 D n2Impl (OptimalSubvarieties.baseVarInProof_3 a.l i)
  obtain ⟨w, w1Impl, w2Impl⟩ := mvPolynomialMemEval_2 x₀.cone subringInProof_501 bs (((x₀.lv B.D 3).1 _).1 (inv_mem j)).1
  choose f f1 f2 using fun P : 𝒢 => evalIff_73 u1 w1Impl (k2Impl P)
  have maxInProof := fun n => (isHomogeneous_monomial (1 : ℂ) (Z.deg n)).sub (isHomogeneous_monomial 1 rfl)
  refine ⟨_, Sum.elim (fun c : 𝒢 × _ => f c.1 c.2) fun c : _ × Fin m => rename (·, c.2) (monomial (Z.β c.1) 1 - monomial (Z.β' c.1) 1),
    ?_, fun z h => ?_⟩
  · rintro (c | c)
    exacts [⟨⟨_, (Nat.mul_le_mul (Nat.succ_le_succ n1) (k1Impl c.1)).trans d3, f1 _ _⟩, fun _ => trivial⟩,
      ⟨⟨_, (mulLePow c.1).trans_le d2, (maxInProof c.1).rename_isHomogeneous⟩, fun _ => trivial⟩]
  obtain ⟨finiteSet, hb, -⟩ := bs.1
  have e := subringEqNorm a (OptimalSubvarieties.baseVarInProof_3 a.l i) δ⁻¹ h
  rw [inv_inv, inv_inv] at e
  have f3Impl : ∀ P, (∀ c, eval (intermediateFieldIdentity (OptimalSubvarieties.co M) θ z) (f P c) = 0) ↔ eval (intermediateFieldIdentity D.θ θ (valuationStrictBound γ⁻¹ δ⁻¹ z)) P.1 = 0 := fun P => f2 P _ _ _ _
    (let ⟨_, v⟩ := (submoduleInProof_8.off _ h.1).2 none; Function.ne_iff.2 ⟨_, v⟩) (hb.model.ne _ h.2) (primrecGtUnpair _ h.1) (w2Impl _ h.2)
  have ofRealInv : ∀ j, intermediateFieldIdentity (OptimalSubvarieties.co M) θ z ∘ (·, j) = θ z.2 j • OptimalSubvarieties.co M z.1 := fun j => funext fun _ => mul_comm _ _
  obtain ⟨j₀, hRLeY⟩ := Function.ne_iff.1 (hb.model.ne _ h.2)
  refine Sum.forall.trans (and_congr (Prod.forall.trans ((forall_congr' f3Impl).trans ⟨fun v => ⟨_, ⟨(submoduleSubmoduleIdentity_2 traceMemSpan l1 D.symm (OptimalSubvarieties.baseVarInProof_3 a.l i)
    (inv_mem j) h).1, fun P c => v ⟨P, c⟩⟩, e⟩, ?_⟩)) ⟨fun v => ⟨h.1, funext fun n => ?_⟩, fun v c => ?_⟩)
  · rintro ⟨z', v, rfl⟩ P
    rw [subringEqNorm a i δ v.1]
    exact v.2 P.1 P.2
  · have := v (n, j₀)
    rw [Sum.elim_inr, eval_rename, ofRealInv, mvPolynomialIdentity_2 (maxInProof _), map_sub, ← mvPolynomialIdentity_25, ← mvPolynomialIdentity_25] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hRLeY))
  · rw [Sum.elim_inr, eval_rename, ofRealInv, mvPolynomialIdentity_2 (maxInProof _), map_sub, ← mvPolynomialIdentity_25, ← mvPolynomialIdentity_25, v.2, sub_self, mul_zero]
end MixedShimura.J
