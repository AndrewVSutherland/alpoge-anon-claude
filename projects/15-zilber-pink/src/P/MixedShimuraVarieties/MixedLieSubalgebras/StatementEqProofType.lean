import P.MixedShimuraVarieties.MixedLieSubalgebras.AutAddCases
import P.MixedShimuraVarieties.MixedLieSubalgebras.AddIffSubmoduleSubmodule
import P.PureShimuraVarieties.HermitianSymmetricDomains.ScalarColumnImage

set_option autoImplicit false
noncomputable section
namespace MixedShimura.J
open PureShimura PureShimura.L MixedShimura.L SubmoduleFinAttributeCandData Matrix Polynomial
open PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition (elimBound_2 toFunElimBound evalEqZero arithmeticActionEqElimBound subMembershipIff_2 uEqElimBound elimBoundIff_2 elimBoundIdentity_8 elimBoundIdentity_9 elimBoundIff)
open PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition (isPullbackSpec mono adjoinEqTop)
open OptimalSubvarieties (boundedDegreeMembership detNeAlgebraMap baseVarInProof)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {E E₂ : Dt} {e : Fin E.n ⊕ Fin E.n ≃ Fin E₂.n} (q : AdelicGaloisAction.SubgroupZModCondition_2 e)
include q
theorem subIffSubmodule {U : CoeffConstantZeroCondition E.n} (s : E.Sub U) {X : ℕ} (h : AdelicGaloisAction.SubmoduleSpanCondition U X) (h' : AdelicGaloisAction.SubmoduleSpanCondition (AdelicGaloisAction.matrixInProof_96 E U U) X) : ∃ G, E₂.Sub G ∧ AdelicGaloisAction.SubmoduleSpanCondition G X ∧
    ∀ a b, elimBound_2 e a b ∈ submoduleInProof_2 G ↔ (∀ x ∈ U, ad E.L ℝ b *ᵥ isAdicCompleteIdeal x ∈ submoduleInProof_2 U) ∧ a - b ∈ submoduleInProof_2 U := by
  let G := bkImpl (e ∘ .inr) (idealEqLog E U U) ⊓ U.comap (LinearMap.funLeft ℚ ℚ (e ∘ .inl) - LinearMap.funLeft ℚ ℚ (e ∘ .inr))
  have m : ∀ a b, elimBound_2 e a b ∈ G ↔ b ∈ idealEqLog E U U ∧ a - b ∈ U := fun a b => by
    show AdelicGaloisAction.degreeOfEqMinpoly e a b ∘ (e ∘ .inr) ∈ idealEqLog E U U ∧ AdelicGaloisAction.degreeOfEqMinpoly e a b ∘ (e ∘ .inl) - AdelicGaloisAction.degreeOfEqMinpoly e a b ∘ (e ∘ .inr) ∈ U ↔ _
    rw [inlEqA, inrEqB]
  have t : AdelicGaloisAction.matrixInProof_96 E U U = idealEqLog E U U := Submodule.ext fun a => by
    simp only [AdelicGaloisAction.matrixInProof_96, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
    exact forall₂_congr fun x _ => by rw [mulVecDotProductEq, neg_mem_iff]
  rw [t] at h'
  refine ⟨G, fun a u b v => ?_, fun z u => ?_, fun a b => ?_⟩
  · obtain ⟨⟨a, a', rfl⟩, b, b', rfl⟩ := And.intro (uEqElimBound e a) (uEqElimBound e b)
    rw [m] at u v
    rw [AdelicGaloisAction.RangeIsAlgClosedCondition.elimBoundIdentity_2 q, m]
    refine ⟨subInProof_122 le_rfl _ u.1 _ v.1, ?_⟩
    convert add_mem (s _ u.2 _ v.2) (sub_mem (u.1 _ v.2) (v.1 _ u.2)) using 1
    rw [mulVecDotProductEq b']
    simp only [subIdentity, sub_mulVec, mulVec_sub]; abel
  · obtain ⟨a, b, rfl⟩ := uEqElimBound e z
    rw [m] at u
    rw [show elimBound_2 e a b = elimBound_2 e (a - b) 0 + elimBound_2 e b b by rw [elimBoundIdentity_8, sub_add_cancel, zero_add]]
    let W := Submodule.span ℚ {x ∈ G | ∃ a, x = zeroLocusGt a ∧ ∀ i, |a i| ≤ X}
    exact W.add_mem (adjoinEqTop (W := W.comap (toFunElimBound ℚ e ∘ₗ LinearMap.inl ℚ _ _)) h (fun c k o => Submodule.subset_span
        ⟨(m _ _).2 ⟨zero_mem _, by simpa using k⟩, elimBound_2 e c 0, by rw [elimBoundIdentity_9]; rfl, N.elimBound_6 (P := (|·| ≤ (X : ℤ))) o (by simp)⟩) u.2)
      (adjoinEqTop (W := W.comap (toFunElimBound ℚ e ∘ₗ LinearMap.id.prod LinearMap.id)) h' (fun c k o => Submodule.subset_span
        ⟨(m _ _).2 ⟨k, by simp⟩, elimBound_2 e c c, by rw [elimBoundIdentity_9]; rfl, N.elimBound_6 (P := (|·| ≤ (X : ℤ))) o o⟩) u.1)
  · rw [← submoduleIff_29]
    simp only [toRMemSubmodule, ← forall_and]
    refine forall_congr' fun φ => ?_
    rw [show φ ∘ elimBound_2 e a b = elimBound_2 e (φ ∘ a) (φ ∘ b) from letIToAlgebraGt φ, m, show φ ∘ (a - b) = φ ∘ a - φ ∘ b from funext fun i => φ.map_sub _ _]
theorem wMemSubmoduleSubmodule (x : LieCanonicalHeightsAddBoundGraphData) (smImpl : AdelicGaloisAction.MatrixCondition_3) : ∃ c : ℕ, ∀ (N : ℕ) y y', mulIdentity E N y y' → ∃ G, E₂.IntegralIdentityLogCondition G (elimBound_2 e y' y) ∧ (∃ N' ≤ (N + 2) ^ c, E₂.MatrixSubmoduleCondition G N') ∧
    ∀ w, E₂.IntegralIdentityLogCondition G (elimBound_2 e y' w) → w ∈ E.submoduleSubmodule (E.subDep y) y := by
  obtain ⟨c, PP, hc, R⟩ := x.red E
  obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro (smImpl E) (smImpl E₂)
  choose C1 h1 using fun P : memPts E.n => AdelicGaloisAction.LeAddOneMapMonoTheory.powBoundInProof_36 x.powBoundInProof_36 P hc
  obtain ⟨k, hk⟩ := isPullbackSpec (((C (PP.sup C1) * .X ^ 2 + 2) ^ a + C (PP.sup C1) * .X ^ 2 + 2) ^ b)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, ?_⟩
  rintro N y _ ⟨U, n, ⟨o, -⟩, hm, d, nN, η, hη, v, m, rfl⟩
  obtain ⟨γ, hγ, P, hP, r⟩ := R y o.1
  have g := (((x.lv E 3).1 γ).1 hγ).1
  obtain ⟨o', t, -⟩ := TorCondition.algebraicIndependentEqZero x.lv x.mulVecLinArithmeticAction g o
  have l := Finset.le_sup (f := C1) hP
  have s1 := mono (Y := PP.sup C1 * N ^ 2) (h1 P _ _ n r o' (TorCondition.mulVecLinInProof g d)).1 (by gcongr; exact_mod_cast nN)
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
end
variable {g r M : ℕ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} {p z : B.P r} (a : SubmoduleFrameSubalgebraEmbGraphData) (l1 : LieMinpolyIdentityCondition) (subIsSymm : OptimalSubvarieties.ThetaGaloisOrbits.IsSymmSubCondition 𝔲)
theorem rangePolynomialIdentityLe {l : B.L r} {N N' : ℕ} (h : TotalDegreeCondition l N) (u : N ≤ N') : TotalDegreeCondition l N' := ⟨OptimalSubvarieties.prodLeDegree h.1 u, h.2.imp fun _ v => ⟨v.1.trans u, v.2⟩⟩
def SubmoduleSubmoduleLieCondition_3 {B₂ : SubmoduleFinAttributeCandData (g + g)} (e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n) (𝔲 : OptimalSubvarieties.Sub r) (s : B.P r) (N : ℕ) (p : B.P r) : Prop :=
  ∃ l, IntegralIdentityLogCondition l (jjImpl e s p) ∧ TotalDegreeCondition l N ∧ ∀ z ∈ B.X r, IntegralIdentityLogCondition l (jjImpl e s z) → z ∈ submoduleSubmodule (lieInProof_2 𝔲 p) p
include a l1 subIsSymm
theorem statement_eq_proof_type (h : p ∈ B.X r) (u : z ∈ submoduleSubmodule (lieInProof_2 𝔲 p) p) (m : minpolyIdentity (lieInProof_2 𝔲 p) p ≤ minpolyIdentity (lieInProof_2 𝔲 z) z) : submoduleSubmodule (lieInProof_2 𝔲 p) p = submoduleSubmodule (lieInProof_2 𝔲 z) z := by
  have L := (l1 g r B).2
  obtain ⟨n, k⟩ := (L _ p).1 ((l1 g r B).1 𝔲 subIsSymm p h).1
  obtain ⟨n1, n2Impl, toNNRealSubmodule, -⟩ := ((L _ p).2 n).2.2.1 z u
  have le := lieLeL (𝔲 := 𝔲) a ((k z).1 u) le_sup_right
  rw [← n2Impl]
  exact ((((L _ z).2 n1).2.2.2 _ ((L _ z).1 ((l1 g r B).1 𝔲 subIsSymm z (((L _ p).2 n).2.1 u)).1).1).2.2.2.2
    (by rwa [inf_eq_right.2 le, toNNRealSubmodule])).antisymm (submoduleSubmoduleInclusion_6 le)
theorem subfieldInProof_23 (h : p ∈ B.X r) (u : z ∈ submoduleSubmodule (detNeAlgebraMap g 𝔲, ⊥) p) : z ∈ B.X r ∧ submoduleSubmodule (lieInProof_2 𝔲 z) z = submoduleSubmodule (lieInProof_2 𝔲 p) p ∧
    minpolyIdentity (lieInProof_2 𝔲 z) z = minpolyIdentity (lieInProof_2 𝔲 p) p := by
  have L := (l1 g r B).2
  have k : ∀ p ∈ B.X r, ∀ z ∈ submoduleSubmodule (detNeAlgebraMap g 𝔲, ⊥) p, z ∈ submoduleSubmodule (lieInProof_2 𝔲 p) p ∧ lieInProof_2 𝔲 z ≤ lieInProof_2 𝔲 p := fun p h z u =>
    (and_iff_left_of_imp fun v => lieLeL a ((((L _ p).1 ((l1 g r B).1 𝔲 subIsSymm p h).1).2 z).1 v) le_sup_right).2
      (submoduleSubmoduleInclusion_6 ⟨le_sup_right, bot_le⟩ u)
  obtain ⟨n1, n2Impl, toNNRealSubmodule, -⟩ := (L _ p).2 ((l1 g r B).1 𝔲 subIsSymm p h).2.1
  rw [(k p h z u).2.antisymm (k z (n2Impl u) p ((toNNRealSubmodule z u).2.1.ge n1)).2]
  obtain ⟨-, powBoundInProof_3, addLePow, -⟩ := ((L _ p).2 ((L _ p).1 ((l1 g r B).1 𝔲 subIsSymm p h).1).1).2.2.1 z (k p h z u).1
  exact ⟨n2Impl u, powBoundInProof_3, addLePow⟩
theorem mulLePow_8 (x : LieCanonicalHeightsAddBoundGraphData) (y : SubgroupZModSpanIdentityDerivation) (traceMemSpan : BaseVarSubMembershipCondition) (two : MeasurableSpaceMeasureCondition) {B₂ : SubmoduleFinAttributeCandData (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : AdelicGaloisAction.SubgroupZModCondition_2 e) :
    ∃ c : ℕ, ∀ (N : ℕ), ∀ s ∈ B.X r, ∀ p ∈ B.X r, OptimalSubvarieties.ThetaGaloisOrbits.LieTCondition 𝔲 N s.1 p.1 → mulIdentity B.E N (B.filterInProof_4 p) (B.filterInProof_4 s) → ∀ z ∈ submoduleSubmodule (detNeAlgebraMap g 𝔲, ⊥) p,
      ∀ γ₁ γ, baseVarInProof γ₁ → baseVarInProof γ → ∀ δ₁ ∈ B.D.subMembership 3, ∀ δ ∈ B.D.subMembership 3, SubmoduleSubmoduleLieCondition_3 e 𝔲 (valuationStrictBound γ₁ δ₁ s) ((N + 2) ^ c) (valuationStrictBound γ δ z) := by
  obtain ⟨E₂, e₂, q₂⟩ := y.pd B.E B.E
  obtain ⟨c, hc⟩ := wMemSubmoduleSubmodule q₂ x y.smImpl
  obtain ⟨-, c', mapDomainEqDegree⟩ := two g r B B B₂ e E₂ e₂ q q₂
  obtain ⟨N₀, auImpl⟩ := OptimalSubvarieties.N.addIffSubmoduleSubmodule_2 (g := g) a.G a.l subIsSymm g r
  obtain ⟨k, hk⟩ := isPullbackSpec (((.X + 2) ^ c + 2) ^ c' + (.X + C N₀))
  simp only [eval_add, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, ?_⟩
  rintro N s hs p hp ⟨𝔮, n, nN, a1, a2, a3⟩ nb z hz γ₁ γ i₁ i δ₁ d₁ δ d
  obtain ⟨G, g1, ⟨n', g2, continuousLinearMapInProof⟩, subgroupInProof_2⟩ := hc N _ _ nb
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
end MixedShimura.J
