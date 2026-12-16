import P.PureShimuraBounds.AlgebraicPointConditions.ValuationStrictBound
import P.PureShimuraBounds.ModelsAndOptimalHeights.RelIndexInjectiveOfSubsingleton

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds.RelIndexSepTheory.OfNatLeRelIndexTheory
open PureShimura PureShimuraBounds.K PureShimuraBounds.U.polynomialInProof_3 NeIffEvalMvPolynomialTheory SepSmulRightInjectiveTheory U.idealMvPowerSeries MvPolynomial
attribute [local irreducible] A

theorem psImpl {σ : Type} {P : MvPolynomial σ ℂ} {x y : ℕ} (p : matrixInProof_9 x P) (l : x ≤ y) : matrixInProof_9 y P := ⟨p.1.trans l, fun i => impOfNatLe_2 (p.2 i) l⟩
section
variable {D : Dt} {M k r j N m c : ℕ} {θ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {𝒯 : Finset (Finset (Fin r))} {Γ : Subgroup (memPts D.n)}
theorem mvPolynomialInProof_774 (g2 : ContainsSpecialLinearCardCondition_35) (factorialBound_4 : NumberFieldGeneralPositionCondition) (algebraMapEqSingle : BijectiveFderivCondition) {F : ℕ → ℕ} (g : submoduleCompletion F) {R : ℕ} (b : ContainsSpecialLinearImpl R) {ι : Type} {_ : Fintype ι} {Z : MatrixMvPolynomialCondition D.n ℝ → ι → ℂ}
    {η : MatrixMvPolynomialCondition D.n ℝ → Fin m → ℂ} {r' l n : ℕ} {carrierInProof : Fin r' → FrameMatrix D.L D.y₀ → ℂ} {θ' : Fin n → FrameMatrix D.L D.y₀ → ℂ} {carrierInProof_13 a ζ ζ₁}
    (d1 : ElimCardValuationSubringCondition ((monoMvPolynomial g b).mvPolynomialInProof_3 20) (MatrixCardCondition D.X η Z)) (ch : MatrixIsOpenConvexIsConnectedData D η carrierInProof carrierInProof_13 1 l a) (i2Impl : IsAlgebraicInlIdentityCondition D.X η fun y => matrixInProof_44 a (η y)) (i3Impl : IsAlgebraicInlIdentityCondition D.X Z carrierInProof_13) (x : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D)
    (li : AnalyticOnNhd ℂ (fun v => η (x.pt v)) x.Ω ∧ topIdentity_9 x.Ω (fun v => η (x.pt v)) ∧ AnalyticOnNhdDifferentiableOn x.Ω fun v => η (x.pt v))
    (d2 : ElimCardValuationSubringCondition ((monoMvPolynomial g b).mvPolynomialInProof_3 20) (· ∈ addSubgroupLam D.X fun y => matrixInProof_44 a (η y))) (n1 : m ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 20) (n2Impl : Fintype.card ι ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 20)
    (toNNRealSubmodule : l ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 20) (mG : ProjectiveModel D.L D.y₀ carrierInProof Γ ((monoMvPolynomial g b).mvPolynomialInProof_3 20) ζ) (f : Fin n ≃ ι) (ofNatCond_2 : ProjectiveModel D.L D.y₀ θ' (D.subMembership M) ((monoMvPolynomial g b).mvPolynomialInProof_3 20) ζ₁)
    (dvdRflAlg : ∀ y ∈ D.X, cone D.L D.y₀ θ' {y} = addSubgroupLam {y} fun x => Z x ∘ f) : KeepKeepData D.L D.y₀ carrierInProof Γ M ((monoMvPolynomial g b).mvPolynomialInProof_3 40) := by
  have e1 : A 1 ((monoMvPolynomial g b).mvPolynomialInProof_3 20) ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 25 := (specialisesElim g b 20 1 le_rfl).trans (monoMvPolynomial g b).up
  have e2 : A 90 ((monoMvPolynomial g b).mvPolynomialInProof_3 25) ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 35 := (specialisesElim g b 25 10 le_rfl).trans (monoMvPolynomial g b).up
  have e3Impl : A 9 ((monoMvPolynomial g b).mvPolynomialInProof_3 35) ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 36 := (specialisesElim g b 35 1 le_rfl).trans (monoMvPolynomial g b).up
  have e4 : A 20 ((monoMvPolynomial g b).mvPolynomialInProof_3 36) ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 39 := (specialisesElim g b 36 3 le_rfl).trans (monoMvPolynomial g b).up
  have e5 : A 9 ((monoMvPolynomial g b).mvPolynomialInProof_3 39) ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 40 := (specialisesElim g b 39 1 le_rfl).trans (monoMvPolynomial g b).up
  have : mulIdentity (monoMvPolynomial g b) m 20 := ⟨n1⟩
  have : mulIdentity (monoMvPolynomial g b) (Fintype.card ι) 20 := ⟨n2Impl⟩
  have : mulIdentity (monoMvPolynomial g b) l 20 := ⟨toNNRealSubmodule⟩
  have : mulIdentity (monoMvPolynomial g b) r' 20 := ⟨mG.card⟩
  obtain ⟨a', x1, x2Impl⟩ := mvPolynomialMemMatrix_2 x li.1 li.2.1 li.2.2 ch.hom.1 ch.hom.2 i2Impl ((monoMvPolynomial g b).factorialBoundIdentity 25) (subgroupEquivEval _ _ _) (subgroupEquivEval _ _ _) (subgroupEquivEval _ _ _)
    (P.eqvAddSubmonoid (continuousLinearMapProj ((monoMvPolynomial g b).factorialBoundIdentity 20) (subgroupEquivEval _ _ _) n2Impl d1) e1) (P.eqvAddSubmonoid d2 (monoMvPolynomial g b).up)
  have d3 := factorialBound_4 _ ι (Fin r') D.X Z carrierInProof_13 _ ((monoMvPolynomial g b).factorialBoundIdentity 36) (subgroupEquivEval _ _ _) (P.eqvAddSubmonoid (g2 D (Fin m) ι r' η carrierInProof carrierInProof_13 1 l a' Z _ ⟨ch.cone,
    ⟨one_pos, fun m => (x1 m).1⟩, fun y u => G.mulNeZeroSmulSmul (ch.par y u) (x2Impl y u), ch.inv⟩ ((monoMvPolynomial g b).factorialBoundIdentity 35) (subgroupEquivEval _ _ _) (fun m => psImpl (x1 m).2 e2)
    (P.eqvAddSubmonoid d1 (monoMvPolynomial g b).up)) e3Impl) i3Impl
  obtain ⟨ξ, z1Impl, z2Impl⟩ := algebraMapEqSingle _ ((monoMvPolynomial g b).factorialBoundIdentity 39)
  refine ⟨n, θ', ξ, {P | (∀ i, matrixInProof_9 ((monoMvPolynomial g b).mvPolynomialInProof_3 39) (P i)) ∧ ∀ y ∈ D.X, ∀ t : ℂ, t ≠ 0 → ∃ t' : ℂ, matrixInProof_44 P (t • carrierInProof_13 y) = t' • (Z y ∘ f)},
    mvPolynomialCastLe (z2Impl _ _ _ _ _ _ _ (mvPolynomialCastLe mG (monoMvPolynomial g b).up)) e5, subMembershipIffModel.1 (mvPolynomialCastLe (z2Impl _ _ _ _ _ _ _ (mvPolynomialCastLe ofNatCond_2 (monoMvPolynomial g b).up)) e5),
    fun P h i => ⟨psImpl (h.1 i) (monoMvPolynomial g b).up, fun d => z1Impl _ ((h.1 i).2 d)⟩, fun y u x v => ?_⟩
  obtain ⟨z, rfl : z = y, t, t0, rfl⟩ := (ch.cone y u).le v
  obtain ⟨P, p1, p2, p3Impl⟩ := d3 _ ⟨z, u, t, t0, rfl⟩
  exact ⟨fun P h => (h.2 z u t t0).elim fun t' e => (eq_or_ne t' 0).imp (fun o => by rw [e, o, zero_smul]) fun o => (dvdRflAlg z u).ge ⟨z, rfl, t', o, e⟩,
    P ∘ f, ⟨fun i => psImpl (p1 _) e4, fun y u t o => by
      obtain ⟨t', e⟩ := p3Impl y u t o
      exact ⟨t', funext fun i => congrFun e (f i)⟩⟩,
    fun h => p2 (funext (f.surjective.forall.2 fun i => congrFun h i))⟩
variable (M0 : 0 < M) (M3Impl : 3 ∣ M) (B : D.Base M θ 𝒯) (wt : mvPolynomialInProof_2.submoduleInProof_3 D M θ k)
include M0 M3Impl B wt
theorem subMembershipBound (coeffIffRange : mvPolynomialInProof_154) (re : IsOfFinAddOrderLinearIndependent) (minpolyIdentity : ContainsSpecialLinearSubMembership) (one : ∀ T ∈ 𝒯, T.card = 1) (le : D.subMembership M ≤ D.subMembership 1) (z : ContainsSpecialLinearImpl c) (l : r + 1 + 0 ≤ c) (l' : k ≤ c)
    (valueEqZero_14 : ElimCardValuationSubringCondition c (· ∈ addSubgroupLam D.X θ)) : ∃ (n : ℕ) (f : Fin n ≃ {p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin 0)) (θ' : Fin n → FrameMatrix D.L D.y₀ → ℂ) (ζ : ℂ),
      ProjectiveModel D.L D.y₀ θ' (D.subMembership M) (A 20 (A 1 c)) ζ ∧ ∀ y ∈ D.X, cone D.L D.y₀ θ' {y} = addSubgroupLam {y} fun x => toSubmoduleInProof 𝒯 1 (θ x) Fin.elim0 ∘ f := by
  obtain ⟨c2, p2, powBoundInProof⟩ := SepSmulRightInjectiveTheory.OfNatLeRelIndexTheory.triv (D := D) (M := M) (k := k) (j := 1) (θ := θ) z
  have toAffinePoint : 65536 ≤ A 1 c := Nat.le_trans z (SepSmulRightInjectiveTheory.OfNatLeRelIndexTheory.submoduleSubfield_3 c)
  obtain ⟨ζ, minpolyIdentity⟩ := minpolyIdentity (A 1 c) toAffinePoint
  obtain ⟨n, l₂, ⟨e⟩⟩ := SepSmulRightInjectiveTheory.OfNatLeRelIndexTheory.addBound_254 (𝒯 := 𝒯) (j := 1) (m := 0) z l l'
  obtain ⟨θ', ofNatCond_2, dvdRflAlg⟩ := @minpolyIdentity D (D.subMembership M) le (k * (1 + 1)) _ (_) (fun y => toSubmoduleInProof 𝒯 1 (θ y) Fin.elim0) n e (Nat.mul_pos wt.1 two_pos) l₂
    (coeffIffRange D M k r θ 𝒯 M0 M3Impl B wt one 1 1 0 (fun _ _ => Fin.elim0) _ 0 _ c one_pos z l valueEqZero_14 p2 c2 powBoundInProof)
    (re D M k r θ 𝒯 M0 M3Impl B wt one 1 1 0 (fun _ _ => Fin.elim0) _ 0 one_pos c2)
  exact ⟨n, e, θ', ζ, ofNatCond_2, dvdRflAlg⟩
theorem evalEqFderiv (jt : SubMembershipContainsSpecialLinear) (sh : SubMembershipRelIndexCondition_2) {F : ℕ → ℕ} {R R' : ℕ} (Q : CanonicalModels.SubgroupSubgroupOfCarrier F D R) (h : R ≤ R') (v : InvariantKernel.MatrixZModCondition D Γ R') (le : Γ ≤ D.subMembership M)
    (i0 : Γ.relIndex (D.subMembership M) ≠ 0) (z : ContainsSpecialLinearImpl c) (l₁ : D.n ≤ c) (l₂ : r ≤ c) (l₃ : k ≤ c) (l₄ : A 1 c ≤ j) :
    ∃ m ≤ F R' * (k * j + 1) ^ W.existsFderivContDiff D, ∃ (u : _ → Fin (Γ.relIndex (D.subMembership M)) → Fin m → ℂ), ∃ o,
      submonoidEnd_2 D M (k * j) u Γ o ∧ MvPolynomialMemEvalIsPrimeData D Γ (k * j) (u · o) :=
  sh D M (k * j) _ Γ le M3Impl i0 (fun n f => Q.dim R' h Γ _ n f v)
    (jt D M k r θ 𝒯 M0 M3Impl B wt Γ le c _ z l₁ l₂ l₃ (l₄.trans (Nat.le_mul_of_pos_left j wt.1)))
theorem mid (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (jt : SubMembershipContainsSpecialLinear) (coeffIffRange : mvPolynomialInProof_154) (re : IsOfFinAddOrderLinearIndependent) (minpolyIdentity : ContainsSpecialLinearSubMembership) (sh : SubMembershipRelIndexCondition_2) (smImpl : SubmoduleSubalgebraCondition_4) (injSubMembership : SubmonoidEndAnalyticOnNhdCondition) (matrixFull : CardSubMembershipCondition_2) (g1 : ContainsSpecialLinearMatrixCondition) (g2 : ContainsSpecialLinearCardCondition_35)
    (factorialBound_4 : NumberFieldGeneralPositionCondition) (algebraMapEqSingle : BijectiveFderivCondition) {F : ℕ → ℕ} (g : submoduleCompletion F) {R : ℕ} (b : ContainsSpecialLinearImpl R) (one : ∀ T ∈ 𝒯, T.card = 1) (le : ∀ a, a ∣ M → D.subMembership M ≤ D.subMembership a)
    (Q : CanonicalModels.SubgroupSubgroupOfCarrier F D ((monoMvPolynomial g b).mvPolynomialInProof_3 1)) (ixImpl : Index D.L D.y₀ Γ R) (l : M ≤ R) (l' : D.n ≤ R) (n1 : r ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 2) (n2Impl : k ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 2)
    (valueEqZero_14 : ElimCardValuationSubringCondition ((monoMvPolynomial g b).mvPolynomialInProof_3 9) (· ∈ addSubgroupLam D.X θ)) {s r' : ℕ} {Θ : Fin r' → FrameMatrix D.L D.y₀ → ℂ} {ζ : ℂ} (hs : s ≤ R)
    (mG : ProjectiveModel D.L D.y₀ Θ (Γ ⊓ D.subMembership M) s ζ) : KeepKeepData D.L D.y₀ Θ (Γ ⊓ D.subMembership M) M ((monoMvPolynomial g b).mvPolynomialInProof_3 40) := by
  have e0 : A 1 ((monoMvPolynomial g b).mvPolynomialInProof_3 2) ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 3 := (specialisesElim g b 2 1 le_rfl).trans (monoMvPolynomial g b).up
  have e1 : A 20 ((monoMvPolynomial g b).mvPolynomialInProof_3 12) ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 15 := (specialisesElim g b 12 3 le_rfl).trans (monoMvPolynomial g b).up
  have e2 : A 9 ((monoMvPolynomial g b).mvPolynomialInProof_3 15) ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 20 := (specialisesElim g b 15 1 le_rfl).trans (monoMvPolynomial g b).up
  have e3Impl : A 1 ((monoMvPolynomial g b).mvPolynomialInProof_3 15) ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 16 := (specialisesElim g b 15 1 le_rfl).trans (monoMvPolynomial g b).up
  have e4 : A 20 (A 1 ((monoMvPolynomial g b).mvPolynomialInProof_3 15)) ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 20 := (specialisesElim g b 16 3 e3Impl).trans (monoMvPolynomial g b).up
  have totalDegreeEqElim : ElimCardValuationSubringCondition ((monoMvPolynomial g b).mvPolynomialInProof_3 15) (· ∈ addSubgroupLam D.X θ) := P.eqvAddSubmonoid valueEqZero_14 (monoMvPolynomial g b).up
  obtain ⟨T, t1, t2⟩ := ixImpl.2
  obtain ⟨i0, i1Impl⟩ := comapDistinct (Λ := D.subMembership M) fun γ u => t2 γ (((PureShimura.L.canonicalHeights D M).1 γ).1 u).1
  rw [← Subgroup.inf_relIndex_right] at i0 i1Impl
  have v := InvariantKernel.J.maxIdentity (D := D) PureShimura.L.canonicalHeights M0
  rw [inf_eq_left.2 (le 3 M3Impl)] at v
  have mu := Subgroup.relIndex_mul_relIndex (Γ ⊓ D.subMembership M) (D.subMembership M) (D.subMembership 3) inf_le_right (le 3 M3Impl)
  obtain ⟨j, argInProof⟩ : ∃ j, j = s.factorial * A 1 ((monoMvPolynomial g b).mvPolynomialInProof_3 2) := ⟨_, rfl⟩
  have ja : A 1 ((monoMvPolynomial g b).mvPolynomialInProof_3 2) ≤ j := (Nat.le_mul_of_pos_left _ s.factorial_pos).trans argInProof.ge
  have j0Impl : 0 < j := (Nat.zero_le _).trans_lt ((SepSmulRightInjectiveTheory.OfNatLeRelIndexTheory.rStrictBound_2 _).trans_le ja)
  have : mulIdentity (monoMvPolynomial g b) s 0 := ⟨hs⟩
  have : mulIdentity (monoMvPolynomial g b) r' 0 := ⟨mG.card.trans hs⟩
  have : mulIdentity (monoMvPolynomial g b) M 0 := ⟨l⟩
  have : mulIdentity (monoMvPolynomial g b) D.n 0 := ⟨l'⟩
  have : mulIdentity (monoMvPolynomial g b) r 2 := ⟨n1⟩
  have : mulIdentity (monoMvPolynomial g b) k 2 := ⟨n2Impl⟩
  have a0 : s.factorial * (monoMvPolynomial g b).mvPolynomialInProof_3 3 ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 4 := subgroupEquivEval _ _ _
  have : mulIdentity (monoMvPolynomial g b) j 4 := ⟨argInProof.le.trans ((Nat.mul_le_mul_left _ e0).trans a0)⟩
  have a1 : R * M ^ D.n ^ 2 ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 3 := subgroupEquivEval _ _ _
  obtain ⟨m, m1, u, q, comapIffValuation, b0Impl⟩ := evalEqFderiv M0 M3Impl B wt jt sh Q (R' := (monoMvPolynomial g b).mvPolynomialInProof_3 3) (monoMvPolynomial g b).up ⟨inf_le_right.trans (le 3 M3Impl),
    (Nat.mul_pos (Nat.pos_of_ne_zero i0) v.2.1).trans_eq mu, mu.ge.trans ((Nat.mul_le_mul (i1Impl.trans t1) v.2.2).trans a1)⟩
    inf_le_right i0 ((monoMvPolynomial g b).factorialBoundIdentity 2) (subgroupEquivEval _ _ _) n1 n2Impl ja
  generalize (Γ ⊓ D.subMembership M).relIndex (D.subMembership M) = N at u q comapIffValuation b0Impl i1Impl
  have : mulIdentity (monoMvPolynomial g b) N 0 := ⟨i1Impl.trans t1⟩
  have a2 : (monoMvPolynomial g b).mvPolynomialInProof_3 4 * (k * j + 1) ^ D.n ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 9 := subgroupEquivEval _ _ _
  have : mulIdentity (monoMvPolynomial g b) m 9 := ⟨m1.trans ((Nat.mul_le_mul ((monoMvPolynomial g b).succImpl 3).ge (Nat.pow_le_pow_right (Nat.succ_pos _)
    ((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)))).trans a2)⟩
  have a3 : D.n + r + j + N + m ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 12 := subgroupEquivEval _ _ _
  have a4Impl : r + j + m ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 15 := subgroupEquivEval _ _ _
  have ackBound_2 : F ((monoMvPolynomial g b).mvPolynomialInProof_3 1) ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 12 := ((monoMvPolynomial g b).succImpl 1).ge.trans (monoMvPolynomial g b).up
  obtain ⟨Φ, u', q', p1, c1, pMemIdeal, boundedDegreePolynomial⟩ := smImpl D M k r θ 𝒯 M0 M3Impl B wt j N m u _ q _ ((monoMvPolynomial g b).factorialBoundIdentity 12) a3
    (CanonicalModels.subgroupClosureMono (Q.gen _ le_rfl M ⟨M0, M3Impl, subgroupEquivEval _ _ _⟩) ackBound_2) (P.eqvAddSubmonoid valueEqZero_14 (monoMvPolynomial g b).up) comapIffValuation b0Impl
  have ackBound_3 : s + k * j ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 15 := subgroupEquivEval _ _ _
  have a7 : r + 1 ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 15 := subgroupEquivEval _ _ _
  obtain ⟨carrierInProof_13, t, a, l1, ch, i2Impl, d2, i3Impl⟩ := matrixFull D M k r θ 𝒯 M0 M3Impl B wt one _ inf_le_right j m (u' · q') r' Θ s _ ζ j0Impl ⟨_, argInProof⟩ ((monoMvPolynomial g b).factorialBoundIdentity 15) ackBound_3 boundedDegreePolynomial
    (pMemIdeal.2.imp fun _ h y u => (norm_le_pi_norm _ q').trans (h y u)) mG
  obtain ⟨n, f, θ', ζ₁, ofNatCond_2, dvdRflAlg⟩ := subMembershipBound M0 M3Impl B wt coeffIffRange re minpolyIdentity one (le 1 (one_dvd M)) ((monoMvPolynomial g b).factorialBoundIdentity 15) a7 (subgroupEquivEval _ _ _) totalDegreeEqElim
  obtain ⟨x, -⟩ := addBound_2 D
  have d1 := P.eqvAddSubmonoid (g1 D M k r θ 𝒯 M0 M3Impl B wt j N m u' _ q' Φ _ ((monoMvPolynomial g b).factorialBoundIdentity 15) a4Impl totalDegreeEqElim (psImpl p1 e1) c1 pMemIdeal) e2
  exact mvPolynomialInProof_774 g2 factorialBound_4 algebraMapEqSingle g b d1 ch i2Impl i3Impl x (injSubMembership D M k r θ 𝒯 M0 M3Impl B wt j N m u' _ q' j0Impl c1 boundedDegreePolynomial x) (P.eqvAddSubmonoid d2 e2) (subgroupEquivEval _ _ _) (subgroupEquivEval _ _ _)
    (l1.trans (monoMvPolynomial g b).up) (mvPolynomialCastLe mG (subgroupEquivEval _ _ _)) f (mvPolynomialCastLe ofNatCond_2 e4) dvdRflAlg
end
theorem starIdentity (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) : MatrixConditionMulActionCondition := fun jt coeffIffRange re minpolyIdentity sh smImpl injSubMembership matrixFull g1 g2 factorialBound_4 algebraMapEqSingle F ok al n L J M s m sl M0 M3Impl l Γ ixImpl r' Θ ζ mG => by
  have g := ok.grImpl.1.tosubmoduleCompletion
  have b : ContainsSpecialLinearImpl (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 i := fun i => le_self_add.trans ((monoMvPolynomial g b).up (Nat.zero_le i))
  have subgroupZMod_6 : ∀ i, MatrixDerivationCondition L ((monoMvPolynomial g b).mvPolynomialInProof_3 i) := fun i => ⟨sl.1.trans (o i), fun a j k => (sl.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', j1Impl, j2Impl⟩ := ok.y0Impl n L _ b (subgroupZMod_6 0) J m
  rw [← subMembershipIdentity_4 (connectedComponentInEqEq L j1Impl)] at mG ⊢
  obtain ⟨carrierInProof, toSubmoduleInProof_3, back⟩ := valuationStrictBound j1Impl Θ
  replace mG := (toSubmoduleInProof_3 ..).2 mG
  have a0 : (monoMvPolynomial g b).mvPolynomialInProof_3 40 + 1 ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 99 := subgroupEquivEval _ _ _
  refine ⟨(monoMvPolynomial g b).mvPolynomialInProof_3 40, a0.trans (G.mvPolynomialBound_9 g ok.grImpl.2 s b), o 40, (monoMvPolynomial g b).factorialBoundIdentity 40, back _ _ _ ?_⟩
  clear toSubmoduleInProof_3 back a0
  replace ixImpl : Index L J' Γ s := by
    unfold Index at ixImpl ⊢
    rwa [unfoldEqInProof_7 (connectedComponentInEqEq L j1Impl)]
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : Dt, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ j1Impl⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : mvPowerSeries_3 D ((monoMvPolynomial g b).mvPolynomialInProof_3 1) := ⟨(monoMvPolynomial g b).factorialBoundIdentity 1, subgroupZMod_6 1, j2Impl⟩
  have lv : subringInProof M ((monoMvPolynomial g b).mvPolynomialInProof_3 1) := ⟨M0, M3Impl, l.trans (o 1)⟩
  obtain ⟨S, N, notBallCountable⟩ := existsExplicitInequalitiesSubfield ok.minpolyIdentity
  have e2 := (monoMvPolynomial g b).succImpl 1
  have u0 : subfieldInProof_4 ((monoMvPolynomial g b).mvPolynomialInProof_3 1) ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 2 := (ok.grImpl.1.pairIdentity _).trans e2.ge
  obtain ⟨n1, ⟨k, n2Impl, -, mvPolynomialInProof, isHomogeneousIdentity, -, full⟩, one, -, -⟩ := N.nm D M _ sd lv
  have : mulIdentity (monoMvPolynomial g b) ((S.C D).r M) 2 := ⟨n1.trans u0⟩
  obtain ⟨α, a1, a2, a3⟩ := G.subalgebraIdentity_3 (D := D) (E := D) (fun i => i) (fun _ _ => rfl) (fun _ u => u) sd.1
  have gp := N.grImpl D D α 0 M M _ sd sd lv lv a1 (fun _ => leTransPolynomial sd.1 (mul_zero (0 : ℝ))) a2
  simp only [a3] at gp
  have valueEqZero_14 : ElimCardValuationSubringCondition ((monoMvPolynomial g b).mvPolynomialInProof_3 9) (· ∈ addSubgroupLam D.X ((S.C D).θ M)) := P.eqvAddSubmonoid ((((logDet.subringLinearMap (s := monoMvPolynomial g b) (P.eqvAddSubmonoid gp u0)).comp _
    (fun x => (x, x)) _).continuousAtGt fun _ x => ⟨fun ⟨y, m, s, s0, e⟩ => ⟨y, m, s, s, s0, s0, Prod.ext e e⟩,
      fun ⟨y, m, s, _, s0, _, e⟩ => ⟨y, m, s, s0, congrArg Prod.fst e⟩⟩).h) ((monoMvPolynomial g b).up (by decide))
  have B := ((S.C D).base M M0 M3Impl).1
  have auImpl := fun γ => ((PureShimura.L.canonicalHeights D M).1 γ).1
  have le : ∀ a, a ∣ M → D.subMembership M ≤ D.subMembership a := fun a d γ u =>
    ((PureShimura.L.canonicalHeights D a).1 γ).2 ⟨(auImpl γ u).1, fun i j => (Int.natCast_dvd_natCast.2 d).trans ((auImpl γ u).2 i j)⟩
  have wt : mvPolynomialInProof_2.submoduleInProof_3 D M ((S.C D).θ M) k := ⟨mvPolynomialInProof, fun j f => ⟨full j f, fun ⟨P, p, e⟩ => ⟨AutomorphicForms.P.powGtMem (AddRightCommCompHasStrictFDerivAtTheory.subringGtMvPolynomial isHomogeneousIdentity p).1 e, fun γ u y v => by
    rw [e y v, e _ ((auImpl γ u).1.2.le ⟨y, v, rfl⟩)]
    exact (AddRightCommCompHasStrictFDerivAtTheory.subringGtMvPolynomial isHomogeneousIdentity p).2 γ u y v⟩⟩⟩
  exact mid M0 M3Impl B wt addBound_2 jt coeffIffRange re minpolyIdentity sh smImpl injSubMembership matrixFull g1 g2 factorialBound_4 algebraMapEqSingle g b one le (al D _ sd).1 ⟨ixImpl.1, ixImpl.2.imp fun _ t => ⟨t.1.trans (o 0), t.2⟩⟩
    (l.trans (o 0)) (subgroupZMod_6 0).1 (n1.trans u0) (n2Impl.trans u0) valueEqZero_14 (o 0) mG

end PureShimuraBounds.RelIndexSepTheory.OfNatLeRelIndexTheory
