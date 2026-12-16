import P.SiegelSubdomainBounds.MumfordTateBounds.ValuationEqAeval
import P.SiegelSubdomainBounds.MumfordTateBounds.SubmoduleCompletionCondition
import P.MixedShimuraVarieties.CutOutByForms.CondSuccConditionMono
import P.SiegelSubdomainBounds.SubdomainZilberPink.EvalIdentityDetDistinct
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.Chart
import P.PureShimuraBounds.CanonicalModels.EvalNeZero
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.LowOnePoint

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixNatCastNatAbsTheory
open PureShimura Matrix MvPolynomial PureShimuraBounds.B ValInvImpTheory
open SiegelModularVarieties (Pt adjoinLeSubmodule CoreCondition IdealIndRenameBindData spanBound toLexInProof)
open SiegelOptimalBounds (E)
open FixedLocusForms.ModCastBetaReduceTheory (arithmeticActionIff)
attribute [local irreducible] PureShimuraBounds.A SiegelOptimalBounds.E
theorem monotoneInProof_9 (j : ℕ) : Monotone (A j) := by unfold A; exact (ack_mono_right 6).iterate j
theorem factorialBoundTransEq {R a j k x : ℕ} (factorialBoundIdentity : ContainsSpecialLinearImpl R) (h : a ≤ E j x) (u : x ≤ A k R) (l : j ≤ 999 := by decide) : a ≤ A (3 + k) R :=
  (submoduleSubfield_2 (factorialBound factorialBoundIdentity) (h.trans (SiegelOptimalBounds.stepIffWIdentityLe j u)) l).trans_eq addIdentity_4
theorem subMembershipSubgroupOf {D : Dt} {Λ s} (l : Λ ≤ D.subMembership 3) (h : Index D.L D.y₀ Λ s) : InvariantKernel.MatrixZModCondition D Λ s := by
  obtain ⟨-, T, t1, t2⟩ := h
  choose f f1 f2 using fun q : D.subMembership 3 ⧸ Λ.subgroupOf (D.subMembership 3) => t2 _ (FixedLocusForms.ModCastBetaReduceTheory.subgroupEquiv_2 q.out.2)
  have i : Function.Injective fun q => (⟨f q, f1 q⟩ : T) := fun q q' e => by
    have := mul_mem (inv_mem (f2 q)) (f2 q')
    rw [show f q = f q' from congrArg Subtype.val e, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
    exact q.out_eq.symm.trans ((QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 this)).trans q'.out_eq)
  have := Finite.of_injective _ i
  exact ⟨l, Nat.card_pos, (Nat.card_le_card_of_injective _ i).trans (by simpa using t1)⟩
theorem isHomogeneousEqEval_9 {κ : Type} {n : ℕ} (n0 : 0 < n) {a a' : κ → ℂ} {t : ℂ} (t0 : t ≠ 0) (h : a ≠ 0)
    (e : ∀ I : Fin n → κ, ∏ l, a' (I l) = t * ∏ l, a (I l)) : IdealIndRenameBindData a a' := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 n0
  obtain ⟨o, (u : a o ≠ 0)⟩ := Function.ne_iff.1 h
  have k := fun i => e (Fin.cons i fun _ => o)
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_fin] at k
  have v : a' o ^ n ≠ 0 := right_ne_zero_of_mul ((k o).trans_ne (mul_ne_zero t0 (mul_ne_zero u (pow_ne_zero _ u))))
  exact ⟨t * a o ^ n / a' o ^ n, div_ne_zero (mul_ne_zero t0 (pow_ne_zero _ u)) v, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff v, k]; ring⟩
theorem cNeProd {g p : ℕ} {D : Dt} {τ : _ → Pt g} {𝒥} (h : InvariantKernel.intermediateFieldInProof D 1 τ p 1 𝒥) (b : ℕ) : InvariantKernel.intermediateFieldInProof D 1 τ (p * b) b (𝒥 ^ b) :=
  ⟨⟨(mvPolynomialInProof_2.differentiableAtGtTop D).pow_mem h.differentiableAtGtTop.1 b, h.differentiableAtGtTop.2⟩, let ⟨C, c, e⟩ := h.idealEqLog; ⟨C ^ b, pow_pos c b, fun y u => by
    rw [← mul_pow, ← pow_one (Matrix.det _), ← e y u, Pi.pow_apply, norm_pow]; ring⟩, fun γ a δ c d e y u => by
      have := congrArg (· ^ b) (h.eqv γ a δ c d e y u)
      simpa only [mul_pow, pow_one, ← pow_mul, Pi.pow_apply] using this⟩

theorem commuteReflBal (on : SymplecticEmbeddingZilberPink.ForAllDataFrameCondition_2) : SubmoduleCompletionCondition_4 := by
  rintro commuteRefl bal convexOnIcc colLeSpan evalEqAlgebraMap mul eqnCutSubIff containsSpecialLinearFactorial matrixInProof_186 onePosCardBound sep val F equivFinInProof D R₀ s smImpl ⟨g₀, a1, m₀, a2, c₀, h1, h2, -⟩ B l M valueEqZero_22
  replace s := castLeMatrix s l
  have b₀ := s.1
  have ht : ∀ {q : ℚ}, IsAlgebraicSubringCondition R₀ q → matrixInProof_38 (A 1 B) q := fun h =>
    ⟨powIdentity_2 ((Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (pNeNatDegree_3 h).2)).trans l), powIdentity_2 ((pNeNatDegree_3 h).1.trans l)⟩
  have n0 : CondSuccCondition D (A 1 B) := ⟨factorialBound b₀, (castLeMatrix s (powIdentity_2 le_rfl)).2.1, _, AutomorphicForms.P.mvPolynomialEqSum, fun i => by
    have := (K.ForAllDataInProof.denIsIntegral B _ (K.OptMemAlgebraicClosureIffTheory.algebraMapIff_2 Complex.ofRealHom (s.2.2 (i, ())))).1
    exact ((Complex.norm_real _).ge.trans this).trans (by exact_mod_cast ValInvImpTheory.ad b₀ (j := 0) (powIdentity_2 le_rfl) (coeffEqSupport b₀ (a := 1) (by decide)))⟩
  obtain ⟨g, m, c, q, q0, q1Impl, cs, fromBlocksIdentity⟩ := bal D g₀ m₀ c₀ _ n0 ⟨powIdentity_2 (a1.trans l), powIdentity_2 (a2.trans l), fun _ _ _ => ht (h1 _ _ _),
    fun _ _ _ => ht (h2 _ _ _)⟩
  obtain ⟨y, u, tr, -⟩ := commuteRefl D _ n0
  choose! τ natDegreeEqQ using on g _ m _ _ c D.mem
  have r1 : E 8 (A 1 B) ≤ A 4 B := factorialBoundTransEq b₀ le_rfl le_rfl
  have logLeNatAbs : SiegelOptimalBounds.subMembership g ≤ A 7 B := traceEqZero b₀ ((ack_le_ack (Nat.le_succ 5) (ValInvImpTheory.ad b₀ (cs.1.trans r1) (coeffEqSupport b₀ (by decide)))).trans_eq addEqAck.symm)
  have g0Impl := (eqnCutSubIff g _ (Nat.factorial_pos _) dvd_rfl).1
  have residueEqZero : (0 : ℝ) < 1 / SiegelModularVarieties.N.polynomialIdentity g := one_div_pos.2 (by exact_mod_cast SiegelModularVarieties.N.polynomialIdentityPos g)
  have fractionRingAlgebraMap : ∀ k, ArithmeticActionSubmoduleCondition g (A k (A 10 B)) := fun k => ⟨_, residueEqZero, by rw [one_div, inv_inv]; exact_mod_cast powIdentity_2 (factorialBoundTransEq b₀ g0Impl.red.2.2 logLeNatAbs),
    fun σ h => (g0Impl.red.1 σ h).imp fun _ => g0Impl.red.2.1 _⟩
  have n1 := n0.mono (up le_rfl : _ ≤ A 10 B)
  have c1 := comapDistinctCardCarrier cs (up r1 : _ ≤ A 10 B)
  replace q1Impl : q ≤ A 10 B := up (q1Impl.trans r1)
  replace logLeNatAbs : SiegelOptimalBounds.subMembership g ≤ A 10 B := up logLeNatAbs
  have matrixInProof_60 : M ≤ A 10 B := powIdentity_2 valueEqZero_22.2.2
  have ex : ∀ {a B'}, B ≤ B' → a ≤ A 99 (A 10 B') → a ≤ casesZero F B' := fun _ h => matrixAckMembership equivFinInProof (i := 0) (h.trans_eq addIdentity_4)
  have finsuppAntidiagIffDegree : ∀ {B'}, B ≤ B' → A 10 B ≤ A 10 B' := fun h => monotoneInProof_9 10 h
  replace ex := And.intro (fun a => ex (a := a) le_rfl) fun B' (h : B ≤ B') => And.intro (finsuppAntidiagIffDegree h) fun a => ex (a := a) h
  clear finsuppAntidiagIffDegree r1 cs n0
  generalize A 10 B = R at *
  have factorialBoundIdentity : ContainsSpecialLinearImpl R := n1.1
  obtain ⟨B', b1Impl, comapIffValuation⟩ := convexOnIcc D g m c R n1 c1 q τ q0 fromBlocksIdentity natDegreeEqQ
  obtain ⟨N, inlInr_2, submoduleMatrix, sp⟩ := sep D g m c _ (n1.mono (powIdentity_2 le_rfl)) (comapDistinctCardCarrier c1 (powIdentity_2 le_rfl)) (fractionRingAlgebraMap 0) τ natDegreeEqQ
  replace submoduleMatrix := factorialBoundTransEq factorialBoundIdentity submoduleMatrix le_rfl
  replace b1Impl := submoduleSubfield_2 factorialBoundIdentity b1Impl
  obtain ⟨M', hM⟩ : ∃ M', M' = N * M * SiegelOptimalBounds.subMembership g := ⟨_, rfl⟩
  have M0 : 0 < M' := (Nat.mul_pos (Nat.mul_pos inlInr_2 valueEqZero_22.1) (Nat.factorial_pos _)).trans_eq hM.symm
  have M1Impl : M' ≤ A 5 R := hM.trans_le (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
  have natDegreeBound : ((N * M : ℕ) : ℤ) ∣ (2 * M' : ℕ) := Int.natCast_dvd_natCast.2 (by rw [hM]; exact (dvd_mul_right _ _).mul_left 2)
  have t3Impl : 3 ∣ M' := by rw [hM]; exact (valueEqZero_22.2.1.mul_left N).mul_right _
  obtain ⟨valuationLtOne, hT⟩ := eqnCutSubIff g M' M0 (by rw [hM]; exact dvd_mul_left _ _)
  clear hM
  obtain ⟨e, e1, padicValNatInProof⟩ := containsSpecialLinearFactorial g M' _ valuationLtOne hT
  replace e1 : e ≤ A 38 R := e1.trans ((monotoneInProof_9 30 (factorialBoundTransEq factorialBoundIdentity le_rfl M1Impl)).trans_eq addIdentity_4)
  obtain ⟨submoduleInProof_8, cg⟩ := mul g M' _ valuationLtOne.maxIdentity
  obtain ⟨𝒥, polynomialMvPolynomial⟩ := evalEqAlgebraMap D g _ τ B' q y u comapIffValuation tr
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Subgroup (memPts D.n), ∀ γ, γ ∈ Λ ↔ ∃ δ ∈ adjoinLeSubmodule g M', IsNeronIsProperCondition τ γ δ :=
    ⟨(InvariantKernel.R.PrImpl comapIffValuation 1 ⊓ (adjoinLeSubmodule g M').comap (MonoidHom.snd _ _)).map (MonoidHom.fst _ _), fun γ =>
      ⟨by rintro ⟨a, ⟨m, m'⟩, rfl⟩; exact ⟨a.2, m', m.1, fun x hx => m.2.2.2 x (aIdentity_5 hx)⟩, fun ⟨δ, m', m⟩ =>
        ⟨(γ, δ), ⟨⟨m.1, fun _ _ => one_dvd _, (mul_one _).trans (one_mul _).symm, fun x hx => m.2 x hx.1⟩, m'⟩, rfl⟩⟩⟩
  have matrixGeneralLinearGroup_2 := c1.1
  have nR := n1.2.1.1
  have i1Impl := InvariantKernel.U.infLeLeftPosOfNeZero (subMembershipSubgroupOf (fun γ h => ((hΛ γ).1 h).elim fun _ k => k.2.1) (comapDistinct (colLeSpan D g _ τ B' q (2 * M' ^ 2) (A 7 R) Λ
    (n1.mono (powIdentity_2 le_rfl)) comapIffValuation (fractionRingAlgebraMap 7) (powIdentity_2 matrixGeneralLinearGroup_2) (up b1Impl) (powIdentity_2 q1Impl) (by positivity) (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
    (fun γ h => ((hΛ γ).1 h).elim fun _ k => InvariantKernel.R.subgroupEquiv_2 k.2.1) fun γ δ k t => (hΛ γ).2 ⟨δ, cg δ k, t⟩) (factorialBoundTransEq factorialBoundIdentity le_rfl le_rfl)))
    (FixedLocusForms.ModCastBetaReduceTheory.maxIdentity valueEqZero_22.1 valueEqZero_22.2.1)
  have cd : Fintype.card (toLexInProof g M') ≤ A 6 R := by
    rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity
  have b0Impl : 0 < 8 * M' ^ 2 * (Fintype.card (toLexInProof g M')).factorial := by positivity
  have b2Impl : 8 * M' ^ 2 * (Fintype.card (toLexInProof g M')).factorial ≤ A 9 R := by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity
  have ev : Even (8 * M' ^ 2 * (Fintype.card (toLexInProof g M')).factorial) := ((show Even 8 by decide).mul_right _).mul_right _
  generalize 8 * M' ^ 2 * (Fintype.card (toLexInProof g M')).factorial = β at submoduleInProof_8 b0Impl b2Impl ev
  have sg := fun y u => (natDegreeEqQ y u).1.1
  obtain ⟨_, -, j0Impl⟩ := detDistinct_4 polynomialMvPolynomial sg
  replace j0Impl := fun y u => pow_ne_zero β (j0Impl y u).1
  obtain ⟨st, -, -, nz, -⟩ := SiegelModularVarieties.submoduleMatrix_24 g M' _ valuationLtOne.maxIdentity
  obtain ⟨r, r1, ⟨ε⟩⟩ : ∃ r ≤ A 12 R, Nonempty (Fin r ≃ (Fin (2 * β) → toLexInProof g M')) := ⟨_, by
    rw [Fintype.card_fun, Fintype.card_fin]; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, ⟨(Fintype.equivFin _).symm⟩⟩
  have cn : ∀ y i, 𝒥 y ^ β * ∏ l, spanBound M' (τ y) (ε (ε.symm fun _ => i) l) = InvariantKernel.fderivEqAdd D τ M' β (𝒥 ^ β) y i := fun y i => by
    rw [ε.apply_symm_apply, Finset.prod_const, Finset.card_fin]; rfl
  have : A (3 + 7) R ≤ A 10 R := le_rfl
  refine ⟨Λ ⊓ D.subMembership M, inf_le_right, 2 * q * β, r, fun y i => 𝒥 y ^ β * ∏ l, spanBound M' (τ y) (ε i l), ⟨⟨i1Impl.1, i1Impl.2.1, ex.1 _ (i1Impl.2.2.trans
    (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity))⟩, ex.1 _ (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity), fun B₁ l₁ y cm => ?_⟩, ⟨fun i => arithmeticActionIff.2 ⟨?_, fun γ v y u => ?_⟩, by positivity, fun j f h => ?_⟩,
    fun x hx x' hx' ⟨t, t0, p⟩ => ?_⟩
  · obtain ⟨l₂, ex⟩ := ex.2 B₁ l₁
    replace cm : CanonicalModels.subgroupEquiv_3 D (A 10 B₁) y := ⟨cm.1, subringMonoMatrix cm.2 (powIdentity_2 le_rfl)⟩
    generalize A 10 B₁ = R' at l₂ ex cm
    replace factorialBoundIdentity : ContainsSpecialLinearImpl R' := factorialBoundIdentity.trans l₂
    obtain ⟨k, k1Impl, k2Impl, -, t, t0, k3⟩ := padicValNatInProof _ _ (val D g m c _ (n1.mono l₂) (comapDistinctCardCarrier c1 l₂) τ natDegreeEqQ y cm)
    replace e1 := e1.trans (monotoneInProof_9 _ l₂)
    replace b2Impl := b2Impl.trans (monotoneInProof_9 _ l₂)
    have : A 30 R' ≤ A 30 R' := le_rfl
    have w : (A 30 R' + 2) ^ e ≤ A 40 R' := by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity
    obtain ⟨o, (v : _ ≠ (0 : ℂ))⟩ := Function.ne_iff.1 (nz _ (sg y cm.1.1))
    refine ⟨Function.ne_iff.2 ⟨ε.symm fun _ => o, (cn y o).trans_ne (mul_ne_zero (j0Impl y cm.1.1) (pow_ne_zero _ v))⟩, t ^ (2 * β) / 𝒥 y ^ β,
      div_ne_zero (pow_ne_zero _ t0) (j0Impl y cm.1.1), fun i => ?_⟩
    have := AckLeAckLtAckRightTheory.prodIffFilter (s := .univ) (R := A 43 R') ((Finset.card_fin (2 * β)).trans_le (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)) fun l _ =>
      addIdentity_4 (j := 3) (k := 40) ▸ matrixInProof_186 _ k _ (factorialBound factorialBoundIdentity) k1Impl.2.1 (k2Impl.trans w) (k3 (ε i l)).1 (W.ConsInjectiveIffLinearIndependentTheory.mono (k3 _).2 (by exact_mod_cast w))
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin] at this
    rw [← mul_assoc, div_mul_cancel₀ _ (j0Impl y cm.1.1)]
    exact AckLeAckLtAckRightTheory.subringMono this (ex _ (up ((AckLeAckLtAckRightTheory.powBoundUnfold (factorialBound factorialBoundIdentity)).trans_eq addIdentity_4)))
  · have := InvariantKernel.U.existsLog comapIffValuation (cNeProd polynomialMvPolynomial β) valuationLtOne.maxIdentity (P := ∏ l, X (ε i l)) (by
      simpa using IsHomogeneous.prod .univ _ (fun _ => 1) fun l _ => isHomogeneous_X ℂ (ε i l))
    simp only [map_prod, eval_X] at this
    exact this
  · obtain ⟨δ, w, t⟩ := (hΛ γ).1 v.1
    obtain ⟨s, -, e⟩ := (st δ).1 w _ (sg y u)
    have e2 := arithmeticActionEqCastGt_2 polynomialMvPolynomial sg valuationLtOne.maxIdentity t3Impl ev submoduleInProof_8 w t u e
    simp only [t.2 y u, e, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    linear_combination (∏ l, spanBound M' (τ y) (ε i l)) * e2
  · obtain ⟨C, k⟩ := onePosCardBound g M' _ valuationLtOne.maxIdentity D _ τ B' q _ β _ smImpl comapIffValuation (cNeProd polynomialMvPolynomial β) (D.subMembership 3) 1 j f ⟨le_rfl, by simp⟩ (arithmeticActionIff.2 h)
    exact ⟨|C|, fun y u => (k y u).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg
      (norm_nonneg _)).2 fun i => (congrArg _ (cn y i)).ge.trans (norm_le_pi_norm (fun i => 𝒥 y ^ β * ∏ l, spanBound M' (τ y) (ε i l)) _)) j)
      (by positivity) (abs_nonneg C))⟩
  obtain ⟨δ, d, e⟩ := valuationLtOne.base.sep _ (sg x hx) _ (sg x' hx') (isHomogeneousEqEval_9 (n := 2 * β) (by positivity) (div_ne_zero (mul_ne_zero t0 (j0Impl x hx))
    (j0Impl x' hx')) (nz _ (sg x hx)) (ε.surjective.forall.2 fun i => by
      rw [div_mul_eq_mul_div, eq_div_iff (j0Impl x' hx'), mul_comm, mul_assoc]; exact congrFun p i))
  obtain ⟨γ, v, t⟩ : ∃ γ ∈ D.subMembership M, IsNeronIsProperCondition τ γ δ := by
    obtain k | k := valuationLtOne.base.idealIdentity_2 δ d
    · exact sp M valueEqZero_22.1 valueEqZero_22.2.1 δ (fun i j => natDegreeBound.trans (k i j)) x hx x' hx' e
    have valuationSubringInProof_2 := fun x hx => SubdomainZilberPink.Top.arithmeticActionIdentity_28 SiegelModularVarieties.zmultiplesInProof δ (sg x hx)
    obtain ⟨γ, v, t⟩ := sp M valueEqZero_22.1 valueEqZero_22.2.1 ⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩ (fun i j => natDegreeBound.trans (by
      rw [← dvd_neg, ← Matrix.neg_apply, neg_sub', neg_neg]; exact k i j)) x hx x' hx' (e.trans (valuationSubringInProof_2 x hx).symm)
    exact ⟨γ, v, t.1, fun x hx => (t.2 x hx).trans (valuationSubringInProof_2 x hx)⟩
  exact ⟨γ, ⟨(hΛ γ).2 ⟨δ, d, t⟩, v⟩, SymplecticEmbeddingZilberPink.B.injectiveMatrix_4 c ((natDegreeEqQ x' hx').2.symm.trans ((congrArg _ (e.trans (t.2 x hx).symm)).trans
    (natDegreeEqQ _ ((FixedLocusForms.ModCastBetaReduceTheory.subgroupEquiv_2 t.1).2.le ⟨x, hx, rfl⟩)).2))⟩
end PureShimuraBounds.MatrixNatCastNatAbsTheory
