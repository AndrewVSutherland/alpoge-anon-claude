import P.SiegelThetaBounds.MonodromyBounds.Nonnegative
import P.SiegelThetaBounds.MonodromyBounds.InverseGroupAction

set_option autoImplicit false
noncomputable section
namespace PureShimura.MonodromyBounds.Ab
open PureShimuraBounds.H PureShimuraBounds.H.G
open PureShimuraBounds.K (Sc mulIdentity subgroupEquivEval)
variable {s : Sc} {D : Dt} {c c₁ c₂ i j : ℕ}
open Matrix PureShimura.Dt PureShimura.H
open PureShimura.L hiding arithmeticActionEqEval arithmeticActionIdentity
open PureShimura.TorCondition (castInProof arithmeticActionIdentity arithmeticActionEqEval submoduleBound)
open PureShimura.AdelicGaloisAction (matrixInProof_96)
open PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition (submoduleIffMul matrixSumApplyEq)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd SubGenBotBotMemCases)
open SiegelModularVarieties.GaloisOrbitLemmas.G (xLePow matrixInProof_122)
theorem lDvdM_2 (aevalEqSpan : subgroupSubalgebra_3 D c₁) (cg : mulIdentity_491 D c₂) : ∀ (G : Type) [Group G] (σ σ' : G →* D.subMembership 3) (A : Set G) y (B : ℝ) U τ N v,
    2 ≤ B → Bd B y → submoduleInProof_7 σ A B → submoduleInProof_7 σ' A B → D.SubSubmoduleCondition U τ → D.AddSubmonoidFormIsHomogeneousData U N v → (N : ℝ) ≤ B → Stab (Dd τ τ) (submonoidClosure σ σ' A y) →
      (∀ z ∈ submoduleInProof_67 (submonoidClosure σ σ' A y), Commute z (spanInsert v)) ∨
        ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ ((c₁ * (c₁ + 1) + 1) * c₂) ∧ ∀ l, (∀ z ∈ submonoidClosure σ σ' A y, Commute (fractionRingAlgebraMap l z) (fractionRingAlgebraMap l v)) → l ∣ m := by
  intro G _ σ σ' A y B U τ N v hB hy s s' hn hp hN st
  obtain ⟨b, n, w, -, hw, li, sp⟩ := aevalEqSpan G σ σ' A y B hB hy s s'
  obtain ⟨sub, e⟩ := linearIndependentMemSubmodule hw sp
  have := cg U τ N v n ((fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) ∘ w) (B ^ (c₁ * (c₁ + 1) + 1)) hn hp (hB.trans (bLePow_2 hB _))
    (hN.trans (bLePow_2 hB _)) (fun i => xLePow (b c₁ _ (hw i)).1 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) li (by unfold Stab; rwa [e])
  rw [e, ← pow_mul] at this
  exact this.imp_right fun ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, fun l hl => h3 l fun i => hl _ (sub ⟨i, rfl⟩)⟩
theorem genMulMembership_2 (lv : F.CanonicalHeightsImpl) (eq : AevalIdentityArithmeticAction) (un : MatrixIsNilpotentCondition) (aevalEqSpan : subgroupSubalgebra_3 D c₁) (cg : mulIdentity_491 D c₂) : subgroupSubalgebraSubmonoid_2 D ((c₁ * (c₁ + 1) + 1) * c₂) := by
  have rr := lDvdM_2 aevalEqSpan cg
  generalize (c₁ * (c₁ + 1) + 1) * c₂ = c at rr ⊢
  obtain ⟨e, eq⟩ := eq D
  refine fun G _ ρ 𝒯 A B F gen hB s hs U N v hn hp hN sh => ⟨fun hSubmoduleEqSubmoduleMatrix ⟨b, hb⟩ ne => ?_, fun T hT h1 => ?_⟩
  · have st := mulMembership_9 (ρ := ρ) gen
    have constantCoeffEqAdd : Stab (Dd b b) (submonoidClosureMonoidHom ρ A) := uMembership_2 _ _ (submonoidClosureInductionLeftMem
      (by rw [spanInsertEqOne, mulIdentity_55, mul_one, one_mul, sub_self]; exact zero_mem _) fun j a y hy ih => proveClosedDistanceConstraints_2 lv F (st j) hb hy ih a)
    refine (rr _ _ _ (aevalIdentity_36 ρ A) 1 B U _ N v hB (xLePow matrixInProof_122 (by linarith)) (by rintro _ ⟨_ | _, a, h, rfl⟩; exacts [sh a h, hSubmoduleEqSubmoduleMatrix a h])
      (by rintro _ ⟨j, a, h, rfl⟩; exact sh a h) hn hp hN fun y hy => subIdentity_12 _ _ b b y ▸
        add_mem (F.key false false _ (st false) s hs _ hb y hy) (constantCoeffEqAdd y hy)).imp
      (fun h => ⟨s true - s false, fun γ => sub_eq_zero.2 (h _ ?_), fun k => ne (((eq _ hn.1).2 _ ((F.mem s hs).1 _)).1 (by
        rwa [mulVec_sub, valueEqZero_5, sub_zero] at k)).symm⟩) fun ⟨m, m1, prodEqMul, maxLeMaxRightMap⟩ => ⟨m, m1, prodEqMul, fun l v' hl => maxLeMaxRightMap l (commuteInProof_13 hl)⟩
    rw [arithmeticActionEqSpanInsert lv]
    refine spanInsertMemSubmodule_2 (st false γ) _ ?_
    have := F.key false true _ (st true) s hs _ hb _ (spanInsertMemSubmodule yMemSubmonoidClosure)
    rwa [spanInsertEqOne, mulIdentity_55, mul_one, one_mul, ← subIdentity, sub_sub_sub_cancel_right] at this
  · have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
    have st : IsAlgebraicInlIdentityCondition (ρ false) (ρ false) (submonoidClosure (ρ false) (ρ false) A (ρ false T).1.1) := fun γ => mulMemSubmonoidClosure (top γ)
    have cjImpl : ∀ γ, (ρ false γ).1.1 * (ρ false T).1.1 * (ρ false γ)⁻¹.1.1 = (ρ false (γ * T * γ⁻¹)).1.1 := fun γ => by
      rw [map_mul, map_mul, map_inv]; rfl
    have ssImpl : Stab (Dd (s false) (s false)) (submonoidClosure (ρ false) (ρ false) A (ρ false T).1.1) := uMembership_2 _ _ fun z hz => by
      obtain ⟨Z, z1Impl, z2Impl⟩ := F.split
      rw [← subIdentity_12 _ _ Z Z]
      refine add_mem (z2Impl _ st s hs _ (spanInsertMemSubmodule hz)) ?_
      obtain ⟨γ, -, rfl⟩ := hz
      have := arithmeticActionEqSpanInsert lv (ρ false (γ * T * γ⁻¹)) Z
      rw [z1Impl] at this
      simp only [cjImpl]
      rw [mulIdentity_55, congrArg (· * spanInsert _) this, mul_assoc, integrableGtNorm, mul_one, sub_self]
      exact zero_mem _
    refine (rr G _ _ A _ B U _ N v hB hT sh sh hn hp hN ssImpl).imp (fun h => ⟨s false - arithmeticAction (ρ false T).1 (s false),
      fun γ => sub_eq_zero.2 ?_, fun k => h1 ?_⟩) fun ⟨m, m1, prodEqMul, maxLeMaxRightMap⟩ => ⟨m, m1, prodEqMul, fun l hl => maxLeMaxRightMap l ?_⟩
    · have m : ρ false γ * ρ false T * (ρ false γ)⁻¹ ∈ subgroupInProof_35 (spanInsert v) := h _ (spanInsertMemSubmodule ⟨γ, top γ, rfl⟩)
      have m' : Commute (spanInsert ((ρ false γ).1.1 * (ρ false T)⁻¹.1.1 * (ρ false γ)⁻¹.1.1)) (spanInsert v) := by
        have := inv_mem m
        rw [conj_inv] at this
        exact this
      have := (h _ (spanInsertMemSubmodule_2 (st γ) _ (ssImpl _ (spanInsertMemSubmodule yMemSubmonoidClosure)))).mul_left m'
      rw [spanInsertIdentity, spanInsertIdentity, mulIdentity_55, ← mul_assoc, ← mul_assoc, mul_assoc _ _ (spanInsert (ρ false γ).1.1), integrableGtNorm, mul_one,
        mul_assoc (spanInsert (ρ false γ).1.1), sub_mul, mul_assoc (ad D.L ℝ _), auxTerm, mul_one, ← arithmeticActionEqSpanInsert lv, ← subIdentity, ← arithmeticActionEqSpanInsert lv] at this
      exact this
    · rw [mulVec_sub, valueEqZero_5, zero_sub, neg_eq_zero] at k
      have e1 := ((eq _ hn.1).2 _ (TorCondition.aevalMemO (subgroupEquiv_2 lv _) hn.1)).1 k
      have finrankEqSubmodule : ∀ k : ℕ, s false = arithmeticAction ((ρ false T).1 ^ k) (s false) := fun k => by
        induction k with
        | zero => exact (arithmeticActionEqEval _).symm
        | succ k ih => rw [pow_succ, arithmeticActionIdentity, ← e1, ← ih]
      refine Subtype.ext (Units.ext ((un _ _ (max 2 ‖s false‖ ^ e) 0 (F.four false T) fun k => ?_).2 rfl))
      rw [pow_zero, mul_one, ← Units.val_pow_eq_pow_val]
      exact (((((eq _ hn.1).2 _ hn.1).2 1 fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩).2 _ (le_max_left _ _)
        (one_le_two.trans (le_max_left _ _)) (le_max_right _ _)).2 _ (pow_mem (ρ false T).2 k) (finrankEqSubmodule k)).1
    · rintro _ ⟨γ, -, rfl⟩
      simpa only [cjImpl] using hl γ
theorem haMem (lv : F.CanonicalHeightsImpl) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (colLeSpan : mulIdentity_331 D c) : subgroupSubalgebraSubmonoid_3 D (2 * c) := by
  refine fun G _ ρ 𝒯 _ B F _ hB s hs τ hτ U N v U' N' ha p ⟨x, x2Impl, powBoundInProof_2⟩ ha' hd hN hn => ?_
  have analyticAtGtPolynomial : ∀ {U y}, D.SubSubmoduleCondition U y → D.IntegralIdentityLogCondition (matrixInProof_96 D U U) y := fun o => ⟨o.1, subMatrix_2, submoduleIff_32.2 o.2.2⟩
  obtain ⟨W, le, mem, inlEqMvPolynomial⟩ := sMemEval lv F hs (analyticAtGtPolynomial (submoduleSpanInduction ha.1))
  obtain ⟨V, k1Impl, k2Impl, k3⟩ := (dimInProof_2 D W _).1 (inlEqMvPolynomial s hs)
  have pf := ((dimInProof_2 D V _).2 k2Impl).2.1
  have k4 : submoduleInProof_2 W ⊓ D.pp (s false) ≤ submoduleInProof_2 V := (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (submoduleBound k1Impl)) (by
    rw [finrankEqMinpolyIdentity (inlEqMvPolynomial s hs), finrankEqMinpolyIdentity k2Impl.1]
    exact Nat.mul_le_mul_left 2 ((dimInProof_3 D W _ (inlEqMvPolynomial s hs)).2.1 V k2Impl.1 k3.ge).1)).ge.trans inf_le_left
  have m1 : V ≤ D.subDep (s false) := k2Impl.2 _ (subDep_2 hn.1).2.1 ((inf_le_inf_right _ (submoduleBound (k1Impl.trans le))).trans (valuationBound_6 ha.1 ha.2))
  have o' := submoduleSpanInduction ha'.1
  have m0 := (((dimInProof_3 D U' _ o').2.1 _ (submoduleSpanInduction (analyticAtGtPolynomial o')) fun _ m => ⟨m.1, submoduleBound (fun a q => submoduleIffMul.2 fun b r => o'.2.1 b r a q) m.2⟩).2
    (Nat.div_le_div_right (Submodule.finrank_mono (le_inf (valuationBound_6 ha'.1 o'.2.1) inf_le_right)))).ge
      ⟨hn.1, sub_mem (analyticAtGtPolynomial hn).2.2 (analyticAtGtPolynomial o').2.2⟩
  have prodEqMul : V ≤ U' := m1.trans (sInf_le ⟨o'.2.1, sub_add_cancel (s false) (τ false) ▸ add_mem m0.2 ha'.1.2.2⟩)
  have maxLeMaxRightMap : D.subDep (τ false) ≤ matrixInProof_96 D W W := sInf_le (analyticAtGtPolynomial (inlEqMvPolynomial τ hτ)).2
  obtain ⟨M, n1, n2Impl⟩ := colLeSpan U' V _ N' hn k2Impl.1 prodEqMul (fun z q => wMembership_9 pf le_rfl fun a h => wLeMatrix k2Impl (inlEqMvPolynomial s hs) k1Impl k4
    (wMembership_9 pf k1Impl (fun a h => maxLeMaxRightMap (ha'.2 z q a (prodEqMul h))) a h)) pf hd
  refine ⟨V, M, fun h0 => powBoundInProof_2 ?_, k2Impl, m1, n2Impl, (Nat.cast_le.2 n1).trans ?_⟩
  · refine (submoduleIff (U := V) (W := ⊥)).2 (fun w k => ?_) (k4 ⟨TorCondition.submoduleMembership_21 (inlEqMvPolynomial s hs) (mem x fun γ =>
      submoduleIff_32.2 ((spanInsertIffSubmodule p (submoduleSpanInduction ha.1) _).1 (x2Impl γ))), _, rfl⟩)
    rw [h0, Submodule.mem_bot] at k
    exact k ▸ funext fun _ => Rat.cast_zero
  · push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) c
end PureShimura.MonodromyBounds.Ab
