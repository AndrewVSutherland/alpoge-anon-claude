import P.SiegelThetaBounds.MonodromyBounds.NoncommRingMulRight

set_option autoImplicit false
noncomputable section
namespace PureShimura.MonodromyBounds.CommuteFourTheory
open Matrix PureShimura.L PureShimura.Dt PureShimura.H PureShimura.MonodromyBounds.Ab
open PureShimura.TorCondition (castInProof submoduleBound)
open PureShimura.AdelicGaloisAction (matrixInProof_96)
open PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition (submoduleIffMul matrixSumApplyEq)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd SubGenBotBotMemCases)
open SiegelModularVarieties.GaloisOrbitLemmas.G (xLePow matrixInProof_122)
open MixedShimura (ValuationPrimesCastCondition)

theorem submonoidClosureMembership (lv : F.CanonicalHeightsImpl) (aevalEqSpan : SubmonoidCondition) (cg : MixedShimura.SubgroupSubalgebraStabCondition) (D : Dt) : ∃ c : ℕ, ∀ (G H : Type) [Group G] [Group H] (ρ : Bool → G →* D.subMembership 3) 𝒯,
    FamImpl ρ 𝒯 → ∀ s ∈ 𝒯, ∀ (σ σ' : H →* D.subMembership 3) (A : Set H) y (B : ℝ) U N v x, 2 ≤ B → Bd B y → submoduleInProof_7 σ A B → submoduleInProof_7 σ' A B → D.SubSubmoduleCondition U (s false) →
    D.AddSubmonoidFormIsHomogeneousData U N v → Stab (Dd (s false) (s false)) (submonoidClosure σ σ' A y) → IsAlgebraicInlIdentityCondition (ρ false) (ρ false) (submonoidClosure σ σ' A y) → Bc (submonoidClosure σ σ' A y) x →
    ad D.L ℝ (s false) *ᵥ x ≠ 0 → addSubgroupInProof_2 𝒯 v (s false) ∨ ∃ (w : _) (m : ℕ), ValuationPrimesCastCondition D (s false) v w ∧ 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
      ∀ l : ℕ, l.Prime → (∀ z ∈ submonoidClosure σ σ' A y, Commute (fractionRingAlgebraMap l z) (fractionRingAlgebraMap l w)) → l ∣ m := by
  obtain ⟨c₁, aevalEqSpan⟩ := aevalEqSpan D
  obtain ⟨c₂, cg⟩ := cg D
  refine ⟨(c₁ * (c₁ + 1) + 1) * c₂, fun G H _ _ ρ 𝒯 F s hs σ σ' A y B U N v x hB hy sh hSubmoduleEqSubmoduleMatrix hn hp st lieLeNorm toAffinePoint ne => ?_⟩
  obtain ⟨b, n, w, -, hw, -, sp⟩ := aevalEqSpan H σ σ' A y B hB hy sh hSubmoduleEqSubmoduleMatrix
  obtain ⟨sub, e⟩ := linearIndependentMemSubmodule hw sp
  obtain ⟨V, t, k, o⟩ := cg U _ N v n ((fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) ∘ w) (B ^ (c₁ * (c₁ + 1) + 1)) hn hp
    (hB.trans (bLePow_2 hB _)) (fun i => xLePow (b c₁ _ (hw i)).1 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) (by unfold Stab; rwa [e])
  rw [← pow_mul] at o
  exact o.imp (fderivEqZero lv F hs lieLeNorm st t (fun a p => (k a p).trans (forall_congr' fun z => imp_congr_left
    ⟨fun h u m => diagonalIdentity_2 (Set.forall_mem_range.2 h) u (e.ge m), fun h i => h _ (spanInsertMemSubmodule (sub ⟨i, rfl⟩))⟩)) toAffinePoint ne)
    fun ⟨w, m, h0, h1, h2, h3⟩ => ⟨w, m, h0, h1, h2, fun l q hl => h3 l q fun i => hl _ (sub ⟨i, rfl⟩)⟩

def SubmoduleAddSubgroupCondition : Prop := FamSubmonoidCondition_3 fun D c _ _ ρ 𝒯 A B => ∀ s ∈ 𝒯, ∀ U N v, D.SubSubmoduleCondition U (s false) → D.AddSubmonoidFormIsHomogeneousData U N v → submoduleInProof_7 (ρ false) A B → ¬ addSubgroupInProof_2 𝒯 v (s false) →
  (submoduleInProof_7 (ρ true) A B → (∃ b, (fun _ => b) ∈ 𝒯) → s true ≠ s false → ∃ (w : _) (m : ℕ), ValuationPrimesCastCondition D (s false) v w ∧ 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l : ℕ, l.Prime → (∀ γ, Commute (fractionRingAlgebraMap l (ρ true γ * (ρ false γ)⁻¹).1.1) (fractionRingAlgebraMap l w)) → l ∣ m) ∧
  ∀ T, Bd B (ρ false T).1.1 → ρ false T ≠ 1 → ∃ (w : _) (m : ℕ), ValuationPrimesCastCondition D (s false) v w ∧ 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l : ℕ, l.Prime → (∀ γ, Commute (fractionRingAlgebraMap l (ρ false (γ * T * γ⁻¹)).1.1) (fractionRingAlgebraMap l w)) → l ∣ m
theorem genMulMembership (lv : F.CanonicalHeightsImpl) (eq : AevalIdentityArithmeticAction) (un : MatrixIsNilpotentCondition) (aevalEqSpan : SubmonoidCondition) (cg : MixedShimura.SubgroupSubalgebraStabCondition) : SubmoduleAddSubgroupCondition := fun D => by
  obtain ⟨c, rr⟩ := submonoidClosureMembership lv aevalEqSpan cg D
  obtain ⟨e, eq⟩ := eq D
  refine ⟨c, fun G _ ρ 𝒯 A B F gen hB s hs U N v hn hp sh notBallCountable => ⟨fun hSubmoduleEqSubmoduleMatrix ⟨b, hb⟩ ne => ?_, fun T hT h1 => ?_⟩⟩
  · have st := mulMembership_9 (ρ := ρ) gen
    have constantCoeffEqAdd : Stab (Dd b b) (submonoidClosureMonoidHom ρ A) := uMembership_2 _ _ (submonoidClosureInductionLeftMem
      (by rw [spanInsertEqOne, mulIdentity_55, mul_one, one_mul, sub_self]; exact zero_mem _) fun j a y hy ih => proveClosedDistanceConstraints_2 lv F (st j) hb hy ih a)
    obtain ⟨w, m, m0, m1, prodEqMul, maxLeMaxRightMap⟩ := (rr G _ ρ 𝒯 F s hs _ _ (aevalIdentity_36 ρ A) 1 B U N v (s true - s false) hB (xLePow matrixInProof_122 (by linarith))
      (by rintro _ ⟨_ | _, a, h, rfl⟩; exacts [sh a h, hSubmoduleEqSubmoduleMatrix a h]) (by rintro _ ⟨j, a, h, rfl⟩; exact sh a h) hn hp
      (fun y hy => subIdentity_12 _ _ b b y ▸ add_mem (F.key false false _ (st false) s hs _ hb y hy) (constantCoeffEqAdd y hy)) (st false)
      (fun z h => sub_eq_zero.2 (h _ (by
        have := F.key false true _ (st true) s hs _ hb _ (spanInsertMemSubmodule yMemSubmonoidClosure)
        rwa [spanInsertEqOne, mulIdentity_55, mul_one, one_mul, ← subIdentity, sub_sub_sub_cancel_right] at this)))
      fun k => ne (((eq _ hn.1).2 _ ((F.mem s hs).1 _)).1 (by rwa [mulVec_sub, valueEqZero_5, sub_zero] at k)).symm).resolve_left notBallCountable
    exact ⟨w, m, m0, m1, prodEqMul, fun l q hl => maxLeMaxRightMap l q (commuteInProof_13 hl)⟩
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
    refine ((rr G G ρ 𝒯 F s hs _ _ A _ B U N v (s false - arithmeticAction (ρ false T).1 (s false)) hB hT sh sh hn hp ssImpl st
      (fun z h => sub_eq_zero.2 ?_) fun k => h1 ?_).resolve_left notBallCountable).imp fun w ⟨m, m0, m1, prodEqMul, maxLeMaxRightMap⟩ =>
        ⟨m, m0, m1, prodEqMul, fun l q hl => maxLeMaxRightMap l q ?_⟩
    · have m' : Commute (spanInsert (ρ false T)⁻¹.1.1) z := inv_mem (show ρ false T ∈ subgroupInProof_35 z from h _ (spanInsertMemSubmodule yMemSubmonoidClosure))
      have := (h _ (ssImpl _ (spanInsertMemSubmodule yMemSubmonoidClosure))).mul_left m'
      rw [mulIdentity_55, sub_mul, mul_assoc (ad D.L ℝ _), auxTerm, mul_one, ← arithmeticActionEqSpanInsert lv, ← subIdentity] at this
      exact this
    · rw [mulVec_sub, valueEqZero_5, zero_sub, neg_eq_zero] at k
      have e1 := ((eq _ hn.1).2 _ (TorCondition.aevalMemO (subgroupEquiv_2 lv _) hn.1)).1 k
      have finrankEqSubmodule : ∀ k : ℕ, s false = arithmeticAction ((ρ false T).1 ^ k) (s false) := fun k => by
        induction k with
        | zero => exact (TorCondition.arithmeticActionEqEval _).symm
        | succ k ih => rw [pow_succ, TorCondition.arithmeticActionIdentity, ← e1, ← ih]
      refine Subtype.ext (Units.ext ((un _ _ (max 2 ‖s false‖ ^ e) 0 (F.four false T) fun k => ?_).2 rfl))
      rw [pow_zero, mul_one, ← Units.val_pow_eq_pow_val]
      exact (((((eq _ hn.1).2 _ hn.1).2 1 fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩).2 _ (le_max_left _ _)
        (one_le_two.trans (le_max_left _ _)) (le_max_right _ _)).2 _ (pow_mem (ρ false T).2 k) (finrankEqSubmodule k)).1
    · rintro _ ⟨γ, -, rfl⟩
      simpa only [cjImpl] using hl γ

theorem existsAddSubgroup_3 (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (colLeSpan : ContainsSpecialLinearCardCondition) (D : Dt) : ∃ c : ℕ, ∀ (𝒯 : Set (Bool → MatrixMvPolynomialCondition D.n ℝ)) (B : ℝ), 2 ≤ B → ∀ s ∈ 𝒯, ∀ τ ∈ 𝒯,
    ∀ U N v U' (N' : ℕ), LieValuationPrimesCondition_3 D U (s false) → D.AddSubmonoidFormIsHomogeneousData U N v → addSubgroupInProof_2 𝒯 v (s false) → LieValuationPrimesCondition_3 D U' (τ false) → D.MatrixSubmoduleCondition U' N' → (N' : ℝ) ≤ B →
      D.SubSubmoduleCondition U' (s false) → MatrixDerivationCondition D (s false) (B ^ c) := by
  obtain ⟨c, colLeSpan⟩ := colLeSpan D
  refine ⟨2 * c, fun 𝒯 B hB s hs τ hτ U N v U' N' ha p ⟨V, W, k2Impl, ne, k1Impl, k4, inlEqMvPolynomial, z⟩ ha' hd hN hn => ?_⟩
  have analyticAtGtPolynomial : ∀ {U y}, D.SubSubmoduleCondition U y → D.IntegralIdentityLogCondition (matrixInProof_96 D U U) y := fun o => ⟨o.1, subMatrix_2, submoduleIff_32.2 o.2.2⟩
  have pf := ((dimInProof_2 D V _).2 k2Impl).2.1
  have m1 : V ≤ D.subDep (s false) := k2Impl.2 _ (subDep_2 hn.1).2.1 ((inf_le_inf_right _ fun a m =>
    submoduleIff_32.2 ((spanInsertIffSubmodule p (submoduleSpanInduction ha.1) _).1 (z a m))).trans (valuationBound_6 ha.1 ha.2))
  have o' := submoduleSpanInduction ha'.1
  have m0 := (((dimInProof_3 D U' _ o').2.1 _ (submoduleSpanInduction (analyticAtGtPolynomial o')) fun _ m => ⟨m.1, submoduleBound (fun a q => submoduleIffMul.2 fun b r => o'.2.1 b r a q) m.2⟩).2
    (Nat.div_le_div_right (Submodule.finrank_mono (le_inf (valuationBound_6 ha'.1 o'.2.1) inf_le_right)))).ge
      ⟨hn.1, sub_mem (analyticAtGtPolynomial hn).2.2 (analyticAtGtPolynomial o').2.2⟩
  have prodEqMul : V ≤ U' := m1.trans (sInf_le ⟨o'.2.1, sub_add_cancel (s false) (τ false) ▸ add_mem m0.2 ha'.1.2.2⟩)
  have maxLeMaxRightMap : D.subDep (τ false) ≤ matrixInProof_96 D W W := sInf_le (analyticAtGtPolynomial (inlEqMvPolynomial τ hτ)).2
  obtain ⟨M, n1, n2Impl⟩ := colLeSpan U' V _ N' hn k2Impl.1 prodEqMul (fun z q => wMembership_9 pf le_rfl fun a h => wLeMatrix k2Impl (inlEqMvPolynomial s hs) k1Impl k4
    (wMembership_9 pf k1Impl (fun a h => maxLeMaxRightMap (ha'.2 z q a (prodEqMul h))) a h)) pf hd
  refine ⟨V, M, ne, k2Impl, m1, n2Impl, (Nat.cast_le.2 n1).trans ?_⟩
  push_cast
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) c

end PureShimura.MonodromyBounds.CommuteFourTheory
