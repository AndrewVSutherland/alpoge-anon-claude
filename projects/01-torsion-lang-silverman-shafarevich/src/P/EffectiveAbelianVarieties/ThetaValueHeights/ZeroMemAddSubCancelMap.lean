import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.ThetaValueHeights.HomComp

namespace ExplicitAbelianVarieties.ThetaHeights.AddSubgroupActionCondition

open ThetaCharacteristics.K ChartsAndUniformization Matrix SubgroupRingAutMatrixActionData

variable {g k q r : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : SubgroupRingAutMatrixActionData g k Γ} {σ : Γ} {F F' : V (Fin g) → ℂ}

theorem subIdentity_88 (Ω : Matrix (Fin g) (Fin g) ℂ) (x y : V (Fin g)) : mapsToIdentity Ω (x - y) = mapsToIdentity Ω x - mapsToIdentity Ω y := by
  have c (u v : Fin g → ℝ) : ofRealIdentity (u - v) = ofRealIdentity u - ofRealIdentity v := funext fun i => by simp [ofRealIdentity]
  simp only [mapsToIdentity, Prod.fst_sub, Prod.snd_sub, c, mulVec_sub]
  abel

theorem addEqSym_9 (h : ActionCondition X.Ω X.lattice q F) {l : ZmultiplesCarrier (Fin g)} (hl : l ∈ X.lattice)
    (x : V (Fin g)) : F (x + existsEncArr l) = (ex ((q : ℝ) * sym (existsEncArr l) x))⁻¹ * F x := by
  rw [← congrFun (h.2 l hl) x, algebraicIndependentEqZero, inv_mul_cancel_left₀ (SpanBoundArithmeticActionCondition.valueNeZero _)]

theorem actionInProof_11 (r₀ : r ≠ 0) (hr : Even r) (h : ActionCondition X.Ω X.lattice (r ^ 2) F)
    (h' : ActionCondition X.Ω X.lattice (r ^ 2) F') (c : ActionCondition_2 (σ⁻¹).1 (X.action σ⁻¹) F F') :
    ActionCondition_2 σ.1 (X.action σ) F' F := by
  obtain ⟨F'', h'', c'⟩ := existsLatticeAction σ r₀ hr h'
  have t := actionF h' h'' c c'
  rw [mul_inv_cancel] at t
  rwa [fIdentity_6 h'' h t (actionInProof_7 h)] at c'

theorem supportIdentity_3 (r₀ : r ≠ 0) (hr : Even r) (h : ActionCondition X.Ω X.lattice (r ^ 2) F') :
    ∃ F, ActionCondition X.Ω X.lattice (r ^ 2) F ∧ ActionCondition_2 σ.1 (X.action σ) F F' := by
  obtain ⟨F, hF, c⟩ := existsLatticeAction σ⁻¹ r₀ hr h
  exact ⟨F, hF, actionInProof_11 r₀ hr h hF c⟩

theorem latticeIffHl {a a' p p' : V (Fin g)} (h : X.ArithmeticAbelianHeightsCondition_4 σ a a') (hp : p ∈ X.addSubgroupInProof_3)
    (hp' : p' ∈ X.addSubgroupInProof_3) : X.ArithmeticAbelianHeightsCondition_4 σ (a + p) (a' + p') := by
  obtain ⟨l, hl, rfl⟩ := ExplicitAbelianVarieties.SubgroupRingAutMatrixActionData.latticeIff.1 hp
  obtain ⟨l', hl', rfl⟩ := ExplicitAbelianVarieties.SubgroupRingAutMatrixActionData.latticeIff.1 hp'
  intro r r₀ hr
  obtain ⟨κ, infinitePlaceInProof, hκ⟩ := h r r₀ hr
  refine ⟨σ.1 (ex (((r ^ 2 : ℕ) : ℝ) * sym (existsEncArr l) a))⁻¹ * κ * ex (((r ^ 2 : ℕ) : ℝ) * sym (existsEncArr l') a'),
    mul_ne_zero (mul_ne_zero ((map_ne_zero _).2 (inv_ne_zero (SpanBoundArithmeticActionCondition.valueNeZero _))) infinitePlaceInProof) (SpanBoundArithmeticActionCondition.valueNeZero _),
    fun F F' hF hF' c => ?_⟩
  rw [addEqSym_9 hF hl, addEqSym_9 hF' hl', map_mul, hκ F F' hF hF' c, map_inv₀,
    mul_assoc _ (ex _) _, mul_inv_cancel_left₀ (SpanBoundArithmeticActionCondition.valueNeZero _), mul_assoc]

theorem subMemAddSubgroup_4 (hE : SubmoduleSpanCondition_11) {b a' b' : V (Fin g)} (h : X.ArithmeticAbelianHeightsCondition_4 σ b a') (h' : X.ArithmeticAbelianHeightsCondition_4 σ b b') :
    b' - a' ∈ X.addSubgroupInProof_3 := by
  obtain ⟨m, ψ, f, Λ, span, emb, hSpanEmb, hψ⟩ := hE _ _ _ X
  obtain ⟨κ, infinitePlaceInProof, hκ⟩ := h 16 (by norm_num) (by decide)
  obtain ⟨μ, μ₀, hμ⟩ := h' 16 (by norm_num) (by decide)
  have form (i : Fin m) : ActionCondition X.Ω X.lattice (16 ^ 2) (ψ i) := by
    have : ψ i ∈ submoduleInProof_79 X.Ω X.lattice (16 ^ 2) := span ▸ Submodule.subset_span ⟨i, rfl⟩
    exact this
  have prop : (ψ · a') = (μ / κ) • (ψ · b') := funext fun i => by
    obtain ⟨F, hF, c⟩ := supportIdentity_3 (r := 16) (σ := σ) (by norm_num) (by decide) (form i)
    have e := (hκ F (ψ i) hF (form i) c).symm.trans (hμ F (ψ i) hF (form i) c)
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination e
  obtain ⟨ν, measureInProof_22, hν⟩ := hψ a'
  obtain ⟨ν', hAction_4, hν'⟩ := hψ b'
  have fib : mapsToIdentity X.Ω a' - mapsToIdentity X.Ω b' ∈ Λ := (emb.fibre _ _).1 ⟨ν⁻¹ * (μ / κ) * ν', by
    rw [mul_smul, mul_smul, ← hν', ← prop, hν, inv_smul_smul₀ measureInProof_22]⟩
  rw [← subIdentity_88, hSpanEmb] at fib
  simpa using neg_mem fib

theorem aevalAevalEqEvalEval {a a' : ZmultiplesCarrier (Fin g)} (q : ℕ) (ha : X.action σ a = a') : ∃ c : ℂ, c ≠ 0 ∧ ∀ F F',
    ActionCondition X.Ω X.lattice q F' → ActionCondition_2 σ.1 (X.action σ) F F' → σ.1 (F (existsEncArr a)) = c * F' (existsEncArr a') := by
  obtain ⟨n, n₀, hn⟩ := X.nNeAddSubgroup a
  have m₁ : 2 * n ≠ 0 := mul_ne_zero two_ne_zero n₀
  obtain ⟨a'', h⟩ := relativeInequalityAtGtInl (X := X) σ m₁ a
  have h₁ := MatrixAlgCondition.actionInProof m₁ (one_dvd _) h
  rw [MatrixAlgCondition, Nat.cast_one, inv_one, one_smul, one_smul, ha] at h₁
  obtain ⟨l, hl, rfl⟩ : ∃ l ∈ X.lattice, a'' = a' + l := ⟨_, QuotientAddGroup.eq.1 h₁, (add_neg_cancel_left _ _).symm⟩
  refine ⟨(ex ((q : ℝ) * sym (existsEncArr l) (existsEncArr a')))⁻¹, inv_ne_zero (SpanBoundArithmeticActionCondition.valueNeZero _), fun F F' h' c => ?_⟩
  rw [oneNeZeroOneSmulEq h' c n₀ hn h, addIdentity_32, addEqSym_9 h' hl]

end ExplicitAbelianVarieties.ThetaHeights.AddSubgroupActionCondition

namespace ExplicitAbelianVarieties.ThetaHeights

open ThetaCharacteristics.K SubgroupRingAutMatrixActionData AddSubgroupActionCondition

theorem zeroMemAddSubCancelMap : SubmoduleSpanCondition_11 → AddSubgroupActionCondition := by
  intro hE g k Γ X σ
  refine ⟨fun a a' b b' h hb => ⟨fun h' => ?_, fun hp => ?_⟩, fun a a' e r r₀ hr => ?_, fun a a' h r r₀ hr => ?_⟩
  · have s := latticeIffHl h hb (zero_mem _)
    rw [add_sub_cancel, add_zero] at s
    exact subMemAddSubgroup_4 hE s h'
  · have s := latticeIffHl h hb hp
    rwa [add_sub_cancel, add_sub_cancel] at s
  · obtain ⟨c, c₀, hc⟩ := aevalAevalEqEvalEval (r ^ 2) e
    exact ⟨c, c₀, fun F F' _ h' cjImpl => hc F F' h' cjImpl⟩
  · obtain ⟨κ, infinitePlaceInProof, hκ⟩ := h r r₀ hr
    refine ⟨(σ⁻¹).1 κ⁻¹, (map_ne_zero _).2 (inv_ne_zero infinitePlaceInProof), fun F F' hF hF' c => ?_⟩
    have e := hκ F' F hF' hF (actionInProof_11 r₀ hr hF hF' c)
    have e' : F a' = κ⁻¹ * σ.1 (F' a) := by rw [e, inv_mul_cancel_left₀ infinitePlaceInProof]
    rw [e', map_mul]
    congr 1
    show σ.1.symm (σ.1 (F' a)) = F' a
    exact σ.1.symm_apply_apply _

end ExplicitAbelianVarieties.ThetaHeights
