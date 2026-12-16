import P.IntegralShimuraModels.MaximalSpecialFiniteness.IsHomogeneousAevalCondition
import P.IntegralShimuraModels.IntegralExpansions.UnderLiftComp

set_option autoImplicit false
namespace PureShimura.NumberFieldValuationCondition_2
open PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions PureShimura.HeckeFrobenius
variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {A A' : Subgroup T.G} {x y z : T.X} {g : T.G}

theorem isSymmInProof (h : m.expSym V A x y) : m.expSym V A y x := ⟨h.2.1, h.1, fun f a => (Valuation.map_sub_swap _ _ _).trans_lt (h.2.2 f a)⟩
theorem expSym_2 (h : m.expSym V A x y) (k : m.expSym V A y z) : m.expSym V A x z := ⟨h.1, k.2.1, fun f a =>
  sub_add_sub_cancel (T.ev x f) (T.ev y f) _ ▸ Valuation.map_add_lt _ (h.2.2 f a) (k.2.2 f a)⟩
theorem evalIdentity_44 {f : T.R} (a : g ∈ A) (b : f ∈ T.aevalEqU A) : T.ev (g • x) f = T.ev x f := by rw [← T.algebraicNumbersIdentity g f x, b g a]
theorem expSym_39 (l : g ∈ m.Γ) (a : g ∈ A) (h : m.expSym V A x y) : m.expSym V A (g • x) y := ⟨h.1.smul l, h.2.1, fun f b => by
  rw [evalIdentity_44 a (m.valuationBound_12.1 b).1]; exact h.2.2 f b⟩
theorem expSym_21 (i : m.subsemiringDep V m g) (l : ∀ a ∈ A', g * a * g⁻¹ ∈ A) (h : m.expSym V A' x y) : m.expSym V A (g • x) (g • y) :=
  ⟨(i.2 x).2 h.1, (i.2 y).2 h.2.1, fun f b => by
    rw [← inv_inv g, ← smulInvSmulMulIdentityEq, ← smulInvSmulMulIdentityEq]
    refine h.2.2 _ (m.valuationBound_12.2 ⟨fun a c => ?_, (m.valuationBound_12.1 ((i.1 _).1 ((fIdentity_3 g f).symm ▸ m.valuationBound_12.2
      ⟨fun a c => (m.valuationBound_12.1 b).1 a (bot_le (a := A) c), (m.valuationBound_12.1 b).2⟩))).2⟩)
    rw [← mulIdentity_26, show a * g⁻¹ = g⁻¹ * (g * a * g⁻¹) by group, mulIdentity_26, (m.valuationBound_12.1 b).1 _ (l a c)]⟩
theorem rationalPointSmul (h : m.RationalPointInProof AlgebraicNumbersImpl x) (g : T.G) : m.RationalPointInProof AlgebraicNumbersImpl (g • x) := fun i => by
  rw [← inv_inv g, ← smulInvSmulMulIdentityEq]; exact mem_algebraicClosure_iff.2 (AlgebraicNumbersMatrixIntermediate.isAlgebraicInProof_3 h _)
theorem conjEqOverSpec {s : ℂˣ} (h : s • g • x = x) (η : T.G) : s • g • η • x = (g * η * g⁻¹) • x := by
  conv_rhs => rw [← h, T.mvPolynomialNeAeval, ← mul_smul, inv_mul_cancel_right, mul_smul]

theorem den (aMemIntermediateField : ProConditionFamCondition_2) (wd : SupportMonomialCondition_2) : IsAlgClosedMvPolynomialCondition_2 := by
  intro T m m' V p κ κ' _ _ r r' g1 g2 r1 r2 cp x s δ Φ φ Δ 𝒦 𝒥 isHomogeneousIdentity rtImpl mvPolynomialIff gp ixImpl lv
  have le : m.Γ ≤ Δ := gp.inf.ge.trans inf_le_left
  have le' : m.Γ ≤ 𝒦 := gp.inf.ge.trans inf_le_right
  obtain ⟨analyticAtGtPolynomial, finrankEqProd⟩ := gp.inlEqMvPolynomial
  refine (aMemIntermediateField T m m' V p κ κ' r r' g1 g2 r1 r2 x s δ Φ φ Δ isHomogeneousIdentity rtImpl mvPolynomialIff le fun i η a =>
    ⟨((gp.fixedFieldMemIcc i η a).1 0).imp fun _ b => ⟨b.1.1, b.2⟩, (gp.fixedFieldMemIcc i η a).2⟩).resolve_right fun ⟨i, N, n0, h⟩ => ?_
  obtain ⟨η, a, b⟩ := gp.factorialBound i N n0
  choose! c c1 c2 using fun η a => (gp.fixedFieldMemIcc i η a).1 0
  obtain ⟨e, e0, e1⟩ : ∃ e : ℕ → T.G, e 0 = η ∧ ∀ k, e (k + 1) = δ i * (c (e k) * e k) * (δ i)⁻¹ :=
    ⟨fun k => (fun η => δ i * (c η * η) * (δ i)⁻¹)^[k] η, rfl, fun k => Function.iterate_succ_apply' _ k η⟩
  have e2 : ∀ k, e k ∈ Δ ∧ e k * δ i ^ k * η⁻¹ ∈ 𝒦 := fun k => by
    induction k with
    | zero => exact ⟨e0 ▸ a, by simp [e0]⟩
    | succ k ih => exact ⟨e1 k ▸ c2 _ ih.1, by
        rw [e1, show δ i * (c (e k) * e k) * (δ i)⁻¹ * δ i ^ (k + 1) * η⁻¹ = δ i * c (e k) * (e k * δ i ^ k * η⁻¹) by rw [pow_succ']; group]
        exact mul_mem (mul_mem (gp.mem i) (le' (c1 _ ih.1).1)) ih.2⟩
  have h := h e (fun k => c (e k)) fun k => ⟨(e2 k).1, (c1 _ (e2 k).1).1, e1 k⟩
  obtain ⟨a', b'⟩ := e2 N
  rw [e0] at h
  generalize e N = η' at h a' b'
  obtain ⟨j₁, s1⟩ := gp.submoduleInProof_42 _ (inv_mem a') 0
  obtain ⟨j₂, s2⟩ := gp.submoduleInProof_42 _ a j₁
  obtain ⟨M, m0, s3Impl⟩ := gp.fin j₂
  obtain ⟨j₃, s4Impl⟩ := gp.int _ a _ (inv_mem a') M m0
  obtain ⟨j₄, cardGt⟩ := gp.submoduleInProof_42 _ (inv_mem a') (max j₃ j₂)
  obtain ⟨K, π, w, -, valuationLtOne⟩ := g1.2
  obtain ⟨γ, t1, t2⟩ := valuationLtOne.existsExpSym_6 ⟨(lv j₄).1.1, (lv j₄).1.2.1, (lv j₄).1.2.2⟩ (isSymmInProof h)
  have t3Impl := expSym_21 (A := m.Γ ⊓ 𝒥 (max j₃ j₂)) (A' := m.Γ ⊓ 𝒥 j₄) (mvPolynomialIff _ (inv_mem a')).1 (fun d q => ⟨gp.inf.le
    ⟨Δ.mul_mem (Δ.mul_mem (inv_mem a') (le q.1)) (inv_mem (inv_mem a')), (finrankEqProd _).1 (cardGt d q.2)⟩, cardGt d q.2⟩) t2
  rw [inv_smul_smul, ← mul_smul, ← mul_smul] at t3Impl
  have univPiFinset := Δ.mul_mem (Δ.mul_mem (inv_mem a') (le t1)) a
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = η'⁻¹ * γ * η := ⟨_, rfl⟩
  rw [← hσ] at t3Impl univPiFinset
  obtain ⟨l1, l2Impl⟩ := lv (max j₃ j₂)
  obtain ⟨n1, n2Impl⟩ := finrankEqProd (max j₃ j₂)
  have fr := fun g y (a : g ∈ m.Γ) c => (valuationLtOne.vEqAlgebraicIndependent (x := y) g1.1 l1.1 l1.2.1 l2Impl a c).2
  have u : η * ((δ i ^ N)⁻¹ * σ) * η⁻¹ ∈ 𝒦 := by
    rw [show η * ((δ i ^ N)⁻¹ * σ) * η⁻¹ = (η' * δ i ^ N * η⁻¹)⁻¹ * γ by rw [hσ]; group]
    exact mul_mem (inv_mem b') (le' t1)
  have := s4Impl γ t1 σ hσ (fun i => analyticAtGtPolynomial (le_max_left j₃ j₂) ?_) i N u
  · refine b ?_
    rw [show η * δ i ^ N * η⁻¹ = η * σ * η⁻¹ * (η * ((δ i ^ N)⁻¹ * σ) * η⁻¹)⁻¹ by group]
    exact mul_mem ((finrankEqProd _).1 (s2 _ (analyticAtGtPolynomial (le_max_right j₃ j₂) (fr _ _ (gp.inf.le ⟨univPiFinset, this⟩) t3Impl)))) (inv_mem u)
  have k : ∀ n : ℕ, ∃ τ ∈ Δ, m.expSym V (m.Γ ⊓ 𝒥 (max j₃ j₂)) (τ • x) x ∧ τ * (δ i ^ n * σ * (δ i ^ n)⁻¹)⁻¹ ∈ 𝒥 (max j₃ j₂) := fun n => by
    induction n with
    | zero => exact ⟨σ, univPiFinset, t3Impl, by simp⟩
    | succ n ih =>
      obtain ⟨τ, v1, v2, v3⟩ := ih
      obtain ⟨d, d1, d2⟩ := (gp.fixedFieldMemIcc i τ v1).1 (max j₃ j₂)
      have f := (isHomogeneousIdentity.fix.2 i).1
      have := wd T m m' V p κ κ' r r' g1 g2 r1 r2 cp _ _ _ _ _ ((d * τ) • x) x (isHomogeneousIdentity.pf i) (ixImpl i) l1 l2Impl
        (fun a q o => ⟨o, n2Impl _ (gp.mem i) a q.2⟩) (rationalPointSmul rtImpl _) rtImpl (mul_smul d τ x ▸ expSym_39 d1.1 d1 v2)
        (conjEqOverSpec f _ ▸ ((mvPolynomialIff _ d2).1.2 x).2 isHomogeneousIdentity.fix.1) (f.symm ▸ isHomogeneousIdentity.fix.1)
      rw [conjEqOverSpec f, f] at this
      refine ⟨_, d2, this, ?_⟩
      rw [show δ i * (d * τ) * (δ i)⁻¹ * (δ i ^ (n + 1) * σ * (δ i ^ (n + 1))⁻¹)⁻¹ =
        δ i * (d * (τ * (δ i ^ n * σ * (δ i ^ n)⁻¹)⁻¹)) * (δ i)⁻¹ by rw [pow_succ']; group]
      exact n2Impl _ (gp.mem i) _ (mul_mem d1.2 v3)
  obtain ⟨τ, v1, v2, v3⟩ := k M
  have := fr (τ * σ⁻¹) (σ • x) (gp.inf.le ⟨Δ.mul_mem v1 (inv_mem univPiFinset), by
    rw [show τ * σ⁻¹ = τ * (δ i ^ M * σ * (δ i ^ M)⁻¹)⁻¹ * δ i ^ M * (η'⁻¹ * (γ * (η * (δ i ^ M)⁻¹ * η⁻¹) * γ⁻¹) * η'⁻¹⁻¹) by
      rw [hσ]; group]
    exact 𝒦.mul_mem (𝒦.mul_mem (n1 v3) (pow_mem (gp.mem i) M)) ((finrankEqProd 0).1 (s1 _ ((finrankEqProd _).2 _ (le' t1) _ (s2 _ (inv_mem (s3Impl i))))))⟩)
    (by rw [← mul_smul, inv_mul_cancel_right]; exact expSym_2 v2 (isSymmInProof t3Impl))
  rw [show δ i ^ M * σ * (δ i ^ M)⁻¹ * σ⁻¹ = (τ * (δ i ^ M * σ * (δ i ^ M)⁻¹)⁻¹)⁻¹ * (τ * σ⁻¹) by group]
  exact mul_mem (inv_mem v3) this

end PureShimura.NumberFieldValuationCondition_2
