import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.SubmonoidClosureMonoidHom
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas.G
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem arithmeticActionIdentity (l2Impl : TendstoFilterCondition) (β α : submoduleAddSubmonoid g) {τ : Pt g} (h : τ ∈ pNeEval g) : arithmeticActionImpl (β * α).1 τ = arithmeticActionImpl β.1 (arithmeticActionImpl α.1 τ) := by
  obtain ⟨a1, a2, -, a4Impl⟩ := l2Impl g
  rw [a1, a1, a1, Submonoid.coe_mul, mulIdentity_12]
  exact ((a4Impl _ (a2 α).1).2 τ h).2.2 _ (a2 β).1
theorem arithmeticActionEqEval (l2Impl : TendstoFilterCondition) (τ : Pt g) : arithmeticActionImpl (1 : submoduleAddSubmonoid g).1 τ = τ := by
  rw [(l2Impl g).1, show derivationInProof (1 : submoduleAddSubmonoid g).1 = 1 from castMatrixEqOne (R := ℚ)]; exact ((l2Impl g).2.2.1 τ).1
theorem mulIdentity_186 {G : Type} [Group G] (α : submoduleAddSubmonoid g) (ρ : G →* submoduleAddSubmonoid g) (γ : G) : mulAutConj α ρ γ = α * ρ γ * α⁻¹ := rfl
theorem ncardLeNcardToFiniteMap {G : Type} [Group G] {K c c' : ℕ} {p q : G → Prop} (h : ∀ γ, p γ → q γ) (hc : c ≤ c') :
    ArithmeticSubmoduleMatrixCondition K c q → ArithmeticSubmoduleMatrixCondition K c' p := fun ⟨w, hw⟩ =>
  ⟨w, fun γ => (Set.ncard_le_ncard (fun _ hj => h _ hj) (Set.toFinite _)).trans ((hw γ).trans hc)⟩
theorem sizeInProof_2 {τ : Pt g} {Y Y' : ℝ} (h : Y ≤ Y') : MatrixDerivationCondition τ Y → MatrixDerivationCondition τ Y' :=
  fun ⟨n, N, a, b, c, d, e⟩ => ⟨n, N, a, b, c, d, e.trans h⟩
theorem up {W : ℝ} (hW : 2 ≤ W) {c c' : ℕ} (h : c ≤ c') : (W + 1) ^ c ≤ W ^ (2 * c') := by
  rw [pow_mul]
  exact (pow_le_pow_left₀ (by linarith) (by nlinarith) c).trans (pow_le_pow_right₀ (by nlinarith) h)
theorem expBound_27 {Y : ℝ} (h : 2 ≤ Y) : 2 ≤ Real.exp Y := by linarith [Real.add_one_le_exp Y]
theorem atTopInProof_21 {x : DerivationConstLinOrdCases g ℤ} (h : Dv 4 (x - 1)) : ∃ z : DerivationConstLinOrdCases g ℤ, x = 1 + 4 • z := by
  choose z hz using h
  refine ⟨of z, eq_add_of_sub_eq' ?_⟩
  ext a b; rw [hz]; simp
theorem matrixInProof_174 {G : Type} [Group G] (σ σ' : G →* submoduleAddSubmonoid g) (h : ∀ γ, CoreCondition 4 (σ γ).1 1) (h' : ∀ γ, CoreCondition 4 (σ' γ).1 1)
    (y : DerivationConstLinOrdCases g ℤ) : SubmonoidCondition_2 fun γ => kroneckerMapCast_2 (σ γ) * y * kroneckerMapCast_2 (σ' γ)⁻¹ := fun γ => by
  obtain ⟨p, hp⟩ := atTopInProof_21 (oneKroneckerOneMatrix _ (h γ))
  obtain ⟨q, hq⟩ := atTopInProof_21 (oneKroneckerOneMatrix _ (coreCondition_10 _ (h' γ)))
  refine ⟨(AddMonoidHom.mulRight (1 + 4 • q)).comp (AddMonoidHom.mulLeft p) + AddMonoidHom.mulRight q, fun δ => ?_⟩
  simp only [map_mul, _root_.mul_inv_rev, mulIdentity_89, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.coe_mulLeft, AddMonoidHom.coe_mulRight]
  rw [hp, hq]
  noncomm_ring

theorem fin (aevalEqSpan : SubmonoidCondition) (gp : IsHomogeneousAevalCondition) (g c₁ c₂ : ℕ) : ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* submoduleAddSubmonoid g) (A : Set G)
    (y : DerivationConstLinOrdCases g ℤ) (Y : ℝ) (K m : ℕ), Submonoid.closure A = ⊤ → (∀ γ, CoreCondition 4 (σ γ).1 1) → (∀ γ, CoreCondition 4 (σ' γ).1 1) →
    2 ≤ Y → 2 ≤ Real.exp Y ^ c₁ → Bd (Real.exp Y ^ c₁) y → submoduleInProof_7 σ A (Real.exp Y ^ c₁) → submoduleInProof_7 σ' A (Real.exp Y ^ c₁) → 0 < m →
    (m : ℝ) ≤ (Real.exp Y ^ c₁) ^ c₂ → ∃ mulIdentity : ℕ, 0 < mulIdentity ∧ (mulIdentity : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime →
      ¬ l ∣ mulIdentity → ∀ v v' : DerivationConstLinOrdCases g ℤ, ((∀ γ, Dv l (kroneckerMapCast_2 (σ γ) * y * kroneckerMapCast_2 (σ' γ)⁻¹ * v - v' * (kroneckerMapCast_2 (σ γ) * y * kroneckerMapCast_2 (σ' γ)⁻¹))) →
        l ∣ m) → ArithmeticSubmoduleMatrixCondition K c fun γ => Dv l (kroneckerMapCast_2 (σ γ) * y * kroneckerMapCast_2 (σ' γ)⁻¹ * v - v' * (kroneckerMapCast_2 (σ γ) * y * kroneckerMapCast_2 (σ' γ)⁻¹)) := by
  obtain ⟨c₃, aevalEqSpan⟩ := aevalEqSpan g
  obtain ⟨c₄, gp⟩ := gp g
  obtain ⟨c, hc⟩ := powBoundInProof_26 (c₁ * c₂ + c₁ * (c₃ + 1)) (c₄ + 1)
  refine ⟨c + c₄, fun G _ σ σ' A y Y K m gen f f' hY hB hy s s' m1 prodEqMul => ?_⟩
  obtain ⟨b, -⟩ := aevalEqSpan G σ σ' A y _ hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  obtain ⟨mulIdentity, n1, n2Impl, toNNRealSubmodule⟩ := gp G _ A K ((Real.exp Y ^ c₁) ^ (c₃ + 1)) gen (matrixInProof_174 σ σ' f f' y) (hB.trans (bLePow_2 hB _))
    fun k γ hw => xLePow (b k γ hw).1
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  refine ⟨m * mulIdentity, Nat.mul_pos m1 n1, ?_, fun l hl hd v v' h => ?_⟩
  · have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have hW : 2 ≤ Y + K := by linarith
    rw [Nat.cast_mul]
    refine (mul_le_mul prodEqMul n2Impl (by positivity) (by positivity)).trans ?_
    simp only [← pow_mul, ← pow_add]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 (le_trans ?_ ((hc _ hW).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c₄))))
    have h1 : ((K : ℝ) + 2) ^ c₄ ≤ (Y + K) ^ c₄ := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : 1 ≤ (Y + K) ^ c₄ := one_le_pow₀ (by linarith)
    push_cast
    rw [pow_succ, ← mul_assoc]
    refine mul_le_mul ?_ (by linarith) (by linarith) (by positivity)
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) h2) (mul_le_mul_of_nonneg_left h1 (by positivity))
  · refine (toNNRealSubmodule l hl (fun k => hd (k.mul_left _)) (AddMonoidHom.mulRight v - AddMonoidHom.mulLeft v')).elim
      (fun k => (hd ((h k).mul_right _)).elim) (ncardLeNcardToFiniteMap (fun _ k => k) (by omega))

theorem cardDistinct (en : SubfieldAddSubmonoidCondition) (genIdentity : ExpLieCondition) (g c₀ : ℕ) : ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* submoduleAddSubmonoid g) 𝒯 A a τ₀ (Y : ℝ),
    TwoFamGenSymData c₀ ρ 𝒯 A a τ₀ Y → Bd (Real.exp Y) (ofRealIdentity (τ₀ false)) → ∀ s ∈ 𝒯, ∀ 𝔥, LieValuationPrimesCondition_3 𝔥 (s false) →
    Core (ρ false) 𝔥 (s false) → MatrixDerivationCondition (s false) (Y ^ c) := by
  obtain ⟨c₁, en⟩ := en g
  obtain ⟨c₂, genIdentity⟩ := genIdentity g c₀
  refine ⟨(c₂ + 2) * c₁, fun G _ ρ 𝒯 A a τ₀ Y D hb s hs 𝔥 ha hc => ?_⟩
  obtain ⟨τ, hτ, lieInProof_140, N, h1, h2, h3, h4⟩ := genIdentity G ρ 𝒯 A a τ₀ Y D hb
  refine sizeInProof_2 ?_ (en G ρ 𝒯 𝔥 lieInProof_140 N D.evalEqZero_3 s hs τ hτ ha hc h1 h2 (h4 s hs))
  have hY := D.two
  have h5 : 1 ≤ Y ^ c₂ := one_le_pow₀ (by linarith)
  have h6Impl : 4 ≤ Y ^ 2 := by nlinarith
  rw [pow_mul, pow_add]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _

theorem sqrtBound (C : ℝ) (hC : 1 ≤ C) : ∃ c : ℕ, ∀ E : ℝ, 2 ≤ E → E ≤ E ^ c ∧ C * (E * (E * E)) * E ≤ E ^ c ∧
    C * E * E ≤ E ^ c ∧ 2 * (C * E * E + 1) ≤ E ^ c := by
  obtain ⟨c, hc⟩ := powBoundInProof_26 C 4
  refine ⟨c, fun E hE => ?_⟩
  have h := hc E hE
  have h1 : 4 ≤ E * E := by nlinarith
  have h2 : E * E ≤ C * E * E := by nlinarith
  have h3 : C * E * E * 4 ≤ C * E ^ 4 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem valuationLtPow : UniqCondition_3 := fun l2Impl dimInProof_5 valuationEqOne_5 _ aevalEqSpan t3Impl gp r2 en genIdentity matrixEqArithmeticAction_2 g c₀ => by
  obtain ⟨C, hC, valuationEqOne_5⟩ := valuationEqOne_5 g
  obtain ⟨_, -, t3Impl⟩ := t3Impl g
  obtain ⟨c₁, sz⟩ := sqrtBound C hC
  obtain ⟨c₂, r2⟩ := r2 g
  obtain ⟨c₃, fin⟩ := fin aevalEqSpan gp g c₁ c₂
  obtain ⟨c₄, cardDistinct⟩ := cardDistinct en genIdentity g c₀
  refine ⟨2 * (c₃ + c₄), fun G _ ρ 𝒯 A a τ₀ Y α T 𝔥 N v K D hb s hs ha hp hN hT t1 t2 hDLeMax => ?_⟩
  have D' := (matrixEqArithmeticAction_2 g).1 c₀ G ρ 𝒯 A a τ₀ Y (fun _ => α) D
  obtain ⟨g1, g2⟩ := (matrixEqArithmeticAction_2 g).2 α _ ha.1.1
  obtain ⟨lieInProof_140, hc, ha'⟩ := g2 𝔥 ha
  have hp' := (t3Impl 𝔥 _ N v ((dimInProof_5 g _).2.1 𝔥 ha.1).1 hp).2.2.2.2 α lieInProof_140 hc
  have hY := D.two
  have le : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
  have hE := expBound_27 D'.two
  obtain ⟨z1Impl, -, powMemAddSubmonoid, finCasesExacts⟩ := sz _ hE
  have m0 := D.evalEqZero_3.mem _ D.base.2.2.2.1 false
  have m1 := (toRIdentity l2Impl α m0).1
  have hb' := xLePow hb le
  have valuationLePow : ∀ γ : submoduleAddSubmonoid g, Eqv (Real.exp (Y + 1)) (arithmeticActionImpl α.1 (τ₀ false)) (arithmeticActionImpl γ.1 (arithmeticActionImpl α.1 (τ₀ false))) → _ := fun γ h =>
    (((valuationEqOne_5 _ m1).2.2.2 _ (toRIdentity l2Impl γ m1).1).2 _ (by linarith) h).2.2.2.2.2 _ γ rfl hb'
  have sh : submoduleInProof_7 (mulAutConj α (ρ false)) A (Real.exp (Y + 1) ^ c₁) := fun x hx =>
    ⟨xLePow (valuationLePow _ (D'.eq x hx false)).1 powMemAddSubmonoid, xLePow (valuationLePow _ (D'.eq x hx false)).2 powMemAddSubmonoid⟩
  have e : ∀ γ, (mulAutConj α (ρ false) γ).1 - 1 = α.1 * ((ρ false γ).1 - 1) * (α⁻¹).1 := fun γ => by
    rw [mul_sub, sub_mul, mul_one, mulEqOne_28]; rfl
  have traceEnd : Bd (Real.exp (Y + 1) ^ c₁) (kroneckerMapCast ((mulAutConj α (ρ false) T).1 - 1)) := by
    refine xLePow (matrixPowBound (normSubLeAddLeAdd (valuationLePow _ ?_).1 matrixInProof_122)) finCasesExacts
    have k := (((valuationEqOne_5 _ m0).2.2.2 _ (toRIdentity l2Impl _ m0).1).2 _ (by linarith [expBound_27 hY]) hT).2.1 _ le
    have := (((valuationEqOne_5 _ m0).2.2.2 _ (toRIdentity l2Impl _ m0).1).2 _ (by linarith) k).2.2.2.1 α
    rwa [← arithmeticActionIdentity l2Impl _ _ m0, mulIdentity_186, inv_mul_cancel_right, arithmeticActionIdentity l2Impl _ _ m0]
  refine (r2 G _ _ A _ T lieInProof_140 N _ D'.evalEqZero_3 D.gen (hE.trans z1Impl) sh traceEnd (fun h => t1 ?_) ?_ ?_ _ ⟨s, hs, rfl⟩
    ((dimInProof_5 g _).2.1 lieInProof_140 ha'.1).1 hp' (hN.trans (le.trans z1Impl))).imp
    (fun h => g1 _ (sizeInProof_2 (up hY (by omega)) (cardDistinct G _ _ A _ _ _ D' hb' _ ⟨s, hs, rfl⟩ lieInProof_140 ha' h)))
    fun ⟨m, k1Impl, k2Impl, k3⟩ => ?_
  · simpa [mulIdentity_186] using h
  · rw [e]
    linear_combination (norm := noncomm_ring) α.1 * ((ρ false T).1 - 1) * mulEqOne_33 α * ((ρ false T).1 - 1) * (α⁻¹).1
      + α.1 * t2 * (α⁻¹).1
  · rw [e]
    have z : ∀ γ : submoduleAddSubmonoid g, castMatrix ℤ γ = γ.1 := fun γ => by ext; simp [castMatrix]
    have := transposeTransposeMul α _ hDLeMax
    rwa [castMatrixMatrix, z, z] at this
  · obtain ⟨mulIdentity, n1, n2Impl, toNNRealSubmodule⟩ := fin G _ _ A _ _ K m D.gen (D'.evalEqZero_3.four false) (D'.evalEqZero_3.four false) D'.two
      (hE.trans z1Impl) traceEnd sh sh k1Impl k2Impl
    refine ⟨mulIdentity, n1, n2Impl.trans (Real.exp_le_exp.2 ?_), fun l hl hd => ncardLeNcardToFiniteMap (fun γ h => ?_) (by omega)
      (toNNRealSubmodule l hl hd _ _ fun h => k3 l fun γ => by simpa only [mulIdentity_198] using h γ)⟩
    · rw [add_right_comm]; exact up (by linarith [K.cast_nonneg (α := ℝ)]) (by omega)
    · rw [mulIdentity_198, e, ← mulIdentity_179]
      convert matrixMulApply (matrixMulApply_2 (kroneckerMapCast_2 α) h) (kroneckerMapCast_2 α⁻¹) using 1
      generalize kroneckerMapCast ((ρ false (γ * T * γ⁻¹)).1 - 1) = x
      linear_combination (norm := noncomm_ring) kroneckerMapCast_2 α * x * mulEqOne_30 α * v * kroneckerMapCast_2 α⁻¹ - kroneckerMapCast_2 α * v * mulEqOne_30 α * x * kroneckerMapCast_2 α⁻¹

theorem wittVector_7 : ExpCondition_24 := fun l2Impl dimInProof_5 valuationEqOne_5 _ aevalEqSpan t3Impl gp traceEqZero r1 en genIdentity matrixEqArithmeticAction_2 g c₀ => by
  obtain ⟨C, hC, valuationEqOne_5⟩ := valuationEqOne_5 g
  obtain ⟨_, -, t3Impl⟩ := t3Impl g
  obtain ⟨c₁, sz⟩ := sqrtBound C hC
  obtain ⟨c₂, r1⟩ := r1 g
  obtain ⟨c₃, fin⟩ := fin aevalEqSpan gp g c₁ c₂
  obtain ⟨c₄, cardDistinct⟩ := cardDistinct en genIdentity g c₀
  refine ⟨2 * (c₃ + c₄), fun G _ ρ 𝒯 A a τ₀ Y α κ b 𝔥 N v K D hb s hs ha hp hN submoduleInProof_8 cl q0 q1Impl ne => ?_⟩
  let β : Bool → submoduleAddSubmonoid g := fun j => cond j (α * κ⁻¹) α
  have D' := (matrixEqArithmeticAction_2 g).1 c₀ G ρ 𝒯 A a τ₀ Y β D
  obtain ⟨g1, g2⟩ := (matrixEqArithmeticAction_2 g).2 α _ ha.1.1
  obtain ⟨lieInProof_140, hc, ha'⟩ := g2 𝔥 ha
  have hp' := (t3Impl 𝔥 _ N v ((dimInProof_5 g _).2.1 𝔥 ha.1).1 hp).2.2.2.2 α lieInProof_140 hc
  have hY := D.two
  have le : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
  have hE := expBound_27 D'.two
  have hEImpl : 1 ≤ Real.exp Y := by linarith [expBound_27 hY]
  obtain ⟨z1Impl, z2Impl, powMemAddSubmonoid, -⟩ := sz _ hE
  have m0 := D.evalEqZero_3.mem _ D.base.2.2.2.1
  have m1 := D'.evalEqZero_3.mem _ D'.base.2.2.2.1
  have mb' := (toRIdentity l2Impl α submoduleInProof_8).1
  have mk := (toRIdentity l2Impl κ submoduleInProof_8).1
  have evalIdentity : arithmeticActionImpl (α * κ⁻¹).1 (arithmeticActionImpl κ.1 b) = arithmeticActionImpl α.1 b := by rw [← arithmeticActionIdentity l2Impl _ _ submoduleInProof_8, inv_mul_cancel_right]
  have hb' := xLePow hb le
  have b1Impl := (((valuationEqOne_5 _ (m1 false)).2.2.2 _ mb').2 _ hEImpl ((((valuationEqOne_5 _ (m0 false)).2.2.2 _ submoduleInProof_8).2 _ hEImpl q0).2.2.2.1 α)).2.2.2.2.1
    _ hb
  have q2Impl := (((valuationEqOne_5 _ (m0 true)).2.2.2 _ mk).2 _ hEImpl q1Impl).2.2.2.1 (α * κ⁻¹)
  rw [evalIdentity] at q2Impl
  have b2Impl := xLePow ((((valuationEqOne_5 _ mb').2.2.2 _ (m1 true)).2 _ hEImpl
    (((valuationEqOne_5 _ (m1 true)).2.2.2 _ mb').2 _ hEImpl q2Impl).1).2.2.2.2.1 _ b1Impl)
    (show _ ≤ Real.exp (Y + 1) * (Real.exp (Y + 1) * Real.exp (Y + 1)) by gcongr)
  have valuationLePow : ∀ j, ∀ x ∈ A, ∀ B, Bd B (ofRealIdentity (valuationStrictBound β τ₀ j)) → _ := fun j x hx B h =>
    (((valuationEqOne_5 _ (m1 j)).2.2.2 _ (toRIdentity l2Impl _ (m1 j)).1).2 _ (by linarith) (D'.eq x hx j)).2.2.2.2.2 B _ rfl h
  have sh : ∀ j, submoduleInProof_7 (mulAutConj (β j) (ρ j)) A (Real.exp (Y + 1) ^ c₁) := by
    rintro (_ | _) x hx
    · exact ⟨xLePow (valuationLePow false x hx _ hb').1 powMemAddSubmonoid, xLePow (valuationLePow false x hx _ hb').2 powMemAddSubmonoid⟩
    · exact ⟨xLePow (valuationLePow true x hx _ b2Impl).1 z2Impl, xLePow (valuationLePow true x hx _ b2Impl).2 z2Impl⟩
  have hContinuousEqContinuousOfFinite : (fun _ => arithmeticActionImpl α.1 b) ∈ closure (valuationStrictBound β '' 𝒯) := by
    have co : ContinuousOn (valuationStrictBound β) {τ | ∀ j, τ j ∈ pNeEval g} := continuousOn_pi.2 fun j => by
      simp only [valuationStrictBound, (l2Impl g).1]
      exact ((l2Impl g).2.2.2 _ ((l2Impl g).2.1 _).1).1.comp (continuous_apply j).continuousOn fun τ h => h j
    have := ((co (fun j => cond j (arithmeticActionImpl κ.1 b) b) (by rintro (_ | _); exacts [submoduleInProof_8, mk])).mono
      D.evalEqZero_3.mem).mem_closure_image cl
    convert this using 1
    funext j
    cases j
    · rfl
    · exact evalIdentity.symm
  have hs' : valuationStrictBound β s ∈ valuationStrictBound β '' 𝒯 := ⟨s, hs, rfl⟩
  refine (r1 G _ _ A _ _ lieInProof_140 N _ ((traceEqZero g).2 G _ _ D'.evalEqZero_3).1 D.gen (hE.trans z1Impl) sh ⟨hContinuousEqContinuousOfFinite, fun _ => mb'⟩ _
    ⟨subset_closure hs', D'.evalEqZero_3.mem _ hs'⟩ ((dimInProof_5 g _).2.1 lieInProof_140 ha'.1).1 hp' (hN.trans (le.trans z1Impl)) fun h => ne ?_).imp
    (fun h => g1 _ (sizeInProof_2 (up hY (by omega)) (cardDistinct G _ _ A _ _ _ D' hb' _ hs' lieInProof_140 ha' h)))
    fun ⟨m, k1Impl, k2Impl, k3⟩ => ?_
  · have : arithmeticActionImpl (κ * α⁻¹).1 (arithmeticActionImpl (α * κ⁻¹).1 (s true)) = arithmeticActionImpl (κ * α⁻¹).1 (arithmeticActionImpl α.1 (s false)) := congrArg _ h
    rwa [← arithmeticActionIdentity l2Impl _ _ (D.evalEqZero_3.mem s hs _), ← arithmeticActionIdentity l2Impl _ _ (D.evalEqZero_3.mem s hs _), inv_mul_cancel_right,
      show κ * α⁻¹ * (α * κ⁻¹) = 1 by group, arithmeticActionEqEval l2Impl] at this
  · obtain ⟨mulIdentity, n1, n2Impl, toNNRealSubmodule⟩ := fin G _ _ A 1 _ K m D.gen (D'.evalEqZero_3.four true) (D'.evalEqZero_3.four false) D'.two
      (hE.trans z1Impl) (xLePow matrixInProof_122 (by linarith)) (sh true) (sh false) k1Impl k2Impl
    refine ⟨mulIdentity, n1, n2Impl.trans (Real.exp_le_exp.2 ?_), fun l hl hd v' => ncardLeNcardToFiniteMap (fun γ h => ?_) (by omega)
      (toNNRealSubmodule l hl hd _ (kroneckerMapCast_2 (α * κ⁻¹) * v' * kroneckerMapCast_2 (α * κ⁻¹)⁻¹) fun h => k3 l _ fun γ => by
        simpa only [mul_one, ← mulIdentity_89] using h γ)⟩
    · rw [add_right_comm]; exact up (by linarith [K.cast_nonneg (α := ℝ)]) (by omega)
    · have e : kroneckerMapCast_2 (mulAutConj (β true) (ρ true) γ) * 1 * kroneckerMapCast_2 (mulAutConj (β false) (ρ false) γ)⁻¹ =
          kroneckerMapCast_2 (α * κ⁻¹) * kroneckerMapCast_2 (ρ true γ * κ * (ρ false γ)⁻¹) * kroneckerMapCast_2 α⁻¹ := by
        simp only [mul_one, ← mulIdentity_89, mulIdentity_186, β, cond_true, cond_false]
        congr 1; group
      rw [e]
      convert matrixMulApply (matrixMulApply_2 (kroneckerMapCast_2 (α * κ⁻¹)) h) (kroneckerMapCast_2 α⁻¹) using 1
      generalize kroneckerMapCast_2 (ρ true γ * κ * (ρ false γ)⁻¹) = x
      generalize α * κ⁻¹ = δ
      linear_combination (norm := noncomm_ring) kroneckerMapCast_2 δ * x * mulEqOne_30 α * v * kroneckerMapCast_2 α⁻¹ - kroneckerMapCast_2 δ * v' * mulEqOne_30 δ * x * kroneckerMapCast_2 α⁻¹

end SiegelModularVarieties.GaloisOrbitLemmas.G
