import P.ExplicitAbelianVarieties.Polarizations.GrpProperLift
import P.ExplicitAbelianVarieties.ThetaHeightBounds.TorsionBound
import P.ExplicitAbelianVarieties.ThetaHeightBounds.DimCondition

section

open ExplicitBounds.RingAutContinuousTheory ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
open Matrix Module
noncomputable section
namespace ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

variable {K M : intermediateFieldAlgebraicClosure_2} {A : IrredInlCondition K} {e : algebraicClosureInProof →+* ℂ} {ε : ℚ →
    algebraicClosureInProof} {g : ℕ} {X : AddMonoidEndSubmoduleAltData M e ε (Fin g)}
  {π : ExplicitBoundsCarrier (Fin g) →+ AlgebraMapCarrier A} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n']

theorem submoduleIdentity_181 {L : AddSubgroup (ExplicitBoundsCarrier n)}
    (h : L ≤ submoduleInProof_55 n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ submoduleInProof_55 n, m • a ∈ L) : ∃ T l, AddSubgroupLowSubmoduleMapNsmulData L T l ∧
      ∃ (i : _) (c : Fin 8 → ℤ), c i = 1 ∧ ∀ a ∈ submoduleInProof_55 _, ∑ j,
        c j • linearMapFunLeft j (T a) ∈ L := by
  obtain ⟨A, s, a₁, a₂, e⟩ := mulEqAdd_35 m0
  let σ : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let p : ExplicitBoundsCarrier (ExplicitBoundsAbelianVarietyCarrier n) →ₗ[ℚ] Fin 4 → ExplicitBoundsCarrier n :=
    LinearMap.pi fun i => linearMapFunLeft (σ (.inl i))
  let q : ExplicitBoundsCarrier (ExplicitBoundsAbelianVarietyCarrier n) →ₗ[ℚ] Fin 4 → ExplicitBoundsCarrier n :=
    LinearMap.pi fun i => linearMapFunLeft (σ (.inr i))
  have all : ∀ {P : ExplicitBoundsCarrier n → Prop} {a : ExplicitBoundsCarrier (ExplicitBoundsAbelianVarietyCarrier n)}, (∀ i, P (p a i)) →
    (∀ i, P (q a i)) →
      ∀ i, P (linearMapFunLeft i a) := fun h₁ h₂ i => by
    obtain ⟨i | i, rfl⟩ := σ.surjective i
    exacts [h₁ i, h₂ i]
  have injectiveIdentity : ∀ u v, ∃ a, p a = u ∧ q a = v := fun u v =>
    ⟨explicitBounds_34 fun i => Sum.elim u v (σ.symm i), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inl i)), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inr i))⟩
  have sp : ∀ a b, explicitBounds_7 a b = linearMapCompl (p a) (p b) + linearMapCompl (q a) (q b) :=
    fun a b => by
    rw [sumIdentity_74, ← σ.sum_comp, Fintype.sum_sum_type, linearMapIdentity_15,
      linearMapIdentity_15]
    rfl
  let r := q - linearMapProj_3 A ∘ₗ p
  let L' : AddSubgroup (ExplicitBoundsCarrier (ExplicitBoundsAbelianVarietyCarrier n)) :=
    { carrier := {a | (∀ i, p a i ∈ addSubgroupInProof_15 L) ∧ ∀ i, r a i ∈ L}
      zero_mem' := by
        rw [Set.mem_ofPred_eq, map_zero, map_zero]
        exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
      add_mem' := fun x y => by
        rw [Set.mem_ofPred_eq, map_add, map_add]
        exact ⟨fun i => add_mem (x.1 i) (y.1 i), fun i => add_mem (x.2 i) (y.2 i)⟩
      neg_mem' := fun x => by
        rw [Set.mem_ofPred_eq, map_neg, map_neg]
        exact ⟨fun i => neg_mem (x.1 i), fun i => neg_mem (x.2 i)⟩ }
  have le : L ≤ addSubgroupInProof_15 L :=
    fun a p b q => zIdentity_21 (h p) (h q)
  have low : ∀ a, (∀ i, linearMapFunLeft i a ∈ L) → a ∈ L' := fun a x =>
    ⟨fun i => le (x _), fun i => sub_mem (x _) (gMembership_16 A (u := p a) (fun i => x _) i)⟩
  have up : ∀ a ∈ L', ∀ i, m • linearMapFunLeft i a ∈ submoduleInProof_55 n := fun a x =>
    all (P := fun y => m • y ∈ submoduleInProof_55 n) (fun i =>
      submoduleMembership_73 k (x.1 i)) fun i =>
        submoduleMembership_73 k (by
      have := add_mem (le (x.2 i)) (gMembership_16 A x.1 i)
      exact sub_add_cancel (q a i) _ ▸ this)
  have st : AddMonoidEndSubmoduleAltData_2 (M := ⊥) 1 m L' :=
    ⟨m0, fun a => (addMemAddSubgroup_2 h m0 k a₁ a₂ e (p a) (q a)).trans
      ⟨fun x b y => sp a b ▸ x _ _ y.1 y.2, fun x u v y₁ y₂ => by
        obtain ⟨b, rfl, rfl⟩ := injectiveIdentity u v
        exact sp a b ▸ x b ⟨y₁, y₂⟩⟩,
    fun a x => submoduleIff_28.2 fun i => map_nsmul (linearMapFunLeft i) m a ▸ up a x i,
      fun g a a' x y => by
      have := submoduleIff_28.1 (QuotientAddGroup.eq_iff_sub_mem.1 x)
      have := sub_mem y (low (m • (a - a')) fun i =>
        map_nsmul (linearMapFunLeft i) m (a - a') ▸ k _ (this i))
      rwa [smul_sub, sub_sub_cancel] at this⟩
  have : NumberField (⊥ : intermediateFieldAlgebraicClosure_2) :=
    { to_finiteDimensional :=
      (inferInstance : FiniteDimensional ℚ (⊥ : IntermediateField ℚ algebraicClosureInProof)) }
  obtain ⟨T, t₁, t₂⟩ := st.submoduleIff_36
  refine ⟨T, m * m, ⟨t₁, mul_ne_zero m0 m0, fun a x => (t₂ a).1 (low _ x), fun a x i =>
    mul_smul m m (linearMapFunLeft i (T a)) ▸ k _ (up _ ((t₂ a).2 x) i), fun y y₁ y₂ a x => (t₂ _).1 ?_⟩,
    σ (.inr 0), fun j => Sum.elim (fun i => -A 0 i) (Pi.single 0 1) (σ.symm j), by
      simp, fun a x => ?_⟩
  swap
  · convert ((t₂ _).2 x).2 0 using 1
    change _ = q _ 0 - linearMapProj_3 A (p _) 0
    rw [← σ.sum_comp, Fintype.sum_sum_type, sumIdentity_207]
    simp [p, q, Pi.single_apply, sub_eq_neg_add]
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - linearMapProj_3 A _ i = y (_ - linearMapProj_3 A _ i)
  rw [map_sub, sumIdentity_207, sumIdentity_207, map_sum]
  simp only [map_zsmul]
  rfl

theorem submoduleConditionIffSubmodule (h : KerSubmoduleIsOfFinAddOrderData A X π) (q : n ≃ ExplicitBoundsAbelianVarietyCarrier (Fin g)) :
    ∃ (W : Matrix n n ℂ) (φ : Fin 8 → ExplicitBoundsCarrier n →ₗ[ℚ] _) (l : ℕ)
    (ψ : ExplicitBoundsCarrier (Fin g) →ₗ[ℚ] _) (χ : _ →ₗ[ℚ] ExplicitBoundsCarrier (Fin g)), MatrixIsoLowQuotientAddGroupData X π W φ l ∧
      (∀ γ, ExplicitBoundsAbelianVariety A ε γ → SubmoduleCondition_41 ε π φ γ) ∧ MatrixCondition_23 X.Ω W ψ ∧
      MatrixCondition_23 W X.Ω χ ∧ (∀ a ∈ submoduleInProof_55 _, π (χ a) = 0) ∧ (∀ a, χ (ψ a) = a) ∧ ∀ a,
        π a = 0 ↔ ψ a ∈ submoduleInProof_55 _ := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, i₀, d, d₁, sl⟩ := submoduleIdentity_181 h.ker.1 m0 hm
  obtain ⟨W, w, lin⟩ : ∃ W, IsSymmPosDefCondition W ∧ MatrixCondition_23 W (blockDiagonal' fun _ : Fin 8 =>
    X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := existsAddMonoidHomMk_2 z.sp
    obtain ⟨-, s, w₂⟩ :=
      matrixDistinct_4 (blockDiagonalInProof_3 fun _ : Fin 8 =>
      X.minpolyIdentity.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (explicitBounds_6 a) :)⟩
  obtain ⟨P, J, i, s⟩ := existsExistsSurjectiveInjective w
  obtain ⟨P', J', i', s'⟩ :=
    existsExistsSurjectiveInjective (blockDiagonalInProof_3 fun _ : Fin 8 => X.minpolyIdentity.sg)
  have li : MatrixCondition_23 _ W T.symm.toLinearMap := (s'.matrixConditionIff s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show i' z (T a) = T (i z a) from ((s.matrixConditionIff s').1 lin z a).symm]
    simp
  have rr : ∀ a, toFunMapAdd_3 q.symm (toFunMapAdd_3 q a) = a := aIdentity_29 q.symm
  let φ (i : Fin 8) := (linearMapFunLeft i ∘ₗ T.toLinearMap) ∘ₗ toFunMapAdd_3 q.symm
  have pi : ∀ i a, φ i (toFunMapAdd_3 q (T.symm a)) = linearMapFunLeft i a := fun i a => by
    simp only [φ, LinearMap.comp_apply, rr, LinearEquiv.coe_coe, T.apply_symm_apply]
  have low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ submoduleInProof_55 _ := fun a o => by
    simpa only [aIdentity_29] using submoduleMembership_34 q
      (z.low (toFunMapAdd_3 q.symm a) o)
  have up : ∀ a ∈ submoduleInProof_55 _, ∀ i, π (l • φ i a) = 0 :=
    fun a k i => z.up _ (submoduleMembership_34 q.symm k) i
  have l1 : MatrixCondition_23 (W.submatrix q q) W (toFunMapAdd_3 q.symm) := by
    simpa using submatrixInProof_3 q.symm (W.submatrix q q)
  have iso : MatrixLinMatrixConditionConstrData (W.submatrix q q) X.Ω φ l :=
    ⟨fun i => linearMapCompApply_2 l1 (linearMapCompApply_2 lin (blockDiagonalInProof_4 i)),
    fun a b => ((sumIdentity_74 _ _).symm.trans (z.sp _ _)).trans
      (compEquivDotProductCompEquivEq q.symm a b), z.ne,
    fun i a k => h.ker.1 (up a k i)⟩
  have id : ∀ a,
    (∑ j, d j • φ j) (toFunMapAdd_3 q (T.symm (toFunSingle (m := fun _ : Fin 8 => Fin g) i₀ a))) =
    a := fun a => by
    simp [pi, singleIdentity_44, Pi.single_apply, d₁]
  have rtImpl : ∀ a ∈ submoduleInProof_55 _, π ((∑ j, d j • φ j) a) = 0 := fun a o => by
    rw [LinearMap.sum_apply]
    exact sl _ (submoduleMembership_34 q.symm o)
  refine ⟨W.submatrix q q, φ, l, toFunMapAdd_3 q ∘ₗ T.symm.toLinearMap ∘ₗ toFunSingle
    (m := fun _ : Fin 8 => Fin g) i₀,
    ∑ j, d j • φ j, ⟨h, submatrixInProof_4 q w, iso, fun x =>
      ⟨_, fun i => pi i (explicitBounds_34 x)⟩, low, up⟩, fun γ f => ⟨f, ?_⟩,
    linearMapCompApply_2 (linearMapCompApply_2 (blockDiagonalInProof_5 (W := fun _ : Fin 8 =>
      X.Ω) i₀) li) (submatrixInProof_3 q W), ?_, rtImpl, id,
    fun a => ⟨fun o => low _ fun i => ?_, fun o => id a ▸ rtImpl _ o⟩⟩
  · obtain ⟨c, c0, k⟩ := z.submoduleIdentity_92 h f
    refine ⟨c, c0, fun N U d u =>
      ⟨toFunMapAdd_3 q ∘ₗ T.symm.toLinearMap ∘ₗ linearMapProdMap (fun _ : Fin 8 => U) ∘ₗ
      T.toLinearMap ∘ₗ toFunMapAdd_3 q.symm, fun i a => ?_, fun a o => ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, explicitBoundsEq_2]
      rfl
    · have := submoduleMembership_34 q (k N U d u (toFunMapAdd_3 q.symm a) (by
        rw [← map_nsmul]; exact submoduleMembership_34 q.symm o))
      rwa [map_sub, aIdentity_29] at this
  · obtain ⟨_, _, _, s₁⟩ := existsExistsSurjectiveInjective (submatrixInProof_4 q w)
    obtain ⟨_, _, _, s₂⟩ := existsExistsSurjectiveInjective X.minpolyIdentity.sg
    exact (s₁.matrixConditionIff s₂).2 fun z a => by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul,
        (s₁.matrixConditionIff s₂).1 (iso.lin _) z a]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, singleIdentity_44]
    by_cases c : i = i₀
    · rwa [c, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne c, map_zero]

open AlgebraicGeometry in
theorem matrixFromCols_6 (h : KerSubmoduleIsOfFinAddOrderData A X π) {W : Matrix n n ℂ}
    (w : IsSymmPosDefCondition W) {ψ : ExplicitBoundsCarrier (Fin g) →ₗ[ℚ] ExplicitBoundsCarrier n}
    {χ : ExplicitBoundsCarrier n →ₗ[ℚ] ExplicitBoundsCarrier (Fin g)} (l₁ : MatrixCondition_23 X.Ω W ψ)
      (l₂ : MatrixCondition_23 W X.Ω χ) (i : ∀ a, χ (ψ a) = a)
    (k' : ∀ a ∈ submoduleInProof_55 _, π (χ a) = 0)
    (k : ∀ a, π a = 0 ↔ ψ a ∈ submoduleInProof_55 _) {U} {t : Fin g → _} {u : _ →+ algebraMapAlgebraicClosure A e}
      (hu : AbelianVarietyToOverOpensToOverData (U := U) t u) :
    ∃ (N : Matrix n (Fin g) ℂ) (R : Matrix (Fin g) n ℂ), (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
      (∀ m : n ⊕ n → ℤ, u (R *ᵥ fromCols W 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧ ∀ z, u z = 0 ↔
      ∃ m : n ⊕ n → ℤ, N *ᵥ z = fromCols W 1 *ᵥ fun j => (m j : ℂ) := by
  obtain ⟨j, ⟨rfl, s, ⟨k₁, -⟩, U', t', u', N₀, x, inlInr_2, q⟩, p⟩ := h.analyticAtGtPolynomial
  have o : ⊤ ≤ (u 0).specInProof_2 ⁻¹ᵁ U' := (u'.map_zero.trans u.map_zero.symm) ▸ x.mem
  obtain ⟨L, hL⟩ : ∃ L : Module.End ℂ (Fin (topologicalKrullDimUnbotD_3 A) → ℂ), ∀ z, u z = u' (L z) :=
    ⟨_, (hasFDerivAtIdentity_4 x).2.2 _ u _ (mapZeroMemNhds_2 hu)
      (differentiableAt_pi.2 fun i =>
      (hu.differentiableAtGtTop U' (t' i)).2.differentiableAt ((hu.differentiableAtGtTop U' (t' i)).1.mem_nhds o)).hasFDerivAt⟩
  obtain ⟨N, hN⟩ := l₁
  obtain ⟨N', hN'⟩ := l₂
  obtain ⟨P, hP⟩ := s.existsToFunMapAdd
  obtain ⟨P', hP'⟩ := w.existsToFunMapAdd
  rw [← hP] at q
  rw [← hP, ← hP'] at hN hN'
  have lieLeNorm : ∀ a, N' *ᵥ N *ᵥ P a = P a := fun a => denseRangeInProof_4.induction_on a
    (isClosed_eq (by fun_prop) (by fun_prop)) fun a => by rw [← hN, ← hN', i]
  have pl : ∀ m : n ⊕ n → ℤ, (fromCols W 1 *ᵥ fun j => (m j : ℂ)) =
      P' (explicitBounds_2 (m ∘ Sum.inl, m ∘ Sum.inr)) := fun m => by
    rw [fromCols_mulVec, one_mulVec, hP', explicitBounds_3]
    congr 1
  have z0 : ∀ b, j (explicitBounds_6 b) = 0 ↔ ψ b ∈ submoduleInProof_55 _ := fun b => by
    rw [← p, map_eq_zero_iff _ (injectiveInProof_10 A e rfl), k]
  have o' : ⊤ ≤ (u' 0).specInProof_2 ⁻¹ᵁ U := (u.map_zero.trans u'.map_zero.symm) ▸ hu.mem
  obtain ⟨L', hL'⟩ : ∃ L : Module.End ℂ (Fin (topologicalKrullDimUnbotD_3 A) → ℂ), ∀ z, u' z = u (L z) :=
    ⟨_, (hasFDerivAtIdentity_4 hu).2.2 _ u' _ (mapZeroMemNhds_2 x)
      (differentiableAt_pi.2 fun i =>
      (x.differentiableAtGtTop U (t i)).2.differentiableAt ((x.differentiableAtGtTop U (t i)).1.mem_nhds o')).hasFDerivAt⟩
  refine ⟨N * (N₀⁻¹ * LinearMap.toMatrix' L), LinearMap.toMatrix' L' * (N₀ * N'), fun z => ?_,
    fun m => ?_,
    fun z => ?_⟩
  · obtain ⟨a, ha⟩ := P.surjective (N₀⁻¹ *ᵥ L z)
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    rw [← hL', ← ha, lieLeNorm, ha, mulVec_mulVec, mul_nonsing_inv _ inlInr_2.isUnit, one_mulVec, ← hL]
  · obtain ⟨b, r⟩ :=
      xIdentity_11 (oneNeZeroInProof (m ∘ Sum.inl, m ∘ Sum.inr))
    rw [pl, ← r, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← hL', ← hN', ← q,
      ← p,
      k' b (submoduleIff_10.2 ⟨_, r⟩), map_zero]
  obtain ⟨a, ha⟩ := P.surjective (N₀⁻¹ *ᵥ L z)
  have := q a
  rw [ha, mulVec_mulVec, mul_nonsing_inv _ inlInr_2.isUnit, one_mulVec] at this
  rw [hL, ← this, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← ha]
  refine ⟨fun o => ?_, fun ⟨m, o⟩ => ?_⟩
  · obtain ⟨b, rfl⟩ := xIdentity_52 one_ne_zero (x := a) (by
      simpa using k₁ o)
    obtain ⟨m, o⟩ := submoduleIff_10.1 ((z0 b).1 o)
    exact ⟨Sum.elim m.1 m.2, by rw [pl, ← hN, o]; rfl⟩
  · obtain ⟨b, r⟩ :=
      xIdentity_11 (oneNeZeroInProof (m ∘ Sum.inl, m ∘ Sum.inr))
    rw [pl, ← r] at o
    obtain rfl : a = explicitBounds_6 (χ b) := P.injective (by rw [hN', ← o, lieLeNorm])
    rw [← hN] at o
    exact (z0 _).2 (submoduleIff_10.2 ⟨_, (P'.injective o).trans r⟩)

end ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

end

end

section

open ExplicitBounds ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions ExplicitBounds.BotLtDvdMulTheory
namespace ExplicitAbelianVarieties

open NumberField Module Real

theorem computableInProof_2 : Computable factorialTowerConst := by
  have hc : Computable BotLtDvdMulTheory.factorialInProof_4 := by
    unfold BotLtDvdMulTheory.factorialInProof_4
    fun_prop
  exact Primrec.nat_add.to_comp.comp hc (BotLtDvdMulTheory.computableTowerConst.comp hc)

theorem NumberFieldLogHeightCondition_4.le {g M n B : ℕ} {C : ℕ → ℕ} (h : NumberFieldLogHeightCondition_4 g M C) (hB : ∀ k ≤ factorialTowerConst n,
    C k ≤ B) {L : intermediateFieldAlgebraicClosure_2}
    [NumberField L] (y : MatrixRootIntermediateFieldData g M L) (deg : finrank ℚ L ≤ BotLtDvdMulTheory.factorialInProof_4 n) {s : ℝ}
      {a : ℤ} (hs : 0 ≤ s)
    (metricStrictBound : log |(discr L : ℝ)| ≤ BotLtDvdMulTheory.towerConstImpl (BotLtDvdMulTheory.factorialInProof_4 n) *
      (s + log |(a : ℝ)| + 1)) :
    Height.logHeight y.y ≤ (factorialTowerConst n * B : ℕ) * (s + log |(a : ℝ)| + 1) := by
  have hD (a : ℤ) : 0 ≤ log |(a : ℝ)| := log_abs (a : ℝ) ▸ log_intCast_nonneg a
  have h1 : (1 : ℝ) ≤ BotLtDvdMulTheory.factorialInProof_4 n := Nat.one_le_cast.2 (finrank_pos.trans_le deg)
  rw [Nat.cast_mul, mul_comm _ (B : ℝ), mul_assoc, factorialTowerConst, Nat.cast_add]
  exact (h L y).trans (mul_le_mul (Nat.cast_le.2 (hB _ (deg.trans le_self_add)))
    (by nlinarith [mul_nonneg (BotLtDvdMulTheory.factorialInProof_4 n).cast_nonneg (add_nonneg hs (hD a))])
      (add_nonneg zero_le_one (hD _))
    B.cast_nonneg)

theorem computableCondition : ComputableCondition_5 := by
  refine ⟨_, computableInProof_2, ?_⟩
  rintro _ M d B C hM h8Impl h hB K _ A S σ U t u hK rfl good x
  obtain ⟨e, rfl⟩ : ∃ e : algebraicClosureInProof →+* ℂ, e.comp (algebraMap K algebraicClosureInProof) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ algebraicClosureInProof := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K algebraicClosureInProof := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : algebraicClosureInProof →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := CompletionCondition.existsXIdentity e
  obtain ⟨_, _, X, ρ, k⟩ :=
    IsAlgClosedValuationPrimesCondition.existsNumberField_4 (g := topologicalKrullDimUnbotD A) (IsAlgClosedValuationPrimesCondition.grpProper A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, hLtTwoPowSelf, hPowIdentity_23, hPowIdentity_26⟩ :=
    IsAlgClosedValuationPrimesCondition.submoduleConditionIffSubmodule (n := Fin (8 * topologicalKrullDimUnbotD A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, P, p₁, p₂, p₃⟩ :=
    IsAlgClosedValuationPrimesCondition.matrixFromCols_6 k z.sg z₂ z₃ hPowIdentity_23 hLtTwoPowSelf hPowIdentity_26 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨L, _, y, rfl, deg, metricStrictBound⟩ :=
    grpProperLift (n := topologicalKrullDimUnbotD A + M + d) (hK.trans (by omega))
    (by omega) hM (by omega) h8Impl good z (by omega) one_ne_zero (by omega) fun γ a b => z₁ γ ⟨b, a⟩
  exact ⟨L, inferInstance, y, N, P, deg.trans le_self_add, p₁, p₂, p₃, h.le hB y deg (by
    positivity) metricStrictBound⟩

theorem computableCondition_3 : ComputableCondition_13 := by
  refine ⟨_, computableInProof_2, ?_⟩
  rintro _ M d m B C hM h8Impl hm h hB K _ A S σ U t u Ω N hK rfl good x mvPowerSeriesPderiv hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ :=
    IsAlgClosedValuationPrimesCondition.inlInrDet_2 (A := IsAlgClosedValuationPrimesCondition.grpProper A) (g := topologicalKrullDimUnbotD A)
    (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ mvPowerSeriesPderiv hN hm ker exp
  obtain ⟨L, _, y, e, deg, metricStrictBound⟩ :=
    grpProperLift (n := topologicalKrullDimUnbotD A + M + d + m) (hK.trans (by omega))
    (by omega) hM (by omega) h8Impl good (b.minpolyIdentityLinearMapGt hm q) (by omega) hm (by
      omega) fun _ => b.submoduleConditionGt_2 hm q
  exact ⟨L, inferInstance, y, e, deg.trans le_self_add, h.le hB y deg (by positivity) metricStrictBound⟩

end ExplicitAbelianVarieties

end
