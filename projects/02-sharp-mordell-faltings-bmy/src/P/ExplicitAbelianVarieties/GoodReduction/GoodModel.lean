import P.ExplicitAbelianVarieties.Polarizations.IffLinearIndependentSubmodule
import P.ExplicitAbelianVarieties.GoodReduction.LeOfNsmulLeNsmulRightAdjoint
import P.ExplicitAbelianVarieties.ThetaFunctions.MatrixLinearIndependentConditionConst
import P.ExplicitAbelianVarieties.TorsionGaloisAction.GoodIsAlgebraicNe
import P.ExplicitAbelianVarieties.GoodReduction.EvalIff
import P.ExplicitAbelianVarieties.GoodReduction.ComapSubmodule
import P.ExplicitAbelianVarieties.ThetaHeightBounds.Preimage
import P.ExplicitAbelianVarieties.Polarizations.DegLin

section

open ExplicitBounds.DimCondition ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

variable {g k r : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem normIdentity_48 {p : ℕ} [Fact p.Prime] (ι : AlgebraicClosureCarrier →+* PadicAlgCl p)
    {e : AlgebraicClosureCarrier →+* ℂ} (L : intermediateFieldInProof_5)
    [NumberField L] {x : ℂ} (h : ∀ (σ : RingAut ℂ) (s : explicitBoundsDimCondition L),
      (∀ z, σ (e z) = e (s.1 z)) → ExplicitBoundsDimConditionCondition ι 1 s.1 → σ x = x) :
    ∃ y, e y = x ∧ ∃ w : L, ‖ι y‖ = ‖ι w‖ := by
  obtain ⟨n, y, hy⟩ :=
    powMemK 1 e.fieldRange fun σ o => h σ 1 (fun z => o _ ⟨z, rfl⟩) fun z _ => by
      simp
  rw [one_pow, pow_one] at hy
  have := countableAlgebraicClosure_2
  refine ⟨y, hy, PlaceImpl.isAlgClosureAlgebraicClosure L p ι y fun s hs => e.injective ?_⟩
  obtain ⟨σ, hσ⟩ := existsExplicitBounds e (e.comp s.1.toRingHom)
  exact (hσ y).symm.trans (hy ▸ h σ s hσ hs)

theorem SubgroupRingAutMatrixActionData.intermediateFieldIdentity_27 (X : SubgroupRingAutMatrixActionData g k Γ) {σ : Γ} {m : ℕ} (m₀ : m ≠ 0)
    (fix : ∀ y, (2 * (2 ^ 2 * k ^ 2 * m) ^ 2) • y = 0 → X.action σ y = y) {a b : ExplicitBoundsCarrier (Fin g)}
      (ha : m • a ∈ submoduleInProof_55 _)
    (hb : m • b ∈ submoduleInProof_55 _) :
      σ.1 (expInProof_6 X.Ω (explicitBounds_6 a) / expInProof_6 X.Ω (explicitBounds_6 b)) = expInProof_6 X.Ω
      (explicitBounds_6 a) / expInProof_6 X.Ω (explicitBounds_6 b) := by
  have k₀ := X.ne_zero
  have n₀ : 2 ^ 2 * k ^ 2 * m ≠ 0 := by positivity
  have dual : VectorCondition X.lattice 2 0 := fun _ _ => ⟨0, by simp [explicitBounds_7]⟩
  obtain ⟨d, d₀, hd⟩ :=
    dNeLattice (X := X) (σ := σ) two_ne_zero even_two fun y hy => fix y (by
    rw [mul_pow _ m, ← mul_assoc, mul_comm, mul_smul, hy, smul_zero])
  have value {a : ExplicitBoundsCarrier (Fin g)} (ha : m • a ∈ submoduleInProof_55 _) :
    σ.1 (expInProof_6 X.Ω (explicitBounds_6 a)) = d * expInProof_6 X.Ω (explicitBounds_6 a) := by
    obtain ⟨c, rfl⟩ := aIdentity_25 two_ne_zero a
    have mem : (2 ^ 2 * k ^ 2 * m) • c ∈ X.lattice := lMembership_2 (m := k * (m * 2))
      (by simpa only [mul_smul] using X.exponent _ ha) ⟨2 * k, by ring⟩
    simpa [isOfFinOrderEqValuationIdentity, expDifferentiable, explicitBounds, valueEqZero_101, expEqOne, actionEq,
      -nsmul_eq_mul] using oneNeZeroOneSmulEq (a' := c)
      ((submoduleInProof_79 _ _ _).smul_mem d (latticeInProof even_two dual)) (hd 0 dual) n₀ mem
        (fix _ (by
        rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq, mul_left_comm, mul_smul,
          aIdentity_9 (mul_ne_zero two_ne_zero n₀)]))
  rw [map_div₀, value ha, value hb, mul_div_mul_left _ _ d₀]

private theorem yIdentity_49 {C : Type} [AddCommGroup C] {u : AddMonoid.End C} {A : ℕ} (A₀ : A ≠ 0)
    (h₁ : ∀ y, A • y = 0 → u y = y) (h₂ : ∀ (j : ℕ) y, r ^ j • y = 0 → u y = y) (j : ℕ) (y : C)
    (h : (A * r ^ j) • y = 0) : u y = y := by
  obtain ⟨i, c, hc, d, hd⟩ := coprimeDvdPow (r := r) A A₀
  obtain ⟨s, t, one⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (i + j))
  have split : y = s • c • y + t • r ^ (i + j) • y := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, one, one_smul]
  rw [split, map_add, map_zsmul, map_zsmul, h₂ (i + j) (c • y) (by
    rw [smul_smul, show r ^ (i + j) * c = d * (A * r ^ j) by
      rw [pow_add]; linear_combination r ^ j * hd, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * r ^ (i + j) = r ^ i * (A * r ^ j) by ring, mul_smul, h, smul_zero])]

theorem contNeZero (hr : 2 ≤ r) : NumberFieldAlgebraicNumbersCondition_12 r := fun K _ e g k X p _ ι nd existsMvPolynomialTotalDegree cont => by
  have k₀ := X.ne_zero
  have r₀ : r ≠ 0 := by omega
  obtain ⟨a₀, c₀⟩ :=
    not_forall.1 (mt (fEqZero X.pNeEval X.pNeEval.isOpenUnivDifferentiableOnConst) fun z =>
    valueNeZero_52 X.pNeEval one_ne_zero 0 (funext fun a => by
      simp [isOfFinOrderEqValuationIdentity, expDifferentiable, z]))
  obtain ⟨m, m₀, hm⟩ := submoduleMembership_32 a₀
  have key (N : ℕ) (N₀ : N ≠ 0) :
    ∃ (L : intermediateFieldInProof_5) (_ : NumberField L), ∀ a j, (N * r ^ j) • a ∈ submoduleInProof_55 _ →
      ∃ y, e y = expInProof_6 X.Ω (explicitBounds_6 a) / expInProof_6 X.Ω (explicitBounds_6 a₀) ∧ ∃ w : L,
        ‖ι y‖ = ‖ι w‖ := by
    have A₀ : 2 * (2 ^ 2 * k ^ 2 * (m * N)) ^ 2 ≠ 0 := by positivity
    obtain ⟨S, fix⟩ := cont _ A₀
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set AlgebraicClosureCarrier)) :=
      IntermediateField.finiteDimensional_adjoin
      fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
    have : NumberField (K ⊔ .adjoin ℚ S : intermediateFieldInProof_5) := ⟨⟩
    refine ⟨_, this, fun a j ha => normIdentity_48 ι _ fun σ s h f =>
      X.intermediateFieldIdentity_27 (m := m * (N * r ^ j))
      (σ := ⟨σ, Set.forall_mem_image.2 fun z hz => by rw [h, s.2 z (le_sup_left (a := K) hz)]⟩) (by
        positivity)
      (fun y hy => yIdentity_49 A₀ (fix _ fun z hz => ?_) (existsMvPolynomialTotalDegree _ _ h f) (2 * j) y
        ((congrArg (· • y) (by ring)).trans hy))
      (lMembership_2 ha (dvd_mul_left _ _)) (lMembership_2 hm (dvd_mul_right _ _))⟩
    rw [h, s.2 z (le_sup_right (a := K) (IntermediateField.subset_adjoin _ _ hz))]
  choose θ hθ using fun a => show ∃ y, e y = expInProof_6 X.Ω (explicitBounds_6 a) / expInProof_6 X.Ω
    (explicitBounds_6 a₀) by
    obtain ⟨N, N₀, hN⟩ := submoduleMembership_32 a
    obtain ⟨L, -, h⟩ := key N N₀
    exact (h a 0 (by rwa [pow_zero, mul_one])).imp fun _ => And.left
  have value (a) : expInProof_6 X.Ω (explicitBounds_6 a) = expInProof_6 X.Ω (explicitBounds_6 a₀) * e (θ a) := by
    rw [hθ, mul_div_cancel₀ _ c₀]
  obtain ⟨E, hE⟩ := CompletionCondition.existsXIdentity e
  have matrixInProof_21 : EvenSubmoduleCardAddSubgroupData r (fun t => ι (E t)) fun a => ι (θ a) :=
    EvenSubmoduleCardAddSubgroupData.keyMvPolynomial e.injective ι c₀ (by
      simpa only [hE, ← value] using expGt_2 X.pNeEval r₀)
  obtain ⟨a₁, z₁, top⟩ :=
    matrixInProof_21.submoduleDistinct_3 hr (padicAlgClEqOne_2 nd)
    (submoduleConditionGt_4 X.pNeEval hr e value ι) fun N N₀ => by
    obtain ⟨L, _, h⟩ := key N N₀
    refine (normEqPow_3 ι L).imp fun ρ hρ => ⟨hρ.1, fun a j ha =>
      or_iff_not_imp_left.2 fun z => ?_⟩
    obtain ⟨y, hy, w, hw⟩ := h a j ha
    obtain rfl : y = θ a := e.injective (hy.trans (hθ a).symm)
    exact hw ▸ hρ.2 w fun o => z (by simpa [o] using hw)
  have pos := norm_pos_iff.2 z₁
  have ratio (a) :
    (expInProof_6 X.Ω (explicitBounds_6 a₁))⁻¹ * expInProof_6 X.Ω (explicitBounds_6 a) = e (θ a / θ a₁) := by
    rw [value a, value a₁, inv_mul_eq_div, mul_div_mul_left _ _ c₀, map_div₀]
  refine ⟨(expInProof_6 X.Ω (explicitBounds_6 a₁))⁻¹, ⟨(r : AlgebraicClosureCarrier)⁻¹, abcAndLogarithmicRadicalBoundIffIs.2 (by
    simp [padicAlgClEqOne_2 nd]), by simp⟩,
    fun t => ⟨E t, abcAndLogarithmicRadicalBoundIffIs.2 (normEqOne_9 matrixInProof_21 t).le, hE t⟩, fun a =>
      ⟨one_ne_zero, fun b => ⟨_, abcAndLogarithmicRadicalBoundIffIs.2 ?_,
      ((div_one _).trans (ratio _)).symm⟩, ?_⟩⟩
  · rw [map_div₀, norm_div]
    exact div_le_one_of_le₀ (top _).1 pos.le
  obtain ⟨b, hb, eq⟩ := (top a).2
  obtain ⟨c, hc⟩ := subMemSubmodule_3 r₀ hb
  have := congrArg norm (matrixInProof_21.mapsToIdentity (a + explicitBounds_9 c) _ hc)
  rw [add_add_sub_cancel, norm_mul, normEqOne_9 matrixInProof_21, one_mul, eq] at this
  have one : ‖ι (θ (a + explicitBounds_9 c) / θ a₁)‖ = 1 := by
    rw [map_div₀, norm_div, ← this, div_self pos.ne']
  refine ⟨c, fun z => ?_, (θ (a + explicitBounds_9 c) / θ a₁)⁻¹, abcAndLogarithmicRadicalBoundIffIs.2 ?_, by
    simp only [ratio, map_inv₀, one_div]⟩
  · simp [(map_eq_zero e).1 ((ratio _).symm.trans z)] at one
  · rw [map_inv₀, norm_inv, one, inv_one]

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {g h k r : ℕ} {Γ : Subgroup (RingAut ℂ)} {Ω : Matrix (Fin g) (Fin g) ℂ}
    {W : Matrix (Fin h) (Fin h) ℂ}
  {ι : Type} [Fintype ι]

theorem matrixConditionEqSum (mvPowerSeriesPderiv : IsSymmPosDefCondition Ω) (hW : IsSymmPosDefCondition W) {φ : ι →
    ExplicitBoundsCarrier (Fin g) →ₗ[ℚ] ExplicitBoundsCarrier (Fin h)}
    (linear : ∀ i, MatrixCondition_23 Ω W (φ i)) (d : ι → ℤ) :
      ∃ T : FinInProof (Fin g) →L[ℝ] FinInProof (Fin h),
      MatrixCondition_35 Ω W T.toLinearMap ∧ ∀ a, T (explicitBounds_6 a) = explicitBounds_6 (∑ i,
        d i • φ i a) := by
  obtain ⟨T, hT⟩ := existsBasisFunProd_2 (∑ i, d i • φ i)
  obtain ⟨⟨_, _, _, s⟩, _, _, _, t⟩ :=
    And.intro (existsExistsSurjectiveInjective mvPowerSeriesPderiv) (existsExistsSurjectiveInjective hW)
  obtain ⟨M, hM⟩ := (s.matrixConditionIff t (φ := ∑ i, d i • φ i)).2 fun z a => by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul,
      (s.matrixConditionIff t).1 (linear _) z a]
  exact ⟨T, ⟨⟨M, fun x => denseRangeInProof_4.induction_on (p := fun x =>
    explicitBounds_3 W (T x) = M *ᵥ explicitBounds_3 Ω x) x
    (isClosed_eq (by unfold explicitBounds_3 explicitBounds_5; fun_prop) (by
      unfold explicitBounds_3 explicitBounds_5; fun_prop)) fun a => by rw [hT, hM]⟩,
      fun a => ⟨_, hT a⟩⟩, fun a => by simp only [hT, LinearMap.sum_apply, LinearMap.smul_apply]⟩

theorem SubgroupRingAutMatrixActionData.spanIdentity_40 (X : SubgroupRingAutMatrixActionData g k Γ) (hW : IsSymmPosDefCondition W) {φ : ι →
    ExplicitBoundsCarrier (Fin h) →ₗ[ℚ] ExplicitBoundsCarrier (Fin g)}
    (linear : ∀ i, MatrixCondition_23 W X.Ω (φ i)) (isometry : ∀ a b, ∑ i,
      explicitBounds_7 (φ i a) (φ i b) = explicitBounds_7 a b)
    (gEqInl : ∀ x : ι → ExplicitBoundsCarrier (Fin g), ∃ a, ∀ i, φ i a = x i) (low : ∀ a,
      (∀ i, φ i a ∈ X.lattice) → a ∈ submoduleInProof_55 _) {l : ℕ}
    (l₀ : l ≠ 0) (up : ∀ a ∈ submoduleInProof_55 _, ∀ i, l • φ i a ∈ X.lattice) :
      ∃ Y : SubgroupRingAutMatrixActionData h l Γ, Y.Ω = W ∧ ∀ σ (n : ℕ),
      (∀ y, n • y = 0 → X.action σ y = y) → ∀ y, n • y = 0 → Y.action σ y = y := by
  let L := ⨅ i, X.lattice.comap (φ i).toAddMonoidHom
  have mem {a} : a ∈ L ↔ ∀ i, φ i a ∈ X.lattice := AddSubgroup.mem_iInf
  have move (σ a) : ∃ a', ∀ i, X.action σ (φ i a) = φ i a' := by
    choose x hx using fun i => QuotientAddGroup.mk_surjective (X.action σ (φ i a))
    exact (gEqInl x).imp fun _ o i => (hx i).symm.trans (congrArg _ (o i).symm)
  obtain ⟨Φ, hΦ⟩ :=
    IsAlgClosedValuationPrimesCondition.existsAddMonoidEnd_2 X.action (fun i =>
    (QuotientAddGroup.mk' _).comp (φ i).toAddMonoidHom) L
    (fun a o => mem.2 fun i => (QuotientAddGroup.eq_zero_iff _).1 (o i)) move fun σ a o =>
      ⟨0, zero_mem _, fun i =>
      (congrArg _ ((QuotientAddGroup.eq_zero_iff _).2 (mem.1 o i))).trans
        ((map_zero _).trans (map_zero _).symm)⟩
  have pull (σ) :=
    X.preimageImpl hW linear isometry one_ne_zero (fun a o i => nsmul_mem (mem.1 o i) 1) σ (u := Φ σ)
    fun a a' e i => by
      obtain ⟨c, hc⟩ := move σ a
      rw [one_smul, one_smul, hc, QuotientAddGroup.eq_iff_sub_mem, ← map_sub]
      exact mem.1 (QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ a c hc).symm.trans e)) i
  refine ⟨⟨W, L, Φ, hW, l₀, fun a o => low a (mem.1 o), fun a o => mem.2 fun i =>
    map_nsmul (φ i) l a ▸ up a o i,
    fun σ => (pull σ).1, fun σ => (pull σ).2⟩, rfl, fun σ n fix y hy => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact hΦ σ a a fun i => fix _ ((QuotientAddGroup.eq_zero_iff (n • φ i a)).2
    (map_nsmul (φ i) n a ▸ mem.1 ((QuotientAddGroup.eq_zero_iff (n • a)).1 hy) i))

theorem contRetract (hr : 2 ≤ r) : NumberFieldAlgebraicNumbersCondition_7 r := fun K _ e g k X p _ ι nd existsMvPolynomialTotalDegree cont => by
  obtain ⟨T, l, z, i₀, d, d₁, retract⟩ :=
    IsAlgClosedValuationPrimesCondition.submoduleIdentity_181 X.le X.ne_zero X.exponent
  let q : Fin (8 * g) ≃ IsAlgClosedValuationPrimesCondition.ExplicitBoundsAbelianVarietyCarrier (Fin g) := Fintype.equivOfCardEq (by simp)
  have block := blockDiagonalInProof_3 fun _ : Fin 8 => X.pNeEval
  obtain ⟨W, w, lin⟩ : ∃ W, IsSymmPosDefCondition W ∧ MatrixCondition_23 W (blockDiagonal' fun _ : Fin 8 =>
    X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := existsAddMonoidHomMk_2 z.sp
    obtain ⟨-, s, w₂⟩ := matrixDistinct_4 block (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (explicitBounds_6 a) :)⟩
  obtain ⟨⟨_, _, j, s⟩, _, _, j', s'⟩ :=
    And.intro (existsExistsSurjectiveInjective w) (existsExistsSurjectiveInjective block)
  have back : MatrixCondition_23 _ W T.symm.toLinearMap := (s'.matrixConditionIff s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show j' z (T a) = T (j z a) from ((s.matrixConditionIff s').1 lin z a).symm]
    simp
  let φ (i : Fin 8) := (linearMapFunLeft i ∘ₗ T.toLinearMap) ∘ₗ toFunMapAdd_3 q.symm
  let ψ (i : Fin 8) :=
    toFunMapAdd_3 q ∘ₗ T.symm.toLinearMap ∘ₗ toFunSingle (m := fun _ : Fin 8 => Fin g) i
  have pi (i a) : φ i (toFunMapAdd_3 q (T.symm a)) = linearMapFunLeft i a :=
    congrArg (linearMapFunLeft i) ((congrArg T (aIdentity_29 q.symm _)).trans
      (T.apply_symm_apply a))
  have evalEqUniv (i j a) : φ i (ψ j a) = if i = j then a else 0 := (pi i _).trans (Pi.single_apply _ _ _)
  have low (a) (o : ∀ i, φ i a ∈ X.lattice) : a ∈ submoduleInProof_55 _ := by
    simpa only [aIdentity_29] using submoduleMembership_34 q
      (z.low (toFunMapAdd_3 q.symm a) o)
  have isometry (a b) : ∑ i, explicitBounds_7 (φ i a) (φ i b) = explicitBounds_7 a b :=
    ((sumIdentity_74 _ _).symm.trans (z.sp _ _)).trans
      (compEquivDotProductCompEquivEq q.symm a b)
  have reindex : MatrixCondition_23 (W.submatrix q q) W (toFunMapAdd_3 q.symm) := by
    simpa using IsAlgClosedValuationPrimesCondition.submatrixInProof_3 q.symm (W.submatrix q q)
  have down (i) : MatrixCondition_23 _ _ (φ i) :=
    linearMapCompApply_2 reindex (linearMapCompApply_2 lin (blockDiagonalInProof_4 i))
  have up (i) : MatrixCondition_23 _ _ (ψ i) :=
    linearMapCompApply_2 (linearMapCompApply_2 (blockDiagonalInProof_5 (W := fun _ : Fin 8 =>
    X.Ω) i) back) (IsAlgClosedValuationPrimesCondition.submatrixInProof_3 q W)
  obtain ⟨Y, hY, fix⟩ :=
    X.spanIdentity_40 (submatrixInProof_4 q w) down isometry (fun x =>
    ⟨_, fun i => pi i (explicitBounds_34 x)⟩) low z.ne
    fun a o i => z.up _ (submoduleMembership_34 q.symm o) i
  obtain ⟨κ, bal⟩ :=
    contNeZero hr K e _ l Y p ι nd (fun σ s h f j => fix σ _ (existsMvPolynomialTotalDegree σ s h f j)) fun n n₀ =>
    (cont n n₀).imp fun S h σ o => fix σ n (h σ o)
  obtain ⟨N, lamIdentityMatrix, hN⟩ :=
    matrixConditionEqSum X.pNeEval (submatrixInProof_4 q w) up (Pi.single i₀ 1)
  obtain ⟨Q', hHQSubmatrix, hQ'⟩ := matrixConditionEqSum X.pNeEval (submatrixInProof_4 q w) up d
  obtain ⟨Q, powIdentity_18, hQ⟩ := matrixConditionEqSum (submatrixInProof_4 q w) X.pNeEval down d
  have part (c : Fin 8 → ℤ) (i a) : φ i (∑ j, c j • ψ j a) = c i • a := by
    simp [evalEqUniv, -zsmul_eq_mul]
  refine ⟨_, N, Q', Q, 1, ∑ i, (d i).natAbs * (d i).natAbs, κ, ⟨submatrixInProof_4 q w,
    ⟨lamIdentityMatrix, hHQSubmatrix, powIdentity_18⟩,
    fun x => denseRangeInProof_4.induction_on (p := fun x => Q (N x) = x) x (isClosed_eq (by
      fun_prop) (by fun_prop)) fun a => ?_,
    fun a o => hN a ▸ submoduleIff_10.1 (low _ fun i =>
      part _ i a ▸ zsmul_mem o _), fun m => ⟨_, retract _ (submoduleMembership_34 q.symm
      (submoduleMembership_12 m)), zmultiplesCarrierIdentity m ▸ hQ _⟩, one_ne_zero,
    denseRangeInProof_4.induction_on₂ (p := fun x y =>
      explicitBounds (N x) (N y) = (1 : ℕ) * explicitBounds x y)
      (isClosed_eq (by unfold explicitBounds; fun_prop) (by
        unfold explicitBounds; fun_prop)) fun a b => ?_,
    fun x y => (denseRangeInProof_4.prodMap denseRangeInProof_4).induction_on
      (p := fun x : _ × _ => explicitBounds (Q' x.1) x.2 =
      (1 : ℕ) * explicitBounds x.1 (Q x.2)) (x, y) (isClosed_eq (by
        unfold explicitBounds; fun_prop) (by unfold explicitBounds; fun_prop)) fun a => ?_,
    fun x => denseRangeInProof_4.induction_on (p := fun x => Q (Q' x) = _ • x) x (isClosed_eq (by
      fun_prop) (by fun_prop))
      fun a => ?_⟩, hY ▸ bal⟩
  · simp [hN, hQ, evalEqUniv, Pi.single_apply, d₁]
  · simp only [hN, dotProductEq_3, ← isometry, part]
    simp [Pi.single_apply, linearMapIdentity_9, apply_ite, ite_apply]
  · simp only [Prod.map, hQ, hQ', dotProductEq_3, ← isometry, part]
    simp [linearMapIdentity_9, -zsmul_eq_mul]
  · simp only [hQ, hQ', part, smul_smul, ← Finset.sum_smul, ← Nat.cast_smul_eq_nsmul ℝ, ← actionEq]
    rw [← natCast_zsmul]
    simp

end ExplicitAbelianVarieties

end

section

open ExplicitBounds ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open NumberField Matrix

variable {g k q n r s : ℕ} {F F' : FinInProof (Fin g) → ℂ}

section
variable {Γ : Subgroup (RingAut ℂ)} {X : SubgroupRingAutMatrixActionData g k Γ} {σ : Γ} {a a' : ExplicitBoundsCarrier (Fin g)}

private theorem monoDvdMulLeftEq (hq : Even q) (h' : ActionCondition X.Ω X.lattice q F')
    (c : ActionCondition_2 σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice)
      (h : MatrixAlgCondition (X.action σ) n a a') :
    σ.1 (F (explicitBounds_6 a)) = F' (explicitBounds_6 a') := by
  have n₁ : 2 * n ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := X.relativeInequalityAtGtInl σ n₁ a
  obtain ⟨l, hl, rfl⟩ := h.aEqAdd (hx.mono n₁ (dvd_mul_left _ _)) n₀
  obtain ⟨z, hz⟩ := X.zIdentity_9 hl (h.lMembership n₀ ha)
  obtain ⟨q, rfl⟩ := hq
  rw [X.oneNeZeroOneSmulEq h' c n₀ ha hx, ← congrFun (h'.2 _ (nsmul_mem hl n)) (explicitBounds_6 a'),
    expDifferentiable, addIdentity_32, dotProductEq_5, mulIdentity_53,
    ← mulIdentity_57, hz, expIdentity_9 (t := 0) (q * z) (by push_cast; ring), expEqOne, one_mul]

private theorem fEqZero_18 (hr : 2 ≤ r) (h : Continuous F)
    (z : ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → F (explicitBounds_6 a) = 0) : F = 0 := by
  refine h.ext_on (s := {x | F x = 0}) (Metric.dense_iff.2 fun x ε ε₀ =>
    ?_) continuous_zero fun _ => id
  have k₀ : (0 : ℝ) < k := Nat.cast_pos.2 X.ne_zero.bot_lt
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (k / ε) (Nat.one_lt_cast.2 hr : (1 : ℝ) < r)
  have m₀ : (0 : ℝ) < r ^ j := by positivity
  have key (y : ℝ) : dist ((r ^ j : ℝ)⁻¹ * (k * ⌊r ^ j / k * y⌋)) y < ε := by
    rw [dist_comm, Real.dist_eq, show y - _ = k / r ^ j * Int.fract (r ^ j / k * y) by
      rw [Int.fract]; field_simp,
      abs_of_nonneg (mul_nonneg (by positivity) (Int.fract_nonneg _))]
    exact (mul_lt_of_lt_one_right (by
      positivity) (Int.fract_lt_one _)).trans ((div_lt_comm₀ ε₀ m₀).1 hj)
  refine ⟨_, ?_, z j (((r ^ j : ℕ) : ℚ)⁻¹ • k • zmultiplesCarrier (fun i => ⌊r ^ j / k * x.1 i⌋,
    fun i => ⌊r ^ j / k * x.2 i⌋))
    (by rw [aIdentity_9 (by positivity)]; exact X.exponent _ (submoduleMembership_12 _))⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  constructor <;> exact (dist_pi_lt_iff ε₀).2 fun i => by
    simpa [explicitBounds_6, zmultiplesCarrier] using key _

end

variable {K : intermediateFieldInProof_5} [NumberField K] {e : AlgebraicClosureCarrier →+* ℂ}
    {X : SubgroupRingAutMatrixActionData g k (subgroupRingAut_2 (e '' K))} {p : ℕ} [Fact p.Prime]
  {ι : AlgebraicClosureCarrier →+* PadicAlgCl p}

private theorem latticeLeSubmodule (s₀ : s ≠ 0) (hs : Even s) (cont : X.AlgebraicNumbersActionCondition e) {κ : ℂ}
    (infinitePlaceInProof : κ ≠ 0)
    (hκ : ∀ a, κ * expInProof_6 X.Ω (explicitBounds_6 a) ∈ (abc_and_logarithmicRadicalBound ι).toSubring.map e) :
      ∃ (n : ℕ) (Φ : Fin n → FinInProof (Fin g) → ℂ),
      (∀ i, ActionCondition X.Ω X.lattice (s ^ 2) (Φ i) ∧
        (∀ σ, ActionCondition_2 σ.1 (X.action σ) (Φ i) (Φ i)) ∧
        ∀ a, Φ i (explicitBounds_6 a) ∈ (abc_and_logarithmicRadicalBound ι).toSubring.map e) ∧
      submoduleInProof_79 X.Ω X.lattice (s ^ 2) ≤ Submodule.span ℂ (Set.range Φ) := by
  classical
  obtain ⟨ρ, conj, heightConjectureIffRoot⟩ := X.actionIdentity s₀ hs
  obtain ⟨ε, hε⟩ := CompletionCondition.existsXIdentity e
  let G (b : {b : FactorialCarrier (Fin g) (s * k) // VectorCondition X.lattice s (explicitBounds_9 b)}) :
    submoduleInProof_79 X.Ω X.lattice (s ^ 2) :=
    κ • ⟨_, X.latticeInProof hs b.2⟩
  have span : submoduleInProof_79 X.Ω X.lattice (s ^ 2) ≤ Submodule.span ℂ (Set.range fun b => (G b).1) :=
    fun F h => by
    obtain ⟨c, c₀, rfl, -⟩ := X.powEqSum s₀ hs h
    refine sum_mem fun b _ => ?_
    by_cases d : VectorCondition X.lattice s (explicitBounds_9 b)
    · exact Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ infinitePlaceInProof).1 (Submodule.subset_span ⟨⟨b, d⟩,
        rfl⟩))
    · rw [c₀ b d, zero_smul]
      exact zero_mem _
  have root (t : ℚ) : ε t ∈ abc_and_logarithmicRadicalBound ι :=
    ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (n := 2 * t.den) (by
    positivity)).1 (by
      rw [← norm_pow, ← map_pow, show ε t ^ _ = 1 from e.injective (by
        rw [map_pow, hε, map_one, ← zpow_natCast, ← expIdentity_17, expIdentity_9 (t := 0) t.num (by
          push_cast
          rw [Rat.cast_def]
          field_simp
          ring), expEqOne]), map_one, norm_one])).le
  choose y y₁ y₂ using fun b a => show (G b).1 (explicitBounds_6 a) ∈ (abc_and_logarithmicRadicalBound ι).toSubring.map e by
    convert mul_mem (show _ ∈ Subring.map e _ from ⟨_,
      root (explicitBounds_7 (explicitBounds_9 b.1) (s • a)),
      rfl⟩) (hκ (s • a + explicitBounds_9 b.1)) using 1
    rw [hε, mul_left_comm, addIdentity_32, ← Complex.ofReal_ratCast, ← dotProductEq_5,
      actionEq]
    simp [G, isOfFinOrderEqValuationIdentity, expDifferentiable]
  have N₀ : s ^ 2 * k ^ 2 ≠ 0 := by have := X.ne_zero; positivity
  choose a a₁ a₂ using fun b => show ∃ a, (s ^ 2 * k ^ 2) • a ∈ X.lattice ∧
    (G b).1 (explicitBounds_6 a) ≠ 0 by
    by_contra! h
    exact smul_ne_zero infinitePlaceInProof (valueNeZero_52 X.pNeEval s₀ _) (X.fEqZero_2 s₀ hs (G b).2 h)
  obtain ⟨S, hS⟩ := cont (2 * (s ^ 2 * k ^ 2) ^ 2) (by positivity)
  let L := IntermediateField.adjoin ℚ (S ∪ Set.range fun b => y b (a b) : Set AlgebraicClosureCarrier)
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin fun x _ =>
    ((AlgebraicClosure.isAlgebraic ℚ).1 x).isIntegral
  have : NumberField L := {}
  obtain ⟨ω, low, orbit, fix⟩ :=
    existsRangeRingAut (e.comp (algebraMap L AlgebraicClosureCarrier)) (le_max_left _ _) (le_max_right _ _)
  obtain ⟨m, -, t, ht⟩ := submoduleIdentity_19 (Γ := subgroupRingAut_2 (e '' K))
    ((Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans orbit)
  replace ht := fun b => ht _ (fun σ => ρ σ) (fun σ τ w => by
    rw [map_mul]; rfl) heightConjectureIffRoot (G b) fun σ h => by
    have mulEqIsOfFinOrder := hS σ fun z m => fix _ h ⟨z, IntermediateField.subset_adjoin _ _ (.inl m)⟩
    obtain ⟨d, -, hd⟩ := X.dNeLattice s₀ hs mulEqIsOfFinOrder
    have q : ρ σ (G b) = (σ.1 κ * d / κ) • G b := Subtype.ext (X.fIdentity_6 (ρ σ (G b)).2
      ((σ.1 κ * d / κ) • G b).2 (conj σ _) (by simpa [G, smul_smul, infinitePlaceInProof] using (hd _ b.2).smul κ))
    have v := X.oneNeZeroOneSmulEq (ρ σ (G b)).2 (conj σ _) N₀ (a₁ b) (mulEqIsOfFinOrder _ (by
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq (_ * _), ← mul_assoc,
        mul_nsmul,
        aIdentity_9 (by positivity)]
      exact a₁ b))
    have u : σ.1 (e (y b (a b))) = e (y b (a b)) :=
      fix _ h ⟨_, IntermediateField.subset_adjoin _ _ (.inr ⟨b, rfl⟩)⟩
    rw [y₂] at u
    rw [q, u] at v
    exact q.trans (by rw [(mul_eq_right₀ (a₂ b)).1 v.symm, one_smul])
  have scale (Ψ : submoduleInProof_79 X.Ω X.lattice (s ^ 2)) (h : ∀ a,
    IsAlgebraic ℚ (Ψ.1 (explicitBounds_6 a))) :
      ∃ N : ℕ, N ≠ 0 ∧ ∀ a, N * Ψ.1 (explicitBounds_6 a) ∈ (abc_and_logarithmicRadicalBound ι).toSubring.map e := by
    choose z hz using fun a => GroundNumberFieldCondition.xIdentity_10 e (h a)
    have : z ∈ Submodule.span AlgebraicClosureCarrier (Set.range y) := by
      refine vMemSubmodule e ?_
      rw [show e ∘ z = LinearMap.funLeft ℂ ℂ explicitBounds_6 Ψ.1 from funext hz]
      refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (span Ψ.2))
      rintro _ ⟨b, rfl⟩
      exact Submodule.mem_comap.2 (Submodule.subset_span ⟨_, ⟨b, rfl⟩, funext (y₂ b)⟩)
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 this
    obtain ⟨j, hj⟩ :=
      pow_unbounded_of_one_lt (∑ b, ‖ι (c b)‖) (EmbeddingInProof.pStrictBound_2 (p := p))
    refine ⟨p ^ j, pow_ne_zero _ (Fact.out : p.Prime).ne_zero, fun a =>
      ⟨(p ^ j : ℕ) * (∑ b, c b • y b) a, ?_, by
      rw [map_mul, map_natCast, hz]⟩⟩
    change _ ∈ abc_and_logarithmicRadicalBound ι
    rw [Finset.sum_apply, Finset.mul_sum]
    refine sum_mem fun b _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    refine mul_mem (abcAndLogarithmicRadicalBoundIffIs.2 ?_) (y₁ b a)
    rw [map_mul, map_natCast, norm_mul, Nat.cast_pow, norm_pow, EmbeddingInProof.padicAlgClIdentity_3,
      inv_pow,
      inv_mul_le_one₀ (pow_pos (one_pos.trans EmbeddingInProof.pStrictBound_2) _)]
    exact (Finset.single_le_sum (fun b _ => norm_nonneg (ι (c b))) (Finset.mem_univ b)).trans hj.le
  choose N N₁ N₂ using fun x : _ × Fin m =>
    scale (∑ j, (t j).1 ω ^ (x.2 : ℕ) • ρ (t j) (G x.1)) fun a' => by
    rw [Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun j _ =>
      ((low.map _).isAlgebraicAdjoin_4.pow _).mul ?_
    obtain ⟨n, n₀, h⟩ := X.nNeAddSubgroup a'
    obtain ⟨u, u₁, lamSubmodule⟩ := X.latticeMembership (t j) (n := 2 * n) (by positivity) a'
    rw [← X.oneNeZeroOneSmulEq (ρ _ (G x.1)).2 (conj _ _) n₀ (lamSubmodule n h) u₁, ← y₂]
    exact ((AlgebraicClosure.isAlgebraic ℚ).1 _).algHom ((t j).1.toRingHom.comp e).toRatAlgHom
  refine ⟨_, (fun x => ((N x : ℂ) • ∑ j, (t j).1 ω ^ (x.2 : ℕ) • ρ (t j) (G x.1)).1) ∘
    (Fintype.equivFin _).symm,
    (Fintype.equivFin _).surjective.forall.2 fun x => ?_, span.trans (Submodule.span_le.2 ?_)⟩
  · rw [Function.comp_apply, Equiv.symm_apply_apply]
    refine ⟨Subtype.prop (p := (· ∈ submoduleInProof_79 X.Ω X.lattice (s ^ 2))) _, fun σ => ?_, N₂ x⟩
    convert conj σ _ using 2
    rw [heightConjectureIffRoot, map_natCast]
    exact congrArg _ ((ht x.1).1 x.2 σ).symm
  rintro _ ⟨b, rfl⟩
  rw [(Fintype.equivFin _).symm.surjective.range_comp]
  refine Submodule.mem_comap (f := Submodule.subtype _).1 (Submodule.span_le.2 ?_ (ht b).2)
  rintro _ ⟨i, rfl⟩
  exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℂ).2 (N₁ (b, i)))).1
    (Submodule.mem_comap.2 (Submodule.subset_span ⟨(b, i), rfl⟩))

theorem contInfinitePlace : NumberFieldAlgebraicNumbersCondition_11 := by
  rintro K _ e g k X w E r s π hr s₀ hs vanishingIdealEqIdeal existsMvPolynomialTotalDegree cont ⟨κ, infinitePlaceInProof, hκ⟩
  have r₀ (j) : r ^ j ≠ 0 := by positivity
  have lift (γ : explicitBoundsDimCondition K) : ∃ σ : subgroupRingAut_2 (e '' K), ∀ z, σ.1 (e z) = e (γ.1 z) :=
    (existsRingAut e γ.1).elim fun σ h => ⟨⟨σ, by
      rintro _ ⟨x, m, rfl⟩; rw [h, γ.2 x m]⟩, h⟩
  have fix {d F} (hd : Even d) (h : ActionCondition X.Ω X.lattice d F) (c : ∀ σ,
    ActionCondition_2 σ.1 (X.action σ) F F) {j a}
      (ha : r ^ j • a ∈ X.lattice) {z} (hz : F (explicitBounds_6 a) = e z) (γ : explicitBoundsDimCondition K)
        (f : ExplicitBoundsDimConditionCondition E.e 1 γ.1) : γ.1 z = z := by
    obtain ⟨σ, hσ⟩ := lift γ
    refine e.injective ((hσ z).symm.trans (hz ▸ monoDvdMulLeftEq hd h (c σ) (r₀ j) ha
      (existsMvPolynomialTotalDegree σ _ hσ f (j + j) _ ?_)))
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, pow_add, mul_nsmul,
      aIdentity_9 (r₀ j)]
  refine ⟨?_, fun d F hd h c j a ha z hz lt => ?_⟩
  · obtain ⟨n, Φ, hΦ, span⟩ := latticeLeSubmodule s₀ hs cont infinitePlaceInProof hκ
    have ev := hs.pow_of_ne_zero two_ne_zero
    choose v v₁ v₂ using fun (t : {a // ∃ j, r ^ j • a ∈ X.lattice}) i => (hΦ i).2.2 t
    obtain ⟨m, A, B, rat, back, dual⟩ := abcAndLogarithmicRadicalBound E e v₁ (fun γ ⟨a, j, ha⟩ => by
      obtain ⟨σ, hσ⟩ := lift γ
      obtain ⟨a', h⟩ := X.relativeInequalityAtGtInl σ (r₀ j) a
      exact ⟨⟨a', j, h.lMembership (r₀ j) ha⟩, funext fun i => e.injective (by
        rw [Function.comp_apply, ← hσ, v₂, v₂,
          monoDvdMulLeftEq ev (hΦ i).1 ((hΦ i).2.1 σ) (r₀ j) ha h])⟩)
      fun γ f t i => t.2.elim fun _ ha => fix ev (hΦ i).1 (hΦ i).2.1 ha (v₂ t i).symm γ f
    have form (l) : ∑ i, e (A l i) • Φ i ∈ submoduleInProof_79 X.Ω X.lattice (s ^ 2) :=
      sum_mem fun i _ => Submodule.smul_mem _ _ (hΦ i).1
    have val (l t) : e ((A *ᵥ v t) l) = (∑ i, e (A l i) • Φ i) (explicitBounds_6 t) := by
      simp [mulVec, dotProduct, v₂]
    refine ⟨m, _, ⟨form, fun l j a ha => ⟨_, (back ⟨a, j, ha⟩).2 l, val _ _⟩, fun F h => ?_⟩,
      fun σ l =>
      Finset.sum_induction _ (fun F => ActionCondition_2 σ.1 (X.action σ) F F) (fun _ _ => .add)
        (fun _ => ⟨1, one_ne_zero, fun _ _ => map_zero _⟩) fun i _ => ?_⟩
    · generalize hψ : (fun l => ∑ i, e (A l i) • Φ i) = ψ
      simp only [congrFun hψ] at form val ⊢
      obtain ⟨c, rfl⟩ :=
        (Submodule.mem_span_range_iff_exists_fun ℂ (v := ψ)).1 (Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun l => e (B i l), sub_eq_zero.1
          (fEqZero_18 (X := X) hr (sub_mem (sum_mem fun l _ =>
            Submodule.smul_mem _ _ (form l))
            (show _ ∈ submoduleInProof_79 _ _ _ from (hΦ i).1)).1.continuousInProof fun j a ha => ?_)⟩
        rw [Pi.sub_apply, ← v₂ ⟨a, j, ha⟩, ← (back _).1, mulVec, dotProduct, map_sum]
        simp [val]) (span h))
      exact ⟨c, rfl, fun q => dual c fun t => t.2.elim fun j ha => by
        simpa only [dotProduct, Function.comp, val, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul] using q j _ ha⟩
    · simpa only [σ.2 _ ⟨_, rat l i, rfl⟩] using ((hΦ i).2.1 σ).smul (e (A l i))
  obtain ⟨u, hu⟩ := PlaceImpl.isAlgClosureAlgebraicClosure K E.p E.e z (fix hd h c ha hz)
  have val {a : K} : a ∈ localRingImpl w ↔ ‖E.e a‖ ≤ 1 :=
    valuationIffNorm_3 ⟨E.p, E.e, E.above⟩
  obtain ⟨b, hb⟩ : (show localRingImpl w from π) ∣ ⟨u, val.2 (hu ▸ lt.le)⟩ := by
    rw [← Ideal.mem_span_singleton, ← Irreducible.maximalIdeal_eq (R := localRingImpl w) vanishingIdealEqIdeal]
    refine fun q => q.exists_right_inv.elim fun b hb =>
      (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) lt
      (val.1 b.2)).ne ?_
    rw [hu, ← norm_mul, ← map_mul, show (u : AlgebraicClosureCarrier) * _ = 1 from congrArg (fun x : localRingImpl w =>
      ((x : K) : AlgebraicClosureCarrier)) hb,
      map_one, norm_one]
  refine ⟨z / (π : K), abcAndLogarithmicRadicalBoundIffIs.2 ?_, by rw [map_div₀, hz]⟩
  rw [map_div₀, norm_div, hu, show (u : AlgebraicClosureCarrier) = (π : K) * (b : K) from congrArg
    (fun x : localRingImpl w => ((x : K) : AlgebraicClosureCarrier)) hb,
    map_mul, norm_mul]
  exact div_le_one_of_le₀ (mul_le_of_le_one_right (norm_nonneg _) (val.1 b.2)) (norm_nonneg _)

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition
namespace ExplicitAbelianVarieties

theorem goodModel : NumberFieldCondition_29 := by
  refine fun K _ A w => ⟨fun good => ?_, fun ⟨G, p, _, _, φ⟩ => powOneAlgebraMap K A w ⟨G, p, φ⟩⟩
  have model {r : ℕ} (hr : r.Prime) :=
    goodIsAlgebraicNe hr lawIsLocalRing lawAlgebraMap properSmooth
    (basisSuccPredEqOfPos hr.two_le) (contRetract hr.two_le) contInfinitePlace
    (contNeZero hr.two_le) coverLaw K A w
  obtain ⟨E⟩ : Nonempty (CharZeroIsAlgClosedCondition_7 w) := (isMaximalIdeal_2 w).map fun E => ⟨E.p, E.e, E.above⟩
  obtain ⟨G, _, _, ⟨φ⟩⟩ := (Ne.ne_or_ne E.p (show 2 ≠ 3 by decide)).elim
    (fun h => model Nat.prime_two E h.symm good) fun h => model Nat.prime_three E h.symm good
  exact ⟨G, ‹_›, ‹_›, geometricallyConnected φ, ⟨φ⟩⟩

end ExplicitAbelianVarieties

end
