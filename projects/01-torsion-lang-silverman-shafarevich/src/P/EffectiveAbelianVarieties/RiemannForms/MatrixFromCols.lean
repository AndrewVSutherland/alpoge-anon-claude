import P.EffectiveAbelianVarieties.AnalyticCones.MatrixFromCols

open AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix Module
noncomputable section
namespace ThetaConstants.repEqZero

variable {K M : snocLast} {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : ZmultiplesCarrier (Fin g) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

theorem sumIdentity_187 {L : AddSubgroup (ZmultiplesCarrier n)} (h : L ≤ ChartsAndUniformization.submoduleInProof_19 n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ ChartsAndUniformization.submoduleInProof_19 n, m • a ∈ L) : ∃ T l, AevalMatrixCondition L T l ∧
      ∃ (i : _) (c : Fin 8 → ℤ), c i = 1 ∧ ∀ a ∈ ChartsAndUniformization.submoduleInProof_19 _, ∑ j, c j • continuousLinearMapProj j (T a) ∈ L := by
  obtain ⟨A, s, a₁, a₂, e⟩ := mulEqAdd_17 m0
  let σ : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let p : ZmultiplesCarrier (subringAlgebraicNumbers n) →ₗ[ℚ] Fin 4 → ZmultiplesCarrier n := LinearMap.pi fun i => continuousLinearMapProj (σ (.inl i))
  let q : ZmultiplesCarrier (subringAlgebraicNumbers n) →ₗ[ℚ] Fin 4 → ZmultiplesCarrier n := LinearMap.pi fun i => continuousLinearMapProj (σ (.inr i))
  have all : ∀ {P : ZmultiplesCarrier n → Prop} {a : ZmultiplesCarrier (subringAlgebraicNumbers n)}, (∀ i, P (p a i)) → (∀ i, P (q a i)) →
      ∀ i, P (continuousLinearMapProj i a) := fun h₁ h₂ i => by
    obtain ⟨i | i, rfl⟩ := σ.surjective i
    exacts [h₁ i, h₂ i]
  have injectiveIdentity : ∀ u v, ∃ a, p a = u ∧ q a = v := fun u v =>
    ⟨linearIndependentIdentity fun i => Sum.elim u v (σ.symm i), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inl i)), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inr i))⟩
  have sp : ∀ a b, subIsSymm a b = complLinearMap (p a) (p b) + complLinearMap (q a) (q b) := fun a b => by
    rw [sumIdentity_40, ← σ.sum_comp, Fintype.sum_sum_type, linearMapIdentity_5, linearMapIdentity_5]
    rfl
  let r := q - linearMapProj_2 A ∘ₗ p
  let L' : AddSubgroup (ZmultiplesCarrier (subringAlgebraicNumbers n)) :=
    { carrier := {a | (∀ i, p a i ∈ addSubgroupInProof_26 L) ∧ ∀ i, r a i ∈ L}
      zero_mem' := by
        rw [Set.mem_ofPred_eq, map_zero, map_zero]
        exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
      add_mem' := fun x y => by
        rw [Set.mem_ofPred_eq, map_add, map_add]
        exact ⟨fun i => add_mem (x.1 i) (y.1 i), fun i => add_mem (x.2 i) (y.2 i)⟩
      neg_mem' := fun x => by
        rw [Set.mem_ofPred_eq, map_neg, map_neg]
        exact ⟨fun i => neg_mem (x.1 i), fun i => neg_mem (x.2 i)⟩ }
  have le : L ≤ addSubgroupInProof_26 L := fun a p b q => zIdentity_12 (h p) (h q)
  have low : ∀ a, (∀ i, continuousLinearMapProj i a ∈ L) → a ∈ L' := fun a x =>
    ⟨fun i => le (x _), fun i => sub_mem (x _) (gMembership_8 A (u := p a) (fun i => x _) i)⟩
  have up : ∀ a ∈ L', ∀ i, m • continuousLinearMapProj i a ∈ ChartsAndUniformization.submoduleInProof_19 n := fun a x =>
    all (P := fun y => m • y ∈ ChartsAndUniformization.submoduleInProof_19 n) (fun i => submoduleMembership_35 k (x.1 i)) fun i => submoduleMembership_35 k (by
      have := add_mem (le (x.2 i)) (gMembership_8 A x.1 i)
      exact sub_add_cancel (q a i) _ ▸ this)
  have st : AddMonoidEndSubmoduleData (M := ⊥) 1 m L' := ⟨m0, fun a => (addMemAddSubgroup h m0 k a₁ a₂ e (p a) (q a)).trans
      ⟨fun x b y => sp a b ▸ x _ _ y.1 y.2, fun x u v y₁ y₂ => by
        obtain ⟨b, rfl, rfl⟩ := injectiveIdentity u v
        exact sp a b ▸ x b ⟨y₁, y₂⟩⟩,
    fun a x => submoduleIff_18.2 fun i => map_nsmul (continuousLinearMapProj i) m a ▸ up a x i, fun g a a' x y => by
      have := submoduleIff_18.1 (QuotientAddGroup.eq_iff_sub_mem.1 x)
      have := sub_mem y (low (m • (a - a')) fun i => map_nsmul (continuousLinearMapProj i) m (a - a') ▸ k _ (this i))
      rwa [smul_sub, sub_sub_cancel] at this⟩
  have : NumberField (⊥ : snocLast) :=
    { to_finiteDimensional := (inferInstance : FiniteDimensional ℚ (⊥ : IntermediateField ℚ AlgebraicNumbers)) }
  obtain ⟨T, t₁, t₂⟩ := st.valuationEqOne_4
  refine ⟨T, m * m, ⟨t₁, mul_ne_zero m0 m0, fun a x => (t₂ a).1 (low _ x), fun a x i =>
    mul_smul m m (continuousLinearMapProj i (T a)) ▸ k _ (up _ ((t₂ a).2 x) i), fun y y₁ y₂ a x => (t₂ _).1 ?_⟩,
    σ (.inr 0), fun j => Sum.elim (fun i => -A 0 i) (Pi.single 0 1) (σ.symm j), by simp, fun a x => ?_⟩
  swap
  · convert ((t₂ _).2 x).2 0 using 1
    change _ = q _ 0 - linearMapProj_2 A (p _) 0
    rw [← σ.sum_comp, Fintype.sum_sum_type, sumIdentity_108]
    simp [p, q, Pi.single_apply, sub_eq_neg_add]
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - linearMapProj_2 A _ i = y (_ - linearMapProj_2 A _ i)
  rw [map_sub, sumIdentity_108, sumIdentity_108, map_sum]
  simp only [map_zsmul]
  rfl

theorem aevalAevalEqEvalEval (h : KerIsOfFinAddOrderRangeKerData A X π) (q : n ≃ subringAlgebraicNumbers (Fin g)) :
    ∃ (W : Matrix n n ℂ) (φ : Fin 8 → ZmultiplesCarrier n →ₗ[ℚ] _) (l : ℕ)
    (ψ : ZmultiplesCarrier (Fin g) →ₗ[ℚ] _) (χ : _ →ₗ[ℚ] ZmultiplesCarrier (Fin g)), subfieldInProof_2 X π W φ l ∧ (∀ γ, subgroupRingAut A ε γ → KInProof ε π φ γ) ∧ MatrixCondition_7 X.Ω W ψ ∧
      MatrixCondition_7 W X.Ω χ ∧ (∀ a ∈ ChartsAndUniformization.submoduleInProof_19 _, π (χ a) = 0) ∧ (∀ a, χ (ψ a) = a) ∧ ∀ a, π a = 0 ↔ ψ a ∈ ChartsAndUniformization.submoduleInProof_19 _ := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, i₀, d, d₁, sl⟩ := sumIdentity_187 h.ker.1 m0 hm
  obtain ⟨W, w, lin⟩ : ∃ W, subringMvPolynomial W ∧ MatrixCondition_7 W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := symIdentity_14 z.sp
    obtain ⟨-, s, w₂⟩ := matrixDistinct_2 (blockDiagonalInProof fun _ : Fin 8 => X.minpolyIdentity.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (existsEncArr a) :)⟩
  obtain ⟨P, J, i, s⟩ := existsSymDistinctInjective w
  obtain ⟨P', J', i', s'⟩ := existsSymDistinctInjective (blockDiagonalInProof fun _ : Fin 8 => X.minpolyIdentity.sg)
  have li : MatrixCondition_7 _ W T.symm.toLinearMap := (s'.natDegreeNeEval s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show i' z (T a) = T (i z a) from ((s.natDegreeNeEval s').1 lin z a).symm]
    simp
  have rr : ∀ a, aevalIff_2 q.symm (aevalIff_2 q a) = a := aevalIffEqA q.symm
  let φ (i : Fin 8) := (continuousLinearMapProj i ∘ₗ T.toLinearMap) ∘ₗ aevalIff_2 q.symm
  have pi : ∀ i a, φ i (aevalIff_2 q (T.symm a)) = continuousLinearMapProj i a := fun i a => by
    simp only [φ, LinearMap.comp_apply, rr, LinearEquiv.coe_coe, T.apply_symm_apply]
  have low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ ChartsAndUniformization.submoduleInProof_19 _ := fun a o => by
    simpa only [aevalIffEqA] using aevalIffMembership q (z.low (aevalIff_2 q.symm a) o)
  have up : ∀ a ∈ ChartsAndUniformization.submoduleInProof_19 _, ∀ i, π (l • φ i a) = 0 := fun a k i => z.up _ (aevalIffMembership q.symm k) i
  have l1 : MatrixCondition_7 (W.submatrix q q) W (aevalIff_2 q.symm) := by
    simpa using submatrixAevalIff q.symm (W.submatrix q q)
  have iso : subsemiringDep (W.submatrix q q) X.Ω φ l := ⟨fun i => linearMapCompApply l1 (linearMapCompApply lin (blockDiagonalInProof_2 i)),
    fun a b => ((sumIdentity_40 _ _).symm.trans (z.sp _ _)).trans (aevalIffIdentity_5 q.symm a b), z.ne,
    fun i a k => h.ker.1 (up a k i)⟩
  have id : ∀ a, (∑ j, d j • φ j) (aevalIff_2 q (T.symm (inj (m := fun _ : Fin 8 => Fin g) i₀ a))) = a := fun a => by
    simp [pi, injEqSingle, Pi.single_apply, d₁]
  have rtImpl : ∀ a ∈ ChartsAndUniformization.submoduleInProof_19 _, π ((∑ j, d j • φ j) a) = 0 := fun a o => by
    rw [LinearMap.sum_apply]
    exact sl _ (aevalIffMembership q.symm o)
  refine ⟨W.submatrix q q, φ, l, aevalIff_2 q ∘ₗ T.symm.toLinearMap ∘ₗ inj (m := fun _ : Fin 8 => Fin g) i₀,
    ∑ j, d j • φ j, ⟨h, submatrixInProof_2 q w, iso, fun x => ⟨_, fun i => pi i (linearIndependentIdentity x)⟩, low, up⟩, fun γ f => ⟨f, ?_⟩,
    linearMapCompApply (linearMapCompApply (blockDiagonalInj (W := fun _ : Fin 8 => X.Ω) i₀) li) (submatrixAevalIff q W), ?_, rtImpl, id,
    fun a => ⟨fun o => low _ fun i => ?_, fun o => id a ▸ rtImpl _ o⟩⟩
  · obtain ⟨c, c0, k⟩ := z.lift h f
    refine ⟨c, c0, fun N U d u => ⟨aevalIff_2 q ∘ₗ T.symm.toLinearMap ∘ₗ toFunMapAdd_2 (fun _ : Fin 8 => U) ∘ₗ
      T.toLinearMap ∘ₗ aevalIff_2 q.symm, fun i a => ?_, fun a o => ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, blockDiagonalEq]
      rfl
    · have := aevalIffMembership q (k N U d u (aevalIff_2 q.symm a) (by rw [← map_nsmul]; exact aevalIffMembership q.symm o))
      rwa [map_sub, aevalIffEqA] at this
  · obtain ⟨_, _, _, s₁⟩ := existsSymDistinctInjective (submatrixInProof_2 q w)
    obtain ⟨_, _, _, s₂⟩ := existsSymDistinctInjective X.minpolyIdentity.sg
    exact (s₁.natDegreeNeEval s₂).2 fun z a => by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul, (s₁.natDegreeNeEval s₂).1 (iso.lin _) z a]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, injEqSingle]
    by_cases c : i = i₀
    · rwa [c, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne c, map_zero]

open AlgebraicGeometry in
theorem matrixFromCols_3 (h : KerIsOfFinAddOrderRangeKerData A X π) {W : Matrix n n ℂ} (w : subringMvPolynomial W) {ψ : ZmultiplesCarrier (Fin g) →ₗ[ℚ] ZmultiplesCarrier n}
    {χ : ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier (Fin g)} (l₁ : MatrixCondition_7 X.Ω W ψ) (l₂ : MatrixCondition_7 W X.Ω χ) (i : ∀ a, χ (ψ a) = a)
    (k' : ∀ a ∈ ChartsAndUniformization.submoduleInProof_19 _, π (χ a) = 0)
    (k : ∀ a, π a = 0 ↔ ψ a ∈ ChartsAndUniformization.submoduleInProof_19 _) {U} {t : Fin g → _} {u : _ →+ EncArrTopEncData A e} (hu : OpensSurjSurjectiveData (U := U) t u) :
    ∃ (N : Matrix n (Fin g) ℂ) (R : Matrix (Fin g) n ℂ), (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
      (∀ m : n ⊕ n → ℤ, u (R *ᵥ fromCols W 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧ ∀ z, u z = 0 ↔
      ∃ m : n ⊕ n → ℤ, N *ᵥ z = fromCols W 1 *ᵥ fun j => (m j : ℂ) := by
  obtain ⟨j, ⟨rfl, s, ⟨k₁, -⟩, U', t', u', N₀, x, inlInr_2, q⟩, p⟩ := h.analyticAtGtPolynomial
  have o : ⊤ ≤ (u 0).xIdentity_2 ⁻¹ᵁ U' := (u'.map_zero.trans u.map_zero.symm) ▸ x.mem
  obtain ⟨L, hL⟩ : ∃ L : Module.End ℂ (Fin (AllData.dim A) → ℂ), ∀ z, u z = u' (L z) :=
    ⟨_, (hSubmoduleZModEqLeAddLeft.rangeEqIdeal x).2.2 _ u _ (hSubmoduleZModEqLeAddLeft.mapZeroMemNhds hu) (differentiableAt_pi.2 fun i =>
      (hu.differentiableAtGtTop U' (t' i)).2.differentiableAt ((hu.differentiableAtGtTop U' (t' i)).1.mem_nhds o)).hasFDerivAt⟩
  obtain ⟨N, hN⟩ := l₁
  obtain ⟨N', hN'⟩ := l₂
  obtain ⟨P, hP⟩ := s.algebraMapEqAeval
  obtain ⟨P', hP'⟩ := w.algebraMapEqAeval
  rw [← hP] at q
  rw [← hP, ← hP'] at hN hN'
  have lieLeNorm : ∀ a, N' *ᵥ N *ᵥ P a = P a := fun a => denseRangeInProof_3.induction_on a
    (isClosed_eq (by fun_prop) (by fun_prop)) fun a => by rw [← hN, ← hN', i]
  have pl : ∀ m : n ⊕ n → ℤ, (fromCols W 1 *ᵥ fun j => (m j : ℂ)) =
      P' (weierstrassPIdentity (m ∘ Sum.inl, m ∘ Sum.inr)) := fun m => by
    rw [fromCols_mulVec, one_mulVec, hP', ThetaCharacteristics.K.mapsToIdentity]
    congr 1
  have z0 : ∀ b, j (existsEncArr b) = 0 ↔ ψ b ∈ ChartsAndUniformization.submoduleInProof_19 _ := fun b => by
    rw [← p, map_eq_zero_iff _ (injectiveInProof_3 A e rfl), k]
  have o' : ⊤ ≤ (u' 0).xIdentity_2 ⁻¹ᵁ U := (u.map_zero.trans u'.map_zero.symm) ▸ hu.mem
  obtain ⟨L', hL'⟩ : ∃ L : Module.End ℂ (Fin (AllData.dim A) → ℂ), ∀ z, u' z = u (L z) :=
    ⟨_, (hSubmoduleZModEqLeAddLeft.rangeEqIdeal hu).2.2 _ u' _ (hSubmoduleZModEqLeAddLeft.mapZeroMemNhds x) (differentiableAt_pi.2 fun i =>
      (x.differentiableAtGtTop U (t i)).2.differentiableAt ((x.differentiableAtGtTop U (t i)).1.mem_nhds o')).hasFDerivAt⟩
  refine ⟨N * (N₀⁻¹ * LinearMap.toMatrix' L), LinearMap.toMatrix' L' * (N₀ * N'), fun z => ?_, fun m => ?_,
    fun z => ?_⟩
  · obtain ⟨a, ha⟩ := P.surjective (N₀⁻¹ *ᵥ L z)
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    rw [← hL', ← ha, lieLeNorm, ha, mulVec_mulVec, mul_nonsing_inv _ inlInr_2.isUnit, one_mulVec, ← hL]
  · obtain ⟨b, r⟩ := PadicAlgClRingAutTheory.xIdentity_7 (SpanBoundArithmeticActionCondition.isRatInProof_2 (m ∘ Sum.inl, m ∘ Sum.inr))
    rw [pl, ← r, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← hL', ← hN', ← q, ← p,
      k' b (PadicAlgClRingAutTheory.submoduleIff_7.2 ⟨_, r⟩), map_zero]
  obtain ⟨a, ha⟩ := P.surjective (N₀⁻¹ *ᵥ L z)
  have := q a
  rw [ha, mulVec_mulVec, mul_nonsing_inv _ inlInr_2.isUnit, one_mulVec] at this
  rw [hL, ← this, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← ha]
  refine ⟨fun o => ?_, fun ⟨m, o⟩ => ?_⟩
  · obtain ⟨b, rfl⟩ := xIdentity_17 one_ne_zero (x := a) (by simpa using k₁ o)
    obtain ⟨m, o⟩ := PadicAlgClRingAutTheory.submoduleIff_7.1 ((z0 b).1 o)
    exact ⟨Sum.elim m.1 m.2, by rw [pl, ← hN, o]; rfl⟩
  · obtain ⟨b, r⟩ := PadicAlgClRingAutTheory.xIdentity_7 (SpanBoundArithmeticActionCondition.isRatInProof_2 (m ∘ Sum.inl, m ∘ Sum.inr))
    rw [pl, ← r] at o
    obtain rfl : a = existsEncArr (χ b) := P.injective (by rw [hN', ← o, lieLeNorm])
    rw [← hN] at o
    exact (z0 _).2 (PadicAlgClRingAutTheory.submoduleIff_7.2 ⟨_, (P'.injective o).trans r⟩)

end ThetaConstants.repEqZero

end
