import P.FaltingsHeightBounds.GaussValuationResidues.MonotoneFactorialCondition

open AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 ThetaConstants ThetaConstants.repEqZero Matrix Module
noncomputable section
namespace Arithmetic.AbelianHeights.Dual
namespace AlgebraicNumbersSubfieldCondition

variable {n : Type} [Fintype n] [DecidableEq n]

theorem matrixIffCastAdd {L : AddSubgroup (ZmultiplesCarrier n)} (h : L ≤ ChartsAndUniformization.submoduleInProof_19 n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ ChartsAndUniformization.submoduleInProof_19 n, m • a ∈ L) : ∃ T l, AevalMatrixCondition L T l ∧ ∃ A : Matrix (Fin 4) (Fin 4) ℤ,
      ∀ a, a ∈ ChartsAndUniformization.submoduleInProof_19 (subringAlgebraicNumbers n) ↔ ∀ i : Fin 4, AddSubgroupCondition L (continuousLinearMapProj (i.castAdd 4) (T a)) ∧
        continuousLinearMapProj (i.natAdd 4) (T a) - ∑ j, A i j • continuousLinearMapProj (j.castAdd 4) (T a) ∈ L := by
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
    A, fun a => (t₂ a).symm.trans forall_and.symm⟩
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - linearMapProj_2 A _ i = y (_ - linearMapProj_2 A _ i)
  rw [map_sub, sumIdentity_108, sumIdentity_108, map_sum]
  simp only [map_zsmul]
  rfl

end AlgebraicNumbersSubfieldCondition

theorem kerFinProdFinEquiv : AlgebraicNumbersSubfieldCondition := by
  intro K M A e ε g X π h
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, a₀, sh⟩ := AlgebraicNumbersSubfieldCondition.matrixIffCastAdd h.ker.1 m0 hm
  let q : Fin (8 * g) ≃ subringAlgebraicNumbers (Fin g) := finProdFinEquiv.symm.trans (Equiv.sigmaEquivProd _ _).symm
  obtain ⟨W, w, lin⟩ : ∃ W, subringMvPolynomial W ∧ MatrixCondition_7 W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := symIdentity_14 z.sp
    obtain ⟨-, s, w₂⟩ := matrixDistinct_2 (blockDiagonalInProof fun _ : Fin 8 => X.minpolyIdentity.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (existsEncArr a) :)⟩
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
  have la : ∀ b, b ∈ ChartsAndUniformization.submoduleInProof_19 _ ↔ aevalIff_2 q.symm b ∈ ChartsAndUniformization.submoduleInProof_19 _ := fun b =>
    ⟨aevalIffMembership q.symm, fun o => by simpa only [aevalIffEqA] using aevalIffMembership q o⟩
  refine ⟨W.submatrix q q, φ, l, ⟨h, submatrixInProof_2 q w, iso, fun x => ⟨_, fun i => pi i (linearIndependentIdentity x)⟩, low, up⟩,
    fun γ f => ⟨f, ?_⟩, a₀, fun b => (la b).trans (sh _)⟩
  obtain ⟨c, c0, k⟩ := z.lift h f
  refine ⟨c, c0, fun N U d u => ⟨aevalIff_2 q ∘ₗ T.symm.toLinearMap ∘ₗ toFunMapAdd_2 (fun _ : Fin 8 => U) ∘ₗ
    T.toLinearMap ∘ₗ aevalIff_2 q.symm, fun i a => ?_, fun a o => ?_⟩⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, blockDiagonalEq]
    rfl
  · have := aevalIffMembership q (k N U d u (aevalIff_2 q.symm a) (by rw [← map_nsmul]; exact aevalIffMembership q.symm o))
    rwa [map_sub, aevalIffEqA] at this

end Arithmetic.AbelianHeights.Dual
