import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.ContNeZero
import P.EffectiveAbelianVarieties.RationalPeriodLattices.Preimage
import P.EffectiveAbelianVarieties.RiemannForms.MatrixFromCols

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix ThetaConstants ThetaConstants.repEqZero

variable {g h k r : ℕ} {Γ : Subgroup (RingAut ℂ)} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ}
  {ι : Type} [Fintype ι]

theorem matrixConditionEqSum (mvPowerSeriesPderiv : subringMvPolynomial Ω) (hW : subringMvPolynomial W) {φ : ι → ZmultiplesCarrier (Fin g) →ₗ[ℚ] ZmultiplesCarrier (Fin h)}
    (linear : ∀ i, MatrixCondition_7 Ω W (φ i)) (d : ι → ℤ) : ∃ T : V (Fin g) →L[ℝ] V (Fin h),
      MatrixCondition_35 Ω W T.toLinearMap ∧ ∀ a, T (existsEncArr a) = existsEncArr (∑ i, d i • φ i a) := by
  obtain ⟨T, hT⟩ := existsBasisFunProd (∑ i, d i • φ i)
  obtain ⟨⟨_, _, _, s⟩, _, _, _, t⟩ := And.intro (existsSymDistinctInjective mvPowerSeriesPderiv) (existsSymDistinctInjective hW)
  obtain ⟨M, hM⟩ := (s.natDegreeNeEval t (φ := ∑ i, d i • φ i)).2 fun z a => by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul, (s.natDegreeNeEval t).1 (linear _) z a]
  exact ⟨T, ⟨⟨M, fun x => denseRangeInProof_3.induction_on (p := fun x => mapsToIdentity W (T x) = M *ᵥ mapsToIdentity Ω x) x
    (isClosed_eq (by unfold mapsToIdentity ofRealIdentity; fun_prop) (by unfold mapsToIdentity ofRealIdentity; fun_prop)) fun a => by rw [hT, hM]⟩,
      fun a => ⟨_, hT a⟩⟩, fun a => by simp only [hT, LinearMap.sum_apply, LinearMap.smul_apply]⟩

theorem SubgroupRingAutMatrixActionData.spanIdentity_40 (X : SubgroupRingAutMatrixActionData g k Γ) (hW : subringMvPolynomial W) {φ : ι → ZmultiplesCarrier (Fin h) →ₗ[ℚ] ZmultiplesCarrier (Fin g)}
    (linear : ∀ i, MatrixCondition_7 W X.Ω (φ i)) (isometry : ∀ a b, ∑ i, subIsSymm (φ i a) (φ i b) = subIsSymm a b)
    (gEqInl : ∀ x : ι → ZmultiplesCarrier (Fin g), ∃ a, ∀ i, φ i a = x i) (low : ∀ a, (∀ i, φ i a ∈ X.lattice) → a ∈ submoduleInProof_19 _) {l : ℕ}
    (l₀ : l ≠ 0) (up : ∀ a ∈ submoduleInProof_19 _, ∀ i, l • φ i a ∈ X.lattice) : ∃ Y : SubgroupRingAutMatrixActionData h l Γ, Y.Ω = W ∧ ∀ σ (n : ℕ),
      (∀ y, n • y = 0 → X.action σ y = y) → ∀ y, n • y = 0 → Y.action σ y = y := by
  let L := ⨅ i, X.lattice.comap (φ i).toAddMonoidHom
  have mem {a} : a ∈ L ↔ ∀ i, φ i a ∈ X.lattice := AddSubgroup.mem_iInf
  have move (σ a) : ∃ a', ∀ i, X.action σ (φ i a) = φ i a' := by
    choose x hx using fun i => QuotientAddGroup.mk_surjective (X.action σ (φ i a))
    exact (gEqInl x).imp fun _ o i => (hx i).symm.trans (congrArg _ (o i).symm)
  obtain ⟨Φ, hΦ⟩ := existsAddMonoidEnd X.action (fun i => (QuotientAddGroup.mk' _).comp (φ i).toAddMonoidHom) L
    (fun a o => mem.2 fun i => (QuotientAddGroup.eq_zero_iff _).1 (o i)) move fun σ a o => ⟨0, zero_mem _, fun i =>
      (congrArg _ ((QuotientAddGroup.eq_zero_iff _).2 (mem.1 o i))).trans ((map_zero _).trans (map_zero _).symm)⟩
  have pull (σ) := X.preimageImpl hW linear isometry one_ne_zero (fun a o i => nsmul_mem (mem.1 o i) 1) σ (u := Φ σ)
    fun a a' e i => by
      obtain ⟨c, hc⟩ := move σ a
      rw [one_smul, one_smul, hc, QuotientAddGroup.eq_iff_sub_mem, ← map_sub]
      exact mem.1 (QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ a c hc).symm.trans e)) i
  refine ⟨⟨W, L, Φ, hW, l₀, fun a o => low a (mem.1 o), fun a o => mem.2 fun i => map_nsmul (φ i) l a ▸ up a o i,
    fun σ => (pull σ).1, fun σ => (pull σ).2⟩, rfl, fun σ n fix y hy => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact hΦ σ a a fun i => fix _ ((QuotientAddGroup.eq_zero_iff (n • φ i a)).2
    (map_nsmul (φ i) n a ▸ mem.1 ((QuotientAddGroup.eq_zero_iff (n • a)).1 hy) i))

theorem contRetract (hr : 2 ≤ r) : NumberFieldAlgebraicNumbersCondition_7 r := fun K _ e g k X p _ ι nd existsMvPolynomialTotalDegree cont => by
  obtain ⟨T, l, z, i₀, d, d₁, retract⟩ := sumIdentity_187 X.le X.ne_zero X.exponent
  let q : Fin (8 * g) ≃ subringAlgebraicNumbers (Fin g) := Fintype.equivOfCardEq (by simp)
  have block := blockDiagonalInProof fun _ : Fin 8 => X.pNeEval
  obtain ⟨W, w, lin⟩ : ∃ W, subringMvPolynomial W ∧ MatrixCondition_7 W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := symIdentity_14 z.sp
    obtain ⟨-, s, w₂⟩ := matrixDistinct_2 block (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (existsEncArr a) :)⟩
  obtain ⟨⟨_, _, j, s⟩, _, _, j', s'⟩ := And.intro (existsSymDistinctInjective w) (existsSymDistinctInjective block)
  have back : MatrixCondition_7 _ W T.symm.toLinearMap := (s'.natDegreeNeEval s).2 fun z a => by
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [show j' z (T a) = T (j z a) from ((s.natDegreeNeEval s').1 lin z a).symm]
    simp
  let φ (i : Fin 8) := (continuousLinearMapProj i ∘ₗ T.toLinearMap) ∘ₗ aevalIff_2 q.symm
  let ψ (i : Fin 8) := aevalIff_2 q ∘ₗ T.symm.toLinearMap ∘ₗ inj (m := fun _ : Fin 8 => Fin g) i
  have pi (i a) : φ i (aevalIff_2 q (T.symm a)) = continuousLinearMapProj i a :=
    congrArg (continuousLinearMapProj i) ((congrArg T (aevalIffEqA q.symm _)).trans (T.apply_symm_apply a))
  have evalEqUniv (i j a) : φ i (ψ j a) = if i = j then a else 0 := (pi i _).trans (Pi.single_apply _ _ _)
  have low (a) (o : ∀ i, φ i a ∈ X.lattice) : a ∈ submoduleInProof_19 _ := by
    simpa only [aevalIffEqA] using aevalIffMembership q (z.low (aevalIff_2 q.symm a) o)
  have isometry (a b) : ∑ i, subIsSymm (φ i a) (φ i b) = subIsSymm a b :=
    ((sumIdentity_40 _ _).symm.trans (z.sp _ _)).trans (aevalIffIdentity_5 q.symm a b)
  have reindex : MatrixCondition_7 (W.submatrix q q) W (aevalIff_2 q.symm) := by simpa using submatrixAevalIff q.symm (W.submatrix q q)
  have down (i) : MatrixCondition_7 _ _ (φ i) := linearMapCompApply reindex (linearMapCompApply lin (blockDiagonalInProof_2 i))
  have up (i) : MatrixCondition_7 _ _ (ψ i) := linearMapCompApply (linearMapCompApply (blockDiagonalInj (W := fun _ : Fin 8 => X.Ω) i) back) (submatrixAevalIff q W)
  obtain ⟨Y, hY, fix⟩ := X.spanIdentity_40 (submatrixInProof_2 q w) down isometry (fun x => ⟨_, fun i => pi i (linearIndependentIdentity x)⟩) low z.ne
    fun a o i => z.up _ (aevalIffMembership q.symm o) i
  obtain ⟨κ, bal⟩ := contNeZero hr K e _ l Y p ι nd (fun σ s h f j => fix σ _ (existsMvPolynomialTotalDegree σ s h f j)) fun n n₀ =>
    (cont n n₀).imp fun S h σ o => fix σ n (h σ o)
  obtain ⟨N, lamIdentityMatrix, hN⟩ := matrixConditionEqSum X.pNeEval (submatrixInProof_2 q w) up (Pi.single i₀ 1)
  obtain ⟨Q', hHQSubmatrix, hQ'⟩ := matrixConditionEqSum X.pNeEval (submatrixInProof_2 q w) up d
  obtain ⟨Q, powIdentity_18, hQ⟩ := matrixConditionEqSum (submatrixInProof_2 q w) X.pNeEval down d
  have part (c : Fin 8 → ℤ) (i a) : φ i (∑ j, c j • ψ j a) = c i • a := by simp [evalEqUniv, -zsmul_eq_mul]
  refine ⟨_, N, Q', Q, 1, ∑ i, (d i).natAbs * (d i).natAbs, κ, ⟨submatrixInProof_2 q w, ⟨lamIdentityMatrix, hHQSubmatrix, powIdentity_18⟩,
    fun x => denseRangeInProof_3.induction_on (p := fun x => Q (N x) = x) x (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_,
    fun a o => hN a ▸ PadicAlgClRingAutTheory.submoduleIff_7.1 (low _ fun i => part _ i a ▸ zsmul_mem o _), fun m => ⟨_, retract _ (aevalIffMembership q.symm
      (submoduleMembership_12 m)), zmultiplesCarrierIdentity m ▸ hQ _⟩, one_ne_zero,
    denseRangeInProof_3.induction_on₂ (p := fun x y => sym (N x) (N y) = (1 : ℕ) * sym x y)
      (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) fun a b => ?_,
    fun x y => (denseRangeInProof_3.prodMap denseRangeInProof_3).induction_on (p := fun x : _ × _ => sym (Q' x.1) x.2 =
      (1 : ℕ) * sym x.1 (Q x.2)) (x, y) (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) fun a => ?_,
    fun x => denseRangeInProof_3.induction_on (p := fun x => Q (Q' x) = _ • x) x (isClosed_eq (by fun_prop) (by fun_prop))
      fun a => ?_⟩, hY ▸ bal⟩
  · simp [hN, hQ, evalEqUniv, Pi.single_apply, d₁]
  · simp only [hN, symIdentity_11, ← isometry, part]
    simp [Pi.single_apply, linearMapIdentity, apply_ite, ite_apply]
  · simp only [Prod.map, hQ, hQ', symIdentity_11, ← isometry, part]
    simp [linearMapIdentity, -zsmul_eq_mul]
  · simp only [hQ, hQ', part, smul_smul, ← Finset.sum_smul, ← Nat.cast_smul_eq_nsmul ℝ, ← actionEq]
    rw [← natCast_zsmul]
    simp

end ExplicitAbelianVarieties
