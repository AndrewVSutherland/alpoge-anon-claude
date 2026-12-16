import P.EffectiveAbelianVarieties.ThetaValueHeights.HomComp
import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.ThetaValueHeights.ContRetract

namespace ExplicitAbelianVarieties.ThetaHeights

open ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix ThetaConstants ThetaConstants.repEqZero SubgroupRingAutMatrixActionData

namespace RealCondition_5

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem tEqMul_4 {t : ℚ} (h : ex (t : ℂ) = 1) : ∃ z : ℤ, t = 2 * z := by
  obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨z, ?_⟩
  have hπ : (Real.pi : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  have : (t : ℂ) = 2 * z := mul_left_cancel₀ hπ (by rw [hz]; ring)
  exact_mod_cast this

theorem submoduleIdentity_226 {L : AddSubgroup (ZmultiplesCarrier (Fin g))} (u : AddMonoid.End (ZmultiplesCarrier (Fin g) ⧸ L)) {N : ℕ}
    (N₀ : N ≠ 0) : ∃ y : ZmultiplesCarrier (Fin g) →ₗ[ℚ] ZmultiplesCarrier (Fin g), ∀ x, N • x ∈ submoduleInProof_19 (Fin g) →
      ((y x : ZmultiplesCarrier (Fin g)) : ZmultiplesCarrier (Fin g) ⧸ L) = u x := by
  let e₁ (i : Fin g) : ZmultiplesCarrier (Fin g) := (Pi.single i 1, 0)
  let e₂ (i : Fin g) : ZmultiplesCarrier (Fin g) := (0, Pi.single i 1)
  choose w₁ hw₁ using fun i =>
    QuotientAddGroup.mk_surjective (u (((N : ℚ)⁻¹ • e₁ i : ZmultiplesCarrier (Fin g)) : ZmultiplesCarrier (Fin g) ⧸ L))
  choose w₂ hw₂ using fun i =>
    QuotientAddGroup.mk_surjective (u (((N : ℚ)⁻¹ • e₂ i : ZmultiplesCarrier (Fin g)) : ZmultiplesCarrier (Fin g) ⧸ L))
  let y : ZmultiplesCarrier (Fin g) →ₗ[ℚ] ZmultiplesCarrier (Fin g) :=
    { toFun := fun x => ∑ i, ((N : ℚ) * x.1 i) • w₁ i + ∑ i, ((N : ℚ) * x.2 i) • w₂ i
      map_add' := fun x x' => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c x => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add,
          Finset.smul_sum, smul_smul]
        congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring_nf }
  refine ⟨y, fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := PadicAlgClRingAutTheory.isIntegralIff_2.1 hx
  have h₁ (i) : (N : ℚ) * x.1 i = c.1 i := by
    simpa [nsmul_eq_mul] using congrFun (congrArg Prod.fst hc) i
  have h₂ (i) : (N : ℚ) * x.2 i = c.2 i := by
    simpa [nsmul_eq_mul] using congrFun (congrArg Prod.snd hc) i
  have hy : y x = ∑ i, c.1 i • w₁ i + ∑ i, c.2 i • w₂ i := by
    change ∑ i, ((N : ℚ) * x.1 i) • w₁ i + ∑ i, ((N : ℚ) * x.2 i) • w₂ i = _
    simp only [h₁, h₂, Int.cast_smul_eq_zsmul]
  have hsum : ∑ i, c.1 i • e₁ i + ∑ i, c.2 i • e₂ i = N • x := by
    rw [hc]
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
      simp [e₁, e₂, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, -zsmul_eq_mul]
  have hx' : x = ∑ i, c.1 i • ((N : ℚ)⁻¹ • e₁ i) + ∑ i, c.2 i • ((N : ℚ)⁻¹ • e₂ i) := calc
    x = (N : ℚ)⁻¹ • (N • x) := by rw [smul_comm]; exact (aIdentity_9 N₀ x).symm
    _ = _ := by
      rw [← hsum, smul_add, Finset.smul_sum, Finset.smul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  conv_rhs => rw [hx']
  simp only [hy, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul, map_add, map_sum,
    map_zsmul, hw₁, hw₂]

theorem submoduleMembership_171 (X : SubgroupRingAutMatrixActionData g k Γ) {x : ZmultiplesCarrier (Fin g)} (hx : AddSubgroupCondition X.lattice x) : k • x ∈ submoduleInProof_19 (Fin g) :=
  aMemSubmodule_2 fun l hl => (hx _ (X.exponent l hl)).elim fun z hz => ⟨-z, by
    rw [dotProductCommEq_2, mulIdentity_53, ← mulIdentity_57, hz]
    push_cast
    ring⟩

theorem latticeInProof_14 (X : SubgroupRingAutMatrixActionData g k Γ) (σ : Γ) {x x' : ZmultiplesCarrier (Fin g)} (hx : AddSubgroupCondition X.lattice x)
    (e : X.action σ (x : ZmultiplesCarrier (Fin g) ⧸ X.lattice) = x') : AddSubgroupCondition X.lattice x' := by
  intro c hc
  have n₀ : k * k ≠ 0 := mul_ne_zero X.ne_zero X.ne_zero
  have m₀ : 2 * (k * k) ≠ 0 := mul_ne_zero two_ne_zero n₀
  have hn : (k * k) • x ∈ X.lattice := by
    rw [mul_smul]
    exact X.exponent _ (submoduleMembership_171 X hx)
  obtain ⟨b, hb, hb'⟩ := X.latticeMembership σ m₀ (((k * k : ℕ) : ℚ)⁻¹ • c)
  have nb : (k * k) • b ∈ X.lattice := hb' _ (by rw [aIdentity_9 n₀]; exact hc)
  have cancel (v : ZmultiplesCarrier (Fin g)) : ((2 * (k * k) : ℕ) : ℚ)⁻¹ • (2 * (k * k)) • v = v := by
    rw [smul_comm]
    exact aIdentity_9 m₀ v
  have ha : MatrixAlgCondition (X.action σ) (2 * (k * k)) ((2 * (k * k)) • x) ((2 * (k * k)) • x') := by
    rw [MatrixAlgCondition, cancel, cancel, e]
  have key := X.pairingMonoEq n₀ (by rw [smul_comm]; exact nsmul_mem hn _) nb ha hb
  obtain ⟨z, hz⟩ := hx _ nb
  have h₂ : subIsSymm ((2 * (k * k)) • x) b = 2 * z := by
    rw [mulIdentity_53, ← hz, mulIdentity_57]
    push_cast
    ring
  have h₃ : subIsSymm ((2 * (k * k)) • x') (((k * k : ℕ) : ℚ)⁻¹ • c) = 2 * subIsSymm x' c := by
    have : ((k * k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n₀
    rw [mulIdentity_53, mulIdentity_287]
    field_simp
    push_cast
    ring
  rw [h₂, h₃, show ex (((2 * z : ℚ)) : ℂ) = 1 by push_cast; exact CompOfRealCompContinuousTheory.mulEqPow z, map_one] at key
  obtain ⟨z', hz'⟩ := tEqMul_4 key.symm
  exact ⟨z', by linarith⟩

theorem actionEqLattice (X : SubgroupRingAutMatrixActionData g k Γ) {T : ZmultiplesCarrier (subringAlgebraicNumbers (Fin g)) ≃ₗ[ℚ] ZmultiplesCarrier (subringAlgebraicNumbers (Fin g))} {l : ℕ}
    (z : AevalMatrixCondition X.lattice T l) (σ : Γ) {a : ZmultiplesCarrier (subringAlgebraicNumbers (Fin g))} (ha : a ∈ submoduleInProof_19 _) : ∃ a' ∈ submoduleInProof_19 _, ∀ i,
      X.action σ (continuousLinearMapProj i (T a) : ZmultiplesCarrier (Fin g) ⧸ X.lattice) = (continuousLinearMapProj i (T a') : ZmultiplesCarrier (Fin g) ⧸ X.lattice) := by
  have N₀ : l * (k * k) ≠ 0 := mul_ne_zero z.ne (mul_ne_zero X.ne_zero X.ne_zero)
  obtain ⟨y, hy⟩ := submoduleIdentity_226 (X.action σ) N₀
  have low (x) (hx : x ∈ X.lattice) : (l * (k * k)) • x ∈ submoduleInProof_19 _ := nsmul_mem (X.le hx) _
  refine ⟨_, z.keep y (fun x hx => ?_) (fun x hx => ?_) a ha, fun i => ?_⟩
  · refine (QuotientAddGroup.eq_zero_iff _).1 ((hy x (low x hx)).trans ?_)
    rw [(QuotientAddGroup.eq_zero_iff _).2 hx, map_zero]
  · refine latticeInProof_14 X σ hx (hy x ?_).symm
    rw [show l * (k * k) = (l * k) * k by ring, mul_smul]
    exact nsmul_mem (submoduleMembership_171 X hx) _
  · rw [T.apply_symm_apply, blockDiagonalEq]
    refine (hy _ ?_).symm
    rw [mul_comm, mul_smul]
    exact nsmul_mem (X.le (z.up a ha i)) _

end RealCondition_5

open RealCondition_5 in
theorem retractSumIdentity : RealCondition_5 := by
  intro g k Γ X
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
  have move (σ a) : ∃ a', ∀ i, X.action σ (φ i a : ZmultiplesCarrier (Fin g) ⧸ X.lattice) = (φ i a' : ZmultiplesCarrier (Fin g) ⧸ X.lattice) := by
    choose x hx using fun i => QuotientAddGroup.mk_surjective (X.action σ (φ i a))
    exact ⟨_, fun i => (hx i).symm.trans (congrArg _ (pi i (linearIndependentIdentity x)).symm)⟩
  obtain ⟨Φ, hΦ⟩ := existsAddMonoidEnd X.action (fun i => (QuotientAddGroup.mk' _).comp (φ i).toAddMonoidHom) (submoduleInProof_19 _)
    (fun a o => low a fun i => (QuotientAddGroup.eq_zero_iff _).1 (o i)) move fun σ a o => by
      obtain ⟨a', m, h⟩ := actionEqLattice X z σ (aevalIffMembership q.symm o)
      refine ⟨aevalIff_2 q a', aevalIffMembership q m, fun i => (h i).trans ?_⟩
      change _ = ((continuousLinearMapProj i (T (aevalIff_2 q.symm (aevalIff_2 q a'))) : ZmultiplesCarrier (Fin g)) : ZmultiplesCarrier (Fin g) ⧸ X.lattice)
      rw [show aevalIff_2 q.symm (aevalIff_2 q a') = a' from aevalIffEqA q.symm a']
  have finiteIndexInProof_33 (σ) (a a' : ZmultiplesCarrier (Fin (8 * g))) (e : Φ σ a = a') (i : Fin 8) :
      X.action σ (l • φ i a : ZmultiplesCarrier (Fin g)) = (l • φ i a' : ZmultiplesCarrier (Fin g)) := by
    obtain ⟨c, hc⟩ := move σ a
    rw [QuotientAddGroup.mk_nsmul, map_nsmul, hc, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_iff_sub_mem,
      ← smul_sub, ← map_sub]
    exact z.up _ (aevalIffMembership q.symm (QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ a c hc).symm.trans e))) i
  have law (σ) := X.preimageImpl (submatrixInProof_2 q w) down isometry z.ne (fun a o i => z.up _ (aevalIffMembership q.symm o) i) σ
    (u := Φ σ) (finiteIndexInProof_33 σ)
  let Y : SubgroupRingAutMatrixActionData (8 * g) 1 Γ := ⟨W.submatrix q q, submoduleInProof_19 _, Φ, submatrixInProof_2 q w, one_ne_zero, le_rfl,
    fun l o => by rwa [one_smul], fun σ => (law σ).1, fun σ => (law σ).2⟩
  obtain ⟨N, lamIdentityMatrix, hN⟩ := matrixConditionEqSum X.pNeEval (submatrixInProof_2 q w) up (Pi.single i₀ 1)
  obtain ⟨Q, powIdentity_18, hQ⟩ := matrixConditionEqSum (submatrixInProof_2 q w) X.pNeEval down d
  have hN' (a) : N (existsEncArr a) = existsEncArr (ψ i₀ a) := by
    rw [hN]
    simp [Pi.single_apply, -zsmul_eq_mul]
  have hQ' (a) : Q (existsEncArr a) = existsEncArr ((∑ i, d i • φ i) a) := by
    rw [hQ]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  let ψ' : Hom X Y := ⟨ψ i₀, N.toLinearMap, hN', lamIdentityMatrix.1, fun a o => low _ fun i => by
    rw [evalEqUniv]
    split_ifs
    exacts [o, zero_mem _], fun σ a a' e => hΦ σ _ _ fun i => by
      change X.action σ (φ i (ψ i₀ a) : ZmultiplesCarrier (Fin g) ⧸ X.lattice) = (φ i (ψ i₀ a') : ZmultiplesCarrier (Fin g) ⧸ X.lattice)
      rw [evalEqUniv, evalEqUniv]
      split_ifs
      · exact e
      · rw [QuotientAddGroup.mk_zero, map_zero]⟩
  let χ : Hom Y X := ⟨∑ i, d i • φ i, Q.toLinearMap, hQ', powIdentity_18.1, fun a o => by
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply]
    exact retract _ (aevalIffMembership q.symm o), fun σ a a' e => by
      obtain ⟨c, hc⟩ := move σ a
      have m := retract _ (aevalIffMembership q.symm (QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ a c hc).symm.trans e)))
      change _ = ((∑ i, d i • φ i (a' : ZmultiplesCarrier (Fin (8 * g))) : ZmultiplesCarrier (Fin g)) : ZmultiplesCarrier (Fin g) ⧸ X.lattice)
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul,
        map_sum, map_zsmul, hc]
      have : ((∑ i, d i • φ i c : ZmultiplesCarrier (Fin g)) : ZmultiplesCarrier (Fin g) ⧸ X.lattice) = ((∑ i, d i • φ i a' : ZmultiplesCarrier (Fin g)) :) := by
        rw [QuotientAddGroup.eq_iff_sub_mem, ← Finset.sum_sub_distrib]
        simp only [← smul_sub, ← map_sub]
        exact m
      simpa only [QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul] using this⟩
  refine ⟨Y, ψ', χ, ⟨fun x y => ?_, fun a o => ?_⟩, fun x => ?_⟩
  · refine denseRangeInProof_3.induction_on₂ (p := fun x y => sym (N x) (N y) = sym x y)
      (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => ?_) x y
    rw [hN', hN', symIdentity_11, symIdentity_11, ← isometry]
    simp [evalEqUniv, apply_ite, ite_apply, linearMapIdentity]
  · have m := retract _ (aevalIffMembership q.symm o)
    have e : ∑ j, d j • φ j (ψ i₀ a) = a := by simp [evalEqUniv, d₁, -zsmul_eq_mul]
    rwa [show ∑ j, d j • continuousLinearMapProj j (T (aevalIff_2 q.symm (ψ i₀ a))) = a from e] at m
  · refine denseRangeInProof_3.induction_on (p := fun x => Q (N x) = x) x (isClosed_eq (by fun_prop) (by fun_prop))
      fun a => ?_
    rw [hN', hQ']
    simp [LinearMap.sum_apply, evalEqUniv, d₁, -zsmul_eq_mul]

end ExplicitAbelianVarieties.ThetaHeights
