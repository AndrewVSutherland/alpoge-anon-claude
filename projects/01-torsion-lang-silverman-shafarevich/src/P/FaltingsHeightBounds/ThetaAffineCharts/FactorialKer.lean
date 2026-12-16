import P.FaltingsHeightBounds.HeightBaseChange.FoundationsLemmas
import P.FaltingsHeightBounds.ThetaUniformization.InjInjectiveEq
import P.EffectiveAbelianVarieties.AnalyticCones.ComapIffValuation

namespace ExplicitAbelianVarieties

open NumberField GaloisIsCommMonObjOfIsProperOfTheory in
theorem asIdealEqOne_2 {K L : snocLast} [NumberField K] [NumberField L] [Algebra K L]
    (hKL : ∀ x : K, (algebraMap K L x : AlgebraicNumbers) = x) (v : MatrixSubmoduleArithmeticAction L)
    (h : ∀ g, ValuationCondition_2 (v.under (𝓞 K)) g → ∀ z ∈ L, g.1 z = z) : v.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  obtain ⟨E⟩ := AllData.isMaximalIdeal v
  obtain ⟨t, ht⟩ := v.valuation_exists_uniformizer L
  obtain ⟨y, hy⟩ := AlgebraicNumberSetting.PadicAlgClNormedFieldTheory.intermediateFieldInProof_22 K E.p E.e t fun g hg =>
    h g ⟨⟨E.p, E.e, fun z => (E.above (algebraMap _ _ z)).trans (by rw [← hKL]; rfl)⟩, hg⟩ t t.2
  rw [← hKL] at hy
  have h0 : t ≠ 0 := fun e => WithZero.exp_ne_zero (by rw [← ht, e, map_zero])
  have le {a b : L} (hb : b ≠ 0) (e : ‖E.e a‖ = ‖E.e b‖) : v.valuation L a ≤ v.valuation L b := by
    rw [← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 hb)), ← map_div₀, AllData.FullCondition.valuationLeMul_2 E,
      IntermediateField.coe_div, map_div₀, norm_div, e]
    exact div_self_le_one _
  have e := le_antisymm (le h0 hy.symm) (le (fun e => h0 (by simpa [e] using hy)) hy)
  have : v.asIdeal.LiesOver (v.under (𝓞 K)).asIdeal := ⟨rfl⟩
  rw [ht, ← (v.under (𝓞 K)).valuation_liesOver L v y] at e
  replace e := congrArg WithZero.log e
  rw [WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul,
    Ideal.ramificationIdx'_eq_ramificationIdx _ _ (v.under (𝓞 K)).ne_bot] at e
  simpa using Int.eq_one_or_neg_one_of_mul_eq_neg_one e

open ThetaCharacteristics.K AlgebraicNumberSetting AllData ComplexTori.T ChartsAndUniformization ThetaConstants ThetaConstants.repEqZero Matrix Module NumberField Arithmetic.AbelianHeights BotLtDvdMulTheory

theorem pIdentity_28 {K : snocLast} [NumberField K] (B : OverSpecGrpGaloisData K) {N : ℕ} (N₀ : N ≠ 0) :
    ∃ (L : snocLast) (_ : NumberField L), K ≤ L ∧ finrank ℚ L ≤ (N ^ (2 * AllData.dim B)).factorial * (finrank ℚ K * N) ∧
      (∀ z, z ^ N = 1 → z ∈ L) ∧ ∀ γ : DualCondition K, (∀ z ∈ L, γ.1 z = z) ↔
        (∀ z, z ^ N = 1 → γ.1 z = z) ∧ ∀ P : AllData.MatrixMvPolynomialMatrixZeroLocus B, N • P = 0 → γ • P = P := by
  have := NeZero.mk N₀
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot AlgebraicNumbers N
  obtain ⟨K₁, _, le₁, mem, logInProof_16, hSpecMapEqCover_2⟩ := zIdentity_5 (K := K) N₀ hζ.1
  have fin := E3.nsmulAddMonoidHomInProof ChartsAndUniformization.finInf B N₀
  obtain ⟨L, _, le₂, logSubmatrixDet, hSpecMapEqCover⟩ := yIdentity_2
    ((DistribMulAction.toAddMonoidEnd (DualCondition K) (AllData.MatrixMvPolynomialMatrixZeroLocus B)).comp (AlgebraicNumberSetting.finrankBound le₁)) fin (ChartsAndUniformization.finInf _ B _ N₀).2.le
    ((E3.pIdentity_2 fin).imp fun S k γ => k (AlgebraicNumberSetting.finrankBound le₁ γ))
  have root (z) (h : z ^ N = 1) : z ∈ L := (hζ.eq_pow_of_pow_eq_one h).elim fun i q => q.2 ▸ le₂ (pow_mem mem i)
  exact ⟨L, ‹_›, le₁.trans le₂, logSubmatrixDet.trans (Nat.mul_le_mul_left _ logInProof_16), root, fun γ =>
    ⟨fun h => ⟨fun z q => h z (root z q), (hSpecMapEqCover ⟨γ.1, fun z m => h z (le₂ m)⟩).1 h⟩,
      fun h => (hSpecMapEqCover ⟨γ.1, hSpecMapEqCover_2 γ (h.1 ζ hζ.1)⟩).2 h.2⟩⟩

theorem factorialKer : IntermediateFieldAlgebraicClosure_3 := by
  intro M hM h8Impl g d
  have N₀ : 4 * M ^ 2 ≠ 0 := by positivity
  refine ⟨((4 * M ^ 2) ^ (2 * g)).factorial * (d * (4 * M ^ 2)) + 4 * M ^ 2, by positivity, ?_⟩
  rintro K _ A σ Ω S rfl rfl s ⟨U, t, u, N, x, hN, ker⟩ good
  obtain ⟨e, rfl⟩ : ∃ e : AlgebraicNumbers →+* ℂ, e.comp (algebraMap K AlgebraicNumbers) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K AlgebraicNumbers := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : AlgebraicNumbers →ₐ[K] ℂ).comp_algebraMap⟩
  let B : OverSpecGrpGaloisData K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  replace x : OpensSurjSurjectiveData (X := B) t u := ⟨x.1, x.2, x.3, x.4⟩
  replace s : subringMvPolynomial Ω := s
  obtain ⟨P, hP⟩ := s.algebraMapEqAeval
  let j : V (Fin A.dim) →+ EncArrTopEncData B e := (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = u (N *ᵥ mapsToIdentity Ω a) := by rw [← hP]; rfl
  have principal (l) : j (weierstrassPIdentity l) = 0 := (hj _).trans ((ker _).2 ⟨Sum.elim l.1 l.2, inlEqFromCols Ω (Sum.elim l.1 l.2)⟩)
  have tr : subringInProof_7 B Ω j := ⟨rfl, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := (ker _).1 ((hj a).symm.trans z)
    rw [← inlEqFromCols, ← hP] at q
    exact addSubgroupIff.2 ⟨_, P.injective q⟩, 1, one_ne_zero, fun l q => (addSubgroupIff.1 q).elim fun v q => by
      rw [one_smul, q, principal]⟩, U, t, u, N, x, hN, hj⟩
  obtain ⟨L, _, le, deg, root, fix⟩ := pIdentity_28 B N₀
  let _ := (IntermediateField.inclusion le).toRingHom.toAlgebra
  let ι : L →ₐ[K] AlgebraicNumbers := ⟨algebraMap L AlgebraicNumbers, fun _ => rfl⟩
  have emb := addSubgroupInProof_9 s (even_iff_two_dvd.2 (.trans (by decide) h8Impl)) hM.ne'
  obtain ⟨c₀, n₀⟩ := Function.ne_iff.1 (emb.2 (mapsToIdentity Ω 0))
  choose y hy using fun c => ThetaCharacteristics.K.aMemRange 1 (e.comp (algebraMap L AlgebraicNumbers)).fieldRange
    (x := phaseInProof_2 c * (periodPair M Ω (mapsToIdentity Ω 0) c / periodPair M Ω (mapsToIdentity Ω 0) c₀)) fun τ hτ => by
      have hσ (z) (m : z ∈ K) : τ (e z) = e z := hτ _ ⟨⟨z, le m⟩, rfl⟩
      obtain ⟨γ, hγ⟩ := existsIsAlgClosureAlgebraicNumbers e hσ
      obtain ⟨ε, hε⟩ := ThetaConstants.K.algebraicNumbersIdentity_2 e
      obtain ⟨phase, k⟩ := injInjectiveEq_2 (hσ := hσ) tr principal hM.ne' h8Impl (hτ _ ⟨⟨ε (1 / 8), root _ (e.injective (by
        obtain ⟨k, rfl⟩ := h8Impl
        rw [map_pow, hε, map_one, ← zpow_natCast, ← mulEqPow_3,
          SpanBoundArithmeticActionCondition.mulOneMulRightCancelEq (t := 0) (16 * k ^ 2) (by push_cast; ring), SpanBoundArithmeticActionCondition.oneIdentity]))⟩, (hε _).trans (by simp)⟩) fun Q o => by
        obtain ⟨Q, rfl⟩ := pIdentity_3 (isAlgebraicAlgebraicNumbers ChartsAndUniformization.finInf) rfl N₀ o
        exact ((subgroupRingAut.hIdentity_2 rfl _ _ (algebraMapIdentity_24 hσ) Q).trans (subgroupRingAut.hIdentity_2 (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm).trans
          (congrArg _ (((fix γ).1 fun z m => e.injective ((hγ z).symm.trans (hτ _ ⟨⟨z, m⟩, rfl⟩))).2 Q
            (injectiveInProof_3 B e rfl (((Pt.map B e rfl).map_nsmul _ _).trans (o.trans (map_zero _).symm)))))
      obtain ⟨a, ha⟩ := k 0 0 (by rw [map_zero, map_zero])
      have a₀ : a ≠ 0 := fun o => n₀ (by simpa [o] using congrFun ha c₀)
      rw [map_mul, map_div₀, phase, congrFun ha, congrFun ha]
      exact congrArg _ (mul_div_mul_left _ _ a₀)
  simp only [one_pow, pow_one] at hy
  clear y
  choose y hy using hy
  have := C2Impl.detIdentityLeM K
  have : IsScalarTower ℚ K L := .of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Normal K ι.fieldRange := IntermediateField.normal_iff_forall_map_le'.2 fun δ => by
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    let δ' : DualCondition K := ⟨δ.toRingEquiv, fun z m => δ.commutes ⟨z, m⟩⟩
    refine ⟨⟨δ z, AllData.aMemRange fun γ => δ.symm_apply_eq.1 ((fix (δ'⁻¹ * AlgebraicNumberSetting.finrankBound le γ * δ')).2
      ⟨fun r q => δ.symm_apply_eq.2 (γ.2 _ (root (δ r) (by rw [← map_pow, q, map_one]))), fun Q q => ?_⟩ z z.2)⟩, rfl⟩
    rw [mul_smul, mul_smul, ((fix (AlgebraicNumberSetting.finrankBound le γ)).1 γ.2).2 _ (by rw [smul_comm, q, smul_zero]), inv_smul_smul]
  have : Normal K L := .of_algEquiv (show L ≃ₐ[K] ι.fieldRange from .ofInjectiveField ι).symm
  have := NeZero.mk (pow_ne_zero 2 hM.ne')
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot AlgebraicNumbers (M ^ 2)
  refine ⟨L, _, ‹_›, _, ι, e.comp (algebraMap L AlgebraicNumbers), y, ⟨⟩, le_add_right (((Nat.le_mul_of_pos_left _ finrank_pos).trans_eq
    (finrank_mul_finrank ℚ K L)).trans deg), rfl, ⟨periodPair M Ω (mapsToIdentity Ω 0) c₀, funext fun c => ?_⟩,
    ⟨⟨ζ, root _ (by rw [mul_comm, pow_mul, hζ.1, one_pow])⟩, .of_map_of_injective (f := algebraMap L AlgebraicNumbers) hζ
      Subtype.val_injective⟩, fun γ k q => ((fix ⟨γ.toRingEquiv, fun z m => k ⟨z, m⟩⟩).1 fun z m => q ⟨z, m⟩).2,
    fun w hw hf p _ isLocalRingEqP => Ideal.ramificationIdx_eq_one_iff.1 ?_⟩
  · have v := congrFun (s.inlIdentityEqPow M 0) c
    simp only [ThetaCharacteristics.K.inlIdentity, ThetaCharacteristics.K.algebraicIndependentEqZero, smul_zero, zero_add, sym, Prod.fst_zero, Prod.snd_zero, dotProduct_zero,
      show ofRealIdentity (0 : Fin A.dim → ℝ) = 0 from rfl] at v
    rw [Pi.smul_apply, Function.comp_apply, hy, smul_eq_mul, mul_left_comm, mul_div_cancel₀ _ n₀,
      mulIdentity_20 s.1]
    simpa [SpanBoundArithmeticActionCondition.oneIdentity] using Or.inl v
  let v : GaloisIsCommMonObjOfIsProperOfTheory.MatrixSubmoduleArithmeticAction L := ⟨p, ‹_›, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot p⟩
  rw [show w = v.under (𝓞 K) from IsDedekindDomain.HeightOneSpectrum.ext isLocalRingEqP.1] at hw hf
  have nd : ((4 * M ^ 2 : ℕ) : 𝓞 K) ∉ (v.under (𝓞 K)).asIdeal := fun c => hf
    (Ideal.mem_of_dvd _ (Nat.cast_dvd_cast (Nat.dvd_factorial N₀.bot_lt le_add_self)) c)
  refine asIdealEqOne_2 (fun _ => rfl) v fun γ ⟨F, h⟩ => (fix γ).2
    ⟨fun z => AlgebraicNumbersCondition.zIdentity_15 ⟨F.p, F.e, F.above⟩ (fun c => nd (Int.cast_natCast (R := 𝓞 K) _ ▸ c)) h, fun Q => ?_⟩
  exact good _ hw (.ofRingEquiv (f := γ.1) (map_ratCast γ.1)) (fun z => γ.2 z z.2)
    ⟨F.p, F.prime, F.e, F.above, fun z q => (congrArg (‖F.e <| γ.1 z - ·‖) (pow_one z)).ge.trans_lt (h z q)⟩ _ Q nd

end ExplicitAbelianVarieties
