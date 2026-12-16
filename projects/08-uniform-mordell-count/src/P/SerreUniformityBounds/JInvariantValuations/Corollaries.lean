module
public import P.SerreUniformityBounds.JInvariantValuations.CorollariesCondition2

@[expose] public section

namespace Corollaries.AddOrderOfEqPrimeZmultiplesTheory

open AbcStatement IsDedekindDomain NumberField Real Module Matrix WeierstrassCurve
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F]

theorem vAddIdentity_10 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) {a b : L}
    (ha : a ≠ 0) (hb : b ≠ 0) : vAdd w (a * b) = vAdd w a + vAdd w b := by
  unfold vAdd
  rw [map_mul, WithZero.log_mul (by simpa using ha) (by simpa using hb)]
  ring

theorem vAddIdentity_19 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) {a b : L}
    (ha : a ≠ 0) (hb : b ≠ 0) : vAdd w (a / b) = vAdd w a - vAdd w b := by
  unfold vAdd
  rw [map_div₀, WithZero.log_div (by simpa using ha) (by simpa using hb)]
  ring

theorem vAddIdentity_8 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (a : L)
    (n : ℕ) : vAdd w (a ^ n) = n * vAdd w a := by
  unfold vAdd
  rw [map_pow, WithZero.log_pow]
  simp

theorem vAddNonneg_10 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) {a : L}
    (ha : w.valuation L a ≤ 1) : 0 ≤ vAdd w a := by
  unfold vAdd
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  have h0 : w.valuation L a ≠ 0 := by simpa using ha0
  have := (WithZero.log_le_log h0 one_ne_zero).2 ha
  simp at this
  omega

theorem valuationLeOne_36 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {a : L} (ha : 0 ≤ vAdd w a) : w.valuation L a ≤ 1 := by
  unfold vAdd at ha
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  have h0 : w.valuation L a ≠ 0 := by simpa using ha0
  rw [← WithZero.log_le_log h0 one_ne_zero]
  simp
  omega

theorem valuationLeOne_3 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  have : (n : L) = algebraMap (𝓞 L) L (n : 𝓞 L) := by simp
  rw [this]
  exact w.valuation_le_one _

omit [NumberField F] in
theorem jInvEqPow (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    jInv W - 1728 = W.c₆ ^ 2 / W.Δ := by
  unfold jInv
  have := W.c_relation
  field_simp
  linear_combination -this

theorem oneLeVAdd_4 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (hc4Impl : W.c₄ ≠ 0)
    (hc6Impl : W.c₆ ≠ 0) (e : ℕ) (he : e = 2 ∨ e = 3) (v : HeightOneSpectrum (𝓞 F))
    (hj : 0 ≤ vAdd v (jInv W)) (hd : ¬ (e : ℤ) ∣ vAdd v W.Δ) :
    1 ≤ vAdd v (jInv W * (jInv W - 1728)) := by
  have hj0 : jInv W ≠ 0 := by unfold jInv; exact div_ne_zero (pow_ne_zero _ hc4Impl) hΔ
  have hj1 : jInv W - 1728 ≠ 0 := by
    rw [jInvEqPow W hΔ]; exact div_ne_zero (pow_ne_zero _ hc6Impl) hΔ
  have hj' : 0 ≤ vAdd v (jInv W - 1728) := by
    apply vAddNonneg_10
    refine le_trans (Valuation.map_sub _ _ _) (max_le (valuationLeOne_36 v hj) ?_)
    exact_mod_cast valuationLeOne_3 v 1728
  rw [vAddIdentity_10 v hj0 hj1]
  have e1 : vAdd v (jInv W) = 3 * vAdd v W.c₄ - vAdd v W.Δ := by
    unfold jInv; rw [vAddIdentity_19 v (pow_ne_zero _ hc4Impl) hΔ, vAddIdentity_8]; push_cast; ring
  have e2 : vAdd v (jInv W - 1728) = 2 * vAdd v W.c₆ - vAdd v W.Δ := by
    rw [jInvEqPow W hΔ, vAddIdentity_19 v (pow_ne_zero _ hc6Impl) hΔ, vAddIdentity_8]; push_cast; ring
  rcases he with rfl | rfl
  · have : vAdd v (jInv W - 1728) ≠ 0 := by
      intro h0; apply hd; rw [e2] at h0; exact ⟨vAdd v W.c₆, by push_cast; linarith⟩
    omega
  · have : vAdd v (jInv W) ≠ 0 := by
      intro h0; apply hd; rw [e1] at h0; exact ⟨vAdd v W.c₄, by push_cast; linarith⟩
    omega

omit [NumberField F] in
theorem weierstrassCurveAffine {K L : Type} [Field K] [Field L] [Algebra F K] [Algebra F L]
    (W : WeierstrassCurve F) (f : K →ₐ[F] L) (P : (W.baseChange K).toAffine.Point) (i : Fin 2) :
    (Affine.Point.map (W' := W) f P).xRep i = f (P.xRep i) := by
  cases P <;> fin_cases i <;> simp [Affine.Point.map, Affine.Point.xRep]

theorem liftNormalAlgebraicClosure (W : WeierstrassCurve F) (K : IntermediateField F (AlgebraicClosure F))
    [DecidableEq K] (σ : K ≃ₐ[F] K) (n : ℕ) (P : (W.baseChange K).toAffine.Point) :
    pointsAlgebraicClosure W (σ.liftNormal (AlgebraicClosure F) ^ n) (Affine.Point.map (W' := W) K.val P) =
      Affine.Point.map (W' := W) K.val
        (Affine.Point.map (W' := W) ((σ ^ n : K ≃ₐ[F] K) : K →ₐ[F] K) P) := by
  have key : ((σ.liftNormal (AlgebraicClosure F) ^ n :
      AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
      AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp K.val =
        K.val.comp ((σ ^ n : K ≃ₐ[F] K) : K →ₐ[F] K) := by
    induction n with
    | zero => ext x; simp
    | succ n ih =>
      ext x
      have h1 : (σ.liftNormal (AlgebraicClosure F)) (K.val x) = K.val (σ x) :=
        AlgEquiv.liftNormal_commutes σ (AlgebraicClosure F) x
      have h2 := DFunLike.congr_fun ih (σ x)
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h2 ⊢
      rw [pow_succ, AlgEquiv.mul_apply, h1, h2, pow_succ, AlgEquiv.mul_apply]
  unfold pointsAlgebraicClosure
  rw [Affine.Point.map_map, Affine.Point.map_map, key]

noncomputable def baseChangeToAffine_2 {K : Type} [Field K] [Algebra F K] (W : WeierstrassCurve F) :
    (W.baseChange K).toAffine.Point → Finset K
  | .zero => ∅
  | .some (x := x) (y := y) _ => {x, y}

theorem finiteDimensionalEqBaseChange (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W) (he : InjectiveRangeCondition W p e) :
    ∃ K : IntermediateField F (AlgebraicClosure F), FiniteDimensional F K ∧ IsGalois F K ∧
      (∃ ξ : K, IsPrimitiveRoot ξ 12) ∧
      ∀ [DecidableEq K] (R : AlgebraMapCarrier W), p • R = 0 →
        ∃ R' : (W.baseChange K).toAffine.Point, Affine.Point.map (W' := W) K.val R' = R := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) 12
  let S : Set (AlgebraicClosure F) :=
    ↑(insert ζ (Finset.univ.biUnion fun v => baseChangeToAffine_2 W (e v)))
  let K₀ := IntermediateField.adjoin F S
  have hK₀ : FiniteDimensional F K₀ :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  let K := IntermediateField.normalClosure F K₀ (AlgebraicClosure F)
  have hle : K₀ ≤ K := IntermediateField.le_normalClosure K₀
  have hS : ∀ x ∈ S, x ∈ K := fun x hx => hle (IntermediateField.subset_adjoin F S hx)
  have hSubfieldIdentity : ζ ∈ K := hS ζ (by simp [S])
  refine ⟨K, inferInstance, inferInstance, ⟨⟨ζ, hSubfieldIdentity⟩, ?_⟩, ?_⟩
  · exact (IsPrimitiveRoot.map_iff_of_injective (f := K.val) K.val.injective).mp hζ
  · intro _ R hR
    obtain ⟨v, rfl⟩ := he.2 R hR
    have hmem : ∀ z ∈ baseChangeToAffine_2 W (e v), z ∈ K := fun z hz =>
      hS z (by
        simp only [S, Finset.coe_insert, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ,
          Set.iUnion_true, Set.mem_insert_iff, Set.mem_iUnion, Finset.mem_coe]
        exact Or.inr ⟨v, hz⟩)
    revert hmem
    rcases e v with _ | ⟨x, y, hxy⟩
    · intro _
      exact ⟨0, rfl⟩
    · intro hmem
      have hx : x ∈ K := hmem x (by simp [baseChangeToAffine_2])
      have hy : y ∈ K := hmem y (by simp [baseChangeToAffine_2])
      have hns : (W.baseChange K).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ :=
        (W.toAffine.baseChange_nonsingular (f := K.val) K.val.injective
          ⟨x, hx⟩ ⟨y, hy⟩).mp hxy
      exact ⟨Affine.Point.some _ _ hns, rfl⟩

theorem wMemS_2 {L : Type} [Field L] [NumberField L] {a : L}
    (ha : a ≠ 0) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 L)), ∀ w, w.valuation L a ≠ 1 → w ∈ S := by
  obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) a
  have hn : n ≠ 0 := by rintro rfl; simp at ha
  have hd0Impl : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hfin := Ideal.finite_factors (R := 𝓞 L) (I := Ideal.span {n * d})
    (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact mul_ne_zero hn hd0Impl)
  refine ⟨hfin.toFinset, fun w hw => hfin.mem_toFinset.2 ?_⟩
  rw [Set.mem_ofPred_eq, Ideal.dvd_span_singleton]
  by_contra hnot
  apply hw
  have h1 : n ∉ w.asIdeal := fun h => hnot (w.asIdeal.mul_mem_right d h)
  have h2 : d ∉ w.asIdeal := fun h => hnot (w.asIdeal.mul_mem_left n h)
  have e1 : w.intValuation n = 1 := le_antisymm (w.intValuation_le_one n)
    (not_lt.1 fun h => h1 ((w.intValuation_lt_one_iff_mem n).1 h))
  have e2 : w.intValuation d = 1 := le_antisymm (w.intValuation_le_one d)
    (not_lt.1 fun h => h2 ((w.intValuation_lt_one_iff_mem d).1 h))
  rw [map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, e1, e2, div_one]

theorem valuationIdentity_191 {L : Type} [Field L] [NumberField L] [Algebra F L]
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    ∃ n : ℕ, 0 < n ∧ ∀ x : F, w.valuation L (algebraMap F L x) = v.valuation F x ^ n :=
  have := hw
  ⟨v.asIdeal.ramificationIdx' w.asIdeal,
    Nat.pos_of_ne_zero
      (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot),
    fun x => (HeightOneSpectrum.valuation_liesOver L v w x).symm⟩

theorem finrankLeAsIdeal {L : Type} [Field L] [NumberField L] [Algebra F L]
    (v : HeightOneSpectrum (𝓞 F)) (x : F) (hx : 1 ≤ vAdd v x)
    (S : Finset (HeightOneSpectrum (𝓞 L)))
    (hS : ∀ w, w.asIdeal.LiesOver v.asIdeal → w ∈ S) :
    (finrank F L : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ ∑ w ∈ S,
      (if w.asIdeal.LiesOver v.asIdeal then (vAdd w (algebraMap F L x) : ℝ) *
        log (Ideal.absNorm w.asIdeal) else 0) := by
  have hLogEqLogNatCastNonneg : 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) := Real.log_natCast_nonneg _
  have htermImpl : ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal →
      ((w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) *
        log (Ideal.absNorm v.asIdeal) ≤
      (vAdd w (algebraMap F L x) : ℝ) * log (Ideal.absNorm w.asIdeal) := by
    intro w hw
    have hordImpl : vAdd w (algebraMap F L x) =
        (w.asIdeal.ramificationIdx (𝓞 F) : ℤ) * vAdd v x := by
      unfold vAdd
      rw [← HeightOneSpectrum.valuation_liesOver L v w x, WithZero.log_pow,
        Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot, nsmul_eq_mul]
      ring
    have hnorm : (Ideal.absNorm w.asIdeal : ℝ) =
        (Ideal.absNorm v.asIdeal : ℝ) ^ w.asIdeal.inertiaDeg (𝓞 F) := by
      rw [← Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal]
      push_cast
      rfl
    rw [hordImpl, hnorm, Real.log_pow]
    push_cast
    have h1 : (1 : ℝ) ≤ vAdd v x := by exact_mod_cast hx
    have he : (0 : ℝ) ≤ w.asIdeal.ramificationIdx (𝓞 F) := by positivity
    have hf : (0 : ℝ) ≤ w.asIdeal.inertiaDeg (𝓞 F) := by positivity
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg he hf) hLogEqLogNatCastNonneg) (sub_nonneg.2 h1)]
  have hsum : ∑ w ∈ S.filter (fun w => w.asIdeal.LiesOver v.asIdeal),
      w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) = finrank F L := by
    rw [IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L,
      ← Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 L)]
    refine Finset.sum_bij (fun w hw => (⟨w.asIdeal, w.isPrime, (Finset.mem_filter.mp hw).2⟩ :
      v.asIdeal.primesOver (𝓞 L))) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro a _ b _ h
      exact HeightOneSpectrum.ext (congrArg Subtype.val h)
    · intro q _
      have hq : q.1.LiesOver v.asIdeal := q.2.2
      have hq0Impl : q.1 ≠ ⊥ := by
        intro h0
        apply v.ne_bot
        rw [hq.over, h0]
        exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)
      let w : HeightOneSpectrum (𝓞 L) := ⟨q.1, q.2.1, hq0Impl⟩
      exact ⟨w, Finset.mem_filter.mpr ⟨hS w hq, hq⟩, rfl⟩
  calc (finrank F L : ℝ) * log (Ideal.absNorm v.asIdeal)
      = ∑ w ∈ S, (if w.asIdeal.LiesOver v.asIdeal then
          ((w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) *
            log (Ideal.absNorm v.asIdeal) else 0) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.sum_mul, ← hsum]
        push_cast
        rfl
    _ ≤ _ := by
        refine Finset.sum_le_sum fun w _ => ?_
        split_ifs with hw
        · exact htermImpl w hw
        · exact le_rfl

def corollariesInProof_260 (k : ℕ) : ℕ := 2 ^ 2 ^ k

theorem powLePowRightLe_5 (k : ℕ) (hk : 2 ≤ k) : 5 ≤ corollariesInProof_260 k :=
  calc 5 ≤ 2 ^ 2 ^ 2 := by norm_num
    _ ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)

theorem corollariesIdentity_2 : corollariesInProof_4 = corollariesInProof_260 160 := rfl

theorem corollariesBound_3 : 5 ≤ corollariesInProof_4 :=
  (powLePowRightLe_5 160 (by norm_num)).trans corollariesIdentity_2.ge

theorem jInvLeLog (hTB : FInProof_2) (subgroupSubgroupEquiv_5 : NumberFieldWeierstrassCurveCondition_38)
    (hIn : NumberFieldIsGaloisCondition_12) (W : WeierstrassCurve F) (p e : ℕ) (s : Finset (AlgebraMapCarrier W))
    (hΔ : W.Δ ≠ 0) (hc4Impl : W.c₄ ≠ 0) (hc6Impl : W.c₆ ≠ 0) (hp : p.Prime)
    (hpT : corollariesInProof_4 ≤ p)
    (he : e = 2 ∨ e = 3) (hs : ∀ T ∈ s, addOrderOf T = p)
    (hLogBound_36 : ∀ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      (∀ R : AlgebraMapCarrier W, p • R = 0 → (pointsAlgebraicClosure W (τ ^ e) R).xRep = R.xRep) →
      (∃ R : AlgebraMapCarrier W, p • R = 0 ∧ (pointsAlgebraicClosure W τ R).xRep ≠ R.xRep) →
        ∃ T ∈ s, pointsAlgebraicClosure W τ T ∈ AddSubgroup.zmultiples T) :
    ht (jInv W) ≤ log p ^ 3 ∨
      heightOneSpectrumValuation_15 W p e ≤ s.card * (ht (jInv W) / 5000 + log p ^ 3) := by
  have : Fact p.Prime := ⟨hp⟩
  have hPBound : 5 ≤ p := le_trans corollariesBound_3 hpT
  by_cases finsuppSingle_53 : ht (jInv W) ≤ log p ^ 3
  · exact Or.inl finsuppSingle_53
  right
  obtain ⟨e0, he0, -⟩ := hTB F W p hΔ (by omega)
  obtain ⟨K, hFiniteDimensionalIdentity_2, hFIdentityHcomap, ⟨ξ, hξ⟩, hdesc0⟩ := finiteDimensionalEqBaseChange W p e0 he0
  let _ : DecidableEq K := fun a b => Classical.propDecidable (a = b)
  have hdesc : ∀ R : AlgebraMapCarrier W, p • R = 0 → ∃ R' : (W.baseChange K).toAffine.Point,
      Affine.Point.map (W' := W) K.val R' = R := fun R hR => hdesc0 R hR
  let _ : NumberField K :=
    { to_charZero := inferInstance, to_finiteDimensional := Module.Finite.trans F K }
  have hinj : Function.Injective (Affine.Point.map (W' := W) K.val) :=
    Affine.Point.map_injective K.val
  obtain ⟨S0, hS0⟩ : ∃ S0 : (W.baseChange K).toAffine.Point, addOrderOf S0 = p := by
    have hvImpl : (Pi.single 0 1 : Fin 2 → ZMod p) ≠ 0 := by
      intro h; have := congr_fun h 0; simp at this
    have hT : p • e0 (Pi.single 0 1) = 0 := by
      rw [← map_nsmul]
      have : p • (Pi.single 0 1 : Fin 2 → ZMod p) = 0 := by ext i; simp
      rw [this, map_zero]
    obtain ⟨S0, hS0⟩ := hdesc _ hT
    refine ⟨S0, ?_⟩
    rw [← addOrderOf_injective _ hinj S0, hS0]
    exact addOrderOf_eq_prime hT fun h => hvImpl (he0.1 (h.trans (map_zero e0).symm))
  have hd' : ∀ T : AlgebraMapCarrier W, ∃ T' : (W.baseChange K).toAffine.Point,
      p • T = 0 → Affine.Point.map (W' := W) K.val T' = T := fun T => by
    by_cases h : p • T = 0
    · obtain ⟨T', hT'⟩ := hdesc T h; exact ⟨T', fun _ => hT'⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose desc hdesc' using hd'
  have hspImpl : ∀ T ∈ s, p • T = 0 := fun T hT => by
    rw [← hs T hT]; exact addOrderOf_nsmul_eq_zero T
  set x : F := jInv W * (jInv W - 1728) with hx
  set a : HeightOneSpectrum (𝓞 K) → ℝ := fun w =>
    (vAdd w (algebraMap F K x) : ℝ) * log (Ideal.absNorm w.asIdeal) with ha
  obtain ⟨hDesc_2, hFiniteDimensionalIdentity⟩ := wMemS_2 (L := K)
    (a := algebraMap F K W.Δ) (by simpa using hΔ)
  set S : AlgebraMapCarrier W → Finset (HeightOneSpectrum (𝓞 K)) :=
    fun T => hDesc_2.filter (ValuationAlgebraMapCondition_3 W p (desc T)) with hS
  have hbound : ∀ T ∈ s,
      (∑ w ∈ S T, a w) / finrank ℚ K ≤ ht (jInv W) / 5000 + log p ^ 3 := by
    intro T hT
    have h1 : addOrderOf (desc T) = p := by
      rw [← addOrderOf_injective _ hinj, hdesc' T (hspImpl T hT), hs T hT]
    rcases subgroupSubgroupEquiv_5 F K W p (desc T) (S T) ξ hΔ hp hpT hξ h1
      (fun w hw => (Finset.mem_filter.1 hw).2) with h | h
    · exact absurd h finsuppSingle_53
    · exact h
  have hNumberField : ∀ {L : Type} [Field L] [NumberField L] [Algebra F L]
      (w : HeightOneSpectrum (𝓞 L)),
      w.valuation L (algebraMap F L (jInv W)) ≤ 1 → 0 ≤ vAdd w (algebraMap F L x) := by
    intro L _ _ _ w hw
    apply vAddNonneg_10
    rw [hx, map_mul, map_mul]
    refine mul_le_one' hw ?_
    rw [map_sub, map_ofNat]
    refine le_trans (Valuation.map_sub _ _ _) (max_le hw ?_)
    exact_mod_cast valuationLeOne_3 w 1728
  have ha0 : ∀ T, ∀ w ∈ S T, 0 ≤ a w := by
    intro T w hw
    have lmulCharpoly_4 := (Finset.mem_filter.1 hw).2
    exact mul_nonneg (by exact_mod_cast hNumberField w lmulCharpoly_4.2.1) (Real.log_natCast_nonneg _)
  set V : Set (HeightOneSpectrum (𝓞 F)) := {v | v.valuation F (6 * p : F) = 1 ∧
    0 ≤ vAdd v (jInv W) ∧ ¬ (e : ℤ) ∣ vAdd v W.Δ} with hV
  obtain ⟨Vf, hVfImpl⟩ := wMemS_2 (a := W.Δ) hΔ
  have hFiniteDimensionalEqSubmodule : V.Finite := by
    refine (Vf.finite_toSet).subset fun v hvImpl => hVfImpl v fun h1 => hvImpl.2.2 ?_
    unfold vAdd; rw [h1]; simp
  have hHeightOneSpectrumAsIdeal : ∀ v ∈ V, ∀ w : HeightOneSpectrum (𝓞 K), w.asIdeal.LiesOver v.asIdeal →
      ∃ T ∈ s, ValuationAlgebraMapCondition_3 W p (desc T) w := by
    intro v hvImpl w hw
    obtain ⟨n, hn, hvalImpl⟩ := valuationIdentity_191 v w hw
    obtain ⟨σ, hyyInProof, homogeneousComponentMemMove, hpowImpl⟩ :=
      hIn F K W p e S0 v w hΔ hp hPBound he hS0 hw hvImpl.1 hvImpl.2.1 hvImpl.2.2
    set τ := σ.liftNormal (AlgebraicClosure F)
    have hA : ∀ R : AlgebraMapCarrier W, p • R = 0 → (pointsAlgebraicClosure W (τ ^ e) R).xRep = R.xRep := by
      intro R hR
      obtain ⟨R', hR'⟩ := hdesc R hR
      have hMapNsmulIdentity : p • R' = 0 := hinj (by rw [map_nsmul, hR', hR, map_zero])
      rw [← hR', liftNormalAlgebraicClosure W K σ e R']
      funext i
      rw [weierstrassCurveAffine (f := K.val)
          (P := Affine.Point.map (W' := W) ((σ ^ e : K ≃ₐ[F] K) : K →ₐ[F] K) R'),
        weierstrassCurveAffine (f := K.val) (P := R'), hpowImpl R' hMapNsmulIdentity]
    have hB' : ∃ R : AlgebraMapCarrier W, p • R = 0 ∧ (pointsAlgebraicClosure W τ R).xRep ≠ R.xRep := by
      refine ⟨Affine.Point.map (W' := W) K.val S0, ?_, ?_⟩
      · rw [← map_nsmul, ← hS0, addOrderOf_nsmul_eq_zero, map_zero]
      · have h1 := liftNormalAlgebraicClosure W K σ 1 S0
        rw [pow_one, pow_one] at h1
        rw [h1]
        intro hcontra
        apply homogeneousComponentMemMove
        funext i
        have := congr_fun hcontra i
        rw [weierstrassCurveAffine (f := K.val) (P := Affine.Point.map (W' := W) (σ : K →ₐ[F] K) S0),
          weierstrassCurveAffine (f := K.val) (P := S0)] at this
        exact K.val.injective this
    obtain ⟨T, hT, hMulBound_29⟩ := hLogBound_36 τ hA hB'
    refine ⟨T, hT, ?_, ?_, σ, hyyInProof, ?_, S0, ?_, homogeneousComponentMemMove⟩
    · have := hvalImpl (6 * p : F)
      rw [hvImpl.1, one_pow, map_mul, map_ofNat, map_natCast] at this
      exact this
    · have := hvalImpl (W.c₄ ^ 3 / W.Δ)
      rw [this]
      exact pow_le_one' (valuationLeOne_36 v hvImpl.2.1) n
    · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 hMulBound_29
      refine AddSubgroup.mem_zmultiples_iff.2 ⟨k, hinj ?_⟩
      have h1 := liftNormalAlgebraicClosure W K σ 1 (desc T)
      rw [pow_one, pow_one, hdesc' T (hspImpl T hT)] at h1
      rw [map_zsmul, hdesc' T (hspImpl T hT), hk, h1]
    · rw [← hS0]; exact addOrderOf_nsmul_eq_zero S0
  set VsImpl := hFiniteDimensionalEqSubmodule.toFinset with hVs
  have hstepImpl : ∀ v ∈ VsImpl, (finrank F K : ℝ) * log (Ideal.absNorm v.asIdeal) ≤
      ∑ w ∈ hDesc_2, (if w.asIdeal.LiesOver v.asIdeal then
        ∑ T ∈ s, (if ValuationAlgebraMapCondition_3 W p (desc T) w then a w else 0) else 0) := by
    intro v hvs
    have hvImpl : v ∈ V := hFiniteDimensionalEqSubmodule.mem_toFinset.1 hvs
    have hW : ∀ w : HeightOneSpectrum (𝓞 K), w.asIdeal.LiesOver v.asIdeal → w ∈ hDesc_2 := by
      intro w hw
      apply hFiniteDimensionalIdentity
      obtain ⟨n, hn, hvalImpl⟩ := valuationIdentity_191 v w hw
      rw [hvalImpl]
      intro h1
      have hNeInProof : v.valuation F W.Δ ≠ 1 := by
        intro h; apply hvImpl.2.2; unfold vAdd; rw [h]; simp
      have hne0 : v.valuation F W.Δ ≠ 0 := by simpa using hΔ
      apply hNeInProof
      have := congrArg WithZero.log h1
      rw [WithZero.log_pow, WithZero.log_one, nsmul_eq_mul] at this
      have h2 : WithZero.log (v.valuation F W.Δ) = 0 := by
        rcases mul_eq_zero.1 this with h | h
        · exact absurd (by exact_mod_cast h) hn.ne'
        · exact h
      rw [← WithZero.exp_log hne0, h2, WithZero.exp_zero]
    refine le_trans (finrankLeAsIdeal v x
      (oneLeVAdd_4 W hΔ hc4Impl hc6Impl e he v hvImpl.2.1 hvImpl.2.2) hDesc_2 hW) ?_
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs with hw
    · obtain ⟨T, hT, hEqInProof_37⟩ := hHeightOneSpectrumAsIdeal v hvImpl w hw
      have hwTImpl : w ∈ S T := Finset.mem_filter.2 ⟨hW w hw, hEqInProof_37⟩
      have hle : (if ValuationAlgebraMapCondition_3 W p (desc T) w then a w else 0) ≤
          ∑ T' ∈ s, (if ValuationAlgebraMapCondition_3 W p (desc T') w then a w else 0) :=
        Finset.single_le_sum (f := fun T' => if ValuationAlgebraMapCondition_3 W p (desc T') w then a w else 0)
          (fun T' _ => by
            split_ifs with h'
            · exact ha0 T' w (Finset.mem_filter.2 ⟨hW w hw, h'⟩)
            · exact le_rfl) hT
      simpa [hEqInProof_37] using hle
    · exact le_rfl
  set B : HeightOneSpectrum (𝓞 K) → ℝ :=
    fun w => ∑ T ∈ s, (if ValuationAlgebraMapCondition_3 W p (desc T) w then a w else 0) with hB
  have hB0 : ∀ w, 0 ≤ B w := fun w => Finset.sum_nonneg fun T _ => by
    split_ifs with h'
    · exact mul_nonneg (by exact_mod_cast hNumberField w h'.2.1) (Real.log_natCast_nonneg _)
    · exact le_rfl
  have hsum : (finrank F K : ℝ) * ∑ v ∈ VsImpl, log (Ideal.absNorm v.asIdeal) ≤
      ∑ T ∈ s, ∑ w ∈ S T, a w := by
    rw [Finset.mul_sum]
    calc ∑ v ∈ VsImpl, (finrank F K : ℝ) * log (Ideal.absNorm v.asIdeal)
        ≤ ∑ v ∈ VsImpl, ∑ w ∈ hDesc_2, (if w.asIdeal.LiesOver v.asIdeal then B w else 0) :=
          Finset.sum_le_sum hstepImpl
      _ = ∑ w ∈ hDesc_2, ∑ v ∈ VsImpl, (if w.asIdeal.LiesOver v.asIdeal then B w else 0) :=
          Finset.sum_comm
      _ ≤ ∑ w ∈ hDesc_2, B w := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have hcard : (VsImpl.filter fun v => w.asIdeal.LiesOver v.asIdeal).card ≤ 1 := by
            refine Finset.card_le_one.2 fun v1 h1 v2 h2 => ?_
            have e1 := (Finset.mem_filter.1 h1).2.over
            have e2 := (Finset.mem_filter.1 h2).2.over
            exact HeightOneSpectrum.ext (e1.trans e2.symm)
          calc ((VsImpl.filter fun v => w.asIdeal.LiesOver v.asIdeal).card : ℝ) * B w ≤ 1 * B w :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hB0 w)
            _ = B w := one_mul _
      _ = ∑ T ∈ s, ∑ w ∈ hDesc_2, (if ValuationAlgebraMapCondition_3 W p (desc T) w then a w else 0) :=
          Finset.sum_comm
      _ = ∑ T ∈ s, ∑ w ∈ S T, a w := by
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [hS, Finset.sum_filter]
  have hdegImpl : (finrank ℚ K : ℝ) = finrank ℚ F * finrank F K := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F K).symm
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hKLeF : (0 : ℝ) < finrank F K := by exact_mod_cast Module.finrank_pos
  have hell : heightOneSpectrumValuation_15 W p e =
      (∑ v ∈ VsImpl, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
    unfold heightOneSpectrumValuation_15
    congr 1
    exact finsum_mem_eq_finite_toFinset_sum _ hFiniteDimensionalEqSubmodule
  rw [hell]
  calc (∑ v ∈ VsImpl, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F
      = ((finrank F K : ℝ) * ∑ v ∈ VsImpl, log (Ideal.absNorm v.asIdeal)) / finrank ℚ K := by
        rw [hdegImpl]; field_simp
    _ ≤ (∑ T ∈ s, ∑ w ∈ S T, a w) / finrank ℚ K :=
        div_le_div_of_nonneg_right hsum (by positivity)
    _ = ∑ T ∈ s, (∑ w ∈ S T, a w) / finrank ℚ K := by rw [Finset.sum_div]
    _ ≤ ∑ T ∈ s, (ht (jInv W) / 5000 + log p ^ 3) := Finset.sum_le_sum hbound
    _ = s.card * (ht (jInv W) / 5000 + log p ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]

end Corollaries.AddOrderOfEqPrimeZmultiplesTheory
