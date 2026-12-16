module
public import P.EllipticGaloisImages.TateParameters.WithTopAddValuation
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition
public import P.EllipticGaloisImages.QExpansionPrinciple.IdealHasSumCondition
public import P.EllipticGaloisImages.QExpansionPrinciple.HeightOneSpectrumMembership
import P.EllipticGaloisImages.TateParameters.JInvIdentity

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Helpers

private lemma isPrimitiveRootZMod_2 (p : ℕ) [Fact p.Prime] :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p := by
  have hpowImpl : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨?_, fun l hl => ?_⟩
  · rw [hpowImpl, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [hpowImpl, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma valueEqZero_372 {Ω : Type} [Field Ω]
    (ν : AddValuation Ω (WithTop ℝ)) {p : ℕ} (hp : 0 < p) {ω : Ω} (hω : ω ^ p = 1) : ν ω = 0 := by
  have hValueNeZero_18 : ω ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne'] at hω
    exact zero_ne_one hω
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 hValueNeZero_18)
  have h := congrArg ν hω
  rw [AddValuation.map_pow, AddValuation.map_one, ← hc, ← WithTop.coe_nsmul] at h
  have h' : (p : ℝ) * c = 0 := by
    rw [← nsmul_eq_mul]
    exact_mod_cast h
  rw [← hc, (mul_eq_zero.1 h').resolve_left (by exact_mod_cast hp.ne'), WithTop.coe_zero]

private lemma oneIdentity_98 {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {p : ℕ} (hν : ν (p : Ω) = 0) {η : Ω} (hη : η ^ p = 1) (h : 0 < ν (η - 1)) : η = 1 := by
  by_contra hNeInProof
  have hsum : ∑ i ∈ Finset.range p, η ^ i = 0 := by
    have := geom_sum_mul η p
    rw [hη, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hNeInProof)
  have hValueNonneg_21 : (0 : WithTop ℝ) ≤ ν η := by
    have := AddValuation.map_add ν (η - 1) 1
    rw [sub_add_cancel, AddValuation.map_one] at this
    exact le_trans (le_min h.le le_rfl) this
  have htermImpl : ∀ i ∈ Finset.range p, ν (η - 1) ≤ ν (η ^ i - 1) := by
    intro i _
    rw [← geom_sum_mul η i, AddValuation.map_mul]
    have : (0 : WithTop ℝ) ≤ ν (∑ j ∈ Finset.range i, η ^ j) :=
      AddValuation.map_le_sum ν fun j _ => by
        rw [AddValuation.map_pow]
        exact nsmul_nonneg hValueNonneg_21 j
    exact le_add_of_nonneg_left this
  have coeffInProof_52 : ∑ i ∈ Finset.range p, (η ^ i - 1) = -(p : Ω) := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      zero_sub]
  have hle := AddValuation.map_le_sum ν htermImpl
  rw [coeffInProof_52, AddValuation.map_neg, hν] at hle
  exact absurd (lt_of_lt_of_le h hle) (lt_irrefl _)

private lemma periodicEqZMod (p : ℕ) [NeZero p] (m : ℕ) (τ : ℍ) :
    Function.Periodic.qParam p ((ModularGroup.T ^ (m : ℤ) • τ : ℍ) : ℂ) =
      (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ m * Function.Periodic.qParam p τ := by
  rw [ModularGroup.coe_T_zpow_smul_eq, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one,
    ZMod.stdAddChar_apply, ZMod.toCircle_natCast, Function.Periodic.qParam,
    Function.Periodic.qParam, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma zModGt_37 {p : ℕ} [NeZero p] {f f' : ℍ → ℂ} {β γ : ℕ → ℂ} (m : ℕ)
    (hf : SummableExpCondition p p f β) (hf' : SummableExpCondition p p f' γ)
    (he : ∀ τ, f' τ = f (ModularGroup.T ^ (m : ℤ) • τ)) :
    SummableExpCondition p p f' (fun n => β n * (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (m * n)) := by
  refine ⟨hf'.1, fun τ => ?_⟩
  have h := hf.2 (ModularGroup.T ^ (m : ℤ) • τ)
  rw [periodicEqZMod, ← he] at h
  have hp1 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  convert h using 1
  · funext n
    beta_reduce
    rw [mul_pow, pow_mul]
    ring
  · rw [mul_pow, ← pow_mul, mul_comm m p, pow_mul, hp1, one_pow, one_mul]

private lemma zModEqMul_2 {p : ℕ} (A B : SL(2, ℤ)) :
    (A * B).1.map ((↑) : ℤ → ZMod p) = A.1.map (↑) * B.1.map (↑) :=
  (Int.castRingHom (ZMod p)).mapMatrix.map_mul A.1 B.1

end Helpers

section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma weierstrassCurveAffine_4 {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L)
    (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P).xRep 0 = σ (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

private lemma xRepFinCasesEq {W : WeierstrassCurve F} {p : ℕ}
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {σ : L ≃ₐ[F] L}
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hM : WeierstrassCurveAffineCondition e σ M) (k : Fin 3)
    (a : Fin 2 → ZMod p) : σ (algebraMapXRep e k a) = algebraMapXRep e k (M *ᵥ a) := by
  have hx : σ ((e a).xRep 0) = (e (M *ᵥ a)).xRep 0 := by
    rw [← hM a, weierstrassCurveAffine_4]
  fin_cases k <;>
    simp [algebraMapXRep, map_div₀, map_mul, map_add, map_pow, AlgEquiv.commutes, hx, map_ofNat]

private lemma algebraMapIdentity_136 (hJImpl : PeriodPairCondition) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ}
    [Fact p.Prime] {ι : L →+* ℂ} {ζ : L} (P : NumberFieldMvPolynomialCondition F L W p ι ζ) :
    modularFormDiscriminant P.τ = ι (algebraMap F L (jInv W)) := by
  obtain ⟨Λ, hΛ, hτ, -⟩ := P.lattice
  have hValueNeZero_15 : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  rw [jInvIdentity hJImpl _ hValueNeZero_15 Λ hΛ P.τ hτ]
  simp [jInv, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]

end Torsion

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

omit [FiniteDimensional F L] [IsGalois F L] in
private lemma valueEqZero_421 {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : AsIdealComapCondition w v) {p : ℕ} (hp : p ≠ 0)
    (hValuationEqOne_2 : vAdd v (6 * p : F) = 0) {Ω : Type} [Field Ω] [Algebra L Ω]
    (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((vAdd w y : ℝ) : WithTop ℝ)) :
    ν (p : Ω) = 0 := by
  have h6Impl : v.valuation F (6 * p : F) = 1 := by
    have hNeInProof : v.valuation F (6 * p : F) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 hp)
    unfold vAdd at hValuationEqOne_2
    rw [← WithZero.exp_log hNeInProof, neg_eq_zero.1 hValuationEqOne_2, WithZero.exp_zero]
  have hn : ∀ n : ℕ, v.valuation F (n : F) ≤ 1 := fun n => by
    exact_mod_cast v.valuation_le_one (K := F) (n : 𝓞 F)
  have hMulLeOne_2 : v.valuation F (6 : F) ≤ 1 := by simpa using hn 6
  have hpvImpl : v.valuation F (p : F) = 1 := by
    refine le_antisymm (hn p) (not_lt.1 fun hlt => ?_)
    have := mul_lt_one_of_lt_of_le hlt hMulLeOne_2
    rw [← map_mul, show (p : F) * 6 = 6 * p by ring, h6Impl] at this
    exact lt_irrefl _ this
  have hVAddIdentity_3 : vAdd v (p : F) = 0 := by
    unfold vAdd
    rw [hpvImpl, WithZero.log_one, neg_zero]
  have hValuationIdentityEqWithZero : vAdd w (p : L) = 0 := by
    have := vAddIdentity hwv (p : F)
    rwa [map_natCast, hVAddIdentity_3, mul_zero] at this
  have := hν (p : L) (Nat.cast_ne_zero.2 hp)
  rwa [map_natCast, hValuationIdentityEqWithZero, Int.cast_zero, WithTop.coe_zero] at this


theorem existsVAddJInv_2
    (withTopInProof_6 : PrimeZModCondition_2) (withTopInProof_5 : PrimeZModCondition) (evalInProof_32 : PrimeZModCondition_5) (extInProof_6 : PrimeZModCondition_4)
    (hBallMembership_2 : PrimeZModCondition_3) (withTopInProof_4 : SubringMulActionCondition) (hgateInProof : PrimeMatrixCondition_2) (withTopInProof_7 : CorollariesCondition)
    (hXMemO : AnalyticOrderAtOfComplexCondition) (hJImpl : PeriodPairCondition) (hVarsSubsetV : ValuationPolynomialCondition) (hQ1Impl : IdealHasSumCondition_2)
    (hAddLeS : IdealEquivCondition) (hQ2Impl : IdealHasSumCondition)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : NumberFieldMvPolynomialCondition F L W p ι ζ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : AsIdealComapCondition w v)
    (hValuationEqOne_2 : vAdd v (6 * p : F) = 0) (hvImpl : 0 < -vAdd v (jInv W) ∧ -vAdd v (jInv W) < p)
    (σ : L ≃ₐ[F] L) (hσ : IsInertiaAtImpl w σ) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : WeierstrassCurveAffineCondition P.e σ M) {Ω : Type} [Field Ω] [Algebra L Ω]
    (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((vAdd w y : ℝ) : WithTop ℝ))
    (σ' : Ω ≃+* Ω) (hσ' : ∀ y : L, σ' (algebraMap L Ω y) = algebraMap L Ω (σ y))
    (addValuationInProof_5 : ∀ z, ν (σ' z) = ν z) (κ : subringInProof_6 p →+* L) (hκ : ∀ z, ι (κ z) = z) :
    ∃ Λ : ℝ, ∀ (q : F) (x : Ω) (g : SL(2, ℤ)), vAdd v q = -vAdd v (jInv W) →
      x ^ p = algebraMap L Ω (algebraMap F L q) → ZModSubringCondition P.e ν κ x g Λ →
      ∃ ε r : ZMod p, (ε = 1 ∨ ε = -1) ∧
        σ' x = algebraMap L Ω (κ ⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ), Subring.subset_closure rfl⟩) ^
          (-r).val * x ∧
        M = ε • ((g.1.map ((↑) : ℤ → ZMod p))⁻¹ * !![1, r; 0, 1] * g.1.map ((↑) : ℤ → ZMod p)) := by
  have hpP : p.Prime := Fact.out
  have hp0 : 0 < p := hpP.pos
  obtain ⟨g0Impl, hg0⟩ : ∃ g0Impl : subringInProof_6 p,
      g0Impl = ⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ), Subring.subset_closure rfl⟩ := ⟨_, rfl⟩
  obtain ⟨hAddValuation_19, hIsPrimitiveRootEqMapOfInjective⟩ : ∃ z : L, z = κ g0Impl := ⟨_, rfl⟩
  have hIsPrimitiveRootIdentity_2 : IsPrimitiveRoot hAddValuation_19 p :=
    IsPrimitiveRoot.of_map_of_injective (f := ι)
      (by rw [hIsPrimitiveRootEqMapOfInjective, hκ, hg0]; exact isPrimitiveRootZMod_2 p) ι.injective
  have hω : IsPrimitiveRoot (algebraMap L Ω hAddValuation_19) p :=
    hIsPrimitiveRootIdentity_2.map_of_injective (algebraMap L Ω).injective
  have hValueNeZero_18 : algebraMap L Ω hAddValuation_19 ≠ 0 := hω.ne_zero hpP.ne_zero
  have hInjectiveGtZMod : ν (p : Ω) = 0 := valueEqZero_421 hwv hpP.ne_zero hValuationEqOne_2 ν hν
  have hDim : σ hAddValuation_19 = hAddValuation_19 := by
    have hle : w.valuation L hAddValuation_19 ≤ 1 := by
      by_contra h
      push Not at h
      have h2 : w.valuation L hAddValuation_19 ^ p = 1 := by rw [← map_pow, hIsPrimitiveRootIdentity_2.pow_eq_one, map_one]
      exact (one_lt_pow₀ h hpP.ne_zero).ne' h2
    by_contra hNeInProof
    have hd0Impl : σ hAddValuation_19 - hAddValuation_19 ≠ 0 := sub_ne_zero.2 hNeInProof
    have hpos : 0 < ν (algebraMap L Ω (σ hAddValuation_19 - hAddValuation_19)) := by
      have hv0Impl : w.valuation L (σ hAddValuation_19 - hAddValuation_19) ≠ 0 := (Valuation.ne_zero_iff _).2 hd0Impl
      have hl : WithZero.log (w.valuation L (σ hAddValuation_19 - hAddValuation_19)) < 0 := by
        rw [WithZero.log_lt_iff_lt_exp hv0Impl, WithZero.exp_zero]
        exact hσ hAddValuation_19 hle
      have ho : (0 : ℝ) < (vAdd w (σ hAddValuation_19 - hAddValuation_19) : ℝ) := by
        unfold vAdd
        exact_mod_cast (by omega : (0 : ℤ) < -WithZero.log (w.valuation L (σ hAddValuation_19 - hAddValuation_19)))
      rw [hν _ hd0Impl]
      exact WithTop.coe_pos.2 ho
    have hCardEqLeAddRight : (σ hAddValuation_19) ^ p = 1 := by rw [← map_pow, hIsPrimitiveRootIdentity_2.pow_eq_one, map_one]
    have hη : algebraMap L Ω (σ hAddValuation_19) * (algebraMap L Ω hAddValuation_19)⁻¹ = 1 := by
      refine oneIdentity_98 ν hInjectiveGtZMod ?_ ?_
      · rw [mul_pow, ← map_pow, hCardEqLeAddRight, map_one, inv_pow, hω.pow_eq_one, inv_one, mul_one]
      · have e : algebraMap L Ω (σ hAddValuation_19) * (algebraMap L Ω hAddValuation_19)⁻¹ - 1 =
            algebraMap L Ω (σ hAddValuation_19 - hAddValuation_19) * (algebraMap L Ω hAddValuation_19)⁻¹ := by
          rw [map_sub, sub_mul, mul_inv_cancel₀ hValueNeZero_18]
        rw [e, AddValuation.map_mul, AddValuation.map_inv,
          valueEqZero_372 ν hp0 hω.pow_eq_one, neg_zero, add_zero]
        exact hpos
    rw [mul_inv_eq_one₀ hValueNeZero_18] at hη
    exact hNeInProof ((algebraMap L Ω).injective hη)
  have hPowEqBy_21 : ∀ z, σ (κ z) = κ z := by
    rintro ⟨z, hz⟩
    induction hz using Subring.closure_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff] at hy
      subst hy
      rw [hIsPrimitiveRootEqMapOfInjective, hg0] at hDim
      exact hDim
    | zero =>
      have h : (⟨0, Subring.zero_mem _⟩ : subringInProof_6 p) = 0 := rfl
      rw [h, map_zero, map_zero]
    | one =>
      have h : (⟨1, Subring.one_mem _⟩ : subringInProof_6 p) = 1 := rfl
      rw [h, map_one, map_one]
    | add y y' hy hy' ih ih' =>
      have h : (⟨y + y', Subring.add_mem _ hy hy'⟩ : subringInProof_6 p) = ⟨y, hy⟩ + ⟨y', hy'⟩ := rfl
      rw [h, map_add, map_add, ih, ih']
    | neg y hy ih =>
      have h : (⟨-y, Subring.neg_mem _ hy⟩ : subringInProof_6 p) = -⟨y, hy⟩ := rfl
      rw [h, map_neg, map_neg, ih]
    | mul y y' hy hy' ih ih' =>
      have h : (⟨y * y', Subring.mul_mem _ hy hy'⟩ : subringInProof_6 p) = ⟨y, hy⟩ * ⟨y', hy'⟩ := rfl
      rw [h, map_mul, map_mul, ih, ih']
  have hJ0Impl : jInv W ≠ 0 := by
    intro h
    have h1 := hvImpl.1
    rw [h] at h1
    simp [vAdd] at h1
  have hJInvDistinct : jInv W ≠ 1728 := by
    intro h
    have h1 := hvImpl.1
    rw [h] at h1
    have hle : v.valuation F (1728 : F) ≤ 1 := by
      exact_mod_cast v.valuation_le_one (K := F) ((1728 : ℕ) : 𝓞 F)
    have hNeInProof : v.valuation F (1728 : F) ≠ 0 := (Valuation.ne_zero_iff _).2 (by norm_num)
    have hl : WithZero.log (v.valuation F (1728 : F)) ≤ 0 := by
      rwa [WithZero.log_le_iff_le_exp hNeInProof, WithZero.exp_zero]
    unfold vAdd at h1
    omega
  have hGermIdentity := algebraMapIdentity_136 hJImpl hΔ P
  have hj0 : modularFormDiscriminant P.τ ≠ 0 := by
    rw [hGermIdentity]
    intro h
    exact hJ0Impl ((map_eq_zero _).1 ((map_eq_zero _).1 h))
  have hInvariant : modularFormDiscriminant P.τ ≠ 1728 := by
    rw [hGermIdentity]
    intro h
    apply hJInvDistinct
    apply (ι.comp (algebraMap F L)).injective
    simp only [RingHom.comp_apply, map_ofNat]
    exact h
  have hL := hJImpl P.τ
  have hD0 : periodPair_5 P.τ ≠ 0 := by
    intro h
    apply hj0
    rw [← hL, periodPair_7, h, div_zero]
  have hPeriodPairDistinct : periodPair_6 P.τ ≠ 0 := by
    intro h
    apply hj0
    rw [← hL, periodPair_7, h]
    simp
  have hPeriodPairDistinct_2 : periodPair_8 P.τ ≠ 0 := by
    intro h
    apply hInvariant
    have e : periodPair_5 P.τ = periodPair_6 P.τ ^ 3 / 1728 := by
      rw [periodPair_5, h]
      ring
    rw [← hL, periodPair_7, e, div_div_eq_mul_div, mul_div_cancel_left₀ _ (pow_ne_zero 3 hPeriodPairDistinct)]
  have hX : ∀ b b', periodPair_2 0 p b P.τ = periodPair_2 0 p b' P.τ →
      periodPairWeierstrassP p b P.τ = periodPairWeierstrassP p b' P.τ := by
    intro b b' h
    simp only [periodPair_2] at h
    have hc : periodPair_6 P.τ * periodPair_8 P.τ / periodPair_5 P.τ ≠ 0 :=
      div_ne_zero (mul_ne_zero hPeriodPairDistinct hPeriodPairDistinct_2) hD0
    refine mul_left_cancel₀ hc ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact h
  have hmult : (corollariesInProof_2 0 p : L) ≠ 0 := Nat.cast_ne_zero.2 (by unfold corollariesInProof_2; positivity)
  obtain ⟨V, hV⟩ : ∃ V : (Fin 2 → ZMod p) → L,
      V = fun b => (corollariesInProof_2 0 p : L) * algebraMapXRep P.e 0 b := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ := (Set.finite_range
    (fun b : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) => vAdd w (V b.1 - V b.2))).bddAbove
  have hBle : ∀ b b', vAdd w (V b - V b') ≤ B := fun b b' => hB ⟨(b, b'), rfl⟩
  refine ⟨(B : ℝ) + ((asIdealRamificationIdx (F := F) w * (-vAdd v (jInv W)) : ℤ) : ℝ) + 1, ?_⟩
  intro q x g hq hxp hm
  have hq0Impl : q ≠ 0 := by
    rintro rfl
    have h1 := hvImpl.1
    rw [← hq] at h1
    simp [vAdd] at h1
  have hqL : algebraMap F L q ≠ 0 := (map_ne_zero _).2 hq0Impl
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hp0.ne'] at hxp
    exact hqL ((algebraMap L Ω).injective (by rw [← hxp, map_zero]))
  have hMulLeSub : ν (x ^ p) = ((vAdd w (algebraMap F L q) : ℝ) : WithTop ℝ) := by
    rw [hxp, hν _ hqL]
  have hOrderBound_2 : vAdd w (algebraMap F L q) = asIdealRamificationIdx (F := F) w * (-vAdd v (jInv W)) := by
    rw [vAddIdentity hwv, hq]
  have hPowIdentity_200 : (σ' x / x) ^ p = 1 := by
    rw [div_pow, ← map_pow, hxp, hσ', AlgEquiv.commutes, div_self]
    exact (map_ne_zero _).2 hqL
  obtain ⟨i, hip, hi⟩ := hω.eq_pow_of_pow_eq_one hPowIdentity_200
  have hOneLeAlgebraMap : σ' x = algebraMap L Ω hAddValuation_19 ^ i * x := by rw [hi, div_mul_cancel₀ _ hx0]
  have hcvImpl : ((i : ZMod p)).val = i := ZMod.val_natCast_of_lt hip
  have hZModIdentity_14 : g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map (↑) = 1 := by
    rw [← zModEqMul_2, mul_inv_cancel]
    simp
  have hZModIdentity_15 : (g⁻¹).1.map ((↑) : ℤ → ZMod p) * g.1.map (↑) = 1 := by
    rw [← zModEqMul_2, inv_mul_cancel]
    simp
  set G := g.1.map ((↑) : ℤ → ZMod p) with hG
  set matrixSubmoduleZMod := (g⁻¹).1.map ((↑) : ℤ → ZMod p) with hLe_48
  obtain ⟨t', ht'⟩ : ∃ t' : Matrix (Fin 2) (Fin 2) (ZMod p), t' = !![1, -(i : ZMod p); 0, 1] :=
    ⟨_, rfl⟩
  set Ti := (ModularGroup.T ^ (i : ℤ)).1.map ((↑) : ℤ → ZMod p) with hTi
  have tendstoFilter_6 : Ti * t' = 1 := by
    rw [hTi, ModularGroup.coe_T_zpow, ht']
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hGinj : ∀ b, b ≠ 0 → G *ᵥ b ≠ 0 := by
    intro b hb h
    apply hb
    rw [← one_mulVec b, ← hZModIdentity_15, ← mulVec_mulVec, h, mulVec_zero]
  have hMLtA : ∀ a, a ≠ 0 → M *ᵥ a ≠ 0 := by
    intro a ha h0
    apply ha
    apply P.injectiveInProof_7
    apply WeierstrassCurve.Affine.Point.map_injective (W' := W) (f := (σ : L →ₐ[F] L))
    rw [hM a, h0, map_zero, map_zero]
  have hLtInProof_10 : ∀ a, a ≠ 0 →
      M *ᵥ a = matrixSubmoduleZMod *ᵥ (t' *ᵥ (G *ᵥ a)) ∨ M *ᵥ a = -(matrixSubmoduleZMod *ᵥ (t' *ᵥ (G *ᵥ a))) := by
    intro a ha
    obtain ⟨a', ha'⟩ : ∃ a', a' = matrixSubmoduleZMod *ᵥ (t' *ᵥ (G *ᵥ a)) := ⟨_, rfl⟩
    rw [← ha']
    have hHaIdentity : G *ᵥ a' = t' *ᵥ (G *ᵥ a) := by rw [ha', mulVec_mulVec, hZModIdentity_14, one_mulVec]
    have hPolynomialEqZero_2 : G *ᵥ a = Ti *ᵥ (G *ᵥ a') := by rw [hHaIdentity, mulVec_mulVec, tendstoFilter_6, one_mulVec]
    have hSubtypeDistinct : a' ≠ 0 := by
      intro h0
      apply hGinj a ha
      rw [hPolynomialEqZero_2, h0, mulVec_zero, mulVec_zero]
    obtain ⟨β, hCStrictBound, hβ⟩ := withTopInProof_5 0 p (G *ᵥ a) (hGinj a ha)
    obtain ⟨γ, -, hγ⟩ := withTopInProof_5 0 p (G *ᵥ a') (hGinj a' hSubtypeDistinct)
    have hPowEqMatrix : ∀ τ, (corollariesInProof_2 0 p : ℂ) * periodPair_2 0 p (G *ᵥ a') τ =
        (corollariesInProof_2 0 p : ℂ) * periodPair_2 0 p (G *ᵥ a) (ModularGroup.T ^ (i : ℤ) • τ) := by
      intro τ
      have h := withTopInProof_6 0 p (ModularGroup.T ^ (i : ℤ)) (G *ᵥ a') τ
      rw [← hTi, ← hPolynomialEqZero_2] at h
      rw [h]
    have hβ' := zModGt_37 i hβ hγ hPowEqMatrix
    obtain ⟨β₀, hβ₀⟩ : ∃ β₀ : ℕ → subringInProof_6 p, β₀ = fun j => ⟨β j, hCStrictBound j⟩ := ⟨_, rfl⟩
    obtain ⟨β₁, hβ₁⟩ : ∃ β₁ : ℕ → subringInProof_6 p, β₁ = fun j => β₀ j * g0Impl ^ (i * j) :=
      ⟨_, rfl⟩
    have hLe_68 : SummableExpCondition p p (fun τ => (corollariesInProof_2 0 p : ℂ) * periodPair_2 0 p (G *ᵥ a) τ)
        (fun j => (β₀ j : ℂ)) := by
      rw [hβ₀]
      exact hβ
    have hMulIdentity_38 : SummableExpCondition p p (fun τ => (corollariesInProof_2 0 p : ℂ) * periodPair_2 0 p (G *ᵥ a') τ)
        (fun j => (β₁ j : ℂ)) := by
      have e : (fun j => (β₁ j : ℂ)) =
          fun n => β n * (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (i * n) := by
        funext j
        rw [hβ₁, hβ₀, hg0]
        simp
      rw [e]
      exact hβ'
    obtain ⟨D₀, hFactorialIdentity⟩ := hm 0 a β₀ ha hLe_68
    obtain ⟨D₁, hPowBound_73⟩ := hm 0 a' β₁ hSubtypeDistinct hMulIdentity_38
    have hE := hFactorialIdentity (max D₀ D₁) (le_max_left _ _)
    have hEImpl := hPowBound_73 (max D₀ D₁) (le_max_right _ _)
    obtain ⟨S, hS⟩ : ∃ S : Ω,
        S = ∑ j ∈ Finset.range (max D₀ D₁ + 1), algebraMap L Ω (κ (β₀ j)) * x ^ j := ⟨_, rfl⟩
    obtain ⟨S', hS'⟩ : ∃ S' : Ω,
        S' = ∑ j ∈ Finset.range (max D₀ D₁ + 1), algebraMap L Ω (κ (β₁ j)) * x ^ j := ⟨_, rfl⟩
    rw [← hS] at hE
    rw [← hS'] at hEImpl
    have ballInProof_13 : σ' S = S' := by
      rw [hS, hS', map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, hσ', hPowEqBy_21, hOneLeAlgebraMap]
      simp only [hβ₁, map_mul, map_pow, ← hIsPrimitiveRootEqMapOfInjective]
      ring
    have matrixZMod_47 : σ' (algebraMap L Ω ((corollariesInProof_2 0 p : L) * algebraMapXRep P.e 0 a) * x ^ p -
        S) = algebraMap L Ω (V (M *ᵥ a)) * x ^ p - S' := by
      rw [map_sub, ballInProof_13, map_mul, map_pow, hσ', hOneLeAlgebraMap, map_mul, map_natCast,
        xRepFinCasesEq hM, mul_pow, ← pow_mul, mul_comm i p, pow_mul,
        hω.pow_eq_one, one_pow, one_mul, hV]
    have e : σ' (algebraMap L Ω ((corollariesInProof_2 0 p : L) * algebraMapXRep P.e 0 a) * x ^ p -
        S) - (algebraMap L Ω ((corollariesInProof_2 0 p : L) * algebraMapXRep P.e 0 a') * x ^ p - S') =
        algebraMap L Ω (V (M *ᵥ a) - V a') * x ^ p := by
      rw [matrixZMod_47, hV]
      simp only [map_sub]
      ring
    have hminImpl := AddValuation.map_sub ν
      (σ' (algebraMap L Ω ((corollariesInProof_2 0 p : L) * algebraMapXRep P.e 0 a) * x ^ p - S))
      (algebraMap L Ω ((corollariesInProof_2 0 p : L) * algebraMapXRep P.e 0 a') * x ^ p - S')
    rw [addValuationInProof_5, e] at hminImpl
    have hdiff := le_trans (le_min hE hEImpl) hminImpl
    have hd : V (M *ᵥ a) - V a' = 0 := by
      by_contra hd
      rw [AddValuation.map_mul, hν _ hd, hMulLeSub, hOrderBound_2, ← WithTop.coe_add, WithTop.coe_le_coe] at hdiff
      have h2 : ((vAdd w (V (M *ᵥ a) - V a') : ℤ) : ℝ) ≤ B := by exact_mod_cast hBle (M *ᵥ a) a'
      push_cast at hdiff
      linarith
    have hV0 : algebraMapXRep P.e 0 (M *ᵥ a) = algebraMapXRep P.e 0 a' := by
      simp only [hV, sub_eq_zero] at hd
      exact mul_left_cancel₀ hmult hd
    have hw := congrArg ι hV0
    rw [periodPairIdentity hΔ P 0 (hMLtA a ha), periodPairIdentity hΔ P 0 hSubtypeDistinct] at hw
    by_contra hNeInProof
    push Not at hNeInProof
    exact (hBallMembership_2 p (M *ᵥ a) a' (hMLtA a ha) hSubtypeDistinct hNeInProof.1 hNeInProof.2).1 P.τ (hX _ _ hw)
  have hcard : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    Finset.card_le_two.trans (by norm_num)
  obtain ⟨U, hU, hMU⟩ := hgateInProof p {1, -1} M (matrixSubmoduleZMod * t' * G) (by omega) hcard (fun a => by
    by_cases ha : a = 0
    · exact ⟨1, by simp, by simp [ha]⟩
    · rcases hLtInProof_10 a ha with h | h
      · exact ⟨1, by simp, by rw [h, one_mulVec, mulVec_mulVec, mulVec_mulVec]⟩
      · exact ⟨-1, by simp, by rw [h, neg_mulVec, one_mulVec, mulVec_mulVec, mulVec_mulVec]⟩)
  have hGinv : G⁻¹ = matrixSubmoduleZMod := Matrix.inv_eq_left_inv hZModIdentity_15
  have hx' : σ' x = algebraMap L Ω (κ ⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ),
      Subring.subset_closure rfl⟩) ^ (-(-(i : ZMod p))).val * x := by
    rw [neg_neg, hcvImpl, hOneLeAlgebraMap, hIsPrimitiveRootEqMapOfInjective, hg0]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hU
  rcases hU with rfl | rfl
  · exact ⟨1, -(i : ZMod p), Or.inl rfl, hx', by rw [hMU, one_mul, one_smul, hGinv, ht']⟩
  · exact ⟨-1, -(i : ZMod p), Or.inr rfl, hx', by
      rw [hMU, neg_one_mul, neg_one_smul, hGinv, ht']⟩

end Corollaries
