module
public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.VAddIsInertiaAt
public import P.EllipticGaloisImages.QExpansionPrinciple.HeightOneSpectrumMembership
public import P.EllipticGaloisImages.FrickeFunctions.ZModNeValuation

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section hbcInProof_2

variable {K : Type} [Field K] [NumberField K] (u : HeightOneSpectrum (𝓞 K))

private lemma vAddIdentity_10 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    vAdd u (x * y) = vAdd u x + vAdd u y := by
  simp only [vAdd, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma vAddIdentity_8 (x : K) (n : ℕ) : vAdd u (x ^ n) = n * vAdd u x := by
  simp [vAdd, WithZero.log_pow]

private lemma vAddEqZero_4 {x : K} (h : u.valuation K x = 1) : vAdd u x = 0 := by
  simp [vAdd, h]

private lemma valuationEqOne_54 {x : K} (hx : x ≠ 0) (h : vAdd u x = 0) :
    u.valuation K x = 1 := by
  have hvImpl : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (u.valuation K x) = 0 := by simpa [vAdd] using h
  rw [← WithZero.exp_log hvImpl, hl, WithZero.exp_zero]

private lemma valuationLtOne_76 {x : K} (h : 0 < vAdd u x) : u.valuation K x < 1 := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp [vAdd] at h
  have hvImpl : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (u.valuation K x) < 0 := by simp only [vAdd] at h; omega
  rwa [WithZero.log_lt_iff_lt_exp hvImpl, WithZero.exp_zero] at hl

private lemma valuationLeOne_3 (n : ℕ) : u.valuation K n ≤ 1 := by
  simpa using u.valuation_le_one (K := K) (n : 𝓞 K)

private lemma bEqOne {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : a * b = 1) : a = 1 :=
  le_antisymm ha (h ▸ mul_le_of_le_one_right' hb)

private lemma valuationIdentity_101 {p : ℕ} [Fact p.Prime] (h : vAdd u (6 * p : K) = 0) :
    u.valuation K p = 1 ∧ u.valuation K 1728 = 1 := by
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have valuationInProof_87 : u.valuation K (6 * p) = 1 :=
    valuationEqOne_54 u (mul_ne_zero (by norm_num) hp0) h
  have hValuationEqValuationLeOne_2 : u.valuation K 6 ≤ 1 := by exact_mod_cast valuationLeOne_3 u 6
  have hEquivEqBy : u.valuation K 2 ≤ 1 := by exact_mod_cast valuationLeOne_3 u 2
  have hValuationEqValuationLeOne : u.valuation K 3 ≤ 1 := by exact_mod_cast valuationLeOne_3 u 3
  rw [map_mul] at valuationInProof_87
  have h6Impl : u.valuation K 6 = 1 := bEqOne hValuationEqValuationLeOne_2 (valuationLeOne_3 u p) valuationInProof_87
  have h2 : u.valuation K 2 = 1 := by
    refine bEqOne hEquivEqBy hValuationEqValuationLeOne ?_
    rw [← map_mul]
    norm_num [h6Impl]
  refine ⟨bEqOne (valuationLeOne_3 u p) hValuationEqValuationLeOne_2 (by rw [mul_comm]; exact valuationInProof_87), ?_⟩
  have : (1728 : K) = 6 ^ 3 * 2 ^ 3 := by norm_num
  rw [this, map_mul, map_pow, map_pow, h6Impl, h2]
  simp

private lemma valuationEqOne_32 {j : K} (h1728 : u.valuation K 1728 = 1) (hj : 0 < vAdd u j) :
    u.valuation K (j - 1728) = 1 := by
  rw [Valuation.map_sub_eq_of_lt_right _ (by rw [h1728]; exact valuationLtOne_76 u hj),
    h1728]

private lemma valuationEqOne_112 {j : K} (h1728 : u.valuation K 1728 = 1)
    (hj : 0 < vAdd u (j - 1728)) : u.valuation K j = 1 := by
  have : j = (j - 1728) + 1728 := by ring
  rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [h1728]; exact valuationLtOne_76 u hj),
    h1728]

private lemma valuationEqOne_80 {x : K} {n : ℕ} (hn : n ≠ 0) (hx : x ^ n = 1) :
    u.valuation K x = 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [zero_pow hn] at hx
  have hvImpl : u.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  have hl : n • WithZero.log (u.valuation K x) = 0 := by
    rw [← WithZero.log_pow, ← map_pow, hx, map_one, WithZero.log_one]
  have hAlgebraMapNeZero : WithZero.log (u.valuation K x) = 0 := by
    simpa [hn] using hl
  rw [← WithZero.exp_log hvImpl, hAlgebraMapNeZero, WithZero.exp_zero]

private lemma valuationEqOne_94 {p : ℕ} (hp : p ≠ 0) {μ : K} (hμ : μ ^ p = 1) (hμ1 : μ ≠ 1)
    (hpu : u.valuation K p = 1) : u.valuation K (μ - 1) = 1 := by
  have hg : ∑ i ∈ Finset.range p, μ ^ i = 0 := by
    have := geom_sum_mul μ p
    rw [hμ, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hμ1)
  have hsum : (p : K) = ∑ i ∈ Finset.range p, (1 - μ ^ i) := by
    rw [Finset.sum_sub_distrib, hg]
    simp
  have hle1 : ∀ i, u.valuation K (∑ j ∈ Finset.range i, μ ^ j) ≤ 1 := fun i =>
    Valuation.map_sum_le _ fun j _ => by rw [map_pow, valuationEqOne_80 u hp hμ, one_pow]
  have htermImpl : ∀ i ∈ Finset.range p, u.valuation K (1 - μ ^ i) ≤ u.valuation K (μ - 1) := by
    intro i _
    have : 1 - μ ^ i = -((∑ j ∈ Finset.range i, μ ^ j) * (μ - 1)) := by
      rw [geom_sum_mul]; ring
    rw [this, Valuation.map_neg, map_mul]
    exact mul_le_of_le_one_left' (hle1 i)
  have hgeImpl : 1 ≤ u.valuation K (μ - 1) := by
    rw [← hpu, hsum]
    exact Valuation.map_sum_le _ htermImpl
  refine le_antisymm ?_ hgeImpl
  calc u.valuation K (μ - 1) ≤ max (u.valuation K μ) (u.valuation K 1) := Valuation.map_sub _ _ _
    _ = 1 := by rw [valuationEqOne_80 u hp hμ, map_one, max_self]

end hbcInProof_2


section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma weierstrassCurveAffine {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L) (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P).xRep 0 = σ (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

private lemma existsMatrixZMod {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    {ι : L →+* ℂ} {ζ : L} (P : NumberFieldMvPolynomialCondition F L W p ι ζ) (σ : L ≃ₐ[F] L) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), WeierstrassCurveAffineCondition P.e σ M := by
  set φ := WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L)
  have hmem : ∀ a, ∃ b, P.e b = φ (P.e a) := fun a => by
    refine P.hTMemRange _ ?_
    rw [← map_nsmul, ← map_nsmul]
    have : p • a = 0 := by
      ext i
      simp
    rw [this, map_zero, map_zero]
  choose g hg using hmem
  let G : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    { toFun := g
      map_zero' := P.injectiveInProof_7 (by rw [hg, map_zero, map_zero])
      map_add' := fun a b => P.injectiveInProof_7 (by rw [hg, map_add, map_add, map_add, hg, hg]) }
  refine ⟨LinearMap.toMatrix' (G.toZModLinearMap p), fun a => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact (hg a).symm

end Torsion

private lemma powEqJInv_2 {F : Type} [Field F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    (W.c₄ * W.c₆ / W.Δ) ^ 12 = jInv W ^ 4 * (jInv W - 1728) ^ 6 / W.Δ ^ 2 := by
  have h1 : jInv W - 1728 = W.c₆ ^ 2 / W.Δ := by
    rw [jInv, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
    linear_combination (-1 : F) * W.c_relation
  rw [h1, jInv]
  field_simp

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem isInertiaAtDistinct
    (withTopInProof_6 : PrimeZModCondition_2) (withTopInProof_5 : PrimeZModCondition) (extInProof_6 : PrimeZModCondition_4) (hBallMembership_2 : PrimeZModCondition_3)
    (withTopInProof_4 : SubringMulActionCondition) (hgateInProof : PrimeMatrixCondition_2) (withTopInProof_7 : CorollariesCondition) (hJImpl : PeriodPairCondition)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : NumberFieldMvPolynomialCondition F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : AsIdealComapCondition w v) (hValuationEqOne_2 : vAdd v (6 * p : F) = 0)
    (hvImpl : (0 < vAdd v (jInv W) ∧ ¬ (3 : ℤ) ∣ vAdd v (jInv W)) ∨
      (0 < vAdd v (jInv W - 1728) ∧ ¬ (2 : ℤ) ∣ vAdd v (jInv W - 1728))) :
    ∃ (σ : L ≃ₐ[F] L) (M : Matrix (Fin 2) (Fin 2) (ZMod p)), IsInertiaAtImpl w σ ∧
      WeierstrassCurveAffineCondition P.e σ M ∧ ∀ s : ZMod p, M ≠ s • 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hValuationIdentityIdentity_16 := (valuationIdentity_101 v hValuationEqOne_2).2
  have vAdd_7 : vAdd w (6 * p : L) = 0 := by
    have := vAddIdentity hwv (6 * p : F)
    rw [hValuationEqOne_2, mul_zero, map_mul, map_natCast, map_ofNat] at this
    exact this
  obtain ⟨hAevalEqPow, hValuationIdentity_135⟩ := valuationIdentity_101 w vAdd_7
  have hj0 : 0 ≤ vAdd v (jInv W) := by
    rcases hvImpl with ⟨h, -⟩ | ⟨h, -⟩
    · exact h.le
    · rw [vAddEqZero_4 v (valuationEqOne_112 v hValuationIdentityIdentity_16 h)]
  obtain ⟨a, -, ha⟩ := zModNeValuation withTopInProof_6 withTopInProof_5 extInProof_6 hBallMembership_2 withTopInProof_4 hgateInProof withTopInProof_7 hJImpl hΔ hp
    hζ P hwv hValuationEqOne_2 hj0
  obtain ⟨X, hX⟩ : ∃ X : (Fin 2 → ZMod p) → L,
      X = fun b => (P.e b).xRep 0 + algebraMap F L W.b₂ / 12 := ⟨_, rfl⟩
  obtain ⟨germInProof, hjL⟩ : ∃ germInProof : L, germInProof = algebraMap F L (jInv W) := ⟨_, rfl⟩
  have he0 : 0 < asIdealRamificationIdx (F := F) w := Ideal.ramificationIdx_pos _ _
  have hY : w.valuation L (X a ^ 12 / algebraMap F L W.Δ ^ 2) = 1 := by rw [hX]; exact ha
  have hY0Impl : X a ^ 12 / algebraMap F L W.Δ ^ 2 ≠ 0 := fun h => by
    rw [h, map_zero] at hY
    exact zero_ne_one hY
  set ξ := algebraMap F L (W.c₄ * W.c₆ / W.Δ) * X a with hξ
  have hpowImpl : ξ ^ 12 = germInProof ^ 4 * (germInProof - 1728) ^ 6 * (X a ^ 12 / algebraMap F L W.Δ ^ 2) := by
    rw [hξ, mul_pow, ← map_pow, powEqJInv_2 W hΔ, map_div₀, map_mul, map_pow, map_pow,
      map_pow, map_sub, map_ofNat, hjL]
    ring
  have h12 : germInProof ≠ 0 → germInProof - 1728 ≠ 0 →
      12 * vAdd w ξ = 4 * vAdd w germInProof + 6 * vAdd w (germInProof - 1728) := fun h0 h1 => by
    have := vAddIdentity_8 w ξ 12
    rw [hpowImpl, vAddIdentity_10 w (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1)) hY0Impl,
      vAddIdentity_10 w (pow_ne_zero _ h0) (pow_ne_zero _ h1), vAddIdentity_8, vAddIdentity_8,
      vAddEqZero_4 w hY] at this
    push_cast at this
    linarith
  have hPrimeNatAbs : ¬ (asIdealRamificationIdx (F := F) w : ℤ) ∣ vAdd w ξ := by
    rintro ⟨k, hk⟩
    have he : (asIdealRamificationIdx (F := F) w : ℤ) ≠ 0 := by exact_mod_cast he0.ne'
    rcases hvImpl with ⟨hpos, h3⟩ | ⟨hpos, h2⟩
    · have hValuationLeOne_2 : vAdd w germInProof = asIdealRamificationIdx (F := F) w * vAdd v (jInv W) := by
        rw [hjL]; exact vAddIdentity hwv _
      have hjposImpl : 0 < vAdd w germInProof := by rw [hValuationLeOne_2]; exact mul_pos (by exact_mod_cast he0) hpos
      have hj1 := valuationEqOne_32 w hValuationIdentity_135 hjposImpl
      have h0 : germInProof ≠ 0 := by
        rintro rfl
        simp [vAdd] at hjposImpl
      have h1 : germInProof - 1728 ≠ 0 := fun h => by
        rw [h, map_zero] at hj1
        exact zero_ne_one hj1
      have := h12 h0 h1
      rw [vAddEqZero_4 w hj1, hValuationLeOne_2, hk] at this
      refine h3 ⟨k, mul_left_cancel₀ he ?_⟩
      linarith
    · have hValuationLeOne_2 : vAdd w (germInProof - 1728) =
          asIdealRamificationIdx (F := F) w * vAdd v (jInv W - 1728) := by
        rw [← vAddIdentity hwv, map_sub, map_ofNat, hjL]
      have hjposImpl : 0 < vAdd w (germInProof - 1728) := by
        rw [hValuationLeOne_2]; exact mul_pos (by exact_mod_cast he0) hpos
      have hj1 := valuationEqOne_112 w hValuationIdentity_135 hjposImpl
      have h0 : germInProof ≠ 0 := fun h => by
        rw [h, map_zero] at hj1
        exact zero_ne_one hj1
      have h1 : germInProof - 1728 ≠ 0 := by
        intro h
        rw [h] at hjposImpl
        simp [vAdd] at hjposImpl
      have := h12 h0 h1
      rw [vAddEqZero_4 w hj1, hValuationLeOne_2, hk] at this
      refine h2 ⟨k, mul_left_cancel₀ he ?_⟩
      linarith
  obtain ⟨σ, hσ, homogeneousComponentMemMove⟩ := vAddIsInertiaAt hwv ξ hPrimeNatAbs
  obtain ⟨M, hM⟩ := existsMatrixZMod P σ
  refine ⟨σ, M, hσ, hM, fun s hs => ?_⟩
  have hζ1 : ζ ^ p = 1 := hζ.pow_eq_one
  have hZModEqBy : w.valuation L ζ = 1 := valuationEqOne_80 w hp0 hζ1
  have hInjectiveIdentity_11 : σ ζ = ζ := by
    by_contra hNeInProof
    have hValueNonneg_2 : ζ ≠ 0 := hζ.ne_zero hp0
    have hμ : (σ ζ * ζ⁻¹) ^ p = 1 := by
      rw [mul_pow, inv_pow, ← map_pow, hζ1, map_one, inv_one, mul_one]
    have hμ1 : σ ζ * ζ⁻¹ ≠ 1 := fun h => hNeInProof (by rwa [mul_inv_eq_one₀ hValueNonneg_2] at h)
    have hdiff : σ ζ - ζ = ζ * (σ ζ * ζ⁻¹ - 1) := by
      field_simp
    have hlt := hσ ζ hZModEqBy.le
    rw [hdiff, map_mul, hZModEqBy, one_mul, valuationEqOne_94 w hp0 hμ hμ1 hAevalEqPow] at hlt
    exact lt_irrefl _ hlt
  have hdetImpl : M.det = 1 := by
    have hc := P.cyclotomic σ M hM
    rw [hInjectiveIdentity_11] at hc
    have hvalImpl : M.det.val = 1 :=
      hζ.pow_inj (ZMod.val_lt _) (Fact.out : p.Prime).one_lt (by rw [pow_one]; exact hc.symm)
    rw [← ZMod.natCast_zmod_val M.det, hvalImpl, Nat.cast_one]
  rw [hs, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, sq] at hdetImpl
  have hMLtA : M.mulVec a = a ∨ M.mulVec a = -a := by
    rcases mul_self_eq_one_iff.1 hdetImpl with rfl | rfl
    · left
      simp [hs]
    · right
      funext i
      fin_cases i <;> simp [hs]
  apply homogeneousComponentMemMove
  have locInProof_67 : σ (X a) = X (M.mulVec a) := by
    rw [hX]
    simp only
    rw [map_add, map_div₀, AlgEquiv.commutes, map_ofNat, ← weierstrassCurveAffine σ, hM a]
  rw [hξ, map_mul, AlgEquiv.commutes, locInProof_67]
  rcases hMLtA with h | h
  · rw [h]
  · rw [h, hX]
    simp


end Corollaries
