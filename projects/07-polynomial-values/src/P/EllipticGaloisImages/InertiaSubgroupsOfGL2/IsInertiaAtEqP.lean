module
public import P.EllipticGaloisImages.FrickeFunctions.IsInertiaAt
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition
public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.VAddIsInertiaAt
public import P.EllipticGaloisImages.FrickeFunctions.VAddIdentity

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Order

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private theorem vAddIdentity_11 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    vAdd w (x * y) = vAdd w x + vAdd w y := by
  unfold vAdd
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private theorem vAddIdentity_31 (x : L) (k : ℤ) : vAdd w (x ^ k) = k * vAdd w x := by
  unfold vAdd
  rw [map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

private theorem vAddIdentity_4 (x : L) : vAdd w x⁻¹ = -vAdd w x := by
  simpa using vAddIdentity_31 w x (-1)

private theorem vAddIffValuation_3 {x : L} (hx : x ≠ 0) : 0 ≤ vAdd w x ↔ w.valuation L x ≤ 1 := by
  unfold vAdd
  rw [neg_nonneg, ← WithZero.exp_le_exp, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx),
    WithZero.exp_zero]

private theorem vAddIdentity_5 (s : Finset L) (hs : ∀ x ∈ s, x ≠ 0) :
    vAdd w (∏ x ∈ s, x) = ∑ x ∈ s, vAdd w x := by
  induction s using Finset.induction_on with
  | empty => simp [vAdd]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      vAddIdentity_11 w (hs a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun x hx => hs x (Finset.mem_insert_of_mem hx)),
      ih fun x hx => hs x (Finset.mem_insert_of_mem hx)]

end Order
section Inertia

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]

private theorem IsInertiaAtImpl.valuationBound_43 {w : HeightOneSpectrum (𝓞 L)} {σ : L ≃ₐ[F] L}
    (hσ : IsInertiaAtImpl w σ) {x : L} (hx : w.valuation L x ≤ 1) : w.valuation L (σ x) ≤ 1 := by
  have h : σ x = x + (σ x - x) := by ring
  rw [h]
  exact Valuation.map_add_le _ hx (hσ x hx).le

private theorem IsInertiaAtImpl.valuationLtOne_32 {w : HeightOneSpectrum (𝓞 L)} {σ : L ≃ₐ[F] L}
    (hσ : IsInertiaAtImpl w σ) {x : L} (hx : w.valuation L x < 1) : w.valuation L (σ x) < 1 := by
  have h : σ x = x + (σ x - x) := by ring
  rw [h]
  exact Valuation.map_add_lt _ hx (hσ x hx.le)

private theorem IsInertiaAtImpl.mul {w : HeightOneSpectrum (𝓞 L)} {σ τ : L ≃ₐ[F] L}
    (hσ : IsInertiaAtImpl w σ) (hτ : IsInertiaAtImpl w τ) : IsInertiaAtImpl w (σ * τ) := by
  intro x hx
  have h : (σ * τ) x - x = σ (τ x - x) + (σ x - x) := by
    rw [AlgEquiv.mul_apply, map_sub]
    ring
  rw [h]
  exact Valuation.map_add_lt _ (hσ.valuationLtOne_32 (hτ x hx)) (hσ x hx)

private theorem isInertiaAtEquiv (w : HeightOneSpectrum (𝓞 L)) : IsInertiaAtImpl w (1 : L ≃ₐ[F] L) :=
  fun x _ => by simp

private def subgroupInProof_40 [FiniteDimensional F L] (w : HeightOneSpectrum (𝓞 L)) : Subgroup (L ≃ₐ[F] L) where
  carrier := {σ | IsInertiaAtImpl w σ}
  one_mem' := isInertiaAtEquiv w
  mul_mem' hσ hτ := IsInertiaAtImpl.mul hσ hτ
  inv_mem' := by
    intro σ hσ
    have hpowImpl : ∀ n : ℕ, IsInertiaAtImpl w (σ ^ n) := by
      intro n
      induction n with
      | zero => exact isInertiaAtEquiv w
      | succ n ih => rw [pow_succ]; exact ih.mul hσ
    have h : σ ^ (orderOf σ - 1) = σ⁻¹ := by
      rw [← mul_eq_one_iff_eq_inv, ← pow_succ, Nat.sub_add_cancel (orderOf_pos σ),
        pow_orderOf_eq_one]
    show IsInertiaAtImpl w σ⁻¹
    rw [← h]
    exact hpowImpl _

private theorem vAddIdentity_26 {w : HeightOneSpectrum (𝓞 L)} {τ : L ≃ₐ[F] L}
    (hτ : ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (τ x) ≤ 1) {ϖ : L}
    (hϖ : vAdd w ϖ = 1) {x : L} (hx : x ≠ 0) : vAdd w (τ x) = vAdd w x * vAdd w (τ ϖ) := by
  have hValueNeZero_16 : ϖ ≠ 0 := by
    rintro rfl
    simp [vAdd] at hϖ
  have hk0Impl : ϖ ^ vAdd w x ≠ 0 := zpow_ne_zero _ hValueNeZero_16
  set u := x * (ϖ ^ vAdd w x)⁻¹ with starProjectionInProof
  have hu0 : u ≠ 0 := mul_ne_zero hx (inv_ne_zero hk0Impl)
  have hInertia : τ u ≠ 0 := by simpa using hu0
  have hu : vAdd w u = 0 := by
    rw [vAddIdentity_11 w hx (inv_ne_zero hk0Impl), vAddIdentity_4, vAddIdentity_31, hϖ]
    ring
  have hSupportedEqBy : vAdd w (τ u) = 0 := by
    have h1 : 0 ≤ vAdd w (τ u) :=
      (vAddIffValuation_3 w hInertia).2 (hτ u ((vAddIffValuation_3 w hu0).1 hu.ge))
    have hu' : vAdd w u⁻¹ = 0 := by rw [vAddIdentity_4, hu, neg_zero]
    have h2 : 0 ≤ vAdd w (τ u⁻¹) :=
      (vAddIffValuation_3 w (by simpa using hu0)).2
        (hτ _ ((vAddIffValuation_3 w (inv_ne_zero hu0)).1 hu'.ge))
    rw [map_inv₀, vAddIdentity_4] at h2
    omega
  have hx' : x = u * ϖ ^ vAdd w x := by
    rw [starProjectionInProof, mul_assoc, inv_mul_cancel₀ hk0Impl, mul_one]
  conv_lhs => rw [hx']
  rw [map_mul, map_zpow₀, vAddIdentity_11 w hInertia (zpow_ne_zero _ (by simpa using hValueNeZero_16)), hSupportedEqBy,
    vAddIdentity_31]
  ring

private theorem vAddIdentity_23 [FiniteDimensional F L] {w : HeightOneSpectrum (𝓞 L)} {σ : L ≃ₐ[F] L}
    (hσ : σ ∈ subgroupInProof_40 w) (x : L) : vAdd w (σ x) = vAdd w x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨ϖ, hValuationEqWithZero_2⟩ := w.valuation_exists_uniformizer L
  have hϖ : vAdd w ϖ = 1 := by simp [vAdd, hValuationEqWithZero_2]
  have hValueNeZero_16 : ϖ ≠ 0 := by
    rintro rfl
    simp [vAdd] at hϖ
  have hσ' : IsInertiaAtImpl w σ⁻¹ := (subgroupInProof_40 w).inv_mem hσ
  have hc : vAdd w (σ ϖ) * vAdd w (σ⁻¹ ϖ) = 1 := by
    have h := vAddIdentity_26 (τ := σ⁻¹) (fun y hy => hσ'.valuationBound_43 hy) hϖ
      (x := σ ϖ) (by simpa using hValueNeZero_16)
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply, hϖ] at h
    exact h.symm
  have hc0 : 0 ≤ vAdd w (σ ϖ) :=
    (vAddIffValuation_3 w (by simpa using hValueNeZero_16)).2
      ((show IsInertiaAtImpl w σ from hσ).valuationBound_43 ((vAddIffValuation_3 w hValueNeZero_16).1 (by omega)))
  have hc1 : vAdd w (σ ϖ) = 1 := Int.eq_one_of_mul_eq_one_right hc0 hc
  rw [vAddIdentity_26 (fun y hy => (show IsInertiaAtImpl w σ from hσ).valuationBound_43 hy) hϖ hx, hc1,
    mul_one]

end Inertia
section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L] {W : WeierstrassCurve F} {p : ℕ}

private theorem WeierstrassCurveAffineCondition.mIdentity_29
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} (he : Function.Injective e)
    {σ : L ≃ₐ[F] L} {M M' : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : WeierstrassCurveAffineCondition e σ M)
    (h' : WeierstrassCurveAffineCondition e σ M') : M = M' := by
  have hvImpl : ∀ v, M.mulVec v = M'.mulVec v := fun v => he ((h v).symm.trans (h' v))
  ext i j
  simpa [Matrix.mulVec_single_one] using congrFun (hvImpl (Pi.single j 1)) i

private theorem matrixOneMulVec (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) :
    WeierstrassCurveAffineCondition e (1 : L ≃ₐ[F] L) 1 := by
  intro v
  rw [Matrix.one_mulVec]
  generalize e v = P
  cases P <;> rfl

private theorem WeierstrassCurveAffineCondition.mul {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point}
    {σ τ : L ≃ₐ[F] L} {M N : Matrix (Fin 2) (Fin 2) (ZMod p)} (hσ : WeierstrassCurveAffineCondition e σ M)
    (hτ : WeierstrassCurveAffineCondition e τ N) : WeierstrassCurveAffineCondition e (σ * τ) (M * N) := by
  intro v
  have hc : ((σ * τ : L ≃ₐ[F] L) : L →ₐ[F] L) = (σ : L →ₐ[F] L).comp (τ : L →ₐ[F] L) :=
    AlgHom.ext fun _ => rfl
  rw [hc, ← WeierstrassCurve.Affine.Point.map_map, hτ v, hσ, Matrix.mulVec_mulVec]

private theorem existsMatrixZMod [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} (he : Function.Injective e)
    (heImpl : ∀ T, p • T = 0 → T ∈ e.range) (σ : L ≃ₐ[F] L) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), WeierstrassCurveAffineCondition e σ M := by
  set φ := WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L)
  have hmem : ∀ v, φ (e v) ∈ e.range := by
    intro v
    refine heImpl _ ?_
    have hvImpl : p • v = 0 := by
      ext i
      simp
    rw [← map_nsmul, ← map_nsmul, hvImpl, map_zero, map_zero]
  choose g hg using hmem
  have haddImpl : ∀ a b, g (a + b) = g a + g b := by
    intro a b
    apply he
    rw [hg, map_add, map_add, map_add, hg, hg]
  let f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    { toFun := g
      map_zero' := he (by rw [hg, map_zero, map_zero])
      map_add' := haddImpl }
  refine ⟨LinearMap.toMatrix' (f.toZModLinearMap p), fun v => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact (hg v).symm

private noncomputable def matrixZMod_32 [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} (he : Function.Injective e)
    (heImpl : ∀ T, p • T = 0 → T ∈ e.range) : (L ≃ₐ[F] L) →* (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun σ => (existsMatrixZMod he heImpl σ).choose
      map_one' := (existsMatrixZMod he heImpl 1).choose_spec.mIdentity_29 he
        (matrixOneMulVec e)
      map_mul' := fun σ τ => (existsMatrixZMod he heImpl (σ * τ)).choose_spec.mIdentity_29 he
        ((existsMatrixZMod he heImpl σ).choose_spec.mul
          (existsMatrixZMod he heImpl τ).choose_spec) }

private theorem matrixZModHe [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} (he : Function.Injective e)
    (heImpl : ∀ T, p • T = 0 → T ∈ e.range) (σ : L ≃ₐ[F] L) :
    WeierstrassCurveAffineCondition e σ (matrixZMod_32 he heImpl σ : Matrix (Fin 2) (Fin 2) (ZMod p)) :=
  (existsMatrixZMod he heImpl σ).choose_spec

end Torsion
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem isInertiaAtEqP
    (withTopInProof_6 : PrimeZModCondition_2) (withTopInProof_5 : PrimeZModCondition) (evalInProof_32 : PrimeZModCondition_5) (extInProof_6 : PrimeZModCondition_4)
    (hBallMembership_2 : PrimeZModCondition_3) (withTopInProof_4 : SubringMulActionCondition) (hgateInProof : PrimeMatrixCondition_2) (withTopInProof_7 : CorollariesCondition)
    (hXMemO : AnalyticOrderAtOfComplexCondition) (hJImpl : PeriodPairCondition) (withTopInProof_8 : PrimeZModCondition_7) (hVarsSubsetV : ValuationPolynomialCondition)
    (hQ1Impl : IdealHasSumCondition_2) (hAddLeS : IdealEquivCondition) (hQ2Impl : IdealHasSumCondition)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : NumberFieldMvPolynomialCondition F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : AsIdealComapCondition w v) (hValuationEqOne_2 : vAdd v (6 * p : F) = 0)
    (hvImpl : 0 < -vAdd v (jInv W) ∧ -vAdd v (jInv W) < p) :
    ∃ (σ : L ≃ₐ[F] L) (M : Matrix (Fin 2) (Fin 2) (ZMod p)), IsInertiaAtImpl w σ ∧
      WeierstrassCurveAffineCondition P.e σ M ∧ orderOf M = p := by
  obtain ⟨y, hy0, hSubmoduleMatrixEqFix, m, hm, hymImpl⟩ := vAddIdentity_16 withTopInProof_6 withTopInProof_5 evalInProof_32 extInProof_6 hBallMembership_2
    withTopInProof_4 hgateInProof withTopInProof_7 hXMemO hJImpl withTopInProof_8 hVarsSubsetV hQ1Impl hAddLeS hQ2Impl hΔ hp hζ P hwv hValuationEqOne_2 hvImpl
  by_contra hNeInProof
  set I := subgroupInProof_40 (F := F) w with hI
  set ρ := (matrixZMod_32 P.injectiveInProof_7 P.hTMemRange).comp I.subtype with hρ
  have hcard : ¬ p ∣ Nat.card ρ.range := by
    intro hd
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hd
    obtain ⟨σ, hσ⟩ := g.2
    have hordImpl : orderOf ((ρ σ : (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ) :
        Matrix (Fin 2) (Fin 2) (ZMod p)) = p := by
      rw [orderOf_units, hσ, Subgroup.orderOf_coe, hg]
    exact hNeInProof ⟨σ, _, σ.2, matrixZModHe P.injectiveInProof_7 P.hTMemRange (σ : L ≃ₐ[F] L),
      hordImpl⟩
  have hkerImpl : ρ.ker ≤ MulAction.stabilizer I y := by
    intro σ hσ
    rw [MulAction.mem_stabilizer_iff]
    have h1 : (matrixZMod_32 P.injectiveInProof_7 P.hTMemRange (σ : L ≃ₐ[F] L) :
        Matrix (Fin 2) (Fin 2) (ZMod p)) = 1 := by
      rw [MonoidHom.mem_ker] at hσ
      exact congrArg Units.val hσ
    have h2 := matrixZModHe P.injectiveInProof_7 P.hTMemRange (σ : L ≃ₐ[F] L)
    rw [h1] at h2
    exact hSubmoduleMatrixEqFix _ h2
  have hk : ¬ p ∣ (MulAction.orbit I y).ncard := by
    rw [← MulAction.index_stabilizer]
    exact fun h => hcard ((Subgroup.index_ker ρ) ▸ h.trans (Subgroup.index_dvd_of_le hkerImpl))
  have hfin : (MulAction.orbit I y).Finite := Set.finite_range fun g : I => g • y
  set s := hfin.toFinset with hs_defImpl
  have hmem : ∀ x, x ∈ s ↔ ∃ g : I, (g : L ≃ₐ[F] L) y = x := by
    intro x
    rw [Set.Finite.mem_toFinset, MulAction.mem_orbit_iff]
    rfl
  have hs : ∀ x ∈ s, x ≠ 0 ∧ vAdd w x = vAdd w y := by
    intro x hx
    obtain ⟨g, rfl⟩ := (hmem x).1 hx
    exact ⟨by simpa using hy0, vAddIdentity_23 g.2 y⟩
  have hVAddEqCard : vAdd w (∏ x ∈ s, x) = s.card * vAdd w y := by
    rw [vAddIdentity_5 w s fun x hx => (hs x hx).1, Finset.sum_congr rfl fun x hx => (hs x hx).2,
      Finset.sum_const, nsmul_eq_mul]
  have hfix : ∀ σ ∈ I, σ (∏ x ∈ s, x) = ∏ x ∈ s, x := by
    intro σ hσ
    rw [map_prod]
    refine Finset.prod_nbij' (fun x => σ x) (fun x => σ.symm x) ?_ ?_ ?_ ?_ fun _ _ => rfl
    · intro x hx
      obtain ⟨g, rfl⟩ := (hmem x).1 hx
      exact (hmem _).2 ⟨⟨σ, hσ⟩ * g, rfl⟩
    · intro x hx
      obtain ⟨g, rfl⟩ := (hmem x).1 hx
      exact (hmem _).2 ⟨⟨σ, hσ⟩⁻¹ * g, rfl⟩
    · intro x _
      simp
    · intro x _
      simp
  have hN : 0 < asIdealRamificationIdx (F := F) w := w.asIdeal.ramificationIdx_pos (𝓞 F)
  have hPrimeNatAbs : ¬ (asIdealRamificationIdx (F := F) w : ℤ) ∣ vAdd w (∏ x ∈ s, x) := by
    rw [hVAddEqCard]
    rintro ⟨t, ht⟩
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
    have h1 : (asIdealRamificationIdx (F := F) w : ℤ) * (s.card * m) =
        asIdealRamificationIdx (F := F) w * (p * t) := by
      linear_combination (-(s.card : ℤ)) * hymImpl + (p : ℤ) * ht
    have h2 := mul_left_cancel₀ (by exact_mod_cast hN.ne') h1
    rcases hpz.dvd_or_dvd ⟨t, h2⟩ with h3 | h3
    · rw [← Set.ncard_eq_toFinset_card _ hfin] at h3
      exact hk (Int.natCast_dvd_natCast.mp h3)
    · exact hm h3
  obtain ⟨σ, hσ, hAlgebraMapIdentity_11⟩ := vAddIsInertiaAt hwv _ hPrimeNatAbs
  exact hAlgebraMapIdentity_11 (hfix σ hσ)

end Corollaries
