module
public import P.EllipticGaloisImages.FrickeFunctions.IsInertiaAt
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition
public import P.EllipticGaloisImages.QExpansionPrinciple.IdealHasSumCondition
public import P.EllipticGaloisImages.QExpansionPrinciple.HeightOneSpectrumMembership
public import P.EllipticGaloisImages.FrickeFunctions.AlgebraMapEqVAdd
public import P.EllipticGaloisImages.FrickeFunctions.MulIdentity
public import P.EllipticGaloisImages.FrickeFunctions.DetFinTwoOfEmptyVal
public import P.EllipticGaloisImages.FrickeFunctions.IccBound

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem algebraMapJInv_2
    (withTopInProof_6 : PrimeZModCondition_2) (withTopInProof_5 : PrimeZModCondition) (evalInProof_32 : PrimeZModCondition_5) (extInProof_6 : PrimeZModCondition_4)
    (hBallMembership_2 : PrimeZModCondition_3) (withTopInProof_4 : SubringMulActionCondition) (hgateInProof : PrimeMatrixCondition_2) (withTopInProof_7 : CorollariesCondition)
    (hXMemO : AnalyticOrderAtOfComplexCondition) (hJImpl : PeriodPairCondition) (hVarsSubsetV : ValuationPolynomialCondition) (hQ1Impl : IdealHasSumCondition_2)
    (hAddLeS : IdealEquivCondition) (hQ2Impl : IdealHasSumCondition)
    {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (hValueNeZero_20 : W₂.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P₁ : NumberFieldMvPolynomialCondition F L W₁ p ι ζ)
    (P₂ : NumberFieldMvPolynomialCondition F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → subringInProof_6 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → subringInProof_6 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : RedAlgebraMapMapAlgebraMapOnFunData t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ht : t ≠ 0) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ) (kInProof : ρ ≠ 0)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : AsIdealComapCondition w v)
    (hValuationEqOne_2 : vAdd v (6 * p : F) = 0)
    (M : ℕ) (hM : M ^ 2 ≤ p) (h₁ : 0 < -vAdd v (jInv W₁) ∧ -vAdd v (jInv W₁) < M)
    (h₂ : 0 < -vAdd v (jInv W₂) ∧ -vAdd v (jInv W₂) < M)
    (hcompat : ∃ (σ : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)), IsInertiaAtImpl w σ ∧
      WeierstrassCurveAffineCondition P₁.e σ M₁ ∧ WeierstrassCurveAffineCondition P₂.e σ M₂ ∧ (∀ s : ZMod p, M₁ ≠ s • 1) ∧
      ZModTraceCondition ψ M₁ M₂) :
    NumberFieldMatrixCondition_2 p A N ρ (algebraMap F L (jInv W₁)) (algebraMap F L (jInv W₂)) w
      (asIdealRamificationIdx (F := F) w * corollariesInProof_26 p) := by
  obtain ⟨σ, M₁, M₂, hσ, hM₁, hM₂, hns, hc⟩ := hcompat
  have hpP : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpP.pos
  obtain ⟨n₁, hn₁⟩ := Int.eq_ofNat_of_zero_le h₁.1.le
  obtain ⟨n₂, hn₂⟩ := Int.eq_ofNat_of_zero_le h₂.1.le
  have hAddValuation : 0 < n₁ := by have := h₁.1; rw [hn₁] at this; exact_mod_cast this
  have hAddValuation_2 : 0 < n₂ := by have := h₂.1; rw [hn₂] at this; exact_mod_cast this
  have hAddValuation_3 : n₁ < M := by have := h₁.2; rw [hn₁] at this; exact_mod_cast this
  have hAddValuation_6 : n₂ < M := by have := h₂.2; rw [hn₂] at this; exact_mod_cast this
  have hPowEqLtOfLtOfLe_2 : n₁ ^ 2 < p := lt_of_lt_of_le (Nat.pow_lt_pow_left hAddValuation_3 two_ne_zero) hM
  have hPowEqLtOfLtOfLe_4 : n₂ ^ 2 < p := lt_of_lt_of_le (Nat.pow_lt_pow_left hAddValuation_6 two_ne_zero) hM
  have hMp : M ≤ p := le_trans (Nat.le_self_pow two_ne_zero M) hM
  have hAddValuation_5 : n₁ < p := by nlinarith
  have hAddValuation_4 : n₂ < p := by nlinarith
  have he : 0 < asIdealRamificationIdx (F := F) w := w.asIdeal.ramificationIdx_pos (𝓞 F)
  set e := asIdealRamificationIdx (F := F) w with measurableEquivPiFinSuccAbove
  obtain ⟨K, hK, hsum⟩ := iccBound_4 hp hAddValuation hAddValuation_2 hPowEqLtOfLtOfLe_2 hPowEqLtOfLtOfLe_4
  set Λ : ℝ := (vAdd w (n : L) : ℝ) + N * (e * corollariesInProof_26 p) with hΛ
  obtain ⟨Ω, _, _, ν, κ, x₁, x₂, g₁, g₂, ε₁, ε₂, r₁, r₂, D₁, hν, hκ, hx₁, hx₂, hg₁, hg₂, hε₁, hε₂,
    hMonoLeMaxLeft, hAddValuation_20, hr, hPowBound_73⟩ := algebraMapEqVAdd withTopInProof_6 withTopInProof_5 evalInProof_32 extInProof_6 hBallMembership_2 withTopInProof_4 hgateInProof withTopInProof_7 hXMemO hJImpl hVarsSubsetV hQ1Impl
      hAddLeS hQ2Impl hΔ₁ hValueNeZero_20 hp hζ P₁ P₂ hR ψ hψ ρ hρ hwv hValuationEqOne_2
      ⟨h₁.1, by rw [hn₁]; exact_mod_cast hAddValuation_5⟩ ⟨h₂.1, by rw [hn₂]; exact_mod_cast hAddValuation_4⟩
      σ M₁ M₂ hσ hM₁ hM₂ Λ
  set ψ' := g₂⁻¹ * ψ * g₁ with hψ'
  have hdet' : ψ'.det = t := by
    rw [hψ', Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, hg₁, hg₂, hψ]
    simp
  have hr₁ : r₁ ≠ 0 := by
    rintro rfl
    apply hns ε₁
    rw [hMonoLeMaxLeft]
    have h1 : !![(1 : ZMod p), 0; 0, 1] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [h1, mul_one, Matrix.mul_nonsing_inv _ (by rw [hg₁]; exact isUnit_one)]
  have hZModDistinct : ∀ k : ℕ, 0 < k → k < p → (k : ZMod p) ≠ 0 := by
    intro k hk hkp h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hk h) (not_le.2 hkp)
  have realInProof_42 : r₁ * (n₂ : ZMod p) = r₂ * n₁ := by
    rw [hn₁, hn₂] at hr
    simpa using hr
  obtain ⟨h10Impl, hshapeImpl⟩ := mulIdentity_341 (by omega) hg₁ hg₂ hε₁ hε₂ hMonoLeMaxLeft hAddValuation_20
    (hZModDistinct n₁ hAddValuation hAddValuation_5) (hZModDistinct n₂ hAddValuation_2 hAddValuation_4) realInProof_42 hr₁ (hψ ▸ ht) hc
  let f : ℕ → ℕ × ZMod p × ℕ := fun k => (k * n₂, ((k * n₂ : ℕ) : ZMod p) / ψ' 0 0 * ψ' 0 1, k * n₁)
  let s : Finset (ℕ × ZMod p × ℕ) := (Finset.Icc 1 K).image f
  have hf : Set.InjOn f (Finset.Icc 1 K : Set ℕ) := by
    intro k _ k' _ h
    exact Nat.eq_of_mul_eq_mul_right hAddValuation_2 (congrArg Prod.fst h)
  have naturalInProof_53 : ∀ z ∈ s, ZModDetCondition ψ' !![(z.1 : ℤ), (z.2.1.val : ℤ); 0, (z.2.2 : ℤ)] := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
    exact zMod_94 (hdet' ▸ ht) h10Impl hshapeImpl (Finset.mem_Icc.1 hk).1 hAddValuation hAddValuation_2
      (hK k hk).1 (hK k hk).2
  obtain ⟨hZeroGe_5, G, -, hcusp⟩ := hR.differentiableOnIdentity_2 ψ' s hdet' naturalInProof_53
  set l₁ : ℝ := e * n₁ / p with hl₁
  set l₂ : ℝ := e * n₂ / p with hl₂
  have hAddValuation_8 : 0 < l₁ := by positivity
  have hAddValuation_7 : 0 < l₂ := by positivity
  have hWithTopIdentity : ν x₁ = l₁ := by rw [hx₁, hn₁]; simp [hl₁]; rfl
  have hx₂' : ν x₂ = l₂ := by rw [hx₂, hn₂]; simp [hl₂]; rfl
  have hs : ∀ z ∈ s, (z.1 : ℝ) * l₁ = z.2.2 * l₂ := by
    intro z hz
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [f, hl₁, hl₂]
    push_cast
    ring
  obtain ⟨D₂, hPowBound_75⟩ := withTopLeRange ν κ hκ hAddValuation_8 hAddValuation_7 hWithTopIdentity hx₂' hZeroGe_5 G N s hs
  set D := max D₁ D₂
  set g : ℕ → ℕ → subringInProof_6 p := fun a b => MvPowerSeries.coeff
    (Finsupp.single 0 a + Finsupp.single 1 b) (G * ∏ z ∈ s, (MvPowerSeries.X 1 ^ z.2.2 -
      MvPowerSeries.C (hZeroGe_5 ^ z.2.1.val) * MvPowerSeries.X 0 ^ z.1) ^ N) with hg
  have htrunc : rangeInProof_11 κ (fun a b => ∑ i, ∑ i', m ψ' i i' * β i a * β i' b) x₁ x₂ D =
      (n : Ω) * rangeInProof_11 κ g x₁ x₂ D := by
    unfold rangeInProof_11
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h := hcusp (Finsupp.single 0 a + Finsupp.single 1 b)
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ite_true, one_ne_zero,
      zero_ne_one, ite_false, add_zero, zero_add] at h
    dsimp only [g]
    rw [h, map_mul, map_natCast]
    ring
  have hltImpl : (n : L) ≠ 0 := by exact_mod_cast hR.pos.2.ne'
  have isIntegralIntermediateField_3 : ν (algebraMap L Ω (n : L)) = ((vAdd w (n : L) : ℝ) : WithTop ℝ) := hν _ hltImpl
  have hT : (((vAdd w (n : L) : ℝ) + N * (e * corollariesInProof_26 p) : ℝ) : WithTop ℝ) ≤
      ν (rangeInProof_11 κ (fun a b => ∑ i, ∑ i', m ψ' i i' * β i a * β i' b) x₁ x₂ D) := by
    rw [htrunc, AddValuation.map_mul, ← map_natCast (algebraMap L Ω), isIntegralIntermediateField_3, WithTop.coe_add]
    refine add_le_add le_rfl (le_trans ?_ (hPowBound_75 D (le_max_right _ _)))
    refine WithTop.coe_le_coe.2 ?_
    have hsum' : ∑ z ∈ s, (z.1 : ℝ) * l₁ = e * ∑ k ∈ Finset.Icc 1 K, (k : ℝ) * n₂ * n₁ / p := by
      rw [Finset.sum_image hf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [f, hl₁]
      push_cast
      ring
    rw [hsum']
    have heImpl : (0 : ℝ) ≤ e := by positivity
    unfold corollariesInProof_26
    have := mul_le_mul_of_nonneg_left hsum heImpl
    have hN : (0 : ℝ) ≤ N := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hN]
  have hX := AddValuation.map_add ν
    (algebraMap L Ω ((n : L) * ρ) * x₁ ^ A * x₂ ^ A -
      rangeInProof_11 κ (fun a b => ∑ i, ∑ i', m ψ' i i' * β i a * β i' b) x₁ x₂ D)
    (rangeInProof_11 κ (fun a b => ∑ i, ∑ i', m ψ' i i' * β i a * β i' b) x₁ x₂ D)
  rw [sub_add_cancel] at hX
  have hWithTopIdentity_2 : ((Λ : ℝ) : WithTop ℝ) ≤ ν (algebraMap L Ω ((n : L) * ρ) * x₁ ^ A * x₂ ^ A) :=
    le_trans (le_min (hPowBound_73 D (le_max_left _ _)) hT) hX
  rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow,
    map_mul, AddValuation.map_mul, isIntegralIntermediateField_3, hν ρ kInProof, hWithTopIdentity, hx₂'] at hWithTopIdentity_2
  have key : Λ ≤ (vAdd w (n : L) : ℝ) + vAdd w ρ + A * l₁ + A * l₂ := by
    rw [← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_add, ← WithTop.coe_add,
      ← WithTop.coe_add, WithTop.coe_le_coe, nsmul_eq_mul, nsmul_eq_mul] at hWithTopIdentity_2
    exact hWithTopIdentity_2
  unfold NumberFieldMatrixCondition_2 minVAdd
  rw [vAddIdentity hwv, vAddIdentity hwv]
  have hv₁ : vAdd v (jInv W₁) = -(n₁ : ℤ) := by omega
  have hv₂ : vAdd v (jInv W₂) = -(n₂ : ℤ) := by omega
  rw [hv₁, hv₂]
  have hm₁ : min 0 (((e : ℤ) * -(n₁ : ℤ) : ℤ) : ℝ) = -(e * n₁ : ℝ) := by
    push_cast
    rw [min_eq_right (by nlinarith [he, hAddValuation])]
    ring
  have hm₂ : min 0 (((e : ℤ) * -(n₂ : ℤ) : ℤ) : ℝ) = -(e * n₂ : ℝ) := by
    push_cast
    rw [min_eq_right (by nlinarith [he, hAddValuation_2])]
    ring
  rw [hm₁, hm₂]
  rw [hΛ, hl₁, hl₂] at key
  have hA : (A : ℝ) / p * (-(e * n₁ : ℝ) + -(e * n₂)) = -(A * (e * n₁ / p) + A * (e * n₂ / p)) := by
    field_simp
    ring
  rw [hA]
  linarith

end Corollaries
