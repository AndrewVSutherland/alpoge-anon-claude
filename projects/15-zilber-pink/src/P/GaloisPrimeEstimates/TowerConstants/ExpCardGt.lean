module
public import P.GaloisPrimeEstimates.TowerConstants.TopLeMGe
public import P.GaloisPrimeEstimates.TowerConstants.MaxMinToNNReal
public import P.GaloisPrimeEstimates.TowerConstants.PrimesIsRatConditionMono
public import P.GaloisPrimeEstimates.TowerConstants.ConeLeRange
public import P.GaloisPrimeEstimates.ExponentialGrids.IcoLeExp
public import P.GaloisPrimeEstimates.BumpProfiles.ConeIdentity
public import P.GaloisPrimeEstimates.DepthMeasures.MatrixEqCard
public import P.GaloisPrimeEstimates.ExponentialGrids.AddIdentity
public import P.GaloisPrimeEstimates.ExponentialGrids.MeasurableIcoIndicator

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ZeroFreeHalfPlane.PiCongrLeftMGeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

def cardGt_3 (g : TendstoFinsetSumCondition) (L m : ℕ) (x : ℝ) : ℤ := ⌊Real.log (x / (g.expInProof_8 L / 2)) / ((m : ℝ) ^ 40)⁻¹⌋

def expCardGt (g : TendstoFinsetSumCondition) (L m : ℕ) (ℓ wd : ℝ) : ℝ → ℝ :=
  logInProof_12 (fun x => (measurableNNRealHbase (200 * ℓ) (maxMinToNNReal (1 / 20)) x : ℝ)) (1 / 20) ((m : ℝ) ^ 40)⁻¹
    (g.expInProof_8 L / 2) (cardGt_3 g L m (m * wd)) (cardGt_3 g L m ((m : ℝ) ^ 2 * wd))

theorem valueEqZero_160 (g : TendstoFinsetSumCondition) (L m : ℕ) (ℓ wd : ℝ) {μ : ℝ} (hμ : μ ≤ 0) :
    expCardGt g L m ℓ wd μ = 0 := by
  simp [expCardGt, logInProof_12, not_lt.mpr hμ]

theorem mGe_2 {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {B e : ℝ} (hq : q = q') (h : w.SrcCompatAevalIffTgtData ω S n a q B e) : w.SrcCompatAevalIffTgtData ω S n a q' B e := by
  subst hq
  exact h

theorem propextEqSymmApplyGt {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E)
    (e : Γ ≃ Δ) : IsUniformLocal fun o => e (E o) := by
  obtain ⟨⟨I, hI⟩, hp⟩ := hE
  refine ⟨⟨I, fun x y hxy => by simp only [hI hxy]⟩, fun c => ?_⟩
  have h1 : (fun o => e (E o) = c) = fun o => E o = e.symm c := by
    funext o; exact propext (e.eq_symm_apply).symm
  rw [h1, hp, Fintype.card_congr e]

theorem hXEquivGt {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S : ℝ} {n A : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] (hEquiv : σ ≃ Fin A × Fin A) {s : Nat.Primes → Fin A × Fin A → ℕ → ℝ → ℝ≥0}
    (hst : MeasurableConditionCardCondition ω S n s) {q : σ → ℕ} [∀ x, NeZero (q x)] {B e : ℝ}
    (h : w.SrcCompatAevalIffTgtData ω S n s (fun p => q (hEquiv.symm p)) B e) :
    w.SrcCompatAevalIffTgtData ω S n (fun P x => s P (hEquiv x)) q B e := by
  intro X hX
  have hX' : IsUniformLocal (fun o (p : Fin A × Fin A) => X (hEquiv.symm p) o) :=
    propextEqSymmApplyGt hX (Equiv.piCongrLeft' (fun x => ZMod (q x)) hEquiv)
  have h2 := (h (fun p => X (hEquiv.symm p)) hX').reindexImpl hst hEquiv.symm
  have hV : ((fun p => lieLeNorm (X (hEquiv.symm p))) ∘ hEquiv.symm.symm) = fun x => lieLeNorm (X x) := by
    funext x
    have key : ∀ y, y = x → lieLeNorm (X y) = lieLeNorm (X x) := by rintro y rfl; rfl
    exact key _ (hEquiv.symm_apply_apply x)
  have ha : (fun P => s P ∘ hEquiv.symm.symm) = fun P x => s P (hEquiv x) := by
    funext P x
    simp
  rw [hV, ha] at h2
  exact h2

theorem cardGtNonneg {κ : ℕ} {ω : TotalDegreeRegularCondition} {g : TendstoFinsetSumCondition} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd) :
    0 ≤ cardGt_3 g L m (m * wd) ∧ cardGt_3 g L m (m * wd) ≤ cardGt_3 g L m ((m : ℝ) ^ 2 * wd) ∧
      g.expInProof_8 L / 2 * Real.exp (((cardGt_3 g L m ((m : ℝ) ^ 2 * wd) : ℝ) +
        icc_2 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
  have hMulLeAdd : 0 < g.expInProof_8 L := by
    unfold TendstoFinsetSumCondition.expInProof_8 TendstoFinsetSumCondition.expInProof_11
    exact mul_pos g.hValuePos (Real.exp_pos _)
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hh₀ : 0 < ((m : ℝ) ^ 40)⁻¹ := inv_pos.mpr (by positivity)
  have hh₁ : ((m : ℝ) ^ 40)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have hpowImpl : (1 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2) := one_le_pow₀ hm
  have hWLeD : g.expInProof_8 L ≤ wd := by
    have := hR.hLe_7
    nlinarith
  have hWdPos : 0 < wd := lt_of_lt_of_le hMulLeAdd hWLeD
  have hInlIdentity_3 : wd ≤ (m : ℝ) * wd := le_mul_of_one_le_left hWdPos.le hm
  have hMLtA : (m : ℝ) * wd ≤ (m : ℝ) ^ 2 * wd := by
    have : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this hWdPos.le
  have hM2 : g.expInProof_8 L / 2 ≤ (m : ℝ) * wd := by linarith
  have hj2 : 0 < g.expInProof_8 L / 2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold cardGt_3
    refine Int.floor_nonneg.mpr (div_nonneg (Real.log_nonneg ?_) hh₀.le)
    rw [le_div_iff₀ hj2]
    linarith
  · unfold cardGt_3
    refine Int.floor_le_floor (div_le_div_of_nonneg_right ?_ hh₀.le)
    refine Real.log_le_log (div_pos (by linarith) hj2) ?_
    exact div_le_div_of_nonneg_right hMLtA hj2.le
  · set x := Real.log ((m : ℝ) ^ 2 * wd / (g.expInProof_8 L / 2)) with hx
    have ha0 : 0 < (m : ℝ) ^ 2 * wd / (g.expInProof_8 L / 2) := div_pos (by linarith) hj2
    have hfl : ((cardGt_3 g L m ((m : ℝ) ^ 2 * wd) : ℤ) : ℝ) ≤ x / ((m : ℝ) ^ 40)⁻¹ := by
      unfold cardGt_3
      exact Int.floor_le _
    have hρ : ((icc_2 (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℕ) : ℝ) < 1 / 20 / ((m : ℝ) ^ 40)⁻¹ + 1 := by
      unfold icc_2
      exact Nat.ceil_lt_add_one (div_nonneg (by norm_num) hh₀.le)
    have hsum : (((cardGt_3 g L m ((m : ℝ) ^ 2 * wd) : ℤ) : ℝ) +
        icc_2 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹ ≤ x + 1 := by
      have h1 : ((cardGt_3 g L m ((m : ℝ) ^ 2 * wd) : ℤ) : ℝ) * ((m : ℝ) ^ 40)⁻¹ ≤ x := by
        have := mul_le_mul_of_nonneg_right hfl hh₀.le
        rwa [div_mul_cancel₀ _ hh₀.ne'] at this
      have h2 : ((icc_2 (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℕ) : ℝ) * ((m : ℝ) ^ 40)⁻¹ ≤
          1 / 20 + ((m : ℝ) ^ 40)⁻¹ := by
        have := mul_le_mul_of_nonneg_right hρ.le hh₀.le
        rwa [add_mul, div_mul_cancel₀ _ hh₀.ne', one_mul] at this
      have hh₂ : ((m : ℝ) ^ 40)⁻¹ ≤ 1 / 2 := by
        have hm2Impl : (2 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
        have : (2 : ℝ) ≤ (m : ℝ) ^ 40 := le_trans hm2Impl (le_self_pow₀ hm (by norm_num))
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        linarith
      rw [add_mul]
      linarith
    have hexpImpl : Real.exp (x + 1) = (m : ℝ) ^ 2 * wd / (g.expInProof_8 L / 2) * Real.exp 1 := by
      rw [Real.exp_add, hx, Real.exp_log ha0]
    have he : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      linarith
    calc g.expInProof_8 L / 2 * Real.exp (((cardGt_3 g L m ((m : ℝ) ^ 2 * wd) : ℝ) +
          icc_2 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹)
        ≤ g.expInProof_8 L / 2 * Real.exp (x + 1) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) hj2.le
      _ = (m : ℝ) ^ 2 * wd * Real.exp 1 := by rw [hexpImpl]; field_simp
      _ ≤ 4 * ((m : ℝ) ^ 2 * wd) := by nlinarith

theorem measurableInProof_24 (g : TendstoFinsetSumCondition) (L m : ℕ) (ℓ wd : ℝ) :
    Measurable (expCardGt g L m ℓ wd) :=
  IndicatorUnionOfDisjointIocTheory.measurableInProof_3 _ _ _ _ _ _

theorem valueNonneg_206 (A α : ℕ) (x : ℝ) : 0 ≤ matrixEqCard A α x ∧ matrixEqCard A α x ≤ 1 := by
  unfold matrixEqCard
  exact ⟨le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩

theorem valueEqZero_98 (A α : ℕ) : matrixEqCard A α 0 = 0 := by
  unfold matrixEqCard
  have : (A : ℝ) * 0 - α ≤ 0 := by simp
  rw [max_eq_right this, min_eq_right zero_le_one]

theorem continuousInProof_9 (A α : ℕ) : Continuous (matrixEqCard A α) := by
  unfold matrixEqCard
  fun_prop

theorem valueNonneg_83 (g : TendstoFinsetSumCondition) (L m : ℕ) {ℓ : ℝ} (hℓ : 1 ≤ 200 * ℓ) (wd μ : ℝ) :
    0 ≤ expCardGt g L m ℓ wd μ := by
  have he := unfoldCeilPosGt (η := 1 / 20) (L := 200 * ℓ) (by norm_num) (by norm_num) hℓ
  unfold expCardGt logInProof_12
  split_ifs
  · exact IndicatorUnionOfDisjointIocTheory.valueNonneg_163 he (by norm_num) _ _ _
  · exact le_rfl

theorem measurableConditionGtToNNReal (g : TendstoFinsetSumCondition) (L m h : ℕ) (ℓ wd : ℝ) (α : ℕ) :
    MeasurableCondition 1 (digitsInProof fun μ => (matrixEqCard (2 ^ h) α (expCardGt g L m ℓ wd μ)).toNNReal) := by
  refine measurableCondition ?_ ⟨1, fun μ => ?_⟩
  · exact ((continuousInProof_9 _ _).measurable.comp (measurableInProof_24 g L m ℓ wd)).real_toNNReal
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (valueNonneg_206 _ _ _).1]
    exact (valueNonneg_206 _ _ _).2

theorem toNNRealLeOne_2 (g : TendstoFinsetSumCondition) (L m h : ℕ) (ℓ wd : ℝ) (α i : ℕ) (μ : ℝ) :
    ((digitsInProof (fun μ => (matrixEqCard (2 ^ h) α (expCardGt g L m ℓ wd μ)).toNNReal) i μ : ℝ≥0) : ℝ) ≤ 1 := by
  unfold digitsInProof
  split_ifs
  · rw [Real.coe_toNNReal _ (valueNonneg_206 _ _ _).1]
    exact (valueNonneg_206 _ _ _).2
  · simp

theorem iccMembership_9 (g : TendstoFinsetSumCondition) (L m : ℕ) {ℓ : ℝ} (wd : ℝ) (hm : 1 ≤ m) (hℓ : 1 ≤ 200 * ℓ) :
    ∃ lo hi : ℝ, 0 < lo ∧ ∀ μ, expCardGt g L m ℓ wd μ ≠ 0 → μ ∈ Set.Icc lo hi := by
  have he := unfoldCeilPosGt (η := 1 / 20) (L := 200 * ℓ) (by norm_num) (by norm_num) hℓ
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : ℝ, h₀ = ((m : ℝ) ^ 40)⁻¹ := ⟨_, rfl⟩
  have hh : 0 < h₀ := by rw [hh₀]; positivity
  obtain ⟨β', hβ'⟩ : ∃ β' : ℝ, β' = g.expInProof_8 L / 2 := ⟨_, rfl⟩
  have hβ : 0 < β' := by
    rw [hβ']; unfold TendstoFinsetSumCondition.expInProof_8 TendstoFinsetSumCondition.expInProof_11; have := g.hValuePos; positivity
  obtain ⟨j₁, hj₁⟩ : ∃ j₁ : ℤ, j₁ = cardGt_3 g L m (m * wd) := ⟨_, rfl⟩
  obtain ⟨j₂, hj₂⟩ : ∃ j₂ : ℤ, j₂ = cardGt_3 g L m ((m : ℝ) ^ 2 * wd) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, ρ = icc_2 (1 / 20) ((m : ℝ) ^ 40)⁻¹ := ⟨_, rfl⟩
  refine ⟨β' * Real.exp (((j₁ : ℝ) - ρ) * h₀), β' * Real.exp (((j₂ : ℝ) + ρ) * h₀),
    by positivity, fun μ hμ => ?_⟩
  unfold expCardGt logInProof_12 at hμ
  rw [← hh₀, ← hβ', ← hj₁, ← hj₂] at hμ
  split_ifs at hμ with hpos
  · obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.log (μ / β') / h₀ := ⟨_, rfl⟩
    rw [← hx] at hμ
    have ht : ¬ (⌊x⌋ < j₁ - ρ ∨ j₂ + ρ ≤ ⌊x⌋) := fun hc =>
      hμ (IndicatorUnionOfDisjointIocTheory.valueEqZero_207 he (by norm_num) (by norm_num) hh (by rw [hh₀, ← hρ]; exact hc))
    push Not at ht
    obtain ⟨h1, h2⟩ := ht
    have hx1 : (j₁ : ℝ) - ρ ≤ x := by
      have := Int.floor_le x
      have h1Impl : ((j₁ - ρ : ℤ) : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast h1
      push_cast at h1Impl
      linarith
    have hx2 : x ≤ (j₂ : ℝ) + ρ := by
      have := Int.lt_floor_add_one x
      have h2' : ((⌊x⌋ + 1 : ℤ) : ℝ) ≤ ((j₂ + ρ : ℤ) : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr h2
      push_cast at h2'
      linarith
    have hμβ : μ = β' * Real.exp (x * h₀) := by
      have differentiableOnEqExp : x * h₀ = Real.log (μ / β') := by rw [hx]; field_simp
      rw [differentiableOnEqExp, Real.exp_log (div_pos hpos hβ)]
      field_simp
    rw [hμβ]
    exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx1 hh.le)) hβ.le,
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx2 hh.le)) hβ.le⟩
  · exact absurd rfl hμ

theorem measurableIcoIndicator (g : TendstoFinsetSumCondition) (i₀ i₁ i : ℕ) : Measurable (g.icoIndicator i₀ i₁ i) := by
  unfold TendstoFinsetSumCondition.icoIndicator
  split_ifs
  · exact Finset.measurable_sum _ fun j _ =>
      measurable_const.indicator (by unfold TendstoFinsetSumCondition.tendstoGtElimDistinct; exact measurableSet_Ioc)
  · exact measurable_const

theorem icoIndicatorBound (g : TendstoFinsetSumCondition) (i₀ i₁ i : ℕ) (μ : ℝ) : ((g.icoIndicator i₀ i₁ i μ : ℝ≥0) : ℝ) ≤ i₁ := by
  unfold TendstoFinsetSumCondition.icoIndicator
  split_ifs
  · have hle : ∀ j ∈ Finset.Ico i₀ i₁, (g.tendstoGtElimDistinct j).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := fun j _ => by
      unfold Set.indicator
      split_ifs <;> simp
    have h1 := Finset.sum_le_card_nsmul _ _ _ hle
    have h2 : ((((Finset.Ico i₀ i₁).card • (1 : ℝ≥0)) : ℝ≥0) : ℝ) ≤ i₁ := by
      simp only [Nat.card_Ico, nsmul_eq_mul, mul_one, NNReal.coe_natCast]
      exact_mod_cast Nat.sub_le _ _
    exact (NNReal.coe_le_coe.mpr h1).trans h2
  · simp

theorem iEqIcc (g : TendstoFinsetSumCondition) (i₀ i₁ i : ℕ) (μ : ℝ) (h : g.icoIndicator i₀ i₁ i μ ≠ 0) :
    i = 0 ∧ μ ∈ Set.Icc g.β (g.β * Real.exp (i₁ * g.η)) := by
  unfold TendstoFinsetSumCondition.icoIndicator at h
  split_ifs at h with hi
  · refine ⟨hi, ?_⟩
    obtain ⟨j, hj, hLtSuccIffIdentity_4⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hmem := Set.mem_of_indicator_ne_zero hLtSuccIffIdentity_4
    unfold TendstoFinsetSumCondition.tendstoGtElimDistinct at hmem
    obtain ⟨h1, h2⟩ := hmem
    have hj' := Finset.mem_Ico.mp hj
    have hβ := g.hValuePos
    have hη := g.hValuePos_2
    constructor
    · have : g.β ≤ g.β * Real.exp (j * g.η) := by
        have : 1 ≤ Real.exp (j * g.η) := Real.one_le_exp (by positivity)
        nlinarith
      linarith
    · refine h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hβ.le)
      have : ((j : ℝ) + 1) ≤ i₁ := by exact_mod_cast hj'.2
      nlinarith
  · exact absurd rfl h

theorem coneLeIoi (p : ℕ) [Fact p.Prime] (g : TendstoFinsetSumCondition) (L m h : ℕ) {ℓ : ℝ} (wd : ℝ)
    (hm : 1 ≤ m) (hℓ : 1 ≤ 200 * ℓ) (α i₀ i₁ : ℕ) :
    Cone.finrankZMod p 1 (digitsInProof fun μ => (matrixEqCard (2 ^ h) α (expCardGt g L m ℓ wd μ)).toNNReal) (g.icoIndicator i₀ i₁) ≤
      ∫ μ in Set.Ioi (0 : ℝ), (matrixEqCard (2 ^ h) α (expCardGt g L m ℓ wd μ) - g.icoIndicator i₀ i₁ 0 μ) ^ 2 / μ := by
  obtain ⟨lo, hi, hlo, hsupp⟩ := iccMembership_9 g L m wd hm hℓ
  have hβ := g.hValuePos
  have hst := measurableConditionGtToNNReal g L m h ℓ wd α
  have key := coneLeRange p 1 (lo := min lo g.β) (hi := max hi (g.β * Real.exp (i₁ * g.η)))
    (C := 1 + i₁) (lt_min hlo hβ) hst.1 (fun i => measurableIcoIndicator g i₀ i₁ i)
    (fun i μ => ⟨(toNNRealLeOne_2 g L m h ℓ wd α i μ).trans (by have : (0 : ℝ) ≤ i₁ := (by positivity); linarith),
      (icoIndicatorBound g i₀ i₁ i μ).trans (by linarith)⟩) ?_
  · refine key.trans (le_of_eq ?_)
    rw [Finset.sum_range_one]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun μ _ => ?_
    simp only [digitsInProof, ite_true, Real.coe_toNNReal _ (valueNonneg_206 _ _ _).1]
  · intro i μ hNeInProof
    rcases hNeInProof with hNeInProof | hNeInProof
    · unfold digitsInProof at hNeInProof
      split_ifs at hNeInProof with hi0Impl
      · have hφ : expCardGt g L m ℓ wd μ ≠ 0 := by
          intro h0
          apply hNeInProof
          show (matrixEqCard (2 ^ h) α (expCardGt g L m ℓ wd μ)).toNNReal = 0
          rw [h0, valueEqZero_98]
          simp
        obtain ⟨h1, h2⟩ := hsupp μ hφ
        exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_left _ _)⟩
      · exact absurd rfl hNeInProof
    · obtain ⟨_, h1, h2⟩ := iEqIcc g i₀ i₁ i μ hNeInProof
      exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_right _ _)⟩

end ZeroFreeHalfPlane.PiCongrLeftMGeTheory
