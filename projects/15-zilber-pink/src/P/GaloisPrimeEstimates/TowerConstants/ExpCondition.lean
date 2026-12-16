module
public import P.GaloisPrimeEstimates.TowerConstants.ExpBound4
public import P.GaloisPrimeEstimates.ExponentialGrids.HhOneSubInvLeLogOfPos
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.TowerConstants.MaxMinToNNReal
public import P.GaloisPrimeEstimates.ScaleParameters.SpanUnivSqrt
public import P.GaloisPrimeEstimates.TowerConstants.ToFunElim2
public import P.GaloisPrimeEstimates.ScaleParameters.DistHS
public import P.GaloisPrimeEstimates.TowerConstants.SqrtBound2
public import P.GaloisPrimeEstimates.TowerConstants.ExpCardGt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane

abbrev ioiInProof_2 (L η : ℝ) : ℝ → ℝ := fun x => (measurableNNRealHbase L (maxMinToNNReal η) x : ℝ)

def logExp_2 (g : TendstoFinsetSumCondition) (L m : ℕ) (x : ℝ) : ℤ := ⌊Real.log (x / (g.expInProof_8 L / 2)) / ((m : ℝ) ^ 40)⁻¹⌋

def logExp_3 (g : TendstoFinsetSumCondition) (L m : ℕ) (ℓ : ℝ) (j₁ j₂ : ℤ) : ℝ → ℝ :=
  logInProof_12 (ioiInProof_2 (200 * ℓ) (1 / 20)) (1 / 20) ((m : ℝ) ^ 40)⁻¹ (g.expInProof_8 L / 2) j₁ j₂

def logExp (g : TendstoFinsetSumCondition) (L m : ℕ) (ℓ wd : ℝ) : ℝ → ℝ :=
  logExp_3 g L m ℓ 0 (logExp_2 g L m (m * wd))

def logExp_4 (g : TendstoFinsetSumCondition) (L m : ℕ) (ℓ wd : ℝ) : ℝ → ℝ :=
  logExp_3 g L m ℓ (logExp_2 g L m (m * wd)) (logExp_2 g L m ((m : ℝ) ^ 2 * wd))

def ExpCondition_4 (g : TendstoFinsetSumCondition) (L m h : ℕ) (ℓ wd : ℝ) (iA tA : ℕ → ℕ) : Prop :=
  (∀ α < 2 ^ h, iA α ≤ tA α ∧ tA α ≤ g.K ∧
    0.8 * ((m : ℝ) * wd) ≤ g.β * Real.exp (iA α * g.η) ∧
    g.β * Real.exp (iA α * g.η) ≤ 1.3 * ((m : ℝ) * wd) * Real.exp g.η ∧
    0.8 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (tA α * g.η) ∧
    g.β * Real.exp (tA α * g.η) ≤ 1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) ∧
  ∑ α ∈ Finset.range (2 ^ h), ∫ μ in Set.Ioi (0 : ℝ),
      (matrixEqCard (2 ^ h) α (logExp_4 g L m ℓ wd μ) - g.icoIndicator (iA α) (tA α) 0 μ) ^ 2 / μ ≤
    2 + 4 * ((2 ^ h : ℕ) : ℝ) * g.η ∧
  ((2 ^ h : ℕ) : ℝ) * ∫ μ in Set.Ioi (0 : ℝ), logExp_4 g L m ℓ wd μ ≤
    ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (tA α * g.η) + 2 * ((m : ℝ) ^ 2 * wd) ∧
  ∑ α ∈ Finset.range (2 ^ h), ∫ μ in Set.Ioi (g.expInProof_8 L),
      (matrixEqCard (2 ^ h) (2 ^ h - 1 - α) (logExp g L m ℓ wd μ) -
        if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ ≤
    2 + 2 * ((2 ^ h : ℕ) : ℝ) * g.η ∧
  ∀ μ, μ ≤ g.expInProof_8 L / 3 → logExp g L m ℓ wd μ = 0

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open ZeroFreeHalfPlane.PiCongrLeftMGeTheory

theorem existsNeZeroLogCondition (hP : NeZeroAlgebraMapCondition) : ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : PairMemDomUpperData) (ω : TotalDegreeRegularCondition) (g : TendstoFinsetSumCondition) (L m h k Y : ℕ) (ℓ S G wd : ℝ) (sc : UltrafilterTendstoAtTopRepData) (iA tA : ℕ → ℕ)
      {σ : Type} [Fintype σ] [DecidableEq σ] (hEquiv : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) (q : σ → ℕ)
      [∀ x, NeZero (q x)],
      MGeLogTopLeData κ ω g L m h k Y ℓ S G wd → ExpCondition_4 g L m h ℓ wd iA tA →
      sc.ω = ω → sc.n = 1 → sc.lo = Y → sc.Y ≤ 4 * Y → S ^ 3 ≤ sc.T → sc.τ ≤ rankLeMinpoly S → sc.e ≤ ((m : ℝ) ^ 30)⁻¹ →
      (∀ x, LogCondition κ ω m ℓ S wd 1 (q x)) → (∀ x, Real.exp ((200 * ℓ) ^ (κ + 3)) ≤ q x) →
      (∀ x x', (hEquiv x).2 = (hEquiv x').2 → q x = q x') →
      ∀ J : ∀ x, w.AtTopMeasureCondition sc (q x) (g.icoIndicator (iA (hEquiv x).1) (tA (hEquiv x).1)),
        w.GenusTailGtCondition J (S ^ 3)
          (∑ x, g.β * Real.exp (tA (hEquiv x).1 * g.η) * Real.log (q x) +
            Fintype.card σ * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ (κ + 3))
          ((m : ℝ) ^ 2)⁻¹ := by
  obtain ⟨infinitePlaceInProof, hInfinitePlaceNonneg, hArtinLSeriesIdentity_3⟩ := expBound_11 hP
  refine ⟨max infinitePlaceInProof 31, le_max_of_le_right (by norm_num), ?_⟩
  intro w ω g L m h k Y ℓ S G wd sc iA tA σ _ _ hEquiv q _ hR hE hω hn hlo hY hT hτ he containsSpecialLinearLog hq hNatDegreeStrictBound J
  subst hω
  have hκ : 31 ≤ max infinitePlaceInProof 31 := le_max_right _ _
  have hInfinitePlaceEqLeMaxLeft : infinitePlaceInProof ≤ max infinitePlaceInProof 31 := le_max_left _ _
  have hR₀ := hR.mono hInfinitePlaceNonneg hInfinitePlaceEqLeMaxLeft
  obtain ⟨hS1, hw1, hm1, hLogEqLeTrans, hASImpl, cardInProof_134, hMulIdentity_25, hN, hB2, hbig⟩ := subalgebraLeCard hR hκ
  obtain ⟨hj₁, hj₁₂, htop⟩ := cardGtNonneg hR
  have hA0Impl : 0 < 2 ^ h := by positivity
  have hasCompactSupportInProof_5 : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by push_cast; ring
  let a₀ : Fin (2 ^ h) := ⟨0, hA0Impl⟩
  have hqa : ∀ (a α : Fin (2 ^ h)), q (hEquiv.symm (α, a)) = q (hEquiv.symm (a₀, a)) := fun a α =>
    hNatDegreeStrictBound _ _ (by simp)
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ μ, logExp_4 g L m ℓ wd μ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = g.expInProof_8 L / 2 * Real.exp (((logExp_2 g L m ((m : ℝ) ^ 2 * wd) : ℝ) +
      icc_2 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) := ⟨_, rfl⟩
  have hlev : ∀ a : Fin (2 ^ h), w.SrcCompatAevalIffTgtData sc.ω S 1
      (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) =>
        digitsInProof fun μ => (matrixEqCard (2 ^ h) α (logExp_4 g L m ℓ wd μ)).toNNReal)
      (fun α => q (hEquiv.symm (α, a)))
      ((2 : ℝ) ^ h * (Real.log (q (hEquiv.symm (a₀, a))) * I + t * (200 * ℓ) ^ infinitePlaceInProof))
      ((m : ℝ) ^ 30)⁻¹ := by
    intro a
    have hb : LogCondition infinitePlaceInProof sc.ω m ℓ S wd 1 (q (hEquiv.symm (a₀, a))) :=
      logCondition hS1 hw1 hm1 hInfinitePlaceEqLeMaxLeft (containsSpecialLinearLog _)
    have := hArtinLSeriesIdentity_3 w sc.ω g L m h k Y (q (hEquiv.symm (a₀, a))) ℓ S G wd _ _ hR₀ hb hj₁ hj₁₂ htop
    rw [hI, ht]
    exact mGe_2 (funext fun α => (hqa a α).symm) this
  have hConstantCoeffEqZero : ∀ μ, 0 ≤ logExp_4 g L m ℓ wd μ := valueNonneg_83 g L m hLogEqLeTrans wd
  have hI0 : 0 ≤ I := by rw [hI]; exact integral_nonneg hConstantCoeffEqZero
  have hAI : ((2 ^ h : ℕ) : ℝ) * I ≤
      ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (tA α * g.η) + 2 * ((m : ℝ) ^ 2 * wd) := by
    rw [hI, ← setIntegral_eq_integral_of_forall_compl_eq_zero (f := logExp_4 g L m ℓ wd) (s := Set.Ioi (0 : ℝ))
      (fun μ hμ => valueEqZero_160 g L m ℓ wd (not_lt.mp hμ))]
    exact hE.2.2.1
  have hU0Impl : 0 ≤ ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (tA α * g.η) :=
    Finset.sum_nonneg fun α _ => mul_nonneg g.hValuePos.le (Real.exp_pos _).le
  have hU : ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (tA α * g.η) ≤
      ((2 ^ h : ℕ) : ℝ) * (1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) := by
    calc ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (tA α * g.η)
        ≤ ∑ _α ∈ Finset.range (2 ^ h), 1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η :=
          Finset.sum_le_sum fun α hα => ((hE.1 α (Finset.mem_range.mp hα)).2.2.2.2.2)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  obtain ⟨hMatrixNonneg_2, hToNNReal_15⟩ := infinitePlaceNonneg hR hκ hInfinitePlaceEqLeMaxLeft hU0Impl hU
  have hC0Impl : 0 ≤ (200 * ℓ) ^ infinitePlaceInProof := by positivity
  have hLogBound_72 : ∀ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (hEquiv.symm (a₀, a))) * I + t * (200 * ℓ) ^ infinitePlaceInProof) ≤
      (m : ℝ) * ℓ ^ 2 * (∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (tA α * g.η) + 2 * ((m : ℝ) ^ 2 * wd)) +
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ infinitePlaceInProof := by
    intro a
    obtain ⟨hl, hAlgebraMapNeZero, -, -⟩ := hbig _ (containsSpecialLinearLog (hEquiv.symm (a₀, a)))
    have h1 : Real.log (q (hEquiv.symm (a₀, a))) * (((2 ^ h : ℕ) : ℝ) * I) ≤
        (m : ℝ) * ℓ ^ 2 * (∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (tA α * g.η) + 2 * ((m : ℝ) ^ 2 * wd)) :=
      mul_le_mul hl hAI (by positivity) (hAlgebraMapNeZero.trans hl)
    have h2 : ((2 ^ h : ℕ) : ℝ) * (t * (200 * ℓ) ^ infinitePlaceInProof) ≤
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ infinitePlaceInProof := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ht ▸ htop) hC0Impl) (by positivity)
    rw [← hasCompactSupportInProof_5]
    nlinarith [h1, h2]
  have hMeasurableConditionIdentity_2 : ∀ (α : ℕ), MeasurableCondition 1 (digitsInProof fun μ => (matrixEqCard (2 ^ h) α (logExp_4 g L m ℓ wd μ)).toNNReal) :=
    fun α => measurableConditionGtToNNReal g L m h ℓ wd α
  have hToNNReal_9 : ∀ (α i : ℕ) (μ : ℝ),
      ((digitsInProof (fun μ => (matrixEqCard (2 ^ h) α (logExp_4 g L m ℓ wd μ)).toNNReal) i μ : ℝ≥0) : ℝ) ≤ 1 :=
    fun α i μ => toNNRealLeOne_2 g L m h ℓ wd α i μ
  have elimSym_2 : MatrixPosCardBitsData sc.ω S 1 fun x : Fin (2 ^ h) × Fin (2 ^ h) => q (hEquiv.symm (x.1, x.2)) := fun x =>
    ⟨(hbig _ (containsSpecialLinearLog _)).2.2.1, (hbig _ (containsSpecialLinearLog _)).2.2.2⟩
  have hOneLePow : ∀ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (hEquiv.symm (a₀, a))) * I + t * (200 * ℓ) ^ infinitePlaceInProof) ≤ G :=
    fun a => (hLogBound_72 a).trans (le_trans (le_mul_of_one_le_left hMatrixNonneg_2 (by exact_mod_cast Nat.one_le_two_pow)) hToNNReal_15)
  have hBs : ∑ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (hEquiv.symm (a₀, a))) * I + t * (200 * ℓ) ^ infinitePlaceInProof) ≤ G := by
    refine le_trans ?_ hToNNReal_15
    calc _ ≤ ∑ _a : Fin (2 ^ h), ((m : ℝ) * ℓ ^ 2 *
            (∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (tA α * g.η) + 2 * ((m : ℝ) ^ 2 * wd)) +
          ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ infinitePlaceInProof) := Finset.sum_le_sum fun a _ => hLogBound_72 a
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hprodImpl := PairMemDomUpperData.SrcCompatAevalIffTgtData.inlMemInr (w := w) hR.powBoundAlgebraMap (n := 1) (A := 2 ^ h) hASImpl
    (s := fun _ _ α => digitsInProof fun μ => (matrixEqCard (2 ^ h) α (logExp_4 g L m ℓ wd μ)).toNNReal)
    (q := fun a α => q (hEquiv.symm (α, a)))
    (B := fun a => (2 : ℝ) ^ h * (Real.log (q (hEquiv.symm (a₀, a))) * I + t * (200 * ℓ) ^ infinitePlaceInProof))
    (e := fun _ => ((m : ℝ) ^ 30)⁻¹) hOneLePow hBs (fun _ => hMulIdentity_25) (fun _ _ _ α => hMeasurableConditionIdentity_2 α)
    (fun _ _ α i μ => hToNNReal_9 α i μ) elimSym_2 hlev
  have hPrimesGt_6 : MeasurableConditionCardCondition sc.ω S 1 fun (_ : Nat.Primes) (p : Fin (2 ^ h) × Fin (2 ^ h)) =>
      digitsInProof fun μ => (matrixEqCard (2 ^ h) p.1 (logExp_4 g L m ℓ wd μ)).toNNReal := by
    refine ⟨fun P _ => ⟨fun p => hMeasurableConditionIdentity_2 _, fun p i μ => (hToNNReal_9 _ i μ).trans hS1⟩, ?_, fun P hP => ?_⟩
    · rw [Fintype.card_prod, Fintype.card_fin]
      have : ((2 ^ h * 2 ^ h : ℕ) : ℝ) = ((2 ^ h : ℕ) : ℝ) ^ 2 := by push_cast; ring
      rw [this]; exact hASImpl
    · have h1 : 200 * ℓ ≤ (200 * ℓ) ^ (max infinitePlaceInProof 31) := le_self_pow₀ hLogEqLeTrans (by omega)
      have h2 : (m : ℝ) ≤ (m : ℝ) ^ (40 * max infinitePlaceInProof 31) := le_self_pow₀ hm1 (by omega)
      have hMulLeMulIdentity_2 : ℓ ≤ S := by linarith [hR.hPowLeM, hR.hPowLeS, hR.hLe_8]
      simp only [Nat.cast_one, one_mul]
      exact (hR.hLogLePow P hP).trans hMulLeMulIdentity_2
  have hσ := hXEquivGt hEquiv hPrimesGt_6 (q := q) hprodImpl
  intro X hX
  have : Nonempty σ := ⟨hEquiv.symm (a₀, a₀)⟩
  have hcard : (Fintype.card σ : ℝ) = ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) := by
    rw [Fintype.card_congr hEquiv, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hValueNonneg_21 := g.hValuePos_2
  have hd : ∀ P ∈ sc.ω.S, ∑ x, Cone.finrankZMod (P : ℕ) sc.n
      (digitsInProof fun μ => (matrixEqCard (2 ^ h) (hEquiv x).1 (logExp_4 g L m ℓ wd μ)).toNNReal)
      (g.icoIndicator (iA (hEquiv x).1) (tA (hEquiv x).1)) ≤
      Real.sqrt (((2 ^ h : ℕ) : ℝ) * (2 + 4 * ((2 ^ h : ℕ) : ℝ) * g.η)) ^ 2 := by
    intro P _
    rw [hn, Real.sq_sqrt (by positivity)]
    calc _ = ∑ p : Fin (2 ^ h) × Fin (2 ^ h), Cone.finrankZMod (P : ℕ) 1
          (digitsInProof fun μ => (matrixEqCard (2 ^ h) p.1 (logExp_4 g L m ℓ wd μ)).toNNReal)
          (g.icoIndicator (iA p.1) (tA p.1)) := Fintype.sum_equiv hEquiv _ _ (fun x => rfl)
      _ = ∑ α : Fin (2 ^ h), ((2 ^ h : ℕ) : ℝ) * Cone.finrankZMod (P : ℕ) 1
          (digitsInProof fun μ => (matrixEqCard (2 ^ h) α (logExp_4 g L m ℓ wd μ)).toNNReal)
          (g.icoIndicator (iA α) (tA α)) := by
        rw [Fintype.sum_prod_type]
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ α : Fin (2 ^ h), ((2 ^ h : ℕ) : ℝ) * ∫ μ in Set.Ioi (0 : ℝ),
          (matrixEqCard (2 ^ h) α (logExp_4 g L m ℓ wd μ) - g.icoIndicator (iA α) (tA α) 0 μ) ^ 2 / μ := by
        gcongr with α
        exact coneLeIoi (P : ℕ) g L m h wd (by exact_mod_cast hm1) hLogEqLeTrans α _ _
      _ = ((2 ^ h : ℕ) : ℝ) * ∑ α ∈ Finset.range (2 ^ h), ∫ μ in Set.Ioi (0 : ℝ),
          (matrixEqCard (2 ^ h) α (logExp_4 g L m ℓ wd μ) - g.icoIndicator (iA α) (tA α) 0 μ) ^ 2 / μ := by
        rw [← Finset.mul_sum]
        congr 1
        exact Fin.sum_univ_eq_sum_range (fun α => ∫ μ in Set.Ioi (0 : ℝ),
          (matrixEqCard (2 ^ h) α (logExp_4 g L m ℓ wd μ) - g.icoIndicator (iA α) (tA α) 0 μ) ^ 2 / μ) (2 ^ h)
      _ ≤ _ := mul_le_mul_of_nonneg_left hE.2.1 (by positivity)
  have hz : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ ℓ := by
    intro P hP
    rw [hn]; simp only [Nat.cast_one, one_mul]
    exact hR.hLogLePow P hP
  have hPowEqPowLePowRight_5 : S ^ 3 ≤ sc.G := hT.trans sc.maxBound
  have key := w.spanUnivSqrt (sc := sc) (S := S)
    (s := fun _ x => digitsInProof fun μ => (matrixEqCard (2 ^ h) (hEquiv x).1 (logExp_4 g L m ℓ wd μ)).toNNReal)
    (r := Real.sqrt (((2 ^ h : ℕ) : ℝ) * (2 + 4 * ((2 ^ h : ℕ) : ℝ) * g.η))) (z := ℓ)
    (by rw [hn]; exact hσ) J (fun P _ x => by rw [hn]; exact hMeasurableConditionIdentity_2 _) (fun P x i μ => hToNNReal_9 _ i μ)
    (Real.sqrt_nonneg _) hd hz hτ hS1 hPowEqPowLePowRight_5 ?_ ?_ ?_ X hX
  rotate_left
  · have hj0 : 0 < g.expInProof_8 L := mul_pos g.hValuePos (Real.exp_pos _)
    have ht0Impl : 0 ≤ t := by rw [ht]; positivity
    refine hB2 _ (Finset.sum_nonneg fun a _ => ?_) hBs
    have hAlgebraMapNeZero := (hbig _ (containsSpecialLinearLog (hEquiv.symm (a₀, a)))).2.1
    positivity
  · simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using cardInProof_134
  · rw [hcard]; exact hN.trans hT
  have hL0Impl : ∀ a : Fin (2 ^ h), 0 ≤ Real.log (q (hEquiv.symm (a₀, a))) := fun a =>
    (hbig _ (containsSpecialLinearLog (hEquiv.symm (a₀, a)))).2.1
  have hreImpl : ∑ x, g.β * Real.exp (tA (hEquiv x).1 * g.η) * Real.log (q x) =
      ∑ a : Fin (2 ^ h), Real.log (q (hEquiv.symm (a₀, a))) *
        ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (tA α * g.η) := by
    rw [← Equiv.sum_comp hEquiv.symm, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun α => g.β * Real.exp (tA α * g.η)) (2 ^ h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Equiv.apply_symm_apply, hqa a α]
    ring
  have hD : ∑ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (hEquiv.symm (a₀, a))) * I + t * (200 * ℓ) ^ infinitePlaceInProof) +
      S ^ 31 ≤ ∑ x, g.β * Real.exp (tA (hEquiv x).1 * g.η) * Real.log (q x) +
        Fintype.card σ * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ (max infinitePlaceInProof 31 + 3) := by
    have e1 : ∀ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (hEquiv.symm (a₀, a))) * I + t * (200 * ℓ) ^ infinitePlaceInProof) =
        Real.log (q (hEquiv.symm (a₀, a))) * (((2 ^ h : ℕ) : ℝ) * I) + ((2 ^ h : ℕ) : ℝ) * (t * (200 * ℓ) ^ infinitePlaceInProof) :=
      fun a => by rw [hasCompactSupportInProof_5]; ring
    have h2 : ∑ a : Fin (2 ^ h), Real.log (q (hEquiv.symm (a₀, a))) * (((2 ^ h : ℕ) : ℝ) * I) ≤
        ∑ a : Fin (2 ^ h), Real.log (q (hEquiv.symm (a₀, a))) *
          ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (tA α * g.η) +
        ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (2 * ((m : ℝ) ^ 2 * wd))) := by
      calc _ ≤ ∑ a : Fin (2 ^ h), (Real.log (q (hEquiv.symm (a₀, a))) *
            ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (tA α * g.η) +
              (m : ℝ) * ℓ ^ 2 * (2 * ((m : ℝ) ^ 2 * wd))) := Finset.sum_le_sum fun a _ => by
            have hl := (hbig _ (containsSpecialLinearLog (hEquiv.symm (a₀, a)))).1
            have h2aImpl : 0 ≤ 2 * ((m : ℝ) ^ 2 * wd) := by positivity
            have hx := mul_le_mul_of_nonneg_left hAI (hL0Impl a)
            rw [mul_add] at hx
            nlinarith [mul_le_mul_of_nonneg_right hl h2aImpl]
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 := infinitePlaceLePow hR hκ hInfinitePlaceEqLeMaxLeft (ht ▸ htop)
    rw [hreImpl, hcard, Finset.sum_congr rfl (fun a _ => e1 a), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith [h2, h3]
  refine PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w key le_rfl hD ?_
  rw [hcard, Real.sq_sqrt (by positivity), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact sqrtBound_9 hR hκ he

end ZeroFreeHalfPlane
