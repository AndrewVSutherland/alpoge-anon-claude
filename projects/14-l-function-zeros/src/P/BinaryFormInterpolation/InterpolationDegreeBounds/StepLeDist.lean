module

public import P.BinaryFormInterpolation.InterpolationDegreeBounds.MinMax
public import P.BinaryFormInterpolation.InterpolationDegreeBounds.HqGeOfTendsto2
public import P.BinaryFormInterpolation.InterpolationDegreeBounds.SubIdentity
public import P.BinaryFormInterpolation.InterpolationDegreeBounds.NatAbsIdentity
public import P.BinaryFormInterpolation.InterpolationDegreeBounds.StepIdentity
public import P.BinaryFormInterpolation.InterpolationDegreeBounds.MatrixLeStep2
public import P.BinaryFormInterpolation.InterpolationDegreeBounds.MatrixLeStep

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.InfLeSupMinTheory.InfLeSupIntegralBiUnionFinsetTheory_2

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction ArtinLSeries.NodeInterpolation.mvPolynomialInProof_54 ArtinLSeries.NodeInterpolation.mvPolynomialInProof_54.BoundCondition

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem iffCastNatCastCastLe (a : ℝ) (m : ℕ) : a ≤ (m : ℝ) ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ (m : ℝ) := by
  have h1 : ((m : ℤ) : ℝ) = (m : ℝ) := Int.cast_natCast m
  rw [← h1, Int.cast_le, Int.ceil_le]

theorem iffCastLeCeilLe (a : ℝ) (m : ℤ) : a ≤ (m : ℝ) ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ (m : ℝ) := by
  rw [Int.cast_le, Int.ceil_le]

theorem stepEqBot_14 (q : ℕ) (a : ℝ) :
    (subInProof_25 (0 : M.F) q).step a = piSubspace fun j : Fin q => if a ≤ ((j : ℕ) : ℝ) then ⊤ else ⊥ := by
  simp only [subInProof_25, subInProof_42, IsL2Filtration.stepEqApp, L2Filtration.natAbsEqStep, L2Filtration.stepEqBot, sub_nonpos]

theorem stepIdentity_74 (q : ℕ) (a : ℝ) :
    (subInProof_25 (0 : M.F) q).step a = (subInProof_25 (0 : M.F) q).step ((⌈a⌉ : ℤ) : ℝ) := by
  rw [stepEqBot_14, stepEqBot_14]
  simp only [iffCastNatCastCastLe a]

theorem minMaxEqMin_2 (κ : ℝ) (b intermediateFieldFrame : ℕ) (θ x : ℝ) :
    minMax_5 κ b intermediateFieldFrame θ x = (((b : ℤ) * ⌊min (max (x / κ + intermediateFieldFrame + θ) 0) (2 * (intermediateFieldFrame : ℝ)) / b⌋ : ℤ) : ℝ) := by
  unfold minMax_5
  push_cast
  ring

theorem stepEqMinMax (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b intermediateFieldFrame : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (subgroupMvPolynomial c g hg hκ b intermediateFieldFrame θ q).step a = ⨆ t ∈ {t | a ≤ minMax_5 κ b intermediateFieldFrame θ t}, (c.step t).supportMemIdeal g q := by
  simp only [subgroupMvPolynomial, L2Filtration.comp_step, SaturatedFiltration.supportMemIdeal, IsL2Filtration.stepEqApp]

theorem stepIdentity_86 (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b intermediateFieldFrame : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (subgroupMvPolynomial c g hg hκ b intermediateFieldFrame θ q).step a = (subgroupMvPolynomial c g hg hκ b intermediateFieldFrame θ q).step ((⌈a⌉ : ℤ) : ℝ) := by
  rw [stepEqMinMax, stepEqMinMax]
  simp only [Set.mem_setOf_eq, minMaxEqMin_2, iffCastLeCeilLe a]

theorem stepIdentity_95 (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b intermediateFieldFrame : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (subInProof_100 c g hg hκ b intermediateFieldFrame θ q).step a = (subInProof_100 c g hg hκ b intermediateFieldFrame θ q).step ((⌈a⌉ : ℤ) : ℝ) :=
  CeilAddLeISupMonoTheory.stepIdentity_54 (stepIdentity_74 q) (stepIdentity_86 c hg hκ b intermediateFieldFrame θ q) a

theorem stepBoundInProof_66 (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b intermediateFieldFrame : ℕ} (hb : 1 ≤ b) (θ : ℝ) {q n : ℕ} (hn : 2 * intermediateFieldFrame ≤ n) (hnq : n ≤ q) :
    subInProof_102 q intermediateFieldFrame (n - 2 * intermediateFieldFrame) (subInProof_93 g intermediateFieldFrame b (fun i => c.step (κ * ((i : ℝ) - intermediateFieldFrame - θ)))) ≤
      (subInProof_100 c g hg hκ b intermediateFieldFrame θ q).step (n : ℝ) := by
  have hValueNonneg_22 : κ ≠ 0 := hκ.ne'
  have hNormEqLtOfLeOfLt_2 : (0 : ℝ) < b := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos hb
  have hxi : ∀ t x : ℝ, x ≤ minMax_5 κ b intermediateFieldFrame θ t → (c.step t).supportMemIdeal g q ≤ (subgroupMvPolynomial c g hg hκ b intermediateFieldFrame θ q).step x := by
    intro t x hx
    rw [stepEqMinMax]
    exact le_iSup₂_of_le t hx le_rfl
  have hStepEqTop_2 : ∀ x : ℝ, x < 0 → (subgroupMvPolynomial c g hg hκ b intermediateFieldFrame θ q).step x = ⊤ := by
    intro x hx
    refine top_unique ?_
    have hTopIdentity_38 := (c.supportMemIdeal g hg q).top
    simp only [SaturatedFiltration.supportMemIdeal, IsL2Filtration.stepEqApp] at hTopIdentity_38
    rw [← hTopIdentity_38]
    exact iSup_le fun t => hxi t x (hx.le.trans (minMaxNonneg_2 κ b intermediateFieldFrame θ t))
  have hlev : ∀ i ∈ iccImage intermediateFieldFrame b, i ≤ 2 * intermediateFieldFrame ∧ minMax_5 κ b intermediateFieldFrame θ (κ * ((i : ℝ) - intermediateFieldFrame - θ)) = i := by
    intro i hi
    simp only [iccImage, Finset.mem_image, Finset.mem_Icc] at hi
    obtain ⟨k, ⟨_, hk2Impl⟩, rfl⟩ := hi
    have hkbImpl : k * b ≤ 2 * intermediateFieldFrame :=
      calc k * b ≤ (2 * intermediateFieldFrame / b) * b := Nat.mul_le_mul_right _ hk2Impl
        _ ≤ 2 * intermediateFieldFrame := Nat.div_mul_le_self _ _
    refine ⟨hkbImpl, ?_⟩
    have hle : ((k * b : ℕ) : ℝ) ≤ 2 * (intermediateFieldFrame : ℝ) := by exact_mod_cast hkbImpl
    unfold minMax_5
    rw [mul_div_cancel_left₀ _ hValueNonneg_22]
    have h0 : ((k * b : ℕ) : ℝ) - intermediateFieldFrame - θ + intermediateFieldFrame + θ = ((k * b : ℕ) : ℝ) := by ring
    rw [h0, max_eq_left (Nat.cast_nonneg _), min_eq_left hle]
    have h3 : ((k * b : ℕ) : ℝ) / b = (k : ℝ) := by
      rw [div_eq_iff hNormEqLtOfLeOfLt_2.ne']
      push_cast
      ring
    rw [h3, Int.floor_natCast]
    push_cast
    ring
  have hU : (subInProof_25 (0 : M.F) q).step (n : ℝ) ≤ (subInProof_100 c g hg hκ b intermediateFieldFrame θ q).step (n : ℝ) := by
    show _ ≤ (subInProof_25 (0 : M.F) q ⊞₂ subgroupMvPolynomial c g hg hκ b intermediateFieldFrame θ q).step (n : ℝ)
    rw [L2Filtration.stepEqIcc]
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (n : ℝ) ?_
    rw [hStepEqTop_2 (c' - n) (by simp only [Set.mem_Iio] at hc'; linarith), inf_top_eq]
  have hV : ∀ i ∈ iccImage intermediateFieldFrame b, ((c.step (κ * ((i : ℝ) - intermediateFieldFrame - θ))).supportMemIdeal g i).map
      (polyMulMatrix ((X : K[X]) ^ (n - i)) i q) ≤ (subInProof_100 c g hg hκ b intermediateFieldFrame θ q).step (n : ℝ) := by
    intro i hi
    obtain ⟨hi2Impl, hri⟩ := hlev i hi
    have hinImpl : i ≤ n := hi2Impl.trans hn
    have hJImpl := ValMkNatDegreeXPowTheory.matrixLeStep_2 (c.step (κ * ((i : ℝ) - intermediateFieldFrame - θ))) hg hinImpl hnq
    have hC := CoeffXPowPushNegTheory.matrixLeStep_3 ((c.step (κ * ((i : ℝ) - intermediateFieldFrame - θ))).supportMemIdeal g i) (n - i) q
    have boundInProof_9 : (subInProof_25 (0 : M.F) q).step (n : ℝ) ≤ (subInProof_25 (0 : M.F) q).step ((n - i : ℕ) : ℝ) :=
      (subInProof_25 (0 : M.F) q).anti (by push_cast [hinImpl]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    have hJC : (c.step (κ * ((i : ℝ) - intermediateFieldFrame - θ))).supportMemIdeal g q ⊓ (subInProof_25 (0 : M.F) q).step ((n - i : ℕ) : ℝ) ≤
        (subInProof_100 c g hg hκ b intermediateFieldFrame θ q).step (n : ℝ) := by
      show _ ≤ (subInProof_25 (0 : M.F) q ⊞₂ subgroupMvPolynomial c g hg hκ b intermediateFieldFrame θ q).step (n : ℝ)
      rw [L2Filtration.stepEqIcc]
      refine le_iInf₂ fun c' hc' => le_iSup_of_le ((n - i : ℕ) : ℝ) ?_
      rw [inf_comm]
      refine inf_le_inf_left _ (hxi _ _ ?_)
      rw [hri]
      simp only [Set.mem_Iio] at hc'
      push_cast [hinImpl]
      linarith
    calc _ ≤ ((subInProof_25 (0 : M.F) q).step (n : ℝ) ⊔ (c.step (κ * ((i : ℝ) - intermediateFieldFrame - θ))).supportMemIdeal g q) ⊓
          (subInProof_25 (0 : M.F) q).step ((n - i : ℕ) : ℝ) := le_inf (hJImpl.trans (le_of_eq (sup_comm _ _))) hC
      _ = (subInProof_25 (0 : M.F) q).step (n : ℝ) ⊔ (c.step (κ * ((i : ℝ) - intermediateFieldFrame - θ))).supportMemIdeal g q ⊓
          (subInProof_25 (0 : M.F) q).step ((n - i : ℕ) : ℝ) := sup_inf_assoc_of_le _ boundInProof_9
      _ ≤ _ := sup_le hU hJC
  unfold subInProof_102
  rw [Nat.sub_add_cancel hn]
  refine sup_le ?_ hU
  rw [SubmoduleSystem.Sub.comapSubmoduleIff_3]
  unfold subInProof_93
  refine iSup₂_le fun i hi => ?_
  have hi2Impl := (hlev i hi).1
  rw [← SubmoduleSystem.Sub.comapSubmoduleIff_3, SubmoduleSystem.Sub.hIdentity,
    ComapEqTruncTheory.eIdentity_2 _ (by rw [natDegree_X_pow]; omega), ← pow_add,
    show n - 2 * intermediateFieldFrame + (2 * intermediateFieldFrame - i) = n - i by omega]
  exact hV i hi


theorem subBound_46 {L : Type*} [CompleteRankLattice L] {S Y Z : L} (hS : S ≤ Y) :
    val S - val (S ⊓ Z) ≤ RealValuedLattice.rankDistance Z Y := by
  have m := RealValuedLattice.val_sup_add_val_inf S Z
  have h1 : val (S ⊔ Z) ≤ val (Z ⊔ Y) := RealValuedLattice.strict.monotone (sup_le (le_sup_right.trans' hS) le_sup_left)
  have h2 : val (Z ⊓ Y) ≤ val Z := RealValuedLattice.strict.monotone inf_le_left
  unfold RealValuedLattice.rankDistance
  linarith

theorem mEqN_5 {m n : ℕ} {a : ℝ} (hm : a ∈ Set.Ioc ((m : ℝ) - 1) m) (hn : a ∈ Set.Ioc ((n : ℝ) - 1) n) :
    m = n := by
  have h1 : ⌈a⌉ = (m : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [hm.1], by push_cast; exact hm.2⟩
  have h2 : ⌈a⌉ = (n : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [hn.1], by push_cast; exact hn.2⟩
  exact_mod_cast h1.symm.trans h2

end ArtinLSeries.NodeInterpolation.InfLeSupMinTheory.InfLeSupIntegralBiUnionFinsetTheory_2

namespace ArtinLSeries.NodeInterpolation.InfLeSupMinTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction MeasureTheory ArtinLSeries.NodeInterpolation.mvPolynomialInProof_54 ArtinLSeries.NodeInterpolation.mvPolynomialInProof_54.BoundCondition

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

open InfLeSupIntegralBiUnionFinsetTheory_2 in
theorem stepLeDist (hM : M.mass = 1) (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b intermediateFieldFrame : ℕ} (hb : 1 ≤ b) (finiteIndexInProof_16 : b ∣ 2 * intermediateFieldFrame) {θ : ℝ} (hθ : 0 ≤ θ) (hBStrictBound : θ < b)
    {z : M.F} (hz : IsIntegerStepWithin z intermediateFieldFrame) {q : ℕ} (hq : 2 * intermediateFieldFrame ≤ q) :
    ((q : ℝ) - (2 * intermediateFieldFrame : ℕ)) * subInProof_95 g intermediateFieldFrame b (stepInProof_8 c κ intermediateFieldFrame θ) z ≤
      √(q : ℝ) * dist (subInProof_25 (z.shift intermediateFieldFrame) q) (subInProof_100 c g hg hκ b intermediateFieldFrame θ q) := by
  show ((q : ℝ) - (2 * intermediateFieldFrame : ℕ)) * subInProof_95 g intermediateFieldFrame b (fun i => c.step (κ * ((i : ℝ) - intermediateFieldFrame - θ))) z ≤ _
  classical
  have hlev : ∀ n : ℕ, 2 * intermediateFieldFrame ≤ n → n ≤ q →
      subInProof_95 g intermediateFieldFrame b (fun i => c.step (κ * ((i : ℝ) - intermediateFieldFrame - θ))) z ≤
        RealValuedLattice.rankDistance ((subInProof_25 (z.shift intermediateFieldFrame) q).step (n : ℝ)) ((subInProof_100 c g hg hκ b intermediateFieldFrame θ q).step (n : ℝ)) := by
    intro n hn hnq
    have h := subBound_46 (Z := (subInProof_25 (z.shift intermediateFieldFrame) q).step (n : ℝ))
      (stepBoundInProof_66 c hg hκ hb θ hn hnq)
    rw [FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq] at h
    have hc := subIdentity_97 (M := M) (k := n - 2 * intermediateFieldFrame) (q := q) (by omega)
      (subInProof_93 g intermediateFieldFrame b fun i => c.step (κ * ((i : ℝ) - intermediateFieldFrame - θ))) (mulEqPrime z intermediateFieldFrame)
    rw [← natAbsEqMul_3 hz hn hnq] at hc
    unfold subInProof_95
    linarith
  have hint := L2Filtration.integrableLeDist (subInProof_25 (z.shift intermediateFieldFrame) q) (subInProof_100 c g hg hκ b intermediateFieldFrame θ q)
  have hconst : ∀ n : ℕ, ∀ a ∈ Set.Ioc ((n : ℝ) - 1) n,
      RealValuedLattice.rankDistance ((subInProof_25 (z.shift intermediateFieldFrame) q).step a) ((subInProof_100 c g hg hκ b intermediateFieldFrame θ q).step a) =
        RealValuedLattice.rankDistance ((subInProof_25 (z.shift intermediateFieldFrame) q).step (n : ℝ)) ((subInProof_100 c g hg hκ b intermediateFieldFrame θ q).step (n : ℝ)) := by
    intro n a ha
    have hc : ⌈a⌉ = (n : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [ha.1], by push_cast; exact ha.2⟩
    rw [natAbsIdentity_22 hz q a, stepIdentity_95 c hg hκ b intermediateFieldFrame θ q a, hc, Int.cast_natCast]
  have hpiece : ∀ n : ℕ, ∫ a in Set.Ioc ((n : ℝ) - 1) n,
      RealValuedLattice.rankDistance ((subInProof_25 (z.shift intermediateFieldFrame) q).step a) ((subInProof_100 c g hg hκ b intermediateFieldFrame θ q).step a) =
        RealValuedLattice.rankDistance ((subInProof_25 (z.shift intermediateFieldFrame) q).step (n : ℝ)) ((subInProof_100 c g hg hκ b intermediateFieldFrame θ q).step (n : ℝ)) := by
    intro n
    rw [setIntegral_congr_fun measurableSet_Ioc (hconst n), setIntegral_const]
    simp [Measure.real, Real.volume_Ioc]
  have hnn : ∀ a, 0 ≤ RealValuedLattice.rankDistance ((subInProof_25 (z.shift intermediateFieldFrame) q).step a) ((subInProof_100 c g hg hκ b intermediateFieldFrame θ q).step a) :=
    fun a => sub_nonneg.2 (RealValuedLattice.strict.monotone inf_le_sup)
  have hdisj : Set.Pairwise (↑(Finset.Ioc (2 * intermediateFieldFrame) q) : Set ℕ)
      (Function.onFun Disjoint fun n : ℕ => Set.Ioc ((n : ℝ) - 1) n) := by
    intro m _ n _ hmn
    rw [Function.onFun, Set.disjoint_left]
    intro a ha hb
    exact hmn (mEqN_5 ha hb)
  have hsum : ∑ n ∈ Finset.Ioc (2 * intermediateFieldFrame) q,
      RealValuedLattice.rankDistance ((subInProof_25 (z.shift intermediateFieldFrame) q).step (n : ℝ)) ((subInProof_100 c g hg hκ b intermediateFieldFrame θ q).step (n : ℝ)) ≤
        ∫ a, RealValuedLattice.rankDistance ((subInProof_25 (z.shift intermediateFieldFrame) q).step a) ((subInProof_100 c g hg hκ b intermediateFieldFrame θ q).step a) := by
    rw [← Finset.sum_congr rfl fun n _ => hpiece n,
      ← integral_biUnion_finset _ (fun n _ => measurableSet_Ioc) hdisj fun n _ => hint.1.integrableOn]
    exact setIntegral_le_integral hint.1 (ae_of_all _ hnn)
  have hcard : (((Finset.Ioc (2 * intermediateFieldFrame) q).card : ℕ) : ℝ) = (q : ℝ) - (2 * intermediateFieldFrame : ℕ) := by
    rw [Nat.card_Ioc, Nat.cast_sub hq]
  have hlowImpl : ((q : ℝ) - (2 * intermediateFieldFrame : ℕ)) * subInProof_95 g intermediateFieldFrame b (fun i => c.step (κ * ((i : ℝ) - intermediateFieldFrame - θ))) z ≤
      ∑ n ∈ Finset.Ioc (2 * intermediateFieldFrame) q,
        RealValuedLattice.rankDistance ((subInProof_25 (z.shift intermediateFieldFrame) q).step (n : ℝ)) ((subInProof_100 c g hg hκ b intermediateFieldFrame θ q).step (n : ℝ)) := by
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [Finset.mem_Ioc] at hn
    exact hlev n (by omega) hn.2
  have hENNRealGt : ArithmeticProofFramework.totalRank (M.Sub (Fin q)) = q := by
    rw [FiniteMassSubmoduleSystem.subEqCard_3, hM]
    simp
  calc _ ≤ _ := hlowImpl
    _ ≤ _ := hsum
    _ ≤ √(ArithmeticProofFramework.totalRank (M.Sub (Fin q))) * dist (subInProof_25 (z.shift intermediateFieldFrame) q) (subInProof_100 c g hg hκ b intermediateFieldFrame θ q) := hint.2
    _ = _ := by rw [hENNRealGt]

end ArtinLSeries.NodeInterpolation.InfLeSupMinTheory
