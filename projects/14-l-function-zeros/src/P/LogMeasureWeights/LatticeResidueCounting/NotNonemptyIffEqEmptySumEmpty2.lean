module
public import P.GaloisPrimeEstimates.PiecewiseProfileBounds.NeZeroLogCondition
public import P.LogMeasureWeights.LatticeResidueCounting.ToNNRealHH
public import P.LogMeasureWeights.LatticeResidueCounting.SqrtLeOne
public import P.LogMeasureWeights.LatticeResidueCounting.LocIdentity
public import P.LogMeasureWeights.WeightFamilyBounds.DistLePow
public import P.LogMeasureWeights.LatticeResidueCounting.ExistsSubmoduleZMod
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.Cone ZeroFreeHalfPlane.ToNNRealZeroKPosTheory ZeroFreeHalfPlane.AeOfAllMinLtIffTheory

theorem cardLeSqrt_6 {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f i) / Fintype.card ι ≤ Real.sqrt ((∑ i, f i ^ 2) / Fintype.card ι) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h0 : 0 ≤ (∑ i, f i) / Fintype.card ι := div_nonneg (Finset.sum_nonneg fun i _ => hf i) hN.le
  apply Real.le_sqrt_of_sq_le
  have hcs : (∑ i, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, f i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
    simpa using this
  rw [div_pow, div_le_div_iff₀ (by positivity) hN]
  nlinarith [hcs]


open Classical in
theorem rangeBoundGtSqrtLog (w : PairMemDomUpperData) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {S t e : ℝ} {k Y N' n i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} {submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} {G : Subgroup mixedRenamingGroup} [Fintype G] {ε₁ δ' δ η ζ : ℝ}
    (F : SubmoduleZModLamOnePointData_2 (w.sys P h7) n submoduleZMod_135 submoduleZMod_136 t ((k : ℝ) * t) e S k i₀ om (zMod_20 Y N') G Y N'
      (PowLeNamesEtaSideData.rangeBound Y S) ε₁ δ' δ S η (δ ^ 2 / 4) ζ)
    (hY : 2 ≤ Y) (hN : 2 ≤ N') (hRangeBoundLeY : PowLeNamesEtaSideData.rangeBound Y S ≤ Y) (hk : k ≤ PowLeNamesEtaSideData.rangeBound Y S) (ht : 0 < t)
    (hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0)) (hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1) [NeZero (PowLeNamesEtaSideData.rangeBound Y S)]
    (hYBound : Y ≤ (P : ℕ)) (hPY : (P : ℕ) ≤ Y + PowLeNamesEtaSideData.rangeBound Y S) (hAddBound_18 : 4 * PowLeNamesEtaSideData.rangeBound Y S + k ≤ (P : ℕ))
    (sqrtInProof_26 : Real.sqrt (10 ^ 6 * S ^ 4 * (δ + ζ + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / PowLeNamesEtaSideData.rangeBound Y S)) ≤
      S⁻¹ ^ 8 / 2)
    (realInProof_122 : (k : ℝ) * (k + 1) / PowLeNamesEtaSideData.rangeBound Y S * (20 * S ^ 2) ≤ S⁻¹ ^ 8 / 2) (hS : 1 ≤ S) :
    ((Finset.univ.filter fun x : Fin k → (Bool × Fin (PowLeNamesEtaSideData.rangeBound Y S)) × G =>
        ¬ (sqrtLog_5 (G := G) w.A Y N' (PowLeNamesEtaSideData.rangeBound Y S) t (1 / 2 + e.toNNReal) hY hN hRangeBoundLeY hk ht hθ hθ₁ x).ValuationCondition P).card
        : ℝ) / Fintype.card (Fin k → (Bool × Fin (PowLeNamesEtaSideData.rangeBound Y S)) × G) ≤ S⁻¹ ^ 8 ∧
    (∑ x : Fin k → (Bool × Fin (PowLeNamesEtaSideData.rangeBound Y S)) × G,
        if (sqrtLog_5 (G := G) w.A Y N' (PowLeNamesEtaSideData.rangeBound Y S) t (1 / 2 + e.toNNReal) hY hN hRangeBoundLeY hk ht hθ hθ₁ x).ValuationCondition P
        then dist ((sqrtLog_5 (G := G) w.A Y N' (PowLeNamesEtaSideData.rangeBound Y S) t (1 / 2 + e.toNNReal) hY hN hRangeBoundLeY hk ht hθ hθ₁
            x).logSqrt P (w.A.res P) (w.lNeCard P n ![om, om] ![submoduleZMod_135, submoduleZMod_136]))
          (w.lNeCard P n ![toNNRealInProof_2 (minMaxMaxLam t ((k : ℝ) * t)) e om, toNNRealInProof_3 e om] ![submoduleZMod_135, submoduleZMod_136]) else 0) /
      Fintype.card (Fin k → (Bool × Fin (PowLeNamesEtaSideData.rangeBound Y S)) × G) ≤ S⁻¹ ^ 8 := by
  set H' := PowLeNamesEtaSideData.rangeBound Y S with hHImpl
  set D := sqrtLog_5 (G := G) w.A Y N' H' t (1 / 2 + e.toNNReal) hY hN hRangeBoundLeY hk ht hθ hθ₁ with hD
  set SubalgebraFinrankCondition : (Fin k → (Bool × Fin H') × G) → Prop := fun x => InjectiveClsCondition (onePointSubfield_3 (P : ℕ) Y H' G) (onePointSubfield_4 (P : ℕ) H' k) x
    with hcompG
  have hValuationConditionIdentity_5 : ∀ x, SubalgebraFinrankCondition x → (D x).ValuationCondition P := fun x hx =>
    (sqrtLogIffInjective w.A hY hN hRangeBoundLeY hk ht hθ hθ₁ hYBound hPY hAddBound_18 x).2 (by rw [injectiveEqX hk hx]; exact hx)
  have hSmoothHypersurfacesEqIdx := addBound_83 (G := G) hRangeBoundLeY hk hYBound hPY hAddBound_18
  have hcardpos : (0 : ℝ) < Fintype.card (Fin k → (Bool × Fin H') × G) := by
    have : Nonempty (Fin k → (Bool × Fin H') × G) := ⟨ltOfLtOfLe hk⟩
    exact_mod_cast Fintype.card_pos
  have hS2 : (1 : ℝ) ≤ 20 * S ^ 2 := by nlinarith
  have hq0Impl : 0 ≤ (k : ℝ) * (k + 1) / H' := by positivity
  have hq1Impl : (k : ℝ) * (k + 1) / H' ≤ S⁻¹ ^ 8 / 2 := by
    calc (k : ℝ) * (k + 1) / H' ≤ (k : ℝ) * (k + 1) / H' * (20 * S ^ 2) := le_mul_of_one_le_right hq0Impl hS2
      _ ≤ S⁻¹ ^ 8 / 2 := realInProof_122
  have hToSubringIdentity : 0 ≤ S⁻¹ ^ 8 := by positivity
  have hRootsEqMultiset_2 : ((Finset.univ.filter fun x => ¬ (D x).ValuationCondition P).card : ℝ) ≤
      (Finset.univ.filter fun x => ¬ SubalgebraFinrankCondition x).card := by
    exact_mod_cast Finset.card_le_card fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact fun h => hx (hValuationConditionIdentity_5 x h)
  refine ⟨?_, ?_⟩
  · calc ((Finset.univ.filter fun x => ¬ (D x).ValuationCondition P).card : ℝ) / Fintype.card (Fin k → (Bool × Fin H') × G)
        ≤ (Finset.univ.filter fun x => ¬ SubalgebraFinrankCondition x).card / Fintype.card (Fin k → (Bool × Fin H') × G) :=
          div_le_div_of_nonneg_right hRootsEqMultiset_2 hcardpos.le
      _ ≤ (k : ℝ) * (k + 1) / H' := hSmoothHypersurfacesEqIdx
      _ ≤ S⁻¹ ^ 8 := by linarith
  · have hConeIdentity_2 : w.lNeCard P n ![toNNRealInProof_2 (minMaxMaxLam t ((k : ℝ) * t)) e om, toNNRealInProof_3 e om] ![submoduleZMod_135, submoduleZMod_136] =
        (w.core P).evalEqZero_2 (spanRange (w.sys P h7) n (toNNRealLam t ((k : ℝ) * t) e om) submoduleZMod_135 ⊞₂
          spanRange (w.sys P h7) n (toNNRealInProof_7 e om) submoduleZMod_136) := by
      simp only [PairMemDomUpperData.lNeCard, spanIdentity_23, PairMemDomUpperData.coneImpl, dif_pos h7, Core.coneIdentityMatrixEq, toNNRealLam, toNNRealInProof_7,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    set spanRangeSys := spanRange (w.sys P h7) n (toNNRealLam t ((k : ℝ) * t) e om) submoduleZMod_135 ⊞₂ spanRange (w.sys P h7) n (toNNRealInProof_7 e om) submoduleZMod_136
      with sysInProof_2
    set d : (Fin k → (Bool × Fin H') × G) → ℝ := fun y => dist (((k : ℝ) * t).toNNReal⁻¹ •
        (submoduleUniv (P : ℕ) (onePointSubfield_3 (P : ℕ) Y H' G)
          (toNNRealInProof_8 (w.sys P h7) n om submoduleZMod_135 submoduleZMod_136 t e Y N' H' (zMod_20 Y N') G) y).ringHomBound
            ((0 : PrimeFieldClosure (P : ℕ)) : OnePoint (PrimeFieldClosure (P : ℕ)))) spanRangeSys with hd
    have hstepImpl : ∀ x, (D x).ValuationCondition P → dist ((D x).logSqrt P (w.A.res P) (w.lNeCard P n ![om, om] ![submoduleZMod_135, submoduleZMod_136]))
        (w.lNeCard P n ![toNNRealInProof_2 (minMaxMaxLam t ((k : ℝ) * t)) e om, toNNRealInProof_3 e om] ![submoduleZMod_135, submoduleZMod_136]) = d (injectiveInProof_52 Y H' hk x) := by
      intro x hx
      rw [toNNRealHH w h7 ![submoduleZMod_135, submoduleZMod_136] hY hN hRangeBoundLeY hk ht hθ hθ₁ x hx, hConeIdentity_2, (w.core P).isometryInProof.dist_eq]
      rfl
    have hNonZeroDivisorsDistinct : ∀ y, d y ≤ 20 * S ^ 2 := fun y => distLePow_5 F y
    have hd0Impl : ∀ y, 0 ≤ d y := fun y => dist_nonneg
    have hValueNonneg_28 : (0 : ℝ) ≤ 20 * S ^ 2 := by positivity
    have htermImpl : ∀ x, (if (D x).ValuationCondition P then dist ((D x).logSqrt P (w.A.res P) (w.lNeCard P n ![om, om] ![submoduleZMod_135, submoduleZMod_136]))
        (w.lNeCard P n ![toNNRealInProof_2 (minMaxMaxLam t ((k : ℝ) * t)) e om, toNNRealInProof_3 e om] ![submoduleZMod_135, submoduleZMod_136]) else 0) ≤
        (if SubalgebraFinrankCondition x then d x else 0) + (if SubalgebraFinrankCondition x then 0 else 20 * S ^ 2) := by
      intro x
      by_cases hg : (D x).ValuationCondition P <;> by_cases hx : SubalgebraFinrankCondition x
      · rw [if_pos hg, if_pos hx, if_pos hx, hstepImpl x hg, injectiveEqX hk hx, add_zero]
      · rw [if_pos hg, if_neg hx, if_neg hx, hstepImpl x hg, zero_add]; exact hNonZeroDivisorsDistinct _
      · rw [if_neg hg, if_pos hx, if_pos hx, add_zero]; exact hd0Impl x
      · rw [if_neg hg, if_neg hx, if_neg hx, zero_add]; exact hValueNonneg_28
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset (Fin k → (Bool × Fin H') × G))) => htermImpl x
    rw [Finset.sum_add_distrib] at hsum
    have h2 : (∑ x : Fin k → (Bool × Fin H') × G, if SubalgebraFinrankCondition x then (0 : ℝ) else 20 * S ^ 2) =
        20 * S ^ 2 * (Finset.univ.filter fun x => ¬ SubalgebraFinrankCondition x).card := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]; ring
    rw [h2] at hsum
    have polynomialPadicAlgCl_2 := distLePow_7 F
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ] at polynomialPadicAlgCl_2
    have hj := cardLeSqrt_6 (fun x => if SubalgebraFinrankCondition x then d x else 0)
      (fun x => by by_cases hx : SubalgebraFinrankCondition x <;> simp only [hx, if_true, if_false] <;> [exact hd0Impl x; exact le_rfl])
    have hsq : ∀ x, (if SubalgebraFinrankCondition x then d x else 0) ^ 2 = if SubalgebraFinrankCondition x then d x ^ 2 else 0 := fun x => by
      by_cases hx : SubalgebraFinrankCondition x <;> simp [hx]
    simp only [hsq] at hj
    have hA : (∑ x, if SubalgebraFinrankCondition x then d x else 0) / Fintype.card (Fin k → (Bool × Fin H') × G) ≤ S⁻¹ ^ 8 / 2 := by
      refine hj.trans ((Real.sqrt_le_sqrt ?_).trans sqrtInProof_26)
      simpa only [one_div] using polynomialPadicAlgCl_2
    have hB : (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ SubalgebraFinrankCondition x).card : ℝ) /
        Fintype.card (Fin k → (Bool × Fin H') × G)) ≤ S⁻¹ ^ 8 / 2 := by
      calc (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ SubalgebraFinrankCondition x).card : ℝ) /
            Fintype.card (Fin k → (Bool × Fin H') × G)) ≤ (20 * S ^ 2) * ((k : ℝ) * (k + 1) / H') :=
            mul_le_mul_of_nonneg_left hSmoothHypersurfacesEqIdx hValueNonneg_28
        _ = (k : ℝ) * (k + 1) / H' * (20 * S ^ 2) := by ring
        _ ≤ S⁻¹ ^ 8 / 2 := realInProof_122
    calc _ ≤ ((∑ x, if SubalgebraFinrankCondition x then d x else 0) + 20 * S ^ 2 * (Finset.univ.filter fun x => ¬ SubalgebraFinrankCondition x).card) /
          Fintype.card (Fin k → (Bool × Fin H') × G) := div_le_div_of_nonneg_right hsum hcardpos.le
      _ = (∑ x, if SubalgebraFinrankCondition x then d x else 0) / Fintype.card (Fin k → (Bool × Fin H') × G) +
          (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ SubalgebraFinrankCondition x).card : ℝ) /
            Fintype.card (Fin k → (Bool × Fin H') × G)) := by ring
      _ ≤ S⁻¹ ^ 8 / 2 + S⁻¹ ^ 8 / 2 := add_le_add hA hB
      _ = S⁻¹ ^ 8 := by ring


theorem notNonemptyIffEqEmptySumEmpty : NeZeroLogCondition_2 := by
  refine ⟨300, ?_⟩
  intro w ω S G hR t k Y B i₀ n N' _ ht hk hY consValFinOne hB2 hBS hn hq hlq
  have hS : (100 : ℝ) ≤ S := hR.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := ω.expLeAdd
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have hq' : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N' := by exact_mod_cast hq
  have hLogIdentity_15 : Real.log ((Y : ℝ) * N') ≤ S / 2 := by exact_mod_cast hlq
  have hPowEqMono : ∀ P ∈ ω.S, Y < (P : ℕ) ∧ (P : ℝ) ≤ Y * (1 + S⁻¹ ^ 300) := fun P hP => by
    have h1 := consValFinOne P hP
    rwa [← inv_pow] at h1
  have num := fun P (hP : P ∈ ω.S) =>
    PowLeNamesEtaSideData.logBound_156 hS ht hk hY (hPowEqMono P hP).1 (hPowEqMono P hP).2 hq' hLogIdentity_15
  obtain ⟨⟨hnS, -, ht1Impl, hk3, -, -, differentiableOnEqExp⟩, ⟨expInProof_149, -, hRangeBoundLeY, -, -, -⟩, ⟨hOneIdentity_12, hN2, hkH, hSYImpl⟩, -, -, -⟩ := num P₀ hP₀
  have hζ1 : (S ^ 300)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
  refine ⟨?_, locIdentity_29 hOneIdentity_12 hN2 hS1 hSYImpl consValFinOne hζ1 hq⟩
  intro om hom hle hstepImpl _
  set e : ℝ := 1 / (2 * (B : ℝ)) with he
  have hB : (2 : ℝ) ≤ B := by exact_mod_cast hB2
  have he0 : 0 < e := by positivity
  have hBijectiveKerEqSpanEq : e ≤ 1 / 4 := by
    rw [he]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hyps : LamValuePosKPosLamData t ((k : ℝ) * t) e S k i₀ n om :=
    { valuePos_5 := by linarith
      k_pos := by omega
      univIdentity := rfl
      valuePos := he0
      addLeLog := hBijectiveKerEqSpanEq
      hNBound := by
        have h1 : (1 : ℝ) / (2 * e) = B := by rw [he]; field_simp
        rw [h1]; exact_mod_cast hn
      of_applyInProof := hom
      subringIdentityLeLam := hle
      hMaxBound := hstepImpl }
  have h7 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) := fun P hP => by
    have h1 : (7 : ℝ) < Y := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 5]
    have h2 := (hPowEqMono P hP).1
    have h3 : 7 < Y := by exact_mod_cast h1
    omega
  have hex : ∀ P (hP : P ∈ ω.S), ∃ submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod ((P : ℕ) ^ n),
      SubmoduleCondition_2 (PowLeNamesEtaSideData.rangeInProof_2 P n N') ![submoduleZMod_135, submoduleZMod_136] (submoduleInProof_156 Y N') ∧
      ∀ᶠ I in Filter.atTop, ∀ [Fintype (Lift.subgroupInProof_23 (submoduleSize (zMod_20 Y N')) I)],
        Nonempty (SubmoduleZModLamOnePointData_2 (w.sys P (h7 P hP)) n submoduleZMod_135 submoduleZMod_136 t ((k : ℝ) * t) e S k i₀ om (zMod_20 Y N')
          (Lift.subgroupInProof_23 (submoduleSize (zMod_20 Y N')) I) Y N' (PowLeNamesEtaSideData.rangeBound Y S) (PowLeNamesEtaSideData.sqrtLeOne S k) (1 / k)
          (S⁻¹ ^ 30) S (PowLeNamesEtaSideData.sqrtPrimesENNReal S P n Y N') ((S⁻¹ ^ 30) ^ 2 / 4) (S⁻¹ ^ 30)) := by
    intro P hP
    obtain ⟨⟨hSys_4, hnp, hCoeffEqAlgebraMap, hAddEqHk, zeroLeCardDistinct, hYLeP, hFinrankIdentity_3⟩, ⟨hByIdentity_9, hPBound_12, hSys_5, hPY, hAddBound_18, hSubLeMul⟩, ⟨hSys_3, hPowEqPowLePowRight_8, -, -⟩,
      ⟨coprimeCard, hQ, -, hτ, -, -, hCardLeG_2⟩, ⟨hValueNonneg_4, hSumMemPowerset, hδ1, hValuationEqNeZero⟩, -⟩ := num P hP
    exact existsSubmoduleZMod_5 (w.sys P (h7 P hP)) w.fueterPolyaConjectureStatement hyps hSys_3 hPowEqPowLePowRight_8 hYLeP hQ coprimeCard hS1 hSys_4 hnp hFinrankIdentity_3 hCoeffEqAlgebraMap
      (by omega) hSys_5 hSubLeMul hValuationEqNeZero (by positivity) hAddBound_18 hAddEqHk zeroLeCardDistinct hτ hCardLeG_2 hValueNonneg_4 hSumMemPowerset hδ1 (by positivity)
  choose submoduleZMod_135 submoduleZMod_136 hE hI using hex
  have logHeightLeFinrank : ∀ᶠ I in Filter.atTop, ∀ P ∈ ω.S, ∀ hP : P ∈ ω.S,
      ∀ [Fintype (Lift.subgroupInProof_23 (submoduleSize (zMod_20 Y N')) I)],
        Nonempty (SubmoduleZModLamOnePointData_2 (w.sys P (h7 P hP)) n (submoduleZMod_135 P hP) (submoduleZMod_136 P hP) t ((k : ℝ) * t) e S k i₀ om
          (zMod_20 Y N') (Lift.subgroupInProof_23 (submoduleSize (zMod_20 Y N')) I) Y N' (PowLeNamesEtaSideData.rangeBound Y S) (PowLeNamesEtaSideData.sqrtLeOne S k)
          (1 / k) (S⁻¹ ^ 30) S (PowLeNamesEtaSideData.sqrtPrimesENNReal S P n Y N') ((S⁻¹ ^ 30) ^ 2 / 4) (S⁻¹ ^ 30)) :=
    (Filter.eventually_all_finset ω.S).2 fun P hP => (hI P hP).mono fun I hx _ => hx
  obtain ⟨I, hIall⟩ := logHeightLeFinrank.exists
  haveI : Finite (Lift.subgroupInProof_23 (submoduleSize (zMod_20 Y N')) I) := Lift.subgroupInProof_26 _ _
  letI : Fintype (Lift.subgroupInProof_23 (submoduleSize (zMod_20 Y N')) I) := Fintype.ofFinite _
  haveI : NeZero (PowLeNamesEtaSideData.rangeBound Y S) := ⟨by omega⟩
  have ht0Impl : 0 < t := by linarith
  have hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0) := by positivity
  have hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ he0.le]
    linarith
  refine ⟨Fin k → (Bool × Fin (PowLeNamesEtaSideData.rangeBound Y S)) × Lift.subgroupInProof_23 (submoduleSize (zMod_20 Y N')) I, inferInstance,
    ⟨ltOfLtOfLe hkH⟩, sqrtLog_5 w.A Y N' (PowLeNamesEtaSideData.rangeBound Y S) t (1 / 2 + e.toNNReal) hOneIdentity_12 hN2 hRangeBoundLeY hkH ht0Impl hθ hθ₁, ?_⟩
  intro P hP
  obtain ⟨F⟩ := hIall P hP hP
  obtain ⟨⟨-, -, -, -, -, hYBound, -⟩, ⟨-, -, -, hPY, hAddBound_18, -⟩, -, ⟨-, -, -, -, hSMembership_3, -, -⟩, -, ⟨sqrtInProof_26, realInProof_122⟩⟩ := num P hP
  have hstepImpl := rangeBoundGtSqrtLog w (h7 P hP) F hOneIdentity_12 hN2 hRangeBoundLeY hkH ht0Impl hθ hθ₁ hYBound hPY hAddBound_18 sqrtInProof_26 realInProof_122 hS1
  refine ⟨hstepImpl.1, ![submoduleZMod_135 P hP, submoduleZMod_136 P hP], ⟨(hE P hP).1, fun α => ((hE P hP).2 α).trans hSMembership_3⟩, hstepImpl.2⟩

end ZeroFreeHalfPlane
