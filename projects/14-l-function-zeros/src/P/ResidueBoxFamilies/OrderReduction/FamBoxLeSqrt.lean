module

public import P.ResidueBoxFamilies.OrderReduction.BoxEvalAddMonoidHom
public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZMod2
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.GaloisPrimeEstimates.ScaleParameters.SpanUniv
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.ModOneStTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxShearEstimates.RangeEqTopOfSurjectiveEvalAddTheory

private theorem spanIdentity_88 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ ι : Type} [Fintype Γ] [Fintype ι] (F : ι → FamImpl w Γ)
    (X : MixedSampleSpace → Γ) : (sumLeMul_3 F).Y X = boxSum Finset.univ fun i => (F i).Y X := by
  unfold sumLeMul_3 boxSum
  generalize (Finset.univ : Finset ι).toList = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact congrArg (fun t => (F a).Y X ⊞₂ t) ih

private theorem spanMembership_9 {X' : Type} [MetricSpace X'] [RadialMetricAction X'] [IsCompleteCAT0 X'] {𝒦 : Set X'}
    (h : SmulBoxMatrixInfixlData 𝒦) {ι : Type} (s : Finset ι) {u : ι → X'} (hu : ∀ i, u i ∈ 𝒦) : boxSum s u ∈ 𝒦 := by
  unfold boxSum
  generalize s.toList = l
  induction l with
  | nil => exact h.zero
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.box _ (hu a) _ ih

private theorem matrixIdentity_1163 {X' : Type} [MetricSpace X'] [RadialMetricAction X'] [IsCompleteCAT0 X'] {𝒦 : Set X'}
    (h : SmulBoxMatrixInfixlData 𝒦) {ι : Type} (s : Finset ι) {z : X'} (hz : z ∈ 𝒦) {u : ι → X'}
    (hu : ∀ i, u i ∈ 𝒦) : conePairing z (boxSum s u) = ∑ i ∈ s, conePairing z (u i) := by
  have e1 : boxSum ({()} : Finset Unit) (fun _ => z) = z := by simp [boxSum]
  have := h.matrixIdentity_76 (s := ({()} : Finset Unit)) (u := fun _ => z) (fun _ _ => hz)
    (fun i _ => hu i) (t := s)
  rw [e1] at this
  simpa using this


theorem famBoxLeSqrt {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype rInProof_4] (e : InjectiveElimCondition Pl rInProof_4 σ)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (e.matrixInProof_10 1 Q α)] (ha : e.SignIdentityWittVectorCondition 1 Q) (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.AtTopMeasureCondition sc (e.matrixInProof_10 1 Q α) (st' α)) (famZMod_32 : ∀ π, w.AtTopMeasureCondition sc (Q (e.lo π)) (st' (e.lo π)))
    (X : MixedSampleSpace → Box (e.matrixInProof_10 1 Q)) (hX : IsUniformLocal X) :
    radius ((famBox_6 e ha (fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (fun π => (famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X) ≤
      Real.sqrt (∑ α, rangeIoi sc.n (st' α) (st' α)) + Fintype.card σ * ResidueFamilyEstimates.oneInProof sc 1 := by
  classical
  have hXc := (iffCardSubmoduleIndep (E := fun α ω => X ω α)).1 hX
  have hAlgebraMapBound_8 : ∀ π, IsUniformLocal fun o => zMod_48 e (Q := Q) 1 π (X o) :=
    fun π => comapGt (zMod_44 e ha π) X hX
  obtain ⟨U, hUdImpl⟩ : ∃ U : Pl → w.A.M.F,
      U = fun π => (J' (e.up π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => proj (e.up π) (X o)) := ⟨_, rfl⟩
  obtain ⟨L, hDifferentiableOnStrictBound⟩ : ∃ L : Pl → w.A.M.F,
      L = fun π => (famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => zMod_48 e 1 π (X o)) := ⟨_, rfl⟩
  obtain ⟨I, hId⟩ : ∃ I : rInProof_4 → w.A.M.F,
      I = fun i => (J' (e (Sum.inr i))).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => proj (e (Sum.inr i)) (X o)) :=
    ⟨_, rfl⟩
  obtain ⟨pc, hpc⟩ : ∃ pc : (Pl × Fin 2) ⊕ rInProof_4 → w.A.M.F,
      pc = Sum.elim (fun p => ![U p.1, L p.1] p.2) I := ⟨_, rfl⟩
  obtain ⟨x, hxd⟩ : ∃ x : σ → w.A.M.F, x = fun α => pc (e.symm α) := ⟨_, rfl⟩
  have hxe : ∀ k, x (e k) = pc k := fun k => by simp [hxd]
  have hprop : ∀ α, (x α).firstMoment = 0 ∧ IsFixedByStabilizer (fun ω => X ω α) (x α) ∧
      radius (x α) ^ 2 ≤ rangeIoi sc.n (st' α) (st' α) + 100 * sc.e * sc.T := by
    intro α
    obtain ⟨k, rfl⟩ := e.surjective α
    rw [hxe, hpc]
    rcases k with ⟨π, j⟩ | i
    · fin_cases j
      · have hu := hXc.1 (e (Sum.inl (π, 0)))
        simp only [Sum.elim_inl, Fin.zero_eta, Matrix.cons_val_zero, hUdImpl]
        refine ⟨(J' (e.up π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.mean _ hu, (J' (e.up π)).toNeZeroSubmoduleZModDigitsData.toFamImpl.fix _ hu, ?_⟩
        exact sub_le_iff_le_add'.1 (abs_le.1 ((J' (e.up π)).rangeIoiLeMul w hu)).2
      · have hu := hAlgebraMapBound_8 π
        simp only [Sum.elim_inl, Fin.mk_one, Matrix.cons_val_one, hDifferentiableOnStrictBound]
        refine ⟨(famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl.mean _ hu, ?_, ?_⟩
        · refine IsFixedByStabilizer.mono ((famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl.fix _ hu) ?_
          intro ω ω' h
          simp only [zMod_48, InjectiveElimCondition.boxInProof_2, Nat.mod_one, add_zero, one_mul]
          exact congrArg (fun t : ZMod (e.matrixInProof_10 1 Q (e.lo π)) => ((t.val : ℕ) : ZMod (Q (e.lo π)))) h
        · exact sub_le_iff_le_add'.1 (abs_le.1 ((famZMod_32 π).rangeIoiLeMul w hu)).2
    · have hu := hXc.1 (e (Sum.inr i))
      simp only [Sum.elim_inr, hId]
      refine ⟨(J' (e (Sum.inr i))).toNeZeroSubmoduleZModDigitsData.toFamImpl.mean _ hu,
        (J' (e (Sum.inr i))).toNeZeroSubmoduleZModDigitsData.toFamImpl.fix _ hu, ?_⟩
      exact sub_le_iff_le_add'.1 (abs_le.1 ((J' (e (Sum.inr i))).rangeIoiLeMul w hu)).2
  obtain ⟨𝒦, spanInProof_19, hmem, -⟩ := matrixConditionMembership hXc.2 (fun α => ⟨matrixCondition_2 (hprop α).1, (hprop α).2.1⟩)
  have hmkImpl : ∀ k, pc k ∈ 𝒦 := fun k => hxe k ▸ hmem (e k)
  have measurableSetInProof_34 : ∀ π, U π ∈ 𝒦 := fun π => by simpa [hpc] using hmkImpl (Sum.inl (π, 0))
  have hLLeM : ∀ π, L π ∈ 𝒦 := fun π => by simpa [hpc] using hmkImpl (Sum.inl (π, 1))
  have hIm : ∀ i, I i ∈ 𝒦 := fun i => by simpa [hpc] using hmkImpl (Sum.inr i)
  have hf : (famBox_6 e ha (fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (fun π => (famZMod_32 π).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X =
      boxSum Finset.univ (fun π => U π ⊞₂ L π) ⊞₂ boxSum Finset.univ I := by
    show (sumLeMul_3 _).Y X ⊞₂ (sumLeMul_3 _).Y X = _
    rw [spanIdentity_88, spanIdentity_88, hUdImpl, hDifferentiableOnStrictBound, hId]
    rfl
  have hBoxIdentity_14 : ∀ π, U π ⊞₂ L π ∈ 𝒦 := fun π => spanInProof_19.box _ (measurableSetInProof_34 π) _ (hLLeM π)
  have hfm : boxSum Finset.univ (fun π => U π ⊞₂ L π) ⊞₂ boxSum Finset.univ I ∈ 𝒦 :=
    spanInProof_19.box _ (spanMembership_9 spanInProof_19 _ hBoxIdentity_14) _ (spanMembership_9 spanInProof_19 _ hIm)
  have hfx : boxSum Finset.univ (fun π => U π ⊞₂ L π) ⊞₂ boxSum Finset.univ I = boxSum Finset.univ x := by
    have h1 := spanInProof_19.spanIdentity_28 (s := ({()} : Finset Unit))
      (u := fun _ => boxSum Finset.univ (fun π => U π ⊞₂ L π) ⊞₂ boxSum Finset.univ I)
      (t := Finset.univ) (v := x) (fun _ _ => hfm) (fun α _ => hmem α) ?_
    · simpa [boxSum] using h1
    intro z hz
    rw [Finset.sum_singleton, spanInProof_19.add _ (spanMembership_9 spanInProof_19 _ hBoxIdentity_14) _ (spanMembership_9 spanInProof_19 _ hIm) z hz,
      matrixIdentity_1163 spanInProof_19 _ hz hBoxIdentity_14, matrixIdentity_1163 spanInProof_19 _ hz hIm,
      ← e.sum_comp (fun α => conePairing z (x α))]
    simp only [hxe, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, hpc, Sum.elim_inl,
      Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    exact Finset.sum_congr rfl fun π _ => spanInProof_19.add _ (measurableSetInProof_34 π) _ (hLLeM π) z hz
  have hreg := zMod_8 hXc.2 (x := x) (y := x) (fun α => ⟨(hprop α).1, (hprop α).2.1⟩)
    (fun α => ⟨(hprop α).1, (hprop α).2.1⟩)
  rw [hf, hfx]
  set G := ∑ α, rangeIoi sc.n (st' α) (st' α) with hG
  set c : ℝ := (Fintype.card σ : ℝ) with hc
  obtain ⟨-, -, hEBound⟩ := hT
  have hmarkedImpl : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have he0 : 0 ≤ sc.e := sc.valuePos.le
  have hsq : radius (boxSum Finset.univ x) ^ 2 ≤ G + c * (100 * sc.e * sc.T) := by
    rw [hreg.2.1, hG, hc]
    refine (Finset.sum_le_sum fun α _ => (hprop α).2.2).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hG0Impl : 0 ≤ G := by
    refine Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun m _ => ?_
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
  have hLogEqBy_17 : ResidueFamilyEstimates.oneInProof sc 1 ^ 2 = sc.T ^ (-(2 / 3 : ℝ)) := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num
  have hE : 100 * sc.e * sc.T ≤ ResidueFamilyEstimates.oneInProof sc 1 ^ 2 := by
    rw [hLogEqBy_17]
    have h1 : 100 * sc.e * sc.T ≤ 100 * sc.T ^ (-19 : ℝ) := by
      have h2 : sc.T ^ (-19 : ℝ) = sc.T ^ (-20 : ℝ) * sc.T := by
        rw [show (-19 : ℝ) = -20 + 1 by norm_num, Real.rpow_add hT0Impl, Real.rpow_one]
      rw [h2]
      have := mul_le_mul_of_nonneg_right hEBound hT0Impl.le
      nlinarith
    have h3 : sc.T ^ (-(2 / 3 : ℝ)) = sc.T ^ (-19 : ℝ) * sc.T ^ (55 / 3 : ℝ) := by
      rw [← Real.rpow_add hT0Impl]
      norm_num
    have h4 : sc.T ≤ sc.T ^ (55 / 3 : ℝ) := by
      calc sc.T = sc.T ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ sc.T ^ (55 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h5 : 0 ≤ sc.T ^ (-19 : ℝ) := Real.rpow_nonneg hT0Impl.le _
    rw [h3]
    nlinarith
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hcc : c ≤ c ^ 2 := by
    rw [hc]
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast h0
      nlinarith
  have hUnfoldIdentity_2 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 1 := Real.rpow_nonneg hT0Impl.le _
  have hsG := Real.sq_sqrt hG0Impl
  have hSqrtEqSqrtNonneg_6 := Real.sqrt_nonneg G
  have hbig : radius (boxSum Finset.univ x) ^ 2 ≤ (√G + c * ResidueFamilyEstimates.oneInProof sc 1) ^ 2 := by
    have hce : c * (100 * sc.e * sc.T) ≤ c ^ 2 * ResidueFamilyEstimates.oneInProof sc 1 ^ 2 := by
      have := mul_le_mul_of_nonneg_left hE hc0
      have h6Impl : c * ResidueFamilyEstimates.oneInProof sc 1 ^ 2 ≤ c ^ 2 * ResidueFamilyEstimates.oneInProof sc 1 ^ 2 :=
        mul_le_mul_of_nonneg_right hcc (sq_nonneg _)
      linarith
    nlinarith [mul_nonneg hSqrtEqSqrtNonneg_6 (mul_nonneg hc0 hUnfoldIdentity_2)]
  calc radius (boxSum Finset.univ x) = √(radius (boxSum Finset.univ x) ^ 2) := (Real.sqrt_sq (valueNonneg _)).symm
    _ ≤ √((√G + c * ResidueFamilyEstimates.oneInProof sc 1) ^ 2) := Real.sqrt_le_sqrt hbig
    _ = √G + c * ResidueFamilyEstimates.oneInProof sc 1 := Real.sqrt_sq (by positivity)

end ArtinLSeries.BoxShearEstimates.ModOneStTheory
