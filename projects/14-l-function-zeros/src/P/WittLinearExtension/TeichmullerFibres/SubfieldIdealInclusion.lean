module
public import P.WittLinearExtension.TeichmullerFibres.SubmoduleIdentity
public import P.ResidueConePoints.ProfileSpans.OfBlowupDataOfSeq
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.LogMeasureWeights.ConePointAverages.SumEqCard
public import P.Framework.SubmoduleSystems.CAT0Geometry.PowEqMatrix

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.SubalgebraAbsoluteValueCondition
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {r n : ℕ}
variable (S : PrimePowerFiltrationSystem D) {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} {σ : FinSignTypeAttributeData r}

theorem subfieldIdealInclusion (hW : ZeroFreeHalfPlane.IooCondition) (hn : 1 ≤ n) (hZImpl : IsUniformLocal Z) (hσ : MeasurableConditionCondition n σ)
    (hyyInProof : CastSuccSuccCondition p σ) (f g : (ZMod p)[X]) (hfg : IsCoprime f g) (hδ : 1 ≤ maxNatDegree f g)
    (N : Finset (OnePoint (ZMod p))) (e : OnePoint (ZMod p) → ℕ)
    (he : ∀ v ∈ N, e v ≠ 0 → onePointSubfield_5 f g (onePointEmbedding p v) = onePointEmbedding p v ∧ e v ≤ vAddElimVAdd f g (onePointEmbedding p v))
    (y y₀ : OnePoint (ZMod p) → FinSignTypeAttributeData r) (hy : ∀ v, MeasurableConditionCondition n (y v)) (hy0 : ∀ v, e v = 0 → y v = 0)
    (hy₀ : ∀ v, MeasurableConditionCondition n (y₀ v)) (hyyInProof_2 : ∀ v, UnivFilterCondition_2 p (y₀ v))
    (hMatrixBound : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ windowRange p, (∃ i' l', σ i' l' μ ≠ 0) →
      y v i.castSucc l μ ≤ y v i.succ l μ + ((e v : ℝ) * μ).toNNReal)
    (ℓ primesInProof_25 : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier) (hℓ : ∀ v, (ℓ v).idealInclusion p = v) (hPowIdentity_40 : ∀ v, (primesInProof_25 v).idealInclusion p = v)
    (hEqInProof_57 : ∀ v, ℓ v = none → UnivFilterCondition_2 p (y v)) (u : OnePoint (ZMod p) → W.M.F) (hu : ∀ v, SubmoduleMatrixSubmoduleSize (u v))
    (s t : SpecAlgebraicClosureCarrier) (ht : onePointEmbedding (K := PrimeFieldClosure p) p (t.idealInclusion p) = onePointSubfield_5 f g (onePointEmbedding p (s.idealInclusion p))) :
    ∑ v ∈ N, (coneInProof_3 p n (y v) σ + coneRev_3 p n (y₀ v) σ) - maxNatDegree f g * matrixZModRange p n σ ≤
      conePairing (fibZMod p N (fun v => coneRev S n (y v) Z (ℓ v) ⊞₂ coneRev S n (y₀ v) Z (primesInProof_25 v) ⊞₂ u v) (s.idealInclusion p))
        (coneRev S n σ Z t) := by
  classical
  set z : OnePoint (ZMod p) → W.M.F :=
    fun v => coneRev S n (y v) Z (ℓ v) ⊞₂ coneRev S n (y₀ v) Z (primesInProof_25 v) ⊞₂ u v with hz
  set L : ℝ := ∑ v ∈ N, (coneInProof_3 p n (y v) σ + coneRev_3 p n (y₀ v) σ) - (maxNatDegree f g : ℝ) * matrixZModRange p n σ with hL
  set hh : W.M.F := fibZMod p N z (s.idealInclusion p) with permInProof_12
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set E : ℝ := ∑ v ∈ N, ((e v : ℝ) + 1) with hE
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun v _ => by positivity
  have hAlgebraMapNeZero : (0 : ℝ) ≤ (maxNatDegree f g : ℝ) := by positivity
  have hK : 0 < E + (maxNatDegree f g : ℝ) + radius hh + 1 := by
    have := valueNonneg hh; linarith
  set δ : ℝ := ε / (E + (maxNatDegree f g : ℝ) + radius hh + 1) with hAddIdentity_8
  have hLe_2 : 0 < δ := div_pos hε hK
  have hSqrtIdentity_2 : (E + (maxNatDegree f g : ℝ) + radius hh + 1) * δ = ε := by
    rw [hAddIdentity_8]; field_simp
  set y' : OnePoint (ZMod p) → FinSignTypeAttributeData r := fun v => ((e v : ℝ≥0)⁻¹) • y v with hy'
  have hMeasurableConditionIdentity_6 : ∀ v, MeasurableConditionCondition n (y' v) := fun v i => ZeroFreeHalfPlane.ToNNRealLeIffLeCoeMeasurableRealToTheory.measurableCondition_2 (hy v i) _
  have hyy' : ∀ v, (e v : ℝ≥0) • y' v = y v := by
    intro v
    show (e v : ℝ≥0) • ((e v : ℝ≥0)⁻¹ • y v) = y v
    by_cases h0 : e v = 0
    · rw [hy0 v h0, h0]; simp
    · rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast h0), one_smul]
  have hMatrixBound_10 : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ windowRange p, (∃ i' l', σ i' l' μ ≠ 0) →
      y' v i.castSucc l μ ≤ y' v i.succ l μ + μ.toNNReal := by
    intro v i l μ hμ hNeInProof
    simp only [hy', Pi.smul_apply, smul_eq_mul]
    by_cases h0 : e v = 0
    · simp [h0]
    · have h := hMatrixBound v i l μ hμ hNeInProof
      have hm : ((e v : ℝ) * μ).toNNReal = (e v : ℝ≥0) * μ.toNNReal := by
        rw [Real.toNNReal_mul (Nat.cast_nonneg _)]; simp
      rw [hm] at h
      calc (e v : ℝ≥0)⁻¹ * y v i.castSucc l μ
          ≤ (e v : ℝ≥0)⁻¹ * (y v i.succ l μ + (e v : ℝ≥0) * μ.toNNReal) := by gcongr
        _ = (e v : ℝ≥0)⁻¹ * y v i.succ l μ + μ.toNNReal := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast h0), one_mul]
  have hByIdentity_530 : ∀ v, ℓ v = none → UnivFilterCondition_2 p (y' v) := by
    intro v hvImpl i j μ hμ
    simp only [hy', Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hEqInProof_57 v hvImpl i j μ hμ) zero_le
  have hgr : ∀ v, coneInProof_3 p n (y v) σ = (e v : ℝ) * coneInProof_3 p n (y' v) σ := by
    intro v
    rw [← matrixIdentity_32 S (hy v) hσ hZImpl (some 0), ← hyy' v, coneRevEq S (hMeasurableConditionIdentity_6 v) _ hZImpl, matrixIdentity_4,
      matrixIdentity_32 S (hMeasurableConditionIdentity_6 v) hσ hZImpl]
    simp
  let matrixInProof_43 : OnePoint (ZMod p) ⊕ OnePoint (ZMod p) → FinSignTypeAttributeData r := Sum.elim y' y₀
  have hyyImpl : ∀ j, MeasurableConditionCondition n (matrixInProof_43 j) := by
    rintro (v | v)
    · exact hMeasurableConditionIdentity_6 v
    · exact hy₀ v
  obtain ⟨c⟩ := ofBlowupDataOfSeq_2 S hW hn hZImpl hσ hyyInProof matrixInProof_43 hyyImpl hLe_2
  obtain ⟨η, hAlgebraMapNeRoot_6, hSubmoduleIdentity_162, hSubmoduleIdentity_158, hSubmoduleIdentity_160, hSubmoduleIdentity_159, -⟩ := submoduleIdentity_45 f g hfg hδ c.transNeENNReal
  have hinj : Function.Injective (onePointEmbedding (K := PrimeFieldClosure p) p) := (onePointEmbedding (K := PrimeFieldClosure p) p).injective
  have hcon : ∀ v ∈ N, coneInProof_3 p n (y v) σ - (e v : ℝ) * δ ≤
      submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (coneRev S n (y v) Z (ℓ v)) η := by
    intro v hvImpl
    by_cases h0 : e v = 0
    · have hzeroImpl : coneRev S n (y v) Z (ℓ v) = 0 := by
        rw [← hyy' v, coneRevEq S (hMeasurableConditionIdentity_6 v) _ hZImpl, h0, Nat.cast_zero, RadialMetricAction.valueEqZero_3]
      rw [hzeroImpl, submonoidEnd.valueEqZero_29, hgr v, h0]; simp
    · obtain ⟨hfix, hle⟩ := he v hvImpl h0
      have hR0Impl : 0 < vAddElimVAdd f g (onePointEmbedding (K := PrimeFieldClosure p) p v) := lt_of_lt_of_le (Nat.pos_of_ne_zero h0) hle
      have h1 := c.con (Sum.inl v) (hMatrixBound_10 v) (ℓ v) (hByIdentity_530 v)
      simp only [matrixInProof_43, Sum.elim_inl] at h1
      rw [hℓ v] at h1
      have h6Impl := hSubmoduleIdentity_160 (onePointEmbedding (K := PrimeFieldClosure p) p v) (coneRev S n (y' v) Z (ℓ v))
      rw [hfix] at h6Impl
      set R : ℕ := vAddElimVAdd f g (onePointEmbedding (K := PrimeFieldClosure p) p v) with hSubmoduleConditionEqMaxSubmodule
      set a : ℝ≥0 := (e v : ℝ≥0) / (R : ℝ≥0) with ha
      have hAevalDistinct_5 : (R : ℝ≥0) ≠ 0 := by exact_mod_cast hR0Impl.ne'
      have ha1Impl : a ≤ 1 := by
        rw [ha]; exact div_le_one_of_le₀ (by exact_mod_cast hle) zero_le
      have haR : a * (R : ℝ≥0) = (e v : ℝ≥0) := by rw [ha, div_mul_cancel₀ _ hAevalDistinct_5]
      have hMulIdentity_230 : (a : ℝ) * (R : ℝ) = (e v : ℝ) := by exact_mod_cast haR
      have hDenIdentity_3 := submonoidEnd.leOfTendstoOfTendstoConstMul (ξ := η) (s := onePointEmbedding (K := PrimeFieldClosure p) p v) 0
        ((R : ℝ≥0) • coneRev S n (y' v) Z (ℓ v)) (a : ℝ) ⟨a.2, by exact_mod_cast ha1Impl⟩
      beta_reduce at hDenIdentity_3
      rw [ZeroSmulMetricSpaceTheory.zeroSmulOneSmulEq _ ha1Impl, smul_smul, haR, submonoidEnd.valueEqZero_29,
        ← coneRevEq S (hMeasurableConditionIdentity_6 v) (e v : ℝ≥0) hZImpl, hyy' v] at hDenIdentity_3
      have h7 : (a : ℝ) * ((R : ℝ) * (coneInProof_3 p n (y' v) σ - δ)) ≤
          (a : ℝ) * submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) ((R : ℝ≥0) • coneRev S n (y' v) Z (ℓ v)) η :=
        mul_le_mul_of_nonneg_left
          (le_trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h6Impl) a.2
      have h8Impl : (a : ℝ) * ((R : ℝ) * (coneInProof_3 p n (y' v) σ - δ)) =
          (e v : ℝ) * coneInProof_3 p n (y' v) σ - (e v : ℝ) * δ := by
        rw [← mul_assoc, hMulIdentity_230]; ring
      rw [hgr v]
      linarith
  have elimNode : ∀ v ∈ N, coneInProof_3 p n (y v) σ + coneRev_3 p n (y₀ v) σ - ((e v : ℝ) + 1) * δ ≤
      submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (z v) η := by
    intro v hvImpl
    have h1 := hcon v hvImpl
    have h2 := c.gen (Sum.inr v) (hyyInProof_2 v) (primesInProof_25 v)
    have h3 := c.pos (u v) (hu v)
    simp only [matrixInProof_43, Sum.elim_inr] at h2
    rw [← hSubmoduleIdentity_159] at h2 h3
    have h4 := submonoidEnd.addBound_8 (ξ := η) (s := onePointEmbedding (K := PrimeFieldClosure p) p v) (z := coneRev S n (y v) Z (ℓ v))
      (z' := coneRev S n (y₀ v) Z (primesInProof_25 v))
    have h5 := submonoidEnd.addBound_8 (ξ := η) (s := onePointEmbedding (K := PrimeFieldClosure p) p v)
      (z := coneRev S n (y v) Z (ℓ v) ⊞₂ coneRev S n (y₀ v) Z (primesInProof_25 v)) (z' := u v)
    simp only [hz]
    linarith
  set N' : Finset (OnePoint (PrimeFieldClosure p)) := N.map (onePointEmbedding (K := PrimeFieldClosure p) p) with hN'
  set z' : OnePoint (PrimeFieldClosure p) → W.M.F := fun w => z (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) w) with hz'
  have hzzImpl : ∀ v, z' (onePointEmbedding (K := PrimeFieldClosure p) p v) = z v := fun v => by
    simp only [hz']
    rw [Function.leftInverse_invFun hinj v]
  have lKCondition : L - E * δ - (maxNatDegree f g : ℝ) * δ ≤ submonoidEnd.TotalDegreeTopCondition N' z' η := by
    have hsum : ∑ v ∈ N, (coneInProof_3 p n (y v) σ + coneRev_3 p n (y₀ v) σ - ((e v : ℝ) + 1) * δ) ≤
        ∑ v ∈ N, submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (z v) η := Finset.sum_le_sum elimNode
    have hDe : submonoidEnd.TotalDegreeTopCondition N' z' η = ∑ v ∈ N, submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (z v) η - η.ringHomEqSupport := by
      simp only [submonoidEnd.TotalDegreeTopCondition, hN', Finset.sum_map, hzzImpl]
    have insertInProof_7 : ∑ v ∈ N, ((e v : ℝ) + 1) * δ = E * δ := by rw [hE, Finset.sum_mul]
    rw [Finset.sum_sub_distrib, insertInProof_7] at hsum
    have torsionPoints : η.ringHomEqSupport ≤ (maxNatDegree f g : ℝ) * (matrixZModRange p n σ + δ) :=
      le_trans hSubmoduleIdentity_158 (mul_le_mul_of_nonneg_left c.curBound hAlgebraMapNeZero)
    rw [mul_add] at torsionPoints
    rw [hDe, hL]
    linarith
  have hle := (submoduleInProof_52 p N' z').le η hAlgebraMapNeRoot_6
  have hSLeUniv := submonoidEnd.matrixBound_5 (ξ := η) (η := submoduleInProof_34 p N' z') (s := onePointEmbedding (K := PrimeFieldClosure p) p (s.idealInclusion p))
  have hCf : (submoduleInProof_34 p N' z').ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p (s.idealInclusion p)) = hh := by
    rw [submoduleIdentity_2]; rfl
  have hSupportMembership_2 : η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p (s.idealInclusion p)) = c.η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p (t.idealInclusion p)) := by
    rw [hSubmoduleIdentity_162, ← ht]
  rw [hCf, hSupportMembership_2] at hSLeUniv
  have valuationAlgebraMap_5 := c.hDistBound_2 t
  have hlip := matrixLeDist_2 hh (c.η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p (t.idealInclusion p))) (coneRev S n σ Z t)
  rw [matrixIdentity hh, matrixIdentity hh] at hlip
  have hAbsLeIdentity := (abs_le.1 hlip).2
  have hm : radius hh * dist (c.η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p (t.idealInclusion p))) (coneRev S n σ Z t) ≤ radius hh * δ :=
    mul_le_mul_of_nonneg_left valuationAlgebraMap_5 (valueNonneg _)
  rw [matrixIdentity]
  nlinarith [hSqrtIdentity_2]

end ArtinLSeries.SubalgebraAbsoluteValueCondition
