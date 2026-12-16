module
public import P.WittLinearExtension.TeichmullerFibres.Restrict
public import P.WittLinearExtension.TeichmullerFibres.LocConeRev
public import P.WittLinearExtension.TeichmullerFibres.LogLeFinrank

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {r n : ℕ}

structure SubmoduleZModOnePointConData_2 (S : PrimePowerFiltrationSystem D) (n : ℕ) (σ : FinSignTypeAttributeData r) (Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)) {J : Type}
    (y : J → FinSignTypeAttributeData r) (δ : ℝ) where
  η : MonotoneCharZeroCondition p W.M
  transNeENNReal : η.MatrixSubmonoidEndCondition
  onePointSubfield_8 : ∀ s : OnePoint (PrimeFieldClosure p), IsFixedByStabilizer Z (η.ringHomBound s)
  hDistBound_2 : ∀ v : SpecAlgebraicClosureCarrier, dist (η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p (v.idealInclusion p))) (coneRev S n σ Z v) ≤ δ
  pos : ∀ u : W.M.F, SubmoduleMatrixSubmoduleSize u → 0 ≤ conePairing (submonoidEnd.coeffEqSupport _ u) η
  neg : ∀ B : FamElimInrDepNilData, -coneInProof_9 p n σ - δ ≤ conePairing (submonoidEnd.coeffEqSupport _ (B.existsCharZeroIsAlgClosed W)) η
  curBound : η.ringHomEqSupport ≤ matrixZModRange p n σ + δ
  gen : ∀ j, UnivFilterCondition_2 p (y j) → ∀ v : SpecAlgebraicClosureCarrier, coneRev_3 p n (y j) σ - δ ≤ conePairing (submonoidEnd.coeffEqSupport _ (coneRev S n (y j) Z v)) η
  con : ∀ j, (∀ (i : Fin r) (l : ℕ), ∀ μ ∈ windowRange p, (∃ i' l', σ i' l' μ ≠ 0) →
      y j i.castSucc l μ ≤ y j i.succ l μ + μ.toNNReal) →
    ∀ v : SpecAlgebraicClosureCarrier, (v = none → UnivFilterCondition_2 p (y j)) →
      coneInProof_3 p n (y j) σ - δ ≤ submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p (v.idealInclusion p)) (coneRev S n (y j) Z v) η

variable (S : PrimePowerFiltrationSystem D) {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} {σ : FinSignTypeAttributeData r}

def SubmoduleZModOnePointConData_2.ofBlowupDataOfSeq {J : Type} {y : J → FinSignTypeAttributeData r} {δ : ℝ} (c : SubmoduleZModOnePointConData S n σ Z y δ) :
    SubmoduleZModOnePointConData_2 S n σ Z y δ :=
  ⟨c.η, c.transNeENNReal, c.onePointSubfield_8, c.hDistBound_2, c.pos, c.neg, c.curBound, c.gen, c.con⟩

theorem ofBlowupDataOfSeq_2 (hW : ZeroFreeHalfPlane.IooCondition) (hn : 1 ≤ n) (hZImpl : IsUniformLocal Z) (hσ : MeasurableConditionCondition n σ)
    (hyyInProof : CastSuccSuccCondition p σ) {J : Type} [Fintype J] (y : J → FinSignTypeAttributeData r) (hy : ∀ j, MeasurableConditionCondition n (y j)) {δ : ℝ}
    (hδ : 0 < δ) : Nonempty (SubmoduleZModOnePointConData_2 S n σ Z y δ) := by
  exact (MeasureTheoryBigOperatorsTheory.locConeRev S hW hn hZImpl hσ hyyInProof y hy hδ).map (SubmoduleZModOnePointConData_2.ofBlowupDataOfSeq S)

theorem coneLeMatrix_2 (hW : ZeroFreeHalfPlane.IooCondition) (hn : 1 ≤ n) (hZImpl : IsUniformLocal Z) (hσ : MeasurableConditionCondition n σ)
    (hyyInProof : CastSuccSuccCondition p σ) (N : Finset (OnePoint (ZMod p))) (y y₀ : OnePoint (ZMod p) → FinSignTypeAttributeData r)
    (hy : ∀ v, MeasurableConditionCondition n (y v)) (hy₀ : ∀ v, MeasurableConditionCondition n (y₀ v)) (hyyInProof_2 : ∀ v, UnivFilterCondition_2 p (y₀ v))
    (hMatrixBound : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ windowRange p, (∃ i' l', σ i' l' μ ≠ 0) →
      y v i.castSucc l μ ≤ y v i.succ l μ + μ.toNNReal)
    (ℓ primesInProof_25 : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier) (hℓ : ∀ v, (ℓ v).idealInclusion p = v) (hPowIdentity_40 : ∀ v, (primesInProof_25 v).idealInclusion p = v)
    (hEqInProof_57 : ∀ v, ℓ v = none → UnivFilterCondition_2 p (y v)) (u : OnePoint (ZMod p) → W.M.F) (hu : ∀ v, SubmoduleMatrixSubmoduleSize (u v))
    (s : SpecAlgebraicClosureCarrier) :
    ∑ v ∈ N, (coneInProof_3 p n (y v) σ + coneRev_3 p n (y₀ v) σ) - matrixZModRange p n σ ≤
      conePairing (fibZMod p N (fun v => coneRev S n (y v) Z (ℓ v) ⊞₂ coneRev S n (y₀ v) Z (primesInProof_25 v) ⊞₂ u v) (s.idealInclusion p))
        (coneRev S n σ Z s) := by
  classical
  set z : OnePoint (ZMod p) → W.M.F :=
    fun v => coneRev S n (y v) Z (ℓ v) ⊞₂ coneRev S n (y₀ v) Z (primesInProof_25 v) ⊞₂ u v with hz
  set L : ℝ := ∑ v ∈ N, (coneInProof_3 p n (y v) σ + coneRev_3 p n (y₀ v) σ) - matrixZModRange p n σ with hL
  set hh : W.M.F := fibZMod p N z (s.idealInclusion p) with permInProof_12
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hK : 0 < 2 * (N.card : ℝ) + 1 + radius hh := by
    have := valueNonneg hh; have := (Nat.cast_nonneg N.card : (0 : ℝ) ≤ N.card); linarith
  set δ : ℝ := ε / (2 * (N.card : ℝ) + 1 + radius hh) with hAddIdentity_8
  have hδ : 0 < δ := div_pos hε hK
  have hSqrtIdentity_2 : (2 * (N.card : ℝ) + 1 + radius hh) * δ = ε := by
    rw [hAddIdentity_8]; field_simp
  let matrixInProof_43 : OnePoint (ZMod p) ⊕ OnePoint (ZMod p) → FinSignTypeAttributeData r := Sum.elim y y₀
  have hyyImpl : ∀ j, MeasurableConditionCondition n (matrixInProof_43 j) := by
    rintro (v | v)
    · exact hy v
    · exact hy₀ v
  obtain ⟨c⟩ := ofBlowupDataOfSeq_2 S hW hn hZImpl hσ hyyInProof matrixInProof_43 hyyImpl hδ
  have hinj : Function.Injective (onePointEmbedding (K := PrimeFieldClosure p) p) := (onePointEmbedding (K := PrimeFieldClosure p) p).injective
  set N' : Finset (OnePoint (PrimeFieldClosure p)) := N.map (onePointEmbedding (K := PrimeFieldClosure p) p) with hN'
  set z' : OnePoint (PrimeFieldClosure p) → W.M.F := fun w => z (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) w) with hz'
  have hzzImpl : ∀ v, z' (onePointEmbedding (K := PrimeFieldClosure p) p v) = z v := fun v => by
    simp only [hz']
    rw [Function.leftInverse_invFun hinj v]
  have elimNode : ∀ v ∈ N, coneInProof_3 p n (y v) σ + coneRev_3 p n (y₀ v) σ - 2 * δ ≤
      submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (z v) c.η := by
    intro v _
    have h1 := c.con (Sum.inl v) (hMatrixBound v) (ℓ v) (hEqInProof_57 v)
    have h2 := c.gen (Sum.inr v) (hyyInProof_2 v) (primesInProof_25 v)
    have h3 := c.pos (u v) (hu v)
    rw [hℓ v] at h1
    have h4 := submonoidEnd.addBound_8 (ξ := c.η) (s := onePointEmbedding (K := PrimeFieldClosure p) p v) (z := coneRev S n (y v) Z (ℓ v))
      (z' := coneRev S n (y₀ v) Z (primesInProof_25 v))
    have h5 := submonoidEnd.addBound_8 (ξ := c.η) (s := onePointEmbedding (K := PrimeFieldClosure p) p v)
      (z := coneRev S n (y v) Z (ℓ v) ⊞₂ coneRev S n (y₀ v) Z (primesInProof_25 v)) (z' := u v)
    simp only [matrixInProof_43, Sum.elim_inl, Sum.elim_inr] at h1 h2
    simp only [hz]
    linarith
  have lKCondition : L - (2 * (N.card : ℝ) + 1) * δ ≤ submonoidEnd.TotalDegreeTopCondition N' z' c.η := by
    have hsum : ∑ v ∈ N, (coneInProof_3 p n (y v) σ + coneRev_3 p n (y₀ v) σ - 2 * δ) ≤
        ∑ v ∈ N, submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (z v) c.η := Finset.sum_le_sum elimNode
    have hDe : submonoidEnd.TotalDegreeTopCondition N' z' c.η = ∑ v ∈ N, submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (z v) c.η - c.η.ringHomEqSupport := by
      simp only [submonoidEnd.TotalDegreeTopCondition, hN', Finset.sum_map, hzzImpl]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    have torsionPoints := c.curBound
    rw [hDe, hL]
    linarith
  have hle := (submoduleInProof_52 p N' z').le c.η c.transNeENNReal
  have hSLeUniv := submonoidEnd.matrixBound_5 (ξ := c.η) (η := submoduleInProof_34 p N' z') (s := onePointEmbedding (K := PrimeFieldClosure p) p (s.idealInclusion p))
  have hCf : (submoduleInProof_34 p N' z').ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p (s.idealInclusion p)) = hh := by
    rw [submoduleIdentity_2]; rfl
  rw [hCf] at hSLeUniv
  have valuationAlgebraMap_5 := c.hDistBound_2 s
  have hlip := matrixLeDist_2 hh (c.η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p (s.idealInclusion p))) (coneRev S n σ Z s)
  rw [matrixIdentity hh, matrixIdentity hh] at hlip
  have hAbsLeIdentity := (abs_le.1 hlip).2
  have hm : radius hh * dist (c.η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p (s.idealInclusion p))) (coneRev S n σ Z s) ≤ radius hh * δ :=
    mul_le_mul_of_nonneg_left valuationAlgebraMap_5 (valueNonneg _)
  rw [matrixIdentity]
  nlinarith [hSqrtIdentity_2]


theorem rangeLeMatrix_6 (hW : ZeroFreeHalfPlane.IooCondition) (hn : 1 ≤ n) (hZImpl : IsUniformLocal Z) (hσ : MeasurableConditionCondition n σ)
    (hyyInProof : CastSuccSuccCondition p σ) {g : ℝ} (hg : 1 ≤ g) (hMulGt_2 : CastSuccSuccCondition_2 p (fun μ => (g * μ).toNNReal) σ)
    {J : Type} [Fintype J] (y : J → FinSignTypeAttributeData r) (hy : ∀ j, MeasurableConditionCondition n (y j)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : SubmoduleZModOnePointConData_2 S n σ Z y δ, ∀ u : W.M.F,
      (p : ℝ)⁻¹ * ∑ v ∈ Finset.range p, conePairing u (coneAevalIdentity S n σ Z v) -
          radius u * (√(2 * g * matrixZModRange p n σ / p) + δ) ≤ conePairing (submonoidEnd.coeffEqSupport _ u) c.η := by
  classical
  have hGPos : (0 : ℝ) < g := by linarith
  set g' : ℝ≥0 := g.toNNReal with hg'
  have hCoeToNNRealIdentity_4 : (g' : ℝ) = g := Real.coe_toNNReal g hGPos.le
  have hHgIdentity : g' ≠ 0 := by
    intro h0; rw [h0] at hCoeToNNRealIdentity_4; simp at hCoeToNNRealIdentity_4; linarith
  set t : ℝ≥0 := g'⁻¹ with ht
  have eqnCutSubIff : t * g' = 1 := inv_mul_cancel₀ hHgIdentity
  have normAddLe : (t : ℝ) = g⁻¹ := by rw [ht, NNReal.coe_inv, hCoeToNNRealIdentity_4]
  have onePoint_32 : MeasurableConditionCondition n (t • σ) := fun i => by
    obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := hσ i
    refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact hB m μ
    · simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact hd m μ
    · funext μ; simp only [Pi.smul_apply, smul_eq_mul, hz m hm', Pi.zero_apply, mul_zero]
  have finiteIndexInProof_56 : ∀ (i : Fin r) (l : ℕ), ∀ μ ∈ windowRange p, (∃ i' l', σ i' l' μ ≠ 0) →
      (t • σ) i.castSucc l μ ≤ (t • σ) i.succ l μ + μ.toNNReal := by
    intro i l μ hμ _
    have h : σ i.castSucc l μ ≤ σ i.succ l μ + (g * μ).toNNReal := hMulGt_2 i l μ hμ
    simp only [Pi.smul_apply, smul_eq_mul]
    have hgm : (g * μ).toNNReal = g' * μ.toNNReal := by
      rw [hg', Real.toNNReal_mul hGPos.le]
    rw [hgm] at h
    calc t * σ i.castSucc l μ ≤ t * (σ i.succ l μ + g' * μ.toNNReal) := by gcongr
      _ = t * σ i.succ l μ + μ.toNNReal := by rw [mul_add, ← mul_assoc, eqnCutSubIff, one_mul]
  set G : ℝ := coneInProof_3 p n σ σ with hG
  have hPolynomialDvdG : ∀ v : SpecAlgebraicClosureCarrier, radius (coneRev S n σ Z v) ^ 2 = G := fun v => by
    rw [← matrixEqPow, matrixIdentity_32 S hσ hσ hZImpl v]
  have hG0Impl : 0 ≤ G := by rw [← hPolynomialDvdG none]; positivity
  set A : ℝ := √G with hA
  have hA0Impl : 0 ≤ A := Real.sqrt_nonneg _
  have hnA : ∀ v : SpecAlgebraicClosureCarrier, radius (coneRev S n σ Z v) = A := fun v => by
    rw [hA, ← hPolynomialDvdG v, Real.sqrt_sq (valueNonneg _)]
  set C : ℝ := 2 * g / p + 2 * g + 2 * A + 1 with hC
  have hC0Impl : 0 < C := by
    have : 0 ≤ 2 * g / p := div_nonneg (by linarith) (Nat.cast_nonneg p)
    rw [hC]; linarith
  set δ' : ℝ := min 1 (min δ (δ ^ 2 / C)) with hLe_2
  have hValueNonneg_5 : 0 < δ' := lt_min one_pos (lt_min hδ (div_pos (pow_pos hδ 2) hC0Impl))
  have hOneBound_50 : δ' ≤ 1 := min_le_left _ _
  have hMinLeRightIdentity_4 : δ' ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have onePoint_36 : δ' * C ≤ δ ^ 2 := by
    have h : δ' ≤ δ ^ 2 / C := (min_le_right _ _).trans (min_le_right _ _)
    calc δ' * C ≤ δ ^ 2 / C * C := by gcongr
      _ = δ ^ 2 := div_mul_cancel₀ _ hC0Impl.ne'
  let matrixInProof_43 : Option J → FinSignTypeAttributeData r := fun o => o.elim (t • σ) y
  have hyyImpl : ∀ j, MeasurableConditionCondition n (matrixInProof_43 j) := by
    rintro (_ | j)
    · exact onePoint_32
    · exact hy j
  obtain ⟨c⟩ := MeasureTheoryBigOperatorsTheory.locConeRev S hW hn hZImpl hσ hyyInProof matrixInProof_43 hyyImpl hValueNonneg_5
  exact ⟨SubmoduleZModOnePointConData_2.ofBlowupDataOfSeq S (c.restrictImpl S some (fun _ => rfl) hMinLeRightIdentity_4), fun u =>
    MeasureTheoryBigOperatorsTheory.logLeFinrank_8 S hZImpl hσ c none rfl onePoint_32 finiteIndexInProof_56 hGPos normAddLe hA0Impl hnA hValueNonneg_5 hOneBound_50 hδ onePoint_36 u⟩

end ArtinLSeries.ProjectiveLineCones
