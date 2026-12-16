module
public import P.WittLinearExtension.TeichmullerFibres.Restrict

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.MeasureTheoryBigOperatorsTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {r n : ℕ}
variable (S : PrimePowerFiltrationSystem D) {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} {σ : FinSignTypeAttributeData r}

theorem logLeFinrank_8 (hZImpl : IsUniformLocal Z) (hσ : MeasurableConditionCondition n σ) {J' : Type} {matrixInProof_43 : J' → FinSignTypeAttributeData r} {δ' : ℝ}
    (c : SubmoduleZModOnePointConData S n σ Z matrixInProof_43 δ') {t : ℝ≥0} (j0Impl : J') (hj0 : matrixInProof_43 j0Impl = t • σ) (onePoint_32 : MeasurableConditionCondition n (t • σ))
    (finiteIndexInProof_56 : ∀ (i : Fin r) (l : ℕ), ∀ μ ∈ windowRange p, (∃ i' l', σ i' l' μ ≠ 0) →
      (t • σ) i.castSucc l μ ≤ (t • σ) i.succ l μ + μ.toNNReal)
    {g : ℝ} (hGPos : 0 < g) (normAddLe : (t : ℝ) = g⁻¹) {A : ℝ} (hA0Impl : 0 ≤ A)
    (hnA : ∀ v : SpecAlgebraicClosureCarrier, radius (coneRev S n σ Z v) = A) (hValueNonneg_5 : 0 < δ') (hOneBound_50 : δ' ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (onePoint_36 : δ' * (2 * g / p + 2 * g + 2 * A + 1) ≤ δ ^ 2) (u : W.M.F) :
    (p : ℝ)⁻¹ * ∑ v ∈ Finset.range p, conePairing u (coneAevalIdentity S n σ Z v) -
        radius u * (√(2 * g * matrixZModRange p n σ / p) + δ) ≤ conePairing (submonoidEnd.coeffEqSupport _ u) c.η := by
  classical
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : (0 : ℝ) < p := by linarith
  set η := c.η with hη
  set inlInr_2 : Finset (OnePoint (ZMod p)) :=
    Finset.univ.map ⟨((↑) : ZMod p → OnePoint (ZMod p)), OnePoint.coe_injective⟩ with inlInr
  set z0 : OnePoint (ZMod p) → W.M.F :=
    fun w => OnePoint.elim w 0 (fun x => t • coneRev S n σ Z (some (x.val : ℤ))) with hz0Impl
  have hinj : Function.Injective (onePointEmbedding (K := PrimeFieldClosure p) p) := (onePointEmbedding (K := PrimeFieldClosure p) p).injective
  set N' : Finset (OnePoint (PrimeFieldClosure p)) := inlInr_2.map (onePointEmbedding (K := PrimeFieldClosure p) p) with hN'
  set z' : OnePoint (PrimeFieldClosure p) → W.M.F := fun w => z0 (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) w) with hz'
  have hSumBoundLePow : ∀ F : OnePoint (PrimeFieldClosure p) → ℝ,
      ∑ w ∈ N', F w = ∑ x : ZMod p, F (onePointEmbedding (K := PrimeFieldClosure p) p (x : OnePoint (ZMod p))) := fun F => by
    simp only [hN', inlInr, Finset.sum_map, Function.Embedding.coeFn_mk]
  have hSubfieldIdentity_37 : ∀ x : ZMod p, z' (onePointEmbedding (K := PrimeFieldClosure p) p (x : OnePoint (ZMod p))) =
      t • coneRev S n σ Z (some (x.val : ℤ)) := fun x => by
    simp only [hz']
    rw [Function.leftInverse_invFun hinj]
    rfl
  have hAevalIdentity_7 : ∀ x : ZMod p, SpecAlgebraicClosureCarrier.idealInclusion p (some (x.val : ℤ)) = (x : OnePoint (ZMod p)) := fun x => by
    simp only [SpecAlgebraicClosureCarrier.idealInclusion, Int.cast_natCast, ZMod.natCast_zmod_val]
  have transvectionInProof_6 : coneInProof_3 p n (t • σ) σ = t * A ^ 2 := by
    rw [← matrixIdentity_32 S onePoint_32 hσ hZImpl (some 0), coneRevEq S hσ t hZImpl, matrixIdentity_4, matrixEqPow, hnA]
  have elimNode : ∀ x : ZMod p, (t : ℝ) * A ^ 2 - δ' ≤
      submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p (x : OnePoint (ZMod p))) (t • coneRev S n σ Z (some (x.val : ℤ))) η := by
    intro x
    have h1 := c.con j0Impl (by rw [hj0]; exact finiteIndexInProof_56) (some (x.val : ℤ))
      (fun h => absurd h (Option.some_ne_none _))
    rw [hj0, hAevalIdentity_7, coneRevEq S hσ t hZImpl, transvectionInProof_6] at h1
    exact h1
  have lKCondition : (p : ℝ) * ((t : ℝ) * A ^ 2 - δ') - η.ringHomEqSupport ≤ submonoidEnd.TotalDegreeTopCondition N' z' η := by
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod p))) fun x _ => elimNode x
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
    have hD : submonoidEnd.TotalDegreeTopCondition N' z' η = ∑ x : ZMod p, submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p (x : OnePoint (ZMod p)))
        (t • coneRev S n σ Z (some (x.val : ℤ))) η - η.ringHomEqSupport := by
      simp only [submonoidEnd.TotalDegreeTopCondition]
      rw [hSumBoundLePow (fun w => submonoidEnd.isIntegralToSubring w (z' w) η)]
      simp only [hSubfieldIdentity_37]
    rw [hD]
    linarith
  set a : ℝ≥0 := (p : ℝ≥0) * t with ha
  have haR : (a : ℝ) = p * g⁻¹ := by rw [ha, NNReal.coe_mul, NNReal.coe_natCast, normAddLe]
  have ha0 : (0 : ℝ) < a := by rw [haR]; exact mul_pos hp0 (inv_pos.2 hGPos)
  have hagImpl : (a : ℝ) * g = p := by rw [haR]; field_simp
  set h := submoduleInProof_34 p N' z' with hh
  have supportMonomial := submoduleInProof_52 p N' z'
  have hSubmonoidEndIdentity_3 : ∀ (w : OnePoint (PrimeFieldClosure p)) (zzImpl : W.M.F), submonoidEnd.isIntegralToSubring w zzImpl h ≤ radius zzImpl * radius h := fun w zzImpl => by
    have h1 := submonoidEnd.matrixBound_3 (ξ := h) (s := w) (z := zzImpl)
    have h2 := le_abs_self (conePairing zzImpl (h.ringHomBound w))
    have h3 := matrixLeMul zzImpl (h.ringHomBound w)
    rw [submonoidEnd.matrixIdentityMatrixEq] at h3
    linarith
  have hAddBound_20 : radius h ≤ a * A := by
    have hD : submonoidEnd.TotalDegreeTopCondition N' z' h ≤ (a : ℝ) * A * radius h := by
      simp only [submonoidEnd.TotalDegreeTopCondition]
      rw [hSumBoundLePow (fun w => submonoidEnd.isIntegralToSubring w (z' w) h)]
      have torsionPoints : 0 ≤ h.ringHomEqSupport := ENNReal.toReal_nonneg
      have hs : ∑ x : ZMod p, submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p (x : OnePoint (ZMod p)))
          (z' (onePointEmbedding (K := PrimeFieldClosure p) p (x : OnePoint (ZMod p)))) h ≤ ∑ _x : ZMod p, (t : ℝ) * A * radius h :=
        Finset.sum_le_sum fun x _ => by
          rw [hSubfieldIdentity_37]
          have := hSubmonoidEndIdentity_3 (onePointEmbedding (K := PrimeFieldClosure p) p (x : OnePoint (ZMod p))) (t • coneRev S n σ Z (some (x.val : ℤ)))
          rwa [valuationIdentity_3, hnA] at this
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hs
      have haaImpl : (a : ℝ) = p * t := by rw [ha, NNReal.coe_mul, NNReal.coe_natCast]
      rw [haaImpl]
      linarith
    rw [supportMonomial.eq] at hD
    have hx := valueNonneg h
    have hk : 0 ≤ (a : ℝ) * A := mul_nonneg ha0.le hA0Impl
    by_contra hc
    rw [not_le] at hc
    have hpos : 0 < radius h := lt_of_le_of_lt hk hc
    have hlt := mul_lt_mul_of_pos_left hc hpos
    rw [_root_.sq] at hD
    linarith
  have hCardEqBy_17 : radius η ≤ A + δ' := by
    have h1 := c.hDistBound_2 (some 0)
    set q := onePointEmbedding (K := PrimeFieldClosure p) p (SpecAlgebraicClosureCarrier.idealInclusion p (some 0))
    have h2 := dist_triangle (η.ringHomBound q) (coneRev S n σ Z (some 0)) 0
    have e1 : radius (η.ringHomBound q) = dist (η.ringHomBound q) 0 := rfl
    have e2 : radius (coneRev S n σ Z (some 0)) = dist (coneRev S n σ Z (some 0)) 0 := rfl
    rw [← submonoidEnd.matrixIdentityMatrixEq (ξ := η) (s := q)]
    linarith [hnA (some 0)]
  have hstr := supportMonomial.powLeDist (c.transNeENNReal.smul a)
  rw [submonoidEnd.mulIdentity_38, valuationIdentity_3] at hstr
  have hd2Impl : dist h (a • η) ^ 2 ≤
      2 * a * η.ringHomEqSupport + 2 * a * p * δ' + (a : ℝ) ^ 2 * (2 * A * δ' + δ' ^ 2) := by
    have e1 : ((a : ℝ) * radius η) ^ 2 ≤ ((a : ℝ) * (A + δ')) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hCardEqBy_17 ha0.le
      exact pow_le_pow_left₀ (mul_nonneg ha0.le (valueNonneg _)) this 2
    have e2 : radius h ^ 2 ≤ ((a : ℝ) * A) ^ 2 := pow_le_pow_left₀ (valueNonneg _) hAddBound_20 2
    have e3Impl := mul_le_mul_of_nonneg_left lKCondition ha0.le
    have e4 : (a : ℝ) * ((p : ℝ) * ((t : ℝ) * A ^ 2)) = (a : ℝ) ^ 2 * A ^ 2 := by
      have haaImpl : (a : ℝ) = p * t := by rw [ha, NNReal.coe_mul, NNReal.coe_natCast]
      rw [haaImpl]; ring
    rw [dist_comm]
    linarith
  have hip : (t : ℝ) * ∑ x : ZMod p, conePairing (coneRev S n σ Z (some (x.val : ℤ))) u ≤ conePairing (submonoidEnd.coeffEqSupport _ u) h := by
    have hfc : (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) u).MatrixSubmonoidEndCondition := by
      simp [submonoidEnd.MatrixSubmonoidEndCondition, submonoidEnd.matrixEqZero_9]
    have h1 := supportMonomial.le (submonoidEnd.coeffEqSupport _ u) hfc
    rw [submonoidEnd.matrixIdentity_49, hSumBoundLePow (fun w => conePairing (z' w) u)] at h1
    simp only [hSubfieldIdentity_37, matrixIdentity_4] at h1
    rw [Finset.mul_sum]
    exact h1
  have hcst : radius (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) u) = radius u := by
    rw [← submonoidEnd.matrixIdentityMatrixEq (ξ := submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) u) (s := OnePoint.infty), submonoidEnd.zIdentity_3]
  have hlip := matrixLeDist_2 (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) u) h (a • η)
  rw [hcst, matrixIdentity_2] at hlip
  have hAbsLeIdentity := (abs_le.1 hlip).2
  set X : ℝ := 2 * g * matrixZModRange p n σ / p with hX
  have hM0Impl : 0 ≤ √X + δ := add_nonneg (Real.sqrt_nonneg _) hδ.le
  have hXLePow : X + δ ^ 2 ≤ (√X + δ) ^ 2 := by
    rcases le_or_gt 0 X with hClosedBallMembership | hClosedBallMembership
    · have e1 := Real.sq_sqrt hClosedBallMembership
      have e2 := mul_nonneg (Real.sqrt_nonneg X) hδ.le
      linarith
    · rw [Real.sqrt_eq_zero'.2 hClosedBallMembership.le]
      linarith
  have hAStrictBound_2 : (a : ℝ) ^ 2 * X = 2 * a * matrixZModRange p n σ := by
    have e : (a : ℝ) ^ 2 * X = 2 * a * matrixZModRange p n σ * ((a * g) / p) := by rw [hX]; ring
    rw [e, hagImpl, div_self hp0.ne', mul_one]
  have hMulEqFieldSimp_9 : 2 * a * δ' + 2 * a * p * δ' + (a : ℝ) ^ 2 * (2 * A * δ' + δ' ^ 2) ≤ (a : ℝ) ^ 2 * δ ^ 2 := by
    have f1 := mul_le_mul_of_nonneg_left onePoint_36 (sq_nonneg (a : ℝ))
    have f2 : (a : ℝ) ^ 2 * (δ' * (2 * g / p + 2 * g + 2 * A + 1)) =
        2 * a * δ' * ((a * g) / p) + 2 * δ' * ((a : ℝ) * (a * g)) + (a : ℝ) ^ 2 * (2 * A * δ' + δ') := by ring
    rw [f2, hagImpl, div_self hp0.ne'] at f1
    have f3Impl : δ' ^ 2 ≤ δ' := by rw [_root_.sq]; exact mul_le_of_le_one_right hValueNonneg_5.le hOneBound_50
    have f4 := mul_le_mul_of_nonneg_left f3Impl (sq_nonneg (a : ℝ))
    linarith
  have hMvPolynomialIdentity_8 : dist h (a • η) ≤ a * (√X + δ) := by
    have torsionPoints := c.curBound
    have e5 : 2 * (a : ℝ) * η.ringHomEqSupport ≤ 2 * a * (matrixZModRange p n σ + δ') := by
      have := mul_le_mul_of_nonneg_left torsionPoints ha0.le
      linarith
    have e6 : (a : ℝ) ^ 2 * (X + δ ^ 2) ≤ (a : ℝ) ^ 2 * (√X + δ) ^ 2 :=
      mul_le_mul_of_nonneg_left hXLePow (sq_nonneg _)
    have hQ : dist h (a • η) ^ 2 ≤ ((a : ℝ) * (√X + δ)) ^ 2 := by linarith
    have hk : 0 ≤ (a : ℝ) * (√X + δ) := mul_nonneg ha0.le hM0Impl
    by_contra hc
    rw [not_le] at hc
    have hlt := mul_self_lt_mul_self hk hc
    rw [_root_.sq, _root_.sq] at hQ
    linarith
  have hSumEqRange : ∑ v ∈ Finset.range p, conePairing u (coneAevalIdentity S n σ Z v) =
      ∑ x : ZMod p, conePairing (coneRev S n σ Z (some (x.val : ℤ))) u := by
    symm
    refine Finset.sum_nbij' (fun x => x.val) (fun v => (v : ZMod p)) ?_ ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_range.2 (ZMod.val_lt x)
    · intro v _; exact Finset.mem_univ _
    · intro x _; exact ZMod.natCast_zmod_val x
    · intro v hvImpl; exact ZMod.val_cast_of_lt (Finset.mem_range.1 hvImpl)
    · intro x _; rw [matrixIdentity]; rfl
  rw [hSumEqRange]
  have key : (a : ℝ) * ((p : ℝ)⁻¹ * ∑ x : ZMod p, conePairing (coneRev S n σ Z (some (x.val : ℤ))) u -
      radius u * (√X + δ)) ≤ a * conePairing (submonoidEnd.coeffEqSupport _ u) η := by
    have hap : (a : ℝ) * (p : ℝ)⁻¹ = t := by rw [haR, normAddLe]; field_simp
    have hnuImpl := valueNonneg u
    have hm := mul_le_mul_of_nonneg_left hMvPolynomialIdentity_8 hnuImpl
    rw [mul_sub, ← mul_assoc, hap]
    linarith
  exact le_of_mul_le_mul_left key ha0

end ArtinLSeries.ProjectiveLineCones.MeasureTheoryBigOperatorsTheory
