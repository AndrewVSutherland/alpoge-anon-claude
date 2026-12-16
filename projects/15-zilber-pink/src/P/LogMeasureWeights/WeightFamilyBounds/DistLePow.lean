module
public import P.LogMeasureWeights.WeightFamilyBounds.LamBound2
public import P.PrimeDigitModels.FibDistanceBounds.DistLeSubmodule
public import P.PrimeDigitModels.FibDistanceBounds.SqrtLePow
public import P.LogMeasureWeights.WeightFamilyBounds.DistLeMul2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.Cone ZeroFreeHalfPlane.ToNNRealZeroKPosTheory ZeroFreeHalfPlane.AeOfAllMinLtIffTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {IsSymmSubCondition : PrimePowerFiltrationSystem D} {n : ℕ}
  {submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset MixedAlphabetIndex}
  {G : Subgroup mixedRenamingGroup} [Fintype G] {Y N' H' : ℕ} {ε₁ δ' δ M η specCommRingCat_9 ζ : ℝ}

theorem distLeLam_7 (F : SubmoduleZModLamOnePointData_2 IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η specCommRingCat_9 ζ)
    (x : Fin k → (Bool × Fin H') × G) (hx : InjectiveClsCondition (onePointSubfield_3 p Y H' G) (onePointSubfield_4 p H' k) x) :
    dist (lam.toNNReal⁻¹ • (submoduleUniv p (onePointSubfield_3 p Y H' G) (toNNRealInProof_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 t e Y N' H' I₀ G) x).ringHomBound
        ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) (spanRange IsSymmSubCondition n (toNNRealLam t lam e om) submoduleZMod_135 ⊞₂ spanRange IsSymmSubCondition n (toNNRealInProof_7 e om) submoduleZMod_136) ^ 2 ≤
      2 * lam⁻¹ ^ 2 * (radius (submoduleUniv p (onePointSubfield_3 p Y H' G) (toNNRealInProof_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 t e Y N' H' I₀ G) x) ^ 2 -
        lam ^ 2 * (cardEqT p n (toNNRealLam t lam e om) (toNNRealLam t lam e om) + cardEqT p n (toNNRealInProof_7 e om) (toNNRealInProof_7 e om))) +
      1440 * M ^ 4 * (η + ε₁) := by
  classical
  obtain ⟨hinj, -⟩ := hx
  have hk3 := F.hk3
  let c : Fin k → OnePoint (ZMod p) := fun j => (((CoprimeCardCondition.existsIdealMvPolynomial Y H' (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))
  have hc : ∀ j, onePointSubfield_3 p Y H' G (x j) = onePointEmbedding (K := PrimeFieldClosure p) p (c j) := fun j => rfl
  have hcinj : Function.Injective c := fun i j h => hinj (by simp only [Function.comp, hc, h])
  let N : Finset (OnePoint (ZMod p)) := Finset.univ.image c
  let jx : OnePoint (ZMod p) → Fin k := fun u => if h : ∃ j, c j = u then h.choose else ⟨0, by omega⟩
  have hAlgebraMapIdentity_12 : ∀ j, jx (c j) = j := fun j => by
    have h : ∃ j', c j' = c j := ⟨j, rfl⟩
    simp only [jx, dif_pos h]
    exact hcinj h.choose_spec
  have hKPos : ∀ u ∈ N, c (jx u) = u := by
    intro u hu
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu
    rw [hAlgebraMapIdentity_12]
  let z : OnePoint (ZMod p) → W.M.F := fun u => toNNRealInProof_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 t e Y N' H' I₀ G (x (jx u))
  let L : OnePoint (ZMod p) → MixedSampleSpace → ZMod (p ^ n) :=
    fun u o => submoduleZMod_135 o + ((CoprimeCardCondition.existsIdealMvPolynomial Y H' (x (jx u)).1 : ℤ) : ZMod (p ^ n)) * submoduleZMod_136 o
  let y : OnePoint (ZMod p) → W.M.F := fun u => (distLeMul_16 F (x (jx u))).choose
  let B : OnePoint (ZMod p) → FamElimInrDepNilData := fun u => ⟨((x (jx u)).2 : mixedRenamingGroup), I₀⟩
  have hSLeUniv : ∀ s, (submoduleUniv p (onePointSubfield_3 p Y H' G) (toNNRealInProof_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 t e Y N' H' I₀ G) x).ringHomBound s =
      (subfieldInvFun N z).ringHomBound s := by
    intro s
    unfold submoduleUniv subfieldInvFun
    rw [submoduleIdentity_2, submoduleIdentity_2]
    have hMatrixBound_9 : N.map (onePointEmbedding (K := PrimeFieldClosure p) p) = Finset.univ.image (onePointSubfield_3 p Y H' G ∘ x) := by
      rw [Finset.map_eq_image, Finset.image_image]
      rfl
    rw [hMatrixBound_9]
    apply rangeConditionOnePointEq
    intro v hvImpl
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hvImpl
    have h : ∃ j', onePointSubfield_3 p Y H' G (x j') = (onePointSubfield_3 p Y H' G ∘ x) j := ⟨j, rfl⟩
    have hj' : h.choose = j := hinj h.choose_spec
    rw [dif_pos h, hj']
    simp only [Function.comp, hc, Function.leftInverse_invFun (onePointEmbedding (K := PrimeFieldClosure p) p).injective (c j), z, hAlgebraMapIdentity_12]
  have sqrtLog_7 : radius (submoduleUniv p (onePointSubfield_3 p Y H' G) (toNNRealInProof_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 t e Y N' H' I₀ G) x) = radius (subfieldInvFun N z) := by
    rw [← submonoidEnd.matrixIdentityMatrixEq _ ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), ← submonoidEnd.matrixIdentityMatrixEq (subfieldInvFun N z) ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)),
      hSLeUniv]
  have hN : N.card = k := by
    rw [Finset.card_image_of_injective _ hcinj]
    simp
  have hPLeSqrt : p ≤ Y + H' := by
    have h1 : (p : ℝ) ≤ Y + H' := by
      have := mul_le_mul_of_nonneg_right F.hζ (Nat.cast_nonneg (α := ℝ) H')
      linarith [F.hSubLeMul]
    exact_mod_cast h1
  have hNN : Disjoint N (onePointZMod_12 p H' k) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hu'
    have hSubEqMvPolynomial : b = ((CoprimeCardCondition.existsIdealMvPolynomial Y H' (x j).1 : ℤ) : ZMod p) := OnePoint.coe_injective hbe
    exact CoprimeCardCondition.zModNotMem_2 F.hYLeP hPLeSqrt F.hAddLeP (x j).1 (hSubEqMvPolynomial ▸ hb)
  have hF : ∀ u ∈ N, MatrixCondition_2 submoduleZMod_135 submoduleZMod_136 u (L u) ((fun _ => submoduleZMod_136) u) := by
    intro u hu
    have := matrixConditionGtZMod submoduleZMod_135 submoduleZMod_136 (CoprimeCardCondition.existsIdealMvPolynomial Y H' (x (jx u)).1)
    rwa [show (((CoprimeCardCondition.existsIdealMvPolynomial Y H' (x (jx u)).1 : ℤ) : ZMod p) : OnePoint (ZMod p)) = u from hKPos u hu] at this
  have hy : ∀ u ∈ N, SubmoduleMatrixSubmoduleSize (y u) := fun u _ => (distLeMul_16 F (x (jx u))).choose_spec.1
  have hz : ∀ u ∈ N, dist (z u) (t.toNNReal • (((spanRange IsSymmSubCondition n (towerConstants om n) (L u) ⊞₂
      spanRange IsSymmSubCondition n om ((fun _ => submoduleZMod_136) u)) ⊞₂ y u) ⊞₂ (SpaceIsCompactCondition.polynomialMvPolynomial e).toNNReal • (B u).existsCharZeroIsAlgClosed W)) ≤ t * η :=
    fun u _ => (distLeMul_16 F (x (jx u))).choose_spec.2
  have hOneBound_22 : η ≤ 1 := by linarith [F.hAddLePow, F.hδ1, F.hη, F.hValueNonneg_4, F.hValueNonneg_5, F.hLe_2]
  have hε₀ : 0 ≤ ε₁ := F.hValueNonneg_5.trans F.hLe_2
  have hε₁ : ε₁ ≤ 1 := by linarith [F.hAddLePow, F.hδ1, F.hη, F.hValueNonneg_4]
  have varsX_2 : 1 ≤ 36 * M ^ 4 := by have := one_le_pow₀ (n := 4) F.hM; linarith
  have hl := sqrtLePow_3 IsSymmSubCondition F.hyps F.valuationIdentity_2 F.T hN hNN L (fun _ => submoduleZMod_136) hF y hy B z F.hη hOneBound_22 hz (M := 36 * M ^ 4) varsX_2
    (lamLePow_2 F) hε₀ hε₁ F.hValueNonneg_5 F.hLe_2
  rw [subfieldZMod, zModEqSpanRange, ← hSLeUniv, ← sqrtLog_7] at hl
  have hlam : 0 < lam := by
    rw [F.hyps.univIdentity]
    have := F.hyps.valuePos_5
    have : (1 : ℝ) ≤ k := by exact_mod_cast F.hyps.k_pos
    positivity
  have hAlgebraMapNeZero : lam.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hlam).ne'
  have hP : spanRange IsSymmSubCondition n (toNNRealLam t lam e om) submoduleZMod_135 ⊞₂ spanRange IsSymmSubCondition n (toNNRealInProof_7 e om) submoduleZMod_136 =
      lam.toNNReal⁻¹ • (lam.toNNReal • (spanRange IsSymmSubCondition n (toNNRealLam t lam e om) submoduleZMod_135 ⊞₂ spanRange IsSymmSubCondition n (toNNRealInProof_7 e om) submoduleZMod_136)) := by
    rw [smul_smul, inv_mul_cancel₀ hAlgebraMapNeZero, one_smul]
  rw [hP, RadialMetricAction.distIdentity, NNReal.coe_inv, Real.coe_toNNReal _ hlam.le]
  have hl2Impl : lam⁻¹ ^ 2 * lam ^ 2 = 1 := by field_simp
  calc (lam⁻¹ * dist _ _) ^ 2 = lam⁻¹ ^ 2 * dist ((submoduleUniv p (onePointSubfield_3 p Y H' G)
        (toNNRealInProof_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 t e Y N' H' I₀ G) x).ringHomBound ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)))
        (lam.toNNReal • (spanRange IsSymmSubCondition n (toNNRealLam t lam e om) submoduleZMod_135 ⊞₂ spanRange IsSymmSubCondition n (toNNRealInProof_7 e om) submoduleZMod_136)) ^ 2 := by ring
    _ ≤ lam⁻¹ ^ 2 * (2 * (radius (submoduleUniv p (onePointSubfield_3 p Y H' G) (toNNRealInProof_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 t e Y N' H' I₀ G) x) ^ 2 -
        lam ^ 2 * (cardEqT p n (toNNRealLam t lam e om) (toNNRealLam t lam e om) + cardEqT p n (toNNRealInProof_7 e om) (toNNRealInProof_7 e om))) +
        40 * lam ^ 2 * (36 * M ^ 4) * (η + ε₁)) := by gcongr
    _ = _ := by linear_combination (1440 * M ^ 4 * (η + ε₁)) * hl2Impl

open Classical in
theorem distLePow_7 [NeZero H'] (F : SubmoduleZModLamOnePointData_2 IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η specCommRingCat_9 ζ) :
    (𝔼 x : Fin k → (Bool × Fin H') × G, if InjectiveClsCondition (onePointSubfield_3 p Y H' G) (onePointSubfield_4 p H' k) x then
        dist (lam.toNNReal⁻¹ • (submoduleUniv p (onePointSubfield_3 p Y H' G) (toNNRealInProof_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 t e Y N' H' I₀ G) x).ringHomBound ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)))
          (spanRange IsSymmSubCondition n (toNNRealLam t lam e om) submoduleZMod_135 ⊞₂ spanRange IsSymmSubCondition n (toNNRealInProof_7 e om) submoduleZMod_136) ^ 2 else 0) ≤
      10 ^ 6 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H') := by
  have hk3 := F.hk3
  have hlam : 0 < lam := by
    rw [F.hyps.univIdentity]
    have := F.hyps.valuePos_5
    have : (1 : ℝ) ≤ k := by exact_mod_cast F.hyps.k_pos
    positivity
  have hq0Impl : 0 ≤ η + ε₁ := by linarith [F.hη, F.hValueNonneg_5, F.hLe_2]
  have hptImpl : ∀ x : Fin k → (Bool × Fin H') × G,
      (if InjectiveClsCondition (onePointSubfield_3 p Y H' G) (onePointSubfield_4 p H' k) x then
        dist (lam.toNNReal⁻¹ • (submoduleUniv p (onePointSubfield_3 p Y H' G) (toNNRealInProof_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 t e Y N' H' I₀ G) x).ringHomBound
          ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) (spanRange IsSymmSubCondition n (toNNRealLam t lam e om) submoduleZMod_135 ⊞₂ spanRange IsSymmSubCondition n (toNNRealInProof_7 e om) submoduleZMod_136) ^ 2
        else 0) ≤
      2 * lam⁻¹ ^ 2 * (if InjectiveClsCondition (onePointSubfield_3 p Y H' G) (onePointSubfield_4 p H' k) x then
        radius (submoduleUniv p (onePointSubfield_3 p Y H' G) (toNNRealInProof_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 t e Y N' H' I₀ G) x) ^ 2 -
          lam ^ 2 * (cardEqT p n (toNNRealLam t lam e om) (toNNRealLam t lam e om) + cardEqT p n (toNNRealInProof_7 e om) (toNNRealInProof_7 e om)) else 0) +
      1440 * M ^ 4 * (η + ε₁) := by
    intro x
    split_ifs with hx
    · exact distLeLam_7 F x hx
    · rw [mul_zero, zero_add]
      exact mul_nonneg (by positivity) hq0Impl
  refine (Finset.expect_le_expect fun x _ => hptImpl x).trans ?_
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, Finset.expect_const Finset.univ_nonempty]
  have hmn := mul_le_mul_of_nonneg_left (lamBound_27 F) (by positivity : (0 : ℝ) ≤ 2 * lam⁻¹ ^ 2)
  have hl2Impl : lam⁻¹ ^ 2 * lam ^ 2 = 1 := by field_simp
  have hδ1 : δ ≤ 1 := by nlinarith [F.hδ1, F.hValueNonneg]
  have hAddIdentity_46 : η + ε₁ ≤ δ := by nlinarith [F.hAddLePow, F.hη, F.hValueNonneg_4, F.hValueNonneg]
  have hX : δ ≤ δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H' := by
    have h1 := F.hValueNonneg_2
    have h2 : 0 ≤ 1 / t := by have := F.ht; positivity
    have h3 : 0 ≤ 1 / (k : ℝ) := by positivity
    have h4 : 0 ≤ (k : ℝ) ^ 3 / H' := by positivity
    linarith
  have varsX_2 : 0 ≤ M ^ 4 := by positivity
  have extInProof_17 : 0 ≤ M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H') :=
    mul_nonneg varsX_2 (F.hValueNonneg.trans hX)
  have he : 2 * lam⁻¹ ^ 2 * (10 ^ 5 * lam ^ 2 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H')) =
      2 * 10 ^ 5 * (M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H')) := by
    linear_combination (2 * 10 ^ 5 * (M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H'))) * hl2Impl
  have hq : M ^ 4 * (η + ε₁) ≤ M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 / H') :=
    mul_le_mul_of_nonneg_left (hAddIdentity_46.trans hX) varsX_2
  nlinarith

theorem distLePow_5 (F : SubmoduleZModLamOnePointData_2 IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η specCommRingCat_9 ζ)
    (x : Fin k → (Bool × Fin H') × G) :
    dist (lam.toNNReal⁻¹ • (submoduleUniv p (onePointSubfield_3 p Y H' G) (toNNRealInProof_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 t e Y N' H' I₀ G) x).ringHomBound ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)))
      (spanRange IsSymmSubCondition n (toNNRealLam t lam e om) submoduleZMod_135 ⊞₂ spanRange IsSymmSubCondition n (toNNRealInProof_7 e om) submoduleZMod_136) ≤ 20 * M ^ 2 := by
  classical
  have hlam : 0 < lam := by
    rw [F.hyps.univIdentity]
    have := F.hyps.valuePos_5
    have : (1 : ℝ) ≤ k := by exact_mod_cast F.hyps.k_pos
    positivity
  have ht := F.hyps.valuePos_5
  have hM := F.hM
  have hSLeUniv : radius ((submoduleUniv p (onePointSubfield_3 p Y H' G) (toNNRealInProof_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 t e Y N' H' I₀ G) x).ringHomBound
      ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) ≤ k * (8 * t * M ^ 2) := by
    unfold submoduleUniv
    rw [submoduleIdentity_2]
    refine (sumBound_5 p _ _ _).trans ((Finset.sum_le_card_nsmul _ _ (8 * t * M ^ 2) fun v _ => ?_).trans ?_)
    · split_ifs
      · exact powBoundInProof_70 F _
      · rw [valueEqZero_8]
        positivity
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
  have htriImpl := dist_triangle (lam.toNNReal⁻¹ • (submoduleUniv p (onePointSubfield_3 p Y H' G)
    (toNNRealInProof_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 t e Y N' H' I₀ G) x).ringHomBound ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) 0
    (spanRange IsSymmSubCondition n (toNNRealLam t lam e om) submoduleZMod_135 ⊞₂ spanRange IsSymmSubCondition n (toNNRealInProof_7 e om) submoduleZMod_136)
  rw [dist_comm 0] at htriImpl
  have h1 : dist (lam.toNNReal⁻¹ • (submoduleUniv p (onePointSubfield_3 p Y H' G)
      (toNNRealInProof_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 t e Y N' H' I₀ G) x).ringHomBound ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) 0 ≤ 8 * M ^ 2 := by
    change radius _ ≤ _
    rw [valuationIdentity_3, NNReal.coe_inv, Real.coe_toNNReal _ hlam.le]
    have h8Impl : lam⁻¹ * (k * (8 * t * M ^ 2)) = 8 * M ^ 2 := by
      rw [F.hyps.univIdentity]
      have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast F.hyps.k_pos
      have : (k : ℝ) ≠ 0 := by linarith
      field_simp
    calc lam⁻¹ * radius _ ≤ lam⁻¹ * (k * (8 * t * M ^ 2)) := by gcongr
      _ = 8 * M ^ 2 := h8Impl
  have h2 : dist (spanRange IsSymmSubCondition n (toNNRealLam t lam e om) submoduleZMod_135 ⊞₂ spanRange IsSymmSubCondition n (toNNRealInProof_7 e om) submoduleZMod_136) 0 ≤ 6 * M ^ 2 := spanRangeLePow_2 F
  have : 0 ≤ M ^ 2 := by positivity
  linarith

end ZeroFreeHalfPlane
