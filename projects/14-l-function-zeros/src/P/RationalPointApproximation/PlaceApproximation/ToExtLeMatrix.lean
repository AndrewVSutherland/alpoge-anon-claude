module

public import P.RationalPointApproximation.PlaceApproximation.IndepCondition
public import P.RationalPointApproximation.PlaceApproximation.InrIdentity2
public import P.RationalPointApproximation.PlaceApproximation.MatrixBound
public import P.RationalPointApproximation.PlaceApproximation.DisjointUnionRight
public import P.RationalPointApproximation.PlaceApproximation.DisjointBiUnionLeftDisjoint

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.PlaceApproximation.ClosedImpl
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {p : valuationSubringInProof L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace IndepCondition

theorem toExtLeMatrix (U : IndepCondition h p ℓ A ρ o) (hρ : 1 ≤ ρ) {γ : ℝ}
    (hγ : 2 * ρ * ((ρ + U.θ + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
      5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
      (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + 10 * U.θ * (ρ + U.θ + 1)) ≤ γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ SingleLieSubalgebraCases h.toExt ℓ o → ∀ z w : h.W.M.F, MatrixDerivationCondition h.toExt ρ z →
      MatrixDerivationCondition h.toExt ρ w → OrderDualCondition h.toExt {y} {z, w} → ∀ o' : ℝ, 0 ≤ o' → subringPadicAlgCl h.toExt ρ o' w →
        conePairing (U.s.toExtInProof_2.polynomialIdentity (y ⊞₂ z)) (U.s.toExtInProof_2.polynomialIdentity w) ≤ conePairing (U.s.toExtInProof_2.polynomialIdentity z) (U.s.toExtInProof_2.polynomialIdentity w) + γ + 3 * ρ * o' := by
  intro y u hyuImpl z w hz hw hap o' ho' hrgImpl
  have hToExt_5 := hyuImpl
  obtain ⟨hSubtypeDistinct_2, -, i, g, hHKK_2, -⟩ := hToExt_5
  have hy0 : y.firstMoment = 0 := hSubtypeDistinct_2
  have hyg : dist y (g • (ℓ i).1) ≤ o := hHKK_2
  have hθ : 0 < U.θ := U.hValuePos_15
  have hmM : totalRank (h.W.M.Sub Unit) = 1 := U.s.toExtInProof_2.surjectiveIffValuation.totalRank_eq_one
  have hΛ : U.s.mvPolynomialEqAeval ∈ (PairCondition.subInProof_54 (h.detEqFromCols p)).relationGt (artinLSeries_12 h.toExt U.r') U.s.mvPolynomialEqAeval 2 := by
    simp [MetricSpaceStepConditionConcaveOn.relationGt]
  have he : 0 ≤ U.e := by
    have := U.intermediateFieldAlgebraicNumbers.subBound_2 _ hΛ _ (U.mem i).1
    simpa only [MetricSpaceStepConditionConcaveOn.mvPolynomialInProof_4, sub_self] using this
  have hε : 0 ≤ U.ε := (abs_nonneg _).trans (U.intermediateFieldAlgebraicNumbers.hSubBound _ hΛ _ (U.mem i).2.2.2)
  have hr : 0 ≤ U.r := (valueNonneg _).trans (U.polynomialMvPolynomial_10.1 _ (U.mem i).1).2
  have hκ := U.hValueNonneg_3
  have ht : (0 : ℝ) < U.t := by exact_mod_cast U.valuePos_5
  have hpos : 0 < ρ + U.θ := by linarith
  have hNeInProof : ρ + U.θ ≠ 0 := hpos.ne'
  set B : ℝ := (ρ + U.θ + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
      5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
      (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) with hB
  have hB0 : 0 ≤ B := by
    have t1 : 0 ≤ (ρ + U.θ + U.r) ^ 2 / (2 * U.t) := by positivity
    have t3Impl : 0 ≤ 5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr) (Real.sqrt_nonneg _))
        (Real.rpow_nonneg (by linarith) _)
    have ltOfLeOfNeSubAddCancel : 0 ≤ (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    rw [hB]; linarith
  have h9Impl : 0 ≤ 9 * U.θ * (ρ + U.θ + 1) := mul_nonneg (mul_nonneg (by norm_num) hθ.le) (by linarith)
  set c : ℝ := B + 9 * U.θ * (ρ + U.θ + 1) with hc
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  try rw [← hB] at hγ
  clear_value c B
  have hny : radius y ≤ ρ + U.θ := by
    have h1 : radius y ≤ dist y (g • (ℓ i).1) + radius (g • (ℓ i).1) := by unfold radius; exact dist_triangle _ _ _
    have h2 : radius (g • (ℓ i).1) = radius (ℓ i).1 := ArtinLSeries.LamDenseIsDenseLamData.PeelDisjointOfSubsetRightTheory.distSmulHgEq (h := h.toExt) g _
    have h3 : radius (ℓ i).1 ≤ dist (ℓ i).1 (U.hMap_8 i).1 + radius (U.hMap_8 i).1 := by
      unfold radius; exact dist_triangle _ _ _
    have h4 := (U.isOpenMemTarget i).1
    have h5 := (U.norm_le i).1
    rw [dist_comm] at h4
    linarith
  set t : ℝ≥0 := ⟨ρ / (ρ + U.θ), div_nonneg (by linarith) hpos.le⟩ with htdef
  set s : ℝ≥0 := ⟨U.θ / (ρ + U.θ), div_nonneg hθ.le hpos.le⟩ with hsdef
  have htsImpl : t + s = 1 := by
    apply NNReal.eq
    show ρ / (ρ + U.θ) + U.θ / (ρ + U.θ) = (1 : ℝ)
    rw [← add_div, div_self hNeInProof]
  set y' : h.W.M.F := t • y with hy'
  have hyyImpl : y' ⊞₂ s • y = y := by rw [hy', addIdentity_5, htsImpl, one_smul]
  have hdy : dist y y' ≤ U.θ := by
    have e := distIdentity_4 y' (s • y)
    rw [hyyImpl, valuationIdentity_3] at e
    rw [dist_comm, e]
    show U.θ / (ρ + U.θ) * radius y ≤ U.θ
    calc U.θ / (ρ + U.θ) * radius y ≤ U.θ / (ρ + U.θ) * (ρ + U.θ) :=
          mul_le_mul_of_nonneg_left hny (div_nonneg hθ.le hpos.le)
      _ = U.θ := by field_simp
  have hPowLePowIffLeftIdentity : radius y' ≤ ρ := by
    rw [hy', valuationIdentity_3]
    show ρ / (ρ + U.θ) * radius y ≤ ρ
    calc ρ / (ρ + U.θ) * radius y ≤ ρ / (ρ + U.θ) * (ρ + U.θ) :=
          mul_le_mul_of_nonneg_left hny (div_nonneg (by linarith) hpos.le)
      _ = ρ := by field_simp
  set A' : ℝ≥0 := ρ.toNNReal with hA'
  have hA : (A' : ℝ) = ρ := Real.coe_toNNReal _ (by linarith)
  set wbImpl : h.W.M.F := w.truncate A' with toExtInProof_27
  have hwb : L2Filtration.LowStepFtopData wbImpl ρ := by have := L2Filtration.lowIteEqLeft w A'; rwa [hA] at this
  obtain ⟨z', hMonoLeMaxLeft_2, hMonoLeMaxLeft_4⟩ := hrgImpl
  have hDistBound_9 : dist w wbImpl ≤ o' := (distBound_41 A' w z' (by rwa [hA])).trans hMonoLeMaxLeft_4
  have hToExt_8 : radius wbImpl ≤ ρ := hwb.filterLeB (by linarith) hmM.le
  have spanUniv_33 : (y ⊞₂ z).firstMoment = z.firstMoment := by rw [L2Filtration.addIdentity, hy0, hz.1, zero_add]
  have hIoiIdentity_2 := ToExtBlockTheory.matrixBound_44 U.s.toExtInProof_2 (x := y ⊞₂ z) (z := z) (w := wbImpl) (by linarith) hwb spanUniv_33 hc0
    (fun a => by
      have e : wbImpl.step a = if a ≤ -(A' : ℝ) then ⊤ else if a ≤ (A' : ℝ) then w.step a else ⊥ := rfl
      rw [e]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (ToExtBlockTheory.polynomialIdentity_2 U hρ (le_of_eq (by rw [hc, hB])) y u hyuImpl z w hz hap a))
      · exact Or.inr (Or.inl rfl))
  have hToExtIdentity_7 : ∀ x, radius (U.s.toExtInProof_2.polynomialIdentity x) = radius x := fun x => (U.s.toExtInProof_2.res.resIdentity_2 x).2
  have hDistIdentity_27 : ∀ x x', dist (U.s.toExtInProof_2.polynomialIdentity x) (U.s.toExtInProof_2.polynomialIdentity x') ≤ dist x x' :=
    fun x x' => U.s.toExtInProof_2.res.distBound_9 x x'
  have hd1Impl : dist (U.s.toExtInProof_2.polynomialIdentity (y ⊞₂ z)) (U.s.toExtInProof_2.polynomialIdentity (y' ⊞₂ z)) ≤ U.θ := by
    refine (hDistIdentity_27 _ _).trans ((distBound _ _ _ _).trans ?_)
    rw [dist_self, add_zero]; exact hdy
  have distInProof_16 : dist (U.s.toExtInProof_2.polynomialIdentity w) (U.s.toExtInProof_2.polynomialIdentity wbImpl) ≤ o' := (hDistIdentity_27 _ _).trans hDistBound_9
  have hLogEqRpowNonneg : radius (y' ⊞₂ z) ≤ 2 * ρ := by
    have hb : radius (y' ⊞₂ z) ≤ radius y' + radius z := by
      have := distBound y' z 0 0
      rwa [boxEqTop] at this
    linarith [hz.2]
  have l1 := ZeroFreeHalfPlane.matrixLeDist (U.s.toExtInProof_2.polynomialIdentity (y ⊞₂ z)) (U.s.toExtInProof_2.polynomialIdentity (y' ⊞₂ z)) (U.s.toExtInProof_2.polynomialIdentity w)
  have l2Impl := ZeroFreeHalfPlane.matrixLeDist (U.s.toExtInProof_2.polynomialIdentity w) (U.s.toExtInProof_2.polynomialIdentity wbImpl) (U.s.toExtInProof_2.polynomialIdentity (y' ⊞₂ z))
  have expLeNorm := ZeroFreeHalfPlane.matrixLeDist (U.s.toExtInProof_2.polynomialIdentity (y' ⊞₂ z)) (U.s.toExtInProof_2.polynomialIdentity (y ⊞₂ z)) (U.s.toExtInProof_2.polynomialIdentity wbImpl)
  have addBound_3 := ZeroFreeHalfPlane.matrixLeDist (U.s.toExtInProof_2.polynomialIdentity wbImpl) (U.s.toExtInProof_2.polynomialIdentity w) (U.s.toExtInProof_2.polynomialIdentity z)
  rw [hToExtIdentity_7] at l1 l2Impl expLeNorm addBound_3
  rw [matrixIdentity (U.s.toExtInProof_2.polynomialIdentity w) (U.s.toExtInProof_2.polynomialIdentity (y' ⊞₂ z)),
    matrixIdentity (U.s.toExtInProof_2.polynomialIdentity wbImpl) (U.s.toExtInProof_2.polynomialIdentity (y' ⊞₂ z))] at l2Impl
  rw [matrixIdentity (U.s.toExtInProof_2.polynomialIdentity wbImpl) (U.s.toExtInProof_2.polynomialIdentity z), matrixIdentity (U.s.toExtInProof_2.polynomialIdentity w) (U.s.toExtInProof_2.polynomialIdentity z)] at addBound_3
  have p1 : dist (U.s.toExtInProof_2.polynomialIdentity (y ⊞₂ z)) (U.s.toExtInProof_2.polynomialIdentity (y' ⊞₂ z)) * radius w ≤ U.θ * ρ :=
    mul_le_mul hd1Impl hw.2 (valueNonneg _) hθ.le
  have p2 : dist (U.s.toExtInProof_2.polynomialIdentity w) (U.s.toExtInProof_2.polynomialIdentity wbImpl) * radius (y' ⊞₂ z) ≤ o' * (2 * ρ) :=
    mul_le_mul distInProof_16 hLogEqRpowNonneg (valueNonneg _) ho'
  have p3Impl : dist (U.s.toExtInProof_2.polynomialIdentity (y' ⊞₂ z)) (U.s.toExtInProof_2.polynomialIdentity (y ⊞₂ z)) * radius wbImpl ≤ U.θ * ρ := by
    rw [dist_comm]; exact mul_le_mul hd1Impl hToExt_8 (valueNonneg _) hθ.le
  have primrecGt : dist (U.s.toExtInProof_2.polynomialIdentity wbImpl) (U.s.toExtInProof_2.polynomialIdentity w) * radius z ≤ o' * ρ := by
    rw [dist_comm]; exact mul_le_mul distInProof_16 hz.2 (valueNonneg _) ho'
  have hLe_99 : U.θ * ρ ≤ ρ * U.θ * (ρ + U.θ + 1) := by nlinarith
  have hγ' : 2 * ρ * c + 2 * (U.θ * ρ) ≤ γ := by
    have : 2 * ρ * c = 2 * ρ * (B + 10 * U.θ * (ρ + U.θ + 1)) - 2 * (ρ * U.θ * (ρ + U.θ + 1)) := by
      rw [hc]; ring
    linarith only [this, hγ, hLe_99]
  linarith only [l1, l2Impl, expLeNorm, addBound_3, p1, p2, p3Impl, primrecGt, hIoiIdentity_2, hγ']

end IndepCondition

end ArtinLSeries.PlaceApproximation
