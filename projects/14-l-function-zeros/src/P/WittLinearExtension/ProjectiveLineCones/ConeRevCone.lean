module

public import P.WittLinearExtension.TeichmullerWords.EvalEqZero
public import P.ResidueGeometry.FiltrationSystems.WittVectorLow
import P.ResidueConePoints.ProfileSpans.OfBlowupDataOfSeq
import P.WittLinearExtension.TeichmullerFibres.AddIdentity
import P.PrimeDigitModels.WeightApproximation.MeasurePrimeIdentity
import P.LogMeasureWeights.ConePointAverages.SumEqCard
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixDerivationCondition
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.NsmulLeNsmulLeftMeasurableSetTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ}
  {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}

open Classical in
def coneRevCone_3 (U : Set ℝ) (a : FinSignTypeAttributeData r) (Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)) (v₁ v₂ : OnePoint (ZMod p))
    (ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier) (v : OnePoint (ZMod p)) : W.M.F :=
  if v = v₁ ∨ v = v₂ then coneRev S n (coneInProof_6 r n (gam U)) Z (ℓ v) else coneRev S n a Z (ℓ v)

private theorem measurableConstLeRfl_2 : MeasurableConditionCondition n (0 : FinSignTypeAttributeData r) := fun _ =>
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

omit [W.IsDense] in
private theorem submoduleMatrix_186 : SubmoduleMatrixSubmoduleSize (0 : W.M.F) := ⟨∅, ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 _⟩

private theorem coneRevEqZero_4 (hZImpl : IsUniformLocal Z) (v : SpecAlgebraicClosureCarrier) : coneRev S n (0 : FinSignTypeAttributeData r) Z v = 0 := by
  have h0 : (0 : FinSignTypeAttributeData r) = (0 : ℝ≥0) • (0 : FinSignTypeAttributeData r) := (_root_.zero_smul ℝ≥0 (0 : FinSignTypeAttributeData r)).symm
  rw [h0, coneRevEq S measurableConstLeRfl_2 0 hZImpl v, RadialMetricAction.valueEqZero_3]

private theorem coneRevEqZero_3 (b : FinSignTypeAttributeData r) : coneRev_3 p n (0 : FinSignTypeAttributeData r) b = 0 := by
  simp [coneRev_3, coneInProof_3, ZeroFreeHalfPlane.Cone.cardEqT, ZeroFreeHalfPlane.aevalEqRange, weightInner]

private theorem measurableCondition_38 {f : ℕ → ℝ → ℝ≥0} (hf : ZeroFreeHalfPlane.MeasurableCondition n f) (k : ℕ) : ZeroFreeHalfPlane.MeasurableCondition n (k • f) := by
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0 k f]
  exact ZeroFreeHalfPlane.ToNNRealLeIffLeCoeMeasurableRealToTheory.measurableCondition_2 hf _

private theorem coneEqRange {U : Set ℝ} (hUI : U ⊆ windowRange p) {f : ℕ → ℝ → ℝ≥0} (hfU : ∀ j, ∀ μ ∉ U, f j μ = 0)
    (c : ℕ) :
    ZeroFreeHalfPlane.Cone.cardEqT p n (c • ZeroFreeHalfPlane.Cone.coneInProof_2 n (gam U)) f =
      c * ∑ j ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (f j)) (ZeroFreeHalfPlane.aevalEqRange p fun μ => μ.toNNReal) := by
  unfold ZeroFreeHalfPlane.Cone.cardEqT
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j < n := Finset.mem_range.mp hj
  unfold weightInner
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, ZeroFreeHalfPlane.Cone.coneInProof_2, hjn, ↓reduceIte, ZeroFreeHalfPlane.aevalEqRange, Set.indicator, gam]
  by_cases hμU : μ ∈ U
  · have hMvPolynomialIdentity_16 : μ ∈ windowRange p := hUI hμU
    simp only [hμU, hMvPolynomialIdentity_16, ↓reduceIte, nsmul_eq_mul]
    push_cast
    ring
  · simp only [hμU, ↓reduceIte, hfU j μ hμU, _root_.smul_zero]
    split_ifs <;> simp

open Classical in
theorem cardLeMatrix_14 (hW : ZeroFreeHalfPlane.IooCondition) (hn : 1 ≤ n) (hZImpl : IsUniformLocal Z) {U : Set ℝ} (hUo : IsOpen U)
    (hUI : U ⊆ windowRange p) {lam : ℝ≥0} (gam_15 : SubringLamCondition p (gam U) lam) {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a)
    (haI : CastSuccSuccCondition p a) (hagImpl : CastSuccSuccCondition_2 p (fun μ => μ.toNNReal) a) (haU : ∀ i j, ∀ μ ∉ U, a i j μ = 0)
    {v₁ v₂ : OnePoint (ZMod p)} (h₁₂ : v₁ ≠ v₂) {K : Finset (OnePoint (ZMod p))} (h₁ : v₁ ∉ K)
    (h₂ : v₂ ∉ K) (ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier) (hℓ : ∀ v, (ℓ v).idealInclusion p = v) (s : OnePoint (ZMod p)) :
    (K.card : ℝ) * radius (coneRev S n a Z (ℓ s)) ^ 2 + conePairing (coneAevalIdentity S n (submoduleInProof_86 r n (gam U)) Z 0) (coneRev S n a Z (ℓ s)) ≤
      conePairing (fibZMod p (insert v₁ (insert v₂ K)) (coneRevCone_3 S U a Z v₁ v₂ ℓ) s) (coneRev S n a Z (ℓ s)) := by
  classical
  have measurableSetInProof_34 : MeasurableSet U := hUo.measurableSet
  have hB : ZeroFreeHalfPlane.MeasurableCondition n (ZeroFreeHalfPlane.Cone.coneInProof_2 n (gam U)) :=
    ZeroFreeHalfPlane.Cone.AntitoneNatOfSuccLeHantiTheory.measurableConditionGam hW measurableSetInProof_34 hUI le_rfl
  have hUT : MeasurableConditionCondition n (coneInProof_6 r n (gam U)) := fun _ => measurableCondition_38 hB _
  have hNormLeT_2 : MeasurableConditionCondition n (submoduleInProof_86 r n (gam U)) := fun _ => measurableCondition_38 hB _
  have hConeEqBy_2 : UnivFilterCondition_2 p (coneInProof_6 r n (gam U)) := by
    intro i j μ _
    simp only [coneInProof_6, Pi.smul_apply, Fin.val_castSucc, Fin.val_succ]
    exact nsmul_le_nsmul_left (by positivity) (by omega)
  let y : OnePoint (ZMod p) → FinSignTypeAttributeData r := fun v => if v = v₁ ∨ v = v₂ then coneInProof_6 r n (gam U) else a
  have hy : ∀ v, MeasurableConditionCondition n (y v) := fun v => by
    dsimp only [y]; split_ifs
    · exact hUT
    · exact ha
  have hMatrixBound : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ windowRange p, (∃ i' l', a i' l' μ ≠ 0) →
      y v i.castSucc l μ ≤ y v i.succ l μ + μ.toNNReal := by
    intro v i l μ hμ hNeInProof
    dsimp only [y]
    split_ifs
    · have hμU : μ ∈ U := by
        by_contra h
        obtain ⟨i', l', h'⟩ := hNeInProof
        exact h' (haU i' l' μ h)
      simp only [coneInProof_6, Pi.smul_apply, Fin.val_castSucc, Fin.val_succ]
      have hb : ZeroFreeHalfPlane.Cone.coneInProof_2 n (gam U) l μ ≤ μ.toNNReal := by
        unfold ZeroFreeHalfPlane.Cone.coneInProof_2
        split_ifs
        · simp [gam, hμU]
        · simp
      have hi := i.isLt
      have hr : r - (i : ℕ) = (r - ((i : ℕ) + 1)) + 1 := by omega
      rw [hr, succ_nsmul]
      exact add_le_add le_rfl hb
    · exact hagImpl i l μ hμ
  have hEqInProof_57 : ∀ v, ℓ v = none → UnivFilterCondition_2 p (y v) := fun v _ => by
    dsimp only [y]; split_ifs
    · exact hConeEqBy_2
    · exact haI.1
  have key := coneLeMatrix_2 S hW hn hZImpl ha haI (insert v₁ (insert v₂ K)) y (fun _ => (0 : FinSignTypeAttributeData r)) hy
    (fun _ => measurableConstLeRfl_2) (fun _ _ _ _ _ => le_rfl) hMatrixBound ℓ ℓ hℓ hℓ hEqInProof_57 (fun _ => (0 : W.M.F))
    (fun _ => submoduleMatrix_186) (ℓ s)
  have hSLeUniv : fibZMod p (insert v₁ (insert v₂ K))
      (fun v => coneRev S n (y v) Z (ℓ v) ⊞₂ coneRev S n (0 : FinSignTypeAttributeData r) Z (ℓ v) ⊞₂ (0 : W.M.F)) ((ℓ s).idealInclusion p) =
      fibZMod p (insert v₁ (insert v₂ K)) (coneRevCone_3 S U a Z v₁ v₂ ℓ) s := by
    rw [hℓ s]
    congr 1
    funext v
    simp only [coneRevEqZero_4 S hZImpl, RadialMetricAction.boxEqTop, coneRevCone_3, y]
    split_ifs <;> rfl
  refine le_trans ?_ (key.trans_eq (congrArg (fun x => conePairing x (coneRev S n a Z (ℓ s))) hSLeUniv))
  set A := coneRev S n a Z (ℓ s) with hAEqAdd
  have hA : radius A ^ 2 = coneInProof_3 p n a a := by
    rw [← RadialMetricAction.matrixEqPow]; exact matrixIdentity_32 S ha ha hZImpl (ℓ s)
  have hV : conePairing (coneAevalIdentity S n (submoduleInProof_86 r n (gam U)) Z 0) A = coneInProof_3 p n (submoduleInProof_86 r n (gam U)) a := by
    have e : coneAevalIdentity S n (submoduleInProof_86 r n (gam U)) Z 0 = coneRev S n (submoduleInProof_86 r n (gam U)) Z (ℓ s) := by
      rw [coneIdentity_7 S hNormLeT_2 (fun _ => rfl) hZImpl (ℓ s)]
      exact coneIdentity_7 S hNormLeT_2 (fun _ => rfl) hZImpl (some 0)
    rw [e]; exact matrixIdentity_32 S hNormLeT_2 ha hZImpl (ℓ s)
  let Dg : Fin (r + 1) → ℝ := fun i =>
    ∑ j ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a i j)) (ZeroFreeHalfPlane.aevalEqRange p fun μ => μ.toNNReal)
  have hUg : coneInProof_3 p n (coneInProof_6 r n (gam U)) a = ∑ i : Fin (r + 1), ((r - (i : ℕ) : ℕ) : ℝ) * Dg i :=
    Finset.sum_congr rfl fun i _ => coneEqRange hUI (fun j μ hμ => haU i j μ hμ) _
  have hVg : coneInProof_3 p n (submoduleInProof_86 r n (gam U)) a = ∑ i : Fin (r + 1), (r : ℝ) * Dg i :=
    Finset.sum_congr rfl fun i _ => coneEqRange hUI (fun j μ hμ => haU i j μ hμ) _
  have torsionPoints : matrixZModRange p n a = 2 * ∑ i, matrixZMod r i * Dg i := rfl
  have hCombIdentity : 2 * ∑ i : Fin (r + 1), ((r - (i : ℕ) : ℕ) : ℝ) * Dg i - 2 * ∑ i, matrixZMod r i * Dg i =
      ∑ i : Fin (r + 1), (r : ℝ) * Dg i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
    rw [Nat.cast_sub hi]
    unfold matrixZMod
    ring
  have hm₁ : v₁ ∉ insert v₂ K := by simp [h₁₂, h₁]
  have hy1 : y v₁ = coneInProof_6 r n (gam U) := ite_eq_left (Or.inl rfl)
  have hy2 : y v₂ = coneInProof_6 r n (gam U) := ite_eq_left (Or.inr rfl)
  have hIsIntegralIdentity : ∀ v ∈ K, coneInProof_3 p n (y v) a + coneRev_3 p n (0 : FinSignTypeAttributeData r) a = coneInProof_3 p n a a := fun v hvImpl => by
    have hv1 : v ≠ v₁ := fun e => h₁ (e ▸ hvImpl)
    have hv2Impl : v ≠ v₂ := fun e => h₂ (e ▸ hvImpl)
    have hya : y v = a := ite_eq_right (by rintro (h | h) <;> contradiction)
    rw [hya, coneRevEqZero_3, add_zero]
  show (K.card : ℝ) * radius A ^ 2 + conePairing (coneAevalIdentity S n (submoduleInProof_86 r n (gam U)) Z 0) A ≤
    ∑ v ∈ insert v₁ (insert v₂ K), (coneInProof_3 p n (y v) a + coneRev_3 p n (0 : FinSignTypeAttributeData r) a) - matrixZModRange p n a
  rw [Finset.sum_insert hm₁, Finset.sum_insert h₂, Finset.sum_congr rfl hIsIntegralIdentity, Finset.sum_const,
    nsmul_eq_mul, hy1, hy2, coneRevEqZero_3, add_zero, hA, hV, hVg, hUg, torsionPoints]
  linarith [hCombIdentity]

end ArtinLSeries.ProjectiveLineCones.NsmulLeNsmulLeftMeasurableSetTheory
