module

public import P.ResidueConePoints.ProfileSpans.IntermediateFieldGt
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
import P.ResidueConePoints.ProfileSpans.OfBlowupDataOfSeq
import P.ResidueConePoints.ProfileSpans.SqrtBound
import P.ResidueConePoints.ProfileSpans.ValuePos
import P.WittLinearExtension.TeichmullerFibres.MatrixZMod
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.IsSaturatedImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}

variable {r m k : ℕ}

theorem aevalIdentity_645 {R : Type*} [CommRing R] (hmkImpl : m + k = r) (Z : Fin (r + 1) → R) (s : R) (i : Fin (m + 1)) :
    (((k + (i : ℕ)).choose k : ℕ) : R) * aevalIdentity_6 s Z ⟨k + (i : ℕ), by have := i.isLt; omega⟩ =
      aevalIdentity_6 s (intermediateFieldGt r k m Z) i := by
  subst hmkImpl
  classical
  set frameInProof_34 : ℕ → R := fun l => if h : l < m + k + 1 then Z ⟨l, h⟩ else 0 with isNilpotentInProof_22
  have key1Impl : ∀ (j : ℕ) (hj : j < m + k + 1), aevalIdentity_6 s Z ⟨j, hj⟩ =
      ∑ l ∈ Finset.range (m + k + 1), ((l.choose j : ℕ) : R) * s ^ (l - j) * frameInProof_34 l := by
    intro j hj
    simp only [aevalIdentity_6, Matrix.mulVec, dotProduct, matrixInProof_53]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [isNilpotentInProof_22, dif_pos l.isLt, Fin.eta]
  have key2Impl : aevalIdentity_6 s (intermediateFieldGt (m + k) k m Z) i =
      ∑ x ∈ Finset.range (m + 1), ((x.choose (i : ℕ) : ℕ) : R) * s ^ (x - i) *
        ((((x + k).choose k : ℕ) : R) * frameInProof_34 (x + k)) := by
    simp only [aevalIdentity_6, Matrix.mulVec, dotProduct, matrixInProof_53]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : (l : ℕ) + k ≤ m + k := by omega
    have h2 : (l : ℕ) + k < m + k + 1 := by omega
    simp only [intermediateFieldGt, isNilpotentInProof_22, dif_pos h1, dif_pos h2]
  have hc : ∀ x : ℕ, (k + (i : ℕ)).choose k * (k + x).choose (k + (i : ℕ)) = x.choose i * (k + x).choose k := by
    intro x
    by_cases hix : (i : ℕ) ≤ x
    · have h := Nat.choose_mul (n := k + x) (k := k + (i : ℕ)) (s := k) (by omega)
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at h
      rw [mul_comm, h, mul_comm]
    · rw [Nat.choose_eq_zero_of_lt (by omega : k + x < k + (i : ℕ)), Nat.choose_eq_zero_of_lt (by omega : x < (i : ℕ))]
      simp
  rw [key1Impl (k + (i : ℕ)) (by omega), key2Impl, show m + k + 1 = k + (m + 1) by ring, Finset.sum_range_add,
    Finset.sum_eq_zero (fun l hl => by
      rw [Finset.mem_range] at hl
      rw [Nat.choose_eq_zero_of_lt (by omega : l < k + (i : ℕ))]
      simp), zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Nat.add_sub_add_left, show x + k = k + x from add_comm x k]
  have hcR : (((k + (i : ℕ)).choose k : ℕ) : R) * (((k + x).choose (k + (i : ℕ)) : ℕ) : R) =
      ((x.choose (i : ℕ) : ℕ) : R) * (((k + x).choose k : ℕ) : R) := by rw [← Nat.cast_mul, ← Nat.cast_mul, hc x]
  linear_combination (s ^ (x - (i : ℕ)) * frameInProof_34 (k + x)) * hcR

theorem aevalIdentityZModGt (hpr : r < p) (hmkImpl : m + k = r) {a : FinSignTypeAttributeData m} (ha : MeasurableConditionCondition n a)
    {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) (v : ℤ) :
    coneAevalIdentity S n (centerInvariantNeNoneIffExists r k a) Z v = coneAevalIdentity S n a (fun ω => intermediateFieldGt r k m (Z ω)) v := by
  subst hmkImpl
  classical
  have hFu : IsUniformLocal fun ω => aevalIdentity_6 (v : ZMod (p ^ n)) (Z ω) := ProjectiveLineCones.PrimeCharPCondition_5.aevalIdentityGt hZImpl _
  obtain ⟨ℒ, coneInProof_45, hmem, -, -⟩ := S.matrixEqZero_5 (E := fun α ω => aevalIdentity_6 (v : ZMod (p ^ n)) (Z ω) α) hFu
  let i : Fin (m + 1) ↪ Fin (m + k + 1) :=
    ⟨fun l => ⟨k + (l : ℕ), by omega⟩, fun a b h => by simpa [Fin.ext_iff] using h⟩
  have hi : ∀ l, ((i l : Fin (m + k + 1)) : ℕ) = k + l := fun l => rfl
  have hlowImpl : ∀ α : Fin (m + k + 1), (α : ℕ) < k → centerInvariantNeNoneIffExists (m + k) k a α = 0 := by
    intro α hα
    funext j μ
    simp only [centerInvariantNeNoneIffExists]
    rw [dif_neg (fun h => absurd h.1 (by omega))]
    rfl
  have hAddBound_17 : ∀ α : Fin (m + k + 1), (hα : k ≤ (α : ℕ)) →
      centerInvariantNeNoneIffExists (m + k) k a α = a ⟨(α : ℕ) - k, by omega⟩ := by
    intro α hα
    funext j μ
    simp only [centerInvariantNeNoneIffExists]
    rw [dif_pos ⟨hα, by omega⟩]
  have hu : ∀ α, ZeroFreeHalfPlane.spanRange S n (centerInvariantNeNoneIffExists (m + k) k a α) (fun ω => aevalIdentity_6 (v : ZMod (p ^ n)) (Z ω) α) ∈ ℒ := by
    intro α
    by_cases hα : k ≤ (α : ℕ)
    · rw [hAddBound_17 α hα]; exact hmem α _ (ZeroFreeHalfPlane.Cone.coneSpanRange S (ha _))
    · rw [hlowImpl α (by omega), ZeroFreeHalfPlane.Cone.valueEqZero_37 S (ProjectiveLineCones.PrimeCharPCondition_5.coordGt hFu α)]; exact coneInProof_45.zero
  simp only [coneAevalIdentity, ZeroFreeHalfPlane.Cone.lNeCard]
  rw [coneInProof_45.spanIdentity_19 i hu ?_]
  · refine spanIdentity fun l _ => ?_
    have hplImpl : centerInvariantNeNoneIffExists (m + k) k a (i l) = a l := by
      rw [hAddBound_17 (i l) (by rw [hi]; omega)]
      exact congrArg a (Fin.ext (by simp only [hi]; omega))
    have hcop : Nat.Coprime ((k + (l : ℕ)).choose k) (p ^ n) := by
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, (Fact.out : p.Prime).coprime_iff_not_dvd]
      intro hd
      have h1 : p ∣ (k + (l : ℕ)).factorial := by
        rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l)]
        exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hd _) _
      have := ((Fact.out : p.Prime).dvd_factorial).1 h1
      have := l.isLt
      omega
    have htsImpl : (fun ω => aevalIdentity_6 (v : ZMod (p ^ n)) (intermediateFieldGt (m + k) k m (Z ω)) l) =
        fun ω => (ZMod.unitOfCoprime _ hcop : ZMod (p ^ n)) * aevalIdentity_6 (v : ZMod (p ^ n)) (Z ω) (i l) := by
      funext ω
      rw [ZMod.coe_unitOfCoprime, ← aevalIdentity_645 rfl (Z ω) _ l]
      rfl
    simp only [Function.comp_apply]
    rw [hplImpl, htsImpl, ZeroFreeHalfPlane.Cone.spanRangeIdentity_8 S (ha l) _ (ProjectiveLineCones.PrimeCharPCondition_5.coordGt hFu (i l))]
  · intro α hα
    have := α.isLt
    have hlt : (α : ℕ) < k := by
      by_contra hgeImpl
      exact hα ⟨⟨(α : ℕ) - k, by omega⟩, Fin.ext (by rw [hi]; show k + ((α : ℕ) - k) = α; omega)⟩
    show ZeroFreeHalfPlane.spanRange S n (centerInvariantNeNoneIffExists (m + k) k a α) (fun ω => aevalIdentity_6 (v : ZMod (p ^ n)) (Z ω) α) = 0
    rw [hlowImpl α hlt]
    exact ZeroFreeHalfPlane.Cone.valueEqZero_37 S (ProjectiveLineCones.PrimeCharPCondition_5.coordGt hFu α)

private theorem measurableCondition_62 {ϖ : ℝ≥0} {f : ℝ → ℕ} (hf : OfSupportFiniteCoeCondition p n ϖ f) (c : ℕ) :
    ZeroFreeHalfPlane.MeasurableCondition n (ϖ • (c • adjoinEqTop f)) := by
  refine ⟨fun j => ?_, ⟨ϖ * c, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · show Measurable fun μ => ϖ • (c • (if j < f μ then (1 : ℝ≥0) else 0))
    exact (measurable_from_nat (f := fun q => ϖ • (c • (if j < q then (1 : ℝ≥0) else 0)))).comp hf.measurable
  · show ϖ • (c • (if j < f μ then (1 : ℝ≥0) else 0)) ≤ ϖ * c
    split_ifs <;> simp
  · show ϖ • (c • (if j + 1 < f μ then (1 : ℝ≥0) else 0)) ≤ ϖ • (c • (if j < f μ then (1 : ℝ≥0) else 0))
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega : j < f μ) h2
    · simp
    · exact le_rfl
  · funext μ
    show ϖ • (c • (if j < f μ then (1 : ℝ≥0) else 0)) = 0
    rw [if_neg (by have := hf.le μ; omega), _root_.smul_zero, _root_.smul_zero]

theorem idealInclusionHrowsGt (hW : ZeroFreeHalfPlane.IooCondition) (hpr : r < p) (hn : 1 ≤ n) {ϖ : ℝ≥0} {f : ℝ → ℕ}
    (hf : OfSupportFiniteCoeCondition p n ϖ f) (hmkImpl : m + k = r) {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) :
    existsDetNatAbs S n ϖ m k f (fun ω => intermediateFieldGt r k m (Z ω)) =
      ϖ⁻¹ • fibZMod p (onePointZMod_3 p)
        (onePointZMod_8 S n (centerInvariantNeNoneIffExists r k (ϖ • artinLSeriesIsSaturated (m := m) (fun i => 3 * (m - i)) f))
          (centerInvariantNeNoneIffExists r k (ϖ • artinLSeriesIsSaturated (m := m) (fun i => 3 * (m - i)) f))
          (ϖ • artinLSeriesIsSaturated (m := r) (fun i => if (i : ℕ) ≤ m then 4 * (r - i) else 0) f) Z) (SpecAlgebraicClosureCarrier.idealInclusion p (some 0)) := by
  subst hmkImpl
  classical
  have hrows : MeasurableConditionCondition n (ϖ • artinLSeriesIsSaturated (m := m) (fun i => 3 * (m - i)) f) := fun i => measurableCondition_62 hf _
  have hinf : coneRev_2 S n (ϖ • artinLSeriesIsSaturated (m := m) (fun i => 4 * (m - i + k)) f) (fun ω => intermediateFieldGt (m + k) k m (Z ω)) =
      coneRev_2 S n (ϖ • artinLSeriesIsSaturated (m := m + k) (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f) Z := by
    obtain ⟨ℒ, coneInProof_45, hmem, -, -⟩ := S.matrixEqZero_5 (E := fun α ω => Z ω α) hZImpl
    let i : Fin (m + 1) ↪ Fin (m + k + 1) :=
      ⟨fun l => ⟨k + (l : ℕ), by omega⟩, fun a b h => by simpa [Fin.ext_iff] using h⟩
    have hi : ∀ l, ((i l : Fin (m + k + 1)) : ℕ) = k + l := fun l => rfl
    have hu : ∀ α, ZeroFreeHalfPlane.spanRange S n ((ϖ • artinLSeriesIsSaturated (m := m + k)
        (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f) (Fin.rev α)) (fun ω => Z ω α) ∈ ℒ :=
      fun α => hmem α _ (ZeroFreeHalfPlane.Cone.coneSpanRange S (measurableCondition_62 hf _))
    simp only [coneRev_2, ZeroFreeHalfPlane.Cone.lNeCard, Function.comp_apply]
    rw [coneInProof_45.spanIdentity_19 i hu ?_]
    · refine spanIdentity fun l _ => ?_
      simp only [Function.comp_apply]
      have hl := l.isLt
      have hAevalIdentity_8 : ((Fin.rev (i l) : Fin (m + k + 1)) : ℕ) = m - l := by rw [Fin.val_rev, hi]; omega
      have hRevEqValRev : ((Fin.rev l : Fin (m + 1)) : ℕ) = m - l := by rw [Fin.val_rev]; omega
      have mulLeAdd : (ϖ • artinLSeriesIsSaturated (m := m + k) (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f)
          (Fin.rev (i l)) = (ϖ • artinLSeriesIsSaturated (m := m) (fun i => 4 * (m - i + k)) f) (Fin.rev l) := by
        show ϖ • ((if ((Fin.rev (i l) : Fin (m + k + 1)) : ℕ) ≤ m then 4 * (m + k - (Fin.rev (i l) : ℕ)) else 0) •
          adjoinEqTop f) = ϖ • ((4 * (m - (Fin.rev l : ℕ) + k)) • adjoinEqTop f)
        have e : 4 * (m + k - (m - (l : ℕ))) = 4 * (m - (m - (l : ℕ)) + k) := by omega
        rw [hAevalIdentity_8, hRevEqValRev, if_pos (Nat.sub_le m l), e]
      have hcop : Nat.Coprime ((k + (l : ℕ)).choose k) (p ^ n) := by
        apply Nat.Coprime.pow_right
        rw [Nat.coprime_comm, (Fact.out : p.Prime).coprime_iff_not_dvd]
        intro hd
        have h1 : p ∣ (k + (l : ℕ)).factorial := by
          rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l)]
          exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hd _) _
        have := ((Fact.out : p.Prime).dvd_factorial).1 h1
        omega
      have htsImpl : (fun ω => intermediateFieldGt (m + k) k m (Z ω) l) =
          fun ω => (ZMod.unitOfCoprime _ hcop : ZMod (p ^ n)) * Z ω (i l) := by
        funext ω
        rw [ZMod.coe_unitOfCoprime]
        simp only [intermediateFieldGt]
        rw [dif_pos (by omega)]
        exact congrArg₂ (· * ·) (by rw [Nat.add_comm (l : ℕ) k])
          (congrArg (Z ω) (Fin.ext (by rw [hi]; show (l : ℕ) + k = k + l; omega)))
      rw [mulLeAdd, htsImpl]
      exact ZeroFreeHalfPlane.Cone.spanRangeIdentity_8 S (measurableCondition_62 hf _ :
        ZeroFreeHalfPlane.MeasurableCondition n ((ϖ • artinLSeriesIsSaturated (m := m) (fun i => 4 * (m - i + k)) f) (Fin.rev l))) _
        (ProjectiveLineCones.PrimeCharPCondition_5.coordGt hZImpl (i l))
    · intro α hα
      have := α.isLt
      have hlt : (α : ℕ) < k := by
        by_contra hgeImpl
        exact hα ⟨⟨(α : ℕ) - k, by omega⟩, Fin.ext (by rw [hi]; show k + ((α : ℕ) - k) = α; omega)⟩
      have hz : (ϖ • artinLSeriesIsSaturated (m := m + k) (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f)
          (Fin.rev α) = 0 := by
        show ϖ • ((if ((Fin.rev α : Fin (m + k + 1)) : ℕ) ≤ m then 4 * (m + k - (Fin.rev α : ℕ)) else 0) •
          adjoinEqTop f) = 0
        rw [if_neg (by rw [Fin.val_rev]; omega), zero_smul, _root_.smul_zero]
      show ZeroFreeHalfPlane.spanRange S n _ (fun ω => Z ω α) = 0
      rw [hz]
      exact ZeroFreeHalfPlane.Cone.valueEqZero_37 S (ProjectiveLineCones.PrimeCharPCondition_5.coordGt hZImpl α)
  have hlab : onePointZMod_8 S n (ϖ • artinLSeriesIsSaturated (m := m) (fun i => 3 * (m - i)) f) (ϖ • artinLSeriesIsSaturated (m := m) (fun i => 3 * (m - i)) f)
      (ϖ • artinLSeriesIsSaturated (m := m) (fun i => 4 * (m - i + k)) f) (fun ω => intermediateFieldGt (m + k) k m (Z ω)) =
      onePointZMod_8 S n (centerInvariantNeNoneIffExists (m + k) k (ϖ • artinLSeriesIsSaturated (m := m) (fun i => 3 * (m - i)) f))
        (centerInvariantNeNoneIffExists (m + k) k (ϖ • artinLSeriesIsSaturated (m := m) (fun i => 3 * (m - i)) f))
        (ϖ • artinLSeriesIsSaturated (m := m + k) (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f) Z := by
    funext w
    unfold onePointZMod_8
    split_ifs
    · exact hinf
    · exact (aevalIdentityZModGt S hpr rfl hrows hZImpl (-2)).symm
    · exact (aevalIdentityZModGt S hpr rfl hrows hZImpl (-1)).symm
  unfold existsDetNatAbs
  rw [hlab]

end ArtinLSeries.IsSaturatedImpl
