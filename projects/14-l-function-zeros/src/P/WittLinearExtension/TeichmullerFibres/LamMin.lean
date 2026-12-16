module

public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.WittLinearExtension.TeichmullerFibres.LamGamCondition
public import P.WittLinearExtension.TeichmullerFibres.Matrix2
public import P.WittLinearExtension.TeichmullerFibres.RevUpdateRow
public import P.WittLinearExtension.TeichmullerFibres.FromBlocksApplyBlocks
public import P.GaloisReductionEstimates.RationalBoxSums.ArtinLSeries
public import P.WittLinearExtension.TeichmullerFibres.DiagonalTransvection
public import P.LogMeasureWeights.ConePointApproximation.MeasurableCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArtinLSeries.ProjectiveLineCones.LeMinIffSumBooleTheory

theorem rangeEqSub (f : ℕ → ℝ) (i : ℕ) : ∀ n, i ≤ n →
    ∑ j ∈ Finset.range n, (if i ≤ j then f j - f (j + 1) else 0) = f i - f n
  | 0, h => by
    obtain rfl : i = 0 := by omega
    simp
  | n + 1, h => by
    rcases Nat.lt_or_ge i (n + 1) with h' | h'
    · rw [Finset.sum_range_succ, rangeEqSub f i n (by omega), if_pos (by omega)]
      ring
    · obtain rfl : i = n + 1 := by omega
      rw [Finset.sum_eq_zero fun j hj => if_neg (by simp only [Finset.mem_range] at hj; omega)]
      ring

theorem logLeFinrank {n j k : ℕ} (hj : j < n) (hk : k < n) :
    ((min j k : ℕ) : ℝ) + 1 = ∑ i ∈ Finset.range n, if i ≤ j then (if i ≤ k then (1 : ℝ) else 0) else 0 := by
  have e : ∀ i, (if i ≤ j then (if i ≤ k then (1 : ℝ) else 0) else 0) = if i ≤ min j k then 1 else 0 := by
    intro i
    by_cases h1 : i ≤ j <;> by_cases h2 : i ≤ k <;> simp [h1, h2, le_min_iff]
  simp only [e]
  rw [Finset.sum_boole]
  have : (Finset.range n).filter (fun i => i ≤ min j k) = Finset.range (min j k + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]
  push_cast
  ring

theorem abel (n : ℕ) (f g : ℕ → ℝ) (hfnImpl : f n = 0) (hgn : g n = 0) :
    ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      (f j - f (j + 1)) * (((min j k : ℕ) : ℝ) + 1) * (g k - g (k + 1)) = ∑ i ∈ Finset.range n, f i * g i := by
  have h1 : ∀ j ∈ Finset.range n, ∀ k ∈ Finset.range n,
      (f j - f (j + 1)) * (((min j k : ℕ) : ℝ) + 1) * (g k - g (k + 1)) =
        ∑ i ∈ Finset.range n, (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) := by
    intro j hj k hk
    rw [logLeFinrank (Finset.mem_range.1 hj) (Finset.mem_range.1 hk), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  calc _ = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => h1 j hj k hk
    _ = ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) := Finset.sum_comm
    _ = ∑ i ∈ Finset.range n, (∑ j ∈ Finset.range n, if i ≤ j then f j - f (j + 1) else 0) *
        (∑ k ∈ Finset.range n, if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun i _ => (Finset.sum_mul_sum _ _ _ _).symm
    _ = ∑ i ∈ Finset.range n, f i * g i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := (Finset.mem_range.1 hi).le
        rw [rangeEqSub f i n hi', rangeEqSub g i n hi', hfnImpl, hgn, sub_zero, sub_zero]

theorem minEqRange (n : ℕ) (f g : ℕ → ℝ) (hfnImpl : f n = 0) (hgn : g n = 0) :
    ∑ j : Fin n, ∑ k : Fin n, (f j - f (j + 1)) * (((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * (g k - g (k + 1)) =
      ∑ i ∈ Finset.range n, f i * g i := by
  rw [← abel n f g hfnImpl hgn, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun k => (f j - f (j + 1)) * (((min (j : ℕ) k : ℕ) : ℝ) + 1) * (g k - g (k + 1))) n

end ArtinLSeries.ProjectiveLineCones.LeMinIffSumBooleTheory

namespace ArtinLSeries.ProjectiveLineCones
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction Matrix ArtinLSeries.WittLinearExtension

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : SubmoduleZModCarrier W (m + 1)} {Z : Fin (r + 1) → MixedSampleSpace → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem LeMinIffSumBooleTheory.matrixInProof_881 (r : ℕ) (x : WittVectorSubfieldCarrier p) : OrthonormalCondition (matrixInProof_53 r x) :=
  ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl.SubmoduleZModCondition_5.isUnitWittVector (by rw [matrixEqOne_9]; exact isUnit_one)

theorem matrixIdentity_349 (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) (hξ : LamGamCondition S U lam m ξ)
    (hc : AntitoneCondition (m + 1) c) (hic : CastSuccSuccCondition p (gam_2 c U)) (hZImpl : IsUniformLocal fun ω α => Z α ω) {x x' : WittVectorSubfieldCarrier p}
    (hx : x.coeff 0 = x'.coeff 0) :
    ξ Z (matrixInProof_53 r x) (evalEqZero_2 (m + 1) c) = ξ Z (matrixInProof_53 r x') (evalEqZero_2 (m + 1) c) :=
  BlockTriangularOneDetOfUpperTheory.matrixIdentity_349 S hU hUI ok hξ hc hic hZImpl hx

theorem matrixEqConeRev (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) (hξ : LamGamCondition S U lam m ξ)
    (hc : AntitoneCondition (m + 1) c) (hfc : UnivFilterCondition_2 p (gam_2 c U)) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : AntitoneCondition (m + 1) y) (hfy : UnivFilterCondition_2 p (gam_2 y U))
    (hZImpl : IsUniformLocal fun ω α => Z α ω) {x : WittVectorSubfieldCarrier p} {v : ℤ} (hxv : IsUnit (x - (v : WittVectorSubfieldCarrier p))) :
    conePairing (coneAevalIdentity S (m + 1) (gam_2 y U) (fun ω α => Z α ω) v) (ξ Z (matrixInProof_53 r x) (evalEqZero_2 (m + 1) c)) =
      coneRev_3 p (m + 1) (gam_2 y U) (gam_2 c U) :=
  InductionOnMinRevLtRevTheory.matrixEqConeRev S hU hUI ok hξ hc hfc hy hfy hZImpl hxv

theorem matrixEqCone_2 (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) (hξ : LamGamCondition S U lam m ξ)
    (hc : AntitoneCondition (m + 1) c) {c' : Fin (r + 1) → ℕ → ℝ≥0} (hc' : AntitoneCondition (m + 1) c') (hZImpl : IsUniformLocal fun ω α => Z α ω)
    (x : WittVectorSubfieldCarrier p) :
    conePairing (ξ Z (matrixInProof_53 r x) (evalEqZero_2 (m + 1) c)) (ξ Z (matrixInProof_53 r x) (evalEqZero_2 (m + 1) c')) =
      coneInProof_3 p (m + 1) (gam_2 c U) (gam_2 c' U) := by
  rw [hξ.2.gram Z (matrixInProof_53 r x) _ _ hZImpl (LeMinIffSumBooleTheory.matrixInProof_881 r x), Fintype.sum_prod_type]
  unfold coneInProof_3
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [Fintype.sum_prod_type]
  have h1 : ∀ j : Fin (m + 1), ∑ β : Fin (r + 1), ∑ k : Fin (m + 1), (evalEqZero_2 (m + 1) c (α, j) : ℝ) *
      Ultralimits.cardEqT (Fin (r + 1)) (m + 1) (weightInner p (gam U) (gam U)) (α, j) (β, k) * (evalEqZero_2 (m + 1) c' (β, k) : ℝ) =
      ∑ k : Fin (m + 1), (evalEqZero_2 (m + 1) c (α, j) : ℝ) *
        ((((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * weightInner p (gam U) (gam U)) * (evalEqZero_2 (m + 1) c' (α, k) : ℝ) := by
    intro j
    rw [Finset.sum_eq_single α]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Ultralimits.cardEqT, if_pos rfl]
    · intro β _ hβ
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Ultralimits.cardEqT, if_neg (Ne.symm hβ)]
      ring
    · intro h
      exact absurd (Finset.mem_univ α) h
  rw [Finset.sum_congr rfl fun j _ => h1 j]
  have hF : ∀ (d : Fin (r + 1) → ℕ → ℝ≥0), AntitoneCondition (m + 1) d → ∀ j : ℕ,
      ((d α j - d α (j + 1) : ℝ≥0) : ℝ) = (d α j : ℝ) - d α (j + 1) :=
    fun d hd j => NNReal.coe_sub (hd.1 α (Nat.le_succ j))
  have e1 : ∀ j k : Fin (m + 1), (evalEqZero_2 (m + 1) c (α, j) : ℝ) *
      ((((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * weightInner p (gam U) (gam U)) * (evalEqZero_2 (m + 1) c' (α, k) : ℝ) =
      ((c α j : ℝ) - c α (j + 1)) * (((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * ((c' α k : ℝ) - c' α (k + 1)) *
        weightInner p (gam U) (gam U) := by
    intro j k
    simp only [evalEqZero_2]
    rw [hF c hc, hF c' hc']
    ring
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => e1 j k]
  simp only [← Finset.sum_mul]
  rw [LeMinIffSumBooleTheory.minEqRange (m + 1) (fun i => (c α i : ℝ)) (fun i => (c' α i : ℝ))
    (by simp [hc.2 α (m + 1) le_rfl]) (by simp [hc'.2 α (m + 1) le_rfl])]
  simp only [ZeroFreeHalfPlane.Cone.cardEqT, gam_2, ZeroFreeHalfPlane.Cone.MeasurableSetLeTsubOfAddLeRightTheory.foldrEq, ZeroFreeHalfPlane.Cone.MeasurableSetLeTsubOfAddLeRightTheory.gamIdentity hUI,
    ZeroFreeHalfPlane.Cone.MeasurableSetLeTsubOfAddLeRightTheory.measurePrimeIdentity_16]
  rw [Finset.sum_mul]

theorem zModGtMatrix_2 (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) (hξ : LamGamCondition S U lam m ξ)
    (hc : AntitoneCondition (m + 1) c) (x : WittVectorSubfieldCarrier p) :
    IsCenteredEquivariant fun E : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ (m + 1)) => ξ (fun α ω => E ω α) (matrixInProof_53 r x) (evalEqZero_2 (m + 1) c) :=
  (BlocksSumArrowEquivProdArrowTheory.zModGtMatrix S hU hUI ok hξ hc x).1

theorem matrixNonneg_43 (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) (hξ : LamGamCondition S U lam m ξ)
    (hc : AntitoneCondition (m + 1) c) (hZImpl : IsUniformLocal fun ω α => Z α ω) (x : WittVectorSubfieldCarrier p) {u : W.M.F} (hu : SubmoduleMatrixSubmoduleSize u) :
    0 ≤ conePairing (ξ Z (matrixInProof_53 r x) (evalEqZero_2 (m + 1) c)) u := by
  have h := BlocksSumArrowEquivProdArrowTheory.zModGtMatrix S hU hUI ok hξ hc x
  exact matrixNonneg h.1 h.2 hZImpl hu

theorem submoduleMatrixGtMatrix (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) (hξ : LamGamCondition S U lam m ξ)
    (hc : AntitoneCondition (m + 1) c) (hZImpl : IsUniformLocal fun ω α => Z α ω) (x : WittVectorSubfieldCarrier p) :
    IsFixedByStabilizer (fun ω α => Z α ω) (ξ Z (matrixInProof_53 r x) (evalEqZero_2 (m + 1) c)) := by
  intro g hg
  rw [hξ.2.zMod_5 Z (matrixInProof_53 r x) _ g hZImpl (LeMinIffSumBooleTheory.matrixInProof_881 r x)]
  have e : (fun α => moveVar g (Z α)) = Z := by
    funext α ω
    exact congrArg (fun F => F ω α) hg
  rw [e]

theorem coneLeMatrix_7 (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) (hξ : LamGamCondition S U lam m ξ)
    (hc : AntitoneCondition (m + 1) c) (hZImpl : IsUniformLocal fun ω α => Z α ω) (x : WittVectorSubfieldCarrier p) (B : FamElimInrDepNilData) :
    -coneInProof_9 p (m + 1) (gam_2 c U) ≤ conePairing (ξ Z (matrixInProof_53 r x) (evalEqZero_2 (m + 1) c)) (B.existsCharZeroIsAlgClosed W) :=
  DisjointSdiffHframeTheory.coneLeMatrix_7 S hU hUI ok hξ hc hZImpl x B

end ArtinLSeries.ProjectiveLineCones
