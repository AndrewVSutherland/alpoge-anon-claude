module
public import P.WittLinearExtension.TeichmullerWords.EvalEqZero
public import P.ResidueGeometry.FiltrationSystems.GramEqDet
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.WindowRange
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction Matrix

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n r : ℕ}

private theorem gamIdentity_45 {c : Fin (r + 1) → ℕ → ℝ≥0} {U : Set ℝ} (hUI : U ⊆ windowRange p) (i : Fin (r + 1))
    (m : ℕ) : ZeroFreeHalfPlane.aevalEqRange p (gam_2 c U i m - gam_2 c U i (m + 1)) = (c i m - c i (m + 1)) • ArithmeticProofFramework.PrimePowerModules.gam U := by
  funext μ
  simp only [ZeroFreeHalfPlane.aevalEqRange, gam_2]
  by_cases h : μ ∈ windowRange p
  · rw [Set.indicator_of_mem h]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [tsub_mul]
  · have h0 : ArithmeticProofFramework.PrimePowerModules.gam U μ = 0 := Set.indicator_of_notMem (fun hu => h (hUI hu)) _
    rw [Set.indicator_of_notMem h]
    simp only [Pi.smul_apply, smul_eq_mul, h0, mul_zero]

theorem coneEqGam {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : AntitoneCondition n c) {U : Set ℝ} (hU : IsOpen U)
    (hUI : U ⊆ windowRange p) {E : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hE : IsUniformLocal E) :
    ZeroFreeHalfPlane.Cone.lNeCard S n (gam_2 c U) E = S.gramEqDet (ArithmeticProofFramework.PrimePowerModules.gam U) n (fun α ω => E ω α) (ArtinLSeries.ProjectiveLineCones.evalEqZero_2 n c) := by
  have hpf : IsWindowRangeWeight p (ArithmeticProofFramework.PrimePowerModules.gam U) := filterGam hU.measurableSet hUI
  simp only [ZeroFreeHalfPlane.Cone.lNeCard, ZeroFreeHalfPlane.spanRange, ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem.gramEqDet]
  refine ArithmeticProofFramework.ResidueGeometry.spanIdentity fun α _ => ?_
  have hHyx : IsUniformLocal fun ω => E ω α := ((iffCardSubmoduleIndep (E := fun α ω => E ω α)).1 hE).1 α
  calc boxSum (Finset.range n) (fun m => S.G (ZeroFreeHalfPlane.aevalEqRange p (gam_2 c U α m - gam_2 c U α (m + 1))) n (m + 1)
          fun ω => E ω α)
      = boxSum (Finset.range n) (fun m => (c α m - c α (m + 1)) • S.G (ArithmeticProofFramework.PrimePowerModules.gam U) n (m + 1)
          fun ω => E ω α) :=
        ArithmeticProofFramework.ResidueGeometry.spanIdentity fun m hm => by
          rw [gamIdentity_45 hUI α m, S.powIdentity_10 hpf _ (Finset.mem_range.1 hm) hHyx]
    _ = boxSum Finset.univ (fun j : Fin n => (c α j - c α (j + 1)) • S.G (ArithmeticProofFramework.PrimePowerModules.gam U) n (j + 1)
          fun ω => E ω α) :=
        ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.spanIdentity_31 (S.coneMatrixCondition hHyx).1
          fun j hj => Cone.smul _ (Cone.gen (Or.inl ⟨_, _, hpf, hj, rfl⟩))
    _ = _ := rfl

private theorem icoIdentity_12 (f : ℕ → ℝ≥0) (hf : Antitone f) {k : ℕ} (m : ℕ) (hm : k ≤ m) :
    ∑ q ∈ Finset.Ico k m, (f q - f (q + 1)) + f m = f k := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m injRingHom ih =>
    rw [Finset.sum_Ico_succ_top injRingHom, add_assoc, tsub_add_cancel_of_le (hf (Nat.le_succ m)), ih]

theorem univIdentity_39 {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : AntitoneCondition n c) (i : Fin (r + 1)) (j : ℕ) :
    ∑ q ∈ (Finset.univ : Finset (Fin n)).filter (fun q : Fin n => j ≤ (q : ℕ)), ArtinLSeries.ProjectiveLineCones.evalEqZero_2 n c (i, q) = c i j := by
  have hq : ∀ q : Fin n, (if j ≤ (q : ℕ) then ArtinLSeries.ProjectiveLineCones.evalEqZero_2 n c (i, q) else 0) =
      (fun m : ℕ => if j ≤ m then c i m - c i (m + 1) else 0) q := fun _ => rfl
  rw [Finset.sum_filter, Finset.sum_congr rfl fun q _ => hq q,
    Fin.sum_univ_eq_sum_range (fun m : ℕ => if j ≤ m then c i m - c i (m + 1) else 0) n,
    ← Finset.sum_filter]
  have hs : (Finset.range n).filter (fun m => j ≤ m) = Finset.Ico j n := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    exact and_comm
  rw [hs]
  by_cases hj : j ≤ n
  · have h := icoIdentity_12 (c i) (hc.1 i) n hj
    rwa [hc.2 i n le_rfl, add_zero] at h
  · push_neg at hj
    rw [Finset.Ico_eq_empty_of_le hj.le, Finset.sum_empty, hc.2 i j hj.le]

end ArtinLSeries.ProjectiveLineCones
