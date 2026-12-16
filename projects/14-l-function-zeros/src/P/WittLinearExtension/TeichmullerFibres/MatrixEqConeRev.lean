module
public import P.WittLinearExtension.TeichmullerFibres.LamMin
public import P.WittLinearExtension.TeichmullerFibres.UnivIdentity
public import P.ResidueConePoints.GaloisConjugateShifts.AevalIdentityEqUniv
public import P.WittLinearExtension.TeichmullerFibres.DiagonalTransvection
public import Mathlib.LinearAlgebra.Matrix.Transvection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction Matrix ArtinLSeries.WittLinearExtension ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : SubmoduleZModCarrier W (m + 1)} {Z : Fin (r + 1) → MixedSampleSpace → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

private theorem transvectionEqUpdateRow_2 {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι) (s : R) (w : Matrix ι ι R) :
    transvection a b s * w = w.updateRow a (w a + s • w b) := by
  ext k l
  by_cases hk : k = a
  · subst hk
    simp [Matrix.updateRow_self, Matrix.transvection_mul_apply_same]
  · rw [Matrix.updateRow_ne hk]
    exact Matrix.transvection_mul_apply_of_ne (i := a) (j := b) k l hk s w

private theorem subMembershipIdentity_12 {n : ℕ} {d : Fin (r + 1) → ℕ → ℝ≥0} (hd : AntitoneCondition n d) (i : Fin (r + 1)) (j : ℕ) :
    ArithmeticProofFramework.Ultralimits.subMembership (fun k : Fin n => evalEqZero_2 n d (i, k)) j = d i j := by
  rw [← univIdentity_39 hd i j, Finset.sum_filter]
  rfl

private theorem addEqMatrix_8 (hξ : LamGamCondition S U lam m ξ) {d : Fin (r + 1) → ℕ → ℝ≥0}
    (hd : AntitoneCondition (m + 1) d) (hrd : ∀ (i : Fin r) (j : ℕ), d i.castSucc j ≤ d i.succ j)
    (hZImpl : IsUniformLocal fun ω α => Z α ω) (x : WittVectorSubfieldCarrier p) :
    ξ Z 1 (evalEqZero_2 (m + 1) d) = ξ Z (matrixInProof_53 r x) (evalEqZero_2 (m + 1) d) := by
  have hQ := matrixInProof_400 r
    (fun M : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p) =>
      IsUnit M.det → ξ Z (M * matrixInProof_53 r x) (evalEqZero_2 (m + 1) d) = ξ Z (matrixInProof_53 r x) (evalEqZero_2 (m + 1) d))
    (fun _ => by rw [Matrix.one_mul])
    (fun M i s ih hdetImpl => by
      have hNeInProof : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
      have hMulBound_28 : IsUnit M.det := by
        rwa [Matrix.det_mul, Matrix.det_transvection_of_ne _ _ hNeInProof, one_mul] at hdetImpl
      have hfr : OrthonormalCondition (M * matrixInProof_53 r x) :=
        ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl.SubmoduleZModCondition_5.isUnitWittVector
          (by rw [Matrix.det_mul, matrixEqOne_9, mul_one]; exact hMulBound_28)
      have hs := hξ.2.mvPolynomialDvdAeval Z (M * matrixInProof_53 r x) (evalEqZero_2 (m + 1) d) i.castSucc i.succ 0 s hNeInProof hZImpl hfr
        (fun j => by rw [Nat.add_zero, subMembershipIdentity_12 hd, subMembershipIdentity_12 hd]; exact hrd i j)
      rw [pow_zero, one_mul] at hs
      rw [Matrix.mul_assoc, transvectionEqUpdateRow_2]
      exact hs.trans (ih hMulBound_28)) (-x)
  have h := hQ (by rw [matrixEqOne_9]; exact isUnit_one)
  rw [matrixIdentity_46, neg_add_cancel, matrixEqOne_7] at h
  exact h

private theorem matrixEqConeRev_3 (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam)
    (hξ : LamGamCondition S U lam m ξ) (hc : AntitoneCondition (m + 1) c) {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : AntitoneCondition (m + 1) y) (hyf : ∀ (i : Fin r) (j : ℕ), y i.succ j ≤ y i.castSucc j)
    (hZImpl : IsUniformLocal fun ω α => Z α ω) (x : WittVectorSubfieldCarrier p) :
    conePairing (coneRev_2 S (m + 1) (gam_2 y U) (fun ω α => Z α ω)) (ξ Z (matrixInProof_53 r x) (evalEqZero_2 (m + 1) c)) =
      coneRev_3 p (m + 1) (gam_2 y U) (gam_2 c U) := by
  classical
  have hyr : AntitoneCondition (m + 1) (y ∘ Fin.rev) := ⟨fun i => hy.1 _, fun i j hj => hy.2 _ j hj⟩
  have hrrImpl : ∀ (i : Fin r) (j : ℕ), (y ∘ Fin.rev) i.castSucc j ≤ (y ∘ Fin.rev) i.succ j := by
    intro i j
    simp only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ]
    exact hyf (Fin.rev i) j
  have hptImpl : coneRev_2 S (m + 1) (gam_2 y U) (fun ω α => Z α ω) = ξ Z (matrixInProof_53 r x) (evalEqZero_2 (m + 1) (y ∘ Fin.rev)) := by
    change ZeroFreeHalfPlane.Cone.lNeCard S (m + 1) (gam_2 (y ∘ Fin.rev) U) (fun ω α => Z α ω) = _
    rw [coneEqGam S hyr hU hUI hZImpl, ← hξ.2.base Z _ hZImpl]
    exact addEqMatrix_8 S hξ hyr hrrImpl hZImpl x
  rw [hptImpl, matrixEqCone_2 S hU hUI ok hξ hyr hc hZImpl x]
  unfold coneRev_3 coneInProof_3
  have h := Equiv.sum_comp Fin.revPerm fun i => ZeroFreeHalfPlane.Cone.cardEqT p (m + 1) (gam_2 y U i) (gam_2 c U (Fin.rev i))
  simp only [Fin.revPerm_apply, Fin.rev_rev] at h
  exact h

theorem matrixEqConeRev_2 (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam)
    (hξ : LamGamCondition S U lam m ξ) (hc : AntitoneCondition (m + 1) c) (hfc : UnivFilterCondition_2 p (gam_2 c U)) {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : AntitoneCondition (m + 1) y) (hfy : UnivFilterCondition_2 p (gam_2 y U)) (hZImpl : IsUniformLocal fun ω α => Z α ω) (x : WittVectorSubfieldCarrier p) :
    conePairing (coneRev_2 S (m + 1) (gam_2 y U) (fun ω α => Z α ω)) (ξ Z (matrixInProof_53 r x) (evalEqZero_2 (m + 1) c)) =
      coneRev_3 p (m + 1) (gam_2 y U) (gam_2 c U) := by
  by_cases hg : ∃ μ ∈ windowRange p, ArithmeticProofFramework.PrimePowerModules.gam U μ ≠ 0
  · obtain ⟨μ, hμ, hDisjointLeftIdentity⟩ := hg
    refine matrixEqConeRev_3 S hU hUI ok hξ hc hy (fun i j => ?_) hZImpl x
    have h := hfy i j μ hμ
    simp only [gam_2, Pi.smul_apply, smul_eq_mul] at h
    exact le_of_mul_le_mul_right h (pos_iff_ne_zero.2 hDisjointLeftIdentity)
  · push_neg at hg
    have hgam : ArithmeticProofFramework.PrimePowerModules.gam U = 0 := by
      funext μ
      by_cases hμU : μ ∈ U
      · exact hg μ (hUI hμU)
      · simp [ArithmeticProofFramework.PrimePowerModules.gam, Set.indicator_of_notMem hμU]
    have hy0 : gam_2 y U = gam_2 (0 : Fin (r + 1) → ℕ → ℝ≥0) U := by
      funext i j
      simp [gam_2, hgam]
    rw [hy0]
    exact matrixEqConeRev_3 S hU hUI ok hξ hc ⟨fun _ _ _ _ => le_rfl, fun _ _ _ => rfl⟩
      (fun _ _ => le_rfl) hZImpl x

end ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory_2
