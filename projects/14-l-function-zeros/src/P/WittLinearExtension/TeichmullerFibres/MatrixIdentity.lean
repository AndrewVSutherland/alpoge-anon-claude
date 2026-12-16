module
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.WittLinearExtension.TeichmullerFibres.UnivIdentity
public import P.WittLinearExtension.TeichmullerFibres.LamGamCondition
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.WittLinearExtension.TeichmullerFibres.DiagonalTransvection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.UpdateRowIdemUpdateRowEqSelfTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction Matrix ArtinLSeries.WittLinearExtension

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)

variable {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : SubmoduleZModCarrier W (m + 1)} {Z : Fin (r + 1) → MixedSampleSpace → ZMod (p ^ (m + 1))}

theorem matrixEqU_4 (u : Fin (r + 1) → WittVectorSubfieldCarrier p) :
    ∑ k, u k • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)) k = u := by
  funext l
  simp [Finset.sum_apply, Matrix.one_apply]

theorem matrixUpdateRow_3 (i : Fin (r + 1)) (u : Fin (r + 1) → WittVectorSubfieldCarrier p) (hu : u i = 1) :
    OrthonormalCondition ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)).updateRow i u) := by
  apply ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl.SubmoduleZModCondition_5.isUnitWittVector
  have h := Matrix.det_updateRow_sum (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)) i u
  rw [matrixEqU_4] at h
  rw [h, hu, Matrix.det_one, one_smul]
  exact isUnit_one

theorem matrixIdentity_578 (hξ : LamGamCondition S U lam m ξ) (hZImpl : IsUniformLocal fun ω α => Z α ω) (i : Fin (r + 1))
    (v : Fin (r + 1) → WittVectorSubfieldCarrier p) (hvImpl : v i = 1) (a : Fin (r + 1) × Fin (m + 1) → ℝ≥0)
    (ha : ∀ l j, a (l, j) = a (i, j)) :
    ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)).updateRow i v) a = ξ Z 1 a ∧
      OrthonormalCondition ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)).updateRow i v) := by
  have key : ∀ s : Finset (Fin (r + 1)), i ∉ s →
      ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)).updateRow i ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)) i + ∑ γ ∈ s, v γ • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)) γ)) a = ξ Z 1 a := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp [Matrix.updateRow_eq_self]
    | @insert γ s hγs ih =>
      intro hi
      have hIsLtIdentity : γ ≠ i := fun h => hi (h ▸ Finset.mem_insert_self γ s)
      have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
      obtain ⟨M, hM⟩ : ∃ M, M = (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)).updateRow i ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)) i + ∑ γ ∈ s, v γ • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)) γ) := ⟨_, rfl⟩
      have hframe : OrthonormalCondition M := by
        rw [hM]
        refine matrixUpdateRow_3 i _ ?_
        simp [Finset.sum_apply, Matrix.one_apply, his]
      have hlev : (fun j => a (γ, j)) = fun j => a (i, j) := funext (ha γ)
      have hsh := hξ.2.mvPolynomialDvdAeval Z M a i γ 0 (v γ) hIsLtIdentity.symm hZImpl hframe (fun m => by simp only [hlev, add_zero, le_refl])
      have hmat : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)).updateRow i ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)) i + ∑ x ∈ insert γ s, v x • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)) x) =
          M.updateRow i (M i + ((p : WittVectorSubfieldCarrier p) ^ 0 * v γ) • M γ) := by
        rw [hM, Matrix.updateRow_idem, Matrix.updateRow_self, Matrix.updateRow_ne hIsLtIdentity,
          Finset.sum_insert hγs, pow_zero, one_mul]
        congr 1
        abel
      have h2 : ξ Z M a = ξ Z 1 a := by
        rw [hM]
        exact ih his
      rw [hmat]
      exact hsh.trans h2
  have hv' : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)) i + ∑ γ ∈ Finset.univ.erase i, v γ • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)) γ = v := by
    conv_rhs => rw [← matrixEqU_4 v]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hvImpl, one_smul]
  refine ⟨?_, matrixUpdateRow_3 i v hvImpl⟩
  rw [← hv']
  exact key _ (by simp)

end ArtinLSeries.ProjectiveLineCones.UpdateRowIdemUpdateRowEqSelfTheory
