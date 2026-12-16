module

public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.WittLinearExtension.TeichmullerFibres.LamGamCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
public import P.WittLinearExtension.TeichmullerFibres.MatrixConditionGt
public import P.WittLinearExtension.TeichmullerFibres.DiagonalTransvection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.BlocksSumArrowEquivProdArrowTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction Matrix ArtinLSeries.WittLinearExtension

section Blocks
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ} {ζ : ArithmeticProofFramework.Ultralimits.BotStepLinesCases W n} {ξ : SubmoduleZModCarrier W n}
  {κ : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]

def powBoundInProof_16 (a : ι × Fin n → ℝ≥0) : (ι ⊕ ι) × Fin n → ℝ≥0 := fun q => Sum.elim (fun α => a (α, q.2)) (fun _ => 0) q.1

def pderivDivisibility (a : ι × Fin n → ℝ≥0) : (ι ⊕ ι) × Fin n → ℝ≥0 := fun q => Sum.elim (fun _ => 0) (fun α => a (α, q.2)) q.1

def wt (a : ι × Fin n → ℝ≥0) : (ι ⊕ ι) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun α => a (α, q.2)) (fun α => a (α, q.2)) q.1

theorem powBoundIdentity_12 (a : ι × Fin n → ℝ≥0) : powBoundInProof_16 a + pderivDivisibility a = wt a := by
  funext ⟨i, j⟩
  cases i <;> simp [powBoundInProof_16, pderivDivisibility, wt]

def matrixInProof_865 (w : Matrix ι ι (WittVectorSubfieldCarrier p)) (s : Finset ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) (WittVectorSubfieldCarrier p) :=
  Matrix.fromBlocks w (Matrix.of fun α β => if α ∈ s then w α β else 0) 0 w

theorem matrixInProof_807 {w : Matrix ι ι (WittVectorSubfieldCarrier p)} (hw : IsUnit w.det) (s : Finset ι) : OrthonormalCondition (matrixInProof_865 w s) :=
  ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl.SubmoduleZModCondition_5.isUnitWittVector
    (by rw [matrixInProof_865, Matrix.det_fromBlocks_zero₂₁]; exact hw.mul hw)

theorem matrixIdentity_1272 (w : Matrix ι ι (WittVectorSubfieldCarrier p)) {s : Finset ι} {α : ι} (hα : α ∉ s) :
    matrixInProof_865 w (insert α s) = (matrixInProof_865 w s).updateRow (Sum.inl α)
      (matrixInProof_865 w s (Sum.inl α) + ((p : WittVectorSubfieldCarrier p) ^ 0 * 1) • matrixInProof_865 w s (Sum.inr α)) := by
  ext (i | i) (j | j) <;>
    simp only [matrixInProof_865, Matrix.updateRow_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.of_apply, Finset.mem_insert, Matrix.zero_apply, Sum.inl.injEq, reduceCtorEq, if_false, pow_zero,
      one_mul, mul_zero, add_zero, zero_add] <;>
    split_ifs <;> simp_all

theorem matrixIdentity_1001 (hξ : BaseSubmoduleZModBotData ζ ξ κ) {w : Matrix ι ι (WittVectorSubfieldCarrier p)} (hw : IsUnit w.det)
    (Z : ι ⊕ ι → MixedSampleSpace → ZMod (p ^ n)) (hZImpl : IsUniformLocal fun ω α => Z α ω) (a : ι × Fin n → ℝ≥0) (s : Finset ι) :
    ξ Z (matrixInProof_865 w s) (wt a) = ξ Z (matrixInProof_865 w ∅) (wt a) := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert α₀ s₀ hα ih =>
    rw [matrixIdentity_1272 w hα, hξ.mvPolynomialDvdAeval Z (matrixInProof_865 w s₀) (wt a) (Sum.inl α₀) (Sum.inr α₀) 0 1 Sum.inl_ne_inr hZImpl
      (matrixInProof_807 hw s₀) (fun k => le_of_eq rfl), ih]

theorem hwArtinLSeriesEq (hξ : BaseSubmoduleZModBotData ζ ξ κ) {w : Matrix ι ι (WittVectorSubfieldCarrier p)} (hw : IsUnit w.det)
    {M : Matrix (ι ⊕ ι) (ι ⊕ ι) (WittVectorSubfieldCarrier p)} (hM : OrthonormalCondition M) (e : ι ↪ ι ⊕ ι) (L : Matrix ι (ι ⊕ ι) ℤ)
    (hML : M.submatrix e id = w * L.map (Int.cast : ℤ → WittVectorSubfieldCarrier p))
    (Z : ι ⊕ ι → MixedSampleSpace → ZMod (p ^ n)) (hZImpl : IsUniformLocal fun ω α => Z α ω) (Y : ι → MixedSampleSpace → ZMod (p ^ n))
    (hY : ∀ α ω, ∑ β, (L α β : ZMod (p ^ n)) * Z β ω = Y α ω) (hYLePow : IsUniformLocal fun ω α => Y α ω)
    (b : (ι ⊕ ι) × Fin n → ℝ≥0) (a : ι × Fin n → ℝ≥0) (hb0Impl : ∀ q, q.1 ∉ Set.range e → b q = 0)
    (hba : ∀ q, b (e q.1, q.2) = a q) :
    ξ Z M b = ξ Y w a := by
  have hw' : OrthonormalCondition w := ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl.SubmoduleZModCondition_5.isUnitWittVector hw
  have hLogDerivIdealSheafIterateLePow : IsUniformLocal fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω := by
    simp only [hY]
    exact hYLePow
  have hpullImpl := hξ.pull Z L w a hZImpl hLogDerivIdealSheafIterateLePow hw'
  have hY' : (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) = Y := funext fun α => funext fun ω => hY α ω
  rw [hY'] at hpullImpl
  have hb : (fun q : ι × Fin n => b (e q.1, q.2)) = a := funext hba
  rw [hξ.sub Z M e b hZImpl hM hb0Impl, hML, hb, hpullImpl]

theorem zModGt_109 (hξ : BaseSubmoduleZModBotData ζ ξ κ) {w : Matrix ι ι (WittVectorSubfieldCarrier p)} (hw : IsUnit w.det) (a : ι × Fin n → ℝ≥0) :
    Le (fun E : MixedSampleSpace → ι → ZMod (p ^ n) => ξ (fun α ω => E ω α) w a)
      (fun E : MixedSampleSpace → ι → ZMod (p ^ n) => ξ (fun α ω => E ω α) w a) := by
  intro E E' hEE
  show ξ (fun α ω => E ω α + E' ω α) w a ⊞₂ ξ (fun α ω => E' ω α) w a =
    ξ (fun α ω => E ω α) w a ⊞₂ ξ (fun α ω => E' ω α) w a
  set Z : ι ⊕ ι → MixedSampleSpace → ZMod (p ^ n) := Sum.elim (fun α ω => E ω α) (fun α ω => E' ω α) with spaceInProof_38
  have hZImpl : IsUniformLocal fun ω α => Z α ω := by
    have h := ExportDependsOnTheory.submoduleIndep hEE (Equiv.sumArrowEquivProdArrow ι ι (ZMod (p ^ n))).symm
    convert h using 1
    funext ω β
    cases β <;> rfl
  have hE : IsUniformLocal fun ω α => E ω α := ExportDependsOnTheory.submoduleSubmoduleHA hEE
  have hEImpl : IsUniformLocal fun ω α => E' ω α := ExportDependsOnTheory.submoduleHASubmodule hEE
  have hS : IsUniformLocal fun ω α => E ω α + E' ω α := by
    have h := IsUniformLocal.comp hEE (cardEqFintypeCardCardSubtype (AddMonoidHom.fst (ι → ZMod (p ^ n)) (ι → ZMod (p ^ n)) +
      AddMonoidHom.snd (ι → ZMod (p ^ n)) (ι → ZMod (p ^ n))) fun y => ⟨(y, 0), by simp⟩)
    convert h using 1
    funext ω α
    simp
  have hAlgebraMapNeZero : ∀ q : (ι ⊕ ι) × Fin n, q.1 ∉ Set.range (⟨Sum.inl, Sum.inl_injective⟩ : ι ↪ ι ⊕ ι) → powBoundInProof_16 a q = 0 := by
    rintro ⟨i | i, j⟩ h
    · exact absurd ⟨i, rfl⟩ h
    · rfl
  have hr0 : ∀ q : (ι ⊕ ι) × Fin n, q.1 ∉ Set.range (⟨Sum.inr, Sum.inr_injective⟩ : ι ↪ ι ⊕ ι) → pderivDivisibility a q = 0 := by
    rintro ⟨i | i, j⟩ h
    · rfl
    · exact absurd ⟨i, rfl⟩ h
  have h1 : ξ Z (matrixInProof_865 w Finset.univ) (powBoundInProof_16 a) = ξ (fun α ω => E ω α + E' ω α) w a :=
    hwArtinLSeriesEq hξ hw (matrixInProof_807 hw _) ⟨Sum.inl, Sum.inl_injective⟩ (Matrix.fromCols 1 1)
      (by ext α (β | β) <;> simp [matrixInProof_865, Matrix.mul_apply, Matrix.one_apply])
      Z hZImpl _ (fun α ω => by simp [Fintype.sum_sum_type, spaceInProof_38, Matrix.one_apply]) hS (powBoundInProof_16 a) a hAlgebraMapNeZero fun q => rfl
  have h2 : ξ Z (matrixInProof_865 w Finset.univ) (pderivDivisibility a) = ξ (fun α ω => E' ω α) w a :=
    hwArtinLSeriesEq hξ hw (matrixInProof_807 hw _) ⟨Sum.inr, Sum.inr_injective⟩ (Matrix.fromCols 0 1)
      (by ext α (β | β) <;> simp [matrixInProof_865, Matrix.mul_apply, Matrix.one_apply])
      Z hZImpl _ (fun α ω => by simp [Fintype.sum_sum_type, spaceInProof_38, Matrix.one_apply]) hEImpl (pderivDivisibility a) a hr0 fun q => rfl
  have h3 : ξ Z (matrixInProof_865 w ∅) (powBoundInProof_16 a) = ξ (fun α ω => E ω α) w a :=
    hwArtinLSeriesEq hξ hw (matrixInProof_807 hw _) ⟨Sum.inl, Sum.inl_injective⟩ (Matrix.fromCols 1 0)
      (by ext α (β | β) <;> simp [matrixInProof_865, Matrix.mul_apply, Matrix.one_apply])
      Z hZImpl _ (fun α ω => by simp [Fintype.sum_sum_type, spaceInProof_38, Matrix.one_apply]) hE (powBoundInProof_16 a) a hAlgebraMapNeZero fun q => rfl
  have h4 : ξ Z (matrixInProof_865 w ∅) (pderivDivisibility a) = ξ (fun α ω => E' ω α) w a :=
    hwArtinLSeriesEq hξ hw (matrixInProof_807 hw _) ⟨Sum.inr, Sum.inr_injective⟩ (Matrix.fromCols 0 1)
      (by ext α (β | β) <;> simp [matrixInProof_865, Matrix.mul_apply, Matrix.one_apply])
      Z hZImpl _ (fun α ω => by simp [Fintype.sum_sum_type, spaceInProof_38, Matrix.one_apply]) hEImpl (pderivDivisibility a) a hr0 fun q => rfl
  calc ξ (fun α ω => E ω α + E' ω α) w a ⊞₂ ξ (fun α ω => E' ω α) w a
      = ξ Z (matrixInProof_865 w Finset.univ) (powBoundInProof_16 a) ⊞₂ ξ Z (matrixInProof_865 w Finset.univ) (pderivDivisibility a) := by rw [h1, h2]
    _ = ξ Z (matrixInProof_865 w Finset.univ) (wt a) := by
      rw [← hξ.add Z _ _ _ hZImpl (matrixInProof_807 hw _), powBoundIdentity_12]
    _ = ξ Z (matrixInProof_865 w ∅) (wt a) := matrixIdentity_1001 hξ hw Z hZImpl a _
    _ = ξ Z (matrixInProof_865 w ∅) (powBoundInProof_16 a) ⊞₂ ξ Z (matrixInProof_865 w ∅) (pderivDivisibility a) := by
      rw [← powBoundIdentity_12, hξ.add Z _ _ _ hZImpl (matrixInProof_807 hw _)]
    _ = ξ (fun α ω => E ω α) w a ⊞₂ ξ (fun α ω => E' ω α) w a := by rw [h3, h4]

theorem zModGt_112 (hξ : BaseSubmoduleZModBotData ζ ξ κ) {w : Matrix ι ι (WittVectorSubfieldCarrier p)} (hw : IsUnit w.det) (a : ι × Fin n → ℝ≥0) :
    Eqv (fun E : MixedSampleSpace → ι → ZMod (p ^ n) => ξ (fun α ω => E ω α) w a) := fun g E hE =>
  hξ.zMod_5 (fun α ω => E ω α) w a g hE
    (ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl.SubmoduleZModCondition_5.isUnitWittVector hw)

end Blocks

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : SubmoduleZModCarrier W (m + 1)} {Z : Fin (r + 1) → MixedSampleSpace → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem zModGtMatrix (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) (hξ : LamGamCondition S U lam m ξ)
    (hc : AntitoneCondition (m + 1) c) (x : WittVectorSubfieldCarrier p) :
    IsCenteredEquivariant (fun E : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ (m + 1)) => ξ (fun α ω => E ω α) (matrixInProof_53 r x) (evalEqZero_2 (m + 1) c)) ∧
      Le (fun E : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ (m + 1)) => ξ (fun α ω => E ω α) (matrixInProof_53 r x) (evalEqZero_2 (m + 1) c))
        (fun E : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ (m + 1)) => ξ (fun α ω => E ω α) (matrixInProof_53 r x) (evalEqZero_2 (m + 1) c)) := by
  have hw : IsUnit (matrixInProof_53 (R := WittVectorSubfieldCarrier p) r x).det := by rw [matrixEqOne_9]; exact isUnit_one
  exact ⟨⟨zModGt_112 hξ.2 hw _, fun E hE => SectLDetBlockDiagonalTheory.matrixConditionGt_4 hξ.2 hw _ hE⟩, zModGt_109 hξ.2 hw _⟩

end ArtinLSeries.ProjectiveLineCones.BlocksSumArrowEquivProdArrowTheory
