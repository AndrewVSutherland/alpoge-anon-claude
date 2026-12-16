module

public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.WittLinearExtension.TeichmullerFibres.LamGamCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixEqMul
public import P.WittLinearExtension.TeichmullerFibres.DiagonalTransvection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.SectLDetBlockDiagonalTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction Matrix ArtinLSeries.WittLinearExtension

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {n : ℕ} {ζ : ArithmeticProofFramework.Ultralimits.BotStepLinesCases W n} {ξ : SubmoduleZModCarrier W n}
  {κ : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]

section BlockCopies

theorem integralEqSum {Γ : Type} {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) :
    ∃ (g : ℕ → mixedRenamingGroup) (I : ℕ → Finset MixedAlphabetIndex), Pairwise (fun i j => Disjoint (I i) (I j)) ∧
      ∀ i, DependsOn (moveVar (g i) Z) (I i : Set MixedAlphabetIndex) := by
  choose f J hJImpl hDepPos_3 using fun K : Finset MixedAlphabetIndex => ExportDependsOnTheory.existsDisjointDependsOn hZImpl K
  let acc : ℕ → Finset MixedAlphabetIndex := fun k => Nat.rec ∅ (fun _ A => A ∪ J A) k
  refine ⟨fun i => f (acc i), fun i => J (acc i), ?_, fun i => hDepPos_3 _⟩
  have hsub : ∀ i j, i < j → J (acc i) ⊆ acc j := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      show J (acc i) ⊆ acc j ∪ J (acc j)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
      · exact (ih h).trans Finset.subset_union_left
      · subst h
        exact Finset.subset_union_right
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact (hJImpl (acc j)).mono_left (hsub i j h)
  · exact ((hJImpl (acc i)).mono_left (hsub j i h)).symm

theorem succLe {u v : ℕ → W.M.F} {N : ℕ} (h : ∀ k < N, u k = v k) :
    ∀ K ≤ N, ResidueGeometry.succBoxMem u K = ResidueGeometry.succBoxMem v K := by
  intro K hK
  induction K with
  | zero => rfl
  | succ K ih =>
    show ResidueGeometry.succBoxMem u K ⊞₂ u K = ResidueGeometry.succBoxMem v K ⊞₂ v K
    rw [ih (by omega), h K (by omega)]

end BlockCopies

theorem hwArtinLSeriesEq {ρ : Type} [Fintype ρ] [DecidableEq ρ] (hξ : BaseSubmoduleZModBotData ζ ξ κ) {w : Matrix ι ι (WittVectorSubfieldCarrier p)}
    (hw : OrthonormalCondition w) {M : Matrix ρ ρ (WittVectorSubfieldCarrier p)} (hM : OrthonormalCondition M) (e : ι ↪ ρ) (L : Matrix ι ρ ℤ)
    (hML : M.submatrix e id = w * L.map (Int.cast : ℤ → WittVectorSubfieldCarrier p))
    (Z : ρ → MixedSampleSpace → ZMod (p ^ n)) (hZImpl : IsUniformLocal fun ω α => Z α ω) (Y : ι → MixedSampleSpace → ZMod (p ^ n))
    (hY : ∀ α ω, ∑ β, (L α β : ZMod (p ^ n)) * Z β ω = Y α ω) (hYLePow : IsUniformLocal fun ω α => Y α ω)
    (b : ρ × Fin n → ℝ≥0) (a : ι × Fin n → ℝ≥0) (hb0Impl : ∀ q, q.1 ∉ Set.range e → b q = 0)
    (hba : ∀ q, b (e q.1, q.2) = a q) :
    ξ Z M b = ξ Y w a := by
  have hLogDerivIdealSheafIterateLePow : IsUniformLocal fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω := by
    simp only [hY]
    exact hYLePow
  have hpullImpl := hξ.pull Z L w a hZImpl hLogDerivIdealSheafIterateLePow hw
  have hY' : (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) = Y := funext fun α => funext fun ω => hY α ω
  rw [hY'] at hpullImpl
  have hb : (fun q : ι × Fin n => b (e q.1, q.2)) = a := funext hba
  rw [hξ.sub Z M e b hZImpl hM hb0Impl, hML, hb, hpullImpl]

theorem matrixConditionGt_4 (hξ : BaseSubmoduleZModBotData ζ ξ κ) {w : Matrix ι ι (WittVectorSubfieldCarrier p)} (hw : IsUnit w.det) (a : ι × Fin n → ℝ≥0)
    {E : MixedSampleSpace → ι → ZMod (p ^ n)} (hE : IsUniformLocal E) : IsPolarToInvariants (ξ (fun α ω => E ω α) w a) := by
  have withZeroInProof : OrthonormalCondition w := ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl.SubmoduleZModCondition_5.isUnitWittVector hw
  obtain ⟨g, I, hdisj, hDepPos_3⟩ := integralEqSum hE.1
  have hElimIdentity_3 : ∀ i, g i • ξ (fun α ω => E ω α) w a = ξ (fun α ω => moveVar (g i) E ω α) w a := fun i =>
    hξ.zMod_5 (fun α ω => E ω α) w a (g i) hE withZeroInProof
  refine rNonposRoot g fun N => ?_
  let MatrixMulApplyCondition : Fin (N + 1) → MixedSampleSpace → ι → ZMod (p ^ n) := fun i => moveVar (g i) E
  have hEb : IsUniformLocal fun ω (i : Fin (N + 1)) => MatrixMulApplyCondition i ω :=
    iffCardSubmoduleIndep.2 ⟨fun i => IsUniformLocal.locInProof hE _, ExportDependsOnTheory.keyInductionOn (I := fun i : Fin (N + 1) => I i)
      (fun i => hDepPos_3 i) fun i j hij => hdisj (Fin.val_injective.ne hij)⟩
  let Y : ι × Fin (N + 1) → MixedSampleSpace → ZMod (p ^ n) := fun q ω => MatrixMulApplyCondition q.2 ω q.1
  have hY : IsUniformLocal fun ω q => Y q ω :=
    ExportDependsOnTheory.submoduleIndep hEb
      ⟨fun F q => F q.2 q.1, fun G i α => G (α, i), fun F => rfl, fun G => rfl⟩
  let submoduleInProof_29 : Matrix (ι × Fin (N + 1)) (ι × Fin (N + 1)) (WittVectorSubfieldCarrier p) := Matrix.blockDiagonal fun _ => w
  have hsizeInProof_2 : OrthonormalCondition submoduleInProof_29 := ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl.SubmoduleZModCondition_5.isUnitWittVector
    (by rw [Matrix.det_blockDiagonal, Finset.prod_const]; exact hw.pow _)
  let bkImpl : ℕ → (ι × Fin (N + 1)) × Fin n → ℝ≥0 := fun k q => if (q.1.2 : ℕ) = k then a (q.1.1, q.2) else 0
  have logHeightLeFinrank : ∀ k (hk : k < N + 1), ξ Y submoduleInProof_29 (bkImpl k) = g k • ξ (fun α ω => E ω α) w a := by
    intro k hk
    rw [hElimIdentity_3 k]
    set t : Fin (N + 1) := ⟨k, hk⟩
    refine hwArtinLSeriesEq hξ withZeroInProof hsizeInProof_2 (Function.Embedding.sectL ι t)
      (Matrix.of fun α q => if q = (α, t) then 1 else 0) ?_ Y hY _ ?_ (IsUniformLocal.locInProof hE (g k)) (bkImpl k) a ?_
      fun q => if_pos rfl
    · refine Matrix.ext fun α q => ?_
      obtain ⟨β, j⟩ := q
      by_cases h : t = j
      · subst h
        simp [submoduleInProof_29, Matrix.blockDiagonal_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply]
      · simp [submoduleInProof_29, Matrix.blockDiagonal_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, h, Ne.symm h]
    · intro α ω
      simp [Y, MatrixMulApplyCondition, t, Matrix.of_apply]
    · rintro ⟨⟨β, j⟩, l⟩ h
      show (if (j : ℕ) = k then a (β, l) else 0) = 0
      rw [if_neg]
      intro hj
      exact h ⟨β, Prod.ext rfl (Fin.ext hj.symm)⟩
  have hzeroImpl : ξ Y submoduleInProof_29 0 = 0 := by
    have h0 := hξ.smul Y submoduleInProof_29 0 0 hY hsizeInProof_2
    rw [zero_smul, RadialMetricAction.zero_smul'] at h0
    exact h0
  have hsum : ∀ K, ξ Y submoduleInProof_29 (∑ k ∈ Finset.range K, bkImpl k) = ResidueGeometry.succBoxMem (fun k => ξ Y submoduleInProof_29 (bkImpl k)) K := by
    intro K
    induction K with
    | zero => rw [Finset.sum_range_zero, hzeroImpl]; rfl
    | succ K ih =>
      rw [Finset.sum_range_succ, hξ.add Y submoduleInProof_29 _ _ hY hsizeInProof_2, ih]
      rfl
  have hYIdentity_2 : conePairing (ξ Y submoduleInProof_29 (∑ k ∈ Finset.range N, bkImpl k)) (ξ Y submoduleInProof_29 (bkImpl N)) = 0 := by
    rw [hξ.gram Y submoduleInProof_29 _ _ hY hsizeInProof_2]
    refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun q' _ => ?_
    simp only [Ultralimits.cardEqT]
    split_ifs with h
    · by_cases hN : (q'.1.2 : ℕ) = N
      · have h0 : (∑ k ∈ Finset.range N, bkImpl k) q = 0 := by
          rw [Finset.sum_apply]
          refine Finset.sum_eq_zero fun k hk => ?_
          show (if (q.1.2 : ℕ) = k then a (q.1.1, q.2) else 0) = 0
          rw [if_neg]
          rw [h, hN]
          exact (Finset.mem_range.1 hk).ne'
        rw [h0]
        simp
      · have h0 : bkImpl N q' = 0 := if_neg hN
        rw [h0]
        simp
    · simp
  have hL : ResidueGeometry.succBoxMem (fun i => g i • ξ (fun α ω => E ω α) w a) N =
      ξ Y submoduleInProof_29 (∑ k ∈ Finset.range N, bkImpl k) := by
    rw [hsum N]
    exact succLe (N := N) (fun k hk => (logHeightLeFinrank k (by omega)).symm) N le_rfl
  rw [hL, ← logHeightLeFinrank N (Nat.lt_succ_self N)]
  exact hYIdentity_2

end ArtinLSeries.ProjectiveLineCones.SectLDetBlockDiagonalTheory
