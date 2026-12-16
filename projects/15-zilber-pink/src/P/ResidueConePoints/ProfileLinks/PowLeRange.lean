module
public import P.LogMeasureWeights.ConePointAverages.CardIdentity
public import P.LogMeasureWeights.ConePointAverages.MatrixCondition
public import P.ResidueConePoints.ProfileLinks.IntegrableLeDoubleFactorial
public import P.ResidueConePoints.ProfileLinks.IndicatorIdentityEqToNNReal
public import P.ResidueConePoints.ProfileLinks.SpanRange
public import P.PrimeDigitModels.DigitModelConstruction.SubmoduleZMod
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.DistEqZeroBot
public import P.PrimeDigitModels.DigitModelConstruction.FlatForallIff
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix
public import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.PrimeDigitModels.DigitModelConstruction.Shift
public import P.PrimeDigitModels.DigitModelConstruction.FlatEqv
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.MatrixIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms NatCastZmodValOnePointTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

omit [W.IsDense] in
private theorem spanInProof_4 {Ξ hyInProof_2 : W.M.F} (h : L2Filtration.IsOpposite Ξ hyInProof_2) {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (u i)) : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (boxSum s u) := by
  unfold boxSum
  have hl : ∀ i ∈ s.toList, L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact h.constInProof_4 0
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.stepInProof (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

omit [W.IsDense] in
private theorem submoduleMatrix_52 {Γ : Type} (Z : MixedSampleSpace → Γ) : ResidueGeometry.IsFixedByStabilizer Z (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [RadialMetricAction.valueEqZero_3]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [RadialMetricAction.valueEqZero_3]

omit [W.IsDense] in
private theorem submoduleMatrixGtSpan {Γ : Type} {Z : MixedSampleSpace → Γ} {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, ResidueGeometry.IsFixedByStabilizer Z (u i)) : ResidueGeometry.IsFixedByStabilizer Z (boxSum s u) := by
  unfold boxSum
  have hl : ∀ i ∈ s.toList, ResidueGeometry.IsFixedByStabilizer Z (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact submoduleMatrix_52 Z
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact ShareDistSmulTheory.submoduleMatrixGt (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

private theorem distIdentityHxEq {Γ Δ : Type} {Z₁ : MixedSampleSpace → Γ} {Z₂ : MixedSampleSpace → Δ} (hi : ResidueGeometry.Indep Z₁ Z₂)
    {x x' y : W.M.F} (hx : IsPolarToInvariants x) (hx' : IsPolarToInvariants x') (hxx : IsPolarToInvariants (x ⊞₂ x')) (fx : ResidueGeometry.IsFixedByStabilizer Z₁ x)
    (fx' : ResidueGeometry.IsFixedByStabilizer Z₁ x') (hy : ResidueGeometry.IsFixedByStabilizer Z₂ y) : (x ⊞₂ x') ⊞₂ y = x ⊞₂ (x' ⊞₂ y) := by
  have h := (distIdentity_2 hi hx hx' hxx fx fx' (submoduleMatrix_52 Z₂) hy).2.2
  rw [boxEqTop, xIdentity] at h
  exact h.symm

omit [W.IsDense] in
private theorem antiSubLeSelf (Ξ x : W.M.F) : ResidueGeometry.IsAsymptotic Ξ x x :=
  le_antisymm ((distMeasureLeDist Ξ x x).trans (by simp)) (distMeasureNonneg Ξ x x)

omit [Fact p.Prime] [W.IsDense] in
private theorem tsubLeSelf {α β : ℝ → ℝ≥0} (hα : IsBoundedWeight p α) (hβ : IsBoundedWeight p β) : IsBoundedWeight p (α - β) := by
  refine ⟨hα.1.sub hβ.1, ?_⟩
  obtain ⟨B, hB⟩ := hα.2
  refine ⟨B, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact tsub_le_self.trans (hB ⟨μ, hμ, rfl⟩)

private theorem indicatorIdentityMembership_2 (hE : IsUniformLocal (pairVariables E₁ E₂)) (v : OnePoint (ZMod p)) :
    ∃ 𝒦 : Set W.M.F, SmulBoxMatrixInfixlData 𝒦 ∧
      (∀ γ i, IsBoundedWeight p γ → i < n → D.weightedFiltration γ (onePointZMod (digitAt p i ∘ E₁) (digitAt p i ∘ E₂) v) ∈ 𝒦 ∧
        D.weightedFiltration γ (onePointZMod_2 (digitAt p i ∘ E₁) (digitAt p i ∘ E₂) v) ∈ 𝒦) ∧
      ∀ x ∈ 𝒦, IsPolarToInvariants x ∧ ResidueGeometry.IsFixedByStabilizer (pairVariables E₁ E₂) x := by
  have hd := IsUniformLocal.zModGt_9 hE
  set G : MixedSampleSpace → Fin 2 × Fin n → ZMod p := fun ω a => (digitAt p ↑a.2 ∘ ![E₁, E₂] a.1) ω with hG
  obtain ⟨T, hT0Impl, coefficientNormInProof⟩ : ∃ T : (Fin 2 × Fin n → ZMod p) ≃ (Fin 2 × Fin n → ZMod p),
      (∀ x (i : Fin n), T x (0, i) = onePointZMod (fun _ : Unit => x (0, i)) (fun _ => x (1, i)) v ()) ∧
      (∀ x (i : Fin n), T x (1, i) = onePointZMod_2 (fun _ : Unit => x (0, i)) (fun _ => x (1, i)) v ()) := by
    cases v with
    | infty =>
      refine ⟨⟨fun x a => x (Fin.rev a.1, a.2), fun x a => x (Fin.rev a.1, a.2), ?_, ?_⟩, ?_, ?_⟩
      · intro x; funext a; simp
      · intro x; funext a; simp
      · intro x i; rfl
      · intro x i; rfl
    | coe s =>
      refine ⟨⟨fun x a => if a.1 = 0 then x (0, a.2) + (s.val : ZMod p) * x (1, a.2) else x a,
        fun x a => if a.1 = 0 then x (0, a.2) - (s.val : ZMod p) * x (1, a.2) else x a, fun x => ?_, fun x => ?_⟩,
        ?_, ?_⟩
      · funext ⟨α, i⟩; fin_cases α <;> simp
      · funext ⟨α, i⟩; fin_cases α <;> simp
      · intro x i; simp [onePointZMod]
      · intro x i; simp [onePointZMod_2]
  have hU : IsUniformLocal fun ω => T (G ω) := ExportDependsOnTheory.submoduleIndep hd T
  obtain ⟨𝒦, hflatImpl, hAddBound_23, hfix, -⟩ := D.flat (E := fun a ω => T (G ω) a) hU
  refine ⟨𝒦, hflatImpl, fun γ i hγ hi => ⟨?_, ?_⟩, fun x hx => ⟨(hfix x hx).1, (hfix x hx).2.mono ?_⟩⟩
  · have h : onePointZMod (digitAt p i ∘ E₁) (digitAt p i ∘ E₂) v = fun ω => T (G ω) (0, ⟨i, hi⟩) := by
      funext ω; rw [hT0Impl]; cases v <;> simp [onePointZMod, hG]
    rw [h]; exact hAddBound_23 γ _ hγ
  · have h : onePointZMod_2 (digitAt p i ∘ E₁) (digitAt p i ∘ E₂) v = fun ω => T (G ω) (1, ⟨i, hi⟩) := by
      funext ω; rw [coefficientNormInProof]; cases v <;> simp [onePointZMod_2, hG]
    rw [h]; exact hAddBound_23 γ _ hγ
  · intro ω ω' h
    simp only [Prod.mk.injEq] at h
    have hEqOfMemReplicate : G ω = G ω' := by
      funext ⟨α, i⟩; fin_cases α <;> simp [hG, h.1, h.2]
    funext a; simp only [hEqOfMemReplicate]

private theorem indicatorIdentityIdentity_11 {e e' : MixedSampleSpace → ZMod p} (he : IsUniformLocal (pairVariables e e')) {α β : ℝ → ℝ≥0} (hα : IsBoundedWeight p α)
    (hβ : IsBoundedWeight p β) (hle : β ≤ α) (v : OnePoint (ZMod p)) :
    D.weightedFiltration α (onePointZMod e e' v) ⊞₂ D.weightedFiltration β (onePointZMod_2 e e' v) =
      D.weightedFiltration (α - β) (onePointZMod e e' v) ⊞₂ (D.weightedFiltration β e ⊞₂ D.weightedFiltration β e') := by
  have hd : IsBoundedWeight p (α - β) := by
    refine ⟨hα.1.sub hβ.1, ?_⟩
    obtain ⟨B, hB⟩ := hα.2
    refine ⟨B, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    exact tsub_le_self.trans (hB ⟨μ, hμ, rfl⟩)
  have hl := zModInfty (p := p) he v
  have hLogBound_36 : IsUniformLocal (onePointZMod e e' v) := (indepIff.mp hl.1).1
  obtain ⟨𝒦, hK, hmem, -⟩ := D.flat (E := ![onePointZMod e e' v, onePointZMod_2 e e' v]) (IsUniformLocal.finTwoArrowEquivFinCasesGt hl.1)
  have h1 : D.weightedFiltration (α - β) (onePointZMod e e' v) ∈ 𝒦 := by simpa using hmem _ 0 hd
  have h2 : D.weightedFiltration β (onePointZMod e e' v) ∈ 𝒦 := by simpa using hmem _ 0 hβ
  have h3 : D.weightedFiltration β (onePointZMod_2 e e' v) ∈ 𝒦 := by simpa using hmem _ 1 hβ
  have hsplit : D.weightedFiltration α (onePointZMod e e' v) = D.weightedFiltration (α - β) (onePointZMod e e' v) ⊞₂ D.weightedFiltration β (onePointZMod e e' v) := by
    rw [← D.add hd hβ hLogBound_36, tsub_add_cancel_of_le hle]
  rw [hsplit, hK.elimInProof h1 h2 h3, indicatorIdentityIdentity_7 D he hβ v]

private theorem toNNRealEqMeasure (hp : 3 ≤ p) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}
    (hca : ∀ v i, ∀ μ ∈ windowRange p, c v i μ ≤ a v i μ) (i : ℕ) :
    ∫ μ, (2 * (∑ v ∈ N, (((ZeroFreeHalfPlane.aevalEqRange p (a v i) - ZeroFreeHalfPlane.aevalEqRange p (c v i)) μ : ℝ) / 2 + ZeroFreeHalfPlane.aevalEqRange p (c v i) μ)) ^ 2 +
        ((μ.toNNReal * onePointZMod_7 N (fun v => (ZeroFreeHalfPlane.aevalEqRange p (a v i) - ZeroFreeHalfPlane.aevalEqRange p (c v i)) μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 /
          2) ∂D.m =
      ∫ μ in windowRange p, ((1 / 2) * (∑ v ∈ N, ((a v i μ : ℝ) + c v i μ)) ^ 2 +
        (1 / 2) * (toNNRealInProof_5 N (a - c) i μ : ℝ) ^ 2) ∂logMeasure p := by
  have hIooIdentity : MeasurableSet (windowRange p) := measurableSet_Ioo
  rw [D.measureIdentity_2 hp, ← integral_indicator hIooIdentity]
  congr 1
  funext μ
  by_cases hμ : μ ∈ windowRange p
  · rw [Set.indicator_of_mem hμ]
    simp only [ZeroFreeHalfPlane.aevalEqRange, Pi.sub_apply, Set.indicator_of_mem hμ, toNNRealInProof_5]
    have hs : ∑ v ∈ N, (((a v i μ - c v i μ : ℝ≥0) : ℝ) / 2 + (c v i μ : ℝ)) =
        (∑ v ∈ N, ((a v i μ : ℝ) + c v i μ)) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [NNReal.coe_sub (hca v i μ hμ)]
      ring
    rw [hs]
    ring
  · rw [Set.indicator_of_notMem hμ]
    have h0 : onePointZMod_7 N (fun _ => (0 : ℝ≥0)) = 0 := le_antisymm ((sumBound_6 N _).trans (by simp)) bot_le
    simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ, h0]

omit [W.IsDense] in
private theorem submoduleMatrixIndicatorIdentity_2 {e e' : MixedSampleSpace → ZMod p} (he : IsUniformLocal (pairVariables e e')) {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ)
    (v : OnePoint (ZMod p)) : ResidueGeometry.IsFixedByStabilizer (pairVariables e e') (D.weightedFiltration γ (onePointZMod_2 e e' v)) := by
  cases v with
  | infty =>
    have h := submoduleMatrixIndicatorIdentity D he hγ ((0 : ZMod p) : OnePoint (ZMod p))
    have hl : onePointZMod e e' ((0 : ZMod p) : OnePoint (ZMod p)) = e := by funext ω; simp [onePointZMod]
    rw [hl] at h
    simpa [onePointZMod_2] using h
  | coe s => simpa [onePointZMod_2, onePointZMod] using submoduleMatrixIndicatorIdentity D he hγ OnePoint.infty

omit [W.IsDense] in
private theorem zMod_162 {Δ : Type} (Z : MixedSampleSpace → Δ) {i k : ℕ} (hik : i < k) (hknImpl : k ≤ n) :
    IsDeterminedBy (pairVariables (digitAt p i ∘ E₁) (digitAt p i ∘ E₂)) (pairVariables Z (zModQ k ![E₁, E₂])) := by
  intro ω ω' h
  have hL := congrArg Prod.snd h
  have h0 := congrFun hL 0
  have h1 := congrFun hL 1
  simp only [zModQ, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  simp only [pairVariables, Function.comp]
  rw [← zModIdentity_7 hik hknImpl (E₁ ω), ← zModIdentity_7 hik hknImpl (E₂ ω), h0, h1, zModIdentity_7 hik hknImpl, zModIdentity_7 hik hknImpl]

private theorem submoduleMatrixEqRange (hE : IsUniformLocal (pairVariables E₁ E₂)) {Δ : Type} {Z : MixedSampleSpace → Δ}
    (hZImpl : ResidueGeometry.Indep (pairVariables E₁ E₂) Z) {α β : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (hα : ∀ v i, IsBoundedWeight p (α v i))
    (hβ : ∀ v i, IsBoundedWeight p (β v i)) (hle : ∀ v i, β v i ≤ α v i) (s : OnePoint (ZMod p)) (k : ℕ) (hk : k ≤ n) :
    ∀ {y : OnePoint (ZMod p) → W.M.F}, (∀ v ∈ N, ResidueGeometry.IsFixedByStabilizer Z (y v)) →
      radius (fibZMod p N (fun v => boxSum (Finset.range k) (fun i => D.weightedFiltration (α v i) (onePointZMod (digitAt p i ∘ E₁) (digitAt p i ∘ E₂) v) ⊞₂
              D.weightedFiltration (β v i) (onePointZMod_2 (digitAt p i ∘ E₁) (digitAt p i ∘ E₂) v)) ⊞₂ y v) s) ^ 2 =
        ∑ i ∈ Finset.range k, ∫ μ, (2 * (∑ v ∈ N, (((α v i - β v i) μ : ℝ) / 2 + β v i μ)) ^ 2 +
          ((μ.toNNReal * onePointZMod_7 N (fun v => (α v i - β v i) μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 / 2) ∂D.m +
        radius (fibZMod p N y s) ^ 2 := by
  induction k with
  | zero =>
    intro y hy
    simp [boxSum, xIdentity]
  | succ k ih =>
    intro y hy
    have hknImpl : k < n := hk
    have he : IsUniformLocal (pairVariables (digitAt p k ∘ E₁) (digitAt p k ∘ E₂)) := LevelLift.zMod_17 hE hknImpl
    have hVolumeBound : IsUniformLocal fun ω α => ![E₁, E₂] α ω := IsUniformLocal.finTwoArrowEquivFinCasesGt hE
    have logDiscr_22 := indepSubmoduleZMod hVolumeBound (i := k) hknImpl.le
    have hf1 : IsDeterminedBy (pairVariables (digitAt p k ∘ E₁) (digitAt p k ∘ E₂)) (submoduleZMod_39 k ![E₁, E₂]) := by
      intro ω ω' h
      have h0 := congrFun h ⟨((0 : Fin 2), ⟨k, hknImpl⟩), le_rfl⟩
      have h1 := congrFun h ⟨((1 : Fin 2), ⟨k, hknImpl⟩), le_rfl⟩
      simp only [submoduleZMod_39, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      simp only [pairVariables, Function.comp, h0, h1]
    have hi1 : ResidueGeometry.Indep (pairVariables (digitAt p k ∘ E₁) (digitAt p k ∘ E₂)) (zModQ k ![E₁, E₂]) :=
      logDiscr_22.symm.mono hf1 (fun _ _ h => h)
    have hpreimageSub : IsDeterminedBy (pairVariables (pairVariables (digitAt p k ∘ E₁) (digitAt p k ∘ E₂)) (zModQ k ![E₁, E₂])) (pairVariables E₁ E₂) := by
      intro ω ω' h
      have h1 : E₁ ω = E₁ ω' := congrArg Prod.fst h
      have h2 : E₂ ω = E₂ ω' := congrArg Prod.snd h
      refine Prod.ext (Prod.ext (by simp [h1]) (by simp [h2])) (funext fun α => ?_)
      fin_cases α <;> simp [zModQ, h1, h2]
    have hi2Impl := hZImpl.mono hpreimageSub (fun _ _ h => h)
    have hind := (Indep.elimInProof hi2Impl.symm hi1).2
    have hStabilizer : ∀ v, ∀ i < k, ResidueGeometry.IsFixedByStabilizer (pairVariables Z (zModQ k ![E₁, E₂]))
        (D.weightedFiltration (α v i) (onePointZMod (digitAt p i ∘ E₁) (digitAt p i ∘ E₂) v) ⊞₂
          D.weightedFiltration (β v i) (onePointZMod_2 (digitAt p i ∘ E₁) (digitAt p i ∘ E₂) v)) := by
      intro v i hi
      have heiImpl : IsUniformLocal (pairVariables (digitAt p i ∘ E₁) (digitAt p i ∘ E₂)) := LevelLift.zMod_17 hE (by omega)
      exact (ShareDistSmulTheory.submoduleMatrixGt (submoduleMatrixIndicatorIdentity D heiImpl (hα v i) v) (submoduleMatrixIndicatorIdentity_2 heiImpl (hβ v i) v)).mono
        (zMod_162 Z hi hknImpl.le)
    have hSubmoduleMatrix_2 : ∀ v ∈ N, ResidueGeometry.IsFixedByStabilizer (pairVariables Z (zModQ k ![E₁, E₂]))
        (boxSum (Finset.range k) (fun i => D.weightedFiltration (α v i) (onePointZMod (digitAt p i ∘ E₁) (digitAt p i ∘ E₂) v) ⊞₂
          D.weightedFiltration (β v i) (onePointZMod_2 (digitAt p i ∘ E₁) (digitAt p i ∘ E₂) v)) ⊞₂ y v) := by
      intro v hvImpl
      exact ShareDistSmulTheory.submoduleMatrixGt (submoduleMatrixGtSpan _ _ fun i hi => hStabilizer v i (Finset.mem_range.mp hi))
        ((hy v hvImpl).mono (fun _ _ h => congrArg Prod.fst h))
    have hsplit : ∀ v ∈ N,
        boxSum (Finset.range (k + 1)) (fun i => D.weightedFiltration (α v i) (onePointZMod (digitAt p i ∘ E₁) (digitAt p i ∘ E₂) v) ⊞₂
          D.weightedFiltration (β v i) (onePointZMod_2 (digitAt p i ∘ E₁) (digitAt p i ∘ E₂) v)) ⊞₂ y v =
        (D.weightedFiltration (α v k - β v k) (onePointZMod (digitAt p k ∘ E₁) (digitAt p k ∘ E₂) v) ⊞₂
          (D.weightedFiltration (β v k) (digitAt p k ∘ E₁) ⊞₂ D.weightedFiltration (β v k) (digitAt p k ∘ E₂))) ⊞₂
          (boxSum (Finset.range k) (fun i => D.weightedFiltration (α v i) (onePointZMod (digitAt p i ∘ E₁) (digitAt p i ∘ E₂) v) ⊞₂
            D.weightedFiltration (β v i) (onePointZMod_2 (digitAt p i ∘ E₁) (digitAt p i ∘ E₂) v)) ⊞₂ y v) := by
      intro v hvImpl
      obtain ⟨𝒦, spanInProof_19, hmem, hprop⟩ := indicatorIdentityMembership_2 (D := D) hE v
      have hP : ∀ i < n, (D.weightedFiltration (α v i) (onePointZMod (digitAt p i ∘ E₁) (digitAt p i ∘ E₂) v) ⊞₂
          D.weightedFiltration (β v i) (onePointZMod_2 (digitAt p i ∘ E₁) (digitAt p i ∘ E₂) v)) ∈ 𝒦 := fun i hi =>
        spanInProof_19.box _ (hmem _ i (hα v i) hi).1 _ (hmem _ i (hβ v i) hi).2
      have hR : boxSum (Finset.range k) (fun i => D.weightedFiltration (α v i) (onePointZMod (digitAt p i ∘ E₁) (digitAt p i ∘ E₂) v) ⊞₂
          D.weightedFiltration (β v i) (onePointZMod_2 (digitAt p i ∘ E₁) (digitAt p i ∘ E₂) v)) ∈ 𝒦 :=
        spanInProof_19.spanMembership fun i hi => hP i (by simp at hi; omega)
      rw [IndepIsDenseTheory.spanIdentity_22 spanInProof_19 (fun i hi => hP i (by omega)), boxMidIdentityEq (boxSum _ _)]
      rw [distIdentityHxEq hZImpl (hprop _ (hP k hknImpl)).1 (hprop _ hR).1 (hprop _ (spanInProof_19.box _ (hP k hknImpl) _ hR)).1
        (hprop _ (hP k hknImpl)).2 (hprop _ hR).2 (hy v hvImpl)]
      rw [indicatorIdentityIdentity_11 he (hα v k) (hβ v k) (hle v k) v]
    have nextCoeffInProof := indicatorIdentityEqToNNReal D he hind N (fun v => α v k - β v k) (fun v => β v k)
      (fun v => tsubLeSelf (hα v k) (hβ v k)) (fun v => hβ v k) hSubmoduleMatrix_2 s
    rw [memMapInvFunEq hsplit s, nextCoeffInProof, ih (by omega) hy, Finset.sum_range_succ]
    ring

theorem powLeRange {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, MeasurableCondition n (a v)) (hc : ∀ v, MeasurableCondition n (c v))
    (hca : ∀ v i, ∀ μ ∈ windowRange p, c v i μ ≤ a v i μ) (hE : IsUniformLocal (pairVariables E₁ E₂)) {Δ : Type} {Z : MixedSampleSpace → Δ}
    (hZImpl : Indep (pairVariables E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, IsFixedByStabilizer Z (y v)) (s : OnePoint (ZMod p)) :
    radius (fibZMod p N (fun v => labSpanRange S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s) ^ 2 ≤
      ∑ m ∈ Finset.range n, ∫ μ in windowRange p, ((1 / 2) * (∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) ^ 2 +
        (1 / 2) * (toNNRealInProof_5 N (a - c) m μ : ℝ) ^ 2) ∂logMeasure p + radius (fibZMod p N y s) ^ 2 := by

  rcases n with _ | j
  · have h0 : ∀ v, labSpanRange S 0 (a v) (c v) E₁ E₂ v ⊞₂ y v = y v := by
      intro v
      simp [labSpanRange, lab, spanRange, boxSum, xIdentity]
    simp only [h0, Finset.range_zero, Finset.sum_empty, zero_add, le_refl]
  · have hp : 3 ≤ p := le_trans (by norm_num) S.seven_le
    have hVolumeBound : IsUniformLocal fun ω α => ![E₁, E₂] α ω := IsUniformLocal.finTwoArrowEquivFinCasesGt hE
    have valueInProof_5 : ResidueGeometry.Indep (fun ω α => ![E₁, E₂] α ω) Z := hZImpl.mono (by
      intro ω ω' h
      have h1 : E₁ ω = E₁ ω' := congrArg Prod.fst h
      have h2 : E₂ ω = E₂ ω' := congrArg Prod.snd h
      funext α
      fin_cases α <;> simp [h1, h2]) (fun _ _ h => h)
    obtain ⟨B, hB, hBZ⟩ := IsUniformLocal.rangeIdentity hVolumeBound valueInProof_5
    obtain ⟨hyInProof_2, ihInProof_2, -, -, hoff, hcongInProof_3⟩ := existsSpanUnivMatrixCondition (W := W) hVolumeBound hB
    have hCoeffDistinct : ∀ v i, ZeroFreeHalfPlane.aevalEqRange p (c v i) ≤ ZeroFreeHalfPlane.aevalEqRange p (a v i) := by
      intro v i μ
      unfold ZeroFreeHalfPlane.aevalEqRange
      by_cases hμ : μ ∈ windowRange p
      · rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ]
        exact hca v i μ hμ
      · rw [Set.indicator_of_notMem hμ, Set.indicator_of_notMem hμ]
    have hlab : ∀ v, spanRange_20 D (j + 1) (a v) (c v) E₁ E₂ v = boxSum (Finset.range (j + 1)) (fun i =>
        D.weightedFiltration (ZeroFreeHalfPlane.aevalEqRange p (a v i)) (onePointZMod (digitAt p i ∘ E₁) (digitAt p i ∘ E₂) v) ⊞₂
          D.weightedFiltration (ZeroFreeHalfPlane.aevalEqRange p (c v i)) (onePointZMod_2 (digitAt p i ∘ E₁) (digitAt p i ∘ E₂) v)) := by
      intro v
      obtain ⟨𝒦, spanInProof_19, hmem, -⟩ := indicatorIdentityMembership_2 (D := D) hE v
      rw [spanInProof_19.spanIdentity_5 (fun i hi => (hmem _ i (indicatorMeasurableSetIoo (ha v) i) (Finset.mem_range.mp hi)).1)
        (fun i hi => (hmem _ i (indicatorMeasurableSetIoo (hc v) i) (Finset.mem_range.mp hi)).2)]
      rfl
    have hfd : ∀ i, IsDeterminedBy (pairVariables (digitAt p i ∘ E₁) (digitAt p i ∘ E₂)) (fun ω α => digitAt p i (![E₁, E₂] α ω)) := by
      intro i ω ω' h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      simp only [pairVariables, Function.comp, h0, h1]
    have hSpanUnivEqBy : ∀ v, L2Filtration.PairingsCancelOnSteps (spanUniv_4 W (j + 1) ![E₁, E₂]) hyInProof_2 (spanRange_20 D (j + 1) (a v) (c v) E₁ E₂ v) := by
      intro v
      rw [hlab v]
      refine spanInProof_4 ihInProof_2 _ _ fun i hi => ihInProof_2.stepInProof ?_ ?_
      · exact hcongInProof_3 i (Finset.mem_range.mp hi) _
          ((submoduleMatrixIndicatorIdentity D (LevelLift.zMod_17 hE (Finset.mem_range.mp hi)) (indicatorMeasurableSetIoo (ha v) i) v).mono (hfd i))
      · exact hcongInProof_3 i (Finset.mem_range.mp hi) _
          ((submoduleMatrixIndicatorIdentity_2 (LevelLift.zMod_17 hE (Finset.mem_range.mp hi)) (indicatorMeasurableSetIoo (hc v) i) v).mono (hfd i))
    have edgeInProof_6 : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps (spanUniv_4 W (j + 1) ![E₁, E₂]) hyInProof_2 (spanRange_20 D (j + 1) (a v) (c v) E₁ E₂ v ⊞₂ y v) :=
      fun v hvImpl => ihInProof_2.stepInProof (hSpanUnivEqBy v) (hoff _ ((hy v hvImpl).existsMvPolynomialAeval hBZ))
    have valuationAlgebraMap_5 : ∀ v ∈ N, ResidueGeometry.IsAsymptotic (spanUniv_4 W (j + 1) ![E₁, E₂]) (labSpanRange S (j + 1) (a v) (c v) E₁ E₂ v ⊞₂ y v)
        (spanRange_20 D (j + 1) (a v) (c v) E₁ E₂ v ⊞₂ y v) := by
      intro v hvImpl
      refine (matrixInProof_107 ihInProof_2 (hSpanUnivEqBy v) (hoff _ ((hy v hvImpl).existsMvPolynomialAeval hBZ))
        (spanUnivSpanRange S (ha v) (hc v) hE v) (antiSubLeSelf _ _)).2 ?_
      obtain ⟨𝒦, spanInProof_19, hmem, hprop⟩ := indicatorIdentityMembership_2 (D := D) hE v
      have hdl : spanRange_20 D (j + 1) (a v) (c v) E₁ E₂ v ∈ 𝒦 := by
        rw [hlab v]
        exact spanInProof_19.spanMembership fun i hi => spanInProof_19.box _ (hmem _ i (indicatorMeasurableSetIoo (ha v) i) (Finset.mem_range.mp hi)).1 _
          (hmem _ i (indicatorMeasurableSetIoo (hc v) i) (Finset.mem_range.mp hi)).2
      have hl := zModInfty (p := p) hE v
      have hlinImpl : IsPolarToInvariants (labSpanRange S (j + 1) (a v) (c v) E₁ E₂ v) :=
        LevelLift.matrixCondition_12 (spanRange_4 S (ha v)) (spanRange_4 S (hc v)) hl.1
      have hfl : ResidueGeometry.IsFixedByStabilizer (pairVariables E₁ E₂) (labSpanRange S (j + 1) (a v) (c v) E₁ E₂ v) :=
        ShareDistSmulTheory.submoduleMatrixGt ((submoduleMatrixSpanRange S (ha v) hl.1.computableGt).mono fun ω ω' h => congrArg Prod.fst (hl.2.1 ω ω' h))
          ((submoduleMatrixSpanRange S (hc v) hl.1.snd).mono fun ω ω' h => congrArg Prod.snd (hl.2.1 ω ω' h))
      rw [matrixEqZero_3 hZImpl (hprop _ hdl).1 (hprop _ hdl).2 (hy v hvImpl), matrixEqZero_3 hZImpl hlinImpl hfl (hy v hvImpl)]
    have h1 := (cardInProof_25 ihInProof_2 N edgeInProof_6 valuationAlgebraMap_5 s).1
    have hcong : fibZMod p N (fun v => spanRange_20 D (j + 1) (a v) (c v) E₁ E₂ v ⊞₂ y v) s =
        fibZMod p N (fun v => boxSum (Finset.range (j + 1)) (fun i =>
          D.weightedFiltration (ZeroFreeHalfPlane.aevalEqRange p (a v i)) (onePointZMod (digitAt p i ∘ E₁) (digitAt p i ∘ E₂) v) ⊞₂
            D.weightedFiltration (ZeroFreeHalfPlane.aevalEqRange p (c v i)) (onePointZMod_2 (digitAt p i ∘ E₁) (digitAt p i ∘ E₂) v)) ⊞₂ y v) s :=
      memMapInvFunEq (fun v _ => by rw [hlab v]) s
    rw [hcong] at h1
    have h2 := submoduleMatrixEqRange (D := D) (N := N) hE hZImpl (α := fun v i => ZeroFreeHalfPlane.aevalEqRange p (a v i))
      (β := fun v i => ZeroFreeHalfPlane.aevalEqRange p (c v i)) (fun v i => indicatorMeasurableSetIoo (ha v) i) (fun v i => indicatorMeasurableSetIoo (hc v) i) hCoeffDistinct s
      (j + 1) le_rfl hy
    have h3 := pow_le_pow_left₀ (valueNonneg _) h1 2
    rw [h2] at h3
    refine h3.trans (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl fun i _ => toNNRealEqMeasure (D := D) hp hca i

end ZeroFreeHalfPlane.Cone
