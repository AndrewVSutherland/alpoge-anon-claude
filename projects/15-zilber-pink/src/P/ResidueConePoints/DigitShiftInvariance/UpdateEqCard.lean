module
public import P.LogMeasureWeights.ConePointAverages.DistLeCard
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.TowerConstants
public import P.LogMeasureWeights.WeightFamilyBounds.SubmoduleZMod
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.Trans
public import P.Framework.PrimePowerFiltrations.EquivariantRules.SubmoduleMatrix
public import P.PrimeDigitModels.GoodRuleTowers.FinsuppEqAdd
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}
variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : MixedSampleSpace → σ → ZMod (p ^ n)}

omit [W.IsDense] in
theorem spanRangeIdentity_15 (a : ℕ → ℝ → ℝ≥0) (E : MixedSampleSpace → ZMod (p ^ n)) :
    spanRange S n a E = spanRange S n (fun m => ZeroFreeHalfPlane.aevalEqRange p (a m)) E := by
  have h : ∀ m, ZeroFreeHalfPlane.aevalEqRange p (a m - a (m + 1)) = ZeroFreeHalfPlane.aevalEqRange p (ZeroFreeHalfPlane.aevalEqRange p (a m) - ZeroFreeHalfPlane.aevalEqRange p (a (m + 1))) := by
    intro m
    funext μ
    simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator, Pi.sub_apply]
    split_ifs <;> simp
  unfold spanRange
  congr 1
  funext m
  rw [h m]

omit [Fact p.Prime] in
private theorem indicatorEq (f : ℝ → ℝ≥0) : ZeroFreeHalfPlane.aevalEqRange p (ZeroFreeHalfPlane.aevalEqRange p f) = ZeroFreeHalfPlane.aevalEqRange p f := by
  funext μ
  simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator]
  split_ifs <;> rfl

private abbrev TopGoodCutEqnData (α γ : σ) : Type := {β : σ // β ≠ α ∧ β ≠ γ}

private theorem coneIdentity_28 (hA : ∀ β, MeasurableCondition n (A β)) {α γ : σ} (hαγ : α ≠ γ) {G : MixedSampleSpace → σ → ZMod (p ^ n)}
    (hG : IsUniformLocal G) :
    lNeCard S n A G = (spanRange S n (A α) (fun ω => G ω α) ⊞₂ spanRange S n (A γ) (fun ω => G ω γ)) ⊞₂
      lNeCard S n (fun β : TopGoodCutEqnData α γ => A β) (fun ω β => G ω β) := by
  obtain ⟨ℒ, coneInProof_45, hmem, -, -⟩ := S.matrixEqZero_5 (E := fun β ω => G ω β) hG
  have hu : ∀ β, spanRange S n (A β) (fun ω => G ω β) ∈ ℒ := fun β => hmem β _ (coneSpanRange S (hA β))
  have huniv : (Finset.univ : Finset σ) =
      insert α (insert γ (Finset.univ.map (Function.Embedding.subtype _ : TopGoodCutEqnData α γ ↪ σ))) := by
    ext β
    by_cases h1 : β = α
    · simp [h1]
    by_cases h2 : β = γ
    · simp [h2]
    · simp [h1, h2]
  have hUnivIdentity_10 : γ ∉ Finset.univ.map (Function.Embedding.subtype _ : TopGoodCutEqnData α γ ↪ σ) := by simp
  have hnα : α ∉ insert γ (Finset.univ.map (Function.Embedding.subtype _ : TopGoodCutEqnData α γ ↪ σ)) := by
    simp [hαγ]
  simp only [lNeCard]
  rw [huniv, spanIdentity_4 coneInProof_45 hnα (fun i _ => hu i), spanIdentity_4 coneInProof_45 hUnivIdentity_10 (fun i _ => hu i),
    coneInProof_45.spanIdentity_7 _ (fun i _ => hu _), ← coneInProof_45.elimInProof (hu α) (hu γ) (coneInProof_45.spanMembership fun i _ => hu _)]
  rfl

omit [W.IsDense] in
private theorem zModGt_3 (hF : IsUniformLocal F) {α γ : σ} (hαγ : α ≠ γ) :
    IsUniformLocal (pairVariables (fun ω (β : TopGoodCutEqnData α γ) => F ω β) (pairVariables (fun ω => F ω α) (fun ω => F ω γ))) := by
  let f : (σ → ZMod (p ^ n)) →+ (TopGoodCutEqnData α γ → ZMod (p ^ n)) × (ZMod (p ^ n) × ZMod (p ^ n)) :=
    { toFun := fun g => (fun β => g β, (g α, g γ)), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hs : Function.Surjective f := by
    rintro ⟨r, x, y⟩
    refine ⟨fun β => if h : β = α then x else if h' : β = γ then y else r ⟨β, h, h'⟩, ?_⟩
    refine Prod.ext (funext fun β => ?_) (Prod.ext ?_ ?_)
    · simp [f, β.2.1, β.2.2]
    · simp [f]
    · simp [f, hαγ.symm]
  exact hF.comp (cardEqFintypeCardCardSubtype f hs)

omit [W.IsDense] in
private theorem updateGt_9 (hF : IsUniformLocal F) {α γ : σ} (hαγ : α ≠ γ) (c : ZMod (p ^ n)) :
    IsUniformLocal fun ω => Function.update (F ω) α (F ω α + c * F ω γ) := by
  let e : (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) :=
    { toFun := fun g => Function.update g α (g α + c * g γ)
      invFun := fun g => Function.update g α (g α - c * g γ)
      left_inv := fun g => by
        funext β
        by_cases h : β = α
        · rw [h]; simp [Function.update_of_ne hαγ.symm]
        · simp [Function.update_of_ne h]
      right_inv := fun g => by
        funext β
        by_cases h : β = α
        · rw [h]; simp [Function.update_of_ne hαγ.symm]
        · simp [Function.update_of_ne h] }
  exact ExportDependsOnTheory.submoduleIndep hF e

omit [W.IsDense] in
private theorem algebraicIndependentAdjoin {Δ : Type} {Z : MixedSampleSpace → Δ} (hF : IsUniformLocal F) (hZImpl : Indep F Z) {α γ : σ} (hαγ : α ≠ γ) :
    Indep (pairVariables (fun ω => F ω α) (fun ω => F ω γ)) (pairVariables Z (fun ω (β : TopGoodCutEqnData α γ) => F ω β)) := by
  have h' := (indepIff.1 (zModGt_3 hF hαγ)).2.2
  have h : Indep Z (pairVariables (fun ω (β : TopGoodCutEqnData α γ) => F ω β) (pairVariables (fun ω => F ω α) (fun ω => F ω γ))) :=
    hZImpl.symm.mono (fun _ _ e => e) (fun ω ω' e => by simp only [pairVariables, e])
  exact (Indep.elimInProof h h').1.symm

private theorem updateIdentity_25 {B : σ → ℕ → ℝ → ℝ≥0} (hB : ∀ β, MeasurableCondition n (B β)) (hF : IsUniformLocal F) {α γ : σ}
    (hαγ : α ≠ γ) (v : ZMod p) :
    lNeCard S n B (fun ω => Function.update (F ω) α
      (onePointZMod (fun ω' => F ω' α) (fun ω' => F ω' γ) (v : OnePoint (ZMod p)) ω)) =
      labSpanRange S n (B α) (B γ) (fun ω => F ω α) (fun ω => F ω γ) v ⊞₂
        lNeCard S n (fun β : TopGoodCutEqnData α γ => B β) fun ω β => F ω β := by
  have hl : ∀ ω, onePointZMod (fun ω' => F ω' α) (fun ω' => F ω' γ) (v : OnePoint (ZMod p)) ω =
      F ω α + ((v.val : ℕ) : ZMod (p ^ n)) * F ω γ := fun ω => rfl
  simp only [hl]
  rw [coneIdentity_28 S hB hαγ (updateGt_9 hF hαγ ((v.val : ℕ) : ZMod (p ^ n)))]
  simp only [Function.update_self, Function.update_of_ne hαγ.symm]
  have hr : (fun ω (β : TopGoodCutEqnData α γ) => Function.update (F ω) α (F ω α + ((v.val : ℕ) : ZMod (p ^ n)) * F ω γ) β) =
      fun ω (β : TopGoodCutEqnData α γ) => F ω β := by
    funext ω β
    exact Function.update_of_ne β.2.1 _ _
  rw [hr]
  rfl

omit [W.IsDense] in
theorem updateIdentity_10 {α γ : σ} (hαγ : α ≠ γ) (a' c' : ℕ → ℝ → ℝ≥0) (G : MixedSampleSpace → σ → ZMod (p ^ n)) :
    lNeCard S n (Function.update (Function.update A α a') γ c') G =
      lNeCard S n (Function.update (Function.update A α (fun m => ZeroFreeHalfPlane.aevalEqRange p (a' m))) γ
        (fun m => ZeroFreeHalfPlane.aevalEqRange p (c' m))) G := by
  unfold lNeCard
  congr 1
  funext β
  rw [spanRangeIdentity_15 S, spanRangeIdentity_15 S (Function.update (Function.update A α _) γ _ β)]
  congr 1
  funext m
  by_cases h2 : β = γ
  · rw [h2]
    simp [indicatorEq]
  by_cases h1 : β = α
  · rw [h1]
    simp [Function.update_of_ne hαγ, indicatorEq]
  · simp [Function.update_of_ne h1, Function.update_of_ne h2]

omit [Fact p.Prime] [Fintype σ] in
theorem measurableConditionGt_6 (hA : ∀ β, MeasurableCondition n (A β)) {α γ : σ} (hαγ : α ≠ γ) {a' c' : ℕ → ℝ → ℝ≥0}
    (ha' : MeasurableCondition n fun m => ZeroFreeHalfPlane.aevalEqRange p (a' m)) (hc' : MeasurableCondition n fun m => ZeroFreeHalfPlane.aevalEqRange p (c' m)) (β : σ) :
    MeasurableCondition n (Function.update (Function.update A α (fun m => ZeroFreeHalfPlane.aevalEqRange p (a' m))) γ
      (fun m => ZeroFreeHalfPlane.aevalEqRange p (c' m)) β) := by
  by_cases h2 : β = γ
  · rw [h2]
    simpa using hc'
  by_cases h1 : β = α
  · rw [h1]
    simpa [Function.update_of_ne hαγ] using ha'
  · simpa [Function.update_of_ne h1, Function.update_of_ne h2] using hA β

omit [Fact p.Prime] [Fintype σ] in
private theorem updateIdentity_26 {α γ : σ} (hαγ : α ≠ γ) (a' c' : ℕ → ℝ → ℝ≥0) (β : σ) (i : ℕ) :
    ZeroFreeHalfPlane.aevalEqRange p (Function.update (Function.update A α (fun m => ZeroFreeHalfPlane.aevalEqRange p (a' m))) γ
      (fun m => ZeroFreeHalfPlane.aevalEqRange p (c' m)) β i) = ZeroFreeHalfPlane.aevalEqRange p (Function.update (Function.update A α a') γ c' β i) := by
  by_cases h2 : β = γ
  · rw [h2]
    simp [indicatorEq]
  by_cases h1 : β = α
  · rw [h1]
    simp [Function.update_of_ne hαγ, indicatorEq]
  · simp [Function.update_of_ne h1, Function.update_of_ne h2]

theorem spanRangeIdentity_19 {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c)
    (h : ∀ m, ∀ μ ∈ windowRange p, a (m + 1) μ ≤ c m μ) (hE : IsUniformLocal (pairVariables E₁ E₂)) (v : ℤ) :
    labSpanRange S n a c E₁ E₂ (SrcSubMembershipConstSrcData.existsIdealMvPolynomial p v) =
      spanRange S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ spanRange S n c E₂ := by
  rw [spanRangeIdentity_14 S ha hc h hE (v' := (((v : ZMod p).val : ℕ) : ℤ)) (by simp)]
  simp only [Int.cast_natCast]
  rfl

theorem updateIdentity_7 {B : σ → ℕ → ℝ → ℝ≥0} (hB : ∀ β, MeasurableCondition n (B β)) (hF : IsUniformLocal F) {α γ : σ}
    (hαγ : α ≠ γ) (h : ∀ m, ∀ μ ∈ windowRange p, B α (m + 1) μ ≤ B γ m μ) (v : ℤ) :
    lNeCard S n B (fun ω => Function.update (F ω) α (F ω α + (v : ZMod (p ^ n)) * F ω γ)) =
      lNeCard S n B (fun ω => Function.update (F ω) α
        (onePointZMod (fun ω' => F ω' α) (fun ω' => F ω' γ) (SrcSubMembershipConstSrcData.existsIdealMvPolynomial p v) ω)) := by
  have hE : IsUniformLocal (pairVariables (fun ω => F ω α) (fun ω => F ω γ)) := ExportDependsOnTheory.submoduleHASubmodule (zModGt_3 hF hαγ)
  rw [updateIdentity_25 S hB hF hαγ, coneIdentity_28 S hB hαγ (updateGt_9 hF hαγ _),
    spanRangeIdentity_19 S (hB α) (hB γ) h hE v]
  simp only [Function.update_self, Function.update_of_ne hαγ.symm]
  have hr : (fun ω (β : TopGoodCutEqnData α γ) => Function.update (F ω) α (F ω α + (v : ZMod (p ^ n)) * F ω γ) β) =
      fun ω (β : TopGoodCutEqnData α γ) => F ω β := by
    funext ω β
    exact Function.update_of_ne β.2.1 _ _
  rw [hr]

theorem updateEqCard (hW : IooCondition) (hA : ∀ β, MeasurableCondition n (A β)) {α γ : σ} (hαγ : α ≠ γ)
    (hac : ∀ i, ∀ μ ∈ windowRange p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ windowRange p, A α m μ = A γ m μ ∨
      (2 * μ / N.card ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ))
    (hN : ∀ v ∈ N, v ≠ OnePoint.infty) (hF : IsUniformLocal F) {Δ : Type} {Z : MixedSampleSpace → Δ} (hZImpl : Indep F Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, IsFixedByStabilizer Z (y v)) (s : ZMod p) :
    fibZMod p N (fun v => lNeCard S n A (fun ω => Function.update (F ω) α (onePointZMod (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v) s =
      (N.card : ℝ≥0) • lNeCard S n (Function.update (Function.update A α (A α - toNNRealInProof_6 N.card (A α) (A γ))) γ (A γ + toNNRealInProof_6 N.card (A α) (A γ))) (fun ω => Function.update (F ω) α (onePointZMod (fun ω' => F ω' α) (fun ω' => F ω' γ) (s : OnePoint (ZMod p)) ω)) ⊞₂ fibZMod p N y s := by
  have hu := zModGt_3 hF hαγ
  have hE : IsUniformLocal (pairVariables (fun ω => F ω α) (fun ω => F ω γ)) := ExportDependsOnTheory.submoduleHASubmodule hu
  have hLinearIndependentGt : IsUniformLocal fun ω (β : TopGoodCutEqnData α γ) => F ω β := ExportDependsOnTheory.submoduleSubmoduleHA hu
  have hind := algebraicIndependentAdjoin hF hZImpl hαγ
  have realInProof_42 : Indep (fun ω (β : TopGoodCutEqnData α γ) => F ω β) Z :=
    hZImpl.mono (fun ω ω' e => by simp only [e]) (fun _ _ e => e)
  have hAr : ∀ β : TopGoodCutEqnData α γ, MeasurableCondition n (A β) := fun β => hA β
  have commuteInProof_56 : IsPolarToInvariants (lNeCard S n (fun β : TopGoodCutEqnData α γ => A β) fun ω β => F ω β) := (spanIdentityEqv S hAr).isCentered _ hLinearIndependentGt
  have hSubalgebraEndMembership : IsFixedByStabilizer (fun ω (β : TopGoodCutEqnData α γ) => F ω β) (lNeCard S n (fun β : TopGoodCutEqnData α γ => A β) fun ω β => F ω β) :=
    submoduleMatrix_15 S hAr hLinearIndependentGt
  have hHfIdentity := hSubalgebraEndMembership.mono (ExportDependsOnTheory.submoduleInjective_2 Z (fun ω (β : TopGoodCutEqnData α γ) => F ω β))
  have hyf : ∀ v ∈ N, IsFixedByStabilizer (pairVariables Z fun ω (β : TopGoodCutEqnData α γ) => F ω β) (y v) :=
    fun v hvImpl => (hy v hvImpl).mono (ExportDependsOnTheory.submoduleInjective _ _)
  obtain ⟨ha', hc', -⟩ := measurableConditionLeToNNReal hW (hA α) (hA γ) hac hk hd
  have hL : ∀ v ∈ N, lNeCard S n A (fun ω => Function.update (F ω) α
      (onePointZMod (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v =
      labSpanRange S n (A α) (A γ) (fun ω => F ω α) (fun ω => F ω γ) v ⊞₂
        ((lNeCard S n (fun β : TopGoodCutEqnData α γ => A β) fun ω β => F ω β) ⊞₂ y v) := by
    intro v hvImpl
    induction v using OnePoint.rec with
    | infty => exact absurd rfl (hN _ hvImpl)
    | coe v =>
      rw [updateIdentity_25 S hA hF hαγ v]
      obtain ⟨hXN, hFDivisibility⟩ := MvPolynomialPolynomialConstBallData.matrixConditionSubmoduleMatrix_2 S (hA α) (hA γ) hE (v : OnePoint (ZMod p))
      exact (distIdentity_3 hind hXN hFDivisibility hHfIdentity (hyf _ hvImpl)).2.symm
  have hc := cardIdentity_9 S hW (hA α) (hA γ) hac hk hd hE hind
    (y := fun v => (lNeCard S n (fun β : TopGoodCutEqnData α γ => A β) fun ω β => F ω β) ⊞₂ y v)
    (fun v hvImpl => InjInjectivePadicValNatData.submoduleMatrixGt hHfIdentity (hyf v hvImpl)) (s : OnePoint (ZMod p))
  rw [OnePointMeasurableRealToNNRealTheory.memMapInvFunEq N _ hL, hc, cardIdentity_30 N realInProof_42 commuteInProof_56 hSubalgebraEndMembership hy]
  have hX' : labSpanRange S n (A α - toNNRealInProof_6 N.card (A α) (A γ)) (A γ + toNNRealInProof_6 N.card (A α) (A γ))
      (fun ω => F ω α) (fun ω => F ω γ) (s : OnePoint (ZMod p)) =
      labSpanRange S n (fun m => ZeroFreeHalfPlane.aevalEqRange p (A α m - toNNRealInProof_6 N.card (A α) (A γ) m))
        (fun m => ZeroFreeHalfPlane.aevalEqRange p (A γ m + toNNRealInProof_6 N.card (A α) (A γ) m))
        (fun ω => F ω α) (fun ω => F ω γ) (s : OnePoint (ZMod p)) := by
    unfold labSpanRange lab
    rw [spanRangeIdentity_15 S (A α - _), spanRangeIdentity_15 S (A γ + _)]
    rfl
  obtain ⟨hMulIdentity_39, hHaHc⟩ := MvPolynomialPolynomialConstBallData.matrixConditionSubmoduleMatrix_2 S ha' hc' hE (s : OnePoint (ZMod p))
  rw [hX', (distIdentity_3 hind (hMulIdentity_39.smul _) (InjInjectivePadicValNatData.submoduleMatrix_7 hHaHc _) (InjInjectivePadicValNatData.submoduleMatrix_7 hHfIdentity _)
    (AddEquivToEquivTheory.submoduleMatrix_48 hyf _)).2, ← boxIdentity, updateIdentity_10 S hαγ]
  have hB : ∀ β, MeasurableCondition n (Function.update (Function.update A α
      (fun m => ZeroFreeHalfPlane.aevalEqRange p ((A α - toNNRealInProof_6 N.card (A α) (A γ)) m))) γ
      (fun m => ZeroFreeHalfPlane.aevalEqRange p ((A γ + toNNRealInProof_6 N.card (A α) (A γ)) m)) β) := by
    intro β
    by_cases h2 : β = γ
    · rw [h2]
      simpa using hc'
    by_cases h1 : β = α
    · rw [h1]
      simpa [Function.update_of_ne hαγ] using ha'
    · simpa [Function.update_of_ne h1, Function.update_of_ne h2] using hA β
  rw [updateIdentity_25 S hB hF hαγ s]
  simp only [Function.update_self, Function.update_of_ne hαγ]
  congr 3
  congr 1
  funext β
  simp [Function.update_of_ne β.2.1, Function.update_of_ne β.2.2]

theorem updateEqCard_2 (hW : IooCondition) (hA : ∀ β, MeasurableCondition n (A β)) {α γ : σ} (hαγ : α ≠ γ)
    (hac : ∀ i, ∀ μ ∈ windowRange p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ windowRange p, A α m μ = A γ m μ ∨
      (2 * μ / N.card ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ))
    (hN : ∀ v ∈ N, v ≠ OnePoint.infty) (hF : IsUniformLocal F) {Δ : Type} {Z : MixedSampleSpace → Δ} (hZImpl : Indep F Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, IsFixedByStabilizer Z (y v)) (s : ZMod p) :
    radius (fibZMod p N (fun v => lNeCard S n A (fun ω => Function.update (F ω) α (onePointZMod (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v) s) ^ 2 =
      (N.card : ℝ) ^ 2 * ∑ β, cardEqT p n ((Function.update (Function.update A α (A α - toNNRealInProof_6 N.card (A α) (A γ))) γ (A γ + toNNRealInProof_6 N.card (A α) (A γ))) β) ((Function.update (Function.update A α (A α - toNNRealInProof_6 N.card (A α) (A γ))) γ (A γ + toNNRealInProof_6 N.card (A α) (A γ))) β) + radius (fibZMod p N y s) ^ 2 := by
  obtain ⟨ha', hc', -⟩ := measurableConditionLeToNNReal hW (hA α) (hA γ) hac hk hd
  have hB := measurableConditionGt_6 (a' := A α - toNNRealInProof_6 N.card (A α) (A γ))
    (c' := A γ + toNNRealInProof_6 N.card (A α) (A γ)) hA hαγ ha' hc'
  have hU : IsUniformLocal fun ω => Function.update (F ω) α
      (onePointZMod (fun ω' => F ω' α) (fun ω' => F ω' γ) (s : OnePoint (ZMod p)) ω) :=
    updateGt_9 hF hαγ ((s.val : ℕ) : ZMod (p ^ n))
  have hi : Indep (fun ω => Function.update (F ω) α
      (onePointZMod (fun ω' => F ω' α) (fun ω' => F ω' γ) (s : OnePoint (ZMod p)) ω)) Z :=
    hZImpl.mono (fun ω ω' e => by simp only [onePointZMod, e]) (fun _ _ e => e)
  rw [updateEqCard S hW hA hαγ hac hk hd hN hF hZImpl hy s, updateIdentity_10 S hαγ]
  have h0 := matrixEqZero_3 hi (((spanIdentityEqv S hB).isCentered _ hU).smul (N.card : ℝ≥0)) (InjInjectivePadicValNatData.submoduleMatrix_7 (submoduleMatrix_15 S hB hU) _)
    (AddEquivToEquivTheory.submoduleMatrix_48 hy (s : OnePoint (ZMod p)))
  rw [powEqMatrix, h0, valuationIdentity_3, mul_pow, ← MvPolynomialPolynomialConstBallData.matrixEqPow_12, matrixEqSum S hB hB hU]
  simp only [cardEqT, updateIdentity_26 hαγ, NNReal.coe_natCast]
  ring

end ZeroFreeHalfPlane.Cone
