module
public import P.LogMeasureWeights.ConePointAverages.DistLeCard
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.TowerConstants
import P.LogMeasureWeights.WeightFamilyBounds.SubmoduleZMod
import P.GaloisPrimeEstimates.ProjectiveLineWindows.Trans
import P.Framework.PrimePowerFiltrations.EquivariantRules.SubmoduleMatrix
import P.PrimeDigitModels.GoodRuleTowers.FinsuppEqAdd
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.HunivSwapApplyRightTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.Cone.MvPolynomialPolynomialConstBallData

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : MixedSampleSpace → σ → ZMod (p ^ n)}

omit [W.IsDense] in
theorem spanRangeIdentity_27 (a : ℕ → ℝ → ℝ≥0) (E : MixedSampleSpace → ZMod (p ^ n)) :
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
theorem indicatorEq_2 (f : ℝ → ℝ≥0) : ZeroFreeHalfPlane.aevalEqRange p (ZeroFreeHalfPlane.aevalEqRange p f) = ZeroFreeHalfPlane.aevalEqRange p f := by
  funext μ
  simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator]
  split_ifs <;> rfl

abbrev ConeCarrier_2 (α γ : σ) : Type := {β : σ // β ≠ α ∧ β ≠ γ}

theorem spanRangeIdentity_35 (hA : ∀ β, MeasurableCondition n (A β)) {α γ : σ} (hαγ : α ≠ γ) {G : MixedSampleSpace → σ → ZMod (p ^ n)}
    (hG : IsUniformLocal G) :
    lNeCard S n A G = (spanRange S n (A α) (fun ω => G ω α) ⊞₂ spanRange S n (A γ) (fun ω => G ω γ)) ⊞₂
      lNeCard S n (fun β : ConeCarrier_2 α γ => A β) (fun ω β => G ω β) := by
  obtain ⟨ℒ, coneInProof_45, hmem, -, -⟩ := S.matrixEqZero_5 (E := fun β ω => G ω β) hG
  have hu : ∀ β, spanRange S n (A β) (fun ω => G ω β) ∈ ℒ := fun β => hmem β _ (coneSpanRange S (hA β))
  have huniv : (Finset.univ : Finset σ) =
      insert α (insert γ (Finset.univ.map (Function.Embedding.subtype _ : ConeCarrier_2 α γ ↪ σ))) := by
    ext β
    by_cases h1 : β = α
    · simp [h1]
    by_cases h2 : β = γ
    · simp [h2]
    · simp [h1, h2]
  have hUnivIdentity_10 : γ ∉ Finset.univ.map (Function.Embedding.subtype _ : ConeCarrier_2 α γ ↪ σ) := by simp
  have hnα : α ∉ insert γ (Finset.univ.map (Function.Embedding.subtype _ : ConeCarrier_2 α γ ↪ σ)) := by
    simp [hαγ]
  simp only [lNeCard]
  rw [huniv, spanIdentity_4 coneInProof_45 hnα (fun i _ => hu i), spanIdentity_4 coneInProof_45 hUnivIdentity_10 (fun i _ => hu i),
    coneInProof_45.spanIdentity_7 _ (fun i _ => hu _), ← coneInProof_45.elimInProof (hu α) (hu γ) (coneInProof_45.spanMembership fun i _ => hu _)]
  rfl

omit [W.IsDense] in
theorem zModToFunGt_3 (hF : IsUniformLocal F) {α γ : σ} (hαγ : α ≠ γ) :
    IsUniformLocal (pairVariables (fun ω (β : ConeCarrier_2 α γ) => F ω β) (pairVariables (fun ω => F ω α) (fun ω => F ω γ))) := by
  let f : (σ → ZMod (p ^ n)) →+ (ConeCarrier_2 α γ → ZMod (p ^ n)) × (ZMod (p ^ n) × ZMod (p ^ n)) :=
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
theorem updateGt_7 (hF : IsUniformLocal F) {α γ : σ} (hαγ : α ≠ γ) (c : ZMod (p ^ n)) :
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
theorem equivGt_2 (hF : IsUniformLocal F) (α γ : σ) : IsUniformLocal fun ω β => F ω (Equiv.swap α γ β) := by
  let e : (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) :=
    { toFun := fun g β => g (Equiv.swap α γ β)
      invFun := fun g β => g (Equiv.swap α γ β)
      left_inv := fun g => by funext β; simp
      right_inv := fun g => by funext β; simp }
  exact ExportDependsOnTheory.submoduleIndep hF e

omit [W.IsDense] in
theorem indepGt_20 {Δ : Type} {Z : MixedSampleSpace → Δ} (hF : IsUniformLocal F) (hZImpl : Indep F Z) {α γ : σ} (hαγ : α ≠ γ) :
    Indep (pairVariables (fun ω => F ω α) (fun ω => F ω γ)) (pairVariables Z (fun ω (β : ConeCarrier_2 α γ) => F ω β)) := by
  have h' := (indepIff.1 (zModToFunGt_3 hF hαγ)).2.2
  have h : Indep Z (pairVariables (fun ω (β : ConeCarrier_2 α γ) => F ω β) (pairVariables (fun ω => F ω α) (fun ω => F ω γ))) :=
    hZImpl.symm.mono (fun _ _ e => e) (fun ω ω' e => by simp only [pairVariables, e])
  exact (Indep.elimInProof h h').1.symm

theorem updateIdentity_18 {B : σ → ℕ → ℝ → ℝ≥0} (hB : ∀ β, MeasurableCondition n (B β)) (hF : IsUniformLocal F) {α γ : σ}
    (hαγ : α ≠ γ) (v : ZMod p) :
    lNeCard S n B (fun ω => Function.update (F ω) α
      (onePointZMod (fun ω' => F ω' α) (fun ω' => F ω' γ) (v : OnePoint (ZMod p)) ω)) =
      labSpanRange S n (B α) (B γ) (fun ω => F ω α) (fun ω => F ω γ) v ⊞₂
        lNeCard S n (fun β : ConeCarrier_2 α γ => B β) fun ω β => F ω β := by
  have hl : ∀ ω, onePointZMod (fun ω' => F ω' α) (fun ω' => F ω' γ) (v : OnePoint (ZMod p)) ω =
      F ω α + ((v.val : ℕ) : ZMod (p ^ n)) * F ω γ := fun ω => rfl
  simp only [hl]
  rw [spanRangeIdentity_35 S hB hαγ (updateGt_7 hF hαγ ((v.val : ℕ) : ZMod (p ^ n)))]
  simp only [Function.update_self, Function.update_of_ne hαγ.symm]
  have hr : (fun ω (β : ConeCarrier_2 α γ) =>
      Function.update (F ω) α (F ω α + ((v.val : ℕ) : ZMod (p ^ n)) * F ω γ) β) =
      fun ω (β : ConeCarrier_2 α γ) => F ω β := by
    funext ω β
    exact Function.update_of_ne β.2.1 _ _
  rw [hr]
  rfl

theorem equivEqOnePoint {B : σ → ℕ → ℝ → ℝ≥0} (hB : ∀ β, MeasurableCondition n (B β)) (hF : IsUniformLocal F) {α γ : σ}
    (hαγ : α ≠ γ) :
    lNeCard S n B (fun ω β => F ω (Equiv.swap α γ β)) =
      labSpanRange S n (B α) (B γ) (fun ω => F ω α) (fun ω => F ω γ) OnePoint.infty ⊞₂
        lNeCard S n (fun β : ConeCarrier_2 α γ => B β) fun ω β => F ω β := by
  rw [spanRangeIdentity_35 S hB hαγ (equivGt_2 hF α γ)]
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hr : (fun ω (β : ConeCarrier_2 α γ) => F ω (Equiv.swap α γ β)) = fun ω (β : ConeCarrier_2 α γ) => F ω β := by
    funext ω β
    rw [Equiv.swap_apply_of_ne_of_ne β.2.1 β.2.2]
  rw [hr]
  rfl

omit [W.IsDense] in
theorem updateIdentity_22 {α γ : σ} (hαγ : α ≠ γ) (a' c' : ℕ → ℝ → ℝ≥0) (G : MixedSampleSpace → σ → ZMod (p ^ n)) :
    lNeCard S n (Function.update (Function.update A α a') γ c') G =
      lNeCard S n (Function.update (Function.update A α (fun m => ZeroFreeHalfPlane.aevalEqRange p (a' m))) γ
        (fun m => ZeroFreeHalfPlane.aevalEqRange p (c' m))) G := by
  unfold lNeCard
  congr 1
  funext β
  rw [spanRangeIdentity_27 S, spanRangeIdentity_27 S (Function.update (Function.update A α _) γ _ β)]
  congr 1
  funext m
  by_cases h2 : β = γ
  · rw [h2]
    simp [indicatorEq_2]
  by_cases h1 : β = α
  · rw [h1]
    simp [Function.update_of_ne hαγ, indicatorEq_2]
  · simp [Function.update_of_ne h1, Function.update_of_ne h2]

theorem updateEqCard_3 (hW : IooCondition) (hA : ∀ β, MeasurableCondition n (A β)) {α γ : σ} (hαγ : α ≠ γ)
    (hac : ∀ i, ∀ μ ∈ windowRange p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ windowRange p, A α m μ = A γ m μ ∨
      (2 * μ / N.card ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ))
    (hN : ∀ v ∈ N, v ≠ OnePoint.infty) (hF : IsUniformLocal F) {Δ : Type} {Z : MixedSampleSpace → Δ} (hZImpl : Indep F Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, IsFixedByStabilizer Z (y v)) :
    fibZMod p N (fun v => lNeCard S n A (fun ω => Function.update (F ω) α
        (onePointZMod (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v) OnePoint.infty =
      (N.card : ℝ≥0) • lNeCard S n (Function.update (Function.update A α (A α - toNNRealInProof_6 N.card (A α) (A γ))) γ
        (A γ + toNNRealInProof_6 N.card (A α) (A γ))) (fun ω β => F ω (Equiv.swap α γ β)) ⊞₂
        fibZMod p N y OnePoint.infty := by
  have hu := zModToFunGt_3 hF hαγ
  have hE : IsUniformLocal (pairVariables (fun ω => F ω α) (fun ω => F ω γ)) := ExportDependsOnTheory.submoduleHASubmodule hu
  have hLinearIndependentGt : IsUniformLocal fun ω (β : ConeCarrier_2 α γ) => F ω β := ExportDependsOnTheory.submoduleSubmoduleHA hu
  have hind := indepGt_20 hF hZImpl hαγ
  have realInProof_42 : Indep (fun ω (β : ConeCarrier_2 α γ) => F ω β) Z :=
    hZImpl.mono (fun ω ω' e => by simp only [e]) (fun _ _ e => e)
  have hAr : ∀ β : ConeCarrier_2 α γ, MeasurableCondition n (A β) := fun β => hA β
  have commuteInProof_56 : IsPolarToInvariants (lNeCard S n (fun β : ConeCarrier_2 α γ => A β) fun ω β => F ω β) := (spanIdentityEqv S hAr).isCentered _ hLinearIndependentGt
  have hSubalgebraEndMembership : IsFixedByStabilizer (fun ω (β : ConeCarrier_2 α γ) => F ω β) (lNeCard S n (fun β : ConeCarrier_2 α γ => A β) fun ω β => F ω β) :=
    submoduleMatrix_15 S hAr hLinearIndependentGt
  have hHfIdentity := hSubalgebraEndMembership.mono (ExportDependsOnTheory.submoduleInjective_2 Z (fun ω (β : ConeCarrier_2 α γ) => F ω β))
  have hyf : ∀ v ∈ N, IsFixedByStabilizer (pairVariables Z fun ω (β : ConeCarrier_2 α γ) => F ω β) (y v) :=
    fun v hvImpl => (hy v hvImpl).mono (ExportDependsOnTheory.submoduleInjective _ _)
  obtain ⟨ha', hc', -⟩ := measurableConditionLeToNNReal hW (hA α) (hA γ) hac hk hd
  have hL : ∀ v ∈ N, lNeCard S n A (fun ω => Function.update (F ω) α
      (onePointZMod (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v =
      labSpanRange S n (A α) (A γ) (fun ω => F ω α) (fun ω => F ω γ) v ⊞₂
        ((lNeCard S n (fun β : ConeCarrier_2 α γ => A β) fun ω β => F ω β) ⊞₂ y v) := by
    intro v hvImpl
    induction v using OnePoint.rec with
    | infty => exact absurd rfl (hN _ hvImpl)
    | coe v =>
      rw [updateIdentity_18 S hA hF hαγ v]
      obtain ⟨hXN, hFDivisibility⟩ := matrixConditionSubmoduleMatrix_2 S (hA α) (hA γ) hE (v : OnePoint (ZMod p))
      exact (distIdentity_3 hind hXN hFDivisibility hHfIdentity (hyf _ hvImpl)).2.symm
  have hc := cardIdentity_9 S hW (hA α) (hA γ) hac hk hd hE hind
    (y := fun v => (lNeCard S n (fun β : ConeCarrier_2 α γ => A β) fun ω β => F ω β) ⊞₂ y v)
    (fun v hvImpl => InjInjectivePadicValNatData.submoduleMatrixGt hHfIdentity (hyf v hvImpl)) OnePoint.infty
  rw [OnePointMeasurableRealToNNRealTheory.memMapInvFunEq N _ hL, hc, cardIdentity_30 N realInProof_42 commuteInProof_56 hSubalgebraEndMembership hy]
  have hX' : labSpanRange S n (A α - toNNRealInProof_6 N.card (A α) (A γ)) (A γ + toNNRealInProof_6 N.card (A α) (A γ))
      (fun ω => F ω α) (fun ω => F ω γ) OnePoint.infty =
      labSpanRange S n (fun m => ZeroFreeHalfPlane.aevalEqRange p (A α m - toNNRealInProof_6 N.card (A α) (A γ) m))
        (fun m => ZeroFreeHalfPlane.aevalEqRange p (A γ m + toNNRealInProof_6 N.card (A α) (A γ) m))
        (fun ω => F ω α) (fun ω => F ω γ) OnePoint.infty := by
    unfold labSpanRange lab
    rw [spanRangeIdentity_27 S (A α - _), spanRangeIdentity_27 S (A γ + _)]
    rfl
  obtain ⟨hMulIdentity_39, hHaHc⟩ := matrixConditionSubmoduleMatrix_2 S ha' hc' hE OnePoint.infty
  rw [hX', (distIdentity_3 hind (hMulIdentity_39.smul _) (InjInjectivePadicValNatData.submoduleMatrix_7 hHaHc _) (InjInjectivePadicValNatData.submoduleMatrix_7 hHfIdentity _)
    (AddEquivToEquivTheory.submoduleMatrix_48 hyf _)).2, ← boxIdentity, updateIdentity_22 S hαγ]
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
  rw [equivEqOnePoint S hB hF hαγ]
  simp only [Function.update_self, Function.update_of_ne hαγ]
  congr 3
  congr 1
  funext β
  simp [Function.update_of_ne β.2.1, Function.update_of_ne β.2.2]

end ZeroFreeHalfPlane.Cone.HunivSwapApplyRightTheory
