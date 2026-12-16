module

public import P.PrimeDigitModels.GoodRuleTowers.LeShift

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Loc
export _root_.ArithmeticProofFramework.ResidueGeometry.Loc (productSubmodules)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Loc
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsAsymptotic
export _root_.ArithmeticProofFramework.ResidueGeometry.IsAsymptotic (reflImpl)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsAsymptotic
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction

theorem matrixIdentity_183 {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense] {σ : Type} [Fintype σ]
    {Γ : σ → Type} {Z : ∀ α, MixedSampleSpace → Γ α} (h : MutuallyIndependent Z) {𝒦 : σ → Set W.M.F}
    (flat : ∀ α, SmulBoxMatrixInfixlData (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, IsPolarToInvariants x ∧ IsFixedByStabilizer (Z α) x) :
    ∃ ℒ : Set W.M.F, SmulBoxMatrixInfixlData ℒ ∧ (∀ α, 𝒦 α ⊆ ℒ) ∧
      (∀ x ∈ ℒ, IsPolarToInvariants x ∧ IsFixedByStabilizer (fun ω α => Z α ω) x) ∧
      ∀ x x' : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) → (∀ α, x' α ∈ 𝒦 α) →
        conePairing (boxSum Finset.univ x) (boxSum Finset.univ x') = ∑ α, conePairing (x α) (x' α) := by
  classical
  obtain ⟨Z', -, ind⟩ := isRatLeSqrt Unit (Loc.productSubmodules h.1)
  have z₀ : IsFixedByStabilizer Z' (0 : W.M.F) := (submoduleMatrixIsClosed Z').1.zero
  have P := fun {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) =>
    matrixConditionEqDist h ind.symm (fun α => (flat α).coneGen) hN hx hx' z₀ z₀
  simp only [boxEqTop, matrixEqZero, add_zero] at P
  refine ⟨{y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = boxSum Finset.univ x},
    ⟨⟨fun _ => 0, fun α => (flat α).zero, (spanEqZero_3 fun _ _ => rfl).symm⟩, ?_, ?_, ?_⟩,
    fun α x hx => ?_, ?_, fun x x' hx hx' => (P hx hx').2.2.1⟩
  · rintro c _ ⟨x, hx, rfl⟩
    exact ⟨_, fun α => (flat α).smul c _ (hx α), spanIdentity_3 c _ x⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact ⟨_, fun α => (flat α).box _ (hx α) _ (hx' α), (P hx hx').2.2.2⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ _ ⟨z, hz, rfl⟩
    rw [(P hx hx').2.2.2, (P hz fun α => (flat α).box _ (hx α) _ (hx' α)).2.2.1, (P hz hx).2.2.1,
      (P hz hx').2.2.1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => (flat α).add _ (hx α) _ (hx' α) _ (hz α)
  · refine ⟨fun β => if β = α then x else 0, fun β => ?_, ?_⟩
    · beta_reduce
      split_ifs with e
      exacts [e ▸ hx, (flat β).zero]
    · exact (((flat α).spanIdentity_9 (Finset.mem_univ α) (by simpa using hx)
        fun β _ e => if_neg e).trans (if_pos rfl)).symm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(P hx hx).1, (submoduleMatrixIsClosed _).1.spanInProof fun α _ => (hN α _ (hx α)).2.mono fun _ _ e =>
      congrFun e α⟩
namespace IsDenseHjTheory
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
  (T : ∀ l : Λ, SubReadSurjReadData D n η l) {σ : Type} [Fintype σ]

def gramEqDet (E : σ → MixedSampleSpace → ZMod (p ^ n)) (a : σ × Λ × Fin n → ℝ≥0) : W.M.F :=
  boxSum Finset.univ fun α => spanUniv_10 T (fun q => a (α, q)) (E α)

theorem submoduleIdentityUnivUniqueGt (E : MixedSampleSpace → ZMod (p ^ n)) (a : Unit × Λ × Fin n → ℝ≥0) :
    gramEqDet T (fun _ : Unit => E) a = spanUniv_10 T (fun q => a ((), q)) E := by
  simp [gramEqDet, boxSum, Finset.univ_unique]
variable [DecidableEq σ] [W.IsDense] (h : ParDisjointSpanSpanData p η Λ) {E : σ → MixedSampleSpace → ZMod (p ^ n)}
  (hE : IsUniformLocal fun ω α => E α ω)
include h hE

theorem spanUnivEqMatrix : ∃ ℒ : Set W.M.F, SmulBoxMatrixInfixlData ℒ ∧ (∀ α a, spanUniv_10 T a (E α) ∈ ℒ) ∧
    (∀ x ∈ ℒ, IsPolarToInvariants x ∧ IsFixedByStabilizer (fun ω α => E α ω) x) ∧
    ∀ a b, conePairing (gramEqDet T E a) (gramEqDet T E b) = ∑ α, conePairing (spanUniv_10 T (fun q => a (α, q)) (E α))
      (spanUniv_10 T (fun q => b (α, q)) (E α)) := by
  have hU := (iffCardSubmoduleIndep.1 hE).1
  obtain ⟨ℒ, fl, sub, hN, hip⟩ := matrixIdentity_183 (iffCardSubmoduleIndep.1 hE).2
    (fun α => coneInProof_14 T (hU α) h) fun α _ hx => matrixConditionSubmoduleMatrix (hU α) h hx
  exact ⟨ℒ, fl, fun α a => sub α (addMemIcc T (E α) a), hN, fun a b =>
    hip _ _ (fun α => addMemIcc T (E α) _) fun α => addMemIcc T (E α) _⟩
theorem addIdentity_18 (a b : σ × Λ × Fin n → ℝ≥0) : gramEqDet T E (a + b) = gramEqDet T E a ⊞₂ gramEqDet T E b := by
  obtain ⟨ℒ, fl, mem, -⟩ := spanUnivEqMatrix T h hE
  unfold gramEqDet
  rw [← fl.spanIdentity_5 (fun α _ => mem α _) fun α _ => mem α _]
  exact spanIdentity fun α _ => addIdentity_7 T ((iffCardSubmoduleIndep.1 hE).1 α) h _ _
theorem matrixEqMin_5 (a b : σ × Λ × Fin n → ℝ≥0) : conePairing (gramEqDet T E a) (gramEqDet T E b) =
    ∑ α, ∑ l, ∑ j, ∑ j', (a (α, l, j) * b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * windowMass η := by
  obtain ⟨-, -, -, -, hip⟩ := spanUnivEqMatrix T h hE
  rw [hip]
  exact Finset.sum_congr rfl fun α _ => matrixEqMin_6 T ((iffCardSubmoduleIndep.1 hE).1 α) h _ _
theorem flatMemGt {τ : Type} [Fintype τ] (i : τ ↪ σ) {a : σ × Λ × Fin n → ℝ≥0}
    (ha : ∀ q, q.1 ∉ Set.range i → a q = 0) :
    gramEqDet T E a = gramEqDet T (E ∘ i) fun q => a (i q.1, q.2) := by
  obtain ⟨ℒ, fl, mem, -⟩ := spanUnivEqMatrix T h hE
  refine fl.spanIdentity_19 i (fun α => mem α _) fun α hα => ?_
  rw [show (fun q => a (α, q)) = 0 from funext fun q => ha (α, q) hα]
  exact combEqZero T (E α)
theorem matrixConditionGt (a : σ × Λ × Fin n → ℝ≥0) :
    IsPolarToInvariants (gramEqDet T E a) ∧ IsFixedByStabilizer (fun ω α => E α ω) (gramEqDet T E a) := by
  obtain ⟨ℒ, fl, mem, hN, -⟩ := spanUnivEqMatrix T h hE
  exact hN _ (fl.spanMembership fun α _ => mem α _)
theorem spanUnivIdentity_2 {α γ : σ} (e : α ≠ γ) (a : σ × Λ × Fin n → ℝ≥0) : gramEqDet T E a =
    (spanUniv_10 T (fun q => a (α, q)) (E α) ⊞₂ spanUniv_10 T (fun q => a (γ, q)) (E γ)) ⊞₂
      boxSum ((Finset.univ.erase α).erase γ) fun δ => spanUniv_10 T (fun q => a (δ, q)) (E δ) := by
  obtain ⟨ℒ, fl, mem, -⟩ := spanUnivEqMatrix T h hE
  exact fl.spanIdentity_6 e fun δ => mem δ _
omit h [W.IsDense] in
theorem coordGt_2 {α γ : σ} (e : α ≠ γ) : IsUniformLocal (pairVariables (E α) (E γ)) :=
  SupportSingleSubsetIsDenseTheory.coordGt_2 hE e
omit h [W.IsDense] in
theorem updateGt_2 {α γ : σ} (e : α ≠ γ) (β : (ZMod (p ^ n))ˣ) (κ : ZMod (p ^ n)) :
    IsUniformLocal fun ω δ => Function.update E α (fun ω => β * E α ω + κ * E γ ω) δ ω := by
  let f : (σ → ZMod (p ^ n)) ≃ _ :=
    { toFun := fun c => Function.update c α (β * c α + κ * c γ)
      invFun := fun c => Function.update c α (↑β⁻¹ * (c α - κ * c γ))
      left_inv := fun c => funext fun δ => by
        by_cases hδ : δ = α <;> simp [Function.update_apply, e.symm, hδ]
      right_inv := fun c => funext fun δ => by
        by_cases hδ : δ = α <;> simp [Function.update_apply, e.symm, hδ] }
  convert hE.comp (uniqueApplySymmApply f) using 1
  funext ω δ
  by_cases hδ : δ = α <;> simp [f, Function.update_apply, hδ]
theorem updateIdentity (a : σ × Λ × Fin n → ℝ≥0) {α γ : σ} (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n))
    (i : Fin 2) (e : α ≠ γ)
    (ha : ∀ l m, computableGtTail (fun q => a (α, q)) l (m + i) ≤ computableGtTail (fun q => a (γ, q)) l m) :
    gramEqDet T (Function.update E α fun ω => β * E α ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E γ ω) a =
      gramEqDet T E a := by
  have hp2 : IsUniformLocal (pairVariables (fun ω => β * E α ω) (E γ)) := by
    simpa using updateGt (SupportSingleSubsetIsDenseTheory.coordGt_2 hE e) β 0
  have sh := submoduleZMod_70 T h i χ ha _ _ hp2
  rw [mulIdentity_97 T _ β ((iffCardSubmoduleIndep.1 hE).1 α)] at sh
  rw [spanUnivIdentity_2 T h (updateGt_2 hE e β _) e, spanUnivIdentity_2 T h hE e, Function.update_self,
    Function.update_of_ne e.symm, sh]
  congr 1
  exact spanIdentity fun δ hδ => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]
theorem distIdentity_52 {Δ : Type} {Z : MixedSampleSpace → Δ} (ind : Indep (fun ω α => E α ω) Z)
    (a b : σ × Λ × Fin n → ℝ≥0) {y y' : W.M.F} (hy : IsFixedByStabilizer Z y) (hy' : IsFixedByStabilizer Z y') :
    dist (gramEqDet T E a ⊞₂ y) (gramEqDet T E b ⊞₂ y') ^ 2 =
      dist (gramEqDet T E a) (gramEqDet T E b) ^ 2 + dist y y' ^ 2 := by
  have hU := (iffCardSubmoduleIndep.1 hE).1
  have d := fun {y y' : W.M.F} (hy : IsFixedByStabilizer Z y) (hy' : IsFixedByStabilizer Z y') => (matrixConditionEqDist (iffCardSubmoduleIndep.1 hE).2 ind
    (fun α => (coneInProof_14 T (hU α) h).coneGen) (fun α _ hx => matrixConditionSubmoduleMatrix (hU α) h hx)
    (fun α => addMemIcc T (E α) fun q => a (α, q)) (fun α => addMemIcc T (E α) fun q => b (α, q))
    hy hy').2.1
  have d₀ := d (submoduleMatrixIsClosed Z).1.zero (submoduleMatrixIsClosed Z).1.zero
  simp only [boxEqTop, dist_self] at d₀
  unfold gramEqDet
  rw [d hy hy', d₀]
  ring
private theorem spanGe (hp : 3 ≤ p) (a : σ × Λ × Fin n → ℝ≥0) :
    ∃ (Ξ : W.M.F) (γ : σ → ℕ → ℝ → ℝ≥0), (∀ α i, IsBoundedWeight p (γ α i)) ∧
      IsAsymptotic Ξ (gramEqDet T E a) (boxSum Finset.univ fun α => digitFiltration D n (γ α) (E α)) := by
  rcases n with _ | m
  ·
    exact ⟨0, 0, fun _ _ => constMeasure, by simp [gramEqDet, spanUniv_10, digitFiltration, boxSum, IsAsymptotic.reflImpl]⟩
  have hU := (iffCardSubmoduleIndep.1 hE).1
  have hγ : ∀ α i, IsBoundedWeight p (∑ q : Λ × Fin (m + 1),
      if i ≤ (q.2 : ℕ) then a (α, q) • windowIndicator η q.1 else 0) := fun α i =>
    sumMembership_2 fun q _ => by split_ifs; exacts [(indicatorBase_2 η q.1).smul _, constMeasure]
  have one : ∀ α, natDegreeNeEval ((1 : Matrix σ σ _) α) E = E α := fun α =>
    funext fun ω => by simp [natDegreeNeEval, Matrix.one_apply]
  have digit : ∀ α i, submoduleZMod_14 i ((1 : Matrix σ σ _) α) E = digitAt p i ∘ E α :=
    fun α i => funext fun ω => by
      simp [submoduleZMod_14, natDegreeNeEval, Matrix.one_apply, apply_ite (digitAt p 0 : ZMod (p ^ (m + 1)) → ZMod p),
        ConjMetricSpaceTheory.zModIdentity_8]
  have isOpenMemTarget := chartImpl (D := D) hE 1 isUnit_one _ hγ (fun α => spanUniv_10 T (fun q => a (α, q)) (E α))
    (by simpa only [one] using fun α => (matrixConditionSubmoduleMatrix (hU α) h (addMemIcc T (E α) _)).2)
    (by simpa only [one] using fun α => matrixGtIndicatorBase_2 T (hU α) h fun q => a (α, q)) hp
  simp only [digit] at isOpenMemTarget
  exact ⟨_, _, hγ, isOpenMemTarget⟩
theorem integrableLeDoubleFactorial (hp : 3 ≤ p) (a : σ × Λ × Fin n → ℝ≥0) : IntegrableDoubleFactorialCondition (gramEqDet T E a) := by
  obtain ⟨Ξ, γ, hγ, hn⟩ := spanGe T h hE hp a
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (IsDenseHjTheory.zModGt hE)
  rw [IntegrableDoubleFactorialCondition, hn.castGtNeSec.1, hn.castGtNeSec.2.1]
  simp only [digitFiltration, Function.comp_def]
  rw [spanIdentity fun α _ =>
    flat.spanIdentity_38 (w := fun i => D.weightedFiltration (γ α i) fun ω => digitAt p i (E α ω)) fun i hi =>
      mem _ (α, ⟨i, hi⟩) (hγ α i), ← flat.spanIdentity_15 fun q => mem _ q (hγ q.1 q.2)]
  exact D.spanGtIndicatorIdentity hp (IsDenseHjTheory.zModGt hE) (fun q => γ q.1 q.2) fun q => hγ q.1 q.2
end IsDenseHjTheory
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
