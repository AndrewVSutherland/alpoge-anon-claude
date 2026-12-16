module
public import P.GaussianGeometryEstimates.Ultralimits.ZeroSmulLast
public import P.GaussianGeometryEstimates.Ultralimits.DistBound2

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits

theorem UltrafilterFilterAtTopUniformOnData.LocMeasureCondition_2.monoOfForall {R : UltrafilterFilterAtTopUniformOnData} {σ : Type} [Fintype σ] {Z : σ → submoduleProjectiveVarieties} {z} (h : R.LocMeasureCondition_2 Z z) {α γ : σ}
    (hNeInProof : α ≠ γ) {u : uniformOnInProof}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i)) :
    R.MeasureUniformOnCondition (Z α + u • Z γ) (z α) := by
  classical
  have small : R.BelowInProof (fun i ω => u i * Z γ i ω) fun i => 1 * Real.exp (z α i) / R.J i := by
    refine (h.addGtLog γ).finitePlaceEqFinrank.mono' (.of_forall fun _ => MeasureTheory.measureReal_nonneg) ?_
    filter_upwards [hu, UltrafilterFilterAtTopUniformOnData.tendstoFilter.eventually_gt_atTop 0] with i hi hJImpl
    refine MeasureTheory.measureReal_mono fun ω (hω : _ < _) => ?_
    rw [one_mul, Int.cast_mul, abs_mul, div_lt_iff₀ hJImpl] at hω
    have key : R.J i * |(u i : ℝ)| * Real.exp (z γ i) < R.J i * |(u i : ℝ)| * |(Z γ i ω : ℝ)| := by linarith
    exact lt_of_mul_lt_mul_left key (by positivity)
  obtain ⟨hElimGt, -⟩ := UltrafilterFilterAtTopUniformOnData.updateGt_3 h α (fun i x => u i * x γ)
    (fun i _ _ hxy => congrArg (u i * ·) (hxy γ hNeInProof.symm)) ⟨1, small⟩
  have hs := hElimGt.addGtLog α
  rw [Function.update_self] at hs
  exact hs

namespace ConeActMulActionDepthData
variable {R : UltrafilterFilterAtTopUniformOnData} (W : ConeActMulActionDepthData R) {𝔭 : valuationSubringInProof} {σ τ : Type} [Fintype σ] [Fintype τ] {Z Z' : σ → submoduleProjectiveVarieties}

def HZCondition (𝔭 : valuationSubringInProof) (x z : W.X) : Prop := ∀ p, W.limUnderAtTop 𝔭 x p + W.limUnderAtTop 𝔭 z p ≤ W.limUnderAtTop 𝔭 (x ⊞ z) p

theorem powBoundInProof_572 (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {x z : W.X} {ς : ℝ≥0} (renamingInProof_10 : 0 < ς) (h : W.HZCondition 𝔭 x (ς • z)) :
    W.contDiffAtEqFderiv 𝔭 z x ≤ ς * (idealEqLog z ^ 2 / 2) := by
  have hs := h (W.ν 𝔭 x)
  rw [W.natAbsEqMul 𝔭 ς z _ hWeightedHomogeneousComponent] at hs
  have hx : W.limUnderAtTop 𝔭 x (W.ν 𝔭 x) = idealEqLog x ^ 2 := by simpa using W.powIdentity_77 hWeightedHomogeneousComponent 1 x
  have up := W.lamLeDist hWeightedHomogeneousComponent (x ⊞ ς • z) (W.ν 𝔭 x) (W.ν 𝔭 0)
  rw [W.valueEqZero_54 𝔭 _ hWeightedHomogeneousComponent, sub_zero, W.hDistIdentity_3 𝔭 x hWeightedHomogeneousComponent] at up
  have sq : idealEqLog (x ⊞ ς • z) ^ 2 = idealEqLog x ^ 2 + ς ^ 2 * idealEqLog z ^ 2 + 2 * (ς * matrixInProof x z) := by
    rw [MetricSpaceZeroMulActionCombClass.powEqFinrank, MetricSpaceZeroMulActionCombClass.hMatrixIdentity, ← MetricSpaceZeroMulActionCombClass.powEqFinrank, ← MetricSpaceZeroMulActionCombClass.powEqFinrank, MetricSpaceZeroMulActionCombClass.valuationIdentity_3, MetricSpaceZeroMulActionCombClass.matrixIdentity_90,
      mul_pow]
  have am : idealEqLog (x ⊞ ς • z) * idealEqLog x ≤ idealEqLog x ^ 2 + ς * matrixInProof x z + ς ^ 2 * idealEqLog z ^ 2 / 2 := by
    nlinarith [sq_nonneg (idealEqLog (x ⊞ ς • z) - idealEqLog x)]
  have split : W.limUnderAtTop 𝔭 z (W.ν 𝔭 x) = W.contDiffAtEqFderiv 𝔭 z x + matrixInProof x z := by
    rw [contDiffAtEqFderiv]
    ring
  rw [hx, split] at hs
  have key : (ς : ℝ) * W.contDiffAtEqFderiv 𝔭 z x ≤ ς * (ς * (idealEqLog z ^ 2 / 2)) := by nlinarith
  exact le_of_mul_le_mul_left key (NNReal.coe_pos.2 renamingInProof_10)

theorem continuousContinuousId (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (hZImpl : FamImpl R Z) {T : Set (σ × Fin R.n → ℝ≥0)} (hT : Dense T)
    (h : ∀ a ∈ T, ∀ b ∈ T, W.HZCondition 𝔭 (W.K Z a) (W.K Z b)) (a b) : W.HZCondition 𝔭 (W.K Z a) (W.K Z b) := by
  intro p
  have hb := W.continuousGt_3 hWeightedHomogeneousComponent
  have hK := W.continuousInProof_12 hZImpl
  have hContinuous_2 : ∀ f : (σ × Fin R.n → ℝ≥0) × (σ × Fin R.n → ℝ≥0) → W.X, Continuous f →
      Continuous fun q => W.limUnderAtTop 𝔭 (f q) p := fun f hf => hb.comp (hf.prodMk continuous_const)
  have cont : Continuous fun q : (σ × Fin R.n → ℝ≥0) × (σ × Fin R.n → ℝ≥0) =>
      W.limUnderAtTop 𝔭 (W.K Z q.1) p + W.limUnderAtTop 𝔭 (W.K Z q.2) p - W.limUnderAtTop 𝔭 (W.K Z (q.1 + q.2)) p :=
    ((hContinuous_2 _ (hK.comp continuous_fst)).add (hContinuous_2 _ (hK.comp continuous_snd))).sub
      (hContinuous_2 _ (hK.comp (continuous_fst.add continuous_snd)))
  have sub : T ×ˢ T ⊆
      {q | W.limUnderAtTop 𝔭 (W.K Z q.1) p + W.limUnderAtTop 𝔭 (W.K Z q.2) p - W.limUnderAtTop 𝔭 (W.K Z (q.1 + q.2)) p ≤ 0} :=
    fun q hq => by
      have := h q.1 hq.1 q.2 hq.2 p
      rw [← W.addIdentity_24 hZImpl] at this
      exact sub_nonpos.2 this
  have mem := (isClosed_le cont continuous_const).closure_subset_iff.2 sub ((hT.prod hT) (a, b))
  have := sub_nonpos.1 mem
  rwa [W.addIdentity_24 hZImpl] at this

theorem rangeInProof_36 (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (hZImpl : FamImpl R Z) (h : ∀ a b, W.HZCondition 𝔭 (W.K Z a) (W.K Z b)) :
    W.ScalarColumnImageDepCondition 𝔭 (Set.range (W.K Z)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  refine le_antisymm ?_ (W.valueNonneg_101 hWeightedHomogeneousComponent _ _)
  have bound : ∀ ς : ℝ≥0, 0 < ς → W.contDiffAtEqFderiv 𝔭 (W.K Z b) (W.K Z a) ≤ ς * (idealEqLog (W.K Z b) ^ 2 / 2) :=
    fun ς renamingInProof_10 =>
    W.powBoundInProof_572 hWeightedHomogeneousComponent renamingInProof_10 (by rw [← W.combIdentityFamEq hZImpl]; exact h a (ς • b))
  have lim : Tendsto (fun ς : ℝ≥0 => (ς : ℝ) * (idealEqLog (W.K Z b) ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) := by
    refine ((by fun_prop : Continuous fun ς : ℝ≥0 => (ς : ℝ) * (idealEqLog (W.K Z b) ^ 2 / 2)).tendsto' 0 0
      (by simp)).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun ς renamingInProof_10 => bound ς renamingInProof_10)

theorem rangeInProof_61 (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {g : ProjectiveVarietiesImpl} (hg : ∀ a, g • W.K Z a = W.K Z' a)
    (h : W.ScalarColumnImageDepCondition 𝔭 (Set.range (W.K Z))) : W.ScalarColumnImageDepCondition 𝔭 (Set.range (W.K Z')) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [← hg a, ← hg b, W.subgroupEquivMatrixIdentityEq hWeightedHomogeneousComponent]
  exact h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩

private theorem hZGt (hZImpl : FamImpl R Z) (e : τ ≃ σ) (c : τ × Fin R.n → ℝ≥0) :
    W.K (Z ∘ e) c = W.K Z fun p => c (e.symm p.1, p.2) := by
  rw [← W.toEmbeddingAbsurdGt hZImpl e]
  exact congrArg (W.K (Z ∘ e)) (funext fun p => by simp)

theorem rangeInProof_37 (hZImpl : FamImpl R Z) (e : τ ≃ σ) (h : W.ScalarColumnImageDepCondition 𝔭 (Set.range (W.K Z))) :
    W.ScalarColumnImageDepCondition 𝔭 (Set.range (W.K (Z ∘ e))) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [W.hZGt hZImpl, W.hZGt hZImpl]
  exact h _ ⟨_, rfl⟩ _ ⟨_, rfl⟩

theorem rangeInProof_48 (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {z} (hZImpl : R.LocMeasureCondition_2 Z z) (hZ' : R.LocMeasureCondition_2 Z' z)
    (h : W.ScalarColumnImageDepCondition 𝔭 (Set.range (W.K Z))) : W.ScalarColumnImageDepCondition 𝔭 (Set.range (W.K Z')) := by
  obtain ⟨g, hg⟩ := W.fderivIdentity hZImpl.1 hZ'.1 (hZImpl.monoValueNonneg hZ')
  exact W.rangeInProof_61 hWeightedHomogeneousComponent (fun a => hg (fun δ _ v => v δ) (fun δ => ⟨z δ, hZImpl.addGtLog δ⟩) a) h

theorem famInProof_22 {Z : Fin 2 → submoduleProjectiveVarieties} {z} (hZImpl : R.LocMeasureCondition_2 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) : FamImpl R ![Z 0 + Z 1, Z 0] := by
  have h₁ : R.MeasureUniformOnCondition (Z 0 + (1 : uniformOnInProof) • Z 1) (z 0) :=
    hZImpl.monoOfForall (by decide) (hz.mono fun i hi => by simpa using hi)
  have f₁ := (FamImpl.famInProof_2 hZImpl).mvPolynomialDvdAeval (α := 0) (γ := 1) (by decide) (β := 1) (χ := 1) (R.cGt 1)
    (.of_forall fun _ => one_ne_zero) ⟨z 0, by convert h₁ using 1; funext i ω; simp⟩
  have f₂ := f₁.mvPolynomialDvdAeval (α := 1) (γ := 0) (by decide) (β := -1) (χ := 1) (R.cGt (-1))
    (.of_forall fun _ => by simp) ⟨z 0, by
      convert hZImpl.addGtLog 0 using 1
      funext i ω
      simp [Function.update]⟩
  convert f₂ using 1
  funext k
  fin_cases k <;> funext i ω <;> simp [Function.update]

theorem rangeInProof_46 (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {Z Z' : Fin 2 → submoduleProjectiveVarieties} {z} (hZImpl : R.LocMeasureCondition_2 Z z) (hZ' : R.LocMeasureCondition_2 Z' z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i))
    (h : W.ScalarColumnImageDepCondition 𝔭 (Set.range (W.K ![Z 0 + Z 1, Z 0]))) : W.ScalarColumnImageDepCondition 𝔭 (Set.range (W.K ![Z' 0 + Z' 1, Z' 0])) := by
  obtain ⟨g, hg⟩ := W.fderivIdentity hZImpl.1 hZ'.1 (hZImpl.monoValueNonneg hZ')
  let f : Fin 2 → ℕ → (Fin 2 → ℤ) → ℤ := fun δ _ v => ![v 0 + v 1, v 0] δ
  have e : ∀ Y : Fin 2 → submoduleProjectiveVarieties, (fun δ i ω => f δ i fun β => Y β i ω) = ![Y 0 + Y 1, Y 0] := fun Y => by
    funext δ i ω
    fin_cases δ <;> rfl
  have hf : ∀ δ, ∃ y, R.MeasureUniformOnCondition (fun i ω => f δ i fun β => Z β i ω) y := fun δ => by
    have := (famInProof_22 hZImpl hz).1 δ
    rw [← e Z] at this
    exact this
  refine W.rangeInProof_61 hWeightedHomogeneousComponent (g := g) (fun a => ?_) h
  have := hg f hf a
  rwa [e Z, e Z'] at this

section Step
variable [DecidableEq σ] [DecidableEq τ] {α γ : σ} {u : uniformOnInProof}

def UpdateCondition_3 (𝔭 : valuationSubringInProof) (u : uniformOnInProof) (Z : σ → submoduleProjectiveVarieties) (α γ : σ) : Prop :=
  ∀ a, SubMembershipCondition (fun j => a (α, j)) (fun j => a (γ, j)) →
    W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)

theorem FamImpl.famUpdate (hZImpl : FamImpl R Z) (hNeInProof : α ≠ γ) (hs : ∃ y, R.MeasureUniformOnCondition (Z α + u • Z γ) y) :
    FamImpl R (Function.update Z α (Z α + u • Z γ)) := by
  have e : (1 : uniformOnInProof) • Z α + u • Z γ = Z α + u • Z γ := by
    funext i ω
    simp
  have := hZImpl.mvPolynomialDvdAeval hNeInProof (β := 1) (χ := u) (R.cGt 1) (.of_forall fun _ => one_ne_zero)
    (by rw [e]; exact hs)
  rwa [e] at this

omit [DecidableEq σ] in
theorem sqEqSqDistNonnegEq (hZImpl : FamImpl R Z) (hZ' : FamImpl R Z') (a) : idealEqLog (W.K Z' a) = idealEqLog (W.K Z a) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricSpaceZeroMulActionCombClass.powEqFinrank, MetricSpaceZeroMulActionCombClass.powEqFinrank, W.matrixEqMin hZImpl, W.matrixEqMin hZ']

theorem updateCondition_3 (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (hZImpl : FamImpl R Z) (hNeInProof : α ≠ γ) (hs : ∃ y, R.MeasureUniformOnCondition (Z α + u • Z γ) y)
    {T : Set (σ × Fin R.n → ℝ≥0)} (hT : {a | SubMembershipCondition (fun j => a (α, j)) fun j => a (γ, j)} ⊆ closure T)
    (h : ∀ a ∈ T, W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)) :
    W.UpdateCondition_3 𝔭 u Z α γ := by
  intro a ha
  have hν : Continuous (W.ν 𝔭) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by simpa using W.hDistBound 𝔭 x y hWeightedHomogeneousComponent).continuous
  have closed :=
    isClosed_eq (hν.comp (W.continuousInProof_12 (hZImpl.famUpdate hNeInProof hs))) (hν.comp (W.continuousInProof_12 hZImpl))
  exact closed.closure_subset_iff.2 (fun b hb => h b hb) (hT ha)

theorem updateCondition (hZImpl : FamImpl R Z) (e : τ ≃ σ) {α γ : τ} (hNeInProof : α ≠ γ)
    (hs : ∃ y, R.MeasureUniformOnCondition (Z (e α) + u • Z (e γ)) y) (h : W.UpdateCondition_3 𝔭 u Z (e α) (e γ)) :
    W.UpdateCondition_3 𝔭 u (Z ∘ e) α γ := by
  intro a ha
  have hne' : e α ≠ e γ := e.injective.ne hNeInProof
  have comp : Function.update (Z ∘ e) α ((Z ∘ e) α + u • (Z ∘ e) γ) =
      Function.update Z (e α) (Z (e α) + u • Z (e γ)) ∘ e := by
    funext t
    by_cases ht : t = α
    · subst ht
      simp
    · simp [Function.update_of_ne ht, Function.update_of_ne (e.injective.ne ht)]
  rw [comp, W.hZGt (hZImpl.famUpdate hne' hs), W.hZGt hZImpl]
  exact h _ (by simpa using ha)

theorem updateCondition_2 (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {z} (hZImpl : R.LocMeasureCondition_2 Z z) (hZ' : R.LocMeasureCondition_2 Z' z) (hNeInProof : α ≠ γ)
    (hs : ∃ y, R.MeasureUniformOnCondition (Z α + u • Z γ) y) (h : W.UpdateCondition_3 𝔭 u Z α γ) : W.UpdateCondition_3 𝔭 u Z' α γ := by
  intro a ha
  obtain ⟨g, hg⟩ := W.fderivIdentity hZImpl.1 hZ'.1 (hZImpl.monoValueNonneg hZ')
  let f : σ → ℕ → (σ → ℤ) → ℤ := fun δ i v => if δ = α then v α + u i * v γ else v δ
  have e : ∀ Y : σ → submoduleProjectiveVarieties, (fun δ i ω => f δ i fun β => Y β i ω) = Function.update Y α (Y α + u • Y γ) :=
    fun Y => by
      funext δ i ω
      by_cases hδ : δ = α
      · subst hδ
        simp [f]
      · simp [f, hδ]
  have hf : ∀ δ, ∃ y, R.MeasureUniformOnCondition (fun i ω => f δ i fun β => Z β i ω) y := fun δ => by
    have := ((FamImpl.famInProof_2 hZImpl).famUpdate hNeInProof hs).1 δ
    rw [← e Z] at this
    exact this
  have h₁ : g • W.K (Function.update Z α (Z α + u • Z γ)) a =
      W.K (Function.update Z' α (Z' α + u • Z' γ)) a := by
    have := hg f hf a
    rwa [e Z, e Z'] at this
  have h₀ : g • W.K Z a = W.K Z' a := hg (fun δ _ v => v δ) (fun δ => ⟨z δ, hZImpl.addGtLog δ⟩) a
  rw [← h₁, ← h₀, W.subgroupEquiv_5 𝔭 g _ hWeightedHomogeneousComponent, W.subgroupEquiv_5 𝔭 g _ hWeightedHomogeneousComponent, h a ha]
end Step

theorem powBoundInProof_276 (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {z₀ logDetEqMax x₀ xs c : W.X} {e : ℝ} (hn : idealEqLog logDetEqMax = idealEqLog z₀) (hx : idealEqLog x₀ ≤ idealEqLog z₀)
    (h₀ : dist x₀ z₀ ≤ e) (hs : dist xs logDetEqMax ≤ e) (hc : dist z₀ c ≤ e) (hcnImpl : idealEqLog c ≤ idealEqLog z₀)
    (h : idealEqLog x₀ ^ 2 - dist c x₀ * idealEqLog x₀ ≤ W.limUnderAtTop 𝔭 xs (W.ν 𝔭 c)) :
    idealEqLog z₀ ^ 2 - 6 * e * idealEqLog z₀ ≤ W.limUnderAtTop 𝔭 logDetEqMax (W.ν 𝔭 z₀) := by
  set N := idealEqLog z₀ with hN
  have e0 : 0 ≤ e := dist_nonneg.trans h₀
  have inlInr_2 : 0 ≤ N := dist_nonneg
  have t0 : 0 ≤ idealEqLog x₀ := dist_nonneg
  have hDistIdentity_24 : dist (W.ν 𝔭 z₀) (W.ν 𝔭 0) = N := W.hDistIdentity_3 𝔭 z₀ hWeightedHomogeneousComponent
  have low : -(N * N) ≤ W.limUnderAtTop 𝔭 logDetEqMax (W.ν 𝔭 z₀) := by
    have := W.lamLeDist hWeightedHomogeneousComponent logDetEqMax (W.ν 𝔭 0) (W.ν 𝔭 z₀)
    rw [W.valueEqZero_54 𝔭 logDetEqMax hWeightedHomogeneousComponent, dist_comm (W.ν 𝔭 0), hDistIdentity_24, hn] at this
    linarith
  have l₁ := W.subLeDist_12 hWeightedHomogeneousComponent xs logDetEqMax (W.ν 𝔭 z₀)
  rw [hDistIdentity_24] at l₁
  have l₂ := W.lamLeDist hWeightedHomogeneousComponent xs (W.ν 𝔭 c) (W.ν 𝔭 z₀)
  have hDistEqDistComm_2 : dist (W.ν 𝔭 c) (W.ν 𝔭 z₀) ≤ e := (W.hDistBound 𝔭 c z₀ hWeightedHomogeneousComponent).trans (by rw [dist_comm]; exact hc)
  have t₁ : idealEqLog xs ≤ dist xs logDetEqMax + idealEqLog logDetEqMax := dist_triangle xs logDetEqMax 0
  have t₂ : N ≤ dist z₀ x₀ + idealEqLog x₀ := dist_triangle z₀ x₀ 0
  have t₃ : dist c x₀ ≤ dist c z₀ + dist z₀ x₀ := dist_triangle c z₀ x₀
  have h₀' : dist z₀ x₀ ≤ e := by rw [dist_comm]; exact h₀
  have hc' : dist c z₀ ≤ e := by rw [dist_comm]; exact hc
  have p₁ : idealEqLog xs * dist (W.ν 𝔭 c) (W.ν 𝔭 z₀) ≤ (N + e) * e :=
    mul_le_mul (by linarith) hDistEqDistComm_2 dist_nonneg (by linarith)
  have p₂ : dist xs logDetEqMax * N ≤ e * N := mul_le_mul_of_nonneg_right hs inlInr_2
  have p₃ : dist c x₀ * idealEqLog x₀ ≤ 2 * e * idealEqLog x₀ := mul_le_mul_of_nonneg_right (by linarith) t0
  rcases le_total e N with hle | hle
  · have a₁ : 0 ≤ (idealEqLog x₀ - (N - e)) * (N - e) := mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg (N - idealEqLog x₀), sq_nonneg e]
  · nlinarith [mul_le_mul_of_nonneg_right hle inlInr_2]

end ConeActMulActionDepthData
end ArithmeticProofFramework.Ultralimits
