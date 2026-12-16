module
public import P.SerreUniformityBounds.MultiplicityEstimates.PartialDerivFun

@[expose] public section

noncomputable section

namespace Corollaries.EllipticTranscendence

namespace ArithmeticAbelianHeightsCondition_69

theorem sumIdentity_645 {X : Type} (S : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ S] :
    ∃ (n : ℕ) (x : Fin n → X) (h : Fin n → X → ℂ), (∀ j, h j ∈ S) ∧ ∀ F ∈ S, F = ∑ j, F (x j) • h j := by
  let ev : X → Module.Dual ℂ S := fun x => LinearMap.proj x ∘ₗ S.subtype
  obtain ⟨κ, a, -, hspanImpl, hli⟩ := exists_linearIndependent' ℂ ev
  have : Finite κ := hli.finite
  have := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  let pts : Fin (Fintype.card κ) → X := a ∘ e.symm
  let Φ : S →ₗ[ℂ] (Fin (Fintype.card κ) → ℂ) := LinearMap.pi fun j => ev (pts j)
  have hkerImpl : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro F hF
    have hallImpl : ∀ φ ∈ Submodule.span ℂ (Set.range ev), φ F = 0 := by
      rw [← hspanImpl]
      intro φ hφ
      induction hφ using Submodule.span_induction with
      | mem φ hφ =>
        obtain ⟨k, rfl⟩ := hφ
        have := congrFun hF (e k)
        simpa [Φ, pts] using this
      | zero => simp
      | add _ _ _ _ h₁ h₂ => simp [h₁, h₂]
      | smul c _ _ h => simp [h]
    exact Subtype.ext (funext fun x => by simpa [ev] using hallImpl (ev x) (Submodule.subset_span ⟨x, rfl⟩))
  obtain ⟨L, hL⟩ := Φ.exists_leftInverse_of_injective hkerImpl
  refine ⟨_, pts, fun j => (L (Pi.single j 1) : X → ℂ), fun j => (L _).2, fun F hF => ?_⟩
  have h₁ : (⟨F, hF⟩ : S) = L (Φ ⟨F, hF⟩) := (LinearMap.congr_fun hL _).symm
  have h₂ : Φ ⟨F, hF⟩ = ∑ j, F (pts j) • Pi.single j 1 := by
    ext j
    simp [Φ, ev, Finset.sum_apply, Pi.single_apply]
  have h₃ := congrArg Subtype.val h₁
  rw [h₂, map_sum] at h₃
  simpa [map_smul, Submodule.coe_sum] using h₃

def valuationEqAlgebraMap (θ : ℂ → ℂ) (N : ℕ) (b a z : ℂ) : ℂ := θ (z - 2 * N * a + b) * θ (z - b)

theorem addGt_177 {Λ : PeriodPair} {η : ℂ →ₗ[ℝ] ℂ} {θ : ℂ → ℂ} (hθ : AddSubmonoidModelCondition Λ η θ) {N : ℕ} {u : ℂ → ℂ}
    (hu : WittVectorMvPolynomialCondition Λ η N u) (b a : ℂ) : WittVectorMvPolynomialCondition Λ η (N + 1) fun z => u (z + a) * valuationEqAlgebraMap θ N b a z := by
  refine ⟨(hu.1.comp (differentiable_id.add_const a)).mul ((hθ.differentiable.comp ?_).mul
    (hθ.differentiable.comp ?_)), ?_⟩
  · fun_prop
  · fun_prop
  intro ω hω z
  obtain ⟨s, hs⟩ := hθ.period ω hω
  have e₁ := hu.2 ω hω (z + a)
  have e₂ := hs (z - 2 * N * a + b)
  have e₃ := hs (z - b)
  dsimp only [valuationEqAlgebraMap]
  rw [show z + ω + a = z + a + ω by ring, e₁, show z + ω - 2 * N * a + b = z - 2 * N * a + b + ω by ring, e₂,
    show z + ω - b = z - b + ω by ring, e₃]
  have hs₂ : ((s : ℤ) : ℂ) * (s : ℤ) = 1 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num
  have hexpImpl : Complex.exp (N * η ω * (2 * (z + a) + ω)) * Complex.exp (η ω * (z - 2 * N * a + b + ω / 2)) *
      Complex.exp (η ω * (z - b + ω / 2)) = Complex.exp (((N + 1 : ℕ) : ℂ) * η ω * (2 * z + ω)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  linear_combination (u (z + a) * θ (z - 2 * N * a + b) * θ (z - b) * Complex.exp (N * η ω * (2 * (z + a) + ω)) *
    Complex.exp (η ω * (z - 2 * N * a + b + ω / 2)) * Complex.exp (η ω * (z - b + ω / 2))) * hs₂ +
    (u (z + a) * θ (z - 2 * N * a + b) * θ (z - b)) * hexpImpl

def expBound (θ : ℂ → ℂ) (N : ℕ) (b : ℂ) (p : (Fin 2 → ℂ) × (Fin 2 → ℂ)) : ℂ :=
  valuationEqAlgebraMap θ N b (p.1 0) (p.2 0) * valuationEqAlgebraMap θ N b (p.1 1) (p.2 1)

def toFunExpBound (θ : ℂ → ℂ) (N : ℕ) (b : ℂ) (a : Fin 2 → ℂ) :
    ((Fin 2 → ℂ) → ℂ) →ₗ[ℂ] ((Fin 2 → ℂ) → ℂ) where
  toFun G z := G (z + a) * expBound θ N b (a, z)
  map_add' G H := by
    ext z
    simp [add_mul]
  map_smul' c G := by
    ext z
    simp [mul_assoc]

theorem addMembership_35 {Λ : PeriodPair} {η : ℂ →ₗ[ℝ] ℂ} {θ : ℂ → ℂ} (hθ : AddSubmonoidModelCondition Λ η θ) {N : ℕ}
    {f : (Fin 2 → ℂ) → ℂ} (hf : f ∈ specialisesLeLogHeight Λ η N) (b : ℂ) (a : Fin 2 → ℂ) :
    toFunExpBound θ N b a f ∈ specialisesLeLogHeight Λ η (N + 1) := by
  have hle : specialisesLeLogHeight Λ η N ≤ (specialisesLeLogHeight Λ η (N + 1)).comap (toFunExpBound θ N b a) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, v, hu, hvImpl, rfl⟩
    refine Submodule.subset_span ⟨_, _, addGt_177 hθ hu b (a 0), addGt_177 hθ hvImpl b (a 1), ?_⟩
    ext z
    simp only [toFunExpBound, expBound, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
    ring
  exact hle hf

theorem analyticOnNhdExpBound {θ : ℂ → ℂ} (hθ : Differentiable ℂ θ) (N : ℕ) (b : ℂ) :
    AnalyticOnNhd ℂ (expBound θ N b) Set.univ := by
  intro p _
  have resInProof_20 : ∀ w, AnalyticAt ℂ θ w := hθ.analyticAt
  have hc : ∀ (i : Fin 2) (j : Bool), AnalyticAt ℂ (fun p : (Fin 2 → ℂ) × (Fin 2 → ℂ) => (if j then p.1 else p.2) i) p := by
    intro i j
    cases j
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i ∘L ContinuousLinearMap.snd ℂ _ _).analyticAt p
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i ∘L ContinuousLinearMap.fst ℂ _ _).analyticAt p
  have hf : ∀ i : Fin 2, AnalyticAt ℂ (fun p : (Fin 2 → ℂ) × (Fin 2 → ℂ) => valuationEqAlgebraMap θ N b (p.1 i) (p.2 i)) p := by
    intro i
    exact ((resInProof_20 _).comp (((hc i false).sub (analyticAt_const.mul (hc i true))).add analyticAt_const)).mul
      ((resInProof_20 _).comp ((hc i false).sub analyticAt_const))
  exact (hf 0).mul (hf 1)

theorem logBound_8 {Λ : PeriodPair} {η : ℂ →ₗ[ℝ] ℂ} {θ : ℂ → ℂ} (hθ : AddSubmonoidModelCondition Λ η θ) {Γ : Type} [Fintype Γ]
    (x : Γ → Fin 2 → ℂ) : ∃ b : ℂ, ∀ γ i, θ (x γ i + b) ≠ 0 ∧ θ (x γ i - b) ≠ 0 := by
  have hcountImpl : (Λ.lattice : Set ℂ).Countable :=
    Set.countable_coe_iff.mp (Countable.of_equiv _ Λ.latticeEquivProd.toEquiv.symm)
  let supportLeLog : Set ℂ := ⋃ γ, ⋃ i, ((fun w => w - x γ i) '' Λ.lattice ∪ (fun w => x γ i - w) '' Λ.lattice)
  have hUnivGtGood : supportLeLog.Countable :=
    Set.countable_iUnion fun γ => Set.countable_iUnion fun i => (hcountImpl.image _).union (hcountImpl.image _)
  obtain ⟨b, hb⟩ : ∃ b, b ∉ supportLeLog := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact not_countable_complex (hUnivGtGood.mono fun b _ => h b)
  refine ⟨b, fun γ i => ⟨fun h => hb ?_, fun h => hb ?_⟩⟩
  · rw [hθ.zero_iff] at h
    exact Set.mem_iUnion_of_mem γ (Set.mem_iUnion_of_mem i (Or.inl ⟨_, h, by simp⟩))
  · rw [hθ.zero_iff] at h
    exact Set.mem_iUnion_of_mem γ (Set.mem_iUnion_of_mem i (Or.inr ⟨_, h, by simp⟩))

end ArithmeticAbelianHeightsCondition_69

open ArithmeticAbelianHeightsCondition_69 in
theorem logBoundFiniteDimensional : ArithmeticAbelianHeightsCondition_69 := by
  intro hL Λ η θ hθ N Γ _ x f hf
  obtain ⟨b, hb⟩ := logBound_8 hθ x
  have : FiniteDimensional ℂ (specialisesLeLogHeight Λ η (N + 1)) :=
    Module.rank_lt_aleph0_iff.mp (((hL Λ η θ hθ (N + 1)).2.2).trans_lt (Cardinal.natCast_lt_aleph0))
  obtain ⟨n, p, h, hh, hexpImpl⟩ := sumIdentity_645 (specialisesLeLogHeight Λ η (N + 1))
  have hU := analyticOnNhdExpBound hθ.differentiable N b
  have hfe : AnalyticOnNhd ℂ f Set.univ := ((hL Λ η θ hθ N).1 f hf).1
  refine ⟨n, expBound θ N b, fun j a => f (p j + a) * expBound θ N b (a, p j), h, hU, fun γ => ?_,
    fun j => ⟨?_, hh j⟩, fun a z => ?_⟩
  · simp only [expBound, valuationEqAlgebraMap, Pi.zero_apply, mul_zero, sub_zero]
    exact mul_ne_zero (mul_ne_zero (hb γ 0).1 (hb γ 0).2) (mul_ne_zero (hb γ 1).1 (hb γ 1).2)
  · intro a _
    exact ((hfe _ trivial).comp (analyticAt_const.add analyticAt_id)).mul
      ((hU _ trivial).comp (analyticAt_id.prod analyticAt_const))
  · have := congrFun (hexpImpl _ (addMembership_35 hθ hf b a)) z
    simpa [toFunExpBound, Finset.sum_apply] using this

end Corollaries.EllipticTranscendence
