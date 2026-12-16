import P.ArithmeticMiyaokaYau.BranchFrames.ParFrame
import P.ArithmeticMiyaokaYau.BranchFrames.FrameConst

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open Module FunctionFieldCurves IntermediateField DynamicalSetting Parshin Parshin.DataImpl Parshin.UnivFilterCondition
open scoped Classical

theorem LiftConeConditionCondition.asIdealEqP {n : ℕ} {C : FieldAlgTopParData} {a : Fin (n + 1) × Fin (n + 1) → ℂ} (h : ModelInProof a C.z) : C.TotalDegreeTopCondition (2 * n) := by
  have inj : Function.Injective (box (n := n)) := fun t t' e =>
    Prod.ext (Fin.ext (by simpa [box] using DFunLike.congr_fun e 0))
      (Fin.ext (by simpa [box] using DFunLike.congr_fun e 1))
  refine ⟨∑ t, MvPolynomial.monomial (box t) (a t), fun e => h.1 (funext fun t => ?_), ?_, ?_⟩
  · have := congrArg (fun p : MvPolynomial (Fin 2) ℂ => p.coeff (box t)) e
    simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, inj.eq_iff] using this
  · refine MvPolynomial.totalDegree_finsetSum_le fun t _ => (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    have := t.1.2
    have := t.2.2
    simp [box]
    omega
  · rw [← h.2, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Algebra.smul_def]
    simp [box]

theorem specCoordBlowupChartRing : LiftConeConditionCondition := by
  intro o K _ _ _ z X hz
  have sp := o.cardBound
  let σ : AlgebraicClosureCarrier →+* ℂ := (IsAlgClosed.lift : AlgebraicClosureCarrier →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨F, _, _, _, j, hl⟩ := (sp.extend AlgebraicClosureCarrier K).1 ℂ σ
  obtain ⟨X', hX⟩ := sp.frames _ _ AlgebraicClosureCarrier K ℂ _ _ _ hl X
  obtain ⟨s, hs⟩ := sp.maximalIdealEqLog _ _ AlgebraicClosureCarrier K ℂ _ _ _ hl
  have comm (c) : j (algebraMap AlgebraicClosureCarrier K c) = algebraMap ℂ F (σ c) := hl.comm c
  have hx : (X' ()).x = j X.x := hX
  have top : adjoin ℂ (Set.range (j ∘ z)) = ⊤ := by
    obtain ⟨T, hT⟩ := hl.gen
    replace hT : adjoin ℂ (j '' T) = ⊤ := hT
    rw [eq_top_iff, ← hT, adjoin_le_iff]
    rintro _ ⟨f, -, rfl⟩
    have hf : f ∈ adjoin AlgebraicClosureCarrier (Set.range z) := hz ▸ IntermediateField.mem_top
    induction hf using adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact subset_adjoin _ _ ⟨i, rfl⟩
    | algebraMap c => rw [comm]; exact IntermediateField.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  refine ⟨σ, ⟨F, j ∘ z, top⟩, j, X' (), s (), rfl, hx, hl, hs, fun n a h => ?_, fun N r b h i => ?_⟩
  · have : ModelInProof (σ ∘ a) (j ∘ z) := by
      refine ⟨fun e => h.1 (funext fun t => (map_eq_zero σ).mp (congrFun e t)), ?_⟩
      have := congrArg j h.2
      simpa [Algebra.smul_def, comm] using this
    exact ⟨this, LiftConeConditionCondition.asIdealEqP (C := ⟨F, j ∘ z, top⟩) this⟩
  · rcases h i with ⟨n, h1, h2⟩ | ⟨y, h1, h2, h3⟩
    · exact .inl ⟨n, h1, by simp [h2]⟩
    · have e1 : (s () y).oneLeFinrank 0 (j X.x) ↔ y.oneLeFinrank 0 X.x := hs.ge y 0 X.x
      have e2 : (s () y).val (j X.x) = σ (y.val X.x) := hs.val y X.x
      have e3Impl : (X' ()).K (s () y) = X.K y := (sp.canon _ _ AlgebraicClosureCarrier K ℂ _ _ _ hl X X' s hX hs).1 y
      exact .inr ⟨s () y, hx ▸ e1.mpr h1, e3Impl ▸ h2, by rw [hx, e2, h3]; rfl⟩

end Arithmetic.EffectiveFormImpl
