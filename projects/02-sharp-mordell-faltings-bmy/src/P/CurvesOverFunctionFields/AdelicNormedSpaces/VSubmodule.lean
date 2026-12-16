import P.CurvesOverFunctionFields.AdelicNormedSpaces.CastSuccBound

noncomputable section

namespace Arithmetic.FunctionFieldCurves.SumUnivCastSuccCastSuccInjectiveTheory

open IntermediateField Module
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem sumLeOne_13 {N : GenElimCondition L t} {ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0} {r s : ℕ} {e : Fin r → V}
    (ha : SubmoduleSpanCondition_2 ν (.span Ω (Set.range e))) {g : Fin s → Fin r → Ω} (hg : ∀ i j, g i j ∈ N.1)
    (hgν : ∀ b i, ν b (∑ j, g i j • e j) ≤ 1) :
    ∀ x ∈ Submodule.span L (Set.range g), (∀ j, x j ∈ N.1) ∧ ∀ b, ν b (∑ j, x j • e j) ≤ 1 := by
  have hmem : ∀ x : Fin r → Ω, ∑ j, x j • e j ∈ Submodule.span Ω (Set.range e) := fun x =>
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨hg i, fun b => hgν b i⟩
  | zero =>
    refine ⟨fun j => N.1.zero_mem, fun b => ?_⟩
    obtain ⟨_, f, -, hon⟩ := ha.1 b
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
    rw [hon.toFunEqZero]
    exact zero_le_one
  | add x y _ _ hx hy =>
    refine ⟨fun j => N.1.add_mem (hx.1 j) (hy.1 j), fun b => ?_⟩
    obtain ⟨_, f, hs, hon⟩ := ha.1 b
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    exact (hon.add_memInProof (hs ▸ hmem x) (hs ▸ hmem y)).trans (max_le (hx.2 b) (hy.2 b))
  | smul c x _ hx =>
    have halg : algebraMap L Ω c ∈ N.1 := by
      rw [IsScalarTower.algebraMap_apply L L⟮t⟯ Ω]
      exact N.1.algebraMap_mem _
    refine ⟨fun j => ?_, fun b => ?_⟩
    · rw [Pi.smul_apply, Algebra.smul_def]
      exact N.1.mul_mem halg (hx.1 j)
    · obtain ⟨_, f, hs, hon⟩ := ha.1 b
      have h : ∑ j, (c • x) j • e j = algebraMap L Ω c • ∑ j, x j • e j := by
        simp only [Pi.smul_apply, Algebra.smul_def, mul_smul, Finset.smul_sum]
      rw [h, hon.smul _ (hs ▸ hmem x)]
      by_cases hc : c = 0
      · simp [hc]
      · rw [b.2.1 c hc, one_mul]
        exact hx.2 b

theorem finiteDimensionalLeFinrank_13 (valuationCondition_92 : ValuationCondition_14) (hC : CardInjectiveSupportMonomialPrimes) (hS : VSubmoduleCondition) (hB : VSpanCondition)
    (hb : ElimInrCondition L t) (hM : BothOffVData L t) (N : GenElimCondition L t) (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) :
    ∀ (r : ℕ) (e : Fin r → V), LinearIndependent Ω e → AlgOfSizeQuotOfSizeCondition N ν e →
      SubmoduleSpanCondition_2 ν (.span Ω (Set.range e)) → (∀ b j, ν b (e j) ≤ 1) →
      ∀ U : Submodule L (Fin r → Ω), FiniteDimensional L U →
        (∀ x ∈ U, (∀ j, x j ∈ N.1) ∧ ∀ b, ν b (∑ j, x j • e j) ≤ 1) →
        (finrank L U : ℝ) ≤ r + finrank L⟮t⟯ N.1 * integralIdentity_2 ν (.span Ω (Set.range e)) := by
  intro r
  induction r with
  | zero =>
    intro e he hr ha h1 U hU hx
    have hU0Impl : finrank L U = 0 := Module.finrank_zero_of_subsingleton
    have hvImpl : ∀ b : FieldPointAbsoluteValueStrictData L t, integralIdentity Ω (ν b) e = 1 := fun b => by simp [integralIdentity]
    have hSubmoduleIdentity_13 : integralIdentity_2 ν (Submodule.span Ω (Set.range e)) = 0 := by
      rw [(hB L Ω t hb V V V ν 0 e ha he).2.1]
      have hz : (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (integralIdentity Ω (ν b) e)) = 0 := funext fun b => by
        rw [hvImpl b, valueEqZero_15]
        rfl
      rw [hz]
      exact hM.vInProof.aevalIff
    rw [hU0Impl, hSubmoduleIdentity_13]
    simp
  | succ n ih =>
    intro e he hr ha h1 U hU hx
    obtain ⟨D, hD0, hDle, hlength⟩ := castSuccBound valuationCondition_92 hC hS hB hb hM N ν e he hr ha h1
    obtain ⟨hInjBound, -⟩ := hM.maximalIdealEqLog N
    have := hInjBound
    have := hC.ratFunc_5 L N.1 D
    let φ : U →ₗ[L] Ω := (LinearMap.proj (R := L) (φ := fun _ : Fin (n + 1) => Ω) (Fin.last n)).comp
      U.subtype
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    let ι : N.1 →ₗ[L] Ω :=
      { toFun := fun x => x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hrange : LinearMap.range φ ≤ (pImpl L D).map ι := by
      rintro _ ⟨u, rfl⟩
      obtain ⟨hN, hν⟩ := hx u.1 u.2
      refine ⟨⟨u.1 (Fin.last n), hN _⟩, hlength _ ⟨fun i => u.1 i.castSucc, fun b => ?_⟩, rfl⟩
      have h := hν b
      rw [Fin.sum_univ_castSucc] at h
      exact h
    have hr1 : finrank L (LinearMap.range φ) ≤ finrank L (pImpl L D) :=
      (Submodule.finrank_mono hrange).trans (Submodule.finrank_map_le _ _)
    have hdim : (finrank L (pImpl L D) : ℝ) ≤ D.asIdealEqP + 1 := by exact_mod_cast hC.finrankCondition L N.1 D hD0
    let τ : LinearMap.ker φ →ₗ[L] (Fin n → Ω) :=
      (LinearMap.pi fun i : Fin n =>
        LinearMap.proj (R := L) (φ := fun _ : Fin (n + 1) => Ω) i.castSucc).comp
        (U.subtype.comp (LinearMap.ker φ).subtype)
    have hlast : ∀ k : LinearMap.ker φ, k.1.1 (Fin.last n) = 0 := fun k => LinearMap.mem_ker.mp k.2
    have hτ : Function.Injective τ := by
      intro k k' h
      apply Subtype.ext
      apply Subtype.ext
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [hlast k, hlast k']
      · exact congrFun h i
    have hkerImpl : finrank L (LinearMap.ker φ) = finrank L (LinearMap.range τ) :=
      (LinearMap.finrank_range_of_inj hτ).symm
    have hle : Submodule.span Ω (Set.range fun i : Fin n => e i.castSucc) ≤
        Submodule.span Ω (Set.range e) :=
      Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, rfl⟩)
    have hihImpl := ih (fun i => e i.castSucc) (he.comp Fin.castSucc (Fin.castSucc_injective n))
      (castSuccGt hr) (hS L Ω t hb V V V ν _ _ ha hle) (fun b j => h1 b _) (LinearMap.range τ)
      inferInstance (by
        rintro _ ⟨k, rfl⟩
        obtain ⟨hN, hν⟩ := hx k.1.1 k.1.2
        refine ⟨fun j => hN _, fun b => ?_⟩
        have h := hν b
        rw [Fin.sum_univ_castSucc, hlast k, zero_smul, add_zero] at h
        exact h)
    rw [← hrk, hkerImpl]
    push_cast
    have hFinrankIdentity_2 : (finrank L (LinearMap.range φ) : ℝ) ≤ finrank L (pImpl L D) := by exact_mod_cast hr1
    linarith

end Arithmetic.FunctionFieldCurves.SumUnivCastSuccCastSuccInjectiveTheory

namespace Arithmetic.FunctionFieldCurves

open Module

theorem vSubmodule : ValuationConditionVSubmodule_8 := by
  intro valuationCondition_92 hCoeffEqMulPos hC hS hB _ L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ N ν r s e g he hr ha hg hgi hgν h1
  have h := SumUnivCastSuccCastSuccInjectiveTheory.finiteDimensionalLeFinrank_13 valuationCondition_92 hC hS hB hb (hCoeffEqMulPos L Ω t hb) N ν r e he hr ha h1
    (Submodule.span L (Set.range g)) (FiniteDimensional.span_of_finite L (Set.finite_range g))
    (SumUnivCastSuccCastSuccInjectiveTheory.sumLeOne_13 ha hg hgν)
  rwa [finrank_span_eq_card hgi, Fintype.card_fin] at h

end Arithmetic.FunctionFieldCurves
