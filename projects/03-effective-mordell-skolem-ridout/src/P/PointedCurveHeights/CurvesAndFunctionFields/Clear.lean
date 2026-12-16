import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace regularCondition

open IsLocalRing Module

variable (M : ModelInProof) (Γ : ModelValuationSubringFieldAdjoinData M)

def iffLinearIndependentSubmodule (E : Submodule M.F M.K) : Submodule M.O M.K where
  carrier := {f | f ∈ E ∧ f ∈ Γ.V}
  add_mem' := fun ha hb => ⟨E.add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
  zero_mem' := ⟨E.zero_mem, Γ.V.zero_mem⟩
  smul_mem' := fun a f hf => by
    refine ⟨?_, ?_⟩
    · rw [← algebraMap_smul M.F a f]; exact E.smul_mem _ hf.1
    · rw [Algebra.smul_def]; exact mul_mem (Γ.base a) hf.2

theorem inj : Function.Injective (algebraMap M.O M.K) := by
  rw [IsScalarTower.algebraMap_eq M.O M.F M.K]
  exact (algebraMap M.F M.K).injective.comp (IsFractionRing.injective M.O M.F)

theorem clear (hG : FilterCondition) (x : M.K) :
    ∃ c : M.O, c ≠ 0 ∧ algebraMap M.O M.K c * x ∈ Γ.V := by
  obtain ⟨-, -, hvalImpl, -, -⟩ := hG M Γ
  obtain ⟨a, ha⟩ := hvalImpl x
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := M.O) a
  have hq0Impl : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hIrreducibleIdentity : algebraMap M.O M.K q ≠ 0 := fun h => hq0Impl (inj M (by rw [h, map_zero]))
  refine ⟨q, hq0Impl, ?_⟩
  rw [← ValuationSubring.valuation_le_one_iff, map_mul, ha, map_div₀,
    ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, ← map_mul,
    mul_div_cancel₀ _ hIrreducibleIdentity, ValuationSubring.valuation_le_one_iff]
  exact Γ.base p

theorem mvPolynomialEqTotalDegree (hG : FilterCondition) (hC : ValuationSubringSurjectiveCondition) (E : Submodule M.F M.K) (ϖ : M.O)
    (hϖ : Irreducible ϖ) (f : Γ.V) (hfE : f.1 ∈ E) (h0 : Γ.ρ f = 0) :
    ∃ g ∈ iffLinearIndependentSubmodule M Γ E, f.1 = algebraMap M.O M.K ϖ * g := by
  obtain ⟨-, -, hvalImpl, hrange, -⟩ := hG M Γ
  have hkerImpl := (hC M.K Γ.L Γ.V Γ.ρ ⊤ Γ.gEqInl).1
  have hAlgebraMapNeRoot_7 : algebraMap M.O M.K ϖ ≠ 0 :=
    fun h => hϖ.ne_zero (inj M (by rw [h, map_zero]))
  have hlt : Γ.V.valuation f.1 < 1 := (hkerImpl f).1 h0
  obtain ⟨a, ha⟩ := hvalImpl f.1
  have hmem : algebraMap M.F M.K a ∈ Γ.V := by
    rw [← ValuationSubring.valuation_le_one_iff, ← ha]; exact hlt.le
  obtain ⟨x, rfl⟩ := (hrange a).1 hmem
  rw [← IsScalarTower.algebraMap_apply] at ha
  have hx : x ∈ maximalIdeal M.O := by
    have h1 := (hkerImpl ⟨_, Γ.base x⟩).2 (by rw [← ha]; exact hlt)
    rw [Γ.const, map_eq_zero_iff _ (algebraMap M.AlgebraicClosureMvPolynomialCarrier Γ.L).injective, residue_eq_zero_iff] at h1
    exact h1
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ,
    Ideal.mem_span_singleton'] at hx
  obtain ⟨y, rfl⟩ := hx
  refine ⟨(algebraMap M.O M.K ϖ)⁻¹ * f.1, ⟨?_, ?_⟩, (mul_inv_cancel_left₀ hAlgebraMapNeRoot_7 _).symm⟩
  · have : (algebraMap M.O M.K ϖ)⁻¹ = algebraMap M.F M.K (algebraMap M.O M.F ϖ)⁻¹ := by
      rw [map_inv₀, ← IsScalarTower.algebraMap_apply]
    rw [this, ← Algebra.smul_def]
    exact E.smul_mem _ hfE
  · rw [← ValuationSubring.valuation_le_one_iff, map_mul, ha, map_mul, map_mul, map_inv₀,
      mul_comm, mul_assoc, mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 hAlgebraMapNeRoot_7), mul_one,
      ValuationSubring.valuation_le_one_iff]
    exact Γ.base y

end regularCondition

theorem regularCondition : RegularCondition_5 := by
  intro hG hC hL M Γ E hE
  classical
  set N := regularCondition.iffLinearIndependentSubmodule M Γ E with hXIdentity_2
  have hfg := hL M Γ E N hE (fun f hf => hf)
  have : Module.Finite M.O N := Module.Finite.iff_fg.2 hfg
  have : Module.IsTorsionFree M.O M.K :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (regularCondition.inj M)
  have : Module.Free M.O N := Module.free_of_finite_type_torsion_free'
  set b := Module.Free.chooseBasis M.O N
  let e : Module.Free.ChooseBasisIndex M.O N → M.K := fun i => (b i : M.K)
  have he : ∀ i, e i ∈ Γ.V := fun i => (b i).2.2
  have heE : ∀ i, e i ∈ E := fun i => (b i).2.1
  let u : Module.Free.ChooseBasisIndex M.O N → Γ.V := fun i => ⟨e i, he i⟩
  have hsum : ∀ (c : Module.Free.ChooseBasisIndex M.O N → M.O) (f : Γ.V),
      f.1 = ∑ i, c i • e i → Γ.ρ f = ∑ i, IsLocalRing.residue M.O (c i) • Γ.ρ (u i) := by
    intro c f hf
    have hf' : f = ∑ i, (⟨_, Γ.base (c i)⟩ : Γ.V) * u i := by
      apply Subtype.ext
      rw [hf]
      push_cast
      simp only [Algebra.smul_def, u]
    rw [hf', map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, Γ.const, Algebra.smul_def]
  have hrepr : ∀ (x : M.K) (hx : x ∈ N), x = ∑ i, (b.repr ⟨x, hx⟩ i) • e i := by
    intro x hx
    have := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
    push_cast at this
    exact this.symm
  have hLinearIndependentIdentity_21 : LinearIndependent M.O e := b.linearIndependent.map' N.subtype N.ker_subtype
  have hLinearIndependentEqBy_10 : LinearIndependent M.F e := (LinearIndependent.iff_fractionRing M.O M.F).1 hLinearIndependentIdentity_21
  have hspanImpl : Submodule.span M.F (Set.range e) = E := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact heE i
    · intro x hx
      obtain ⟨c, hc0, hcx⟩ := regularCondition.clear M Γ hG x
      have cardInProof_126 : algebraMap M.O M.K c * x ∈ N := by
        refine ⟨?_, hcx⟩
        rw [IsScalarTower.algebraMap_apply M.O M.F M.K, ← Algebra.smul_def]
        exact E.smul_mem _ hx
      have hinImpl : algebraMap M.O M.K c * x ∈ Submodule.span M.F (Set.range e) := by
        rw [hrepr _ cardInProof_126]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [← algebraMap_smul M.F]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hcF : algebraMap M.O M.F c ≠ 0 :=
        fun h => hc0 (IsFractionRing.injective M.O M.F (by rw [h, map_zero]))
      have hx' : x = (algebraMap M.O M.F c)⁻¹ • (algebraMap M.O M.K c * x) := by
        rw [Algebra.smul_def, map_inv₀, ← IsScalarTower.algebraMap_apply,
          inv_mul_cancel_left₀]
        rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
        exact (map_ne_zero _).2 hcF
      rw [hx']
      exact Submodule.smul_mem _ _ hinImpl
  have hFinrankEqCard : Module.finrank M.F E = Fintype.card (Module.Free.ChooseBasisIndex M.O N) := by
    rw [← hspanImpl]; exact finrank_span_eq_card hLinearIndependentEqBy_10
  have hLinearIndependentEqBy_14 : LinearIndependent M.AlgebraicClosureMvPolynomialCarrier fun i => Γ.ρ (u i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    choose c hc using fun i => IsLocalRing.residue_surjective (g i)
    have hfVImpl : ∑ i, c i • e i ∈ Γ.V :=
      sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (Γ.base _) (he i)
    have hfE : ∑ i, c i • e i ∈ E := E.sum_mem fun i _ => by
      rw [← algebraMap_smul M.F]; exact E.smul_mem _ (heE i)
    have h0 : Γ.ρ ⟨_, hfVImpl⟩ = 0 := by
      rw [hsum c _ rfl, ← hg]
      simp only [hc]
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
    obtain ⟨n, hnN, hfnImpl⟩ := regularCondition.mvPolynomialEqTotalDegree M Γ hG hC E ϖ hϖ ⟨_, hfVImpl⟩ hfE h0
    set d := b.repr ⟨n, hnN⟩
    have hsub : ∑ j, (c j - ϖ * d j) • e j = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, mul_smul]
      rw [← Finset.smul_sum, ← hrepr n hnN, sub_eq_zero]
      simp only at hfnImpl
      rw [hfnImpl, Algebra.smul_def]
    have hci := Fintype.linearIndependent_iff.1 hLinearIndependentIdentity_21 _ hsub i
    rw [← hc i, sub_eq_zero.1 hci, map_mul]
    have : IsLocalRing.residue M.O ϖ = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit)
    rw [this, zero_mul]
  refine ⟨Submodule.span M.AlgebraicClosureMvPolynomialCarrier (Set.range fun i => Γ.ρ (u i)), ?_, ?_⟩
  · ext y
    constructor
    · intro hy
      obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun M.AlgebraicClosureMvPolynomialCarrier).1 hy
      choose c hc using fun i => IsLocalRing.residue_surjective (g i)
      have hfVImpl : ∑ i, c i • e i ∈ Γ.V :=
        sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (Γ.base _) (he i)
      have hfE : ∑ i, c i • e i ∈ E := E.sum_mem fun i _ => by
        rw [← algebraMap_smul M.F]; exact E.smul_mem _ (heE i)
      refine ⟨⟨_, hfVImpl⟩, hfE, ?_⟩
      rw [hsum c _ rfl]
      simp only [hc]
    · rintro ⟨f, hfE, rfl⟩
      have hfN : f.1 ∈ N := ⟨hfE, f.2⟩
      rw [SetLike.mem_coe, hsum _ f (hrepr _ hfN)]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [finrank_span_eq_card hLinearIndependentEqBy_14, hFinrankEqCard]

end Arithmetic.SmoothCurve
