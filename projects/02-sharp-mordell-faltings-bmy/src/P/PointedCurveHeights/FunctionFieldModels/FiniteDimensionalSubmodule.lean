import P.PointedCurveHeights.FunctionFieldModels.ExistsLogCard

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.Field.LaurentSeriesOrderTheory
open GenusImpl GenusImpl.NormalForms
open DiscFormComparison (OrderEncardCondition)

variable {k : Type} [Field k] {g : ℕ} {A : Subalgebra k k⸨X⸩}

theorem aEqOrder_2 {a b : A} (hb : b ≠ 0) (h : a.1.order = b.1.order) :
    ∃ c : k, a = c • b ∨ a.1.order < (a - c • b).1.order := by
  have hb' : b.1.coeff b.1.order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.2 (by simpa using hb)
  refine ⟨a.1.coeff b.1.order / b.1.coeff b.1.order, or_iff_not_imp_left.2 fun n => ?_⟩
  refine (HahnSeries.le_order_iff_forall (i := a.1.order + 1) fun z => n (sub_eq_zero.1 (Subtype.ext z))).2
    fun i hi => ?_
  rw [Algebra.smul_def, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, ← algebraMapIdentity_7,
    HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
  obtain e | rfl : i < a.1.order ∨ i = b.1.order := by omega
  · rw [HahnSeries.coeff_eq_zero_of_lt_order e, HahnSeries.coeff_eq_zero_of_lt_order (e.trans_eq h), mul_zero, sub_zero]
  · rw [div_mul_cancel₀ _ hb', sub_self]

theorem restrictScalarsEqTop (c : TopIntSmulSubData) (h : OrderEncardCondition g A) {I : Ideal A} {f : A} (hf : f ∈ I) (h0 : f ≠ 0) {d : ℕ}
    (hd : 2 * g - f.1.order ≤ d) : I.restrictScalars k ⊔ existsLogCard A d = ⊤ := by
  refine eq_top_iff.2 fun a ha => ?_
  clear ha
  induction hn : (-a.1.order).toNat using Nat.strong_induction_on generalizing a with | _ n ih => ?_
  by_cases ha : -(d : ℤ) ≤ a.1.order
  · exact Submodule.mem_sup_right ha
  obtain ⟨u, hu, e⟩ := valuationEqExp c h (e := (f.1.order - a.1.order).toNat) (by omega)
  have o : (u * f).1.order = u.1.order + f.1.order := HahnSeries.order_mul (by simpa using hu) (by simpa using h0)
  obtain ⟨t, ht⟩ := aEqOrder_2 (a := a) (mul_ne_zero hu h0) (by omega)
  have m : t • (u * f) ∈ I.restrictScalars k ⊔ existsLogCard A d :=
    Submodule.mem_sup_left (Submodule.smul_mem _ t (I.mul_mem_left u hf))
  obtain ht | ht := ht
  · exact ht ▸ m
  · simpa using add_mem (ih _ (by omega) (a - t • (u * f)) rfl) m

private def injOnDistinct (I : Ideal A) (d : ℕ) : existsLogCard A d →ₗ[k] A ⧸ I :=
  (Ideal.Quotient.mkₐ k I).toLinearMap.domRestrict (existsLogCard A d)

private theorem linearMapEqTop {I : Ideal A} {d : ℕ} (h : I.restrictScalars k ⊔ existsLogCard A d = ⊤) :
    LinearMap.range (injOnDistinct I d) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (h.ge (Submodule.mem_top (x := a)))
  exact ⟨⟨z, hz⟩, by simp [injOnDistinct, Ideal.Quotient.eq_zero_iff_mem.2 hy]⟩

theorem finiteDimensionalInProof_8 (c : TopIntSmulSubData) (h : OrderEncardCondition g A) {I : Ideal A} (hI : I ≠ ⊥) :
    FiniteDimensional k (A ⧸ I) := by
  obtain ⟨f, hf, h0⟩ := (Submodule.ne_bot_iff I).1 hI
  have := (finrankEqAdd_2 c h (2 * g - f.1.order).toNat).1
  exact Module.Finite.of_surjective _ (LinearMap.range_eq_top.1
    (linearMapEqTop (restrictScalarsEqTop c h hf h0 (Int.self_le_toNat _))))

theorem finiteDimensionalSubmodule_3 : ArithmeticCondition_522 := by
  intro c k _ g d A I W h hI hW hd
  have := finiteDimensionalInProof_8 c h hI
  have := fun d => (finrankEqAdd_2 c h d).1
  obtain ⟨f, hf, h0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt
    (f := injOnDistinct I (finrank k (A ⧸ I) + g)) (by have := (finrankEqAdd_2 c h (finrank k (A ⧸ I) + g)).2.2.1; omega))
  have key := (injOnDistinct I d).finrank_range_add_finrank_ker
  have e : W = (LinearMap.ker (injOnDistinct I d)).map (existsLogCard A d).subtype := by
    ext x
    rw [hW]
    exact ⟨fun hx => ⟨⟨x, hx.2⟩, Ideal.Quotient.eq_zero_iff_mem.2 hx.1, rfl⟩,
      fun ⟨y, hy, e⟩ => e ▸ ⟨Ideal.Quotient.eq_zero_iff_mem.1 hy, y.2⟩⟩
  rw [linearMapEqTop (restrictScalarsEqTop c h (f := f.1) (Ideal.Quotient.eq_zero_iff_mem.1 hf) (by simpa using h0)
    (by have := orderIff_2.1 f.2; omega)), finrank_top, ← Submodule.finrank_map_subtype_eq, ← e] at key
  have := (finrankEqAdd_2 c h d).2.2.2 (by omega)
  omega

end Arithmetic.MilnorWood.Field.LaurentSeriesOrderTheory
