import P.MilnorWoodMethod.LaurentPlaneModels.Frames

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

variable {ι A : Type} [CommRing A] [Algebra ℂ A] (e : Module.Basis ι ℂ A) (K : Subfield ℂ)

def NeZeroEvenEvenActionData (y : A) : Prop := ∀ i, e.repr y i ∈ K

def SubmoduleSpanCondition_39 (I : Ideal A) : Prop := ∀ y ∈ I, y ∈ Submodule.span ℂ {w | w ∈ I ∧ NeZeroEvenEvenActionData e K w}

variable {e K}

namespace NeZeroEvenEvenActionData

private theorem aevalIff : NeZeroEvenEvenActionData e K 0 := fun i => by simp

private theorem add {y z : A} (hy : NeZeroEvenEvenActionData e K y) (hz : NeZeroEvenEvenActionData e K z) : NeZeroEvenEvenActionData e K (y + z) := fun i => by
  rw [map_add, Finsupp.add_apply]
  exact K.add_mem (hy i) (hz i)

private theorem intermediateFieldGt {y z : A} (hy : NeZeroEvenEvenActionData e K y) (hz : NeZeroEvenEvenActionData e K z) : NeZeroEvenEvenActionData e K (y - z) := fun i => by
  rw [map_sub, Finsupp.sub_apply]
  exact K.sub_mem (hy i) (hz i)

private theorem smul {c : ℂ} {y : A} (hc : c ∈ K) (hy : NeZeroEvenEvenActionData e K y) : NeZeroEvenEvenActionData e K (c • y) := fun i => by
  rw [map_smul, Finsupp.smul_apply]
  exact K.mul_mem hc (hy i)

private theorem mprInProof {κ : Type} {s : Finset κ} {v : κ → A} (h : ∀ j ∈ s, NeZeroEvenEvenActionData e K (v j)) :
    NeZeroEvenEvenActionData e K (∑ j ∈ s, v j) :=
  Finset.sum_induction v (NeZeroEvenEvenActionData e K) (fun _ _ => add) aevalIff h

private theorem valuationEqOne_4 (j : ι) : NeZeroEvenEvenActionData e K (e j) := fun i => by
  classical
  rw [e.repr_self, Finsupp.single_apply]
  split_ifs
  exacts [K.one_mem, K.zero_mem]

end NeZeroEvenEvenActionData

private theorem reprIdentity_9 (e : Module.Basis ι ℂ A) (y : A) : ∑ i ∈ (e.repr y).support, e.repr y i • e i = y :=
  e.linearCombination_repr y

private theorem NeZeroEvenEvenActionData.mul (hm : ∀ i j, NeZeroEvenEvenActionData e K (e i * e j)) {y z : A} (hy : NeZeroEvenEvenActionData e K y)
    (hz : NeZeroEvenEvenActionData e K z) : NeZeroEvenEvenActionData e K (y * z) := by
  rw [← reprIdentity_9 e y, ← reprIdentity_9 e z, Finset.sum_mul_sum]
  refine NeZeroEvenEvenActionData.mprInProof fun i _ => NeZeroEvenEvenActionData.mprInProof fun j _ => ?_
  rw [smul_mul_smul_comm]
  exact NeZeroEvenEvenActionData.smul (K.mul_mem (hy i) (hz j)) (hm i j)

private theorem linearCombinationReprFinsupp : SubmoduleSpanCondition_39 e K ⊤ := fun y _ => by
  rw [← reprIdentity_9 e y]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨Submodule.mem_top, NeZeroEvenEvenActionData.valuationEqOne_4 i⟩)

private theorem ringHomKer_25 (h₁ : NeZeroEvenEvenActionData e K 1) (x : A →ₐ[ℂ] ℂ) (hx : ∀ i, x (e i) ∈ K) :
    SubmoduleSpanCondition_39 e K (RingHom.ker x) := fun y hy => by
  have h : y = ∑ i ∈ (e.repr y).support, e.repr y i • (e i - x (e i) • (1 : A)) := by
    have h0 : ∑ i ∈ (e.repr y).support, e.repr y i * x (e i) = 0 := by
      have := (RingHom.mem_ker).1 hy
      rw [← reprIdentity_9 e y, map_sum] at this
      simpa only [map_smul, smul_eq_mul] using this
    simp only [smul_sub, smul_smul, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, h0, zero_smul, sub_zero, reprIdentity_9]
  rw [h]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨?_, ?_⟩)
  · simp [RingHom.mem_ker]
  · exact (NeZeroEvenEvenActionData.valuationEqOne_4 i).intermediateFieldGt (NeZeroEvenEvenActionData.smul (hx i) h₁)

private theorem SubmoduleSpanCondition_39.mul (hm : ∀ i j, NeZeroEvenEvenActionData e K (e i * e j)) {I J : Ideal A}
    (hI : SubmoduleSpanCondition_39 e K I) (hJImpl : SubmoduleSpanCondition_39 e K J) : SubmoduleSpanCondition_39 e K (I * J) := fun y hy => by
  refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) fun _ _ => Submodule.add_mem _
  have h := Submodule.mul_mem_mul (hI a ha) (hJImpl b hb)
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨u, hu, v, hvImpl, rfl⟩
  exact ⟨Ideal.mul_mem_mul hu.1 hvImpl.1, hu.2.mul hm hvImpl.2⟩

private theorem SubmoduleSpanCondition_39.pow (hm : ∀ i j, NeZeroEvenEvenActionData e K (e i * e j)) {I : Ideal A}
    (hI : SubmoduleSpanCondition_39 e K I) (n : ℕ) : SubmoduleSpanCondition_39 e K (I ^ n) := by
  induction n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact linearCombinationReprFinsupp
  | succ n ih => rw [pow_succ]; exact ih.mul hm hI

theorem ringHomKer_9 (h₁ : NeZeroEvenEvenActionData e K 1) (hm : ∀ i j, NeZeroEvenEvenActionData e K (e i * e j))
    (x x' : A →ₐ[ℂ] ℂ) (hx : ∀ i, x (e i) ∈ K) (hx' : ∀ i, x' (e i) ∈ K) (m n : ℕ) :
    SubmoduleSpanCondition_39 e K (RingHom.ker x ^ m * RingHom.ker x' ^ n) :=
  ((ringHomKer_25 h₁ x hx).pow hm m).mul hm ((ringHomKer_25 h₁ x' hx').pow hm n)

def subalgebraInProof_23 (I : Ideal A) : Subalgebra ℂ A := (⊥ : Subalgebra ℂ (A ⧸ I)).comap (Ideal.Quotient.mkₐ ℂ I)

theorem subalgebraIffAlgebraMap_2 {I : Ideal A} {y : A} : y ∈ subalgebraInProof_23 I ↔ ∃ β : ℂ, y - algebraMap ℂ A β ∈ I := by
  rw [subalgebraInProof_23, Subalgebra.mem_comap, Algebra.mem_bot]
  refine exists_congr fun β => ?_
  rw [← Ideal.Quotient.eq, eq_comm]
  rfl

theorem submoduleEqSubalgebra (h₁ : NeZeroEvenEvenActionData e K 1) {I : Ideal A} (hI : SubmoduleSpanCondition_39 e K I) :
    Submodule.span ℂ {w | w ∈ subalgebraInProof_23 I ∧ NeZeroEvenEvenActionData e K w} = Subalgebra.toSubmodule (subalgebraInProof_23 I) := by
  refine le_antisymm (Submodule.span_le.2 fun w hw => hw.1) fun y hy => ?_
  obtain ⟨β, hβ⟩ := subalgebraIffAlgebraMap_2.1 hy
  rw [← sub_add_cancel y (algebraMap ℂ A β)]
  refine Submodule.add_mem _ (Submodule.span_mono (fun w hw => ?_) (hI _ hβ)) ?_
  · exact ⟨subalgebraIffAlgebraMap_2.2 ⟨0, by simpa using hw.1⟩, hw.2⟩
  · rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(subalgebraInProof_23 I).one_mem, h₁⟩)

theorem rankIdentity_4 {I : Ideal A} {δ : ℕ} (hI : Module.rank ℂ (A ⧸ I) = (δ + 1 : ℕ)) :
    Module.rank ℂ (A ⧸ Subalgebra.toSubmodule (subalgebraInProof_23 I)) = δ := by
  have : Nontrivial (A ⧸ I) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    rw [rank_subsingleton'] at hI
    exact absurd hI.symm (by exact_mod_cast δ.succ_ne_zero)
  let N : Submodule ℂ (A ⧸ I) := Subalgebra.toSubmodule ⊥
  let f : A →ₗ[ℂ] (A ⧸ I) ⧸ N := N.mkQ ∘ₗ (Ideal.Quotient.mkₐ ℂ I).toLinearMap
  have hf : Function.Surjective f := N.mkQ_surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ I)
  have hkerImpl : Subalgebra.toSubmodule (subalgebraInProof_23 I) = LinearMap.ker f := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    rfl
  have hN := N.rank_quotient_add_rank
  rw [hI, Subalgebra.rank_toSubmodule, Subalgebra.rank_bot, Nat.cast_add_one] at hN
  rw [hkerImpl, (f.quotKerEquivOfSurjective hf).rank_eq]
  exact Cardinal.add_one_inj.1 hN

end Arithmetic.MilnorWood.PointedCurveAlgebra
