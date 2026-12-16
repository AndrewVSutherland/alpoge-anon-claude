import P.ArithmeticHyperbolicity.BranchedCovers.Algebraic

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting

namespace Arithmetic.MilnorWood.CoversAndRothBounds

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma xMemAsIdeal_2 {A : Subalgebra k K} {q : PrimeSpectrum A} {x : K} (hx : x ∈ A) :
    x ∈ asIdealInProof A q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hx⟩

private lemma mulMemAsIdeal {A : Subalgebra k K} {q : PrimeSpectrum A} {x x' : K}
    (hx : x ∈ asIdealInProof A q) (hx' : x' ∈ asIdealInProof A q) : x * x' ∈ asIdealInProof A q := by
  obtain ⟨s, hs, h⟩ := hx
  obtain ⟨s', hs', h'⟩ := hx'
  refine ⟨s * s', fun hm => (q.isPrime.mem_or_mem hm).elim hs hs', ?_⟩
  have e : ((s * s' : A) : K) * (x * x') = ((s : K) * x) * ((s' : K) * x') := by push_cast; ring
  rw [e]
  exact A.mul_mem h h'

private lemma powMemAsIdeal {A : Subalgebra k K} {q : PrimeSpectrum A} {x : K}
    (hx : x ∈ asIdealInProof A q) (m : ℕ) : x ^ m ∈ asIdealInProof A q := by
  induction m with
  | zero => simpa using xMemAsIdeal_2 (q := q) A.one_mem
  | succ m ih => rw [pow_succ]; exact mulMemAsIdeal ih hx

private lemma completionIdentityEqUniv {R : Type} [CommRing R] {m : ℕ} (c : R) (y : Fin m → R) :
    completionIdentity (fun i => c * y i) = c ^ (∑ i : Fin m, ∑ _j ∈ Finset.univ.erase i, 1) * completionIdentity y := by
  simp only [completionIdentity, ← mul_sub, Finset.prod_mul_distrib, Finset.prod_const, ← Finset.card_eq_sum_ones,
    Finset.prod_pow_eq_pow_sum]

private def finCongrSubAddCancel (m d : ℕ) : Fin ((m + 1) * (d + 1) - 1 + 1) ≃ Fin (m + 1) × Fin (d + 1) :=
  (finCongr (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity)))).trans finProdFinEquiv.symm

private lemma equivEqSymmApplyEq (m d : ℕ) : finCongrSubAddCancel m d 0 = (0, 0) :=
  (Equiv.eq_symm_apply _).mp (Fin.ext (by simp [finCongrSubAddCancel, finProdFinEquiv]))

private def modelInProof_45 (W : Model k K) {d : ℕ} (y : Fin (d + 2) → K) (hy : Function.Injective y)
    (h0 : y 0 = 0) (h1 : y 1 = 1) : Model k K where
  M := (W.M + 1) * (d + 1) - 1
  x j := W.x (finCongrSubAddCancel W.M d j).1 * y (finCongrSubAddCancel W.M d j).2.succ
  x_zero := by simp [equivEqSymmApplyEq, W.x_zero, h1]
  x_ne j := mul_ne_zero (W.x_ne _) fun h => Fin.succ_ne_zero _ (hy (h.trans h0.symm))
  adjoin_x := by
    rw [eq_top_iff, ← W.adjoin_x, IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    apply IntermediateField.subset_adjoin
    exact ⟨(finCongrSubAddCancel W.M d).symm (a, 0), by simp [h1]⟩

private def mvPolynomialInProof_350 (m d : ℕ) (a : Fin (m + 1)) (i : Fin (d + 2)) :
    MvPolynomial (Fin ((m + 1) * (d + 1) - 1 + 1)) k :=
  Fin.cases 0 (fun i' => X ((finCongrSubAddCancel m d).symm (a, i'))) i

private lemma mvPolynomialInProof_851 (m d : ℕ) (a : Fin (m + 1)) (i : Fin (d + 2)) :
    (mvPolynomialInProof_350 (k := k) m d a i).IsHomogeneous 1 := by
  cases i using Fin.cases with
  | zero => exact isHomogeneous_zero _ _ _
  | succ i => exact isHomogeneous_X _ _

theorem logCondition_8 : LogCondition_33 := by
  intro differentiableOnEqExp k K _ _ _ _ n d y ⟨W⟩ htrImpl hy h0 h1
  let Y₀ := modelInProof_45 W y hy h0 h1
  let D : ℕ := ∑ i : Fin (d + 2), ∑ _j ∈ Finset.univ.erase i, 1
  let g : Fin (W.M + 1) → MvPolynomial (Fin (Y₀.M + 1)) k := fun a => completionIdentity (mvPolynomialInProof_350 W.M d a)
  have hx : ∀ a i, Y₀.x ((finCongrSubAddCancel W.M d).symm (a, i)) = W.x a * y i.succ := fun a i => by
    simp [Y₀, modelInProof_45]
  have hvImpl : ∀ a i, aeval Y₀.x (mvPolynomialInProof_350 W.M d a i) = W.x a * y i := fun a i => by
    cases i using Fin.cases with
    | zero => simp only [mvPolynomialInProof_350, Fin.cases_zero, h0, mul_zero]; exact map_zero _
    | succ i => simp only [mvPolynomialInProof_350, Fin.cases_succ]; exact (aeval_X (R := k) Y₀.x _).trans (hx a i)
  have hvalImpl : ∀ a, aeval Y₀.x (g a) = W.x a ^ D * completionIdentity y := fun a => by
    rw [← completionIdentityEqUniv]
    simp only [g, completionIdentity, map_prod]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    rw [← hvImpl a i, ← hvImpl a j]
    exact map_sub _ _ _
  have hMatrixBound : completionIdentity y ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr
    fun j hj => sub_ne_zero.mpr (hy.ne (Finset.ne_of_mem_erase hj).symm)
  have hhom : ∀ a, (g a).IsHomogeneous D := fun a =>
    IsHomogeneous.prod _ _ _ fun i _ => IsHomogeneous.prod _ _ _ fun j _ =>
      (mvPolynomialInProof_851 _ _ _ _).sub (mvPolynomialInProof_851 _ _ _ _)
  obtain ⟨Y, hY⟩ := differentiableOnEqExp k K Y₀ n (W.M + 1) D g htrImpl hhom
    ⟨0, by rw [hvalImpl]; exact mul_ne_zero (pow_ne_zero _ (W.x_ne _)) hMatrixBound⟩
  refine ⟨Y, fun b => ⟨(hY b).1.formallySmooth, fun q hq => ?_⟩⟩
  obtain ⟨b₀, hle, hb⟩ := (hY b).2
  obtain ⟨z, e, c, hz, hspanImpl, -, hupImpl, hdownImpl⟩ := hb q hq
  set p := finCongrSubAddCancel W.M d b₀
  have hxb : Y₀.x b₀ = W.x p.1 * y p.2.succ := by
    rw [← hx]; exact congrArg Y₀.x ((finCongrSubAddCancel W.M d).symm_apply_apply b₀).symm
  have uniformPoints_2 : y p.2.succ ≠ 0 := fun h => Fin.succ_ne_zero _ (hy (h.trans h0.symm))
  have hsub : ∀ j, Y₀.x j / Y₀.x b₀ ∈ asIdealInProof (Y.chartImpl b) q := fun j =>
    xMemAsIdeal_2 (hle (Algebra.subset_adjoin ⟨j, rfl⟩))
  have infinitePlaceInProof_41 : ∀ j, y j / y p.2.succ ∈ asIdealInProof (Y.chartImpl b) q := fun j => by
    cases j using Fin.cases with
    | zero => rw [h0, zero_div]; exact xMemAsIdeal_2 (Subalgebra.zero_mem _)
    | succ j =>
      have := hsub ((finCongrSubAddCancel W.M d).symm (p.1, j))
      rwa [hx, hxb, mul_div_mul_left _ _ (W.x_ne _)] at this
  have hw : ∀ a, W.x a / W.x p.1 ∈ asIdealInProof (Y.chartImpl b) q := fun a => by
    have := hsub ((finCongrSubAddCancel W.M d).symm (a, p.2))
    rwa [hx, hxb, mul_div_mul_right _ _ uniformPoints_2] at this
  have evalEqNatDegree : completionIdentity (fun j => y j / y p.2.succ) = (y p.2.succ)⁻¹ ^ D * completionIdentity y := by
    rw [← completionIdentityEqUniv]; simp [div_eq_inv_mul]
  have hMatrixBound_10 : completionIdentity (fun j => y j / y p.2.succ) ≠ 0 := by
    rw [evalEqNatDegree]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero uniformPoints_2)) hMatrixBound
  have hG : ∀ a, aeval Y₀.x (g a) / Y₀.x b₀ ^ D = (W.x a / W.x p.1) ^ D * completionIdentity (fun j => y j / y p.2.succ) :=
    fun a => by
      rw [hvalImpl, hxb, evalEqNatDegree, div_pow, inv_pow, mul_pow]
      field_simp [W.x_ne a, W.x_ne p.1, uniformPoints_2]
  refine ⟨z, e, fun i => ⟨(hz i).1, (hz i).2.1⟩, hspanImpl, fun i => (hz i).2.2, p.2.succ, uniformPoints_2, infinitePlaceInProof_41, ?_, ?_⟩
  · have := hdownImpl p.1
    rwa [hG, div_self (W.x_ne _), one_pow, one_mul] at this
  · have := mulMemAsIdeal hupImpl (powMemAsIdeal (hw c) D)
    rw [hG] at this
    convert this using 1
    field_simp [W.x_ne c, W.x_ne p.1, hMatrixBound_10]

end Arithmetic.MilnorWood.CoversAndRothBounds
