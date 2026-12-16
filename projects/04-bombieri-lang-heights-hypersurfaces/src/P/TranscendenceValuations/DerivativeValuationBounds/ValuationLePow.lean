import P.TranscendenceValuations.CurvePlaces.Hprod
set_option autoImplicit false
noncomputable section
namespace UniformPoints.UnionSingletonRestrictScalarsTopTheory.Y
open IntermediateField Set Module UniformPoints.TopEtaTheory.W UniformPoints.UnionSingletonRestrictScalarsTopTheory.V
open Fintype (card)
variable {k K ι τ : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype τ] {z : ι → K} {b φ : K} {c c' s : ℕ}

theorem mvPolynomialNeAeval {x : τ → K} (h : ∀ i, ∃ φ ≠ (0 : K), H k z c φ ∧ H k z c (φ * x i)) : ∃ φ ≠ (0 : K), H k z (card τ * c) φ ∧ ∀ i, H k z (card τ * c) (φ * x i) := by
  classical
  choose g g0Impl g1 g2 using h
  have smImpl : ∑ _i : τ, c ≤ card τ * c := by rw [Finset.sum_const, smul_eq_mul]; rfl
  refine ⟨∏ i, g i, Finset.prod_ne_zero_iff.2 fun i _ => g0Impl i, (hprodImpl _ fun i _ => g1 i).mono smImpl, fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
  exact ((hprodImpl _ fun i _ => g1 i).mul (g2 i)).mono ((Finset.sum_erase_add _ (fun _ => c) (Finset.mem_univ i)).trans_le smImpl)
theorem prodMulDistribHprod (n : card τ ≤ s) {w : τ → K} (h : H k z c φ) (hw : ∀ o, H k z c (φ * w o)) {e : ℕ} (x : τ → Fin (e + 1)) :
    H k z (s * c * e) ((∏ _o : τ, φ ^ e) * ∏ o, w o ^ (x o : ℕ)) := by
  rw [← Finset.prod_mul_distrib]
  refine (hprodImpl _ (d := fun _ => c * e) fun o _ => ?_).mono (by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc]; exact Nat.mul_le_mul_right _ n)
  have := (hpowImpl h (e - x o)).mul (hpowImpl (hw o) (x o))
  rwa [← mul_add, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (x o).2)] at this
theorem totalDegreeEqZero_2 [CharZero k] (uniformPoints_15 : UniformPoints.AlgebraicIndependentAdjoinCondition) (hz : IsTranscendenceBasis k z) [FiniteDimensional (adjoin k (range z)) K] (hs : finrank (adjoin k (range z)) K ≤ s)
    (top : adjoin (adjoin k (range z)) {b} = ⊤) (hb : H k z c' b) (n : card ι ≤ s) {ι' : Type} [Finite ι'] {x : ι' → K} (matrixAddBoundGt : adjoin k (range x) = ⊤) {l : τ → K}
    (nlImpl : card τ ≤ s + 1) (dep : ¬ AlgebraicIndependent k l) (toOverBaseChange : φ ≠ 0) (h : H k z c φ) (hl : ∀ o, H k z c (φ * l o)) (hx : ∀ o, H k z c (φ * x o)) :
    ∃ P ≠ (0 : MvPolynomial τ k), P.totalDegree ≤ (s + 1) * (s * ((s + 1) * c + (s + 1) * c + c' * s + 1) ^ s) ∧ MvPolynomial.aeval l P = 0 := by
  classical
  by_contra! q
  obtain ⟨B, hB⟩ : ∃ B, B = (s + 1) * c + (s + 1) * c + c' * s + 1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = s * B ^ s := ⟨_, rfl⟩
  rw [← hB, ← he] at q
  obtain ⟨R, m, r, y, lR, yx, isIntegralZMod, e1, e2⟩ := ValueGroupValuationLeOneIffTheory.W.linearIndependentMemSubmodule x matrixAddBoundGt (hz.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fintype ι)) (l ∘ (Fintype.equivFin τ).symm)
    (mt (algebraicIndependent_equiv _).1 dep)
  have lR : ∀ i, l i ∈ R := fun i => by simpa using lR (Fintype.equivFin τ i)
  have i1Impl : LinearIndependent k fun α : τ → Fin (e + 1) => (⟨∏ i, l i ^ (α i : ℕ), prod_mem fun i _ => pow_mem (lR i) _⟩ : R) := LinearIndependent.of_comp R.val.toLinearMap
    (ValueGroupValuationLeOneIffTheory.W.box l e fun A d v => by_contra fun A0Impl => q A A0Impl (d.trans (Nat.mul_le_mul_right e nlImpl)) v)
  have p0 : ∀ (σ : Type) [Fintype σ], ∏ _o : σ, φ ^ e ≠ 0 := fun _ _ => Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ toOverBaseChange
  have li := (linearIndependent_smul i1Impl (ValueGroupValuationLeOneIffTheory.W.box y e fun A _ v => isIntegralZMod (v.trans (map_zero _).symm))).map'
    (LinearMap.mulLeft k ((∏ _o : τ, φ ^ e) * ∏ _o : Fin m, φ ^ e)) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ (mul_ne_zero (p0 _) (p0 _))))
  have := cardBound_135 uniformPoints_15 hz.1 hs top hb li (c := (s + 1) * c * e + (s + 1) * c * e) fun x => by
    have := (prodMulDistribHprod nlImpl h hl x.1).mul (prodMulDistribHprod (w := y) (s := s + 1) (by rw [Fintype.card_fin]; omega) h (fun o => by obtain ⟨i, e⟩ := yx o; exact e ▸ hx i) x.2)
    rwa [mul_mul_mul_comm] at this
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add] at this
  have := (Nat.pow_le_pow_right e.succ_pos (show card ι + 1 ≤ card τ + m by omega)).trans this
  have b1Impl : 1 ≤ B := by omega
  have := this.trans (Nat.mul_le_mul_left s (Nat.pow_le_pow_left (show _ ≤ B * (e + 1) by
    rw [hB]; generalize (s + 1) * c = x; generalize c' * s = y; nlinarith [Nat.zero_le (y * e), Nat.zero_le x]) _))
  rw [mul_pow, ← mul_assoc, pow_succ'] at this
  have := (Nat.le_of_mul_le_mul_right this (pow_pos e.succ_pos _)).trans (Nat.mul_le_mul_left s (Nat.pow_le_pow_right b1Impl n))
  omega
theorem rangeEqTop [CharZero k] {Ω μ ν : Type} [Field Ω] [Algebra k Ω] [Algebra Ω K] [IsScalarTower k Ω K] [Finite μ] [Finite ν] {t : τ → Ω} (ht : IsTranscendenceBasis k t)
    {e : μ → Ω} (mapMulMulNeZeroEq : adjoin k (range e) = ⊤) {g : ν → K} (tg : adjoin Ω (range g) = ⊤) : ∃ (d : ℕ) (u : Fin d → K) (θ : K), (∀ i, u i ∈ range g) ∧ IsTranscendenceBasis Ω u ∧
      θ ∈ Submodule.span k (range (Sum.elim (algebraMap Ω K ∘ e) g)) ∧ adjoin k (range fun o : Option (τ ⊕ Fin d) => o.elim θ (Sum.elim (algebraMap Ω K ∘ t) u)) = ⊤ := by
  have a0 : Algebra.IsAlgebraic (Algebra.adjoin Ω (range g)) K := ⟨fun a => isAlgebraic_adjoin_iff.1 (isAlgebraic_algebraMap (⟨a, tg.ge trivial⟩ : adjoin Ω (range g)))⟩
  obtain ⟨d, u, inlInrSubmodule, hu⟩ : ∃ (m : ℕ) (y : Fin m → K), (∀ i, y i ∈ range g) ∧ IsTranscendenceBasis Ω y := by
    obtain ⟨Y, yx, hY⟩ := exists_isTranscendenceBasis_subset (R := Ω) (range g)
    have := ((finite_range g).subset yx).fintype
    exact ⟨_, _, fun i => yx (Subtype.property _), hY.comp_equiv (Fintype.equivFin Y).symm⟩
  have := (UniformBounds.isTranscendenceBasisElim ht hu).isAlgebraic_field
  have tt : adjoin k (range (Sum.elim (algebraMap Ω K ∘ e) g)) = ⊤ := top_unique fun x _ => by
    have : x ∈ adjoin Ω (range g) := tg.ge trivial
    induction this using adjoin_induction with
    | mem x m => obtain ⟨i, rfl⟩ := m; exact subset_adjoin _ _ ⟨.inr i, rfl⟩
    | algebraMap r => exact (adjoin_le_iff (T := (adjoin k (range (Sum.elim (algebraMap Ω K ∘ e) g))).comap (IsScalarTower.toAlgHom k Ω K))).2 (by
        rintro _ ⟨i, rfl⟩; exact subset_adjoin k (range (Sum.elim (algebraMap Ω K ∘ e) g)) ⟨.inl i, rfl⟩) (mapMulMulNeZeroEq.ge trivial)
    | add x y _ _ p q => exact add_mem (p trivial) (q trivial)
    | inv x _ p => exact inv_mem (p trivial)
    | mul x y _ _ p q => exact mul_mem (p trivial) (q trivial)
  obtain ⟨t1, _⟩ := adjoinEqFiniteDimensional (adjoin k (range (Sum.elim (algebraMap Ω K ∘ t) u))) (finite_range _) tt
  obtain ⟨θ, m, t2⟩ := adjoinMembership_2 _ t1
  refine ⟨d, u, θ, inlInrSubmodule, hu, m, ?_⟩
  have t3Impl : adjoin k (insert θ (range (Sum.elim (algebraMap Ω K ∘ t) u))) = ⊤ := by rw [← union_singleton, ← adjoin_adjoin_left, t2, restrictScalars_top]
  rw [Option.range_eq]
  exact t3Impl
theorem valuationLePow {s c : ℕ} (hc : c = (s + s * s + (s + 1)) * (s * s + s + 1)) :
    s + (s + 1) * (s * ((s + 1) * c + (s + 1) * c + (s * s + s) * s + 1) ^ s) ≤ W.ackIterateSuccApply 7 (100 ^ 2) s := by
  have h : W.Bd 7 5 s ((s + 1) * c) := hc ▸ .mul (.succImpl .subInProof_2) (.mul (.add (.add .subInProof_2 (.mul .subInProof_2 .subInProof_2)) (.succImpl .subInProof_2)) (.succImpl (.add (.mul .subInProof_2 .subInProof_2) .subInProof_2)))
  exact W.Bd.mono (j := 12) (.add .subInProof_2 (.mul (.succImpl .subInProof_2) (.mul .subInProof_2 (.pow (.succImpl (.add (.add h h) (.mul (.add (.mul .subInProof_2 .subInProof_2) .subInProof_2) .subInProof_2))) .subInProof_2))))
end UniformPoints.UnionSingletonRestrictScalarsTopTheory.Y
