import P.PureShimuraVarieties.HermitianSymmetricDomains.ExpIsCompact

set_option autoImplicit false
set_option pp.maxSteps 120
noncomputable section
namespace PureShimura.N.ContinuousSmulEventuallyMemNhdsIffTheory
open Filter Topology
variable {n : ℕ}

def cardIdentity_2 (z : MatrixMvPolynomialCondition n ℤ) : MatrixMvPolynomialCondition n ℝ := isAdicCompleteIdeal (zeroLocusGt z)
theorem toRMemSubmodule {U : CoeffConstantZeroCondition n} {x : MatrixMvPolynomialCondition n ℚ} (h : x ∈ U) : isAdicCompleteIdeal x ∈ submoduleInProof_2 U := Submodule.subset_span ⟨x, h, rfl⟩
theorem submoduleIff {U U' : CoeffConstantZeroCondition n} (h : U ≤ U') : submoduleInProof_2 U ≤ submoduleInProof_2 U' := Submodule.span_mono (Set.image_mono h)
theorem addIdentity_26 (x y : MatrixMvPolynomialCondition n ℚ) : isAdicCompleteIdeal (x + y) = isAdicCompleteIdeal x + isAdicCompleteIdeal y := funext fun _ => Rat.cast_add _ _
theorem mapZsmulCastSmulEqZsmulEq (t : ℚ) (x : MatrixMvPolynomialCondition n ℚ) : isAdicCompleteIdeal (t • x) = (t : ℝ) • isAdicCompleteIdeal x := funext fun _ => Rat.cast_mul _ _

theorem aevalIdentity_16 {U : CoeffConstantZeroCondition n} {x : MatrixMvPolynomialCondition n ℝ} (h : x ∈ submoduleInProof_2 U) {O : Set (MatrixMvPolynomialCondition n ℝ)} (o : O ∈ 𝓝 x) :
    ∃ z, zeroLocusGt z ∈ U ∧ ∃ s : ℝ, 0 < s ∧ s • cardIdentity_2 z ∈ O := by
  have : x ∈ closure (isAdicCompleteIdeal '' (U : Set (MatrixMvPolynomialCondition n ℚ))) := by
    clear o
    induction h using Submodule.span_induction with
    | mem x hx => exact subset_closure hx
    | zero => exact subset_closure ⟨0, zero_mem U, funext fun _ => Rat.cast_zero⟩
    | add x y _ _ a b =>
      refine map_mem_closure₂ continuous_add a b ?_
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      exact ⟨_, add_mem hp hq, addIdentity_26 p q⟩
    | smul t x _ a =>
      refine map_mem_closure₂ continuous_smul (Rat.denseRange_cast t) a ?_
      rintro _ ⟨p, rfl⟩ _ ⟨q, hq, rfl⟩
      exact ⟨_, U.smul_mem p hq, mapZsmulCastSmulEqZsmulEq p q⟩
  obtain ⟨_, a, q, hq, rfl⟩ := mem_closure_iff_nhds.1 this O o
  choose t ht using fun i => Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
  have d0 : 0 < ∏ i, (q i).den := Finset.prod_pos fun i _ => (q i).den_pos
  generalize ∏ i, (q i).den = d at ht d0
  have e : zeroLocusGt (fun i => (q i).num * t i) = (d : ℚ) • q := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, ht i, zeroLocusGt]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  refine ⟨_, e ▸ U.smul_mem _ hq, (d : ℝ)⁻¹, by positivity, ?_⟩
  rwa [cardIdentity_2, e, mapZsmulCastSmulEqZsmulEq, Rat.cast_natCast, inv_smul_smul₀ (by positivity)]

theorem aevalElim {W : Submodule ℝ (MatrixMvPolynomialCondition n ℝ)} {z u : MatrixMvPolynomialCondition n ℝ} {φ : MatrixMvPolynomialCondition n ℝ →ₗ[ℝ] ℝ} (h : ∀ w ∈ W, φ w = 0) (z0 : φ z ≠ 0)
    (hu : u ∈ W ⊔ Submodule.span ℝ {z}) (u0 : φ u = 0) : u ∈ W := by
  obtain ⟨w, hw, _, hz, rfl⟩ := Submodule.mem_sup.1 hu
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rw [map_add, h w hw, zero_add, map_smul, smul_eq_zero] at u0
  rwa [u0.resolve_right z0, zero_smul, add_zero]
theorem coeffEqZero_7 {W : Submodule ℝ (MatrixMvPolynomialCondition n ℝ)} {x : MatrixMvPolynomialCondition n ℝ} (h : x ∉ W) : ∃ φ : MatrixMvPolynomialCondition n ℝ →ₗ[ℝ] ℝ, φ x = 1 ∧ ∀ w ∈ W, φ w = 0 := by
  obtain ⟨φ, a, b⟩ := W.exists_le_ker_of_notMem h
  exact ⟨(φ x)⁻¹ • φ, inv_mul_cancel₀ a, fun w hw => mul_eq_zero_of_right _ (b hw)⟩
theorem isOpenMemTarget (S x : MatrixMvPolynomialCondition n ℝ) {O : Set (MatrixMvPolynomialCondition n ℝ)} (o : O ∈ 𝓝 S) : ∃ t : ℝ, 0 < t ∧ O ∈ 𝓝 (S + t • x) := by
  have c : Tendsto (fun t : ℝ => S + t • x) (𝓝[>] 0) (𝓝 S) :=
    ((show Continuous fun t : ℝ => S + t • x by fun_prop).tendsto' 0 S (by simp)).mono_left nhdsWithin_le_nhds
  exact (Eventually.and (f := 𝓝[>] 0) self_mem_nhdsWithin (c.eventually (eventually_mem_nhds_iff.2 o))).exists
theorem isOpenLtContinuousConstMem (φ : MatrixMvPolynomialCondition n ℝ →ₗ[ℝ] ℝ) {x : MatrixMvPolynomialCondition n ℝ} (h : 0 < φ x) : {y | 0 < φ y} ∈ 𝓝 x :=
  (isOpen_lt continuous_const φ.continuous_of_finiteDimensional).mem_nhds h

structure BsImpl {ι : Type} [Fintype ι] (W W' : Submodule ℝ (MatrixMvPolynomialCondition n ℝ)) (N : ι → MatrixMvPolynomialCondition n ℤ) (c : ι → MatrixMvPolynomialCondition n ℝ →ₗ[ℝ] ℝ) : Prop where
  one : ∀ j, c j (cardIdentity_2 (N j)) = 1
  zero : ∀ i j, i ≠ j → c j (cardIdentity_2 (N i)) = 0
  low : ∀ j, ∀ v ∈ W, c j v = 0
  rem : ∀ v ∈ W', v - ∑ j, c j v • cardIdentity_2 (N j) ∈ W
def degreeOfEqMinpoly {ι : Type} [Fintype ι] (N : ι → MatrixMvPolynomialCondition n ℤ) (c : ι → MatrixMvPolynomialCondition n ℝ →ₗ[ℝ] ℝ) : MatrixMvPolynomialCondition n ℝ →ₗ[ℝ] MatrixMvPolynomialCondition n ℝ :=
  LinearMap.id - ∑ j, (c j).smulRight (cardIdentity_2 (N j))
section
variable {ι κ : Type} [Fintype ι] [Fintype κ] {W W₁ W' : Submodule ℝ (MatrixMvPolynomialCondition n ℝ)} {N : ι → MatrixMvPolynomialCondition n ℤ} {c : ι → MatrixMvPolynomialCondition n ℝ →ₗ[ℝ] ℝ}
theorem elimIdentity_16 (v : MatrixMvPolynomialCondition n ℝ) : degreeOfEqMinpoly N c v = v - ∑ j, c j v • cardIdentity_2 (N j) := by simp [degreeOfEqMinpoly, LinearMap.sum_apply]
theorem BsImpl.aevalEqU (h : BsImpl W₁ W' N c) {v} (hvImpl : v ∈ W₁) : degreeOfEqMinpoly N c v = v := by simp [elimIdentity_16, h.low _ v hvImpl]
theorem BsImpl.algebraicIndependentAlgebraic {N₀ : κ → MatrixMvPolynomialCondition n ℤ} {c₀ : κ → MatrixMvPolynomialCondition n ℝ →ₗ[ℝ] ℝ} (h₀ : BsImpl W W₁ N₀ c₀) (h : BsImpl W₁ W' N c) (le : W ≤ W₁)
    (m : ∀ j, cardIdentity_2 (N₀ j) ∈ W₁) : BsImpl W W' (Sum.elim N₀ N) (Sum.elim (fun j => c₀ j ∘ₗ degreeOfEqMinpoly N c) c) where
  one := Sum.forall.2 ⟨fun j => (congrArg (c₀ j) (h.aevalEqU (m j))).trans (h₀.one j), h.one⟩
  zero := by
    rintro (i | i) (j | j) e
    · exact (congrArg (c₀ j) (h.aevalEqU (m i))).trans (h₀.zero i j fun x => e (congrArg _ x))
    · exact h.low j _ (m i)
    · refine (congrArg (c₀ j) ?_).trans (map_zero _)
      rw [Sum.elim_inr, elimIdentity_16, Finset.sum_eq_single i (fun j _ x => by rw [h.zero i j x.symm, zero_smul]) (by simp), h.one,
        one_smul, sub_self]
    · exact h.zero i j fun x => e (congrArg _ x)
  low := Sum.forall.2 ⟨fun j v hvImpl => (congrArg (c₀ j) (h.aevalEqU (le hvImpl))).trans (h₀.low j v hvImpl), fun j v hvImpl => h.low j v (le hvImpl)⟩
  rem v hvImpl := by
    have := h₀.rem _ (h.rem v hvImpl)
    rw [Fintype.sum_sum_type, add_comm, ← sub_sub]
    simpa only [Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply, elimIdentity_16] using this
theorem derivativeEqHahnSeries {z : MatrixMvPolynomialCondition n ℤ} {x : MatrixMvPolynomialCondition n ℝ} {φ : MatrixMvPolynomialCondition n ℝ →ₗ[ℝ] ℝ} (h : ∀ w ∈ W, φ w = 0) (z0 : φ (cardIdentity_2 z) ≠ 0) (x0 : φ x ≠ 0)
    (m : cardIdentity_2 z ∈ W') (le : W' ≤ W ⊔ Submodule.span ℝ {x}) : BsImpl W W' (fun _ : Unit => z) fun _ => (φ (cardIdentity_2 z))⁻¹ • φ where
  one _ := inv_mul_cancel₀ z0
  zero _ _ e := absurd rfl e
  low _ v hvImpl := mul_eq_zero_of_right _ (h v hvImpl)
  rem v hvImpl := aevalElim h x0 (le (sub_mem hvImpl (sum_mem fun _ _ => W'.smul_mem _ m))) (by
    rw [Fintype.sum_unique, map_sub, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_right_comm,
      inv_mul_cancel₀ z0, one_mul, sub_self])
end

theorem polynomialIdentity_2 (V' : CoeffConstantZeroCondition n) (V : CoeffConstantZeroCondition n) : V ≤ V' → ∀ S ∈ submoduleInProof_2 V', S ∉ submoduleInProof_2 V → ∀ O ∈ 𝓝 S, ∃ (ι : Type) (_ : Fintype ι)
    (N : ι → MatrixMvPolynomialCondition n ℤ) (c : _), BsImpl (submoduleInProof_2 V) (submoduleInProof_2 V') N c ∧ ∀ j, zeroLocusGt (N j) ∈ V' ∧ (∃ s : ℝ, 0 < s ∧ s • cardIdentity_2 (N j) ∈ O) ∧ 0 < c j S := by
  induction V using WellFoundedGT.induction with | ind V ih => ?_
  intro le S s1 s2 O o
  have sg : ∀ (φ : MatrixMvPolynomialCondition n ℝ →ₗ[ℝ] ℝ) {s : ℝ} {y}, 0 < s → 0 < φ (s • y) → 0 < φ y := fun φ s y a b =>
    (mul_pos_iff_of_pos_left a).1 (b.trans_eq (map_smul φ s y))
  by_cases h : submoduleInProof_2 V' ≤ submoduleInProof_2 V ⊔ Submodule.span ℝ {S}
  · obtain ⟨φ, a, b⟩ := coeffEqZero_7 s2
    obtain ⟨z, z1Impl, s, s0, z2Impl, powMemAddSubmonoid⟩ := aevalIdentity_16 s1 (inter_mem o (isOpenLtContinuousConstMem φ (a ▸ one_pos)))
    have := sg φ s0 powMemAddSubmonoid
    exact ⟨Unit, _, _, _, derivativeEqHahnSeries b this.ne' (a ▸ one_ne_zero) (toRMemSubmodule z1Impl) h, fun _ =>
      ⟨z1Impl, ⟨s, s0, z2Impl⟩, mul_pos (inv_pos.2 this) (a ▸ one_pos)⟩⟩
  obtain ⟨x, x1, x2Impl⟩ := SetLike.not_le_iff_exists.1 h
  obtain ⟨φ, a, b⟩ := coeffEqZero_7 x2Impl
  have b1Impl : ∀ w ∈ submoduleInProof_2 V, φ w = 0 := fun w hw => b w (Submodule.mem_sup_left hw)
  have b2Impl : φ S = 0 := b S (Submodule.mem_sup_right (Submodule.mem_span_singleton_self S))
  obtain ⟨t, t0, addBoundMinpolyIdentity⟩ := isOpenMemTarget S x o
  obtain ⟨z, z1Impl, s, s0, z2Impl, powMemAddSubmonoid⟩ := aevalIdentity_16 (add_mem s1 (Submodule.smul_mem _ t x1)) (inter_mem addBoundMinpolyIdentity (isOpenLtContinuousConstMem φ (by
    rwa [map_add, b2Impl, map_smul, a, zero_add, smul_eq_mul, mul_one])))
  have p := sg φ s0 powMemAddSubmonoid
  obtain ⟨ε, ε0, hCardIdentity_191⟩ := isOpenMemTarget S (-cardIdentity_2 z) o
  have m0 : zeroLocusGt z ∈ V ⊔ Submodule.span ℚ {zeroLocusGt z} := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have m : cardIdentity_2 z ∈ submoduleInProof_2 (V ⊔ Submodule.span ℚ {zeroLocusGt z}) := toRMemSubmodule m0
  have up : submoduleInProof_2 (V ⊔ Submodule.span ℚ {zeroLocusGt z}) ≤ submoduleInProof_2 V ⊔ Submodule.span ℝ {cardIdentity_2 z} := Submodule.span_le.2 (by
    rintro _ ⟨_, hy, rfl⟩
    obtain ⟨w, hw, _, hz, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [addIdentity_26, mapZsmulCastSmulEqZsmulEq]
    exact Submodule.add_mem_sup (toRMemSubmodule hw) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  have s3Impl : S ∉ submoduleInProof_2 (V ⊔ Submodule.span ℚ {zeroLocusGt z}) := fun y => s2 (aevalElim b1Impl p.ne' (up y) b2Impl)
  obtain ⟨ι, _, N, c, B, hN⟩ := ih _ (lt_of_le_of_ne le_sup_left fun e => p.ne' (b1Impl _ (toRMemSubmodule (e.ge m0))))
    (sup_le le ((Submodule.span_singleton_le_iff_mem _ _).2 z1Impl)) (S + ε • -cardIdentity_2 z)
    (add_mem s1 (Submodule.smul_mem _ ε (neg_mem (toRMemSubmodule z1Impl))))
    (fun y => s3Impl ((Submodule.add_mem_iff_left _ (Submodule.smul_mem _ ε (neg_mem m))).1 y)) _ (inter_mem hCardIdentity_191 (isOpenLtContinuousConstMem (-φ) (by
      rw [map_add, map_smul, map_neg, LinearMap.neg_apply, LinearMap.neg_apply, b2Impl, neg_zero, zero_add, neg_neg]
      exact mul_pos ε0 p)))
  have cS : ∀ j, 0 < c j S := fun j => by
    have := (hN j).2.2
    rwa [map_add, B.low j _ (Submodule.smul_mem _ ε (neg_mem m)), add_zero] at this
  refine ⟨_, _, _, _, (derivativeEqHahnSeries b1Impl p.ne' p.ne' m up).algebraicIndependentAlgebraic B (submoduleIff le_sup_left) fun _ => m, Sum.forall.2
    ⟨fun _ => ⟨z1Impl, ⟨s, s0, z2Impl⟩, mul_pos (inv_pos.2 p) ?_⟩, fun j => ⟨(hN j).1, (hN j).2.1.imp fun _ y => ⟨y.1, y.2.1⟩, cS j⟩⟩⟩
  rw [elimIdentity_16, map_sub, b2Impl, zero_sub, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_pos (fun j _ => ?_) (Finset.nonempty_iff_ne_empty.2 fun e => s3Impl ?_)
  · obtain ⟨s, s0, -, y⟩ := (hN j).2.1
    rw [map_smul, ← smul_neg]
    exact mul_pos (cS j) (sg (-φ) s0 y)
  · simpa [e] using B.rem S s1

theorem coneImpl : BasisAevalIdentityCondition := by
  intro n r V S O finsuppAntidiagIffDegree v0 h
  suffices H : ∃ (ι : Type) (_ : Fintype ι) (N : ι → MatrixMvPolynomialCondition n ℤ) (k : ι → ℕ) (c : _), BsImpl ⊥ (submoduleInProof_2 (V r)) N c ∧
      ∀ j, k j < r ∧ zeroLocusGt (N j) ∈ V (k j + 1) ∧ (∃ s : ℝ, 0 < s ∧ s • cardIdentity_2 (N j) ∈ O (k j)) ∧ 0 < c j (S (k j)) ∧
        ∀ v ∈ submoduleInProof_2 (V (k j)), c j v = 0 by
    obtain ⟨ι, _, N, k, c, B, H⟩ := H
    have e := (Fintype.equivFin ι).symm
    refine ⟨_, N ∘ e, k ∘ e, c ∘ e, (Fintype.linearIndependent_iff.2 fun a z j => ?_).comp _ e.injective, fun j => H (e j),
      fun v hvImpl => (sub_eq_zero.1 (B.rem v hvImpl)).trans (e.sum_comp fun j => c j v • cardIdentity_2 (N j)).symm⟩
    have : ∑ i, (a i : ℝ) • cardIdentity_2 (N i) = 0 := funext fun l => by
      have := congrFun z l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, cardIdentity_2, isAdicCompleteIdeal, zeroLocusGt, Rat.cast_intCast] at this ⊢
      exact_mod_cast this
    have := congrArg (c j) this
    rw [map_sum, Finset.sum_eq_single j (fun i _ x => by rw [map_smul, B.zero i j x, smul_zero]) (by simp), map_smul, B.one,
      map_zero, smul_eq_mul, mul_one] at this
    exact_mod_cast this
  induction r with
  | zero =>
    refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim, ⟨(·.elim), (·.elim), (·.elim), fun v hvImpl => ?_⟩, (·.elim)⟩
    rw [Fintype.sum_empty, sub_zero]
    refine Submodule.span_le.2 ?_ hvImpl
    rintro _ ⟨x, hx, rfl⟩
    rw [v0] at hx
    obtain rfl : x = 0 := hx
    exact funext fun _ => Rat.cast_zero
  | succ r ih =>
    obtain ⟨ι, _, N, k, c, B, H⟩ := ih fun i hi => h i (by omega)
    obtain ⟨a1, a2, a3⟩ := h r r.lt_succ_self
    obtain ⟨ι', _, N', c', B', H'⟩ := polynomialIdentity_2 _ _ (finsuppAntidiagIffDegree r.le_succ) _ a1 a2 _ a3
    refine ⟨_, _, _, Sum.elim k fun _ => r, _, B.algebraicIndependentAlgebraic B' bot_le fun j => toRMemSubmodule (finsuppAntidiagIffDegree (H j).1 (H j).2.1), Sum.forall.2
      ⟨fun j => ?_, fun j => ⟨r.lt_succ_self, (H' j).1, (H' j).2.1, (H' j).2.2, B'.low j⟩⟩⟩
    obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow⟩ := H j
    exact ⟨b1Impl.trans r.lt_succ_self, b2Impl, b3Impl, b4Impl.trans_eq (congrArg (c j) (B'.aevalEqU (submoduleIff (finsuppAntidiagIffDegree b1Impl) (h _ (by omega)).1))).symm,
      fun v hvImpl => (congrArg (c j) (B'.aevalEqU (submoduleIff (finsuppAntidiagIffDegree b1Impl.le) hvImpl))).trans (pointSubmoduleLePow v hvImpl)⟩

end PureShimura.N.ContinuousSmulEventuallyMemNhdsIffTheory
