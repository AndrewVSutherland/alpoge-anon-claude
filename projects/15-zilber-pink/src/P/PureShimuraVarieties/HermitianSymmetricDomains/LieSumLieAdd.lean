import P.PureShimuraVarieties.HermitianSymmetricDomains.Submodule2

set_option autoImplicit false

noncomputable section
namespace PureShimura.N.A
open Module Submodule
variable {G : Type} [LieRing G] [LieAlgebra ℝ G]
variable [FiniteDimensional ℝ G] {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {θ : G →ₗ[ℝ] G} {y : G} {p : ∀ r, (Fin r → G) → Prop} {r : ℕ}
  {e : Fin r → G} {W : ℤ → Submodule ℝ G}

omit [FiniteDimensional ℝ G] in
theorem AddSubgroupIsOpenDifferentiableOn.mapSmulLieEq (C : AddSubgroupIsOpenDifferentiableOn κ θ) (i : Fin r) : θ (prodMemF e (θ ∘ e) i) = -prodMemF e (θ ∘ e) i := by
  rw [prodMemF, map_smul, C.lie, Function.comp_apply, C.sq, ← lie_skew, smul_neg]

theorem Or.finrankIdentity (C : AddSubgroupIsOpenDifferentiableOn κ θ) (O : Or θ y e) (wt : ∀ (m : Fin r → ℝ) (x : G), x ≠ 0 →
    (∀ i, ⁅prodMemF e (θ ∘ e) i, x⁆ = m i • x) → ∑ i, |m i| ≤ 2 ∧ ∀ i, ∃ k : ℤ, m i = k) : frameInProof e (θ ∘ e) :=
  ⟨O.eeImpl, fun i j => (C.lie _ _).symm.trans (by rw [O.eeImpl, map_zero]), O.efImpl, O.he,
    fun i => C.lieNegLieEq (C.mapSmulLieEq i) (O.he i), fun i => C.singleEqDiagonal (C.mapSmulLieEq i), wt⟩

omit [FiniteDimensional ℝ G] in
theorem Or.frameIdentity_4 (O : Or θ y e) (s : Finset (Fin r)) (j : Fin r) :
    ⁅frameInProof.submoduleSubmodule e (θ ∘ e) s, e j⁆ = (if j ∈ s then (2 : ℝ) else 0) • e j := by
  simpa using frameInProof.submoduleSubmoduleEqSum (fun i => O.valueNeZero_32 i j) s

theorem Or.triImpl (P : SubfieldIntermediateFieldCondition κ θ y p) (O : Or θ y e) (F : frameInProof e (θ ∘ e)) (s : Finset (Fin r)) :
    ConstVarSaturationData θ y (∑ i ∈ s, e i) (frameInProof.submoduleSubmodule e (θ ∘ e) s) := by
  have n : θ (frameInProof.submoduleSubmodule e (θ ∘ e) s) = -frameInProof.submoduleSubmodule e (θ ∘ e) s := by simp [frameInProof.submoduleSubmodule, P.mapSmulLieEq]
  refine ⟨by simpa [-map_sum, frameInProof.submoduleSubmodule] using (O.mvPolynomialGtBit s 1 1).symm, ?_, ?_, fun c x h k => F.factorialBound h k⟩
  · rw [lie_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j h => by rw [O.frameIdentity_4, if_pos h]
  · have : y - (∑ i ∈ s, e i + θ (∑ i ∈ s, e i)) = y - ∑ j, (e j + θ (e j)) + ∑ j ∈ sᶜ, (e j + θ (e j)) := by
      rw [← Finset.sum_add_sum_compl s, map_sum, Finset.sum_add_distrib (s := s)]
      abel
    rw [this, lie_add, frameInProof.submoduleSubmoduleEqSum (m := 0) (by simpa [-lie_sub] using O.canonicalHeights_2 P), lie_sum, Finset.sum_eq_zero (s := sᶜ)
      fun j h => by rw [lie_add, P.lieNegLieEq n (O.frameIdentity_4 s j), O.frameIdentity_4, if_neg (Finset.mem_compl.1 h)]; simp]
    simp

theorem ConstVarSaturationData.expIdentity {E w : G} (P : SubfieldIntermediateFieldCondition κ θ y p) (T : ConstVarSaturationData θ y E w) {a b c : G} (ha : a ∈ ev w 2) (hb : b ∈ ev w 2)
    (hc : c ∈ ev w 2) (x : G) : ⁅a, ⁅b, ⁅c, x⁆⁆⁆ = 0 :=
  evalNeZero_8 (S := ⊤) (P := LinearMap.ker (ad a * ad b * ad c)) (P.singleEqDiagonal (T.existsCharZeroIsAlgClosed P)) (fun _ _ => trivial) (fun m x _ n h =>
    T.factorialBound _ _ (lt_abs.2 (.inl (by linarith [(abs_le.1 (le_of_not_gt fun k => n (T.factorialBound m x k h))).1])))
      (addIdentity_108 (jMemSubmoduleMatrix.1 ha) (addIdentity_108 (jMemSubmoduleMatrix.1 hb) (addIdentity_108 (jMemSubmoduleMatrix.1 hc) h)))) mem_top

theorem frameInProof.maximalIdealIdentity_2 {f : Fin r → G} (F : frameInProof e f) (s : Finset (Fin r)) {P : Submodule ℝ G}
    (h : ∀ (c : ℝ) (x : G), c * (c ^ 2 - 4) * (c ^ 2 - 1) = 0 → ⁅frameInProof.submoduleSubmodule e f s, x⁆ = c • x → x ∈ P) : ⊤ ≤ P :=
  F.adjoinEqTop (fun _ _ _ => trivial) fun m x _ n b => h _ x (by
    rcases cNePolynomial (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, b, σ, τ, s1, s2, -, s4Impl, -⟩
    · simp [z]
    · rw [s4Impl]
      rcases s1 with rfl | rfl <;> rcases s2 with rfl | rfl | rfl <;> split_ifs <;> norm_num) (frameInProof.submoduleSubmoduleEqSum b s)

theorem comapSubgroupInProof (C : AddSubgroupIsOpenDifferentiableOn κ θ) (F : dualNumber W) (D : Dual κ W) {H : G} {ψ : ℤ → ℝ} (h : ∀ b, ∀ x ∈ grImpl W θ b, ⁅H, x⁆ = ψ b • x)
    (b : ℤ) : SubalgebraInsertCondition H (W b) := by
  obtain ⟨H', a1, a2, -⟩ := existsLieRingLieAlgebra C F D
  refine fun _ m => evalNeZero_8 (P := (W b).comap (ad H)) (F.singleEqDiagonal a2) (F.subgroupInProof_5 (F.finsuppStrictBound a2 (lie_self _)) b) (fun c x m n k => ?_) m
  obtain ⟨c, rfl, -⟩ := F.asIdealEqP a2 n k
  exact (congrArg (· ∈ W b) (h c x (mulIdentity_219 C F a2 a1 k))).mpr (smul_mem _ _ m)

theorem matrixEqSubmodule (P : SubfieldIntermediateFieldCondition κ θ y p) (F : dualNumber W) (D : Dual κ W) (v : G) : ∃ s ∈ W 0, ⁅y, v - s⁆ = 0 := by
  have : ⊤ ≤ W 0 ⊔ LinearMap.ker (ad y) := (topEqFinrankIdentity P.toAddSubgroupIsOpenDifferentiableOn F D).ge.trans (iSup_le fun b x h => by
    rcases le_total 0 b with k | k
    · exact mem_sup_left (F.anti k h.1)
    · exact mem_sup.2 ⟨-θ x, neg_mem (F.anti (neg_nonneg.2 k) h.2), x + θ x,
        P.cenImpl _ (by rw [map_add, P.sq, add_comm]), by abel⟩)
  obtain ⟨s, a, t, b, rfl⟩ := mem_sup.1 (this (mem_top (x := v)))
  exact ⟨s, a, by rwa [add_sub_cancel_left]⟩

theorem rel (C : AddSubgroupIsOpenDifferentiableOn κ θ) {S : Submodule ℝ G} (st : ∀ x ∈ S, θ x ∈ S) : ∃ q : G →ₗ[ℝ] G, (∀ x, q x = 0 ↔ x ∈ S) ∧
    ∀ θ, AddSubgroupIsOpenDifferentiableOn κ θ → (∀ x ∈ S, θ x ∈ S) → ∀ x, q (θ x) = θ (q x) ∧ matrixInProof_56 κ θ (q x) (q x) ≤ matrixInProof_56 κ θ x x := by
  let T := ⨅ u ∈ S, LinearMap.ker (κ u)
  have addMembership : ∀ x, x ∈ T ↔ ∀ u ∈ S, κ u x = 0 := by simp [T]
  have h : IsCompl T S := ⟨disjoint_def.2 fun x a b => C.valueEqZero_59 (by rw [AddSubgroupIsOpenDifferentiableOn.idealIdentity_4, ← C.iso, (addMembership x).1 a _ (st x b), neg_zero]),
    codisjoint_iff_le_sup.2 fun x _ => by
      obtain ⟨r, a, b⟩ := C.proj S x
      refine mem_sup.2 ⟨x - r, (addMembership _).2 fun u m => ?_, r, a, by abel⟩
      have := b _ (st u m)
      rwa [AddSubgroupIsOpenDifferentiableOn.idealIdentity_4, C.iso, C.sq, neg_eq_zero] at this⟩
  obtain ⟨q, q1Impl, q2Impl⟩ : ∃ q : G →ₗ[ℝ] G, (∀ x ∈ T, q x = x) ∧ ∀ x ∈ S, q x = 0 :=
    ⟨LinearMap.ofIsCompl h T.subtype 0, fun x a => LinearMap.ofIsCompl_apply_left h ⟨x, a⟩,
      fun x a => LinearMap.ofIsCompl_apply_right h ⟨x, a⟩⟩
  refine ⟨q, fun x => ⟨fun z => ?_, q2Impl x⟩, fun θ C st x => ?_⟩ <;>
    obtain ⟨t, a, s, b, rfl⟩ := mem_sup.1 (h.sup_eq_top.ge (mem_top (x := x)))
  · rw [map_add, q1Impl t a, q2Impl s b, add_zero] at z
    rwa [z, zero_add]
  · have a' := (addMembership (θ t)).2 fun u m => by rw [← C.iso]; exact (addMembership t).1 a _ (st u m)
    have o : matrixInProof_56 κ θ s t = 0 := neg_eq_zero.2 ((addMembership _).1 a' s b)
    simp [q1Impl t a, q2Impl s b, q1Impl _ a', q2Impl _ (st s b), C.matrixIdentity_134 t s, o, C.valueNonneg_12]

theorem relNonneg_2 (C : AddSubgroupIsOpenDifferentiableOn κ θ) (F : dualNumber W) (D : Dual κ W) (fix : θ y = y) {q : G →ₗ[ℝ] G} (q1Impl : ∀ x, q (θ x) = θ (q x))
    (q2Impl : ∀ b, ∀ x ∈ W b, q x ∈ W b) (q3Impl : q y ∈ W 0) {ι : Type} {s : Finset ι} {b : ι → ℤ} {v : ι → G}
    (hvImpl : ∀ i, v i ∈ grImpl W θ (b i)) (e : y = ∑ i ∈ s, v i) {i : ι} (m : i ∈ s) (n : b i ≠ 0)
    (u : ∀ j ∈ s, j ≠ i → b j ≠ b i) : q (v i) = 0 := by
  have g : ∀ i, q (v i) ∈ grImpl W θ (b i) := fun i => ⟨q2Impl _ _ (hvImpl i).1, mem_comap.2 (q1Impl _ ▸ q2Impl _ _ (hvImpl i).2)⟩
  have k := matrixEqZero_64 C F D (g i) (c := 0) ⟨q3Impl, mem_comap.2 (by rwa [← q1Impl, fix])⟩ n.symm
  rw [e, map_sum, map_sum, Finset.sum_eq_single_of_mem i m fun j a c => matrixEqZero_64 C F D (g i) (g j) (u j a c)] at k
  exact C.valueEqZero_59 k

end PureShimura.N.A
