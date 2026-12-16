module

public import Mathlib
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.AddSubmonoidMaximal

@[expose] public section

namespace ArithmeticProofFramework.AddSubmonoidNsmulMemTheory

variable {A B : Type*}

noncomputable def gramEqDet (c : A → B →₀ ℤ) (n : A →₀ ℕ) : B →₀ ℤ := n.sum fun a k => k • c a

private noncomputable def mvPolynomialInProof_4 (γ : A → ℝ) (n : A →₀ ℕ) : ℝ := n.sum fun a k => (k : ℝ) * γ a

private theorem addIdentity_7 (c : A → B →₀ ℤ) (n n' : A →₀ ℕ) :
    gramEqDet c (n + n') = gramEqDet c n + gramEqDet c n' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

private theorem finsuppIdentity_3 (c : A → B →₀ ℤ) (a : A) (k : ℕ) :
    gramEqDet c (Finsupp.single a k) = k • c a :=
  Finsupp.sum_single_index (zero_smul _ _)

private theorem mvPolynomialIdentity_49 (γ : A → ℝ) (n n' : A →₀ ℕ) : mvPolynomialInProof_4 γ (n + n') = mvPolynomialInProof_4 γ n + mvPolynomialInProof_4 γ n' :=
  Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by push_cast; ring

private theorem mvPolynomialEqMul_12 (γ : A → ℝ) (a : A) (k : ℕ) :
    mvPolynomialInProof_4 γ (Finsupp.single a k) = k * γ a :=
  Finsupp.sum_single_index (by simp)

private noncomputable def toFunMapZero_5 (c : A → B →₀ ℤ) : (A →₀ ℕ) →+ (B →₀ ℤ) := .mk' _ (addIdentity_7 c)

private noncomputable def toFunMvPolynomial (γ : A → ℝ) : (A →₀ ℕ) →+ ℝ := .mk' _ (mvPolynomialIdentity_49 γ)

private theorem combEqZero (c : A → B →₀ ℤ) : gramEqDet c 0 = 0 := Finsupp.sum_zero_index

private theorem vIdentity_44 {c : A → B →₀ ℤ} (pos : ∀ b, ∃ n, gramEqDet c n = Finsupp.single b 1)
    (neg : ∀ b, ∃ n, gramEqDet c n = -Finsupp.single b 1) (v : B →₀ ℤ) : ∃ n, gramEqDet c n = v := by
  change v ∈ AddMonoidHom.mrange (toFunMapZero_5 c)
  induction v using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add v w hvImpl hw => exact add_mem hvImpl hw
  | single b k =>
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · simpa using nsmul_mem (show _ ∈ AddMonoidHom.mrange (toFunMapZero_5 c) from pos b) m
    · simpa using nsmul_mem (show _ ∈ AddMonoidHom.mrange (toFunMapZero_5 c) from neg b) m

private theorem sumIdentity_335 (F : (B →₀ ℤ) →+ ℝ) (v : B →₀ ℤ) :
    F v = v.sum fun b k => (k : ℝ) * F (Finsupp.single b 1) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hvImpl hw => simp [Finsupp.sum_add_index', add_mul, hvImpl, hw]
  | single b k =>
    rw [Finsupp.sum_single_index (by simp), ← zsmul_eq_mul, ← map_zsmul, Finsupp.smul_single,
      smul_eq_mul, mul_one]

section Symmetry

variable {G : Type*} [Group G]

private noncomputable def move {X R : Type*} [MulAction G X] [AddCommMonoid R] (g : G) :
    (X →₀ R) →+ (X →₀ R) :=
  Finsupp.mapDomain.addMonoidHom (g • ·)

private theorem moveEqFinsupp {X R : Type*} [MulAction G X] [AddCommMonoid R] (g : G) (x : X)
    (r : R) : move g (Finsupp.single x r) = Finsupp.single (g • x) r :=
  Finsupp.mapDomain_single

variable [MulAction G B]

private noncomputable def addSubgroupInProof_22 (B : Type*) [MulAction G B] (s : Set G) : AddSubgroup (B →₀ ℤ) :=
  AddSubgroup.closure {v | ∃ g ∈ s, ∃ b : B, v = Finsupp.single (g • b) 1 - Finsupp.single b 1}

private theorem addSubgroupBound_7 {s t : Set G} (hst : s ⊆ t) : addSubgroupInProof_22 B s ≤ addSubgroupInProof_22 B t :=
  AddSubgroup.closure_mono fun _ ⟨g, hg, b, hvImpl⟩ => ⟨g, hst hg, b, hvImpl⟩

variable [MulAction G A]

private theorem moveIdentity_28 {c : A → B →₀ ℤ} (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b)
    (g : G) (a : A) : move g (c a) = c (g • a) := by
  ext b
  obtain ⟨b, rfl⟩ := MulAction.surjective g b
  rw [hc]
  exact Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _

private theorem moveIdentity_33 {c : A → B →₀ ℤ} (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b)
    (g : G) (n : A →₀ ℕ) : gramEqDet c (move g n) = move g (gramEqDet c n) := by
  induction n using Finsupp.induction_linear <;>
    simp_all [combEqZero, addIdentity_7, finsuppIdentity_3, moveEqFinsupp, moveIdentity_28 hc]

omit [MulAction G B] in
private theorem mvPolynomialIdentity_199 {γ : A → ℝ} (hγ : ∀ (g : G) a, γ (g • a) = γ a) (g : G)
    (n : A →₀ ℕ) : mvPolynomialInProof_4 γ (move g n) = mvPolynomialInProof_4 γ n := by
  induction n using Finsupp.induction_linear <;> simp_all [mvPolynomialIdentity_49, mvPolynomialEqMul_12, moveEqFinsupp]

private theorem mvPolynomialNonpos_3 {c : A → B →₀ ℤ} {γ : A → ℝ}
    (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (hγ : ∀ (g : G) a, γ (g • a) = γ a)
    (algebraMapIdentity_130 : ∀ n : A →₀ ℕ, gramEqDet c n = 0 → mvPolynomialInProof_4 γ n ≤ 0)
    {s : Set G} {H : Subgroup G} [Fintype H] (hs : s ⊆ H) {n : A →₀ ℕ}
    (hn : gramEqDet c n ∈ addSubgroupInProof_22 B s) : mvPolynomialInProof_4 γ n ≤ 0 := by
  have hk : addSubgroupInProof_22 B s ≤ (∑ h : H, move (h : G) : (B →₀ ℤ) →+ (B →₀ ℤ)).ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨g, hg, b, rfl⟩
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, sub_eq_zero,
      AddMonoidHom.finsetSum_apply, moveEqFinsupp]
    exact Fintype.sum_equiv (Equiv.mulRight ⟨g, hs hg⟩) _ _ fun h => by simp [mul_smul]
  have h := algebraMapIdentity_130 (∑ h : H, move (h : G) n) <| by
    change toFunMapZero_5 c _ = 0
    simpa [map_sum, toFunMapZero_5, moveIdentity_33 hc] using hk hn
  change toFunMvPolynomial γ _ ≤ 0 at h
  simp [map_sum, toFunMvPolynomial, mvPolynomialIdentity_199 hγ] at h
  exact nonpos_of_mul_nonpos_right h (Nat.cast_pos.2 Fintype.card_pos)

omit [MulAction G A] in
private noncomputable def addSubmonoidInProof_3 (G : Type*) [Group G] [MulAction G B] (c : A → B →₀ ℤ)
    (γ : A → ℝ) : AddSubmonoid ((B →₀ ℤ) × ℝ) where
  carrier := {x | ∃ (s : Finset G) (n : A →₀ ℕ), gramEqDet c n - x.1 ∈ addSubgroupInProof_22 B (s : Set G) ∧
    mvPolynomialInProof_4 γ n = x.2}
  zero_mem' := ⟨∅, 0, by simp [combEqZero], Finsupp.sum_zero_index⟩
  add_mem' := by
    classical
    rintro ⟨v, t⟩ ⟨w, u⟩ ⟨s, n, hn, hg⟩ ⟨s', m, hm, hg'⟩
    refine ⟨s ∪ s', n + m, ?_, by rw [mvPolynomialIdentity_49, hg, hg']; rfl⟩
    rw [addIdentity_7, Prod.fst_add, add_sub_add_comm]
    exact add_mem (addSubgroupBound_7 (Finset.coe_subset.2 Finset.subset_union_left) hn)
      (addSubgroupBound_7 (Finset.coe_subset.2 Finset.subset_union_right) hm)

omit [MulAction G A] in
private theorem mvPolynomialMemAddSubmonoid_2 (c : A → B →₀ ℤ) (γ : A → ℝ) (n : A →₀ ℕ) :
    (gramEqDet c n, mvPolynomialInProof_4 γ n) ∈ addSubmonoidInProof_3 G c γ :=
  ⟨∅, n, by simp, rfl⟩

omit [MulAction G A] in
private theorem finsuppMemAddSubmonoid (c : A → B →₀ ℤ) (γ : A → ℝ) (g : G) (b : B) :
    (Finsupp.single b 1 - Finsupp.single (g • b) 1, (0 : ℝ)) ∈ addSubmonoidInProof_3 G c γ :=
  ⟨{g}, 0, by
    simp only [combEqZero, zero_sub, neg_sub]
    exact AddSubgroup.subset_closure ⟨g, by simp, b, rfl⟩, Finsupp.sum_zero_index⟩

end Symmetry

theorem sumIdentity_166 {G : Type*} [Group G] [MulAction G A] [MulAction G B]
    (hG : ∀ s : Finset G, Finite (Subgroup.closure (s : Set G)))
    (c : A → B →₀ ℤ) (γ : A → ℝ)
    (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (hγ : ∀ (g : G) a, γ (g • a) = γ a)
    (algebraMapIdentity_130 : ∀ n : A →₀ ℕ, gramEqDet c n = 0 → (n.sum fun a k => (k : ℝ) * γ a) ≤ 0)
    (pos : ∀ b, ∃ n, gramEqDet c n = Finsupp.single b 1)
    (neg : ∀ b, ∃ n, gramEqDet c n = -Finsupp.single b 1) :
    ∃ f : B → ℝ, (∀ a, γ a ≤ (c a).sum fun b k => (k : ℝ) * f b) ∧
      ∀ (g : G) b, f (g • b) = f b := by
  classical
  have hAddSubmonoidEqBy_2 : AddSubmonoidCondition_3 (addSubmonoidInProof_3 G c γ) := by
    rintro t ⟨s, n, hn, rfl⟩
    have := @Fintype.ofFinite _ (hG s)
    exact mvPolynomialNonpos_3 hc hγ algebraMapIdentity_130 Subgroup.subset_closure (by simpa using hn)
  obtain ⟨F, hF⟩ := hAddSubmonoidEqBy_2.existsLogLogPos fun v => by
    obtain ⟨n, rfl⟩ := vIdentity_44 pos neg v
    exact ⟨_, mvPolynomialMemAddSubmonoid_2 c γ n⟩
  refine ⟨fun b => F (Finsupp.single b 1), fun a => ?_, fun g b => ?_⟩
  · have h := hF _ _ (mvPolynomialMemAddSubmonoid_2 c γ (Finsupp.single a 1))
    rwa [finsuppIdentity_3, mvPolynomialEqMul_12, one_smul, Nat.cast_one, one_mul, sumIdentity_335 F] at h
  · have h1 := hF _ _ (finsuppMemAddSubmonoid c γ g b)
    have h2 := hF _ _ (finsuppMemAddSubmonoid c γ g⁻¹ (g • b))
    rw [inv_smul_smul] at h2
    rw [map_sub] at h1 h2
    linarith

end ArithmeticProofFramework.AddSubmonoidNsmulMemTheory
