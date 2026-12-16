module
public import P.EffectiveHeightBounds.ExponentialEquations.DisjointConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace

variable {K : Type} [Field K] {r k : ℕ}

private def DisjointCondition_3 (a : Fin r → K) (P : Finset (Finset (Fin r))) : Prop :=
  (∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) ∧ ∀ j, a j ≠ 0 → ∃ I ∈ P, j ∈ I

private def expInProof_127 (a : Fin r → K) (β : Fin r → Fin k → Kˣ)
    (j₀ : Finset (Fin r) → Fin r) (I : Finset (Fin r)) : Set (Fin r → K) :=
  {ρ | ∃ n : Fin k → ℤ, CardCondition_22 (fun j => a j * (expInProof_13 (β j) n : K)) I ∧
    ρ = expInProof_54 β I (j₀ I) n}

private theorem expEqProd_2 (γ δ : Fin k → Kˣ) (n : Fin k → ℤ) :
    expInProof_13 γ n / expInProof_13 δ n = ∏ i, (γ i / δ i) ^ n i := by
  simp only [expInProof_13, div_zpow, Finset.prod_div_distrib]

private theorem expIff_7 (β : Fin r → Fin k → Kˣ) (I : Finset (Fin r))
    (j₀ : Fin r) (n n' : Fin k → ℤ) :
    expInProof_54 β I j₀ n = expInProof_54 β I j₀ n' ↔ ∀ j ∈ I,
      expInProof_13 (β j) n / expInProof_13 (β j₀) n =
        expInProof_13 (β j) n' / expInProof_13 (β j₀) n' := by
  constructor
  · intro h j hj
    have hj' := congrFun h j
    simp only [expInProof_54, hj, ↓reduceIte] at hj'
    exact Units.ext hj'
  · intro h
    funext j
    by_cases hj : j ∈ I
    · simp only [expInProof_54, hj, h j hj, ↓reduceIte]
    · simp only [expInProof_54, hj, ↓reduceIte]

private theorem expEqZero_2 (a : Fin r → K) (β : Fin r → Fin k → Kˣ) (I : Finset (Fin r))
    (j₀ : Fin r) (n n' : Fin k → ℤ) (h : expInProof_54 β I j₀ n = expInProof_54 β I j₀ n')
    (h0 : ∑ j ∈ I, a j * (expInProof_13 (β j) n' : K) = 0) :
    ∑ j ∈ I, a j * (expInProof_13 (β j) n : K) = 0 := by
  rw [expIff_7] at h
  have key : ∀ j ∈ I, expInProof_13 (β j) n =
      expInProof_13 (β j₀) n / expInProof_13 (β j₀) n' * expInProof_13 (β j) n' := by
    intro j hj
    have hq := h j hj
    calc expInProof_13 (β j) n
        = expInProof_13 (β j) n / expInProof_13 (β j₀) n * expInProof_13 (β j₀) n :=
          (div_mul_cancel _ _).symm
      _ = expInProof_13 (β j) n' / expInProof_13 (β j₀) n' * expInProof_13 (β j₀) n := by rw [hq]
      _ = expInProof_13 (β j₀) n / expInProof_13 (β j₀) n' * expInProof_13 (β j) n' := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm]
  calc ∑ j ∈ I, a j * (expInProof_13 (β j) n : K)
      = ∑ j ∈ I, ((expInProof_13 (β j₀) n / expInProof_13 (β j₀) n' : Kˣ) : K) *
          (a j * (expInProof_13 (β j) n' : K)) :=
        Finset.sum_congr rfl fun j hj => by rw [key j hj, Units.val_mul]; ring
    _ = 0 := by rw [← Finset.mul_sum, h0, mul_zero]

private theorem valueEqZero_862 (a : Fin r → K) (β : Fin r → Fin k → Kˣ)
    (P : Finset (Finset (Fin r))) (n : Fin k → ℤ) (hP : DisjointCondition_3 a P)
    (hI : ∀ I ∈ P, ∑ j ∈ I, a j * (expInProof_13 (β j) n : K) = 0) : expInProof_30 a β n = 0 := by
  unfold expInProof_30
  rw [← Finset.sum_subset (Finset.subset_univ (P.biUnion fun I => I)) ?_]
  · rw [Finset.sum_biUnion fun I hI J hJImpl hNeInProof => hP.1 I hI J hJImpl hNeInProof]
    exact Finset.sum_eq_zero fun I hIP => hI I hIP
  · intro j _ hj
    by_contra hNeInProof
    have ha : a j ≠ 0 := fun h => hNeInProof (by simp [h])
    obtain ⟨I, hIP, hCardLeCardIdentity⟩ := hP.2 j ha
    exact hj (Finset.mem_biUnion.2 ⟨I, hIP, hCardLeCardIdentity⟩)

private theorem expInProof_124 [NumberField K] (integerInProof_17 : NumberFieldExpCondition_9)
    (a : Fin r → K) (β : Fin r → Fin k → Kˣ) (j₀ : Finset (Fin r) → Fin r)
    (hMulLeAdd : ∀ I : Finset (Fin r), I.Nonempty → j₀ I ∈ I) (I : Finset (Fin r)) :
    (expInProof_127 a β j₀ I).Finite := by
  by_cases hI : I.Nonempty
  · exact integerInProof_17 K r k a β I (j₀ I) (hMulLeAdd I hI)
  · refine Set.finite_empty.subset ?_
    rintro ρ ⟨n, algebraMapInProof_147, -⟩
    rw [Finset.not_nonempty_iff_eq_empty] at hI
    have hcard := algebraMapInProof_147.1
    simp [hI] at hcard

private theorem arithmeticRothMap : AddSubgroupCondition_7 (∅ : Set (Fin k → ℤ)) :=
  ⟨0, Fin.elim0, Fin.elim0, by ext x; simp⟩

private theorem disjointCondition_2 (hCUImpl : CommGroupCondition) (a : Fin r → K)
    (β : Fin r → Fin k → Kˣ) (j₀ : Finset (Fin r) → Fin r) (P : Finset (Finset (Fin r)))
    (ρ : ∀ I : P, expInProof_127 a β j₀ I) :
    AddSubgroupCondition_7 {n | DisjointCondition_3 a P ∧
      ∀ I : P, expInProof_54 β I (j₀ I) n = (ρ I : Fin r → K)} := by
  by_cases hP : DisjointCondition_3 a P
  · have hmem : ∀ I : P, ∃ n : Fin k → ℤ,
        CardCondition_22 (fun j => a j * (expInProof_13 (β j) n : K)) I ∧
          (ρ I : Fin r → K) = expInProof_54 β I (j₀ I) n := fun I => (ρ I).2
    choose n' hn' using hmem
    have hsetImpl : {n | DisjointCondition_3 a P ∧
        ∀ I : P, expInProof_54 β I (j₀ I) n = (ρ I : Fin r → K)} =
        ⋂ I : P, ⋂ j : (I : Finset (Fin r)), {n : Fin k → ℤ | ∀ _l : Fin 1,
          ∏ i, (β j i / β (j₀ I) i) ^ n i =
            expInProof_13 (β j) (n' I) / expInProof_13 (β (j₀ I)) (n' I)} := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, hP, true_and]
      refine forall_congr' fun I => ?_
      rw [(hn' I).2, expIff_7]
      constructor
      · intro h j _
        rw [← expEqProd_2]
        exact h j j.2
      · intro h j hj
        have hj' := h ⟨j, hj⟩ 0
        rwa [← expEqProd_2] at hj'
    rw [hsetImpl]
    exact hCUImpl.2.2 k _ _ fun I => hCUImpl.2.2 k _ _ fun j =>
      hCUImpl.1 Kˣ k 1 (fun _ i => β j i / β (j₀ I) i)
        (fun _ => expInProof_13 (β j) (n' I) / expInProof_13 (β (j₀ I)) (n' I))
  · convert (arithmeticRothMap : AddSubgroupCondition_7 (∅ : Set (Fin k → ℤ)))
    ext n
    simp [hP]

private theorem expToSubtypeEq [NumberField K] (hAddBound_24 : DisjointCondition)
    (integerInProof_17 : NumberFieldExpCondition_9) (hCUImpl : CommGroupCondition) (a : Fin r → K) (β : Fin r → Fin k → Kˣ)
    (j₀ : Finset (Fin r) → Fin r) (hMulLeAdd : ∀ I : Finset (Fin r), I.Nonempty → j₀ I ∈ I) :
    AddSubgroupCondition_7 {n | expInProof_30 a β n = 0} := by
  have : ∀ I, Finite (expInProof_127 a β j₀ I) := fun I =>
    (expInProof_124 integerInProof_17 a β j₀ hMulLeAdd I).to_subtype
  have hsetImpl : {n | expInProof_30 a β n = 0} =
      ⋃ x : Σ P : Finset (Finset (Fin r)), ∀ I : P, expInProof_127 a β j₀ I,
        {n | DisjointCondition_3 a x.1 ∧ ∀ I : x.1, expInProof_54 β I (j₀ I) n = (x.2 I : Fin r → K)} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hn
      obtain ⟨P, hminImpl, hdisj, hcov⟩ :=
        hAddBound_24 K (Fin r) (fun j => a j * (expInProof_13 (β j) n : K)) hn
      exact ⟨⟨P, fun I => ⟨expInProof_54 β I (j₀ I) n, n, hminImpl I I.2, rfl⟩⟩,
        ⟨hdisj, fun j hj => hcov j (mul_ne_zero hj (Units.ne_zero _))⟩, fun I => rfl⟩
    · rintro ⟨⟨P, ρ⟩, hP, hρ⟩
      refine valueEqZero_862 a β P n hP fun I hI => ?_
      obtain ⟨n', algebraMapInProof_147, hn'⟩ := (ρ ⟨I, hI⟩).2
      exact expEqZero_2 a β I (j₀ I) n n' ((hρ ⟨I, hI⟩).trans hn') algebraMapInProof_147.2.2.1
  rw [hsetImpl]
  exact hCUImpl.2.1 k _ _ fun x => disjointCondition_2 hCUImpl a β j₀ x.1 x.2

theorem isEmptyOrNonemptyUniv : DisjointConditionCondition_2 := by
  intro hAddBound_24 integerInProof_17 hCUImpl K _ _ r k a β
  rcases isEmpty_or_nonempty (Fin r) with hr | hr
  · have hsetImpl : {n : Fin k → ℤ | expInProof_30 a β n = 0} = Set.univ := by
      ext n
      simp [expInProof_30]
    rw [hsetImpl]
    exact ⟨1, fun _ => 0, fun _ => ⊤, by ext; simp⟩
  · classical
    exact expToSubtypeEq hAddBound_24 integerInProof_17 hCUImpl a β
      (fun I => if h : I.Nonempty then I.min' h else Classical.arbitrary _)
      fun I hI => by simp only [hI, ↓reduceDIte]; exact Finset.min'_mem _ _

end Arithmetic.Roth.Subspace
