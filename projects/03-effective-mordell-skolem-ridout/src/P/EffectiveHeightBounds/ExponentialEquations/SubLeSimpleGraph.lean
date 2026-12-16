module
public import P.EffectiveHeightBounds.ExponentialEquations.DisjointConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace

variable {ι : Type*}

private def simpleGraphInProof (p : ι → ℕ) (𝓑 : Finset (Finset ι)) : SimpleGraph ι :=
  SimpleGraph.fromRel fun i j => p i = p j ∧ ∃ I ∈ 𝓑, i ∈ I ∧ j ∈ I

private def SimpleGraphReachableCondition (p : ι → ℕ) (𝓑 : Finset (Finset ι)) (i : ι) : Prop :=
  ∃ j, (simpleGraphInProof p 𝓑).Reachable i j ∧ ∃ I ∈ 𝓑, j ∈ I ∧ ∃ k ∈ I, p k ≠ p j

private def ArithmeticRothCondition_56 (p : ι → ℕ) (𝓑 : Finset (Finset ι)) (i : ι) : Prop :=
  p i ≠ 1 ∧ ¬SimpleGraphReachableCondition p 𝓑 i

private def sInfSimpleGraph (p e : ι → ℕ) (𝓑 : Finset (Finset ι)) (i : ι) : ℕ :=
  sInf (e '' {j | (simpleGraphInProof p 𝓑).Reachable i j})

open Classical in
private def arithmeticRoth_128 (p e : ι → ℕ) (𝓑 : Finset (Finset ι)) (m₀ P : ℕ) (i : ι) : ℕ :=
  if ArithmeticRothCondition_56 p 𝓑 i then P * ((sInfSimpleGraph p e 𝓑 i - m₀) / P) else 0

variable {p e : ι → ℕ} {𝓑 : Finset (Finset ι)}

private theorem simpleGraphFromRelAdjMem {i j : ι} (h : (simpleGraphInProof p 𝓑).Adj i j) :
    p i = p j ∧ i ≠ j ∧ ∃ I ∈ 𝓑, i ∈ I ∧ j ∈ I := by
  rcases (SimpleGraph.fromRel_adj _ _ _).1 h with
    ⟨hNeInProof, ⟨hp, I, hI, hi, hj⟩ | ⟨hp, I, hI, hj, hi⟩⟩
  · exact ⟨hp, hNeInProof, I, hI, hi, hj⟩
  · exact ⟨hp.symm, hNeInProof, I, hI, hi, hj⟩

private theorem nilConsEq_18 {i j : ι} (h : (simpleGraphInProof p 𝓑).Reachable i j) :
    p i = p j := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (simpleGraphFromRelAdjMem hadj).1.trans ih

private theorem simpleGraphReachable {I : Finset ι} (hI : I ∈ 𝓑) {i j : ι} (hi : i ∈ I) (hj : j ∈ I)
    (hp : p i = p j) : (simpleGraphInProof p 𝓑).Reachable i j := by
  by_cases hij : i = j
  · exact hij ▸ SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2
      ⟨hij, Or.inl ⟨hp, I, hI, hi, hj⟩⟩)

private theorem addBound_620 {B : ℕ}
    (hB : ∀ I ∈ 𝓑, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
      (p i ≠ p j → e i < B) ∧ (p i = p j → e i < e j + B))
    {u v : ι} (w : (simpleGraphInProof p 𝓑).Walk u v) : p u ≠ 1 → e u ≤ e v + w.length * B := by
  induction w with
  | nil => intro _; simp
  | cons hadj w ih =>
    intro hp
    obtain ⟨hpe, hNeInProof, I, hI, ha, hb⟩ := simpleGraphFromRelAdjMem hadj
    have h1 := (hB I hI _ ha _ hb hNeInProof hp).2 hpe
    have h2 := ih fun h => hp (hpe.trans h)
    rw [SimpleGraph.Walk.length_cons, add_mul, one_mul]
    omega

private theorem cardBound_275 [Fintype ι] {B : ℕ}
    (hB : ∀ I ∈ 𝓑, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
      (p i ≠ p j → e i < B) ∧ (p i = p j → e i < e j + B))
    {u v : ι} (h : (simpleGraphInProof p 𝓑).Reachable u v) (hp : p u ≠ 1) :
    e u ≤ e v + (Fintype.card ι - 1) * B := by
  obtain ⟨w, hw⟩ := h.exists_isPath
  have hlen := hw.length_lt
  calc e u ≤ e v + w.length * B := addBound_620 hB w hp
    _ ≤ e v + (Fintype.card ι - 1) * B := by
      gcongr
      omega

private theorem cardStrictBound_19 [Fintype ι] {B : ℕ}
    (hB : ∀ I ∈ 𝓑, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
      (p i ≠ p j → e i < B) ∧ (p i = p j → e i < e j + B))
    {i : ι} (hp : p i ≠ 1) (ha : SimpleGraphReachableCondition p 𝓑 i) : e i < Fintype.card ι * B := by
  obtain ⟨j, hij, I, hI, hj, k, hk, hpk⟩ := ha
  have hpj : p j ≠ 1 := (nilConsEq_18 hij) ▸ hp
  have hjk : j ≠ k := fun h => hpk (h ▸ rfl)
  have h1 := (hB I hI j hj k hk hjk hpj).1 (Ne.symm hpk)
  have h2 := cardBound_275 hB hij hp
  have hc : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  have h3 := Nat.succ_mul (Fintype.card ι - 1) B
  rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hc] at h3
  omega

private theorem iffSimpleGraphReachable {i j : ι} (h : (simpleGraphInProof p 𝓑).Reachable i j) :
    sInfSimpleGraph p e 𝓑 i = sInfSimpleGraph p e 𝓑 j ∧ (SimpleGraphReachableCondition p 𝓑 i ↔ SimpleGraphReachableCondition p 𝓑 j) := by
  refine ⟨?_, ⟨fun ⟨x, hx, hr⟩ => ⟨x, h.symm.trans hx, hr⟩,
    fun ⟨x, hx, hr⟩ => ⟨x, h.trans hx, hr⟩⟩⟩
  have hs : {x | (simpleGraphInProof p 𝓑).Reachable i x} = {x | (simpleGraphInProof p 𝓑).Reachable j x} :=
    Set.ext fun x => ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩
  simp only [sInfSimpleGraph, hs]

private theorem reduceIteEq_2 {m₀ P : ℕ} {i j : ι} (h : (simpleGraphInProof p 𝓑).Reachable i j) :
    arithmeticRoth_128 p e 𝓑 m₀ P i = arithmeticRoth_128 p e 𝓑 m₀ P j := by
  obtain ⟨hminImpl, hSelfOfNhds⟩ := iffSimpleGraphReachable (e := e) h
  have hl : ArithmeticRothCondition_56 p 𝓑 i ↔ ArithmeticRothCondition_56 p 𝓑 j := by
    rw [ArithmeticRothCondition_56, ArithmeticRothCondition_56, nilConsEq_18 h, hSelfOfNhds]
  by_cases hi : ArithmeticRothCondition_56 p 𝓑 i
  · simp only [arithmeticRoth_128, hi, hl.1 hi, ↓reduceIte, hminImpl]
  · simp only [arithmeticRoth_128, hi, mt hl.2 hi, ↓reduceIte]

private theorem simpleGraphReachable_2 (i : ι) :
    (∃ j, (simpleGraphInProof p 𝓑).Reachable i j ∧ e j = sInfSimpleGraph p e 𝓑 i) ∧
      ∀ j, (simpleGraphInProof p 𝓑).Reachable i j → sInfSimpleGraph p e 𝓑 i ≤ e j := by
  refine ⟨?_, fun j hj => Nat.sInf_le ⟨j, hj, rfl⟩⟩
  obtain ⟨j, hj, hje⟩ := Nat.sInf_mem (s := e '' {j | (simpleGraphInProof p 𝓑).Reachable i j})
    ⟨e i, i, SimpleGraph.Reachable.refl _, rfl⟩
  exact ⟨j, hj, hje⟩

private theorem reduceIteDivAddModLe {m₀ P : ℕ} (hP : 0 < P) (i : ι) :
    P ∣ arithmeticRoth_128 p e 𝓑 m₀ P i ∧ arithmeticRoth_128 p e 𝓑 m₀ P i ≤ sInfSimpleGraph p e 𝓑 i - m₀ ∧
      (ArithmeticRothCondition_56 p 𝓑 i → sInfSimpleGraph p e 𝓑 i - m₀ < arithmeticRoth_128 p e 𝓑 m₀ P i + P) ∧
      (¬ArithmeticRothCondition_56 p 𝓑 i → arithmeticRoth_128 p e 𝓑 m₀ P i = 0) := by
  by_cases hi : ArithmeticRothCondition_56 p 𝓑 i
  · have hvImpl : arithmeticRoth_128 p e 𝓑 m₀ P i = P * ((sInfSimpleGraph p e 𝓑 i - m₀) / P) := by
      simp only [arithmeticRoth_128, hi, ↓reduceIte]
    rw [hvImpl]
    have h1 := Nat.div_add_mod (sInfSimpleGraph p e 𝓑 i - m₀) P
    have h2 := Nat.mod_lt (sInfSimpleGraph p e 𝓑 i - m₀) hP
    exact ⟨Dvd.intro _ rfl, Nat.mul_div_le _ _, fun _ => by omega, fun h => absurd hi h⟩
  · have hvImpl : arithmeticRoth_128 p e 𝓑 m₀ P i = 0 := by simp only [arithmeticRoth_128, hi, ↓reduceIte]
    rw [hvImpl]
    exact ⟨dvd_zero _, Nat.zero_le _, fun h => absurd h hi, fun _ => rfl⟩

private theorem simpleGraphIdentity {I : Finset ι} (hI : I ∈ 𝓑) {i j : ι} (hi : i ∈ I) (hj : j ∈ I)
    (hl : ArithmeticRothCondition_56 p 𝓑 i) : p j = p i ∧ (simpleGraphInProof p 𝓑).Reachable i j := by
  have hpj : p j = p i := by
    by_contra h
    exact hl.2 ⟨i, SimpleGraph.Reachable.refl _, I, hI, hi, j, hj, h⟩
  exact ⟨hpj, simpleGraphReachable hI hi hj hpj.symm⟩

public theorem subLeSimpleGraph : ArithmeticRothCondition_39 := by
  intro ι _ _ p e 𝓑 B m₀ P hP hB
  have hle : ∀ i, arithmeticRoth_128 p e 𝓑 m₀ P i ≤ e i := fun i =>
    (reduceIteDivAddModLe (e := e) (m₀ := m₀) hP i).2.1.trans
      ((Nat.sub_le _ _).trans ((simpleGraphReachable_2 i).2 i (SimpleGraph.Reachable.refl _)))
  refine ⟨fun i => e i - arithmeticRoth_128 p e 𝓑 m₀ P i, fun i => ⟨Nat.sub_le _ _, ?_, fun hlt => ?_⟩,
    fun i hp => ?_, fun I hI => ?_⟩ <;> dsimp only at *
  · rw [Nat.sub_sub_self (hle i)]
    exact (reduceIteDivAddModLe hP i).1
  · obtain ⟨-, h2, -, h4⟩ := reduceIteDivAddModLe (e := e) (m₀ := m₀) hP i
    have hl : ArithmeticRothCondition_56 p 𝓑 i := by
      by_contra h
      have := h4 h
      omega
    have hminImpl := (simpleGraphReachable_2 (p := p) (e := e) (𝓑 := 𝓑) i).2 i (SimpleGraph.Reachable.refl _)
    exact ⟨by omega, hl.1⟩
  · by_cases ha : SimpleGraphReachableCondition p 𝓑 i
    · have h1 := cardStrictBound_19 hB hp ha
      have h2 := (reduceIteDivAddModLe (e := e) (m₀ := m₀) hP i).2.2.2 fun h => h.2 ha
      omega
    · have hl : ArithmeticRothCondition_56 p 𝓑 i := ⟨hp, ha⟩
      obtain ⟨-, -, h3, -⟩ := reduceIteDivAddModLe (e := e) (m₀ := m₀) hP i
      have h3 := h3 hl
      obtain ⟨j, hj, hje⟩ := (simpleGraphReachable_2 (e := e) i).1
      have h4 := cardBound_275 hB hj hp
      have h5 : (Fintype.card ι - 1) * B ≤ Fintype.card ι * B :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      omega
  · by_cases hlowImpl : ∃ i ∈ I, ArithmeticRothCondition_56 p 𝓑 i
    · obtain ⟨i₀, hi₀, hl₀⟩ := hlowImpl
      refine ⟨arithmeticRoth_128 p e 𝓑 m₀ P i₀, fun i hi => ⟨?_, fun _ j hj => ?_⟩⟩
      · rw [reduceIteEq_2 (simpleGraphIdentity hI hi₀ hi hl₀).2]
        have := hle i
        omega
      · rw [(simpleGraphIdentity hI hi₀ hj hl₀).1, (simpleGraphIdentity hI hi₀ hi hl₀).1]
    · refine ⟨0, fun i hi => ⟨?_, fun h => absurd h (lt_irrefl 0)⟩⟩
      rw [(reduceIteDivAddModLe (e := e) (m₀ := m₀) hP i).2.2.2 fun hl => hlowImpl ⟨i, hi, hl⟩]
      simp

end Arithmetic.Roth.Subspace
