module

public import P.DiophantineApplications.CrossRatioHeights.ArithmeticHyperbolicCondition

@[expose] public section

noncomputable section

namespace Arithmetic.SuperellipticCurves

open NumberField Height IsDedekindDomain Real Module Arithmetic.IsDedekindDomainHeightOneSpectrumTheory

namespace LiftCondition_11

variable {L : Type} [Field L] [NumberField L]

theorem valueNonneg_366 (S : Set (HeightOneSpectrum (𝓞 L))) : 0 ≤ normFinrank_2 S :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _

theorem unionLeAdd_4 {S₁ S₂ : Set (HeightOneSpectrum (𝓞 L))} (h₁ : S₁.Finite) (h₂ : S₂.Finite) :
    normFinrank_2 (S₁ ∪ S₂) ≤ normFinrank_2 S₁ + normFinrank_2 S₂ := by
  have h := finsum_mem_union_inter (f := normFinrank) h₁ h₂
  have h0 := valueNonneg_366 (S₁ ∩ S₂)
  unfold normFinrank_2 at *
  linarith

theorem finsumMemUnionNormFinrankLe {S₁ S₂ : Set (HeightOneSpectrum (𝓞 L))} (h₂ : S₂.Finite) (h : S₁ ⊆ S₂) :
    normFinrank_2 S₁ ≤ normFinrank_2 S₂ := by
  have hu := finsum_mem_union (f := normFinrank) (Set.disjoint_sdiff_right : Disjoint S₁ (S₂ \ S₁))
    (h₂.subset h) (h₂.subset Set.sdiff_subset)
  rw [Set.union_sdiff_cancel h] at hu
  have h0 := valueNonneg_366 (S₂ \ S₁)
  unfold normFinrank_2 at *
  linarith

theorem sumBound_176 {ι : Type} (s : Finset ι) (P : ι → Set (HeightOneSpectrum (𝓞 L)))
    (hP : ∀ i ∈ s, (P i).Finite) : normFinrank_2 (⋃ i ∈ s, P i) ≤ ∑ i ∈ s, normFinrank_2 (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [normFinrank_2]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hs : ∀ i ∈ s, (P i).Finite := fun i hi => hP i (Finset.mem_insert_of_mem hi)
    have hU : (⋃ i ∈ s, P i).Finite := s.finite_toSet.biUnion hs
    have h := unionLeAdd_4 (hP a (Finset.mem_insert_self a s)) hU
    linarith [ih hs]

theorem vAddAevalIdentity (hF : NumberFieldHeightOneSpectrum_16) {k : ℕ} (ρ : Fin (k + 1) → L) {x : L}
    (hx : aevalIdentity_39 ρ x ≠ 0) : (heightOneSpectrum_9 ρ x).Finite := by
  have h : heightOneSpectrum_9 ρ x = ⋃ a, {v | vAdd v (x - aevalIdentity_13 ρ a) ≠ 0} := by
    ext v
    simp [heightOneSpectrum_9]
  rw [h]
  exact Set.finite_iUnion fun a => hF L _ (Finset.prod_ne_zero_iff.mp hx a (Finset.mem_univ a))

theorem vAddAevalIdentity_2 (hF : NumberFieldHeightOneSpectrum_16) {k : ℕ} (ρ : Fin (k + 1) → L) (hρ : InjectiveAevalIdentityCondition ρ) :
    (heightOneSpectrum_7 ρ).Finite := by
  have h : heightOneSpectrum_7 ρ ⊆ ⋃ a, ⋃ b, {v | a ≠ b ∧ vAdd v (aevalIdentity_13 ρ a - aevalIdentity_13 ρ b) ≠ 0} := by
    rintro v ⟨a, b, hab, hvImpl⟩
    exact Set.mem_iUnion₂.mpr ⟨a, b, hab, hvImpl⟩
  refine Set.Finite.subset (Set.finite_iUnion fun a => Set.finite_iUnion fun b => ?_) h
  by_cases hab : a = b
  · simp [hab]
  · exact (hF L _ (sub_ne_zero.mpr (hρ.2.ne hab))).subset fun v hvImpl => hvImpl.2

theorem unionLeSum (hF : NumberFieldHeightOneSpectrum_16) {k n : ℕ} (ρ : Fin (k + 1) → L) (hρ : InjectiveAevalIdentityCondition ρ)
    {x₀ : L} (hx₀ : aevalIdentity_39 ρ x₀ ≠ 0) (x : Fin n → L) (hx : ∀ i, aevalIdentity_39 ρ (x i) ≠ 0) :
    normFinrank_2 (heightOneSpectrum_7 ρ ∪ ⋃ i, heightOneSpectrum_9 ρ (x i)) ≤ normFinrank_2 (heightOneSpectrum_7 ρ ∪ heightOneSpectrum_9 ρ x₀) +
      ∑ i, normFinrank_2 (heightOneSpectrum_9 ρ (x i) \ (heightOneSpectrum_7 ρ ∪ heightOneSpectrum_9 ρ x₀)) := by
  set S := heightOneSpectrum_7 ρ ∪ heightOneSpectrum_9 ρ x₀
  have hS : S.Finite := (vAddAevalIdentity_2 hF ρ hρ).union (vAddAevalIdentity hF ρ hx₀)
  have hP : ∀ i ∈ (Finset.univ : Finset (Fin n)), (heightOneSpectrum_9 ρ (x i) \ S).Finite :=
    fun i _ => (vAddAevalIdentity hF ρ (hx i)).subset Set.sdiff_subset
  have hU : (⋃ i ∈ (Finset.univ : Finset (Fin n)), heightOneSpectrum_9 ρ (x i) \ S).Finite :=
    Finset.univ.finite_toSet.biUnion hP
  have hsub : heightOneSpectrum_7 ρ ∪ ⋃ i, heightOneSpectrum_9 ρ (x i) ⊆
      S ∪ ⋃ i ∈ (Finset.univ : Finset (Fin n)), heightOneSpectrum_9 ρ (x i) \ S := by
    rintro v (hvImpl | hvImpl)
    · exact Or.inl (Or.inl hvImpl)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hvImpl
      by_cases hs : v ∈ S
      · exact Or.inl hs
      · exact Or.inr (Set.mem_biUnion (x := i) (by simp) ⟨hi, hs⟩)
  have h1 := finsumMemUnionNormFinrankLe (hS.union hU) hsub
  have h2 := unionLeAdd_4 hS hU
  have h3 := sumBound_176 Finset.univ _ hP
  linarith

theorem logHeightIdentity_41 {k n : ℕ} (ρ : Fin (k + 1) → L) (x : Fin n → L) :
    ∑ j, logHeight₁ (valuationLtOne_7 ρ x j) = ∑ j, logHeight₁ (ρ j) + ∑ i, logHeight₁ (x i) := by
  have h : k + 1 + n = k + n + 1 := by omega
  rw [← Fintype.sum_equiv (finCongr h) (fun j => logHeight₁ (valuationLtOne_7 ρ x (finCongr h j))) _ (fun _ => rfl),
    Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (j : ℕ) ≤ k := Nat.le_of_lt_succ j.isLt
    simp [valuationLtOne_7, hj]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : ¬ k + 1 + (i : ℕ) ≤ k := by omega
    simp [valuationLtOne_7, hi]


theorem addLtGcd {N k : ℕ} (h : HyperbolicImpl N (k + 2)) :
    ((k + 3).choose 2 : ℝ) < ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℝ) ∧
      ((k + 2).choose 2 : ℝ) ≤ ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℝ) ∧
      0 < ((k + 2).choose 2 : ℝ) := by
  obtain ⟨-, hμ⟩ := h
  have h1 : k + 2 - 1 = k + 1 := by omega
  rw [h1] at hμ
  have hE : (k + 3).choose 2 * 2 = (k + 3) * (k + 2) := by
    have := Nat.add_one_mul_choose_eq (k + 2) 1
    simp only [Nat.choose_one_right] at this
    linarith
  have hB : (k + 2).choose 2 * 2 = (k + 2) * (k + 1) := by
    have := Nat.add_one_mul_choose_eq (k + 1) 1
    simp only [Nat.choose_one_right] at this
    linarith
  set μ := N / Nat.gcd N (k + 2)
  have hμ1 : 1 ≤ μ := by
    rcases Nat.eq_zero_or_pos μ with h0 | h0
    · rw [h0] at hμ
      simp at hμ
    · exact h0
  have hlt : (k + 3).choose 2 < μ * (k + 2).choose 2 := by nlinarith
  have hle : (k + 2).choose 2 ≤ μ * (k + 2).choose 2 := Nat.le_mul_of_pos_left _ hμ1
  have hpos : 0 < (k + 2).choose 2 := Nat.choose_pos (by omega)
  exact ⟨by exact_mod_cast hlt, by exact_mod_cast hle, by exact_mod_cast hpos⟩

theorem sLeSum {n : ℕ} {s α β : ℝ} (f : Fin (n + 1) → ℝ) (h : ∀ i, s ≤ α * f i + β) :
    s ≤ α * ((∑ i, f i) / ((n : ℝ) + 1)) + β := by
  have hs : ∑ _i : Fin (n + 1), s ≤ ∑ i, (α * f i + β) := Finset.sum_le_sum fun i _ => h i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  push_cast at hs
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have he : α * ((∑ i, f i) / ((n : ℝ) + 1)) = α * (∑ i, f i) / ((n : ℝ) + 1) := by ring
  rw [he, ← sub_le_iff_le_add, le_div_iff₀ hpos]
  linarith

theorem mLeAdd_7 {A E B m H l δ : ℝ} (hA : 0 < A) (hBA : B ≤ A) (hl : 0 ≤ l)
    (hδ : δ = (A - E) / A) (h : A * m ≤ E * H + B * l) : m ≤ (1 - δ) * H + l := by
  have he : A * ((1 - δ) * H + l) = E * H + A * l := by
    rw [hδ]
    field_simp
    ring
  have hbasisInl := mul_le_mul_of_nonneg_right hBA hl
  exact le_of_mul_le_mul_left (by linarith) hA

theorem tLeAdd_2 {T U s subringInProof_5 J M submoduleInProof_7 D l e C c κ δ n₁ : ℝ} {k : ℕ} (hδ : 0 < δ)
    (hn : 3 * (|c| + |κ| * (3 * k + 4)) ≤ n₁ * δ) (hn₁ : 1 ≤ n₁) (hT : 0 ≤ T) (hl : 0 ≤ l)
    (h₁ : T ≤ U + δ / (3 * (3 * k + 4)) * J + D + e * C) (h₂ : U ≤ s + subringInProof_5)
    (h₃ : subringInProof_5 ≤ (1 - δ) * T + n₁ * l) (h₄ : s ≤ |c| * (T / n₁) + |c| * e) (h₅ : J ≤ M + submoduleInProof_7)
    (h₆ : M ≤ 3 * (k + 1) * (T / n₁) + 3 * (k + 1) * l) (h₇ : submoduleInProof_7 ≤ T + n₁ * l)
    (h₈ : D ≤ |κ| * (3 * k + 4) * (T / n₁) + |κ| * ((3 * k + 4) * l + e)) :
    T ≤ 3 / δ * (|c| * e + n₁ * l + δ / 3 * (n₁ * l) + |κ| * ((3 * k + 4) * l + e) + e * C) := by
  have hn₀ : (0 : ℝ) < n₁ := by linarith
  have ha : n₁ * (T / n₁) = T := by field_simp
  have ha0 : 0 ≤ T / n₁ := div_nonneg hT hn₀.le
  have haTImpl : T / n₁ ≤ T := div_le_self hT hn₁
  set a := T / n₁
  have hk : (0 : ℝ) < 3 * k + 4 := by positivity
  set ε := δ / (3 * (3 * k + 4)) with univErase_21
  have hε : ε * (3 * k + 4) = δ / 3 := by
    rw [univErase_21]
    field_simp
  have hε0 : 0 ≤ ε := by positivity
  have hk1Impl : (0 : ℝ) ≤ 3 * (k + 1) := by positivity
  have hJImpl : J ≤ (3 * k + 4) * (T + n₁ * l) := by
    have h1 : (3 * (k + 1) : ℝ) * l ≤ 3 * (k + 1) * (n₁ * l) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hk1Impl
    have h2 : (3 * (k + 1) : ℝ) * a ≤ 3 * (k + 1) * T := mul_le_mul_of_nonneg_left haTImpl hk1Impl
    linarith
  have hAddEqFieldSimp : ε * J ≤ δ / 3 * (T + n₁ * l) := by
    calc ε * J ≤ ε * ((3 * k + 4) * (T + n₁ * l)) := mul_le_mul_of_nonneg_left hJImpl hε0
      _ = ε * (3 * k + 4) * (T + n₁ * l) := by ring
      _ = δ / 3 * (T + n₁ * l) := by rw [hε]
  have hca : (|c| + |κ| * (3 * k + 4)) * a ≤ δ / 3 * T := by
    have := mul_le_mul_of_nonneg_right hn ha0
    rw [← ha]
    linarith
  have key : δ / 3 * T ≤
      |c| * e + n₁ * l + δ / 3 * (n₁ * l) + |κ| * ((3 * k + 4) * l + e) + e * C := by
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  linarith

end LiftCondition_11


open LiftCondition_11 in
theorem traceAlgebraMap : LiftCondition_11 := by
  intro scaleInProof_6 hMC hECImpl hBallMembership hF N k e κ hN
  obtain ⟨c, hc⟩ := hECImpl k
  obtain ⟨hEAImpl, hBA, hB0⟩ := addLtGcd hN
  set A : ℝ := ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℝ)
  have hA : 0 < A := hB0.trans_le hBA
  obtain ⟨δ, hAddIdentity_8⟩ : ∃ δ : ℝ, δ = (A - ((k + 3).choose 2 : ℝ)) / A := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hAddIdentity_8]
    exact div_pos (by linarith) hA
  set n : ℕ := ⌈3 * (|c| + |κ| * (3 * k + 4)) / δ⌉₊ with natDegreeInProof_33
  have hn : 3 * (|c| + |κ| * (3 * k + 4)) ≤ ((n : ℝ) + 1) * δ := by
    have h := Nat.le_ceil (3 * (|c| + |κ| * (3 * k + 4)) / δ)
    rw [← natDegreeInProof_33, div_le_iff₀ hδ] at h
    nlinarith
  refine ⟨n, δ / (3 * (3 * k + 4)), by positivity, fun C => ⟨3 / δ * (|c| * e + ((n : ℝ) + 1) * (e * log 2) +
    δ / 3 * (((n : ℝ) + 1) * (e * log 2)) + |κ| * ((3 * k + 4) * (e * log 2) + e) + e * C) + e * log 2, ?_⟩⟩
  intro L _ _ hL ρ hρ x₀ x hx₀ hx hmainImpl
  have hfin : (finrank ℚ L : ℝ) = e := by rw [hL]
  have hl : (0 : ℝ) ≤ e * log 2 := by positivity
  set l : ℝ := e * log 2
  set T : ℝ := ∑ i, logHeightAevalIdentity ρ (x i) with hTdef
  have hH0 : ∀ i, 0 ≤ logHeightAevalIdentity ρ (x i) := fun i => logHeight_nonneg _
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => hH0 i
  have hM0Impl : 0 ≤ logHeightInProof_4 ρ := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ (ρ j)
  have hAevalIdentity_5 : ∀ i, logHeight₁ (x i) ≤ logHeightAevalIdentity ρ (x i) + l ∧
      logHeightInProof_4 ρ ≤ 3 * (k + 1) * (logHeightAevalIdentity ρ (x i) + l) := by
    intro i
    have h := scaleInProof_6 L k ρ (x i) hρ (hx i).1
    rw [hfin] at h
    exact h
  have rangeInProof_117 : ∀ i, normFinrank_2 (heightOneSpectrum_9 ρ (x i) \ (heightOneSpectrum_7 ρ ∪ heightOneSpectrum_9 ρ x₀)) ≤
      (1 - δ) * logHeightAevalIdentity ρ (x i) + l := by
    intro i
    obtain ⟨z, hz⟩ := (hx i).2.1
    have h := hMC L N k ρ (x i) x₀ z hρ (hx i).1 hx₀ hz
    rw [hfin] at h
    exact mLeAdd_7 hA hBA hl hAddIdentity_8 h
  have h₃ : ∑ i, normFinrank_2 (heightOneSpectrum_9 ρ (x i) \ (heightOneSpectrum_7 ρ ∪ heightOneSpectrum_9 ρ x₀)) ≤ (1 - δ) * T + ((n : ℝ) + 1) * l := by
    calc _ ≤ ∑ i, ((1 - δ) * logHeightAevalIdentity ρ (x i) + l) := Finset.sum_le_sum fun i _ => rangeInProof_117 i
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hTdef]
        simp
  have h₄ : normFinrank_2 (heightOneSpectrum_7 ρ ∪ heightOneSpectrum_9 ρ x₀) ≤ |c| * (T / ((n : ℝ) + 1)) + |c| * e := by
    refine sLeSum (fun i => logHeightAevalIdentity ρ (x i)) fun i => ?_
    have h := hc L ρ (x i) x₀ hρ (hx i).1 hx₀ (hx i).2.2.1
    rw [hfin] at h
    have hNeInProof : 0 ≤ logHeightAevalIdentity ρ (x i) + e := add_nonneg (hH0 i) (Nat.cast_nonneg e)
    have := mul_le_mul_of_nonneg_right (le_abs_self c) hNeInProof
    linarith
  have h₈ : log |(discr L : ℝ)| ≤ |κ| * (3 * k + 4) * (T / ((n : ℝ) + 1)) + |κ| * ((3 * k + 4) * l + e) := by
    refine sLeSum (fun i => logHeightAevalIdentity ρ (x i)) fun i => ?_
    have h := (hx i).2.2.2
    obtain ⟨h1, h2⟩ := hAevalIdentity_5 i
    have hNeInProof : 0 ≤ logHeight₁ (x i) + logHeightInProof_4 ρ + e := by positivity
    have h3 := mul_le_mul_of_nonneg_right (le_abs_self κ) hNeInProof
    have h4 : logHeight₁ (x i) + logHeightInProof_4 ρ + e ≤ (3 * k + 4) * logHeightAevalIdentity ρ (x i) + ((3 * k + 4) * l + e) := by
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (abs_nonneg κ)
    linarith
  have h₆ : logHeightInProof_4 ρ ≤ 3 * (k + 1) * (T / ((n : ℝ) + 1)) + 3 * (k + 1) * l := by
    refine sLeSum (fun i => logHeightAevalIdentity ρ (x i)) fun i => ?_
    linarith [(hAevalIdentity_5 i).2]
  have h₇ : ∑ i, logHeight₁ (x i) ≤ T + ((n : ℝ) + 1) * l := by
    calc _ ≤ ∑ i, (logHeightAevalIdentity ρ (x i) + l) := Finset.sum_le_sum fun i _ => (hAevalIdentity_5 i).1
      _ = _ := by
        rw [Finset.sum_add_distrib, ← hTdef]
        simp
  have h₅ : logHeight (valuationLtOne_7 ρ x) ≤ logHeightInProof_4 ρ + ∑ i, logHeight₁ (x i) := by
    have h0 : valuationLtOne_7 ρ x 0 = 1 := by simpa [valuationLtOne_7] using hρ.1
    have h := hBallMembership L (valuationLtOne_7 ρ x) h0
    rw [logHeightIdentity_41] at h
    exact h
  have h₂ := unionLeSum hF ρ hρ hx₀ x fun i => (hx i).1
  have hbound := tLeAdd_2 hδ hn (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hT hl hmainImpl h₂ h₃ h₄ h₅ h₆
    h₇ h₈
  have hx0 : logHeightAevalIdentity ρ (x 0) ≤ T := Finset.single_le_sum (fun i _ => hH0 i) (Finset.mem_univ 0)
  linarith [(hAevalIdentity_5 0).1]

end Arithmetic.SuperellipticCurves
