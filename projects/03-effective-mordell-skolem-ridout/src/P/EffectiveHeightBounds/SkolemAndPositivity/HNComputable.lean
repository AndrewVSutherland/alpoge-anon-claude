import P.EffectiveHeightBounds.SkolemAndPositivity.HformFactorialPos
import P.EffectiveHeightBounds.SkolemAndPositivity.RangeFoldr

namespace Arithmetic.Roth.Positivity

open Arithmetic.Roth.Subspace Polynomial

theorem idealHN : ComputableConditionClassDichotomy := by
  rintro boundsInProof ⟨AnalyticAtCondition_3, hNsImpl, computableCondition_150⟩ ⟨idealInProof_8, W, hNl, hW, computableCondition_149⟩ ⟨N', hN', computableCondition_151⟩
  have hN : Computable₂ fun k H => max (AnalyticAtCondition_3 k H) (idealInProof_8 k H) := Primrec.nat_max.to_comp.comp₂ hNsImpl hNl
  refine ⟨fun k H => max (AnalyticAtCondition_3 k H) (idealInProof_8 k H),
    fun k H => max (max (AnalyticAtCondition_3 k H) (idealInProof_8 k H) + W k H) (N' (max (AnalyticAtCondition_3 k H) (idealInProof_8 k H), k, H)), hN, ?_, ?_⟩
  · have hComputableIdentity_7 : Computable₂ fun k H => N' (max (AnalyticAtCondition_3 k H) (idealInProof_8 k H), k, H) :=
      hN'.comp (Computable.pair hN (Computable.pair Computable.fst Computable.snd))
    exact Primrec.nat_max.to_comp.comp₂ (Primrec.nat_add.to_comp.comp₂ hN hW) hComputableIdentity_7
  intro k H a u hu r hr s β Q hf hs hT
  by_cases hSt : IsStableClass β Q
  · exact Or.inl fun m hm => computableCondition_150 k H a u hu r hr s β Q hf hSt m (le_trans (le_max_left _ _) hm)
  by_cases hDifferentiableOnStrictBound : IsOscillatingClass β Q
  · refine Or.inr ⟨?_, fun M => ?_⟩
    · obtain ⟨m, hm1, hm2Impl, hMBound⟩ :=
        computableCondition_149 k H a u hu r hr s β Q hf hDifferentiableOnStrictBound (max (AnalyticAtCondition_3 k H) (idealInProof_8 k H)) (le_max_right _ _)
      exact ⟨m, hm1, le_trans hm2Impl.le (le_max_left _ _), hMBound⟩
    · obtain ⟨m, hm1, -, hMBound⟩ := computableCondition_149 k H a u hu r hr s β Q hf hDifferentiableOnStrictBound (max M (idealInProof_8 k H))
        (le_max_right _ _)
      exact ⟨m, le_trans (le_max_left _ _) hm1, hMBound⟩
  obtain ⟨h6Impl, h7⟩ := boundsInProof k H a u hu r hr s β Q hf hs hSt hDifferentiableOnStrictBound
  have hD : dominantCount β Q = 6 ∧ ¬IsCriticalClass 7 β Q := by
    rcases hT with h | h | h | h | h
    · exact absurd h hSt
    · exact absurd h hDifferentiableOnStrictBound
    · omega
    · exact absurd h h7
    · exact h
  refine Or.inr ⟨?_, fun M => ?_⟩
  · obtain ⟨m, hm1, hm2Impl, hMBound⟩ :=
      computableCondition_151 (max (AnalyticAtCondition_3 k H) (idealInProof_8 k H)) k H a u hu r hr s β Q hf hD.1 hD.2 hSt
    exact ⟨m, hm1, le_trans hm2Impl (le_max_right _ _), hMBound⟩
  · obtain ⟨m, hm1, -, hMBound⟩ := computableCondition_151 M k H a u hu r hr s β Q hf hD.1 hD.2 hSt
    exact ⟨m, hm1, hMBound⟩

theorem initLeListRecurrence {P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop}
    {N N' : ℕ → ℕ → ℕ} (hD : ClassDichotomyWith P N N') {a init : List ℤ} (hl : IsRecList a init)
    (hP : ClassesSatisfy P a.length (listRecurrence a init)) {r : ℕ}
    (hr : r < skolemPeriod a.length) :
    (∀ q, N a.length (initNatAbs a init) ≤ q →
        0 ≤ listRecurrence a init (skolemPeriod a.length * q + r)) ∨
      ((∃ q, N a.length (initNatAbs a init) ≤ q ∧ q ≤ N' a.length (initNatAbs a init) ∧
          listRecurrence a init (skolemPeriod a.length * q + r) < 0) ∧
        ∀ M, ∃ q, M ≤ q ∧ listRecurrence a init (skolemPeriod a.length * q + r) < 0) := by
  have hu := initEqZeroOrPos a init hl
  obtain ⟨s, β, Q, hf, -⟩ := hformFactorialPos _ _ _ _ hu r hr
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine Or.inl fun q _ => ?_
    have h0 : (listRecurrence a init (skolemPeriod a.length * q + r) : ℂ) = 0 := by
      rw [hf.2.2.2 q]
      simp [expPolySum]
    have h0Impl : listRecurrence a init (skolemPeriod a.length * q + r) = 0 := by exact_mod_cast h0
    omega
  · exact hD _ _ _ _ hu r hr s β Q hf hs (hP r hr s β Q hf hs)

theorem hNComputable : ClassDichotomyEffectivePositivity := by
  intro P ⟨N, N', hN, hN', hD⟩
  have hk : Computable fun p : List ℤ × List ℤ => p.1.length :=
    Computable.list_length.comp Computable.fst
  have hH : Computable fun p : List ℤ × List ℤ => initNatAbs p.1 p.2 :=
    primrecGt_2.to_comp
  have hL : Computable fun p : List ℤ × List ℤ => skolemPeriod p.1.length :=
    (computableComputableGt (fun _ _ _ => 0) (fun _ _ => 0) (Computable.const 0)
      (Computable.const 0)).1.comp hk
  have hNBound_5 : Computable fun p : List ℤ × List ℤ => N p.1.length (initNatAbs p.1 p.2) :=
    hN.comp hk hH
  have hCoeffEqBind : Computable fun p : List ℤ × List ℤ => N' p.1.length (initNatAbs p.1 p.2) + 1 :=
    Primrec.nat_add.to_comp.comp (hN'.comp hk hH) (Computable.const 1)
  have hComputableIdentity_4 : Computable₂ fun (p : List ℤ × List ℤ) (b : ℕ × ℕ) => rangeFoldr p b.1 b.2 :=
    primrecGtRangeFoldr.to_comp
  have hlo : Computable fun p : List ℤ × List ℤ =>
      skolemPeriod p.1.length * N p.1.length (initNatAbs p.1 p.2) :=
    Primrec.nat_mul.to_comp.comp hL hNBound_5
  have hhi : Computable fun p : List ℤ × List ℤ =>
      skolemPeriod p.1.length * (N' p.1.length (initNatAbs p.1 p.2) + 1) :=
    Primrec.nat_mul.to_comp.comp hL hCoeffEqBind
  have hmax : Computable fun p : List ℤ × List ℤ => skolemPeriod p.1.length *
      max (N p.1.length (initNatAbs p.1 p.2)) (N' p.1.length (initNatAbs p.1 p.2) + 1) :=
    Primrec.nat_mul.to_comp.comp hL (Primrec.nat_max.to_comp.comp hNBound_5 hCoeffEqBind)
  constructor
  · refine ⟨_, hComputableIdentity_4.comp Computable.id ((Computable.const 0).pair hmax), ?_⟩
    intro a init hl hP
    dsimp only [id]
    rw [listRecurrenceNonneg]
    refine ⟨fun h m => ?_, fun h m _ _ => h m⟩
    have hclImpl := fun r (hr : r < skolemPeriod a.length) =>
      initLeListRecurrence hD hl hP hr
    set L := skolemPeriod a.length
    set K := N a.length (initNatAbs a init)
    set K' := N' a.length (initNatAbs a init)
    have hL0Impl : 0 < L := Nat.factorial_pos _
    have hm : L * (m / L) + m % L = m := Nat.div_add_mod m L
    have hr : m % L < L := Nat.mod_lt m hL0Impl
    have coefficientNormInProof : L * K ≤ L * max K (K' + 1) := Nat.mul_le_mul_left L (le_max_left _ _)
    have hT2Impl : L * (K' + 1) ≤ L * max K (K' + 1) := Nat.mul_le_mul_left L (le_max_right _ _)
    refine le_of_not_gt fun hneg => ?_
    rcases hclImpl _ hr with h1 | ⟨⟨q, -, hq, hq'⟩, -⟩
    · by_cases hq : K ≤ m / L
      · have := h1 (m / L) hq
        rw [hm] at this
        exact absurd hneg (not_lt.2 this)
      · have hlt : m / L + 1 ≤ K := by omega
        have h3 : L * (m / L + 1) ≤ L * K := Nat.mul_le_mul_left L hlt
        rw [mul_add_one] at h3
        exact absurd hneg (not_lt.2 (h m (Nat.zero_le _) (by omega)))
    · have h3 : L * (q + 1) ≤ L * (K' + 1) := Nat.mul_le_mul_left L (by omega)
      rw [mul_add_one] at h3
      exact absurd hq' (not_lt.2 (h _ (Nat.zero_le _) (by omega)))
  · refine ⟨_, hComputableIdentity_4.comp Computable.id (hlo.pair hhi), ?_⟩
    intro a init hl hP
    dsimp only [id]
    rw [listRecurrenceNonneg, Filter.eventually_atTop]
    have hclImpl := fun r (hr : r < skolemPeriod a.length) =>
      initLeListRecurrence hD hl hP hr
    set L := skolemPeriod a.length
    set K := N a.length (initNatAbs a init)
    set K' := N' a.length (initNatAbs a init)
    have hL0Impl : 0 < L := Nat.factorial_pos _
    constructor
    · intro h
      refine ⟨L * K, fun m hMinpolyIdentity => ?_⟩
      have hm : L * (m / L) + m % L = m := Nat.div_add_mod m L
      have hr : m % L < L := Nat.mod_lt m hL0Impl
      have hq : K ≤ m / L := (Nat.le_div_iff_mul_le hL0Impl).2 (by rw [Nat.mul_comm]; exact hMinpolyIdentity)
      rcases hclImpl _ hr with h1 | ⟨⟨q, hIrreducibleIdentity, hq, hq'⟩, -⟩
      · have := h1 (m / L) hq
        rwa [hm] at this
      · have h3 : L * (q + 1) ≤ L * (K' + 1) := Nat.mul_le_mul_left L (by omega)
        have h4 : L * K ≤ L * q := Nat.mul_le_mul_left L hIrreducibleIdentity
        rw [mul_add_one] at h3
        exact absurd hq' (not_lt.2 (h _ (by omega) (by omega)))
    · rintro ⟨M0, hM0Impl⟩ m hm1 _
      have hm : L * (m / L) + m % L = m := Nat.div_add_mod m L
      have hr : m % L < L := Nat.mod_lt m hL0Impl
      have hq : K ≤ m / L := (Nat.le_div_iff_mul_le hL0Impl).2 (by rw [Nat.mul_comm]; exact hm1)
      rcases hclImpl _ hr with h1 | ⟨-, h2⟩
      · have := h1 (m / L) hq
        rwa [hm] at this
      · obtain ⟨q, hq1Impl, hq2Impl⟩ := h2 M0
        have h4 : q ≤ L * q := Nat.le_mul_of_pos_left q hL0Impl
        exact absurd hq2Impl (not_lt.2 (hM0Impl _ (by omega)))

end Arithmetic.Roth.Positivity
