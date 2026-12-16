import P.TranscendenceValuations.SmoothHypersurfaceCharts.Count2
import P.ShafarevichVarieties.ReductionOfIdeals.ProjectiveVarieties

set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces ProjectiveVarieties.D

namespace ProjectiveVarieties.K

theorem framesInProof_12.frames (aevalMemSubmodule_2 : CharZeroAdjoinCondition_2) : CharZeroMvPolynomialCondition_31 fun K _ _ _ _ _ _ _ x ψ τ _ => ∃ (M : ℕ) (f : K), f ≠ 0 ∧
    ∀ O : ValuationSubring K, Over ℚ O → ∃ ρ, Frame ℚ O {z | ValuationCondition ψ O x → O.valuation z = 1} τ ρ ∧
      ∀ i, f * ackMembership τ i * ρ ^ M ∈ O := by
  intro K ι _ _ _ s p m x ψ τ π top algebraicIndependentElim hAlgebraMapNeZero_2 fr
  have hT : ∀ O : ValuationSubring K, Over ℚ O → ((∃ T ∈ (fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) ''
      {l | aeval x (ψ l) ≠ 0}, T ⊆ O) ↔ ValuationCondition ψ O x) := by
    refine fun O pMemIdeal => ⟨?_, fun ⟨h, l, e⟩ => ⟨_, ⟨l, fun z => ?_, rfl⟩, Set.insert_subset ?_ (Set.range_subset_iff.2 h)⟩⟩
    · rintro ⟨_, ⟨l, n, rfl⟩, h⟩
      have m : ∀ i, x i ∈ O := fun i => h (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
      have a : ∀ P : MvPolynomial ι ℚ, aeval x P ∈ O := fun P => by
        induction P using MvPolynomial.induction_on with
        | C c => rw [aeval_C]; exact pMemIdeal c
        | add p q hp hq => rw [map_add]; exact O.add_mem _ _ hp hq
        | mul_X p i hp => rw [map_mul, aeval_X]; exact O.mul_mem _ _ hp (m i)
      have b := (O.valuation_le_one_iff _).2 (h (Set.mem_insert _ _))
      rw [map_inv₀, inv_le_one₀ (O.valuation.pos_iff.2 n)] at b
      exact ⟨m, l, le_antisymm ((O.valuation_le_one_iff _).2 (a _)) b⟩
    · rw [z, map_zero] at e
      exact zero_ne_one e
    · exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀, e, inv_one])
  obtain ⟨M, f, pairIdentity, h⟩ := aevalMemSubmodule_2 K p m _ τ π (IntermediateField.fg_def.2 ⟨_, Set.finite_range x, top⟩)
    ((Set.toFinite {l | aeval x (ψ l) ≠ 0}).image fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) (by
      rintro _ ⟨l, -, rfl⟩
      exact ⟨(Set.finite_range x).insert _, top_unique (top.ge.trans
        (IntermediateField.adjoin.mono _ _ _ (Set.subset_insert _ _)))⟩) algebraicIndependentElim hAlgebraMapNeZero_2 fun O pMemIdeal => by
      simpa only [hT O pMemIdeal, ValuationCondition] using fr O pMemIdeal
  exact ⟨M, f, pairIdentity, fun O pMemIdeal => by simpa only [hT O pMemIdeal] using h O pMemIdeal⟩

theorem topPairIdentity (aevalMemSubmodule_2 : CharZeroAdjoinCondition_2) (fpImpl : ProjectiveVarietiesCondition_18) : ProjectiveVarietiesCondition_16 := by
  intro K ι _ _ _ s p m x ψ τ π top algebraicIndependentElim hAlgebraMapNeZero_2 fr
  obtain ⟨M, f, pairIdentity, h⟩ := framesInProof_12.frames aevalMemSubmodule_2 K ι s p m x ψ τ π top algebraicIndependentElim hAlgebraMapNeZero_2 fr
  exact fpImpl K ι s p M x ψ τ f top algebraicIndependentElim pairIdentity h

theorem topAeval (aevalMemSubmodule_2 : CharZeroAdjoinCondition_2) (baseSuppIdentity : CharZeroMvPolynomialCondition_9) : B.MvPolynomialAevalCondition_21 := by
  intro K ι _ _ _ s p m x ψ τ π top algebraicIndependentElim hAlgebraMapNeZero_2 fr u₀ w r hw
  by_cases c : ∃ l, aeval x (ψ l) ≠ 0
  swap
  · refine ⟨1, 0, by simp, fun F _ _ y M _ M0 on _ good => ?_⟩
    obtain ⟨-, l, e⟩ := good ⊤ (le_antisymm ((ValuationSubring.valuation_le_one_iff ⊤ (M : F)).2 trivial) (by
      have := (ValuationSubring.valuation_le_one_iff ⊤ (M : F)⁻¹).2 trivial
      rwa [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 (Nat.cast_ne_zero.2 M0.ne'))] at this))
    rw [on _ (not_not.1 fun n => c ⟨l, n⟩), map_zero] at e
    exact absurd e zero_ne_one
  obtain ⟨M, f, pairIdentity, h⟩ := framesInProof_12.frames aevalMemSubmodule_2 K ι s p m x ψ τ π top algebraicIndependentElim hAlgebraMapNeZero_2 fr
  obtain ⟨u, w', u0, hw', hb⟩ := baseSuppIdentity K ι s p M x ψ τ f top c algebraicIndependentElim pairIdentity h
  obtain ⟨c, hb⟩ := hb r
  refine ⟨u, c, u0, fun F _ _ y N hr inlInr_2 on ne good a => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at ne
  have e := on (w a * u - w' a * u₀) (by rw [map_sub, map_mul, map_mul, hw, hw']; ring)
  rw [map_sub, map_mul, map_mul, sub_eq_zero, ← div_eq_div_iff ne.2 ne.1] at e
  exact e ▸ hb F y N hr inlInr_2 on ne.1 good a

theorem topLeAddOfNonnegRight (h : B.MvPolynomialAevalCondition_21) : MvPolynomialAevalCondition_24 := by
  intro K ι _ _ _ s p m x ψ τ π top algebraicIndependentElim hAlgebraMapNeZero_2 fr u₀ w r j hw
  obtain ⟨u, c, u0, hb⟩ := h K ι s p m x ψ τ π top algebraicIndependentElim hAlgebraMapNeZero_2 fr u₀ w r hw
  exact ⟨u, c, u0, fun F _ _ y M a b d e g i => (hb F y M a b d e g i).trans (le_add_of_nonneg_right
    (div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) (by positivity)))⟩

end ProjectiveVarieties.K
