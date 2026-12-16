module

public import P.DiophantineApplications.RationalDistanceSets.LiftCondition3

@[expose] public section

noncomputable section

namespace Corollaries.RationalDistanceSets

open NumberField Module Real MvPolynomial AbcStatement Corollaries.CharZeroTrdegCondition

private def NumberFieldFinrankCondition_370 (N k d t : ℕ) (I : Ideal (MvPolynomial (Fin N) ℚ)) (n C : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = d → ∀ e : Fin N → L, InjectiveCondition_2 e →
    AevalCondition_7 I e → ∃ G : MvPolynomial (Fin k) L, G ≠ 0 ∧ G.totalDegree ≤ n ∧ ∀ x : Fin k → L,
      (∀ i a, x i ≠ e a) → eval x G ≠ 0 →
        ∑ i, logHeightFinrank_4 (encardInProof_2 e (x i)) ≤ heightOneSpectrumValuation_10 e x +
          1 / ((t : ℝ) + 1) * logHeightFinrank_4 (elimInProof_17 e x) + (log |(discr L : ℝ)| / d + C)

private lemma NumberFieldFinrankCondition_370.mono {N k d t : ℕ} {I : Ideal (MvPolynomial (Fin N) ℚ)} {n C n' C' : ℕ}
    (h : NumberFieldFinrankCondition_370 N k d t I n C) (hn : n ≤ n') (hC : C ≤ C') : NumberFieldFinrankCondition_370 N k d t I n' C' := by
  intro L _ _ hd e he hz
  obtain ⟨G, hG0Impl, hPolynomialDvdG, hG⟩ := h L hd e he hz
  refine ⟨G, hG0Impl, hPolynomialDvdG.trans hn, fun x hx hEvalNeZero => (hG x hx hEvalNeZero).trans ?_⟩
  gcongr

private lemma elimInProof_164 {N k d t : ℕ} {I : Ideal (MvPolynomial (Fin N) ℚ)}
    (h : ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L), InjectiveCondition_2 e → ¬ AevalCondition_7 I e) :
    NumberFieldFinrankCondition_370 N k d t I 0 0 :=
  fun L _ _ _ e he hz => (h L e he hz).elim

private lemma aevalConditionIdeal {N : ℕ} {L : Type} [Field L] [CharZero L]
    {I : Ideal (MvPolynomial (Fin N) ℚ)} {f : MvPolynomial (Fin N) ℚ} {e : Fin N → L}
    (hI : AevalCondition_7 I e) (hf : aeval e f = 0) : AevalCondition_7 (I ⊔ Ideal.span {f}) e := by
  have hle : I ⊔ Ideal.span {f} ≤ RingHom.ker (aeval e : MvPolynomial (Fin N) ℚ →ₐ[ℚ] L) :=
    sup_le (fun p hp => RingHom.mem_ker.2 (hI p hp))
      ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hf))
  exact fun p hp => RingHom.mem_ker.1 (hle hp)

private lemma iLtIdeal {N : ℕ} {I : Ideal (MvPolynomial (Fin N) ℚ)}
    {f : MvPolynomial (Fin N) ℚ} (hf : f ∉ I) : I < I ⊔ Ideal.span {f} :=
  lt_of_le_of_ne le_sup_left fun h =>
    hf (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))

private lemma existsMaxTotalDegree (hPL : IdealMvPolynomialCondition_32 encardInProof_3) {N k d t : ℕ}
    {I : Ideal (MvPolynomial (Fin N) ℚ)} (hI : IsPrimeCondition_2 I)
    (ih : ∀ J, I < J → ∃ n C : ℕ, NumberFieldFinrankCondition_370 N k d t J n C) :
    ∃ n C : ℕ, NumberFieldFinrankCondition_370 N k d t I n C := by
  obtain ⟨G, C₀, ⟨μ, hμ⟩, hG⟩ := hPL N k d I hI (1 / ((t : ℝ) + 1)) (by positivity)
  obtain ⟨n, C, hJImpl⟩ := ih _ (iLtIdeal hμ)
  refine ⟨max n G.totalDegree, max C ⌈C₀⌉₊, fun L _ _ hd e he hz => ?_⟩
  by_cases hc : aeval e (G.coeff μ) = 0
  · exact (hJImpl.mono (le_max_left _ _) (le_max_left _ _)) L hd e he (aevalConditionIdeal hz hc)
  set φ := (aeval e : MvPolynomial (Fin N) ℚ →ₐ[ℚ] L).toRingHom
  refine ⟨map φ G, fun h => hc ?_, (Finset.sup_mono (support_map_subset _ _)).trans
    (le_max_right _ _), fun x hx hEvalNeZero => ?_⟩
  · simpa [coeff_map, φ] using congrArg (fun p => p.coeff μ) h
  have hle := hG L hd e x hz he hx (by rwa [derivationInProof_2, ← eval_map])
  have hC : C₀ ≤ (max C ⌈C₀⌉₊ : ℕ) :=
    (Nat.le_ceil C₀).trans (by exact_mod_cast le_max_right C ⌈C₀⌉₊)
  simp only [encardInProof_3] at hle
  linarith

private lemma existsWellFoundedGTMax (hPL : IdealMvPolynomialCondition_32 encardInProof_3) (N k d t : ℕ)
    (I : Ideal (MvPolynomial (Fin N) ℚ)) : ∃ n C : ℕ, NumberFieldFinrankCondition_370 N k d t I n C := by
  induction I using WellFoundedGT.induction with
  | _ I ih =>
  by_cases hI : IsPrimeCondition_2 I
  · exact existsMaxTotalDegree hPL hI ih
  by_cases hfg : ∃ f g, f * g ∈ I ∧ f ∉ I ∧ g ∉ I
  · obtain ⟨f, g, hfg, hf, hg⟩ := hfg
    obtain ⟨n, C, hF⟩ := ih _ (iLtIdeal hf)
    obtain ⟨n', C', hG⟩ := ih _ (iLtIdeal hg)
    refine ⟨max n n', max C C', fun L _ _ hd e he hz => ?_⟩
    have h0 : aeval e f * aeval e g = 0 := by simpa using hz _ hfg
    rcases mul_eq_zero.1 h0 with h | h
    · exact hF.mono (le_max_left _ _) (le_max_left _ _) L hd e he (aevalConditionIdeal hz h)
    · exact hG.mono (le_max_right _ _) (le_max_right _ _) L hd e he (aevalConditionIdeal hz h)
  refine ⟨0, 0, elimInProof_164 fun L _ _ e he hz => hI ⟨?_, fun a ha => ?_,
    fun a b hab h => ?_⟩⟩
  · refine Ideal.isPrime_iff.2 ⟨fun htop => ?_, fun {f g} h => ?_⟩
    · simpa using hz 1 (htop ▸ Submodule.mem_top)
    · by_contra! hNeInProof
      exact hfg ⟨f, g, h, hNeInProof⟩
  · exact he.2 a (by simpa using hz _ ha)
  · exact he.1.ne hab (sub_eq_zero.1 (by simpa using hz _ h))

theorem idealMemBot : EncardCondition_3 := by
  intro hPL N k d t
  obtain ⟨n, C, h⟩ := existsWellFoundedGTMax hPL N k d t ⊥
  exact ⟨n, C, fun L _ _ hd e he => h L hd e he fun p hp => by simp [Ideal.mem_bot.1 hp]⟩

end Corollaries.RationalDistanceSets
