import P.DiophantineApplications.TwoAdicOcticApproximation.TwoNotation

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers.RealDepData
variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [ValuationTacticClass K t]
  (C : RealDepData K t) {k : ℕ} {f f' f'' g : subringInProof_32 K t}
include C
theorem nonnegativeLtOne_2 (hf : subgroupEquiv k f) (h : ∀ (R : KillingFormToSubmoduleCondition K t) v, R.ρ v f ≠ 0) (hg : subgroupEquiv k g) : ∃ c, addSubgroupLam c ∧ pairedWronskianRatio c ≤ pairedWronskianRatio g ∧
    ∀ π s d, addSubgroupLam π → π ≠ 0 → g - c * f = π * s → addSubgroupLam d → pairedWronskianRatio (s - d * f) < 1 → pairedWronskianRatio s < 1 := by
  obtain ⟨R, -⟩ := C.red [] trivial
  obtain ⟨c, hc, ho⟩ := opt C.h2 C.spec R (fun _ : Fin 1 => f) (fun _ => hf) R.root (fun a _ e i => by
    rw [Fin.sum_univ_one] at e
    rw [Subsingleton.elim i 0]; exact (mul_eq_zero.1 e).resolve_right (h R _)) hg
  exact ⟨c 0, (hc 0).1, (hc 0).2, fun π s d a1 a2 a3 a4Impl ackBound_2 => ho π s (fun _ => d) a1 a2
    (by rwa [Fin.sum_univ_one]) (fun _ => a4Impl) (by rwa [Fin.sum_univ_one])⟩
theorem nonnegativeStrictBound_3 (hf : subgroupEquiv k f) (hf' : subgroupEquiv k f') (h : ∀ (R : KillingFormToSubmoduleCondition K t) v, ∀ a ∈ (R.G v).C, ∀ b ∈ (R.G v).C,
    a * R.ρ v f + b * R.ρ v f' = 0 → a = 0 ∧ b = 0) (hg : subgroupEquiv k g) : ∃ c c', addSubgroupLam c ∧ addSubgroupLam c' ∧ pairedWronskianRatio c ≤ pairedWronskianRatio g ∧ pairedWronskianRatio c' ≤ pairedWronskianRatio g ∧
    ∀ π s d d', addSubgroupLam π → π ≠ 0 → g - (c * f + c' * f') = π * s → addSubgroupLam d → addSubgroupLam d' → pairedWronskianRatio (s - (d * f + d' * f')) < 1 →
      pairedWronskianRatio s < 1 := by
  obtain ⟨R, -⟩ := C.red [] trivial
  obtain ⟨c, hc, ho⟩ := opt C.h2 C.spec R ![f, f'] (Fin.forall_fin_two.2 ⟨hf, hf'⟩) R.root (fun a m e => by
    rw [Fin.sum_univ_two] at e
    exact Fin.forall_fin_two.2 (h R _ _ (m 0) _ (m 1) e)) hg
  exact ⟨c 0, c 1, (hc 0).1, (hc 1).1, (hc 0).2, (hc 1).2, fun π s d d' a1 a2 a3 a4Impl ackBound_2 ackBound_3 => ho π s ![d, d'] a1 a2
    (by rw [Fin.sum_univ_two]; exact a3) (Fin.forall_fin_two.2 ⟨a4Impl, ackBound_2⟩) (by rw [Fin.sum_univ_two]; exact ackBound_3)⟩
theorem nonnegativeLtOne_3 (hf : subgroupEquiv k f) (hf' : subgroupEquiv k f') (hf'' : subgroupEquiv k f'') (h : ∀ (R : KillingFormToSubmoduleCondition K t) v, ∀ a ∈ (R.G v).C,
    ∀ b ∈ (R.G v).C, ∀ c ∈ (R.G v).C, a * R.ρ v f + b * R.ρ v f' + c * R.ρ v f'' = 0 → a = 0 ∧ b = 0 ∧ c = 0)
    (hg : subgroupEquiv k g) : ∃ c c' c'', addSubgroupLam c ∧ addSubgroupLam c' ∧ addSubgroupLam c'' ∧ pairedWronskianRatio c ≤ pairedWronskianRatio g ∧ pairedWronskianRatio c' ≤ pairedWronskianRatio g ∧ pairedWronskianRatio c'' ≤ pairedWronskianRatio g ∧
    ∀ π s d d' d'', addSubgroupLam π → π ≠ 0 → g - (c * f + c' * f' + c'' * f'') = π * s → addSubgroupLam d → addSubgroupLam d' → addSubgroupLam d'' →
      pairedWronskianRatio (s - (d * f + d' * f' + d'' * f'')) < 1 → pairedWronskianRatio s < 1 := by
  obtain ⟨R, -⟩ := C.red [] trivial
  have three : ∀ {P : Fin 3 → Prop}, P 0 ∧ P 1 ∧ P 2 → ∀ i, P i := fun ⟨a, b, c⟩ i => by
    fin_cases i
    exacts [a, b, c]
  obtain ⟨c, hc, ho⟩ := opt C.h2 C.spec R ![f, f', f''] (three ⟨hf, hf', hf''⟩) R.root (fun a m e => by
    rw [Fin.sum_univ_three] at e
    exact three (h R _ _ (m 0) _ (m 1) _ (m 2) e)) hg
  exact ⟨c 0, c 1, c 2, (hc 0).1, (hc 1).1, (hc 2).1, (hc 0).2, (hc 1).2, (hc 2).2,
    fun π s d d' d'' a1 a2 a3 a4Impl ackBound_2 ackBound_3 a7 => ho π s ![d, d', d''] a1 a2 (by rw [Fin.sum_univ_three]; exact a3)
      (three ⟨a4Impl, ackBound_2, ackBound_3⟩) (by rw [Fin.sum_univ_three]; exact a7)⟩
end Arithmetic.TwoAdicEighthPowers.RealDepData
