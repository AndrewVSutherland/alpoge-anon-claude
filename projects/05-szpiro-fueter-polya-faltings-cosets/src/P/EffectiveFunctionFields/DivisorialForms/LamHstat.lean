module
public import P.EffectiveFaltingsCosets.EffectiveCosetList.GPointConditionCondition
public import P.EffectiveFunctionFields.DivisorialForms.AlgebraicIndependentGtAlgOfSize
public import P.EffectiveFunctionFields.DivisorialForms.MvPolynomial3
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.InrLeLog
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.LogHeightLeFinrank

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm

private theorem powBoundInProof_38 {G G' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') {c b b' : ℕ} (hc : c ≤ 99) (hb : b ≤ b') :
    G^[c] b ≤ G' b' := by
  obtain ⟨filterInProof_55, hj⟩ := hJImpl
  obtain ⟨-, -, -, hmono, -, -, -, -, hHmonoArithmetic_2, -⟩ := Arithmetic.V.EffectiveForm.iterateSuccPos G filterInProof_55
  calc G^[c] b ≤ G^[99 ^ 1] b' := hmono _ _ _ _ (by simpa using hc) hb
    _ ≤ jump G b' := hHmonoArithmetic_2 1 (by norm_num) b'
    _ ≤ G' b' := by simpa using hj b'

private theorem algOfSizeEmptyElim {τ C : Type} [CommRing C] {e : ℕ} (u : τ → C) {t : C}
    (ht : Exceptional e fun _ : Unit => t) : AlgOfSize e u t := by
  obtain ⟨H, hH0, boundedDegree_138, hHt⟩ := ht
  have hAevalIdentity_4 := (Arithmetic.V.EffectiveForm.boundedDegree_2 Unit (Option τ) e 0 H H).2.2.2.2.2.2.2.2.2.1
  refine ⟨rename (fun _ => (none : Option τ)) H, ?_, hAevalIdentity_4 boundedDegree_138 _, ?_⟩
  · exact fun h => hH0 (rename_injective _ (fun _ _ _ => rfl) (h.trans (map_zero _).symm))
  · rw [aeval_rename]; exact hHt

private theorem algOfSize {τ C : Type} [CommRing C] {e e' : ℕ} (u : τ → C) {t : C} (he : e ≤ e')
    (ht : AlgOfSize e u t) : AlgOfSize e' u t := by
  obtain ⟨H, hH0, boundedDegree_138, hHt⟩ := ht
  exact ⟨H, hH0, (Arithmetic.V.EffectiveForm.boundedDegree_2 _ τ e e' H H).1 he boundedDegree_138, hHt⟩

private theorem exceptionalGtAlgebraMap {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {e : ℕ} {t : A}
    (ht : Exceptional e fun _ : Unit => t) : Exceptional e fun _ : Unit => algebraMap A B t := by
  obtain ⟨H, hH0, boundedDegree_138, hHt⟩ := ht
  refine ⟨H, hH0, boundedDegree_138, ?_⟩
  have : (fun _ : Unit => algebraMap A B t) = algebraMap A B ∘ fun _ : Unit => t := rfl
  rw [this, MvPolynomial.aeval_algebraMap_apply, hHt, map_zero]

theorem lamHstat : GPointConditionCondition := by
  intro G G' hJImpl hT S g θ hS C _ _ _ _ _ a N p u n o y lam w hN hg hu hyuImpl hlam hy hstat W
  classical
  have filterInProof_55 := hJImpl.1
  obtain ⟨-, -, -, hmono, hHmonoArithmetic, -⟩ := Arithmetic.V.EffectiveForm.iterateSuccPos G filterInProof_55
  have hS' := hS
  obtain ⟨_, hD, -⟩ := hS'
  obtain ⟨-, ⟨μ, hμ0, arithmeticEffectiveForm_60, hHbasis_15⟩, -, hr, -, hLe_66, -⟩ := hD
  have hWfImpl : W = GPointConditionCondition.finsuppMembership θ lam y := rfl
  have hCardEqHbound : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) =
      p * S.ω.g + N * (S.r + 1) + 1 := by
    simp [Fintype.card_option, Fintype.card_sum, Fintype.card_prod]
  have h2 : g + 2 ≤ G^[1] g := by
    have := (filterInProof_55.2 g)
    have h' : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    simpa using h'.trans this
  have memComplSingletonIff_2 : (g + 2) * (g + 2) ≤ G^[2] g := (hHmonoArithmetic 1 g _ _ h2 h2).2.1
  have hValueEqZero_50 : (g + 2) * (g + 2) * (g + 2) ≤ G^[3] g :=
    (hHmonoArithmetic 2 g _ _ memComplSingletonIff_2 ((hmono 1 2 g g (by norm_num) le_rfl).trans' h2)).2.1
  set m₀ := G^[3] g with hm₀
  have hgm₀ : g ≤ m₀ := (hmono 0 3 g g (by norm_num) le_rfl)
  have hcard : a + Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 1 ≤ m₀ := by
    rw [hCardEqHbound]
    refine le_trans ?_ hValueEqZero_50
    have hp : p ≤ g := by omega
    have hN' : N ≤ g := by omega
    have ha : a ≤ g := by omega
    have h1 : p * S.ω.g ≤ g * g := Nat.mul_le_mul hp hLe_66
    have h3 : N * (S.r + 1) ≤ g * g := Nat.mul_le_mul hN' hr
    nlinarith
  have hW : ∀ i, AlgOfSize m₀ u (W i) := by
    intro i
    refine algOfSize u hgm₀ ?_
    rcases i with _ | i | symInProof
    · exact algOfSizeEmptyElim u (exceptionalGtAlgebraMap (B := C) ⟨μ, hμ0, arithmeticEffectiveForm_60, hHbasis_15⟩)
    · exact algOfSizeEmptyElim u (exceptionalGtAlgebraMap (B := C) (hlam i))
    · exact hyuImpl symInProof
  obtain ⟨T₀, hind, heightLeFinrank⟩ := GPointConditionCondition.algebraicIndependentGtAlgOfSize_2 hT.1 u hu W m₀ hcard hW
  have hST : ∀ {F : Type} [Field F] [NumberField F] (T : Finset (FinitePlace F)),
      0 ≤ ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
    fun T => Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
  have hdisc : ∀ (F : Type) [Field F] [NumberField F], 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
    intro F _ _
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      have := Int.one_le_abs (NumberField.discr_ne_zero F)
      exact_mod_cast this
    linarith [Real.log_nonneg h1]
  have hAddBound_27 : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ≤ m₀ := by omega
  by_cases hNeInProof : T₀.Nonempty
  ·
    have hcardImpl : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ≤ G m₀ :=
      (by omega : _ ≤ m₀).trans (hmono 0 1 m₀ m₀ (by norm_num) le_rfl)
    have hgm : g ≤ G m₀ := hgm₀.trans (hmono 0 1 m₀ m₀ (by norm_num) le_rfl)
    obtain ⟨h, hb, listHeightLog, hbdImpl⟩ := GPointConditionCondition.inrLeLog filterInProof_55 hT S g θ hS C N p n o y lam w
      hN hlam hy hstat (G m₀) hgm hcardImpl T₀ hNeInProof hind heightLeFinrank
    have e1 : G^[90] (G m₀) = G^[94] g := by
      rw [hm₀, ← Function.iterate_succ_apply' G, ← Function.iterate_add_apply]
    have hA : G^[90] (G m₀) ≤ G' g := by rw [e1]; exact powBoundInProof_38 hJImpl (by norm_num) le_rfl
    refine ⟨h, (Arithmetic.V.EffectiveForm.boundedDegree_2 _ ℤ _ _ h h).1 hA hb, listHeightLog, ?_⟩
    intro F _ _ x hx hxh T hTi
    have hbd' := hbdImpl F x hx hxh T hTi
    have hB : G^[90] (G m₀ + finrank ℚ F) ≤ G' (g + finrank ℚ F) := by
      have h4 : G m₀ ≤ G^[4] (g + finrank ℚ F) := by
        rw [hm₀, ← Function.iterate_succ_apply' G]; exact hmono 4 4 _ _ le_rfl (by omega)
      have hd : finrank ℚ F ≤ G^[4] (g + finrank ℚ F) := hmono 0 4 _ _ (by norm_num) (Nat.le_add_left _ _)
      have h5 := (hHmonoArithmetic 4 _ _ _ h4 hd).1
      calc G^[90] (G m₀ + finrank ℚ F) ≤ G^[90] (G^[5] (g + finrank ℚ F)) := hmono 90 90 _ _ le_rfl h5
        _ = G^[95] (g + finrank ℚ F) := (Function.iterate_add_apply G 90 5 _).symm
        _ ≤ G' (g + finrank ℚ F) := powBoundInProof_38 hJImpl (by norm_num) le_rfl
    have h1 : ((G^[90] (G m₀) : ℕ) : ℝ) * ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
        (G' g : ℝ) * ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (hST T)
    have h2 : ((G^[90] (G m₀ + finrank ℚ F) : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
        (G' (g + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (by linarith [hdisc F])
    linarith
  ·
    rw [Finset.not_nonempty_iff_eq_empty] at hNeInProof
    subst hNeInProof
    refine ⟨1, ?_, by simp, ?_⟩
    · have h1 := (Arithmetic.V.EffectiveForm.boundedDegree_2 (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ (G' g) 0
        0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
      simpa using h1
    intro F _ _ x hx _ T _
    have hx1 : ∀ i, logHeight₁ (x i) ≤ 2 * ((G m₀ : ℝ) + 1) * finrank ℚ F := by
      intro i
      obtain ⟨H, hH0, boundedDegree_138, hHt⟩ := heightLeFinrank i
      have hinj : Function.Injective fun _ : Option (↥(∅ : Finset (Option ((Fin p × Fin S.ω.g) ⊕
          (Fin N × Fin (S.r + 1)))))) => () := by
        intro a b _
        rcases a with _ | ⟨t, ht⟩
        · rcases b with _ | ⟨t', ht'⟩
          · rfl
          · simp at ht'
        · simp at ht
      set μ' : MvPolynomial Unit ℤ := rename (fun _ => ()) H
      have hRenameInjectiveDistinct : μ' ≠ 0 := fun h0 => hH0 (rename_injective _ hinj (h0.trans (map_zero _).symm))
      have hBoundedDegreeEqArithmetic : Bounded (G m₀) μ' := (Arithmetic.V.EffectiveForm.boundedDegree_2 _ Unit _ 0 H H).2.2.2.2.2.2.2.2.2.1 boundedDegree_138 _
      have hAevalIdentity_212 : aeval (fun _ : Unit => W i) μ' = 0 := by
        rw [aeval_rename]
        have hfunImpl : ((fun _ : Unit => W i) ∘ fun _ => ()) = fun o : Option (↥(∅ : Finset (Option
            ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))) => o.elim (W i) fun t => W t := by
          funext a
          rcases a with _ | ⟨t, ht⟩
          · rfl
          · simp at ht
        rw [hfunImpl]; exact hHt
      have hAevalIdentity_194 : aeval (fun _ : Unit => x i) μ' = 0 := by
        have h := hx (rename (fun _ => i) μ') (by rw [aeval_rename]; exact hAevalIdentity_212)
        rwa [aeval_rename] at h
      exact Corollaries.GeneratedCotangent.AevalMvPowerSeriesTheory.logHeightLeFinrank_12 μ' hRenameInjectiveDistinct hBoundedDegreeEqArithmetic (x i) hAevalIdentity_194
    set b := g + finrank ℚ F
    set ι₀ := Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))
    have hnatImpl : Fintype.card ι₀ * (2 * (G m₀ + 1) * finrank ℚ F) ≤ G' b := by
      have hc : Fintype.card ι₀ ≤ G^[3] b := hAddBound_27.trans (hmono 3 3 _ _ le_rfl (by omega))
      have hm : m₀ ≤ G^[3] b := hmono 3 3 _ _ le_rfl (by omega)
      have monicInProof_33 : G m₀ ≤ G^[4] b := (hHmonoArithmetic 3 b _ _ hm hm).2.2.2.2.2
      have h1 : 1 ≤ G^[4] b := (hmono 0 4 _ _ (by norm_num) le_rfl).trans' (by simp [b]; omega)
      have hd : finrank ℚ F ≤ G^[6] b := hmono 0 6 _ _ (by norm_num) (Nat.le_add_left _ _)
      have s1 := (hHmonoArithmetic 4 b _ _ monicInProof_33 h1).1
      have s2 := (hHmonoArithmetic 5 b _ _ s1 s1).1
      have s2' : 2 * (G m₀ + 1) ≤ G^[6] b := by rw [two_mul]; exact s2
      have s3Impl := (hHmonoArithmetic 6 b _ _ s2' hd).2.1
      have hc7 : Fintype.card ι₀ ≤ G^[7] b := hc.trans (hmono 3 7 _ _ (by norm_num) le_rfl)
      have s4Impl := (hHmonoArithmetic 7 b _ _ hc7 s3Impl).2.1
      exact s4Impl.trans (powBoundInProof_38 hJImpl (by norm_num) le_rfl)
    calc _ ≤ ∑ _i : ι₀, 2 * ((G m₀ : ℝ) + 1) * finrank ℚ F := Finset.sum_le_sum fun i _ => hx1 i
      _ = ((Fintype.card ι₀ * (2 * (G m₀ + 1) * finrank ℚ F) : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; push_cast; ring
      _ ≤ (G' b : ℝ) := by exact_mod_cast hnatImpl
      _ ≤ G' b * (1 + Real.log |(discr F : ℝ)|) := le_mul_of_one_le_right (Nat.cast_nonneg _) (hdisc F)
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (hST T))

end Corollaries.LogCotangent
