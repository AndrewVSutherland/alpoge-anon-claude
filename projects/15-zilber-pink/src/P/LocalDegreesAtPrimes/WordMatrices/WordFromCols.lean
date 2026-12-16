module

public import P.LocalDegreesAtPrimes.WordMatrices.Below

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace SubMatrixWordWordData
open ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} {σ : UltrafilterFilterAtTopExpNonnegData}

theorem filterLeMul_4 (l l' : SubMatrixWordWordData A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    (Fintype.card (Fin (l.m J) ⊕ Fin (l'.m J)) : ℝ) ^ 3 ≤ c * σ.u J := by
  obtain ⟨c, hc⟩ := l.rank
  obtain ⟨c', hc'⟩ := l'.rank
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h h'
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.cast_add]
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ l.m J + l'.m J)
    (sq_nonneg ((l.m J : ℝ) - l'.m J))]
theorem existsFilterMatrix_2 (l l' : SubMatrixWordWordData A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    StepLogCondition_2 (Matrix.fromCols (l.t J) (l'.t J)) (Real.exp (c * σ.u J)) := by
  obtain ⟨c, hc⟩ := l.norm
  obtain ⟨c', hc'⟩ := l'.norm
  refine ⟨max c c', ?_⟩
  filter_upwards [hc, hc', σ.atTopInProof] with J h h' pos
  rintro k (i | i) <;> [refine (h k i).trans ?_; refine (h' k i).trans ?_] <;>
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by simp) pos.le)
theorem existsFilterMatrix_3 (l l' : SubMatrixWordWordData A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    StepLogCondition_2 (Matrix.fromCols (0 : Matrix Unit (Fin (l.m J)) ℚ) (l'.t J)) (Real.exp (c * σ.u J)) := by
  obtain ⟨c, hc⟩ := l'.norm
  refine ⟨c, hc.mono fun J h => ?_⟩
  rintro k (i | i)
  · simpa using (Real.exp_pos _).le
  · exact h k i
def xGtFromCols (l l' : SubMatrixWordWordData A σ) : SubMatrixWordWordData A σ :=
  subringLinearMap (fun J => directSumSubspace (l.S J) (l'.S J)) (fun J => Matrix.fromCols (l.t J) (l'.t J))
    (fun J => submoduleSystemDirectSumSubmodules (l.word J) (l'.word J)) (filterLeMul_4 l l') (existsFilterMatrix_2 l l')

def subInProof_158 (l l' : SubMatrixWordWordData A σ) (J : ℕ) : A.M.Sub (Fin (l.m J) ⊕ Fin (l'.m J)) :=
  directSumSubspace (l.S J) (l'.S J) ⊓ SubmoduleSystem.Sub.comap (Matrix.fromCols (l.t J) (l'.t J)) ⊥

theorem inlIff_5 {l l' : SubMatrixWordWordData A σ} {J : ℕ} {x} : x ∈ (subInProof_158 l l' J).1 ↔
    (x ∘ .inl ∈ (l.S J).1 ∧ x ∘ .inr ∈ (l'.S J).1) ∧
      ArithmeticProofFramework.arithmeticAction A.M.W (l.t J) (x ∘ .inl) + ArithmeticProofFramework.arithmeticAction A.M.W (l'.t J) (x ∘ .inr) = 0 := by
  rw [subInProof_158, SubmoduleSystem.Sub.iffIff, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.subIff_3, arithmeticActionIdentity_6]
  exact Iff.rfl
theorem wordInProof_5 (l l' : SubMatrixWordWordData A σ) (J : ℕ) : A.IsStepGenerated (subInProof_158 l l' J) := by
  exact submoduleSystemInf (submoduleSystemDirectSumSubmodules (l.word J) (l'.word J)) (comapSubmoduleSub _ subInProof_21)
def cellLeExp (l l' : SubMatrixWordWordData A σ) : SubMatrixWordWordData A σ :=
  subringLinearMap (subInProof_158 l l') (fun J => Matrix.fromCols 0 (l'.t J)) (wordInProof_5 l l') (filterLeMul_4 l l')
    (existsFilterMatrix_3 l l')

theorem lBound_4 (l l' : SubMatrixWordWordData A σ) : l ≤ xGtFromCols l l' := by
  refine belowIff_7.2 ⟨fun _ => Matrix.fromRows (selImpl ℚ id) 0, (selGt _).matrixGt_20 matrixGt_11,
    .of_forall fun J x hx => ?_⟩
  rw [arithmeticActionEqElim, arithmeticActionIdentity_7, arithmeticActionEqZero]
  exact ⟨SubmoduleSystem.Sub.directSumSubmodulesIffInl.2 ⟨hx, zero_mem _⟩, by simp [arithmeticActionIdentity_6]; exact map_zero _⟩
theorem belowIffMatrixGtLe (l l' : SubMatrixWordWordData A σ) : l' ≤ xGtFromCols l l' := by
  refine belowIff_7.2 ⟨fun _ => Matrix.fromRows 0 (selImpl ℚ id), matrixGt_11.matrixGt_20 (selGt _),
    .of_forall fun J x hx => ?_⟩
  rw [arithmeticActionEqElim, arithmeticActionIdentity_7, arithmeticActionEqZero]
  exact ⟨SubmoduleSystem.Sub.directSumSubmodulesIffInl.2 ⟨zero_mem _, hx⟩, by simp [arithmeticActionIdentity_6]; exact map_zero _⟩
theorem lBound_13 (l l' : SubMatrixWordWordData A σ) : cellLeExp l l' ≤ l := by
  refine belowIff_3.2 ⟨fun _ => -selImpl ℚ Sum.inl, (selGt _).existsCharZeroIsAlgClosed, .of_forall fun J x hx => ?_⟩
  obtain ⟨⟨h₁, -⟩, h₃⟩ := inlIff_5.1 hx
  rw [arithmeticActionIdentity_11, arithmeticActionIdentity_7, arithmeticActionIdentity_6, arithmeticActionEqZero, zero_add, map_neg]
  exact ⟨neg_mem h₁, eq_neg_of_add_eq_zero_right h₃⟩
theorem belowIffSelGtLe (l l' : SubMatrixWordWordData A σ) : cellLeExp l l' ≤ l' := by
  refine belowIff_3.2 ⟨fun _ => selImpl ℚ Sum.inr, selGt _, .of_forall fun J x hx => ?_⟩
  rw [arithmeticActionIdentity_7, arithmeticActionIdentity_6, arithmeticActionEqZero, zero_add]
  exact ⟨(inlIff_5.1 hx).1.2, rfl⟩

theorem WordCondition.mono {l l' : SubMatrixWordWordData A σ} (h : l.WordCondition) (le : l ≤ l') : l'.WordCondition := by
  exact h.imp fun _ hφ => hφ.trans le
theorem negZeroLBound : (o : SubMatrixWordWordData A σ).WordCondition := by
  exact ⟨0, by simpa using lBound o⟩
theorem lBoundSubNonnegLe (l : SubMatrixWordWordData A σ) {ϑ sumSubtypeAddSumSubtype : ℝ} (h : ϑ ≤ sumSubtypeAddSumSubtype) : mvPolynomialPolynomial_2 ϑ l ≤ mvPolynomialPolynomial_2 sumSubtypeAddSumSubtype l := by
  simpa using (lBound_2 _ (sub_nonneg.2 h) _).trans (addBound_27 ϑ (sumSubtypeAddSumSubtype - ϑ) l).1
theorem WordCondition.cellLeExp {l l' : SubMatrixWordWordData A σ} (h : l.WordCondition) (h' : l'.WordCondition) : (cellLeExp l l').WordCondition := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨φ', hφ'⟩ := h'
  obtain ⟨g, hg, ev⟩ := belowIff.1 ((lBoundSubNonnegLe o (neg_le_neg (le_max_left φ φ'))).trans hφ)
  obtain ⟨g', hg', evalEqZero_5⟩ :=
    belowIff.1 ((lBoundSubNonnegLe o (neg_le_neg (le_max_right φ φ'))).trans hφ')
  refine ⟨max φ φ', belowIff_2.2
    ⟨fun J => Matrix.fromRows (-g J) (g' J), hg.existsCharZeroIsAlgClosed.matrixGt_20 hg', ?_⟩⟩
  filter_upwards [ev, evalEqZero_5] with J e e' x hx
  obtain ⟨m, v⟩ := e x hx
  obtain ⟨m', v'⟩ := e' x hx
  rw [arithmeticActionEqElim, arithmeticActionIdentity_11]
  refine ⟨inlIff_5.2 ⟨⟨neg_mem m, m'⟩, ?_⟩, ?_⟩
  · simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [map_neg, ← v, ← v', neg_add_cancel]
  · rw [arithmeticActionIdentity_6, arithmeticActionEqZero, zero_add]
    exact v'

theorem submoduleSystemEqMatrix_3 (d : ArakelovDegree A) {ι ι' : Type} [Fintype ι] [Fintype ι'] {S : A.M.Sub ι}
    {S' : A.M.Sub ι'}
    (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') {t : Matrix Unit ι ℚ} (t' : Matrix Unit ι' ℚ)
    (ht : (S.map t : A.M.Sub Unit) = ⊤) :
    d.rationalMapDegreeDefect (directSumSubspace S S' ⊓ SubmoduleSystem.Sub.comap (Matrix.fromCols t t') ⊥) (Matrix.fromCols 0 t') =
      d.rationalMapDegreeDefect S t + d.rationalMapDegreeDefect S' t' - d.rationalMapDegreeDefect (directSumSubspace S S') (Matrix.fromCols t t') := by
  classical
  have p₁ := d.matrixEqSubmoduleSystem hS hS' t t' (ht ▸ le_top)
  set K := directSumSubspace S S' ⊓ SubmoduleSystem.Sub.comap (Matrix.fromCols t t') ⊥
  have p₂ := d.submoduleSystemEqSub_2 (S := K) (submoduleSystemInf (submoduleSystemDirectSumSubmodules hS hS') (comapSubmoduleSub _ subInProof_21)) t'
    (Matrix.fromCols (0 : Matrix ι' ι ℚ) 1)
  have e₂ : (K.map (Matrix.fromCols (0 : Matrix ι' ι ℚ) 1) : A.M.Sub ι') = S' := by
    refine SubmoduleSystem.Sub.aEqB fun y => ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, ⟨⟨-, hx⟩, -⟩, rfl⟩
      rw [arithmeticActionIdentity_6, arithmeticActionEqZero, zero_add, arithmeticActionEqEval]
      exact hx
    · obtain ⟨z, hz, hz'⟩ := SubmoduleSystem.Sub.specIffTop.1 (ht ▸ SubmoduleSystem.Sub.xMemSub (-ArithmeticProofFramework.arithmeticAction A.M.W t' y))
      refine SubmoduleSystem.Sub.specIffTop.2
        ⟨Sum.elim z y, ⟨⟨hz, hy⟩, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.2 (SubmoduleSystem.Sub.subIff_3.2 ?_)⟩, by simp [arithmeticActionIdentity_6]⟩
      rw [arithmeticActionIdentity_6]
      simp [hz']
  have e₃ : K ⊓ SubmoduleSystem.Sub.comap (Matrix.fromCols 0 t') ⊥ =
      directSumSubspace (S ⊓ SubmoduleSystem.Sub.comap t ⊥) (S' ⊓ SubmoduleSystem.Sub.comap t' ⊥) :=
    SubmoduleSystem.Sub.aEqB fun x => by
      simp only [K, SubmoduleSystem.Sub.iffIff, SubmoduleSystem.Sub.directSumSubmodulesIffInl, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.subIff_3,
        arithmeticActionIdentity_6, arithmeticActionEqZero, zero_add]
      aesop
  have aMemIntermediateField_2 : ∀ {μ : Type} [Fintype μ] (X : A.M.Sub μ),
      (X.map (0 : Matrix Unit μ ℚ) : A.M.Sub Unit) ≤ ⊥ :=
    fun _ => SubmoduleSystem.Sub.comapSubmoduleIff_3.2 (by rw [SubmoduleSystem.Sub.comapSubmoduleEqTop]; exact le_top)
  have k₁ := submoduleSystemInf hS (comapSubmoduleSub t subInProof_21)
  have k₂ := submoduleSystemInf hS' (comapSubmoduleSub t' subInProof_21)
  have p₃ := d.matrixEqSubmoduleSystem k₁ k₂ (0 : Matrix Unit ι ℚ) 0 ((aMemIntermediateField_2 _).trans bot_le)
  rw [Matrix.fromCols_zero, d.valueEqZero_62 (submoduleSystemDirectSumSubmodules k₁ k₂) (le_bot_iff.1 (aMemIntermediateField_2 _)),
    d.valueEqZero_62 k₁ (le_bot_iff.1 (aMemIntermediateField_2 _)), SubmoduleSystem.Sub.comapSubmoduleEqTop, inf_top_eq] at p₃
  rw [Matrix.mul_fromCols, Matrix.mul_zero, Matrix.mul_one, e₂, e₃] at p₂
  linarith
private theorem sIdentity_91 {T : ClosedSubmoduleSystem} {S S' : T.Sub Unit} (hS : S ∈ T.L Unit) (hS' : S' ∈ T.L Unit)
    (le : S ≤ S') (e : T.toLatticeSystem.logIndex S = T.toLatticeSystem.logIndex S') : S = S' := by
  by_contra ne
  exact (T.toLatticeSystem.strictMonoGtIntegralIdentity Unit (a := ⟨S, hS⟩) (b := ⟨S', hS'⟩)
    (lt_of_le_of_ne le fun h => ne (congrArg Subtype.val h))).ne e

variable {d : ArakelovDegree A} (R : (linearIndependentEqInl d σ).Real)

theorem supLeMonoEq (l l' : SubMatrixWordWordData A σ) : R.U (xGtFromCols l l') = R.U l ⊔ R.U l' := by
  have hX := (R.C.C Unit).sup_mem (R.mem l) (R.mem l')
  have le := sup_le (R.mono (lBound_4 l l')) (R.mono (belowIffMatrixGtLe l l'))
  refine le_antisymm (ClosedSubmoduleSystem.sBound (R.mem _) hX fun φ => le_sup_left.trans
    (sIdentity_91 (R.C.sup_scale_mem_L φ _ hX) (R.C.sup_scale_mem_L φ _ (R.mem _)) (sup_le_sup_right le _)
      (tendsto_nhds_unique (tendstoGtMatrix_11 R φ l l') (tendstoGtMatrix_6 R φ))).ge) le
theorem leInfMonoEq {l l' : SubMatrixWordWordData A σ} (h : l.WordCondition) (h' : l'.WordCondition) :
    R.U (cellLeExp l l') = R.U l ⊓ R.U l' := by
  obtain ⟨L₁, -, v₁⟩ := h.U R
  obtain ⟨L₂, -, v₂⟩ := h'.U R
  obtain ⟨L₃, -, v₃⟩ := (h.cellLeExp h').U R
  obtain ⟨-, -, hExistsCongr⟩ := (h.mono (lBound_4 l l')).U R
  rw [supLeMonoEq R] at hExistsCongr
  have mulBoundInProof_3 := tendsto_nhds_unique (v₃.congr fun J => congrArg (· / σ.u J) (equivFinEquivEq d J))
    (((v₁.add v₂).sub (hExistsCongr.congr fun J => congrArg (· / σ.u J) (equivFinEquivEq d J))).congr' (by
      filter_upwards [h.subEqTop_9] with J hJImpl
      rw [subInProof_158, submoduleSystemEqMatrix_3 d (l.word J) (l'.word J) (l'.t J) hJImpl]
      ring))
  have hI := (R.C.L Unit).inf_mem L₁ L₂
  have m := LatticeSystem.addIdentity_78 (N := R.C.toLatticeSystem) ⟨_, L₁⟩ ⟨_, L₂⟩
  rw [Sublattice.coe_sup, Sublattice.coe_inf] at m
  exact sIdentity_91 L₃ hI (le_inf (R.mono (lBound_13 l l')) (R.mono (belowIffSelGtLe l l')))
    (by linarith)

theorem monoActLe (g : ℕ → renamingGroup MixedAlphabetIndex) {l l' : SubMatrixWordWordData A σ} (h : l ≤ l') : valuationStrictBound g l ≤ valuationStrictBound g l' := by
  obtain ⟨G, hG, ev⟩ := h
  refine (⟨G, hG, ev.mono fun J hJImpl => ⟨?_, ?_⟩⟩ : Le (valuationStrictBound g l) (valuationStrictBound g l'))
  · exact ((A.act.hom (g J)).app_map _ _).symm.le.trans ((A.act.hom (g J)).mono hJImpl.1)
  · exact ((A.act.hom (g J)).mono hJImpl.2).trans_eq
      (((A.act.hom (g J)).app_comap _ _).trans (congrArg _ (A.act.hom (g J)).appEqBot))
theorem actIdentity_7 (g : ℕ → renamingGroup MixedAlphabetIndex) {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.IsStepGenerated (S J)) :
    (valuationStrictBound g (intermediateFieldGt S h) : SubMatrixWordWordData A σ) =
      intermediateFieldGt (fun J => (A.act.hom (g J)).app Unit (S J)) fun J => actApp _ (h J) := by
  simp only [valuationStrictBound, intermediateFieldGt, subringLinearMap]
  congr
  exact funext fun J => (A.act.hom (g J)).app_map _ _
theorem oIdentity (g : ℕ → renamingGroup MixedAlphabetIndex) : (valuationStrictBound g o : SubMatrixWordWordData A σ) = o := by
  exact (actIdentity_7 g _).trans (by simp only [SubmoduleSystem.Hom.appEqTop]; rfl)
end SubMatrixWordWordData
end ArithmeticProofFramework
