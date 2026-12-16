module

public import P.LocalDegreesAtPrimes.WordMatrices.WordDiag
public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace SubMatrixWordWordData
open ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} {σ : UltrafilterFilterAtTopExpNonnegData}

section Perm
variable {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem iffSub {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (reindexSubspace e S).1 ↔ x ∘ e ∈ S.1 := by
  have key : ∀ z : ι → A.M.W, ArithmeticProofFramework.arithmeticAction A.M.W (reindexMatrix ℚ e) z = fun k => z (e.symm k) :=
    arithmeticActionIdentity_10 e.symm _ (fun k => by simp [reindexMatrix]) fun k i h => by
      simp [reindexMatrix, ← Equiv.eq_symm_apply, h]
  refine SubmoduleSystem.Sub.specIffTop.trans ⟨?_, fun h => ⟨_, h, ?_⟩⟩
  · rintro ⟨z, hz, rfl⟩
    simpa [key, Function.comp_def] using hz
  · simp [key, Function.comp_def]
theorem submoduleSystemSubEq (d : ArakelovDegree A) (e : ι ≃ ι') {S : A.M.Sub ι} {S' : A.M.Sub ι'} (hS : A.IsStepGenerated S)
    {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1)
    (ht : ∀ k i, t' k (e i) = t k i) :
    d.rationalMapDegreeDefect S' t' = d.rationalMapDegreeDefect S t := by
  have h₁ : S' = reindexSubspace e S := SubmoduleSystem.Sub.aEqB fun x => (hm x).trans iffSub.symm
  have h₂ : t' = t.submatrix (Equiv.refl κ).symm e.symm := by
    ext k i
    simp [← ht]
  rw [h₁, h₂, d.submatrixIdentity_6 e (Equiv.refl κ) hS]
def NullCondition (g : Matrix ι ι' ℚ) (S' : A.M.Sub ι') (t' : Matrix Unit ι' ℚ) (S : A.M.Sub ι)
    (t : Matrix Unit ι ℚ) : Prop :=
  ∀ x ∈ S'.1, ArithmeticProofFramework.arithmeticAction A.M.W g x ∈ S.1 ∧ ArithmeticProofFramework.arithmeticAction A.M.W t' x = ArithmeticProofFramework.arithmeticAction A.M.W t (ArithmeticProofFramework.arithmeticAction A.M.W g x)

variable {S' : A.M.Sub ι'} {t' : Matrix Unit ι' ℚ} {S : A.M.Sub ι} {t : Matrix Unit ι ℚ}

theorem nullConditionIffSub {g : Matrix ι ι' ℚ} : NullCondition g S' t' S t ↔
    (S'.map g : A.M.Sub ι) ≤ S ∧ S' ≤ SubmoduleSystem.Sub.comap (t' - t * g) ⊥ := by
  rw [SubmoduleSystem.Sub.comapSubmoduleIff]
  simp only [NullCondition, SubmoduleSystem.Sub.xMembership_4, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.subIff_3, arithmeticActionIdentity_8, arithmeticActionIdentity,
    sub_eq_zero]
  exact ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩,
    fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩
theorem nullConditionIff_2 (e : ι' ≃ κ') {g : Matrix ι κ' ℚ} :
    NullCondition g (reindexSubspace e S') (t'.submatrix id e.symm) S t ↔ NullCondition (g.submatrix id e) S' t' S t := by
  unfold NullCondition
  refine ⟨fun h x hx => ?_, fun h y hy => ?_⟩
  · simpa [arithmeticActionIdentity_18, Function.comp_def] using
      h (x ∘ e.symm) (iffSub.2 (by simpa [Function.comp_def] using hx))
  · simpa [arithmeticActionIdentity_18, Function.comp_def] using h (y ∘ e) (iffSub.1 hy)
theorem nullConditionIff_3 (e : ι ≃ κ) {g : Matrix κ ι' ℚ} :
    NullCondition g S' t' (reindexSubspace e S) (t.submatrix id e.symm) ↔ NullCondition (g.submatrix e id) S' t' S t := by
  unfold NullCondition
  have hg : ∀ x, ArithmeticProofFramework.arithmeticAction A.M.W (g.submatrix e id) x = ArithmeticProofFramework.arithmeticAction A.M.W g x ∘ e :=
    fun x => funext fun k => rfl
  refine forall₂_congr fun x _ => ?_
  rw [hg, iffSub, arithmeticActionIdentity_18, Equiv.symm_symm, Function.comp_id]
end Perm

section BelowInProof
variable {ι ι' κ κ' : ℕ → Type}

def MatrixDerivationCondition (σ : UltrafilterFilterAtTopExpNonnegData) (g : ∀ J, Matrix (ι J) (ι' J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLogCondition_2 (g J) (Real.exp (ε * σ.u J))

private theorem iffZeroAddRoot {g : ∀ J, Matrix (ι J) (ι' J) ℚ} :
    MatrixDerivationCondition σ g ↔ WordFromColsTheory.FilterExpCondition σ 0 g := by
  simp only [MatrixDerivationCondition, WordFromColsTheory.FilterExpCondition, zero_add]
theorem _root_.ArithmeticProofFramework.UltrafilterFilterAtTopExpNonnegData.atTopInProof (σ : UltrafilterFilterAtTopExpNonnegData) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J := by
  exact WordFromColsTheory.lamBound_2 σ
theorem filterUpwardsAtTop {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : ∀ J k i, |g J k i| ≤ 1) :
    MatrixDerivationCondition σ g := by
  exact iffZeroAddRoot.2 (WordFromColsTheory.filterUpwardsZeroAdd (C := 1) fun J k i => by exact_mod_cast h J k i)
theorem selGt (f : ∀ J, ι J → ι' J) : MatrixDerivationCondition σ fun J => selImpl ℚ (f J) := by
  exact iffZeroAddRoot.2 (WordFromColsTheory.selGt_2 f)
theorem matrixGt_11 : MatrixDerivationCondition σ fun J => (0 : Matrix (ι J) (ι' J) ℚ) := by
  exact iffZeroAddRoot.2 WordFromColsTheory.matrixGt_19
theorem MatrixDerivationCondition.existsCharZeroIsAlgClosed {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : MatrixDerivationCondition σ g) : MatrixDerivationCondition σ fun J => -g J := by
  exact fun ε hε => (h ε hε).mono fun J hJImpl k i => by simpa using hJImpl k i
theorem MatrixDerivationCondition.matrixGt_20 {g : ∀ J, Matrix (ι J) (ι' J) ℚ} {g' : ∀ J, Matrix (κ J) (ι' J) ℚ}
    (h : MatrixDerivationCondition σ g)
    (h' : MatrixDerivationCondition σ g') : MatrixDerivationCondition σ fun J => Matrix.fromRows (g J) (g' J) := by
  intro ε hε
  filter_upwards [h ε hε, h' ε hε] with J h h' k i
  cases k
  exacts [h _ _, h' _ _]
theorem MatrixDerivationCondition.submatrixGt {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : MatrixDerivationCondition σ g) (f : ∀ J, κ J → ι J)
    (f' : ∀ J, κ' J → ι' J) : MatrixDerivationCondition σ fun J => (g J).submatrix (f J) (f' J) := by
  exact fun ε hε => (h ε hε).mono fun J hJImpl k i => hJImpl _ _
variable [∀ J, Fintype (ι J)] [∀ J, Fintype (ι' J)] [∀ J, Fintype (κ J)] [∀ J, Fintype (κ' J)]

def BelowInProof (σ : UltrafilterFilterAtTopExpNonnegData) (S' : ∀ J, A.M.Sub (ι' J)) (t' : ∀ J, Matrix Unit (ι' J) ℚ)
    (S : ∀ J, A.M.Sub (ι J))
    (t : ∀ J, Matrix Unit (ι J) ℚ) : Prop :=
  ∃ g : ∀ J, Matrix (ι J) (ι' J) ℚ, MatrixDerivationCondition σ g ∧
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), NullCondition (g J) (S' J) (t' J) (S J) (t J)

theorem belowIff_5 {l' l : SubMatrixWordWordData A σ} : l' ≤ l ↔ BelowInProof σ l'.S l'.t l.S l.t := by
  exact exists_congr fun g =>
    and_congr Iff.rfl (eventually_congr (.of_forall fun J => nullConditionIffSub.symm))
variable {S' : ∀ J, A.M.Sub (ι' J)} {t' : ∀ J, Matrix Unit (ι' J) ℚ} {S : ∀ J, A.M.Sub (ι J)}
  {t : ∀ J, Matrix Unit (ι J) ℚ}

theorem belowIff_6 (e : ∀ J, ι' J ≃ κ' J) :
    BelowInProof σ (fun J => reindexSubspace (e J) (S' J)) (fun J => (t' J).submatrix id (e J).symm) S t ↔
      BelowInProof σ S' t' S t := by
  exact ⟨fun ⟨g, hg, hc⟩ => ⟨_, hg.submatrixGt (fun _ => id) fun J => e J,
    hc.mono fun J h => (nullConditionIff_2 (e J)).1 h⟩, fun ⟨g, hg, hc⟩ => ⟨_,
    hg.submatrixGt (fun _ => id) fun J => (e J).symm,
    hc.mono fun J h => (nullConditionIff_2 (e J)).2 (by simpa using h)⟩⟩
theorem belowIff_9 (e : ∀ J, ι J ≃ κ J) :
    BelowInProof σ S' t' (fun J => reindexSubspace (e J) (S J)) (fun J => (t J).submatrix id (e J).symm) ↔
      BelowInProof σ S' t' S t := by
  exact ⟨fun ⟨g, hg, hc⟩ => ⟨_, hg.submatrixGt (fun J => e J) fun _ => id,
    hc.mono fun J h => (nullConditionIff_3 (e J)).1 h⟩, fun ⟨g, hg, hc⟩ => ⟨_,
    hg.submatrixGt (fun J => (e J).symm) fun _ => id,
    hc.mono fun J h => (nullConditionIff_3 (e J)).2 (by simpa using h)⟩⟩
theorem belowIff_3 {w r n} {l : SubMatrixWordWordData A σ} : subringLinearMap S t w r n ≤ l ↔ BelowInProof σ S t l.S l.t := by
  exact belowIff_5.trans (belowIff_6 fun J => Fintype.equivFin (ι J))
theorem belowIff_7 {w r n} {l : SubMatrixWordWordData A σ} : l ≤ subringLinearMap S t w r n ↔ BelowInProof σ l.S l.t S t := by
  exact belowIff_5.trans (belowIff_9 fun J => Fintype.equivFin (ι J))
theorem belowIff_4 {w r n w' r' n'} :
    (subringLinearMap S' t' w' r' n' : SubMatrixWordWordData A σ) ≤ subringLinearMap S t w r n ↔ BelowInProof σ S' t' S t := by
  exact belowIff_5.trans ((belowIff_6 fun J => Fintype.equivFin (ι' J)).trans
    (belowIff_9 fun J => Fintype.equivFin (ι J)))
theorem belowIff {φ : ℝ} {l : SubMatrixWordWordData A σ} : mvPolynomialPolynomial_2 (-φ) o ≤ l ↔
    BelowInProof σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => expInProof_19 (σ.u J) (-φ) • 1) l.S l.t := by
  refine belowIff_5.trans (Iff.trans ?_ (belowIff_6 fun _ => Fintype.equivFin Unit))
  simp only [mvPolynomialPolynomial_2, o, intermediateFieldGt, subringLinearMap, Matrix.submatrix_smul, Pi.smul_apply]
  exact Iff.rfl
theorem belowIff_2 {φ : ℝ} {w r n} : mvPolynomialPolynomial_2 (-φ) o ≤ (subringLinearMap S t w r n : SubMatrixWordWordData A σ) ↔
    BelowInProof σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => expInProof_19 (σ.u J) (-φ) • 1) S t := by
  exact belowIff.trans (belowIff_9 fun J => Fintype.equivFin (ι J))
theorem equivFinEquivEq (d : ArakelovDegree A) {w r n} (J : ℕ) :
    d.rationalMapDegreeDefect ((subringLinearMap S t w r n : SubMatrixWordWordData A σ).S J) ((subringLinearMap S t w r n : SubMatrixWordWordData A σ).t J) =
      d.rationalMapDegreeDefect (S J) (t J) := by
  exact submoduleSystemSubEq d (Fintype.equivFin (ι J)) (w J)
    (fun _ => iffSub) fun _ i => congrArg (t J _) (Equiv.symm_apply_apply _ i)
end BelowInProof

section Window
variable {κ : Type} [Fintype κ]

theorem inlIff_4 (l : κ → SubMatrixWordWordData A σ) (J : ℕ) (x) :
    x ∈ (subInProof_87 Unit l J).1 ↔ ∀ i, (fun a => x (.inl ⟨i, a⟩)) ∈ ((l i).S J).1 := by
  refine SubmoduleSystem.Sub.directSumSubmodulesIffInl.trans ((and_iff_left (SubmoduleSystem.Sub.xMemSub _)).trans ?_)
  rw [← Finset.inf_univ_eq_iInf]
  refine (SubmoduleSystem.Sub.infIff (M := A.M.toSubmoduleSystem)).trans (forall_congr' fun i => ?_)
  rw [imp_iff_right (Finset.mem_univ i)]
  refine SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.trans (Iff.of_eq (congrArg (· ∈ ((l i).S J).1) ?_))
  refine arithmeticActionIdentity_10 (R := ℚ) (W := A.M.W) (fun a => (⟨i, a⟩ : Σ i, Fin ((l i).m J))) _
    (fun a => ?_) (fun a p h => ?_) _
  exacts [if_pos rfl, if_neg h]
variable {d : ArakelovDegree A} (R : (linearIndependentEqInl d σ).Real)

theorem tendstoGtMatrix_20 (φ : ℝ) (l : κ → SubMatrixWordWordData A σ) {ι : ℕ → Type} [∀ J, Fintype (ι J)]
    (e : ∀ J, (Σ i, Fin ((l i).m J)) ≃ ι J) (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (hS : ∀ J x, x ∈ (S J).1 ↔ ∀ i, (fun a => x (e J ⟨i, a⟩)) ∈ ((l i).S J).1)
    (ht : ∀ J i a, t J () (e J ⟨i, a⟩) = (l i).t J () a) :
    Tendsto (fun J => d.rationalMapDegreeDefect (directSumSubspace (S J) ⊤)
      (Matrix.fromCols (t J) (expInProof_19 (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toLatticeSystem.logIndex (R.C.subInProof φ (Finset.univ.sup fun i => R.U (l i))))) := by
  have span : SubmoduleSystem.Sub.isUnitGtElim (fun _ _ => (1 : ℤ) : Matrix Unit κ ℤ) (fun i => R.U (l i)) =
      Finset.univ.sup fun i => R.U (l i) := Finset.sup_congr rfl fun i _ => SubmoduleSystem.Sub.matrixEqS _
  rw [← span, R.value φ (fun _ _ => (1 : ℤ) : Matrix Unit κ ℤ) l]
  refine (tendstoGtMatrix_9 d φ _ l).congr fun J => congrArg (· / σ.u J) (submoduleSystemSubEq d
    (Equiv.sumCongr (e J) (Equiv.refl Unit)) (wordInProof_4 l J) (fun x => SubmoduleSystem.Sub.directSumSubmodulesIffInl.trans
      ((and_iff_left (SubmoduleSystem.Sub.xMemSub _)).trans ((hS J _).trans
        (inlIff_4 l J (x ∘ Equiv.sumCongr (e J) (Equiv.refl Unit))).symm))) ?_).symm
  rintro ⟨⟩ (⟨i, a⟩ | ⟨⟩) <;> simp [matrixInProof_418, Matrix.fromCols, ht]
theorem tendstoGtMatrix_6 (φ : ℝ) {ι : ℕ → Type} [∀ J, Fintype (ι J)] {S : ∀ J, A.M.Sub (ι J)}
    {t : ∀ J, Matrix Unit (ι J) ℚ} {w r n} :
    Tendsto (fun J => d.rationalMapDegreeDefect (directSumSubspace (S J) ⊤)
      (Matrix.fromCols (t J) (expInProof_19 (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toLatticeSystem.logIndex (R.C.subInProof φ (R.U (subringLinearMap S t w r n))))) := by
  have := tendstoGtMatrix_20 R φ (fun _ : Unit => (subringLinearMap S t w r n : SubMatrixWordWordData A σ))
    (fun J => Equiv.trans ⟨Sigma.snd, fun x => ⟨(), x⟩, fun _ => rfl, fun _ => rfl⟩
      (Fintype.equivFin (ι J)).symm) S t (fun J x => by
      have e : x ∘ ((Fintype.equivFin (ι J)).symm ∘ Fintype.equivFin (ι J)) = x := by simp
      exact ⟨fun h _ => iffSub.2 (e.symm ▸ h), fun h => e ▸ iffSub.1 (h ())⟩)
    fun J i a => rfl
  simpa only [Finset.univ_unique, Finset.sup_singleton] using this
theorem tendstoGtMatrix_11 (φ : ℝ) (l l' : SubMatrixWordWordData A σ) :
    Tendsto (fun J => d.rationalMapDegreeDefect (directSumSubspace (directSumSubspace (l.S J) (l'.S J)) ⊤)
      (Matrix.fromCols (Matrix.fromCols (l.t J) (l'.t J))
      (expInProof_19 (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) / σ.u J) σ.𝒰
      (𝓝 (R.C.toLatticeSystem.logIndex (R.C.subInProof φ (R.U l ⊔ R.U l')))) := by
  have := tendstoGtMatrix_20 R φ (fun b : Bool => bif b then l else l')
    (ι := fun J => Fin (l.m J) ⊕ Fin (l'.m J))
    (fun J => ⟨fun | ⟨true, a⟩ => .inl a | ⟨false, a⟩ => .inr a,
      Sum.elim (fun a => ⟨true, a⟩) fun a => ⟨false, a⟩,
      by rintro ⟨_ | _, a⟩ <;> rfl, by rintro (a | a) <;> rfl⟩)
    (fun J => directSumSubspace (l.S J) (l'.S J)) (fun J => Matrix.fromCols (l.t J) (l'.t J))
    (fun J x => by rw [Bool.forall_bool]; exact SubmoduleSystem.Sub.directSumSubmodulesIffInl.trans and_comm)
    fun J b a => by cases b <;> rfl
  simpa only [Fintype.univ_bool, Finset.sup_insert, Finset.sup_singleton, cond_true,
    cond_false] using this
end Window

end SubMatrixWordWordData
end ArithmeticProofFramework
