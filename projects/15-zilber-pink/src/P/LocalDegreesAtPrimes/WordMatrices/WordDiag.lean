module

public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.FromColsHS
public import P.Framework.GaussianModels.StepRankIntegrals.LocalResolutionDataNeZero
public import P.LocalDegreesAtPrimes.WordMatrices.ExpNonnegHalfPos
import P.LocalDegreesAtPrimes.WordMatrices.FromColsTop

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

theorem valuePos_42 (u ϑ : ℝ) : 0 < expInProof_19 u ϑ :=
  WordFromColsTheory.expPos_2 u ϑ
theorem logBound_154 {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) : |Real.log (expInProof_19 u ϑ) - ϑ * u| ≤ Real.log 2 :=
  WordFromColsTheory.logBound_138 hu ϑ
structure SubMatrixWordWordData (A : ArithmeticGaussianGeometry) (σ : UltrafilterFilterAtTopExpNonnegData) where
  m : ℕ → ℕ
  S : ∀ J, A.M.Sub (Fin (m J))
  t : ∀ J, Matrix Unit (Fin (m J)) ℚ
  word : ∀ J, A.IsStepGenerated (S J)
  rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J
  norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLogCondition_2 (t J) (Real.exp (c * σ.u J))

namespace SubMatrixWordWordData
open ArithmeticGaussianGeometry WordFromColsTheory
variable {A : ArithmeticGaussianGeometry} {σ : UltrafilterFilterAtTopExpNonnegData}

def Le (l' l : SubMatrixWordWordData A σ) : Prop := ∃ g : ∀ J, Matrix (Fin (l.m J)) (Fin (l'.m J)) ℚ,
  (∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLogCondition_2 (g J) (Real.exp (ε * σ.u J))) ∧
  ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l'.S J).map (g J) : A.M.Sub _) ≤ l.S J ∧
    l'.S J ≤ SubmoduleSystem.Sub.comap (l'.t J - l.t J * g J) ⊥

private theorem cardGt_2 (l : SubMatrixWordWordData A σ) : WordFromColsTheory.SubmoduleSubmoduleConditionCondition_2 σ fun J => Fintype.card (Fin (l.m J)) := by
  simpa [WordFromColsTheory.SubmoduleSubmoduleConditionCondition_2] using l.rank
private abbrev aevalIdentity_2 (l : SubMatrixWordWordData A σ) : submoduleAddSubmonoid A σ := ⟨fun J => Fin (l.m J), l.S, l.word, l.cardGt_2⟩
private theorem aevalIdentityIff_2 {l' l : SubMatrixWordWordData A σ} : Le l' l ↔ MatrixFilterCondition 0 l'.aevalIdentity_2 l'.t l.aevalIdentity_2 l.t := by
  refine exists_congr fun g => and_congr (by simp [FilterExpCondition]) (eventually_congr (.of_forall
      fun J => ?_))
  rw [SubmoduleSystem.Sub.comapSubmoduleIff_3]
  exact ⟨fun h x hx => ⟨h.1 hx,
    sub_eq_zero.1 (by simpa [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.subIff_3, arithmeticActionIdentity_8, arithmeticActionIdentity] using h.2 hx)⟩,
    fun h => ⟨fun x hx => (h x hx).1, fun x hx => by
      simp [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.subIff_3, arithmeticActionIdentity_8, arithmeticActionIdentity, (h x hx).2]⟩⟩
private theorem existsNormImp (l : SubMatrixWordWordData A σ) : ∃ c, FilterExpCondition σ c l.t :=
  let ⟨c, h⟩ := l.norm; ⟨c, filterUpwardsLamBound h⟩
theorem Le.reflImpl (l : SubMatrixWordWordData A σ) : Le l l :=
  aevalIdentityIff_2.2 (.reflImpl _ _)
theorem Le.trans {l₁ l₂ l₃ : SubMatrixWordWordData A σ} (h : Le l₁ l₂) (h' : Le l₂ l₃) : Le l₁ l₃ :=
  aevalIdentityIff_2.2 ((aevalIdentityIff_2.1 h).trans (aevalIdentityIff_2.1 h'))
instance : Preorder (SubMatrixWordWordData A σ) where
  le := Le
  le_refl := Le.reflImpl
  le_trans _ _ _ := Le.trans

theorem existsFilterSubmatrix {ι : ℕ → Type} [∀ J, Fintype (ι J)] {t : ∀ J, Matrix Unit (ι J) ℚ}
    (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLogCondition_2 (t J) (Real.exp (c * σ.u J))) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
      StepLogCondition_2 ((t J).submatrix id (Fintype.equivFin (ι J)).symm) (Real.exp (c * σ.u J)) :=
  let ⟨c, h⟩ := h; ⟨c, h.mono fun _ hJImpl _ _ => hJImpl _ _⟩
def subringLinearMap {ι : ℕ → Type} [∀ J, Fintype (ι J)] (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (word : ∀ J, A.IsStepGenerated (S J))
    (rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card (ι J) : ℝ) ^ 3 ≤ c * σ.u J)
    (norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLogCondition_2 (t J) (Real.exp (c * σ.u J))) : SubMatrixWordWordData A σ :=
  ⟨fun J => Fintype.card (ι J), fun J => reindexSubspace (Fintype.equivFin (ι J)) (S J),
    fun J => (t J).submatrix id (Fintype.equivFin (ι J)).symm, fun J => subInProof_16 _ (word J), rank,
        existsFilterSubmatrix norm⟩

theorem filterLeMul_2 (σ : UltrafilterFilterAtTopExpNonnegData) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card Unit : ℝ) ^ 3 ≤ c * σ.u J :=
  ⟨1, cLeMul σ _ one_pos⟩
theorem existsFilterMatrix (σ : UltrafilterFilterAtTopExpNonnegData) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    StepLogCondition_2 (1 : Matrix Unit Unit ℚ) (Real.exp (c * σ.u J)) :=
  ⟨0, .of_forall fun _ ⟨⟩ ⟨⟩ => by simp⟩
def intermediateFieldGt (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.IsStepGenerated (S J)) : SubMatrixWordWordData A σ :=
  subringLinearMap (ι := fun _ => Unit) S (fun _ => 1) h (filterLeMul_2 σ) (existsFilterMatrix σ)
def o : SubMatrixWordWordData A σ := intermediateFieldGt (fun _ => ⊤) fun _ => subInProof_24

theorem existsFilterExp (ϑ : ℝ) (l : SubMatrixWordWordData A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    StepLogCondition_2 (expInProof_19 (σ.u J) ϑ • l.t J) (Real.exp (c * σ.u J)) :=
  let ⟨c, h⟩ := l.norm; ⟨ϑ + c + 1, FilterExpCondition.smul (expGt_9 σ ϑ) (filterUpwardsLamBound h) 1 one_pos⟩
def mvPolynomialPolynomial_2 (ϑ : ℝ) (l : SubMatrixWordWordData A σ) : SubMatrixWordWordData A σ :=
  ⟨l.m, l.S, fun J => expInProof_19 (σ.u J) ϑ • l.t J, l.word, l.rank, existsFilterExp ϑ l⟩
def valuationStrictBound (g : ℕ → renamingGroup MixedAlphabetIndex) (l : SubMatrixWordWordData A σ) : SubMatrixWordWordData A σ :=
  ⟨l.m, fun J => (A.act.hom (g J)).app _ (l.S J), l.t, fun J => actApp _ (l.word J),
      l.rank, l.norm⟩
def WordCondition (l : SubMatrixWordWordData A σ) : Prop := ∃ φ, mvPolynomialPolynomial_2 (-φ) o ≤ l

private theorem aevalIdentityTop_2 (φ : ℝ) :
    MatrixFilterCondition 0 (mvPolynomialPolynomial_2 (-φ) (o : SubMatrixWordWordData A σ)).aevalIdentity_2 (mvPolynomialPolynomial_2 (-φ) o).t (submoduleAddSubmonoid.top A σ Unit) (matrixInProof_241 σ Unit φ) :=
  .ofForall (fun _ => Fintype.equivFin Unit) fun J x _ => ⟨SubmoduleSystem.Sub.xMemSub _, by
    simp only [mvPolynomialPolynomial_2, o, intermediateFieldGt, subringLinearMap]; erw [actIdentity, arithmeticActionIdentity_18, arithmeticActionEqEval, arithmeticActionIdentity_34]; rfl⟩
private theorem topAevalIdentity (φ : ℝ) :
    MatrixFilterCondition 0 (submoduleAddSubmonoid.top A σ Unit) (matrixInProof_241 σ Unit φ) (mvPolynomialPolynomial_2 (-φ) (o : SubMatrixWordWordData A σ)).aevalIdentity_2 (mvPolynomialPolynomial_2 (-φ) o).t :=
  .ofForall (fun _ => (Fintype.equivFin Unit).symm) fun J x _ =>
    ⟨⟨x, SubmoduleSystem.Sub.xMemSub _, arithmeticActionIdentity_10 _ (reindexMatrix ℚ (Fintype.equivFin Unit)) (fun _ => if_pos
        (Equiv.apply_symm_apply _ _))
      (fun _ _ h => if_neg fun h' => h ((Equiv.eq_symm_apply _).2 h')) x⟩, by
      simp only [mvPolynomialPolynomial_2, o, intermediateFieldGt, subringLinearMap]; erw [arithmeticActionIdentity_34, actIdentity, arithmeticActionIdentity_18, arithmeticActionEqEval]; simp
          [Function.comp_def]⟩
section Family
variable {ρ κ : Type} [Fintype ρ] [Fintype κ]
open Classical in
def subInProof_87 (ρ : Type) [Fintype ρ] (l : κ → SubMatrixWordWordData A σ) (J : ℕ) : A.M.Sub ((Σ i, Fin ((l i).m
    J)) ⊕ ρ) :=
  directSumSubspace (⨅ i, ((l i).S J).comap fun (a : Fin ((l i).m J)) (p : Σ i, Fin ((l i).m J)) =>
    if p = ⟨i, a⟩ then (1 : ℚ) else 0) ⊤
open Classical in
def matrixInProof_418 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) (J : ℕ) :
    Matrix ρ ((Σ i, Fin ((l i).m J)) ⊕ ρ) ℚ :=
  Matrix.fromCols (fun j p => v j p.1 * (l p.1).t J () p.2) (expInProof_19 (σ.u J) (-φ) • 1)
variable (d : ArakelovDegree A)
def r (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) : ℝ :=
  Fintype.card ρ * φ + ultralimit σ.𝒰 fun J => d.rationalMapDegreeDefect (subInProof_87 ρ l J) (matrixInProof_418 φ v l J) / σ.u J
theorem wordInProof_4 (l : κ → SubMatrixWordWordData A σ) (J : ℕ) : A.IsStepGenerated (subInProof_87 ρ l J) :=
  submoduleSystemDirectSumSubmodules (submoduleSystemSub fun i => comapSubmoduleSub _ ((l i).word J)) subInProof_24
private abbrev integralIdentityAevalIdentity (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) : ℕ → ℝ :=
  integralIdentity d (matrixGtTop ρ fun i => (l i).aevalIdentity_2) (subInProof φ v fun i => (l i).t)
private theorem matrixIdentity_554 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) (J : ℕ) :
    d.rationalMapDegreeDefect (subInProof_87 ρ l J) (matrixInProof_418 φ v l J) = integralIdentityAevalIdentity d φ v l J := by
  unfold integralIdentityAevalIdentity integralIdentity subInProof_87 matrixInProof_418 subInProof evalEqZero_3 detNeZero_2 singleIdentity_2
  congr!
  congr 1; ext a p; simp [selImpl]
private theorem tendstoGtCard_2 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) :
    Tendsto (fun J => integralIdentityAevalIdentity d φ v l J / σ.u J) σ.𝒰 (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun i => (existsNormImp (l i)).choose
  unfold r; rw [add_sub_cancel_left]; simp only [matrixIdentity_554]
  exact tendstoGtIntegralIdentity_3 d (topMatrix_4 φ v) (topMatrix_3 v (fun i => (existsNormImp (l i)).choose_spec.mono
    ((hC i).trans (le_max_left _ (-φ)))) (neg_le.2 (le_max_right _ _)))
private theorem heightBound_7 {κ' : Type} [Fintype κ'] {a φ φ' : ℝ} {v : Matrix ρ κ ℤ} {l : κ → SubMatrixWordWordData A σ}
    {v' : Matrix ρ κ' ℤ} {l' : κ' → SubMatrixWordWordData A σ} (h : MatrixFilterCondition a (matrixGtTop ρ fun i => (l' i).aevalIdentity_2) (subInProof φ' v' fun
        i => (l' i).t)
      (matrixGtTop ρ fun i => (l i).aevalIdentity_2) (subInProof φ v fun i => (l i).t)) :
    r d φ' v' l' ≤ r d φ v l + Fintype.card ρ * (φ' - φ + a) := by
  have := h.limBound d (fullInProof_3 φ' v') (tendstoGtCard_2 d φ' v' l') (tendstoGtCard_2 d φ v l)
  linarith
theorem tendstoGtMatrix_9 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) :
    Tendsto (fun J => d.rationalMapDegreeDefect (subInProof_87 ρ l J) (matrixInProof_418 φ v l J) / σ.u J) σ.𝒰
      (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  simpa only [matrixIdentity_554] using tendstoGtCard_2 d φ v l
theorem actAppGt (g : ℕ → renamingGroup MixedAlphabetIndex) (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) :
    r d φ v (fun i => valuationStrictBound g (l i)) = r d φ v l := by
  unfold r; congr 2; funext J; congr 1
  rw [← d.actIdentity_9 (g J) (wordInProof_4 l J)]
  congr 1
  simp only [subInProof_87, valuationStrictBound, directSumSubspace, SubmoduleSystem.Hom.appIdentity_9, SubmoduleSystem.Hom.appEqTop]
  rw [← Finset.inf_univ_eq_iInf, SubmoduleSystem.Hom.appEqInf]
  simp only [Function.comp_def, Finset.inf_univ_eq_iInf]
  exact congrArg (SubmoduleSystem.Sub.directSum · ⊤) (iInf_congr fun i => ((A.act.hom (g J)).app_comap _ _).symm)
end Family

theorem tendstoGtMul {m : ℕ → ℕ} (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J) :
    Tendsto (fun J => m J * lamBinEntropy (m J) / σ.u J) σ.𝒰 (𝓝 0) :=
  tendstoGt_13 (f := fun _ => 0) (fun ε hε => (lamBound_2 σ).mono fun J hJImpl =>
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (valueNonneg_22 _)) (mul_pos hε hJImpl).le) (SubmoduleSubmoduleConditionCondition_2.filterConditionGtZero
        h) (by simp)
private theorem aevalIdentity_293 (ϑ : ℝ) (l : SubMatrixWordWordData A σ) : MatrixFilterCondition ϑ (mvPolynomialPolynomial_2 ϑ l).aevalIdentity_2 (mvPolynomialPolynomial_2 ϑ l).t l.aevalIdentity_2 l.t :=
  .squareAlt (expGt_9 σ ϑ) fun _ => rfl
private theorem aevalIdentity_413 (ϑ : ℝ) (l : SubMatrixWordWordData A σ) : MatrixFilterCondition (-ϑ) l.aevalIdentity_2 l.t (mvPolynomialPolynomial_2 ϑ l).aevalIdentity_2 (mvPolynomialPolynomial_2 ϑ l).t :=
  .squareAlt (expGt_7 σ ϑ) fun _ => (inv_smul_smul₀ (expPos_2 _ _).ne' _).symm
variable (d : ArakelovDegree A)
theorem monotoneInProof_6 (ϑ : ℝ) : Monotone (mvPolynomialPolynomial_2 ϑ : SubMatrixWordWordData A σ → SubMatrixWordWordData A σ) :=
  fun _ _ h => aevalIdentityIff_2.2 ((aevalIdentityIff_2.1 h).smul fun J => expInProof_19 (σ.u J) ϑ)
theorem addBound_27 (ϑ sumSubtypeAddSumSubtype : ℝ) (l : SubMatrixWordWordData A σ) : mvPolynomialPolynomial_2 sumSubtypeAddSumSubtype (mvPolynomialPolynomial_2 ϑ l) ≤ mvPolynomialPolynomial_2 (ϑ + sumSubtypeAddSumSubtype) l ∧ mvPolynomialPolynomial_2 (ϑ + sumSubtypeAddSumSubtype) l ≤ mvPolynomialPolynomial_2 sumSubtypeAddSumSubtype
    (mvPolynomialPolynomial_2 ϑ l) :=
  ⟨aevalIdentityIff_2.2 ((((aevalIdentity_293 sumSubtypeAddSumSubtype _).trans' (aevalIdentity_293 ϑ l)).trans' (aevalIdentity_413 _ l)).mono (by linarith)),
    aevalIdentityIff_2.2 ((((aevalIdentity_293 _ l).trans' (aevalIdentity_413 ϑ l)).trans' (aevalIdentity_413 sumSubtypeAddSumSubtype _)).mono (by linarith))⟩
theorem lBound (l : SubMatrixWordWordData A σ) : mvPolynomialPolynomial_2 0 l ≤ l :=
  aevalIdentityIff_2.2 (aevalIdentity_293 0 l)
theorem lBound_2 (ϑ : ℝ) (h : 0 ≤ ϑ) (l : SubMatrixWordWordData A σ) : l ≤ mvPolynomialPolynomial_2 ϑ l :=
  aevalIdentityIff_2.2 ((aevalIdentity_413 ϑ l).mono (by linarith))
private theorem valueEqZero_546 {φ : ℝ} {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l : κ
    → SubMatrixWordWordData A σ}
    (h : ∀ i, FilterExpCondition σ (-φ) (l i).t) : r d φ v l = 0 := by
  have h1 := (topMatrix_4 φ v).limBound d (fullTop φ) (tendstoGtIntegralIdentity_2 d φ)
      (tendstoGtCard_2 d φ v l)
  have h2 := (topMatrix_3 v h (neg_neg φ).le).limBound d (fullInProof_3 φ v) (tendstoGtCard_2 d φ v l)
    (tendstoGtIntegralIdentity_2 d _)
  linarith
theorem valueEqZero_86 (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ →
    SubMatrixWordWordData A σ) :
    r d φ v l = 0 :=
  valueEqZero_546 d v isEmptyElim
theorem matrixEqCard_3 (φ φ' : ℝ) (h : φ ≤ φ') {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v :
    Matrix ρ κ ℤ)
    (l : κ → SubMatrixWordWordData A σ) : r d φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ =>
        mvPolynomialPolynomial_2 (-φ) o) =
      r d φ v l + Fintype.card ρ * (φ' - φ) := by
  obtain ⟨h1, h2⟩ := fromColsGtInl (X := fun i => (Sum.elim l (fun _ => mvPolynomialPolynomial_2 (-φ) o) i).aevalIdentity_2)
    (t := fun i => (Sum.elim l (fun _ => mvPolynomialPolynomial_2 (-φ) o) i).t) h v (fun _ => aevalIdentityTop_2 φ) fun _ =>
        topAevalIdentity φ
  linarith [heightBound_7 d (l := l) h1, heightBound_7 d (l' := l) h2]
theorem subIdentity_32 (φ ϑ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ →
    SubMatrixWordWordData A σ) :
    r d (φ - ϑ) v (fun i => mvPolynomialPolynomial_2 ϑ (l i)) = r d φ v l := by
  linarith [heightBound_7 d (l := l)
    (matrixGt_10 (fun i => ((aevalIdentity_293 ϑ (l i)).singleIdentity_2 (v · i)).trans
      (singleIdentity_46 (X := fun i => (l i).aevalIdentity_2) (t := fun i => (l i).t) φ v i))
      (((topMatrix_2 φ (φ - ϑ)).mono (by linarith)).trans (topMatrix_4 φ v))),
    heightBound_7 d (l' := l)
    (matrixGt_10 (fun i => ((aevalIdentity_413 ϑ (l i)).singleIdentity_2 (v · i)).trans
      (singleIdentity_46 (X := fun i => (mvPolynomialPolynomial_2 ϑ (l i)).aevalIdentity_2) (t := fun i => (mvPolynomialPolynomial_2 ϑ (l i)).t) (φ - ϑ) v i))
      (((topMatrix_2 (φ - ϑ) φ).mono (by linarith)).trans (topMatrix_4 (φ - ϑ) v)))]
theorem matrixEqAdd_7 (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v
    : Matrix ρ κ ℤ)
    (l : κ → SubMatrixWordWordData A σ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → SubMatrixWordWordData A σ) :
    r d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') = r d φ v l + r d φ v' l' := by
  have z : ∀ (Y : κ' → submoduleAddSubmonoid A σ) s J, Matrix.fromCols (evalEqZero_3 (X := Y) (0 : Matrix ρ κ' ℤ) s J) (0 :
      Matrix ρ ρ' ℚ) = 0 := fun _ _ _ => by
    ext _ (_ | _) <;> simp [evalEqZero_3, detNeZero_2, singleIdentity_2]
  have e : ∀ J, integralIdentityAevalIdentity d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') J =
      integralIdentityAevalIdentity d φ v l J + integralIdentityAevalIdentity d φ v' l' J := fun J => by
    unfold integralIdentityAevalIdentity; rw [integralIdentityIdentity_16]; simp only [z]
    exact d.matrixEqAdd_5 (submoduleAddSubmonoid.word _ J) (submoduleAddSubmonoid.word _ J) _ _
  have := tendsto_nhds_unique (tendstoGtCard_2 d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l'))
    (((tendstoGtCard_2 d φ v l).add (tendstoGtCard_2 d φ v' l')).congr fun J => by rw [e, add_div])
  simp only [Fintype.card_sum, Nat.cast_add] at this; linarith
theorem mulBoundInProof_37 (φ : ℝ) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → SubMatrixWordWordData A σ)
    (q : Matrix κ κ' ℤ) (l' : κ' → SubMatrixWordWordData A σ) (h : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) :
    r d φ (v * q) l' ≤ r d φ v l := by
  simpa using heightBound_7 d (matrixGtTopMatrix v q (fun i i' hq => aevalIdentityIff_2.1 (h i i' hq)) (sub_self φ).le)
theorem addLeMatrix_3 (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v
    : Matrix ρ κ ℤ)
    (l : κ → SubMatrixWordWordData A σ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → SubMatrixWordWordData A σ) :
    r d φ v l + r d φ v' l' ≤ r d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l') := by
  have := (integralIdentityGt d (X := matrixGtTop ρ fun i => (l i).aevalIdentity_2) (X' := matrixGtTop ρ' fun i => (l' i).aevalIdentity_2)
    (fun J => Matrix.fromCols (evalEqZero_3 w (fun i => (l' i).t) J) 0) (fullInProof_3 φ v) (fullInProof_3 φ
        v')).limBound
    (((tendstoGtCard_2 d φ v l).add (tendstoGtCard_2 d φ v' l')).congr fun J => by rw [add_div])
    ((tendstoGtCard_2 d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l')).congr fun J => by
      unfold integralIdentityAevalIdentity; rw [integralIdentityIdentity_16]; rfl)
  simp only [Fintype.card_sum, Nat.cast_add] at this; linarith
private theorem mulBoundInProof_432 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {p p' : Matrix ρ ρ ℤ}
    (hp : p * p' = 1) (det : p.det = 1) (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) :
    r d φ (p * v) l ≤ r d φ v l := by
  have := (filterConditionIntegralIdentity d φ hp det v).limBound (tendstoGtCard_2 d φ (p * v) l)
      (tendstoGtCard_2 d φ v l)
  linarith
theorem mulBoundInProof_36 (φ : ℝ) {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ ℤ)
    (v : Matrix ρ κ ℤ)
    (l : κ → SubMatrixWordWordData A σ) : r d φ (p * v) l ≤ r d φ v l := by
  classical
  have t := addLeMatrix_3 d φ (0 : Matrix ρ Empty ℤ) Empty.elim v (p * v) l
  have m := mulBoundInProof_37 d φ (Matrix.fromBlocks v 0 (p * v) (0 : Matrix ρ' Empty ℤ)) (Sum.elim l
      Empty.elim)
    (Matrix.fromBlocks 0 1 0 0) (Sum.elim Empty.elim l) (by rintro (a | a) (b | b) h <;> simp_all
        [Matrix.one_apply])
  have e := mulBoundInProof_432 d (p := Matrix.fromBlocks 1 0 p 1) (p' := Matrix.fromBlocks 1 0 (-p) 1)
    (by simp [Matrix.fromBlocks_multiply]) (by simp [Matrix.det_fromBlocks_zero₁₂]) φ
    (Matrix.fromBlocks v 0 0 (0 : Matrix ρ' Empty ℤ)) (Sum.elim l Empty.elim)
  simp [Matrix.fromBlocks_multiply, matrixEqAdd_7, valueEqZero_86] at t m e
  linarith
theorem tendstoGtAtBot (l : SubMatrixWordWordData A σ) :
    Tendsto (fun φ => r d φ (fun _ _ : Unit => (1 : ℤ)) fun _ => l) atBot (𝓝 0) :=
  let ⟨c, hc⟩ := existsNormImp l
  tendsto_const_nhds.congr' ((eventually_le_atBot (-c)).mono fun φ h =>
    (valueEqZero_546 d _ fun _ => hc.mono (by linarith)).symm)
def linearIndependentEqInl (σ : UltrafilterFilterAtTopExpNonnegData) : PreorderMonotoneMonotoneShiftData (SubMatrixWordWordData A σ) where
  o := o
  sh := mvPolynomialPolynomial_2
  monotoneInProof_6 := monotoneInProof_6
  addBound_27 := addBound_27
  lBound := lBound
  lBound_2 := lBound_2
  r φ := fun v l => r d φ v l
  valueEqZero_86 := valueEqZero_86 d
  matrixEqCard_3 := matrixEqCard_3 d
  subIdentity_32 := subIdentity_32 d
  matrixEqAdd_7 := matrixEqAdd_7 d
  mulBoundInProof_37 := mulBoundInProof_37 d
  mulBoundInProof_36 := mulBoundInProof_36 d
  addLeMatrix_3 := addLeMatrix_3 d
  tendstoGtAtBot := tendstoGtAtBot d

variable {d} (R : (linearIndependentEqInl d σ).Real)
theorem subEqApp : ∃ a : R.C.Action (ℕ → renamingGroup MixedAlphabetIndex), ∀ g l, a.app g (R.U l) = R.U (valuationStrictBound g l) := by
  exact R.subEqApp valuationStrictBound (fun l => .of_eq (by cases l; simp [valuationStrictBound, A.act.one]))
    (fun g h l => .of_eq (by cases l; simp [valuationStrictBound, A.act.mul] <;> rfl)) (fun g => .of_eq (by
      simp only [valuationStrictBound, o, intermediateFieldGt, subringLinearMap]; congr 1; funext J
      exact ((A.act.hom (g J)).app_map _ _).trans (congrArg _ (A.act.hom (g J)).appEqTop)))
    (fun _ _ _ => .rfl) fun g φ _ _ _ _ => actAppGt d g φ
private theorem WordCondition.topBound_14 {l : SubMatrixWordWordData A σ} (h : l.WordCondition) :
    ∃ φ, mvPolynomialPolynomial_2 (-φ) o ≤ l ∧ MatrixFilterCondition 0 (submoduleAddSubmonoid.top A σ Unit) (matrixInProof_241 σ Unit φ) l.aevalIdentity_2 l.t :=
  let ⟨φ, hφ⟩ := h; ⟨φ, hφ, (topAevalIdentity φ).trans (aevalIdentityIff_2.1 hφ)⟩
theorem WordCondition.subEqTop_9 {l : SubMatrixWordWordData A σ} (h : l.WordCondition) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l.S J).map (l.t J) : A.M.Sub Unit) = ⊤ :=
  let ⟨_, _, h⟩ := h.topBound_14; h.submoduleMembership_2 (fullTop _)
theorem WordCondition.U {l : SubMatrixWordWordData A σ} (h : l.WordCondition) : R.U l ∈ R.C.L Unit ∧
    (∃ φ, R.C.scale φ R.C.o ≤ R.U l ∧ R.U l ≤ R.C.scale (-φ) R.C.o) ∧
    Tendsto (fun J => d.rationalMapDegreeDefect (l.S J) (l.t J) / σ.u J) σ.𝒰 (𝓝 (R.C.toLatticeSystem.logIndex (R.U l))) := by
  obtain ⟨φ, hφ, hb⟩ := h.topBound_14
  obtain ⟨c, hc⟩ := existsNormImp l
  have hWord_3 : ∀ ϑ l, R.U (mvPolynomialPolynomial_2 ϑ l) = R.C.scale (-ϑ) (R.U l) := R.hEqInProof_6
  have uo : R.U o = R.C.o := R.unitInProof
  have om : R.C.o ∈ R.C.L Unit := SubmoduleSystem.Sub.nIdentity R.C.o ▸ R.C.pow_mem Unit
  have lo : R.C.scale φ R.C.o ≤ R.U l := by simpa [hWord_3, uo] using R.mono hφ
  have hi : R.U l ≤ R.C.scale (-c) R.C.o := by
    simpa [hWord_3, uo] using R.mono (aevalIdentityIff_2.2 ((FilterExpCondition.topMatrix (X := l.aevalIdentity_2) hc).trans
        (topAevalIdentity (-c))))
  have sp : SubmoduleSystem.Sub.isUnitGtElim (fun _ _ : Unit => (1 : ℤ)) (fun _ => R.U l) = R.U l := by
    simp [SubmoduleSystem.Sub.isUnitGtElim, SubmoduleSystem.Sub.columnImage]
    convert SubmoduleSystem.Sub.matrixEqS (R.U l); ext ⟨⟩ ⟨⟩; simp
  have hvalImpl : _ = r d φ _ (fun _ => l) - _ := R.value φ (fun _ _ : Unit => (1 : ℤ)) _
  simp only [sp] at hvalImpl
  rw [show R.C.subInProof φ (R.U l) = R.U l from sup_eq_left.2 (by rwa [SubmoduleSystem.Sub.nIdentity])] at hvalImpl
  refine ⟨(ClosedSubmoduleSystem.relIff (R.mem l)).2 (ne_top_of_le_ne_top
    (R.C.fin _ (ClosedSubmoduleSystem.hSTendstoMem φ om)).2 (R.C.toMeasuredSubmoduleSystem.relBound _ lo)),
    ⟨max φ c, (ClosedSubmoduleSystem.subAddCancelSubNonnegLe (le_max_left _ _) (R.C.L_le_C _ om)).trans lo,
    hi.trans (ClosedSubmoduleSystem.subAddCancelSubNonnegLe (neg_le_neg (le_max_right _ _)) (R.C.L_le_C _ om))⟩, ?_⟩
  rw [hvalImpl]
  exact tendstoGt_13 ((matrixGt_10 (fun _ => MatrixFilterCondition.of_eqImpl fun J => by ext ⟨⟩; simp [singleIdentity_2])
      hb).integralIdentity_7 d
    (fullInProof_3 φ (fun _ _ : Unit => (1 : ℤ)))) (((MatrixFilterCondition.of_eqImpl fun J => by ext ⟨⟩; simp [singleIdentity_2]).trans
      (singleIdentity_46 (X := fun _ : Unit => l.aevalIdentity_2) (t := fun _ => l.t) φ (fun _ _ => 1) ())).integralIdentity_7 d
        (hb.submoduleMembership_2 (fullTop φ))) (tendstoGtCard_2 d φ _ fun _ => l)
end SubMatrixWordWordData
end ArithmeticProofFramework
