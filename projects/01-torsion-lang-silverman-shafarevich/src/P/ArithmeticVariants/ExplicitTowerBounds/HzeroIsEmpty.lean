import P.ArithmeticVariants.ExplicitTowerBounds.TowerConditionTowerCondition

noncomputable section
namespace Arithmetic.PointsImpl
open Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open MvPolynomial AbcStatement Height Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open Fintype (card)
open Arithmetic.RelativeForm (EtalePointTangentFrames DerivationPderivCondition heightImpl)
variable {F : Type} [Field F]

private theorem boundedDegreeRename {σ τ : Type} {g : ℕ} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ} (h : Bounded g P) : Bounded g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem boundedDegreeMvPolynomial_3 {σ : Type} (g : ℕ) : Bounded g (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

private theorem arithmeticEqAeval_2 {γ ι : Type} (c : γ → F) (x : ι → F) (f : MvPolynomial ι ℤ) :
    Arithmetic.V.derivationInProof_2 c x (rename Sum.inr f) = aeval x f := by
  rw [Arithmetic.V.derivationInProof_2, coe_eval₂Hom, eval₂_rename, Sum.elim_comp_inr, aeval_def, algebraMap_int_eq]

private theorem renameEqAlgebraMap {γ ι : Type} (c : γ → F) (f : MvPolynomial ι ℤ) :
    subst c (rename Sum.inr f) = map (algebraMap ℤ F) f := by
  rw [subst, aeval_rename, Sum.elim_comp_inr]
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, map_X]

private theorem aevalEqMatrix_8 {γ σ : Type} {r : ℕ} (c : γ → F) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
    (x : σ ⊕ Fin r → F) :
    aeval x (matrixDependent fun i => subst c (rename Sum.inr (ρ i))) =
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det := by
  rw [matrixDependent, AlgHom.map_det]
  congr 1
  ext i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, renameEqAlgebraMap, pderiv_map,
    aeval_map_algebraMap]

private theorem derivationEqAeval_5 {γ ι : Type} (c : γ → F) (x : ι → F) (l : ι) (f : MvPolynomial ι ℤ) :
    Arithmetic.V.derivationInProof_2 c x (pderiv (Sum.inr l) (rename Sum.inr f)) = aeval x (pderiv l f) := by
  rw [pderiv_rename Sum.inr_injective, arithmeticEqAeval_2]

private def emptyElim_10 (σ : Type) [Fintype σ] {r : ℕ} (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) : IsAlgClosedCharZeroCondition_2 σ r where
  γ := Empty
  c := Empty.elim
  s := card σ
  e := (Fintype.equivFin σ).symm.toEmbedding
  R := fun _ => 0
  ρ := fun i => rename Sum.inr (ρ i)

private theorem iMemUniv {σ : Type} [Fintype σ] {r : ℕ} (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (i : σ) :
    i ∈ Finset.univ.map (emptyElim_10 σ ρ).e :=
  Finset.mem_map.2 ⟨Fintype.equivFin σ i, Finset.mem_univ _, (Fintype.equivFin σ).symm_apply_apply i⟩

theorem hzeroIsEmpty : MvPolynomialBoundedDegreeCondition_10 := by
  intro F _ _ σ _ _ r g ρ x v hρ hx hvImpl
  obtain ⟨hzeroImpl, hjacImpl, hSpanGtWithLp, htan⟩ := hvImpl
  have : IsEmpty (emptyElim_10 σ ρ).γ := inferInstanceAs (IsEmpty Empty)
  have tangent : ∀ s, DerivationPderivCondition (emptyElim_10 σ ρ) Empty.elim x (v s) := fun s i => by
    rw [← htan s i]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm]
    exact congrArg (v s l * ·) (derivationEqAeval_5 _ x l (ρ i))
  refine ⟨emptyElim_10 σ ρ, Empty.elim, Matrix.of fun k => v ((emptyElim_10 σ ρ).e k),
    ⟨Fintype.card_eq_zero.trans_le (Nat.zero_le g), fun _ => boundedDegreeMvPolynomial_3 g, fun i => boundedDegreeRename Sum.inr_injective (hρ i)⟩,
    ⟨hx, fun i => (arithmeticEqAeval_2 _ x (ρ i)).trans (hzeroImpl i), ?_, ?_, hSpanGtWithLp, tangent, ?_, ?_⟩,
    rfl, by simp only [heightImpl, Fintype.sum_empty, add_zero], fun i => rfl⟩
  · exact (aevalEqMatrix_8 _ ρ x).trans_ne hjacImpl
  · refine ⟨fun i hi => absurd (iMemUniv ρ i) hi, fun w hw _ => funext fun l => hw l ?_⟩
    exact iMemUniv ρ l
  · intro i j
    simp only [Matrix.of_apply, hSpanGtWithLp, (emptyElim_10 σ ρ).e.injective.eq_iff]
  · exact fun k => ⟨tangent _, fun i hi => absurd (iMemUniv ρ i) hi⟩

end Arithmetic.PointsImpl
