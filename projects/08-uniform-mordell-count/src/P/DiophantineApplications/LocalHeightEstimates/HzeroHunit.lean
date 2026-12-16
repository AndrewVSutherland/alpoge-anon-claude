module
public import P.DiophantineApplications.LocalHeightEstimates.ArithmeticFrameCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent
open NumberField Arithmetic.V

variable {k L F : Type} [Field k] [Field L] [Algebra k L] [Field F] [NumberField F]

open Classical in
private def linearMapGt (z : PointImpl L F) (S Ξ : Finset L) (w : FinitePlace F) : Finset L :=
  Ξ.filter fun u => (∀ c ∈ S, w (z.val c) = 1) → w (z.val u) = 1

private lemma iffUnfoldMemFilter {z : PointImpl L F} {S Ξ : Finset L} {w : FinitePlace F} {u : L} :
    u ∈ linearMapGt z S Ξ w ↔ u ∈ Ξ ∧ ((∀ c ∈ S, w (z.val c) = 1) → w (z.val u) = 1) := by
  classical
  unfold linearMapGt
  rw [Finset.mem_filter]

private lemma hunitAbsurd {z : PointImpl L F} {S Ξ : Finset L} {w : FinitePlace F} (powerSeriesCoeff_13 : Ξ.Nonempty)
    (hunit : (∀ c ∈ S, w (z.val c) = 1) → ∃ u ∈ Ξ, w (z.val u) = 1) : (linearMapGt z S Ξ w).Nonempty := by
  by_cases hS : ∀ c ∈ S, w (z.val c) = 1
  · obtain ⟨u, hu, hw⟩ := hunit hS
    exact ⟨u, iffUnfoldMemFilter.2 ⟨hu, fun _ => hw⟩⟩
  · obtain ⟨u, hu⟩ := powerSeriesCoeff_13
    exact ⟨u, iffUnfoldMemFilter.2 ⟨hu, fun h => absurd h hS⟩⟩

theorem hzeroHunit : NumberFieldDerivationCondition_2 := by
  intro k L F _ _ _ _ _ M _ D z S Ξ E powerSeriesCoeff_13 hzeroImpl hunit finsuppSingle_53
  classical
  choose a ha using fun i (v : InfinitePlace F) =>
    Finset.exists_mem_eq_sup' (powerSeriesCoeff_13 i) (fun u => v (z.val (D i u / u)))
  choose b hb using fun i (w : FinitePlace F) =>
    Finset.exists_mem_eq_sup' (hunitAbsurd (z := z) (S := S) (w := w) (powerSeriesCoeff_13 i) (hunit w i))
      (fun u => w (z.val (D i u / u)))
  have hMinLeMax_3 : ∀ i v, a i v ∈ Ξ i := fun i v => (ha i v).1
  have hMinLeMax : ∀ i w, b i w ∈ Ξ i := fun i w => (iffUnfoldMemFilter.1 (hb i w).1).1
  refine ⟨fun i v => v (z.val (D i (a i v) / a i v)), fun i w => w (z.val (D i (b i w) / b i w)),
    fun i v => ?_, fun i w => ?_, fun i => ?_, fun i v u hu => ?_, fun i w u hu hadm => ?_,
    fun i v => ⟨a i v, hMinLeMax_3 i v, rfl⟩, ?_⟩
  · exact (AbsoluteValue.pos_iff _).2 (hzeroImpl i _ (hMinLeMax_3 i v))
  · exact (AbsoluteValue.pos_iff _).2 (hzeroImpl i _ (hMinLeMax i w))
  · refine ((Ξ i).finite_toSet.biUnion fun u hu =>
      FinitePlace.hasFiniteMulSupport (hzeroImpl i u hu)).subset fun w hw => ?_
    exact Set.mem_biUnion (hMinLeMax i w) hw
  · exact (Finset.le_sup' (fun u => v (z.val (D i u / u))) hu).trans_eq (ha i v).2
  · exact (Finset.le_sup' (fun u => w (z.val (D i u / u))) (iffUnfoldMemFilter.2 ⟨hu, hadm⟩)).trans_eq (hb i w).2
  · exact finsuppSingle_53 a b hMinLeMax_3 hMinLeMax fun w hS i => (iffUnfoldMemFilter.1 (hb i w).1).2 hS

end Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent
