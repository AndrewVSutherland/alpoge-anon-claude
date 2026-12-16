module
public import P.BinaryFormInterpolation.RationalMapPullbacks.MonotoneSubmonoidEnd
public import P.EntropyEstimates.ScaleWindowEstimates.IdealInclusion

@[expose] public section

open Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.SubfieldMassSubConeData.PrimeSubfieldCondition_7

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.BinaryForms ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.SubalgebraAbsoluteValueCondition ArtinLSeries.Filter

section Closure

variable {p : ℕ} [Fact p.Prime]

theorem algebraMapIdentity_520 (f g : (ZMod p)[X]) :
    maxNatDegree (f.map (algebraMap (ZMod p) (PrimeFieldClosure p))) (g.map (algebraMap (ZMod p) (PrimeFieldClosure p))) = maxNatDegree f g := by
  simp only [maxNatDegree, Polynomial.natDegree_map]

theorem algebraMapEqBaseChange (a b : ZMod p) :
    matrixIdentity_3 (algebraMap (ZMod p) (PrimeFieldClosure p) a) (algebraMap (ZMod p) (PrimeFieldClosure p) b) = onePointEmbedding (K := PrimeFieldClosure p) p (matrixIdentity_3 a b) := by
  unfold matrixIdentity_3
  by_cases ha : a = 0
  · simp [ha, onePointEmbedding]
  · have ha' : algebraMap (ZMod p) (PrimeFieldClosure p) a ≠ 0 := (_root_.map_ne_zero _).mpr ha
    simp [ha, ha', onePointEmbedding, map_div₀]

theorem onePointIdentity_4 : onePointEmbedding (K := PrimeFieldClosure p) p (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty := by
  simp [onePointEmbedding]

theorem onePointZMod_33 (v : ZMod p) :
    onePointEmbedding (K := PrimeFieldClosure p) p (v : OnePoint (ZMod p)) = ((algebraMap (ZMod p) (PrimeFieldClosure p) v : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
  simp [onePointEmbedding]

theorem subfieldOnePoint_2 (f g : (ZMod p)[X]) (x : OnePoint (ZMod p)) :
    onePointSubfield_5 f g (onePointEmbedding (K := PrimeFieldClosure p) p x) = onePointEmbedding (K := PrimeFieldClosure p) p (onePoint_4 f g x) := by
  unfold onePointSubfield_5 subfieldInProof_69
  cases x with
  | infty =>
    rw [onePointIdentity_4]
    simp only [onePoint_4, OnePoint.elim_infty, algebraMapIdentity_520, Polynomial.coeff_map]
    exact algebraMapEqBaseChange _ _
  | coe v =>
    rw [onePointZMod_33]
    simp only [onePoint_4, OnePoint.elim_some, Polynomial.eval_map, Polynomial.eval₂_at_apply]
    exact algebraMapEqBaseChange _ _

theorem elimVAdd_2 (f g : (ZMod p)[X]) (x : OnePoint (ZMod p)) :
    elimVAdd (onePointEmbedding (K := PrimeFieldClosure p) p x) (f.map (algebraMap (ZMod p) (PrimeFieldClosure p))) (g.map (algebraMap (ZMod p) (PrimeFieldClosure p))) =
      (elimVAdd x f g).map (algebraMap (ZMod p) (PrimeFieldClosure p)) := by
  cases x with
  | infty =>
    rw [onePointIdentity_4]
    simp only [elimVAdd, OnePoint.elim_infty]
  | coe v =>
    rw [onePointZMod_33]
    simp only [elimVAdd, OnePoint.elim_some, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C]

theorem vAdd_6 (D : ℕ) (q : (ZMod p)[X]) (x : OnePoint (ZMod p)) :
    vAdd (onePointEmbedding (K := PrimeFieldClosure p) p x) D (q.map (algebraMap (ZMod p) (PrimeFieldClosure p))) = vAdd x D q := by
  cases x with
  | infty =>
    rw [onePointIdentity_4]
    simp only [vAdd, OnePoint.elim_infty, Polynomial.natDegree_map]
  | coe v =>
    rw [onePointZMod_33]
    simp only [vAdd, OnePoint.elim_some]
    exact (Polynomial.eq_rootMultiplicity_map (algebraMap (ZMod p) (PrimeFieldClosure p)).injective v).symm

theorem subfieldVAdd (f g : (ZMod p)[X]) (x : OnePoint (ZMod p)) (hx : onePoint_4 f g x = x) :
    onePointSubfield_5 f g (onePointEmbedding (K := PrimeFieldClosure p) p x) = onePointEmbedding (K := PrimeFieldClosure p) p x ∧
      vAddElimVAdd f g (onePointEmbedding (K := PrimeFieldClosure p) p x) = vAdd x (maxNatDegree f g) (elimVAdd x f g) := by
  have h1 := subfieldOnePoint_2 f g x
  rw [hx] at h1
  refine ⟨h1, ?_⟩
  unfold vAddElimVAdd
  rw [h1]
  exact (congrArg (vAdd (onePointEmbedding (K := PrimeFieldClosure p) p x) (maxNatDegree f g)) (elimVAdd_2 f g x)).trans (vAdd_6 _ _ x)

end Closure

section Identity

variable {k : Type} [Field k]

theorem zModEqOne_11 : maxNatDegree (1 : k[X]) X = 1 := by
  simp [maxNatDegree]

theorem onePointEqX (x : OnePoint k) : onePoint_4 (1 : k[X]) X x = x := by
  cases x with
  | infty => simp [onePoint_4, zModEqOne_11, matrixIdentity_3, Polynomial.coeff_one]
  | coe v => simp [onePoint_4, matrixIdentity_3]

theorem vAddEqOne (x : OnePoint k) : vAdd x 1 (elimVAdd x (1 : k[X]) X) = 1 := by
  cases x with
  | infty => simp [vAdd, elimVAdd]
  | coe v => simp [vAdd, elimVAdd, Polynomial.rootMultiplicity_X_sub_C_self]

end Identity

section CoprimeCardCondition

variable {p : ℕ} [Fact p.Prime]

theorem injectiveGtIdealInclusion_2 : Function.Injective fun v : Fin 3 => SpecAlgebraicClosureCarrier.idealInclusion p (mulEqZero v) := by
  intro i j h
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  fin_cases i <;> fin_cases j <;> simp [SpecAlgebraicClosureCarrier.idealInclusion, mulEqZero] at h ⊢
  all_goals first | exact h1 (by linear_combination h) | exact h1 (by linear_combination -h)

theorem idealInclusionEqV (v : Fin 3) : idealInclusion_2 p (SpecAlgebraicClosureCarrier.idealInclusion p (mulEqZero v)) = v := by
  have hinj := injectiveGtIdealInclusion_2 (p := p)
  unfold idealInclusion_2
  split_ifs with h0 h1
  · exact (hinj h0).symm
  · exact (hinj h1).symm
  · fin_cases v
    · exact absurd rfl h0
    · exact absurd rfl h1
    · rfl

theorem sumIdentity_105 {β : Type*} [AddCommMonoid β] (f : Fin 3 → β) :
    ∑ x ∈ onePointZMod_16 p, f (idealInclusion_2 p x) = ∑ v, f v := by
  classical
  unfold onePointZMod_16
  rw [Finset.sum_image (fun a _ b _ h => injectiveGtIdealInclusion_2 h)]
  exact Finset.sum_congr rfl fun v _ => by rw [idealInclusionEqV]

theorem cardIdentity_71 : (onePointZMod_16 p).card = 3 := by
  classical
  unfold onePointZMod_16
  rw [Finset.card_image_of_injective _ injectiveGtIdealInclusion_2]
  simp

theorem idealInclusionEqX {x : OnePoint (ZMod p)} (hx : x ∈ onePointZMod_16 p) : SpecAlgebraicClosureCarrier.idealInclusion p (mulEqZero (idealInclusion_2 p x)) = x := by
  classical
  unfold onePointZMod_16 at hx
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
  rw [idealInclusionEqV]

theorem idealInclusionMembership (v : Fin 3) : SpecAlgebraicClosureCarrier.idealInclusion p (mulEqZero v) ∈ onePointZMod_16 p := by
  classical
  unfold onePointZMod_16
  exact Finset.mem_image.2 ⟨v, Finset.mem_univ _, rfl⟩

theorem yIdentity_4 (x : OnePoint (ZMod p)) : ∃ t : SpecAlgebraicClosureCarrier, SpecAlgebraicClosureCarrier.idealInclusion p t = x := by
  cases x with
  | infty => exact ⟨none, rfl⟩
  | coe k =>
    refine ⟨some ((k.val : ℕ) : ℤ), ?_⟩
    show ((((k.val : ℕ) : ℤ) : ZMod p) : OnePoint (ZMod p)) = (k : OnePoint (ZMod p))
    simp

end CoprimeCardCondition

end ArtinLSeries.Filter.SubfieldMassSubConeData.PrimeSubfieldCondition_7
