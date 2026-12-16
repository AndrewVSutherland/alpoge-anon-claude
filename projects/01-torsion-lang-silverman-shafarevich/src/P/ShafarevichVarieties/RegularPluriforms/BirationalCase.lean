import P.ShafarevichVarieties.RegularPluriforms.TangentTangentSmoothHypersurfaces
import P.ShafarevichVarieties.GeneralTypeCase.EvalEqFderiv

set_option autoImplicit false

open MvPolynomial Set IntermediateField NumberField IsDedekindDomain ProjectiveVarieties.BirationalCase

namespace ProjectiveVarieties.B
open LatticeSubmoduleCondition_2
theorem LatticeSubmoduleCondition_2.idealInclusion (o : RingsProductRootAdaptData) (mapDomainEqDegree : CharZeroIsAlgClosureCondition_2) (sl : NumberFieldIsAlgClosureCondition_3) {N n d : ℕ} {K Ω R : Type} [Field K] [NumberField K] [Field Ω] [Field R] [Algebra K Ω] [IsAlgClosure K Ω] [Algebra Ω R]
    [Algebra K R] [IsScalarTower K Ω R] (S : Finset (HeightOneSpectrum (𝓞 K))) : ∃ s : Finset (Ideal (AddSubmonoidSubmoduleCarrier N K)), ∀ I, (IsSmoothIsSaturatedCondition n d S I ∧ ∃ (x : Fin N → R) (l : Fin N),
      IsFunctionField (I.map (map (algebraMap K Ω))) x ∧ x l = 1) → ∃ J ∈ s, Birational K I J := by
  refine by_contra fun c => c ⟨∅, fun I₀ ⟨g₀, x₀, l₀, h₀, e₀⟩ => (c ?_).elim⟩
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : Finite (R ≃ₐ[Ω] R) := o.isAlgClosedCharZero Ω R (o.sub K Ω R _ (adjoin K (range x₀)).val ((totalDegreeIffEval h₀ e₀ rfl).elim (g₀.2.2.1 _)) ((congrArg FG (finiteDimensionalNeIsIntegral h₀.2)).mp (fg_adjoin_of_finite (finite_range x₀))) ⟨fun w =>
    isAlgebraic_algebraMap (⟨w, adjoin.mono Ω _ _ Subtype.range_coe.ge ((evalEqSuccAbove h₀).ge trivial)⟩ : adjoin Ω (range (adjoin K (range x₀)).val))⟩)
  refine evalEqFderiv (q := fun I W => ∃ (x : Fin N → R) (l : Fin N), IsFunctionField (I.map (map (algebraMap K Ω))) x ∧ x l = 1 ∧ W = adjoin K (range x))
    (mapDomainEqDegree K Ω R {((Nat.card (R ≃ₐ[Ω] R) * ∏ w ∈ S, Ideal.absNorm w.asIdeal : ℕ) : K)⁻¹} {W | ∃ I, IsSmoothIsSaturatedCondition n d S I ∧ ∃ (x : Fin N → R) (l : Fin N),
      IsFunctionField (I.map (map (algebraMap K Ω))) x ∧ x l = 1 ∧ W = adjoin K (range x)} (o.smoothHypersurfaces_7 K (fg_of_noetherian ⊤)) (finite_singleton _) this ?_ ?_)
    (fun I ⟨g, x, l, h, e⟩ => ⟨_, ⟨I, g, x, l, h, e, rfl⟩, x, l, h, e, rfl⟩) fun W J _ ⟨x, l, h, e, w⟩ => ⟨{J}, fun I _ ⟨x', l', h', e', w'⟩ => ⟨J, Finset.mem_singleton_self J, ?_⟩⟩
  · rintro _ ⟨I, -, x, l, h, e, rfl⟩
    obtain ⟨y, v⟩ := totalDegreeIffEval h e rfl
    exact ⟨(congrArg FG (finiteDimensionalNeIsIntegral v.2)).mp (fg_adjoin_of_finite (finite_range y)), aMemIntermediateField h e, evalEqSuccAbove h⟩
  · rintro _ ⟨I, g, x, l, h, e, rfl⟩ _ ⟨I', g', x', l', h', e', rfl⟩ O σ α β t i a u v
    exact sl N n d K Ω R S I I' x x' O σ α β g g' h h' (mvPolynomialIdentity O (mul_ne_zero Nat.card_pos.ne' (Finset.prod_ne_zero_iff.2 fun w _ => mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot)) (t _ rfl)) i a
      fun i j => ⟨u _ (div_mem (subset_adjoin K _ ⟨i, rfl⟩) (subset_adjoin K _ ⟨j, rfl⟩)), v _ (div_mem (subset_adjoin K _ ⟨i, rfl⟩) (subset_adjoin K _ ⟨j, rfl⟩))⟩
  obtain ⟨y, v⟩ := totalDegreeIffEval h e w
  obtain ⟨y', v'⟩ := totalDegreeIffEval h' e' w'
  have k : ∀ I : Ideal (AddSubmonoidSubmoduleCarrier N K), I.map (map (algebraMap K K)) = I := fun I => (congrArg (Ideal.map · I) (RingHom.ext MvPolynomial.map_id)).trans I.map_id
  exact ⟨W, inferInstance, inferInstance, y', y, (k I).symm ▸ v', (k J).symm ▸ v⟩

theorem birationalCase : RingsProductRootAdaptData → CharZeroIsHomogeneousCondition_2 → CharZeroInrBoundCondition → CharZeroIsAlgClosureCondition_2 → NumberFieldIsAlgClosureCondition_3 → BirationalCase.NumberFieldHeightOneSpectrum → BirationalCase.NumberFieldHeightOneSpectrum_2 := by
  intro o _ _ mapDomainEqDegree sl ge N n d K _ _ S
  obtain ⟨T, h⟩ := ge N n d K S
  refine evalEqFderiv T.finite_toSet h ?_
  rintro J I₀ - ⟨R, _, _, -, z, -, v⟩
  let _ : Algebra K R := ((algebraMap (AlgebraicClosure K) R).comp (algebraMap K _)).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) R := .of_algebraMap_eq' rfl
  refine (LatticeSubmoduleCondition_2.idealInclusion (N := N) (n := n) (d := d) (Ω := AlgebraicClosure K) (R := R) o mapDomainEqDegree sl S).imp fun s u I g ⟨R', _, _, x, z', a, v'⟩ => u I ⟨g, ?_⟩
  obtain ⟨φ⟩ := topEqAlg v' v
  obtain ⟨P, p, q, -⟩ := g.1.integral _ (algebraMap K (AlgebraicClosure K))
  obtain ⟨l, m⟩ := not_forall.1 (mt (q 1).2 ((Ideal.ne_top_iff_one P).1 p.ne_top))
  obtain ⟨b, e⟩ := idealEqLog (l := l) a fun y => m ⟨1, by rw [pow_one, mul_one, a.1 _ 1 (isHomogeneous_X _ l), aeval_X, y]⟩
  exact ⟨_, l, algebraicIndependentEqZero φ b e⟩
end ProjectiveVarieties.B
