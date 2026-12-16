import P.TranscendenceValuations.PrimeReductionFilters.HImageDisjoint
import P.TranscendenceValuations.PrimeReductionFilters.Split
import P.TranscendenceValuations.UltraproductPlaces.OfPrimeLocalSubring
import P.TranscendenceValuations.PrimeReductionFilters.Module

set_option autoImplicit false
noncomputable section
namespace UniformBounds.KerSubtypeAndTheory
open MvPolynomial Filter ValuationHeightToolkit
open UniformBoundedness.ReductionModP (filterInProof ValuationSubringOverCondition submoduleInProof_2 subringMvPolynomial_3)
open UniformBoundedness.RelativeReductionModP (subringPadicAlgCl Wf KillingFormToSubmoduleCondition)
open UniformBoundedness.RelativeReductionModP.FgDefMulInvCancelRightTheory

theorem hom {k K : Type} [Field k] [IsAlgClosed k] [Field K] (f : k →+* K) :
    ∃ (O : ValuationSubring K) (φ : k →+* O) (ξ : O →+* k), (∀ c, (φ c : K) = f c) ∧ ∀ c, ξ (φ c) = c := by
  let e : k ≃+* f.range := RingEquiv.ofBijective f.rangeRestrict ⟨f.rangeRestrict.injective, f.rangeRestrict_surjective⟩
  obtain ⟨O, h, ξ, h1, -⟩ := valuationIff_8 f.range e.symm.toRingHom
  refine ⟨O, f.codRestrict O.toSubring fun c => h ⟨c, rfl⟩, ξ, fun _ => rfl, fun c => ?_⟩
  exact (h1 (e c)).trans (e.symm_apply_apply c)

theorem evalEqZero_169 {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (W : Wf k) (r : KillingFormToSubmoduleCondition W) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ filterInProof) (n : ℕ → ℕ) (T : ℕ → (Σ a, Fin (n a)) → k)
    (h : ∀ a, ∀ᶠ p in U, valueGroupInProof (W k p) (fun i => T p ⟨a, i⟩) = 1) : ∃ T' : (Σ a, Fin (n a)) → k, (∀ a, ∃ i, T' ⟨a, i⟩ ≠ 0) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [subringPadicAlgCl k Ω] (P : MvPolynomial (Σ a, Fin (n a)) Ω) (d : ℕ →₀ ℕ),
      P.IsWeightedHomogeneous (fun v => Finsupp.single v.1 1) d →
      (∀ᶠ p in U, (W Ω p).valuation (P.eval (algebraMap k Ω ∘ T p)) < 1) → P.eval (algebraMap k Ω ∘ T') = 0 := by
  haveI : subringPadicAlgCl k k := ⟨⟨∅, Subsingleton.elim _ _⟩, fun a _ => (⊥ : IntermediateField k k).algebraMap_mem a⟩
  have hm : ∀ c, ∀ᶠ p in U, c ∈ W k p := fun c => (r.mem k c).filter_mono hU
  have hT : ∀ v, ∀ᶠ p in U, T p v ∈ W k p := fun v => (h v.1).mono fun p e =>
    ((W k p).valuation_le_one_iff _).1 (le_of_le_of_eq
      (Finset.le_sup (f := fun i => (W k p).valuation (T p ⟨v.1, i⟩)) (Finset.mem_univ v.2)) e)
  obtain ⟨I, pr, hI⟩ := isPrimeIffEval (W k) U T hm hT
  obtain ⟨O, φ, ξ, h1, h2⟩ := hom ((algebraMap _ I.ResidueField).comp (C : k →+* MvPolynomial (Σ a, Fin (n a)) k))
  obtain ⟨T', t0, t1⟩ := surjectiveIffValuation (algebraMap _ I.ResidueField) O φ ξ h1 h2 fun a => by
    by_contra g
    have g1 : ∀ i : Fin (n a), ∀ᶠ p in U, (W k p).valuation (T p ⟨a, i⟩) < 1 := fun i => by
      have := (hI _).1 (Ideal.algebraMap_residueField_eq_zero.1 (not_not.1 (not_exists.1 g i)))
      simpa only [eval_X] using this
    obtain ⟨p, p1, p2⟩ := ((eventually_all.2 g1).and (h a)).exists
    exact ((Finset.sup_lt_iff (bot_le.trans_lt zero_lt_one)).2 fun i _ => p1 i).ne p2
  refine ⟨T', t0, fun Ω _ _ _ P d hP hvImpl => ?_⟩
  obtain ⟨m, g, Q, li, hQ, ev⟩ := split (k := k) _ d P hP
  rw [ev]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [t1 (Q i) d (hQ i) (Ideal.algebraMap_residueField_eq_zero.2 ((hI _).2 ?_)), zero_smul]
  filter_upwards [hvImpl, (r.map k Ω (Algebra.ofId k Ω)).filter_mono hU, (r.ind k Ω (Fin m) g li).filter_mono hU,
    eventually_all.2 fun j => evalMemCard (W k) U T hm hT (Q j)] with p a1 a2 a3 a4Impl
  obtain ⟨β, hβ⟩ := existsMatrix_5 (algebraMap k Ω) a2
  letI : subringMvPolynomial_3 (W k p) (W Ω p) := ⟨β, hβ⟩
  have z := (submoduleIffValuation_2 (((W Ω p).valuation_le_one_iff _).1 a1.le)).2 a1
  rw [ev, submoduleIdentity_51 g a3 _ _ fun j _ => a4Impl j] at z
  exact (submoduleIffValuation_2 (a4Impl i)).1
    (linearIndependent_iff'.1 a3 Finset.univ (fun j => submoduleInProof_2 (W k p) (eval (T p) (Q j))) z i (Finset.mem_univ i))

theorem pullIdentity : UniformBounds.CharZeroIsAlgClosedCondition_3 := fun W r U hU n T h => evalEqZero_169 W r U hU n T h

end UniformBounds.KerSubtypeAndTheory
