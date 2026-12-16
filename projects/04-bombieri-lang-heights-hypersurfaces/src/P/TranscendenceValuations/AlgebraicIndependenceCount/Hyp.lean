import P.TranscendenceValuations.AlgebraicIndependenceCount.AlgebraicIndependentEncard
import P.TranscendenceValuations.AlgebraicIndependenceCount.RestrictTotalDegreeMemRestrictTotalDegree
import P.TranscendenceValuations.AlgebraicIndependenceCount.Opt
import P.TranscendenceValuations.AlgebraicIndependenceCount.NatDegreeNeEval
import P.TranscendenceValuations.AlgebraicIndependenceCount.DegreeOfProdPowMemGraded
set_option autoImplicit false

noncomputable section
namespace UniformPoints.GradedMonoidProdPowMemGradedTheory.S
open MvPolynomial IntermediateField Set Module GT
variable {k L : Type} [Field k] [Field L] [Algebra k L]
theorem hyp {n : ℕ} {w : Option (Fin n) → L} (tb : IsTranscendenceBasis k (w ∘ some)) :
    ∃ R : MvPolynomial (Fin (n + 1)) k, aeval (w ∘ finSuccEquiv n) R = 0 ∧ ∀ P, aeval (w ∘ finSuccEquiv n) P = 0 → R ∣ P := by
  have vAddRingChar : (fun o : Option (Fin n) => o.elim (w none) (w ∘ some)) = w := funext (by rintro (_ | _) <;> rfl)
  have sumLeMul : ¬ AlgebraicIndependent k w := fun i => (tb.1.option_iff_transcendental (w none)).1 (vAddRingChar.symm ▸ i) (tb.isAlgebraic.1 _)
  obtain ⟨R, z, p⟩ := (RingHom.ker_isPrime (aeval (R := k) w)).exists_mem_prime_of_ne_bot (mt algebraicIndependent_iff_ker_eq_bot.2 sumLeMul)
  have a := UniformPoints.PrimeRenameIffIsoTheory.S.degreeOfEqMinpoly (a := w none) tb.1 p (vAddRingChar.symm ▸ z)
  rw [vAddRingChar] at a
  refine ⟨rename (finSuccEquiv n).symm R, ?_, fun P u => ?_⟩
  · rw [aeval_rename, Function.comp_assoc, Equiv.self_comp_symm]; exact z
  · have := map_dvd (rename (finSuccEquiv n).symm) (a.1 (rename (finSuccEquiv n) P) (by rwa [aeval_rename]))
    rwa [rename_rename, Equiv.symm_comp_self, rename_id_apply] at this
theorem idealMemAdjoin {n : ℕ} (D : Fin n → Derivation k L L) (j : ℕ) (g : L) : Regular D j g ↔ g ∈ UniformBounds.ratFuncSubmodule D j := by
  refine ⟨fun h => UniformBounds.submoduleIff_5.2 fun O o => ?_, fun h O o o' => ?_⟩
  · obtain ⟨a, u, e⟩ := h O o.1 o.2
    refine ⟨fun i => u i, fun i => (u i).2, ?_⟩
    rw [one_mul, ← map_pow]
    exact (O.valuation_le_iff _ _).2 ⟨a, e.symm⟩
  · obtain ⟨u, hu, l⟩ := UniformBounds.submoduleIff_5.1 h O ⟨o, o'⟩
    rw [one_mul, ← map_pow] at l
    obtain ⟨a, e⟩ := (O.valuation_le_iff _ _).1 l
    exact ⟨a, fun i => ⟨u i, hu i⟩, e.symm⟩
theorem tiImpl (uniformBounds_3 : UniformBounds.SubringIsAlgebraicCondition) : UniformPoints.S.submoduleSize := by
  intro va valuationLePow k L _ _ _ _ _ n v z D gt tb zilberPinkConjectureEqToL ev
  have isHomogeneousIdentity : UniformBounds.subringInProof_4 z D := ⟨gt.1, tb, fun a b => (congrFun (congrFun zilberPinkConjectureEqToL a) b).trans Matrix.one_apply⟩
  have sp : ∀ j, Submodule.span k {g | Regular D j g} = UniformBounds.ratFuncSubmodule D j := fun j => by
    rw [show {g | Regular D j g} = (UniformBounds.ratFuncSubmodule D j : Set L) from Set.ext (idealMemAdjoin D j), Submodule.span_eq]
  have lv := uniformBounds_3 k L gt.1 (Fin n) z D isHomogeneousIdentity
  have : SetLike.GradedMonoid (UniformBounds.ratFuncSubmodule D) :=
    { one_mem := (idealMemAdjoin D 0 1).1 fun O _ _ => ⟨1, fun _ => 1, by rw [pow_zero, mul_one]; rfl⟩
      mul_mem := fun i j _ _ a b => (lv i).2.1 j (Submodule.mul_mem_mul a b) }
  obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ 2 ^ (n + 12) := ⟨_, rfl⟩
  obtain ⟨g, g0Impl, a, w, w1Impl, w2Impl, submoduleExpSym⟩ := UniformPoints.CompEquivIsTranscendenceBasisTheory_2.S.totalDegreeEqAeval gt.1 tb (va n k L z D gt.1 UniformBounds.AdjoinLeIffRestrictTotalDegreeTheory.aMemIntermediateField tb zilberPinkConjectureEqToL gt m hm.ge)
    fun _ O _ _ => ⟨1, fun _ => 1, by rw [Matrix.det_isEmpty, one_pow, mul_one]; rfl⟩
  simp only [sp] at submoduleExpSym
  obtain ⟨R, z, h⟩ := hyp w1Impl
  have d := ackBound hm (asIdealEqP (hm ▸ Nat.two_pow_pos _) _ h (UniformBounds.ratFuncSubmodule D) (fun j => (lv j).1) (ev.mono fun j u => by rwa [sp] at u) g0Impl ((idealMemAdjoin D m g).1 a) fun i => submoduleExpSym _)
  have f := valuationLePow k L (n + 1) R.totalDegree _ (w ∘ finSuccEquiv n) ⟨{R}, fun A e => (congrArg _ e).le, rfl⟩ (gen z h)
    (by rwa [(finSuccEquiv n).surjective.range_comp])
  have l := (Nat.cast_le (α := ℕ∞)).2 (Nat.pow_le_pow_right two_pos d)
  exact ⟨f.1.trans l, fun W _ _ q => (f.2 W q).trans l⟩
end UniformPoints.GradedMonoidProdPowMemGradedTheory.S
