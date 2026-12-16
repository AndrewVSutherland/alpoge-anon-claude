module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisPrimeEstimates.ModulusChanges.IndepLeCard
public import P.GaloisPrimeEstimates.ModulusChanges.GaloisHuniq
public import P.Framework.PrimePowerFiltrations.EquivariantRules.TacticTraceDivisibilityY
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.MulSemiringActionRightInvTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zModGtSubmodule_3 (w : PairMemDomUpperData L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) (n : ℕ) {q : ℕ} [NeZero q]
    [NeZero ((P : ℕ) ^ n)] (realInProof_31 : (P : ℕ) ^ n ≤ q) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) {Δ : Type} [Fintype Δ]
    {Z : MixedSampleSpace → Δ} (hXZ : Indep X Z) :
    ∃ E : Unit × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n),
      w.ScCondition P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q) E (fun _ => w.submoduleInProof_5 1 X) ∧
        Indep (fun o i => E i o) Z := by
  classical
  set m := (P : ℕ) ^ n with hm
  let e1 : expIdentity w.D q ≃ (Unit → expIdentity w.D q) :=
    { toFun := fun x _ => x
      invFun := fun f => f ()
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun u => by cases u; rfl }
  have hX1 : IsUniformLocal fun o (_ : Unit) => X o := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hX e1
  have hZ0 : Loc (fun _ : MixedSampleSpace => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have hIndepEqIndepGt_2 : Indep (fun o (_ : Unit) => X o) (fun _ : MixedSampleSpace => ()) := ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.indepGt hX1.1
  obtain ⟨F, polynomialNode, hAevalEqDerivation, -, hpr⟩ := indepLeCard (σ := Unit) (m := m) (fun _ => w.linearIndependentMemSubmodule 1)
    (q := fun _ => q) (X := fun _ => X) hX1 hZ0 hIndepEqIndepGt_2 (fun _ => realInProof_31)
  let e2 : (Unit → expIdentity w.D m × (w.D → Fin (q / m))) ≃
      (Unit → expIdentity w.D m) × (Unit → (w.D → Fin (q / m))) :=
    { toFun := fun g => (fun u => (g u).1, fun u => (g u).2)
      invFun := fun p u => (p.1 u, p.2 u)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hMap_2 := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hAevalEqDerivation e2
  have hF : IsUniformLocal fun o (u : Unit) => F u o :=
    ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleSubmoduleHA (E' := fun o (u : Unit) => polynomialNode u o) hMap_2
  let mvPolynomialInProof_19 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.primesZMod P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19) := w.bijectiveGtMulSemiringAction hP n
  have hE0 : IsUniformLocal fun o (i : Unit × (L ≃ₐ[ℚ] L)) => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 (F i.1 o) i.2 :=
    expIdentityZModGt (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 hb hF
  have hrd : ∀ a, w.fractionRingAlgebraMap P n a = w.primesZMod P hP n a := fun a => by rw [PairMemDomUpperData.fractionRingAlgebraMap, dif_pos hP]; rfl
  have hg : ∀ (τ' : L ≃ₐ[ℚ] L) (a : 𝓞 L), w.fractionRingAlgebraMap P n (τ' • a) = mvPolynomialInProof_19 τ' a := fun τ' a => by rw [hrd]; rfl
  let V : MixedSampleSpace → Unit × (L ≃ₐ[ℚ] L) → ZMod m := fun o i => w.fractionRingAlgebraMap P n (i.2 • lieLeNorm (w.linearIndependentMemSubmodule 1) (X o))
  have hV : IsDeterminedBy V X := fun ω ω' h => congrArg (fun x (i : Unit × (L ≃ₐ[ℚ] L)) => w.fractionRingAlgebraMap P n (i.2 • lieLeNorm (w.linearIndependentMemSubmodule 1) x)) h
  obtain ⟨E, squarefreeInProof_10, hIndepEqIndepIff_3, hValuePos_60⟩ := ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory.existsSubmoduleZMod hXZ hV hE0
  have key : ∀ o, lieLeNorm (w.linearIndependentMemSubmodule 1) (X o) =
      lieLeNorm (w.linearIndependentMemSubmodule 1) (F () o) + (m : ℤ) • ∑ j, ((polynomialNode () o j : ℕ) : ℤ) • w.linearIndependentMemSubmodule 1 j →
      (fun i : Unit × (L ≃ₐ[ℚ] L) => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 (F i.1 o) i.2) = V o := by
    intro o ho
    funext i
    obtain ⟨u, τ'⟩ := i
    cases u
    show euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 (F () o) τ' = w.fractionRingAlgebraMap P n (τ' • lieLeNorm (w.linearIndependentMemSubmodule 1) (X o))
    rw [hg, ho, map_add, map_zsmul, zModIdentity_17]
    simp only [euclideanSpaceSpace, ZMod.natCast_zmod_val, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
      add_zero]
  have h0 : eventProbability (fun o => (fun i : Unit × (L ≃ₐ[ℚ] L) => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 (F i.1 o) i.2) ≠ V o) ≤
      (Fintype.card w.D : ℝ) * (m : ℝ) / q :=
    calc eventProbability (fun o => (fun i : Unit × (L ≃ₐ[ℚ] L) => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 (F i.1 o) i.2) ≠ V o)
        ≤ eventProbability (fun o => lieLeNorm (w.linearIndependentMemSubmodule 1) (X o) ≠
            lieLeNorm (w.linearIndependentMemSubmodule 1) (F () o) + (m : ℤ) • ∑ j, ((polynomialNode () o j : ℕ) : ℤ) • w.linearIndependentMemSubmodule 1 j) :=
          measureReal_mono (fun o ho h => ho (key o h))
      _ ≤ _ := hpr ()
  refine ⟨fun i o => E o i, ⟨by convert squarefreeInProof_10, fun α τ' => ?_⟩, ?_⟩
  · cases α
    calc eventProbability (fun o => E o ((), τ') ≠ w.fractionRingAlgebraMap P n (τ' • w.submoduleInProof_5 1 X o))
        ≤ eventProbability (fun o => E o ≠ V o) := measureReal_mono (fun o ho h => ho (congrFun h ((), τ')))
      _ ≤ _ := hValuePos_60
      _ ≤ _ := h0
  · exact hIndepEqIndepIff_3.mono (fun ω ω' h => congrArg Prod.fst h) (ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleInjectiveSubmodule Z)

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.MulSemiringActionRightInvTheory
