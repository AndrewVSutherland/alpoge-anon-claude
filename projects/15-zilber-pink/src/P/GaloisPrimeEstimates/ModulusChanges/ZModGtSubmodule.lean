module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisPrimeEstimates.ModulusChanges.IndepLeCard
public import P.GaloisPrimeEstimates.ModulusChanges.GaloisHuniq

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.ScHYTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

theorem zModGtSubmodule {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) (n : ℕ) {q : ℕ} [NeZero q]
    (realInProof_31 : (P : ℕ) ^ n ≤ q) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) {Δ : Type} [Fintype Δ] {Z : MixedSampleSpace → Δ}
    (hZImpl : Loc Z) (hXZ : Indep X Z) :
    ∃ E : Unit × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n),
      w.ScCondition P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q) E (fun _ => w.submoduleInProof_5 1 X) ∧
        Indep (fun t i => E i t) Z := by
  classical
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  set m := (P : ℕ) ^ n with hm
  let e1 : expIdentity w.D q ≃ (Unit → expIdentity w.D q) :=
    { toFun := fun x _ => x
      invFun := fun f => f ()
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun u => by cases u; rfl }
  have hX1 : IsUniformLocal fun o (_ : Unit) => X o := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hX e1
  have hIndepIdentity_79 : Indep (fun o (_ : Unit) => X o) Z :=
    Indep.mono hXZ (fun _ _ h => funext fun _ => h) (ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleInjectiveSubmodule Z)
  obtain ⟨F, polynomialNode, hAevalEqDerivation, overIndep_2, hpr⟩ := indepLeCard (σ := Unit) (m := m) (fun _ => w.linearIndependentMemSubmodule 1)
    (q := fun _ => q) (X := fun _ => X) hX1 hZImpl hIndepIdentity_79 (fun _ => realInProof_31)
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
  refine ⟨fun i o => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 (F i.1 o) i.2, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · convert expIdentityZModGt (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 hb hF
  · have hrd : ∀ a, w.fractionRingAlgebraMap P n a = w.primesZMod P hP n a := fun a => by rw [PairMemDomUpperData.fractionRingAlgebraMap, dif_pos hP]; rfl
    have hg : ∀ a : 𝓞 L, w.fractionRingAlgebraMap P n (τ' • a) = mvPolynomialInProof_19 τ' a := fun a => by rw [hrd]; rfl
    have key : ∀ o, lieLeNorm (w.linearIndependentMemSubmodule 1) (X o) =
        lieLeNorm (w.linearIndependentMemSubmodule 1) (F α o) + (m : ℤ) • ∑ j, ((polynomialNode α o j : ℕ) : ℤ) • w.linearIndependentMemSubmodule 1 j →
        euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 (F α o) τ' = w.fractionRingAlgebraMap P n (τ' • w.submoduleInProof_5 1 X o) := by
      intro o ho
      rw [hg, PairMemDomUpperData.submoduleInProof_5, ho, map_add, map_zsmul, zModIdentity_17]
      simp only [euclideanSpaceSpace, ZMod.natCast_zmod_val, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        add_zero]
    calc eventProbability (fun o => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 (F α o) τ' ≠ w.fractionRingAlgebraMap P n (τ' • w.submoduleInProof_5 1 X o))
        ≤ eventProbability (fun o => lieLeNorm (w.linearIndependentMemSubmodule 1) (X o) ≠
            lieLeNorm (w.linearIndependentMemSubmodule 1) (F α o) + (m : ℤ) • ∑ j, ((polynomialNode α o j : ℕ) : ℤ) • w.linearIndependentMemSubmodule 1 j) :=
          measureReal_mono (fun o ho h => ho (key o h))
      _ ≤ (Fintype.card w.D : ℝ) * (m : ℝ) / q := hpr α
  · refine Indep.mono overIndep_2 (fun ω ω' h => ?_) (ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleInjectiveSubmodule Z)
    have hF' : (fun α => F α ω) = fun α => F α ω' := congrArg (fun p => p.2.1) h
    funext i
    simp only [congrFun hF' i.1]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.ScHYTheory
