module

public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.SomeAndTrue
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.EquivPiSplitAt

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.InjIffSubtypeUnivEquivTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def expIdentity_104 {D μ : Type} [DecidableEq μ] (S : Finset μ) (q : Option μ → ℕ) (v : ∀ i, expIdentity D (q i)) :
    ∀ i, expIdentity D (q i)
  | none => v none
  | some k => if k ∈ S then v (some k) + fun j => (((v none j).val : ℕ) : ZMod (q (some k))) else v (some k)

def expIdentity_230 {D μ : Type} [DecidableEq μ] (S : Finset μ) (q : Option μ → ℕ) (v : ∀ i, expIdentity D (q i)) :
    ∀ i, expIdentity D (q i)
  | none => v none
  | some k => if k ∈ S then v (some k) - fun j => (((v none j).val : ℕ) : ZMod (q (some k))) else v (some k)

def expIdentity_129 (D : Type) {μ : Type} [DecidableEq μ] (S : Finset μ) (q : Option μ → ℕ) :
    (∀ i, expIdentity D (q i)) ≃ (∀ i, expIdentity D (q i)) where
  toFun := expIdentity_104 S q
  invFun := expIdentity_230 S q
  left_inv v := by
    funext i
    cases i with
    | none => rfl
    | some k => by_cases hk : k ∈ S <;> simp [expIdentity_104, expIdentity_230, hk]
  right_inv v := by
    funext i
    cases i with
    | none => rfl
    | some k => by_cases hk : k ∈ S <;> simp [expIdentity_104, expIdentity_230, hk]

theorem univGt_6 (E : LocalResolutionData L) {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} (a : ν → MeasurableBddAboveCarrier L)
    (q : ν → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (hF : ∀ i, E.MatrixPosCardBitsData m (a i) (q i))
    (hU : E.LocalResolutionDataCondition X) : SupportSingleSubsetIsDenseTheory.FixCondition Finset.univ fun i => E.ℛ.fractionRingAlgebraMap (a i) (q i) (X i) := by
  have := E.w.isDense
  obtain ⟨hIndepEqAlgebraicIndependent, overIndep_2⟩ := (iffCardSubmoduleIndep (E := fun i => X i)).1 hU
  have hN : ∀ i, IsPolarToInvariants (E.ℛ.fractionRingAlgebraMap (a i) (q i) (X i)) ∧ IsFixedByStabilizer (X i) (E.ℛ.fractionRingAlgebraMap (a i) (q i) (X i)) := fun i =>
    ⟨E.ℛ.topInProof_2 _ (AndTruePowDvdPowTheory.lamMatrix E (hF i)) (hF i).2.2.2.2 (hIndepEqAlgebraicIndependent i),
      E.ℛ.fix _ (AndTruePowDvdPowTheory.lamMatrix E (hF i)) (hF i).2.2.2.2 (hIndepEqAlgebraicIndependent i)⟩
  let Z : ν → MixedSampleSpace → (Σ i, expIdentity E.w.D (q i)) := fun i ω => ⟨i, X i ω⟩
  have hfix : ∀ i, IsFixedByStabilizer (Z i) (E.ℛ.fractionRingAlgebraMap (a i) (q i) (X i)) := by
    intro i g hg
    apply (hN i).2 g
    funext ω
    have h1 := congrFun hg ω
    exact eq_of_heq (Sigma.mk.inj_iff.1 h1).2
  have hIndepEqHNN : MutuallyIndependent fun i : (Finset.univ : Finset ν) => X i.1 := by
    refine ⟨fun i => overIndep_2.1 i.1, fun cc => ?_⟩
    have h1 := overIndep_2.2 (fun i => cc ⟨i, Finset.mem_univ i⟩)
    have e1 : (fun ω => ∀ α : (Finset.univ : Finset ν), X α.1 ω = cc α) =
        fun ω => ∀ i, X i ω = cc ⟨i, Finset.mem_univ i⟩ := by
      funext ω
      exact propext ⟨fun h i => h ⟨i, Finset.mem_univ i⟩, fun h α => h α.1⟩
    rw [e1, h1]
    exact (Fintype.prod_equiv (Equiv.subtypeUnivEquiv (fun i => Finset.mem_univ i))
      (fun α => eventProbability fun ω => X α.1 ω = cc α) _ (fun α => rfl)).symm
  have hZImpl : MutuallyIndependent fun i : (Finset.univ : Finset ν) => Z i :=
    ZeroFreeHalfPlane.locLocGt hIndepEqHNN (fun α x => (⟨α.1, x⟩ : Σ i, expIdentity E.w.D (q i)))
  exact SupportSingleSubsetIsDenseTheory.flatMem hZImpl (fun i _ => ⟨(hN i).1, hfix i⟩)

end ArtinLSeries.LocalResolutionData.InjIffSubtypeUnivEquivTheory

end
