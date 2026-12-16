module
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.SubmoduleExpIdentity
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.DepMvPolynomial

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IsGaloisNeZeroTheory_3

theorem finrankBoundIdentity_16 (E : LocalResolutionData L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {mvPolynomialGt_2 naturalInProof_52 : ι → ℕ}
    [∀ i, NeZero (mvPolynomialGt_2 i)] (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (mvPolynomialGt_2 i)) (D : ∀ i, MixedSampleSpace → expIdentity E.w.D (naturalInProof_52 i))
    (H : ι → MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)) (hr : r ≤ ⌈E.Z ^ 5⌉₊) (hX : ∀ i, E.P ^ r ∣ mvPolynomialGt_2 i)
    (hD : ∀ i, E.P ^ r ∣ naturalInProof_52 i) (i : ι) :
    E.finrankBound r (submoduleExpIdentity_13 E G (submoduleExpIdentity_7 E G r D H) (fun l => computableGtSub (X l) (D l)) i) = E.submoduleExpIdentity_6 G r X i :=
  NatCastZmodValPropTheory_2.finrankBoundIdentity_21 E G r X D H hr hX i

theorem neZeroPowNeZeroGt (E : LocalResolutionData L) {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℤ) (r : ℕ)
    {mvPolynomialGt_2 naturalInProof_52 : ι → ℕ} [∀ i, NeZero (mvPolynomialGt_2 i)] [∀ i, NeZero (naturalInProof_52 i)] (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (mvPolynomialGt_2 i))
    (D : ∀ i, MixedSampleSpace → expIdentity E.w.D (naturalInProof_52 i)) (H : ι → MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)) (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (hD : ∀ i, E.P ^ r ∣ naturalInProof_52 i) (hG : G.det = 1)
    (h : IsUniformLocal (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω))))) :
    (∀ i, IsUniformLocal (computableGtSub (X i) (D i))) ∧ E.LocalResolutionDataCondition (submoduleExpIdentity_13 E G (submoduleExpIdentity_7 E G r D H) (fun l => computableGtSub (X l) (D l))) ∧
      IsUniformLocal (fun ω => ((fun i => computableGtSub (X i) (D i) ω), ((fun i => D i ω), (fun i => H i ω)))) ∧
      IsUniformLocal (fun ω => ((fun i => computableGtSub (X i) (D i) ω),
        (fun i => submoduleExpIdentity_13 E G (submoduleExpIdentity_7 E G r D H) (fun l => computableGtSub (X l) (D l)) i ω))) := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have h1 := ExportDependsOnTheory.submoduleIndep h
    (NatCastZmodValPropTheory_2.zMod_125 (D := E.w.D) (mvPolynomialGt_2 := mvPolynomialGt_2) (naturalInProof_52 := naturalInProof_52) (Y := ι → expIdentity E.w.D (E.localResolutionData r)))
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩
  · have hb : SubmoduleCondition_3 (((Pi.evalAddMonoidHom (fun l => expIdentity E.w.D (mvPolynomialGt_2 l)) i).comp
        (AddMonoidHom.fst _ ((∀ l, expIdentity E.w.D (naturalInProof_52 l)) × (ι → expIdentity E.w.D (E.localResolutionData r))))) :
        _ → expIdentity E.w.D (mvPolynomialGt_2 i)) := by
      refine cardEqFintypeCardCardSubtype _ fun c => ⟨(Pi.single i c, 0), ?_⟩
      simp
    exact h1.comp hb
  · let Φ := (AddMonoidHom.id (∀ l, expIdentity E.w.D (mvPolynomialGt_2 l))).prodMap
      ((NatCastZmodValPropTheory_2.zMod_39 E G r hD).prodMap (AddMonoidHom.id (ι → expIdentity E.w.D (E.localResolutionData r))))
    have hΦ : Function.Surjective Φ := by
      simp only [Φ, AddMonoidHom.coe_prodMap, AddMonoidHom.coe_id]
      exact Function.surjective_id.prodMap ((NatCastZmodValPropTheory_2.surjectiveZMod E G r hD hG).prodMap Function.surjective_id)
    have h2 := h1.comp (cardEqFintypeCardCardSubtype Φ hΦ)
    have h3 := ExportDependsOnTheory.submoduleIndep h2
      (Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective _ (NatCastZmodValPropTheory_2.bijectiveInProof_6 E ι hr)))
    have h4 := ExportDependsOnTheory.submoduleIndep h3 (NatCastZmodValPropTheory_2.depMvPolynomial_2 (fun y : ∀ l, expIdentity E.w.D (mvPolynomialGt_2 l) =>
      fun i j => ∑ l, (G i l : ZMod E.top) * (((y l j).val : ℕ) : ZMod E.top)))
    have h5 := h4.comp (cardEqFintypeCardCardSubtype (AddMonoidHom.snd _ _) Prod.snd_surjective)
    unfold LocalResolutionData.LocalResolutionDataCondition
    convert h5 using 1
    funext o i j
    simp only [submoduleExpIdentity_13, submoduleExpIdentity_7, NatCastZmodValPropTheory_2.zModIdentity_101 E G r hD]
    rfl
  · convert h1 using 1
    funext o
    rfl
  · let Φ := (AddMonoidHom.id (∀ l, expIdentity E.w.D (mvPolynomialGt_2 l))).prodMap
      ((NatCastZmodValPropTheory_2.zMod_39 E G r hD).prodMap (AddMonoidHom.id (ι → expIdentity E.w.D (E.localResolutionData r))))
    have hΦ : Function.Surjective Φ := by
      simp only [Φ, AddMonoidHom.coe_prodMap, AddMonoidHom.coe_id]
      exact Function.surjective_id.prodMap ((NatCastZmodValPropTheory_2.surjectiveZMod E G r hD hG).prodMap Function.surjective_id)
    have h2 := h1.comp (cardEqFintypeCardCardSubtype Φ hΦ)
    have h3 := ExportDependsOnTheory.submoduleIndep h2
      (Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective _ (NatCastZmodValPropTheory_2.bijectiveInProof_6 E ι hr)))
    have h4 := ExportDependsOnTheory.submoduleIndep h3 (NatCastZmodValPropTheory_2.depMvPolynomial_2 (fun y : ∀ l, expIdentity E.w.D (mvPolynomialGt_2 l) =>
      fun i j => ∑ l, (G i l : ZMod E.top) * (((y l j).val : ℕ) : ZMod E.top)))
    convert h4 using 1
    funext o
    refine Prod.ext rfl ?_
    funext i j
    simp only [submoduleExpIdentity_13, submoduleExpIdentity_7, NatCastZmodValPropTheory_2.zModIdentity_101 E G r hD]
    rfl

end IsGaloisNeZeroTheory_3

end ArtinLSeries.LocalResolutionData

end
