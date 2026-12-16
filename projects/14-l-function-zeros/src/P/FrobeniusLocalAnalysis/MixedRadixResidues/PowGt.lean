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

namespace CoeProdMapCoeIdTheory

theorem powGt_28 : ∀ E : LocalResolutionData L,
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (G : Matrix ι ι ℤ) (mvPolynomialGt_2 naturalInProof_52 : ι → ℕ) [∀ i, NeZero (mvPolynomialGt_2 i)]
      [∀ i, NeZero (naturalInProof_52 i)] (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (mvPolynomialGt_2 i)) (D : ∀ i, MixedSampleSpace → expIdentity E.w.D (naturalInProof_52 i))
      (H : ι → MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)),
      (r : ℝ) ≤ E.Z ^ 3 → G.det = 1 → (∀ i, E.P ^ r ∣ naturalInProof_52 i) →
      IsUniformLocal (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      IsUniformLocal (pairVariables (fun ω i => IsGaloisNeZeroTheory_3.submoduleExpIdentity_7 E G r D H i ω) (fun ω i => IsGaloisNeZeroTheory_3.computableGtSub (X i) (D i) ω)) := by
  intro E ι _ _ r G mvPolynomialGt_2 naturalInProof_52 _ _ X D H hr3Impl hG hD h
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hr : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
    have h' : (r : ℝ) ≤ ⌈E.Z ^ 5⌉₊ := hr3Impl.trans ((pow_le_pow_right₀ hZ1 (by norm_num)).trans (Nat.le_ceil _))
    exact_mod_cast h'
  have h1 := ExportDependsOnTheory.submoduleIndep h
    (IsGaloisNeZeroTheory_3.NatCastZmodValPropTheory_2.zMod_125 (D := E.w.D) (mvPolynomialGt_2 := mvPolynomialGt_2) (naturalInProof_52 := naturalInProof_52) (Y := ι → expIdentity E.w.D (E.localResolutionData r)))
  let Φ := (AddMonoidHom.id (∀ l, expIdentity E.w.D (mvPolynomialGt_2 l))).prodMap
    ((IsGaloisNeZeroTheory_3.NatCastZmodValPropTheory_2.zMod_39 E G r hD).prodMap (AddMonoidHom.id (ι → expIdentity E.w.D (E.localResolutionData r))))
  have hΦ : Function.Surjective Φ := by
    simp only [Φ, AddMonoidHom.coe_prodMap, AddMonoidHom.coe_id]
    exact Function.surjective_id.prodMap
      ((IsGaloisNeZeroTheory_3.NatCastZmodValPropTheory_2.surjectiveZMod E G r hD hG).prodMap Function.surjective_id)
  have h2 := h1.comp (cardEqFintypeCardCardSubtype Φ hΦ)
  have h3 := ExportDependsOnTheory.submoduleIndep h2
    (Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective _ (IsGaloisNeZeroTheory_3.NatCastZmodValPropTheory_2.bijectiveInProof_6 E ι hr)))
  have h4 := ExportDependsOnTheory.submoduleIndep h3 (Equiv.prodComm _ _)
  convert h4 using 1
  funext o
  refine Prod.ext ?_ rfl
  funext i j
  simp only [IsGaloisNeZeroTheory_3.submoduleExpIdentity_7, IsGaloisNeZeroTheory_3.NatCastZmodValPropTheory_2.zModIdentity_101 E G r hD]
  rfl

end CoeProdMapCoeIdTheory

end ArtinLSeries.LocalResolutionData

end
