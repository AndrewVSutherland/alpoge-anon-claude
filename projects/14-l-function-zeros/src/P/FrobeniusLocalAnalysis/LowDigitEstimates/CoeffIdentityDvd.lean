module
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.SomeAndTrue
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.ExpIdentity3
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.InfinitePlaceLeCard

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.AndTruePowDvdPowTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field
open ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem expIdentityMatrix (E : LocalResolutionData L) {ι : Type} [Fintype ι] [DecidableEq ι] {q₀ q₁ : ℕ} [NeZero q₀]
    [NeZero q₁] {q : ι → ℕ} [∀ z, NeZero (q z)] (X₀ : MixedSampleSpace → expIdentity E.w.D q₀) (X₁ : MixedSampleSpace → expIdentity E.w.D q₁)
    (X : ∀ z, MixedSampleSpace → expIdentity E.w.D (q z)) (h : IsUniformLocal (fun o => (X₀ o, X₁ o, fun z => X z o))) :
    E.LocalResolutionDataCondition (submoduleExpIdentity_4 X₀ X₁ X) := by
  let e : (∀ i, expIdentity E.w.D (matrixInProof_17 q₀ q₁ q i)) ≃ expIdentity E.w.D q₀ × expIdentity E.w.D q₁ × (∀ z, expIdentity E.w.D (q z)) :=
    Equiv.piOptionEquivProd.trans (Equiv.prodCongr (Equiv.refl _) Equiv.piOptionEquivProd)
  have hu := submoduleIndep h e.symm
  unfold LocalResolutionData.LocalResolutionDataCondition
  convert hu using 2 with o
  funext i
  rcases i with _ | _ | z <;> rfl

theorem zModGt_50 (E : LocalResolutionData L) {ι : Type} [Fintype ι] [DecidableEq ι] {r e N : ℕ} [NeZero N] (hreImpl : r ≤ e)
    (A : MixedSampleSpace → expIdentity E.w.D (E.P ^ r)) (H' : MixedSampleSpace → expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (V : MixedSampleSpace → expIdentity E.w.D N)
    (T : ι → MixedSampleSpace → expIdentity E.w.D (E.P ^ e)) (h : IsUniformLocal (fun o => ((A o, H' o), (V o, fun z => T z o)))) :
    IsUniformLocal (fun o => (V o, (fun j => (((A o j).val + E.P ^ r * (H' o j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))),
      fun z => T z o)) := by
  obtain ⟨hComputableGt_2, hNormLeT_2, hI⟩ := indepIff.1 h
  have key : ∀ (N' : ℕ) [NeZero N'], E.P ^ r * (E.P ^ (e - r) * E.Υ ^ 4) = N' →
      IsUniformLocal (fun o (j : E.w.D) => (((A o j).val + E.P ^ r * (H' o j).val : ℕ) : ZMod N')) := by
    intro N' _ hN
    subst hN
    exact (QuantitativeNeZeroSubmoduleDepthData.zModIdentity_15 A H' hComputableGt_2).1
  have hW := key (E.P ^ e * E.Υ ^ 4) (by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hreImpl])
  have hfunImpl : IsDeterminedBy (fun o (j : E.w.D) => (((A o j).val + E.P ^ r * (H' o j).val : ℕ) :
      ZMod (E.P ^ e * E.Υ ^ 4))) (pairVariables A H') := by
    intro ω ω' hω
    obtain ⟨h1, h2⟩ := Prod.mk.inj hω
    simp only [h1, h2]
  have hIWImpl := hI.mono hfunImpl (submoduleInjectiveSubmodule _)
  have hp := indepIff.2 ⟨hW, hNormLeT_2, hIWImpl⟩
  let e' : expIdentity E.w.D (E.P ^ e * E.Υ ^ 4) × (expIdentity E.w.D N × (ι → expIdentity E.w.D (E.P ^ e))) ≃
      expIdentity E.w.D N × expIdentity E.w.D (E.P ^ e * E.Υ ^ 4) × (ι → expIdentity E.w.D (E.P ^ e)) :=
    { toFun := fun x => (x.2.1, x.1, x.2.2), invFun := fun x => (x.2.1, x.1, x.2.2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  exact submoduleIndep hp e'

theorem finrankBoundEqZMod_8 (E : LocalResolutionData L) {r q : ℕ} [NeZero q] (hd : E.P ^ r ∣ q) (X : MixedSampleSpace → expIdentity E.w.D q) (o : MixedSampleSpace)
    (j : E.w.D) : E.finrankBound r (fun ω j => -X ω j) o j = -ZMod.castHom hd (ZMod (E.P ^ r)) (X o j) := by
  rw [ReduceCtorEqCastEqValTheory.finrankBoundEqZMod, zModIdentity_39 hd, map_neg]

theorem coeffIdentityDvd_2 (E : LocalResolutionData L) {ι : Type} [Fintype ι] [DecidableEq ι] {r e : ℕ} (hreImpl : r ≤ e)
    (X : MixedSampleSpace → expIdentity E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : MixedSampleSpace → expIdentity E.w.D (E.P ^ e))
    (H H' : MixedSampleSpace → expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → MixedSampleSpace → expIdentity E.w.D (E.P ^ e))
    (hU : IsUniformLocal (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    E.LocalResolutionDataCondition (submoduleExpIdentity_4 (q := fun _ => E.P ^ e) (E.coeffIdentity X Y)
        (E.submoduleExpIdentity_3 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T) := by
  have hd2Impl : E.P ^ r ∣ E.P ^ e * E.Υ ^ 2 := Dvd.dvd.mul_right (pow_dvd_pow _ hreImpl) _
  have hd0Impl : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ hreImpl
  let lift : expIdentity E.w.D (E.P ^ e) → expIdentity E.w.D (E.P ^ e * E.Υ ^ 2) := fun y j => (((y j).val : ℕ) : ZMod _)
  let TopGoodCutEqnData : MixedSampleSpace → (expIdentity E.w.D (E.P ^ e) × expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4) × (ι → expIdentity E.w.D (E.P ^ e))) ×
      expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4) := fun ω => ((Y ω, H ω, fun z => T z ω), H' ω)
  have h0 : IsUniformLocal (pairVariables X TopGoodCutEqnData) := submoduleIndep hU (Equiv.prodAssoc _ _ _)
  obtain ⟨hX, hR, hI⟩ := indepIff.1 h0
  obtain ⟨hU', hI'⟩ := hI.mvPolynomialDvdAeval hX (fun x => Equiv.addRight (lift x.1.1))
  have h1 := indepIff.2 ⟨hU', hR, hI'⟩
  let c2 : expIdentity E.w.D (E.P ^ e * E.Υ ^ 2) →+ expIdentity E.w.D (E.P ^ r) :=
    AddMonoidHom.compLeft (ZMod.castHom hd2Impl (ZMod (E.P ^ r))).toAddMonoidHom E.w.D
  let c0 : expIdentity E.w.D (E.P ^ e) →+ expIdentity E.w.D (E.P ^ r) :=
    AddMonoidHom.compLeft (ZMod.castHom hd0Impl (ZMod (E.P ^ r))).toAddMonoidHom E.w.D
  let f : expIdentity E.w.D (E.P ^ e * E.Υ ^ 2) × ((expIdentity E.w.D (E.P ^ e) × expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ι → expIdentity E.w.D (E.P ^ e))) × expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) →+
      (expIdentity E.w.D (E.P ^ r) × expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ×
      (expIdentity E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → expIdentity E.w.D (E.P ^ e))) :=
    AddMonoidHom.mk' (fun x => ((-c2 x.1 + c0 x.2.1.1, x.2.2), (x.1, x.2.1.2.2))) (fun a b => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, neg_add, Prod.mk_add_mk, Prod.mk.injEq, and_true]
      abel)
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨a, h'⟩, u, t⟩
    have hs : ∀ j, ∃ y, ZMod.castHom hd0Impl (ZMod (E.P ^ r)) y = a j + c2 u j := fun j =>
      ZMod.ringHom_surjective _ _
    choose y hy using hs
    refine ⟨(u, ((y, 0, t), h')), ?_⟩
    have hc : c0 y = a + c2 u := funext hy
    show ((-c2 u + c0 y, h'), (u, t)) = ((a, h'), (u, t))
    rw [hc]
    congr 2
    abel
  have h2 := IsUniformLocal.comp h1 (cardEqFintypeCardCardSubtype f hsurj)
  have h3 : IsUniformLocal (fun o => ((E.finrankBound r (fun ω j => -X ω j) o, H' o), (E.coeffIdentity X Y o, fun z => T z o))) := by
    convert h2 using 2 with o
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext rfl rfl)
    funext j
    show E.finrankBound r (fun ω j => -X ω j) o j =
      -ZMod.castHom hd2Impl (ZMod (E.P ^ r)) (X o j + (((Y o j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2))) +
      ZMod.castHom hd0Impl (ZMod (E.P ^ r)) (Y o j)
    rw [finrankBoundEqZMod_8 E hd2Impl, map_add, map_natCast, zModIdentity_39 hd0Impl]
    ring
  exact expIdentityMatrix E _ _ T (zModGt_50 E hreImpl _ H' _ T h3)

theorem coeffIdentityDvd (E : LocalResolutionData L) {ι : Type} [Fintype ι] [DecidableEq ι] {r e : ℕ} (hreImpl : r ≤ e)
    (X : MixedSampleSpace → expIdentity E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : MixedSampleSpace → expIdentity E.w.D (E.P ^ e))
    (H H' : MixedSampleSpace → expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → MixedSampleSpace → expIdentity E.w.D (E.P ^ e))
    (hU : IsUniformLocal (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    E.LocalResolutionDataCondition (submoduleExpIdentity_4 (q := fun _ => E.P ^ e) (E.coeffIdentity (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) X)
        (E.submoduleExpIdentity_3 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T) := by
  have hd2Impl : E.P ^ r ∣ E.P ^ e * E.Υ ^ 2 := Dvd.dvd.mul_right (pow_dvd_pow _ hreImpl) _
  have hd0Impl : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ hreImpl
  let lift : expIdentity E.w.D (E.P ^ e * E.Υ ^ 2) → expIdentity E.w.D (E.P ^ e * E.Υ ^ 4) :=
    fun x j => (((x j).val : ℕ) : ZMod _)
  let TopGoodCutEqnData : MixedSampleSpace → (expIdentity E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → expIdentity E.w.D (E.P ^ e))) ×
      expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4) := fun ω => ((X ω, fun z => T z ω), H' ω)
  let e₁ : ((expIdentity E.w.D (E.P ^ e * E.Υ ^ 2) × expIdentity E.w.D (E.P ^ e) × expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ι → expIdentity E.w.D (E.P ^ e))) × expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ≃
      (expIdentity E.w.D (E.P ^ e) × expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ×
      ((expIdentity E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → expIdentity E.w.D (E.P ^ e))) × expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) :=
    { toFun := fun x => ((x.1.2.1, x.1.2.2.1), ((x.1.1, x.1.2.2.2), x.2)),
      invFun := fun x => ((x.2.1.1, x.1.1, x.1.2, x.2.1.2), x.2.2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h0 : IsUniformLocal (pairVariables (pairVariables Y H) TopGoodCutEqnData) := submoduleIndep hU e₁
  obtain ⟨hIndepIdentity_22, hR, hI⟩ := indepIff.1 h0
  have hres := RingHomSurjectiveValCastOfLtTheory.finrankBound_14 E r hd0Impl Y H hIndepIdentity_22
  have key : ∀ (N' : ℕ) [NeZero N'], E.P ^ r * (E.P ^ (e - r) * E.Υ ^ 4) = N' →
      IsUniformLocal (fun o (j : E.w.D) => (((E.finrankBound r Y o j).val + E.P ^ r * (H o j).val : ℕ) : ZMod N')) := by
    intro N' _ hN
    subst hN
    exact (QuantitativeNeZeroSubmoduleDepthData.zModIdentity_15 (E.finrankBound r Y) H hres).1
  have hOneIdentity_12 : IsUniformLocal (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) :=
    key (E.P ^ e * E.Υ ^ 4) (by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hreImpl])
  have hfunImpl : IsDeterminedBy (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) (pairVariables Y H) := by
    intro ω ω' hω
    obtain ⟨h1, h2⟩ := Prod.mk.inj hω
    have h3 : E.finrankBound r Y ω = E.finrankBound r Y ω' := by
      funext j
      rw [ReduceCtorEqCastEqValTheory.finrankBoundEqZMod, ReduceCtorEqCastEqValTheory.finrankBoundEqZMod, h1]
    funext j
    show (((E.finrankBound r Y ω j).val + E.P ^ r * (H ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) =
      (((E.finrankBound r Y ω' j).val + E.P ^ r * (H ω' j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))
    rw [h3, h2]
  have hI2 := hI.mono hfunImpl (submoduleInjectiveSubmodule _)
  obtain ⟨hV, powIdentity_9⟩ := hI2.mvPolynomialDvdAeval hOneIdentity_12 (fun x => Equiv.addRight (lift x.1.1))
  have h1 := indepIff.2 ⟨hV, hR, powIdentity_9⟩
  let c2 : expIdentity E.w.D (E.P ^ e * E.Υ ^ 2) →+ expIdentity E.w.D (E.P ^ r) :=
    AddMonoidHom.compLeft (ZMod.castHom hd2Impl (ZMod (E.P ^ r))).toAddMonoidHom E.w.D
  let f : expIdentity E.w.D (E.P ^ e * E.Υ ^ 4) × ((expIdentity E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → expIdentity E.w.D (E.P ^ e))) ×
      expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) →+
      (expIdentity E.w.D (E.P ^ r) × expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ×
      (expIdentity E.w.D (E.P ^ e * E.Υ ^ 4) × (ι → expIdentity E.w.D (E.P ^ e))) :=
    AddMonoidHom.mk' (fun x => ((-c2 x.2.1.1, x.2.2), (x.1, x.2.1.2))) (fun a b => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, neg_add, Prod.mk_add_mk])
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨a, h'⟩, v, t⟩
    have hs : ∀ j, ∃ x, ZMod.castHom hd2Impl (ZMod (E.P ^ r)) x = -a j := fun j => ZMod.ringHom_surjective _ _
    choose x hx using hs
    refine ⟨(v, ((x, t), h')), ?_⟩
    have hc : c2 x = -a := funext hx
    show ((-c2 x, h'), (v, t)) = ((a, h'), (v, t))
    rw [hc, neg_neg]
  have h2 := IsUniformLocal.comp h1 (cardEqFintypeCardCardSubtype f hsurj)
  have h3 : IsUniformLocal (fun o => ((E.finrankBound r (fun ω j => -X ω j) o, H' o),
      (E.coeffIdentity (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) X o, fun z => T z o))) := by
    convert h2 using 2 with o
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext rfl rfl)
    funext j
    show E.finrankBound r (fun ω j => -X ω j) o j = -ZMod.castHom hd2Impl (ZMod (E.P ^ r)) (X o j)
    exact finrankBoundEqZMod_8 E hd2Impl X o j
  exact expIdentityMatrix E _ _ T (zModGt_50 E hreImpl _ H' _ T h3)

end ArtinLSeries.LocalResolutionData.AndTruePowDvdPowTheory

end
