module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisPrimeEstimates.ModulusChanges.IndepLeCard
public import P.GaloisPrimeEstimates.ModulusChanges.GaloisHuniq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.MulSemiringActionRightInvTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem addGt_61 (w : PairMemDomUpperData L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) {n q : ℕ} [NeZero q]
    [NeZero ((P : ℕ) ^ n)] {κ : Type} [Fintype κ] [DecidableEq κ] [DecidableEq (L ≃ₐ[ℚ] L)]
    (hdivImpl : (P : ℕ) ^ n ∣ q ∨ Fintype.card κ ≤ 1) (A : κ → MixedSampleSpace → expIdentity w.D q) (hA : IsUniformLocal fun o k => A k o)
    (E : Unit × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : IsUniformLocal fun o i => E i o)
    (hEAImpl : Indep (fun o i => E i o) fun o k => A k o) :
    IsUniformLocal (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E ((), i.2) o + w.fractionRingAlgebraMap P n (i.2 • lieLeNorm (w.linearIndependentMemSubmodule 1) (A i.1 o))) := by
  have hrd : ∀ (τ : L ≃ₐ[ℚ] L) (a : 𝓞 L), w.fractionRingAlgebraMap P n (τ • a) =
      ((w.primesZMod P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) a := by
    intro τ a
    rw [PairMemDomUpperData.fractionRingAlgebraMap, dif_pos hP]
    rfl
  rcases hdivImpl with hdivImpl | hcard
  ·
    let mvPolynomialInProof_19 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod ((P : ℕ) ^ n) := fun τ =>
      (w.primesZMod P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)
    have hb : Function.Bijective (euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19) := w.bijectiveGtMulSemiringAction hP n
    let c : ZMod q →+* ZMod ((P : ℕ) ^ n) := ZMod.castHom hdivImpl _
    let φ : (κ → expIdentity w.D q) →+ (κ → expIdentity w.D ((P : ℕ) ^ n)) :=
      { toFun := fun a k j => c (a k j)
        map_zero' := by
          funext k j
          simp
        map_add' := fun a b => by
          funext k j
          simp }
    have hφ : Function.Surjective φ := by
      intro y
      refine ⟨fun k j => (((y k j).val : ℕ) : ZMod q), funext fun k => funext fun j => ?_⟩
      show c _ = _
      rw [map_natCast, ZMod.natCast_zmod_val]
    have hY : IsUniformLocal fun o => φ (fun k => A k o) := IsUniformLocal.comp hA (cardEqFintypeCardCardSubtype φ hφ)
    have hR : IsUniformLocal fun o (i : κ × (L ≃ₐ[ℚ] L)) => w.fractionRingAlgebraMap P n (i.2 • lieLeNorm (w.linearIndependentMemSubmodule 1) (A i.1 o)) := by
      have h := expIdentityZModGt (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 hb hY
      convert h using 1
      funext o i
      rw [hrd, zModIdentity_17]
      simp only [euclideanSpaceSpace]
      refine Finset.sum_congr rfl fun j _ => ?_
      show _ = c (A i.1 o j) * _
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    have hRA : IsDeterminedBy (fun o (i : κ × (L ≃ₐ[ℚ] L)) => w.fractionRingAlgebraMap P n (i.2 • lieLeNorm (w.linearIndependentMemSubmodule 1) (A i.1 o)))
        (fun o k => A k o) := by
      intro o o' h
      funext i
      have h1 := congrFun h i.1
      simp only at h1
      simp only [h1]
    have hRE := (Indep.mono hEAImpl (ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleInjectiveSubmodule _) hRA).symm
    have key := (Indep.mvPolynomialDvdAeval hR hRE fun e =>
      Equiv.addLeft (fun i : κ × (L ≃ₐ[ℚ] L) => e ((), i.2))).1
    convert key using 1
    funext o i
    simp only [Equiv.coe_addLeft, Pi.add_apply]
  · rcases isEmpty_or_nonempty κ with hκ | hNeInProof
    ·
      refine ⟨⟨∅, by intro o o' _; exact funext fun i => isEmptyElim i.1⟩, fun c => ?_⟩
      have hc : Fintype.card (κ × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨c, fun f => funext fun i => isEmptyElim i.1⟩
      have hallImpl : ∀ o, (fun i : κ × (L ≃ₐ[ℚ] L) =>
          E ((), i.2) o + w.fractionRingAlgebraMap P n (i.2 • lieLeNorm (w.linearIndependentMemSubmodule 1) (A i.1 o))) = c :=
        fun o => funext fun i => isEmptyElim i.1
      simp only [eventProbability, hallImpl, Set.setOf_true, probReal_univ, hc]
      norm_num
    ·
      obtain ⟨mvPolynomialInProof⟩ := hNeInProof
      have hsub : Subsingleton κ := Fintype.card_le_one_iff_subsingleton.mp hcard
      let g : (κ → expIdentity w.D q) → Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n) :=
        fun a i => w.fractionRingAlgebraMap P n (i.2 • lieLeNorm (w.linearIndependentMemSubmodule 1) (a mvPolynomialInProof))
      have key := (Indep.mvPolynomialDvdAeval hE hEAImpl fun a => Equiv.addRight (g a)).1
      let e1 : Unit ≃ κ :=
        { toFun := fun _ => mvPolynomialInProof
          invFun := fun _ => ()
          left_inv := fun _ => rfl
          right_inv := fun k => Subsingleton.elim _ _ }
      let Φ : (Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃ (κ × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
        Equiv.arrowCongr (Equiv.prodCongr e1 (Equiv.refl _)) (Equiv.refl _)
      have key2Impl := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep key Φ
      convert key2Impl using 1
      funext o i
      obtain ⟨k, τ⟩ := i
      obtain rfl := Subsingleton.elim k mvPolynomialInProof
      rfl

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.MulSemiringActionRightInvTheory
