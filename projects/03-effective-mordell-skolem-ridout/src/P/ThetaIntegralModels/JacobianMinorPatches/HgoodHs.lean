module
public import P.ThetaIntegralModels.JacobianMinorPatches.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.MinorPatches

open Arithmetic.CharZeroOpensCondition TensorProduct PDerivationLifts

private theorem iteratedPreimageSubmodule {B K ι : Type} [CommRing B] [Field K] [Algebra B K]
    (y : ι → K) (m : ℕ) :
    iteratedPreimage B y m ≤ Submodule.span B (Set.range (depInProof_12 y : (Fin m → ι) → K)) := by
  induction m with
  | zero =>
    rw [iteratedPreimage, pow_zero, Submodule.one_eq_span]
    exact Submodule.span_mono (by rintro _ rfl; exact ⟨Fin.elim0, by simp [depInProof_12]⟩)
  | succ m ih =>
    rw [iteratedPreimage, pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    exact ⟨Fin.snoc β a, by simp [depInProof_12, Fin.prod_univ_castSucc]⟩

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : OpenFrameMemberRedData R K g}
  {B T B' T' : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
  [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']
  {π : GenData F B} {π' : GenData F B'} {𝒟 : OrderCoordCarrier F B T} {onBaseInProof : OrderCoordCarrier F B' T'}
  {φ : 𝒟.OnBaseAlgebraMapRedOnFunData onBaseInProof}

private theorem onFunIdentity (hφ : CoordOnFunCondition π π' φ) (a : F.carrierInProof_3) :
    φ.onFun (coordInProof_4 F B T a) = coordInProof_4 F B' T' a := by
  change φ.onFun ((1 : T) ⊗ₜ (valInvSubtype B F.valueNeZero_16 F.origin a : submoduleLeSum B F.coord)) =
    (1 : T') ⊗ₜ (valInvSubtype B' F.valueNeZero_16 F.origin a : submoduleLeSum B' F.coord)
  rw [hφ.2.1, map_one]
  exact congrArg _ (Subtype.ext (hφ.1 _))

private theorem algebraMapIdentity_555 (hs : π.BaseAlgebraMapCondition 𝒟) (hs' : π'.BaseAlgebraMapCondition onBaseInProof) (b : B) :
    φ.mvPolynomialInProof_36 (algebraMap B T b) = algebraMap B' T' (φ.onBase b) := by
  have h := φ.baseIdentity_2 b
  rw [hs.1, hs'.1] at h
  exact h.symm

omit [Algebra R B] [Algebra R B'] in
private theorem onFunIdentity_2 (t : T) (z : T ⊗[B] submoduleLeSum B F.coord) :
    φ.onFun (t • z) = φ.mvPolynomialInProof_36 t • φ.onFun z := by
  rw [Algebra.smul_def, map_mul, φ.hOnFunEqAlgebraMap, ← Algebra.smul_def]

variable (π π' φ) in
private def IteratedPreimageCoordCondition (t : T ⊗[B] iteratedPreimage B F.coord (F.order + 2)) : Prop :=
  ∃ t' : T' ⊗[B'] iteratedPreimage B' F.coord (F.order + 2),
    iteratedPreimageCoord F B' T' _ t' = φ.onFun (iteratedPreimageCoord F B T _ t) ∧
      ∀ l, algebraTensorModuleRid B' T' (π'.form l) t' = φ.mvPolynomialInProof_36 (algebraTensorModuleRid B T (π.form l) t)

private theorem IteratedPreimageCoordCondition.add {t s : T ⊗[B] iteratedPreimage B F.coord (F.order + 2)}
    (ht : IteratedPreimageCoordCondition π π' φ t) (hs : IteratedPreimageCoordCondition π π' φ s) : IteratedPreimageCoordCondition π π' φ (t + s) := by
  obtain ⟨t', ht₁, ht₂⟩ := ht
  obtain ⟨s', hs₁, hs₂⟩ := hs
  exact ⟨t' + s', by simp [ht₁, hs₁], fun l => by simp [ht₂, hs₂]⟩

private theorem submoduleSpanInProof_40 (hφ : CoordOnFunCondition π π' φ) (hs : π.BaseAlgebraMapCondition 𝒟)
    (hs' : π'.BaseAlgebraMapCondition onBaseInProof) (hR : ∀ r, φ.onBase (algebraMap R B r) = algebraMap R B' r)
    (t : T ⊗[B] iteratedPreimage B F.coord (F.order + 2)) : IteratedPreimageCoordCondition π π' φ t := by
  have hle : Submodule.span B (Set.range (depInProof_12 F.coord : (Fin (F.order + 2) → _) → K)) ≤
      iteratedPreimage B F.coord (F.order + 2) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 (depMemIteratedPreimage B F.coord))
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => exact ht.add hs
  | tmul r s =>
    obtain ⟨s, hsmImpl⟩ := s
    refine Submodule.span_induction
      (p := fun x hx => ∀ r, IteratedPreimageCoordCondition π π' φ (r ⊗ₜ ⟨x, hle hx⟩)) ?_ ?_ ?_ ?_
      (iteratedPreimageSubmodule F.coord _ hsmImpl) r
    · rintro _ ⟨γ, rfl⟩ r
      refine ⟨φ.mvPolynomialInProof_36 r ⊗ₜ ⟨depInProof_12 F.coord γ, depMemIteratedPreimage _ _ _⟩, ?_, fun l => ?_⟩
      · simp only [LinearMap.baseChange_tmul, hφ.2.1]
        exact congrArg _ (Subtype.ext (by rw [hφ.1]; rfl))
      · simp [algebraTensorModuleRid, π.hFormEqAlgebraMap, π'.hFormEqAlgebraMap, Algebra.smul_def,
          algebraMapIdentity_555 hs hs', hR]
    · intro r
      have h0 : (⟨0, hle (zero_mem _)⟩ : iteratedPreimage B F.coord (F.order + 2)) = 0 := rfl
      rw [h0, tmul_zero]
      exact ⟨0, by simp, fun l => by simp⟩
    · intro x y hx hy ihx ihy r
      have h := (ihx r).add (ihy r)
      rwa [← tmul_add] at h
    · intro b x hx ih r
      have h := ih (b • r)
      rwa [smul_tmul] at h

private theorem existsAlgebraMapMinor (hgood : OriginOrderCondition F B T) (hs : π.BaseAlgebraMapCondition 𝒟) (ω : 𝒟.formsImpl)
    (E : Fin g → F.carrierInProof_4) (j : Fin g) :
    ∃ t, algebraMap B T (π.denCoord.minor π.base) • iteratedPreimageCoord F B T (F.order + 2) t =
      ∑ i, algebraMap B T (π.aevalEqZero_4 E j i) • (ω : Fin g → T ⊗[B] submoduleLeSum B F.coord) i := by
  have hz : ∑ i, algebraMap B T (π.aevalEqZero_4 E j i) • (ω : Fin g → T ⊗[B] submoduleLeSum B F.coord) i ∈
      𝒟.specialisesLeLogHeight (F.order + 2) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (ω.2 i trivial)
  obtain ⟨s, hs'⟩ := ((hgood.2.2.2.2 (F.order + 2) (by omega)).2 _).1 fun c => by
    simpa only [hs.2.2.2.1, hs.2.2.2.2.1] using hz c
  obtain ⟨u, hu⟩ := π.isUnitDenCoord.map (algebraMap B T)
  refine ⟨(↑u⁻¹ : T) • s, ?_⟩
  rw [map_smul, smul_smul, ← hu, Units.mul_inv, one_smul, hs']

private theorem algebraMapMinor_2 (hF : InjectiveAlgebraMapCondition_2) (hφ : CoordOnFunCondition π π' φ)
    (hs : π.BaseAlgebraMapCondition 𝒟) (hs' : π'.BaseAlgebraMapCondition onBaseInProof)
    (hR : ∀ r, φ.onBase (algebraMap R B r) = algebraMap R B' r) (ω : 𝒟.formsImpl)
    (E : Fin g → F.carrierInProof_4) (j : Fin g) {t : T ⊗[B] iteratedPreimage B F.coord (F.order + 2)}
    {t' : T' ⊗[B'] iteratedPreimage B' F.coord (F.order + 2)}
    (ht : algebraMap B T (π.denCoord.minor π.base) • iteratedPreimageCoord F B T _ t =
      ∑ i, algebraMap B T (π.aevalEqZero_4 E j i) • (ω : Fin g → T ⊗[B] submoduleLeSum B F.coord) i)
    (ht' : iteratedPreimageCoord F B' T' _ t' = φ.onFun (iteratedPreimageCoord F B T _ t)) :
    algebraMap B' T' (π'.denCoord.minor π'.base) • iteratedPreimageCoord F B' T' _ t' =
      ∑ b, algebraMap B' T' (π'.aevalEqZero_4 E j b) •
        (φ.push ω : Fin g → T' ⊗[B'] submoduleLeSum B' F.coord) b := by
  have hminImpl : ∀ E, φ.onBase (π.denCoord.minor E) = π'.denCoord.minor E := fun E => by
    rw [π.evalIdentity_15, hR, π'.evalIdentity_15]
  have hw : ∀ i, φ.onBase (π.expBound i) = arithmeticAbelianHeights_10 (π'.denCoord.minor π.base) i := by
    intro i
    simp only [GenData.expBound, arithmeticAbelianHeights_10]
    split_ifs <;> simp [hminImpl]
  have hmat := fun b i => hφ.2.2 b i
  simp only [GenData.aevalEqZero_4, map_mul, hminImpl, hw] at hmat
  have h := congrArg φ.onFun ht
  simp only [onFunIdentity_2, map_sum, ← ht', algebraMapIdentity_555 hs hs', GenData.aevalEqZero_4, map_mul, hminImpl,
    hw] at h
  have hunit : IsUnit (algebraMap B' T' (π'.denCoord.minor π.base)) := by
    simpa [hminImpl] using (π.isUnitDenCoord.map φ.onBase).map (algebraMap B' T')
  refine (hunit.smul_left_cancel).1 ?_
  rw [smul_comm, h]
  simp only [BaseRedAlgebraMapOnFunData.OnFunMatrixMatrixOnFunData.push, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have singleMembership := (hF B' K F.carrierInProof_3 F.carrierInProof_4 g F.coord π'.denCoord π'.injective).2.1
    π'.base E j (π.base a)
  rw [← mul_assoc, ← map_mul, singleMembership, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [GenData.aevalEqZero_4, map_mul]
  linear_combination (-algebraMap B' T' (π'.denCoord.minor (Function.update E j (π'.base b))))
    * hmat b a

theorem hgoodHs : ArithmeticAbelianHeightsCondition_325 := by
  intro hF R K _ _ _ g F B T _ _ _ _ _ π B' T' _ _ _ _ _ π' 𝒟 onBaseInProof μ μ' φ hgood hs hs' hμ hμ' hR hφ
  refine ⟨fun β => ?_, ?_⟩
  · rw [one_smul, hμ.1, hμ'.1, map_prod]
    exact Finset.prod_congr rfl fun i _ => onFunIdentity hφ (β i)
  · rintro ⟨E, j, l⟩ ω
    obtain ⟨t, ht⟩ := existsAlgebraMapMinor hgood hs ω E j
    obtain ⟨t', ht'₁, ht'₂⟩ := submoduleSpanInProof_40 hφ hs hs' hR t
    rw [one_mul, hμ.2 E j l ω t ht, ← ht'₂,
      hμ'.2 E j l _ t' (algebraMapMinor_2 hF hφ hs hs' hR ω E j ht ht'₁)]

end Arithmetic.AbelianHeights.MinorPatches
