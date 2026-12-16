module
public import P.ThetaIntegralModels.JacobianMinorPatches.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.MinorPatches

open Arithmetic.CharZeroOpensCondition TensorProduct PDerivationLifts

private theorem tMembership_12 {A S A' S' : Type} [CommRing A] [CommRing S] [Algebra A S]
    [CommRing A'] [CommRing S'] [Algebra A' S'] (f : S →+* S') {s : Set S}
    {t : Subalgebra A' S'} (hA : ∀ a, f (algebraMap A S a) ∈ t) (hs : ∀ x ∈ s, f x ∈ t) {x : S}
    (hx : x ∈ Algebra.adjoin A s) : f x ∈ t := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap a => exact hA a
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

section Inclusion

variable {B B' K ι : Type} [CommRing B] [CommRing B'] [Field K] [Algebra B K] [Algebra B' K]
  {β : B →+* B'}

private theorem xMemAdjoin (hβ : ∀ b, algebraMap B' K (β b) = algebraMap B K b)
    (s : Set K) {x : K} (hx : x ∈ Algebra.adjoin B s) : x ∈ Algebra.adjoin B' s :=
  tMembership_12 (RingHom.id K) (fun b => hβ b ▸ algebraMap_mem _ (β b))
    (fun _ h => Algebra.subset_adjoin h) hx

private def ringHomCodRestrict (y : ι → K) (hβ : ∀ b, algebraMap B' K (β b) = algebraMap B K b) :
    submoduleLeSum B y →+* submoduleLeSum B' y :=
  RingHom.codRestrict (submoduleLeSum B y).val.toRingHom (submoduleLeSum B' y) fun v => xMemAdjoin hβ _ v.2

private theorem algebraMapIdentity_593 (y : ι → K)
    (hβ : ∀ b, algebraMap B' K (β b) = algebraMap B K b) (b : B) :
    ringHomCodRestrict y hβ (algebraMap B (submoduleLeSum B y) b) = algebraMap B' (submoduleLeSum B' y) (β b) :=
  Subtype.ext (hβ b).symm

end Inclusion

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : OpenFrameMemberRedData R K g}
  {B T : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]

omit [Algebra R B] in
private theorem fieldEqDerivation {𝒟 : OrderCoordCarrier F B T} (hred : ∀ v, 𝒟.red v = (1 : T) ⊗ₜ[B] v)
    (a : Fin g) (t : T) (v : submoduleLeSum B F.coord) : 𝒟.field a (t ⊗ₜ v) = t ⊗ₜ 𝒟.derivationInProof_7 a v := by
  have h := 𝒟.hFieldEqRed a v
  rw [hred, hred] at h
  rw [← mul_one t, ← smul_eq_mul, ← smul_tmul', Derivation.map_smul, h, smul_tmul', smul_eq_mul]

private theorem isUnitExpBound (π : GenData F B) (i : Fin g) : IsUnit (π.expBound i) := by
  unfold GenData.expBound arithmeticAbelianHeights_10
  split_ifs
  exacts [isUnit_one, π.isUnitDenCoord]

private theorem fieldIdentity_13 {B' : Type} [CommRing B'] [Algebra R B'] [Algebra B' K] (π : GenData F B)
    (π' : GenData F B') (E : Fin g → F.carrierInProof_4) (i : Fin g) (f : K) :
    π'.denCoord.field E i f = π.denCoord.field E i f := by
  simp_rw [DerivDerivationVolumeMinorData.fieldEqVolume, π.matrixIdentity_147, π'.matrixIdentity_147, π.hDenCoordIdentity_2, π'.hDenCoordIdentity_2,
    π.deriv_eq, π'.deriv_eq]

theorem hsHfield : ArithmeticAbelianHeightsCondition_370 := by
  intro hI hL hC R K _ _ _ g F B T _ _ _ _ _ π B' T' _ _ _ _ _ π' 𝒟 onBaseInProof β j hβ hj hs hs'
  obtain ⟨-, hred, hlc, hch, valuationWithZero_4, -, hfieldImpl⟩ := hs
  obtain ⟨-, primeCondition_25, hLeadingCoeffEqAlgebraMap, hch', hFinsuppEqBy_2, -, hHchHs⟩ := hs'
  set incl := ringHomCodRestrict F.coord (β := (β : B →+* B')) hβ
  obtain ⟨ψ, hψ⟩ := hL B T (submoduleLeSum B F.coord) (T' ⊗[B'] submoduleLeSum B' F.coord)
    ((algebraMap T' _).comp j) (Algebra.TensorProduct.includeRight.toRingHom.comp incl)
    fun b => by
      simp only [RingHom.comp_apply, hj, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeRight_apply, incl,
        Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      rw [Algebra.algebraMap_eq_smul_one (A := T'), smul_tmul, ← Algebra.algebraMap_eq_smul_one]
      exact congrArg _ (algebraMapIdentity_593 F.coord hβ b).symm
  have hψ' : ∀ t v, ψ (t ⊗ₜ v) = j t ⊗ₜ incl v := fun t v => by
    rw [hψ]
    simp [Algebra.TensorProduct.algebraMap_apply]
  have hcoord : ∀ a, Units.map ψ.toMonoidHom (coordInProof_4 F B T a) = coordInProof_4 F B' T' a :=
    fun a => Units.ext <| (hψ' 1 _).trans (by rw [map_one]; rfl)
  have halg : ∀ r, ψ (algebraMap T _ r) = algebraMap T' _ (j r) := fun r => by
    simpa [Algebra.TensorProduct.algebraMap_apply] using hψ' r 1
  have hU : ∀ b, IsUnit (π'.expBound b * (β : B →+* B') (π.denCoord.minor π.base)) :=
    fun b => (isUnitExpBound π' b).mul (π.isUnitDenCoord.map _)
  obtain ⟨m, hm⟩ : ∃ m : Fin g → Fin g → B', ∀ b i, m b i =
      Ring.inverse (π'.expBound b * (β : B →+* B') (π.denCoord.minor π.base)) *
        (β : B →+* B') (π.aevalEqZero_4 π'.base b i) := ⟨_, fun _ _ => rfl⟩
  have hcoefImpl : ∀ b a, algebraMap B' K (π'.expBound b * (β : B →+* B') (π.denCoord.minor π.base)) *
      algebraMap B' K (m b a) = algebraMap B K (π.aevalEqZero_4 π'.base b a) := fun b a => by
    rw [← map_mul, hm, ← mul_assoc, Ring.mul_inverse_cancel _ (hU b), one_mul,
      AlgHom.coe_toRingHom, hβ]
  have hkeyImpl : ∀ b v, onBaseInProof.derivationInProof_7 b (incl v) = ∑ a, m b a • incl (𝒟.derivationInProof_7 a v) := by
    intro b v
    apply Subtype.ext
    apply mul_left_cancel₀ ((hU b).map (algebraMap B' K)).ne_zero
    have hsum : algebraMap B' K (π'.expBound b * (β : B →+* B') (π.denCoord.minor π.base)) *
        ((∑ a, m b a • incl (𝒟.derivationInProof_7 a v) : submoduleLeSum B' F.coord) : K) =
          ∑ a, algebraMap B K (π.denCoord.minor (Function.update π'.base b (π.base a))) *
            π.denCoord.field π.base a v := by
      rw [AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Subalgebra.coe_smul, Algebra.smul_def, ← mul_assoc, hcoefImpl, GenData.aevalEqZero_4, map_mul,
        mul_assoc, ← hfieldImpl a v]
      rfl
    rw [hsum, ← (hI B K _ _ g F.coord π.denCoord π.injective).1 π.base π'.base b v, map_mul,
      mul_comm (algebraMap B' K _), mul_assoc, hHchHs, AlgHom.coe_toRingHom, hβ, fieldIdentity_13 π π']
    rfl
  refine ⟨{
      mvPolynomialInProof_36 := j
      onFun := ψ
      matrix := fun b i => algebraMap B' T' (m b i)
      hOnFunEqAlgebraMap := halg
      hChartMembership_3 := fun c z hz => ?_
      hOnFunEqPole := fun c => ?_
      hFieldEqMatrix := fun b z => ?_
      onBase := β
      hMap_67 := incl
      hAlgebraMapIdentity_5 := algebraMapIdentity_593 F.coord hβ
      hRedEqOnFun := fun v => by rw [hred, primeCondition_25, hψ', map_one]
      hMem_8 := fun c v hvImpl => ?_ }, rfl, rfl, fun _ => rfl, hψ', fun b i => ?_⟩
  · rw [hch] at hz
    rw [hch']
    refine tMembership_12 ψ (fun r => halg r ▸ algebraMap_mem _ _) ?_ hz
    rintro _ ⟨a, rfl⟩
    refine Algebra.subset_adjoin ⟨a, ?_⟩
    beta_reduce
    rw [← hcoord a, ← hcoord c, ← map_inv, ← map_mul]
    rfl
  · rw [valuationWithZero_4, hFinsuppEqBy_2, ← hcoord c, ← map_inv]
    rfl
  · induction z with
    | tmul t v =>
      rw [hψ', fieldEqDerivation primeCondition_25, hkeyImpl, tmul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [fieldEqDerivation hred, hψ', smul_tmul', smul_eq_mul, ← Algebra.smul_def, smul_tmul]
    | add x y hx hy => simp only [map_add, hx, hy, smul_add, Finset.sum_add_distrib]
  · rw [hlc] at hvImpl
    rw [hLeadingCoeffEqAlgebraMap]
    exact ((hC B' K _ F.coord F.valueNeZero_16 F.origin).1 c _).2
      (xMemAdjoin hβ _ (((hC B K _ F.coord F.valueNeZero_16 F.origin).1 c v).1 hvImpl))
  · dsimp only
    rw [← map_mul, hm, ← mul_assoc, Ring.mul_inverse_cancel _ (hU b), one_mul]

end Arithmetic.AbelianHeights.MinorPatches
