module
public import P.ThetaIntegralModels.JacobianMinorPatches.ArithmeticAbelianHeightsCondition

public section

namespace Arithmetic.AbelianHeights.MinorPatches

open Arithmetic.CharZeroOpensCondition TensorProduct PDerivationLifts

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : OpenFrameMemberRedData R K g}
  {B T : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]

private theorem iteratedPreimageSubmodule {ι : Type} (y : ι → K) (m : ℕ) :
    iteratedPreimage B y m ≤ Submodule.span B (Set.range fun γ : Fin m → ι => depInProof_12 y γ) := by
  induction m with
  | zero =>
    rw [iteratedPreimage, pow_zero, Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨Fin.elim0, by simp [depInProof_12]⟩
  | succ m ih =>
    rw [iteratedPreimage, pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨Fin.snoc β a, by simp [depInProof_12, Fin.prod_univ_castSucc]⟩

private theorem depGt_8 {ι : Type} (y : ι → K) (m : ℕ) (p : iteratedPreimage B y m) :
    p ∈ Submodule.span B (Set.range fun γ : Fin m → ι =>
      (⟨depInProof_12 y γ, depMemIteratedPreimage B y γ⟩ : iteratedPreimage B y m)) := by
  have key := iteratedPreimageSubmodule y m p.2
  rw [show (Set.range fun γ : Fin m → ι => depInProof_12 y γ) = (iteratedPreimage B y m).subtype ''
    Set.range fun γ : Fin m → ι => (⟨depInProof_12 y γ, depMemIteratedPreimage B y γ⟩ : iteratedPreimage B y m)
    by rw [← Set.range_comp]; rfl, ← Submodule.map_span] at key
  obtain ⟨q, hq, hqp⟩ := key
  rwa [← Subtype.ext hqp]

omit [Algebra R B] in
private theorem onFunIdentity_2 {𝒟 : OrderCoordCarrier F B T} (φ : 𝒟.OnFunMatrixMatrixOnFunData 𝒟) (r : T)
    (z : T ⊗[B] submoduleLeSum B F.coord) : φ.onFun (r • z) = φ.mvPolynomialInProof_36 r • φ.onFun z := by
  rw [Algebra.smul_def, map_mul, φ.hOnFunEqAlgebraMap, ← Algebra.smul_def]

omit [Algebra R B] in
private theorem onFunIdentity {𝒟 : OrderCoordCarrier F B T} {t : Tˣ} {φ : 𝒟.OnFunMatrixMatrixOnFunData 𝒟}
    (hφ : CoordScaleCondition t φ) (a : F.carrierInProof_3) :
    φ.onFun (coordInProof_4 F B T a) = coordInProof_4 F B T a := by
  have h := hφ.1 0 1 (valInvSubtype B F.valueNeZero_16 F.origin a)
    (by simp [valInvSubtype, map_div₀, F.hScaleEqCoord])
  simpa [coordInProof_4, unitsTensorProduct] using h

private theorem onFunEqMvPolynomial [IsScalarTower R B K] {𝒟 : OrderCoordCarrier F B T} {t : Tˣ}
    {φ : 𝒟.OnFunMatrixMatrixOnFunData 𝒟} (hφ : CoordScaleCondition t φ)
    (hR : ∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r →
      φ.mvPolynomialInProof_36 (algebraMap B T (algebraMap R B r)) =
        (t : T) ^ d * algebraMap B T (algebraMap R B r))
    (π : GenData F B) (l : F.SubfieldWittVectorCondition) (s : T ⊗[B] iteratedPreimage B F.coord (F.order + 2)) :
    ∃ s', φ.onFun (iteratedPreimageCoord F B T _ s) = iteratedPreimageCoord F B T _ s' ∧
      φ.mvPolynomialInProof_36 (algebraTensorModuleRid B T (π.form l) s) =
        (t : T) ^ F.monicConditionFactorial * algebraTensorModuleRid B T (π.form l) s' := by
  induction s using TensorProduct.inductionOn with
  | add s₁ s₂ h₁ h₂ =>
    obtain ⟨s₁', e₁, f₁⟩ := h₁
    obtain ⟨s₂', e₂, f₂⟩ := h₂
    exact ⟨s₁' + s₂', by rw [map_add, map_add, e₁, e₂, map_add],
      by rw [map_add, map_add, f₁, f₂, map_add, mul_add]⟩
  | tmul r p =>
    refine Submodule.span_induction (p := fun p _ => ∀ r : T, ∃ s',
      φ.onFun (iteratedPreimageCoord F B T _ (r ⊗ₜ p)) = iteratedPreimageCoord F B T _ s' ∧
      φ.mvPolynomialInProof_36 (algebraTensorModuleRid B T (π.form l) (r ⊗ₜ p)) =
        (t : T) ^ F.monicConditionFactorial * algebraTensorModuleRid B T (π.form l) s') ?_ ?_ ?_ ?_
      (depGt_8 F.coord _ p) r
    · rintro _ ⟨γ, rfl⟩ r
      refine ⟨φ.mvPolynomialInProof_36 r ⊗ₜ ⟨depInProof_12 F.coord γ, depMemIteratedPreimage B F.coord γ⟩, ?_,
        ?_⟩
      · have h := hφ.1 0 r (iteratedPreimage_2 B F.coord F.origin _
          ⟨depInProof_12 F.coord γ, depMemIteratedPreimage B F.coord γ⟩)
          (by simp [iteratedPreimage_2, depInProof_12, map_div₀, map_prod, F.hScaleEqCoord])
        simpa using h
      · simp only [algebraTensorModuleRid, LinearMap.comp_apply, LinearMap.baseChange_tmul,
          LinearEquiv.coe_coe, AlgebraTensorModule.rid_tmul, π.hFormEqAlgebraMap, Algebra.smul_def,
          map_mul, hR _ _ (F.redInProof_4 l γ)]
        ring
    · intro r
      exact ⟨0, by simp⟩
    · intro p q _ _ hp hq r
      obtain ⟨p', e₁, f₁⟩ := hp r
      obtain ⟨q', e₂, f₂⟩ := hq r
      exact ⟨p' + q', by rw [tmul_add, map_add, map_add, e₁, e₂, map_add],
        by rw [tmul_add, map_add, map_add, f₁, f₂, map_add, mul_add]⟩
    · intro b p _ hp r
      rw [← smul_tmul]
      exact hp _

private theorem orderEqZ {π : GenData F B} {𝒟 : OrderCoordCarrier F B T} (hs : π.BaseAlgebraMapCondition 𝒟)
    (hg : OriginOrderCondition F B T) {z : T ⊗[B] submoduleLeSum B F.coord} (hz : z ∈ 𝒟.specialisesLeLogHeight (F.order + 2)) :
    ∃ s, iteratedPreimageCoord F B T (F.order + 2) s = z := by
  refine LinearMap.mem_range.1 (((hg.2.2.2.2 _ (Nat.le_add_right _ 2)).2 z).1 fun c => ?_)
  have h := hz c
  rwa [hs.2.2.2.1, hs.2.2.2.2.1] at h

theorem hgoodMinpolyIdentity : ArithmeticAbelianHeightsCondition_337 := by
  intro hL R K _ _ _ g F B T _ _ _ _ _ _ π 𝒟 μ t φ hg hgood hs hμ hR hφ
  obtain ⟨f, hf⟩ : ∃ f : ℤ, f = F.integerInProof_2 + (g - 1 : ℤ) * F.naturalInProof_5 := ⟨_, rfl⟩
  obtain ⟨minpolyIdentity, hmdImpl⟩ : ∃ minpolyIdentity : ℕ, minpolyIdentity = F.integerInProof_2 + g * F.naturalInProof_5 := ⟨_, rfl⟩
  refine ⟨⟨fun β => ?_, fun x ω => ?_⟩, ?_⟩
  · rw [hμ.1 β, one_smul, map_prod]
    exact Finset.prod_congr rfl fun i _ => onFunIdentity hφ (β i)
  · obtain ⟨E, j, l⟩ := x
    have hu : IsUnit (algebraMap B T (π.denCoord.minor π.base)) := π.isUnitDenCoord.map _
    have hMatrixGt : ∀ E', φ.mvPolynomialInProof_36 (algebraMap B T (π.denCoord.minor E')) =
        ((t ^ (minpolyIdentity : ℤ) : Tˣ) : T) * algebraMap B T (π.denCoord.minor E') := fun E' => by
      rw [π.evalIdentity_15, hR minpolyIdentity _ (hmdImpl ▸ (hL R K g F B π).1 E'), zpow_natCast,
        Units.val_pow_eq_pow_val]
    have hpushImpl : ∀ i, φ.onFun ((ω : Fin g → T ⊗[B] submoduleLeSum B F.coord) i) =
        ((t ^ integerNatural F i : Tˣ) : T) • (φ.push ω : Fin g → T ⊗[B] submoduleLeSum B F.coord) i := by
      intro i
      simp only [BaseRedAlgebraMapOnFunData.OnFunMatrixMatrixOnFunData.push, hφ.2, Matrix.diagonal_apply, ite_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, smul_smul, ← Units.val_mul, ← zpow_add,
        add_neg_cancel, zpow_zero, Units.val_one, one_smul]
    have htermImpl : ∀ i, φ.mvPolynomialInProof_36 (algebraMap B T (π.aevalEqZero_4 E j i)) •
        φ.onFun ((ω : Fin g → T ⊗[B] submoduleLeSum B F.coord) i) = ((t ^ ((minpolyIdentity : ℤ) + f) : Tˣ) : T) •
          (algebraMap B T (π.aevalEqZero_4 E j i) • (φ.push ω : Fin g → T ⊗[B] submoduleLeSum B F.coord) i) := by
      intro i
      rw [hpushImpl, smul_smul, smul_smul]
      congr 1
      simp only [GenData.aevalEqZero_4, GenData.expBound, arithmeticAbelianHeights_10, integerNatural]
      split_ifs <;> simp only [map_mul, mul_one, hMatrixGt]
      · rw [← hf, zpow_add, Units.val_mul]
        ring
      · rw [show (minpolyIdentity : ℤ) + f = minpolyIdentity + minpolyIdentity + -F.naturalInProof_5 by rw [hf, hmdImpl]; push_cast; ring,
          zpow_add, zpow_add, Units.val_mul, Units.val_mul]
        ring
    obtain ⟨s, hs₀⟩ := orderEqZ hs hgood (Submodule.smul_mem _ (↑hu.unit⁻¹ : T)
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (algebraMap B T (π.aevalEqZero_4 E j i))
        (ω.2 i trivial)))
    have hSDivisibility : algebraMap B T (π.denCoord.minor π.base) • iteratedPreimageCoord F B T _ s =
        ∑ i, algebraMap B T (π.aevalEqZero_4 E j i) • (ω : Fin g → T ⊗[B] submoduleLeSum B F.coord) i := by
      rw [hs₀, smul_smul, IsUnit.mul_val_inv, one_smul]
    obtain ⟨s', hCastAddIdentity, hNatAddEqHouse⟩ := onFunEqMvPolynomial hφ hR π l s
    have h₁ := congrArg φ.onFun hSDivisibility
    rw [onFunIdentity_2, hCastAddIdentity, hMatrixGt, map_sum] at h₁
    simp only [onFunIdentity_2, htermImpl, ← Finset.smul_sum] at h₁
    have hAlgebraMapDenCoord : algebraMap B T (π.denCoord.minor π.base) •
        iteratedPreimageCoord F B T _ (((t ^ (-f) : Tˣ) : T) • s') =
          ∑ i, algebraMap B T (π.aevalEqZero_4 E j i) • (φ.push ω : Fin g → T ⊗[B] submoduleLeSum B F.coord) i := by
      calc _ = ((t ^ (-((minpolyIdentity : ℤ) + f)) : Tˣ) : T) • ((((t ^ (minpolyIdentity : ℤ) : Tˣ) : T) *
            algebraMap B T (π.denCoord.minor π.base)) • iteratedPreimageCoord F B T _ s') := by
            rw [map_smul, smul_smul, smul_smul, ← mul_assoc, ← Units.val_mul, ← zpow_add,
              show -((minpolyIdentity : ℤ) + f) + minpolyIdentity = -f by ring, mul_comm]
        _ = _ := by
            rw [h₁, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
              Units.val_one, one_smul]
    rw [hμ.2 E j l ω s hSDivisibility, hμ.2 E j l (φ.push ω) _ hAlgebraMapDenCoord, hNatAddEqHouse, map_smul, smul_eq_mul,
      ← mul_assoc, ← Units.val_mul, ← zpow_add]
    congr 1
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, hf]
    congr 2
    ring
  · obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [hφ.2, Matrix.det_diagonal, Fin.prod_univ_succ]
    simp only [integerNatural, Fin.val_zero, Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte,
      neg_neg, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add]
    congr 2
    push_cast
    ring

end Arithmetic.AbelianHeights.MinorPatches
