import P.SiegelThetaBounds.ThetaCharacteristics.HfImageCongr

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace colIdentityMemValuationSubring

theorem cardIdentityEqSingle {ι : Type} [Fintype ι] (q : ι → ℚ) : ∃ F : ℕ, 0 < F ∧ ∃ r : ι → ℤ, ∀ i, (F : ℚ) * q i = r i := by
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, ?_⟩
  have : ∀ i, ∃ r : ℤ, ((∏ i, (q i).den : ℕ) : ℚ) * q i = r := fun i => by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
    refine ⟨k * (q i).num, ?_⟩
    rw [hk]; push_cast
    rw [← Rat.mul_den_eq_num]; ring
  choose r hr using this
  exact ⟨r, hr⟩
theorem integrableGtMeasure (A : matrixSymplecticGroup g ℚ) : ∃ D : ℕ, 0 < D ∧ ∃ B : matrixSymplecticGroup g ℤ, derivationInProof B = (D : ℚ) • A := by
  obtain ⟨F, hF, r, hr⟩ := cardIdentityEqSingle fun p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => A p.1 p.2
  exact ⟨F, hF, Matrix.of fun i j => r (i, j), by ext i j; exact (hr (i, j)).symm⟩
theorem injectiveInProof_6 {A B : matrixSymplecticGroup g ℤ} (h : derivationInProof A = derivationInProof B) : A = B := by
  ext i j; exact Int.cast_injective (α := ℚ) (congrFun (congrFun h i) j)
theorem derivationIdentity_9 (A B : matrixSymplecticGroup g ℤ) : derivationInProof (A + B) = derivationInProof A + derivationInProof B := by ext i j; simp [derivationInProof]
theorem derivationIdentity_5 (A B : matrixSymplecticGroup g ℤ) : derivationInProof (A - B) = derivationInProof A - derivationInProof B := by ext i j; simp [derivationInProof]
theorem mapApplyMatrixEq (n : ℤ) (A : matrixSymplecticGroup g ℤ) : derivationInProof (n • A) = (n : ℚ) • derivationInProof A := by
  ext i j; simp only [derivationInProof, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
theorem derivationIdentity_34 {ι : Type} (s : Finset ι) (A : ι → matrixSymplecticGroup g ℤ) : derivationInProof (∑ i ∈ s, A i) = ∑ i ∈ s, derivationInProof (A i) := by
  ext i j; simp [derivationInProof, Matrix.sum_apply]
theorem derivationIdentity_32 {N : ℕ} {A B : matrixSymplecticGroup g ℤ} (h : CoreCondition N A B) : ∃ Z : matrixSymplecticGroup g ℤ, derivationInProof A - (N : ℚ) • derivationInProof Z = derivationInProof B := by
  choose z hz using h
  refine ⟨Matrix.of z, ?_⟩
  ext i j
  have := congrArg (Int.cast : ℤ → ℚ) (hz i j)
  simp only [Matrix.sub_apply] at this
  push_cast at this
  simp only [derivationInProof, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
  linarith
theorem derivationEqSum_4 (φ : Module.Dual ℚ (matrixSymplecticGroup g ℚ)) : ∃ F : ℕ, 0 < F ∧ ∃ r : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g → ℤ,
    ∀ Z : matrixSymplecticGroup g ℤ, (F : ℚ) * φ (derivationInProof Z) = (∑ p, r p * Z p.1 p.2 : ℤ) := by
  obtain ⟨F, hF, r, hr⟩ := cardIdentityEqSingle fun p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => φ (Matrix.single p.1 p.2 1)
  refine ⟨F, hF, r, fun Z => ?_⟩
  have : derivationInProof Z = ∑ p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g, (Z p.1 p.2 : ℚ) • Matrix.single p.1 p.2 (1 : ℚ) := by
    rw [Fintype.sum_prod_type]
    conv_lhs => rw [Matrix.matrix_eq_sum_single (derivationInProof Z)]
    simp [derivationInProof]
  rw [this, map_sum, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, ← hr p, smul_eq_mul]; ring

theorem isOpenMemTarget (castMulVecLin : MatrixCoreConditionCondition_2) (PP : Set ((matrixSymplecticGroup g ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ) × Submodule ℚ (matrixSymplecticGroup g ℚ))) (a : ℕ → matrixSymplecticGroup g ℤ)
    (h : ∀ p ∈ PP, ∃ E : ℕ, 0 < E ∧ ∀ N : ℕ, 0 < N → ∃ Z : matrixSymplecticGroup g ℤ,
      (E : ℚ) • p.1 (derivationInProof (a N)) - (N : ℚ) • derivationInProof Z ∈ p.2) :
    ∃ D : ℕ, 0 < D ∧ ∀ N, 0 < N → ∃ B, (∀ p ∈ PP, p.1 (derivationInProof B) ∈ p.2) ∧ CoreCondition N (a (D * N)) B := by
  let Φ : Set (Module.Dual ℚ (matrixSymplecticGroup g ℚ)) := {φ | ∃ p ∈ PP, ∃ l ∈ p.2.dualAnnihilator, φ = l ∘ₗ p.1}
  obtain ⟨T, hT, eT⟩ := (Submodule.fg_span_iff_fg_span_finset_subset Φ).1
    (IsNoetherian.noetherian (Submodule.span ℚ Φ))
  have row : ∀ φ : T, ∃ F : ℕ, 0 < F ∧ ∃ r : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g → ℤ,
      (∀ Z : matrixSymplecticGroup g ℤ, (F : ℚ) * φ.1 (derivationInProof Z) = (∑ p, r p * Z p.1 p.2 : ℤ)) ∧
      ∀ N : ℕ, 0 < N → (N : ℤ) ∣ ∑ p, r p * a N p.1 p.2 := by
    intro φ
    obtain ⟨p, hp, l, hl, e⟩ := hT φ.2
    obtain ⟨E, hE, hZImpl⟩ := h p hp
    obtain ⟨F, hF, r, hr⟩ := derivationEqSum_4 φ.1
    obtain ⟨F', hF', r', hr'⟩ := derivationEqSum_4 l
    have k : ∀ Z : matrixSymplecticGroup g ℤ, ((E * F' * F : ℕ) : ℚ) * φ.1 (derivationInProof Z) =
        (∑ p, ((E * F' : ℕ) * r p) * Z p.1 p.2 : ℤ) := fun Z => by
      simp only [mul_assoc ((E * F' : ℕ) : ℤ), ← Finset.mul_sum]
      rw [Int.cast_mul, ← hr Z]; push_cast; ring
    refine ⟨E * F' * F, by positivity, fun p => (E * F' : ℕ) * r p, k, fun N hN => ?_⟩
    obtain ⟨Z, hZImpl⟩ := hZImpl N hN
    have z := (Submodule.mem_dualAnnihilator l).1 hl _ hZImpl
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at z
    refine ⟨F * ∑ p, r' p * Z p.1 p.2, Int.cast_injective (α := ℚ) ?_⟩
    rw [← k, Int.cast_mul, Int.cast_mul, ← hr' Z, e, LinearMap.comp_apply]
    push_cast
    linear_combination ((F' : ℚ) * F) * z
  choose F hF r hr hd using row
  obtain ⟨D, hD, hy⟩ := castMulVecLin (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) T (Matrix.of r)
  refine ⟨D, hD, fun N hN => ?_⟩
  obtain ⟨y, y0Impl, pointSubmodule_2⟩ := hy N (fun p => a (D * N) p.1 p.2) fun i => hd i (D * N) (Nat.mul_pos hD hN)
  refine ⟨Matrix.of fun i j => y (i, j), fun p hp => ?_, fun i j => pointSubmodule_2 (i, j)⟩
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff p.2 _).1 fun l hl => ?_
  have m : l ∘ₗ p.1 ∈ Submodule.span ℚ (T : Set (Module.Dual ℚ (matrixSymplecticGroup g ℚ))) :=
    eT ▸ Submodule.subset_span ⟨p, hp, l, hl, rfl⟩
  have : ∀ φ ∈ Submodule.span ℚ (T : Set (Module.Dual ℚ (matrixSymplecticGroup g ℚ))),
      φ (derivationInProof (Matrix.of fun i j => y (i, j))) = 0 := by
    intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem φ hφ =>
      have e := hr ⟨φ, hφ⟩ (Matrix.of fun i j => y (i, j))
      have e0 : (∑ p, r ⟨φ, hφ⟩ p * y p : ℤ) = 0 := congrFun y0Impl ⟨φ, hφ⟩
      simp only [Matrix.of_apply, Prod.mk.eta, e0, Int.cast_zero] at e
      exact (mul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 (hF _).ne')
    | zero => rfl
    | add _ _ _ _ a b => rw [LinearMap.add_apply, a, b, add_zero]
    | smul _ _ _ a => rw [LinearMap.smul_apply, a, smul_zero]
  exact this _ m

theorem mapMatrixIdentity_13 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : f.mapMatrix (J (Fin g) R) = J (Fin g) S := by
  ext (i | i) (j | j) <;> simp [J, Matrix.one_apply, apply_ite f]
theorem mapMatrixIdentity_5 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : matrixSymplecticGroup g R) :
    f.mapMatrix (Aᵀ * J (Fin g) R + J (Fin g) R * A) =
      (f.mapMatrix A)ᵀ * J (Fin g) S + J (Fin g) S * f.mapMatrix A := by
  rw [map_add, map_mul, map_mul, mapMatrixIdentity_13]; rfl
theorem derivationIff_3 {A : matrixSymplecticGroup g ℤ} : SubringIsHomogeneousOneData (derivationInProof A) ↔ SubringIsHomogeneousOneData A := by
  have := mapMatrixIdentity_5 (Int.castRingHom ℚ) A
  constructor
  · intro h; exact injectiveInProof_6 (this.trans (h.trans (by ext i j; simp [derivationInProof])))
  · intro h; unfold SubringIsHomogeneousOneData at h; rw [h, map_zero] at this; exact this.symm
theorem castRingHomZMod_6 (N : ℕ) {A : matrixSymplecticGroup g ℤ} (h : SubringIsHomogeneousOneData A) : SubringIsHomogeneousOneData (fractionRingAlgebraMap N A) := by
  have := mapMatrixIdentity_5 (Int.castRingHom (ZMod N)) A
  unfold SubringIsHomogeneousOneData at h; rw [h, map_zero] at this; exact this.symm
theorem conjIdentity_2 {R : Type} [CommRing R] {u v A : matrixSymplecticGroup g R} {k : ℤ} (h : u * v = 1)
    (hu : uᵀ * J (Fin g) R * u = k • J (Fin g) R) (hA : SubringIsHomogeneousOneData A) : SubringIsHomogeneousOneData (u * A * v) := by
  have h' : vᵀ * uᵀ = 1 := by rw [← transpose_mul, h, transpose_one]
  have : (u * A * v)ᵀ * J (Fin g) R + J (Fin g) R * (u * A * v) =
      vᵀ * (Aᵀ * (uᵀ * J (Fin g) R * u) + uᵀ * J (Fin g) R * u * A) * v := by
    simp only [transpose_mul, mul_add, add_mul, mul_assoc, h, mul_one]
    rw [← mul_assoc vᵀ uᵀ, h', one_mul]
  unfold SubringIsHomogeneousOneData at *
  rw [this, hu, mul_smul_comm, smul_mul_assoc, ← smul_add, hA, smul_zero, mul_zero, zero_mul]
theorem matrixIffZMod {ρ : ℂ ≃+* ℂ} {a b : Pt g} {u : ℕ → matrixSymplecticGroup g ℤ} (m : SrcTgtCoreConditionToRData ρ a b u) {N : ℕ} (hN : 0 < N)
    {v A : matrixSymplecticGroup g ℤ} (h : CoreCondition N (u N * v) 1) (hA : SubringIsHomogeneousOneData A) : SubringIsHomogeneousOneData (fractionRingAlgebraMap N (u N * A * v)) := by
  obtain ⟨k, -, c⟩ := m.mul N hN
  have e := matrixIff.1 c
  have e' := matrixIff.1 h
  have j : fractionRingAlgebraMap N (J (Fin g) ℤ) = J (Fin g) (ZMod N) := mapMatrixIdentity_13 _
  rw [map_mul, map_mul, map_zsmul, j] at e
  rw [map_mul, map_one] at e'
  rw [map_mul, map_mul]
  exact conjIdentity_2 e' e (castRingHomZMod_6 N hA)
theorem unfoldTransposeAdd {R : Type} [CommRing R] (W : matrixSymplecticGroup g R) : SubringIsHomogeneousOneData (W + J (Fin g) R * Wᵀ * J (Fin g) R) := by
  unfold SubringIsHomogeneousOneData
  simp only [transpose_add, transpose_mul, transpose_transpose, J_transpose, add_mul, mul_add, neg_mul, mul_neg,
    neg_neg, mul_assoc, J_squared, mul_one]
  rw [← mul_assoc (J (Fin g) R) (J (Fin g) R), J_squared]; simp
theorem mulEqW_2 {R : Type} [CommRing R] {W : matrixSymplecticGroup g R} (h : SubringIsHomogeneousOneData W) : J (Fin g) R * Wᵀ * J (Fin g) R = W := by
  rw [mul_assoc, eq_neg_of_add_eq_zero_left h, mul_neg, ← mul_assoc, J_squared]; simp
def colIdentity (Y : matrixSymplecticGroup g ℚ) : matrixSymplecticGroup g ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ := LinearMap.mulRight ℚ Y - LinearMap.mulLeft ℚ Y
def linearMapMulRight (g : ℕ) : matrixSymplecticGroup g ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ :=
  LinearMap.mulRight ℚ (J (Fin g) ℚ) ∘ₗ (transposeLinearEquiv _ _ ℚ ℚ).toLinearMap + LinearMap.mulLeft ℚ (J (Fin g) ℚ)
theorem colIdentityEqMul (Y A : matrixSymplecticGroup g ℚ) : colIdentity Y A = A * Y - Y * A := rfl
theorem addIdentity_1106 (A : matrixSymplecticGroup g ℚ) : linearMapMulRight g A = Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A := rfl
theorem derivationMemSubmodule {N : ℕ} {A : matrixSymplecticGroup g ℤ} (h : SubringIsHomogeneousOneData (fractionRingAlgebraMap N A)) :
    ∃ Z : matrixSymplecticGroup g ℤ, ((1 : ℕ) : ℚ) • linearMapMulRight g (derivationInProof A) - (N : ℚ) • derivationInProof Z ∈ (⊥ : Submodule ℚ (matrixSymplecticGroup g ℚ)) := by
  have : CoreCondition N (Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A) 0 :=
    matrixIff.2 ((mapMatrixIdentity_5 (Int.castRingHom (ZMod N)) A).trans (h.trans (map_zero _).symm))
  obtain ⟨Z, hZImpl⟩ := derivationIdentity_32 this
  have e : derivationInProof (Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A) = linearMapMulRight g (derivationInProof A) := mapMatrixIdentity_5 (Int.castRingHom ℚ) A
  refine ⟨Z, ?_⟩
  rw [Nat.cast_one, one_smul, ← e, hZImpl, Submodule.mem_bot]
  ext i j; simp [derivationInProof]

end colIdentityMemValuationSubring
end SiegelModularVarieties
