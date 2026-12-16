import P.SiegelThetaBounds.ThetaCharacteristics.Nonnegative

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace colIdentityMemValuationSubring

theorem bIdentity_15 {D : ℕ} {B : matrixSymplecticGroup g ℤ} (h : CoreCondition D B 0) : ∃ B' : matrixSymplecticGroup g ℤ, B = (D : ℤ) • B' := by
  choose z hz using h
  exact ⟨Matrix.of z, by ext i j; simpa using hz i j⟩
theorem coreCondition_42 {D N : ℕ} (hD : 0 < D) {A B : matrixSymplecticGroup g ℤ} (h : CoreCondition (D * N) ((D : ℤ) • A) ((D : ℤ) • B)) :
    CoreCondition N A B := fun i j => by
  have := h i j
  rw [← smul_sub, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul] at this
  exact Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.2 hD.ne') this
theorem coreCondition_46 (D : ℕ) (A : matrixSymplecticGroup g ℤ) : CoreCondition D ((D : ℤ) • A) 0 := fun i j => by
  rw [sub_zero, Matrix.smul_apply, smul_eq_mul]; exact Dvd.intro _ rfl
theorem coreCondition_36 {N : ℕ} {u v : matrixSymplecticGroup g ℤ} (h : CoreCondition N (v * u) 1) : CoreCondition N (u * v) 1 := by
  rw [matrixIff, map_mul, map_one] at *
  exact mul_eq_one_comm.1 h
theorem mvPolynomialEqTotalDegree {D N : ℕ} (hD : 0 < D) {u₁ lamSubmodule v A C : matrixSymplecticGroup g ℤ} (hvImpl : CoreCondition D (u₁ * v) 1)
    (h : CoreCondition (D * N) (lamSubmodule * ((D : ℤ) • A)) (C * u₁)) : ∃ B, C = (D : ℤ) • B ∧ CoreCondition N (lamSubmodule * A) (B * u₁) := by
  have a := matrixIffMulAssoc (coreCondition (Dvd.intro N rfl) h) (coreCondition_2 D v)
  have b := matrixIffMulAssoc (coreCondition_2 D C) hvImpl
  rw [mul_one, ← mul_assoc] at b
  rw [mul_smul_comm, smul_mul_assoc] at a
  obtain ⟨B, rfl⟩ := bIdentity_15 (coreCondition_3 (coreCondition_4 b) (coreCondition_3 (coreCondition_4 a) (coreCondition_46 _ _)))
  rw [mul_smul_comm, smul_mul_assoc] at h
  exact ⟨B, rfl, coreCondition_42 hD h⟩
theorem denEqOne {u₁ lamSubmodule : ℕ → matrixSymplecticGroup g ℤ} (c₁ : ∀ N N', 0 < N' → N ∣ N' → CoreCondition N (u₁ N) (u₁ N'))
    (c₂ : ∀ N N', 0 < N' → N ∣ N' → CoreCondition N (lamSubmodule N) (lamSubmodule N')) (i₁ : ∀ N, 0 < N → ∃ v, CoreCondition N (u₁ N * v) 1)
    {A : matrixSymplecticGroup g ℤ} {β : matrixSymplecticGroup g ℚ} (h : SrcSubMembershipConstSrcData u₁ lamSubmodule (derivationInProof A) β) :
    ∃ B, derivationInProof B = β ∧ ∀ N, 0 < N → CoreCondition N (lamSubmodule N * A) (B * u₁ N) := by
  obtain ⟨D, A', C, hD, eA, eCImpl, c⟩ := h
  obtain rfl : A' = (D : ℤ) • A := injectiveInProof_6 (by rw [eA, mapApplyMatrixEq, Int.cast_natCast])
  have k : ∀ N, 0 < N → ∃ B, derivationInProof B = β ∧ CoreCondition N (lamSubmodule N * A) (B * u₁ N) := fun N hN => by
    have p := Nat.mul_pos hD hN
    obtain ⟨v, hvImpl⟩ := i₁ _ p
    obtain ⟨B, rfl, hB⟩ := mvPolynomialEqTotalDegree hD (coreCondition (Dvd.intro N rfl) hvImpl) (c _ p)
    rw [mapApplyMatrixEq, Int.cast_natCast] at eCImpl
    exact ⟨B, smul_right_injective _ (Nat.cast_ne_zero.2 hD.ne') eCImpl,
      coreCondition_3 (matrixIffMulAssoc (c₂ N _ p (Dvd.intro_left D rfl)) (coreCondition_2 _ _))
        (coreCondition_3 hB (matrixIffMulAssoc (coreCondition_2 _ _) (coreCondition_4 (c₁ N _ p (Dvd.intro_left D rfl)))))⟩
  obtain ⟨B, hB, -⟩ := k 1 one_pos
  refine ⟨B, hB, fun N hN => ?_⟩
  obtain ⟨B', hB', h⟩ := k N hN
  rwa [injectiveInProof_6 (hB.trans hB'.symm)]

theorem coeffEqF (h2 : TendstoFilterCondition) (g2 : USymplecticGroupCondition) (continuousLinearMapInProof : CoreConditionToRCondition) : addSubgroupToAffine := by
  have tEqMul : ∀ g σ (u u' : ℕ → matrixSymplecticGroup g ℤ) N, 0 < N → CoreCondition N (u N * u' N) 1 → ∀ x x', CoreConditionGeneralPosition σ u N x x' →
      CoreConditionGeneralPosition σ.symm u' N x' x := by
    rintro g σ u u' N hN c x x' ⟨v, mv, comapIffValuation⟩
    obtain ⟨v', hCardEqBy_5, hMulEqMulAssoc_2⟩ := (continuousLinearMapInProof g σ x x' v mv).1
    refine ⟨v', hCardEqBy_5, ?_⟩
    have a := matrixIffMulAssoc (coreCondition_2 N (v' N)) (coreCondition_3 (matrixIffMulAssoc comapIffValuation (coreCondition_2 N (u' N))) c)
    have b := matrixIffMulAssoc (hMulEqMulAssoc_2 N hN) (coreCondition_2 N (u' N))
    rw [mul_one, ← mul_assoc] at a
    rw [one_mul] at b
    exact coreCondition_3 (coreCondition_4 a) b
  intro g σ τ τ' u mk
  obtain ⟨u', mk', c⟩ := (continuousLinearMapInProof g σ τ τ' u mk).1
  refine ⟨⟨u', mk', fun N hN => ⟨c N hN, coreCondition_36 (c N hN), fun x x' =>
    ⟨tEqMul g σ u u' N hN (coreCondition_36 (c N hN)) x x', tEqMul g σ.symm u' u N hN (c N hN) x' x⟩⟩⟩, fun γ τ'' u'' m => ?_⟩
  rw [arithmeticActionIdentity_9 h2] at m
  obtain ⟨β, hβ, prodEqZero, e⟩ := g2 g σ τ τ' τ'' u u'' _ ((h2 g).2.1 γ).1 mk m
  obtain ⟨B, rfl, hB⟩ := denEqOne mk.zModIdentity m.zModIdentity (fun N hN => ⟨u' N, coreCondition_36 (c N hN)⟩) prodEqZero
  have j : derivationInProof (J (Fin g) ℤ) = J (Fin g) ℚ := mapMatrixIdentity_13 (Int.castRingHom ℚ)
  refine ⟨⟨B, SymplecticGroup.mem_iff.2 (injectiveInProof_6 ?_)⟩, by rw [arithmeticActionIdentity_9 h2]; exact e, hB⟩
  rw [mulIdentity_12, mulIdentity_12, j]
  exact SymplecticGroup.mem_iff.1 hβ

theorem castMulVecLin : MatrixCoreConditionCondition_2 := by
  intro κ κ' _ _ L
  classical
  let f : (κ → ℚ) →ₗ[ℚ] κ' → ℚ := (L.map (Int.cast : ℤ → ℚ)).mulVecLin
  obtain ⟨s₁, h₁⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨s₂, h₂⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have hs : ∀ x, f (s₁ (s₂ (f x))) = f x := fun x => by
    have a : s₂ (f x) = f.rangeRestrict x := LinearMap.congr_fun h₂ (f.rangeRestrict x)
    rw [a]; exact congrArg Subtype.val (LinearMap.congr_fun h₁ (f.rangeRestrict x))
  have cf : ∀ x : κ → ℤ, f (fun j => x j) = fun i => (((L *ᵥ x) i : ℤ) : ℚ) := fun x => by
    funext i; simp [f, Matrix.mulVec, dotProduct]
  obtain ⟨D, hD, r, hr⟩ := cardIdentityEqSingle fun p : κ × κ' => s₁ (s₂ (Pi.single p.2 1)) p.1
  refine ⟨D, hD, fun N x hx => ?_⟩
  choose w hw using hx
  refine ⟨fun j => x j - N * ∑ i, r (j, i) * w i, ?_, fun j => by simp⟩
  have e : f (fun j => x j) = ∑ i, ((N : ℚ) * w i * D) • Pi.single i 1 := by
    rw [cf]; funext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hw i]
    push_cast; ring
  have e' : (fun j => ((x j - N * ∑ i, r (j, i) * w i : ℤ) : ℚ)) = (fun j => (x j : ℚ)) - s₁ (s₂ (f fun j => x j)) := by
    funext j
    rw [e, map_sum, map_sum, Pi.sub_apply, Finset.sum_apply]
    push_cast
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← hr]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  have z := cf fun j => x j - N * ∑ i, r (j, i) * w i
  rw [e', map_sub, hs, sub_self] at z
  funext i
  exact Int.cast_eq_zero.1 (congrFun z i).symm

theorem existsLinearMap {U : Submodule ℚ (matrixSymplecticGroup g ℚ)} {N : ℕ} {u v A B : matrixSymplecticGroup g ℤ} (hvImpl : CoreCondition N (u * v) 1)
    (hB : derivationInProof B ∈ U) (c : CoreCondition N (u * A) (B * u)) :
    ∃ Z : matrixSymplecticGroup g ℤ, ((1 : ℕ) : ℚ) • LinearMap.id (R := ℚ) (derivationInProof (u * A * v)) - (N : ℚ) • derivationInProof Z ∈ U := by
  have b := matrixIffMulAssoc (coreCondition_2 N B) hvImpl
  rw [mul_one, ← mul_assoc] at b
  obtain ⟨Z, hZImpl⟩ := derivationIdentity_32 (coreCondition_3 (matrixIffMulAssoc c (coreCondition_2 N v)) b)
  exact ⟨Z, by rw [Nat.cast_one, one_smul, LinearMap.id_apply, hZImpl]; exact hB⟩
theorem pNeNatDegree_2 {u : ℕ → matrixSymplecticGroup g ℤ} (zModIdentity : ∀ N N', 0 < N' → N ∣ N' → CoreCondition N (u N) (u N')) {N N' : ℕ} (p : 0 < N')
    (d : N ∣ N') {v A C : matrixSymplecticGroup g ℤ} (hvImpl : CoreCondition N' (u N' * v) 1) (c : CoreCondition N (u N' * A * v) C) :
    CoreCondition N (u N * A) (C * u N) := by
  have a := matrixIffMulAssoc (matrixIffMulAssoc (coreCondition_4 (zModIdentity N _ p d)) (coreCondition_2 N A)) (coreCondition d (coreCondition_36 hvImpl))
  rw [mul_one, ← mul_assoc] at a
  exact coreCondition_3 (coreCondition_4 a) (matrixIffMulAssoc c (coreCondition_4 (zModIdentity N _ p d)))
theorem aMemU_4 {U : Submodule ℚ (matrixSymplecticGroup g ℚ)} {A : matrixSymplecticGroup g ℚ}
    (h : ∀ N : ℕ, 0 < N → ∃ Z : matrixSymplecticGroup g ℤ, A - (N : ℚ) • derivationInProof Z ∈ U) : A ∈ U := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U _).1 fun l hl => ?_
  obtain ⟨F, hF, r, hr⟩ := derivationEqSum_4 l
  have k : ∀ N : ℕ, 0 < N → ∃ z : ℤ, (F : ℚ) * l A = N * z := fun N hN => by
    obtain ⟨Z, hZImpl⟩ := h N hN
    have z := (Submodule.mem_dualAnnihilator l).1 hl _ hZImpl
    rw [map_sub, map_smul, smul_eq_mul] at z
    exact ⟨_, by rw [← hr Z]; linear_combination (F : ℚ) * z⟩
  obtain ⟨z, hz⟩ := k 1 one_pos
  obtain ⟨w, hw⟩ := k (z.natAbs + 1) (by omega)
  have : z = ((z.natAbs + 1 : ℕ) : ℤ) * w := Int.cast_injective (α := ℚ) (by
    rw [Int.cast_mul, Int.cast_natCast, ← hw, hz, Nat.cast_one, one_mul])
  have z0 : z = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨w, this⟩ (by simp only [Int.natAbs_natCast]; omega)
  rw [z0, Int.cast_zero, mul_zero] at hz
  exact (mul_eq_zero.1 hz).resolve_left (Nat.cast_ne_zero.2 hF.ne')

def submoduleInProof_669 (τ : Pt g) : Submodule ℚ (matrixSymplecticGroup g ℚ) where
  carrier := {A | ofRealIdentity τ * toR A = toR A * ofRealIdentity τ}
  add_mem' := fun {A B} a b => by
    have : toR (A + B) = toR A + toR B := by ext i j; simp [toR]
    simp only [Set.mem_ofPred_eq] at *
    rw [this, mul_add, add_mul, a, b]
  zero_mem' := by
    have : toR (0 : matrixSymplecticGroup g ℚ) = 0 := by ext i j; simp [toR]
    simp [this]
  smul_mem' := fun c A a => by
    have : toR (c • A) = (c : ℝ) • toR A := by ext i j; simp [toR]
    simp only [Set.mem_ofPred_eq] at *
    rw [this, mul_smul_comm, smul_mul_assoc, a]

theorem mkHu (continuousLinearMapInProof : CoreConditionToRCondition) (c0 : addSubgroupToAffine) (castMulVecLin : MatrixCoreConditionCondition_2) : CardMvPolynomialCondition := by
  rintro g σ τ τ' u mk ⟨-, t, st, ht⟩
  obtain ⟨u', mk', hu'⟩ := (c0 g σ τ τ' u mk).1
  have prodEqZero : ∀ A : matrixSymplecticGroup g ℤ, derivationInProof A ∈ submoduleInProof_669 τ → ∃ B, derivationInProof B ∈ submoduleInProof_669 τ' ∧ ∀ N, 0 < N → CoreCondition N (u N * A * u' N) B := by
    intro A hA
    obtain ⟨φ, l, hφ⟩ := (continuousLinearMapInProof g σ τ τ' u mk).2 _ hA
    obtain ⟨B, rfl, hB⟩ := denEqOne mk.zModIdentity mk.zModIdentity (coreCondition_23 c0 mk) l
    refine ⟨B, hφ, fun N hN => ?_⟩
    have b := matrixIffMulAssoc (coreCondition_2 N B) (hu' N hN).2.1
    rw [mul_one, ← mul_assoc] at b
    exact coreCondition_3 (matrixIffMulAssoc (hB N hN) (coreCondition_2 _ _)) b
  have mapMulApplySymmApplyEq : ∀ {D : ℕ} {A : matrixSymplecticGroup g ℚ} {T : matrixSymplecticGroup g ℤ}, derivationInProof T = (D : ℚ) • A → SubringIsHomogeneousOneData A → SubringIsHomogeneousOneData T := fun {D A T} e h => by
    have : linearMapMulRight g (derivationInProof T) = 0 := by rw [e, map_smul, show linearMapMulRight g A = 0 from h, smul_zero]
    exact derivationIff_3.1 this
  obtain ⟨D, hD, T, eT⟩ := integrableGtMeasure t
  obtain ⟨T', -, gam_2⟩ := prodEqZero T (eT ▸ (submoduleInProof_669 τ).smul_mem _ (ht t st rfl))
  refine ⟨mk.tgt, derivationInProof T', ?_, fun A sAImpl isAdicCompleteIdeal_2 => ?_⟩
  · refine aMemU_4 (U := ⊥) (A := linearMapMulRight g (derivationInProof T')) fun N hN => ?_
    have := derivationMemSubmodule (matrixIff.1 (gam_2 N hN) ▸ matrixIffZMod mk hN (hu' N hN).2.1 (mapMulApplySymmApplyEq eT st))
    rwa [Nat.cast_one, one_smul] at this
  · obtain ⟨E, hE, A₀, eA⟩ := integrableGtMeasure A
    have hMulEqInjective : A₀ * T' = T' * A₀ := injectiveInProof_6 (by rw [mulIdentity_12, mulIdentity_12, eA, mul_smul_comm, smul_mul_assoc, isAdicCompleteIdeal_2])
    obtain ⟨F, hF, h⟩ := isOpenMemTarget castMulVecLin {(linearMapMulRight g, ⊥), (colIdentity (derivationInProof T), ⊥)} (fun K => u' K * A₀ * u K) (by
      rintro _ (rfl | rfl)
      · exact ⟨1, one_pos, fun K hK => derivationMemSubmodule (matrixIffZMod mk' hK (hu' K hK).1 (mapMulApplySymmApplyEq eA sAImpl))⟩
      · refine ⟨1, one_pos, fun K hK => ?_⟩
        have : CoreCondition K (u' K * A₀ * u K * T - T * (u' K * A₀ * u K)) 0 := by
          have e1 := matrixIff.1 (gam_2 K hK)
          have e2 := matrixIff.1 (hu' K hK).1
          have e3Impl := congrArg (fun z => fractionRingAlgebraMap K (u' K) * fractionRingAlgebraMap K z * fractionRingAlgebraMap K (u K)) hMulEqInjective
          rw [matrixIff]
          simp only [map_mul, map_one, map_sub, map_zero] at *
          have e4 : ∀ z, fractionRingAlgebraMap K (u' K) * (fractionRingAlgebraMap K (u K) * z) = z := fun z => by rw [← mul_assoc, e2, one_mul]
          simp only [← e1, mul_assoc, e2, e4, mul_one] at e3Impl
          simp only [mul_assoc, e3Impl, sub_self]
        obtain ⟨Z, hZImpl⟩ := derivationIdentity_32 this
        refine ⟨Z, ?_⟩
        rw [derivationIdentity_5, mulIdentity_12 _ T, mulIdentity_12 T] at hZImpl
        rw [Nat.cast_one, one_smul, colIdentityEqMul, hZImpl, Submodule.mem_bot]
        ext i j; simp [derivationInProof])
    refine aMemU_2 (U := submoduleInProof_669 τ') hE (eA ▸ aMemU_4 fun N hN => ?_)
    obtain ⟨B, hB, cBImpl⟩ := h N hN
    have b1Impl : SubringIsHomogeneousOneData (derivationInProof B) := hB _ (Or.inl rfl)
    have b2Impl : colIdentity (derivationInProof T) (derivationInProof B) = 0 := hB _ (Or.inr rfl)
    rw [colIdentityEqMul, eT, mul_smul_comm, smul_mul_assoc, ← smul_sub] at b2Impl
    obtain ⟨B', hB', cB'⟩ := prodEqZero B (ht _ b1Impl (sub_eq_zero.1
      ((smul_eq_zero.1 b2Impl).resolve_left (Nat.cast_ne_zero.2 hD.ne'))))
    have a := matrixIffMulAssoc (coreCondition_2 N (u N)) (pNeNatDegree_2 mk'.zModIdentity (Nat.mul_pos hF hN) (Dvd.intro_left F rfl)
      (hu' _ (Nat.mul_pos hF hN)).1 cBImpl)
    have b := matrixIffMulAssoc (hu' N hN).2.1 (coreCondition_2 N A₀)
    rw [← mul_assoc, ← mul_assoc] at a
    rw [one_mul] at b
    obtain ⟨Z, hZImpl⟩ := derivationIdentity_32 (coreCondition_3 (coreCondition_4 b) (coreCondition_3 a (cB' N hN)))
    exact ⟨Z, hZImpl ▸ hB'⟩

end colIdentityMemValuationSubring
end SiegelModularVarieties
