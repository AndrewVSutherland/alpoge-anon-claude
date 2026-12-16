import P.SiegelModularVarieties.TangentSpaceHeights.ValuationBoundEvalIff
import P.MumfordTateHeights.EffectiveLieBounds.ExtNatAdd

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.hPowIdentity_8
open Matrix SiegelModularVarieties SiegelModularVarieties.hPowIdentity_8
open OptimalSubvarieties.ThetaValueBounds (valuationLePow)
variable {g r : ℕ}

def fromBlocksIdentity {R : Type} (P : Matrix (idealMvPowerSeries_2 g × Fin r) (idealMvPowerSeries_2 g × Fin r) R) (j k : Fin r) : matrixSymplecticGroup g R := of fun i i' => P (i, j) (i', k)
lemma mulIdentity_1135 {R : Type} [CommRing R] (A : matrixSymplecticGroup g R) (P : Matrix (idealMvPowerSeries_2 g × Fin r) (idealMvPowerSeries_2 g × Fin r) R) (p q : idealMvPowerSeries_2 g × Fin r) :
    (valuationLePow (Fin r) A * P) p q = (A * fromBlocksIdentity P p.2 q.2) p.1 q.1 := by
  simp only [mul_apply, Fintype.sum_prod_type, valuationLePow, blockDiagonal_apply, fromBlocksIdentity, of_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
lemma mulIdentity_1479 {R : Type} [CommRing R] (A : matrixSymplecticGroup g R) (P : Matrix (idealMvPowerSeries_2 g × Fin r) (idealMvPowerSeries_2 g × Fin r) R) (p q : idealMvPowerSeries_2 g × Fin r) :
    (P * valuationLePow (Fin r) A) p q = (fromBlocksIdentity P p.2 q.2 * A) p.1 q.1 := by
  simp only [mul_apply, Fintype.sum_prod_type, valuationLePow, blockDiagonal_apply, fromBlocksIdentity, of_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
lemma aEqB_154 {κ : Type} [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ ℤ} (h : ∀ N : ℕ, 0 < N →
    (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B) : A = B := by
  ext i j
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub (A i j) (B i j) ((B i j - A i j).natAbs + 1)).1
    (congrFun (congrFun (h ((B i j - A i j).natAbs + 1) (Nat.succ_pos _)) i) j)
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs this (by rw [Int.natAbs_natCast]; omega)
  omega

theorem elimCard_6 (overSpec : CoreConditionToRCondition) : EffectiveLieBounds.MatrixCondition_42 := by
  intro g r σ τ τ' u D P mk ⟨D0Impl, p1, p2, p3Impl⟩
  obtain ⟨⟨u', -, hu⟩, hφ⟩ := overSpec g σ τ τ' u mk
  have inv : ∀ N : ℕ, 0 < N → (Int.castRingHom (ZMod N)).mapMatrix (u N) *
      (Int.castRingHom (ZMod N)).mapMatrix (u' N) = 1 := fun N inlInr_2 =>
    mul_eq_one_comm.1 (by rw [← map_mul, coreConditionIffCastRingHom.1 (hu N inlInr_2), map_one])
  have : ∀ j k, ∃ B : matrixSymplecticGroup g ℤ, ofRealIdentity τ' * toR (derivationInProof B) = toR (derivationInProof B) * ofRealIdentity τ' ∧
      ∀ N : ℕ, 0 < N → CoreCondition N (u N * fromBlocksIdentity P j k) (B * u N) := fun j k => by
    obtain ⟨φ', ⟨e, A, B, e0, hA, hB, hc⟩, cm⟩ := hφ (derivationInProof (fromBlocksIdentity P j k)) (by
      ext i i'
      have := congrFun (congrFun p3Impl (i, j)) (i', k)
      rw [mulIdentity_1135, mulIdentity_1479] at this
      exact this)
    have eQImpl : (e : ℚ) ≠ 0 := by exact_mod_cast e0.ne'
    obtain rfl : A = (e : ℤ) • fromBlocksIdentity P j k := Matrix.map_injective (Int.cast_injective (α := ℚ))
      (hA.trans (mapApplyMatrixEq (e : ℤ) _).symm)
    obtain ⟨C, rfl⟩ := (matrixIff (N := e) (A := B) (B := 0)).1 (by
      have z : CoreCondition e ((e : ℤ) • fromBlocksIdentity P j k) 0 := matrixIff.2 ⟨_, (zero_add _).symm⟩
      rw [coreConditionIffCastRingHom, ← mul_one ((Int.castRingHom (ZMod e)).mapMatrix B), ← inv e e0, ← mul_assoc, ← map_mul,
        ← coreConditionIffCastRingHom.1 (hc e e0), map_mul, coreConditionIffCastRingHom.1 z, map_zero, mul_zero, zero_mul])
    rw [zero_add] at hB hc
    rw [mapApplyMatrixEq, Int.cast_natCast] at hB
    refine ⟨C, by rwa [smul_right_injective _ eQImpl hB], fun N inlInr_2 => ?_⟩
    have h1 : CoreCondition N (u (e * N) * fromBlocksIdentity P j k) (C * u (e * N)) := fun a b => by
      have := hc (e * N) (Nat.mul_pos e0 inlInr_2) a b
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul] at this
      exact Int.dvd_of_mul_dvd_mul_left (by omega) this
    rw [coreConditionIffCastRingHom, map_mul, map_mul] at h1 ⊢
    rwa [coreConditionIffCastRingHom.1 (mk.zModIdentity N _ (Nat.mul_pos e0 inlInr_2) (Dvd.intro_left e rfl))]
  choose B b1Impl b2Impl using this
  obtain ⟨P', hP⟩ : ∃ P' : Matrix (idealMvPowerSeries_2 g × Fin r) (idealMvPowerSeries_2 g × Fin r) ℤ, ∀ j k, fromBlocksIdentity P' j k = B j k :=
    ⟨of fun p q => B p.2 q.2 p.1 q.1, fun _ _ => rfl⟩
  have natDegreeBound : ∀ N : ℕ, 0 < N → GaloisOrbitLemmas.Dv N (valuationLePow (Fin r) (u N) * P - P' * valuationLePow (Fin r) (u N)) := fun N inlInr_2 p q => by
    rw [Matrix.sub_apply, mulIdentity_1135, mulIdentity_1479, hP]; exact b2Impl _ _ N inlInr_2 _ _
  have boundedDegreeRename_2 : ∀ (N : ℕ) (A : matrixSymplecticGroup g ℤ), (Int.castRingHom (ZMod N)).mapMatrix (valuationLePow (Fin r) A) =
      valuationLePow (Fin r) ((Int.castRingHom (ZMod N)).mapMatrix A) := fun N A => blockDiagonal_map _ _ (map_zero _)
  have key : ∀ N : ℕ, 0 < N → ∃ (U : Matrix (idealMvPowerSeries_2 g × Fin r) (idealMvPowerSeries_2 g × Fin r) (ZMod N)) (k : ℤ), IsUnit U ∧
      U * (Int.castRingHom (ZMod N)).mapMatrix P = (Int.castRingHom (ZMod N)).mapMatrix P' * U ∧
      Uᵀ * (Int.castRingHom (ZMod N)).mapMatrix (valuationLePow (Fin r) (J (Fin g) ℤ)) * U =
        k • (Int.castRingHom (ZMod N)).mapMatrix (valuationLePow (Fin r) (J (Fin g) ℤ)) := fun N inlInr_2 => by
    obtain ⟨k, -, hk⟩ := mk.mul N inlInr_2
    refine ⟨(Int.castRingHom (ZMod N)).mapMatrix (valuationLePow (Fin r) (u N)), k,
      IsUnit.of_mul_eq_one (valuationLePow (Fin r) ((Int.castRingHom (ZMod N)).mapMatrix (u' N))) ?_, ?_, ?_⟩
    · rw [boundedDegreeRename_2, valuationLePow, valuationLePow, ← blockDiagonal_mul]
      simp only [inv N inlInr_2]; exact blockDiagonal_one
    · rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
      ext p q; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (natDegreeBound N inlInr_2 p q)
    · rw [coreConditionIffCastRingHom, map_mul, map_mul, map_zsmul] at hk
      rw [boundedDegreeRename_2, boundedDegreeRename_2, valuationLePow, valuationLePow, blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_smul]
      exact congrArg _ (funext fun _ => hk)
  refine ⟨P', ⟨D0Impl, aEqB_154 fun N inlInr_2 => ?_, aEqB_154 fun N inlInr_2 => ?_, ?_⟩, natDegreeBound⟩
  · obtain ⟨U, k, h1, h2, -⟩ := key N inlInr_2
    refine h1.mul_right_cancel ?_
    rw [map_mul, map_zsmul, smul_mul_assoc, mul_assoc, ← h2, ← mul_assoc, ← h2, mul_assoc, ← map_mul, p1, map_zsmul,
      mul_smul_comm]
  · obtain ⟨U, k, h1, h2, h3⟩ := key N inlInr_2
    have t : ∀ X : Matrix (idealMvPowerSeries_2 g × Fin r) (idealMvPowerSeries_2 g × Fin r) ℤ, (Int.castRingHom (ZMod N)).mapMatrix Xᵀ =
      ((Int.castRingHom (ZMod N)).mapMatrix X)ᵀ := fun _ => rfl
    have q := congrArg (Int.castRingHom (ZMod N)).mapMatrix p2
    rw [map_mul, map_mul, t] at q ⊢
    refine h1.mul_right_cancel (((isUnit_transpose _).2 h1).mul_left_cancel ?_)
    generalize (Int.castRingHom (ZMod N)).mapMatrix P = X at h2 q
    generalize (Int.castRingHom (ZMod N)).mapMatrix P' = X' at h2
    generalize (Int.castRingHom (ZMod N)).mapMatrix (valuationLePow (Fin r) (J (Fin g) ℤ)) = W at h3 q
    calc Uᵀ * (X'ᵀ * W * U) = (X' * U)ᵀ * W * U := by simp only [transpose_mul, mul_assoc]
      _ = Xᵀ * (Uᵀ * W * U) := by rw [← h2]; simp only [transpose_mul, mul_assoc]
      _ = Uᵀ * W * U * X := by rw [h3, mul_smul_comm, smul_mul_assoc, q]
      _ = Uᵀ * (W * X' * U) := by rw [mul_assoc, h2]; simp only [mul_assoc]
  · change _ * _ = _ * _
    ext p q
    have := congrFun (congrFun (b1Impl p.2 q.2) p.1) q.1
    rw [← hP] at this
    rw [mulIdentity_1135, mulIdentity_1479]; exact this

theorem elimCard_8 : EffectiveLieBounds.ExtMatrixConditionCondition_5 := fun E => elimCard_6 E.fr.frameInProof_31

end OptimalSubvarieties.hPowIdentity_8
