import Mathlib
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.SubgroupZModModelCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialPointFrobenius
open Matrix Polynomial Dt
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff Eqv subringInProof natDegreeBound)

theorem mapPowPowNeZero {R : Set ℂ} {P : ℚ[X]} (h : AevalCondition_10 R P) (T : ℕ) : AevalCondition_10 R (P ^ T) := fun a m =>
  ⟨by rw [map_pow]; exact pow_ne_zero _ (h a m).1, fun b submoduleInProof_8 wLeCen => by
    rw [map_pow, map_pow, map_pow, (h a m).2 b submoduleInProof_8 wLeCen, mul_pow]⟩

theorem commuteAeval {A : Type} [Ring A] [Algebra ℚ A] {a y : A} (h : Commute a y) (P : ℚ[X]) :
    Commute a (aeval y P) := by
  refine Polynomial.induction_on P (fun c => ?_) (fun P Q hP hQ => ?_) (fun k c _ => ?_)
  · rw [aeval_C]; exact (Algebra.commutes c a).symm
  · rw [map_add]; exact hP.add_right hQ
  · rw [map_mul, map_pow, aeval_C, aeval_X]; exact (show Commute a (algebraMap ℚ A c) from (Algebra.commutes c a).symm).mul_right (h.pow_right _)

theorem aevalCast {m : ℕ} {F : Type} [Field F] [Algebra ℚ F] (M : FlipCondition m ℚ) (P : ℚ[X]) :
    (aeval M P).map (Rat.cast : ℚ → F) = aeval (M.map (Rat.cast : ℚ → F)) P := by
  have h : ∀ N : FlipCondition m ℚ, N.map (Rat.cast : ℚ → F) = (Algebra.ofId ℚ F).mapMatrix N := fun N => by
    ext i j; exact (eq_ratCast (algebraMap ℚ F) (N i j)).symm
  rw [h, h, aeval_algHom_apply]

theorem castInProof_29 {m : ℕ} {F : Type} [Field F] [CharZero F] (M : FlipCondition m ℚ) (k : ℕ) :
    (M ^ k).map (Rat.cast : ℚ → F) = (M.map (Rat.cast : ℚ → F)) ^ k := map_pow (Rat.castHom F).mapMatrix M k

theorem aevalEqPow_8 {m : ℕ} {F : Type} [Field F] [Algebra ℚ F] (G : FlipCondition m F) (P : ℚ[X]) (f isAdicCompleteIdeal_2 T : ℕ)
    (hB : aeval (G ^ f) P ^ f = (G ^ f) ^ isAdicCompleteIdeal_2) (hd : IsUnit (aeval (G ^ f) P).det)
    (hT : ∀ ζ : FlipCondition m F, ζ ^ f = 1 → ζ ^ T = 1) : aeval (G ^ f) P ^ T = G ^ (isAdicCompleteIdeal_2 * T) := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).2 hd
  have c1 : Commute (G ^ isAdicCompleteIdeal_2) (u : FlipCondition m F) := by
    rw [hu]; exact (commuteAeval ((Commute.refl G).pow_right f) P).pow_left isAdicCompleteIdeal_2
  have c2 := c1.units_inv_right
  have inv : ∀ k : ℕ, (u : FlipCondition m F) ^ k * (↑u⁻¹ : FlipCondition m F) ^ k = 1 := fun k => by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, mul_inv_cancel, Units.val_one]
  have inv' : ∀ k : ℕ, (↑u⁻¹ : FlipCondition m F) ^ k * (u : FlipCondition m F) ^ k = 1 := fun k => by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one]
  have z := hT (G ^ isAdicCompleteIdeal_2 * ↑u⁻¹) (by rw [c2.mul_pow, ← pow_mul, mul_comm isAdicCompleteIdeal_2 f, pow_mul, ← hB, ← hu, inv])
  rw [c2.mul_pow] at z
  rw [← hu, pow_mul]
  calc (u : FlipCondition m F) ^ T = 1 * (u : FlipCondition m F) ^ T := (one_mul _).symm
    _ = (G ^ isAdicCompleteIdeal_2) ^ T * (↑u⁻¹ : FlipCondition m F) ^ T * (u : FlipCondition m F) ^ T := by rw [z]
    _ = (G ^ isAdicCompleteIdeal_2) ^ T := by rw [mul_assoc, inv', mul_one]

theorem primesGam : SubalgebraCondition_11 := by
  intro subalgebraInProof_271 detPow mulEqIsOfFinOrder D r₀ tendstoGtAtTop
  obtain ⟨isAdicCompleteIdeal_2, hDetPow_3, hA⟩ := detPow D.n
  have hT : ∀ q : Nat.Primes, ∃ c, 0 < c ∧ ∀ (ζ : FlipCondition D.n ℚ_[q.1]) (e : ℕ), 0 < e → ζ ^ e = 1 → ζ ^ c = 1 :=
    fun q => mulEqIsOfFinOrder D.n q.1
  choose gam_2 gam_17 hcTImpl using hT
  let T := ∏ q ∈ Finset.range (r₀ + 1), (if h : q.Prime then gam_2 ⟨q, h⟩ else 1)
  have powerSeries : 0 < T := Finset.prod_pos fun q _ => by
    by_cases h : q.Prime
    · rw [dif_pos h]; exact gam_17 _
    · rw [dif_neg h]; exact one_pos
  have TotalDegreeValuationSubringCondition_2 : ∀ q : Nat.Primes, q.1 ∣ r₀ → gam_2 q ∣ T := fun q hq => by
    have := Finset.dvd_prod_of_mem (fun q => if h : q.Prime then gam_2 ⟨q, h⟩ else 1)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd tendstoGtAtTop hq)))
    rwa [dif_pos q.2] at this
  refine ⟨isAdicCompleteIdeal_2 * T, mul_pos hDetPow_3 powerSeries, fun p _ x 𝔱 δ' g f pairIdentity valuationBound it _ _ hg => ?_⟩
  have e : ∀ a, matrixInProof_4 δ' *ᵥ isAdicCompleteIdeal a = isAdicCompleteIdeal (δ' *ᵥ a) := fun a =>
    funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) δ' a i).symm
  have fx : matrixInProof_4 δ' *ᵥ x = x := by
    have : Submodule.span ℝ (isAdicCompleteIdeal '' (𝔱 : Set (MatrixMvPolynomialCondition D.n ℚ))) ≤ LinearMap.eqLocus (matrixInProof_4 δ').mulVecLin LinearMap.id :=
      Submodule.span_le.2 (by
        rintro _ ⟨a, ha, rfl⟩
        exact LinearMap.mem_eqLocus.2 ((e a).trans (congrArg isAdicCompleteIdeal (it.2.2 a ha))))
    exact LinearMap.mem_eqLocus.1 (this valuationBound.1.2.2)
  obtain ⟨-, sep, -, hP⟩ := subalgebraInProof_271 D x valuationBound.1.1 δ' it.1.1 it.2.1 fx
  have hp : p.Prime := Fact.out
  have ev : ∀ q : {q : Nat.Primes // q.1 ≠ p},
      ((Pi.evalRingHom (fun q : {q : Nat.Primes // q.1 ≠ p} => ℚ_[q.1.1]) q).mapMatrix g) ^ f =
        δ'.map (Rat.cast : ℚ → ℚ_[q.1.1]) := fun q =>
    (map_pow (Pi.evalRingHom (fun q : {q : Nat.Primes // q.1 ≠ p} => ℚ_[q.1.1]) q).mapMatrix g f).symm.trans
      (congrArg (fun m => m.map (· q)) hg)
  obtain ⟨P, hPe, hSubringGtMvPolynomial⟩ := hA δ' f p pairIdentity hp.pos sep it.2.1 fun l _ hl =>
    ⟨_, ev ⟨⟨l, Fact.out⟩, fun h => hl ⟨1, ((mul_one l).trans h).symm⟩⟩⟩
  have d1 : (aeval δ' P).det ≠ 0 := fun h => it.2.1 ((pow_eq_zero_iff hDetPow_3.ne').1
    (by rw [← det_pow, ← hPe, det_pow, h, zero_pow pairIdentity.ne']))
  obtain ⟨iso, fix⟩ := hP (P ^ T) (mapPowPowNeZero hSubringGtMvPolynomial T)
  rw [map_pow] at iso fix
  refine ⟨aeval δ' P ^ T, ⟨iso.2.2, ?_, fun a ha => fix a (it.2.2 a ha)⟩, ?_, fun q hq => ?_⟩
  · rw [det_pow]; exact pow_ne_zero _ d1
  · rw [← pow_mul, mul_comm T f, pow_mul, hPe, ← pow_mul]
  obtain ⟨G, hG, hCoeffMemSubring⟩ : ∃ G : FlipCondition D.n ℚ_[q.1.1], G ^ f = δ'.map (Rat.cast : ℚ → ℚ_[q.1.1]) ∧
      ∀ k, (g ^ k).map (· q) = G ^ k :=
    ⟨_, ev q, fun k => map_pow (Pi.evalRingHom (fun q : {q : Nat.Primes // q.1 ≠ p} => ℚ_[q.1.1]) q).mapMatrix g k⟩
  have hB : (aeval δ' P).map (Rat.cast : ℚ → ℚ_[q.1.1]) = aeval (G ^ f) P := by
    rw [aevalCast, ← hG]
  have hBf : aeval (G ^ f) P ^ f = (G ^ f) ^ isAdicCompleteIdeal_2 := by
    rw [← hB, hG]
    exact (castInProof_29 _ _).symm.trans ((congrArg (fun M => M.map (Rat.cast : ℚ → ℚ_[q.1.1])) hPe).trans (castInProof_29 _ _))
  have hd : IsUnit (aeval (G ^ f) P).det := isUnit_iff_ne_zero.2 fun h => d1 (by
    rw [← hB] at h
    exact (map_eq_zero (Rat.castHom ℚ_[q.1.1])).1 (((Rat.castHom ℚ_[q.1.1]).map_det _).trans h))
  show (aeval δ' P ^ T).map (Rat.cast : ℚ → ℚ_[q.1.1]) = (g ^ (isAdicCompleteIdeal_2 * T)).map (· q)
  rw [hCoeffMemSubring, castInProof_29, hB]
  exact aevalEqPow_8 G P f isAdicCompleteIdeal_2 T hBf hd fun ζ h => by
    obtain ⟨s, hs⟩ := TotalDegreeValuationSubringCondition_2 q.1 hq
    rw [hs, pow_mul, hcTImpl q.1 ζ f pairIdentity h, one_pow]

end PureShimura.SpecialPointFrobenius
