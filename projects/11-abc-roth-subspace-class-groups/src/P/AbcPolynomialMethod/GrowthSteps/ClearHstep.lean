import P.AbcPolynomialMethod.GrowthSteps.Coeff

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberFieldAbc.WittTaylorExpansion
  NumberFieldAbc.WittTaylorExpansion.ModelIdealCondition_3 NumberFieldAbc.WittTaylorExpansion.FiltrationWeightTheory
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)
open TruncClassesTheory

private theorem uniformBoundsLeCard {a : ℕ} {G G' : ℕ → ℕ} (h : MatrixTranslateIsSymmPhaseCases a G G') {g n t N : ℕ} (hN : N ≤ G g) :
    n * N * t ≤ G' (g + n + t) := by
  obtain ⟨⟨hmono, hcastInProof⟩, hitImpl⟩ := h
  have hsq : ∀ y, y * y ≤ G y := fun y => by
    have h1 : y * y ≤ (a + y + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h2 : (a + y + 2) ^ 2 ≤ (a + y + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num : 2 ≤ 10 ^ 2)
          (Nat.pow_le_pow_left (by omega) 2))
    exact h1.trans (h2.trans (hcastInProof y))
  have hidImpl : id ≤ G := fun y => (Nat.le_mul_self y).trans (hsq y)
  have h1 : n * t ≤ G (g + n + t) :=
    (Nat.mul_le_mul (by omega : n ≤ g + n + t) (by omega : t ≤ g + n + t)).trans (hsq _)
  have h2 : N ≤ G (g + n + t) := hN.trans (hmono (by omega))
  have h4 : G (G (g + n + t)) ≤ G^[9] (g + n + t) := by
    rw [show G^[9] (g + n + t) = G^[7] (G^[2] (g + n + t)) by rw [← Function.iterate_add_apply]]
    exact Function.id_le_iterate_of_id_le hidImpl 7 (G^[2] (g + n + t))
  calc n * N * t = (n * t) * N := by ring
    _ ≤ G (g + n + t) * G (g + n + t) := Nat.mul_le_mul h1 h2
    _ ≤ G (G (g + n + t)) := hsq _
    _ ≤ G^[9] (g + n + t) := h4
    _ ≤ G' (g + n + t) := hitImpl _

section Shift
variable {p : ℕ} [Fact p.Prime] {s n t : ℕ} {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S]

private theorem wittVectorEqAeval (T : Pt p (Fin s) S) (N : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Fin s => n) :
    ev (PrimeFieldClosure p) _
        ((fun i => WittTaylorExpansion.ModelIdealCondition_3.wittVectorIdealCarrier p S s n t (T i)) + WittTaylorExpansion.ModelIdealCondition_3.idealCarrier p S
            s n t) N =
      Ideal.Quotient.mk _ (ev (PrimeFieldClosure p) _ (Pt.map C T + aevalIdentity p _ S) N) := by
  have e : (fun i => WittTaylorExpansion.ModelIdealCondition_3.wittVectorIdealCarrier p S s n t (T i)) + WittTaylorExpansion.ModelIdealCondition_3.idealCarrier p
      S s n t =
      Pt.map (Ideal.Quotient.mkₐ (PrimeFieldClosure p) (WittTaylorExpansion.ModelIdealCondition_3.idealInProof_13 p S s n t) :
        (idealMvPowerSeries S fun _ : Fin s => n) →+* WittTaylorExpansion.ModelIdealCondition_3.IdealCarrier p S s n t)
            (Pt.map C T + aevalIdentity p _ S) := by
    rw [Pt.addIdentity_41]
    congr 1
  rw [e, ← subfieldIdentity, Ideal.Quotient.mkₐ_eq_mk]

private theorem subfieldIdentity_17 (T : Pt p (Fin s) S) (N : idealMvPowerSeries (PrimeFieldClosure p) fun _ : Fin s => n)
    (J : ProjectiveVarietiesCondition fun _ : Fin s => n) :
    (ev (PrimeFieldClosure p) _ (Pt.map C T + aevalIdentity p _ S) N).coeff J = ev (PrimeFieldClosure p) _ T (D p _ J N) := by
  classical
  rw [aevalIdentity_10 (Pt.map C T) (aevalIdentity p _ S) N (s := insert J (isRelPrimeBind p _ (PrimeFieldClosure p) N).support)
    (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
  · rw [WittTaylorExpansion.ModelIdealCondition_3.depEqMvPolynomial, map_monomial, map_one, WittTaylorExpansion.ModelIdealCondition_3.depIdentity_5,
      coeff_C_mul, coeff_monomial]
    simp
  · intro I _ hI
    rw [WittTaylorExpansion.ModelIdealCondition_3.depEqMvPolynomial, map_monomial, map_one, WittTaylorExpansion.ModelIdealCondition_3.depIdentity_5,
        coeff_C_mul, coeff_monomial]
    simp [hI]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h
end Shift

theorem clearHstep : WittVectorCondition_4 := by
  intro clear a G G' hstepImpl wittVector_9 γ Φ _ _ s 𝓜 I n t g hvalid hn
  obtain ⟨elimPos, hcomp, hbdImpl⟩ := hvalid
  obtain ⟨N, hMulBound_25, hN⟩ := wittVector_9 γ Φ Unit s 𝓜 I g elimPos hcomp hbdImpl
  refine ⟨n * N * t, uniformBoundsLeCard hstepImpl hMulBound_25, fun p _ c hc => ?_⟩
  obtain ⟨ρ, hρ, hdefImpl⟩ := hN p (PrimeFieldClosure p) n (t + 1) c hn hc
  have hLamBound_4 : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ submoduleDep p _ (PrimeFieldClosure p) 1 ((N : ℝ) * asIdealEqP p 1 J) :=
    fun f j hj J => (hρ f j hj).2 J
  have hSubfieldWittVector_2 : ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] (T : Pt p (Fin s) S)
      (Θ : WittVector p S)
      (v : Pt p Φ S), IsPointWittVectorCondition 𝓜 p c T Θ v → ∃ (carrierInProof : WittVector p (WittTaylorExpansion.ModelIdealCondition_3.IdealCarrier p S
          s n t))
        (v' : Pt p Φ (WittTaylorExpansion.ModelIdealCondition_3.IdealCarrier p S s n t)),
        IsPointWittVectorCondition 𝓜 p c
            ((fun i => WittTaylorExpansion.ModelIdealCondition_3.wittVectorIdealCarrier p S s n t (T i)) + WittTaylorExpansion.ModelIdealCondition_3.idealCarrier
                p S s n t) carrierInProof v' ∧
        ∀ g, SharpInequalityReduction.CoeffCondition_7 n (v' g) (WittTaylorExpansion.ModelIdealCondition_3.wittVectorIdealCarrier p S s n t (v g) *
          WittTaylorExpansion.ModelIdealCondition_3.wittVectorEval_2 ρ
              (fun g => WittTaylorExpansion.ModelIdealCondition_3.wittVectorIdealCarrier p S s n t (v g))
                  (WittTaylorExpansion.ModelIdealCondition_3.idealCarrier p S s n t) g) := by
    intro S _ _ T Θ v hptImpl
    have hc' : ∀ g, WittTaylorExpansion.ModelIdealCondition_3.wittVectorIdealCarrier p S s n t (WittVector.map (algebraMap (PrimeFieldClosure p) S) (c
        g)) =
        WittVector.map (algebraMap (PrimeFieldClosure p) (WittTaylorExpansion.ModelIdealCondition_3.IdealCarrier p S s n t)) (c g) :=
            fun g => by
      ext j
      simp only [WittTaylorExpansion.ModelIdealCondition_3.wittVectorIdealCarrier, WittVector.map_coeff]
      exact (IsScalarTower.algebraMap_apply (PrimeFieldClosure p) S (WittTaylorExpansion.ModelIdealCondition_3.IdealCarrier p S s n t)
          _).symm
    have hWiIdentity := WittTaylorExpansion.ModelIdealCondition_3.isPointGt 𝓜 (WittTaylorExpansion.ModelIdealCondition_3.wittVectorIdealCarrier p S s n t) hptImpl
    simp only [hc'] at hWiIdentity
    have hValuationEqValuationUnit : ∀ J' : ProjectiveVarietiesCondition fun _ : Fin s => n, ((t + 1 : ℕ) : ℝ) ≤ asIdealEqP p 1 J' →
        ev (PrimeFieldClosure p) _ (WittTaylorExpansion.ModelIdealCondition_3.idealCarrier p S s n t) (monomial J' 1) = 0 :=
            fun J' hJ' => by
      rw [WittTaylorExpansion.ModelIdealCondition_3.idealCarrierEqIdeal, map_monomial, map_one]
      exact Ideal.Quotient.eq_zero_iff_mem.2
          (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
    exact hdefImpl (WittTaylorExpansion.ModelIdealCondition_3.IdealCarrier p S s n t)
        (fun i => WittTaylorExpansion.ModelIdealCondition_3.wittVectorIdealCarrier p S s n t (T i))
      (WittTaylorExpansion.ModelIdealCondition_3.idealCarrier p S s n t) (WittTaylorExpansion.ModelIdealCondition_3.wittVectorIdealCarrier p S s n t Θ)
          (fun f => WittTaylorExpansion.ModelIdealCondition_3.wittVectorIdealCarrier p S s n t (v f)) hWiIdentity hValuationEqValuationUnit
  refine ⟨fun J P => coeffImpl p s n ρ J P, fun J hJImpl => ⟨fun k P hP => ?_, ?_, ?_⟩⟩
  · have h := coeffMemMvPolynomial hn hLamBound_4 J hJImpl hP
    refine depIffSupport.2 fun b hb => ((depIffSupport.1 h) b hb).trans ?_
    have hle : N * t ≤ n * N * t := by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hn
    push_cast
    have hle' : ((N * t : ℕ) : ℝ) ≤ ((n * N * t : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hle'
    linarith
  · intro η ψ ζ _ _ 𝒞 b E k P hP f
    obtain ⟨R, hR, hSubalgebraEndMembership⟩ := hP f
    have hY := subfieldCarrierMembership (s := s) hn hLamBound_4 𝒞 𝓜.inv b E f hR
    have hH : ∀ a, ((subfieldCarrier_6 p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a ∈
        submoduleDep p _ (PrimeFieldClosure p) 1 ((N * t : ℕ) : ℝ) ∧ ((k : ℤ) * (p : ℤ) ^ (n - 1) <
                WittTaylorExpansion.FiltrationWeightTheory.depInProof_2 p a →
          ((subfieldCarrier_6 p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a = 0) :=
      fun a => ⟨depIffSupport.2 fun b hb => ((depIffSupport.1 (hY J a).1) b hb).trans (by
        push_cast
        exact mul_le_mul_of_nonneg_left hJImpl (Nat.cast_nonneg N)), (hY J a).2⟩
    obtain ⟨R', hUnivIdentity_3, hClear_2⟩ := wittVectorEqCoeff_16 clear hn 𝒞 𝓜.inv f (N * t) k _ hH
    refine ⟨R', by rwa [← Nat.mul_assoc] at hUnivIdentity_3, ?_⟩
    intro S _ _ T Θ v u hptImpl
    obtain ⟨carrierInProof, v', hpt', hv'⟩ := hSubfieldWittVector_2 S T Θ v hptImpl
    have hform := hSubalgebraEndMembership (WittTaylorExpansion.ModelIdealCondition_3.IdealCarrier p S s n t) _ carrierInProof v'
      (fun j => Units.map (WittTaylorExpansion.ModelIdealCondition_3.wittVectorIdealCarrier p S s n t :
          WittVector p S →* WittVector p (WittTaylorExpansion.ModelIdealCondition_3.IdealCarrier p S s n t)) (u j)) hpt'
    rw [subfieldIdentity_5 v hv', mvPolynomialEqAlgebraMap_9 hn 𝒞 𝓜.inv b E v u hv' f R, idealIdentity_27,
      idealIdentity_27, ← WittTaylorExpansion.ModelIdealCondition_3.idealEqAlgebraMap, ← map_mul] at hform
    have hcoeff := WittTaylorExpansion.ModelIdealCondition_3.coeffIdentity_18 hform hJImpl
    rw [coeff_map, coeff_C_mul, coeff_map, RingHom.coe_coe, RingHom.coe_coe,
        subfieldIdentity_6] at hcoeff
    have hh := (elimPos (WittVector p S) _ T Θ v (WittTaylorExpansion.ModelIdealCondition_3.wittVectorGt _ hc) hptImpl.1 hptImpl.2.1
        hptImpl.2.2).2.1 f.2
    have hinv : (v f.2).coeff 0 * (v (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hh, WittVector.one_coeff_zero]
    have hpowImpl : (v f.2 ^ (n * N * t)).coeff 0 = (v f.2).coeff 0 ^ (n * N * t) := by
      simp only [← WittVector.constantCoeff_apply, map_pow]
    have hab : ((v f.2).coeff 0 ^ (n * N * t)) ^ p ^ (n - 1) *
        ((v (𝓜.inv f.2)).coeff 0 ^ p ^ (n - 1)) ^ (n * (N * t)) = 1 := by
      rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow,
          hinv, one_pow]
    change ev (PrimeFieldClosure p) _ v (subfieldInProof_52 p Φ n _) = _
    rw [hcoeff, mvPolynomialIteratedPreimage, hClear_2 S v u, mvPolynomialIdentity_86, WittVector.mul_coeff_zero, hpowImpl]
    linear_combination (-((𝒞.mvPolynomialInProof_81 b E v u f).coeff 0 ^ p ^ (n - 1) *
      subfieldInProof_64 n v (𝒞.elimEvalIdentity 𝓜.inv v u f)
          ((subfieldCarrier_6 p s n 𝒞 𝓜.inv b E ρ f R).coeff J))) * hab
  · intro submoduleInProof_35 P P' hprodImpl S _ _ T Θ v hptImpl
    obtain ⟨carrierInProof, v', hpt', hv'⟩ := hSubfieldWittVector_2 S T Θ v hptImpl
    have h := hprodImpl _ _ carrierInProof v' hpt'
    rw [subfieldIdentity_5 v hv', subfieldIdentity_5 v hv', ← map_mul, wittVectorEqAeval, idealIdentity_27] at h
    have hcoeff := WittTaylorExpansion.ModelIdealCondition_3.coeffIdentity_18 h hJImpl
    rw [subfieldIdentity_17, coeff_map, coeff_mul, map_sum] at hcoeff
    rw [hcoeff]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, RingHom.coe_coe, subfieldIdentity_6, subfieldIdentity_6]
    rfl

end ExplicitBounds.NumberFieldAbc.GrowthSteps
