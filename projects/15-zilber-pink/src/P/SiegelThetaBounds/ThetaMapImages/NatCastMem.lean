import Mathlib
import P.SiegelThetaBounds.ThetaMapImages.SubmoduleConditionTorsionPoints
import P.SiegelThetaBounds.ThetaMapImages.MvPolynomialCardCondition

set_option autoImplicit false
namespace PureShimuraBounds.IdealMvPolynomialCondition_6.idealMvPowerSeries
open Polynomial SiegelModularVarieties.IntegralClosureBounds PureShimura.H.NormHomNormHomApplyTheory

def natCastMem : ℕ → ℕ
  | 0 => 1
  | n + 1 => 7 * natCastMem n + 2

theorem polynomialIdentity_170 : ∀ n, MvPolynomialCardCondition_50 n (natCastMem n)
  | 0 => PureShimura.H.NormHomNormHomApplyTheory.algebraMapIdentity
  | n + 1 => PureShimura.H.NormHomNormHomApplyTheory.polynomialIdentity_2 (polynomialIdentity_170 n)

theorem addLePow_241 (n : ℕ) : natCastMem n + 1 ≤ 2 * 7 ^ n := by
  induction n with
  | zero => simp [natCastMem]
  | succ n ih => rw [natCastMem, pow_succ]; omega

theorem mulBoundInProof_505 {n R : ℕ} (hR : 65536 ≤ R) (hn : n ≤ R) : 5 * natCastMem n ≤ SiegelOptimalBounds.E 2 R := by
  have a1 := addLePow_241 n
  have a2 : 7 ^ n ≤ 16 ^ n := Nat.pow_le_pow_left (by norm_num) n
  have a3 : 5 * natCastMem n ≤ 2 ^ (4 * (n + 1)) := by
    rw [pow_mul, show (2 : ℕ) ^ 4 = 16 by norm_num, pow_succ]
    omega
  have a4Impl : 4 * (n + 1) ≤ 2 ^ R := by
    have := SiegelOptimalBounds.idealLeValuationBound (x := R) hR
    nlinarith
  have ackBound_2 : 2 ^ 2 ^ R ≤ SiegelOptimalBounds.E 2 R := by
    refine le_trans ?_ (SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (show 1 ≤ 2 by norm_num) R)
    change 2 ^ 2 ^ R ≤ SiegelOptimalBounds.E (0 + 1) R
    rw [SiegelOptimalBounds.addIdentity_47, SiegelOptimalBounds.rIdentity_4]
    refine le_trans ?_ (SiegelOptimalBounds.monotoneNatOfLeSuccAddBoundLe (show 2 ≤ R by omega) R)
    exact le_of_eq rfl
  exact a3.trans ((Nat.pow_le_pow_right two_pos a4Impl).trans ackBound_2)

theorem subringMembership_13 {n c : ℕ} (h : MvPolynomialCardCondition_50 n c) : ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin n → L) (κ : Type) [Fintype κ]
    (x : κ → L) (Y : ℕ), IsTranscendenceBasis ℚ T → 2 ≤ Y → Fintype.card κ ≤ Y → (∀ i, SiegelModularVarieties.IntegralClosureBounds.HsImpl T (x i) Y (2 ^ Y)) →
    Module.finrank (SiegelModularVarieties.IntegralClosureBounds.submoduleMatrix_5 T) (IntermediateField.adjoin (SiegelModularVarieties.IntegralClosureBounds.submoduleMatrix_5 T) (Set.range x)) ≤ Y → (∀ φ : SiegelModularVarieties.IntegralClosureBounds.subringInProof_12 T →+* ℂ, ∃ i, SiegelModularVarieties.IntegralClosureBounds.val φ (x i) ≠ 0) →
    ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ (5 * c) ∧ ∀ 𝔪 : Ideal (SiegelModularVarieties.IntegralClosureBounds.subringInProof_15 T), 𝔪.IsPrime → (∀ i h, ⟨x i, h⟩ ∈ 𝔪) → (N : SiegelModularVarieties.IntegralClosureBounds.subringInProof_15 T) ∈ 𝔪 :=
  fun L _ _ _ T κ _ x Y hT hY hκ h1 h2 h3 => by
  classical
  haveI : Algebra.IsAlgebraic (SiegelModularVarieties.IntegralClosureBounds.submoduleMatrix_5 T) L := hT.isAlgebraic_field
  let E := IntermediateField.adjoin (SiegelModularVarieties.IntegralClosureBounds.submoduleMatrix_5 T) (Set.range x)
  haveI : FiniteDimensional (SiegelModularVarieties.IntegralClosureBounds.submoduleMatrix_5 T) E := IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
  have algebraMapInl_3 : ∀ i, x i ∈ E := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  let w := fun i => (Fintype.equivFin κ i : ℕ)
  have w1Impl : ∀ i, w i ≤ Y := fun i => (Fintype.equivFin κ i).2.le.trans hκ
  let y := fun a : Fin (Y * Y + 1) => ∑ i, (((a : ℕ) ^ w i : ℕ) : L) * x i
  have y1Impl : ∀ a, SiegelModularVarieties.IntegralClosureBounds.HsImpl T (y a) Y ((2 ^ Y) ^ (2 * Y + 2)) := fun a => (SiegelModularVarieties.IntegralClosureBounds.HsImpl.mprInProof _ fun i _ => ((SiegelModularVarieties.IntegralClosureBounds.HsImpl.natCast _).mul (h1 i)).mono (zero_add _).le
    (mul_le_mul_of_nonneg_right (by simpa using (eNNRealLeMul hY a (w1Impl i) hκ).1) (by positivity))).mono le_rfl (eNNRealLeMul hY a le_rfl hκ).2
  have y2 : ∀ a, asIdealEqP T (y a) ≤ Y := fun a => by
    haveI : Module.Free (SiegelModularVarieties.IntegralClosureBounds.submoduleMatrix_5 T) E := Module.Free.of_divisionRing _ _
    have : y a ∈ E := sum_mem fun i _ => mul_mem (natCast_mem _ _) (algebraMapInl_3 i)
    exact ((congrArg natDegree (IntermediateField.minpoly_eq (⟨y a, this⟩ : E))).ge.trans (minpoly.natDegree_le _)).trans h2
  have hRLeY : ∀ (F : Type) [Field F] (A : Subring L) (φ : A →+* F) (v : κ → L), (∀ i, v i ∈ A) → ∀ a : ℕ,
      SiegelModularVarieties.IntegralClosureBounds.val φ (∑ i, ((a ^ w i : ℕ) : L) * v i) = ∑ i, (a : F) ^ w i * SiegelModularVarieties.IntegralClosureBounds.val φ (v i) := fun F _ A φ v hvImpl a => by
    rw [algebraMapEqSum φ _ fun i _ => mul_mem (natCast_mem _ _) (hvImpl i)]
    exact Finset.sum_congr rfl fun i _ => by rw [algebraMapInProof_2 φ (natCast_mem _ _) (hvImpl i), padicValNatIdentity, Nat.cast_pow]
  choose p p1 p2 p3Impl primrecGtPair using fun a => ForAllDataInProof.submoduleSubgroup _ L T hT (y a) (y1Impl a).1
  have c1 : Y * Y + 1 ≤ Y ^ 5 ∧ (Y * (2 * Y + 2) + 1) * Y ≤ Y ^ 5 := by
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' hY
    ring_nf
    omega
  have c2 : ∀ a, submoduleInProof_10 ((p a).coeff 0) (Y ^ 5) (2 ^ Y ^ 5) := fun a => (primrecGtPair a _ _ (one_le_pow₀ (one_le_pow₀ one_le_two)) (y1Impl a) 0).mono
    ((Nat.mul_le_mul_right Y (y2 a)).trans (Nat.le_of_succ_le c1.1)) (by
      rw [← pow_mul, ← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul_left _ (y2 a)).trans c1.2))
  have c3Impl : ∀ t : Fin n → ℂ, ∃ a, MvPolynomial.aeval t ((p a).coeff 0) ≠ 0 := fun t => by
    obtain ⟨φ, hφ⟩ := (submoduleInProof_66.canonicalHeights_2 _ L T hT ℂ).1 t
    obtain ⟨a, ha⟩ := normLePow (Fin.val_injective.comp (Fintype.equivFin κ).injective) w1Impl
      (Finset.univ.image fun (ι : E →ₐ[SiegelModularVarieties.IntegralClosureBounds.submoduleMatrix_5 T] L) i => SiegelModularVarieties.IntegralClosureBounds.val φ (ι ⟨x i, algebraMapInl_3 i⟩))
      (Finset.card_image_le.trans ((AlgHom.card (SiegelModularVarieties.IntegralClosureBounds.submoduleMatrix_5 T) E L).trans_le h2))
    refine ⟨a, fun e => ?_⟩
    obtain ⟨r, -, r1, r2⟩ := (submoduleInProof_66.canonicalHeights_2 _ L T hT ℂ).2 φ ((p a).map (mvPolynomialInProof_8 T)) 0 ((p1 a).map _)
      (fun k => by rw [coeff_map]; exact aevalMemAdjoin _ (aMembershipSubringMembershipMem T) _) (by
        rw [Finset.sum_range_succ', coeff_map, show SiegelModularVarieties.IntegralClosureBounds.val φ (mvPolynomialInProof_8 T _) = _ from mvPolynomialIdentity_3 φ (aMembershipSubringMembershipMem T) _, funext hφ, e]
        simp)
    obtain ⟨s, -, s1, s2⟩ := cardEqMinpoly_2 (K := SiegelModularVarieties.IntegralClosureBounds.submoduleMatrix_5 T) (y a)
    rw [p3Impl, s1] at r1
    obtain ⟨g, rfl⟩ := s2 r (roots_multiset_prod_X_sub_C s ▸ (mem_roots (monic_multiset_prod_of_monic _ _
      fun _ _ => monic_X_sub_C _).ne_zero).2 r1)
    have g1 := fun b (hb : b ∈ SiegelModularVarieties.IntegralClosureBounds.subringInProof_12 T) => valuationSubringMemComapMem (g : L →+* L) (commutesSubgroupEquivEq g) hb
    obtain ⟨i, hi⟩ := h3 (φ.comp ((g : L →+* L).restrict _ _ g1))
    refine hi (((valInProof _ (h1 i).aMembership).trans (valInProof φ (g1 _ (h1 i).aMembership)).symm).trans
      (congrFun (ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ (g.toAlgHom.comp E.val))) ?_) i))
    simp only [y, map_sum, map_mul, map_natCast] at r2
    exact (hRLeY ℂ _ φ _ (fun i => g1 _ (h1 i).aMembership) a).symm.trans r2
  obtain ⟨N, n1, n2Impl, toNNRealSubmodule⟩ := h _ _ (Y ^ 5) (hY.trans (Nat.le_self_pow (by norm_num) Y)) ((Fintype.card_fin _).trans_le c1.1) c2 c3Impl
  refine ⟨N, n1, pow_mul Y 5 c ▸ n2Impl, fun 𝔪 hIdealDivisibility hx => ?_⟩
  let ψ := (algebraMap _ (FractionRing (SiegelModularVarieties.IntegralClosureBounds.subringInProof_15 T ⧸ 𝔪))).comp (Ideal.Quotient.mk 𝔪)
  have natAddIdentity : ∀ b, ψ b = 0 ↔ b ∈ 𝔪 := fun b => (map_eq_zero_iff _ (IsFractionRing.injective (SiegelModularVarieties.IntegralClosureBounds.subringInProof_15 T ⧸ 𝔪) _)).trans
    Ideal.Quotient.eq_zero_iff_mem
  refine (natAddIdentity _).1 ((map_natCast ψ N).trans (toNNRealSubmodule _ (fun i => SiegelModularVarieties.IntegralClosureBounds.val ψ (T i)) fun a => ?_))
  have e1 : (p a).eval₂ (mvPolynomialInProof_8 T) (y a) = 0 := by rw [← eval_map, p3Impl, eval_map_algebraMap, minpoly.aeval]
  have e2 : ∀ k, mvPolynomialInProof_8 T ((p a).coeff k) ∈ SiegelModularVarieties.IntegralClosureBounds.subringInProof_15 T := fun k => aevalMemAdjoin _ (subringMembership_6 T) _
  have e3Impl : SiegelModularVarieties.IntegralClosureBounds.val ψ (y a) = 0 := (hRLeY _ _ ψ x (fun i => (h1 i).1) a).trans (Finset.sum_eq_zero fun i _ => by
    rw [valInProof ψ (h1 i).1, (natAddIdentity _).2 (hx i _), mul_zero])
  have e4 := congrArg (SiegelModularVarieties.IntegralClosureBounds.val ψ) e1
  rw [eval₂_eq_sum_range, algebraMapEqSum ψ _ fun k _ => mul_mem (e2 k) (pow_mem (y1Impl a).1 k), Finset.sum_range_succ'] at e4
  simp only [algebraMapInProof_2 ψ (e2 _) (pow_mem (y1Impl a).1 _), valuationEqUnder ψ (y1Impl a).1, e3Impl] at e4
  rw [← mvPolynomialIdentity_3 ψ (subringMembership_6 T)]
  simpa using e4

theorem subringMembershipPolynomial : ValuationSubringVolumeCondition := fun n R hR hn L _ _ _ T κ _ x Y hT hY hκ h1 h2 h3 => by
  obtain ⟨N, n1, n2Impl, toNNRealSubmodule⟩ := subringMembership_13 (polynomialIdentity_170 n) L T κ x Y hT hY hκ h1 h2 h3
  exact ⟨N, n1, n2Impl.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by omega) (mulBoundInProof_505 hR hn))), toNNRealSubmodule⟩

end PureShimuraBounds.IdealMvPolynomialCondition_6.idealMvPowerSeries
