import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.ComputableSearch.Count
import P.ShafarevichVarieties.AlternantForms.PrimPartResidueField
set_option autoImplicit false

namespace ProjectiveVarieties.E
open MvPolynomial

attribute [local irreducible] elimInr_3 aevalInProof elimInrMonomial

theorem computableSuccMap_2 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → MatrixCoeffCondition := by
  intro o e
  have isUnitComap : Computable fun σ : ℕ => (σ + 1) * (σ + 1) := ((e.searchInProof _ _).2 Computable.succ Computable.succ).2.1
  have isAdicCompleteIdeal_2 : Computable fun σ : ℕ => (σ + 1) ^ ((σ + 1) * (σ + 1)) := ((e.searchInProof _ _).2 Computable.succ isUnitComap).2.2.1
  refine ⟨fun σ => (σ + 1) ^ ((σ + 1) * (σ + 1)) * (σ + 1) ^ ((σ + 1) * (σ + 1)) + 1, Computable.succ.comp ((e.searchInProof _ _).2 isAdicCompleteIdeal_2 isAdicCompleteIdeal_2).2.1, ?_⟩
  intro σ s N n d a b K _ _ F le _ hF H H1
  have d0 := hF.pos
  have H0 := zero_le_one.trans H1
  have k1Impl : (s + 1) * d ≤ (σ + 1) * (σ + 1) := Nat.mul_le_mul (by omega) (by omega)
  have k2Impl : (d + 1) ^ ((s + 1) * N) ≤ (σ + 1) ^ ((σ + 1) * (σ + 1)) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right σ.succ_pos (Nat.mul_le_mul (by omega) (by omega)))
  have k3 : N ^ ((s + 1) * d) ≤ (σ + 1) ^ ((σ + 1) * (σ + 1)) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right σ.succ_pos k1Impl)
  have k4 : (s + 1) * d ≤ (σ + 1) ^ ((σ + 1) * (σ + 1)) := k1Impl.trans (Nat.lt_pow_self (by omega)).le
  have k5 : Fintype.card (elimInr_3 s N d) ≤ (σ + 1) ^ ((σ + 1) * (σ + 1)) := (Fintype.card_coe _).le.trans ((RankFunCardinalLeRankTheory.card s N d).trans k2Impl)
  beta_reduce
  generalize (σ + 1) ^ ((σ + 1) * (σ + 1)) = A at k2Impl k3 k4 k5
  have c1 : (1 : ℝ) ≤ (A * A + 1 : ℕ) := Nat.one_le_cast.2 (Nat.succ_pos _)
  refine ⟨fun g h1 h2 α => ⟨(o.aevalInProof s N K F).2.2.2.2.2.2.2.2.1 (integralClosure ℤ K).toSubring g (fun α => (h1 α).1) (fun i j => (h2 i j).1) α, fun ι => ?_⟩, fun h => ?_⟩
  · obtain ⟨m1, -, -, -, prodEqMul⟩ := (o.aevalInProof s N K F).2.2.2.2.2.1 ℂ ι
    rw [← coeff_map, m1]
    exact (RankFunCardinalLeRankTheory.intermediateFieldGt (prodEqMul d hF.valueEqZero_17) H0 (fun α => by rw [coeff_map]; exact (h1 α).2 ι) (fun i j => (h2 i j).2 ι) α).trans
      (OfNatIsUnitExistsTheory.up H1 (Nat.cast_le.2 ((Nat.mul_le_mul k2Impl k3).trans (Nat.le_succ _))) (Nat.succ_le_succ (k4.trans (Nat.le_mul_self A))))
  choose u u0 u1 primrecGtUnpair using fun α : elimInr_3 s N d => (h α.1).1
  have t1 := OfNatIsUnitExistsTheory.prodLeCard_10 u1
  refine ⟨∏ α, u α, Finset.prod_pos fun α _ => u0 α, t1.trans ((one_mul _).ge.trans (OfNatIsUnitExistsTheory.up H1 c1 (k5.trans ((Nat.le_mul_self A).trans (Nat.le_succ _))))), fun α => ?_⟩
  rw [coeff_C_mul]
  refine ⟨?_, fun ι => ?_⟩
  · by_cases m : α ∈ elimInr_3 s N d
    · obtain ⟨w, hw⟩ := (Finset.dvd_prod_of_mem u (Finset.mem_univ ⟨α, m⟩)).trans (dvd_pow_self _ (Nat.mul_pos s.succ_pos d0).ne')
      have q := (primrecGtUnpair ⟨α, m⟩).nsmul w
      rwa [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, mul_comm w, ← hw, Nat.cast_pow] at q
    · rw [notMem_support_iff.1 fun z => m (hF.valueEqZero_17 z), mul_zero]
      exact isIntegral_zero
  · rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
    refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) t1 _) ((h α).2 ι) (norm_nonneg _) (by positivity)).trans ?_
    rw [← pow_mul, ← pow_succ]
    exact (one_mul _).ge.trans (OfNatIsUnitExistsTheory.up H1 c1 (Nat.succ_le_succ (Nat.mul_le_mul k5 k4)))

end ProjectiveVarieties.E
