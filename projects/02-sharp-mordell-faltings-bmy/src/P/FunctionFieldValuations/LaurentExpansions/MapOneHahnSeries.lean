import P.FunctionFieldValuations.LaurentExpansions.ProdGt

noncomputable section
namespace Arithmetic.FunctionFieldValuations.LaurentExpansions
open AlgebraicFunctionFields.V Module WithZero SupportMulSubsetFinrankAddFinrankTheory
open scoped Classical LaurentSeries

namespace SingleNonnegNsmulNonnegTheory
variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [submoduleInProof_4 K L] {W : ValuationSubring K}
  {f : L} {m : ℕ} {Q : Fin m → valuationSubringInProof K L}

theorem valuationBound_53 (h : ValuationSubringData_12) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : ValuationSubringTranscendentalPair W f Q) (ht : ν.ContinuousOnClosedBallCondition) (i : Fin m)
    {J : L →ₐ[K] K⸨X⸩} (hJImpl : InfinitePlaceFinitePlaceCondition (Q i) (comapSubmodule_5 (Q i) f) J) {d : Derivation K L L} {C : Dv K L} (hd : d ≠ 0)
    (hC : ValuationSubringValuationIdentity d C) {n : ℕ} (hn : 2 * genusImpl K L ≤ n + 1) {φ : L} (hφ : φ ∈ pImpl C) (h0 : φ ≠ 0) : ∃ j : Fin n, ∀ l,
      W.valuation ((J (φ / d f)).coeff l) ≤ W.valuation ((J (φ / d f)).coeff j) := by
  obtain ⟨-, -, p3Impl, primrecGtPair, -⟩ := h.valuationSubringInProof_24 K L W hW f m Q ν ht i
  have pairIdentity := evalNeZero_4 hd ν.tr
  obtain ⟨a, ha⟩ := ((h.basic K L W hW).2.2.1 (ν.logLeLogHeight i).1).2.1 (φ / d f)
  have a0 : a ≠ 0 := by rintro rfl; simp [h0, pairIdentity] at ha
  obtain ⟨z, hz⟩ : ∃ z, φ / d f = a • z := ⟨a⁻¹ • (φ / d f), by rw [smul_inv_smul₀ a0]⟩
  have z1Impl : (ν.logLeLogHeight i).1.V.valuation z = 1 := by
    rwa [hz, Algebra.smul_def, map_mul, mul_eq_left₀ (by simpa using a0)] at ha
  have fderivEqZero_2 : z ∈ pImpl (C + natDegreeBound K (d f)) := by
    rw [← Submodule.smul_mem_iff _ a0, ← hz, div_eq_mul_inv]
    refine mulMemAdd_2 hφ ((addIff_4 (inv_ne_zero pairIdentity)).2 ?_)
    rw [← mulEqEval (inv_ne_zero pairIdentity) pairIdentity, inv_mul_cancel₀ pairIdentity, rangeIff_8.2 ⟨1, map_one _⟩]
  have D0Impl : ∀ P, AnalyticAtBallCondition ν i P → (C + natDegreeBound K (d f)) P = 0 := fun P hP => by
    have := (isSeparableMapDivNe hd P (primrecGtPair P hP).1).2
    rw [map_sub, d.map_algebraMap, sub_zero] at this
    rw [Finsupp.add_apply, hC P, valuationIdentityIdentity_3, valuationSubringInProof.valuationIdentity, valuationSubringInProof.valuationIdentity, this, neg_add_cancel]
  have c := h.countInProof_15 K L W hW f m Q ν ht i _ z fderivEqZero_2 z1Impl D0Impl
  rw [map_add, pderivLeTotalDegree, (hC.canonInProof hd).asIdealEqP.1] at c
  have r : ∀ P, AnalyticAtBallCondition ν i P → P.1 z ≤ exp 0 := fun P hP => D0Impl P hP ▸ withZeroIff.1 fderivEqZero_2 P
  obtain ⟨c1, c2⟩ := h.valuationSubringInProof_52 K L W hW f m Q ν ht i J hJImpl z
    ((p3Impl z).2 ⟨((ν.logLeLogHeight i).1.V.valuation_le_one_iff z).1 z1Impl.le, r⟩)
  have : ¬ ∀ l < (n : ℤ), W.valuation ((J z).coeff l) < 1 := by
    rw [c2, valuationSubringInProof.subtypeIdentity _ ((ν.logLeLogHeight i).1.polynomialIdentityIffValuation_2.2 z1Impl), exp_le_exp]
    omega
  push Not at this
  obtain ⟨j, j1Impl, j2Impl⟩ := this
  have j0Impl : 0 ≤ j := by
    by_contra t
    rw [(((h.valuationSubringInProof_20 K L _ _).2 J hJImpl z).1 0).1 (r _ (ν.centre i).symm) j (by omega)] at j2Impl
    simp at j2Impl
  refine ⟨⟨j.toNat, by omega⟩, fun l => ?_⟩
  rw [hz, coeffIdentity_79, coeffIdentity_79, map_mul, map_mul, Int.toNat_of_nonneg j0Impl]
  exact mul_le_mul_right (((W.valuation_le_one_iff _).2 (c1 l)).trans j2Impl) _

end SingleNonnegNsmulNonnegTheory

theorem mapOneHahnSeries (h : ValuationSubringData_12) : LaurentExpansions.ValuationSubringSubfieldDerivation := by
  intro K L _ _ _ _ _ _ W hW f m Q ν ht i J hJImpl k hk
  rcases k with _ | n
  · refine ⟨1, withZeroIff.2 fun P => by simp, by simp, fun l _ => ?_⟩
    rw [map_one, HahnSeries.coeff_one]
    split_ifs
    exacts [W.one_mem, W.zero_mem]
  obtain ⟨t, t1, t2⟩ := existsMonicEvalEval (k := K) (F := L)
  obtain ⟨d, d1⟩ := existsDerivation_3 t1
  have hd : d ≠ 0 := by rintro rfl; simp at d1
  obtain ⟨C, hC⟩ := existsAevalIdentityFin hd
  obtain ⟨a, a1, a2⟩ := h.valuationSubringInProof_88 K (pImpl C) W n (prodGt J (d f) C n) (fun j => prodGt J (d f) C j) fun φ => by
    rcases eq_or_ne φ 0 with rfl | h0
    · exact .inl (map_zero _)
    · exact .inr ((SingleNonnegNsmulNonnegTheory.valuationBound_53 h hW ν ht i hJImpl hd hC hk φ.2 (by simpa using h0)).imp fun _ t => t n)
  obtain ⟨z, z1Impl, z2Impl⟩ := h.valuationSubringInProof_57 K L _ _ J hJImpl d C hd hC (n + 1) (Fin.snoc (fun j => -a j) 1) fun φ hφ => by
    have := LinearMap.congr_fun a2 ⟨φ, hφ⟩
    rw [LinearMap.sum_apply] at this
    simp only [LinearMap.smul_apply, prodGtEqDep, smul_eq_mul] at this
    rw [map_sub, d.map_algebraMap, sub_zero, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, one_mul, this, neg_mul,
      Finset.sum_neg_distrib, neg_add_cancel]
  have powMemAddSubmonoid : ∀ j : Fin (n + 1), (J z).coeff (-j - 1) ∈ W := fun j => by
    rw [z2Impl]
    induction j using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact W.one_mem
    | cast j => rw [Fin.snoc_castSucc]; exact neg_mem (a1 j)
  refine ⟨z - algebraMap K L ((J z).coeff 0), sub_mem z1Impl (withZeroIff.2 fun P => (algebraMapLeOne P _).trans ?_), ?_,
    fun l hl => ?_⟩
  · rw [← exp_zero, exp_le_exp]
    exact (nsmul_nonneg (Finsupp.single_nonneg.2 zero_le_one) (n + 1) : (0 : Dv K L) ≤ _) P
  · have := z2Impl (Fin.last n)
    rw [Fin.snoc_last, Fin.val_last] at this
    rw [map_sub, algebraMapEqHahnSeries_6, HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero, ← this]
    congr 1
    omega
  · rw [map_sub, algebraMapEqHahnSeries_6, HahnSeries.coeff_sub]
    rcases hl.eq_or_lt with rfl | hl
    · simp
    rw [HahnSeries.coeff_single_of_ne hl.ne, sub_zero]
    rcases lt_or_ge l (-(n + 1 : ℕ)) with t | t
    · rw [(((h.valuationSubringInProof_20 K L _ _).2 J hJImpl z).1 _).1 (by simpa using withZeroIff.1 z1Impl (Q i)) l t]
      exact W.zero_mem
    · have := powMemAddSubmonoid ⟨(-l - 1).toNat, by omega⟩
      rwa [show -(((⟨(-l - 1).toNat, by omega⟩ : Fin (n + 1)) : ℕ) : ℤ) - 1 = l by simp only; omega] at this

end Arithmetic.FunctionFieldValuations.LaurentExpansions
