module
public import P.DiophantineApplications.RationalDistanceSets.FractionalIdealIffHeightOne

@[expose] public section

noncomputable section

namespace Corollaries.Curves.TranscendentalAlgebraAdjoinAdjoinTheory.NumberFieldSupportCondition_3

open IsDedekindDomain WithZero Polynomial

private theorem aLeWithZero {a : ℤᵐ⁰} (h : a < 1) : a ≤ exp (-1) := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_le
  rw [← exp_log ha] at h ⊢
  rw [← exp_zero, exp_lt_exp] at h
  rw [exp_le_exp]
  omega

section cardinalInProof_3

variable {K k : Type*} [Field K] [Field k] [Algebra k K] (v : Valuation K ℤᵐ⁰)

theorem valuationLeOne_28 (hk : ∀ c : k, v (algebraMap k K c) ≤ 1) {u : K} (hu : v u ≤ 1)
    (g : k[X]) : v (aeval u g) ≤ 1 := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact (v.map_add _ _).trans (max_le hp hq)
  | monomial n c =>
    rw [aeval_monomial, map_mul, map_pow]
    exact mul_le_one' (hk c) (pow_le_one₀ zero_le hu)

theorem aevalLeSub_2 (hk : ∀ c : k, v (algebraMap k K c) ≤ 1) {u w : K} (hu : v u ≤ 1)
    (hw : v w ≤ 1) (g : k[X]) : v (aeval u g - aeval w g) ≤ v (u - w) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact (v.map_add _ _).trans (max_le hp hq)
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, ← mul_sub, ← geom_sum₂_mul, ← mul_assoc, map_mul,
      map_mul]
    refine mul_le_of_le_one_left' (mul_le_one' (hk c) ?_)
    refine (v.map_sum_le fun i _ => ?_)
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one' (pow_le_one₀ zero_le hu) (pow_le_one₀ zero_le hw)

theorem algebraMapEqOne_40 (hk : ∀ c : k, v (algebraMap k K c) ≤ 1) {c : k} (hc : c ≠ 0) :
    v (algebraMap k K c) = 1 := by
  refine le_antisymm (hk c) ?_
  have h := hk c⁻¹
  rw [map_inv₀, map_inv₀] at h
  have h0 : v (algebraMap k K c) ≠ 0 := by simp [hc]
  exact (inv_le_one₀ (zero_lt_iff.2 h0)).1 h

end cardinalInProof_3

section Local

variable {B L k : Type*} [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L]
  [IsFractionRing B L] [Field k] [CharZero k] [Algebra k L] (P : HeightOneSpectrum B)

private theorem valuationEqOne_187 (hk : ∀ c : k, P.valuation L (algebraMap k L c) ≤ 1)
    (hres : ∀ b : B, ∃ g : k[X], g ≠ 0 ∧ P.valuation L (aeval (algebraMap B L b) g) < 1)
    {u : L} (hu : P.valuation L u ≤ 1) :
    ∃ g : k[X], P.valuation L (aeval u g) < 1 ∧
      P.valuation L (aeval u (derivative g)) = 1 := by
  set v := P.valuation L
  obtain ⟨y, hyP, z, hz⟩ := asIdealEqAlgebraMap P hu
  obtain ⟨y', i, hi, hyi⟩ := P.isMaximal.exists_inv hyP
  set w := algebraMap B L (y' * z) with starInProof_8
  have hw : v w ≤ 1 := P.valuation_le_one _
  have huw : v (u - w) < 1 := by
    have h2 : u - w = u * algebraMap B L i := by
      have h1 := congrArg (algebraMap B L) hyi
      rw [map_add, map_mul, map_one] at h1
      rw [starInProof_8, map_mul, ← hz]
      linear_combination (-u) * h1
    rw [h2, map_mul]
    calc v u * v (algebraMap B L i) ≤ 1 * v (algebraMap B L i) := mul_le_mul' hu le_rfl
      _ < 1 := by
        rw [one_mul, P.valuation_of_algebraMap]; exact (P.intValuation_lt_one_iff_mem i).2 hi
  obtain ⟨g0Impl, hValueNeZero_55, hg0⟩ := hres (y' * z)
  have key : ∀ f : k[X], f ≠ 0 → v (aeval w f) < 1 →
      ∃ g : k[X], Irreducible g ∧ v (aeval w g) < 1 := by
    intro f
    refine UniqueFactorizationMonoid.induction_on_prime f (fun h => absurd rfl h) ?_ ?_
    · intro f hf _ hlt
      obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.1 hf
      rw [aeval_C, algebraMapEqOne_40 v hk hc.ne_zero] at hlt
      exact absurd hlt (lt_irrefl 1)
    · intro f p hf hp ih _ hlt
      rw [map_mul, map_mul] at hlt
      by_cases hAevalEqPow : v (aeval w p) < 1
      · exact ⟨p, hp.irreducible, hAevalEqPow⟩
      · rw [le_antisymm (valuationLeOne_28 v hk hw p) (not_lt.1 hAevalEqPow), one_mul] at hlt
        exact ih hf hlt
  obtain ⟨g, hg, hEvalEqZero⟩ := key g0Impl hValueNeZero_55 hg0
  obtain ⟨a, b, hab⟩ := hg.separable
  have hAevalIdentity_117 : v (aeval w (derivative g)) = 1 := by
    refine le_antisymm (valuationLeOne_28 v hk hw _) (not_lt.1 fun hlt => ?_)
    have h1 := congrArg (aeval w) hab
    rw [map_add, map_mul, map_mul, map_one] at h1
    have h2 := congrArg v h1
    rw [map_one] at h2
    refine absurd ((h2.symm.le.trans (v.map_add _ _)).trans_lt (max_lt ?_ ?_)) (lt_irrefl 1)
    · rw [map_mul]; exact (mul_le_of_le_one_left' (valuationLeOne_28 v hk hw a)).trans_lt hEvalEqZero
    · rw [map_mul]; exact (mul_le_of_le_one_left' (valuationLeOne_28 v hk hw b)).trans_lt hlt
  refine ⟨g, ?_, ?_⟩
  · rw [← sub_add_cancel (aeval u g) (aeval w g)]
    exact (v.map_add _ _).trans_lt
      (max_lt ((aevalLeSub_2 v hk hu hw g).trans_lt huw) hEvalEqZero)
  · rw [← add_sub_cancel (aeval w (derivative g)) (aeval u (derivative g)),
      v.map_add_eq_of_lt_left, hAevalIdentity_117]
    rw [hAevalIdentity_117]
    exact (aevalLeSub_2 v hk hu hw _).trans_lt huw

private theorem expLeMax {a b M : ℤᵐ⁰} {N : ℕ} (h : b ≤ max a (M * exp (-(N : ℤ)))) :
    exp (-1) * b ≤ max a (M * exp (-((N + 1 : ℕ) : ℤ))) := by
  have h1 : exp (-1 : ℤ) ≤ 1 := by rw [← exp_zero, exp_le_exp]; norm_num
  rcases le_max_iff.1 h with hb | hb
  · exact ((mul_le_of_le_one_left' h1).trans hb).trans (le_max_left _ _)
  · refine (mul_le_mul' le_rfl hb).trans (le_of_eq_of_le ?_ (le_max_right _ _))
    rw [mul_left_comm, ← exp_add]
    congr 2
    push_cast
    ring

private theorem valuationLeMax_3 (δ : Derivation k L L)
    (hk : ∀ c : k, P.valuation L (algebraMap k L c) ≤ 1)
    (hres : ∀ b : B, ∃ g : k[X], g ≠ 0 ∧ P.valuation L (aeval (algebraMap B L b) g) < 1)
    {M : ℤᵐ⁰} (hM : ∀ b : B, P.valuation L (δ (algebraMap B L b)) ≤ M) {π : B}
    (hπ : P.intValuation π = exp (-1)) (N : ℕ) {u : L} (hu : P.valuation L u ≤ 1) :
    P.valuation L (δ u) ≤ max (P.valuation L (δ (algebraMap B L π))) (M * exp (-(N : ℤ))) := by
  set v := P.valuation L
  induction N generalizing u with
  | zero =>
    obtain ⟨y, hyP, z, hz⟩ := asIdealEqAlgebraMap P hu
    have hy1 := valuationEqOne_70 (L := L) P hyP
    have h : algebraMap B L y * δ u = δ (algebraMap B L z) - u * δ (algebraMap B L y) := by
      rw [← hz, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    have h2 := congrArg v h
    rw [map_mul, hy1, one_mul] at h2
    rw [h2, Nat.cast_zero, neg_zero, exp_zero, mul_one]
    refine le_max_of_le_right ((v.map_sub _ _).trans (max_le (hM z) ?_))
    rw [map_mul]
    exact (mul_le_of_le_one_left' hu).trans (hM y)
  | succ N ih =>
    obtain ⟨g, hg, hg'⟩ := valuationEqOne_187 P hk hres hu
    set realInProof_14 := algebraMap B L π
    have hValuationLtOne : v realInProof_14 = exp (-1) := by rw [P.valuation_of_algebraMap, hπ]
    have hValueNeZero : realInProof_14 ≠ 0 := fun h0 => by rw [h0, map_zero] at hValuationLtOne; exact exp_ne_zero hValuationLtOne.symm
    set w := aeval u g / realInProof_14
    have hw : v w ≤ 1 := by
      rw [map_div₀, hValuationLtOne]; exact (div_le_one₀ exp_pos).2 (aLeWithZero hg)
    have hEvalEqZero : aeval u g = realInProof_14 * w := by simp only [w]; field_simp
    have hd : aeval u (derivative g) * δ u = w * δ realInProof_14 + realInProof_14 * δ w := by
      rw [← smul_eq_mul, ← Derivation.map_aeval, hEvalEqZero, Derivation.leibniz, smul_eq_mul,
        smul_eq_mul]
      ring
    have h2 := congrArg v hd
    rw [map_mul, hg', one_mul] at h2
    rw [h2]
    refine (v.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact (mul_le_of_le_one_left' hw).trans (le_max_left _ _)
    · rw [map_mul, hValuationLtOne]
      exact expLeMax (ih hw)

theorem valuationEqExp_5 (δ : Derivation k L L)
    (hk : ∀ c : k, P.valuation L (algebraMap k L c) ≤ 1)
    (hres : ∀ b : B, ∃ g : k[X], g ≠ 0 ∧ P.valuation L (aeval (algebraMap B L b) g) < 1)
    {M : ℤᵐ⁰} (hM : ∀ b : B, P.valuation L (δ (algebraMap B L b)) ≤ M)
    {α : L} {e : ℕ} (he0 : 0 < e) (hValuationEqExp : P.valuation L α = exp (-(e : ℤ)))
    (valuationInProof_99 : P.valuation L (δ α) = 1) :
    (∀ u, P.valuation L u ≤ 1 → P.valuation L (δ u) ≤ exp ((e : ℤ) - 1)) ∧
      ∃ π : L, P.valuation L π ≤ 1 ∧ P.valuation L (δ π) = exp ((e : ℤ) - 1) := by
  set v := P.valuation L
  obtain ⟨π, hπ⟩ := P.intValuation_exists_uniformizer
  set realInProof_14 := algebraMap B L π
  set V := v (δ realInProof_14)
  have hValuationLtOne : v realInProof_14 = exp (-1) := by rw [P.valuation_of_algebraMap, hπ]
  have hValueNeZero : realInProof_14 ≠ 0 := fun h0 => by rw [h0, map_zero] at hValuationLtOne; exact exp_ne_zero hValuationLtOne.symm
  have hα1 : v α ≤ 1 := by rw [hValuationEqExp, ← exp_zero, exp_le_exp]; omega
  have hD : ∀ (N : ℕ) {u : L}, v u ≤ 1 → v (δ u) ≤ max V (M * exp (-(N : ℤ))) :=
    fun N _ hu => valuationLeMax_3 P δ hk hres hM hπ N hu
  have finsuppSingle_53 : ∀ c : ℤᵐ⁰, c ≠ 0 → ∃ N : ℕ, M * exp (-(N : ℤ)) ≤ c := by
    intro c hc
    rcases eq_or_ne M 0 with hM0Impl | hM0Impl
    · exact ⟨0, by rw [hM0Impl, zero_mul]; exact zero_le⟩
    · refine ⟨(log M - log c).toNat, ?_⟩
      calc M * exp (-(((log M - log c).toNat : ℕ) : ℤ))
          = exp (log M + -(((log M - log c).toNat : ℕ) : ℤ)) := by rw [exp_add, exp_log hM0Impl]
        _ ≤ exp (log c) := exp_le_exp.2 (by omega)
        _ = c := exp_log hc
  have hV0 : V ≠ 0 := by
    intro hV
    obtain ⟨N, hN⟩ := finsuppSingle_53 (exp (-1)) exp_ne_zero
    have h1 := hD N hα1
    rw [valuationInProof_99, hV, max_eq_right zero_le] at h1
    have h2 := h1.trans hN
    rw [← exp_zero, exp_le_exp] at h2
    omega
  have hbound : ∀ u, v u ≤ 1 → v (δ u) ≤ V := by
    obtain ⟨N, hN⟩ := finsuppSingle_53 V hV0
    intro u hu
    exact (hD N hu).trans (max_le le_rfl hN)
  set w := α / realInProof_14 ^ e
  have hNormEqPadicAlgCl : v (realInProof_14 ^ e) = exp (-(e : ℤ)) := by
    rw [map_pow, hValuationLtOne, ← exp_nsmul]; congr 1; simp
  have hwv : v w = 1 := by
    rw [map_div₀, hNormEqPadicAlgCl, hValuationEqExp, div_self exp_ne_zero]
  have hRangeIdentity_15 : α = realInProof_14 ^ e * w := by simp only [w]; field_simp
  have hNormLePadicAlgCl_2 : δ α = w * ((e : L) * realInProof_14 ^ (e - 1) * δ realInProof_14) + realInProof_14 ^ e * δ w := by
    conv_lhs => rw [hRangeIdentity_15]
    rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
      smul_eq_mul]
    ring
  have logHeightLeFinrank : v (e : L) = 1 := by
    rw [← map_natCast (algebraMap k L)]
    exact algebraMapEqOne_40 v hk (Nat.cast_ne_zero.2 he0.ne')
  have coefficientNormInProof : v (w * ((e : L) * realInProof_14 ^ (e - 1) * δ realInProof_14)) = exp (1 - (e : ℤ)) * V := by
    rw [map_mul, map_mul, map_mul, hwv, logHeightLeFinrank, map_pow, hValuationLtOne, ← exp_nsmul, one_mul, one_mul]
    congr 2
    simp only [smul_neg, nsmul_eq_mul, mul_one]
    omega
  have hT2Impl : v (realInProof_14 ^ e * δ w) ≤ exp (-(e : ℤ)) * V := by
    rw [map_mul, hNormEqPadicAlgCl]; exact mul_le_mul' le_rfl (hbound w hwv.le)
  have hlt : exp (-(e : ℤ)) * V < exp (1 - (e : ℤ)) * V := by
    rw [← exp_log hV0, ← exp_add, ← exp_add, exp_lt_exp]; omega
  have hVEqNatDegree : V = exp ((e : ℤ) - 1) := by
    have h1 : v (δ α) = exp (1 - (e : ℤ)) * V := by
      rw [hNormLePadicAlgCl_2, v.map_add_eq_of_lt_left (hT2Impl.trans_lt (coefficientNormInProof ▸ hlt)), coefficientNormInProof]
    rw [valuationInProof_99, ← exp_log hV0, ← exp_add, ← exp_zero, exp_inj] at h1
    rw [← exp_log hV0, exp_inj]
    omega
  exact ⟨fun u hu => hVEqNatDegree ▸ hbound u hu, realInProof_14, P.valuation_le_one π, hVEqNatDegree⟩

end Local

end Corollaries.Curves.TranscendentalAlgebraAdjoinAdjoinTheory.NumberFieldSupportCondition_3
