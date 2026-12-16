module
public import P.DiophantineApplications.OrbitPrimitiveDivisors.FinrankConditionCondition
import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum
import P.DiophantineApplications.OrbitPrimitiveDivisors.FinCasesAbcStatement
import P.DiophantineApplications.OrbitPrimitiveDivisors.FormHomogeneous

@[expose] public section

noncomputable section

namespace Corollaries.EffectiveNumberFieldBounds

open NumberField IsDedekindDomain AbcStatement Arithmetic.V.EffectiveForm FormMvPolynomialHomogeneousFormData

private theorem mulLePow_42 {k : ℕ} (hk : 4 ≤ k) : k * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; nlinarith

private theorem addLtPow_6 {k C E : ℕ} (hk : 2 * (C + E + 2) ≤ k) :
    E * (k + C + 1) < 2 ^ k := by
  refine lt_of_lt_of_le ?_ (mulLePow_42 (by omega))
  nlinarith [Nat.mul_le_mul (show 2 * E ≤ k by omega) (show 2 * (k + C + 1) ≤ 3 * k by omega)]

private theorem finrankBound_8 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    10 + G g + 2 * (G g + (G (G (g + 10)) + G (g + 10) + G g + g + 1 +
      (2 * (G (g + 10) + 1) * G (g + 10) + 1)) + 2) ≤ G' g := by
  have hG := h.1
  have h10Impl : 10 ≤ G^[2] g := le_trans (by norm_num) (hG.powBoundInProof_7 g)
  have h1 : g + 10 ≤ G^[3] g := hG.add_memInProof (hG.bLePow 2 g) h10Impl
  have h2 : G (g + 10) ≤ G^[4] g := hG.powBoundInProof_4 h1
  have h3 : G (G (g + 10)) ≤ G^[5] g := hG.powBoundInProof_4 h2
  have h4 : G (g + 10) ≤ G^[5] g := hG.up h2 (by norm_num)
  have h5 : G g ≤ G^[5] g := hG.up (hG.powBoundInProof_4 (hG.bLePow 0 g)) (by norm_num)
  have h6Impl : g ≤ G^[5] g := hG.bLePow 5 g
  have h7 : 1 ≤ G^[5] g := hG.up (le_trans (by norm_num) (hG.powBoundInProof_7 g)) (by norm_num)
  have h8Impl : 37 ≤ G^[6] g := hG.up (le_trans (by norm_num) (hG.powBoundInProof_7 g)) (by norm_num)
  have h9Impl : 37 * (G^[5] g * G^[5] g) ≤ G^[7] g := hG.mulLeMax h8Impl (hG.mulLeMax le_rfl le_rfl)
  refine h.le (i := 7) (le_trans ?_ h9Impl) (by norm_num)
  nlinarith [Nat.mul_le_mul h4 h4]

section Field

variable {F : Type} [Field F] [NumberField F]

private theorem valueEqZero_955 {x : Fin 2 → F} (hx : x 1 = 0) : heightLogHeight_5 x = 0 := by
  have hx' : x = ![x 0, 0] := by
    ext j
    fin_cases j <;> simp [hx]
  rw [heightLogHeight_5, hx', Height.logHeight_cons_cons_zero, Height.logHeight_eq_zero_of_subsingleton,
    zero_div]

private theorem logIdealBound_10 {P : Polynomial F} {a : F}
    (U : Finset (HeightOneSpectrum (𝓞 F)))
    (hU : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F a ≤ 1 →
      v.valuation F (P.eval a) < 1 → v ∈ U) :
    corollariesInProof_5 P a ≤ logIdeal_2 U := by
  classical
  have hfin : {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F a ≤ 1 ∧ v.valuation F (P.eval a) < 1}.Finite :=
    U.finite_toSet.subset fun v hvImpl => hU v hvImpl.1 hvImpl.2
  rw [corollariesInProof_5, logIdeal_2]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  change ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) |
    v.valuation F a ≤ 1 ∧ v.valuation F (P.eval a) < 1}, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun v hvImpl => ?_)
    fun v _ _ => Real.log_natCast_nonneg _
  rw [Set.Finite.mem_toFinset] at hvImpl
  exact hU v hvImpl.1 hvImpl.2

private theorem supportedConditionIff {v : HeightOneSpectrum (𝓞 F)} {β c : F} (hc : c ≠ 0)
    (x : Fin 2 → F) : SupportedCondition v β (c • x) ↔ SupportedCondition v β x := by
  have hvImpl : 0 < v.valuation F c := (Valuation.pos_iff _).2 hc
  simp only [SupportedCondition, Pi.smul_apply, smul_eq_mul]
  rw [show c * x 0 - β * (c * x 1) = c * (x 0 - β * x 1) by ring, Valuation.map_mul,
    Valuation.map_mul]
  exact mul_lt_mul_iff_right₀ hvImpl

omit [NumberField F] in
private theorem xIdentity_130 {x : Fin 2 → F} (hx : x 1 ≠ 0) : x = x 1 • ![natDegreeLtDerivative x, 1] := by
  ext j
  fin_cases j
  · simp only [natDegreeLtDerivative, Pi.smul_apply, smul_eq_mul]
    rw [eq_comm, mul_comm]
    exact div_mul_cancel₀ (x 0) hx
  · simp

end Field

theorem hRootHf : LiftNumberFieldCondition_5 := by
  intro G G' hL hRoot germInProof_19 mulPos_22 hRootInProof_25 powLePowRight_3 g F _ _ hF hRootHzero_2 d f α β hd hf hβ hα0 hα
    hfarImpl n hn
  classical
  have hG := hL.1
  obtain ⟨i, hi, P, hdegImpl, hP⟩ := mulPos_22 F d f β hd hfarImpl
  have hf' : FormCondition_2 (g + 10) f := ⟨hf.1.trans (by omega), fun e => (hf.2 e).mono (by omega)⟩
  have hβ' : ht β ≤ ((g + 10 : ℕ) : ℝ) := hβ.trans (by exact_mod_cast (by omega : g ≤ g + 10))
  obtain ⟨hPb, S, hS, hCNeAdd⟩ := powLePowRight_3 (g + 10) F d f β i P (by omega) hf' hβ' (by omega) hP
  obtain ⟨E, hE⟩ : ∃ E, E = G (G (g + 10)) + G (g + 10) + G g + g + 1 +
      (2 * (G (g + 10) + 1) * G (g + 10) + 1) := ⟨_, rfl⟩
  have hbound := finrankBound_8 hL g
  rw [← hE] at hbound
  obtain ⟨N, rfl⟩ : ∃ N, n = N + i := ⟨n - i, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, N = k + G g := ⟨N - G g, by omega⟩
  have hk : 2 * (G g + E + 2) ≤ k := by omega
  obtain ⟨hsum, hValueNonneg_35⟩ := hRootInProof_25 g F d f α hF hd hf hα0 hα (k + G g)
  set x := f.existsSubmoduleAnalyticAt α (k + G g) with hx
  have hxk : (2 : ℝ) ^ k ≤ heightLogHeight_5 x := by simpa using hValueNonneg_35 (by omega)
  have hbig : ((E * (k + G g + 1) : ℕ) : ℝ) < heightLogHeight_5 x :=
    lt_of_lt_of_le (by exact_mod_cast addLtPow_6 hk) hxk
  have primesInProof_23 : (G g + g + 1) * (k + G g) + (G (g + 10) + G (G (g + 10)) +
      (2 * (G (g + 10) + 1) * G (g + 10) + 1)) ≤ E * (k + G g + 1) := by
    rw [mul_add_one E (k + G g)]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
  have hHRoot : ((G g + g + 1 : ℕ) : ℝ) * ((k + G g : ℕ) : ℝ) + (G (g + 10) + G (G (g + 10)) +
      (2 * ((G (g + 10) : ℝ) + 1) * G (g + 10) + 1)) ≤ ((E * (k + G g + 1) : ℕ) : ℝ) := by
    exact_mod_cast primesInProof_23
  have hpos : 0 ≤ ((G g + g + 1 : ℕ) : ℝ) * ((k + G g : ℕ) : ℝ) := by positivity
  have hx1 : x 1 ≠ 0 := fun h => by
    rw [valueEqZero_955 h] at hbig
    have : (0 : ℝ) ≤ G (g + 10) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ G (G (g + 10)) := Nat.cast_nonneg _
    nlinarith
  set a := natDegreeLtDerivative x
  have isPrimeMemOrMem : ht a = heightLogHeight_5 x := finCasesAbcStatement F x hx1
  have hPa : P.eval a ≠ 0 := fun h => by
    have hle := hRoot F F P (G (g + 10)) (G (g + 10)) a hP.1.ne_zero hPb.1 hPb.2
      (by simpa [Polynomial.aeval_def] using h)
    have : (0 : ℝ) ≤ G (G (g + 10)) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ G (g + 10) := Nat.cast_nonneg _
    linarith
  have hg2 : g ≤ G (g + 10) := (by omega : g ≤ g + 10).trans (hG.valuationStrictBound_2 (g + 10)).le
  have oneLeExpExp := (hRootHzero_2 (G (g + 10)) P hg2 hPb hP.2.1 a hPa).1
  have coeffInProof_54 : (2 : ℝ) ≤ P.natDegree - 3 := by
    have : (5 : ℝ) ≤ P.natDegree := by exact_mod_cast hdegImpl
    linarith
  have hPolynomialIdentity_9 : 2 * heightLogHeight_5 x - G (G (g + 10)) ≤ corollariesInProof_5 P a := by
    have := mul_le_mul_of_nonneg_right coeffInProof_54 ((valueNonneg_2 a).trans_eq isPrimeMemOrMem)
    rw [isPrimeMemOrMem] at oneLeExpExp
    linarith
  obtain ⟨T, hT, hTvImpl⟩ := germInProof_19 F (f.existsSubmoduleAnalyticAt α) β (k + G g)
  obtain ⟨v, hva, mvPolynomialInProof_37, hMvPolynomialHeightOneSpectrum⟩ : ∃ v : HeightOneSpectrum (𝓞 F), v.valuation F a ≤ 1 ∧
      v.valuation F (P.eval a) < 1 ∧ v ∉ S ∪ T := by
    by_contra! hno
    have h1 := (logIdealBound_10 (S ∪ T) hno).trans (logIdealBound S T)
    have hNBound_10 : ((k + G g : ℕ) : ℝ) * (ht β + 1) ≤ ((k + G g : ℕ) : ℝ) * (g + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have : 0 ≤ 2 * ((G (g + 10) : ℝ) + 1) * G (g + 10) + 1 := by positivity
    push_cast at hbig hHRoot hT hNBound_10 hsum
    linarith
  rw [Finset.mem_union, not_or] at hMvPolynomialHeightOneSpectrum
  have hx' : x = x 1 • ![a, 1] := xIdentity_130 hx1
  have hshift : ∀ s, f.existsSubmoduleAnalyticAt α (k + G g + s) = x 1 ^ d ^ s • f.apply^[s] ![a, 1] := fun s => by
    rw [← powIdentity_187, ← hx']
    simp only [hx, existsSubmoduleAnalyticAt]
    rw [Nat.add_comm _ s, Function.iterate_add_apply]
  obtain ⟨rangeInProof_117, hMvPolynomial_45⟩ := hCNeAdd v hMvPolynomialHeightOneSpectrum.1 a hva mvPolynomialInProof_37
  refine ⟨v, by rw [hshift, supportedConditionIff (pow_ne_zero _ hx1)]; exact rangeInProof_117, fun m hm hNeInProof => ?_⟩
  rcases lt_or_ge m (k + G g) with hmN | hmN
  · exact hTvImpl v hMvPolynomialHeightOneSpectrum.2 m hmN hNeInProof
  · obtain ⟨s, rfl⟩ : ∃ s, m = k + G g + s := ⟨m - (k + G g), by omega⟩
    rw [hshift, supportedConditionIff (pow_ne_zero _ hx1)]
    exact hMvPolynomial_45 s (by omega)

end Corollaries.EffectiveNumberFieldBounds
