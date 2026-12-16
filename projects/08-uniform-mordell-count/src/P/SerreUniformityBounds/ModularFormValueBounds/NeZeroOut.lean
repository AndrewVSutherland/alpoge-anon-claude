module
public import P.SerreUniformityBounds.ModularFormValueBounds.ArithmeticVariantsCondition2

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open AbcStatement Corollaries IsDedekindDomain NumberField UpperHalfPlane
open scoped MatrixGroups ModularForm Classical

section FiniteDimensionalSubalgebraCondition

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private theorem vAddIdentity_10 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    vAdd w (x * y) = vAdd w x + vAdd w y := by
  simp only [vAdd, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy)]
  ring

private theorem vAddIdentity_8 (x : L) (n : ℕ) : vAdd w (x ^ n) = n * vAdd w x := by
  simp only [vAdd, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private theorem vAddIdentity_19 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    vAdd w (x / y) = vAdd w x - vAdd w y := by
  simp only [vAdd, map_div₀]
  rw [WithZero.log_div ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy)]
  ring

private theorem vAddEqZero_2 : vAdd w (0 : L) = 0 := by
  simp [vAdd]

private theorem vAddNonneg (n : ℕ) : 0 ≤ vAdd w (n : L) := by
  have h1 : w.valuation L (n : L) ≤ 1 := by
    have := w.valuation_le_one (K := L) (n : 𝓞 L)
    simpa using this
  unfold vAdd
  by_cases h0 : w.valuation L (n : L) = 0
  · simp [h0]
  · have := (WithZero.log_le_iff_le_exp h0 (a := (0 : ℤ))).mpr (by simpa using h1)
    omega

private theorem vAddLeMax {y C D : L} (hy : y ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (h : w.valuation L y ≤ max (w.valuation L C) (w.valuation L D) ^ 3) :
    -vAdd w y ≤ 3 * max (-vAdd w C) (-vAdd w D) := by
  have hy' := (Valuation.ne_zero_iff (w.valuation L)).mpr hy
  have hC' := (Valuation.ne_zero_iff (w.valuation L)).mpr hC
  have hD' := (Valuation.ne_zero_iff (w.valuation L)).mpr hD
  have hmono : Monotone (WithZero.exp : ℤ → WithZero (Multiplicative ℤ)) := fun a b hab => WithZero.exp_le_exp.mpr hab
  simp only [vAdd, neg_neg]
  rw [WithZero.log_le_iff_le_exp hy', show (3 : ℤ) * max (WithZero.log (w.valuation L C))
    (WithZero.log (w.valuation L D)) = (3 : ℕ) • max (WithZero.log (w.valuation L C))
    (WithZero.log (w.valuation L D)) by simp, WithZero.exp_nsmul, hmono.map_max,
    WithZero.exp_log hC', WithZero.exp_log hD']
  exact h

end FiniteDimensionalSubalgebraCondition

section Transport

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private theorem valuationLeMax_4 (hb : (1 : NNReal) < 2) {y C D : L}
    (h : w.adicAbv hb y ≤ max (w.adicAbv hb C) (w.adicAbv hb D) ^ 3) :
    w.valuation L y ≤ max (w.valuation L C) (w.valuation L D) ^ 3 := by
  have hm := WithZeroMulInt.toNNReal_strictMono hb
  rw [← hm.le_iff_le, map_pow, hm.monotone.map_max]
  have h' : ((w.adicAbvDef hb y : NNReal) : ℝ) ≤
      ((max (w.adicAbvDef hb C) (w.adicAbvDef hb D) ^ 3 : NNReal) : ℝ) := by
    push_cast
    exact h
  exact_mod_cast h'

private theorem isNonarchimedeanIdentity_3 (ι : L →+* ℂ) (A : AbsoluteValue L ℝ) (hA : IsNonarchimedean A) :
    ∃ v : AbsoluteValue ι.fieldRange ℝ, IsNonarchimedean v ∧
      ∀ t, v (ι.rangeRestrictFieldEquiv t) = A t := by
  let e := ι.rangeRestrictFieldEquiv
  refine ⟨{ toFun := fun a => A (e.symm a)
            map_mul' := fun a b => by simp
            nonneg' := fun a => A.nonneg _
            eq_zero' := fun a => by simp
            add_le' := fun a b => by simpa using A.add_le (e.symm a) (e.symm b) }, ?_, ?_⟩
  · intro a b
    simpa using hA (e.symm a) (e.symm b)
  · intro t
    simp [e]

omit [NumberField L] in
private theorem algebraMapEqC_3 {p : ℕ} [Fact p.Prime] (ι : L →+* ℂ) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) {c : ℂ} (hc : c ∈ subringInProof_6 p) :
    ∃ r : 𝓞 L, ι (algebraMap (𝓞 L) L r) = c := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hle : subringInProof_6 p ≤ (ι.comp (algebraMap (𝓞 L) L)).range := by
    unfold subringInProof_6
    rw [Subring.closure_le, Set.singleton_subset_iff]
    have hι := hζ.map_of_injective ι.injective
    have hpowImpl : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
        AddChar.map_zero_eq_one]
    obtain ⟨i, -, hi⟩ := hι.eq_pow_of_pow_eq_one hpowImpl
    refine ⟨hζ.toInteger ^ i, ?_⟩
    simp only [RingHom.comp_apply, map_pow, ← hi]
    rfl
  obtain ⟨r, hr⟩ := hle hc
  exact ⟨r, hr⟩

end Transport

private theorem zModEqModularForm_2 {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (κ : (Fin 3 → ℤ) → ℤ) (s : ℕ) (τ : ℍ) (x : Fin 3 → ZMod p) :
    zMod_28 ρ J (dualInProof κ s τ) x = ModularForm.eta τ ^ s * zMod_28 ρ J (expInProof_4 κ τ) x := by
  simp only [zMod_28, Finset.sum_apply, zMod_13, dualInProof, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y _ => by ring

theorem neZeroOut_7 : ArithmeticConditionCondition_90 := by
  intro hIV overInProof_24 F _ _ W p n s k _ κ ρ J L _ _ _ z hΔ hp hT hS hW hcyc hz w x
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ι, τ, μ, hmodImpl, hAlgebraMapIdentity_43⟩ := hz
  obtain ⟨g, hg, hcoefImpl⟩ := overInProof_24 p n s k κ ρ J x hp hT hS hW
  have hk : 2 * k = s + 3 := by rcases hT with ⟨-, -, ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩⟩ <;> rfl
  have hBaseChangeEqAlgebraMap : algebraMap F L W.Δ ≠ 0 := (map_ne_zero _).mpr hΔ
  have hpL : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  by_cases hzx : z x = 0
  · rw [hzx, zero_pow (by norm_num), zero_div, vAddEqZero_2]
    have h1 := vAddNonneg w p
    have h2 := min_le_left (0 : ℤ) (vAdd w (algebraMap F L (jInv W)))
    omega
  have hAlgebraMapEqModularForm : ι (algebraMap F L W.Δ) = μ ^ 12 * ModularForm.discriminant τ := by
    have h1 := congrArg (fun t => ι (algebraMap F L t)) W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at h1
    rw [hmodImpl.2.1, hmodImpl.2.2] at h1
    rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
    linear_combination h1 / 1728
  have hy : ι ((p : L) ^ 144 * z x ^ 24 / algebraMap F L W.Δ ^ s) = μ ^ (12 * 3) * g τ := by
    have hd : ModularForm.discriminant τ = ModularForm.eta τ ^ 24 := rfl
    have hden : μ ^ 12 * ModularForm.eta τ ^ 24 ≠ 0 := by
      rw [← hd, ← hAlgebraMapEqModularForm]
      exact (map_ne_zero ι).mpr hBaseChangeEqAlgebraMap
    have hμ : (μ ^ k) ^ 24 = (μ ^ 12) ^ s * μ ^ 36 := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      omega
    rw [map_div₀, map_mul, map_pow, map_pow, map_pow, map_natCast, hAlgebraMapIdentity_43, zModEqModularForm_2, hAlgebraMapEqModularForm, hd,
      hg, div_eq_iff (pow_ne_zero _ hden), mul_pow, mul_pow, hμ]
    ring
  have hb : (1 : NNReal) < 2 := by norm_num
  obtain ⟨v, hvImpl, hMatrixMembership⟩ := isNonarchimedeanIdentity_3 ι (w.adicAbv hb) (w.isNonarchimedean_adicAbv hb)
  have hcoe : ∀ t, ((ι.rangeRestrictFieldEquiv t : ι.fieldRange) : ℂ) = ι t := fun t => rfl
  obtain ⟨hFieldRangeRangeRestrictFieldEquiv, -⟩ := hIV p 3 g ι.fieldRange v τ μ (ι.rangeRestrictFieldEquiv (algebraMap F L W.c₄ ^ 3))
    (ι.rangeRestrictFieldEquiv (algebraMap F L W.Δ)) (Fact.out : p.Prime).one_lt.le hvImpl hmodImpl.1
    (by rw [hcoe, map_pow, hmodImpl.2.1]; ring) (by rw [hcoe, hAlgebraMapEqModularForm]) (by
      intro γ i
      obtain ⟨r, hr⟩ := algebraMapEqC_3 ι (IsCyclotomicExtension.zeta_spec p F L) (hcoefImpl γ i)
      refine ⟨ι.rangeRestrictFieldEquiv (algebraMap _ L r), by rw [hcoe, hr], ?_⟩
      rw [hMatrixMembership, HeightOneSpectrum.adicAbv_of_algebraMap]
      exact w.intAdicAbv_le_one hb r)
  have hle := hFieldRangeRangeRestrictFieldEquiv (ι.rangeRestrictFieldEquiv ((p : L) ^ 144 * z x ^ 24 / algebraMap F L W.Δ ^ s))
    (by rw [hcoe, hy])
  rw [hMatrixMembership, hMatrixMembership, hMatrixMembership] at hle
  have hV := valuationLeMax_4 w hb hle
  have hyneImpl : (p : L) ^ 144 * z x ^ 24 / algebraMap F L W.Δ ^ s ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ hpL) (pow_ne_zero _ hzx)) (pow_ne_zero _ hBaseChangeEqAlgebraMap)
  have hPrimrecSuccEqZero_6 : vAdd w ((p : L) ^ 144 * z x ^ 24 / algebraMap F L W.Δ ^ s) =
      144 * vAdd w (p : L) + 24 * vAdd w (z x) - s * vAdd w (algebraMap F L W.Δ) := by
    rw [vAddIdentity_19 w (mul_ne_zero (pow_ne_zero _ hpL) (pow_ne_zero _ hzx)) (pow_ne_zero _ hBaseChangeEqAlgebraMap),
      vAddIdentity_10 w (pow_ne_zero _ hpL) (pow_ne_zero _ hzx), vAddIdentity_8, vAddIdentity_8, vAddIdentity_8]
    push_cast
    ring
  have hoe : vAdd w (z x ^ 24 / algebraMap F L W.Δ ^ (2 * k)) =
      24 * vAdd w (z x) - (s + 3) * vAdd w (algebraMap F L W.Δ) := by
    rw [vAddIdentity_19 w (pow_ne_zero _ hzx) (pow_ne_zero _ hBaseChangeEqAlgebraMap), vAddIdentity_8, vAddIdentity_8, hk]
    push_cast
    ring
  rw [hoe]
  by_cases hc4Impl : W.c₄ = 0
  · have hj : vAdd w (algebraMap F L (jInv W)) = 0 := by
      simp [jInv, hc4Impl, vAddEqZero_2]
    have h0 : w.valuation L (algebraMap F L W.c₄ ^ 3) = 0 := by simp [hc4Impl]
    rw [h0, max_eq_right zero_le, ← max_self (w.valuation L (algebraMap F L W.Δ))] at hV
    have h := vAddLeMax w hyneImpl hBaseChangeEqAlgebraMap hBaseChangeEqAlgebraMap hV
    rw [hPrimrecSuccEqZero_6, max_self] at h
    rw [hj, min_self]
    linarith
  · have hBaseChangeEqAlgebraMap_4 : algebraMap F L W.c₄ ≠ 0 := (map_ne_zero _).mpr hc4Impl
    have hj : vAdd w (algebraMap F L (jInv W)) =
        3 * vAdd w (algebraMap F L W.c₄) - vAdd w (algebraMap F L W.Δ) := by
      rw [jInv, map_div₀, map_pow, vAddIdentity_19 w (pow_ne_zero _ hBaseChangeEqAlgebraMap_4) hBaseChangeEqAlgebraMap, vAddIdentity_8]
      push_cast
      ring
    have h := vAddLeMax w hyneImpl (pow_ne_zero _ hBaseChangeEqAlgebraMap_4) hBaseChangeEqAlgebraMap hV
    rw [hPrimrecSuccEqZero_6, vAddIdentity_8, max_neg_neg] at h
    rw [hj]
    push_cast at h
    rcases min_cases (3 * vAdd w (algebraMap F L W.c₄)) (vAdd w (algebraMap F L W.Δ)) with h1 | h1 <;>
      rcases min_cases (0 : ℤ) (3 * vAdd w (algebraMap F L W.c₄) - vAdd w (algebraMap F L W.Δ))
        with h2 | h2 <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

end Arithmetic.Variants.ModularFormHeights
