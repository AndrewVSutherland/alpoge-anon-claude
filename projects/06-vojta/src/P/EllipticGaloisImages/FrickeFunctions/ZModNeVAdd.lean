module
public import P.EllipticGaloisImages.FrickeFunctions.IsInertiaAt
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition
public import P.EllipticGaloisImages.QExpansionPrinciple.IdealHasSumCondition
public import P.EllipticGaloisImages.TateParameters.VAddIdentity
public import P.EllipticGaloisImages.FrickeFunctions.SubPos
import Mathlib.NumberTheory.RamificationInertia.Valuation

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField UpperHalfPlane Matrix
open scoped MatrixGroups

section Helpers

private theorem addEqT {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {x u E R : Ω} {t Λ : ℝ} (ht : 0 < t) (hx : ν x = t) (hu : ν u = 0)
    (hR : ((2 * t : ℝ) : WithTop ℝ) ≤ ν R) (hE : ((Λ : ℝ) : WithTop ℝ) ≤ ν E) (hΛ : t < Λ) :
    ν (u * x + (E + R)) = t := by
  have tendstoAtTop_26 : ν (u * x) = t := by rw [ν.map_mul, hu, hx, zero_add]
  have h1 : ((t : ℝ) : WithTop ℝ) < Λ := WithTop.coe_lt_coe.2 hΛ
  have h2 : ((t : ℝ) : WithTop ℝ) < ((2 * t : ℝ) : WithTop ℝ) := WithTop.coe_lt_coe.2 (by linarith)
  rw [ν.map_add_eq_of_lt_left, tendstoAtTop_26]
  rw [tendstoAtTop_26]
  exact lt_of_lt_of_le (lt_min (lt_of_lt_of_le h1 hE) (lt_of_lt_of_le h2 hR)) (ν.map_add E R)

private theorem valueNonneg_174 {K : Type} [Field K] (ν : AddValuation K (WithTop ℝ)) (n : ℕ) :
    0 ≤ ν (n : K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact le_trans (le_min ih (by simp)) (ν.map_add _ _)

private theorem valueNonneg_194 {K : Type} [Field K] (ν : AddValuation K (WithTop ℝ)) (n : ℤ) :
    0 ≤ ν (n : K) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using valueNonneg_174 ν m
  · simpa [ν.map_neg] using valueNonneg_174 ν m

private theorem vEqZero_10 {K : Type} [Field K] (ν : AddValuation K (WithTop ℝ)) {a b : K}
    (ha : 0 ≤ ν a) (hb : 0 ≤ ν b) (h : ν (a * b) = 0) : ν a = 0 := by
  rw [ν.map_mul] at h
  exact le_antisymm (calc ν a ≤ ν a + ν b := le_add_of_nonneg_right hb
    _ = 0 := h) ha

private theorem existsSubring_15 {L : Type} [Field L] {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (ν : AddValuation L (WithTop ℝ)) :
    ∃ κ : subringInProof_6 p →+* L, (∀ z, ι (κ z) = z) ∧ ∀ z, 0 ≤ ν (κ z) := by
  have hpp : p.Prime := Fact.out
  have hXInProof : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  obtain ⟨i, -, hi⟩ := (hζ.map_of_injective ι.injective).eq_pow_of_pow_eq_one hXInProof
  have hle : subringInProof_6 p ≤ ι.range := by
    refine (Subring.closure_le).2 ?_
    rintro _ rfl
    exact ⟨ζ ^ i, by rw [map_pow, hi]⟩
  let e : L ≃+* ι.range := RingEquiv.ofBijective ι.rangeRestrict
    ⟨fun a b h => ι.injective (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩
  have hAlgebraMapEqMulPow : ∀ y : ι.range, ι (e.symm y) = y := fun y => by
    have h := congrArg Subtype.val (e.apply_symm_apply y)
    exact h
  refine ⟨e.symm.toRingHom.comp (Subring.inclusion hle), fun z => hAlgebraMapEqMulPow _, fun z => ?_⟩
  have key : ∀ c (hc : c ∈ subringInProof_6 p), ∀ y : L, ι y = c → 0 ≤ ν y := by
    intro c hc
    induction hc using Subring.closure_induction with
    | mem c hc =>
      intro y hy
      rw [Set.mem_singleton_iff] at hc
      have hyp : y ^ p = 1 := ι.injective (by rw [map_pow, hy, hc, hXInProof, map_one])
      have hy0 : y ≠ 0 := by
        rintro rfl
        rw [zero_pow hpp.ne_zero] at hyp
        exact zero_ne_one hyp
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 ((ν.ne_top_iff).2 hy0)
      have h := ν.map_pow y p
      rw [hyp, ν.map_one, ← hr, ← WithTop.coe_nsmul] at h
      have hr0 : p • r = 0 := by exact_mod_cast h.symm
      rw [nsmul_eq_mul, mul_eq_zero] at hr0
      rcases hr0 with h0 | h0
      · exact absurd (by exact_mod_cast h0) hpp.ne_zero
      · rw [← hr, h0]
        rfl
    | zero =>
      intro y hy
      rw [ι.injective (by rw [hy, map_zero] : ι y = ι 0), ν.map_zero]
      exact le_top
    | one =>
      intro y hy
      rw [ι.injective (by rw [hy, map_one] : ι y = ι 1), ν.map_one]
    | add c₁ c₂ hc₁ hc₂ ih₁ ih₂ =>
      intro y hy
      obtain ⟨y₁, hy₁⟩ := hle hc₁
      obtain ⟨y₂, hy₂⟩ := hle hc₂
      rw [ι.injective (by rw [hy, map_add, hy₁, hy₂] : ι y = ι (y₁ + y₂))]
      exact le_trans (le_min (ih₁ y₁ hy₁) (ih₂ y₂ hy₂)) (ν.map_add _ _)
    | neg c hc ih =>
      intro y hy
      obtain ⟨y₁, hy₁⟩ := hle hc
      rw [ι.injective (by rw [hy, map_neg, hy₁] : ι y = ι (-y₁)), ν.map_neg]
      exact ih y₁ hy₁
    | mul c₁ c₂ hc₁ hc₂ ih₁ ih₂ =>
      intro y hy
      obtain ⟨y₁, hy₁⟩ := hle hc₁
      obtain ⟨y₂, hy₂⟩ := hle hc₂
      rw [ι.injective (by rw [hy, map_mul, hy₁, hy₂] : ι y = ι (y₁ * y₂)), ν.map_mul]
      exact add_nonneg (ih₁ y₁ hy₁) (ih₂ y₂ hy₂)
  exact key z z.2 _ (hAlgebraMapEqMulPow _)

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private theorem vAddIdentity {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : AsIdealComapCondition w v) (x : F) :
    vAdd w (algebraMap F L x) = asIdealRamificationIdx (F := F) w * vAdd v x := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hwv.symm⟩
  have h := HeightOneSpectrum.valuation_liesOver L v w x
  rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot] at h
  unfold vAdd asIdealRamificationIdx
  rw [← h, WithZero.log_pow]
  rw [nsmul_eq_mul]
  ring

theorem zModNeVAdd
    (withTopInProof_6 : PrimeZModCondition_2) (withTopInProof_5 : PrimeZModCondition) (evalInProof_32 : PrimeZModCondition_5) (extInProof_6 : PrimeZModCondition_4)
    (hBallMembership_2 : PrimeZModCondition_3) (withTopInProof_4 : SubringMulActionCondition) (hgateInProof : PrimeMatrixCondition_2) (withTopInProof_7 : CorollariesCondition)
    (hXMemO : AnalyticOrderAtOfComplexCondition) (hJImpl : PeriodPairCondition) (withTopInProof_8 : PrimeZModCondition_7) (hVarsSubsetV : ValuationPolynomialCondition)
    (hQ1Impl : IdealHasSumCondition_2) (hAddLeS : IdealEquivCondition) (hQ2Impl : IdealHasSumCondition)
    [FiniteDimensional F L] [IsGalois F L] {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 37 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : NumberFieldMvPolynomialCondition F L W p ι ζ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : AsIdealComapCondition w v)
    (hValuationEqOne_2 : vAdd v (6 * p : F) = 0) (hvImpl : 0 < -vAdd v (jInv W) ∧ -vAdd v (jInv W) < p) :
    ∃ a b : Fin 2 → ZMod p, a ≠ 0 ∧ b ≠ 0 ∧
      (p : ℤ) * vAdd w (algebraMapXRep P.e 0 a - algebraMapXRep P.e 0 b) =
        (p - 1) * vAdd w (algebraMap F L (jInv W)) := by
  have hpp : p.Prime := Fact.out
  have : Fact (1 < p) := ⟨hpp.one_lt⟩
  have hN : 0 < asIdealRamificationIdx (F := F) w := w.asIdeal.ramificationIdx_pos (𝓞 F)
  have h1 : IsInertiaAtImpl w (1 : L ≃ₐ[F] L) := fun x _ => by
    simp only [AlgEquiv.one_apply, sub_self, map_zero]
    exact zero_lt_one
  obtain ⟨Ω, _, _, _, ν, -, hν, -⟩ := subPos h1
  set ν' : AddValuation L (WithTop ℝ) := ν.comap (algebraMap L Ω) with hν'
  have hAlgebraMapIdentity_134 : ∀ y, ν' y = ν (algebraMap L Ω y) := fun y => rfl
  have vAdd_7 : vAdd w (6 * p : L) = 0 := by
    have h := vAddIdentity hwv (6 * p : F)
    rw [map_mul, map_ofNat, map_natCast, hValuationEqOne_2, mul_zero] at h
    exact h
  have hpL : (p : L) ≠ 0 := Nat.cast_ne_zero.2 hpp.ne_zero
  have valuationInProof_87 : ν' (6 * p : L) = 0 := by
    rw [hAlgebraMapIdentity_134, hν _ (mul_ne_zero (by norm_num) hpL), vAdd_7]
    simp
  have h2 : ν' (2 : L) = 0 := by
    refine vEqZero_10 ν' (by exact_mod_cast valueNonneg_174 ν' 2)
      (by exact_mod_cast valueNonneg_174 ν' (3 * p)) ?_
    rw [← valuationInProof_87]
    congr 1
    push_cast
    ring
  have hpvImpl : ν' (p : L) = 0 := by
    refine vEqZero_10 ν' (valueNonneg_174 ν' p) (by exact_mod_cast valueNonneg_174 ν' 6) ?_
    rw [← valuationInProof_87]
    congr 1
    ring
  have hMulIdentity_136 : ν' (12 * p : L) = 0 := by
    rw [show (12 * p : L) = 2 * (6 * p) by ring, ν'.map_mul, h2, valuationInProof_87, zero_add]
  obtain ⟨κ, hκ, hκν⟩ := existsSubring_15 (ι := ι) hζ ν'
  set hZeroGe_5 : ℂ := ZMod.stdAddChar (1 : ZMod p) with hXInProof
  have hSubringIdentity_13 : hZeroGe_5 ∈ subringInProof_6 p := Subring.subset_closure (Set.mem_singleton _)
  set z₁ : subringInProof_6 p := ⟨hZeroGe_5, hSubringIdentity_13⟩ with hz₁
  set η : L := κ z₁ with hη
  have hWithTop_4 : ι η = hZeroGe_5 := hκ z₁
  have hPowIdentity_245 : hZeroGe_5 ^ p = 1 := by
    rw [hXInProof, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  have hWithTop_2 : hZeroGe_5 ≠ 1 := by
    rw [hXInProof, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))]
    exact fun h => one_ne_zero (ZMod.injective_stdAddChar h)
  have hPowEqInjective : η ^ p = 1 := ι.injective (by rw [map_pow, hWithTop_4, hPowIdentity_245, map_one])
  have hOneBound_22 : 1 - η ≠ 0 := fun h => hWithTop_2 (by rw [← hWithTop_4, ← sub_eq_zero.1 h, map_one])
  have hsum : ∑ k ∈ Finset.range p, η ^ k = 0 := by
    have h := mul_neg_geom_sum η p
    rw [hPowEqInjective, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_left hOneBound_22
  have hRangeIdentity_18 : (1 - η) * ∑ k ∈ Finset.range p, ∑ j ∈ Finset.range k, η ^ j = p := by
    rw [Finset.mul_sum]
    simp_rw [mul_neg_geom_sum]
    rw [Finset.sum_sub_distrib, hsum]
    simp
  have hWithTop : 0 ≤ ν' η := hκν z₁
  have hSubIdentity_18 : ν' (1 - η) = 0 := by
    refine vEqZero_10 ν' (le_trans (le_min (by simp) hWithTop) (ν'.map_sub _ _))
      ?_ (by rw [hRangeIdentity_18, hpvImpl])
    refine ν'.map_le_sum fun k _ => ν'.map_le_sum fun j _ => ?_
    rw [ν'.map_pow]
    exact nsmul_nonneg hWithTop j
  obtain ⟨c, hc0, hcd, hL⟩ := withTopInProof_8 p (by omega)
  have hAddIdentity_25 : ν' (c : L) = 0 := by
    obtain ⟨d₀, hd₀⟩ := hcd
    refine vEqZero_10 ν' (valueNonneg_194 ν' c) (valueNonneg_194 ν' d₀) ?_
    rw [← Int.cast_mul, ← hd₀]
    push_cast
    exact hMulIdentity_136
  set t : ℝ := (asIdealRamificationIdx (F := F) w : ℝ) * ((-vAdd v (jInv W) : ℤ) : ℝ) / p with ht
  have htposImpl : 0 < t := div_pos (mul_pos (by exact_mod_cast hN) (Int.cast_pos.2 hvImpl.1))
    (by exact_mod_cast hpp.pos)
  obtain ⟨-, x, g, -, -, hMulLeSub, hM⟩ := vAddIdentity_6 withTopInProof_6 withTopInProof_5 evalInProof_32 extInProof_6 hBallMembership_2 withTopInProof_4 hgateInProof withTopInProof_7 hXMemO hJImpl
    hVarsSubsetV hQ1Impl hAddLeS hQ2Impl hΔ hp hζ P hwv hValuationEqOne_2 hvImpl.1 ν hν κ hκ (t + 1)
  have hmapImpl : ∀ M : Matrix (Fin 2) (Fin 2) ℤ,
      M.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix M := fun M => rfl
  have hPlaceIdentity_4 : (g.1.map ((↑) : ℤ → ZMod p)) * ((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)) = 1 := by
    rw [hmapImpl, hmapImpl, ← map_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, map_one]
  have hback : ∀ a₀ : Fin 2 → ZMod p, (g.1.map ((↑) : ℤ → ZMod p)).mulVec
      (((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a₀) = a₀ := fun a₀ => by
    rw [Matrix.mulVec_mulVec, hPlaceIdentity_4, Matrix.one_mulVec]
  have hNeInProof : ∀ s : ZMod p, (((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec ![s, -1]) ≠ 0 := by
    intro s h
    have h' := hback ![s, -1]
    rw [h, Matrix.mulVec_zero] at h'
    exact (neg_ne_zero.2 (one_ne_zero : (1 : ZMod p) ≠ 0)) (by simpa using (congrFun h' 1).symm)
  have hne' : ∀ s : ZMod p, (![s, -1] : Fin 2 → ZMod p) ≠ 0 := fun s h => by
    simpa using congrFun h 1
  set a := ((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec ![0, -1] with ha
  set b := ((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec ![1, -1] with hb
  obtain ⟨β, hβ, hNotMemEraseIdentity⟩ := withTopInProof_5 0 p ![0, -1] (hne' 0)
  obtain ⟨β', hβ', hHne⟩ := withTopInProof_5 0 p ![1, -1] (hne' 1)
  obtain ⟨hL0Impl, hL1Impl⟩ := hL 0 1 β β' hNotMemEraseIdentity hHne
  set B : ℕ → subringInProof_6 p := fun i => ⟨β i, hβ i⟩ with hB
  set B' : ℕ → subringInProof_6 p := fun i => ⟨β' i, hβ' i⟩ with hB'
  obtain ⟨D₁, hPowBound_73⟩ := hM 0 a B (hNeInProof 0) (by rw [hback]; exact hNotMemEraseIdentity)
  obtain ⟨D₂, hPowBound_75⟩ := hM 0 b B' (hNeInProof 1) (by rw [hback]; exact hHne)
  set m := max D₁ D₂ with hm
  have hCoeffMemExpBound := hPowBound_73 (m + 1) (by omega)
  have monicInProof_35 := hPowBound_75 (m + 1) (by omega)
  have hB0 : B 0 - B' 0 = 0 := by
    rw [sub_eq_zero]
    exact Subtype.ext hL0Impl
  have hB1 : B 1 - B' 1 = (c : subringInProof_6 p) * (1 - z₁) := by
    apply Subtype.ext
    simp only [B, B', z₁, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, OneMemClass.coe_one,
      SubringClass.coe_intCast]
    rw [hL1Impl, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one]
    rfl
  set f : ℕ → Ω := fun i => algebraMap L Ω (κ (B i - B' i)) * x ^ i with hf
  set u : Ω := algebraMap L Ω (κ (B 1 - B' 1)) with hu
  set R : Ω := ∑ i ∈ Finset.range m, f (i + 1 + 1) with hR
  have hsplit : ∑ i ∈ Finset.range (m + 1 + 1), f i = u * x + R := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [f, hB0, map_zero, zero_mul, add_zero, zero_add, pow_one]
    ring
  set d : L := algebraMapXRep P.e 0 a - algebraMapXRep P.e 0 b with hd
  have hwmImpl : (corollariesInProof_2 0 p : L) = 12 * p := by simp [corollariesInProof_2]
  have hidImpl : algebraMap L Ω ((corollariesInProof_2 0 p : L) * d) * x ^ p =
      u * x + ((algebraMap L Ω ((corollariesInProof_2 0 p : L) * algebraMapXRep P.e 0 a) * x ^ p -
        ∑ i ∈ Finset.range (m + 1 + 1), algebraMap L Ω (κ (B i)) * x ^ i) -
        (algebraMap L Ω ((corollariesInProof_2 0 p : L) * algebraMapXRep P.e 0 b) * x ^ p -
        ∑ i ∈ Finset.range (m + 1 + 1), algebraMap L Ω (κ (B' i)) * x ^ i) + R) := by
    rw [← add_assoc, add_comm (u * x), add_assoc, ← hsplit]
    simp only [f, map_sub, sub_mul, Finset.sum_sub_distrib, hd, mul_sub]
    ring
  have hR2Impl : ((2 * t : ℝ) : WithTop ℝ) ≤ ν R := by
    refine ν.map_le_sum fun i _ => ?_
    simp only [f]
    rw [ν.map_mul, ν.map_pow, hMulLeSub, ← WithTop.coe_nsmul, nsmul_eq_mul]
    calc ((2 * t : ℝ) : WithTop ℝ) ≤ (((i + 1 + 1 : ℕ) : ℝ) * t : ℝ) := by
          refine WithTop.coe_le_coe.2 ?_
          push_cast
          nlinarith
      _ ≤ _ := le_add_of_nonneg_left (hκν _)
  have hLe_102 := ν.map_le_sub hCoeffMemExpBound monicInProof_35
  have hWithTop_3 : ν u = 0 := by
    rw [hu, ← hAlgebraMapIdentity_134, hB1, map_mul, map_intCast, map_sub, map_one, ν'.map_mul, hAddIdentity_25, zero_add]
    exact hSubIdentity_18
  have hvalImpl := addEqT ν htposImpl hMulLeSub hWithTop_3 hR2Impl hLe_102 (by linarith : t < t + 1)
  rw [← hidImpl, ν.map_mul, ν.map_pow, hMulLeSub, ← hAlgebraMapIdentity_134, ν'.map_mul, hwmImpl, hMulIdentity_136, zero_add] at hvalImpl
  have hd0Impl : d ≠ 0 := by
    rintro h0
    rw [h0, ν'.map_zero, WithTop.top_add] at hvalImpl
    exact WithTop.top_ne_coe hvalImpl
  rw [hAlgebraMapIdentity_134, hν d hd0Impl, ← WithTop.coe_nsmul, ← WithTop.coe_add] at hvalImpl
  have hRealEqTrue : (vAdd w d : ℝ) + p * t = t := by
    have := WithTop.coe_inj.1 hvalImpl
    rwa [nsmul_eq_mul] at this
  refine ⟨a, b, hNeInProof 0, hNeInProof 1, ?_⟩
  rw [vAddIdentity hwv]
  have hValueEqZero_17 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hpp.ne_zero
  have h3 : t * p = (asIdealRamificationIdx (F := F) w : ℝ) * ((-vAdd v (jInv W) : ℤ) : ℝ) := by
    rw [ht]
    field_simp
  have key : (p : ℝ) * (vAdd w d : ℝ) =
      ((p : ℝ) - 1) * ((asIdealRamificationIdx (F := F) w : ℝ) * (vAdd v (jInv W) : ℝ)) := by
    push_cast at h3
    linear_combination (p : ℝ) * hRealEqTrue - ((p : ℝ) - 1) * h3
  exact_mod_cast key

end Corollaries
