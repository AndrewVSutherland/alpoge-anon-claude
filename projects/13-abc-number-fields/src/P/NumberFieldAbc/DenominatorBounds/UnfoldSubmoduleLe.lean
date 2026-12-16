import P.AbcPolynomialMethod.WittCoordinatePolynomials.PermEmpty

section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide
open Arithmetic Arithmetic.WittVectorMethod.Core MvPolynomial NumberField IsDedekindDomain

namespace OneLePowIffForallCongrRightTheory

theorem aIdentity_51 {L : Type} [Field L] {a b : L} (h : (a * b) ^ 2 = 1) : a = b⁻¹ ∨ a = -b⁻¹ := by
  rcases mul_self_eq_one_iff.1 ((sq (a * b)).symm.trans h) with h | h
  · exact .inl (eq_inv_of_mul_eq_one_left h)
  · exact .inr (neg_eq_iff_eq_neg.1 (eq_inv_of_mul_eq_one_left (by rw [neg_mul, h, neg_neg])))

theorem valuationAIdentityEq {L : Type} [Field L] [NumberField L] (w : PrImpl L) (q : ℕ) {a b : L}
    (h : (a * b) ^ 2 = 1) :
    pMemIdeal w q a = -pMemIdeal w q b := by
  have : w.valuation L a = (w.valuation L b)⁻¹ := by
    rcases aIdentity_51 h with rfl | rfl <;> simp
  rw [pMemIdeal, pMemIdeal, valuationIdentity, this, WithZero.log_inv, ← neg_div, valuationIdentity, valuationIdentity]
  push_cast
  rfl

theorem logIdentity_58 {L : Type} [Field L] (τ : L →+* ℂ) {a b : L} (h : (a * b) ^ 2 = 1) :
    Real.log ‖τ a‖ = -Real.log ‖τ b‖ := by
  rcases aIdentity_51 h with rfl | rfl <;> simp

theorem valuationIff_22 {L : Type} [Field L] [NumberField L] (w : PrImpl L) (y : L) {N : ℕ}
    (hN : N ≠ 0) :
    w.valuation L (y ^ N) = 1 ↔ w.valuation L y = 1 := by
  rw [map_pow]
  exact ⟨fun h => le_antisymm ((pow_le_one_iff hN).1 h.le) ((one_le_pow_iff hN).1 h.ge),
      fun h => by rw [h, one_pow]⟩

theorem powLeAdd {s b n c : ℕ} {J Y : ℝ} (hs : 0 < s) (hsbImpl : s ≤ b) (hc : c ≤ b)
    (hn : 2 * (n + 2) ≤ b)
    (hY : J / (n + 2) ≤ Y) (hJImpl : 100 * ((b : ℝ) + 1) ^ 5 ≤ J) : J / b ≤
        s * Y - 4 * (s + 1) * (c + 1) ^ 2 := by
  have b0Impl : (0 : ℝ) < b := Nat.cast_pos.2 (by omega)
  have J0Impl : 0 ≤ J := le_trans (by positivity) hJImpl
  have h1 : 2 * (J / b) ≤ J / (n + 2) := by
    rw [← mul_div_assoc, div_le_div_iff₀ b0Impl (by positivity)]
    have : (2 * (n + 2) : ℝ) ≤ b := by exact_mod_cast hn
    nlinarith
  have ContainsSpecialLinearPtsCondition : 0 ≤ Y := le_trans (by positivity) hY
  have h2 : Y ≤ s * Y := le_mul_of_one_le_left ContainsSpecialLinearPtsCondition (Nat.one_le_cast.2 hs)
  have h3 : 4 * ((s : ℝ) + 1) * (c + 1) ^ 2 ≤ 4 * (b + 1) * (b + 1) ^ 2 := by gcongr
  have h4 : 4 * ((b : ℝ) + 1) * (b + 1) ^ 2 ≤ J / b := by
    rw [le_div_iff₀ b0Impl]
    refine le_trans ?_ hJImpl
    have : (0 : ℝ) ≤ (b + 1) ^ 3 := by positivity
    nlinarith [mul_nonneg this (sq_nonneg (b : ℝ)), mul_nonneg this b0Impl.le]
  linarith

variable {d : ℕ} {G : ℕ → ℕ} {finrankBound_3 : ℕ → ℕ → ℕ} {F : Type} [Field F] [NumberField F] {x₀ : F}

theorem hNeBoundedDegree (hH : NumberFieldLmulCharpolyCondition_2 G) (hS : NumberFieldLmulCharpolyCondition_3 G) (hW : MvPolynomialCardCondition_4 d G finrankBound_3) (hP : NumberFieldIsGaloisCondition_2)
    (hF : NumberFieldIsPrimitiveRootCondition)
    (hd : Module.finrank ℚ F = d) (h0 : x₀ ≠ 0) (h1 : x₀ ≠ 1) {X b s r m n : ℕ}
    (S₀ : MvPolynomialSmallAevalIsLeftData X b s r (lmulCharpoly d x₀))
    (hsr : s + r = d) (hs : 0 < s) (hX : 2 ≤ X) (hb : d ≤ b) (hG : b ≤ G b) (hn : 2 * (n + 2) ≤ b)
    (hY : AbcStatement.ht x₀ / (n + 2) ≤ AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d)
    (hJImpl : 100 * ((G b : ℝ) + 1) ^ 5 ≤ AbcStatement.ht x₀) (hLogLeAbcStatement : Real.log X ≤ AbcStatement.ht x₀)
    (ht : finrankBound_3 (G b) m * Real.log X ≤ AbcStatement.ht x₀) :
    MvPolynomialAevalCondition_2 X (G b) S₀.imLmEqReLm ∨ ValuationSubmonoidCondition (G (G b)) m (AbcStatement.ht x₀) S₀.imLmEqReLm := by
  refine (hS X b s r d F x₀ S₀ hd hsr h0 h1 hX hb hs).imp_right ?_
  rintro ⟨L, _, _, _, σ, ζ, ϑ, g, A, S, 𝓜, hsmImpl, hat, hgen, hdetImpl, hfr⟩
  obtain ⟨w, H, τ, SubmoduleIndepCondition, hq, hi, -, hsum⟩ := hP L F σ x₀ ζ g A hd hgen hdetImpl
  choose β π hβ hph using fun q => hfr (H q) (hq q).2.1
  obtain ⟨βi, -, -, hGenIdentity⟩ := hfr SubmoduleIndepCondition hi
  refine hW s S 𝓜 X (G b) m _ _ L ϑ w β τ βi hs (by omega) (hb.trans hG) hX hsmImpl ht hat
    (hH X b s r d F x₀ S₀ hd hX hb hLogLeAbcStatement) (fun q => ⟨(hq q).1, fun hlt i h hh => ?_⟩) ?_
  · obtain ⟨γ, ρ, hγ, hact, permInProof_11⟩ := (hq q).2.2.2.2 (hat.card.trans_lt hlt)
    rw [hβ]
    have fix : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) ((H q (π q i)).val ζ fun i => σ i x₀) :=
      hF L ζ _ γ _ hgen.prim ((hq q).2.2.1 _) (by rwa [permInProof_11])
    exact (Subgroup.zpowers_le.2 fix (hγ.2 h hh) :)
  · have eps : ∀ q, 𝓜.inlEqOne Empty.elim S₀.imLmEqReLm ϑ (w q) (β q) =
        valuationInProof_6 ζ (fun i => σ i x₀) (w q) (H q) := fun q => by
      rw [ModelInProof.inlEqOne, valuationInProof_6]
      refine if_congr ?_ rfl rfl
      simp only [hβ, PermEquivPermData.val, valuationIff_22 _ _ d.factorial_ne_zero]
      exact (π q).forall_congr_right (q :=
          fun a => (w q).valuation L ((H q a).algebraMapIdentity ζ fun i => σ i x₀) = 1)
    simp only [fun q => valuationAIdentityEq (w q) (q : Nat.Primes) (hph q), eps, logIdentity_58 τ hGenIdentity,
        sub_neg_eq_add]
    exact (powLeAdd hs (by omega) hat.card (hn.trans hG) hY hJImpl).trans hsum

end OneLePowIffForallCongrRightTheory
open OneLePowIffForallCongrRightTheory

end Arithmetic.WittVectorMethod.NumberFieldSide

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.IntegerPointTransfer
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem depBound_5 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : submoduleDep p dep K ω γ ≤ submoduleDep p dep K ω γ' :=
  fun _ hQ => depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

theorem depMembership_2 {ω : ι → ℝ} {γ : ℝ} (h : 0 ≤ γ) : (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω γ := by
  have h0 : (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω 0 := by
    simpa using powMemDep (p := p) (ω := ω) (γ := 0) (Q := (0 : idealMvPowerSeries K dep)) (zero_mem _) 0
  exact depBound_5 h h0

theorem xMemMul {M M' N N' : Submodule K (idealMvPowerSeries K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : idealMvPowerSeries K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  (mul_le_mul' hM hN : M * N ≤ M' * N') hx

theorem depBound_8 {ω : ι → ℝ} (γ γ' : ℝ) :
    submoduleDep p dep K ω γ * submoduleDep p dep K ω γ' ≤ submoduleDep p dep K ω (γ + γ') :=
  Submodule.mul_le.2 fun _ hQ _ hR => mulMemDep hQ hR

theorem mulMemDep_2 {ω : ι → ℝ} {M : Submodule K (idealMvPowerSeries K dep)} {s t : ℝ} {x y : idealMvPowerSeries K dep}
    (hx : x ∈ M * submoduleDep p dep K ω s) (hy : y ∈ submoduleDep p dep K ω t) :
        x * y ∈ M * submoduleDep p dep K ω (s + t) := by
  have := Submodule.mul_mem_mul hx hy
  rw [mul_assoc M] at this
  exact xMemMul le_rfl (depBound_8 s t) this

theorem xMemDep {ω : ι → ℝ} {M M' : Submodule K (idealMvPowerSeries K dep)} {s s' : ℝ} {x : idealMvPowerSeries K dep}
    (hM : M ≤ M') (hs : s ≤ s') (hx : x ∈ M * submoduleDep p dep K ω s) : x ∈ M' * submoduleDep p dep K ω s' :=
  xMemMul hM (depBound_5 hs) hx

theorem xMemDep_2 {ω : ι → ℝ} {M : Submodule K (idealMvPowerSeries K dep)} {s : ℝ} (hs : 0 ≤ s)
    {x : idealMvPowerSeries K dep}
    (hx : x ∈ M) : x ∈ M * submoduleDep p dep K ω s := by
  have h := Submodule.mul_mem_mul hx (depMembership_2 (p := p) (dep := dep) (K := K) (ω := ω) hs)
  rwa [mul_one] at h

theorem yMemSubmodule_3 {N M : Submodule K (idealMvPowerSeries K dep)} (hNM : N ≤ M) {v a g Y : idealMvPowerSeries K dep}
    {k q s b : ℝ} (hvImpl : v - (1 + a * g) ∈ N * submoduleDep p dep K 1 k) (ha : a ∈ submoduleDep p dep K 1 1)
    (hY : Y ∈ submoduleDep p dep K 1 q) (hMulMemDep : g * Y ∈ M * submoduleDep p dep K 1 s) (hq : q ≤ b) (hs : s + 1 ≤ b)
    (hAddLeB : k + q ≤ b) : Y ∈ (Submodule.span K {v} ⊔ M) * submoduleDep p dep K 1 b := by
  have e : Y = v * Y - (g * Y) * a - (v - (1 + a * g)) * Y := by ring
  rw [e]
  refine sub_mem (sub_mem ?_ ?_) ?_
  · exact xMemMul le_sup_left (depBound_5 hq)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) hY)
  · exact xMemDep le_sup_right hs (mulMemDep_2 hMulMemDep ha)
  · exact xMemDep (hNM.trans le_sup_right) hAddLeB (mulMemDep_2 hvImpl hY)
end

section maximalIdealEqLog
variable {φ R : Type} [One R] (v : R) (u : φ → R) (f : φ)
end maximalIdealEqLog

theorem xMemArithmetic {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
    {r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
    {U : ℕ → φ → idealMvPowerSeries K fun _ : ι => n} {j : ℕ}
    {x : idealMvPowerSeries K fun _ : ι => n} (h1 : x ∈ submoduleDep p _ K 1 k) (h2 : x ∈ submoduleDep p _ K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ submoduleInProof_15 p K n k r ⊔ null p K n k r τ γ U j) * submoduleDep p _
        K 1 k) :
    x ∈ null p K n k r τ γ U (j + 1) := by
  rw [null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2
      ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem unfoldSubmoduleLe {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} {n k k' : ℕ}
    (hk : k ≤ k')
    (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)) : submoduleInProof_15 p K n k r ≤ submoduleInProof_15 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (depBound_5 (Nat.cast_le.2 hk)))

end Arithmetic.WittVectorMethod.IntegerPointTransfer

end

end
