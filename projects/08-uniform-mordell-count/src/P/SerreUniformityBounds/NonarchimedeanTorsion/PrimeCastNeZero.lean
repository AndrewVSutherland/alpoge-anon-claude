module
public import P.SerreUniformityBounds.NonarchimedeanTorsion.CorollariesCondition6
public import P.SerreUniformityBounds.NonarchimedeanTorsion.FinrankIdentity
public import P.SerreUniformityBounds.NonarchimedeanTorsion.FlatLeCard
public import P.SerreUniformityBounds.NonarchimedeanTorsion.AlgebraicClosureLeAlgebraMap

@[expose] public section

namespace Corollaries
namespace CorollariesCondition_170

open IsDedekindDomain NumberField WeierstrassCurve Module Matrix
open scoped Classical

private def dimInProof_4 {p : ℕ} (x y : Fin 2 → ZMod p) : ZMod p := x 0 * y 1 - x 1 * y 0

private theorem zModNatCastZmodSurjectiveEq {p : ℕ} [Fact p.Prime] (f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p))
    (k : ZMod p) (x : Fin 2 → ZMod p) : f (k • x) = k • f x := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective k
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]

private theorem dimIdentity_22 {p : ℕ} (t : ZMod p) (x y : Fin 2 → ZMod p)
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    dimInProof_4 (![x 0, t * x 1] ᵥ* M) (![y 0, t * y 1] ᵥ* M) = t * dimInProof_4 x y * M.det := by
  simp [dimInProof_4, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]; ring

private theorem exists_liftImpl {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G]
    (e₁ : (Fin 2 → ZMod p) →+ G) (h₁ : Function.Injective e₁)
    (h₁' : ∀ T : G, p • T = 0 → T ∈ e₁.range) (e₂ : (Fin 2 → ZMod p) →+ G) (φ : G →+ G) :
    ∃ f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p), ∀ a, e₁ (f a) = φ (e₂ a) := by
  have hmem : ∀ a, ∃ b, e₁ b = φ (e₂ a) := by
    intro a
    apply h₁'
    have : p • a = 0 := by funext i; simp
    rw [← map_nsmul, ← map_nsmul, this, map_zero, map_zero]
  choose g hg using hmem
  refine ⟨{ toFun := g, map_zero' := h₁ ?_, map_add' := fun a b => h₁ ?_ }, hg⟩
  · rw [hg, map_zero, map_zero, map_zero]
  · rw [hg, map_add e₂, map_add φ, map_add e₁, hg, hg]

private theorem existsEqOneOrSelfOfDvdDvdOfModEqZero (p : ℕ) (hp : p.Prime) (memComplSingletonIff : 20 ≤ p) :
    ∃ n s k, CorollariesCondition_3 p n s k := by
  have h2 : p % 2 = 1 := by
    by_contra h
    have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  unfold CorollariesCondition_3
  have h8Impl : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  have h3Impl : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h3Impl with h3Impl | h3Impl
  · rcases h8Impl with h8Impl | h8Impl | h8Impl | h8Impl
    · exact ⟨7, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨13, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨19, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨1, 17, 10, by omega, by omega, by omega⟩
  · rcases h8Impl with h8Impl | h8Impl | h8Impl | h8Impl
    · exact ⟨7, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨13, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨19, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨1, 1, 2, by omega, by omega, by omega⟩

section Loop

variable {K : Type} [Field K] (v : AbsoluteValue K ℝ) (addCasesSym : WeierstrassCurve K)

private theorem maxMinEqOne (h : CorollariesCondition_8 v addCasesSym) : maxMin v addCasesSym 0 = 1 := by
  have : √(v addCasesSym.b₈) ≤ 1 := Real.sqrt_le_one.mpr h.2.2.2.1.le
  simp [maxMin, this]

private theorem maxMinBound_5 (h : CorollariesCondition_8 v addCasesSym) (P : addCasesSym.toAffine.Point) :
    √(v addCasesSym.b₈) ≤ maxMin v addCasesSym P ∧ maxMin v addCasesSym P ≤ 1 ∧ 0 < maxMin v addCasesSym P := by
  have h8Impl : 0 < v addCasesSym.b₈ := (v.pos_iff).mpr h.2.2.2.2
  have hs : √(v addCasesSym.b₈) ≤ 1 := Real.sqrt_le_one.mpr h.2.2.2.1.le
  refine ⟨le_max_right _ _, max_le (min_le_right _ _) hs, ?_⟩
  exact (Real.sqrt_pos.mpr h8Impl).trans_le (le_max_right _ _)

variable (hL : AbsoluteValueWeierstrassCurve) (hvImpl : IsNonarchimedean v) (h : CorollariesCondition_8 v addCasesSym)
include hL hvImpl h

private theorem maxMinIdentity_5 (P Q : addCasesSym.toAffine.Point) (hQ : maxMin v addCasesSym Q = 1) :
    maxMin v addCasesSym (P + Q) = maxMin v addCasesSym P := by
  obtain ⟨hs, hs1, hs0⟩ := maxMinBound_5 v addCasesSym h P
  have hPowEqMatrix := hL K v addCasesSym hvImpl h P Q _ 1 rfl hQ.symm
  have h8Impl : v addCasesSym.b₈ / (maxMin v addCasesSym P * 1) ≤ maxMin v addCasesSym P * 1 := by
    rw [mul_one, div_le_iff₀ hs0]
    have := mul_le_mul hs hs (Real.sqrt_nonneg _) hs0.le
    rwa [Real.mul_self_sqrt (v.nonneg _)] at this
  rw [min_eq_left hs1, max_eq_right hs1, div_one, max_eq_left h8Impl, mul_one] at hPowEqMatrix
  have hm : maxMin v addCasesSym (P + Q) ∈
      ({maxMin v addCasesSym (P + Q), maxMin v addCasesSym (P - Q)} : Multiset ℝ) := by simp
  rw [hPowEqMatrix] at hm
  simpa using hm

private theorem affinePointEq (Q : addCasesSym.toAffine.Point) :
    maxMin v addCasesSym (-Q) = maxMin v addCasesSym Q := by
  obtain ⟨hs, hs1, hs0⟩ := maxMinBound_5 v addCasesSym h Q
  have hPowEqMatrix := hL K v addCasesSym hvImpl h 0 Q 1 _ (maxMinEqOne v addCasesSym h).symm rfl
  have h8Impl : v addCasesSym.b₈ / (1 * maxMin v addCasesSym Q) ≤ 1 * maxMin v addCasesSym Q := by
    rw [one_mul, div_le_iff₀ hs0]
    have := mul_le_mul hs hs (Real.sqrt_nonneg _) hs0.le
    rwa [Real.mul_self_sqrt (v.nonneg _)] at this
  rw [min_eq_right hs1, max_eq_left hs1, div_one, max_eq_left h8Impl, one_mul] at hPowEqMatrix
  have hm : maxMin v addCasesSym (0 - Q) ∈
      ({maxMin v addCasesSym (0 + Q), maxMin v addCasesSym (0 - Q)} : Multiset ℝ) := by simp
  rw [hPowEqMatrix] at hm
  simpa using hm

private theorem maxMinEqMax_2 (P Q : addCasesSym.toAffine.Point)
    (hPQ : maxMin v addCasesSym P = maxMin v addCasesSym Q) :
    maxMin v addCasesSym (P + Q) = 1 ∨ maxMin v addCasesSym (P - Q) = 1 := by
  obtain ⟨-, -, hs0⟩ := maxMinBound_5 v addCasesSym h P
  have hPowEqMatrix := hL K v addCasesSym hvImpl h P Q _ _ rfl rfl
  rw [← hPQ, min_self, max_self, div_self hs0.ne'] at hPowEqMatrix
  have hm : (1 : ℝ) ∈ ({1, max (maxMin v addCasesSym P * maxMin v addCasesSym P)
      (v addCasesSym.b₈ / (maxMin v addCasesSym P * maxMin v addCasesSym P))} : Multiset ℝ) := by simp
  rw [← hPowEqMatrix] at hm
  simp at hm
  rcases hm with hm | hm
  · exact Or.inl hm.symm
  · exact Or.inr hm.symm

end Loop

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem xRepIdentity (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : AlgebraMapCarrier W) :
    (pointsAlgebraicClosure W σ P).xRep 0 = σ (P.xRep 0) := by
  cases P with
  | zero =>
    rw [show (Affine.Point.zero : AlgebraMapCarrier W) = 0 from rfl, map_zero]
    simp
  | some h => simp [pointsAlgebraicClosure, WeierstrassCurve.Affine.Point.map_some]


private theorem existsZMod_8 {p : ℕ} [Fact p.Prime] (f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p))
    (hf : ∀ a, ∃ c : ZMod p, f a = c • a) : ∃ c : ZMod p, ∀ a, f a = c • a := by
  obtain ⟨c₀, h₀⟩ := hf ![1, 0]
  obtain ⟨c₁, h₁⟩ := hf ![0, 1]
  obtain ⟨c₂, h₂⟩ := hf (![1, 0] + ![0, 1])
  rw [map_add, h₀, h₁] at h₂
  have e₀ := congrFun h₂ 0
  have e₁ := congrFun h₂ 1
  simp at e₀ e₁
  refine ⟨c₀, fun a => ?_⟩
  have ha : a = a 0 • (![1, 0] : Fin 2 → ZMod p) + a 1 • ![0, 1] := by
    funext i; fin_cases i <;> simp
  rw [ha, map_add, zModNatCastZmodSurjectiveEq, zModNatCastZmodSurjectiveEq, h₀, h₁, e₀, e₁]
  funext i; fin_cases i <;> simp <;> ring

private theorem dimIdentity_36 {p : ℕ} (c : ZMod p) (x y : Fin 2 → ZMod p) :
    dimInProof_4 (c • x) (c • y) = c * c * dimInProof_4 x y := by
  simp [dimInProof_4]; ring

open ToNontriviallyNormedFieldZpowMulTheory ExistsVariableChangeOfJEqNodeTheory AddXSelfOfYNeDenDuplicationEqZeroTheory in
theorem primeCastNeZero_2 : CorollariesCondition_170 := by
  intro hL hVC hTB schemeInProof_20 argumentInProof_28 finrankInProof_25 hMod F _ _ W p K hΔ hp hPBound_4 hK valuationWithZero_4 complexInProof_16
  obtain ⟨w, hw, hwjImpl⟩ := valuationWithZero_4
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hVAddEqBy : 0 < vAdd w (p : F) := by
    have h1 : w.valuation F (p : F) ≠ 0 := by simpa using hp0
    have h2 := hw
    rw [← WithZero.exp_log h1, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h2
    unfold vAdd; omega
  have hj : vAdd w (jInv W) < 0 := by
    have h1 : w.valuation F (jInv W) ≠ 0 := fun h => by rw [h] at hwjImpl; exact absurd hwjImpl (by simp)
    have h2 := hwjImpl
    rw [← WithZero.exp_log h1, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h2
    unfold vAdd; omega
  have hFinrankLeFactorial : 0 < finrank F K := Module.finrank_pos
  have hHcoordEachIdentity : 0 < finrank ℚ F := Module.finrank_pos
  have he := vAddLeFinrank w p hp
  by_contra hcon
  push Not at hcon
  have hcon' : (12 : ℤ) * finrank F K * finrank ℚ F < p := by exact_mod_cast hcon
  obtain ⟨v, hvImpl, hFInProof_2, isDedekindDomainHeightOneSpectrum_8⟩ := finrankIdentity_51 w p hp hw
  set N : ℝ := (Ideal.absNorm w.asIdeal : ℝ) with hXIdentity_2
  have hN1 : 1 < N := by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm w
    rw [hXIdentity_2]; exact_mod_cast this
  have hj0 : jInv W ≠ 0 := by
    intro h; rw [h] at hj; simp [vAdd] at hj
  have hvj : v (algebraMap F _ (jInv W)) = N ^ (-vAdd w (jInv W)) := hFInProof_2 _ hj0
  have hvp : v (p : AlgebraicClosure F) = N ^ (-vAdd w (p : F)) := by
    rw [← hFInProof_2 _ hp0, map_natCast (algebraMap F (AlgebraicClosure F))]
  have hAlgebraMapEqOneLtZpow : 1 < v (algebraMap F _ (jInv W)) := by rw [hvj]; exact one_lt_zpow₀ hN1 (by omega)
  obtain ⟨submoduleInProof_24, primrecGtUnpair, r, hValueNonneg_26, hu2, elimNode, hMvPolynomialDistinct_5, e, heImpl⟩ := flatLeCard hVC v hvImpl W hΔ hAlgebraMapEqOneLtZpow
  have hoff : ∃ T : AlgebraMapCarrier submoduleInProof_24, p • T = 0 ∧
      maxMin v (submoduleInProof_24.baseChange (AlgebraicClosure F)) T ≠ 1 := by
    by_contra hallImpl
    push Not at hallImpl
    have h := algebraicClosureLeAlgebraMap hTB v hvImpl submoduleInProof_24 hValueNonneg_26 elimNode p (by omega) hallImpl
    have hValuationEqWithZero : v (algebraMap F (AlgebraicClosure F) submoduleInProof_24.Δ) = N ^ (vAdd w (jInv W)) := by
      rw [eq_inv_of_mul_eq_one_left hMvPolynomialDistinct_5, hvj, _root_.zpow_neg, inv_inv]
    rw [hvp, hValuationEqWithZero, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul,
      zpow_le_zpow_iff_right₀ hN1] at h
    have e1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have e2 : ((p ^ 2 - 1 : ℕ) : ℤ) = (p : ℤ) ^ 2 - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)]; simp
    push_cast [Nat.cast_mul, e1, e2] at h
    have hpos : (0 : ℤ) < (p : ℤ) - 1 := by have := hp.one_lt; omega
    have h3 : ((p : ℤ) ^ 2 - 1) * (-vAdd w (jInv W)) ≤ 12 * vAdd w (p : F) := by
      by_contra h4
      push Not at h4
      nlinarith
    have h5 : ((p : ℤ) ^ 2 - 1) ≤ ((p : ℤ) ^ 2 - 1) * (-vAdd w (jInv W)) := by
      have : (0 : ℤ) ≤ (p : ℤ) ^ 2 - 1 := by nlinarith
      nlinarith
    have h6Impl : (1 : ℤ) ≤ finrank F K := by exact_mod_cast hFinrankLeFactorial
    nlinarith
  obtain ⟨powerSeries, hPowerSeries_14, hT0Impl⟩ := hoff
  set addCasesSym := submoduleInProof_24.baseChange (AlgebraicClosure F) with maximalIdealValuation_2
  have hx : ∀ X : AlgebraMapCarrier W, X ≠ 0 → (e.symm X).xRep 0 =
      (X.xRep 0 - algebraMap F _ r) / algebraMap F _ primrecGtUnpair := by
    intro X hX
    have h := heImpl (e.symm X) (by simpa using hX)
    rw [e.apply_symm_apply] at h
    have hu : algebraMap F (AlgebraicClosure F) primrecGtUnpair ≠ 0 := by simpa using hu2
    rw [h]; field_simp; ring
  have hinv : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, (∀ y, v (σ y) = v y) →
      ∀ P, maxMin v addCasesSym (e.symm (pointsAlgebraicClosure W σ P)) = maxMin v addCasesSym (e.symm P) := by
    intro σ hσ P
    by_cases hP : P = 0
    · rw [hP, map_zero]
    have hCardIdentity_12 : pointsAlgebraicClosure W σ P ≠ 0 := by
      intro h
      apply hP
      cases P with
      | zero => rfl
      | some hP' => simp [pointsAlgebraicClosure, WeierstrassCurve.Affine.Point.map_some] at h
    have aevalInProof_84 : (e.symm (pointsAlgebraicClosure W σ P)).xRep 0 = σ ((e.symm P).xRep 0) := by
      rw [hx _ hCardIdentity_12, hx _ hP, xRepIdentity, map_div₀, map_sub, σ.commutes, σ.commutes]
    unfold maxMin
    rw [aevalInProof_84, hσ]
  obtain ⟨n, s, k, placeInProof_30⟩ := existsEqOneOrSelfOfDvdDvdOfModEqZero p hp hPBound_4
  obtain ⟨κ, hκ⟩ := argumentInProof_28 n placeInProof_30.1
  obtain ⟨ρ, hρ⟩ := finrankInProof_25 p (by omega)
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  let ι : AlgebraicClosure F →+* ℂ :=
    (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure F)).toRingHom
  have hc : ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
    intro h
    have hrel := congrArg (fun x => ι (algebraMap F (AlgebraicClosure F) x)) W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
    rw [h, sub_self, mul_eq_zero] at hrel
    rcases hrel with h' | h'
    · norm_num at h'
    · exact hΔ (by simpa using h')
  obtain ⟨τ, μ, -, hmodImpl, -⟩ := hMod _ _ hc
  obtain ⟨eg, pairIdentity, ζ, hbg, -, hζ, hact⟩ := schemeInProof_20 F W p n s k κ ρ ι τ μ hΔ (by omega) placeInProof_30 hκ hρ hmodImpl
  have rpowLeRpowOfExponentLe : ζ ^ p = 1 := by
    apply ι.injective
    rw [map_pow, hζ, ← AddChar.map_nsmul_eq_pow, map_one ι]
    simp
  have : NeZero p := ⟨hp.ne_zero⟩
  have hζ1 : ζ ≠ 1 := by
    intro h
    have h' := hζ
    rw [h, map_one, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at h'
    exact one_ne_zero (ZMod.injective_stdAddChar h').symm
  let S : AddSubgroup (Fin 2 → ZMod p) :=
    { carrier := {a | maxMin v addCasesSym (e.symm (eg a)) = 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *
        rw [maxMinIdentity_5 v addCasesSym hL hvImpl elimNode _ _ hb, ha]
      zero_mem' := by simp [maxMinEqOne v addCasesSym elimNode]
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq, map_neg] at *
        rw [affinePointEq v addCasesSym hL hvImpl elimNode, ha] }
  have hmemS : ∀ a, a ∈ S ↔ maxMin v addCasesSym (e.symm (eg a)) = 1 := fun a => Iff.rfl
  obtain ⟨a₀, ha₀⟩ := hbg.2 (e powerSeries) (by rw [← map_nsmul, hPowerSeries_14, map_zero])
  have hByIdentity_733 : a₀ ∉ S := by
    rw [hmemS, ha₀, e.symm_apply_apply]
    exact hT0Impl
  have hsmImpl : ∀ (c : ZMod p) (a : Fin 2 → ZMod p), a ∈ S → c • a ∈ S := by
    intro c a ha
    obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective c
    rw [Nat.cast_smul_eq_nsmul]; exact S.nsmul_mem ha m
  have hfix : ∀ σ ∈ K.fixingSubgroup, (∀ y, v (σ y) = v y) → σ ζ = ζ := by
    intro σ hRingHomIdentity_4 hσ
    obtain ⟨t, g, hDim, hg, -⟩ := hact σ
    obtain ⟨f, hf⟩ := exists_liftImpl eg hbg.1 hbg.2 eg (pointsAlgebraicClosure W σ)
    have hLogBound_36 : ∀ a, ∃ c : ZMod p, f a = c • a := by
      intro a
      have hpa : p • eg a = 0 := by
        rw [← map_nsmul]
        have : p • a = 0 := by funext i; simp
        rw [this, map_zero]
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (complexInProof_16 σ hRingHomIdentity_4 (eg a) hpa)
      refine ⟨(m : ZMod p), hbg.1 ?_⟩
      rw [hf, ← hm, Int.cast_smul_eq_zsmul, map_zsmul]
    obtain ⟨c, hc⟩ := existsZMod_8 f hLogBound_36
    have hpmImpl : (c - 1) • a₀ ∈ S ∨ (c + 1) • a₀ ∈ S := by
      have heq : maxMin v addCasesSym (e.symm (eg (f a₀))) =
          maxMin v addCasesSym (e.symm (eg a₀)) := by
        rw [hf, hinv σ hσ]
      rcases maxMinEqMax_2 v addCasesSym hL hvImpl elimNode _ _ heq with h1 | h1
      · right
        rw [hmemS, add_smul, one_smul, ← hc, map_add, map_add]
        exact h1
      · left
        rw [hmemS, sub_smul, one_smul, ← hc, map_sub, map_sub]
        exact h1
    have hc1 : c = 1 ∨ c = -1 := by
      rcases hpmImpl with h | h
      · left
        by_contra h1
        apply hByIdentity_733
        have := hsmImpl (c - 1)⁻¹ _ h
        rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr h1), one_smul] at this
      · right
        by_contra h1
        apply hByIdentity_733
        have h2 : c + 1 ≠ 0 := fun h3 => h1 (eq_neg_of_add_eq_zero_left h3)
        have := hsmImpl (c + 1)⁻¹ _ h
        rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at this
    have hfg : ∀ a, f a = ![a 0, t * a 1] ᵥ* g.1 := by
      intro a
      apply hbg.1
      rw [hf, hg]
    have ht : c * c = t := by
      have h1 := dimIdentity_22 t ![1, 0] ![0, 1] g.1
      rw [← hfg, ← hfg, hc, hc, dimIdentity_36, Matrix.SpecialLinearGroup.det_coe] at h1
      simpa [dimInProof_4] using h1
    have ht1Impl : t = 1 := by
      rw [← ht]; rcases hc1 with h | h <;> simp [h]
    rw [hDim, ht1Impl, ZMod.val_one, pow_one]
  have h1 := isDedekindDomainHeightOneSpectrum_8 K hK ζ rpowLeRpowOfExponentLe hζ1 hfix
  have h6Impl : (1 : ℤ) ≤ finrank F K := by exact_mod_cast hFinrankLeFactorial
  have h7 : (1 : ℤ) ≤ finrank ℚ F := by exact_mod_cast hHcoordEachIdentity
  nlinarith

end CorollariesCondition_170
end Corollaries
