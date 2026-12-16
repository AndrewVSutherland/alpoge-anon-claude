module
public import P.SerreUniformityBounds.NonarchimedeanTorsion.CorollariesCondition2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped Classical

private lemma oneBound_363 {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (hvImpl : IsNonarchimedean v) (n : ℕ) : v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (hvImpl _ _).trans (max_le ih (by simp))

private lemma addIdentity_1042 {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (hvImpl : IsNonarchimedean v) {a b : K} (h : v b < v a) : v (a + b) = v a := by
  refine le_antisymm ((hvImpl a b).trans (max_le le_rfl h.le)) ?_
  have h1 := hvImpl (a + b) (-b)
  rw [add_neg_cancel_right, AbsoluteValue.map_neg] at h1
  rcases le_max_iff.mp h1 with h2 | h2
  · exact h2
  · exact absurd h2 (not_le.mpr h)

private lemma baseChangeEqAlgebraMap_5 {F K : Type} [Field F] [Field K] [Algebra F K] (j : F) :
    (weierstrassCurve_7 j).baseChange K = weierstrassCurve_7 (algebraMap F K j) := by
  ext <;> simp [weierstrassCurve_7, WeierstrassCurve.baseChange, map_div₀, map_ofNat]

private lemma subEqAddNegAddIdentityEq {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (hvImpl : IsNonarchimedean v) {t : K} (ht : 1 < v t) :
    CorollariesCondition_8 v (weierstrassCurve_7 t) ∧ v (weierstrassCurve_7 t).b₈ = (v t)⁻¹ := by
  have hd : v (t - 1728) = v t := by
    rw [sub_eq_add_neg]
    refine addIdentity_1042 hvImpl ?_
    rw [AbsoluteValue.map_neg]
    exact lt_of_le_of_lt (by exact_mod_cast oneBound_363 hvImpl 1728) ht
  have hvt : 0 < v t := one_pos.trans ht
  have hd0Impl : t - 1728 ≠ 0 := by
    intro h
    rw [h, map_zero] at hd
    exact hvt.ne hd
  have hd' : v (t - 1728 + 1296) = v t := by
    rw [addIdentity_1042 hvImpl, hd]
    rw [hd]
    exact lt_of_le_of_lt (by exact_mod_cast oneBound_363 hvImpl 1296) ht
  have hNormLtOne_3 : (weierstrassCurve_7 t).b₈ = -(t - 1728 + 1296) / (t - 1728) ^ 2 := by
    simp only [weierstrassCurve_7, WeierstrassCurve.b₈]
    field_simp
    ring
  have hWeierstrassCurveIdentity_3 : v (weierstrassCurve_7 t).b₈ = (v t)⁻¹ := by
    rw [hNormLtOne_3, map_div₀, AbsoluteValue.map_neg, map_pow, hd', hd]
    field_simp
  have hLamIdentity_7 : v (72 : K) ≤ 1 := by exact_mod_cast oneBound_363 hvImpl 72
  have h4 : v (4 : K) ≤ 1 := by exact_mod_cast oneBound_363 hvImpl 4
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hWeierstrassCurveIdentity_3⟩
  · simp [weierstrassCurve_7, WeierstrassCurve.b₂]
  · have : (weierstrassCurve_7 t).b₄ = -72 / (t - 1728) := by
      simp only [weierstrassCurve_7, WeierstrassCurve.b₄]
      ring
    rw [this, map_div₀, AbsoluteValue.map_neg, hd, hWeierstrassCurveIdentity_3, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hvt.le) hLamIdentity_7
  · have : (weierstrassCurve_7 t).b₆ = -4 / (t - 1728) := by
      simp only [weierstrassCurve_7, WeierstrassCurve.b₆]
      ring
    rw [this, map_div₀, AbsoluteValue.map_neg, hd, hWeierstrassCurveIdentity_3, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hvt.le) h4
  · rw [hWeierstrassCurveIdentity_3]
    exact inv_lt_one_of_one_lt₀ ht
  · intro h
    rw [h, map_zero] at hWeierstrassCurveIdentity_3
    exact (inv_pos.mpr hvt).ne hWeierstrassCurveIdentity_3

private lemma maxMinIdentity_7 {F : Type} [Field F] (W : WeierstrassCurve F)
    (v : AbsoluteValue (AlgebraicClosure F) ℝ) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (hσ : ∀ x, v (σ x) = v x) (Q : AlgebraMapCarrier W) :
    maxMin v (W.baseChange (AlgebraicClosure F)) (pointsAlgebraicClosure W σ Q) =
      maxMin v (W.baseChange (AlgebraicClosure F)) Q := by
  cases Q with
  | zero => rfl
  | some x y h =>
    simp only [maxMin, pointsAlgebraicClosure, Affine.Point.map_some, Affine.Point.xRep_some]
    simp [hσ]

private lemma maxMinIdentity_8 {K : Type} [Field K] (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K) {s : ℤ} (hs : s = 1 ∨ s = -1) (P : W.toAffine.Point) :
    maxMin v W (s • P) = maxMin v W P := by
  rcases hs with rfl | rfl
  · rw [one_smul]
  · simp [maxMin]

private lemma zModEqAdd_18 {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (G : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p)) (u : Fin 2 → ZMod p)
    (h : ∀ a, (∃ c : ZMod p, G a - a = c • u) ∨ ∃ c : ZMod p, G a + a = c • u) :
    ∃ s : ZMod p, (s = 1 ∨ s = -1) ∧ ∀ a, ∃ c : ZMod p, G a = s • a + c • u := by
  set S := Submodule.span (ZMod p) {u}
  have hmem : ∀ x, x ∈ S ↔ ∃ c : ZMod p, x = c • u := fun x => by
    rw [Submodule.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
  have h' : ∀ a, G a - a ∈ S ∨ G a + a ∈ S := fun a => by
    rcases h a with hc | hc
    · exact Or.inl ((hmem _).2 hc)
    · exact Or.inr ((hmem _).2 hc)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have addSubgroupMembership_6 : ∀ x, (2 : ZMod p) • x ∈ S → x ∈ S := fun x hx => by
    have := S.smul_mem (2 : ZMod p)⁻¹ hx
    rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at this
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ ∉ S := by
    by_contra hallImpl
    push Not at hallImpl
    obtain ⟨c₀, h₀⟩ := (hmem _).1 (hallImpl (Pi.single 0 1))
    obtain ⟨c₁, h₁⟩ := (hmem _).1 (hallImpl (Pi.single 1 1))
    have mulIdentity_22 := congrFun h₀ 0
    have hPermIdentity := congrFun h₀ 1
    have e11 := congrFun h₁ 1
    simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul] at mulIdentity_22 hPermIdentity e11
    rw [Pi.single_eq_of_ne (by decide)] at hPermIdentity
    have hc₀ : c₀ ≠ 0 := by
      rintro rfl
      simp at mulIdentity_22
    have hu1 : u 1 = 0 := (mul_eq_zero.mp hPermIdentity.symm).resolve_left hc₀
    rw [hu1, mul_zero] at e11
    exact one_ne_zero e11
  have hIdealIdentityNotMem : G u ∈ S := by
    rcases h' u with hu | hu
    · have := S.add_mem hu (Submodule.mem_span_singleton_self u)
      rwa [sub_add_cancel] at this
    · have := S.sub_mem hu (Submodule.mem_span_singleton_self u)
      rwa [add_sub_cancel_right] at this
  have hBallMembership_3 : ∀ x ∈ S, G x ∈ S := fun x hx => by
    obtain ⟨c, rfl⟩ := (hmem _).1 hx
    rw [show G (c • u) = c • G u from ZMod.map_smul G c u]
    exact S.smul_mem c hIdealIdentityNotMem
  rcases h' a₀ with h0 | h0
  · refine ⟨1, Or.inl rfl, fun a => ?_⟩
    suffices hs : G a - a ∈ S by
      obtain ⟨c, hc⟩ := (hmem _).1 hs
      exact ⟨c, by rw [one_smul, ← hc]; abel⟩
    by_cases ha : a ∈ S
    · exact S.sub_mem (hBallMembership_3 a ha) ha
    rcases h' a with h1 | h1
    · exact h1
    exfalso
    rcases h' (a + a₀) with h3 | h3
    · apply ha
      apply addSubgroupMembership_6
      have : (2 : ZMod p) • a = (G a + a) + (G a₀ - a₀) - (G (a + a₀) - (a + a₀)) := by
        rw [map_add]
        module
      rw [this]
      exact S.sub_mem (S.add_mem h1 h0) h3
    · apply ha₀
      apply addSubgroupMembership_6
      have : (2 : ZMod p) • a₀ = (G (a + a₀) + (a + a₀)) - (G a + a) - (G a₀ - a₀) := by
        rw [map_add]
        module
      rw [this]
      exact S.sub_mem (S.sub_mem h3 h1) h0
  · refine ⟨-1, Or.inr rfl, fun a => ?_⟩
    suffices hs : G a + a ∈ S by
      obtain ⟨c, hc⟩ := (hmem _).1 hs
      exact ⟨c, by rw [neg_one_smul, ← hc]; abel⟩
    by_cases ha : a ∈ S
    · exact S.add_mem (hBallMembership_3 a ha) ha
    rcases h' a with h1 | h1
    swap
    · exact h1
    exfalso
    rcases h' (a + a₀) with h3 | h3
    · apply ha₀
      apply addSubgroupMembership_6
      have : (2 : ZMod p) • a₀ = (G a - a) + (G a₀ + a₀) - (G (a + a₀) - (a + a₀)) := by
        rw [map_add]
        module
      rw [this]
      exact S.sub_mem (S.add_mem h1 h0) h3
    · apply ha
      apply addSubgroupMembership_6
      have : (2 : ZMod p) • a = (G (a + a₀) + (a + a₀)) - (G a - a) - (G a₀ + a₀) := by
        rw [map_add]
        module
      rw [this]
      exact S.sub_mem (S.sub_mem h3 h1) h0

private lemma valueEqZero_1320 {p : ℕ} [Fact p.Prime] (a : Fin 2 → ZMod p) : p • a = 0 := by
  ext i
  simp [nsmul_eq_mul]

private lemma univIdentity_90 {F : Type} [Field F] {W : WeierstrassCurve F}
    {p : ℕ} [Fact p.Prime] {e e₀ : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W}
    (he₀ : InjectiveRangeCondition W p e₀)
    (he : InjectiveRangeCondition W p e) :
    (Finset.univ.erase 0).image e₀ = (Finset.univ.erase 0).image e := by
  have key : ∀ e' : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W, InjectiveRangeCondition W p e' →
      ∀ T, T ∈ (Finset.univ.erase 0).image e' ↔ T ≠ 0 ∧ p • T = 0 := by
    intro e' heImpl T
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨fun h => ha (heImpl.1 (by rw [h, map_zero])), ?_⟩
      rw [← map_nsmul, valueEqZero_1320, map_zero]
    · rintro ⟨hT, hpT⟩
      obtain ⟨a, rfl⟩ := heImpl.2 T hpT
      exact ⟨a, fun h => hT (by rw [h, map_zero]), rfl⟩
  ext T
  rw [key e₀ he₀, key e he]

private lemma univIdentity_78 {F : Type} [Field F] {W : WeierstrassCurve F}
    {p : ℕ} [Fact p.Prime] {e e₀ : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W}
    (he₀ : InjectiveRangeCondition W p e₀)
    (he : InjectiveRangeCondition W p e) (f : AlgebraMapCarrier W → AlgebraicClosure F) :
    ∏ a ∈ Finset.univ.erase 0, f (e₀ a) = ∏ a ∈ Finset.univ.erase 0, f (e a) := by
  rw [← Finset.prod_image (f := f) (g := e₀) (by intro x _ y _ hxy; exact he₀.1 hxy),
    ← Finset.prod_image (f := f) (g := e) (by intro x _ y _ hxy; exact he.1 hxy),
    univIdentity_90 he₀ he]

private lemma idealStrictBound {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    (1 : ℝ) < Ideal.absNorm w.asIdeal := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact w.ne_bot
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact w.isPrime.ne_top
  exact_mod_cast (show 1 < Ideal.absNorm w.asIdeal by omega)

theorem primeOut_10 : CorollariesCondition_438 := by
  intro hPBound_13 hconstInProof_3 circleMapInProof_8 circleMapInProof_5 hPBound_21 hTB F _ _ W p _ w e hΔ hPBound hwp he valuationWithZero_4
  obtain ⟨v, D, rationalInProof_3⟩ := hPBound_13 F w
  obtain ⟨hna, -, hFInProof_2, hBaseChange_15, -⟩ := id rationalInProof_3
  have hp : p.Prime := Fact.out
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hVAddEqBy : 0 < vAdd w (p : F) := by
    have h0 : w.valuation F (p : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr hp0
    have h1 : WithZero.log (w.valuation F (p : F)) <
        WithZero.log (1 : WithZero (Multiplicative ℤ)) :=
      (WithZero.log_lt_log h0 one_ne_zero).mpr hwp
    simp only [WithZero.log_one] at h1
    simp only [vAdd]
    omega
  have hP : (25 : ℤ) ≤ (p : ℤ) ^ 2 := by
    have : (5 : ℤ) ≤ p := by exact_mod_cast hPBound
    nlinarith
  have hordj : vAdd w (jInv W) < 0 := by
    by_contra h
    push Not at h
    nlinarith
  have hj0 : jInv W ≠ 0 := by
    intro h
    rw [h] at hordj
    simp [vAdd] at hordj
  set q : ℝ := (Ideal.absNorm w.asIdeal : ℝ) with circleMapInProof_6
  have hq : 1 < q := idealStrictBound w
  have hvj : v (algebraMap F _ (jInv W)) = q ^ (-vAdd w (jInv W)) := hFInProof_2 _ hj0
  have hAlgebraMapEqOneLtZpow : 1 < v (algebraMap F _ (jInv W)) := by
    rw [hvj]
    exact one_lt_zpow₀ hq (by omega)
  have hvp : v (p : AlgebraicClosure F) = q ^ (-vAdd w (p : F)) := by
    rw [← map_natCast (algebraMap F (AlgebraicClosure F))]
    exact hFInProof_2 _ hp0
  have hAlgebraicClosureEqBy_4 : v (p : AlgebraicClosure F) < 1 := by
    rw [hvp]
    exact zpow_lt_one_of_neg₀ hq (by omega)
  have hInvariant : jInv W ≠ 1728 := by
    intro h
    have h1 := oneBound_363 hna 1728
    rw [h, map_ofNat] at hAlgebraMapEqOneLtZpow
    push_cast at h1
    linarith
  obtain ⟨-, -, φ, hContinuousOnGt_2, hBaseChange_17⟩ := circleMapInProof_8 F W hΔ hj0 hInvariant
  have elimNode : CorollariesCondition_8 v ((weierstrassCurve_7 (jInv W)).baseChange (AlgebraicClosure F)) ∧
      v ((weierstrassCurve_7 (jInv W)).baseChange (AlgebraicClosure F)).b₈ =
        (v (algebraMap F _ (jInv W)))⁻¹ := by
    rw [baseChangeEqAlgebraMap_5]
    exact subEqAddNegAddIdentityEq hna hAlgebraMapEqOneLtZpow
  set e' : (Fin 2 → ZMod p) →+ AlgebraMapCarrier (weierstrassCurve_7 (jInv W)) :=
    φ.toAddMonoidHom.comp e with toAddMonoidHomInProof_2
  have heImpl : Function.Injective e' := φ.injective.comp he.1
  have hOrderIdentity_3 : ∀ a, a ≠ 0 → addOrderOf (e a) = p := fun a ha => by
    rw [addOrderOf_injective e he.1 a]
    exact addOrderOf_eq_prime (valueEqZero_1320 a) ha
  have infinitePlaceInProof_41 : ∀ a, a ≠ 0 →
      (∀ c : ZMod p,
        maxMin v ((weierstrassCurve_7 (jInv W)).baseChange (AlgebraicClosure F)) (e' (c • a)) = 1) →
      v (algebraMap F _ (jInv W)) ^ (p - 1) ≤
        v (icoTwoCubic (W.baseChange (AlgebraicClosure F)) p (e a)) := by
    intro a ha hpos
    have hordImpl : addOrderOf (e' a) = p := by
      rw [addOrderOf_injective e' heImpl a]
      exact addOrderOf_eq_prime (valueEqZero_1320 a) ha
    have h := hPBound_21 (AlgebraicClosure F) v
      ((weierstrassCurve_7 (jInv W)).baseChange (AlgebraicClosure F)) p (e' a) hna
      elimNode.1 hp hPBound hAlgebraicClosureEqBy_4 hordImpl (fun k => by
        rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p)]
        exact hpos _)
    rw [hBaseChange_17 p (e a) (hOrderIdentity_3 a ha)]
    rw [elimNode.2, inv_pow] at h
    have injectivePos_2 : 0 < v (algebraMap F _ (jInv W)) ^ (p - 1) := by positivity
    rw [le_mul_inv_iff₀ injectivePos_2, one_mul] at h
    exact h
  rcases circleMapInProof_5 (AlgebraicClosure F) v ((weierstrassCurve_7 (jInv W)).baseChange (AlgebraicClosure F)) p e'
    hna elimNode.1
    (by omega) heImpl with hallImpl | ⟨u, hu, hLogBound_36, hValuationIff⟩
  · exfalso
    obtain ⟨e₀, he₀, hprodImpl⟩ := hTB F W p hΔ (by omega)
    rw [univIdentity_78 he₀ he] at hprodImpl
    have hvImpl := congrArg v hprodImpl
    rw [map_one, map_mul, map_pow, map_prod] at hvImpl
    have hb : ∀ a ∈ Finset.univ.erase (0 : Fin 2 → ZMod p),
        v (algebraMap F _ (jInv W)) ^ (p - 1) ≤
          v (icoTwoCubic (W.baseChange (AlgebraicClosure F)) p (e a)) :=
      fun a ha => infinitePlaceInProof_41 a (Finset.ne_of_mem_erase ha) (fun c => hallImpl _)
    have hle := Finset.prod_le_prod₀ (fun a _ => by positivity) hb
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_fin] at hle
    have hle2 := mul_le_mul_of_nonneg_left hle
      (by positivity : (0 : ℝ) ≤ v (p : AlgebraicClosure F) ^ (12 * (p - 1)))
    rw [hvImpl, hvp, hvj, ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
      ← zpow_add₀ (by positivity)] at hle2
    have hexpImpl : 0 < -vAdd w (p : F) * ((12 * (p - 1) : ℕ) : ℤ) +
        -vAdd w (jInv W) * (((p - 1) * (p ^ 2 - 1) : ℕ) : ℤ) := by
      have h1 : 1 ≤ p := by omega
      have h2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
      push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
      have h3 : (0 : ℤ) < (p : ℤ) - 1 := by
        have : (5 : ℤ) ≤ p := by exact_mod_cast hPBound
        omega
      nlinarith
    exact absurd hle2 (not_le.mpr (one_lt_zpow₀ hq hexpImpl))
  · refine ⟨v, D, u, rationalInProof_3, hu, infinitePlaceInProof_41 u hu hLogBound_36, ?_,
      fun ζ hζ => hconstInProof_3 F w p v D ζ hp rationalInProof_3 hwp hζ⟩
    intro σ hσ
    have supportedInProof := hBaseChange_15 σ hσ
    obtain ⟨s, hs, hasCompactSupportInProof_6⟩ := hContinuousOnGt_2 σ
    have hdescInProof : ∀ a, ∃ b, e b = pointsAlgebraicClosure W σ (e a) := fun a => by
      obtain ⟨b, hb⟩ := he.2 (pointsAlgebraicClosure W σ (e a)) (by
        rw [← map_nsmul, ← map_nsmul, valueEqZero_1320, map_zero, map_zero])
      exact ⟨b, hb⟩
    choose g hg using hdescInProof
    let G : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
      { toFun := g
        map_zero' := he.1 (by rw [hg, map_zero, map_zero])
        map_add' := fun a b => he.1 (by rw [map_add, hg, hg, hg, map_add, map_add]) }
    have hpos : ∀ a,
        maxMin v ((weierstrassCurve_7 (jInv W)).baseChange (AlgebraicClosure F)) (e' (g a)) =
        maxMin v ((weierstrassCurve_7 (jInv W)).baseChange (AlgebraicClosure F)) (e' a) := fun a => by
      change maxMin _ _ (φ (e (g a))) = maxMin _ _ (φ (e a))
      rw [hg, hasCompactSupportInProof_6, maxMinIdentity_8 _ _ hs, maxMinIdentity_7 (weierstrassCurve_7 (jInv W)) v σ supportedInProof]
    obtain ⟨s', hs', hG⟩ := zModEqAdd_18 (by omega) G u (fun a => hValuationIff (g a) a (hpos a))
    refine ⟨s', hs', fun a => ?_⟩
    obtain ⟨c, hc⟩ := hG a
    exact ⟨c, by rw [← hg]; exact congrArg e hc⟩

end Corollaries
