module
public import P.EllipticGaloisImages.FrobeniusAtPrimes.IsFrobeniusAt

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma algebraMapIdentity_409 {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (S : Finset ℂ) (hS : ∀ s ∈ S, IsAlgebraic ℚ s) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra L M) (ιM : M →+* ℂ),
      ιM.comp (algebraMap L M) = ι ∧ ∀ s ∈ S, ∃ x : M, ιM x = s := by
  classical
  set P : Polynomial ℚ := ∏ s ∈ S, minpoly ℚ s with hPdef
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun s hs => minpoly.ne_zero (hS s hs).isIntegral
  set q : Polynomial L := P.map (algebraMap ℚ L) with rangePolynomial_2
  let : Algebra L ℂ := ι.toAlgebra
  have : NumberField q.SplittingField := NumberField.of_module_finite L q.SplittingField
  have : Algebra.IsAlgebraic L q.SplittingField := Algebra.IsAlgebraic.of_finite _ _
  let f : q.SplittingField →ₐ[L] ℂ := IsAlgClosed.lift
  refine ⟨q.SplittingField, inferInstance, inferInstance, inferInstance, f.toRingHom, ?_,
    fun s hs => ?_⟩
  · ext x
    exact f.commutes x
  · have hNeInProof : q.map (algebraMap L q.SplittingField) ≠ 0 :=
      Polynomial.map_ne_zero (Polynomial.map_ne_zero hP)
    obtain ⟨x, hx⟩ := (Polynomial.SplittingField.splits q).mem_range_of_isRoot hNeInProof (i := f.toRingHom)
      (x := s) (by
        have key : (f.toRingHom.comp (algebraMap L q.SplittingField)).comp (algebraMap ℚ L) =
            algebraMap ℚ ℂ := RingHom.ext_rat _ _
        change Polynomial.eval s (Polynomial.map f.toRingHom (Polynomial.map
          (algebraMap L q.SplittingField) (P.map (algebraMap ℚ L)))) = 0
        rw [Polynomial.map_map, Polynomial.map_map, key, Polynomial.eval_map,
          ← Polynomial.aeval_def, hPdef, map_prod]
        exact Finset.prod_eq_zero hs (minpoly.aeval ℚ s))
    exact ⟨x, hx⟩

private lemma isAlgebraicInProof_44 (p : ℕ) [Fact p.Prime] : IsAlgebraic ℚ (zModStdAddChar p) := by
  refine IsAlgebraic.of_pow (Fact.out : p.Prime).pos ?_
  rw [zModStdAddChar, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
    AddChar.map_zero_eq_one]
  exact isAlgebraic_one

private lemma xMemAlgebraicClosure_2 (p : ℕ) [Fact p.Prime] :
    ∀ x ∈ subringInProof_6 p, x ∈ algebraicClosure ℚ ℂ := by
  intro x hx
  have hζ : IsAlgebraic ℚ ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) := isAlgebraicInProof_44 p
  have hle : subringInProof_6 p ≤ (algebraicClosure ℚ ℂ).toSubalgebra.toSubring := by
    rw [subringInProof_6, Subring.closure_le, Set.singleton_subset_iff]
    exact mem_algebraicClosure_iff.2 hζ
  exact hle hx

private lemma zModMulVec_5 {p : ℕ} (g h : SL(2, ℤ)) (v : Fin 2 → ZMod p) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec v) =
      ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec v := by
  rw [Matrix.mulVec_mulVec]
  congr 1
  have := (Matrix.map_mul (L := g.1) (M := h.1) (f := Int.castRingHom (ZMod p))).symm
  simpa using this

private lemma zModEqV_2 {p : ℕ} (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec (((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec v) = v := by
  have h : g.1 * (g⁻¹).1 = 1 := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_adjugate, g.2, one_smul]
  rw [zModMulVec_5]
  change ((g.1 * (g⁻¹).1).map ((↑) : ℤ → ZMod p)).mulVec v = v
  rw [h]
  simp

private lemma zModEqV_3 {p : ℕ} (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) :
    ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) = v := by
  have h : (g⁻¹).1 * g.1 = 1 := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_mul, g.2, one_smul]
  rw [zModMulVec_5]
  change (((g⁻¹).1 * g.1).map ((↑) : ℤ → ZMod p)).mulVec v = v
  rw [h]
  simp

private lemma isAlgebraicPeriodPair_2 (hT : KroneckerSymmetricSeparationData) (p : ℕ) [Fact p.Prime] (k : Fin 3)
    (v : Fin 2 → ZMod p) (hvImpl : v ≠ 0) (τ : ℍ) (hj : IsAlgebraic ℚ (modularFormDiscriminant τ)) :
    IsAlgebraic ℚ ((corollariesInProof_2 k p : ℂ) * periodPair_2 k p v τ) := by
  classical
  set E := algebraicClosure ℚ ℂ
  let ι' := {w : Fin 2 → ZMod p // w ≠ 0}
  let F : ι' → ℍ → ℂ := fun i σ => (corollariesInProof_2 k p : ℂ) * periodPair_2 k p i.1 σ
  have hexpImpl := fun i : ι' => hT.symmetricInProof_2 k p i.1 i.2
  choose β hByIdentity_28 splittingFieldInProof_2 using hexpImpl
  let c : ι' → ℕ → E := fun i n => ⟨β i n, xMemAlgebraicClosure_2 p _ (hByIdentity_28 i n)⟩
  have hact : ∀ (g : SL(2, ℤ)) (w : Fin 2 → ZMod p), w ≠ 0 →
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec w ≠ 0 := by
    intro g w hw h0
    apply hw
    rw [← zModEqV_3 g w, h0, Matrix.mulVec_zero]
  have permInProof_11 : ∀ γ : SL(2, ℤ), ∃ e : Equiv.Perm ι', ∀ i (σ : ℍ), F i (γ • σ) = F (e i) σ := by
    intro γ
    refine ⟨⟨fun i => ⟨((γ⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec i.1, hact _ _ i.2⟩,
      fun i => ⟨(γ.1.map ((↑) : ℤ → ZMod p)).mulVec i.1, hact _ _ i.2⟩, fun i => ?_,
      fun i => ?_⟩, fun i σ => ?_⟩
    · ext1
      exact zModEqV_2 γ i.1
    · ext1
      exact zModEqV_3 γ i.1
    · simp only [F, Equiv.coe_fn_mk]
      rw [← hT.symmetricInProof k p γ (((γ⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec i.1) σ,
        zModEqV_2]
  have hsum : ∀ i (σ : ℍ), HasSum (fun n => algebraMap E ℂ (c i n) *
      Function.Periodic.qParam p σ ^ n) (Function.Periodic.qParam p σ ^ p * F i σ) :=
    fun i σ => (splittingFieldInProof_2 i).2 σ
  have hesymm : ∀ n, (Finset.univ.val.map fun i => F i τ).esymm n ∈ E := by
    intro n
    obtain ⟨P, -, -, hP⟩ := hT.symmetricInProof_5 E ⊤ ι' F p p c (Fact.out : p.Prime).pos permInProof_11
      (fun _ _ => Submodule.mem_top) hsum n
    rw [hP τ]
    have hjE : modularFormDiscriminant τ = algebraMap E ℂ ⟨modularFormDiscriminant τ, mem_algebraicClosure_iff.2 hj⟩ := rfl
    rw [hjE, Polynomial.aeval_algebraMap_apply]
    exact SetLike.coe_mem _
  set s := Finset.univ.val.map fun i => F i τ
  set Q := (s.map fun t => Polynomial.X - Polynomial.C t).prod
  have hPolynomialEqBy_9 : Q ∈ Polynomial.lifts (algebraMap E ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    by_cases hn : n ≤ Multiset.card s
    · rw [Multiset.prod_X_sub_C_coeff s hn]
      exact ⟨⟨(-1) ^ (Multiset.card s - n) * s.esymm (Multiset.card s - n),
        mul_mem (pow_mem (neg_mem (one_mem E)) (Multiset.card s - n)) (hesymm _)⟩, rfl⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
        rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]; omega)]
      exact ⟨0, map_zero _⟩
  obtain ⟨Q', hQ'⟩ := Polynomial.mem_lifts Q |>.1 hPolynomialEqBy_9
  have hy : F ⟨v, hvImpl⟩ τ ∈ Q.roots := by
    rw [Polynomial.roots_multiset_prod_X_sub_C]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
  obtain ⟨hAevalGtElim, oneLeExpExp⟩ := Polynomial.mem_roots'.1 hy
  have halg : IsAlgebraic E (F ⟨v, hvImpl⟩ τ) := by
    refine ⟨Q', fun h => hAevalGtElim ?_, ?_⟩
    · rw [← hQ', h, Polynomial.map_zero]
    · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hQ']
      exact oneLeExpExp
  exact halg.restrictScalars ℚ

private lemma addIdentity_738 {τ₀ : ℍ} {A : Matrix (Fin 2) (Fin 2) ℤ} {l : ℕ}
    (hl : 0 < l) (hdetImpl : A.det = l) (hA : NullCondition A τ₀ τ₀) :
    ∃ x ∈ rangeFilter_3 l, ∃ g : SL(2, ℤ),
      ((g • τ₀ : ℍ) : ℂ) = (x.1 * τ₀ + x.2.1) / x.2.2 := by
  obtain ⟨-, hfix⟩ := hA
  set a := A 0 0
  set b := A 0 1
  set c := A 1 0
  set d := A 1 1
  have hdet' : a * d - b * c = l := by rw [← hdetImpl, Matrix.det_fin_two]
  set g0Impl : ℤ := (Int.gcd a c : ℤ) with hg0
  have hSplittingField : g0Impl ≠ 0 := by
    intro h
    have h' : Int.gcd a c = 0 := by omega
    obtain ⟨ha, hc⟩ := Int.gcd_eq_zero_iff.1 h'
    rw [ha, hc] at hdet'
    simp at hdet'
    omega
  have hLtOfLeOfNeIdentity_6 : 0 < g0Impl := lt_of_le_of_ne (by positivity) (Ne.symm hSplittingField)
  obtain ⟨α, hα⟩ : g0Impl ∣ a := Int.gcd_dvd_left ..
  obtain ⟨continuousInProof_103, hγ⟩ : g0Impl ∣ c := Int.gcd_dvd_right ..
  set s := Int.gcdA a c
  set t' := Int.gcdB a c
  have hrootsInProof_8 : g0Impl = a * s + c * t' := Int.gcd_eq_gcd_ab a c
  have hunit : α * s + continuousInProof_103 * t' = 1 := by
    apply mul_left_cancel₀ hSplittingField
    linear_combination -hrootsInProof_8 - s * hα - t' * hγ
  set e := α * d - b * continuousInProof_103
  have hle : (l : ℤ) = g0Impl * e := by rw [← hdet', hα, hγ]; ring
  have hEPos : 0 < e := by
    have : (0 : ℤ) < g0Impl * e := by rw [← hle]; exact_mod_cast hl
    exact pos_of_mul_pos_right this hLtOfLeOfNeIdentity_6.le
  set m := s * b + t' * d
  set t := -(m / e)
  set r := m % e
  have hr : r = m + t * e := by rw [show r = m % e from rfl, Int.emod_def]; ring
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hEPos.ne'
  have hreImpl : r < e := Int.emod_lt_of_pos _ hEPos
  let g : SL(2, ℤ) := ⟨!![s - t * continuousInProof_103, t' + t * α; -continuousInProof_103, α], by
    rw [Matrix.det_fin_two_of]; linear_combination hunit⟩
  have heN : ((e.toNat : ℕ) : ℤ) = e := Int.toNat_of_nonneg hEPos.le
  have hrN : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
  have hmul : Int.gcd a c * e.toNat = l := by
    have : ((Int.gcd a c * e.toNat : ℕ) : ℤ) = l := by
      push_cast
      rw [heN, hle]
    exact_mod_cast this
  refine ⟨(Int.gcd a c, r.toNat, e.toNat), ?_, g, ?_⟩
  · have h1 : Int.gcd a c ≤ l := Nat.le_of_dvd hl ⟨_, hmul.symm⟩
    have h2 : e.toNat ≤ l := Nat.le_of_dvd hl ⟨_, by rw [mul_comm] at hmul; exact hmul.symm⟩
    have h3 : r.toNat < e.toNat := by omega
    simp only [rangeFilter_3, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega, by omega⟩, hmul, h3⟩
  · rw [coe_specialLinearGroup_apply]
    have hValueEqZero_53 : (a : ℂ) = g0Impl * α := by exact_mod_cast hα
    have hValueEqZero_51 : (c : ℂ) = g0Impl * continuousInProof_103 := by exact_mod_cast hγ
    have hAddIdentity_357 : (g0Impl : ℂ) = a * s + c * t' := by exact_mod_cast hrootsInProof_8
    have hFinrankEqIsIntegralClosure : (r : ℂ) = (s * b + t' * d : ℤ) + t * (α * d - b * continuousInProof_103 : ℤ) := by exact_mod_cast hr
    have hAddEqHunit : (α : ℂ) * s + continuousInProof_103 * t' = 1 := by exact_mod_cast hunit
    have heC : ((e.toNat : ℕ) : ℂ) = (α * d - b * continuousInProof_103 : ℤ) := by
      rw [← Int.cast_natCast, heN]
    have hToNatEqCastNatCast : ((r.toNat : ℕ) : ℂ) = (r : ℂ) := by rw [← Int.cast_natCast, hrN]
    have hMaxEqAdd : ((Int.gcd a c : ℕ) : ℂ) = (g0Impl : ℂ) := by rw [hg0, Int.cast_natCast]
    have hAddIdentity_101 : (a : ℂ) * τ₀ + b = (c * τ₀ + d) * τ₀ := hfix
    simp only [g, algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    rw [heC, hToNatEqCastNatCast, hMaxEqAdd, hFinrankEqIsIntegralClosure]
    push_cast
    have hMulEqAdd_15 : ((α : ℂ) * d - b * continuousInProof_103) = (c * τ₀ + d) * (-continuousInProof_103 * τ₀ + α) := by
      linear_combination (-(continuousInProof_103 : ℂ)) * hAddIdentity_101 + (τ₀ : ℂ) * continuousInProof_103 * hValueEqZero_53 - (τ₀ : ℂ) * α * hValueEqZero_51
    have hMulIdentity_365 : (e : ℂ) = α * d - b * continuousInProof_103 := by simp only [e]; push_cast; ring
    have heImpl : (e : ℂ) ≠ 0 := by exact_mod_cast hEPos.ne'
    have hden : (-(continuousInProof_103 : ℂ)) * τ₀ + α ≠ 0 := by
      intro h0
      apply heImpl
      rw [hMulIdentity_365, hMulEqAdd_15, h0, mul_zero]
    have hMulNeHe : ((α : ℂ) * d - b * continuousInProof_103) ≠ 0 := by rw [← hMulIdentity_365]; exact heImpl
    rw [div_eq_div_iff hden hMulNeHe]
    have hValuationLab : (g0Impl : ℂ) * τ₀ + ((s * b + t' * d) + t * (α * d - b * continuousInProof_103)) =
        (c * τ₀ + d) * ((s - t * continuousInProof_103) * τ₀ + (t' + t * α)) := by
      linear_combination (s - t * (continuousInProof_103 : ℂ)) * hAddIdentity_101 + (τ₀ : ℂ) * hAddIdentity_357 + t * τ₀ * continuousInProof_103 * hValueEqZero_53
        - t * τ₀ * α * hValueEqZero_51
    linear_combination ((s - t * (continuousInProof_103 : ℂ)) * τ₀ + (t' + t * α)) * hMulEqAdd_15 - (-(continuousInProof_103 : ℂ) * τ₀ + α) * hValuationLab

theorem zModNePeriodPair (hT : KroneckerSymmetricSeparationData) {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (p l : ℕ) [Fact p.Prime] (hl : l.Prime) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra L M) (ιM : M →+* ℂ),
      ιM.comp (algebraMap L M) = ι ∧ (∃ z : M, ιM z = zModStdAddChar p) ∧
      ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l →
        NullCondition A τ₀ τ₀ → (∃ x : M, ιM x = modularFormDiscriminant τ₀) ∧ ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 →
          ∃ x : M, ιM x = corollariesInProof_2 k p * periodPair_2 k p v τ₀ := by
  classical
  obtain ⟨F, -, hSymmetric_4, -, hSymmetric_3⟩ := hT.symmetricInProof_4 l hl
  have hF0 : F.map (Int.castRingHom ℂ) ≠ 0 := by
    rw [Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int]
    intro h
    rw [h, Polynomial.leadingCoeff_zero] at hSymmetric_4
    exact absurd hSymmetric_4 (by norm_num)
  set frameInProof := (F.map (Int.castRingHom ℂ)).roots.toFinset
  have hIsAlgebraicEqIntermediateField : ∀ z ∈ frameInProof, IsAlgebraic ℚ z := by
    intro z hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hF0, Polynomial.IsRoot] at hz
    have hZImpl : IsAlgebraic ℤ z := by
      refine ⟨F, fun h => hF0 (by rw [h, Polynomial.map_zero]), ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, algebraMap_int_eq]
      exact hz
    exact hZImpl.extendScalars (algebraMap ℤ ℚ).injective_int
  have hj : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → NullCondition A τ₀ τ₀ →
      modularFormDiscriminant τ₀ ∈ frameInProof := by
    intro τ₀ A hdetImpl hA
    obtain ⟨x₀, hx₀, g, hg⟩ := addIdentity_738 hl.pos hdetImpl hA
    let pt : ℕ × ℕ × ℕ → ℍ := fun x => ofComplex ((x.1 * τ₀ + x.2.1) / x.2.2)
    have hptImpl : ∀ x ∈ rangeFilter_3 l, (pt x : ℂ) = (x.1 * τ₀ + x.2.1) / x.2.2 := by
      intro x hx
      simp only [rangeFilter_3, Finset.mem_filter] at hx
      have ha : 0 < x.1 := Nat.pos_of_ne_zero fun h => by
        rw [h, zero_mul] at hx; exact hl.ne_zero hx.2.1.symm
      have hd : 0 < x.2.2 := by omega
      have himImpl : 0 < ((x.1 * τ₀ + x.2.1) / x.2.2 : ℂ).im := by
        rw [Complex.div_natCast_im]
        simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
          zero_mul, add_zero, coe_im]
        positivity
      simp only [pt, ofComplex_apply_of_im_pos himImpl]
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hF0, Polynomial.IsRoot, hSymmetric_3 τ₀ pt hptImpl]
    refine Finset.prod_eq_zero hx₀ ?_
    have : pt x₀ = g • τ₀ := UpperHalfPlane.ext (by rw [hptImpl x₀ hx₀, hg])
    rw [this, sub_eq_zero]
    exact (hT.prodEqCard.2 τ₀ (g • τ₀)).2 ⟨g, rfl⟩
  choose τr hAevalEqAlgebraMap_5 using hT.prodEqCard.1
  set W : Finset ℂ := ((frameInProof ×ˢ (Finset.univ : Finset (Fin 3 × (Fin 2 → ZMod p)))).filter
    (fun t => t.2.2 ≠ 0)).image
      (fun t => (corollariesInProof_2 t.2.1 p : ℂ) * periodPair_2 t.2.1 p t.2.2 (τr t.1))
  have hIsIntegralIdentity_19 : ∀ z ∈ W, IsAlgebraic ℚ z := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨ht1Impl, ht2Impl⟩ := Finset.mem_filter.1 ht
    refine isAlgebraicPeriodPair_2 hT p t.2.1 t.2.2 ht2Impl _ ?_
    rw [hAevalEqAlgebraMap_5]
    exact hIsAlgebraicEqIntermediateField _ (Finset.mem_product.1 ht1Impl).1
  obtain ⟨M, hM, hMaxEqMaxLe, hlocMon, ιM, algebraMapInProof_164, hS⟩ := algebraMapIdentity_409 ι
    (insert (zModStdAddChar p) (frameInProof ∪ W)) (by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact isAlgebraicInProof_44 p
    rcases Finset.mem_union.1 hz with hz | hz
    · exact hIsAlgebraicEqIntermediateField z hz
    · exact hIsIntegralIdentity_19 z hz)
  refine ⟨M, hM, hMaxEqMaxLe, hlocMon, ιM, algebraMapInProof_164, hS _ (Finset.mem_insert_self _ _),
    fun τ₀ A hdetImpl hA => ⟨hS _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
    (hj τ₀ A hdetImpl hA))), fun k v hvImpl => hS _ (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ ?_))⟩⟩
  obtain ⟨g, hg⟩ := (hT.prodEqCard.2 (τr (modularFormDiscriminant τ₀)) τ₀).1 (hAevalEqAlgebraMap_5 _)
  have hNeInProof : ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec v ≠ 0 := by
    intro h0
    apply hvImpl
    rw [← zModEqV_2 g v, h0, Matrix.mulVec_zero]
  refine Finset.mem_image.2 ⟨(modularFormDiscriminant τ₀, k, ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec v),
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hj τ₀ A hdetImpl hA, Finset.mem_univ _⟩, hNeInProof⟩, ?_⟩
  simp only
  rw [← hT.symmetricInProof k p g (((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec v) (τr (modularFormDiscriminant τ₀)),
    zModEqV_2, hg]

end Corollaries
