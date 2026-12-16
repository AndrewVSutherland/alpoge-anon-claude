import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas

noncomputable section

namespace Arithmetic.SmoothCurve.NodalFamilyLemmas



namespace arithmeticSmoothCurve_12

open Polynomial IntermediateField

section Level

variable {E L : Type} [Field E] [Field L] [Algebra E L]

theorem rangeNeZero {x : L} (hx : Transcendental E x) {n : ℕ} {c : ℕ → E}
    (hc : ∃ j ∈ Finset.range n, c j ≠ 0) :
    ∑ j ∈ Finset.range n, algebraMap E L (c j) * x ^ j ≠ 0 := by
  obtain ⟨j0Impl, hj0, hcj⟩ := hc
  intro h
  apply hx
  refine ⟨∑ j ∈ Finset.range n, Polynomial.C (c j) * Polynomial.X ^ j, fun h0 => hcj ?_, ?_⟩
  · have := congrArg (fun P : E[X] => P.coeff j0Impl) h0
    simpa [finsetSum_coeff, coeff_C_mul_X_pow, hj0] using this
  · simpa [map_sum] using h

@[reducible] def aevalAdjoinSimple_5 (x : L) : Algebra E[X] E⟮x⟯ :=
  (aeval (AdjoinSimple.gen E x)).toRingHom.toAlgebra

attribute [local instance] aevalAdjoinSimple_5

theorem algebraMapEqAeval_6 (x : L) (p : E[X]) :
    ((algebraMap E[X] E⟮x⟯ p : E⟮x⟯) : L) = aeval x p :=
  (aeval_algHom_apply (E⟮x⟯).val (AdjoinSimple.gen E x) p).symm

theorem isFractionRingField {x : L} (hx : Transcendental E x) : IsFractionRing E[X] E⟮x⟯ := by
  have inj : Function.Injective (algebraMap E[X] E⟮x⟯) := by
    refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
    by_contra hNeInProof
    exact hx ⟨p, hNeInProof, by rw [← algebraMapEqAeval_6, hp]; rfl⟩
  have : FaithfulSMul E[X] E⟮x⟯ := (faithfulSMul_iff_algebraMap_injective _ _).mpr inj
  refine IsFractionRing.of_field E[X] E⟮x⟯ fun z => ?_
  obtain ⟨r, s, h⟩ := (mem_adjoin_simple_iff E (z : L)).mp z.2
  refine ⟨r, s, Subtype.ext ?_⟩
  rw [IntermediateField.coe_div, algebraMapEqAeval_6, algebraMapEqAeval_6]
  exact h

theorem mvPolynomialDistinct {x : L} (hx : Transcendental E x) {y : L} (hy : y ∈ E⟮x⟯) (F : E[X][X])
    (h0 : F.coeff 0 ≠ 0) {D : ℕ} (hD : ∀ i, (F.coeff i).natDegree ≤ D)
    (hF : F.eval₂ (aeval x).toRingHom y = 0) :
    ∃ p q : E[X], q ≠ 0 ∧ p.natDegree ≤ D ∧ q.natDegree ≤ D ∧ aeval x q * y = aeval x p := by
  have := isFractionRingField hx
  set r : E⟮x⟯ := ⟨y, hy⟩ with aevalCoeff_6
  have hr : aeval r F = 0 := by
    apply Subtype.val_injective
    have h1 := Polynomial.hom_eval₂ F (algebraMap E[X] E⟮x⟯) (E⟮x⟯).val.toRingHom r
    have h2 : (E⟮x⟯).val.toRingHom.comp (algebraMap E[X] E⟮x⟯) = (aeval x).toRingHom :=
      RingHom.ext fun p => algebraMapEqAeval_6 x p
    rw [h2] at h1
    show (E⟮x⟯).val.toRingHom (aeval r F) = (E⟮x⟯).val.toRingHom 0
    rw [map_zero, aeval_def]
    exact h1.trans hF
  have hnum := num_dvd_of_is_root (A := E[X]) hr
  have hden := den_dvd_of_is_root (A := E[X]) hr
  have hF0 : F ≠ 0 := fun h => h0 (by simp [h])
  refine ⟨IsFractionRing.num E[X] r, IsFractionRing.den E[X] r,
    nonZeroDivisors.coe_ne_zero _, (natDegree_le_of_dvd hnum h0).trans (hD 0),
    (natDegree_le_of_dvd hden (leadingCoeff_ne_zero.mpr hF0)).trans (hD _), ?_⟩
  have h3 := IsFractionRing.mk'_num_den' E[X] r
  have hd : algebraMap E[X] E⟮x⟯ (IsFractionRing.den E[X] r) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (IsFractionRing.den E[X] r).2
  rw [div_eq_iff hd] at h3
  have h4 := congrArg (fun z : E⟮x⟯ => (z : L)) h3
  simp only [IntermediateField.coe_mul, algebraMapEqAeval_6] at h4
  rw [mul_comm, h4]

theorem clear {x : L} (hx : Transcendental E x) {y : L} (hy0 : y ≠ 0)
    (hy : IsAlgebraic E⟮x⟯ y) :
    ∃ F : E[X][X], F.coeff 0 ≠ 0 ∧ F.eval₂ (aeval x).toRingHom y = 0 := by
  have := isFractionRingField hx
  let : Algebra E[X] L := (aeval x).toRingHom.toAlgebra
  have : IsScalarTower E[X] E⟮x⟯ L :=
    IsScalarTower.of_algebraMap_eq fun p => (algebraMapEqAeval_6 x p).symm
  obtain ⟨G, hG, polynomialEval_19⟩ := (IsFractionRing.isAlgebraic_iff E[X] E⟮x⟯ L).mpr hy
  obtain ⟨H, hGH, hH⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd G hG 0
  refine ⟨H, ?_, ?_⟩
  · rwa [map_zero, sub_zero, X_dvd_iff] at hH
  · rw [hGH, map_zero, sub_zero, map_mul, map_pow, aeval_X] at polynomialEval_19
    have := (mul_eq_zero.mp polynomialEval_19).resolve_left (pow_ne_zero _ hy0)
    rw [aeval_def] at this
    exact this

end Level

section Sums

variable {E L : Type} [Field E] [Field L] [Algebra E L]

def sumEqElim (D : ℕ) (c : ℕ → E) (x : L) : L :=
  ∑ j ∈ Finset.range (D + 1), algebraMap E L (c j) * x ^ j

def sumMemSubmodule (d D : ℕ) (c : ℕ × ℕ → E) (x y : L) : L :=
  ∑ ijImpl ∈ Finset.range (d + 1) ×ˢ Finset.range (D + 1), algebraMap E L (c ijImpl) * x ^ ijImpl.2 * y ^ ijImpl.1

theorem valueNeZero_575 {x : L} (hx : Transcendental E x) {D : ℕ} {c : ℕ → E}
    (hc : ∃ j ∈ Finset.range (D + 1), c j ≠ 0) : sumEqElim D c x ≠ 0 :=
  rangeNeZero hx hc

theorem sumMemMulMemMem_2 (D : ℕ) (c : ℕ → E) (x : L) : sumEqElim D c x ∈ E⟮x⟯ :=
  sum_mem fun _ _ =>
    mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem (mem_adjoin_simple_self E x) _)

theorem aevalEqCoeff_16 {D : ℕ} (p : E[X]) (hp : p.natDegree ≤ D) (x : L) :
    aeval x p = sumEqElim D (fun j => p.coeff j) x := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  simp only [sumEqElim, Algebra.smul_def]

theorem rangeEqZero_24 {x : L} (hx : Transcendental E x) {y : L} (hy0 : y ≠ 0)
    (hy : IsAlgebraic E⟮x⟯ y) : ∃ (d D : ℕ) (c : ℕ × ℕ → E),
      (∃ j ∈ Finset.range (D + 1), c (0, j) ≠ 0) ∧ sumMemSubmodule d D c x y = 0 := by
  obtain ⟨F, h0, hF⟩ := clear hx hy0 hy
  have hle : ∀ i ∈ Finset.range (F.natDegree + 1), (F.coeff i).natDegree ≤
      (Finset.range (F.natDegree + 1)).sup fun i => (F.coeff i).natDegree :=
    fun i hi => Finset.le_sup (f := fun i => (F.coeff i).natDegree) hi
  refine ⟨F.natDegree, (Finset.range (F.natDegree + 1)).sup fun i => (F.coeff i).natDegree,
    fun ijImpl => (F.coeff ijImpl.1).coeff ijImpl.2, ⟨(F.coeff 0).natDegree,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hle 0 (by simp))),
      leadingCoeff_ne_zero.mpr h0⟩, ?_⟩
  rw [eval₂_eq_sum_range] at hF
  rw [← hF, sumMemSubmodule, Finset.sum_product]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aevalEqCoeff_16 _ (hle i hi), sumEqElim,
    Finset.sum_mul]

theorem rangeIdentity_290 {x : L} (hx : Transcendental E x) {y : L} (hy : y ∈ E⟮x⟯) {d D : ℕ}
    {c : ℕ × ℕ → E} (h0 : ∃ j ∈ Finset.range (D + 1), c (0, j) ≠ 0)
    (hs : sumMemSubmodule d D c x y = 0) : ∃ α β : ℕ → E,
      (∃ j ∈ Finset.range (D + 1), β j ≠ 0) ∧ sumEqElim D β x * y = sumEqElim D α x := by
  obtain ⟨j0Impl, hj0, hc0⟩ := h0
  set s := Finset.range (d + 1) ×ˢ Finset.range (D + 1)
  set F : E[X][X] := ∑ ijImpl ∈ s, Polynomial.C (monomial ijImpl.2 (c ijImpl)) * Polynomial.X ^ ijImpl.1 with spaceCircleMap
  have hcoeff : ∀ i, F.coeff i = ∑ ijImpl ∈ s, if i = ijImpl.1 then monomial ijImpl.2 (c ijImpl) else 0 := by
    intro i
    simp only [spaceCircleMap, finsetSum_coeff, coeff_C_mul_X_pow]
  have hD : ∀ i, (F.coeff i).natDegree ≤ D := by
    intro i
    rw [hcoeff]
    refine natDegree_sum_le_of_forall_le _ _ fun ijImpl hij => ?_
    split_ifs
    · exact (natDegree_monomial_le _).trans
        (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hij).2))
    · simp
  have hF0 : F.coeff 0 ≠ 0 := by
    intro h
    apply hc0
    have h' := congrArg (fun P : E[X] => P.coeff j0Impl) h
    simp only [hcoeff, finsetSum_coeff, coeff_zero] at h'
    rw [Finset.sum_eq_single (0, j0Impl)] at h'
    · simpa using h'
    · rintro ⟨i, j⟩ _ hNeInProof
      split_ifs with hi
      · subst hi
        rw [coeff_monomial]
        exact ite_eq_right_iff.mpr fun h => (hNeInProof (by simp only at h; rw [h])).elim
      · simp
    · intro hn
      exact absurd (Finset.mem_product.mpr ⟨by simp, hj0⟩) hn
  have hSubIdentity_3 : F.eval₂ (aeval x).toRingHom y = 0 := by
    rw [← hs, spaceCircleMap, eval₂_finsetSum, sumMemSubmodule]
    refine Finset.sum_congr rfl fun ijImpl _ => ?_
    simp [aeval_monomial]
  obtain ⟨p, q, hq0Impl, hp, hq, h⟩ := mvPolynomialDistinct hx hy F hF0 hD hSubIdentity_3
  refine ⟨fun j => p.coeff j, fun j => q.coeff j, ⟨q.natDegree,
    Finset.mem_range.mpr (Nat.lt_succ_of_le hq), leadingCoeff_ne_zero.mpr hq0Impl⟩, ?_⟩
  rw [← aevalEqCoeff_16 q hq, ← aevalEqCoeff_16 p hp, h]

end Sums

section Limit

variable {𝒰 : Ultrafilter ℕ} {E L : ℕ → Type} [∀ k, Field (E k)] [∀ k, Field (L k)]
  [∀ k, Algebra (E k) (L k)] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
  {e : (∀ k, E k) →+* K} {ℓ : (∀ k, L k) →+* Ω}

theorem valueNeZero_201 {F : ℕ → Type} [∀ k, Field (F k)] {M : Type} [Field M]
    {f : (∀ k, F k) →+* M} (hf : SurjectiveCondition 𝒰 f) {w : ∀ k, F k} (h : f w ≠ 0) :
    ∀ᶠ k in 𝒰, w k ≠ 0 :=
  Ultrafilter.eventually_not.mpr fun h' => h ((hf.2 w).mpr h')

theorem rangeAlgebraMapGt_2 (hc : ∀ w, algebraMap K Ω (e w) = ℓ fun k => algebraMap (E k) (L k) (w k))
    (D : ℕ) (c : ℕ → ∀ k, E k) (x : ∀ k, L k) :
    ℓ (fun k => sumEqElim D (fun j => c j k) (x k)) = sumEqElim D (fun j => e (c j)) (ℓ x) := by
  have : (fun k => sumEqElim D (fun j => c j k) (x k)) =
      ∑ j ∈ Finset.range (D + 1), (fun k => algebraMap (E k) (L k) (c j k)) * x ^ j := by
    funext k
    simp [sumEqElim, Finset.sum_apply]
  rw [this, map_sum, sumEqElim]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, hc]

theorem rangeAlgebraMapGt (hc : ∀ w, algebraMap K Ω (e w) = ℓ fun k => algebraMap (E k) (L k) (w k))
    (d D : ℕ) (c : ℕ × ℕ → ∀ k, E k) (x y : ∀ k, L k) :
    ℓ (fun k => sumMemSubmodule d D (fun ijImpl => c ijImpl k) (x k) (y k)) =
      sumMemSubmodule d D (fun ijImpl => e (c ijImpl)) (ℓ x) (ℓ y) := by
  have : (fun k => sumMemSubmodule d D (fun ijImpl => c ijImpl k) (x k) (y k)) =
      ∑ ijImpl ∈ Finset.range (d + 1) ×ˢ Finset.range (D + 1),
        (fun k => algebraMap (E k) (L k) (c ijImpl k)) * x ^ ijImpl.2 * y ^ ijImpl.1 := by
    funext k
    simp [sumMemSubmodule, Finset.sum_apply]
  rw [this, map_sum, sumMemSubmodule]
  refine Finset.sum_congr rfl fun ijImpl _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, hc]

theorem transcendentalInProof_56 (he : SurjectiveCondition 𝒰 e) (hℓ : SurjectiveCondition 𝒰 ℓ)
    (hc : ∀ w, algebraMap K Ω (e w) = ℓ fun k => algebraMap (E k) (L k) (w k))
    (x : ∀ k, L k) (hx : ∀ k, Transcendental (E k) (x k)) : Transcendental K (ℓ x) := by
  rintro ⟨P, hP, hPx⟩
  set c : ℕ → ∀ k, E k := fun j => Function.surjInv he.1 (P.coeff j)
  have hce : ∀ j, e (c j) = P.coeff j := fun j => Function.surjInv_eq he.1 _
  have h1 : ℓ (fun k => sumEqElim P.natDegree (fun j => c j k) (x k)) = 0 := by
    rw [rangeAlgebraMapGt_2 hc, ← hPx, aevalEqCoeff_16 P le_rfl]
    simp only [hce]
  have h2 : ∀ᶠ k in 𝒰, c P.natDegree k ≠ 0 :=
    valueNeZero_201 he (by rw [hce]; exact leadingCoeff_ne_zero.mpr hP)
  obtain ⟨k, hk1Impl, hk2Impl⟩ := (((hℓ.2 _).mp h1).and h2).exists
  exact valueNeZero_575 (hx k) ⟨P.natDegree, Finset.self_mem_range_succ _, hk2Impl⟩ hk1Impl

theorem zeroMemTranscendentalMem (he : SurjectiveCondition 𝒰 e) (hℓ : SurjectiveCondition 𝒰 ℓ)
    (hc : ∀ w, algebraMap K Ω (e w) = ℓ fun k => algebraMap (E k) (L k) (w k))
    (x : ∀ k, L k) (hx : ∀ k, Transcendental (E k) (x k)) (w : ∀ k, L k)
    (hw : ∀ k, w k ∈ (E k)⟮x k⟯) (halg : IsAlgebraic K⟮ℓ x⟯ (ℓ w)) : ℓ w ∈ K⟮ℓ x⟯ := by
  by_cases hw0 : ℓ w = 0
  · rw [hw0]
    exact zero_mem _
  have hxK := transcendentalInProof_56 he hℓ hc x hx
  obtain ⟨d, D, c, ⟨j0Impl, hj0, hc0⟩, hs⟩ := rangeEqZero_24 hxK hw0 halg
  set a : ℕ × ℕ → ∀ k, E k := fun ijImpl => Function.surjInv he.1 (c ijImpl)
  have hae : ∀ ijImpl, e (a ijImpl) = c ijImpl := fun ijImpl => Function.surjInv_eq he.1 _
  have h1 : ℓ (fun k => sumMemSubmodule d D (fun ijImpl => a ijImpl k) (x k) (w k)) = 0 := by
    rw [rangeAlgebraMapGt hc]
    simpa only [hae] using hs
  have h2 : ∀ᶠ k in 𝒰, a (0, j0Impl) k ≠ 0 := valueNeZero_201 he (by rw [hae]; exact hc0)
  have hS := ((hℓ.2 _).mp h1).and h2
  have hex : ∀ k, ∃ α β : ℕ → E k,
      (sumMemSubmodule d D (fun ijImpl => a ijImpl k) (x k) (w k) = 0 ∧ a (0, j0Impl) k ≠ 0) →
      (∃ j ∈ Finset.range (D + 1), β j ≠ 0) ∧ sumEqElim D β (x k) * w k = sumEqElim D α (x k) := by
    intro k
    by_cases hk : sumMemSubmodule d D (fun ijImpl => a ijImpl k) (x k) (w k) = 0 ∧ a (0, j0Impl) k ≠ 0
    · obtain ⟨α, β, h⟩ := rangeIdentity_290 (hx k) (hw k) ⟨j0Impl, hj0, hk.2⟩ hk.1
      exact ⟨α, β, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hk⟩
  choose α β hαβ using hex
  have hS' : ∀ᶠ k in 𝒰, (∃ j ∈ Finset.range (D + 1), β k j ≠ 0) ∧
      sumEqElim D (β k) (x k) * w k = sumEqElim D (α k) (x k) := hS.mono fun k hk => hαβ k hk
  have hq : sumEqElim D (fun j => e (fun k => β k j)) (ℓ x) ≠ 0 := by
    refine valueNeZero_575 hxK ?_
    by_contra hallImpl
    push Not at hallImpl
    have hz : ∀ᶠ k in 𝒰, ∀ j ∈ Finset.range (D + 1), β k j = 0 :=
      (Filter.eventually_all_finset _).mpr fun j hj => (he.2 _).mp (hallImpl j hj)
    obtain ⟨k, hk1Impl, hk2Impl⟩ := (hS'.and hz).exists
    obtain ⟨j, hj, hNeInProof⟩ := hk1Impl.1
    exact hNeInProof (hk2Impl j hj)
  have heq : sumEqElim D (fun j => e (fun k => β k j)) (ℓ x) * ℓ w =
      sumEqElim D (fun j => e (fun k => α k j)) (ℓ x) := by
    rw [← rangeAlgebraMapGt_2 hc D (fun j k => β k j), ← rangeAlgebraMapGt_2 hc D (fun j k => α k j), ← map_mul,
      ← sub_eq_zero, ← map_sub]
    exact (hℓ.2 _).mpr (hS'.mono fun k hk => sub_eq_zero.mpr hk.2)
  rw [mul_comm, ← eq_div_iff hq] at heq
  rw [heq]
  exact div_mem (sumMemMulMemMem_2 _ _ _) (sumMemMulMemMem_2 _ _ _)

end Limit

end arithmeticSmoothCurve_12

theorem arithmeticSmoothCurve_12 : ArithmeticSmoothCurveCondition_42 := by
  intro _ 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hℓ hc x hx
  exact ⟨Arithmetic.SmoothCurve.NodalFamilyLemmas.arithmeticSmoothCurve_12.transcendentalInProof_56 he hℓ hc x hx,
    fun w hw halg =>
      Arithmetic.SmoothCurve.NodalFamilyLemmas.arithmeticSmoothCurve_12.zeroMemTranscendentalMem he hℓ hc x hx w hw halg⟩

end Arithmetic.SmoothCurve.NodalFamilyLemmas
