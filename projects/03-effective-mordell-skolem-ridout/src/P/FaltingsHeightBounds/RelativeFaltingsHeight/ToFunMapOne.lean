module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.HdenseHdiff
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.EqZeroOrPosIsEmpty
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.Dual.NumberFieldMvPolynomialCondition_12

open MvPolynomial

section SystemLeadCondition

variable {ι R : Type} [CommRing R]

def mvPolynomialInProof_49 (i₀ : ι) (N : ℕ) (P : MvPolynomial ι R) : MvPolynomial ι R :=
  ∑ d ∈ Finset.range (N + 1), X i₀ ^ (N - d) * homogeneousComponent d P

theorem mvPolynomialIsHomogeneous_53 (i₀ : ι) (N : ℕ) (P : MvPolynomial ι R) :
    (mvPolynomialInProof_49 i₀ N P).IsHomogeneous N := by
  apply IsHomogeneous.sum
  intro d hd
  have hd' : d ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  have h := (isHomogeneous_X_pow i₀ (N - d)).mul (homogeneousComponent_isHomogeneous d P)
  rwa [Nat.sub_add_cancel hd'] at h

theorem aevalIdentity_78 {S : Type} [CommRing S] [Algebra R S] (i₀ : ι) {N : ℕ} {P : MvPolynomial ι R}
    (hN : P.totalDegree ≤ N) (v : ι → S) (hvImpl : v i₀ = 1) : aeval v (mvPolynomialInProof_49 i₀ N P) = aeval v P := by
  conv_rhs => rw [← sum_homogeneousComponent P]
  simp only [mvPolynomialInProof_49, map_sum, map_mul, map_pow, aeval_X, hvImpl, one_pow, one_mul]
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hN), Finset.sum_eq_zero (s := Finset.Ico _ _), add_zero]
  intro d hd
  rw [homogeneousComponent_eq_zero d P (by simp at hd; omega), map_zero]

theorem homogeneousComponentIdentity_12 {R' : Type} [CommRing R'] (f : R →+* R') (d : ℕ) (P : MvPolynomial ι R) :
    map f (homogeneousComponent d P) = homogeneousComponent d (map f P) := by
  ext m
  simp only [coeff_map, coeff_homogeneousComponent]
  split_ifs <;> simp

theorem mvPolynomialIdentity_550 {R' : Type} [CommRing R'] (f : R →+* R') (i₀ : ι) (N : ℕ) (P : MvPolynomial ι R) :
    map f (mvPolynomialInProof_49 i₀ N P) = mvPolynomialInProof_49 i₀ N (map f P) := by
  simp only [mvPolynomialInProof_49, map_sum, map_mul, map_pow, map_X, homogeneousComponentIdentity_12]

end SystemLeadCondition

section Cone

variable {ι : Type}

theorem evalIdentity_372 {L E : Type} [CommRing L] [CommRing E] (f : L →+* E) (v : ι → E) (P : MvPolynomial ι L)
    (d : ℕ) : (eval₂ (Polynomial.C.comp f) (fun c => Polynomial.X * Polynomial.C (v c)) P).coeff d =
      eval₂ f v (homogeneousComponent d P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial m r =>
    have hP : homogeneousComponent d (monomial m r) = if m.degree = d then monomial m r else 0 := by
      ext n
      rw [coeff_homogeneousComponent, coeff_monomial]
      by_cases hmn : m = n
      · subst hmn
        by_cases h : m.degree = d <;> simp [h, coeff_monomial]
      · by_cases h : m.degree = d <;> simp [h, hmn, coeff_monomial]
    have hdegImpl : m.degree = ∑ i ∈ m.support, m i := rfl
    have hprodImpl : (m.prod fun c e => (Polynomial.X * Polynomial.C (v c)) ^ e) =
        Polynomial.C (m.prod fun c e => v c ^ e) * Polynomial.X ^ m.degree := by
      simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Polynomial.C_pow,
        ← map_prod, hdegImpl]
      ring
    rw [hP, eval₂_monomial, hprodImpl, RingHom.comp_apply, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow]
    by_cases h : m.degree = d
    · rw [if_pos h.symm, if_pos h, eval₂_monomial]
    · rw [if_neg (Ne.symm h), if_neg h, eval₂_zero]
  | add p q hp hq => simp only [eval₂_add, Polynomial.coeff_add, hp, hq, map_add]

theorem evalIff_46 {L E : Type} [Field L] [Field E] (f : L →+* E) (v : ι → E)
    (I : Ideal (MvPolynomial ι L)) (hhom : ∀ P ∈ I, ∀ d, homogeneousComponent d P ∈ I)
    (hrel : ∀ P d, P.IsHomogeneous d → (eval₂ f v P = 0 ↔ P ∈ I)) (P : MvPolynomial ι L) :
    eval₂ ((algebraMap E (RatFunc E)).comp f) (fun c => RatFunc.X * algebraMap E (RatFunc E) (v c)) P = 0 ↔
      P ∈ I := by
  classical
  set Q := eval₂ (Polynomial.C.comp f) (fun c => Polynomial.X * Polynomial.C (v c)) P with hQ
  have hmapImpl : eval₂ ((algebraMap E (RatFunc E)).comp f) (fun c => RatFunc.X * algebraMap E (RatFunc E) (v c)) P =
      algebraMap (Polynomial E) (RatFunc E) Q := by
    rw [hQ, eval₂_comp_left]
    congr 1
    funext c
    simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    exact mul_comm _ _
  rw [hmapImpl, map_eq_zero_iff _ (RatFunc.algebraMap_injective E)]
  constructor
  · intro h0
    rw [← sum_homogeneousComponent P]
    refine Ideal.sum_mem _ fun d _ => (hrel _ d (homogeneousComponent_isHomogeneous d P)).1 ?_
    rw [← evalIdentity_372, ← hQ, h0, Polynomial.coeff_zero]
  · intro hP
    ext d
    rw [Polynomial.coeff_zero, hQ, evalIdentity_372]
    exact (hrel _ d (homogeneousComponent_isHomogeneous d P)).2 (hhom P hP d)

end Cone

section Constants

variable {ι : Type}

theorem cMemL (L : IntermediateField ℚ AlgebraicClosureCarrier) (c : AlgebraicClosureCarrier)
    (h : ∀ σ : AlgebraicClosureCarrier ≃ₐ[ℚ] AlgebraicClosureCarrier, (∀ l ∈ L, σ l = l) → σ c = c) : c ∈ L := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
  intro σ hσ
  exact h σ fun l hl => by simpa using (mem_fixingSubgroup_iff _).1 hσ l hl

theorem algebraMapMemSubmodule (L : IntermediateField ℚ AlgebraicClosureCarrier) (G : Set (MvPolynomial ι AlgebraicClosureCarrier)) (hG : ∀ P ∈ G, ∀ m, P.coeff m ∈ L)
    (σ : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier) (hσ : ∀ l ∈ L, σ l = l) : ∀ P ∈ Ideal.span G, map σ P ∈ Ideal.span G := by
  intro P hP
  induction hP using Submodule.span_induction with
  | mem P hP =>
    have h : map σ P = P := by
      ext m
      rw [coeff_map, hσ _ (hG P hP m)]
    rw [h]
    exact Ideal.subset_span hP
  | zero => rw [map_zero]; exact zero_mem _
  | add P Q _ _ hP hQ => rw [map_add]; exact add_mem hP hQ
  | smul a P _ hP => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hP

theorem cMemL_2 {E : Type} [Field E] [Algebra AlgebraicClosureCarrier E] (L : IntermediateField ℚ AlgebraicClosureCarrier) (x : ι → E) (i₀ : ι)
    (hx₀ : x i₀ = 1) (I : Ideal (MvPolynomial ι AlgebraicClosureCarrier)) (hI : ∀ P d, P.IsHomogeneous d → (aeval x P = 0 ↔ P ∈ I))
    (hstab : ∀ σ : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier, (∀ l ∈ L, σ l = l) → ∀ P ∈ I, map σ P ∈ I) (r s : MvPolynomial ι L) (c : AlgebraicClosureCarrier)
    (hs : aeval x (map (algebraMap L AlgebraicClosureCarrier) s) ≠ 0)
    (h : aeval x (map (algebraMap L AlgebraicClosureCarrier) r) = algebraMap AlgebraicClosureCarrier E c * aeval x (map (algebraMap L AlgebraicClosureCarrier) s)) :
    c ∈ L := by
  classical
  set a := algebraMap L AlgebraicClosureCarrier
  set P : MvPolynomial ι AlgebraicClosureCarrier := map a r - C c * map a s with hPdef
  have hP0 : aeval x P = 0 := by simp [hPdef, h, aeval_C]
  set N := P.totalDegree
  have hH : mvPolynomialInProof_49 i₀ N P ∈ I :=
    (hI _ N (mvPolynomialIsHomogeneous_53 i₀ N P)).1 (by rw [aevalIdentity_78 i₀ le_rfl x hx₀, hP0])
  apply cMemL L c
  intro σ hσ
  have hσ' : ∀ l ∈ L, (σ : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier) l = l := hσ
  have hHstabIdentity := hstab _ hσ' _ hH
  rw [mvPolynomialIdentity_550] at hHstabIdentity
  have hdegImpl : (map (σ : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier) P).totalDegree ≤ N :=
    totalDegree_le_of_support_subset (support_map_subset _ _)
  have h0 := (hI _ N (mvPolynomialIsHomogeneous_53 i₀ N _)).2 hHstabIdentity
  rw [aevalIdentity_78 i₀ hdegImpl x hx₀] at h0
  have hAdjoinRootIdentity : (σ : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier).comp a = a := by
    ext l
    exact hσ l l.2
  have hAlgebraMapIdentity_46 : map (σ : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier) P = map a r - C (σ c) * map a s := by
    simp only [hPdef, map_sub, map_mul, map_C, map_map, hAdjoinRootIdentity]
    rfl
  rw [hAlgebraMapIdentity_46] at h0
  simp only [map_sub, map_mul, aeval_C] at h0
  rw [h] at h0
  have h1 : (algebraMap AlgebraicClosureCarrier E c - algebraMap AlgebraicClosureCarrier E (σ c)) * aeval x (map a s) = 0 := by
    rw [← h0]
    ring
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact ((algebraMap AlgebraicClosureCarrier E).injective (sub_eq_zero.1 h2)).symm
  · exact absurd h2 hs

end Constants

section Field

def toFunMapOne_12 {L E F : Type} [Field L] [Field E] [Field F] [Algebra L F] (e : E →+* F) (K : IntermediateField L F)
    (hK : ∀ k : K, ∃ a, e a = k) : K →+* E where
  toFun k := (hK k).choose
  map_one' := e.injective (by rw [(hK 1).choose_spec, map_one]; rfl)
  map_mul' k l := e.injective (by rw [map_mul, (hK _).choose_spec, (hK _).choose_spec, (hK _).choose_spec]; rfl)
  map_zero' := e.injective (by rw [(hK 0).choose_spec, map_zero]; rfl)
  map_add' k l := e.injective (by rw [map_add, (hK _).choose_spec, (hK _).choose_spec, (hK _).choose_spec]; rfl)

theorem kIdentity_9 {L E F : Type} [Field L] [Field E] [Field F] [Algebra L F] (e : E →+* F) (K : IntermediateField L F)
    (hK : ∀ k : K, ∃ a, e a = k) (k : K) : e (toFunMapOne_12 e K hK k) = k :=
  (hK k).choose_spec

end Field

section Relations

variable [Algebra AlgebraicClosureCarrier ℂ] {g M : ℕ}

theorem algebraMapIff_34 (τ : Matrix (Fin g) (Fin g) ℂ) {L : Type} [Field L] (a : L →+* AlgebraicClosureCarrier)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) :
    P ∈ idealMvPolynomial_3 L ((algebraMap AlgebraicClosureCarrier ℂ).comp a) τ M ↔
      map a P ∈ idealMvPolynomial_3 AlgebraicClosureCarrier (algebraMap AlgebraicClosureCarrier ℂ) τ M := by
  simp only [idealMvPolynomial_3, RingHom.mem_ker, coe_eval₂Hom, eval₂_map, RingHom.comp_assoc]

theorem algebraMapInProof_73 (τ : Matrix (Fin g) (Fin g) ℂ) (L : IntermediateField ℚ AlgebraicClosureCarrier)
    (G : Set (MvPolynomial (CharZeroDerivationRankGermData g M) AlgebraicClosureCarrier))
    (hgen : Ideal.span G = idealMvPolynomial_3 AlgebraicClosureCarrier (algebraMap AlgebraicClosureCarrier ℂ) τ M)
    (hC : idealMvPolynomial_3 ℂ (RingHom.id ℂ) τ M ≤
      Ideal.map (map (algebraMap AlgebraicClosureCarrier ℂ)) (idealMvPolynomial_3 AlgebraicClosureCarrier (algebraMap AlgebraicClosureCarrier ℂ) τ M))
    (hG : ∀ P ∈ G, ∀ m, P.coeff m ∈ L) :
    IdealMvPolynomialCondition_10 L ((algebraMap AlgebraicClosureCarrier ℂ).comp (algebraMap L AlgebraicClosureCarrier)) τ M := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro P hP
    rw [Ideal.mem_comap]
    simp only [idealMvPolynomial_3, RingHom.mem_ker, coe_eval₂Hom, eval₂_map, RingHom.comp_id] at hP ⊢
    exact hP
  · refine hC.trans ?_
    rw [← hgen, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨P, hP, rfl⟩
    have hcoefImpl : (P.coeffs : Set AlgebraicClosureCarrier) ⊆ Set.range (algebraMap L AlgebraicClosureCarrier) := by
      intro c hc
      obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
      exact ⟨⟨_, hG P hP m⟩, rfl⟩
    obtain ⟨P', rfl⟩ := mem_range_map_iff_coeffs_subset.2 hcoefImpl
    rw [map_map]
    apply Ideal.mem_map_of_mem
    rw [algebraMapIff_34, ← hgen]
    exact Ideal.subset_span hP

end Relations

theorem hclosHEven_2 (hgen : MatrixDenseRangeCondition) : ArithmeticAbelianHeightsCondition_360 := by
  intro hpts hclos _ g M hM τ hEven hτ E _ _ x hx hg S
  classical
  obtain ⟨hNeInProof, -, -, hdenseImpl, -, hdiff⟩ := hpts g M hM τ hEven hτ
  have hHdenseIdentity := hgen g M τ hg hM hτ hNeInProof hdenseImpl fun c => (hdiff c).1
  obtain ⟨G, hG⟩ : (idealMvPolynomial_3 AlgebraicClosureCarrier (algebraMap AlgebraicClosureCarrier ℂ) τ M).FG := IsNoetherian.noetherian _
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : CharZeroDerivationRankGermData g M → AlgebraicClosureCarrier, ArithmeticAbelianHeightsCondition (algebraMap AlgebraicClosureCarrier ℂ) (expInProof M τ) y₀ := by
    obtain ⟨y₀, hy₀⟩ := hτ.2 M 0 hM
    have hper : mapsToIdentity τ 0 = 0 := by
      funext j
      simp [mapsToIdentity, Matrix.mulVec, dotProduct]
    rw [hper] at hy₀
    exact ⟨y₀, hy₀⟩
  obtain ⟨κ, hκ⟩ := hy₀
  obtain ⟨isOfFinOrderInProof_8, isPrimitiveRoot_16⟩ : ∃ ζ : AlgebraicClosureCarrier, IsPrimitiveRoot ζ (M ^ 2) := by
    haveI : NeZero ((M ^ 2 : ℕ) : AlgebraicClosureCarrier) := ⟨by exact_mod_cast (pow_pos hM 2).ne'⟩
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic (M ^ 2) AlgebraicClosureCarrier)
      (by rw [Polynomial.degree_cyclotomic]; exact_mod_cast (Nat.totient_pos.2 (pow_pos hM 2)).ne')
    exact ⟨ζ, Polynomial.isRoot_cyclotomic_iff.1 hζ⟩
  have hrep : ∀ e : E, ∃ r t : MvPolynomial (CharZeroDerivationRankGermData g M) AlgebraicClosureCarrier, e = aeval x r / aeval x t := fun e =>
    (IntermediateField.mem_adjoin_range_iff (F := AlgebraicClosureCarrier) x e).1 (hx.1 ▸ IntermediateField.mem_top)
  choose num den hnd using hrep
  let T : Finset AlgebraicClosureCarrier := G.biUnion coeffs ∪ Finset.univ.image y₀ ∪ {isOfFinOrderInProof_8} ∪
    S.biUnion fun e => (num e).coeffs ∪ (den e).coeffs
  let L : IntermediateField ℚ AlgebraicClosureCarrier := IntermediateField.adjoin ℚ (T : Set AlgebraicClosureCarrier)
  haveI : FiniteDimensional ℚ L :=
    IntermediateField.finiteDimensional_adjoin fun c _ => Algebra.IsIntegral.isIntegral c
  haveI : NumberField L := {}
  have hT : ∀ c ∈ T, c ∈ L := fun c hc => IntermediateField.subset_adjoin ℚ _ hc
  have hCoeffEqBy_12 : ∀ P : MvPolynomial (CharZeroDerivationRankGermData g M) AlgebraicClosureCarrier, (∀ c ∈ P.coeffs, c ∈ T) → ∀ m, P.coeff m ∈ L := by
    intro P hP m
    by_cases h0 : P.coeff m = 0
    · rw [h0]
      exact zero_mem _
    · exact hT _ (hP _ (coeff_mem_coeffs m h0))
  have hlift : ∀ P : MvPolynomial (CharZeroDerivationRankGermData g M) AlgebraicClosureCarrier, (∀ m, P.coeff m ∈ L) →
      ∃ P' : MvPolynomial (CharZeroDerivationRankGermData g M) L, map (algebraMap L AlgebraicClosureCarrier) P' = P := by
    intro P hP
    have hcoefImpl : (P.coeffs : Set AlgebraicClosureCarrier) ⊆ Set.range (algebraMap L AlgebraicClosureCarrier) := by
      intro c hc
      obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
      exact ⟨⟨_, hP m⟩, rfl⟩
    exact mem_range_map_iff_coeffs_subset.2 hcoefImpl
  have logMax_19 : ∀ P ∈ (G : Set (MvPolynomial (CharZeroDerivationRankGermData g M) AlgebraicClosureCarrier)), ∀ m, P.coeff m ∈ L := fun P hP =>
    hCoeffEqBy_12 P fun c hc => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨P, hP, hc⟩)))
  letI letIRatFunc : Algebra L (RatFunc E) :=
    ((algebraMap E (RatFunc E)).comp ((algebraMap AlgebraicClosureCarrier E).comp (algebraMap L AlgebraicClosureCarrier))).toAlgebra
  let ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] RatFunc E :=
    aeval fun c => RatFunc.X * algebraMap E (RatFunc E) (x c)
  have hcone : RingHomKerCondition L ((algebraMap AlgebraicClosureCarrier ℂ).comp (algebraMap L AlgebraicClosureCarrier)) τ M (RatFunc E) ρ := by
    ext P
    rw [RingHom.mem_ker]
    refine evalIff_46 ((algebraMap AlgebraicClosureCarrier E).comp (algebraMap L AlgebraicClosureCarrier)) x _ ?_ ?_ P
    · intro P hP d
      exact eqZeroOrPosIsEmpty g M hg L _ τ hτ.1 P hP d
    · intro P d hNatDegreeLeN
      rw [algebraMapIff_34, ← hx.2.2 _ d (hNatDegreeLeN.map _), aeval_def, eval₂_map]
  have infinitePlaceInProof_41 : ∀ c, ρ (X c) / ρ (X (arithmeticAbelianHeights_5 hM)) = algebraMap E (RatFunc E) (x c) := by
    intro c
    simp only [ρ, aeval_X, hx.2.1, map_one, mul_one]
    exact mul_div_cancel_left₀ _ RatFunc.X_ne_zero
  have hi : (fun c => ρ (X c) / ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : CharZeroDerivationRankGermData g M))) =
      fun c => algebraMap E (RatFunc E) (x c) := funext infinitePlaceInProof_41
  have hKmemImpl : ∀ k ∈ intermediateFieldInProof_4 hM ρ, ∃ r t : MvPolynomial (CharZeroDerivationRankGermData g M) L,
      k = algebraMap E (RatFunc E) (eval₂ ((algebraMap AlgebraicClosureCarrier E).comp (algebraMap L AlgebraicClosureCarrier)) x r) /
        algebraMap E (RatFunc E) (eval₂ ((algebraMap AlgebraicClosureCarrier E).comp (algebraMap L AlgebraicClosureCarrier)) x t) := by
    intro k hk
    rw [intermediateFieldInProof_4, hi] at hk
    obtain ⟨r, t, rfl⟩ := (IntermediateField.mem_adjoin_range_iff (F := L) _ k).1 hk
    refine ⟨r, t, ?_⟩
    rw [aeval_def, aeval_def, eval₂_comp_left, eval₂_comp_left]
    rfl
  have hK : ∀ k : intermediateFieldInProof_4 hM ρ, ∃ b, algebraMap E (RatFunc E) b = k := by
    rintro ⟨k, hk⟩
    obtain ⟨r, t, rfl⟩ := hKmemImpl k hk
    exact ⟨_, map_div₀ _ _ _⟩
  let ψ : intermediateFieldInProof_4 hM ρ →+* E := toFunMapOne_12 (algebraMap E (RatFunc E)) _ hK
  have hψ : ∀ k, algebraMap E (RatFunc E) (ψ k) = k := kIdentity_9 _ _ hK
  have hAlgebraMapIdentity_25 : ψ.comp (algebraMap L (intermediateFieldInProof_4 hM ρ)) = (algebraMap AlgebraicClosureCarrier E).comp (algebraMap L AlgebraicClosureCarrier) := by
    ext l
    apply (algebraMap E (RatFunc E)).injective
    rw [RingHom.comp_apply, hψ]
    rfl
  have hRenameIdentity_3 : ∀ c, ψ (expInProof_10 hM ρ c) = x c := by
    intro c
    apply (algebraMap E (RatFunc E)).injective
    rw [hψ]
    exact infinitePlaceInProof_41 c
  have hMvPolynomial_5 : ∀ P : MvPolynomial (CharZeroDerivationRankGermData g M) L,
      ψ (aeval (expInProof_10 hM ρ) P) = eval₂ ((algebraMap AlgebraicClosureCarrier E).comp (algebraMap L AlgebraicClosureCarrier)) x P := by
    intro P
    rw [aeval_def, eval₂_comp_left, hAlgebraMapIdentity_25]
    congr 1
    funext c
    exact hRenameIdentity_3 c
  have hclosureImpl_2 : IsCompositumAlgebraMapCondition (algebraMap L AlgebraicClosureCarrier) ψ := by
    refine hclos L (intermediateFieldInProof_4 hM ρ) E (algebraMap L AlgebraicClosureCarrier) ψ ?_ hAlgebraMapIdentity_25 ?_
    · intro k hk
      have hint : IsIntegral AlgebraicClosureCarrier (ψ k) := by
        obtain ⟨p, hpmImpl, hp⟩ := hk
        refine ⟨p.map (algebraMap L AlgebraicClosureCarrier), hpmImpl.map _, ?_⟩
        rw [Polynomial.eval₂_map, ← hAlgebraMapIdentity_25, ← Polynomial.hom_eval₂, hp, map_zero]
      obtain ⟨c, hc⟩ : ψ k ∈ (algebraMap AlgebraicClosureCarrier E).range :=
        minpoly.mem_range_of_degree_eq_one (A := AlgebraicClosureCarrier) (x := ψ k)
          (IsAlgClosed.degree_eq_one_of_irreducible AlgebraicClosureCarrier (minpoly.irreducible hint))
      obtain ⟨r, t, hrtImpl⟩ := hKmemImpl k k.2
      have hEvalIdentity_15 : ψ k = eval₂ ((algebraMap AlgebraicClosureCarrier E).comp (algebraMap L AlgebraicClosureCarrier)) x r /
          eval₂ ((algebraMap AlgebraicClosureCarrier E).comp (algebraMap L AlgebraicClosureCarrier)) x t := by
        apply (algebraMap E (RatFunc E)).injective
        rw [hψ, map_div₀]
        exact hrtImpl
      by_cases ht : eval₂ ((algebraMap AlgebraicClosureCarrier E).comp (algebraMap L AlgebraicClosureCarrier)) x t = 0
      · rw [ht, div_zero] at hEvalIdentity_15
        exact ⟨0, ψ.injective (by rw [hEvalIdentity_15, map_zero, map_zero])⟩
      · have hAlgebraMapLeT : c ∈ L := by
          refine cMemL_2 L x (arithmeticAbelianHeights_5 hM) hx.2.1 _ (fun P d hP => hx.2.2 P d hP) ?_ r t c ?_ ?_
          · intro σ hσ P hP
            rw [← hG] at hP ⊢
            exact algebraMapMemSubmodule L _ logMax_19 σ hσ P hP
          · rwa [aeval_def, eval₂_map]
          · rw [aeval_def, eval₂_map, aeval_def, eval₂_map]
            exact ((eq_div_iff ht).1 (hc.trans hEvalIdentity_15)).symm
        refine ⟨⟨c, hAlgebraMapLeT⟩, ψ.injective ?_⟩
        rw [← RingHom.comp_apply ψ, hAlgebraMapIdentity_25]
        exact hc
    · rw [eq_top_iff, ← hx.1]
      apply IntermediateField.adjoin_le_iff.2
      rintro _ ⟨c, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨expInProof_10 hM ρ c, hRenameIdentity_3 c⟩
  have hS : (S : Set E) ⊆ Set.range ψ := by
    intro e he
    have hmem : ∀ c ∈ (num e).coeffs ∪ (den e).coeffs, c ∈ T := fun c hc =>
      Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, he, hc⟩)
    obtain ⟨r, hr⟩ := hlift _ (hCoeffEqBy_12 _ fun c hc => hmem c (Finset.mem_union_left _ hc))
    obtain ⟨t, ht⟩ := hlift _ (hCoeffEqBy_12 _ fun c hc => hmem c (Finset.mem_union_right _ hc))
    refine ⟨aeval (expInProof_10 hM ρ) r / aeval (expInProof_10 hM ρ) t, ?_⟩
    rw [map_div₀, hMvPolynomial_5, hMvPolynomial_5]
    conv_rhs => rw [hnd e, ← hr, ← ht, aeval_def, eval₂_map, aeval_def, eval₂_map]
  have hIsPrimitiveRootEqMapOfInjective : isOfFinOrderInProof_8 ∈ L := hT _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
  have hyL : ∀ c, y₀ c ∈ L := fun c =>
    hT _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ c)))))
  refine ⟨L, inferInstance, inferInstance, algebraMap L AlgebraicClosureCarrier, fun c => ⟨y₀ c, hyL c⟩, RatFunc E, inferInstance,
    letIRatFunc, ρ, ψ, ⟨κ, hκ⟩, ⟨⟨isOfFinOrderInProof_8, hIsPrimitiveRootEqMapOfInjective⟩, IsPrimitiveRoot.of_map_of_injective (f := algebraMap L AlgebraicClosureCarrier) isPrimitiveRoot_16
      (algebraMap L AlgebraicClosureCarrier).injective⟩,
    algebraMapInProof_73 τ L _ hG hHdenseIdentity logMax_19, hcone, hclosureImpl_2, hS, hRenameIdentity_3⟩

end Arithmetic.AbelianHeights.Dual.NumberFieldMvPolynomialCondition_12

namespace Arithmetic.AbelianHeights.Dual

public theorem hclosHEven : ArithmeticAbelianHeightsCondition_360 :=
  NumberFieldMvPolynomialCondition_12.hclosHEven_2 NumberFieldMvPolynomialCondition_12.hdenseHdiff

end Arithmetic.AbelianHeights.Dual
