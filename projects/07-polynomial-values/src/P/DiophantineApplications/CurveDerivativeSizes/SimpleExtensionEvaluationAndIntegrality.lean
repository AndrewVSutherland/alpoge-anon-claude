module
public import P.DiophantineApplications.CurveDerivativeSizes.ArithmeticConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open Polynomial IntermediateField Arithmetic.V Corollaries.Curves

namespace CharZeroMonicCondition_4

section Field
variable {k K : Type} [Field k] [Field K] [Algebra k K] {G : k[X][X]} {t y : K}

theorem adjoinEqTop_18 (hM : IsModel G t y) : adjoin (↥k⟮t⟯) {y} = ⊤ := by
  have h := adjoin_simple_adjoin_simple k t y
  rw [hM.adjoin_eq] at h
  ext x
  simp only [IntermediateField.mem_top, iff_true]
  have hx : x ∈ (⊤ : IntermediateField k K) := IntermediateField.mem_top
  rw [← h] at hx
  exact hx

theorem instFiniteDimensionalFractionRing (hM : IsModel G t y) : FiniteDimensional k⟮t⟯ K :=
  Module.finite_of_finrank_pos (hM.natDegree_eq ▸ hM.natDegree_pos)

theorem isIntegralEqNatDegree (hM : IsModel G t y) : (minpoly k⟮t⟯ y).natDegree = G.natDegree := by
  have := instFiniteDimensionalFractionRing hM
  rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite _ y), adjoinEqTop_18 hM,
    IntermediateField.finrank_top', hM.natDegree_eq]

def toGeneralPositionImpl (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (t : K) : k[X] →+* k⟮t⟯ :=
  (aeval (AdjoinSimple.gen k t)).toRingHom

theorem algebraMapEqAeval_24 : (algebraMap k⟮t⟯ K).comp (toGeneralPositionImpl k t) = (aeval t).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [toGeneralPositionImpl]
  · simp [toGeneralPositionImpl]

theorem rEqZero_6 (hM : IsModel G t y) {r : k[X][X]} (hr : r.natDegree < G.natDegree)
    (h : r.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = 0) : r = 0 := by
  by_contra hNeInProof
  have hinj : Function.Injective (toGeneralPositionImpl k t) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    apply (transcendental_iff.mp hM.transcendental) p
    have := congrArg (algebraMap k⟮t⟯ K) hp
    rw [map_zero, ← RingHom.comp_apply, algebraMapEqAeval_24] at this
    exact this
  have hq : r.map (toGeneralPositionImpl k t) ≠ 0 := by
    rwa [Ne, Polynomial.map_eq_zero_iff hinj]
  have hy : aeval y (r.map (toGeneralPositionImpl k t)) = 0 := by
    rw [aeval_def, eval₂_map, algebraMapEqAeval_24]
    exact h
  have := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hq hy)
  rw [isIntegralEqNatDegree hM, natDegree_map_eq_of_injective hinj] at this
  omega

theorem qNeAeval_5 (hM : IsModel G t y) (g : K) : ∃ Q : k[X], Q ≠ 0 ∧ ∃ P : k[X][X],
    aeval t Q * g = P.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y := by
  have := instFiniteDimensionalFractionRing hM
  let S : Subalgebra k⟮t⟯ K :=
    { carrier := {g | ∃ Q : k[X], Q ≠ 0 ∧ ∃ P : k[X][X],
        aeval t Q * g = P.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y}
      mul_mem' := by
        rintro a b ⟨Q₁, hQ₁, P₁, h₁⟩ ⟨Q₂, hQ₂, P₂, h₂⟩
        refine ⟨Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, P₁ * P₂, ?_⟩
        rw [eval₂_mul, ← h₁, ← h₂, map_mul]
        ring
      one_mem' := ⟨1, one_ne_zero, 1, by simp⟩
      add_mem' := by
        rintro a b ⟨Q₁, hQ₁, P₁, h₁⟩ ⟨Q₂, hQ₂, P₂, h₂⟩
        refine ⟨Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, C Q₂ * P₁ + C Q₁ * P₂, ?_⟩
        rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, ← h₁, ← h₂, map_mul]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        ring
      zero_mem' := ⟨1, one_ne_zero, 0, by simp⟩
      algebraMap_mem' := by
        intro c
        obtain ⟨r, s, hc⟩ := (mem_adjoin_simple_iff k (c : K)).mp c.2
        show ∃ Q : k[X], Q ≠ 0 ∧ ∃ P : k[X][X],
          aeval t Q * (c : K) = P.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y
        by_cases hs : aeval t s = 0
        · exact ⟨1, one_ne_zero, 0, by simp [hc, hs]⟩
        · refine ⟨s, fun h => hs (by simp [h]), C r, ?_⟩
          rw [hc, eval₂_C]
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          field_simp }
  have hy : y ∈ S := ⟨1, one_ne_zero, X, by simp⟩
  have htop : Algebra.adjoin k⟮t⟯ {y} = ⊤ := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic (IsIntegral.of_finite _ y).isAlgebraic,
      adjoinEqTop_18 hM, top_toSubalgebra]
  have hg : g ∈ Algebra.adjoin k⟮t⟯ {y} := htop ▸ Algebra.mem_top
  exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hy) hg

end Field

section Pseudo
variable {R : Type} [CommRing R]

theorem natDegreeLeLeadingCoeff (G : R[X]) (hG : 0 < G.natDegree) (n : ℕ) : ∀ p : R[X], p.natDegree ≤ n →
    ∃ (e : ℕ) (q : R[X]), (C G.leadingCoeff ^ e * p - q * G).natDegree < G.natDegree := by
  induction n with
  | zero => exact fun p hp => ⟨0, 0, by simpa using hp.trans_lt hG⟩
  | succ n ih =>
    intro p hp
    by_cases hlt : p.natDegree < G.natDegree
    · exact ⟨0, 0, by simpa using hlt⟩
    rw [not_lt] at hlt
    set d := p.natDegree with hd
    set p' := C G.leadingCoeff * p - C p.leadingCoeff * (G * X ^ (d - G.natDegree)) with hp'
    have hle : p'.natDegree ≤ d := by
      refine (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_le _ _) ?_)
      refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans ?_)
      have := natDegree_X_pow_le (R := R) (d - G.natDegree)
      omega
    have hcoeff : p'.coeff d = 0 := by
      rw [hp', coeff_sub, coeff_C_mul, coeff_C_mul, coeff_mul_X_pow']
      split_ifs with h
      · rw [show d - (d - G.natDegree) = G.natDegree by omega, coeff_natDegree]
        exact sub_eq_zero.mpr (mul_comm _ _)
      · omega
    obtain ⟨e, q, h⟩ := ih p' ((natDegree_le_pred hle hcoeff).trans (by omega))
    refine ⟨e + 1, q + C G.leadingCoeff ^ e * C p.leadingCoeff * X ^ (d - G.natDegree), ?_⟩
    convert h using 2
    rw [hp']
    ring

end Pseudo

section Coeffs
variable {k F : Type} [Field k] [Field F]

def supportBiUnion_3 [DecidableEq k] (p : k[X][X]) : Finset k := p.support.biUnion fun i => (p.coeff i).coeffs

theorem rangeNonneg {A : Subring k} {p : k[X]} (h : ∀ c ∈ p.coeffs, c ∈ A) (j : ℕ) : p.coeff j ∈ A := by
  by_cases hj : p.coeff j = 0
  · rw [hj]
    exact A.zero_mem
  · exact h _ (coeff_mem_coeffs hj)

theorem coeffMemA_3 [DecidableEq k] {A : Subring k} {p : k[X][X]} (h : ∀ c ∈ supportBiUnion_3 p, c ∈ A) (i j : ℕ) :
    (p.coeff i).coeff j ∈ A := by
  by_cases hi : p.coeff i = 0
  · rw [hi, coeff_zero]
    exact A.zero_mem
  · exact rangeNonneg (fun c hc => h c (Finset.mem_biUnion.mpr ⟨i, mem_support_iff.mpr hi, hc⟩)) j

theorem existsBaseChangeToAffine (A : Subring k) (p : k[X]) (h : ∀ j, p.coeff j ∈ A) : ∃ q : A[X], q.map A.subtype = p :=
  (mem_lifts p).mp ((lifts_iff_coeff_lifts p).mpr fun n => ⟨⟨_, h n⟩, rfl⟩)

theorem mapRingHomEqP (A : Subring k) (p : k[X][X]) (h : ∀ i j, (p.coeff i).coeff j ∈ A) :
    ∃ q : A[X][X], q.map (mapRingHom A.subtype) = p :=
  (mem_lifts p).mp ((lifts_iff_coeff_lifts p).mpr fun n => existsBaseChangeToAffine A _ (h n))

theorem monomialEqQ {R : Type} [Semiring R] (s : Finset ℕ) (f : ℕ → R) (q : R[X]) (hs : ∀ i ∉ s, f i = 0)
    (hq : ∀ i, q.coeff i = f i) : ∑ i ∈ s, monomial i (f i) = q := by
  ext n
  rw [finsetSum_coeff, hq]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (hs n h).symm

theorem evalIdentity_13 (z : PointImpl k F) (a : z.A) : z.val (a : k) = z.φ a := by
  simp [PointImpl.val]

theorem supportMonomialIdentity_25 (z : PointImpl k F) (p : z.A[X]) : supportMonomial_8 z (p.map z.A.subtype) = p.map z.φ := by
  unfold supportMonomial_8
  simp only [coeff_map, Subring.coe_subtype, evalIdentity_13]
  apply monomialEqQ
  · intro i hi
    rw [mem_support_iff, not_not, coeff_map, Subring.coe_subtype, ZeroMemClass.coe_eq_zero] at hi
    rw [hi, map_zero]
  · intro i
    rw [coeff_map]

theorem specEqMapRingHom (z : PointImpl k F) (p : z.A[X][X]) :
    spec z (p.map (mapRingHom z.A.subtype)) = p.map (mapRingHom z.φ) := by
  unfold spec
  simp only [coeff_map, coe_mapRingHom, supportMonomialIdentity_25]
  apply monomialEqQ
  · intro i hi
    rw [mem_support_iff, not_not, coeff_map, coe_mapRingHom,
      Polynomial.map_eq_zero_iff (Subring.subtype_injective _)] at hi
    rw [hi, Polynomial.map_zero]
  · intro i
    rw [coeff_map, coe_mapRingHom]

theorem polynomialEqEval_5 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x y : S) (p : R[X][X]) :
    (p.map (mapRingHom f)).evalEval x y = p.eval₂ (eval₂RingHom f x) y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, evalEval_add]
  | monomial n a => simp [evalEval, eval_map]

end Coeffs

section Kernel
variable {k K F : Type} [Field k] [Field K] [Algebra k K] [Field F] {G : k[X][X]} {t y : K}

theorem evalEqZero_9 (hM : IsModel G t y) {A : Type} [CommRing A] {ι : A →+* k} (hι : Function.Injective ι)
    (φ : A →+* F) {G₁ : A[X][X]} (hG₁ : G₁.map (mapRingHom ι) = G) {t' y' : F}
    (evalRingHomInProof_6 : G₁.eval₂ (eval₂RingHom φ t') y' = 0) (hℓ : G₁.leadingCoeff.eval₂ φ t' ≠ 0) (p : A[X][X])
    (hp : p.eval₂ ((aeval t : k[X] →ₐ[k] K).toRingHom.comp (mapRingHom ι)) y = 0) :
    p.eval₂ (eval₂RingHom φ t') y' = 0 := by
  have hinj : Function.Injective (mapRingHom ι) := map_injective ι hι
  have hdegImpl : G₁.natDegree = G.natDegree := by rw [← hG₁, natDegree_map_eq_of_injective hinj]
  have hG0Impl : G₁.eval₂ ((aeval t : k[X] →ₐ[k] K).toRingHom.comp (mapRingHom ι)) y = 0 := by
    rw [← eval₂_map, hG₁]
    exact hM.root
  obtain ⟨e, q, hr⟩ := natDegreeLeLeadingCoeff G₁ (hdegImpl ▸ hM.natDegree_pos) p.natDegree p le_rfl
  set r := C G₁.leadingCoeff ^ e * p - q * G₁ with maxInProof_116
  have hr0 : r.map (mapRingHom ι) = 0 := by
    apply rEqZero_6 hM
    · rw [natDegree_map_eq_of_injective hinj, ← hdegImpl]
      exact hr
    · rw [eval₂_map, maxInProof_116, eval₂_sub, eval₂_mul, eval₂_mul, hp, hG0Impl, mul_zero, mul_zero, sub_zero]
  rw [Polynomial.map_eq_zero_iff hinj, maxInProof_116, sub_eq_zero] at hr0
  have h := congrArg (eval₂ (eval₂RingHom φ t') y') hr0
  rw [eval₂_mul, eval₂_mul, evalRingHomInProof_6, mul_zero, eval₂_pow, eval₂_C, coe_eval₂RingHom] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hℓ)

end Kernel

section Loc
variable {D K F : Type} [CommRing D] [Field K] [Field F] (polynomialEval : D →+* K) (evalIdentity_14 : D →+* F) (b : D)

def localizationAwayInProof_8 (hb : polynomialEval b ≠ 0) : Localization.Away b →+* K :=
  IsLocalization.lift (M := Submonoid.powers b) (g := polynomialEval) fun s => by
    obtain ⟨n, hn⟩ := s.2
    rw [← hn, map_pow]
    exact (pow_ne_zero n hb).isUnit

variable {polynomialEval evalIdentity_14 b}

theorem localizationAwayEqPolynomialEval (hb : polynomialEval b ≠ 0) (p : D) : localizationAwayInProof_8 polynomialEval b hb (algebraMap D _ p) = polynomialEval p :=
  IsLocalization.lift_eq _ _

theorem localizationAwayEqZero (hK : polynomialEval b ≠ 0) (hF : evalIdentity_14 b ≠ 0) (hkerImpl : ∀ p, polynomialEval p = 0 → evalIdentity_14 p = 0)
    (x : Localization.Away b) (hx : localizationAwayInProof_8 polynomialEval b hK x = 0) : localizationAwayInProof_8 evalIdentity_14 b hF x = 0 := by
  obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers b) x
  have h1 := congrArg (localizationAwayInProof_8 polynomialEval b hK) hs
  have h2 := congrArg (localizationAwayInProof_8 evalIdentity_14 b hF) hs
  rw [map_mul, localizationAwayEqPolynomialEval, localizationAwayEqPolynomialEval] at h1 h2
  rw [hx, zero_mul] at h1
  rw [hkerImpl p h1.symm] at h2
  obtain ⟨n, hn⟩ := s.2
  rw [← hn, map_pow] at h2
  exact (mul_eq_zero.mp h2).resolve_right (pow_ne_zero _ hF)

def pointInProof_13 (hK : polynomialEval b ≠ 0) (hF : evalIdentity_14 b ≠ 0) (hkerImpl : ∀ p, polynomialEval p = 0 → evalIdentity_14 p = 0) : PointImpl K F where
  A := (localizationAwayInProof_8 polynomialEval b hK).range
  φ := (Ideal.Quotient.lift _ (localizationAwayInProof_8 evalIdentity_14 b hF) fun x hx => localizationAwayEqZero hK hF hkerImpl x hx).comp
    (RingHom.quotientKerEquivRange (localizationAwayInProof_8 polynomialEval b hK)).symm.toRingHom

variable (hK : polynomialEval b ≠ 0) (hF : evalIdentity_14 b ≠ 0) (hkerImpl : ∀ p, polynomialEval p = 0 → evalIdentity_14 p = 0)

theorem pointEqEvalIdentity (p : D) : (pointInProof_13 hK hF hkerImpl).val (polynomialEval p) = evalIdentity_14 p := by
  have hx := localizationAwayEqPolynomialEval hK p
  have hmem : polynomialEval p ∈ (pointInProof_13 hK hF hkerImpl).A := ⟨_, hx⟩
  have hsymm : (RingHom.quotientKerEquivRange (localizationAwayInProof_8 polynomialEval b hK)).symm ⟨polynomialEval p, hmem⟩ =
      Ideal.Quotient.mk _ (algebraMap D _ p) := by
    rw [RingEquiv.symm_apply_eq]
    exact Subtype.ext hx.symm
  rw [PointImpl.val]
  split_ifs
  change Ideal.Quotient.lift _ (localizationAwayInProof_8 evalIdentity_14 b hF) (fun x hx => localizationAwayEqZero hK hF hkerImpl x hx)
    ((RingHom.quotientKerEquivRange (localizationAwayInProof_8 polynomialEval b hK)).symm ⟨polynomialEval p, hmem⟩) = evalIdentity_14 p
  rw [hsymm, Ideal.Quotient.lift_mk]
  exact localizationAwayEqPolynomialEval hF p

theorem polynomialEvalMemPoint (p : D) : polynomialEval p ∈ (pointInProof_13 hK hF hkerImpl).A :=
  ⟨algebraMap D _ p, IsLocalization.lift_eq _ _⟩

theorem gMemPoint {g : K} {p : D} (h : polynomialEval p = polynomialEval b * g) : g ∈ (pointInProof_13 hK hF hkerImpl).A :=
  ⟨IsLocalization.mk' _ p (⟨b, Submonoid.mem_powers b⟩ : Submonoid.powers b),
    (IsLocalization.lift_mk'_spec _ _ _ _).mpr h⟩

end Loc

end CharZeroMonicCondition_4

open CharZeroMonicCondition_4 in
theorem absurdNatDegreePos : CharZeroMonicCondition_4 := by
  intro k K _ _ _ _ G t y hM Γ finiteSet_4
  classical
  choose Q hQ P hP using qNeAeval_5 hM
  have hG0Impl : G ≠ 0 := by
    rintro rfl
    exact absurd hM.natDegree_pos (by simp)
  set ℓ := G.leadingCoeff with contDiffAtInProof_19
  have hℓ : ℓ ≠ 0 := leadingCoeff_ne_zero.mpr hG0Impl
  set H := ℓ * ∏ g ∈ Γ, Q g with hPInProof_3
  have hH : H ≠ 0 := mul_ne_zero hℓ (Finset.prod_ne_zero_iff.mpr fun g _ => hQ g)
  set W := (∏ g ∈ Γ, Q g) * C H.leadingCoeff⁻¹ with hWdef
  set B := ℓ * W with hBdefImpl
  have hMatrixBound_2 : B.Monic := by
    have : B = H * C H.leadingCoeff⁻¹ := by rw [hBdefImpl, hWdef, hPInProof_3]; ring
    rw [this]
    exact monic_mul_leadingCoeff_inv hH
  set N : K → k[X][X] := fun g => C (ℓ * (∏ h ∈ Γ.erase g, Q h) * C H.leadingCoeff⁻¹) * P g with hXIdentity_2
  have hN : ∀ g ∈ Γ, (N g).eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = aeval t B * g := by
    intro g hg
    have hB' : B = Q g * (ℓ * (∏ h ∈ Γ.erase g, Q h) * C H.leadingCoeff⁻¹) := by
      rw [hBdefImpl, hWdef, ← Finset.mul_prod_erase Γ Q hg]
      ring
    rw [hXIdentity_2, eval₂_mul, eval₂_C, ← hP g, hB']
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
    ring
  set Γ₀ : Finset k := insert 0 (finiteSet_4 ∪ supportBiUnion_3 G ∪ B.coeffs ∪ W.coeffs ∪ Γ.biUnion fun g => supportBiUnion_3 (N g)) with hoInProof
  refine ⟨Γ₀, B, fun c hc => by simp [hoInProof, hc], hMatrixBound_2, fun i => ?_, ?_⟩
  · by_cases hi : B.coeff i = 0
    · simp [hoInProof, hi]
    · simp [hoInProof, coeff_mem_coeffs hi]
  intro F _ z₀ hz₀ t' y' evalRingHomInProof_6 hBt
  have hmem : ∀ c ∈ Γ₀, c ∈ z₀.A := hz₀.1
  obtain ⟨G₁, hG₁⟩ := mapRingHomEqP z₀.A G (coeffMemA_3 fun c hc => hmem c (by simp [hoInProof, hc]))
  obtain ⟨W₁, hW₁⟩ := existsBaseChangeToAffine z₀.A W (rangeNonneg fun c hc => hmem c (by simp [hoInProof, hc]))
  have hN₁ : ∀ g ∈ Γ, ∃ N₁ : z₀.A[X][X], N₁.map (mapRingHom z₀.A.subtype) = N g := fun g hg =>
    mapRingHomEqP z₀.A _ (coeffMemA_3 fun c hc => hmem c (by
      simp only [hoInProof, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion]
      exact Or.inr (Or.inr ⟨g, hg, hc⟩)))
  set polynomialEval : z₀.A[X][X] →+* K :=
    eval₂RingHom ((aeval t : k[X] →ₐ[k] K).toRingHom.comp (mapRingHom z₀.A.subtype)) y with hExpEqBy_18
  set evalIdentity_14 : z₀.A[X][X] →+* F := eval₂RingHom (eval₂RingHom z₀.φ t') y' with hEvalIdentity_30
  have hPolynomialEvalEqMapRingHom : ∀ p : z₀.A[X][X], polynomialEval p = (p.map (mapRingHom z₀.A.subtype)).eval₂ (aeval t).toRingHom y :=
    fun p => (eval₂_map _ _ _).symm
  set b₁ := G₁.leadingCoeff * W₁ with hb₁
  have hSubtypeIdentity_9 : b₁.map z₀.A.subtype = B := by
    rw [hb₁, Polynomial.map_mul, hW₁, hBdefImpl, contDiffAtInProof_19, ← hG₁, leadingCoeff_map_of_injective
      (map_injective _ (Subring.subtype_injective _)), coe_mapRingHom]
  have hK : polynomialEval (C b₁) ≠ 0 := by
    rw [hExpEqBy_18, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply, coe_mapRingHom, hSubtypeIdentity_9]
    intro h
    exact hMatrixBound_2.ne_zero ((transcendental_iff.mp hM.transcendental) B h)
  have hF : evalIdentity_14 (C b₁) ≠ 0 := by
    rw [hEvalIdentity_30, coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, ← eval_map, ← supportMonomialIdentity_25, hSubtypeIdentity_9]
    exact hBt
  have hkerImpl : ∀ p, polynomialEval p = 0 → evalIdentity_14 p = 0 := fun p hp =>
    evalEqZero_9 hM (Subring.subtype_injective _) z₀.φ hG₁
      (by rw [← polynomialEqEval_5, ← specEqMapRingHom, hG₁]; exact evalRingHomInProof_6)
      (fun h => hF (by rw [hEvalIdentity_30, coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, hb₁, eval₂_mul, h, zero_mul]))
      p hp
  have hconst : ∀ c (hc : c ∈ z₀.A), polynomialEval (C (C ⟨c, hc⟩)) = algebraMap k K c ∧ evalIdentity_14 (C (C ⟨c, hc⟩)) = z₀.val c := by
    intro c hc
    refine ⟨by simp [hExpEqBy_18], ?_⟩
    rw [hEvalIdentity_30, coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, eval₂_C, ← evalIdentity_13]
  have hoverImpl : Over (pointInProof_13 hK hF hkerImpl) z₀ := fun c hc => by
    rw [← (hconst c hc).1, ← (hconst c hc).2]
    exact ⟨polynomialEvalMemPoint hK hF hkerImpl _, pointEqEvalIdentity hK hF hkerImpl _⟩
  refine ⟨pointInProof_13 hK hF hkerImpl, ⟨fun g hg => ?_, fun q => ?_⟩, hoverImpl, ?_, ?_⟩
  · obtain ⟨N₁, hPseudo⟩ := hN₁ g hg
    apply gMemPoint hK hF hkerImpl (p := N₁)
    rw [hPolynomialEvalEqMapRingHom, hPseudo, hN g hg, hExpEqBy_18, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply, coe_mapRingHom, hSubtypeIdentity_9]
    rfl
  · rw [← map_ratCast (algebraMap k K)]
    exact (hoverImpl _ (hz₀.2 q)).1
  · have h := pointEqEvalIdentity hK hF hkerImpl (C X)
    rwa [show polynomialEval (C X) = t by simp [hExpEqBy_18], show evalIdentity_14 (C X) = t' by simp [hEvalIdentity_30]] at h
  · have h := pointEqEvalIdentity hK hF hkerImpl X
    rwa [show polynomialEval X = y by simp [hExpEqBy_18], show evalIdentity_14 X = y' by simp [hEvalIdentity_30]] at h

end Arithmetic.CurveFunctionFields
