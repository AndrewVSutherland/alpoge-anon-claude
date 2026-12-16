module
public import P.SmallPlaneModels.ChartEquations.SizeLePow
public import P.SmallPlaneModels.ChartEquations.SizeLePow2
public import P.SmallPlaneModels.ChartEquations.MvPolynomial
public import P.SmallPlaneModels.ChartEquations.Polynomial

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction
open Arithmetic.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]

def UnivSupCondition_2 (ν : ProjectiveVarietiesCondition_2 R) (s : ℕ) (π : R →+* A) (φ : R →+* B) : Prop := ∀ r, ν.size r ≤ s → φ r = 0 → π r = 0

private def rangeCoeff_18 (n : ℕ) (P : R[X]) : R[X] := X ^ n + ∑ j ∈ Finset.range n, C (P.coeff j) * X ^ j

private theorem rangeCoeffEqCoeff_3 (n k : ℕ) (P : R[X]) :
    (rangeCoeff_18 n P).coeff k = (if k = n then 1 else 0) + if k < n then P.coeff k else 0 := by
  simp only [rangeCoeff_18, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range]

private theorem rangeCoeff_26 (n : ℕ) (P : R[X]) : CoeffNatDegreeCondition n (rangeCoeff_18 n P) := by
  refine ⟨by simp [rangeCoeffEqCoeff_3], ?_⟩
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  simp [rangeCoeffEqCoeff_3, show k ≠ n by omega, show ¬k < n by omega]

private theorem rangeCoeffIdentity_16 {S : Type} [CommRing S] (f : R →+* S) {n : ℕ} {P : R[X]} (hm : CoeffNatDegreeCondition n (P.map f)) :
    (rangeCoeff_18 n P).map f = P.map f := by
  ext k
  rw [coeff_map, rangeCoeffEqCoeff_3, coeff_map]
  rcases lt_trichotomy k n with hk | rfl | hk
  · simp [hk, hk.ne]
  · rw [← coeff_map, hm.1]
    simp
  · rw [← coeff_map, coeff_eq_zero_of_natDegree_lt (hm.2.trans_lt hk)]
    simp [hk.ne', show ¬k < n by omega]

private theorem mapRingHomEqSum {S : Type} [CommRing S] (f : R →+* S) {d : ℕ} (L : ArithmeticCarrier_4 d → R)
    (u : R[X][Y]) : ∑ q, f (L q) * coeffInProof_6 d (u.map (mapRingHom f)) q = f (∑ q, L q * coeffInProof_6 d u q) := by
  simp [coeffInProof_6, coeff_map, map_sum]

private theorem mapRingHomEq {S : Type} [CommRing S] (f : R →+* S) (p : Prop) [Decidable p] :
    f (if p then 1 else 0) = if p then 1 else 0 := by
  split_ifs <;> simp

namespace UnivSupCondition_2

variable {ν : ProjectiveVarietiesCondition_2 R} {π : R →+* A} {φ : R →+* B}

theorem mono {s s' : ℕ} (h : UnivSupCondition_2 ν s π φ) (hs : s' ≤ s) : UnivSupCondition_2 ν s' π φ := fun r hr => h r (hr.trans hs)

variable {G : ℕ → ℕ} (hG : ValuationCondition G) {i j b n : ℕ}
include hG

theorem transitionMapImpl (h : UnivSupCondition_2 ν (G^[j] b) π φ) (hij : i ≤ j) : UnivSupCondition_2 ν (G^[i] b) π φ :=
  h.mono (hG.powLeSize hij le_rfl)

theorem eq (h : UnivSupCondition_2 ν (G^[i + 1] b) π φ) {x y : R} (hx : ν.size x ≤ G^[i] b) (hy : ν.size y ≤ G^[i] b)
    (hxy : φ x = φ y) : π x = π y := by
  have hxy' := h (x - y) (ν.coordLeWithZero hG hx hy) (by rw [map_sub, hxy, sub_self])
  rwa [map_sub, sub_eq_zero] at hxy'

theorem starRingEndEqPadicAlgCl (h : UnivSupCondition_2 ν (G^[i + 1] b) π φ) : UnivSupCondition_2 ν.starRingEndEqPadicAlgCl (G^[i] b) (mapRingHom π) (mapRingHom φ) := by
  intro p hp hφ
  ext k
  rw [coe_mapRingHom, coeff_map, coeff_zero]
  refine h _ (ν.aevalIdentityLeMax hG hp k) ?_
  have hk := congrArg (fun r : B[X] => r.coeff k) hφ
  simpa [coeff_map] using hk

theorem powerSeriesEqRange (h : UnivSupCondition_2 ν (G^[i + 2] b) π φ) {p q : R[X]} (hp : ν.starRingEndEqPadicAlgCl.size p ≤ G^[i] b)
    (hq : ν.starRingEndEqPadicAlgCl.size q ≤ G^[i] b) (hpq : p.map φ = q.map φ) : p.map π = q.map π := by
  have hk := (h.starRingEndEqPadicAlgCl hG (i := i + 1)).eq hG hp hq (by simpa using hpq)
  simpa using hk

theorem minpolyBound (h : UnivSupCondition_2 ν (G^[i + 1] b) π φ) {q : R[X]} (hq : ν.starRingEndEqPadicAlgCl.size q ≤ G^[i] b)
    (hn : (q.map φ).natDegree ≤ n) : (q.map π).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero] at hn ⊢
  intro N hN
  rw [coeff_map]
  refine h _ (ν.aevalIdentityLeMax hG hq N) ?_
  rw [← coeff_map]
  exact hn N hN

theorem transitionMapMinpolyBound (h : UnivSupCondition_2 ν (G^[i + 2] b) π φ) {q : R[X]} (hq : ν.starRingEndEqPadicAlgCl.size q ≤ G^[i] b)
    (hn : CoeffNatDegreeCondition n (q.map φ)) : CoeffNatDegreeCondition n (q.map π) := by
  refine ⟨?_, (h.transitionMapImpl hG (i := i + 1) (by omega)).minpolyBound hG hq hn.2⟩
  have hk := h.eq hG (i := i + 1) (ν.aevalIdentityLeMax hG hq n) (ν.logBound_2 hG) (by rw [← coeff_map, hn.1, map_one])
  rw [coeff_map, hk, map_one]

theorem unfoldPolynomial (h : UnivSupCondition_2 ν (G^[i + 3] b) π φ) {l q : R[X]} (hl : ν.starRingEndEqPadicAlgCl.size l ≤ G^[i] b)
    (hq : ν.starRingEndEqPadicAlgCl.size q ≤ G^[i] b) (hn : CoeffCondition_11 n (l.map φ) (q.map φ)) :
    CoeffCondition_11 n (l.map π) (q.map π) := by
  unfold CoeffCondition_11 at hn ⊢
  rw [← Polynomial.map_mul, coeff_map] at hn ⊢
  have hk := h.eq hG (i := i + 2) (ν.aevalIdentityLeMax hG (ν.starRingEndEqPadicAlgCl.mulLeMax hG hl hq) n) (ν.logBound_2 hG) (by rw [hn, map_one])
  rw [hk, map_one]

theorem coeMapRingHomMapModByMonicDvd (h : UnivSupCondition_2 ν (G^[i + 9] b) π φ) {P E : R[X]} (hm : P.Monic) (hP : ν.starRingEndEqPadicAlgCl.size P ≤ G^[i] b)
    (hE : ν.starRingEndEqPadicAlgCl.size E ≤ G^[i] b) (hd : P.map φ ∣ E.map φ) : P.map π ∣ E.map π := by
  have hk := h.starRingEndEqPadicAlgCl hG (i := i + 8) (E %ₘ P) (ν.sizeLePow_7 hG hE hP) (by
    rw [coe_mapRingHom, map_modByMonic _ hm]
    exact (modByMonic_eq_zero_iff_dvd (hm.map _)).2 hd)
  rw [coe_mapRingHom, map_modByMonic _ hm] at hk
  exact (modByMonic_eq_zero_iff_dvd (hm.map _)).1 hk

theorem transitionMapHPDvd (h : UnivSupCondition_2 ν (G^[i + 14] b) π φ) {P E : R[X]} (hm : CoeffNatDegreeCondition n (P.map φ)) (hn : n ≤ G^[i] b)
    (hP : ν.starRingEndEqPadicAlgCl.size P ≤ G^[i] b) (hE : ν.starRingEndEqPadicAlgCl.size E ≤ G^[i] b) (hd : P.map φ ∣ E.map φ) :
    P.map π ∣ E.map π := by
  have hπ : CoeffNatDegreeCondition n (P.map π) := (h.transitionMapImpl hG (i := i + 2) (by omega)).transitionMapMinpolyBound hG hP hm
  have hP' : ν.starRingEndEqPadicAlgCl.size (rangeCoeff_18 n P) ≤ G^[i + 2] b := by
    refine ν.sizeLePow_11 hG (i := i + 1) ((rangeCoeff_26 n P).2.trans (hG.up hn (by omega))) fun k => ?_
    rw [rangeCoeffEqCoeff_3]
    rcases lt_trichotomy k n with hk | rfl | hk
    · simpa [hk, hk.ne] using ν.aevalIdentityLeMax hG hP k
    · simp
    · simp [hk.ne', show ¬k < n by omega]
  have hd' := (h.transitionMapImpl hG (i := i + 11) (by omega)).coeMapRingHomMapModByMonicDvd hG (i := i + 2) (rangeCoeff_26 n P).orderEqLeadingCoeff hP'
    (hG.up hE (by omega)) (by rwa [rangeCoeffIdentity_16 φ hm])
  rwa [rangeCoeffIdentity_16 π hπ] at hd'

theorem mapRingHomDivisibility (h : UnivSupCondition_2 ν (G^[i + 10] b) π φ) {P E : R[X][Y]} (hm : P.Monic) (hP : ν.finsuppEqAdd.size P ≤ G^[i] b)
    (hE : ν.finsuppEqAdd.size E ≤ G^[i] b) (hd : P.map (mapRingHom φ) ∣ E.map (mapRingHom φ)) :
    P.map (mapRingHom π) ∣ E.map (mapRingHom π) := by
  exact (h.starRingEndEqPadicAlgCl hG (i := i + 9)).coeMapRingHomMapModByMonicDvd hG hm hP hE hd

theorem mapRingHomGt_2 (h : UnivSupCondition_2 ν (G^[i + 6] b) π φ) {α : Type} [DecidableEq α] {d : ℕ} {L : α → ArithmeticCarrier_4 d → R}
    {v : α → R[X][Y]} (hd : d ≤ G^[i] b) (hL : ∀ a t, ν.size (L a t) ≤ G^[i] b)
    (hvImpl : ∀ a, ν.finsuppEqAdd.size (v a) ≤ G^[i] b)
    (hφ : CoeffCondition_9 (fun a t => φ (L a t)) fun a => (v a).map (mapRingHom φ)) :
    CoeffCondition_9 (fun a t => π (L a t)) fun a => (v a).map (mapRingHom π) := by
  intro a c
  have hcard : (Finset.univ : Finset (ArithmeticCarrier_4 d)).card ≤ G^[i + 4] b :=
    hG.up (hG.univLePow (hG.cardLePow_21 hd)) (by omega)
  have hx : ν.size (∑ q, L a q * coeffInProof_6 d (v c) q) ≤ G^[i + 5] b :=
    ν.infinitePlaceLeLogHeight hG (i := i + 4) hcard fun q _ => ν.mulLeMax hG (i := i + 3) (hG.up (hL a q) (by omega))
      (hG.up (ν.sizeLePow_42 hG (hvImpl c) q) (by omega))
  have hy : ν.size (if a = c then (1 : R) else 0) ≤ G^[i + 5] b := ν.sizeLePow_10 hG (ν.logBound_2 hG) (ν.sizeLePow hG)
  have hxy := h.eq hG (i := i + 5) hx hy (by rw [← mapRingHomEqSum, mapRingHomEq]; exact hφ a c)
  show ∑ q, π (L a q) * coeffInProof_6 d ((v c).map (mapRingHom π)) q = if a = c then 1 else 0
  rw [mapRingHomEqSum, hxy, mapRingHomEq]

end UnivSupCondition_2

section Relations
variable {ι : Type} (t : ι → B) (s : ℕ)

def mvPolynomialInProof_659 : Set (MvPolynomial ι ℤ) := {q | Bounded s q ∧ MvPolynomial.aeval t q = 0}

theorem mvPolynomialEqZero_43 : ∀ q ∈ Ideal.span (mvPolynomialInProof_659 t s), MvPolynomial.aeval t q = 0 := by
  intro q hq
  have hle : Ideal.span (mvPolynomialInProof_659 t s) ≤ RingHom.ker (MvPolynomial.aeval t : MvPolynomial ι ℤ →ₐ[ℤ] B) :=
    Ideal.span_le.2 fun r hr => RingHom.mem_ker.2 hr.2
  exact RingHom.mem_ker.1 (hle hq)

theorem idealQuotient_7 : UnivSupCondition_2 (mvPolynomialInProof_386 ι) s (Ideal.Quotient.mk (Ideal.span (mvPolynomialInProof_659 t s)))
    (MvPolynomial.aeval t : MvPolynomial ι ℤ →ₐ[ℤ] B).toRingHom := by
  intro r hr hφ
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨mvPolynomialIffBoundedDegree.1 hr, hφ⟩)

end Relations

end Arithmetic.CurveReduction
