module
public import P.NumberFieldHouses.CandidateOrderBounds.NumberFieldLmulCharpolyCondition

@[expose] public section

noncomputable section
namespace Arithmetic.BinaryForms

open ArithmeticProofFramework Polynomial

namespace PrimeMvPolynomialCondition_16

section SubgroupCoreConditionCondition

variable {R : Type} [CommRing R] {q : ℕ}

theorem addEqQ_3 {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    {d : Fin 2 →₀ ℕ} (h : G.coeff d ≠ 0) : d 0 + d 1 = q := by
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hG h

theorem dEqE_3 {d e : Fin 2 →₀ ℕ} (hde : d 0 + d 1 = e 0 + e 1) (h1 : d 1 = e 1) : d = e := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]; omega
  · simpa using h1

theorem supportIdentity_12 (G : MvPolynomial (Fin 2) R) :
    polynomialInProof_7 G = ∑ d ∈ G.support, Polynomial.C (G.coeff d) * X ^ d 1 := by
  simp [polynomialInProof_7, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Fin.prod_univ_two,
    Polynomial.algebraMap_eq]

theorem coeffIdentity_181 {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (d : Fin 2 →₀ ℕ) (hd : d 0 + d 1 = q) : (polynomialInProof_7 G).coeff (d 1) = G.coeff d := by
  rw [supportIdentity_12, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single d]
  · simp
  · intro b hb hbdImpl
    by_cases h1 : d 1 = b 1
    · exact absurd (dEqE_3 (by rw [addEqQ_3 hG
        (MvPolynomial.mem_support_iff.1 hb), hd]) h1.symm) hbdImpl
    · simp [h1]
  · intro hd'
    simp [MvPolynomial.notMem_support_iff.1 hd']

theorem coeffEqZero_32 {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q) {j : ℕ}
    (hj : q < j) : (polynomialInProof_7 G).coeff j = 0 := by
  rw [supportIdentity_12, finsetSum_coeff]
  refine Finset.sum_eq_zero fun b hb => ?_
  have := addEqQ_3 hG (MvPolynomial.mem_support_iff.1 hb)
  have hNeInProof : j ≠ b 1 := by omega
  simp [coeff_C_mul, coeff_X_pow, hNeInProof]

theorem coeffEqRangeCoeff {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q) :
    (polynomialInProof_7 G).coeff q = rangeCoeff G 0 1 := by
  have h := coeffIdentity_181 hG (Finsupp.single 1 q) (by simp)
  simp only [Finsupp.single_eq_same] at h
  rw [h, rangeCoeff, MvPolynomial.eval_eq', Finset.sum_eq_single (Finsupp.single 1 q)]
  · simp [Fin.prod_univ_two]
  · intro b hb hbdImpl
    have hsum := addEqQ_3 hG (MvPolynomial.mem_support_iff.1 hb)
    have h0 : b 0 ≠ 0 := fun h0 => hbdImpl (dEqE_3 (by simp; omega) (by simp; omega))
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro hd'
    simp [MvPolynomial.notMem_support_iff.1 hd']

theorem gEqH_4 {G H : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (hH : H.IsHomogeneous q) (h : polynomialInProof_7 G = polynomialInProof_7 H) : G = H := by
  ext d
  by_cases hd : d 0 + d 1 = q
  · rw [← coeffIdentity_181 hG d hd, ← coeffIdentity_181 hH d hd, h]
  · have hG0Impl : G.coeff d = 0 := by
      by_contra h'; exact hd (addEqQ_3 hG h')
    have hH0 : H.coeff d = 0 := by
      by_contra h'; exact hd (addEqQ_3 hH h')
    rw [hG0Impl, hH0]

theorem natDegreeEqQ_2 {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (h : rangeCoeff G 0 1 ≠ 0) : (polynomialInProof_7 G).natDegree = q := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rwa [coeffEqRangeCoeff hG])
  exact natDegree_le_iff_coeff_eq_zero.2 fun N hN => coeffEqZero_32 hG hN

theorem mvPolynomialIsHomogeneous_23 (c : R) (θ : Fin q → R) :
    (MvPolynomial.C c * ∏ v, (MvPolynomial.X 1 - MvPolynomial.C (θ v) * MvPolynomial.X 0) :
      MvPolynomial (Fin 2) R).IsHomogeneous q := by
  have hp := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun v => (MvPolynomial.X 1 - MvPolynomial.C (θ v) * MvPolynomial.X 0 : MvPolynomial (Fin 2) R))
    (fun _ => 1) fun v _ => (MvPolynomial.isHomogeneous_X R 1).sub
      (MvPolynomial.isHomogeneous_C_mul_X (θ v) 0)
  simpa using (MvPolynomial.isHomogeneous_C (Fin 2) c).mul hp

theorem mvPolynomialEqPolynomial_11 (c : R) (θ : Fin q → R) :
    polynomialInProof_7 (MvPolynomial.C c * ∏ v, (MvPolynomial.X 1 - MvPolynomial.C (θ v) * MvPolynomial.X 0) :
      MvPolynomial (Fin 2) R) = Polynomial.C c * ∏ v, (X - Polynomial.C (θ v)) := by
  simp [polynomialInProof_7, map_prod, Polynomial.algebraMap_eq]

end SubgroupCoreConditionCondition

section Witt

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]

theorem idealIffCoeff_2 (z : WittVector p k) :
    z ∈ Ideal.span {(p : WittVector p k)} ↔ z.coeff 0 = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    rw [mul_comm, ← WittVector.verschiebung_frobenius, WittVector.verschiebung_coeff_zero]
  · intro h
    by_cases hz : z = 0
    · rw [hz]; exact dvd_zero _
    obtain ⟨m, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul z hz
    cases m with
    | zero => simp at h; exact absurd h hb
    | succ m => exact (dvd_pow_self _ (Nat.succ_ne_zero m)).mul_right _

theorem evalEqCoeff_3 (f : (WittVector p k)[X]) (hf : IsUnit f.leadingCoeff) (a : k)
    (ha : (f.map WittVector.constantCoeff).eval a = 0)
    (hd : (f.map WittVector.constantCoeff).derivative.eval a ≠ 0) :
    ∃ ρ : WittVector p k, f.eval ρ = 0 ∧ ρ.coeff 0 = a := by
  have := WittVector.isAdicCompleteIdealSpanP (p := p) (k := k)
  have := IsAdicComplete.henselianRing (WittVector p k) (Ideal.span {(p : WittVector p k)})
  have hφ : ∀ x : WittVector p k, WittVector.constantCoeff x = x.coeff 0 := fun _ => rfl
  have c0 : ∀ (g : (WittVector p k)[X]) (x : WittVector p k),
      (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
    intro g x
    rw [← hφ, ← hφ, eval_map, eval₂_hom]
  obtain ⟨u, hu⟩ := hf
  have hmonImpl : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  have hgm : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).map WittVector.constantCoeff =
      Polynomial.C (WittVector.constantCoeff (↑u⁻¹ : WittVector p k)) * f.map WittVector.constantCoeff := by
    rw [Polynomial.map_mul, Polynomial.map_C]
  have hcu : WittVector.constantCoeff (↑u⁻¹ : WittVector p k) ≠ 0 :=
    (u⁻¹.isUnit.map WittVector.constantCoeff).ne_zero
  obtain ⟨ρ, hρ, hTsupportEqBallSubsetBall⟩ := HenselianRing.is_henselian _ hmonImpl (WittVector.teichmuller p a) (by
      rw [idealIffCoeff_2, c0, WittVector.teichmuller_coeff_zero, hgm, eval_mul, eval_C, ha, mul_zero])
    (by
      refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := k) _ ?_)
      rw [c0, WittVector.teichmuller_coeff_zero, ← derivative_map, hgm, derivative_C_mul, eval_mul,
        eval_C]
      exact mul_ne_zero hcu hd)
  refine ⟨ρ, ?_, ?_⟩
  · have e : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).eval ρ = 0 := hρ
    rw [eval_mul, eval_C] at e
    exact (u⁻¹.isUnit.mul_right_eq_zero).1 e
  · have e := (idealIffCoeff_2 p _).1 hTsupportEqBallSubsetBall
    have hs : (ρ - WittVector.teichmuller p a).coeff 0 = ρ.coeff 0 - a := by
      rw [← hφ, map_sub, hφ, hφ, WittVector.teichmuller_coeff_zero]
    rw [hs, sub_eq_zero] at e
    exact e

end Witt

end PrimeMvPolynomialCondition_16

open PrimeMvPolynomialCondition_16

theorem hfdefWittVector : PrimeMvPolynomialCondition_16 := by
  intro p _ q G _ hG hg wittVectorSubfield_16 u w hΔ hrel
  classical
  set f := polynomialInProof_7 G with hfdefImpl
  set φ : WittVector p (ResidueGeometry.PrimeFieldClosure p) →+* ResidueGeometry.PrimeFieldClosure p := WittVector.constantCoeff
  have hg0 : rangeCoeff G 0 1 ≠ 0 := hg.ne_zero
  have hdegImpl : f.natDegree = q := natDegreeEqQ_2 hG hg0
  have hlead : f.leadingCoeff = rangeCoeff G 0 1 := by
    rw [leadingCoeff, hdegImpl, hfdefImpl, coeffEqRangeCoeff hG]
  have rEqZero : f ≠ 0 := fun h => hg0 (by rw [← hlead, h, leadingCoeff_zero])
  set fb := f.map φ with hfb
  have hφg : φ (rangeCoeff G 0 1) ≠ 0 := (hg.map φ).ne_zero
  have hMapRingHomEqNatDegree_2 : fb.natDegree = q := by
    rw [hfb, natDegree_map_of_leadingCoeff_ne_zero _ (by rwa [hlead]), hdegImpl]
  have hc : φ wittVectorSubfield_16 ≠ 0 := (hΔ.map φ).ne_zero
  have hEqInProof_34 : u.map φ * fb + w.map φ * fb.derivative = Polynomial.C (φ wittVectorSubfield_16) := by
    rw [hfb, derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hrel,
      Polynomial.map_C]
  have hsep : fb.Separable := by
    refine ⟨Polynomial.C (φ wittVectorSubfield_16)⁻¹ * u.map φ, Polynomial.C (φ wittVectorSubfield_16)⁻¹ * w.map φ, ?_⟩
    calc Polynomial.C (φ wittVectorSubfield_16)⁻¹ * u.map φ * fb + Polynomial.C (φ wittVectorSubfield_16)⁻¹ * w.map φ * fb.derivative
        = Polynomial.C (φ wittVectorSubfield_16)⁻¹ * (u.map φ * fb + w.map φ * fb.derivative) := by ring
      _ = 1 := by rw [hEqInProof_34, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]
  have hcard : fb.roots.card = q := by
    have := IsAlgClosed.card_aroots_eq_natDegree (A := ResidueGeometry.PrimeFieldClosure p) (B := ResidueGeometry.PrimeFieldClosure p) (p := fb)
    simpa [aroots, hMapRingHomEqNatDegree_2] using this
  set s := fb.roots.toFinset
  have hs : Fintype.card s = q := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (nodup_roots hsep), hcard]
  set e := Fintype.equivFinOfCardEq hs
  set a : Fin q → ResidueGeometry.PrimeFieldClosure p := fun v => (e.symm v : ResidueGeometry.PrimeFieldClosure p)
  have ha : Function.Injective a := fun v v' h => e.symm.injective (Subtype.ext h)
  have hFbDistinct : fb ≠ 0 := fun h => by simp [h] at hMapRingHomEqNatDegree_2; omega
  have oneLeExpExp : ∀ v, fb.eval (a v) = 0 := fun v =>
    ((mem_roots hFbDistinct).1 (Multiset.mem_toFinset.1 (e.symm v).2))
  have hderImpl : ∀ v, fb.derivative.eval (a v) ≠ 0 := by
    intro v h
    have := congrArg (eval (a v)) hEqInProof_34
    simp only [eval_add, eval_mul, oneLeExpExp v, h, mul_zero, add_zero, eval_C] at this
    exact hc this.symm
  have hL : ∀ v, ∃ ρ : WittVector p (ResidueGeometry.PrimeFieldClosure p), f.eval ρ = 0 ∧ ρ.coeff 0 = a v := fun v =>
    evalEqCoeff_3 p f (by rw [hlead]; exact hg) (a v) (oneLeExpExp v) (hderImpl v)
  choose θ hToNNRealEqNNReal resInProof_20 using hL
  have hValuePos_26 : (fun v => (θ v).coeff 0) = a := funext resInProof_20
  have hInjectiveIdentity_29 : Function.Injective θ := fun v v' h => ha (by rw [← resInProof_20, ← resInProof_20, h])
  refine ⟨θ, by rw [hValuePos_26]; exact ha, ?_⟩
  have hnd : (Finset.univ.val.map θ).Nodup := Multiset.Nodup.map hInjectiveIdentity_29 Finset.univ.nodup
  have hle : Finset.univ.val.map θ ≤ f.roots := (Multiset.le_iff_subset hnd).2 fun x hx => by
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.1 hx
    exact (mem_roots rEqZero).2 (hToNNRealEqNNReal v)
  have hUnivIdentity_19 : (Finset.univ.val.map θ).card = q := by simp
  have hroots : Finset.univ.val.map θ = f.roots :=
    Multiset.eq_of_le_of_card_le hle (by rw [hUnivIdentity_19, ← hdegImpl]; exact card_roots' f)
  have hfac : f = Polynomial.C (rangeCoeff G 0 1) * ∏ v, (X - Polynomial.C (θ v)) := by
    have := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := f) (by rw [← hroots, hUnivIdentity_19, hdegImpl])
    rw [← hroots, Multiset.map_map, hlead] at this
    rw [Finset.prod_eq_multiset_prod]
    exact this.symm
  refine gEqH_4 hG (mvPolynomialIsHomogeneous_23 _ θ) ?_
  rw [mvPolynomialEqPolynomial_11, ← hfdefImpl]
  exact hfac

end Arithmetic.BinaryForms
