import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticAllDegreesFormCondition2
import P.AbcPolynomialMethod.AllDegreesAbc.WittVectorSubfield

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier aevalIff_5 zilberPinkHeightsIdentity wittVector_5 inrInl_8 pNeTotalDegree wittVector_26 aevalIdentityInl_3 tendstoAtTop inrInl_22 inrInl_23 inrInl_25 wittVectorTruncate_2
  aevalXIfPos aevalXIfNegEq wittVector_58)

namespace PrimeMvPolynomialCondition_24

variable {ι : Type} {s : ℕ}

theorem evalIdentity_199 {R S : Type} [CommSemiring R] [CommRing S] (f : R →+* S) (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι R) (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) (pt : ArithmeticCarrier ι Unit s → S)
    (b : ℕ → S) (hb : ∀ k, b k * pt aevalIff_5 ^ k = 1) :
    eval₂ f (fun l => pt (Sum.inl l) * b (w l)) U = b E * eval₂ f pt (mvPolynomialInProof_76 (s := s) w E U) := by
  classical
  have h1 : pt aevalIff_5 * b 1 = 1 := by rw [mul_comm, ← pow_one (pt aevalIff_5), hb]
  have hu : IsUnit (pt aevalIff_5) := ⟨⟨pt aevalIff_5, b 1, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  conv_lhs => rw [U.as_sum]
  rw [mvPolynomialInProof_76, eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : Finsupp.weight w a ≤ E := hE a ha
  have hm : ∀ i, b (w i) ^ (a i) * pt aevalIff_5 ^ (a i * w i) = 1 := fun i => by
    rw [mul_comm (a i), pow_mul, ← mul_pow, hb, one_pow]
  have hL : (a.prod fun i k => b (w i) ^ k) * pt aevalIff_5 ^ Finsupp.weight w a = 1 := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul]
    rw [← Finset.prod_pow_eq_pow_sum, Finsupp.prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => hm i
  have hR : b E * pt aevalIff_5 ^ (E - Finsupp.weight w a) * pt aevalIff_5 ^ Finsupp.weight w a = 1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle, hb]
  have key : (a.prod fun i k => b (w i) ^ k) = b E * pt aevalIff_5 ^ (E - Finsupp.weight w a) :=
    (hu.pow _).mul_right_cancel (hL.trans hR.symm)
  rw [monomial_add_single, ← rename_monomial, eval₂_mul, eval₂_rename, eval₂_pow, eval₂_X, eval₂_monomial,
    eval₂_monomial]
  simp only [mul_pow, Function.comp_apply]
  rw [Finsupp.prod_mul, key]
  ring

theorem wittVector_68 (p : ℕ) [Fact p.Prime] {K : Type} [Field K]
    {σ τ : Type} (g : MvPolynomial σ K →ₐ[K] MvPolynomial τ K) :
    (WittVector.map (p := p) g.toRingHom).comp (WittVector.map (C : K →+* MvPolynomial σ K)) =
      WittVector.map (C : K →+* MvPolynomial τ K) := by
  refine RingHom.ext fun x => WittVector.ext fun m => ?_
  simp only [RingHom.comp_apply, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  exact g.commutes _

end PrimeMvPolynomialCondition_24

open PrimeMvPolynomialCondition_24 in
theorem wittVectorSubfield_5 : PrimeMvPolynomialCondition_24 := by
  intro ι κ _ _ n s k hn τ u p _ ρ E hE i j hj
  constructor
  · have htrImpl : ∀ x y : WittVector p (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticCarrier ι Unit s => n)),
        WittVector.truncate n x = WittVector.truncate n y → x.coeff j = y.coeff j := by
      intro x y hxy
      have := congrArg (fun z => z.coeff ⟨j, hj⟩) hxy
      simpa only [WittVector.coeff_truncate] using this
    apply htrImpl
    have hfunImpl : ∀ l : ι, WittVector.truncate n (WittVector.map (aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k τ).toRingHom
        (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) l)) =
        WittVector.truncate n (inrInl_8 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n (Sum.inl l)) *
          WittVector.truncate n (wittVector_5 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n (zilberPinkHeightsIdentity n k τ l)) := by
      intro l
      rw [← map_mul, inrInl_22]
      refine TruncatedWittVector.ext fun m => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      have hm : (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p) l).coeff m = X ⟨(l, (m : ℕ)), m.isLt⟩ := by
        simp [aevalIdentity, m.isLt]
      rw [hm, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aevalIdentityInl_3, ev]
      exact aeval_X _ _
    calc WittVector.truncate n (WittVector.map (aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k τ).toRingHom
          (evalWittVector_2 p n ρ i))
        = eval₂ ((WittVector.truncate n).comp (WittVector.map C))
            (fun l => WittVector.truncate n (inrInl_8 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n (Sum.inl l)) *
              WittVector.truncate n (wittVector_5 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n (zilberPinkHeightsIdentity n k τ l))) (ρ i) := by
          rw [evalWittVector_2, eval₂_comp_left, eval₂_comp_left, wittVector_68]
          simp only [Function.comp_def, hfunImpl]
      _ = WittVector.truncate n (wittVector_5 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n (E i)) *
            eval₂ ((WittVector.truncate n).comp (WittVector.map C))
              (⇑(WittVector.truncate n) ∘ inrInl_8 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n)
              (mvPolynomialInProof_76 (s := s) (zilberPinkHeightsIdentity n k τ) (E i) (ρ i)) :=
          evalIdentity_199 _ (zilberPinkHeightsIdentity n k τ) (E i) (ρ i) (hE i)
            (⇑(WittVector.truncate n) ∘ inrInl_8 p (ResidueGeometry.PrimeFieldClosure p) n)
            (fun kkImpl => WittVector.truncate n (wittVector_5 p (ResidueGeometry.PrimeFieldClosure p) n kkImpl))
            (fun kkImpl => by
              simp only [Function.comp_apply, inrInl_23]
              exact wittVectorTruncate_2 p n hn kkImpl)
      _ = _ := by rw [map_mul, eval₂_comp_left]
  · have h1 : ∀ m, 0 < m → (1 : WittVector p (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticCarrier ι Unit s => n))).coeff m = 0 := by
      intro m h
      exact WittVector.one_coeff_eq_of_pos p _ m h
    have hd : ∀ m, (1 : WittVector p (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticCarrier ι Unit s => n))).coeff m = 0 ∨
        (wittVector_26 (ι := ι) (φ := Unit) (s := s) p (ResidueGeometry.PrimeFieldClosure p) n).coeff m = 0 := by
      intro m
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact Or.inr (wittVector_58 p _ n)
      · exact Or.inl (h1 m h)
    have hmapImpl : ∀ l : ArithmeticCarrier ι Unit s, WittVector.map (pNeTotalDegree (ResidueGeometry.PrimeFieldClosure p) n hn).toRingHom
        (aevalIdentity p (fun _ : ArithmeticCarrier ι Unit s => n) (ResidueGeometry.PrimeFieldClosure p) l) = inrInl_8 p (ResidueGeometry.PrimeFieldClosure p) n l := by
      intro l
      rcases l with l | (v | q)
      · rw [inrInl_22]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [aevalIdentity, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact aevalXIfNegEq _ n hn _ (fun h => by
            have := congrArg (fun v : elimInr (fun _ : ArithmeticCarrier ι Unit s => n) => v.1.1) h
            simp [aevalIff_5, tendstoAtTop] at this)
        · rw [dif_neg hm, map_zero]
      · cases v
        change _ = 1 + wittVector_26 p (ResidueGeometry.PrimeFieldClosure p) n
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, WittVector.coeff_add_of_disjoint (h := hd), AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
        simp only [aevalIdentity, wittVector_26, WittVector.coeff_mk]
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · rw [dif_pos hn, WittVector.one_coeff_zero, dif_neg (by omega), add_zero]
          exact aevalXIfPos _ n hn
        · rw [h1 m hm0, zero_add]
          by_cases hm : m < n
          · rw [dif_pos hm, dif_pos ⟨hm0, hm⟩]
            exact aevalXIfNegEq _ n hn _ (fun h => by
              have := congrArg (fun v : elimInr (fun _ : ArithmeticCarrier ι Unit s => n) => v.1.2) h
              simp [tendstoAtTop] at this
              omega)
          · rw [dif_neg hm, dif_neg (by omega), map_zero]
      · rw [inrInl_25]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [aevalIdentity, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact aevalXIfNegEq _ n hn _ (fun h => by
            have := congrArg (fun v : elimInr (fun _ : ArithmeticCarrier ι Unit s => n) => v.1.1) h
            simp [aevalIff_5, tendstoAtTop] at this)
        · rw [dif_neg hm, map_zero]
    have hr : evalWittVector_2 p n (relativeLogHeightImpl (s := s) n k τ E ρ u) (Sum.inl i) =
        eval₂ (WittVector.map C) (aevalIdentity p (fun _ : ArithmeticCarrier ι Unit s => n) (ResidueGeometry.PrimeFieldClosure p))
          (mvPolynomialInProof_76 (s := s) (zilberPinkHeightsIdentity n k τ) (E i) (ρ i)) := rfl
    have hc : pNeTotalDegree (ResidueGeometry.PrimeFieldClosure p) n hn ((evalWittVector_2 p n (relativeLogHeightImpl (s := s) n k τ E ρ u) (Sum.inl i)).coeff j) =
        (WittVector.map (pNeTotalDegree (ResidueGeometry.PrimeFieldClosure p) n hn).toRingHom
          (evalWittVector_2 p n (relativeLogHeightImpl (s := s) n k τ E ρ u) (Sum.inl i))).coeff j :=
      (WittVector.map_coeff _ _ _).symm
    rw [hc, hr, eval₂_comp_left, wittVector_68]
    simp only [Function.comp_def, hmapImpl]

end Arithmetic.AllDegreesForm.WeightedHomogenization
