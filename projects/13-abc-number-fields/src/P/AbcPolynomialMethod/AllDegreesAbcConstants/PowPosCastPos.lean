import P.AbcPolynomialMethod.AllDegreesAbcConstants.ArithmeticAllDegreesFormCondition
import P.AbcPolynomialMethod.AllDegreesAbc.TransLeCeilLe
import P.AbcPolynomialMethod.AllDegreesAbc.InductionLinearWeight
import P.AbcPolynomialMethod.AllDegreesAbc.DetNeZMod

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier aevalIff_5 zilberPinkHeightsIdentity wittVector_5 inrInl_8 pNeTotalDegree wittVector_26 aevalIdentityInl_3 tendstoAtTop inrInl_22 inrInl_23 inrInl_25
  wittVectorTruncate_2
  aevalXIfPos aevalXIfNegEq wittVector_58)

namespace PrimeMvPolynomialCondition_24

variable {ι : Type} {s : ℕ}

theorem evalIdentity_199 {R S : Type} [CommSemiring R] [CommRing S] (f : R →+* S)
    (w : ι → ℕ) (E : ℕ)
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
  rw [monomial_add_single, ← rename_monomial, eval₂_mul, eval₂_rename, eval₂_pow, eval₂_X,
      eval₂_monomial,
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
    have hfunImpl : ∀ l : ι, WittVector.truncate n
        (WittVector.map (aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k τ).toRingHom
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
    calc WittVector.truncate n (WittVector.map
          (aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k τ).toRingHom
          (evalWittVector_2 p n ρ i))
        = eval₂ ((WittVector.truncate n).comp (WittVector.map C))
            (fun l => WittVector.truncate n
                (inrInl_8 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n (Sum.inl l)) *
              WittVector.truncate n (wittVector_5 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n (zilberPinkHeightsIdentity n k τ l)))
                  (ρ i) := by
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
  · have h1 : ∀ m, 0 < m → (1 : WittVector p (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticCarrier ι Unit s => n))).coeff
        m = 0 := by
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
        rw [WittVector.map_coeff, WittVector.coeff_add_of_disjoint (h := hd),
            AlgHom.toRingHom_eq_coe,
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
    have hc : pNeTotalDegree (ResidueGeometry.PrimeFieldClosure p) n hn
        ((evalWittVector_2 p n (relativeLogHeightImpl (s := s) n k τ E ρ u) (Sum.inl i)).coeff j) =
        (WittVector.map (pNeTotalDegree (ResidueGeometry.PrimeFieldClosure p) n hn).toRingHom
          (evalWittVector_2 p n (relativeLogHeightImpl (s := s) n k τ E ρ u) (Sum.inl i))).coeff j :=
      (WittVector.map_coeff _ _ _).symm
    rw [hc, hr, eval₂_comp_left, wittVector_68]
    simp only [Function.comp_def, hmapImpl]

end Arithmetic.AllDegreesForm.WeightedHomogenization

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open Arithmetic.E.ConstantHAbcStatementCondition.IsWeightedHomogeneousOneWeightedTheory

namespace PrimeMvPolynomialCondition_25

theorem wittVectorArithmetic {ι : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n k : ℕ) (τ : ι → ℝ) (m : ℕ)
    (c : WittVector p (ResidueGeometry.PrimeFieldClosure p)) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_18 (ι := ι) (φ := Unit) (s := s) p (ResidueGeometry.PrimeFieldClosure p) n k τ) 0 m
      (WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p)
          (fun _ : Arithmetic.E.ConstantHAbcStatementCondition.ArithmeticCarrier ι Unit s => n)) c) := by
  have hk : ∀ x : ResidueGeometry.PrimeFieldClosure p, algebraMap (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p)
      (fun _ : Arithmetic.E.ConstantHAbcStatementCondition.ArithmeticCarrier ι Unit s => n)) x ∈
      (depInProof_18 (ι := ι) (φ := Unit) (s := s) p (ResidueGeometry.PrimeFieldClosure p) n k τ).F 0 := by
    intro x
    change _ ∈ weightedHomogeneousSubmodule _ _ _
    rw [mem_weightedHomogeneousSubmodule, MvPolynomial.algebraMap_eq]
    exact isWeightedHomogeneous_C _ _
  exact WittVectorDegrees.AnalyticAtCondition.coeffEqSupport hk c

end PrimeMvPolynomialCondition_25

open PrimeMvPolynomialCondition_25 in
theorem keyRelativeLogHeight : PrimeMvPolynomialCondition_25 := by
  intro ι κ _ _ n s k τ u p _ ρ E hE i j _
  apply fMemSubmodule
  have key : WittVectorDegrees.AnalyticAtCondition (depInProof_18 (ι := ι) (φ := Unit) (s := s) p (ResidueGeometry.PrimeFieldClosure p) n k τ) (E i : ℤ) j
      (evalWittVector_2 p n (relativeLogHeightImpl (s := s) n k τ E ρ u) (Sum.inl i)) := by
    simp only [evalWittVector_2, relativeLogHeightImpl, mvPolynomialInProof_76]
    rw [← coe_eval₂Hom, map_sum]
    refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun a ha => ?_
    rw [coe_eval₂Hom, eval₂_monomial, Finsupp.prod]
    refine ((wittVectorArithmetic p n k τ j _).mul (finsuppGtPow _ _ _ (fun v => (Arithmetic.E.ConstantHAbcStatementCondition.inlInr_14 n k τ v : ℤ))
      fun v _ => depAevalIdentity p _ n k τ v j)).of_eqImpl ?_
    rw [zero_add, supportEqFinsupp_2, finsuppWeight_9 (φ := Unit) (s := s) n k τ _ a
        (hE i a ha)]
  have h := key j le_rfl
  rw [Nat.cast_mul, Nat.cast_pow]
  exact h

end Arithmetic.AllDegreesForm.WeightedHomogenization

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial ConstantTuple ConstantTuple.ContainsSpecialLinearNumberField Arithmetic.E.ConstantHAbcStatementCondition.OneMonomialZeroTheory
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier aevalIff_5 mvPolynomialSupport zilberPinkHeightsIdentity traceEqMul inlInr_3 supportMonomial_2 aevalIdentityInl_3 submoduleInProof_111 submoduleInProof_141 pNeTotalDegree PrimeSubmoduleCondition PrimeRestrictSupportCondition PrimeWittVectorCondition_5 PrimeWittVectorCondition_7 arithmeticInProof_29
  wittVector_5 inrInl_8)

theorem powPosCastPos : ArithmeticAllDegreesFormCondition_57 := by
  classical
  intro hH hΦ hB _ hP hR ι κ _ _ n s k hn ofNatCond τ u p _ ρ E hτ hρ
  rintro _ ⟨B, hMatrixBound_2, rfl⟩ A hA
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have law := hH ι Unit (m + 1) s k hn τ p (ResidueGeometry.PrimeFieldClosure p)
  have hAddIdentity_83 := fun l => Arithmetic.E.ConstantHAbcStatementCondition.CardMvPolynomialCondition_3.powLePowRightLeTransLe (m + 1) k τ l (hτ l).2
  have hw : ∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (zilberPinkHeightsIdentity (m + 1) k τ) a ≤ E i :=
      fun i => (hρ i).2.1
  obtain ⟨dA, hHasFDerivAtContinuousLinear⟩ := (hΦ ι Unit (m + 1) s k hn τ p (ResidueGeometry.PrimeFieldClosure p) A).2.2.1 k
      (((m + 1 + 1) * k ^ 2 : ℕ) * k) hA
    (depIffSupport.2 fun a ha => (supportIdentitySumLeSumLe (ω' := fun _ => (((m + 1 + 1) * k ^ 2 : ℕ) : ℝ))
      (fun l => Nat.cast_le.2 (hAddIdentity_83 l)) a).trans (by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (depIffSupport.1 hA a ha)
            (Nat.cast_nonneg _))
        simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply,
            nsmul_eq_mul]
        exact Finset.sum_congr rfl fun v _ => by ring))
  have fac := aevalAevalEqEvalEval (r := evalWittVector_2 p (m + 1) (relativeLogHeightImpl (s := s) (m + 1) k τ E ρ u))
      (c := k * ((m + 1 + 1) * k ^ 2))
    (fun i => (hρ i).2.2.trans (le_of_eq (by ring)))
    (fun i => hB ι Unit (m + 1) s k τ p (ResidueGeometry.PrimeFieldClosure p) (E i)) (hR ι κ (m + 1) s k τ u p ρ E hw)
  have phi := hP ι κ (m + 1) s k hn τ u p ρ E hw
  have logBound : k * ((m + 1 + 1) * k ^ 2) * (2 * k) + (m + 1 + 1) * k ^ 2 * k + 3 * ((m + 1) * k) ≤
      arithmeticInProof_29 (m + 1) k := by
    have finrankEqSubmodule : ∀ a ≤ 5, (m + 2) * k ^ a ≤ (m + 2) * k ^ 5 := fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
    have h2 := finrankEqSubmodule 4 (by norm_num)
    have h3 := finrankEqSubmodule 3 (by norm_num)
    have h4 := finrankEqSubmodule 1 (by norm_num)
    rw [arithmeticInProof_29, mvPolynomialSupport]
    nlinarith
  have factorialBound : 2 * k ≤ traceEqMul k := by
    have := Nat.le_self_pow (show 8 ≠ 0 by norm_num) k
    rw [traceEqMul]
    omega
  generalize aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) (m + 1) k τ = Φ at dA hHasFDerivAtContinuousLinear phi ⊢
  generalize hz : (Sum.elim (fun i => wittVector_5 (ι := ι) (φ := Unit) (s := s) p (ResidueGeometry.PrimeFieldClosure p)
      (m + 1) (E i))
    fun i => WittVector.map (pNeTotalDegree (ResidueGeometry.PrimeFieldClosure p) (m + 1) m.succ_pos).toRingHom
      (evalWittVector_2 p (m + 1) (relativeLogHeightImpl (s := s) (m + 1) k τ E ρ u) (.inl i))) = z at fac
  have e : Φ (ev (ResidueGeometry.PrimeFieldClosure p) _ (evalWittVector_2 p (m + 1) ρ) B) =
      ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ ⊕ κ => m + 1) z
      (ev (ResidueGeometry.PrimeFieldClosure p) _ (fun i => aevalIdentity p (fun _ : κ ⊕ κ => m + 1) (ResidueGeometry.PrimeFieldClosure p) (.inl i) *
        aevalIdentity p (fun _ : κ ⊕ κ => m + 1) (ResidueGeometry.PrimeFieldClosure p) (.inr i)) B) := by
    rw [subfieldIdentity, subfieldIdentity]
    refine DFunLike.congr_fun (evalIdentity_5 fun i => ?_) B
    have t := fun y => wittVectorIdentity_2 (K := ResidueGeometry.PrimeFieldClosure p) (dep := fun _ : κ ⊕ κ => m + 1) z y
    have t1 := WittVectorDegrees.wittVectorIffCoeff.2 fun j hj => (phi i j (Nat.lt_succ_of_le hj)).1
    have t2 : WittVector.truncate (m + 1) (z (.inr i)) = WittVector.truncate (m + 1)
        (eval₂ (WittVector.map C) (inrInl_8 p (ResidueGeometry.PrimeFieldClosure p) (m + 1))
          (mvPolynomialInProof_76 (s := s) (zilberPinkHeightsIdentity (m + 1) k τ) (E i) (ρ i))) :=
      WittVectorDegrees.wittVectorIffCoeff.2 fun j hj => by rw [← hz]; exact (phi i j (Nat.lt_succ_of_le hj)).2
    refine t1.trans ?_
    simp only [Pt.map] at t ⊢
    rw [map_mul, map_mul, map_mul, t, t, t2, ← hz]
    rfl
  obtain ⟨Z, hZImpl⟩ : ∃ Z : Submodule (ResidueGeometry.PrimeFieldClosure p)
      (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ArithmeticCarrier ι Unit s => m + 1), ∀ X, X ∈ Z ↔
      X * Φ A ∈ submoduleDep p _ _ (inlInr_3 (m + 1) k τ) (arithmeticInProof_29 (m + 1) k) ∧
          supportMonomial_2 p _ (m + 1) k hn τ (arithmeticInProof_29 (m + 1) k) (X * Φ A) ∈
        submoduleInProof_15 p _ (m + 1) (traceEqMul k) (evalWittVector_2 p (m + 1) (relativeLogHeightImpl (s := s) (m + 1) k τ E ρ u)) *
          submoduleDep p _ _ 1 (2 * (arithmeticInProof_29 (m + 1) k : ℝ)) :=
    ⟨(submoduleDep p _ _ (inlInr_3 (m + 1) k τ) (arithmeticInProof_29 (m + 1) k) ⊓
      (submoduleInProof_15 p _ (m + 1) (traceEqMul k) (evalWittVector_2 p (m + 1) (relativeLogHeightImpl (s := s) (m + 1) k τ E ρ u)) *
        submoduleDep p _ _ 1 (2 * (arithmeticInProof_29 (m + 1) k : ℝ))).comap ({
          toFun := supportMonomial_2 p _ (m + 1) k hn τ (arithmeticInProof_29 (m + 1) k)
          map_add' := fun F G => (law _ 0 F G).2.2.1
          map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[ResidueGeometry.PrimeFieldClosure p] _)).comap
      (LinearMap.mulRight _ (Φ A)), fun _ => Iff.rfl⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← hZImpl, e]
  refine ContainsSpecialLinearNumberField.tensorProductMemAdjoin _ fun a ha => ?_
  have lo := depIffSupport_3.1 (aevalIdentityMemMul hMatrixBound_2).1 a ha
  have hi := depIffSupport.1 (aevalIdentityMemMul hMatrixBound_2).2 a ha
  obtain ⟨N, β, a', e1, e2, e3Impl, e4, e5, e6⟩ := fac a
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have mvPolynomialInProof : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have n1 : (N : ℝ) / (p : ℝ) ^ m ≤ (k * ((m + 1 + 1) * k ^ 2) : ℕ) * ((2 : ℕ) * (k : ℝ)) :=
    ((div_le_iff₀ hp).2 e4).trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))
  have n0 : 0 ≤ (N : ℝ) / (p : ℝ) ^ m := by positivity
  have n2Impl := mul_le_mul_of_nonneg_left hi m0
  have scInProof_2 := (Nat.cast_le (α := ℝ)).2 logBound
  have q1Impl : (0 : ℝ) ≤ (m + 1 + 1) * k ^ 2 * k := by positivity
  have q2Impl : (0 : ℝ) ≤ m * k := by positivity
  push_cast at n1 n2Impl scInProof_2 dA hHasFDerivAtContinuousLinear hi
  obtain ⟨N', hN'⟩ : ∃ N', p ^ m * arithmeticInProof_29 (m + 1) k = N + N' := Nat.exists_eq_add_of_le (by
    have : (N : ℝ) ≤ arithmeticInProof_29 (m + 1) k * (p : ℝ) ^ m := (div_le_iff₀ hp).1 (by linarith)
    rw [mul_comm]
    exact_mod_cast this)
  have toNNRealSubmodule : (N' : ℝ) / (p : ℝ) ^ m = arithmeticInProof_29 (m + 1) k - N / (p : ℝ) ^ m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', add_comm, mul_comm]
    exact_mod_cast hN'.symm
  have w1Impl := succPosMemAdd e2
  have w2Impl : β * Φ A ∈ submoduleDep p _ _ (inlInr_3 (m + 1) k τ) (N' / (p : ℝ) ^ m) :=
      depBound_3 (by linarith) (mulMemDep e5 dA)
  rw [hZImpl, e1, mul_assoc]
  refine ⟨depBound_3 (by linarith) (mulMemDep (addIffInlInr.1 w1Impl) w2Impl), ?_⟩
  rw [supportMonomial_2, Nat.add_sub_cancel, hN', (law N N' _ _).1 w1Impl (addIffInlInr.2 w2Impl),
      (law N 0 0 _).2.2.2.2.2.2.2.2 e2]
  refine Submodule.mul_mem_mul ⟨monomial a' 1,
      ⟨depIffSupport_3.2 fun x hx => ?_, depIffSupport.2 fun x hx => ?_⟩, rfl⟩
    (depBound_3 ?_ ((law N' 0 _ 0).2.2.2.2.2.1 _ (mulMemDep e6 hHasFDerivAtContinuousLinear)))
  · rwa [Finset.mem_singleton.1 (support_monomial_subset hx), e3Impl]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hx), e3Impl]
    refine ((supportIdentitySumLeSumLe (fun l => ?_) a).trans hi).trans (by exact_mod_cast factorialBound)
    unfold valuationLtOne_2
    split_ifs <;> simp
  · rw [Nat.add_sub_cancel]
    linarith

end Arithmetic.AllDegreesForm.WeightedHomogenization

end

end
