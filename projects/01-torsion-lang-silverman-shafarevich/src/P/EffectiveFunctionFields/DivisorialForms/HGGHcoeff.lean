module
public import P.EffectiveFunctionFields.DivisorialForms.LocalBlowupToBase
public import P.EffectiveFunctionFields.DivisorialForms.SpecIdentity
public import P.EffectiveFunctionFields.DivisorialForms.PolynomialMvPolynomial2
public import P.EffectiveFunctionFields.DivisorialForms.MvPolynomial2
public import P.EffectiveFunctionFields.DivisorialForms.XMemRingHom
public import P.EffectiveFunctionFields.DivisorialForms.SpecMembership
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra
open MvPolynomial Arithmetic.V.EffectiveForm NumInvSelfTheory
open scoped Nat

section
variable {K ι : Type} [Field K]

theorem NumInvSelfTheory.baseGt {d : ℕ} (w : ι → K) (u : MvPolynomial ι ℤ) (base : Fin d → MvPolynomial ι ℤ)
    (P : MvPolynomial ι ℤ) (den : MvPolynomial (Fin d) ℤ) (num : ι → Polynomial (MvPolynomial (Fin d) ℤ))
    (W : Polynomial (MvPolynomial (Option (Fin d)) ℤ))
    (hW : MonicNatDegreeCondition_10 (aeval w u) (fun j => aeval w (base j)) (aeval w P) W)
    (hnum : ∀ l, aeval (fun j => aeval w (base j)) den * w l =
      (num l).eval₂ (aeval fun j => aeval w (base j)).toRingHom (aeval w P))
    (k : Type) [Field k] (ω : k) (hω : PolynomialAevalCondition (aeval w u) ω) :
    IdealMvPolynomialBaseDenData (detLogIff w u ω) (fun j => mvPolynomialInProof_39 k (base j)) (mvPolynomialInProof_39 k P) (mvPolynomialInProof_39 k den) (fun l => (num l).map (mvPolynomialInProof_39 k))
      (W.map (spec k ω)) := by
  have key := specIdentity_21 w (aeval w u) (fun j => aeval w (base j)) (aeval w P) den num W hW hnum k ω hω
  refine ⟨?_, fun l => ?_, fun F hF => ?_, fun j => ?_, ?_⟩
  · have h := specMembership w u base P k ω 0 W (by rw [map_zero, hW.2.2.1])
    simpa using neg_mem h
  · have h := specMembership w u base P k ω (aeval base den * X l) ((num l).map (rename some).toRingHom) (by
      have e1 : ((aeval (R := ℤ) fun o : Option (Fin d) => o.elim (aeval w u) fun j => aeval w (base j)).toRingHom.comp
          (rename (R := ℤ) some).toRingHom) = (aeval fun j => aeval w (base j)).toRingHom := by
        refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_) <;> simp
      rw [map_mul, aeval_X, derivationInProof_2, Polynomial.eval₂_map, e1, ← hnum l, MvPolynomial.comp_aeval_apply])
    rwa [map_mul, aevalIdentity_364, renameIdentity_12, map_X] at h
  · have hle : detLogIff w u ω ≤ RingHom.ker (mvPolynomialDen (W.map (spec k ω)) (mvPolynomialInProof_39 k den) fun l => (num l).map (mvPolynomialInProof_39 k)) := by
      refine sup_le (Ideal.map_le_iff_le_comap.2 fun F hF => ?_) ((Ideal.span_le).2 ?_)
      · rw [Ideal.mem_comap, RingHom.mem_ker, key F 0 (by rw [derivationInProof_2, Polynomial.eval₂_zero]; exact hF)]
        rw [Polynomial.map_zero, map_zero]
      · rintro _ rfl
        rw [SetLike.mem_coe, RingHom.mem_ker, map_sub,
          key u (Polynomial.C (X none)) (by simp [derivationInProof_2])]
        have hC : mvPolynomialDen (W.map (spec k ω)) (mvPolynomialInProof_39 k den) (fun l => (num l).map (mvPolynomialInProof_39 k)) (C ω) =
            polynomialMvPolynomial_34 (W.map (spec k ω)) (mvPolynomialInProof_39 k den) (Polynomial.C (C ω)) := by
          rw [mvPolynomialDen, MvPolynomial.eval₂Hom_C]; rfl
        rw [hC, Polynomial.map_C, sub_eq_zero]
        simp [spec]
    exact hle hF
  · rw [key (base j) (Polynomial.C (X (some j))) (by simp [derivationInProof_2])]
    simp
  · rw [key P Polynomial.X (by simp [derivationInProof_2])]
    simp
end

theorem hGGHcoeff : LiftCondition_190 := by
  intro G G' hGG' hS hL coeApply hR hMem hVolumeIdentity_2 E g ι _ w u Φ hw hu hΦ hdegImpl hcoeff hPolynomialMembership_2 hC k _ ω hk hω
  have hG : ValuationCondition G := hGG'.1
  have fac : ∀ j ≤ 99, ((G^[j] g)! : k) ≠ 0 := fun j hj =>
    valueNeZero_289 (hGG'.le (i := j) le_rfl hj) hk
  obtain ⟨M⟩ := coeApply E g ι w hw
  have hPolynomialIdentity_34 : Polynomial.aeval (aeval w u) Φ = 0 := by
    rw [Polynomial.aeval_algHom_apply]
    exact RingHom.mem_ker.1 hPolynomialMembership_2
  have hζ : IsAlgebraic ℚ (aeval w u) :=
    ⟨Φ.map (algebraMap ℤ ℚ), (hΦ.map _).ne_zero, by rw [Polynomial.aeval_map_algebraMap]; exact hPolynomialIdentity_34⟩
  obtain ⟨N, W, den, num, -, -, hsizeInProof_2, hDenNum, hden0Impl, hminImpl, hnum⟩ :=
    polynomialNeAeval_2 G hG hS hMem E g ι w u hw hu hζ M
  obtain ⟨c, hHcHcoeff, hc'⟩ := polynomialNeZero G hG hS hL E g ι w u Φ hw hu hΦ hdegImpl hcoeff hPolynomialMembership_2 hC
  set P : MvPolynomial ι ℤ := C (N : ℤ) * M.prim
  have hxP : aeval w P = (N : E.K) * aeval w M.prim := by simp [P]
  rw [← hxP] at hminImpl hnum
  have maps := fun (k' : Type) [Field k'] (ω' : k') (hr : PolynomialAevalCondition (aeval w u) ω') =>
    baseGt w u M.base P den num W hminImpl hnum k' ω' hr
  have oneLeExpExp := aevalInProof_26 w u Φ hΦ hPolynomialMembership_2 hC k ω hω
  have hCirr : ∀ ω' : ℂ, Polynomial.aeval ω' Φ = 0 → Irreducible (W.map (spec ℂ ω')) := by
    intro ω' hScIdentity_4
    refine (maps ℂ ω' (aevalInProof_26 w u Φ hΦ hPolynomialMembership_2 hC ℂ ω' hScIdentity_4)).irreducible (hminImpl.1.map _) ?_ ?_ (hC ω' hScIdentity_4)
    · rw [hminImpl.1.natDegree_map]; exact hminImpl.2.1
    · exact fun h => hden0Impl (MvPolynomial.map_injective _ (Int.castRingHom ℂ).injective_int (by rw [h, map_zero]))
  have ha : g ≤ G^[40] g := hG.bLePow 40 g
  have hDimEqLeTrans : M.dim ≤ G^[40] g := le_trans M.size.1 (hG.powLeSize (i := 1) (j := 40) (by norm_num) le_rfl)
  have hPowDistinct_9 : ((G (G^[40] g))! : k) ≠ 0 := by
    rw [← Function.iterate_succ_apply' G 40 g]; exact fac 41 (by norm_num)
  have hirr : Irreducible (W.map (spec k ω)) :=
    hVolumeIdentity_2 (G^[40] g) (Fin M.dim) Φ W (by rw [Fintype.card_fin]; exact hDimEqLeTrans) (hdegImpl.trans ha)
      (fun i => (hcoeff i).trans (Nat.pow_le_pow_right (by norm_num) ha)) hminImpl.1 hsizeInProof_2 hCirr k ω hPowDistinct_9 hω
  have hDenDistinct : mvPolynomialInProof_39 k den ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 hden0Impl
    have hle : (den.coeff m).natAbs ≤ 2 ^ (G^[40] g) :=
      le_trans (Finset.single_le_sum (f := fun a => (den.coeff a).natAbs) (fun _ _ => Nat.zero_le _) (mem_support_iff.2 hm)) hDenNum.2
    have hNeInProof : ((den.coeff m : ℤ) : k) ≠ 0 :=
      valueNeZero_218 hm (hle.trans (hG.powLeExp (i := 40) le_rfl)) (fac 41 (by norm_num))
    intro h0
    apply hNeInProof
    have := congrArg (fun p : MvPolynomial (Fin M.dim) k => p.coeff m) h0
    simpa [coeff_map] using this
  set s := G^[42] g with hs_defImpl
  have hs : G g + g + 2 ≤ s := by
    have h1 : G g + (g + 2) ≤ G^[2] g := hG.add_memInProof (i := 1) le_rfl (hG.addBound_4 g)
    have h2 : G^[2] g ≤ G^[42] g := hG.powLeSize (by norm_num) le_rfl
    omega
  have hgs : g ≤ s := hG.bLePow 42 g
  have hMvPolynomialEqZero : ((G s)! : k) ≠ 0 := by
    rw [hs_defImpl, ← Function.iterate_succ_apply' G 42 g]; exact fac 43 (by norm_num)
  have hPolynomialEqZero_4 : Polynomial.aeval ω c = 0 := oneLeExpExp c hHcHcoeff
  have hHcIdentity_6 := hc' k ω (fac 10 (by norm_num)) hω
  have hMvPolynomialBoundedDegree_5 : ∀ h₀ h' : MvPolynomial ι ℤ, Bounded s h₀ → Bounded s h' →
      (∀ x : MvPolynomial ι ℚ, mvPolynomialInProof_39 ℚ h' * x ∈
          RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {mvPolynomialInProof_39 ℚ h₀} →
        x ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {mvPolynomialInProof_39 ℚ h₀}) →
      ∀ x, mvPolynomialInProof_39 k h' * x ∈ detLogIff w u ω ⊔ Ideal.span {mvPolynomialInProof_39 k h₀} →
        x ∈ detLogIff w u ω ⊔ Ideal.span {mvPolynomialInProof_39 k h₀} :=
    fun h₀ h' hh₀ hh' hq x hx => xMemIdeal_3 G hG hL hR E g s ι w u hw hs c hHcHcoeff h₀ h' hh₀ hh' hq k ω hMvPolynomialEqZero hPolynomialEqZero_4 hHcIdentity_6 x hx
  have valueEqZero_174 : ∀ h' : MvPolynomial ι ℤ, Bounded s h' → aeval w h' ≠ 0 →
      ∀ x, mvPolynomialInProof_39 k h' * x ∈ detLogIff w u ω → x ∈ detLogIff w u ω := by
    intro h' hb hNeInProof x hx
    have hq : ∀ x : MvPolynomial ι ℚ, mvPolynomialInProof_39 ℚ h' * x ∈
        RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {mvPolynomialInProof_39 ℚ (0 : MvPolynomial ι ℤ)} →
        x ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {mvPolynomialInProof_39 ℚ (0 : MvPolynomial ι ℤ)} := by
      intro y hy
      rw [map_zero, Ideal.span_singleton_eq_bot.2 rfl, sup_bot_eq] at hy ⊢
      rw [RingHom.mem_ker, map_mul] at hy
      rw [RingHom.mem_ker]
      rcases mul_eq_zero.1 hy with h1 | h1
      · exact absurd (by rwa [aevalIdentity_395] at h1) hNeInProof
      · exact h1
    have hb0Impl : Bounded s (0 : MvPolynomial ι ℤ) := (boundedDegree_2 ι ι s s 0 0).2.1
    have := hMvPolynomialBoundedDegree_5 0 h' hb0Impl hb hq x (by rwa [map_zero, Ideal.span_singleton_eq_bot.2 rfl, sup_bot_eq])
    rwa [map_zero, Ideal.span_singleton_eq_bot.2 rfl, sup_bot_eq] at this
  have hbase : ∀ j, Bounded (G^[40] g) (M.base j) := fun j =>
    boundedDegree (hG.powLeSize (i := 1) (j := 40) (by norm_num) le_rfl) (M.size.2.2.1 j)
  have hBoundedDegreeEqBy_10 : Bounded s (aeval M.base den) := by
    have h1 := (boundedDegree_2 (Fin M.dim) ι (G^[40] g) (G^[40] g) den den).2.2.2.2.2.2.2.2.2.2.2.1 hDenNum M.base hbase
    refine boundedDegree ?_ h1
    have h2 : G^[40] g * G^[40] g ≤ G^[41] g := hG.mulLeMax le_rfl le_rfl
    have h3 : G^[40] g ≤ G^[41] g := hG.powLeSize (by norm_num) le_rfl
    have h4 : G^[40] g + G^[40] g * G^[40] g ≤ G^[42] g := hG.add_memInProof h3 h2
    exact h4
  have hAevalDistinct_39 : aeval w (aeval M.base den) ≠ 0 := by
    rw [MvPolynomial.comp_aeval_apply, ← aevalIdentity_395]
    intro h0
    exact hden0Impl (MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int (M.indep (by rw [h0]; simp)))
  have hprime : (detLogIff w u ω).IsPrime := by
    refine (maps k ω oneLeExpExp).isPrimeInProof_4 (hminImpl.1.map _) hirr hDenDistinct fun x hx => ?_
    refine valueEqZero_174 (aeval M.base den) hBoundedDegreeEqBy_10 hAevalDistinct_39 x ?_
    rwa [aevalIdentity_364]
  refine ⟨hprime, fun h hh hprimeHh => ⟨fun hmem => ?_, fun h' hh' H x hx => ?_⟩⟩
  · have hNeInProof : aeval w h ≠ 0 := fun h0 => hprimeHh (RingHom.mem_ker.2 h0)
    have h1 := valueEqZero_174 h (boundedDegree hgs hh) hNeInProof 1 (by rw [mul_one]; exact hmem)
    exact hprime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  · have hNeInProof : aeval w h ≠ 0 := fun h0 => hprimeHh (RingHom.mem_ker.2 h0)
    exact hMvPolynomialBoundedDegree_5 h h' (boundedDegree hgs hh) (boundedDegree hgs hh') (xMemRingHom w h h' hNeInProof H) x hx

end Arithmetic.EffectiveAlgebra
