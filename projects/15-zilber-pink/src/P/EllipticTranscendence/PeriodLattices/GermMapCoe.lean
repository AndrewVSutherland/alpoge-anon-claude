import Mathlib
import P.EllipticTranscendence.PeriodLattices.BinaryPolynomial
import P.EllipticTranscendence.PeriodLattices.CoeEqGerm
import P.EllipticTranscendence.PeriodLattices.IsInvertible
import P.EllipticTranscendence.PeriodLattices.SubgroupEquiv

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.P
namespace ExistsRootNatDegreeXSubCTheory

open Polynomial Filter Topology

noncomputable section

theorem natDegreeEqMultiset (n : ℕ) : ∀ F : idealMvPowerSeries[X], F.Monic → F.natDegree = n →
    ∃ (e : ℕ+) (m : Multiset idealMvPowerSeries), F.map (hasDerivAtEqEta e) = (m.map fun a => X - C a).prod := by
  induction n with
  | zero =>
    intro F hF hn
    refine ⟨1, 0, ?_⟩
    rw [Multiset.map_zero, Multiset.prod_zero, eq_one_of_monic_natDegree_zero hF hn,
      Polynomial.map_one]
  | succ n ih =>
    intro F hF hn
    have monicInProof_34 : (F.map ev).Monic := hF.map ev
    have hdegImpl : (F.map ev).natDegree = n + 1 := by rw [hF.natDegree_map, hn]
    have hF0 : F.map ev ≠ 0 := monicInProof_34.ne_zero
    obtain ⟨y0Impl, hy0⟩ := IsAlgClosed.exists_root (F.map ev) (by
      rw [degree_eq_natDegree hF0, hdegImpl]; exact_mod_cast n.succ_ne_zero)
    obtain ⟨e, y, -, hy⟩ := subgroupEquiv_21 F y0Impl hF0 hy0
    have hSubIdentity_3 : (F.map (hasDerivAtEqEta e)).Monic := hF.map _
    have hQ := mul_divByMonic_eq_iff_isRoot.mpr hy
    have isMaximalInProof_12 : (F.map (hasDerivAtEqEta e) /ₘ (X - C y)).Monic :=
      (monic_X_sub_C y).of_mul_monic_left (by rw [hQ]; exact hSubIdentity_3)
    have hNatDegreeLeN_2 : (F.map (hasDerivAtEqEta e) /ₘ (X - C y)).natDegree = n := by
      rw [natDegree_divByMonic _ (monic_X_sub_C y), hF.natDegree_map, hn, natDegree_X_sub_C]
      omega
    obtain ⟨e2, prodEqMul, hm2Impl⟩ := ih _ isMaximalInProof_12 hNatDegreeLeN_2
    refine ⟨e2 * e, hasDerivAtEqEta e2 y ::ₘ prodEqMul, ?_⟩
    rw [← mulIdentity_665 subgroupEquiv_15, ← Polynomial.map_map, ← hQ, Polynomial.map_mul, hm2Impl,
      Multiset.map_cons, Multiset.prod_cons, Polynomial.map_sub, map_X, map_C]

def germInProof_12 : EvalEvalCondition →+* Germ (𝓝 (0 : ℂ)) ℂ[X] where
  toFun f := Germ.map (fun z : ℂ => C z) f
  map_one' := by
    show Germ.map _ ((fun _ => (1 : ℂ) : ℂ → ℂ) : EvalEvalCondition) = ((fun _ => (1 : ℂ[X]) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])
    rw [Germ.map_coe]
    congr 1
  map_mul' f g := Germ.inductionOn₂ f g fun f g => by
    show Germ.map _ ((f * g : ℂ → ℂ) : EvalEvalCondition) = Germ.map _ (f : EvalEvalCondition) * Germ.map _ (g : EvalEvalCondition)
    rw [Germ.map_coe, Germ.map_coe, Germ.map_coe, ← Germ.coe_mul]
    congr 1
    try (funext z; simp)
  map_zero' := by
    show Germ.map _ ((fun _ => (0 : ℂ) : ℂ → ℂ) : EvalEvalCondition) = ((fun _ => (0 : ℂ[X]) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])
    rw [Germ.map_coe]
    congr 1
    try (funext z; simp)
  map_add' f g := Germ.inductionOn₂ f g fun f g => by
    show Germ.map _ ((f + g : ℂ → ℂ) : EvalEvalCondition) = Germ.map _ (f : EvalEvalCondition) + Germ.map _ (g : EvalEvalCondition)
    rw [Germ.map_coe, Germ.map_coe, Germ.map_coe, ← Germ.coe_add]
    congr 1
    try (funext z; simp)

def germInProof_10 : idealMvPowerSeries →+* Germ (𝓝 (0 : ℂ)) ℂ[X] := germInProof_12.comp idealMvPowerSeries.subtype

theorem germGerm_2 (b : idealMvPowerSeries) :
    germInProof_10 b = ((fun s => C (instMulIdentityCard b s) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
  show Germ.map _ (b : EvalEvalCondition) = _
  rw [← fIdentity_10 b, Germ.map_coe]
  rfl

theorem germGerm (e : ℕ+) (b : idealMvPowerSeries) :
    germInProof_10 (hasDerivAtEqEta e b) = ((fun s => C (instMulIdentityCard b (s ^ (e : ℕ))) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
  show Germ.map _ ((b : EvalEvalCondition).compTendsto (fun t : ℂ => t ^ (e : ℕ)) (tendstoGtPow_2 e)) = _
  rw [← fIdentity_10 b, Germ.coe_compTendsto, Germ.map_coe]
  rfl

theorem evalGerm (φ : idealMvPowerSeries →+* Germ (𝓝 (0 : ℂ)) ℂ[X]) (g : idealMvPowerSeries → ℂ → ℂ)
    (hφ : ∀ b, φ b = ((fun s => C (g b s) : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])) (F : idealMvPowerSeries[X]) :
    F.eval₂ φ ((X : ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) =
      ((fun s => ∑ j ∈ Finset.range (F.natDegree + 1), C (g (F.coeff j) s) * X ^ j :
        ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
  rw [eval₂_eq_sum_range]
  calc ∑ j ∈ Finset.range (F.natDegree + 1), φ (F.coeff j) * ((X : ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) ^ j
      = ∑ j ∈ Finset.range (F.natDegree + 1),
          Germ.coeRingHom (𝓝 (0 : ℂ)) (fun s => C (g (F.coeff j) s) * X ^ j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hφ]
        rfl
    _ = Germ.coeRingHom (𝓝 (0 : ℂ))
          (∑ j ∈ Finset.range (F.natDegree + 1), fun s => C (g (F.coeff j) s) * X ^ j) :=
        (map_sum _ _ _).symm
    _ = _ := by
        rw [Finset.sum_fn]
        rfl

theorem germProd (m : Multiset idealMvPowerSeries) (h : idealMvPowerSeries → ℂ → ℂ[X]) :
    (m.map fun y => ((h y : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])).prod =
      ((fun s => (m.map fun y => h y s).prod : ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
  induction m using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    rfl
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih]
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rfl

theorem powNeZero_20 (a : idealMvPowerSeries) (ha : a ≠ 0) (e : ℕ+) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), instMulIdentityCard a (s ^ (e : ℕ)) ≠ 0 := by
  obtain ⟨g, hg, hfg⟩ := analyticAtIdentity_2 a
  have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), instMulIdentityCard a z ≠ 0 := by
    rcases hg.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      apply ha
      apply Subtype.ext
      rw [← fIdentity_10 a]
      show ((instMulIdentityCard a : ℂ → ℂ) : EvalEvalCondition) = ((fun _ => (0 : ℂ) : ℂ → ℂ) : EvalEvalCondition)
      exact Germ.coe_eq.mpr (hfg.trans (h.mono fun z hz => hz))
    · filter_upwards [h, hfg.filter_mono nhdsWithin_le_nhds] with z hz hz'
      rw [hz']
      exact hz
  have ht : Tendsto (fun s : ℂ => s ^ (e : ℕ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(tendstoGtPow_2 e).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact pow_ne_zero _ hs
  exact ht.eventually h1


theorem leadingCoeffLeadingCoeffNeZero : PolynomialMultisetCondition := by
  classical
  intro F hF
  have hA := powNeZero_20 F.leadingCoeff (leadingCoeff_ne_zero.mpr hF)
  by_cases hd : F.natDegree = 0
  · refine ⟨1, 0, ?_⟩
    filter_upwards [hA 1] with s hs w hw
    exfalso
    have h2 : (aevalIdentity_57 F (s ^ ((1 : ℕ+) : ℕ))).eval w = instMulIdentityCard F.leadingCoeff (s ^ ((1 : ℕ+) : ℕ)) := by
      simp [aevalIdentity_57, hd, leadingCoeff]
    exact hs (h2.symm.trans hw.eq_zero)
  have hd1Impl : 1 ≤ F.natDegree := Nat.one_le_iff_ne_zero.mpr hd
  obtain ⟨e, m, hm⟩ := natDegreeEqMultiset _ _ (monic_integralNormalization hF) rfl
  refine ⟨e, m, ?_⟩
  have key := integralNormalization_eval₂_leadingCoeff_mul hd1Impl (germInProof_10.comp (hasDerivAtEqEta e))
    ((X : ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X])
  rw [← eval₂_map, hm, eval₂_multiset_prod, Multiset.map_map,
    evalGerm (germInProof_10.comp (hasDerivAtEqEta e)) (fun b s => instMulIdentityCard b (s ^ (e : ℕ)))
      (fun b => germGerm e b)] at key
  have hprodImpl : (m.map ((eval₂ germInProof_10 ((germInProof_10.comp (hasDerivAtEqEta e)) F.leadingCoeff *
        ((X : ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]))) ∘ fun a => X - C a)) =
      m.map fun y => ((fun s => C (instMulIdentityCard F.leadingCoeff (s ^ (e : ℕ))) * X - C (instMulIdentityCard y s) :
        ℂ → ℂ[X]) : Germ (𝓝 (0 : ℂ)) ℂ[X]) := by
    refine Multiset.map_congr rfl fun y _ => ?_
    simp only [Function.comp_apply, eval₂_sub, eval₂_X, eval₂_C, RingHom.comp_apply]
    rw [germGerm, germGerm_2]
    rfl
  rw [hprodImpl, germProd, RingHom.comp_apply, germGerm] at key
  have logHeightLeFinrank := Germ.coe_eq.mp key
  filter_upwards [logHeightLeFinrank.filter_mono nhdsWithin_le_nhds, hA e] with s hs hAs w hw
  have h2 := congrArg (eval w) hs
  simp only [eval_multiset_prod, Multiset.map_map] at h2
  have h3 : eval w ((C (instMulIdentityCard F.leadingCoeff (s ^ (e : ℕ))) ^ (F.natDegree - 1) *
      ∑ j ∈ Finset.range (F.natDegree + 1), C (instMulIdentityCard (F.coeff j) (s ^ (e : ℕ))) * X ^ j)) = 0 := by
    rw [eval_mul]
    have h4 : eval w (∑ j ∈ Finset.range (F.natDegree + 1),
        C (instMulIdentityCard (F.coeff j) (s ^ (e : ℕ))) * X ^ j) = 0 := hw.eq_zero
    rw [h4, mul_zero]
  have h5 := h2.trans h3
  obtain ⟨v, hvImpl, hv0Impl⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h5)
  refine ⟨v, hvImpl, ?_⟩
  simp only [Function.comp_apply, eval_sub, eval_mul, eval_C, eval_X] at hv0Impl
  rw [eq_div_iff hAs]
  linear_combination hv0Impl

end

end ExistsRootNatDegreeXSubCTheory

theorem germInProof_9 : PolynomialMonicCondition_7 := fun F hF => ExistsRootNatDegreeXSubCTheory.natDegreeEqMultiset _ F hF rfl

theorem germInProof_8 : PolynomialMultisetCondition := ExistsRootNatDegreeXSubCTheory.leadingCoeffLeadingCoeffNeZero

theorem binaryPolynomial_3 : BinaryPolynomialImpl := ⟨subgroupEquiv_21, germInProof_9, germInProof_8⟩

end JInvariantUnlikelyIntersections.P
