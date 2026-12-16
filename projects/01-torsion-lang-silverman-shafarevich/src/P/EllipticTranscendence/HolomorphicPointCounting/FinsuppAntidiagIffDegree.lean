import Mathlib
import P.EllipticTranscendence.HolomorphicPointCounting.AntidiagonalTupleP

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.H.MemAntidiagonalTupleMaxSynthTheory

open Finset

noncomputable abbrev finsuppAntidiagIffDegree : MonomialOrder (Fin 8) := MonomialOrder.lex

theorem addEqMul_24 (v : Fin 8 → ℤ) (a b : Fin 8 → ℕ) : mvPowerSeries_8 v (a + b) = mvPowerSeries_8 v a * mvPowerSeries_8 v b := by
  simp only [mvPowerSeries_8, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem mvPolynomialEqSupport_42 (G : MvPolynomial (Fin 8) ℂ) (v : Fin 8 → ℤ) :
    MvPolynomial.eval (fun j => (v j : ℂ)) G = ∑ d ∈ G.support, G.coeff d * mvPowerSeries_8 v ⇑d := by
  rw [MvPolynomial.eval_eq']; rfl

theorem submoduleSpanInProof_32 (subringMvPolynomial : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (z δ D : ℕ)
    (hS : MvPolynomialSmallAevalIsLeftData z δ (subringMvPolynomial : Set ℂ) x) (β : Fin 8 → ℕ) (hβ : ∑ j, β j = D) :
    (fun u : subringMvPolynomial => mvPowerSeries_8 (x u) β) ∈ Submodule.span ℂ
      (((KillingFormToSubmoduleCondition z δ D).image (fun γ => fun u : subringMvPolynomial => mvPowerSeries_8 (x u) γ) : Finset (subringMvPolynomial → ℂ)) :
        Set (subringMvPolynomial → ℂ)) := by
  set V := Submodule.span ℂ
    (((KillingFormToSubmoduleCondition z δ D).image (fun γ => fun u : subringMvPolynomial => mvPowerSeries_8 (x u) γ) : Finset (subringMvPolynomial → ℂ)) :
      Set (subringMvPolynomial → ℂ)) with hV
  suffices main : ∀ s : finsuppAntidiagIffDegree.syn, ∀ b : Fin 8 →₀ ℕ, finsuppAntidiagIffDegree.toSyn b = s → ∑ j, b j = D →
      (fun u : subringMvPolynomial => mvPowerSeries_8 (x u) ⇑b) ∈ V by
    have := main _ (Finsupp.equivFunOnFinite.symm β) rfl (by simpa using hβ)
    simpa using this
  intro s
  induction s using WellFoundedLT.induction with
  | _ s ih =>
  intro b hbs hb
  by_cases hR : (⇑b) ∈ KillingFormToSubmoduleCondition z δ D
  · refine Submodule.subset_span ?_
    rw [Finset.coe_image]
    exact ⟨_, hR, rfl⟩
  · have hbig : z + 1 ≤ (univ.filter (fun j => δ ≤ b j)).card := by
      simp only [KillingFormToSubmoduleCondition, mem_filter, Finset.Nat.mem_antidiagonalTuple, not_and, not_le] at hR
      exact hR hb
    obtain ⟨J, hJsubImpl, hJImpl⟩ := Finset.exists_subset_card_eq hbig
    obtain ⟨G, hG0Impl, hCoeffEqBy, hMvPolynomialEqZero, hEqInProof_36⟩ := hS J hJImpl
    set γ := finsuppAntidiagIffDegree.degree G with gcdInProof_6
    have hγ : γ ∈ G.support := (finsuppAntidiagIffDegree.degree_mem_support_iff G).mpr hG0Impl
    have hdegImpl : ∀ d ∈ G.support, ∑ j, d j = δ := by
      intro d hd
      have := hCoeffEqBy (MvPolynomial.mem_support_iff.mp hd)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
    have hsupp : ∀ d ∈ G.support, ∀ j, j ∉ J → d j = 0 := by
      intro d hd j hj
      by_contra hNeInProof
      have : j ∈ G.vars := (MvPolynomial.mem_vars_iff_mem_support j).mpr
        ⟨d, hd, Finsupp.mem_support_iff.mpr hNeInProof⟩
      exact hj (MvPolynomial.mem_supported.mp hMvPolynomialEqZero this)
    have hBBound_10 : γ ≤ b := by
      rw [Finsupp.le_def]
      intro j
      by_cases hj : j ∈ J
      · have h1 : γ j ≤ δ := hdegImpl γ hγ ▸
          Finset.single_le_sum (fun i _ => Nat.zero_le (γ i)) (mem_univ j)
        have h2 := hJsubImpl hj
        simp only [mem_filter, mem_univ, true_and] at h2
        omega
      · rw [hsupp γ hγ j hj]; exact Nat.zero_le _
    set b₁ := b - γ with toSynInProof
    have hb₁ : b₁ + γ = b := tsub_add_cancel_of_le hBBound_10
    have hInrMembership : ∑ j, b₁ j + δ = D := by
      have := congrArg (fun c : Fin 8 →₀ ℕ => ∑ j, c j) hb₁
      simp only [Finsupp.add_apply, Finset.sum_add_distrib] at this
      rw [hdegImpl γ hγ] at this
      omega
    have hIH : ∀ d ∈ G.support.erase γ, (fun u : subringMvPolynomial => mvPowerSeries_8 (x u) ⇑(b₁ + d)) ∈ V := by
      intro d hd
      have hMulEqZero_11 : d ≠ γ := ne_of_mem_erase hd
      have hd' := mem_of_mem_erase hd
      have hlt : finsuppAntidiagIffDegree.toSyn d < finsuppAntidiagIffDegree.toSyn γ :=
        lt_of_le_of_ne (finsuppAntidiagIffDegree.le_degree hd') (fun h => hMulEqZero_11 (finsuppAntidiagIffDegree.toSyn.injective h))
      refine ih (finsuppAntidiagIffDegree.toSyn (b₁ + d)) ?_ (b₁ + d) rfl ?_
      · rw [← hbs, ← hb₁, map_add, map_add]; exact add_lt_add_of_le_of_lt le_rfl hlt
      · simp only [Finsupp.add_apply, Finset.sum_add_distrib]; rw [hdegImpl d hd']; omega
    have hzeroImpl : ∑ d ∈ G.support, G.coeff d • (fun u : subringMvPolynomial => mvPowerSeries_8 (x u) ⇑(b₁ + d)) = 0 := by
      funext u
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Finsupp.coe_add,
        addEqMul_24]
      have := hEqInProof_36 u u.2
      rw [mvPolynomialEqSupport_42] at this
      calc ∑ d ∈ G.support, G.coeff d * (mvPowerSeries_8 (x u) ⇑b₁ * mvPowerSeries_8 (x u) ⇑d)
          = mvPowerSeries_8 (x u) ⇑b₁ * ∑ d ∈ G.support, G.coeff d * mvPowerSeries_8 (x u) ⇑d := by
            rw [Finset.mul_sum]; exact sum_congr rfl (fun d _ => by ring)
        _ = 0 := by rw [this, mul_zero]
    rw [← Finset.add_sum_erase _ _ hγ, hb₁] at hzeroImpl
    have hc : G.coeff γ ≠ 0 := MvPolynomial.mem_support_iff.mp hγ
    have key : G.coeff γ • (fun u : subringMvPolynomial => mvPowerSeries_8 (x u) ⇑b) ∈ V := by
      rw [eq_neg_of_add_eq_zero_left hzeroImpl]
      exact neg_mem (sum_mem (fun d hd => Submodule.smul_mem _ _ (hIH d hd)))
    exact (Submodule.smul_mem_iff V hc).mp key

end JInvariantUnlikelyIntersections.H.MemAntidiagonalTupleMaxSynthTheory

namespace JInvariantUnlikelyIntersections.H

theorem affineHeightLog : IsAlgebraicAffineHeightCondition := by
  intro n τ subringMvPolynomial x z δ D _ hS
  have hle : submoduleInProof_238 τ subringMvPolynomial x D 0 ∅ ≤ Submodule.span ℂ
      (((KillingFormToSubmoduleCondition z δ D).image (fun γ => fun u : subringMvPolynomial => mvPowerSeries_8 (x u) γ) : Finset (subringMvPolynomial → ℂ)) :
        Set (subringMvPolynomial → ℂ)) := by
    rw [submoduleInProof_238, Submodule.span_le]
    rintro f ⟨β, hβ, a, _, ha, rfl⟩
    have ha0 : a = 0 := funext fun k => Nat.le_zero.mp (ha k)
    subst ha0
    have : (fun u : subringMvPolynomial => mono τ x β 0 (u : ℂ)) = fun u : subringMvPolynomial => mvPowerSeries_8 (x u) β := by
      funext u; simp [mono]
    rw [this]
    exact MemAntidiagonalTupleMaxSynthTheory.submoduleSpanInProof_32 subringMvPolynomial x z δ D hS β (Finset.Nat.mem_antidiagonalTuple.mp hβ)
  calc Module.finrank ℂ (submoduleInProof_238 τ subringMvPolynomial x D 0 ∅) ≤ _ := Submodule.finrank_mono hle
    _ ≤ ((KillingFormToSubmoduleCondition z δ D).image (fun γ => fun u : subringMvPolynomial => mvPowerSeries_8 (x u) γ)).card :=
        finrank_span_finset_le_card _
    _ ≤ (KillingFormToSubmoduleCondition z δ D).card := Finset.card_image_le

end JInvariantUnlikelyIntersections.H
