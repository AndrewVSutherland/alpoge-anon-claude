import P.ArithmeticHyperbolicity.ModelsAndBlowups.PolynomialMvPolynomial
import P.ArithmeticHyperbolicity.ModelsAndBlowups.SumNeZero
import P.ArithmeticHyperbolicity.ModelsAndBlowups.AppEqRel

noncomputable section

open MvPolynomial

namespace Arithmetic.Hyperbolic.IsReducedFiniteTypeTheory

open Arithmetic.Hyperbolic

theorem pairIdentitySubalgebraMetric (hD : IsDomainFiniteTypeCondition_3) {k K κ ι : Type} [Field k] [Algebra k ℂ]
    [Field K] [Algebra k K]
    [Fintype κ] [Fintype ι] {n : ℕ} {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k}
    {Z : UniformlyEncardCondition n}
    {c : ι → ℂ} {F : ι → Polynomial (MvPolynomial (Fin n) k)}
    {G : κ → Polynomial (MvPolynomial (Fin n) k)}
    {B : ℝ}
    (hred : ∀ (B : Type) [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B],
      IsReduced (TensorProduct k ℂ B))
    (hZImpl : AlgebraMapPolynomialCondition ξ t Δ Z) (hc : LinearIndependent k c)
    (hB : ∀ p ∈ Z.pts, ‖∑ a, c a * derivationInProof_2 (polynomialMvPolynomial_8 (F a)) p‖ ^ 2 ≤
      B * detIdentity fun j => derivationInProof_2 (polynomialMvPolynomial_8 (G j)) p)
    (O : ValuationSubring K) (hO : ∀ a : k, algebraMap k K a ∈ O) (a0 : ι)
    (rEqZero : subalgebraMetric ξ t (F a0) ≠ 0)
    (hu : ∀ a, subalgebraMetric ξ t (F a) / subalgebraMetric ξ t (F a0) ∈ O)
    (hw : ∀ j, O.valuation (subalgebraMetric ξ t (G j) / subalgebraMetric ξ t (F a0)) < 1) : False := by
  classical
  set pairIdentity := subalgebraMetric ξ t (F a0) with pairIdentitySubalgebraMetric_2
  set u : ι → K := fun a => subalgebraMetric ξ t (F a) / pairIdentity with hudef
  set w : κ → K := fun j => subalgebraMetric ξ t (G j) / pairIdentity with starInProof_8
  set finiteIndexInProof : Fin n → K := fun i => if ξ i ∈ O then ξ i else (ξ i)⁻¹ with finiteIndexInProof_79
  set t' : K := if t ∈ O then t else t⁻¹ with hboundInProof_2
  have hFiniteIndexIdentity_2 : ∀ i, finiteIndexInProof i ∈ O := fun i => by
    simp only [finiteIndexInProof_79]
    split_ifs with h
    exacts [h, (O.mem_or_inv_mem _).resolve_left h]
  have hByIdentity_175 : t' ∈ O := by
    simp only [hboundInProof_2]
    split_ifs with h
    exacts [h, (O.mem_or_inv_mem _).resolve_left h]
  set rangeEqTop : Set K := Set.range u ∪ Set.range w ∪ Set.range finiteIndexInProof ∪ {t'} with submoduleSpanInProof_54
  set A : Subalgebra k K := Algebra.adjoin k rangeEqTop with hAEqAdd
  have hgf : rangeEqTop.Finite :=
    (((Set.finite_range u).union (Set.finite_range w)).union (Set.finite_range finiteIndexInProof)).union
      (Set.finite_singleton t')
  have : Algebra.FiniteType k A := by
    rw [← Subalgebra.fg_iff_finiteType, hAEqAdd, ← hgf.coe_toFinset]
    exact Subalgebra.fg_adjoin_finset _
  have hAO : ∀ x ∈ A, x ∈ O := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ((⟨a, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩) | hx
      · exact hu a
      · exact (O.valuation_le_one_iff _).1 (hw j).le
      · exact hFiniteIndexIdentity_2 i
      · rw [Set.mem_singleton_iff.1 hx]; exact hByIdentity_175
    | algebraMap r => exact hO r
    | add x y _ _ hx hy => exact O.add_mem _ _ hx hy
    | mul x y _ _ hx hy => exact O.mul_mem _ _ hx hy
  have hMem_23 : ∀ a, u a ∈ A := fun a => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, rfl⟩)))
  have hwA : ∀ j, w j ∈ A := fun j => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
  have hAMembership_2 : ∀ i, ξ i ∈ A ∨ (ξ i)⁻¹ ∈ A := fun i => by
    have : finiteIndexInProof i ∈ A := Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
    simp only [finiteIndexInProof_79] at this
    split_ifs at this
    exacts [Or.inl this, Or.inr this]
  have htA : t ∈ A ∨ t⁻¹ ∈ A := by
    have : t' ∈ A := Algebra.subset_adjoin (Or.inr rfl)
    simp only [hboundInProof_2] at this
    split_ifs at this
    exacts [Or.inl this, Or.inr this]
  obtain ⟨h, submoduleSubfield_5, listHeightLog, hhx⟩ := eNeAdjoin A (mulDistinct_4 hZImpl A hAMembership_2 htA)
    (Sum.elim ξ ![t, (aeval ξ Δ)⁻¹, pairIdentity, pairIdentity⁻¹] : Fin n ⊕ Fin 4 → K)
  let ρ : A →+* O := (A.val.toRingHom).codRestrict O.toSubring (fun x => hAO x x.2)
  let q : Ideal A := (IsLocalRing.maximalIdeal O).comap ρ
  have : q.IsPrime := Ideal.comap_isPrime _ _
  let φ : ι → A ⧸ q := fun a => Ideal.Quotient.mk q ⟨u a, hMem_23 a⟩
  have hu0 : (⟨u a0, hMem_23 a0⟩ : A) = 1 := Subtype.ext (show pairIdentity / pairIdentity = 1 from div_self rEqZero)
  have hφ : φ ≠ 0 := by
    intro h0
    have := congrFun h0 a0
    simp only [φ, hu0, map_one, Pi.zero_apply] at this
    exact one_ne_zero this
  obtain ⟨subringInProof_19, hzb⟩ := sumNeZero_3 (hred (A ⧸ q)) hc hφ
  let z : A →ₐ[k] ℂ := subringInProof_19.comp (Ideal.Quotient.mkₐ k q)
  have hzw : ∀ j, z ⟨w j, hwA j⟩ = 0 := by
    intro j
    have : (⟨w j, hwA j⟩ : A) ∈ q := by
      change ρ _ ∈ IsLocalRing.maximalIdeal O
      rw [ValuationSubring.valuation_lt_one_iff]
      exact hw j
    simp [z, Ideal.Quotient.eq_zero_iff_mem.2 this]
  obtain ⟨ε, hε, hExpEqBy_3⟩ := detIdentityLtSum (κ := κ) c (fun a => z ⟨u a, hMem_23 a⟩) B hzb
  have hAevalDistinct_3 : (⟨h, submoduleSubfield_5⟩ : A) ≠ 0 := fun h0 => listHeightLog (congrArg Subtype.val h0)
  obtain ⟨z', hHzSubmoduleSubfield, hz'⟩ := hD k A (ι ⊕ κ) ⟨h, submoduleSubfield_5⟩
    (Sum.elim (fun a => (⟨u a, hMem_23 a⟩ : A)) (fun j => (⟨w j, hwA j⟩ : A))) z hAevalDistinct_3 ε hε
  obtain ⟨R, supportCoeff_37, isLocalizationMk, hR, hLogLeR⟩ := appEqRel A ⟨h, submoduleSubfield_5⟩ hAevalDistinct_3 z' hHzSubmoduleSubfield
  have hxR : ∀ e, (Sum.elim ξ ![t, (aeval ξ Δ)⁻¹, pairIdentity, pairIdentity⁻¹] : Fin n ⊕ Fin 4 → K) e ∈ R :=
    fun e => hR _ (hhx e)
  have rationalPoint_11 : ∀ i, ξ i ∈ R := fun i => hxR (Sum.inl i)
  have normAddLe : t ∈ R := hxR (Sum.inr 0)
  have hAevalEqInr : (aeval ξ Δ)⁻¹ ∈ R := hxR (Sum.inr 1)
  have hPairIdentityEqInr_2 : pairIdentity ∈ R := hxR (Sum.inr 2)
  have hPairIdentityEqInr : pairIdentity⁻¹ ∈ R := hxR (Sum.inr 3)
  obtain ⟨p, hp, hpS⟩ := mvPolynomialIdentity_10 hZImpl R rationalPoint_11 normAddLe hAevalEqInr isLocalizationMk
  set submoduleInProof_24 := isLocalizationMk ⟨pairIdentity, hPairIdentityEqInr_2⟩ with submodulePairIdentity
  have hPolynomialGtAlgebraMap : submoduleInProof_24 ≠ 0 := by
    intro h0
    have h1 : (⟨pairIdentity, hPairIdentityEqInr_2⟩ * ⟨pairIdentity⁻¹, hPairIdentityEqInr⟩ : R) = 1 := Subtype.ext (mul_inv_cancel₀ rEqZero)
    have := congrArg isLocalizationMk h1
    rw [map_mul, ← submodulePairIdentity, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have hvalImpl : ∀ (S : Polynomial (MvPolynomial (Fin n) k))
      (x : K) (hx : x ∈ A), subalgebraMetric ξ t S = x * pairIdentity →
      derivationInProof_2 (polynomialMvPolynomial_8 S) p = z' ⟨x, hx⟩ * submoduleInProof_24 := by
    intro S x hx hS
    rw [← derivationIdentity_3, hpS, ← hLogLeR, submodulePairIdentity, ← map_mul]
    congr 1
    apply Subtype.ext
    simp [toRingHomPolynomialEq, hS]
  have hFa : ∀ a, derivationInProof_2 (polynomialMvPolynomial_8 (F a)) p = z' ⟨u a, hMem_23 a⟩ * submoduleInProof_24 := fun a =>
    hvalImpl _ _ _ (by simp [hudef, div_mul_cancel₀ _ rEqZero])
  have hGj : ∀ j, derivationInProof_2 (polynomialMvPolynomial_8 (G j)) p = z' ⟨w j, hwA j⟩ * submoduleInProof_24 := fun j =>
    hvalImpl _ _ _ (by simp [starInProof_8, div_mul_cancel₀ _ rEqZero])
  have hbound := hB p hp
  simp only [hFa, hGj] at hbound
  have hsum : ∑ a, c a * (z' ⟨u a, hMem_23 a⟩ * submoduleInProof_24) = (∑ a, c a * z' ⟨u a, hMem_23 a⟩) * submoduleInProof_24 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hContDiffEqContDiffId : (detIdentity fun j => z' ⟨w j, hwA j⟩ * submoduleInProof_24) = (detIdentity fun j => z' ⟨w j, hwA j⟩) * ‖submoduleInProof_24‖ ^ 2 := by
    unfold detIdentity
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [norm_mul, mul_pow]
  rw [hsum, hContDiffEqContDiffId, norm_mul, mul_pow] at hbound
  have hlt := hExpEqBy_3 (fun a => z' ⟨u a, hMem_23 a⟩) (fun j => z' ⟨w j, hwA j⟩)
    (fun a => by simpa using hz' (Sum.inl a)) (fun j => by simpa [hzw] using hz' (Sum.inr j))
  have hW : 0 < ‖submoduleInProof_24‖ ^ 2 := by positivity
  nlinarith

end Arithmetic.Hyperbolic.IsReducedFiniteTypeTheory
