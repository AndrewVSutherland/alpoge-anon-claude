module
public import P.DiophantineApplications.PowerSeriesAtPoints.ResidualByPow

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Finset

namespace MatrixCondition_59

section Coeffs
variable {E M : Type} [CommRing E]

def CoeffCondition_36 (A : Subring E) (g : MvPolynomial M E) : Prop := ∀ β, g.coeff β ∈ A

variable {A : Subring E}

theorem coeffCondition_66 {g h : MvPolynomial M E} (hg : CoeffCondition_36 A g) (hh : CoeffCondition_36 A h) :
    CoeffCondition_36 A (g + h) :=
  fun β => by simpa using A.add_mem (hg β) (hh β)

theorem mulMembership_11 {g h : MvPolynomial M E} (hg : CoeffCondition_36 A g) (hh : CoeffCondition_36 A h) :
    CoeffCondition_36 A (g * h) := by
  classical
  intro β
  rw [MvPolynomial.coeff_mul]
  exact A.sum_mem fun x _ => A.mul_mem (hg _) (hh _)

theorem coeffConditionMvPolynomial_8 {a : E} (ha : a ∈ A) : CoeffCondition_36 A (MvPolynomial.C a : MvPolynomial M E) := by
  classical
  intro β
  rw [MvPolynomial.coeff_C]
  split_ifs
  · exact ha
  · exact A.zero_mem

theorem coeffConditionMvPolynomial_12 : CoeffCondition_36 A (1 : MvPolynomial M E) := by
  rw [← MvPolynomial.C_1]
  exact coeffConditionMvPolynomial_8 A.one_mem

theorem coeffConditionMvPolynomial_14 {g : MvPolynomial M E} (i : M) (hg : CoeffCondition_36 A g) :
    CoeffCondition_36 A (MvPolynomial.X i * g) := by
  classical
  intro β
  rw [MvPolynomial.coeff_X_mul']
  split_ifs
  · exact hg _
  · exact A.zero_mem

theorem coeffConditionMembership_4 {N : Type} {s : Finset N} {g : N → MvPolynomial M E}
    (h : ∀ x ∈ s, CoeffCondition_36 A (g x)) : CoeffCondition_36 A (∑ x ∈ s, g x) := by
  intro β
  rw [MvPolynomial.coeff_sum]
  exact A.sum_mem fun x hx => h x hx β

theorem coeffCondition_55 [Algebra ℚ E] (hq : ∀ (q : ℚ), ∀ a ∈ A, q • a ∈ A) (q : ℚ) {g : MvPolynomial M E}
    (hg : CoeffCondition_36 A g) : CoeffCondition_36 A (q • g) := by
  intro β
  rw [MvPolynomial.coeff_smul]
  exact hq q _ (hg β)

theorem coeffCondition_61 [Fintype M] {D : M → E → E} (hD : ∀ i, ∀ a ∈ A, D i a ∈ A)
    {g : MvPolynomial M E} (hg : CoeffCondition_36 A g) : CoeffCondition_36 A (mvPolynomialInProof_346 D g) := by
  classical
  unfold mvPolynomialInProof_346
  refine coeffConditionMembership_4 fun i _ => coeffConditionMvPolynomial_14 i (coeffConditionMembership_4 fun β _ => ?_)
  intro γ
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  · exact hD i _ (hg β)
  · exact A.zero_mem

theorem coeffCondition_90 {δ : MvPolynomial M E → MvPolynomial M E}
    (hδ : ∀ g, CoeffCondition_36 A g → CoeffCondition_36 A (δ g)) (m : ℕ) {g : MvPolynomial M E} (hg : CoeffCondition_36 A g) :
    CoeffCondition_36 A (δ^[m] g) := by
  induction m with
  | zero => exact hg
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact hδ _ ih

theorem coeffConditionPowerSeries [Algebra ℚ E] (hq : ∀ (q : ℚ), ∀ a ∈ A, q • a ∈ A) {δ : MvPolynomial M E → MvPolynomial M E}
    (hδ : ∀ g, CoeffCondition_36 A g → CoeffCondition_36 A (δ g)) {f : MvPolynomial M E} (hf : CoeffCondition_36 A f) (m : ℕ) :
    CoeffCondition_36 A (PowerSeries.coeff m (residualByPow δ f)) := by
  unfold residualByPow
  rw [PowerSeries.coeff_mk]
  exact coeffCondition_55 hq _
    (coeffCondition_90 (fun g hg => coeffCondition_66 (hδ g hg) (mulMembership_11 hf hg)) m coeffConditionMvPolynomial_12)

theorem valueEqZero_1104 [Fintype M] {D : M → E → E} {g : MvPolynomial M E}
    (h : ∀ i β, D i (g.coeff β) = 0) : mvPolynomialInProof_346 D g = 0 := by
  unfold mvPolynomialInProof_346
  simp [h]

theorem mvPolynomialIdentity_537 [Fintype M] {D : M → E → E} (hD : ∀ i, D i 0 = 0) (a : E) :
    mvPolynomialInProof_346 D (MvPolynomial.C a) = ∑ i, MvPolynomial.X i * MvPolynomial.C (D i a) := by
  classical
  unfold mvPolynomialInProof_346
  refine sum_congr rfl fun i _ => ?_
  by_cases ha : a = 0
  · subst ha
    simp [hD]
  · rw [MvPolynomial.C_apply, MvPolynomial.support_monomial]
    simp only [ha, ↓reduceIte, sum_singleton, MvPolynomial.coeff_monomial]
    rfl

end Coeffs

section MvPolynomialPolynomialConstBallData
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : MatrixIsSymmHermiteHermiteData k K} {ι : Type}
  [DecidableEq ι] {P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)} (Y : EtaleCoordinatesCoordConstPrimesData P)

theorem inrEqZero_6 (j j' : 𝓑.CardCarrier) :
    Y.pd (.inl j') (Y.aevalIff_4 (.inl j)) = -(if j' = j then 1 else 0) := by
  rw [EtaleCoordinatesCoordConstPrimesData.aevalIff_4, map_sub, Y.hValueEqZero_5, Y.hAlgebraMapIdentity_2, P.hEqInProof]
  split_ifs with h h' h'
  · rw [𝓑.hOneIdentity, map_one, map_one, zero_sub]
  · exact absurd (Sum.inl_injective h) h'
  · subst h'
    exact absurd rfl h
  · simp

theorem inlEqZero_4 (j : 𝓑.CardCarrier) (l : ι) : Y.pd (.inl j) (Y.aevalIff_4 (.inr l))⁻¹ = 0 := by
  rw [Derivation.leibniz_inv, EtaleCoordinatesCoordConstPrimesData.aevalIff_4, map_sub, Y.hValueEqZero_5, Y.hAlgebraMapIdentity_2, P.hEqInProof]
  simp

theorem sMembership_43 (S : Subalgebra P.L Y.E) (q : ℚ) {a : Y.E} (ha : a ∈ S) : q • a ∈ S := by
  rw [Rat.smul_def, ← map_ratCast (algebraMap P.L Y.E)]
  exact S.mul_mem (S.algebraMap_mem _) ha

variable {M : Type} [Fintype M]

theorem coeffConditionToSubring_2 (𝒪 : primeAlgebraicNumbers Y) (p : M ↪ ι)
    (hreg : ∀ l n i, Y.aevalIffInr l n i ∈ 𝒪.O (𝒪.pt (.inr i)))
    (hoff : ∀ l n v, v ∉ Set.range 𝒪.pt → Y.valuationEqOne_2 l n ∈ 𝒪.O v) (v : 𝒪.Λ)
    (hj : ∀ j, v ≠ 𝒪.pt (.inl j)) (hi : ∀ i, v ≠ 𝒪.pt (.inr (p i))) :
    CoeffCondition_36 (𝒪.O v).toSubring (∑ i, MvPolynomial.X i * MvPolynomial.C (Y.valuationEqOne_2 (p i) 0)) := by
  refine coeffConditionMembership_4 fun i _ => coeffConditionMvPolynomial_14 i (coeffConditionMvPolynomial_8 ?_)
  by_cases hvImpl : v ∈ Set.range 𝒪.pt
  · obtain ⟨q, rfl⟩ := hvImpl
    cases q with
    | inl j => exact absurd rfl (hj j)
    | inr l =>
      have hNeInProof : p i ≠ l := fun h => hi i (h ▸ rfl)
      simpa [EtaleCoordinatesCoordConstPrimesData.aevalIffInr, hNeInProof] using hreg (p i) 0 l
  · exact hoff _ _ _ hvImpl

variable [CharZero k]

def derivationMvPolynomial_6 (s : 𝓑.CardCarrier → P.L) : Derivation ℚ Y.E Y.E :=
  (∑ j, algebraMap P.L Y.E (s j) • Y.pd (.inl j)).restrictScalars ℚ

theorem inlIdentity_51 (s : 𝓑.CardCarrier → P.L) (g : Y.E) :
    derivationMvPolynomial_6 Y s g = ∑ j, s j • Y.pd (.inl j) g := by
  simp [derivationMvPolynomial_6, Algebra.smul_def]

theorem inlIdentitySubalgebraMem (𝒪 : primeAlgebraicNumbers Y) (s : 𝓑.CardCarrier → P.L) (l : 𝒪.Λ) {a : Y.E} (ha : a ∈ 𝒪.O l) :
    derivationMvPolynomial_6 Y s a ∈ 𝒪.O l := by
  rw [inlIdentity_51]
  exact Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _ (𝒪.intermediateFieldAlgebraicNumbers _ l a ha) _

theorem residualByPowIdentity_4 (p : M → ι) {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = mvPolynomialInProof_346 (fun i => ⇑(derivationMvPolynomial_6 Y (inlIdentityInr P (p i)))) g) :
    Y.powerSeriesMvPolynomial_3 p = residualByPow δ (∑ i, MvPolynomial.X i * MvPolynomial.C (Y.valuationEqOne_2 (p i) 0)) := by
  unfold EtaleCoordinatesCoordConstPrimesData.powerSeriesMvPolynomial_3
  congr 1
  funext g
  rw [hδ]
  congr 1
  funext i a
  rw [inlIdentity_51]

theorem coeffConditionToSubring_3 (𝒪 : primeAlgebraicNumbers Y) (p : M → ι)
    {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = mvPolynomialInProof_346 (fun i => ⇑(derivationMvPolynomial_6 Y (inlIdentityInr P (p i)))) g) (l : 𝒪.Λ)
    {f : MvPolynomial M Y.E} (hf : CoeffCondition_36 (𝒪.O l).toSubring f) (m : ℕ) :
    CoeffCondition_36 (𝒪.O l).toSubring (PowerSeries.coeff m (residualByPow δ f)) :=
  coeffConditionPowerSeries (fun q _ ha => sMembership_43 Y _ q ha)
    (fun g hg => (hδ g).symm ▸ coeffCondition_61 (fun _ _ ha => inlIdentitySubalgebraMem Y 𝒪 _ l ha) hg) hf m

theorem coeffConditionToSubring (𝒪 : primeAlgebraicNumbers Y) (p : M → ι)
    {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = mvPolynomialInProof_346 (fun i => ⇑(derivationMvPolynomial_6 Y (inlIdentityInr P (p i)))) g) (l : 𝒪.Λ) (m : ℕ)
    {g : MvPolynomial M Y.E} (hg : CoeffCondition_36 (𝒪.O l).toSubring g) :
    CoeffCondition_36 (𝒪.O l).toSubring ((⇑δ)^[m] g) :=
  coeffCondition_90
    (fun g hg => (hδ g).symm ▸ coeffCondition_61 (fun _ _ ha => inlIdentitySubalgebraMem Y 𝒪 _ l ha) hg) m hg

theorem aevalIffMemInl_2 (hT : PrimesSubgroupEquivPolynomialData) (𝒪 : primeAlgebraicNumbers Y) (p : M → ι)
    {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = mvPolynomialInProof_346 (fun i => ⇑(derivationMvPolynomial_6 Y (inlIdentityInr P (p i)))) g)
    (hq : ∀ l j, Y.valuationEqOne_2 l 0 + inlIdentityInr P l j • (Y.aevalIff_4 (.inl j))⁻¹ ∈ 𝒪.O (𝒪.pt (.inl j)))
    (j : 𝓑.CardCarrier) (m : ℕ) (β : M →₀ ℕ) :
    Y.aevalIff_4 (.inl j) * (PowerSeries.coeff m
      (residualByPow δ (∑ i, MvPolynomial.X i * MvPolynomial.C (Y.valuationEqOne_2 (p i) 0)))).coeff β ∈ 𝒪.O (𝒪.pt (.inl j)) := by
  set z := Y.aevalIff_4 (.inl j)
  set f : MvPolynomial M Y.E := ∑ i, MvPolynomial.X i * MvPolynomial.C (Y.valuationEqOne_2 (p i) 0)
  set g : MvPolynomial M Y.E := ∑ i, MvPolynomial.X i * MvPolynomial.C (-(inlIdentityInr P (p i) j • z⁻¹))
  have hz : z ≠ 0 := 𝒪.hAevalIffNeZero _
  have hOneIdentity_20 : δ (MvPolynomial.C z) = g * MvPolynomial.C z := by
    rw [hδ, mvPolynomialIdentity_537 (fun i => map_zero _), Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← map_mul, inlIdentity_51]
    congr 2
    simp only [z, inrEqZero_6, smul_neg, smul_ite, smul_zero, sum_neg_distrib, sum_ite_eq', mem_univ,
      ↓reduceIte, neg_mul, smul_mul_assoc, inv_mul_cancel₀ hz]
  have hfg : f - g = ∑ i, MvPolynomial.X i * MvPolynomial.C (Y.valuationEqOne_2 (p i) 0 + inlIdentityInr P (p i) j • z⁻¹) := by
    simp only [f, g, ← sum_sub_distrib, map_add, map_neg]
    refine sum_congr rfl fun i _ => ?_
    ring
  have hA : CoeffCondition_36 (𝒪.O (𝒪.pt (.inl j))).toSubring (f - g) := by
    rw [hfg]
    exact coeffConditionMembership_4 fun i _ => coeffConditionMvPolynomial_14 i (coeffConditionMvPolynomial_8 (hq (p i) j))
  rw [← MvPolynomial.coeff_C_mul, show f = g + (f - g) by ring, (hT (MvPolynomial M Y.E) δ).1, PowerSeries.coeff_mul, mul_sum]
  refine coeffConditionMembership_4 (A := (𝒪.O (𝒪.pt (.inl j))).toSubring) (fun x _ => ?_) β
  rw [← mul_assoc, (hT (MvPolynomial M Y.E) δ).2.2.1 g (MvPolynomial.C z) x.1 hOneIdentity_20]
  exact mulMembership_11 (coeffCondition_55 (fun q _ ha => sMembership_43 Y _ q ha) _
    (coeffConditionToSubring Y 𝒪 p hδ _ _ (coeffConditionMvPolynomial_8 (𝒪.localRingMembership_2 _))))
    (coeffConditionToSubring_3 Y 𝒪 p hδ _ hA _)

theorem powerSeriesEqMvPolynomial (hT : PrimesSubgroupEquivPolynomialData) (𝒪 : primeAlgebraicNumbers Y) (p : M ↪ ι)
    {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = mvPolynomialInProof_346 (fun i => ⇑(derivationMvPolynomial_6 Y (inlIdentityInr P (p i)))) g)
    (hreg : ∀ l n i, Y.aevalIffInr l n i ∈ 𝒪.O (𝒪.pt (.inr i))) (i : M) :
    ∃ χ : PowerSeries (MvPolynomial M Y.E),
      (∀ m β, (PowerSeries.coeff m χ).coeff β ∈ 𝒪.O (𝒪.pt (.inr (p i)))) ∧
      residualByPow δ (∑ l, MvPolynomial.X l * MvPolynomial.C (Y.valuationEqOne_2 (p l) 0)) =
        powerSeries_9 (MvPolynomial.X i * MvPolynomial.C (Y.aevalIff_4 (.inr (p i)))⁻¹) * χ := by
  classical
  set w := (Y.aevalIff_4 (.inr (p i)))⁻¹
  set f : MvPolynomial M Y.E := ∑ l, MvPolynomial.X l * MvPolynomial.C (Y.valuationEqOne_2 (p l) 0)
  have hr : f - MvPolynomial.X i * MvPolynomial.C w =
      ∑ l, MvPolynomial.X l * MvPolynomial.C (Y.aevalIffInr (p l) 0 (p i)) := by
    simp only [f, EtaleCoordinatesCoordConstPrimesData.aevalIffInr, map_sub, mul_sub, sum_sub_distrib, p.injective.eq_iff, zero_add,
      pow_one, apply_ite MvPolynomial.C, map_zero, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, w]
  have h0 : δ (MvPolynomial.X i * MvPolynomial.C w) = 0 := by
    rw [hδ]
    refine valueEqZero_1104 fun l β => ?_
    rw [mul_comm, MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial]
    split_ifs
    · rw [inlIdentity_51]
      simp [w, inlEqZero_4]
    · exact map_zero _
  refine ⟨residualByPow δ (f - MvPolynomial.X i * MvPolynomial.C w), fun m β => ?_, ?_⟩
  · refine coeffConditionToSubring_3 Y 𝒪 p hδ _ ?_ m β
    rw [hr]
    exact coeffConditionMembership_4 fun l _ => coeffConditionMvPolynomial_14 l (coeffConditionMvPolynomial_8 (hreg _ _ _))
  · rw [← (hT (MvPolynomial M Y.E) δ).2.1 _ h0, ← (hT (MvPolynomial M Y.E) δ).1, add_sub_cancel]

end MvPolynomialPolynomialConstBallData

end MatrixCondition_59

open MatrixCondition_59 in
theorem matrixCondition_53 : MatrixCondition_59 := by
  intro hT hP logHeightInProof_11 k K _ _ _ _ 𝓑 ι M _ _ P Y 𝒪 p
  obtain ⟨hreg, hoff, hq, -⟩ := logHeightInProof_11 k K 𝓑 ι P Y 𝒪
  obtain ⟨δ, hδ⟩ := (hP Y.E M fun i => derivationMvPolynomial_6 Y (inlIdentityInr P (p i))).1
  rw [residualByPowIdentity_4 Y p hδ]
  exact ⟨fun m β v hj hi => coeffConditionToSubring_3 Y 𝒪 p hδ v (coeffConditionToSubring_2 Y 𝒪 p hreg hoff v hj hi) m β,
    fun m β j => aevalIffMemInl_2 Y hT 𝒪 p hδ hq j m β, powerSeriesEqMvPolynomial Y hT 𝒪 p hδ hreg⟩

end Corollaries.Curves
