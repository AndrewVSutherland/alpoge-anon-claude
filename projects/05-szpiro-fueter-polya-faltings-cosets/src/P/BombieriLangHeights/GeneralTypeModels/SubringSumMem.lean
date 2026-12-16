module
public import P.BombieriLangHeights.GeneralTypeModels.IdealCondition

@[expose] public section

namespace Arithmetic.V.SchemeSetting

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem sumEqDet_6 {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {n : ℕ} (f : M [⋀^Fin n]→ₗ[R] N)
    (E : Matrix (Fin n) (Fin n) R) (v : Fin n → M) :
    f (fun i => ∑ j, E i j • v j) = E.det • f v := by
  classical
  have h1 : f (fun i => ∑ j, E i j • v j) =
      ∑ r : Fin n → Fin n, (∏ i, E i (r i)) • f (fun i => v (r i)) := by
    have := f.toMultilinearMap.map_sum (fun i j => E i j • v j)
    rw [AlternatingMap.coe_multilinearMap] at this
    rw [this]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact f.toMultilinearMap.map_smul_univ (fun i => E i (r i)) (fun i => v (r i))
  have h0 : ∀ r : Fin n → Fin n, ¬ Function.Injective r → f (fun i => v (r i)) = 0 := by
    intro r hr
    simp only [Function.Injective, not_forall] at hr
    obtain ⟨i, j, hij, hNeInProof⟩ := hr
    exact f.map_eq_zero_of_eq _ (by simp only [hij]) hNeInProof
  have h2 : ∑ r : Fin n → Fin n, (∏ i, E i (r i)) • f (fun i => v (r i)) =
      ∑ σ : Equiv.Perm (Fin n), (∏ i, E i (σ i)) • f (fun i => v (σ i)) := by
    symm
    refine Eq.trans (Finset.sum_map Finset.univ
      ⟨fun σ : Equiv.Perm (Fin n) => (σ : Fin n → Fin n), DFunLike.coe_injective⟩
      (fun r => (∏ i, E i (r i)) • f (fun i => v (r i)))).symm ?_
    refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
    have hni : ¬ Function.Injective r := by
      intro hinj
      exact hr (Finset.mem_map.2 ⟨Equiv.ofBijective r (Finite.injective_iff_bijective.1 hinj),
        Finset.mem_univ _, rfl⟩)
    rw [h0 r hni, smul_zero]
  rw [h1, h2, ← Matrix.det_transpose, Matrix.det_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hp := f.map_perm v σ
  rw [show (fun i => v (σ i)) = v ∘ σ from rfl, hp]
  simp only [Matrix.transpose_apply]
  rw [smul_assoc, smul_comm]

section MatrixLinearIndependentCondition

variable (A : Subalgebra k K)

private theorem asIdealNotMem_10 (p : PrimeSpectrum A) : (1 : A) ∉ p.asIdeal :=
  fun h => p.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)

private def subringInProof_109 (p : PrimeSpectrum A) : Subring K where
  carrier := asIdealInProof A p
  zero_mem' := ⟨1, asIdealNotMem_10 A p, by simp⟩
  one_mem' := ⟨1, asIdealNotMem_10 A p, by simp⟩
  mul_mem' := by
    rintro a c ⟨s, hs, ha⟩ ⟨t, ht, hc⟩
    refine ⟨s * t, fun h => (p.isPrime.mem_or_mem h).elim hs ht, ?_⟩
    have e : ((s * t : A) : K) * (a * c) = ((s : K) * a) * ((t : K) * c) := by
      push_cast; ring
    rw [e]
    exact mul_mem ha hc
  add_mem' := by
    rintro a c ⟨s, hs, ha⟩ ⟨t, ht, hc⟩
    refine ⟨s * t, fun h => (p.isPrime.mem_or_mem h).elim hs ht, ?_⟩
    have e : ((s * t : A) : K) * (a + c) =
        (t : K) * ((s : K) * a) + (s : K) * ((t : K) * c) := by
      push_cast; ring
    rw [e]
    exact add_mem (mul_mem t.2 ha) (mul_mem s.2 hc)
  neg_mem' := by
    rintro a ⟨s, hs, ha⟩
    exact ⟨s, hs, by rw [mul_neg]; exact neg_mem ha⟩

private theorem aMemAsIdeal (p : PrimeSpectrum A) {a : K}
    (ha : a ∈ A) : a ∈ asIdealInProof A p :=
  ⟨1, asIdealNotMem_10 A p, by simpa using ha⟩

private theorem localRingInclusion {p q : PrimeSpectrum A} (hpq : p ≤ q) :
    asIdealInProof A q ⊆ asIdealInProof A p :=
  fun _ ⟨s, hs, h⟩ => ⟨s, fun h' => hs ((PrimeSpectrum.asIdeal_le_asIdeal p q).2 hpq h'), h⟩

private theorem valueNeZero_153 {p : PrimeSpectrum A} {s : A}
    (hs : s ∉ p.asIdeal) : (s : K) ≠ 0 := by
  intro h
  apply hs
  have : s = 0 := Subtype.ext (by simpa using h)
  rw [this]
  exact zero_mem _

private theorem localRingMembership {p : PrimeSpectrum A} {s : A}
    (hs : s ∉ p.asIdeal) : (s : K)⁻¹ ∈ asIdealInProof A p :=
  ⟨s, hs, by rw [mul_inv_cancel₀ (valueNeZero_153 A hs)]; exact one_mem _⟩

variable {A} {n : ℕ} {q : PrimeSpectrum A} {y : Fin n → K}

private theorem subringEqKaehlerDifferential
    (hD : ∀ z ∈ asIdealInProof A q, ∃ c : Fin n → K, (∀ i, c i ∈ asIdealInProof A q) ∧
      KaehlerDifferential.D k K z = ∑ i, c i • KaehlerDifferential.D k K (y i))
    {p : PrimeSpectrum A} (hpq : p ≤ q) {z : K} (hz : z ∈ asIdealInProof A p) :
    ∃ e : Fin n → subringInProof_109 A p,
      KaehlerDifferential.D k K z = ∑ i, (e i : K) • KaehlerDifferential.D k K (y i) := by
  obtain ⟨s, hs, ha⟩ := hz
  obtain ⟨c, hc, hca⟩ := hD _ (aMemAsIdeal A q ha)
  obtain ⟨c', hc', hcs⟩ := hD _ (aMemAsIdeal A q s.2)
  have hNeInProof := valueNeZero_153 A hs
  have hCoeffMemS : z ∈ subringInProof_109 A p := ⟨s, hs, ha⟩
  refine ⟨fun i => ⟨(s : K)⁻¹ * (c i - z * c' i), ?_⟩, ?_⟩
  · exact (subringInProof_109 A p).mul_mem (localRingMembership A hs)
      ((subringInProof_109 A p).sub_mem (localRingInclusion A hpq (hc i))
        ((subringInProof_109 A p).mul_mem hCoeffMemS (localRingInclusion A hpq (hc' i))))
  · have hl := (KaehlerDifferential.D k K).leibniz (s : K) z
    rw [hca, hcs] at hl
    have hDistStrictBound : KaehlerDifferential.D k K z = (s : K)⁻¹ •
        (∑ i, c i • KaehlerDifferential.D k K (y i) -
          z • ∑ i, c' i • KaehlerDifferential.D k K (y i)) := by
      rw [hl, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hNeInProof, one_smul]
    rw [hDistStrictBound, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only
    module

private theorem wedgeDIdentity_3
    (hD : ∀ z ∈ asIdealInProof A q, ∃ c : Fin n → K, (∀ i, c i ∈ asIdealInProof A q) ∧
      KaehlerDifferential.D k K z = ∑ i, c i • KaehlerDifferential.D k K (y i))
    {p : PrimeSpectrum A} (hpq : p ≤ q) {z : Fin n → K}
    (hz : ∀ i, z i ∈ asIdealInProof A p) :
    ∃ d : subringInProof_109 A p, wedgeD k n z = (d : K) • wedgeD k n y := by
  choose E hE using fun i => subringEqKaehlerDifferential hD hpq (hz i)
  refine ⟨(Matrix.of E).det, ?_⟩
  change _ = (subringInProof_109 A p).subtype (Matrix.of E).det • _
  rw [RingHom.map_det]
  unfold wedgeD
  rw [← sumEqDet_6]
  congr 1
  funext i
  rw [hE i]
  rfl

private theorem piTensorProductIdentity_4 {m : ℕ}
    (hD : ∀ z ∈ asIdealInProof A q, ∃ c : Fin n → K, (∀ i, c i ∈ asIdealInProof A q) ∧
      KaehlerDifferential.D k K z = ∑ i, c i • KaehlerDifferential.D k K (y i))
    {p : PrimeSpectrum A} (hpq : p ≤ q) {z : Fin m → Fin n → K}
    (hz : ∀ e i, z e i ∈ asIdealInProof A p) :
    ∃ d : subringInProof_109 A p,
      (PiTensorProduct.tprod K fun e => wedgeD k n (z e) : PluriForm k K n m) =
        (d : K) • (PiTensorProduct.tprod K fun _ => wedgeD k n y : PluriForm k K n m) := by
  choose d hd using fun e => wedgeDIdentity_3 hD hpq (hz e)
  refine ⟨∏ e, d e, ?_⟩
  simp_rw [hd]
  rw [MultilinearMap.map_smul_univ]
  push_cast
  rfl

end MatrixLinearIndependentCondition

theorem subringSumMem : SubalgebraPrimeSpectrumCondition := by
  intro k K _ _ _ n m A q y _hy hD p hpq ω hω
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  choose d hd using fun a => piTensorProductIdentity_4 hD hpq (hz a)
  refine ⟨∑ a, c a * d a, (subringInProof_109 A p).sum_mem fun a _ =>
    (subringInProof_109 A p).mul_mem (hc a) (d a).2, ?_⟩
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hd a, smul_smul]

end Arithmetic.V.SchemeSetting
