module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Sized
public import P.EffectiveVojtaInequality.HeightBounds.Derivation
public import P.VarietiesOverNumberFields.LogWronskianCovers.UnfoldPoints

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.Field
open MvPolynomial Matrix Arithmetic.V.valuationInProof.ModelIsAdmissibleCondition.Derivation

variable {ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)

private def mvPolynomialInProof_960 (i : ι) : MvPolynomial ι ℚ := map (algebraMap ℤ ℚ) (ρ i)

private def idealMvPolynomial_48 : Ideal (MvPolynomial ι ℚ) :=
  Ideal.span (Set.range fun i : {i // i ∉ T} => mvPolynomialInProof_960 ρ i.1)

private def matrixMvPolynomial_28 : Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι ℚ) :=
  Matrix.of fun i j => pderiv j.1 (mvPolynomialInProof_960 ρ i)

private def mvPolynomialInProof_992 (t : ι) : {i // i ∉ T} → MvPolynomial ι ℚ :=
  -((matrixMvPolynomial_28 T ρ).adjugate *ᵥ fun i => pderiv t (mvPolynomialInProof_960 ρ i.1))

private def derivationMvPolynomial_2 (t : ι) : Derivation ℚ (MvPolynomial ι ℚ) (MvPolynomial ι ℚ) :=
  (matrixMvPolynomial_28 T ρ).det • pderiv t + ∑ j, mvPolynomialInProof_992 T ρ t j • pderiv j.1

private theorem detIdentity_99 (t : ι) (r : MvPolynomial ι ℚ) :
    derivationMvPolynomial_2 T ρ t r = (matrixMvPolynomial_28 T ρ).det * pderiv t r +
      ∑ j, mvPolynomialInProof_992 T ρ t j * pderiv j.1 r := by
  rw [derivationMvPolynomial_2, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
  congr 1
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply]

private theorem mvPolynomialEqZero_76 (t : ι) (i : {i // i ∉ T}) :
    derivationMvPolynomial_2 T ρ t (mvPolynomialInProof_960 ρ i.1) = 0 := by
  set J := matrixMvPolynomial_28 T ρ
  set a : {i // i ∉ T} → MvPolynomial ι ℚ := fun i => pderiv t (mvPolynomialInProof_960 ρ i.1)
  have hJImpl : (J *ᵥ (J.adjugate *ᵥ a)) i = J.det * a i := by
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ j, mvPolynomialInProof_992 T ρ t j * pderiv j.1 (mvPolynomialInProof_960 ρ i.1) =
      -(J *ᵥ (J.adjugate *ᵥ a)) i := by
    simp only [mvPolynomialInProof_992, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_inj, mulVec,
      dotProduct]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [detIdentity_99, hsum, hJImpl]
  ring

private theorem detIdentity_61 (t : ι) {s : ι} (hs : s ∈ T) :
    derivationMvPolynomial_2 T ρ t (X s) = if s = t then (matrixMvPolynomial_28 T ρ).det else 0 := by
  rw [detIdentity_99]
  have : ∀ j : {i // i ∉ T}, pderiv j.1 (X s : MvPolynomial ι ℚ) = 0 := fun j => by
    rw [pderiv_X, Pi.single_apply]
    exact ite_eq_right_iff.2 fun h => absurd (h ▸ hs) j.2
  simp only [this, mul_zero, Finset.sum_const_zero, add_zero, pderiv_X, Pi.single_apply]
  split_ifs <;> simp_all

private theorem submoduleSpanInductionMem_4 (t : ι) :
    ∀ a ∈ idealMvPolynomial_48 T ρ, derivationMvPolynomial_2 T ρ t a ∈ idealMvPolynomial_48 T ρ := by
  intro a ha
  rw [idealMvPolynomial_48] at ha ⊢
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [mvPolynomialEqZero_76]
    exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x hx' hx =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hx')

private theorem aevalNeZero_10 {F : Type} [Field F] [CharZero F] {x : ι → F}
    (hx : AevalPderivCondition T ρ x) :
    aeval x (matrixMvPolynomial_28 T ρ).det ≠ 0 := by
  rw [AlgHom.map_det]
  intro h0
  obtain ⟨v, hv0Impl, hvImpl⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  let v' : ι → F := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hv' : v' = 0 := by
    refine hx.2 v' (fun l hl => by simp [v', hl]) fun i hi => ?_
    have h := congrFun hvImpl ⟨i, hi⟩
    simp only [mulVec, dotProduct, AlgHom.mapMatrix_apply, map_apply, matrixMvPolynomial_28, of_apply,
      mvPolynomialInProof_960, pderiv_map, aeval_map_algebraMap, Pi.zero_apply] at h
    have h1 : ∀ l : {l // l ∈ T}, v' l = 0 := fun l => by simp [v', l.2]
    have h2 : ∀ l : {l // l ∉ T}, v' l = v l := fun l => by simp [v', l.2]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T)
      fun l => v' l * aeval x (pderiv l (ρ i)), ← h]
    simp only [h1, h2, zero_mul, Finset.sum_const_zero, zero_add]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  exact hv0Impl (funext fun j => by simpa [v', j.2] using congrFun hv' j.1)

omit [DecidableEq ι] in
private theorem genEqSpecialises {F K : Type} [Field F] [CharZero F] [Field K]
    [CharZero K] {x : ι → F} (hx : AevalPderivCondition T ρ x) {q : Ideal (MvPolynomial ι ℚ)}
    (hq : q ∈ (idealMvPolynomial_48 T ρ).minimalPrimes)
    (hqPImpl : q ≤ RingHom.ker (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] F)) (f : MvPolynomial ι ℚ →+* K)
    (rEqZero : ∀ r, f r = 0 ↔ r ∈ q) (hValuationIdentity : ArithmeticValuationCondition_13 f) :
    gen (fun l => f (X l)) = ⊤ ∧ Specialises (fun l => f (X l)) x ∧
      (∀ i ∉ T, aeval (fun l => f (X l)) (ρ i) = 0) ∧
      AlgebraicIndependent ℚ fun t : T => f (X t.1) := by
  classical
  set w : ι → K := fun l => f (X l)
  have hw : ∀ r, aeval w r = f r := fun r => (aevalIdentity_175 f r).symm
  have complexInProof_13 : ∀ g : MvPolynomial ι ℤ, aeval w g = f (map (algebraMap ℤ ℚ) g) := fun g => by
    rw [← hw, aeval_map_algebraMap]
  have hdetImpl : f (matrixMvPolynomial_28 T ρ).det ≠ 0 := fun h =>
    aevalNeZero_10 T ρ hx (RingHom.mem_ker.1 (hqPImpl ((rEqZero _).1 h)))
  have hkerImpl : ∀ t r, f r = 0 → f (derivationMvPolynomial_2 T ρ t r) = 0 := fun t r hr =>
    (rEqZero _).2 (pMembership_10 _ (submoduleSpanInductionMem_4 T ρ t) hq
      ((rEqZero r).1 hr))
  let E : T → Derivation ℚ K K := fun t =>
    (f (matrixMvPolynomial_28 T ρ).det)⁻¹ • derivationInProof_35 (derivationMvPolynomial_2 T ρ t) hValuationIdentity (hkerImpl t)
  have hE : ∀ s t : T, E t (w s) = if s = t then 1 else 0 := fun s t => by
    simp only [E, w, Derivation.smul_apply, derivationIdentity_40, detIdentity_61 T ρ t s.2,
      smul_eq_mul, Subtype.ext_iff]
    split_ifs
    · exact inv_mul_cancel₀ hdetImpl
    · simp
  refine ⟨eq_top_iff.2 fun y _ => ?_, fun g hg => ?_, fun i hi => ?_, ?_⟩
  · have hmem : ∀ r, f r ∈ gen w := fun r => by
      refine IntermediateField.algebra_adjoin_le_adjoin ℚ _ ?_
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨r, hw r⟩
    obtain ⟨a, b, -, rfl⟩ := hValuationIdentity y
    exact div_mem (hmem a) (hmem b)
  · rw [complexInProof_13, rEqZero] at hg
    have := RingHom.mem_ker.1 (hqPImpl hg)
    rwa [aeval_map_algebraMap] at this
  · rw [complexInProof_13]
    exact (rEqZero _).2 (hq.1.2 (Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩))
  · have h := Arithmetic.V.PairForm.algebraicIndependent_5 (fun j => w (T.equivFin.symm j))
      (fun j => E (T.equivFin.symm j)) fun i j => by
        simp [hE]
    convert h.comp _ T.equivFin.injective using 1
    ext t
    simp [w]

theorem ringHomKer : CharZeroMvPolynomialCondition_5 := by
  intro ι F _ _ _ T ρ x hx
  classical
  have : (RingHom.ker (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] F)).IsPrime := RingHom.ker_isPrime _
  have hIP : idealMvPolynomial_48 T ρ ≤ RingHom.ker (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] F) :=
    Ideal.span_le.2 fun _ ⟨i, hi⟩ => by
    rw [← hi]
    change aeval x (mvPolynomialInProof_960 ρ i.1) = 0
    rw [mvPolynomialInProof_960, aeval_map_algebraMap]
    exact hx.1 i.1 i.2
  obtain ⟨q, hq, hqPImpl⟩ := Ideal.exists_minimalPrimes_le hIP
  have : q.IsPrime := hq.1.1
  let K := FractionRing (MvPolynomial ι ℚ ⧸ q)
  let f : MvPolynomial ι ℚ →+* K := (algebraMap _ K).comp (Ideal.Quotient.mk q)
  have : CharZero K := charZero_of_injective_ringHom (f.comp (algebraMap ℚ _)).injective
  have rEqZero : ∀ r, f r = 0 ↔ r ∈ q := fun r => by
    rw [RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hValuationIdentity : ArithmeticValuationCondition_13 f := fun y => by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial ι ℚ ⧸ q) y
    have hb' := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) hb
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨a, b, hb', rfl⟩
  exact ⟨K, inferInstance, inferInstance, _, genEqSpecialises T ρ hx hq hqPImpl f rEqZero hValuationIdentity⟩

end Arithmetic.V.EffectiveForm.Field
