module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.CorollariesLogCotangentCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GCondition_6
open MvPolynomial Arithmetic.V.EffectiveForm GeneratedCotangent

variable {r : ℕ}

private def inlInr_46 : Option (Fin (r + 1)) → ℕ := fun v => v.elim 0 fun _ => 1

private theorem finsuppLeDegree (d : Option (Fin (r + 1)) →₀ ℕ) :
    Finsupp.weight inlInr_46 d ≤ d.degree := by
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.weight_apply]
  unfold Finsupp.sum
  refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ ?_
  rcases i with _ | i <;> simp [inlInr_46]

private def finsuppSingle_46 (o : Fin (r + 1)) (N : ℕ) (d : Option (Fin (r + 1)) →₀ ℕ) : Option (Fin (r + 1)) →₀ ℕ :=
  d + Finsupp.single (some o) (N - Finsupp.weight inlInr_46 d)

private theorem finsuppEqN_2 (o : Fin (r + 1)) {N : ℕ} {d : Option (Fin (r + 1)) →₀ ℕ}
    (hd : Finsupp.weight inlInr_46 d ≤ N) : Finsupp.weight inlInr_46 (finsuppSingle_46 o N d) = N := by
  rw [finsuppSingle_46, map_add, Finsupp.weight_apply (f := Finsupp.single _ _), Finsupp.sum_single_index (by simp)]
  simp only [inlInr_46, Option.elim, smul_eq_mul, mul_one]
  omega

private def mvPolynomialInProof_49 (o : Fin (r + 1)) (h : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    MvPolynomial (Option (Fin (r + 1))) ℤ :=
  ∑ d ∈ h.support, monomial (finsuppSingle_46 o h.totalDegree d) (h.coeff d)

private theorem finsuppSingleEqE_3 (o : Fin (r + 1)) (h : MvPolynomial (Option (Fin (r + 1))) ℤ)
    {e : Option (Fin (r + 1)) →₀ ℕ} (he : e ∈ (mvPolynomialInProof_49 o h).support) :
    ∃ d ∈ h.support, finsuppSingle_46 o h.totalDegree d = e := by
  classical
  obtain ⟨d, hd, h2⟩ := Finset.mem_biUnion.1 (support_sum he)
  exact ⟨d, hd, (Finset.mem_singleton.1 (support_monomial_subset h2)).symm⟩

private theorem mvPolynomialLeTotalDegree_23 (o : Fin (r + 1)) (h : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    (mvPolynomialInProof_49 o h).totalDegree ≤ 2 * h.totalDegree := by
  refine (totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun d hd => (totalDegree_monomial_le _ _).trans ?_)
  change Finsupp.degree (finsuppSingle_46 o h.totalDegree d) ≤ _
  have h1 : Finsupp.degree d ≤ h.totalDegree := le_totalDegree hd
  have h2 := finsuppLeDegree d
  rw [finsuppSingle_46, map_add, Finsupp.degree_single]
  omega

private theorem mvPolynomialLeSupport_8 (o : Fin (r + 1)) (h : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    ∑ e ∈ (mvPolynomialInProof_49 o h).support, ((mvPolynomialInProof_49 o h).coeff e).natAbs ≤
      ∑ d ∈ h.support, (h.coeff d).natAbs := by
  classical
  calc _ ≤ ∑ e ∈ (mvPolynomialInProof_49 o h).support, ∑ d ∈ h.support,
        (if finsuppSingle_46 o h.totalDegree d = e then (h.coeff d).natAbs else 0) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [mvPolynomialInProof_49, coeff_sum]
        refine (Int.natAbs_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun d _ => ?_))
        rw [coeff_monomial]
        split_ifs <;> simp
    _ = ∑ d ∈ h.support, ∑ e ∈ (mvPolynomialInProof_49 o h).support,
        (if finsuppSingle_46 o h.totalDegree d = e then (h.coeff d).natAbs else 0) := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun d _ => by
        simp only [Finset.sum_ite_eq]
        split_ifs <;> simp

private theorem aevalIsHomogeneous_4 {σ τ k : Type} [CommRing k] (w : σ → ℕ) (f : σ → MvPolynomial τ k)
    (hf : ∀ v, (f v).IsHomogeneous (w v)) {N : ℕ} (P : MvPolynomial σ ℤ)
    (hP : ∀ d ∈ P.support, Finsupp.weight w d = N) : (aeval f P).IsHomogeneous N := by
  classical
  rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [aeval_monomial, MvPolynomial.algebraMap_apply, ← hP d hd, Finsupp.weight_apply]
  have hdegImpl : (d.sum fun i c => c • w i) = 0 + ∑ v ∈ d.support, w v * d v := by
    simp [Finsupp.sum, mul_comm]
  rw [hdegImpl]
  exact (isHomogeneous_C τ (algebraMap ℤ k (P.coeff d))).mul
    (IsHomogeneous.prod d.support (fun v => f v ^ d v) (fun v => w v * d v) fun v _ => (hf v).pow (d v))

private theorem aevalIdentity_762 (o : Fin (r + 1)) {R : Type} [CommRing R] (t : R) (x : Fin (r + 1) → R)
    (hx : x o = 1) (N : ℕ) (d : Option (Fin (r + 1)) →₀ ℕ) (c : ℤ) :
    aeval (fun v : Option (Fin (r + 1)) => v.elim t x) (monomial (finsuppSingle_46 o N d) c) =
      aeval (fun v : Option (Fin (r + 1)) => v.elim t x) (monomial d c) := by
  rw [aeval_monomial, aeval_monomial, finsuppSingle_46, Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _), Finsupp.prod_single_index
    (h := fun (v : Option (Fin (r + 1))) (k : ℕ) => v.elim t x ^ k) (pow_zero _)]
  simp [hx]

theorem aevalIdentity_230 {r : ℕ} (o : Fin (r + 1)) {n : ℕ} (h : MvPolynomial (Option (Fin (r + 1))) ℤ)
    (hh : Bounded n h) :
    ∃ (H : MvPolynomial (Option (Fin (r + 1))) ℤ) (m : ℕ), Bounded (2 * n) H ∧
      (∀ (k : Type) [CommRing k] (θ : k), (specialise θ H).IsHomogeneous m) ∧
      ∀ (R : Type) [CommRing R] (t : R) (x : Fin (r + 1) → R), x o = 1 →
        aeval (fun v : Option (Fin (r + 1)) => v.elim t x) H = aeval (fun v : Option (Fin (r + 1)) => v.elim t x) h := by
  classical
  refine ⟨mvPolynomialInProof_49 o h, h.totalDegree, ⟨?_, ?_⟩, fun k _ θ => ?_, fun R _ t x hx => ?_⟩
  · exact (mvPolynomialLeTotalDegree_23 o h).trans (by have := hh.1; omega)
  · exact (mvPolynomialLeSupport_8 o h).trans
      (hh.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  · rw [GeneratedCotangent.specialise]
    refine aevalIsHomogeneous_4 inlInr_46 _ (fun v => ?_) _ fun e he => ?_
    · rcases v with _ | l
      exacts [isHomogeneous_C _ θ, isHomogeneous_X _ l]
    · obtain ⟨d, hd, rfl⟩ := finsuppSingleEqE_3 o h he
      exact finsuppEqN_2 o ((finsuppLeDegree d).trans (le_totalDegree hd))
  · rw [mvPolynomialInProof_49, map_sum]
    conv_rhs => rw [h.as_sum, map_sum]
    exact Finset.sum_congr rfl fun d _ => aevalIdentity_762 o t x hx _ d _

end Corollaries.LogCotangent.GCondition_6
