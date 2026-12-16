module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CoeffConditionMemSubmodule

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CorollariesLogCotangentCondition_12
open MvPolynomial

private theorem pderivEqZero {σ R : Type} [CommSemiring R] (s : σ) (P : MvPolynomial σ R) :
    (pderiv s P).totalDegree ≤ P.totalDegree - 1 := by
  classical
  refine Finset.sup_le fun e he => ?_
  have hmem : e + Finsupp.single s 1 ∈ P.support := by
    rw [mem_support_iff] at he ⊢
    intro h
    exact he (by rw [coeff_pderiv, h, zero_mul])
  have hle := le_totalDegree hmem
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hle
  omega

private theorem totalDegreeEqZero_7 {σ R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (P : MvPolynomial σ R) (h : ∀ s, pderiv s P = 0) : P.totalDegree = 0 := by
  classical
  rw [totalDegree_eq_zero_iff]
  intro e he s
  by_contra hs
  have hle : Finsupp.single s 1 ≤ e := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hs)
  have hc : (pderiv s P).coeff (e - Finsupp.single s 1) = 0 := by simp [h s]
  rw [coeff_pderiv, tsub_add_cancel_of_le hle] at hc
  have hNeInProof : ((e - Finsupp.single s 1 : σ →₀ ℕ) s + 1 : R) ≠ 0 := Nat.cast_add_one_ne_zero _
  exact (mem_support_iff.mp he) ((mul_eq_zero.mp hc).resolve_right hNeInProof)

private theorem pderivIdentity_7 {σ R : Type} [CommSemiring R] (i j : σ) (Q : MvPolynomial σ R) :
    pderiv i (pderiv j Q) = pderiv j (pderiv i Q) := by
  classical
  ext e
  simp only [coeff_pderiv]
  rw [add_right_comm e (Finsupp.single i 1) (Finsupp.single j 1), mul_assoc, mul_assoc]
  congr 1
  by_cases h : i = j
  · subst h; rfl
  · simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg h, if_neg (Ne.symm h), add_zero]
    ring

private theorem pderivEqZero_3 {σ τ R : Type} [CommSemiring R] (f : τ → σ) {j : σ}
    (hj : ∀ i, f i ≠ j) (P : MvPolynomial τ R) : pderiv j (rename f P) = 0 := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => rw [rename_C, pderiv_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp => simp [map_mul, rename_X, pderiv_mul, hp, pderiv_X, Pi.single_apply, hj i, (hj i).symm]

variable {E K : Type} [Field E] [CharZero E] [Field K] [Algebra E K] {n : Type} [Fintype n]

variable (E) in
private def MvPolynomialEvalCondition_29 (w : n → K) (B : Finset n) : Prop :=
  ∀ Q : MvPolynomial n E, (∀ j ∉ B, pderiv j Q = 0) → aeval w Q = 0 → Q = 0

private theorem totalDegreeEqZeroIffEqCNotMemEmpty (w : n → K) : MvPolynomialEvalCondition_29 E w ∅ := by
  intro Q hQ h0
  have hC := totalDegree_eq_zero_iff_eq_C.mp
    (totalDegreeEqZero_7 Q fun j => hQ j (Finset.notMem_empty j))
  rw [hC] at h0 ⊢
  rw [aeval_C] at h0
  rw [(algebraMap E K).injective (h0.trans (map_zero _).symm), C_0]

private theorem algebraicIndependentGt_13 {w : n → K} {B : Finset n}
    (h : MvPolynomialEvalCondition_29 E w B) : AlgebraicIndependent E (fun b : B => w b) := by
  rw [AlgebraicIndependent, injective_iff_map_eq_zero]
  intro P hP
  have h1 : rename (Subtype.val : B → n) P = 0 :=
    h _ (fun j hj => pderivEqZero_3 _ (fun (i : B) (hi : (i : n) = j) => hj (hi ▸ i.2)) P) (by rw [aeval_rename]; exact hP)
  exact rename_injective _ Subtype.val_injective (h1.trans (map_zero _).symm)

private theorem monicEqZero [DecidableEq n] {w : n → K} {B : Finset n} (hB : MvPolynomialEvalCondition_29 E w B)
    (hmax : ∀ m ∉ B, ¬ MvPolynomialEvalCondition_29 E w (insert m B)) (m : n) :
    ∃ (h Q : MvPolynomial n E) (g : n → MvPolynomial n E), aeval w h ≠ 0 ∧ aeval w Q = 0 ∧
      ∀ (F : Type) [Field F] [Algebra E F] (D : Derivation E F F) (x : n → F), aeval x Q = 0 →
        aeval x h * D (x m) = ∑ b ∈ B, aeval x (g b) * D (x b) := by
  classical
  by_cases hm : m ∈ B
  · refine ⟨1, 0, fun b => if b = m then 1 else 0, by simp, by simp, fun F _ _ D x _ => ?_⟩
    rw [Finset.sum_eq_single_of_mem m hm (fun b _ hb => by simp [hb])]
    simp
  have hex : ∃ d, ∃ Q : MvPolynomial n E,
      ((∀ j ∉ B, j ≠ m → pderiv j Q = 0) ∧ aeval w Q = 0 ∧ Q ≠ 0) ∧ Q.totalDegree = d := by
    have := hmax m hm
    simp only [MvPolynomialEvalCondition_29, not_forall] at this
    obtain ⟨Q, hQ, h0, hNeInProof⟩ := this
    exact ⟨_, Q, ⟨fun j hj hjm => hQ j (by simp [hj, hjm]), h0, hNeInProof⟩, rfl⟩
  obtain ⟨Q, ⟨hQ, h0, hNeInProof⟩, hd⟩ := Nat.find_spec hex
  have hderImpl : aeval w (pderiv m Q) ≠ 0 := by
    intro hz
    by_cases hp : pderiv m Q = 0
    · exact hNeInProof (hB Q (fun j hj => if hjm : j = m then hjm ▸ hp else hQ j hj hjm) h0)
    · have hpos : 0 < Q.totalDegree := by
        refine Nat.pos_of_ne_zero fun h => hp ?_
        rw [totalDegree_eq_zero_iff_eq_C.mp h, pderiv_C]
      have hlt : (pderiv m Q).totalDegree < Nat.find hex := by
        have := pderivEqZero m Q
        omega
      exact Nat.find_min hex hlt
        ⟨_, ⟨fun j hj hjm => by rw [pderivIdentity_7, hQ j hj hjm, map_zero], hz, hp⟩, rfl⟩
  refine ⟨pderiv m Q, Q, fun b => -pderiv b Q, hderImpl, h0, fun F _ _ D x hx => ?_⟩
  have hc := FiniteOfAlgebraicIndependentOreTheory.mvPolynomialIdentity_18 D x Q
  rw [hx, map_zero, ← Finset.sum_subset (Finset.subset_univ (insert m B)) ?_, Finset.sum_insert hm] at hc
  · simp only [smul_eq_mul] at hc
    simp only [map_neg, neg_mul, Finset.sum_neg_distrib]
    linear_combination -hc
  · intro j _ hj
    simp only [Finset.mem_insert, not_or] at hj
    rw [hQ j hj.2 hj.1, map_zero, zero_smul]

theorem derivationEqZero_4 {E K : Type} [Field E] [CharZero E] [Field K] [Algebra E K] {n : Type} [Fintype n]
    (w : n → K) :
    ∃ h : n → MvPolynomial n E, (∀ m, aeval w (h m) ≠ 0) ∧
      ∀ (S : Subalgebra E K) (hw : ∀ m, w m ∈ S), (∀ m, (aeval w (h m))⁻¹ ∈ S) →
      ∀ a : n → S, (∀ D : Derivation E K K, ∑ m, (a m : K) * D (w m) = 0) →
      ∀ (L : Type) [Field L] [Algebra E L] (ψ : S →ₐ[E] L) (D : Derivation E L L),
        ∑ m, ψ (a m) * D (ψ ⟨w m, hw m⟩) = 0 := by
  classical
  obtain ⟨B, hBmem, hBmax⟩ := Finset.exists_max_image (Finset.univ.filter (MvPolynomialEvalCondition_29 E w)) Finset.card
    ⟨∅, by simp [totalDegreeEqZeroIffEqCNotMemEmpty]⟩
  have hB : MvPolynomialEvalCondition_29 E w B := (Finset.mem_filter.mp hBmem).2
  have hmax : ∀ m ∉ B, ¬ MvPolynomialEvalCondition_29 E w (insert m B) := fun m hm hi => by
    have := hBmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    rw [Finset.card_insert_of_notMem hm] at this
    omega
  choose h Q g hh hQ hrel using monicEqZero hB hmax
  refine ⟨h, hh, fun S hw hinv a ha L _ _ ψ D => ?_⟩
  obtain ⟨w', hw'⟩ : ∃ w' : n → S, ∀ m, (w' m : K) = w m := ⟨fun m => ⟨w m, hw m⟩, fun _ => rfl⟩
  have hcoe : ∀ p : MvPolynomial n E, ((aeval w' p : S) : K) = aeval w p := fun p => by
    rw [show ((aeval w' p : S) : K) = S.val (aeval w' p) from rfl, comp_aeval_apply]
    simp only [Subalgebra.coe_val, hw']
  obtain ⟨u, hu⟩ : ∃ u : n → S, ∀ m, u m * aeval w' (h m) = 1 :=
    ⟨fun m => ⟨(aeval w (h m))⁻¹, hinv m⟩, fun m => Subtype.ext <| by
      rw [MulMemClass.coe_mul, hcoe, OneMemClass.coe_one]
      exact inv_mul_cancel₀ (hh m)⟩
  obtain ⟨c, hc⟩ : ∃ c : n → S, c = fun b => ∑ m, a m * u m * aeval w' (g m b) := ⟨_, rfl⟩
  have gen : ∀ (F : Type) [Field F] [Algebra E F] (φ : S →ₐ[E] F) (D : Derivation E F F),
      ∑ m, φ (a m) * D (φ (w' m)) = ∑ b ∈ B, φ (c b) * D (φ (w' b)) := by
    intro F _ _ φ D
    have hx : ∀ m, aeval (fun i => φ (w' i)) (Q m) = 0 := fun m => by
      rw [← comp_aeval_apply, show aeval w' (Q m) = 0 from Subtype.ext ((hcoe _).trans (hQ m)), map_zero]
    have hD : ∀ m, D (φ (w' m)) = φ (u m) * ∑ b ∈ B, φ (aeval w' (g m b)) * D (φ (w' b)) := fun m => by
      have := hrel m F D (fun i => φ (w' i)) (hx m)
      simp only [← comp_aeval_apply] at this
      rw [← this, ← mul_assoc, ← map_mul, hu, map_one, one_mul]
    rw [Finset.sum_congr rfl fun m _ => by rw [hD m]]
    simp only [hc, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => by ring
  have hzeroImpl : ∀ b ∈ B, c b = 0 := by
    intro b0Impl hb0Impl
    obtain ⟨D, hD⟩ := FiniteOfAlgebraicIndependentOreTheory.existsDerivation_2 (C := K) (K := K)
      (algebraicIndependentGt_13 hB) (fun b : B => if (b : n) = b0Impl then (1 : K) else 0)
    have := gen K S.val D
    simp only [Subalgebra.coe_val, hw'] at this
    rw [ha D, Finset.sum_eq_single_of_mem b0Impl hb0Impl (fun b hb hNeInProof => by
      rw [show D (w b) = 0 from (hD ⟨b, hb⟩).trans (if_neg hNeInProof), mul_zero])] at this
    rw [show D (w b0Impl) = 1 from (hD ⟨b0Impl, hb0Impl⟩).trans (if_pos rfl), mul_one] at this
    simpa using this.symm
  have hfin := gen L ψ D
  rw [Finset.sum_eq_zero (s := B) (fun b hb => by rw [hzeroImpl b hb, map_zero, zero_mul])] at hfin
  have hw'' : ∀ m, (⟨w m, hw m⟩ : S) = w' m := fun m => Subtype.ext (hw' m).symm
  simp only [hw'']
  exact hfin

end Corollaries.LogCotangent.CorollariesLogCotangentCondition_12
