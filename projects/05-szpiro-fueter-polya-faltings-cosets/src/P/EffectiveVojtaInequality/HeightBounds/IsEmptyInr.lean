import P.EffectiveVojtaInequality.HeightBounds.ExplicitInequalities
import P.EffectiveVojtaInequality.HeightBounds.RhsLead

noncomputable section
namespace Arithmetic.TangentFormHeights
open IsWeightedHomogeneousLogHeightTheory NumberField Height MvPolynomial Module V V.valuationInProof V.valuationInProof.LogHeightEqZeroOfSubsingletonNotIsTheory

namespace SystemLeadCondition_9

theorem logNonneg (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem valueNonneg_188 {F ι B : Type} [Field F] [NumberField F] (β : ι → B) (Λ : Set ι) (x : ι → F) :
    0 ≤ finitePlaceLog β Λ x := by
  unfold finitePlaceLog
  refine finsum_nonneg fun w => ?_
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem mulIdentity_1237 {F ι B : Type} [Field F] [NumberField F] (β : ι → B) (Λ : Set ι) (x : ι → F) {c : B → F}
    (hc : ∀ b, c b ≠ 0) : finitePlaceLog β Λ (fun l => c (β l) * x l) = finitePlaceLog β Λ x := by
  have key : ∀ (w : FinitePlace F) (l l' : ι), β l' = β l →
      (w (c (β l) * x l) < w (c (β l') * x l') ↔ w (x l) < w (x l')) := by
    intro w l l' h
    rw [h, map_mul, map_mul]
    exact mul_lt_mul_iff_of_pos_left (FinitePlace.pos_iff.mpr (hc _))
  classical
  unfold finitePlaceLog
  refine finsum_congr fun w => if_congr ?_ rfl rfl
  exact exists_congr fun l => and_congr_right fun _ => exists_congr fun l' => and_congr_right fun h => key w l l' h

theorem logHeightIdentity_35 (S : System) {F : Type} [Field F] [NumberField F] {c : S.B → F} (hc : ∀ b, c b ≠ 0)
    (x : S.σ ⊕ S.ν → F) (b : S.B) : logHeightInProof S.β (fun l => c (S.β l) * x l) b = logHeightInProof S.β x b := by
  simp only [logHeightInProof]
  rw [show (fun l : {l // S.β l = b} => c (S.β l.1) * x l.1) = c b • fun l : {l // S.β l = b} => x l.1 from
    funext fun l => by simp [l.2]]
  exact logHeight_smul_eq_logHeight _ (hc b)

theorem matrixIdentity_916 (S : System) (Λ : Set (S.σ ⊕ S.ν)) {F : Type} [Field F] {c : S.B → F} (hc : ∀ b, c b ≠ 0)
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) {I J : S.σ → S.σ ⊕ S.ν}
    (hI : S.β ∘ I = S.β ∘ Sum.inl) (hJImpl : S.β ∘ J = S.β ∘ Sum.inl) :
    matrixInProof_80 Λ (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) I J =
      matrixInProof_80 Λ x v I J := by
  have hdetImpl : (Matrix.of fun s t => c (S.β (I t)) / c (S.β (.inl s)) * v s (I t)).det =
      (Matrix.of fun s t => v s (I t)).det := by
    have hM : (Matrix.of fun s t => c (S.β (I t)) / c (S.β (.inl s)) * v s (I t)) =
        Matrix.diagonal (fun s => (c (S.β (.inl s)))⁻¹) * (Matrix.of fun s t => v s (I t)) *
          Matrix.diagonal (fun t => c (S.β (.inl t))) := by
      ext s t
      have hCardBound_14 : S.β (I t) = S.β (.inl t) := congrFun hI t
      simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hCardBound_14]
      ring
    rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, mul_comm, ← mul_assoc,
      ← Finset.prod_mul_distrib]
    simp [hc]
  simp only [matrixInProof_80]
  rw [hdetImpl]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  split_ifs
  · have hCardBound_14 : S.β (I t) = S.β (.inl t) := congrFun hI t
    have hJt : S.β (J t) = S.β (.inl t) := congrFun hJImpl t
    rw [hCardBound_14, hJt, mul_div_mul_left _ _ (hc _)]
  · rfl

theorem inlIdentity_82 (S : System) (Λ : Set (S.σ ⊕ S.ν)) {F : Type} [Field F] [NumberField F] {c : S.B → F}
    (hc : ∀ b, c b ≠ 0) (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) :
    logHeightSubmatrix S Λ (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) =
      logHeightSubmatrix S Λ x v := by
  unfold logHeightSubmatrix
  congr 1
  funext p
  exact matrixIdentity_916 S Λ hc x v p.2.1 p.2.2

theorem orderReductionHypothesesGtInl (S : System) {F : Type} [Field F] {c : S.B → F} (hc : ∀ b, c b ≠ 0) {x : S.σ ⊕ S.ν → F}
    {v : S.σ → S.σ ⊕ S.ν → F} (hx : S.OrderReductionHypotheses x v) :
    S.OrderReductionHypotheses (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) := by
  choose k hk using S.homogeneous
  have hderImpl : ∀ i l, aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
      (c (S.β l))⁻¹ * (rhsInProof c (k i) * aeval x (pderiv l (S.ρ i))) := fun i l =>
    (eq_inv_mul_iff_mul_eq₀ (hc _)).mpr (aevalIdentity_80 (hk i) c x l)
  obtain ⟨h1, h2, h3, h4⟩ := hx
  refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
  · rw [aevalIdentity_63 (hk i), h1, mul_zero]
  · have hM : (Matrix.of fun i j => aeval (fun l => c (S.β l) * x l) (pderiv (.inr j) (S.ρ i))) =
        Matrix.diagonal (fun i => rhsInProof c (k i)) * (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))) *
          Matrix.diagonal (fun j => (c (S.β (.inr j)))⁻¹) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hderImpl]
      ring
    rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => valueNeZero_66 hc _) h2)
      (Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hc _))
  · beta_reduce
    rw [h3]
    split_ifs with h
    · subst h
      simp [hc]
    · simp
  · beta_reduce
    have htermImpl : ∀ l, c (S.β l) / c (S.β (.inl s)) * v s l * aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
        ((c (S.β (.inl s)))⁻¹ * rhsInProof c (k i)) * (v s l * aeval x (pderiv l (S.ρ i))) := fun l => by
      rw [hderImpl]
      have := hc (S.β l)
      field_simp
    rw [Finset.sum_congr rfl fun l _ => htermImpl l, ← Finset.mul_sum, h4, mul_zero]

theorem exceptionalInProof_21 (S : System) {F : Type} [Field F] {c : S.B → F} (hc : ∀ b, c b ≠ 0) {e e' : ℕ}
    (he : e ≤ e') {x : S.σ ⊕ S.ν → F} (h : S.ExceptionalImpl e (fun l => c (S.β l) * x l)) : S.ExceptionalImpl e' x := by
  obtain ⟨H, hH0, hHs, cardFinset⟩ := h
  refine ⟨H, hH0, aLePow_2 he hHs, ?_⟩
  obtain ⟨traceEqMul, hkH⟩ := hHs.1
  have hs := aevalIdentity_63 (β := S.β ∘ Sum.inl) hkH c (x ∘ Sum.inl)
  have hs' : aeval ((fun l => c (S.β l) * x l) ∘ Sum.inl) H = rhsInProof c traceEqMul * aeval (x ∘ Sum.inl) H := hs
  rw [cardFinset] at hs'
  exact (mul_eq_zero.mp hs'.symm).resolve_left (valueNeZero_66 hc _)

end SystemLeadCondition_9

open SystemLeadCondition_9

theorem isEmptyInr_2 : SystemLeadCondition_9 := by
  intro S Λ 𝒟 a b ε hε hN
  by_cases hσ : IsEmpty S.σ
  ·
    refine ⟨0, fun _ => 0, fun F _ _ x v _ _ _ _ => Or.inr ?_⟩
    have : Subsingleton {p : (S.σ → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) //
        S.β ∘ p.1 = S.β ∘ .inl ∧ S.β ∘ p.2 = S.β ∘ .inl} :=
      ⟨fun p q => Subtype.ext (Prod.ext (funext fun s => (hσ.false s).elim) (funext fun s => (hσ.false s).elim))⟩
    rw [logHeightSubmatrix, logHeight_eq_zero_of_subsingleton]
    have h1 := valueNonneg_188 S.β Λ x
    have h2 : 0 ≤ (a : ℝ) * Real.log |(discr F : ℝ)| := mul_nonneg (Nat.cast_nonneg _) (logNonneg F)
    have h3 : 0 ≤ ε * ∑ k, logHeightInProof S.β x k := mul_nonneg hε.le (Finset.sum_nonneg fun k _ => logHeight_nonneg _)
    have h4 : 0 ≤ ∑ s, logHeightInProof S.β x (S.β (.inl s)) := Finset.sum_nonneg fun s _ => logHeight_nonneg _
    simp only [zero_mul, add_zero]
    linarith
  obtain ⟨s₀⟩ := not_isEmpty_iff.mp hσ
  have key : ∀ k, ∃ s, (∃ t, S.β (.inl t) = k) → S.β (.inl s) = k := fun k => by
    by_cases h : ∃ t, S.β (.inl t) = k
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨s₀, fun h' => absurd h' h⟩
  choose lead hlead using key
  have hL : S.InlLeadCondition_2 lead := fun s => hlead _ ⟨s, rfl⟩
  obtain ⟨e, C, hB⟩ := hN lead hL
  refine ⟨max e 1, C, fun F _ _ x v hd hΛ hx _ => ?_⟩
  by_cases hz : ∃ s, x (.inl s) = 0
  · obtain ⟨s, hs⟩ := hz
    exact Or.inl ⟨X s, X_ne_zero s, mvPolynomialInProof_78 _ (le_max_right e 1) s, by simp [hs]⟩
  push Not at hz
  set c : S.B → F := fun k => (x (.inl (lead k)))⁻¹ with submoduleInProof_696
  have hc : ∀ k, c k ≠ 0 := fun k => inv_ne_zero (hz _)
  have valuationCondition_92 : S.InlLeadCondition lead (fun l => c (S.β l) * x l) := by
    refine ⟨fun s => mul_ne_zero (hc _) (hz s), fun s => ?_⟩
    simp only [hL s, submoduleInProof_696]
    exact inv_mul_cancel₀ (hz _)
  have hValueNonneg_27 : ∀ l ∈ Λ, c (S.β l) * x l ≠ 0 := fun l hl => mul_ne_zero (hc _) (hΛ l hl)
  rcases hB F _ _ hd hValueNonneg_27 (orderReductionHypothesesGtInl S hc hx) valuationCondition_92 with hE | hle
  · exact Or.inl (exceptionalInProof_21 S hc (le_max_left e 1) hE)
  · right
    simp only [inlIdentity_82 S Λ hc x v, logHeightIdentity_35 S hc x, mulIdentity_1237 S.β Λ x hc] at hle
    exact hle

end Arithmetic.TangentFormHeights
