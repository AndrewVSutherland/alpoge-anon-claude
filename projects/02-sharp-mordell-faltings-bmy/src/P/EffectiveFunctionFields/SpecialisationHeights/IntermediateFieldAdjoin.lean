import P.EffectiveFunctionFields.SpecialisationHeights.ValuationConditionCondition
import P.EffectiveFunctionFields.SpecialisationHeights.Height

noncomputable section

namespace Arithmetic.MilnorWood.Cone
open Polynomial NumberField

section Values
variable {E : Type} [Field E] [NumberField E] (v : FinitePlace E)

private def subringInProof_368 (K : Subfield E) : Subring E where
  carrier := {a | a ∈ K ∧ v a ≤ 1}
  mul_mem' ha hb := ⟨K.mul_mem ha.1 hb.1, by
    rw [map_mul]; exact (mul_le_mul ha.2 hb.2 (apply_nonneg v _) zero_le_one).trans (by simp)⟩
  one_mem' := ⟨K.one_mem, by simp⟩
  add_mem' ha hb := ⟨K.add_mem ha.1 hb.1, (FinitePlace.add_le v _ _).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨K.zero_mem, by simp⟩
  neg_mem' ha := ⟨K.neg_mem ha.1, by rw [map_neg_eq_map]; exact ha.2⟩

private lemma powIdentity_834 (ϖ : E) (hValueNeZero_16 : ϖ ≠ 0) (hMatrixBound : ∀ x, v x < 1 → v x ≤ v ϖ) :
    ∀ (N : ℕ) (x : E), v ϖ ^ N < v x → v x < 1 → ∃ n : ℕ, v x = v ϖ ^ (n + 1) := by
  have hpos : 0 < v ϖ := FinitePlace.pos_iff.mpr hValueNeZero_16
  intro N
  induction N with
  | zero => intro x h1 h2; rw [pow_zero] at h1; linarith
  | succ N ih =>
    intro x hN hx
    rcases (hMatrixBound x hx).lt_or_eq with hlt | heq
    · have h1 : v (x / ϖ) < 1 := by rw [map_div₀, div_lt_one hpos]; exact hlt
      have h2 : v ϖ ^ N < v (x / ϖ) := by rw [map_div₀, lt_div_iff₀ hpos, ← pow_succ]; exact hN
      obtain ⟨n, hn⟩ := ih _ h2 h1
      refine ⟨n + 1, ?_⟩
      rw [map_div₀, div_eq_iff hpos.ne'] at hn
      rw [hn, ← pow_succ]
    · exact ⟨0, by rw [zero_add, pow_one]; exact heq⟩

private lemma asIdealEqIdeal (ϖ : E) (hValueNeZero_16 : ϖ ≠ 0) (hϖ : v ϖ < 1) (hMatrixBound : ∀ x, v x < 1 → v x ≤ v ϖ)
    (K : Subfield E) : ∃ π ∈ subringInProof_368 v K, v π < 1 ∧
      ∀ a ∈ subringInProof_368 v K, v a < 1 → ∃ b ∈ subringInProof_368 v K, a = π * b := by
  classical
  have hpos : ∀ x : E, x ≠ 0 → 0 < v x := fun x hx => FinitePlace.pos_iff.mpr hx
  by_cases htrivImpl : ∀ a ∈ K, a ≠ 0 → v a = 1
  · refine ⟨0, ⟨K.zero_mem, by simp⟩, by simp, fun a ha hva => ⟨0, ⟨K.zero_mem, by simp⟩, ?_⟩⟩
    by_contra hNeInProof
    have ha0 : a ≠ 0 := by intro h; apply hNeInProof; simp [h]
    exact absurd (htrivImpl a ha.1 ha0) hva.ne
  push Not at htrivImpl
  obtain ⟨a0, hMemImageOfMemIdentity, ha0, hAlgebraMapEqFinitePlace⟩ := htrivImpl
  have key : ∀ x : E, x ≠ 0 → v x < 1 → ∃ n : ℕ, v x = v ϖ ^ (n + 1) := by
    intro x hx hx1
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (hpos x hx) hϖ
    exact powIdentity_834 v ϖ hValueNeZero_16 hMatrixBound N x hN hx1
  have hex : ∃ n : ℕ, ∃ a ∈ K, a ≠ 0 ∧ v a = v ϖ ^ (n + 1) := by
    rcases lt_or_gt_of_ne hAlgebraMapEqFinitePlace with hlt | hgt
    · obtain ⟨n, hn⟩ := key a0 ha0 hlt
      exact ⟨n, a0, hMemImageOfMemIdentity, ha0, hn⟩
    · have hi : v a0⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
      obtain ⟨n, hn⟩ := key a0⁻¹ (inv_ne_zero ha0) hi
      exact ⟨n, a0⁻¹, K.inv_mem hMemImageOfMemIdentity, inv_ne_zero ha0, hn⟩
  obtain ⟨π, hK0Membership, hValueNeZero, hValuationLtOne⟩ := Nat.find_spec hex
  have hNNRealIdentity_2 := hpos ϖ hValueNeZero_16
  have primrecSuccPolynomial : v π < 1 := by rw [hValuationLtOne]; exact pow_lt_one₀ hNNRealIdentity_2.le hϖ (Nat.succ_ne_zero _)
  refine ⟨π, ⟨hK0Membership, primrecSuccPolynomial.le⟩, primrecSuccPolynomial, fun a ha hva => ?_⟩
  by_cases ha0 : a = 0
  · exact ⟨0, ⟨K.zero_mem, by simp⟩, by simp [ha0]⟩
  obtain ⟨m, hm⟩ := key a ha0 hva
  have hnm : Nat.find hex ≤ m := Nat.find_min' hex ⟨a, ha.1, ha0, hm⟩
  have hle : v a ≤ v π := by
    rw [hm, hValuationLtOne]; exact pow_le_pow_of_le_one hNNRealIdentity_2.le hϖ.le (by omega)
  refine ⟨a / π, ⟨K.div_mem ha.1 hK0Membership, ?_⟩, ?_⟩
  · rw [map_div₀, div_le_one (hpos π hValueNeZero)]; exact hle
  · field_simp

private lemma sumLtR_3 {ι : Type} (s : Finset ι) (t : ι → E) {r : ℝ} (hr : 0 < r)
    (h : ∀ i ∈ s, v (t i) < r) : v (∑ i ∈ s, t i) < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (FinitePlace.add_le v _ _).trans_lt (max_lt (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma oneBound_191 (θ : E) (P : E[X]) (hP : P.Monic) (hc : ∀ i, v (P.coeff i) ≤ 1)
    (h0 : P.eval θ = 0) : v θ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have logHeightLeFinrank : θ ^ P.natDegree = -∑ i ∈ Finset.range P.natDegree, P.coeff i * θ ^ i := by
    have h := h0
    rw [hP.as_sum] at h
    simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] at h
    linear_combination h
  have hbound : v (∑ i ∈ Finset.range P.natDegree, P.coeff i * θ ^ i) < v θ ^ P.natDegree := by
    refine sumLtR_3 v _ _ (pow_pos (zero_lt_one.trans hgt) _) fun i hi => ?_
    rw [map_mul, map_pow]
    calc v (P.coeff i) * v θ ^ i ≤ 1 * v θ ^ i :=
          mul_le_mul_of_nonneg_right (hc i) (pow_nonneg (apply_nonneg v _) _)
      _ < v θ ^ P.natDegree := by
          rw [one_mul]; exact pow_lt_pow_right₀ hgt (Finset.mem_range.mp hi)
  have h := congrArg v logHeightLeFinrank
  rw [map_neg_eq_map, map_pow] at h
  linarith

private lemma submoduleLeOne (n : ℕ) : v (n : E) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (FinitePlace.add_le v _ _).trans (max_le ih (by simp))

private lemma sumLtOne (s : Finset ℕ) (t : ℕ → E) (h : ∀ i ∈ s, v (t i) < 1) : v (∑ i ∈ s, t i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact lt_of_le_of_lt (FinitePlace.add_le v _ _)
      (max_lt (h j (Finset.mem_insert_self j s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma sumLeOne (s : Finset ℕ) (t : ℕ → E) (h : ∀ i ∈ s, v (t i) ≤ 1) : v (∑ i ∈ s, t i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (FinitePlace.add_le v _ _).trans
      (max_le (h j (Finset.mem_insert_self j s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma evalIdentity_458 (π : E) (K : Subfield E) (hπ : π ∈ subringInProof_368 v K) (primrecSuccPolynomial : v π < 1)
    (hdivImpl : ∀ a ∈ subringInProof_368 v K, v a < 1 → ∃ b ∈ subringInProof_368 v K, a = π * b) (θ : E) (hθ : v θ ≤ 1)
    (P : (subringInProof_368 v K)[X]) (hP : P.Monic) (h0 : P.eval₂ (subringInProof_368 v K).subtype θ = 0)
    (h1 : v ((derivative P).eval₂ (subringInProof_368 v K).subtype θ) = 1) (f : (subringInProof_368 v K)[X])
    (hf : f.eval₂ (subringInProof_368 v K).subtype θ ≠ 0) : ∃ a ∈ K, v (f.eval₂ (subringInProof_368 v K).subtype θ) = v a := by
  classical
  have hmem : ∀ a : (subringInProof_368 v K), (a : E) ∈ K ∧ v a ≤ 1 := fun a => a.2
  have haddImpl : ∀ a b : E, v a < 1 → v b < 1 → v (a + b) < 1 := fun a b ha hb =>
    lt_of_le_of_lt (FinitePlace.add_le v _ _) (max_lt ha hb)
  have hsub : ∀ a b : E, v a < 1 → v b < 1 → v (a - b) < 1 := fun a b ha hb => by
    rw [sub_eq_add_neg]; exact haddImpl a _ ha (by rwa [map_neg_eq_map])
  have hmul : ∀ a b : E, v a < 1 → v b ≤ 1 → v (a * b) < 1 := fun a b ha hb => by
    rw [map_mul]; exact (mul_le_mul_of_nonneg_left hb (apply_nonneg v a)).trans_lt (by rwa [mul_one])
  have logHeightLeFinrank : ∀ f : (subringInProof_368 v K)[X], v (f.eval₂ (subringInProof_368 v K).subtype θ) ≤ 1 := by
    intro f
    rw [eval₂_eq_sum_range]
    refine sumLeOne v _ _ fun i _ => ?_
    rw [map_mul, map_pow]
    exact (mul_le_mul (hmem _).2 (pow_le_one₀ (apply_nonneg v _) hθ) (by positivity) zero_le_one).trans
      (by simp)
  have finsuppSingle_53 : ∀ f : (subringInProof_368 v K)[X], (∀ i, v (f.coeff i : E) < 1) → v (f.eval₂ (subringInProof_368 v K).subtype θ) < 1 := by
    intro f hf
    rw [eval₂_eq_sum_range]
    refine sumLtOne v _ _ fun i _ => ?_
    rw [map_mul, map_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (apply_nonneg v _) hθ) (apply_nonneg v _)).trans_lt
      (by rw [mul_one]; exact hf i)
  have hderiv : ∀ f : (subringInProof_368 v K)[X], (∀ i, v (f.coeff i : E) < 1) → ∀ i, v ((derivative f).coeff i : E) < 1 := by
    intro f hf i
    rw [coeff_derivative]
    push_cast
    exact hmul _ _ (hf _) (by exact_mod_cast submoduleLeOne v (i + 1))
  have hdvd : ∀ s : (subringInProof_368 v K)[X], (∀ i, v (s.coeff i : E) < 1) → ∃ s₁ : (subringInProof_368 v K)[X], s = C ⟨π, hπ⟩ * s₁ := by
    intro s hs
    rw [← dvd_def, C_dvd_iff_dvd_coeff]
    intro i
    obtain ⟨b, hb, hab⟩ := hdivImpl _ (s.coeff i).2 (hs i)
    exact ⟨⟨b, hb⟩, Subtype.ext hab⟩
  have hPolynomialEqMvPolynomial : (C (⟨π, hπ⟩ : (subringInProof_368 v K))).eval₂ (subringInProof_368 v K).subtype θ = π := by rw [eval₂_C]; rfl
  have hex : ∃ n, ∃ g : (subringInProof_368 v K)[X], g.Monic ∧ g.natDegree = n ∧ v (g.eval₂ (subringInProof_368 v K).subtype θ) < 1 :=
    ⟨_, P, hP, rfl, by rw [h0, map_zero]; exact zero_lt_one⟩
  obtain ⟨g, hgm, hgd, hgvImpl⟩ := Nat.find_spec hex
  have hminImpl : ∀ q : (subringInProof_368 v K)[X], q.Monic → q.natDegree < Nat.find hex → ¬ v (q.eval₂ (subringInProof_368 v K).subtype θ) < 1 :=
    fun q hq hd hvImpl => Nat.find_min hex hd ⟨q, hq, rfl, hvImpl⟩
  have hred : ∀ m, ∀ r : (subringInProof_368 v K)[X], r.natDegree = m → r.natDegree < Nat.find hex →
      v (r.eval₂ (subringInProof_368 v K).subtype θ) < 1 → ∀ i, v (r.coeff i : E) < 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro r hrm hrd hrv
    by_cases hr0 : r = 0
    · intro i; simp [hr0]
    have hlc : v (r.leadingCoeff : E) < 1 := by
      by_contra hlc
      have hl1Impl : v (r.leadingCoeff : E) = 1 := le_antisymm (hmem _).2 (not_lt.1 hlc)
      have hAlgebraMapNeZero : (r.leadingCoeff : E) ≠ 0 := fun h => by rw [h, map_zero] at hl1Impl; exact zero_ne_one hl1Impl
      have hinv : (r.leadingCoeff : E)⁻¹ ∈ (subringInProof_368 v K) := ⟨K.inv_mem (hmem _).1, by rw [map_inv₀, hl1Impl, inv_one]⟩
      have hu : (⟨_, hinv⟩ : (subringInProof_368 v K)) * r.leadingCoeff = 1 := Subtype.ext (inv_mul_cancel₀ hAlgebraMapNeZero)
      have hu0 : (⟨_, hinv⟩ : (subringInProof_368 v K)) ≠ 0 := fun h => by
        rw [h, zero_mul] at hu; exact zero_ne_one hu
      refine hminImpl (C ⟨_, hinv⟩ * r) (monic_C_mul_of_mul_leadingCoeff_eq_one hu)
        (by rw [natDegree_C_mul hu0]; exact hrd) ?_
      rw [eval₂_mul, eval₂_C, map_mul]
      change v (r.leadingCoeff : E)⁻¹ * _ < 1
      rwa [map_inv₀, hl1Impl, inv_one, one_mul]
    have hlead : v ((C r.leadingCoeff * X ^ r.natDegree).eval₂ (subringInProof_368 v K).subtype θ) < 1 := by
      rw [eval₂_mul, eval₂_C, eval₂_X_pow]
      exact hmul _ _ hlc (by rw [map_pow]; exact pow_le_one₀ (apply_nonneg v _) hθ)
    have hE : ∀ i, v (r.eraseLead.coeff i : E) < 1 := by
      rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero r with hlt | he
      · refine ih _ (hrm ▸ hlt) r.eraseLead rfl (hlt.trans hrd) ?_
        have hsplit := eraseLead_add_C_mul_X_pow r
        have : r.eraseLead.eval₂ (subringInProof_368 v K).subtype θ = r.eval₂ (subringInProof_368 v K).subtype θ -
            (C r.leadingCoeff * X ^ r.natDegree).eval₂ (subringInProof_368 v K).subtype θ := by
          rw [eq_sub_iff_add_eq, ← eval₂_add, hsplit]
        rw [this]; exact hsub _ _ hrv hlead
      · intro i; simp [he]
    intro i
    by_cases hi : i = r.natDegree
    · rw [hi]; exact hlc
    · rw [← eraseLead_coeff_of_ne i hi]; exact hE i
  have hg1 : g ≠ 1 := by
    rintro rfl; rw [eval₂_one, map_one] at hgvImpl; exact lt_irrefl _ hgvImpl
  have hrem : ∀ f : (subringInProof_368 v K)[X], v (f.eval₂ (subringInProof_368 v K).subtype θ) < 1 → ∀ i, v ((f %ₘ g).coeff i : E) < 1 := by
    intro f hf
    refine hred _ _ rfl (hgd ▸ natDegree_modByMonic_lt f hgm hg1) ?_
    have : (f %ₘ g).eval₂ (subringInProof_368 v K).subtype θ = f.eval₂ (subringInProof_368 v K).subtype θ -
        g.eval₂ (subringInProof_368 v K).subtype θ * (f /ₘ g).eval₂ (subringInProof_368 v K).subtype θ := by
      rw [eq_sub_iff_add_eq, ← eval₂_mul, ← eval₂_add, modByMonic_add_div]
    rw [this]; exact hsub _ _ hf (hmul _ _ hgvImpl (logHeightLeFinrank _))
  have hPEqDet := modByMonic_add_div P g
  have hρ := hrem P (by rw [h0, map_zero]; exact zero_lt_one)
  have hh : v ((P /ₘ g).eval₂ (subringInProof_368 v K).subtype θ) = 1 := by
    refine le_antisymm (logHeightLeFinrank _) (not_lt.1 fun hlt => ?_)
    have hsplit2 := modByMonic_add_div (P /ₘ g) g
    have algebraMapInProof_151 := hrem _ hlt
    have hlt1 : v ((derivative P).eval₂ (subringInProof_368 v K).subtype θ) < 1 := by
      rw [← hPEqDet, ← hsplit2, derivative_add, derivative_mul]
      simp only [eval₂_add, eval₂_mul]
      refine haddImpl _ _ (finsuppSingle_53 _ (hderiv _ hρ)) (haddImpl _ _ ?_ (hmul _ _ hgvImpl (logHeightLeFinrank _)))
      rw [mul_comm]
      exact hmul _ _ (haddImpl _ _ (finsuppSingle_53 _ algebraMapInProof_151) (hmul _ _ hgvImpl (logHeightLeFinrank _))) (logHeightLeFinrank _)
    rw [h1] at hlt1
    exact lt_irrefl _ hlt1
  have hdesc : ∀ f : (subringInProof_368 v K)[X], v (f.eval₂ (subringInProof_368 v K).subtype θ) < 1 →
      ∃ f₂ : (subringInProof_368 v K)[X], f.eval₂ (subringInProof_368 v K).subtype θ * (P /ₘ g).eval₂ (subringInProof_368 v K).subtype θ = π * f₂.eval₂ (subringInProof_368 v K).subtype θ := by
    intro f hf
    obtain ⟨r₁, hr₁⟩ := hdvd _ (hrem f hf)
    obtain ⟨ρ₁, hSizeLePow⟩ := hdvd _ hρ
    refine ⟨r₁ * (P /ₘ g) - (f /ₘ g) * ρ₁, ?_⟩
    have hf' := congrArg (fun q => q.eval₂ (subringInProof_368 v K).subtype θ) (modByMonic_add_div f g)
    have hP' := congrArg (fun q => q.eval₂ (subringInProof_368 v K).subtype θ) hPEqDet
    have hr := congrArg (fun q => q.eval₂ (subringInProof_368 v K).subtype θ) hr₁
    have hErrEqMulLeMulOfNonnegRight := congrArg (fun q => q.eval₂ (subringInProof_368 v K).subtype θ) hSizeLePow
    simp only [eval₂_add, eval₂_mul, eval₂_sub, hPolynomialEqMvPolynomial] at hf' hP' hr hErrEqMulLeMulOfNonnegRight ⊢
    rw [h0] at hP'
    linear_combination (-(P /ₘ g).eval₂ (subringInProof_368 v K).subtype θ) * hf' + ((f /ₘ g).eval₂ (subringInProof_368 v K).subtype θ) * hP' +
      ((P /ₘ g).eval₂ (subringInProof_368 v K).subtype θ) * hr - ((f /ₘ g).eval₂ (subringInProof_368 v K).subtype θ) * hErrEqMulLeMulOfNonnegRight
  have hind : ∀ k : ℕ, ∀ f : (subringInProof_368 v K)[X], f.eval₂ (subringInProof_368 v K).subtype θ ≠ 0 → v π ^ k < v (f.eval₂ (subringInProof_368 v K).subtype θ) →
      ∃ a ∈ K, v (f.eval₂ (subringInProof_368 v K).subtype θ) = v a := by
    intro k
    induction k with
    | zero =>
      intro f _ hk
      rw [pow_zero] at hk
      exact absurd (logHeightLeFinrank f) (not_le.2 hk)
    | succ k ih =>
      intro f hf hk
      rcases (logHeightLeFinrank f).lt_or_eq with hlt | heq
      · obtain ⟨f₂, hf₂⟩ := hdesc f hlt
        have hvf := congrArg v hf₂
        rw [map_mul, map_mul, hh, mul_one] at hvf
        have hpos : 0 < v π * v (f₂.eval₂ (subringInProof_368 v K).subtype θ) := hvf ▸ FinitePlace.pos_iff.2 hf
        have hValueNeZero : 0 < v π := lt_of_le_of_ne (apply_nonneg v _) fun h => by
          rw [← h, zero_mul] at hpos; exact lt_irrefl _ hpos
        have h2 : 0 < v (f₂.eval₂ (subringInProof_368 v K).subtype θ) := lt_of_le_of_ne (apply_nonneg v _) fun h => by
          rw [← h, mul_zero] at hpos; exact lt_irrefl _ hpos
        rw [hvf, pow_succ'] at hk
        obtain ⟨a, ha, hva⟩ := ih f₂ (FinitePlace.pos_iff.1 h2) (lt_of_mul_lt_mul_left hk hValueNeZero.le)
        exact ⟨π * a, K.mul_mem (hmem ⟨π, hπ⟩).1 ha, by rw [hvf, hva, map_mul]⟩
      · exact ⟨1, K.one_mem, by rw [heq, map_one]⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (FinitePlace.pos_iff.2 hf) primrecSuccPolynomial
  exact hind k f hf hk

private lemma genEqAlgebraMap (K : Subfield E) (c : ℕ → E) (hc : ∀ i, c i ∈ K) (s : Finset ℕ) :
    ∃ b ∈ K, b ≠ 0 ∧ ∀ i ∈ s, v (b * c i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, K.one_mem, one_ne_zero, by simp⟩
  | insert j s hj ih =>
    obtain ⟨b, hValueEqZero_18, hb0Impl, hb⟩ := ih
    by_cases hj1 : v (b * c j) ≤ 1
    · refine ⟨b, hValueEqZero_18, hb0Impl, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hj1
      · exact hb i hi
    · push Not at hj1
      have hpos : 0 < v (b * c j) := one_pos.trans hj1
      have hNeInProof : b * c j ≠ 0 := FinitePlace.pos_iff.1 hpos
      refine ⟨b * (b * c j)⁻¹, K.mul_mem hValueEqZero_18 (K.inv_mem (K.mul_mem hValueEqZero_18 (hc j))),
        mul_ne_zero hb0Impl (inv_ne_zero hNeInProof), fun i hi => ?_⟩
      have key : v (b * (b * c j)⁻¹ * c i) = v (b * c i) / v (b * c j) := by
        rw [mul_right_comm, map_mul, map_inv₀, div_eq_mul_inv]
      rw [key, div_le_one hpos]
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact le_rfl
      · exact (hb i hi).trans hj1.le

private lemma evalIdentity_446 (hR : SubringMatrixCondition_2) (K : Subfield E) (θ : E) (P : E[X]) (hP : P.Monic)
    (hc : ∀ i, P.coeff i ∈ K ∧ v (P.coeff i) ≤ 1) (h0 : P.eval θ = 0) (h1 : v (P.derivative.eval θ) = 1)
    (f : E[X]) (hf : ∀ i, f.coeff i ∈ K) (hNeInProof : f.eval θ ≠ 0) : ∃ a ∈ K, v (f.eval θ) = v a := by
  obtain ⟨ϖ, hValueNeZero_16, hϖ, -, hMatrixBound⟩ := (hR E v).1
  obtain ⟨π, hπ, primrecSuccPolynomial, hdivImpl⟩ := asIdealEqIdeal v ϖ hValueNeZero_16 hϖ hMatrixBound K
  have hθ : v θ ≤ 1 := oneBound_191 v θ P hP (fun i => (hc i).2) h0
  obtain ⟨b, hValueEqZero_18, hb0Impl, hb⟩ := genEqAlgebraMap v K f.coeff hf f.support
  have hb' : ∀ i, v (b * f.coeff i) ≤ 1 := by
    intro i
    by_cases hi : i ∈ f.support
    · exact hb i hi
    · rw [notMem_support_iff.1 hi]; simp
  have canonicalHeights_8 : C b * f ∈ lifts (subringInProof_368 v K).subtype := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_C_mul]
    exact ⟨⟨b * f.coeff n, K.mul_mem hValueEqZero_18 (hf n), hb' n⟩, rfl⟩
  obtain ⟨pairIdentity, rEqZero⟩ := (mem_lifts _).1 canonicalHeights_8
  have hValueNonneg_30 : P ∈ lifts (subringInProof_368 v K).subtype := by
    rw [lifts_iff_coeff_lifts]
    exact fun n => ⟨⟨P.coeff n, hc n⟩, rfl⟩
  obtain ⟨P0, hP0, -, hLiftsAndNatDegreeEqAndMonic⟩ := lifts_and_natDegree_eq_and_monic hValueNonneg_30 hP
  have logHeightLeFinrank : ∀ g : (subringInProof_368 v K)[X],
      g.eval₂ (subringInProof_368 v K).subtype θ = (g.map (subringInProof_368 v K).subtype).eval θ :=
    fun g => (eval_map _ _).symm
  have hPairIdentityEqEval : pairIdentity.eval₂ (subringInProof_368 v K).subtype θ = b * f.eval θ := by
    rw [logHeightLeFinrank, rEqZero, eval_mul, eval_C]
  obtain ⟨a, haK, ha⟩ := evalIdentity_458 v π K hπ primrecSuccPolynomial hdivImpl θ hθ P0 hLiftsAndNatDegreeEqAndMonic
    (by rw [logHeightLeFinrank, hP0, h0]) (by rw [logHeightLeFinrank, ← derivative_map, hP0, h1])
    pairIdentity (by rw [hPairIdentityEqEval]; exact mul_ne_zero hb0Impl hNeInProof)
  refine ⟨a / b, K.div_mem haK hValueEqZero_18, ?_⟩
  rw [hPairIdentityEqEval, map_mul] at ha
  have hvb : 0 < v b := FinitePlace.pos_iff.2 hb0Impl
  rw [map_div₀, ← ha, mul_div_cancel_left₀ _ hvb.ne']

end Values

theorem intermediateFieldAdjoin_35 : LiftAvoidsCentersCondition := by
  intro hR F E _ _ _ _ v T θ P hT hP hc h0 h1
  set K := IntermediateField.adjoin F T with hK
  have hint : IsIntegral K θ := by
    have hl : P ∈ lifts (algebraMap K E) := by
      rw [lifts_iff_coeff_lifts]
      exact fun n => ⟨⟨P.coeff n, (hc n).1⟩, rfl⟩
    obtain ⟨Q, hQ, -, isMaximalInProof_12⟩ := lifts_and_natDegree_eq_and_monic hl hP
    exact ⟨Q, isMaximalInProof_12, by rw [eval₂_eq_eval_map, hQ, h0]⟩
  have hle : IntermediateField.adjoin F (insert θ T) ≤
      (IntermediateField.adjoin K {θ}).restrictScalars F := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | hx)
    · exact IntermediateField.mem_adjoin_simple_self K x
    · exact (IntermediateField.adjoin K {θ}).algebraMap_mem ⟨x, IntermediateField.subset_adjoin F T hx⟩
  intro y hy
  have hy' : y ∈ (IntermediateField.adjoin K {θ}).toSubalgebra := hle hy
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hy'
  obtain ⟨g, rfl⟩ := hy'
  by_cases hg : aeval θ g = 0
  · exact ⟨0, by simp [hg]⟩
  have hgm : (aeval θ g) = (g.map (algebraMap K E)).eval θ := by rw [aeval_def, eval_map]
  change ∃ b, v (aeval θ g) = _
  rw [hgm] at hg ⊢
  obtain ⟨a, ha, hva⟩ := evalIdentity_446 v hR K.toSubfield θ P hP hc h0 h1 _
    (fun i => by rw [coeff_map]; exact (g.coeff i).2) hg
  obtain ⟨b, hb⟩ := hT a ha
  exact ⟨b, hva.trans hb⟩

end Arithmetic.MilnorWood.Cone
