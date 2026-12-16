import P.DiophantineApplications.DirectionalValuations.Local

noncomputable section

namespace Arithmetic.FourTermEighthPowers

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField

namespace resolveLeft_2

theorem propextEq_3 {α : Type} {p q : α → Prop} (h : ∀ x, p x ↔ q x) (hp : ∃ x, p x)
    (hq : ∃ x, q x) : hp.choose = hq.choose := by
  obtain rfl : p = q := funext fun x => propext (h x)
  rfl

section InjectiveCondition_4
variable {F : Type} [Field F]

theorem univImageInclusion {N M : ℕ} {L : List F} (h : N ≤ M) : univImage N L ⊆ univImage M L := by
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i => (he i).trans (by exact_mod_cast h), rfl⟩

theorem xMemUnivImage_2 {L : List F} {x : F} (hx : x ∈ L) : x ∈ univImage 1 L := by
  obtain ⟨n, rfl⟩ := List.get_of_mem hx
  refine ⟨Pi.single n 1, fun i => ?_, ?_⟩
  · by_cases h : i = n
    · subst h; simp
    · simp [h]
  · rw [Finset.prod_eq_single n (fun b _ hb => by simp [hb]) (by simp)]
    simp

theorem univImageMembership_3 {L : List F} (N : ℕ) : (1 : F) ∈ univImage N L :=
  ⟨0, fun _ => by simp, by simp⟩

theorem univImageMembership_7 {N : ℕ} {L : List F} {g : F} (hg : g ∈ univImage N L) : g⁻¹ ∈ univImage N L := by
  obtain ⟨e, he, rfl⟩ := hg
  refine ⟨-e, fun i => by simpa using he i, ?_⟩
  rw [← Finset.prod_inv_distrib]
  simp [zpow_neg]

theorem mulMemUnivImage_3 {N M : ℕ} {L : List F} {g h : F} (hg : g ∈ univImage N L)
    (hh : h ∈ univImage M L) (h0 : g * h ≠ 0) : g * h ∈ univImage (N + M) L := by
  obtain ⟨e, he, rfl⟩ := hg
  obtain ⟨e', heImpl, rfl⟩ := hh
  have hg0 := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h0)
  have listHeightLog := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h0)
  refine ⟨e + e', fun i => ?_, ?_⟩
  · have h1 := abs_add_le (e i) (e' i)
    have h2 := he i
    have h3 := heImpl i
    show |e i + e' i| ≤ ((N + M : ℕ) : ℤ)
    push_cast
    linarith
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hL : L.get i = 0
    · have h1 : e i = 0 := by
        by_contra hNeInProof
        exact hg0 i (Finset.mem_univ _) (by rw [hL, zero_zpow _ hNeInProof])
      have h2 : e' i = 0 := by
        by_contra hNeInProof
        exact listHeightLog i (Finset.mem_univ _) (by rw [hL, zero_zpow _ hNeInProof])
      simp [h1, h2]
    · exact (zpow_add₀ hL _ _).symm

end InjectiveCondition_4

section Rep
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  (w w' : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F)

def InlCondition (N : ℕ) (f : Valuation F Γ → Γ) : Prop :=
  ∃ g ∈ univImage N (rangeEqTop D δ a ζ), f w = w g ∧ f w' = w' g

def MvPolynomialMemEvalIsPrimeData (b : Fin 4 → F) : Prop := ∃ k i, b = equivPermLam k (evalEqZero_3 ζ i a)

variable {D w w' δ a ζ}

theorem valueEqZero_588 (b : Fin 4 → F) (i : Fin 4) : coordinateWronskian D b i i = 0 := by simp [coordinateWronskian]

theorem memAppendMemConsMem_2 (i j : Fin 4) : coordinateWronskian D a i j ∈ rangeEqTop D δ a ζ := by
  simp only [rangeEqTop, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_finRange,
    List.mem_ofFn, true_and]
  exact Or.inl (Or.inr ⟨i, j, rfl⟩)

theorem memAppendMemConsMem (j : Fin 4) : a j ∈ rangeEqTop D δ a ζ := by
  simp only [rangeEqTop, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_finRange,
    List.mem_ofFn, true_and]
  exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))

theorem resolveLeftMem : (2 : F) ∈ rangeEqTop D δ a ζ := by
  simp [rangeEqTop]

theorem equivPermMembership {b : Fin 4 → F} (hb : MvPolynomialMemEvalIsPrimeData a ζ b) : ∀ x ∈
    ([eighthPowerDifference b, equivPermLam_2 D δ b, equivPerm_6 D δ b, equivPerm_8 D δ b, equivPerm_8 D δ ![b 0, b 2, b 1, b 3]] ++
      List.ofFn (scaledDifferentialMinor D δ b)), x ∈ rangeEqTop D δ a ζ := by
  obtain ⟨k, i, rfl⟩ := hb
  intro x hx
  unfold rangeEqTop
  exact List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨i, List.mem_finRange _,
    List.mem_flatMap.2 ⟨k, List.mem_finRange _, hx⟩⟩))

theorem repEqZero_2 {N : ℕ} (hN : 1 ≤ N) : InlCondition D w w' δ a ζ N fun _ => 0 :=
  ⟨coordinateWronskian D a 0 0, univImageInclusion hN (xMemUnivImage_2 (memAppendMemConsMem_2 0 0)), by simp [valueEqZero_588],
    by simp [valueEqZero_588]⟩

theorem repEqOne (N : ℕ) : InlCondition D w w' δ a ζ N fun _ => 1 :=
  ⟨1, univImageMembership_3 N, by simp, by simp⟩

theorem inlCondition {N M : ℕ} {f : Valuation F Γ → Γ} (hf : InlCondition D w w' δ a ζ N f) (h : N ≤ M) :
    InlCondition D w w' δ a ζ M f :=
  let ⟨g, hg, h1, h2⟩ := hf; ⟨g, univImageInclusion h hg, h1, h2⟩

theorem inlConditionGt_9 {x : F} (hx : x ∈ rangeEqTop D δ a ζ) : InlCondition D w w' δ a ζ 1 fun v => v x :=
  ⟨x, xMemUnivImage_2 hx, rfl, rfl⟩

theorem repIdentity {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : InlCondition D w w' δ a ζ N f)
    (hh : InlCondition D w w' δ a ζ M h) (hN : 1 ≤ N) : InlCondition D w w' δ a ζ (N + M) fun v => f v * h v := by
  obtain ⟨g, hg, e1, e2⟩ := hf
  obtain ⟨g', hg', e1', e2'⟩ := hh
  by_cases h0 : g * g' = 0
  · obtain ⟨z, hz, z1Impl, z2Impl⟩ := repEqZero_2 (D := D) (w := w) (w' := w') (δ := δ) (a := a) (ζ := ζ)
      (N := N + M) (by omega)
    refine ⟨z, hz, ?_, ?_⟩
    · show f w * h w = w z
      rw [e1, e1', ← Valuation.map_mul, h0, Valuation.map_zero]; exact z1Impl
    · show f w' * h w' = w' z
      rw [e2, e2', ← Valuation.map_mul, h0, Valuation.map_zero]; exact z2Impl
  · exact ⟨g * g', mulMemUnivImage_3 hg hg' h0, by simp only [e1, e1', Valuation.map_mul],
      by simp only [e2, e2', Valuation.map_mul]⟩

theorem repIdentity_6 {N : ℕ} {f : Valuation F Γ → Γ} (hf : InlCondition D w w' δ a ζ N f) :
    InlCondition D w w' δ a ζ N fun v => (f v)⁻¹ := by
  obtain ⟨g, hg, e1, e2⟩ := hf
  exact ⟨g⁻¹, univImageMembership_7 hg, by simp only [e1, map_inv₀], by simp only [e2, map_inv₀]⟩

theorem inlConditionGt_14 {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : InlCondition D w w' δ a ζ N f)
    (hh : InlCondition D w w' δ a ζ M h) (hN : 1 ≤ N) : InlCondition D w w' δ a ζ (N + M) fun v => f v / h v := by
  simpa only [div_eq_mul_inv] using repIdentity hf (repIdentity_6 hh) hN

theorem repIdentity_10 {N : ℕ} {f : Valuation F Γ → Γ} (hf : InlCondition D w w' δ a ζ N f) (hN : 1 ≤ N)
    (k : ℕ) : InlCondition D w w' δ a ζ (N * (k + 1)) fun v => f v ^ (k + 1) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    have h := repIdentity ih hf (le_trans hN (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)))
    have e : N * (k + 1 + 1) = N * (k + 1) + N := by ring
    rw [e]
    simpa only [pow_succ] using h

theorem inlConditionGt_15 {N M : ℕ} {f h : Valuation F Γ → Γ} (c : Valuation F Γ → Prop)
    [∀ v, Decidable (c v)] (hc : c w ↔ c w') (hf : InlCondition D w w' δ a ζ N f)
    (hh : InlCondition D w w' δ a ζ M h) : InlCondition D w w' δ a ζ (max N M) fun v => if c v then f v else h v := by
  by_cases h1 : c w
  · obtain ⟨g, hg, e1, e2⟩ := hf
    exact ⟨g, univImageInclusion (le_max_left _ _) hg, by simp only [if_pos h1, e1],
      by simp only [if_pos (hc.1 h1), e2]⟩
  · obtain ⟨g, hg, e1, e2⟩ := hh
    exact ⟨g, univImageInclusion (le_max_right _ _) hg, by simp only [if_neg h1, e1],
      by simp only [if_neg (fun h2 => h1 (hc.2 h2)), e2]⟩

section Zeta

theorem oneIdentity_198 (hζ : ζ ^ 8 = -1) (v : Valuation F Γ) : v ζ = 1 := by
  have h : v ζ ^ 8 = 1 := by rw [← Valuation.map_pow, hζ, Valuation.map_neg, Valuation.map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le' (by norm_num)).1 h

theorem valueEqZero_866 [CharZero F] (hζ : ζ ^ 8 = -1) : D ζ = 0 := by
  have h := congrArg D hζ
  rw [Derivation.leibniz_pow, map_neg, Derivation.map_one_eq_zero, neg_zero] at h
  have hz : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ
  simpa [smul_eq_mul, nsmul_eq_mul, hz] using h

def mulIdentity_5 : Fin 4 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

theorem mulIdentityIdentity_11 (k j : Fin 4) (x : Fin 4 → F) : equivPermLam k x j = x (mulIdentity_5 k j) := by
  fin_cases k <;> fin_cases j <;> rfl

theorem mulIdentityIdentity_7 (k k' j : Fin 4) : mulIdentity_5 k' (mulIdentity_5 k j) = mulIdentity_5 (mulIdentity_5 k' k) j := by
  revert k k' j; decide

def sf : Fin 3 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![0, 2, 1, 3], ![0, 3, 2, 1]]

theorem mulIdentity_554 (i : Fin 3) (j : Fin 4) :
    ∃ c : F, (c = 1 ∨ c = ζ) ∧ evalEqZero_3 ζ i a j = c * a (sf i j) := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact ⟨1, Or.inl rfl, (one_mul _).symm⟩
    | exact ⟨ζ, Or.inr rfl, rfl⟩

theorem mulIdentity_943 [CharZero F] (hζ : ζ ^ 8 = -1) {c1 c2 : F} (h1 : c1 = 1 ∨ c1 = ζ)
    (h2 : c2 = 1 ∨ c2 = ζ) (x y : F) (v : Valuation F Γ) :
    v (c1 * x * D (c2 * y) - c2 * y * D (c1 * x)) = v (x * D y - y * D x) := by
  have hc : ∀ c : F, (c = 1 ∨ c = ζ) → D c = 0 ∧ v c = 1 := by
    rintro c (rfl | rfl)
    · exact ⟨Derivation.map_one_eq_zero D, Valuation.map_one v⟩
    · exact ⟨valueEqZero_866 hζ, oneIdentity_198 hζ v⟩
  obtain ⟨d1, v1⟩ := hc c1 h1
  obtain ⟨d2, v2⟩ := hc c2 h2
  have e : c1 * x * D (c2 * y) - c2 * y * D (c1 * x) = c1 * c2 * (x * D y - y * D x) := by
    simp only [Derivation.leibniz, d1, d2, smul_eq_mul, mul_zero, add_zero, smul_zero]
    ring
  rw [e, Valuation.map_mul, Valuation.map_mul, v1, v2, one_mul, one_mul]

theorem mulIdentity_915 {b : Fin 4 → F} (hb : MvPolynomialMemEvalIsPrimeData a ζ b) (k : Fin 4) : MvPolynomialMemEvalIsPrimeData a ζ (equivPermLam k b) := by
  obtain ⟨k', i, rfl⟩ := hb
  exact ⟨mulIdentity_5 k' k, i, funext fun j => by simp only [mulIdentityIdentity_11, mulIdentityIdentity_7]⟩

theorem resolveLeft_4 : MvPolynomialMemEvalIsPrimeData a ζ a := ⟨0, 0, rfl⟩

theorem resolveLeft_5 (q : Fin 3 × Bool) : MvPolynomialMemEvalIsPrimeData a ζ (subMemSubmodule a ζ q) := by
  obtain ⟨i, s⟩ := q
  cases s
  · exact ⟨0, i, rfl⟩
  · exact ⟨2, i, rfl⟩

theorem valuationIdentity_129 (hζ : ζ ^ 8 = -1) {b : Fin 4 → F} (hb : MvPolynomialMemEvalIsPrimeData a ζ b) (j : Fin 4) :
    ∃ j', ∀ v : Valuation F Γ, v (b j) = v (a j') := by
  obtain ⟨k, i, rfl⟩ := hb
  obtain ⟨c, hc, e⟩ := mulIdentity_554 (a := a) (ζ := ζ) i (mulIdentity_5 k j)
  refine ⟨sf i (mulIdentity_5 k j), fun v => ?_⟩
  rw [mulIdentityIdentity_11, e, Valuation.map_mul]
  rcases hc with rfl | rfl
  · rw [Valuation.map_one, one_mul]
  · rw [oneIdentity_198 hζ v, one_mul]

theorem valuationIdentity_138 [CharZero F] (hζ : ζ ^ 8 = -1) {b : Fin 4 → F} (hb : MvPolynomialMemEvalIsPrimeData a ζ b) (i j : Fin 4) :
    ∃ i' j', ∀ v : Valuation F Γ, v (coordinateWronskian D b i j) = v (coordinateWronskian D a i' j') := by
  obtain ⟨k, l, rfl⟩ := hb
  obtain ⟨c1, hc1, e1⟩ := mulIdentity_554 (a := a) (ζ := ζ) l (mulIdentity_5 k i)
  obtain ⟨c2, hc2Impl, e2⟩ := mulIdentity_554 (a := a) (ζ := ζ) l (mulIdentity_5 k j)
  refine ⟨sf l (mulIdentity_5 k i), sf l (mulIdentity_5 k j), fun v => ?_⟩
  simp only [coordinateWronskian, mulIdentityIdentity_11, e1, e2]
  exact mulIdentity_943 hζ hc1 hc2Impl _ _ v

end Zeta

section SubringMapsCondition
variable (H : ∀ g ∈ algebraMapIff D δ a ζ, (w g ≤ 1 ↔ w' g ≤ 1))
include H

theorem aevalIdentity_5 {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : InlCondition D w w' δ a ζ N f)
    (hh : InlCondition D w w' δ a ζ M h) (hNM : N + M ≤ 200) : f w ≤ h w ↔ f w' ≤ h w' := by
  obtain ⟨g, hg, e1, e2⟩ := hf
  obtain ⟨g', hg', e1', e2'⟩ := hh
  rw [e1, e2, e1', e2']
  by_cases h0 : g = 0
  · simp [h0]
  have hn : ∀ v : Valuation F Γ, ¬ v g ≤ 0 := fun v hvImpl =>
    h0 ((Valuation.zero_iff v).1 (le_antisymm hvImpl zero_le'))
  by_cases h0Impl : g' = 0
  · simp only [h0Impl, Valuation.map_zero]
    exact iff_of_false (hn w) (hn w')
  have hm : g * g'⁻¹ ∈ univImage 200 (rangeEqTop D δ a ζ) :=
    univImageInclusion hNM (mulMemUnivImage_3 hg (univImageMembership_7 hg') (mul_ne_zero h0 (inv_ne_zero h0Impl)))
  have := H _ hm
  have p1 : 0 < w g' := (Valuation.pos_iff w).2 h0Impl
  have p2 : 0 < w' g' := (Valuation.pos_iff w').2 h0Impl
  simp only [Valuation.map_mul, map_inv₀, ← div_eq_mul_inv, Valuation.map_div, div_le_one₀ p1,
    div_le_one₀ p2]
    at this
  exact this

theorem iffNotLeAevalIdentity {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : InlCondition D w w' δ a ζ N f)
    (hh : InlCondition D w w' δ a ζ M h) (hNM : N + M ≤ 200) : f w < h w ↔ f w' < h w' := by
  rw [← not_le, ← not_le, aevalIdentity_5 H hh hf (by omega)]

theorem iffLeAntisymmIffAevalIdentity {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : InlCondition D w w' δ a ζ N f)
    (hh : InlCondition D w w' δ a ζ M h) (hNM : N + M ≤ 200) : f w = h w ↔ f w' = h w' := by
  rw [le_antisymm_iff, le_antisymm_iff, aevalIdentity_5 H hf hh hNM, aevalIdentity_5 H hh hf (by omega)]

theorem inlConditionGtMax {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : InlCondition D w w' δ a ζ N f)
    (hh : InlCondition D w w' δ a ζ M h) (hNM : N + M ≤ 200) :
    InlCondition D w w' δ a ζ (max N M) fun v => max (f v) (h v) := by
  have hc := aevalIdentity_5 H hf hh hNM
  by_cases h1 : f w ≤ h w
  · obtain ⟨g, hg, e1, e2⟩ := hh
    refine ⟨g, univImageInclusion (le_max_right _ _) hg, ?_, ?_⟩
    · show max (f w) (h w) = w g
      rw [max_eq_right h1, e1]
    · show max (f w') (h w') = w' g
      rw [max_eq_right (hc.1 h1), e2]
  · have h2 : ¬ f w' ≤ h w' := fun h2 => h1 (hc.2 h2)
    obtain ⟨g, hg, e1, e2⟩ := hf
    refine ⟨g, univImageInclusion (le_max_left _ _) hg, ?_, ?_⟩
    · show max (f w) (h w) = w g
      rw [max_eq_left (not_le.1 h1).le, e1]
    · show max (f w') (h w') = w' g
      rw [max_eq_left (not_le.1 h2).le, e2]

theorem inlConditionGtMin {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : InlCondition D w w' δ a ζ N f)
    (hh : InlCondition D w w' δ a ζ M h) (hNM : N + M ≤ 200) :
    InlCondition D w w' δ a ζ (max N M) fun v => min (f v) (h v) := by
  have hc := aevalIdentity_5 H hf hh hNM
  by_cases h1 : f w ≤ h w
  · obtain ⟨g, hg, e1, e2⟩ := hf
    refine ⟨g, univImageInclusion (le_max_left _ _) hg, ?_, ?_⟩
    · show min (f w) (h w) = w g
      rw [min_eq_left h1, e1]
    · show min (f w') (h w') = w' g
      rw [min_eq_left (hc.1 h1), e2]
  · have h2 : ¬ f w' ≤ h w' := fun h2 => h1 (hc.2 h2)
    obtain ⟨g, hg, e1, e2⟩ := hh
    refine ⟨g, univImageInclusion (le_max_right _ _) hg, ?_, ?_⟩
    · show min (f w) (h w) = w g
      rw [min_eq_right (not_le.1 h1).le, e1]
    · show min (f w') (h w') = w' g
      rw [min_eq_right (not_le.1 h2).le, e2]

theorem inlConditionGtUniv {ι : Type} [Fintype ι] [Nonempty ι] {N : ℕ} (f : ι → Valuation F Γ → Γ)
    (hf : ∀ i, InlCondition D w w' δ a ζ N (f i)) (hN : N + N ≤ 200) :
    InlCondition D w w' δ a ζ N fun v => Finset.univ.sup fun i => f i v := by
  obtain ⟨i0, -, hi0Impl⟩ := Finset.exists_max_image Finset.univ (fun i => f i w)
    Finset.univ_nonempty
  have hMvPolynomialIdentity_9 : ∀ i, f i w' ≤ f i0 w' := fun i =>
    (aevalIdentity_5 H (hf i) (hf i0) hN).1 (hi0Impl i (Finset.mem_univ _))
  obtain ⟨g, hg, e1, e2⟩ := hf i0
  refine ⟨g, hg, ?_, ?_⟩
  · show (Finset.univ.sup fun i => f i w) = w g
    rw [← e1]
    exact le_antisymm (Finset.sup_le fun i _ => hi0Impl i (Finset.mem_univ _))
      (Finset.le_sup (f := fun i => f i w) (Finset.mem_univ i0))
  · show (Finset.univ.sup fun i => f i w') = w' g
    rw [← e2]
    exact le_antisymm (Finset.sup_le fun i _ => hMvPolynomialIdentity_9 i)
      (Finset.le_sup (f := fun i => f i w') (Finset.mem_univ i0))

end SubringMapsCondition

section EtaleCoordinates
variable [CharZero F] (H : ∀ g ∈ algebraMapIff D δ a ζ, (w g ≤ 1 ↔ w' g ≤ 1)) (hζ : ζ ^ 8 = -1)

theorem inlConditionGt_13 : InlCondition D w w' δ a ζ 1 fun v => v 2 := inlConditionGt_9 resolveLeftMem

theorem inlConditionGt_6 : InlCondition D w w' δ a ζ 2 fun v => v 4 := by
  obtain ⟨g, hg, e1, e2⟩ := repIdentity_10 (inlConditionGt_13 (D := D) (w := w) (w' := w') (δ := δ) (a := a)
    (ζ := ζ)) le_rfl 1
  have e : ∀ v : Valuation F Γ, v 4 = v 2 ^ 2 := fun v => by
    rw [← Valuation.map_pow]; norm_num
  exact ⟨g, hg, by show w 4 = w g; rw [e]; exact e1, by show w' 4 = w' g; rw [e]; exact e2⟩

variable {b : Fin 4 → F} (hb : MvPolynomialMemEvalIsPrimeData a ζ b)
include H hζ hb

theorem inlConditionGt_7 (j : Fin 4) : InlCondition D w w' δ a ζ 1 fun v => v (b j) := by
  obtain ⟨j', hj⟩ := valuationIdentity_129 hζ hb j
  exact ⟨a j', xMemUnivImage_2 (memAppendMemConsMem j'), hj w, hj w'⟩

theorem inlConditionGt_16 (i j : Fin 4) : InlCondition D w w' δ a ζ 1 fun v => v (coordinateWronskian D b i j) := by
  obtain ⟨i', j', hj⟩ := valuationIdentity_138 (D := D) hζ hb i j
  exact ⟨coordinateWronskian D a i' j', xMemUnivImage_2 (memAppendMemConsMem_2 i' j'), hj w, hj w'⟩

theorem inlConditionGt_5 : InlCondition D w w' δ a ζ 1 fun v => maxCoordinateValuation v b :=
  inlConditionGtUniv H (fun i v => v (b i)) (fun i => inlConditionGt_7 H hζ hb i) (by norm_num)

theorem inlConditionGt_12 : InlCondition D w w' δ a ζ 2 fun v => firstPairValuationRatio v b :=
  inlCondition (inlConditionGt_14 (inlConditionGtMax H (inlConditionGt_7 H hζ hb 0) (inlConditionGt_7 H hζ hb 1) (by norm_num))
    (inlConditionGt_5 H hζ hb) (by norm_num)) (by norm_num)

theorem inlConditionGt_11 : InlCondition D w w' δ a ζ 9 fun v => eighthPowerGapRatio v b :=
  inlCondition (inlConditionGt_14 (inlConditionGt_9 (equivPermMembership hb _ (by simp)))
    (repIdentity_10 (inlConditionGt_5 H hζ hb) le_rfl 7) le_rfl) (by norm_num)

theorem inlConditionGt_8 : InlCondition D w w' δ a ζ 3 fun v => firstWronskianRatio D v b :=
  inlCondition (inlConditionGt_14 (inlConditionGt_16 H hζ hb 0 1) (repIdentity_10 (inlConditionGt_5 H hζ hb) le_rfl 1) le_rfl)
    (by norm_num)

theorem inlConditionGt_4 (k : Fin 4) : InlCondition D w w' δ a ζ 4 fun v => scaledMinorValuationRatio D v δ b k :=
  inlCondition (inlConditionGt_14 (inlConditionGt_9 (equivPermMembership hb _
    (List.mem_append.2 (Or.inr ((List.mem_ofFn' _ _).2 ⟨k, rfl⟩)))))
    (repIdentity_10 (inlConditionGt_5 H hζ hb) le_rfl 2) le_rfl) (by norm_num)

theorem inlConditionGt_18 : InlCondition D w w' δ a ζ 4 fun v => maxScaledMinorRatio D v δ b :=
  inlConditionGtUniv H (fun k v => scaledMinorValuationRatio D v δ b k) (fun k => inlConditionGt_4 H hζ hb k) (by norm_num)

theorem inlConditionGt_17 : InlCondition D w w' δ a ζ 3 fun v => maxWronskianRatio D v b :=
  inlCondition (inlConditionGt_14 (inlConditionGtUniv H (fun (q : Fin 4 × Fin 4) v => v (coordinateWronskian D b q.1 q.2))
    (fun (q : Fin 4 × Fin 4) => inlConditionGt_16 H hζ hb q.1 q.2) (by norm_num))
    (repIdentity_10 (inlConditionGt_5 H hζ hb) le_rfl 1) le_rfl) (by norm_num)

theorem inlConditionGtNonnegative : InlCondition D w w' δ a ζ 3 fun v => pairedWronskianRatio D v b :=
  inlCondition (inlConditionGt_14 (inlConditionGtMax H (inlConditionGt_16 H hζ hb 0 1) (inlConditionGt_16 H hζ hb 2 3) (by norm_num))
    (repIdentity_10 (inlConditionGt_5 H hζ hb) le_rfl 1) (by norm_num)) (by norm_num)

theorem inlConditionGt_10 : InlCondition D w w' δ a ζ 2 fun v => smallerPairValuationRatio v b :=
  inlCondition (inlConditionGt_14 (inlConditionGtMin H
    (inlConditionGtMax H (inlConditionGt_7 H hζ hb 0) (inlConditionGt_7 H hζ hb 1) (by norm_num))
    (inlConditionGtMax H (inlConditionGt_7 H hζ hb 2) (inlConditionGt_7 H hζ hb 3) (by norm_num)) (by norm_num))
    (inlConditionGt_5 H hζ hb) (by norm_num)) (by norm_num)

theorem inlConditionGt_20 : InlCondition D w w' δ a ζ 56 fun v => weightedWronskianRatio D v b :=
  inlCondition (inlConditionGt_14
    (repIdentity (repIdentity_10 (inlConditionGt_17 H hζ hb) (by norm_num) 3) (repIdentity_10 (inlConditionGt_11 H hζ hb) (by norm_num) 1)
      (by norm_num))
    (repIdentity (repIdentity_10 (inlConditionGt_12 H hζ hb) (by norm_num) 3)
      (inlConditionGtMax H (inlConditionGt_11 H hζ hb) (repIdentity inlConditionGt_6 (repIdentity_10 (inlConditionGt_12 H hζ hb) (by norm_num) 7)
        (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)

theorem inlConditionGtMaxNonnegative : InlCondition D w w' δ a ζ 56 fun v => maxNonnegative_3 D v δ b :=
  inlCondition (inlConditionGtMax H
    (inlConditionGtMax H (repIdentity_10 (repIdentity (inlConditionGtNonnegative H hζ hb) (inlConditionGt_17 H hζ hb) (by norm_num)) (by norm_num) 1)
      (inlConditionGt_20 H hζ hb) (by norm_num))
    (inlConditionGt_15 (fun v => eighthPowerGapRatio v b < firstPairValuationRatio v b ^ 8)
      (iffNotLeAevalIdentity H (inlConditionGt_11 H hζ hb) (repIdentity_10 (inlConditionGt_12 H hζ hb) (by norm_num) 7) (by norm_num))
      (repIdentity_10 (inlConditionGt_9 (equivPermMembership hb _ (by simp))) le_rfl 1) (repEqZero_2 le_rfl))
    (by norm_num)) (by norm_num)

theorem inlConditionGtDerivative : InlCondition D w w' δ a ζ 2 fun v => derivativeInProof_2 D v δ b :=
  inlCondition (repIdentity (inlConditionGt_5 H hζ hb)
    (inlConditionGt_15 (fun v => v (b 0) = maxCoordinateValuation v b)
      (iffLeAntisymmIffAevalIdentity H (inlConditionGt_7 H hζ hb 0) (inlConditionGt_5 H hζ hb) (by norm_num))
      (inlConditionGt_9 (equivPermMembership hb _ (by simp)))
      (inlConditionGt_15 (fun v => v (b 2) = maxCoordinateValuation v b)
        (iffLeAntisymmIffAevalIdentity H (inlConditionGt_7 H hζ hb 2) (inlConditionGt_5 H hζ hb) (by norm_num))
        (inlConditionGt_9 (equivPermMembership hb _ (by simp))) (inlConditionGt_9 (equivPermMembership hb _ (by simp)))))
    le_rfl) (by norm_num)

theorem inlConditionGtUnivSup : InlCondition D w w' δ a ζ 2 fun v => univSup_4 D v δ b :=
  inlConditionGtUniv H (fun k v => derivativeInProof_2 D v δ (equivPermLam k b)) (fun k => inlConditionGtDerivative H hζ (mulIdentity_915 hb k))
    (by norm_num)

theorem inlConditionGt_19 : InlCondition D w w' δ a ζ 6 fun v => maxNonnegativeNonnegative D v δ b :=
  inlCondition (inlConditionGt_15 (fun v => maxNonnegative_3 D v δ b ≤ (v 2 * (firstPairValuationRatio v b * maxWronskianRatio D v b) ^ 2) ^ 2)
    (aevalIdentity_5 H (inlConditionGtMaxNonnegative H hζ hb) (repIdentity_10 (repIdentity inlConditionGt_13 (repIdentity_10 (repIdentity (inlConditionGt_12 H hζ hb)
      (inlConditionGt_17 H hζ hb) (by norm_num)) (by norm_num) 1) le_rfl) (by norm_num) 1) (by norm_num))
    (repIdentity (inlConditionGtNonnegative H hζ hb) (inlConditionGt_17 H hζ hb) (by norm_num)) (inlConditionGtUnivSup H hζ hb)) (by norm_num)

theorem iffMulIdentityUnfold : ToMultisetCondition D w δ b ↔ ToMultisetCondition D w' δ b := by
  have e1 := iffNotLeAevalIdentity H (inlConditionGt_12 H hζ hb) (repEqOne 1) (by norm_num)
  have hac : MvPolynomialMemEvalIsPrimeData a ζ (existsFrameFlat b) := mulIdentity_915 hb 2
  unfold ToMultisetCondition
  by_cases h : firstPairValuationRatio w b < 1
  · have h' : firstPairValuationRatio w' b < 1 := e1.1 h
    rw [if_pos h, if_pos h']
    exact and_congr
      (iffNotLeAevalIdentity H (inlConditionGt_8 H hζ hb) (repIdentity (inlConditionGt_12 H hζ hb) (inlConditionGt_17 H hζ hb) (by norm_num))
        (by norm_num))
      (iffNotLeAevalIdentity H (inlConditionGt_4 H hζ hb 2) (repIdentity (inlConditionGt_12 H hζ hb) (inlConditionGt_17 H hζ hb) (by norm_num))
        (by norm_num))
  · have h' : ¬ firstPairValuationRatio w' b < 1 := fun h' => h (e1.2 h')
    rw [if_neg h, if_neg h']
    exact and_congr (iffLeAntisymmIffAevalIdentity H (inlConditionGt_12 H hζ hac) (repEqOne 1) (by norm_num))
      (and_congr (iffNotLeAevalIdentity H (inlConditionGt_11 H hζ hb) (repEqOne 1) (by norm_num))
        (and_congr (iffNotLeAevalIdentity H (inlConditionGtNonnegative H hζ hb) (inlConditionGt_17 H hζ hb) (by norm_num))
          (iffNotLeAevalIdentity H (inlConditionGt_18 H hζ hb) (inlConditionGt_17 H hζ hb) (by norm_num))))

theorem genIff : CondSuccCondition w b ↔ CondSuccCondition w' b :=
  iffNotLeAevalIdentity H (inlConditionGt_11 H hζ hb) (repIdentity inlConditionGt_6 (repIdentity_10 (inlConditionGt_10 H hζ hb) (by norm_num) 7)
    (by norm_num)) (by norm_num)

end EtaleCoordinates

end Rep

end resolveLeft_2

open resolveLeft_2

theorem resolveLeft_2 : SubmonoidEndCondition_2 := by
  intro K F _ _ _ _ D w w' δ a ζ hζ _ H
  have hch : ∀ q, MvPolynomialMemEvalIsPrimeData a ζ (subMemSubmodule a ζ q) := resolveLeft_5
  have hR : ∀ q, ToMultisetCondition D w δ (subMemSubmodule a ζ q) ↔ ToMultisetCondition D w' δ (subMemSubmodule a ζ q) := fun q => iffMulIdentityUnfold H hζ (hch q)
  have hE : ∀ q, firstPairValuationRatio w (subMemSubmodule a ζ q) < 1 ↔ firstPairValuationRatio w' (subMemSubmodule a ζ q) < 1 := fun q =>
    iffNotLeAevalIdentity H (inlConditionGt_12 H hζ (hch q)) (repEqOne 1) (by norm_num)
  have hxi : InlCondition D w w' δ a ζ 200 fun v => xi2 D v δ a ζ := by
    by_cases h1 : ∃ q, ToMultisetCondition D w δ (subMemSubmodule a ζ q)
    · have h1Impl : ∃ q, ToMultisetCondition D w' δ (subMemSubmodule a ζ q) := let ⟨q, hq⟩ := h1; ⟨q, (hR q).1 hq⟩
      have hc : h1.choose = h1Impl.choose := propextEq_3 hR h1 h1Impl
      obtain ⟨g, hg, e1, e2⟩ := inlConditionGtMaxNonnegative H hζ (hch h1.choose)
      refine ⟨g, univImageInclusion (by norm_num) hg, ?_, ?_⟩
      · show xi2 D w δ a ζ = w g
        rw [xi2, dif_pos h1]; exact e1
      · show xi2 D w' δ a ζ = w' g
        rw [xi2, dif_pos h1Impl, ← hc]; exact e2
    · have h1Impl : ¬ ∃ q, ToMultisetCondition D w' δ (subMemSubmodule a ζ q) := fun ⟨q, hq⟩ => h1 ⟨q, (hR q).2 hq⟩
      by_cases h2 : ∃ q, firstPairValuationRatio w (subMemSubmodule a ζ q) < 1
      · have h2' : ∃ q, firstPairValuationRatio w' (subMemSubmodule a ζ q) < 1 := let ⟨q, hq⟩ := h2; ⟨q, (hE q).1 hq⟩
        have hc : h2.choose = h2'.choose := propextEq_3 hE h2 h2'
        obtain ⟨g, hg, e1, e2⟩ := repIdentity_10 (inlConditionGtMax H
          (repIdentity (inlConditionGt_8 H hζ (hch h2.choose)) (inlConditionGt_17 H hζ resolveLeft_4) (by norm_num))
          (repIdentity_10 (inlConditionGt_4 H hζ (hch h2.choose) 2) (by norm_num) 1) (by norm_num))
          (by norm_num) 1
        refine ⟨g, univImageInclusion (by norm_num) hg, ?_, ?_⟩
        · show xi2 D w δ a ζ = w g
          rw [xi2, dif_neg h1, dif_pos h2]; exact e1
        · show xi2 D w' δ a ζ = w' g
          rw [xi2, dif_neg h1Impl, dif_pos h2', ← hc]; exact e2
      · have h2' : ¬ ∃ q, firstPairValuationRatio w' (subMemSubmodule a ζ q) < 1 := fun ⟨q, hq⟩ => h2 ⟨q, (hE q).2 hq⟩
        obtain ⟨g, hg, e1, e2⟩ := repIdentity_10 (inlConditionGtMax H (inlConditionGt_17 H hζ resolveLeft_4)
          (inlConditionGt_18 H hζ resolveLeft_4) (by norm_num)) (by norm_num) 3
        refine ⟨g, univImageInclusion (by norm_num) hg, ?_, ?_⟩
        · show xi2 D w δ a ζ = w g
          rw [xi2, dif_neg h1, dif_neg h2]; exact e1
        · show xi2 D w' δ a ζ = w' g
          rw [xi2, dif_neg h1Impl, dif_neg h2']; exact e2
  have residueEqZero_2 : InlCondition D w w' δ a ζ 200 fun v => padicIntIffValuation D v δ a ζ := by
    by_cases h1 : ∃ q, ToMultisetCondition D w δ (subMemSubmodule a ζ q)
    · have h1Impl : ∃ q, ToMultisetCondition D w' δ (subMemSubmodule a ζ q) := let ⟨q, hq⟩ := h1; ⟨q, (hR q).1 hq⟩
      have hc : h1.choose = h1Impl.choose := propextEq_3 hR h1 h1Impl
      obtain ⟨g, hg, e1, e2⟩ := inlConditionGt_19 H hζ (hch h1.choose)
      refine ⟨g, univImageInclusion (by norm_num) hg, ?_, ?_⟩
      · show padicIntIffValuation D w δ a ζ = w g
        rw [padicIntIffValuation, dif_pos h1]; exact e1
      · show padicIntIffValuation D w' δ a ζ = w' g
        rw [padicIntIffValuation, dif_pos h1Impl, ← hc]; exact e2
    · have h1Impl : ¬ ∃ q, ToMultisetCondition D w' δ (subMemSubmodule a ζ q) := fun ⟨q, hq⟩ => h1 ⟨q, (hR q).2 hq⟩
      by_cases h2 : ∃ q, firstPairValuationRatio w (subMemSubmodule a ζ q) < 1
      · have h2' : ∃ q, firstPairValuationRatio w' (subMemSubmodule a ζ q) < 1 := let ⟨q, hq⟩ := h2; ⟨q, (hE q).1 hq⟩
        have hc : h2.choose = h2'.choose := propextEq_3 hE h2 h2'
        obtain ⟨g, hg, e1, e2⟩ := inlConditionGtUnivSup H hζ (hch h2.choose)
        refine ⟨g, univImageInclusion (by norm_num) hg, ?_, ?_⟩
        · show padicIntIffValuation D w δ a ζ = w g
          rw [padicIntIffValuation, dif_neg h1, dif_pos h2]; exact e1
        · show padicIntIffValuation D w' δ a ζ = w' g
          rw [padicIntIffValuation, dif_neg h1Impl, dif_pos h2', ← hc]; exact e2
      · have h2' : ¬ ∃ q, firstPairValuationRatio w' (subMemSubmodule a ζ q) < 1 := fun ⟨q, hq⟩ => h2 ⟨q, (hE q).2 hq⟩
        obtain ⟨g, hg, e1, e2⟩ := inlConditionGtUnivSup H hζ resolveLeft_4
        refine ⟨g, univImageInclusion (by norm_num) hg, ?_, ?_⟩
        · show padicIntIffValuation D w δ a ζ = w g
          rw [padicIntIffValuation, dif_neg h1, dif_neg h2]; exact e1
        · show padicIntIffValuation D w' δ a ζ = w' g
          rw [padicIntIffValuation, dif_neg h1Impl, dif_neg h2']; exact e2
  have hep : InlCondition D w w' δ a ζ 200 fun v => maxWronskianRatio D v a := inlCondition (inlConditionGt_17 H hζ resolveLeft_4) (by norm_num)
  refine ⟨?_, fun q => ⟨hR q, genIff H hζ (hch q), ?_⟩⟩
  · intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    exacts [hxi, residueEqZero_2, hep]
  · intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl
    exacts [inlCondition (inlConditionGt_12 H hζ (hch q)) (by norm_num),
      inlCondition (inlConditionGt_10 H hζ (hch q)) (by norm_num),
      inlCondition (inlConditionGtNonnegative H hζ (hch q)) (by norm_num), inlCondition (inlConditionGt_11 H hζ (hch q)) (by norm_num)]

end Arithmetic.FourTermEighthPowers
