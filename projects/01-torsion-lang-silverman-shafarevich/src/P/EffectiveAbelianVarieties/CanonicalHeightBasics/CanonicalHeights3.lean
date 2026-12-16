import P.EffectiveAbelianVarieties.InterpolationDeterminants.AckAddSubgroup
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P.InsertEraseSubsetZpowLtOneIffRightTheory
open Matrix
variable {ι κ : Type} {v : AlgebraicNumbersAddMonoidEndData} {k F : intermediateFieldAlgebraicNumbers_2} {s : Q ≃+* Q} {ρ : ℝ}
theorem leCiSupFiniteRangeLe [Finite ι] (x : ι → Q) (i : ι) : v (x i) ≤ dNotMemAdjoin v x := le_ciSup (f := fun i => v (x i)) (Set.finite_range _).bddAbove i
theorem totalDegreeEqAeval {G : ι → Q} (h : subringMvPolynomial_3 k G) (i j : ι) : G i / G j ∈ k := by
  obtain ⟨y, m, c, c0, rfl⟩ := h
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ c0]
  exact div_mem (m i) (m j)
theorem existsTotalDegree {G : Fin 2 → Q} (h : subringMvPolynomial_3 k G) {u : Q} (p : IdealIndRenameBindData G ![1, u]) : u ∈ k := by
  obtain ⟨c, c0, rfl⟩ := p
  simpa [c0] using totalDegreeEqAeval h 1 0
theorem primeMemOrMem {G μ : ι → Q} (m : subalgebraInProof k μ) : subringMvPolynomial_3 k G → subringMvPolynomial_3 k (μ * G) := fun ⟨y, h, c, c0, e⟩ => ⟨μ * y, fun i => mul_mem (m i) (h i), c, c0, by rw [e, mul_smul_comm]⟩
theorem forallFinTwoSignIdentityMap {G : Fin 2 → Q} {u : Q} (μ : Q) : IdealIndRenameBindData G ![1, u] → IdealIndRenameBindData (![1, μ] * G) ![1, u * μ] := fun ⟨c, c0, e⟩ =>
  ⟨c, c0, by rw [e]; exact funext (Fin.forall_fin_two.2 ⟨by simp, by simp; ring⟩)⟩
theorem signIdentity_2 (hs : ∀ z ∈ k, v z ≤ 1 → v (s z - z) ≤ ρ) (ackBound_4 : 0 ≤ ρ) {G : Fin 2 → Q} (h : subringMvPolynomial_3 k G) {i j : Fin 2} (le : v (G j) ≤ v (G i)) :
    v (G i * s (G j) - G j * s (G i)) ≤ ρ * (dNotMemAdjoin v G * dNotMemAdjoin v (s ∘ G)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul (leCiSupFiniteRangeLe G i) (leCiSupFiniteRangeLe (s ∘ G) i) (v.nonneg _) ((v.nonneg _).trans (leCiSupFiniteRangeLe G i))) ackBound_4)
  by_cases z : G i = 0
  · simp [z]
  have e : G i * s (G j) - G j * s (G i) = (s (G j / G i) - G j / G i) * (G i * s (G i)) := by
    have := (map_ne_zero s).2 z
    rw [map_div₀]
    field_simp
  rw [e, map_mul, map_mul]
  exact mul_le_mul_of_nonneg_right (hs _ (totalDegreeEqAeval h j i) (by rw [map_div₀]; exact div_le_one_of_le₀ le (v.nonneg _))) (mul_nonneg (v.nonneg _) (v.nonneg _))
theorem signIdentity (sumLeMul : IsNonarchimedean v) (hs : ∀ z ∈ k, v z ≤ 1 → v (s z - z) < 1) {G G' : Fin 2 → Q} {u ζ : Q} (h : IdealIndRenameBindData G ![1, u]) (h' : IdealIndRenameBindData G' ![1, ζ * u])
    (m : ζ * u ∈ k) (u1 : v u = 1) (z1Impl : v ζ = 1) (z2Impl : 1 ≤ v (ζ - 1)) : G ≠ 0 ∧ s ∘ G' ≠ 0 ∧ ¬ CoreCondition v G (s ∘ G') := by
  obtain ⟨c, c0, rfl⟩ := h
  obtain ⟨d, d0, rfl⟩ := h'
  have w1Impl : v (ζ * u) = 1 := by rw [map_mul, u1, z1Impl, mul_one]
  have a := hs _ m w1Impl.le
  have a1 : v (s (ζ * u)) ≤ 1 := by
    have := sumLeMul (s (ζ * u) - ζ * u) (ζ * u)
    rw [sub_add_cancel] at this
    exact this.trans (max_le a.le w1Impl.le)
  have a2 : 1 ≤ v (s (ζ * u) - u) := not_lt.1 fun q => by
    have := sumLeMul (s (ζ * u) - u) (-(s (ζ * u) - ζ * u))
    rw [v.map_neg, show s (ζ * u) - u + -(s (ζ * u) - ζ * u) = (ζ - 1) * u by ring, map_mul, u1, mul_one] at this
    exact (z2Impl.trans this).not_gt (max_lt q a)
  refine ⟨fun z => c0 (by simpa using congrFun z 0), fun z => d0 (by simpa using congrFun z 0), fun q => (q 0 1).not_ge ?_⟩
  have n1 : dNotMemAdjoin v (c • ![1, u]) ≤ v c := ciSup_le (Fin.forall_fin_two.2 ⟨by simp, by simp [u1]⟩)
  have n2Impl : dNotMemAdjoin v (s ∘ (d • ![1, ζ * u])) ≤ v (s d) := ciSup_le (Fin.forall_fin_two.2 ⟨by simp, show v (s (d * (ζ * u))) ≤ _ by
    rw [map_mul s d, map_mul]
    exact mul_le_of_le_one_right (v.nonneg _) a1⟩)
  refine (mul_le_mul n1 n2Impl ((v.nonneg _).trans (leCiSupFiniteRangeLe _ 0)) (v.nonneg _)).trans ?_
  show _ ≤ v (c * 1 * s (d * (ζ * u)) - c * u * s (d * 1))
  rw [show c * 1 * s (d * (ζ * u)) - c * u * s (d * 1) = c * s d * (s (ζ * u) - u) by rw [map_mul s d, mul_one d]; ring, map_mul, map_mul]
  exact le_mul_of_one_le_right (mul_nonneg (v.nonneg _) (v.nonneg _)) a2
theorem mvPolynomialIdentity (sumLeMul : IsNonarchimedean v) {p l : ℕ} (pp : p.Prime) (pl : l.Prime) (ne : p ≠ l) (vp : v p < 1) {ζ : Q} (h : IsPrimitiveRoot ζ l) : v ζ = 1 ∧ 1 ≤ v (ζ - 1) := by
  have z1Impl : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg ζ) pl.ne_zero).1 (by rw [← map_pow, h.pow_eq_one, map_one])
  refine ⟨z1Impl, not_lt.1 fun q => ?_⟩
  have ad : ∀ a b c, v a < 1 → v b < 1 → c = a + b → v c < 1 := fun a b c x y e => e ▸ (sumLeMul a b).trans_lt (max_lt x y)
  have h1 : ∀ n : ℕ, v (ζ ^ n - 1) < 1 ∧ v (∑ i ∈ Finset.range n, ζ ^ i - n) < 1 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => exact ⟨ad (ζ * (ζ ^ n - 1)) _ _ (by rw [map_mul, z1Impl, one_mul]; exact ih.1) q (by ring), ad _ _ _ ih.2 ih.1 (by rw [Finset.sum_range_succ]; push_cast; ring)⟩
  have h2 := (h1 l).2
  rw [h.geom_sum_eq_zero pl.one_lt, zero_sub, v.map_neg] at h2
  have i : ∀ y, v y < 1 → ∀ a : ℤ, v (a * y) < 1 := fun y h a => by
    induction a using Int.induction_on with
    | zero => simp
    | succ n ih => exact ad _ _ _ ih h (by push_cast; ring)
    | pred n ih => exact ad _ (-y) _ ih (by rwa [v.map_neg]) (by push_cast; ring)
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes pp pl).2 ne)
  exact (ad _ _ 1 (i _ vp a) (i _ h2 b) (by exact_mod_cast e.symm)).ne (map_one v)
theorem logPos_2 {r n M N : ℕ} (tendstoGtAtTop : 0 < r) (hN : n * (2 * M + 1) ≤ N) (j : Fin r → Fin n) (m : Fin r → ℤ) :
    r ≤ 2 * (Finset.univ.filter fun i => (M : ℤ) < |m i|).card ∨ ∃ (j₀ : Fin n) (m₀ : ℤ) (I : Finset (Fin r)), (∀ i ∈ I, j i = j₀ ∧ m i = m₀) ∧ r ≤ 2 * N * I.card := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image (Finset.univ ×ˢ Finset.Icc (-M : ℤ) M) (fun b => ((Finset.univ.filter fun i => ¬ (M : ℤ) < |m i|).filter fun i => (j i, m i) = b).card)
    ⟨(j ⟨0, tendstoGtAtTop⟩, 0), by simp⟩
  have h1 := Finset.card_le_mul_card_image_of_maps_to (s := Finset.univ.filter fun i => ¬ (M : ℤ) < |m i|) (f := fun i => (j i, m i)) (fun i h => Finset.mem_product.2
    ⟨Finset.mem_univ _, Finset.mem_Icc.2 (abs_le.1 (not_lt.1 (Finset.mem_filter.1 h).2))⟩) _ hb
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i => (M : ℤ) < |m i|
  rw [Finset.card_product, Int.card_Icc, show ((M : ℤ) + 1 - -M).toNat = 2 * M + 1 by omega, Finset.card_fin] at h1
  rw [Finset.card_fin] at h2
  have h3 := h1.trans (Nat.mul_le_mul_left _ hN)
  refine (le_or_gt _ _).imp_right fun h => ⟨b.1, b.2, _, fun i h => Prod.ext_iff.1 (Finset.mem_filter.1 h).2, le_trans ?_ ((Nat.mul_le_mul_left 2 h3).trans_eq (by ring))⟩
  omega
theorem detLog {p l n r r' a M N D : ℕ} {Δ : ℝ} (pp : p.Prime) (pl : l.Prime) (ne : p ≠ l) (sumLeMul : IsNonarchimedean v) (vp : v p = (p : ℝ)⁻¹)
    (hs : ∀ z ∈ k, v z ≤ 1 → v (s z - z) < 1) (hF : ∀ z ∈ k, z ∈ F ∧ s z ∈ F) (d : ∀ z ∈ F, v z < 1 → v z ^ D ≤ (p : ℝ)⁻¹)
    (hPowIdentity_18 : ∃ π ∈ k, π ≠ 0 ∧ v π < 1 ∧ ∀ z ∈ k, z ≠ 0 → ∃ n : ℤ, v z = v π ^ n) (inlInr_6 : ∃ π ∈ F, π ≠ 0 ∧ v π < 1 ∧ ∀ z ∈ F, z ≠ 0 → ∃ n : ℤ, v z = v π ^ n)
    (α β γ : Fin n → Fin r → Fin 2 → Q) (oβ : ∀ j i, subringMvPolynomial_3 k (β j i)) (lexInProof_2 : ∀ j i, subringMvPolynomial_3 k (γ j i)) {j : Fin r → Fin n} {c ζ : Fin r → Q}
    (hc : ∀ i, c i ∈ k ∧ c i ≠ 0 ∧ IsPrimitiveRoot (ζ i) l ∧ IdealIndRenameBindData (α (j i) i) ![1, c i] ∧ IdealIndRenameBindData (β (j i) i) ![1, ζ i * c i])
    (tendstoGtAtTop : 0 < r) (hN : n * (2 * M + 1) ≤ N) (hr : 4 * N * r ≤ (4 * N + 1) * r')
    (lex : ∀ j (μ : Fin 2 → Q) ϖ (I : Finset (Fin r)), ϖ ≠ 0 → v ϖ < 1 → (∀ i, v ((μ * γ j i) 0 * s ((μ * γ j i) 1) - (μ * γ j i) 1 * s ((μ * γ j i) 0)) ≤
      v ϖ * (dNotMemAdjoin v (μ * γ j i) * dNotMemAdjoin v (s ∘ (μ * γ j i)))) → (∀ i ∈ I, μ * α j i ≠ 0 ∧ s ∘ (μ * β j i) ≠ 0 ∧ ¬ CoreCondition v (μ * α j i) (s ∘ (μ * β j i))) →
      a * ((I.card : ℝ) + r' - r) * -Real.log (v ϖ) ≤ Δ) :
    r * M * Real.log p ≤ 2 * D * ∑ i, |Real.log (v (c i))| ∨ a * r * Real.log p ≤ 4 * N * D * Δ := by
  obtain ⟨π, hMapNatCastIff, hAlgebraMapNeZero_2, isUnitInProof_122, hπ⟩ := hPowIdentity_18
  obtain ⟨ϖ, hInlInr_11, valuedInProof, hPowDistinctFinrankBound, hϖ⟩ := inlInr_6
  have logLeNatAbs : ∀ z ∈ F, z ≠ 0 → v z < 1 → Real.log p ≤ D * -Real.log (v z) ∧ 0 ≤ -Real.log (v z) := fun z m z0 z1Impl => by
    have := Real.log_le_log (pow_pos (v.pos z0) D) (d z m z1Impl)
    rw [Real.log_pow, Real.log_inv] at this
    exact ⟨by linarith, neg_nonneg.2 (Real.log_nonpos (v.nonneg z) z1Impl.le)⟩
  choose m hm using fun i => hπ _ (hc i).1 (hc i).2.1
  refine (logPos_2 tendstoGtAtTop hN j m).imp (fun h => ?_) fun ⟨j₀, m₀, I, hI, h⟩ => ?_
  · obtain ⟨l1, analyticAtInProof⟩ := logLeNatAbs π (hF π hMapNatCastIff).1 hAlgebraMapNeZero_2 isUnitInProof_122
    have h1 := (Finset.card_nsmul_le_sum (Finset.univ.filter fun i => (M : ℤ) < |m i|) (fun i => |Real.log (v (c i))|) (M * -Real.log (v π)) fun i hi => by
      rw [hm, Real.log_zpow, abs_mul, abs_of_nonpos (neg_nonneg.1 analyticAtInProof)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_filter.1 hi).2.le) analyticAtInProof).trans (Finset.sum_le_univ_sum_of_nonneg fun i => abs_nonneg _)
    rw [nsmul_eq_mul] at h1
    have h2 : (r : ℝ) ≤ 2 * (Finset.univ.filter fun i => (M : ℤ) < |m i|).card := by exact_mod_cast h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
    exact (mul_le_mul (mul_le_mul_of_nonneg_right h2 M.cast_nonneg) l1 (Real.log_natCast_nonneg p) (by positivity)).trans_eq (by ring)
  · obtain ⟨l1, analyticAtInProof⟩ := logLeNatAbs ϖ hInlInr_11 valuedInProof hPowDistinctFinrankBound
    have hSubalgebraEqForallFinTwo : subalgebraInProof k ![1, π ^ (-m₀)] := Fin.forall_fin_two.2 ⟨one_mem k, zpow_mem hMapNatCastIff _⟩
    have hs' : ∀ z ∈ k, v z ≤ 1 → v (s z - z) ≤ v ϖ := fun z idealMvPolynomial z1Impl => by
      by_cases e : s z - z = 0
      · rw [e, map_zero]
        exact v.nonneg _
      obtain ⟨e, he⟩ := hϖ _ (sub_mem (hF z idealMvPolynomial).2 (hF z idealMvPolynomial).1) e
      have := hs z idealMvPolynomial z1Impl
      rw [he] at this ⊢
      exact (zpow_le_zpow_right_of_le_one₀ (v.pos valuedInProof) hPowDistinctFinrankBound.le ((zpow_lt_one_iff_right_of_lt_one₀ (v.pos valuedInProof) hPowDistinctFinrankBound).1 this)).trans_eq (zpow_one _)
    have h1 := lex j₀ ![1, π ^ (-m₀)] ϖ I valuedInProof hPowDistinctFinrankBound (fun i => (le_total _ _).elim (signIdentity_2 hs' (v.nonneg _) (primeMemOrMem hSubalgebraEqForallFinTwo (lexInProof_2 j₀ i))) fun le => by
      rw [v.map_sub]; exact signIdentity_2 hs' (v.nonneg _) (primeMemOrMem hSubalgebraEqForallFinTwo (lexInProof_2 j₀ i)) le) fun i hi => by
      obtain ⟨rfl, rfl⟩ := hI i hi
      have p2 := forallFinTwoSignIdentityMap (π ^ (-m i)) (hc i).2.2.2.2
      rw [mul_assoc] at p2
      have u := mvPolynomialIdentity sumLeMul pp pl ne (vp.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast pp.one_lt))) (hc i).2.2.1
      exact signIdentity sumLeMul hs (forallFinTwoSignIdentityMap _ (hc i).2.2.2.1) p2 (existsTotalDegree (primeMemOrMem hSubalgebraEqForallFinTwo (oβ _ i)) p2) (by rw [map_mul, map_zpow₀, hm, ← zpow_add₀ (v.pos hAlgebraMapNeZero_2).ne', add_neg_cancel, zpow_zero]) u.1 u.2
    have h2 : r + 4 * N * r ≤ 4 * N * (I.card + r') := by
      rcases le_total r r' with q | q
      · nlinarith [Nat.mul_le_mul_left (4 * N) q]
      · nlinarith
    have h3 : (r : ℝ) ≤ 4 * N * ((I.card : ℝ) + r' - r) := by
      have : (r : ℝ) + 4 * N * r ≤ 4 * N * (I.card + r') := by exact_mod_cast h2
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h3 a.cast_nonneg) l1 (Real.log_natCast_nonneg p) (mul_nonneg a.cast_nonneg (r.cast_nonneg.trans h3))).trans_eq (by ring)

theorem sMemEval {P : Finset ℕ} {e Δ : ℕ → ℝ} {l r X Z : ℕ} {U : ℝ} (tendstoGtAtTop : 0 < r) (xNeZeroIsHomogeneousXNotMem : 65536 ≤ X) (naturalInProof_3 : l ≤ X) (SubalgebraAddBoundMatrixIdentityData : 0 < Z) (ZX : Z ≤ X) (ratFunc_23 : (X : ℝ) ^ 3 ≤ U)
    (hP : U / Z ≤ ∑ p ∈ P, Real.log p) (h : ∀ p ∈ P, p ≠ l → r * (X ^ 7 : ℕ) * Real.log p ≤ 2 * (X ^ 2 : ℕ) * e p ∨ (X ^ 84 : ℕ) * r * Real.log p ≤ 4 * (X ^ 11 : ℕ) * (X ^ 2 : ℕ) * Δ p)
    (he : ∀ P' ⊆ P, ∑ p ∈ P', e p ≤ r * (2 * X ^ 2 * (X * (3 * U)))) (hΔ : ∀ P' ⊆ P, ∑ p ∈ P', Δ p ≤ 2 * (X ^ 2 * (r * (5 * X ^ 67 * U)))) : False := by
  classical
  have x0 : (65536 : ℝ) ≤ X := by exact_mod_cast xNeZeroIsHomogeneousXNotMem
  have x1 : (0 : ℝ) < X := by linarith
  have r1 : (0 : ℝ) < r := Nat.cast_pos.2 tendstoGtAtTop
  have U0Impl : 0 < U := (pow_pos x1 3).trans_le ratFunc_23
  push_cast at h
  obtain ⟨A, B, a, b, s⟩ : ∃ A B : ℝ, r * X ^ 7 * A ≤ 2 * X ^ 2 * (r * (2 * X ^ 2 * (X * (3 * U)))) ∧ X ^ 84 * r * B ≤ 4 * X ^ 11 * X ^ 2 * (2 * (X ^ 2 * (r * (5 * X ^ 67 * U)))) ∧
      ∑ p ∈ P.erase l, Real.log p = A + B := by
    refine ⟨_, _, le_trans ?_ (mul_le_mul_of_nonneg_left (he _ ((Finset.filter_subset (fun p : ℕ => r * (X : ℝ) ^ 7 * Real.log p ≤ 2 * X ^ 2 * e p) _).trans (P.erase_subset l))) (by positivity)),
      le_trans ?_ (mul_le_mul_of_nonneg_left (hΔ _ ((Finset.filter_subset (fun p : ℕ => ¬ r * (X : ℝ) ^ 7 * Real.log p ≤ 2 * X ^ 2 * e p) _).trans (P.erase_subset l))) (by positivity)),
      (Finset.sum_filter_add_sum_filter_not _ (fun p : ℕ => r * (X : ℝ) ^ 7 * Real.log p ≤ 2 * X ^ 2 * e p) _).symm⟩ <;> rw [Finset.mul_sum, Finset.mul_sum]
    · exact Finset.sum_le_sum fun p m => (Finset.mem_filter.1 m).2
    · exact Finset.sum_le_sum fun p m => (h p (Finset.mem_of_mem_erase (Finset.mem_filter.1 m).1) (Finset.ne_of_mem_erase (Finset.mem_filter.1 m).1)).resolve_left (Finset.mem_filter.1 m).2
  have a' : X ^ 2 * A ≤ 12 * U := le_of_mul_le_mul_left (a := (r : ℝ) * X ^ 5) (by linarith) (by positivity)
  have b' : X ^ 2 * B ≤ 40 * U := le_of_mul_le_mul_left (a := (r : ℝ) * X ^ 82) (by linarith) (by positivity)
  have c : ∑ p ∈ P, Real.log p ≤ X + (A + B) := by
    rw [← s]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_erase_subset l P) fun p _ _ => Real.log_natCast_nonneg p).trans ?_
    rw [Finset.sum_insert (P.notMem_erase l)]
    exact add_le_add ((Real.log_le_self l.cast_nonneg).trans (Nat.cast_le.2 naturalInProof_3)) le_rfl
  have d := (div_le_iff₀ x1).1 ((div_le_div_of_nonneg_left U0Impl.le (Nat.cast_pos.2 SubalgebraAddBoundMatrixIdentityData) (Nat.cast_le.2 ZX)).trans (hP.trans c))
  nlinarith [mul_le_mul_of_nonneg_right d x1.le, mul_le_mul_of_nonneg_right x0 U0Impl.le]
theorem subMembershipLeAck {C E Z n : ℕ} (C0 : 65536 ≤ C) (mulIdentityNatAbs_2 : n ≤ C) (hE : (C ^ C ^ C ^ C ^ C).factorial ≤ E) (CardCondition_7 : 3 ≤ Z) : ∃ ν, Z * C ≤ 2 ^ ν ∧ (2 ^ ν) ^ (198 + 398 * (n * n)) ≤ Z ^ E := by
  obtain ⟨ν, h1, h2⟩ := exists_nat_pow_near (x := Z * C) (y := 2) (Nat.mul_pos (by omega) (by omega)) one_lt_two
  have c0 : C ≠ 0 := by omega
  have e : C ^ 5 ≤ E := ((Nat.pow_le_pow_right (by omega) (le_trans (by omega) (Nat.le_self_pow (pow_ne_zero _ c0) C))).trans (Nat.self_le_factorial _)).trans hE
  have b : 2 ^ (ν + 1) ≤ Z ^ (C + 2) := by
    rw [pow_succ, pow_succ, pow_succ']
    exact Nat.mul_le_mul (h1.trans (Nat.mul_le_mul_left _ (Nat.lt_pow_self (by omega)).le)) (by omega)
  refine ⟨ν + 1, h2.le, (Nat.pow_le_pow_left b _).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (le_trans ?_ e)))⟩
  have h3 := Nat.mul_le_mul mulIdentityNatAbs_2 mulIdentityNatAbs_2
  have h4 := Nat.mul_le_mul_right (C * C) C0
  have h5 := Nat.mul_le_mul C0 C0
  exact (Nat.mul_le_mul (show C + 2 ≤ C * C by nlinarith) (show 198 + 398 * (n * n) ≤ C * (C * C) by omega)).trans_eq (by ring)
theorem logBound_20 {X ν C l n : ℕ} (e : X = 2 ^ ν) (xNeZeroIsHomogeneousXNotMem : 65536 ≤ X) (ToRCondition : C + 1 ≤ X) (naturalInProof_3 : l ≤ X) (toExtInProof : n ≤ X) : (198 * ν * (n * n) + 1) * (4 * X ^ 11) * (X ^ 18 * (2 * l)) ≤ X ^ 66 ∧
    C * X ^ 66 + X ^ 66 * X ^ 66 + 1 ≤ X ^ 198 ∧ (X ^ 198) ^ (n * n) < 2 ^ (198 * ν * (n * n) + 1) ∧ 2 ^ (33 * ν) = X ^ 33 ∧ 4 ^ (33 * ν) = X ^ 66 ∧ 4 * X ^ 198 + 1 ≤ X ^ 199 ∧
    X ^ 3 * (2 * X ^ 7 + 1) ≤ X ^ 11 := by
  have x0 : 0 < X := by omega
  have hLtPowSelfIdentity : ν ≤ X := e ▸ (Nat.lt_pow_self one_lt_two).le
  have up : ∀ c m, c < 65536 → c * X ^ m + 1 ≤ X ^ (m + 1) := fun c m h => by nlinarith [pow_succ X m, pow_pos x0 m, Nat.mul_le_mul_left (X ^ m) (show c + 1 ≤ X by omega)]
  refine ⟨?_, ?_, ?_, by rw [e, ← pow_mul, mul_comm], by rw [e, ← pow_mul, show 4 = 2 ^ 2 from rfl, ← pow_mul]; congr 1; ring, up 4 _ (by norm_num),
    (Nat.mul_le_mul_left _ (up 2 7 (by norm_num))).trans_eq (by ring)⟩
  · calc _ ≤ (198 * X * (X * X) + 1) * (X * X ^ 11) * (X ^ 18 * (X * X)) := by gcongr <;> omega
      _ = (198 * X ^ 3 + 1) * X ^ 32 := by ring
      _ ≤ X ^ 4 * X ^ 32 := Nat.mul_le_mul_right _ (up 198 3 (by norm_num))
      _ ≤ _ := (pow_add _ _ _).ge.trans (Nat.pow_le_pow_right x0 (by norm_num))
  · have := Nat.mul_le_mul_right (X ^ 66) ((Nat.le_succ C).trans (ToRCondition.trans (Nat.le_self_pow (n := 66) (by norm_num) X)))
    exact (show _ ≤ 2 * X ^ 132 + 1 by rw [show X ^ 132 = X ^ 66 * X ^ 66 by ring]; omega).trans ((up 2 _ (by norm_num)).trans (Nat.pow_le_pow_right x0 (by norm_num)))
  · rw [e, ← pow_mul, ← pow_mul]
    exact Nat.pow_lt_pow_right one_lt_two (by nlinarith)

variable {Z Z' T G : Type} {e e' : ℕ} {y : Z → ι → Q} {x : ι → Q} {x' : κ → Q}
theorem mulMemMulNeZeroMap : subringMvPolynomial_3 k x → subringMvPolynomial_3 k x' → subringMvPolynomial_3 k (evalEqSum x x') := fun ⟨y, h, c, c0, e⟩ ⟨y', h', c', hValueNonneg_32, e'⟩ =>
  ⟨evalEqSum y y', fun _ => mul_mem (h _) (h' _), c * c', mul_ne_zero c0 hValueNonneg_32, by rw [e, e']; exact funext fun _ => mul_mul_mul_comm _ _ _ _⟩
theorem prodMemPowNeZeroMap (e : ℕ) : subringMvPolynomial_3 k x → subringMvPolynomial_3 k (optionEquivLeftEqZero e x) := fun ⟨y, h, c, c0, e'⟩ =>
  ⟨optionEquivLeftEqZero e y, fun _ => prod_mem fun _ _ => h _, c ^ e, pow_ne_zero _ c0, by rw [e']; exact funext fun _ => by simp [optionEquivLeftEqZero, Finset.prod_mul_distrib]⟩
theorem mapNeZeroMapMulMap (hF : ∀ z ∈ k, z ∈ F ∧ s z ∈ F) : subringMvPolynomial_3 k x → subringMvPolynomial_3 k x' → subringMvPolynomial_3 F (evalEqSum x (s ∘ x')) := fun ⟨y, h, p⟩ ⟨y', h', c, c0, e⟩ => mulMemMulNeZeroMap ⟨y, fun i => (hF _ (h i)).1, p⟩
  ⟨s ∘ y', fun i => (hF _ (h' i)).2, s c, (map_ne_zero s).2 c0, by rw [e]; exact funext fun _ => map_mul s _ _⟩
theorem mulGt_115 {c : Q} (c0 : c ≠ 0) (j : κ → ι) : subringMvPolynomial_3 k x → subringMvPolynomial_3 k fun l => c * x (j l) := fun ⟨y, h, d, d0, e⟩ =>
  ⟨y ∘ j, fun _ => h _, c * d, mul_ne_zero c0 d0, by rw [e]; exact funext fun _ => (mul_assoc _ _ _).symm⟩
theorem valueNeZero_171 (e : ℕ) (h : x ≠ 0) : optionEquivLeftEqZero e x ≠ 0 := (Function.ne_iff.1 h).elim fun i n z => Finset.prod_ne_zero_iff.2 (fun _ _ => n) (congrFun z fun _ => i)
theorem kerRange (φ : Z' → Z) : submoduleInProof_419 e (fun z => y (φ z)) = (submoduleInProof_419 e y).map (LinearMap.funLeft Q Q φ) := by
  rw [submoduleInProof_419, submoduleInProof_419, Submodule.map_span, ← Set.range_comp]
  rfl
theorem mulEqSubmodule {f g : Z → Q} (a : f ∈ submoduleInProof_419 e y) (b : g ∈ submoduleInProof_419 e' y) : f * g ∈ submoduleInProof_419 (e + e') y := by
  have := Submodule.mul_mem_mul a b
  rw [submoduleInProof_419, submoduleInProof_419, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨u, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
  exact ⟨Fin.append u w, funext fun z => by simp [optionEquivLeftEqZero, Fin.prod_univ_add]⟩
theorem prodDistinct (g : Fin e → Z → Q) (h : ∀ i, g i ∈ submoduleInProof_419 2 y) : ∏ i, g i ∈ submoduleInProof_419 (2 * e) y := by
  induction e with
  | zero => exact Submodule.subset_span ⟨![], funext fun z => by simp [optionEquivLeftEqZero]⟩
  | succ e ih => rw [Fin.prod_univ_castSucc]; exact mulEqSubmodule (ih _ fun i => h _) (h _)
variable [Fintype ι] [Fintype κ]
theorem sumMemMulMemMap {A : Matrix κ ι Q} (m : ∀ i, subalgebraInProof k (A i)) : subringMvPolynomial_3 k x → subringMvPolynomial_3 k (A *ᵥ x) := fun ⟨y, h, c, c0, e⟩ =>
  ⟨A *ᵥ y, fun i => sum_mem fun j _ => mul_mem (m i j) (h j), c, c0, by rw [e, mulVec_smul]⟩
theorem sumIdentity_5 {f : Z → Q} (c : κ → Q) (g : κ → Z → Q) (h : ∀ j, g j ∈ submoduleInProof_419 e y) (e1 : ∀ z, f z = ∑ j, c j * g j z) : f ∈ submoduleInProof_419 e y :=
  (show ∑ j, c j • g j = f from funext fun z => by simp [e1]) ▸ sum_mem fun j _ => Submodule.smul_mem _ _ (h j)
theorem existsSubring_4 {f : Z → Q} (h : f ∈ submoduleInProof_419 e y) : ∃ p : subringInProof_4 e ι, ∀ z, f z = p ⬝ᵥ optionEquivLeftEqZero e (y z) := ((Submodule.mem_span_range_iff_exists_fun Q).1 h).imp fun p e z => by
  simp [← e, dotProduct]
theorem submoduleSpanOfFiniteLe {A B : Set Z} (h : A ⊆ B) : finrankLeMinpoly e y A ≤ finrankLeMinpoly e y B := by
  have : Module.Finite Q (submoduleInProof_419 e fun z : B => y z) := .span_of_finite _ (Set.finite_range _)
  exact (congrArg (fun U : Submodule Q (A → Q) => Module.finrank Q U) (kerRange (y := fun z : B => y z) (Set.inclusion h))).trans_le (Submodule.finrank_map_le _ _)
theorem mulLeAdd (hk : YPairCondition) {x' : ι → Q} (n : x ≠ 0) (n' : x' ≠ 0) {c : Q} (c0 : c ≠ 0) (j : κ → _) {H : ℝ} (h : ht x ≤ H) (h' : ht x' ≤ H) :
    ht (fun l => c * evalEqSum (optionEquivLeftEqZero e x) (optionEquivLeftEqZero e' x') (j l)) ≤ (e + e' : ℕ) * H := by
  refine ((hk _ _ (c • evalEqSum (optionEquivLeftEqZero e x) (optionEquivLeftEqZero e' x')) _).2.2.2.2.2.1 fun l => .inr ⟨j l, 1, IsOfFinOrder.one, (one_mul _).symm⟩).trans ?_
  rw [(hk _ ι _ x).2.1 _ ⟨c, c0, rfl⟩, (hk _ _ _ _).2.2.2.1 (valueNeZero_171 e n) (valueNeZero_171 e' n'), (hk _ _ x x).2.2.2.2.1, (hk _ _ x' x).2.2.2.2.1, Nat.cast_add, add_mul]
  gcongr
theorem mulMemSubmodule_40 {x : T → ι → Q} (A : Matrix (Fin 2) (Fin e → ι) Q) (μ : Fin 2 → Q) (i j : Fin 2) :
    (fun w : T × T => (μ * A *ᵥ optionEquivLeftEqZero e (x w.1)) i * (s ∘ (μ * A *ᵥ optionEquivLeftEqZero e (x w.2))) j) ∈ submoduleInProof_419 e (matrixLog x s) :=
  sumIdentity_5 (fun u : (Fin e → ι) × (Fin e → ι) => μ i * A i u.1 * s (μ j * A j u.2)) _ (fun u => Submodule.subset_span ⟨fun n => (u.1 n, u.2 n), rfl⟩) fun w => by
    simp only [Pi.mul_apply, Function.comp_apply, mulVec, dotProduct, Finset.mul_sum, map_sum, Finset.sum_mul, Fintype.sum_prod_type_right, optionEquivLeftEqZero, matrixLog, evalEqSum, map_mul, map_prod,
      Finset.prod_mul_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
variable [AddCommGroup T] [AddCommGroup G]
theorem xMemSpan (canonicalHeights_14 : SubmoduleCardCondition_9) {y : G → ι → Q} {L : matrixInProof_18 ι} (isUnitComap : MatrixAckData y L) (φ : T →+ G) (z : G) {S : Set T} {W : ℕ} (hW : (2 * (2 * e) + 1) ^ Fintype.card ι ≤ W) (p : subringInProof_4 e ι)
    (h : ∀ a ∈ submoduleInProof_6 S W, p ⬝ᵥ optionEquivLeftEqZero e (y (φ a + z)) = 0) : ∀ a ∈ AddSubgroup.closure S, p ⬝ᵥ optionEquivLeftEqZero e (y (φ a + z)) = 0 := fun a m => by
  have c' : MatrixAckData (fun a => y (φ a)) L := ⟨fun _ => isUnitComap.ne _, fun a b => by rw [map_add, map_sub]; exact isUnitComap.add _ _⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (isUnitComap.ne (φ a - z))
  obtain ⟨q, hq⟩ := existsSubring_4 (sumIdentity_5 (y := fun a => y (φ a)) p (fun u => ∏ i, fun a => castGtNeSec L (y (φ a)) (y z) (u i, j)) (fun u => prodDistinct _ fun i =>
    sumIdentity_5 (fun w => L (u i, j) w * optionEquivLeftEqZero 2 (y z) w.2) _ (fun w => Submodule.subset_span ⟨w.1, rfl⟩) fun a => Finset.sum_congr rfl fun w _ => by unfold evalEqSum; ring) fun _ => rfl)
  have k : ∀ a, ∃ c ≠ 0, (fun w => q w.1) ⬝ᵥ evalEqSum (optionEquivLeftEqZero (2 * e) (y (φ a))) (optionEquivLeftEqZero 0 (y (φ a))) = (c * y (φ a - z) j) ^ e * p ⬝ᵥ optionEquivLeftEqZero e (y (φ a + z)) := fun a =>
    (isUnitComap.add (φ a) z).imp fun c h => ⟨h.1, Eq.trans (by simp [dotProduct, evalEqSum, optionEquivLeftEqZero, Fintype.sum_prod_type]) ((hq a).symm.trans (by
      simp only [Finset.prod_apply, h.2, Pi.smul_apply, smul_eq_mul, evalEqSum, dotProduct, optionEquivLeftEqZero, Finset.prod_mul_distrib, Finset.mul_sum, Finset.prod_const, Finset.card_fin]
      exact Finset.sum_congr rfl fun _ _ => by ring))⟩
  obtain ⟨c, c0, e1⟩ := k a
  refine (mul_eq_zero.1 (e1.symm.trans (canonicalHeights_14 ι ι T _ _ L L _ 0 _ S c' c' (fun a ⟨l, h1, h2⟩ => ?_) a m))).resolve_left (pow_ne_zero _ (mul_ne_zero c0 hj))
  obtain ⟨c, -, e2⟩ := k a
  rw [e2, h a ⟨l, h1.trans (by simpa using hW), h2⟩, mul_zero]
theorem detIdentity_2 (k : intermediateFieldAlgebraicNumbers_2) [FiniteDimensional ℚ k] (s : Q ≃+* Q) : ∃ F : intermediateFieldAlgebraicNumbers_2, FiniteDimensional ℚ F ∧ Module.finrank ℚ F ≤ Module.finrank ℚ k ^ 2 ∧ ∀ z ∈ k, z ∈ F ∧ s z ∈ F := by
  have e := (k.equivMap s.toRingHom.toRatAlgHom).toLinearEquiv
  have := e.finiteDimensional
  exact ⟨k ⊔ k.map s.toRingHom.toRatAlgHom, inferInstance, (IntermediateField.finrank_sup_le _ _).trans_eq (by rw [← e.finrank_eq, sq]),
    fun z m => ⟨le_sup_left (a := k) m, le_sup_right (a := k) ⟨z, m, rfl⟩⟩⟩
end CanonicalHeights.P.InsertEraseSubsetZpowLtOneIffRightTheory

open CanonicalHeights CanonicalHeights.P.InsertEraseSubsetZpowLtOneIffRightTheory Matrix in
theorem CanonicalHeights.P.canonicalHeights_27 (canonicalHeights_6 : CanonicalHeights.FactorialAckCondition) (hk : CanonicalHeights.YPairCondition) (ql : CanonicalHeights.IsOfFinAddOrderSubmoduleCondition) (canonicalHeights_14 : CanonicalHeights.SubmoduleCardCondition_9) (proveClosedDistanceConstraints : CanonicalHeights.ValuationSubringCondition_2) (mod : CanonicalHeights.CharZeroCardCondition) (canonicalHeights_12 : CanonicalHeights.SubringMonomialFinrankCondition) (logHeightBound_8 : CanonicalHeights.MatrixFiniteDimensionalCondition) (valueEqZero_11 : CanonicalHeights.FinrankSubmoduleCondition) (canonicalHeightsCardCondition : CanonicalHeights.CardCondition_24)
    (lex : CanonicalHeights.DetCondition_5) (val : CanonicalHeights.FiniteDimensionalFinrankCondition_2) (matrixInProof_26 : CanonicalHeights.MatrixLogAddSubgroupCondition) (injCard : CanonicalHeights.PrimeIsPrimitiveRootCondition_2) (castHomEqIffEq : CanonicalHeights.FiniteDimensionalFinrankCondition_3) : CanonicalHeights.FiniteDimensionalFinrankCondition_4 := by
  classical
  intro ι T D _ _ _ k R β x ξ τ minpolyIdentity k' s l Z b ζ S t U kkImpl fd hZImpl ⟨t0, U1Impl, hS, hU⟩ factorialBound ⟨P, hP, hvImpl⟩ pl lb minpolyIdentityFactorialBound valuationBoundEvalIff_3 rangeLeStar hclImpl
  by_contra b0Impl
  obtain ⟨L, G, eq, starIdentitySubEqAddNeg, -⟩ := mod ι T D k R β x ξ τ minpolyIdentity
  obtain ⟨q1Impl, q2Impl, q3Impl⟩ := ql T _ (canonicalHeights_12 ι T D k R β x ξ τ minpolyIdentity L G eq).1.2
  have subalgebraInProof_26 : ∀ i, subalgebraInProof k' (L i) := fun i j => kkImpl (eq.subalgebraInProof_26 i j)
  obtain ⟨⟨L', isUnitComap⟩, hMatrixExpIdentity⟩ := matrixInProof_26 ι T x L s eq.expIdentity
  replace hMatrixExpIdentity := hMatrixExpIdentity _ (castHomEqIffEq ι T D k R β x ξ τ minpolyIdentity)
  have C0 := canonicalHeights_6.2.1 2 R
  have E3 := (canonicalHeights_6.2.2.1 2 R _ le_rfl).trans (canonicalHeights_6.1 _ 3 R R le_rfl le_rfl)
  have SubPairwiseCondition := canonicalHeights_6.1 3 4 R R (by norm_num) le_rfl
  generalize mapDomainEqDegree 2 R = C at hMatrixExpIdentity C0 E3
  generalize mapDomainEqDegree 3 R = E at hclImpl E3 SubPairwiseCondition
  generalize mapDomainEqDegree 4 R = E' at factorialBound SubPairwiseCondition
  have pairIdentity : 0 < Module.finrank ℚ k' := Module.finrank_pos
  have l2Impl := pl.two_le
  have n1 := minpolyIdentity.le.1
  have cd := Fintype.card_prod ι ι
  obtain ⟨n, Pm, hn, baseVarInProof_4, hE⟩ := injCard ι T x L k' l b ζ eq.expIdentity minpolyIdentity.inj pl b0Impl lb minpolyIdentityFactorialBound valuationBoundEvalIff_3 subalgebraInProof_26 rangeLeStar
  generalize Fintype.card ι = g at n1 cd hn hE
  obtain ⟨ν, h1, h2⟩ := subMembershipLeAck (C := C) (Z := Z) (n := g) (by omega) (by omega) E3 (by omega)
  obtain ⟨X, eXImpl⟩ : ∃ X, X = 2 ^ ν := ⟨_, rfl⟩
  rw [← eXImpl] at h1 h2
  have ToRCondition : 3 * C ≤ X := (Nat.mul_le_mul_right C (by omega)).trans h1
  have ZX : Z ≤ X := (Nat.le_mul_of_pos_right Z (by omega)).trans h1
  have naturalInProof_3 : l * g + 1 ≤ X := lt_of_lt_of_le (Nat.mul_lt_mul'' (by omega) (by omega)) h1
  obtain ⟨m1, prodEqMul, maxLeMaxRightMap, modelInProof, sizeInProof, modelInProof_3, lieInProof_5⟩ := logBound_20 (C := C) (l := l) (n := g) eXImpl (by omega) (by omega) (by omega) (by omega)
  have x0 : 0 < X := by omega
  have finrankEqSubmodule : ∀ m ≤ 198 + 398 * (g * g), (X : ℝ) ^ m * (t + 1) ≤ U := fun m h => le_trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (Nat.pow_le_pow_right x0 h).trans (h2.trans (Nat.pow_le_pow_right (by omega) SubPairwiseCondition))) (by linarith)) factorialBound
  have uniformPoints_5 : ∀ m ≤ 198 + 398 * (g * g), (X : ℝ) ^ m ≤ U := fun m h => (le_mul_of_one_le_right (by positivity) (by linarith)).trans (finrankEqSubmodule m h)
  obtain ⟨W, eW⟩ : ∃ W, W = (X ^ 199) ^ (g * g) := ⟨_, rfl⟩
  obtain ⟨F, submoduleZMod_2, matrixZModEqEval_2, hF⟩ := detIdentity_2 k' s
  replace matrixZModEqEval_2 := matrixZModEqEval_2.trans (Nat.pow_le_pow_left (show _ ≤ X by omega) 2)
  have hFinrankEqBy_21 : Module.finrank ℚ k' ≤ X ^ 2 := le_trans (by omega) (Nat.le_self_pow two_ne_zero X)
  have hAddSubgroupEqBy : ∀ a ∈ submoduleInProof_6 S W, a ∈ AddSubgroup.closure S := by
    rintro _ ⟨l, -, h, rfl⟩
    exact list_sum_mem fun b m => (h b m).elim (fun h => AddSubgroup.subset_closure h) fun h => neg_mem_iff.1 (AddSubgroup.subset_closure h)
  have hAddSubgroupClosure : ∀ a ∈ AddSubgroup.closure (insert b S), subringMvPolynomial_3 k' (x a) := fun a m => by
    have hImpIdentity_3 : subringMvPolynomial_3 k' (x 0) := starIdentitySubEqAddNeg.imp fun _ h => ⟨fun i => kkImpl (h.1 i), h.2⟩
    induction m using AddSubgroup.closure_induction with
    | mem a h => exact h.elim (fun e => e ▸ rangeLeStar) fun h => (hS a h).1
    | zero => exact hImpIdentity_3
    | add a a' _ _ h h' => exact ((proveClosedDistanceConstraints ι T x L eq.expIdentity).2 k' subalgebraInProof_26 a a' h h').1
    | neg a _ h => exact zero_sub a ▸ ((proveClosedDistanceConstraints ι T x L eq.expIdentity).2 k' subalgebraInProof_26 0 a hImpIdentity_3 h).2
  have hh : ∀ a ∈ submoduleInProof_6 S W, ∀ (m : ℕ) w, w = a + m • b → ∀ n ≤ X ^ 33, ht (x (n • w)) ≤ 2 * U ∧ subringMvPolynomial_3 k' (x (n • w)) := by
    rintro a h m _ rfl n hn
    refine ⟨(hU _).trans ?_, hAddSubgroupClosure _ (nsmul_mem (add_mem (AddSubgroup.closure_mono (Set.subset_insert _ _) (hAddSubgroupEqBy a h))
      (nsmul_mem (AddSubgroup.subset_closure (Set.mem_insert _ _)) _)) _)⟩
    rw [← natCast_zsmul, q1Impl, q2Impl a _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨l, pl.pos, lb⟩).nsmul, two_mul, Int.cast_natCast]
    refine add_le_add ((mul_le_mul_of_nonneg_left (q3Impl S W t t0 (fun a h => (hS a h).2) a h) (sq_nonneg _)).trans (le_trans ?_ (finrankEqSubmodule (66 + 398 * (g * g)) (by omega)))) le_rfl
    rw [← mul_assoc]
    exact mul_le_mul (by exact_mod_cast (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 2)).trans_eq (by rw [eW]; ring)) (by linarith) t0 (by positivity)
  have h1Impl : ∀ a ∈ submoduleInProof_6 S W, ∀ (m : ℕ) w, w = a + m • b → ht (x w) ≤ 2 * U ∧ subringMvPolynomial_3 k' (x w) := fun a h m w e => one_nsmul w ▸ hh a h m w e 1 (pow_pos x0 _)
  have yb : ∀ (m : ℕ) c, c = m • b → ∀ w ∈ ringHomEqSupport (submoduleInProof_6 S W) c, ∀ n ≤ X ^ 33, ht (matrixLog x s (n • w)) ≤ 4 * U ∧ subringMvPolynomial_3 F (matrixLog x s (n • w)) := by
    rintro m _ rfl _ ⟨a, h, rfl⟩ n hn
    have a1 := hh a h 0 a (by simp) n hn
    have a2 := hh a h m _ rfl n hn
    refine ⟨((hk _ _ _ _).2.2.2.1 (eq.expIdentity.ne _) fun z => eq.expIdentity.ne _ (funext fun i => (map_eq_zero s).1 (congrFun z i))).trans_le
      ((add_le_add a1.1 (((hk _ ι _ (x 0)).2.2.1 s.toRingHom).trans_le a2.1)).trans_eq (by ring)), mapNeZeroMapMulMap hF a1.2 a2.2⟩
  generalize 198 * ν * (g * g) + 1 = J at m1 maxLeMaxRightMap
  have cardFactorial : ∀ i ≤ J * (4 * X ^ 11), i * (X ^ 18 * (2 * l)) ≤ X ^ 66 ∧ C * X ^ 66 + i * (X ^ 84 * (2 * l)) + 1 ≤ X ^ 198 := fun i h =>
    have a := (Nat.mul_le_mul_right _ h).trans m1
    ⟨a, le_trans (add_le_add (add_le_add le_rfl (le_of_eq_of_le (by ring) (Nat.mul_le_mul_right (X ^ 66) a))) le_rfl) prodEqMul⟩
  obtain ⟨r1, r2⟩ := canonicalHeightsCardCondition _ _ (matrixLog x s) (ringHomEqSupport (submoduleInProof_6 S W) 0) (C * X ^ 66) (X ^ 84 * (2 * l)) (4 * X ^ 11) J isUnitComap.ne ⟨_, 0, ⟨[], Nat.zero_le _, by simp, rfl⟩, rfl⟩
  rw [cd] at r1 r2
  obtain ⟨i, hi, hr⟩ := r2 (by positivity) ((Nat.pow_le_pow_left (cardFactorial _ le_rfl).2 _).trans_lt maxLeMaxRightMap)
  obtain ⟨k1Impl, k2Impl⟩ := cardFactorial (i + 1) hi
  obtain ⟨c, c0, hc⟩ := hMatrixExpIdentity (33 * ν) ((i + 1) * (X ^ 18 * (2 * l))) (C * X ^ 66) (by rw [sizeInProof])
  rw [modelInProof, sizeInProof, show (i + 1) * (X ^ 18 * (2 * l)) * X ^ 66 + C * X ^ 66 = C * X ^ 66 + i * (X ^ 84 * (2 * l)) + X ^ 84 * (2 * l) by ring] at hc
  rw [add_one_mul, ← add_assoc] at k2Impl
  have k3 : (i + 1) * (X ^ 18 * (2 * l)) + C * X ^ 66 ≤ X ^ 67 := (add_le_add k1Impl le_rfl).trans (by rw [← one_add_mul, pow_succ' X 66]; exact Nat.mul_le_mul_right _ (by omega))
  generalize C * X ^ 66 + i * (X ^ 84 * (2 * l)) = K at hr hc k2Impl
  generalize (i + 1) * (X ^ 18 * (2 * l)) = a₁ at hc k3
  generalize C * X ^ 66 = b₁ at hc k3
  have valuationBound_4 : ∀ d d', rowInProof_2 (K + X ^ 84 * (2 * l)) (matrixLog x s) (ringHomEqSupport (AddSubgroup.closure S) d) = rowInProof_2 (K + X ^ 84 * (2 * l)) (matrixLog x s) (ringHomEqSupport (AddSubgroup.closure S) d') →
      ∀ f ∈ submoduleInProof_419 (K + X ^ 84 * (2 * l)) (matrixLog x s), (∀ z ∈ ringHomEqSupport (submoduleInProof_6 S W) d, f z = 0) → ∀ z ∈ ringHomEqSupport (submoduleInProof_6 S W) d', f z = 0 := by
    rintro d d' e f hf h _ ⟨a, m, rfl⟩
    obtain ⟨p, hp⟩ := existsSubring_4 hf
    have ad : ∀ a, (AddMonoidHom.id T).prod (.id T) a + (0, d) = (a, a + d) := fun a => Prod.ext (add_zero a) rfl
    refine (hp _).trans (e.ge (fun q h => h _ ⟨a, hAddSubgroupEqBy a m, rfl⟩) p ?_)
    rintro _ ⟨a', m', rfl⟩
    have := xMemSpan canonicalHeights_14 isUnitComap ((AddMonoidHom.id T).prod (.id T)) (0, d) (W := W) (by rw [cd, eW]; exact Nat.pow_le_pow_left (by omega) _) p
      (fun a m => by rw [ad, ← hp]; exact h _ ⟨a, m, rfl⟩) a' m'
    rwa [ad] at this
  have e0 := hclImpl (K + X ^ 84 * (2 * l)) (((Nat.le_succ _).trans k2Impl).trans ((Nat.pow_le_pow_right x0 (Nat.le_add_right _ _)).trans h2))
  obtain ⟨r, j, z, z', erImpl, hz, d1, d2, sp⟩ := valueEqZero_11 _ _ (fun J z => c z * row (matrixLog x s) (X ^ 33) a₁ b₁ z J) (ringHomEqSupport (submoduleInProof_6 S W) b) (ringHomEqSupport (submoduleInProof_6 S W) 0) fun p =>
    have m := sumIdentity_5 p _ (fun J => hc.le (Submodule.subset_span ⟨J, rfl⟩)) fun _ => rfl
    ⟨valuationBound_4 _ _ e0 _ m, valuationBound_4 _ _ e0.symm _ m⟩
  replace erImpl : r = finrankLeMinpoly (K + X ^ 84 * (2 * l)) (matrixLog x s) (ringHomEqSupport (submoduleInProof_6 S W) 0) := erImpl.trans (by
    rw [finrankLeMinpoly, kerRange (y := matrixLog x s) Subtype.val, ← hc, Submodule.map_span, ← Set.range_comp]; rfl)
  obtain ⟨tendstoGtAtTop, -, addBound⟩ := r1 (K + X ^ 84 * (2 * l))
  rw [← erImpl] at tendstoGtAtTop addBound hr
  have mulMemToSubmodule : Real.log r ≤ U := (Real.log_le_self r.cast_nonneg).trans (le_trans
    (by exact_mod_cast addBound.trans ((Nat.pow_le_pow_left k2Impl _).trans_eq (pow_mul _ _ _).symm)) (uniformPoints_5 (198 * (g * g)) (by omega)))
  have : Nonempty AlgebraicNumbersAddMonoidEndData := ⟨AbsoluteValue.trivial⟩
  choose! v s' v1 v2 v3 using hvImpl
  have hRowGt : ∀ (m : ℕ) d, d = m • b → ∀ z : Fin r → T × T, (∀ i, z i ∈ ringHomEqSupport (submoduleInProof_6 S W) d) → (of fun i l => c (z i) * row (matrixLog x s) (X ^ 33) a₁ b₁ (z i) (j l)).det ≠ 0 → ∀ P' ⊆ P,
      ∑ p ∈ P', logDet (v p) (of fun i l => c (z i) * row (matrixLog x s) (X ^ 33) a₁ b₁ (z i) (j l)) ≤ X ^ 2 * (r * (5 * X ^ 67 * U)) := fun m d e z hz dt P' constantCoeffEqAdd => by
    have a1 := fun i => yb m d e _ (hz i) _ le_rfl
    have a2 := fun i => yb m d e _ (hz i) 1 (pow_pos x0 _)
    simp only [one_nsmul] at a2
    refine ((logHeightBound_8 F r (X ^ 2) _ submoduleZMod_2 matrixZModEqEval_2 dt fun i => mulGt_115 (c0 _) j (mulMemMulNeZeroMap (prodMemPowNeZeroMap _ (a1 i).2) (prodMemPowNeZeroMap _ (a2 i).2))).1 P' v fun p m => v1 p (constantCoeffEqAdd m)).trans ?_
    have a3 := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => (mulLeAdd hk (isUnitComap.ne _) (isUnitComap.ne _) (c0 (z i)) j (a1 i).1 (a2 i).1).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 k3) (by linarith))
    rw [Finset.card_fin, nsmul_eq_mul, Nat.cast_pow] at a3
    rw [Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left ((add_le_add a3 (mul_le_mul_of_nonneg_left (mulMemToSubmodule.trans (le_mul_of_one_le_left (by linarith)
      (one_le_pow₀ (n := 67) (Nat.one_le_cast.2 x0)))) r.cast_nonneg)).trans_eq (by ring)) (by positivity)
  have b1Impl := hRowGt 1 b (one_nsmul b).symm z (fun i => (hz i).1) d1
  have b2Impl := hRowGt 0 0 (zero_nsmul b).symm z' (fun i => (hz i).2) d2
  choose a ha singleIdentity using fun i => (hz i).1
  choose a' ha' ea' using fun i => (hz i).2
  obtain rfl : (fun i => (a i, a i + b)) = z := funext singleIdentity
  obtain rfl : (fun i => (a' i, a' i)) = z' := funext fun i => (congrArg (Prod.mk (a' i)) (add_zero (a' i)).symm).trans (ea' i)
  choose jjImpl cc lexInProof_3 c1 c2 c3Impl ofNatCond ofNatCond_2 using fun i => hE (a i)
  have hSubGt_3 : ∀ j, ∀ a ∈ submoduleInProof_6 S W, ∀ (m : ℕ) w, w = a + m • b → subringMvPolynomial_3 k' (Pm j *ᵥ optionEquivLeftEqZero (2 * l) (x w)) := fun j a h m w e => sumMemMulMemMap (baseVarInProof_4 j) (prodMemPowNeZeroMap (2 * l) (h1Impl a h m w e).2)
  have matrixInProof_23 : ∀ i, cc i ∈ k' := fun i => existsTotalDegree (hSubGt_3 _ _ (ha i) 0 _ (by simp)) (c3Impl i)
  refine sMemEval (e := fun p => ∑ i, |Real.log (v p (cc i))|) (Δ := fun p => logDet (v p) (of fun i l => c (a i, a i + b) * row (matrixLog x s) (X ^ 33) a₁ b₁ (a i, a i + b) (j l)) +
    logDet (v p) (of fun i l => c (a' i, a' i) * row (matrixLog x s) (X ^ 33) a₁ b₁ (a' i, a' i) (j l))) tendstoGtAtTop (by omega) (show l ≤ X by omega) (by omega) ZX (uniformPoints_5 3 (by omega)) hP (fun p m ne => detLog (s := s) (k := k') (c := cc) (j := jjImpl) (ζ := lexInProof_3) (v1 p m).1 pl ne (v1 p m).2.1 (v1 p m).2.2
    (fun z h h' => by rw [← v3 p m z h]; exact v2 p m z h') hF ((val F _ submoduleZMod_2 matrixZModEqEval_2).1 p _ (v1 p m)).1 ((val k' _ fd hFinrankEqBy_21).1 p _ (v1 p m)).2 ((val F _ submoduleZMod_2 matrixZModEqEval_2).1 p _ (v1 p m)).2
    (fun j i => Pm j *ᵥ optionEquivLeftEqZero _ (x (a i))) (fun j i => Pm j *ᵥ optionEquivLeftEqZero _ (x (a i + b))) (fun j i => Pm j *ᵥ optionEquivLeftEqZero _ (x (a' i))) (fun j i => hSubGt_3 j _ (ha i) 1 _ (by simp))
    (fun j i => hSubGt_3 j _ (ha' i) 0 _ (by simp)) (fun i => ⟨matrixInProof_23 i, c1 i, c2 i, c3Impl i, ofNatCond i⟩) tendstoGtAtTop ((Nat.mul_le_mul_right _ (hn.trans (Nat.pow_le_pow_left naturalInProof_3 3))).trans lieInProof_5)
    (hr.trans (Nat.mul_le_mul_left _ (submoduleSpanOfFiniteLe (Set.subset_union_right (s := ringHomEqSupport (submoduleInProof_6 S W) b))))) fun j₀ μ ϖ I =>
      lex _ _ (matrixLog x s) (ringHomEqSupport (submoduleInProof_6 S W) b ∪ ringHomEqSupport (submoduleInProof_6 S W) 0) p (v p) r K (X ^ 84) (2 * l) (fun l w => c w * row (matrixLog x s) (X ^ 33) a₁ b₁ w (j l))
        (fun i => (a i, a i + b)) (fun i => (a' i, a' i)) (fun w => μ * Pm j₀ *ᵥ optionEquivLeftEqZero _ (x w.1))
        (fun w => s ∘ (μ * Pm j₀ *ᵥ optionEquivLeftEqZero _ (x w.2))) ϖ I (v1 p m) isUnitComap.ne (fun i => ⟨.inl (hz i).1, .inr (hz i).2⟩) d1 d2 (fun f h => sp f (hc.ge h)) (mulMemSubmodule_40 (Pm j₀) μ))
    (fun P' constantCoeffEqAdd => ?_) fun P' constantCoeffEqAdd => Finset.sum_add_distrib.trans_le ((add_le_add (b1Impl P' constantCoeffEqAdd) (b2Impl P' constantCoeffEqAdd)).trans_eq (two_mul _).symm)
  rw [Finset.sum_comm]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => ((val k' _ fd hFinrankEqBy_21).2 _ (matrixInProof_23 i) (c1 i) P' v fun p m => v1 p (constantCoeffEqAdd m)).trans ?_).trans_eq (by rw [Finset.card_fin, nsmul_eq_mul])
  have hLocIdentity_30 : (l : ℝ) * g + 1 ≤ X := by exact_mod_cast naturalInProof_3
  rw [Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left ((ofNatCond_2 i _ fun m => (h1Impl _ (ha i) m _ rfl).1).trans (mul_le_mul (Nat.cast_le.2 (by omega))
    ((add_le_add le_rfl ((pow_le_pow_left₀ (by positivity) hLocIdentity_30 2).trans (uniformPoints_5 2 (by omega)))).trans_eq (by ring)) (by positivity) X.cast_nonneg)) (by positivity)
