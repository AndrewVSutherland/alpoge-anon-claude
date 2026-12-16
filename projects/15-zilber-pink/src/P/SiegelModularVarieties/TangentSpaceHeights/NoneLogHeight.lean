import P.SiegelModularVarieties.TangentSpaceHeights.NatAddGerm
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition
open Matrix Complex SiegelModularVarieties Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
open Height
variable {g r M : ℕ}

theorem prodIdentity_142 {ι : Type} [Fintype ι] (a : ι → ℂ) (e : ι → ℤ) (h : ∑ o, e o = 0) {n : ℂ} (hn : n ≠ 0) :
    ∏ o, (a o / n) ^ e o = ∏ o, a o ^ e o := by
  classical
  have : ∀ t : Finset ι, ∏ o ∈ t, n ^ e o = n ^ ∑ o ∈ t, e o := fun t => by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hn, ih]
  simp only [div_zpow, Finset.prod_div_distrib, this, h, zpow_zero, div_one]
def decreasingByInProof {k : snocLast} [NumberField k] (x : k) : ℝ := logHeight₁ x / Module.finrank ℚ k
section
variable {k : snocLast} [NumberField k]
theorem decreasingByNonneg (x : k) : 0 ≤ decreasingByInProof x := div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
theorem decreasingByIdentity (h0 : submoduleField) {k' : snocLast} [NumberField k'] {x : k} {x' : k'} (e : (x : ℂ) = x') : decreasingByInProof x = decreasingByInProof x' := by
  have a := heightIdentity_17 h0 k x 1 one_ne_zero
  have b := heightIdentity_17 h0 k' x' 1 one_ne_zero
  rw [div_one] at a b
  have c : (fun i => ((![x, 1] i : k) : ℂ)) = fun i => ((![x', 1] i : k') : ℂ) := funext (Fin.forall_fin_two.2 ⟨e, rfl⟩)
  exact a.symm.trans ((congrArg sInfAlg c).trans b)
theorem logIdentity_2 {κ : Type} [Fintype κ] (y : κ → k) : ht y = ∑ i, decreasingByInProof (y i) := Finset.sum_div _ _ _
theorem decreasingByBound {κ : Type} [Fintype κ] (y : κ → k) (i : κ) : decreasingByInProof (y i) ≤ ht y :=
  (Finset.single_le_sum (fun i _ => decreasingByNonneg (y i)) (Finset.mem_univ i)).trans (logIdentity_2 y).ge
theorem decreasingByEqNatAbs (x : k) (n : ℤ) : decreasingByInProof (x ^ n) = n.natAbs * decreasingByInProof x := by rw [decreasingByInProof, logHeight₁_zpow, mul_div_assoc, decreasingByInProof]
theorem decreasingByLeSum {ι : Type} [Fintype ι] (x : ι → k) : decreasingByInProof (∏ i, x i) ≤ ∑ i, decreasingByInProof (x i) :=
  (div_le_div_of_nonneg_right (logHeight₁_prod_le _ _) (Nat.cast_nonneg _)).trans (Finset.sum_div _ _ _).le
theorem decreasingByBound_3 (a b c d : k) : decreasingByInProof (a * b / (c * d)) ≤ decreasingByInProof a + decreasingByInProof b + (decreasingByInProof c + decreasingByInProof d) := by
  simp only [decreasingByInProof, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [div_eq_mul_inv]
  exact (logHeight₁_mul_le _ _).trans (add_le_add (logHeight₁_mul_le _ _)
    ((logHeight₁_inv _).le.trans (logHeight₁_mul_le _ _)))
theorem decreasingByLeNatAbs (h0 : submoduleField) {X : Type} [Fintype X] {T : Pt (g + r)} {c₀ : Ox r → toLexInProof g M} {e : X → Ox r → ℤ} {k' : snocLast}
    [NumberField k'] {y : elimAddCases g r M × elimAddCases g r M → k'} (hy : ∀ i, (y i : ℂ) = rtImpl (OptimalSubvarieties.co M T) i)
    (ne : ∀ o, OptimalSubvarieties.co M T (o, c₀ o) ≠ 0) (he : ∀ χ, ∑ o, e χ o = 0) (z : elimAddCases g r M ⊕ X → k) (hz : ∀ j, (z j : ℂ) = genIdentity c₀ e T j) :
    (∀ j, decreasingByInProof (z j) ≤ (1 + ∑ χ, ∑ o, ((e χ o).natAbs : ℝ)) * ht y) ∧
    ((∀ o, OptimalSubvarieties.co M T (o, c₀ o) = OptimalSubvarieties.co M T (none, c₀ none) ∨ ∃ χ, e χ o ≠ 0 ∧
      ∀ o' ≠ o, e χ o' = 0 ∨ OptimalSubvarieties.co M T (o', c₀ o') = OptimalSubvarieties.co M T (none, c₀ none)) →
      ht y ≤ Fintype.card (elimAddCases g r M × elimAddCases g r M) * (4 * ht z)) := by
  have a1 : ∀ p, decreasingByInProof (z (.inl p)) = decreasingByInProof (y (p, p.1, c₀ p.1)) := fun p => decreasingByIdentity h0 (by rw [hz, hy]; rfl)
  have a2 : ∀ χ, decreasingByInProof (z (.inr χ)) = decreasingByInProof (∏ o, y ((o, c₀ o), none, c₀ none) ^ e χ o) := fun χ => decreasingByIdentity h0 (by
    rw [hz]
    change ∏ o, OptimalSubvarieties.co M T (o, c₀ o) ^ e χ o = algebraMap k' ℂ _
    rw [← prodIdentity_142 (fun o => OptimalSubvarieties.co M T (o, c₀ o)) (e χ) (he χ) (ne none), map_prod]
    exact Finset.prod_congr rfl fun o _ => by rw [map_zpow₀, IntermediateField.algebraMap_apply, hy]; rfl)
  have y0Impl : 0 ≤ ht y := (Finset.sum_nonneg fun i _ => decreasingByNonneg (y i)).trans (logIdentity_2 y).ge
  have s0 : ∀ χ, 0 ≤ ∑ o, ((e χ o).natAbs : ℝ) := fun χ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨?_, fun h => ?_⟩
  · rintro (p | χ)
    · exact ((a1 p).le.trans (decreasingByBound y _)).trans
        (le_mul_of_one_le_left y0Impl (le_add_of_nonneg_right (Finset.sum_nonneg fun χ _ => s0 χ)))
    · refine (a2 χ).le.trans ((decreasingByLeSum _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le
        zero_le_one (Finset.single_le_sum (fun χ _ => s0 χ) (Finset.mem_univ χ))) y0Impl)))
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun o _ => (decreasingByEqNatAbs _ _).le.trans (mul_le_mul_of_nonneg_left (decreasingByBound y _) (Nat.cast_nonneg _))
  have one : ∀ o, OptimalSubvarieties.co M T (o, c₀ o) = OptimalSubvarieties.co M T (none, c₀ none) → y ((o, c₀ o), none, c₀ none) = 1 := fun o h =>
    Subtype.ext (by
      rw [hy]
      change OptimalSubvarieties.co M T (o, c₀ o) / OptimalSubvarieties.co M T (none, c₀ none) = 1
      rw [h, div_self (ne none)])
  have a3 : ∀ o, decreasingByInProof (y ((o, c₀ o), none, c₀ none)) ≤ ht z := fun o => by
    obtain h | ⟨χ, h1, h2⟩ := h o
    · rw [one o h, decreasingByInProof, logHeight₁_one, zero_div]
      exact (decreasingByNonneg _).trans (decreasingByBound z (.inl (o, c₀ o)))
    · refine le_trans ?_ (decreasingByBound z (.inr χ))
      rw [a2, Finset.prod_eq_single o (fun o' _ ho => ?_) (by simp), decreasingByEqNatAbs]
      · exact le_mul_of_one_le_left (decreasingByNonneg _) (Nat.one_le_cast.2 (Int.natAbs_pos.2 h1))
      · rcases h2 o' ho with h | h
        · rw [h, zpow_zero]
        · rw [one o' h, _root_.one_zpow]
  rw [logIdentity_2, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun ⟨p, q⟩ _ => ?_
  have e : y (p, q) = y (p, p.1, c₀ p.1) * y ((p.1, c₀ p.1), none, c₀ none) /
      (y (q, q.1, c₀ q.1) * y ((q.1, c₀ q.1), none, c₀ none)) := (algebraMap k' ℂ).injective (by
    simp only [map_div₀, map_mul, IntermediateField.algebraMap_apply, hy, rtImpl, div_mul_div_cancel₀ (ne _),
      div_div_div_cancel_right₀ (ne none)])
  rw [e]
  refine (decreasingByBound_3 _ _ _ _).trans ?_
  linarith [a1 p, a1 q, a3 p.1, a3 q.1, decreasingByBound z (.inl p), decreasingByBound z (.inl q)]
end

theorem genIdentityMemK {𝔲 : Sub r} {T : Pt (g + r)} {k : snocLast} (h : ∀ e : elimAddCases g r M → ℤ, ∑ j, e j = 0 →
    (∀ S ∈ 𝔲, ∑ j, (e j : ℚ) * j.1.elim 0 (idealSpan_2 S) = 0) → ∏ j, OptimalSubvarieties.co M T j ^ e j ∈ k) {X : Type} (c₀ : Ox r → toLexInProof g M)
    {e : X → Ox r → ℤ} (he : ∀ χ, PpImpl 𝔲 (e χ)) (j) : genIdentity c₀ e T j ∈ k := by
  classical
  rcases j with p | χ
  · change OptimalSubvarieties.co M T p / OptimalSubvarieties.co M T (p.1, c₀ p.1) ∈ k
    by_cases hp : p = (p.1, c₀ p.1)
    · rw [← hp]
      by_cases z : OptimalSubvarieties.co M T p = 0
      · rw [z, div_zero]; exact zero_mem _
      · rw [div_self z]; exact one_mem _
    · have := h (Pi.single p 1 - Pi.single (p.1, c₀ p.1) 1) (by simp) fun S _ => by
        simp [sub_mul, Pi.single_apply]
      rw [Fintype.prod_eq_mul _ _ hp fun x hx => by simp [hx.1, hx.2], Pi.sub_apply, Pi.sub_apply, Pi.single_eq_same,
        Pi.single_eq_same, Pi.single_eq_of_ne hp, Pi.single_eq_of_ne (Ne.symm hp)] at this
      simpa [div_eq_mul_inv] using this
  · have := h (fun j => if j.2 = c₀ j.1 then e χ j.1 else 0) (by simpa [Fintype.sum_prod_type] using (he χ).1)
      fun S hS => by simpa [Fintype.sum_prod_type] using (he χ).2 S hS
    simpa [Fintype.prod_prod_type, genIdentity] using this

theorem tendstoGtHyperfilter {a q h : ℕ → ℝ} {C : ℝ} (a0 : ∀ m, 0 ≤ a m) (ha : ∀ m, a m ≤ C * q m) (hq : ∀ m, 0 < q m)
    (hh : ∀ m : ℕ, (m + 1) * q m < h m) : Tendsto (fun m => a m / h m) (hyperfilter ℕ) (𝓝 0) := by
  have p : ∀ m : ℕ, 0 < (m + 1) * q m := fun m => mul_pos (by positivity) (hq m)
  refine (squeeze_zero (fun m => div_nonneg (a0 m) ((p m).trans (hh m)).le) (fun m => ?_)
    (mul_zero C ▸ tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)).mono_left Nat.hyperfilter_le_atTop
  refine (div_le_div₀ ((a0 m).trans (ha m)) (ha m) (p m) (hh m).le).trans (le_of_eq ?_)
  rw [mul_div_mul_right _ _ (hq m).ne', mul_one_div]

theorem triv (k : Type) [Field k] : ∃ v : AbsoluteValue k ℝ, (∀ p, v p ≤ 1) ∧ ∀ p q, v (p + q) ≤ Real.exp 0 * max (v p) (v q) := by
  classical
  have a : ∀ p : k, (AbsoluteValue.trivial : AbsoluteValue k ℝ) p ≤ 1 := fun p => by
    by_cases h : p = 0 <;> simp [h]
  refine ⟨_, a, fun p q => ?_⟩
  rw [Real.exp_zero, one_mul]
  by_cases h : p = 0
  · rw [h, zero_add]; exact le_max_right _ _
  · exact (a _).trans (le_max_of_le_left (AbsoluteValue.trivial_apply h).ge)

structure RangeIsAlgClosedCondition {𝔲 : Sub r} (D : distLeAdd g r M 𝔲) (E : snocLast) (V : Set (Pt (g + r)))
    (θ : Finset (PrimrecConstCondition r) × (Ox r → toLexInProof g M) × Set (elimAddCases g r M)) where
  T : Pt (g + r)
  (k k₁ : snocLast)
  existsNumberFieldFinrank : NumberField k
  numberFieldInProof_3 : NumberField k₁
  y : elimAddCases g r M × elimAddCases g r M → k₁
  t : ℝ
  mem : T ∈ V
  le : E ≤ k
  ζ : mvPolynomialInProof_7 M ∈ k
  rat : ∀ i, rtImpl (D.θ T) i ∈ k
  pts : MvPolynomialAevalCondition M T k₁ y
  constantCoeffEqAlgebraMap : MetricBallCondition_4 𝔲 V T
  wt : submoduleInProof_3 k (DimFinrankCondition M 𝔲 T) t
  bij : Function.Bijective fun (S : 𝔲) (m : θ.1) => idealSpan_2 S.1 m.1
  ne : ∀ o, OptimalSubvarieties.co M T (o, θ.2.1 o) ≠ 0
  nm : ∀ μ ∈ θ.1, OptimalSubvarieties.co M T (some μ, θ.2.1 (some μ)) = OptimalSubvarieties.co M T (none, θ.2.1 none)
  evalGt : ∀ j, OptimalSubvarieties.co M T j = 0 ↔ j ∈ θ.2.2
attribute [instance] RangeIsAlgClosedCondition.existsNumberFieldFinrank RangeIsAlgClosedCondition.numberFieldInProof_3
theorem logDiscrNonneg (k : snocLast) [NumberField k] {P t} (h : submoduleInProof_3 k P t) : 0 ≤ logDiscr_2 k ∧ 0 ≤ t ∧ (0 : ℝ) < Module.finrank ℚ k := by
  have d : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  exact ⟨div_nonneg ((Real.log_intCast_nonneg _).trans (Real.log_abs _).ge) d.le,
    nonneg_of_mul_nonneg_left (h ∅ fun _ h => absurd h (Finset.notMem_empty _)) d, d⟩


end OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition
