import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace boundedDegree_27

open IsLocalRing Module

lemma eEqZero_7 {O : Type} (F : Type) {E : Type} [CommRing O] [Field F] [Algebra O F]
    [IsFractionRing O F] [AddCommGroup E] [Module F E] [Module O E] [IsScalarTower O F E]
    {a : O} (ha : a ≠ 0) {e : E} (h : a • e = 0) : e = 0 := by
  rw [← algebraMap_smul F a e] at h
  exact (smul_eq_zero.mp h).resolve_left
    ((map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr ha)

section

variable {O F E : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F]
  [Algebra O F] [IsFractionRing O F] [AddCommGroup E] [Module F E] [Module O E]
  [IsScalarTower O F E]

lemma sMODIffPow_3 {π : O} (hπ : Irreducible π) {n : ℕ} {x y : O} :
    x ≡ y [SMOD (maximalIdeal O ^ n • ⊤ : Submodule O O)] ↔ π ^ n ∣ x - y := by
  rw [SModEq.sub_mem, (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ,
    Ideal.span_singleton_pow, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton]

def MaximalIdealCondition_2 (π : O) (N : Submodule O E) {r : ℕ} (v : Fin r → E) : Prop :=
  ∀ a : Fin r → O, (∃ w ∈ N, ∑ i, a i • v i = π • w) → ∀ i, a i ∈ maximalIdeal O

lemma linearIndependentInProof_30 [IsAdicComplete (maximalIdeal O) O] {π : O}
    (hπ : Irreducible π) {N : Submodule O E} {r : ℕ} {v : Fin r → E} (hvImpl : MaximalIdealCondition_2 π N v) :
    LinearIndependent F v := by
  have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  have key : ∀ n : ℕ, ∀ a : Fin r → O, ∑ i, a i • v i = 0 → ∀ i, a i ∈ maximalIdeal O ^ n := by
    intro n
    induction n with
    | zero => intro a _ i; simp
    | succ n ih =>
      intro a ha i
      have hmem : ∀ j, a j ∈ maximalIdeal O := hvImpl a ⟨0, N.zero_mem, by rw [ha, smul_zero]⟩
      have hb : ∀ j, ∃ b, a j = π * b := fun j => by
        have h := hmem j
        rw [hm, Ideal.mem_span_singleton] at h
        exact h
      choose b hb using hb
      have hsum : π • ∑ j, b j • v j = 0 := by
        rw [Finset.smul_sum]
        simp_rw [smul_smul, ← hb]
        exact ha
      have h := ih b (eEqZero_7 F hπ.ne_zero hsum) i
      rw [hb i, pow_succ']
      exact Ideal.mul_mem_mul (by rw [hm]; exact Ideal.mem_span_singleton_self π) h
  rw [← LinearIndependent.iff_fractionRing O F, Fintype.linearIndependent_iff]
  intro a ha i
  refine IsHausdorff.haus' (I := maximalIdeal O) (a i) fun n => ?_
  rw [sMODIffPow_3 hπ, sub_zero, ← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, ← hm]
  exact key n a ha i

lemma sumIdentity_816 {π : O} (hπ : Irreducible π) {N : Submodule O E} {r : ℕ}
    {v : Fin r → E} (hvImpl : MaximalIdealCondition_2 π N v)
    (hmax : ∀ x ∈ N, ¬ MaximalIdealCondition_2 π N (Fin.snoc v x : Fin (r + 1) → E)) :
    ∀ x ∈ N, ∃ a : Fin r → O, ∃ w ∈ N, x = ∑ i, a i • v i + π • w := by
  have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  intro x hx
  by_contra hno
  apply hmax x hx
  rintro a ⟨w, hw, hsum⟩
  rw [Fin.sum_univ_castSucc] at hsum
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hsum
  have hlast : a (Fin.last r) ∈ maximalIdeal O := by
    by_contra hu
    obtain ⟨u, hu⟩ := IsLocalRing.notMem_maximalIdeal.mp hu
    apply hno
    refine ⟨fun i => -(↑u⁻¹ * a (Fin.castSucc i)), (↑u⁻¹ : O) • w, N.smul_mem _ hw, ?_⟩
    have hx' : x = (↑u⁻¹ : O) • (π • w - ∑ i, a (Fin.castSucc i) • v i) := by
      rw [← hsum, add_sub_cancel_left, ← hu, smul_smul, Units.inv_mul, one_smul]
    rw [hx', smul_sub, smul_comm _ π w, Finset.smul_sum]
    simp only [smul_smul, neg_smul, Finset.sum_neg_distrib]
    abel
  have hdvd : π ∣ a (Fin.last r) := by
    rw [hm, Ideal.mem_span_singleton] at hlast
    exact hlast
  obtain ⟨c, hc⟩ := hdvd
  have hrestImpl := hvImpl (fun i => a (Fin.castSucc i)) ⟨w - c • x, N.sub_mem hw (N.smul_mem c hx), by
    rw [smul_sub, smul_smul, ← hc, ← hsum]
    abel⟩
  intro i
  exact Fin.lastCases (motive := fun i => a i ∈ maximalIdeal O) hlast (fun j => hrestImpl j) i

lemma valuedLeMultiplicative [IsAdicComplete (maximalIdeal O) O] {π : O} (hπ : Irreducible π)
    {N : Submodule O E} {r : ℕ} {v : Fin r → E} (hNMembership : ∀ i, v i ∈ N)
    (hcov : ∀ x ∈ N, ∃ a : Fin r → O, ∃ w ∈ N, x = ∑ i, a i • v i + π • w)
    (x : E) (hx : x ∈ N) :
    ∃ L : Fin r → O, ∀ n : ℕ, ∃ w ∈ N, x - ∑ i, L i • v i = π ^ n • w := by
  choose A W hW hProjectiveVarietiesBound using fun z : N => hcov z.1 z.2
  let logDetEqMax : ℕ → N := fun k => Nat.rec ⟨x, hx⟩ (fun _ z => ⟨W z, hW z⟩) k
  have hzs : ∀ k, (logDetEqMax (k + 1)).1 = W (logDetEqMax k) := fun _ => rfl
  let c : ℕ → Fin r → O := fun k i => ∑ j ∈ Finset.range k, π ^ j * A (logDetEqMax j) i
  have hc : ∀ k i, c (k + 1) i = c k i + π ^ k * A (logDetEqMax k) i :=
    fun k i => Finset.sum_range_succ _ _
  have hxk : ∀ k, x = ∑ i, c k i • v i + π ^ k • (logDetEqMax k).1 := by
    intro k
    induction k with
    | zero => simp [c, logDetEqMax]
    | succ k ih =>
      rw [hzs]
      conv_lhs => rw [ih, hProjectiveVarietiesBound (logDetEqMax k)]
      simp only [hc, add_smul, Finset.sum_add_distrib, smul_add, Finset.smul_sum, smul_smul,
        pow_succ]
      abel
  have auxInProof : ∀ i {m n : ℕ}, m ≤ n → π ^ m ∣ c n i - c m i := by
    intro i m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      rw [hc, add_sub_right_comm]
      exact dvd_add ih (dvd_mul_of_dvd_left (pow_dvd_pow π hmn) _)
  have hlim : ∀ i, ∃ L : O, ∀ n, π ^ n ∣ c n i - L := by
    intro i
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (IsAdicComplete.toIsPrecomplete (I := maximalIdeal O))
      (f := fun k => c k i) (fun {m n} hmn => (sMODIffPow_3 hπ).mpr (by
        rw [← neg_sub]; exact (dvd_neg).mpr (auxInProof i hmn)))
    exact ⟨L, fun n => (sMODIffPow_3 hπ).mp (hL n)⟩
  choose L hL using hlim
  refine ⟨L, fun n => ?_⟩
  choose d hd using fun i => hL i n
  refine ⟨∑ i, d i • v i + (logDetEqMax n).1, N.add_mem (N.sum_mem fun i _ => N.smul_mem _ (hNMembership i)) (logDetEqMax n).2, ?_⟩
  conv_lhs => rw [hxk n]
  rw [smul_add, Finset.smul_sum]
  simp only [smul_smul, ← hd, sub_smul, Finset.sum_sub_distrib]
  abel

lemma nMembership_15 {π : O} (hπ : Irreducible π) {N : Submodule O E} {y : E}
    (hy : ∀ n : ℕ, ∃ w ∈ N, y = π ^ n • w) (t : F) : t • y ∈ N := by
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors O) t
  dsimp only at hab
  have hb0Impl : (b : O) ≠ 0 := nonZeroDivisors.ne_zero b.2
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0Impl hπ
  obtain ⟨w, hw, rfl⟩ := hy n
  have hunit : algebraMap O F ↑u * algebraMap O F ↑u⁻¹ = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have ht : t * algebraMap O F (π ^ n) = algebraMap O F (a * ↑u⁻¹) := by
    rw [map_mul, ← hab, hu, map_mul]
    linear_combination (-(t * algebraMap O F (π ^ n))) * hunit
  rw [← algebraMap_smul F (π ^ n) w, smul_smul, ht, algebraMap_smul]
  exact N.smul_mem _ hw

end

end boundedDegree_27

theorem boundedDegree_27 : BoundedDegreeImpl := by
  unfold BoundedDegreeImpl IsDomainIsDiscreteValuationRing_7
  intro O F _ _ _ _ _ _ hcomp E _ _ _ _ _ N hLogBound_36
  have := hcomp
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  let P : ℕ → Prop := fun r => ∃ v : Fin r → E, (∀ i, v i ∈ N) ∧ boundedDegree_27.MaximalIdealCondition_2 π N v
  have hP0 : P 0 := ⟨Fin.elim0, fun i => i.elim0, fun _ _ i => i.elim0⟩
  have hPle : ∀ r, P r → r ≤ Module.finrank F E := fun r ⟨_, _, hvImpl⟩ => by
    simpa using (boundedDegree_27.linearIndependentInProof_30 (F := F) hπ hvImpl).fintype_card_le_finrank
  obtain ⟨v, hNMembership, hvImpl⟩ : P (Nat.findGreatest P (Module.finrank F E)) :=
    Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hmax : ∀ x ∈ N, ¬ boundedDegree_27.MaximalIdealCondition_2 π N
      (Fin.snoc v x : Fin (Nat.findGreatest P (Module.finrank F E) + 1) → E) := by
    intro x hx h
    have hP : P (Nat.findGreatest P (Module.finrank F E) + 1) :=
      ⟨Fin.snoc v x, fun i => Fin.lastCases (motive := fun i => (Fin.snoc v x : _ → E) i ∈ N)
        (by simpa using hx) (fun j => by simpa using hNMembership j) i, h⟩
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hPle _ hP) hP
  have hcov := boundedDegree_27.sumIdentity_816 hπ hvImpl hmax
  refine ⟨Finset.univ.image v, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hNMembership i
  · intro x hx
    obtain ⟨L, hL⟩ := boundedDegree_27.valuedLeMultiplicative hπ hNMembership hcov x hx
    have h0 := hLogBound_36 _ (boundedDegree_27.nMembership_15 hπ hL)
    rw [sub_eq_zero] at h0
    rw [h0]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end Arithmetic.SmoothCurve
