import P.MumfordTateHeights.ThetaFunctions.ContainsSpecialLinearCardCondition
import P.MumfordTateHeights.ThetaFunctions.WithReducibleRepeat
import P.MumfordTateHeights.ThetaFunctions.LinearCombinationTraceSingleMul

set_option autoImplicit false
noncomputable section
namespace ThetaFunctions.Z
open Matrix Finset
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {ι : Type} [Fintype ι] [DecidableEq ι]


theorem linearCombinationDistinct {R₀ : ℕ} (hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀) (hκ : Fintype.card ι ≤ R₀) : ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 1 R₀ ∧ ∀ (r : ℕ) (b b' : Fin r → Matrix ι ι ℤ) (x : ℝ), r ≤ Fintype.card (ι × ι) → 2 ≤ x →
    (∀ k i j, |(b k i j : ℝ)| ≤ x) → (∀ k i j, |(b' k i j : ℝ)| ≤ x) →
    (∀ y, existsMatrixTrace b (Fintype.linearCombination ℤ b' y) = 0 → y = 0) →
    ∃ (D : ℤ) (F : (Fin r → ℤ) →ₗ[ℤ] Fin r → ℤ), D ≠ 0 ∧ |(D : ℝ)| ≤ x ^ c ∧
      (∀ y, existsMatrixTrace b (Fintype.linearCombination ℤ b' (F y)) = D • y) ∧ ∀ p q i j,
      |((D • single p q 1 - Fintype.linearCombination ℤ b' (F (existsMatrixTrace b (single p q 1))) :
        Matrix ι ι ℤ) i j : ℝ)| ≤ x ^ c := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card (ι × ι) = m := ⟨_, rfl⟩
  obtain ⟨k, algebraMapIdentity_6, hk⟩ : ∃ k : ℕ, k = m.factorial ∧ (m.factorial : ℝ) < 2 ^ k := ⟨_, rfl, SiegelOptimalBounds.xLtPow le_rfl⟩
  refine ⟨k + (k + (k + 2) * m + 1) + 1, SiegelOptimalBounds.integralBoundEqMin hR (by rw [algebraMapIdentity_6, ← hm, Fintype.card_prod]; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.sqrtInProof_2 (by with_reducible assumption) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound),
    fun r b b' x hr hx hb hb' h => ?_⟩
  clear algebraMapIdentity_6 hκ hR
  rw [hm] at hr
  have x1 := one_le_two.trans hx
  have k1Impl := hk.le.trans (pow_le_pow_left₀ zero_le_two hx k)
  have k2Impl := (Nat.cast_le.2 m.self_le_factorial).trans k1Impl
  let G : Matrix (Fin r) (Fin r) ℤ := of fun i j => (b i * b' j).trace
  have e : ∀ y, existsMatrixTrace b (Fintype.linearCombination ℤ b' y) = G *ᵥ y := fun y => funext fun i => by
    rw [Fintype.linearCombination_apply, map_sum, Finset.sum_apply]
    exact sum_congr rfl fun j _ => by rw [map_smul, mul_comm]; rfl
  have tb : ∀ k' (w : Matrix ι ι ℤ), (∀ i j, |(w i j : ℝ)| ≤ x) → |((b k' * w).trace : ℝ)| ≤ x ^ (k + 2) :=
    fun k' w hw => by
      have := sumLeCard_3 (fun p : ι × ι => hb k' p.1 p.2) fun p : ι × ι => hw p.2 p.1
      rw [Fintype.sum_prod_type, hm] at this
      exact this.trans (by rw [pow_add, sq]; gcongr)
  have dbImpl : ∀ A : Matrix (Fin r) (Fin r) ℤ, (∀ i j, |(A i j : ℝ)| ≤ x ^ (k + 2)) →
      |(A.det : ℝ)| ≤ x ^ (k + (k + 2) * m) := fun A hA => by
    rw [Int.cast_det]
    refine (det_le (abv := AbsoluteValue.abs) hA).trans ?_
    rw [Fintype.card_fin, nsmul_eq_mul, pow_add _ k (_ * _), pow_mul]
    exact mul_le_mul ((Nat.cast_le.2 (Nat.factorial_le hr)).trans k1Impl)
      (pow_le_pow_right₀ (one_le_pow₀ x1) hr) (by positivity) (by positivity)
  have d1 := dbImpl G fun i j => tb i _ (hb' j)
  refine ⟨G.det, cramer G, fun h0 => (exists_mulVec_eq_zero_iff.2 h0).elim fun y hy =>
    hy.1 (h y ((e y).trans hy.2)), d1.trans (pow_le_pow_right₀ x1 (by omega)),
    fun y => (e _).trans (mulVec_cramer G y), fun p q i j => ?_⟩
  have s1 : ∀ i j, |((single p q 1 : Matrix ι ι ℤ) i j : ℝ)| ≤ 1 := fun i j => by
    rw [single_apply]; split_ifs <;> simp
  have d2 := sumLeCard_3 (fun l => dbImpl (G.updateCol l (existsMatrixTrace b (single p q 1))) fun i j => by
    rw [updateCol_apply]
    split_ifs
    exacts [tb i _ fun i j => (s1 i j).trans x1, tb i _ (hb' j)]) fun l => hb' l i j
  rw [Matrix.sub_apply, Int.cast_sub, Fintype.linearCombination_apply, Matrix.sum_apply, pow_succ]
  refine (abs_sub _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hx (by positivity)))
  rw [mul_two, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul]
  refine add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (s1 i j)).trans
    (d1.trans (pow_le_pow_right₀ x1 (by omega)))) (d2.trans ?_)
  rw [pow_add _ k (_ + 1), pow_succ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 hr).trans k2Impl) (by positivity)

theorem submoduleExistsFunFinFinrankSpanEq : ContainsSpecialLinearCardCondition_34 := fun ι _ _ R₀ hR hκ => by
  obtain ⟨c, b1Impl, H⟩ := linearCombinationDistinct hR hκ
  refine ⟨c, b1Impl, fun U X hX h => ?_⟩
  obtain ⟨f, f1, f2, f3Impl⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ
    {x | x ∈ (U : Set (Matrix ι ι ℚ)) ∧ ∃ z : Matrix ι ι ℤ, x = isAlgebraicIff z ∧ ∀ i j, (|z i j| : ℝ) ≤ X}
  choose m b e hb using f1
  rw [MatrixDerivationCondition, ← f2] at h
  have hr := f3Impl.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_matrix, Module.finrank_self, mul_one, ← Fintype.card_prod] at hr
  replace hb := fun k i j => (hb k i j).trans (le_add_of_nonneg_right zero_le_two)
  have k1Impl : ∀ w, isAlgebraicIff w ∈ matrixInProof_78 (U : Set (Matrix ι ι ℚ)) ↔ existsMatrixTrace b w = 0 := fun w =>
    have : ∀ i, (isAlgebraicIff w * f i).trace = 0 ↔ existsMatrixTrace b w i = 0 := fun i => by
      rw [e, traceIdentity_16, Int.cast_eq_zero, trace_mul_comm]; rfl
    ⟨fun h => funext fun i => (this i).1 (h _ (m i)), fun h' y hy => traceEqZero_3
      (Set.forall_mem_range.2 fun i => (this i).2 (congrFun h' i)) (h hy)⟩
  have k2Impl : ∀ y, isAlgebraicIff (Fintype.linearCombination ℤ b y) = ∑ i, (y i : ℚ) • f i := fun y => by
    change isHomogeneousDvdCastRingHom _ = _
    simp only [Fintype.linearCombination_apply, map_sum, map_smul, e, Int.cast_smul_eq_zsmul]
    rfl
  have k3 : ∀ y, isAlgebraicIff (Fintype.linearCombination ℤ b y) ∈ U := fun y =>
    k2Impl y ▸ U.sum_mem fun i _ => U.smul_mem _ (m i)
  have k4 : ∀ y, isAlgebraicIff (Fintype.linearCombination ℤ b y) = 0 → y = 0 := fun y h => funext fun i =>
    Int.cast_eq_zero.1 (Fintype.linearIndependent_iff.1 f3Impl _ ((k2Impl y).symm.trans h) i)
  refine ⟨fun x hx => ?_, fun nd => ?_⟩
  · obtain ⟨D, F, D0Impl, -, h1, h2⟩ := H _ b (fun k => (b k)ᵀ) _ hr (le_add_of_nonneg_left hX) hb
      (fun k i j => hb k j i) fun y h => k4 y (trace_conjTranspose_mul_self_eq_zero_iff.1 (by
        have := (k1Impl _).2 h _ (k3 y)
        rwa [show Fintype.linearCombination ℤ (fun k => (b k)ᵀ) y = (Fintype.linearCombination ℤ b y)ᵀ by
          simp only [Fintype.linearCombination_apply, transpose_sum, transpose_smul]] at this))
    obtain ⟨s, z, s0, e⟩ := evalIff x
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : Matrix ι ι ℤ →ₗ[ℤ] Matrix ι ι ℤ, ∀ w, Φ w =
        D • w - Fintype.linearCombination ℤ (fun k => (b k)ᵀ) (F (existsMatrixTrace b w)) :=
      ⟨D • LinearMap.id - Fintype.linearCombination ℤ (fun k => (b k)ᵀ) ∘ₗ F ∘ₗ existsMatrixTrace b, fun _ => rfl⟩
    have : isHomogeneousDvdCastRingHom (Φ z) = (D : ℚ) • (s : ℚ) • x := by
      rw [hΦ, (k1Impl z).1 fun y hy => by rw [e, smul_mul_assoc, trace_smul, hx y hy, smul_zero], map_zero,
        map_zero, sub_zero, map_smul, ← e, Int.cast_smul_eq_zsmul]
      rfl
    rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ s0, ← Submodule.smul_mem_iff _
      (show (D : ℚ) ≠ 0 from Int.cast_ne_zero.2 D0Impl), ← this, ← finsuppIdentity_7 z, map_sum, map_sum]
    refine sum_mem fun q _ => ?_
    rw [map_smul, map_smul]
    refine zsmul_mem (Submodule.subset_span ?_) _
    exact ⟨(k1Impl (Φ _)).2 (by rw [hΦ, map_sub, h1, map_smul, sub_self]), Φ _, rfl, by
      rw [hΦ]; exact h2 q.1 q.2⟩
  · obtain ⟨D, F, D0Impl, h0, h1, -⟩ := H _ b b _ hr (le_add_of_nonneg_left hX) hb hb fun y h =>
      k4 y (nd _ (k3 y) ((k1Impl _).2 h))
    refine ⟨D.natAbs, ⟨Int.natAbs_pos.2 D0Impl, fun A => ⟨_, k3 (F (existsMatrixTrace b (D.sign • A))), ?_⟩⟩, by
      rwa [Nat.cast_natAbs, Int.cast_abs]⟩
    have := (k1Impl (D • D.sign • A - Fintype.linearCombination ℤ b (F (existsMatrixTrace b (D.sign • A))))).2 (by
      rw [map_sub, h1, map_smul _ D, sub_self])
    change isHomogeneousDvdCastRingHom _ ∈ _ at this
    rwa [map_sub, smul_smul, Int.mul_sign_self, map_smul, ← Int.cast_smul_eq_zsmul ℚ,
      Int.cast_natCast] at this

theorem cardMatrix_2 (r : R1Impl) : ContainsSpecialLinearCardCondition_21 := fun ι _ _ R₀ hR hκ => by
  obtain ⟨c, b1Impl, H⟩ := submoduleExistsFunFinFinrankSpanEq ι R₀ hR hκ
  obtain ⟨k, algebraMapIdentity_6, hk⟩ : ∃ k : ℕ, k = Fintype.card ι * 2 ∧ (Fintype.card ι * 2 : ℝ) < 2 ^ k :=
    ⟨_, rfl, SiegelOptimalBounds.xLtPow (by push_cast; rfl)⟩
  have finsuppAntidiagIffDegree : ∀ (U : Set (Matrix ι ι ℚ)) X Y, X ≤ Y → MatrixDerivationCondition U X → MatrixDerivationCondition U Y := fun U X Y h s x hx =>
    Submodule.span_mono (by
      rintro _ ⟨h1, z, h2, h3⟩; exact ⟨h1, z, h2, fun i j => (h3 i j).trans h⟩) (s hx)
  refine ⟨(k + (c + 1) + 2) * c, SiegelOptimalBounds.polynomialIdentity_2 (k := 1) hR (by rw [algebraMapIdentity_6]; have := SiegelOptimalBounds.cardLeMinpoly 1 hκ; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.sqrtInProof_2 (by with_reducible assumption) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound), fun X hX => ?_⟩
  clear algebraMapIdentity_6 b1Impl hκ hR
  have x2Impl : 2 ≤ X + 2 := le_add_of_nonneg_left hX
  have x1 := one_le_two.trans x2Impl
  have ker : ∀ (S : Set (Matrix ι ι ℤ)) (W : Set (Matrix ι ι ℚ)),
      (∀ z ∈ S, ∀ i j, |(z i j : ℝ)| ≤ (X + 2) ^ (k + (c + 1))) →
      (∀ x, x ∈ W ↔ ∀ z ∈ S, (x * isAlgebraicIff z).trace = 0) → MatrixDerivationCondition W ((X + 2) ^ ((k + (c + 1) + 2) * c)) :=
    fun S W h1 h2 => by
      convert finsuppAntidiagIffDegree _ _ _ (up x2Impl (by positivity) le_rfl c) (H (Submodule.span ℚ (isAlgebraicIff '' S)) _ (by positivity)
        (Submodule.span_mono (Set.forall_mem_image.2 fun z hz =>
          ⟨Submodule.subset_span ⟨z, hz, rfl⟩, z, rfl, h1 z hz⟩))).1 using 1
      exact Set.ext fun x => (h2 x).trans ⟨fun h y hy => traceEqZero_3 (Set.forall_mem_image.2 h) hy,
        fun h z hz => h _ (Submodule.subset_span ⟨z, hz, rfl⟩)⟩
  have two : ∀ {s t : ℤ}, |(s : ℝ)| ≤ Fintype.card ι * ((X + 2) * (X + 2) ^ c) →
      |(t : ℝ)| ≤ Fintype.card ι * ((X + 2) ^ c * (X + 2)) → |((s - t : ℤ) : ℝ)| ≤ (X + 2) ^ (k + (c + 1)) :=
    fun h1 h2 => by
      rw [Int.cast_sub, pow_add, pow_succ]
      refine (abs_sub _ _).trans ((add_le_add h1 h2).trans (le_trans (le_of_eq (by ring))
        (mul_le_mul_of_nonneg_right (hk.le.trans (pow_le_pow_left₀ zero_le_two x2Impl k)) (by positivity))))
  let gen := fun (U : Set (Matrix ι ι ℚ)) (Y : ℝ) =>
    {z : Matrix ι ι ℤ | isAlgebraicIff z ∈ U ∧ ∀ i j, |(z i j : ℝ)| ≤ Y}
  have mem : ∀ U : Submodule ℚ (Matrix ι ι ℚ), MatrixDerivationCondition (U : Set (Matrix ι ι ℚ)) X → ∀ x, x ∈ U ↔
      ∀ z ∈ gen (matrixInProof_78 U) ((X + 2) ^ c), (x * isAlgebraicIff z).trace = 0 := fun U s x =>
    ⟨fun h z hz => (trace_mul_comm _ _).trans (hz.1 x h), fun h => (r ι U).1.subset fun y hy => traceEqZero_3 (by
      rintro _ ⟨h1, z, rfl, h2⟩; exact h z ⟨h1, h2⟩) ((H U X hX s).1 hy)⟩
  have idealEqTop : ∀ a b c d : Matrix ι ι ℤ, isAlgebraicIff (a * b - c * d) = isAlgebraicIff a * isAlgebraicIff b - isAlgebraicIff c * isAlgebraicIff d := fun a b c d => by
    ext; simp [isAlgebraicIff, mul_apply]
  refine ⟨(finsuppAntidiagIffDegree · X), fun E hE => ker (Set.range fun p : ι × ι => single p.2 p.1 1 * E -
    single p.1 p.2 (-1) * Eᵀ) _ (Set.forall_mem_range.2 fun p i j => ?_) fun x => ?_, fun U U' s s' =>
    ⟨SetLike.coe_subset_coe.2 (sup_le (fun x hx => Submodule.span_mono (fun _ h => ?_) (s hx))
      fun x hx => Submodule.span_mono (fun _ h => ?_) (s' hx)),
    ker (gen (matrixInProof_78 U) ((X + 2) ^ c) ∪ gen (matrixInProof_78 U') ((X + 2) ^ c)) _ (fun z hz i j =>
      (hz.elim (·.2 i j) (·.2 i j)).trans (pow_le_pow_right₀ x1 (by omega))) fun x =>
      (and_congr (mem U s x) (mem U' s' x)).trans forall₂_or_left.symm,
    ker (Set.image2 (fun y z => y * z - z * y) (gen U X) (gen (matrixInProof_78 U') ((X + 2) ^ c))) _
      (Set.forall_mem_image2.2 fun y hy z hz i j => ?_) fun x => ?_⟩⟩
  · have s1 : ∀ (p q : ι) (t : ℤ), |(t : ℝ)| ≤ 1 → ∀ i j, |((single p q t : Matrix ι ι ℤ) i j : ℝ)| ≤ 1 :=
      fun p q t h i j => by rw [single_apply]; split_ifs <;> simp [h]
    have s2 : ∀ i j, |(E i j : ℝ)| ≤ 1 := fun i j => by exact_mod_cast hE.2 i j
    exact two (sumLeCard_3 (fun l => (s1 _ _ _ (by simp) i l).trans x1) fun l => (s2 l j).trans (one_le_pow₀ x1))
      (sumLeCard_3 (fun l => (s1 _ _ _ (by simp) i l).trans (one_le_pow₀ x1)) fun l => (s2 j l).trans x1)
  · rw [Set.forall_mem_range, Prod.forall]
    refine Matrix.ext_iff.symm.trans (forall₂_congr fun i j => Eq.congr ?_ rfl)
    have logDetEqMax : ∀ (i j : ι) (t : ℤ), isAlgebraicIff (single i j t) = single i j (t : ℚ) := fun i j t =>
      Matrix.map_single i j t (Int.castRingHom ℚ)
    rw [idealEqTop, logDetEqMax, logDetEqMax, trace_mul_comm, sub_mul, trace_sub, mul_assoc, mul_assoc, trace_single_mul,
      trace_single_mul, show isAlgebraicIff Eᵀ * x = (xᵀ * isAlgebraicIff E)ᵀ from (transpose_mul xᵀ _).symm, transpose_apply]
    simp [add_comm]
  · exact ⟨Submodule.mem_sup_left h.1, h.2⟩
  · exact ⟨Submodule.mem_sup_right h.1, h.2⟩
  · have := fun i j => (hy.2 i j).trans (le_add_of_nonneg_right zero_le_two)
    exact two (sumLeCard_3 (this i) fun l => hz.2 l j) (sumLeCard_3 (hz.2 i) fun l => this l j)
  · have : ∀ y z : Matrix ι ι ℤ, (x * isAlgebraicIff (y * z - z * y)).trace = ((x * isAlgebraicIff y - isAlgebraicIff y * x) * isAlgebraicIff z).trace :=
      fun y z => by
        rw [idealEqTop, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc (isAlgebraicIff y), trace_mul_comm (isAlgebraicIff y), mul_assoc,
          mul_assoc]
    simp only [Set.forall_mem_image2, this, ← mem U' s']
    exact ⟨fun h y hy => h _ hy.1, fun h y hy => (Submodule.span_le (p := U'.comap (LinearMap.mulLeft ℚ x -
      LinearMap.mulRight ℚ x))).2 (by rintro _ ⟨h1, z, rfl, h2⟩; exact h z ⟨h1, h2⟩) (s hy)⟩

end ThetaFunctions.Z
