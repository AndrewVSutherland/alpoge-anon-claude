import P.PadicFrobeniusMethod.SenTheory.Ext
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PureShimura.AffineHeightInlIdentityCondition.NormedFieldIsUltrametricDistTheory
open IntermediateField IsUltrametricDist
noncomputable section
variable {K C : Type} [Field K] [NormedField C] [IsUltrametricDist C] [Algebra K C] {p : ℕ}

open Filter
variable [CharZero C] [IsAlgClosed C] [Algebra.IsAlgebraic K C] (B : Base K C p)
include B
omit [Algebra.IsAlgebraic K C] in
theorem Base.isOpenMemTarget {r : ℝ} (hr : r < 1) : ∃ ϖ ∈ intermediateFieldInProof_32 K C p, r < ‖ϖ‖ ∧ ‖ϖ‖ < 1 := by
  obtain ⟨m, hm⟩ := B.tendstoGtHyperfilter hr
  haveI := NeZero.mk (pow_pos B.prime.pos (m + 1)).ne'
  obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot C (p ^ (m + 1))
  exact ⟨ζ - 1, sub_mem (subset_adjoin _ _ ⟨_, h.pow_eq_one⟩) (one_mem _), hm m le_rfl ζ h, (B.pNeNatDegree h).2⟩
omit [IsAlgClosed C] [CharZero C] in
theorem Base.finrankEqSubmodule {M M' : IntermediateField K C} (le : M ≤ M') {N π : C} {t : ℝ} (pt : ‖(p : C)‖ ≤ t) (t0 : 0 < t) (hN : N ∈ M)
    (inlInr_2 : 0 < ‖N‖) (submoduleMatrix : ‖N‖ < 1) (valuationBound : ∀ y ∈ M, ‖y‖ < 1 → ‖y‖ ≤ ‖N‖) (hπ : π ∈ M') (isUnitInProof_122 : ‖π‖ ≤ 1) (c : ‖N - π ^ p‖ ≤ t) :
    ∀ x ∈ M, ‖x‖ ≤ 1 → ∃ z ∈ M', ‖z‖ ≤ 1 ∧ ‖x - z ^ p‖ ≤ t := by
  have key : ∀ n : ℕ, ∀ x ∈ M, ‖x‖ ≤ 1 → ∃ z ∈ M', ‖z‖ ≤ 1 ∧ ‖x - z ^ p‖ ≤ max t (‖N‖ ^ n) := fun n => by
    induction n with
    | zero => exact fun x _ x1 => ⟨1, one_mem _, norm_one.le, le_max_of_le_right ((coordLeWithZero x1 (by simp)).trans_eq (pow_zero _).symm)⟩
    | succ n ih =>
      intro x hx x1
      obtain ⟨u, u0, u1, primrecGtUnpair⟩ := B.finrankBound M hx x1
      have m := sub_mem hx (pow_mem u0 p)
      obtain ⟨z, z0, z1Impl, z2Impl⟩ := ih _ (div_mem m hN) ((norm_div _ _).trans_le (div_le_one_of_le₀ (valuationBound _ m primrecGtUnpair) inlInr_2.le))
      refine ⟨u + π * z, add_mem (le u0) (mul_mem hπ z0), add_memInProof u1 (mulLeMax isUnitInProof_122 z1Impl), ?_⟩
      have := norm_pos_iff.1 inlInr_2
      rw [show x - (u + π * z) ^ p = ((x - u ^ p) / N - z ^ p) * N + (N - π ^ p) * z ^ p -
        ((u + π * z) ^ p - u ^ p - (π * z) ^ p) by field_simp; ring]
      refine coordLeWithZero (add_memInProof ?_ (le_max_of_le_left (mulLeMax c (derivIdealSheafIterate_pow_le z1Impl p)))) (le_max_of_le_left
        ((finrankIdentity B.prime u1 (mulLeMax isUnitInProof_122 z1Impl)).trans ((mul_le_of_le_one_right (norm_nonneg _) (mulLeMax isUnitInProof_122 z1Impl)).trans pt)))
      obtain a | a := le_max_iff.1 z2Impl
      · exact le_max_of_le_left (mulLeMax a submoduleMatrix.le)
      · exact le_max_of_le_right (by rw [norm_mul, pow_succ]; exact mul_le_mul_of_nonneg_right a inlInr_2.le)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one t0 submoduleMatrix
  simpa only [max_eq_left hn.le] using key n
variable (L : IntermediateField (intermediateFieldInProof_32 K C p) C) [FiniteDimensional (intermediateFieldInProof_32 K C p) L]
theorem Base.valuationBound_3 : ∃ t < 1, ∀ x ∈ L, ‖x‖ ≤ 1 → ∃ z ∈ L, ‖z‖ ≤ 1 ∧ ‖x - z ^ p‖ ≤ t := by
  have nz : ∀ n, NeZero (p ^ (n + 1)) := fun n => ⟨(pow_pos B.prime.pos _).ne'⟩
  choose ζ hζ using fun n => HasEnoughRootsOfUnity.exists_primitiveRoot C (p ^ (n + 1))
  have mem : ∀ m n (z : C), n ≤ m + 1 → z ^ p ^ n = 1 → z ∈ K⟮ζ m⟯ := fun m n z l e => by
    obtain ⟨i, -, rfl⟩ := (hζ m).eq_pow_of_pow_eq_one (ξ := z) (by
      rw [← Nat.add_sub_cancel' l, pow_add, pow_mul, e, one_pow])
    exact pow_mem (mem_adjoin_simple_self K _) i
  have aevalIdentity_14 : ∀ m, K⟮ζ m⟯ ≤ intermediateFieldInProof_32 K C p := fun m => adjoin_simple_le_iff.2 (subset_adjoin _ _ ⟨_, (hζ m).pow_eq_one⟩)
  have un : ∀ a ∈ intermediateFieldInProof_32 K C p, ∀ᶠ m in atTop, a ∈ K⟮ζ m⟯ := fun a ha => by
    induction ha using adjoin_induction with
    | mem z h => exact h.elim fun n e => (eventually_ge_atTop n).mono fun m l => mem m n z (by omega) e
    | algebraMap a => exact .of_forall fun m => IntermediateField.algebraMap_mem _ a
    | add a b _ _ x y => exact (x.and y).mono fun m h => add_mem h.1 h.2
    | inv a _ x => exact x.mono fun m h => inv_mem h
    | mul a b _ _ x y => exact (x.and y).mono fun m h => mul_mem h.1 h.2
  obtain ⟨tendstoGtAtTop, r1⟩ := B.pNeNatDegree (hζ 1)
  obtain ⟨s, s0, s1⟩ := exists_between r1
  have s2 := tendstoGtAtTop.trans s0
  obtain ⟨n, e, e1, e2, e3Impl⟩ := valuationEqOne_4 L (fun σ => B.iso (σ.restrictScalars K)) (norm_pos_iff.1 B.aIdentity) B.lt s1
  obtain ⟨M, hM⟩ : ∃ M : ℕ → IntermediateField K C, ∀ m, M m = adjoin K (insert (ζ m) (Set.range fun i => (e i : C))) :=
    ⟨_, fun _ => rfl⟩
  have hIntermediateField_3 : ∀ m (N : IntermediateField K C), M m ≤ N ↔ ζ m ∈ N ∧ ∀ i, (e i : C) ∈ N := fun m N => by
    rw [hM, adjoin_le_iff, Set.insert_subset_iff, Set.range_subset_iff]; rfl
  have wittVectorLow : ∀ m, K⟮ζ m⟯ ≤ M m := fun m => adjoin_simple_le_iff.2 ((hIntermediateField_3 m _).1 le_rfl).1
  have mulBoundInProof_3 := fun m => ((hIntermediateField_3 m _).1 le_rfl).2
  have fd : ∀ m, FiniteDimensional K (M m) := fun m => by
    haveI := ((Set.finite_range fun i => (e i : C)).insert (ζ m)).to_subtype
    rw [hM]
    exact finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have sp : ∀ y ∈ L, ∀ᶠ m in atTop, y ∈ Submodule.span K⟮ζ m⟯ (Set.range fun i => (e i : C)) := fun y hy => by
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (e2.ge (Submodule.mem_top (x := ⟨y, hy⟩)))
    refine (eventually_all.2 fun i => un _ (a i).2).mono fun m h => (Submodule.mem_span_range_iff_exists_fun _).2
      ⟨fun i => ⟨a i, h i⟩, Eq.trans ?_ (congrArg Subtype.val ha)⟩
    exact (AddSubmonoidClass.coe_finsetSum (fun i => a i • e i) _).symm
  have submoduleFrame_5 : ∀ᶠ m in atTop, ∀ y ∈ M m, y ∈ Submodule.span K⟮ζ m⟯ (Set.range fun i => (e i : C)) := by
    filter_upwards [sp 1 (one_mem _), eventually_all.2 fun i => eventually_all.2 fun j => sp _ (mul_mem (e i).2 (e j).2)]
      with m h1 h2 y hy
    let A := Submodule.toSubalgebra _ h1 fun a b x y => ((Submodule.span_mul_span _ _ _).trans_le (Submodule.span_le.2 (by
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩; exact h2 i j))) (Submodule.mul_mem_mul x y)
    rw [hM, ← mem_toSubalgebra, adjoin_toSubalgebra_of_isAlgebraic fun x _ => Algebra.IsAlgebraic.isAlgebraic x] at hy
    exact Algebra.adjoin_le (S := A.restrictScalars K) (Set.insert_subset
      (A.algebraMap_mem ⟨_, mem_adjoin_simple_self K _⟩) Submodule.subset_span) hy
  choose π p0 p1 p2 p3Impl using fun m => B.valuationIdentity_2 (M m)
  have valuationBound : ∀ m, ∀ y ∈ M m, ‖y‖ < 1 → ‖y‖ ≤ ‖π m‖ := fun m y hy y1Impl => by
    obtain rfl | y0Impl := eq_or_ne y 0
    · exact norm_zero.trans_le (norm_nonneg _)
    obtain ⟨k, hk⟩ := p3Impl m y hy y0Impl y1Impl.le
    exact hk.trans_le (pow_le_of_le_one (p1 m).le (p2 m).le fun z => y1Impl.ne (by rw [hk, z, pow_zero]))
  refine ⟨max (‖ζ 1 - 1‖ / s) ‖(p : C)‖, max_lt ((div_lt_one s2).2 s0) B.lt, fun x hx x1 => ?_⟩
  obtain ⟨m₀, h₀⟩ := eventually_atTop.1 ((sp x hx).and submoduleFrame_5)
  obtain ⟨m, m0, lt⟩ : ∃ m ≥ m₀, ‖π m‖ < ‖π (m + 1)‖ := by
    by_contra! c
    obtain ⟨k, hk⟩ := B.tendstoGtHyperfilter (p2 m₀)
    exact (hk _ (le_max_left k m₀) _ (hζ _)).not_ge ((valuationBound _ _ (sub_mem (wittVectorLow _ (mem_adjoin_simple_self K _)) (one_mem _))
      (B.pNeNatDegree (hζ _)).2).trans (Nat.le_induction le_rfl (fun j l ih => (c j l).trans ih) _ (le_max_right k m₀)))
  have le : M m ≤ M (m + 1) := (hIntermediateField_3 m _).2 ⟨wittVectorLow _ (mem _ _ _ (by omega) (hζ m).pow_eq_one), mulBoundInProof_3 _⟩
  have matrixInProof_62 : ζ (m + 1) ^ p ∈ M m := wittVectorLow m (mem m _ _ le_rfl (by rw [← pow_mul, ← pow_succ', (hζ _).pow_eq_one]))
  have z0 := (hζ (m + 1)).ne_zero (nz _).1
  have ir := X_pow_sub_C_irreducible_of_prime B.prime (a := (⟨_, matrixInProof_62⟩ : M m)) fun b hb => lt.not_ge (valuationBound m _ ((hIntermediateField_3 _ _).2 ⟨by
    have e : (b : C) ^ p = ζ (m + 1) ^ p := congrArg Subtype.val hb
    have b0Impl : (b : C) ≠ 0 := fun z => pow_ne_zero p z0 (by rw [← e, z, zero_pow B.prime.ne_zero])
    rw [← div_mul_cancel₀ (ζ (m + 1)) b0Impl]
    exact mul_mem (wittVectorLow m (mem m 1 _ (by omega) (by rw [pow_one, div_pow, e, div_self (pow_ne_zero p z0)]))) b.2, mulBoundInProof_3 m⟩ (p0 _)) (p2 _))
  have existsEqNegOfNatSmul : IsIntegral (M m) (ζ (m + 1)) := Algebra.IsIntegral.isIntegral _
  haveI := adjoin.finiteDimensional existsEqNegOfNatSmul
  obtain ⟨⟨N, hN⟩, S, τ, c1, c2⟩ := idealEqLog (M m)⟮ζ (m + 1)⟯ ((hIntermediateField_3 _ ((M m)⟮ζ (m + 1)⟯.restrictScalars K)).2
    ⟨mem_adjoin_simple_self (M m) _, fun i => IntermediateField.algebraMap_mem (M m)⟮ζ (m + 1)⟯ ⟨_, mulBoundInProof_3 m i⟩⟩ (p0 _))
  rw [adjoin.finrank existsEqNegOfNatSmul, ← minpoly.eq_of_irreducible_of_monic ir (by simp) (Polynomial.monic_X_pow_sub_C _ B.prime.ne_zero),
    Polynomial.natDegree_X_pow_sub_C] at c1
  replace c2 : N = ∏ i ∈ S, τ i (π (m + 1)) := c2
  have is : ∀ i y, ‖τ i y‖ = ‖y‖ := fun i => B.iso ((τ i).restrictScalars K)
  have n1 : ‖N‖ = ‖π (m + 1)‖ ^ p := by simp only [c2, norm_prod, is, Finset.prod_const, c1]
  have n2Impl : ‖N‖ = ‖π m‖ := by
    obtain ⟨j, hj⟩ := p3Impl m N hN (norm_pos_iff.1 ((pow_pos (p1 _) p).trans_eq n1.symm)) (n1.trans_le (pow_le_one₀ (p1 _).le (p2 _).le))
    obtain ⟨i, hi⟩ := p3Impl _ _ (le (p0 m)) (norm_pos_iff.1 (p1 m)) (p2 m).le
    have := pow_right_injective₀ (p1 _) (p2 _).ne (n1.symm.trans (hj.trans ((congrArg (· ^ j) hi).trans (pow_mul _ _ _).symm)))
    obtain ⟨-, a⟩ | ⟨-, a⟩ := Nat.prime_mul_iff.1 (this ▸ B.prime)
    · rw [hj, a, pow_one]
    · exact (lt.ne (by rw [hi, a, pow_one])).elim
  obtain ⟨z, a, b⟩ := B.finrankEqSubmodule le (le_max_right (‖ζ 1 - 1‖ / s) _) (lt_max_of_lt_right B.aIdentity) hN ((p1 m).trans_eq n2Impl.symm)
    (n2Impl.trans_lt (p2 m)) (n2Impl ▸ valuationBound m) (p0 _) (p2 _).le (le_max_of_le_left (by
      rw [c2, ← c1]
      refine fderivEqMul S _ (by positivity) (p2 _).le fun i => ⟨(is i _).trans_le (p2 _).le, ?_⟩
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((h₀ (m + 1) (by omega)).2 _ (p0 _))
      have valuationLePow := e3Impl (fun j => ⟨a j, aevalIdentity_14 _ (a j).2⟩) ((congrArg norm ((AddSubmonoidClass.coe_finsetSum _ _).trans ha)).trans_le
        (p2 _).le)
      rw [← ha, map_sum, ← Finset.sum_sub_distrib]
      refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
      show ‖τ i (a j * e j) - a j * e j‖ ≤ _
      rw [map_mul, show τ i (e j) = e j from (τ i).commutes ⟨_, mulBoundInProof_3 m j⟩, ← sub_mul]
      refine mulLeMax ((B.existsEquivPerm (hζ 1) (hζ (m + 1)) ((τ i).restrictScalars K) ((τ i).commutes ⟨_, matrixInProof_62⟩) (a j).2).trans ?_) (e1 j)
      rw [le_div_iff₀ s2, mul_assoc, mul_comm _ s]
      exact mul_le_of_le_one_right tendstoGtAtTop.le (valuationLePow j))) x (by
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (h₀ m m0).1
      exact sum_mem fun j _ => mul_mem (wittVectorLow m (a j).2) (mulBoundInProof_3 m j)) x1
  exact ⟨z, (hIntermediateField_3 _ (L.restrictScalars K)).2 ⟨L.algebraMap_mem ⟨_, aevalIdentity_14 _ (mem_adjoin_simple_self K _)⟩, fun i => (e i).2⟩ a, b⟩

end
end PureShimura.AffineHeightInlIdentityCondition.NormedFieldIsUltrametricDistTheory
