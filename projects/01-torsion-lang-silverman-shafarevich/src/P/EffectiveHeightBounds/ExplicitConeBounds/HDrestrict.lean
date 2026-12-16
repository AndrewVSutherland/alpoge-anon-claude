module
public import P.EffectiveHeightBounds.ExplicitConeBounds.ConeConditionCondition
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.CurveReduction.EffectiveFormImpl

private theorem aevalEqEval_11 {σ : Type} (z : σ → ℤ) (p : MvPolynomial σ ℤ) :
    aeval (fun i => (z i : ℚ)) p = (eval z p : ℚ) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem algebraMapLeTotalDegree {σ S : Type} [CommRing S] (f : ℤ →+* S)
    (p : MvPolynomial σ ℤ) : (map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

private theorem supportLeTotalDegree {σ : Type} [Fintype σ] {P : MvPolynomial σ ℤ} {d : ℕ}
    (hP : P.totalDegree ≤ d) : P.support.card ≤ (d + 1) ^ Fintype.card σ := by
  classical
  have hmaps : ∀ m ∈ P.support,
      (fun i => m i) ∈ Fintype.piFinset fun _ : σ => Finset.range (d + 1) := by
    intro m hm
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine le_trans ?_ ((le_totalDegree hm).trans hP)
    by_cases hi : m i = 0
    · rw [hi]; exact Nat.zero_le _
    · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hi)
  calc P.support.card ≤ (Fintype.piFinset fun _ : σ => Finset.range (d + 1)).card :=
        Finset.card_le_card_of_injOn (fun m => fun i => m i) (fun m hm => hmaps m hm)
          (fun m _ m' _ h => Finsupp.ext fun i => congrFun h i)
    _ = (d + 1) ^ Fintype.card σ := by simp [Fintype.card_piFinset]

private theorem boundedDegree_93 {σ : Type} [Fintype σ] {P : MvPolynomial σ ℤ} {d c n g : ℕ}
    (hcard : Fintype.card σ ≤ n) (hdegImpl : P.totalDegree ≤ d) (hc : ∀ a, |P.coeff a| ≤ c)
    (torsionPoints : d ≤ g) (hnorm : c * (d + 1) ^ n ≤ 2 ^ g) : Bounded g P := by
  refine ⟨hdegImpl.trans torsionPoints, ?_⟩
  calc ∑ a ∈ P.support, (P.coeff a).natAbs ≤ ∑ _a ∈ P.support, c :=
        Finset.sum_le_sum fun a _ => by
          have h := hc a
          rw [← Int.natCast_natAbs] at h
          exact_mod_cast h
    _ = P.support.card * c := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (d + 1) ^ n * c := Nat.mul_le_mul_right _
        ((supportLeTotalDegree hdegImpl).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hcard))
    _ ≤ 2 ^ g := by rw [Nat.mul_comm]; exact hnorm

private theorem powBoundInProof_1387 (m d n : ℕ) : m * (d + 1) ^ n ≤ 2 ^ (m + d * n) := by
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left Nat.lt_two_pow_self _)

private theorem boundedDegree_127 {σ : Type} {g g' k : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : Bounded g P) (hQ : Bounded g' Q) : Bounded (k * g + g') (P ^ k * Q) :=
  (boundedDegree_2 σ σ (k * g) g' (P ^ k) Q).2.2.2.2.2.2.1
    ((boundedDegree_2 σ σ g g P P).2.2.2.2.2.2.2.1 hP k) hQ

private theorem boundedDegree_15 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P :=
  (boundedDegree_2 σ σ g g' P P).1 h hP

theorem hDrestrict_3 : ArithmeticEffectiveFormCondition_21 := by
  intro G₁ G₂ T subringMvPolynomial_2 arithmeticEffectiveForm_62 hSpaceHchart_2 hMem arithmeticInProof_372 ι κ _ _ _ ρ D N hρ hNatDegreeIdentity_6 hDrestrict z hz hDz
  obtain ⟨hCardEqHbound, hCardIdentity_8, hLogEqS⟩ := hρ
  obtain ⟨g₀, hg₀⟩ : ∃ g, g = arithmeticAbelianHeights_113 N := ⟨_, rfl⟩
  obtain ⟨s₁, hs₁⟩ : ∃ s, s = arithmeticAbelianHeights_6 (G₁ g₀) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = T s₁ * (N + 1) := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g, g = (a + 1) * (s₁ + 1) * (g₀ + 1) + 2 := ⟨_, rfl⟩
  have hsize : arithmeticAbelianHeights_93 G₁ G₂ T N = s₁ + G₂ g₂ ^ N * 2 ^ s₁ := by
    subst hg₀ hs₁ ha hg₂; rfl
  rw [hsize]
  have hDependent_19 : N ≤ g₀ := by rw [hg₀, arithmeticAbelianHeights_113]; nlinarith
  have hAddIdentity_224 : 2 * N + 1 ≤ g₀ := by rw [hg₀, arithmeticAbelianHeights_113]; nlinarith
  have hByIdentity_410 : g₀ ≤ g₂ := by
    rw [hg₂]; nlinarith [Nat.zero_le (a * s₁ * g₀), Nat.zero_le (a * g₀), Nat.zero_le (s₁ * g₀)]
  have hPowIdentity_392 : N * (N + 1) ^ N ≤ 2 ^ g₀ :=
    (powBoundInProof_1387 N N N).trans
      (Nat.pow_le_pow_right two_pos (by rw [hg₀, arithmeticAbelianHeights_113]; nlinarith))
  have hMvPolynomialEqZero : G₁ g₀ ≤ s₁ := by
    rw [hs₁, arithmeticAbelianHeights_6]; exact Nat.le_add_left_of_le (Nat.le_mul_of_pos_left _ two_pos)
  have hAddEqBy_113 : s₁ + s₁ * N ≤ g₂ := by
    have h1 : s₁ * (N + 1) ≤ (s₁ + 1) * (g₀ + 1) :=
      Nat.mul_le_mul (Nat.le_succ _) (Nat.succ_le_succ hDependent_19)
    have h2 : (s₁ + 1) * (g₀ + 1) ≤ (a + 1) * (s₁ + 1) * (g₀ + 1) := by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    rw [hg₂]; nlinarith
  have hAddEqBy_31 : a * G₁ g₀ + g₀ ≤ g₂ := by
    have := Nat.mul_le_mul_left a hMvPolynomialEqZero
    rw [hg₂]
    nlinarith [Nat.zero_le (a * s₁ * g₀), Nat.zero_le (a * g₀), Nat.zero_le (s₁ * g₀)]
  have hBBound_9 : ∀ j, Bounded g₀ (ρ j) := fun j =>
    boundedDegree_93 hCardEqHbound (hLogEqS j).1 (hLogEqS j).2 hDependent_19 hPowIdentity_392
  have hbal : Bounded g₀ D := boundedDegree_93 hCardEqHbound hNatDegreeIdentity_6 hDrestrict hDependent_19 hPowIdentity_392
  obtain ⟨𝒟, hRange_6, hRange_7⟩ := arithmeticEffectiveForm_62 ι ℚ g₀ (Set.range ρ) D (fun i => (z i : ℚ))
    (hCardEqHbound.trans hDependent_19) (by rintro _ ⟨j, rfl⟩; exact hBBound_9 j) hbal
    (by rintro _ ⟨j, rfl⟩; rw [aevalEqEval_11, hz j, Int.cast_zero])
    (by rw [aevalEqEval_11]; exact_mod_cast hDz)
  obtain ⟨V₀, hDependent_24, hDependent_23, hDependent_22⟩ := hSpaceHchart_2 ι 𝒟 (G₁ g₀) hRange_6
  rw [← hs₁] at hDependent_24
  have hvan : ∀ (S : Type) [Field S] (x : ι → S), (∀ i, aeval x (V₀.eqn i) = 0) →
      aeval x V₀.Δ ≠ 0 → ∀ j, aeval x (ρ j) = 0 := by
    intro S _ x hx hΔ j
    have hrel : AevalCondition_7 (Set.range 𝒟.rel) x := by
      rintro _ ⟨l, rfl⟩
      have hle : Ideal.span (Set.range V₀.eqn) ≤
          RingHom.ker (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] S) := by
        rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact RingHom.mem_ker.mpr (hx i)
      exact RingHom.mem_ker.mp (hle (by rw [hDependent_22]; exact Ideal.subset_span ⟨l, rfl⟩))
    exact hRange_7.inside S x hrel (by rwa [← hDependent_23]) _ ⟨j, rfl⟩
  have hValuedStrictBound : ∀ j, ∃ y : V₀.dependent → MvPolynomial ι ℚ,
      map (Int.castRingHom ℚ) (V₀.Δ ^ a * ρ j) =
        ∑ i, map (Int.castRingHom ℚ) (V₀.eqn i) * y i := by
    intro j
    obtain ⟨c, -, hc⟩ := hMem ι V₀ s₁ hDependent_24 ℚ (map (Int.castRingHom ℚ) (ρ j)) (by
      intro S _ _ x hx hΔ
      rw [← algebraMap_int_eq, aeval_map_algebraMap]
      exact hvan S x hx hΔ j)
    set e := T s₁ * ((map (Int.castRingHom ℚ) (ρ j)).totalDegree + 1) with measurableEquivPiFinSuccAbove
    have he : e ≤ a := by
      rw [measurableEquivPiFinSuccAbove, ha]
      exact Nat.mul_le_mul_left _ (Nat.succ_le_succ ((algebraMapLeTotalDegree _ _).trans (hLogEqS j).1))
    have hpowImpl : map (Int.castRingHom ℚ) V₀.Δ ^ a =
        map (Int.castRingHom ℚ) V₀.Δ ^ (a - e) * map (Int.castRingHom ℚ) V₀.Δ ^ e := by
      rw [← pow_add, Nat.sub_add_cancel he]
    refine ⟨fun i => map (Int.castRingHom ℚ) V₀.Δ ^ (a - e) * c i, ?_⟩
    rw [map_mul, map_pow, hpowImpl, mul_assoc, hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hCardEqBy_174 : Fintype.card ι + Fintype.card Unit + Fintype.card V₀.dependent ≤ g₂ := by
    rw [Fintype.card_unit, Fintype.card_coe]
    have := V₀.dependent.card_le_univ
    omega
  have hBoundedDegreeIdentity_32 : ∀ i, Bounded g₂ (V₀.eqn i) := fun i =>
    boundedDegree_93 hCardEqHbound (hDependent_24.2.1 i).1 (hDependent_24.2.1 i).2 (by omega)
      ((powBoundInProof_1387 s₁ s₁ N).trans (Nat.pow_le_pow_right two_pos hAddEqBy_113))
  have hStepEqLeISup : ∀ j, Bounded g₂ (V₀.Δ ^ a * ρ j) := fun j => by
    rw [hDependent_23]; exact boundedDegree_15 hAddEqBy_31 (boundedDegree_127 hRange_6.boundedDegree_26 (hBBound_9 j))
  have aevalElim_16 : ∀ j, ∃ (M : ℕ) (y : V₀.dependent → MvPolynomial ι ℤ), 0 < M ∧ M ≤ G₂ g₂ ∧
      ∑ i, V₀.eqn i * y i = M • (V₀.Δ ^ a * ρ j) := by
    intro j
    obtain ⟨y, hy⟩ := hValuedStrictBound j
    obtain ⟨M, x, hM0Impl, hM, -, hx⟩ := arithmeticInProof_372 g₂ ι Unit V₀.dependent
      (Matrix.of fun _ i => V₀.eqn i) (fun _ => V₀.Δ ^ a * ρ j)
      ⟨hCardEqBy_174, fun _ i => hBoundedDegreeIdentity_32 i⟩ (fun _ => hStepEqLeISup j) ⟨y, funext fun _ => by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
          Function.comp_apply]
        exact hy.symm⟩
    refine ⟨M, x, hM0Impl, hM, ?_⟩
    have := congrFun hx ()
    simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply] using this
  choose M y hM0Impl hM hy using aevalElim_16
  have hPle : (∏ j, M j) * s₁ ≤ s₁ + G₂ g₂ ^ N * 2 ^ s₁ := by
    by_cases hG : G₂ g₂ = 0
    · have h1 : ∏ j, M j = 1 := Finset.prod_eq_one fun j _ => by
        have := hM0Impl j; have := hM j; omega
      rw [h1]; omega
    · have h1 : ∏ j, M j ≤ G₂ g₂ ^ N :=
        calc ∏ j, M j ≤ ∏ _j : κ, G₂ g₂ :=
              Finset.prod_le_prod fun j _ => hM j
          _ = G₂ g₂ ^ Fintype.card κ := by rw [Finset.prod_const, Finset.card_univ]
          _ ≤ G₂ g₂ ^ N := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hG) hCardIdentity_8
      calc (∏ j, M j) * s₁ ≤ G₂ g₂ ^ N * 2 ^ s₁ :=
            Nat.mul_le_mul h1 Nat.lt_two_pow_self.le
        _ ≤ s₁ + G₂ g₂ ^ N * 2 ^ s₁ := Nat.le_add_left _ _
  have hEvalIdentity_58 : ∀ i, eval z (V₀.eqn i) = 0 := by
    intro i
    have hle : Ideal.span (Set.range 𝒟.rel) ≤
        RingHom.ker (aeval (fun l => (z l : ℚ)) : MvPolynomial ι ℤ →ₐ[ℤ] ℚ) := by
      rw [Ideal.span_le]; rintro _ ⟨l, rfl⟩; exact RingHom.mem_ker.mpr (hRange_7.zero _ ⟨l, rfl⟩)
    have h := RingHom.mem_ker.mp (hle (by rw [← hDependent_22]; exact Ideal.subset_span ⟨i, rfl⟩))
    rw [aevalEqEval_11] at h
    exact_mod_cast h
  have hEIdentity_2 : eval z V₀.Δ ≠ 0 := by
    have h := hRange_7.ne_zero
    rw [← hDependent_23, aevalEqEval_11] at h
    exact_mod_cast h
  refine ⟨⟨V₀.dependent, V₀.eqn, C ((∏ j, M j : ℕ) : ℤ) * V₀.Δ,
    V₀.hMatrixDivisibility.trans (dvd_mul_left _ _)⟩, ?_, hEvalIdentity_58, ?_, ?_⟩
  · refine ⟨hDependent_24.1.trans (Nat.le_add_right _ _), fun i => ⟨(hDependent_24.2.1 i).1.trans
      (Nat.le_add_right _ _), fun m => le_trans ((hDependent_24.2.1 i).2 m)
        (by exact_mod_cast Nat.le_add_right s₁ _)⟩, ?_, ?_⟩
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact hDependent_24.2.2.1.trans (Nat.le_add_right _ _)
    · intro m
      dsimp only
      rw [coeff_C_mul, abs_mul, Nat.abs_cast]
      calc ((∏ j, M j : ℕ) : ℤ) * |V₀.Δ.coeff m| ≤ ((∏ j, M j : ℕ) : ℤ) * (s₁ : ℤ) :=
            mul_le_mul_of_nonneg_left (hDependent_24.2.2.2 m) (Nat.cast_nonneg _)
        _ ≤ _ := by exact_mod_cast hPle
  · dsimp only
    rw [eval_mul, eval_C]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => (hM0Impl j).ne'))
      hEIdentity_2
  · intro R _ x hx hΔ
    dsimp only at hx hΔ
    rw [map_mul, aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_natCast] at hΔ
    obtain ⟨hAsIdealIff, squarefreeInProof_10⟩ := IsUnit.mul_iff.mp hΔ
    have boundedDegree_139 : ∀ j, IsUnit (M j : R) := fun j =>
      isUnit_of_dvd_unit (Nat.cast_dvd_cast (Finset.dvd_prod_of_mem M (Finset.mem_univ j))) hAsIdealIff
    refine ⟨fun j => ?_, isUnit_of_dvd_unit (map_dvd (aeval x) (by rw [hDependent_23]; exact hRange_7.dvd)) squarefreeInProof_10⟩
    have h := congrArg (aeval x) (hy j)
    simp only [map_sum, map_mul, map_pow, hx, zero_mul, Finset.sum_const_zero,
      nsmul_eq_mul, map_natCast] at h
    rw [← mul_assoc] at h
    exact ((boundedDegree_139 j).mul (squarefreeInProof_10.pow a)).mul_right_eq_zero.mp h.symm

end Arithmetic.AbelianHeights
