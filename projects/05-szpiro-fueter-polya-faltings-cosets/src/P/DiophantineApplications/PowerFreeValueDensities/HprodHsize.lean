module
public import P.DiophantineApplications.PowerFreeValueDensities.CorollariesUpdateConditionCondition3

@[expose] public section

noncomputable section

namespace Corollaries.PowerFreeValues

open MvPolynomial

private theorem mvPolynomialIdentity_65 {σ : Type*} (q : MvPolynomial σ ℚ) :
    ∃ (q₁ : MvPolynomial σ ℤ) (m : ℤ), m ≠ 0 ∧
      q₁.map (Int.castRingHom ℚ) = C (m : ℚ) * q := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨C a.num, a.den, by exact_mod_cast a.den_ne_zero, ?_⟩
    rw [map_C, ← C_mul]
    congr 1
    simp only [eq_intCast, Int.cast_natCast]
    rw [mul_comm, Rat.mul_den_eq_num]
  | add p q hp hq =>
    obtain ⟨p₁, m, hm, hp₁⟩ := hp
    obtain ⟨q₁, k, hk, hq₁⟩ := hq
    refine ⟨C k * p₁ + C m * q₁, m * k, mul_ne_zero hm hk, ?_⟩
    rw [map_add, map_mul, map_mul, map_C, map_C, hp₁, hq₁, Int.cast_mul, C_mul]
    simp only [eq_intCast]
    ring
  | mul_X p i hp =>
    obtain ⟨p₁, m, hm, hp₁⟩ := hp
    exact ⟨p₁ * X i, m, hm, by rw [map_mul, map_X, hp₁, mul_assoc]⟩

private theorem castRingHomEqTotalDegree {σ : Type*} (p : MvPolynomial σ ℤ) :
    (p.map (Int.castRingHom ℚ)).totalDegree = p.totalDegree := by
  simp only [totalDegree, support_map_of_injective _ (RingHom.injective_int (Int.castRingHom ℚ))]

private theorem primeLtTotalDegree_2 {N : ℕ} {p : MvPolynomial (Fin N) ℤ}
    (hp : 0 < p.totalDegree) :
    ∃ π : MvPolynomial (Fin N) ℤ, Prime π ∧ 0 < π.totalDegree ∧ π ∣ p := by
  classical
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
  obtain ⟨f, hprime, hassoc⟩ := UniqueFactorizationMonoid.exists_prime_factors p hp0
  by_contra hno
  push Not at hno
  have hdegImpl : ∀ π ∈ f, π.totalDegree = 0 := fun π hπ => by
    by_contra h
    exact hno π (hprime π hπ) (Nat.pos_of_ne_zero h) ((Multiset.dvd_prod hπ).trans hassoc.dvd)
  have hprodImpl : f.prod.totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((totalDegree_multiset_prod f).trans (le_of_eq ?_))
    refine Multiset.sum_eq_zero fun d hd => ?_
    obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.mp hd
    exact hdegImpl π hπ
  obtain ⟨u, hu⟩ := hassoc
  have hu0 : (u : MvPolynomial (Fin N) ℤ).totalDegree = 0 :=
    (isUnit_iff_totalDegree_of_isReduced.mp u.isUnit).2
  have := totalDegree_mul f.prod (u : MvPolynomial (Fin N) ℤ)
  rw [hu] at this
  omega

private theorem primeLtTotalDegree {N : ℕ} {A B : MvPolynomial (Fin N) ℤ} (hA : A ≠ 0)
    (h : ¬ MvPolynomialCastRingHomCondition ![A, B]) :
    ∃ π : MvPolynomial (Fin N) ℤ, Prime π ∧ 0 < π.totalDegree ∧ π ∣ A ∧ π ∣ B := by
  unfold MvPolynomialCastRingHomCondition at h
  push Not at h
  obtain ⟨q, hq, hLogBound_46⟩ := h
  have hinj : Function.Injective (map (σ := Fin N) (Int.castRingHom ℚ)) :=
    map_injective _ (RingHom.injective_int (Int.castRingHom ℚ))
  have hqA : q ∣ A.map (Int.castRingHom ℚ) := by simpa using hq 0
  have coeffInProof_55 : q ∣ B.map (Int.castRingHom ℚ) := by simpa using hq 1
  have isCoprimeAlgebraMap_2 : A.map (Int.castRingHom ℚ) ≠ 0 := fun h0 => hA (hinj (by rw [h0, map_zero]))
  have hq0Impl : q ≠ 0 := by
    rintro rfl
    exact isCoprimeAlgebraMap_2 (zero_dvd_iff.mp hqA)
  have hPolynomialIntegral : 0 < q.totalDegree := by
    by_contra h0
    apply hLogBound_46
    have hC := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_not_pos h0)
    rw [isUnit_iff_totalDegree_of_isReduced]
    refine ⟨isUnit_iff_ne_zero.mpr fun hc => hq0Impl ?_, Nat.eq_zero_of_not_pos h0⟩
    rw [hC, hc, C_0]
  obtain ⟨q₁, m, hm, hq₁⟩ := mvPolynomialIdentity_65 q
  have hTotalDegreeIdentity_6 : q₁.totalDegree = q.totalDegree := by
    rw [← castRingHomEqTotalDegree, hq₁, totalDegree_mul_of_isDomain (by simpa using hm) hq0Impl,
      totalDegree_C, zero_add]
  obtain ⟨π, hπ, hIsUnitIffTotalDegreeOfIsReduced, hAlgebraMapEqIsPrime⟩ := primeLtTotalDegree_2 (hTotalDegreeIdentity_6 ▸ hPolynomialIntegral)
  have key : ∀ P : MvPolynomial (Fin N) ℤ, q ∣ P.map (Int.castRingHom ℚ) → π ∣ P := by
    rintro P ⟨r, hr⟩
    obtain ⟨r₁, k, hk, hr₁⟩ := mvPolynomialIdentity_65 r
    have hprodImpl : q₁ * r₁ = C (m * k) * P := by
      apply hinj
      simp only [map_mul, map_C, hq₁, hr₁, hr]
      simp only [eq_intCast]
      ring
    have hπ' : π ∣ C (m * k) * P := hprodImpl ▸ dvd_mul_of_dvd_left hAlgebraMapEqIsPrime r₁
    rcases hπ.dvd_or_dvd hπ' with hc | hc
    · have := totalDegree_le_of_dvd_of_isDomain hc (by simpa using mul_ne_zero hm hk)
      rw [totalDegree_C] at this
      omega
    · exact hc
  exact ⟨π, hπ, hIsUnitIffTotalDegreeOfIsReduced, key A hqA, key B coeffInProof_55⟩

private theorem totalDegreeEqMul {N : ℕ} (d : ℕ) :
    ∀ A B : MvPolynomial (Fin N) ℤ, A ≠ 0 → A.totalDegree ≤ d →
      ∃ g a b : MvPolynomial (Fin N) ℤ, A = g * a ∧ B = g * b ∧ MvPolynomialCastRingHomCondition ![a, b] := by
  induction d with
  | zero =>
    intro A B hA hd
    refine ⟨1, A, B, (one_mul A).symm, (one_mul B).symm, ?_⟩
    by_contra h
    obtain ⟨π, -, hIsUnitIffTotalDegreeOfIsReduced, hAMembership_3, -⟩ := primeLtTotalDegree hA h
    have := totalDegree_le_of_dvd_of_isDomain hAMembership_3 hA
    omega
  | succ d ih =>
    intro A B hA hd
    by_cases h : MvPolynomialCastRingHomCondition ![A, B]
    · exact ⟨1, A, B, (one_mul A).symm, (one_mul B).symm, h⟩
    obtain ⟨π, hπ, hIsUnitIffTotalDegreeOfIsReduced, ⟨A', rfl⟩, ⟨B', rfl⟩⟩ := primeLtTotalDegree hA h
    have hA' : A' ≠ 0 := right_ne_zero_of_mul hA
    have hdegImpl := totalDegree_mul_of_isDomain hπ.ne_zero hA'
    obtain ⟨g, a, b, rfl, rfl, hab⟩ := ih A' B' hA' (by omega)
    exact ⟨π * g, a, b, by ring, by ring, hab⟩

private theorem corollariesUpdateCondition_33 {σ : Type*} {e e' H H' : ℕ} {P : MvPolynomial σ ℤ}
    (h : HasDegreeCoeffBound e H P) (he : e ≤ e') (hH : H ≤ H') : HasDegreeCoeffBound e' H' P :=
  ⟨h.1.trans he, fun s => (h.2 s).trans (by exact_mod_cast hH)⟩

private theorem hBoundInProof_8 (n e H : ℕ) : H ≤ corollariesUpdateCondition_11 n e H := by
  unfold corollariesUpdateCondition_11
  have h1 : 1 ≤ 2 ^ ((e + 1) ^ n) := Nat.one_le_two_pow
  have h2 : 1 ≤ (e + 1) ^ n := Nat.one_le_pow _ _ (Nat.succ_pos e)
  calc H = 1 * (1 * H) := by ring
    _ ≤ _ := Nat.mul_le_mul h1 (Nat.mul_le_mul h2 le_rfl)

private theorem addEqPow_54 (s n e H : ℕ) :
    corollariesUpdateCondition_20 (s + 1) n e H = (corollariesUpdateCondition_4 e + 1) ^ n *
      corollariesUpdateCondition_6 n e (corollariesUpdateCondition_11 (n + 1) e H) *
        corollariesUpdateCondition_20 s n e (corollariesUpdateCondition_11 (n + 1) e H) + H := rfl

private theorem addBound_730 (n e s : ℕ) :
    ∀ H, corollariesUpdateCondition_20 s n e H ≤ corollariesUpdateCondition_20 (s + 1) n e H := by
  induction s with
  | zero =>
    intro H
    rw [addEqPow_54]
    exact Nat.le_add_left _ _
  | succ s ih =>
    intro H
    rw [addEqPow_54 s, addEqPow_54 (s + 1)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (ih _)) _

private theorem mvPolynomialNeRename (hprodImpl : MvPolynomialCondition_8) (helimInProof_7 : MvPolynomialCondition_23)
    (pairInProof_27 : MvPolynomialRenameCondition_4) (n e : ℕ) :
    ∀ (s : ℕ) (G : Fin (s + 1) → MvPolynomial (Fin (n + 1)) ℤ) (H : ℕ), MvPolynomialCastRingHomCondition G →
      (∀ i, HasDegreeCoeffBound e H (G i)) →
        ∃ (u : Fin (s + 1) → MvPolynomial (Fin (n + 1)) ℤ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 ∧
          ∑ i, u i * G i = rename Fin.succ R ∧
          HasDegreeCoeffBound (corollariesUpdateCondition_26 (s + 1) e) (corollariesUpdateCondition_20 (s + 1) n e H) R := by
  intro s
  induction s with
  | zero =>
    intro G H hG hsize
    have hu : IsUnit ((G 0).map (Int.castRingHom ℚ)) :=
      hG _ (Fin.forall_fin_succ.mpr ⟨dvd_rfl, fun i => i.elim0⟩)
    have hdegImpl : (G 0).totalDegree = 0 := by
      rw [← castRingHomEqTotalDegree]
      exact (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    have hG0Impl : G 0 ≠ 0 := by
      intro h
      rw [h, map_zero] at hu
      exact not_isUnit_zero hu
    have hC := totalDegree_eq_zero_iff_eq_C.mp hdegImpl
    have hR : C ((G 0).coeff 0) ≠ (0 : MvPolynomial (Fin n) ℤ) := fun h =>
      hG0Impl (hC.trans (by rw [C_eq_zero] at h ⊢; exact h))
    refine ⟨fun _ => 1, C ((G 0).coeff 0), hR, ?_, ?_⟩
    · rw [Fin.sum_univ_one, one_mul, rename_C]
      exact hC
    · refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, fun m => ?_⟩
      have hH : H ≤ corollariesUpdateCondition_20 (0 + 1) n e H := by
        rw [addEqPow_54]
        exact Nat.le_add_left _ _
      rw [coeff_C]
      split_ifs
      · exact ((hsize 0).2 0).trans (by exact_mod_cast hH)
      · simp
  | succ s ih =>
    intro G H hG hsize
    by_cases hG0Impl : G 0 = 0
    · have htail : MvPolynomialCastRingHomCondition fun i : Fin (s + 1) => G i.succ := by
        intro q hq
        refine hG q (Fin.forall_fin_succ.mpr ⟨?_, hq⟩)
        rw [hG0Impl, map_zero]
        exact dvd_zero q
      obtain ⟨u, R, hR, hsum, hHsize_9⟩ := ih (fun i => G i.succ) H htail fun i => hsize _
      refine ⟨Fin.cons 0 u, R, hR, ?_, corollariesUpdateCondition_33 hHsize_9 ?_ (addBound_730 n e _ H)⟩
      · rw [Fin.sum_univ_succ]
        simpa [hG0Impl] using hsum
      · unfold corollariesUpdateCondition_26
        exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    obtain ⟨g, a₀, a₁, h0, h1, hcop⟩ := totalDegreeEqMul _ (G 0) (G 1) hG0Impl le_rfl
    have hg0 : g ≠ 0 := left_ne_zero_of_mul (h0 ▸ hG0Impl)
    have hAlgOfSizeEqBy_9 : HasDegreeCoeffBound e (corollariesUpdateCondition_11 (n + 1) e H) g :=
      helimInProof_7 (n + 1) (G 0) g a₀ e H h0 hG0Impl (hsize 0)
    have hAddIdentity_401 : HasDegreeCoeffBound e (corollariesUpdateCondition_11 (n + 1) e H) a₀ :=
      helimInProof_7 (n + 1) (G 0) a₀ g e H (by rw [h0, mul_comm]) hG0Impl (hsize 0)
    have hAddEqBy_129 : HasDegreeCoeffBound e (corollariesUpdateCondition_11 (n + 1) e H) a₁ := by
      by_cases hG1Impl : G 1 = 0
      · have ha : a₁ = 0 := (mul_eq_zero.mp (h1.symm.trans hG1Impl)).resolve_left hg0
        subst ha
        exact ⟨by simp, fun m => by simp⟩
      · exact helimInProof_7 (n + 1) (G 1) a₁ g e H (by rw [h1, mul_comm]) hG1Impl (hsize 1)
    obtain ⟨α, β, r, hr, hαβ, hAlgOfSizeIdentity_21⟩ :=
      pairInProof_27 n a₀ a₁ e (corollariesUpdateCondition_11 (n + 1) e H) hcop hAddIdentity_401 hAddEqBy_129
    let F : Fin (s + 1) → MvPolynomial (Fin (n + 1)) ℤ := Fin.cons g fun i => G i.succ.succ
    have hByIdentity_599 : MvPolynomialCastRingHomCondition F := by
      intro q hq
      apply hG q
      have hEvalIdeal : q ∣ g.map (Int.castRingHom ℚ) := by simpa [F] using hq 0
      refine Fin.forall_fin_succ.mpr ⟨?_, Fin.forall_fin_succ.mpr ⟨?_, fun i => ?_⟩⟩
      · rw [h0, map_mul]
        exact hEvalIdeal.mul_right _
      · rw [Fin.succ_zero_eq_one, h1, map_mul]
        exact hEvalIdeal.mul_right _
      · simpa [F] using hq i.succ
    have hAddEqBy_189 : ∀ i, HasDegreeCoeffBound e (corollariesUpdateCondition_11 (n + 1) e H) (F i) := by
      refine Fin.forall_fin_succ.mpr ⟨?_, fun i => ?_⟩
      · simpa [F] using hAlgOfSizeEqBy_9
      · simpa [F] using corollariesUpdateCondition_33 (hsize _) le_rfl (hBoundInProof_8 _ _ _)
    obtain ⟨w, R', hR', hExpBound_14, hHR_7⟩ := ih F (corollariesUpdateCondition_11 (n + 1) e H) hByIdentity_599 hAddEqBy_189
    refine ⟨Fin.cons (w 0 * α) (Fin.cons (w 0 * β) fun i => rename Fin.succ r * w i.succ),
      r * R', mul_ne_zero hr hR', ?_, ?_⟩
    · rw [map_mul, ← hExpBound_14]
      simp only [Fin.sum_univ_succ, F, Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one, h0,
        h1]
      rw [mul_add, Finset.mul_sum]
      simp only [mul_assoc]
      rw [← hαβ]
      ring
    · refine corollariesUpdateCondition_33 (hprodImpl n r R' _ _ _ _ hAlgOfSizeIdentity_21 hHR_7) (le_of_eq ?_) ?_
      · unfold corollariesUpdateCondition_26
        ring
      · rw [addEqPow_54 (s + 1)]
        exact Nat.le_add_right _ _

theorem hprodHsize : CorollariesUpdateConditionCondition_21 := by
  intro hprodImpl helimInProof_7 pairInProof_27 n s G e H hG hsize
  cases s with
  | zero =>
    exfalso
    have hu : IsUnit (X 0 : MvPolynomial (Fin (n + 1)) ℚ) := hG _ fun i => i.elim0
    have := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    rw [totalDegree_X] at this
    exact one_ne_zero this
  | succ s => exact mvPolynomialNeRename hprodImpl helimInProof_7 pairInProof_27 n e s G H hG hsize

end Corollaries.PowerFreeValues
