module
public import P.EffectiveHeightBounds.EffectiveElimination.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

private theorem totalDegreeBound_6 {σ R S : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial σ R) : (map φ p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset φ p)

private theorem degreeOfLtD {σ R S : Type} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    {p : MvPolynomial σ R} {y : σ} {d : ℕ} (hd : 0 < d) (hp : p.degreeOf y < d) :
    (map φ p).degreeOf y < d := by
  rw [degreeOf_lt_iff hd] at hp ⊢
  exact fun m hm => hp m (support_map_subset φ p hm)

private theorem totalDegreeBound_43 {σ R : Type} [CommRing R] (x : σ)
    (p h : MvPolynomial σ R) (hx : x ∉ h.vars) : h.totalDegree ≤ (p * X x - h).totalDegree := by
  classical
  refine Finset.sup_le fun m hm => le_totalDegree ?_
  have hm0 : m x = 0 := mem_support_notMem_vars_zero hm hx
  rw [mem_support_iff, coeff_sub, coeff_mul_X']
  simpa [hm0] using mem_support_iff.mp hm

private theorem aevalIdentity_69 {σ K S : Type} [Field K] [Field S] [Algebra K S] (x : σ → S)
    (p : MvPolynomial σ ℤ) : aeval x (map (Int.castRingHom K) p) = aeval x p := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]

private theorem totalDegreeLeMul_10 {σ R : Type} [CommSemiring R] {p : MvPolynomial σ R}
    {b : ℕ} (k : ℕ) (hp : p.totalDegree ≤ b) : (p ^ k).totalDegree ≤ k * b :=
  (totalDegree_pow p k).trans (Nat.mul_le_mul_left k hp)

private theorem addBound_681 (k e m s N : ℕ) (hkN : k + (e + m + 1) = N) :
    k * s + e * s + m * s + e * (s + 1) ≤ 8 * (s + 2) * N ∧
      k * s + e * s + m * s + e * s + (m + 1) * (s + 1) ≤ 8 * (s + 2) * N := by
  subst hkN
  constructor <;> nlinarith [Nat.zero_le (s * k), Nat.zero_le (s * e), Nat.zero_le (s * m)]

theorem hprimHsize : ArithmeticAbelianHeightsCondition_170 := by
  intro hgateInProof hprimHsize_2 naturalInProof_68 ι _ _ V s hprim hsize K _ f hf
  obtain ⟨P⟩ := hprim
  obtain ⟨-, hConeMemRange, hTotalDegreeLePow_2, -⟩ := hsize
  obtain ⟨D, hD⟩ : ∃ D, map (Int.castRingHom K) V.Δ = D := ⟨_, rfl⟩
  simp only [hD, dependentInProof_6, dependentInProof_4]
  set n := f.totalDegree with hn
  set N := (s + 2) ^ 2 * (n + 1) with hN
  by_cases hD0 : D = 0
  · refine ⟨0, fun i => by simp, ?_⟩
    rw [hD0, zero_pow (by positivity), zero_mul]
    simp
  have hNatDegreeIdentity_6 : D.totalDegree ≤ s := hD ▸ (totalDegreeBound_6 _ _).trans hTotalDegreeLePow_2
  obtain ⟨α, hα⟩ := P.hLeadingDivisibility
  obtain ⟨β, hβ⟩ := P.hDenominatorDivisibility
  set a := map (Int.castRingHom K) P.leading with ha
  set δ := map (Int.castRingHom K) P.denominator with hδ
  set α' := map (Int.castRingHom K) α with hα'
  set β' := map (Int.castRingHom K) β with hβ'
  have hDa : D = a * α' := by rw [← hD, hα, map_mul]
  have hDb : D = δ * β' := by rw [← hD, hβ, map_mul]
  have hSubmoduleIdentity_13 : a.totalDegree ≤ s :=
    (totalDegree_le_of_dvd_of_isDomain ⟨α', hDa⟩ hD0).trans hNatDegreeIdentity_6
  have hTotalDegreeIdentity_12 : δ.totalDegree ≤ s :=
    (totalDegree_le_of_dvd_of_isDomain ⟨β', hDb⟩ hD0).trans hNatDegreeIdentity_6
  have hTotalDegreeIdentity_14 : α'.totalDegree ≤ s :=
    (totalDegree_le_of_dvd_of_isDomain ⟨a, by rw [hDa, mul_comm]⟩ hD0).trans hNatDegreeIdentity_6
  have hTotalDegreeIdentity_18 : β'.totalDegree ≤ s :=
    (totalDegree_le_of_dvd_of_isDomain ⟨δ, by rw [hDb, mul_comm]⟩ hD0).trans hNatDegreeIdentity_6
  set X' := V.dependent.erase P.towerImpl with hX'
  set num : ι → MvPolynomial ι K := fun x => map (Int.castRingHom K) (P.aevalDistinct_3 x) with hnum
  have hNumEqTower : ∀ x ∈ X', ∀ v ∈ (num x).vars, v ∉ V.dependent ∨ v = P.towerImpl := fun x hx v hvImpl =>
    P.dependentTower x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx) v (vars_map _ _ hvImpl)
  have hVarsMap : ∀ x (hx : x ∈ X'),
      map (Int.castRingHom K) (V.eqn ⟨x, Finset.mem_of_mem_erase hx⟩) = δ * X x - num x := by
    intro x hx
    rw [P.hTowerDistinct ⟨x, Finset.mem_of_mem_erase hx⟩ (Finset.ne_of_mem_erase hx)]
    simp [hδ, hnum]
  have hOneLeMul_7 : ∀ v ∈ δ.vars, v ∉ X' := fun v hvImpl hvX =>
    P.hVNotMemDependent_2 v (vars_map _ _ hvImpl) (Finset.mem_of_mem_erase hvX)
  have hNumEqBy_2 : ∀ x ∈ X', ∀ v ∈ (num x).vars, v ∉ X' := by
    intro x hx v hvImpl hvX
    rcases hNumEqTower x hx v hvImpl with h | h
    · exact h (Finset.mem_of_mem_erase hvX)
    · exact Finset.ne_of_mem_erase hvX h
  have hNumEqBy_3 : ∀ x ∈ X', (num x).totalDegree ≤ s := by
    intro x hx
    have hxv : x ∉ (num x).vars := fun hvImpl => by
      rcases hNumEqTower x hx x hvImpl with h | h
      · exact h (Finset.mem_of_mem_erase hx)
      · exact Finset.ne_of_mem_erase hx h
    calc (num x).totalDegree ≤ (δ * X x - num x).totalDegree :=
          totalDegreeBound_43 x δ (num x) hxv
      _ = (map (Int.castRingHom K) (V.eqn ⟨x, Finset.mem_of_mem_erase hx⟩)).totalDegree := by
          rw [hVarsMap x hx]
      _ ≤ s := (totalDegreeBound_6 _ _).trans (hConeMemRange _).1
  obtain ⟨q₁, e, hVarsMap_3, hTotalDegreeIdentity_6, hVarsMap_2, hPowIdentity_67⟩ :=
    hgateInProof ι K X' δ num s hOneLeMul_7 hNumEqBy_2 hTotalDegreeIdentity_12 hNumEqBy_3 (D * f)
  set R₀ := map (Int.castRingHom K) P.remainder with hR₀
  have hGeq : map (Int.castRingHom K) (V.eqn ⟨P.towerImpl, P.zMembership_3⟩) =
      a * X P.towerImpl ^ P.degree + R₀ := by
    rw [P.hEqnEqLeading]
    simp [ha, hR₀]
  have hRenameIdentity : (a * X P.towerImpl ^ P.degree + R₀).totalDegree ≤ s :=
    hGeq ▸ (totalDegreeBound_6 _ _).trans (hConeMemRange _).1
  have hav : ∀ v ∈ a.vars, v ≠ P.towerImpl := fun v hvImpl hvt =>
    P.hVNotMemDependent v (vars_map _ _ hvImpl) (hvt ▸ P.zMembership_3)
  obtain ⟨Q, r, negYInProof, hReflectEqNatDegreeReflectLe, hDegreeEqWithBot, -, -, varsMap⟩ :=
    hprimHsize_2 ι K P.towerImpl a R₀ P.degree s (degreeOfLtD _ P.degree_pos P.hRemainderLtDegree)
      hav hSubmoduleIdentity_13 hRenameIdentity q₁
  have hr0 : r = 0 := by
    refine naturalInProof_68 ι V P K r ?_ hReflectEqNatDegreeReflectLe (by rw [hD]; exact hD0) ?_
    · intro v hvImpl
      rcases varsMap v hvImpl with hvImpl | hvImpl
      · by_cases hValuationPolynomial : v ∈ V.dependent
        · by_cases hvt : v = P.towerImpl
          · exact Or.inr hvt
          · exact absurd (Finset.mem_erase.mpr ⟨hvt, hValuationPolynomial⟩) (hVarsMap_3 v hvImpl)
        · exact Or.inl hValuationPolynomial
      · rw [← hGeq] at hvImpl
        exact P.hVarsEqTower v (vars_map _ _ hvImpl)
    · intro S _ _ x hx
      have hEvalNeZero : aeval x (a * X P.towerImpl ^ P.degree + R₀) = 0 := by
        rw [← hGeq, aevalIdentity_69]
        exact hx _
      have hsum : aeval x (∑ z ∈ X', e z * (δ * X z - num z)) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun z hz => ?_
        rw [map_mul, ← hVarsMap z hz, aevalIdentity_69, hx, mul_zero]
      have hq : aeval x (D * f) = 0 := by
        by_cases hDx : aeval x V.Δ = 0
        · rw [map_mul, ← hD, aevalIdentity_69, hDx, zero_mul]
        · rw [map_mul, hf S x hx hDx, mul_zero]
      have hq₁ : q₁ = δ ^ (D * f).totalDegree * (D * f) - ∑ z ∈ X', e z * (δ * X z - num z) := by
        rw [← hPowIdentity_67]
        ring
      have hAevalIdentity_94 : aeval x q₁ = 0 := by
        rw [hq₁, map_sub, map_mul, hq, hsum, mul_zero, sub_zero]
      have hr : r = a ^ (q₁.totalDegree + 1) * q₁ - Q * (a * X P.towerImpl ^ P.degree + R₀) := by
        rw [negYInProof]
        ring
      rw [hr, map_sub, map_mul, map_mul, hAevalIdentity_94, hEvalNeZero, mul_zero, mul_zero, sub_zero]
  set m := (D * f).totalDegree with hm
  set eeImpl := q₁.totalDegree + 1 with hee
  have hmle : m ≤ s + n := (totalDegree_mul D f).trans (Nat.add_le_add_right hNatDegreeIdentity_6 _)
  have hAddEqAddLeAddRight : eeImpl ≤ m * (s + 1) + 1 := Nat.add_le_add_right hTotalDegreeIdentity_6 1
  have hbound : eeImpl + m + 1 ≤ N := by
    have h1 := Nat.mul_le_mul_right (s + 2) hmle
    rw [hN]
    nlinarith [Nat.zero_le (s * n)]
  set k := N - (eeImpl + m + 1) with hk
  have hkN : k + (eeImpl + m + 1) = N := Nat.sub_add_cancel hbound
  let c : V.dependent → MvPolynomial ι K := fun i =>
    if (i : ι) = P.towerImpl then D ^ k * α' ^ eeImpl * β' ^ m * Q
    else D ^ k * α' ^ eeImpl * β' ^ m * a ^ eeImpl * e i
  refine ⟨c, ?_, ?_⟩
  · intro i
    have hValueEqZero_19 := totalDegreeLeMul_10 k hNatDegreeIdentity_6
    have hEqCOfNatDegreeEqZeroIdentity := totalDegreeLeMul_10 eeImpl hTotalDegreeIdentity_14
    have hMulBound_34 := totalDegreeLeMul_10 m hTotalDegreeIdentity_18
    have hae := totalDegreeLeMul_10 eeImpl hSubmoduleIdentity_13
    have h3 : (D ^ k * α' ^ eeImpl * β' ^ m).totalDegree ≤ k * s + eeImpl * s + m * s :=
      (totalDegree_mul _ _).trans (Nat.add_le_add
        ((totalDegree_mul _ _).trans (Nat.add_le_add hValueEqZero_19 hEqCOfNatDegreeEqZeroIdentity)) hMulBound_34)
    have hA := addBound_681 k eeImpl m s N hkN
    have h8Impl : 8 * (s + 2) ^ 3 * (n + 1) = 8 * (s + 2) * N := by rw [hN]; ring
    rw [h8Impl]
    simp only [c]
    split_ifs
    · have hQ : Q.totalDegree ≤ eeImpl * (s + 1) := hDegreeEqWithBot
      calc (D ^ k * α' ^ eeImpl * β' ^ m * Q).totalDegree ≤ k * s + eeImpl * s + m * s + eeImpl * (s + 1) :=
            (totalDegree_mul _ _).trans (Nat.add_le_add h3 hQ)
        _ ≤ 8 * (s + 2) * N := hA.1
    · calc (D ^ k * α' ^ eeImpl * β' ^ m * a ^ eeImpl * e i).totalDegree
            ≤ k * s + eeImpl * s + m * s + eeImpl * s + (m + 1) * (s + 1) :=
            (totalDegree_mul _ _).trans (Nat.add_le_add
              ((totalDegree_mul _ _).trans (Nat.add_le_add h3 hae)) (hVarsMap_2 _))
        _ ≤ 8 * (s + 2) * N := hA.2
  · let F : ι → MvPolynomial ι K := fun z =>
      if hz : z ∈ V.dependent then c ⟨z, hz⟩ * map (Int.castRingHom K) (V.eqn ⟨z, hz⟩) else 0
    have hF : ∑ i, c i * map (Int.castRingHom K) (V.eqn i) = ∑ z ∈ V.dependent, F z := by
      rw [← Finset.sum_coe_sort V.dependent F]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [F, i.2, ↓reduceDIte]
    have hFtImpl : F P.towerImpl = D ^ k * α' ^ eeImpl * β' ^ m * Q * (a * X P.towerImpl ^ P.degree + R₀) := by
      simp only [F, P.zMembership_3, ↓reduceDIte, c, ↓reduceIte, hGeq]
    have hstalk : ∀ z ∈ X', F z = D ^ k * α' ^ eeImpl * β' ^ m * a ^ eeImpl * (e z * (δ * X z - num z)) := by
      intro z hz
      simp only [F, Finset.mem_of_mem_erase hz, ↓reduceDIte, c, Finset.ne_of_mem_erase hz,
        ↓reduceIte, hVarsMap z hz]
      ring
    rw [hF, ← Finset.add_sum_erase _ _ P.zMembership_3, hFtImpl, Finset.sum_congr rfl hstalk,
      ← Finset.mul_sum, ← hPowIdentity_67]
    have hDe : D ^ eeImpl = a ^ eeImpl * α' ^ eeImpl := by rw [hDa, mul_pow]
    have hMaxBound_2 : D ^ m = δ ^ m * β' ^ m := by rw [hDb, mul_pow]
    have hPowEqTower : a ^ eeImpl * q₁ = Q * (a * X P.towerImpl ^ P.degree + R₀) := by
      rw [hee, negYInProof, hr0, add_zero]
    rw [← hkN, pow_add, pow_add, pow_add, pow_one, hDe, hMaxBound_2]
    linear_combination (D ^ k * α' ^ eeImpl * β' ^ m) * hPowEqTower

end Arithmetic.AbelianHeights
