module
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.ArithmeticCardConditionCarrier

@[expose] public section

namespace Corollaries

open Matrix MulAction Corollaries.OrderOfMkTraceFinTwoOfTheory

open scoped MatrixGroups Classical

section Count

private lemma pushNotLe_3 {a b c g n : ℕ} (hs : a + b + c = n + 2) (ha : 2 * a = n)
    (hb : 3 * b = n) (hc : g * c = n) (hg : 2 ≤ g) (coeffInProof_53 : 3 ≤ b) :
    (n = 12 ∨ n = 24 ∨ n = 60) ∧ g ≤ 5 := by
  have h6Impl : 6 * c = n + 12 := by omega
  have hGcdEqLeOfDvd : g < 6 := by
    by_contra h
    push Not at h
    nlinarith [mul_le_mul_of_nonneg_right h (Nat.zero_le c)]
  interval_cases g <;> omega

private lemma corollariesLe {a b c f g n : ℕ} (hs : a + b + c = n + 2) (ha : 2 * a = n)
    (hb : f * b = n) (hc : g * c = n) (hf : 2 ≤ f) (hg : 2 ≤ g) (coeffInProof_53 : 3 ≤ b) (hc3 : 3 ≤ c) :
    (n = 12 ∨ n = 24 ∨ n = 60) ∧ f ≤ 5 ∧ g ≤ 5 := by
  have hf3Impl : 3 ≤ f := by
    by_contra h
    have h' : f = 2 := by omega
    subst h'
    omega
  have hg3 : 3 ≤ g := by
    by_contra h
    have h' : g = 2 := by omega
    subst h'
    omega
  rcases (show f = 3 ∨ g = 3 ∨ (4 ≤ f ∧ 4 ≤ g) by omega) with h | h | ⟨hf4Impl, hPowBound_78⟩
  · subst h
    obtain ⟨h1, h2⟩ := pushNotLe_3 hs ha hb hc hg coeffInProof_53
    exact ⟨h1, by norm_num, h2⟩
  · subst h
    obtain ⟨h1, h2⟩ := pushNotLe_3 (by omega : a + c + b = n + 2) ha hc hb hf hc3
    exact ⟨h1, h2, by norm_num⟩
  · exfalso
    nlinarith [mul_le_mul_of_nonneg_right hf4Impl (Nat.zero_le b),
      mul_le_mul_of_nonneg_right hPowBound_78 (Nat.zero_le c)]

private lemma corollariesLeLe {a b c e f g n : ℕ} (hs : a + b + c = n + 2) (ha : e * a = n)
    (hb : f * b = n) (hc : g * c = n) (he : 2 ≤ e) (hf : 2 ≤ f) (hg : 2 ≤ g) (ha3Impl : 3 ≤ a)
    (coeffInProof_53 : 3 ≤ b) (hc3 : 3 ≤ c) : (n = 12 ∨ n = 24 ∨ n = 60) ∧ e ≤ 5 ∧ f ≤ 5 ∧ g ≤ 5 := by
  rcases (show e = 2 ∨ f = 2 ∨ g = 2 ∨ (3 ≤ e ∧ 3 ≤ f ∧ 3 ≤ g) by omega) with
    h | h | h | ⟨hExpIdentity_2, hf3Impl, hg3⟩
  · subst h
    obtain ⟨h1, h2, h3⟩ := corollariesLe hs ha hb hc hf hg coeffInProof_53 hc3
    exact ⟨h1, by norm_num, h2, h3⟩
  · subst h
    obtain ⟨h1, h2, h3⟩ := corollariesLe (by omega : b + a + c = n + 2) hb ha hc he hg ha3Impl hc3
    exact ⟨h1, h2, by norm_num, h3⟩
  · subst h
    obtain ⟨h1, h2, h3⟩ := corollariesLe (by omega : c + a + b = n + 2) hc ha hb he hf ha3Impl coeffInProof_53
    exact ⟨h1, h2, h3, by norm_num⟩
  · exfalso
    nlinarith [mul_le_mul_of_nonneg_right hExpIdentity_2 (Nat.zero_le a),
      mul_le_mul_of_nonneg_right hf3Impl (Nat.zero_le b),
      mul_le_mul_of_nonneg_right hg3 (Nat.zero_le c)]

variable {p : ℕ} [Fact p.Prime] {G : Subgroup (GL (Fin 2) (ZMod p))}

private abbrev subgroupInProof_112 (G : Subgroup (GL (Fin 2) (ZMod p))) : Subgroup G :=
  (Subgroup.center (GL (Fin 2) (ZMod p))).subgroupOf G

private lemma subgroupLeStabilizer (J : ArithmeticCardConditionCarrier G) : subgroupInProof_112 G ≤ stabilizer G J :=
  fun g hg =>
    mem_stabilizer_iff.mpr (jIdentity_10 g (Subgroup.mem_subgroupOf.mp hg) J)

private lemma subgroupBound_6 (J : ArithmeticCardConditionCarrier G) :
    2 ≤ (subgroupInProof_112 G).relIndex (stabilizer G J) := by
  obtain ⟨_, _, h, hFInProof_3, hZImpl, hc⟩ := J.2
  have hmem : (⟨h, hFInProof_3⟩ : G) ∈ stabilizer G J :=
    mem_stabilizer_iff.mpr ((mulIff_28 _ _).mpr hc)
  have h1 : (subgroupInProof_112 G).relIndex (stabilizer G J) ≠ 1 := by
    rw [Ne, Subgroup.relIndex_eq_one]
    intro hle
    exact hZImpl (Subgroup.mem_subgroupOf.mp (hle hmem))
  have h0 : (subgroupInProof_112 G).relIndex (stabilizer G J) ≠ 0 := by
    have := Subgroup.relIndex_mul_index (subgroupLeStabilizer J)
    intro h0
    rw [h0, zero_mul] at this
    exact Subgroup.index_ne_zero_of_finite this.symm
  omega

private lemma cardIdentity_203 (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) :
    Fintype.card (ArithmeticCardConditionCarrier G) + 2 * (subgroupInProof_112 G).index =
      Fintype.card (orbitRel.Quotient G (ArithmeticCardConditionCarrier G)) * (subgroupInProof_112 G).index + 2 := by
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (ArithmeticCardConditionCarrier G)
  have hfix : ∀ g : G, Fintype.card (fixedBy (ArithmeticCardConditionCarrier G) g) =
      if g ∈ subgroupInProof_112 G then Fintype.card (ArithmeticCardConditionCarrier G) else 2 := by
    intro g
    split_ifs with hg
    · have : fixedBy (ArithmeticCardConditionCarrier G) g = Set.univ := by
        ext J
        simp [mem_fixedBy, jIdentity_10 g (Subgroup.mem_subgroupOf.mp hg) J]
      rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, this, Set.ncard_univ,
        Nat.card_eq_fintype_card]
    · exact cardIdentity_92 hp hG g fun h => hg (Subgroup.mem_subgroupOf.mpr h)
  rw [Finset.sum_congr rfl fun g _ => hfix g, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul] at hB
  set a := (Finset.univ.filter (· ∈ subgroupInProof_112 G)).card with ha
  set b := (Finset.univ.filter (· ∉ subgroupInProof_112 G)).card with hb
  have hab : a + b = Fintype.card G := Finset.card_filter_add_card_filter_not _
  have hca : Nat.card (subgroupInProof_112 G) = a := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hidx := Subgroup.card_mul_index (subgroupInProof_112 G)
  rw [hca, Nat.card_eq_fintype_card, ← hab] at hidx
  rw [← hab] at hB
  have hBMembershipEqLtOfLtOfLe : 0 < a := by
    rw [← hca]
    exact Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_left hBMembershipEqLtOfLtOfLe
  zify at hB hidx ⊢
  linear_combination hB + (2 - (Fintype.card (orbitRel.Quotient G (ArithmeticCardConditionCarrier G)) : ℤ)) * hidx

private lemma cardEqOrbitRel : Fintype.card (ArithmeticCardConditionCarrier G) =
    ∑ ω : orbitRel.Quotient G (ArithmeticCardConditionCarrier G), (stabilizer G ω.out).index := by
  rw [Fintype.card_congr (MulAction.selfEquivSigmaOrbits G (ArithmeticCardConditionCarrier G)), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [index_stabilizer, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

private lemma stabilizerIdentity (J : ArithmeticCardConditionCarrier G) :
    (stabilizer G (Quotient.mk (orbitRel G (ArithmeticCardConditionCarrier G)) J).out).index = (stabilizer G J).index := by
  rw [index_stabilizer, index_stabilizer, orbit_eq_iff.mpr]
  exact orbitRel_apply.mp (Quotient.exact (Quotient.out_eq _))

private lemma subgroupMembership_10 (J : ArithmeticCardConditionCarrier G) {g : GL (Fin 2) (ZMod p)} (hg : g ∈ G)
    (hJImpl : (⟨g, hg⟩ : G) ∈ stabilizer G J) :
    g ^ (subgroupInProof_112 G).relIndex (stabilizer G J) ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
  set H := stabilizer G J
  set Z' := (subgroupInProof_112 G).subgroupOf H
  have hnorm : Z'.Normal := ⟨fun x hx y => by
    have hx' : ((x : G) : GL (Fin 2) (ZMod p)) ∈ Subgroup.center (GL (Fin 2) (ZMod p)) :=
      Subgroup.mem_subgroupOf.mp (Subgroup.mem_subgroupOf.mp hx)
    have hc : y * x = x * y := by
      apply Subtype.ext
      apply Subtype.ext
      exact Subgroup.mem_center_iff.mp hx' _
    rw [hc, mul_inv_cancel_right]
    exact hx⟩
  have := Subgroup.pow_index_mem Z' ⟨⟨g, hg⟩, hJImpl⟩
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf] at this
  exact (by simpa using this : g ^ Z'.index ∈ Subgroup.center (GL (Fin 2) (ZMod p)))

private lemma traceEqDet_4
    (hcen : ∀ g ∈ G, g ∈ Subgroup.center (GL (Fin 2) (ZMod p))) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), M.trace = 0 ∧ M.det ≠ 0 ∧
      ∀ g ∈ G, g.1 * M = M * g.1 ∨ g.1 * M = -(M * g.1) := by
  refine ⟨!![1, 0; 0, -1], by simp [trace_fin_two], by simp [det_fin_two], fun g hg => Or.inl ?_⟩
  obtain ⟨a, ha⟩ := existsZMod_9 (hcen g hg)
  rw [ha, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

private lemma traceEqDet_3 (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) (J : ArithmeticCardConditionCarrier G)
    (hJImpl : (stabilizer G J).index ≤ 2) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), M.trace = 0 ∧ M.det ≠ 0 ∧
      ∀ g ∈ G, g.1 * M = M * g.1 ∨ g.1 * M = -(M * g.1) := by
  obtain ⟨_, _, h, hFInProof_3, hZImpl, hc⟩ := J.2
  set h' : G := ⟨h, hFInProof_3⟩
  obtain ⟨c, hc0, valuationWithZero_4, hfix⟩ := matrixIff_29 hp hG h' hZImpl
  refine ⟨matrixInProof_644 h.1, matrixEqZero_71 (zModNeZero_14 hp) _,
    matrixNeZero_55 hp hG hFInProof_3 hZImpl, fun g hg => ?_⟩
  have hnormal : (stabilizer G J).Normal := by
    have h0 : (stabilizer G J).index ≠ 0 := Subgroup.index_ne_zero_of_finite
    rcases (show (stabilizer G J).index = 1 ∨ (stabilizer G J).index = 2 by omega) with hi | hi
    · rw [Subgroup.index_eq_one] at hi
      rw [hi]
      infer_instance
    · exact Subgroup.normal_of_index_eq_two hi
  set g' : G := ⟨g, hg⟩
  have hmem : h' ∈ stabilizer G J := mem_stabilizer_iff.mpr ((mulIff_28 h' J).mpr hc)
  have hconj : g'⁻¹ * h' * g'⁻¹⁻¹ ∈ stabilizer G J := hnormal.conj_mem h' hmem g'⁻¹
  have hCastToBlocks : h' • (g' • J) = g' • J := by
    have := mem_stabilizer_iff.mp hconj
    rw [inv_inv, mul_smul, mul_smul] at this
    calc h' • g' • J = g' • (g'⁻¹ • h' • g' • J) := by rw [smul_inv_smul]
      _ = g' • J := by rw [this]
  have hJ1 := (hfix J).mp ((mulIff_28 h' J).mpr hc)
  have hJ2 := (hfix (g' • J)).mp hCastToBlocks
  have key : (g' • J).1 = J.1 ∨ (g' • J).1 = -J.1 := by
    rcases hJ1 with e1 | e1 <;> rcases hJ2 with e2 | e2 <;> simp [e1, e2]
  set A := (zModGaloisField p g).1 with hA
  have hAB : A * (zModGaloisField p g)⁻¹.1 = 1 := (zModGaloisField p g).mul_inv
  have hBA : (zModGaloisField p g)⁻¹.1 * A = 1 := (zModGaloisField p g).inv_mul
  have hLtInProof_10 : A * J.1 = J.1 * A ∨ A * J.1 = -(J.1 * A) := by
    rcases key with e | e
    · exact Or.inl ((mulIff_28 g' J).mp (Subtype.ext e))
    · right
      rw [cMFieldPropertiesEq] at e
      calc A * J.1 = A * J.1 * (zModGaloisField p g)⁻¹.1 * A := by rw [mul_assoc _ _ A, hBA, mul_one]
        _ = -(J.1 * A) := by rw [e, Matrix.neg_mul]
  set T := matrixInProof_644 (zModGaloisField p h).1 with hT
  obtain ⟨d, hd0Impl, hDMemJ⟩ : ∃ d : GaloisField p 2, d ≠ 0 ∧ J.1 = d • T := by
    rcases hJ1 with e | e
    · exact ⟨c, hc0, e⟩
    · exact ⟨-c, neg_ne_zero.mpr hc0, by rw [e, neg_smul]⟩
  have hinj : Function.Injective
      (fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X.map (algebraMap (ZMod p) (GaloisField p 2))) :=
    Matrix.map_injective (algebraMap (ZMod p) (GaloisField p 2)).injective
  have lieInProof_141 := matrixIdentity_808 hp h
  rw [hDMemJ, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg] at hLtInProof_10
  rcases hLtInProof_10 with e | e
  · left
    apply hinj
    dsimp only
    rw [Matrix.map_mul, Matrix.map_mul, lieInProof_141, ← algebraMapIdentity_200]
    exact smul_right_injective _ hd0Impl e
  · right
    apply hinj
    dsimp only
    rw [Matrix.map_neg _ fun a => map_neg _ a, Matrix.map_mul, Matrix.map_mul, lieInProof_141, ← algebraMapIdentity_200]
    exact smul_right_injective _ hd0Impl e

private lemma subgroupMemIcc (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) (h0 : G)
    (finiteIndexInProof_38 : (h0 : GL (Fin 2) (ZMod p)) ∉ Subgroup.center (GL (Fin 2) (ZMod p)))
    (expInProof_151 : ∀ J : ArithmeticCardConditionCarrier G, 2 < (stabilizer G J).index) :
    (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ) ∧
      ∀ g ∈ G, ∃ e ∈ Finset.Icc 1 5, g ^ e ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
  have hrel : (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G = (subgroupInProof_112 G).index := rfl
  have hCardIdentity_92 := cardIdentity_203 hp hG
  have hsum := cardEqOrbitRel (G := G)
  have hMulEqZero_10 : ∀ J : ArithmeticCardConditionCarrier G, (subgroupInProof_112 G).relIndex (stabilizer G J) * (stabilizer G J).index =
      (subgroupInProof_112 G).index := fun J => Subgroup.relIndex_mul_index (subgroupLeStabilizer J)
  obtain ⟨c, _, valuationWithZero_4, _⟩ := matrixIff_29 hp hG h0 finiteIndexInProof_38
  set J0Impl : ArithmeticCardConditionCarrier G := ⟨_, valuationWithZero_4⟩
  have hk1Impl : 1 ≤ Fintype.card (orbitRel.Quotient G (ArithmeticCardConditionCarrier G)) :=
    Fintype.card_pos_iff.mpr ⟨Quotient.mk _ J0Impl⟩
  have hdimLe : 3 * Fintype.card (orbitRel.Quotient G (ArithmeticCardConditionCarrier G)) ≤ Fintype.card (ArithmeticCardConditionCarrier G) := by
    rw [hsum, mul_comm, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun ω _ => expInProof_151 ω.out
  have hP2 : 2 * Fintype.card (ArithmeticCardConditionCarrier G) ≤
      Fintype.card (orbitRel.Quotient G (ArithmeticCardConditionCarrier G)) * (subgroupInProof_112 G).index := by
    rw [hsum, Finset.mul_sum, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun ω _ => ?_
    have h1 := hMulEqZero_10 ω.out
    have h2 := subgroupBound_6 ω.out
    nlinarith
  set k := Fintype.card (orbitRel.Quotient G (ArithmeticCardConditionCarrier G)) with hk
  set n := (subgroupInProof_112 G).index with hn
  have hk3 : k = 3 := by
    have : k ≤ 3 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_le_mul_of_nonneg_right hc (Nat.zero_le n)]
    interval_cases k <;> omega
  obtain ⟨x, y, z, hxy, hxz, hyz, huniv⟩ := Finset.card_eq_three.mp
    (by rw [Finset.card_univ]; exact hk3 :
      (Finset.univ : Finset (orbitRel.Quotient G (ArithmeticCardConditionCarrier G))).card = 3)
  have hCardEqStabilizer : Fintype.card (ArithmeticCardConditionCarrier G) = (stabilizer G x.out).index + (stabilizer G y.out).index +
      (stabilizer G z.out).index := by
    rw [hsum, huniv, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
      Finset.sum_singleton, add_assoc]
  rw [hk3] at hCardIdentity_92
  have hnum := corollariesLeLe (by omega) (hMulEqZero_10 x.out) (hMulEqZero_10 y.out) (hMulEqZero_10 z.out)
    (subgroupBound_6 x.out) (subgroupBound_6 y.out) (subgroupBound_6 z.out)
    (expInProof_151 x.out) (expInProof_151 y.out) (expInProof_151 z.out)
  have hExpIdentity_6 : ∀ J : ArithmeticCardConditionCarrier G, (subgroupInProof_112 G).relIndex (stabilizer G J) ≤ 5 := by
    intro J
    have hmem : Quotient.mk _ J ∈ (Finset.univ : Finset (orbitRel.Quotient G (ArithmeticCardConditionCarrier G))) :=
      Finset.mem_univ _
    rw [huniv] at hmem
    have hJImpl := hMulEqZero_10 J
    have hUnfoldIdentity_15 := expInProof_151 J
    rw [← stabilizerIdentity J] at hJImpl hUnfoldIdentity_15
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with e | e | e <;> rw [e] at hJImpl hUnfoldIdentity_15
    · have := Nat.eq_of_mul_eq_mul_right (by omega) (hJImpl.trans (hMulEqZero_10 x.out).symm)
      omega
    · have := Nat.eq_of_mul_eq_mul_right (by omega) (hJImpl.trans (hMulEqZero_10 y.out).symm)
      omega
    · have := Nat.eq_of_mul_eq_mul_right (by omega) (hJImpl.trans (hMulEqZero_10 z.out).symm)
      omega
  refine ⟨?_, fun g hg => ?_⟩
  · rw [hrel]
    rcases hnum.1 with h | h | h <;> simp [h]
  · by_cases hValueEqZero_21 : g ∈ Subgroup.center (GL (Fin 2) (ZMod p))
    · exact ⟨1, by simp, by simpa using hValueEqZero_21⟩
    · obtain ⟨c, _, valuationWithZero_4, hfix⟩ := matrixIff_29 hp hG ⟨g, hg⟩ hValueEqZero_21
      set J : ArithmeticCardConditionCarrier G := ⟨_, valuationWithZero_4⟩
      have hJImpl : (⟨g, hg⟩ : G) ∈ stabilizer G J := mem_stabilizer_iff.mpr ((hfix J).mpr (Or.inl rfl))
      refine ⟨(subgroupInProof_112 G).relIndex (stabilizer G J),
        Finset.mem_Icc.mpr ⟨by have := subgroupBound_6 J; omega, hExpIdentity_6 J⟩, ?_⟩
      exact subgroupMembership_10 J hg hJImpl

end Count

theorem subgroupCenter : PrimeSubgroupCondition_3 := by
  intro p _ G hPBound resInProof_17
  have hp2 : p ≠ 2 := by omega
  by_cases hcen : ∀ g ∈ G, g ∈ Subgroup.center (GL (Fin 2) (ZMod p))
  · exact Or.inl (traceEqDet_4 hcen)
  push Not at hcen
  obtain ⟨h0, h0G, finiteIndexInProof_38⟩ := hcen
  by_cases finsuppSingle_53 : ∃ J : ArithmeticCardConditionCarrier G, (stabilizer G J).index ≤ 2
  · obtain ⟨J, hJImpl⟩ := finsuppSingle_53
    exact Or.inl (traceEqDet_3 hp2 resInProof_17 J hJImpl)
  · push Not at finsuppSingle_53
    exact Or.inr (subgroupMemIcc hp2 resInProof_17 ⟨h0, h0G⟩ finiteIndexInProof_38 finsuppSingle_53)

end Corollaries
