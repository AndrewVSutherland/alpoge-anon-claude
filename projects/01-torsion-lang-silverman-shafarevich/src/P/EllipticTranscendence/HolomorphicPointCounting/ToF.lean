import Mathlib
import P.EllipticTranscendence.HolomorphicPointCounting.MatrixSubmodule

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.H.ISupFalseISupBotTheory

open Finset

noncomputable section

theorem valuePos_245 {n : ℕ} (P : cardCharZero n) (u : ℂ) (hu : u ∈ HsInProof) (k : Fin n) :
    0 < (P.β u k).im := by
  have hu' : 0 < u.im := hu
  have hq : eeImpl u ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, normEqExp, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
  have h1 := P.hBallBound k (eeImpl u) hq
  have h2 := P.hValuePos_16
  have h3 : 0 ≤ (P.e k : ℝ) * u.im := mul_nonneg (Nat.cast_nonneg _) hu'.le
  have h4 : (P.β u k).im = (P.e k : ℝ) * u.im + (P.φ k (eeImpl u)).im := by
    simp [cardCharZero.β, Complex.add_im, Complex.mul_im]
  rw [h4]
  linarith

theorem expStrictBound_2 (E X z s : ℕ) (hz2 : 2 ≤ z) (hZBound_5 : z ≤ 8) (hs : s ≤ 2)
    (hK : 319277809664 * X < E + 1) :
    4 * ((2 * (2 * E) + 1) ^ s * (2 ^ 8 * X * (8 * E + E + 2 * E + 1) ^ (z - 1))) <
      (E + 1) ^ (z - 2) * (E + 1) ^ (s + 2) := by
  have hF0 : 0 < E + 1 := by omega
  have h1 : (2 * (2 * E) + 1) ^ s ≤ 16 * (E + 1) ^ s := by
    calc (2 * (2 * E) + 1) ^ s ≤ (4 * (E + 1)) ^ s := Nat.pow_le_pow_left (by omega) s
      _ = 4 ^ s * (E + 1) ^ s := mul_pow _ _ _
      _ ≤ 16 * (E + 1) ^ s := Nat.mul_le_mul_right _ (by
          calc 4 ^ s ≤ 4 ^ 2 := Nat.pow_le_pow_right (by norm_num) hs
            _ = 16 := by norm_num)
  have h2 : (8 * E + E + 2 * E + 1) ^ (z - 1) ≤ 11 ^ 7 * (E + 1) ^ (z - 1) := by
    calc (8 * E + E + 2 * E + 1) ^ (z - 1) ≤ (11 * (E + 1)) ^ (z - 1) :=
          Nat.pow_le_pow_left (by omega) _
      _ = 11 ^ (z - 1) * (E + 1) ^ (z - 1) := mul_pow _ _ _
      _ ≤ 11 ^ 7 * (E + 1) ^ (z - 1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hpos : 0 < (E + 1) ^ s * (E + 1) ^ (z - 1) := Nat.mul_pos (pow_pos hF0 _) (pow_pos hF0 _)
  have hexpImpl : (E + 1) ^ (z - 2) * (E + 1) ^ (s + 2) = (E + 1) * ((E + 1) ^ s * (E + 1) ^ (z - 1)) := by
    rw [← pow_add, ← pow_add, ← pow_succ']
    congr 1
    omega
  calc 4 * ((2 * (2 * E) + 1) ^ s * (2 ^ 8 * X * (8 * E + E + 2 * E + 1) ^ (z - 1)))
      ≤ 4 * (16 * (E + 1) ^ s * (2 ^ 8 * X * (11 ^ 7 * (E + 1) ^ (z - 1)))) := by gcongr
    _ = (319277809664 * X) * ((E + 1) ^ s * (E + 1) ^ (z - 1)) := by ring
    _ < (E + 1) * ((E + 1) ^ s * (E + 1) ^ (z - 1)) := Nat.mul_lt_mul_of_pos_right hK hpos
    _ = (E + 1) ^ (z - 2) * (E + 1) ^ (s + 2) := hexpImpl.symm

def derivationInProof_8 {n : ℕ} (T : Finset (Fin n)) (m : T → ℕ) (k : Fin n) : ℕ :=
  if h : k ∈ T then m ⟨k, h⟩ else 0

theorem derivationEqProd_3 {n : ℕ} (T : Finset (Fin n)) (t : Fin n → ℂ) (m : T → ℕ) :
    ∏ k, t k ^ derivationInProof_8 T m k = ∏ s : T, t s ^ m s := by
  rw [← Finset.prod_subset (Finset.subset_univ T) (fun k _ hk => by simp [derivationInProof_8, hk])]
  rw [← Finset.prod_coe_sort T]
  apply Finset.prod_congr rfl
  intro s _
  simp [derivationInProof_8, s.2]

def toF {n : ℕ} {T : Finset (Fin n)} {E : ℕ} (m : T → Fin (E + 1)) : T →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun s => (m s : ℕ))

theorem toFIdentity {n : ℕ} {T : Finset (Fin n)} {E : ℕ} (m : T → Fin (E + 1)) (s : T) :
    toF m s = (m s : ℕ) := by
  simp [toF]

theorem mIdentity_44 {n : ℕ} {T : Finset (Fin n)} {E : ℕ} {m m' : T → Fin (E + 1)}
    (h : toF m = toF m') : m = m' := by
  funext s
  apply Fin.ext
  rw [← toFIdentity m s, ← toFIdentity m' s, h]

theorem mvPolynomialEqProd_11 {n : ℕ} {T : Finset (Fin n)} {E : ℕ} (m : T → Fin (E + 1)) (t : T → ℂ) :
    MvPolynomial.eval t (MvPolynomial.monomial (toF m) (1 : ℂ)) = ∏ s : T, t s ^ (m s : ℕ) := by
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [toFIdentity]

end

end JInvariantUnlikelyIntersections.H.ISupFalseISupBotTheory

namespace JInvariantUnlikelyIntersections.H

open JInvariantUnlikelyIntersections.H.ISupFalseISupBotTheory Finset

theorem sumNonnegAddNonneg (h1a : CardCondition_36) (h1b : CardCondition_33) (h2 : IsAlgebraicAffineHeightCondition) : CharZeroIsAlgClosedCondition_2 := by
  classical
  intro n P S i k i' k' v1 v2 subringMvPolynomial x z δ hconst hV1Membership hv1 hconstInProof_8 hconstInProof_9 hV2Membership hv2Impl hAddIdentity_10 hrel hEvalIdentity_2
    hscImpl hScIdentity_6 hz2 hZBound_5 hδ ofPowerSeriesInProof J' hJ'
  set E := 2 ^ 39 * δ ^ 8 with hE
  set T := matrixInProof_121 S i k i' k' with hT
  have hValuePos_12 : ∀ (w : Fin n) (U : Finset (Fin n)), (w ∈ S → w ∈ U) →
      (w ∈ U ∨ ∃ c : ℂ, ∀ u ∈ subringMvPolynomial, P.β u w = c) := by
    intro w U hU
    by_cases hw : w ∈ S
    · exact Or.inl (hU hw)
    · obtain ⟨c, hc⟩ := hconst w hw
      exact Or.inr ⟨c, fun u hu => hc u (hAddIdentity_10 (Finset.mem_coe.2 hu))⟩
  have hmemT : ∀ w, w ∈ S → (w = i ∨ w = k ∨ w = i' ∨ w = k') → w ∈ T := by
    intro w hw hw'
    refine Finset.mem_inter.2 ⟨hw, ?_⟩
    rcases hw' with h | h | h | h <;> simp [h]
  have himImpl : ∀ (a : Fin n), ∀ u ∈ subringMvPolynomial, 0 < (P.β u a).im :=
    fun a u hu => valuePos_245 P u (hAddIdentity_10 (Finset.mem_coe.2 hu)) a
  have hHmemTIdentity : v1 ∈ T := hmemT v1 hV1Membership (by rcases hv1 with h | h <;> simp [h])
  have hHmemTIdentity_2 : v2 ∈ T := hmemT v2 hV2Membership (by rcases hv2Impl with h | h <;> simp [h])
  have h21 : v2 ≠ v1 := by
    rintro rfl
    rcases hv2Impl with h | h
    · exact hconstInProof_8 h
    · exact hconstInProof_9 h
  have hEraseEqMemErase : v2 ∈ T.erase v1 := Finset.mem_erase.2 ⟨h21, hHmemTIdentity_2⟩
  set T2Impl := (T.erase v1).erase v2 with hT2Impl
  have hcardTImpl : T2Impl.card + 2 = T.card := by
    rw [hT2Impl, Finset.card_erase_of_mem hEraseEqMemErase, Finset.card_erase_of_mem hHmemTIdentity]
    have : 0 < T.card := Finset.card_pos.2 ⟨v1, hHmemTIdentity⟩
    have : 1 < T.card := by
      have := Finset.card_erase_of_mem hHmemTIdentity
      have : 0 < (T.erase v1).card := Finset.card_pos.2 ⟨v2, hEraseEqMemErase⟩
      omega
    omega
  have hcard4 : T.card ≤ 4 := by
    have hsub : T ⊆ ({i, k, i', k'} : Finset (Fin n)) := Finset.inter_subset_right
    have a0 := Finset.card_le_card hsub
    have a1 := Finset.card_insert_le i ({k, i', k'} : Finset (Fin n))
    have a2 := Finset.card_insert_le k ({i', k'} : Finset (Fin n))
    have a3 := Finset.card_insert_le i' ({k'} : Finset (Fin n))
    have a4Impl := Finset.card_singleton k'
    omega
  have q1Impl : PSubmoduleCondition P.β subringMvPolynomial x (T.erase v1) v1 := by
    refine matrixSubmodule_11 n P.β subringMvPolynomial x 0 i k v1 (T.erase v1) hv1 (fun u hu => ⟨himImpl i u hu, himImpl k u hu⟩)
      hrel hscImpl (fun hik zMod_270 => hValuePos_12 i _ (fun hiS => Finset.mem_erase.2 ⟨?_, hmemT i hiS (by simp)⟩))
      (fun hik hviImpl => hValuePos_12 k _ (fun hkS => Finset.mem_erase.2 ⟨?_, hmemT k hkS (by simp)⟩))
    · rw [zMod_270]; exact hik
    · rw [hviImpl]; exact fun h => hik h.symm
  have q2Impl : PSubmoduleCondition P.β subringMvPolynomial x T2Impl v2 := by
    refine matrixSubmodule_11 n P.β subringMvPolynomial x 1 i' k' v2 T2Impl hv2Impl (fun u hu => ⟨himImpl i' u hu, himImpl k' u hu⟩)
      hEvalIdentity_2 hScIdentity_6 (fun hik zMod_270 => hValuePos_12 i' _ (fun hiS => Finset.mem_erase.2 ⟨?_,
        Finset.mem_erase.2 ⟨fun h => hconstInProof_8 h.symm, hmemT i' hiS (by simp)⟩⟩))
      (fun hik hviImpl => hValuePos_12 k' _ (fun hkS => Finset.mem_erase.2 ⟨?_,
        Finset.mem_erase.2 ⟨fun h => hconstInProof_9 h.symm, hmemT k' hkS (by simp)⟩⟩))
    · rw [zMod_270]; exact hik
    · rw [hviImpl]; exact fun h => hik h.symm
  have r1 := pHp n P.β subringMvPolynomial x (T.erase v1) v1 (8 * E) E q1Impl
  rw [Finset.insert_erase hHmemTIdentity] at r1
  have r2 := pHp n P.β subringMvPolynomial x T2Impl v2 (8 * E + E) (2 * E) q2Impl
  rw [hT2Impl, Finset.insert_erase hEraseEqMemErase] at r2
  have addBound := finrankLeCard_10 P.β subringMvPolynomial x (8 * E + E + 2 * E) (2 * (2 * E)) T2Impl
  have zMod_4 := h2 n P.β subringMvPolynomial x z δ (8 * E + E + 2 * E) hδ ofPowerSeriesInProof
  have hboundaryEq := h1a z δ (8 * E + E + 2 * E) (by omega) hZBound_5 hδ
  have hrank : Module.finrank ℂ (submoduleInProof_238 P.β subringMvPolynomial x (8 * E) E T) ≤
      4 * ((2 * (2 * E) + 1) ^ T2Impl.card * (2 ^ 8 * δ ^ 8 * (8 * E + E + 2 * E + 1) ^ (z - 1))) := by
    rw [← hT2Impl] at r2
    calc Module.finrank ℂ (submoduleInProof_238 P.β subringMvPolynomial x (8 * E) E T)
        ≤ 2 * (2 * Module.finrank ℂ (submoduleInProof_238 P.β subringMvPolynomial x (8 * E + E + 2 * E) (2 * (2 * E)) T2Impl)) := by
          omega
      _ ≤ 2 * (2 * ((2 * (2 * E) + 1) ^ T2Impl.card *
            Module.finrank ℂ (submoduleInProof_238 P.β subringMvPolynomial x (8 * E + E + 2 * E) 0 ∅))) := by gcongr
      _ ≤ 4 * ((2 * (2 * E) + 1) ^ T2Impl.card * (2 ^ 8 * δ ^ 8 * (8 * E + E + 2 * E + 1) ^ (z - 1))) := by
          have := zMod_4.trans hboundaryEq
          have h6Impl := Nat.mul_le_mul_left ((2 * (2 * E) + 1) ^ T2Impl.card) this
          omega
  have hCardEqBy_134 : (E + 1) ^ (z - 2) ≤ (antidiagonalTupleFilter J' (8 * E)).card := by
    have hNeInProof : J'.Nonempty := Finset.card_pos.1 (by omega)
    have := h1b J' E hNeInProof
    have e : J'.card - 1 = z - 2 := by omega
    rwa [e] at this
  have hK : 319277809664 * δ ^ 8 < E + 1 := by
    have pointsInProof_15 : (2 : ℕ) ^ 39 = 549755813888 := by norm_num
    have hd : 1 ≤ δ ^ 8 := Nat.one_le_pow _ _ hδ
    rw [hE, pointsInProof_15]
    omega
  have hlt := expStrictBound_2 E (δ ^ 8) z T2Impl.card hz2 hZBound_5 (by omega) hK
  let W := submoduleInProof_238 P.β subringMvPolynomial x (8 * E) E T
  let ι := AntidiagonalTupleCarrier J' (8 * E) × (T → Fin (E + 1))
  have hCardEqHbound : Fintype.card ι = (antidiagonalTupleFilter J' (8 * E)).card * (E + 1) ^ T.card := by
    simp [ι, Fintype.card_prod, Fintype.card_coe]
  let evalEqZero_3 : ι → W := fun q => ⟨fun u : subringMvPolynomial => mono P.β x q.1.1 (derivationInProof_8 T (fun s => (q.2 s : ℕ))) u,
    evalNeZero_2 P.β subringMvPolynomial x q.1.1 (Finset.mem_filter.1 q.1.2).1 _
      (fun k hk => by simp [derivationInProof_8, hk])
      (fun k => by
        unfold derivationInProof_8
        split_ifs with hk
        · exact Nat.lt_succ_iff.1 (q.2 ⟨k, hk⟩).2
        · exact Nat.zero_le _)⟩
  have hfam : ∀ (q : ι) (u : subringMvPolynomial), ((evalEqZero_3 q : W) : subringMvPolynomial → ℂ) u =
      mono P.β x q.1.1 (derivationInProof_8 T (fun s => (q.2 s : ℕ))) u := fun q u => rfl
  have hlt' : Module.finrank ℂ W < Fintype.card ι := by
    rw [hCardEqHbound]
    calc Module.finrank ℂ W < (E + 1) ^ (z - 2) * (E + 1) ^ (T2Impl.card + 2) := lt_of_le_of_lt hrank hlt
      _ ≤ (antidiagonalTupleFilter J' (8 * E)).card * (E + 1) ^ T.card := by
          rw [hcardTImpl]
          exact Nat.mul_le_mul_right _ hCardEqBy_134
  have hLinearIndependentIdentity : ¬ LinearIndependent ℂ evalEqZero_3 := fun hli =>
    absurd hli.fintype_card_le_finrank (not_le.2 hlt')
  obtain ⟨g, hg, q0, hq0Impl⟩ := Fintype.not_linearIndependent_iff.1 hLinearIndependentIdentity
  have hg' : ∀ u : subringMvPolynomial, ∑ q : ι, g q * mono P.β x q.1.1 (derivationInProof_8 T (fun s => (q.2 s : ℕ))) u = 0 := by
    intro u
    have := congrArg (fun w : W => (w : subringMvPolynomial → ℂ) u) hg
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, hfam] at this
    exact this
  let Q : (Fin 8 → ℕ) → MvPolynomial T ℂ := fun α =>
    if h : α ∈ antidiagonalTupleFilter J' (8 * E) then
      ∑ m : T → Fin (E + 1), g (⟨α, h⟩, m) • MvPolynomial.monomial (toF m) (1 : ℂ)
    else 0
  have hQ : ∀ a : AntidiagonalTupleCarrier J' (8 * E),
      Q a.1 = ∑ m : T → Fin (E + 1), g (a, m) • MvPolynomial.monomial (toF m) (1 : ℂ) := by
    intro a
    simp only [Q, dif_pos a.2]
  refine ⟨Q, ⟨q0.1.1, q0.1.2, ?_⟩, ?_, ?_⟩
  ·
    intro h0
    have hc : (Q q0.1).coeff (toF q0.2) = (∑ m : T → Fin (E + 1),
        g (q0.1, m) • MvPolynomial.monomial (toF m) (1 : ℂ)).coeff (toF q0.2) := by
      rw [hQ q0.1]
    rw [h0, MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hc
    rw [Finset.sum_eq_single q0.2] at hc
    · rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, if_pos rfl, smul_eq_mul,
        mul_one] at hc
      exact hq0Impl hc.symm
    · intro m _ hm
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
        if_neg (fun h => hm (mIdentity_44 h)), smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  ·
    intro α s
    by_cases hα : α ∈ antidiagonalTupleFilter J' (8 * E)
    · rw [show Q α = ∑ m : T → Fin (E + 1), g (⟨α, hα⟩, m) • MvPolynomial.monomial (toF m) (1 : ℂ)
        from dif_pos hα]
      rw [MvPolynomial.degreeOf_le_iff]
      intro d hd
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hd
      obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial] at hm
      split_ifs at hm with hmdImpl
      · rw [← hmdImpl, toFIdentity]
        exact Nat.lt_succ_iff.1 (m s).2
      · simp at hm
    · rw [show Q α = 0 from dif_neg hα, MvPolynomial.degreeOf_zero]
      exact Nat.zero_le _
  ·
    intro u hu
    have key := hg' ⟨u, hu⟩
    rw [Fintype.sum_prod_type] at key
    rw [← Finset.sum_coe_sort (antidiagonalTupleFilter J' (8 * E))]
    rw [← key]
    apply Finset.sum_congr rfl
    intro a _
    rw [hQ a, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [MvPolynomial.smul_eval, mvPolynomialEqProd_11]
    simp only [mono, derivationEqProd_3]
    ring

end JInvariantUnlikelyIntersections.H
