import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.MvPolynomialDvdAeval

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularOptimalSubvarieties

open MvPolynomial Finset Filter Topology R

noncomputable section

theorem outMvPolynomialMap : MaxSynthPendingDepthDifferentiableTheory.CharZeroFamCondition → MaxSynthPendingDepthDifferentiableTheory.CountUniformBoundsCondition → SubfieldMvPolynomialCondition_3 → SubringSubCondition_3 := by
  classical
  intro al hy fkImpl c K ι _ _ S e L g Λ J T P ⟨ok, hg, hT, hF, hP⟩ e1 e2 hJImpl hR ne
  obtain ⟨expInProof_148, hι, -⟩ := K.out ok
  have powBoundInProof_8 := fun x => (al.2.2 0 0 x 0).2.2
  have mvPolynomialInProof_18 := powBoundInProof_8 S expInProof_148
  have n1 : 2 * e ≤ 2 ^ (2 * S + 1) := by rw [pow_succ']; omega
  have up : ∀ k, (2 * S + 1) * k + 1 ≤ S ^ 4 → 2 * (2 * e) ^ k ≤ MaxSynthPendingDepthDifferentiableTheory.iteratedTower 2 S := fun k h =>
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left n1 k)).trans (by
      rw [← pow_mul, ← pow_succ']; exact Nat.pow_le_pow_right two_pos (h.trans mvPolynomialInProof_18))
  have s3Impl : 16 * S ^ 3 ≤ S ^ 4 := by rw [pow_succ' S 3]; exact Nat.mul_le_mul_right _ expInProof_148
  have s2 : 16 * S ^ 2 ≤ S ^ 3 := by rw [pow_succ' S 2]; exact Nat.mul_le_mul_right _ expInProof_148
  have s1 : 16 * S ≤ S ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ expInProof_148
  have u1 := up S (by linarith)
  have primrecGtUnpair := up (S ^ 2) (by linarith)
  have wittVector := up (S * S + S * (2 * S + 4)) (by linarith)
  have subringInProof_20 : J.card ≤ S := (card_le_univ J).trans hι
  have finrankEqSubmodule : ∀ {a b}, a ≤ b → (2 * e) ^ a ≤ (2 * e) ^ b := Nat.pow_le_pow_right (by omega)
  have submoduleExpIdentity_5 := finrankEqSubmodule subringInProof_20
  have hPowLePowLeftIdentity_5 := finrankEqSubmodule (Nat.pow_le_pow_left subringInProof_20 2)
  have divisorsImage : 2 * e ≤ (2 * e) ^ S := Nat.le_self_pow (by omega) _
  rw [pow_add, pow_mul, pow_mul] at wittVector
  generalize (2 * e) ^ S = D at *
  obtain ⟨E, hE⟩ : ∃ E, E = D ^ S * D ^ (2 * S + 4) := ⟨_, rfl⟩
  have derivationInProof_136 : D ^ S ≤ E := hE ▸ Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have D1 : 1 ≤ D ^ S := Nat.pow_pos (by omega)
  choose F f1 f2 using hF
  have ex : ∀ j, j ∉ J → ∃ G : MvPolynomial ι ℝ, subringInProof_3 (⊤ : Subfield ℝ) D (insert j J) G ∧ (j ∈ Λ → ∀ p ∈ P, eval p G = 0) ∧
      (j ∉ Λ → ∀ x, eval x G = x j) := fun j hj => by
    by_cases h : j ∈ Λ
    · obtain ⟨G, a, b, c, d⟩ := hR j h hj
      exact ⟨G, ⟨a, b, c, fun _ => trivial⟩, fun _ => d, fun h' => absurd h h'⟩
    · exact ⟨X j, ⟨X_ne_zero j, by rw [totalDegree_X]; omega, by simp [vars_X], fun _ => trivial⟩, fun h' => absurd h' h,
        fun _ x => eval_X j⟩
  choose! G g1 g2 continuousLinearMapInProof using ex
  obtain ⟨R, Qs, tendstoGtAtTop, r1, r2, addBound⟩ := fkImpl ℝ ι S D ⊤ J G hι (by omega) (by omega) g1
  let z : (ι → ℝ) → ι → ℝ := fun x => Λ.piecewise x 0
  have z1Impl : ∀ x, ∀ i ∈ Λ, z x i = x i := fun x i => piecewise_eq_of_mem _ _ _
  have zc : Continuous z := continuous_pi fun i => by
    by_cases h : i ∈ Λ
    exacts [by simpa [z, h] using continuous_apply i, by simpa [z, h] using continuous_const]
  have wittVector_4 : ∀ x p, eval (z x) (F p) = g (Λ.piecewise x p) := fun x p => by rw [f2, piecewise_idem_left]
  obtain ⟨o, -, colIdentityMemValuationSubring, ⟨p1, p2⟩, p3Impl⟩ := al.2.1 _ _ P ((univ : Finset ι).disjSum (Qs.disjSum (univ : Finset (J × (ι → Fin (E + 1))))))
    (fun p => Sum.elim (fun j => eval p (R j) = 0) (Sum.elim (fun q => q ≤ RingHom.ker (eval (z p)) ∧ F p ∈ q) fun w =>
      ∀ᶠ x in 𝓝 p, g x = 0 → (∀ j ∈ Λ, j ∉ J → eval x (G j) = 0) →
        (∀ i ∈ J, x i = p i + (if i = w.1 then 1 else (w.2 i : ℕ) : ℝ) * (x w.1 - p w.1)) → x = p)) (fun p hp => by
      by_cases a1 : ∃ j, eval p (R j) = 0
      · exact a1.elim fun j h => ⟨.inl j, by simp, h⟩
      by_cases a2 : ∃ q ∈ Qs, q ≤ RingHom.ker (eval (z p)) ∧ F p ∈ q
      · exact a2.elim fun q h => ⟨.inr (.inl q), by simpa using h.1, h.2⟩
      push Not at a1 a2
      have ex : ∀ q ∈ Qs, ∃ Q, subringInProof_3 (⊤ : Subfield ℝ) (D ^ (2 * S + 4)) J Q ∧ ∀ᶠ x in 𝓝 p,
          q ≤ RingHom.ker (eval (z x)) → eval (z x) (F p) = 0 → eval x Q = 0 := fun q hq => by
        by_cases h : q ≤ RingHom.ker (eval (z p))
        · obtain ⟨Q, a, b⟩ := (r2 q hq).2.2.2 D (F p) le_rfl ⟨fun e => a2 q hq h (e ▸ zero_mem q), (f1 p).trans (by omega),
            subset_univ _, fun _ => trivial⟩ (a2 q hq h)
          exact ⟨Q, b, .of_forall fun x u v => (evalIdentity_5 b.2.2.1 fun i hi => z1Impl x i (hJImpl hi)).symm.trans
            (sup_le u ((Ideal.span_singleton_le_iff_mem _).2 v) a)⟩
        · obtain ⟨H, a, b⟩ := SetLike.not_le_iff_exists.1 h
          exact ⟨1, ⟨one_ne_zero, by simp, by simp, fun _ => trivial⟩,
            (((continuous_eval H).comp zc).continuousAt.eventually_ne b).mono fun x n u => absurd (u a) n⟩
      choose! Q q1Impl q2Impl using ex
      have v : (∏ q ∈ Qs, Q q).vars ⊆ J := (vars_prod _).trans (biUnion_subset.2 fun q hq => (q1Impl q hq).2.2.1)
      have LatticeSubmoduleCondition := prod_ne_zero_iff.2 fun q hq => (q1Impl q hq).1
      have ev : ∀ᶠ x in 𝓝 p, g x = 0 → (∀ j ∈ Λ, j ∉ J → eval x (G j) = 0) → (∀ i, i ∉ Λ → x i = p i) →
          eval x (∏ q ∈ Qs, Q q) = 0 := by
        filter_upwards [(eventually_all_finset Qs).2 q2Impl,
          eventually_all.2 fun j => (continuous_eval (R j)).continuousAt.eventually_ne (a1 j)] with x a b g0Impl c d
        obtain ⟨q, hq, le⟩ := (addBound _ (RingHom.ker_isPrime (eval (z x))) fun j hj => by
          by_cases h : j ∈ Λ
          · exact (evalIdentity_5 (g1 j hj).2.2.1 fun i hi => z1Impl x i (insert_subset h hJImpl hi)).trans (c j h hj)
          · exact (continuousLinearMapInProof j hj h _).trans (piecewise_eq_of_notMem _ _ _ h)).resolve_left fun ⟨j, h⟩ =>
            b j ((evalIdentity_5 (r1 j).1.2.2.1 fun i hi => z1Impl x i (hJImpl hi)).symm.trans h)
        rw [map_prod]
        refine prod_eq_zero hq (a q hq le ?_)
        rw [wittVector_4, ← piecewise_congr _ (fun _ _ => rfl) d, piecewise_same, g0Impl]
      obtain ⟨l, hl⟩ : J.Nonempty := nonempty_iff_ne_empty.2 fun h => LatticeSubmoduleCondition (MvPolynomial.funext fun x =>
        (evalIdentity_5 v (by simp [h])).trans ((ev.self_of_nhds (hP p hp).1 (fun j a b => g2 j b a p hp) fun _ _ => rfl).trans
          (map_zero _).symm))
      obtain ⟨u, hu⟩ := normLePow LatticeSubmoduleCondition (E := E) ((totalDegree_finsetProd _ _).trans ((sum_le_card_nsmul _ _ _
        fun q hq => (q1Impl q hq).2.1).trans (hE ▸ Nat.mul_le_mul_right _ tendstoGtAtTop))) p l
      have w := ((hP p hp).2.2 p hp).1
      rw [piecewise_same] at w
      exact ⟨.inr (.inr (⟨l, hl⟩, u)), by simp, aevalNeIdeal (w (hP p hp).1) (fun j h => (g1 j h).2.2.1) a1 (fun j => (r1 j).2) v ev hu⟩) ne
  have mapDomainEqDegree := fun a b (h : a ≤ b) => (al.2.2 a b S S).2.1 h le_rfl
  have ackBound_5 : MaxSynthPendingDepthDifferentiableTheory.iteratedTower 2 S ^ (8 * S) ≤ MaxSynthPendingDepthDifferentiableTheory.iteratedTower (Λ.card + c + 7) S := by
    refine le_trans ?_ (mapDomainEqDegree 3 _ (by omega))
    change (2 ^ 2 ^ S) ^ _ ≤ 2 ^ 2 ^ 2 ^ S
    rw [← pow_mul]
    refine Nat.pow_le_pow_right two_pos (le_trans ?_ (powBoundInProof_8 _ (by omega)))
    rw [pow_succ' _ 3]
    exact Nat.mul_le_mul_left _ (le_trans (by omega) (Nat.le_self_pow three_ne_zero _))
  have maxInProof : (MaxSynthPendingDepthDifferentiableTheory.iteratedTower (Λ.card + c + 7) S : ℝ) ^ 4 ≤ MaxSynthPendingDepthDifferentiableTheory.iteratedTower (Λ.card + c + 8) S := by
    exact_mod_cast powBoundInProof_8 _ (expInProof_148.trans (mapDomainEqDegree 0 (Λ.card + c + 7) (by omega)))
  have y1Impl : (1 : ℝ) ≤ MaxSynthPendingDepthDifferentiableTheory.iteratedTower (Λ.card + c + 7) S := by exact_mod_cast le_trans (by omega) (expInProof_148.trans (mapDomainEqDegree 0 _ (by omega)))
  have hSpanEqSubsetSpan : (MaxSynthPendingDepthDifferentiableTheory.iteratedTower (J.card + c + 2) (MaxSynthPendingDepthDifferentiableTheory.iteratedTower 2 S) : ℝ) ≤ MaxSynthPendingDepthDifferentiableTheory.iteratedTower (Λ.card + c + 7) S := by
    rw [(al.2.2 _ _ S S).1]; exact_mod_cast mapDomainEqDegree _ _ (by have := card_le_card hJImpl; omega)
  have placeInProof_3 : E + 1 ≤ MaxSynthPendingDepthDifferentiableTheory.iteratedTower 2 S := by omega
  replace p2 := p2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_trans (by
    simp only [card_disjSum, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    have b1Impl := (Nat.pow_le_pow_left placeInProof_3 _).trans (Nat.pow_le_pow_right (by omega) hι)
    have b2Impl := Nat.le_self_pow (n := S) (by omega) (MaxSynthPendingDepthDifferentiableTheory.iteratedTower 2 S)
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (by omega : S + 1 ≤ _))
    rw [pow_succ']
    nlinarith [Nat.mul_le_mul subringInProof_20 b1Impl, Nat.mul_le_mul_right (MaxSynthPendingDepthDifferentiableTheory.iteratedTower 2 S ^ S) (by omega : S + 2 ≤ MaxSynthPendingDepthDifferentiableTheory.iteratedTower 2 S)]) ackBound_5))
    (Nat.cast_nonneg _))
  have e0 : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
  have T1 : 1 ≤ T ^ (8 * (S : ℝ) ^ 2 / e) := Real.one_le_rpow hT (by positivity)
  have pt : MaxSynthPendingDepthDifferentiableTheory.CardSubmoduleCondition_3 (MaxSynthPendingDepthDifferentiableTheory.iteratedTower (Λ.card + c + 8) S * T ^ (8 * (S : ℝ) ^ 2 / e)) P colIdentityMemValuationSubring := ⟨p1, p2.trans (mul_le_mul_of_nonneg_right
    (((le_self_pow₀ y1Impl four_ne_zero).trans maxInProof).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) T1)) (Nat.cast_nonneg _))⟩
  rcases o with j | q | ⟨l, u⟩
  · exact ⟨colIdentityMemValuationSubring, pt, .inl ⟨_, (r1 j).1.1, (r1 j).1.2.1, (r1 j).1.2.2.1, p3Impl⟩⟩
  · obtain ⟨p', hp⟩ : colIdentityMemValuationSubring.Nonempty := nonempty_iff_ne_empty.2 fun h => ne.card_ne_zero (by simpa [h] using p2)
    exact ⟨colIdentityMemValuationSubring, pt, .inr ⟨p', hp, fun p h => (wittVector_4 p' p).symm.trans ((p3Impl p' hp).1 (p3Impl p h).2)⟩⟩
  obtain ⟨BinaryPolynomialImpl, ⟨a, b⟩, H, h0, h1, h2⟩ := mvPolynomialDvdAeval al hy K (S' := MaxSynthPendingDepthDifferentiableTheory.iteratedTower 2 S) (e := e) (N := Λ \ J) (G := G) (P := colIdentityMemValuationSubring)
    (u := fun i => u i) (E := (E + 1 : ℕ)) ok hg hT l.2 (by omega) (by omega) u1 (by omega)
    (fun j h => (g1 j (mem_sdiff.1 h).2).2.1) (fun i => by exact_mod_cast (u i).2) fun p hp => ⟨(hP p (p1 hp)).1,
      fun j h => g2 j (mem_sdiff.1 h).2 (mem_sdiff.1 h).1 p (p1 hp), fun i h => (hP p (p1 hp)).2.1 i (hJImpl h),
      Eventually.mono (p3Impl p hp) fun x h g0Impl k => h g0Impl fun j a b => k j (mem_sdiff.2 ⟨a, b⟩)⟩
  refine ⟨BinaryPolynomialImpl, ⟨a.trans p1, p2.trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans ?_)⟩, .inl ⟨H, h0, h1.trans submoduleExpIdentity_5, h2⟩⟩
  have E1Impl : (1 : ℝ) ≤ (E + 1 : ℕ) := by simp
  have k1Impl : ((E + 1 : ℕ) * T) ^ (8 * (J.card : ℝ) ^ 2 / e) ≤ MaxSynthPendingDepthDifferentiableTheory.iteratedTower (Λ.card + c + 7) S * T ^ (8 * (S : ℝ) ^ 2 / e) := by
    refine (Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le E1Impl hT)
      (by gcongr : _ ≤ 8 * (S : ℝ) ^ 2 / e)).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity)]
    refine mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le E1Impl (z := (8 * S : ℕ)) ?_).trans ?_) (by positivity)
    · rw [div_le_iff₀ e0, sq, ← mul_assoc]; push_cast; gcongr
    · rw [Real.rpow_natCast]; exact_mod_cast (Nat.pow_le_pow_left placeInProof_3 _).trans ackBound_5
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (mul_le_mul hSpanEqSubsetSpan k1Impl (by positivity) (by positivity))
    (by positivity)).trans ?_) (by positivity)
  rw [← mul_assoc, ← mul_assoc, ← pow_three']
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ y1Impl (by norm_num)).trans maxInProof) (by positivity)

end

end ModularOptimalSubvarieties
