module
public import P.DiophantineApplications.PowerFreeValueDensities.PowerFreeShortIntervalBound
public import P.DiophantineApplications.PowerFreeValueDensities.RangeFilter

@[expose] public section

noncomputable section

namespace Corollaries.PowerFreeValues

open Polynomial Finset

private theorem mvPolynomialEqEval_36 (f : ℤ[X]) (x : Fin 1 → ℤ) :
    MvPolynomial.eval x (mvPolynomialInProof_217 f) = f.eval (x 0) := by
  rw [mvPolynomialInProof_217, Polynomial.aeval_def, Polynomial.hom_eval₂, MvPolynomial.eval_X,
    show (MvPolynomial.eval x).comp (algebraMap ℤ (MvPolynomial (Fin 1) ℤ)) = RingHom.id ℤ
      from RingHom.ext_int _ _, Polynomial.eval₂_id]

private theorem iccIdentity_19 (a b : Fin 1 → ℤ) (s : Finset ℤ)
    (hs : ∀ m, m ∈ s ↔ a 0 ≤ m ∧ m ≤ b 0) (P : (Fin 1 → ℤ) → Prop) (Q : ℤ → Prop)
    {hP : DecidablePred P} {hQ : DecidablePred Q} (hPQ : ∀ x, P x ↔ Q (x 0)) :
    #{x ∈ Icc a b | P x} = #{m ∈ s | Q m} := by
  refine Finset.card_bij (fun x _ => x 0) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    exact ⟨(hs _).2 ⟨Pi.le_def.1 hx.1.1 0, Pi.le_def.1 hx.1.2 0⟩, (hPQ x).1 hx.2⟩
  · intro x _ y _ h
    funext i
    rw [Subsingleton.elim i 0]
    exact h
  · intro m hm
    simp only [Finset.mem_filter] at hm
    have hm' := (hs m).1 hm.1
    refine ⟨fun _ => m, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_Icc, Pi.le_def]
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, (hPQ _).2 hm.2⟩
    · rw [Subsingleton.elim i 0]
      exact hm'.1
    · rw [Subsingleton.elim i 0]
      exact hm'.2

private theorem unfoldIccIdentityEq_2 (f : ℤ[X]) (q : ℕ) :
    mvRootCountMod (mvPolynomialInProof_217 f) q = rootCountMod f q := by
  unfold mvRootCountMod rootCountMod
  rw [iccIdentity_19 _ _ ((range q).map Nat.castEmbedding) ?_ _
      (fun m => (q : ℤ) ∣ f.eval m) (fun x => by rw [mvPolynomialEqEval_36]),
    Finset.filter_map, Finset.card_map]
  · rfl
  · intro m
    simp only [Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply, Pi.zero_apply]
    constructor
    · rintro ⟨n, hn, rfl⟩
      omega
    · intro h
      exact ⟨m.toNat, by omega, by omega⟩

private theorem iocIdentity_28 (P : ℤ → Prop) [DecidablePred P] {a b c : ℤ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    #{m ∈ Ioc a c | P m} = #{m ∈ Ioc a b | P m} + #{m ∈ Ioc b c | P m} := by
  rw [← Finset.Ioc_union_Ioc_eq_Ioc hab hbc, Finset.filter_union, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hx hx'
  omega

private theorem iocEqIco_2 (P : ℤ → Prop) [DecidablePred P] {Q : ℤ}
    (hQ : 0 < Q) (hP : ∀ m m', Q ∣ m - m' → (P m ↔ P m')) (a : ℤ) :
    #{m ∈ Ioc a (a + Q) | P m} = #{m ∈ Ico 0 Q | P m} := by
  refine Finset.card_bij (fun m _ => m % Q) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico] at hm ⊢
    refine ⟨⟨Int.emod_nonneg _ hQ.ne', Int.emod_lt_of_pos _ hQ⟩, (hP _ _ ?_).2 hm.2⟩
    exact ⟨-(m / Q), by rw [Int.emod_def]; ring⟩
  · intro m hm m' hm' h
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hm hm'
    obtain ⟨c, hc⟩ := Int.ModEq.dvd (show m ≡ m' [ZMOD Q] from h)
    rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
    · nlinarith
    · subst hc0
      linarith
    · nlinarith
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_Ico] at hr
    have hdefImpl := Int.emod_def (r - (a + 1)) Q
    have h0 := Int.emod_nonneg (r - (a + 1)) hQ.ne'
    have h1 := Int.emod_lt_of_pos (r - (a + 1)) hQ
    refine ⟨r + Q * (-((r - (a + 1)) / Q)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨by linarith, by linarith⟩, (hP _ _ ⟨-((r - (a + 1)) / Q), by ring⟩).2 hr.2⟩
    · rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr.1.1 hr.1.2]

private theorem iocEqIco_3 (P : ℤ → Prop) [DecidablePred P] {Q : ℤ}
    (hQ : 0 < Q) (hP : ∀ m m', Q ∣ m - m' → (P m ↔ P m')) (a : ℤ) (q : ℕ) :
    #{m ∈ Ioc a (a + q * Q) | P m} = q * #{m ∈ Ico 0 Q | P m} := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hq : (0 : ℤ) ≤ q * Q := mul_nonneg (Nat.cast_nonneg q) hQ.le
    rw [iocIdentity_28 P (b := a + q * Q) (by linarith) (by push_cast; linarith), ih,
      show a + ((q + 1 : ℕ) : ℤ) * Q = a + q * Q + Q by push_cast; ring,
      iocEqIco_2 P hQ hP]
    ring

private theorem iocIco (P : ℤ → Prop) [DecidablePred P] {Q : ℕ}
    (hQ : 0 < Q) (hP : ∀ m m', (Q : ℤ) ∣ m - m' → (P m ↔ P m')) (a : ℤ) (L : ℕ) :
    |(#{m ∈ Ioc a (a + L) | P m} : ℝ) -
        L * ((#{m ∈ Ico 0 (Q : ℤ) | P m} : ℕ) : ℝ) / Q| < Q := by
  set G := #{m ∈ Ico 0 (Q : ℤ) | P m} with hG
  have hQ' : (0 : ℤ) < Q := by exact_mod_cast hQ
  have hGLeLam : G ≤ Q := by
    calc G ≤ #(Ico 0 (Q : ℤ)) := Finset.card_filter_le _ _
      _ = Q := by rw [Int.card_Ico]; simp
  have hL : L = L / Q * Q + L % Q := (Nat.div_add_mod' L Q).symm
  have hr : L % Q < Q := Nat.mod_lt L hQ
  set q := L / Q
  set r := L % Q
  clear_value q r
  have hq : (0 : ℤ) ≤ q * Q := by positivity
  have hsplit := iocIdentity_28 P (a := a) (b := a + q * (Q : ℤ)) (c := a + L)
    (by linarith) (by rw [hL]; push_cast; linarith)
  rw [iocEqIco_3 P hQ' hP a q] at hsplit
  set c' := #{m ∈ Ioc (a + q * (Q : ℤ)) (a + L) | P m}
  have hc' : c' ≤ r := by
    calc c' ≤ #(Ioc (a + q * (Q : ℤ)) (a + L)) := Finset.card_filter_le _ _
      _ = r := by
        rw [Int.card_Ioc, show a + (L : ℤ) - (a + q * Q) = (r : ℤ) by rw [hL]; push_cast; ring]
        simp
  have negYInProof : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hOneLeMul_4 : (G : ℝ) ≤ Q := by exact_mod_cast hGLeLam
  have hRangeEqBy_14 : (c' : ℝ) ≤ r := by exact_mod_cast hc'
  have hLeTransIdentity_23 : (r : ℝ) < Q := by exact_mod_cast hr
  have hLr : (L : ℝ) = q * Q + r := by rw [hL]; push_cast; ring
  have hcountImpl : (#{m ∈ Ioc a (a + L) | P m} : ℝ) = q * G + c' := by
    rw [hsplit]; push_cast; ring
  have hHsize : (r : ℝ) * G / Q ≤ r := by
    rw [div_le_iff₀ negYInProof]
    exact mul_le_mul_of_nonneg_left hOneLeMul_4 (Nat.cast_nonneg r)
  have hMulIdentity_355 : 0 ≤ (r : ℝ) * G / Q :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg G)) negYInProof.le
  have heq : (#{m ∈ Ioc a (a + L) | P m} : ℝ) - L * (G : ℝ) / Q = c' - r * G / Q := by
    rw [hcountImpl, hLr]
    field_simp
    ring
  rw [heq, abs_lt]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) c']

private theorem rangePos_2 (k z : ℕ) :
    0 < ∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k :=
  Finset.prod_pos fun _ hp => pow_pos (Finset.mem_filter.1 hp).2.pos k

private theorem rangeLePow_33 (k z : ℕ) :
    ∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k ≤ 4 ^ (k * z) := by
  rw [Finset.prod_pow, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (primorial_le_four_pow z) k

private theorem rangeIff_20 (f : ℤ[X]) (k z : ℕ) (m m' : ℤ)
    (h : ((∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k : ℕ) : ℤ) ∣ m - m') :
    (∀ p ∈ (range (z + 1)).filter Nat.Prime, ¬ (p : ℤ) ^ k ∣ f.eval m) ↔
      ∀ p ∈ (range (z + 1)).filter Nat.Prime, ¬ (p : ℤ) ^ k ∣ f.eval m' := by
  refine forall₂_congr fun p hp => not_congr (dvd_iff_dvd_of_dvd_sub ?_)
  have hpQ : ((p ^ k : ℕ) : ℤ) ∣ ((∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem (fun p => p ^ k) hp)
  rw [Nat.cast_pow] at hpQ
  exact (hpQ.trans h).trans (Polynomial.sub_dvd_eval_sub m m' f)

private theorem icoEqRange_3 (f : ℤ[X]) (k z : ℕ)
    [DecidablePred fun m : ℤ => ∀ p ∈ (range (z + 1)).filter Nat.Prime,
      ¬ (p : ℤ) ^ k ∣ f.eval m] :
    ((#{m ∈ Ico 0 ((∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k : ℕ) : ℤ) |
        ∀ p ∈ (range (z + 1)).filter Nat.Prime, ¬ (p : ℤ) ^ k ∣ f.eval m} : ℕ) : ℝ) =
      ((∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k : ℕ) : ℝ) *
        ∏ p ∈ (range (z + 1)).filter Nat.Prime,
          (1 - (rootCountMod f (p ^ k) : ℝ) / (p : ℝ) ^ k) := by
  classical
  have h := rangeFilter_16 1 (mvPolynomialInProof_217 f) k z
  rw [iccIdentity_19 _ _ (Ico 0 ((∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k : ℕ) : ℤ))
      ?_ _ (fun m => ∀ p ∈ (range (z + 1)).filter Nat.Prime, ¬ (p : ℤ) ^ k ∣ f.eval m)
      (fun x => by simp only [mvPolynomialEqEval_36])] at h
  · convert h using 2
    · rw [pow_one]
    · unfold powerFreePartialProduct powerFreeLocalFactor
      simp only [unfoldIccIdentityEq_2, mul_one]
  · intro m
    simp only [Finset.mem_Ico, Pi.zero_apply]
    omega

theorem rangePosRange : IocRangeCondition_2 := by
  intro f k z N L
  classical
  have hQ := rangePos_2 k z
  have hleInProof : ((∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k : ℕ) : ℝ) ≤ 4 ^ (k * z) := by
    exact_mod_cast rangeLePow_33 k z
  have hmainImpl := iocIco
    (fun m : ℤ => ∀ p ∈ (range (z + 1)).filter Nat.Prime, ¬ (p : ℤ) ^ k ∣ f.eval m) hQ
    (rangeIff_20 f k z) (N : ℤ) L
  rw [icoEqRange_3 f k z, mul_div_assoc, mul_div_cancel_left₀ _
    (by exact_mod_cast hQ.ne' : ((∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k : ℕ) : ℝ) ≠ 0)]
    at hmainImpl
  convert (hmainImpl.trans_le hleInProof).le

end Corollaries.PowerFreeValues
