module
public import P.DiophantineApplications.ProgressionPerfectPowers.PrimrecNatMax
public import P.DiophantineApplications.ProgressionPerfectPowers.Corollaries2
public import P.DiophantineApplications.ProgressionPerfectPowers.NBoundRangeLe
public import P.DiophantineApplications.PolynomialValueRadicals.ExistsCastRingHomSeparable

@[expose] public section

namespace Corollaries

open AbcStatement Polynomial

def maxRange_9 (c : ℕ) (g : ℕ → ℕ) : ℕ :=
  (maxInProof_75 c * ∑ k ∈ Finset.range (maxInProof_75 c), corollariesInProof_323 k (g k)) ^ maxInProof_75 c +
    maxInProof_75 c + ∑ k ∈ Finset.range (maxInProof_75 c), corollariesInProof_323 k (g k)

def powerProgressionBound (K : ℕ → ℕ → ℕ → ℕ) : ℕ := maxRange_9 (K 30 (600 ^ 30) 1) (fun k => K k (k ^ k) 3)

private lemma oneLeMax_9 (c : ℕ) : 1 ≤ maxInProof_75 c := by
  unfold maxInProof_75
  exact le_trans (by norm_num) ((le_max_right _ 64).trans (le_max_right _ _))

theorem maxRangeBound {c c' : ℕ} {g g' : ℕ → ℕ} (hc : c ≤ c') (hg : ∀ k, g k ≤ g' k) :
    maxRange_9 c g ≤ maxRange_9 c' g' := by
  unfold maxRange_9
  have hL : maxInProof_75 c ≤ maxInProof_75 c' := monotoneMax_2 hc
  have hL1Impl : 1 ≤ maxInProof_75 c := oneLeMax_9 c
  have hS : ∑ k ∈ Finset.range (maxInProof_75 c), corollariesInProof_323 k (g k) ≤
      ∑ k ∈ Finset.range (maxInProof_75 c'), corollariesInProof_323 k (g' k) :=
    (Finset.sum_le_sum fun k _ => monotoneInProof_33 k (hg k)).trans
      (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hL))
  set L := maxInProof_75 c
  set L' := maxInProof_75 c'
  set S := ∑ k ∈ Finset.range L, corollariesInProof_323 k (g k)
  set S' := ∑ k ∈ Finset.range L', corollariesInProof_323 k (g' k)
  have hP : (L * S) ^ L ≤ (L' * S') ^ L' := by
    rcases Nat.eq_zero_or_pos (L' * S') with h0 | h0
    · have : L * S = 0 := Nat.eq_zero_of_le_zero (h0 ▸ Nat.mul_le_mul hL hS)
      rw [this, zero_pow (by omega)]
      exact Nat.zero_le _
    · exact (Nat.pow_le_pow_left (Nat.mul_le_mul hL hS) L).trans (Nat.pow_le_pow_right h0 hL)
  omega

private lemma rangeEqRec (f : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ Finset.range m, f k = Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + f y) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]

theorem computableGtMaxRange {α : Type} [Primcodable α] {c : α → ℕ} {g : α → ℕ → ℕ}
    (hc : Computable c) (hg : Computable₂ g) : Computable fun x => maxRange_9 (c x) (g x) := by
  have haddImpl : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have hpowImpl : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have hL : Computable fun x => maxInProof_75 (c x) := primrecMax_2.to_comp.comp hc
  have hB : Computable₂ fun (x : α) (p : ℕ × ℕ) => p.2 + corollariesInProof_323 p.1 (g x p.1) :=
    haddImpl.comp (Computable.snd.comp Computable.snd)
      (primrecInProof_18.to_comp.comp (Computable.fst.comp Computable.snd)
        (hg.comp Computable.fst (Computable.fst.comp Computable.snd)))
  have hS : Computable fun x =>
      ∑ k ∈ Finset.range (maxInProof_75 (c x)), corollariesInProof_323 k (g x k) := by
    refine (Computable.nat_rec hL (Computable.const 0) hB).of_eq fun x => ?_
    rw [rangeEqRec]
  unfold maxRange_9
  exact haddImpl.comp (haddImpl.comp (hpowImpl.comp (hmul.comp hL hS) hL) hL) hS

private lemma maxBound_20 (n d k : ℕ) : progressionProduct n d k ≤ (k * max n d) ^ k := by
  unfold progressionProduct
  calc ∏ i ∈ Finset.range k, (n + i * d) ≤ (k * max n d) ^ (Finset.range k).card := by
        apply Finset.prod_le_pow_card
        intro i hi
        rw [Finset.mem_range] at hi
        calc n + i * d ≤ max n d + i * max n d :=
              add_le_add (le_max_left _ _) (Nat.mul_le_mul_left i (le_max_right _ _))
          _ = (i + 1) * max n d := by ring
          _ ≤ k * max n d := Nat.mul_le_mul_right _ hi
    _ = (k * max n d) ^ k := by rw [Finset.card_range]

private lemma dvdProdOfMemMemRangeLe {n d k : ℕ} (hn : 0 < n) (hd : 0 < d) (hk : 2 ≤ k) :
    2 ≤ progressionProduct n d k := by
  have hpos : 0 < progressionProduct n d k :=
    Finset.prod_pos fun _ _ => lt_of_lt_of_le hn (Nat.le_add_right _ _)
  have hdvd : n + 1 * d ∣ progressionProduct n d k :=
    Finset.dvd_prod_of_mem (fun i => n + i * d) (Finset.mem_range.mpr (by omega))
  have := Nat.le_of_dvd hpos hdvd
  omega

theorem nLeMaxRange {K : ℕ → ℕ → ℕ → ℕ} (hK : CastRingHomSeparableCondition_6 K) {n d k y l : ℕ}
    (h : IsPerfectPowerProgression n d k y l) (existsDenCast : 5 ≤ k ∨ (k = 4 ∧ 3 ≤ l)) :
    n ≤ powerProgressionBound K ∧ d ≤ powerProgressionBound K ∧ k ≤ powerProgressionBound K ∧ y ≤ powerProgressionBound K ∧
      l ≤ powerProgressionBound K := by
  have hk : k < maxInProof_75 (K 30 (600 ^ 30) 1) := kLtMax hK h
  obtain ⟨hnB, hdB⟩ := nLePow_12 hK h existsDenCast
  unfold powerProgressionBound maxRange_9
  set k₀ := maxInProof_75 (K 30 (600 ^ 30) 1)
  set D := ∑ j ∈ Finset.range k₀, corollariesInProof_323 j (K j (j ^ j) 3)
  set X := (k₀ * D) ^ k₀
  have hBD : corollariesInProof_323 k (K k (k ^ k) 3) ≤ D :=
    Finset.single_le_sum (f := fun j => corollariesInProof_323 j (K j (j ^ j) 3)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hk)
  have hn : n ≤ D := hnB.trans hBD
  have hd : d ≤ D := hdB.trans hBD
  obtain ⟨hn0Impl, hd0Impl, -, hl, hy⟩ := h
  have hAlgebraMapNeZero : l ≠ 0 := by omega
  have hk2Impl : 2 ≤ k := by rcases existsDenCast with h5 | ⟨h4, -⟩ <;> omega
  have hP : y ^ l ≤ X := by
    rw [← hy]
    calc progressionProduct n d k ≤ (k * max n d) ^ k := maxBound_20 n d k
      _ ≤ (k₀ * D) ^ k := Nat.pow_le_pow_left (Nat.mul_le_mul hk.le (max_le hn hd)) k
      _ ≤ (k₀ * D) ^ k₀ := Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) hk.le
  have hValueNeZero_24 : 2 ≤ y ^ l := hy ▸ dvdProdOfMemMemRangeLe hn0Impl hd0Impl hk2Impl
  have isUnitInProof_124 : 2 ≤ y := by
    rcases Nat.lt_or_ge y 2 with h | h
    · interval_cases y <;> simp [zero_pow hAlgebraMapNeZero] at hValueNeZero_24
    · exact h
  have distInProof_15 : y ≤ X := (Nat.le_self_pow hAlgebraMapNeZero y).trans hP
  have hSumNeZero : l ≤ X := (Nat.lt_two_pow_self).le.trans ((Nat.pow_le_pow_left isUnitInProof_124 l).trans hP)
  omega

theorem finiteIicMaxRangeLe {K : ℕ → ℕ → ℕ → ℕ} (hK : CastRingHomSeparableCondition_6 K) :
    {t : ℕ × ℕ × ℕ × ℕ × ℕ | IsPerfectPowerProgression t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ∧
      (5 ≤ t.2.2.1 ∨ (t.2.2.1 = 4 ∧ 3 ≤ t.2.2.2.2))}.Finite := by
  refine ((Set.finite_Iic (powerProgressionBound K)).prod ((Set.finite_Iic (powerProgressionBound K)).prod
    ((Set.finite_Iic (powerProgressionBound K)).prod ((Set.finite_Iic (powerProgressionBound K)).prod
      (Set.finite_Iic (powerProgressionBound K)))))).subset ?_
  rintro ⟨n, d, k, y, l⟩ ⟨h, existsDenCast⟩
  obtain ⟨hn, hd, hk, hy, hl⟩ := nLeMaxRange hK h existsDenCast
  simp only [Set.mem_prod, Set.mem_Iic]
  exact ⟨hn, hd, hk, hy, hl⟩

theorem computableGtMaxRange_2 {α : Type} [Primcodable α] {K : α → ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun p : α × ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2.1 p.2.2.2) :
    Computable fun x => powerProgressionBound (K x) := by
  have hpowImpl : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have hc : Computable fun x => K x 30 (600 ^ 30) 1 :=
    hK.comp (Computable.pair Computable.id (Computable.const ((30, 600 ^ 30, 1) : ℕ × ℕ × ℕ)))
  have hg : Computable₂ fun (x : α) (k : ℕ) => K x k (k ^ k) 3 :=
    hK.comp (Computable.pair Computable.fst (Computable.pair Computable.snd
      (Computable.pair (hpowImpl.comp Computable.snd Computable.snd) (Computable.const 3))))
  exact computableGtMaxRange hc hg

theorem elimLe (hF : CastRingHomSeparableCondition_10) :
    {t : ℕ × ℕ × ℕ × ℕ × ℕ | IsPerfectPowerProgression t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ∧
      (5 ≤ t.2.2.1 ∨ (t.2.2.1 = 4 ∧ 3 ≤ t.2.2.2.2))}.Finite :=
  (existsCastRingHomSeparable hF).elim fun _ hK =>
    finiteIicMaxRangeLe hK

end Corollaries
