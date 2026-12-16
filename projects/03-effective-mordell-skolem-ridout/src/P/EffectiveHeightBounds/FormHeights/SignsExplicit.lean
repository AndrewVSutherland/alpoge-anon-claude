import P.EffectiveHeightBounds.FormHeights.AlgebraMap4
import P.EffectiveHeightBounds.LinearRecurrences.ArithmeticRoth
import P.EffectiveHeightBounds.FormHeights.ExplicitConstantsForm

namespace Arithmetic.Roth.Subspace
open Arithmetic.E.LamIdentityAbcStatementCondition
open AbcStatement (tower)

def signsExplicit (k H : ℕ) : ℕ := (fun x : ℕ => 2 ^ x)^[7] (k.factorial + H + 490)

namespace ExplicitConstantsFormImpl
section
variable {y h c c' a n d t k H D : ℕ}

theorem towerIdentity_7 (h x : ℕ) : tower (h + 1) x = tower h (2 ^ x) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [tower, ih, tower]

theorem belowInProof_55 (ha : BelowInProof (h + 1) y c a) : BelowInProof h (2 ^ (y + c)) 0 a := by
  rwa [BelowInProof, add_zero, ← towerIdentity_7]

theorem belowInProof_37 (ha : BelowInProof h (2 ^ (y + c)) c' a) : BelowInProof (h + 1) y (c + c') a := by
  rw [BelowInProof, towerIdentity_7, ← add_assoc]
  exact ha.trans (monotoneTower (h + 2) (towerBoundInProof_2 1 (y + c) c'))

theorem belowRange {f : ℕ → ℕ} (hf : ∀ i ≤ n, BelowInProof h y c (f i)) : BelowInProof h y c ((Finset.range (n + 1)).sup f) :=
  Finset.sup_le fun i hi => hf i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))

theorem belowFactorial_2 (ha : BelowInProof h y c a) : BelowInProof (h + 1) y (c + 2) a.factorial :=
  ((ha.up.belowMax ha).lamInProof_2 (Nat.factorial_le_pow a)).mono (by omega)

variable (hy : 20 ≤ y)
include hy

theorem belowTorsionBound_2 (hd : d + 1 ≤ y) : BelowInProof 0 y 2 (torsionBound d) := by
  rw [torsionBound, mul_pow]
  exact ((belowInProof_20 (by omega) (by omega) hd : BelowInProof 0 y 0 (2 ^ (d + 1))).mul
    (belowInProof_20 (by omega) (by omega) hd : BelowInProof 0 y 0 (d ^ (d + 1)))).mono (by decide)

theorem belowTorsionBound (hk : k ≤ y) (hH : H ≤ y) (hd : d + 1 ≤ y) : BelowInProof 0 y 20 (torsionBoundInProof k H d) := by
  have c := @belowBelow 0 y hy
  have mvPolynomialInProof : BelowInProof 0 y 0 k := belowInProof_25 hk
  have H0 : BelowInProof 0 y 0 H := belowInProof_25 hH
  exact (mvPolynomialInProof.mul (((((c 8).mul (mvPolynomialInProof.pow 3)).mul (H0.add (c 1))).add ((belowTorsionBound_2 hy hd).mul H0)).add (c 1))).mono
    (by decide)

theorem belowFactorial {m : ℕ} (hd : BelowInProof 0 y 0 d) (hn : BelowInProof 0 y 0 n) (hm : BelowInProof 0 y 2 m) (hD : BelowInProof 1 y 50 D)
    (ha : BelowInProof 0 y 30 a) : BelowInProof 3 y 100 (factorialInProof_36 d n m D a) := by
  have c1 := @belowBelow 1 y hy
  have c2 := @belowBelow 2 y hy
  have c3Impl := @belowBelow 3 y hy
  have side := ((c1 2).mul hn.up).mul hD
  have N : BelowInProof 1 y 60 ((2 * arithmeticRoth_8 n D) ^ n) := (((c1 2).mul (side.add (c1 1))).belowMax hn).mono (by decide)
  have T : BelowInProof 1 y 65 (arithmeticRoth_14 n D) :=
    (((hn.up.mul ((side.add ((c1 2).mul hD)).add (c1 1))).add (c1 1)).mul (hn.up.add (c1 1))).mono (by decide)
  have box : BelowInProof 2 y 80 (arithmeticRoth_17 n m D a) :=
    (hm.up.up.mul (((((hm.up.up.add (c2 1)).belowMax T).mul
      ((T.mul ((ha.up.add hD).add (c1 1))).add (c1 1)).up).add ha.up.up).add (c2 1))).mono (by decide)
  have det : BelowInProof 2 y 90 (factorialInProof_32 ((2 * arithmeticRoth_8 n D) ^ n) (arithmeticRoth_14 n D) (arithmeticRoth_17 n m D a)) :=
    (((belowFactorial_2 N).mul ((T.add (c1 2)).up.belowMax N)).mul ((N.up.mul box).add (c2 1))).mono (by decide)
  exact ((N.add (c1 1)).up.up.mul ((c3Impl 3).belowMax (((c2 2).mul hd.up.up).mul det))).mono (by decide)

theorem belowInProof_40 (hn : n ≤ y) (hd : d + 1 ≤ y) (ha : BelowInProof 0 y 20 a) : BelowInProof 4 y 150 (torsionBoundFactorial n d a) := by
  have c := @belowBelow 0 y hy
  have c1 := @belowBelow 1 y hy
  have c3Impl := @belowBelow 3 y hy
  have ofNatCond := @belowBelow 4 y hy
  have n0 : BelowInProof 0 y 0 n := belowInProof_25 hn
  have d0 : BelowInProof 0 y 0 d := belowInProof_25 (by omega)
  have L := belowTorsionBound_2 hy hd
  have ν : BelowInProof 0 y 24 (2 * a * torsionBound d) := (((c 2).mul ha).mul L).mono (by decide)
  have e : BelowInProof 0 y 30 (2 * a + 2 * a * torsionBound d + 2) := ((((c 2).mul ha).add ν).add (c 2)).mono (by decide)
  have hBelowIdentity_3 : BelowInProof 1 y 12 (arithmeticRoth_29 d) :=
    (((c1 4).mul (d0.up.pow 2)).mul (((d0.add (c 2)).exp.add (c1 1)).belowMax (d0.add (c 1)))).mono (by decide)
  have rel : BelowInProof 1 y 40 (arithmeticRoth_19 n d (2 * a * torsionBound d)) :=
    ((((((n0.mul ν).up.mul hBelowIdentity_3).add ((c 2).mul n0).up).add (c1 2)).belowMax n0).add (c1 1)).mono (by decide)
  have par : BelowInProof 1 y 50 (factorialInProof_28 n (arithmeticRoth_19 n d (2 * a * torsionBound d))) :=
    ((belowFactorial_2 n0).mul ((rel.add (c1 1)).belowMax n0)).mono (by decide)
  have δ := belowFactorial hy d0 n0 (((c 2).mul n0).mono (by decide)) par e
  have κ := (((((c 2).mul n0).up.mul ((c1 3).belowMax (d0.mul e))).up.up.mul δ).add (c3Impl 1)).mono (show _ ≤ 110 by decide)
  have R := (((c 16).mul ((n0.add (c 1)).pow 2)).up.up.up.mul (κ.pow 4)).mono (show _ ≤ 120 by decide)
  have E := ((ofNatCond 3).belowMax (d0.up.up.up.mul (((n0.up.up.up.mul R).mul ν.up.up.up).add (c3Impl 1)))).mono
    (show _ ≤ 135 by decide)
  exact (((c 2).mul L).up.up.up.up.mul (((((ofNatCond 4).mul E).mul
    ((((c3Impl 2).mul R).add (c3Impl 1)).belowMax n0.up.up).up).add (ofNatCond 1)).add (ofNatCond 2))).mono (by decide)

variable {S R : ℕ → ℕ → ℕ → ℕ} {K : ℕ → ℕ}
  (hS : ∀ y n d t, 20 ≤ y → n ≤ y → d ≤ y → BelowInProof 0 y 0 t → BelowInProof 4 y 380 (S n d t))
  (hR : ∀ n d, n ≤ y → d ≤ y → BelowInProof 4 y 420 (R n 0 d)) (hK : ∀ d, d ≤ y → BelowInProof 1 y 20 (K d))
include hS hR hK

theorem belowInProof_46 (hn : n ≤ y) (hd : d ≤ y) (ht : BelowInProof 1 y 40 t) : BelowInProof 5 y 450 (rangeSupAlgebraMap S R K n 0 d t) := by
  have c1 := @belowBelow 1 y hy
  have ofNatCond_2 := @belowBelow 5 y hy
  have n1 : BelowInProof 1 y 0 n := belowInProof_25 hn
  have d1 : BelowInProof 1 y 0 d := belowInProof_25 hd
  have K1 := hK d hd
  have q : BelowInProof 1 y 50 (4 * d * (t + 1)) := (((c1 4).mul d1).mul (ht.add (c1 1))).mono (by decide)
  have le : y ≤ 2 ^ (y + 50) := (Nat.le_add_right y 50).trans Nat.lt_two_pow_self.le
  have s : BelowInProof 5 y (50 + 380) (rangeSup_6 S n d t) := belowRange fun m hm =>
    belowInProof_37 (hS _ m d _ (hy.trans le) ((hm.trans hn).trans le) (hd.trans le) (belowInProof_55 q))
  have r : BelowInProof 4 y 420 (rangeSup_5 R n 0 d) := belowRange fun m hm => hR m d (hm.trans hn) hd
  have p := ((((c1 6).mul K1).mul (ht.add (c1 1))).mul d1).mul (n1.pow 3)
  have one := (c1 1).add (c1 0)
  have two := (c1 2).mul K1
  have first := (((c1 2).mul (p.mul one)).add ((p.mul (c1 0)).pow 2)).add (c1 1)
  have second := (((ofNatCond_2 2).mul ((K1.up.up.up.up.mul s).add (two.mul one).up.up.up.up)).add
    ((two.mul (c1 0)).pow 2).up.up.up.up).add (ofNatCond_2 1)
  exact (((first.up.up.up.up.add second).add r.up).add (ofNatCond_2 1)).mono (by decide)

theorem belowRangeSup (hn : n ≤ y) (hd : d ≤ y) (ha : BelowInProof 0 y 20 a) (hD : BelowInProof 0 y 20 D) :
    BelowInProof 5 y 460 (rangeSup_2 (rangeSupAlgebraMap S R K) n d a D) := by
  have c := @belowBelow 0 y hy
  have c1 := @belowBelow 1 y hy
  have n0 : BelowInProof 0 y 0 n := belowInProof_25 hn
  have d0 : BelowInProof 0 y 0 d := belowInProof_25 hd
  have G : BelowInProof 1 y 32 (2 * arithmeticRoth_25 d a) :=
    ((c1 2).mul ((c1 2).mul ((c1 3).belowMax (d0.mul (((c 4).mul ha).add (c 1)))))).mono (by decide)
  have t : BelowInProof 1 y 40 (2 * arithmeticRoth_25 d a * n * a) := ((G.mul n0.up).mul ha.up).mono (by decide)
  have s := belowRange fun m (hm : m ≤ n) => belowInProof_46 hy hS hR hK (hm.trans hn) hd t
  exact (((s.mul (((c 1).add (((c 2).mul n0).mul ha)).add hD).up.up.up.up.up).add
    (G.mul (n0.add (((c 2).mul d0).mul ha)).up).up.up.up.up).add (belowBelow hy 1)).mono (by decide)

theorem belowRangeFactorial (hk : k.factorial + 1 ≤ y) (hH : H ≤ y) :
    BelowInProof 5 y 470 (rangeFactorial_3 (rangeSupAlgebraMap S R K) arithmeticAbelianHeights_16 k H) := by
  have c := @belowBelow 0 y hy
  have le : k ≤ y := (Nat.self_le_factorial k).trans (by omega)
  refine belowRange fun d hd => ?_
  have d0 : BelowInProof 0 y 0 d := belowInProof_25 (by omega)
  have a := belowTorsionBound (d := d) hy le hH (by omega)
  have D : BelowInProof 0 y 20 (arithmeticAbelianHeights_16 k d * (1 + k * H)) :=
    (((c 2).mul (d0.pow 3)).mul ((c 1).add ((belowInProof_25 le).mul (belowInProof_25 hH)))).mono (by decide)
  have s := belowRange fun n (hn : n ≤ k) => (belowRangeSup (d := d) hy hS hR hK (hn.trans le) (by omega) a D).add
    (belowInProof_40 (d := d) hy (hn.trans le) (by omega) a).up
  exact ((belowTorsionBound_2 (d := d) hy (by omega)).up.up.up.up.up.mul (s.add (belowBelow hy 1))).mono (by decide)

omit hy hS hR hK in
theorem rangeFactorialBound (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (k H : ℕ) :
    rangeFactorial_5 A C k H ≤ rangeFactorial_3 A C k H :=
  Finset.sup_mono_fun fun _ _ => Nat.mul_le_mul_left _
    (Nat.succ_le_succ (Finset.sup_mono_fun fun _ _ => Nat.le_add_right _ _))

omit hS hR hK in
theorem belowInProof_63 (hd : d ≤ y) : BelowInProof 1 y 20 (arithmeticRoth_27 d) := by
  have c := @belowBelow 0 y hy
  have c1 := @belowBelow 1 y hy
  have d0 : BelowInProof 0 y 0 d := belowInProof_25 hd
  exact (((c1 2).mul d0.up).mul ((d0.up.mul ((((c 2).mul (belowInProof_20 (by omega) (by omega) hd :
    BelowInProof 0 y 0 (6 ^ d))).add (c 1)).up.belowMax (d0.add (c 1)))).add (c1 1))).mono (by decide)

end

theorem powEqTower (h z : ℕ) : (fun x : ℕ => 2 ^ x)^[h] z = tower h z := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Function.iterate_succ_apply', ih, tower]

theorem rangeFactorialLeSignsExplicit {S R : ℕ → ℕ → ℕ → ℕ}
    (hS : ∀ y n d t, 20 ≤ y → n ≤ y → d ≤ y → BelowInProof 0 y 0 t → BelowInProof 4 y 380 (S n d t))
    (hR : ∀ y n d, 20 ≤ y → n ≤ y → d ≤ y → BelowInProof 4 y 420 (R n 0 d)) (k H : ℕ) :
    rangeFactorial_3 (rangeSupAlgebraMap S R arithmeticRoth_27) arithmeticAbelianHeights_16 k H ≤ signsExplicit k H := by
  have hy : 20 ≤ k.factorial + H + 20 := by omega
  have key := belowRangeFactorial (k := k) (H := H) hy hS (fun n d => hR _ n d hy) (fun _ => belowInProof_63 hy)
    (by omega) (by omega)
  rw [signsExplicit, powEqTower, tower, tower, show k.factorial + H + 490 = k.factorial + H + 20 + 470 by omega]
  exact key

end ExplicitConstantsFormImpl

theorem positivity_explicit : PositivityThresholdWith signsExplicit ∧ PositivityFiniteWith signsExplicit := by
  obtain ⟨threshold, finite⟩ := univImageHeightIdentity _ _ (algebraMapInProof_33 blockSizeInProof_4
    blockSizeInProof_6 finrankCastPos_3 haveIInfiniteNorm univFilter_36
    algebraMapFinrank_2 hAEqZeroOrPos) primrecNatMul
  have le := ExplicitConstantsFormImpl.rangeFactorialLeSignsExplicit
    (S := kappa39 blockSizeInProof_7 kappa34 (kappa33 kappa32) (kappa35 kappa34) kappa36)
    (R := algebraMapInProof_16 (kappa40 (kappa39 blockSizeInProof_7 kappa34 (kappa33 kappa32) (kappa35 kappa34)
      kappa36)) arithmeticRoth_27) (fun _ _ _ _ => ExplicitConstantsFormImpl.belowBlockSize_2)
    fun _ _ _ hy hn hd => ExplicitConstantsFormImpl.belowBlockSize_4 hy hn (Nat.zero_le _) hd
  exact ⟨fun k H a u simple eventually m hm => threshold k H a u simple eventually m
      (((ExplicitConstantsFormImpl.rangeFactorialBound _ _ k H).trans (le k H)).trans hm),
    fun k H a u simple initial => finite k H a u simple fun m hm => initial m (hm.trans (le k H))⟩

end Arithmetic.Roth.Subspace
