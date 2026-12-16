import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms

open HahnSeries (single)

variable {R : Type} [CommRing R]

private theorem coeffCondition_91 {S : Set R} {k M M' : ℕ} {y : R⸨X⸩} (h : CoeffCondition_10 S k M y) (hM : M' ≤ M) :
    CoeffCondition_10 S k M' y :=
  fun w hw => h w (hw.trans hM)

private theorem coeffCondition_77 {S : Set R} {k M : ℕ} {y : R⸨X⸩} (h : LowStepFtopData S y) : CoeffCondition_10 S k M y :=
  fun _ _ => h _

private theorem normLeSingle_2 (S : Subring R) (n : ℤ) : LowStepFtopData (S : Set R) (single n (1 : R)) := by
  intro m
  rw [HahnSeries.coeff_single]
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem

private theorem isUnitInProof_69 {S : Subring R} {g n : ℕ} (hS : IsUnit (small g : S)) (hn : 0 < n)
    (hn' : n ≤ (4 * g + 2) ^ 4) : IsUnit (n : S) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial hn hn')) hS

private theorem addLePow_90 (g : ℕ) : 4 * g + 1 ≤ (4 * g + 2) ^ 4 :=
  (Nat.le_succ _).trans (Nat.le_self_pow (by norm_num) _)

private theorem hcoefCoeffCondition (hrel : CoprimeCoeffConditionCondition) (pairInProof_27 : Pair) [IsDomain R] {S : Subring R} {g : ℕ}
    {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) {a b : ℕ} {y z : R⸨X⸩} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hu : IsUnit (a : S)) (hy : CoeffCondition_2 a y) (hz : CoeffCondition_2 b z) (hyCImpl : y ∈ C.ring) (hzC : z ∈ C.ring)
    (hyS : LowStepFtopData (S : Set R) y) (hCoeffMemS : CoeffCondition_10 (S : Set R) b (a * b) z) : LowStepFtopData (S : Set R) z := by
  obtain ⟨F, hF⟩ := (hrel R a b y z ha hb hab hy hz).2.2.2 g C inferInstance hC hyCImpl hzC
  have hcoefImpl := (hrel R a b y z ha hb hab hy hz).2.1 F S hF (coeffCondition_77 hyS) hCoeffMemS
  exact pairInProof_27 R S a b y z F ha hu hy hz hF hcoefImpl hyS

private theorem coprimeInProof_5 (n : ℕ) : n.Coprime (n + 1) :=
  Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)

private theorem SubmoduleLenCondition.existsComputableEffectiveCase (hrel : CoprimeCoeffConditionCondition) (pairInProof_27 : Pair) [IsDomain R] {S : Subring R} {g : ℕ}
    {C : MvPolynomialPolynomialConstBallData R g} (hg : 0 < g) (hS : IsUnit (small g : S)) (hC : C.IsAdmissibleImpl) {y : ℕ → R⸨X⸩}
    (hy : SubmoduleLenCondition g C.ring y)
    (hyS : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), CoeffCondition_10 (S : Set R) j ((4 * g + 2) ^ 2) (y j)) :
    ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), LowStepFtopData (S : Set R) (y j) := by
  have key : ∀ k, k ≤ 2 * g + 1 → LowStepFtopData (S : Set R) (y (2 * g + k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.add_zero, hy.1]
      exact normLeSingle_2 S _
    | succ k ih =>
      intro hk
      have hA := hy.2 (2 * g + k) ⟨by omega, by omega⟩
      have hB := hy.2 (2 * g + (k + 1)) ⟨by omega, by omega⟩
      have hunit : IsUnit ((2 * g + k : ℕ) : S) :=
        isUnitInProof_69 hS (by omega) ((show 2 * g + k ≤ 4 * g + 1 by omega).trans (addLePow_90 g))
      refine hcoefCoeffCondition hrel pairInProof_27 hC (by omega) (by omega) ?_ hunit hA.2 hB.2 hA.1 hB.1 (ih (by omega)) ?_
      · rw [show 2 * g + (k + 1) = 2 * g + k + 1 by omega]
        exact coprimeInProof_5 _
      · refine coeffCondition_91 (hyS (2 * g + (k + 1)) ⟨by omega, by omega⟩) ?_
        have h1 : 2 * g + k ≤ 4 * g + 2 := by omega
        have h2 : 2 * g + (k + 1) ≤ 4 * g + 2 := by omega
        calc (2 * g + k) * (2 * g + (k + 1)) ≤ (4 * g + 2) * (4 * g + 2) := Nat.mul_le_mul h1 h2
          _ = (4 * g + 2) ^ 2 := (sq _).symm
  intro j hj
  obtain ⟨hj1, hj2⟩ := hj
  obtain ⟨k, rfl⟩ : ∃ k, j = 2 * g + k := ⟨j - 2 * g, by omega⟩
  exact key k (by omega)

private theorem SubmoduleLenCondition.constIff_2 (hrel : CoprimeCoeffConditionCondition) (pairInProof_27 : Pair) [IsDomain R] {S : Subring R} {g : ℕ}
    {C : MvPolynomialPolynomialConstBallData R g} (hg : 0 < g) (hS : IsUnit (small g : S)) (hC : C.IsAdmissibleImpl) {y : ℕ → R⸨X⸩}
    (hy : SubmoduleLenCondition g C.ring y) (hyWImpl : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), LowStepFtopData (S : Set R) (y j))
    {h : R⸨X⸩} (hh : h ∈ C.ring) (h0 : ∀ n < -(2 * g : ℤ), h.coeff n = 0)
    (hW : CoeffCondition_10 (S : Set R) (2 * g) (2 * g * (2 * g + 1)) h) : LowStepFtopData (S : Set R) h := by
  have hA := hy.2 (2 * g) ⟨le_rfl, by omega⟩
  have hB := hy.2 (2 * g + 1) ⟨by omega, by omega⟩
  have hyBImpl := hyWImpl (2 * g + 1) ⟨by omega, by omega⟩
  have hz : CoeffCondition_2 (2 * g + 1) (y (2 * g + 1) + h) := by
    refine ⟨?_, fun n hn => ?_⟩
    · rw [HahnSeries.coeff_add, hB.2.1, h0 _ (by push_cast; omega), add_zero]
    · rw [HahnSeries.coeff_add, hB.2.2 n hn, h0 n (by push_cast at hn; omega), add_zero]
  have hCoeffMemS : CoeffCondition_10 (S : Set R) (2 * g + 1) (2 * g * (2 * g + 1)) (y (2 * g + 1) + h) := by
    intro w hw
    rw [HahnSeries.coeff_add]
    refine S.add_mem (hyBImpl _) ?_
    rcases w with _ | w
    · rw [h0 _ (by push_cast; omega)]
      exact S.zero_mem
    · have hw' := hW w (by omega)
      have e : ((w + 1 : ℕ) : ℤ) - ((2 * g + 1 : ℕ) : ℤ) = (w : ℤ) - ((2 * g : ℕ) : ℤ) := by
        push_cast
        ring
      rw [e]
      exact hw'
  have hunit : IsUnit ((2 * g : ℕ) : S) :=
    isUnitInProof_69 hS (by omega) ((show 2 * g ≤ 4 * g + 1 by omega).trans (addLePow_90 g))
  have hzWImpl := hcoefCoeffCondition hrel pairInProof_27 hC (by omega) (by omega) (coprimeInProof_5 _) hunit hA.2 hz hA.1
    (C.ring.add_mem hB.1 hh) (hyWImpl _ ⟨le_rfl, by omega⟩) hCoeffMemS
  intro n
  have e : h.coeff n = (y (2 * g + 1) + h).coeff n - (y (2 * g + 1)).coeff n := by
    rw [HahnSeries.coeff_add]
    ring
  rw [e]
  exact S.sub_mem (hzWImpl n) (hyBImpl n)

private theorem coeffEqZero_46 {g : ℕ} {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) {l : ℕ} (hl : l < 2 * g) {n : ℤ}
    (hn : n < -(2 * g : ℤ)) : (C.f l).coeff n = 0 := by
  by_cases hlg : l ∈ C.cardLeDistBound
  · rw [hC.zero l hlg, HahnSeries.coeff_zero]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
    have hk : k ∉ C.cardLeDistBound := fun hk => by have := (hC.range k hk).2; omega
    rw [hC.mvPolynomialEqCoeff l hlg k hk]
    split_ifs with h
    · omega
    · rfl

private theorem strongInductionOnRange (hbl : IsAdmissibleCoeffCondition) {S : Subring R} {g : ℕ} {C : MvPolynomialPolynomialConstBallData R g} (hg : 0 < g)
    (hC : C.IsAdmissibleImpl)
    (hN : C.SubMatrixLowRelEqCases) (hlowImpl : ∀ j ≤ 4 * g + 1, LowStepFtopData (S : Set R) (C.f j)) : ∀ j, LowStepFtopData (S : Set R) (C.f j) := by
  obtain ⟨hsum, hmonImpl, -⟩ := hbl R g C hC
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  by_cases hj : j ≤ 4 * g + 1
  · exact hlowImpl j hj
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 * g := ⟨j - 2 * g, by omega⟩
  have hOrderEqBy : m + 2 * g ∉ C.cardLeDistBound := fun h => by have := (hC.range _ h).2; omega
  have hMinEqMinLeRight : LowStepFtopData (S : Set R) (C.f m) := ih m (by omega)
  have hprodImpl : ∀ n, (single (-(2 * g : ℕ) : ℤ) (1 : R) * C.f m).coeff n = (C.f m).coeff (n + 2 * g) := by
    intro n
    rw [HahnSeries.coeff_single_mul, one_mul]
    congr 1
    push_cast
    ring
  have hAlgebraMapEqMulMem : LowStepFtopData (S : Set R) (single (-(2 * g : ℕ) : ℤ) (1 : R) * C.f m) := fun n => by
    rw [hprodImpl]
    exact hMinEqMinLeRight _
  set d := C.f (m + 2 * g) - single (-(2 * g : ℕ) : ℤ) 1 * C.f m with hd
  have hMvPolynomialIdentity_5 : d ∈ C.ring := by
    rw [hd, ← hN.1]
    exact C.ring.sub_mem (Algebra.subset_adjoin ⟨_, rfl⟩)
      (C.ring.mul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) (Algebra.subset_adjoin ⟨_, rfl⟩))
  have htermImpl : ∀ l : ℕ, LowStepFtopData (S : Set R) (d.coeff (-(l : ℤ)) • C.f l) := by
    intro l n
    rw [HahnSeries.coeff_smul, smul_eq_mul]
    by_cases hlg : l ∈ C.cardLeDistBound
    · rw [hC.zero l hlg, HahnSeries.coeff_zero, mul_zero]
      exact S.zero_mem
    rcases lt_or_ge l (m + 2 * g) with hl | hl
    · refine S.mul_mem ?_ (ih l hl n)
      rw [hd, HahnSeries.coeff_sub, hC.mvPolynomialEqCoeff _ hOrderEqBy l hlg]
      refine S.sub_mem ?_ (hAlgebraMapEqMulMem _)
      split_ifs
      · exact S.one_mem
      · exact S.zero_mem
    · have hm : CoeffCondition_2 m (C.f m) := hmonImpl m (by omega)
      have hj' : CoeffCondition_2 (m + 2 * g) (C.f (m + 2 * g)) := hmonImpl _ (by omega)
      have hzeroImpl : d.coeff (-(l : ℤ)) = 0 := by
        rw [hd, HahnSeries.coeff_sub, hprodImpl]
        rcases hl.lt_or_eq with hl | rfl
        · rw [hj'.2 _ (by push_cast; omega), hm.2 _ (by omega), sub_zero]
        · rw [hj'.1, show -(((m + 2 * g : ℕ)) : ℤ) + 2 * g = -(m : ℤ) by push_cast; ring, hm.1, sub_self]
      rw [hzeroImpl, zero_mul]
      exact S.zero_mem
  have distInProof_16 : LowStepFtopData (S : Set R) d := by
    rw [(hsum d).mp hMvPolynomialIdentity_5]
    refine finsum_induction (fun x => LowStepFtopData (S : Set R) x) (fun n => ?_) (fun x y hx hy n => ?_) htermImpl
    · rw [HahnSeries.coeff_zero]
      exact S.zero_mem
    · rw [HahnSeries.coeff_add]
      exact S.add_mem (hx n) (hy n)
  intro n
  rw [← sub_add_cancel (C.f (m + 2 * g)) (single (-(2 * g : ℕ) : ℤ) 1 * C.f m), ← hd, HahnSeries.coeff_add]
  exact S.add_mem (distInProof_16 n) (hAlgebraMapEqMulMem n)

theorem generateInProof : PairGenerateCondition := by
  intro hbl hrel pairInProof_27 R _ _ S g C hg hS hC
  refine ⟨fun y hy hyS => ⟨SubmoduleLenCondition.existsComputableEffectiveCase hrel pairInProof_27 hg hS hC hy hyS, fun h hh h0 hW =>
    SubmoduleLenCondition.constIff_2 hrel pairInProof_27 hg hS hC hy (SubmoduleLenCondition.existsComputableEffectiveCase hrel pairInProof_27 hg hS hC hy hyS) hh h0 hW⟩,
    fun hN prodMulDistribHprod => ?_⟩
  have hmonImpl := (hbl R g C hC).2.1
  have hy : SubmoduleLenCondition g C.ring C.f := ⟨hN.1, fun j hj => ⟨Algebra.subset_adjoin ⟨j, rfl⟩, hmonImpl j hj.1⟩⟩
  have hyS : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), CoeffCondition_10 (S : Set R) j ((4 * g + 2) ^ 2) (C.f j) := by
    intro j hj w hw
    obtain ⟨hj1, hj2⟩ := hj
    have hp : ((j, (w : ℤ)) : ℕ × ℤ) ∈ rangeIccInProof g := by
      simp only [rangeIccInProof, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      exact ⟨by omega, by omega, by exact_mod_cast hw⟩
    exact prodMulDistribHprod _ hp
  have hmid := SubmoduleLenCondition.existsComputableEffectiveCase hrel pairInProof_27 hg hS hC hy hyS
  have hlowImpl : ∀ j ≤ 4 * g + 1, LowStepFtopData (S : Set R) (C.f j) := by
    intro j hj
    by_cases h2 : 2 * g ≤ j
    · exact hmid j ⟨h2, hj⟩
    refine SubmoduleLenCondition.constIff_2 hrel pairInProof_27 hg hS hC hy hmid (Algebra.subset_adjoin ⟨j, rfl⟩)
      (fun n hn => coeffEqZero_46 hC (by omega) hn) ?_
    intro w hw
    have hw' : (w : ℤ) ≤ 2 * g * (2 * g + 1) := by exact_mod_cast hw
    have hp : ((j, (w : ℤ) - 2 * g + j) : ℕ × ℤ) ∈ rangeIccInProof g := by
      simp only [rangeIccInProof, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      refine ⟨by omega, by omega, ?_⟩
      have : (j : ℤ) < 2 * g := by exact_mod_cast (not_le.mp h2)
      nlinarith
    have hc := prodMulDistribHprod _ hp
    dsimp only [MvPolynomialPolynomialConstBallData.c] at hc
    rwa [show (w : ℤ) - 2 * g + j - j = (w : ℤ) - ((2 * g : ℕ) : ℤ) by push_cast; ring] at hc
  intro j w
  exact strongInductionOnRange hbl hg hC hN hlowImpl j (w - j)

end Arithmetic.MilnorWood.GenusImpl.NormalForms
