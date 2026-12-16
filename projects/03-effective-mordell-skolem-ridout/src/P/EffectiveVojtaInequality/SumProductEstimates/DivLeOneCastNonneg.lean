module
public import P.EffectiveVojtaInequality.SumProductEstimates.BGtPrimePrimeSetoidData

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset
open scoped Pointwise Classical

private theorem aSubsetSums {F : Type} [AddCommMonoid F] (A : Finset F) : A ⊆ sums 1 A := by
  intro a ha
  refine mem_image.mpr ⟨fun _ => a, Fintype.mem_piFinset.mpr fun _ => ha, by simp⟩

private theorem aSubsetProds {F : Type} [CommMonoid F] (A : Finset F) : A ⊆ prods 1 A := by
  intro a ha
  refine mem_image.mpr ⟨fun _ => a, Fintype.mem_piFinset.mpr fun _ => ha, by simp⟩

private theorem sumsInclusion {F : Type} [AddCommMonoid F] (A : Finset F) (j : ℕ) :
    A + sums j A ⊆ sums (j + 1) A := by
  intro y hy
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
  refine mem_image.mpr ⟨Fin.cons a x, Fintype.mem_piFinset.mpr fun i => ?_, Fin.sum_cons a x⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa using ha
  · simpa using Fintype.mem_piFinset.mp hx i

private theorem prodsInclusion {F : Type} [CommMonoid F] (A : Finset F) (j : ℕ) :
    A * prods j A ⊆ prods (j + 1) A := by
  intro y hy
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
  refine mem_image.mpr ⟨Fin.cons a x, Fintype.mem_piFinset.mpr fun i => ?_, Fin.prod_cons a x⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa using ha
  · simpa using Fintype.mem_piFinset.mp hx i

private theorem sumsLePow {F : Type} [AddCommMonoid F] (A : Finset F) (j : ℕ) : #(sums j A) ≤ #A ^ j :=
  card_image_le.trans (by simp)

private theorem prodsLePow {F : Type} [CommMonoid F] (A : Finset F) (j : ℕ) : #(prods j A) ≤ #A ^ j :=
  card_image_le.trans (by simp)

private theorem sumsInProof {F : Type} [AddCommMonoid F] {A : Finset F} (hA : A.Nonempty) (j : ℕ) :
    (sums j A).Nonempty :=
  (Fintype.piFinset_nonempty.mpr fun _ => hA).image _

private theorem prodsInProof {F : Type} [CommMonoid F] {A : Finset F} (hA : A.Nonempty) (j : ℕ) :
    (prods j A).Nonempty :=
  (Fintype.piFinset_nonempty.mpr fun _ => hA).image _

private theorem sumsBound {F : Type} [AddCommMonoid F] {A B : Finset F} (hAB : A ⊆ B) (h : ℕ) :
    sums h A ⊆ sums h B :=
  image_subset_image (Fintype.piFinset_subset _ _ fun _ => hAB)

private theorem prodsInclusion_2 {F : Type} [CommMonoid F] {A B : Finset F} (hAB : A ⊆ B) (h : ℕ) :
    prods h A ⊆ prods h B :=
  image_subset_image (Fintype.piFinset_subset _ _ fun _ => hAB)

private theorem prodsNotMem {F : Type} [Field F] {A : Finset F} (hA : (0 : F) ∉ A) (j : ℕ) :
    (0 : F) ∉ prods j A := by
  intro h0
  obtain ⟨x, hx, hx0⟩ := mem_image.mp h0
  refine prod_ne_zero_iff.mpr (fun i _ hi => hA ?_) hx0
  simpa [hi] using Fintype.mem_piFinset.mp hx i

private theorem powBoundInProof_1263 {n δ : ℝ} (hn : 0 < n) (f : ℕ → ℝ) (h1 : n ≤ f 1) {h : ℕ}
    (hstepImpl : ∀ j, 1 ≤ j → j < h → n ^ (1 - δ) * f j < f (j + 1)) :
    ∀ j, 1 ≤ j → j ≤ h → n ^ ((j : ℝ) - δ * ((j : ℝ) - 1)) ≤ f j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => intro _; simpa using h1
  | succ j hj ih =>
    intro hAlgebraMapEqJInv
    have hexpImpl : ((j + 1 : ℕ) : ℝ) - δ * (((j + 1 : ℕ) : ℝ) - 1) = (1 - δ) + ((j : ℝ) - δ * ((j : ℝ) - 1)) := by
      push_cast; ring
    rw [hexpImpl, Real.rpow_add hn]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) (Real.rpow_nonneg hn.le _)).trans
      (hstepImpl j hj (by omega)).le

private theorem oneLePow_37 {n ε : ℝ} (hn : 1 ≤ n) (hε : 0 ≤ ε) (f : ℕ → ℝ) (h1 : n ≤ f 1) {h : ℕ}
    (hh : 1 ≤ h) (hlt : f h < n ^ ((h : ℝ) - ε)) :
    ∃ j, 1 ≤ j ∧ j < h ∧ f (j + 1) ≤ n ^ (1 - ε / h) * f j := by
  by_contra hcon
  push Not at hcon
  have hfh := powBoundInProof_1263 (δ := ε / h) (by linarith) f h1 hcon h hh le_rfl
  have hLtOfLtOfLeIdentity_3 : (0 : ℝ) < h := by exact_mod_cast hh
  have hexpImpl : (h : ℝ) - ε ≤ (h : ℝ) - ε / h * ((h : ℝ) - 1) := by
    have : ε / h * ((h : ℝ) - 1) = ε - ε / h := by field_simp
    rw [this]
    linarith [div_nonneg hε hLtOfLtOfLeIdentity_3.le]
  exact absurd (hlt.trans_le ((Real.rpow_le_rpow_of_exponent_le hn hexpImpl).trans hfh)) (lt_irrefl _)

private theorem powLeMax_57 {h d N₀ : ℕ} {ε : ℝ} (hh : 2 ≤ h) (hε : 0 < ε)
    (hN₀ : ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ d →
      ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
        #A ≤ N → #B ≤ N → #C ≤ N → N₀ ≤ N →
        (#A * #B : ℝ) * (N : ℝ) ^ (-(ε / h / h)) < #(A + B) ∨
          (#A * #C : ℝ) * (N : ℝ) ^ (-(ε / h / h)) < #(A * C))
    (F : Type) [Field F] [NumberField F] (hd : Module.finrank ℚ F ≤ d) (A : Finset F) (hA : A.Nonempty)
    (h0 : (0 : F) ∉ A) (hN : N₀ ≤ #A) :
    (#A : ℝ) ^ ((h : ℝ) - ε) ≤ max (#(sums h A) : ℝ) (#(prods h A) : ℝ) := by
  have hn1 : (1 : ℝ) ≤ #A := by exact_mod_cast hA.card_pos
  have hn0Impl : (0 : ℝ) < #A := by linarith
  by_contra hlt
  obtain ⟨hs, hp⟩ := max_lt_iff.mp (not_le.mp hlt)
  obtain ⟨j, hj1, hAlgebraMapEqJInv, hjs⟩ := oneLePow_37 hn1 hε.le (fun j => (#(sums j A) : ℝ))
    (by exact_mod_cast card_le_card (aSubsetSums A)) (by omega) hs
  obtain ⟨k, hk1Impl, hLogIdentity_7, hkp⟩ := oneLePow_37 hn1 hε.le (fun j => (#(prods j A) : ℝ))
    (by exact_mod_cast card_le_card (aSubsetProds A)) (by omega) hp
  have hpowImpl : #A ≤ #A ^ h := Nat.le_self_pow (by omega) _
  have key := hN₀ F hd A (sums j A) (prods k A) (#A ^ h) hA (sumsInProof hA j) (prodsInProof hA k) h0
    (prodsNotMem h0 k) hpowImpl ((sumsLePow A j).trans (Nat.pow_le_pow_right hA.card_pos hAlgebraMapEqJInv.le))
    ((prodsLePow A k).trans (Nat.pow_le_pow_right hA.card_pos hLogIdentity_7.le)) (hN.trans hpowImpl)
  have hN : ((#A ^ h : ℕ) : ℝ) ^ (-(ε / h / h)) = (#A : ℝ) ^ (-(ε / h)) := by
    have listHeightLog : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul hn0Impl.le]
    congr 1
    field_simp
  have hstepImpl : (#A : ℝ) ^ (1 - ε / h) = #A * (#A : ℝ) ^ (-(ε / h)) := by
    rw [sub_eq_add_neg, Real.rpow_add hn0Impl, Real.rpow_one]
  rw [hN] at key
  rcases key with key | key
  · have hsub : (#(A + sums j A) : ℝ) ≤ #(sums (j + 1) A) := by
      exact_mod_cast card_le_card (sumsInclusion A j)
    have : (#(sums (j + 1) A) : ℝ) ≤ #A * #(sums j A) * (#A : ℝ) ^ (-(ε / h)) := by
      rw [hstepImpl] at hjs
      linarith
    linarith
  · have hsub : (#(A * prods k A) : ℝ) ≤ #(prods (k + 1) A) := by
      exact_mod_cast card_le_card (prodsInclusion A k)
    have : (#(prods (k + 1) A) : ℝ) ≤ #A * #(prods k A) * (#A : ℝ) ^ (-(ε / h)) := by
      rw [hstepImpl] at hkp
      linarith
    linarith

theorem divLeOneCastNonneg_4 : InterPairCondition := by
  intro N₀ hOneLeRpowIdentity hSP h d n hh F _ _ hd A hA
  set ε : ℝ := 1 / ((n : ℝ) + 1) with univErase_21
  obtain ⟨ε', logHeightInProof_21⟩ : ∃ ε', ε' = ε := ⟨_, rfl⟩
  have hε' : 0 < ε' := by rw [logHeightInProof_21, univErase_21]; positivity
  have hSubMemPow_2 : ε' ≤ 1 := by
    rw [logHeightInProof_21, univErase_21, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hPiFinsetNonempty : ε' ≤ ε := logHeightInProof_21.le
  set n' := h ^ 2 * (n + 1) - 1 with hn'
  have hAddEqSubAddCancel : n' + 1 = h ^ 2 * (n + 1) := Nat.sub_add_cancel (Nat.mul_pos (pow_pos (by omega) 2) (Nat.succ_pos n))
  have hη : ε' / h / h = 1 / ((n' : ℝ) + 1) := by
    have hc : ((n' : ℝ) + 1) = (h : ℝ) ^ 2 * ((n : ℝ) + 1) := by exact_mod_cast hAddEqSubAddCancel
    have listHeightLog : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
    rw [hc, logHeightInProof_21, univErase_21]; field_simp
  set M : ℕ := N₀ d n' with hMdefImpl
  have hN₀ : ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ d →
      ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
        #A ≤ N → #B ≤ N → #C ≤ N → M ≤ N →
        (#A * #B : ℝ) * (N : ℝ) ^ (-(ε' / h / h)) < #(A + B) ∨
          (#A * #C : ℝ) * (N : ℝ) ^ (-(ε' / h / h)) < #(A * C) := by
    rw [hη]; exact hSP d n'
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hOneLeRpowIdentity d n'
  have hM0Impl : (M : ℝ) ≠ 0 := by linarith
  have key : 1 / (2 ^ h * (M : ℝ) ^ h) * (#A : ℝ) ^ ((h : ℝ) - ε) ≤ max (#(sums h A) : ℝ) (#(prods h A) : ℝ) := by
    have hA1 : (1 : ℝ) ≤ #A := by exact_mod_cast hA.card_pos
    have hLe_88 : (2 : ℝ) ≤ h := by exact_mod_cast hh
    have hcard : #A ≤ #(A.erase 0) + 1 := by
      have := pred_card_le_card_erase (s := A) (a := (0 : F))
      omega
    have hmax : (1 : ℝ) ≤ max (#(sums h A) : ℝ) (#(prods h A) : ℝ) :=
      le_max_of_le_left (by exact_mod_cast (sumsInProof hA h).card_pos)
    rcases lt_or_ge #(A.erase 0) M with finsuppSingle_53 | expInProof_151
    · have phiInProof_4 : (#A : ℝ) ≤ M := by exact_mod_cast (by omega : #A ≤ M)
      have hrp : (#A : ℝ) ^ ((h : ℝ)     - ε) ≤ (M : ℝ) ^ h := by
        refine (Real.rpow_le_rpow_of_exponent_le hA1 (by linarith : (h : ℝ) - ε ≤ h)).trans ?_
        rw [Real.rpow_natCast]
        exact pow_le_pow_left₀ (by positivity) phiInProof_4 h
      calc 1 / (2 ^ h * (M : ℝ) ^ h)     * (#A : ℝ) ^ ((h : ℝ) - ε)
          ≤ 1 / (2 ^ h * (M : ℝ) ^ h)    * (M : ℝ) ^ h := by gcongr
        _ = 1 / 2 ^ h := by field_simp
        _ ≤ 1 := by rw [div_le_one (by   positivity)]; exact one_le_pow₀ (by norm_num)
        _ ≤ _ := hmax
    · have hLeMaxRightIdentity_13 : 1 ≤ #(A.erase 0) := (hOneLeRpowIdentity d n').trans expInProof_151
      have hA' : (A.erase 0).Nonempty := card_pos.mp hLeMaxRightIdentity_13
      have key := powLeMax_57 hh hε' hN₀ F hd (A.erase 0) hA' (notMem_erase 0 A)
        expInProof_151
      have hmono : max (#(sums h (A.erase 0)) : ℝ) (#(prods h (A.erase 0)) : ℝ) ≤
          max (#(sums h A) : ℝ) (#(prods h A) : ℝ) :=
        max_le_max (by exact_mod_cast card_le_card (sumsBound (erase_subset 0 A) h))
          (by exact_mod_cast card_le_card (prodsInclusion_2 (erase_subset 0 A) h))
      have h2 : (#A : ℝ) ≤ 2 * #(A.erase 0) := by exact_mod_cast (by omega : #A ≤ 2 * #(A.erase 0))
      have hexpImpl : 0 ≤ (h : ℝ) - ε' := by linarith
      have hA2 : (#A : ℝ) ^ ((h : ℝ) - ε') ≤ 2 ^ h * (#(A.erase 0) : ℝ) ^ ((h : ℝ) - ε') := by
        refine (Real.rpow_le_rpow (by positivity) h2 hexpImpl).trans ?_
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        gcongr
        calc (2 : ℝ) ^ ((h : ℝ) - ε') ≤ 2 ^ (h : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 ^ h := Real.rpow_natCast 2 h
      calc 1 / (2 ^ h * (M : ℝ) ^ h) * (#A : ℝ) ^ ((h : ℝ) - ε)
          ≤ 1 / (2 ^ h * (M : ℝ) ^ h) * (#A : ℝ) ^ ((h : ℝ) - ε') := by
            gcongr
        _ ≤ 1 / (2 ^ h * (M : ℝ) ^ h) * (2 ^ h * (#(A.erase 0) : ℝ) ^ ((h : ℝ) - ε')) := by gcongr
        _ = (#(A.erase 0) : ℝ) ^ ((h : ℝ) - ε') / (M : ℝ) ^ h := by field_simp
        _ ≤ (#(A.erase 0) : ℝ) ^ ((h : ℝ) - ε') :=
            div_le_self (by positivity) (one_le_pow₀ hM1)
        _ ≤ _ := key.trans hmono
  have hc : (0 : ℝ) < 2 ^ h * (M : ℝ) ^ h := mul_pos (pow_pos two_pos h) (pow_pos (by linarith) h)
  rw [one_div_mul_eq_div, div_le_iff₀ hc] at key
  push_cast
  rw [mul_pow]
  linarith

end Corollaries.SumProduct.ExplicitConstantsForm
